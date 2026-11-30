"""Serve Metamath's own Proof Explorer pages from live local .mm files."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
from html import escape
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import mimetypes
from pathlib import Path
import re
import subprocess
import threading
import socket
from urllib.parse import parse_qs, quote, unquote, urlencode, urlsplit
from urllib.request import urlopen
import webbrowser
import tempfile


ROOT = Path(__file__).resolve().parent
class ExclusiveHTTPServer(ThreadingHTTPServer):
    allow_reuse_address=False
    def server_bind(self):
        if hasattr(socket,'SO_EXCLUSIVEADDRUSE'):
            self.socket.setsockopt(socket.SOL_SOCKET,socket.SO_EXCLUSIVEADDRUSE,1)
        super().server_bind()
LABEL = re.compile(r"[A-Za-z0-9_.-]+\Z")
SUPPORT_PAGES = {'mmset.html', 'mmhil.html', 'mmbiblio.html',
                 'copyright.html', 'mmrecent.html', 'mmcomplex.html', 'mmzfcnd.html',
                 'mmdeduction.html', 'mmnatded.html', 'mmfrege.html', 'mmil.html',
                 'mmnotes.html', 'mmfaq.html', 'mmmusic.html', 'mm100.html'}


def local_links(text, database, current):
    prefix = '/d/' + quote(database, safe='') + '/'
    # These are separate public applications, not views of the local database.
    text = re.sub(r'<A\b[^>]*HREF\s*=\s*[\"\'][^\"\']*(?:metamath\.tirix\.org|expln\.github\.io)[^\"\']*[\"\'][^>]*>[\s\S]*?</A>(?:&nbsp;|\s)*', '', text, flags=re.I)
    text = re.sub(r'<A\b[^>]*HREF\s*=\s*[\"\'][^\"\']*/mpegif/[^\"\']*[\"\'][^>]*>[\s\S]*?</A>', '', text, flags=re.I)
    def rewrite(match):
        attribute, delimiter, target = match[1], match[2], match[3]
        parsed = urlsplit(target.replace('&amp;', '&'))
        remote = bool(parsed.netloc)
        metamath = parsed.hostname and (parsed.hostname == 'metamath.org' or parsed.hostname.endswith('.metamath.org'))
        if remote and not metamath:
            return match[0]
        if not parsed.path or target.startswith(('mailto:', 'javascript:')):
            return match[0]
        filename = parsed.path.rsplit('/', 1)[-1]
        if not filename:
            filename = 'mmtheorems.html'
        if filename in {'mm.html', 'index.html'}:
            local = prefix + 'local-databases.html'
        else:
            local = prefix + quote(filename, safe='._-')
        if parsed.fragment:
            local += '#' + parsed.fragment
        return attribute + '=' + delimiter + escape(local, quote=True) + delimiter
    return re.sub(r'\b(HREF|SRC)\s*=\s*([\"\'])(.*?)\2', rewrite, text, flags=re.I | re.S)


class LocalSite:
    def __init__(self, root=ROOT):
        self.root = Path(root).resolve()
        self.engine = self.root / 'tools' / 'metamath.exe'
        self._render_workspace=None
        self.lock = threading.RLock()
        self.jobs = {}
        self.pool = ThreadPoolExecutor(max_workers=2)
        self.loaded_implementation = self.audit_implementation()

    def audit_implementation(self):
        return hashlib.sha256(b''.join((Path(__file__).parent / name).read_bytes()
                              for name in ('definition_audit.py','browser.py','site_server.py','audit_page.py','certificates.py','derivations.py','explanation.py','definition_usage.py','verification.py','tools/metamath.exe','tools/mmj2.jar'))).hexdigest()

    def files(self):
        return sorted(p.name for p in self.root.iterdir() if p.is_file() and p.suffix.lower()=='.mm')

    def fingerprint(self, name):
        if name not in self.files():
            raise ValueError('Choose a .mm database from the browser folder.')
        from verification import fingerprint
        return fingerprint(self.root/name,self.root)

    def directory(self, name):
        revision = self.fingerprint(name)
        with self.lock:
            if self._render_workspace is None:
                self._render_workspace=tempfile.TemporaryDirectory(prefix='metamath-explorer-html-',ignore_cleanup_errors=True)
            path = Path(self._render_workspace.name) / revision
        path.mkdir(parents=True, exist_ok=True)
        return path

    def close(self):
        self.pool.shutdown(wait=True,cancel_futures=True)
        if self._render_workspace is not None:self._render_workspace.cleanup()

    def prepare_source(self, name, directory):
        from native_html import prepare,folder_catalog
        from types import SimpleNamespace
        return Path(prepare(SimpleNamespace(path=self.root/name,root=self.root),directory,folder_catalog(self.root)))

    def render_directory(self,name):
        from native_html import folder_catalog
        helper=Path(__file__).parent/'native_html.py'
        declarations=json.dumps(folder_catalog(self.root),sort_keys=True).encode()
        version=hashlib.sha256(helper.read_bytes()+declarations+self.engine.read_bytes()).hexdigest()[:20]
        directory=self.directory(name)/('html-'+version);directory.mkdir(exist_ok=True)
        return directory

    def generate(self, name, directory, command, jobkey):
        logfile = directory / (jobkey + '.log')
        try:
            source = self.prepare_source(name, directory)
            commands = ['set scroll continuous', 'read "' + source.as_posix() + '"', command, 'quit']
            with logfile.open('w', encoding='utf-8') as output:
                result = subprocess.run([str(self.engine)], cwd=directory,
                                        input='\n'.join(commands) + '\n', text=True,
                                        stdout=output, stderr=subprocess.STDOUT,
                                        creationflags=getattr(subprocess, 'CREATE_NO_WINDOW', 0),
                                        timeout=1200)
            if result.returncode:
                raise ValueError('Metamath could not render this database. See ' + str(logfile))
        except Exception as error:
            return str(error)
        return None

    def request_page(self, name, filename):
        if not filename.endswith('.html') or not LABEL.fullmatch(filename):
            raise ValueError('Invalid page name.')
        directory = self.render_directory(name)
        page = directory / filename
        if filename == 'mmtheoremsall.html':
            filename, page = 'mmtheorems.html', directory / 'mmtheorems.html'
        if re.fullmatch(r'mmtheorems\d*\.html', filename):
            key = 'contents'
            command = 'write theorem_list /alt_html /no_versioning'
        elif filename in {'mmdefinitions.html', 'mmascii.html'}:
            key = 'definitions'
            command = 'show statement *! /alt_html /no_versioning'
        else:
            label = filename[:-5]
            if not LABEL.fullmatch(label) or '*' in label or '?' in label:
                raise ValueError('Invalid statement label.')
            key = 'theorem-' + label
            command = 'show statement ' + label + ' /alt_html /no_versioning'
        with self.lock:
            job = self.jobs.get((str(directory), key))
            if page.exists():
                data = page.read_bytes()
                # Native rendering writes incrementally: never serve a partial page.
                if b'</HTML>' in data[-120:].upper():
                    return data, None
            if job is None:
                job = self.pool.submit(self.generate, name, directory, command, key)
                self.jobs[(str(directory), key)] = job
            if job.done():
                problem = job.result()
                if page.exists() and b'</HTML>' in page.read_bytes()[-120:].upper():
                    return page.read_bytes(), None
                log = directory / (key + '.log')
                detail = log.read_text(encoding='utf-8', errors='replace')[-3500:] if log.exists() else ''
                raise ValueError((problem or 'Metamath did not create this page. Check the label and source.') + '\n' + detail)
            log = directory / (key + '.log')
            progress = log.read_text(encoding='utf-8', errors='replace')[-500:] if log.exists() else 'Reading the local database…'
            return None, progress


def shell(title, body, refresh=False):
    return ('<!doctype html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">'
            + ('<meta http-equiv="refresh" content="2">' if refresh else '')
            + '<title>' + escape(title) + '</title></head><body bgcolor="#FFFFFF">'
            + '<center><font size="+3" color="#006633"><b>Metamath Proof Explorer</b></font></center><hr noshade size="1">'
            + body + '</body></html>').encode('utf-8')


def serve(root=ROOT, port=8765, launch=True, start_page=''):
    site = LocalSite(root)
    class Handler(BaseHTTPRequestHandler):
        def send(self, data, mime='text/html; charset=utf-8', status=200, private_browser=False):
            self.send_response(status)
            self.send_header('Content-Type', mime)
            self.send_header('Content-Length', str(len(data)))
            self.send_header('Cache-Control', 'no-store')
            self.send_header('X-Content-Type-Options', 'nosniff')
            scripts="'self' 'wasm-unsafe-eval' 'unsafe-eval'" if private_browser else "'none'"
            assets="'self' blob:" if private_browser else "'self'"
            self.send_header('Content-Security-Policy', "default-src 'self'; style-src "+assets+" 'unsafe-inline'; img-src "+assets+" data:; font-src "+assets+"; frame-src "+assets+"; script-src "+scripts+"; worker-src 'self'; connect-src 'self'; base-uri 'self'; form-action 'self'")
            self.end_headers()
            self.wfile.write(data)

        def redirect(self, location):
            self.send_response(303)
            self.send_header('Location', location)
            self.end_headers()

        def do_GET(self):
            try:
                parsed = urlsplit(self.path)
                parts = [unquote(p) for p in parsed.path.strip('/').split('/') if p]
                query = parse_qs(parsed.query)
                files = site.files()
                if parts and parts[0]=='private':
                    from build_static_site import MODULES,SUPPORT_MODULES,database_bundle
                    rest=parts[1:]
                    if rest==['server-info.json']:
                        self.send(json.dumps(dict(root=str(site.root),loaded_implementation=site.loaded_implementation)).encode(),'application/json',private_browser=True);return
                    if not rest and not parsed.path.endswith('/'):
                        self.redirect(parsed.path+'/');return
                    if rest==['databases.json']:
                        from native_html import folder_catalog
                        from published_audits import published_audits
                        saved=published_audits(site.root,files)
                        items=[dict(name=name,bundle='databases/'+quote(name,safe='')+'.json',**({'audit':{**saved[name],'url':'audits/'+quote(saved[name]['file'],safe='')}} if name in saved else {})) for name in files]
                        data=dict(databases=items,typesetting=folder_catalog(site.root))
                        self.send(json.dumps(data).encode(),'application/json; charset=utf-8',private_browser=True);return
                    if len(rest)==2 and rest[0]=='audits':
                        from published_audits import published_audits
                        allowed={item['file'] for item in published_audits(site.root,files).values()}
                        if rest[1] not in allowed:raise ValueError('No matching published audit is available.')
                        self.send((site.root/rest[1]).read_bytes(),'application/json; charset=utf-8',private_browser=True);return
                    if len(rest)==2 and rest[0]=='databases' and rest[1].endswith('.json'):
                        name=rest[1][:-5]
                        if name not in files:raise ValueError('Database not found in the website folder.')
                        self.send(json.dumps(database_bundle(site.root,name)).encode(),'application/json; charset=utf-8',private_browser=True);return
                    if len(rest)==2 and rest[0]=='python' and rest[1] in MODULES+SUPPORT_MODULES:
                        target=site.root/rest[1]
                    else:
                        target=(site.root/'web'/('/'.join(rest) or 'index.html')).resolve()
                        if not target.is_relative_to((site.root/'web').resolve()):raise ValueError('Invalid browser asset path.')
                    if not target.is_file():
                        self.send(shell('Page not found','<h2>Page not found</h2>'),status=404);return
                    mime='application/wasm' if target.suffix=='.wasm' else mimetypes.guess_type(target.name)[0] or 'application/octet-stream'
                    self.send(target.read_bytes(),mime,private_browser=True);return
                if not parts or parts in [['index.html'], ['mm.html']]:
                    name = query.get('db', [''])[0]
                    if name in files or len(files) == 1:
                        name = name if name in files else files[0]
                        self.redirect('/d/' + quote(name, safe='') + '/mmtheorems.html')
                        return
                    items = ''.join('<li><a href="/d/' + quote(f, safe='') + '/mmtheorems.html">' + escape(f) + '</a></li>' for f in files)
                    self.send(shell('Local Metamath databases', '<h2>Local databases</h2><ul>' + items + '</ul><p>Place a .mm file in this folder and refresh to browse it.</p><p><a href="/private/">Open your own files in this browser</a></p>'))
                    return
                if len(parts) == 3 and parts[0] == 'd':
                    name, filename = parts[1:]
                    if name not in files:
                        raise ValueError('Database not found in the browser folder.')
                    if filename in {'index.html', 'mm.html'}:
                        self.redirect('/')
                        return
                    if filename in {'definition-audit.html', 'definition-audit.json'}:
                        target={'db':name,'view':'audit'}
                        if query.get('definition'):target['definition']=query['definition'][0]
                        self.redirect('/private/?'+urlencode(target))
                        return
                    asset = site.root / 'assets' / filename
                    if not asset.exists() and LABEL.fullmatch(filename) and (filename in SUPPORT_PAGES or filename.endswith(('.gif', '.png', '.jpg', '.css', '.woff', '.ico'))):
                        # Auxiliary illustrations/reference pages are mirrored locally on demand.
                        try:
                            remote = 'https://us.metamath.org/' + ('copyright.html' if filename == 'copyright.html' else 'mpeuni/' + filename)
                            with urlopen(remote, timeout=15) as response:
                                asset.write_bytes(response.read())
                        except OSError:
                            pass
                    if asset.is_file() and LABEL.fullmatch(filename):
                        mime = mimetypes.guess_type(filename)[0] or 'application/octet-stream'
                        data = asset.read_bytes()
                        if mime == 'text/html':
                            data = local_links(data.decode('utf-8', errors='replace'), name, filename).encode('utf-8')
                        self.send(data, mime + ('; charset=utf-8' if mime == 'text/html' else ''))
                        return
                    if filename == 'local-databases.html':
                        options = ''.join('<option value="' + escape(f) + '"' + (' selected' if f == name else '') + '>' + escape(f) + '</option>' for f in files)
                        self.send(shell('Choose database', '<form action="/" method="get"><label>Database <select name="db">' + options + '</select></label> <button>Open</button></form><p><a href="/private/">Open your own files in this browser</a></p>'))
                        return
                    # Relative links from the original Metamath pages stay local.
                    if filename == 'mmset.html' and not asset.exists():
                        filename = 'mmtheorems.html'
                    data, progress = site.request_page(name, filename)
                    if data is None:
                        self.send(shell('Preparing ' + filename, '<h2>Preparing this page from ' + escape(name) + '</h2><p>Metamath is rendering the current database. This page refreshes automatically.</p><p>The first table of contents for a full set.mm can take about two minutes. Later visits use the current database index.</p><pre>' + escape(progress) + '</pre>', True))
                        return
                    # A small footer is the only addition to native Proof Explorer HTML.
                    footer = ('<hr noshade size="1"><div style="font:small sans-serif">Local database: ' + escape(name) + ' &nbsp; | &nbsp; <a href="local-databases.html">Choose database</a> &nbsp; | &nbsp; <a href="/private/">Open your own files</a> &nbsp; | &nbsp; <a href="definition-audit.html">Definition audit and variable binding</a> &nbsp; | &nbsp; Edits appear on refresh.</div>')
                    text = data.decode('utf-8', errors='replace')
                    text = local_links(text, name, filename)
                    text = re.sub(r'charset=iso-8859-1', 'charset=utf-8', text, flags=re.I)
                    text = re.sub(r'</BODY>', lambda _: footer + '</BODY>', text, flags=re.I)
                    self.send(text.encode('utf-8'))
                    return
                # Home/mirror links in native pages go up a level.
                if parts[-1] in {'index.html', 'mm.html'}:
                    self.redirect('/')
                    return
                self.send(shell('Page not found', '<h2>Page not found</h2><p><a href="/">Local databases</a></p>'), status=404)
            except (ValueError, OSError) as error:
                self.send(shell('Database needs attention', '<h2>Database needs attention</h2><pre>' + escape(str(error)) + '</pre><p>Correct the file and refresh. <a href="/">Local databases</a></p>'), status=400)

        def log_message(self, fmt, *args):
            print(fmt % args, flush=True)

    server = ExclusiveHTTPServer(('127.0.0.1', port), Handler)
    address = f'http://127.0.0.1:{server.server_port}/'
    print('Metamath local site: ' + address, flush=True)
    print('Database folder: ' + str(site.root), flush=True)
    print('Keep this window open. Press Ctrl+C to stop.', flush=True)
    if launch:
        threading.Timer(.5, lambda: webbrowser.open(address+start_page)).start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()
        site.close()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--port', type=int, default=8765)
    parser.add_argument('--no-browser', action='store_true')
    args = parser.parse_args()
    serve(port=args.port, launch=not args.no_browser)

"""Export the browser-local explorer and every root .mm database to a static site."""
from pathlib import Path
import argparse,gzip,hashlib,json,shutil
import subprocess
import tempfile
from verification import inventory

MODULES=('browser.py','definition_audit.py','certificates.py','derivations.py','explanation.py','definition_usage.py','verification.py','audit_page.py','browser_runtime.py','native_html.py','browser_lalr.py','essential_trace.py')
SUPPORT_MODULES=('audit_compatibility.py',)


def database_bundle(root,name):
    root=Path(root).resolve()
    if Path(name).name!=name or Path(name).suffix.lower()!='.mm':raise ValueError('Choose a root .mm database.')
    sources=inventory(root/name,root)
    return dict(main=name,files={p.relative_to(root).as_posix():raw.decode('utf-8') for p,raw in sources.items()})


def export_browse(root, source, directory, typesetting):
    from browser import Database
    from native_html import prepare

    database = Database(source, root)
    directory.mkdir(parents=True, exist_ok=True)
    index = [[item.label, item.kind, item.description] for item in database.assertions]
    with tempfile.TemporaryDirectory() as temp:
        index_path = Path(temp) / 'index.json'
        index_path.write_text(json.dumps(index, ensure_ascii=False), encoding='utf-8')
        render_source = prepare(database, temp, typesetting)
        subprocess.run(['node', str(Path(__file__).with_name('tools') / 'export_native_pages.cjs'),
                        render_source, str(index_path), str(directory)], check=True)
        (directory / 'index.json.gz').write_bytes(gzip.compress(index_path.read_bytes(), mtime=0))


def export(root,output,compress=False):
    root=Path(root).resolve();output=Path(output).resolve()
    if output==root or root.is_relative_to(output) or output.is_relative_to(root/'web'):raise ValueError('Choose a separate export directory outside the web assets.')
    output.mkdir(parents=True,exist_ok=True)
    shutil.copytree(root/'web',output,dirs_exist_ok=True,ignore=shutil.ignore_patterns('__pycache__','*.pyc'))
    (output/'vendor/metamath/typesetting.json').unlink(missing_ok=True)
    (output/'python').mkdir(exist_ok=True)
    for name in MODULES:shutil.copy2(root/name,output/'python'/name)
    for name in SUPPORT_MODULES:
        shutil.copy2(root/name,output/'python'/name)
        (output/'vendor').mkdir(exist_ok=True)
        shutil.copy2(root/name,output/'vendor'/name)
    (output/'databases').mkdir(exist_ok=True)
    from native_html import folder_catalog
    typesetting=folder_catalog(root)
    # Include display inputs and renderer changes in the immutable browse URL.
    browse_version=hashlib.sha256(json.dumps(typesetting,sort_keys=True).encode())
    for relative in ('web/metamath-html.js','web/vendor/metamath/build-provenance.json',
                     'native_html.py','browser.py','tools/export_native_pages.cjs','build_static_site.py'):
        browse_version.update((Path(__file__).parent/relative).read_bytes())
    manifest=[]
    from urllib.parse import quote
    def write_json(path,raw):
        if compress:
            path=path.with_suffix(path.suffix+'.gz')
            path.write_bytes(gzip.compress(raw,mtime=0))
        else:path.write_bytes(raw)
        return path
    for path in sorted(p for p in root.iterdir() if p.is_file() and p.suffix.lower()=='.mm'):
        bundle=database_bundle(root,path.name)
        bundle_bytes=json.dumps(bundle).encode('utf-8')
        digest=hashlib.sha256(bundle_bytes).hexdigest()
        target=write_json(output/'databases'/(path.name+'-'+digest+'.json'),bundle_bytes)
        manifest.append(dict(name=path.name,bundle='databases/'+quote(target.name,safe='')))
        if compress:manifest[-1]['encoding']='gzip'
        revision=browse_version.copy()
        revision.update(bundle_bytes)
        browse='browse/'+revision.hexdigest()
        export_browse(root,path,output/browse,typesetting)
        manifest[-1]['browse']=browse+'/'
    from published_audits import published_audits,report_bytes
    saved=published_audits(root,[item['name'] for item in manifest])
    for item in manifest:
        if item['name'] in saved:
            audit=saved[item['name']];(output/'audits').mkdir(exist_ok=True)
            exported='audit-'+audit['sha256']+'.json'
            target=write_json(output/'audits'/exported,report_bytes(root/audit['file']))
            item['audit']={**{key:value for key,value in audit.items() if key!='encoding'},'url':'audits/'+target.name}
            if compress:item['audit']['encoding']='gzip'
    (output/'databases.json').write_text(json.dumps(dict(databases=manifest,typesetting=typesetting),indent=2),encoding='utf-8')
    (output/'.nojekyll').touch()
    return manifest


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--output',required=True)
    parser.add_argument('--compress',action='store_true',help='Gzip database bundles and prepared reports for static hosting.')
    args=parser.parse_args();items=export(Path(__file__).parent,args.output,args.compress)
    print('Static site exported with',len(items),'website-folder databases. Serve this folder over HTTP(S).')
    for item in items:print(item['name']+(': prepared audit '+item['audit']['file'] if 'audit' in item else ': audit computed in the visitor browser'))

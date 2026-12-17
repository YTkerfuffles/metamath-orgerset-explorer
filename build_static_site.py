"""Export the browser-local explorer and every root .mm database to a static site."""
from pathlib import Path
import argparse,gzip,hashlib,json,shutil
from verification import inventory

MODULES=('browser.py','definition_audit.py','certificates.py','derivations.py','explanation.py','definition_usage.py','verification.py','audit_page.py','browser_runtime.py','native_html.py','browser_lalr.py','essential_trace.py','restricted.py','audit_proofs.py')
SUPPORT_MODULES=('audit_compatibility.py',)


def database_bundle(root,name):
    root=Path(root).resolve()
    if Path(name).name!=name or Path(name).suffix.lower()!='.mm':raise ValueError('Choose a root .mm database.')
    sources=inventory(root/name,root)
    return dict(main=name,files={p.relative_to(root).as_posix():raw.decode('utf-8') for p,raw in sources.items()})


def publication_key(root):
    """Cover render inputs including included files with arbitrary extensions."""
    root = Path(root).resolve()
    inputs = {p for p in root.iterdir() if p.is_file() and
              p.name.lower().endswith(('.py','.json','.json.gz'))}
    for path in root.iterdir():
        if path.is_file() and path.suffix.lower()=='.mm':
            inputs.update(inventory(path,root))
    inputs.update((root/'web/native-assets').rglob('*'))
    inputs.update(root/name for name in (
        'tools/publication-index.h','web/vendor/metamath/metamath-source.zip',
        'web/vendor/mmverify.py','web/vendor/lark.whl'))
    digest = hashlib.sha256()
    for path in sorted(inputs):
        if path.is_file():
            digest.update(path.relative_to(root).as_posix().encode()+b'\0')
            digest.update(hashlib.sha256(path.read_bytes()).digest())
    return digest.hexdigest()


def export(root,output,compress=False,*,statements=False,renderer=None,cache_key=None):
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
    (output/'.nojekyll').touch()
    if cache_key:
        if not statements or not compress or cache_key!=publication_key(root):
            raise ValueError('Cached publication key must match current data and renderer')
        cached = output/'databases.json'
        if cached.is_file():
            restored=json.loads(cached.read_bytes())
            if restored.get('publication_key')!=cache_key:
                raise ValueError('Cached pages do not match current database')
            print('Reusing native pages and audit views. Updated all browser code.')
            return restored['databases']
    manifest=[]
    from urllib.parse import quote
    def write_json(path,raw):
        if compress:
            path=path.with_suffix(path.suffix+'.gz')
            path.write_bytes(gzip.compress(raw,compresslevel=5,mtime=0))
        else:path.write_bytes(raw)
        return path
    for path in sorted(p for p in root.iterdir() if p.is_file() and p.suffix.lower()=='.mm'):
        bundle=database_bundle(root,path.name)
        bundle_bytes=json.dumps(bundle).encode('utf-8')
        digest=hashlib.sha256(bundle_bytes).hexdigest()
        target=write_json(output/'databases'/(path.name+'-'+digest+'.json'),bundle_bytes)
        manifest.append(dict(name=path.name,bundle='databases/'+quote(target.name,safe='')))
        if compress:manifest[-1]['encoding']='gzip'
    from published_audits import published_audits,report_bytes
    from native_html import folder_catalog
    typesetting=folder_catalog(root)
    saved=published_audits(root,[item['name'] for item in manifest])
    for item in manifest:
        if item['name'] in saved:
            audit=saved[item['name']];(output/'audits').mkdir(exist_ok=True)
            exported='audit-'+audit['sha256']+'.json'
            raw=report_bytes(root/audit['file'])
            target=write_json(output/'audits'/exported,raw)
            item['audit']={**{key:value for key,value in audit.items() if key!='encoding'},'url':'audits/'+target.name}
            if compress:item['audit']['encoding']='gzip'
            if (item['name']=='orgerset.mm' and (root/'web/mobile-worker.js').is_file()
                    and audit['backend']=='browser'):
                from mobile import publish_native_input
                from browser import Database
                from published_views import publish_views
                db=Database(root/item['name'],root)
                item['native_input']=publish_native_input(root,output,item,typesetting,db,statements=statements,renderer=renderer)
                item['audit']['views']=publish_views(root,output,item,db,raw)
                item['audit']['download_sha256']=hashlib.sha256(target.read_bytes()).hexdigest()
                del db
    public=dict(databases=manifest,typesetting=typesetting)
    if cache_key:public['publication_key']=cache_key
    (output/'databases.json').write_text(json.dumps(public,indent=2),encoding='utf-8')
    return manifest


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--output',required=True)
    parser.add_argument('--compress',action='store_true',help='Gzip database bundles and prepared reports for static hosting.')
    parser.add_argument('--statements',action='store_true',help='Generate all native statement pages for publication (requires a C compiler).')
    parser.add_argument('--cache-key',help='Reuse a matching compressed, pre-rendered publication from the Pages cache.')
    args=parser.parse_args();items=export(Path(__file__).parent,args.output,args.compress,statements=args.statements,cache_key=args.cache_key)
    print('Static site exported with',len(items),'website-folder databases. Serve this folder over HTTP(S).')
    for item in items:print(item['name']+(': prepared audit '+item['audit']['file'] if 'audit' in item else ': audit computed in the visitor browser'))

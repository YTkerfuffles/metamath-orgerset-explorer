"""Export the browser-local explorer and every root .mm database to a static site."""
from pathlib import Path
import argparse,gzip,hashlib,json,shutil,tempfile
from verification import inventory

MODULES=('browser.py','definition_audit.py','certificates.py','derivations.py','explanation.py','definition_usage.py','verification.py','audit_page.py','browser_runtime.py','native_html.py','browser_lalr.py','essential_trace.py')
SUPPORT_MODULES=('audit_compatibility.py',)
SPLIT_RUNTIME_FILES={'pyodide.asm.wasm':'application/wasm', 'python_stdlib.zip':'application/zip'}
LOW_MEMORY_MODULES=('audit_compatibility.py','browser.py','browser_runtime.py','native_html.py')


def standard_module(root,name):
    snapshot=root/'web'/'standard-python'/name
    return snapshot if snapshot.is_file() else root/name


def publish_parts(path,revision=''):
    parts=[]
    with path.open('rb') as stream:
        for index,part in enumerate(iter(lambda:stream.read(512*1024),b''),1):
            part_target=path.with_name(f'{path.name}{revision}.{index}.bin')
            part_target.write_bytes(part)
            parts.append(part_target.name)
    return parts


def database_bundle(root,name):
    root=Path(root).resolve()
    if Path(name).name!=name or Path(name).suffix.lower()!='.mm':raise ValueError('Choose a root .mm database.')
    sources=inventory(root/name,root)
    return dict(main=name,files={p.relative_to(root).as_posix():raw.decode('utf-8') for p,raw in sources.items()})


def publish_native_input(root,output,item,typesetting):
    from browser import Database
    from native_html import prepare

    signature=hashlib.sha256(json.dumps([item['bundle'],typesetting],sort_keys=True).encode())
    for name in ('browser.py','native_html.py'):
        signature.update((root/name).read_bytes())
    revision=signature.hexdigest()
    cache=root/'published'/'native-input-cache'/revision
    metadata=cache/'sizes.json'
    if metadata.is_file():
        sizes=json.loads(metadata.read_text())
    else:
        cache.mkdir(parents=True,exist_ok=True)
        print('Preparing native browser input:',item['name'],flush=True)
        main=root/item['name']
        with tempfile.TemporaryDirectory(dir=cache) as directory:
            scratch=Path(directory)
            database=Database(main,main.parent)
            source=Path(prepare(database,directory,typesetting)).read_bytes()
            index=json.dumps([(s.label,s.kind,s.description.casefold()) for s in database.assertions],
                             separators=(',',':')).encode('utf-8')
            files={'source.mm':source,'index.json':index}
            sizes={name:len(data) for name,data in files.items()}
            for name,data in files.items():
                compressed=scratch/(name+'.gz')
                compressed.write_bytes(gzip.compress(data,compresslevel=4,mtime=0))
                compressed.replace(cache/compressed.name)
            sizes_file=scratch/metadata.name
            sizes_file.write_text(json.dumps(sizes),encoding='utf-8')
            sizes_file.replace(metadata)

    result={}
    for field,name in (('source','source.mm'),('index','index.json')):
        target=output/'databases'/('native-'+revision+'-'+name+'.gz')
        shutil.copy2(cache/(name+'.gz'),target)
        result[field]=dict(size=sizes[name],parts=['databases/'+part for part in publish_parts(target)])
        target.unlink()
    return result


def export(root,output,compress=False):
    root=Path(root).resolve();output=Path(output).resolve()
    if output==root or root.is_relative_to(output) or output.is_relative_to(root/'web'):raise ValueError('Choose a separate export directory outside the web assets.')
    output.mkdir(parents=True,exist_ok=True)
    shutil.copytree(root/'web',output,dirs_exist_ok=True,ignore=shutil.ignore_patterns('__pycache__','*.pyc','standard-python'))
    runtime_dir=output/'vendor/pyodide'
    if all((runtime_dir/name).is_file() for name in SPLIT_RUNTIME_FILES):
        runtime_parts={}
        for name,content_type in SPLIT_RUNTIME_FILES.items():
            path=runtime_dir/name
            revision='-'+hashlib.sha256(path.read_bytes()).hexdigest()[:16]
            runtime_parts[name]=dict(size=path.stat().st_size,content_type=content_type,parts=publish_parts(path,revision))
        (runtime_dir/'runtime-parts.json').write_text(json.dumps(runtime_parts),encoding='utf-8')
    (output/'vendor/metamath/typesetting.json').unlink(missing_ok=True)
    (output/'python').mkdir(exist_ok=True)
    for name in MODULES:shutil.copy2(standard_module(root,name),output/'python'/name)
    for name in SUPPORT_MODULES:
        shutil.copy2(standard_module(root,name),output/'python'/name)
        (output/'vendor').mkdir(exist_ok=True)
        shutil.copy2(standard_module(root,name),output/'vendor'/name)
    (output/'low-memory-python').mkdir(exist_ok=True)
    for name in LOW_MEMORY_MODULES:shutil.copy2(root/name,output/'low-memory-python'/name)
    (output/'databases').mkdir(exist_ok=True)
    manifest=[]
    from urllib.parse import quote
    def write_payload(path,raw):
        if compress:
            path=path.with_suffix(path.suffix+'.gz')
            path.write_bytes(gzip.compress(raw,mtime=0))
        else:path.write_bytes(raw)
        return path
    for path in sorted(p for p in root.iterdir() if p.is_file() and p.suffix.lower()=='.mm'):
        bundle=database_bundle(root,path.name)
        bundle_bytes=json.dumps(bundle).encode('utf-8')
        digest=hashlib.sha256(bundle_bytes).hexdigest()
        target=write_payload(output/'databases'/(path.name+'-'+digest+'.json'),bundle_bytes)
        source_files=[]
        for name,source in bundle['files'].items():
            raw=source.encode('utf-8')
            source_target=output/'databases'/('source-'+hashlib.sha256(raw).hexdigest()+'.mm')
            source_target=write_payload(source_target,raw)
            parts=['databases/'+part for part in publish_parts(source_target)]
            source_files.append(dict(name=name,url='databases/'+source_target.name,size=len(raw),parts=parts))
        manifest.append(dict(name=path.name,bundle='databases/'+quote(target.name,safe=''),source_files=source_files))
        if compress:manifest[-1]['encoding']='gzip'
    from published_audits import browser_version,published_audits,report_bytes
    saved=published_audits(root,[item['name'] for item in manifest])
    standard=browser_version(root,standard=True) if saved else None
    for item in manifest:
        if item['name'] in saved:
            audit=saved[item['name']];(output/'audits').mkdir(exist_ok=True)
            exported='audit-'+audit['sha256']+'.json'
            target=write_payload(output/'audits'/exported,report_bytes(root/audit['file']))
            item['audit']={**{key:value for key,value in audit.items() if key!='encoding'},'url':'audits/'+target.name}
            item['audit'].update(compatibility=standard,low_memory_compatibility=audit['compatibility'])
            if compress:item['audit']['encoding']='gzip'
    from native_html import folder_catalog
    typesetting=folder_catalog(root)
    if (root/'web'/'low-memory-browser-worker.js').is_file():
        for item in manifest:
            try:item['native_input']=publish_native_input(root,output,item,typesetting)
            except ValueError as error:print(f"Preparing {item['name']} in the browser instead: {error}")
    published=dict(databases=manifest,typesetting=typesetting)
    (output/'databases.json').write_text(json.dumps(published,indent=2),encoding='utf-8')
    index=output/'index.html'
    if index.is_file():
        from html import escape
        options=''.join(f'<option value="default:{escape(item["name"],quote=True)}">{escape(item["name"])}</option>'
                        for item in manifest)
        embedded=json.dumps(published,separators=(',',':')).replace('<','\\u003c')
        html=index.read_text(encoding='utf-8')
        html=html.replace('<!-- Published database options -->',options)
        html=html.replace('<script type="application/json" id="published-databases"></script>',
                          '<script type="application/json" id="published-databases">'+embedded+'</script>')
        index.write_text(html,encoding='utf-8')
    (output/'.nojekyll').touch()
    return manifest


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--output',required=True)
    parser.add_argument('--compress',action='store_true',help='Gzip database bundles and prepared reports for static hosting.')
    args=parser.parse_args();items=export(Path(__file__).parent,args.output,args.compress)
    print('Static site exported with',len(items),'website-folder databases. Serve this folder over HTTP(S).')
    for item in items:print(item['name']+(': prepared audit '+item['audit']['file'] if 'audit' in item else ': audit computed in the visitor browser'))

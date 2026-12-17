"""Find publisher-provided reports matching current sources and checker files."""
from pathlib import Path
import gzip,hashlib,json
from browser_runtime import report_main,validate_report
from verification import inventory

_metadata={}

def report_bytes(path):
    path=Path(path)
    raw=path.read_bytes()
    return gzip.decompress(raw) if path.name.lower().endswith('.json.gz') else raw

def browser_version(root):
    from build_static_site import MODULES
    root=Path(root)
    return dict(audit_implementation=hashlib.sha256(b''.join((root/name).read_bytes() for name in MODULES)).hexdigest(),
                verifier_hashes={name:hashlib.sha256((root/'web/vendor'/name).read_bytes()).hexdigest() for name in ('mmverify.py','lark.whl')})

def native_implementation(root):
    """Keep the launcher's server identity and native producer checks in sync."""
    names=('definition_audit.py','browser.py','site_server.py','audit_page.py',
           'published_audits.py','browser_runtime.py','build_static_site.py',
           'certificates.py','derivations.py','explanation.py','definition_usage.py',
           'verification.py','restricted.py','audit_proofs.py','tools/metamath.exe','tools/mmj2.jar')
    return hashlib.sha256(b''.join((root/name).read_bytes() for name in names)).hexdigest()

def native_version(root):
    try:return dict(audit_implementation=native_implementation(root),
                    verifier_hashes={name:hashlib.sha256((root/'tools'/name).read_bytes()).hexdigest() for name in ('metamath.exe','mmj2.jar')})
    except OSError:return None

def metadata(raw):
    digest=hashlib.sha256(raw).hexdigest()
    if digest not in _metadata:
        report=json.loads(raw)
        if isinstance(report,dict) and report.get('format')=='metamath-browser-saved-audit-v1':report=json.loads(report['report_json'])
        # A file in the publisher's directory uses the publisher's trust
        # boundary, including when it was exported in a private-save envelope.
        try:validate_report(report)
        except ValueError:return None
        result={key:report.get(key) for key in ('audit_implementation','verifier_hashes','sources','source_main')}
        if len(_metadata)>=8:_metadata.clear()
        _metadata[digest]=result
    return digest,_metadata[digest]

def published_audits(root,names):
    root=Path(root).resolve();paths=sorted(path for path in root.iterdir() if path.is_file() and (path.suffix.lower()=='.json' or path.name.lower().endswith('.json.gz')))
    if not paths:return {}
    browser=browser_version(root);native=native_version(root);candidates=[]
    from audit_compatibility import compatible_versions
    allowed=[('browser',browser),('native',native)]+compatible_versions(browser,native)
    for path in paths:
        try:
            info=metadata(report_bytes(path))
            if info:
                digest,report=info
                version={key:report[key] for key in ('audit_implementation','verifier_hashes')}
                for backend,expected in allowed:
                    if expected is not None and version==expected:
                        candidates.append((path.relative_to(root).as_posix(),digest,report,backend));break
        except (ValueError,KeyError,TypeError,AttributeError,OSError,EOFError):continue
    result={}
    for name in names:
        try:sources={path.relative_to(root).as_posix():hashlib.sha256(raw).hexdigest() for path,raw in inventory(root/name,root).items()}
        except (ValueError,OSError):continue
        for file,digest,report,backend in candidates:
            claimed=report['sources']
            if not isinstance(claimed,dict):continue
            normalized={key.replace('\\','/'):value for key,value in claimed.items() if isinstance(key,str)}
            if len(normalized)!=len(claimed) or normalized!=sources or report_main(report,backend)!=name:continue
            result[name]=dict(file=file,sha256=digest,source_main=name,backend=backend,
                              compatibility=browser,audit_implementation=report['audit_implementation'],verifier_hashes=report['verifier_hashes'])
            if file.lower().endswith('.json.gz'):result[name]['encoding']='gzip'
            break
    return result

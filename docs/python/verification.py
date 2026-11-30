"""Verify one immutable source image; never combine checks from revisions."""
from pathlib import Path
import hashlib
import os
import re
import shutil
import subprocess
import tempfile


def inventory(source,root):
    root=Path(root).resolve();files={}
    def visit(path):
        path=Path(path).resolve()
        if not path.is_relative_to(root):raise ValueError('Include outside the database folder: '+str(path))
        if path in files:return
        raw=path.read_bytes();files[path]=raw
        bare=re.sub(rb'\$\([\s\S]*?\$\)',b'',raw)
        for match in re.finditer(rb'(?<!\S)\$\[\s+(\S+)\s+\$\](?!\S)',bare):
            visit(root/match[1].decode('utf-8'))
    visit(source)
    return files


def fingerprint(source,root):
    root=Path(root).resolve()
    files=inventory(source,root)
    data=[(str(p.relative_to(root)),hashlib.sha256(raw).hexdigest()) for p,raw in sorted(files.items())]
    return hashlib.sha256(repr((str(Path(source).resolve().relative_to(root)),data)).encode()).hexdigest()[:24]


def snapshot(source,root,directory):
    from browser import TOKEN
    root=Path(root).resolve();files=inventory(source,root);seen=set();parts=[]
    target=Path(directory)/'definition-audit-source.mm'
    output=target.open('w',encoding='utf-8')
    def emit(token):
        parts.append(token)
        if len(parts)>=128:
            output.write(' '.join(parts)+'\n');parts.clear()
    def expand(path):
        path=Path(path).resolve()
        if path in seen:return
        seen.add(path)
        tokens=iter(TOKEN.finditer(files[path].decode('utf-8-sig')))
        for match in tokens:
            token=match.group()
            if token=='$[':
                try:name=next(tokens).group();end=next(tokens).group()
                except StopIteration:raise ValueError('Incomplete include in '+str(path))
                if end!='$]':raise ValueError('Malformed include in '+str(path))
                include=(root/name).resolve()
                if include not in files:raise ValueError('Include changed while taking snapshot')
                expand(include)
            else:emit(token)
    try:
        expand(source)
        if parts:output.write(' '.join(parts)+'\n')
    finally:output.close()
    return target,{str(p.relative_to(root)):hashlib.sha256(raw).hexdigest() for p,raw in files.items()}


def unchanged(sources,root):
    root=Path(root).resolve()
    return all((root/name).is_file() and hashlib.sha256((root/name).read_bytes()).hexdigest()==digest
               for name,digest in sources.items())


def java_executable():
    configured=os.environ.get('METAMATH_JAVA')
    if configured and Path(configured).is_file():return configured
    candidates=[]
    for base in (os.environ.get('ProgramFiles','C:/Program Files'),os.environ.get('ProgramFiles(x86)','C:/Program Files (x86)')):
        candidates.extend(Path(base).glob('Java/*/bin/java.exe'))
    return str(sorted(candidates)[0]) if candidates else shutil.which('java')


def verify_source(source,directory,tools):
    source=Path(source).resolve();directory=Path(directory).resolve();tools=Path(tools).resolve()
    flags=getattr(subprocess,'CREATE_NO_WINDOW',0)
    proof=dict(status='not verified',detail='Native verifier unavailable.')
    grammar=dict(status='not verified',detail='Java and mmj2 LR grammar verifier are required.')
    hashes={}
    engine=tools/'metamath.exe'
    if engine.exists():
        hashes['metamath.exe']=hashlib.sha256(engine.read_bytes()).hexdigest()
        try:
            commands=['set scroll continuous','read "'+source.as_posix()+'"','verify proof *','quit']
            result=subprocess.run([str(engine)],cwd=directory,input='\n'.join(commands)+'\n',text=True,
                                  stdout=subprocess.PIPE,stderr=subprocess.STDOUT,creationflags=flags,timeout=600)
            (directory/'definition-audit-verification.log').write_text(result.stdout,encoding='utf-8')
            passed=(result.returncode==0 and 'No errors were found.' in result.stdout
                    and 'All proofs in the database were verified' in result.stdout and '?Error' not in result.stdout)
            proof=dict(status='passed' if passed else 'FAILED',detail='Native VERIFY PROOF * on the immutable source image.' if passed else 'Native proof verification failed; see definition-audit-verification.log.')
        except (OSError,subprocess.TimeoutExpired) as error:proof['detail']=str(error)
    java=java_executable();jar=tools/'mmj2.jar'
    if java and jar.exists():
        hashes['mmj2.jar']=hashlib.sha256(jar.read_bytes()).hexdigest()
        runparms=directory/'definition-audit-grammar.txt'
        # LoadFile resets mmj2's parser setting; select LR only after loading.
        runparms.write_text('LoadFile,'+source.as_posix()+'\nSetParser,mmj.verify.LRParser\nParse,*\nVerifyParse,*\n',encoding='utf-8')
        try:
            with tempfile.TemporaryDirectory(prefix='grammar-session-',dir=directory) as session:
                (Path(session)/'macros').mkdir()
                result=subprocess.run([java,'-Djava.awt.headless=true','-Xmx1024m','-jar',str(jar),str(runparms),'n',session,str(directory)],
                                      cwd=directory,stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,
                                      creationflags=flags,timeout=600)
            (directory/'definition-audit-grammar.log').write_text(result.stdout,encoding='utf-8')
            diagnostics=re.findall(r'\b[A-Z]-[A-Z]{2}-\d{4}\b',result.stdout)
            unexpected=[code for code in diagnostics if code not in {'I-UT-0015','I-MA-0001'}]
            passed=(result.returncode==0 and 'Command #4 = VerifyParse,*' in result.stdout
                    and not unexpected and 'Exception' not in result.stdout)
            grammar=dict(status='passed' if passed else 'FAILED',detail='mmj2 LR grammar construction, Parse * and VerifyParse * on the same immutable source.' if passed else 'Grammar verification failed; see definition-audit-grammar.log.',diagnostics=unexpected)
        except (OSError,subprocess.TimeoutExpired) as error:grammar['detail']=str(error)
    return dict(proof_verification=proof,grammar_verification=grammar,verifier_hashes=hashes)


def gate(report):
    reasons=[]
    if report.get('proof_verification',{}).get('status')!='passed':reasons.append('Proof verification has not passed')
    if report.get('grammar_verification',{}).get('status')!='passed':reasons.append('Grammar verification has not passed')
    reasons.extend(report.get('global_issues',[]))
    report['verification_obligations']=reasons
    report['certificate_verified']=not reasons
    if reasons:
        for binding in report.get('bindings',[])+report.get('binding_checks',[]):
            if binding.get('certificate_status','').startswith('Proved'):binding['certificate_status']='Verification blocked'
        for row in report['definitions']:
            if row['status']=='certified':
                row['status']='blocked';row['obligations']=list(reasons)
        report['certificate_counts']={k:sum(r['status']==k for r in report['definitions']) for k in ('certified','exception','blocked')}
        report['counts'].update(satisfied=0,justified=0,blocked=report['certificate_counts']['blocked'])
    return report

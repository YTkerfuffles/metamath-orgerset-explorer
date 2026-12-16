"""Publish Metamath's own ALT_HTML pages without executing proofs on phones."""
from pathlib import Path
import os
import shutil
import subprocess
import zipfile


def change(text, before, after):
    if text.count(before) != 1:
        raise ValueError('Unexpected Metamath source near '+before[:70])
    return text.replace(before, after)


def prepare_renderer(root, folder):
    """Use the pinned renderer sources and share the per-proof index across pages."""
    folder.mkdir(exist_ok=True)
    with zipfile.ZipFile(root/'web/vendor/metamath/metamath-source.zip') as archive:
        for name in archive.namelist():
            if name.startswith('src/') and name.endswith(('.h','.c')):
                (folder/Path(name).name).write_bytes(archive.read(name))
    shutil.copyfile(root/'tools/publication-index.h', folder/'publication-index.h')
    cmds = folder/'mmcmds.c'
    text = cmds.read_text(encoding='utf-8')
    text = change(text, 'static void buildUsageIndex(void) {',
        '#include "publication-index.h"\nstatic void buildUsageIndex(void) {\n  prepareTraces();')
    text = change(text, 'long steps = nmbrLen(proof);',
        'long steps = nmbrLen(proof);\n    recordTrace(stmt,proof,steps);')
    text = change(text, '      buildUsageIndex();',
        '      buildUsageIndex();\n      if (!usageIndex) exit(5);')
    start = text.index('      traceProofWork(statemNum,')
    end = text.index('      if ((signed)(strlen(statementUsedFlags))', start)
    text = text[:start]+'      showTrace(statemNum,&statementUsedFlags);\n'+text[end:]
    # Only axioms can be flagged by the syntax hints or the two assumption lists.
    start, end = text.index('// End of syntax hints section'), text.index('// End of axiom list')
    part=text[start:end]
    loop='for (long stmt = 1; stmt <= g_statements; stmt++) {'
    if part.count(loop)!=3:
        raise ValueError('Unexpected list loops in renderer')
    text=text[:start]+part.replace(loop,'for (long aidx=0; aidx<nAxioms; aidx++) {\n        long stmt=axioms[aidx];')+text[end:]
    text=change(text,'    for (long user = statement + 1; user <= g_statements; user++) {',
        '    for (size_t k=0; k<usageIndex[statement].count; k++) {\n      long user=usageIndex[statement].statements[k];')
    # Use compact axiom offsets. Allocating four arrays the length of the
    # database per page would write hundreds of gigabytes during one build.
    start=text.index('// Create list of syntax statements used')
    end=text.index('// End of axiom list', start)
    fragment=text[start:end].replace('statementUsedFlags[stmt]', 'statementUsedFlags[ordinal[stmt]]')
    text=text[:start]+fragment.replace('g_statements + 1','nAxioms')+text[end:]
    # writeUsedBy already walks the exact list in source order.
    start=text.index('    let(&flags, string(g_statements')
    end=text.index('    return flags;',start)
    text=text[:start]+'''    let(&flags, usageIndex[statement].count ? "Y" : "N");
'''+text[end:]
    text=change(text,"      if (flags[user] != 'Y') continue;",'')
    # Source line numbers are printed in the terminal view only. Seeking
    # from byte zero for every theorem makes a complete HTML build quadratic.
    text=change(text,'    assignStmtFileAndLineNum(showStmt);',
                     '    if (!htmlFlag) assignStmtFileAndLineNum(showStmt);')
    cmds.write_text(text, encoding='utf-8')
    # Pipe the native output directly to the packer. Individual filenames
    # can collide on case-insensitive filesystems. Leave the index pages alone.
    main=folder/'metamath.c'
    text=main.read_text(encoding='utf-8')
    text=change(text,'int main(int argc, char *argv[]) {',r'''
#ifdef _WIN32
#include <io.h>
#include <fcntl.h>
#else
#include <unistd.h>
#endif
static FILE *pageStream;
int main(int argc, char *argv[]) {
#ifdef _WIN32
  _setmode(_fileno(stdout), _O_BINARY);
#endif
  pageStream=fdopen(dup(fileno(stdout)), "wb");
  if (!pageStream || !freopen("output.log", "w", stdout)) return 6;
  setvbuf(pageStream, NULL, _IOFBF, 65536);
''')
    text=change(text,'        g_texFilePtr = fSafeOpen(g_texFileName, "w", noVersioning);',
        '        g_texFilePtr = s>0 ? pageStream : fSafeOpen(g_texFileName, "w", noVersioning);')
    text=change(text,'        printTexTrailer(1); // texHeaderFlag\n        fclose(g_texFilePtr);',
        '        printTexTrailer(1); // texHeaderFlag\n        if (s>0) fputc(0,pageStream); else fclose(g_texFilePtr);')
    text=change(text,'      for (s = s + 0; s <= g_statements; s++) {',
        '      for (s = s + 0; s <= g_statements; s++) {\n        if (s==-1) continue;')
    marker='        q = 1; // Flag that at least one matching statement was found'
    text=text.replace(marker, """        if (s>0 && getenv("MM_JOBS") &&
            ((g_Statement[s].pinkNumber-1)/256) % atol(getenv("MM_JOBS")) != atol(getenv("MM_JOB"))) continue;
"""+marker,1)
    main.write_text(text,encoding='utf-8')


def compile_renderer(root, work):
    sources = work/'renderer'
    prepare_renderer(root, sources)
    binary = work/('render.exe' if os.name=='nt' else 'render')
    compiler = os.environ.get('CC', 'cc')
    subprocess.run([compiler, '-O3', '-DINLINE=inline', '-DMM_BROWSER_PAGE_INDEXES',
                    *map(str,sorted(sources.glob('*.c'))), '-lm', '-o', str(binary)], check=True)
    return binary


def documents(stream):
    """Bound memory by a single native page, even for a multi-GB export."""
    pending = bytearray()
    while block := stream.read(256*1024):
        parts = block.split(b'\0')
        for piece in parts[:-1]:
            pending.extend(piece)
            if not pending[-128:].rstrip().lower().endswith(b'</html>'):
                raise ValueError('Incomplete native statement')
            yield pending
            pending = bytearray()
        pending.extend(parts[-1])
    if pending:
        raise ValueError('Truncated native statement stream')


def render_worker(job, jobs, binary, root, source, name, assertions, packed):
    work = source.parent/f'job-{job}'
    work.mkdir()
    for path in (root/'web/native-assets').glob('*.html'):
        shutil.copyfile(path, work/path.name)
    shutil.copyfile(source, work/name)
    commands = ['set scroll continuous', f'read "{name}"']
    if not job:
        commands.append('write theorem_list /alt_html /no_versioning')
    commands += ['show statement * /alt_html /no_versioning', 'exit']
    environment = dict(os.environ, MM_JOB=str(job), MM_JOBS=str(jobs))
    groups = []
    # The native jobs are interleaved in runs of 256 to balance short early
    # proofs with larger late ones. No group crosses a run boundary.
    with subprocess.Popen([binary], cwd=work, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, env=environment) as process:
        try:
            process.stdin.write(('\n'.join(commands)+'\n').encode())
            process.stdin.close()
            pages = documents(process.stdout)
            for start in range(256*job, len(assertions), 256*jobs):
                group = bytearray()
                end = min(start+256,len(assertions))
                for i in range(start,end):
                    data = next(pages, None)
                    label = assertions[i].label
                    if not data or b'<TITLE>'+label.encode()+b' - ' not in data[:4096]:
                        raise ValueError(f'Expected native statement {i+1}: {label}')
                    if group and len(group)+len(data) > 1024*1024:
                        groups.append((i,packed(bytes(group))))
                        group.clear()
                    if group:
                        group.append(0)
                    group.extend(data)
                groups.append((end,packed(bytes(group))))
                if not job and (start//(256*jobs))%8==0:
                    print(f'Native statement pages through batch {end:,}/{len(assertions):,}',flush=True)
            if next(pages,None) is not None:
                raise ValueError('Unexpected extra pages')
            if process.wait():
                raise ValueError(f'Native renderer exited with {process.returncode}')
        except BaseException:
            process.kill()
            log=work/'output.log'
            if log.exists():
                print(log.read_bytes()[-1500:].decode('utf-8','replace'),flush=True)
            raise
    return groups


def publish_statements(root, source, item, result, db, packed, index, renderer=None):
    from concurrent.futures import ThreadPoolExecutor
    binary = Path(renderer).resolve() if renderer else compile_renderer(root, source.parent)
    jobs = min(3,os.cpu_count() or 1,(len(db.assertions)+255)//256)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        tasks=[pool.submit(render_worker,j,jobs,binary,root,source,item['name'],db.assertions,packed)
               for j in range(jobs)]
        groups=sorted(entry for task in tasks for entry in task.result())
    result['statements']=index(dict(bundle=item['bundle'],labels=result['labels'],groups=groups))
    result['pages']={p.name:packed(p.read_bytes()) for p in sorted((source.parent/'job-0').glob('mm*.html'))
                     if p.name not in ('mmset.html','mmhil.html','mmbiblio.html')}

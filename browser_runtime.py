"""Browser-local database views and audits, also executable by regression tests.

Inputs are data in a private virtual filesystem. No user source is executed.
The certificate kernel is identical to the local-server kernel. Proofs are
checked by the bundled mmverify.py; a strict LALR table establishes grammar
unambiguity, followed by a typed parse of every statement in source order.
"""
from pathlib import Path,PurePosixPath
import hashlib,io,json,sys,tempfile,time
from browser import Database
from definition_audit import Audit,Grammar,TYPES
from certificates import certify
from verification import snapshot,gate

_temporary=None
_db=None
_report=None
_render_temporary=None
_restored=False
_essential_trace=None


def safe_name(name):
    if not isinstance(name,str) or not name or '\\' in name or ':' in name or '\x00' in name:
        raise ValueError('Use relative file names with / separators.')
    path=PurePosixPath(name)
    if path.is_absolute() or any(x in ('..','.') for x in name.split('/')) or '' in name.split('/'):
        raise ValueError('File paths must stay inside the selected database folder: '+name)
    return str(path)


def load_database(files,main,available_typesetting=(),typesetting_sources=None,progress=lambda message:None):
    global _temporary,_db,_report,_render_temporary,_restored,_essential_trace
    _db=None;_report=None;_essential_trace=None;_restored=False
    if _temporary:_temporary.cleanup()
    if _render_temporary:_render_temporary.cleanup()
    _temporary=tempfile.TemporaryDirectory(prefix='visitor-mm-')
    root=Path(_temporary.name)
    main=safe_name(main)
    for index,(name,content) in enumerate(files.items(),1):
        progress('Opening database | Copying source file '+str(index)+'/'+str(len(files))+' · '+name)
        name=safe_name(name)
        target=root/name;target.parent.mkdir(parents=True,exist_ok=True)
        target.write_text(content,encoding='utf-8',newline='')
    if main not in files:raise ValueError('Choose the main .mm file.')
    # Resolve and confine every include before constructing a database.
    from verification import inventory
    include_root=(root/main).parent
    progress('Opening database | Checking include files…')
    inventory(root/main,include_root)
    class LoadingDatabase(Database):
        def _tokens(self,path):
            if getattr(self,'_reporting_tokens',False):
                yield from super()._tokens(path);return
            self._reporting_tokens=True;last=0;count=0
            try:
                for item in super()._tokens(path):
                    count+=1
                    if count%2048==0 and time.monotonic()-last>=.25:
                        last=time.monotonic()
                        progress('Opening database | Parsing '+item[1]+' · '+format(count,',')+' tokens, '+format(len(self.statements),',')+' statements read')
                    yield item
            finally:self._reporting_tokens=False
    progress('Opening database | Parsing source statements and proof references…')
    _db=LoadingDatabase(root/main,include_root)
    progress('Opening database | Parsed '+format(len(_db.statements),',')+' statements; preparing typesetting…')
    from native_html import prepare,catalog
    _render_temporary=tempfile.TemporaryDirectory(prefix='metamath-html-')
    return dict(main=main,assertions=len(_db.assertions),render_source_path=prepare(_db,_render_temporary.name,list(available_typesetting)+catalog(typesetting_sources or {}),progress),render_source_name=_db.path.name,
                assertion_labels=[s.label for s in _db.assertions])


def native_plan(action,query='',offset=0,label=None,filename=None):
    def statement_page(statement,**extra):
        index=statement.number-1
        assertions=_db.assertions
        return dict(native_page=statement.label+'.html',navigation=dict(label=statement.label,number=statement.number,kind=statement.kind,
            previous=assertions[index-1].label if index>0 else None,
            next=assertions[index+1].label if index+1<len(assertions) else None),**extra)
    if action=='statement':
        statement=_db.statements.get(label)
        if statement is None or statement.kind not in ('$a','$p'):raise ValueError('Unknown assertion: '+str(label))
        return statement_page(statement)
    if action=='native_page':
        import re
        if not re.fullmatch(r'mmtheorems[0-9]*\.html|mmdefinitions\.html|mmascii\.html',filename or ''):
            raise ValueError('Unknown Metamath index page')
        return dict(native_page=filename)
    if not query:return dict(native_page='mmtheorems.html')
    query=query.strip()
    if query in _db.statements and _db.statements[query].kind in ('$a','$p'):
        return statement_page(_db.statements[query])
    q=query.casefold()
    matches=[s for s in _db.assertions if q in s.label.casefold() or q in s.description.casefold()]
    if not matches:return dict(html='<p>No statements match this search.</p>')
    index=max(0,min(int(offset),len(matches)-1));statement=matches[index]
    return statement_page(statement,search=dict(query=query,index=index,count=len(matches),label=statement.label))


def verify_proofs(db,progress=lambda message:None):
    import mmverify
    import re
    mmverify.verbosity=0;mmverify.logfile=io.StringIO()
    total=sum(s.kind=='$p' for s in db.statements.values())
    # mmverify groups all floating hypotheses before all essential ones. A
    # different mandatory order changes both stack inputs and compressed codes.
    for statement in db.assertions:
        seen_essential=False
        for h in statement.hypotheses:
            if db.statements[h].kind=='$e':seen_essential=True
            elif seen_essential:
                raise ValueError('Unsupported interleaved mandatory hypotheses: '+statement.label)
    invalid_code=re.compile(r'[^A-Z]|[U-Y](?:Z|\Z)|^Z|ZZ')
    class ReportingVerifier(mmverify.MM):
        completed=0
        last_update=0
        def treat_compressed_proof(self,f_hyps,e_hyps,proof):
            # The bundled verifier checks hypothesis scope for normal proofs
            # only. Its compressed decoder also accepts non-digits as prefixes.
            end=proof.index(')')
            for name in proof[1:end]:
                if name not in self.labels:
                    raise ValueError('Unknown compressed proof label: '+name)
                kind,body=self.labels[name]
                if ((kind=='$f' and self.fs.lookup_f(body[1])!=name)
                        or (kind=='$e' and not any(frame.e_labels.get(tuple(body))==name for frame in self.fs))):
                    raise ValueError('Inactive compressed proof hypothesis: '+name)
            if invalid_code.search(''.join(proof[end+1:])):
                raise ValueError('Malformed compressed proof instructions')
            return super().treat_compressed_proof(f_hyps,e_hyps,proof)
        def verify(self,*args,**kwargs):
            result=super().verify(*args,**kwargs)
            self.completed+=1;now=time.monotonic()
            if now-self.last_update>=.25 or self.completed==total:
                self.last_update=now
                progress('Proofs verified: '+format(self.completed,',')+'/'+format(total,','))
            return result
    verifier=ReportingVerifier(None,None)
    # The snapshot filename itself can be a selected source or include.
    with tempfile.TemporaryDirectory(prefix='verify-mm-') as directory:
        source,sources=snapshot(db.path,db.root,directory)
        with source.open(encoding='utf-8') as file:verifier.read(mmverify.Toks(file))
    if verifier.completed!=total:raise ValueError('Proof verification count does not match the database')
    return sources


def verify_grammar(db,progress=lambda message:None,*,record_constructors=None):
    from itertools import product
    from lark.grammar import Rule,Terminal,NonTerminal
    from lark.common import ParserConf
    from lark.parsers.lalr_analysis import LALR_Analyzer
    from lark.parsers.lalr_analysis import Shift,Reduce
    grammar=Grammar(db);nts={t:NonTerminal('core_'+t) for t in sorted(TYPES)}
    rules=[];terminals={};shapes=set();metadata={};units={t:[] for t in nts}
    for typ,rhs,label in grammar.rules:
        if len(rhs)==1 and rhs[0][0]=='N':units[typ].append((rhs[0][1],label))
    # Inline every unit type conversion in argument positions. This is generic
    # (no cv or other constructor name is special). Unique conversion paths
    # give a reversible correspondence with the original typed syntax trees.
    reachable={}
    def conversions(typ,active=()):
        if typ in active:raise ValueError('Cyclic type-conversion grammar')
        if typ in reachable:return reachable[typ]
        result={typ:()}
        for source,label in units[typ]:
            for end,path in conversions(source,active+(typ,)).items():
                if end in result:raise ValueError('Ambiguous type-conversion paths to '+typ)
                result[end]=(label,)+path
        reachable[typ]=result;return result
    for typ in nts:conversions(typ)
    def add_rule(origin,exp,labels=(),nonlinear=False):
        shape=(origin.name,tuple((s.is_term,s.name) for s in exp))
        if shape in shapes:raise ValueError('Duplicate normalized syntax productions')
        shapes.add(shape);alias='rule_'+str(len(rules))
        metadata[alias]=(labels,nonlinear)
        rules.append(Rule(origin,exp,order=len(rules),alias=alias))
    for typ in nts:
        add_rule(nts[typ],[Terminal('VAR_'+typ.upper())])
    for typ,rhs,label in grammar.rules:
        if len(rhs)==1 and rhs[0][0]=='N':continue
        args=[v for k,_,v in rhs if k=='N'];nonlinear=len(args)!=len(set(args))
        choices=[[(nts[source],path) for source,path in conversions(t).items()] if kind=='N'
                 else [(terminals.setdefault(t,Terminal('TOK_'+str(len(terminals)))),())] for kind,t,_ in rhs]
        for variant in product(*choices):
            add_rule(nts[typ],[s for s,_ in variant],(label,)+tuple(x for _,path in variant for x in path),nonlinear)
    starts={typ:'start_'+typ for typ in nts}
    for typ in nts:
        for source,path in conversions(typ).items():add_rule(NonTerminal(starts[typ]),[nts[source]],path)
    # No precedence, priority or conflict resolution is supplied. Any shift /
    # reduce or reduce / reduce conflict rejects the grammar, including in an
    # unused production. A conflict-free LALR grammar is unambiguous.
    progress('Building the strict typed grammar…')
    from browser_lalr import compile_grammar
    lr,expansions=compile_grammar(rules,metadata,list(starts.values()),progress)
    progress('Parsing every typed statement…')
    table=lr.parse_table
    # Parsing needs the checked action table, not its construction graphs.
    # LR states contain cycles, so release them before scanning all statements.
    del lr
    import gc
    gc.collect()
    reductions={}
    for actions in table.states.values():
        for action,arg in actions.values():
            if action is Reduce and id(arg) not in reductions:
                labels,nonlinear=metadata[arg.alias] if arg.alias else ((),False)
                reductions[id(arg)]=(len(arg.expansion),arg.origin.name,
                                     max((db.statements[label].order for label in labels),default=-1),nonlinear,labels)
    total=len(db.statements);last_update=0
    for index,statement in enumerate(db.statements.values(),1):
        typ=statement.expression[0]
        if typ=='|-':typ='wff'
        if typ not in nts:raise ValueError('Unsupported typecode: '+statement.label)
        tokens=statement.expression[1:]
        types=dict(statement.expression_types)
        if statement.kind=='$f':types[tokens[0]]=typ
        start=starts[typ];states=[table.start_states[start]];position=0;needs_constraint_parse=False
        # Every reduction contributes to the single final tree. Track the
        # latest declaration directly instead of allocating a span per node.
        latest=-1
        if record_constructors is not None:used=set()
        while True:
            terminal='$END' if position==len(tokens) else ('VAR_'+types[tokens[position]].upper() if tokens[position] in types else terminals[tokens[position]].name)
            while True:
                action,arg=table.states[states[-1]][terminal]
                if action is Shift:
                    states.append(arg);position+=1
                    break
                if action is not Reduce:raise ValueError('Unknown LALR action')
                count,origin,rule_order,nonlinear,labels=reductions[id(arg)]
                if count:del states[-count:]
                if rule_order>latest:latest=rule_order
                needs_constraint_parse|=nonlinear
                if record_constructors is not None:used.update(labels)
                action,new=table.states[states[-1]][origin]
                if action is not Shift:raise ValueError('Invalid LALR goto')
                states.append(new)
                if terminal=='$END' and states[-1]==table.end_states[start]:break
            if terminal=='$END':break
        own_syntax=statement.kind=='$a' and statement.expression[0] in TYPES
        if latest>=statement.order+(1 if own_syntax else 0):raise ValueError('Syntax used before its declaration: '+statement.label)
        if needs_constraint_parse:grammar.parse(statement.expression,statement.order+(1 if own_syntax else 0),types)
        if record_constructors is not None:record_constructors(statement,used)
        now=time.monotonic()
        if now-last_update>=.25 or index==total:
            last_update=now
            progress('Typed statements parsed: '+format(index,',')+'/'+format(total,',')+' · '+statement.label)
    return len(table.states)


def run_audit(progress=lambda message:None,*,record_constructors=None):
    global _report,_restored
    _report=None;_restored=False;started=time.monotonic()
    version=implementation_info()
    proof_progress=lambda message:progress('Stage 1/4: Proof verification | '+message)
    grammar_progress=lambda message:progress('Stage 2/4: Grammar | '+message)
    proof_progress('Reading and verifying proofs…')
    sources={};proof=dict(status='FAILED',title='Proofs in this browser');grammar=dict(status='not verified')
    try:
        sources=verify_proofs(_db,proof_progress)
        proof.update(status='passed',detail='Bundled mmverify.py verified every proof in this browser, including DV conditions.')
    except Exception as error:proof['detail']=str(error)
    grammar_progress('Preparing typed grammar rules…')
    try:
        states=verify_grammar(_db,grammar_progress,record_constructors=record_constructors)
        grammar=dict(status='passed',detail='Strict conflict-free LALR grammar ('+str(states)+' states); every typed statement parsed in source order.')
    except MemoryError as error:
        # Continuing cannot produce a verified report and may exhaust the
        # worker again during certificate generation. Report the failed stage.
        raise ValueError('Stage 2/4 stopped. The browser ran out of memory while checking the typed grammar. Reload the database before retrying.') from error
    except Exception as error:grammar=dict(status='FAILED',detail=(str(error) or type(error).__name__)[:6000])
    progress('Stage 3/4: Definitions | Finding justification theorems…')
    audit=Audit(_db);considered=set();concrete=set();attempts=0
    def definition_progress(label):
        nonlocal attempts
        if label.startswith('concrete '):
            concrete.add(label[9:])
            progress('Stage 4/4: Certificate proofs | '+format(len(concrete),',')+' definitions reached · '+label[9:])
        else:
            considered.add(label);attempts+=1
            progress('Stage 3/4: Definitions | '+format(len(considered),',')+' distinct definitions considered; '+format(attempts,',')+' checks · '+label)
    audit.progress=definition_progress
    report=certify(audit,audit.run())
    report.update(proof_verification=proof,grammar_verification=grammar,sources=sources,
                  source_revision=hashlib.sha256(json.dumps(sources,sort_keys=True).encode()).hexdigest()[:24],
                  execution='visitor browser only',elapsed_seconds=round(time.monotonic()-started,2),
                  resume_format=1,source_main=_db.path.relative_to(_db.root).as_posix())
    if implementation_info()!=version:raise ValueError('Checker changed during the audit. Reload and run again.')
    report.update(version)
    _report=gate(report)
    return _report


def implementation_info():
    app=Path(__file__).parent
    modules=('browser.py','definition_audit.py','certificates.py','derivations.py','explanation.py','definition_usage.py','verification.py','audit_page.py','browser_runtime.py','native_html.py','browser_lalr.py','essential_trace.py')
    import mmverify
    result=dict(audit_implementation=hashlib.sha256(b''.join((app/name).read_bytes() for name in modules)).hexdigest(),
                verifier_hashes={'mmverify.py':hashlib.sha256(Path(mmverify.__file__).read_bytes()).hexdigest()})
    wheel=next((Path(p) for p in sys.path if p.endswith('.whl') and Path(p).is_file()),None)
    if wheel:result['verifier_hashes']['lark.whl']=hashlib.sha256(wheel.read_bytes()).hexdigest()
    return result


def import_report(serialized,progress=lambda message:None,published=None):
    """Restore after the page has authenticated its browser-signed envelope."""
    global _report,_restored
    progress('Importing saved audit | Reading report…')
    try:report=json.loads(serialized)
    except (ValueError,TypeError):raise ValueError('The saved audit does not contain valid report JSON.')
    if published and isinstance(report,dict) and report.get('format')=='metamath-browser-saved-audit-v1':
        report=json.loads(report['report_json'])
    if not isinstance(report,dict) or (not published and report.get('resume_format')!=1):
        raise ValueError('This report predates reusable audit saves. Run the audit and save a new copy.')
    progress('Importing saved audit | Matching checker and verifier versions…')
    current=implementation_info()
    version={key:report.get(key) for key in ('audit_implementation','verifier_hashes')}
    compatible=(published.get('compatibility')==current and version=={key:published.get(key) for key in version}) if published else report.get('resume_compatibility',version)==current
    if not published and not compatible:
        from audit_compatibility import compatible_versions
        resume=report.get('resume_compatibility',version)
        compatible=any(backend=='browser' and resume==previous for backend,previous in compatible_versions(current,None))
    if not compatible:
        raise ValueError('This saved audit uses a different checker or verifier version. Run a new audit for this version.')
    progress('Importing saved audit | Matching every source file…')
    from verification import inventory
    sources={path.relative_to(_db.root).as_posix():hashlib.sha256(raw).hexdigest() for path,raw in inventory(_db.path,_db.root).items()}
    claimed=report.get('sources')
    if not isinstance(claimed,dict) or any(not isinstance(name,str) for name in claimed):
        raise ValueError('The saved audit has no valid source-file manifest.')
    claimed_sources={name.replace('\\','/'):digest for name,digest in claimed.items()}
    main=_db.path.relative_to(_db.root).as_posix()
    if published and report.get('source_main') is None:report['source_main']=published.get('source_main')
    if report.get('source_main')!=main or len(claimed_sources)!=len(claimed) or claimed_sources!=sources:
        raise ValueError('This saved audit does not match the selected database and all its included files. Select the matching database or run a new audit.')
    if (report.get('certificate_verified') is not True or report.get('proof_verification',{}).get('status')!='passed'
            or report.get('grammar_verification',{}).get('status')!='passed' or not isinstance(report.get('definitions'),list)):
        raise ValueError('This file does not contain a completed, verified audit.')
    if 'definition_conflicts' not in report:
        progress('Importing saved audit | Checking for conflicting definitions…')
        if Audit(_db).conflicting_definitions():
            raise ValueError('This saved audit predates conflict checks and the database has conflicting definitions. Run a new audit.')
        report['definition_conflicts']={}
    # Do not replace a previously displayed report until every match succeeds.
    report['resume_format']=1;report['resume_compatibility']=current
    _report=report;_restored='published' if published else 'import'
    return report


def report_page(definition=None):
    from audit_page import page
    prefix='<p><b>'+('Published audit loaded.' if _restored=='published' else 'Saved audit restored.')+'</b> Database contents and checker/verifier versions match the saved run.</p>' if _restored else ''
    return prefix+page(_report,_db.path.name,definition,private_url='#database',symbols=_db.symbols)


def dispatch(request,progress=lambda message:None):
    global _essential_trace
    action=request['action']
    if action=='load':return load_database(request['files'],request['main'],request.get('available_typesetting',()),request.get('typesetting_sources'),progress)
    if _db is None:raise ValueError('Choose a database first.')
    if action in ('essential_trace','premise_counts'):
        from essential_trace import EssentialTrace,counts_page,page
        if _essential_trace is None or _essential_trace.db is not _db or _essential_trace.report is not _report:
            _essential_trace=EssentialTrace(_db,_report)
        if action=='premise_counts':
            rows=_essential_trace.premise_counts(progress)
            return dict(html=counts_page(rows))
        result=_essential_trace.trace(request['label'])
        return dict(html=page(result),essential_trace=result)
    if action=='index':return native_plan('index',request.get('query',''),request.get('offset',0))
    if action=='statement':return native_plan('statement',label=request['label'])
    if action=='native_page':return native_plan('native_page',filename=request['filename'])
    if action=='audit':
        if _report is None:run_audit(progress)
        return dict(html=report_page(request.get('definition')),verified=_report['certificate_verified'])
    if action=='import_audit':
        import_report(request['json'],progress)
        return dict(html=report_page(),verified=True)
    if action=='published_audit':
        import_report(request['json'],progress,published=request['publication'])
        return dict(html=report_page(),verified=True)
    if action=='json':
        if _report is None:raise ValueError('Generate or import an audit first.')
        return dict(json=json.dumps(_report,separators=(',',':')),verified=_report.get('certificate_verified') is True)
    raise ValueError('Unknown browser action')


def dispatch_json(request,saved_report=None):
    try:
        try:
            from js import postMessage
            def progress(message):postMessage(json.dumps(dict(progress=message)))
        except ImportError:progress=lambda message:None
        data=json.loads(request)
        if saved_report is not None:data['json']=saved_report
        return json.dumps(dict(ok=True,**dispatch(data,progress)))
    except Exception as error:return json.dumps(dict(ok=False,error=str(error)))

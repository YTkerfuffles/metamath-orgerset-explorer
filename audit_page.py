"""Render modular definition certificates and separately checked shared rules."""
from html import escape
from urllib.parse import quote


def page(report,name,definition_label=None,private_url='/private/',symbols=None,*,emit_certificate=None):
    from browser import SafeMath
    symbols=symbols or {}
    typography={}
    for token,html in symbols.items():
        safe=SafeMath();safe.feed(html);typography[token]=''.join(safe.parts)
    def math(expression,types=None,dummy=None):
        tokens=expression.split() if isinstance(expression,str) else expression
        rendered=[]
        for token in tokens:
            display=typography.get(token,escape(token))
            if dummy and token not in typography and token.startswith('audit_'):
                base,separator,number=token.rpartition('_')
                if separator and number.isdigit():
                    typ=(types or {}).get(token)
                    original=dummy if typ==(types or {}).get(dummy) else next((v for v,t in (types or {}).items() if t==typ and not v.startswith('audit_')),dummy)
                    display='<span title="'+escape(token,quote=True)+'">'+typography.get(original,escape(original))+'<sub>'+number+'</sub></span>'
            typ=(types or {}).get(token)
            if typ in ('wff','class','setvar'):display='<span class="'+typ+'">'+display+'</span>'
            rendered.append(display)
        return '<span class="math">'+' '.join(rendered)+'</span>'
    def link(label):return '<a data-statement="'+escape(label,quote=True)+'" href="'+quote(label,safe='._-')+'.html">'+escape(label)+'</a>'
    def links(labels):return ', '.join(link(x) for x in labels) or 'None'
    def text(value):return escape(str(value))
    rows=report['definitions'];counts=report.get('certificate_counts',{})
    used=lambda r:r.get('used_in_proofs',True)
    exceptions=[r for r in rows if used(r) and r['status'] in ('exception','blocked')]
    unused=[r for r in rows if not used(r)]
    used_certified=sum(used(r) and r['status']=='certified' for r in rows)
    def result_label(r,good):
        result='Condition satisfied' if good else ('Verification pending' if r['status']=='certified' else 'Exception')
        if not used(r):result='Unused in proofs<br>'+result
        return result
    by_label={r['label']:r for r in rows}
    def describe_rule(rule):
        kind,_,rest=rule.partition(':')
        relation='biconditional' if rest=='wff' else 'class equality'
        basic={'refl':'Reflexivity of '+relation,'sym':'Symmetry of '+relation,
               'trans':'Transitivity of '+relation,'conditional-trans':'Transitivity under a common premise',
               'lift':'Put a proved formula under an implication','identity':'Identity implication P → P'}
        if kind in basic:return basic[kind]
        return {'congruence':'Congruence for','guarded congruence':'Congruence under a common premise for',
                'bound renaming':'Bound-variable renaming for','variable congruence':'Variable replacement for',
                'unconditional defining equation':'Proved unconditional defining equation for'}.get(kind,kind)+': '+rest.strip()
    roles={}
    for rule in report.get('support_rules',[]):roles.setdefault(rule['theorem'],set()).add(describe_rule(rule['rule']))
    def certificate_link(label):return '<a href="definition-audit.html?definition='+quote(label,safe='._-')+'#certificate">'+text(label)+'</a>'
    def theorem_details(label):
        info=report.get('support_theorems',{}).get(label,{})
        if not info:return ''
        return '<details><summary>Statement, hypotheses and DV pairs</summary>'+math(info['statement'])+'<p>Essential hypotheses: '+('; '.join(math(h) for h in info['essential_hypotheses']) or 'None')+'<br>DV pairs: '+text(', '.join('('+', '.join(p)+')' for p in info['dv']) or 'None')+'</p></details>'
    def proof_reference(r,label):
        proof=r.get('restricted_proof',{}).get('roots',{}).get(label)
        if type(proof) is int:
            return '<a href="#lemma-'+str(proof)+'">'+text(label)+' (restricted proof '+str(proof)+')</a>'
        return link(label)
    def restriction_details(r):
        spec=r.get('restricted_proof')
        if not spec:return ''
        rewritten=[(n,i) for n,i in spec['roots'].items() if type(i) is int]
        out='<h3>Logical premises of this certificate</h3>'
        out+='<p>These are the axioms and definitions reached by the executed proof steps, including identity rules. Syntax declarations are implicit.</p>'
        out+='<p class="certificate-premises">'+links(spec['premises'])+'</p>'
        if rewritten:
            out+='<p>Each restricted proof below proves the same statement with the same hypotheses and distinct-variable conditions. The certificate uses the newly checked derivation. The original statement link is provided for comparison.</p>'
            out+='<details><summary>Definitions removed from the original proofs</summary>'+links(spec['removed'])+'</details>'
            for name,index in rewritten:
                lemma=report['restricted_lemmas'][index]
                lines=[]
                for i,(rule,*inputs) in enumerate(lemma['steps']):
                    ref=(str(rule) if type(rule) is str else
                         'proof '+str(rule) if rule>=0 else 'local '+str(-rule-1))
                    lines.append(str(i)+'  '+ref+'  '+' '.join(map(str,inputs)))
                out+='<details id="lemma-'+str(index)+'"><summary>Restricted proof '+str(index)+' for '+text(name)+'</summary>'
                out+='<p>Original statement of '+link(name)+'</p>'+theorem_details(name)
                out+='<p>Each line gives its step number, rule and earlier inputs in mandatory hypothesis order. Numbered proofs are entries of <code>restricted_lemmas</code> in the audit JSON. Numbering starts at zero. The last step proves the statement.</p>'
                if lemma['locals']:
                    out+='<p>Private variables in order</p><code>'+text(', '.join(lemma['locals']))+'</code>'
                out+='<pre>'+text('\n'.join(lines))+'</pre></details>'
        return out
    def forward_proofs(r):
        out='<h3>Every dummy occurrence</h3><p>RHS token positions count from 1, including punctuation. Each printed occurrence has its own row. The proof below builds from earlier premises to the final result. A restricted proof link opens the derivation used for that step.</p>'
        for proof in r.get('backwards_proofs',[]):
            prefix='trace-'+r['label']+'-'+proof['dummy']+'-'
            anchor=lambda n:'<a href="#'+text(prefix+str(n))+'">Step '+str(n)+'</a>'
            types=proof.get('variable_types',{})
            formula=lambda tokens:math(tokens,types,proof['dummy'])
            out+='<h4>Dummy '+formula([proof['dummy']])+' → '+formula([proof['fresh']])+'</h4><p><b>Required result:</b> '+anchor(proof['root'])+'</p>'
            steps={s['id']:s for s in proof['steps']}
            out+='<p>'+formula(steps[proof['root']]['conclusion'])+'</p><table><tr><th>Occurrence</th><th>Exact enclosing constructor and argument</th><th>Closing step</th></tr>'
            for occurrence in proof['occurrences']:
                contexts=occurrence['context']
                context=contexts[-1] if contexts else {}
                closure=occurrence['closure'];step=steps[occurrence['closed_by']]
                role='binder argument' if context.get('argument') in closure.get('slots',[]) and context.get('constructor')==(step.get('context') or {}).get('constructor') else 'body occurrence'
                out+='<tr><td>'+text(proof['dummy'])+' #'+str(occurrence['number'])+'; RHS token '+str(occurrence['token_position'])+'<br>'+role+'</td><td>'+link(context['constructor'])+'; argument '+formula(context.get('argument',''))+'<br>'+formula(context.get('expression',''))+'</td><td>'+anchor(occurrence['closed_by'])+('<br>Derived through '+link(closure['expansion']) if closure.get('expansion') else '')+'</td></tr>'
            out+='</table><p>Read the proof from top to bottom. Hyp links cite earlier steps supplying the theorem’s essential hypotheses. A blank Hyp cell means an unconditional theorem instance. Distinct-variable pairs are the conditions required by that step’s theorem after substitution; None means that application requires no pairs.</p><div class="certificate-proof-scroll"><table class="certificate-proof"><caption>Proof of dummy independence</caption><thead><tr><th scope="col">Step</th><th scope="col">Hyp</th><th scope="col">Ref</th><th scope="col">Expression</th></tr></thead><tbody>'
            for step in proof['steps']:
                contract=step.get('contract') or {}
                if isinstance(contract,str):contract=report['explanation_contracts'][contract]
                context=step.get('context') or {}
                label=describe_rule(contract['rule']) if step['kind']=='shared' and contract else step['kind'].capitalize()+': '+step['theorem']
                dv_pairs=', '.join('<span title="'+text(d['source'])+'">('+formula([d['pair'][0]])+', '+formula([d['pair'][1]])+')</span>' for d in step['dv']) or 'None'
                out+='<tr id="'+text(prefix+str(step['id']))+'"><td class="proof-step">'+str(step['id'])+'</td><td class="proof-hyp">'+', '.join('<a href="#'+text(prefix+str(n))+'">'+str(n)+'</a>' for n in step['premises'])+'</td><td class="proof-ref">'+proof_reference(r,step['theorem'])+'</td><td class="proof-expression">'+formula(step['conclusion'])+'<div class="proof-dv"><b>Distinct variables:</b> '+dv_pairs+'</div><details><summary>Step details: '+text(label)+'</summary>'
                if context.get('constructor'):out+='<p><b>Actual constructor:</b> '+link(context['constructor'])+('<br>Expanded using '+link(context['definition']) if context.get('definition') else '')+'</p>'
                out+='<p><b>Premises:</b> '+(', '.join(anchor(n) for n in step['premises']) or 'None')+'</p>'
                for n,premise in zip(step['premises'],step['instantiated_premises']):out+='<p>'+anchor(n)+' supplies '+formula(premise)+'</p>'
                out+='<details><summary>Exact theorem instance, substitution and DV checks</summary><p>Theorem: '+proof_reference(r,step['theorem'])+'</p>'+theorem_details(step['theorem'])+'<table><tr><th>Theorem variable</th><th>Substitution value</th></tr>'+''.join('<tr><td>'+formula([v])+'</td><td>'+formula(value)+'</td></tr>' for v,value in step['substitution'].items())+'</table>'
                out+='<p><b>Instantiated DV pairs:</b> '+('None' if not step['dv'] else '')+'</p><ul>'+''.join('<li><code>'+text(', '.join(d['pair']))+'</code>: '+text(d['source'])+'</li>' for d in step['dv'])+'</ul>'
                if contract:
                    schema=contract['checked_schema']
                    render=lambda tokens:' '.join(t.get('variable',t.get('constant','')) for t in tokens)
                    schema_types={t['variable']:t['type'] for tokens in [schema['conclusion']]+schema['hypotheses'] for t in tokens if 'variable' in t}
                    out+='<p><b>Matched standard form:</b> '+text(contract['rule'])+'<br>'+math(render(schema['conclusion']))+'<br>Form premises: '+('; '.join(math(render(h)) for h in schema['hypotheses']) or 'None')+'<br>Allowed DV pairs: '+text(schema['allowed_dv'])+'</p><p>Formal variable types: '+text(schema_types)+'<br>Match to theorem variables: '+text(schema['matching_variables'])+'<br>Actual premise indices: '+text(schema['used_premise_indices'])+'</p>'
                out+='</details></details></td></tr>'
            out+='</tbody></table></div>'
        return out
    def definition_details(r):
        status=r['status'];good=status=='certified' and report.get('certificate_verified',False)
        result=result_label(r,good)
        content=math(r.get('expression',''))
        if not used(r):content+='<p><b>Unused in proofs:</b> No stored proof applies this defining axiom.</p>'
        if r.get('parameters') is not None:
            names=lambda items:', '.join(x['name']+' ('+x['type']+')' for x in items) or 'None'
            content+='<p><b>Parameters:</b> '+text(names(r['parameters']))+'<br><b>RHS-only dummies:</b> '+text(names(r['dummies']))+'</p>'
            content+='<p><b>Replace the left side by:</b><br>'+math(r['replacement'])+'</p>'
        if good:
            content+='<p><b>This definition’s own check:</b> '+text(r.get('local_check',r.get('certificate_kind','')))+'</p>'
            if r.get('essential_hypotheses'):
                content+='<p><b>Defining-axiom hypotheses:</b><br>'+''.join(math(h)+'<br>' for h in r['essential_hypotheses'])+'The conservativity check above verifies the stronger unconditional defining equation.</p>'
            if r.get('hypothesis_discharges'):
                content+='<p><b>Matched hypothesis discharge:</b><br>'+''.join(proof_reference(r,x['theorem'])+' proves <code>'+text(x['hypothesis'])+'</code>'+' — '+text(x['match'])+'<br>' for x in r['hypothesis_discharges'])+'</p>'
            match=r.get('justification_match',{})
            if match:
                content+='<details><summary>Why '+text(r['justification'])+' is the direct justification</summary><ul>'+''.join('<li>'+text(c)+'</li>' for c in match['checked_conditions'])+'</ul><p>Matched theorem variables: '+text('; '.join(v+' = '+x['role']+' of '+x['definition_variable']+' ('+x['type']+')' for v,x in match['variable_roles'].items()))+'</p>'+theorem_details(r['justification'])+'</details>'
            content+=restriction_details(r)
            if r.get('dummies'):content+=forward_proofs(r)
            if not r.get('dummies'):
                content+='<p>No dummy-independence theorem is needed: the replacement makes both sides literally the same expression.</p>'
            content+='<p><b>Earlier definitions in this RHS:</b> '+(', '.join(certificate_link(x) for x in r.get('rhs_definition_dependencies',[])) or 'None')+'</p>'
            extra=[x for x in r.get('earlier_definition_interfaces',[]) if x not in r.get('rhs_definition_dependencies',[])]
            if extra:content+='<p><b>Earlier definitions used by the justification proofs:</b> '+', '.join(certificate_link(x) for x in extra)+'</p>'
            if r.get('earlier_definition_interfaces'):
                content+='<p>Each linked earlier definition has already passed its own check. Its extra dummy choices therefore do not affect its result. Use that established property here; its justification theorems stay on its own certificate.</p>'
            content+='<p><a href="#shared-rules">Shared identity rules</a> supply reflexivity, symmetry and transitivity. They are checked and linked once above.</p>'
            specific=r.get('definition_specific_support_theorems',[])
            if specific:
                content+='<details><summary>Why each justification theorem is needed ('+str(len(specific))+')</summary><table><tr><th>Theorem</th><th>Use in this definition’s own check</th></tr>'
                for label in specific:
                    role='Direct dummy-independence theorem: compares the two RHS dummy choices with parameters fixed' if r.get('justification')==label else '; '.join(sorted(roles.get(label,{'Rule used in this definition’s renaming derivation'})))
                    content+='<tr><td>'+proof_reference(r,label)+theorem_details(label)+'</td><td>'+text(role)+'</td></tr>'
                content+='</table></details>'
            content+='<details><summary>Structural checks and defining DV pairs</summary><ul>'+''.join('<li>'+text(c)+'</li>' for c in r.get('structural_checks',[]))+'</ul><p>Defining DV pairs: '+text(', '.join('('+', '.join(p)+')' for p in r.get('definition_dv',[])) or 'None')+'</p></details>'
        else:
            content+='<p>'+text(r.get('certificate_reason',r['reason']))+'</p>'
            if r.get('rejected_justifications'):content+='<p><b>Rejected justification candidates:</b><br>'+ '<br>'.join(text(x) for x in r['rejected_justifications'])+'</p>'
            if r.get('obligations'):content+='<p><b>Unresolved:</b> '+text(', '.join(r['obligations']))+'</p>'
        return '<tr id="def-'+quote(r['label'],safe='._-')+'"><td>'+link(r['label'])+'</td><td>'+math(r.get('syntax',''))+'</td><td>'+result+'</td><td>'+content+'</td></tr>'
    def definition(r):
        good=r['status']=='certified' and report.get('certificate_verified',False)
        result=result_label(r,good)
        if good and r.get('justification'):result+='<br>Justification: '+link(r['justification'])
        own=r.get('local_check',r['reason']) if good else r.get('certificate_reason',r['reason'])
        if not good and r.get('obligations'):own+='; '+', '.join(r['obligations'])
        if not good and r.get('rejected_justifications'):own+='; '+ '; '.join(r['rejected_justifications'])
        return '<tr id="def-'+quote(r['label'],safe='._-')+'"><td>'+link(r['label'])+'</td><td>'+math(r.get('syntax',''))+'</td><td>'+result+'</td><td>'+text(own)+'<br><b>'+certificate_link(r['label']).replace('>'+text(r['label'])+'</a>','>Open complete certificate</a>')+'</b></td></tr>'
    def table(items):return '<table><tr><th>Definition</th><th>Syntax</th><th>Result</th><th>Evidence</th></tr>'+''.join(definition(r) for r in items)+'</table>'
    def certificate(definition_label):
        selected=by_label.get(definition_label)
        if selected is None:raise ValueError('Definition not found: '+definition_label)
        return '<h2 id="certificate">Complete certificate: '+text(definition_label)+'</h2><table><tr><th>Definition</th><th>Syntax</th><th>Result</th><th>Evidence</th></tr>'+definition_details(selected)+'</table>'

    if emit_certificate is not None:
        for label in by_label:emit_certificate(label,certificate(label))
    out='''<style>#view{overflow-x:auto}#view table{overflow-wrap:anywhere}@media(max-width:640px){#view td:last-child{min-width:16em}#view pre{white-space:pre-wrap;overflow-wrap:anywhere}}body{font:16px/1.5 system-ui,sans-serif;max-width:1400px;margin:24px auto;padding:0 24px;color:#202820}a{color:#006633}table{border-collapse:collapse;width:100%;margin:16px 0 30px}th,td{text-align:left;vertical-align:top;border-bottom:1px solid #ddd;padding:9px}th{background:#edf4ef}code{white-space:pre-wrap;overflow-wrap:anywhere}td:last-child{min-width:420px}.notice{padding:12px;background:#fff0d5}.ok{padding:12px;background:#edf4ef}summary{cursor:pointer}@font-face{font-family:XITSMath-Regular;src:url(native-assets/xits-math.woff)}.math{font-family:XITSMath-Regular,serif;font-size:18px;white-space:normal;overflow-wrap:anywhere}.wff{color:blue}.setvar{color:red}.class{color:#c3c}.certificate-proof-scroll{overflow-x:auto}.certificate-proof caption{font-weight:bold;text-align:center;margin-bottom:8px}.certificate-proof th{text-align:center}.certificate-proof .proof-step,.certificate-proof .proof-hyp{width:1%;white-space:nowrap;text-align:center}.certificate-proof .proof-ref{width:1%;white-space:nowrap}.certificate-proof td.proof-expression{min-width:20em}.certificate-proof .proof-dv{margin-top:6px;font-size:14px}.certificate-proof details{margin-top:6px;font-size:14px}.certificate-proof tr:target{background:#fff0d5}h1,h2{color:#064e2b}</style>'''
    out+='<h1>Definition conservativity audit</h1><p><a href="mmtheorems.html">Theorems</a> · <a href="definition-audit.json">JSON evidence</a> · <a href="#bindings">Binding checks</a> · <a href="#rules">Supporting rules</a></p>'
    out+='<p><a href="'+text(private_url)+'">Open your own files in this browser</a></p>'
    reload_hint='Choose the files again after editing the database or its includes.' if report.get('execution')=='visitor browser only' else 'Refresh after editing the database or its includes.'
    out+='<p>Database: <b>'+text(name)+'</b>. Revision <code>'+text(report.get('source_revision',''))+'</code>. '+reload_hint+'</p>'
    verified=report.get('certificate_verified',False)
    out+='<p class="'+('ok' if verified else 'notice')+'">'+('Verification passed for this source image. ' if verified else 'Verification incomplete. ')+text(used_certified)+' used definitions certified, '+text(len(exceptions))+' exceptions, '+text(len(unused))+' unused in proofs.</p>'
    for key,title in [('proof_verification','Native proofs'),('grammar_verification','Typed grammar')]:
        v=report.get(key,{})
        title=v.get('title',title)
        out+='<p>'+text(title)+': <b>'+text(v.get('status','not run'))+'</b>. '+text(v.get('detail',''))+'</p>'
    issues=report.get('verification_obligations',report.get('global_issues',[]))
    if issues:out+='<ul>'+''.join('<li>'+text(x)+'</li>' for x in issues)+'</ul>'
    out+='<h2>Exceptions</h2>'+table(exceptions)
    out+='<h2>Unused in proofs ('+str(len(unused))+')</h2><p>Usage counts applications of the defining axiom in stored proof instructions. Unused definitions are listed separately from exceptions; each retains its checker result.</p><details><summary>Show unused definitions</summary>'+table(unused)+'</details>'
    out+='<h2 id="shared-rules">Shared identity rules</h2><p>These reusable rules are found by matching their typed statements, essential hypotheses and DV pairs. Each supporting theorem, axiom and definition must precede the definition being checked.</p>'
    out+='<table><tr><th>Rule</th><th>Theorem</th><th>Statement and conditions</th></tr>'
    for rule in report.get('shared_rule_contracts',[]):
        out+='<tr><td>'+text(describe_rule(rule['rule']))+'</td><td>'+link(rule['theorem'])+'</td><td>'+math(rule['conclusion'])+'<br>Essential hypotheses: '+('; '.join(math(h) for h in rule['hypotheses']) or 'None')+'<br>DV pairs: '+text(', '.join('('+', '.join(p)+')' for p in rule['dv']) or 'None')+'</td></tr>'
    out+='</table>'
    foundations=[r['label'] for r in rows if r.get('certificate_kind')=='elementary foundation requiring separate review']
    out+='<p><b>Using earlier definitions:</b> A completed check establishes that its RHS-only dummy choices give provably identical results with its displayed parameters fixed. Later certificates link to that completed check instead of repeating its theorems. Separately reviewed foundations: '+links(foundations)+'. A needed congruence or bound-renaming rule is still checked against an actual theorem or derived proof.</p>'
    out+='<form action="definition-audit.html#certificate" method="get"><label>Definition label: <input name="definition" value="'+text(definition_label or '')+'" placeholder="df-eu" required></label> <button type="submit">Open certificate</button></form>'
    if definition_label:out+=certificate(definition_label)

    out+='<details><summary>Checked criterion</summary><p>The constructor must be fresh, flat and linear in distinct parameters. The defining equation has no parameter-pair DV restriction; each RHS dummy is DV from every other variable. Dummy independence requires an old proof, with no essential hypotheses and no parameter-pair DV restriction. Every DV pair has a setvar endpoint. Structural renaming must use verified contracts; an unfamiliar constructor receives no implicit congruence assumption. Helpers must have acyclic, already certified definition dependencies and use axioms older than the definition being checked. Conditional earlier definitions require an actual unconditional defining theorem before that equation can be inherited.</p></details>'
    out+='<h2>Every definition</h2><p>Choose <b>Open complete certificate</b> for the replacement, its own justification theorems and links to earlier checked definitions. For example, df-eu has no RHS dummies and needs no definition-specific theorem. It links to df-mo; mojust appears on df-mo’s certificate, where it proves independence from the dummy y.</p>'+table(rows)
    out+='<h2 id="bindings">Binding checks</h2><p>A proved renaming rule compares two bodies under a variable-equality guard, with the actual freshness conditions checked. An unchanged body fresh for both names is only a special case. Scope estimates are displayed separately from proved renaming certificates.</p>'
    out+='<table><tr><th>Constructor</th><th>Variable</th><th>Body argument</th><th>Result</th><th>All support theorems</th></tr>'
    for r in report.get('bindings',[]):
        out+='<tr><td>'+link(r['constructor'])+'</td><td>'+text(r['binder'])+'</td><td>'+text(r['argument'])+'</td><td>'+text(r.get('certificate_status','Scope estimate only: '+r['scope']))+('<details><summary>Freshness conditions</summary><ul>'+''.join('<li>'+text(c)+'</li>' for c in r.get('freshness_conditions',[]))+'</ul></details>' if r.get('freshness_conditions') else '')+'</td><td>'+links(r.get('specific_support_theorems',r.get('justifications',[])))+'</td></tr>'
    out+='</table><details><summary>All setvar / wff-or-class argument positions tested ('+text(len(report.get('binding_checks',[])))+')</summary><table><tr><th>Constructor</th><th>Variable</th><th>Body</th><th>Result</th><th>Evidence</th></tr>'
    for check in report.get('binding_checks',[]):
        out+='<tr><td>'+link(check['constructor'])+'</td><td>'+text(check['binder'])+'</td><td>'+text(check['argument'])+'</td><td>'+text(check['certificate_status'])+'</td><td>'+links(check.get('specific_support_theorems',[]))+('<br>'+text(', '.join(check.get('unresolved_obligations',[]))) if check.get('unresolved_obligations') else '')+'</td></tr>'
    out+='</table></details><h2 id="rules">Supporting rule contracts</h2>'
    for r in report.get('definition_rule_contracts',[]):
        out+='<details><summary>'+link(r['theorem'])+' — '+text(r['rule'])+'</summary><p>'+math(r['conclusion'])+'</p><p>Essential hypotheses: '+('; '.join(math(h) for h in r['hypotheses']) or 'None')+'<br>DV pairs: '+text(r['dv'])+'<br>Original database definition dependencies before proof restriction: '+links(r['definition_dependencies'])+'<br>Original database axiom dependencies: '+links(r['axiom_dependencies'])+'</p></details>'
    out+='<details><summary>Independent logical axioms ('+text(len(report['base_axioms']))+')</summary><p>'+links(report['base_axioms'])+'</p></details>'
    out+='<details><summary>Source hashes</summary><pre>'+text('\n'.join(k+'  '+v for k,v in report.get('sources',{}).items()))+'</pre></details>'
    return out

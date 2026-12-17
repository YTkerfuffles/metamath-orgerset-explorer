"""Show each definition with its proof of dummy independence."""
from html import escape
from urllib.parse import quote

from audit_proofs import Formulas, comparison, link, proof_table, reference, typography


def page(report,name,definition_label=None,private_url='/private/',symbols=None,*,emit_certificate=None,source_note=''):
    symbols=typography(symbols or {})
    math=Formulas(symbols,{})
    def links(labels):return ', '.join(link(x) for x in labels) or 'None'
    def text(value):return escape(str(value))
    rows=report['definitions']
    used=lambda r:r.get('used_in_proofs',True)
    exceptions=[r for r in rows if used(r) and r['status'] in ('exception','blocked')]
    unused=[r for r in rows if not used(r)]
    used_certified=sum(used(r) and r['status']=='certified' for r in rows)
    def result_label(r,good):
        result='Verified' if good else ('Separate review' if r['status']=='exception' else 'Not verified')
        if not used(r):result='Unused in proofs<br>'+result
        return result
    by_label={r['label']:r for r in rows}
    def certificate_link(label):
        return '<a href="definition-audit.html?definition='+quote(label,safe='._-')+'#certificate">'+text(label)+'</a>'

    def assumptions(r):
        spec=r.get('restricted_proof')
        if not spec:return ''
        foundation=set(report.get('foundational_exceptions',()))
        premises=spec['premises']
        out='<details class="premises"><summary>Premises used in the proof ('+str(len(premises))+')</summary>'
        out+='<div class="certificate-premises">'
        for title,labels in (
            ('Axioms',[n for n in premises if n not in by_label]),
            ('Foundational exceptions',[n for n in premises if n in foundation]),
            ('Definitions',[n for n in premises if n in by_label and n not in foundation])):
            if labels:
                out+='<h4>'+title+'</h4><p>'+links(labels)+'</p>'
        return out+'</div></details>'

    def certificate(label):
        r=by_label.get(label)
        if r is None:raise ValueError('Definition not found: '+label)
        good=r['status']=='certified' and report.get('certificate_verified',False)
        types={v['name']:v['type'] for v in r.get('parameters',[])+r.get('dummies',[])}
        fmt=Formulas(symbols,types)
        status='Verified' if good else ('Separate review' if r['status']=='exception' else 'Not verified')
        content=['<article class="audit-reader definition-proof" data-proof-label="'+text(label)+'">',
                 '<header class="proof-title"><h2 id="certificate">'+text(label)+'</h2>',
                 '<span class="'+('pass' if good else 'review')+'">'+status+'</span></header>',
                 '<p class="proof-goal">'+fmt(r['expression'])+'</p>']
        if not used(r):
            content.append('<p>No stored proof uses this definition.</p>')
        if not good:
            content.append('<p>'+text(r.get('certificate_reason',r['reason']))+'</p>')
            if r.get('obligations'):
                content.append('<p>Unresolved checks</p><ul>'+''.join('<li>'+text(x)+'</li>' for x in r['obligations'])+'</ul>')
            if r.get('rejected_justifications'):
                content.append('<details><summary>Proofs considered</summary><ul>'+''.join(
                    '<li>'+text(x)+'</li>' for x in r['rejected_justifications'])+'</ul></details>')
        else:
            def listed(values):
                if len(values)<2:return ''.join(values)
                return ', '.join(values[:-1])+' and '+values[-1]
            if r.get('dummies'):
                steps,groups,copies,is_class=comparison(r,fmt)
                fixed=listed([fmt([v['name']]) for v in r['parameters']])
                changes=listed([fmt([v])+' to '+fmt([fresh]) for v,fresh in copies.items()])
                result='class' if is_class else 'truth value'
                content.append('<p class="proof-aim">'+('Keep '+fixed+' fixed. ' if fixed else '')+
                               'Renaming '+changes+' leaves the '+result+' unchanged.</p>')
                content.append('<h3>Proof of independence</h3>'+proof_table(steps,fmt,groups))
            else:
                content.append('<p>This definition has no dummy variables. Expanding '+fmt(r['syntax'])+
                               ' makes both sides identical.</p>')
                refl=r.get('identity_rules',{}).get('refl',{}).get('theorem')
                proof=r.get('restricted_proof',{}).get('roots',{}).get(refl)
                if type(proof) is int:
                    content.append('<p>Reflexivity follows from '+reference(refl,proof)+'.</p>')
            if r.get('essential_hypotheses'):
                content.append('<details><summary>Hypotheses of the definition</summary>')
                for h in r['essential_hypotheses']:content.append('<p>'+fmt(h)+'</p>')
                for item in r.get('hypothesis_discharges',[]):
                    th=item['theorem']
                    content.append('<p>'+reference(th,r['restricted_proof']['roots'].get(th))+
                                   ' proves '+text(item['hypothesis'])+'.</p>')
                content.append('</details>')
            content.append(assumptions(r))
            earlier=r.get('rhs_definition_dependencies',[])
            if earlier:
                content.append('<details><summary>Definitions on the right side</summary><p>'+
                               ', '.join(certificate_link(n) for n in earlier)+'</p></details>')
            if r.get('definition_dv'):
                content.append('<details><summary>Distinct variable pairs in the definition</summary><p>'+
                               fmt.pairs(r['definition_dv'])+'</p></details>')
        content.append('<p class="proof-source">Database statement &nbsp; '+link(label)+'</p></article>')
        return ''.join(content)

    def definition(r):
        good=r['status']=='certified' and report.get('certificate_verified',False)
        result=result_label(r,good)
        if good:
            count=len(r.get('dummies',[]))
            own='No dummy variables' if count==0 else ('1 dummy variable' if count==1 else str(count)+' dummy variables')
        else:
            own=r.get('certificate_reason',r['reason'])
            if r.get('obligations'):own+=' '+', '.join(r['obligations'])
        return ('<tr><td>'+certificate_link(r['label'])+'</td><td>'+math(r.get('syntax',''))+
                '</td><td>'+result+'</td><td>'+text(own)+'</td></tr>')
    def table(items):
        return ('<table class="audit-list"><tr><th>Definition</th><th>Syntax</th><th>Result</th><th>Check</th></tr>'+
                ''.join(definition(r) for r in items)+'</table>')

    if emit_certificate is not None:
        for label in by_label:emit_certificate(label,certificate(label))
    verified=report.get('certificate_verified',False)
    out='<section class="audit-home"><h1>Definition audit</h1>'
    out+='<p class="'+('ok' if verified else 'notice')+'">'+('Verification passed' if verified else 'Verification incomplete')+' · '+text(name)+'</p>'
    out+='<form action="definition-audit.html#certificate" method="get"><label>Definition label<input name="definition" value="'+text(definition_label or '')+'" placeholder="df-xp" autocapitalize="none" autocomplete="off" spellcheck="false" required></label><button type="submit">Open proof</button></form>'
    if definition_label:out+=certificate(definition_label)
    out+='<h2>Results</h2>'
    out+='<p>'+format(used_certified,',')+' used definitions verified · '+str(len(unused))+' unused in proofs</p>'
    issues=report.get('verification_obligations',report.get('global_issues',[]))
    if issues:out+='<ul class="notice">'+''.join('<li>'+text(x)+'</li>' for x in issues)+'</ul>'
    if exceptions:
        out+='<p><b>Separate review needed</b> &nbsp; '+', '.join(certificate_link(r['label']) for r in exceptions)+'</p>'
        if any(r['status']=='blocked' for r in exceptions):
            out+='<details open><summary>Unresolved definitions</summary>'+table(exceptions)+'</details>'
    if unused:out+='<details><summary>Unused definitions ('+str(len(unused))+')</summary>'+table(unused)+'</details>'
    out+='<details><summary>What the audit checks</summary><p>The new symbol must be fresh. Its definition must use earlier syntax and allow arbitrary values for its parameters. A variable that appears only on the right side is a dummy variable. The proof shows that using fresh names for these variables gives equal classes or equivalent formulas.</p><p>Each proof uses only earlier axioms, the applicable foundational exceptions and definitions reached by expanding the right side. Syntax declarations are implicit.</p></details>'
    out+='<details><summary>Verification and source files</summary>'
    if source_note:out+='<p>'+text(source_note)+'</p>'
    for key,title in [('proof_verification','Proofs'),('grammar_verification','Typed grammar')]:
        v=report.get(key,{})
        out+='<p><b>'+text(v.get('title',title))+' · '+text(v.get('status','not run'))+'</b><br>'+text(v.get('detail',''))+'</p>'
    out+='<p>Revision <code>'+text(report.get('source_revision',''))+'</code></p>'
    out+='<details><summary>Independent logical axioms</summary><p>'+links(report['base_axioms'])+'</p></details>'
    out+='<details><summary>Source hashes</summary><pre>'+text('\n'.join(k+'  '+v for k,v in report.get('sources',{}).items()))+'</pre></details>'
    out+='<p><a href="mmtheorems.html">Theorems</a> · <a href="definition-audit.json">JSON evidence</a> · <a href="'+text(private_url)+'">Open your own files</a></p></details></section>'
    out+='<!--audit-index--><h2 id="every-definition">Every definition</h2><p>Choose a definition label to see its proof or review its status.</p>'+table(rows)
    return out

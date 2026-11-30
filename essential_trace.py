"""Audit-gated logical premises, with certified auxiliary definitions hidden."""
from html import escape
from definition_audit import Audit, FOUNDATION_FORMS, constructors
from definition_usage import references


class EssentialTrace:
    def __init__(self,db,report):
        if (not report or report.get('certificate_verified') is not True
                or report.get('proof_verification',{}).get('status')!='passed'
                or report.get('grammar_verification',{}).get('status')!='passed'):
            raise ValueError('Generate or import a working, verified audit before tracing essential premises.')
        self.db=db;self.report=report;self.audit=Audit(db);self.parsed={};self.references={}
        self.rows={row['label']:row for row in report['definitions']}
        self.definitions={}
        foundation_roles=('wb','cab','wceq','wcel')
        types=dict(ph='wff',ps='wff',x='setvar',y='setvar',A='class',B='class')
        foundations={self.audit.normal(tuple(form.split()),types):role
                     for form,role in zip(FOUNDATION_FORMS,foundation_roles)}
        for name,row in self.rows.items():
            constructor=row.get('constructor')
            if not constructor:
                statement=db.statements[name]
                role=foundations.get(self.audit.normal(statement.expression,self.audit.types(statement)))
                constructor=self.audit.role_labels.get(role)
            if constructor:self.definitions.setdefault(constructor,set()).add(name)

    def symbols(self,name):
        if name not in self.parsed:
            statement=self.db.statements[name]
            types=dict(statement.expression_types) if statement.kind=='$e' else self.audit.types(statement)
            tree=self.audit.g.parse(statement.expression,statement.order,types)
            self.parsed[name]=constructors(tree)
        return self.parsed[name]

    def trace(self,label):
        theorem=self.db.statements.get(label)
        if theorem is None or theorem.kind!='$p' or theorem.expression[0]!='|-':
            raise ValueError('Choose a proved logical theorem label.')
        pending=[label];seen=set();used=set()
        while pending:
            name=pending.pop()
            if name in seen:continue
            seen.add(name);statement=self.db.statements[name]
            if statement.kind=='$a' and statement.expression[0]=='|-':used.add(name)
            if statement.kind=='$p':
                if name not in self.references:
                    self.references[name]=references(statement,self.db.statements.keys())
                pending.extend(self.references[name])
        # Include definition symbols in the statement and its essential hypotheses,
        # then close recursively over the defining statements. No proof-side
        # auxiliary definition seeds this closure.
        pending=[label]
        expanded=set();needed=set()
        while pending:
            name=pending.pop()
            if name in expanded:continue
            expanded.add(name)
            pending.extend(h for h in self.db.statements[name].hypotheses if self.db.statements[h].kind=='$e')
            for constructor in self.symbols(name):
                for definition in self.definitions.get(constructor,()):
                    if definition not in needed:needed.add(definition);pending.append(definition)
        exceptions={name for name in used if name in self.rows and self.rows[name]['status']!='certified'}
        axioms=used-self.rows.keys()
        selected=axioms|needed|exceptions
        result=[]
        for name in sorted(selected,key=lambda n:self.db.statements[n].number):
            statement=self.db.statements[name]
            assert statement.kind=='$a' and statement.expression[0]=='|-'
            reasons=[]
            if name in axioms:reasons.append('Axiom used in the proof')
            if name in needed:reasons.append('Definition needed by the statement or its definitions')
            if name in exceptions:reasons.append('Uncertified audit exception used in the proof')
            result.append(dict(label=name,number=statement.number,expression=' '.join(statement.expression),reasons=reasons,
                essential_hypotheses=[' '.join(self.db.statements[h].expression) for h in statement.hypotheses if self.db.statements[h].kind=='$e']))
        return dict(theorem=label,premises=result,excluded_auxiliary_definitions=
                    sorted((used & self.rows.keys())-selected,key=lambda n:self.db.statements[n].number))


def page(result):
    text=escape
    out='<h1>Essential premises for '+text(result['theorem'])+'</h1>'
    out+='<p>Verified audit required. Syntax declarations are omitted. Certified auxiliary definitions used only inside the proof are omitted; audit exceptions used by the proof are retained.</p>'
    out+='<table><thead><tr><th>Number</th><th>Premise</th><th>Statement</th><th>Reason</th></tr></thead><tbody>'
    for row in result['premises']:
        name=text(row['label'],quote=True)
        hypotheses=''.join('<div>Hypothesis: <code>'+text(h)+'</code></div>' for h in row['essential_hypotheses'])
        out+='<tr><td>'+str(row['number'])+'</td><td><a href="'+name+'.html" data-statement="'+name+'">'+name+'</a></td><td>'+hypotheses+'<code>'+text(row['expression'])+'</code></td><td>'+text('; '.join(row['reasons']))+'</td></tr>'
    return out+'</tbody></table><p>'+str(len(result['excluded_auxiliary_definitions']))+' certified auxiliary definitions omitted.</p>'

"""Audit-gated logical premises, with certified auxiliary definitions hidden."""
from collections import Counter, defaultdict
from html import escape
from definition_audit import Audit, constructors
from definition_usage import references


class EssentialTrace:
    def __init__(self,db,report):
        if (not report or report.get('certificate_verified') is not True
                or report.get('proof_verification',{}).get('status')!='passed'
                or report.get('grammar_verification',{}).get('status')!='passed'):
            raise ValueError('Generate or import a working, verified audit before tracing essential premises.')
        self.db=db;self.report=report;self.audit=Audit(db);self.parsed={};self.references={}
        self.count_rows=None
        self.rows={row['label']:row for row in report['definitions']}
        self.definitions={}
        for name,row in self.rows.items():
            constructor=row.get('constructor') or self.audit.foundation_constructors.get(name)
            if constructor:self.definitions.setdefault(constructor,set()).add(name)

    def symbols(self,name):
        if name not in self.parsed:
            statement=self.db.statements[name]
            types=dict(statement.expression_types) if statement.kind=='$e' else self.audit.types(statement)
            tree=self.audit.g.parse(statement.expression,statement.order,types)
            self.parsed[name]=constructors(tree)
        return self.parsed[name]

    def statement_definitions(self,label):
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
        return needed

    def kept_in_proof(self,name):
        return name not in self.rows or self.rows[name]['status']!='certified'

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
        needed=self.statement_definitions(label)
        exceptions={name for name in used if name in self.rows and self.kept_in_proof(name)}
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

    def premise_counts(self,progress=lambda message:None):
        """Count proofs by the latest $a they need, then accumulate in source order."""
        if self.count_rows is not None:return self.count_rows
        axioms=[s for s in self.db.assertions if s.kind=='$a']
        positions={s.label:index for index,s in enumerate(axioms,1)}
        progress('Counting theorem premises | Indexing definitions…')
        statement_rank=StatementDefinitionRank(self,positions)
        dependencies={}
        all_counts=[0]*(len(axioms)+1)
        essential_counts=[0]*(len(axioms)+1)
        candidates={s.label for s in self.db.assertions}
        total=len(candidates)-len(axioms)
        complete=0
        for statement in self.db.assertions:
            name=statement.label
            if statement.kind=='$a':
                index=positions[name]
                keep=statement.expression[0]=='|-' and self.kept_in_proof(name)
                dependencies[name]=(index,index if keep else 0)
                continue
            latest=latest_essential=0
            for reference in references(statement,candidates):
                proof,essential=dependencies[reference]
                latest=max(latest,proof)
                latest_essential=max(latest_essential,essential)
            # Statement-side definitions of an intermediate lemma are not
            # inherited by its users. Only its proof dependencies are.
            dependencies[name]=(latest,latest_essential)
            all_counts[latest]+=1
            essential_counts[statement_rank.theorem(statement,latest_essential)]+=1
            complete+=1
            if complete%256==0 or complete==total:
                progress(f'Counting theorem premises: {complete:,}/{total:,}')
        rows=[]
        full,essential=all_counts[0],essential_counts[0]
        for s,all_count,essential_count in zip(axioms,all_counts[1:],essential_counts[1:]):
            full+=all_count
            essential+=essential_count
            rows.append(dict(label=s.label,all_count=full,essential_count=essential))
        self.count_rows=rows
        return rows


class StatementDefinitionRank:
    """Find the latest statement-side definition without building a grammar table."""

    def __init__(self,trace,positions):
        self.db=trace.db
        self.grammar=trace.audit.g
        self.ranks={}
        for constructor,names in trace.definitions.items():
            closure=set(names)
            for name in names:
                closure.update(trace.statement_definitions(name))
            self.ranks[constructor]=max(positions[name] for name in closure)

        literal_users=Counter(token for _,_,literals,_ in self.grammar.rule_filters for token in literals)
        producers=defaultdict(list)
        self.by_anchor=defaultdict(list)
        self.without_literals=[]
        self.hypothesis_ranks={}
        for order,_,literals,(_,rhs,label) in self.grammar.rule_filters:
            rank=self.ranks.get(label,0)
            adjacent=frozenset((a[1],b[1]) for a,b in zip(rhs,rhs[1:]) if a[0]==b[0]=='T')
            entry=(order,literals,adjacent,rank)
            for token in literals:
                producers[token].append(entry)
            if not rank:continue
            if literals:
                anchor=min(literals,key=literal_users.__getitem__)
                self.by_anchor[anchor].append(entry)
            else:self.without_literals.append(entry)
        # Trying to disambiguate common delimiters costs more than a parse.
        self.producers={token:entries for token,entries in producers.items()
                        if len(entries)<=16 and any(entry[-1] for entry in entries)}

    def expression(self,statement,minimum=0):
        types=dict(statement.expression_types)
        body=statement.expression[1:]
        tokens=set(body)-types.keys()
        pairs=set(zip(body,body[1:]))
        before=statement.order

        def possible(entry):
            order,literals,adjacent,_=entry
            return order<before and literals<=tokens and adjacent<=pairs

        # A literal with only one possible producer forces that constructor.
        for token in tokens:
            entries=self.producers.get(token,())
            if not any(entry[-1]>minimum for entry in entries):continue
            matches=(entry for entry in entries if possible(entry))
            first=next(matches,None)
            if first is not None and next(matches,None) is None:minimum=max(minimum,first[-1])

        def can_raise(entries):
            return any(entry[-1]>minimum and possible(entry) for entry in entries)

        # Parse only when a still-possible constructor can change this row's rank.
        if can_raise(self.without_literals) or any(can_raise(self.by_anchor[token]) for token in tokens if token in self.by_anchor):
            tree=self.grammar.parse_uncached(statement.expression,before,types)
            minimum=max(minimum,max((self.ranks.get(label,0) for label in constructors(tree)),default=0))
        return minimum

    def theorem(self,statement,minimum):
        for name in statement.hypotheses:
            hypothesis=self.db.statements[name]
            if hypothesis.kind!='$e':continue
            if name not in self.hypothesis_ranks:
                self.hypothesis_ranks[name]=self.expression(hypothesis)
            minimum=max(minimum,self.hypothesis_ranks[name])
        return self.expression(statement,minimum)


def counts_page(rows):
    out=['<h1>Theorem premise counts</h1>',
         '<p>Each row counts theorems whose premises are all among the $a statements listed up to that row.</p>',
         '<p>Essential premises include proof axioms, definitions needed by the statement, and audit exceptions used by the proof.</p>',
         '<table><thead><tr><th scope="col">$a statement</th><th scope="col">Theorems by all proof premises</th>',
         '<th scope="col">Theorems by essential premises</th></tr></thead><tbody>']
    for row in rows:
        label=escape(row['label'],quote=True)
        out.append(f'<tr><th scope="row"><a href="{label}.html" data-statement="{label}">{label}</a></th>'
                   f'<td>{row["all_count"]:,}</td><td>{row["essential_count"]:,}</td></tr>')
    out.append('</tbody></table>')
    return ''.join(out)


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

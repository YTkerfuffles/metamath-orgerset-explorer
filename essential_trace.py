"""Audit-gated logical premises, with certified auxiliary definitions hidden."""
from bisect import bisect_left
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
        self.axioms=[s for s in db.assertions if s.kind=='$a']
        self.bits={s.label:1<<i for i,s in enumerate(self.axioms)}
        self.proofs={}
        self.support={}
        self.helpers={}
        self.retained={}
        self.restricted=report.get('restricted_proof_version')==1
        if not self.restricted and ('audit_implementation' in report or 'sources' in report):
            raise ValueError('This audit predates restricted comparison proofs. Run a new audit.')
        self.hidden=0
        self.logical=0
        self.rows={row['label']:row for row in report['definitions']}
        self.definitions={}
        for s in self.axioms:
            if s.expression[0]=='|-':
                self.logical |= self.bits[s.label]
                if not self.kept_in_proof(s.label):self.hidden |= self.bits[s.label]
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

    def proof_mask(self,label):
        """Source ordered $a bitsets share transitive work across proofs."""
        if label in self.bits:return self.bits[label]
        if label in self.proofs:return self.proofs[label]
        pending=[label]
        while pending:
            name=pending[-1]
            if name in self.proofs:
                pending.pop()
                continue
            if name not in self.references:
                statement=self.db.statements[name]
                self.references[name]=references(statement,self.db.statements.keys())
            mask=0
            for ref in self.references[name]:
                if ref in self.bits:mask|=self.bits[ref]
                elif ref in self.proofs:mask|=self.proofs[ref]
                elif self.db.statements[ref].kind=='$p':
                    pending.append(ref)
                    break
            else:
                self.proofs[name]=mask
                del self.references[name]
                pending.pop()
        return self.proofs[label]

    def definition_mask(self,name):
        return sum(self.bits[d] for d in self.statement_definitions(name))

    def elimination(self,index):
        # Inline the witnesses actually used in this replacement. Inherited
        # certificate helpers describe how other definitions could be removed.
        # Their proofs belong here only when we reach those definitions.
        if index not in self.support:
            name=self.axioms[index].label
            row=self.rows[name]
            if self.restricted:
                # The source theorem label specifies a frame. Following its
                # original proof here would reintroduce forbidden definitions.
                spec=row['restricted_proof']
                mask=helpers=0
                for label in spec['premises']:
                    s=self.db.statements[label]
                    if (s.kind!='$a' or s.expression[0]!='|-' or s.order>=self.db.statements[name].order
                            or (label in self.rows and label not in self.audit.foundation_labels
                                and label not in spec['allowed'])):
                        raise ValueError('Invalid restricted premise for '+name+': '+label)
                    mask|=self.bits[label]
                for label in spec['roots']:
                    if self.db.statements[label].kind=='$p':
                        helpers|=1<<self.helpers.setdefault(label,len(self.helpers))
                self.support[index]=mask,helpers
                return mask,helpers
            labels=set(row.get('elimination_support',row.get('support_theorems',())))
            labels.update(step['theorem'] for proof in row.get('backwards_proofs',()) for step in proof['steps'])
            mask=helpers=0
            for label in sorted(labels):
                s=self.db.statements[label]
                if s.order>=self.db.statements[name].order:
                    raise ValueError('Non-earlier elimination support for '+name)
                if s.kind=='$p' and s.expression[0]=='|-':
                    helpers|=1<<self.helpers.setdefault(label,len(self.helpers))
                mask|=self.proof_mask(label)
            self.support[index]=mask & self.logical,helpers
        return self.support[index]

    def frame_definitions(self,mask):
        result=0
        while mask:
            i=mask.bit_length()-1
            if i not in self.retained:
                self.retained[i]=self.definition_mask(self.axioms[i].label)
            result|=self.retained[i]
            mask^=1<<i
        return result

    def select(self,used,needed):
        # Keep every definition needed to read a fixed statement. Inline the
        # others in reverse source order, including those inside the proofs
        # we introduce. A witness uses only earlier axioms. By freshness no
        # such axiom can mention a certified constructor already eliminated.
        retained=used & self.logical & ~self.hidden
        protected=needed | self.frame_definitions(retained)
        pending=used & self.hidden & ~protected
        support=helpers=0
        while pending:
            i=pending.bit_length()-1
            assumptions,rules=self.elimination(i)
            support|=assumptions
            helpers|=rules
            added=assumptions & ~self.hidden & ~retained
            if added:
                retained|=added
                protected|=self.frame_definitions(added)
            pending=((pending ^ (1<<i)) | (assumptions & self.hidden)) & ~protected
        return retained,protected,support,helpers

    def premise(self,statement):
        return dict(label=statement.label,number=statement.number,expression=' '.join(statement.expression),
            disjoint=statement.disjoint,
            essential_hypotheses=[' '.join(self.db.statements[h].expression) for h in statement.hypotheses if self.db.statements[h].kind=='$e'])

    def trace(self,label):
        theorem=self.db.statements.get(label)
        if theorem is None or theorem.kind!='$p' or theorem.expression[0]!='|-':
            raise ValueError('Choose a proved logical theorem label.')
        used=self.proof_mask(label) & self.logical
        needed=self.definition_mask(label)
        retained,protected,support,helpers=self.select(used,needed)
        result=[];excluded=[];eliminated_support=[]
        for statement in self.axioms:
            name=statement.label;bit=self.bits[name]
            if not bit & (retained|protected):
                if bit & used:excluded.append(name)
                if bit & support:eliminated_support.append(name)
                continue
            reasons=[]
            if bit & retained & used:
                reasons.append('Uncertified audit exception used in the proof' if name in self.rows else 'Axiom used in the proof')
            if bit & support:reasons.append('Used in a conservativity proof')
            if bit & needed:reasons.append('Definition needed by the statement or its definitions')
            elif bit & protected and not bit & support:reasons.append('Definition needed by a retained premise')
            result.append(dict(**self.premise(statement),reasons=reasons))
        rules=sorted((name for name,i in self.helpers.items() if helpers & (1<<i)),
                     key=lambda name:self.db.statements[name].order)
        return dict(theorem=label,premises=result,excluded_auxiliary_definitions=excluded,
                    excluded_conservativity_definitions=eliminated_support,conservativity_theorems=rules)

    def premise_counts(self,progress=lambda message:None,*,emit=None,statement_masks=None):
        """Count proofs and optionally export the very same selections."""
        if self.count_rows is not None and emit is None:return self.count_rows
        progress('Counting theorem premises | Indexing definitions…')
        if statement_masks is None:
            rank=StatementDefinitionRank(self,{s.label:i for i,s in enumerate(self.axioms,1)})
        all_counts=[0]*(len(self.axioms)+1)
        essential_counts=[0]*(len(self.axioms)+1)
        total=len(self.db.assertions)-len(self.axioms)
        complete=0
        # Bit-sliced counters add one to every selected premise at once.
        # A bit can occur through multiple routes but contributes once per $p.
        planes=[0]*total.bit_length()
        selections=[]
        for statement in self.db.assertions:
            if statement.kind!='$p':continue
            used=self.proof_mask(statement.label)
            all_counts[used.bit_length()]+=1
            complete+=1
            if complete%256==0 or complete==total:
                progress(f'Counting theorem premises: {complete:,}/{total:,}')
            # Formation proofs (e.g. weq) have no logical theorem trace.
            # They still contribute to the original all-proof column.
            if statement.expression[0]!='|-':continue
            needed=rank.mask(statement) if statement_masks is None else statement_masks[statement.label]
            retained,protected,support,helpers=self.select(used,needed)
            selected=retained|protected
            essential_counts[selected.bit_length()]+=1
            selections.append(selected)
            carry=selected
            for level,plane in enumerate(planes):
                if not carry:break
                planes[level]=plane^carry
                carry&=plane
            if emit:emit(statement,used & self.logical,needed,retained,protected,support,helpers)
        rows=[]
        full,essential=all_counts[0],essential_counts[0]
        for s,all_count,essential_count in zip(self.axioms,all_counts[1:],essential_counts[1:]):
            full+=all_count
            essential+=essential_count
            bit=self.bits[s.label]
            uses=sum(1<<level for level,plane in enumerate(planes) if plane & bit)
            rows.append(dict(label=s.label,all_count=full,essential_count=essential,uses=uses,
                             logical=bool(bit & self.logical)))
        count_by_uses(rows,selections)
        self.count_rows=rows
        return rows


def count_by_uses(rows,selections):
    """Count each logical theorem at its last required premise in either ranking."""
    logical=[i for i,row in enumerate(rows) if row['logical']]
    for direction in ('descending','ascending'):
        # Both sorts are stable, so equal uses always keep the earlier $a first.
        order=sorted(logical,key=lambda i:rows[i]['uses'],reverse=direction=='descending')
        prefixes=[0]
        for i in order:
            prefixes.append(prefixes[-1] | (1<<i))
        # The first prefix containing the entire selection is monotone. Find it
        # in logarithmic time without revisiting any proof or expanding its bits.
        completed=[0]*len(prefixes)
        for mask in selections:
            rank=bisect_left(prefixes,True,key=lambda prefix:prefix & mask == mask)
            completed[rank]+=1
        cumulative=completed[0]
        for rank,i in enumerate(order,1):
            cumulative+=completed[rank]
            rows[i]['count_'+direction]=cumulative


class StatementDefinitionRank:
    """Find statement-side definitions without building a grammar table."""

    def __init__(self,trace,positions):
        self.db=trace.db
        self.grammar=trace.audit.g
        self.ranks={}
        for constructor,names in trace.definitions.items():
            closure=set(names)
            for name in names:
                closure.update(trace.statement_definitions(name))
            self.ranks[constructor]=sum(trace.bits[name] for name in closure)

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

    def expression_mask(self,statement):
        minimum=0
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
            if not any(entry[-1] & ~minimum for entry in entries):continue
            matches=(entry for entry in entries if possible(entry))
            first=next(matches,None)
            if first is not None and next(matches,None) is None:minimum|=first[-1]

        def can_raise(entries):
            return any(entry[-1] & ~minimum and possible(entry) for entry in entries)

        # Parse only when a possible constructor could add a definition.
        if can_raise(self.without_literals) or any(can_raise(self.by_anchor[token]) for token in tokens if token in self.by_anchor):
            tree=self.grammar.parse_uncached(statement.expression,before,types)
            for label in constructors(tree):minimum|=self.ranks.get(label,0)
        return minimum

    def expression(self,statement,minimum=0):
        return max(minimum,self.expression_mask(statement).bit_length())

    def mask(self,statement):
        minimum=0
        for name in statement.hypotheses:
            hypothesis=self.db.statements[name]
            if hypothesis.kind!='$e':continue
            if name not in self.hypothesis_ranks:
                self.hypothesis_ranks[name]=self.expression_mask(hypothesis)
            minimum|=self.hypothesis_ranks[name]
        return minimum | self.expression_mask(statement)


def counts_page(rows):
    out=['<h1>Theorem premise counts</h1>',
         '<p>Each retained logical premise counts once per theorem, including premises of conservativity proofs. '
         'Syntax declarations have no essential uses. Select a heading to sort. Ties follow source order.</p>',
         '<p>The uses-order column counts a theorem once all its essential premises have appeared in the ranking. '
         'The default ranking starts with the most-used premises. Select the uses heading twice for least used first.</p>'
         '<p>The last two columns follow source order. All proofs includes formation proofs. '
         'Essential counts cover logical theorems only.</p>',
         '<div class="counts-scroll"><table id="premise-counts-table"><thead><tr>',
         '<th scope="col" aria-sort="ascending"><button type="button" data-count-sort="source">Source order</button></th>',
         '<th scope="col">$a statement</th>',
         '<th scope="col" aria-sort="none"><button type="button" data-count-sort="uses">Theorems using this essential premise</button></th>',
         '<th scope="col">Cumulative theorems by uses <span data-uses-order>(most used first)</span></th>',
         '<th scope="col">Theorems by all proof premises (cumulative)</th>',
         '<th scope="col">Theorems by essential premises (cumulative)</th></tr></thead><tbody>']
    for index,row in enumerate(rows,1):
        label=escape(row['label'],quote=True)
        uses=f'{row["uses"]:,}' if row['logical'] else '—'
        ranked=(f'<td data-descending="{row["count_descending"]:,}" data-ascending="{row["count_ascending"]:,}">'
                f'{row["count_descending"]:,}</td>' if row['logical'] else '<td>—</td>')
        out.append(f'<tr data-source="{index}" data-uses="{row["uses"] if row["logical"] else -1}"><td>{index:,}</td>'
                   f'<th scope="row"><a href="{label}.html" data-statement="{label}">{label}</a></th>'
                   f'<td>{uses}</td>{ranked}<td>{row["all_count"]:,}</td><td>{row["essential_count"]:,}</td></tr>')
    out.append('</tbody></table></div>')
    return ''.join(out)


def page(result):
    text=escape
    out='<h1>Essential premises for '+text(result['theorem'])+'</h1>'
    out+='<p>Syntax declarations are omitted. The list includes audit exceptions and the logical premises of the conservativity proofs.</p>'
    helpers=result.get('conservativity_theorems',())
    if helpers:
        out+='<details><summary>Supporting theorems used in conservativity proofs ('+str(len(helpers))+')</summary>'
        out+=', '.join('<a data-statement="'+text(h)+'" href="'+text(h)+'.html">'+text(h)+'</a>' for h in helpers)+'</details>'
    removed=result.get('excluded_conservativity_definitions',())
    if removed:
        out+='<details><summary>Auxiliary definitions eliminated from conservativity proofs ('+str(len(removed))+')</summary>'
        out+=', '.join('<a data-statement="'+text(h)+'" href="'+text(h)+'.html">'+text(h)+'</a>' for h in removed)+'</details>'
    out+='<table><thead><tr><th>Number</th><th>Premise</th><th>Statement</th><th>Reason</th></tr></thead><tbody>'
    for row in result['premises']:
        name=text(row['label'],quote=True)
        hypotheses=''.join('<div>Hypothesis: <code>'+text(h)+'</code></div>' for h in row['essential_hypotheses'])
        if row.get('disjoint'):
            hypotheses+='<div>Distinct variables: <code>'+text(', '.join(a+' '+b for a,b in row['disjoint']))+'</code></div>'
        out+='<tr><td>'+str(row['number'])+'</td><td><a href="'+name+'.html" data-statement="'+name+'">'+name+'</a></td><td>'+hypotheses+'<code>'+text(row['expression'])+'</code></td><td>'+text('; '.join(row['reasons']))+'</td></tr>'
    return out+'</tbody></table><p>'+str(len(result['excluded_auxiliary_definitions']))+' auxiliary definitions omitted from the original proof.</p>'

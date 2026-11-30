"""Find defining axioms actually cited by stored proof instructions."""


def references(statement, candidates):
    proof=statement.proof
    if not proof or proof[0]!='(':
        return set(proof)&candidates
    try:end=proof.index(')')
    except ValueError:
        # An invalid proof cannot establish absence of a reference.
        return set(proof)&candidates
    labels=proof[1:end];offset=len(statement.hypotheses)
    relevant={offset+i+1:label for i,label in enumerate(labels) if label in candidates}
    if not relevant:return set()
    result=set();number=0
    for block in proof[end+1:]:
        for character in block:
            if 'A'<=character<='T':
                number=20*number+ord(character)-ord('A')+1
                if number in relevant:result.add(relevant[number])
                number=0
            elif 'U'<=character<='Y':
                number=5*number+ord(character)-ord('U')+1
            elif character!='Z' or number:
                return set(labels)&candidates
    if number:return set(labels)&candidates
    return result


def annotate(report, database):
    users={row['label']:[] for row in report['definitions']}
    candidates=set(users)
    for statement in database.assertions:
        if statement.kind=='$p':
            for label in references(statement,candidates):users[label].append(statement.label)
    for row in report['definitions']:
        row['proof_users']=users[row['label']]
        row['used_in_proofs']=bool(row['proof_users'])
    report['definition_usage_basis']='Executed references to defining axioms in the stored proofs, including compressed proof instructions.'
    return report

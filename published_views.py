"""Build small, authenticated, independently loadable views of a verified report."""
from base64 import b64encode
import gzip
import hashlib
import json
import sys

from audit_page import page
from audit_proofs import proof_page, typography
from browser_runtime import validate_report, verify_grammar
from essential_trace import EssentialTrace, counts_page
from published_audits import browser_version

GROUP = 256


def publish_views(root, output, item, db, raw):
    audit = item['audit']
    if (hashlib.sha256(raw).hexdigest() != audit['sha256']
            or audit['compatibility'] != browser_version(root)):
        raise ValueError('Database or checker changed during publication')
    report = json.loads(raw)
    if report.get('format') == 'metamath-browser-saved-audit-v1':
        report = json.loads(report['report_json'])
    sources = {p.relative_to(root).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
               for p in db.files}
    validate_report(report, db)
    claimed = {name.replace('\\', '/'): digest for name, digest in report['sources'].items()}
    if (db.changed() or claimed != sources or report.get('source_main') != item['name']
            or report['audit_implementation'] != audit['compatibility']['audit_implementation']
            or report['verifier_hashes'] != audit['compatibility']['verifier_hashes']):
        raise ValueError('Prepared views require a current verified browser report')
    from certificates import verify_restrictions
    verify_restrictions(db, report)
    trace = EssentialTrace(db, report)

    def packed(value):
        if not isinstance(value, str):
            value = json.dumps(value, separators=(',', ':'))
        compressed = gzip.compress(value.encode(), compresslevel=4, mtime=0)
        path = 'databases/' + hashlib.sha256(compressed).hexdigest() + '.bin'
        (output / path).write_bytes(compressed)
        return path

    # Many definitions share the same derivation. Store it once and load
    # just that theorem when the reader follows a reference in the proof.
    symbols = typography(db.symbols)
    lemmas = report['restricted_lemmas']
    proofs = [packed(proof_page(db.statements,lemmas,i,symbols)) for i in range(len(lemmas))]
    certificates = {}
    def save(label, html):
        certificates[label] = packed(html)
    summary = page(report, item['name'], private_url='#database', symbols=db.symbols, emit_certificate=save, source_note='Published audit loaded.')
    # Store one copy of the shared report. A certificate is inserted after its
    # lookup form, exactly as in the interactive Python renderer.
    index = dict(report=audit['sha256'], bundle=item['bundle'], checker=audit['compatibility'],
                 labels=item['native_input']['labels'], summary=packed(summary), certificates=certificates, proofs=proofs)

    # Use the reversible reductions of the same strict grammar to extract all
    # constructors in one pass, including unit conversions and expanded rules.
    masks = {}
    closures = {}
    for constructor, names in trace.definitions.items():
        mask = 0
        for name in names:
            mask |= trace.bits[name] | trace.definition_mask(name)
        closures[constructor] = mask

    hints = report.get('statement_constructors')
    if hints is not None and not isinstance(hints, dict):
        raise ValueError('Invalid saved statement constructor index')

    def collect(statement, symbols):
        if statement.kind not in ('$p', '$e'):
            return
        if hints is not None and hints.get(statement.label) != sorted(symbols):
            raise ValueError('Saved statement constructors do not match '+statement.label)
        mask = 0
        for constructor in symbols:
            mask |= closures.get(constructor, 0)
        for name in statement.hypotheses:
            if db.statements[name].kind == '$e':
                mask |= masks[name]
        masks[statement.label] = mask

    # Derive the masks from the database. A stale or incomplete saved index
    # must never remove a statement's own definitions from its premises.
    wheel = str(root / 'web/vendor/lark.whl')
    sys.path.insert(0, wheel)
    try:
        verify_grammar(db, record_constructors=collect)
    finally:
        sys.path.remove(wheel)
    if hints is not None and len(hints) != len(masks):
        raise ValueError('Unexpected entries in the saved statement constructor index')

    # Encode sets in $a source order. The browser requests just one group
    # plus the common logical axiom table when a visitor asks for premises.
    table = [dict(**trace.premise(s), definition=s.label in trace.rows)
             if s.expression[0] == '|-' else None for s in trace.axioms]
    index.update(axioms=packed(table), group_size=GROUP, groups={})
    group = {}

    def encode(bits):
        return b64encode(bits.to_bytes((bits.bit_length()+7)//8, 'little')).decode()

    def flush():
        if group:
            index['groups'][group['number']] = packed(group)
            group.clear()

    def emit(statement, used, needed, retained, protected, support, helpers):
        number = (statement.number-1)//GROUP
        if group and group['number'] != number:
            flush()
        group['number'] = number
        group.setdefault('omitted', {})[statement.label] = encode(used & ~(retained | protected))
        group.setdefault('rows', {})[statement.label] = [
            encode(used & retained), encode(needed), encode(retained), encode(protected),
            (used & ~(retained | protected)).bit_count(), encode(support), encode(helpers)]

    counts = trace.premise_counts(emit=emit, statement_masks=masks)
    flush()
    index['helpers'] = packed(list(trace.helpers))
    index['counts'] = packed(counts_page(counts))
    if db.changed():
        raise ValueError('Database changed during publication')
    return packed(index)

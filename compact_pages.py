"""Render the loaded database if the native HTML generator cannot finish."""
from html import escape
import re
from urllib.parse import quote


PAGE_SIZE = 100
PROOF_PAGE_SIZE = 150
THEOREM_LIST = re.compile(r'mmtheorems([0-9]*)\.html\Z')
COMMENT_REFERENCE = re.compile(r'(?<!\S)~\s+([A-Za-z0-9_.-]+)')


def link(url, label):
    return f'<a href="{escape(url, quote=True)}">{escape(label)}</a>'


def statement_url(label):
    return quote(label, safe='') + '.html'


def description(db, text):
    pieces = []
    start = 0
    for match in COMMENT_REFERENCE.finditer(text):
        label = match[1]
        if label in db.statements and db.statements[label].number:
            pieces.append(escape(text[start:match.start()]))
            pieces.append(link(statement_url(label), label))
            start = match.end()
    pieces.append(escape(text[start:]))
    return ''.join(pieces)


def contents(db):
    items = []
    levels = [0, 0, 0, 0]
    for section in db.sections:
        start = section['start']
        if start > len(db.assertions):
            continue
        level = section['level']
        levels[level - 1] += 1
        levels[level:] = [0] * (len(levels) - level)
        section_number = '.'.join(str(number) for number in levels[:level] if number)
        end = max(start, section['end'])
        first = db.assertions[start - 1]
        last = db.assertions[end - 1]
        href = f'mmtheorems{(start - 1) // PAGE_SIZE + 1}.html#{quote(first.label, safe="")}'
        statements = link(statement_url(first.label), f'{first.number} {first.label}')
        if end != start:
            statements += ' – ' + link(statement_url(last.label), f'{last.number} {last.label}')
        items.append(f'<li class="level-{level}"><strong>{section_number}</strong> '
                     f'{link(href, section["title"])} <small>{statements}</small></li>')
    return ('<h1>Table of Contents</h1><p>' +
            link('mmtheorems1.html', 'Theorem list') + ' · ' +
            link('mmdefinitions.html', 'Definitions') + ' · ' +
            link('mmascii.html', 'Symbols') + '</p><ul class="compact-toc">' + ''.join(items) + '</ul>')


def pagination(filename, parameter, requested, count, size):
    last = max(1, (count + size - 1) // size)
    number = max(1, min(requested, last))
    links = []
    for move, title in ((-1, 'Previous page'), (1, 'Next page')):
        target = number + move
        if 1 <= target <= last:
            href = (f'mmtheorems{target}.html' if parameter is None else
                    f'{filename}?{parameter}={target}#{parameter}')
            links.append(link(href, title))
    bar = f'<p>Page {number} of {last}'
    if links:
        bar += ' · ' + ' · '.join(links)
    return (number - 1) * size, bar + '</p>'


def theorem_list(db, number):
    start, navigation = pagination(None, None, number, len(db.assertions), PAGE_SIZE)
    rows = []
    for stmt in db.assertions[start:start + PAGE_SIZE]:
        label = escape(stmt.label, quote=True)
        rows.append(f'<tr id="{label}"><td>{stmt.number}</td><th scope="row">'
                    f'{link(statement_url(stmt.label), stmt.label)}</th>'
                    f'<td>{db.math(stmt.expression)}<br>{description(db, stmt.description)}</td></tr>')
    return ('<h1>Theorem List</h1><p>' + link('mmtheorems.html', 'Table of Contents') +
            '</p>' + navigation + '<table><tbody>' + ''.join(rows) + '</tbody></table>' + navigation)


def proof(db, stmt, number):
    try:
        rows, conclusion = db.expand_proof(stmt.label)
    except (ValueError, IndexError, KeyError) as error:
        return '<h2 id="proof">Proof</h2><p>' + escape(str(error)) + '</p>'
    filename = statement_url(stmt.label)
    start, navigation = pagination(filename, 'proof', number, len(rows), PROOF_PAGE_SIZE)
    rendered = []
    for i, (ref, arguments, expression) in enumerate(rows[start:start + PROOF_PAGE_SIZE], start + 1):
        reference = (statement_url(ref) if db.statements[ref].number else
                     '#hyp-' + quote(ref, safe=''))
        steps = ', '.join(link(
            f'{filename}?proof={(step - 1) // PROOF_PAGE_SIZE + 1}#step-{step}', str(step)
        ) for step in arguments)
        rendered.append(f'<tr id="step-{i}"><th scope="row">{i}</th><td>{steps}</td>'
                        f'<td>{link(reference, ref)}</td><td>{db.math(expression)}</td></tr>')
    return ('<h2 id="proof">Proof of Theorem</h2><p>' +
            link(f'{filename}?proof={(conclusion - 1) // PROOF_PAGE_SIZE + 1}#step-{conclusion}',
                 f'Conclusion at step {conclusion}') +
            '</p>' + navigation + '<table><thead><tr><th>Step</th><th>Hypotheses</th>'
            '<th>Reference</th><th>Expression</th></tr></thead><tbody>' + ''.join(rendered) +
            '</tbody></table>' + navigation)


def statement(db, label, proof_page, uses_page):
    stmt = db.statements[label]
    hypotheses = ''.join(f'<tr id="hyp-{escape(name, quote=True)}"><th scope="row">{escape(name)}</th>'
                         f'<td>{db.math(db.statements[name].expression)}</td></tr>'
                         for name in stmt.hypotheses)
    out = [f'<h1>{escape(label)}</h1><p>{stmt.kind} · {stmt.number}</p>',
           '<p>' + description(db, stmt.description) + '</p>',
           '<table><tbody>' + hypotheses + '<tr><th scope="row">Assertion</th><td>' +
           db.math(stmt.expression) + '</td></tr></tbody></table>']
    if stmt.disjoint:
        pairs = ', '.join(db.math(pair) for pair in stmt.disjoint)
        out.append('<p>Distinct variable pairs: ' + pairs + '</p>')
    if stmt.kind == '$p':
        out.append(proof(db, stmt, proof_page))
    users = db.users.get(label, ())
    if users:
        start, navigation = pagination(statement_url(label), 'uses', uses_page, len(users), PAGE_SIZE)
        refs = ' '.join(link(statement_url(user), user) for user in users[start:start + PAGE_SIZE])
        out.extend(['<h2 id="uses">Used by</h2>', navigation, '<p>' + refs + '</p>'])
    out.append('<p>' + link('mmtheorems.html', 'Table of Contents') + '</p>')
    return ''.join(out)


def page(db, filename, proof_page=1, uses_page=1):
    theorems = THEOREM_LIST.fullmatch(filename)
    if theorems:
        body = theorem_list(db, int(theorems[1])) if theorems[1] else contents(db)
    elif filename == 'mmdefinitions.html':
        links = (link(statement_url(stmt.label), stmt.label) for stmt in db.assertions
                 if stmt.kind == '$a' and stmt.label.startswith('df-'))
        body = '<h1>Definitions</h1><p>' + ' '.join(links) + '</p>'
    elif filename == 'mmascii.html':
        body = '<h1>Symbols</h1><ul>' + ''.join(
            f'<li><code>{escape(symbol)}</code> {db.math((symbol,))}</li>' for symbol in sorted(db.symbols)
        ) + '</ul>'
    else:
        body = statement(db, filename.removesuffix('.html'), proof_page, uses_page)
    return body

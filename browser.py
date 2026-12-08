"""Local, dependency-free Metamath database and proof browser (Python 3.10+)."""
from __future__ import annotations

import argparse
from collections import OrderedDict
from dataclasses import dataclass, field
from html import escape, unescape
from html.parser import HTMLParser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from itertools import combinations
from pathlib import Path
import re
import threading
from urllib.parse import parse_qs, urlencode, urlsplit
import webbrowser

ROOT = Path(__file__).resolve().parent
TOKEN = re.compile(r"\$\([\s\S]*?\$\)|[^\s]+")


@dataclass(slots=True)
class Statement:
    label: str
    kind: str
    expression: tuple
    number: int = 0
    description: str = ""
    hypotheses: tuple = ()
    disjoint: tuple = ()
    proof: tuple = ()
    section: int = -1
    source: str = ""
    line: int = 0
    dependencies: tuple = ()
    order: int = 0
    expression_types: tuple = ()


class SafeMath(HTMLParser):
    """Keep only text and simple mathematical typography from $t definitions."""
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.parts = []

    def handle_starttag(self, tag, attrs):
        if tag in {"sub", "sup", "i", "b"}:
            self.parts.append(f"<{tag}>")

    def handle_endtag(self, tag):
        if tag in {"sub", "sup", "i", "b"}:
            self.parts.append(f"</{tag}>")

    def handle_data(self, data):
        self.parts.append(escape(data))


class Database:
    def __init__(self, path, root=None):
        self.path = Path(path).resolve()
        self.root = Path(root or self.path.parent).resolve()
        self.files = {}
        self.statements = {}
        self.assertions = []
        self.sections = []
        self.symbols = {}
        self.declared_symbols = set()
        self.typesetting_comments = []
        self.users = {}
        self.proof_cache = OrderedDict()
        self.lock = threading.RLock()
        self._parse()

    def changed(self):
        return any(not p.exists() or (p.stat().st_mtime_ns, p.stat().st_size) != stamp
                   for p, stamp in self.files.items())

    def _tokens(self, path):
        path = path.resolve()
        if not path.is_relative_to(self.root):
            raise ValueError("Include files must stay inside the browser folder: " + str(path))
        if path in self.files:
            return
        stat = path.stat()
        self.files[path] = (stat.st_mtime_ns, stat.st_size)
        source = path.read_text(encoding="utf-8-sig")
        source_name = str(path.relative_to(self.root))
        # Advance one newline cursor instead of counting two slices per token.
        # Each newline is visited once, including those inside comments.
        newline = source.find("\n")
        line = 1
        iterator = iter(TOKEN.finditer(source))
        for match in iterator:
            position=match.start()
            while newline!=-1 and newline<position:
                line+=1;newline=source.find("\n",newline+1)
            token_line = line
            value = match.group()
            if value == "$[":
                name = next(iterator).group()
                end = next(iterator)
                if end.group() != "$]":
                    raise ValueError("Malformed include in " + str(path))
                yield from self._tokens(self.root / name)
            else:
                yield value, source_name, token_line

    def _comment(self, text):
        if "$t" in text:
            self.typesetting_comments.append("$(" + text + "$)")
            # Strip C-style comments so examples cannot override real definitions.
            defs = re.sub(r"/\*[\s\S]*?\*/", "", text)
            quoted = r'''(?:"(?:[^"]|"")*"|'(?:[^']|'')*')'''
            for match in re.finditer(r"althtmldef\s+(" + quoted + r")\s+as\s+(" + quoted + r"(?:\s*\+\s*" + quoted + r")*)\s*;", defs):
                def decode(q):
                    return q[1:-1].replace(q[0] * 2, q[0])
                symbol = decode(match[1])
                rendered = "".join(decode(q.group()) for q in re.finditer(quoted, match[2]))
                parser = SafeMath()
                parser.feed(rendered)
                self.symbols[symbol] = "".join(parser.parts)
            return ""
        lines = text.splitlines()
        for i, line in enumerate(lines[:-1]):
            border = line.strip()
            level = next((n for n, pattern in enumerate(("#*", "=-", "-.", ".."), 1)
                          if len(border) >= 10 and border.startswith(pattern * 3)), None)
            if level:
                title = lines[i + 1].strip()
                if not title or title.startswith(("#*", "=-", "-.", "..")):
                    continue
                self.sections.append({"title": title, "level": level,
                                      "start": len(self.assertions) + 1, "intro": text})
                return ""
        return text.strip()

    def _parse(self):
        tokens = iter(self._tokens(self.path))
        floats, essentials, disjoint, variables, scopes = [], [], [], set(), []
        symbols = {}
        floating_types = {}
        pending = ""
        label = None
        for value, source, line in tokens:
            if value.startswith("$("):
                description = self._comment(value[2:-2])
                if description:
                    pending = description
                continue
            if value == "${":
                scopes.append((len(floats), len(essentials), len(disjoint), variables.copy()))
                continue
            if value == "$}":
                f, e, d, variables = scopes.pop()
                del floats[f:]
                del essentials[e:]
                del disjoint[d:]
                pending = ""
                continue
            if value not in {"$c", "$v", "$d", "$f", "$e", "$a", "$p"}:
                label, label_source, label_line = value, source, line
                continue
            kind = value
            body, proof = [], []
            destination = body
            for token, _, _ in tokens:
                if token.startswith("$("):
                    continue
                if token == "$.":
                    break
                if token == "$=":
                    destination = proof
                elif destination is body:
                    body.append(symbols.setdefault(token, token))
                else:
                    destination.append(token)
            else:
                raise ValueError(f"Unterminated {kind} statement in {source}:{line}")
            if kind == "$c":
                self.declared_symbols.update(body)
            elif kind == "$v":
                variables.update(body)
                self.declared_symbols.update(body)
            elif kind == "$d":
                disjoint.extend(combinations(body, 2))
            elif kind in {"$f", "$e", "$a", "$p"}:
                if not label or label in self.statements:
                    raise ValueError(f"Missing or duplicate label: {label}")
                statement = Statement(label, kind, tuple(body), description=pending,
                                      source=label_source, line=label_line,
                                      order=len(self.statements))
                present=set(body)
                statement.expression_types=tuple(floating_types[h] for h in floats if floating_types[h][0] in present)
                self.statements[label] = statement
                if kind == "$f":
                    floats.append(label)
                    floating_types[label] = (statement.expression[1], statement.expression[0])
                elif kind == "$e":
                    essentials.append(label)
                else:
                    needed = set(body) & variables
                    for hyp in essentials:
                        needed.update(set(self.statements[hyp].expression) & variables)
                    selected = [h for h in floats if self.statements[h].expression[1] in needed] + essentials
                    statement.hypotheses = tuple(sorted(selected, key=lambda h: self.statements[h].order))
                    statement.disjoint = tuple(sorted({tuple(sorted((a, b))) for a, b in disjoint if a in needed and b in needed}))
                    statement.number = len(self.assertions) + 1
                    statement.section = len(self.sections) - 1
                    # Only the reference list of a compressed proof contains
                    # labels. Reuse their strings across expressions and proofs.
                    start = 1 if proof and proof[0] == "(" else 0
                    end = proof.index(")") if start else len(proof)
                    dependencies = {}
                    for i in range(start, end):
                        reference = self.statements.get(proof[i])
                        if reference is not None:
                            proof[i] = reference.label
                            if reference.number:
                                dependencies[reference.label] = None
                    statement.proof = tuple(proof)
                    statement.dependencies = tuple(dependencies)
                    for dep in statement.dependencies:
                        self.users.setdefault(dep, []).append(label)
                    self.assertions.append(statement)
                label = None
            pending = ""
        if scopes:
            raise ValueError("Unclosed ${ scope")
        for i, section in enumerate(self.sections):
            section["end"] = next((s["start"] - 1 for s in self.sections[i + 1:] if s["level"] <= section["level"]), len(self.assertions))

    def math(self, expression):
        return '<span class="math">' + " ".join(self.symbols.get(t, escape(t)) for t in expression) + "</span>"

    def expand_proof(self, label):
        with self.lock:
            if label in self.proof_cache:
                self.proof_cache.move_to_end(label)
                return self.proof_cache[label]
            target = self.statements[label]
            rows, stack, saved = [], [], []
            def apply(reference):
                if reference == "?":
                    raise ValueError("This proof is unfinished (contains ?).")
                rule = self.statements[reference]
                count = len(rule.hypotheses)
                if rule.kind in {"$f", "$e"}:
                    expression, arguments = rule.expression, []
                else:
                    if len(stack) < count:
                        raise ValueError("Proof stack underflow at " + reference)
                    arguments = stack[-count:] if count else []
                    if count:
                        del stack[-count:]
                    substitution = {}
                    for hyp, row_id in zip(rule.hypotheses, arguments):
                        hypothesis = self.statements[hyp]
                        actual = rows[row_id - 1][2]
                        if hypothesis.kind == "$f":
                            if not actual or actual[0] != hypothesis.expression[0]:
                                raise ValueError("Type mismatch at " + reference)
                            substitution[hypothesis.expression[1]] = actual[1:]
                    def subst(expr):
                        return tuple(t for symbol in expr for t in substitution.get(symbol, (symbol,)))
                    for hyp, row_id in zip(rule.hypotheses, arguments):
                        hypothesis = self.statements[hyp]
                        if hypothesis.kind == "$e" and subst(hypothesis.expression) != rows[row_id - 1][2]:
                            raise ValueError("Hypothesis mismatch at " + reference)
                    expression = subst(rule.expression)
                rows.append((reference, tuple(arguments), expression))
                stack.append(len(rows))
                if len(rows) > 200000:
                    raise ValueError("Proof exceeds the viewer's 200,000-step limit.")
            proof = target.proof
            if proof and proof[0] == "(":
                end = proof.index(")")
                labels = target.hypotheses + proof[1:end]
                accumulator = 0
                for char in "".join(proof[end + 1:]):
                    if "A" <= char <= "T":
                        number = 20 * accumulator + ord(char) - ord("A") + 1
                        accumulator = 0
                        if number <= len(labels):
                            apply(labels[number - 1])
                        else:
                            stack.append(saved[number - len(labels) - 1])
                    elif "U" <= char <= "Y":
                        accumulator = 5 * accumulator + ord(char) - ord("U") + 1
                    elif char == "Z":
                        saved.append(stack[-1])
                    elif char == "?":
                        apply("?")
                    else:
                        raise ValueError("Invalid compressed proof character: " + char)
                if accumulator:
                    raise ValueError("Truncated compressed proof")
            else:
                for reference in proof:
                    apply(reference)
            if len(stack) != 1 or rows[stack[0] - 1][2] != target.expression:
                raise ValueError("Proof does not finish with the stated conclusion.")
            result = (rows, stack[0])
            self.proof_cache[label] = result
            if len(self.proof_cache) > 8:
                self.proof_cache.popitem(last=False)
            return result



if __name__ == '__main__':
    from site_server import serve
    parser = argparse.ArgumentParser(description='Local Metamath Proof Explorer')
    parser.add_argument('--port', type=int, default=8765)
    parser.add_argument('--no-browser', action='store_true')
    args = parser.parse_args()
    serve(port=args.port, launch=not args.no_browser)

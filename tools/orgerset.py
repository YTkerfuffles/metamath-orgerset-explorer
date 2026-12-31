"""Lossless Git storage for orgerset.mm. Join on disk before publishing."""
import argparse
import hashlib
import json
from pathlib import Path
import re
from tempfile import NamedTemporaryFile

ROOT = Path(__file__).resolve().parents[1]
PARTS = ROOT / "orgerset"
MAIN = ROOT / "orgerset.mm"
HEADER = re.compile(
    rb"(?m)^[ \t]*\$\([ \t]*\r?\n[ \t]*#{4,}[ \t]*\r?\n"
    rb"([^\n]+)\n[ \t]*#{4,}[ \t]*\r?$"
)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_hash(path):
    total = hashlib.sha256()
    with path.open("rb") as source:
        for block in iter(lambda: source.read(1024**2), b""):
            total.update(block)
    return total.hexdigest()


def sections(data):
    headings = list(HEADER.finditer(data))
    if not headings:
        raise ValueError("No top-level TOC headings found")
    # Keep the opening declarations with the first part.
    for i, match in enumerate(headings):
        title = match[1].decode().strip()
        slug = re.sub("[^a-z0-9]+", "-", title.lower())[:65].strip("-")
        name = f"{i+1:02d}-{slug}.mm"
        start = match.start() if i else 0
        end = headings[i+1].start() if i+1 < len(headings) else len(data)
        yield name, title, data[start:end]


def assemble(folder, output):
    manifest = json.loads((folder / "manifest.json").read_bytes())
    remaining = {p.name for p in folder.glob("*.mm")}
    total = hashlib.sha256()
    if not manifest["parts"]:
        raise ValueError("Empty section manifest")
    for index, entry in enumerate(manifest["parts"], 1):
        name = entry["file"]
        if name not in remaining:
            raise ValueError(f"Missing or repeated part: {name}")
        remaining.remove(name)
        path = folder / name
        if path.is_symlink() or path.stat().st_size >= 100 * 1024**2:
            raise ValueError(f"Invalid or oversized part: {name}")
        block = path.read_bytes()
        if digest(block) != entry["sha256"]:
            raise ValueError(f"Changed part: {name}")
        headings = list(HEADER.finditer(block))
        if (len(headings) != 1 or headings[0][1].decode().strip() != entry["title"]
                or (index > 1 and headings[0].start() != 0)):
            raise ValueError(f"Invalid top-level heading in {name}")
        total.update(block)
        if output is not None:
            output.write(block)
    if remaining or total.hexdigest() != manifest["sha256"]:
        raise ValueError("Unexpected parts or incorrect combined hash")
    return total.hexdigest()


def join(folder, target, previous=None):
    with NamedTemporaryFile(dir=target.parent, delete=False) as out:
        temporary = Path(out.name)
    try:
        with temporary.open("wb") as stream:
            expected = assemble(folder, stream)
        if target.exists():
            actual = file_hash(target)
            if actual == expected:
                return expected
            if actual != previous:
                raise ValueError(f"Preserve or move the differing local file first: {target}")
        temporary.replace(target)
        return expected
    finally:
        temporary.unlink(missing_ok=True)


def split(source, folder):
    raw = source.read_bytes()
    parts = list(sections(raw))
    if any(len(block) >= 100 * 1024**2 for _, _, block in parts):
        raise ValueError("A single section exceeds the Git file size limit")
    folder.mkdir(exist_ok=True)
    old = set(folder.glob("*.mm"))
    if old or (folder / "manifest.json").exists():
        assemble(folder, None)  # never overwrite unverified local edits
    entries = []
    for name, title, block in parts:
        path = folder / name
        old.discard(path)
        if not path.exists() or path.read_bytes() != block:
            path.write_bytes(block)
        entries.append(dict(file=name, title=title, sha256=digest(block)))
    for path in old:
        path.unlink()
    manifest = dict(sha256=digest(raw), parts=entries)
    (folder / "manifest.json").write_bytes(
        (json.dumps(manifest, ensure_ascii=False, indent=2) + "\n").encode())
    return assemble(folder, None)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    commands = cli.add_subparsers(dest="command", required=True)
    commands.add_parser("split").add_argument("source", type=Path)
    commands.add_parser("join")
    commands.add_parser("check").add_argument("source", type=Path)
    args = cli.parse_args()
    if args.command == "split":
        previous = assemble(PARTS, None) if (PARTS / "manifest.json").exists() else None
        if MAIN.exists() and file_hash(MAIN) not in (previous, file_hash(args.source)):
            cli.error("Reconcile local orgerset.mm edits before updating the sections")
        result = split(args.source, PARTS)
        join(PARTS, MAIN, previous)
    elif args.command == "join":
        result = join(PARTS, MAIN)
    else:
        result = assemble(PARTS, None)
        if file_hash(args.source) != result:
            cli.error("Split database differs from source")
    print("orgerset.mm SHA-256", result)

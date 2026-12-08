"""Private rendering copies using declarations from currently available sources."""
from html import escape, unescape
from pathlib import Path
import re

LEX=re.compile(r'/\*[\s\S]*?\*/|"(?:[^"]|"")*"|\'(?:[^\']|\'\')*\'|[^\s;\'"+]+|[+;]')


def commands(comment):
    marker=re.search(r'\$t\b',comment)
    if not marker:return []
    body=comment[marker.end():-2];start=None;parts=[];result=[]
    for match in LEX.finditer(body):
        token=match.group()
        if token.startswith('/*'):continue
        if start is None:start=match.start()
        if token==';':
            if parts:result.append((parts,body[start:match.end()]))
            start=None;parts=[]
        else:parts.append(token)
    return result


def string(parts):
    if not parts or len(parts)%2==0:return None
    values=[]
    for i,part in enumerate(parts):
        if i%2:
            if part!='+':return None
        elif len(part)<2 or part[0] not in "\"'" or part[-1]!=part[0]:return None
        else:values.append(part[1:-1].replace(part[0]*2,part[0]))
    return ''.join(values)


def catalog(sources):
    """Extract display data only; alternate declarations take priority per file."""
    result=[]
    for name,source in sorted(sources.items()):
        alt={};legacy={};settings={}
        for comment in re.findall(r'\$\([\s\S]*?\$\)',source):
            for parts,raw in commands(comment):
                if len(parts)>=4 and parts[0] in ('althtmldef','htmldef') and parts[2]=='as':
                    key=string(parts[1:2]);value=string(parts[3:])
                    if key is not None and value is not None:
                        (alt if parts[0]=='althtmldef' else legacy)[key]=value
                elif parts[0] in ('htmlcss','htmlfont','htmlvarcolor'):
                    value=string(parts[1:])
                    if value is not None:settings[parts[0]]=value
        if alt or legacy or settings:result.append(dict(source=name,symbols={**legacy,**alt},settings=settings))
    return result


def folder_catalog(root):
    from verification import inventory
    sources={}
    root=Path(root)
    for path in sorted(root.iterdir()):
        if not path.is_file() or path.suffix.lower()!='.mm':continue
        try:files=inventory(path,root)
        except (ValueError,OSError):files={path:path.read_bytes()}
        for file,raw in files.items():
            try:sources[file.relative_to(root).as_posix()]=raw.decode('utf-8-sig')
            except UnicodeError:continue
    return catalog(sources)


def quote(value):
    # Separate dollar signs so a decoded string cannot close the MM comment.
    return ' + '.join(('"\'"' if part=="'" else "'"+part+"'")
                      for part in re.split("('|\\$)",value) if part) or "''"


def display_values(names, own, available):
    for name in sorted(names):
        value = own.get(name)
        if value is None:
            candidates = {unescape(item['symbols'][name]): item['symbols'][name]
                          for item in available if name in item.get('symbols', {})}
            value = next(iter(candidates.values())) if len(candidates) == 1 else escape(name) + ' '
        yield name, value


def safe_symbol(value):
    from browser import SafeMath
    safe = SafeMath()
    safe.feed(value)
    return ''.join(safe.parts)


def prepare_compact(database, available):
    own = catalog({'view': '\n'.join(database.typesetting_comments)})
    database.symbols = {name: safe_symbol(value) for name, value in
                        display_values(database.declared_symbols, own[0]['symbols'] if own else {}, available)}


def prepare(database,directory,available=(),progress=lambda message:None):
    # Preserve source text; only include directives and $t comments need edits.
    # In particular, do not tokenize millions of proof tokens a second time.
    root=Path(database.root).resolve();seen=set()
    pieces=re.compile(r'\$\([\s\S]*?\$\)|(?<!\S)\$\[\s+(\S+)\s+\$\](?!\S)')
    def expand(path):
        path=Path(path).resolve()
        if not path.is_relative_to(root):raise ValueError('Include files must stay inside the browser folder: '+str(path))
        if path in seen:return ''
        seen.add(path);source=path.read_text(encoding='utf-8-sig')
        progress('Preparing display | Reading '+path.relative_to(root).as_posix()+' ('+format(len(source),',')+' characters)…')
        if not any(match[1] is not None for match in pieces.finditer(source)):
            return source
        return pieces.sub(lambda match:expand(root/match[1]) if match[1] is not None else match[0],source)
    source=expand(database.path)
    progress('Preparing display | Collecting typesetting declarations…')
    comments=list(re.finditer(r'\$\([\s\S]*?\$\)',source))
    bare=re.sub(r'\$\([\s\S]*?\$\)',' ',source)
    names={name for match in re.finditer(r'(?<!\S)\$[cv](?=\s)([\s\S]*?)\$\.',bare) for name in match[1].split()}
    del bare
    existing=set();settings=set();blocks=[]
    for match in comments:
        comment=match[0]
        if not re.search(r'\$t\b',comment):continue
        blocks.append(match)
        for parts,raw in commands(comment):
            if parts[0]=='althtmldef' and len(parts)>1:existing.add(string(parts[1:2]))
            settings.add(parts[0])
    own=catalog({'view':'\n'.join(match[0] for match in blocks)})
    own_symbols=own[0]['symbols'] if own else {}
    additions=[]
    display_symbols={}
    for name,value in display_values(names,own_symbols,available):
        display_symbols[name]=safe_symbol(value)
        if name not in existing:additions.append('althtmldef '+quote(name)+' as '+quote(value)+';')
    for setting in ('htmlcss','htmlfont','htmlvarcolor'):
        if setting in settings:continue
        values=list(dict.fromkeys(item.get('settings',{}).get(setting) for item in available))
        values=[value for value in values if value is not None]
        if values:
            value='\n'.join(values) if setting=='htmlcss' else values[0]
            additions.append(setting+' '+quote(value)+';')
    if 'htmltitle' not in settings:additions.append('htmltitle "Local Metamath Proof Explorer";')
    database.symbols=display_symbols
    progress('Preparing display | Writing rendering copy ('+format(len(source),',')+' characters)…')
    target=Path(directory)/'render-source.mm'
    end=blocks[0].end()-2 if blocks and additions else len(source)
    with target.open('w',encoding='utf-8') as output:
        for start in range(0,end,1024*1024):
            output.write(source[start:min(start+1024*1024,end)])
        if additions:
            declarations='\n'.join(additions)
            output.write('\n'+declarations+'\n' if blocks else '\n$( $t\n'+declarations+'\n$)')
        for start in range(end,len(source),1024*1024):
            output.write(source[start:start+1024*1024])
        output.write('\n')
    return str(target)

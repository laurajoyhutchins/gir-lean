#!/usr/bin/env python3
"""Selector-normalized parser cost (v2), fixed environment, not semantic resolution.

A written name reference costs 1; each field/selector applied to it costs 1.
The separating dot of a parser projection costs zero.  A dotted identifier is
split into a known imported declaration (longest prefix) and remaining
selectors, or into a bare receiver and selectors.  Names of declarations and
namespace openings are counted as single identifiers, even when qualified.
This is a source metric, not a compressed encoding or kernel-expression size.
"""
from pathlib import Path
from collections import Counter
import json, hashlib
VERSION='selector-normalized-v2'
PROJ='Lean.Parser.Term.proj'
ANON={'','[anonymous]'}
# Do not split a quoted component containing a literal period.
def components(name):
    out=[];part=[];quoted=False
    for ch in name:
        if ch=='«':quoted=True
        if ch=='.' and not quoted:
            out.append(''.join(part));part=[];continue
        part.append(ch)
        if ch=='»':quoted=False
    out.append(''.join(part));return out

def load_names(path, expected_sha256):
    data=Path(path).read_bytes()
    if hashlib.sha256(data).hexdigest()!=expected_sha256:
        raise ValueError('unexpected fixed environment vocabulary')
    names=json.loads(data)
    # Fixed import environment; allow an unqualified/open-namespace suffix
    # at no additional cost. This is lexical, not an elaborator resolver.
    out=set()
    for name in names:
        parts=components(name)
        for i in range(len(parts)):out.add('.'.join(parts[i:]))
    return out

def path_cost(name,known):
    parts=components(name)
    for j in range(len(parts),0,-1):
        if '.'.join(parts[:j]) in known:return 1+len(parts)-j
    return len(parts)

def counts(commands,known):
    c=Counter()
    def visit(t,plain=False,selector=False):
        k=t[0]
        if k=='missing':c['missing']+=1;return
        if k in ('ident','atom'):
            if t[1] in ANON:c['synthetic']+=1;return
            c[k]+=1
            if k=='atom':c['units']+=1
            else:
                cost=1 if plain else len(components(t[1])) if selector else path_cost(t[1],known)
                c['units']+=cost;c['extra_path_units']+=cost-1
            return
        if k!='node':raise ValueError('unknown syntax tag '+str(k))
        c['nodes']+=1;kind,children=t[1:]
        if kind==PROJ:
            if len(children)!=3 or children[1]!=['atom','.']:raise ValueError('unknown projection syntax')
            visit(children[0]);c['atom']+=1;c['projection_dots']+=1;visit(children[2],selector=True);return
        # Names written as declarations/open namespace directives are not field
        # accesses. This does not count their qualification depth as complexity.
        if kind in ('Lean.Parser.Command.declId','Lean.Parser.Command.openSimple','Lean.Parser.Command.namespace'):
            plain=True
        for child in children:visit(child,plain=plain,selector=selector)
    for t in commands:visit(t)
    return {'metric':VERSION,'tokens':c['units'],'parser_tokens':c['atom']+c['ident'],
            'extra_path_units':c['extra_path_units'],'projection_dots':c['projection_dots'],
            'internal_nodes':c['nodes'],'synthetic':c['synthetic'],'missing':c['missing'],'commands':len(commands)}

def measure(ast,known,expected_imports):
    if ast['imports']!=expected_imports or ast['errors']:raise ValueError('wrong imports or parse errors')
    return counts(ast['commands'],known)


RANK_VERSION = "selector-normalized-lex-v3"

def size_rank(r):
    return (r["tokens"], r["parser_tokens"])

def rank(r):
    h = r["raw_heartbeats"]
    if type(h) is not int or h < 0:
        raise ValueError("invalid heartbeats")
    return (*size_rank(r), h)

"""Trace selected theorem dependencies in lean4export 3.1.0.

Usage: python paths.py proof.ndjson
This utility reads data, with no Lean execution or dependency on the build.
It provides navigation and consistency checks. It does not check proofs.
"""
from array import array
from collections import Counter, deque
from pathlib import Path
import hashlib
import json
import sys

names = [()]
kinds, roots = {}, {}
nodes = array('i')
digest = hashlib.sha256()

def require(test, reason):
    if not test:
        raise ValueError(reason)

def unique(items):
    x = dict(items)
    require(len(x) == len(items), "Repeated JSON key")
    return x

def declare(k, decl, added=()):
    num = decl['name']
    require(num not in kinds, 'Repeated declaration')
    require(not decl.get("isUnsafe", False) and decl.get("safety","safe")=="safe",
            "Unsafe or partial declaration")
    kinds[num] = k
    terms = [decl['type'], *added]
    if 'value' in decl:
        terms.append(decl['value'])
    roots[num] = terms

# Store up to three child indexes in each expression. A negative
# number -n denotes a reference to a declaration named by index n.
# The most negative 32-bit signed integer serves as an end marker.
end = -2**31
def store(a=end,b=end,c=end):
    nodes.extend((a,b,c))

with Path(sys.argv[1]).open("rb") as data:
    line = next(data)
    digest.update(line)
    header = json.loads(line)
    require(header['meta']['format']['version']=='3.1.0', 'Unknown format')
    for line in data:
        digest.update(line)
        row = json.loads(line,object_pairs_hook=unique)
        if "in" in row:
            require(row['in']==len(names), 'Unordered name index')
            name = row['str'] if 'str' in row else row['num']
            part = name['str'] if 'str' in name else name['i']
            names.append(names[name['pre']]+(part,))
        elif "ie" in row:
            require(3*row.pop("ie")==len(nodes), "Unordered expression index")
            (tag,x), = row.items()
            if tag=='const':
                store(-x['name'])
            elif tag=='proj':
                store(x['struct'],-x['typeName'])
            elif tag=='app':
                store(x['fn'],x['arg'])
            elif tag=='letE':
                store(x['type'],x['value'],x['body'])
            elif tag in ('lam','forallE'):
                store(x['type'],x['body'])
            elif tag in ('bvar','sort','natVal','strVal'):
                store()
            else:
                raise ValueError('Unrecognized expression '+tag)
        elif 'il' not in row:
            (k,entry), = row.items()
            if k=='inductive':
                for it in entry['types']:
                    declare('type',it,[-n for n in it['ctors']])
                for it in entry['ctors']:
                    declare('ctor',it)
                for it in entry['recs']:
                    declare('rec',it,[r['rhs'] for r in it['rules']])
            elif k in ('axiom','thm','def','opaque','quot'):
                declare(k,entry)
            else:
                raise ValueError('Unknown declaration '+k)

require(len(names)==len(set(names)),'Repeated name')
byname = {v:k for k,v in enumerate(names)}
def get(s):
    return byname[tuple(s.split('.'))]
def show(k):
    return '.'.join(map(str,names[k]))

n = len(nodes)//3
print("Lean",header["meta"]["lean"]["version"])
print("Export SHA-256",digest.hexdigest())
print("Expressions",n)
print("Declarations",len(kinds))
print("Counts",dict(sorted(Counter(kinds.values()).items())))
expected={get(x) for x in ['Classical.choice','propext','Quot.sound']}
require({k for k in kinds if kinds[k]=='axiom'}==expected,'Unexpected axiom')
print("Axioms", *sorted(map(show,expected)))

def visit(root):
    # Breadth-first over named declarations, depth-first over the
    # unnamed expression terms within each declaration. A shared
    # term only needs scanning at its earliest occurrence.
    done = bytearray(n)
    work = deque([root])
    parent = {root:None}
    while work:
        c = work.popleft()
        stack = roots[c][:]
        while stack:
            i = stack.pop()
            if i<0:
                k=-i
                if k not in parent:
                    require(k in roots, 'Missing referenced declaration '+show(k))
                    parent[k]=c
                    work.append(k)
            elif not done[i]:
                done[i]=1
                for j in range(3*i,3*i+3):
                    v=nodes[j]
                    if v==end: break
                    stack.append(v)
    return parent

def trace(p,j):
    path = []
    while j is not None:
        path.append(j)
        j = p[j]
    return " -> ".join(show(i) for i in reversed(path))

common = ["realize_positive","realize_pulses","Classic.Tuning.make_factory",
          "Classic.paired_integer","Universal.planar_isolation","Universal.lienard_isolation"]
one = ["Alphabet.classical_budget","booleanProducts"]
two = ["Cross.cross","Cross.R_orth","Assign.graph"]
def audit(key,yes,no):
    root = get("Smale13."+key)
    require(kinds[root]=='thm','Missing root theorem')
    p=visit(root)
    print()
    print(show(root),"reached",len(p),"declarations through types, bodies and inductive data.")
    for w in yes:
        idx=get("Thirteen."+w)
        require(idx in p,"No reference to "+w)
        print(trace(p,idx))
    for w in no:
        require(get("Thirteen."+w) not in p,"Unexpected reference to "+w)
        print("No path to Thirteen."+w)
    return p

a = audit("outgrows_powers",one+common,two)
b = audit("estimates",two+common,one)
require(get("Smale13.estimates") not in a and get("Smale13.outgrows_powers") not in b,
        "The two proofs should not refer to each other")
print()
print("Neither standalone theorem refers to the other.")
print("These are paths of explicit references, including types. They do not verify proof validity.")

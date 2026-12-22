"""Check whether two exports differ only in bound variable names.

Usage: python diff_exports.py FIRST.ndjson SECOND.ndjson
No proof checking. Changes other than a name index's numeric suffix
are rejected even if they could be mathematically harmless.
"""
from collections import Counter
from pathlib import Path
from itertools import zip_longest
import hashlib, json, sys

def compare(a,b):
    h,g=hashlib.sha256(),hashlib.sha256()
    modified=set()
    names={0:()}
    def name(r):
        x=r.get("str") or r["num"]
        return names[x["pre"]]+((x.get("str") if "str" in x else x["i"]),)
    def show(key):
        return ".".join(map(str,key))
    def require(ok):
        if not ok: raise ValueError("Unexpected difference at row "+str(i))
    with a.open("rb") as left,b.open("rb") as right:
        for i,(x,y) in enumerate(zip_longest(left,right),1):
            require(x and y)
            h.update(x)
            g.update(y)
            if i==1: require(json.loads(x)["meta"]["format"]["version"]=="3.1.0")
            if x!=y:
                u,v=json.loads(x),json.loads(y)
                require("in" in u and "num" in u and "num" in v)
                require(u["num"]["pre"]==v["num"]["pre"] and u["in"]==v["in"])
                print("Row",i,"name index",u["in"],show(name(u)),"to",show(name(v)))
                modified.add(u["in"])
            if x.startswith(b'{"in":'):
                obj=json.loads(x)
                names[obj["in"]]=name(obj)
    print("First export SHA-256",h.hexdigest())
    print("Second export SHA-256",g.hexdigest())
    print("Rows",i,"changed name indexes",len(modified))
    if not modified:
        print("The exports match byte for byte.")
        return

    # Include every name descending from one of these prefixes.
    affected={i for i,n in names.items()
              if any(n[:len(names[j])]==names[j] for j in modified)}
    count=Counter()
    used=set()
    def test(k,n):
        if n not in affected: return
        if k not in ("lam","forallE","letE"):
            raise ValueError("A modified name appears outside a binder: "+k+" "+show(names[n]))
        used.add(n)
        count[k]+=1
    def scan(k,x):
        for f in ("name","typeName","induct","ctor"):
            if f in x: test(k,x[f])
        for f in ("ctors","levelParams","all"):
            for n in x.get(f,[]): test(k,n)
        for r in x.get("rules",[]): scan("rule",r)
    with a.open("rb") as f:
        for line in f:
            obj=json.loads(line)
            if "ie" in obj:
                obj.pop("ie")
                (k,x),=obj.items()
                if k in ("lam","forallE","letE","proj","const"): scan(k,x)
                elif k not in ("sort","bvar","strVal","natVal","app"): raise ValueError(k)
            elif "il" in obj:
                if "param" in obj: test("param",obj["param"])
            elif "in" not in obj and "meta" not in obj:
                (k,x),=obj.items()
                if k=="inductive":
                    for key,group in x.items():
                        for d in group: scan(key,d)
                elif k in ("axiom","thm","def","opaque","quot"): scan(k,x)
                else: raise ValueError(k)
    print("Affected name indexes, including descendants",len(affected))
    print("Their occurrences, other than in the name table",dict(sorted(count.items())))
    print("Only bound variable names differ. Bound variable references use unchanged de Bruijn indexes.")
if __name__=="__main__":
    compare(*map(Path,sys.argv[1:]))

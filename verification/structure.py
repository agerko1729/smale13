"""Match independent types and all exported dependencies across index changes.

Two lean4export 3.1.0 files may number identical expressions differently.
The separate check on the two main types uses an exact byte match
in formal/compare.py. This additional structural check allows renumbering
of names, universes and expressions. It ignores the names of bound
variables and the distinction between implicit and instance implicit
binders. It preserves every variable's type and its de Bruijn index.
It must be used in combination with a proof checker.
"""
from array import array
import hashlib
import json
import sys

def require(ok,error):
    if not ok:
        raise ValueError(error)

def unique(pairs):
    result = dict(pairs)
    require(len(result)==len(pairs),"Repeated JSON keys")
    return result

class Table:
    """Use exact equality of tuples. Missing reference keys map to -1."""
    def __init__(self,reference):
        self.table=reference
        self.index=array("i")
        self.make=not reference

    def add(self,k,key):
        require(k==len(self.index),"Index repeated or out of order")
        if self.make:
            j=self.table.setdefault(key,len(self.table))
        else:
            j=self.table.get(key,-1)
        self.index.append(j)

def parse(file,tables,check):
    names=[()]
    levels,exprs=map(Table,tables)
    levels.add(0,("zero",))
    l,e=levels.index,exprs.index
    decls=set()
    h=hashlib.sha256()

    def decl(k,d):
        # Preserve every field, translating only references.
        name=names[d["name"]]
        require(name not in decls,"Repeated declaration "+str(name))
        decls.add(name)
        d["name"]=name
        if "induct" in d: d["induct"]=names[d["induct"]]
        for a in ("levelParams","all","ctors"):
            if a in d: d[a]=[names[j] for j in d[a]]
        d["type"]=e[d["type"]]
        if "value" in d: d["value"]=e[d["value"]]
        for r in d.get("rules",[]):
            r["ctor"]=names[r["ctor"]]
            r["rhs"]=e[r["rhs"]]
        check(name,k,d)

    with open(file,"rb") as f:
        head=next(f)
        h.update(head)
        meta=json.loads(head,object_pairs_hook=unique)["meta"]
        require(meta["format"]["version"]=="3.1.0","Wrong format")
        for line in f:
            h.update(line)
            d=json.loads(line,object_pairs_hook=unique)
            if "in" in d:
                require(d.pop("in")==len(names),"Nonsequential names")
                (k,x),=d.items()
                require(k in ("str","num"), "Unexpected name")
                names.append(names[x["pre"]]+((x["str"] if k=="str" else x["i"]),))
            elif "il" in d:
                i=d.pop("il")
                (k,x),=d.items()
                if k=="param": key=k,names[x]
                elif k=="succ": key=k,l[x]
                elif k in ("max","imax"): key=k,l[x[0]],l[x[1]]
                else: raise ValueError(k)
                levels.add(i,key)
            elif "ie" in d:
                i=d.pop("ie")
                (k,x),=d.items()
                if k in ("bvar","strVal","natVal"): key=k,x
                elif k=="sort": key=k,l[x]
                elif k=="const": key=k,names[x["name"]],tuple(l[j] for j in x["us"])
                elif k=="app": key=k,e[x["fn"]],e[x["arg"]]
                elif k=="proj": key=k,names[x["typeName"]],x["idx"],e[x["struct"]]
                elif k=="letE": key=k,e[x["type"]],e[x["value"]],e[x["body"]],x["nondep"]
                elif k in ("forallE","lam"):
                    # Export order can change which of two elaboration
                    # annotations is serialized for a shared expression.
                    mode=x["binderInfo"]
                    if mode=="instImplicit": mode="implicit"
                    key=k,e[x["type"]],e[x["body"]],mode
                else: raise ValueError(k)
                exprs.add(i,key)
            else:
                (k,x),=d.items()
                if k=="inductive":
                    for form in ("types","ctors","recs"):
                        for y in x[form]: decl(form,y)
                elif k in ("thm","axiom","def","opaque","quot"):
                    decl(k,x)
                else: raise ValueError(k)
    require(len(set(names))==len(names),"Repeated name")
    return h.hexdigest(),meta

def compare(statement,proof,pairs):
    links={tuple(a.split(".")):tuple(b.split(".")) for a,b in pairs.items()}
    expected,types={},{}
    tables={},{}
    def keep(n,k,d):
        if n in links:
            require(k=="def" and d["safety"]=="safe" and not d["levelParams"],
                    "Wrong reference declaration "+str(n))
            types[links[n]]=d["value"]
        else:
            expected[n]=k,d
    value,meta=parse(statement,tables,keep)
    require(len(types)==len(links),"Missing type in reference")
    require(len(set(types.values()))==len(links),"Expected pairwise distinct theorem types")
    print("Independent statement export SHA-256",value,flush=True)
    print("Dependent declarations",len(expected),flush=True)
    def match(n,k,d):
        if n in expected:
            require(expected.pop(n)==(k,d),"Different dependency "+str(n))
        if n in types:
            require(k=="thm" and not d["levelParams"] and d["type"]==types.pop(n),
                    "Different theorem type "+str(n))
    val,m=parse(proof,tables,match)
    require(meta==m,"Different headers")
    require(not expected, "Missing dependencies "+str(list(expected)[:3]))
    require(not types, "Missing theorems "+str(list(types)))
    print("Proof export SHA-256",val,flush=True)
    for a,b in pairs.items():
        print(b,"matches",a)
    print("Matched all ten distinct theorem types and their exported dependencies.")
    print("Allowed changes of indexes, binder names and implicit versus instance implicit annotations.")

if __name__=="__main__":
    from claims import pairs
    compare(sys.argv[1],sys.argv[2],pairs)

"""Validate an optional fresh upstream build before using its output alone."""
import hashlib
import json
import os
from pathlib import Path

def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda:f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()

def paths(project, package_root, lean):
    manifest = project/"lake-manifest.json"
    deps = json.loads(manifest.read_text("utf-8"))["packages"]
    option = os.getenv("THIRTEEN_UPSTREAM")
    if not option:
        dirs = [package_root/p["name"]/".lake/build/lib/lean" for p in deps]
        return ([d for d in dirs if d.is_dir()], "Upstream package binaries from local build directories")
    upstream = Path(option).resolve()
    lib = upstream/"lib"
    record = upstream/"upstream.json"
    report = json.loads(record.read_text("utf-8"))
    spec = report["environment"]
    if spec["manifest"]!=sha(manifest) or spec["lean"]!=sha(lean):
        raise ValueError("Fresh upstream build is from a different environment")
    if spec["parser"]!=sha(project/"Imports.lean") or report["runnerSha256"]!=sha(project/"bootstrap.py"):
        raise ValueError("Fresh upstream build used different scripts")
    print("Checking upstream file digests",flush=True)
    found = set()
    for name,(_src,_opts,artifacts) in report["modules"].items():
        subdir = (lib/name.replace(".","/")).parent
        for filename,digest in artifacts.items():
            f = subdir/filename
            if sha(f)!=digest:
                raise ValueError("Upstream artifact digest mismatch "+str(f))
            found.add(f)
    if set(f for f in lib.rglob("*") if f.is_file())!=found:
        raise ValueError("Unexpected upstream files")
    return [lib], "Upstream source build report SHA-256 "+sha(record)

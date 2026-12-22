"""Write the article, its two archives, the latest reply and a combined review package.

Usage: python make_review.py NEW_DIRECTORY

Run on the distributed project with Python 3.10 or later. This program
uses an explicit file list and needs no TeX, Lean or network access.
No Git metadata, compiled project files or machine-specific paths are
included. The article has no byline and links to the public proof repository. Credits and licenses of
earlier works are retained, including those in the Lean source files.
"""
import hashlib
from pathlib import Path
import re
import shutil
import sys
import zipfile

root = Path(__file__).resolve().parent
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=False)
paper = {"smale13.tex", "gaussian.pdf", "rectangle.pdf", "grid.pdf", "tree.pdf",
         "schedule.pdf", "excursion.pdf", "closed.pdf", "contacts.pdf"}
libraries = {"aesop", "batteries", "Cli", "importGraph", "LeanSearchClient", "mathlib",
             "plausible", "proofwidgets", "Qq", "Lean4"}
checkers = ["leanchecker", "lean4lean", "leanchecker-paranoid", "con-ron"]


def sha(p):
    h = hashlib.sha256()
    with p.open("rb") as r:
        for block in iter(lambda: r.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def archive(name, members):
    filename = out / name
    with zipfile.ZipFile(filename, "x") as w:
        for key, path in sorted(members.items()):
            if not path.is_file() or not path.resolve().is_relative_to(root):
                raise ValueError("Missing file or unexpected location for " + key)
            entry = zipfile.ZipInfo(key, (2026, 12, 22, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            method = zipfile.ZIP_STORED if path.suffix == ".xz" else zipfile.ZIP_DEFLATED
            w.writestr(entry, path.read_bytes(), compress_type=method, compresslevel=9)
    with zipfile.ZipFile(filename) as r:
        if r.testzip() is not None or sorted(r.namelist()) != sorted(members):
            raise ValueError("Invalid archive " + name)
        for key, path in members.items():
            if hashlib.sha256(r.read(key)).hexdigest() != sha(path):
                raise ValueError("Invalid archived bytes for " + key)
    print(name, len(members), "files", filename.stat().st_size, "bytes")


dest = "Smale13-journal.pdf"
response = "Smale13-response-3.pdf"
shutil.copyfile(root / "paper/smale13.pdf", out / dest)
shutil.copyfile(root / "review/response-3.pdf", out / response)
archive("Smale13-journal.zip", {k: root / "paper" / k for k in paper})
# Use the exact input list of the audited source build, excluding build directories.
inputs = {}
for row in (root / "verification/verification.txt").read_text("utf-8").splitlines():
    m = re.fullmatch(r"([0-9a-f]{64})  ([\w./-]+)", row)
    if m:
        h, filename = m.groups()
        if ".." in filename.split("/") or filename.startswith("/"):
            raise ValueError("Invalid input name")
        f = root / "formal" / filename
        if sha(f) != h:
            raise ValueError("Changed build input " + filename)
        inputs["formal/" + filename] = f
if len(inputs) != 346:
    raise ValueError("Unexpected source build record")
extra = {"lean-toolchain", "lakefile.toml", "lake-manifest.json", "formal/ArticleStatement.lean",
         "formal/Article.lean", "proof/Article.ndjson.xz", "verification/article.py",
         "verification/check_article.py", "verification/article/report.txt",
         "verification/article/digests.json", "verification/article/compile.log",
         "verification/verification.txt", "verification/upstream.json",
         "verification/library-sources.txt", "checks/change_article.py",
         "verification/article/invalid/summary.txt", "licenses/Lean4-LICENSES"}
extra.update({"formal/Article/Growth.lean", "formal/Article/Nesting.lean",
              "formal/Article/Consequences.lean", "verification/consequences.py",
              "verification/consequences.txt", "verification/structure.py"})
for prog in checkers:
    extra.update({"verification/article/" + prog + ".log",
                  "verification/article/invalid/Smale13.Article.main." + prog + ".log"})
extra.update("licenses/" + lib + "-LICENSE" for lib in libraries)
inputs.update({x: root / x for x in extra})
inputs["README.md"] = root / "REVIEW.md"
archive("Smale13-Lean.zip", inputs)
checks = []
for key in (dest, "Smale13-journal.zip", "Smale13-Lean.zip", response):
    checks.append(sha(out / key) + "  " + key)
(out / "SHA256SUMS").write_bytes(("\n".join(checks) + "\n").encode())

# Keep the proof with the manuscript when the review service accepts just one file.
bundle = out / "Smale13-review-3.zip"
members = (dest, "Smale13-journal.zip", "Smale13-Lean.zip", response, "SHA256SUMS")
with zipfile.ZipFile(bundle, "x") as w:
    for name in members:
        entry = zipfile.ZipInfo(name, (2026, 12, 22, 0, 0, 0))
        entry.create_system = 3
        entry.external_attr = 0o100644 << 16
        w.writestr(entry, (out / name).read_bytes())
with zipfile.ZipFile(bundle) as r:
    if r.namelist() != list(members) or r.testzip() is not None:
        raise ValueError("Unexpected contents in combined package")
    for name in members:
        if hashlib.sha256(r.read(name)).hexdigest() != sha(out / name):
            raise ValueError("Invalid bytes for " + name)
print(bundle.name, bundle.stat().st_size, "bytes, SHA-256", sha(bundle))

import Lean.Elab.ParseImportsFast

open Lean System

/-- Discover the full import graph from the source headers with Lake's parser.
Only modules supplied by the Lean toolchain itself are leaves. -/
def main (args : List String) : IO Unit := do
  let core := (← findSysroot) / "lib" / "lean"
  let mut stack := #[`Thirteen]
  let mut seen : NameSet := {}
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let rel := n.toString.replace "." "/"
    if ← (core / (rel ++ ".olean")).pathExists then continue
    let mut found := false
    for root in args do
      let file := FilePath.mk root / (rel ++ ".lean")
      unless ← file.pathExists do continue
      let imports := (← parseImports' (← IO.FS.readFile file) file.toString).imports
      stack := stack ++ imports.map (·.module)
      IO.println (toJson (n.toString, root, imports.map (fun i => i.module.toString))).compress
      found := true
      break
    unless found do throw <| IO.userError s!"Missing source for {n}."

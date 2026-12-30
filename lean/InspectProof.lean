import Lean.CoreM
import Lean.Util.FoldConsts

/-! Separate inspection tool. Run with lean --run. No file in the proof imports it.
Walk the private kernel declarations instead of using imported axiom summaries. -/
open Lean

def inspectProof (env : Environment) (root : Name) (file : System.FilePath) : IO Unit := do
  let mut stack := #[root]
  let mut seen : Std.HashSet Name := {}
  let mut axioms : NameSet := {}
  let mut counts : Std.HashMap Name Nat := {}
  let names := env.header.moduleNames
  let k := env.toKernelEnv
  while let some n := stack.back? do
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some info := k.find? n | throw <| IO.userError s!"Missing declaration {n}"
    let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"No module for {n}"
    let m := names[idx.toNat]!
    counts := counts.insert m (counts.getD m 0 + 1)
    if info.isUnsafe then throw <| IO.userError s!"Unsafe dependency {n}"
    if let .axiomInfo _ := info then
      axioms := axioms.insert n
    for c in info.type.getUsedConstants do stack := stack.push c
    if let some e := info.value? (allowOpaque := true) then
      for c in e.getUsedConstants do stack := stack.push c
    match info with
    | .inductInfo d =>
      for c in d.ctors do stack := stack.push c
      for c in d.all do stack := stack.push c
    | .recInfo d =>
      for c in d.all do stack := stack.push c
    | _ => pure ()
    if seen.size % 100000 == 0 then IO.println s!"visited {seen.size}"
  let result := axioms.toArray.qsort Name.lt
  IO.println s!"root {root} declarations {seen.size} modules {counts.size} axioms {result}"
  for n in result do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do
      throw <| IO.userError s!"Unexpected axiom {n}"
  IO.FS.withFile file .write fun f => do
    for m in counts.keys.toArray.qsort Name.lt do
      f.putStrLn s!"{m}\t{counts.getD m 0}"

unsafe def main (args : List String) : IO Unit := do
  let [modName, decl, output] := args | throw <| IO.userError "Expected MODULE DECL OUTPUT"
  initSearchPath (← findSysroot)
  withImportModules #[{module := modName.toName}] {} fun env =>
    inspectProof env decl.toName output

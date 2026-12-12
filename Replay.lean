import Lean
import Lean.Replay

/-! Recheck every project declaration using only external imports as a base. -/
open Lean

def inProject (n : Name) : Bool := (`Splitting).isPrefixOf n

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let roots := (if args.isEmpty then ["Splitting"] else args).toArray.map
    (fun n => ({module := n.toName} : Import))
  let src ← importModules roots {} 0
  let mut deps : Array Import := #[]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut mods := 0
  let mut thms := 0
  for name in src.header.moduleNames, md in src.header.moduleData do
    if inProject name then
      mods := mods + 1
      IO.println s!"{name}  {md.constants.size} declarations"
      for imp in md.imports do
        unless inProject imp.module || deps.any (·.module == imp.module) do
          deps := deps.push imp
      for ci in md.constants do
        if ci.isUnsafe || ci.isPartial || ci.isAxiom then
          throw (IO.userError s!"inadmissible declaration {ci.name}")
        if ci.isTheorem then thms := thms + 1
        cs := cs.insert ci.name ci
  if mods == 0 || thms == 0 then throw (IO.userError "empty replay")
  let fresh ← importModules deps {} 0
  if fresh.header.moduleNames.any inProject then
    throw (IO.userError "unexpected project import in base")
  let checked ← fresh.replay cs
  let mut state : CollectAxioms.State := {}
  for (n, _) in cs.toList do
    if (checked.find? n).isNone then throw (IO.userError s!"missing {n}")
    state := (((CollectAxioms.collect n).run checked).run state).2
  for a in state.axioms do
    unless #[`propext, `Quot.sound, `Classical.choice].contains a do
      throw (IO.userError s!"unapproved axiom {a}")
  IO.println s!"PASS: {mods} project modules, {cs.size} unique declarations, {thms} theorem entries"
  IO.println s!"Transitive axiom union: {state.axioms}"
  IO.println "PASS: fresh kernel replay with no project imports in base"

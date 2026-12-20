import Lean

/-! Replay the local declarations together over the external imports alone.
Use the last olean part of each module so private declarations are included,
as in Lean 4.36's LeanChecker.replayFromImports. -/
open Lean

private def modulePart (m : Name) : IO ModuleData := do
  let path ← findOLean m
  let mut files := #[path]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let file := level.adjustFileName path
    if ← file.pathExists then files := files.push file
  let parts ← readModuleDataParts files
  let some (part, _) := parts.back? | throw <| IO.userError s!"Missing module data for {m}"
  return part

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := args.map String.toName
  unless modules.contains `Bridge do throw <| IO.userError "Missing root"
  let mut deps : Array Import := #[]
  let mut localDecls : Std.HashMap Name ConstantInfo := {}
  for m in modules do
    unless (`Bridge).isPrefixOf m do throw <| IO.userError s!"Unexpected module {m}"
    let part ← modulePart m
    for dep in part.imports do
      if (`Bridge).isPrefixOf dep.module then
        unless modules.contains dep.module do throw <| IO.userError s!"Missing {dep.module}"
      else if !deps.any (fun i => i.module == dep.module) then
        deps := deps.push {module := dep.module, importAll := true}
    if m != `Bridge && part.constants.isEmpty then throw <| IO.userError s!"Empty module {m}"
    for ci in part.constants do
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Unexpected postulate {ci.name}"
      if ci.isUnsafe || ci.isPartial then
        let generated := [`GC.duration._unsafe_rec, `GC.Plays._unsafe_rec,
          `GC.Test.Codes.entry._unsafe_rec]
        unless ci.isPartial && generated.contains ci.name do
          throw <| IO.userError s!"Not replayable: {ci.name}"
        IO.println s!"Compiler auxiliary excluded by Lean.Replay: {ci.name}"
        continue
      localDecls := localDecls.insert ci.name ci
  let base ← importModules deps {}
  for m in base.header.moduleNames do
    if (`Bridge).isPrefixOf m then throw <| IO.userError s!"Local import in base: {m}"
  for (n, _) in localDecls do
    if base.contains n then throw <| IO.userError s!"Duplicate declaration {n}"
  let checked ← base.toKernelEnv.replay localDecls
  -- Follow the constants in the kernel, including private proof bodies.
  let mut pending := localDecls.keys.toArray
  let mut seen : NameSet := {}
  let mut used : NameSet := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := checked.find? n | throw <| IO.userError s!"Unknown declaration {n}"
    if let .axiomInfo _ := ci then
      unless [`propext,`Classical.choice,`Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected dependency {n}"
      used := used.insert n
    for dep in ci.getUsedConstantsAsSet do
      if !seen.contains dep then pending := pending.push dep
  IO.println s!"Axiom dependencies of all local declarations: {used.toList}"
  for n in [`GC.Test.proposition_3_4, `GC.Test.five, `GC.Multi.integer_bridge,
            `GC.Target.integer_codes, `GC.Test.Codes.damped_upper] do
    unless (checked.find? n).isSome do throw <| IO.userError s!"Missing replay result {n}"
  IO.println s!"Combined replay passed for {localDecls.size} local declarations in {modules.length} modules including Bridge."

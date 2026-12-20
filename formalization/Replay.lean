import Lean

/-! Replay the local declarations together over the external imports alone.
Use the last olean part of each module so private declarations are included,
as in Lean 4.36's LeanChecker.replayFromImports. Then replay the entire
transitive dependency closure, including the Mathlib proofs, from a fresh
kernel environment. -/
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

private def inProject (m : Name) : Bool :=
  [`Bridge, `Hilbert10, `FixedPointTheorems, `SardMoreira].any (fun n => n.isPrefixOf m)

/-- Check the bodies on the dependency path of a specified result. This
separates actual use by the root from mere presence in an import. -/
private def checkUse (decls : Std.HashMap Name ConstantInfo)
    (root : Name) (expected : List Name) : IO Unit := do
  let mut pending := #[root]
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    let some ci := decls[n]? | throw <| IO.userError s!"Missing project declaration {n}"
    seen := seen.insert n
    for d in ci.getUsedConstantsAsSet do
      if decls.contains d && !seen.contains d then pending := pending.push d
  for n in expected do
    unless seen.contains n do
      throw <| IO.userError s!"Missing proof dependency {n} of {root}"
  IO.println s!"Proof dependencies confirmed for {root}: {expected}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := args.map String.toName
  unless modules.contains `Bridge do throw <| IO.userError "Missing root"
  let mut deps : Array Import := #[]
  let mut localDecls : Std.HashMap Name ConstantInfo := {}
  for m in modules do
    unless inProject m do throw <| IO.userError s!"Unexpected module {m}"
    let part ← modulePart m
    for dep in part.imports do
      if inProject dep.module then
        unless modules.contains dep.module do throw <| IO.userError s!"Missing {dep.module}"
      else if !deps.any (fun i => i.module == dep.module) then
        deps := deps.push {module := dep.module, importAll := true}
    if m != `Bridge && part.constants.isEmpty then throw <| IO.userError s!"Empty module {m}"
    for ci in part.constants do
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Unexpected postulate {ci.name}"
      if ci.isUnsafe || ci.isPartial then
        let generated := [`GC.duration._unsafe_rec, `GC.Plays._unsafe_rec,
          `GC.Test.Codes.entry._unsafe_rec, `GC.Cert.Scan._unsafe_rec,
          `Hilbert10.RegisterMachine.precSem._unsafe_rec,
          `Hilbert10.RegisterMachine.fieldsCode._unsafe_rec,
          `Hilbert10.RegisterMachine.encodedStepFrom._unsafe_rec,
          `Hilbert10.ExpTerm.map._unsafe_rec, `Hilbert10.ExpTerm.eval._unsafe_rec,
          `Hilbert10.ExpTerm.subst._unsafe_rec,
          `Hilbert10.tupleCode._unsafe_rec, `Hilbert10.tupleDrop._unsafe_rec,
          `Hilbert10.PolynomialCode.evalMonomial._unsafe_rec,
          `Hilbert10.PolynomialCode.evalMonomialInt._unsafe_rec,
          "_private.Hilbert10.PolynomialCodeComp.0.Hilbert10.PolynomialCode.natEvalMonomial._unsafe_rec".toName,
          "_private.Hilbert10.PolynomialCodeDenote.0.Hilbert10.PolynomialCode.denoteMonomialFrom._unsafe_rec".toName,
          `Moreira2001.Atlas.main._unsafe_rec]
        let implementations := [`Hilbert10.ExpTerm.ctorIdx._impl,
          `Hilbert10.RegisterMachine.Instr.ctorIdx._impl]
        unless (ci.isPartial && generated.contains ci.name) ||
            (ci.isUnsafe && implementations.contains ci.name) do
          throw <| IO.userError s!"Not replayable: {ci.name}"
        IO.println s!"Compiler auxiliary excluded by Lean.Replay: {ci.name}"
        continue
      if let some c := localDecls[ci.name]? then
        if c != ci then throw <| IO.userError s!"Conflicting declaration {ci.name}"
      localDecls := localDecls.insert ci.name ci
  let base ← importModules deps {}
  for m in base.header.moduleNames do
    if inProject m then throw <| IO.userError s!"Local import in base: {m}"
  for (n, ci) in localDecls do
    if let some ci₀ := base.toKernelEnv.find? n then
      unless ci₀ == ci do throw <| IO.userError s!"Different declaration in base {n}"
      IO.println s!"Identical generated declaration in base: {n}"
  let checked ← base.toKernelEnv.replay localDecls
  -- Follow the constants in the kernel, including private proof bodies.
  let mut pending := localDecls.keys.toArray
  let mut seen : NameSet := {}
  let mut used : NameSet := {}
  let mut allDecls : Std.HashMap Name ConstantInfo := {}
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
    if ci.isPartial || ci.isUnsafe then
      throw <| IO.userError s!"Non-logical execution dependency {n}"
    allDecls := allDecls.insert n ci
    if let .inductInfo v := ci then
      for m in v.all do
        if !seen.contains m then pending := pending.push m
    for dep in ci.getUsedConstantsAsSet do
      if !seen.contains dep then pending := pending.push dep
  IO.println s!"Axiom dependencies of all local declarations: {used.toList}"
  let landmarks := [`GC.theorem_1_3, `GC.Test.proposition_3_4, `GC.Test.five, `GC.Multi.integer_bridge,
            `GC.Target.integer_codes, `GC.Test.Codes.damped_upper,
            `GC.Target.theorem_1_3_proved, `GC.Target.theorem_1_3_AC, `GC.Target.reduction_spec,
            `GC.Cert.freeCheck_pr, `GC.Cert.timeCheck_pr, `Hilbert10.REPred.dioph,
            `dimH_image_le_sardMoreiraBound_of_finrank_le, `brouwer_fixed_point,
            `GC.Target.simultaneous_programs, `GC.Target.simultaneous_failure_programs,
            `GC.Target.verifier_specs, `GC.Target.general_syntax, `GC.Target.scalar_syntax]
  for n in landmarks do
    unless (checked.find? n).isSome do throw <| IO.userError s!"Missing replay result {n}"
  checkUse localDecls `GC.theorem_1_3 [
    `GC.reach_iff_trajectory, `GC.Arithmetic.total_hard, `GC.Arithmetic.prefix_re,
    `Hilbert10.REPred.dioph, `GC.Quad.upper_val, `GC.Quad.specialize,
    `GC.Test.five, `GC.Test.Height.identity, `GC.Test.Height.transfer,
    `GC.Test.Height.rows_ok, `GC.Plant.reflection, `GC.Plant.exact_fold,
    `GC.exact_arrival, `GC.Multi.no_transfer, `GC.Target.instantiate_pr,
    `GC.Cert.ordinary_sound, `GC.Cert.timed_complete, `GC.Cert.timed_cross,
    `GC.JointAnalytic.rank, `dimH_image_le_sardMoreiraBound_of_finrank_le,
    `brouwer_fixed_point, `GC.Cert.Scan.sound, `GC.Cert.scan_complete,
    `GC.Cert.passes_sound, `GC.Cert.passes_complete, `GC.Cert.passes_pr]
  checkUse localDecls `GC.Target.simultaneous_programs [
    `GC.Arithmetic.search_dom, `GC.Target.compileSearch_pr, `GC.Target.pair_spec]
  checkUse localDecls `GC.Target.verifier_specs [
    `GC.Cert.freeCheck_pr, `GC.Cert.timeCheck_pr, `GC.Cert.cert_complete, `GC.Cert.cert_sound]
  checkUse localDecls `GC.Target.reduction_formula [
    `GC.Target.template_spec, `GC.Test.Height.compile, `GC.Target.uniform_drift]
  checkUse localDecls `GC.Target.all_decision_programs [
    `GC.Target.bit_program, `GC.Target.search_spec, `GC.Cert.boxTest_pr,
    `GC.Cert.Direct.one_piece, `GC.Cert.passes_complete, `GC.Arithmetic.search_dom]
  checkUse localDecls `GC.Examples.escape_transfers [
    `GC.Examples.escape_accepts, `GC.Cert.Direct.estimate, `GC.Euler.whole_arc,
    `GC.JointAnalytic.brouwer_parameter, `GC.reach_iff_trajectory]
  checkUse localDecls `GC.Frozen.theorem_1_3_partition [
    `GC.Frozen.control_of_plays, `GC.Frozen.plays_of_control, `GC.Frozen.steers_iff,
    `GC.Target.theorem_1_3_AC, `GC.Target.box_verifier_specs, `GC.Target.decision_programs]
  checkUse localDecls `GC.Cert.joint_endpoint_rank [
    `GC.Cert.clock_rank, `GC.Cert.timed_cross, `GC.Cert.run_project,
    `GC.JointAnalytic.append_rank, `GC.JointAnalytic.invertible]
  checkUse localDecls `GC.Cert.checked_covers [
    `GC.Cert.family_open, `GC.Cert.neighborhood, `GC.Cert.passes_complete,
    `GC.Cert.Tight.sound, `GC.Cert.point_complete, `GC.Cert.point_sound, `GC.Cert.clock_onto]
  checkUse localDecls `GC.Cert.scalar_words [
    `GC.Cert.ordinary_using, `GC.Cert.timed_using, `GC.Cert.family_hit,
    `GC.JointAnalytic.brouwer_parameter, `GC.Cert.run_project, `GC.Run.wordTrajectory,
    `GC.WordTrajectory.map_input, `GC.Target.embed_field, `GC.Cert.pieces_bound]
  checkUse localDecls `GC.Frozen.one_compiler [
    `GC.Target.total_reduction, `GC.Arithmetic.pinned_prefix, `GC.Test.Height.compile,
    `GC.Target.compileSearch_pr, `GC.Arithmetic.machine_iff, `GC.Target.programs_of_computable,
    `GC.Frozen.embed_obstruction, `GC.Frozen.steers_iff, `GC.Plant.exact_fold]
  checkUse localDecls `GC.SignedExamples.compiled_examples [
    `GC.Test.Codes.matrices_onto, `GC.Test.Height.compile,
    `GC.SignedExamples.parabola_unbounded, `GC.SignedExamples.line_bounded,
    `GC.SignedExamples.empty_bounded, `GC.Plant.exact_fold, `GC.Multi.no_transfer]
  IO.println s!"Combined replay passed for {localDecls.size} local declarations in {modules.length} modules including Bridge."

  -- Adding Quot regenerates all three other quotient declarations, just
  -- as in the export check in the official LeanChecker.
  let generated := [`Quot.mk, `Quot.lift, `Quot.ind]
  let decls := generated.foldl (init := allDecls) (·.erase ·)
  IO.println s!"Replaying {allDecls.size} logical declarations including all transitive imports from the empty environment."
  (← IO.getStdout).flush
  let fresh ← (← mkEmptyEnvironment).toKernelEnv.replay decls
  for (n, ci) in allDecls do
    let some ci' := fresh.find? n | throw <| IO.userError s!"Missing fresh replay result {n}"
    unless ci == ci' do throw <| IO.userError s!"Mismatch after fresh replay {n}"
  IO.println s!"Fresh replay passed, all {allDecls.size} entries matched."

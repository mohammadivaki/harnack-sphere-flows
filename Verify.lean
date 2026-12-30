import HarnackSphere

/-!
Run `lake build` and then `lake env lean Verify.lean` in the project directory.
The audit covers every declaration from the modules in `HarnackSphere`, including
private declarations, verifies zero direct or transitive imports from
`HarnackFlows.Harnack.*` (BIS2), and guards the published BIS1 proof routes.
-/

open Lean

private def sourceModules : IO NameSet := do
  let mut modules : NameSet := {}
  unless ← System.FilePath.pathExists "HarnackSphere.lean" do
    throw <| IO.userError "Run Verify.lean in the project directory."
  modules := modules.insert `HarnackSphere
  for path in (← System.FilePath.walkDir "HarnackSphere") do
    if path.extension == some "lean" then
      let stem := String.intercalate "." (path.withExtension "").components
      modules := modules.insert stem.toName
  return modules

private def isProjectModule (m : Name) : Bool :=
  (`HarnackSphere).isPrefixOf m

private def standardAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/- Lean generates runtime implementations for recursive definitions and for
   constructor indices. The audit checks their axiom dependencies too. -/
private def isRuntimeImpl (env : Environment) (ci : ConstantInfo) : Bool := Id.run do
  let .defnInfo d := ci | return false
  if let some p := Compiler.isUnsafeRecName? d.name then
    let some original := env.find? p | return false
    return ci.isPartial && !original.isUnsafe && !original.isPartial
  let .str p "_impl" := d.name | return false
  return ci.isUnsafe && (isCtorIdxCore? env p).isSome && Compiler.getImplementedBy? env p == some d.name &&
    d.value.getUsedConstants.contains `getObjTagNat

run_cmd do
  let env ← getEnv
  let sources ← sourceModules
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut modules : Nat := 0
  let mut used : NameSet := {}
  for m in env.header.moduleNames do
    if (`HarnackFlows.Harnack).isPrefixOf m then
      throwError "Forbidden BIS2 import detected: {m}"
    unless isProjectModule m do continue
    unless sources.contains m do throwError "Imported module {m} has no source"
    let some i := env.getModuleIdx? m | throwError "Missing module {m}"
    modules := modules + 1
    for ci in env.header.moduleData[i.toNat]!.constants do
      let n := ci.name
      if let .axiomInfo _ := ci then throwError "Project axiom {n}"
      if ci.isUnsafe || ci.isPartial then
        unless isRuntimeImpl env ci do throwError "Unsafe or partial declaration {n}"
        logInfo m!"Lean generated the runtime implementation {n}."
      if ci.type.hasSorry || (ci.value? true).any Expr.hasSorry then
        throwError "Incomplete declaration {n}"
      for ax in (← collectAxioms n) do
        unless standardAxioms.contains ax do throwError "Unexpected axiom {ax} in {n}"
        used := used.insert ax
      decls := decls + 1
      if ci.isTheorem then thms := thms + 1
  unless thms > 0 do throwError "No theorems found"
  logInfo m!"Checked {decls} declarations, including {thms} theorems, in {modules} modules."
  logInfo m!"Axioms used by the library: {used.toList}"
  logInfo m!"Verified zero direct or transitive imports of HarnackFlows.Harnack.*."
  for m in sources do
    unless (env.getModuleIdx? m).isSome do logError m!"Source module {m} was not imported"

private def inProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    isProjectModule m

/- Follow constants occurring in proof terms, including private results. -/
private partial def proofTerms (env : Environment) (n : Name)
    (seen : NameSet := {}) : NameSet := Id.run do
  if seen.contains n || !inProject env n then return seen
  let some ci := env.find? n | return seen
  let mut result := seen.insert n
  if let some term := ci.value? true then
    for d in term.getUsedConstants do
      result := proofTerms env d result
  return result

/-- Guard the published BIS1 proof routes (§2–§6). -/
private def routes : List (Name × List Name) := [
  (`HarnackSphere.theorem_1, [
    `HarnackSphere.theorem_15,
    `HarnackSphere.theorem_16_large_p,
    `HarnackSphere.theorem_16_small_p,
    `HarnackSphere.ChartFlow.proposition_12,
    `HarnackSphere.ChartFlow.lemma_11,
    `HarnackSphere.ChartFlow.lemma_10,
    `HarnackSphere.ChartFlow.proposition_9,
    `HarnackSphere.ChartFlow.lemma_8,
    `HarnackSphere.ChartFlow.lemma_7,
    `HarnackSphere.ChartFlow.lemma_6,
    `HarnackSphere.ChartFlow.lemma_5,
    `HarnackSphere.ChartFlow.lemma_4,
    `HarnackSphere.ChartFlow.lemma_3,
    `HarnackSphere.ChartFlow.lemma_2_1,
    `HarnackSphere.ChartFlow.lemma_2_2,
    `HarnackSphere.ChartFlow.lemma_2_3,
    `HarnackSphere.ChartFlow.lemma_2_5,
    `HarnackSphere.ChartFlow.lemma_2_7,
    `HarnackSphere.ChartFlow.lemma_2_9,
    `HarnackSphere.ChartFlow.simons_box_h,
    `HarnackSphere.ChartFlow.gauss_eq,
    `HarnackSphere.ChartFlow.codazzi,
    `HarnackSphere.lemma_14,
    `HarnackSphere.lemma_14_sep,
    `HarnackSphere.eq_5_12,
    `HarnackSphere.eq_5_13,
    `HarnackSphere.strict_parabolic_pos_linear,
    `HarnackSphere.strict_parabolic_pos_first_zero]),
  (`HarnackSphere.theorem_15, [
    `HarnackSphere.ChartFlow.proposition_12,
    `HarnackSphere.lemma_14_sep,
    `HarnackSphere.eq_5_12,
    `HarnackSphere.eq_5_13,
    `HarnackSphere.strict_parabolic_pos_linear]),
  (`HarnackSphere.theorem_16_large_p, [
    `HarnackSphere.ChartFlow.lemma_10,
    `HarnackSphere.ChartFlow.lemma_11,
    `HarnackSphere.lemma_14_sep,
    `HarnackSphere.eq_5_15_grad_est,
    `HarnackSphere.strict_parabolic_pos_first_zero]),
  (`HarnackSphere.theorem_16_small_p, [
    `HarnackSphere.ChartFlow.lemma_10,
    `HarnackSphere.ChartFlow.lemma_11,
    `HarnackSphere.eq_5_15_grad_est,
    `HarnackSphere.strict_parabolic_pos_first_zero]),
  (`HarnackSphere.remark_13_contracting, [
    `HarnackSphere.ChartFlow.proposition_12,
    `HarnackSphere.strict_parabolic_pos_linear]),
  (`HarnackSphere.remark_13_expanding, [
    `HarnackSphere.ChartFlow.proposition_12,
    `HarnackSphere.strict_parabolic_pos_linear]),
  (`HarnackSphere.ChartFlow.proposition_12, [
    `HarnackSphere.ChartFlow.proposition_9,
    `HarnackSphere.ChartFlow.eq_4_13]),
  (`HarnackSphere.ChartFlow.proposition_9, [
    `HarnackSphere.ChartFlow.lemma_4,
    `HarnackSphere.ChartFlow.lemma_5,
    `HarnackSphere.ChartFlow.lemma_6,
    `HarnackSphere.ChartFlow.lemma_7,
    `HarnackSphere.ChartFlow.lemma_8]),
  (`HarnackSphere.proposition_17, [
    `HarnackSphere.uniform_maxInvCurv_bound,
    `HarnackSphere.orig_grad_term_nonneg,
    `HarnackSphere.orig_max_inv_eigen_zero_order_neg,
    `HarnackSphere.ChartFlow.lemma_2_7,
    `HarnackSphere.test_covec_field_box_20,
    `HarnackSphere.quadric_hasConstSectCurv]),
  (`HarnackSphere.makowski_scheuer_lemma_4_7, [
    `HarnackSphere.dualPowerOp_Fhess_nonpos,
    `HarnackSphere.dualCurv_concave,
    `HarnackSphere.dual_max_eigen_zero_order_neg,
    `HarnackSphere.ChartFlow.lemma_2_5,
    `HarnackSphere.test_vec_field_box_02]),
  (`HarnackSphere.polar_duality_sphere, [
    `HarnackSphere.quadric_gauss,
    `HarnackSphere.dualPowerOp_dual_bilinVal]),
  (`HarnackSphere.exists_euclid_shrinking_sphere_flow, [
    `HarnackSphere.euclidMetric_hasConstSectCurv,
    `HarnackSphere.theorem_1,
    `HarnackSphere.theorem_15]),
  (`HarnackSphere.exists_sphere_mcf_and_dual_witness, [
    `HarnackSphere.exists_unitSphere,
    `HarnackSphere.theorem_1,
    `HarnackSphere.proposition_17,
    `HarnackSphere.makowski_scheuer_lemma_4_7,
    `HarnackSphere.polar_duality_sphere])]

run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  for (result, required) in routes do
    let some thm := env.find? result | throwError "Missing result {result}"
    unless thm.isTheorem do throwError "Expected theorem {result}"
    let used := proofTerms env result
    for step in required do
      unless used.contains step do logError m!"{result} does not use {step}"
    checked := checked + 1
  logInfo m!"Verified {checked} published proof routes."

#check HarnackSphere.theorem_1
#check HarnackSphere.theorem_15
#check HarnackSphere.theorem_16_large_p
#check HarnackSphere.theorem_16_small_p
#check HarnackSphere.remark_13_contracting
#check HarnackSphere.remark_13_expanding
#check HarnackSphere.lemma_14
#check HarnackSphere.ChartFlow.proposition_9
#check HarnackSphere.ChartFlow.lemma_10
#check HarnackSphere.ChartFlow.lemma_11
#check HarnackSphere.ChartFlow.proposition_12
#check HarnackSphere.makowski_scheuer_lemma_4_7
#check HarnackSphere.polar_duality_sphere
#check HarnackSphere.proposition_17
#check HarnackSphere.exists_euclid_shrinking_sphere_flow
#check HarnackSphere.exists_sphere_mcf_and_dual_witness

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension.Basic
import HarnackSphere.PreservingConvexity

/-!
# Concrete Space-Form Flow Witnesses in `ℝ^{n+1}` and `S^{n+1}`

This module provides explicit, closed-form shrinking and expanding geodesic sphere solutions in
both Euclidean space `ℝ^{n+1}` (`c = 0`) and the unit sphere `S^{n+1}` (`c = 1`), proving
non-vacuity of the main structures (`SpaceFormFlow`, `SmoothSphereFlow`) and theorems
(`theorem_1`, `theorem_15`, `theorem_16_large_p`, `theorem_16_small_p`, `remark_13_contracting`,
`makowski_scheuer_lemma_4_7`, `polar_duality_sphere`, and `proposition_17`):

1. **Compact unit sphere `UnitSphere m`** (`CompactSpace`, `Nonempty`) and flat Euclidean metric
   `euclidMetric m` with `HasConstSectCurv (euclidMetric m) 0`.
2. **Self-similar shrinking spheres in `ℝ^{n+1}`** (`exists_euclid_shrinking_sphere_flow`, `c = 0`):
   for any `n ≥ 1`, any `f : PosOneHomCurvatureFn n`, and any `p > 0`, the explicit radius
   `R(t) = (1 - (p + 1) f(1)^p t)^{1/(p + 1)}` solves `∂_t x = -f(κ)^p ν`, witnessing `theorem_1`,
   `theorem_15`, `theorem_16_large_p`, `theorem_16_small_p`, and `remark_13_contracting`.
3. **Shrinking geodesic spheres under mean curvature flow in `S^{n+1}`** (`c = 1`, `f = H`, `p = 1`):
   with `a(t) = a₀ e^{nt}` and `b(t) = √(1 - a(t)²)` (`0 < a₀ < 1`),
   `X(y, t) = (b(t) ι_M(y), a(t)) ∈ S^{n+1}` solves `∂_t x = -H ν`, witnessing `SpaceFormFlow`,
   `SmoothSphereFlow`, `theorem_1`, `theorem_15`, `theorem_16_small_p`, `polar_duality_sphere`,
   and `proposition_17`.
4. **Dual expanding geodesic spheres in `S^{n+1}`** (`c = 1`, `F̃ = dualPowerOp (meanCurvFn hn) 1`):
   the exact polar dual `(Z, X)` solves Eq. (6.1) `∂_t x̃ = H̃⁻¹ ν̃`, witnessing
   `makowski_scheuer_lemma_4_7`.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open HarnackFlows HarnackFlows.OperatorCurvatureFn
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

namespace HarnackSphere

/-! ## 1. Unit Sphere Topology (`CompactSpace`, `Nonempty`) and Flat Euclidean Metric -/

/-- The unit sphere `S^m ⊂ ℝ^{m+1}` as the quadric level `{z | ⟨z, z⟩ = 1}`. -/
abbrev UnitSphere (m : ℕ) : Type :=
  {z : Fin (m + 1) → ℝ // (euclidForm (m + 1)).B z z = 1}

instance unitSphere_nonempty (m : ℕ) : Nonempty (UnitSphere m) :=
  ⟨⟨Pi.single (0 : Fin (m + 1)) 1, by
    rw [euclidForm_apply]
    simp [Pi.single_apply]⟩⟩

instance unitSphere_compact (m : ℕ) : CompactSpace (UnitSphere m) := by
  have hS : IsCompact {z : Fin (m + 1) → ℝ | (euclidForm (m + 1)).B z z = 1} := by
    rw [Metric.isCompact_iff_isClosed_bounded]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun z : Fin (m + 1) → ℝ => (euclidForm (m + 1)).B z z) := by
        have : (fun z : Fin (m + 1) → ℝ => (euclidForm (m + 1)).B z z) = fun z => ∑ i, z i * z i := rfl
        rw [this]; fun_prop
      exact isClosed_eq hcont continuous_const
    · rw [isBounded_iff_forall_norm_le]
      refine ⟨1, fun z hz => ?_⟩
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs]
      have hsq : z i * z i ≤ ∑ j : Fin (m + 1), z j * z j :=
        Finset.single_le_sum (fun j _ => mul_self_nonneg (z j)) (Finset.mem_univ i)
      have hsum : ∑ j : Fin (m + 1), z j * z j = 1 := hz
      have hle : z i ^ 2 ≤ 1 := by rw [sq]; exact hsq.trans_eq hsum
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  exact isCompact_iff_compactSpace.mp hS

private lemma euclidForm_smul_left {m : ℕ} (r : ℝ) (u v : Fin m → ℝ) :
    (euclidForm m).B (r • u) v = r * (euclidForm m).B u v := by
  simp [euclidForm_apply, Finset.mul_sum]

private lemma euclidForm_smul_right {m : ℕ} (r : ℝ) (u v : Fin m → ℝ) :
    (euclidForm m).B u (r • v) = r * (euclidForm m).B u v := by
  simp only [euclidForm_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma euclidForm_sum_smul {m n : ℕ} (v : Fin n → ℝ) (u : Fin n → Fin m → ℝ) :
    (euclidForm m).B (∑ i, v i • u i) (∑ j, v j • u j) =
      ∑ i, ∑ j, v i * (v j * (euclidForm m).B (u i) (u j)) := by
  simp only [euclidForm_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private lemma basis_linComb_ne_zero {n : ℕ} {e : Module.Basis (Fin n) ℝ (Fin n → ℝ)}
    {v : Fin n → ℝ} (hv : v ≠ 0) : (∑ i : Fin n, v i • e i : Fin n → ℝ) ≠ 0 := by
  intro h0
  apply hv
  have h1 : e.equivFun (∑ i : Fin n, v i • e i) = 0 := by rw [h0]; exact map_zero e.equivFun
  have h2 : (∑ i : Fin n, v i • e i : Fin n → ℝ) = e.equivFun.symm v := (e.equivFun_symm_apply v).symm
  rwa [h2, LinearEquiv.apply_symm_apply] at h1

private lemma mvfderiv_comp_snd_apply {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {y : M} {t : ℝ} (hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) f t)
    (w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (y, t)) :
    mvfderiv (I.prod 𝓘(ℝ, ℝ)) (fun q : M × ℝ => f q.2) (y, t) w = mvfderiv 𝓘(ℝ, ℝ) f t w.2 := by
  change mvfderiv (I.prod 𝓘(ℝ, ℝ)) (f ∘ Prod.snd) (y, t) w = _
  rw [mvfderiv_comp_apply (y, t) hf (mdifferentiableAt_snd (I := I) (I' := 𝓘(ℝ, ℝ))), mfderiv_snd]
  rfl

private lemma mvfderiv_comp_snd_one {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {f : ℝ → ℝ} {f' : ℝ} {y : M} {t : ℝ} (hf : HasDerivAt f f' t) :
    mvfderiv (I.prod 𝓘(ℝ, ℝ)) (fun q : M × ℝ => f q.2) (y, t) ((0 : TangentSpace I y), (1 : ℝ)) = f' := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f t := hf.differentiableAt.mdifferentiableAt
  let w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (y, t) := ((0 : TangentSpace I y), (1 : ℝ))
  change mvfderiv (I.prod 𝓘(ℝ, ℝ)) (fun q : M × ℝ => f q.2) (y, t) w = f'
  rw [mvfderiv_comp_snd_apply hmd w]
  have h1 : mvfderiv 𝓘(ℝ, ℝ) f t (1 : TangentSpace 𝓘(ℝ, ℝ) t) = f' := by
    rw [TauCeti.mvfderiv_eq_fderiv_apply, hf.hasFDerivAt.fderiv]
    exact one_mul f'
  exact h1

private lemma mvfderiv_comp_fst_apply {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} {y : M} {t : ℝ} (hf : MDifferentiableAt I 𝓘(ℝ, F) f y)
    (w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (y, t)) :
    mvfderiv (I.prod 𝓘(ℝ, ℝ)) (fun q : M × ℝ => f q.1) (y, t) w = mvfderiv I f y w.1 := by
  change mvfderiv (I.prod 𝓘(ℝ, ℝ)) (f ∘ Prod.fst) (y, t) w = _
  rw [mvfderiv_comp_apply (y, t) hf (mdifferentiableAt_fst (I := I) (I' := 𝓘(ℝ, ℝ))), mfderiv_fst]
  rfl

/-- Constant Euclidean metric on `Fin m → ℝ` induced by `euclidForm m`. -/
def euclidMetric (m : ℕ) : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin m → ℝ)) (M := Fin m → ℝ) where
  toContMDiffSection := ⟨fun _ => (euclidForm m).B, by
    intro x
    refine contMDiffAt_bilinearField_of_apply₂ (V := (TangentSpace 𝓘(ℝ, Fin m → ℝ) : (Fin m → ℝ) → Type _)) ?_
    intro V W hV hW
    have hv : ContDiffAt ℝ ∞ (fun z => (V z : Fin m → ℝ)) x :=
      contMDiffAt_vectorSpace_iff_contDiffAt.mp hV
    have hw : ContDiffAt ℝ ∞ (fun z => (W z : Fin m → ℝ)) x :=
      contMDiffAt_vectorSpace_iff_contDiffAt.mp hW
    exact (((euclidForm m).B.contDiff.contDiffAt.comp x hv).clm_apply hw).contMDiffAt⟩
  symm _ := ⟨(euclidForm m).symm⟩
  nondegenerate _ := by
    constructor
    · exact (euclidForm m).nondeg
    · exact fun v h => (euclidForm m).nondeg v fun w => ((euclidForm m).symm v w).trans (h w)

lemma euclidMetric_apply {m : ℕ} (z v w : Fin m → ℝ) :
    euclidMetric m z v w = ∑ i : Fin m, v i * w i := rfl

private def euclidConstField {m : ℕ} (u : Fin m → ℝ) :
    ∀ z : Fin m → ℝ, TangentSpace 𝓘(ℝ, Fin m → ℝ) z := fun _ => u

private lemma euclidConstField_smooth {m : ℕ} (u : Fin m → ℝ) :
    ContMDiff 𝓘(ℝ, Fin m → ℝ) (𝓘(ℝ, Fin m → ℝ)).tangent ∞
      (fun z => TotalSpace.mk' (Fin m → ℝ) z (euclidConstField u z)) :=
  fun _ => contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const

private lemma euclidMetric_const_cov {m : ℕ} (v z : Fin m → ℝ) :
    (euclidMetric m).leviCivitaConnection (euclidConstField v) z = 0 := by
  apply ContinuousLinearMap.ext
  intro (u : Fin m → ℝ)
  apply (euclidForm m).nondeg
  intro w
  have hc := fun a : Fin m → ℝ => (euclidConstField_smooth a).mdifferentiable (by simp) z
  have h := (euclidMetric m).isLeviCivitaConnection_leviCivitaConnection.two_apply_eq_koszul
    (hc u) (hc v) (hc w)
  have h₀ (a c : Fin m → ℝ) :
      mvfderiv 𝓘(ℝ, Fin m → ℝ) (fun y => euclidMetric m y (euclidConstField a y) (euclidConstField c y)) z = 0 :=
    mvfderiv_const (I := 𝓘(ℝ, Fin m → ℝ)) (c := (euclidForm m).B a c)
  have hbr (a c : Fin m → ℝ) : mlieBracket 𝓘(ℝ, Fin m → ℝ) (euclidConstField a) (euclidConstField c) z = 0 :=
    mlieBracket_const_model_space a c z
  simp only [(euclidMetric m).koszul_apply, h₀, hbr] at h
  simp only [map_zero, FunLike.coe_zero, Pi.zero_apply, sub_zero, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

/-- Flatness of `euclidMetric m`: constant sectional curvature `c = 0`. -/
theorem euclidMetric_hasConstSectCurv (m : ℕ) : HasConstSectCurv (euclidMetric m) 0 := by
  intro z (u : Fin m → ℝ) (v : Fin m → ℝ) (w : Fin m → ℝ) (a : Fin m → ℝ)
  have := nondegLCContMDiff (euclidMetric m)
  rw [zero_mul]
  unfold nondegRm
  change euclidMetric m z ((euclidMetric m).leviCivitaConnection.curvatureTensor z
    (euclidConstField u z) (euclidConstField v z) (euclidConstField w z)) a = 0
  rw [(euclidMetric m).leviCivitaConnection.curvatureTensor_apply z
    (euclidConstField_smooth u) (euclidConstField_smooth v) (euclidConstField_smooth w),
    curvatureOperator_apply]
  have hz : (euclidMetric m).leviCivitaConnection (fun _ => 0) z = 0 := euclidMetric_const_cov 0 z
  simp only [euclidMetric_const_cov, hz, FunLike.coe_zero, Pi.zero_apply, sub_self, map_zero]
  rfl

private lemma euclidMetric_christoffel_zero {m : ℕ} (z : Fin m → ℝ) :
    christoffelMap (Module.finBasis ℝ (Fin m → ℝ))
      ((euclidMetric m).leviCivitaConnection.isCovariantDerivativeOn
        (s := (trivializationAt (Fin m → ℝ) (TangentSpace 𝓘(ℝ, Fin m → ℝ)) z).baseSet)) z = 0 := by
  ext v u
  rw [christoffelMap_model_space]
  change (euclidMetric m).leviCivitaConnection (euclidConstField v) z u _ = _
  rw [euclidMetric_const_cov v z]
  rfl

/-- In flat Euclidean space, covariant differentiation along a map equals ordinary `mfderiv`. -/
lemma euclidMetric_along {m : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {x : M → Fin m → ℝ} {S : ∀ q : M, TangentSpace 𝓘(ℝ, Fin m → ℝ) (x q)}
    {p : M} (h : MDifferentiableAt I (𝓘(ℝ, Fin m → ℝ)).tangent
      (fun q => TotalSpace.mk' (Fin m → ℝ) (x q) (S q)) p) (v : TangentSpace I p) :
    (euclidMetric m).leviCivitaConnection.alongMap I x S p v =
      mfderiv I 𝓘(ℝ, Fin m → ℝ) (fun q => (S q : Fin m → ℝ)) p v := by
  rw [alongMap_apply_of_mem_baseSet _ h (FiberBundle.mem_baseSet_trivializationAt' (x p))]
  simp only [euclidMetric_christoffel_zero, TangentBundle.symmL_model_space, sectionCoord_model_space]
  refine Eq.trans ?_ ((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply (I := I)
    (fun q => (S q : Fin m → ℝ)) p v).trans (NormedSpace.fromTangentSpace_apply _ _))
  erw [zero_apply, add_zero]
  exact one_apply_eq_self (F := (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) _

/-! ## 2. Helper: Curvature Value on Umbilic Matrices `h = λ • g` -/

private lemma bilinVal_umbilic_posOneHom {n : ℕ} (f : PosOneHomCurvatureFn n)
    {g : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) {κ : ℝ} (hκ : 0 < κ) :
    f.op.bilinVal g (κ • g) = κ * f.Φ (fun _ => 1) := by
  have hgs : gᵀ = g := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hg.isHermitian.eq
  have hgu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg.det_pos.ne'
  have hW : g⁻¹ * matSym (κ • g) = Matrix.diagonal (fun _ : Fin n => κ) := by
    have hsm : matSym (κ • g) = κ • g := matSym_eq_self (by rw [Matrix.transpose_smul, hgs])
    rw [hsm, Matrix.mul_smul, Matrix.nonsing_inv_mul g hgu]
    ext i j; simp [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]
  unfold OperatorCurvatureFn.bilinVal
  rw [hW, f.op.val_diagonal, f.op_eq (fun _ => hκ)]
  have h1 : (fun _ : Fin n => κ) = κ • (fun _ : Fin n => (1 : ℝ)) := by ext i; simp
  rw [h1]
  exact f.hom _ (fun _ => by norm_num) κ hκ

private lemma bilinVal_umbilic_powerOp {n : ℕ} (f : PosOneHomCurvatureFn n)
    {p : ℝ} (hp : 0 < p) {g : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) {κ : ℝ} (hκ : 0 < κ) :
    (powerOp f p).bilinVal g (κ • g) = (κ * f.Φ (fun _ => 1)) ^ p := by
  rw [powerOp_bilinVal, realSgn_pos_of_pos hp, one_mul, bilinVal_umbilic_posOneHom f hg hκ]

/-! ## 3. Witness 1: Self-Similar Shrinking Spheres in `ℝ^{n+1}` (`c = 0`) -/

section EuclidShrinkingSphere

/-- Existence of a concrete self-similar shrinking sphere `SpaceFormFlow` in `ℝ^{n+1}` (`c = 0`)
solving `∂_t x = -f(κ)^p ν` for ANY `n ≥ 1`, ANY `f : PosOneHomCurvatureFn n`, and ANY `p > 0`,
together with explicit application of BIS1 **Theorem 1** (and Theorems 15–16 when convex / `f = H`). -/
theorem exists_euclid_shrinking_sphere_flow {n : ℕ} (hn : 1 ≤ n)
    (f : PosOneHomCurvatureFn n) {p : ℝ} (hp : 0 < p) :
    ∃ (_ : ChartedSpace (Fin n → ℝ) (UnitSphere n))
      (_ : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ (UnitSphere n))
      (S : SpaceFormFlow 𝓘(ℝ, Fin n → ℝ) (UnitSphere n) (euclidMetric (n + 1)) 0 n),
      S.F = powerOp f p ∧
      (ConvexOn ℝ (posCone n) f.Φ → p ≤ 1 →
        ∀ y : UnitSphere n, ∀ t ∈ Set.Ioo 0 S.T, 0 < S.Q_harnack (p / (p + 1)) y t) ∧
      (f = meanCurvFn hn → (1 : ℝ) / 2 + 1 / (2 * (n : ℝ)) < p → p < 1 →
        ∀ y : UnitSphere n, ∀ t ∈ Set.Ioo 0 S.T,
          0 < S.dtF y t - S.thetaVal y t + (p / (p + 1)) * S.F_speed y t / t) ∧
      (f = meanCurvFn hn → ((0 < p ∧ p ≤ (1 : ℝ) / 2 + 1 / (2 * (n : ℝ))) ∨ p = 1) →
        ∀ y : UnitSphere n, ∀ t ∈ Set.Ioo 0 S.T,
          0 < S.dtF y t - S.thetaVal y t + (p / (p + 1)) * S.F_speed y t / t) := by
  obtain ⟨hCS, hMan, gM, ⟨QM⟩⟩ :=
    (euclidForm (n + 1)).exists_quadric (τ := 1) (by norm_num) (n := n) (by simp)
  let _ : ChartedSpace (Fin n → ℝ) (UnitSphere n) := hCS
  let _ : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ (UnitSphere n) := hMan
  set IM := 𝓘(ℝ, Fin n → ℝ)
  set IN := 𝓘(ℝ, Fin (n + 1) → ℝ)
  have h1_mem : (fun _ : Fin n => (1 : ℝ)) ∈ posCone n := fun _ => by norm_num
  set f1 : ℝ := f.Φ (fun _ => 1)
  have hf1_pos : 0 < f1 := f.pos _ h1_mem
  set α : ℝ := (p + 1) * f1 ^ p
  have hα_pos : 0 < α := by positivity
  set T0 : ℝ := α⁻¹
  have hT0_pos : 0 < T0 := inv_pos.mpr hα_pos
  set T : ℝ := T0 / 2
  have hT_pos : 0 < T := by positivity
  let U : Set ℝ := Set.Iio T0
  have hU_open : IsOpen U := isOpen_Iio
  have hIco : Set.Ico 0 T ⊆ U := fun t ht => by
    show t < T0; dsimp only [T] at ht; linarith [ht.2, hT0_pos]
  let R : ℝ → ℝ := fun t => (1 - α * t) ^ ((p + 1)⁻¹)
  have h1α_pos : ∀ t ∈ U, 0 < 1 - α * t := fun t (ht : t < α⁻¹) => by
    have hlt := mul_lt_mul_of_pos_left ht hα_pos
    rw [mul_inv_cancel₀ hα_pos.ne'] at hlt
    linarith
  have hR_pos : ∀ t ∈ U, 0 < R t := fun t ht => Real.rpow_pos_of_pos (h1α_pos t ht) _
  have hR_sm : ∀ t ∈ U, ContDiffAt ℝ ∞ R t := fun t ht =>
    (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).rpow_const_of_ne (h1α_pos t ht).ne'
  have hR_deriv : ∀ t ∈ U, HasDerivAt R (-f1 ^ p * (R t) ^ (-p)) t := fun t ht => by
    have hlin : HasDerivAt (fun s => 1 - α * s) (-α) t := by
      convert (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul α) using 1
      ring
    have hr := (Real.hasDerivAt_rpow_const (p := (p + 1)⁻¹) (Or.inl (h1α_pos t ht).ne')).comp t hlin
    have hval : (p + 1)⁻¹ * (1 - α * t) ^ ((p + 1)⁻¹ - 1) * (-α) = -f1 ^ p * (R t) ^ (-p) := by
      have hp1 : p + 1 ≠ 0 := by linarith
      have hexp : (R t) ^ (-p) = (1 - α * t) ^ ((p + 1)⁻¹ - 1) := by
        dsimp only [R]
        rw [← Real.rpow_mul (h1α_pos t ht).le]
        congr 1; field_simp [hp1]; ring
      rw [hexp]; dsimp only [α]; field_simp [hp1]
    rwa [hval] at hr
  let x : UnitSphere n × ℝ → Fin (n + 1) → ℝ := fun q => R q.2 • QM.ι q.1
  let ν : ∀ q : UnitSphere n × ℝ, TangentSpace IN (x q) := fun q => QM.ι q.1
  have hx_sm : ∀ q ∈ (Set.univ : Set (UnitSphere n)) ×ˢ U,
      ContMDiffAt (IM.prod 𝓘(ℝ, ℝ)) IN ∞ x q := fun q hq =>
    ((hR_sm q.2 hq.2).contMDiffAt.comp q contMDiffAt_snd).smul
      ((quadric_smooth QM q.1).comp q contMDiffAt_fst)
  have hν_sm : ∀ q ∈ (Set.univ : Set (UnitSphere n)) ×ˢ U,
      ContMDiffAt (IM.prod 𝓘(ℝ, ℝ)) IN.tangent ∞ (fun r => TotalSpace.mk' (Fin (n + 1) → ℝ) (x r) (ν r)) q := by
    intro q hq
    rw [contMDiffAt_totalSpace_iff]
    refine ⟨hx_sm q hq, ?_⟩
    have h1 : ContMDiffAt (IM.prod 𝓘(ℝ, ℝ)) IN ∞ (fun r : UnitSphere n × ℝ => QM.ι r.1) q :=
      (quadric_smooth QM q.1).comp q contMDiffAt_fst
    simpa [trivializationAt_model_space_apply, ν] using h1
  have hdx_spatial : ∀ y : UnitSphere n, ∀ t ∈ U, ∀ v : TangentSpace IM y,
      mfderiv (IM.prod 𝓘(ℝ, ℝ)) IN x (y, t) (v, (0 : ℝ)) = R t • mvfderiv IM QM.ι y v := fun y t ht v => by
    have hR_md : MDifferentiableAt (IM.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : UnitSphere n × ℝ => R q.2) (y, t) :=
      ((hR_sm t ht).contMDiffAt.comp (y, t) contMDiffAt_snd).mdifferentiableAt (by simp)
    have hι_md : MDifferentiableAt (IM.prod 𝓘(ℝ, ℝ)) IN (fun q : UnitSphere n × ℝ => QM.ι q.1) (y, t) :=
      ((quadric_smooth QM y).comp (y, t) contMDiffAt_fst).mdifferentiableAt (by simp)
    let w : TangentSpace (IM.prod 𝓘(ℝ, ℝ)) (y, t) := (v, (0 : ℝ))
    have h1 := congrArg (fun L => L w) (mvfderiv_smul_algebra hR_md hι_md)
    have hdt0 : mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun q : UnitSphere n × ℝ => R q.2) (y, t) w = 0 := by
      rw [mvfderiv_comp_snd_apply ((hR_sm t ht).contMDiffAt.mdifferentiableAt (by simp)) w]
      exact map_zero _
    have hds : mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun q : UnitSphere n × ℝ => QM.ι q.1) (y, t) w =
        mvfderiv IM QM.ι y v :=
      mvfderiv_comp_fst_apply ((quadric_smooth QM y).mdifferentiableAt (by simp)) w
    change mvfderiv (IM.prod 𝓘(ℝ, ℝ)) x (y, t) w = _
    rw [show mvfderiv (IM.prod 𝓘(ℝ, ℝ)) x (y, t) w =
      R t • mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun q : UnitSphere n × ℝ => QM.ι q.1) (y, t) w +
      mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun q : UnitSphere n × ℝ => R q.2) (y, t) w • QM.ι y from h1,
      hdt0, zero_smul, add_zero, hds]
  have hdx_time : ∀ y : UnitSphere n, ∀ t ∈ U,
      mfderiv (IM.prod 𝓘(ℝ, ℝ)) IN x (y, t) ((0 : TangentSpace IM y), (1 : ℝ)) =
        (-f1 ^ p * (R t) ^ (-p)) • QM.ι y := fun y t ht => by
    have hR_md : MDifferentiableAt (IM.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : UnitSphere n × ℝ => R q.2) (y, t) :=
      ((hR_sm t ht).contMDiffAt.comp (y, t) contMDiffAt_snd).mdifferentiableAt (by simp)
    have hι_md : MDifferentiableAt (IM.prod 𝓘(ℝ, ℝ)) IN (fun q : UnitSphere n × ℝ => QM.ι q.1) (y, t) :=
      ((quadric_smooth QM y).comp (y, t) contMDiffAt_fst).mdifferentiableAt (by simp)
    let w : TangentSpace (IM.prod 𝓘(ℝ, ℝ)) (y, t) := ((0 : TangentSpace IM y), (1 : ℝ))
    have h1 := congrArg (fun L => L w) (mvfderiv_smul_algebra hR_md hι_md)
    have hdtR : mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun q : UnitSphere n × ℝ => R q.2) (y, t) w =
        -f1 ^ p * (R t) ^ (-p) := mvfderiv_comp_snd_one (hR_deriv t ht)
    have hds0 : mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun q : UnitSphere n × ℝ => QM.ι q.1) (y, t) w = 0 := by
      rw [mvfderiv_comp_fst_apply ((quadric_smooth QM y).mdifferentiableAt (by simp)) w]
      exact map_zero _
    change mvfderiv (IM.prod 𝓘(ℝ, ℝ)) x (y, t) w = _
    rw [show mvfderiv (IM.prod 𝓘(ℝ, ℝ)) x (y, t) w =
      R t • mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun q : UnitSphere n × ℝ => QM.ι q.1) (y, t) w +
      mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun q : UnitSphere n × ℝ => R q.2) (y, t) w • QM.ι y from h1,
      hdtR, hds0, smul_zero, zero_add]
  have hDν_spatial : ∀ y : UnitSphere n, ∀ t ∈ U, ∀ v : TangentSpace IM y,
      (euclidMetric (n + 1)).leviCivitaConnection.alongMap (IM.prod 𝓘(ℝ, ℝ)) x ν (y, t) (v, (0 : ℝ)) =
        mvfderiv IM QM.ι y v := fun y t ht v => by
    let w : TangentSpace (IM.prod 𝓘(ℝ, ℝ)) (y, t) := (v, (0 : ℝ))
    rw [euclidMetric_along ((hν_sm (y, t) ⟨trivial, ht⟩).mdifferentiableAt (by simp)) w]
    exact mvfderiv_comp_fst_apply ((quadric_smooth QM y).mdifferentiableAt (by simp)) w
  have hgM_pos : ∀ y : UnitSphere n, ∀ v : TangentSpace IM y, v ≠ 0 → 0 < gM y v v := fun y v hv => by
    rw [← QM.isometry]
    have hne : mvfderiv IM QM.ι y v ≠ 0 := fun h0 => hv (quadric_injective QM y (h0.trans (map_zero _).symm))
    rw [euclidForm_apply]
    have hex : ∃ i : Fin (n + 1), mvfderiv IM QM.ι y v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  let S : SpaceFormFlow IM (UnitSphere n) (euclidMetric (n + 1)) 0 n :=
    { dimM := Module.finrank_fin_fun ℝ
      dimN := Module.finrank_fin_fun ℝ
      hcurv := euclidMetric_hasConstSectCurv (n + 1)
      T := T
      hT := hT_pos
      U := U
      hU_open := hU_open
      hIco := hIco
      x := x
      hx_sm := hx_sm
      ν := ν
      hν_sm := hν_sm
      hν_unit := fun y _ _ => QM.unit y
      hν_orth := fun y t ht v => by
        rw [hdx_spatial y t ht v]
        change (euclidForm (n + 1)).B (QM.ι y) (R t • mvfderiv IM QM.ι y v) = 0
        rw [euclidForm_smul_right, (euclidForm (n + 1)).symm, quadric_orthogonal QM, mul_zero]
      hg_pos := fun y t ht v hv => by
        rw [hdx_spatial y t ht v]
        change (euclidForm (n + 1)).B (R t • mvfderiv IM QM.ι y v) (R t • mvfderiv IM QM.ι y v) > 0
        rw [euclidForm_smul_left, euclidForm_smul_right, QM.isometry]
        exact mul_pos (hR_pos t ht) (mul_pos (hR_pos t ht) (hgM_pos y v hv))
      hh_pos := fun y t ht v hv => by
        rw [hdx_spatial y t ht v, hDν_spatial y t ht v]
        change (euclidForm (n + 1)).B (mvfderiv IM QM.ι y v) (R t • mvfderiv IM QM.ι y v) > 0
        rw [euclidForm_smul_right, QM.isometry]
        exact mul_pos (hR_pos t ht) (hgM_pos y v hv)
      F := powerOp f p
      hflow := fun y t ht => by
        rw [hdx_time y t ht]
        set e := Module.finBasisOfFinrankEq ℝ (Fin n → ℝ) (Module.finrank_fin_fun ℝ)
        let ei : Fin n → TangentSpace IM y := fun i => e i
        set gMat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
          euclidMetric (n + 1) (x (y, t))
            (mfderiv (IM.prod 𝓘(ℝ, ℝ)) IN x (y, t) (ei i, (0 : ℝ)))
            (mfderiv (IM.prod 𝓘(ℝ, ℝ)) IN x (y, t) (ei j, (0 : ℝ)))
        set hMat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
          euclidMetric (n + 1) (x (y, t))
            ((euclidMetric (n + 1)).leviCivitaConnection.alongMap (IM.prod 𝓘(ℝ, ℝ)) x ν (y, t) (ei i, (0 : ℝ)))
            (mfderiv (IM.prod 𝓘(ℝ, ℝ)) IN x (y, t) (ei j, (0 : ℝ)))
        have hg_sym : gMatᵀ = gMat := by
          ext i j; simp only [Matrix.transpose_apply, gMat, Matrix.of_apply]
          exact nondeg_symm (euclidMetric (n + 1)) (x (y, t)) _ _
        have hg_pd : gMat.PosDef := by
          refine posDef_of_symm_quad_pos hg_sym fun v hv => ?_
          let w : TangentSpace IM y := ∑ i : Fin n, v i • ei i
          have hw : w ≠ 0 := basis_linComb_ne_zero (e := e) hv
          have h_eq : dotProduct v (gMat.mulVec v) = R t ^ 2 * gM y w w := by
            have hL : mvfderiv IM QM.ι y w = ∑ i, v i • mvfderiv IM QM.ι y (ei i) :=
              (map_sum (mvfderiv IM QM.ι y) _ _).trans
                (Finset.sum_congr rfl fun i _ => map_smul _ (v i) _)
            rw [← QM.isometry, hL, euclidForm_sum_smul]
            simp only [dotProduct, Matrix.mulVec, gMat, Matrix.of_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hdx_spatial y t ht (ei i), hdx_spatial y t ht (ei j)]
            change v i * ((euclidForm (n + 1)).B (R t • mvfderiv IM QM.ι y (ei i))
              (R t • mvfderiv IM QM.ι y (ei j)) * v j) = _
            rw [euclidForm_smul_left, euclidForm_smul_right]; ring
          rw [h_eq]; exact mul_pos (sq_pos_of_pos (hR_pos t ht)) (hgM_pos y w hw)
        have hh_eq : hMat = (R t)⁻¹ • gMat := by
          ext i j
          simp only [hMat, gMat, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
          rw [hdx_spatial y t ht (ei i), hdx_spatial y t ht (ei j), hDν_spatial y t ht (ei i)]
          change (euclidForm (n + 1)).B (mvfderiv IM QM.ι y (ei i)) (R t • mvfderiv IM QM.ι y (ei j)) =
            (R t)⁻¹ * (euclidForm (n + 1)).B (R t • mvfderiv IM QM.ι y (ei i)) (R t • mvfderiv IM QM.ι y (ei j))
          rw [euclidForm_smul_left, euclidForm_smul_right]
          field_simp [(hR_pos t ht).ne']
        have hspeed : (powerOp f p).bilinVal gMat hMat = f1 ^ p * (R t) ^ (-p) := by
          rw [hh_eq, bilinVal_umbilic_powerOp f hp hg_pd (inv_pos.mpr (hR_pos t ht))]
          rw [Real.mul_rpow (inv_pos.mpr (hR_pos t ht)).le hf1_pos.le,
            Real.inv_rpow (hR_pos t ht).le, ← Real.rpow_neg (hR_pos t ht).le]
          ring
        rw [hspeed]; congr 1; ring }
  refine ⟨hCS, hMan, S, rfl, ?_, ?_, ?_⟩
  · intro hconv hp1
    exact theorem_15 hn le_rfl S f hconv hp hp1 rfl
  · intro hf hplo hphi
    have h1 := (theorem_1 hn le_rfl S f (by rw [hf]; exact meanCurvFn_convex hn) hp hphi.le rfl).2.1 hf hplo hphi
    intro y t ht; simpa using h1 y t ht
  · intro hf hpc
    have hp1 : p ≤ 1 := by
      rcases hpc with ⟨_, hle⟩ | rfl
      · have : (1 : ℝ) / (2 * (n : ℝ)) ≤ 1 / 2 := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      · exact le_rfl
    have h1 := (theorem_1 hn le_rfl S f (by rw [hf]; exact meanCurvFn_convex hn) hp hp1 rfl).2.2 hf hpc
    intro y t ht; simpa using h1 y t ht

end EuclidShrinkingSphere

/-! ## 4. Witness 2 & 3: Shrinking MCF & Dual Expanding Geodesic Spheres in `S^{n+1}` (`c = 1`) -/

section SphereMCFShrinkingAndDual

/-- Smoothness of a tangent section lifted to a `Quadric` via a local smooth retraction. -/
private lemma quadric_lift_smooth
    {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
    {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {b : FlatForm A} {τ : ℝ} {g : ContMDiffNondegenerateMetric (I := IN) (M := N)}
    (Q : Quadric b τ g)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {z : M → N} {p : M} (hz : ContMDiffAt I IN ∞ z p)
    {Y : ∀ q : M, TangentSpace IN (z q)}
    (hY : ContMDiffAt I 𝓘(ℝ, A) ∞ (fun q => mvfderiv IN Q.ι (z q) (Y q)) p) :
    ContMDiffAt I IN.tangent ∞ (fun q => TotalSpace.mk' EN (z q) (Y q)) p := by
  obtain ⟨V, hV, hp, r, hr, hri⟩ :=
    (Q.embedding.isImmersion.isImmersionAt (z p)).exists_contMDiffOn_retraction
      Q.embedding.isEmbedding
  let W := Q.ι ⁻¹' V
  have hw : IsOpen W := hV.preimage (quadric_smooth Q).continuous
  have hi : EqOn (r ∘ Q.ι) id W := fun x hx => hri x hx
  let L : M → TangentBundle IN N := fun q => TotalSpace.mk' EN (z q) (Y q)
  let F := tangentMap IN 𝓘(ℝ, A) Q.ι ∘ L
  have hf : ContMDiffAt I 𝓘(ℝ, A).tangent ∞ F p :=
    ((contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, A)) (n := ∞)) _).comp p
      (((quadric_smooth Q (z p)).comp p hz).prodMk_space hY)
  have ht := ((hr.contMDiffAt (hV.mem_nhds hp)).contMDiffAt_tangentMap (X := F p)
    (m := ∞) (by simp)).comp p hf
  refine ht.congr_of_eventuallyEq ?_
  filter_upwards [hz.continuousAt.preimage_mem_nhds (hw.mem_nhds hp)] with q hq
  have hqr := (hr.contMDiffAt (hV.mem_nhds hq)).mdifferentiableAt (by simp)
  change L q = tangentMap 𝓘(ℝ, A) IN r (tangentMap IN 𝓘(ℝ, A) Q.ι (L q))
  rw [← tangentMap_comp_at _ hqr ((quadric_smooth Q).mdifferentiable (by simp) _)]
  have he := tangentMapWithin_congr (I := IN) (I' := IN) (s := W)
    (f := r ∘ Q.ι) (f₁ := id) (fun x hx => hi hx) (L q) hq
  have hm : W ∈ 𝓝 (L q).proj := hw.mem_nhds hq
  simp only [tangentMapWithin, mfderivWithin_of_mem_nhds hm, mfderiv_id,
    ContinuousLinearMap.id_apply, id_eq] at he
  exact he.symm

/-- Inclusion `v ↦ Fin.snoc v 0` as a continuous linear map `(Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)`. -/
private def inlCLM (n : ℕ) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => Fin.snoc (α := fun _ => ℝ) v 0
      map_add' := fun u v => by ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun r v => by ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }

private lemma inlCLM_apply {n : ℕ} (v : Fin (n + 1) → ℝ) :
    inlCLM n v = Fin.snoc (α := fun _ => ℝ) v 0 := rfl

private lemma fin_snoc_eq_inl_add {n : ℕ} (v : Fin (n + 1) → ℝ) (a : ℝ) :
    Fin.snoc (α := fun _ => ℝ) v a = inlCLM n v + a • Pi.single (Fin.last (n + 1)) (1 : ℝ) := by
  ext i; refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [inlCLM_apply]
  · simp [inlCLM_apply, (Fin.castSucc_lt_last j).ne]

private lemma euclidForm_snoc {n : ℕ} (u v : Fin (n + 1) → ℝ) (a b : ℝ) :
    (euclidForm (n + 2)).B (Fin.snoc (α := fun _ => ℝ) u a) (Fin.snoc (α := fun _ => ℝ) v b) =
      (euclidForm (n + 1)).B u v + a * b := by
  simp only [euclidForm_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private lemma euclidForm_snoc_zero {n : ℕ} (u v : Fin (n + 1) → ℝ) :
    (euclidForm (n + 2)).B (Fin.snoc (α := fun _ => ℝ) u 0) (Fin.snoc (α := fun _ => ℝ) v 0) =
      (euclidForm (n + 1)).B u v := by
  rw [euclidForm_snoc]; ring

private lemma snoc_flow_sm {n : ℕ}
    [ChartedSpace (Fin n → ℝ) (UnitSphere n)]
    [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ (UnitSphere n)]
    {gM : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin n → ℝ)) (M := UnitSphere n)}
    (QM : Quadric (euclidForm (n + 1)) 1 gM)
    {c d : ℝ → ℝ} {q : UnitSphere n × ℝ}
    (hc : ContDiffAt ℝ ∞ c q.2) (hd : ContDiffAt ℝ ∞ d q.2) :
    ContMDiffAt (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin (n + 2) → ℝ) ∞
      (fun r : UnitSphere n × ℝ => Fin.snoc (α := fun _ => ℝ) (c r.2 • QM.ι r.1) (d r.2)) q := by
  have heq : (fun r : UnitSphere n × ℝ => Fin.snoc (α := fun _ => ℝ) (c r.2 • QM.ι r.1) (d r.2)) =
      fun r => inlCLM n (c r.2 • QM.ι r.1) + d r.2 • Pi.single (Fin.last (n + 1)) (1 : ℝ) := by
    funext r; exact fin_snoc_eq_inl_add _ _
  rw [heq]
  have h1 : ContMDiffAt (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin (n + 2) → ℝ) ∞
      (fun r : UnitSphere n × ℝ => inlCLM n (c r.2 • QM.ι r.1)) q :=
    ((inlCLM n).contDiff.contMDiff.contMDiffAt).comp q
      ((hc.contMDiffAt.comp q contMDiffAt_snd).smul ((quadric_smooth QM q.1).comp q contMDiffAt_fst))
  have h2 : ContMDiffAt (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin (n + 2) → ℝ) ∞
      (fun r : UnitSphere n × ℝ => d r.2 • Pi.single (Fin.last (n + 1)) (1 : ℝ)) q :=
    (hd.contMDiffAt.comp q contMDiffAt_snd).smul contMDiffAt_const
  exact h1.add h2

private lemma snoc_flow_spatial {n : ℕ}
    [ChartedSpace (Fin n → ℝ) (UnitSphere n)]
    [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ (UnitSphere n)]
    {gM : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin n → ℝ)) (M := UnitSphere n)}
    (QM : Quadric (euclidForm (n + 1)) 1 gM)
    {c d : ℝ → ℝ} {y : UnitSphere n} {t : ℝ}
    (hc : ContDiffAt ℝ ∞ c t) (hd : ContDiffAt ℝ ∞ d t) (v : TangentSpace 𝓘(ℝ, Fin n → ℝ) y) :
    mvfderiv (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, ℝ))
      (fun r : UnitSphere n × ℝ => Fin.snoc (α := fun _ => ℝ) (c r.2 • QM.ι r.1) (d r.2))
      (y, t) (v, (0 : ℝ)) = Fin.snoc (α := fun _ => ℝ) (c t • mvfderiv 𝓘(ℝ, Fin n → ℝ) QM.ι y v) 0 := by
  let IM := 𝓘(ℝ, Fin n → ℝ)
  let eLast : Fin (n + 2) → ℝ := Pi.single (Fin.last (n + 1)) (1 : ℝ)
  let w : TangentSpace (IM.prod 𝓘(ℝ, ℝ)) (y, t) := (v, (0 : ℝ))
  have heq : (fun r : UnitSphere n × ℝ => Fin.snoc (α := fun _ => ℝ) (c r.2 • QM.ι r.1) (d r.2)) =
      fun r => inlCLM n (c r.2 • QM.ι r.1) + d r.2 • eLast := by
    funext r; exact fin_snoc_eq_inl_add _ _
  rw [heq]
  have hc_md : MDifferentiableAt (IM.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun r : UnitSphere n × ℝ => c r.2) (y, t) :=
    (hc.contMDiffAt.comp (y, t) contMDiffAt_snd).mdifferentiableAt (by simp)
  have hd_md : MDifferentiableAt (IM.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun r : UnitSphere n × ℝ => d r.2) (y, t) :=
    (hd.contMDiffAt.comp (y, t) contMDiffAt_snd).mdifferentiableAt (by simp)
  have hι_md : MDifferentiableAt (IM.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin (n + 1) → ℝ)
      (fun r : UnitSphere n × ℝ => QM.ι r.1) (y, t) :=
    ((quadric_smooth QM y).comp (y, t) contMDiffAt_fst).mdifferentiableAt (by simp)
  have hprod_md : MDifferentiableAt (IM.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin (n + 1) → ℝ)
      (fun r : UnitSphere n × ℝ => c r.2 • QM.ι r.1) (y, t) :=
    ((hc.contMDiffAt.comp (y, t) contMDiffAt_snd).smul
      ((quadric_smooth QM y).comp (y, t) contMDiffAt_fst)).mdifferentiableAt (by simp)
  have h1_md : MDifferentiableAt (IM.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin (n + 2) → ℝ)
      (fun r : UnitSphere n × ℝ => inlCLM n (c r.2 • QM.ι r.1)) (y, t) :=
    ((inlCLM n).mdifferentiableAt).comp (y, t) hprod_md
  have h2_md : MDifferentiableAt (IM.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin (n + 2) → ℝ)
      (fun r : UnitSphere n × ℝ => d r.2 • eLast) (y, t) :=
    ((hd.contMDiffAt.comp (y, t) contMDiffAt_snd).smul contMDiffAt_const).mdifferentiableAt (by simp)
  have hadd := congrArg (fun L => L w) (mvfderiv_fun_add h1_md h2_md)
  have hinl : mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r : UnitSphere n × ℝ => inlCLM n (c r.2 • QM.ι r.1)) (y, t) w =
      inlCLM n (mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r : UnitSphere n × ℝ => c r.2 • QM.ι r.1) (y, t) w) :=
    (inlCLM n).mvfderiv_comp_apply hprod_md w
  have hc0 : mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r : UnitSphere n × ℝ => c r.2) (y, t) w = 0 := by
    rw [mvfderiv_comp_snd_apply (hc.contMDiffAt.mdifferentiableAt (by simp)) w]; exact map_zero _
  have hd0 : mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r : UnitSphere n × ℝ => d r.2) (y, t) w = 0 := by
    rw [mvfderiv_comp_snd_apply (hd.contMDiffAt.mdifferentiableAt (by simp)) w]; exact map_zero _
  have hιv : mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r : UnitSphere n × ℝ => QM.ι r.1) (y, t) w =
      mvfderiv IM QM.ι y v :=
    mvfderiv_comp_fst_apply ((quadric_smooth QM y).mdifferentiableAt (by simp)) w
  have hsm1 : mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r : UnitSphere n × ℝ => c r.2 • QM.ι r.1) (y, t) w =
      c t • mvfderiv IM QM.ι y v := by
    have hsm := congrArg (fun L => L w) (mvfderiv_smul_algebra hc_md hι_md)
    change mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r : UnitSphere n × ℝ => c r.2 • QM.ι r.1) (y, t) w = _
    rw [show mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r : UnitSphere n × ℝ => c r.2 • QM.ι r.1) (y, t) w =
      c t • mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r : UnitSphere n × ℝ => QM.ι r.1) (y, t) w +
      mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r : UnitSphere n × ℝ => c r.2) (y, t) w • QM.ι y from hsm,
      hc0, zero_smul, add_zero, hιv]
  have hsm2 : mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r : UnitSphere n × ℝ => d r.2 • eLast) (y, t) w = 0 := by
    have hsm := congrArg (fun L => L w)
      (mvfderiv_smul_algebra hd_md (mdifferentiableAt_const (I := IM.prod 𝓘(ℝ, ℝ)) (c := eLast)))
    change mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r : UnitSphere n × ℝ => d r.2 • eLast) (y, t) w = 0
    rw [show mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r : UnitSphere n × ℝ => d r.2 • eLast) (y, t) w =
      d t • mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun _ : UnitSphere n × ℝ => eLast) (y, t) w +
      mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r : UnitSphere n × ℝ => d r.2) (y, t) w • eLast from hsm,
      mvfderiv_const, FunLike.coe_zero, Pi.zero_apply, smul_zero, zero_add, hd0, zero_smul]
  change mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r => inlCLM n (c r.2 • QM.ι r.1) + d r.2 • eLast) (y, t) w = _
  rw [hadd, FunLike.coe_add, Pi.add_apply, hinl, hsm1, hsm2, add_zero, inlCLM_apply]

private lemma snoc_flow_time {n : ℕ}
    [ChartedSpace (Fin n → ℝ) (UnitSphere n)]
    [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ (UnitSphere n)]
    {gM : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin n → ℝ)) (M := UnitSphere n)}
    (QM : Quadric (euclidForm (n + 1)) 1 gM)
    {c d : ℝ → ℝ} {c' d' : ℝ} {y : UnitSphere n} {t : ℝ}
    (hc : ContDiffAt ℝ ∞ c t) (hd : ContDiffAt ℝ ∞ d t)
    (hc' : HasDerivAt c c' t) (hd' : HasDerivAt d d' t) :
    mvfderiv (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, ℝ))
      (fun r : UnitSphere n × ℝ => Fin.snoc (α := fun _ => ℝ) (c r.2 • QM.ι r.1) (d r.2))
      (y, t) ((0 : TangentSpace 𝓘(ℝ, Fin n → ℝ) y), (1 : ℝ)) =
      Fin.snoc (α := fun _ => ℝ) (c' • QM.ι y) d' := by
  let IM := 𝓘(ℝ, Fin n → ℝ)
  let eLast : Fin (n + 2) → ℝ := Pi.single (Fin.last (n + 1)) (1 : ℝ)
  let w : TangentSpace (IM.prod 𝓘(ℝ, ℝ)) (y, t) := ((0 : TangentSpace IM y), (1 : ℝ))
  have heq : (fun r : UnitSphere n × ℝ => Fin.snoc (α := fun _ => ℝ) (c r.2 • QM.ι r.1) (d r.2)) =
      fun r => inlCLM n (c r.2 • QM.ι r.1) + d r.2 • eLast := by
    funext r; exact fin_snoc_eq_inl_add _ _
  rw [heq]
  have hc_md : MDifferentiableAt (IM.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun r : UnitSphere n × ℝ => c r.2) (y, t) :=
    (hc.contMDiffAt.comp (y, t) contMDiffAt_snd).mdifferentiableAt (by simp)
  have hd_md : MDifferentiableAt (IM.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun r : UnitSphere n × ℝ => d r.2) (y, t) :=
    (hd.contMDiffAt.comp (y, t) contMDiffAt_snd).mdifferentiableAt (by simp)
  have hι_md : MDifferentiableAt (IM.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin (n + 1) → ℝ)
      (fun r : UnitSphere n × ℝ => QM.ι r.1) (y, t) :=
    ((quadric_smooth QM y).comp (y, t) contMDiffAt_fst).mdifferentiableAt (by simp)
  have hprod_md : MDifferentiableAt (IM.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin (n + 1) → ℝ)
      (fun r : UnitSphere n × ℝ => c r.2 • QM.ι r.1) (y, t) :=
    ((hc.contMDiffAt.comp (y, t) contMDiffAt_snd).smul
      ((quadric_smooth QM y).comp (y, t) contMDiffAt_fst)).mdifferentiableAt (by simp)
  have h1_md : MDifferentiableAt (IM.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin (n + 2) → ℝ)
      (fun r : UnitSphere n × ℝ => inlCLM n (c r.2 • QM.ι r.1)) (y, t) :=
    ((inlCLM n).mdifferentiableAt).comp (y, t) hprod_md
  have h2_md : MDifferentiableAt (IM.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin (n + 2) → ℝ)
      (fun r : UnitSphere n × ℝ => d r.2 • eLast) (y, t) :=
    ((hd.contMDiffAt.comp (y, t) contMDiffAt_snd).smul contMDiffAt_const).mdifferentiableAt (by simp)
  have hadd := congrArg (fun L => L w) (mvfderiv_fun_add h1_md h2_md)
  have hinl : mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r : UnitSphere n × ℝ => inlCLM n (c r.2 • QM.ι r.1)) (y, t) w =
      inlCLM n (mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r : UnitSphere n × ℝ => c r.2 • QM.ι r.1) (y, t) w) :=
    (inlCLM n).mvfderiv_comp_apply hprod_md w
  have hc1 : mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r : UnitSphere n × ℝ => c r.2) (y, t) w = c' :=
    mvfderiv_comp_snd_one hc'
  have hd1 : mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r : UnitSphere n × ℝ => d r.2) (y, t) w = d' :=
    mvfderiv_comp_snd_one hd'
  have hι0 : mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r : UnitSphere n × ℝ => QM.ι r.1) (y, t) w = 0 := by
    rw [mvfderiv_comp_fst_apply ((quadric_smooth QM y).mdifferentiableAt (by simp)) w]
    exact map_zero _
  have hsm1 : mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r : UnitSphere n × ℝ => c r.2 • QM.ι r.1) (y, t) w =
      c' • QM.ι y := by
    have hsm := congrArg (fun L => L w) (mvfderiv_smul_algebra hc_md hι_md)
    change mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r : UnitSphere n × ℝ => c r.2 • QM.ι r.1) (y, t) w = _
    rw [show mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r : UnitSphere n × ℝ => c r.2 • QM.ι r.1) (y, t) w =
      c t • mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r : UnitSphere n × ℝ => QM.ι r.1) (y, t) w +
      mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r : UnitSphere n × ℝ => c r.2) (y, t) w • QM.ι y from hsm,
      hι0, smul_zero, zero_add, hc1]
  have hsm2 : mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r : UnitSphere n × ℝ => d r.2 • eLast) (y, t) w =
      d' • eLast := by
    have hsm := congrArg (fun L => L w)
      (mvfderiv_smul_algebra hd_md (mdifferentiableAt_const (I := IM.prod 𝓘(ℝ, ℝ)) (c := eLast)))
    change mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r : UnitSphere n × ℝ => d r.2 • eLast) (y, t) w = _
    rw [show mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r : UnitSphere n × ℝ => d r.2 • eLast) (y, t) w =
      d t • mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun _ : UnitSphere n × ℝ => eLast) (y, t) w +
      mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r : UnitSphere n × ℝ => d r.2) (y, t) w • eLast from hsm,
      mvfderiv_const, FunLike.coe_zero, Pi.zero_apply, smul_zero, zero_add, hd1]
  change mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r => inlCLM n (c r.2 • QM.ι r.1) + d r.2 • eLast) (y, t) w = _
  rw [hadd, FunLike.coe_add, Pi.add_apply, hinl, hsm1, hsm2, fin_snoc_eq_inl_add]

/-- **Concrete spherical MCF & polar-dual witnesses in `S^{n+1}` (`c = 1`)**:
For every `n ≥ 1` and initial parameter `a₀ ∈ (0, 1)` (geodesic radius `r₀ = arccos a₀ ∈ (0, π/2)`),
the explicit geodesic spheres `X(y, t) = (√(1 - a(t)²) ι_M(y), a(t))` with `a(t) = a₀ e^{nt}`
yield:
1. A concrete `SmoothSphereFlow` (`f = H`, `p = 1`) witnessing **Proposition 17** (`proposition_17`);
2. A concrete `SpaceFormFlow` (`c = 1`, `f = H`, `p = 1`) witnessing **Theorem 1** (`theorem_1`),
   **Theorem 15** (`theorem_15`), **Theorem 16** (`theorem_16_small_p`), and **Polar Duality**
   (`polar_duality_sphere`);
3. Its explicit polar dual expanding flow `X̃(y, t) = (a(t) ι_M(y), -√(1 - a(t)²))` solving Eq. (6.1)
   with `F̃ = dualPowerOp (meanCurvFn hn) 1`, witnessing **Makowski–Scheuer [22, Lemma 4.7]**
   (`makowski_scheuer_lemma_4_7`). -/
theorem exists_sphere_mcf_and_dual_witness {n : ℕ} (hn : 1 ≤ n)
    {a₀ : ℝ} (ha₀_pos : 0 < a₀) (ha₀_lt : a₀ < 1) :
    ∃ (_ : ChartedSpace (Fin n → ℝ) (UnitSphere n))
      (_ : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ (UnitSphere n))
      (_ : ChartedSpace (Fin (n + 1) → ℝ) (UnitSphere (n + 1)))
      (_ : IsManifold 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ (UnitSphere (n + 1)))
      (gS : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin (n + 1) → ℝ)) (M := UnitSphere (n + 1)))
      (QS : Quadric (euclidForm (n + 2)) 1 gS)
      (F : SmoothSphereFlow 𝓘(ℝ, Fin n → ℝ) (UnitSphere n) gS n (meanCurvFn hn) 1)
      (S : SpaceFormFlow 𝓘(ℝ, Fin n → ℝ) (UnitSphere n) gS 1 n)
      (S_dual : SpaceFormFlow 𝓘(ℝ, Fin n → ℝ) (UnitSphere n) gS 1 n),
      S.F = powerOp (meanCurvFn hn) 1 ∧
      S_dual.F = dualPowerOp (meanCurvFn hn) 1 ∧
      ((∀ t ∈ Set.Ico 0 F.T, ∀ y : UnitSphere n, ∀ v : TangentSpace 𝓘(ℝ, Fin n → ℝ) y,
          v ≠ 0 → 0 < F.hQuad y t v) ∧
        ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ t ∈ Set.Ico 0 F.T, ∀ y : UnitSphere n, ∀ v : TangentSpace 𝓘(ℝ, Fin n → ℝ) y,
          κ₀ * F.gQuad y t v ≤ F.hQuad y t v) ∧
      (∀ y : UnitSphere n, ∀ t ∈ Set.Ioo 0 S.T,
        0 < S.Q_harnack (1 / 2) y t ∧
        0 < S.dtF y t - S.thetaVal y t - (n : ℝ) * S.H_mean y t + (1 / 2) * S.F_speed y t / t) ∧
      (∃ M₀ : ℝ, 0 < M₀ ∧ ∀ y : UnitSphere n, ∀ t ∈ Set.Ico 0 S_dual.T, S_dual.maxCurv y t ≤ M₀) ∧
      (∀ y : UnitSphere n, ∀ t ∈ S.U,
        (dualPowerOp (meanCurvFn hn) 1).bilinVal
          (Matrix.of fun i j => gS (S.polarMap QS (y, t))
            (mfderiv (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin (n + 1) → ℝ) (S.polarMap QS) (y, t) (S.stdBasis i, 0))
            (mfderiv (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin (n + 1) → ℝ) (S.polarMap QS) (y, t) (S.stdBasis j, 0)))
          (S.hMatAt y t S.stdBasis) = -S.F_speed y t) := by
  classical
  obtain ⟨hCSM, hManM, gM, ⟨QM⟩⟩ :=
    (euclidForm (n + 1)).exists_quadric (τ := 1) (by norm_num) (n := n) (by simp)
  obtain ⟨hCSN, hManN, gS, hcurvS, ⟨QS⟩⟩ := exists_unitSphere n
  let _ : ChartedSpace (Fin n → ℝ) (UnitSphere n) := hCSM
  let _ : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ (UnitSphere n) := hManM
  let _ : ChartedSpace (Fin (n + 1) → ℝ) (UnitSphere (n + 1)) := hCSN
  let _ : IsManifold 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ (UnitSphere (n + 1)) := hManN
  set IM := 𝓘(ℝ, Fin n → ℝ)
  set IN := 𝓘(ℝ, Fin (n + 1) → ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set Tmax : ℝ := Real.log a₀⁻¹ / (n : ℝ)
  have hTmax_pos : 0 < Tmax := div_pos (Real.log_pos ((one_lt_inv₀ ha₀_pos).mpr ha₀_lt)) hn_pos
  set T : ℝ := Tmax / 2
  have hT_pos : 0 < T := by positivity
  let U : Set ℝ := Set.Iio Tmax
  have hU_open : IsOpen U := isOpen_Iio
  have hIco : Set.Ico 0 T ⊆ U := fun t ht => by
    show t < Tmax; dsimp only [T] at ht; linarith [ht.2, hTmax_pos]
  let a : ℝ → ℝ := fun t => a₀ * Real.exp ((n : ℝ) * t)
  let b : ℝ → ℝ := fun t => Real.sqrt (1 - a t ^ 2)
  have ha_pos : ∀ t : ℝ, 0 < a t := fun t => mul_pos ha₀_pos (Real.exp_pos _)
  have ha_lt1 : ∀ t ∈ U, a t < 1 := fun t (ht : t < Tmax) => by
    have hnt : (n : ℝ) * t < Real.log a₀⁻¹ := by
      have := mul_lt_mul_of_pos_left ht hn_pos
      dsimp only [Tmax] at this
      rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
    have hexp : Real.exp ((n : ℝ) * t) < a₀⁻¹ := by
      calc Real.exp ((n : ℝ) * t) < Real.exp (Real.log a₀⁻¹) := Real.exp_lt_exp.mpr hnt
        _ = a₀⁻¹ := Real.exp_log (inv_pos.mpr ha₀_pos)
    calc a t = a₀ * Real.exp ((n : ℝ) * t) := rfl
      _ < a₀ * a₀⁻¹ := mul_lt_mul_of_pos_left hexp ha₀_pos
      _ = 1 := mul_inv_cancel₀ ha₀_pos.ne'
  have h1a2_pos : ∀ t ∈ U, 0 < 1 - a t ^ 2 := fun t ht => by
    have h1 := ha_lt1 t ht
    have h0 := ha_pos t
    nlinarith
  have hb_pos : ∀ t ∈ U, 0 < b t := fun t ht => Real.sqrt_pos.mpr (h1a2_pos t ht)
  have ha2b2 : ∀ t ∈ U, b t ^ 2 + a t ^ 2 = 1 := fun t ht => by
    dsimp only [b]; rw [Real.sq_sqrt (h1a2_pos t ht).le]; ring
  have ha_sm : ContDiff ℝ ∞ a := contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hb_sm : ∀ t ∈ U, ContDiffAt ℝ ∞ b t := fun t ht =>
    (contDiffAt_const.sub ((ha_sm.contDiffAt).pow 2)).sqrt (h1a2_pos t ht).ne'
  have ha_deriv : ∀ t : ℝ, HasDerivAt a ((n : ℝ) * a t) t := fun t => by
    have h1 : HasDerivAt (fun s => Real.exp ((n : ℝ) * s)) (Real.exp ((n : ℝ) * t) * (n : ℝ)) t := by
      convert ((hasDerivAt_id' t).const_mul (n : ℝ)).exp using 1; ring
    have h2 := h1.const_mul a₀
    convert h2 using 1; dsimp only [a]; ring
  have hb_deriv : ∀ t ∈ U, HasDerivAt b (-(n : ℝ) * a t ^ 2 / b t) t := fun t ht => by
    have h1 : HasDerivAt (fun s => 1 - a s ^ 2) (-(2 * a t * ((n : ℝ) * a t))) t := by
      convert (hasDerivAt_const t (1 : ℝ)).fun_sub ((ha_deriv t).pow 2) using 1
      ring
    have h2 := h1.sqrt (h1a2_pos t ht).ne'
    convert h2 using 1
    dsimp only [b]; field_simp [(hb_pos t ht).ne']
  let X : UnitSphere n × ℝ → Fin (n + 2) → ℝ := fun q => Fin.snoc (α := fun _ => ℝ) (b q.2 • QM.ι q.1) (a q.2)
  let Z : UnitSphere n × ℝ → Fin (n + 2) → ℝ := fun q => Fin.snoc (α := fun _ => ℝ) (a q.2 • QM.ι q.1) (-b q.2)
  have hX_unit : ∀ y : UnitSphere n, ∀ t ∈ U, (euclidForm (n + 2)).B (X (y, t)) (X (y, t)) = 1 := fun y t ht => by
    dsimp only [X]; rw [euclidForm_snoc, euclidForm_smul_left, euclidForm_smul_right, QM.unit]
    nlinarith [ha2b2 t ht]
  have hZ_unit : ∀ y : UnitSphere n, ∀ t ∈ U, (euclidForm (n + 2)).B (Z (y, t)) (Z (y, t)) = 1 := fun y t ht => by
    dsimp only [Z]; rw [euclidForm_snoc, euclidForm_smul_left, euclidForm_smul_right, QM.unit]
    nlinarith [ha2b2 t ht]
  have hXZ_orth : ∀ y : UnitSphere n, ∀ t ∈ U, (euclidForm (n + 2)).B (Z (y, t)) (X (y, t)) = 0 := fun y t _ => by
    dsimp only [X, Z]; rw [euclidForm_snoc, euclidForm_smul_left, euclidForm_smul_right, QM.unit]; ring
  have hX_sm : ∀ q ∈ (Set.univ : Set (UnitSphere n)) ×ˢ U,
      ContMDiffAt (IM.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin (n + 2) → ℝ) ∞ X q := fun q hq =>
    snoc_flow_sm QM (hb_sm q.2 hq.2) ha_sm.contDiffAt
  have hZ_sm : ∀ q ∈ (Set.univ : Set (UnitSphere n)) ×ˢ U,
      ContMDiffAt (IM.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin (n + 2) → ℝ) ∞ Z q := fun q hq =>
    snoc_flow_sm QM ha_sm.contDiffAt (hb_sm q.2 hq.2).neg
  have hdX_spatial : ∀ y : UnitSphere n, ∀ t ∈ U, ∀ v : TangentSpace IM y,
      mvfderiv (IM.prod 𝓘(ℝ, ℝ)) X (y, t) (v, (0 : ℝ)) = Fin.snoc (α := fun _ => ℝ) (b t • mvfderiv IM QM.ι y v) 0 :=
    fun y t ht v => snoc_flow_spatial QM (hb_sm t ht) ha_sm.contDiffAt v
  have hdZ_spatial : ∀ y : UnitSphere n, ∀ t ∈ U, ∀ v : TangentSpace IM y,
      mvfderiv (IM.prod 𝓘(ℝ, ℝ)) Z (y, t) (v, (0 : ℝ)) = Fin.snoc (α := fun _ => ℝ) (a t • mvfderiv IM QM.ι y v) 0 :=
    fun y t ht v => snoc_flow_spatial QM ha_sm.contDiffAt (hb_sm t ht).neg v
  have hdX_time : ∀ y : UnitSphere n, ∀ t ∈ U,
      mvfderiv (IM.prod 𝓘(ℝ, ℝ)) X (y, t) ((0 : TangentSpace IM y), (1 : ℝ)) =
        (-(n : ℝ) * a t / b t) • Z (y, t) := fun y t ht => by
    rw [snoc_flow_time QM (hb_sm t ht) ha_sm.contDiffAt (hb_deriv t ht) (ha_deriv t)]
    ext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Z, Pi.smul_apply, smul_eq_mul, Fin.snoc_last]; field_simp [(hb_pos t ht).ne']
    · simp only [Z, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc]; field_simp [(hb_pos t ht).ne']
  have hdZ_time : ∀ y : UnitSphere n, ∀ t ∈ U,
      mvfderiv (IM.prod 𝓘(ℝ, ℝ)) Z (y, t) ((0 : TangentSpace IM y), (1 : ℝ)) =
        ((n : ℝ) * a t / b t) • X (y, t) := fun y t ht => by
    have hnb : HasDerivAt (fun s => -b s) ((n : ℝ) * a t ^ 2 / b t) t := by
      convert (hb_deriv t ht).neg using 1; ring
    rw [snoc_flow_time QM ha_sm.contDiffAt (hb_sm t ht).neg (ha_deriv t) hnb]
    ext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [X, Pi.smul_apply, smul_eq_mul, Fin.snoc_last]; field_simp [(hb_pos t ht).ne']
    · simp only [X, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc]; field_simp [(hb_pos t ht).ne']
  obtain ⟨y_def⟩ := (inferInstance : Nonempty (UnitSphere (n + 1)))
  let x : UnitSphere n × ℝ → UnitSphere (n + 1) := fun q =>
    if hq : q.2 ∈ U then (QS.onto (X q) (hX_unit q.1 q.2 hq)).choose else y_def
  have hx_ι : ∀ y : UnitSphere n, ∀ t ∈ U, QS.ι (x (y, t)) = X (y, t) := fun y t ht => by
    dsimp only [x]; simp only [ht, ↓reduceDIte]
    exact (QS.onto (X (y, t)) (hX_unit y t ht)).choose_spec
  let ν : ∀ q : UnitSphere n × ℝ, TangentSpace IN (x q) := fun q =>
    if hq : q.2 ∈ U then
      ((QS.tangent (x q) (Z q)).mpr (by rw [hx_ι q.1 q.2 hq]; exact hXZ_orth q.1 q.2 hq)).choose
    else 0
  have hν_ι : ∀ y : UnitSphere n, ∀ t ∈ U, mvfderiv IN QS.ι (x (y, t)) (ν (y, t)) = Z (y, t) := fun y t ht => by
    dsimp only [ν]; simp only [ht, ↓reduceDIte]
    exact ((QS.tangent (x (y, t)) (Z (y, t))).mpr (by rw [hx_ι y t ht]; exact hXZ_orth y t ht)).choose_spec
  let xD : UnitSphere n × ℝ → UnitSphere (n + 1) := fun q =>
    if hq : q.2 ∈ U then (QS.onto (Z q) (hZ_unit q.1 q.2 hq)).choose else y_def
  have hxD_ι : ∀ y : UnitSphere n, ∀ t ∈ U, QS.ι (xD (y, t)) = Z (y, t) := fun y t ht => by
    dsimp only [xD]; simp only [ht, ↓reduceDIte]
    exact (QS.onto (Z (y, t)) (hZ_unit y t ht)).choose_spec
  let νD : ∀ q : UnitSphere n × ℝ, TangentSpace IN (xD q) := fun q =>
    if hq : q.2 ∈ U then
      ((QS.tangent (xD q) (X q)).mpr (by
        rw [hxD_ι q.1 q.2 hq, (euclidForm (n + 2)).symm]; exact hXZ_orth q.1 q.2 hq)).choose
    else 0
  have hνD_ι : ∀ y : UnitSphere n, ∀ t ∈ U, mvfderiv IN QS.ι (xD (y, t)) (νD (y, t)) = X (y, t) := fun y t ht => by
    dsimp only [νD]; simp only [ht, ↓reduceDIte]
    exact ((QS.tangent (xD (y, t)) (X (y, t))).mpr (by
      rw [hxD_ι y t ht, (euclidForm (n + 2)).symm]; exact hXZ_orth y t ht)).choose_spec
  have hx_sm : ∀ q ∈ (Set.univ : Set (UnitSphere n)) ×ˢ U,
      ContMDiffAt (IM.prod 𝓘(ℝ, ℝ)) IN ∞ x q := fun q hq => by
    refine QS.embedding.contMDiffAt_iff_comp.mpr ?_
    refine (hX_sm q hq).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_univ.prod hU_open).mem_nhds hq] with r hr
    exact hx_ι r.1 r.2 hr.2
  have hxD_sm : ∀ q ∈ (Set.univ : Set (UnitSphere n)) ×ˢ U,
      ContMDiffAt (IM.prod 𝓘(ℝ, ℝ)) IN ∞ xD q := fun q hq => by
    refine QS.embedding.contMDiffAt_iff_comp.mpr ?_
    refine (hZ_sm q hq).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_univ.prod hU_open).mem_nhds hq] with r hr
    exact hxD_ι r.1 r.2 hr.2
  have hν_sm : ∀ q ∈ (Set.univ : Set (UnitSphere n)) ×ˢ U,
      ContMDiffAt (IM.prod 𝓘(ℝ, ℝ)) IN.tangent ∞ (fun r => TotalSpace.mk' (Fin (n + 1) → ℝ) (x r) (ν r)) q :=
    fun q hq => quadric_lift_smooth QS (hx_sm q hq) <| (hZ_sm q hq).congr_of_eventuallyEq <| by
      filter_upwards [(isOpen_univ.prod hU_open).mem_nhds hq] with r hr
      exact hν_ι r.1 r.2 hr.2
  have hνD_sm : ∀ q ∈ (Set.univ : Set (UnitSphere n)) ×ˢ U,
      ContMDiffAt (IM.prod 𝓘(ℝ, ℝ)) IN.tangent ∞ (fun r => TotalSpace.mk' (Fin (n + 1) → ℝ) (xD r) (νD r)) q :=
    fun q hq => quadric_lift_smooth QS (hxD_sm q hq) <| (hX_sm q hq).congr_of_eventuallyEq <| by
      filter_upwards [(isOpen_univ.prod hU_open).mem_nhds hq] with r hr
      exact hνD_ι r.1 r.2 hr.2
  have hι_dx : ∀ y : UnitSphere n, ∀ t ∈ U, ∀ w : TangentSpace (IM.prod 𝓘(ℝ, ℝ)) (y, t),
      mvfderiv IN QS.ι (x (y, t)) (mfderiv (IM.prod 𝓘(ℝ, ℝ)) IN x (y, t) w) =
        mvfderiv (IM.prod 𝓘(ℝ, ℝ)) X (y, t) w := fun y t ht w => by
    have hcomp := mvfderiv_comp_apply (y, t)
      ((quadric_smooth QS).mdifferentiable (by simp) _)
      ((hx_sm (y, t) ⟨trivial, ht⟩).mdifferentiableAt (by simp)) w
    have hev : (QS.ι ∘ x) =ᶠ[𝓝 (y, t)] X := by
      filter_upwards [(isOpen_univ.prod hU_open).mem_nhds ⟨trivial, ht⟩] with r hr
      exact hx_ι r.1 r.2 hr.2
    have hmd := ((hX_sm (y, t) ⟨trivial, ht⟩).mdifferentiableAt (by simp)).hasMFDerivAt.congr_of_eventuallyEq hev
    rw [← hcomp]
    exact congrArg (fun L => L w) hmd.mfderiv
  have hι_dxD : ∀ y : UnitSphere n, ∀ t ∈ U, ∀ w : TangentSpace (IM.prod 𝓘(ℝ, ℝ)) (y, t),
      mvfderiv IN QS.ι (xD (y, t)) (mfderiv (IM.prod 𝓘(ℝ, ℝ)) IN xD (y, t) w) =
        mvfderiv (IM.prod 𝓘(ℝ, ℝ)) Z (y, t) w := fun y t ht w => by
    have hcomp := mvfderiv_comp_apply (y, t)
      ((quadric_smooth QS).mdifferentiable (by simp) _)
      ((hxD_sm (y, t) ⟨trivial, ht⟩).mdifferentiableAt (by simp)) w
    have hev : (QS.ι ∘ xD) =ᶠ[𝓝 (y, t)] Z := by
      filter_upwards [(isOpen_univ.prod hU_open).mem_nhds ⟨trivial, ht⟩] with r hr
      exact hxD_ι r.1 r.2 hr.2
    have hmd := ((hZ_sm (y, t) ⟨trivial, ht⟩).mdifferentiableAt (by simp)).hasMFDerivAt.congr_of_eventuallyEq hev
    rw [← hcomp]
    exact congrArg (fun L => L w) hmd.mfderiv
  have hν_orth : ∀ y : UnitSphere n, ∀ t ∈ U, ∀ v : TangentSpace IM y,
      gS (x (y, t)) (ν (y, t)) (mfderiv (IM.prod 𝓘(ℝ, ℝ)) IN x (y, t) (v, (0 : ℝ))) = 0 := fun y t ht v => by
    rw [← QS.isometry, hν_ι y t ht, hι_dx y t ht (v, (0 : ℝ)), hdX_spatial y t ht v]
    dsimp only [Z]
    rw [euclidForm_snoc, euclidForm_smul_left, euclidForm_smul_right,
      (euclidForm (n + 1)).symm, quadric_orthogonal QM]
    ring
  have hνD_orth : ∀ y : UnitSphere n, ∀ t ∈ U, ∀ v : TangentSpace IM y,
      gS (xD (y, t)) (νD (y, t)) (mfderiv (IM.prod 𝓘(ℝ, ℝ)) IN xD (y, t) (v, (0 : ℝ))) = 0 := fun y t ht v => by
    rw [← QS.isometry, hνD_ι y t ht, hι_dxD y t ht (v, (0 : ℝ)), hdZ_spatial y t ht v]
    dsimp only [X]
    rw [euclidForm_snoc, euclidForm_smul_left, euclidForm_smul_right,
      (euclidForm (n + 1)).symm, quadric_orthogonal QM]
    ring
  have hι_Dν : ∀ y : UnitSphere n, ∀ t ∈ U, ∀ v : TangentSpace IM y,
      mvfderiv IN QS.ι (x (y, t)) (gS.leviCivitaConnection.alongMap (IM.prod 𝓘(ℝ, ℝ)) x ν (y, t) (v, (0 : ℝ))) =
        Fin.snoc (α := fun _ => ℝ) (a t • mvfderiv IM QM.ι y v) 0 := fun y t ht v => by
    have hg := quadric_gauss QS (hx_sm (y, t) ⟨trivial, ht⟩) (hν_sm (y, t) ⟨trivial, ht⟩) (v, (0 : ℝ))
    rw [hν_orth y t ht v, mul_zero, zero_smul, sub_zero] at hg
    have hev : (fun r => mvfderiv IN QS.ι (x r) (ν r)) =ᶠ[𝓝 (y, t)] Z := by
      filter_upwards [(isOpen_univ.prod hU_open).mem_nhds ⟨trivial, ht⟩] with r hr
      exact hν_ι r.1 r.2 hr.2
    have hmd := ((hZ_sm (y, t) ⟨trivial, ht⟩).mdifferentiableAt (by simp)).hasMFDerivAt.congr_of_eventuallyEq hev
    have hEq : mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r => mvfderiv IN QS.ι (x r) (ν r)) (y, t) (v, (0 : ℝ)) =
        mvfderiv (IM.prod 𝓘(ℝ, ℝ)) Z (y, t) (v, (0 : ℝ)) := congrArg (fun L => L (v, (0 : ℝ))) hmd.mfderiv
    rw [← hg, hEq, hdZ_spatial y t ht v]
  have hι_DνD : ∀ y : UnitSphere n, ∀ t ∈ U, ∀ v : TangentSpace IM y,
      mvfderiv IN QS.ι (xD (y, t)) (gS.leviCivitaConnection.alongMap (IM.prod 𝓘(ℝ, ℝ)) xD νD (y, t) (v, (0 : ℝ))) =
        Fin.snoc (α := fun _ => ℝ) (b t • mvfderiv IM QM.ι y v) 0 := fun y t ht v => by
    have hg := quadric_gauss QS (hxD_sm (y, t) ⟨trivial, ht⟩) (hνD_sm (y, t) ⟨trivial, ht⟩) (v, (0 : ℝ))
    rw [hνD_orth y t ht v, mul_zero, zero_smul, sub_zero] at hg
    have hev : (fun r => mvfderiv IN QS.ι (xD r) (νD r)) =ᶠ[𝓝 (y, t)] X := by
      filter_upwards [(isOpen_univ.prod hU_open).mem_nhds ⟨trivial, ht⟩] with r hr
      exact hνD_ι r.1 r.2 hr.2
    have hmd := ((hX_sm (y, t) ⟨trivial, ht⟩).mdifferentiableAt (by simp)).hasMFDerivAt.congr_of_eventuallyEq hev
    have hEq : mvfderiv (IM.prod 𝓘(ℝ, ℝ)) (fun r => mvfderiv IN QS.ι (xD r) (νD r)) (y, t) (v, (0 : ℝ)) =
        mvfderiv (IM.prod 𝓘(ℝ, ℝ)) X (y, t) (v, (0 : ℝ)) := congrArg (fun L => L (v, (0 : ℝ))) hmd.mfderiv
    rw [← hg, hEq, hdX_spatial y t ht v]
  have hgM_pos : ∀ y : UnitSphere n, ∀ v : TangentSpace IM y, v ≠ 0 → 0 < gM y v v := fun y v hv => by
    rw [← QM.isometry]
    have hne : mvfderiv IM QM.ι y v ≠ 0 := fun h0 => hv (quadric_injective QM y (h0.trans (map_zero _).symm))
    rw [euclidForm_apply]
    have hex : ∃ i : Fin (n + 1), mvfderiv IM QM.ι y v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  have hflow_primary : ∀ y : UnitSphere n, ∀ t ∈ U,
      mfderiv (IM.prod 𝓘(ℝ, ℝ)) IN x (y, t) ((0 : TangentSpace IM y), (1 : ℝ)) =
        (-((powerOp (meanCurvFn hn) 1).bilinVal
          (Matrix.of fun i j => gS (x (y, t))
            (mfderiv (IM.prod 𝓘(ℝ, ℝ)) IN x (y, t) ((Module.finBasisOfFinrankEq ℝ (Fin n → ℝ) (Module.finrank_fin_fun ℝ) i : TangentSpace IM y), (0 : ℝ)))
            (mfderiv (IM.prod 𝓘(ℝ, ℝ)) IN x (y, t) ((Module.finBasisOfFinrankEq ℝ (Fin n → ℝ) (Module.finrank_fin_fun ℝ) j : TangentSpace IM y), (0 : ℝ))))
          (Matrix.of fun i j => gS (x (y, t))
            (gS.leviCivitaConnection.alongMap (IM.prod 𝓘(ℝ, ℝ)) x ν (y, t)
              ((Module.finBasisOfFinrankEq ℝ (Fin n → ℝ) (Module.finrank_fin_fun ℝ) i : TangentSpace IM y), (0 : ℝ)))
            (mfderiv (IM.prod 𝓘(ℝ, ℝ)) IN x (y, t) ((Module.finBasisOfFinrankEq ℝ (Fin n → ℝ) (Module.finrank_fin_fun ℝ) j : TangentSpace IM y), (0 : ℝ)))))) •
          ν (y, t) := by
    intro y t ht
    set e := Module.finBasisOfFinrankEq ℝ (Fin n → ℝ) (Module.finrank_fin_fun ℝ)
    let ei : Fin n → TangentSpace IM y := fun i => e i
    set gMat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
      gS (x (y, t)) (mfderiv (IM.prod 𝓘(ℝ, ℝ)) IN x (y, t) (ei i, 0))
                    (mfderiv (IM.prod 𝓘(ℝ, ℝ)) IN x (y, t) (ei j, 0))
    set hMat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
      gS (x (y, t)) (gS.leviCivitaConnection.alongMap (IM.prod 𝓘(ℝ, ℝ)) x ν (y, t) (ei i, 0))
                    (mfderiv (IM.prod 𝓘(ℝ, ℝ)) IN x (y, t) (ei j, 0))
    have hg_pd : gMat.PosDef := by
      refine posDef_of_symm_quad_pos (by ext i j; exact nondeg_symm gS (x (y, t)) _ _) fun v hv => ?_
      let w : TangentSpace IM y := ∑ i, v i • ei i
      have hw : w ≠ 0 := basis_linComb_ne_zero (e := e) hv
      have heq : dotProduct v (gMat.mulVec v) = b t ^ 2 * gM y w w := by
        have hL : mvfderiv IM QM.ι y w = ∑ i, v i • mvfderiv IM QM.ι y (ei i) :=
          (map_sum (mvfderiv IM QM.ι y) _ _).trans
            (Finset.sum_congr rfl fun i _ => map_smul _ (v i) _)
        rw [← QM.isometry, hL, euclidForm_sum_smul]
        simp only [dotProduct, Matrix.mulVec, gMat, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [← QS.isometry, hι_dx y t ht (ei i, 0), hι_dx y t ht (ei j, 0),
          hdX_spatial y t ht (ei i), hdX_spatial y t ht (ei j), euclidForm_snoc_zero,
          euclidForm_smul_left, euclidForm_smul_right]; ring
      rw [heq]; exact mul_pos (sq_pos_of_pos (hb_pos t ht)) (hgM_pos y w hw)
    have hh_eq : hMat = (a t / b t) • gMat := by
      ext i j
      simp only [hMat, gMat, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
      rw [← QS.isometry, ← QS.isometry, hι_Dν y t ht (ei i), hι_dx y t ht (ei i, 0), hι_dx y t ht (ei j, 0),
        hdX_spatial y t ht (ei i), hdX_spatial y t ht (ei j), euclidForm_snoc_zero, euclidForm_snoc_zero,
        euclidForm_smul_left, euclidForm_smul_right, euclidForm_smul_left, euclidForm_smul_right]
      field_simp [(hb_pos t ht).ne']
    have hspeed : (powerOp (meanCurvFn hn) 1).bilinVal gMat hMat = (n : ℝ) * a t / b t := by
      rw [hh_eq, bilinVal_umbilic_powerOp (meanCurvFn hn) one_pos hg_pd (div_pos (ha_pos t) (hb_pos t ht)),
        Real.rpow_one]
      have h1 : (meanCurvFn hn).Φ (fun _ => 1) = (n : ℝ) := by simp [meanCurvFn]
      rw [h1]; ring
    apply quadric_injective QS (x (y, t))
    rw [hι_dx y t ht ((0 : TangentSpace IM y), (1 : ℝ)), hdX_time y t ht, map_smul, hν_ι y t ht, hspeed]
    congr 1; ring
  let F : SmoothSphereFlow IM (UnitSphere n) gS n (meanCurvFn hn) 1 :=
    { dimM := Module.finrank_fin_fun ℝ
      dimN := Module.finrank_fin_fun ℝ
      Q := QS
      T := T
      hT := hT_pos
      U := U
      hU_open := hU_open
      hIco := hIco
      x := x
      hx_sm := hx_sm
      ν := ν
      hν_sm := hν_sm
      hν_unit := fun y t ht => by rw [← QS.isometry, hν_ι y t ht]; exact hZ_unit y t ht
      hν_orth := hν_orth
      hg_pos := fun y t ht v hv => by
        rw [← QS.isometry, hι_dx y t ht (v, 0), hdX_spatial y t ht v, euclidForm_snoc_zero,
          euclidForm_smul_left, euclidForm_smul_right, QM.isometry]
        exact mul_pos (hb_pos t ht) (mul_pos (hb_pos t ht) (hgM_pos y v hv))
      hh_init := fun y v hv => by
        have h0U : (0 : ℝ) ∈ U := hIco ⟨le_rfl, hT_pos⟩
        rw [← QS.isometry, hι_Dν y 0 h0U v, hι_dx y 0 h0U (v, 0), hdX_spatial y 0 h0U v,
          euclidForm_snoc_zero, euclidForm_smul_left, euclidForm_smul_right, QM.isometry]
        exact mul_pos (ha_pos 0) (mul_pos (hb_pos 0 h0U) (hgM_pos y v hv))
      hflow_on_convex := fun y t ht _ => hflow_primary y t ht }
  let S : SpaceFormFlow IM (UnitSphere n) gS 1 n :=
    { dimM := Module.finrank_fin_fun ℝ
      dimN := Module.finrank_fin_fun ℝ
      hcurv := hcurvS
      T := T
      hT := hT_pos
      U := U
      hU_open := hU_open
      hIco := hIco
      x := x
      hx_sm := hx_sm
      ν := ν
      hν_sm := hν_sm
      hν_unit := F.hν_unit
      hν_orth := hν_orth
      hg_pos := F.hg_pos
      hh_pos := fun y t ht v hv => by
        rw [← QS.isometry, hι_Dν y t ht v, hι_dx y t ht (v, 0), hdX_spatial y t ht v,
          euclidForm_snoc_zero, euclidForm_smul_left, euclidForm_smul_right, QM.isometry]
        exact mul_pos (ha_pos t) (mul_pos (hb_pos t ht) (hgM_pos y v hv))
      F := powerOp (meanCurvFn hn) 1
      hflow := hflow_primary }
  let S_dual : SpaceFormFlow IM (UnitSphere n) gS 1 n :=
    { dimM := Module.finrank_fin_fun ℝ
      dimN := Module.finrank_fin_fun ℝ
      hcurv := hcurvS
      T := T
      hT := hT_pos
      U := U
      hU_open := hU_open
      hIco := hIco
      x := xD
      hx_sm := hxD_sm
      ν := νD
      hν_sm := hνD_sm
      hν_unit := fun y t ht => by rw [← QS.isometry, hνD_ι y t ht]; exact hX_unit y t ht
      hν_orth := hνD_orth
      hg_pos := fun y t ht v hv => by
        rw [← QS.isometry, hι_dxD y t ht (v, 0), hdZ_spatial y t ht v, euclidForm_snoc_zero,
          euclidForm_smul_left, euclidForm_smul_right, QM.isometry]
        exact mul_pos (ha_pos t) (mul_pos (ha_pos t) (hgM_pos y v hv))
      hh_pos := fun y t ht v hv => by
        rw [← QS.isometry, hι_DνD y t ht v, hι_dxD y t ht (v, 0), hdZ_spatial y t ht v,
          euclidForm_snoc_zero, euclidForm_smul_left, euclidForm_smul_right, QM.isometry]
        exact mul_pos (hb_pos t ht) (mul_pos (ha_pos t) (hgM_pos y v hv))
      F := dualPowerOp (meanCurvFn hn) 1
      hflow := fun y t ht => by
        set e := Module.finBasisOfFinrankEq ℝ (Fin n → ℝ) (Module.finrank_fin_fun ℝ)
        let ei : Fin n → TangentSpace IM y := fun i => e i
        set gMatD : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
          gS (xD (y, t)) (mfderiv (IM.prod 𝓘(ℝ, ℝ)) IN xD (y, t) (ei i, 0))
                         (mfderiv (IM.prod 𝓘(ℝ, ℝ)) IN xD (y, t) (ei j, 0))
        set hMatD : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
          gS (xD (y, t)) (gS.leviCivitaConnection.alongMap (IM.prod 𝓘(ℝ, ℝ)) xD νD (y, t) (ei i, 0))
                         (mfderiv (IM.prod 𝓘(ℝ, ℝ)) IN xD (y, t) (ei j, 0))
        have hgD_pd : gMatD.PosDef := by
          refine posDef_of_symm_quad_pos (by ext i j; exact nondeg_symm gS (xD (y, t)) _ _) fun v hv => ?_
          let w : TangentSpace IM y := ∑ i, v i • ei i
          have hw : w ≠ 0 := basis_linComb_ne_zero (e := e) hv
          have heq : dotProduct v (gMatD.mulVec v) = a t ^ 2 * gM y w w := by
            have hL : mvfderiv IM QM.ι y w = ∑ i, v i • mvfderiv IM QM.ι y (ei i) :=
              (map_sum (mvfderiv IM QM.ι y) _ _).trans
                (Finset.sum_congr rfl fun i _ => map_smul _ (v i) _)
            rw [← QM.isometry, hL, euclidForm_sum_smul]
            simp only [dotProduct, Matrix.mulVec, gMatD, Matrix.of_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [← QS.isometry, hι_dxD y t ht (ei i, 0), hι_dxD y t ht (ei j, 0),
              hdZ_spatial y t ht (ei i), hdZ_spatial y t ht (ei j), euclidForm_snoc_zero,
              euclidForm_smul_left, euclidForm_smul_right]; ring
          rw [heq]; exact mul_pos (sq_pos_of_pos (ha_pos t)) (hgM_pos y w hw)
        have hhD_eq : hMatD = (b t / a t) • gMatD := by
          ext i j
          simp only [hMatD, gMatD, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
          rw [← QS.isometry, ← QS.isometry, hι_DνD y t ht (ei i), hι_dxD y t ht (ei i, 0), hι_dxD y t ht (ei j, 0),
            hdZ_spatial y t ht (ei i), hdZ_spatial y t ht (ei j), euclidForm_snoc_zero, euclidForm_snoc_zero,
            euclidForm_smul_left, euclidForm_smul_right, euclidForm_smul_left, euclidForm_smul_right]
          field_simp [(ha_pos t).ne']
        have hspeedD : (dualPowerOp (meanCurvFn hn) 1).bilinVal gMatD hMatD = -((n : ℝ) * a t / b t) := by
          rw [dualPowerOp_bilinVal (meanCurvFn hn) one_pos, hhD_eq,
            bilinVal_umbilic_posOneHom (dualCurvFn (meanCurvFn hn)) hgD_pd (div_pos (hb_pos t ht) (ha_pos t))]
          have hd1 : (dualCurvFn (meanCurvFn hn)).Φ (fun _ => 1) = (n : ℝ)⁻¹ := by
            unfold dualCurvFn dualCurv; simp [meanCurvFn]
          rw [hd1, Real.rpow_neg_one]
          field_simp [hn_pos.ne', (ha_pos t).ne', (hb_pos t ht).ne']
        apply quadric_injective QS (xD (y, t))
        rw [hι_dxD y t ht ((0 : TangentSpace IM y), (1 : ℝ)), hdZ_time y t ht, map_smul, hνD_ι y t ht, hspeedD]
        congr 1; ring }
  have h17 := proposition_17 hn (meanCurvFn hn) (meanCurvFn_convex hn) one_pos F
  have h1 := theorem_1 hn zero_le_one S (meanCurvFn hn) (meanCurvFn_convex hn) one_pos le_rfl rfl
  have hms := makowski_scheuer_lemma_4_7 hn S_dual (meanCurvFn hn) (meanCurvFn_convex hn) one_pos rfl
  refine ⟨hCSM, hManM, hCSN, hManN, gS, QS, F, S, S_dual, rfl, rfl, h17, ?_, ?_, ?_⟩
  · intro y t ht
    refine ⟨by simpa [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] using h1.1 y t ht, ?_⟩
    have h16 := h1.2.2 rfl (Or.inr rfl) y t ht
    rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, Real.rpow_one] at h16
    simpa [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] using h16
  · obtain ⟨M₀, hM₀_pos, _, hbd⟩ := hms
    exact ⟨M₀, hM₀_pos, hbd⟩
  · intro y t ht
    exact (polar_duality_sphere QS S (meanCurvFn hn) one_pos rfl ht).2.2.2.1

end SphereMCFShrinkingAndDual

end HarnackSphere

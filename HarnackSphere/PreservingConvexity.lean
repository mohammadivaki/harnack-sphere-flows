import Mathlib.Analysis.InnerProductSpace.Basic
import HarnackFlows.Geometry.Quadric
import HarnackSphere.HarnackInequalities

/-!
# Preserving Strict Convexity on the Sphere (BIS1 §6, Proposition 17)

This module formalizes Section 6 of Bryan–Ivaki–Scheuer (*Harnack inequalities for evolving
hypersurfaces on the sphere*, Comm. Anal. Geom. 26 (2018), pp. 1074–1075), including:

1. **Self-contained unit sphere `S^{n+1} ⊂ R^{n+2}` geometry** (`euclidForm`, `quadric_gauss`,
   `quadric_hasConstSectCurv`, `exists_unitSphere`) built directly on `HarnackFlows.Geometry.Quadric`
   without importing any `HarnackFlows.Harnack.*` module.
2. **Dual power curvature operator** `dualPowerOp f p := powerOp (dualCurvFn f) (-p)` (`0 < p < ∞`),
   its concavity (`dualPowerOp_Fhess_nonpos` via `dualCurv_concave`), its polar identity
   `dualPowerOp_dual_bilinVal`, and the zero-order maximum-eigenvalue inequalities.
3. **Continuous basis-independent maximum principal curvature** `maxRayleigh` and the
   test-vector-field / test-covector-field parabolic maximum principle (`exists_test_vec_field`,
   `exists_test_covec_field`).
4. **Makowski–Scheuer [22, Lemma 4.7]** (`makowski_scheuer_lemma_4_7`): uniform upper curvature
   bound for the dual expanding flow (6.1) `∂_t x̃ = f̃(κ̃)^{-p} ν̃` (`F̃ = -f̃^{-p}`) in a space form
   of constant sectional curvature `c = 1`.
5. **Polar duality in `S^{n+1}`** (`polarMap`, `polarNormal`, `polar_gMat_eq`, `polar_hMat_eq`,
   `polar_speed_eq`, `polar_dt_normal_component`) and **Proposition 17** (`proposition_17`):
   for any convex, strictly monotone, 1-homogeneous curvature function `f` and any `0 < p < ∞`,
   a smooth solution of `∂_t x = -f(κ)^p ν` in `S^{n+1}` starting from a closed strictly convex
   hypersurface `M_0` preserves strict convexity (with a uniform lower bound `κ₀ > 0` on all
   principal curvatures) for all `t ∈ [0, T)`.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open HarnackFlows HarnackFlows.OperatorCurvatureFn
open scoped BigOperators ContDiff Manifold Matrix Matrix.Norms.Operator Topology

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace HarnackSphere

/-! ## 1. Self-Contained Unit Sphere `S^{n+1}` & Quadric Geometry -/

section UnitSphereGeometry

/-- Standard Euclidean bilinear form on `Fin m → ℝ`. -/
def euclidForm (m : ℕ) : FlatForm (Fin m → ℝ) where
  B := LinearMap.toContinuousLinearMap
    { toFun := fun v => LinearMap.toContinuousLinearMap
        { toFun := fun w => ∑ i : Fin m, v i * w i
          map_add' := fun w₁ w₂ => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun r w => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring }
      map_add' := fun v₁ v₂ => by
        ext w; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        ext w
        change ∑ i : Fin m, (r * v i) * w i = r * ∑ i : Fin m, v i * w i
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  symm := fun v w => by
    change ∑ i : Fin m, v i * w i = ∑ i : Fin m, w i * v i
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  nondeg := fun v hv => by
    have h0 : ∑ i : Fin m, v i * v i = 0 := hv v
    have hsq : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ v i * v i := fun i _ => mul_self_nonneg (v i)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hsq).mp h0
    ext i
    exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))

lemma euclidForm_apply {m : ℕ} (v w : Fin m → ℝ) :
    (euclidForm m).B v w = ∑ i : Fin m, v i * w i := rfl

section QuadricGauss

variable
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {b : FlatForm A} {τ : ℝ} {g : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  (Q : Quadric b τ g)

section
omit [T2Space N] [FiniteDimensional ℝ EN] [FiniteDimensional ℝ A]

lemma quadric_smooth : ContMDiff IN 𝓘(ℝ, A) ∞ Q.ι := Q.embedding.contMDiff

lemma quadric_orthogonal (z : N) (v : TangentSpace IN z) :
    b.B (mvfderiv IN Q.ι z v) (Q.ι z) = 0 := (Q.tangent z _).mp ⟨v, rfl⟩

lemma quadric_injective (z : N) : Injective (mvfderiv IN Q.ι z) :=
  Q.embedding.isImmersion.mfderiv_injective (by simp) z

lemma quadric_ext {z : N} {u w : A}
    (hn : b.B u (Q.ι z) = b.B w (Q.ι z))
    (ht : ∀ v, b.B u (mvfderiv IN Q.ι z v) = b.B w (mvfderiv IN Q.ι z v)) :
    u = w := by
  apply sub_eq_zero.mp
  apply b.perp_nondeg Q.sign (Q.unit z)
  · simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, hn, sub_self]
  · intro v hv
    obtain ⟨a, rfl⟩ := (Q.tangent z v).mpr hv
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, ht, sub_self]

def quadricPush (X : ∀ z : N, TangentSpace IN z) (z : N) : A := mvfderiv IN Q.ι z (X z)

lemma quadricPush_sm {X : ∀ z : N, TangentSpace IN z} (hX : CMDiff ∞ (T% X)) :
    ContMDiff IN 𝓘(ℝ, A) ∞ (quadricPush Q X) :=
  fun z => ((quadric_smooth Q z).contMDiffAt_mvfderiv_apply (p := TotalSpace.mk' EN z (X z))
    (m := ∞) (by simp)).comp z (hX z)

lemma quadric_normal_part {Y : ∀ z : N, TangentSpace IN z} (hY : CMDiff ∞ (T% Y))
    {z : N} (v : TangentSpace IN z) :
    b.B (mvfderiv IN (quadricPush Q Y) z v) (Q.ι z) = -g z (Y z) v := by
  have he : (fun r => b.B (quadricPush Q Y r) (Q.ι r)) = fun _ => (0 : ℝ) :=
    funext fun _ => quadric_orthogonal Q _ _
  have h := b.deriv_pair ((quadricPush_sm Q hY).mdifferentiable (by simp) z)
    ((quadric_smooth Q).mdifferentiable (by simp) z) v
  rw [he, mvfderiv_const] at h
  have ht : b.B (quadricPush Q Y z) (mvfderiv IN Q.ι z v) = g z (Y z) v := Q.isometry z _ _
  rw [ht] at h
  exact eq_neg_of_add_eq_zero_left h.symm

end

private def quadricErr (z : N) (X Y Z : ∀ x : N, TangentSpace IN x) : ℝ :=
  b.B (mvfderiv IN (quadricPush Q Y) z (X z)) (quadricPush Q Z z) -
    g z (g.leviCivitaConnection Y z (X z)) (Z z)

section
omit [T2Space N] [FiniteDimensional ℝ A]

private lemma quadricErr_skew (z : N) {X Y Z : ∀ x : N, TangentSpace IN x}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    quadricErr Q z X Y Z + quadricErr Q z X Z Y = 0 := by
  have he : (fun r => b.B (quadricPush Q Y r) (quadricPush Q Z r)) = fun r => g r (Y r) (Z r) :=
    funext fun _ => Q.isometry _ _ _
  have hd := b.deriv_pair ((quadricPush_sm Q hY).mdifferentiable (by simp) z)
    ((quadricPush_sm Q hZ).mdifferentiable (by simp) z) (X z)
  rw [he, g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
    (hY.mdifferentiable (by simp) z) (hZ.mdifferentiable (by simp) z) (X z),
    g.apply_comm z (Y z), b.symm (quadricPush Q Y z)] at hd
  unfold quadricErr
  linarith

private lemma quadricErr_symm (z : N) {X Y Z : ∀ x : N, TangentSpace IN x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    quadricErr Q z X Y Z = quadricErr Q z Y X Z := by
  have : IsManifold IN (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
  have he := mvfderiv_mlieBracket (quadric_smooth Q z) (by simp)
    (hX.mdifferentiable (by simp) z) (hY.mdifferentiable (by simp) z)
  have ht := g.leviCivitaConnection.torsion_eq_zero_iff.mp
    g.isLeviCivitaConnection_leviCivitaConnection.torsion
    (hX.mdifferentiable (by simp) z) (hY.mdifferentiable (by simp) z)
  have h := Q.isometry z (mlieBracket IN X Y z) (Z z)
  rw [he, ← ht] at h
  simp only [map_sub, FunLike.coe_sub, Pi.sub_apply] at h
  unfold quadricErr quadricPush
  linarith

private lemma quadric_tangential_part (z : N) {X Y Z : ∀ x : N, TangentSpace IN x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    b.B (mvfderiv IN (quadricPush Q Y) z (X z)) (quadricPush Q Z z) =
      g z (g.leviCivitaConnection Y z (X z)) (Z z) := by
  suffices quadricErr Q z X Y Z = 0 from sub_eq_zero.mp this
  linarith [quadricErr_symm Q (Z := Z) z hX hY, quadricErr_symm Q (Z := X) z hY hZ,
    quadricErr_symm Q (Z := Y) z hZ hX, quadricErr_skew Q (X := X) z hY hZ,
    quadricErr_skew Q (X := Y) z hZ hX, quadricErr_skew Q (X := Z) z hX hY]

end

omit [FiniteDimensional ℝ A] in
lemma quadric_gauss_field {Y : ∀ z : N, TangentSpace IN z} (hY : CMDiff ∞ (T% Y))
    {z : N} (v : TangentSpace IN z) :
    mvfderiv IN (quadricPush Q Y) z v =
      mvfderiv IN Q.ι z (g.leviCivitaConnection Y z v) - (τ * g z (Y z) v) • Q.ι z := by
  apply quadric_ext Q (z := z)
  · simp only [map_sub, map_smul, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, quadric_normal_part Q hY, quadric_orthogonal Q, Q.unit]
    linear_combination g z (Y z) v * Q.sign
  · intro w
    simp only [map_sub, map_smul, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Q.isometry, b.symm (Q.ι z), quadric_orthogonal Q, mul_zero, sub_zero]
    obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq IN EN ∞ v
    obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq IN EN ∞ w
    exact quadric_tangential_part Q z hX hY hZ

section
omit [FiniteDimensional ℝ A]

private lemma quadric_d2_tangent {Y Z : ∀ z : N, TangentSpace IN z}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    {z : N} (v w : TangentSpace IN z) :
    b.B (mvfderiv IN (fun q => mvfderiv IN (quadricPush Q Z) q (Y q)) z v)
      (mvfderiv IN Q.ι z w) =
        g z (g.leviCivitaConnection (fun q => g.leviCivitaConnection Z q (Y q)) z v) w -
          τ * g z (Z z) (Y z) * g z v w := by
  have := nondegLCContMDiff g
  let C := fun q => g.leviCivitaConnection Z q (Y q)
  have hc : CMDiff ∞ (T% C) :=
    g.leviCivitaConnection.contMDiff_apply (n := ∞) hY (by simpa using hZ)
  let a := fun q => τ * g q (Z q) (Y q)
  have ha : MDifferentiableAt IN 𝓘(ℝ) a z :=
    (contMDiff_const.mul (nondeg_contMDiff_apply g hZ hY) : ContMDiff IN 𝓘(ℝ) ∞ a).mdifferentiable
      (by simp) z
  have hh := (quadric_smooth Q).mdifferentiable (by simp) z
  have he : (fun q => mvfderiv IN (quadricPush Q Z) q (Y q)) = fun q => quadricPush Q C q - a q • Q.ι q :=
    funext fun _ => quadric_gauss_field Q hZ _
  have hs : MDifferentiableAt IN 𝓘(ℝ, A) (fun q => a q • Q.ι q) z := ha.smul hh
  rw [he, mvfderiv_fun_sub ((quadricPush_sm Q hc).mdifferentiable (by simp) z) hs,
    mvfderiv_fun_smul ha hh]
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.smulRight_apply, quadric_gauss_field Q hc, map_sub, map_smul,
    map_add, smul_eq_mul, Q.isometry, b.symm (Q.ι z), quadric_orthogonal Q, mul_zero, sub_zero, add_zero]
  rfl

include Q in
/-- Any unit quadric `b(z, z) = τ` (`τ² = 1`) has constant sectional curvature `τ`. -/
theorem quadric_hasConstSectCurv : HasConstSectCurv g τ := by
  intro z u v w a
  have := nondegLCContMDiff g
  have : IsManifold IN (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq IN EN ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq IN EN ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq IN EN ∞ w
  have he := mvfderiv_mlieBracket (quadricPush_sm Q hZ z) (by simp)
    (hX.mdifferentiable (by simp) z) (hY.mdifferentiable (by simp) z)
  have h := congrArg (fun r => b.B r (mvfderiv IN Q.ι z a)) he
  rw [map_sub, FunLike.coe_sub, Pi.sub_apply, quadric_d2_tangent Q hY hZ, quadric_d2_tangent Q hX hZ,
    quadric_gauss_field Q hZ, map_sub, FunLike.coe_sub, Pi.sub_apply, Q.isometry, map_smul,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, b.symm (Q.ι z), quadric_orthogonal Q, mul_zero, sub_zero,
    g.apply_comm z (Z z) (Y z), g.apply_comm z (Z z) (X z)] at h
  unfold nondegRm
  rw [g.leviCivitaConnection.curvatureTensor_apply z hX hY hZ, curvatureOperator_apply]
  simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The Gauss formula for an arbitrary vector field along a map into the quadric `Q`. -/
theorem quadric_gauss {x : M → N} {p : M} (hx : ContMDiffAt I IN ∞ x p)
    {Y : ∀ q : M, TangentSpace IN (x q)}
    (hY : ContMDiffAt I IN.tangent ∞ (fun q => TotalSpace.mk' EN (x q) (Y q)) p)
    (v : TangentSpace I p) :
    mvfderiv I (fun q => mvfderiv IN Q.ι (x q) (Y q)) p v =
      mvfderiv IN Q.ι (x p) (g.leviCivitaConnection.alongMap I x Y p v) -
        (τ * g (x p) (Y p) (mfderiv I IN x p v)) • Q.ι (x p) := by
  let F := fun q => mvfderiv IN Q.ι (x q) (Y q)
  have hF : MDifferentiableAt I 𝓘(ℝ, A) F p :=
    (((quadric_smooth Q (x p)).contMDiffAt_mvfderiv_apply (p := TotalSpace.mk' EN (x p) (Y p))
      (m := ∞) (by simp)).comp p hY).mdifferentiableAt (by simp)
  have hdx := hx.mdifferentiableAt (by simp)
  have hi := (quadric_smooth Q).mdifferentiable (by simp) (x p)
  apply quadric_ext Q (z := x p)
  · have he : (fun q => b.B (F q) ((Q.ι ∘ x) q)) = fun _ => (0 : ℝ) :=
      funext fun _ => quadric_orthogonal Q _ _
    have hd := b.deriv_pair hF (hi.comp p hdx) v
    rw [he, mvfderiv_const, mvfderiv_comp_apply p hi hdx] at hd
    simp only [F, Function.comp_apply, FunLike.coe_zero, Pi.zero_apply, Q.isometry] at hd
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Q.unit, quadric_orthogonal Q]
    linear_combination g (x p) (Y p) (mfderiv I IN x p v) * Q.sign - hd
  · intro w
    obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq IN EN ∞ w
    have he : (fun q => b.B (F q) ((quadricPush Q W ∘ x) q)) = fun q => g (x q) (Y q) (W (x q)) :=
      funext fun _ => Q.isometry _ _ _
    have hw := (quadricPush_sm Q hW).mdifferentiable (by simp) (x p)
    have hd := b.deriv_pair hF (hw.comp p hdx) v
    have hW' := hW.mdifferentiable (by simp) (x p)
    have hW'' : MDifferentiableAt I IN.tangent (fun q => TotalSpace.mk' EN (x q) (W (x q))) p := hW'.comp p hdx
    rw [he, nondeg_mvfderiv_alongMap g hdx (hY.mdifferentiableAt (by simp)) hW'' v,
      g.leviCivitaConnection.alongMap_pullback x hdx hW', ContinuousLinearMap.comp_apply,
      mvfderiv_comp_apply p hw hdx, quadric_gauss_field Q hW] at hd
    simp only [F, Function.comp_apply, quadricPush, map_sub, map_smul, smul_eq_mul, Q.isometry,
      quadric_orthogonal Q, mul_zero, sub_zero] at hd
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Q.isometry, b.symm (Q.ι (x p)), quadric_orthogonal Q, mul_zero, sub_zero]
    exact (add_right_cancel hd).symm

end

end QuadricGauss

/-- Existence of the smooth unit sphere `S^{n+1} = {z ∈ ℝ^{n+2} | ‖z‖² = 1}` with round metric `gS`
of constant sectional curvature `1` and its standard isometric embedding `Quadric`. -/
theorem exists_unitSphere (n : ℕ) :
    ∃ (_ : ChartedSpace (Fin (n + 1) → ℝ) {z : Fin (n + 2) → ℝ // (euclidForm (n + 2)).B z z = 1})
      (_ : IsManifold 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ {z : Fin (n + 2) → ℝ // (euclidForm (n + 2)).B z z = 1})
      (gS : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin (n + 1) → ℝ))
        (M := {z : Fin (n + 2) → ℝ // (euclidForm (n + 2)).B z z = 1})),
      HasConstSectCurv gS 1 ∧ Nonempty (Quadric (euclidForm (n + 2)) 1 gS) := by
  obtain ⟨hCS, hMan, gS, ⟨Q⟩⟩ :=
    (euclidForm (n + 2)).exists_quadric (τ := 1) (by norm_num) (n := n + 1) (by simp)
  exact ⟨hCS, hMan, gS, quadric_hasConstSectCurv Q, ⟨Q⟩⟩

end UnitSphereGeometry

/-! ## 2. Dual Power Operator `F̃ = -f̃^{-p}` and Maximum-Eigenvalue Algebraic Inequalities -/

section DualCurvatureAlgebra

variable {n : ℕ}

private lemma posDef_symm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) : Aᵀ = A := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq

/-- Dual expanding curvature operator `F̃(κ̃) = -f̃(κ̃)^{-p}` for BIS1 Eq. (6.1) (`0 < p < ∞`). -/
def dualPowerOp (f : PosOneHomCurvatureFn n) (p : ℝ) : OperatorCurvatureFn n (posCone n) :=
  powerOp (dualCurvFn f) (-p)

lemma dualPowerOp_bilinVal (f : PosOneHomCurvatureFn n) {p : ℝ} (hp : 0 < p)
    (g h : Matrix (Fin n) (Fin n) ℝ) :
    (dualPowerOp f p).bilinVal g h = -(((dualCurvFn f).op.bilinVal g h) ^ (-p)) := by
  unfold dualPowerOp
  rw [powerOp_bilinVal, realSgn_neg_of_neg (neg_lt_zero.mpr hp)]
  ring

lemma dualPowerOp_neg (f : PosOneHomCurvatureFn n) {p : ℝ} (hp : 0 < p)
    {g h : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef) :
    (dualPowerOp f p).bilinVal g h < 0 := by
  rw [dualPowerOp_bilinVal f hp]
  have hf_pos : 0 < (dualCurvFn f).op.bilinVal g h := posOneHom_bilinVal_pos (dualCurvFn f) hg hh
  have hr_pos : 0 < ((dualCurvFn f).op.bilinVal g h) ^ (-p) := Real.rpow_pos_of_pos hf_pos (-p)
  linarith

lemma dualPowerOp_mono (f : PosOneHomCurvatureFn n) {p : ℝ} (hp : 0 < p) :
    ∀ κ ∈ posCone n, ∀ i : Fin n, 0 < fderiv ℝ (dualPowerOp f p).Φ κ (Pi.single i 1) :=
  powerOp_mono (dualCurvFn f) (neg_ne_zero.mpr hp.ne')

/-- Concavity of `F̃ = -f̃^{-p}` for convex `f` and `p > 0`: `F̃^{kl,rs} Y_{kl} Y_{rs} ≤ 0`. -/
theorem dualPowerOp_Fhess_nonpos (f : PosOneHomCurvatureFn n)
    (hconv : ConvexOn ℝ (posCone n) f.Φ) {p : ℝ} (hp : 0 < p)
    {g h Y : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef) (hY : Yᵀ = Y) :
    Fhess (dualPowerOp f p) g h Y Y ≤ 0 := by
  unfold dualPowerOp
  rw [eq_5_5_second (dualCurvFn f) (neg_ne_zero.mpr hp.ne') hg hh hY]
  have hconc : ConcaveOn ℝ (posCone n) (dualCurvFn f).op.Φ := by
    refine ⟨convex_posCone n, fun x hx y hy a b ha hb hab => ?_⟩
    rw [(dualCurvFn f).op_eq hx, (dualCurvFn f).op_eq hy,
      (dualCurvFn f).op_eq (convex_posCone n hx hy ha hb hab)]
    exact (dualCurv_concave f hconv).2 hx hy ha hb hab
  have hhess_np : Fhess (dualCurvFn f).op g h Y Y ≤ 0 :=
    Fhess_nonpos_of_concaveOn (dualCurvFn f).op hconc hg hh hY
  have hf_pos : 0 < (dualCurvFn f).op.bilinVal g h := posOneHom_bilinVal_pos (dualCurvFn f) hg hh
  have habs : |-p| = p := by rw [abs_neg, abs_of_pos hp]
  rw [habs]
  have ht1 : (-p - 1) * p * ((dualCurvFn f).op.bilinVal g h) ^ (-p - 2) *
      (∑ i, ∑ j, Fup (dualCurvFn f).op g h i j * Y i j) ^ 2 ≤ 0 := by
    have hrest : 0 ≤ p * ((dualCurvFn f).op.bilinVal g h) ^ (-p - 2) *
        (∑ i, ∑ j, Fup (dualCurvFn f).op g h i j * Y i j) ^ 2 := by positivity
    have heq : (-p - 1) * p * ((dualCurvFn f).op.bilinVal g h) ^ (-p - 2) *
        (∑ i, ∑ j, Fup (dualCurvFn f).op g h i j * Y i j) ^ 2 =
        (p * ((dualCurvFn f).op.bilinVal g h) ^ (-p - 2) *
          (∑ i, ∑ j, Fup (dualCurvFn f).op g h i j * Y i j) ^ 2) * (-p - 1) := by ring
    rw [heq]; exact mul_nonpos_of_nonneg_of_nonpos hrest (by linarith)
  have ht2 : p * ((dualCurvFn f).op.bilinVal g h) ^ (-p - 1) *
      Fhess (dualCurvFn f).op g h Y Y ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hhess_np
  linarith

/-- Polar duality of curvature speeds: `F̃(h g⁻¹ h, h) = -F(g, h)`. -/
theorem dualPowerOp_dual_bilinVal (f : PosOneHomCurvatureFn n) {p : ℝ} (hp : 0 < p)
    {g h : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef) :
    (dualPowerOp f p).bilinVal (h * g⁻¹ * h) h = -((powerOp f p).bilinVal g h) := by
  obtain ⟨P, Q, κ, hκ, hQP, hPQ, hPgP, hPhP, hW⟩ := exists_simultaneous_diagonalization hg hh
  have hg_eq : g = Qᵀ * Q := by
    calc g = (P * Q)ᵀ * g * (P * Q) := by rw [hPQ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      _ = Qᵀ * (Pᵀ * g * P) * Q := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Qᵀ * Q := by rw [hPgP, Matrix.mul_one]
  have hh_eq : h = Qᵀ * Matrix.diagonal κ * Q := by
    calc h = (P * Q)ᵀ * h * (P * Q) := by rw [hPQ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      _ = Qᵀ * (Pᵀ * h * P) * Q := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Qᵀ * Matrix.diagonal κ * Q := by rw [hPhP]
  have hg_inv : g⁻¹ = P * Pᵀ := by
    apply Matrix.inv_eq_right_inv
    rw [hg_eq]
    calc Qᵀ * Q * (P * Pᵀ) = Qᵀ * (Q * P) * Pᵀ := by simp only [Matrix.mul_assoc]
      _ = (P * Q)ᵀ := by rw [hQP, Matrix.mul_one, Matrix.transpose_mul]
      _ = 1 := by rw [hPQ, Matrix.transpose_one]
  have hPQt : Pᵀ * Qᵀ = 1 := by rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one]
  have hQPt : Qᵀ * Pᵀ = 1 := by rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]
  have hg_dual : h * g⁻¹ * h = Qᵀ * Matrix.diagonal (fun i => κ i ^ 2) * Q := by
    rw [hh_eq, hg_inv]
    calc Qᵀ * Matrix.diagonal κ * Q * (P * Pᵀ) * (Qᵀ * Matrix.diagonal κ * Q)
        = Qᵀ * Matrix.diagonal κ * (Q * P) * (Pᵀ * Qᵀ) * Matrix.diagonal κ * Q := by simp only [Matrix.mul_assoc]
      _ = Qᵀ * (Matrix.diagonal κ * Matrix.diagonal κ) * Q := by
          rw [hQP, hPQt, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Qᵀ * Matrix.diagonal (fun i => κ i ^ 2) * Q := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; ext i j; simp [Matrix.diagonal_apply, sq]
  have hg_dual_inv : (h * g⁻¹ * h)⁻¹ = P * Matrix.diagonal (fun i => (κ i)⁻¹ ^ 2) * Pᵀ := by
    apply Matrix.inv_eq_right_inv
    rw [hg_dual]
    calc Qᵀ * Matrix.diagonal (fun i => κ i ^ 2) * Q * (P * Matrix.diagonal (fun i => (κ i)⁻¹ ^ 2) * Pᵀ)
        = Qᵀ * (Matrix.diagonal (fun i => κ i ^ 2) * (Q * P) * Matrix.diagonal (fun i => (κ i)⁻¹ ^ 2)) * Pᵀ := by
          simp only [Matrix.mul_assoc]
      _ = Qᵀ * 1 * Pᵀ := by
          rw [hQP, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          have h1 : Matrix.diagonal (fun i => κ i ^ 2 * (κ i)⁻¹ ^ 2) = 1 := by
            ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
            split_ifs with hij
            · subst hij; have := (hκ i).ne'; field_simp [this]
            · rfl
          rw [h1]
      _ = 1 := by rw [Matrix.mul_one, hQPt]
  have hW_dual : (h * g⁻¹ * h)⁻¹ * h = P * Matrix.diagonal (fun i => (κ i)⁻¹) * Q := by
    rw [hg_dual_inv, hh_eq]
    calc P * Matrix.diagonal (fun i => (κ i)⁻¹ ^ 2) * Pᵀ * (Qᵀ * Matrix.diagonal κ * Q)
        = P * (Matrix.diagonal (fun i => (κ i)⁻¹ ^ 2) * (Pᵀ * Qᵀ) * Matrix.diagonal κ) * Q := by
          simp only [Matrix.mul_assoc]
      _ = P * Matrix.diagonal (fun i => (κ i)⁻¹) * Q := by
          rw [hPQt, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j; simp only [Matrix.diagonal_apply]
          split_ifs with hij
          · subst hij; have := (hκ i).ne'; field_simp [this]
          · rfl
  have hκ_inv : (fun i => (κ i)⁻¹) ∈ posCone n := fun i => inv_pos.mpr (hκ i)
  have hf_dual_val : (dualCurvFn f).op.bilinVal (h * g⁻¹ * h) h = (f.op.bilinVal g h)⁻¹ := by
    unfold OperatorCurvatureFn.bilinVal
    rw [matSym_eq_self (posDef_symm hh), hW_dual, hW,
      (dualCurvFn f).op.val_conj P Q _ hQP hPQ, (dualCurvFn f).op.val_diagonal,
      f.op.val_conj P Q _ hQP hPQ, f.op.val_diagonal,
      (dualCurvFn f).op_eq hκ_inv, f.op_eq hκ]
    simp only [dualCurvFn, dualCurv, inv_inv]
  rw [dualPowerOp_bilinVal f hp, powerOp_bilinVal, realSgn_pos_of_pos hp, one_mul, hf_dual_val]
  have hf_pos : 0 < f.op.bilinVal g h := posOneHom_bilinVal_pos f hg hh
  rw [Real.inv_rpow hf_pos.le, Real.rpow_neg hf_pos.le, inv_inv]

/-- **Makowski–Scheuer [22, Lemma 4.7] zero-order inequality** (for the dual flow `F < 0` on `S^{n+1}`):
At the maximum generalized eigenvalue `μ` of `(g, h)`,
`(F^{kl}(h²)_{kl} - tr(Ḟ)) μ - (F + F^{kl} h_{kl}) μ² + (F + F^{kl} h_{kl}) + 2 F μ² ≤ F (μ² + 1) < 0`. -/
theorem dual_max_eigen_zero_order_neg (F : OperatorCurvatureFn n (posCone n))
    (hmono : ∀ κ ∈ posCone n, ∀ i : Fin n, 0 < fderiv ℝ F.Φ κ (Pi.single i 1))
    {g h : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef)
    (hF_neg : F.bilinVal g h < 0) {μ : ℝ} (hμ_pos : 0 < μ)
    (hμ_max : ∀ w : Fin n → ℝ, dotProduct w (h.mulVec w) ≤ μ * dotProduct w (g.mulVec w)) :
    ((∑ k, ∑ l, Fup F g h k l * (h * g⁻¹ * h) k l) - trFdot F g h) * μ -
      (F.bilinVal g h + ∑ k, ∑ l, Fup F g h k l * h k l) * μ ^ 2 +
      (F.bilinVal g h + ∑ k, ∑ l, Fup F g h k l * h k l) +
      2 * F.bilinVal g h * μ ^ 2 ≤ F.bilinVal g h * (μ ^ 2 + 1) := by
  obtain ⟨P, Q, κ, hκ, hQP, hPQ, hPgP, hPhP, hW⟩ := exists_simultaneous_diagonalization hg hh
  let f' : Fin n → ℝ := fun a => fderiv ℝ F.Φ κ (Pi.single a 1)
  have hf'_pos : ∀ a, 0 < f' a := fun a => hmono κ hκ a
  have hκ_le : ∀ a, κ a ≤ μ := fun a => by
    let e : Fin n → ℝ := Pi.single a 1
    have htest := hμ_max (P.mulVec e)
    have h1 : dotProduct (P.mulVec e) (h.mulVec (P.mulVec e)) = κ a := by
      have : dotProduct (P.mulVec e) (h.mulVec (P.mulVec e)) = dotProduct e ((Pᵀ * h * P).mulVec e) := by
        symm
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [this, hPhP]; simp [e, dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Pi.single_apply]
    have h2 : dotProduct (P.mulVec e) (g.mulVec (P.mulVec e)) = 1 := by
      have : dotProduct (P.mulVec e) (g.mulVec (P.mulVec e)) = dotProduct e ((Pᵀ * g * P).mulVec e) := by
        symm
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [this, hPgP]; simp [e, dotProduct, Pi.single_apply]
    rw [h1, h2, mul_one] at htest; exact htest
  have hg_inv : g⁻¹ = P * Pᵀ := by
    apply Matrix.inv_eq_left_inv
    calc P * Pᵀ * g = P * (Pᵀ * g * P) * Q := by simp only [Matrix.mul_assoc, hPQ, Matrix.mul_one]
      _ = 1 := by rw [hPgP, Matrix.mul_one, hPQ]
  have hFup_eq : Fup F g h = P * Matrix.diagonal f' * Pᵀ := by
    unfold Fup
    rw [matSym_eq_self (posDef_symm hh), hW, F.gradOp_conj P Q _ hQP hPQ, F.gradOp_diagonal hκ, hg_inv]
    calc P * Matrix.diagonal f' * Q * (P * Pᵀ) = P * Matrix.diagonal f' * (Q * P) * Pᵀ := by simp only [Matrix.mul_assoc]
      _ = P * Matrix.diagonal f' * Pᵀ := by rw [hQP, Matrix.mul_one]
  have hg_eq : g = Qᵀ * Q := by
    calc g = (P * Q)ᵀ * g * (P * Q) := by rw [hPQ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      _ = Qᵀ * (Pᵀ * g * P) * Q := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Qᵀ * Q := by rw [hPgP, Matrix.mul_one]
  have hh_eq : h = Qᵀ * Matrix.diagonal κ * Q := by
    calc h = (P * Q)ᵀ * h * (P * Q) := by rw [hPQ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      _ = Qᵀ * (Pᵀ * h * P) * Q := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Qᵀ * Matrix.diagonal κ * Q := by rw [hPhP]
  have hPQt : Pᵀ * Qᵀ = 1 := by rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one]
  have htr_sum : ∀ B : Matrix (Fin n) (Fin n) ℝ, Bᵀ = B →
      ∑ k, ∑ l, Fup F g h k l * B k l = (Fup F g h * B).trace := fun B hB => by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have := congrFun (congrFun hB k) l; simpa [Matrix.transpose_apply] using congrArg (Fup F g h k l * ·) this.symm
  have htrF_eq : trFdot F g h = ∑ a, f' a := by
    unfold trFdot; rw [hFup_eq, hg_eq]
    calc (Qᵀ * Q * (P * Matrix.diagonal f' * Pᵀ)).trace
        = (Qᵀ * ((Q * P) * Matrix.diagonal f') * Pᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (Pᵀ * (Qᵀ * Matrix.diagonal f')).trace := by rw [hQP, Matrix.one_mul]; exact Matrix.trace_mul_comm _ Pᵀ
      _ = (Matrix.diagonal f').trace := by rw [← Matrix.mul_assoc, hPQt, Matrix.one_mul]
      _ = ∑ a, f' a := Matrix.trace_diagonal f'
  have hFh_eq : ∑ k, ∑ l, Fup F g h k l * h k l = ∑ a, f' a * κ a := by
    rw [htr_sum h (posDef_symm hh), hFup_eq, hh_eq]
    calc (P * Matrix.diagonal f' * Pᵀ * (Qᵀ * Matrix.diagonal κ * Q)).trace
        = (P * (Matrix.diagonal f' * (Pᵀ * Qᵀ) * Matrix.diagonal κ) * Q).trace := by simp only [Matrix.mul_assoc]
      _ = (Q * (P * (Matrix.diagonal f' * Matrix.diagonal κ))).trace := by
          rw [hPQt, Matrix.mul_one]; exact Matrix.trace_mul_comm _ Q
      _ = (Matrix.diagonal f' * Matrix.diagonal κ).trace := by rw [← Matrix.mul_assoc, hQP, Matrix.one_mul]
      _ = ∑ a, f' a * κ a := by rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  have hh2_sym : (h * g⁻¹ * h)ᵀ = h * g⁻¹ * h := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, posDef_symm hh,
      posDef_symm hg, Matrix.mul_assoc]
  have hFh2_eq : ∑ k, ∑ l, Fup F g h k l * (h * g⁻¹ * h) k l = ∑ a, f' a * κ a ^ 2 := by
    rw [htr_sum _ hh2_sym, hFup_eq, hh_eq, hg_inv]
    calc (P * Matrix.diagonal f' * Pᵀ * (Qᵀ * Matrix.diagonal κ * Q * (P * Pᵀ) * (Qᵀ * Matrix.diagonal κ * Q))).trace
        = (P * (Matrix.diagonal f' * (Pᵀ * Qᵀ) * Matrix.diagonal κ * (Q * P) * (Pᵀ * Qᵀ) * Matrix.diagonal κ) * Q).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Q * (P * (Matrix.diagonal f' * Matrix.diagonal κ * Matrix.diagonal κ))).trace := by
          rw [hPQt, hQP, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]; exact Matrix.trace_mul_comm _ Q
      _ = (Matrix.diagonal f' * Matrix.diagonal κ * Matrix.diagonal κ).trace := by
          rw [← Matrix.mul_assoc, hQP, Matrix.one_mul]
      _ = ∑ a, f' a * κ a ^ 2 := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
          refine Finset.sum_congr rfl fun a _ => by ring
  have hbd1 : ∑ a, f' a * κ a ^ 2 ≤ μ * ∑ a, f' a * κ a := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (hκ_le a) (mul_pos (hf'_pos a) (hκ a)).le
    linarith [show f' a * κ a ^ 2 = f' a * κ a * κ a by ring, show μ * (f' a * κ a) = f' a * κ a * μ by ring]
  have hbd2 : ∑ a, f' a * κ a ≤ μ * ∑ a, f' a := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (hκ_le a) (hf'_pos a).le
    linarith [show μ * f' a = f' a * μ by ring]
  have h1_mul := mul_le_mul_of_nonneg_right hbd1 hμ_pos.le
  rw [htrF_eq, hFh_eq, hFh2_eq]
  have _ := hF_neg
  linarith

/-- **Dualized zero-order inequality in original coordinates** (for `lemma_2_7` with `c = 1`, `F > 0`):
At the maximum generalized eigenvalue `μ = κ_min⁻¹` of `(g⁻¹, h⁻¹)`,
`-(F^{rs}(h²)_{rs}) μ + (F^{kl} h_{kl} + F) - ((F + F^{kl} h_{kl}) μ² - tr(Ḟ) μ) - 2 F ≤ -F (μ² + 1)`. -/
theorem orig_max_inv_eigen_zero_order_neg (F : OperatorCurvatureFn n (posCone n))
    (hmono : ∀ κ ∈ posCone n, ∀ i : Fin n, 0 < fderiv ℝ F.Φ κ (Pi.single i 1))
    {g h : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef)
    {μ : ℝ} (hμ_pos : 0 < μ)
    (hμ_max : ∀ w : Fin n → ℝ, dotProduct w (h⁻¹.mulVec w) ≤ μ * dotProduct w (g⁻¹.mulVec w)) :
    -(∑ r, ∑ s, Fup F g h r s * (h * g⁻¹ * h) r s) * μ +
      ((∑ k, ∑ l, Fup F g h k l * h k l) + F.bilinVal g h) -
      ((F.bilinVal g h + ∑ k, ∑ l, Fup F g h k l * h k l) * μ ^ 2 - trFdot F g h * μ) -
      2 * F.bilinVal g h ≤ -F.bilinVal g h * (μ ^ 2 + 1) := by
  obtain ⟨P, Q, κ, hκ, hQP, hPQ, hPgP, hPhP, hW⟩ := exists_simultaneous_diagonalization hg hh
  let f' : Fin n → ℝ := fun a => fderiv ℝ F.Φ κ (Pi.single a 1)
  have hf'_pos : ∀ a, 0 < f' a := fun a => hmono κ hκ a
  have hg_inv : g⁻¹ = P * Pᵀ := by
    apply Matrix.inv_eq_left_inv
    calc P * Pᵀ * g = P * (Pᵀ * g * P) * Q := by simp only [Matrix.mul_assoc, hPQ, Matrix.mul_one]
      _ = 1 := by rw [hPgP, Matrix.mul_one, hPQ]
  have hh_inv : h⁻¹ = P * Matrix.diagonal (fun a => (κ a)⁻¹) * Pᵀ := by
    apply Matrix.inv_eq_left_inv
    calc P * Matrix.diagonal (fun a => (κ a)⁻¹) * Pᵀ * h
        = P * (Matrix.diagonal (fun a => (κ a)⁻¹) * (Pᵀ * h * P)) * Q := by
          simp only [Matrix.mul_assoc, hPQ, Matrix.mul_one]
      _ = P * 1 * Q := by
          rw [hPhP, Matrix.diagonal_mul_diagonal]
          have h1 : Matrix.diagonal (fun a => (κ a)⁻¹ * κ a) = 1 := by
            ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
            split_ifs with hij
            · subst hij; exact inv_mul_cancel₀ (hκ i).ne'
            · rfl
          rw [h1]
      _ = 1 := by rw [Matrix.mul_one, hPQ]
  have hQPt : Qᵀ * Pᵀ = 1 := by rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]
  have hPQt : Pᵀ * Qᵀ = 1 := by rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one]
  have hinv_le : ∀ a, (κ a)⁻¹ ≤ μ := fun a => by
    let e : Fin n → ℝ := Pi.single a 1
    have htest := hμ_max (Qᵀ.mulVec e)
    have hPQe : Pᵀ.mulVec (Qᵀ.mulVec e) = e := by
      rw [Matrix.mulVec_mulVec, hPQt, Matrix.one_mulVec]
    have h1 : dotProduct (Qᵀ.mulVec e) (h⁻¹.mulVec (Qᵀ.mulVec e)) = (κ a)⁻¹ := by
      rw [hh_inv, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPQe]
      simp [e, dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Pi.single_apply]
    have h2 : dotProduct (Qᵀ.mulVec e) (g⁻¹.mulVec (Qᵀ.mulVec e)) = 1 := by
      rw [hg_inv, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPQe]
      simp [e, dotProduct, Pi.single_apply]
    rw [h1, h2, mul_one] at htest; exact htest
  have h1_le_μκ : ∀ a, 1 ≤ μ * κ a := fun a => by
    have := mul_le_mul_of_nonneg_right (hinv_le a) (hκ a).le
    rwa [inv_mul_cancel₀ (hκ a).ne'] at this
  have hFup_eq : Fup F g h = P * Matrix.diagonal f' * Pᵀ := by
    unfold Fup
    rw [matSym_eq_self (posDef_symm hh), hW, F.gradOp_conj P Q _ hQP hPQ, F.gradOp_diagonal hκ, hg_inv]
    calc P * Matrix.diagonal f' * Q * (P * Pᵀ) = P * Matrix.diagonal f' * (Q * P) * Pᵀ := by simp only [Matrix.mul_assoc]
      _ = P * Matrix.diagonal f' * Pᵀ := by rw [hQP, Matrix.mul_one]
  have hg_eq : g = Qᵀ * Q := by
    calc g = (P * Q)ᵀ * g * (P * Q) := by rw [hPQ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      _ = Qᵀ * (Pᵀ * g * P) * Q := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Qᵀ * Q := by rw [hPgP, Matrix.mul_one]
  have hh_eq : h = Qᵀ * Matrix.diagonal κ * Q := by
    calc h = (P * Q)ᵀ * h * (P * Q) := by rw [hPQ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      _ = Qᵀ * (Pᵀ * h * P) * Q := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Qᵀ * Matrix.diagonal κ * Q := by rw [hPhP]
  have htr_sum : ∀ B : Matrix (Fin n) (Fin n) ℝ, Bᵀ = B →
      ∑ k, ∑ l, Fup F g h k l * B k l = (Fup F g h * B).trace := fun B hB => by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have := congrFun (congrFun hB k) l; simpa [Matrix.transpose_apply] using congrArg (Fup F g h k l * ·) this.symm
  have htrF_eq : trFdot F g h = ∑ a, f' a := by
    unfold trFdot; rw [hFup_eq, hg_eq]
    calc (Qᵀ * Q * (P * Matrix.diagonal f' * Pᵀ)).trace
        = (Qᵀ * ((Q * P) * Matrix.diagonal f') * Pᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (Pᵀ * (Qᵀ * Matrix.diagonal f')).trace := by rw [hQP, Matrix.one_mul]; exact Matrix.trace_mul_comm _ Pᵀ
      _ = (Matrix.diagonal f').trace := by rw [← Matrix.mul_assoc, hPQt, Matrix.one_mul]
      _ = ∑ a, f' a := Matrix.trace_diagonal f'
  have hFh_eq : ∑ k, ∑ l, Fup F g h k l * h k l = ∑ a, f' a * κ a := by
    rw [htr_sum h (posDef_symm hh), hFup_eq, hh_eq]
    calc (P * Matrix.diagonal f' * Pᵀ * (Qᵀ * Matrix.diagonal κ * Q)).trace
        = (P * (Matrix.diagonal f' * (Pᵀ * Qᵀ) * Matrix.diagonal κ) * Q).trace := by simp only [Matrix.mul_assoc]
      _ = (Q * (P * (Matrix.diagonal f' * Matrix.diagonal κ))).trace := by
          rw [hPQt, Matrix.mul_one]; exact Matrix.trace_mul_comm _ Q
      _ = (Matrix.diagonal f' * Matrix.diagonal κ).trace := by rw [← Matrix.mul_assoc, hQP, Matrix.one_mul]
      _ = ∑ a, f' a * κ a := by rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  have hh2_sym : (h * g⁻¹ * h)ᵀ = h * g⁻¹ * h := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, posDef_symm hh,
      posDef_symm hg, Matrix.mul_assoc]
  have hFh2_eq : ∑ r, ∑ s, Fup F g h r s * (h * g⁻¹ * h) r s = ∑ a, f' a * κ a ^ 2 := by
    rw [htr_sum _ hh2_sym, hFup_eq, hh_eq, hg_inv]
    calc (P * Matrix.diagonal f' * Pᵀ * (Qᵀ * Matrix.diagonal κ * Q * (P * Pᵀ) * (Qᵀ * Matrix.diagonal κ * Q))).trace
        = (P * (Matrix.diagonal f' * (Pᵀ * Qᵀ) * Matrix.diagonal κ * (Q * P) * (Pᵀ * Qᵀ) * Matrix.diagonal κ) * Q).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Q * (P * (Matrix.diagonal f' * Matrix.diagonal κ * Matrix.diagonal κ))).trace := by
          rw [hPQt, hQP, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]; exact Matrix.trace_mul_comm _ Q
      _ = (Matrix.diagonal f' * Matrix.diagonal κ * Matrix.diagonal κ).trace := by
          rw [← Matrix.mul_assoc, hQP, Matrix.one_mul]
      _ = ∑ a, f' a * κ a ^ 2 := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
          refine Finset.sum_congr rfl fun a _ => by ring
  have hbd1 : ∑ a, f' a * κ a ≤ (∑ a, f' a * κ a ^ 2) * μ := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun a _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (h1_le_μκ a) (mul_pos (hf'_pos a) (hκ a)).le
    linarith [show f' a * κ a * 1 = f' a * κ a by ring,
      show f' a * κ a * (μ * κ a) = f' a * κ a ^ 2 * μ by ring]
  have hbd2 : ∑ a, f' a ≤ μ * ∑ a, f' a * κ a := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (h1_le_μκ a) (hf'_pos a).le
    linarith [show f' a * 1 = f' a by ring, show f' a * (μ * κ a) = μ * (f' a * κ a) by ring]
  have h2_mul := mul_le_mul_of_nonneg_right hbd2 hμ_pos.le
  rw [htrF_eq, hFh_eq, hFh2_eq]
  linarith

/-- Nonnegativity of the quadratic gradient form in `lemma_2_7` for convex `f` and ANY `0 < p < ∞`:
`0 ≤ ∑ k l p' m, (2 h⁻¹_{lm} F^{kp'} + F^{kl,p'm}) Y_{kl} Y_{p'm}`. -/
theorem orig_grad_term_nonneg (f : PosOneHomCurvatureFn n)
    (hconv : ConvexOn ℝ (posCone n) f.Φ) {p : ℝ} (hp : 0 < p)
    {g h Y : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef) (hY : Yᵀ = Y) :
    0 ≤ ∑ k, ∑ l, ∑ p', ∑ m,
      (2 * h⁻¹ l m * Fup (powerOp f p) g h k p' + FhessComp (powerOp f p) g h k l p' m) *
        Y k l * Y p' m := by
  have hf_pos : 0 < f.op.bilinVal g h := posOneHom_bilinVal_pos f hg hh
  have hFup_eq : Fup (powerOp f p) g h = (p * (f.op.bilinVal g h) ^ (p - 1)) • Fup f.op g h := by
    rw [eq_5_5_first f hp.ne' hg hh, abs_of_pos hp]
  have hhess_sum : ∑ k, ∑ l, ∑ p', ∑ m, FhessComp (powerOp f p) g h k l p' m * Y k l * Y p' m =
      Fhess (powerOp f p) g h Y Y :=
    (Fhess_eq_sum (powerOp f p) hg hh hY hY).symm
  have hhess_id := eq_5_5_second f hp.ne' hg hh hY
  rw [abs_of_pos hp] at hhess_id
  have hconv_op : ConvexOn ℝ (posCone n) f.op.Φ := by
    refine ⟨convex_posCone n, fun x hx y hy a b ha hb hab => ?_⟩
    rw [f.op_eq hx, f.op_eq hy, f.op_eq (convex_posCone n hx hy ha hb hab)]
    exact hconv.2 hx hy ha hb hab
  have hf_nn : 0 ≤ Fhess f.op g h Y Y := Fhess_nonneg_of_convexOn f.op hconv_op hg hh hY
  have h14 := lemma_14_sep f hg hh hY
  have hquad1 : ∑ k, ∑ l, ∑ p', ∑ m, 2 * h⁻¹ l m * Fup (powerOp f p) g h k p' * Y k l * Y p' m =
      2 * (p * (f.op.bilinVal g h) ^ (p - 1)) *
        ∑ k, ∑ l, ∑ p', ∑ m, Fup f.op g h k p' * h⁻¹ l m * Y k l * Y p' m := by
    rw [hFup_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p' _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by
      simp only [Matrix.smul_apply, smul_eq_mul]; ring
  have hsplit : ∑ k, ∑ l, ∑ p', ∑ m,
        (2 * h⁻¹ l m * Fup (powerOp f p) g h k p' + FhessComp (powerOp f p) g h k l p' m) * Y k l * Y p' m =
      (∑ k, ∑ l, ∑ p', ∑ m, 2 * h⁻¹ l m * Fup (powerOp f p) g h k p' * Y k l * Y p' m) +
      (∑ k, ∑ l, ∑ p', ∑ m, FhessComp (powerOp f p) g h k l p' m * Y k l * Y p' m) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun m _ => by ring
  rw [hsplit, hquad1, hhess_sum, hhess_id]
  have hmul14 := mul_le_mul_of_nonneg_left h14 (show 0 ≤ 2 * (p * (f.op.bilinVal g h) ^ (p - 1)) by positivity)
  have hpow : (f.op.bilinVal g h) ^ (p - 1) * (f.op.bilinVal g h)⁻¹ = (f.op.bilinVal g h) ^ (p - 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hf_pos]; congr 1; ring
  have hcomb : 2 * (p * (f.op.bilinVal g h) ^ (p - 1)) *
        ((f.op.bilinVal g h)⁻¹ * (∑ i, ∑ j, Fup f.op g h i j * Y i j) ^ 2) +
      (p - 1) * p * (f.op.bilinVal g h) ^ (p - 2) * (∑ i, ∑ j, Fup f.op g h i j * Y i j) ^ 2 =
      p * (p + 1) * (f.op.bilinVal g h) ^ (p - 2) * (∑ i, ∑ j, Fup f.op g h i j * Y i j) ^ 2 := by
    calc 2 * (p * (f.op.bilinVal g h) ^ (p - 1)) *
          ((f.op.bilinVal g h)⁻¹ * (∑ i, ∑ j, Fup f.op g h i j * Y i j) ^ 2) +
          (p - 1) * p * (f.op.bilinVal g h) ^ (p - 2) * (∑ i, ∑ j, Fup f.op g h i j * Y i j) ^ 2
        = 2 * p * ((f.op.bilinVal g h) ^ (p - 1) * (f.op.bilinVal g h)⁻¹) *
            (∑ i, ∑ j, Fup f.op g h i j * Y i j) ^ 2 +
          (p - 1) * p * (f.op.bilinVal g h) ^ (p - 2) * (∑ i, ∑ j, Fup f.op g h i j * Y i j) ^ 2 := by ring
      _ = _ := by rw [hpow]; ring
  have hterm1_nn : 0 ≤ p * (p + 1) * (f.op.bilinVal g h) ^ (p - 2) *
      (∑ i, ∑ j, Fup f.op g h i j * Y i j) ^ 2 := by positivity
  have hterm2_nn : 0 ≤ p * (f.op.bilinVal g h) ^ (p - 1) * Fhess f.op g h Y Y :=
    mul_nonneg (by positivity) hf_nn
  linarith

end DualCurvatureAlgebra

/-! ## 3. Continuous Basis-Independent Maximum Principal Curvature `maxRayleigh` -/

section MaxRayleigh

variable {n : ℕ}

/-- Maximum Rayleigh quotient `max_{v ≠ 0} (vᵀ B v) / (vᵀ A v)` for positive-definite `A` and
symmetric `B`. Equals the largest generalized eigenvalue of `(A, B)`. -/
def maxRayleigh (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup ((fun v : Fin n → ℝ => dotProduct v (B.mulVec v) / dotProduct v (A.mulVec v)) ''
    Metric.sphere (0 : Fin n → ℝ) 1)

private lemma sphere_nonempty (hn : 1 ≤ n) : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty :=
  ⟨Pi.single ⟨0, by omega⟩ 1, by simp [Pi.norm_single]⟩

private lemma quad_scale (M : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (v : Fin n → ℝ) :
    dotProduct (r • v) (M.mulVec (r • v)) = r ^ 2 * dotProduct v (M.mulVec v) := by
  simp only [dotProduct, Matrix.mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma rayleigh_scale (A B : Matrix (Fin n) (Fin n) ℝ) {r : ℝ} (hr : r ≠ 0) (v : Fin n → ℝ) :
    dotProduct (r • v) (B.mulVec (r • v)) / dotProduct (r • v) (A.mulVec (r • v)) =
      dotProduct v (B.mulVec v) / dotProduct v (A.mulVec v) := by
  rw [quad_scale B, quad_scale A, mul_div_mul_left _ _ (pow_ne_zero 2 hr)]

private lemma continuousOn_rayleigh {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ContinuousOn (fun v : Fin n → ℝ => dotProduct v (B.mulVec v) / dotProduct v (A.mulVec v))
      (Metric.sphere (0 : Fin n → ℝ) 1) := by
  have hnum : Continuous (fun v : Fin n → ℝ => dotProduct v (B.mulVec v)) := by
    unfold dotProduct Matrix.mulVec; fun_prop
  have hden : Continuous (fun v : Fin n → ℝ => dotProduct v (A.mulVec v)) := by
    unfold dotProduct Matrix.mulVec; fun_prop
  refine hnum.continuousOn.div hden.continuousOn fun v hv => ?_
  have hv_ne : v ≠ 0 := by intro h0; simp [h0] at hv
  exact (by simpa [star_trivial] using hA.dotProduct_mulVec_pos hv_ne : (0 : ℝ) < _).ne'

lemma maxRayleigh_le {A : Matrix (Fin n) (Fin n) ℝ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) {v : Fin n → ℝ} (hv : v ≠ 0) :
    dotProduct v (B.mulVec v) / dotProduct v (A.mulVec v) ≤ maxRayleigh A B := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : Fin n → ℝ := ‖v‖⁻¹ • v
  have hu : u ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
  have hbdd : BddAbove ((fun x : Fin n → ℝ => dotProduct x (B.mulVec x) / dotProduct x (A.mulVec x)) ''
      Metric.sphere (0 : Fin n → ℝ) 1) :=
    ((isCompact_sphere (0 : Fin n → ℝ) 1).image_of_continuousOn (continuousOn_rayleigh hA)).bddAbove
  have hsc := rayleigh_scale A B (inv_ne_zero hv_pos.ne') v
  rw [← hsc]
  exact le_csSup hbdd ⟨u, hu, rfl⟩

lemma maxRayleigh_quad_le {A : Matrix (Fin n) (Fin n) ℝ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) (v : Fin n → ℝ) :
    dotProduct v (B.mulVec v) ≤ maxRayleigh A B * dotProduct v (A.mulVec v) := by
  by_cases hv : v = 0
  · simp [hv]
  · have hpos : 0 < dotProduct v (A.mulVec v) := by
      simpa [star_trivial] using hA.dotProduct_mulVec_pos hv
    exact (div_le_iff₀ hpos).mp (maxRayleigh_le B hA hv)

lemma exists_maxRayleigh_vec (hn : 1 ≤ n) {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : Bᵀ = B) :
    ∃ v : Fin n → ℝ,
      dotProduct v (A.mulVec v) = 1 ∧
      dotProduct v (B.mulVec v) = maxRayleigh A B ∧
      B.mulVec v = (maxRayleigh A B) • A.mulVec v := by
  obtain ⟨u, huS, hu_max⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMaxOn
    (sphere_nonempty hn) (continuousOn_rayleigh hA)
  have hu_ne : u ≠ 0 := by intro h0; simp [h0] at huS
  have hAu_pos : 0 < dotProduct u (A.mulVec u) := by
    simpa [star_trivial] using hA.dotProduct_mulVec_pos hu_ne
  let c : ℝ := (Real.sqrt (dotProduct u (A.mulVec u)))⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hAu_pos).ne'
  let v : Fin n → ℝ := c • u
  have hv_A : dotProduct v (A.mulVec v) = 1 := by
    rw [quad_scale A c u]
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt hAu_pos.le, inv_mul_cancel₀ hAu_pos.ne']
  have hμ_eq : dotProduct v (B.mulVec v) = maxRayleigh A B := by
    have h1 : dotProduct v (B.mulVec v) / dotProduct v (A.mulVec v) =
        dotProduct u (B.mulVec u) / dotProduct u (A.mulVec u) := rayleigh_scale A B hc_ne u
    rw [hv_A, div_one] at h1
    have hle : maxRayleigh A B ≤ dotProduct u (B.mulVec u) / dotProduct u (A.mulVec u) := by
      refine csSup_le ((sphere_nonempty hn).image _) ?_
      rintro _ ⟨w, hw, rfl⟩; exact hu_max hw
    have hge : dotProduct u (B.mulVec u) / dotProduct u (A.mulVec u) ≤ maxRayleigh A B :=
      maxRayleigh_le B hA hu_ne
    linarith
  have heig : B.mulVec v = (maxRayleigh A B) • A.mulVec v := by
    set μ := maxRayleigh A B
    have hAs : Aᵀ = A := posDef_symm hA
    ext i
    let w : Fin n → ℝ := Pi.single i 1
    -- For all `t ∈ ℝ`, `(v + t • w)ᵀ (μ A - B) (v + t • w) ≥ 0` with `0` at `t = 0`:
    have hquad_nn : ∀ t : ℝ, 0 ≤ 2 * t * (μ * dotProduct w (A.mulVec v) - dotProduct w (B.mulVec v)) +
        t ^ 2 * (μ * dotProduct w (A.mulVec w) - dotProduct w (B.mulVec w)) := fun t => by
      have hle := maxRayleigh_quad_le B hA (v + t • w)
      have hexp : ∀ M : Matrix (Fin n) (Fin n) ℝ, Mᵀ = M →
          dotProduct (v + t • w) (M.mulVec (v + t • w)) =
            dotProduct v (M.mulVec v) + 2 * t * dotProduct w (M.mulVec v) +
              t ^ 2 * dotProduct w (M.mulVec w) := fun M hMs => by
        have hsym_wv : dotProduct v (M.mulVec w) = dotProduct w (M.mulVec v) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMs, dotProduct_comm]
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
          dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym_wv]
        ring
      rw [hexp B hB, hexp A hAs, hv_A, hμ_eq] at hle
      linarith
    have hlin_zero : μ * dotProduct w (A.mulVec v) - dotProduct w (B.mulVec v) = 0 := by
      set a := μ * dotProduct w (A.mulVec v) - dotProduct w (B.mulVec v)
      set b := μ * dotProduct w (A.mulVec w) - dotProduct w (B.mulVec w)
      by_contra ha
      have h1 : ∀ t : ℝ, 0 ≤ 2 * t * a + t ^ 2 * b := hquad_nn
      -- Choose `t = -a / (|b| + 1)`: then `2 t a + t² b = -a² / (|b| + 1) * (2 - b / (|b| + 1)) < 0`:
      let d : ℝ := |b| + 1
      have hd_pos : 0 < d := by positivity
      have hbt := h1 (-a / d)
      have halg : 2 * (-a / d) * a + (-a / d) ^ 2 * b = -(a ^ 2 * (2 * d - b)) / d ^ 2 := by
        field_simp [hd_pos.ne']; ring
      rw [halg] at hbt
      have h2db : 0 < 2 * d - b := by
        have : b ≤ |b| := le_abs_self b
        linarith
      have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
      have hneg : -(a ^ 2 * (2 * d - b)) / d ^ 2 < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos ha2 h2db)) (sq_pos_of_pos hd_pos)
      linarith
    simp only [w, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at hlin_zero ⊢
    linarith
  exact ⟨v, hv_A, hμ_eq, heig⟩

lemma maxRayleigh_pos (hn : 1 ≤ n) {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) : 0 < maxRayleigh A B := by
  obtain ⟨v, hvA, hvB, _⟩ := exists_maxRayleigh_vec hn hA (posDef_symm hB)
  have hv_ne : v ≠ 0 := by intro h0; simp [h0] at hvA
  rw [← hvB]; simpa [star_trivial] using hB.dotProduct_mulVec_pos hv_ne

lemma maxRayleigh_conj (hn : 1 ≤ n) {P A B : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsUnit P.det) (hA : A.PosDef) (hB : Bᵀ = B) :
    maxRayleigh (Pᵀ * A * P) (Pᵀ * B * P) = maxRayleigh A B := by
  have hA' : (Pᵀ * A * P).PosDef := posDef_conj hP hA
  have hB' : (Pᵀ * B * P)ᵀ = Pᵀ * B * P := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hB, Matrix.mul_assoc]
  have hdot : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
      dotProduct v ((Pᵀ * M * P).mulVec v) = dotProduct (P.mulVec v) (M.mulVec (P.mulVec v)) := fun M v => by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  apply le_antisymm
  · obtain ⟨v, hvA, hvB, _⟩ := exists_maxRayleigh_vec hn hA' hB'
    have hv_ne : v ≠ 0 := by intro h0; simp [h0] at hvA
    have hPv_ne : P.mulVec v ≠ 0 := by
      intro h0; apply hv_ne
      have := congrArg P⁻¹.mulVec h0
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    have hle := maxRayleigh_le B hA hPv_ne
    rw [← hdot B v, ← hdot A v, hvA, hvB, div_one] at hle
    exact hle
  · obtain ⟨v, hvA, hvB, _⟩ := exists_maxRayleigh_vec hn hA hB
    have hv_ne : v ≠ 0 := by intro h0; simp [h0] at hvA
    let w : Fin n → ℝ := P⁻¹.mulVec v
    have hPw : P.mulVec w = v := by
      dsimp only [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP, Matrix.one_mulVec]
    have hw_ne : w ≠ 0 := by intro h0; apply hv_ne; rw [← hPw, h0, Matrix.mulVec_zero]
    have hle := maxRayleigh_le (Pᵀ * B * P) hA' hw_ne
    rw [hdot B w, hdot A w, hPw, hvA, hvB, div_one] at hle
    exact hle

/-- Polar equivalence of maximum principal curvatures: `maxRayleigh (h g⁻¹ h) h = maxRayleigh g⁻¹ h⁻¹`. -/
lemma maxRayleigh_dual_eq_inv (hn : 1 ≤ n) {g h : Matrix (Fin n) (Fin n) ℝ}
    (hg : g.PosDef) (hh : h.PosDef) :
    maxRayleigh (h * g⁻¹ * h) h = maxRayleigh g⁻¹ h⁻¹ := by
  have hh_u : IsUnit h.det := isUnit_iff_ne_zero.mpr hh.det_pos.ne'
  have hg_u : IsUnit g.det := isUnit_iff_ne_zero.mpr hg.det_pos.ne'
  have hginv_pd : g⁻¹.PosDef := by
    have heq : g⁻¹ = (g⁻¹)ᵀ * g * g⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, posDef_symm hg, Matrix.nonsing_inv_mul g hg_u, Matrix.one_mul]
    rw [heq]; exact posDef_conj (by rw [Matrix.det_nonsing_inv]; exact hg_u.ringInverse) hg
  have hhinv_sym : (h⁻¹)ᵀ = h⁻¹ := by rw [Matrix.transpose_nonsing_inv, posDef_symm hh]
  have h1 : hᵀ * g⁻¹ * h = h * g⁻¹ * h := by rw [posDef_symm hh]
  have h2 : hᵀ * h⁻¹ * h = h := by rw [posDef_symm hh, Matrix.mul_nonsing_inv h hh_u, Matrix.one_mul]
  have hstep := maxRayleigh_conj hn hh_u hginv_pd hhinv_sym
  rwa [h1, h2] at hstep

/-- Lower bound on `h` from an upper bound on `maxRayleigh g⁻¹ h⁻¹`:
`(maxRayleigh g⁻¹ h⁻¹)⁻¹ * g(v, v) ≤ h(v, v)` for all `v`. -/
lemma quad_lower_bound_of_maxRayleigh_inv (hn : 1 ≤ n) {g h : Matrix (Fin n) (Fin n) ℝ}
    (hg : g.PosDef) (hh : h.PosDef) (v : Fin n → ℝ) :
    (maxRayleigh g⁻¹ h⁻¹)⁻¹ * dotProduct v (g.mulVec v) ≤ dotProduct v (h.mulVec v) := by
  obtain ⟨P, Q, κ, hκ, hQP, hPQ, hPgP, hPhP, _⟩ := exists_simultaneous_diagonalization hg hh
  have hginv_pd : g⁻¹.PosDef := by
    have hg_u : IsUnit g.det := isUnit_iff_ne_zero.mpr hg.det_pos.ne'
    have heq : g⁻¹ = (g⁻¹)ᵀ * g * g⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, posDef_symm hg, Matrix.nonsing_inv_mul g hg_u, Matrix.one_mul]
    rw [heq]; exact posDef_conj (by rw [Matrix.det_nonsing_inv]; exact hg_u.ringInverse) hg
  have hhinv_pd : h⁻¹.PosDef := by
    have hh_u : IsUnit h.det := isUnit_iff_ne_zero.mpr hh.det_pos.ne'
    have heq : h⁻¹ = (h⁻¹)ᵀ * h * h⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, posDef_symm hh, Matrix.nonsing_inv_mul h hh_u, Matrix.one_mul]
    rw [heq]; exact posDef_conj (by rw [Matrix.det_nonsing_inv]; exact hh_u.ringInverse) hh
  have hμ_pos : 0 < maxRayleigh g⁻¹ h⁻¹ := maxRayleigh_pos hn hginv_pd hhinv_pd
  have hg_inv : g⁻¹ = P * Pᵀ := by
    apply Matrix.inv_eq_left_inv
    calc P * Pᵀ * g = P * (Pᵀ * g * P) * Q := by simp only [Matrix.mul_assoc, hPQ, Matrix.mul_one]
      _ = 1 := by rw [hPgP, Matrix.mul_one, hPQ]
  have hh_inv : h⁻¹ = P * Matrix.diagonal (fun a => (κ a)⁻¹) * Pᵀ := by
    apply Matrix.inv_eq_left_inv
    calc P * Matrix.diagonal (fun a => (κ a)⁻¹) * Pᵀ * h
        = P * (Matrix.diagonal (fun a => (κ a)⁻¹) * (Pᵀ * h * P)) * Q := by
          simp only [Matrix.mul_assoc, hPQ, Matrix.mul_one]
      _ = P * 1 * Q := by
          rw [hPhP, Matrix.diagonal_mul_diagonal]
          have h1 : Matrix.diagonal (fun a => (κ a)⁻¹ * κ a) = 1 := by
            ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
            split_ifs with hij
            · subst hij; exact inv_mul_cancel₀ (hκ i).ne'
            · rfl
          rw [h1]
      _ = 1 := by rw [Matrix.mul_one, hPQ]
  have hPQt : Pᵀ * Qᵀ = 1 := by rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one]
  have hκ_ge : ∀ a, (maxRayleigh g⁻¹ h⁻¹)⁻¹ ≤ κ a := fun a => by
    let e : Fin n → ℝ := Pi.single a 1
    have hle := maxRayleigh_quad_le h⁻¹ hginv_pd (Qᵀ.mulVec e)
    have hPQe : Pᵀ.mulVec (Qᵀ.mulVec e) = e := by
      rw [Matrix.mulVec_mulVec, hPQt, Matrix.one_mulVec]
    have h1 : dotProduct (Qᵀ.mulVec e) (h⁻¹.mulVec (Qᵀ.mulVec e)) = (κ a)⁻¹ := by
      rw [hh_inv, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPQe]
      simp [e, dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Pi.single_apply]
    have h2 : dotProduct (Qᵀ.mulVec e) (g⁻¹.mulVec (Qᵀ.mulVec e)) = 1 := by
      rw [hg_inv, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPQe]
      simp [e, dotProduct, Pi.single_apply]
    rw [h1, h2, mul_one] at hle
    exact (inv_le_iff_one_le_mul₀' hμ_pos).mpr (by
      have := mul_le_mul_of_nonneg_right hle (hκ a).le
      rwa [inv_mul_cancel₀ (hκ a).ne'] at this)
  let z : Fin n → ℝ := Q.mulVec v
  have hg_eq : g = Qᵀ * Q := by
    calc g = (P * Q)ᵀ * g * (P * Q) := by rw [hPQ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      _ = Qᵀ * (Pᵀ * g * P) * Q := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Qᵀ * Q := by rw [hPgP, Matrix.mul_one]
  have hh_eq : h = Qᵀ * Matrix.diagonal κ * Q := by
    calc h = (P * Q)ᵀ * h * (P * Q) := by rw [hPQ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      _ = Qᵀ * (Pᵀ * h * P) * Q := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Qᵀ * Matrix.diagonal κ * Q := by rw [hPhP]
  have hgv : dotProduct v (g.mulVec v) = ∑ a, z a ^ 2 := by
    rw [hg_eq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose]
    simp [z, dotProduct, sq]
  have hhv : dotProduct v (h.mulVec v) = ∑ a, κ a * z a ^ 2 := by
    rw [hh_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    simp only [z, dotProduct, Matrix.mulVec, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hgv, hhv, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hκ_ge a) (sq_nonneg _)

/-- Continuity of `(A, B) ↦ maxRayleigh A B` at any `(A₀, B₀)` with `A₀.PosDef`. -/
lemma continuousAt_maxRayleigh (hn : 1 ≤ n) {A₀ B₀ : Matrix (Fin n) (Fin n) ℝ} (hA₀ : A₀.PosDef) :
    ContinuousAt (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ => maxRayleigh p.1 p.2) (A₀, B₀) := by
  let S : Set (Fin n → ℝ) := Metric.sphere (0 : Fin n → ℝ) 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  have hS_ne : S.Nonempty := sphere_nonempty hn
  -- Uniform lower bound `m > 0` for `uᵀ A₀ u` and upper bound `M_B ≥ 0` for `|uᵀ B₀ u|` on `S`:
  have hcontA₀ : Continuous (fun u : Fin n → ℝ => dotProduct u (A₀.mulVec u)) := by
    unfold dotProduct Matrix.mulVec; fun_prop
  have hcontB₀ : Continuous (fun u : Fin n → ℝ => |dotProduct u (B₀.mulVec u)|) := by
    unfold dotProduct Matrix.mulVec; fun_prop
  obtain ⟨uA, huA, hminA⟩ := hS_comp.exists_isMinOn hS_ne hcontA₀.continuousOn
  obtain ⟨uB, _, hmaxB⟩ := hS_comp.exists_isMaxOn hS_ne hcontB₀.continuousOn
  have huA_ne : uA ≠ 0 := by intro h0; simp [S, h0] at huA
  set m : ℝ := dotProduct uA (A₀.mulVec uA)
  have hm_pos : 0 < m := by simpa [m, star_trivial] using hA₀.dotProduct_mulVec_pos huA_ne
  set M_B : ℝ := |dotProduct uB (B₀.mulVec uB)|
  have hMB_nn : 0 ≤ M_B := abs_nonneg _
  rw [Metric.continuousAt_iff]
  intro ε hε
  -- Bound the Rayleigh difference on `S` uniformly whenever `max_{i,j} |A_ij - A₀_ij|` and `|B_ij - B₀_ij|` are `< δ`:
  let C : ℝ := (n : ℝ) ^ 2 + 1
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := min (m / (2 * C)) (ε * m ^ 2 / (4 * C * (m + M_B + 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hquad_diff : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ), u ∈ S →
      (∀ i j, |M i j| < δ) → |dotProduct u (M.mulVec u)| ≤ C * δ := fun M u hu hM => by
    have hcoord : ∀ i, |u i| ≤ 1 := fun i => by
      calc |u i| = ‖u i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖u‖ := norm_le_pi_norm u i
        _ = 1 := by simpa [S] using hu
    have heq : dotProduct u (M.mulVec u) = ∑ i, ∑ j, u i * M i j * u j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    calc |∑ i, ∑ j, u i * M i j * u j|
        ≤ ∑ i, |∑ j, u i * M i j * u j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |u i * M i j * u j| := Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, δ := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          have h1 := mul_le_mul (hcoord i) (hM i j).le (abs_nonneg _) zero_le_one
          have h2 := mul_le_mul h1 (hcoord j) (abs_nonneg _) (by positivity)
          linarith
      _ = (n : ℝ) ^ 2 * δ := by simp [sq]; ring
      _ ≤ C * δ := by dsimp only [C]; nlinarith
  -- Find an open neighborhood of `(A₀, B₀)` where all entries of `A - A₀` and `B - B₀` are `< δ`:
  have hopen : ∀ᶠ p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ in 𝓝 (A₀, B₀),
      (∀ i j, |(p.1 - A₀) i j| < δ) ∧ (∀ i j, |(p.2 - B₀) i j| < δ) := by
    have h1 : ∀ i j, ∀ᶠ p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ in 𝓝 (A₀, B₀),
        |(p.1 - A₀) i j| < δ := fun i j => by
      have hc : ContinuousAt (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
          |(p.1 - A₀) i j|) (A₀, B₀) :=
        (((continuous_apply j).comp ((continuous_apply i).comp
          (continuous_fst.sub continuous_const))).abs).continuousAt
      exact hc.eventually (gt_mem_nhds (by simpa using hδ_pos))
    have h2 : ∀ i j, ∀ᶠ p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ in 𝓝 (A₀, B₀),
        |(p.2 - B₀) i j| < δ := fun i j => by
      have hc : ContinuousAt (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
          |(p.2 - B₀) i j|) (A₀, B₀) :=
        (((continuous_apply j).comp ((continuous_apply i).comp
          (continuous_snd.sub continuous_const))).abs).continuousAt
      exact hc.eventually (gt_mem_nhds (by simpa using hδ_pos))
    exact (Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => h1 i j).and
      (Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => h2 i j)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hopen
  refine ⟨r, hr_pos, fun p hp => ?_⟩
  obtain ⟨hA_d, hB_d⟩ := hr_sub hp
  have hpointwise : ∀ u ∈ S,
      |dotProduct u (p.2.mulVec u) / dotProduct u (p.1.mulVec u) -
        dotProduct u (B₀.mulVec u) / dotProduct u (A₀.mulVec u)| ≤ ε / 2 := fun u hu => by
    have hAu₀ : m ≤ dotProduct u (A₀.mulVec u) := hminA hu
    have hBu₀ : |dotProduct u (B₀.mulVec u)| ≤ M_B := hmaxB hu
    have hdA : |dotProduct u (p.1.mulVec u) - dotProduct u (A₀.mulVec u)| ≤ C * δ := by
      have heq : dotProduct u (p.1.mulVec u) - dotProduct u (A₀.mulVec u) =
          dotProduct u ((p.1 - A₀).mulVec u) := by
        simp only [Matrix.sub_mulVec, dotProduct_sub]
      rw [heq]; exact hquad_diff (p.1 - A₀) u hu hA_d
    have hdB : |dotProduct u (p.2.mulVec u) - dotProduct u (B₀.mulVec u)| ≤ C * δ := by
      have heq : dotProduct u (p.2.mulVec u) - dotProduct u (B₀.mulVec u) =
          dotProduct u ((p.2 - B₀).mulVec u) := by
        simp only [Matrix.sub_mulVec, dotProduct_sub]
      rw [heq]; exact hquad_diff (p.2 - B₀) u hu hB_d
    have hCδ_le : C * δ ≤ m / 2 := by
      have h1 : δ ≤ m / (2 * C) := min_le_left _ _
      have := mul_le_mul_of_nonneg_left h1 hC_pos.le
      have heq : C * (m / (2 * C)) = m / 2 := by field_simp [hC_pos.ne']
      linarith
    have hAu : m / 2 ≤ dotProduct u (p.1.mulVec u) := by linarith [(abs_le.mp hdA).1]
    have hAu_pos : 0 < dotProduct u (p.1.mulVec u) := by linarith
    have hAu₀_pos : 0 < dotProduct u (A₀.mulVec u) := by linarith
    have hsplit : dotProduct u (p.2.mulVec u) / dotProduct u (p.1.mulVec u) -
        dotProduct u (B₀.mulVec u) / dotProduct u (A₀.mulVec u) =
        ((dotProduct u (p.2.mulVec u) - dotProduct u (B₀.mulVec u)) * dotProduct u (A₀.mulVec u) -
          dotProduct u (B₀.mulVec u) * (dotProduct u (p.1.mulVec u) - dotProduct u (A₀.mulVec u))) /
        (dotProduct u (p.1.mulVec u) * dotProduct u (A₀.mulVec u)) := by
      field_simp [hAu_pos.ne', hAu₀_pos.ne']; ring
    rw [hsplit, abs_div, abs_of_pos (mul_pos hAu_pos hAu₀_pos)]
    have htri : |(dotProduct u (p.2.mulVec u) - dotProduct u (B₀.mulVec u)) * dotProduct u (A₀.mulVec u) -
          dotProduct u (B₀.mulVec u) * (dotProduct u (p.1.mulVec u) - dotProduct u (A₀.mulVec u))| ≤
        C * δ * dotProduct u (A₀.mulVec u) + M_B * (C * δ) := by
      calc _ ≤ |(dotProduct u (p.2.mulVec u) - dotProduct u (B₀.mulVec u)) * dotProduct u (A₀.mulVec u)| +
              |dotProduct u (B₀.mulVec u) * (dotProduct u (p.1.mulVec u) - dotProduct u (A₀.mulVec u))| :=
            abs_sub _ _
        _ = |dotProduct u (p.2.mulVec u) - dotProduct u (B₀.mulVec u)| * dotProduct u (A₀.mulVec u) +
              |dotProduct u (B₀.mulVec u)| * |dotProduct u (p.1.mulVec u) - dotProduct u (A₀.mulVec u)| := by
            rw [abs_mul, abs_mul, abs_of_pos hAu₀_pos]
        _ ≤ C * δ * dotProduct u (A₀.mulVec u) + M_B * (C * δ) :=
            add_le_add (mul_le_mul_of_nonneg_right hdB hAu₀_pos.le)
              (mul_le_mul hBu₀ hdA (abs_nonneg _) hMB_nn)
    -- Bound `(C δ A₀ + M_B C δ) / (A A₀) = C δ / A + M_B C δ / (A A₀) ≤ 2 C δ / m + 2 M_B C δ / m²`:
    have hdiv_le : (C * δ * dotProduct u (A₀.mulVec u) + M_B * (C * δ)) /
          (dotProduct u (p.1.mulVec u) * dotProduct u (A₀.mulVec u)) ≤
        2 * C * δ * (m + M_B + 1) / m ^ 2 := by
      have h1 : C * δ * dotProduct u (A₀.mulVec u) / (dotProduct u (p.1.mulVec u) * dotProduct u (A₀.mulVec u)) =
          C * δ / dotProduct u (p.1.mulVec u) := by field_simp [hAu_pos.ne', hAu₀_pos.ne']
      have h2 : C * δ / dotProduct u (p.1.mulVec u) ≤ C * δ / (m / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hAu
      have h3 : M_B * (C * δ) / (dotProduct u (p.1.mulVec u) * dotProduct u (A₀.mulVec u)) ≤
          M_B * (C * δ) / (m / 2 * m) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul hAu hAu₀ (by positivity) hAu_pos.le)
      have hsum : C * δ / (m / 2) + M_B * (C * δ) / (m / 2 * m) = 2 * C * δ * (m + M_B) / m ^ 2 := by
        field_simp [hm_pos.ne']
      have hadd1 : 2 * C * δ * (m + M_B) / m ^ 2 ≤ 2 * C * δ * (m + M_B + 1) / m ^ 2 :=
        div_le_div_of_nonneg_right (by nlinarith [mul_pos hC_pos hδ_pos]) (sq_nonneg m)
      rw [add_div, h1]
      linarith
    have hδ2 : 2 * C * δ * (m + M_B + 1) / m ^ 2 ≤ ε / 2 := by
      have hle2 : δ ≤ ε * m ^ 2 / (4 * C * (m + M_B + 1)) := min_le_right _ _
      have hfac_nn : 0 ≤ 2 * C * (m + M_B + 1) / m ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hle2 hfac_nn
      have hsimp : 2 * C * (m + M_B + 1) / m ^ 2 * (ε * m ^ 2 / (4 * C * (m + M_B + 1))) = ε / 2 := by
        have hden : m + M_B + 1 ≠ 0 := by positivity
        field_simp [hC_pos.ne', hm_pos.ne', hden]; ring
      linarith [show 2 * C * δ * (m + M_B + 1) / m ^ 2 = 2 * C * (m + M_B + 1) / m ^ 2 * δ by ring]
    exact le_trans (div_le_div_of_nonneg_right htri (mul_pos hAu_pos hAu₀_pos).le) (le_trans hdiv_le hδ2)
  have hbdd₀ : BddAbove ((fun x : Fin n → ℝ => dotProduct x (B₀.mulVec x) / dotProduct x (A₀.mulVec x)) '' S) :=
    (hS_comp.image_of_continuousOn (continuousOn_rayleigh hA₀)).bddAbove
  have hbdd₁ : BddAbove ((fun x : Fin n → ℝ => dotProduct x (p.2.mulVec x) / dotProduct x (p.1.mulVec x)) '' S) := by
    refine ⟨maxRayleigh A₀ B₀ + ε / 2, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have h1 := (abs_le.mp (hpointwise u hu)).2
    have h2 : dotProduct u (B₀.mulVec u) / dotProduct u (A₀.mulVec u) ≤ maxRayleigh A₀ B₀ :=
      le_csSup hbdd₀ ⟨u, hu, rfl⟩
    linarith
  have hup : maxRayleigh p.1 p.2 ≤ maxRayleigh A₀ B₀ + ε / 2 := by
    refine csSup_le (hS_ne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have h1 := (abs_le.mp (hpointwise u hu)).2
    have h2 : dotProduct u (B₀.mulVec u) / dotProduct u (A₀.mulVec u) ≤ maxRayleigh A₀ B₀ :=
      le_csSup hbdd₀ ⟨u, hu, rfl⟩
    linarith
  have hlo : maxRayleigh A₀ B₀ ≤ maxRayleigh p.1 p.2 + ε / 2 := by
    refine csSup_le (hS_ne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have h1 := (abs_le.mp (hpointwise u hu)).1
    have h2 : dotProduct u (p.2.mulVec u) / dotProduct u (p.1.mulVec u) ≤ maxRayleigh p.1 p.2 :=
      le_csSup hbdd₁ ⟨u, hu, rfl⟩
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end MaxRayleigh

/-! ## 4. Explicit Quadratic Test Vector/Covector Fields & Parabolic Evolution -/

section TestFields

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {n : ℕ} {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)} {c : ℝ}

/-- Explicit smooth time-independent quadratic field `V^i(u) = v₀^i + A_{ia} (u_a - u₀_a) +
(1/2) B_{iab} (u_a - u₀_a)(u_b - u₀_b)`. -/
def quadField (u₀ v₀ : Fin n → ℝ) (A : Fin n → Fin n → ℝ) (B : Fin n → Fin n → Fin n → ℝ)
    (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  v₀ i + (∑ a : Fin n, A i a * (u a - u₀ a)) +
    (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n, B i a b * (u a - u₀ a) * (u b - u₀ b)

lemma quadField_self (u₀ v₀ : Fin n → ℝ) (A : Fin n → Fin n → ℝ) (B : Fin n → Fin n → Fin n → ℝ)
    (i : Fin n) : quadField u₀ v₀ A B u₀ i = v₀ i := by
  simp [quadField]

lemma contDiff_quadField_comp (u₀ v₀ : Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (B : Fin n → Fin n → Fin n → ℝ) (i : Fin n) :
    ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => quadField u₀ v₀ A B p.1 i) := by
  unfold quadField
  refine (contDiff_const.add (ContDiff.sum fun a _ =>
    contDiff_const.mul (((contDiff_apply ℝ (fun _ : Fin n => ℝ) a).comp contDiff_fst).sub contDiff_const))).add ?_
  refine contDiff_const.mul (ContDiff.sum fun a _ => ContDiff.sum fun b _ => ?_)
  exact (contDiff_const.mul
    (((contDiff_apply ℝ (fun _ : Fin n => ℝ) a).comp contDiff_fst).sub contDiff_const)).mul
    (((contDiff_apply ℝ (fun _ : Fin n => ℝ) b).comp contDiff_fst).sub contDiff_const)

lemma pt_quadField (u₀ v₀ : Fin n → ℝ) (A : Fin n → Fin n → ℝ) (B : Fin n → Fin n → Fin n → ℝ)
    (q : (Fin n → ℝ) × ℝ) (i : Fin n) :
    pt (fun p : (Fin n → ℝ) × ℝ => quadField u₀ v₀ A B p.1 i) q = 0 := by
  have hf : ContDiffAt ℝ ∞ (fun u : Fin n → ℝ => quadField u₀ v₀ A B u i) q.1 := by
    have h := (contDiff_quadField_comp u₀ v₀ A B i).contDiffAt (x := q)
    have h1 := h.comp q.1 (contDiffAt_id.prodMk (contDiffAt_const (c := q.2)))
    exact h1
  have hcomp := (hf.differentiableAt (by simp)).hasFDerivAt.comp q hasFDerivAt_fst
  unfold pt
  change fderiv ℝ ((fun u => quadField u₀ v₀ A B u i) ∘ Prod.fst) q (dirT n) = 0
  rw [hcomp.fderiv]
  simp [dirT]

lemma pd_quadField (u₀ v₀ : Fin n → ℝ) (A : Fin n → Fin n → ℝ) (B : Fin n → Fin n → Fin n → ℝ)
    (hB : ∀ i a b, B i a b = B i b a) (p : (Fin n → ℝ) × ℝ) (k i : Fin n) :
    pd k (fun r : (Fin n → ℝ) × ℝ => quadField u₀ v₀ A B r.1 i) p =
      A i k + ∑ b : Fin n, B i k b * (p.1 b - u₀ b) := by
  have hcoord : ∀ a : Fin n, pd k (fun r : (Fin n → ℝ) × ℝ => r.1 a - u₀ a) p =
      if a = k then 1 else 0 := fun a => by
    have hd1 : DifferentiableAt ℝ (fun r : (Fin n → ℝ) × ℝ => r.1 a) p :=
      ((differentiable_apply a).comp differentiable_fst).differentiableAt
    rw [pd_sub hd1 (differentiableAt_const _), pd_const, sub_zero]
    let L : ((Fin n → ℝ) × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) a).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ)
    change fderiv ℝ L p (dirS k) = _
    rw [L.fderiv]
    simp [L, dirS, Pi.single_apply]
  have hdiff_c : ∀ a : Fin n, DifferentiableAt ℝ (fun r : (Fin n → ℝ) × ℝ => r.1 a - u₀ a) p := fun a =>
    ((differentiable_apply a).comp differentiable_fst).differentiableAt.fun_sub (differentiableAt_const (u₀ a))
  have hlin : pd k (fun r : (Fin n → ℝ) × ℝ => ∑ a : Fin n, A i a * (r.1 a - u₀ a)) p = A i k := by
    rw [pd_sum _ fun a _ => (differentiableAt_const _).fun_mul (hdiff_c a)]
    have hterm : ∀ a, pd k (fun r : (Fin n → ℝ) × ℝ => A i a * (r.1 a - u₀ a)) p =
        if a = k then A i a else 0 := fun a => by
      rw [pd_const_mul _ (hdiff_c a), hcoord a]; split_ifs <;> ring
    simp_rw [hterm]; simp
  have hquad : pd k (fun r : (Fin n → ℝ) × ℝ =>
        ∑ a : Fin n, ∑ b : Fin n, B i a b * (r.1 a - u₀ a) * (r.1 b - u₀ b)) p =
      2 * ∑ b : Fin n, B i k b * (p.1 b - u₀ b) := by
    rw [pd_sum _ fun a _ => DifferentiableAt.fun_sum fun b _ =>
      ((differentiableAt_const _).fun_mul (hdiff_c a)).fun_mul (hdiff_c b)]
    have hinner : ∀ a, pd k (fun r : (Fin n → ℝ) × ℝ =>
          ∑ b : Fin n, B i a b * (r.1 a - u₀ a) * (r.1 b - u₀ b)) p =
        (if a = k then ∑ b, B i a b * (p.1 b - u₀ b) else 0) + B i a k * (p.1 a - u₀ a) := fun a => by
      rw [pd_sum _ fun b _ => ((differentiableAt_const _).fun_mul (hdiff_c a)).fun_mul (hdiff_c b)]
      have ht : ∀ b, pd k (fun r : (Fin n → ℝ) × ℝ => B i a b * (r.1 a - u₀ a) * (r.1 b - u₀ b)) p =
          (if a = k then B i a b * (p.1 b - u₀ b) else 0) +
          (if b = k then B i a b * (p.1 a - u₀ a) else 0) := fun b => by
        rw [pd_mul ((differentiableAt_const _).fun_mul (hdiff_c a)) (hdiff_c b),
          pd_const_mul _ (hdiff_c a), hcoord a, hcoord b]
        split_ifs <;> ring
      simp_rw [ht, Finset.sum_add_distrib]
      congr 1
      · split_ifs <;> simp
      · simp
    simp [hinner, Finset.sum_add_distrib]
    have hsym : ∑ a, B i a k * (p.1 a - u₀ a) = ∑ b, B i k b * (p.1 b - u₀ b) :=
      Finset.sum_congr rfl fun a _ => by rw [hB i a k]
    rw [hsym]; ring
  unfold quadField
  have hd_lin : DifferentiableAt ℝ (fun r : (Fin n → ℝ) × ℝ => ∑ a, A i a * (r.1 a - u₀ a)) p :=
    DifferentiableAt.fun_sum fun a _ => (differentiableAt_const _).fun_mul (hdiff_c a)
  have hd_q : DifferentiableAt ℝ (fun r : (Fin n → ℝ) × ℝ =>
      (1 / 2 : ℝ) * ∑ a, ∑ b, B i a b * (r.1 a - u₀ a) * (r.1 b - u₀ b)) p :=
    (differentiableAt_const _).fun_mul (DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
      ((differentiableAt_const _).fun_mul (hdiff_c a)).fun_mul (hdiff_c b))
  rw [pd_add ((differentiableAt_const _).fun_add hd_lin) hd_q,
    pd_add (differentiableAt_const _) hd_lin, pd_const, hlin,
    pd_const_mul (1 / 2 : ℝ) (DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
      ((differentiableAt_const _).fun_mul (hdiff_c a)).fun_mul (hdiff_c b)), hquad]
  ring

lemma pd_pd_quadField (u₀ v₀ : Fin n → ℝ) (A : Fin n → Fin n → ℝ) (B : Fin n → Fin n → Fin n → ℝ)
    (hB : ∀ i a b, B i a b = B i b a) (p : (Fin n → ℝ) × ℝ) (k l i : Fin n) :
    pd k (pd l (fun r : (Fin n → ℝ) × ℝ => quadField u₀ v₀ A B r.1 i)) p = B i l k := by
  have heq : pd l (fun r : (Fin n → ℝ) × ℝ => quadField u₀ v₀ A B r.1 i) =
      fun r => A i l + ∑ b : Fin n, B i l b * (r.1 b - u₀ b) :=
    funext fun r => pd_quadField u₀ v₀ A B hB r l i
  rw [heq]
  have hdiff_c : ∀ b : Fin n, DifferentiableAt ℝ (fun r : (Fin n → ℝ) × ℝ => r.1 b - u₀ b) p := fun b =>
    ((differentiable_apply b).comp differentiable_fst).differentiableAt.fun_sub (differentiableAt_const (u₀ b))
  have hcoord : ∀ b : Fin n, pd k (fun r : (Fin n → ℝ) × ℝ => r.1 b - u₀ b) p =
      if b = k then 1 else 0 := fun b => by
    have hd1 : DifferentiableAt ℝ (fun r : (Fin n → ℝ) × ℝ => r.1 b) p :=
      ((differentiable_apply b).comp differentiable_fst).differentiableAt
    rw [pd_sub hd1 (differentiableAt_const _), pd_const, sub_zero]
    let L : ((Fin n → ℝ) × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) b).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ)
    change fderiv ℝ L p (dirS k) = _
    rw [L.fderiv]
    simp [L, dirS, Pi.single_apply]
  rw [pd_add (differentiableAt_const _) (DifferentiableAt.fun_sum fun b _ => (differentiableAt_const _).fun_mul (hdiff_c b)),
    pd_const, zero_add, pd_sum _ fun b _ => (differentiableAt_const _).fun_mul (hdiff_c b)]
  have hterm : ∀ b, pd k (fun r : (Fin n → ℝ) × ℝ => B i l b * (r.1 b - u₀ b)) p =
      if b = k then B i l b else 0 := fun b => by
    rw [pd_const_mul _ (hdiff_c b), hcoord b]; split_ifs <;> ring
  simp_rw [hterm]; simp

/-- Quotient rule for `□(N / D)` at a point `q₀` where `D q₀ = 1`, `N q₀ = μ`, and `pd k D q₀ = 0`:
`pt (N / D) q₀ - C.box (N / D) q₀ = (pt N q₀ - C.box N q₀) - μ * (pt D q₀ - C.box D q₀)`. -/
lemma parabolic_quotient_at_crit (C : ChartFlow n gN c) {q₀ : (Fin n → ℝ) × ℝ}
    {N D : (Fin n → ℝ) × ℝ → ℝ} {μ : ℝ}
    (hN_sm : ContDiffAt ℝ 2 N q₀) (hD_sm : ContDiffAt ℝ 2 D q₀)
    (hN0 : N q₀ = μ) (hD0 : D q₀ = 1) (hdD0 : ∀ k : Fin n, pd k D q₀ = 0) :
    pt (fun p => N p / D p) q₀ - C.box (fun p => N p / D p) q₀ =
      (pt N q₀ - C.box N q₀) - μ * (pt D q₀ - C.box D q₀) := by
  have hD0_ne : D q₀ ≠ 0 := by rw [hD0]; norm_num
  have hN1 : DifferentiableAt ℝ N q₀ := hN_sm.differentiableAt (by norm_num)
  have hD1 : DifferentiableAt ℝ D q₀ := hD_sm.differentiableAt (by norm_num)
  have hpt_q : pt (fun p => N p / D p) q₀ = pt N q₀ - μ * pt D q₀ := by
    rw [pt_div hN1 hD1 hD0_ne, hN0, hD0]; ring
  have hpd_q : ∀ l : Fin n, pd l (fun p => N p / D p) q₀ = pd l N q₀ := fun l => by
    rw [pd_div hN1 hD1 hD0_ne, hN0, hD0, hdD0 l]; ring
  have hpd2_q : ∀ k l : Fin n, pd k (pd l (fun p => N p / D p)) q₀ =
      pd k (pd l N) q₀ - μ * pd k (pd l D) q₀ := fun k l => by
    have hD_ev : ∀ᶠ p in 𝓝 q₀, D p ≠ 0 := hD1.continuousAt.eventually (isOpen_ne.mem_nhds hD0_ne)
    have hN_ev : ∀ᶠ p in 𝓝 q₀, DifferentiableAt ℝ N p :=
      (hN_sm.eventually (by simp)).mono fun p hp => hp.differentiableAt (by norm_num)
    have hD_ev1 : ∀ᶠ p in 𝓝 q₀, DifferentiableAt ℝ D p :=
      (hD_sm.eventually (by simp)).mono fun p hp => hp.differentiableAt (by norm_num)
    have hev : pd l (fun p => N p / D p) =ᶠ[𝓝 q₀] fun p => (pd l N p * D p - N p * pd l D p) / D p ^ 2 := by
      filter_upwards [hD_ev, hN_ev, hD_ev1] with p hDp hNp hDp1
      exact pd_div hNp hDp1 hDp
    rw [pd_congr hev]
    have hpdN_diff : DifferentiableAt ℝ (pd l N) q₀ := by
      let ev : (((Fin n → ℝ) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (dirS l)
      exact ev.differentiableAt.comp q₀ ((hN_sm.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    have hpdD_diff : DifferentiableAt ℝ (pd l D) q₀ := by
      let ev : (((Fin n → ℝ) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (dirS l)
      exact ev.differentiableAt.comp q₀ ((hD_sm.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    have hnum_diff : DifferentiableAt ℝ (fun p => pd l N p * D p - N p * pd l D p) q₀ :=
      (hpdN_diff.fun_mul hD1).fun_sub (hN1.fun_mul hpdD_diff)
    have hden_diff : DifferentiableAt ℝ (fun p => D p ^ 2) q₀ := hD1.fun_pow 2
    rw [pd_div hnum_diff hden_diff (pow_ne_zero 2 hD0_ne),
      pd_sub (hpdN_diff.fun_mul hD1) (hN1.fun_mul hpdD_diff),
      pd_mul hpdN_diff hD1, pd_mul hN1 hpdD_diff]
    have hpdD2 : pd k (fun p => D p ^ 2) q₀ = 0 := by
      have : (fun p => D p ^ 2) = fun p => D p * D p := funext fun p => sq (D p)
      rw [this, pd_mul hD1 hD1, hdD0 k]; ring
    rw [hpdD2, hN0, hD0, hdD0 k, hdD0 l]; ring
  have hbox_q : C.box (fun p => N p / D p) q₀ = C.box N q₀ - μ * C.box D q₀ := by
    unfold ChartFlow.box ChartFlow.cov2 ChartFlow.covCov ChartFlow.cov1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hpd2_q k l]
    have h1 : ∑ m, C.Γ q₀ m k l * pd m (fun p => N p / D p) q₀ = ∑ m, C.Γ q₀ m k l * pd m N q₀ :=
      Finset.sum_congr rfl fun m _ => by rw [hpd_q m]
    have h2 : ∑ m, C.Γ q₀ m k l * pd m D q₀ = 0 :=
      Finset.sum_eq_zero fun m _ => by rw [hdD0 m, mul_zero]
    rw [h1, h2, sub_zero]; ring
  linarith

/-- Contraction of a symmetric `(0, 2)` tensor `T` with a parallel-at-`q₀` quadratic vector field `V`
satisfies `pd l (T(V, V)) q₀ = (∇_l T)(v₀, v₀)` and `□(T(V, V)) q₀ = (□ T)(v₀, v₀)`. -/
theorem test_vec_field_box_02 (C : ChartFlow n gN c) {q₀ : (Fin n → ℝ) × ℝ} (hq₀ : q₀ ∈ C.Ω)
    (v₀ : Fin n → ℝ) :
    ∃ V : (Fin n → ℝ) → (Fin n → ℝ),
      (∀ i, ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => V p.1 i)) ∧
      (∀ q i, pt (fun p : (Fin n → ℝ) × ℝ => V p.1 i) q = 0) ∧
      V q₀.1 = v₀ ∧
      ∀ (T : (Fin n → ℝ) × ℝ → Matrix (Fin n) (Fin n) ℝ),
        (∀ p ∈ C.Ω, (T p)ᵀ = T p) →
        (∀ i j, ContDiffAt ℝ ∞ (fun p => T p i j) q₀) →
        (∀ l, pd l (fun p => ∑ i, ∑ j, T p i j * V p.1 i * V p.1 j) q₀ =
          ∑ i, ∑ j, C.cov02 T q₀ l i j * v₀ i * v₀ j) ∧
        C.box (fun p => ∑ i, ∑ j, T p i j * V p.1 i * V p.1 j) q₀ =
          ∑ i, ∑ j, C.box_02 T q₀ i j * v₀ i * v₀ j := by
  let A : Fin n → Fin n → ℝ := fun i k => -∑ m, C.Γ q₀ i k m * v₀ m
  let C_mat : Fin n → Fin n → Fin n → ℝ := fun i k l =>
    (∑ m, pd k (fun p => C.Γ p i l m) q₀ * v₀ m) + ∑ m, C.Γ q₀ i l m * A m k
  let B : Fin n → Fin n → Fin n → ℝ := fun i k l => -(1 / 2 : ℝ) * (C_mat i k l + C_mat i l k)
  have hB_sym : ∀ i a b, B i a b = B i b a := fun i a b => by dsimp only [B]; ring
  let V : (Fin n → ℝ) → (Fin n → ℝ) := quadField q₀.1 v₀ A B
  have hV_sm : ∀ i, ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => V p.1 i) :=
    contDiff_quadField_comp q₀.1 v₀ A B
  have hV0 : V q₀.1 = v₀ := funext (quadField_self q₀.1 v₀ A B)
  -- Covariant derivative of `V`: `∇_l V^i(p) := ∂_l V^i(p) + ∑ m, Γ^i_{lm}(p) V^m(p)`:
  let dV : (Fin n → ℝ) × ℝ → Fin n → Fin n → ℝ := fun p l i =>
    pd l (fun r => V r.1 i) p + ∑ m, C.Γ p i l m * V p.1 m
  have hdV0 : ∀ l i, dV q₀ l i = 0 := fun l i => by
    dsimp only [dV, V]
    rw [pd_quadField q₀.1 v₀ A B hB_sym q₀ l i]
    simp only [sub_self, mul_zero, Finset.sum_const_zero, add_zero, quadField_self, A]
    ring
  have hdV_anti : ∀ k l i, pd k (fun p => dV p l i) q₀ = -pd l (fun p => dV p k i) q₀ := fun k l i => by
    have h1 : ∀ a b, pd a (fun p => dV p b i) q₀ = B i b a + C_mat i a b := fun a b => by
      dsimp only [dV]
      have hpd_diff : DifferentiableAt ℝ (pd b (fun r => V r.1 i)) q₀ := by
        have h2 : ContDiffAt ℝ 2 (fun r : (Fin n → ℝ) × ℝ => V r.1 i) q₀ :=
          ((hV_sm i).contDiffAt).of_le (by simp)
        let ev : (((Fin n → ℝ) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (dirS b)
        exact ev.differentiableAt.comp q₀ ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      have hΓ_diff : ∀ m, DifferentiableAt ℝ (fun p => C.Γ p i b m) q₀ := fun m =>
        (C.contDiffAt_Γ hq₀ i b m).differentiableAt (by simp)
      have hV_diff : ∀ m, DifferentiableAt ℝ (fun p : (Fin n → ℝ) × ℝ => V p.1 m) q₀ := fun m =>
        ((hV_sm m).contDiffAt).differentiableAt (by simp)
      rw [pd_add hpd_diff (DifferentiableAt.fun_sum fun m _ => (hΓ_diff m).fun_mul (hV_diff m)),
        pd_sum _ fun m _ => (hΓ_diff m).fun_mul (hV_diff m)]
      have hpd2 : pd a (pd b (fun r => V r.1 i)) q₀ = B i b a := pd_pd_quadField q₀.1 v₀ A B hB_sym q₀ a b i
      rw [hpd2]
      have hterm : ∀ m, pd a (fun p => C.Γ p i b m * V p.1 m) q₀ =
          pd a (fun p => C.Γ p i b m) q₀ * v₀ m + C.Γ q₀ i b m * A m a := fun m => by
        rw [pd_mul (hΓ_diff m) (hV_diff m), show V q₀.1 m = v₀ m from congrFun hV0 m]
        congr 1
        dsimp only [V]
        rw [pd_quadField q₀.1 v₀ A B hB_sym q₀ a m]
        simp only [sub_self, mul_zero, Finset.sum_const_zero, add_zero]
      simp_rw [hterm, Finset.sum_add_distrib]
      dsimp only [C_mat]
    rw [h1 k l, h1 l k, hB_sym i l k]; dsimp only [B]; ring
  refine ⟨V, hV_sm, fun q i => pt_quadField q₀.1 v₀ A B q i, hV0, fun T hTsym hTsm => ?_⟩
  let f : (Fin n → ℝ) × ℝ → ℝ := fun p => ∑ i, ∑ j, T p i j * V p.1 i * V p.1 j
  -- Formula for `∂_l f(p)` for ALL `p` near `q₀`:
  have hpd_f_all : ∀ l, ∀ᶠ p in 𝓝 q₀,
      pd l f p = (∑ i, ∑ j, C.cov02 T p l i j * V p.1 i * V p.1 j) +
        2 * ∑ i, ∑ j, T p i j * dV p l i * V p.1 j := fun l => by
    have hT_ev : ∀ i j, ∀ᶠ p in 𝓝 q₀, DifferentiableAt ℝ (fun r => T r i j) p := fun i j =>
      (((hTsm i j).of_le (by simp : (1 : ℕ∞) ≤ ∞)).eventually (by simp)).mono fun p hp =>
        hp.differentiableAt one_ne_zero
    have hT_all : ∀ᶠ p in 𝓝 q₀, ∀ i j, DifferentiableAt ℝ (fun r => T r i j) p :=
      Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => hT_ev i j
    filter_upwards [C.isOpen_Ω.mem_nhds hq₀, hT_all] with p hp hTd
    have hTs : ∀ a b, T p b a = T p a b := fun a b => by
      have := congrFun (congrFun (hTsym p hp) a) b; simpa [Matrix.transpose_apply] using this
    have hVd : ∀ i, DifferentiableAt ℝ (fun r : (Fin n → ℝ) × ℝ => V r.1 i) p := fun i =>
      ((hV_sm i).contDiffAt).differentiableAt (by simp)
    dsimp only [f]
    rw [pd_sum _ fun i _ => DifferentiableAt.fun_sum fun j _ => ((hTd i j).fun_mul (hVd i)).fun_mul (hVd j)]
    have hterm : ∀ i, pd l (fun r => ∑ j, T r i j * V r.1 i * V r.1 j) p =
        (∑ j, pd l (fun r => T r i j) p * V p.1 i * V p.1 j) +
        (∑ j, T p i j * pd l (fun r => V r.1 i) p * V p.1 j) +
        (∑ j, T p i j * V p.1 i * pd l (fun r => V r.1 j) p) := fun i => by
      rw [pd_sum _ fun j _ => ((hTd i j).fun_mul (hVd i)).fun_mul (hVd j)]
      have ht : ∀ j, pd l (fun r => T r i j * V r.1 i * V r.1 j) p =
          pd l (fun r => T r i j) p * V p.1 i * V p.1 j +
          T p i j * pd l (fun r => V r.1 i) p * V p.1 j +
          T p i j * V p.1 i * pd l (fun r => V r.1 j) p := fun j => by
        rw [pd_mul ((hTd i j).fun_mul (hVd i)) (hVd j), pd_mul (hTd i j) (hVd i)]; ring
      simp_rw [ht, Finset.sum_add_distrib]
    simp_rw [hterm, Finset.sum_add_distrib]
    -- Expand `cov02 T` and `dV` on the RHS and match the Christoffel sums by relabeling!
    have hsum_sym : ∑ i, ∑ j, T p i j * V p.1 i * pd l (fun r => V r.1 j) p =
        ∑ i, ∑ j, T p i j * pd l (fun r => V r.1 i) p * V p.1 j := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [hTs i j]; ring
    have hΓ1 : ∑ i, ∑ j, (∑ m, C.Γ p m l i * T p m j) * V p.1 i * V p.1 j =
        ∑ i, ∑ j, T p i j * (∑ m, C.Γ p i l m * V p.1 m) * V p.1 j := by
      calc ∑ i, ∑ j, (∑ m, C.Γ p m l i * T p m j) * V p.1 i * V p.1 j
          = ∑ i, ∑ j, ∑ m, C.Γ p m l i * T p m j * V p.1 i * V p.1 j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
        _ = ∑ m, ∑ j, ∑ i, T p m j * (C.Γ p m l i * V p.1 i) * V p.1 j := by
            calc ∑ i, ∑ j, ∑ m, _ = ∑ i, ∑ m, ∑ j, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ m, ∑ i, ∑ j, _ := Finset.sum_comm
              _ = ∑ m, ∑ j, ∑ i, _ := Finset.sum_congr rfl fun m _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ =>
                  Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
    have hΓ2 : ∑ i, ∑ j, (∑ m, C.Γ p m l j * T p i m) * V p.1 i * V p.1 j =
        ∑ i, ∑ j, T p i j * (∑ m, C.Γ p i l m * V p.1 m) * V p.1 j := by
      calc ∑ i, ∑ j, (∑ m, C.Γ p m l j * T p i m) * V p.1 i * V p.1 j
          = ∑ j, ∑ i, (∑ m, C.Γ p m l j * T p m i) * V p.1 j * V p.1 i := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            have : ∑ m, C.Γ p m l j * T p i m = ∑ m, C.Γ p m l j * T p m i :=
              Finset.sum_congr rfl fun m _ => by rw [hTs m i]
            rw [this]; ring
        _ = _ := hΓ1
    have hcov_exp : ∑ i, ∑ j, C.cov02 T p l i j * V p.1 i * V p.1 j =
        (∑ i, ∑ j, pd l (fun r => T r i j) p * V p.1 i * V p.1 j) -
        2 * ∑ i, ∑ j, T p i j * (∑ m, C.Γ p i l m * V p.1 m) * V p.1 j := by
      unfold ChartFlow.cov02
      simp only [sub_mul, Finset.sum_sub_distrib, hΓ1, hΓ2]; ring
    have hdV_exp : 2 * ∑ i, ∑ j, T p i j * dV p l i * V p.1 j =
        2 * (∑ i, ∑ j, T p i j * pd l (fun r => V r.1 i) p * V p.1 j) +
        2 * (∑ i, ∑ j, T p i j * (∑ m, C.Γ p i l m * V p.1 m) * V p.1 j) := by
      dsimp only [dV]; simp only [mul_add, add_mul, Finset.sum_add_distrib]
    rw [hsum_sym, hcov_exp, hdV_exp]; ring
  have hpd_at : ∀ l, pd l f q₀ = ∑ i, ∑ j, C.cov02 T q₀ l i j * v₀ i * v₀ j := fun l => by
    have h := (hpd_f_all l).self_of_nhds
    simp only [hdV0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
      show ∀ i, V q₀.1 i = v₀ i from fun i => congrFun hV0 i] at h
    exact h
  refine ⟨hpd_at, ?_⟩
  -- Compute `cov2 f q₀ k l = ∑ i j, cov2_02 T q₀ k l i j v₀_i v₀_j + 2 ∑ i j, T q₀ i j * pd k (dV · l i) q₀ * v₀_j`:
  have hcov2_eq : ∀ k l, C.cov2 f q₀ k l =
      (∑ i, ∑ j, C.cov2_02 T q₀ k l i j * v₀ i * v₀ j) +
      2 * ∑ i, ∑ j, T q₀ i j * pd k (fun p => dV p l i) q₀ * v₀ j := fun k l => by
    unfold ChartFlow.cov2 ChartFlow.covCov ChartFlow.cov1
    rw [pd_congr (hpd_f_all l)]
    have hcovT_diff : ∀ i j, DifferentiableAt ℝ (fun p => C.cov02 T p l i j) q₀ := fun i j => by
      unfold ChartFlow.cov02
      have hpdT : ContDiffAt ℝ ∞ (pd l (fun r => T r i j)) q₀ := contDiffAt_pd (hTsm i j)
      exact ((hpdT.differentiableAt (by simp)).fun_sub
        (DifferentiableAt.fun_sum fun m _ => ((C.contDiffAt_Γ hq₀ m l i).differentiableAt (by simp)).fun_mul
          ((hTsm m j).differentiableAt (by simp)))).fun_sub
        (DifferentiableAt.fun_sum fun m _ => ((C.contDiffAt_Γ hq₀ m l j).differentiableAt (by simp)).fun_mul
          ((hTsm i m).differentiableAt (by simp)))
    have hdV_diff : ∀ i, DifferentiableAt ℝ (fun p => dV p l i) q₀ := fun i => by
      dsimp only [dV]
      exact ((contDiffAt_pd ((hV_sm i).contDiffAt)).differentiableAt (by simp)).fun_add
        (DifferentiableAt.fun_sum fun m _ => ((C.contDiffAt_Γ hq₀ i l m).differentiableAt (by simp)).fun_mul
          (((hV_sm m).contDiffAt).differentiableAt (by simp)))
    have hVd : ∀ i, DifferentiableAt ℝ (fun r : (Fin n → ℝ) × ℝ => V r.1 i) q₀ := fun i =>
      ((hV_sm i).contDiffAt).differentiableAt (by simp)
    have hTd : ∀ i j, DifferentiableAt ℝ (fun r => T r i j) q₀ := fun i j =>
      (hTsm i j).differentiableAt (by simp)
    rw [pd_add (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
          ((hcovT_diff i j).fun_mul (hVd i)).fun_mul (hVd j))
        ((differentiableAt_const _).fun_mul (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
          ((hTd i j).fun_mul (hdV_diff i)).fun_mul (hVd j))),
      pd_const_mul 2 (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
          ((hTd i j).fun_mul (hdV_diff i)).fun_mul (hVd j))]
    have hpart2 : pd k (fun p => ∑ i, ∑ j, T p i j * dV p l i * V p.1 j) q₀ =
        ∑ i, ∑ j, T q₀ i j * pd k (fun p => dV p l i) q₀ * v₀ j := by
      rw [pd_sum _ fun i _ => DifferentiableAt.fun_sum fun j _ => ((hTd i j).fun_mul (hdV_diff i)).fun_mul (hVd j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pd_sum _ fun j _ => ((hTd i j).fun_mul (hdV_diff i)).fun_mul (hVd j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pd_mul ((hTd i j).fun_mul (hdV_diff i)) (hVd j), pd_mul (hTd i j) (hdV_diff i),
        hdV0 l i, show V q₀.1 j = v₀ j from congrFun hV0 j]
      ring
    have hpdV0 : ∀ i, pd k (fun r => V r.1 i) q₀ = -∑ m, C.Γ q₀ i k m * v₀ m := fun i => by
      dsimp only [V]; rw [pd_quadField q₀.1 v₀ A B hB_sym q₀ k i]
      simp only [sub_self, mul_zero, Finset.sum_const_zero, add_zero, A]
    have hpart1 : pd k (fun p => ∑ i, ∑ j, C.cov02 T p l i j * V p.1 i * V p.1 j) q₀ -
          ∑ m, C.Γ q₀ m k l * pd m f q₀ =
        ∑ i, ∑ j, C.cov2_02 T q₀ k l i j * v₀ i * v₀ j := by
      rw [pd_sum _ fun i _ => DifferentiableAt.fun_sum fun j _ => ((hcovT_diff i j).fun_mul (hVd i)).fun_mul (hVd j)]
      have hterm1 : ∀ i, pd k (fun p => ∑ j, C.cov02 T p l i j * V p.1 i * V p.1 j) q₀ =
          (∑ j, pd k (fun p => C.cov02 T p l i j) q₀ * v₀ i * v₀ j) -
          (∑ j, C.cov02 T q₀ l i j * (∑ m, C.Γ q₀ i k m * v₀ m) * v₀ j) -
          (∑ j, C.cov02 T q₀ l i j * v₀ i * (∑ m, C.Γ q₀ j k m * v₀ m)) := fun i => by
        rw [pd_sum _ fun j _ => ((hcovT_diff i j).fun_mul (hVd i)).fun_mul (hVd j)]
        have ht : ∀ j, pd k (fun p => C.cov02 T p l i j * V p.1 i * V p.1 j) q₀ =
            pd k (fun p => C.cov02 T p l i j) q₀ * v₀ i * v₀ j -
            C.cov02 T q₀ l i j * (∑ m, C.Γ q₀ i k m * v₀ m) * v₀ j -
            C.cov02 T q₀ l i j * v₀ i * (∑ m, C.Γ q₀ j k m * v₀ m) := fun j => by
          rw [pd_mul ((hcovT_diff i j).fun_mul (hVd i)) (hVd j), pd_mul (hcovT_diff i j) (hVd i),
            hpdV0 i, hpdV0 j, show V q₀.1 i = v₀ i from congrFun hV0 i,
            show V q₀.1 j = v₀ j from congrFun hV0 j]
          ring
        simp_rw [ht, Finset.sum_sub_distrib]
      simp_rw [hterm1, Finset.sum_sub_distrib, hpd_at]
      unfold ChartFlow.cov2_02
      simp only [sub_mul, Finset.sum_sub_distrib]
      have hs1 : ∑ i, ∑ j, (∑ m, C.Γ q₀ m k l * C.cov02 T q₀ m i j) * v₀ i * v₀ j =
          ∑ m, C.Γ q₀ m k l * ∑ i, ∑ j, C.cov02 T q₀ m i j * v₀ i * v₀ j := by
        calc ∑ i, ∑ j, (∑ m, C.Γ q₀ m k l * C.cov02 T q₀ m i j) * v₀ i * v₀ j
            = ∑ i, ∑ j, ∑ m, C.Γ q₀ m k l * (C.cov02 T q₀ m i j * v₀ i * v₀ j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
          _ = ∑ m, ∑ i, ∑ j, C.Γ q₀ m k l * (C.cov02 T q₀ m i j * v₀ i * v₀ j) := by
              calc ∑ i, ∑ j, ∑ m, _ = ∑ i, ∑ m, ∑ j, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
                _ = ∑ m, ∑ i, ∑ j, _ := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      have hs2 : ∑ i, ∑ j, (∑ m, C.Γ q₀ m k i * C.cov02 T q₀ l m j) * v₀ i * v₀ j =
          ∑ i, ∑ j, C.cov02 T q₀ l i j * (∑ m, C.Γ q₀ i k m * v₀ m) * v₀ j := by
        calc ∑ i, ∑ j, (∑ m, C.Γ q₀ m k i * C.cov02 T q₀ l m j) * v₀ i * v₀ j
            = ∑ i, ∑ j, ∑ m, C.cov02 T q₀ l m j * (C.Γ q₀ m k i * v₀ i) * v₀ j := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
          _ = ∑ m, ∑ j, ∑ i, C.cov02 T q₀ l m j * (C.Γ q₀ m k i * v₀ i) * v₀ j := by
              calc ∑ i, ∑ j, ∑ m, _ = ∑ i, ∑ m, ∑ j, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
                _ = ∑ m, ∑ i, ∑ j, _ := Finset.sum_comm
                _ = ∑ m, ∑ j, ∑ i, _ := Finset.sum_congr rfl fun m _ => Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
      have hs3 : ∑ i, ∑ j, (∑ m, C.Γ q₀ m k j * C.cov02 T q₀ l i m) * v₀ i * v₀ j =
          ∑ i, ∑ j, C.cov02 T q₀ l i j * v₀ i * (∑ m, C.Γ q₀ j k m * v₀ m) := by
        calc ∑ i, ∑ j, (∑ m, C.Γ q₀ m k j * C.cov02 T q₀ l i m) * v₀ i * v₀ j
            = ∑ i, ∑ j, ∑ m, C.cov02 T q₀ l i m * v₀ i * (C.Γ q₀ m k j * v₀ j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
          _ = ∑ i, ∑ m, ∑ j, C.cov02 T q₀ l i m * v₀ i * (C.Γ q₀ m k j * v₀ j) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
      linarith
    rw [hpart2]; linarith
  -- Contract `F^{kl}` with `hcov2_eq`: the antisymmetric `pd k (dV · l i)` term vanishes!
  have hanti_zero : ∑ k, ∑ l, C.Fup_c q₀ k l * (2 * ∑ i, ∑ j, T q₀ i j * pd k (fun p => dV p l i) q₀ * v₀ j) = 0 := by
    have hFs : ∀ k l, C.Fup_c q₀ l k = C.Fup_c q₀ k l := fun k l => by
      have := congrFun (congrFun (C.Fup_c_symm hq₀) k) l; simpa [Matrix.transpose_apply] using this
    set S := ∑ k, ∑ l, C.Fup_c q₀ k l * (2 * ∑ i, ∑ j, T q₀ i j * pd k (fun p => dV p l i) q₀ * v₀ j)
    have hneg : S = -S := by
      calc S = ∑ l, ∑ k, C.Fup_c q₀ k l * (2 * ∑ i, ∑ j, T q₀ i j * pd k (fun p => dV p l i) q₀ * v₀ j) :=
            Finset.sum_comm
        _ = -S := by
            dsimp only [S]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [hFs k l]
            have hinner : ∑ i, ∑ j, T q₀ i j * pd l (fun p => dV p k i) q₀ * v₀ j =
                -(∑ i, ∑ j, T q₀ i j * pd k (fun p => dV p l i) q₀ * v₀ j) := by
              rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by
                rw [hdV_anti l k i]; ring
            rw [hinner]; ring
    linarith
  unfold ChartFlow.box ChartFlow.box_02
  have hsplit_box : ∑ k, ∑ l, C.Fup_c q₀ k l * C.cov2 f q₀ k l =
      (∑ k, ∑ l, C.Fup_c q₀ k l * ∑ i, ∑ j, C.cov2_02 T q₀ k l i j * v₀ i * v₀ j) +
      (∑ k, ∑ l, C.Fup_c q₀ k l * (2 * ∑ i, ∑ j, T q₀ i j * pd k (fun p => dV p l i) q₀ * v₀ j)) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hcov2_eq k l, mul_add]
  rw [hsplit_box, hanti_zero, add_zero]
  calc ∑ k, ∑ l, C.Fup_c q₀ k l * ∑ i, ∑ j, C.cov2_02 T q₀ k l i j * v₀ i * v₀ j
      = ∑ k, ∑ l, ∑ i, ∑ j, C.Fup_c q₀ k l * C.cov2_02 T q₀ k l i j * v₀ i * v₀ j := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, ∑ k, ∑ l, C.Fup_c q₀ k l * C.cov2_02 T q₀ k l i j * v₀ i * v₀ j := by
        calc ∑ k, ∑ l, ∑ i, ∑ j, _ = ∑ k, ∑ i, ∑ l, ∑ j, _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
          _ = ∑ i, ∑ k, ∑ l, ∑ j, _ := Finset.sum_comm
          _ = ∑ i, ∑ k, ∑ j, ∑ l, _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
          _ = ∑ i, ∑ j, ∑ k, ∑ l, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]

/-- Contraction of a symmetric `(2, 0)` tensor `T` with a parallel-at-`q₀` quadratic covector field `W`
satisfies `pd l (T(W, W)) q₀ = (∇_l T)(w₀, w₀)` and `□(T(W, W)) q₀ = (□ T)(w₀, w₀)`. -/
theorem test_covec_field_box_20 (C : ChartFlow n gN c) {q₀ : (Fin n → ℝ) × ℝ} (hq₀ : q₀ ∈ C.Ω)
    (w₀ : Fin n → ℝ) :
    ∃ W : (Fin n → ℝ) → (Fin n → ℝ),
      (∀ i, ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => W p.1 i)) ∧
      (∀ q i, pt (fun p : (Fin n → ℝ) × ℝ => W p.1 i) q = 0) ∧
      W q₀.1 = w₀ ∧
      ∀ (T : (Fin n → ℝ) × ℝ → Matrix (Fin n) (Fin n) ℝ),
        (∀ p ∈ C.Ω, (T p)ᵀ = T p) →
        (∀ i j, ContDiffAt ℝ ∞ (fun p => T p i j) q₀) →
        (∀ l, pd l (fun p => ∑ i, ∑ j, T p i j * W p.1 i * W p.1 j) q₀ =
          ∑ i, ∑ j, C.cov20 T q₀ l i j * w₀ i * w₀ j) ∧
        C.box (fun p => ∑ i, ∑ j, T p i j * W p.1 i * W p.1 j) q₀ =
          ∑ i, ∑ j, C.box_20 T q₀ i j * w₀ i * w₀ j := by
  let A : Fin n → Fin n → ℝ := fun i k => ∑ m, C.Γ q₀ m k i * w₀ m
  let C_mat : Fin n → Fin n → Fin n → ℝ := fun i k l =>
    (∑ m, pd k (fun p => C.Γ p m l i) q₀ * w₀ m) + ∑ m, C.Γ q₀ m l i * A m k
  let B : Fin n → Fin n → Fin n → ℝ := fun i k l => (1 / 2 : ℝ) * (C_mat i k l + C_mat i l k)
  have hB_sym : ∀ i a b, B i a b = B i b a := fun i a b => by dsimp only [B]; ring
  let W : (Fin n → ℝ) → (Fin n → ℝ) := quadField q₀.1 w₀ A B
  have hW_sm : ∀ i, ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => W p.1 i) :=
    contDiff_quadField_comp q₀.1 w₀ A B
  have hW0 : W q₀.1 = w₀ := funext (quadField_self q₀.1 w₀ A B)
  -- Covariant derivative of covector `W`: `∇_l W_i(p) := ∂_l W_i(p) - ∑ m, Γ^m_{li}(p) W_m(p)`:
  let dW : (Fin n → ℝ) × ℝ → Fin n → Fin n → ℝ := fun p l i =>
    pd l (fun r => W r.1 i) p - ∑ m, C.Γ p m l i * W p.1 m
  have hdW0 : ∀ l i, dW q₀ l i = 0 := fun l i => by
    dsimp only [dW, W]
    rw [pd_quadField q₀.1 w₀ A B hB_sym q₀ l i]
    simp only [sub_self, mul_zero, Finset.sum_const_zero, add_zero, quadField_self, A, sub_self]
  have hdW_anti : ∀ k l i, pd k (fun p => dW p l i) q₀ = -pd l (fun p => dW p k i) q₀ := fun k l i => by
    have h1 : ∀ a b, pd a (fun p => dW p b i) q₀ = B i b a - C_mat i a b := fun a b => by
      dsimp only [dW]
      have hpd_diff : DifferentiableAt ℝ (pd b (fun r => W r.1 i)) q₀ := by
        have h2 : ContDiffAt ℝ 2 (fun r : (Fin n → ℝ) × ℝ => W r.1 i) q₀ :=
          ((hW_sm i).contDiffAt).of_le (by simp)
        let ev : (((Fin n → ℝ) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (dirS b)
        exact ev.differentiableAt.comp q₀ ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      have hΓ_diff : ∀ m, DifferentiableAt ℝ (fun p => C.Γ p m b i) q₀ := fun m =>
        (C.contDiffAt_Γ hq₀ m b i).differentiableAt (by simp)
      have hW_diff : ∀ m, DifferentiableAt ℝ (fun p : (Fin n → ℝ) × ℝ => W p.1 m) q₀ := fun m =>
        ((hW_sm m).contDiffAt).differentiableAt (by simp)
      rw [pd_sub hpd_diff (DifferentiableAt.fun_sum fun m _ => (hΓ_diff m).fun_mul (hW_diff m)),
        pd_sum _ fun m _ => (hΓ_diff m).fun_mul (hW_diff m)]
      have hpd2 : pd a (pd b (fun r => W r.1 i)) q₀ = B i b a := pd_pd_quadField q₀.1 w₀ A B hB_sym q₀ a b i
      rw [hpd2]
      have hterm : ∀ m, pd a (fun p => C.Γ p m b i * W p.1 m) q₀ =
          pd a (fun p => C.Γ p m b i) q₀ * w₀ m + C.Γ q₀ m b i * A m a := fun m => by
        rw [pd_mul (hΓ_diff m) (hW_diff m), show W q₀.1 m = w₀ m from congrFun hW0 m]
        congr 1
        dsimp only [W]
        rw [pd_quadField q₀.1 w₀ A B hB_sym q₀ a m]
        simp only [sub_self, mul_zero, Finset.sum_const_zero, add_zero]
      simp_rw [hterm, Finset.sum_add_distrib]
      dsimp only [C_mat]
    rw [h1 k l, h1 l k, hB_sym i l k]; dsimp only [B]; ring
  refine ⟨W, hW_sm, fun q i => pt_quadField q₀.1 w₀ A B q i, hW0, fun T hTsym hTsm => ?_⟩
  let f : (Fin n → ℝ) × ℝ → ℝ := fun p => ∑ i, ∑ j, T p i j * W p.1 i * W p.1 j
  have hpd_f_all : ∀ l, ∀ᶠ p in 𝓝 q₀,
      pd l f p = (∑ i, ∑ j, C.cov20 T p l i j * W p.1 i * W p.1 j) +
        2 * ∑ i, ∑ j, T p i j * dW p l i * W p.1 j := fun l => by
    have hT_ev : ∀ i j, ∀ᶠ p in 𝓝 q₀, DifferentiableAt ℝ (fun r => T r i j) p := fun i j =>
      (((hTsm i j).of_le (by simp : (1 : ℕ∞) ≤ ∞)).eventually (by simp)).mono fun p hp =>
        hp.differentiableAt one_ne_zero
    have hT_all : ∀ᶠ p in 𝓝 q₀, ∀ i j, DifferentiableAt ℝ (fun r => T r i j) p :=
      Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => hT_ev i j
    filter_upwards [C.isOpen_Ω.mem_nhds hq₀, hT_all] with p hp hTd
    have hTs : ∀ a b, T p b a = T p a b := fun a b => by
      have := congrFun (congrFun (hTsym p hp) a) b; simpa [Matrix.transpose_apply] using this
    have hWd : ∀ i, DifferentiableAt ℝ (fun r : (Fin n → ℝ) × ℝ => W r.1 i) p := fun i =>
      ((hW_sm i).contDiffAt).differentiableAt (by simp)
    dsimp only [f]
    rw [pd_sum _ fun i _ => DifferentiableAt.fun_sum fun j _ => ((hTd i j).fun_mul (hWd i)).fun_mul (hWd j)]
    have hterm : ∀ i, pd l (fun r => ∑ j, T r i j * W r.1 i * W r.1 j) p =
        (∑ j, pd l (fun r => T r i j) p * W p.1 i * W p.1 j) +
        (∑ j, T p i j * pd l (fun r => W r.1 i) p * W p.1 j) +
        (∑ j, T p i j * W p.1 i * pd l (fun r => W r.1 j) p) := fun i => by
      rw [pd_sum _ fun j _ => ((hTd i j).fun_mul (hWd i)).fun_mul (hWd j)]
      have ht : ∀ j, pd l (fun r => T r i j * W r.1 i * W r.1 j) p =
          pd l (fun r => T r i j) p * W p.1 i * W p.1 j +
          T p i j * pd l (fun r => W r.1 i) p * W p.1 j +
          T p i j * W p.1 i * pd l (fun r => W r.1 j) p := fun j => by
        rw [pd_mul ((hTd i j).fun_mul (hWd i)) (hWd j), pd_mul (hTd i j) (hWd i)]; ring
      simp_rw [ht, Finset.sum_add_distrib]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hsum_sym : ∑ i, ∑ j, T p i j * W p.1 i * pd l (fun r => W r.1 j) p =
        ∑ i, ∑ j, T p i j * pd l (fun r => W r.1 i) p * W p.1 j := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [hTs i j]; ring
    have hΓ1 : ∑ i, ∑ j, (∑ m, C.Γ p i l m * T p m j) * W p.1 i * W p.1 j =
        ∑ i, ∑ j, T p i j * (∑ m, C.Γ p m l i * W p.1 m) * W p.1 j := by
      calc ∑ i, ∑ j, (∑ m, C.Γ p i l m * T p m j) * W p.1 i * W p.1 j
          = ∑ i, ∑ j, ∑ m, T p m j * (C.Γ p i l m * W p.1 i) * W p.1 j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
        _ = ∑ m, ∑ j, ∑ i, T p m j * (C.Γ p i l m * W p.1 i) * W p.1 j := by
            calc ∑ i, ∑ j, ∑ m, _ = ∑ i, ∑ m, ∑ j, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ m, ∑ i, ∑ j, _ := Finset.sum_comm
              _ = ∑ m, ∑ j, ∑ i, _ := Finset.sum_congr rfl fun m _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
    have hΓ2 : ∑ i, ∑ j, (∑ m, C.Γ p j l m * T p i m) * W p.1 i * W p.1 j =
        ∑ i, ∑ j, T p i j * (∑ m, C.Γ p m l i * W p.1 m) * W p.1 j := by
      calc ∑ i, ∑ j, (∑ m, C.Γ p j l m * T p i m) * W p.1 i * W p.1 j
          = ∑ j, ∑ i, (∑ m, C.Γ p j l m * T p m i) * W p.1 j * W p.1 i := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            have : ∑ m, C.Γ p j l m * T p i m = ∑ m, C.Γ p j l m * T p m i :=
              Finset.sum_congr rfl fun m _ => by rw [hTs m i]
            rw [this]; ring
        _ = _ := hΓ1
    have hcov_exp : ∑ i, ∑ j, C.cov20 T p l i j * W p.1 i * W p.1 j =
        (∑ i, ∑ j, pd l (fun r => T r i j) p * W p.1 i * W p.1 j) +
        2 * ∑ i, ∑ j, T p i j * (∑ m, C.Γ p m l i * W p.1 m) * W p.1 j := by
      unfold ChartFlow.cov20
      simp only [add_mul, Finset.sum_add_distrib, hΓ1, hΓ2]; ring
    have hdW_exp : 2 * ∑ i, ∑ j, T p i j * dW p l i * W p.1 j =
        2 * (∑ i, ∑ j, T p i j * pd l (fun r => W r.1 i) p * W p.1 j) -
        2 * (∑ i, ∑ j, T p i j * (∑ m, C.Γ p m l i * W p.1 m) * W p.1 j) := by
      dsimp only [dW]; simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    rw [hsum_sym, hcov_exp, hdW_exp]; ring
  have hpd_at : ∀ l, pd l f q₀ = ∑ i, ∑ j, C.cov20 T q₀ l i j * w₀ i * w₀ j := fun l => by
    have h := (hpd_f_all l).self_of_nhds
    simp only [hdW0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
      show ∀ i, W q₀.1 i = w₀ i from fun i => congrFun hW0 i] at h
    exact h
  refine ⟨hpd_at, ?_⟩
  have hcov2_eq : ∀ k l, C.cov2 f q₀ k l =
      (∑ i, ∑ j, C.cov2_20 T q₀ k l i j * w₀ i * w₀ j) +
      2 * ∑ i, ∑ j, T q₀ i j * pd k (fun p => dW p l i) q₀ * w₀ j := fun k l => by
    unfold ChartFlow.cov2 ChartFlow.covCov ChartFlow.cov1
    rw [pd_congr (hpd_f_all l)]
    have hcovT_diff : ∀ i j, DifferentiableAt ℝ (fun p => C.cov20 T p l i j) q₀ := fun i j => by
      unfold ChartFlow.cov20
      have hpdT : ContDiffAt ℝ ∞ (pd l (fun r => T r i j)) q₀ := contDiffAt_pd (hTsm i j)
      exact ((hpdT.differentiableAt (by simp)).fun_add
        (DifferentiableAt.fun_sum fun m _ => ((C.contDiffAt_Γ hq₀ i l m).differentiableAt (by simp)).fun_mul
          ((hTsm m j).differentiableAt (by simp)))).fun_add
        (DifferentiableAt.fun_sum fun m _ => ((C.contDiffAt_Γ hq₀ j l m).differentiableAt (by simp)).fun_mul
          ((hTsm i m).differentiableAt (by simp)))
    have hdW_diff : ∀ i, DifferentiableAt ℝ (fun p => dW p l i) q₀ := fun i => by
      dsimp only [dW]
      exact ((contDiffAt_pd ((hW_sm i).contDiffAt)).differentiableAt (by simp)).fun_sub
        (DifferentiableAt.fun_sum fun m _ => ((C.contDiffAt_Γ hq₀ m l i).differentiableAt (by simp)).fun_mul
          (((hW_sm m).contDiffAt).differentiableAt (by simp)))
    have hWd : ∀ i, DifferentiableAt ℝ (fun r : (Fin n → ℝ) × ℝ => W r.1 i) q₀ := fun i =>
      ((hW_sm i).contDiffAt).differentiableAt (by simp)
    have hTd : ∀ i j, DifferentiableAt ℝ (fun r => T r i j) q₀ := fun i j =>
      (hTsm i j).differentiableAt (by simp)
    rw [pd_add (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
          ((hcovT_diff i j).fun_mul (hWd i)).fun_mul (hWd j))
        ((differentiableAt_const _).fun_mul (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
          ((hTd i j).fun_mul (hdW_diff i)).fun_mul (hWd j))),
      pd_const_mul 2 (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
          ((hTd i j).fun_mul (hdW_diff i)).fun_mul (hWd j))]
    have hpart2 : pd k (fun p => ∑ i, ∑ j, T p i j * dW p l i * W p.1 j) q₀ =
        ∑ i, ∑ j, T q₀ i j * pd k (fun p => dW p l i) q₀ * w₀ j := by
      rw [pd_sum _ fun i _ => DifferentiableAt.fun_sum fun j _ => ((hTd i j).fun_mul (hdW_diff i)).fun_mul (hWd j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pd_sum _ fun j _ => ((hTd i j).fun_mul (hdW_diff i)).fun_mul (hWd j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pd_mul ((hTd i j).fun_mul (hdW_diff i)) (hWd j), pd_mul (hTd i j) (hdW_diff i),
        hdW0 l i, show W q₀.1 j = w₀ j from congrFun hW0 j]
      ring
    have hpdW0 : ∀ i, pd k (fun r => W r.1 i) q₀ = ∑ m, C.Γ q₀ m k i * w₀ m := fun i => by
      dsimp only [W]; rw [pd_quadField q₀.1 w₀ A B hB_sym q₀ k i]
      simp only [sub_self, mul_zero, Finset.sum_const_zero, add_zero, A]
    have hpart1 : pd k (fun p => ∑ i, ∑ j, C.cov20 T p l i j * W p.1 i * W p.1 j) q₀ -
          ∑ m, C.Γ q₀ m k l * pd m f q₀ =
        ∑ i, ∑ j, C.cov2_20 T q₀ k l i j * w₀ i * w₀ j := by
      rw [pd_sum _ fun i _ => DifferentiableAt.fun_sum fun j _ => ((hcovT_diff i j).fun_mul (hWd i)).fun_mul (hWd j)]
      have hterm1 : ∀ i, pd k (fun p => ∑ j, C.cov20 T p l i j * W p.1 i * W p.1 j) q₀ =
          (∑ j, pd k (fun p => C.cov20 T p l i j) q₀ * w₀ i * w₀ j) +
          (∑ j, C.cov20 T q₀ l i j * (∑ m, C.Γ q₀ m k i * w₀ m) * w₀ j) +
          (∑ j, C.cov20 T q₀ l i j * w₀ i * (∑ m, C.Γ q₀ m k j * w₀ m)) := fun i => by
        rw [pd_sum _ fun j _ => ((hcovT_diff i j).fun_mul (hWd i)).fun_mul (hWd j)]
        have ht : ∀ j, pd k (fun p => C.cov20 T p l i j * W p.1 i * W p.1 j) q₀ =
            pd k (fun p => C.cov20 T p l i j) q₀ * w₀ i * w₀ j +
            C.cov20 T q₀ l i j * (∑ m, C.Γ q₀ m k i * w₀ m) * w₀ j +
            C.cov20 T q₀ l i j * w₀ i * (∑ m, C.Γ q₀ m k j * w₀ m) := fun j => by
          rw [pd_mul ((hcovT_diff i j).fun_mul (hWd i)) (hWd j), pd_mul (hcovT_diff i j) (hWd i),
            hpdW0 i, hpdW0 j, show W q₀.1 i = w₀ i from congrFun hW0 i,
            show W q₀.1 j = w₀ j from congrFun hW0 j]
          ring
        simp_rw [ht, Finset.sum_add_distrib]
      simp_rw [hterm1, Finset.sum_add_distrib, hpd_at]
      unfold ChartFlow.cov2_20
      simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hs1 : ∑ i, ∑ j, (∑ m, C.Γ q₀ m k l * C.cov20 T q₀ m i j) * w₀ i * w₀ j =
          ∑ m, C.Γ q₀ m k l * ∑ i, ∑ j, C.cov20 T q₀ m i j * w₀ i * w₀ j := by
        calc ∑ i, ∑ j, (∑ m, C.Γ q₀ m k l * C.cov20 T q₀ m i j) * w₀ i * w₀ j
            = ∑ i, ∑ j, ∑ m, C.Γ q₀ m k l * (C.cov20 T q₀ m i j * w₀ i * w₀ j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
          _ = ∑ m, ∑ i, ∑ j, C.Γ q₀ m k l * (C.cov20 T q₀ m i j * w₀ i * w₀ j) := by
              calc ∑ i, ∑ j, ∑ m, _ = ∑ i, ∑ m, ∑ j, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
                _ = ∑ m, ∑ i, ∑ j, _ := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      have hs2 : ∑ i, ∑ j, (∑ m, C.Γ q₀ i k m * C.cov20 T q₀ l m j) * w₀ i * w₀ j =
          ∑ i, ∑ j, C.cov20 T q₀ l i j * (∑ m, C.Γ q₀ m k i * w₀ m) * w₀ j := by
        calc ∑ i, ∑ j, (∑ m, C.Γ q₀ i k m * C.cov20 T q₀ l m j) * w₀ i * w₀ j
            = ∑ i, ∑ j, ∑ m, C.cov20 T q₀ l m j * (C.Γ q₀ i k m * w₀ i) * w₀ j := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
          _ = ∑ m, ∑ j, ∑ i, C.cov20 T q₀ l m j * (C.Γ q₀ i k m * w₀ i) * w₀ j := by
              calc ∑ i, ∑ j, ∑ m, _ = ∑ i, ∑ m, ∑ j, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
                _ = ∑ m, ∑ i, ∑ j, _ := Finset.sum_comm
                _ = ∑ m, ∑ j, ∑ i, _ := Finset.sum_congr rfl fun m _ => Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
      have hs3 : ∑ i, ∑ j, (∑ m, C.Γ q₀ j k m * C.cov20 T q₀ l i m) * w₀ i * w₀ j =
          ∑ i, ∑ j, C.cov20 T q₀ l i j * w₀ i * (∑ m, C.Γ q₀ m k j * w₀ m) := by
        calc ∑ i, ∑ j, (∑ m, C.Γ q₀ j k m * C.cov20 T q₀ l i m) * w₀ i * w₀ j
            = ∑ i, ∑ j, ∑ m, C.cov20 T q₀ l i m * w₀ i * (C.Γ q₀ j k m * w₀ j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
          _ = ∑ i, ∑ m, ∑ j, C.cov20 T q₀ l i m * w₀ i * (C.Γ q₀ j k m * w₀ j) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
      linarith
    rw [hpart2]; linarith
  have hanti_zero : ∑ k, ∑ l, C.Fup_c q₀ k l * (2 * ∑ i, ∑ j, T q₀ i j * pd k (fun p => dW p l i) q₀ * w₀ j) = 0 := by
    have hFs : ∀ k l, C.Fup_c q₀ l k = C.Fup_c q₀ k l := fun k l => by
      have := congrFun (congrFun (C.Fup_c_symm hq₀) k) l; simpa [Matrix.transpose_apply] using this
    set S := ∑ k, ∑ l, C.Fup_c q₀ k l * (2 * ∑ i, ∑ j, T q₀ i j * pd k (fun p => dW p l i) q₀ * w₀ j)
    have hneg : S = -S := by
      calc S = ∑ l, ∑ k, C.Fup_c q₀ k l * (2 * ∑ i, ∑ j, T q₀ i j * pd k (fun p => dW p l i) q₀ * w₀ j) :=
            Finset.sum_comm
        _ = -S := by
            dsimp only [S]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [hFs k l]
            have hinner : ∑ i, ∑ j, T q₀ i j * pd l (fun p => dW p k i) q₀ * w₀ j =
                -(∑ i, ∑ j, T q₀ i j * pd k (fun p => dW p l i) q₀ * w₀ j) := by
              rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by
                rw [hdW_anti l k i]; ring
            rw [hinner]; ring
    linarith
  unfold ChartFlow.box ChartFlow.box_20
  have hsplit_box : ∑ k, ∑ l, C.Fup_c q₀ k l * C.cov2 f q₀ k l =
      (∑ k, ∑ l, C.Fup_c q₀ k l * ∑ i, ∑ j, C.cov2_20 T q₀ k l i j * w₀ i * w₀ j) +
      (∑ k, ∑ l, C.Fup_c q₀ k l * (2 * ∑ i, ∑ j, T q₀ i j * pd k (fun p => dW p l i) q₀ * w₀ j)) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hcov2_eq k l, mul_add]
  rw [hsplit_box, hanti_zero, add_zero]
  calc ∑ k, ∑ l, C.Fup_c q₀ k l * ∑ i, ∑ j, C.cov2_20 T q₀ k l i j * w₀ i * w₀ j
      = ∑ k, ∑ l, ∑ i, ∑ j, C.Fup_c q₀ k l * C.cov2_20 T q₀ k l i j * w₀ i * w₀ j := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, ∑ k, ∑ l, C.Fup_c q₀ k l * C.cov2_20 T q₀ k l i j * w₀ i * w₀ j := by
        calc ∑ k, ∑ l, ∑ i, ∑ j, _ = ∑ k, ∑ i, ∑ l, ∑ j, _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
          _ = ∑ i, ∑ k, ∑ l, ∑ j, _ := Finset.sum_comm
          _ = ∑ i, ∑ k, ∑ j, ∑ l, _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
          _ = ∑ i, ∑ j, ∑ k, ∑ l, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]

/-- Left-derivative sign at a maximum on `[0, t₀]` with linear perturbation `φ(u₀, s) - ε * s`. -/
lemma pt_ge_of_spaceTime_max_pert {φ : (Fin n → ℝ) × ℝ → ℝ} {u₀ : Fin n → ℝ} {t₀ ε : ℝ}
    (ht₀ : 0 < t₀) (hφ_diff : DifferentiableAt ℝ φ (u₀, t₀))
    (hmax : ∀ᶠ s in 𝓝[Set.Iic t₀] t₀, φ (u₀, s) - ε * s ≤ φ (u₀, t₀) - ε * t₀) :
    ε ≤ pt φ (u₀, t₀) := by
  let ψ : ℝ → ℝ := fun s => φ (u₀, s) - ε * s
  have hφ_t : HasDerivAt (fun s => φ (u₀, s)) (pt φ (u₀, t₀)) t₀ := by
    have hcomp := hφ_diff.hasFDerivAt.comp t₀ ((hasFDerivAt_const u₀ t₀).prodMk (hasFDerivAt_id t₀))
    have hderiv := hcomp.hasDerivAt
    have h1 : (fderiv ℝ φ (u₀, t₀)) ((0 : Fin n → ℝ), (1 : ℝ)) = pt φ (u₀, t₀) := rfl
    change HasDerivAt (φ ∘ Prod.mk u₀) (pt φ (u₀, t₀)) t₀
    simpa [ContinuousLinearMap.comp_apply, h1] using hderiv
  have hψ_d : HasDerivAt ψ (pt φ (u₀, t₀) - ε) t₀ := by
    have hlin : HasDerivAt (fun s : ℝ => ε * s) ε t₀ := by simpa using (hasDerivAt_id t₀).const_mul ε
    exact hφ_t.sub hlin
  have hslope : Tendsto (fun h : ℝ => (ψ (t₀ - h) - ψ t₀) / (-h)) (𝓝[>] 0) (𝓝 (pt φ (u₀, t₀) - ε)) := by
    have hlim := hasDerivAt_iff_tendsto_slope.mp hψ_d
    have hneg : Tendsto (fun h : ℝ => t₀ - h) (𝓝[>] 0) (𝓝[≠] t₀) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun h : ℝ => t₀ - h) (𝓝[>] 0) (𝓝 (t₀ - 0)) :=
          tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
        simpa using h0
      · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        show t₀ - h ≠ t₀; linarith
    have hc := hlim.comp hneg
    refine hc.congr' (Filter.Eventually.of_forall fun h => ?_)
    simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
  have hnn : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 ≤ (ψ (t₀ - h) - ψ t₀) / (-h) := by
    have htend : Tendsto (fun h : ℝ => t₀ - h) (𝓝[>] 0) (𝓝[Set.Iic t₀] t₀) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun h : ℝ => t₀ - h) (𝓝[>] 0) (𝓝 (t₀ - 0)) :=
          tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
        simpa using h0
      · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        show t₀ - h ≤ t₀; linarith
    filter_upwards [htend.eventually hmax, self_mem_nhdsWithin] with h hle (hh : 0 < h)
    have hnum : ψ (t₀ - h) - ψ t₀ ≤ 0 := sub_nonpos.mpr hle
    exact div_nonneg_of_nonpos hnum (by linarith)
  have hge : 0 ≤ pt φ (u₀, t₀) - ε := ge_of_tendsto hslope hnn
  have _ := ht₀
  linarith

end TestFields

/-! ## 5. Makowski–Scheuer [22, Lemma 4.7], Polar Duality, and Proposition 17 (BIS1 §6) -/

section ConvexityPreservation

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [CompactSpace M] [Nonempty M]
  [IsManifold I ∞ M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)} {n : ℕ}

omit [CompactSpace M] [Nonempty M] in
private lemma gMatAt_posDef_pc {c : ℝ} (S : SpaceFormFlow I M gN c n) {y : M} {t : ℝ} (ht : t ∈ S.U)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I y)) : (S.gMatAt y t e).PosDef := by
  let C := S.chartFlowAt y
  have hq := S.origin_mem_chartDomain y ht
  have hg_pd : (S.gMatAt (S.chartMap y (S.chartOrigin y)) t (S.chartBasis y hq.1)).PosDef := by
    rw [← S.chartFlowAt_gMat y hq]; exact C.gMat_posDef hq
  let e' : Module.Basis (Fin n) ℝ (TangentSpace I (S.chartMap y (S.chartOrigin y))) :=
    (S.chartMap_origin y).symm ▸ e
  obtain ⟨P, hP, _, hg_tr, _⟩ := S.basis_change_matrices (S.chartMap y (S.chartOrigin y)) t (S.chartBasis y hq.1) e'
  have hpd' : (S.gMatAt (S.chartMap y (S.chartOrigin y)) t e').PosDef := by
    rw [hg_tr]; exact posDef_conj hP hg_pd
  have hcongr : ∀ {y₁ y₂ : M} (hy : y₁ = y₂) (b : Module.Basis (Fin n) ℝ (TangentSpace I y₂)),
      S.gMatAt y₁ t (hy.symm ▸ b) = S.gMatAt y₂ t b := fun hy b => by subst hy; rfl
  rwa [hcongr (S.chartMap_origin y) e] at hpd'

omit [CompactSpace M] [Nonempty M] in
private lemma hMatAt_posDef_pc {c : ℝ} (S : SpaceFormFlow I M gN c n) {y : M} {t : ℝ} (ht : t ∈ S.U)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I y)) : (S.hMatAt y t e).PosDef := by
  let C := S.chartFlowAt y
  have hq := S.origin_mem_chartDomain y ht
  have hh_pd : (S.hMatAt (S.chartMap y (S.chartOrigin y)) t (S.chartBasis y hq.1)).PosDef := by
    rw [← S.chartFlowAt_hMat y hq]; exact C.hMat_posDef hq
  let e' : Module.Basis (Fin n) ℝ (TangentSpace I (S.chartMap y (S.chartOrigin y))) :=
    (S.chartMap_origin y).symm ▸ e
  obtain ⟨P, hP, _, _, hh_tr⟩ := S.basis_change_matrices (S.chartMap y (S.chartOrigin y)) t (S.chartBasis y hq.1) e'
  have hpd' : (S.hMatAt (S.chartMap y (S.chartOrigin y)) t e').PosDef := by
    rw [hh_tr]; exact posDef_conj hP hh_pd
  have hcongr : ∀ {y₁ y₂ : M} (hy : y₁ = y₂) (b : Module.Basis (Fin n) ℝ (TangentSpace I y₂)),
      S.hMatAt y₁ t (hy.symm ▸ b) = S.hMatAt y₂ t b := fun hy b => by subst hy; rfl
  rwa [hcongr (S.chartMap_origin y) e] at hpd'

/-- Intrinsic maximum principal curvature `κ_max(y, t)` of a `SpaceFormFlow`. -/
def SpaceFormFlow.maxCurv {c : ℝ} (S : SpaceFormFlow I M gN c n) (y : M) (t : ℝ) : ℝ :=
  maxRayleigh (S.gMatAt y t S.stdBasis) (S.hMatAt y t S.stdBasis)

/-- Intrinsic inverse minimum principal curvature `κ_min(y, t)⁻¹ = κ̃_max(y, t)` of a `SpaceFormFlow`. -/
def SpaceFormFlow.maxInvCurv {c : ℝ} (S : SpaceFormFlow I M gN c n) (y : M) (t : ℝ) : ℝ :=
  maxRayleigh (S.gMatAt y t S.stdBasis)⁻¹ (S.hMatAt y t S.stdBasis)⁻¹

omit [CompactSpace M] [Nonempty M] in
lemma chartFlowAt_maxCurv (hn : 1 ≤ n) {c : ℝ} (S : SpaceFormFlow I M gN c n)
    (y₀ : M) {q : (Fin n → ℝ) × ℝ} (hq : q ∈ S.chartDomain y₀) :
    maxRayleigh ((S.chartFlowAt y₀).gMat q) ((S.chartFlowAt y₀).hMat q) =
      S.maxCurv (S.chartMap y₀ q.1) q.2 := by
  obtain ⟨P, hP, _, hg_tr, hh_tr⟩ :=
    S.basis_change_matrices (S.chartMap y₀ q.1) q.2 S.stdBasis (S.chartBasis y₀ hq.1)
  rw [S.chartFlowAt_gMat y₀ hq, S.chartFlowAt_hMat y₀ hq, hg_tr, hh_tr]
  exact maxRayleigh_conj hn hP (gMatAt_posDef_pc S hq.2 S.stdBasis)
    (posDef_symm (hMatAt_posDef_pc S hq.2 S.stdBasis))

omit [CompactSpace M] [Nonempty M] in
lemma chartFlowAt_maxInvCurv (hn : 1 ≤ n) {c : ℝ} (S : SpaceFormFlow I M gN c n)
    (y₀ : M) {q : (Fin n → ℝ) × ℝ} (hq : q ∈ S.chartDomain y₀) :
    maxRayleigh ((S.chartFlowAt y₀).ginv q) ((S.chartFlowAt y₀).bMat q) =
      S.maxInvCurv (S.chartMap y₀ q.1) q.2 := by
  obtain ⟨P, hP, _, hg_tr, hh_tr⟩ :=
    S.basis_change_matrices (S.chartMap y₀ q.1) q.2 S.stdBasis (S.chartBasis y₀ hq.1)
  have hg_pd := gMatAt_posDef_pc S (y := S.chartMap y₀ q.1) hq.2 S.stdBasis
  have hh_pd := hMatAt_posDef_pc S (y := S.chartMap y₀ q.1) hq.2 S.stdBasis
  have hg_u : IsUnit (S.gMatAt (S.chartMap y₀ q.1) q.2 S.stdBasis).det :=
    isUnit_iff_ne_zero.mpr hg_pd.det_pos.ne'
  have hh_u : IsUnit (S.hMatAt (S.chartMap y₀ q.1) q.2 S.stdBasis).det :=
    isUnit_iff_ne_zero.mpr hh_pd.det_pos.ne'
  have hPT : IsUnit Pᵀ.det := by simpa [Matrix.det_transpose] using hP
  have hginv_pd : (S.gMatAt (S.chartMap y₀ q.1) q.2 S.stdBasis)⁻¹.PosDef := by
    have heq : (S.gMatAt (S.chartMap y₀ q.1) q.2 S.stdBasis)⁻¹ =
        ((S.gMatAt (S.chartMap y₀ q.1) q.2 S.stdBasis)⁻¹)ᵀ *
          S.gMatAt (S.chartMap y₀ q.1) q.2 S.stdBasis *
          (S.gMatAt (S.chartMap y₀ q.1) q.2 S.stdBasis)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, posDef_symm hg_pd, Matrix.nonsing_inv_mul _ hg_u, Matrix.one_mul]
    rw [heq]; exact posDef_conj (by rw [Matrix.det_nonsing_inv]; exact hg_u.ringInverse) hg_pd
  have hhinv_sym : ((S.hMatAt (S.chartMap y₀ q.1) q.2 S.stdBasis)⁻¹)ᵀ =
      (S.hMatAt (S.chartMap y₀ q.1) q.2 S.stdBasis)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, posDef_symm hh_pd]
  unfold ChartFlow.ginv ChartFlow.bMat SpaceFormFlow.maxInvCurv
  rw [S.chartFlowAt_gMat y₀ hq, S.chartFlowAt_hMat y₀ hq, hg_tr, hh_tr,
    inv_conj_transpose hP hg_u, inv_conj_transpose hP hh_u]
  have hPinvT : ((Pᵀ)⁻¹)ᵀ = P⁻¹ := by rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
  rw [← hPinvT]
  exact maxRayleigh_conj hn (by rw [Matrix.det_nonsing_inv]; exact hPT.ringInverse) hginv_pd hhinv_sym

omit [CompactSpace M] [Nonempty M] in
lemma continuousOn_maxCurv (hn : 1 ≤ n) {c : ℝ} (S : SpaceFormFlow I M gN c n) :
    ContinuousOn (fun p : M × ℝ => S.maxCurv p.1 p.2) ((Set.univ : Set M) ×ˢ S.U) := by
  intro p hp
  let C := S.chartFlowAt p.1
  have hq₀ := S.origin_mem_chartDomain p.1 hp.2
  have hφ_cont : ContinuousAt (fun q => maxRayleigh (C.gMat q) (C.hMat q)) (S.chartOrigin p.1, p.2) :=
    (continuousAt_maxRayleigh hn (C.gMat_posDef hq₀)).comp
      (f := fun q => (C.gMat q, C.hMat q))
      (((C.contDiffAt_gMat hq₀).continuousAt).prodMk ((C.contDiffAt_hMat hq₀).continuousAt))
  refine (S.continuousAt_of_chart hp.2 hφ_cont fun q hq => chartFlowAt_maxCurv hn S p.1 hq).continuousWithinAt

omit [CompactSpace M] [Nonempty M] in
lemma continuousOn_maxInvCurv (hn : 1 ≤ n) {c : ℝ} (S : SpaceFormFlow I M gN c n) :
    ContinuousOn (fun p : M × ℝ => S.maxInvCurv p.1 p.2) ((Set.univ : Set M) ×ˢ S.U) := by
  intro p hp
  let C := S.chartFlowAt p.1
  have hq₀ := S.origin_mem_chartDomain p.1 hp.2
  have hginv_pd : (C.ginv (S.chartOrigin p.1, p.2)).PosDef := by
    have hg_pd := C.gMat_posDef hq₀
    have hg_u := C.gMat_det_isUnit hq₀
    have heq : C.ginv (S.chartOrigin p.1, p.2) =
        (C.ginv (S.chartOrigin p.1, p.2))ᵀ * C.gMat (S.chartOrigin p.1, p.2) * C.ginv (S.chartOrigin p.1, p.2) := by
      unfold ChartFlow.ginv
      rw [Matrix.transpose_nonsing_inv, posDef_symm hg_pd, Matrix.nonsing_inv_mul _ hg_u, Matrix.one_mul]
    rw [heq]; exact posDef_conj (by unfold ChartFlow.ginv; rw [Matrix.det_nonsing_inv]; exact hg_u.ringInverse) hg_pd
  have hφ_cont : ContinuousAt (fun q => maxRayleigh (C.ginv q) (C.bMat q)) (S.chartOrigin p.1, p.2) :=
    (continuousAt_maxRayleigh hn hginv_pd).comp
      (f := fun q => (C.ginv q, C.bMat q))
      (((C.contDiffAt_ginv hq₀).continuousAt).prodMk ((C.contDiffAt_bMat hq₀).continuousAt))
  refine (S.continuousAt_of_chart hp.2 hφ_cont fun q hq => chartFlowAt_maxInvCurv hn S p.1 hq).continuousWithinAt

/-- **Makowski–Scheuer [22, Lemma 4.7]** (BIS1 §6, p. 1074, Eq. (6.1)):
For a strictly convex solution of the dual expanding flow `∂_t x̃ = f̃(κ̃)^{-p} ν̃` (`F̃ = -f̃^{-p}`,
`0 < p < ∞`, `f` convex) in a space form of constant sectional curvature `c = 1`, the maximum
principal curvature does not exceed its initial maximum:
`max_{M_t} κ̃_max ≤ max_{M_0} κ̃_max` for all `t ∈ [0, T)`. -/
theorem makowski_scheuer_lemma_4_7 (hn : 1 ≤ n)
    (S : SpaceFormFlow I M gN 1 n)
    (f : PosOneHomCurvatureFn n)
    (hconv : ConvexOn ℝ (posCone n) f.Φ)
    {p : ℝ} (hp : 0 < p)
    (hF_eq : S.F = dualPowerOp f p) :
    ∃ M₀ : ℝ, 0 < M₀ ∧
      (∀ y : M, S.maxCurv y 0 ≤ M₀) ∧
      (∀ y : M, ∀ t ∈ Set.Ico 0 S.T, S.maxCurv y t ≤ M₀) := by
  have hcont0 : ContinuousOn (fun y : M => S.maxCurv y 0) Set.univ :=
    ContinuousOn.comp (f := fun y : M => (y, (0 : ℝ))) (g := fun p : M × ℝ => S.maxCurv p.1 p.2)
      (continuousOn_maxCurv hn S) (continuous_id.prodMk continuous_const).continuousOn
      (fun y _ => ⟨trivial, S.hIco ⟨le_rfl, S.hT⟩⟩)
  obtain ⟨y_init, _, hy_init⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont0
  set M₀ : ℝ := S.maxCurv y_init 0
  have hM₀_pos : 0 < M₀ :=
    maxRayleigh_pos hn (gMatAt_posDef_pc S (S.hIco ⟨le_rfl, S.hT⟩) S.stdBasis)
      (hMatAt_posDef_pc S (S.hIco ⟨le_rfl, S.hT⟩) S.stdBasis)
  refine ⟨M₀, hM₀_pos, fun y => hy_init (Set.mem_univ y), fun y_arg t_arg ht_arg => ?_⟩
  by_contra hgt
  push Not at hgt
  have ht_pos : 0 < t_arg := lt_of_le_of_ne ht_arg.1 fun h0 => by
    subst h0; exact not_lt_of_ge (hy_init (Set.mem_univ y_arg)) hgt
  let ε : ℝ := (S.maxCurv y_arg t_arg - M₀) / (2 * t_arg)
  have hε_pos : 0 < ε := by positivity
  let Ψ : M × ℝ → ℝ := fun q => S.maxCurv q.1 q.2 - ε * q.2
  have hK_sub : (Set.univ : Set M) ×ˢ Set.Icc 0 t_arg ⊆ (Set.univ : Set M) ×ˢ S.U :=
    Set.prod_mono Subset.rfl fun s hs => S.hIco ⟨hs.1, lt_of_le_of_lt hs.2 ht_arg.2⟩
  have hΨ_cont : ContinuousOn Ψ ((Set.univ : Set M) ×ˢ Set.Icc 0 t_arg) :=
    ((continuousOn_maxCurv hn S).mono hK_sub).sub (continuousOn_const.mul continuousOn_snd)
  have hK_ne : ((Set.univ : Set M) ×ˢ Set.Icc 0 t_arg).Nonempty := ⟨(y_arg, t_arg), trivial, ht_arg.1, le_rfl⟩
  obtain ⟨⟨y₀, t₀⟩, ⟨_, ht₀_Icc⟩, hmax_Ψ⟩ :=
    (isCompact_univ.prod isCompact_Icc).exists_isMaxOn hK_ne hΨ_cont
  have hΨ_gt : M₀ < Ψ (y₀, t₀) := by
    have h1 : Ψ (y_arg, t_arg) ≤ Ψ (y₀, t₀) := hmax_Ψ ⟨trivial, ht_arg.1, le_rfl⟩
    have h2 : Ψ (y_arg, t_arg) = M₀ + (S.maxCurv y_arg t_arg - M₀) / 2 := by
      dsimp only [Ψ, ε]; field_simp [ht_pos.ne']; ring
    linarith
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_Icc.1 fun h0 => by
    have hle : Ψ (y₀, t₀) ≤ M₀ := by
      dsimp only [Ψ]; rw [← h0, mul_zero, sub_zero]; exact hy_init (Set.mem_univ y₀)
    linarith
  have ht₀_U : t₀ ∈ S.U := S.hIco ⟨ht₀_Icc.1, lt_of_le_of_lt ht₀_Icc.2 ht_arg.2⟩
  let C := S.chartFlowAt y₀
  let q₀ := (S.chartOrigin y₀, t₀)
  have hq₀ : q₀ ∈ C.Ω := S.origin_mem_chartDomain y₀ ht₀_U
  set μ : ℝ := maxRayleigh (C.gMat q₀) (C.hMat q₀)
  have hμ_eq : μ = S.maxCurv y₀ t₀ := by
    have h := chartFlowAt_maxCurv hn S y₀ hq₀
    simpa [μ, C, q₀, S.chartMap_origin y₀] using h
  have hμ_pos : 0 < μ := maxRayleigh_pos hn (C.gMat_posDef hq₀) (C.hMat_posDef hq₀)
  obtain ⟨v₀, hv₀_g, hv₀_h, hv₀_eig⟩ := exists_maxRayleigh_vec hn (C.gMat_posDef hq₀) (C.hMat_symm hq₀)
  obtain ⟨V, hV_sm, hV_pt, hV0, hV_prop⟩ := test_vec_field_box_02 C hq₀ v₀
  let N_f : (Fin n → ℝ) × ℝ → ℝ := fun p => ∑ i, ∑ j, C.hMat p i j * V p.1 i * V p.1 j
  let D_f : (Fin n → ℝ) × ℝ → ℝ := fun p => ∑ i, ∑ j, C.gMat p i j * V p.1 i * V p.1 j
  let φ : (Fin n → ℝ) × ℝ → ℝ := fun p => N_f p / D_f p
  have hsum_h : ∑ i, ∑ j, C.hMat q₀ i j * v₀ i * v₀ j = μ := by
    have h1 : ∑ i, ∑ j, C.hMat q₀ i j * v₀ i * v₀ j = dotProduct v₀ ((C.hMat q₀).mulVec v₀) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    exact h1.trans hv₀_h
  have hsum_g : ∑ i, ∑ j, C.gMat q₀ i j * v₀ i * v₀ j = 1 := by
    have h1 : ∑ i, ∑ j, C.gMat q₀ i j * v₀ i * v₀ j = dotProduct v₀ ((C.gMat q₀).mulVec v₀) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    exact h1.trans hv₀_g
  have hN0 : N_f q₀ = μ := by
    dsimp only [N_f]; rw [show V q₀.1 = v₀ from hV0]; exact hsum_h
  have hD0 : D_f q₀ = 1 := by
    dsimp only [D_f]; rw [show V q₀.1 = v₀ from hV0]; exact hsum_g
  have hN_sm : ContDiffAt ℝ ∞ N_f q₀ :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      ((C.contDiffAt_hMat_entry hq₀ i j).mul (hV_sm i).contDiffAt).mul (hV_sm j).contDiffAt
  have hD_sm : ContDiffAt ℝ ∞ D_f q₀ :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      ((C.contDiffAt_gMat_entry hq₀ i j).mul (hV_sm i).contDiffAt).mul (hV_sm j).contDiffAt
  have hφ_sm : ContDiffAt ℝ ∞ φ q₀ := hN_sm.div hD_sm (by rw [hD0]; norm_num)
  -- `φ(p) ≤ maxRayleigh (C.gMat p) (C.hMat p) = S.maxCurv (chartMap y₀ p.1) p.2` near `q₀`!
  have hV_ne_near : ∀ᶠ p in 𝓝 q₀, V p.1 ≠ 0 := by
    have hD_pos_near : ∀ᶠ p in 𝓝 q₀, 0 < D_f p :=
      hD_sm.continuousAt.eventually (isOpen_Ioi.mem_nhds (by rw [hD0]; norm_num))
    filter_upwards [hD_pos_near] with p hp h0
    have : D_f p = 0 := by simp [D_f, h0]
    linarith
  have hφ_le_near : ∀ᶠ p in 𝓝 q₀, φ p ≤ S.maxCurv (S.chartMap y₀ p.1) p.2 := by
    filter_upwards [C.isOpen_Ω.mem_nhds hq₀, hV_ne_near] with p hp hVp
    rw [← chartFlowAt_maxCurv hn S y₀ hp]
    have hle := maxRayleigh_le (C.hMat p) (C.gMat_posDef hp) hVp
    have hN_eq : N_f p = dotProduct (V p.1) ((C.hMat p).mulVec (V p.1)) := by
      simp only [N_f, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hD_eq : D_f p = dotProduct (V p.1) ((C.gMat p).mulVec (V p.1)) := by
      simp only [D_f, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simpa [φ, hN_eq, hD_eq] using hle
  -- 1. Spatial local maximum at `q₀`: `0 ≥ C.box φ q₀`!
  have hloc_max_u : IsLocalMax (fun u => φ (u, t₀)) (S.chartOrigin y₀) := by
    have hslice : ∀ᶠ u in 𝓝 (S.chartOrigin y₀), φ (u, t₀) ≤ S.maxCurv (S.chartMap y₀ u) t₀ :=
      ((continuous_id.prodMk continuous_const).continuousAt (x := S.chartOrigin y₀)).eventually hφ_le_near
    filter_upwards [hslice] with u hu
    have hmax_u : Ψ (S.chartMap y₀ u, t₀) ≤ Ψ (y₀, t₀) := hmax_Ψ ⟨trivial, ht₀_Icc⟩
    have hφ0 : φ (S.chartOrigin y₀, t₀) = S.maxCurv y₀ t₀ := by dsimp only [φ]; rw [hN0, hD0, div_one, hμ_eq]
    dsimp only [Ψ] at hmax_u
    linarith
  have hFup_pd : (C.Fup_c q₀).PosDef := by
    unfold ChartFlow.Fup_c; rw [show C.F = dualPowerOp f p from hF_eq]
    exact Fup_posDef _ (dualPowerOp_mono f hp) (C.gMat_posDef hq₀) (C.hMat_posDef hq₀)
  have hbox_np : C.box φ q₀ ≤ 0 := by
    have h1 := trace_posDef_hess_nonpos_of_isLocalMax hFup_pd (hφ_sm.of_le (by simp)) hloc_max_u
    have hpd0 : ∀ l, pd l φ q₀ = 0 := fun l =>
      pd_eq_zero_of_isLocalMax (hφ_sm.differentiableAt (by simp)) hloc_max_u l
    unfold ChartFlow.box ChartFlow.cov2 ChartFlow.covCov ChartFlow.cov1
    have hbox_eq : ∑ i, ∑ j, C.Fup_c q₀ i j * (pd i (pd j φ) q₀ - ∑ m, C.Γ q₀ m i j * pd m φ q₀) =
        ∑ i, ∑ j, C.Fup_c q₀ i j * pd i (pd j φ) q₀ := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have h0 : ∑ m, C.Γ q₀ m i j * pd m φ q₀ = 0 := Finset.sum_eq_zero fun m _ => by rw [hpd0 m, mul_zero]
      rw [h0, sub_zero]
    rw [hbox_eq]
    exact h1
  -- 2. Time-perturbation left-maximum at `t₀`: `ε ≤ pt φ q₀`!
  have hpt_ge : ε ≤ pt φ q₀ := by
    refine pt_ge_of_spaceTime_max_pert ht₀_pos (hφ_sm.differentiableAt (by simp)) ?_
    have hslice : ∀ᶠ s in 𝓝 t₀, φ (S.chartOrigin y₀, s) ≤ S.maxCurv y₀ s := by
      have h1 := ((continuous_const.prodMk continuous_id).continuousAt (x := t₀)).eventually hφ_le_near
      filter_upwards [h1] with s hs; simpa [S.chartMap_origin y₀] using hs
    have hIcc_ev : ∀ᶠ s in 𝓝[Set.Iic t₀] t₀, s ∈ Set.Icc 0 t_arg := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht₀_pos), self_mem_nhdsWithin] with s hs0 hs_le
      exact ⟨le_of_lt hs0, le_trans hs_le ht₀_Icc.2⟩
    filter_upwards [nhdsWithin_le_nhds hslice, hIcc_ev] with s hs hsIcc
    have hmax_s : Ψ (y₀, s) ≤ Ψ (y₀, t₀) := hmax_Ψ ⟨trivial, hsIcc⟩
    have hφ0 : φ (S.chartOrigin y₀, t₀) = S.maxCurv y₀ t₀ := by dsimp only [φ]; rw [hN0, hD0, div_one, hμ_eq]
    dsimp only [Ψ] at hmax_s
    linarith
  -- 3. Compute `pt φ q₀ - C.box φ q₀ < 0` from `lemma_2_5` + `lemma_2_1` + `dualPowerOp_Fhess_nonpos`!
  obtain ⟨hdD_eq, hboxD_eq⟩ := hV_prop C.gMat (fun r _ => C.gMat_symm r) (fun i j => C.contDiffAt_gMat_entry hq₀ i j)
  obtain ⟨_, hboxN_eq⟩ := hV_prop C.hMat (fun r hr => C.hMat_symm hr) (fun i j => C.contDiffAt_hMat_entry hq₀ i j)
  have hdD0 : ∀ l, pd l D_f q₀ = 0 := fun l => by
    rw [hdD_eq l]; simp [C.cov02_g_eq_zero hq₀]
  have hboxD0 : C.box D_f q₀ = 0 := by
    rw [hboxD_eq]
    have hbox_g0 : ∀ i j, C.box_02 C.gMat q₀ i j = 0 := fun i j => by
      unfold ChartFlow.box_02 ChartFlow.cov2_02
      have hcov_ev : ∀ l a b, (fun r => C.cov02 C.gMat r l a b) =ᶠ[𝓝 q₀] fun _ => 0 := fun l a b => by
        filter_upwards [C.isOpen_Ω.mem_nhds hq₀] with r hr; exact C.cov02_g_eq_zero hr l a b
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
      have hpd0 : pd k (fun r => C.cov02 C.gMat r l i j) q₀ = 0 := by
        rw [pd_congr (hcov_ev l i j), pd_const]
      simp [hpd0, C.cov02_g_eq_zero hq₀]
    simp [hbox_g0]
  have hptN : pt N_f q₀ = ∑ i, ∑ j, pt (fun r => C.hMat r i j) q₀ * v₀ i * v₀ j := by
    dsimp only [N_f]
    rw [pt_sum _ fun i _ => DifferentiableAt.fun_sum fun j _ =>
      (((C.contDiffAt_hMat_entry hq₀ i j).differentiableAt (by simp)).fun_mul ((hV_sm i).contDiffAt.differentiableAt (by simp))).fun_mul
        ((hV_sm j).contDiffAt.differentiableAt (by simp))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pt_sum _ fun j _ =>
      (((C.contDiffAt_hMat_entry hq₀ i j).differentiableAt (by simp)).fun_mul ((hV_sm i).contDiffAt.differentiableAt (by simp))).fun_mul
        ((hV_sm j).contDiffAt.differentiableAt (by simp))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pt_mul (((C.contDiffAt_hMat_entry hq₀ i j).differentiableAt (by simp)).fun_mul ((hV_sm i).contDiffAt.differentiableAt (by simp)))
        ((hV_sm j).contDiffAt.differentiableAt (by simp)),
      pt_mul ((C.contDiffAt_hMat_entry hq₀ i j).differentiableAt (by simp)) ((hV_sm i).contDiffAt.differentiableAt (by simp)),
      hV_pt q₀ i, hV_pt q₀ j, show V q₀.1 i = v₀ i from congrFun hV0 i, show V q₀.1 j = v₀ j from congrFun hV0 j]
    ring
  have hptD : pt D_f q₀ = ∑ i, ∑ j, pt (fun r => C.gMat r i j) q₀ * v₀ i * v₀ j := by
    dsimp only [D_f]
    rw [pt_sum _ fun i _ => DifferentiableAt.fun_sum fun j _ =>
      (((C.contDiffAt_gMat_entry hq₀ i j).differentiableAt (by simp)).fun_mul ((hV_sm i).contDiffAt.differentiableAt (by simp))).fun_mul
        ((hV_sm j).contDiffAt.differentiableAt (by simp))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pt_sum _ fun j _ =>
      (((C.contDiffAt_gMat_entry hq₀ i j).differentiableAt (by simp)).fun_mul ((hV_sm i).contDiffAt.differentiableAt (by simp))).fun_mul
        ((hV_sm j).contDiffAt.differentiableAt (by simp))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pt_mul (((C.contDiffAt_gMat_entry hq₀ i j).differentiableAt (by simp)).fun_mul ((hV_sm i).contDiffAt.differentiableAt (by simp)))
        ((hV_sm j).contDiffAt.differentiableAt (by simp)),
      pt_mul ((C.contDiffAt_gMat_entry hq₀ i j).differentiableAt (by simp)) ((hV_sm i).contDiffAt.differentiableAt (by simp)),
      hV_pt q₀ i, hV_pt q₀ j, show V q₀.1 i = v₀ i from congrFun hV0 i, show V q₀.1 j = v₀ j from congrFun hV0 j]
    ring
  have hpar := parabolic_quotient_at_crit C (hN_sm.of_le (WithTop.coe_le_coe.mpr le_top))
    (hD_sm.of_le (WithTop.coe_le_coe.mpr le_top)) hN0 hD0 hdD0
  rw [hptN, hptD, hboxN_eq, hboxD0, sub_zero] at hpar
  -- Evaluate the contracted terms using `hv₀_g`, `hv₀_h`, `hv₀_eig` (`h2(v₀, v₀) = μ²`) and `lemma_2_5`!
  have hv₀_h2 : ∑ i, ∑ j, C.h2Mat q₀ i j * v₀ i * v₀ j = μ ^ 2 := by
    have h1 : ∑ i, ∑ j, C.h2Mat q₀ i j * v₀ i * v₀ j = dotProduct v₀ ((C.hMat q₀ * (C.gMat q₀)⁻¹ * C.hMat q₀).mulVec v₀) := by
      unfold ChartFlow.h2Mat ChartFlow.ginv; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv₀_eig,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (C.gMat_det_isUnit hq₀),
      Matrix.one_mulVec, Matrix.mulVec_smul, hv₀_eig, dotProduct_smul, dotProduct_smul, hv₀_g]
    dsimp only [μ]; simp [sq]
  -- Concavity term `F^{kl,rs} (v₀^i ∇_i h_{rs}) (v₀^j ∇_j h_{kl}) ≤ 0`:
  let Y : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k l => ∑ i, v₀ i * C.cov02 C.hMat q₀ i k l
  have hY_sym : Yᵀ = Y := by
    ext k l; simp only [Matrix.transpose_apply, Y, Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [C.cov02_hMat_symm_23 hq₀ i l k]
  have hhess_np : ∑ i, ∑ j, (∑ k, ∑ l, ∑ r, ∑ s, C.Fhess_c q₀ k l r s * C.cov02 C.hMat q₀ i r s *
      C.cov02 C.hMat q₀ j k l) * v₀ i * v₀ j ≤ 0 := by
    have hre : ∑ i, ∑ j, (∑ k, ∑ l, ∑ r, ∑ s, C.Fhess_c q₀ k l r s * C.cov02 C.hMat q₀ i r s *
        C.cov02 C.hMat q₀ j k l) * v₀ i * v₀ j = Fhess (dualPowerOp f p) (C.gMat q₀) (C.hMat q₀) Y Y := by
      rw [Fhess_eq_sum _ (C.gMat_posDef hq₀) (C.hMat_posDef hq₀) hY_sym hY_sym]
      simp only [ChartFlow.Fhess_c, show C.F = dualPowerOp f p from hF_eq, Y, Matrix.of_apply]
      calc ∑ i, ∑ j, (∑ k, ∑ l, ∑ r, ∑ s, FhessComp (dualPowerOp f p) (C.gMat q₀) (C.hMat q₀) k l r s *
              C.cov02 C.hMat q₀ i r s * C.cov02 C.hMat q₀ j k l) * v₀ i * v₀ j
          = ∑ i, ∑ j, ∑ k, ∑ l, ∑ r, ∑ s, FhessComp (dualPowerOp f p) (C.gMat q₀) (C.hMat q₀) k l r s *
              (v₀ j * C.cov02 C.hMat q₀ j k l) * (v₀ i * C.cov02 C.hMat q₀ i r s) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp_rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
              Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
        _ = ∑ k, ∑ l, ∑ r, ∑ s, ∑ j, ∑ i, FhessComp (dualPowerOp f p) (C.gMat q₀) (C.hMat q₀) k l r s *
              (v₀ j * C.cov02 C.hMat q₀ j k l) * (v₀ i * C.cov02 C.hMat q₀ i r s) := by
            calc ∑ i, ∑ j, ∑ k, ∑ l, ∑ r, ∑ s, _
                = ∑ j, ∑ i, ∑ k, ∑ l, ∑ r, ∑ s, _ := Finset.sum_comm
              _ = ∑ j, ∑ k, ∑ i, ∑ l, ∑ r, ∑ s, _ := Finset.sum_congr rfl fun j _ => Finset.sum_comm
              _ = ∑ k, ∑ j, ∑ i, ∑ l, ∑ r, ∑ s, _ := Finset.sum_comm
              _ = ∑ k, ∑ j, ∑ l, ∑ i, ∑ r, ∑ s, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
              _ = ∑ k, ∑ l, ∑ j, ∑ i, ∑ r, ∑ s, _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
              _ = ∑ k, ∑ l, ∑ j, ∑ r, ∑ i, ∑ s, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
                    Finset.sum_congr rfl fun j _ => Finset.sum_comm
              _ = ∑ k, ∑ l, ∑ r, ∑ j, ∑ i, ∑ s, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
              _ = ∑ k, ∑ l, ∑ r, ∑ j, ∑ s, ∑ i, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
                    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
              _ = ∑ k, ∑ l, ∑ r, ∑ s, ∑ j, ∑ i, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
                    Finset.sum_congr rfl fun r _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
              Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
    rw [hre]; exact dualPowerOp_Fhess_nonpos f hconv hp (C.gMat_posDef hq₀) (C.hMat_posDef hq₀) hY_sym
  -- Expand `(pt h - box_02 h - μ * pt g)(v₀, v₀)` and apply `dual_max_eigen_zero_order_neg`:
  have hF_neg : C.Fval q₀ < 0 := by
    unfold ChartFlow.Fval; rw [show C.F = dualPowerOp f p from hF_eq]
    exact dualPowerOp_neg f hp (C.gMat_posDef hq₀) (C.hMat_posDef hq₀)
  have hzero_neg := dual_max_eigen_zero_order_neg C.F (by rw [show C.F = dualPowerOp f p from hF_eq]; exact dualPowerOp_mono f hp)
    (C.gMat_posDef hq₀) (C.hMat_posDef hq₀) hF_neg hμ_pos (fun w => maxRayleigh_quad_le (C.hMat q₀) (C.gMat_posDef hq₀) w)
  have hcomb : (∑ i, ∑ j, pt (fun r => C.hMat r i j) q₀ * v₀ i * v₀ j) -
        (∑ i, ∑ j, C.box_02 C.hMat q₀ i j * v₀ i * v₀ j) -
        μ * (∑ i, ∑ j, pt (fun r => C.gMat r i j) q₀ * v₀ i * v₀ j) =
      (∑ i, ∑ j, (∑ k, ∑ l, ∑ r, ∑ s, C.Fhess_c q₀ k l r s * C.cov02 C.hMat q₀ i r s *
          C.cov02 C.hMat q₀ j k l) * v₀ i * v₀ j) +
      (((∑ k, ∑ l, C.Fup_c q₀ k l * C.h2Mat q₀ k l) - C.trF q₀) * μ -
        (C.Fval q₀ + ∑ k, ∑ l, C.Fup_c q₀ k l * C.hMat q₀ k l) * μ ^ 2 +
        (C.Fval q₀ + ∑ k, ∑ l, C.Fup_c q₀ k l * C.hMat q₀ k l) +
        2 * C.Fval q₀ * μ ^ 2) := by
    have hdiff : (∑ i, ∑ j, pt (fun r => C.hMat r i j) q₀ * v₀ i * v₀ j) -
          (∑ i, ∑ j, C.box_02 C.hMat q₀ i j * v₀ i * v₀ j) =
        ∑ i, ∑ j, (pt (fun r => C.hMat r i j) q₀ - C.box_02 C.hMat q₀ i j) * v₀ i * v₀ j := by
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hptg_sum : μ * (∑ i, ∑ j, pt (fun r => C.gMat r i j) q₀ * v₀ i * v₀ j) = -2 * C.Fval q₀ * μ ^ 2 := by
      have h1 : ∑ i, ∑ j, pt (fun r => C.gMat r i j) q₀ * v₀ i * v₀ j = -2 * C.Fval q₀ * μ := by
        simp_rw [C.lemma_2_1 hq₀]
        have : ∑ i, ∑ j, (-2 * C.Fval q₀ * C.hMat q₀ i j) * v₀ i * v₀ j =
            (-2 * C.Fval q₀) * ∑ i, ∑ j, C.hMat q₀ i j * v₀ i * v₀ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [this, hsum_h]
      rw [h1]; ring
    rw [hdiff, hptg_sum]
    set A1 := (∑ k, ∑ l, C.Fup_c q₀ k l * C.h2Mat q₀ k l) - C.trF q₀
    set A2 := C.Fval q₀ + ∑ k, ∑ l, C.Fup_c q₀ k l * C.hMat q₀ k l
    have hstep : ∑ i, ∑ j, (pt (fun r => C.hMat r i j) q₀ - C.box_02 C.hMat q₀ i j) * v₀ i * v₀ j =
        (∑ i, ∑ j, (∑ k, ∑ l, ∑ r, ∑ s, C.Fhess_c q₀ k l r s * C.cov02 C.hMat q₀ i r s *
            C.cov02 C.hMat q₀ j k l) * v₀ i * v₀ j) +
        A1 * (∑ i, ∑ j, C.hMat q₀ i j * v₀ i * v₀ j) -
        A2 * (∑ i, ∑ j, C.h2Mat q₀ i j * v₀ i * v₀ j) +
        A2 * (∑ i, ∑ j, C.gMat q₀ i j * v₀ i * v₀ j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [C.lemma_2_5 hq₀ i j]; dsimp only [A1, A2]; ring
    rw [hstep, hsum_h, hv₀_h2, hsum_g]; ring
  have hstrict_neg : C.Fval q₀ * (μ ^ 2 + 1) < 0 := mul_neg_of_neg_of_pos hF_neg (by positivity)
  change ((∑ k, ∑ l, C.Fup_c q₀ k l * C.h2Mat q₀ k l) - C.trF q₀) * μ -
      (C.Fval q₀ + ∑ k, ∑ l, C.Fup_c q₀ k l * C.hMat q₀ k l) * μ ^ 2 +
      (C.Fval q₀ + ∑ k, ∑ l, C.Fup_c q₀ k l * C.hMat q₀ k l) +
      2 * C.Fval q₀ * μ ^ 2 ≤ C.Fval q₀ * (μ ^ 2 + 1) at hzero_neg
  linarith

/-- **Uniform lower curvature bound for contracting flows in `S^{n+1}`** (`c = 1`, `F = f^p`,
`0 < p < ∞`, `f` convex): `max_{M_t} κ_min⁻¹ ≤ max_{M_0} κ_min⁻¹` for all `t ∈ [0, T)`. -/
theorem uniform_maxInvCurv_bound (hn : 1 ≤ n)
    (S : SpaceFormFlow I M gN 1 n)
    (f : PosOneHomCurvatureFn n)
    (hconv : ConvexOn ℝ (posCone n) f.Φ)
    {p : ℝ} (hp : 0 < p)
    (hF_eq : S.F = powerOp f p) :
    ∃ M₀ : ℝ, 0 < M₀ ∧
      (∀ y : M, S.maxInvCurv y 0 ≤ M₀) ∧
      (∀ y : M, ∀ t ∈ Set.Ico 0 S.T, S.maxInvCurv y t ≤ M₀) := by
  have hcont0 : ContinuousOn (fun y : M => S.maxInvCurv y 0) Set.univ :=
    ContinuousOn.comp (f := fun y : M => (y, (0 : ℝ))) (g := fun p : M × ℝ => S.maxInvCurv p.1 p.2)
      (continuousOn_maxInvCurv hn S) (continuous_id.prodMk continuous_const).continuousOn
      (fun y _ => ⟨trivial, S.hIco ⟨le_rfl, S.hT⟩⟩)
  obtain ⟨y_init, _, hy_init⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont0
  set M₀ : ℝ := S.maxInvCurv y_init 0
  have hM₀_pos : 0 < M₀ := by
    have hg0 := gMatAt_posDef_pc S (y := y_init) (S.hIco ⟨le_rfl, S.hT⟩) S.stdBasis
    have hh0 := hMatAt_posDef_pc S (y := y_init) (S.hIco ⟨le_rfl, S.hT⟩) S.stdBasis
    have hgi : (S.gMatAt y_init 0 S.stdBasis)⁻¹.PosDef := by
      have hu : IsUnit (S.gMatAt y_init 0 S.stdBasis).det := isUnit_iff_ne_zero.mpr hg0.det_pos.ne'
      have heq : (S.gMatAt y_init 0 S.stdBasis)⁻¹ =
          ((S.gMatAt y_init 0 S.stdBasis)⁻¹)ᵀ * S.gMatAt y_init 0 S.stdBasis * (S.gMatAt y_init 0 S.stdBasis)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, posDef_symm hg0, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      rw [heq]; exact posDef_conj (by rw [Matrix.det_nonsing_inv]; exact hu.ringInverse) hg0
    have hhi : (S.hMatAt y_init 0 S.stdBasis)⁻¹.PosDef := by
      have hu : IsUnit (S.hMatAt y_init 0 S.stdBasis).det := isUnit_iff_ne_zero.mpr hh0.det_pos.ne'
      have heq : (S.hMatAt y_init 0 S.stdBasis)⁻¹ =
          ((S.hMatAt y_init 0 S.stdBasis)⁻¹)ᵀ * S.hMatAt y_init 0 S.stdBasis * (S.hMatAt y_init 0 S.stdBasis)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, posDef_symm hh0, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      rw [heq]; exact posDef_conj (by rw [Matrix.det_nonsing_inv]; exact hu.ringInverse) hh0
    exact maxRayleigh_pos hn hgi hhi
  refine ⟨M₀, hM₀_pos, fun y => hy_init (Set.mem_univ y), fun y_arg t_arg ht_arg => ?_⟩
  by_contra hgt
  push Not at hgt
  have ht_pos : 0 < t_arg := lt_of_le_of_ne ht_arg.1 fun h0 => by
    subst h0; exact not_lt_of_ge (hy_init (Set.mem_univ y_arg)) hgt
  let ε : ℝ := (S.maxInvCurv y_arg t_arg - M₀) / (2 * t_arg)
  have hε_pos : 0 < ε := by positivity
  let Ψ : M × ℝ → ℝ := fun q => S.maxInvCurv q.1 q.2 - ε * q.2
  have hK_sub : (Set.univ : Set M) ×ˢ Set.Icc 0 t_arg ⊆ (Set.univ : Set M) ×ˢ S.U :=
    Set.prod_mono Subset.rfl fun s hs => S.hIco ⟨hs.1, lt_of_le_of_lt hs.2 ht_arg.2⟩
  have hΨ_cont : ContinuousOn Ψ ((Set.univ : Set M) ×ˢ Set.Icc 0 t_arg) :=
    ((continuousOn_maxInvCurv hn S).mono hK_sub).sub (continuousOn_const.mul continuousOn_snd)
  have hK_ne : ((Set.univ : Set M) ×ˢ Set.Icc 0 t_arg).Nonempty := ⟨(y_arg, t_arg), trivial, ht_arg.1, le_rfl⟩
  obtain ⟨⟨y₀, t₀⟩, ⟨_, ht₀_Icc⟩, hmax_Ψ⟩ :=
    (isCompact_univ.prod isCompact_Icc).exists_isMaxOn hK_ne hΨ_cont
  have hΨ_gt : M₀ < Ψ (y₀, t₀) := by
    have h1 : Ψ (y_arg, t_arg) ≤ Ψ (y₀, t₀) := hmax_Ψ ⟨trivial, ht_arg.1, le_rfl⟩
    have h2 : Ψ (y_arg, t_arg) = M₀ + (S.maxInvCurv y_arg t_arg - M₀) / 2 := by
      dsimp only [Ψ, ε]; field_simp [ht_pos.ne']; ring
    linarith
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_Icc.1 fun h0 => by
    have hle : Ψ (y₀, t₀) ≤ M₀ := by
      dsimp only [Ψ]; rw [← h0, mul_zero, sub_zero]; exact hy_init (Set.mem_univ y₀)
    linarith
  have ht₀_U : t₀ ∈ S.U := S.hIco ⟨ht₀_Icc.1, lt_of_le_of_lt ht₀_Icc.2 ht_arg.2⟩
  let C := S.chartFlowAt y₀
  let q₀ := (S.chartOrigin y₀, t₀)
  have hq₀ : q₀ ∈ C.Ω := S.origin_mem_chartDomain y₀ ht₀_U
  have hginv_pd : (C.ginv q₀).PosDef := by
    have hg_pd := C.gMat_posDef hq₀; have hg_u := C.gMat_det_isUnit hq₀
    have heq : C.ginv q₀ = (C.ginv q₀)ᵀ * C.gMat q₀ * C.ginv q₀ := by
      unfold ChartFlow.ginv; rw [Matrix.transpose_nonsing_inv, posDef_symm hg_pd, Matrix.nonsing_inv_mul _ hg_u, Matrix.one_mul]
    rw [heq]; exact posDef_conj (by unfold ChartFlow.ginv; rw [Matrix.det_nonsing_inv]; exact hg_u.ringInverse) hg_pd
  have hbMat_pd : (C.bMat q₀).PosDef := by
    have hh_pd := C.hMat_posDef hq₀; have hh_u := C.hMat_det_isUnit hq₀
    have heq : C.bMat q₀ = (C.bMat q₀)ᵀ * C.hMat q₀ * C.bMat q₀ := by
      unfold ChartFlow.bMat; rw [Matrix.transpose_nonsing_inv, posDef_symm hh_pd, Matrix.nonsing_inv_mul _ hh_u, Matrix.one_mul]
    rw [heq]; exact posDef_conj (by unfold ChartFlow.bMat; rw [Matrix.det_nonsing_inv]; exact hh_u.ringInverse) hh_pd
  set μ : ℝ := maxRayleigh (C.ginv q₀) (C.bMat q₀)
  have hμ_eq : μ = S.maxInvCurv y₀ t₀ := by
    have h := chartFlowAt_maxInvCurv hn S y₀ hq₀
    simpa [μ, C, q₀, S.chartMap_origin y₀] using h
  have hμ_pos : 0 < μ := maxRayleigh_pos hn hginv_pd hbMat_pd
  obtain ⟨w₀, hw₀_g, hw₀_b, hw₀_eig⟩ := exists_maxRayleigh_vec hn hginv_pd (C.bMat_symm hq₀)
  obtain ⟨W, hW_sm, hW_pt, hW0, hW_prop⟩ := test_covec_field_box_20 C hq₀ w₀
  let N_f : (Fin n → ℝ) × ℝ → ℝ := fun p => ∑ i, ∑ j, C.bMat p i j * W p.1 i * W p.1 j
  let D_f : (Fin n → ℝ) × ℝ → ℝ := fun p => ∑ i, ∑ j, C.ginv p i j * W p.1 i * W p.1 j
  let φ : (Fin n → ℝ) × ℝ → ℝ := fun p => N_f p / D_f p
  have hsum_b : ∑ i, ∑ j, C.bMat q₀ i j * w₀ i * w₀ j = μ := by
    have h1 : ∑ i, ∑ j, C.bMat q₀ i j * w₀ i * w₀ j = dotProduct w₀ ((C.bMat q₀).mulVec w₀) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    exact h1.trans hw₀_b
  have hsum_gi : ∑ i, ∑ j, C.ginv q₀ i j * w₀ i * w₀ j = 1 := by
    have h1 : ∑ i, ∑ j, C.ginv q₀ i j * w₀ i * w₀ j = dotProduct w₀ ((C.ginv q₀).mulVec w₀) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    exact h1.trans hw₀_g
  have hN0 : N_f q₀ = μ := by
    dsimp only [N_f]; rw [show W q₀.1 = w₀ from hW0]; exact hsum_b
  have hD0 : D_f q₀ = 1 := by
    dsimp only [D_f]; rw [show W q₀.1 = w₀ from hW0]; exact hsum_gi
  have hN_sm : ContDiffAt ℝ ∞ N_f q₀ :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      ((C.contDiffAt_bMat_entry hq₀ i j).mul (hW_sm i).contDiffAt).mul (hW_sm j).contDiffAt
  have hD_sm : ContDiffAt ℝ ∞ D_f q₀ :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      ((C.contDiffAt_ginv_entry hq₀ i j).mul (hW_sm i).contDiffAt).mul (hW_sm j).contDiffAt
  have hφ_sm : ContDiffAt ℝ ∞ φ q₀ := hN_sm.div hD_sm (by rw [hD0]; norm_num)
  have hW_ne_near : ∀ᶠ p in 𝓝 q₀, W p.1 ≠ 0 := by
    have hD_pos_near : ∀ᶠ p in 𝓝 q₀, 0 < D_f p :=
      hD_sm.continuousAt.eventually (isOpen_Ioi.mem_nhds (by rw [hD0]; norm_num))
    filter_upwards [hD_pos_near] with p hp h0
    have : D_f p = 0 := by simp [D_f, h0]
    linarith
  have hφ_le_near : ∀ᶠ p in 𝓝 q₀, φ p ≤ S.maxInvCurv (S.chartMap y₀ p.1) p.2 := by
    filter_upwards [C.isOpen_Ω.mem_nhds hq₀, hW_ne_near] with p hp hWp
    rw [← chartFlowAt_maxInvCurv hn S y₀ hp]
    have hgi_p : (C.ginv p).PosDef := by
      have hg_pd := C.gMat_posDef hp; have hg_u := C.gMat_det_isUnit hp
      have heq : C.ginv p = (C.ginv p)ᵀ * C.gMat p * C.ginv p := by
        unfold ChartFlow.ginv; rw [Matrix.transpose_nonsing_inv, posDef_symm hg_pd, Matrix.nonsing_inv_mul _ hg_u, Matrix.one_mul]
      rw [heq]; exact posDef_conj (by unfold ChartFlow.ginv; rw [Matrix.det_nonsing_inv]; exact hg_u.ringInverse) hg_pd
    have hle := maxRayleigh_le (C.bMat p) hgi_p hWp
    have hN_eq : N_f p = dotProduct (W p.1) ((C.bMat p).mulVec (W p.1)) := by
      simp only [N_f, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hD_eq : D_f p = dotProduct (W p.1) ((C.ginv p).mulVec (W p.1)) := by
      simp only [D_f, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simpa [φ, hN_eq, hD_eq] using hle
  -- 1. Spatial local max: `C.box φ q₀ ≤ 0`
  have hloc_max_u : IsLocalMax (fun u => φ (u, t₀)) (S.chartOrigin y₀) := by
    have hslice : ∀ᶠ u in 𝓝 (S.chartOrigin y₀), φ (u, t₀) ≤ S.maxInvCurv (S.chartMap y₀ u) t₀ :=
      ((continuous_id.prodMk continuous_const).continuousAt (x := S.chartOrigin y₀)).eventually hφ_le_near
    filter_upwards [hslice] with u hu
    have hmax_u : Ψ (S.chartMap y₀ u, t₀) ≤ Ψ (y₀, t₀) := hmax_Ψ ⟨trivial, ht₀_Icc⟩
    have hφ0 : φ (S.chartOrigin y₀, t₀) = S.maxInvCurv y₀ t₀ := by dsimp only [φ]; rw [hN0, hD0, div_one, hμ_eq]
    dsimp only [Ψ] at hmax_u
    linarith
  have hFup_pd : (C.Fup_c q₀).PosDef := by
    unfold ChartFlow.Fup_c; rw [show C.F = powerOp f p from hF_eq]
    exact Fup_posDef _ (powerOp_mono f hp.ne') (C.gMat_posDef hq₀) (C.hMat_posDef hq₀)
  have hbox_np : C.box φ q₀ ≤ 0 := by
    have h1 := trace_posDef_hess_nonpos_of_isLocalMax hFup_pd (hφ_sm.of_le (by simp)) hloc_max_u
    have hpd0 : ∀ l, pd l φ q₀ = 0 := fun l =>
      pd_eq_zero_of_isLocalMax (hφ_sm.differentiableAt (by simp)) hloc_max_u l
    unfold ChartFlow.box ChartFlow.cov2 ChartFlow.covCov ChartFlow.cov1
    have hbox_eq : ∑ i, ∑ j, C.Fup_c q₀ i j * (pd i (pd j φ) q₀ - ∑ m, C.Γ q₀ m i j * pd m φ q₀) =
        ∑ i, ∑ j, C.Fup_c q₀ i j * pd i (pd j φ) q₀ := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have h0 : ∑ m, C.Γ q₀ m i j * pd m φ q₀ = 0 := Finset.sum_eq_zero fun m _ => by rw [hpd0 m, mul_zero]
      rw [h0, sub_zero]
    rw [hbox_eq]
    exact h1
  -- 2. Time-perturbation left-max: `ε ≤ pt φ q₀`
  have hpt_ge : ε ≤ pt φ q₀ := by
    refine pt_ge_of_spaceTime_max_pert ht₀_pos (hφ_sm.differentiableAt (by simp)) ?_
    have hslice : ∀ᶠ s in 𝓝 t₀, φ (S.chartOrigin y₀, s) ≤ S.maxInvCurv y₀ s := by
      have h1 := ((continuous_const.prodMk continuous_id).continuousAt (x := t₀)).eventually hφ_le_near
      filter_upwards [h1] with s hs; simpa [S.chartMap_origin y₀] using hs
    have hIcc_ev : ∀ᶠ s in 𝓝[Set.Iic t₀] t₀, s ∈ Set.Icc 0 t_arg := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht₀_pos), self_mem_nhdsWithin] with s hs0 hs_le
      exact ⟨le_of_lt hs0, le_trans hs_le ht₀_Icc.2⟩
    filter_upwards [nhdsWithin_le_nhds hslice, hIcc_ev] with s hs hsIcc
    have hmax_s : Ψ (y₀, s) ≤ Ψ (y₀, t₀) := hmax_Ψ ⟨trivial, hsIcc⟩
    have hφ0 : φ (S.chartOrigin y₀, t₀) = S.maxInvCurv y₀ t₀ := by dsimp only [φ]; rw [hN0, hD0, div_one, hμ_eq]
    dsimp only [Ψ] at hmax_s
    linarith
  -- 3. Compute `pt φ q₀ - C.box φ q₀ < 0` via `lemma_2_7` + `lemma_2_2` + `orig_grad_term_nonneg` + `orig_max_inv_eigen_zero_order_neg`!
  obtain ⟨hdD_eq, hboxD_eq⟩ := hW_prop C.ginv (fun r _ => C.ginv_symm) (fun i j => C.contDiffAt_ginv_entry hq₀ i j)
  obtain ⟨_, hboxN_eq⟩ := hW_prop C.bMat (fun r hr => C.bMat_symm hr) (fun i j => C.contDiffAt_bMat_entry hq₀ i j)
  have hdD0 : ∀ l, pd l D_f q₀ = 0 := fun l => by
    rw [hdD_eq l]; simp [C.cov20_ginv_eq_zero hq₀]
  have hboxD0 : C.box D_f q₀ = 0 := by
    rw [hboxD_eq]
    have hbox_gi0 : ∀ i j, C.box_20 C.ginv q₀ i j = 0 := fun i j => by
      unfold ChartFlow.box_20 ChartFlow.cov2_20
      have hcov_ev : ∀ l a b, (fun r => C.cov20 C.ginv r l a b) =ᶠ[𝓝 q₀] fun _ => 0 := fun l a b => by
        filter_upwards [C.isOpen_Ω.mem_nhds hq₀] with r hr; exact C.cov20_ginv_eq_zero hr l a b
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
      have hpd0 : pd k (fun r => C.cov20 C.ginv r l i j) q₀ = 0 := by
        rw [pd_congr (hcov_ev l i j), pd_const]
      simp [hpd0, C.cov20_ginv_eq_zero hq₀]
    simp [hbox_gi0]
  have hptN : pt N_f q₀ = ∑ i, ∑ j, pt (fun r => C.bMat r i j) q₀ * w₀ i * w₀ j := by
    dsimp only [N_f]
    rw [pt_sum _ fun i _ => DifferentiableAt.fun_sum fun j _ =>
      (((C.contDiffAt_bMat_entry hq₀ i j).differentiableAt (by simp)).fun_mul ((hW_sm i).contDiffAt.differentiableAt (by simp))).fun_mul
        ((hW_sm j).contDiffAt.differentiableAt (by simp))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pt_sum _ fun j _ =>
      (((C.contDiffAt_bMat_entry hq₀ i j).differentiableAt (by simp)).fun_mul ((hW_sm i).contDiffAt.differentiableAt (by simp))).fun_mul
        ((hW_sm j).contDiffAt.differentiableAt (by simp))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pt_mul (((C.contDiffAt_bMat_entry hq₀ i j).differentiableAt (by simp)).fun_mul ((hW_sm i).contDiffAt.differentiableAt (by simp)))
        ((hW_sm j).contDiffAt.differentiableAt (by simp)),
      pt_mul ((C.contDiffAt_bMat_entry hq₀ i j).differentiableAt (by simp)) ((hW_sm i).contDiffAt.differentiableAt (by simp)),
      hW_pt q₀ i, hW_pt q₀ j, show W q₀.1 i = w₀ i from congrFun hW0 i, show W q₀.1 j = w₀ j from congrFun hW0 j]
    ring
  have hptD : pt D_f q₀ = ∑ i, ∑ j, pt (fun r => C.ginv r i j) q₀ * w₀ i * w₀ j := by
    dsimp only [D_f]
    rw [pt_sum _ fun i _ => DifferentiableAt.fun_sum fun j _ =>
      (((C.contDiffAt_ginv_entry hq₀ i j).differentiableAt (by simp)).fun_mul ((hW_sm i).contDiffAt.differentiableAt (by simp))).fun_mul
        ((hW_sm j).contDiffAt.differentiableAt (by simp))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pt_sum _ fun j _ =>
      (((C.contDiffAt_ginv_entry hq₀ i j).differentiableAt (by simp)).fun_mul ((hW_sm i).contDiffAt.differentiableAt (by simp))).fun_mul
        ((hW_sm j).contDiffAt.differentiableAt (by simp))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pt_mul (((C.contDiffAt_ginv_entry hq₀ i j).differentiableAt (by simp)).fun_mul ((hW_sm i).contDiffAt.differentiableAt (by simp)))
        ((hW_sm j).contDiffAt.differentiableAt (by simp)),
      pt_mul ((C.contDiffAt_ginv_entry hq₀ i j).differentiableAt (by simp)) ((hW_sm i).contDiffAt.differentiableAt (by simp)),
      hW_pt q₀ i, hW_pt q₀ j, show W q₀.1 i = w₀ i from congrFun hW0 i, show W q₀.1 j = w₀ j from congrFun hW0 j]
    ring
  have hpar := parabolic_quotient_at_crit C (hN_sm.of_le (WithTop.coe_le_coe.mpr le_top))
    (hD_sm.of_le (WithTop.coe_le_coe.mpr le_top)) hN0 hD0 hdD0
  rw [hptN, hptD, hboxN_eq, hboxD0, sub_zero] at hpar
  -- Eigenvector identities: `(b g b)(w₀, w₀) = μ²`, `(g⁻¹ h g⁻¹)(w₀, w₀) = μ⁻¹`:
  have hw₀_bgb : ∑ i, ∑ j, (C.bMat q₀ * C.gMat q₀ * C.bMat q₀) i j * w₀ i * w₀ j = μ ^ 2 := by
    have h1 : ∑ i, ∑ j, (C.bMat q₀ * C.gMat q₀ * C.bMat q₀) i j * w₀ i * w₀ j =
        dotProduct w₀ ((C.bMat q₀ * C.gMat q₀ * C.bMat q₀).mulVec w₀) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hgg : C.gMat q₀ * C.ginv q₀ = 1 := Matrix.mul_nonsing_inv _ (C.gMat_det_isUnit hq₀)
    rw [h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hw₀_eig,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, hgg,
      Matrix.one_mulVec, Matrix.mulVec_smul, hw₀_eig, dotProduct_smul, dotProduct_smul, hw₀_g]
    dsimp only [μ]; simp [sq]
  have hw₀_ghg : ∑ i, ∑ j, (C.ginv q₀ * C.hMat q₀ * C.ginv q₀) i j * w₀ i * w₀ j = μ⁻¹ := by
    have h1 : ∑ i, ∑ j, (C.ginv q₀ * C.hMat q₀ * C.ginv q₀) i j * w₀ i * w₀ j =
        dotProduct w₀ ((C.ginv q₀ * C.hMat q₀ * C.ginv q₀).mulVec w₀) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have heig2 : (C.hMat q₀ * C.ginv q₀).mulVec w₀ = μ⁻¹ • w₀ := by
      have hhb : C.hMat q₀ * C.bMat q₀ = 1 := Matrix.mul_nonsing_inv _ (C.hMat_det_isUnit hq₀)
      have hmul := congrArg (C.hMat q₀).mulVec hw₀_eig
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        hhb, Matrix.one_mulVec] at hmul
      have hsm := congrArg (μ⁻¹ • ·) hmul.symm
      rw [smul_smul, inv_mul_cancel₀ hμ_pos.ne', one_smul] at hsm
      exact hsm
    rw [h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, heig2, Matrix.mulVec_smul, dotProduct_smul, hw₀_g]
    simp
  -- Gradient term in `lemma_2_7` is `≥ 0` (so its negation is `≤ 0`)!
  let u₀ : Fin n → ℝ := (C.bMat q₀).mulVec w₀
  let Y : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k l => ∑ r, u₀ r * C.cov02 C.hMat q₀ r k l
  have hY_sym : Yᵀ = Y := by
    ext k l; simp only [Matrix.transpose_apply, Y, Matrix.of_apply]
    exact Finset.sum_congr rfl fun r _ => by rw [C.cov02_hMat_symm_23 hq₀ r l k]
  have hgrad_nn : 0 ≤ ∑ i, ∑ j, (∑ k, ∑ l, ∑ p', ∑ m, ∑ r, ∑ s,
      (2 * C.bMat q₀ l m * C.Fup_c q₀ k p' + C.Fhess_c q₀ k l p' m) *
        C.bMat q₀ i r * C.bMat q₀ j s * C.cov02 C.hMat q₀ r k l * C.cov02 C.hMat q₀ s p' m) *
      w₀ i * w₀ j := by
    have hu_eq : ∀ r, u₀ r = ∑ i, C.bMat q₀ i r * w₀ i := fun r => by
      have hbs : ∀ i, C.bMat q₀ r i = C.bMat q₀ i r := fun i => by
        have := congrFun (congrFun (C.bMat_symm hq₀) i) r; simpa [Matrix.transpose_apply] using this
      simp only [u₀, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun i _ => by rw [hbs i]
    have hre : ∑ i, ∑ j, (∑ k, ∑ l, ∑ p', ∑ m, ∑ r, ∑ s,
        (2 * C.bMat q₀ l m * C.Fup_c q₀ k p' + C.Fhess_c q₀ k l p' m) *
          C.bMat q₀ i r * C.bMat q₀ j s * C.cov02 C.hMat q₀ r k l * C.cov02 C.hMat q₀ s p' m) *
        w₀ i * w₀ j =
        ∑ k, ∑ l, ∑ p', ∑ m,
          (2 * (C.hMat q₀)⁻¹ l m * Fup (powerOp f p) (C.gMat q₀) (C.hMat q₀) k p' +
            FhessComp (powerOp f p) (C.gMat q₀) (C.hMat q₀) k l p' m) * Y k l * Y p' m := by
      have hterm : ∀ k l p' m,
          (2 * (C.hMat q₀)⁻¹ l m * Fup (powerOp f p) (C.gMat q₀) (C.hMat q₀) k p' +
            FhessComp (powerOp f p) (C.gMat q₀) (C.hMat q₀) k l p' m) * Y k l * Y p' m =
          ∑ i, ∑ j, ∑ r, ∑ s,
            (2 * C.bMat q₀ l m * C.Fup_c q₀ k p' + C.Fhess_c q₀ k l p' m) *
              C.bMat q₀ i r * C.bMat q₀ j s * C.cov02 C.hMat q₀ r k l * C.cov02 C.hMat q₀ s p' m *
              w₀ i * w₀ j := fun k l p' m => by
        simp only [Y, Matrix.of_apply, hu_eq, ChartFlow.bMat, ChartFlow.Fup_c, ChartFlow.Fhess_c,
          show C.F = powerOp f p from hF_eq]
        set A := 2 * (C.hMat q₀)⁻¹ l m * Fup (powerOp f p) (C.gMat q₀) (C.hMat q₀) k p' +
          FhessComp (powerOp f p) (C.gMat q₀) (C.hMat q₀) k l p' m
        calc A * (∑ r, (∑ i, (C.hMat q₀)⁻¹ i r * w₀ i) * C.cov02 C.hMat q₀ r k l) *
              (∑ s, (∑ j, (C.hMat q₀)⁻¹ j s * w₀ j) * C.cov02 C.hMat q₀ s p' m)
            = ∑ s, ∑ r, ∑ i, ∑ j, A * (C.hMat q₀)⁻¹ i r * (C.hMat q₀)⁻¹ j s *
                C.cov02 C.hMat q₀ r k l * C.cov02 C.hMat q₀ s p' m * w₀ i * w₀ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ i, ∑ j, ∑ r, ∑ s, A * (C.hMat q₀)⁻¹ i r * (C.hMat q₀)⁻¹ j s *
                C.cov02 C.hMat q₀ r k l * C.cov02 C.hMat q₀ s p' m * w₀ i * w₀ j := by
              calc ∑ s, ∑ r, ∑ i, ∑ j, _ = ∑ r, ∑ s, ∑ i, ∑ j, _ := Finset.sum_comm
                _ = ∑ r, ∑ i, ∑ s, ∑ j, _ := Finset.sum_congr rfl fun r _ => Finset.sum_comm
                _ = ∑ i, ∑ r, ∑ s, ∑ j, _ := Finset.sum_comm
                _ = ∑ i, ∑ r, ∑ j, ∑ s, _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => Finset.sum_comm
                _ = ∑ i, ∑ j, ∑ r, ∑ s, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
      simp_rw [hterm]
      symm
      let G : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℝ :=
        fun k l p' m i j r s =>
          (2 * C.bMat q₀ l m * C.Fup_c q₀ k p' + C.Fhess_c q₀ k l p' m) *
            C.bMat q₀ i r * C.bMat q₀ j s * C.cov02 C.hMat q₀ r k l * C.cov02 C.hMat q₀ s p' m * w₀ i * w₀ j
      have hcomm : ∑ k, ∑ l, ∑ p', ∑ m, ∑ i, ∑ j, ∑ r, ∑ s, G k l p' m i j r s =
          ∑ i, ∑ j, ∑ k, ∑ l, ∑ p', ∑ m, ∑ r, ∑ s, G k l p' m i j r s := by
        have pull2 : ∀ (f : Fin n → Fin n → Fin n → ℝ),
            ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := fun f => by
          calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm
        calc ∑ k, ∑ l, ∑ p', ∑ m, ∑ i, ∑ j, ∑ r, ∑ s, G k l p' m i j r s
            = ∑ k, ∑ l, ∑ i, ∑ p', ∑ m, ∑ j, ∑ r, ∑ s, G k l p' m i j r s :=
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
                pull2 (fun p' m i => ∑ j, ∑ r, ∑ s, G k l p' m i j r s)
          _ = ∑ i, ∑ k, ∑ l, ∑ p', ∑ m, ∑ j, ∑ r, ∑ s, G k l p' m i j r s :=
              pull2 (fun k l i => ∑ p', ∑ m, ∑ j, ∑ r, ∑ s, G k l p' m i j r s)
          _ = ∑ i, ∑ k, ∑ l, ∑ j, ∑ p', ∑ m, ∑ r, ∑ s, G k l p' m i j r s :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
                Finset.sum_congr rfl fun l _ =>
                  pull2 (fun p' m j => ∑ r, ∑ s, G k l p' m i j r s)
          _ = ∑ i, ∑ j, ∑ k, ∑ l, ∑ p', ∑ m, ∑ r, ∑ s, G k l p' m i j r s :=
              Finset.sum_congr rfl fun i _ =>
                pull2 (fun k l j => ∑ p', ∑ m, ∑ r, ∑ s, G k l p' m i j r s)
      calc ∑ k, ∑ l, ∑ p', ∑ m, ∑ i, ∑ j, ∑ r, ∑ s, G k l p' m i j r s
          = ∑ i, ∑ j, ∑ k, ∑ l, ∑ p', ∑ m, ∑ r, ∑ s, G k l p' m i j r s := hcomm
        _ = _ := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp_rw [Finset.sum_mul]; rfl
    rw [hre]; exact orig_grad_term_nonneg f hconv hp (C.gMat_posDef hq₀) (C.hMat_posDef hq₀) hY_sym
  -- Combine `lemma_2_7` + `lemma_2_2` + `orig_max_inv_eigen_zero_order_neg`:
  have hF_pos : 0 < C.Fval q₀ := by
    unfold ChartFlow.Fval; rw [show C.F = powerOp f p from hF_eq, powerOp_bilinVal, realSgn_pos_of_pos hp, one_mul]
    exact Real.rpow_pos_of_pos (posOneHom_bilinVal_pos f (C.gMat_posDef hq₀) (C.hMat_posDef hq₀)) p
  have hzero_neg := orig_max_inv_eigen_zero_order_neg C.F (by rw [show C.F = powerOp f p from hF_eq]; exact powerOp_mono f hp.ne')
    (C.gMat_posDef hq₀) (C.hMat_posDef hq₀) hμ_pos (fun w => maxRayleigh_quad_le (C.bMat q₀) hginv_pd w)
  have hcomb : (∑ i, ∑ j, pt (fun r => C.bMat r i j) q₀ * w₀ i * w₀ j) -
        (∑ i, ∑ j, C.box_20 C.bMat q₀ i j * w₀ i * w₀ j) -
        μ * (∑ i, ∑ j, pt (fun r => C.ginv r i j) q₀ * w₀ i * w₀ j) =
      (-(∑ r, ∑ s, C.Fup_c q₀ r s * C.h2Mat q₀ r s) * μ +
        ((∑ k, ∑ l, C.Fup_c q₀ k l * C.hMat q₀ k l) + C.Fval q₀) -
        ((C.Fval q₀ + ∑ k, ∑ l, C.Fup_c q₀ k l * C.hMat q₀ k l) * μ ^ 2 - C.trF q₀ * μ) -
        2 * C.Fval q₀) -
      (∑ i, ∑ j, (∑ k, ∑ l, ∑ p', ∑ m, ∑ r, ∑ s,
        (2 * C.bMat q₀ l m * C.Fup_c q₀ k p' + C.Fhess_c q₀ k l p' m) *
          C.bMat q₀ i r * C.bMat q₀ j s * C.cov02 C.hMat q₀ r k l * C.cov02 C.hMat q₀ s p' m) *
        w₀ i * w₀ j) := by
    have hdiff : (∑ i, ∑ j, pt (fun r => C.bMat r i j) q₀ * w₀ i * w₀ j) -
          (∑ i, ∑ j, C.box_20 C.bMat q₀ i j * w₀ i * w₀ j) =
        ∑ i, ∑ j, (pt (fun r => C.bMat r i j) q₀ - C.box_20 C.bMat q₀ i j) * w₀ i * w₀ j := by
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hptgi_sum : μ * (∑ i, ∑ j, pt (fun r => C.ginv r i j) q₀ * w₀ i * w₀ j) = 2 * C.Fval q₀ := by
      simp_rw [C.lemma_2_2 hq₀]
      have h1 : ∑ i, ∑ j, (2 * C.Fval q₀ * (C.ginv q₀ * C.hMat q₀ * C.ginv q₀) i j) * w₀ i * w₀ j =
          2 * C.Fval q₀ * ∑ i, ∑ j, (C.ginv q₀ * C.hMat q₀ * C.ginv q₀) i j * w₀ i * w₀ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, hw₀_ghg]; field_simp [hμ_pos.ne']
    rw [hdiff, hptgi_sum]
    set A1 := -(∑ r, ∑ s, C.Fup_c q₀ r s * C.h2Mat q₀ r s)
    set A2 := (∑ k, ∑ l, C.Fup_c q₀ k l * C.hMat q₀ k l) + C.Fval q₀
    set A3 := C.Fval q₀ + ∑ k, ∑ l, C.Fup_c q₀ k l * C.hMat q₀ k l
    have hstep : ∑ i, ∑ j, (pt (fun r => C.bMat r i j) q₀ - C.box_20 C.bMat q₀ i j) * w₀ i * w₀ j =
        A1 * (∑ i, ∑ j, C.bMat q₀ i j * w₀ i * w₀ j) +
        A2 * (∑ i, ∑ j, C.ginv q₀ i j * w₀ i * w₀ j) -
        (∑ i, ∑ j, (∑ k, ∑ l, ∑ p', ∑ m, ∑ r, ∑ s,
          (2 * C.bMat q₀ l m * C.Fup_c q₀ k p' + C.Fhess_c q₀ k l p' m) *
            C.bMat q₀ i r * C.bMat q₀ j s * C.cov02 C.hMat q₀ r k l * C.cov02 C.hMat q₀ s p' m) *
          w₀ i * w₀ j) -
        (A3 * (∑ i, ∑ j, (C.bMat q₀ * C.gMat q₀ * C.bMat q₀) i j * w₀ i * w₀ j) -
          C.trF q₀ * (∑ i, ∑ j, C.bMat q₀ i j * w₀ i * w₀ j)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [C.lemma_2_7 hq₀ i j]; dsimp only [A1, A2, A3]; ring
    rw [hstep, hsum_b, hsum_gi, hw₀_bgb]; ring
  have hstrict_neg : -C.Fval q₀ * (μ ^ 2 + 1) < 0 := by nlinarith [sq_nonneg μ]
  change -(∑ r, ∑ s, C.Fup_c q₀ r s * C.h2Mat q₀ r s) * μ +
      ((∑ k, ∑ l, C.Fup_c q₀ k l * C.hMat q₀ k l) + C.Fval q₀) -
      ((C.Fval q₀ + ∑ k, ∑ l, C.Fup_c q₀ k l * C.hMat q₀ k l) * μ ^ 2 - C.trF q₀ * μ) -
      2 * C.Fval q₀ ≤ -C.Fval q₀ * (μ ^ 2 + 1) at hzero_neg
  linarith

/-! ### Polar Duality in `S^{n+1}` and Proposition 17 (BIS1 §6, p. 1074) -/

section PolarDuality

variable {gS : ContMDiffNondegenerateMetric (I := IN) (M := N)}

omit [CompactSpace M] [Nonempty M] in
/-- Gauss-map polar hypersurface `xDual : M × ℝ → S^{n+1}` defined by `ι(xDual(y, t)) = dι(ν(y, t))`
for a flow `S` in the unit sphere `Q : Quadric (euclidForm (n + 2)) 1 gS`. -/
def SpaceFormFlow.polarMap (Q : Quadric (euclidForm (n + 2)) 1 gS)
    (S : SpaceFormFlow I M gS 1 n) (p : M × ℝ) : N := by
  classical
  exact if hp : p.2 ∈ S.U then
    (Q.onto (mvfderiv IN Q.ι (S.x p) (S.ν p))
      (by rw [Q.isometry, S.hν_unit p.1 p.2 hp])).choose
  else S.x p

omit [CompactSpace M] [Nonempty M] [I.Boundaryless] [IsManifold I ∞ M] in
lemma SpaceFormFlow.polarMap_ι (Q : Quadric (euclidForm (n + 2)) 1 gS)
    (S : SpaceFormFlow I M gS 1 n) {y : M} {t : ℝ} (ht : t ∈ S.U) :
    Q.ι (S.polarMap Q (y, t)) = mvfderiv IN Q.ι (S.x (y, t)) (S.ν (y, t)) := by
  classical
  unfold polarMap
  simp only [ht, ↓reduceDIte]
  exact (Q.onto (mvfderiv IN Q.ι (S.x (y, t)) (S.ν (y, t)))
    (by rw [Q.isometry, S.hν_unit y t ht])).choose_spec

omit [CompactSpace M] [Nonempty M] [I.Boundaryless] [IsManifold I ∞ M] in
/-- Polar unit normal `νDual(y, t) ∈ T_{xDual(y,t)} S^{n+1}` defined by `dι(νDual(y, t)) = ι(x(y, t))`. -/
def SpaceFormFlow.polarNormal (Q : Quadric (euclidForm (n + 2)) 1 gS)
    (S : SpaceFormFlow I M gS 1 n) (p : M × ℝ) : TangentSpace IN (S.polarMap Q p) := by
  classical
  exact if hp : p.2 ∈ S.U then
    ((Q.tangent (S.polarMap Q p) (Q.ι (S.x p))).mpr (by
      rw [S.polarMap_ι Q hp, (euclidForm (n + 2)).symm, quadric_orthogonal Q])).choose
  else 0

omit [CompactSpace M] [Nonempty M] [I.Boundaryless] [IsManifold I ∞ M] in
lemma SpaceFormFlow.polarNormal_ι (Q : Quadric (euclidForm (n + 2)) 1 gS)
    (S : SpaceFormFlow I M gS 1 n) {y : M} {t : ℝ} (ht : t ∈ S.U) :
    mvfderiv IN Q.ι (S.polarMap Q (y, t)) (S.polarNormal Q (y, t)) = Q.ι (S.x (y, t)) := by
  classical
  unfold polarNormal
  simp only [ht, ↓reduceDIte]
  exact ((Q.tangent (S.polarMap Q (y, t)) (Q.ι (S.x (y, t)))).mpr (by
    rw [S.polarMap_ι Q ht, (euclidForm (n + 2)).symm, quadric_orthogonal Q])).choose_spec

omit [CompactSpace M] [Nonempty M] [I.Boundaryless] [IsManifold I ∞ M] in
/-- Smoothness of the polar map `xDual : M × U → S^{n+1}` via `Q.embedding`. -/
lemma SpaceFormFlow.polarMap_contMDiffAt (Q : Quadric (euclidForm (n + 2)) 1 gS)
    (S : SpaceFormFlow I M gS 1 n) {y : M} {t : ℝ} (ht : t ∈ S.U) :
    ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) IN ∞ (S.polarMap Q) (y, t) := by
  have hcomp : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin (n + 2) → ℝ) ∞
      (Q.ι ∘ S.polarMap Q) (y, t) := by
    have hev : (Q.ι ∘ S.polarMap Q) =ᶠ[𝓝 (y, t)]
        fun p => mvfderiv IN Q.ι (S.x p) (S.ν p) := by
      filter_upwards [(isOpen_univ.prod S.hU_open).mem_nhds ⟨trivial, ht⟩] with p hp
      exact S.polarMap_ι Q hp.2
    have hsm : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin (n + 2) → ℝ) ∞
        (fun p => mvfderiv IN Q.ι (S.x p) (S.ν p)) (y, t) :=
      ((quadric_smooth Q (S.x (y, t))).contMDiffAt_mvfderiv_apply
        (p := TotalSpace.mk' EN (S.x (y, t)) (S.ν (y, t))) (m := ∞) (by simp)).comp (y, t)
        (S.hν_sm (y, t) ⟨trivial, ht⟩)
    exact hsm.congr_of_eventuallyEq hev
  exact Q.embedding.contMDiffAt_iff_comp.mpr hcomp

omit [CompactSpace M] [Nonempty M] in
/-- **Polar duality in `S^{n+1}` (Gerhardt [12]; BIS1 §6, Eq. (6.1))**:
For a strictly convex flow `∂_t x = -f(κ)^p ν` in `S^{n+1}`, the polar hypersurface `xDual` with
unit normal `νDual` satisfies:
1. Unit normal `gS(νDual, νDual) = 1` and orthogonality `gS(νDual, ∂_i xDual) = 0`;
2. Dual induced metric `gDual_{ij} = (h g⁻¹ h)_{ij}`;
3. Dual curvature speed `F̃(gDual, h) = -f̃(κ̃)^{-p} = -F(g, h)`;
4. Dual normal velocity `gS(∂_t xDual, νDual) = f̃(κ̃)^{-p} = -F̃` (Eq. (6.1)). -/
theorem polar_duality_sphere (Q : Quadric (euclidForm (n + 2)) 1 gS)
    (S : SpaceFormFlow I M gS 1 n)
    (f : PosOneHomCurvatureFn n) {p : ℝ} (hp : 0 < p) (hF_eq : S.F = powerOp f p)
    {y : M} {t : ℝ} (ht : t ∈ S.U) :
    let xDual := S.polarMap Q
    let νDual := S.polarNormal Q
    let e := S.stdBasis
    let g := S.gMatAt y t e
    let h := S.hMatAt y t e
    let gDual : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
      gS (xDual (y, t)) (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN xDual (y, t) (e i, 0))
                        (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN xDual (y, t) (e j, 0))
    gS (xDual (y, t)) (νDual (y, t)) (νDual (y, t)) = 1 ∧
    (∀ i : Fin n, gS (xDual (y, t)) (νDual (y, t)) (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN xDual (y, t) (e i, 0)) = 0) ∧
    gDual = h * g⁻¹ * h ∧
    (dualPowerOp f p).bilinVal gDual h = -S.F_speed y t ∧
    gS (xDual (y, t)) (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN xDual (y, t) ((0 : TangentSpace I y), (1 : ℝ))) (νDual (y, t)) =
      ((dualCurvFn f).op.bilinVal gDual h) ^ (-p) := by
  intro xDual νDual e g h gDual
  have hx_sm := S.hx_sm (y, t) ⟨trivial, ht⟩
  have hν_sm := S.hν_sm (y, t) ⟨trivial, ht⟩
  have hxDual_sm := S.polarMap_contMDiffAt Q (y := y) ht
  -- Key ambient derivative formula for `ι ∘ xDual` via `quadric_gauss`:
  have hd_ιxDual : ∀ v : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (y, t),
      mvfderiv IN Q.ι (xDual (y, t)) (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN xDual (y, t) v) =
        mvfderiv IN Q.ι (S.x (y, t)) (gS.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) S.x S.ν (y, t) v) -
          (1 * gS (S.x (y, t)) (S.ν (y, t)) (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t) v)) • Q.ι (S.x (y, t)) := by
    intro v
    have hcomp : mvfderiv (I.prod 𝓘(ℝ, ℝ)) (Q.ι ∘ xDual) (y, t) v =
        mvfderiv IN Q.ι (xDual (y, t)) (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN xDual (y, t) v) :=
      mvfderiv_comp_apply (y, t) ((quadric_smooth Q).mdifferentiable (by simp) _)
        (hxDual_sm.mdifferentiableAt (by simp)) v
    have hev : (Q.ι ∘ xDual) =ᶠ[𝓝 (y, t)] fun q => mvfderiv IN Q.ι (S.x q) (S.ν q) := by
      filter_upwards [(isOpen_univ.prod S.hU_open).mem_nhds ⟨trivial, ht⟩] with q hq
      exact S.polarMap_ι Q hq.2
    have hdiff_c : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin (n + 2) → ℝ) (Q.ι ∘ xDual) (y, t) :=
      ((quadric_smooth Q).mdifferentiable (by simp) _).comp (y, t) (hxDual_sm.mdifferentiableAt (by simp))
    have hmv_eq : mvfderiv (I.prod 𝓘(ℝ, ℝ)) (Q.ι ∘ xDual) (y, t) v =
        mvfderiv (I.prod 𝓘(ℝ, ℝ)) (fun q => mvfderiv IN Q.ι (S.x q) (S.ν q)) (y, t) v :=
      (congrArg (fun L => L v) (hdiff_c.hasMFDerivAt.congr_of_eventuallyEq hev.symm).mfderiv).symm
    rw [← hcomp, hmv_eq]
    exact quadric_gauss Q hx_sm hν_sm v
  -- 1. Unit length of `νDual`:
  have hνDual_unit : gS (xDual (y, t)) (νDual (y, t)) (νDual (y, t)) = 1 := by
    rw [← Q.isometry, S.polarNormal_ι Q ht, Q.unit]
  -- 2. Spatial derivative `dι(∂_i xDual) = dι(∇̄_i ν)` and orthogonality `gS(νDual, ∂_i xDual) = 0`:
  have hd_spatial : ∀ i : Fin n,
      mvfderiv IN Q.ι (xDual (y, t)) (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN xDual (y, t) (e i, 0)) =
        mvfderiv IN Q.ι (S.x (y, t))
          (gS.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) S.x S.ν (y, t) (e i, 0)) := fun i => by
    have h := hd_ιxDual (e i, 0)
    rw [S.hν_orth y t ht (e i), mul_zero, zero_smul, sub_zero] at h
    exact h
  have hνDual_orth : ∀ i : Fin n,
      gS (xDual (y, t)) (νDual (y, t)) (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN xDual (y, t) (e i, 0)) = 0 := fun i => by
    rw [← Q.isometry, S.polarNormal_ι Q ht, hd_spatial i, (euclidForm (n + 2)).symm, quadric_orthogonal Q]
  -- 3. Dual metric `gDual = h * g⁻¹ * h` (from Weingarten formula `∇̄_i ν = ∑ k, (h g⁻¹)_{ik} ∂_k x`):
  have hgDual_eq : gDual = h * g⁻¹ * h := by
    have hW_std : ∀ i : Fin n,
        gS.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) S.x S.ν (y, t) (e i, 0) =
          ∑ k : Fin n, (h * g⁻¹) i k • mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t) (e k, 0) := by
      have hν_orth_D : ∀ i : Fin n, gS (S.x (y, t))
          (gS.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) S.x S.ν (y, t) (e i, 0)) (S.ν (y, t)) = 0 := fun i => by
        have hev : (fun q => gS (S.x q) (S.ν q) (S.ν q)) =ᶠ[𝓝 (y, t)] fun _ => (1 : ℝ) := by
          filter_upwards [(isOpen_univ.prod S.hU_open).mem_nhds ⟨trivial, ht⟩] with q hq
          exact S.hν_unit q.1 q.2 hq.2
        have h0 : mvfderiv (I.prod 𝓘(ℝ, ℝ)) (fun q => gS (S.x q) (S.ν q) (S.ν q)) (y, t) (e i, 0) = 0 := by
          have h1 := ((hasMFDerivAt_const (I := I.prod 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
            (c := (1 : ℝ)) (x := (y, t))).congr_of_eventuallyEq hev).mfderiv
          exact congrArg (fun L => L (e i, (0 : ℝ))) h1
        rw [nondeg_mvfderiv_alongMap gS (hx_sm.mdifferentiableAt (by simp))
          (hν_sm.mdifferentiableAt (by simp)) (hν_sm.mdifferentiableAt (by simp)) (e i, (0 : ℝ)),
          nondeg_symm gS (S.x (y, t)) (S.ν (y, t))] at h0
        linarith
      have hlinind : LinearIndependent ℝ (Fin.cons (S.ν (y, t))
          fun j : Fin n => mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t) (e j, 0)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hc0 : c 0 = 0 := by
          have hpair := congrArg (fun w => gS (S.x (y, t)) (S.ν (y, t)) w) hc
          rw [Fin.sum_univ_succ, map_add, map_zero, map_smul, map_sum] at hpair
          simp only [Fin.cons_zero, Fin.cons_succ, smul_eq_mul, S.hν_unit y t ht, mul_one, map_smul] at hpair
          have hsum0 : ∑ x : Fin n, c x.succ * gS (S.x (y, t)) (S.ν (y, t))
              (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t) (e x, 0)) = 0 :=
            Finset.sum_eq_zero fun x _ => by rw [S.hν_orth y t ht (e x), mul_zero]
          linarith
        have hct : ∀ j : Fin n, c j.succ = 0 := by
          let v : Fin n → ℝ := fun j => c j.succ
          have hsum0 : ∑ j : Fin n, v j • mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t) (e j, 0) = 0 := by
            rw [Fin.sum_univ_succ] at hc
            simpa [v, hc0, Fin.cons_zero, Fin.cons_succ] using hc
          have hgv0 : dotProduct v (g.mulVec v) = 0 := by
            have hpair := congrArg (fun w => gS (S.x (y, t)) w w) hsum0
            simp only [map_sum, map_smul, clm_sum_apply, FunLike.coe_smul,
              Pi.smul_apply, smul_eq_mul, map_zero] at hpair
            have heq : dotProduct v (g.mulVec v) =
                ∑ j, v j * ∑ i, v i * gS (S.x (y, t))
                  (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t) (e i, 0))
                  (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t) (e j, 0)) := by
              calc dotProduct v (g.mulVec v)
                  = ∑ i, ∑ j, v i * (gS (S.x (y, t)) (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t) (e i, 0))
                      (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t) (e j, 0)) * v j) := by
                    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rfl
                _ = ∑ j, ∑ i, v j * (v i * gS (S.x (y, t)) (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t) (e i, 0))
                      (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t) (e j, 0))) := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
                _ = _ := Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
            rw [heq]; exact hpair
          have hv0 : v = 0 := by
            by_contra hne
            have hpos : 0 < dotProduct v (g.mulVec v) := by
              simpa [star_trivial] using (gMatAt_posDef_pc S ht e).dotProduct_mulVec_pos hne
            linarith
          intro j; exact congrFun hv0 j
        intro a; refine Fin.cases hc0 hct a
      have hspan : Submodule.span ℝ (Set.range (Fin.cons (S.ν (y, t))
          fun j : Fin n => mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t) (e j, 0))) = ⊤ :=
        hlinind.span_eq_top_of_card_eq_finrank (by
          rw [Fintype.card_fin]; exact S.dimN.symm)
      intro i
      apply sub_eq_zero.mp
      apply (gS.nondegenerate (S.x (y, t))).1
      intro w
      have hw_mem : w ∈ Submodule.span ℝ (Set.range (Fin.cons (S.ν (y, t))
          fun j : Fin n => mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t) (e j, 0))) := by rw [hspan]; trivial
      refine Submodule.span_induction (p := fun u _ =>
          gS (S.x (y, t))
            (gS.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) S.x S.ν (y, t) (e i, 0) -
              ∑ k, (h * g⁻¹) i k • mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t) (e k, 0)) u = 0)
        ?_ (by simp) (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun r _ _ ha => by rw [map_smul, ha, smul_zero]) hw_mem
      rintro _ ⟨a, rfl⟩
      refine Fin.cases ?_ (fun j => ?_) a
      · simp only [Fin.cons_zero, map_sub, map_sum, map_smul, FunLike.coe_sub,
          clm_sum_apply, FunLike.coe_smul,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hν_orth_D i,
          nondeg_symm gS (S.x (y, t)) _ (S.ν (y, t))]
        rw [Finset.sum_eq_zero fun x _ => by rw [S.hν_orth y t ht (e x), mul_zero], sub_zero]
      · simp only [Fin.cons_succ, map_sub, map_sum, map_smul, FunLike.coe_sub,
          clm_sum_apply, FunLike.coe_smul,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hg_u : IsUnit g.det := isUnit_iff_ne_zero.mpr (gMatAt_posDef_pc S ht e).det_pos.ne'
        have hmul : ∑ k : Fin n, (h * g⁻¹) i k * g k j = h i j := by
          have := congrFun (congrFun (show h * g⁻¹ * g = h by
            rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul g hg_u, Matrix.mul_one]) i) j
          simpa [Matrix.mul_apply] using this
        change h i j - ∑ k, (h * g⁻¹) i k * g k j = 0
        linarith
    ext i j
    simp only [gDual, Matrix.of_apply]
    rw [← Q.isometry, hd_spatial i, hd_spatial j, Q.isometry, hW_std i, hW_std j]
    simp only [map_sum, map_smul, clm_sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    have hg_u : IsUnit g.det := isUnit_iff_ne_zero.mpr (gMatAt_posDef_pc S ht e).det_pos.ne'
    have hhs : hᵀ = h := posDef_symm (hMatAt_posDef_pc S ht e)
    have hgs : gᵀ = g := posDef_symm (gMatAt_posDef_pc S ht e)
    have hstep : ∑ l, (h * g⁻¹) j l * ∑ k, (h * g⁻¹) i k * g k l = (h * g⁻¹ * h) i j := by
      have hcomm : ∑ l, (h * g⁻¹) j l * ∑ k, (h * g⁻¹) i k * g k l =
          ∑ k, (h * g⁻¹) i k * ∑ l, (h * g⁻¹) j l * g k l := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      rw [hcomm]
      have hinner : ∀ k, ∑ l, (h * g⁻¹) j l * g k l = h j k := fun k => by
        have := congrFun (congrFun (show h * g⁻¹ * g = h by
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul g hg_u, Matrix.mul_one]) j) k
        rw [Matrix.mul_apply] at this
        rw [← this]; refine Finset.sum_congr rfl fun l _ => ?_
        have hglk : g k l = g l k := by
          have := congrFun (congrFun hgs l) k; simpa [Matrix.transpose_apply] using this
        rw [hglk]
      simp_rw [hinner]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hhkj : h j k = h k j := by
        have := congrFun (congrFun hhs k) j; simpa [Matrix.transpose_apply] using this
      rw [hhkj]
    exact hstep
  -- 4. Dual speed `F̃(gDual, h) = -F(g, h)`:
  have hspeed_eq : (dualPowerOp f p).bilinVal gDual h = -S.F_speed y t := by
    rw [hgDual_eq, dualPowerOp_dual_bilinVal f hp (gMatAt_posDef_pc S ht e) (hMatAt_posDef_pc S ht e)]
    unfold SpaceFormFlow.F_speed; rw [hF_eq]
  -- 5. Dual normal velocity `gS(∂_t xDual, νDual) = F(g, h) = f̃(κ̃)^{-p}` (Eq. (6.1)):
  have hdt_normal : gS (xDual (y, t))
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN xDual (y, t) ((0 : TangentSpace I y), (1 : ℝ))) (νDual (y, t)) =
      ((dualCurvFn f).op.bilinVal gDual h) ^ (-p) := by
    rw [← Q.isometry, S.polarNormal_ι Q ht, hd_ιxDual ((0 : TangentSpace I y), (1 : ℝ))]
    simp only [map_sub, map_smul, FunLike.coe_sub, FunLike.coe_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, quadric_orthogonal Q, Q.unit, one_mul, zero_sub, mul_one]
    have hfl : mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t) ((0 : TangentSpace I y), (1 : ℝ)) =
        (-S.F_speed y t) • S.ν (y, t) := S.hflow y t ht
    rw [hfl, map_smul, smul_eq_mul, S.hν_unit y t ht, mul_one, neg_neg]
    have h2 := dualPowerOp_bilinVal f hp gDual h
    linarith [hspeed_eq, h2]
  exact ⟨hνDual_unit, hνDual_orth, hgDual_eq, hspeed_eq, hdt_normal⟩

/-- A smooth immersed hypersurface evolution `(x, ν)` in the unit sphere `S^{n+1}` (`Q : Quadric (euclidForm (n+2)) 1 gS`)
solving `∂_t x = -f(κ)^p ν` wherever the time slice `M_t` is strictly convex, starting from a
strictly convex closed hypersurface `M_0`. -/
structure SmoothSphereFlow
    (I : ModelWithCorners ℝ EM HM) (M : Type*) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (gS : ContMDiffNondegenerateMetric (I := IN) (M := N)) (n : ℕ)
    (f : PosOneHomCurvatureFn n) (p : ℝ) where
  dimM : Module.finrank ℝ EM = n
  dimN : Module.finrank ℝ EN = n + 1
  Q : Quadric (euclidForm (n + 2)) 1 gS
  T : ℝ
  hT : 0 < T
  U : Set ℝ
  hU_open : IsOpen U
  hIco : Set.Ico 0 T ⊆ U
  x : M × ℝ → N
  hx_sm : ∀ q ∈ (Set.univ : Set M) ×ˢ U, ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) IN ∞ x q
  ν : ∀ q : M × ℝ, TangentSpace IN (x q)
  hν_sm : ∀ q ∈ (Set.univ : Set M) ×ˢ U,
    ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) IN.tangent ∞ (fun r => TotalSpace.mk' EN (x r) (ν r)) q
  hν_unit : ∀ y : M, ∀ t ∈ U, gS (x (y, t)) (ν (y, t)) (ν (y, t)) = 1
  hν_orth : ∀ y : M, ∀ t ∈ U, ∀ v : TangentSpace I y,
    gS (x (y, t)) (ν (y, t)) (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN x (y, t) (v, (0 : ℝ))) = 0
  hg_pos : ∀ y : M, ∀ t ∈ U, ∀ v : TangentSpace I y, v ≠ 0 →
    0 < gS (x (y, t)) (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN x (y, t) (v, (0 : ℝ)))
                      (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN x (y, t) (v, (0 : ℝ)))
  hh_init : ∀ y : M, ∀ v : TangentSpace I y, v ≠ 0 →
    0 < gS (x (y, 0)) (gS.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) x ν (y, 0) (v, (0 : ℝ)))
                      (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN x (y, 0) (v, (0 : ℝ)))
  hflow_on_convex : ∀ y : M, ∀ t ∈ U,
    (∀ z : M, ∀ v : TangentSpace I z, v ≠ 0 →
      0 < gS (x (z, t)) (gS.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) x ν (z, t) (v, (0 : ℝ)))
                        (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN x (z, t) (v, (0 : ℝ)))) →
    mfderiv (I.prod 𝓘(ℝ, ℝ)) IN x (y, t) ((0 : TangentSpace I y), (1 : ℝ)) =
      (-((powerOp f p).bilinVal
        (Matrix.of fun i j =>
          gS (x (y, t))
            (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN x (y, t) ((Module.finBasisOfFinrankEq ℝ EM dimM i : TangentSpace I y), (0 : ℝ)))
            (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN x (y, t) ((Module.finBasisOfFinrankEq ℝ EM dimM j : TangentSpace I y), (0 : ℝ))))
        (Matrix.of fun i j =>
          gS (x (y, t))
            (gS.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) x ν (y, t)
              ((Module.finBasisOfFinrankEq ℝ EM dimM i : TangentSpace I y), (0 : ℝ)))
            (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN x (y, t) ((Module.finBasisOfFinrankEq ℝ EM dimM j : TangentSpace I y), (0 : ℝ)))))) •
        ν (y, t)

/-- Second fundamental form quadratic value `h_t(v, v)` for a `SmoothSphereFlow`. -/
def SmoothSphereFlow.hQuad {f : PosOneHomCurvatureFn n} {p : ℝ}
    (F : SmoothSphereFlow I M gS n f p) (y : M) (t : ℝ) (v : TangentSpace I y) : ℝ :=
  gS (F.x (y, t)) (gS.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) F.x F.ν (y, t) (v, (0 : ℝ)))
                  (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN F.x (y, t) (v, (0 : ℝ)))

/-- First fundamental form quadratic value `g_t(v, v)` for a `SmoothSphereFlow`. -/
def SmoothSphereFlow.gQuad {f : PosOneHomCurvatureFn n} {p : ℝ}
    (F : SmoothSphereFlow I M gS n f p) (y : M) (t : ℝ) (v : TangentSpace I y) : ℝ :=
  gS (F.x (y, t)) (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN F.x (y, t) (v, (0 : ℝ)))
                  (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN F.x (y, t) (v, (0 : ℝ)))

/-- Helper: strict convexity of a time slice `M_{t₀}` (`t₀ ∈ F.U`) is an open condition in `t`! -/
private lemma isOpen_strictlyConvex_times (hn : 1 ≤ n) {f : PosOneHomCurvatureFn n} {p : ℝ}
    (F : SmoothSphereFlow I M gS n f p) {t₀ : ℝ} (ht₀ : t₀ ∈ F.U)
    (hconv₀ : ∀ y : M, ∀ v : TangentSpace I y, v ≠ 0 → 0 < F.hQuad y t₀ v) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), t ∈ F.U ∧
      ∀ y : M, ∀ v : TangentSpace I y, v ≠ 0 → 0 < F.hQuad y t v := by
  let e : Module.Basis (Fin n) ℝ EM := Module.finBasisOfFinrankEq ℝ EM F.dimM
  have hloc : ∀ y₀ : M, ∃ (W : Set M) (δ : ℝ), IsOpen W ∧ y₀ ∈ W ∧ 0 < δ ∧
      Set.Ioo (t₀ - δ) (t₀ + δ) ⊆ F.U ∧
      ∀ y ∈ W, ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ v : TangentSpace I y, v ≠ 0 → 0 < F.hQuad y t v := by
    intro y₀
    let coordCLE : (Fin n → ℝ) ≃L[ℝ] EM := e.equivFunL.symm
    let chartMap : (Fin n → ℝ) → M := fun u => (extChartAt I y₀).symm (coordCLE u)
    let u₀ : Fin n → ℝ := coordCLE.symm (extChartAt I y₀ y₀)
    have hopen_u : IsOpen (coordCLE ⁻¹' (extChartAt I y₀).target) :=
      (isOpen_extChartAt_target y₀).preimage coordCLE.continuous
    have hu₀_mem : u₀ ∈ coordCLE ⁻¹' (extChartAt I y₀).target := by
      change coordCLE (coordCLE.symm (extChartAt I y₀ y₀)) ∈ (extChartAt I y₀).target
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact mem_extChartAt_target y₀
    have hmap0 : chartMap u₀ = y₀ := by
      dsimp only [chartMap, u₀]
      rw [ContinuousLinearEquiv.apply_symm_apply, (extChartAt I y₀).left_inv (mem_extChartAt_source y₀)]
    have hcm_one : ∀ u : Fin n → ℝ, u ∈ coordCLE ⁻¹' (extChartAt I y₀).target →
        ContMDiffAt 𝓘(ℝ, Fin n → ℝ) I ∞ chartMap u := fun u hu =>
      ((contMDiffOn_extChartAt_symm y₀).contMDiffAt (extChartAt_target_mem_nhds' hu)).comp u
        coordCLE.contDiff.contMDiff.contMDiffAt
    have hchart_bij : ∀ u : Fin n → ℝ, u ∈ coordCLE ⁻¹' (extChartAt I y₀).target →
        let y := chartMap u
        let L := mfderiv 𝓘(ℝ, Fin n → ℝ) I chartMap u
        let L_inv := mfderiv I 𝓘(ℝ, Fin n → ℝ) (fun z => coordCLE.symm (extChartAt I y₀ z)) y
        L_inv.comp L = ContinuousLinearMap.id ℝ (Fin n → ℝ) ∧
        L.comp L_inv = ContinuousLinearMap.id ℝ (TangentSpace I y) := fun u hu => by
      let y := chartMap u
      have hy_src : y ∈ (extChartAt I y₀).source := (extChartAt I y₀).map_target hu
      have hφ_md : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) I chartMap u :=
        (hcm_one u hu).mdifferentiableAt (by simp)
      have hψ_md : MDifferentiableAt I 𝓘(ℝ, Fin n → ℝ) (fun z => coordCLE.symm (extChartAt I y₀ z)) y := by
        have h1 : ContMDiffAt I 𝓘(ℝ, EM) ∞ (extChartAt I y₀) y :=
          contMDiffAt_extChartAt' (by rwa [← extChartAt_source I y₀])
        exact (coordCLE.symm.contDiff.contMDiff.contMDiffAt.comp y h1).mdifferentiableAt (by simp)
      have hu_eq : coordCLE.symm (extChartAt I y₀ y) = u := by
        dsimp only [y, chartMap]
        rw [(extChartAt I y₀).right_inv hu, ContinuousLinearEquiv.symm_apply_apply]
      let L_inv : TangentSpace I y →L[ℝ] (Fin n → ℝ) :=
        mfderiv I 𝓘(ℝ, Fin n → ℝ) (fun z => coordCLE.symm (extChartAt I y₀ z)) y
      refine ⟨?_, ?_⟩
      · have hev : ((fun z => coordCLE.symm (extChartAt I y₀ z)) ∘ chartMap) =ᶠ[𝓝 u] id := by
          filter_upwards [hopen_u.mem_nhds hu] with v hv
          dsimp only [Function.comp_apply, chartMap, id_eq]
          rw [(extChartAt I y₀).right_inv hv, ContinuousLinearEquiv.symm_apply_apply]
        have hcomp := hψ_md.hasMFDerivAt.comp u hφ_md.hasMFDerivAt
        have hid := (hasMFDerivAt_id (I := 𝓘(ℝ, Fin n → ℝ)) u).congr_of_eventuallyEq hev
        exact hcomp.mfderiv.symm.trans hid.mfderiv
      · have hev : (chartMap ∘ fun z => coordCLE.symm (extChartAt I y₀ z)) =ᶠ[𝓝 y] id := by
          filter_upwards [extChartAt_source_mem_nhds' hy_src] with z hz
          dsimp only [Function.comp_apply, chartMap, id_eq]
          rw [ContinuousLinearEquiv.apply_symm_apply, (extChartAt I y₀).left_inv hz]
        have hφ_at : HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) I chartMap (coordCLE.symm (extChartAt I y₀ y))
            (mfderiv 𝓘(ℝ, Fin n → ℝ) I chartMap u) := by
          rw [hu_eq]; exact hφ_md.hasMFDerivAt
        have hcomp := hφ_at.comp y hψ_md.hasMFDerivAt
        have hid := (hasMFDerivAt_id (I := I) y).congr_of_eventuallyEq hev
        exact hcomp.mfderiv.symm.trans hid.mfderiv
    let φx : (Fin n → ℝ) × ℝ → N := fun q => F.x (chartMap q.1, q.2)
    let φν : ∀ q : (Fin n → ℝ) × ℝ, TangentSpace IN (φx q) := fun q => F.ν (chartMap q.1, q.2)
    have hcm_sm : ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : (Fin n → ℝ) × ℝ => (chartMap q.1, q.2)) (u₀, t₀) :=
      ((hcm_one u₀ hu₀_mem).comp (u₀, t₀) contDiffAt_fst.contMDiffAt).prodMk contDiffAt_snd.contMDiffAt
    have hφx_sm : ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN ∞ φx (u₀, t₀) :=
      (F.hx_sm (chartMap u₀, t₀) ⟨trivial, ht₀⟩).comp (u₀, t₀) hcm_sm
    have hφν_sm : ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN.tangent ∞
        (fun q => TotalSpace.mk' EN (φx q) (φν q)) (u₀, t₀) :=
      (F.hν_sm (chartMap u₀, t₀) ⟨trivial, ht₀⟩).comp (u₀, t₀) hcm_sm
    let H : (Fin n → ℝ) × ℝ → Matrix (Fin n) (Fin n) ℝ := fun q =>
      Matrix.of fun i j =>
        gS (φx q) (gS.leviCivitaConnection.alongMap 𝓘(ℝ, (Fin n → ℝ) × ℝ) φx φν q (dirS i))
                  (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN φx q (dirS j))
    have hH_entry_cont : ∀ i j : Fin n, ContinuousAt (fun q => H q i j) (u₀, t₀) := by
      have hxi : ∀ j : Fin n, ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN.tangent ∞
          (fun q => TotalSpace.mk' EN (φx q) (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN φx q (dirS j))) (u₀, t₀) :=
        fun j => (hφx_sm.contMDiffAt_tangentMap
          (X := TotalSpace.mk' (E := TangentSpace 𝓘(ℝ, (Fin n → ℝ) × ℝ)) ((Fin n → ℝ) × ℝ) (u₀, t₀) (dirS j))
          (m := ∞) (by simp)).comp (u₀, t₀) (ChartFlow.contMDiff_constField (dirS j) (u₀, t₀))
      have hDν : ∀ i : Fin n, ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN.tangent ∞
          (fun q => TotalSpace.mk' EN (φx q)
            (gS.leviCivitaConnection.alongMap 𝓘(ℝ, (Fin n → ℝ) × ℝ) φx φν q (dirS i))) (u₀, t₀) := fun i => by
        have := nondegLCContMDiff gS
        exact gS.leviCivitaConnection.contMDiffAt_alongMap_apply (n := ∞)
          (by simpa using hφν_sm) (ChartFlow.contMDiff_constField (dirS i) (u₀, t₀))
      exact fun i j => (nondeg_contMDiffAt_alongMap gS hφx_sm (hDν i) (hxi j)).continuousAt
    have hH_quad : ∀ (u : Fin n → ℝ) (hu : u ∈ coordCLE ⁻¹' (extChartAt I y₀).target)
        (t : ℝ) (ht : t ∈ F.U) (w : Fin n → ℝ),
        dotProduct w ((H (u, t)).mulVec w) =
          F.hQuad (chartMap u) t (mfderiv 𝓘(ℝ, Fin n → ℝ) I chartMap u w) := by
      intro u hu t ht w
      have h1 : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) I ∞ chartMap u := hcm_one u hu
      have hcm_u : ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
          (fun q : (Fin n → ℝ) × ℝ => (chartMap q.1, q.2)) (u, t) :=
        (h1.comp (u, t) contDiffAt_fst.contMDiffAt).prodMk contDiffAt_snd.contMDiffAt
      have hx_u : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) IN F.x (chartMap u, t) :=
        (F.hx_sm (chartMap u, t) ⟨trivial, ht⟩).mdifferentiableAt (by simp)
      have hν_u : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) IN.tangent
          (fun r => TotalSpace.mk' EN (F.x r) (F.ν r)) (chartMap u, t) :=
        (F.hν_sm (chartMap u, t) ⟨trivial, ht⟩).mdifferentiableAt (by simp)
      have hmf_prod : ∀ z : Fin n → ℝ,
          mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun q : (Fin n → ℝ) × ℝ => (chartMap q.1, q.2))
            (u, t) (z, (0 : ℝ)) = (mfderiv 𝓘(ℝ, Fin n → ℝ) I chartMap u z, (0 : ℝ)) := fun z => by
        have hfst : HasMFDerivAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) 𝓘(ℝ, Fin n → ℝ) Prod.fst (u, t)
            (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ) :=
          (hasFDerivAt_fst (𝕜 := ℝ) (E := Fin n → ℝ) (F := ℝ) (p := (u, t))).hasMFDerivAt
        have hsnd : HasMFDerivAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) 𝓘(ℝ, ℝ) Prod.snd (u, t)
            (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ) :=
          (hasFDerivAt_snd (𝕜 := ℝ) (E := Fin n → ℝ) (F := ℝ) (p := (u, t))).hasMFDerivAt
        have hp := ((h1.mdifferentiableAt (by simp)).hasMFDerivAt.comp (u, t) hfst).prodMk hsnd
        exact congrArg (fun L => L (z, (0 : ℝ))) hp.mfderiv
      have hdx_eq : ∀ z : Fin n → ℝ,
          mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN φx (u, t) (z, (0 : ℝ)) =
            mfderiv (I.prod 𝓘(ℝ, ℝ)) IN F.x (chartMap u, t) (mfderiv 𝓘(ℝ, Fin n → ℝ) I chartMap u z, (0 : ℝ)) := fun z => by
        have h := congrArg (fun L => L (z, (0 : ℝ)))
          (mfderiv_comp (u, t) hx_u (hcm_u.mdifferentiableAt (by simp)))
        change _ = mfderiv (I.prod 𝓘(ℝ, ℝ)) IN F.x (chartMap u, t)
          (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun q : (Fin n → ℝ) × ℝ => (chartMap q.1, q.2)) (u, t) (z, (0 : ℝ))) at h
        rwa [hmf_prod z] at h
      have hDν_eq : ∀ z : Fin n → ℝ,
          gS.leviCivitaConnection.alongMap 𝓘(ℝ, (Fin n → ℝ) × ℝ) φx φν (u, t) (z, (0 : ℝ)) =
            gS.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) F.x F.ν (chartMap u, t)
              (mfderiv 𝓘(ℝ, Fin n → ℝ) I chartMap u z, (0 : ℝ)) := fun z => by
        have hsec_md := mdifferentiableAt_sectionCoord (F := EN) F.x F.ν hν_u
          (mem_baseSet_trivializationAt EN (TangentSpace IN) (F.x (chartMap u, t)))
        have h := congrArg (fun L => L (z, (0 : ℝ)))
          (gS.leviCivitaConnection.alongMap_comp F.x F.ν (hcm_u.mdifferentiableAt (by simp)) hx_u hsec_md)
        change _ = gS.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) F.x F.ν (chartMap u, t)
          (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun q : (Fin n → ℝ) × ℝ => (chartMap q.1, q.2)) (u, t) (z, (0 : ℝ))) at h
        rwa [hmf_prod z] at h
      have hsum_dx : mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN φx (u, t) (w, (0 : ℝ)) =
          ∑ j, w j • mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN φx (u, t) (dirS j) :=
        clm_map_sum_dirS (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN φx (u, t)) w
      have hsum_Dν : gS.leviCivitaConnection.alongMap 𝓘(ℝ, (Fin n → ℝ) × ℝ) φx φν (u, t) (w, (0 : ℝ)) =
          ∑ i, w i • gS.leviCivitaConnection.alongMap 𝓘(ℝ, (Fin n → ℝ) × ℝ) φx φν (u, t) (dirS i) :=
        clm_map_sum_dirS (gS.leviCivitaConnection.alongMap 𝓘(ℝ, (Fin n → ℝ) × ℝ) φx φν (u, t)) w
      unfold SmoothSphereFlow.hQuad
      rw [← hdx_eq w, ← hDν_eq w, hsum_dx, hsum_Dν]
      simp only [map_sum, map_smul, clm_sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, H, Matrix.of_apply,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        dsimp only [φx]; ring
    -- `H(u₀, t₀)` has strictly positive quadratic form on the compact unit sphere `Metric.sphere 0 1`!
    have hH0_pos : ∀ w : Fin n → ℝ, w ≠ 0 → 0 < dotProduct w ((H (u₀, t₀)).mulVec w) := fun w hw => by
      rw [hH_quad u₀ hu₀_mem t₀ ht₀ w]
      have hne : mfderiv 𝓘(ℝ, Fin n → ℝ) I chartMap u₀ w ≠ 0 := by
        intro h0; apply hw
        have hcomp := congrArg (fun L => L w) (hchart_bij u₀ hu₀_mem).1
        change mfderiv I 𝓘(ℝ, Fin n → ℝ) (fun z => coordCLE.symm (extChartAt I y₀ z)) (chartMap u₀)
          (mfderiv 𝓘(ℝ, Fin n → ℝ) I chartMap u₀ w) = w at hcomp
        rw [h0, map_zero] at hcomp
        exact hcomp.symm
      have hgen : ∀ (z : M) (hz : z = y₀) (v : TangentSpace I z), v ≠ 0 → 0 < F.hQuad z t₀ v := fun z hz v hv => by
        subst hz; exact hconv₀ z v hv
      exact hgen (chartMap u₀) hmap0 _ hne
    -- Uniform positive lower bound `m > 0` for `wᵀ H(u₀, t₀) w` on `Metric.sphere 0 1`:
    let S_sph : Set (Fin n → ℝ) := Metric.sphere (0 : Fin n → ℝ) 1
    have hq0_cont : Continuous (fun w : Fin n → ℝ => dotProduct w ((H (u₀, t₀)).mulVec w)) := by
      unfold dotProduct Matrix.mulVec; fun_prop
    obtain ⟨w_min, hw_minS, hw_min⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn
      (sphere_nonempty hn) hq0_cont.continuousOn
    have hw_min_ne : w_min ≠ 0 := by intro h0; simp [h0] at hw_minS
    set m : ℝ := dotProduct w_min ((H (u₀, t₀)).mulVec w_min)
    have hm_pos : 0 < m := hH0_pos w_min hw_min_ne
    let ε_m : ℝ := m / ((n : ℝ) ^ 2 + 1)
    have hε_m_pos : 0 < ε_m := by positivity
    have h1_ball : ∀ i j, ∃ r > 0, ∀ q : (Fin n → ℝ) × ℝ, dist q (u₀, t₀) < r →
        |H q i j - H (u₀, t₀) i j| < ε_m := fun i j => by
      have hc : ContinuousAt (fun q => |H q i j - H (u₀, t₀) i j|) (u₀, t₀) :=
        ((hH_entry_cont i j).sub continuousAt_const).abs
      exact Metric.eventually_nhds_iff.mp (hc.eventually (gt_mem_nhds (by simpa using hε_m_pos)))
    obtain ⟨r_u, hr_u_pos, hr_u⟩ := Metric.isOpen_iff.mp hopen_u u₀ hu₀_mem
    obtain ⟨r_t, hr_t_pos, hr_t⟩ := Metric.isOpen_iff.mp F.hU_open t₀ ht₀
    choose r_ij hr_ij_pos hr_ij using h1_ball
    let δ : ℝ := min (min r_u r_t) (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩)
      fun ij : Fin n × Fin n => r_ij ij.1 ij.2)
    have hδ_pos : 0 < δ :=
      lt_min (lt_min hr_u_pos hr_t_pos) ((Finset.lt_inf'_iff _).mpr fun ij _ => hr_ij_pos ij.1 ij.2)
    have hball_prop : ∀ u t, dist u u₀ < δ → dist t t₀ < δ →
        (u ∈ coordCLE ⁻¹' (extChartAt I y₀).target ∧ t ∈ F.U) ∧
        ∀ i j, |H (u, t) i j - H (u₀, t₀) i j| < ε_m := fun u t hu ht => by
      have hd : dist (u, t) (u₀, t₀) < δ := max_lt hu ht
      refine ⟨⟨hr_u (lt_of_lt_of_le hu (le_trans (min_le_left _ _) (min_le_left _ _))),
               hr_t (lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_right _ _)))⟩, fun i j => ?_⟩
      have hle : δ ≤ r_ij i j := le_trans (min_le_right _ _)
        (Finset.inf'_le (fun ij : Fin n × Fin n => r_ij ij.1 ij.2) (Finset.mem_univ (i, j)))
      exact hr_ij i j (u, t) (lt_of_lt_of_le hd hle)
    let V_u' : Set (Fin n → ℝ) := Metric.ball u₀ δ
    let W : Set M := (extChartAt I y₀).source ∩ (extChartAt I y₀) ⁻¹' (coordCLE '' V_u')
    have hW_open : IsOpen W := by
      have himg : IsOpen (coordCLE '' V_u') := coordCLE.toHomeomorph.isOpenMap V_u' Metric.isOpen_ball
      exact (continuousOn_extChartAt y₀).isOpen_inter_preimage (isOpen_extChartAt_source y₀) himg
    have hy₀_W : y₀ ∈ W := ⟨mem_extChartAt_source y₀, u₀, Metric.mem_ball_self hδ_pos, by
      change coordCLE (coordCLE.symm (extChartAt I y₀ y₀)) = extChartAt I y₀ y₀
      exact ContinuousLinearEquiv.apply_symm_apply _ _⟩
    have hIoo_dist : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), dist t t₀ < δ := fun t ht => by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
    refine ⟨W, δ, hW_open, hy₀_W, hδ_pos, fun t ht => (hball_prop u₀ t (by simpa using hδ_pos) (hIoo_dist t ht)).1.2, ?_⟩
    intro y hy t ht v hv
    obtain ⟨hy_src, u, hu_Vu', hcu_eq⟩ := hy
    have hprop := hball_prop u t (Metric.mem_ball.mp hu_Vu') (hIoo_dist t ht)
    have hmap_u : chartMap u = y := by
      dsimp only [chartMap]; rw [hcu_eq, (extChartAt I y₀).left_inv hy_src]
    let v' : TangentSpace I (chartMap u) := hmap_u.symm ▸ v
    let w : Fin n → ℝ := mfderiv I 𝓘(ℝ, Fin n → ℝ) (fun z => coordCLE.symm (extChartAt I y₀ z)) (chartMap u) v'
    have hcm_w : mfderiv 𝓘(ℝ, Fin n → ℝ) I chartMap u w = v' :=
      congrArg (fun L => L v') (hchart_bij u hprop.1.1).2
    have hw_ne : w ≠ 0 := by
      intro hw0; apply hv
      have hzero : mfderiv 𝓘(ℝ, Fin n → ℝ) I chartMap u (0 : Fin n → ℝ) = 0 :=
        map_zero (mfderiv 𝓘(ℝ, Fin n → ℝ) I chartMap u)
      rw [hw0, hzero] at hcm_w
      have hgen : ∀ (z : M) (hz : z = y) (h0 : (0 : TangentSpace I z) = hz.symm ▸ v), v = 0 := by
        intro z hz h0; subst hz; exact h0.symm
      exact hgen (chartMap u) hmap_u hcm_w
    have hH_ut_pos : 0 < dotProduct w ((H (u, t)).mulVec w) := by
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      let w₁ : Fin n → ℝ := ‖w‖⁻¹ • w
      have hw₁S : w₁ ∈ S_sph := by simp [S_sph, w₁, norm_smul, inv_mul_cancel₀ hw_pos.ne']
      have hw₁_coord : ∀ i, |w₁ i| ≤ 1 := fun i => by
        calc |w₁ i| = ‖w₁ i‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖w₁‖ := norm_le_pi_norm w₁ i
          _ = 1 := by simpa [S_sph] using hw₁S
      have hdiff : |dotProduct w₁ ((H (u, t)).mulVec w₁) - dotProduct w₁ ((H (u₀, t₀)).mulVec w₁)| ≤ (n : ℝ) ^ 2 * ε_m := by
        have heq : dotProduct w₁ ((H (u, t)).mulVec w₁) - dotProduct w₁ ((H (u₀, t₀)).mulVec w₁) =
            ∑ i, ∑ j, w₁ i * (H (u, t) i j - H (u₀, t₀) i j) * w₁ j := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [heq]
        calc |∑ i, ∑ j, w₁ i * (H (u, t) i j - H (u₀, t₀) i j) * w₁ j|
            ≤ ∑ i, |∑ j, w₁ i * (H (u, t) i j - H (u₀, t₀) i j) * w₁ j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, ∑ j, |w₁ i * (H (u, t) i j - H (u₀, t₀) i j) * w₁ j| :=
              Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ε_m := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_mul]
              have h1 := mul_le_mul (hw₁_coord i) (hprop.2 i j).le (abs_nonneg _) zero_le_one
              have h2 := mul_le_mul h1 (hw₁_coord j) (abs_nonneg _) (by positivity)
              linarith
          _ = (n : ℝ) ^ 2 * ε_m := by simp [sq]; ring
      have hlt_m : (n : ℝ) ^ 2 * ε_m < m := by
        dsimp only [ε_m]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      have h1 : 0 < dotProduct w₁ ((H (u, t)).mulVec w₁) := by
        have hm_le : m ≤ dotProduct w₁ ((H (u₀, t₀)).mulVec w₁) := hw_min hw₁S
        linarith [(abs_le.mp hdiff).1]
      have hsc := quad_scale (H (u, t)) ‖w‖⁻¹ w
      have hinv : dotProduct w ((H (u, t)).mulVec w) = ‖w‖ ^ 2 * dotProduct w₁ ((H (u, t)).mulVec w₁) := by
        dsimp only [w₁]; rw [hsc]; field_simp [hw_pos.ne']
      rw [hinv]; exact mul_pos (sq_pos_of_pos hw_pos) h1
    have hq := hH_quad u hprop.1.1 t hprop.1.2 w
    rw [hq, hcm_w] at hH_ut_pos
    have hcongr : ∀ (z : M) (hz : z = y), F.hQuad z t (hz.symm ▸ v) = F.hQuad y t v := fun z hz => by
      subst hz; rfl
    rwa [hcongr (chartMap u) hmap_u] at hH_ut_pos
  -- Cover compact `M` by finitely many `W_{y_k}` and take `δ = min_k δ_k > 0`:
  choose W δ hW_open hy_W hδ_pos hIoo_U hW_conv using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W hW_open fun y _ => Set.mem_iUnion.mpr ⟨y, hy_W y⟩
  have hs_ne : s.Nonempty := by
    obtain ⟨y₀⟩ := ‹Nonempty M›
    obtain ⟨k, hk, _⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y₀))
    exact ⟨k, hk⟩
  let δ_min : ℝ := s.inf' hs_ne δ
  have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff hs_ne).mpr fun k _ => hδ_pos k
  refine ⟨δ_min, hδ_min_pos, fun t ht => ?_⟩
  have hsub : ∀ k ∈ s, t ∈ Set.Ioo (t₀ - δ k) (t₀ + δ k) := fun k hk => by
    have hle : δ_min ≤ δ k := Finset.inf'_le δ hk
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨k₀, hk₀⟩ := hs_ne
  refine ⟨hIoo_U k₀ (hsub k₀ hk₀), fun y v hv => ?_⟩
  obtain ⟨k, hk, hyW⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
  exact hW_conv k y hyW t (hsub k hk) v hv

/-- **Proposition 17** (BIS1 §6, p. 1074):
Let `M_0 ⊂ S^{n+1}` (`n ≥ 1`) be a closed strictly convex hypersurface, let `f` be a strictly
monotone, 1-homogeneous, convex curvature function, and let `0 < p < ∞`. Let `x` be a smooth
solution of `∂_t x = -f(κ)^p ν` in `S^{n+1}` on `[0, T)` starting from `M_0`.
Then **all** flow hypersurfaces `M_t` (`t ∈ [0, T)`) remain strictly convex, with a uniform
positive lower bound `κ₀ > 0` (`κ₀ · g_t(v, v) ≤ h_t(v, v)` for all `t ∈ [0, T)`, `y ∈ M`,
`v ∈ T_y M`), and the polar dual hypersurfaces `x̃_t ⊂ S^{n+1}` satisfy Eq. (6.1) with uniformly
bounded principal curvatures `κ̃_max ≤ κ₀⁻¹`. -/
theorem proposition_17 (hn : 1 ≤ n)
    (f : PosOneHomCurvatureFn n) (hconv : ConvexOn ℝ (posCone n) f.Φ)
    {p : ℝ} (hp : 0 < p)
    (F : SmoothSphereFlow I M gS n f p) :
    (∀ t ∈ Set.Ico 0 F.T, ∀ y : M, ∀ v : TangentSpace I y, v ≠ 0 → 0 < F.hQuad y t v) ∧
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ t ∈ Set.Ico 0 F.T, ∀ y : M, ∀ v : TangentSpace I y,
      κ₀ * F.gQuad y t v ≤ F.hQuad y t v := by
  -- Helper: given `0 < T₁ ≤ F.T` such that every `t ∈ [0, T₁)` is strictly convex,
  -- we obtain a uniform lower bound `κ₀ > 0` (independent of `T₁`, determined only at `t = 0`!) on `[0, T₁)`.
  have hunif_on_prefix : ∀ {T₁ : ℝ} (hT₁_pos : 0 < T₁) (hT₁_le : T₁ ≤ F.T),
      (∀ t ∈ Set.Ico 0 T₁, ∀ y : M, ∀ v : TangentSpace I y, v ≠ 0 → 0 < F.hQuad y t v) →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ t ∈ Set.Ico 0 T₁, ∀ y : M, ∀ v : TangentSpace I y,
        κ₀ * F.gQuad y t v ≤ F.hQuad y t v := by
    intro T₁ hT₁_pos hT₁_le hconv_pref
    -- Extend strict convexity to an open set `U₁ ⊇ [0, T₁)` using openness at `t = 0`!
    obtain ⟨δ₀, hδ₀_pos, hconv_zero⟩ := isOpen_strictlyConvex_times hn F (F.hIco ⟨le_rfl, F.hT⟩) F.hh_init
    let U₁ : Set ℝ := Set.Ioo (-δ₀) T₁
    have hU₁_open : IsOpen U₁ := isOpen_Ioo
    have hIco_U₁ : Set.Ico 0 T₁ ⊆ U₁ := fun t ht => ⟨by linarith [ht.1], ht.2⟩
    have hU₁_sub : U₁ ⊆ F.U := fun t ht => by
      by_cases ht0 : t < 0
      · exact (hconv_zero t ⟨by linarith [ht.1], by linarith⟩).1
      · exact F.hIco ⟨not_lt.mp ht0, lt_of_lt_of_le ht.2 hT₁_le⟩
    have hU₁_conv : ∀ t ∈ U₁, ∀ y : M, ∀ v : TangentSpace I y, v ≠ 0 → 0 < F.hQuad y t v := fun t ht => by
      by_cases ht0 : t < 0
      · exact (hconv_zero t ⟨by linarith [ht.1], by linarith⟩).2
      · exact hconv_pref t ⟨not_lt.mp ht0, ht.2⟩
    let S₁ : SpaceFormFlow I M gS 1 n :=
      { dimM := F.dimM
        dimN := F.dimN
        hcurv := quadric_hasConstSectCurv F.Q
        T := T₁
        hT := hT₁_pos
        U := U₁
        hU_open := hU₁_open
        hIco := hIco_U₁
        x := F.x
        hx_sm := fun q hq => F.hx_sm q ⟨trivial, hU₁_sub hq.2⟩
        ν := F.ν
        hν_sm := fun q hq => F.hν_sm q ⟨trivial, hU₁_sub hq.2⟩
        hν_unit := fun y t ht => F.hν_unit y t (hU₁_sub ht)
        hν_orth := fun y t ht => F.hν_orth y t (hU₁_sub ht)
        hg_pos := fun y t ht => F.hg_pos y t (hU₁_sub ht)
        hh_pos := fun y t ht => hU₁_conv t ht y
        F := powerOp f p
        hflow := fun y t ht => F.hflow_on_convex y t (hU₁_sub ht) (hU₁_conv t ht) }
    obtain ⟨M₀, hM₀_pos, _, hbd⟩ := uniform_maxInvCurv_bound hn S₁ f hconv hp rfl
    refine ⟨M₀⁻¹, inv_pos.mpr hM₀_pos, fun t ht y v => ?_⟩
    have htU₁ : t ∈ S₁.U := hIco_U₁ ht
    have hg_pd := gMatAt_posDef_pc S₁ (y := y) htU₁ S₁.stdBasis
    have hh_pd := hMatAt_posDef_pc S₁ (y := y) htU₁ S₁.stdBasis
    have hM_le : S₁.maxInvCurv y t ≤ M₀ := hbd y t ht
    have hgi_pd : (S₁.gMatAt y t S₁.stdBasis)⁻¹.PosDef := by
      have hu : IsUnit (S₁.gMatAt y t S₁.stdBasis).det := isUnit_iff_ne_zero.mpr hg_pd.det_pos.ne'
      have heq : (S₁.gMatAt y t S₁.stdBasis)⁻¹ =
          ((S₁.gMatAt y t S₁.stdBasis)⁻¹)ᵀ * S₁.gMatAt y t S₁.stdBasis * (S₁.gMatAt y t S₁.stdBasis)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, posDef_symm hg_pd, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      rw [heq]; exact posDef_conj (by rw [Matrix.det_nonsing_inv]; exact hu.ringInverse) hg_pd
    have hhi_pd : (S₁.hMatAt y t S₁.stdBasis)⁻¹.PosDef := by
      have hu : IsUnit (S₁.hMatAt y t S₁.stdBasis).det := isUnit_iff_ne_zero.mpr hh_pd.det_pos.ne'
      have heq : (S₁.hMatAt y t S₁.stdBasis)⁻¹ =
          ((S₁.hMatAt y t S₁.stdBasis)⁻¹)ᵀ * S₁.hMatAt y t S₁.stdBasis * (S₁.hMatAt y t S₁.stdBasis)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, posDef_symm hh_pd, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      rw [heq]; exact posDef_conj (by rw [Matrix.det_nonsing_inv]; exact hu.ringInverse) hh_pd
    have hμ_pos : 0 < S₁.maxInvCurv y t := maxRayleigh_pos hn hgi_pd hhi_pd
    have hinv_le : M₀⁻¹ ≤ (S₁.maxInvCurv y t)⁻¹ := inv_anti₀ hμ_pos hM_le
    -- Expand `v` in `S₁.stdBasis` and apply `quad_lower_bound_of_maxRayleigh_inv`!
    let c : Fin n → ℝ := S₁.stdBasis.equivFun v
    have hv_sum : v = ∑ i : Fin n, c i • S₁.stdBasis i := (S₁.stdBasis.sum_equivFun v).symm
    have hpair_sum : ∀ (L : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (y, t) →L[ℝ] TangentSpace IN (F.x (y, t)))
        (a : Fin n → ℝ) (b : Fin n → EM),
        L (∑ i : Fin n, a i • b i, (0 : ℝ)) = ∑ i : Fin n, a i • L (b i, (0 : ℝ)) := by
      intro L a b
      have hpair : ((∑ i : Fin n, a i • b i, (0 : ℝ)) : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (y, t)) =
          ∑ i : Fin n, a i • ((b i, (0 : ℝ)) : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (y, t)) :=
        Prod.ext (by rw [Prod.fst_sum]; simp) (by rw [Prod.snd_sum]; simp)
      exact (congrArg L hpair).trans
        ((map_sum L _ _).trans (Finset.sum_congr rfl fun i _ => map_smul L (a i) (b i, (0 : ℝ))))
    have hg_val : F.gQuad y t v = dotProduct c ((S₁.gMatAt y t S₁.stdBasis).mulVec c) := by
      unfold SmoothSphereFlow.gQuad
      have hL : mfderiv (I.prod 𝓘(ℝ, ℝ)) IN F.x (y, t) (v, (0 : ℝ)) =
          ∑ i : Fin n, c i • mfderiv (I.prod 𝓘(ℝ, ℝ)) IN F.x (y, t) (S₁.stdBasis i, (0 : ℝ)) := by
        rw [hv_sum]; exact hpair_sum (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN F.x (y, t)) c (fun i => S₁.stdBasis i)
      rw [hL]
      simp only [map_sum, map_smul, clm_sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
        SpaceFormFlow.gMatAt, Matrix.of_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change c j * (c i * gS (F.x (y, t)) (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN F.x (y, t) (S₁.stdBasis i, 0))
            (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN F.x (y, t) (S₁.stdBasis j, 0))) =
        c i * (gS (F.x (y, t)) (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN F.x (y, t) (S₁.stdBasis i, 0))
            (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN F.x (y, t) (S₁.stdBasis j, 0)) * c j)
      ring
    have hh_val : F.hQuad y t v = dotProduct c ((S₁.hMatAt y t S₁.stdBasis).mulVec c) := by
      unfold SmoothSphereFlow.hQuad
      have hL1 : mfderiv (I.prod 𝓘(ℝ, ℝ)) IN F.x (y, t) (v, (0 : ℝ)) =
          ∑ i : Fin n, c i • mfderiv (I.prod 𝓘(ℝ, ℝ)) IN F.x (y, t) (S₁.stdBasis i, (0 : ℝ)) := by
        rw [hv_sum]; exact hpair_sum (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN F.x (y, t)) c (fun i => S₁.stdBasis i)
      have hL2 : gS.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) F.x F.ν (y, t) (v, (0 : ℝ)) =
          ∑ i : Fin n, c i • gS.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) F.x F.ν (y, t) (S₁.stdBasis i, (0 : ℝ)) := by
        rw [hv_sum]; exact hpair_sum (gS.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) F.x F.ν (y, t)) c (fun i => S₁.stdBasis i)
      rw [hL1, hL2]
      simp only [map_sum, map_smul, clm_sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
        SpaceFormFlow.hMatAt, Matrix.of_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change c j * (c i * gS (F.x (y, t))
            (gS.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) F.x F.ν (y, t) (S₁.stdBasis i, 0))
            (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN F.x (y, t) (S₁.stdBasis j, 0))) =
        c i * (gS (F.x (y, t))
            (gS.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) F.x F.ν (y, t) (S₁.stdBasis i, 0))
            (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN F.x (y, t) (S₁.stdBasis j, 0)) * c j)
      ring
    have hlow := quad_lower_bound_of_maxRayleigh_inv hn hg_pd hh_pd c
    have hg_nn : 0 ≤ dotProduct c ((S₁.gMatAt y t S₁.stdBasis).mulVec c) := by
      by_cases hc0 : c = 0
      · simp [hc0]
      · exact (by simpa [star_trivial] using hg_pd.dotProduct_mulVec_pos hc0 : (0 : ℝ) < _).le
    rw [hg_val, hh_val]
    exact le_trans (mul_le_mul_of_nonneg_right hinv_le hg_nn) hlow
  -- Step 1: Prove strict convexity holds for ALL `t ∈ [0, F.T)` by BIS1's first-loss-of-convexity contradiction!
  have hall_conv : ∀ t ∈ Set.Ico 0 F.T, ∀ y : M, ∀ v : TangentSpace I y, v ≠ 0 → 0 < F.hQuad y t v := by
    let Bad : Set ℝ := {t ∈ Set.Ico 0 F.T | ∃ y : M, ∃ v : TangentSpace I y, v ≠ 0 ∧ F.hQuad y t v ≤ 0}
    by_contra hnot
    push Not at hnot
    obtain ⟨t_bad, ht_bad, y_bad, v_bad, hv_bad_ne, hv_bad_le⟩ := hnot
    have hBad_ne : Bad.Nonempty := ⟨t_bad, ht_bad, y_bad, v_bad, hv_bad_ne, hv_bad_le⟩
    have hBad_bdd : BddBelow Bad := ⟨0, fun t ht => ht.1.1⟩
    set T_star : ℝ := sInf Bad
    have hT_star_le : T_star ≤ t_bad := csInf_le hBad_bdd ⟨ht_bad, y_bad, v_bad, hv_bad_ne, hv_bad_le⟩
    have hT_star_lt : T_star < F.T := lt_of_le_of_lt hT_star_le ht_bad.2
    -- `T_star > 0` by openness of strict convexity at `t = 0`:
    obtain ⟨δ₀, hδ₀_pos, hconv_zero⟩ := isOpen_strictlyConvex_times hn F (F.hIco ⟨le_rfl, F.hT⟩) F.hh_init
    have hT_star_ge : δ₀ ≤ T_star := by
      refine le_csInf hBad_ne fun t ht => ?_
      by_contra hlt
      push Not at hlt
      obtain ⟨y, v, hv_ne, hv_le⟩ := ht.2
      have hpos := (hconv_zero t ⟨by linarith [ht.1.1], by linarith⟩).2 y v hv_ne
      linarith
    have hT_star_pos : 0 < T_star := lt_of_lt_of_le hδ₀_pos hT_star_ge
    -- On `[0, T_star)`, every slice is strictly convex!
    have hpref_conv : ∀ t ∈ Set.Ico 0 T_star, ∀ y : M, ∀ v : TangentSpace I y, v ≠ 0 → 0 < F.hQuad y t v := by
      intro t ht y v hv
      by_contra hle
      push Not at hle
      have ht_bad' : t ∈ Bad := ⟨⟨ht.1, lt_trans ht.2 hT_star_lt⟩, y, v, hv, hle⟩
      exact not_lt_of_ge (csInf_le hBad_bdd ht_bad') ht.2
    -- Apply uniform convexity bound on `[0, T_star)`!
    obtain ⟨κ₀, hκ₀_pos, hκ₀_bd⟩ := hunif_on_prefix hT_star_pos hT_star_lt.le hpref_conv
    -- Pass to the limit `t → T_star⁻` to show `M_{T_star}` IS strictly convex!
    have hconv_T_star : ∀ y : M, ∀ v : TangentSpace I y, v ≠ 0 → 0 < F.hQuad y T_star v := by
      intro y v hv
      have htU : T_star ∈ F.U := F.hIco ⟨hT_star_pos.le, hT_star_lt⟩
      -- Prove continuity of `t ↦ F.gQuad y t v` and `t ↦ F.hQuad y t v` at `T_star` using a chart at `y`:
      let e_b : Module.Basis (Fin n) ℝ EM := Module.finBasisOfFinrankEq ℝ EM F.dimM
      let coordCLE : (Fin n → ℝ) ≃L[ℝ] EM := e_b.equivFunL.symm
      let chartMap : (Fin n → ℝ) → M := fun u => (extChartAt I y).symm (coordCLE u)
      let u₀ : Fin n → ℝ := coordCLE.symm (extChartAt I y y)
      have hu₀_mem : u₀ ∈ coordCLE ⁻¹' (extChartAt I y).target := by
        change coordCLE (coordCLE.symm (extChartAt I y y)) ∈ (extChartAt I y).target
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact mem_extChartAt_target y
      have hmap0 : chartMap u₀ = y := by
        dsimp only [chartMap, u₀]
        rw [ContinuousLinearEquiv.apply_symm_apply, (extChartAt I y).left_inv (mem_extChartAt_source y)]
      have hcm_u₀ : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) I ∞ chartMap u₀ :=
        ((contMDiffOn_extChartAt_symm y).contMDiffAt (extChartAt_target_mem_nhds' hu₀_mem)).comp u₀
          coordCLE.contDiff.contMDiff.contMDiffAt
      let v' : TangentSpace I (chartMap u₀) := hmap0.symm ▸ v
      let w : Fin n → ℝ := mfderiv I 𝓘(ℝ, Fin n → ℝ) (fun z => coordCLE.symm (extChartAt I y z)) (chartMap u₀) v'
      have hcm_w : mfderiv 𝓘(ℝ, Fin n → ℝ) I chartMap u₀ w = hmap0.symm ▸ v := by
        have hy_src : chartMap u₀ ∈ (extChartAt I y).source := (extChartAt I y).map_target hu₀_mem
        have hψ_md : MDifferentiableAt I 𝓘(ℝ, Fin n → ℝ) (fun z => coordCLE.symm (extChartAt I y z)) (chartMap u₀) := by
          have h1 : ContMDiffAt I 𝓘(ℝ, EM) ∞ (extChartAt I y) (chartMap u₀) :=
            contMDiffAt_extChartAt' (by rwa [← extChartAt_source I y])
          exact (coordCLE.symm.contDiff.contMDiff.contMDiffAt.comp (chartMap u₀) h1).mdifferentiableAt (by simp)
        have hφ_md : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) I chartMap u₀ := hcm_u₀.mdifferentiableAt (by simp)
        have hu_eq : coordCLE.symm (extChartAt I y (chartMap u₀)) = u₀ := by
          dsimp only [chartMap]; rw [(extChartAt I y).right_inv hu₀_mem, ContinuousLinearEquiv.symm_apply_apply]
        have hev : (chartMap ∘ fun z => coordCLE.symm (extChartAt I y z)) =ᶠ[𝓝 (chartMap u₀)] id := by
          filter_upwards [extChartAt_source_mem_nhds' hy_src] with z hz
          dsimp only [Function.comp_apply, chartMap, id_eq]
          rw [ContinuousLinearEquiv.apply_symm_apply, (extChartAt I y).left_inv hz]
        have hφ_at : HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) I chartMap (coordCLE.symm (extChartAt I y (chartMap u₀)))
            (mfderiv 𝓘(ℝ, Fin n → ℝ) I chartMap u₀) := by rw [hu_eq]; exact hφ_md.hasMFDerivAt
        have hcomp := hφ_at.comp (chartMap u₀) hψ_md.hasMFDerivAt
        have hid := (hasMFDerivAt_id (I := I) (chartMap u₀)).congr_of_eventuallyEq hev
        have hcomp_id : (mfderiv 𝓘(ℝ, Fin n → ℝ) I chartMap u₀).comp
            (mfderiv I 𝓘(ℝ, Fin n → ℝ) (fun z => coordCLE.symm (extChartAt I y z)) (chartMap u₀)) =
            ContinuousLinearMap.id ℝ (TangentSpace I (chartMap u₀)) :=
          hcomp.mfderiv.symm.trans hid.mfderiv
        exact congrArg (fun L => L v') hcomp_id
      let φx : (Fin n → ℝ) × ℝ → N := fun q => F.x (chartMap q.1, q.2)
      let φν : ∀ q : (Fin n → ℝ) × ℝ, TangentSpace IN (φx q) := fun q => F.ν (chartMap q.1, q.2)
      have hcm_p : ∀ t ∈ F.U, ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
          (fun q : (Fin n → ℝ) × ℝ => (chartMap q.1, q.2)) (u₀, t) := fun t _ =>
        (hcm_u₀.comp (u₀, t) contDiffAt_fst.contMDiffAt).prodMk contDiffAt_snd.contMDiffAt
      have hφx_sm : ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN ∞ φx (u₀, T_star) :=
        (F.hx_sm (chartMap u₀, T_star) ⟨trivial, htU⟩).comp (u₀, T_star) (hcm_p T_star htU)
      have hφν_sm : ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN.tangent ∞
          (fun q => TotalSpace.mk' EN (φx q) (φν q)) (u₀, T_star) :=
        (F.hν_sm (chartMap u₀, T_star) ⟨trivial, htU⟩).comp (u₀, T_star) (hcm_p T_star htU)
      have hdx_sm : ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN.tangent ∞
          (fun q => TotalSpace.mk' EN (φx q) (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN φx q (w, (0 : ℝ)))) (u₀, T_star) :=
        (hφx_sm.contMDiffAt_tangentMap
          (X := TotalSpace.mk' (E := TangentSpace 𝓘(ℝ, (Fin n → ℝ) × ℝ)) ((Fin n → ℝ) × ℝ) (u₀, T_star) (w, (0 : ℝ)))
          (m := ∞) (by simp)).comp (u₀, T_star) (ChartFlow.contMDiff_constField (w, (0 : ℝ)) (u₀, T_star))
      have hDν_sm : ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN.tangent ∞
          (fun q => TotalSpace.mk' EN (φx q)
            (gS.leviCivitaConnection.alongMap 𝓘(ℝ, (Fin n → ℝ) × ℝ) φx φν q (w, (0 : ℝ)))) (u₀, T_star) := by
        have := nondegLCContMDiff gS
        exact gS.leviCivitaConnection.contMDiffAt_alongMap_apply (n := ∞)
          (by simpa using hφν_sm) (ChartFlow.contMDiff_constField (w, (0 : ℝ)) (u₀, T_star))
      have heq_t : ∀ t ∈ F.U,
          F.gQuad y t v = gS (φx (u₀, t))
            (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN φx (u₀, t) (w, (0 : ℝ)))
            (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN φx (u₀, t) (w, (0 : ℝ))) ∧
          F.hQuad y t v = gS (φx (u₀, t))
            (gS.leviCivitaConnection.alongMap 𝓘(ℝ, (Fin n → ℝ) × ℝ) φx φν (u₀, t) (w, (0 : ℝ)))
            (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN φx (u₀, t) (w, (0 : ℝ))) := fun t ht => by
        have hfst : HasMFDerivAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) 𝓘(ℝ, Fin n → ℝ) Prod.fst (u₀, t)
            (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ) :=
          (hasFDerivAt_fst (𝕜 := ℝ) (E := Fin n → ℝ) (F := ℝ) (p := (u₀, t))).hasMFDerivAt
        have hsnd : HasMFDerivAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) 𝓘(ℝ, ℝ) Prod.snd (u₀, t)
            (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ) :=
          (hasFDerivAt_snd (𝕜 := ℝ) (E := Fin n → ℝ) (F := ℝ) (p := (u₀, t))).hasMFDerivAt
        have hmf_prod : mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) (I.prod 𝓘(ℝ, ℝ))
            (fun q : (Fin n → ℝ) × ℝ => (chartMap q.1, q.2)) (u₀, t) (w, (0 : ℝ)) =
            (mfderiv 𝓘(ℝ, Fin n → ℝ) I chartMap u₀ w, (0 : ℝ)) :=
          congrArg (fun L => L (w, (0 : ℝ)))
            (((hcm_u₀.mdifferentiableAt (by simp)).hasMFDerivAt.comp (u₀, t) hfst).prodMk hsnd).mfderiv
        have hx_u : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) IN F.x (chartMap u₀, t) :=
          (F.hx_sm (chartMap u₀, t) ⟨trivial, ht⟩).mdifferentiableAt (by simp)
        have hν_u : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) IN.tangent
            (fun r => TotalSpace.mk' EN (F.x r) (F.ν r)) (chartMap u₀, t) :=
          (F.hν_sm (chartMap u₀, t) ⟨trivial, ht⟩).mdifferentiableAt (by simp)
        have hdx : mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN φx (u₀, t) (w, (0 : ℝ)) =
            mfderiv (I.prod 𝓘(ℝ, ℝ)) IN F.x (chartMap u₀, t) (mfderiv 𝓘(ℝ, Fin n → ℝ) I chartMap u₀ w, (0 : ℝ)) := by
          have h := congrArg (fun L => L (w, (0 : ℝ)))
            (mfderiv_comp (u₀, t) hx_u ((hcm_p t ht).mdifferentiableAt (by simp)))
          change _ = mfderiv (I.prod 𝓘(ℝ, ℝ)) IN F.x (chartMap u₀, t)
            (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun q : (Fin n → ℝ) × ℝ => (chartMap q.1, q.2)) (u₀, t) (w, (0 : ℝ))) at h
          rwa [hmf_prod] at h
        have hDν : gS.leviCivitaConnection.alongMap 𝓘(ℝ, (Fin n → ℝ) × ℝ) φx φν (u₀, t) (w, (0 : ℝ)) =
            gS.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) F.x F.ν (chartMap u₀, t)
              (mfderiv 𝓘(ℝ, Fin n → ℝ) I chartMap u₀ w, (0 : ℝ)) := by
          have hsec_md := mdifferentiableAt_sectionCoord (F := EN) F.x F.ν hν_u
            (mem_baseSet_trivializationAt EN (TangentSpace IN) (F.x (chartMap u₀, t)))
          have h := congrArg (fun L => L (w, (0 : ℝ)))
            (gS.leviCivitaConnection.alongMap_comp F.x F.ν ((hcm_p t ht).mdifferentiableAt (by simp)) hx_u hsec_md)
          change _ = gS.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) F.x F.ν (chartMap u₀, t)
            (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun q : (Fin n → ℝ) × ℝ => (chartMap q.1, q.2)) (u₀, t) (w, (0 : ℝ))) at h
          rwa [hmf_prod] at h
        rw [hdx, hDν, hcm_w]
        have hcongr_g : ∀ (z : M) (hz : z = y), F.gQuad z t (hz.symm ▸ v) = F.gQuad y t v := fun z hz => by subst hz; rfl
        have hcongr_h : ∀ (z : M) (hz : z = y), F.hQuad z t (hz.symm ▸ v) = F.hQuad y t v := fun z hz => by subst hz; rfl
        exact ⟨(hcongr_g (chartMap u₀) hmap0).symm, (hcongr_h (chartMap u₀) hmap0).symm⟩
      have hcont_g : ContinuousAt (fun t : ℝ => F.gQuad y t v) T_star := by
        have h1 : ContinuousAt (fun t : ℝ => gS (φx (u₀, t))
            (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN φx (u₀, t) (w, (0 : ℝ)))
            (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN φx (u₀, t) (w, (0 : ℝ)))) T_star :=
          ((nondeg_contMDiffAt_alongMap gS hφx_sm hdx_sm hdx_sm).continuousAt).comp
            (f := fun t : ℝ => (u₀, t)) (continuous_const.prodMk continuous_id).continuousAt
        refine h1.congr ?_
        filter_upwards [F.hU_open.mem_nhds htU] with t ht
        exact (heq_t t ht).1.symm
      have hcont_h : ContinuousAt (fun t : ℝ => F.hQuad y t v) T_star := by
        have h1 : ContinuousAt (fun t : ℝ => gS (φx (u₀, t))
            (gS.leviCivitaConnection.alongMap 𝓘(ℝ, (Fin n → ℝ) × ℝ) φx φν (u₀, t) (w, (0 : ℝ)))
            (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN φx (u₀, t) (w, (0 : ℝ)))) T_star :=
          ((nondeg_contMDiffAt_alongMap gS hφx_sm hDν_sm hdx_sm).continuousAt).comp
            (f := fun t : ℝ => (u₀, t)) (continuous_const.prodMk continuous_id).continuousAt
        refine h1.congr ?_
        filter_upwards [F.hU_open.mem_nhds htU] with t ht
        exact (heq_t t ht).2.symm
      have hle_lim : κ₀ * F.gQuad y T_star v ≤ F.hQuad y T_star v := by
        have hcont_diff : ContinuousAt (fun t : ℝ => F.hQuad y t v - κ₀ * F.gQuad y t v) T_star :=
          hcont_h.sub (continuousAt_const.mul hcont_g)
        have hseq_lim : Tendsto (fun k : ℕ => T_star - T_star / ((k : ℝ) + 2)) atTop (𝓝 T_star) := by
          have h0 : Tendsto (fun k : ℕ => T_star / ((k : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub h0
        have hge : ∀ k : ℕ, 0 ≤ F.hQuad y (T_star - T_star / ((k : ℝ) + 2)) v -
            κ₀ * F.gQuad y (T_star - T_star / ((k : ℝ) + 2)) v := fun k => by
          have hden : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have hmem : T_star - T_star / ((k : ℝ) + 2) ∈ Set.Ico 0 T_star := by
            refine ⟨?_, by linarith [div_pos hT_star_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2)]⟩
            have hdiv : T_star / ((k : ℝ) + 2) ≤ T_star :=
              div_le_self hT_star_pos.le (by linarith)
            linarith
          linarith [hκ₀_bd _ hmem y v]
        have hlim := ge_of_tendsto (hcont_diff.tendsto.comp hseq_lim) (Filter.Eventually.of_forall hge)
        linarith
      exact lt_of_lt_of_le (mul_pos hκ₀_pos (F.hg_pos y T_star htU v hv)) hle_lim
    -- By openness of strict convexity at `T_star`, no point of `Bad` lies in `[0, T_star + δ₁)` — contradiction!
    obtain ⟨δ₁, hδ₁_pos, hconv_T_star_nbhd⟩ :=
      isOpen_strictlyConvex_times hn F (F.hIco ⟨hT_star_pos.le, hT_star_lt⟩) hconv_T_star
    have hge_plus : T_star + δ₁ ≤ T_star := by
      refine le_csInf hBad_ne fun t ht => ?_
      by_contra hlt
      push Not at hlt
      obtain ⟨y, v, hv_ne, hv_le⟩ := ht.2
      by_cases ht_lt : t < T_star
      · linarith [hpref_conv t ⟨ht.1.1, ht_lt⟩ y v hv_ne]
      · have hpos := (hconv_T_star_nbhd t ⟨by linarith [not_lt.mp ht_lt], hlt⟩).2 y v hv_ne
        linarith
    linarith
  exact ⟨hall_conv, hunif_on_prefix F.hT le_rfl hall_conv⟩

end PolarDuality

end ConvexityPreservation

end HarnackSphere

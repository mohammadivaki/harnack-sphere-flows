import HarnackSphere.Commutators

/-!
# Global Space-Form Curvature Flows and Coordinate-Chart Extraction

This file defines a global smooth, strictly convex hypersurface flow `SpaceFormFlow I M gN c n`
on a compact boundaryless smooth manifold `M^n` immersed in a Riemannian space form `(N^{n+1}, gN)`
of constant sectional curvature `c`, satisfying the normal-parametrization evolution equation
`∂_t x = -F ν` (BIS1, Eq. (1.1)).

## Main contents

1. **Basis-independence theorems**: `bilinVal_congr_basis`, `trace_mix_congr_basis`,
   `trFdot_congr_basis`, and `quadForm_inv_congr_basis`, showing that `F`, `H`, `tr(Ḟ)`, and
   `θ = b^{ij} ∇_i F ∇_j F` are independent of the choice of tangent basis.
2. **Global flow structure `SpaceFormFlow`**: smooth immersion `x : M × ℝ → N` and unit normal
   `ν` on `M × U` (for an open interval/set `U ⊇ [0, T)`), together with intrinsic global
   quantities `F_speed`, `H_mean`, `trFdot_val`, `dtF`, `thetaVal`, `Q_harnack`, `chi1`, `chi2`,
   and `chi3`.
3. **Chart extraction `chartFlowAt`**: around any `y₀ : M`, pulls back the global flow along
   `extChartAt I y₀` to produce a `ChartFlow n gN c` agreeing identically with every global
   quantity on its open domain `Ω`, plus smoothness/continuity of global quantities and local
   extremum transfer for the parabolic maximum principle.
-/

open scoped Manifold Topology ContDiff BigOperators Matrix Matrix.Norms.Operator
open Set Filter Function Bundle CovariantDerivative FiberBundle VectorField
open TauCeti TauCeti.Manifold
open HarnackFlows HarnackFlows.OperatorCurvatureFn

attribute [local instance high] Matrix.linftyOpTopologicalSpace

namespace HarnackSphere

/-! ## 1. Basis-Independence Identities -/

section BasisIndependence

variable {n : ℕ}

lemma matSym_conj (P H : Matrix (Fin n) (Fin n) ℝ) :
    matSym (Pᵀ * H * P) = Pᵀ * matSym H * P := by
  ext i j
  simp only [matSym, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

lemma inv_conj_transpose {P g : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsUnit P.det) (hg : IsUnit g.det) :
    (Pᵀ * g * P)⁻¹ = P⁻¹ * g⁻¹ * (Pᵀ)⁻¹ := by
  have hPT : IsUnit (Pᵀ).det := by simpa [Matrix.det_transpose] using hP
  have hprod : (Pᵀ * g * P) * (P⁻¹ * g⁻¹ * (Pᵀ)⁻¹) = 1 := by
    calc (Pᵀ * g * P) * (P⁻¹ * g⁻¹ * (Pᵀ)⁻¹)
        = Pᵀ * g * (P * P⁻¹) * g⁻¹ * (Pᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Pᵀ * (g * g⁻¹) * (Pᵀ)⁻¹ := by
          rw [Matrix.mul_nonsing_inv P hP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Pᵀ * (Pᵀ)⁻¹ := by rw [Matrix.mul_nonsing_inv g hg, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv Pᵀ hPT
  exact Matrix.inv_eq_right_inv hprod

lemma weingarten_conj_basis {P g h : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsUnit P.det) (hg : IsUnit g.det) :
    (Pᵀ * g * P)⁻¹ * (Pᵀ * h * P) = P⁻¹ * (g⁻¹ * h) * P := by
  have hPT : IsUnit (Pᵀ).det := by simpa [Matrix.det_transpose] using hP
  rw [inv_conj_transpose hP hg]
  calc P⁻¹ * g⁻¹ * (Pᵀ)⁻¹ * (Pᵀ * h * P)
      = P⁻¹ * g⁻¹ * ((Pᵀ)⁻¹ * Pᵀ) * h * P := by simp only [Matrix.mul_assoc]
    _ = P⁻¹ * (g⁻¹ * h) * P := by
        rw [Matrix.nonsing_inv_mul Pᵀ hPT, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Basis-independence of `F.bilinVal g h = F(g⁻¹ matSym h)`. -/
theorem bilinVal_congr_basis (F : OperatorCurvatureFn n (posCone n))
    {P g h : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P.det) (hg : IsUnit g.det) :
    F.bilinVal (Pᵀ * g * P) (Pᵀ * h * P) = F.bilinVal g h := by
  unfold OperatorCurvatureFn.bilinVal
  rw [matSym_conj, weingarten_conj_basis hP hg]
  exact F.val_conj P⁻¹ P (g⁻¹ * matSym h) (Matrix.mul_nonsing_inv P hP) (Matrix.nonsing_inv_mul P hP)

/-- Basis-independence of the mean curvature `H = tr(g⁻¹ h)`. -/
theorem trace_mix_congr_basis {P g h : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsUnit P.det) (hg : IsUnit g.det) :
    ((Pᵀ * g * P)⁻¹ * (Pᵀ * h * P)).trace = (g⁻¹ * h).trace := by
  rw [weingarten_conj_basis hP hg, Matrix.trace_mul_comm _ P, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv P hP, Matrix.one_mul]

/-- Basis-independence of `tr(Ḟ) = tr(g · Fup)`. -/
theorem trFdot_congr_basis (F : OperatorCurvatureFn n (posCone n))
    {P g h : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P.det) (hg : IsUnit g.det) :
    trFdot F (Pᵀ * g * P) (Pᵀ * h * P) = trFdot F g h := by
  have hPT : IsUnit (Pᵀ).det := by simpa [Matrix.det_transpose] using hP
  have hg'_unit : IsUnit (Pᵀ * g * P).det := by
    rw [Matrix.det_mul, Matrix.det_mul]; exact (hPT.mul hg).mul hP
  unfold trFdot Fup
  rw [Matrix.trace_mul_comm (Pᵀ * g * P), Matrix.mul_assoc (F.gradOp _),
    Matrix.nonsing_inv_mul (Pᵀ * g * P) hg'_unit, Matrix.mul_one,
    Matrix.trace_mul_comm g, Matrix.mul_assoc (F.gradOp _),
    Matrix.nonsing_inv_mul g hg, Matrix.mul_one,
    matSym_conj, weingarten_conj_basis hP hg,
    F.gradOp_conj P⁻¹ P (g⁻¹ * matSym h) (Matrix.mul_nonsing_inv P hP) (Matrix.nonsing_inv_mul P hP),
    Matrix.trace_mul_comm _ P, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP, Matrix.one_mul]

/-- Basis-independence of a quadratic form in the inverse bilinear matrix `A⁻¹` applied to a covector `v`. -/
theorem quadForm_inv_congr_basis {P A : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsUnit P.det) (hA : IsUnit A.det) (v : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, (Pᵀ * A * P)⁻¹ i j * (∑ a : Fin n, P a i * v a) *
        (∑ b : Fin n, P b j * v b) =
      ∑ a : Fin n, ∑ b : Fin n, A⁻¹ a b * v a * v b := by
  have hPT : IsUnit (Pᵀ).det := by simpa [Matrix.det_transpose] using hP
  have hdot : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ),
      ∑ i : Fin n, ∑ j : Fin n, M i j * w i * w j = dotProduct w (M.mulVec w) := fun M w => by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hPv : ∀ i : Fin n, ∑ a : Fin n, P a i * v a = Pᵀ.mulVec v i := fun i => by
    simp [Matrix.mulVec, dotProduct]
  simp_rw [hPv]
  rw [hdot, hdot, inv_conj_transpose hP hA]
  calc dotProduct (Pᵀ.mulVec v) ((P⁻¹ * A⁻¹ * (Pᵀ)⁻¹).mulVec (Pᵀ.mulVec v))
      = dotProduct (Pᵀ.mulVec v) (((P⁻¹ * A⁻¹ * (Pᵀ)⁻¹) * Pᵀ).mulVec v) := by
          rw [Matrix.mulVec_mulVec]
    _ = dotProduct (Pᵀ.mulVec v) ((P⁻¹ * A⁻¹).mulVec v) := by
          rw [Matrix.mul_assoc (P⁻¹ * A⁻¹), Matrix.nonsing_inv_mul Pᵀ hPT, Matrix.mul_one]
    _ = dotProduct (Matrix.vecMul v P) ((P⁻¹ * A⁻¹).mulVec v) := by
          rw [Matrix.mulVec_transpose]
    _ = dotProduct v (P.mulVec ((P⁻¹ * A⁻¹).mulVec v)) := (Matrix.dotProduct_mulVec v P _).symm
    _ = dotProduct v ((P * (P⁻¹ * A⁻¹)).mulVec v) := by rw [Matrix.mulVec_mulVec]
    _ = dotProduct v (A⁻¹.mulVec v) := by
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP, Matrix.one_mul]

/-- A symmetric matrix `A` with strictly positive quadratic form `vᵀ A v > 0` for all `v ≠ 0` is `PosDef`. -/
lemma posDef_of_symm_quad_pos {A : Matrix (Fin n) (Fin n) ℝ} (hAsym : Aᵀ = A)
    (hpos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (A.mulVec v)) : A.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hAsym, fun v hv => ?_⟩
  simpa [star_trivial] using hpos v hv

/-- Invertibility of a matrix whose quadratic form `vᵀ A v > 0` for all `v ≠ 0` (even without symmetry). -/
lemma isUnit_det_of_quad_pos {A : Matrix (Fin n) (Fin n) ℝ}
    (hpos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (A.mulVec v)) : IsUnit A.det := by
  refine isUnit_iff_ne_zero.mpr fun h0 => ?_
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hp := hpos v hv_ne
  rw [hv0, dotProduct_zero] at hp
  exact lt_irrefl 0 hp

end BasisIndependence

/-! ## 2. Global Space-Form Curvature Flow `SpaceFormFlow` -/

section GlobalSpaceFormFlow

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM)
  (M : Type*) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]

/-- A smooth, strictly convex hypersurface flow `∂_t x = -F ν` (BIS1, Eq. (1.1)) on a compact
smooth manifold `M^n` immersed in a Riemannian space form `(N^{n+1}, gN)` of constant sectional
curvature `c`, defined smoothly on `M × U` for an open set `U ⊇ [0, T)`. -/
structure SpaceFormFlow
    (gN : ContMDiffNondegenerateMetric (I := IN) (M := N))
    (c : ℝ) (n : ℕ) where
  dimM : Module.finrank ℝ EM = n
  dimN : Module.finrank ℝ EN = n + 1
  hcurv : HasConstSectCurv gN c
  T : ℝ
  hT : 0 < T
  U : Set ℝ
  hU_open : IsOpen U
  hIco : Set.Ico 0 T ⊆ U
  x : M × ℝ → N
  hx_sm : ∀ p ∈ (Set.univ : Set M) ×ˢ U, ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) IN ∞ x p
  ν : ∀ p : M × ℝ, TangentSpace IN (x p)
  hν_sm : ∀ p ∈ (Set.univ : Set M) ×ˢ U,
    ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) IN.tangent ∞ (fun q => TotalSpace.mk' EN (x q) (ν q)) p
  hν_unit : ∀ y : M, ∀ t ∈ U, gN (x (y, t)) (ν (y, t)) (ν (y, t)) = 1
  hν_orth : ∀ y : M, ∀ t ∈ U, ∀ v : TangentSpace I y,
    gN (x (y, t)) (ν (y, t)) (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN x (y, t) (v, (0 : ℝ))) = 0
  hg_pos : ∀ y : M, ∀ t ∈ U, ∀ v : TangentSpace I y, v ≠ 0 →
    0 < gN (x (y, t)) (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN x (y, t) (v, (0 : ℝ)))
                      (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN x (y, t) (v, (0 : ℝ)))
  hh_pos : ∀ y : M, ∀ t ∈ U, ∀ v : TangentSpace I y, v ≠ 0 →
    0 < gN (x (y, t)) (gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) x ν (y, t) (v, (0 : ℝ)))
                      (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN x (y, t) (v, (0 : ℝ)))
  F : OperatorCurvatureFn n (posCone n)
  hflow : ∀ y : M, ∀ t ∈ U,
    mfderiv (I.prod 𝓘(ℝ, ℝ)) IN x (y, t) ((0 : TangentSpace I y), (1 : ℝ)) =
      (-(F.bilinVal
        (Matrix.of fun i j =>
          gN (x (y, t))
            (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN x (y, t) ((Module.finBasisOfFinrankEq ℝ EM dimM i : TangentSpace I y), (0 : ℝ)))
            (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN x (y, t) ((Module.finBasisOfFinrankEq ℝ EM dimM j : TangentSpace I y), (0 : ℝ))))
        (Matrix.of fun i j =>
          gN (x (y, t))
            (gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) x ν (y, t)
              ((Module.finBasisOfFinrankEq ℝ EM dimM i : TangentSpace I y), (0 : ℝ)))
            (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN x (y, t) ((Module.finBasisOfFinrankEq ℝ EM dimM j : TangentSpace I y), (0 : ℝ)))))) •
        ν (y, t)

namespace SpaceFormFlow

variable {I M} {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)} {c : ℝ} {n : ℕ}
  (S : SpaceFormFlow I M gN c n)

/-- Canonical reference basis of `EM = TangentSpace I y`. -/
noncomputable def stdBasis : Module.Basis (Fin n) ℝ EM :=
  Module.finBasisOfFinrankEq ℝ EM S.dimM

/-- Induced metric matrix `g_{ij}` at `(y, t)` in an arbitrary basis `e` of `TangentSpace I y`. -/
noncomputable def gMatAt (y : M) (t : ℝ) (e : Module.Basis (Fin n) ℝ (TangentSpace I y)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    gN (S.x (y, t))
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t) (e i, (0 : ℝ)))
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t) (e j, (0 : ℝ)))

/-- Second fundamental form matrix `h_{ij}` at `(y, t)` in an arbitrary basis `e` of `TangentSpace I y`. -/
noncomputable def hMatAt (y : M) (t : ℝ) (e : Module.Basis (Fin n) ℝ (TangentSpace I y)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    gN (S.x (y, t))
      (gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) S.x S.ν (y, t) (e i, (0 : ℝ)))
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t) (e j, (0 : ℝ)))

/-- Intrinsic speed `F(y, t)` of the flow. -/
noncomputable def F_speed (y : M) (t : ℝ) : ℝ :=
  S.F.bilinVal (S.gMatAt y t S.stdBasis) (S.hMatAt y t S.stdBasis)

/-- Intrinsic mean curvature `H(y, t) = g^{ij} h_{ij}`. -/
noncomputable def H_mean (y : M) (t : ℝ) : ℝ :=
  ((S.gMatAt y t S.stdBasis)⁻¹ * S.hMatAt y t S.stdBasis).trace

/-- Intrinsic trace `tr(Ḟ)(y, t) = F^{ij} g_{ij}`. -/
noncomputable def trFdot_val (y : M) (t : ℝ) : ℝ :=
  trFdot S.F (S.gMatAt y t S.stdBasis) (S.hMatAt y t S.stdBasis)

/-- Intrinsic time derivative `∂_t F(y, t)`. -/
noncomputable def dtF (y : M) (t : ℝ) : ℝ :=
  deriv (fun s : ℝ => S.F_speed y s) t

/-- Spatial differential `d_y F(v)` of `F_speed` along a tangent vector `v : TangentSpace I y`. -/
noncomputable def dFAt (y : M) (t : ℝ) (v : TangentSpace I y) : ℝ :=
  mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun p : M × ℝ => S.F_speed p.1 p.2) (y, t) (v, (0 : ℝ))

/-- Intrinsic gradient term `θ(y, t) = b^{ij} ∇_i F ∇_j F = h^{-1}(∇F, ∇F)`. -/
noncomputable def thetaVal (y : M) (t : ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    (S.hMatAt y t S.stdBasis)⁻¹ i j * S.dFAt y t (S.stdBasis i) * S.dFAt y t (S.stdBasis j)

/-- Harnack test quantity `χ₁ = t (∂_t F - θ) + δ F` (BIS1, §1 & Proposition 12). -/
noncomputable def chi1 (δ : ℝ) (y : M) (t : ℝ) : ℝ :=
  t * (S.dtF y t - S.thetaVal y t) + δ * S.F_speed y t

/-- Harnack test quantity `χ₂ = t (β - θ) + δ F = χ₁ - c t F tr(Ḟ)` (BIS1, Proposition 9). -/
noncomputable def chi2 (δ : ℝ) (y : M) (t : ℝ) : ℝ :=
  S.chi1 δ y t - c * t * S.F_speed y t * S.trFdot_val y t

/-- Modified Harnack test quantity `χ₃ = χ₂ + c t ζ(F)` (BIS1, Lemma 11 & Theorem 16). -/
noncomputable def chi3 (δ : ℝ) (ζ : ℝ → ℝ) (y : M) (t : ℝ) : ℝ :=
  S.chi2 δ y t + c * t * ζ (S.F_speed y t)

/-- Classical Harnack quantity `Q_δ = ∂_t F - h^{-1}(∇F, ∇F) + (δ / t) F` (BIS1, Theorem 1). -/
noncomputable def Q_harnack (δ : ℝ) (y : M) (t : ℝ) : ℝ :=
  S.dtF y t - S.thetaVal y t + (δ / t) * S.F_speed y t

private lemma clm_pair_sum {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {m : ℕ}
    (L : E × ℝ →L[ℝ] F) (v : Fin m → ℝ) (e : Fin m → E) :
    L (∑ i : Fin m, v i • e i, (0 : ℝ)) = ∑ i : Fin m, v i • L (e i, (0 : ℝ)) := by
  have hpair : ((∑ i : Fin m, v i • e i, (0 : ℝ)) : E × ℝ) = ∑ i : Fin m, v i • (e i, (0 : ℝ)) :=
    Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  rw [hpair, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul L (v i) (e i, (0 : ℝ))

omit [IsManifold I ∞ M] in
lemma Q_harnack_eq_div (δ : ℝ) (y : M) {t : ℝ} (ht : t ≠ 0) :
    S.Q_harnack δ y t = S.chi1 δ y t / t := by
  unfold Q_harnack chi1; field_simp [ht]

omit [IsManifold I ∞ M] in
lemma gMatAt_quad_pos {y : M} {t : ℝ} (ht : t ∈ S.U)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I y)) (v : Fin n → ℝ) (hv : v ≠ 0) :
    0 < dotProduct v ((S.gMatAt y t e).mulVec v) := by
  let w : TangentSpace I y := ∑ i : Fin n, v i • e i
  have hw : w ≠ 0 := by
    intro h0; apply hv; ext i
    have h1 := congrArg (fun z => e.equivFun z i) h0
    simp only [w, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.equivFun_self, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_zero, Pi.zero_apply] at h1
    exact h1
  have hL : mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t) (w, (0 : ℝ)) =
      ∑ i : Fin n, v i • mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t) (e i, (0 : ℝ)) :=
    clm_pair_sum (E := EM) (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t)) v (fun i => e i)
  have hpos := S.hg_pos y t ht w hw
  have hval : dotProduct v ((S.gMatAt y t e).mulVec v) =
      gN (S.x (y, t)) (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t) (w, (0 : ℝ)))
                      (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t) (w, (0 : ℝ))) := by
    rw [hL]
    simp only [map_sum, map_smul, clm_sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      dotProduct, Matrix.mulVec, Finset.mul_sum, gMatAt, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith

omit [IsManifold I ∞ M] in
lemma hMatAt_quad_pos {y : M} {t : ℝ} (ht : t ∈ S.U)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I y)) (v : Fin n → ℝ) (hv : v ≠ 0) :
    0 < dotProduct v ((S.hMatAt y t e).mulVec v) := by
  let w : TangentSpace I y := ∑ i : Fin n, v i • e i
  have hw : w ≠ 0 := by
    intro h0; apply hv; ext i
    have h1 := congrArg (fun z => e.equivFun z i) h0
    simp only [w, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.equivFun_self, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_zero, Pi.zero_apply] at h1
    exact h1
  have hLx : mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t) (w, (0 : ℝ)) =
      ∑ i : Fin n, v i • mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t) (e i, (0 : ℝ)) :=
    clm_pair_sum (E := EM) (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t)) v (fun i => e i)
  have hLν : gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) S.x S.ν (y, t) (w, (0 : ℝ)) =
      ∑ i : Fin n, v i • gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) S.x S.ν (y, t) (e i, (0 : ℝ)) :=
    clm_pair_sum (E := EM)
      (gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) S.x S.ν (y, t)) v (fun i => e i)
  have hpos := S.hh_pos y t ht w hw
  have hval : dotProduct v ((S.hMatAt y t e).mulVec v) =
      gN (S.x (y, t))
        (gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) S.x S.ν (y, t) (w, (0 : ℝ)))
        (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t) (w, (0 : ℝ))) := by
    rw [hLν, hLx]
    simp only [map_sum, map_smul, clm_sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      dotProduct, Matrix.mulVec, Finset.mul_sum, hMatAt, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith

omit [IsManifold I ∞ M] in
lemma gMatAt_det_isUnit {y : M} {t : ℝ} (ht : t ∈ S.U)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I y)) :
    IsUnit (S.gMatAt y t e).det :=
  isUnit_det_of_quad_pos (S.gMatAt_quad_pos ht e)

omit [IsManifold I ∞ M] in
lemma hMatAt_det_isUnit {y : M} {t : ℝ} (ht : t ∈ S.U)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I y)) :
    IsUnit (S.hMatAt y t e).det :=
  isUnit_det_of_quad_pos (S.hMatAt_quad_pos ht e)

omit [IsManifold I ∞ M] in
/-- Transition matrix between two bases of `TangentSpace I y`, and its transformation laws on
`gMatAt`, `hMatAt`, and linear covectors. -/
lemma basis_change_matrices (y : M) (t : ℝ)
    (e e' : Module.Basis (Fin n) ℝ (TangentSpace I y)) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ,
      IsUnit P.det ∧
      (∀ i : Fin n, e' i = ∑ a : Fin n, P a i • e a) ∧
      S.gMatAt y t e' = Pᵀ * S.gMatAt y t e * P ∧
      S.hMatAt y t e' = Pᵀ * S.hMatAt y t e * P := by
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a i => e.equivFun (e' i) a
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i a => e'.equivFun (e a) i
  have he' : ∀ i : Fin n, e' i = ∑ a : Fin n, P a i • e a := fun i => (e.sum_equivFun (e' i)).symm
  have he : ∀ a : Fin n, e a = ∑ i : Fin n, Q i a • e' i := fun a => (e'.sum_equivFun (e a)).symm
  have hPQ : P * Q = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.one_apply]
    have h1 := congrArg (fun z => e.equivFun z a) (he b)
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.equivFun_self] at h1
    have hab : (if a = b then (1 : ℝ) else 0) = if b = a then 1 else 0 := by simp only [eq_comm]
    rw [hab, h1]
    refine Finset.sum_congr rfl fun i _ => by
      dsimp only [P, Q, Matrix.of_apply]; ring
  have hP_unit : IsUnit P.det := by
    have hdet : P.det * Q.det = 1 := by rw [← Matrix.det_mul, hPQ, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
  have hLx : ∀ i : Fin n, mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t) (e' i, (0 : ℝ)) =
      ∑ a : Fin n, P a i • mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t) (e a, (0 : ℝ)) := fun i => by
    rw [he' i]
    exact clm_pair_sum (E := EM) (mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (y, t)) (fun a => P a i) (fun a => e a)
  have hLν : ∀ i : Fin n, gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) S.x S.ν (y, t) (e' i, (0 : ℝ)) =
      ∑ a : Fin n, P a i • gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) S.x S.ν (y, t) (e a, (0 : ℝ)) := fun i => by
    rw [he' i]
    exact clm_pair_sum (E := EM)
      (gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) S.x S.ν (y, t)) (fun a => P a i) (fun a => e a)
  have hg_tr : S.gMatAt y t e' = Pᵀ * S.gMatAt y t e * P := by
    ext i j
    simp only [gMatAt, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, hLx]
    simp only [map_sum, map_smul, clm_sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  have hh_tr : S.hMatAt y t e' = Pᵀ * S.hMatAt y t e * P := by
    ext i j
    simp only [hMatAt, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, hLx, hLν]
    simp only [map_sum, map_smul, clm_sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  exact ⟨P, hP_unit, he', hg_tr, hh_tr⟩

omit [IsManifold I ∞ M] in
lemma F_speed_eq_of_basis {y : M} {t : ℝ} (ht : t ∈ S.U)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I y)) :
    S.F_speed y t = S.F.bilinVal (S.gMatAt y t e) (S.hMatAt y t e) := by
  obtain ⟨P, hP, _, hg, hh⟩ := S.basis_change_matrices y t S.stdBasis e
  rw [hg, hh]
  exact (bilinVal_congr_basis S.F hP (S.gMatAt_det_isUnit ht S.stdBasis)).symm

omit [IsManifold I ∞ M] in
lemma H_mean_eq_of_basis {y : M} {t : ℝ} (ht : t ∈ S.U)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I y)) :
    S.H_mean y t = ((S.gMatAt y t e)⁻¹ * S.hMatAt y t e).trace := by
  obtain ⟨P, hP, _, hg, hh⟩ := S.basis_change_matrices y t S.stdBasis e
  rw [hg, hh]
  exact (trace_mix_congr_basis hP (S.gMatAt_det_isUnit ht S.stdBasis)).symm

omit [IsManifold I ∞ M] in
lemma trFdot_val_eq_of_basis {y : M} {t : ℝ} (ht : t ∈ S.U)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I y)) :
    S.trFdot_val y t = trFdot S.F (S.gMatAt y t e) (S.hMatAt y t e) := by
  obtain ⟨P, hP, _, hg, hh⟩ := S.basis_change_matrices y t S.stdBasis e
  rw [hg, hh]
  exact (trFdot_congr_basis S.F hP (S.gMatAt_det_isUnit ht S.stdBasis)).symm

omit [IsManifold I ∞ M] in
lemma thetaVal_eq_of_basis {y : M} {t : ℝ} (ht : t ∈ S.U)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I y)) :
    S.thetaVal y t =
      ∑ i : Fin n, ∑ j : Fin n,
        (S.hMatAt y t e)⁻¹ i j * S.dFAt y t (e i) * S.dFAt y t (e j) := by
  obtain ⟨P, hP, he, _, hh⟩ := S.basis_change_matrices y t S.stdBasis e
  have hd : ∀ i : Fin n, S.dFAt y t (e i) = ∑ a : Fin n, P a i * S.dFAt y t (S.stdBasis a) := fun i => by
    unfold dFAt
    rw [he i]
    have hsum : mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun p : M × ℝ => S.F_speed p.1 p.2) (y, t)
          (∑ a : Fin n, P a i • S.stdBasis a, (0 : ℝ)) =
        ∑ a : Fin n, P a i • mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
          (fun p : M × ℝ => S.F_speed p.1 p.2) (y, t) (S.stdBasis a, (0 : ℝ)) :=
      clm_pair_sum (E := EM) (F := ℝ)
        (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun p : M × ℝ => S.F_speed p.1 p.2) (y, t))
        (fun a => P a i) (fun a => S.stdBasis a)
    exact hsum
  rw [hh]
  simp_rw [hd]
  exact (quadForm_inv_congr_basis hP (S.hMatAt_det_isUnit ht S.stdBasis)
    (fun a => S.dFAt y t (S.stdBasis a))).symm

/-! ## 3. Local Chart Flow Extraction `chartFlowAt` -/

section ChartExtraction

variable [I.Boundaryless]

/-- Continuous linear equivalence `(Fin n → ℝ) ≃L[ℝ] EM` induced by `S.stdBasis`. -/
noncomputable def coordCLE : (Fin n → ℝ) ≃L[ℝ] EM :=
  S.stdBasis.equivFun.symm.toContinuousLinearEquiv

/-- Chart parametrization `u ↦ (extChartAt I y₀).symm (coordCLE u)` around `y₀ : M`. -/
noncomputable def chartMap (y₀ : M) (u : Fin n → ℝ) : M :=
  (extChartAt I y₀).symm (S.coordCLE u)

/-- Center coordinate `u₀` of `y₀` in `chartMap y₀`. -/
noncomputable def chartOrigin (y₀ : M) : Fin n → ℝ :=
  S.coordCLE.symm (extChartAt I y₀ y₀)

/-- Open spacetime domain `Ω(y₀) = (coordCLE⁻¹ (extChartAt I y₀).target) × U`. -/
noncomputable def chartDomain (y₀ : M) : Set ((Fin n → ℝ) × ℝ) :=
  (S.coordCLE ⁻¹' (extChartAt I y₀).target) ×ˢ S.U

omit [IsManifold I ∞ M] in
lemma isOpen_chartDomain (y₀ : M) : IsOpen (S.chartDomain y₀) :=
  ((isOpen_extChartAt_target y₀).preimage S.coordCLE.continuous).prod S.hU_open

omit [IsManifold I ∞ M] [I.Boundaryless] in
lemma chartMap_origin (y₀ : M) : S.chartMap y₀ (S.chartOrigin y₀) = y₀ := by
  dsimp only [chartMap, chartOrigin]
  rw [ContinuousLinearEquiv.apply_symm_apply, (extChartAt I y₀).left_inv (mem_extChartAt_source y₀)]

omit [IsManifold I ∞ M] [I.Boundaryless] in
lemma origin_mem_chartDomain (y₀ : M) {t₀ : ℝ} (ht₀ : t₀ ∈ S.U) :
    (S.chartOrigin y₀, t₀) ∈ S.chartDomain y₀ := by
  refine ⟨?_, ht₀⟩
  change S.coordCLE (S.coordCLE.symm (extChartAt I y₀ y₀)) ∈ (extChartAt I y₀).target
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact mem_extChartAt_target y₀

lemma contMDiffAt_chartMap (y₀ : M) {u : Fin n → ℝ}
    (hu : S.coordCLE u ∈ (extChartAt I y₀).target) :
    ContMDiffAt 𝓘(ℝ, Fin n → ℝ) I ∞ (S.chartMap y₀) u := by
  have h1 : ContMDiffAt 𝓘(ℝ, EM) I ∞ (extChartAt I y₀).symm (S.coordCLE u) :=
    (contMDiffOn_extChartAt_symm y₀).contMDiffAt (extChartAt_target_mem_nhds' hu)
  have h2 : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, EM) ∞ S.coordCLE u :=
    S.coordCLE.contDiff.contMDiff.contMDiffAt
  exact h1.comp u h2

/-- The spatial differential `mfderiv (chartMap y₀) u : (Fin n → ℝ) →L[ℝ] TangentSpace I (chartMap y₀ u)`
is an invertible continuous linear map for every `u` with `coordCLE u ∈ (extChartAt I y₀).target`. -/
lemma chartMap_mfderiv_bijective (y₀ : M) {u : Fin n → ℝ}
    (hu : S.coordCLE u ∈ (extChartAt I y₀).target) :
    ∃ L_inv : TangentSpace I (S.chartMap y₀ u) →L[ℝ] (Fin n → ℝ),
      L_inv.comp (mfderiv 𝓘(ℝ, Fin n → ℝ) I (S.chartMap y₀) u) = ContinuousLinearMap.id ℝ (Fin n → ℝ) ∧
      (mfderiv 𝓘(ℝ, Fin n → ℝ) I (S.chartMap y₀) u).comp L_inv =
        ContinuousLinearMap.id ℝ (TangentSpace I (S.chartMap y₀ u)) := by
  let y := S.chartMap y₀ u
  have hy_src : y ∈ (extChartAt I y₀).source := (extChartAt I y₀).map_target hu
  have hφ_md : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) I (S.chartMap y₀) u :=
    (S.contMDiffAt_chartMap y₀ hu).mdifferentiableAt (by simp)
  have hψ_md : MDifferentiableAt I 𝓘(ℝ, Fin n → ℝ) (fun z => S.coordCLE.symm (extChartAt I y₀ z)) y := by
    have h1 : ContMDiffAt I 𝓘(ℝ, EM) ∞ (extChartAt I y₀) y :=
      contMDiffAt_extChartAt' (by rwa [← extChartAt_source I y₀])
    exact (S.coordCLE.symm.contDiff.contMDiff.contMDiffAt.comp y h1).mdifferentiableAt (by simp)
  have hu_eq : S.coordCLE.symm (extChartAt I y₀ y) = u := by
    dsimp only [y, chartMap]
    rw [(extChartAt I y₀).right_inv hu, ContinuousLinearEquiv.symm_apply_apply]
  let L_inv : TangentSpace I y →L[ℝ] (Fin n → ℝ) :=
    mfderiv I 𝓘(ℝ, Fin n → ℝ) (fun z => S.coordCLE.symm (extChartAt I y₀ z)) y
  refine ⟨L_inv, ?_, ?_⟩
  · have hev : ((fun z => S.coordCLE.symm (extChartAt I y₀ z)) ∘ S.chartMap y₀) =ᶠ[𝓝 u] id := by
      filter_upwards [(isOpen_extChartAt_target y₀).preimage S.coordCLE.continuous |>.mem_nhds hu]
        with v hv
      dsimp only [Function.comp_apply, chartMap, id_eq]
      rw [(extChartAt I y₀).right_inv hv, ContinuousLinearEquiv.symm_apply_apply]
    have hcomp : HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)
        ((fun z => S.coordCLE.symm (extChartAt I y₀ z)) ∘ S.chartMap y₀) u
        (L_inv.comp (mfderiv 𝓘(ℝ, Fin n → ℝ) I (S.chartMap y₀) u)) :=
      hψ_md.hasMFDerivAt.comp u hφ_md.hasMFDerivAt
    have hid : HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)
        ((fun z => S.coordCLE.symm (extChartAt I y₀ z)) ∘ S.chartMap y₀) u
        (ContinuousLinearMap.id ℝ (Fin n → ℝ)) :=
      (hasMFDerivAt_id (I := 𝓘(ℝ, Fin n → ℝ)) u).congr_of_eventuallyEq hev
    exact hcomp.mfderiv.symm.trans hid.mfderiv
  · have hev : (S.chartMap y₀ ∘ fun z => S.coordCLE.symm (extChartAt I y₀ z)) =ᶠ[𝓝 y] id := by
      filter_upwards [extChartAt_source_mem_nhds' hy_src] with z hz
      dsimp only [Function.comp_apply, chartMap, id_eq]
      rw [ContinuousLinearEquiv.apply_symm_apply, (extChartAt I y₀).left_inv hz]
    have hφ_at : HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) I (S.chartMap y₀)
        (S.coordCLE.symm (extChartAt I y₀ y))
        (mfderiv 𝓘(ℝ, Fin n → ℝ) I (S.chartMap y₀) u) := by
      rw [hu_eq]; exact hφ_md.hasMFDerivAt
    have hcomp : HasMFDerivAt I I
        (S.chartMap y₀ ∘ fun z => S.coordCLE.symm (extChartAt I y₀ z)) y
        ((mfderiv 𝓘(ℝ, Fin n → ℝ) I (S.chartMap y₀) u).comp L_inv) :=
      hφ_at.comp y hψ_md.hasMFDerivAt
    have hid : HasMFDerivAt I I
        (S.chartMap y₀ ∘ fun z => S.coordCLE.symm (extChartAt I y₀ z)) y
        (ContinuousLinearMap.id ℝ (TangentSpace I y)) :=
      (hasMFDerivAt_id (I := I) y).congr_of_eventuallyEq hev
    exact hcomp.mfderiv.symm.trans hid.mfderiv

/-- Coordinate tangent basis `e_i = d(chartMap y₀)_u (e_i)` at `y = chartMap y₀ u`. -/
noncomputable def chartBasis (y₀ : M) {u : Fin n → ℝ}
    (hu : S.coordCLE u ∈ (extChartAt I y₀).target) :
    Module.Basis (Fin n) ℝ (TangentSpace I (S.chartMap y₀ u)) := by
  let L := mfderiv 𝓘(ℝ, Fin n → ℝ) I (S.chartMap y₀) u
  let L_inv := Classical.choose (S.chartMap_mfderiv_bijective y₀ hu)
  have hL := Classical.choose_spec (S.chartMap_mfderiv_bijective y₀ hu)
  let eqv : (Fin n → ℝ) ≃ₗ[ℝ] TangentSpace I (S.chartMap y₀ u) :=
    LinearEquiv.ofLinearMap L.toLinearMap L_inv.toLinearMap
      (LinearMap.ext fun v => congrArg (fun f => f v) hL.2)
      (LinearMap.ext fun (v : Fin n → ℝ) => congrArg (fun f => f v) hL.1)
  exact (Pi.basisFun ℝ (Fin n)).map eqv

lemma chartBasis_apply (y₀ : M) {u : Fin n → ℝ}
    (hu : S.coordCLE u ∈ (extChartAt I y₀).target) (i : Fin n) :
    S.chartBasis y₀ hu i = mfderiv 𝓘(ℝ, Fin n → ℝ) I (S.chartMap y₀) u (Pi.single i 1) := by
  unfold chartBasis
  rw [Module.Basis.map_apply, Pi.basisFun_apply]
  rfl

/-- Spacetime chart pullback map `ψ(u, t) = (chartMap y₀ u, t)`. -/
noncomputable def chartProdMap (y₀ : M) (q : (Fin n → ℝ) × ℝ) : M × ℝ :=
  (S.chartMap y₀ q.1, q.2)

lemma contMDiffAt_chartProdMap (y₀ : M) {q : (Fin n → ℝ) × ℝ} (hq : q ∈ S.chartDomain y₀) :
    ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (S.chartProdMap y₀) q :=
  ((S.contMDiffAt_chartMap y₀ hq.1).comp q
    (contDiffAt_fst.contMDiffAt)).prodMk (contDiffAt_snd.contMDiffAt)

lemma mfderiv_chartProdMap_apply (y₀ : M) {q : (Fin n → ℝ) × ℝ} (hq : q ∈ S.chartDomain y₀)
    (v : (Fin n → ℝ) × ℝ) :
    mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) (I.prod 𝓘(ℝ, ℝ)) (S.chartProdMap y₀) q v =
      (mfderiv 𝓘(ℝ, Fin n → ℝ) I (S.chartMap y₀) q.1 v.1, v.2) := by
  unfold chartProdMap
  have hfst : HasMFDerivAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) 𝓘(ℝ, Fin n → ℝ) Prod.fst q
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := Fin n → ℝ) (F := ℝ) (p := q)).hasMFDerivAt
  have hsnd : HasMFDerivAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) 𝓘(ℝ, ℝ) Prod.snd q
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ) :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := Fin n → ℝ) (F := ℝ) (p := q)).hasMFDerivAt
  have h1 := ((S.contMDiffAt_chartMap y₀ hq.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp q hfst
  have hp := h1.prodMk hsnd
  exact congrArg (fun L => L v) hp.mfderiv

/-- Pull back a global `SpaceFormFlow` around `y₀ : M` to a `ChartFlow n gN c` on `chartDomain y₀`. -/
noncomputable def chartFlowAt (y₀ : M) : ChartFlow n gN c where
  codim := S.dimN
  hcurv := S.hcurv
  Ω := S.chartDomain y₀
  isOpen_Ω := S.isOpen_chartDomain y₀
  x := S.x ∘ S.chartProdMap y₀
  hx_sm := fun q hq =>
    (S.hx_sm (S.chartProdMap y₀ q) ⟨trivial, hq.2⟩).comp q (S.contMDiffAt_chartProdMap y₀ hq)
  ν := fun q => S.ν (S.chartProdMap y₀ q)
  hν_sm := fun q hq =>
    (S.hν_sm (S.chartProdMap y₀ q) ⟨trivial, hq.2⟩).comp q (S.contMDiffAt_chartProdMap y₀ hq)
  hν_unit := fun q hq => S.hν_unit (S.chartMap y₀ q.1) q.2 hq.2
  hν_orth := fun q hq i => by
    have hx_md := (S.hx_sm (S.chartProdMap y₀ q) ⟨trivial, hq.2⟩).mdifferentiableAt (by simp)
    have hψ_md := (S.contMDiffAt_chartProdMap y₀ hq).mdifferentiableAt (by simp)
    have hd : mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN (S.x ∘ S.chartProdMap y₀) q (dirS i) =
        mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (S.chartProdMap y₀ q)
          (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) (I.prod 𝓘(ℝ, ℝ)) (S.chartProdMap y₀) q (dirS i)) :=
      congrArg (fun L => L (dirS i)) (mfderiv_comp q hx_md hψ_md)
    rw [hd, S.mfderiv_chartProdMap_apply y₀ hq (dirS i)]
    exact S.hν_orth (S.chartMap y₀ q.1) q.2 hq.2 _
  hg_pos := fun q hq v hv => by
    have hx_md := (S.hx_sm (S.chartProdMap y₀ q) ⟨trivial, hq.2⟩).mdifferentiableAt (by simp)
    have hψ_md := (S.contMDiffAt_chartProdMap y₀ hq).mdifferentiableAt (by simp)
    have hd : mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN (S.x ∘ S.chartProdMap y₀) q (v, 0) =
        mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (S.chartProdMap y₀ q)
          (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) (I.prod 𝓘(ℝ, ℝ)) (S.chartProdMap y₀) q (v, 0)) :=
      congrArg (fun L => L (v, 0)) (mfderiv_comp q hx_md hψ_md)
    rw [hd, S.mfderiv_chartProdMap_apply y₀ hq (v, 0)]
    obtain ⟨L_inv, hleft, _⟩ := S.chartMap_mfderiv_bijective y₀ hq.1
    have hne : mfderiv 𝓘(ℝ, Fin n → ℝ) I (S.chartMap y₀) q.1 v ≠ 0 := by
      intro h0; apply hv
      have h1 := congrArg (fun f => f v) hleft
      change L_inv (mfderiv 𝓘(ℝ, Fin n → ℝ) I (S.chartMap y₀) q.1 v) = v at h1
      rw [h0, map_zero] at h1
      exact h1.symm
    exact S.hg_pos (S.chartMap y₀ q.1) q.2 hq.2 _ hne
  hh_pos := fun q hq v hv => by
    have hx_md := (S.hx_sm (S.chartProdMap y₀ q) ⟨trivial, hq.2⟩).mdifferentiableAt (by simp)
    have hψ_md := (S.contMDiffAt_chartProdMap y₀ hq).mdifferentiableAt (by simp)
    have hν_md := (S.hν_sm (S.chartProdMap y₀ q) ⟨trivial, hq.2⟩).mdifferentiableAt (by simp)
    have hsec_md := mdifferentiableAt_sectionCoord (F := EN) S.x S.ν
      hν_md (mem_baseSet_trivializationAt EN (TangentSpace IN) (S.x (S.chartProdMap y₀ q)))
    have hdx : mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN (S.x ∘ S.chartProdMap y₀) q (v, 0) =
        mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (S.chartProdMap y₀ q)
          (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) (I.prod 𝓘(ℝ, ℝ)) (S.chartProdMap y₀) q (v, 0)) :=
      congrArg (fun L => L (v, 0)) (mfderiv_comp q hx_md hψ_md)
    have hdν : gN.leviCivitaConnection.alongMap 𝓘(ℝ, (Fin n → ℝ) × ℝ) (S.x ∘ S.chartProdMap y₀)
          (fun p => S.ν (S.chartProdMap y₀ p)) q (v, 0) =
        gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) S.x S.ν (S.chartProdMap y₀ q)
          (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) (I.prod 𝓘(ℝ, ℝ)) (S.chartProdMap y₀) q (v, 0)) :=
      congrArg (fun L => L (v, 0))
        (gN.leviCivitaConnection.alongMap_comp S.x S.ν hψ_md hx_md hsec_md)
    rw [hdx, hdν, S.mfderiv_chartProdMap_apply y₀ hq (v, 0)]
    obtain ⟨L_inv, hleft, _⟩ := S.chartMap_mfderiv_bijective y₀ hq.1
    have hne : mfderiv 𝓘(ℝ, Fin n → ℝ) I (S.chartMap y₀) q.1 v ≠ 0 := by
      intro h0; apply hv
      have h1 := congrArg (fun f => f v) hleft
      change L_inv (mfderiv 𝓘(ℝ, Fin n → ℝ) I (S.chartMap y₀) q.1 v) = v at h1
      rw [h0, map_zero] at h1
      exact h1.symm
    exact S.hh_pos (S.chartMap y₀ q.1) q.2 hq.2 _ hne
  F := S.F
  hflow := fun q hq => by
    have hx_md := (S.hx_sm (S.chartProdMap y₀ q) ⟨trivial, hq.2⟩).mdifferentiableAt (by simp)
    have hψ_md := (S.contMDiffAt_chartProdMap y₀ hq).mdifferentiableAt (by simp)
    have hν_md := (S.hν_sm (S.chartProdMap y₀ q) ⟨trivial, hq.2⟩).mdifferentiableAt (by simp)
    have hsec_md := mdifferentiableAt_sectionCoord (F := EN) S.x S.ν
      hν_md (mem_baseSet_trivializationAt EN (TangentSpace IN) (S.x (S.chartProdMap y₀ q)))
    have hdx : ∀ w : (Fin n → ℝ) × ℝ,
        mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN (S.x ∘ S.chartProdMap y₀) q w =
        mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (S.chartProdMap y₀ q)
          (mfderiv 𝓘(ℝ, Fin n → ℝ) I (S.chartMap y₀) q.1 w.1, w.2) := fun w => by
      have h := congrArg (fun L => L w) (mfderiv_comp q hx_md hψ_md)
      change _ = mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (S.chartProdMap y₀ q)
        (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) (I.prod 𝓘(ℝ, ℝ)) (S.chartProdMap y₀) q w) at h
      rw [S.mfderiv_chartProdMap_apply y₀ hq w] at h
      exact h
    have hdν : ∀ w : (Fin n → ℝ) × ℝ,
        gN.leviCivitaConnection.alongMap 𝓘(ℝ, (Fin n → ℝ) × ℝ) (S.x ∘ S.chartProdMap y₀)
          (fun p => S.ν (S.chartProdMap y₀ p)) q w =
        gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) S.x S.ν (S.chartProdMap y₀ q)
          (mfderiv 𝓘(ℝ, Fin n → ℝ) I (S.chartMap y₀) q.1 w.1, w.2) := fun w => by
      have h := congrArg (fun L => L w)
        (gN.leviCivitaConnection.alongMap_comp S.x S.ν hψ_md hx_md hsec_md)
      change _ = gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) S.x S.ν (S.chartProdMap y₀ q)
        (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) (I.prod 𝓘(ℝ, ℝ)) (S.chartProdMap y₀) q w) at h
      rw [S.mfderiv_chartProdMap_apply y₀ hq w] at h
      exact h
    have hg_eq : Matrix.of (fun i j =>
          gN ((S.x ∘ S.chartProdMap y₀) q)
            (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN (S.x ∘ S.chartProdMap y₀) q (dirS i))
            (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN (S.x ∘ S.chartProdMap y₀) q (dirS j))) =
        S.gMatAt (S.chartMap y₀ q.1) q.2 (S.chartBasis y₀ hq.1) := by
      ext i j
      simp only [Function.comp_apply, gMatAt, Matrix.of_apply, S.chartBasis_apply y₀ hq.1, hdx]
      rfl
    have hh_eq : Matrix.of (fun i j =>
          gN ((S.x ∘ S.chartProdMap y₀) q)
            (gN.leviCivitaConnection.alongMap 𝓘(ℝ, (Fin n → ℝ) × ℝ) (S.x ∘ S.chartProdMap y₀)
              (fun p => S.ν (S.chartProdMap y₀ p)) q (dirS i))
            (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN (S.x ∘ S.chartProdMap y₀) q (dirS j))) =
        S.hMatAt (S.chartMap y₀ q.1) q.2 (S.chartBasis y₀ hq.1) := by
      ext i j
      simp only [Function.comp_apply, hMatAt, Matrix.of_apply, S.chartBasis_apply y₀ hq.1, hdx, hdν]
      rfl
    rw [hg_eq, hh_eq, ← S.F_speed_eq_of_basis hq.2 (S.chartBasis y₀ hq.1), hdx (dirT n)]
    have hzero : mfderiv 𝓘(ℝ, Fin n → ℝ) I (S.chartMap y₀) q.1 (0 : Fin n → ℝ) = (0 : TangentSpace I (S.chartMap y₀ q.1)) :=
      map_zero _
    change mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (S.chartMap y₀ q.1, q.2)
      (mfderiv 𝓘(ℝ, Fin n → ℝ) I (S.chartMap y₀) q.1 (0 : Fin n → ℝ), (1 : ℝ)) = _
    rw [hzero]
    exact S.hflow (S.chartMap y₀ q.1) q.2 hq.2

/-! ### Agreement of `chartFlowAt` with Global Intrinsic Quantities -/

lemma chartFlowAt_gMat (y₀ : M) {q : (Fin n → ℝ) × ℝ} (hq : q ∈ S.chartDomain y₀) :
    (S.chartFlowAt y₀).gMat q = S.gMatAt (S.chartMap y₀ q.1) q.2 (S.chartBasis y₀ hq.1) := by
  have hx_md := (S.hx_sm (S.chartProdMap y₀ q) ⟨trivial, hq.2⟩).mdifferentiableAt (by simp)
  have hψ_md := (S.contMDiffAt_chartProdMap y₀ hq).mdifferentiableAt (by simp)
  have hdx : ∀ i : Fin n,
      mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN (S.x ∘ S.chartProdMap y₀) q (dirS i) =
      mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (S.chartProdMap y₀ q)
        (mfderiv 𝓘(ℝ, Fin n → ℝ) I (S.chartMap y₀) q.1 (Pi.single i 1), (0 : ℝ)) := fun i => by
    have h := congrArg (fun L => L (dirS i)) (mfderiv_comp q hx_md hψ_md)
    exact h.trans (congrArg _ (S.mfderiv_chartProdMap_apply y₀ hq (dirS i)))
  ext i j
  change gN (S.x (S.chartProdMap y₀ q))
    (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN (S.x ∘ S.chartProdMap y₀) q (dirS i))
    (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN (S.x ∘ S.chartProdMap y₀) q (dirS j)) =
    S.gMatAt (S.chartMap y₀ q.1) q.2 (S.chartBasis y₀ hq.1) i j
  rw [hdx i, hdx j]
  simp only [gMatAt, Matrix.of_apply, S.chartBasis_apply y₀ hq.1]
  rfl

lemma chartFlowAt_hMat (y₀ : M) {q : (Fin n → ℝ) × ℝ} (hq : q ∈ S.chartDomain y₀) :
    (S.chartFlowAt y₀).hMat q = S.hMatAt (S.chartMap y₀ q.1) q.2 (S.chartBasis y₀ hq.1) := by
  have hx_md := (S.hx_sm (S.chartProdMap y₀ q) ⟨trivial, hq.2⟩).mdifferentiableAt (by simp)
  have hψ_md := (S.contMDiffAt_chartProdMap y₀ hq).mdifferentiableAt (by simp)
  have hν_md := (S.hν_sm (S.chartProdMap y₀ q) ⟨trivial, hq.2⟩).mdifferentiableAt (by simp)
  have hsec_md := mdifferentiableAt_sectionCoord (F := EN) S.x S.ν
    hν_md (mem_baseSet_trivializationAt EN (TangentSpace IN) (S.x (S.chartProdMap y₀ q)))
  have hdx : ∀ j : Fin n,
      mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN (S.x ∘ S.chartProdMap y₀) q (dirS j) =
      mfderiv (I.prod 𝓘(ℝ, ℝ)) IN S.x (S.chartProdMap y₀ q)
        (mfderiv 𝓘(ℝ, Fin n → ℝ) I (S.chartMap y₀) q.1 (Pi.single j 1), (0 : ℝ)) := fun j => by
    have h := congrArg (fun L => L (dirS j)) (mfderiv_comp q hx_md hψ_md)
    exact h.trans (congrArg _ (S.mfderiv_chartProdMap_apply y₀ hq (dirS j)))
  have hdν : ∀ i : Fin n,
      gN.leviCivitaConnection.alongMap 𝓘(ℝ, (Fin n → ℝ) × ℝ) (S.x ∘ S.chartProdMap y₀)
        (fun p => S.ν (S.chartProdMap y₀ p)) q (dirS i) =
      gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) S.x S.ν (S.chartProdMap y₀ q)
        (mfderiv 𝓘(ℝ, Fin n → ℝ) I (S.chartMap y₀) q.1 (Pi.single i 1), (0 : ℝ)) := fun i => by
    have h := congrArg (fun L => L (dirS i))
      (gN.leviCivitaConnection.alongMap_comp S.x S.ν hψ_md hx_md hsec_md)
    change _ = gN.leviCivitaConnection.alongMap (I.prod 𝓘(ℝ, ℝ)) S.x S.ν (S.chartProdMap y₀ q)
      (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) (I.prod 𝓘(ℝ, ℝ)) (S.chartProdMap y₀) q (dirS i)) at h
    rw [S.mfderiv_chartProdMap_apply y₀ hq (dirS i)] at h
    exact h
  ext i j
  change gN (S.x (S.chartProdMap y₀ q))
    (gN.leviCivitaConnection.alongMap 𝓘(ℝ, (Fin n → ℝ) × ℝ) (S.x ∘ S.chartProdMap y₀)
      (fun p => S.ν (S.chartProdMap y₀ p)) q (dirS i))
    (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN (S.x ∘ S.chartProdMap y₀) q (dirS j)) =
    S.hMatAt (S.chartMap y₀ q.1) q.2 (S.chartBasis y₀ hq.1) i j
  rw [hdν i, hdx j]
  simp only [hMatAt, Matrix.of_apply, S.chartBasis_apply y₀ hq.1]
  rfl

lemma chartFlowAt_Fval (y₀ : M) {q : (Fin n → ℝ) × ℝ} (hq : q ∈ S.chartDomain y₀) :
    (S.chartFlowAt y₀).Fval q = S.F_speed (S.chartMap y₀ q.1) q.2 := by
  unfold ChartFlow.Fval
  rw [S.chartFlowAt_gMat y₀ hq, S.chartFlowAt_hMat y₀ hq]
  exact (S.F_speed_eq_of_basis hq.2 (S.chartBasis y₀ hq.1)).symm

lemma chartFlowAt_Hval (y₀ : M) {q : (Fin n → ℝ) × ℝ} (hq : q ∈ S.chartDomain y₀) :
    (S.chartFlowAt y₀).Hval q = S.H_mean (S.chartMap y₀ q.1) q.2 := by
  unfold ChartFlow.Hval ChartFlow.hMix ChartFlow.ginv
  rw [S.chartFlowAt_gMat y₀ hq, S.chartFlowAt_hMat y₀ hq]
  exact (S.H_mean_eq_of_basis hq.2 (S.chartBasis y₀ hq.1)).symm

lemma chartFlowAt_trF (y₀ : M) {q : (Fin n → ℝ) × ℝ} (hq : q ∈ S.chartDomain y₀) :
    (S.chartFlowAt y₀).trF q = S.trFdot_val (S.chartMap y₀ q.1) q.2 := by
  unfold ChartFlow.trF
  rw [S.chartFlowAt_gMat y₀ hq, S.chartFlowAt_hMat y₀ hq]
  exact (S.trFdot_val_eq_of_basis hq.2 (S.chartBasis y₀ hq.1)).symm

lemma chartFlowAt_pt_Fval (y₀ : M) {q : (Fin n → ℝ) × ℝ} (hq : q ∈ S.chartDomain y₀) :
    pt (S.chartFlowAt y₀).Fval q = S.dtF (S.chartMap y₀ q.1) q.2 := by
  have hF_diff : DifferentiableAt ℝ (S.chartFlowAt y₀).Fval q :=
    ((S.chartFlowAt y₀).contDiffAt_Fval hq).differentiableAt (by simp)
  rw [pt_eq_deriv_t hF_diff]
  unfold dtF
  have hev : (fun s : ℝ => (S.chartFlowAt y₀).Fval (q.1, s)) =ᶠ[𝓝 q.2]
      fun s : ℝ => S.F_speed (S.chartMap y₀ q.1) s := by
    filter_upwards [S.hU_open.mem_nhds hq.2] with s hs
    exact S.chartFlowAt_Fval y₀ ⟨hq.1, hs⟩
  exact hev.deriv_eq

/-- Smoothness of `F_speed` on `M × U`. -/
lemma contMDiffAt_F_speed {y : M} {t : ℝ} (ht : t ∈ S.U) :
    ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : M × ℝ => S.F_speed p.1 p.2) (y, t) := by
  let C := S.chartFlowAt y
  let invMap : M × ℝ → (Fin n → ℝ) × ℝ := fun p => (S.coordCLE.symm (extChartAt I y p.1), p.2)
  have hinv_sm : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin n → ℝ) × ℝ) ∞ invMap (y, t) := by
    have h1 : ContMDiffAt I 𝓘(ℝ, Fin n → ℝ) ∞ (fun z => S.coordCLE.symm (extChartAt I y z)) y :=
      S.coordCLE.symm.contDiff.contMDiff.contMDiffAt.comp y (contMDiffAt_extChartAt (I := I) (x := y))
    exact (h1.comp (y, t) contMDiffAt_fst).prodMk_space contMDiffAt_snd
  have hC_sm : ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) 𝓘(ℝ, ℝ) ∞ C.Fval (invMap (y, t)) :=
    (C.contDiffAt_Fval (S.origin_mem_chartDomain y ht)).contMDiffAt
  have hev : (fun p : M × ℝ => S.F_speed p.1 p.2) =ᶠ[𝓝 (y, t)] C.Fval ∘ invMap := by
    have hmem_nhds : (extChartAt I y).source ×ˢ S.U ∈ 𝓝 (y, t) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (extChartAt_source_mem_nhds (I := I) y) (S.hU_open.mem_nhds ht)
    filter_upwards [hmem_nhds] with p hp
    have hmem : invMap p ∈ S.chartDomain y := by
      refine ⟨?_, hp.2⟩
      change S.coordCLE (S.coordCLE.symm (extChartAt I y p.1)) ∈ (extChartAt I y).target
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact (extChartAt I y).map_source hp.1
    have hφ : S.chartMap y (invMap p).1 = p.1 := by
      dsimp only [chartMap, invMap]
      rw [ContinuousLinearEquiv.apply_symm_apply, (extChartAt I y).left_inv hp.1]
    simp only [Function.comp_apply, C]
    rw [S.chartFlowAt_Fval y hmem, hφ]
  exact (hC_sm.comp (y, t) hinv_sm).congr_of_eventuallyEq hev

set_option backward.isDefEq.respectTransparency false in
lemma chartFlowAt_cov1_Fval (y₀ : M) {q : (Fin n → ℝ) × ℝ} (hq : q ∈ S.chartDomain y₀) (i : Fin n) :
    (S.chartFlowAt y₀).cov1 (S.chartFlowAt y₀).Fval q i =
      S.dFAt (S.chartMap y₀ q.1) q.2 (S.chartBasis y₀ hq.1 i) := by
  have hev : (S.chartFlowAt y₀).Fval =ᶠ[𝓝 q]
      (fun p : M × ℝ => S.F_speed p.1 p.2) ∘ S.chartProdMap y₀ := by
    filter_upwards [(S.isOpen_chartDomain y₀).mem_nhds hq] with p hp
    exact S.chartFlowAt_Fval y₀ hp
  unfold ChartFlow.cov1 pd dFAt
  rw [hev.fderiv_eq (𝕜 := ℝ)]
  have hF_md := (S.contMDiffAt_F_speed (y := S.chartMap y₀ q.1) hq.2).mdifferentiableAt (by simp)
  have hψ_md := (S.contMDiffAt_chartProdMap y₀ hq).mdifferentiableAt (by simp)
  let L : ((Fin n → ℝ) × ℝ) →L[ℝ] ℝ :=
    (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun p : M × ℝ => S.F_speed p.1 p.2) (S.chartProdMap y₀ q)).comp
      (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) (I.prod 𝓘(ℝ, ℝ)) (S.chartProdMap y₀) q)
  have hfd : HasFDerivAt ((fun p : M × ℝ => S.F_speed p.1 p.2) ∘ S.chartProdMap y₀) L q :=
    (hF_md.hasMFDerivAt.comp q hψ_md.hasMFDerivAt).hasFDerivAt
  rw [hfd.fderiv]
  change mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun p : M × ℝ => S.F_speed p.1 p.2) (S.chartProdMap y₀ q)
    (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) (I.prod 𝓘(ℝ, ℝ)) (S.chartProdMap y₀) q (dirS i)) = _
  rw [S.mfderiv_chartProdMap_apply y₀ hq (dirS i), S.chartBasis_apply y₀ hq.1 i]
  rfl

lemma chartFlowAt_θVal (y₀ : M) {q : (Fin n → ℝ) × ℝ} (hq : q ∈ S.chartDomain y₀) :
    (S.chartFlowAt y₀).θVal q = S.thetaVal (S.chartMap y₀ q.1) q.2 := by
  unfold ChartFlow.θVal ChartFlow.bMat
  rw [S.chartFlowAt_hMat y₀ hq]
  simp_rw [S.chartFlowAt_cov1_Fval y₀ hq]
  exact (S.thetaVal_eq_of_basis hq.2 (S.chartBasis y₀ hq.1)).symm

lemma chartFlowAt_βVal (y₀ : M) {q : (Fin n → ℝ) × ℝ} (hq : q ∈ S.chartDomain y₀) :
    (S.chartFlowAt y₀).βVal q =
      S.dtF (S.chartMap y₀ q.1) q.2 -
        c * S.F_speed (S.chartMap y₀ q.1) q.2 * S.trFdot_val (S.chartMap y₀ q.1) q.2 := by
  have h := (S.chartFlowAt y₀).lemma_2_9_β hq
  rw [S.chartFlowAt_pt_Fval y₀ hq, S.chartFlowAt_Fval y₀ hq, S.chartFlowAt_trF y₀ hq] at h
  linarith

lemma chartFlowAt_chi1 (y₀ : M) (δ : ℝ) {q : (Fin n → ℝ) × ℝ} (hq : q ∈ S.chartDomain y₀) :
    q.2 * (pt (S.chartFlowAt y₀).Fval q - (S.chartFlowAt y₀).θVal q) + δ * (S.chartFlowAt y₀).Fval q =
      S.chi1 δ (S.chartMap y₀ q.1) q.2 := by
  unfold chi1
  rw [S.chartFlowAt_pt_Fval y₀ hq, S.chartFlowAt_θVal y₀ hq, S.chartFlowAt_Fval y₀ hq]

lemma chartFlowAt_chi2 (y₀ : M) (δ : ℝ) {q : (Fin n → ℝ) × ℝ} (hq : q ∈ S.chartDomain y₀) :
    q.2 * ((S.chartFlowAt y₀).βVal q - (S.chartFlowAt y₀).θVal q) + δ * (S.chartFlowAt y₀).Fval q =
      S.chi2 δ (S.chartMap y₀ q.1) q.2 := by
  unfold chi2 chi1
  rw [S.chartFlowAt_βVal y₀ hq, S.chartFlowAt_θVal y₀ hq, S.chartFlowAt_Fval y₀ hq]
  ring

lemma chartFlowAt_chi3 (y₀ : M) (δ : ℝ) (ζ : ℝ → ℝ) {q : (Fin n → ℝ) × ℝ} (hq : q ∈ S.chartDomain y₀) :
    q.2 * ((S.chartFlowAt y₀).βVal q - (S.chartFlowAt y₀).θVal q) + δ * (S.chartFlowAt y₀).Fval q +
        c * q.2 * ζ ((S.chartFlowAt y₀).Fval q) =
      S.chi3 δ ζ (S.chartMap y₀ q.1) q.2 := by
  unfold chi3
  rw [S.chartFlowAt_chi2 y₀ δ hq, S.chartFlowAt_Fval y₀ hq]

/-! ### Global Smoothness, Continuity, and Spatial Extremum Transfer -/

omit [IsManifold I ∞ M] [I.Boundaryless] in
lemma continuousAt_of_chart {Φ : M × ℝ → ℝ} {y₀ : M} {t₀ : ℝ} (ht₀ : t₀ ∈ S.U)
    {φ : (Fin n → ℝ) × ℝ → ℝ}
    (hφ_cont : ContinuousAt φ (S.chartOrigin y₀, t₀))
    (heq : ∀ q ∈ S.chartDomain y₀, φ q = Φ (S.chartMap y₀ q.1, q.2)) :
    ContinuousAt Φ (y₀, t₀) := by
  let invMap : M × ℝ → (Fin n → ℝ) × ℝ := fun p => (S.coordCLE.symm (extChartAt I y₀ p.1), p.2)
  have hinv_cont : ContinuousAt invMap (y₀, t₀) :=
    (S.coordCLE.symm.continuous.continuousAt.comp
      ((continuousAt_extChartAt (I := I) y₀).comp continuousAt_fst)).prodMk continuousAt_snd
  have hev : Φ =ᶠ[𝓝 (y₀, t₀)] φ ∘ invMap := by
    have hmem_nhds : (extChartAt I y₀).source ×ˢ S.U ∈ 𝓝 (y₀, t₀) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (extChartAt_source_mem_nhds (I := I) y₀) (S.hU_open.mem_nhds ht₀)
    filter_upwards [hmem_nhds] with p hp
    have hmem : invMap p ∈ S.chartDomain y₀ := by
      refine ⟨?_, hp.2⟩
      change S.coordCLE (S.coordCLE.symm (extChartAt I y₀ p.1)) ∈ (extChartAt I y₀).target
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact (extChartAt I y₀).map_source hp.1
    have hmap : S.chartMap y₀ (invMap p).1 = p.1 := by
      dsimp only [chartMap, invMap]
      rw [ContinuousLinearEquiv.apply_symm_apply, (extChartAt I y₀).left_inv hp.1]
    simp only [Function.comp_apply]
    rw [heq (invMap p) hmem, hmap]
  have hinv0 : invMap (y₀, t₀) = (S.chartOrigin y₀, t₀) := rfl
  have hφ_cont' : ContinuousAt φ (invMap (y₀, t₀)) := hinv0 ▸ hφ_cont
  have hcomp : ContinuousAt (φ ∘ invMap) (y₀, t₀) := hφ_cont'.comp hinv_cont
  exact hcomp.congr hev.symm

lemma continuousOn_F_speed : ContinuousOn (fun p : M × ℝ => S.F_speed p.1 p.2) (Set.univ ×ˢ S.U) :=
  fun _p hp => (S.contMDiffAt_F_speed hp.2).continuousAt.continuousWithinAt

lemma continuousOn_H_mean : ContinuousOn (fun p : M × ℝ => S.H_mean p.1 p.2) (Set.univ ×ˢ S.U) := by
  intro p hp
  refine (S.continuousAt_of_chart hp.2 (φ := (S.chartFlowAt p.1).Hval) ?_ ?_).continuousWithinAt
  · exact ((S.chartFlowAt p.1).contDiffAt_Hval (S.origin_mem_chartDomain p.1 hp.2)).continuousAt
  · intro q hq; exact S.chartFlowAt_Hval p.1 hq

lemma continuousOn_trFdot_val :
    ContinuousOn (fun p : M × ℝ => S.trFdot_val p.1 p.2) (Set.univ ×ˢ S.U) := by
  intro p hp
  refine (S.continuousAt_of_chart hp.2 (φ := (S.chartFlowAt p.1).trF) ?_ ?_).continuousWithinAt
  · exact ((S.chartFlowAt p.1).contDiffAt_trF (S.origin_mem_chartDomain p.1 hp.2)).continuousAt
  · intro q hq; exact S.chartFlowAt_trF p.1 hq

lemma continuousOn_dtF : ContinuousOn (fun p : M × ℝ => S.dtF p.1 p.2) (Set.univ ×ˢ S.U) := by
  intro p hp
  refine (S.continuousAt_of_chart hp.2 (φ := pt (S.chartFlowAt p.1).Fval) ?_ ?_).continuousWithinAt
  · exact (contDiffAt_pt ((S.chartFlowAt p.1).contDiffAt_Fval
      (S.origin_mem_chartDomain p.1 hp.2))).continuousAt
  · intro q hq; exact S.chartFlowAt_pt_Fval p.1 hq

lemma continuousOn_thetaVal : ContinuousOn (fun p : M × ℝ => S.thetaVal p.1 p.2) (Set.univ ×ˢ S.U) := by
  intro p hp
  refine (S.continuousAt_of_chart hp.2 (φ := (S.chartFlowAt p.1).θVal) ?_ ?_).continuousWithinAt
  · exact ((S.chartFlowAt p.1).contDiffAt_θVal (S.origin_mem_chartDomain p.1 hp.2)).continuousAt
  · intro q hq; exact S.chartFlowAt_θVal p.1 hq

lemma continuousOn_chi1 (δ : ℝ) :
    ContinuousOn (fun p : M × ℝ => S.chi1 δ p.1 p.2) (Set.univ ×ˢ S.U) := by
  unfold chi1
  exact (continuousOn_snd.mul (S.continuousOn_dtF.sub S.continuousOn_thetaVal)).add
    (continuousOn_const.mul S.continuousOn_F_speed)

lemma continuousOn_chi2 (δ : ℝ) :
    ContinuousOn (fun p : M × ℝ => S.chi2 δ p.1 p.2) (Set.univ ×ˢ S.U) := by
  unfold chi2
  exact (S.continuousOn_chi1 δ).sub
    (((continuousOn_const.mul continuousOn_snd).mul S.continuousOn_F_speed).mul S.continuousOn_trFdot_val)

omit [IsManifold I ∞ M] [I.Boundaryless] in
/-- Transfer of a global spatial minimum on `M` at time `t₀` to a local spatial minimum in `chartFlowAt y₀`. -/
lemma isLocalMin_in_chart {Φ : M → ℝ} {y₀ : M}
    (hmin : ∀ y : M, Φ y₀ ≤ Φ y) :
    IsLocalMin (fun u : Fin n → ℝ => Φ (S.chartMap y₀ u)) (S.chartOrigin y₀) := by
  refine Filter.Eventually.of_forall fun u => ?_
  dsimp only
  rw [S.chartMap_origin y₀]
  exact hmin (S.chartMap y₀ u)

omit [IsManifold I ∞ M] [I.Boundaryless] in
/-- Transfer of a global spatial maximum on `M` at time `t₀` to a local spatial maximum in `chartFlowAt y₀`. -/
lemma isLocalMax_in_chart {Φ : M → ℝ} {y₀ : M}
    (hmax : ∀ y : M, Φ y ≤ Φ y₀) :
    IsLocalMax (fun u : Fin n → ℝ => Φ (S.chartMap y₀ u)) (S.chartOrigin y₀) := by
  refine Filter.Eventually.of_forall fun u => ?_
  dsimp only
  rw [S.chartMap_origin y₀]
  exact hmax (S.chartMap y₀ u)

/-- Positive definiteness of `F_speed` for any strictly positive curvature function `F`. -/
lemma F_speed_pos (hFpos : ∀ κ ∈ posCone n, 0 < S.F.Φ κ) {y : M} {t : ℝ} (ht : t ∈ S.U) :
    0 < S.F_speed y t := by
  let C := S.chartFlowAt y
  have hq := S.origin_mem_chartDomain y ht
  rw [← S.chartMap_origin y, ← S.chartFlowAt_Fval y hq]
  obtain ⟨P, Q, κ, hκ, hQP, hPQ, _, _, hW⟩ :=
    exists_simultaneous_diagonalization (C.gMat_posDef hq) (C.hMat_posDef hq)
  unfold ChartFlow.Fval OperatorCurvatureFn.bilinVal
  rw [matSym_eq_self (C.hMat_symm hq), hW]
  change 0 < S.F.val (P * Matrix.diagonal κ * Q)
  rw [S.F.val_conj P Q (Matrix.diagonal κ) hQP hPQ, S.F.val_diagonal]
  exact hFpos κ hκ

/-- Strict positivity of `H_mean` everywhere on `M × U`. -/
lemma H_mean_pos (hn : 1 ≤ n) {y : M} {t : ℝ} (ht : t ∈ S.U) : 0 < S.H_mean y t := by
  let C := S.chartFlowAt y
  have hq := S.origin_mem_chartDomain y ht
  rw [← S.chartMap_origin y, ← S.chartFlowAt_Hval y hq]
  obtain ⟨P, Q, κ, hκ, hQP, _, _, _, hW⟩ :=
    exists_simultaneous_diagonalization (C.gMat_posDef hq) (C.hMat_posDef hq)
  unfold ChartFlow.Hval ChartFlow.hMix ChartFlow.ginv
  rw [hW, Matrix.trace_mul_comm _ Q, ← Matrix.mul_assoc, hQP, Matrix.one_mul, Matrix.trace_diagonal]
  exact Finset.sum_pos (fun i _ => hκ i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

end ChartExtraction

end SpaceFormFlow

end GlobalSpaceFormFlow

end HarnackSphere

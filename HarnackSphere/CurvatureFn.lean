import HarnackFlows.Curvature.SmoothInvariants
import HarnackFlows.Curvature.Bilinear
import HarnackFlows.Curvature.DualOperator
import HarnackFlows.Geometry.PrincipalFrames
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Curvature Functions, Metric/Curvature Derivatives, and Algebraic Inequalities

This module formalizes the curvature-function preliminaries of Bryan–Ivaki–Scheuer,
*Harnack inequalities for evolving hypersurfaces on the sphere*, Comm. Anal. Geom. 26 (2018),
no. 5, 1047–1077:

- **§2 (pp. 1052–1053)**: Smooth symmetric curvature functions `F(g, h) = F(g⁻¹ h)`, first and
  second partial derivatives `F_j^i`, `F^{ij}`, `F^{ij,kl}`, trace `tr(Ḟ) = g_{ij} F^{ij}`,
  and the exact derivative identities **(2.5)**, **(2.6)**, and **(2.7)**.
- **§5**:
  - **Eqs. (5.2)–(5.6)** (Remark 13): Dual curvature function `f̃(W) = 1 / f(W⁻¹)`, Urbas's
    inverse-concavity inequality **(5.3)**, power-speed derivatives **(5.5)**, and the quadratic
    form lower bound **(5.6)**.
  - **Lemma 14 (Eq. (5.7))**: `(f^{ik} b^{jl} - f⁻¹ f^{ij} f^{kl}) η_{ij} η_{kl} ≥ 0` for all
    symmetric `η`, proved via the paper's subspace decomposition `ℝⁿ = S ⊕ ⟨κ⟩`.
  - **Eqs. (5.8)–(5.9), (5.12)–(5.13)**: Power-speed bounds for `F = f^p`, `0 < p ≤ 1`,
    including `f b^{ij} ≥ f^{ij}`.
- **§6 (Proposition 17 preliminaries)**: Properties of the inverse curvature function `f̃`
  (Gerhardt [11, Lemmas 2.2.12, 2.2.14]): 1-homogeneity, strict monotonicity, concavity, and
  vanishing on `∂Γ_+`.
-/

open Filter Function Matrix Set Topology
open scoped BigOperators ContDiff Matrix Matrix.Norms.Operator Topology

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace HarnackSphere

open HarnackFlows HarnackFlows.OperatorCurvatureFn

/-! ## 1. Symmetric Basis & Matrix Algebra Helpers -/

section MatrixHelpers

variable {n : ℕ}

lemma PosDef.transpose_eq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) : Aᵀ = A :=
  hA.isHermitian.eq

/-- Symmetric elementary matrix `symBasis i j = (1/2) (E_{ij} + E_{ji})`. -/
def symBasis (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (Matrix.single i j (1 : ℝ) + Matrix.single j i (1 : ℝ))

lemma symBasis_symm (i j : Fin n) : symBasis i j = symBasis j i := by
  simp only [symBasis, add_comm]

lemma symBasis_transpose (i j : Fin n) : (symBasis i j)ᵀ = symBasis i j := by
  ext a b
  simp only [symBasis, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.single, Matrix.of_apply, smul_eq_mul]
  have h1 : (i = b ∧ j = a) ↔ (j = a ∧ i = b) := and_comm
  have h2 : (j = b ∧ i = a) ↔ (i = a ∧ j = b) := and_comm
  simp only [h1, h2]
  ring

lemma matSym_symBasis (i j : Fin n) : matSym (symBasis i j) = symBasis i j := by
  unfold matSym
  rw [symBasis_transpose]
  ext a b
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

lemma matSym_eq_self {X : Matrix (Fin n) (Fin n) ℝ} (hX : Xᵀ = X) : matSym X = X := by
  unfold matSym
  rw [hX]
  ext a b
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

lemma matSym_transpose (X : Matrix (Fin n) (Fin n) ℝ) : (matSym X)ᵀ = matSym X := by
  unfold matSym
  ext i j
  simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- Expansion of any symmetric matrix in the `symBasis` family:
`X = ∑ i, ∑ j, X i j • symBasis i j`. -/
lemma eq_sum_symBasis {X : Matrix (Fin n) (Fin n) ℝ} (hX : Xᵀ = X) :
    X = ∑ i : Fin n, ∑ j : Fin n, X i j • symBasis i j := by
  ext a b
  have hXba : X b a = X a b := by
    have := congrFun (congrFun hX a) b
    simpa [Matrix.transpose_apply] using this
  simp only [Matrix.sum_apply, Matrix.smul_apply, symBasis, Matrix.add_apply,
    Matrix.single, Matrix.of_apply, smul_eq_mul]
  have hsplit :
      ∑ i : Fin n, ∑ j : Fin n,
        X i j * ((1 / 2 : ℝ) * ((if i = a ∧ j = b then (1 : ℝ) else 0) +
          (if j = a ∧ i = b then (1 : ℝ) else 0))) =
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, if i = a ∧ j = b then X i j else 0) +
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, if j = a ∧ i = b then X i j else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hsplit]
  have hs1 : (∑ i : Fin n, ∑ j : Fin n, if i = a ∧ j = b then X i j else 0) = X a b := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb; simp [hjb]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    · intro i _ hia
      exact Finset.sum_eq_zero fun j _ => by simp [hia]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  have hs2 : (∑ i : Fin n, ∑ j : Fin n, if j = a ∧ i = b then X i j else 0) = X b a := by
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro j _ hja; simp [hja]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    · intro i _ hib
      exact Finset.sum_eq_zero fun j _ => by simp [hib]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  rw [hs1, hs2, hXba]
  ring

/-- Trace of `A * symBasis i j` for a symmetric matrix `A` is `A i j`. -/
lemma trace_mul_symBasis {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A) (i j : Fin n) :
    (A * symBasis i j).trace = A i j := by
  have hAji : A j i = A i j := by
    have := congrFun (congrFun hA i) j
    simpa [Matrix.transpose_apply] using this
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, symBasis, Matrix.smul_apply,
    Matrix.add_apply, Matrix.single, Matrix.of_apply, smul_eq_mul]
  have hsplit :
      ∑ a : Fin n, ∑ b : Fin n,
        A a b * ((1 / 2 : ℝ) * ((if i = b ∧ j = a then (1 : ℝ) else 0) +
          (if j = b ∧ i = a then (1 : ℝ) else 0))) =
      (1 / 2 : ℝ) * (∑ a : Fin n, ∑ b : Fin n, if i = b ∧ j = a then A a b else 0) +
      (1 / 2 : ℝ) * (∑ a : Fin n, ∑ b : Fin n, if j = b ∧ i = a then A a b else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  rw [hsplit]
  have hs1 : (∑ a : Fin n, ∑ b : Fin n, if i = b ∧ j = a then A a b else 0) = A j i := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; simp [hbi.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro a _ haj
      exact Finset.sum_eq_zero fun b _ => by simp [haj.symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hs2 : (∑ a : Fin n, ∑ b : Fin n, if j = b ∧ i = a then A a b else 0) = A i j := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro a _ hai
      exact Finset.sum_eq_zero fun b _ => by simp [hai.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hs1, hs2, hAji]
  ring

/-- Every pair `(g, h)` of symmetric positive-definite matrices admits a simultaneous
principal frame `(P, Q, κ)` with `Q * P = 1`, `P * Q = 1`, `Pᵀ * g * P = 1`,
`Pᵀ * h * P = diag κ`, `g⁻¹ * h = P * diag κ * Q`, and `κ ∈ posCone n`. -/
theorem exists_simultaneous_diagonalization {g h : Matrix (Fin n) (Fin n) ℝ}
    (hg : g.PosDef) (hh : h.PosDef) :
    ∃ (P Q : Matrix (Fin n) (Fin n) ℝ) (κ : Fin n → ℝ),
      κ ∈ posCone n ∧ Q * P = 1 ∧ P * Q = 1 ∧
      Pᵀ * g * P = 1 ∧ Pᵀ * h * P = Matrix.diagonal κ ∧
      g⁻¹ * h = P * Matrix.diagonal κ * Q := by
  have hg_sym : gᵀ = g := hg.isHermitian.eq
  have hh_sym : hᵀ = h := hh.isHermitian.eq
  have hg_unit : IsUnit g.det := isUnit_iff_ne_zero.mpr hg.det_pos.ne'
  have hgg' : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hg_unit
  let gCLM : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u => LinearMap.toContinuousLinearMap
          { toFun := fun v => dotProduct u (g.mulVec v)
            map_add' := fun v₁ v₂ => by simp [Matrix.mulVec_add, dotProduct_add]
            map_smul' := fun c v => by simp [Matrix.mulVec_smul, dotProduct_smul] }
        map_add' := fun u₁ u₂ => by ext v; simp [add_dotProduct]
        map_smul' := fun c u => by ext v; simp [smul_dotProduct] }
  let Wlin : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (g⁻¹ * h).mulVecLin
  have hgsym : ∀ u v, gCLM u v = gCLM v u := fun u v => by
    change dotProduct u (g.mulVec v) = dotProduct v (g.mulVec u)
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hg_sym]
  have hgpos : ∀ u, u ≠ 0 → 0 < gCLM u u := fun u hu => by
    change 0 < dotProduct u (g.mulVec u)
    simpa [star_trivial] using hg.dotProduct_mulVec_pos hu
  have hgW : ∀ u v, gCLM (Wlin u) v = dotProduct u (h.mulVec v) := fun u v => by
    change dotProduct ((g⁻¹ * h).mulVec u) (g.mulVec v) = dotProduct u (h.mulVec v)
    have hT : (g⁻¹ * h)ᵀ * g = h := by
      rw [Matrix.transpose_mul, hh_sym, Matrix.transpose_nonsing_inv, hg_sym, Matrix.mul_assoc,
        hgg', Matrix.mul_one]
    calc dotProduct ((g⁻¹ * h).mulVec u) (g.mulVec v)
        = dotProduct (Matrix.vecMul u (g⁻¹ * h)ᵀ) (g.mulVec v) := by rw [Matrix.vecMul_transpose]
      _ = dotProduct u ((g⁻¹ * h)ᵀ.mulVec (g.mulVec v)) := (Matrix.dotProduct_mulVec u _ _).symm
      _ = dotProduct u (((g⁻¹ * h)ᵀ * g).mulVec v) := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct u (h.mulVec v) := by rw [hT]
  have hWsym : ∀ u v, gCLM (Wlin u) v = gCLM u (Wlin v) := fun u v => by
    rw [hgW u v, hgsym u (Wlin v), hgW v u, Matrix.dotProduct_mulVec, dotProduct_comm,
      ← Matrix.mulVec_transpose, hh_sym]
  have hWpos : ∀ u, u ≠ 0 → 0 < gCLM (Wlin u) u := fun u hu => by
    rw [hgW u u]
    simpa [star_trivial] using hh.dotProduct_mulVec_pos hu
  obtain ⟨e, κ, hκpos, horth, heig⟩ :=
    HarnackFlows.principal_frame (Module.finrank_fin_fun ℝ) gCLM Wlin hgsym hgpos hWsym hWpos
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => e j i
  have hPgP : Pᵀ * g * P = 1 := by
    ext i j
    have h1 : (Pᵀ * g * P) i j = dotProduct (e i) (g.mulVec (e j)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, P,
        Matrix.of_apply]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [h1]
    exact (horth i j).trans (by simp [Matrix.one_apply])
  let Q : Matrix (Fin n) (Fin n) ℝ := Pᵀ * g
  have hQP : Q * P = 1 := hPgP
  have hPQ : P * Q = 1 := mul_eq_one_comm.mp hQP
  have hPhP : Pᵀ * h * P = Matrix.diagonal κ := by
    ext i j
    have h1 : (Pᵀ * h * P) i j = dotProduct (e i) (h.mulVec (e j)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, P,
        Matrix.of_apply]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [h1, ← hgW (e i) (e j), heig i]
    change gCLM (κ i • e i) (e j) = Matrix.diagonal κ i j
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, horth i j, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij]
  have hW_eq : g⁻¹ * h = P * Matrix.diagonal κ * Q := by
    have hg_inv_eq : g⁻¹ = P * Pᵀ := by
      apply Matrix.inv_eq_left_inv
      calc P * Pᵀ * g = P * (Pᵀ * g * P) * Q := by
            simp only [Matrix.mul_assoc, hPQ, Matrix.mul_one]
        _ = 1 := by rw [hPgP, Matrix.mul_one, hPQ]
    calc g⁻¹ * h = (P * Pᵀ) * h * (P * Q) := by rw [hg_inv_eq, hPQ, Matrix.mul_one]
      _ = P * (Pᵀ * h * P) * Q := by simp only [Matrix.mul_assoc]
      _ = P * Matrix.diagonal κ * Q := by rw [hPhP]
  exact ⟨P, Q, κ, hκpos, hQP, hPQ, hPgP, hPhP, hW_eq⟩

/-- Derivative of matrix inverse `G ↦ G⁻¹` at any invertible `g` (`IsUnit g.det`). -/
theorem hasFDerivAt_matrix_inv {g : Matrix (Fin n) (Fin n) ℝ} (hg : IsUnit g.det) :
    HasFDerivAt (fun G : Matrix (Fin n) (Fin n) ℝ => G⁻¹)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun X => -(g⁻¹ * X * g⁻¹)
           map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]; abel
           map_smul' := fun c X => by simp } :
          Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)) g := by
  have hu : IsUnit g := (Matrix.isUnit_iff_isUnit_det g).mpr hg
  have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit
  have heq : (fun G : Matrix (Fin n) (Fin n) ℝ => G⁻¹) = Ring.inverse := by
    ext G i j; simp [Matrix.nonsing_inv_eq_ringInverse]
  have hinv_u : (↑(hu.unit⁻¹) : Matrix (Fin n) (Fin n) ℝ) = g⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← Ring.inverse_unit]
    simp [IsUnit.unit_spec]
  rw [heq]
  convert h1 using 1
  · ext X i j
    simp [hinv_u, Matrix.mul_assoc]
  · exact hu.unit_spec.symm

theorem fderiv_matrix_inv_apply {g : Matrix (Fin n) (Fin n) ℝ} (hg : IsUnit g.det)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ (fun G : Matrix (Fin n) (Fin n) ℝ => G⁻¹) g X = -(g⁻¹ * X * g⁻¹) := by
  rw [(hasFDerivAt_matrix_inv hg).fderiv]
  rfl

/-- Coordinate form of inverse differentiation (§2, p. 1053):
`(∂ g^{ij} / ∂ g_{kl}) X_{kl} = -g^{ik} g^{lj} X_{kl}` for any `X`, and `-g^{kj} g^{il} X_{kl}` for symmetric `X`. -/
theorem fderiv_matrix_inv_coord {g : Matrix (Fin n) (Fin n) ℝ} (hg : IsUnit g.det)
    (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    fderiv ℝ (fun G : Matrix (Fin n) (Fin n) ℝ => G⁻¹) g X i j =
      -∑ k : Fin n, ∑ l : Fin n, g⁻¹ i k * g⁻¹ l j * X k l := by
  rw [fderiv_matrix_inv_apply hg X]
  simp only [Matrix.neg_apply, Matrix.mul_apply]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem fderiv_matrix_inv_coord_symm {g : Matrix (Fin n) (Fin n) ℝ} (hg : IsUnit g.det)
    (hgsym : gᵀ = g) {X : Matrix (Fin n) (Fin n) ℝ} (hXsym : Xᵀ = X) (i j : Fin n) :
    fderiv ℝ (fun G : Matrix (Fin n) (Fin n) ℝ => G⁻¹) g X i j =
      -∑ k : Fin n, ∑ l : Fin n, g⁻¹ k j * g⁻¹ i l * X k l := by
  rw [fderiv_matrix_inv_coord hg X i j]
  have hginv_sym : (g⁻¹)ᵀ = g⁻¹ := by rw [Matrix.transpose_nonsing_inv, hgsym]
  have hkj : ∀ a b, g⁻¹ a b = g⁻¹ b a := fun a b => by
    have := congrFun (congrFun hginv_sym b) a; simpa [Matrix.transpose_apply] using this
  have hXs : ∀ a b, X a b = X b a := fun a b => by
    have := congrFun (congrFun hXsym b) a; simpa [Matrix.transpose_apply] using this
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hXs l k, hkj k j]; ring

end MatrixHelpers

/-! ## 2. Curvature Functions & Bilinear Form Derivatives (§2, Eqs. (2.5)–(2.7)) -/

/-- A smooth, symmetric, strictly monotone curvature function `F ∈ C^∞(Γ_+)` on the positive cone. -/
structure CurvatureFn (n : ℕ) where
  Φ : (Fin n → ℝ) → ℝ
  smooth : ContDiffOn ℝ ∞ Φ (posCone n)
  symmetric : Invariant.SymmetricOn (posCone n) Φ
  mono : ∀ κ ∈ posCone n, ∀ i : Fin n, 0 < fderiv ℝ Φ κ (Pi.single i 1)

/-- A positive, 1-homogeneous curvature function `f ∈ C^∞(Γ_+)`. -/
structure PosOneHomCurvatureFn (n : ℕ) extends CurvatureFn n where
  pos : ∀ κ ∈ posCone n, 0 < Φ κ
  hom : ∀ κ ∈ posCone n, ∀ r : ℝ, 0 < r → Φ (r • κ) = r * Φ κ

namespace CurvatureFn

variable {n : ℕ} (F : CurvatureFn n)

/-- Smooth operator curvature function `F.op` lifting `F.Φ` via `Invariant.eq_2_5_2_6`. -/
def op : OperatorCurvatureFn n (posCone n) :=
  (Invariant.eq_2_5_2_6 (isOpen_posCone n) (fun _ hx σ i => hx (σ i)) F.symmetric F.smooth).choose

theorem op_eq : EqOn F.op.Φ F.Φ (posCone n) :=
  (Invariant.eq_2_5_2_6 (isOpen_posCone n) (fun _ hx σ i => hx (σ i))
    F.symmetric F.smooth).choose_spec.2.1

theorem op_mono (κ : Fin n → ℝ) (hκ : κ ∈ posCone n) (i : Fin n) :
    0 < fderiv ℝ F.op.Φ κ (Pi.single i 1) := by
  have he : F.op.Φ =ᶠ[𝓝 κ] F.Φ :=
    ((isOpen_posCone n).eventually_mem hκ).mono fun _ hz => F.op_eq hz
  rw [he.fderiv_eq]
  exact F.mono κ hκ i

end CurvatureFn

namespace PosOneHomCurvatureFn

variable {n : ℕ} (f : PosOneHomCurvatureFn n)

theorem op_pos (κ : Fin n → ℝ) (hκ : κ ∈ posCone n) : 0 < f.op.Φ κ := by
  rw [f.op_eq hκ]; exact f.pos κ hκ

theorem op_hom (κ : Fin n → ℝ) (hκ : κ ∈ posCone n) (r : ℝ) (hr : 0 < r) :
    f.op.Φ (r • κ) = r * f.op.Φ κ := by
  have h : r • κ ∈ posCone n := fun i => mul_pos hr (hκ i)
  rw [f.op_eq h, f.op_eq hκ, f.hom κ hκ r hr]

end PosOneHomCurvatureFn

section BilinDerivatives

variable {n : ℕ} (F : OperatorCurvatureFn n (posCone n))

/-- Mixed first derivative tensor `F_j^i = ∂F / ∂h_i^j` (`gradOp (g⁻¹ * matSym h)`). -/
def Fmixed (g h : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  F.gradOp (g⁻¹ * matSym h)

/-- Contravariant first derivative tensor `F^{ij} = ∂F / ∂h_{ij} = g^{ik} F_k^j` (Eq. (2.5)). -/
def Fup (g h : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  F.gradOp (g⁻¹ * matSym h) * g⁻¹

/-- Metric trace `tr(Ḟ) = g_{ij} F^{ij}` (§2, p. 1052). -/
def trFdot (g h : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (g * Fup F g h).trace

/-- Second partial derivative bilinear form `F^{ij,kl} X_{ij} Y_{kl}` in the second fundamental form. -/
def Fhess (g h X Y : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  fderiv ℝ (fun H => fderiv ℝ (F.bilinVal g) H X) h Y

/-- Coordinate components `F^{ij,kl} = ∂²F / (∂h_{kl} ∂h_{ij})` on symmetric elementary matrices. -/
def FhessComp (g h : Matrix (Fin n) (Fin n) ℝ) (i j k l : Fin n) : ℝ :=
  Fhess F g h (symBasis i j) (symBasis k l)

/-- `g⁻¹ * h` lies in `F.Ω` for any symmetric positive-definite `(g, h)`. -/
theorem mem_Ω_of_posDef {g h : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef) :
    g⁻¹ * matSym h ∈ F.Ω := by
  have hh_sym : hᵀ = h := hh.isHermitian.eq
  rw [matSym_eq_self hh_sym]
  obtain ⟨P, Q, κ, hκ, hQP, hPQ, _, _, hW⟩ := exists_simultaneous_diagonalization hg hh
  rw [hW]
  exact F.conj_mem_Ω (F.diag_mem_Ω hκ) hQP hPQ

/-- `F^{ij}` is symmetric for symmetric positive-definite `(g, h)`. -/
theorem Fup_symm {g h : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef) :
    (Fup F g h)ᵀ = Fup F g h := by
  have hh_sym : hᵀ = h := hh.isHermitian.eq
  obtain ⟨P, Q, κ, hκ, hQP, hPQ, hPgP, _, hW⟩ := exists_simultaneous_diagonalization hg hh
  have hgi : g⁻¹ = P * Pᵀ := by
    apply Matrix.inv_eq_left_inv
    calc P * Pᵀ * g = P * (Pᵀ * g * P) * Q := by simp only [Matrix.mul_assoc, hPQ, Matrix.mul_one]
      _ = 1 := by rw [hPgP, Matrix.mul_one, hPQ]
  unfold Fup
  rw [matSym_eq_self hh_sym, hW, F.gradOp_conj P Q _ hQP hPQ, F.gradOp_diagonal hκ, hgi]
  have hsimp : P * Matrix.diagonal (fun i => fderiv ℝ F.Φ κ (Pi.single i 1)) * Q * (P * Pᵀ) =
      P * Matrix.diagonal (fun i => fderiv ℝ F.Φ κ (Pi.single i 1)) * Pᵀ := by
    calc P * Matrix.diagonal (fun i => fderiv ℝ F.Φ κ (Pi.single i 1)) * Q * (P * Pᵀ)
        = P * Matrix.diagonal (fun i => fderiv ℝ F.Φ κ (Pi.single i 1)) * (Q * P) * Pᵀ := by
          simp only [Matrix.mul_assoc]
      _ = P * Matrix.diagonal (fun i => fderiv ℝ F.Φ κ (Pi.single i 1)) * Pᵀ := by
          rw [hQP, Matrix.mul_one]
  rw [hsimp, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- `F^{ij}` is positive definite when `F` is strictly monotone. -/
theorem Fup_posDef (hmono : ∀ κ ∈ posCone n, ∀ i : Fin n, 0 < fderiv ℝ F.Φ κ (Pi.single i 1))
    {g h : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef) :
    (Fup F g h).PosDef := by
  have hh_sym : hᵀ = h := hh.isHermitian.eq
  obtain ⟨P, Q, κ, hκ, hQP, hPQ, hPgP, _, hW⟩ := exists_simultaneous_diagonalization hg hh
  exact F.prop_2_7_posDef hκ hQP hPQ hPgP (by rw [matSym_eq_self hh_sym]; exact hW) (hmono κ hκ)

/-- **Equation (2.5)**: `F^{ij} = g^{ik} F_k^j` (with `F_k^j = (Fmixed F g h)ᵀ k j`). -/
theorem eq_2_5 {g h : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef) (i j : Fin n) :
    Fup F g h i j = ∑ k : Fin n, g⁻¹ i k * (Fmixed F g h)ᵀ k j := by
  have hsym := Fup_symm F hg hh
  have hgsym : gᵀ = g := hg.isHermitian.eq
  have hgi_sym : (g⁻¹)ᵀ = g⁻¹ := by rw [Matrix.transpose_nonsing_inv, hgsym]
  have heq : Fup F g h = g⁻¹ * (Fmixed F g h)ᵀ := by
    conv_lhs => rw [← hsym]
    unfold Fup Fmixed
    rw [Matrix.transpose_mul, hgi_sym]
  rw [heq, Matrix.mul_apply]

/-- `tr(Ḟ) = ∑ i j, g_{ij} F^{ij} = Tr(Fmixed)`. -/
theorem trFdot_eq_sum {g h : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef) :
    trFdot F g h = ∑ i : Fin n, ∑ j : Fin n, g i j * Fup F g h i j := by
  have hsym := Fup_symm F hg hh
  unfold trFdot
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : Fup F g h j i = Fup F g h i j := by
    have := congrFun (congrFun hsym i) j
    simpa [Matrix.transpose_apply] using this
  rw [hij]

theorem trFdot_eq_trace_mixed {g h : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) :
    trFdot F g h = (Fmixed F g h).trace := by
  have hg_unit : IsUnit g.det := isUnit_iff_ne_zero.mpr hg.det_pos.ne'
  unfold trFdot Fup Fmixed
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.nonsing_inv_mul g hg_unit, Matrix.mul_one]

/-- First directional derivative of `h ↦ F(g, h)` equals `∑ i j, F^{ij} X_{ij}` for symmetric `X`. -/
theorem fderiv_bilinVal_eq_sum {g h X : Matrix (Fin n) (Fin n) ℝ}
    (hg : g.PosDef) (hh : h.PosDef) (hX : Xᵀ = X) :
    fderiv ℝ (fun H => F.bilinVal g H) h X =
      ∑ i : Fin n, ∑ j : Fin n, Fup F g h i j * X i j := by
  have hΩ := mem_Ω_of_posDef F hg hh
  rw [F.fderiv_bilinVal_apply hΩ X, matSym_eq_self hX, ← Matrix.mul_assoc]
  change (Fup F g h * X).trace = _
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hXji : X j i = X i j := by
    have := congrFun (congrFun hX i) j
    simpa [Matrix.transpose_apply] using this
  rw [hXji]

/-- **Equation (2.6)** (§2, p. 1053):
`(∂F / ∂g_{ij}) X_{ij} = -F^{li} h_l^j X_{ij}`. -/
theorem eq_2_6 {g h X : Matrix (Fin n) (Fin n) ℝ}
    (hg : g.PosDef) (hh : h.PosDef) :
    fderiv ℝ (fun G => F.bilinVal G h) g X =
      -∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        Fup F g h l i * (g⁻¹ * h) j l * X i j := by
  have hg_unit : IsUnit g.det := isUnit_iff_ne_zero.mpr hg.det_pos.ne'
  have hh_sym : hᵀ = h := hh.isHermitian.eq
  have hΩ : g⁻¹ * matSym h ∈ F.Ω := mem_Ω_of_posDef F hg hh
  have hinv_diff := hasFDerivAt_matrix_inv hg_unit
  let rightMul : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M * matSym h
        map_add' := fun M₁ M₂ => Matrix.add_mul M₁ M₂ _
        map_smul' := fun c M => Matrix.smul_mul c M _ }
  have hcomp_W : HasFDerivAt (fun G => G⁻¹ * matSym h)
      (rightMul.comp (fderiv ℝ (fun G => G⁻¹) g)) g := by
    rw [hinv_diff.fderiv]
    exact rightMul.hasFDerivAt.comp g hinv_diff
  have hF_diff : HasFDerivAt F.val (fderiv ℝ F.val (g⁻¹ * matSym h)) (g⁻¹ * matSym h) :=
    ((F.contDiffAt_val hΩ).differentiableAt (by simp)).hasFDerivAt
  have hfull : fderiv ℝ (fun G => F.bilinVal G h) g X =
      fderiv ℝ F.val (g⁻¹ * matSym h) (-(g⁻¹ * X * g⁻¹) * matSym h) := by
    have hc := (hF_diff.comp g hcomp_W).fderiv
    change fderiv ℝ (F.val ∘ fun G => G⁻¹ * matSym h) g X = _
    rw [hc]
    simp [rightMul, fderiv_matrix_inv_apply hg_unit]
  rw [hfull, F.fderiv_val_apply hΩ, matSym_eq_self hh_sym]
  have htr : (F.gradOp (g⁻¹ * h) * (-(g⁻¹ * X * g⁻¹) * h)).trace =
      -(Fup F g h * X * (g⁻¹ * h)).trace := by
    unfold Fup
    rw [matSym_eq_self hh_sym]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_assoc]
  rw [htr]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  calc ∑ l : Fin n, ∑ j : Fin n, (∑ i : Fin n, Fup F g h l i * X i j) * (g⁻¹ * h) j l
      = ∑ l : Fin n, ∑ j : Fin n, ∑ i : Fin n, Fup F g h l i * (g⁻¹ * h) j l * X i j := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n, Fup F g h l i * (g⁻¹ * h) j l * X i j :=
        Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = ∑ i : Fin n, ∑ l : Fin n, ∑ j : Fin n, Fup F g h l i * (g⁻¹ * h) j l * X i j :=
        Finset.sum_comm
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, Fup F g h l i * (g⁻¹ * h) j l * X i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- `Fhess` equals the second Fréchet derivative of `F.val` at `W = g⁻¹ * h`. -/
theorem Fhess_eq_fderiv2_val {g h X Y : Matrix (Fin n) (Fin n) ℝ}
    (hg : g.PosDef) (hh : h.PosDef) :
    Fhess F g h X Y =
      fderiv ℝ (fderiv ℝ F.val) (g⁻¹ * matSym h) (g⁻¹ * matSym Y) (g⁻¹ * matSym X) := by
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun Z => g⁻¹ * matSym Z
        map_add' := fun Z₁ Z₂ => by
          ext i j
          simp only [matSym, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.transpose_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        map_smul' := fun c Z => by
          ext i j
          simp only [matSym, RingHom.id_apply, Matrix.mul_apply, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring }
  have hΩ : L h ∈ F.Ω := mem_Ω_of_posDef F hg hh
  have hev : (fun H => fderiv ℝ (F.bilinVal g) H X) =ᶠ[𝓝 h]
      fun H => fderiv ℝ F.val (L H) (L X) := by
    have hmem : ∀ᶠ H in 𝓝 h, L H ∈ F.Ω :=
      L.continuous.continuousAt.preimage_mem_nhds (F.isOpen_Ω.mem_nhds hΩ)
    filter_upwards [hmem] with H hH
    have hdiff : DifferentiableAt ℝ F.val (L H) := (F.contDiffAt_val hH).differentiableAt (by simp)
    change fderiv ℝ (F.val ∘ L) H X = _
    rw [fderiv_comp H hdiff L.differentiableAt, L.fderiv]
    rfl
  unfold Fhess
  rw [hev.fderiv_eq]
  have hF2 : ContDiffAt ℝ 2 F.val (L h) := (F.contDiffAt_val hΩ).of_le (by simp)
  have hF1 : DifferentiableAt ℝ (fderiv ℝ F.val) (L h) :=
    (hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let ev : (Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (L X)
  have hcomp : HasFDerivAt (fun H => ev (fderiv ℝ F.val (L H)))
      (ev.comp ((fderiv ℝ (fderiv ℝ F.val) (L h)).comp L)) h :=
    ev.hasFDerivAt.comp h (hF1.hasFDerivAt.comp h L.hasFDerivAt)
  change fderiv ℝ (fun H => ev (fderiv ℝ F.val (L H))) h Y = _
  rw [hcomp.fderiv]
  rfl

/-- `Fhess` is symmetric in `X, Y`. -/
theorem Fhess_symm {g h : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef)
    (X Y : Matrix (Fin n) (Fin n) ℝ) :
    Fhess F g h X Y = Fhess F g h Y X := by
  have hΩ : g⁻¹ * matSym h ∈ F.Ω := mem_Ω_of_posDef F hg hh
  have hF2 : ContDiffAt ℝ 2 F.val (g⁻¹ * matSym h) := (F.contDiffAt_val hΩ).of_le (by simp)
  rw [Fhess_eq_fderiv2_val F hg hh, Fhess_eq_fderiv2_val F hg hh]
  exact hF2.isSymmSndFDerivAt (by norm_num) (g⁻¹ * matSym Y) (g⁻¹ * matSym X)

/-- `Fhess` on diagonal `(X, X)` equals `secondDirDeriv F.val (g⁻¹ * matSym h) (g⁻¹ * matSym X)`. -/
theorem Fhess_diag_eq_secondDirDeriv {g h X : Matrix (Fin n) (Fin n) ℝ}
    (hg : g.PosDef) (hh : h.PosDef) :
    Fhess F g h X X = secondDirDeriv F.val (g⁻¹ * matSym h) (g⁻¹ * matSym X) := by
  have hΩ : g⁻¹ * matSym h ∈ F.Ω := mem_Ω_of_posDef F hg hh
  rw [Fhess_eq_fderiv2_val F hg hh, secondDirDeriv_eq_fderiv2 ((F.contDiffAt_val hΩ).of_le (by simp))]

/-- Bilinear expansion `Fhess F g h X Y = ∑ i j k l, FhessComp F g h i j k l * X i j * Y k l`
for symmetric matrices `X, Y`. -/
theorem Fhess_eq_sum {g h X Y : Matrix (Fin n) (Fin n) ℝ}
    (hg : g.PosDef) (hh : h.PosDef) (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    Fhess F g h X Y =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        FhessComp F g h i j k l * X i j * Y k l := by
  have hX' : X = ∑ i : Fin n, ∑ j : Fin n, X i j • symBasis i j := eq_sum_symBasis hX
  have hY' : Y = ∑ k : Fin n, ∑ l : Fin n, Y k l • symBasis k l := eq_sum_symBasis hY
  have hlinY : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      Fhess F g h A Y = ∑ k : Fin n, ∑ l : Fin n, Fhess F g h A (symBasis k l) * Y k l := fun A => by
    conv_lhs => rw [hY']
    unfold Fhess
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hlinY X]
  have hlinX : ∀ B : Matrix (Fin n) (Fin n) ℝ,
      Fhess F g h X B = ∑ i : Fin n, ∑ j : Fin n, Fhess F g h (symBasis i j) B * X i j := fun B => by
    rw [Fhess_symm F hg hh X B]
    have h1 : Fhess F g h B X = ∑ i : Fin n, ∑ j : Fin n, Fhess F g h B (symBasis i j) * X i j := by
      conv_lhs => rw [hX']
      unfold Fhess
      simp only [map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Fhess_symm F hg hh B (symBasis i j)]
  simp_rw [hlinX]
  have hswap : ∀ f : Fin n → Fin n → Fin n → Fin n → ℝ,
      ∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n, f i j k l =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, f i j k l := fun f => by
    calc ∑ k, ∑ l, ∑ i, ∑ j, f i j k l
        = ∑ k, ∑ i, ∑ l, ∑ j, f i j k l := Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ i, ∑ k, ∑ l, ∑ j, f i j k l := Finset.sum_comm
      _ = ∑ i, ∑ k, ∑ j, ∑ l, f i j k l :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k, ∑ l, f i j k l :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
  calc ∑ k, ∑ l, (∑ i, ∑ j, FhessComp F g h i j k l * X i j) * Y k l
      = ∑ k, ∑ l, ∑ i, ∑ j, FhessComp F g h i j k l * X i j * Y k l := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
    _ = ∑ i, ∑ j, ∑ k, ∑ l, FhessComp F g h i j k l * X i j * Y k l := hswap _

/-- Symmetry properties of `F^{ij,kl}`. -/
lemma FhessComp_symm_12 (g h : Matrix (Fin n) (Fin n) ℝ) (i j k l : Fin n) :
    FhessComp F g h i j k l = FhessComp F g h j i k l := by
  unfold FhessComp; rw [symBasis_symm i j]

lemma FhessComp_symm_34 (g h : Matrix (Fin n) (Fin n) ℝ) (i j k l : Fin n) :
    FhessComp F g h i j k l = FhessComp F g h i j l k := by
  unfold FhessComp; rw [symBasis_symm k l]

lemma FhessComp_swap {g h : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef)
    (i j k l : Fin n) :
    FhessComp F g h i j k l = FhessComp F g h k l i j :=
  Fhess_symm F hg hh (symBasis i j) (symBasis k l)

/-- Invariance of `F.val` under `g`-adjoint involution `τ(M) = g⁻¹ * Mᵀ * g`. -/
theorem val_gAdjoint {g : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (M : Matrix (Fin n) (Fin n) ℝ) :
    F.val (g⁻¹ * Mᵀ * g) = F.val M := by
  have hg_unit : IsUnit g.det := isUnit_iff_ne_zero.mpr hg.det_pos.ne'
  have h1 : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hg_unit
  have h2 : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hg_unit
  rw [F.val_conj g⁻¹ g Mᵀ h1 h2]
  unfold OperatorCurvatureFn.val
  congr 1
  ext r
  simp only [powerSumMatMap, powerSumMat, ← Matrix.transpose_pow, Matrix.trace_transpose]

/-- Second-derivative invariance under `τ(M) = g⁻¹ * Mᵀ * g` at a `g`-selfadjoint `W`:
if `τ(W) = W` and `τ(A) = A`, then `d²F(W)(B, A) = d²F(W)(τ(B), A)`. -/
theorem fderiv2_val_gAdjoint {g W A B : Matrix (Fin n) (Fin n) ℝ}
    (hg : g.PosDef) (hWΩ : W ∈ F.Ω)
    (hW : g⁻¹ * Wᵀ * g = W) (hA : g⁻¹ * Aᵀ * g = A) :
    fderiv ℝ (fderiv ℝ F.val) W B A = fderiv ℝ (fderiv ℝ F.val) W (g⁻¹ * Bᵀ * g) A := by
  let τ : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => g⁻¹ * Mᵀ * g
        map_add' := fun M₁ M₂ => by simp [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c M => by simp [Matrix.transpose_smul] }
  have hinv : F.val ∘ τ = F.val := funext fun M => val_gAdjoint F hg M
  have h1 : ∀ M ∈ F.Ω, fderiv ℝ F.val (τ M) (τ A) = fderiv ℝ F.val M A := fun M hM => by
    have hτM : τ M ∈ F.Ω := by
      have hg_unit : IsUnit g.det := isUnit_iff_ne_zero.mpr hg.det_pos.ne'
      have h1' : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hg_unit
      have h2' : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hg_unit
      have hMt : Mᵀ ∈ F.Ω := by
        change powerSumMatMap F.m Mᵀ ∈ F.Ω_ρ
        have heq : powerSumMatMap F.m Mᵀ = powerSumMatMap F.m M := by
          ext r; simp [powerSumMatMap, powerSumMat, ← Matrix.transpose_pow, Matrix.trace_transpose]
        rw [heq]; exact hM
      exact F.conj_mem_Ω hMt h1' h2'
    have hdiff := (F.contDiffAt_val hτM).differentiableAt (by simp)
    have hcomp := congrArg (fun L => L A) (fderiv_comp M hdiff τ.differentiableAt)
    rw [hinv, τ.fderiv] at hcomp
    exact hcomp.symm
  have hev : (fun M => fderiv ℝ F.val (τ M) A) =ᶠ[𝓝 W] fun M => fderiv ℝ F.val M A := by
    filter_upwards [F.isOpen_Ω.mem_nhds hWΩ] with M hM
    have := h1 M hM
    rwa [show τ A = A from hA] at this
  have hF2 : ContDiffAt ℝ 2 F.val W := (F.contDiffAt_val hWΩ).of_le (by simp)
  have hF1 : DifferentiableAt ℝ (fderiv ℝ F.val) W :=
    (hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let ev : (Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ A
  have hF1_τ : HasFDerivAt (fderiv ℝ F.val) (fderiv ℝ (fderiv ℝ F.val) (τ W)) (τ W) := by
    rw [show τ W = W from hW]; exact hF1.hasFDerivAt
  have hcomp_l : HasFDerivAt (fun M => ev (fderiv ℝ F.val (τ M)))
      (ev.comp ((fderiv ℝ (fderiv ℝ F.val) (τ W)).comp τ)) W :=
    ev.hasFDerivAt.comp W (hF1_τ.comp W τ.hasFDerivAt)
  have hcomp_r : HasFDerivAt (fun M => ev (fderiv ℝ F.val M))
      (ev.comp (fderiv ℝ (fderiv ℝ F.val) W)) W :=
    ev.hasFDerivAt.comp W hF1.hasFDerivAt
  have heq_f := hev.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (fun M => ev (fderiv ℝ F.val (τ M))) W =
    fderiv ℝ (fun M => ev (fderiv ℝ F.val M)) W at heq_f
  rw [hcomp_l.fderiv, hcomp_r.fderiv] at heq_f
  have hB := congrArg (fun L => L B) heq_f
  simpa [ev, τ, hW] using hB.symm

/-- **Equation (2.7)** (§2, p. 1053): mixed second derivative of `F^{ij}` with respect to `g_{kl}`:
`∂(F^{ij} X_{ij})/∂g_{kl} · Y_{kl} = -(g^{kj} F^{il} + F^{ij,mk} h_m^l) X_{ij} Y_{kl}`
for all symmetric matrices `X, Y`. -/
theorem eq_2_7 {g h X Y : Matrix (Fin n) (Fin n) ℝ}
    (hg : g.PosDef) (hh : h.PosDef) (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    fderiv ℝ (fun G => (Fup F G h * X).trace) g Y =
      -(∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          g⁻¹ k j * Fup F g h i l * X i j * Y k l) -
      Fhess F g h X (matSym (Y * (g⁻¹ * h))) := by
  have hg_unit : IsUnit g.det := isUnit_iff_ne_zero.mpr hg.det_pos.ne'
  have hgsym : gᵀ = g := hg.isHermitian.eq
  have hhsym : hᵀ = h := hh.isHermitian.eq
  have hgi_sym : (g⁻¹)ᵀ = g⁻¹ := by rw [Matrix.transpose_nonsing_inv, hgsym]
  have hΩ : g⁻¹ * matSym h ∈ F.Ω := mem_Ω_of_posDef F hg hh
  let W : Matrix (Fin n) (Fin n) ℝ := g⁻¹ * h
  have hW_eq : g⁻¹ * matSym h = W := by rw [matSym_eq_self hhsym]
  have hWΩ : W ∈ F.Ω := hW_eq ▸ hΩ
  -- Near `g`, `(Fup F G h * X).trace = fderiv ℝ F.val (G⁻¹ * h) (G⁻¹ * X)`!
  have hev : (fun G => (Fup F G h * X).trace) =ᶠ[𝓝 g]
      fun G => fderiv ℝ F.val (G⁻¹ * h) (G⁻¹ * X) := by
    have hinv_cont : ContinuousAt (fun G : Matrix (Fin n) (Fin n) ℝ => G⁻¹) g :=
      (hasFDerivAt_matrix_inv hg_unit).continuousAt
    have hW_cont : ContinuousAt (fun G : Matrix (Fin n) (Fin n) ℝ => G⁻¹ * h) g :=
      hinv_cont.mul continuousAt_const
    have hmem : ∀ᶠ G in 𝓝 g, G⁻¹ * h ∈ F.Ω :=
      hW_cont.preimage_mem_nhds (F.isOpen_Ω.mem_nhds hWΩ)
    filter_upwards [hmem] with G hG
    rw [F.fderiv_val_apply hG (G⁻¹ * X)]
    unfold Fup
    rw [matSym_eq_self hhsym, Matrix.mul_assoc]
  rw [hev.fderiv_eq]
  -- Differentiate `G ↦ fderiv ℝ F.val (G⁻¹ * h) (G⁻¹ * X)` using product rule for CLM application!
  have hF2 : ContDiffAt ℝ 2 F.val W := (F.contDiffAt_val hWΩ).of_le (by simp)
  have hF1 : DifferentiableAt ℝ (fderiv ℝ F.val) W :=
    (hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hinv_fd := hasFDerivAt_matrix_inv hg_unit
  let rMulH : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M * h
        map_add' := fun M₁ M₂ => Matrix.add_mul M₁ M₂ h
        map_smul' := fun c M => Matrix.smul_mul c M h }
  let rMulX : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M * X
        map_add' := fun M₁ M₂ => Matrix.add_mul M₁ M₂ X
        map_smul' := fun c M => Matrix.smul_mul c M X }
  have hWh : HasFDerivAt (fun G => G⁻¹ * h) (rMulH.comp (fderiv ℝ (fun G => G⁻¹) g)) g := by
    rw [hinv_fd.fderiv]; exact rMulH.hasFDerivAt.comp g hinv_fd
  have hWX : HasFDerivAt (fun G => G⁻¹ * X) (rMulX.comp (fderiv ℝ (fun G => G⁻¹) g)) g := by
    rw [hinv_fd.fderiv]; exact rMulX.hasFDerivAt.comp g hinv_fd
  have hpart1 : HasFDerivAt (fun G => fderiv ℝ F.val (G⁻¹ * h))
      ((fderiv ℝ (fderiv ℝ F.val) W).comp (rMulH.comp (fderiv ℝ (fun G => G⁻¹) g))) g :=
    hF1.hasFDerivAt.comp g hWh
  have hprod := hpart1.clm_apply hWX
  rw [hprod.fderiv]
  simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, fderiv_matrix_inv_apply hg_unit, rMulH, rMulX,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  -- Simplify both terms:
  -- Term 2: `fderiv ℝ F.val W (-(g⁻¹ * Y * g⁻¹) * X)`
  have ht2 : fderiv ℝ F.val W (-(g⁻¹ * Y * g⁻¹) * X) =
      -(∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        g⁻¹ k j * Fup F g h i l * X i j * Y k l) := by
    rw [F.fderiv_val_apply hWΩ]
    have htr : (F.gradOp W * (-(g⁻¹ * Y * g⁻¹) * X)).trace =
        -(Fup F g h * Y * g⁻¹ * X).trace := by
      unfold Fup
      rw [hW_eq]
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_assoc]
    rw [htr]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    have hXji : ∀ i j, X j i = X i j := fun i j => by
      have := congrFun (congrFun hX i) j; simpa [Matrix.transpose_apply] using this
    have hYlk : ∀ l k, Y l k = Y k l := fun l k => by
      have := congrFun (congrFun hY k) l; simpa [Matrix.transpose_apply] using this
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hXji i j, hYlk l k]; ring
  -- Term 1: `fderiv ℝ (fderiv ℝ F.val) W (-(g⁻¹ * Y * g⁻¹) * h) (g⁻¹ * X)`
  have hW_sa : g⁻¹ * Wᵀ * g = W := by
    simp only [W, Matrix.transpose_mul, hhsym, hgi_sym, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul g hg_unit, Matrix.mul_one]
  have hA_sa : g⁻¹ * (g⁻¹ * X)ᵀ * g = g⁻¹ * X := by
    simp only [Matrix.transpose_mul, hX, hgi_sym, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul g hg_unit, Matrix.mul_one]
  have ht1 : fderiv ℝ (fderiv ℝ F.val) W (-(g⁻¹ * Y * g⁻¹) * h) (g⁻¹ * X) =
      -Fhess F g h X (matSym (Y * W)) := by
    rw [Fhess_eq_fderiv2_val F hg hh, hW_eq, matSym_eq_self hX, matSym_eq_self (matSym_transpose _)]
    have hneg : -(g⁻¹ * Y * g⁻¹) * h = -(g⁻¹ * Y * W) := by
      simp only [W, Matrix.neg_mul, Matrix.mul_assoc]
    rw [hneg, map_neg, FunLike.coe_neg, Pi.neg_apply]
    congr 1
    have hsym_eq := fderiv2_val_gAdjoint F hg hWΩ hW_sa hA_sa (B := g⁻¹ * Y * W)
    have hτB : g⁻¹ * (g⁻¹ * Y * W)ᵀ * g = g⁻¹ * (Y * W)ᵀ := by
      have h1 : (g⁻¹ * Y * W)ᵀ = Wᵀ * Y * g⁻¹ := by
        simp only [Matrix.transpose_mul, hY, hgi_sym, Matrix.mul_assoc]
      rw [h1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul g hg_unit, Matrix.mul_one]
      simp only [Matrix.transpose_mul, hY]
    have havg : g⁻¹ * matSym (Y * W) = (1 / 2 : ℝ) • (g⁻¹ * Y * W + g⁻¹ * (Y * W)ᵀ) := by
      unfold matSym
      rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_assoc]
    rw [havg, map_smul, map_add, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_add, Pi.add_apply,
      smul_eq_mul, ← hτB, ← hsym_eq]
    ring
  rw [ht1, ht2]
  ring

/-- Coordinate form of **Equation (2.7)**:
`∂(F^{ij} X_{ij})/∂g_{kl} · Y_{kl} = -∑ i j k l, g^{kj} F^{il} X_{ij} Y_{kl} - ∑ i j m k l, F^{ij,mk} h_m^l X_{ij} Y_{kl}`. -/
theorem eq_2_7_coord {g h X Y : Matrix (Fin n) (Fin n) ℝ}
    (hg : g.PosDef) (hh : h.PosDef) (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    fderiv ℝ (fun G => (Fup F G h * X).trace) g Y =
      -(∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          g⁻¹ k j * Fup F g h i l * X i j * Y k l) -
      ∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        FhessComp F g h i j m k * (g⁻¹ * h) l m * X i j * Y k l := by
  rw [eq_2_7 F hg hh hX hY, Fhess_eq_sum F hg hh hX (matSym_transpose _)]
  congr 1
  have hYsym : ∀ k l, Y k l = Y l k := fun k l => by
    have := congrFun (congrFun hY l) k; simpa [Matrix.transpose_apply] using this
  have hFsym : ∀ i j m k, FhessComp F g h i j m k = FhessComp F g h i j k m :=
    fun i j m k => FhessComp_symm_34 F g h i j m k
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hsym_mat : ∀ m k, matSym (Y * (g⁻¹ * h)) m k =
      (1 / 2 : ℝ) * (∑ l : Fin n, Y m l * (g⁻¹ * h) l k + ∑ l : Fin n, Y k l * (g⁻¹ * h) l m) := by
    intro m k
    simp only [matSym, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.mul_apply, smul_eq_mul]
  simp_rw [hsym_mat]
  have hsplit :
      ∑ m : Fin n, ∑ k : Fin n,
        FhessComp F g h i j m k * X i j *
          ((1 / 2 : ℝ) * (∑ l, Y m l * (g⁻¹ * h) l k + ∑ l, Y k l * (g⁻¹ * h) l m)) =
      (1 / 2 : ℝ) * (∑ m : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        FhessComp F g h i j m k * (g⁻¹ * h) l k * X i j * Y m l) +
      (1 / 2 : ℝ) * (∑ m : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        FhessComp F g h i j m k * (g⁻¹ * h) l m * X i j * Y k l) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hsplit]
  have hswap_mk :
      ∑ m : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        FhessComp F g h i j m k * (g⁻¹ * h) l k * X i j * Y m l =
      ∑ m : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        FhessComp F g h i j m k * (g⁻¹ * h) l m * X i j * Y k l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => ?_
    rw [hFsym i j k m]
  rw [hswap_mk]
  ring

end BilinDerivatives

/-! ## 3. Convexity, Concavity, Euler Homogeneity, Lemma 14, and Urbas (5.3) -/

section CurvatureInequalities

variable {n : ℕ}

/-- Convexity of `F.Φ` on `posCone n` implies `F^{ij,kl} X_{ij} X_{kl} ≥ 0` for all symmetric `X`. -/
theorem Fhess_nonneg_of_convexOn (F : OperatorCurvatureFn n (posCone n))
    (hconv : ConvexOn ℝ (posCone n) F.Φ)
    {g h X : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef) (hX : Xᵀ = X) :
    0 ≤ Fhess F g h X X := by
  have hh_sym : hᵀ = h := hh.isHermitian.eq
  obtain ⟨P, Q, κ, hκ, hQP, hPQ, hPgP, _, hW⟩ := exists_simultaneous_diagonalization hg hh
  have hgi : g⁻¹ = P * Pᵀ := by
    apply Matrix.inv_eq_left_inv
    calc P * Pᵀ * g = P * (Pᵀ * g * P) * Q := by simp only [Matrix.mul_assoc, hPQ, Matrix.mul_one]
      _ = 1 := by rw [hPgP, Matrix.mul_one, hPQ]
  rw [Fhess_diag_eq_secondDirDeriv F hg hh, matSym_eq_self hh_sym, matSym_eq_self hX, hW]
  let X' : Matrix (Fin n) (Fin n) ℝ := Pᵀ * X * P
  have hX'_sym : X'ᵀ = X' := by
    simp only [X', Matrix.transpose_mul, Matrix.transpose_transpose, hX, Matrix.mul_assoc]
  have hconj : g⁻¹ * X = P * X' * Q := by
    calc g⁻¹ * X = P * Pᵀ * X * (P * Q) := by rw [hgi, hPQ, Matrix.mul_one]
      _ = P * (Pᵀ * X * P) * Q := by simp only [Matrix.mul_assoc]
  rw [hconj, F.secondDirDeriv_val_conj (F.diag_mem_Ω hκ) hQP hPQ X',
    F.secondDirDeriv_val_diagonal hκ X']
  have h1 : 0 ≤ secondDirDeriv F.Φ κ (Matrix.diag X') :=
    secondDirDeriv_nonneg_of_convexOn (isOpen_posCone n) hκ ((F.contDiffAt_Φ hκ).of_le (by simp))
      hconv (Matrix.diag X')
  have h2 : 0 ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F.offDiagCoeff κ i j * X' i j * X' j i := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hcoeff : 0 ≤ F.offDiagCoeff κ i j :=
      F.offDiagCoeff_nonneg_of_convexOn (isOpen_posCone n) (convex_posCone n)
        (fun _ hx σ a => hx (σ a)) hconv hκ hκ hij
    have hsym : X' j i = X' i j := by
      have := congrFun (congrFun hX'_sym i) j; simpa [Matrix.transpose_apply] using this
    rw [hsym, mul_assoc]
    exact mul_nonneg hcoeff (mul_self_nonneg _)
  linarith

/-- Concavity of `F.Φ` on `posCone n` implies `F^{ij,kl} X_{ij} X_{kl} ≤ 0` for all symmetric `X`. -/
theorem Fhess_nonpos_of_concaveOn (F : OperatorCurvatureFn n (posCone n))
    (hconc : ConcaveOn ℝ (posCone n) F.Φ)
    {g h X : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef) (hX : Xᵀ = X) :
    Fhess F g h X X ≤ 0 := by
  have hh_sym : hᵀ = h := hh.isHermitian.eq
  obtain ⟨P, Q, κ, hκ, hQP, hPQ, hPgP, _, hW⟩ := exists_simultaneous_diagonalization hg hh
  have hgi : g⁻¹ = P * Pᵀ := by
    apply Matrix.inv_eq_left_inv
    calc P * Pᵀ * g = P * (Pᵀ * g * P) * Q := by simp only [Matrix.mul_assoc, hPQ, Matrix.mul_one]
      _ = 1 := by rw [hPgP, Matrix.mul_one, hPQ]
  rw [Fhess_diag_eq_secondDirDeriv F hg hh, matSym_eq_self hh_sym, matSym_eq_self hX, hW]
  let X' : Matrix (Fin n) (Fin n) ℝ := Pᵀ * X * P
  have hX'_sym : X'ᵀ = X' := by
    simp only [X', Matrix.transpose_mul, Matrix.transpose_transpose, hX, Matrix.mul_assoc]
  have hconj : g⁻¹ * X = P * X' * Q := by
    calc g⁻¹ * X = P * Pᵀ * X * (P * Q) := by rw [hgi, hPQ, Matrix.mul_one]
      _ = P * (Pᵀ * X * P) * Q := by simp only [Matrix.mul_assoc]
  rw [hconj, F.secondDirDeriv_val_conj (F.diag_mem_Ω hκ) hQP hPQ X',
    F.secondDirDeriv_val_diagonal hκ X']
  have h1 : secondDirDeriv F.Φ κ (Matrix.diag X') ≤ 0 :=
    secondDirDeriv_nonpos_of_concaveOn (isOpen_posCone n) hκ ((F.contDiffAt_Φ hκ).of_le (by simp))
      hconc (Matrix.diag X')
  have h2 : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F.offDiagCoeff κ i j * X' i j * X' j i ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hcoeff : F.offDiagCoeff κ i j ≤ 0 :=
      F.offDiagCoeff_nonpos_of_concaveOn (isOpen_posCone n) (convex_posCone n)
        (fun _ hx σ a => hx (σ a)) hconc hκ hκ hij
    have hsym : X' j i = X' i j := by
      have := congrFun (congrFun hX'_sym i) j; simpa [Matrix.transpose_apply] using this
    rw [hsym, mul_assoc]
    exact mul_nonpos_of_nonpos_of_nonneg hcoeff (mul_self_nonneg _)
  linarith

/-- Euler homogeneity identity: `∑ i j, f^{ij} h_{ij} = f(g, h)` for 1-homogeneous `f`. -/
theorem Fup_contract_h_eq (f : PosOneHomCurvatureFn n)
    {g h : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef) :
    ∑ i : Fin n, ∑ j : Fin n, Fup f.op g h i j * h i j = f.op.bilinVal g h := by
  have hh_sym : hᵀ = h := hh.isHermitian.eq
  obtain ⟨P, Q, κ, hκ, hQP, hPQ, hPgP, hPhP, hW⟩ := exists_simultaneous_diagonalization hg hh
  have hgi : g⁻¹ = P * Pᵀ := by
    apply Matrix.inv_eq_left_inv
    calc P * Pᵀ * g = P * (Pᵀ * g * P) * Q := by simp only [Matrix.mul_assoc, hPQ, Matrix.mul_one]
      _ = 1 := by rw [hPgP, Matrix.mul_one, hPQ]
  rw [← fderiv_bilinVal_eq_sum f.op hg hh hh_sym]
  rw [f.op.fderiv_bilinVal_apply (mem_Ω_of_posDef f.op hg hh) h, matSym_eq_self hh_sym, hW]
  rw [f.op.gradOp_conj P Q _ hQP hPQ, f.op.gradOp_diagonal hκ]
  let f' : Fin n → ℝ := fun i => fderiv ℝ f.op.Φ κ (Pi.single i 1)
  have hprod : P * Matrix.diagonal f' * Q * (P * Matrix.diagonal κ * Q) =
      P * (Matrix.diagonal f' * Matrix.diagonal κ) * Q := by
    calc P * Matrix.diagonal f' * Q * (P * Matrix.diagonal κ * Q)
        = P * Matrix.diagonal f' * (Q * P) * Matrix.diagonal κ * Q := by simp only [Matrix.mul_assoc]
      _ = P * (Matrix.diagonal f' * Matrix.diagonal κ) * Q := by
          rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hprod, Matrix.trace_mul_comm _ Q, ← Matrix.mul_assoc, hQP, Matrix.one_mul,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  unfold OperatorCurvatureFn.bilinVal
  rw [matSym_eq_self hh_sym, hW, f.op.val_conj P Q _ hQP hPQ, f.op.val_diagonal]
  exact f.op.euler_one_homog hκ (f.op_hom κ hκ)

/-- **Lemma 14 (diagonal core, pp. 1069–1070)** via the subspace decomposition `ℝⁿ = S ⊕ ⟨κ⟩`:
for `κ_i > 0`, `f_i > 0`, `f = ∑ f_i κ_i > 0`, and any `η : Fin n → ℝ`:
`∑ (f_i / κ_i) η_i² - (∑ f_i η_i)² / f ≥ 0`. -/
theorem lemma_14_diag {κ f' η : Fin n → ℝ} {fval : ℝ}
    (hκ : ∀ i, 0 < κ i) (hf' : ∀ i, 0 < f' i) (hfval : fval = ∑ i : Fin n, f' i * κ i)
    (hfpos : 0 < fval) :
    0 ≤ (∑ i : Fin n, (f' i / κ i) * (η i) ^ 2) - (∑ i : Fin n, f' i * η i) ^ 2 / fval := by
  -- Decompose `η = ξ + a • κ` with `ξ ∈ S := {ξ | ∑ f_i ξ_i = 0}` and `a = (∑ f_i η_i) / f`!
  let a : ℝ := (∑ i : Fin n, f' i * η i) / fval
  let ξ : Fin n → ℝ := fun i => η i - a * κ i
  have hξ_S : ∑ i : Fin n, f' i * ξ i = 0 := by
    have h1 : ∑ i : Fin n, f' i * (η i - a * κ i) =
        (∑ i : Fin n, f' i * η i) - a * (∑ i : Fin n, f' i * κ i) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, ← hfval]
    dsimp only [a]
    rw [div_mul_cancel₀ _ hfpos.ne', sub_self]
  have hid : (∑ i : Fin n, (f' i / κ i) * (η i) ^ 2) - (∑ i : Fin n, f' i * η i) ^ 2 / fval =
      ∑ i : Fin n, (f' i / κ i) * (ξ i) ^ 2 := by
    have hη_eq : ∀ i, (f' i / κ i) * (η i) ^ 2 =
        (f' i / κ i) * (ξ i) ^ 2 + 2 * a * (f' i * ξ i) + a ^ 2 * (f' i * κ i) := fun i => by
      have hκi : κ i ≠ 0 := (hκ i).ne'
      have hdecomp : η i = ξ i + a * κ i := by simp [ξ]
      rw [hdecomp]
      field_simp [hκi]
      ring
    simp_rw [hη_eq, Finset.sum_add_distrib, ← Finset.mul_sum, hξ_S, ← hfval]
    dsimp only [a]
    field_simp [hfpos.ne']
    ring
  rw [hid]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (div_nonneg (hf' i).le (hκ i).le) (sq_nonneg _)

/-- **Lemma 14 (Eq. (5.7), pp. 1069–1070)**:
for any strictly monotone, 1-homogeneous curvature function `f` on `Γ_+` and any symmetric matrix `η`,
`(f^{ik} b^{jl} - f⁻¹ f^{ij} f^{kl}) η_{ij} η_{kl} ≥ 0`. -/
theorem lemma_14 (f : PosOneHomCurvatureFn n)
    {g h η : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef) (hη : ηᵀ = η) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (Fup f.op g h i k * h⁻¹ j l -
        (f.op.bilinVal g h)⁻¹ * Fup f.op g h i j * Fup f.op g h k l) * η i j * η k l := by
  have hh_sym : hᵀ = h := hh.isHermitian.eq
  obtain ⟨P, Q, κ, hκ, hQP, hPQ, hPgP, hPhP, hW⟩ := exists_simultaneous_diagonalization hg hh
  have hgi : g⁻¹ = P * Pᵀ := by
    apply Matrix.inv_eq_left_inv
    calc P * Pᵀ * g = P * (Pᵀ * g * P) * Q := by simp only [Matrix.mul_assoc, hPQ, Matrix.mul_one]
      _ = 1 := by rw [hPgP, Matrix.mul_one, hPQ]
  let f' : Fin n → ℝ := fun i => fderiv ℝ f.op.Φ κ (Pi.single i 1)
  have hf' : ∀ i, 0 < f' i := fun i => f.op_mono κ hκ i
  have hfval : f.op.bilinVal g h = f.op.Φ κ := by
    unfold OperatorCurvatureFn.bilinVal
    rw [matSym_eq_self hh_sym, hW, f.op.val_conj P Q _ hQP hPQ, f.op.val_diagonal]
  have heuler : f.op.Φ κ = ∑ i : Fin n, f' i * κ i := (f.op.euler_one_homog hκ (f.op_hom κ hκ)).symm
  have hFup_eq : Fup f.op g h = P * Matrix.diagonal f' * Pᵀ := by
    unfold Fup
    rw [matSym_eq_self hh_sym, hW, f.op.gradOp_conj P Q _ hQP hPQ, f.op.gradOp_diagonal hκ, hgi]
    calc P * Matrix.diagonal f' * Q * (P * Pᵀ)
        = P * Matrix.diagonal f' * (Q * P) * Pᵀ := by simp only [Matrix.mul_assoc]
      _ = P * Matrix.diagonal f' * Pᵀ := by rw [hQP, Matrix.mul_one]
  have hbi : h⁻¹ = P * Matrix.diagonal (fun i => (κ i)⁻¹) * Pᵀ := by
    have hDinv : Matrix.diagonal κ * Matrix.diagonal (fun i => (κ i)⁻¹) = 1 := by
      ext i j
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (hκ i).ne']
      · simp [hij]
    apply Matrix.inv_eq_left_inv
    calc P * Matrix.diagonal (fun i => (κ i)⁻¹) * Pᵀ * h
        = P * Matrix.diagonal (fun i => (κ i)⁻¹) * (Pᵀ * h * P) * Q := by
          simp only [Matrix.mul_assoc, hPQ, Matrix.mul_one]
      _ = P * (Matrix.diagonal (fun i => (κ i)⁻¹) * Matrix.diagonal κ) * Q := by
          rw [hPhP]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          have : Matrix.diagonal (fun i => (κ i)⁻¹) * Matrix.diagonal κ = 1 := by
            ext i j; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
            by_cases hij : i = j
            · subst hij; simp [inv_mul_cancel₀ (hκ i).ne']
            · simp [hij]
          rw [this, Matrix.mul_one, hPQ]
  let η' : Matrix (Fin n) (Fin n) ℝ := Pᵀ * η * P
  have hη'_sym : η'ᵀ = η' := by
    simp only [η', Matrix.transpose_mul, Matrix.transpose_transpose, hη, Matrix.mul_assoc]
  -- Rewrite the two terms in the principal basis `η' = Pᵀ η P`!
  have ht1 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      Fup f.op g h i k * h⁻¹ j l * η i j * η k l =
      (Fup f.op g h * η * h⁻¹ * η).trace := by
    have hη_s : ∀ a b, η b a = η a b := fun a b => by
      have := congrFun (congrFun hη a) b; simpa [Matrix.transpose_apply] using this
    have hbi_s : ∀ a b, h⁻¹ b a = h⁻¹ a b := fun a b => by
      have hbis : (h⁻¹)ᵀ = h⁻¹ := by rw [Matrix.transpose_nonsing_inv, hh_sym]
      have := congrFun (congrFun hbis a) b; simpa [Matrix.transpose_apply] using this
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    calc ∑ i, ∑ j, ∑ k, ∑ l, Fup f.op g h i k * h⁻¹ j l * η i j * η k l
        = ∑ i, ∑ l, ∑ j, ∑ k, Fup f.op g h i k * η k l * h⁻¹ l j * η j i := by
          -- Swap indices `(j, k, l)` → `(l, j, k)` using symmetries `η j i = η i j`, `h⁻¹ l j = h⁻¹ j l`!
          refine Finset.sum_congr rfl fun i _ => ?_
          calc ∑ j, ∑ k, ∑ l, Fup f.op g h i k * h⁻¹ j l * η i j * η k l
              = ∑ j, ∑ l, ∑ k, Fup f.op g h i k * h⁻¹ j l * η i j * η k l :=
                Finset.sum_congr rfl fun j _ => Finset.sum_comm
            _ = ∑ l, ∑ j, ∑ k, Fup f.op g h i k * h⁻¹ j l * η i j * η k l := Finset.sum_comm
            _ = ∑ l, ∑ j, ∑ k, Fup f.op g h i k * η k l * h⁻¹ l j * η j i := by
                refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ =>
                  Finset.sum_congr rfl fun k _ => ?_
                rw [hη_s i j, hbi_s j l]; ring
      _ = ∑ i, ∑ j, (∑ l, (∑ k, Fup f.op g h i k * η k l) * h⁻¹ l j) * η j i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
  have ht1' : (Fup f.op g h * η * h⁻¹ * η).trace =
      ∑ i : Fin n, ∑ j : Fin n, (f' i / κ j) * (η' i j) ^ 2 := by
    rw [hFup_eq, hbi]
    have htr : (P * Matrix.diagonal f' * Pᵀ * η * (P * Matrix.diagonal (fun i => (κ i)⁻¹) * Pᵀ) * η).trace =
        (Matrix.diagonal f' * η' * Matrix.diagonal (fun i => (κ i)⁻¹) * η').trace := by
      have h1 : P * Matrix.diagonal f' * Pᵀ * η * (P * Matrix.diagonal (fun i => (κ i)⁻¹) * Pᵀ) * η =
          P * (Matrix.diagonal f' * η' * Matrix.diagonal (fun i => (κ i)⁻¹) * Pᵀ * η) := by
        simp only [η', Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm P]
      simp only [η', Matrix.mul_assoc]
    rw [htr]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hη's : ∀ a b, η' b a = η' a b := fun a b => by
      have := congrFun (congrFun hη'_sym a) b; simpa [Matrix.transpose_apply] using this
    calc ∑ j : Fin n,
          (∑ k : Fin n, (∑ m : Fin n, (if i = m then f' i else 0) * η' m k) *
            (if k = j then (κ k)⁻¹ else 0)) * η' j i
        = ∑ j : Fin n, (f' i * η' i j * (κ j)⁻¹) * η' j i := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte]
            rw [Finset.sum_eq_single i]
            · simp
            · intro m _ hmi; simp [hmi.symm]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
          · intro k _ hkj; simp [hkj]
          · intro hj; exact (hj (Finset.mem_univ j)).elim
      _ = ∑ j : Fin n, (f' i / κ j) * (η' i j) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hη's i j, div_eq_mul_inv]; ring
  have ht2 : ∑ i : Fin n, ∑ j : Fin n, Fup f.op g h i j * η i j =
      ∑ i : Fin n, f' i * η' i i := by
    have h1 : ∑ i : Fin n, ∑ j : Fin n, Fup f.op g h i j * η i j = (Fup f.op g h * η).trace := by
      have hηs : ∀ i j, η j i = η i j := fun i j => by
        have := congrFun (congrFun hη i) j; simpa [Matrix.transpose_apply] using this
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hηs i j]
    rw [h1, hFup_eq]
    have htr : (P * Matrix.diagonal f' * Pᵀ * η).trace = (Matrix.diagonal f' * η').trace := by
      calc (P * Matrix.diagonal f' * Pᵀ * η).trace
          = (P * (Matrix.diagonal f' * Pᵀ * η)).trace := by simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal f' * Pᵀ * η * P).trace := Matrix.trace_mul_comm P _
        _ = (Matrix.diagonal f' * η').trace := by simp only [η', Matrix.mul_assoc]
    rw [htr]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  -- Combine both terms and discard non-diagonal terms `i ≠ j` (exact step from p. 1069)!
  have hmain :
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (Fup f.op g h i k * h⁻¹ j l -
          (f.op.bilinVal g h)⁻¹ * Fup f.op g h i j * Fup f.op g h k l) * η i j * η k l =
      (∑ i : Fin n, ∑ j : Fin n, (f' i / κ j) * (η' i j) ^ 2) -
        (∑ i : Fin n, f' i * η' i i) ^ 2 / f.op.Φ κ := by
    have hsplit :
        ∑ i, ∑ j, ∑ k, ∑ l,
          (Fup f.op g h i k * h⁻¹ j l -
            (f.op.bilinVal g h)⁻¹ * Fup f.op g h i j * Fup f.op g h k l) * η i j * η k l =
        (∑ i, ∑ j, ∑ k, ∑ l, Fup f.op g h i k * h⁻¹ j l * η i j * η k l) -
        (f.op.bilinVal g h)⁻¹ * (∑ i, ∑ j, Fup f.op g h i j * η i j) ^ 2 := by
      have hsq : (f.op.bilinVal g h)⁻¹ * (∑ i, ∑ j, Fup f.op g h i j * η i j) ^ 2 =
          ∑ i, ∑ j, ∑ k, ∑ l,
            (f.op.bilinVal g h)⁻¹ * Fup f.op g h i j * Fup f.op g h k l * η i j * η k l := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hsq]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [hsplit, ht1, ht1', ht2, hfval, div_eq_inv_mul]
  rw [hmain]
  have hdiag_le : ∑ i : Fin n, (f' i / κ i) * (η' i i) ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, (f' i / κ j) * (η' i j) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact Finset.single_le_sum
      (fun j _ => mul_nonneg (div_nonneg (hf' i).le (hκ j).le) (sq_nonneg _))
      (Finset.mem_univ i)
  have h14 := lemma_14_diag (η := fun i => η' i i) hκ hf' heuler (f.op_pos κ hκ)
  linarith

/-- Inequality `f b^{ij} ≥ f^{ij}` and **Eq. (5.13)** (p. 1071):
for `f` strictly monotone 1-homogeneous, `0 < p ≤ 1`, `F = f^p`, and any covector `v : Fin n → ℝ`:
`0 ≤ ∑ i r j, (((p * F + F) * b^{ir} - 2 * p * f^{p-1} * f^{ir}) * b_r^j) v_i v_j`. -/
theorem eq_5_13 (f : PosOneHomCurvatureFn n) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {g h : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef) (v : Fin n → ℝ) :
    let fv := f.op.bilinVal g h
    let Fv := fv ^ p
    let Fup_p := (p * fv ^ (p - 1)) • Fup f.op g h
    0 ≤ ∑ i : Fin n, ∑ r : Fin n, ∑ j : Fin n,
      (((∑ a : Fin n, ∑ c : Fin n, Fup_p a c * h a c) + Fv) * h⁻¹ i r - 2 * Fup_p i r) *
        (g * h⁻¹) r j * v i * v j := by
  intro fv Fv Fup_p
  have hh_sym : hᵀ = h := hh.isHermitian.eq
  have hg_sym : gᵀ = g := hg.isHermitian.eq
  obtain ⟨P, Q, κ, hκ, hQP, hPQ, hPgP, hPhP, hW⟩ := exists_simultaneous_diagonalization hg hh
  have hgi : g⁻¹ = P * Pᵀ := by
    apply Matrix.inv_eq_left_inv
    calc P * Pᵀ * g = P * (Pᵀ * g * P) * Q := by simp only [Matrix.mul_assoc, hPQ, Matrix.mul_one]
      _ = 1 := by rw [hPgP, Matrix.mul_one, hPQ]
  let f' : Fin n → ℝ := fun i => fderiv ℝ f.op.Φ κ (Pi.single i 1)
  have hf' : ∀ i, 0 < f' i := fun i => f.op_mono κ hκ i
  have hfv_eq : fv = f.op.Φ κ := by
    unfold fv OperatorCurvatureFn.bilinVal
    rw [matSym_eq_self hh_sym, hW, f.op.val_conj P Q _ hQP hPQ, f.op.val_diagonal]
  have hfv_pos : 0 < fv := by rw [hfv_eq]; exact f.op_pos κ hκ
  have heuler : fv = ∑ i : Fin n, f' i * κ i := by
    rw [hfv_eq]; exact (f.op.euler_one_homog hκ (f.op_hom κ hκ)).symm
  -- Note `Fup_p a c * h a c = p * fv^(p-1) * fv = p * Fv`!
  have hcontract : ∑ a : Fin n, ∑ c : Fin n, Fup_p a c * h a c = p * Fv := by
    have h1 : ∑ a : Fin n, ∑ c : Fin n, Fup_p a c * h a c =
        (p * fv ^ (p - 1)) * ∑ a : Fin n, ∑ c : Fin n, Fup f.op g h a c * h a c := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by simp [Fup_p, Matrix.smul_apply]; ring
    rw [h1, Fup_contract_h_eq f hg hh]
    show p * fv ^ (p - 1) * fv = p * fv ^ p
    have hrpow : fv ^ (p - 1) * fv = fv ^ p := by
      rw [← Real.rpow_add_one hfv_pos.ne', sub_add_cancel]
    rw [mul_assoc, hrpow]
  rw [hcontract]
  -- Express `b = h⁻¹`, `Fup f.op`, and `g * h⁻¹` in the principal basis `P`!
  have hFup_eq : Fup f.op g h = P * Matrix.diagonal f' * Pᵀ := by
    unfold Fup
    rw [matSym_eq_self hh_sym, hW, f.op.gradOp_conj P Q _ hQP hPQ, f.op.gradOp_diagonal hκ, hgi]
    calc P * Matrix.diagonal f' * Q * (P * Pᵀ)
        = P * Matrix.diagonal f' * (Q * P) * Pᵀ := by simp only [Matrix.mul_assoc]
      _ = P * Matrix.diagonal f' * Pᵀ := by rw [hQP, Matrix.mul_one]
  have hbi : h⁻¹ = P * Matrix.diagonal (fun i => (κ i)⁻¹) * Pᵀ := by
    apply Matrix.inv_eq_left_inv
    calc P * Matrix.diagonal (fun i => (κ i)⁻¹) * Pᵀ * h
        = P * Matrix.diagonal (fun i => (κ i)⁻¹) * (Pᵀ * h * P) * Q := by
          simp only [Matrix.mul_assoc, hPQ, Matrix.mul_one]
      _ = P * (Matrix.diagonal (fun i => (κ i)⁻¹) * Matrix.diagonal κ) * Q := by
          rw [hPhP]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          have : Matrix.diagonal (fun i => (κ i)⁻¹) * Matrix.diagonal κ = 1 := by
            ext i j; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
            by_cases hij : i = j
            · subst hij; simp [inv_mul_cancel₀ (hκ i).ne']
            · simp [hij]
          rw [this, Matrix.mul_one, hPQ]
  have hM : (((p * Fv + Fv) • h⁻¹ - (2 : ℝ) • Fup_p) * (g * h⁻¹)) =
      P * Matrix.diagonal (fun i =>
        (((p + 1) * Fv * (κ i)⁻¹ - 2 * p * fv ^ (p - 1) * f' i) * (κ i)⁻¹)) * Pᵀ := by
    have hPtg : Pᵀ * g * P = 1 := hPgP
    let D1 : Fin n → ℝ := fun i => (p + 1) * Fv * (κ i)⁻¹ - 2 * p * fv ^ (p - 1) * f' i
    have hleft : (p * Fv + Fv) • h⁻¹ - (2 : ℝ) • Fup_p = P * Matrix.diagonal D1 * Pᵀ := by
      rw [hbi, show Fup_p = (p * fv ^ (p - 1)) • (P * Matrix.diagonal f' * Pᵀ) by rw [← hFup_eq]]
      ext a b
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        smul_eq_mul, Matrix.transpose_apply, D1]
      simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    rw [hleft, hbi]
    calc P * Matrix.diagonal D1 * Pᵀ * (g * (P * Matrix.diagonal (fun i => (κ i)⁻¹) * Pᵀ))
        = P * Matrix.diagonal D1 * (Pᵀ * g * P) * Matrix.diagonal (fun i => (κ i)⁻¹) * Pᵀ := by
          simp only [Matrix.mul_assoc]
      _ = P * (Matrix.diagonal D1 * Matrix.diagonal (fun i => (κ i)⁻¹)) * Pᵀ := by
          rw [hPtg, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = P * Matrix.diagonal (fun i => D1 i * (κ i)⁻¹) * Pᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
  -- Evaluate the quadratic form using `Pᵀ * v`:
  let w : Fin n → ℝ := Pᵀ.mulVec v
  have hquad :
      ∑ i : Fin n, ∑ r : Fin n, ∑ j : Fin n,
        (((p * Fv + Fv) * h⁻¹ i r - 2 * Fup_p i r) * (g * h⁻¹) r j) * v i * v j =
      ∑ a : Fin n, (((p + 1) * Fv * (κ a)⁻¹ - 2 * p * fv ^ (p - 1) * f' a) * (κ a)⁻¹) * (w a) ^ 2 := by
    have hlhs : ∑ i : Fin n, ∑ r : Fin n, ∑ j : Fin n,
          (((p * Fv + Fv) * h⁻¹ i r - 2 * Fup_p i r) * (g * h⁻¹) r j) * v i * v j =
        dotProduct v ((((p * Fv + Fv) • h⁻¹ - (2 : ℝ) • Fup_p) * (g * h⁻¹)).mulVec v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hlhs, hM]
    let D : Fin n → ℝ := fun a => ((p + 1) * Fv * (κ a)⁻¹ - 2 * p * fv ^ (p - 1) * f' a) * (κ a)⁻¹
    change dotProduct v ((P * Matrix.diagonal D * Pᵀ).mulVec v) = ∑ a : Fin n, D a * (w a) ^ 2
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal, w]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hreord :
      ∑ i : Fin n, ∑ r : Fin n, ∑ j : Fin n,
        (((p * Fv + Fv) * h⁻¹ i r - 2 * Fup_p i r) * (g * h⁻¹) r j) * v i * v j =
      ∑ i : Fin n, ∑ r : Fin n, ∑ j : Fin n,
        ((p * Fv + Fv) * h⁻¹ i r - 2 * Fup_p i r) * (g * h⁻¹) r j * v i * v j := rfl
  rw [← hreord, hquad]
  refine Finset.sum_nonneg fun a _ => ?_
  -- Key inequality: `f' a * κ a ≤ fv`, so `f' a ≤ fv * (κ a)⁻¹`, and `2 * p ≤ p + 1`!
  have hfa_le : f' a * κ a ≤ fv := by
    rw [heuler]
    exact Finset.single_le_sum (fun i _ => mul_nonneg (hf' i).le (hκ i).le) (Finset.mem_univ a)
  have hcoeff : 0 ≤ (p + 1) * Fv * (κ a)⁻¹ - 2 * p * fv ^ (p - 1) * f' a := by
    have hrpow : Fv = fv ^ (p - 1) * fv := by
      show fv ^ p = fv ^ (p - 1) * fv
      rw [← Real.rpow_add_one hfv_pos.ne', sub_add_cancel]
    have hpow_pos : 0 < fv ^ (p - 1) := Real.rpow_pos_of_pos hfv_pos _
    have hle1 : f' a ≤ fv * (κ a)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (hκ a)]
      exact hfa_le
    rw [hrpow]
    have h1 : 2 * p * fv ^ (p - 1) * f' a ≤ 2 * p * fv ^ (p - 1) * (fv * (κ a)⁻¹) :=
      mul_le_mul_of_nonneg_left hle1 (by positivity)
    have h2 : 2 * p * fv ^ (p - 1) * (fv * (κ a)⁻¹) ≤ (p + 1) * (fv ^ (p - 1) * fv) * (κ a)⁻¹ := by
      have : 2 * p ≤ p + 1 := by linarith
      nlinarith [mul_pos (mul_pos hpow_pos hfv_pos) (inv_pos.mpr (hκ a))]
    linarith
  exact mul_nonneg (mul_nonneg hcoeff (inv_nonneg.mpr (hκ a).le)) (sq_nonneg _)

/-- **Urbas's inverse-concavity inequality (Eq. (5.3), p. 1068)** [27, p. 112]:
if `f̃(W) = 1 / f(W⁻¹)` is concave on `Γ_+`, then for all symmetric `η`:
`(f^{ij,kl} + 2 f^{ik} b^{jl}) η_{ij} η_{kl} ≥ 2 f⁻¹ (f^{ij} η_{ij})²`. -/
theorem eq_5_3_inverse_concave (f : PosOneHomCurvatureFn n)
    (hinv : ConcaveOn ℝ (posCone n) f.op.dualΦ)
    {g h η : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef) (hη : ηᵀ = η) :
    2 * (f.op.bilinVal g h)⁻¹ * (∑ i : Fin n, ∑ j : Fin n, Fup f.op g h i j * η i j) ^ 2 ≤
      Fhess f.op g h η η +
        2 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          Fup f.op g h i k * h⁻¹ j l * η i j * η k l := by
  have hh_sym : hᵀ = h := hh.isHermitian.eq
  obtain ⟨P, Q, κ, hκ, hQP, hPQ, hPgP, hPhP, hW⟩ := exists_simultaneous_diagonalization hg hh
  have hgi : g⁻¹ = P * Pᵀ := by
    apply Matrix.inv_eq_left_inv
    calc P * Pᵀ * g = P * (Pᵀ * g * P) * Q := by simp only [Matrix.mul_assoc, hPQ, Matrix.mul_one]
      _ = 1 := by rw [hPgP, Matrix.mul_one, hPQ]
  let D := Matrix.diagonal κ
  let μ : Fin n → ℝ := fun i => (κ i)⁻¹
  have hμ_pos : μ ∈ posCone n := fun i => inv_pos.mpr (hκ i)
  let η' : Matrix (Fin n) (Fin n) ℝ := Pᵀ * η * P
  have hη'_sym : η'ᵀ = η' := by
    simp only [η', Matrix.transpose_mul, Matrix.transpose_transpose, hη, Matrix.mul_assoc]
  have hD_unit : IsUnit D.det := by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (hκ i).ne')
  have hD_inv : D⁻¹ = Matrix.diagonal μ := by
    apply Matrix.inv_eq_right_inv
    ext i j; simp only [D, μ, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (hκ i).ne']
      · simp [hij]
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hf_pos : 0 < f.op.Φ κ := f.op_pos κ hκ
  have hf_val : f.op.bilinVal g h = f.op.Φ κ := by
    unfold OperatorCurvatureFn.bilinVal
    rw [matSym_eq_self hh_sym, hW, f.op.val_conj P Q _ hQP hPQ, f.op.val_diagonal]
  -- Apply `eq_5_3_dual_secondDeriv` at `D = diag κ` with `Y = η'`!
  let B : Matrix (Fin n) (Fin n) ℝ := D⁻¹ * η' * D⁻¹
  have hB_sym : Bᵀ = B := by
    simp only [B, hD_inv, Matrix.transpose_mul, Matrix.diagonal_transpose, hη'_sym, Matrix.mul_assoc]
  have h53 := f.op.eq_5_3_dual_secondDeriv hD_unit (f.op.diag_mem_Ω hκ)
    (by rw [f.op.val_diagonal]; exact hf_pos.ne') η'
  dsimp only at h53
  rw [hD_inv, f.op.val_diagonal] at h53
  -- Show `secondDirDeriv f.op.dualVal (diag μ) B ≤ 0` using concavity of `dualΦ`!
  have hdual_nonpos : secondDirDeriv f.op.dualVal (Matrix.diagonal μ) B ≤ 0 := by
    rw [f.op.secondDirDeriv_dualVal_diagonal hκ hκ hf_pos.ne' B]
    have h1 : secondDirDeriv f.op.dualΦ μ (Matrix.diag B) ≤ 0 :=
      secondDirDeriv_nonpos_of_concaveOn (isOpen_posCone n) hμ_pos
        (f.op.contDiffAt_dualΦ hκ hκ hf_pos.ne') hinv (Matrix.diag B)
    have h2 : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        f.op.dualOffDiagCoeff κ i j * B i j * B j i ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hc : f.op.dualOffDiagCoeff κ i j ≤ 0 :=
        f.op.dualOffDiagCoeff_nonpos_of_invConcave hinv hκ hκ hf_pos.ne' hij
      have hBs : B j i = B i j := by
        have := congrFun (congrFun hB_sym i) j; simpa [Matrix.transpose_apply] using this
      rw [hBs, mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg hc (mul_self_nonneg _)
    linarith
  have h53_le : 2 * (f.op.Φ κ)⁻¹ ^ 3 * fderiv ℝ f.op.val D η' ^ 2 -
      (f.op.Φ κ)⁻¹ ^ 2 * secondDirDeriv f.op.val D η' -
      2 * (f.op.Φ κ)⁻¹ ^ 2 * fderiv ℝ f.op.val D (η' * Matrix.diagonal μ * η') ≤ 0 := by
    have hBeq : Matrix.diagonal μ * η' * Matrix.diagonal μ = B := by simp [B, hD_inv]
    rw [hBeq] at h53
    linarith
  have hsq_pos : 0 < (f.op.Φ κ) ^ 2 := sq_pos_of_pos hf_pos
  have hmul := mul_le_mul_of_nonneg_left h53_le hsq_pos.le
  have hdiag_ineq : 2 * (f.op.Φ κ)⁻¹ * fderiv ℝ f.op.val D η' ^ 2 ≤
      secondDirDeriv f.op.val D η' + 2 * fderiv ℝ f.op.val D (η' * Matrix.diagonal μ * η') := by
    have hsimp : (f.op.Φ κ) ^ 2 *
        (2 * (f.op.Φ κ)⁻¹ ^ 3 * fderiv ℝ f.op.val D η' ^ 2 -
          (f.op.Φ κ)⁻¹ ^ 2 * secondDirDeriv f.op.val D η' -
          2 * (f.op.Φ κ)⁻¹ ^ 2 * fderiv ℝ f.op.val D (η' * Matrix.diagonal μ * η')) =
        2 * (f.op.Φ κ)⁻¹ * fderiv ℝ f.op.val D η' ^ 2 -
          secondDirDeriv f.op.val D η' -
          2 * fderiv ℝ f.op.val D (η' * Matrix.diagonal μ * η') := by
      field_simp [hf_pos.ne']
    linarith
  -- Identify each of the three terms with the coordinate expressions!
  have hconj : g⁻¹ * η = P * η' * Q := by
    calc g⁻¹ * η = P * Pᵀ * η * (P * Q) := by rw [hgi, hPQ, Matrix.mul_one]
      _ = P * (Pᵀ * η * P) * Q := by simp only [Matrix.mul_assoc]
  have hhess_eq : Fhess f.op g h η η = secondDirDeriv f.op.val D η' := by
    rw [Fhess_diag_eq_secondDirDeriv f.op hg hh, matSym_eq_self hh_sym, matSym_eq_self hη, hW,
      hconj, f.op.secondDirDeriv_val_conj (f.op.diag_mem_Ω hκ) hQP hPQ η']
  have hfirst_eq : ∑ i : Fin n, ∑ j : Fin n, Fup f.op g h i j * η i j =
      fderiv ℝ f.op.val D η' := by
    rw [← fderiv_bilinVal_eq_sum f.op hg hh hη,
      f.op.fderiv_bilinVal_apply (mem_Ω_of_posDef f.op hg hh) η,
      matSym_eq_self hh_sym, matSym_eq_self hη, hW, hconj,
      ← f.op.fderiv_val_apply (f.op.conj_mem_Ω (f.op.diag_mem_Ω hκ) hQP hPQ),
      f.op.fderiv_val_conj (f.op.diag_mem_Ω hκ) hQP hPQ η']
  have hquad_eq : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      Fup f.op g h i k * h⁻¹ j l * η i j * η k l =
      fderiv ℝ f.op.val D (η' * Matrix.diagonal μ * η') := by
    have hFup_eq : Fup f.op g h = P * f.op.gradOp D * Pᵀ := by
      unfold Fup
      rw [matSym_eq_self hh_sym, hW, f.op.gradOp_conj P Q D hQP hPQ, hgi]
      calc P * f.op.gradOp D * Q * (P * Pᵀ)
          = P * f.op.gradOp D * (Q * P) * Pᵀ := by simp only [Matrix.mul_assoc]
        _ = P * f.op.gradOp D * Pᵀ := by rw [hQP, Matrix.mul_one]
    have hbi : h⁻¹ = P * Matrix.diagonal μ * Pᵀ := by
      apply Matrix.inv_eq_left_inv
      calc P * Matrix.diagonal μ * Pᵀ * h
          = P * Matrix.diagonal μ * (Pᵀ * h * P) * Q := by
            simp only [Matrix.mul_assoc, hPQ, Matrix.mul_one]
        _ = P * (Matrix.diagonal μ * D) * Q := by rw [hPhP]; dsimp only [D]; simp only [Matrix.mul_assoc]
        _ = 1 := by
            have : Matrix.diagonal μ * D = 1 := by
              rw [← hD_inv]; exact Matrix.nonsing_inv_mul D hD_unit
            rw [this, Matrix.mul_one, hPQ]
    have htr_sum : ∑ i, ∑ j, ∑ k, ∑ l, Fup f.op g h i k * h⁻¹ j l * η i j * η k l =
        (Fup f.op g h * η * h⁻¹ * η).trace := by
      have hηs : ∀ a b, η b a = η a b := fun a b => by
        have := congrFun (congrFun hη a) b; simpa [Matrix.transpose_apply] using this
      have hbis : ∀ a b, h⁻¹ b a = h⁻¹ a b := fun a b => by
        have hT : (h⁻¹)ᵀ = h⁻¹ := by rw [Matrix.transpose_nonsing_inv, hh_sym]
        have := congrFun (congrFun hT a) b; simpa [Matrix.transpose_apply] using this
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc ∑ j, ∑ k, ∑ l, Fup f.op g h i k * h⁻¹ j l * η i j * η k l
          = ∑ j, ∑ l, ∑ k, Fup f.op g h i k * h⁻¹ j l * η i j * η k l :=
            Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ j, (∑ l, (∑ k, Fup f.op g h i k * η k l) * h⁻¹ l j) * η j i := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hηs i j, hbis j l]; ring
    rw [htr_sum, hFup_eq, hbi, f.op.fderiv_val_apply (f.op.diag_mem_Ω hκ)]
    have h1 : P * f.op.gradOp D * Pᵀ * η * (P * Matrix.diagonal μ * Pᵀ) * η =
        P * (f.op.gradOp D * η' * Matrix.diagonal μ * Pᵀ * η) := by
      simp only [η', Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm P]
    dsimp only [D, η']
    simp only [Matrix.mul_assoc]
  rw [hf_val, hfirst_eq, hhess_eq, hquad_eq]
  exact hdiag_ineq

/-! ## 4. Power Speed `F = (|α|/α) f^α` Derivatives & Remark 13 / Theorem 15 Bilinear Bounds -/

/-- For a positive 1-homogeneous curvature function `f` and `α ≠ 0`, construct the smooth operator
curvature function representing `F(κ) = (|α|/α) * f(κ)^α` (Eq. (5.4)). -/
def powerOp (f : PosOneHomCurvatureFn n) (α : ℝ) : OperatorCurvatureFn n (posCone n) where
  m := f.op.m
  ρ := fun z => realSgn α * (f.op.ρ z) ^ α
  Ω_ρ := f.op.Ω_ρ ∩ {z | 0 < f.op.ρ z}
  isOpen_Ω_ρ := isOpen_iff_mem_nhds.mpr fun z hz => by
    have hcont : ContinuousAt f.op.ρ z :=
      (f.op.ρ_smooth.contDiffAt (f.op.isOpen_Ω_ρ.mem_nhds hz.1)).continuousAt
    exact Filter.inter_mem (f.op.isOpen_Ω_ρ.mem_nhds hz.1)
      (hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hz.2))
  ρ_smooth := fun z hz => by
    have hcont : ContDiffAt ℝ ∞ f.op.ρ z := f.op.ρ_smooth.contDiffAt (f.op.isOpen_Ω_ρ.mem_nhds hz.1)
    have hrpow : ContDiffAt ℝ ∞ (fun t : ℝ => t ^ α) (f.op.ρ z) :=
      Real.contDiffAt_rpow_const_of_ne hz.2.ne'
    exact (contDiffAt_const.mul (hrpow.comp z hcont)).contDiffWithinAt
  mem_Ω_ρ := fun κ hκ => ⟨f.op.mem_Ω_ρ κ hκ, f.op_pos κ hκ⟩

theorem powerOp_bilinVal (f : PosOneHomCurvatureFn n) (α : ℝ) (g h : Matrix (Fin n) (Fin n) ℝ) :
    (powerOp f α).bilinVal g h = realSgn α * (f.op.bilinVal g h) ^ α := rfl

theorem powerOp_Φ (f : PosOneHomCurvatureFn n) (α : ℝ) (κ : Fin n → ℝ) :
    (powerOp f α).Φ κ = realSgn α * (f.op.Φ κ) ^ α := rfl

/-- **Eq. (5.5) (first derivative)**: for `F = (|α|/α) f^α` (`α ≠ 0`),
`F^{ij} = |α| f^{α - 1} f^{ij}`. -/
theorem eq_5_5_first (f : PosOneHomCurvatureFn n) {α : ℝ} (hα : α ≠ 0)
    {g h : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef) :
    Fup (powerOp f α) g h = (|α| * (f.op.bilinVal g h) ^ (α - 1)) • Fup f.op g h := by
  have hh_sym : hᵀ = h := hh.isHermitian.eq
  have hΩ_f : g⁻¹ * matSym h ∈ f.op.Ω := mem_Ω_of_posDef f.op hg hh
  have hΩ_p : g⁻¹ * matSym h ∈ (powerOp f α).Ω := mem_Ω_of_posDef (powerOp f α) hg hh
  have hf_pos : 0 < f.op.bilinVal g h := by
    obtain ⟨P, Q, κ, hκ, hQP, hPQ, _, _, hW⟩ := exists_simultaneous_diagonalization hg hh
    unfold OperatorCurvatureFn.bilinVal
    rw [matSym_eq_self hh_sym, hW, f.op.val_conj P Q _ hQP hPQ, f.op.val_diagonal]
    exact f.op_pos κ hκ
  -- Compare via `trace_mul_symBasis` on `symBasis i j`!
  ext i j
  rw [← trace_mul_symBasis (Fup_symm (powerOp f α) hg hh) i j,
    Matrix.smul_apply, smul_eq_mul, ← trace_mul_symBasis (Fup_symm f.op hg hh) i j]
  have htr_eq : ∀ (G : OperatorCurvatureFn n (posCone n)), g⁻¹ * matSym h ∈ G.Ω →
      (Fup G g h * symBasis i j).trace = fderiv ℝ (G.bilinVal g) h (symBasis i j) := fun G hG => by
    rw [G.fderiv_bilinVal_apply hG, matSym_symBasis, ← Matrix.mul_assoc]; rfl
  rw [htr_eq (powerOp f α) hΩ_p, htr_eq f.op hΩ_f]
  have hf_diff : DifferentiableAt ℝ (f.op.bilinVal g) h := by
    have hg_u : IsUnit g := (Matrix.isUnit_iff_isUnit_det g).mpr (isUnit_iff_ne_zero.mpr hg.det_pos.ne')
    exact ((f.op.contDiffAt_bilinVal hg_u hΩ_f).comp h
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hpow_d : HasDerivAt (fun t : ℝ => realSgn α * t ^ α)
      (realSgn α * (α * (f.op.bilinVal g h) ^ (α - 1))) (f.op.bilinVal g h) :=
    (Real.hasDerivAt_rpow_const (Or.inl hf_pos.ne')).const_mul (realSgn α)
  have hcomp : HasFDerivAt (fun H => (powerOp f α).bilinVal g H)
      ((realSgn α * (α * (f.op.bilinVal g h) ^ (α - 1))) • fderiv ℝ (f.op.bilinVal g) h) h :=
    hpow_d.comp_hasFDerivAt h hf_diff.hasFDerivAt
  rw [hcomp.fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hsgn : realSgn α * α = |α| := realSgn_mul_self_of_ne_zero hα
  calc realSgn α * (α * f.op.bilinVal g h ^ (α - 1)) * fderiv ℝ (f.op.bilinVal g) h (symBasis i j)
      = (realSgn α * α) * f.op.bilinVal g h ^ (α - 1) * fderiv ℝ (f.op.bilinVal g) h (symBasis i j) := by ring
    _ = |α| * f.op.bilinVal g h ^ (α - 1) * fderiv ℝ (f.op.bilinVal g) h (symBasis i j) := by rw [hsgn]

/-- **Eq. (5.5) (second derivative)**: for `F = (|α|/α) f^α` (`α ≠ 0`) and symmetric `X`:
`F^{ij,kl} X_{ij} X_{kl} = (α - 1) |α| f^{α - 2} (f^{ij} X_{ij})² + |α| f^{α - 1} f^{ij,kl} X_{ij} X_{kl}`. -/
theorem eq_5_5_second (f : PosOneHomCurvatureFn n) {α : ℝ} (hα : α ≠ 0)
    {g h X : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef) (hX : Xᵀ = X) :
    Fhess (powerOp f α) g h X X =
      (α - 1) * |α| * (f.op.bilinVal g h) ^ (α - 2) *
          (∑ i : Fin n, ∑ j : Fin n, Fup f.op g h i j * X i j) ^ 2 +
        |α| * (f.op.bilinVal g h) ^ (α - 1) * Fhess f.op g h X X := by
  have hh_sym : hᵀ = h := hh.isHermitian.eq
  have hΩ_f : g⁻¹ * matSym h ∈ f.op.Ω := mem_Ω_of_posDef f.op hg hh
  have hf_pos : 0 < f.op.bilinVal g h := by
    obtain ⟨P, Q, κ, hκ, hQP, hPQ, _, _, hW⟩ := exists_simultaneous_diagonalization hg hh
    unfold OperatorCurvatureFn.bilinVal
    rw [matSym_eq_self hh_sym, hW, f.op.val_conj P Q _ hQP hPQ, f.op.val_diagonal]
    exact f.op_pos κ hκ
  rw [Fhess_diag_eq_secondDirDeriv (powerOp f α) hg hh,
    Fhess_diag_eq_secondDirDeriv f.op hg hh,
    ← fderiv_bilinVal_eq_sum f.op hg hh hX,
    f.op.fderiv_bilinVal_apply hΩ_f X]
  let W := g⁻¹ * matSym h
  let Y := g⁻¹ * matSym X
  have hW_pos : 0 < f.op.val W := hf_pos
  have hsp := f.op.secondDirDeriv_speed_eq (p := α) (c := 1) hΩ_f hW_pos hα one_pos Y
  dsimp only at hsp
  have hfn_eq : (powerOp f α).val = fun M => realSgn α * 1 * f.op.val M ^ α := by
    ext M; simp [powerOp, OperatorCurvatureFn.val]
  rw [hfn_eq, hsp, f.op.fderiv_speed_apply hΩ_f hW_pos hα Y,
    ← f.op.fderiv_val_apply hΩ_f Y]
  -- Algebraic cleanup matching `(α - 1) |α| f^{α-2} (df)² + |α| f^{α-1} d²f`:
  have hsgn : realSgn α * α = |α| := realSgn_mul_self_of_ne_zero hα
  have hpow : (f.op.val W ^ (α - 1)) ^ 2 / f.op.val W ^ α = f.op.val W ^ (α - 2) := by
    rw [sq, ← Real.rpow_add hW_pos, ← Real.rpow_sub hW_pos]
    congr 1; ring
  have hpf : α * (realSgn α * f.op.val W ^ α) = |α| * f.op.val W ^ α := by
    calc α * (realSgn α * f.op.val W ^ α) = (realSgn α * α) * f.op.val W ^ α := by ring
      _ = |α| * f.op.val W ^ α := by rw [hsgn]
  have hden : |α| * f.op.val W ^ α ≠ 0 :=
    mul_ne_zero (abs_pos.mpr hα).ne' (Real.rpow_pos_of_pos hW_pos α).ne'
  rw [mul_one, mul_one]
  change |α| * f.op.val W ^ (α - 1) * secondDirDeriv f.op.val W Y +
      (α - 1) / (α * (realSgn α * f.op.val W ^ α)) *
        (|α| * f.op.val W ^ (α - 1) * fderiv ℝ f.op.val W Y) ^ 2 = _
  rw [hpf]
  have hfrac : (α - 1) / (|α| * f.op.val W ^ α) * (|α| * f.op.val W ^ (α - 1) * fderiv ℝ f.op.val W Y) ^ 2 =
      (α - 1) * |α| * f.op.val W ^ (α - 2) * fderiv ℝ f.op.val W Y ^ 2 := by
    calc (α - 1) / (|α| * f.op.val W ^ α) * (|α| * f.op.val W ^ (α - 1) * fderiv ℝ f.op.val W Y) ^ 2
        = (α - 1) * |α| * ((f.op.val W ^ (α - 1)) ^ 2 / f.op.val W ^ α) * fderiv ℝ f.op.val W Y ^ 2 := by
          field_simp [hden]
      _ = (α - 1) * |α| * f.op.val W ^ (α - 2) * fderiv ℝ f.op.val W Y ^ 2 := by rw [hpow]
  rw [hfrac]
  change |α| * f.op.val W ^ (α - 1) * secondDirDeriv f.op.val W Y +
      (α - 1) * |α| * f.op.val W ^ (α - 2) * fderiv ℝ f.op.val W Y ^ 2 = _
  have : f.op.bilinVal g h = f.op.val W := rfl
  rw [this]; ring

/-- **Eq. (5.12)** (Theorem 15, p. 1071): for `F = f^p` (`0 < p ≤ 1`) with `f` convex,
`F^{ij,kl} X_{ij} X_{kl} + ((1 - p)/p) F⁻¹ (F^{ij} X_{ij})² = p f^{p-1} f^{ij,kl} X_{ij} X_{kl} ≥ 0`. -/
theorem eq_5_12 (f : PosOneHomCurvatureFn n) {p : ℝ} (hp0 : 0 < p)
    {g h X : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef) (hX : Xᵀ = X) :
    let F := powerOp f p
    Fhess F g h X X +
      ((1 - p) / p) * (F.bilinVal g h)⁻¹ * (∑ i : Fin n, ∑ j : Fin n, Fup F g h i j * X i j) ^ 2 =
      p * (f.op.bilinVal g h) ^ (p - 1) * Fhess f.op g h X X := by
  intro F
  have hh_sym : hᵀ = h := hh.isHermitian.eq
  have hf_pos : 0 < f.op.bilinVal g h := by
    obtain ⟨P, Q, κ, hκ, hQP, hPQ, _, _, hW⟩ := exists_simultaneous_diagonalization hg hh
    unfold OperatorCurvatureFn.bilinVal
    rw [matSym_eq_self hh_sym, hW, f.op.val_conj P Q _ hQP hPQ, f.op.val_diagonal]
    exact f.op_pos κ hκ
  rw [eq_5_5_second f hp0.ne' hg hh hX, eq_5_5_first f hp0.ne' hg hh,
    powerOp_bilinVal, realSgn_pos_of_pos hp0, one_mul, abs_of_pos hp0]
  have hsum_Fup : ∑ i : Fin n, ∑ j : Fin n,
      ((p * f.op.bilinVal g h ^ (p - 1)) • Fup f.op g h) i j * X i j =
      p * f.op.bilinVal g h ^ (p - 1) * ∑ i : Fin n, ∑ j : Fin n, Fup f.op g h i j * X i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by simp [Matrix.smul_apply]; ring
  rw [hsum_Fup]
  have hpow : (f.op.bilinVal g h ^ (p - 1)) ^ 2 / f.op.bilinVal g h ^ p =
      f.op.bilinVal g h ^ (p - 2) := by
    rw [sq, ← Real.rpow_add hf_pos, ← Real.rpow_sub hf_pos]; congr 1; ring
  have hFp_ne : f.op.bilinVal g h ^ p ≠ 0 := (Real.rpow_pos_of_pos hf_pos p).ne'
  have hcancel : (1 - p) / p * (f.op.bilinVal g h ^ p)⁻¹ *
      (p * f.op.bilinVal g h ^ (p - 1) * ∑ i, ∑ j, Fup f.op g h i j * X i j) ^ 2 =
      (1 - p) * p * f.op.bilinVal g h ^ (p - 2) * (∑ i, ∑ j, Fup f.op g h i j * X i j) ^ 2 := by
    calc (1 - p) / p * (f.op.bilinVal g h ^ p)⁻¹ *
          (p * f.op.bilinVal g h ^ (p - 1) * ∑ i, ∑ j, Fup f.op g h i j * X i j) ^ 2
        = (1 - p) * p * ((f.op.bilinVal g h ^ (p - 1)) ^ 2 / f.op.bilinVal g h ^ p) *
            (∑ i, ∑ j, Fup f.op g h i j * X i j) ^ 2 := by
          field_simp [hp0.ne', hFp_ne]
      _ = (1 - p) * p * f.op.bilinVal g h ^ (p - 2) * (∑ i, ∑ j, Fup f.op g h i j * X i j) ^ 2 := by
          rw [hpow]
  rw [hcancel]
  ring

/-- **Eq. (5.6)** (Remark 13, p. 1068): for `f` inverse-concave, `α ≠ 0`, `F = (|α|/α) f^α`,
and `δ ≠ 0` such that `0 ≤ α + 1 - α / δ` (which holds for `δ ≥ α/(α+1)` when `α > 0`, and
for `δ ≤ α/(α+1)` when `-1 < α < 0` with `δ < 0`):
`0 ≤ (F^{ij,kl} + 2 b^{il} F^{jk} - (δF)⁻¹ F^{ij} F^{kl}) η_{ij} η_{kl}` for all symmetric `η`. -/
theorem eq_5_6_inverse_concave (f : PosOneHomCurvatureFn n)
    (hinv : ConcaveOn ℝ (posCone n) f.op.dualΦ)
    {α δ : ℝ} (hα : α ≠ 0) (hδ : δ ≠ 0) (hcond : 0 ≤ α + 1 - α / δ)
    {g h η : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef) (hη : ηᵀ = η) :
    let F := powerOp f α
    0 ≤ Fhess F g h η η +
      2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        h⁻¹ i l * Fup F g h j k * η i j * η k l) -
      (δ * F.bilinVal g h)⁻¹ * (∑ i : Fin n, ∑ j : Fin n, Fup F g h i j * η i j) ^ 2 := by
  intro F
  have hh_sym : hᵀ = h := hh.isHermitian.eq
  have hf_pos : 0 < f.op.bilinVal g h := by
    obtain ⟨P, Q, κ, hκ, hQP, hPQ, _, _, hW⟩ := exists_simultaneous_diagonalization hg hh
    unfold OperatorCurvatureFn.bilinVal
    rw [matSym_eq_self hh_sym, hW, f.op.val_conj P Q _ hQP hPQ, f.op.val_diagonal]
    exact f.op_pos κ hκ
  have hFup := eq_5_5_first f hα hg hh
  have hFhess := eq_5_5_second f hα hg hh hη
  have h53 := eq_5_3_inverse_concave f hinv hg hh hη
  -- Rewrite the `b^{il} F^{jk} η_{ij} η_{kl}` term using symmetry of `η` and `b`:
  have hquad_re :
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        h⁻¹ i l * Fup F g h j k * η i j * η k l =
      |α| * (f.op.bilinVal g h) ^ (α - 1) *
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          Fup f.op g h i k * h⁻¹ j l * η i j * η k l := by
    have hηs : ∀ a b, η b a = η a b := fun a b => by
      have := congrFun (congrFun hη a) b; simpa [Matrix.transpose_apply] using this
    rw [hFup, Finset.mul_sum]
    have hswap :
        ∑ i, ∑ j, ∑ k, ∑ l, h⁻¹ i l * ((|α| * f.op.bilinVal g h ^ (α - 1)) • Fup f.op g h) j k * η i j * η k l =
        ∑ j, ∑ i, ∑ k, ∑ l,
          (|α| * f.op.bilinVal g h ^ (α - 1)) * (Fup f.op g h j k * h⁻¹ i l * η j i * η k l) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [Matrix.smul_apply, smul_eq_mul, hηs i j]
      ring
    rw [hswap]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
  have hsum_Fup :
      ∑ i : Fin n, ∑ j : Fin n, Fup F g h i j * η i j =
      |α| * (f.op.bilinVal g h) ^ (α - 1) *
        ∑ i : Fin n, ∑ j : Fin n, Fup f.op g h i j * η i j := by
    rw [hFup, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by simp [Matrix.smul_apply]; ring
  rw [hFhess, hquad_re, hsum_Fup, powerOp_bilinVal]
  have hpow1 : (f.op.bilinVal g h ^ (α - 1)) ^ 2 / f.op.bilinVal g h ^ α =
      f.op.bilinVal g h ^ (α - 2) := by
    rw [sq, ← Real.rpow_add hf_pos, ← Real.rpow_sub hf_pos]; congr 1; ring
  have hpow2 : f.op.bilinVal g h ^ (α - 1) * (f.op.bilinVal g h)⁻¹ =
      f.op.bilinVal g h ^ (α - 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hf_pos]; congr 1; ring
  have hsgn_abs : |α| / realSgn α = α := by
    have h1 := realSgn_mul_self_of_ne_zero hα
    rw [div_eq_iff (realSgn_ne_zero α), mul_comm]
    exact h1.symm
  have hFp_ne : f.op.bilinVal g h ^ α ≠ 0 := (Real.rpow_pos_of_pos hf_pos α).ne'
  have hfac_pos : 0 < |α| * f.op.bilinVal g h ^ (α - 1) :=
    mul_pos (abs_pos.mpr hα) (Real.rpow_pos_of_pos hf_pos _)
  have hmul53 := mul_le_mul_of_nonneg_left h53 hfac_pos.le
  set S := ∑ i : Fin n, ∑ j : Fin n, Fup f.op g h i j * η i j
  have hterm3 : (δ * (realSgn α * f.op.bilinVal g h ^ α))⁻¹ *
      (|α| * f.op.bilinVal g h ^ (α - 1) * S) ^ 2 =
      (α / δ) * |α| * f.op.bilinVal g h ^ (α - 2) * S ^ 2 := by
    calc (δ * (realSgn α * f.op.bilinVal g h ^ α))⁻¹ *
          (|α| * f.op.bilinVal g h ^ (α - 1) * S) ^ 2
        = ((|α| / realSgn α) / δ) * |α| * ((f.op.bilinVal g h ^ (α - 1)) ^ 2 / f.op.bilinVal g h ^ α) * S ^ 2 := by
          field_simp [hδ, realSgn_ne_zero α, hFp_ne]
      _ = (α / δ) * |α| * f.op.bilinVal g h ^ (α - 2) * S ^ 2 := by rw [hsgn_abs, hpow1]
  have h53_lhs : |α| * f.op.bilinVal g h ^ (α - 1) *
      (2 * (f.op.bilinVal g h)⁻¹ * S ^ 2) =
      2 * |α| * f.op.bilinVal g h ^ (α - 2) * S ^ 2 := by
    calc |α| * f.op.bilinVal g h ^ (α - 1) * (2 * (f.op.bilinVal g h)⁻¹ * S ^ 2)
        = 2 * |α| * (f.op.bilinVal g h ^ (α - 1) * (f.op.bilinVal g h)⁻¹) * S ^ 2 := by ring
      _ = 2 * |α| * f.op.bilinVal g h ^ (α - 2) * S ^ 2 := by rw [hpow2]
  rw [hterm3]
  have hrem_nn : 0 ≤ (α + 1 - α / δ) * |α| * f.op.bilinVal g h ^ (α - 2) * S ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hcond (abs_nonneg α)) (Real.rpow_pos_of_pos hf_pos _).le)
      (sq_nonneg S)
  linarith

/-! ## 5. Properties of the Dual Curvature Function `f̃` (Gerhardt [11, Lemmas 2.2.12, 2.2.14]) -/

/-- Dual (inverse) curvature function `f̃(κ) = 1 / f(κ⁻¹)` (Eq. (5.2), p. 1068 & §6, p. 1074). -/
def dualCurv (f : PosOneHomCurvatureFn n) (κ : Fin n → ℝ) : ℝ :=
  (f.Φ (fun i => (κ i)⁻¹))⁻¹

/-- `f̃` is positive on `Γ_+`. -/
theorem dualCurv_pos (f : PosOneHomCurvatureFn n) {κ : Fin n → ℝ} (hκ : κ ∈ posCone n) :
    0 < dualCurv f κ :=
  inv_pos.mpr (f.pos (fun i => (κ i)⁻¹) (fun i => inv_pos.mpr (hκ i)))

/-- `f̃` is 1-homogeneous on `Γ_+`. -/
theorem dualCurv_hom (f : PosOneHomCurvatureFn n) {κ : Fin n → ℝ} (hκ : κ ∈ posCone n)
    {r : ℝ} (hr : 0 < r) :
    dualCurv f (r • κ) = r * dualCurv f κ := by
  unfold dualCurv
  have hinv : (fun i => ((r • κ) i)⁻¹) = r⁻¹ • (fun i => (κ i)⁻¹) := by
    ext i; simp [mul_comm]
  rw [hinv, f.hom (fun i => (κ i)⁻¹) (fun i => inv_pos.mpr (hκ i)) r⁻¹ (inv_pos.mpr hr)]
  rw [mul_inv, inv_inv]

/-- `f̃` is symmetric on `Γ_+`. -/
theorem dualCurv_symm (f : PosOneHomCurvatureFn n) :
    Invariant.SymmetricOn (posCone n) (dualCurv f) := by
  intro κ hκ σ
  unfold dualCurv
  congr 1
  exact f.symmetric (fun i => (κ i)⁻¹) (fun i => inv_pos.mpr (hκ i)) σ

/-- `f̃` is smooth on `Γ_+`. -/
theorem dualCurv_smooth (f : PosOneHomCurvatureFn n) :
    ContDiffOn ℝ ∞ (dualCurv f) (posCone n) := by
  intro κ hκ
  have hinv : ContDiffAt ℝ ∞ (fun x : Fin n → ℝ => fun i => (x i)⁻¹) κ :=
    contDiffAt_pi.mpr fun i =>
      (contDiffAt_inv ℝ (hκ i).ne').comp κ (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).contDiffAt
  have hf_at : ContDiffAt ℝ ∞ f.Φ (fun i => (κ i)⁻¹) :=
    f.smooth.contDiffAt ((isOpen_posCone n).mem_nhds (fun i => inv_pos.mpr (hκ i)))
  have hpos : f.Φ (fun i => (κ i)⁻¹) ≠ 0 :=
    (f.pos _ (fun i => inv_pos.mpr (hκ i))).ne'
  exact ((hf_at.comp κ hinv).inv hpos).contDiffWithinAt

/-- `f̃` is strictly monotone on `Γ_+`: `∂_i f̃(κ) = f(κ⁻¹)⁻² f_i(κ⁻¹) κ_i⁻² > 0`. -/
theorem dualCurv_mono (f : PosOneHomCurvatureFn n) {κ : Fin n → ℝ} (hκ : κ ∈ posCone n) (i : Fin n) :
    0 < fderiv ℝ (dualCurv f) κ (Pi.single i 1) := by
  let μ : Fin n → ℝ := fun a => (κ a)⁻¹
  have hμ : μ ∈ posCone n := fun a => inv_pos.mpr (hκ a)
  have heq : dualCurv f =ᶠ[𝓝 κ] f.op.dualΦ := by
    filter_upwards [(isOpen_posCone n).mem_nhds hκ] with x hx
    unfold dualCurv OperatorCurvatureFn.dualΦ
    rw [f.op_eq (fun a => inv_pos.mpr (hx a))]
  rw [heq.fderiv_eq]
  have hκ_eq : κ = fun a => (μ a)⁻¹ := by ext a; simp [μ]
  rw [hκ_eq, f.op.fderiv_dualΦ_single hμ hμ (f.op_pos μ hμ).ne' i]
  exact mul_pos (mul_pos (sq_pos_of_pos (inv_pos.mpr (f.op_pos μ hμ))) (f.op_mono μ hμ i))
    (sq_pos_of_pos (hμ i))

/-- Pointwise monotonicity of `f` on `Γ_+`: if `x ≤ y` coordinatewise in `Γ_+`, then `f x ≤ f y`. -/
theorem monotone_of_pos_fderiv (f : CurvatureFn n) {x y : Fin n → ℝ}
    (hx : x ∈ posCone n) (hy : y ∈ posCone n) (hle : ∀ i, x i ≤ y i) :
    f.Φ x ≤ f.Φ y := by
  let γ : ℝ → Fin n → ℝ := fun t => (1 - t) • x + t • y
  let g : ℝ → ℝ := f.Φ ∘ γ
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ posCone n := fun t ht =>
    convex_posCone n hx hy (by linarith [ht.2]) ht.1 (by ring)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (fderiv ℝ f.Φ (γ t) (y - x)) t := fun t ht => by
    have hfd : DifferentiableAt ℝ f.Φ (γ t) :=
      (f.smooth.contDiffAt ((isOpen_posCone n).mem_nhds (hmem t ht))).differentiableAt (by simp)
    have hline : HasDerivAt γ (y - x) t := by
      have h1 : HasDerivAt (fun s : ℝ => (1 - s) • x) (-x) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).smul_const x
      have h2 : HasDerivAt (fun s : ℝ => s • y) y t := by
        simpa using (hasDerivAt_id t).smul_const y
      convert h1.fun_add h2 using 1; abel
    exact hfd.hasFDerivAt.comp_hasDerivAt t hline
  have hcont : ContinuousOn g (Set.Icc 0 1) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (Set.Ioo 0 1) := fun t ht =>
    (hderiv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
  have hnn : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ deriv g t := fun t ht => by
    rw [(hderiv t ⟨ht.1.le, ht.2.le⟩).deriv]
    have hvec : y - x = ∑ i : Fin n, (y i - x i) • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hvec, map_sum]
    exact Finset.sum_nonneg fun i _ => by
      rw [map_smul, smul_eq_mul]
      exact mul_nonneg (sub_nonneg.mpr (hle i)) (f.mono (γ t) (hmem t ⟨ht.1.le, ht.2.le⟩) i).le
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont
    (by rwa [interior_Icc]) (by rwa [interior_Icc])
  have h01 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simpa [g, γ] using h01

/-- **Gerhardt [11, Lemma 2.2.14]**: If `f` is strictly monotone, 1-homogeneous, and convex on `Γ_+`,
then the dual curvature function `f̃(κ) = 1 / f(κ⁻¹)` is **concave** on `Γ_+`. -/
theorem dualCurv_concave (f : PosOneHomCurvatureFn n) (hconv : ConvexOn ℝ (posCone n) f.Φ) :
    ConcaveOn ℝ (posCone n) (dualCurv f) := by
  refine ⟨convex_posCone n, fun κ hκ μ hμ a b ha hb hab => ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases eq_or_lt_of_le hb with rfl | hb'
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  let A := dualCurv f κ
  let B := dualCurv f μ
  have hA : 0 < A := dualCurv_pos f hκ
  have hB : 0 < B := dualCurv_pos f hμ
  let C := a * A + b * B
  have hC : 0 < C := by positivity
  let θ := a * A / C
  let θ' := b * B / C
  have hθ0 : 0 ≤ θ := by positivity
  have hθ'0 : 0 ≤ θ' := by positivity
  have hθsum : θ + θ' = 1 := by dsimp only [θ, θ', C]; field_simp [hC.ne']
  let u : Fin n → ℝ := A⁻¹ • κ
  let v : Fin n → ℝ := B⁻¹ • μ
  have hu : u ∈ posCone n := fun i => mul_pos (inv_pos.mpr hA) (hκ i)
  have hv : v ∈ posCone n := fun i => mul_pos (inv_pos.mpr hB) (hμ i)
  have hfu : f.Φ (fun i => (u i)⁻¹) = 1 := by
    have h1 := dualCurv_hom f hκ (inv_pos.mpr hA)
    have h2 : dualCurv f u = 1 := by
      dsimp only [u]; rw [h1]; exact inv_mul_cancel₀ hA.ne'
    exact inv_eq_one.mp h2
  have hfv : f.Φ (fun i => (v i)⁻¹) = 1 := by
    have h1 := dualCurv_hom f hμ (inv_pos.mpr hB)
    have h2 : dualCurv f v = 1 := by
      dsimp only [v]; rw [h1]; exact inv_mul_cancel₀ hB.ne'
    exact inv_eq_one.mp h2
  have hcomb : C⁻¹ • (a • κ + b • μ) = θ • u + θ' • v := by
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, u, v, θ, θ']
    field_simp [hA.ne', hB.ne', hC.ne']
  have hinv_le : ∀ i, ((θ • u + θ' • v) i)⁻¹ ≤ (θ • (fun j => (u j)⁻¹) + θ' • (fun j => (v j)⁻¹)) i := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hui : 0 < u i := hu i
    have hvi : 0 < v i := hv i
    have hden : 0 < θ * u i + θ' * v i := by
      have : 0 < θ := div_pos (mul_pos ha' hA) hC
      positivity
    rw [inv_le_iff_one_le_mul₀' hden]
    have hsq : 0 ≤ θ * θ' * (u i - v i) ^ 2 / (u i * v i) := by positivity
    have hid : (θ * u i + θ' * v i) * (θ * (u i)⁻¹ + θ' * (v i)⁻¹) - 1 =
        θ * θ' * (u i - v i) ^ 2 / (u i * v i) := by
      have hθ' : θ' = 1 - θ := by linarith
      field_simp [hui.ne', hvi.ne']
      rw [hθ']
      ring
    linarith
  have hθuv_pos : θ • u + θ' • v ∈ posCone n := convex_posCone n hu hv hθ0 hθ'0 hθsum
  have hinv_pos : (fun i => ((θ • u + θ' • v) i)⁻¹) ∈ posCone n := fun i => inv_pos.mpr (hθuv_pos i)
  have hlin_pos : θ • (fun j => (u j)⁻¹) + θ' • (fun j => (v j)⁻¹) ∈ posCone n :=
    convex_posCone n (fun i => inv_pos.mpr (hu i)) (fun i => inv_pos.mpr (hv i)) hθ0 hθ'0 hθsum
  have hmono_le := monotone_of_pos_fderiv f.toCurvatureFn hinv_pos hlin_pos hinv_le
  have hconv_le := hconv.2 (fun i => inv_pos.mpr (hu i)) (fun i => inv_pos.mpr (hv i)) hθ0 hθ'0 hθsum
  rw [smul_eq_mul, smul_eq_mul, hfu, hfv, mul_one, mul_one, hθsum] at hconv_le
  have hf_le_one : f.Φ (fun i => ((θ • u + θ' • v) i)⁻¹) ≤ 1 := le_trans hmono_le hconv_le
  have hdual_ge_one : 1 ≤ dualCurv f (θ • u + θ' • v) := by
    unfold dualCurv
    exact one_le_inv₀ (f.pos _ hinv_pos) |>.mpr hf_le_one
  have hhom := dualCurv_hom f (convex_posCone n hκ hμ ha hb hab) (inv_pos.mpr hC)
  rw [hcomb] at hhom
  have hge : C ≤ dualCurv f (a • κ + b • μ) := by
    have h1 : 1 ≤ C⁻¹ * dualCurv f (a • κ + b • μ) := by rwa [← hhom]
    have h2 := mul_le_mul_of_nonneg_left h1 hC.le
    rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at h2
  simpa [C, A, B, smul_eq_mul] using hge

/-- **Lower bound for convex symmetric 1-homogeneous `f`**:
`f(x) ≥ (f(1, ..., 1) / n) * ∑ x_i` for all `x ∈ Γ_+` (averaging over `S_n`). -/
theorem convex_symm_ge_avg (hn : 1 ≤ n) (f : PosOneHomCurvatureFn n)
    (hconv : ConvexOn ℝ (posCone n) f.Φ) {x : Fin n → ℝ} (hx : x ∈ posCone n) :
    (f.Φ (fun _ => 1) / (n : ℝ)) * (∑ i : Fin n, x i) ≤ f.Φ x := by
  let S := (Finset.univ : Finset (Equiv.Perm (Fin n)))
  have hcard_pos : 0 < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
  let w : Equiv.Perm (Fin n) → ℝ := fun _ => (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹
  have hw0 : ∀ σ ∈ S, 0 ≤ w σ := fun _ _ => inv_nonneg.mpr hcard_pos.le
  have hw1 : ∑ σ ∈ S, w σ = 1 := by
    simp [S, w]
  have hmem : ∀ σ ∈ S, x ∘ σ ∈ posCone n := fun σ _ i => hx (σ i)
  have hjensen := hconv.map_sum_le hw0 hw1 hmem
  have hrhs : ∑ σ ∈ S, w σ • f.Φ (x ∘ σ) = f.Φ x := by
    have h1 : ∀ σ ∈ S, w σ • f.Φ (x ∘ σ) = w σ * f.Φ x := fun σ _ => by
      rw [smul_eq_mul, f.symmetric x hx σ]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, hw1, one_mul]
  have havg : ∑ σ ∈ S, w σ • (x ∘ σ) = ((∑ j : Fin n, x j) / (n : ℝ)) • (fun _ : Fin n => (1 : ℝ)) := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, mul_one, w]
    -- `∑ σ : Perm (Fin n), x (σ i) = (n - 1)! * ∑ j, x j`, so dividing by `n!` gives `(∑ j, x j) / n`!
    have hsum_perm : ∑ σ : Equiv.Perm (Fin n), x (σ i) =
        ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) / (n : ℝ)) * ∑ j : Fin n, x j := by
      -- Sum over all `i' : Fin n`: by symmetry `∑ σ, x (σ i')` is independent of `i'`!
      have hindep : ∀ i' : Fin n, ∑ σ : Equiv.Perm (Fin n), x (σ i') =
          ∑ σ : Equiv.Perm (Fin n), x (σ i) := fun i' => by
        let τ := Equiv.swap i i'
        exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => by simp [τ]
      have htot : (n : ℝ) * ∑ σ : Equiv.Perm (Fin n), x (σ i) =
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ j : Fin n, x j := by
        calc (n : ℝ) * ∑ σ : Equiv.Perm (Fin n), x (σ i)
            = ∑ i' : Fin n, ∑ σ : Equiv.Perm (Fin n), x (σ i') := by
              simp_rw [hindep]; simp [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ σ : Equiv.Perm (Fin n), ∑ i' : Fin n, x (σ i') := Finset.sum_comm
          _ = ∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n, x j :=
              Finset.sum_congr rfl fun σ _ => Equiv.sum_comp σ x
          _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ j : Fin n, x j := by
              simp [Finset.sum_const, nsmul_eq_mul]
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      field_simp [hn_ne]
      linarith
    rw [← Finset.mul_sum]
    change (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), x (σ i) = _
    rw [hsum_perm]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp [hcard_pos.ne', hn_ne]
  rw [hrhs, havg] at hjensen
  have hsum_pos : 0 < (∑ j : Fin n, x j) / (n : ℝ) := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact div_pos (Finset.sum_pos (fun j _ => hx j) hne) hn_pos
  rw [f.hom (fun _ => 1) (fun _ => zero_lt_one) _ hsum_pos] at hjensen
  have : f.Φ (fun _ => 1) / (n : ℝ) * ∑ i : Fin n, x i =
      (∑ j : Fin n, x j) / (n : ℝ) * f.Φ (fun _ => 1) := by ring
  linarith

/-- **Gerhardt [11, Lemma 2.2.12]**: `f̃(κ) ≤ (n / f(1, ..., 1)) * κ_i` for every `i`, so `f̃`
vanishes continuously on the boundary `∂Γ_+`. -/
theorem dualCurv_le_coord (hn : 1 ≤ n) (f : PosOneHomCurvatureFn n)
    (hconv : ConvexOn ℝ (posCone n) f.Φ) {κ : Fin n → ℝ} (hκ : κ ∈ posCone n) (i : Fin n) :
    dualCurv f κ ≤ ((n : ℝ) / f.Φ (fun _ => 1)) * κ i := by
  have hinv_pos : (fun j => (κ j)⁻¹) ∈ posCone n := fun j => inv_pos.mpr (hκ j)
  have hf1_pos : 0 < f.Φ (fun _ => 1) := f.pos (fun _ => 1) (fun _ => zero_lt_one)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hge := convex_symm_ge_avg hn f hconv hinv_pos
  have hterm : (κ i)⁻¹ ≤ ∑ j : Fin n, (κ j)⁻¹ :=
    Finset.single_le_sum (fun j _ => (inv_pos.mpr (hκ j)).le) (Finset.mem_univ i)
  have hlow : (f.Φ (fun _ => 1) / (n : ℝ)) * (κ i)⁻¹ ≤ f.Φ (fun j => (κ j)⁻¹) :=
    le_trans (mul_le_mul_of_nonneg_left hterm (div_nonneg hf1_pos.le hn_pos.le)) hge
  have hlow_pos : 0 < (f.Φ (fun _ => 1) / (n : ℝ)) * (κ i)⁻¹ :=
    mul_pos (div_pos hf1_pos hn_pos) (inv_pos.mpr (hκ i))
  unfold dualCurv
  have hinv_le := inv_anti₀ hlow_pos hlow
  refine le_trans hinv_le (le_of_eq ?_)
  field_simp [hf1_pos.ne', hn_pos.ne', (hκ i).ne']

theorem dualCurv_vanishes_on_boundary (hn : 1 ≤ n) (f : PosOneHomCurvatureFn n)
    (hconv : ConvexOn ℝ (posCone n) f.Φ) {κ₀ : Fin n → ℝ} {i : Fin n} (h0 : κ₀ i = 0) :
    Tendsto (dualCurv f) (𝓝[posCone n] κ₀) (𝓝 0) := by
  refine squeeze_zero' (g := fun κ : Fin n → ℝ => ((n : ℝ) / f.Φ (fun _ => 1)) * κ i) ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with κ hκ
    exact (dualCurv_pos f hκ).le
  · filter_upwards [self_mem_nhdsWithin] with κ hκ
    exact dualCurv_le_coord hn f hconv hκ i
  · have hcont : Continuous (fun κ : Fin n → ℝ => ((n : ℝ) / f.Φ (fun _ => 1)) * κ i) :=
      continuous_const.mul (continuous_apply i)
    have hlim := hcont.continuousAt (x := κ₀) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := posCone n))
    simpa [h0] using hlim

/-- Construct the dual `PosOneHomCurvatureFn n` for any `PosOneHomCurvatureFn n`. -/
def dualCurvFn (f : PosOneHomCurvatureFn n) : PosOneHomCurvatureFn n where
  Φ := dualCurv f
  smooth := dualCurv_smooth f
  symmetric := dualCurv_symm f
  mono := fun _ hκ i => dualCurv_mono f hκ i
  pos := fun _ hκ => dualCurv_pos f hκ
  hom := fun _ hκ _ hr => dualCurv_hom f hκ hr

/-! ## 6. Commutation Symmetries of `F^{ij}` with `g, h` & Mean Curvature Operators `F = φ(H)` -/

/-- Simultaneous diagonalization implies `g * F^{··} * h` is symmetric (`g_{ik} F^{km} h_{mj}` is symmetric in `i, j`). -/
theorem g_mul_Fup_mul_h_symm (F : OperatorCurvatureFn n (posCone n))
    {g h : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef) :
    (g * Fup F g h * h)ᵀ = g * Fup F g h * h := by
  have hh_sym : hᵀ = h := hh.isHermitian.eq
  obtain ⟨P, Q, κ, hκ, hQP, hPQ, hPgP, hPhP, hW⟩ := exists_simultaneous_diagonalization hg hh
  have hgi : g⁻¹ = P * Pᵀ := by
    apply Matrix.inv_eq_left_inv
    calc P * Pᵀ * g = P * (Pᵀ * g * P) * Q := by simp only [Matrix.mul_assoc, hPQ, Matrix.mul_one]
      _ = 1 := by rw [hPgP, Matrix.mul_one, hPQ]
  let f' : Fin n → ℝ := fun i => fderiv ℝ F.Φ κ (Pi.single i 1)
  have hFup_eq : Fup F g h = P * Matrix.diagonal f' * Pᵀ := by
    unfold Fup
    rw [matSym_eq_self hh_sym, hW, F.gradOp_conj P Q _ hQP hPQ, F.gradOp_diagonal hκ, hgi]
    calc P * Matrix.diagonal f' * Q * (P * Pᵀ)
        = P * Matrix.diagonal f' * (Q * P) * Pᵀ := by simp only [Matrix.mul_assoc]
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
  have hprod : g * Fup F g h * h = Qᵀ * Matrix.diagonal (fun i => f' i * κ i) * Q := by
    rw [hFup_eq, hg_eq, hh_eq]
    calc Qᵀ * Q * (P * Matrix.diagonal f' * Pᵀ) * (Qᵀ * Matrix.diagonal κ * Q)
        = Qᵀ * (Q * P) * Matrix.diagonal f' * (Pᵀ * Qᵀ) * Matrix.diagonal κ * Q := by
          simp only [Matrix.mul_assoc]
      _ = Qᵀ * (Matrix.diagonal f' * Matrix.diagonal κ) * Q := by
          rw [hQP, hPQt, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Qᵀ * Matrix.diagonal (fun i => f' i * κ i) * Q := by
          rw [Matrix.diagonal_mul_diagonal]
  rw [hprod]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Simultaneous diagonalization implies `h * F^{··} * h * g⁻¹ * h` is symmetric. -/
theorem h_mul_Fup_mul_h2_symm (F : OperatorCurvatureFn n (posCone n))
    {g h : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef) :
    (h * Fup F g h * h * g⁻¹ * h)ᵀ = h * Fup F g h * h * g⁻¹ * h := by
  have hh_sym : hᵀ = h := hh.isHermitian.eq
  obtain ⟨P, Q, κ, hκ, hQP, hPQ, hPgP, hPhP, hW⟩ := exists_simultaneous_diagonalization hg hh
  have hgi : g⁻¹ = P * Pᵀ := by
    apply Matrix.inv_eq_left_inv
    calc P * Pᵀ * g = P * (Pᵀ * g * P) * Q := by simp only [Matrix.mul_assoc, hPQ, Matrix.mul_one]
      _ = 1 := by rw [hPgP, Matrix.mul_one, hPQ]
  let f' : Fin n → ℝ := fun i => fderiv ℝ F.Φ κ (Pi.single i 1)
  have hFup_eq : Fup F g h = P * Matrix.diagonal f' * Pᵀ := by
    unfold Fup
    rw [matSym_eq_self hh_sym, hW, F.gradOp_conj P Q _ hQP hPQ, F.gradOp_diagonal hκ, hgi]
    calc P * Matrix.diagonal f' * Q * (P * Pᵀ)
        = P * Matrix.diagonal f' * (Q * P) * Pᵀ := by simp only [Matrix.mul_assoc]
      _ = P * Matrix.diagonal f' * Pᵀ := by rw [hQP, Matrix.mul_one]
  have hh_eq : h = Qᵀ * Matrix.diagonal κ * Q := by
    calc h = (P * Q)ᵀ * h * (P * Q) := by rw [hPQ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      _ = Qᵀ * (Pᵀ * h * P) * Q := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Qᵀ * Matrix.diagonal κ * Q := by rw [hPhP]
  have hPQt : Pᵀ * Qᵀ = 1 := by rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one]
  have hprod : h * Fup F g h * h * g⁻¹ * h =
      Qᵀ * Matrix.diagonal (fun i => κ i * f' i * κ i * κ i) * Q := by
    rw [hFup_eq, hh_eq, hgi]
    calc Qᵀ * Matrix.diagonal κ * Q * (P * Matrix.diagonal f' * Pᵀ) *
          (Qᵀ * Matrix.diagonal κ * Q) * (P * Pᵀ) * (Qᵀ * Matrix.diagonal κ * Q)
        = Qᵀ * Matrix.diagonal κ * (Q * P) * Matrix.diagonal f' * (Pᵀ * Qᵀ) *
          Matrix.diagonal κ * (Q * P) * (Pᵀ * Qᵀ) * Matrix.diagonal κ * Q := by
          simp only [Matrix.mul_assoc]
      _ = Qᵀ * (((Matrix.diagonal κ * Matrix.diagonal f') * Matrix.diagonal κ) * Matrix.diagonal κ) * Q := by
          rw [hQP, hPQt, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = Qᵀ * Matrix.diagonal (fun i => κ i * f' i * κ i * κ i) * Q := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  rw [hprod]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Mean curvature function `H(κ) = ∑ i, κ i` as a `PosOneHomCurvatureFn n` (for `n ≥ 1`). -/
def meanCurvFn (hn : 1 ≤ n) : PosOneHomCurvatureFn n where
  Φ := fun κ => ∑ i : Fin n, κ i
  smooth := (ContDiff.sum fun i _ => contDiff_apply ℝ (fun _ : Fin n => ℝ) i).contDiffOn
  symmetric := fun κ _ σ => Equiv.sum_comp σ κ
  mono := fun κ _ i => by
    let L : (Fin n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      ({ toFun := fun v => ∑ j : Fin n, v j
         map_add' := fun u v => Finset.sum_add_distrib
         map_smul' := fun c v => by simp [Finset.mul_sum] } : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    have hL : HasFDerivAt (fun x : Fin n → ℝ => ∑ j : Fin n, x j) L κ := L.hasFDerivAt
    rw [hL.fderiv]
    simp [L, Pi.single_apply]
  pos := fun κ hκ => Finset.sum_pos (fun i _ => hκ i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  hom := fun κ _ r _ => by simp [Finset.mul_sum]

theorem meanCurvFn_convex (hn : 1 ≤ n) : ConvexOn ℝ (posCone n) (meanCurvFn hn).Φ := by
  refine ⟨convex_posCone n, fun x _ y _ a b _ _ _ => ?_⟩
  simp only [meanCurvFn, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  exact le_rfl

theorem meanCurvFn_op_bilinVal (hn : 1 ≤ n) {g h : Matrix (Fin n) (Fin n) ℝ}
    (hg : g.PosDef) (hh : h.PosDef) :
    (meanCurvFn hn).op.bilinVal g h = (g⁻¹ * h).trace := by
  have hh_sym : hᵀ = h := hh.isHermitian.eq
  obtain ⟨P, Q, κ, hκ, hQP, hPQ, _, _, hW⟩ := exists_simultaneous_diagonalization hg hh
  unfold OperatorCurvatureFn.bilinVal
  rw [matSym_eq_self hh_sym, hW, (meanCurvFn hn).op.val_conj P Q _ hQP hPQ,
    (meanCurvFn hn).op.val_diagonal, (meanCurvFn hn).op_eq hκ]
  rw [Matrix.trace_mul_comm _ Q, ← Matrix.mul_assoc, hQP, Matrix.one_mul, Matrix.trace_diagonal]
  rfl

theorem meanCurvFn_op_Fup (hn : 1 ≤ n) {g h : Matrix (Fin n) (Fin n) ℝ}
    (hg : g.PosDef) (hh : h.PosDef) :
    Fup (meanCurvFn hn).op g h = g⁻¹ := by
  have hh_sym : hᵀ = h := hh.isHermitian.eq
  obtain ⟨P, Q, κ, hκ, hQP, hPQ, hPgP, _, hW⟩ := exists_simultaneous_diagonalization hg hh
  have hgi : g⁻¹ = P * Pᵀ := by
    apply Matrix.inv_eq_left_inv
    calc P * Pᵀ * g = P * (Pᵀ * g * P) * Q := by simp only [Matrix.mul_assoc, hPQ, Matrix.mul_one]
      _ = 1 := by rw [hPgP, Matrix.mul_one, hPQ]
  have hf' : ∀ i : Fin n, fderiv ℝ (meanCurvFn hn).op.Φ κ (Pi.single i 1) = 1 := fun i => by
    have hev : (meanCurvFn hn).op.Φ =ᶠ[𝓝 κ] (meanCurvFn hn).Φ := by
      filter_upwards [(isOpen_posCone n).mem_nhds hκ] with x hx
      exact (meanCurvFn hn).op_eq hx
    rw [hev.fderiv_eq (𝕜 := ℝ)]
    let L : (Fin n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      ({ toFun := fun v => ∑ j : Fin n, v j
         map_add' := fun u v => Finset.sum_add_distrib
         map_smul' := fun c v => by simp [Finset.mul_sum] } : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    have hL : HasFDerivAt (fun x : Fin n → ℝ => ∑ j : Fin n, x j) L κ := L.hasFDerivAt
    change fderiv ℝ (fun x : Fin n → ℝ => ∑ j : Fin n, x j) κ (Pi.single i 1) = 1
    rw [hL.fderiv]
    simp [L, Pi.single_apply]
  unfold Fup
  rw [matSym_eq_self hh_sym, hW, (meanCurvFn hn).op.gradOp_conj P Q _ hQP hPQ,
    (meanCurvFn hn).op.gradOp_diagonal hκ, hgi]
  have hdiag1 : Matrix.diagonal (fun i => fderiv ℝ (meanCurvFn hn).op.Φ κ (Pi.single i 1)) = 1 := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, hf']
  rw [hdiag1, Matrix.mul_one]
  calc P * Q * (P * Pᵀ) = P * (Q * P) * Pᵀ := by simp only [Matrix.mul_assoc]
    _ = P * Pᵀ := by rw [hQP, Matrix.mul_one]

theorem meanCurvFn_op_Fhess (hn : 1 ≤ n) {g h : Matrix (Fin n) (Fin n) ℝ}
    (hg : g.PosDef) (hh : h.PosDef) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    Fhess (meanCurvFn hn).op g h X Y = 0 := by
  have hpos_near : ∀ᶠ H in 𝓝 h, (matSym H).PosDef := by
    have hh_sym : matSym h = h := matSym_eq_self hh.isHermitian.eq
    let S : Set (Fin n → ℝ) := Metric.sphere (0 : Fin n → ℝ) 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := by
      refine ⟨Pi.single ⟨0, by omega⟩ (1 : ℝ), ?_⟩
      simp [S, Pi.norm_single]
    have hcont_q : Continuous (fun v : Fin n → ℝ => dotProduct v (h.mulVec v)) := by
      unfold dotProduct Matrix.mulVec
      fun_prop
    obtain ⟨v₀, hv₀S, hv₀_min⟩ := hS_comp.exists_isMinOn hS_ne hcont_q.continuousOn
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0; simp [S, h0] at hv₀S
    let m : ℝ := dotProduct v₀ (h.mulVec v₀)
    have hm_pos : 0 < m := by
      have := (Matrix.posDef_iff_dotProduct_mulVec.mp hh).2 hv₀_ne
      simpa [m, star_trivial] using this
    let ε : ℝ := m / ((n : ℝ) ^ 2 + 1)
    have hε_pos : 0 < ε := by positivity
    let matSymCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun H => matSym H
          map_add' := fun A B => by ext a b; simp [matSym]; ring
          map_smul' := fun c A => by ext a b; simp [matSym]; ring }
    have hcont_mat : Continuous (fun H : Matrix (Fin n) (Fin n) ℝ => matSym H - h) :=
      matSymCLM.continuous.sub continuous_const
    have hU : ∀ᶠ H in 𝓝 h, ∀ i j : Fin n, |(matSym H - h) i j| < ε := by
      have h1 : ∀ i j : Fin n, ∀ᶠ H in 𝓝 h, |(matSym H - h) i j| < ε := fun i j => by
        have hc : ContinuousAt (fun H : Matrix (Fin n) (Fin n) ℝ => |(matSym H - h) i j|) h :=
          ((continuous_apply j).comp ((continuous_apply i).comp hcont_mat)).abs.continuousAt
        have h0 : |(matSym h - h) i j| < ε := by simp [hh_sym, hε_pos]
        exact hc.eventually (gt_mem_nhds h0)
      exact Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => h1 i j
    filter_upwards [hU] with H hH
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨matSym_transpose H, fun v hv => ?_⟩
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : Fin n → ℝ := (‖v‖⁻¹) • v
    have huS : u ∈ S := by
      simp [S, u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
    have hu_coord : ∀ i : Fin n, |u i| ≤ 1 := fun i => by
      calc |u i| = ‖u i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖u‖ := norm_le_pi_norm u i
        _ = 1 := by simpa [S] using huS
    have hquad_u : 0 < dotProduct u ((matSym H).mulVec u) := by
      have hm_le : m ≤ dotProduct u (h.mulVec u) := hv₀_min huS
      have hdiff : |dotProduct u ((matSym H).mulVec u) - dotProduct u (h.mulVec u)| ≤ (n : ℝ) ^ 2 * ε := by
        have heq : dotProduct u ((matSym H).mulVec u) - dotProduct u (h.mulVec u) =
            ∑ i : Fin n, ∑ j : Fin n, u i * (matSym H - h) i j * u j := by
          simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [heq]
        calc |∑ i : Fin n, ∑ j : Fin n, u i * (matSym H - h) i j * u j|
            ≤ ∑ i : Fin n, |∑ j : Fin n, u i * (matSym H - h) i j * u j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, |u i * (matSym H - h) i j * u j| :=
              Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ε := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_mul]
              have h1 : |u i| * |(matSym H - h) i j| ≤ 1 * ε :=
                mul_le_mul (hu_coord i) (hH i j).le (abs_nonneg _) zero_le_one
              have h2 : |u i| * |(matSym H - h) i j| * |u j| ≤ (1 * ε) * 1 :=
                mul_le_mul h1 (hu_coord j) (abs_nonneg _) (by positivity)
              linarith
          _ = (n : ℝ) ^ 2 * ε := by simp [sq]; ring
      have hlt_m : (n : ℝ) ^ 2 * ε < m := by
        dsimp only [ε]
        have hd : 0 < (n : ℝ) ^ 2 + 1 := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hd]
        nlinarith
      linarith [(abs_le.mp hdiff).1]
    have hscale : dotProduct v ((matSym H).mulVec v) = ‖v‖ ^ 2 * dotProduct u ((matSym H).mulVec u) := by
      simp only [u, dotProduct, Matrix.mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [hv_pos.ne']
    have hpos_v : 0 < dotProduct v ((matSym H).mulVec v) := by
      rw [hscale]; exact mul_pos (sq_pos_of_pos hv_pos) hquad_u
    simpa [star_trivial, dotProduct, Matrix.mulVec, mul_comm] using hpos_v
  have hev : (fun H => fderiv ℝ ((meanCurvFn hn).op.bilinVal g) H X) =ᶠ[𝓝 h]
      fun _ => (g⁻¹ * matSym X).trace := by
    filter_upwards [hpos_near] with H hH
    have hΩ : g⁻¹ * matSym H ∈ (meanCurvFn hn).op.Ω := by
      have := mem_Ω_of_posDef (meanCurvFn hn).op hg hH
      rwa [matSym_eq_self (matSym_transpose H)] at this
    rw [(meanCurvFn hn).op.fderiv_bilinVal_apply hΩ X, ← Matrix.mul_assoc]
    have hFup : Fup (meanCurvFn hn).op g H = g⁻¹ := by
      have h1 := meanCurvFn_op_Fup hn hg hH
      unfold Fup at h1 ⊢
      rwa [matSym_eq_self (matSym_transpose H)] at h1
    change (Fup (meanCurvFn hn).op g H * matSym X).trace = _
    rw [hFup]
  unfold Fhess
  rw [hev.fderiv_eq (𝕜 := ℝ), fderiv_const_apply]
  rfl

theorem meanCurvFn_op_trFdot (hn : 1 ≤ n) {g h : Matrix (Fin n) (Fin n) ℝ}
    (hg : g.PosDef) (hh : h.PosDef) :
    trFdot (meanCurvFn hn).op g h = (n : ℝ) := by
  unfold trFdot
  rw [meanCurvFn_op_Fup hn hg hh]
  have hg_unit : IsUnit g.det := isUnit_iff_ne_zero.mpr hg.det_pos.ne'
  rw [Matrix.mul_nonsing_inv g hg_unit, Matrix.trace_one, Fintype.card_fin]

/-- Smooth scalar function of mean curvature `F = φ(H)` (`m = 1`, `ρ(z) = φ(z 0)`) for Lemma 10 and Theorem 16. -/
def scalarMeanCurvOp (n : ℕ) (hn : 1 ≤ n) (φ : ℝ → ℝ) (hφ : ContDiffOn ℝ ∞ φ (Set.Ioi 0)) :
    OperatorCurvatureFn n (posCone n) where
  m := 1
  ρ := fun z => φ (z (⟨0, by omega⟩ : Fin 1))
  Ω_ρ := {z | 0 < z (⟨0, by omega⟩ : Fin 1)}
  isOpen_Ω_ρ := isOpen_lt continuous_const (continuous_apply (⟨0, by omega⟩ : Fin 1))
  ρ_smooth := fun z hz =>
    (hφ.contDiffAt (isOpen_Ioi.mem_nhds hz)).comp z
      (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) (⟨0, by omega⟩ : Fin 1)).contDiffAt |>.contDiffWithinAt
  mem_Ω_ρ := fun κ hκ => by
    change 0 < ∑ i : Fin n, κ i ^ (0 + 1)
    simpa using Finset.sum_pos (fun i _ => hκ i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

theorem scalarMeanCurvOp_val (hn : 1 ≤ n) (φ : ℝ → ℝ) (hφ : ContDiffOn ℝ ∞ φ (Set.Ioi 0))
    (M : Matrix (Fin n) (Fin n) ℝ) :
    (scalarMeanCurvOp n hn φ hφ).val M = φ M.trace := by
  simp [scalarMeanCurvOp, OperatorCurvatureFn.val, powerSumMatMap, powerSumMat]

theorem scalarMeanCurvOp_bilinVal (hn : 1 ≤ n) (φ : ℝ → ℝ) (hφ : ContDiffOn ℝ ∞ φ (Set.Ioi 0))
    {g h : Matrix (Fin n) (Fin n) ℝ} (hh : hᵀ = h) :
    (scalarMeanCurvOp n hn φ hφ).bilinVal g h = φ (g⁻¹ * h).trace := by
  unfold OperatorCurvatureFn.bilinVal
  rw [matSym_eq_self hh, scalarMeanCurvOp_val]

theorem scalarMeanCurvOp_Fup (hn : 1 ≤ n) (φ : ℝ → ℝ) (hφ : ContDiffOn ℝ ∞ φ (Set.Ioi 0))
    {g h : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef) :
    Fup (scalarMeanCurvOp n hn φ hφ) g h = (deriv φ (g⁻¹ * h).trace) • g⁻¹ := by
  have hh_sym : hᵀ = h := hh.isHermitian.eq
  have hgsym : gᵀ = g := hg.isHermitian.eq
  have hgi_sym : (g⁻¹)ᵀ = g⁻¹ := by rw [Matrix.transpose_nonsing_inv, hgsym]
  have hH_pos : 0 < (g⁻¹ * h).trace := by
    obtain ⟨P, Q, κ, hκ, hQP, _, _, _, hW⟩ := exists_simultaneous_diagonalization hg hh
    rw [hW, Matrix.trace_mul_comm _ Q, ← Matrix.mul_assoc, hQP, Matrix.one_mul, Matrix.trace_diagonal]
    exact Finset.sum_pos (fun i _ => hκ i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hΩ := mem_Ω_of_posDef (scalarMeanCurvOp n hn φ hφ) hg hh
  ext i j
  rw [← trace_mul_symBasis (Fup_symm (scalarMeanCurvOp n hn φ hφ) hg hh) i j,
    Matrix.smul_apply, smul_eq_mul, ← trace_mul_symBasis hgi_sym i j]
  have htr_eq : (Fup (scalarMeanCurvOp n hn φ hφ) g h * symBasis i j).trace =
      fderiv ℝ ((scalarMeanCurvOp n hn φ hφ).bilinVal g) h (symBasis i j) := by
    rw [(scalarMeanCurvOp n hn φ hφ).fderiv_bilinVal_apply hΩ, matSym_symBasis, ← Matrix.mul_assoc]
    rfl
  rw [htr_eq]
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun H => (g⁻¹ * matSym H).trace
        map_add' := fun A B => by
          have : matSym (A + B) = matSym A + matSym B := by
            ext a b; simp [matSym]; ring
          rw [this, Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun c A => by
          have : matSym (c • A) = c • matSym A := by
            ext a b; simp [matSym]; ring
          rw [this, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
  have hfun : (scalarMeanCurvOp n hn φ hφ).bilinVal g = φ ∘ L := by
    funext H; exact scalarMeanCurvOp_val hn φ hφ (g⁻¹ * matSym H)
  have hφ_d : HasDerivAt φ (deriv φ (L h)) (L h) :=
    ((hφ.contDiffAt (isOpen_Ioi.mem_nhds (by simpa [L, matSym_eq_self hh_sym] using hH_pos))).differentiableAt
      (by simp)).hasDerivAt
  have hcomp : HasFDerivAt (φ ∘ L) (deriv φ (L h) • L) h :=
    hφ_d.comp_hasFDerivAt h L.hasFDerivAt
  rw [hfun, hcomp.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, L, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, matSym_eq_self hh_sym, matSym_symBasis]

theorem scalarMeanCurvOp_Fhess (hn : 1 ≤ n) (φ : ℝ → ℝ) (hφ : ContDiffOn ℝ ∞ φ (Set.Ioi 0))
    {g h : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef)
    (X Y : Matrix (Fin n) (Fin n) ℝ) :
    Fhess (scalarMeanCurvOp n hn φ hφ) g h X Y =
      deriv (deriv φ) (g⁻¹ * h).trace * (g⁻¹ * matSym X).trace * (g⁻¹ * matSym Y).trace := by
  have hh_sym : hᵀ = h := hh.isHermitian.eq
  have hH_pos : 0 < (g⁻¹ * h).trace := by
    obtain ⟨P, Q, κ, hκ, hQP, _, _, _, hW⟩ := exists_simultaneous_diagonalization hg hh
    rw [hW, Matrix.trace_mul_comm _ Q, ← Matrix.mul_assoc, hQP, Matrix.one_mul, Matrix.trace_diagonal]
    exact Finset.sum_pos (fun i _ => hκ i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun H => (g⁻¹ * matSym H).trace
        map_add' := fun A B => by
          have : matSym (A + B) = matSym A + matSym B := by ext a b; simp [matSym]; ring
          rw [this, Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun c A => by
          have : matSym (c • A) = c • matSym A := by ext a b; simp [matSym]; ring
          rw [this, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
  have hfun : (scalarMeanCurvOp n hn φ hφ).bilinVal g = φ ∘ L := by
    funext H; exact scalarMeanCurvOp_val hn φ hφ (g⁻¹ * matSym H)
  have hLh_pos : 0 < L h := by simpa [L, matSym_eq_self hh_sym] using hH_pos
  have hev : (fun H => fderiv ℝ ((scalarMeanCurvOp n hn φ hφ).bilinVal g) H X) =ᶠ[𝓝 h]
      fun H => deriv φ (L H) * L X := by
    have hmem : ∀ᶠ H in 𝓝 h, 0 < L H :=
      L.continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds hLh_pos)
    filter_upwards [hmem] with H hLH
    have hφ_d : HasDerivAt φ (deriv φ (L H)) (L H) :=
      ((hφ.contDiffAt (isOpen_Ioi.mem_nhds hLH)).differentiableAt (by simp)).hasDerivAt
    have hcomp : HasFDerivAt (φ ∘ L) (deriv φ (L H) • L) H :=
      hφ_d.comp_hasFDerivAt H L.hasFDerivAt
    rw [hfun, hcomp.fderiv]
    simp [smul_eq_mul]
  unfold Fhess
  rw [hev.fderiv_eq (𝕜 := ℝ)]
  have hφ'_sm : ContDiffOn ℝ ∞ (deriv φ) (Set.Ioi 0) :=
    hφ.deriv_of_isOpen isOpen_Ioi (by simp)
  have hφ'_d : HasDerivAt (deriv φ) (deriv (deriv φ) (L h)) (L h) :=
    ((hφ'_sm.contDiffAt (isOpen_Ioi.mem_nhds hLh_pos)).differentiableAt (by simp)).hasDerivAt
  have hcomp : HasFDerivAt (fun H => deriv φ (L H) * L X)
      ((deriv (deriv φ) (L h) * L X) • L) h :=
    (hφ'_d.mul_const (L X)).comp_hasFDerivAt h L.hasFDerivAt
  rw [hcomp.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, L, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, matSym_eq_self hh_sym]

theorem scalarMeanCurvOp_FhessComp (hn : 1 ≤ n) (φ : ℝ → ℝ) (hφ : ContDiffOn ℝ ∞ φ (Set.Ioi 0))
    {g h : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef) (i j k l : Fin n) :
    FhessComp (scalarMeanCurvOp n hn φ hφ) g h i j k l =
      deriv (deriv φ) (g⁻¹ * h).trace * g⁻¹ i j * g⁻¹ k l := by
  have hgsym : gᵀ = g := hg.isHermitian.eq
  have hgi_sym : (g⁻¹)ᵀ = g⁻¹ := by rw [Matrix.transpose_nonsing_inv, hgsym]
  unfold FhessComp
  rw [scalarMeanCurvOp_Fhess hn φ hφ hg hh, matSym_symBasis, matSym_symBasis,
    trace_mul_symBasis hgi_sym i j, trace_mul_symBasis hgi_sym k l]

theorem scalarMeanCurvOp_trFdot (hn : 1 ≤ n) (φ : ℝ → ℝ) (hφ : ContDiffOn ℝ ∞ φ (Set.Ioi 0))
    {g h : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef) :
    trFdot (scalarMeanCurvOp n hn φ hφ) g h = (n : ℝ) * deriv φ (g⁻¹ * h).trace := by
  unfold trFdot
  rw [scalarMeanCurvOp_Fup hn φ hφ hg hh]
  have hg_unit : IsUnit g.det := isUnit_iff_ne_zero.mpr hg.det_pos.ne'
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_nonsing_inv g hg_unit,
    Matrix.trace_one, Fintype.card_fin]
  ring

/-! ## 7. Infinitesimal Conjugation Invariance (`dF(W)([A, W]) = 0` & `d²F(W)([A, W], B) + dF(W)([A, B]) = 0`) -/

/-- Infinitesimal similarity invariance of `F.val`: `dF(W)(A * W - W * A) = 0` for all `W ∈ F.Ω` and all `A`. -/
theorem fderiv_val_commutator (F : OperatorCurvatureFn n (posCone n))
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ F.Ω) (A : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ F.val W (A * W - W * A) = 0 := by
  let P : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => 1 + t • A
  have hP0 : P 0 = 1 := by simp [P]
  have h1_inv : (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  let dP : ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) A
  have hP_fd : HasFDerivAt P dP (0 : ℝ) := by
    have h1 : HasFDerivAt (fun t : ℝ => t • A) dP (0 : ℝ) :=
      (hasFDerivAt_id (0 : ℝ)).smul_const A
    simpa [P] using (hasFDerivAt_const (1 : Matrix (Fin n) (Fin n) ℝ) (0 : ℝ)).fun_add h1
  have h1_unit : IsUnit (1 : Matrix (Fin n) (Fin n) ℝ).det := by simp
  have hinv_fd := hasFDerivAt_matrix_inv (n := n) (g := 1) h1_unit
  rw [← hP0] at hinv_fd
  have hPinv_fd := hinv_fd.comp (0 : ℝ) hP_fd
  let rMulW : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M * W
        map_add' := fun M₁ M₂ => Matrix.add_mul M₁ M₂ W
        map_smul' := fun c M => Matrix.smul_mul c M W }
  have hPW_fd := rMulW.hasFDerivAt.comp (0 : ℝ) hP_fd
  have hconj_fd := ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).hasFDerivAt.comp (0 : ℝ)
    hPW_fd).clm_apply hPinv_fd
  have hdet_near : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (P t).det := by
    have hcont : ContinuousAt (fun t => (P t).det) 0 :=
      (continuous_id.matrix_det).continuousAt.comp hP_fd.continuousAt
    have hne0 : (P 0).det ≠ 0 := by simp [hP0]
    exact (hcont.eventually (isOpen_ne.mem_nhds hne0)).mono fun t ht => isUnit_iff_ne_zero.mpr ht
  have hev : (fun t => F.val (P t * W * (P t)⁻¹)) =ᶠ[𝓝 (0 : ℝ)] fun _ => F.val W := by
    filter_upwards [hdet_near] with t ht
    exact F.val_conj (P t) (P t)⁻¹ W (Matrix.nonsing_inv_mul _ ht) (Matrix.mul_nonsing_inv _ ht)
  have hF_diff : DifferentiableAt ℝ F.val W := (F.contDiffAt_val hW).differentiableAt (by simp)
  have hW0 : P 0 * W * (P 0)⁻¹ = W := by simp [hP0, h1_inv]
  have hF_fd : HasFDerivAt F.val (fderiv ℝ F.val W) (P 0 * W * (P 0)⁻¹) := by
    rw [hW0]; exact hF_diff.hasFDerivAt
  have hcomp := hF_fd.comp (0 : ℝ) hconj_fd
  have h0 : fderiv ℝ (fun t => F.val (P t * W * (P t)⁻¹)) (0 : ℝ) (1 : ℝ) = 0 := by
    rw [hev.fderiv_eq (𝕜 := ℝ), fderiv_const_apply]; rfl
  have hcomp_eq : fderiv ℝ (fun t => F.val (P t * W * (P t)⁻¹)) (0 : ℝ) = _ := hcomp.fderiv
  rw [hcomp_eq] at h0
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_add, Pi.add_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Function.comp_apply, rMulW, hP0, h1_inv, Matrix.one_mul, Matrix.mul_one, dP,
    Matrix.mul_neg] at h0
  rw [add_comm] at h0
  simpa [← sub_eq_add_neg] using h0

/-- Second-order infinitesimal similarity invariance of `F.val`:
`d²F(W)(A * W - W * A, B) + dF(W)(A * B - B * A) = 0` for all `W ∈ F.Ω` and all `A, B`. -/
theorem fderiv2_val_commutator (F : OperatorCurvatureFn n (posCone n))
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ F.Ω) (A B : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ (fderiv ℝ F.val) W (A * W - W * A) B + fderiv ℝ F.val W (A * B - B * A) = 0 := by
  let P : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => 1 + t • A
  have hP0 : P 0 = 1 := by simp [P]
  have h1_inv : (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  let dP : ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) A
  have hP_fd : HasFDerivAt P dP (0 : ℝ) := by
    have h1 : HasFDerivAt (fun t : ℝ => t • A) dP (0 : ℝ) :=
      (hasFDerivAt_id (0 : ℝ)).smul_const A
    simpa [P] using (hasFDerivAt_const (1 : Matrix (Fin n) (Fin n) ℝ) (0 : ℝ)).fun_add h1
  have h1_unit : IsUnit (1 : Matrix (Fin n) (Fin n) ℝ).det := by simp
  have hinv_fd := hasFDerivAt_matrix_inv (n := n) (g := 1) h1_unit
  rw [← hP0] at hinv_fd
  have hPinv_fd := hinv_fd.comp (0 : ℝ) hP_fd
  let rMul (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => X * M
        map_add' := fun X₁ X₂ => Matrix.add_mul X₁ X₂ M
        map_smul' := fun c X => Matrix.smul_mul c X M }
  have hconjW_fd := ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).hasFDerivAt.comp (0 : ℝ)
    ((rMul W).hasFDerivAt.comp (0 : ℝ) hP_fd)).clm_apply hPinv_fd
  have hconjB_fd := ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).hasFDerivAt.comp (0 : ℝ)
    ((rMul B).hasFDerivAt.comp (0 : ℝ) hP_fd)).clm_apply hPinv_fd
  have hdet_near : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (P t).det := by
    have hcont : ContinuousAt (fun t => (P t).det) 0 :=
      (continuous_id.matrix_det).continuousAt.comp hP_fd.continuousAt
    have hne0 : (P 0).det ≠ 0 := by simp [hP0]
    exact (hcont.eventually (isOpen_ne.mem_nhds hne0)).mono fun t ht => isUnit_iff_ne_zero.mpr ht
  have hev : (fun t => fderiv ℝ F.val (P t * W * (P t)⁻¹) (P t * B * (P t)⁻¹)) =ᶠ[𝓝 (0 : ℝ)]
      fun _ => fderiv ℝ F.val W B := by
    filter_upwards [hdet_near] with t ht
    exact F.fderiv_val_conj hW (Matrix.nonsing_inv_mul _ ht) (Matrix.mul_nonsing_inv _ ht) B
  have hF2 : ContDiffAt ℝ 2 F.val W := (F.contDiffAt_val hW).of_le (by simp)
  have hF1 : DifferentiableAt ℝ (fderiv ℝ F.val) W :=
    (hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hW0 : P 0 * W * (P 0)⁻¹ = W := by simp [hP0, h1_inv]
  have hF1_fd : HasFDerivAt (fderiv ℝ F.val) (fderiv ℝ (fderiv ℝ F.val) W) (P 0 * W * (P 0)⁻¹) := by
    rw [hW0]; exact hF1.hasFDerivAt
  have hd1 := hF1_fd.comp (0 : ℝ) hconjW_fd
  have hprod := hd1.clm_apply hconjB_fd
  have h0 : fderiv ℝ (fun t => fderiv ℝ F.val (P t * W * (P t)⁻¹) (P t * B * (P t)⁻¹)) (0 : ℝ) (1 : ℝ) = 0 := by
    rw [hev.fderiv_eq (𝕜 := ℝ), fderiv_const_apply]; rfl
  have hprod_eq : fderiv ℝ (fun t => fderiv ℝ F.val (P t * W * (P t)⁻¹) (P t * B * (P t)⁻¹)) (0 : ℝ) = _ :=
    hprod.fderiv
  rw [hprod_eq] at h0
  simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.smulRight_apply, Function.comp_apply,
    ContinuousLinearMap.id_apply, one_smul, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, rMul, dP, hP0, h1_inv, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_neg, add_comm (-(W * A)), add_comm (-(B * A)), ← sub_eq_add_neg] at h0
  linarith

end CurvatureInequalities

end HarnackSphere

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import HarnackFlows.Geometry.FlowCalculus
import HarnackFlows.PDE.ParabolicMP
import HarnackSphere.CurvatureFn

/-!
# Space-Form Hypersurface Flow Geometry and Section 2 Identities (BIS1 §2)

This module formalizes the geometric framework and §2 preliminaries of
Bryan–Ivaki–Scheuer (*Harnack inequalities for evolving hypersurfaces on the sphere*,
Comm. Anal. Geom. 26 (2018), 1047–1077):

1. **Chart-space partial derivative calculus** on `(Fin n → ℝ) × ℝ`:
   `pd i`, `pt`, linearity/product/quotient/power rules, Schwarz symmetry (`pd_comm`, `pt_pd_comm`),
   smoothness of matrix inversion via Cramer's rule, and local extremum derivative/Hessian signs.
2. **Ambient space-form geometry (`HasConstSectCurv gN c`) and `ChartFlow n gN c`**:
   immersion `x`, unit normal `ν`, tangent frame `xi`, velocity `xt = -F ν`, ambient covariant
   derivatives `Di`, `Dt`, induced metric `gMat`, inverse `ginv`, second fundamental form `hMat`,
   inverse `bMat`, Weingarten tensor `hMix`, Christoffel symbols `Γ`, curvature operator tensors
   `Fval`, `Fup_c`, `Fhess_c`, `trF`, `Hval`, `normA2`, Weingarten formula, Gauss formula, and
   ambient torsion-free / curvature commutators.
3. **Intrinsic covariant calculus and §2 identities**:
   covariant derivatives `∇₁`, `∇₂`, `∇₃`, `∇_cov`, `∇₂_cov`, `∇_02`, `∇₂_02`, `∇_20`, `∇_11`;
   linearized operator `□ = F^{ij} ∇²_{ij}` (**Eq. (2.3)**) and product rule (**Eq. (2.4)**);
   metric compatibility (`∇ g = 0`, `∇ g⁻¹ = 0`); intrinsic Riemann curvature `R_op` and **Ricci
   identities (2.1)–(2.2)**; **Gauss equation** and **Codazzi equation**; and the covariant chain
   rules **Eq. (2.8)**, `∇_k F^{ij} = F^{ij,rs} ∇_k h_{rs}`, and **Eq. (2.9)**.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open HarnackFlows HarnackFlows.OperatorCurvatureFn
open scoped BigOperators ContDiff Manifold Matrix Matrix.Norms.Operator Topology

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace HarnackSphere

/-! ## 1. Chart-Space Partial Derivative Calculus on `(Fin n → ℝ) × ℝ` -/

section ChartCalculus

variable {n : ℕ}

/-- Spatial basis direction `(e_i, 0)` on `(Fin n → ℝ) × ℝ`. -/
def dirS (i : Fin n) : (Fin n → ℝ) × ℝ := (Pi.single i 1, 0)

lemma prod_zero_eq_sum_dirS (v : Fin n → ℝ) :
    ((v, (0 : ℝ)) : (Fin n → ℝ) × ℝ) = ∑ i : Fin n, v i • dirS i := by
  apply Prod.ext
  · ext k
    rw [Prod.fst_sum]
    simp [dirS, Finset.sum_apply, Pi.single_apply]
  · rw [Prod.snd_sum]
    simp [dirS]

lemma clm_map_sum_dirS {F : Type*} [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    {q : (Fin n → ℝ) × ℝ}
    (L : TangentSpace 𝓘(ℝ, (Fin n → ℝ) × ℝ) q →L[ℝ] F) (v : Fin n → ℝ) :
    L (v, 0) = ∑ i : Fin n, v i • L (dirS i) := by
  let L' : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] F := L.toLinearMap
  change L' (v, 0) = ∑ i : Fin n, v i • L' (dirS i)
  rw [prod_zero_eq_sum_dirS v, map_sum]
  exact Finset.sum_congr rfl fun i _ => L'.map_smul (v i) (dirS i)

/-- Time basis direction `(0, 1)` on `(Fin n → ℝ) × ℝ`. -/
def dirT (n : ℕ) : (Fin n → ℝ) × ℝ := (0, 1)

/-- Spatial partial derivative `∂_i φ (q)` on `(Fin n → ℝ) × ℝ`. -/
def pd (i : Fin n) (φ : (Fin n → ℝ) × ℝ → ℝ) (q : (Fin n → ℝ) × ℝ) : ℝ :=
  fderiv ℝ φ q (dirS i)

/-- Time partial derivative `∂_t φ (q)` on `(Fin n → ℝ) × ℝ`. -/
def pt (φ : (Fin n → ℝ) × ℝ → ℝ) (q : (Fin n → ℝ) × ℝ) : ℝ :=
  fderiv ℝ φ q (dirT n)

/-- Directional derivative along a fixed vector `v` on `(Fin n → ℝ) × ℝ` (unifies `pd` and `pt`). -/
def pdir (v : (Fin n → ℝ) × ℝ) (φ : (Fin n → ℝ) × ℝ → ℝ) (q : (Fin n → ℝ) × ℝ) : ℝ :=
  fderiv ℝ φ q v

lemma pd_eq_pdir (i : Fin n) (φ : (Fin n → ℝ) × ℝ → ℝ) (q : (Fin n → ℝ) × ℝ) :
    pd i φ q = pdir (dirS i) φ q := rfl

lemma pt_eq_pdir (φ : (Fin n → ℝ) × ℝ → ℝ) (q : (Fin n → ℝ) × ℝ) :
    pt φ q = pdir (dirT n) φ q := rfl

section PdirRules

variable {v w : (Fin n → ℝ) × ℝ} {φ ψ : (Fin n → ℝ) × ℝ → ℝ} {q : (Fin n → ℝ) × ℝ}

lemma pdir_const (c : ℝ) : pdir v (fun _ => c) q = 0 := by
  simp [pdir]

lemma pdir_add (hφ : DifferentiableAt ℝ φ q) (hψ : DifferentiableAt ℝ ψ q) :
    pdir v (fun p => φ p + ψ p) q = pdir v φ q + pdir v ψ q := by
  unfold pdir
  have h := (hφ.hasFDerivAt.add hψ.hasFDerivAt).fderiv
  change fderiv ℝ (φ + ψ) q v = _
  rw [h]; rfl

lemma pdir_sub (hφ : DifferentiableAt ℝ φ q) (hψ : DifferentiableAt ℝ ψ q) :
    pdir v (fun p => φ p - ψ p) q = pdir v φ q - pdir v ψ q := by
  unfold pdir
  have h := (hφ.hasFDerivAt.sub hψ.hasFDerivAt).fderiv
  change fderiv ℝ (φ - ψ) q v = _
  rw [h]; rfl

lemma pdir_neg (hφ : DifferentiableAt ℝ φ q) :
    pdir v (fun p => -φ p) q = -pdir v φ q := by
  unfold pdir
  have h := hφ.hasFDerivAt.neg.fderiv
  change fderiv ℝ (-φ) q v = _
  rw [h]; rfl

lemma pdir_const_mul (c : ℝ) (hφ : DifferentiableAt ℝ φ q) :
    pdir v (fun p => c * φ p) q = c * pdir v φ q := by
  unfold pdir
  have h := (hφ.hasFDerivAt.const_mul c).fderiv
  rw [h]; rfl

lemma pdir_mul (hφ : DifferentiableAt ℝ φ q) (hψ : DifferentiableAt ℝ ψ q) :
    pdir v (fun p => φ p * ψ p) q = pdir v φ q * ψ q + φ q * pdir v ψ q := by
  unfold pdir
  have h := (hφ.hasFDerivAt.mul hψ.hasFDerivAt).fderiv
  change fderiv ℝ (φ * ψ) q v = _
  rw [h]
  simp [smul_eq_mul]; ring

lemma pdir_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin n → ℝ) × ℝ → ℝ}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) q) :
    pdir v (fun p => ∑ a ∈ s, f a p) q = ∑ a ∈ s, pdir v (f a) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pdir]
  | @insert a s ha ih =>
    have hf_a : DifferentiableAt ℝ (f a) q := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ b ∈ s, DifferentiableAt ℝ (f b) q := fun b hb =>
      hf b (Finset.mem_insert_of_mem hb)
    have hsum_diff : DifferentiableAt ℝ (fun p => ∑ b ∈ s, f b p) q :=
      DifferentiableAt.fun_sum hf_s
    have heq : (fun p => ∑ b ∈ insert a s, f b p) = fun p => f a p + ∑ b ∈ s, f b p := by
      funext p; exact Finset.sum_insert ha
    rw [heq, pdir_add hf_a hsum_diff, ih hf_s, Finset.sum_insert ha]

lemma pdir_inv (hφ : DifferentiableAt ℝ φ q) (hne : φ q ≠ 0) :
    pdir v (fun p => (φ p)⁻¹) q = -(φ q ^ 2)⁻¹ * pdir v φ q := by
  unfold pdir
  have h := (hasDerivAt_inv hne).comp_hasFDerivAt q hφ.hasFDerivAt
  have hf : fderiv ℝ (fun p => (φ p)⁻¹) q = _ := h.fderiv
  rw [hf]
  simp [smul_eq_mul]

lemma pdir_div (hφ : DifferentiableAt ℝ φ q) (hψ : DifferentiableAt ℝ ψ q) (hne : ψ q ≠ 0) :
    pdir v (fun p => φ p / ψ p) q = (pdir v φ q * ψ q - φ q * pdir v ψ q) / (ψ q) ^ 2 := by
  have heq : (fun p => φ p / ψ p) = fun p => φ p * (ψ p)⁻¹ := by
    funext p; exact div_eq_mul_inv _ _
  rw [heq, pdir_mul hφ (hψ.fun_inv hne), pdir_inv hψ hne]
  field_simp [hne]
  ring

lemma pdir_rpow (hφ : DifferentiableAt ℝ φ q) (hpos : 0 < φ q) (α : ℝ) :
    pdir v (fun p => (φ p) ^ α) q = α * (φ q) ^ (α - 1) * pdir v φ q := by
  unfold pdir
  have h := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hpos.ne')).comp_hasFDerivAt q hφ.hasFDerivAt
  have hf : fderiv ℝ (fun p => (φ p) ^ α) q = _ := h.fderiv
  rw [hf]
  simp [smul_eq_mul]

lemma pdir_congr_of_eventuallyEq (h : φ =ᶠ[𝓝 q] ψ) :
    pdir v φ q = pdir v ψ q := by
  unfold pdir; rw [h.fderiv_eq (𝕜 := ℝ)]

lemma contDiffAt_pdir_infty (hφ : ContDiffAt ℝ ∞ φ q) :
    ContDiffAt ℝ ∞ (pdir v φ) q := by
  let ev : (((Fin n → ℝ) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ φ) q := hφ.fderiv_right (m := ∞) (by simp)
  exact ev.contDiff.contDiffAt.comp q hfd

lemma pdir_comm (hφ : ContDiffAt ℝ 2 φ q) :
    pdir v (pdir w φ) q = pdir w (pdir v φ) q := by
  let evW : (((Fin n → ℝ) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
  let evV : (((Fin n → ℝ) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hF1 : DifferentiableAt ℝ (fderiv ℝ φ) q :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 : pdir v (pdir w φ) q = fderiv ℝ (fderiv ℝ φ) q v w := by
    have hc : HasFDerivAt (fun p => evW (fderiv ℝ φ p))
        (evW.comp (fderiv ℝ (fderiv ℝ φ) q)) q := evW.hasFDerivAt.comp q hF1.hasFDerivAt
    change fderiv ℝ (fun p => evW (fderiv ℝ φ p)) q v = _
    rw [hc.fderiv]; rfl
  have h2 : pdir w (pdir v φ) q = fderiv ℝ (fderiv ℝ φ) q w v := by
    have hc : HasFDerivAt (fun p => evV (fderiv ℝ φ p))
        (evV.comp (fderiv ℝ (fderiv ℝ φ) q)) q := evV.hasFDerivAt.comp q hF1.hasFDerivAt
    change fderiv ℝ (fun p => evV (fderiv ℝ φ p)) q w = _
    rw [hc.fderiv]; rfl
  rw [h1, h2]
  exact hφ.isSymmSndFDerivAt (by norm_num) v w

end PdirRules

-- Specialized `pd` / `pt` wrappers for ergonomic rewriting:
lemma pd_const (i : Fin n) (c : ℝ) (q : (Fin n → ℝ) × ℝ) : pd i (fun _ => c) q = 0 :=
  pdir_const c
lemma pt_const (c : ℝ) (q : (Fin n → ℝ) × ℝ) : pt (fun _ => c) q = 0 :=
  pdir_const c
lemma pd_add {i : Fin n} {φ ψ : (Fin n → ℝ) × ℝ → ℝ} {q}
    (hφ : DifferentiableAt ℝ φ q) (hψ : DifferentiableAt ℝ ψ q) :
    pd i (fun p => φ p + ψ p) q = pd i φ q + pd i ψ q := pdir_add hφ hψ
lemma pt_add {φ ψ : (Fin n → ℝ) × ℝ → ℝ} {q}
    (hφ : DifferentiableAt ℝ φ q) (hψ : DifferentiableAt ℝ ψ q) :
    pt (fun p => φ p + ψ p) q = pt φ q + pt ψ q := pdir_add hφ hψ
lemma pd_sub {i : Fin n} {φ ψ : (Fin n → ℝ) × ℝ → ℝ} {q}
    (hφ : DifferentiableAt ℝ φ q) (hψ : DifferentiableAt ℝ ψ q) :
    pd i (fun p => φ p - ψ p) q = pd i φ q - pd i ψ q := pdir_sub hφ hψ
lemma pt_sub {φ ψ : (Fin n → ℝ) × ℝ → ℝ} {q}
    (hφ : DifferentiableAt ℝ φ q) (hψ : DifferentiableAt ℝ ψ q) :
    pt (fun p => φ p - ψ p) q = pt φ q - pt ψ q := pdir_sub hφ hψ
lemma pd_neg {i : Fin n} {φ : (Fin n → ℝ) × ℝ → ℝ} {q} (hφ : DifferentiableAt ℝ φ q) :
    pd i (fun p => -φ p) q = -pd i φ q := pdir_neg hφ
lemma pt_neg {φ : (Fin n → ℝ) × ℝ → ℝ} {q} (hφ : DifferentiableAt ℝ φ q) :
    pt (fun p => -φ p) q = -pt φ q := pdir_neg hφ
lemma pd_const_mul {i : Fin n} (c : ℝ) {φ : (Fin n → ℝ) × ℝ → ℝ} {q} (hφ : DifferentiableAt ℝ φ q) :
    pd i (fun p => c * φ p) q = c * pd i φ q := pdir_const_mul c hφ
lemma pt_const_mul (c : ℝ) {φ : (Fin n → ℝ) × ℝ → ℝ} {q} (hφ : DifferentiableAt ℝ φ q) :
    pt (fun p => c * φ p) q = c * pt φ q := pdir_const_mul c hφ
lemma pd_mul {i : Fin n} {φ ψ : (Fin n → ℝ) × ℝ → ℝ} {q}
    (hφ : DifferentiableAt ℝ φ q) (hψ : DifferentiableAt ℝ ψ q) :
    pd i (fun p => φ p * ψ p) q = pd i φ q * ψ q + φ q * pd i ψ q := pdir_mul hφ hψ
lemma pt_mul {φ ψ : (Fin n → ℝ) × ℝ → ℝ} {q}
    (hφ : DifferentiableAt ℝ φ q) (hψ : DifferentiableAt ℝ ψ q) :
    pt (fun p => φ p * ψ p) q = pt φ q * ψ q + φ q * pt ψ q := pdir_mul hφ hψ
lemma pd_sum {ι : Type*} {i : Fin n} (s : Finset ι) {f : ι → (Fin n → ℝ) × ℝ → ℝ} {q}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) q) :
    pd i (fun p => ∑ a ∈ s, f a p) q = ∑ a ∈ s, pd i (f a) q := pdir_sum s hf
lemma pt_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin n → ℝ) × ℝ → ℝ} {q}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) q) :
    pt (fun p => ∑ a ∈ s, f a p) q = ∑ a ∈ s, pt (f a) q := pdir_sum s hf
lemma pd_inv {i : Fin n} {φ : (Fin n → ℝ) × ℝ → ℝ} {q}
    (hφ : DifferentiableAt ℝ φ q) (hne : φ q ≠ 0) :
    pd i (fun p => (φ p)⁻¹) q = -(φ q ^ 2)⁻¹ * pd i φ q := pdir_inv hφ hne
lemma pt_inv {φ : (Fin n → ℝ) × ℝ → ℝ} {q}
    (hφ : DifferentiableAt ℝ φ q) (hne : φ q ≠ 0) :
    pt (fun p => (φ p)⁻¹) q = -(φ q ^ 2)⁻¹ * pt φ q := pdir_inv hφ hne
lemma pd_div {i : Fin n} {φ ψ : (Fin n → ℝ) × ℝ → ℝ} {q}
    (hφ : DifferentiableAt ℝ φ q) (hψ : DifferentiableAt ℝ ψ q) (hne : ψ q ≠ 0) :
    pd i (fun p => φ p / ψ p) q = (pd i φ q * ψ q - φ q * pd i ψ q) / (ψ q) ^ 2 :=
  pdir_div hφ hψ hne
lemma pt_div {φ ψ : (Fin n → ℝ) × ℝ → ℝ} {q}
    (hφ : DifferentiableAt ℝ φ q) (hψ : DifferentiableAt ℝ ψ q) (hne : ψ q ≠ 0) :
    pt (fun p => φ p / ψ p) q = (pt φ q * ψ q - φ q * pt ψ q) / (ψ q) ^ 2 :=
  pdir_div hφ hψ hne
lemma pd_rpow {i : Fin n} {φ : (Fin n → ℝ) × ℝ → ℝ} {q}
    (hφ : DifferentiableAt ℝ φ q) (hpos : 0 < φ q) (α : ℝ) :
    pd i (fun p => (φ p) ^ α) q = α * (φ q) ^ (α - 1) * pd i φ q := pdir_rpow hφ hpos α
lemma pt_rpow {φ : (Fin n → ℝ) × ℝ → ℝ} {q}
    (hφ : DifferentiableAt ℝ φ q) (hpos : 0 < φ q) (α : ℝ) :
    pt (fun p => (φ p) ^ α) q = α * (φ q) ^ (α - 1) * pt φ q := pdir_rpow hφ hpos α
lemma pd_congr {i : Fin n} {φ ψ : (Fin n → ℝ) × ℝ → ℝ} {q} (h : φ =ᶠ[𝓝 q] ψ) :
    pd i φ q = pd i ψ q := pdir_congr_of_eventuallyEq h
lemma pt_congr {φ ψ : (Fin n → ℝ) × ℝ → ℝ} {q} (h : φ =ᶠ[𝓝 q] ψ) :
    pt φ q = pt ψ q := pdir_congr_of_eventuallyEq h
lemma contDiffAt_pd {i : Fin n} {φ : (Fin n → ℝ) × ℝ → ℝ} {q} (hφ : ContDiffAt ℝ ∞ φ q) :
    ContDiffAt ℝ ∞ (pd i φ) q := contDiffAt_pdir_infty hφ
lemma contDiffAt_pt {φ : (Fin n → ℝ) × ℝ → ℝ} {q} (hφ : ContDiffAt ℝ ∞ φ q) :
    ContDiffAt ℝ ∞ (pt φ) q := contDiffAt_pdir_infty hφ
lemma pd_comm {i j : Fin n} {φ : (Fin n → ℝ) × ℝ → ℝ} {q} (hφ : ContDiffAt ℝ 2 φ q) :
    pd i (pd j φ) q = pd j (pd i φ) q := pdir_comm hφ
lemma pt_pd_comm {i : Fin n} {φ : (Fin n → ℝ) × ℝ → ℝ} {q} (hφ : ContDiffAt ℝ 2 φ q) :
    pt (pd i φ) q = pd i (pt φ) q := pdir_comm hφ

/-- Smoothness of a matrix-valued map `G : E → Matrix (Fin n) (Fin n) ℝ` from entrywise smoothness. -/
lemma contDiffAt_matrix_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → Matrix (Fin n) (Fin n) ℝ} {q : E}
    (hG : ∀ i j : Fin n, ContDiffAt ℝ ∞ (fun p => G p i j) q) :
    ContDiffAt ℝ ∞ G q := by
  -- Use the continuous linear equivalence `Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] (Fin n → Fin n → ℝ)`.
  let toFunCLE : Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] (Fin n → Fin n → ℝ) :=
    (LinearEquiv.refl ℝ (Fin n → Fin n → ℝ)).toContinuousLinearEquiv
  have hpi : ContDiffAt ℝ ∞ (fun p => toFunCLE (G p)) q :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => hG i j
  have hback := toFunCLE.symm.contDiff.contDiffAt.comp q hpi
  simpa [Function.comp_def] using hback

/-- Entrywise smoothness of a smooth matrix-valued map. -/
lemma contDiffAt_entry_of_matrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → Matrix (Fin n) (Fin n) ℝ} {q : E} (hG : ContDiffAt ℝ ∞ G q) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun p => G p i j) q := by
  let ev : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  exact ev.contDiff.contDiffAt.comp q hG

/-- Smoothness of `Matrix.det` on `Matrix (Fin n) (Fin n) ℝ`. -/
lemma contDiff_matrix_det : ContDiff ℝ ∞ (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
  have hprod_sm : ∀ (s : Finset (Fin n)) (f : Fin n → Matrix (Fin n) (Fin n) ℝ → ℝ),
      (∀ i ∈ s, ContDiff ℝ ∞ (f i)) → ContDiff ℝ ∞ (fun M => ∏ i ∈ s, f i M) := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Matrix (Fin n) (Fin n) ℝ => (1 : ℝ)))
    | @insert a s ha ih =>
      have heq : (fun M => ∏ i ∈ insert a s, f i M) = fun M => f a M * ∏ i ∈ s, f i M := by
        funext M; exact Finset.prod_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have heq : (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) =
      fun M => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, M (σ i) i := by
    funext M; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine ContDiff.sum fun σ _ => contDiff_const.mul (hprod_sm Finset.univ _ fun i _ => ?_)
  exact (LinearMap.toContinuousLinearMap
    ({ toFun := fun M : Matrix (Fin n) (Fin n) ℝ => M (σ i) i
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ)).contDiff

/-- Smoothness of matrix inversion `G ↦ G⁻¹` at any invertible matrix `g` (`IsUnit g.det`)
via Cramer's rule `G⁻¹ = (det G)⁻¹ • adjugate G`. -/
theorem contDiffAt_matrix_inv {g : Matrix (Fin n) (Fin n) ℝ} (hg : IsUnit g.det) :
    ContDiffAt ℝ ∞ (fun G : Matrix (Fin n) (Fin n) ℝ => G⁻¹) g := by
  have hdet_ne : g.det ≠ 0 := isUnit_iff_ne_zero.mp hg
  have hdet_sm : ContDiffAt ℝ ∞ (fun G : Matrix (Fin n) (Fin n) ℝ => G.det) g :=
    contDiff_matrix_det.contDiffAt
  have hadj_entry : ∀ i j : Fin n,
      ContDiffAt ℝ ∞ (fun G : Matrix (Fin n) (Fin n) ℝ => G.adjugate i j) g := fun i j => by
    have heq : (fun G : Matrix (Fin n) (Fin n) ℝ => G.adjugate i j) =
        fun G => (G.updateRow j (Pi.single i 1)).det := by
      funext G; exact Matrix.adjugate_apply G i j
    rw [heq]
    have hupd : ContDiffAt ℝ ∞ (fun G : Matrix (Fin n) (Fin n) ℝ => G.updateRow j (Pi.single i 1)) g := by
      refine contDiffAt_matrix_of_entries fun a b => ?_
      by_cases haj : a = j
      · subst haj
        have : (fun G : Matrix (Fin n) (Fin n) ℝ => G.updateRow a (Pi.single i 1) a b) =
            fun _ : Matrix (Fin n) (Fin n) ℝ => (Pi.single i (1 : ℝ) : Fin n → ℝ) b := by
          funext G; simp
        rw [this]; exact contDiffAt_const
      · have : (fun G : Matrix (Fin n) (Fin n) ℝ => G.updateRow j (Pi.single i 1) a b) =
            fun G => G a b := by funext G; simp [Matrix.updateRow_ne haj]
        rw [this]; exact contDiffAt_entry_of_matrix contDiffAt_id a b
    exact contDiff_matrix_det.contDiffAt.comp g hupd
  have hinv_entry : ∀ i j : Fin n,
      ContDiffAt ℝ ∞ (fun G : Matrix (Fin n) (Fin n) ℝ => G⁻¹ i j) g := fun i j => by
    have heq : (fun G : Matrix (Fin n) (Fin n) ℝ => G⁻¹ i j) =
        fun G => (G.det)⁻¹ * G.adjugate i j := by
      funext G
      rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    rw [heq]
    exact (hdet_sm.inv hdet_ne).mul (hadj_entry i j)
  exact contDiffAt_matrix_of_entries hinv_entry

/-- Directional derivative of matrix inverse `(G p)⁻¹` entrywise along any direction `v`:
`∂_v (G⁻¹)_{ij} = -∑ k l, (G⁻¹)_{ik} (G⁻¹)_{lj} ∂_v G_{kl}`. -/
theorem pdir_matrix_inv {v : (Fin n → ℝ) × ℝ} {G : (Fin n → ℝ) × ℝ → Matrix (Fin n) (Fin n) ℝ}
    {q : (Fin n → ℝ) × ℝ} (hG : DifferentiableAt ℝ G q) (hdet : IsUnit (G q).det) (i j : Fin n) :
    pdir v (fun p => (G p)⁻¹ i j) q =
      -∑ k : Fin n, ∑ l : Fin n, (G q)⁻¹ i k * (G q)⁻¹ l j * pdir v (fun p => G p k l) q := by
  let ev : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hinv_fd := hasFDerivAt_matrix_inv hdet
  have hcomp : HasFDerivAt (fun p => ev ((G p)⁻¹))
      (ev.comp ((fderiv ℝ (fun M => M⁻¹) (G q)).comp (fderiv ℝ G q))) q := by
    rw [hinv_fd.fderiv]
    exact ev.hasFDerivAt.comp q (hinv_fd.comp q hG.hasFDerivAt)
  have hG_entry : ∀ k l : Fin n, pdir v (fun p => G p k l) q = (fderiv ℝ G q v) k l := fun k l => by
    let evkl : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M => M k l
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    have hc : HasFDerivAt (fun p => evkl (G p)) (evkl.comp (fderiv ℝ G q)) q :=
      evkl.hasFDerivAt.comp q hG.hasFDerivAt
    unfold pdir; change fderiv ℝ (fun p => evkl (G p)) q v = _; rw [hc.fderiv]; rfl
  unfold pdir
  change fderiv ℝ (fun p => ev ((G p)⁻¹)) q v = _
  rw [hcomp.fderiv]
  change (fderiv ℝ (fun M => M⁻¹) (G q) (fderiv ℝ G q v)) i j = _
  rw [fderiv_matrix_inv_coord hdet (fderiv ℝ G q v) i j]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_)
  have hkl := hG_entry k l
  unfold pdir at hkl
  rw [hkl]

/-- Time derivative `pt φ (u, t)` equals the 1D `deriv (fun s => φ (u, s)) t`. -/
lemma pt_eq_deriv_t {φ : (Fin n → ℝ) × ℝ → ℝ} {u : Fin n → ℝ} {t : ℝ}
    (hφ : DifferentiableAt ℝ φ (u, t)) :
    pt φ (u, t) = deriv (fun s : ℝ => φ (u, s)) t := by
  have hcurve : HasDerivAt (fun s : ℝ => (u, s)) (dirT n) t :=
    (hasDerivAt_const t u).prodMk (hasDerivAt_id t)
  have hc := hφ.hasFDerivAt.comp_hasDerivAt t hcurve
  exact hc.deriv.symm

/-- Helper: application of a finite sum of continuous linear maps. -/
lemma clm_sum_apply {ι E F : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F]
    (s : Finset ι) (f : ι → E →L[ℝ] F) (x : E) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- At a spatial local minimum `u₀` of `u ↦ φ (u, t₀)`, every spatial partial derivative vanishes. -/
lemma pd_eq_zero_of_isLocalMin {φ : (Fin n → ℝ) × ℝ → ℝ} {u₀ : Fin n → ℝ} {t₀ : ℝ}
    (hφ : DifferentiableAt ℝ φ (u₀, t₀)) (hmin : IsLocalMin (fun u => φ (u, t₀)) u₀) (i : Fin n) :
    pd i φ (u₀, t₀) = 0 := by
  let γ : ℝ → (Fin n → ℝ) × ℝ := fun s => (u₀ + s • Pi.single i 1, t₀)
  have hγ0 : γ 0 = (u₀, t₀) := by simp [γ]
  have hγd : HasDerivAt γ (dirS i) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => u₀ + s • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) u₀).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1))
    exact h1.prodMk (hasDerivAt_const (0 : ℝ) t₀)
  have hφ' : HasFDerivAt φ (fderiv ℝ φ (u₀, t₀)) (γ 0) := by rw [hγ0]; exact hφ.hasFDerivAt
  have hcomp := hφ'.comp_hasDerivAt (0 : ℝ) hγd
  have hmin_γ : IsLocalMin (φ ∘ γ) 0 := by
    have hcont : ContinuousAt (fun s : ℝ => u₀ + s • Pi.single i (1 : ℝ)) 0 := by fun_prop
    have hmin' : ∀ᶠ y in 𝓝 ((fun s : ℝ => u₀ + s • Pi.single i (1 : ℝ)) 0),
        φ (u₀, t₀) ≤ φ (y, t₀) := by
      simpa [IsLocalMin, IsMinFilter] using hmin
    have hev := hcont.eventually hmin'
    simpa [IsLocalMin, IsMinFilter, Function.comp_def, γ] using hev
  have h0 : deriv (φ ∘ γ) 0 = 0 := hmin_γ.deriv_eq_zero
  rw [hcomp.deriv] at h0
  exact h0

/-- At a spatial local minimum `u₀` of a `C²` function `φ (·, t₀)`, the coordinate Hessian
matrix `(pd i (pd j φ) (u₀, t₀))` is positive semidefinite: `∑ i j, v_i v_j ∂_i ∂_j φ ≥ 0`. -/
lemma hess_quad_nonneg_of_isLocalMin {φ : (Fin n → ℝ) × ℝ → ℝ} {u₀ : Fin n → ℝ} {t₀ : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (u₀, t₀)) (hmin : IsLocalMin (fun u => φ (u, t₀)) u₀)
    (v : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, v i * v j * pd i (pd j φ) (u₀, t₀) := by
  let γ : ℝ → (Fin n → ℝ) × ℝ := fun s => (u₀ + s • v, t₀)
  have hγ0 : γ 0 = (u₀, t₀) := by simp [γ]
  have hγ_sm : ContDiff ℝ 2 γ :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk contDiff_const
  have hcomp_sm : ContDiffAt ℝ 2 (φ ∘ γ) 0 := by
    have hφ' : ContDiffAt ℝ 2 φ (γ 0) := by rw [hγ0]; exact hφ
    exact hφ'.comp 0 hγ_sm.contDiffAt
  have hmin_γ : IsLocalMin (φ ∘ γ) 0 := by
    have hcont : ContinuousAt (fun s : ℝ => u₀ + s • v) 0 := by fun_prop
    have hmin' : ∀ᶠ y in 𝓝 ((fun s : ℝ => u₀ + s • v) 0), φ (u₀, t₀) ≤ φ (y, t₀) := by
      simpa [IsLocalMin, IsMinFilter] using hmin
    have hev := hcont.eventually hmin'
    simpa [IsLocalMin, IsMinFilter, Function.comp_def, γ] using hev
  have hd2_nn : 0 ≤ deriv (deriv (φ ∘ γ)) 0 := (deriv2_nonneg_of_isLocalMin hcomp_sm hmin_γ).2
  -- Compute `deriv (deriv (φ ∘ γ)) 0 = fderiv ℝ (fderiv ℝ φ) (u₀, t₀) (v, 0) (v, 0)`.
  have hγ_d : ∀ s : ℝ, HasDerivAt γ (v, (0 : ℝ)) s := fun s => by
    have h1 : HasDerivAt (fun r : ℝ => u₀ + r • v) v s := by
      simpa using (hasDerivAt_const s u₀).fun_add ((hasDerivAt_id s).smul_const v)
    exact h1.prodMk (hasDerivAt_const s t₀)
  have h1_ev : deriv (φ ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun s => fderiv ℝ φ (γ s) (v, 0) := by
    have hφ1 : ContDiffAt ℝ (1 : ℕ∞) φ (u₀, t₀) := by exact_mod_cast hφ.of_le (by norm_num)
    have hdiff_ev : ∀ᶠ p in 𝓝 (u₀, t₀), DifferentiableAt ℝ φ p :=
      (hφ1.eventually (by simp)).mono fun p hp => hp.differentiableAt one_ne_zero
    have hγ_cont : ContinuousAt γ 0 := hγ_sm.continuous.continuousAt
    filter_upwards [hγ_cont.eventually (by rw [hγ0]; exact hdiff_ev)] with s hs
    exact (hs.hasFDerivAt.comp_hasDerivAt s (hγ_d s)).deriv
  have hd2_eq : deriv (deriv (φ ∘ γ)) 0 = fderiv ℝ (fderiv ℝ φ) (u₀, t₀) (v, 0) (v, 0) := by
    rw [h1_ev.deriv_eq]
    have hF1 : DifferentiableAt ℝ (fderiv ℝ φ) (γ 0) := by
      rw [hγ0]; exact (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    let ev : (((Fin n → ℝ) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (v, 0)
    have hc := (ev.hasFDerivAt.comp (γ 0) hF1.hasFDerivAt).comp_hasDerivAt (0 : ℝ) (hγ_d 0)
    simpa [Function.comp_def, ev, hγ0] using hc.deriv
  have hF1 : DifferentiableAt ℝ (fderiv ℝ φ) (u₀, t₀) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hpd_ij : ∀ i j : Fin n, pd i (pd j φ) (u₀, t₀) =
      fderiv ℝ (fderiv ℝ φ) (u₀, t₀) (dirS i) (dirS j) := fun i j => by
    let evj : (((Fin n → ℝ) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (dirS j)
    have hc : HasFDerivAt (fun p => evj (fderiv ℝ φ p))
        (evj.comp (fderiv ℝ (fderiv ℝ φ) (u₀, t₀))) (u₀, t₀) :=
      evj.hasFDerivAt.comp (u₀, t₀) hF1.hasFDerivAt
    change fderiv ℝ (fun p => evj (fderiv ℝ φ p)) (u₀, t₀) (dirS i) = _
    rw [hc.fderiv]; rfl
  have hv_decomp : ((v, (0 : ℝ)) : (Fin n → ℝ) × ℝ) = ∑ i : Fin n, v i • dirS i :=
    prod_zero_eq_sum_dirS v
  have hquad_eq : fderiv ℝ (fderiv ℝ φ) (u₀, t₀) (v, 0) (v, 0) =
      ∑ i : Fin n, ∑ j : Fin n, v i * v j * pd i (pd j φ) (u₀, t₀) := by
    conv_lhs => rw [hv_decomp]
    simp only [map_sum, map_smul, clm_sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ← hpd_ij]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [pd_comm (i := j) (j := i) hφ]; ring
  linarith [hd2_nn, hd2_eq, hquad_eq]

/-- Contraction of a positive-definite symmetric matrix `A` with the coordinate Hessian at a
spatial local minimum is nonnegative: `0 ≤ ∑ i j, A_{ij} ∂_i ∂_j φ`. -/
lemma trace_posDef_hess_nonneg_of_isLocalMin {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {φ : (Fin n → ℝ) × ℝ → ℝ} {u₀ : Fin n → ℝ} {t₀ : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (u₀, t₀)) (hmin : IsLocalMin (fun u => φ (u, t₀)) u₀) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, A i j * pd i (pd j φ) (u₀, t₀) := by
  -- Simultaneously diagonalize `(I, A)`: `A = Qᵀ D Q` with `Q = P⁻¹`, i.e. `A = ∑ k, κ_k * (v_k ⊗ v_k)`!
  obtain ⟨P, Q, κ, hκ, hQP, hPQ, hPgP, hPhP, _⟩ :=
    exists_simultaneous_diagonalization (Matrix.PosDef.one (n := Fin n)) hA
  have hA_eq : A = Qᵀ * Matrix.diagonal κ * Q := by
    calc A = (P * Q)ᵀ * A * (P * Q) := by rw [hPQ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      _ = Qᵀ * (Pᵀ * A * P) * Q := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Qᵀ * Matrix.diagonal κ * Q := by rw [hPhP]
  have hA_ij : ∀ i j : Fin n, A i j = ∑ k : Fin n, κ k * Q k i * Q k j := fun i j => by
    rw [hA_eq]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    have h1 : ∀ k : Fin n, (∑ m : Fin n, Q m i * (if m = k then κ m else 0)) * Q k j =
        κ k * Q k i * Q k j := fun k => by
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]; ring
      · intro m _ hmk; simp [hmk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    exact Finset.sum_congr rfl fun k _ => h1 k
  have hsum_eq : ∑ i : Fin n, ∑ j : Fin n, A i j * pd i (pd j φ) (u₀, t₀) =
      ∑ k : Fin n, κ k * ∑ i : Fin n, ∑ j : Fin n, Q k i * Q k j * pd i (pd j φ) (u₀, t₀) := by
    simp_rw [hA_ij, Finset.sum_mul]
    calc ∑ i, ∑ j, ∑ k, κ k * Q k i * Q k j * pd i (pd j φ) (u₀, t₀)
        = ∑ i, ∑ k, ∑ j, κ k * Q k i * Q k j * pd i (pd j φ) (u₀, t₀) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, κ k * Q k i * Q k j * pd i (pd j φ) (u₀, t₀) := Finset.sum_comm
      _ = ∑ k, κ k * ∑ i, ∑ j, Q k i * Q k j * pd i (pd j φ) (u₀, t₀) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum_eq]
  exact Finset.sum_nonneg fun k _ =>
    mul_nonneg (hκ k).le (hess_quad_nonneg_of_isLocalMin hφ hmin (fun i => Q k i))

/-- At a spatial local maximum `u₀`, `pd i φ (u₀, t₀) = 0` and `∑ A_{ij} ∂_i ∂_j φ ≤ 0`. -/
lemma pd_eq_zero_of_isLocalMax {φ : (Fin n → ℝ) × ℝ → ℝ} {u₀ : Fin n → ℝ} {t₀ : ℝ}
    (hφ : DifferentiableAt ℝ φ (u₀, t₀)) (hmax : IsLocalMax (fun u => φ (u, t₀)) u₀) (i : Fin n) :
    pd i φ (u₀, t₀) = 0 := by
  have h0 := pd_eq_zero_of_isLocalMin (φ := fun p => -φ p) hφ.neg hmax.neg i
  rw [pd_neg hφ] at h0
  linarith

lemma trace_posDef_hess_nonpos_of_isLocalMax {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {φ : (Fin n → ℝ) × ℝ → ℝ} {u₀ : Fin n → ℝ} {t₀ : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (u₀, t₀)) (hmax : IsLocalMax (fun u => φ (u, t₀)) u₀) :
    ∑ i : Fin n, ∑ j : Fin n, A i j * pd i (pd j φ) (u₀, t₀) ≤ 0 := by
  have hnn := trace_posDef_hess_nonneg_of_isLocalMin hA hφ.neg hmax.neg
  have hneg : ∀ i j : Fin n, pd i (pd j (fun p => -φ p)) (u₀, t₀) = -pd i (pd j φ) (u₀, t₀) := fun i j => by
    have hφ1 : ContDiffAt ℝ (1 : ℕ∞) φ (u₀, t₀) := by exact_mod_cast hφ.of_le (by norm_num)
    have hdiff_ev : ∀ᶠ p in 𝓝 (u₀, t₀), DifferentiableAt ℝ φ p :=
      (hφ1.eventually (by simp)).mono fun p hp => hp.differentiableAt one_ne_zero
    have hev : pd j (fun p => -φ p) =ᶠ[𝓝 (u₀, t₀)] fun p => -pd j φ p :=
      hdiff_ev.mono fun p hp => pd_neg hp
    rw [pd_congr hev]
    have hpdj_diff : DifferentiableAt ℝ (pd j φ) (u₀, t₀) := by
      let evj : (((Fin n → ℝ) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (dirS j)
      have hF1 : DifferentiableAt ℝ (fderiv ℝ φ) (u₀, t₀) :=
        (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      exact evj.differentiableAt.comp (u₀, t₀) hF1
    exact pd_neg hpdj_diff
  simp_rw [hneg, mul_neg, Finset.sum_neg_distrib] at hnn
  linarith

end ChartCalculus

/-! ## 2. Constant Sectional Curvature & `ChartFlow n gN c` -/

section SpaceFormGeometry

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]

/-- An ambient Riemannian manifold `(N, gN)` has constant sectional curvature `c` if
`gN(R̄(u, v)w, z) = c (gN(v, w) gN(u, z) - gN(u, w) gN(v, z))`. -/
def HasConstSectCurv (gN : ContMDiffNondegenerateMetric (I := IN) (M := N)) (c : ℝ) : Prop :=
  ∀ (y : N) (u v w z : TangentSpace IN y),
    nondegRm gN y u v w z = c * (gN y v w * gN y u z - gN y u w * gN y v z)

/-- A local coordinate chart representation of a smooth, strictly convex hypersurface flow
`∂_t x = -F ν` (Eq. (1.1)) in a Riemannian space form `(N^{n+1}, gN)` of constant sectional
curvature `c`. Every point `(y₀, t₀)` of a global `SpaceFormFlow` extracts a `ChartFlow`. -/
structure ChartFlow (n : ℕ) (gN : ContMDiffNondegenerateMetric (I := IN) (M := N)) (c : ℝ) where
  codim : Module.finrank ℝ EN = n + 1
  hcurv : HasConstSectCurv gN c
  Ω : Set ((Fin n → ℝ) × ℝ)
  isOpen_Ω : IsOpen Ω
  x : (Fin n → ℝ) × ℝ → N
  hx_sm : ∀ q ∈ Ω, ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN ∞ x q
  ν : ∀ q : (Fin n → ℝ) × ℝ, TangentSpace IN (x q)
  hν_sm : ∀ q ∈ Ω, ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN.tangent ∞
    (fun p => TotalSpace.mk' EN (x p) (ν p)) q
  hν_unit : ∀ q ∈ Ω, gN (x q) (ν q) (ν q) = 1
  hν_orth : ∀ q ∈ Ω, ∀ i : Fin n,
    gN (x q) (ν q) (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN x q (dirS i)) = 0
  hg_pos : ∀ q ∈ Ω, ∀ v : Fin n → ℝ, v ≠ 0 →
    0 < gN (x q) (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN x q (v, 0))
                 (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN x q (v, 0))
  hh_pos : ∀ q ∈ Ω, ∀ v : Fin n → ℝ, v ≠ 0 →
    0 < gN (x q) (gN.leviCivitaConnection.alongMap 𝓘(ℝ, (Fin n → ℝ) × ℝ) x ν q (v, 0))
                 (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN x q (v, 0))
  F : OperatorCurvatureFn n (posCone n)
  hflow : ∀ q ∈ Ω,
    mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN x q (dirT n) =
      (-(F.bilinVal
        (Matrix.of fun i j =>
          gN (x q) (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN x q (dirS i))
                   (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN x q (dirS j)))
        (Matrix.of fun i j =>
          gN (x q) (gN.leviCivitaConnection.alongMap 𝓘(ℝ, (Fin n → ℝ) × ℝ) x ν q (dirS i))
                   (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN x q (dirS j))))) • ν q

namespace ChartFlow

variable {n : ℕ} {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)} {c : ℝ}
  (C : ChartFlow n gN c)

/-- Coordinate tangent vector `∂_i x` at `q`. -/
def xi (q : (Fin n → ℝ) × ℝ) (i : Fin n) : TangentSpace IN (C.x q) :=
  mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN C.x q (dirS i)

/-- Flow velocity `∂_t x` at `q`. -/
def xt (q : (Fin n → ℝ) × ℝ) : TangentSpace IN (C.x q) :=
  mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN C.x q (dirT n)

/-- Ambient covariant derivative `∇̄_{∂_i} S` along `x`. -/
def Di (S : ∀ p : (Fin n → ℝ) × ℝ, TangentSpace IN (C.x p)) (q : (Fin n → ℝ) × ℝ) (i : Fin n) :
    TangentSpace IN (C.x q) :=
  gN.leviCivitaConnection.alongMap 𝓘(ℝ, (Fin n → ℝ) × ℝ) C.x S q (dirS i)

/-- Ambient covariant derivative `∇̄_{∂_t} S` along `x`. -/
def Dt (S : ∀ p : (Fin n → ℝ) × ℝ, TangentSpace IN (C.x p)) (q : (Fin n → ℝ) × ℝ) :
    TangentSpace IN (C.x q) :=
  gN.leviCivitaConnection.alongMap 𝓘(ℝ, (Fin n → ℝ) × ℝ) C.x S q (dirT n)

/-- Induced metric matrix `g_{ij}(q) = gN(∂_i x, ∂_j x)`. -/
def gMat (q : (Fin n → ℝ) × ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => gN (C.x q) (C.xi q i) (C.xi q j)

/-- Inverse metric matrix `g^{ij}(q)`. -/
def ginv (q : (Fin n → ℝ) × ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (C.gMat q)⁻¹

/-- Second fundamental form matrix `h_{ij}(q) = gN(∇̄_{∂_i} ν, ∂_j x)`. -/
def hMat (q : (Fin n → ℝ) × ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => gN (C.x q) (C.Di C.ν q i) (C.xi q j)

/-- Inverse second fundamental form `b^{ij}(q) = (h^{-1})^{ij}`. -/
def bMat (q : (Fin n → ℝ) × ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (C.hMat q)⁻¹

/-- Mixed Weingarten matrix `h_j^i(q) = (g⁻¹ * h)_{ij} = ∑_k g^{ik} h_{kj}`. -/
def hMix (q : (Fin n → ℝ) × ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  C.ginv q * C.hMat q

/-- Squared second fundamental form `(h²)_{ij} = (h * g⁻¹ * h)_{ij} = h_{ik} h_j^k`. -/
def h2Mat (q : (Fin n → ℝ) × ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  C.hMat q * C.ginv q * C.hMat q

/-- Speed scalar `F(q) = F(g, h)`. -/
def Fval (q : (Fin n → ℝ) × ℝ) : ℝ :=
  C.F.bilinVal (C.gMat q) (C.hMat q)

/-- First derivative matrix `F^{ij}(q)`. -/
def Fup_c (q : (Fin n → ℝ) × ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Fup C.F (C.gMat q) (C.hMat q)

/-- Second derivative 4-tensor `F^{ij,kl}(q)`. -/
def Fhess_c (q : (Fin n → ℝ) × ℝ) (i j k l : Fin n) : ℝ :=
  FhessComp C.F (C.gMat q) (C.hMat q) i j k l

/-- Trace `tr(Ḟ) = F^{ij} g_{ij}`. -/
def trF (q : (Fin n → ℝ) × ℝ) : ℝ :=
  trFdot C.F (C.gMat q) (C.hMat q)

/-- Mean curvature `H = g^{ij} h_{ij} = tr(g⁻¹ h)`. -/
def Hval (q : (Fin n → ℝ) × ℝ) : ℝ :=
  (C.hMix q).trace

/-- Squared norm of second fundamental form `|A|² = h_i^j h_j^i = g^{ij} (h²)_{ij}`. -/
def normA2 (q : (Fin n → ℝ) × ℝ) : ℝ :=
  (C.hMix q * C.hMix q).trace

/-- Christoffel symbols `Γ^k_{ij} = (1/2) g^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`. -/
def Γ (q : (Fin n → ℝ) × ℝ) (k i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin n, C.ginv q k l *
    (pd i (fun p => C.gMat p j l) q + pd j (fun p => C.gMat p i l) q -
      pd l (fun p => C.gMat p i j) q)

lemma hflow_eq {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) :
    C.xt q = (-C.Fval q) • C.ν q := C.hflow q hq

lemma hν_orth_xi {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i : Fin n) :
    gN (C.x q) (C.ν q) (C.xi q i) = 0 := C.hν_orth q hq i

/-! ### Smoothness and Ambient Commutators of Coordinate Sections -/

/-- Constant vector field on the chart space `(Fin n → ℝ) × ℝ`. -/
abbrev constVF (v : (Fin n → ℝ) × ℝ) :
    ∀ p : (Fin n → ℝ) × ℝ, TangentSpace 𝓘(ℝ, (Fin n → ℝ) × ℝ) p :=
  fun _ => v

lemma contMDiff_constField (v : (Fin n → ℝ) × ℝ) :
    ContMDiff 𝓘(ℝ, (Fin n → ℝ) × ℝ) (𝓘(ℝ, (Fin n → ℝ) × ℝ)).tangent ∞
      (fun p : (Fin n → ℝ) × ℝ =>
        TotalSpace.mk' (E := TangentSpace 𝓘(ℝ, (Fin n → ℝ) × ℝ)) ((Fin n → ℝ) × ℝ) p (constVF v p)) :=
  contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const

lemma contMDiffAt_xi {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i : Fin n) :
    ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN.tangent ∞
      (fun p => TotalSpace.mk' EN (C.x p) (C.xi p i)) q :=
  ((C.hx_sm q hq).contMDiffAt_tangentMap
    (X := TotalSpace.mk' (E := TangentSpace 𝓘(ℝ, (Fin n → ℝ) × ℝ)) ((Fin n → ℝ) × ℝ) q (dirS i))
    (m := ∞) (by simp)).comp q (contMDiff_constField (dirS i) q)

lemma contMDiffAt_xt {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) :
    ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN.tangent ∞
      (fun p => TotalSpace.mk' EN (C.x p) (C.xt p)) q :=
  ((C.hx_sm q hq).contMDiffAt_tangentMap
    (X := TotalSpace.mk' (E := TangentSpace 𝓘(ℝ, (Fin n → ℝ) × ℝ)) ((Fin n → ℝ) × ℝ) q (dirT n))
    (m := ∞) (by simp)).comp q (contMDiff_constField (dirT n) q)

lemma contMDiffAt_Di {S : ∀ p : (Fin n → ℝ) × ℝ, TangentSpace IN (C.x p)} {q : (Fin n → ℝ) × ℝ}
    (hS : ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN.tangent ∞
      (fun p => TotalSpace.mk' EN (C.x p) (S p)) q) (i : Fin n) :
    ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN.tangent ∞
      (fun p => TotalSpace.mk' EN (C.x p) (C.Di S p i)) q := by
  have := nondegLCContMDiff gN
  exact gN.leviCivitaConnection.contMDiffAt_alongMap_apply (n := ∞)
    (by simpa using hS) (contMDiff_constField (dirS i) q)

lemma contMDiffAt_Dt {S : ∀ p : (Fin n → ℝ) × ℝ, TangentSpace IN (C.x p)} {q : (Fin n → ℝ) × ℝ}
    (hS : ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN.tangent ∞
      (fun p => TotalSpace.mk' EN (C.x p) (S p)) q) :
    ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN.tangent ∞
      (fun p => TotalSpace.mk' EN (C.x p) (C.Dt S p)) q := by
  have := nondegLCContMDiff gN
  exact gN.leviCivitaConnection.contMDiffAt_alongMap_apply (n := ∞)
    (by simpa using hS) (contMDiff_constField (dirT n) q)

lemma mlieBracket_const_eq_zero (u v : (Fin n → ℝ) × ℝ) (q : (Fin n → ℝ) × ℝ) :
    mlieBracket 𝓘(ℝ, (Fin n → ℝ) × ℝ) (constVF u) (constVF v) q = 0 :=
  VectorField.mlieBracket_const_model_space u v q

/-- Ambient torsion-free identity for spatial coordinate fields: `∇̄_i (∂_j x) = ∇̄_j (∂_i x)`. -/
theorem Di_xi_comm {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j : Fin n) :
    C.Di (fun p => C.xi p j) q i = C.Di (fun p => C.xi p i) q j := by
  have ht : gN.leviCivitaConnection.IsTorsionFree :=
    gN.isLeviCivitaConnection_leviCivitaConnection.isTorsionFree
  have hcomm := gN.leviCivitaConnection.alongMap_mfderiv_sub_alongMap_mfderiv ht
    ((C.hx_sm q hq).of_le (by simp))
    ((contMDiff_constField (dirS i)).mdifferentiable (by simp) q)
    ((contMDiff_constField (dirS j)).mdifferentiable (by simp) q)
  rw [mlieBracket_const_eq_zero (dirS i) (dirS j) q, map_zero] at hcomm
  exact sub_eq_zero.mp hcomm

/-- Ambient torsion-free identity for time vs space: `∇̄_t (∂_i x) = ∇̄_i (∂_t x)`. -/
theorem Dt_xi_eq_Di_xt {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i : Fin n) :
    C.Dt (fun p => C.xi p i) q = C.Di C.xt q i := by
  have ht : gN.leviCivitaConnection.IsTorsionFree :=
    gN.isLeviCivitaConnection_leviCivitaConnection.isTorsionFree
  have hcomm := gN.leviCivitaConnection.alongMap_mfderiv_sub_alongMap_mfderiv ht
    ((C.hx_sm q hq).of_le (by simp))
    ((contMDiff_constField (dirT n)).mdifferentiable (by simp) q)
    ((contMDiff_constField (dirS i)).mdifferentiable (by simp) q)
  rw [mlieBracket_const_eq_zero (dirT n) (dirS i) q, map_zero] at hcomm
  exact sub_eq_zero.mp hcomm

/-- Ambient spatial curvature commutator along `x`:
`∇̄_i (∇̄_j S) - ∇̄_j (∇̄_i S) = R̄(∂_i x, ∂_j x) S`. -/
theorem Di_Di_sub {S : ∀ p : (Fin n → ℝ) × ℝ, TangentSpace IN (C.x p)} {q : (Fin n → ℝ) × ℝ}
    (hS : ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN.tangent ∞
      (fun p => TotalSpace.mk' EN (C.x p) (S p)) q) (i j : Fin n) :
    letI := nondegLCContMDiff gN
    C.Di (fun p => C.Di S p j) q i - C.Di (fun p => C.Di S p i) q j =
      gN.leviCivitaConnection.curvatureTensor (C.x q) (C.xi q i) (C.xi q j) (S q) := by
  have := nondegLCContMDiff gN
  have h := gN.leviCivitaConnection.alongMap_alongMap_sub_alongMap_alongMap
    (hS.of_le (by simp))
    ((contMDiff_constField (dirS i)).mdifferentiable (by simp) q)
    ((contMDiff_constField (dirS j)).mdifferentiable (by simp) q)
  rw [mlieBracket_const_eq_zero (dirS i) (dirS j) q, map_zero, sub_zero] at h
  exact h

/-- Ambient time-space curvature commutator along `x`:
`∇̄_t (∇̄_i S) - ∇̄_i (∇̄_t S) = R̄(∂_t x, ∂_i x) S`. -/
theorem Dt_Di_sub {S : ∀ p : (Fin n → ℝ) × ℝ, TangentSpace IN (C.x p)} {q : (Fin n → ℝ) × ℝ}
    (hS : ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN.tangent ∞
      (fun p => TotalSpace.mk' EN (C.x p) (S p)) q) (i : Fin n) :
    letI := nondegLCContMDiff gN
    C.Dt (fun p => C.Di S p i) q - C.Di (fun p => C.Dt S p) q i =
      gN.leviCivitaConnection.curvatureTensor (C.x q) (C.xt q) (C.xi q i) (S q) := by
  have := nondegLCContMDiff gN
  have h := gN.leviCivitaConnection.alongMap_alongMap_sub_alongMap_alongMap
    (hS.of_le (by simp))
    ((contMDiff_constField (dirT n)).mdifferentiable (by simp) q)
    ((contMDiff_constField (dirS i)).mdifferentiable (by simp) q)
  rw [mlieBracket_const_eq_zero (dirT n) (dirS i) q, map_zero, sub_zero] at h
  exact h

/-- Metric compatibility along `x` in coordinate directions `pd i` and `pt`. -/
lemma pd_gN_pair {V W : ∀ p : (Fin n → ℝ) × ℝ, TangentSpace IN (C.x p)} {q : (Fin n → ℝ) × ℝ}
    (hq : q ∈ C.Ω)
    (hV : MDifferentiableAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN.tangent
      (fun p => TotalSpace.mk' EN (C.x p) (V p)) q)
    (hW : MDifferentiableAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN.tangent
      (fun p => TotalSpace.mk' EN (C.x p) (W p)) q) (i : Fin n) :
    pd i (fun p => gN (C.x p) (V p) (W p)) q =
      gN (C.x q) (C.Di V q i) (W q) + gN (C.x q) (V q) (C.Di W q i) := by
  have h := nondeg_mvfderiv_alongMap gN ((C.hx_sm q hq).mdifferentiableAt (by simp)) hV hW (dirS i)
  exact (TauCeti.mvfderiv_eq_fderiv_apply (fun p => gN (C.x p) (V p) (W p)) q (dirS i)).symm.trans h

lemma pt_gN_pair {V W : ∀ p : (Fin n → ℝ) × ℝ, TangentSpace IN (C.x p)} {q : (Fin n → ℝ) × ℝ}
    (hq : q ∈ C.Ω)
    (hV : MDifferentiableAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN.tangent
      (fun p => TotalSpace.mk' EN (C.x p) (V p)) q)
    (hW : MDifferentiableAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN.tangent
      (fun p => TotalSpace.mk' EN (C.x p) (W p)) q) :
    pt (fun p => gN (C.x p) (V p) (W p)) q =
      gN (C.x q) (C.Dt V q) (W q) + gN (C.x q) (V q) (C.Dt W q) := by
  have h := nondeg_mvfderiv_alongMap gN ((C.hx_sm q hq).mdifferentiableAt (by simp)) hV hW (dirT n)
  exact (TauCeti.mvfderiv_eq_fderiv_apply (fun p => gN (C.x p) (V p) (W p)) q (dirT n)).symm.trans h

/-! ### Symmetry, Positive Definiteness, and Smoothness of `g, h, b, Γ, F` -/

lemma gMat_symm (q : (Fin n → ℝ) × ℝ) : (C.gMat q)ᵀ = C.gMat q := by
  ext i j; exact nondeg_symm gN (C.x q) (C.xi q j) (C.xi q i)

lemma gMat_posDef {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) : (C.gMat q).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨C.gMat_symm q, fun v hv => ?_⟩
  have hlin : mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN C.x q (v, 0) = ∑ i : Fin n, v i • C.xi q i :=
    clm_map_sum_dirS (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN C.x q) v
  have hpos := C.hg_pos q hq v hv
  rw [hlin] at hpos
  have heq : gN (C.x q) (∑ i : Fin n, v i • C.xi q i) (∑ j : Fin n, v j • C.xi q j) =
      dotProduct v ((C.gMat q).mulVec v) := by
    simp only [map_sum, map_smul, clm_sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      dotProduct, Matrix.mulVec, gMat, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [heq] at hpos
  simpa [star_trivial] using hpos

lemma ginv_symm {q : (Fin n → ℝ) × ℝ} : (C.ginv q)ᵀ = C.ginv q := by
  unfold ginv; rw [Matrix.transpose_nonsing_inv, C.gMat_symm]

lemma ginv_posDef {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) : (C.ginv q).PosDef :=
  (C.gMat_posDef hq).inv

lemma gMat_det_isUnit {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) : IsUnit (C.gMat q).det :=
  isUnit_iff_ne_zero.mpr (C.gMat_posDef hq).det_pos.ne'

/-- Normal pairing of `∇̄_i (∂_j x)` with `ν` equals `-h_{ij}`. -/
lemma gN_Di_xi_nu {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j : Fin n) :
    gN (C.x q) (C.Di (fun p => C.xi p j) q i) (C.ν q) = -C.hMat q i j := by
  have hev : (fun p => gN (C.x p) (C.ν p) (C.xi p j)) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
    filter_upwards [C.isOpen_Ω.mem_nhds hq] with p hp
    exact C.hν_orth p hp j
  have h0 : pd i (fun p => gN (C.x p) (C.ν p) (C.xi p j)) q = 0 := by
    rw [pd_congr hev, pd_const]
  rw [C.pd_gN_pair hq ((C.hν_sm q hq).mdifferentiableAt (by simp))
    ((C.contMDiffAt_xi hq j).mdifferentiableAt (by simp)) i,
    nondeg_symm gN (C.x q) (C.ν q)] at h0
  change C.hMat q i j + gN (C.x q) (C.Di (fun p => C.xi p j) q i) (C.ν q) = 0 at h0
  linarith

lemma hMat_symm {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) : (C.hMat q)ᵀ = C.hMat q := by
  ext i j
  change C.hMat q j i = C.hMat q i j
  have h1 := C.gN_Di_xi_nu hq j i
  have h2 := C.gN_Di_xi_nu hq i j
  rw [C.Di_xi_comm hq j i] at h1
  linarith

lemma hMat_posDef {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) : (C.hMat q).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨C.hMat_symm hq, fun v hv => ?_⟩
  have hlin1 : gN.leviCivitaConnection.alongMap 𝓘(ℝ, (Fin n → ℝ) × ℝ) C.x C.ν q (v, 0) =
      ∑ i : Fin n, v i • C.Di C.ν q i :=
    clm_map_sum_dirS (gN.leviCivitaConnection.alongMap 𝓘(ℝ, (Fin n → ℝ) × ℝ) C.x C.ν q) v
  have hlin2 : mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN C.x q (v, 0) = ∑ j : Fin n, v j • C.xi q j :=
    clm_map_sum_dirS (mfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN C.x q) v
  have hpos := C.hh_pos q hq v hv
  rw [hlin1, hlin2] at hpos
  have heq : gN (C.x q) (∑ i : Fin n, v i • C.Di C.ν q i) (∑ j : Fin n, v j • C.xi q j) =
      dotProduct v ((C.hMat q).mulVec v) := by
    simp only [map_sum, map_smul, clm_sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      dotProduct, Matrix.mulVec, hMat, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [heq] at hpos
  simpa [star_trivial] using hpos

lemma bMat_symm {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) : (C.bMat q)ᵀ = C.bMat q := by
  unfold bMat; rw [Matrix.transpose_nonsing_inv, C.hMat_symm hq]

lemma bMat_posDef {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) : (C.bMat q).PosDef :=
  (C.hMat_posDef hq).inv

lemma hMat_det_isUnit {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) : IsUnit (C.hMat q).det :=
  isUnit_iff_ne_zero.mpr (C.hMat_posDef hq).det_pos.ne'

lemma Fup_c_symm {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) : (C.Fup_c q)ᵀ = C.Fup_c q :=
  Fup_symm C.F (C.gMat_posDef hq) (C.hMat_posDef hq)

lemma h2Mat_symm {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) : (C.h2Mat q)ᵀ = C.h2Mat q := by
  unfold h2Mat
  simp only [Matrix.transpose_mul, C.hMat_symm hq, C.ginv_symm, Matrix.mul_assoc]

lemma Γ_symm (q : (Fin n → ℝ) × ℝ) (k i j : Fin n) : C.Γ q k i j = C.Γ q k j i := by
  unfold Γ
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have hij : (fun p => C.gMat p i j) = fun p => C.gMat p j i := funext fun p => by
    have := congrFun (congrFun (C.gMat_symm p) j) i
    simpa [Matrix.transpose_apply] using this
  rw [hij]; ring

lemma contDiffAt_gMat_entry {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun p => C.gMat p i j) q := by
  have h := nondeg_contMDiffAt_alongMap gN (C.hx_sm q hq) (C.contMDiffAt_xi hq i) (C.contMDiffAt_xi hq j)
  exact h.contDiffAt

lemma contDiffAt_gMat {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) :
    ContDiffAt ℝ ∞ C.gMat q :=
  contDiffAt_matrix_of_entries fun i j => C.contDiffAt_gMat_entry hq i j

lemma contDiffAt_ginv {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) :
    ContDiffAt ℝ ∞ C.ginv q :=
  (contDiffAt_matrix_inv (C.gMat_det_isUnit hq)).comp q (C.contDiffAt_gMat hq)

lemma contDiffAt_ginv_entry {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun p => C.ginv p i j) q :=
  contDiffAt_entry_of_matrix (C.contDiffAt_ginv hq) i j

lemma contDiffAt_hMat_entry {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun p => C.hMat p i j) q := by
  have h := nondeg_contMDiffAt_alongMap gN (C.hx_sm q hq)
    (C.contMDiffAt_Di (C.hν_sm q hq) i) (C.contMDiffAt_xi hq j)
  exact h.contDiffAt

lemma contDiffAt_hMat {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) :
    ContDiffAt ℝ ∞ C.hMat q :=
  contDiffAt_matrix_of_entries fun i j => C.contDiffAt_hMat_entry hq i j

lemma contDiffAt_bMat {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) :
    ContDiffAt ℝ ∞ C.bMat q :=
  (contDiffAt_matrix_inv (C.hMat_det_isUnit hq)).comp q (C.contDiffAt_hMat hq)

lemma contDiffAt_bMat_entry {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun p => C.bMat p i j) q :=
  contDiffAt_entry_of_matrix (C.contDiffAt_bMat hq) i j

lemma contDiffAt_hMix_entry {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun p => C.hMix p i j) q := by
  simp only [hMix, Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ => (C.contDiffAt_ginv_entry hq i k).mul (C.contDiffAt_hMat_entry hq k j)

lemma contDiffAt_h2Mat_entry {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun p => C.h2Mat p i j) q := by
  simp only [h2Mat, Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ =>
    (ContDiffAt.sum fun m _ => (C.contDiffAt_hMat_entry hq i m).mul (C.contDiffAt_ginv_entry hq m k)).mul
      (C.contDiffAt_hMat_entry hq k j)

lemma contDiffAt_Γ {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (k i j : Fin n) :
    ContDiffAt ℝ ∞ (fun p => C.Γ p k i j) q := by
  unfold Γ
  refine contDiffAt_const.mul (ContDiffAt.sum fun l _ => (C.contDiffAt_ginv_entry hq k l).mul ?_)
  exact ((contDiffAt_pd (C.contDiffAt_gMat_entry hq j l)).add
    (contDiffAt_pd (C.contDiffAt_gMat_entry hq i l))).sub
    (contDiffAt_pd (C.contDiffAt_gMat_entry hq i j))

lemma contDiffAt_Fval {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) :
    ContDiffAt ℝ ∞ C.Fval q := by
  have hg_u : IsUnit (C.gMat q) := (Matrix.isUnit_iff_isUnit_det _).mpr (C.gMat_det_isUnit hq)
  have hΩ : (C.gMat q)⁻¹ * matSym (C.hMat q) ∈ C.F.Ω :=
    mem_Ω_of_posDef C.F (C.gMat_posDef hq) (C.hMat_posDef hq)
  have hbil := C.F.contDiffAt_bilinVal hg_u hΩ
  change ContDiffAt ℝ ∞
    ((fun z : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ => C.F.bilinVal z.1 z.2) ∘
      fun p => (C.gMat p, C.hMat p)) q
  exact hbil.comp q ((C.contDiffAt_gMat hq).prodMk (C.contDiffAt_hMat hq))

lemma contDiffAt_Fup_entry {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun p => C.Fup_c p i j) q := by
  -- Near `q`, `Fup_c p i j = fderiv ℝ F.val (ginv p * hMat p) (ginv p * symBasis i j)`.
  have hΩ : (C.gMat q)⁻¹ * C.hMat q ∈ C.F.Ω := by
    have := mem_Ω_of_posDef C.F (C.gMat_posDef hq) (C.hMat_posDef hq)
    rwa [matSym_eq_self (C.hMat_symm hq)] at this
  have hW_sm : ContDiffAt ℝ ∞ (fun p => C.ginv p * C.hMat p) q := by
    refine contDiffAt_matrix_of_entries fun a b => ?_
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum fun k _ => (C.contDiffAt_ginv_entry hq a k).mul (C.contDiffAt_hMat_entry hq k b)
  have hA_sm : ContDiffAt ℝ ∞ (fun p => C.ginv p * symBasis i j) q := by
    refine contDiffAt_matrix_of_entries fun a b => ?_
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum fun k _ => (C.contDiffAt_ginv_entry hq a k).mul contDiffAt_const
  have hF1_sm : ContDiffAt ℝ ∞ (fderiv ℝ C.F.val) (C.ginv q * C.hMat q) :=
    (C.F.contDiffAt_val hΩ).fderiv_right (m := ∞) (by simp)
  have hpair_sm : ContDiffAt ℝ ∞
      (fun p => fderiv ℝ C.F.val (C.ginv p * C.hMat p) (C.ginv p * symBasis i j)) q :=
    (hF1_sm.comp q hW_sm).clm_apply hA_sm
  refine hpair_sm.congr_of_eventuallyEq ?_
  filter_upwards [C.isOpen_Ω.mem_nhds hq] with p hp
  have hΩp : C.ginv p * C.hMat p ∈ C.F.Ω := by
    have := mem_Ω_of_posDef C.F (C.gMat_posDef hp) (C.hMat_posDef hp)
    rwa [matSym_eq_self (C.hMat_symm hp)] at this
  rw [← trace_mul_symBasis (C.Fup_c_symm hp) i j, C.F.fderiv_val_apply hΩp]
  unfold Fup_c Fup
  rw [matSym_eq_self (C.hMat_symm hp), Matrix.mul_assoc]
  rfl

lemma contDiffAt_trF {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) :
    ContDiffAt ℝ ∞ C.trF q := by
  unfold trF trFdot
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (C.contDiffAt_gMat_entry hq i j).mul (C.contDiffAt_Fup_entry hq j i)

lemma contDiffAt_Hval {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) :
    ContDiffAt ℝ ∞ C.Hval q := by
  unfold Hval
  simp only [Matrix.trace, Matrix.diag_apply]
  exact ContDiffAt.sum fun i _ => C.contDiffAt_hMix_entry hq i i

/-! ### Frame Uniqueness, Weingarten Formula, and Gauss Formula -/

/-- Ambient frame uniqueness: `{∂_0 x, ..., ∂_{n-1} x, ν}` spans `T_{x(q)} N`, so two ambient
vectors with identical `gN`-pairings against every `∂_j x` and `ν` are equal. -/
theorem ambient_eq_of_pairings {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω)
    {U V : TangentSpace IN (C.x q)}
    (htan : ∀ j : Fin n, gN (C.x q) U (C.xi q j) = gN (C.x q) V (C.xi q j))
    (hnorm : gN (C.x q) U (C.ν q) = gN (C.x q) V (C.ν q)) : U = V := by
  -- Show `W := U - V = 0` by checking `gN(W, Z) = 0` on the spanning family `{xi q 0, ..., xi q (n-1), ν q}`!
  let W : TangentSpace IN (C.x q) := U - V
  have hW_tan : ∀ j : Fin n, gN (C.x q) W (C.xi q j) = 0 := fun j => by
    simp [W, map_sub, htan j]
  have hW_nu : gN (C.x q) W (C.ν q) = 0 := by
    simp [W, map_sub, hnorm]
  let f : Option (Fin n) → TangentSpace IN (C.x q) :=
    Option.elim' (C.ν q) (C.xi q)
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have ha_nu : a none = 0 := by
      have hpair := congrArg (fun ξ => gN (C.x q) (C.ν q) ξ) ha
      rw [map_zero, map_sum, Fintype.sum_option] at hpair
      simp only [f, Option.elim'_none, Option.elim'_some, map_smul, smul_eq_mul,
        C.hν_unit q hq, C.hν_orth_xi hq, mul_one, mul_zero, Finset.sum_const_zero, add_zero] at hpair
      exact hpair
    have ha_tan : ∀ i : Fin n, a (some i) = 0 := by
      let v : Fin n → ℝ := fun i => a (some i)
      by_contra hne
      push Not at hne
      have hv_ne : v ≠ 0 := by
        obtain ⟨i, hi⟩ := hne
        exact fun h0 => hi (congrFun h0 i)
      have hsum0 : ∑ i : Fin n, v i • C.xi q i = 0 := by
        rw [Fintype.sum_option] at ha
        simpa [f, ha_nu, v] using ha
      have hquad : gN (C.x q) (∑ i : Fin n, v i • C.xi q i) (∑ j : Fin n, v j • C.xi q j) = 0 := by
        rw [hsum0, map_zero]
      have hpos : 0 < dotProduct v ((C.gMat q).mulVec v) := by
        have := (Matrix.posDef_iff_dotProduct_mulVec.mp (C.gMat_posDef hq)).2 hv_ne
        simpa [star_trivial] using this
      have heq : gN (C.x q) (∑ i : Fin n, v i • C.xi q i) (∑ j : Fin n, v j • C.xi q j) =
          dotProduct v ((C.gMat q).mulVec v) := by
        simp only [map_sum, map_smul, clm_sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          dotProduct, Matrix.mulVec, gMat, Matrix.of_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      linarith
    intro o
    cases o with
    | none => exact ha_nu
    | some i => exact ha_tan i
  have hcard : Fintype.card (Option (Fin n)) = Module.finrank ℝ (TangentSpace IN (C.x q)) := by
    rw [Fintype.card_option, Fintype.card_fin]
    exact C.codim.symm
  have hspan : Submodule.span ℝ (Set.range f) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank hcard
  have hW_all : ∀ Z : TangentSpace IN (C.x q), gN (C.x q) W Z = 0 := fun Z => by
    have hZ : Z ∈ Submodule.span ℝ (Set.range f) := by rw [hspan]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hZ
    · rintro _ ⟨o, rfl⟩
      cases o with
      | none => exact hW_nu
      | some j => exact hW_tan j
    · simp
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro r x _ hx; rw [map_smul, smul_eq_mul, hx, mul_zero]
  have hW0 : W = 0 := by
    have hflat : (gN.isStrong.flatEquiv (C.x q)) W = 0 := by
      ext Z; exact hW_all Z
    exact (gN.isStrong.flatEquiv (C.x q)).injective (by simpa using hflat)
  exact sub_eq_zero.mp hW0

/-- `gN(∇̄_i ν, ν) = 0`. -/
lemma gN_Di_nu_nu {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i : Fin n) :
    gN (C.x q) (C.Di C.ν q i) (C.ν q) = 0 := by
  have hev : (fun p => gN (C.x p) (C.ν p) (C.ν p)) =ᶠ[𝓝 q] fun _ => (1 : ℝ) := by
    filter_upwards [C.isOpen_Ω.mem_nhds hq] with p hp; exact C.hν_unit p hp
  have h0 : pd i (fun p => gN (C.x p) (C.ν p) (C.ν p)) q = 0 := by
    rw [pd_congr hev, pd_const]
  rw [C.pd_gN_pair hq ((C.hν_sm q hq).mdifferentiableAt (by simp))
    ((C.hν_sm q hq).mdifferentiableAt (by simp)) i,
    nondeg_symm gN (C.x q) (C.ν q)] at h0
  linarith

/-- **Weingarten formula**: `∇̄_i ν = ∑ k, h_i^k ∂_k x` (where `hMix q k i = ∑ m, g^{km} h_{mi}`). -/
theorem weingarten {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i : Fin n) :
    C.Di C.ν q i = ∑ k : Fin n, C.hMix q k i • C.xi q k := by
  apply C.ambient_eq_of_pairings hq
  · intro j
    simp only [map_sum, map_smul, clm_sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    change C.hMat q i j = ∑ k : Fin n, C.hMix q k i * C.gMat q k j
    have hg_u := C.gMat_det_isUnit hq
    have hmul : C.gMat q * C.hMix q = C.hMat q := by
      unfold hMix ginv; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hg_u, Matrix.one_mul]
    have hji := congrFun (congrFun hmul j) i
    simp only [Matrix.mul_apply] at hji
    have hgs : ∀ k, C.gMat q j k = C.gMat q k j := fun k => by
      have := congrFun (congrFun (C.gMat_symm q) k) j; simpa [Matrix.transpose_apply] using this
    have hhs : C.hMat q j i = C.hMat q i j := by
      have := congrFun (congrFun (C.hMat_symm hq) i) j; simpa [Matrix.transpose_apply] using this
    rw [← hhs, ← hji]
    refine Finset.sum_congr rfl fun k _ => by rw [hgs k]; ring
  · rw [C.gN_Di_nu_nu hq i]
    simp only [map_sum, map_smul, clm_sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine (Finset.sum_eq_zero fun k _ => ?_).symm
    rw [nondeg_symm gN (C.x q), C.hν_orth_xi hq k, mul_zero]

/-- Tangential Koszul identity: `gN(∇̄_i (∂_j x), ∂_l x) = (1/2)(∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`. -/
lemma gN_Di_xi_xi {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j l : Fin n) :
    gN (C.x q) (C.Di (fun p => C.xi p j) q i) (C.xi q l) =
      (1 / 2 : ℝ) * (pd i (fun p => C.gMat p j l) q + pd j (fun p => C.gMat p i l) q -
        pd l (fun p => C.gMat p i j) q) := by
  have h1 := C.pd_gN_pair hq ((C.contMDiffAt_xi hq j).mdifferentiableAt (by simp))
    ((C.contMDiffAt_xi hq l).mdifferentiableAt (by simp)) i
  have h2 := C.pd_gN_pair hq ((C.contMDiffAt_xi hq i).mdifferentiableAt (by simp))
    ((C.contMDiffAt_xi hq l).mdifferentiableAt (by simp)) j
  have h3 := C.pd_gN_pair hq ((C.contMDiffAt_xi hq i).mdifferentiableAt (by simp))
    ((C.contMDiffAt_xi hq j).mdifferentiableAt (by simp)) l
  change pd i (fun p => C.gMat p j l) q = _ at h1
  change pd j (fun p => C.gMat p i l) q = _ at h2
  change pd l (fun p => C.gMat p i j) q = _ at h3
  have hc1 := C.Di_xi_comm hq j i
  have hc2 := C.Di_xi_comm hq l i
  have hc3 := C.Di_xi_comm hq l j
  have hs1 := nondeg_symm gN (C.x q) (C.xi q j) (C.Di (fun p => C.xi p l) q i)
  have hs2 := nondeg_symm gN (C.x q) (C.xi q i) (C.Di (fun p => C.xi p l) q j)
  have hs3 := nondeg_symm gN (C.x q) (C.xi q i) (C.Di (fun p => C.xi p j) q l)
  rw [hc1] at h2
  rw [hc2, hc3] at h3
  linarith

/-- **Gauss formula**: `∇̄_i (∂_j x) = ∑ k, Γ^k_{ij} ∂_k x - h_{ij} ν`. -/
theorem gauss_formula {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j : Fin n) :
    C.Di (fun p => C.xi p j) q i =
      (∑ k : Fin n, C.Γ q k i j • C.xi q k) - C.hMat q i j • C.ν q := by
  apply C.ambient_eq_of_pairings hq
  · intro l
    rw [map_sub, FunLike.coe_sub, Pi.sub_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, C.hν_orth_xi hq l, mul_zero, sub_zero]
    simp only [map_sum, map_smul, clm_sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [C.gN_Di_xi_xi hq i j l]
    change _ = ∑ k : Fin n, C.Γ q k i j * C.gMat q k l
    unfold Γ
    have hmul : C.gMat q * C.ginv q = 1 := Matrix.mul_nonsing_inv _ (C.gMat_det_isUnit hq)
    have hgs : ∀ k, C.gMat q k l = C.gMat q l k := fun k => by
      have := congrFun (congrFun (C.gMat_symm q) l) k; simpa [Matrix.transpose_apply] using this
    let A : Fin n → ℝ := fun m =>
      pd i (fun p => C.gMat p j m) q + pd j (fun p => C.gMat p i m) q -
        pd m (fun p => C.gMat p i j) q
    change (1 / 2 : ℝ) * A l = ∑ k : Fin n, ((1 / 2 : ℝ) * ∑ m : Fin n, C.ginv q k m * A m) * C.gMat q k l
    calc (1 / 2 : ℝ) * A l
        = (1 / 2 : ℝ) * ∑ m : Fin n, (C.gMat q * C.ginv q) l m * A m := by
          rw [hmul]; simp [Matrix.one_apply]
      _ = (1 / 2 : ℝ) * ∑ m : Fin n, (∑ k : Fin n, C.gMat q l k * C.ginv q k m) * A m := by
          simp only [Matrix.mul_apply]
      _ = ∑ k : Fin n, ((1 / 2 : ℝ) * ∑ m : Fin n, C.ginv q k m * A m) * C.gMat q k l := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => by rw [hgs k]; ring
  · rw [C.gN_Di_xi_nu hq i j, map_sub, FunLike.coe_sub, Pi.sub_apply, map_smul,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, C.hν_unit q hq, mul_one]
    simp only [map_sum, map_smul, clm_sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have h0 : ∑ k : Fin n, C.Γ q k i j * gN (C.x q) (C.xi q k) (C.ν q) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [nondeg_symm gN (C.x q), C.hν_orth_xi hq k, mul_zero]
    linarith

/-- Metric compatibility in coordinate form: `∂_k g_{ij} = ∑ l, Γ^l_{ki} g_{lj} + ∑ l, Γ^l_{kj} g_{il}`. -/
theorem pd_g_eq {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (k i j : Fin n) :
    pd k (fun p => C.gMat p i j) q =
      ∑ l : Fin n, C.Γ q l k i * C.gMat q l j + ∑ l : Fin n, C.Γ q l k j * C.gMat q i l := by
  have h := C.pd_gN_pair hq ((C.contMDiffAt_xi hq i).mdifferentiableAt (by simp))
    ((C.contMDiffAt_xi hq j).mdifferentiableAt (by simp)) k
  change pd k (fun p => C.gMat p i j) q = _ at h
  rw [h, C.gauss_formula hq k i, C.gauss_formula hq k j]
  simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, map_sum, clm_sum_apply,
    map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    C.hν_orth_xi hq, nondeg_symm gN (C.x q) (C.xi q i) (C.ν q), mul_zero, sub_zero]
  rfl

/-! ## 3. Intrinsic Covariant Calculus, `□`, Ricci (2.1)–(2.2), Gauss, Codazzi, and Eqs. (2.4), (2.8), (2.9) -/

/-- First covariant derivative of a scalar: `∇_i f = ∂_i f`. -/
def cov1 (_C : ChartFlow n gN c) (f : (Fin n → ℝ) × ℝ → ℝ) (q : (Fin n → ℝ) × ℝ) (i : Fin n) : ℝ :=
  pd i f q

/-- Covariant derivative of a covector `T_j`: `∇_i T_j = ∂_i T_j - Γ^m_{ij} T_m`. -/
def covCov (T : (Fin n → ℝ) × ℝ → Fin n → ℝ) (q : (Fin n → ℝ) × ℝ) (i j : Fin n) : ℝ :=
  pd i (fun p => T p j) q - ∑ m : Fin n, C.Γ q m i j * T q m

/-- Second covariant derivative of a scalar: `∇_i ∇_j f = ∂_i ∂_j f - Γ^m_{ij} ∂_m f`. -/
def cov2 (f : (Fin n → ℝ) × ℝ → ℝ) (q : (Fin n → ℝ) × ℝ) (i j : Fin n) : ℝ :=
  C.covCov (C.cov1 f) q i j

/-- Covariant derivative of a `(0, 2)` tensor `A_{ij}`:
`∇_k A_{ij} = ∂_k A_{ij} - Γ^m_{ki} A_{mj} - Γ^m_{kj} A_{im}`. -/
def cov02 (A : (Fin n → ℝ) × ℝ → Matrix (Fin n) (Fin n) ℝ) (q : (Fin n → ℝ) × ℝ) (k i j : Fin n) : ℝ :=
  pd k (fun p => A p i j) q -
    ∑ m : Fin n, C.Γ q m k i * A q m j -
    ∑ m : Fin n, C.Γ q m k j * A q i m

/-- Second covariant derivative of a covector `T_k`: `∇_i ∇_j T_k = ∇_02 (∇_cov T) i j k`. -/
def cov2Cov (T : (Fin n → ℝ) × ℝ → Fin n → ℝ) (q : (Fin n → ℝ) × ℝ) (i j k : Fin n) : ℝ :=
  C.cov02 (fun p => Matrix.of fun a b => C.covCov T p a b) q i j k

/-- Third covariant derivative of a scalar: `∇_k ∇_i ∇_j f`. -/
def cov3 (f : (Fin n → ℝ) × ℝ → ℝ) (q : (Fin n → ℝ) × ℝ) (k i j : Fin n) : ℝ :=
  C.cov02 (fun p => Matrix.of fun a b => C.cov2 f p a b) q k i j

/-- Second covariant derivative of a `(0, 2)` tensor `A_{ij}`:
`∇_l ∇_k A_{ij} = ∂_l (∇_k A_{ij}) - Γ^m_{lk} ∇_m A_{ij} - Γ^m_{li} ∇_k A_{mj} - Γ^m_{lj} ∇_k A_{im}`. -/
def cov2_02 (A : (Fin n → ℝ) × ℝ → Matrix (Fin n) (Fin n) ℝ) (q : (Fin n → ℝ) × ℝ) (l k i j : Fin n) : ℝ :=
  pd l (fun p => C.cov02 A p k i j) q -
    ∑ m : Fin n, C.Γ q m l k * C.cov02 A q m i j -
    ∑ m : Fin n, C.Γ q m l i * C.cov02 A q k m j -
    ∑ m : Fin n, C.Γ q m l j * C.cov02 A q k i m

/-- Covariant derivative of a `(2, 0)` tensor `B^{ij}`:
`∇_k B^{ij} = ∂_k B^{ij} + Γ^i_{km} B^{mj} + Γ^j_{km} B^{im}`. -/
def cov20 (B : (Fin n → ℝ) × ℝ → Matrix (Fin n) (Fin n) ℝ) (q : (Fin n → ℝ) × ℝ) (k i j : Fin n) : ℝ :=
  pd k (fun p => B p i j) q +
    ∑ m : Fin n, C.Γ q i k m * B q m j +
    ∑ m : Fin n, C.Γ q j k m * B q i m

/-- Covariant derivative of a `(1, 1)` tensor `M^j_i` (stored as `M q j i` = upper `j`, lower `i`):
`∇_k M^j_i = ∂_k M^j_i + Γ^j_{km} M^m_i - Γ^m_{ki} M^j_m`. -/
def cov11 (M : (Fin n → ℝ) × ℝ → Matrix (Fin n) (Fin n) ℝ) (q : (Fin n → ℝ) × ℝ) (k j i : Fin n) : ℝ :=
  pd k (fun p => M p j i) q +
    ∑ m : Fin n, C.Γ q j k m * M q m i -
    ∑ m : Fin n, C.Γ q m k i * M q j m

/-- **Eq. (2.3)** (p. 1052): Linearized elliptic operator `□ f = F^{ij} ∇_i ∇_j f`. -/
def box (f : (Fin n → ℝ) × ℝ → ℝ) (q : (Fin n → ℝ) × ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.cov2 f q i j

/-- `□ T_k = F^{ij} ∇_i ∇_j T_k` for a covector `T`. -/
def box_cov (T : (Fin n → ℝ) × ℝ → Fin n → ℝ) (q : (Fin n → ℝ) × ℝ) (k : Fin n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.cov2Cov T q i j k

/-- `□ A_{rs} = F^{ij} ∇_i ∇_j A_{rs}` for a `(0, 2)` tensor `A`. -/
def box_02 (A : (Fin n → ℝ) × ℝ → Matrix (Fin n) (Fin n) ℝ) (q : (Fin n → ℝ) × ℝ) (r s : Fin n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.cov2_02 A q i j r s

/-- Intrinsic metric compatibility `∇_k g_{ij} = 0`. -/
theorem cov02_g_eq_zero {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (k i j : Fin n) :
    C.cov02 C.gMat q k i j = 0 := by
  unfold cov02; rw [C.pd_g_eq hq k i j]; ring

/-- Intrinsic inverse metric compatibility `∇_k g^{ij} = 0`. -/
theorem cov20_ginv_eq_zero {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (k i j : Fin n) :
    C.cov20 C.ginv q k i j = 0 := by
  unfold cov20 ginv
  rw [pd_eq_pdir, pdir_matrix_inv ((C.contDiffAt_gMat hq).differentiableAt (by simp)) (C.gMat_det_isUnit hq) i j]
  simp_rw [show ∀ a b, pdir (dirS k) (fun p => C.gMat p a b) q = pd k (fun p => C.gMat p a b) q from
    fun _ _ => rfl, C.pd_g_eq hq k]
  have hgi_l : C.ginv q * C.gMat q = 1 := Matrix.nonsing_inv_mul _ (C.gMat_det_isUnit hq)
  have hgi_r : C.gMat q * C.ginv q = 1 := Matrix.mul_nonsing_inv _ (C.gMat_det_isUnit hq)
  have h1 : ∑ a : Fin n, ∑ b : Fin n, C.ginv q i a * C.ginv q b j *
      ∑ m : Fin n, C.Γ q m k a * C.gMat q m b = ∑ m : Fin n, C.Γ q j k m * C.ginv q i m := by
    calc ∑ a, ∑ b, C.ginv q i a * C.ginv q b j * ∑ m, C.Γ q m k a * C.gMat q m b
        = ∑ a, ∑ m, C.ginv q i a * C.Γ q m k a * ∑ b, C.gMat q m b * C.ginv q b j := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          refine Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ a, ∑ m, C.ginv q i a * C.Γ q m k a * (C.gMat q * C.ginv q) m j := by
          simp only [Matrix.mul_apply]
      _ = ∑ a, C.ginv q i a * C.Γ q j k a := by
          rw [hgi_r]
          refine Finset.sum_congr rfl fun a _ => by simp [Matrix.one_apply]
      _ = ∑ m, C.Γ q j k m * C.ginv q i m := Finset.sum_congr rfl fun m _ => by ring
  have h2 : ∑ a : Fin n, ∑ b : Fin n, C.ginv q i a * C.ginv q b j *
      ∑ m : Fin n, C.Γ q m k b * C.gMat q a m = ∑ m : Fin n, C.Γ q i k m * C.ginv q m j := by
    calc ∑ a, ∑ b, C.ginv q i a * C.ginv q b j * ∑ m, C.Γ q m k b * C.gMat q a m
        = ∑ b, ∑ m, C.ginv q b j * C.Γ q m k b * ∑ a, C.ginv q i a * C.gMat q a m := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          refine Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ b, ∑ m, C.ginv q b j * C.Γ q m k b * (C.ginv q * C.gMat q) i m := by
          simp only [Matrix.mul_apply]
      _ = ∑ b, C.ginv q b j * C.Γ q i k b := by
          rw [hgi_l]
          refine Finset.sum_congr rfl fun b _ => by simp [Matrix.one_apply]
      _ = ∑ m, C.Γ q i k m * C.ginv q m j := Finset.sum_congr rfl fun m _ => by ring
  have hsplit : ∑ a : Fin n, ∑ b : Fin n, C.ginv q i a * C.ginv q b j *
      ((∑ m, C.Γ q m k a * C.gMat q m b) + ∑ m, C.Γ q m k b * C.gMat q a m) =
      (∑ m, C.Γ q j k m * C.ginv q i m) + ∑ m, C.Γ q i k m * C.ginv q m j := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [h1, h2]
  change -(∑ a, ∑ b, C.ginv q i a * C.ginv q b j *
      ((∑ m, C.Γ q m k a * C.gMat q m b) + ∑ m, C.Γ q m k b * C.gMat q a m)) +
      (∑ m, C.Γ q i k m * C.ginv q m j) + ∑ m, C.Γ q j k m * C.ginv q i m = 0
  rw [hsplit]; ring

/-- Symmetry of the scalar Hessian: `∇_i ∇_j f = ∇_j ∇_i f`. -/
lemma cov2_symm {f : (Fin n → ℝ) × ℝ → ℝ} {q : (Fin n → ℝ) × ℝ} (hf : ContDiffAt ℝ 2 f q)
    (i j : Fin n) : C.cov2 f q i j = C.cov2 f q j i := by
  unfold cov2 covCov cov1
  rw [pd_comm (i := i) (j := j) hf]
  congr 1
  exact Finset.sum_congr rfl fun m _ => by rw [C.Γ_symm q m i j]

private lemma eventually_diff_of_smooth {f : (Fin n → ℝ) × ℝ → ℝ} {q : (Fin n → ℝ) × ℝ}
    (hf : ContDiffAt ℝ ∞ f q) : ∀ᶠ p in 𝓝 q, DifferentiableAt ℝ f p := by
  have h1 : ContDiffAt ℝ (1 : ℕ∞) f q := hf.of_le (by simp)
  exact (h1.eventually (by simp)).mono fun p hp => hp.differentiableAt one_ne_zero

/-- Basic linearity rules for `□` and **Equation (2.4)** (p. 1052):
`□(f₁ f₂) = f₁ □f₂ + f₂ □f₁ + 2 F^{ij} ∇_i f₁ ∇_j f₂`. -/
lemma box_const (a : ℝ) (q : (Fin n → ℝ) × ℝ) : C.box (fun _ => a) q = 0 := by
  unfold box cov2 covCov cov1
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have h0 : (fun p => pd j (fun _ => a) p) = fun _ => 0 := funext fun p => pd_const j a p
  rw [h0, pd_const]; simp [pd_const]

lemma box_add {f₁ f₂ : (Fin n → ℝ) × ℝ → ℝ} {q : (Fin n → ℝ) × ℝ}
    (hf₁ : ContDiffAt ℝ ∞ f₁ q) (hf₂ : ContDiffAt ℝ ∞ f₂ q) :
    C.box (fun p => f₁ p + f₂ p) q = C.box f₁ q + C.box f₂ q := by
  unfold box cov2 covCov cov1
  have hev : ∀ j, pd j (fun p => f₁ p + f₂ p) =ᶠ[𝓝 q] fun p => pd j f₁ p + pd j f₂ p := fun j => by
    filter_upwards [(eventually_diff_of_smooth hf₁).and (eventually_diff_of_smooth hf₂)] with p ⟨h1, h2⟩
    exact pd_add h1 h2
  have h1 : ∀ i j, pd i (pd j (fun p => f₁ p + f₂ p)) q = pd i (pd j f₁) q + pd i (pd j f₂) q := fun i j => by
    rw [pd_congr (hev j), pd_add ((contDiffAt_pd hf₁).differentiableAt (by simp))
      ((contDiffAt_pd hf₂).differentiableAt (by simp))]
  simp_rw [h1, pd_add (hf₁.differentiableAt (by simp)) (hf₂.differentiableAt (by simp))]
  simp only [mul_add, Finset.sum_add_distrib, sub_eq_add_neg, neg_add]
  ring

lemma box_sub {f₁ f₂ : (Fin n → ℝ) × ℝ → ℝ} {q : (Fin n → ℝ) × ℝ}
    (hf₁ : ContDiffAt ℝ ∞ f₁ q) (hf₂ : ContDiffAt ℝ ∞ f₂ q) :
    C.box (fun p => f₁ p - f₂ p) q = C.box f₁ q - C.box f₂ q := by
  have heq : (fun p => f₁ p - f₂ p) = fun p => f₁ p + (-1 : ℝ) * f₂ p := by funext p; ring
  have hneg : C.box (fun p => (-1 : ℝ) * f₂ p) q = -C.box f₂ q := by
    unfold box cov2 covCov cov1
    have hev : ∀ j, pd j (fun p => (-1 : ℝ) * f₂ p) =ᶠ[𝓝 q] fun p => (-1 : ℝ) * pd j f₂ p := fun j => by
      filter_upwards [eventually_diff_of_smooth hf₂] with p hp
      exact pd_const_mul (-1) hp
    have h1 : ∀ i j, pd i (pd j (fun p => (-1 : ℝ) * f₂ p)) q = (-1 : ℝ) * pd i (pd j f₂) q := fun i j => by
      rw [pd_congr (hev j), pd_const_mul (-1) ((contDiffAt_pd hf₂).differentiableAt (by simp))]
    simp_rw [h1, pd_const_mul (-1) (hf₂.differentiableAt (by simp))]
    simp only [mul_neg, neg_mul, one_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [heq, C.box_add hf₁ (contDiffAt_const.mul hf₂), hneg, sub_eq_add_neg]

lemma box_const_mul (a : ℝ) {f : (Fin n → ℝ) × ℝ → ℝ} {q : (Fin n → ℝ) × ℝ}
    (hf : ContDiffAt ℝ ∞ f q) :
    C.box (fun p => a * f p) q = a * C.box f q := by
  unfold box cov2 covCov cov1
  have hev : ∀ j, pd j (fun p => a * f p) =ᶠ[𝓝 q] fun p => a * pd j f p := fun j => by
    filter_upwards [eventually_diff_of_smooth hf] with p hp
    exact pd_const_mul a hp
  have h1 : ∀ i j, pd i (pd j (fun p => a * f p)) q = a * pd i (pd j f) q := fun i j => by
    rw [pd_congr (hev j), pd_const_mul a ((contDiffAt_pd hf).differentiableAt (by simp))]
  simp_rw [h1, pd_const_mul a (hf.differentiableAt (by simp))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : ∑ m : Fin n, C.Γ q m i j * (a * pd m f q) = a * ∑ m : Fin n, C.Γ q m i j * pd m f q := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
  rw [hs]; ring

/-- **Equation (2.4)** (p. 1052): product rule for `□`:
`□(f₁ f₂) = f₁ □f₂ + f₂ □f₁ + 2 F^{ij} ∇_i f₁ ∇_j f₂`. -/
theorem box_mul {f₁ f₂ : (Fin n → ℝ) × ℝ → ℝ} {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω)
    (hf₁ : ContDiffAt ℝ ∞ f₁ q) (hf₂ : ContDiffAt ℝ ∞ f₂ q) :
    C.box (fun p => f₁ p * f₂ p) q =
      f₁ q * C.box f₂ q + f₂ q * C.box f₁ q +
        2 * ∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.cov1 f₁ q i * C.cov1 f₂ q j := by
  have hFsym : ∀ i j, C.Fup_c q j i = C.Fup_c q i j := fun i j => by
    have := congrFun (congrFun (C.Fup_c_symm hq) i) j; simpa [Matrix.transpose_apply] using this
  have hcov2_mul : ∀ i j, C.cov2 (fun p => f₁ p * f₂ p) q i j =
      f₁ q * C.cov2 f₂ q i j + f₂ q * C.cov2 f₁ q i j +
        C.cov1 f₁ q i * C.cov1 f₂ q j + C.cov1 f₁ q j * C.cov1 f₂ q i := fun i j => by
    unfold cov2 covCov cov1
    have hev : pd j (fun p => f₁ p * f₂ p) =ᶠ[𝓝 q] fun p => pd j f₁ p * f₂ p + f₁ p * pd j f₂ p := by
      filter_upwards [(eventually_diff_of_smooth hf₁).and (eventually_diff_of_smooth hf₂)] with p ⟨h1, h2⟩
      exact pd_mul h1 h2
    rw [pd_congr hev,
      pd_add (((contDiffAt_pd hf₁).mul hf₂).differentiableAt (by simp))
             ((hf₁.mul (contDiffAt_pd hf₂)).differentiableAt (by simp)),
      pd_mul ((contDiffAt_pd hf₁).differentiableAt (by simp)) (hf₂.differentiableAt (by simp)),
      pd_mul (hf₁.differentiableAt (by simp)) ((contDiffAt_pd hf₂).differentiableAt (by simp))]
    have hsum : ∑ m : Fin n, C.Γ q m i j * pd m (fun p => f₁ p * f₂ p) q =
        f₂ q * ∑ m, C.Γ q m i j * pd m f₁ q + f₁ q * ∑ m, C.Γ q m i j * pd m f₂ q := by
      simp_rw [pd_mul (hf₁.differentiableAt (by simp)) (hf₂.differentiableAt (by simp)),
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsum]; ring
  unfold box
  simp_rw [hcov2_mul]
  have hcross : ∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * (C.cov1 f₁ q j * C.cov1 f₂ q i) =
      ∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.cov1 f₁ q i * C.cov1 f₂ q j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hFsym i j]; ring
  calc ∑ i, ∑ j, C.Fup_c q i j *
        (f₁ q * C.cov2 f₂ q i j + f₂ q * C.cov2 f₁ q i j +
          C.cov1 f₁ q i * C.cov1 f₂ q j + C.cov1 f₁ q j * C.cov1 f₂ q i)
      = (∑ i, ∑ j, C.Fup_c q i j * (f₁ q * C.cov2 f₂ q i j)) +
        (∑ i, ∑ j, C.Fup_c q i j * (f₂ q * C.cov2 f₁ q i j)) +
        (∑ i, ∑ j, C.Fup_c q i j * (C.cov1 f₁ q i * C.cov1 f₂ q j)) +
        (∑ i, ∑ j, C.Fup_c q i j * (C.cov1 f₁ q j * C.cov1 f₂ q i)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
    _ = f₁ q * (∑ i, ∑ j, C.Fup_c q i j * C.cov2 f₂ q i j) +
        f₂ q * (∑ i, ∑ j, C.Fup_c q i j * C.cov2 f₁ q i j) +
        2 * ∑ i, ∑ j, C.Fup_c q i j * C.cov1 f₁ q i * C.cov1 f₂ q j := by
          rw [hcross]
          have ha : ∑ i, ∑ j, C.Fup_c q i j * (f₁ q * C.cov2 f₂ q i j) =
              f₁ q * ∑ i, ∑ j, C.Fup_c q i j * C.cov2 f₂ q i j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          have hb : ∑ i, ∑ j, C.Fup_c q i j * (f₂ q * C.cov2 f₁ q i j) =
              f₂ q * ∑ i, ∑ j, C.Fup_c q i j * C.cov2 f₁ q i j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          have hc : ∑ i, ∑ j, C.Fup_c q i j * (C.cov1 f₁ q i * C.cov1 f₂ q j) =
              ∑ i, ∑ j, C.Fup_c q i j * C.cov1 f₁ q i * C.cov1 f₂ q j :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          rw [ha, hb, hc]; ring

/-- Elliptic sign of `□` at a spatial local minimum/maximum (when `F^{ij}` is positive definite). -/
theorem box_nonneg_of_isLocalMin {q : (Fin n → ℝ) × ℝ}
    (hFpd : (C.Fup_c q).PosDef)
    {φ : (Fin n → ℝ) × ℝ → ℝ} (hφ : ContDiffAt ℝ 2 φ q)
    (hmin : IsLocalMin (fun u => φ (u, q.2)) q.1) :
    0 ≤ C.box φ q := by
  have h1 : ∀ m, C.cov1 φ q m = 0 := fun m =>
    pd_eq_zero_of_isLocalMin (hφ.differentiableAt (by norm_num)) hmin m
  have h2 : C.box φ q = ∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * pd i (pd j φ) q := by
    unfold box cov2 covCov cov1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [show ∀ m, pd m φ q = 0 from h1]
  rw [h2]
  exact trace_posDef_hess_nonneg_of_isLocalMin hFpd hφ hmin

theorem box_nonpos_of_isLocalMax {q : (Fin n → ℝ) × ℝ}
    (hFpd : (C.Fup_c q).PosDef)
    {φ : (Fin n → ℝ) × ℝ → ℝ} (hφ : ContDiffAt ℝ 2 φ q)
    (hmax : IsLocalMax (fun u => φ (u, q.2)) q.1) :
    C.box φ q ≤ 0 := by
  have h1 : ∀ m, C.cov1 φ q m = 0 := fun m =>
    pd_eq_zero_of_isLocalMax (hφ.differentiableAt (by norm_num)) hmax m
  have h2 : C.box φ q = ∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * pd i (pd j φ) q := by
    unfold box cov2 covCov cov1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [show ∀ m, pd m φ q = 0 from h1]
  rw [h2]
  exact trace_posDef_hess_nonpos_of_isLocalMax hFpd hφ hmax

/-! ### Intrinsic Riemann Tensor `R_{ijk}^l`, Ricci Identities (2.1)–(2.2), Gauss, and Codazzi -/

/-- Intrinsic Riemann curvature tensor `R_{ijk}^l = ∂_i Γ^l_{jk} - ∂_j Γ^l_{ik} + Γ^l_{ip} Γ^p_{jk} - Γ^l_{jp} Γ^p_{ik}`. -/
def R_op (q : (Fin n → ℝ) × ℝ) (i j k l : Fin n) : ℝ :=
  pd i (fun p => C.Γ p l j k) q - pd j (fun p => C.Γ p l i k) q +
    ∑ p : Fin n, C.Γ q l i p * C.Γ q p j k -
    ∑ p : Fin n, C.Γ q l j p * C.Γ q p i k

/-- **Ricci identity (Eq. (2.2), p. 1052)** for any smooth covector `T_k`:
`∇_i ∇_j T_k - ∇_j ∇_i T_k = -∑ l, R_{ijk}^l T_l`. -/
theorem ricci_cov {T : (Fin n → ℝ) × ℝ → Fin n → ℝ} {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω)
    (hT : ∀ k, ContDiffAt ℝ ∞ (fun p => T p k) q) (i j k : Fin n) :
    C.cov2Cov T q i j k - C.cov2Cov T q j i k = -∑ l : Fin n, C.R_op q i j k l * T q l := by
  have hcov_sm : ∀ a b, ContDiffAt ℝ ∞ (fun p => C.covCov T p a b) q := fun a b => by
    unfold covCov
    exact (contDiffAt_pd (hT b)).sub
      (ContDiffAt.sum fun m _ => (C.contDiffAt_Γ hq m a b).mul (hT m))
  have hexp : ∀ a b, C.cov2Cov T q a b k =
      pd a (pd b (fun p => T p k)) q -
        (∑ l, pd a (fun p => C.Γ p l b k) q * T q l) -
        (∑ l, C.Γ q l b k * pd a (fun p => T p l) q) -
        (∑ m, C.Γ q m a b * C.covCov T q m k) -
        (∑ m, C.Γ q m a k * pd b (fun p => T p m) q) +
        (∑ m, ∑ l, C.Γ q m a k * C.Γ q l b m * T q l) := fun a b => by
    unfold cov2Cov cov02
    simp only [Matrix.of_apply]
    have hpd_cov : pd a (fun p => C.covCov T p b k) q =
        pd a (pd b (fun p => T p k)) q -
          (∑ l, pd a (fun p => C.Γ p l b k) q * T q l) -
          (∑ l, C.Γ q l b k * pd a (fun p => T p l) q) := by
      unfold covCov
      rw [pd_sub ((contDiffAt_pd (hT k)).differentiableAt (by simp))
        (DifferentiableAt.fun_sum fun l _ =>
          ((C.contDiffAt_Γ hq l b k).mul (hT l)).differentiableAt (by simp)),
        pd_sum _ fun l _ => ((C.contDiffAt_Γ hq l b k).mul (hT l)).differentiableAt (by simp)]
      have hmul_sum : ∑ l, pd a (fun p => C.Γ p l b k * T p l) q =
          (∑ l, pd a (fun p => C.Γ p l b k) q * T q l) +
          (∑ l, C.Γ q l b k * pd a (fun p => T p l) q) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ =>
          pd_mul ((C.contDiffAt_Γ hq l b k).differentiableAt (by simp))
            ((hT l).differentiableAt (by simp))
      rw [hmul_sum]; ring
    have hterm3 : ∑ m, C.Γ q m a k * C.covCov T q b m =
        (∑ m, C.Γ q m a k * pd b (fun p => T p m) q) -
        ∑ m, ∑ l, C.Γ q m a k * C.Γ q l b m * T q l := by
      unfold covCov
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hpd_cov, hterm3]; ring
  rw [hexp i j, hexp j i, pd_comm (i := j) (j := i) ((hT k).of_le (by simp))]
  have hsym_Γ : ∑ m, C.Γ q m i j * C.covCov T q m k = ∑ m, C.Γ q m j i * C.covCov T q m k :=
    Finset.sum_congr rfl fun m _ => by rw [C.Γ_symm q m i j]
  have hq1 : ∑ m, ∑ l, C.Γ q m i k * C.Γ q l j m * T q l =
      ∑ l, (∑ p, C.Γ q l j p * C.Γ q p i k) * T q l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hq2 : ∑ m, ∑ l, C.Γ q m j k * C.Γ q l i m * T q l =
      ∑ l, (∑ p, C.Γ q l i p * C.Γ q p j k) * T q l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hsym_Γ, hq1, hq2]
  unfold R_op
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- Ricci identity for a scalar's third covariant derivatives:
`∇_i ∇_j ∇_k f - ∇_j ∇_i ∇_k f = -∑ l, R_{ijk}^l ∇_l f`. -/
theorem ricci_scalar_3 {f : (Fin n → ℝ) × ℝ → ℝ} {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω)
    (hf : ContDiffAt ℝ ∞ f q) (i j k : Fin n) :
    C.cov3 f q i j k - C.cov3 f q j i k = -∑ l : Fin n, C.R_op q i j k l * C.cov1 f q l :=
  C.ricci_cov hq (fun _ => contDiffAt_pd hf) i j k

/-- **Ricci identity (Eqs. (2.1)–(2.2))** for any smooth `(0, 2)` tensor `A_{kl}`:
`∇_i ∇_j A_{kl} - ∇_j ∇_i A_{kl} = -∑ m, R_{ijk}^m A_{ml} - ∑ m, R_{ijl}^m A_{km}`. -/
theorem ricci_02 {A : (Fin n → ℝ) × ℝ → Matrix (Fin n) (Fin n) ℝ} {q : (Fin n → ℝ) × ℝ}
    (hq : q ∈ C.Ω) (hA : ∀ r s, ContDiffAt ℝ ∞ (fun p => A p r s) q) (i j k l : Fin n) :
    C.cov2_02 A q i j k l - C.cov2_02 A q j i k l =
      -∑ m : Fin n, C.R_op q i j k m * A q m l -
      ∑ m : Fin n, C.R_op q i j l m * A q k m := by
  have hexp : ∀ a b, C.cov2_02 A q a b k l =
      pd a (pd b (fun p => A p k l)) q -
        (∑ m, pd a (fun p => C.Γ p m b k) q * A q m l) -
        (∑ m, C.Γ q m b k * pd a (fun p => A p m l) q) -
        (∑ m, pd a (fun p => C.Γ p m b l) q * A q k m) -
        (∑ m, C.Γ q m b l * pd a (fun p => A p k m) q) -
        (∑ m, C.Γ q m a b * C.cov02 A q m k l) -
        (∑ m, C.Γ q m a k * pd b (fun p => A p m l) q) +
        (∑ m, ∑ r, C.Γ q m a k * C.Γ q r b m * A q r l) +
        (∑ m, ∑ r, C.Γ q m a k * C.Γ q r b l * A q m r) -
        (∑ m, C.Γ q m a l * pd b (fun p => A p k m) q) +
        (∑ m, ∑ r, C.Γ q m a l * C.Γ q r b k * A q r m) +
        (∑ m, ∑ r, C.Γ q m a l * C.Γ q r b m * A q k r) := fun a b => by
    unfold cov2_02
    have hpd_cov : pd a (fun p => C.cov02 A p b k l) q =
        pd a (pd b (fun p => A p k l)) q -
          (∑ m, pd a (fun p => C.Γ p m b k) q * A q m l) -
          (∑ m, C.Γ q m b k * pd a (fun p => A p m l) q) -
          (∑ m, pd a (fun p => C.Γ p m b l) q * A q k m) -
          (∑ m, C.Γ q m b l * pd a (fun p => A p k m) q) := by
      unfold cov02
      have h1 : DifferentiableAt ℝ (pd b (fun p => A p k l)) q :=
        (contDiffAt_pd (hA k l)).differentiableAt (by simp)
      have h2 : DifferentiableAt ℝ (fun p => ∑ m, C.Γ p m b k * A p m l) q :=
        DifferentiableAt.fun_sum fun m _ =>
          ((C.contDiffAt_Γ hq m b k).mul (hA m l)).differentiableAt (by simp)
      have h3 : DifferentiableAt ℝ (fun p => ∑ m, C.Γ p m b l * A p k m) q :=
        DifferentiableAt.fun_sum fun m _ =>
          ((C.contDiffAt_Γ hq m b l).mul (hA k m)).differentiableAt (by simp)
      rw [pd_sub (h1.fun_sub h2) h3, pd_sub h1 h2,
        pd_sum _ fun m _ => ((C.contDiffAt_Γ hq m b k).mul (hA m l)).differentiableAt (by simp),
        pd_sum _ fun m _ => ((C.contDiffAt_Γ hq m b l).mul (hA k m)).differentiableAt (by simp)]
      have hs1 : ∑ m, pd a (fun p => C.Γ p m b k * A p m l) q =
          (∑ m, pd a (fun p => C.Γ p m b k) q * A q m l) +
          (∑ m, C.Γ q m b k * pd a (fun p => A p m l) q) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ =>
          pd_mul ((C.contDiffAt_Γ hq m b k).differentiableAt (by simp))
            ((hA m l).differentiableAt (by simp))
      have hs2 : ∑ m, pd a (fun p => C.Γ p m b l * A p k m) q =
          (∑ m, pd a (fun p => C.Γ p m b l) q * A q k m) +
          (∑ m, C.Γ q m b l * pd a (fun p => A p k m) q) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ =>
          pd_mul ((C.contDiffAt_Γ hq m b l).differentiableAt (by simp))
            ((hA k m).differentiableAt (by simp))
      rw [hs1, hs2]; ring
    have ht3 : ∑ m, C.Γ q m a k * C.cov02 A q b m l =
        (∑ m, C.Γ q m a k * pd b (fun p => A p m l) q) -
        (∑ m, ∑ r, C.Γ q m a k * C.Γ q r b m * A q r l) -
        (∑ m, ∑ r, C.Γ q m a k * C.Γ q r b l * A q m r) := by
      unfold cov02
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun m _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      · refine Finset.sum_congr rfl fun m _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    have ht4 : ∑ m, C.Γ q m a l * C.cov02 A q b k m =
        (∑ m, C.Γ q m a l * pd b (fun p => A p k m) q) -
        (∑ m, ∑ r, C.Γ q m a l * C.Γ q r b k * A q r m) -
        (∑ m, ∑ r, C.Γ q m a l * C.Γ q r b m * A q k r) := by
      unfold cov02
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun m _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      · refine Finset.sum_congr rfl fun m _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    rw [hpd_cov, ht3, ht4]; ring
  rw [hexp i j, hexp j i, pd_comm (i := j) (j := i) ((hA k l).of_le (by simp))]
  have hsym_Γ : ∑ m, C.Γ q m i j * C.cov02 A q m k l = ∑ m, C.Γ q m j i * C.cov02 A q m k l :=
    Finset.sum_congr rfl fun m _ => by rw [C.Γ_symm q m i j]
  have hcross1 : ∑ m, ∑ r, C.Γ q m i k * C.Γ q r j l * A q m r =
      ∑ m, ∑ r, C.Γ q m j l * C.Γ q r i k * A q r m := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => by ring
  have hcross2 : ∑ m, ∑ r, C.Γ q m i l * C.Γ q r j k * A q r m =
      ∑ m, ∑ r, C.Γ q m j k * C.Γ q r i l * A q m r := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => by ring
  have hq_k1 : ∑ m, ∑ r, C.Γ q m i k * C.Γ q r j m * A q r l =
      ∑ r, (∑ m, C.Γ q r j m * C.Γ q m i k) * A q r l := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
  have hq_k2 : ∑ m, ∑ r, C.Γ q m j k * C.Γ q r i m * A q r l =
      ∑ r, (∑ m, C.Γ q r i m * C.Γ q m j k) * A q r l := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
  have hq_l1 : ∑ m, ∑ r, C.Γ q m i l * C.Γ q r j m * A q k r =
      ∑ r, (∑ m, C.Γ q r j m * C.Γ q m i l) * A q k r := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
  have hq_l2 : ∑ m, ∑ r, C.Γ q m j l * C.Γ q r i m * A q k r =
      ∑ r, (∑ m, C.Γ q r i m * C.Γ q m j l) * A q k r := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
  rw [hsym_Γ, hcross1, hcross2, hq_k1, hq_k2, hq_l1, hq_l2]
  unfold R_op
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- Helper: ambient tangential second derivative `gN(∇̄_i (∇̄_j (∂_k x)), ∂_l x)`. -/
lemma gN_Di_Di_xi_xi {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j k l : Fin n) :
    gN (C.x q) (C.Di (fun p => C.Di (fun r => C.xi r k) p j) q i) (C.xi q l) =
      ∑ m : Fin n, (pd i (fun p => C.Γ p m j k) q + ∑ r : Fin n, C.Γ q r j k * C.Γ q m i r) *
        C.gMat q m l - C.hMat q j k * C.hMat q i l := by
  have hS_sm : ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) IN.tangent ∞
      (fun p => TotalSpace.mk' EN (C.x p) (C.Di (fun r => C.xi r k) p j)) q :=
    C.contMDiffAt_Di (C.contMDiffAt_xi hq k) j
  have hpair := C.pd_gN_pair hq (hS_sm.mdifferentiableAt (by simp))
    ((C.contMDiffAt_xi hq l).mdifferentiableAt (by simp)) i
  -- Evaluate LHS `pd i (fun p => gN(∇̄_j ∂_k x, ∂_l x))` using Gauss formula `gN(∇̄_j ∂_k x, ∂_l x) = ∑ m, Γ^m_{jk} g_{ml}`!
  have hev : (fun p => gN (C.x p) (C.Di (fun r => C.xi r k) p j) (C.xi p l)) =ᶠ[𝓝 q]
      fun p => ∑ m : Fin n, C.Γ p m j k * C.gMat p m l := by
    filter_upwards [C.isOpen_Ω.mem_nhds hq] with p hp
    rw [C.gauss_formula hp j k]
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, map_sum, clm_sum_apply,
      map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      C.hν_orth_xi hp l, mul_zero, sub_zero]
    rfl
  rw [pd_congr hev, pd_sum _ fun m _ =>
    ((C.contDiffAt_Γ hq m j k).mul (C.contDiffAt_gMat_entry hq m l)).differentiableAt (by simp)] at hpair
  have hterm1 : ∑ m, pd i (fun p => C.Γ p m j k * C.gMat p m l) q =
      (∑ m, pd i (fun p => C.Γ p m j k) q * C.gMat q m l) +
      (∑ m, ∑ r, C.Γ q m j k * C.Γ q r i m * C.gMat q r l) +
      (∑ m, ∑ r, C.Γ q m j k * C.Γ q r i l * C.gMat q m r) := by
    have hmul : ∀ m, pd i (fun p => C.Γ p m j k * C.gMat p m l) q =
        pd i (fun p => C.Γ p m j k) q * C.gMat q m l +
        (∑ r, C.Γ q m j k * C.Γ q r i m * C.gMat q r l) +
        (∑ r, C.Γ q m j k * C.Γ q r i l * C.gMat q m r) := fun m => by
      rw [pd_mul ((C.contDiffAt_Γ hq m j k).differentiableAt (by simp))
        ((C.contDiffAt_gMat_entry hq m l).differentiableAt (by simp)), C.pd_g_eq hq i m l,
        mul_add, Finset.mul_sum, Finset.mul_sum, ← add_assoc]
      congr 1; · congr 1; refine Finset.sum_congr rfl fun r _ => by ring
      · refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hmul, Finset.sum_add_distrib]
  -- Evaluate the second term `gN(∇̄_j ∂_k x, ∇̄_i ∂_l x)` using Gauss formula!
  have hterm2 : gN (C.x q) (C.Di (fun r => C.xi r k) q j) (C.Di (fun r => C.xi r l) q i) =
      (∑ m, ∑ r, C.Γ q m j k * C.Γ q r i l * C.gMat q m r) + C.hMat q j k * C.hMat q i l := by
    rw [C.gauss_formula hq j k, C.gauss_formula hq i l]
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, map_sum, clm_sum_apply,
      map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      C.hν_unit q hq, C.hν_orth_xi hq, nondeg_symm gN (C.x q) (C.xi q _) (C.ν q),
      mul_zero, mul_one, Finset.sum_const_zero, sub_zero, zero_sub]
    have hsum : ∑ x, C.Γ q x i l * ∑ x_1, C.Γ q x_1 j k * gN (C.x q) (C.xi q x_1) (C.xi q x) =
        ∑ m, ∑ r, C.Γ q m j k * C.Γ q r i l * C.gMat q m r := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => by
        change C.Γ q r i l * (C.Γ q m j k * C.gMat q m r) = _; ring
    rw [hsum]; ring
  rw [hterm1, hterm2] at hpair
  have hswap : ∑ m : Fin n, ∑ r : Fin n, C.Γ q m j k * C.Γ q r i m * C.gMat q r l =
      ∑ m : Fin n, (∑ r : Fin n, C.Γ q r j k * C.Γ q m i r) * C.gMat q m l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]
  simp_rw [add_mul, Finset.sum_add_distrib]
  linarith

/-- **Gauss equation (lowered)** (§2, p. 1052):
`R_{ijkl} = ∑ m, R_{ijk}^m g_{ml} = c (g_{jk} g_{il} - g_{ik} g_{jl}) + h_{jk} h_{il} - h_{ik} h_{jl}`. -/
theorem gauss_eq_lower {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j k l : Fin n) :
    ∑ m : Fin n, C.R_op q i j k m * C.gMat q m l =
      c * (C.gMat q j k * C.gMat q i l - C.gMat q i k * C.gMat q j l) +
        C.hMat q j k * C.hMat q i l - C.hMat q i k * C.hMat q j l := by
  have := nondegLCContMDiff gN
  have hcomm := C.Di_Di_sub (C.contMDiffAt_xi hq k) i j
  have hpair := congrArg (fun ξ => gN (C.x q) ξ (C.xi q l)) hcomm
  rw [map_sub, FunLike.coe_sub, Pi.sub_apply,
    C.gN_Di_Di_xi_xi hq i j k l, C.gN_Di_Di_xi_xi hq j i k l] at hpair
  change _ = nondegRm gN (C.x q) (C.xi q i) (C.xi q j) (C.xi q k) (C.xi q l) at hpair
  rw [C.hcurv (C.x q) (C.xi q i) (C.xi q j) (C.xi q k) (C.xi q l)] at hpair
  change _ = c * (C.gMat q j k * C.gMat q i l - C.gMat q i k * C.gMat q j l) at hpair
  unfold R_op
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∀ a b, ∑ m, (∑ r, C.Γ q r a k * C.Γ q m b r) * C.gMat q m l =
      ∑ m, (∑ r, C.Γ q m b r * C.Γ q r a k) * C.gMat q m l := fun a b =>
    Finset.sum_congr rfl fun m _ => by
      congr 1; refine Finset.sum_congr rfl fun r _ => by ring
  simp only [add_mul, Finset.sum_add_distrib] at hpair
  rw [h1 j i, h1 i j] at hpair
  linarith

/-- **Gauss equation (mixed)** (§2, p. 1052):
`R_{ijk}^l = c (g_{jk} δ_i^l - g_{ik} δ_j^l) + h_{jk} h_i^l - h_{ik} h_j^l`. -/
theorem gauss_eq {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j k l : Fin n) :
    C.R_op q i j k l =
      c * (C.gMat q j k * (if l = i then 1 else 0) - C.gMat q i k * (if l = j then 1 else 0)) +
        C.hMat q j k * C.hMix q l i - C.hMat q i k * C.hMix q l j := by
  have hg_u := C.gMat_det_isUnit hq
  have hgi_r : C.gMat q * C.ginv q = 1 := Matrix.mul_nonsing_inv _ hg_u
  have hgi_s : ∀ a b, C.ginv q a b = C.ginv q b a := fun a b => by
    have := congrFun (congrFun (C.ginv_symm (q := q)) b) a; simpa [Matrix.transpose_apply] using this
  have hgs : ∀ a b, C.gMat q a b = C.gMat q b a := fun a b => by
    have := congrFun (congrFun (C.gMat_symm q) b) a; simpa [Matrix.transpose_apply] using this
  have hhs : ∀ a b, C.hMat q a b = C.hMat q b a := fun a b => by
    have := congrFun (congrFun (C.hMat_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have hsum : ∑ r : Fin n, (∑ m : Fin n, C.R_op q i j k m * C.gMat q m r) * C.ginv q r l =
      C.R_op q i j k l := by
    calc ∑ r, (∑ m, C.R_op q i j k m * C.gMat q m r) * C.ginv q r l
        = ∑ m, C.R_op q i j k m * ∑ r, C.gMat q m r * C.ginv q r l := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ m, C.R_op q i j k m * (C.gMat q * C.ginv q) m l := by simp only [Matrix.mul_apply]
      _ = C.R_op q i j k l := by rw [hgi_r]; simp [Matrix.one_apply]
  rw [← hsum]
  simp_rw [C.gauss_eq_lower hq i j k]
  have hcontract_g : ∀ a : Fin n, ∑ r : Fin n, C.gMat q a r * C.ginv q r l = if l = a then 1 else 0 := fun a => by
    have := congrFun (congrFun hgi_r a) l
    simp only [Matrix.mul_apply, Matrix.one_apply] at this
    rw [this]; by_cases h : a = l
    · subst h; simp
    · simp [h, Ne.symm h]
  have hcontract_h : ∀ a : Fin n, ∑ r : Fin n, C.hMat q a r * C.ginv q r l = C.hMix q l a := fun a => by
    unfold hMix; simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => by rw [hhs a r, hgi_s r l]; ring
  calc ∑ r, (c * (C.gMat q j k * C.gMat q i r - C.gMat q i k * C.gMat q j r) +
          C.hMat q j k * C.hMat q i r - C.hMat q i k * C.hMat q j r) * C.ginv q r l
      = c * (C.gMat q j k * (∑ r, C.gMat q i r * C.ginv q r l) -
          C.gMat q i k * (∑ r, C.gMat q j r * C.ginv q r l)) +
        C.hMat q j k * (∑ r, C.hMat q i r * C.ginv q r l) -
        C.hMat q i k * (∑ r, C.hMat q j r * C.ginv q r l) := by
          simp_rw [Finset.mul_sum, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          congr 1
          · congr 1
            · rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun r _ => by ring
            · refine Finset.sum_congr rfl fun r _ => by ring
          · refine Finset.sum_congr rfl fun r _ => by ring
    _ = _ := by rw [hcontract_g i, hcontract_g j, hcontract_h i, hcontract_h j]

/-- **Codazzi equation** (§2, p. 1052): `∇_i h_{jk} = ∇_j h_{ik}` in a constant-curvature space form. -/
theorem codazzi {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j k : Fin n) :
    C.cov02 C.hMat q i j k = C.cov02 C.hMat q j i k := by
  have := nondegLCContMDiff gN
  -- Compute `gN(∇̄_i ∇̄_j ν, ∂_k x)` via `pd i (gN(∇̄_j ν, ∂_k x))` and Gauss formula:
  have hterm : ∀ a b, gN (C.x q) (C.Di (fun p => C.Di C.ν p b) q a) (C.xi q k) =
      C.cov02 C.hMat q a b k + ∑ m : Fin n, C.Γ q m a b * C.hMat q m k := fun a b => by
    have hp := C.pd_gN_pair hq ((C.contMDiffAt_Di (C.hν_sm q hq) b).mdifferentiableAt (by simp))
      ((C.contMDiffAt_xi hq k).mdifferentiableAt (by simp)) a
    change pd a (fun p => C.hMat p b k) q = _ at hp
    rw [C.gauss_formula hq a k] at hp
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, C.gN_Di_nu_nu hq b, mul_zero, sub_zero] at hp
    unfold cov02
    have hsum : ∑ m, C.Γ q m a k * gN (C.x q) (C.Di C.ν q b) (C.xi q m) =
        ∑ m, C.Γ q m a k * C.hMat q b m := rfl
    rw [hsum] at hp
    linarith
  have hcomm := C.Di_Di_sub (C.hν_sm q hq) i j
  have hpair := congrArg (fun ξ => gN (C.x q) ξ (C.xi q k)) hcomm
  rw [map_sub, FunLike.coe_sub, Pi.sub_apply, hterm i j, hterm j i] at hpair
  change _ = nondegRm gN (C.x q) (C.xi q i) (C.xi q j) (C.ν q) (C.xi q k) at hpair
  rw [C.hcurv (C.x q) (C.xi q i) (C.xi q j) (C.ν q) (C.xi q k),
    nondeg_symm gN (C.x q) (C.xi q j) (C.ν q), nondeg_symm gN (C.x q) (C.xi q i) (C.ν q),
    C.hν_orth_xi hq j, C.hν_orth_xi hq i] at hpair
  have hsym : ∑ m : Fin n, C.Γ q m i j * C.hMat q m k = ∑ m : Fin n, C.Γ q m j i * C.hMat q m k :=
    Finset.sum_congr rfl fun m _ => by rw [C.Γ_symm q m i j]
  linarith

lemma cov02_hMat_symm_23 {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j k : Fin n) :
    C.cov02 C.hMat q i j k = C.cov02 C.hMat q i k j := by
  unfold cov02
  have heq : (fun p => C.hMat p j k) =ᶠ[𝓝 q] fun p => C.hMat p k j := by
    filter_upwards [C.isOpen_Ω.mem_nhds hq] with p hp
    have := congrFun (congrFun (C.hMat_symm hp) k) j; simpa [Matrix.transpose_apply] using this
  have hhs : ∀ a b, C.hMat q a b = C.hMat q b a := fun a b => by
    have := congrFun (congrFun (C.hMat_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  rw [pd_congr heq]
  have hs1 : ∑ m, C.Γ q m i j * C.hMat q m k = ∑ m, C.Γ q m i j * C.hMat q k m :=
    Finset.sum_congr rfl fun m _ => by rw [hhs m k]
  have hs2 : ∑ m, C.Γ q m i k * C.hMat q j m = ∑ m, C.Γ q m i k * C.hMat q m j :=
    Finset.sum_congr rfl fun m _ => by rw [hhs j m]
  rw [hs1, hs2]; ring

lemma codazzi_symm_13 {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j k : Fin n) :
    C.cov02 C.hMat q i j k = C.cov02 C.hMat q k j i := by
  rw [C.cov02_hMat_symm_23 hq i j k, C.codazzi hq i k j, C.cov02_hMat_symm_23 hq k i j]

/-! ### Covariant Chain Rules for `F` and `F^{ij}` (Eqs. (2.8) & (2.9)) -/

/-- Helper: directional derivative of the Weingarten matrix `W = g⁻¹ * h` along `∂_k`:
`∂_k W = g⁻¹ * (∇_k h) - (Γ_kᵀ * W - W * Γ_kᵀ)` where `(Γ_k)_{am} = Γ^m_{ka}`. -/
lemma fderiv_W_pd {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (k : Fin n) :
    let Γk : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a m => C.Γ q m k a
    fderiv ℝ (fun p => C.ginv p * C.hMat p) q (dirS k) =
      C.ginv q * (Matrix.of fun a b => C.cov02 C.hMat q k a b) -
        (Γkᵀ * (C.ginv q * C.hMat q) - (C.ginv q * C.hMat q) * Γkᵀ) := by
  intro Γk
  have hg_diff := (C.contDiffAt_gMat hq).differentiableAt (by simp)
  have hh_diff := (C.contDiffAt_hMat hq).differentiableAt (by simp)
  have hgi_diff := (C.contDiffAt_ginv hq).differentiableAt (by simp)
  have hg_u := C.gMat_det_isUnit hq
  -- Entrywise differentiation of `W p = ginv p * hMat p`:
  have hW_entry : ∀ i j : Fin n,
      (fderiv ℝ (fun p => C.ginv p * C.hMat p) q (dirS k)) i j =
        pd k (fun p => (C.ginv p * C.hMat p) i j) q := fun i j => by
    let ev : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M => M i j
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    have hW_diff : DifferentiableAt ℝ (fun p => C.ginv p * C.hMat p) q := by
      have h1 : ContDiffAt ℝ ∞ (fun p => C.ginv p * C.hMat p) q :=
        contDiffAt_matrix_of_entries fun a b => C.contDiffAt_hMix_entry hq a b
      exact h1.differentiableAt (by simp)
    have hc := ev.hasFDerivAt.comp q hW_diff.hasFDerivAt
    unfold pd; change _ = fderiv ℝ (ev ∘ fun p => C.ginv p * C.hMat p) q (dirS k)
    rw [hc.fderiv]; rfl
  ext i j
  rw [hW_entry i j]
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply, Matrix.of_apply, Γk]
  rw [pd_sum _ fun m _ =>
    ((C.contDiffAt_ginv_entry hq i m).mul (C.contDiffAt_hMat_entry hq m j)).differentiableAt (by simp)]
  have hterm : ∀ m, pd k (fun p => C.ginv p i m * C.hMat p m j) q =
      pd k (fun p => C.ginv p i m) q * C.hMat q m j + C.ginv q i m * pd k (fun p => C.hMat p m j) q :=
    fun m => pd_mul ((C.contDiffAt_ginv_entry hq i m).differentiableAt (by simp))
      ((C.contDiffAt_hMat_entry hq m j).differentiableAt (by simp))
  simp_rw [hterm, Finset.sum_add_distrib]
  -- Substitute `pd k (ginv i m) = -(Γ^i_{kr} g^{rm} + Γ^m_{kr} g^{ir})` from `∇_20_ginv_eq_zero`!
  have hgi_pd : ∀ a b, pd k (fun p => C.ginv p a b) q =
      -(∑ r, C.Γ q a k r * C.ginv q r b) - ∑ r, C.Γ q b k r * C.ginv q a r := fun a b => by
    have h0 := C.cov20_ginv_eq_zero hq k a b
    unfold cov20 at h0; linarith
  -- Substitute `pd k (hMat m j) = ∇_k h_{mj} + Γ^r_{km} h_{rj} + Γ^r_{kj} h_{mr}`!
  have hh_pd : ∀ a b, pd k (fun p => C.hMat p a b) q =
      C.cov02 C.hMat q k a b + (∑ r, C.Γ q r k a * C.hMat q r b) +
      ∑ r, C.Γ q r k b * C.hMat q a r := fun a b => by
    unfold cov02; ring
  simp_rw [hgi_pd, hh_pd]
  have hs1 : ∑ m, (-(∑ r, C.Γ q i k r * C.ginv q r m) - ∑ r, C.Γ q m k r * C.ginv q i r) * C.hMat q m j =
      -(∑ r, C.Γ q i k r * ∑ m, C.ginv q r m * C.hMat q m j) -
      (∑ m, ∑ r, C.Γ q m k r * C.ginv q i r * C.hMat q m j) := by
    simp_rw [sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    congr 1
    · congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul]
  have hs2 : ∑ m, C.ginv q i m * (C.cov02 C.hMat q k m j + (∑ r, C.Γ q r k m * C.hMat q r j) +
        ∑ r, C.Γ q r k j * C.hMat q m r) =
      (∑ m, C.ginv q i m * C.cov02 C.hMat q k m j) +
      (∑ m, ∑ r, C.Γ q m k r * C.ginv q i r * C.hMat q m j) +
      (∑ r, (∑ m, C.ginv q i m * C.hMat q m r) * C.Γ q r k j) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => by ring
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
  rw [hs1, hs2]; ring

/-- **Equation (2.8)** (§2, p. 1053): `∇_k F = F^{ij} ∇_k h_{ij}`. -/
theorem eq_2_8 {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (k : Fin n) :
    C.cov1 C.Fval q k = ∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.cov02 C.hMat q k i j := by
  have hΩ : C.ginv q * C.hMat q ∈ C.F.Ω := by
    have := mem_Ω_of_posDef C.F (C.gMat_posDef hq) (C.hMat_posDef hq)
    rwa [matSym_eq_self (C.hMat_symm hq)] at this
  have hW_sm : ContDiffAt ℝ ∞ (fun p => C.ginv p * C.hMat p) q :=
    contDiffAt_matrix_of_entries fun a b => C.contDiffAt_hMix_entry hq a b
  have hev : C.Fval =ᶠ[𝓝 q] fun p => C.F.val (C.ginv p * C.hMat p) := by
    filter_upwards [C.isOpen_Ω.mem_nhds hq] with p hp
    unfold Fval OperatorCurvatureFn.bilinVal ginv
    rw [matSym_eq_self (C.hMat_symm hp)]
  unfold cov1
  rw [pd_congr hev]
  have hF_diff : DifferentiableAt ℝ C.F.val (C.ginv q * C.hMat q) :=
    (C.F.contDiffAt_val hΩ).differentiableAt (by simp)
  have hcomp := hF_diff.hasFDerivAt.comp q (hW_sm.differentiableAt (by simp)).hasFDerivAt
  unfold pd
  change fderiv ℝ (C.F.val ∘ fun p => C.ginv p * C.hMat p) q (dirS k) = _
  rw [hcomp.fderiv]
  change fderiv ℝ C.F.val (C.ginv q * C.hMat q) (fderiv ℝ (fun p => C.ginv p * C.hMat p) q (dirS k)) = _
  rw [C.fderiv_W_pd hq k, map_sub, fderiv_val_commutator C.F hΩ, sub_zero,
    C.F.fderiv_val_apply hΩ]
  -- `(F.gradOp W * (g⁻¹ * ∇_k h)).trace = (Fup_c * ∇_k h).trace = ∑ i j, F^{ij} ∇_k h_{ij}`!
  have htr : (C.F.gradOp (C.ginv q * C.hMat q) *
      (C.ginv q * Matrix.of fun a b => C.cov02 C.hMat q k a b)).trace =
      (C.Fup_c q * Matrix.of fun a b => C.cov02 C.hMat q k a b).trace := by
    unfold Fup_c Fup ginv
    rw [matSym_eq_self (C.hMat_symm hq), Matrix.mul_assoc]
  rw [htr]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [C.cov02_hMat_symm_23 hq k j i]

/-- Covariant derivative of `F^{ij}` (general coordinate form of §2, p. 1053):
`∇_k F^{ij} = ∑ r s, F^{ij,rs} ∇_k h_{rs}`. -/
theorem cov20_Fup {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (k i j : Fin n) :
    C.cov20 C.Fup_c q k i j =
      ∑ r : Fin n, ∑ s : Fin n, C.Fhess_c q i j r s * C.cov02 C.hMat q k r s := by
  let W := C.ginv q * C.hMat q
  let X := symBasis i j
  let Γk : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a m => C.Γ q m k a
  let covh : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => C.cov02 C.hMat q k a b
  have hΩ : W ∈ C.F.Ω := by
    have := mem_Ω_of_posDef C.F (C.gMat_posDef hq) (C.hMat_posDef hq)
    rwa [matSym_eq_self (C.hMat_symm hq)] at this
  have hcovh_sym : covhᵀ = covh := by
    ext a b; exact C.cov02_hMat_symm_23 hq k b a
  -- Express `Fup_c p i j = fderiv ℝ F.val (ginv p * hMat p) (ginv p * X)` near `q`!
  have hev : (fun p => C.Fup_c p i j) =ᶠ[𝓝 q]
      fun p => fderiv ℝ C.F.val (C.ginv p * C.hMat p) (C.ginv p * X) := by
    filter_upwards [C.isOpen_Ω.mem_nhds hq] with p hp
    have hΩp : C.ginv p * C.hMat p ∈ C.F.Ω := by
      have := mem_Ω_of_posDef C.F (C.gMat_posDef hp) (C.hMat_posDef hp)
      rwa [matSym_eq_self (C.hMat_symm hp)] at this
    rw [← trace_mul_symBasis (C.Fup_c_symm hp) i j, C.F.fderiv_val_apply hΩp]
    unfold Fup_c Fup ginv
    rw [matSym_eq_self (C.hMat_symm hp), Matrix.mul_assoc]
  have hW_sm : ContDiffAt ℝ ∞ (fun p => C.ginv p * C.hMat p) q :=
    contDiffAt_matrix_of_entries fun a b => C.contDiffAt_hMix_entry hq a b
  have hB_sm : ContDiffAt ℝ ∞ (fun p => C.ginv p * X) q := by
    refine contDiffAt_matrix_of_entries fun a b => ?_
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum fun m _ => (C.contDiffAt_ginv_entry hq a m).mul contDiffAt_const
  have hF2 : ContDiffAt ℝ 2 C.F.val W := (C.F.contDiffAt_val hΩ).of_le (by simp)
  have hF1 : DifferentiableAt ℝ (fderiv ℝ C.F.val) W :=
    (hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd1 := hF1.hasFDerivAt.comp q (hW_sm.differentiableAt (by simp)).hasFDerivAt
  have hprod := hd1.clm_apply (hB_sm.differentiableAt (by simp)).hasFDerivAt
  -- Compute `fderiv (p ↦ ginv p * X) q (dirS k) = -Γkᵀ * (ginv q * X) - ginv q * (Γk * X)`!
  have hdB : fderiv ℝ (fun p => C.ginv p * X) q (dirS k) =
      -Γkᵀ * (C.ginv q * X) - C.ginv q * (Γk * X) := by
    have hB_entry : ∀ a b, (fderiv ℝ (fun p => C.ginv p * X) q (dirS k)) a b =
        pd k (fun p => (C.ginv p * X) a b) q := fun a b => by
      let ev : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun M => M a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hc := ev.hasFDerivAt.comp q (hB_sm.differentiableAt (by simp)).hasFDerivAt
      unfold pd; change _ = fderiv ℝ (ev ∘ fun p => C.ginv p * X) q (dirS k)
      rw [hc.fderiv]; rfl
    ext a b
    rw [hB_entry a b]
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.transpose_apply,
      Matrix.of_apply, Γk]
    rw [pd_sum _ fun m _ =>
      ((C.contDiffAt_ginv_entry hq a m).mul contDiffAt_const).differentiableAt (by simp)]
    have hgi_pd : ∀ r s, pd k (fun p => C.ginv p r s) q =
        -(∑ m, C.Γ q r k m * C.ginv q m s) - ∑ m, C.Γ q s k m * C.ginv q r m := fun r s => by
      have h0 := C.cov20_ginv_eq_zero hq k r s; unfold cov20 at h0; linarith
    have hmul : ∀ m, pd k (fun p => C.ginv p a m * X m b) q =
        pd k (fun p => C.ginv p a m) q * X m b := fun m => by
      rw [pd_mul ((C.contDiffAt_ginv_entry hq a m).differentiableAt (by simp))
        (differentiableAt_const (X m b)), pd_const, mul_zero, add_zero]
    simp_rw [hmul, hgi_pd, sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    congr 1
    · congr 1
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ => by ring
    · simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ => by ring
  -- Differentiate `Fup_c p i j` along `dirS k` and apply `fderiv2_val_commutator`!
  have hpd_Fup : pd k (fun p => C.Fup_c p i j) q =
      Fhess C.F (C.gMat q) (C.hMat q) X covh -
        (∑ m : Fin n, C.Γ q i k m * C.Fup_c q m j) -
        (∑ m : Fin n, C.Γ q j k m * C.Fup_c q i m) := by
    rw [pd_congr hev]
    unfold pd
    change fderiv ℝ (fun y => ((fderiv ℝ C.F.val ∘ fun p => C.ginv p * C.hMat p) y) (C.ginv y * X))
      q (dirS k) = _
    rw [hprod.fderiv]
    simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
    change fderiv ℝ C.F.val W (fderiv ℝ (fun p => C.ginv p * X) q (dirS k)) +
        fderiv ℝ (fderiv ℝ C.F.val) W (fderiv ℝ (fun p => C.ginv p * C.hMat p) q (dirS k))
          (C.ginv q * X) = _
    rw [C.fderiv_W_pd hq k, map_sub, hdB]
    simp only [FunLike.coe_sub, Pi.sub_apply]
    -- Apply `fderiv2_val_commutator` with `A = Γkᵀ` and `B = C.ginv q * X`!
    have hcomm := fderiv2_val_commutator C.F hΩ Γkᵀ (C.ginv q * X)
    have hFhess_eq : fderiv ℝ (fderiv ℝ C.F.val) W (C.ginv q * covh) (C.ginv q * X) =
        Fhess C.F (C.gMat q) (C.hMat q) X covh := by
      rw [Fhess_eq_fderiv2_val C.F (C.gMat_posDef hq) (C.hMat_posDef hq),
        matSym_eq_self (C.hMat_symm hq), matSym_eq_self (symBasis_transpose i j),
        matSym_eq_self hcovh_sym]
      rfl
    have hcancel : fderiv ℝ C.F.val W (-Γkᵀ * (C.ginv q * X) - C.ginv q * (Γk * X)) -
        fderiv ℝ (fderiv ℝ C.F.val) W (Γkᵀ * W - W * Γkᵀ) (C.ginv q * X) =
        -fderiv ℝ C.F.val W (C.ginv q * (X * Γkᵀ + Γk * X)) := by
      have hsub1 : fderiv ℝ C.F.val W (-Γkᵀ * (C.ginv q * X) - C.ginv q * (Γk * X)) +
          fderiv ℝ C.F.val W (Γkᵀ * (C.ginv q * X) - (C.ginv q * X) * Γkᵀ) =
          -fderiv ℝ C.F.val W (C.ginv q * (X * Γkᵀ + Γk * X)) := by
        rw [← map_add, ← map_neg]
        congr 1
        simp only [Matrix.neg_mul, Matrix.mul_add, Matrix.mul_assoc]
        abel
      linarith
    have htr_corr : fderiv ℝ C.F.val W (C.ginv q * (X * Γkᵀ + Γk * X)) =
        (∑ m : Fin n, C.Γ q i k m * C.Fup_c q m j) +
        ∑ m : Fin n, C.Γ q j k m * C.Fup_c q i m := by
      rw [C.F.fderiv_val_apply hΩ]
      have h1 : (C.F.gradOp W * (C.ginv q * (X * Γkᵀ + Γk * X))).trace =
          (C.Fup_c q * (X * Γkᵀ + Γk * X)).trace := by
        dsimp only [W]
        unfold Fup_c Fup ginv
        rw [matSym_eq_self (C.hMat_symm hq), Matrix.mul_assoc]
      have hsym_M : (Γkᵀ * C.Fup_c q + C.Fup_c q * Γk)ᵀ = Γkᵀ * C.Fup_c q + C.Fup_c q * Γk := by
        simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
          C.Fup_c_symm hq, add_comm]
      have hrearr : (C.Fup_c q * (X * Γkᵀ + Γk * X)).trace =
          ((Γkᵀ * C.Fup_c q + C.Fup_c q * Γk) * X).trace := by
        rw [Matrix.mul_add, Matrix.trace_add, Matrix.add_mul, Matrix.trace_add]
        congr 1
        · calc (C.Fup_c q * (X * Γkᵀ)).trace = ((C.Fup_c q * X) * Γkᵀ).trace := by rw [Matrix.mul_assoc]
            _ = (Γkᵀ * (C.Fup_c q * X)).trace := Matrix.trace_mul_comm _ _
            _ = (Γkᵀ * C.Fup_c q * X).trace := by rw [Matrix.mul_assoc]
        · rw [Matrix.mul_assoc]
      rw [h1, hrearr, trace_mul_symBasis hsym_M i j]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Γk]
      congr 1
      refine Finset.sum_congr rfl fun m _ => by ring
    linarith [hFhess_eq, hcancel, htr_corr]
  unfold cov20
  rw [hpd_Fup]
  have hFhess_sum : Fhess C.F (C.gMat q) (C.hMat q) X covh =
      ∑ r : Fin n, ∑ s : Fin n, C.Fhess_c q i j r s * C.cov02 C.hMat q k r s := by
    have h1 := Fhess_eq_sum C.F (C.gMat_posDef hq) (C.hMat_posDef hq) (symBasis_transpose i j) hcovh_sym
    -- Even simpler: by linearity of `Fhess` in its second argument `∇h = ∑ r s, ∇h r s • symBasis r s`!
    have hlin : Fhess C.F (C.gMat q) (C.hMat q) X covh =
        ∑ r : Fin n, ∑ s : Fin n, Fhess C.F (C.gMat q) (C.hMat q) X (symBasis r s) * covh r s := by
      conv_lhs => rw [eq_sum_symBasis hcovh_sym]
      unfold Fhess
      simp only [map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    exact hlin
  rw [hFhess_sum]; ring

/-- **Equation (2.9)** (§2, p. 1053):
`∇_k ∇_l F = F^{ij,rs} ∇_k h_{rs} ∇_l h_{ij} + F^{ij} ∇_k ∇_l h_{ij}`. -/
theorem eq_2_9 {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (k l : Fin n) :
    C.cov2 C.Fval q k l =
      (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        C.Fhess_c q i j r s * C.cov02 C.hMat q k r s * C.cov02 C.hMat q l i j) +
      ∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.cov2_02 C.hMat q k l i j := by
  have hev : (fun p => C.cov1 C.Fval p l) =ᶠ[𝓝 q]
      fun p => ∑ i : Fin n, ∑ j : Fin n, C.Fup_c p i j * C.cov02 C.hMat p l i j := by
    filter_upwards [C.isOpen_Ω.mem_nhds hq] with p hp
    exact C.eq_2_8 hp l
  have hcovh_sm : ∀ a b c : Fin n, ContDiffAt ℝ ∞ (fun p => C.cov02 C.hMat p a b c) q := fun a b c => by
    unfold cov02
    exact ((contDiffAt_pd (C.contDiffAt_hMat_entry hq b c)).sub
      (ContDiffAt.sum fun m _ => (C.contDiffAt_Γ hq m a b).mul (C.contDiffAt_hMat_entry hq m c))).sub
      (ContDiffAt.sum fun m _ => (C.contDiffAt_Γ hq m a c).mul (C.contDiffAt_hMat_entry hq b m))
  unfold cov2 covCov
  rw [pd_congr hev,
    pd_sum _ fun i _ => DifferentiableAt.fun_sum fun j _ =>
      ((C.contDiffAt_Fup_entry hq i j).mul (hcovh_sm l i j)).differentiableAt (by simp)]
  have hpd_term : ∀ i j, pd k (fun p => C.Fup_c p i j * C.cov02 C.hMat p l i j) q =
      pd k (fun p => C.Fup_c p i j) q * C.cov02 C.hMat q l i j +
      C.Fup_c q i j * pd k (fun p => C.cov02 C.hMat p l i j) q := fun i j =>
    pd_mul ((C.contDiffAt_Fup_entry hq i j).differentiableAt (by simp))
      ((hcovh_sm l i j).differentiableAt (by simp))
  have hsum_i : ∀ i, pd k (fun p => ∑ j, C.Fup_c p i j * C.cov02 C.hMat p l i j) q =
      ∑ j, (pd k (fun p => C.Fup_c p i j) q * C.cov02 C.hMat q l i j +
        C.Fup_c q i j * pd k (fun p => C.cov02 C.hMat p l i j) q) := fun i => by
    rw [pd_sum _ fun j _ =>
      ((C.contDiffAt_Fup_entry hq i j).mul (hcovh_sm l i j)).differentiableAt (by simp)]
    exact Finset.sum_congr rfl fun j _ => hpd_term i j
  simp_rw [hsum_i, C.eq_2_8 hq]
  -- Replace `pd k F^{ij}` via `∇_20_Fup` and `pd k (∇_l h_{ij})` via `∇₂_02`:
  have hF_pd : ∀ i j, pd k (fun p => C.Fup_c p i j) q =
      (∑ r, ∑ s, C.Fhess_c q i j r s * C.cov02 C.hMat q k r s) -
        (∑ m, C.Γ q i k m * C.Fup_c q m j) -
        ∑ m, C.Γ q j k m * C.Fup_c q i m := fun i j => by
    have h := C.cov20_Fup hq k i j; unfold cov20 at h; linarith
  have hh_pd : ∀ i j, pd k (fun p => C.cov02 C.hMat p l i j) q =
      C.cov2_02 C.hMat q k l i j +
        (∑ m, C.Γ q m k l * C.cov02 C.hMat q m i j) +
        (∑ m, C.Γ q m k i * C.cov02 C.hMat q l m j) +
        ∑ m, C.Γ q m k j * C.cov02 C.hMat q l i m := fun i j => by
    unfold cov2_02; ring
  simp_rw [hF_pd, hh_pd]
  -- All three Christoffel sums cancel identically!
  have hc1 : ∑ i, ∑ j, (∑ m, C.Γ q i k m * C.Fup_c q m j) * C.cov02 C.hMat q l i j =
      ∑ i, ∑ j, C.Fup_c q i j * ∑ m, C.Γ q m k i * C.cov02 C.hMat q l m j := by
    calc ∑ i, ∑ j, (∑ m, C.Γ q i k m * C.Fup_c q m j) * C.cov02 C.hMat q l i j
        = ∑ i, ∑ j, ∑ m, C.Γ q i k m * C.Fup_c q m j * C.cov02 C.hMat q l i j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
      _ = ∑ i, ∑ m, ∑ j, C.Γ q i k m * C.Fup_c q m j * C.cov02 C.hMat q l i j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ m, ∑ i, ∑ j, C.Γ q i k m * C.Fup_c q m j * C.cov02 C.hMat q l i j := Finset.sum_comm
      _ = ∑ m, ∑ j, ∑ i, C.Fup_c q m j * (C.Γ q i k m * C.cov02 C.hMat q l i j) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, ∑ j, C.Fup_c q i j * ∑ m, C.Γ q m k i * C.cov02 C.hMat q l m j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
  have hc2 : ∑ i, ∑ j, (∑ m, C.Γ q j k m * C.Fup_c q i m) * C.cov02 C.hMat q l i j =
      ∑ i, ∑ j, C.Fup_c q i j * ∑ m, C.Γ q m k j * C.cov02 C.hMat q l i m := by
    calc ∑ i, ∑ j, (∑ m, C.Γ q j k m * C.Fup_c q i m) * C.cov02 C.hMat q l i j
        = ∑ i, ∑ j, ∑ m, C.Γ q j k m * C.Fup_c q i m * C.cov02 C.hMat q l i j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
      _ = ∑ i, ∑ m, ∑ j, C.Fup_c q i m * (C.Γ q j k m * C.cov02 C.hMat q l i j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, ∑ j, C.Fup_c q i j * ∑ m, C.Γ q m k j * C.cov02 C.hMat q l i m := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
  have hc3 : ∑ m, C.Γ q m k l * ∑ i, ∑ j, C.Fup_c q i j * C.cov02 C.hMat q m i j =
      ∑ i, ∑ j, C.Fup_c q i j * ∑ m, C.Γ q m k l * C.cov02 C.hMat q m i j := by
    calc ∑ m, C.Γ q m k l * ∑ i, ∑ j, C.Fup_c q i j * C.cov02 C.hMat q m i j
        = ∑ m, ∑ i, ∑ j, C.Γ q m k l * (C.Fup_c q i j * C.cov02 C.hMat q m i j) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ i, ∑ m, ∑ j, C.Γ q m k l * (C.Fup_c q i j * C.cov02 C.hMat q m i j) := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ m, C.Fup_c q i j * (C.Γ q m k l * C.cov02 C.hMat q m i j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring
      _ = ∑ i, ∑ j, C.Fup_c q i j * ∑ m, C.Γ q m k l * C.cov02 C.hMat q m i j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
  have hhess_exp : ∑ i, ∑ j, (∑ r, ∑ s, C.Fhess_c q i j r s * C.cov02 C.hMat q k r s) *
        C.cov02 C.hMat q l i j =
      ∑ i, ∑ j, ∑ r, ∑ s, C.Fhess_c q i j r s * C.cov02 C.hMat q k r s * C.cov02 C.hMat q l i j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_mul _ _ _
  simp_rw [sub_mul, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hc1, hc2, hc3, hhess_exp]
  ring

end ChartFlow

end SpaceFormGeometry

end HarnackSphere

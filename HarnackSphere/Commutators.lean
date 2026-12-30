import HarnackSphere.BasicEvolutions

/-!
# Commutators and Evolution of `∇F`, `β`, `θ` (BIS1 §3, Lemmas 4–8)

This module formalizes the remaining results of Section 3 of Bryan–Ivaki–Scheuer
(*Comm. Anal. Geom.* 26 (2018), pp. 1054–1061):

- Auxiliary tensors (p. 1054): `αMat`, `γMat`, `ηMat`, `βVal`, `θVal`, `gradFSq`,
  and the trace covariant derivative **Eq. (2.9)** (`cov1_trF`: `∇_k tr(Ḟ) = g_{ij} F^{ij,rs} ∇_k h_{rs}`).
- **Lemma 4** (`lemma_4`): `([∇, □] f)_i = ∇_i □f - (□ ∇f)_i`.
- **Eq. (3.2)** (`eq_3_2`, `pt_Fup_c`): evolution `∂_t F^{ij}`.
- **Eq. (3.3)** (`eq_3_3`): `(∂_t ∇²_{ij} - ∇²_{ij} ∂_t) f = -∇_k f ∂_t Γ^k_{ij}`.
- **Lemma 5** (`lemma_5`): `[∂_t, □] F`.
- **Lemma 6** (`lemma_6`): `((∂_t - □) ∇F)_i`.
- **Lemma 7** (`lemma_7`, **Eqs. (3.4)–(3.5)**): `(∂_t - □) β`.
- **Lemma 8** (`lemma_8`, **Eqs. (3.6)–(3.8)**): `(∂_t - □) θ`.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open HarnackFlows HarnackFlows.OperatorCurvatureFn
open scoped BigOperators ContDiff Manifold Matrix Matrix.Norms.Operator Topology

attribute [local instance high] Matrix.linftyOpTopologicalSpace

noncomputable section

namespace HarnackSphere.ChartFlow

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {n : ℕ} {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)} {c : ℝ}
  (C : ChartFlow n gN c)

/-! ### Auxiliary Tensors of §3 (p. 1054) and Smoothness -/

/-- `α_{ij} = ∇²_{ij} F + F (h²)_{ij}` (p. 1054). -/
def αMat (q : (Fin n → ℝ) × ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => C.cov2 C.Fval q i j + C.Fval q * C.h2Mat q i j

/-- `γ_{ij} = b^{kl} ∇_k F ∇_l h_{ij}` (p. 1054). -/
def γMat (q : (Fin n → ℝ) × ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    ∑ k : Fin n, ∑ l : Fin n, C.bMat q k l * C.cov1 C.Fval q k * C.cov02 C.hMat q l i j

/-- `η_{ij} = α_{ij} - γ_{ij}` (p. 1054). -/
def ηMat (q : (Fin n → ℝ) × ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  C.αMat q - C.γMat q

/-- `β = F^{ij} α_{ij} = □ F + F F^{ij} (h²)_{ij}` (p. 1054). -/
def βVal (q : (Fin n → ℝ) × ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.αMat q i j

/-- `θ = b^{ij} ∇_i F ∇_j F` (p. 1054). -/
def θVal (q : (Fin n → ℝ) × ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, C.bMat q i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j

/-- `|∇F|² = g^{ij} ∇_i F ∇_j F`. -/
def gradFSq (q : (Fin n → ℝ) × ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, C.ginv q i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j

/-- Remainder term `R_β` in Lemma 7 (p. 1058). -/
def R_β (q : (Fin n → ℝ) × ℝ) : ℝ :=
  C.Fval q * C.box C.trF q +
  2 * (∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.cov1 C.trF q k * C.cov1 C.Fval q l) +
  C.Fval q * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
    C.Fhess_c q i j k l * C.gMat q k l * C.αMat q i j) +
  2 * (C.Fval q) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.hMat q i j)

/-- Remainder term `R_θ` in Lemma 8 (p. 1060). -/
def R_θ (q : (Fin n → ℝ) × ℝ) : ℝ :=
  -((∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.hMat q k l) + C.Fval q) *
    (∑ i : Fin n, ∑ j : Fin n, (C.bMat q * C.gMat q * C.bMat q) i j *
      C.cov1 C.Fval q i * C.cov1 C.Fval q j) +
  2 * (∑ k : Fin n, ∑ l : Fin n, ∑ j : Fin n,
    (C.bMat q * C.gMat q) j k * C.Fup_c q k l * C.cov1 C.Fval q l * C.cov1 C.Fval q j) +
  2 * C.Fval q * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
    C.Fhess_c q i j k l * C.gMat q i j * C.γMat q k l)

lemma contDiffAt_cov1 {f : (Fin n → ℝ) × ℝ → ℝ} {q : (Fin n → ℝ) × ℝ}
    (hf : ContDiffAt ℝ ∞ f q) (i : Fin n) :
    ContDiffAt ℝ ∞ (fun p => C.cov1 f p i) q :=
  contDiffAt_pd hf

lemma contDiffAt_cov2 {f : (Fin n → ℝ) × ℝ → ℝ} {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω)
    (hf : ContDiffAt ℝ ∞ f q) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun p => C.cov2 f p i j) q := by
  unfold cov2 covCov cov1
  exact (contDiffAt_pd (contDiffAt_pd hf)).sub
    (ContDiffAt.sum fun m _ => (C.contDiffAt_Γ hq m i j).mul (contDiffAt_pd hf))

lemma contDiffAt_cov02_hMat {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (k i j : Fin n) :
    ContDiffAt ℝ ∞ (fun p => C.cov02 C.hMat p k i j) q := by
  unfold cov02
  exact ((contDiffAt_pd (C.contDiffAt_hMat_entry hq i j)).sub
    (ContDiffAt.sum fun m _ => (C.contDiffAt_Γ hq m k i).mul (C.contDiffAt_hMat_entry hq m j))).sub
    (ContDiffAt.sum fun m _ => (C.contDiffAt_Γ hq m k j).mul (C.contDiffAt_hMat_entry hq i m))

lemma contDiffAt_box {f : (Fin n → ℝ) × ℝ → ℝ} {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω)
    (hf : ContDiffAt ℝ ∞ f q) :
    ContDiffAt ℝ ∞ (C.box f) q := by
  unfold box
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (C.contDiffAt_Fup_entry hq i j).mul (C.contDiffAt_cov2 hq hf i j)

lemma contDiffAt_αMat_entry {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun p => C.αMat p i j) q := by
  unfold αMat; simp only [Matrix.of_apply]
  exact (C.contDiffAt_cov2 hq (C.contDiffAt_Fval hq) i j).add
    ((C.contDiffAt_Fval hq).mul (C.contDiffAt_h2Mat_entry hq i j))

lemma contDiffAt_γMat_entry {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun p => C.γMat p i j) q := by
  unfold γMat; simp only [Matrix.of_apply]
  exact ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ =>
    ((C.contDiffAt_bMat_entry hq k l).mul (C.contDiffAt_cov1 (C.contDiffAt_Fval hq) k)).mul
      (C.contDiffAt_cov02_hMat hq l i j)

lemma contDiffAt_βVal {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) :
    ContDiffAt ℝ ∞ C.βVal q := by
  unfold βVal
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (C.contDiffAt_Fup_entry hq i j).mul (C.contDiffAt_αMat_entry hq i j)

lemma contDiffAt_θVal {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) :
    ContDiffAt ℝ ∞ C.θVal q := by
  unfold θVal
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((C.contDiffAt_bMat_entry hq i j).mul (C.contDiffAt_cov1 (C.contDiffAt_Fval hq) i)).mul
      (C.contDiffAt_cov1 (C.contDiffAt_Fval hq) j)

lemma αMat_symm {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) : (C.αMat q)ᵀ = C.αMat q := by
  ext i j
  simp only [Matrix.transpose_apply, αMat, Matrix.of_apply]
  rw [C.cov2_symm ((C.contDiffAt_Fval hq).of_le (by simp)) j i]
  have h2 := congrFun (congrFun (C.h2Mat_symm hq) i) j
  simpa [Matrix.transpose_apply] using congrArg (C.cov2 C.Fval q i j + C.Fval q * ·) h2

lemma γMat_symm {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) : (C.γMat q)ᵀ = C.γMat q := by
  ext i j
  simp only [Matrix.transpose_apply, γMat, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [C.cov02_hMat_symm_23 hq l j i]

lemma ηMat_symm {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) : (C.ηMat q)ᵀ = C.ηMat q := by
  unfold ηMat; rw [Matrix.transpose_sub, C.αMat_symm hq, C.γMat_symm hq]

lemma βVal_eq {q : (Fin n → ℝ) × ℝ} :
    C.βVal q = C.box C.Fval q + C.Fval q * ∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.h2Mat q i j := by
  unfold βVal αMat box
  simp only [Matrix.of_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring

lemma lemma_2_9_β {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) :
    pt C.Fval q = C.βVal q + c * C.Fval q * C.trF q := by
  rw [C.lemma_2_9 hq, C.βVal_eq]; ring

lemma Fup_contract_γMat {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) :
    ∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.γMat q i j = C.θVal q := by
  unfold γMat θVal
  simp only [Matrix.of_apply, Finset.mul_sum]
  calc ∑ i, ∑ j, ∑ k, ∑ l, C.Fup_c q i j * (C.bMat q k l * C.cov1 C.Fval q k * C.cov02 C.hMat q l i j)
      = ∑ k, ∑ l, C.bMat q k l * C.cov1 C.Fval q k *
          ∑ i, ∑ j, C.Fup_c q i j * C.cov02 C.hMat q l i j := by
        calc ∑ i, ∑ j, ∑ k, ∑ l, _
            = ∑ i, ∑ k, ∑ j, ∑ l, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ k, ∑ i, ∑ j, ∑ l, _ := Finset.sum_comm
          _ = ∑ k, ∑ i, ∑ l, ∑ j, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ k, ∑ l, ∑ i, ∑ j, _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ k, ∑ l, C.bMat q k l * C.cov1 C.Fval q k * C.cov1 C.Fval q l := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [← C.eq_2_8 hq l]

lemma Fup_contract_ηMat {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) :
    ∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.ηMat q i j = C.βVal q - C.θVal q := by
  unfold ηMat
  simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [C.Fup_contract_γMat hq]; rfl

/-- Useful symmetry: `(Fup * hMixᵀ)` is symmetric, i.e. `∑ k, F^{jk} h_k^i = ∑ k, F^{ik} h_k^j`. -/
lemma Fup_mul_hMix_symm {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j : Fin n) :
    ∑ k : Fin n, C.Fup_c q j k * C.hMix q i k = ∑ k : Fin n, C.Fup_c q i k * C.hMix q j k := by
  have hsym := g_mul_Fup_mul_h_symm C.F (C.gMat_posDef hq) (C.hMat_posDef hq)
  have hgi_s := C.ginv_symm (q := q)
  have hg_l : C.ginv q * C.gMat q = 1 := Matrix.nonsing_inv_mul _ (C.gMat_det_isUnit hq)
  have hg_r : C.gMat q * C.ginv q = 1 := Matrix.mul_nonsing_inv _ (C.gMat_det_isUnit hq)
  have hcomm : C.Fup_c q * (C.hMix q)ᵀ = C.hMix q * C.Fup_c q := by
    have h1 : C.ginv q * (C.gMat q * C.Fup_c q * C.hMat q) * C.ginv q =
        C.ginv q * (C.gMat q * C.Fup_c q * C.hMat q)ᵀ * C.ginv q := by
      unfold Fup_c; rw [hsym]
    have hlhs : C.ginv q * (C.gMat q * C.Fup_c q * C.hMat q) * C.ginv q = C.Fup_c q * (C.hMix q)ᵀ := by
      unfold hMix; rw [Matrix.transpose_mul, C.hMat_symm hq, hgi_s]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (C.ginv q) (C.gMat q), hg_l, Matrix.one_mul]
    have hrhs : C.ginv q * (C.gMat q * C.Fup_c q * C.hMat q)ᵀ * C.ginv q = C.hMix q * C.Fup_c q := by
      unfold hMix
      simp only [Matrix.transpose_mul, C.gMat_symm q, C.Fup_c_symm hq, C.hMat_symm hq, Matrix.mul_assoc]
      rw [hg_r, Matrix.mul_one]
    rw [← hlhs, ← hrhs]; exact h1
  have htr : (C.Fup_c q * (C.hMix q)ᵀ)ᵀ = C.Fup_c q * (C.hMix q)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, C.Fup_c_symm hq, ← hcomm]
  have hij := congrFun (congrFun htr i) j
  simpa only [Matrix.transpose_apply, Matrix.mul_apply] using hij

/-- Useful identity: `b^{rs} (h²)_{rl} = h_l^s` (used in Lemmas 6 & 7, pp. 1058–1059). -/
lemma bMat_mul_h2Mat {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (s l : Fin n) :
    ∑ r : Fin n, C.bMat q r s * C.h2Mat q r l = C.hMix q s l := by
  have hbs : ∀ a b, C.bMat q a b = C.bMat q b a := fun a b => by
    have := congrFun (congrFun (C.bMat_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have hbh : C.bMat q * C.hMat q = 1 := Matrix.nonsing_inv_mul _ (C.hMat_det_isUnit hq)
  have hmul : C.bMat q * C.h2Mat q = C.hMix q := by
    unfold h2Mat hMix; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (C.bMat q) (C.hMat q), hbh, Matrix.one_mul]
  have hsl := congrFun (congrFun hmul s) l
  rw [← hsl]; simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => by rw [hbs r s]

/-- **Equation (2.9)** for `tr(Ḟ)` (p. 1053): `∇_k tr(Ḟ) = g_{ij} F^{ij,rs} ∇_k h_{rs}`. -/
theorem cov1_trF {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (k : Fin n) :
    C.cov1 C.trF q k =
      ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        C.gMat q i j * C.Fhess_c q i j r s * C.cov02 C.hMat q k r s := by
  have hFs : ∀ a b, C.Fup_c q a b = C.Fup_c q b a := fun a b => by
    have := congrFun (congrFun (C.Fup_c_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have heq : C.trF = fun p => ∑ i : Fin n, ∑ j : Fin n, C.gMat p i j * C.Fup_c p j i := by
    funext p; unfold trF trFdot Fup_c; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  unfold cov1
  rw [heq, pd_sum _ fun i _ => DifferentiableAt.fun_sum fun j _ =>
    ((C.contDiffAt_gMat_entry hq i j).mul (C.contDiffAt_Fup_entry hq j i)).differentiableAt (by simp)]
  have hterm : ∀ i, pd k (fun p => ∑ j, C.gMat p i j * C.Fup_c p j i) q =
      ∑ j : Fin n, (pd k (fun p => C.gMat p i j) q * C.Fup_c q j i +
        C.gMat q i j * pd k (fun p => C.Fup_c p j i) q) := fun i => by
    rw [pd_sum _ fun j _ =>
      ((C.contDiffAt_gMat_entry hq i j).mul (C.contDiffAt_Fup_entry hq j i)).differentiableAt (by simp)]
    refine Finset.sum_congr rfl fun j _ =>
      pd_mul ((C.contDiffAt_gMat_entry hq i j).differentiableAt (by simp))
        ((C.contDiffAt_Fup_entry hq j i).differentiableAt (by simp))
  simp_rw [hterm, Finset.sum_add_distrib]
  have hpd_F : ∀ a b, pd k (fun p => C.Fup_c p a b) q =
      (∑ r, ∑ s, C.Fhess_c q a b r s * C.cov02 C.hMat q k r s) -
      (∑ m, C.Γ q a k m * C.Fup_c q m b) - (∑ m, C.Γ q b k m * C.Fup_c q a m) := fun a b => by
    have h := C.cov20_Fup hq k a b; unfold cov20 at h; linarith
  simp_rw [C.pd_g_eq hq k, hpd_F]
  have hc1 : ∑ i, ∑ j, (∑ m, C.Γ q m k i * C.gMat q m j) * C.Fup_c q j i =
      ∑ i, ∑ j, C.gMat q i j * ∑ m, C.Γ q i k m * C.Fup_c q j m := by
    calc ∑ i, ∑ j, (∑ m, C.Γ q m k i * C.gMat q m j) * C.Fup_c q j i
        = ∑ i, ∑ j, ∑ m, C.Γ q m k i * C.gMat q m j * C.Fup_c q j i :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
      _ = ∑ m, ∑ j, ∑ i, C.gMat q m j * (C.Γ q m k i * C.Fup_c q j i) := by
          calc ∑ i, ∑ j, ∑ m, _ = ∑ i, ∑ m, ∑ j, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ m, ∑ i, ∑ j, _ := Finset.sum_comm
            _ = ∑ m, ∑ j, ∑ i, _ := Finset.sum_congr rfl fun m _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun i _ => by ring
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  have hc2 : ∑ i, ∑ j, (∑ m, C.Γ q m k j * C.gMat q i m) * C.Fup_c q j i =
      ∑ i, ∑ j, C.gMat q i j * ∑ m, C.Γ q j k m * C.Fup_c q m i := by
    calc ∑ i, ∑ j, (∑ m, C.Γ q m k j * C.gMat q i m) * C.Fup_c q j i
        = ∑ i, ∑ j, ∑ m, C.Γ q m k j * C.gMat q i m * C.Fup_c q j i :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
      _ = ∑ i, ∑ m, ∑ j, C.gMat q i m * (C.Γ q m k j * C.Fup_c q j i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  have hmain : ∑ i, ∑ j, C.gMat q i j * ∑ r, ∑ s, C.Fhess_c q j i r s * C.cov02 C.hMat q k r s =
      ∑ i, ∑ j, ∑ r, ∑ s, C.gMat q i j * C.Fhess_c q i j r s * C.cov02 C.hMat q k r s := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
    unfold Fhess_c; rw [FhessComp_symm_12]; ring
  simp only [add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hc1, hc2, hmain]; ring

/-! ### Lemma 4: Commutator `[∇, □]` (p. 1056) -/

/-- **Lemma 4** (§3, p. 1056):
`∇_i (□ f) - (□ ∇f)_i = F^{kl,rs} ∇_i h_{rs} ∇²_{kl} f + F^{kl} (h_k^m h_{li} - h_{kl} h_i^m) ∇_m f + c F^{kl} g_{li} ∇_k f - c tr(Ḟ) ∇_i f`. -/
theorem lemma_4 {f : (Fin n → ℝ) × ℝ → ℝ} {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω)
    (hf : ContDiffAt ℝ ∞ f q) (i : Fin n) :
    C.cov1 (C.box f) q i - C.box_cov (C.cov1 f) q i =
      (∑ k : Fin n, ∑ l : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        C.Fhess_c q k l r s * C.cov02 C.hMat q i r s * C.cov2 f q k l) +
      (∑ k : Fin n, ∑ l : Fin n, ∑ m : Fin n,
        C.Fup_c q k l * (C.hMix q m k * C.hMat q l i - C.hMat q k l * C.hMix q m i) * C.cov1 f q m) +
      c * (∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.gMat q l i * C.cov1 f q k) -
      c * C.trF q * C.cov1 f q i := by
  have hFs : ∀ a b, C.Fup_c q a b = C.Fup_c q b a := fun a b => by
    have := congrFun (congrFun (C.Fup_c_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have hgs : ∀ a b, C.gMat q a b = C.gMat q b a := fun a b => by
    have := congrFun (congrFun (C.gMat_symm q) b) a; simpa [Matrix.transpose_apply] using this
  have hhs : ∀ a b, C.hMat q a b = C.hMat q b a := fun a b => by
    have := congrFun (congrFun (C.hMat_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have htr : C.trF q = ∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.gMat q k l := by
    unfold trF trFdot; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      change C.gMat q k l * C.Fup_c q l k = _; rw [hFs l k]; ring
  -- Step 1: Product rule `∇_i (F^{kl} ∇²_{kl} f) = (∇_i F^{kl}) ∇²_{kl} f + F^{kl} ∇_i ∇_k ∇_l f`:
  have hcov_box : C.cov1 (C.box f) q i =
      (∑ k : Fin n, ∑ l : Fin n, C.cov20 C.Fup_c q i k l * C.cov2 f q k l) +
      (∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.cov3 f q i k l) := by
    unfold cov1 box
    rw [pd_sum _ fun k _ => DifferentiableAt.fun_sum fun l _ =>
      ((C.contDiffAt_Fup_entry hq k l).mul (C.contDiffAt_cov2 hq hf k l)).differentiableAt (by simp)]
    have hterm : ∀ k, pd i (fun p => ∑ l, C.Fup_c p k l * C.cov2 f p k l) q =
        ∑ l : Fin n, (pd i (fun p => C.Fup_c p k l) q * C.cov2 f q k l +
          C.Fup_c q k l * pd i (fun p => C.cov2 f p k l) q) := fun k => by
      rw [pd_sum _ fun l _ =>
        ((C.contDiffAt_Fup_entry hq k l).mul (C.contDiffAt_cov2 hq hf k l)).differentiableAt (by simp)]
      refine Finset.sum_congr rfl fun l _ =>
        pd_mul ((C.contDiffAt_Fup_entry hq k l).differentiableAt (by simp))
          ((C.contDiffAt_cov2 hq hf k l).differentiableAt (by simp))
    simp_rw [hterm, Finset.sum_add_distrib]
    have hpd_F : ∀ k l, pd i (fun p => C.Fup_c p k l) q =
        C.cov20 C.Fup_c q i k l - (∑ m, C.Γ q k i m * C.Fup_c q m l) -
          ∑ m, C.Γ q l i m * C.Fup_c q k m := fun k l => by unfold cov20; ring
    have hpd_f : ∀ k l, pd i (fun p => C.cov2 f p k l) q =
        C.cov3 f q i k l + (∑ m, C.Γ q m i k * C.cov2 f q m l) +
          ∑ m, C.Γ q m i l * C.cov2 f q k m := fun k l => by unfold cov3 cov02; simp only [Matrix.of_apply]; ring
    have hc1 : ∑ k, ∑ l, (∑ m, C.Γ q k i m * C.Fup_c q m l) * C.cov2 f q k l =
        ∑ k, ∑ l, C.Fup_c q k l * ∑ m, C.Γ q m i k * C.cov2 f q m l := by
      calc ∑ k, ∑ l, (∑ m, C.Γ q k i m * C.Fup_c q m l) * C.cov2 f q k l
          = ∑ k, ∑ l, ∑ m, C.Γ q k i m * C.Fup_c q m l * C.cov2 f q k l :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_mul _ _ _
        _ = ∑ m, ∑ l, ∑ k, C.Fup_c q m l * (C.Γ q k i m * C.cov2 f q k l) := by
            calc ∑ k, ∑ l, ∑ m, _ = ∑ k, ∑ m, ∑ l, _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
              _ = ∑ m, ∑ k, ∑ l, _ := Finset.sum_comm
              _ = ∑ m, ∑ l, ∑ k, _ := Finset.sum_congr rfl fun m _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ =>
                  Finset.sum_congr rfl fun k _ => by ring
        _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
    have hc2 : ∑ k, ∑ l, (∑ m, C.Γ q l i m * C.Fup_c q k m) * C.cov2 f q k l =
        ∑ k, ∑ l, C.Fup_c q k l * ∑ m, C.Γ q m i l * C.cov2 f q k m := by
      calc ∑ k, ∑ l, (∑ m, C.Γ q l i m * C.Fup_c q k m) * C.cov2 f q k l
          = ∑ k, ∑ l, ∑ m, C.Γ q l i m * C.Fup_c q k m * C.cov2 f q k l :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_mul _ _ _
        _ = ∑ k, ∑ m, ∑ l, C.Fup_c q k m * (C.Γ q l i m * C.cov2 f q k l) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring
        _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
    simp only [hpd_F, hpd_f, sub_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hc1, hc2]; ring
  -- Step 2: Symmetry `cov3 f q k l i = cov3 f q k i l` (since `∇_l ∇_i f = ∇_i ∇_l f` everywhere):
  have hcov3_sym : ∀ k l, C.cov2Cov (C.cov1 f) q k l i = C.cov3 f q k i l := fun k l => by
    have hev : (fun p => C.covCov (C.cov1 f) p l i) =ᶠ[𝓝 q] fun p => C.covCov (C.cov1 f) p i l := by
      have hf2 : ContDiffAt ℝ (2 : ℕ∞) f q := hf.of_le (by simp)
      filter_upwards [hf2.eventually (by simp)] with p hp
      exact C.cov2_symm hp l i
    unfold cov2Cov cov3 cov02 cov2
    simp only [Matrix.of_apply]
    rw [pd_congr hev]
    have h1 : ∀ m, C.covCov (C.cov1 f) q m i = C.covCov (C.cov1 f) q i m := fun m =>
      C.cov2_symm (hf.of_le (by simp)) m i
    have h2 : ∀ m, C.covCov (C.cov1 f) q l m = C.covCov (C.cov1 f) q m l := fun m =>
      C.cov2_symm (hf.of_le (by simp)) l m
    have hs1 : ∑ m, C.Γ q m k l * C.covCov (C.cov1 f) q m i =
        ∑ m, C.Γ q m k l * C.covCov (C.cov1 f) q i m :=
      Finset.sum_congr rfl fun m _ => by rw [h1 m]
    have hs2 : ∑ m, C.Γ q m k i * C.covCov (C.cov1 f) q l m =
        ∑ m, C.Γ q m k i * C.covCov (C.cov1 f) q m l :=
      Finset.sum_congr rfl fun m _ => by rw [h2 m]
    rw [hs1, hs2]; ring
  -- Step 3: Apply `ricci_scalar_3` and `gauss_eq`:
  have hric : ∀ k l, C.cov3 f q i k l - C.cov2Cov (C.cov1 f) q k l i =
      (∑ m : Fin n, (C.hMix q m k * C.hMat q l i - C.hMat q k l * C.hMix q m i) * C.cov1 f q m) +
      c * C.gMat q l i * C.cov1 f q k - c * C.gMat q k l * C.cov1 f q i := fun k l => by
    rw [hcov3_sym k l, C.ricci_scalar_3 hq hf i k l]
    simp only [C.gauss_eq hq i k l, sub_mul, add_mul, mul_sub, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have ha : ∑ m, c * (C.gMat q k l * if m = i then 1 else 0) * C.cov1 f q m =
        c * C.gMat q k l * C.cov1 f q i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro m _ hmi; simp [hmi]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hb : ∑ m, c * (C.gMat q i l * if m = k then 1 else 0) * C.cov1 f q m =
        c * C.gMat q l i * C.cov1 f q k := by
      rw [Finset.sum_eq_single k]
      · simp [hgs i l]
      · intro m _ hmk; simp [hmk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [ha, hb]
    have hc : ∑ m, C.hMix q m k * C.hMat q l i * C.cov1 f q m =
        ∑ m, C.hMat q i l * C.hMix q m k * C.cov1 f q m :=
      Finset.sum_congr rfl fun m _ => by rw [hhs i l]; ring
    rw [hc]; ring
  rw [hcov_box]
  unfold box_cov
  have hdiff : (∑ k, ∑ l, C.Fup_c q k l * C.cov3 f q i k l) -
      (∑ k, ∑ l, C.Fup_c q k l * C.cov2Cov (C.cov1 f) q k l i) =
      ∑ k, ∑ l, C.Fup_c q k l * (C.cov3 f q i k l - C.cov2Cov (C.cov1 f) q k l i) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ k, ∑ l, C.cov20 C.Fup_c q i k l * C.cov2 f q k l =
      ∑ k, ∑ l, ∑ r, ∑ s, C.Fhess_c q k l r s * C.cov02 C.hMat q i r s * C.cov2 f q k l := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [C.cov20_Fup hq i k l, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_mul _ _ _
  have h2 : ∑ k, ∑ l, C.Fup_c q k l * (C.cov3 f q i k l - C.cov2Cov (C.cov1 f) q k l i) =
      (∑ k, ∑ l, ∑ m, C.Fup_c q k l * (C.hMix q m k * C.hMat q l i - C.hMat q k l * C.hMix q m i) * C.cov1 f q m) +
      c * (∑ k, ∑ l, C.Fup_c q k l * C.gMat q l i * C.cov1 f q k) -
      c * C.trF q * C.cov1 f q i := by
    conv_lhs =>
      simp only [hric, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ha : ∑ k, ∑ l, C.Fup_c q k l * ∑ m, (C.hMix q m k * C.hMat q l i - C.hMat q k l * C.hMix q m i) * C.cov1 f q m =
        ∑ k, ∑ l, ∑ m, C.Fup_c q k l * (C.hMix q m k * C.hMat q l i - C.hMat q k l * C.hMix q m i) * C.cov1 f q m := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    have hb : ∑ k, ∑ l, C.Fup_c q k l * (c * C.gMat q l i * C.cov1 f q k) =
        c * ∑ k, ∑ l, C.Fup_c q k l * C.gMat q l i * C.cov1 f q k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    have hc : ∑ k, ∑ l, C.Fup_c q k l * (c * C.gMat q k l * C.cov1 f q i) =
        c * C.trF q * C.cov1 f q i := by
      rw [htr, Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => by ring
    rw [ha, hb, hc]
  linarith

/-! ### Equations (3.2)–(3.3) and Lemma 5: Commutator `[∂_t, □] F` (pp. 1056–1057) -/

/-- **Equation (3.2)** (entrywise, p. 1056):
`∂_t F^{ij} = F^{ij,kl} (α_{kl} + c F g_{kl}) + 2 F F^{jk} h_k^i`. -/
theorem pt_Fup_c {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j : Fin n) :
    pt (fun p => C.Fup_c p i j) q =
      (∑ k : Fin n, ∑ l : Fin n, C.Fhess_c q i j k l * (C.αMat q k l + c * C.Fval q * C.gMat q k l)) +
      2 * C.Fval q * (∑ k : Fin n, C.Fup_c q j k * C.hMix q i k) := by
  let X := symBasis i j
  have hX_sym : Xᵀ = X := symBasis_transpose i j
  -- Express `Fup_c p i j = fderiv ℝ (F.bilinVal (gMat p)) (hMat p) X` near `q`:
  have hev : (fun p => C.Fup_c p i j) =ᶠ[𝓝 q]
      fun p => fderiv ℝ (C.F.bilinVal (C.gMat p)) (C.hMat p) X := by
    filter_upwards [C.isOpen_Ω.mem_nhds hq] with p hp
    rw [fderiv_bilinVal_eq_sum C.F (C.gMat_posDef hp) (C.hMat_posDef hp) hX_sym]
    have htr : ∑ a, ∑ b, Fup C.F (C.gMat p) (C.hMat p) a b * X a b =
        (C.Fup_c p * X).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hXs : X b a = X a b := by
        have := congrFun (congrFun hX_sym a) b; simpa [Matrix.transpose_apply] using this
      rw [hXs]; rfl
    rw [htr, trace_mul_symBasis (C.Fup_c_symm hp) i j]
  -- Define `Φ(G, H) = fderiv ℝ (F.bilinVal G) H X = fderiv ℝ F.val (G⁻¹ * matSym H) (G⁻¹ * X)`
  -- and differentiate `p ↦ Φ (gMat p, hMat p)` along `dirT n` using `eq_2_7_coord` and `Fhess_eq_sum`!
  let Φ : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ → ℝ :=
    fun p => fderiv ℝ (C.F.bilinVal p.1) p.2 X
  have hΩ : (C.gMat q)⁻¹ * matSym (C.hMat q) ∈ C.F.Ω :=
    mem_Ω_of_posDef C.F (C.gMat_posDef hq) (C.hMat_posDef hq)
  let matSymCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := matSym
        map_add' := fun A B => by ext a b; simp [matSym]; ring
        map_smul' := fun r A => by ext a b; simp [matSym]; ring }
  have hΦ_eq_ev : Φ =ᶠ[𝓝 (C.gMat q, C.hMat q)]
      fun p => fderiv ℝ C.F.val (p.1⁻¹ * matSym p.2) (p.1⁻¹ * X) := by
    have hinv_sm : ContDiffAt ℝ ∞
        (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ => p.1⁻¹) (C.gMat q, C.hMat q) :=
      (contDiffAt_matrix_inv (C.gMat_det_isUnit hq)).comp (C.gMat q, C.hMat q) contDiffAt_fst
    have hms_sm : ContDiffAt ℝ ∞
        (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ => matSym p.2) (C.gMat q, C.hMat q) :=
      matSymCLM.contDiff.contDiffAt.comp (C.gMat q, C.hMat q) contDiffAt_snd
    have hW_sm0 : ContDiffAt ℝ ∞
        (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ => p.1⁻¹ * matSym p.2)
        (C.gMat q, C.hMat q) := by
      refine contDiffAt_matrix_of_entries fun a b => ?_
      have heq : (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ => (p.1⁻¹ * matSym p.2) a b) =
          fun p => ∑ k : Fin n, p.1⁻¹ a k * (matSym p.2) k b := by
        funext p; exact Matrix.mul_apply
      rw [heq]
      exact ContDiffAt.sum fun k _ =>
        (contDiffAt_entry_of_matrix hinv_sm a k).mul (contDiffAt_entry_of_matrix hms_sm k b)
    have hW_cont : ContinuousAt (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
        p.1⁻¹ * matSym p.2) (C.gMat q, C.hMat q) := hW_sm0.continuousAt
    have hmem1 : {p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ | IsUnit p.1.det} ∈
        𝓝 (C.gMat q, C.hMat q) := by
      have hopen : IsOpen {p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ | p.1.det ≠ 0} :=
        isOpen_ne.preimage (contDiff_matrix_det.continuous.comp continuous_fst)
      exact Filter.mem_of_superset (hopen.mem_nhds (C.gMat_det_isUnit hq).ne_zero)
        fun p hp => isUnit_iff_ne_zero.mpr hp
    have hmem2 : {p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ | p.1⁻¹ * matSym p.2 ∈ C.F.Ω} ∈
        𝓝 (C.gMat q, C.hMat q) :=
      hW_cont.preimage_mem_nhds (C.F.isOpen_Ω.mem_nhds hΩ)
    filter_upwards [hmem1, hmem2] with p _ hp2
    let lmul : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun Y => p.1⁻¹ * Y
          map_add' := fun A B => Matrix.mul_add p.1⁻¹ A B
          map_smul' := fun r A => Matrix.mul_smul p.1⁻¹ r A }
    have hlin : HasFDerivAt (fun H => p.1⁻¹ * matSym H) (lmul.comp matSymCLM) p.2 :=
      (lmul.comp matSymCLM).hasFDerivAt
    have hval := ((C.F.contDiffAt_val hp2).differentiableAt (by simp)).hasFDerivAt
    have hc := hval.comp p.2 hlin
    dsimp only [Φ]; unfold OperatorCurvatureFn.bilinVal
    change fderiv ℝ (C.F.val ∘ fun H => p.1⁻¹ * matSym H) p.2 X = _
    rw [hc.fderiv]
    simp [lmul, matSymCLM, matSym_eq_self hX_sym]
  have hΦ_diff : DifferentiableAt ℝ Φ (C.gMat q, C.hMat q) := by
    have hinv_sm : ContDiffAt ℝ ∞
        (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ => p.1⁻¹) (C.gMat q, C.hMat q) :=
      (contDiffAt_matrix_inv (C.gMat_det_isUnit hq)).comp (C.gMat q, C.hMat q) contDiffAt_fst
    have hms_sm : ContDiffAt ℝ ∞
        (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ => matSym p.2) (C.gMat q, C.hMat q) :=
      matSymCLM.contDiff.contDiffAt.comp (C.gMat q, C.hMat q) contDiffAt_snd
    have hW_sm : ContDiffAt ℝ ∞ (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
        p.1⁻¹ * matSym p.2) (C.gMat q, C.hMat q) := by
      refine contDiffAt_matrix_of_entries fun a b => ?_
      have heq : (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ => (p.1⁻¹ * matSym p.2) a b) =
          fun p => ∑ k : Fin n, p.1⁻¹ a k * (matSym p.2) k b := by
        funext p; exact Matrix.mul_apply
      rw [heq]
      exact ContDiffAt.sum fun k _ =>
        (contDiffAt_entry_of_matrix hinv_sm a k).mul (contDiffAt_entry_of_matrix hms_sm k b)
    have hB_sm : ContDiffAt ℝ ∞ (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
        p.1⁻¹ * X) (C.gMat q, C.hMat q) := by
      refine contDiffAt_matrix_of_entries fun a b => ?_
      have heq : (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ => (p.1⁻¹ * X) a b) =
          fun p => ∑ k : Fin n, p.1⁻¹ a k * X k b := by
        funext p; exact Matrix.mul_apply
      rw [heq]
      exact ContDiffAt.sum fun k _ =>
        (contDiffAt_entry_of_matrix hinv_sm a k).mul contDiffAt_const
    have hF1 : DifferentiableAt ℝ (fderiv ℝ C.F.val) ((C.gMat q)⁻¹ * matSym (C.hMat q)) :=
      (((C.F.contDiffAt_val hΩ).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).fderiv_right
        (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hd1 := hF1.hasFDerivAt.comp (C.gMat q, C.hMat q) (hW_sm.differentiableAt (by simp)).hasFDerivAt
    have hd2 := hd1.clm_apply (hB_sm.differentiableAt (by simp)).hasFDerivAt
    exact (hd2.congr_of_eventuallyEq hΦ_eq_ev).differentiableAt
  let dg := fderiv ℝ C.gMat q (dirT n)
  let dh := fderiv ℝ C.hMat q (dirT n)
  have hg_diff := (C.contDiffAt_gMat hq).differentiableAt (by simp)
  have hh_diff := (C.contDiffAt_hMat hq).differentiableAt (by simp)
  have hdg_entry : ∀ a b, dg a b = pt (fun p => C.gMat p a b) q := fun a b => by
    let ev : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun M => M a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hc := ev.hasFDerivAt.comp q hg_diff.hasFDerivAt
    unfold pt; change _ = fderiv ℝ (ev ∘ C.gMat) q (dirT n); rw [hc.fderiv]; rfl
  have hdh_entry : ∀ a b, dh a b = pt (fun p => C.hMat p a b) q := fun a b => by
    let ev : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun M => M a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hc := ev.hasFDerivAt.comp q hh_diff.hasFDerivAt
    unfold pt; change _ = fderiv ℝ (ev ∘ C.hMat) q (dirT n); rw [hc.fderiv]; rfl
  have hdg_sym : dgᵀ = dg := by
    ext a b; simp only [Matrix.transpose_apply, hdg_entry, C.lemma_2_1 hq]
    have hhs := congrFun (congrFun (C.hMat_symm hq) a) b
    simpa [Matrix.transpose_apply] using congrArg (-2 * C.Fval q * ·) hhs
  have hdh_sym : dhᵀ = dh := by
    ext a b; simp only [Matrix.transpose_apply, hdh_entry, C.lemma_2_3 hq]
    rw [C.cov2_symm ((C.contDiffAt_Fval hq).of_le (by simp)) b a]
    have h2 := congrFun (congrFun (C.h2Mat_symm hq) a) b
    have hg := congrFun (congrFun (C.gMat_symm q) a) b
    simp only [Matrix.transpose_apply] at h2 hg; rw [h2, hg]
  have hsplit : pt (fun p => C.Fup_c p i j) q =
      fderiv ℝ (fun G => fderiv ℝ (C.F.bilinVal G) (C.hMat q) X) (C.gMat q) dg +
      fderiv ℝ (fun H => fderiv ℝ (C.F.bilinVal (C.gMat q)) H X) (C.hMat q) dh := by
    rw [pt_congr hev]
    have hcomp := hΦ_diff.hasFDerivAt.comp q (hg_diff.hasFDerivAt.prodMk hh_diff.hasFDerivAt)
    have hp1 := hΦ_diff.hasFDerivAt.comp (C.gMat q)
      ((hasFDerivAt_id (C.gMat q)).prodMk (hasFDerivAt_const (C.hMat q) (C.gMat q)))
    have hp2 := hΦ_diff.hasFDerivAt.comp (C.hMat q)
      ((hasFDerivAt_const (C.gMat q) (C.hMat q)).prodMk (hasFDerivAt_id (C.hMat q)))
    have hf1 : fderiv ℝ (fun G => Φ (G, C.hMat q)) (C.gMat q) =
        (fderiv ℝ Φ (C.gMat q, C.hMat q)).comp
          ((ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ)).prod 0) := hp1.fderiv
    have hf2 : fderiv ℝ (fun H => Φ (C.gMat q, H)) (C.hMat q) =
        (fderiv ℝ Φ (C.gMat q, C.hMat q)).comp
          (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ))) := hp2.fderiv
    unfold pt
    change fderiv ℝ (Φ ∘ fun p => (C.gMat p, C.hMat p)) q (dirT n) =
      fderiv ℝ (fun G => Φ (G, C.hMat q)) (C.gMat q) dg +
      fderiv ℝ (fun H => Φ (C.gMat q, H)) (C.hMat q) dh
    rw [hcomp.fderiv, hf1, hf2]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply]
    rw [← map_add]; congr 1; ext <;> simp [dg, dh]
  -- Evaluate the `h`-derivative via `Fhess_eq_sum` and the `g`-derivative via `eq_2_7_coord`!
  have hH_part : fderiv ℝ (fun H => fderiv ℝ (C.F.bilinVal (C.gMat q)) H X) (C.hMat q) dh =
      ∑ k : Fin n, ∑ l : Fin n, C.Fhess_c q i j k l * pt (fun p => C.hMat p k l) q := by
    have h1 : fderiv ℝ (fun H => fderiv ℝ (C.F.bilinVal (C.gMat q)) H X) (C.hMat q) dh =
        Fhess C.F (C.gMat q) (C.hMat q) X dh := rfl
    rw [h1, Fhess_eq_sum C.F (C.gMat_posDef hq) (C.hMat_posDef hq) hX_sym hdh_sym]
    -- Collapse `∑ a b, FhessComp a b k l * symBasis i j a b = FhessComp i j k l`!
    have hX_eval : ∀ k l, ∑ a : Fin n, ∑ b : Fin n, C.Fhess_c q a b k l * X a b = C.Fhess_c q i j k l := fun k l => by
      let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => C.Fhess_c q a b k l
      have hMs : Mᵀ = M := by ext a b; exact FhessComp_symm_12 C.F (C.gMat q) (C.hMat q) b a k l
      have htr : ∑ a, ∑ b, C.Fhess_c q a b k l * X a b = (M * X).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, M, Matrix.of_apply]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hXs : X b a = X a b := by
          have := congrFun (congrFun hX_sym a) b; simpa [Matrix.transpose_apply] using this
        rw [hXs]
      rw [htr, trace_mul_symBasis hMs i j]; rfl
    calc ∑ a, ∑ b, ∑ k, ∑ l, FhessComp C.F (C.gMat q) (C.hMat q) a b k l * X a b * dh k l
        = ∑ k, ∑ l, (∑ a, ∑ b, C.Fhess_c q a b k l * X a b) * dh k l := by
          calc ∑ a, ∑ b, ∑ k, ∑ l, _
              = ∑ a, ∑ k, ∑ b, ∑ l, _ := Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = ∑ k, ∑ a, ∑ b, ∑ l, _ := Finset.sum_comm
            _ = ∑ k, ∑ a, ∑ l, ∑ b, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = ∑ k, ∑ l, ∑ a, ∑ b, _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ k, ∑ l, C.Fhess_c q i j k l * pt (fun p => C.hMat p k l) q := by
          simp_rw [hX_eval, hdh_entry]
  have hG_part : fderiv ℝ (fun G => fderiv ℝ (C.F.bilinVal G) (C.hMat q) X) (C.gMat q) dg =
      2 * C.Fval q * (∑ k : Fin n, ∑ l : Fin n, C.Fhess_c q i j k l * C.h2Mat q k l) +
      2 * C.Fval q * (∑ k : Fin n, C.Fup_c q j k * C.hMix q i k) := by
    have hG_ev : (fun G => fderiv ℝ (C.F.bilinVal G) (C.hMat q) X) =ᶠ[𝓝 (C.gMat q)]
        fun G => (Fup C.F G (C.hMat q) * X).trace := by
      have hinv_sm : ContDiffAt ℝ ∞ (fun G : Matrix (Fin n) (Fin n) ℝ => G⁻¹) (C.gMat q) :=
        contDiffAt_matrix_inv (C.gMat_det_isUnit hq)
      have hW_cont : ContinuousAt (fun G : Matrix (Fin n) (Fin n) ℝ => G⁻¹ * matSym (C.hMat q)) (C.gMat q) := by
        have hW_sm : ContDiffAt ℝ ∞ (fun G : Matrix (Fin n) (Fin n) ℝ => G⁻¹ * matSym (C.hMat q)) (C.gMat q) := by
          refine contDiffAt_matrix_of_entries fun a b => ?_
          have heq : (fun G : Matrix (Fin n) (Fin n) ℝ => (G⁻¹ * matSym (C.hMat q)) a b) =
              fun G => ∑ k : Fin n, G⁻¹ a k * (matSym (C.hMat q)) k b := by
            funext G; exact Matrix.mul_apply
          rw [heq]
          exact ContDiffAt.sum fun k _ => (contDiffAt_entry_of_matrix hinv_sm a k).mul contDiffAt_const
        exact hW_sm.continuousAt
      filter_upwards [hW_cont.preimage_mem_nhds (C.F.isOpen_Ω.mem_nhds hΩ)] with G hG
      rw [C.F.fderiv_bilinVal_apply hG X, matSym_eq_self hX_sym, ← Matrix.mul_assoc]
      rfl
    rw [hG_ev.fderiv_eq (𝕜 := ℝ), eq_2_7_coord C.F (C.gMat_posDef hq) (C.hMat_posDef hq) hX_sym hdg_sym]
    simp_rw [hdg_entry, C.lemma_2_1 hq]
    have hFs : ∀ a b, C.Fup_c q a b = C.Fup_c q b a := fun a b => by
      have := congrFun (congrFun (C.Fup_c_symm hq) b) a; simpa [Matrix.transpose_apply] using this
    have hhs : ∀ a b, C.hMat q a b = C.hMat q b a := fun a b => by
      have := congrFun (congrFun (C.hMat_symm hq) b) a; simpa [Matrix.transpose_apply] using this
    have hgi_s : ∀ a b, C.ginv q a b = C.ginv q b a := fun a b => by
      have := congrFun (congrFun (C.ginv_symm (q := q)) b) a; simpa [Matrix.transpose_apply] using this
    -- Collapse `X a b` using `symBasis` on both terms:
    have hX_sum : ∀ M : Matrix (Fin n) (Fin n) ℝ, Mᵀ = M →
        ∑ a : Fin n, ∑ b : Fin n, M a b * X a b = M i j := fun M hMs => by
      have htr : ∑ a, ∑ b, M a b * X a b = (M * X).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hXs : X b a = X a b := by
          have := congrFun (congrFun hX_sym a) b; simpa [Matrix.transpose_apply] using this
        rw [hXs]
      rw [htr, trace_mul_symBasis hMs i j]
    -- Part 1: `-∑ a b k l, (ginv k b * Fup a l) * X a b * (-2 F h_{kl}) = 2 F ∑ k, F^{jk} h_k^i`:
    have hp1 : -(∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (C.gMat q)⁻¹ k b * Fup C.F (C.gMat q) (C.hMat q) a l * X a b * (-2 * C.Fval q * C.hMat q k l)) =
        2 * C.Fval q * ∑ k : Fin n, C.Fup_c q j k * C.hMix q i k := by
      let M₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b =>
        ∑ k, C.Fup_c q a k * C.hMix q b k
      have hM₁_sym : M₁ᵀ = M₁ := by
        ext a b; simp only [Matrix.transpose_apply, M₁, Matrix.of_apply]; exact C.Fup_mul_hMix_symm hq a b
      have hinner : ∀ a b, ∑ k, ∑ l, (C.gMat q)⁻¹ k b * Fup C.F (C.gMat q) (C.hMat q) a l * C.hMat q k l =
          M₁ a b := fun a b => by
        dsimp only [M₁]; simp only [Matrix.of_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        unfold hMix Fup_c ginv; simp only [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by
          have h1 : (C.gMat q)⁻¹ k b = (C.gMat q)⁻¹ b k := hgi_s k b
          rw [h1]; ring
      calc -(∑ a, ∑ b, ∑ k, ∑ l, (C.gMat q)⁻¹ k b * Fup C.F (C.gMat q) (C.hMat q) a l * X a b *
              (-2 * C.Fval q * C.hMat q k l))
          = 2 * C.Fval q * ∑ a, ∑ b, (∑ k, ∑ l, (C.gMat q)⁻¹ k b * Fup C.F (C.gMat q) (C.hMat q) a l * C.hMat q k l) * X a b := by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun l _ => by ring
        _ = 2 * C.Fval q * ∑ a, ∑ b, M₁ a b * X a b := by simp_rw [hinner]
        _ = 2 * C.Fval q * M₁ i j := by rw [hX_sum M₁ hM₁_sym]
        _ = 2 * C.Fval q * ∑ k, C.Fup_c q j k * C.hMix q i k := by
            dsimp only [M₁]; simp only [Matrix.of_apply]; rw [C.Fup_mul_hMix_symm hq j i]
    -- Part 2: `-∑ a b k l, (∑ m, FhessComp a b m k * hMix l m) * X a b * (-2 F h_{kl}) = 2 F ∑ m k, F^{ij,mk} (h²)_{mk}`:
    have hp2 : -(∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (∑ m : Fin n, FhessComp C.F (C.gMat q) (C.hMat q) a b m k * ((C.gMat q)⁻¹ * C.hMat q) l m) *
          X a b * (-2 * C.Fval q * C.hMat q k l)) =
        2 * C.Fval q * ∑ m : Fin n, ∑ k : Fin n, C.Fhess_c q i j m k * C.h2Mat q m k := by
      let M₂ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b =>
        ∑ m, ∑ k, C.Fhess_c q a b m k * C.h2Mat q m k
      have hM₂_sym : M₂ᵀ = M₂ := by
        ext a b; simp only [Matrix.transpose_apply, M₂, Matrix.of_apply]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
        unfold Fhess_c; rw [FhessComp_symm_12]
      have hh2_mk : ∀ m k, ∑ l : Fin n, ((C.gMat q)⁻¹ * C.hMat q) l m * C.hMat q k l = C.h2Mat q m k := fun m k => by
        have hmul : (C.hMat q * ((C.gMat q)⁻¹ * C.hMat q)) k m = C.h2Mat q m k := by
          rw [← Matrix.mul_assoc]
          have := congrFun (congrFun (C.h2Mat_symm hq) m) k
          simpa [Matrix.transpose_apply, h2Mat, ginv] using this
        rw [← hmul, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun l _ => by ring
      have hinner : ∀ a b, ∑ k, ∑ l,
          (∑ m, FhessComp C.F (C.gMat q) (C.hMat q) a b m k * ((C.gMat q)⁻¹ * C.hMat q) l m) * C.hMat q k l =
          M₂ a b := fun a b => by
        dsimp only [M₂]; simp only [Matrix.of_apply]
        calc ∑ k, ∑ l, (∑ m, C.Fhess_c q a b m k * ((C.gMat q)⁻¹ * C.hMat q) l m) * C.hMat q k l
            = ∑ k, ∑ m, C.Fhess_c q a b m k * ∑ l, ((C.gMat q)⁻¹ * C.hMat q) l m * C.hMat q k l := by
              refine Finset.sum_congr rfl fun k _ => ?_
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
          _ = ∑ m, ∑ k, C.Fhess_c q a b m k * C.h2Mat q m k := by
              simp_rw [hh2_mk]; rw [Finset.sum_comm]
      calc -(∑ a, ∑ b, ∑ k, ∑ l,
              (∑ m, FhessComp C.F (C.gMat q) (C.hMat q) a b m k * ((C.gMat q)⁻¹ * C.hMat q) l m) *
                X a b * (-2 * C.Fval q * C.hMat q k l))
          = 2 * C.Fval q * ∑ a, ∑ b,
              (∑ k, ∑ l, (∑ m, FhessComp C.F (C.gMat q) (C.hMat q) a b m k * ((C.gMat q)⁻¹ * C.hMat q) l m) *
                C.hMat q k l) * X a b := by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun l _ => by ring
        _ = 2 * C.Fval q * ∑ a, ∑ b, M₂ a b * X a b := by simp_rw [hinner]
        _ = 2 * C.Fval q * M₂ i j := by rw [hX_sum M₂ hM₂_sym]
        _ = _ := rfl
    have hp2_match : ∑ a : Fin n, ∑ b : Fin n, ∑ m : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        FhessComp C.F (C.gMat q) (C.hMat q) a b m k * ((C.gMat q)⁻¹ * C.hMat q) l m *
          X a b * (-2 * C.Fval q * C.hMat q k l) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (∑ m : Fin n, FhessComp C.F (C.gMat q) (C.hMat q) a b m k * ((C.gMat q)⁻¹ * C.hMat q) l m) *
          X a b * (-2 * C.Fval q * C.hMat q k l) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
    rw [hp2_match]
    linarith [hp1, hp2]
  rw [hsplit, hG_part, hH_part]
  simp_rw [C.lemma_2_3 hq]
  have hcombine : (∑ k, ∑ l, C.Fhess_c q i j k l * (C.cov2 C.Fval q k l - C.Fval q * C.h2Mat q k l +
        c * C.Fval q * C.gMat q k l)) +
      2 * C.Fval q * (∑ k, ∑ l, C.Fhess_c q i j k l * C.h2Mat q k l) =
      ∑ k, ∑ l, C.Fhess_c q i j k l * (C.αMat q k l + c * C.Fval q * C.gMat q k l) := by
    unfold αMat; simp only [Matrix.of_apply]
    rw [Finset.mul_sum]
    conv_lhs => arg 2; arg 2; ext k; rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => by ring
  linarith

/-- **Equation (3.2)** (contracted with any symmetric matrix `X`, p. 1056). -/
theorem eq_3_2 {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (X : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, X i j * pt (fun p => C.Fup_c p i j) q =
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        X i j * C.Fhess_c q i j k l * (C.αMat q k l + c * C.Fval q * C.gMat q k l)) +
      2 * C.Fval q * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        X i j * C.Fup_c q j k * C.hMix q i k) := by
  have hterm : ∀ i j : Fin n, X i j * pt (fun p => C.Fup_c p i j) q =
      (∑ k : Fin n, ∑ l : Fin n,
        X i j * C.Fhess_c q i j k l * (C.αMat q k l + c * C.Fval q * C.gMat q k l)) +
      2 * C.Fval q * (∑ k : Fin n, X i j * C.Fup_c q j k * C.hMix q i k) := fun i j => by
    rw [C.pt_Fup_c hq i j, mul_add]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    · rw [show X i j * (2 * C.Fval q * ∑ k, C.Fup_c q j k * C.hMix q i k) =
          2 * C.Fval q * (X i j * ∑ k, C.Fup_c q j k * C.hMix q i k) by ring]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

/-- **Equation (3.3)** (p. 1057):
`(∂_t ∇²_{ij} - ∇²_{ij} ∂_t) f = -∑ k, (∂_t Γ^k_{ij}) ∇_k f`. -/
theorem eq_3_3 {f : (Fin n → ℝ) × ℝ → ℝ} {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω)
    (hf : ContDiffAt ℝ ∞ f q) (i j : Fin n) :
    pt (fun p => C.cov2 f p i j) q - C.cov2 (pt f) q i j =
      -∑ k : Fin n, pt (fun p => C.Γ p k i j) q * C.cov1 f q k := by
  unfold cov2 covCov cov1
  rw [pt_sub ((contDiffAt_pd (contDiffAt_pd hf)).differentiableAt (by simp))
      (DifferentiableAt.fun_sum fun m _ =>
        ((C.contDiffAt_Γ hq m i j).mul (contDiffAt_pd hf)).differentiableAt (by simp)),
    pt_sum _ fun m _ => ((C.contDiffAt_Γ hq m i j).mul (contDiffAt_pd hf)).differentiableAt (by simp)]
  have h1 : pt (pd i (pd j f)) q = pd i (pd j (pt f)) q := by
    have hev : pd j (pt f) =ᶠ[𝓝 q] pt (pd j f) := by
      have hf2 : ContDiffAt ℝ (2 : ℕ∞) f q := hf.of_le (by simp)
      filter_upwards [hf2.eventually (by simp)] with p hp
      exact (pt_pd_comm hp).symm
    rw [pt_pd_comm ((contDiffAt_pd hf).of_le (by simp)), pd_congr hev]
  have h2 : ∀ m, pt (fun p => C.Γ p m i j * pd m f p) q =
      pt (fun p => C.Γ p m i j) q * pd m f q + C.Γ q m i j * pd m (pt f) q := fun m => by
    rw [pt_mul ((C.contDiffAt_Γ hq m i j).differentiableAt (by simp))
        ((contDiffAt_pd hf).differentiableAt (by simp)),
      pt_pd_comm (hf.of_le (by simp))]
  simp_rw [h1, h2, Finset.sum_add_distrib]
  ring

/-- **Lemma 5** (§3, p. 1056):
`[∂_t, □] F = F^{ij,kl} ∇²_{ij} F (α_{kl} + c F g_{kl}) + 2 F^{ij} h_i^k (F ∇²_{kj} F + ∇_k F ∇_j F) + (F - F^{ij} h_{ij}) |∇F|²`. -/
theorem lemma_5 {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) :
    pt (C.box C.Fval) q - C.box (pt C.Fval) q =
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        C.Fhess_c q i j k l * C.cov2 C.Fval q i j * (C.αMat q k l + c * C.Fval q * C.gMat q k l)) +
      2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        C.Fup_c q i j * C.hMix q k i *
          (C.Fval q * C.cov2 C.Fval q k j + C.cov1 C.Fval q k * C.cov1 C.Fval q j)) +
      (C.Fval q - ∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.hMat q i j) * C.gradFSq q := by
  have hFs : ∀ a b, C.Fup_c q a b = C.Fup_c q b a := fun a b => by
    have := congrFun (congrFun (C.Fup_c_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have hhs : ∀ a b, C.hMat q a b = C.hMat q b a := fun a b => by
    have := congrFun (congrFun (C.hMat_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have hgi_s : ∀ a b, C.ginv q a b = C.ginv q b a := fun a b => by
    have := congrFun (congrFun (C.ginv_symm (q := q)) b) a; simpa [Matrix.transpose_apply] using this
  have hcov2_sym : ∀ a b, C.cov2 C.Fval q a b = C.cov2 C.Fval q b a := fun a b =>
    C.cov2_symm ((C.contDiffAt_Fval hq).of_le (by simp)) a b
  -- Step 1: Split `pt (□ F) - □ (pt F) = (pt F^{ij}) ∇²_{ij} F + F^{ij} (pt ∇²_{ij} F - ∇²_{ij} pt F)`:
  have hprod : pt (C.box C.Fval) q - C.box (pt C.Fval) q =
      (∑ i, ∑ j, C.cov2 C.Fval q i j * pt (fun p => C.Fup_c p i j) q) -
      (∑ i, ∑ j, ∑ k, C.Fup_c q i j * C.cov1 C.Fval q k * pt (fun p => C.Γ p k i j) q) := by
    unfold box
    rw [pt_sum _ fun i _ => DifferentiableAt.fun_sum fun j _ =>
      ((C.contDiffAt_Fup_entry hq i j).mul (C.contDiffAt_cov2 hq (C.contDiffAt_Fval hq) i j)).differentiableAt (by simp)]
    have ht : ∀ i, pt (fun p => ∑ j, C.Fup_c p i j * C.cov2 C.Fval p i j) q =
        ∑ j, (pt (fun p => C.Fup_c p i j) q * C.cov2 C.Fval q i j +
          C.Fup_c q i j * pt (fun p => C.cov2 C.Fval p i j) q) := fun i => by
      rw [pt_sum _ fun j _ =>
        ((C.contDiffAt_Fup_entry hq i j).mul (C.contDiffAt_cov2 hq (C.contDiffAt_Fval hq) i j)).differentiableAt (by simp)]
      refine Finset.sum_congr rfl fun j _ =>
        pt_mul ((C.contDiffAt_Fup_entry hq i j).differentiableAt (by simp))
          ((C.contDiffAt_cov2 hq (C.contDiffAt_Fval hq) i j).differentiableAt (by simp))
    simp_rw [ht, Finset.sum_add_distrib]
    have hdiff : (∑ i, ∑ j, C.Fup_c q i j * pt (fun p => C.cov2 C.Fval p i j) q) -
        (∑ i, ∑ j, C.Fup_c q i j * C.cov2 (pt C.Fval) q i j) =
        -∑ i, ∑ j, ∑ k, C.Fup_c q i j * C.cov1 C.Fval q k * pt (fun p => C.Γ p k i j) q := by
      have h1 : (∑ i, ∑ j, C.Fup_c q i j * pt (fun p => C.cov2 C.Fval p i j) q) -
          (∑ i, ∑ j, C.Fup_c q i j * C.cov2 (pt C.Fval) q i j) =
          ∑ i, ∑ j, C.Fup_c q i j * (pt (fun p => C.cov2 C.Fval p i j) q - C.cov2 (pt C.Fval) q i j) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
      rw [h1]
      simp_rw [C.eq_3_3 hq (C.contDiffAt_Fval hq), mul_neg, Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have hcomm : ∑ i, ∑ j, pt (fun p => C.Fup_c p i j) q * C.cov2 C.Fval q i j =
        ∑ i, ∑ j, C.cov2 C.Fval q i j * pt (fun p => C.Fup_c p i j) q :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    linarith
  -- Step 2: Evaluate `-∑ i j k, F^{ij} ∇_k F ∂_t Γ^k_{ij}` using Lemma 3 (`lemma_3_codazzi`) and Eq. (2.8)!
  have hΓ_term : -(∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        C.Fup_c q i j * C.cov1 C.Fval q k * pt (fun p => C.Γ p k i j) q) =
      2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        C.Fup_c q i j * C.hMix q k i * C.cov1 C.Fval q k * C.cov1 C.Fval q j) +
      (C.Fval q - ∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.hMat q i j) * C.gradFSq q := by
    simp_rw [C.lemma_3_codazzi hq, mul_neg, Finset.sum_neg_distrib, neg_neg]
    have hsplit : ∀ i j k, C.Fup_c q i j * C.cov1 C.Fval q k *
        (∑ l, C.ginv q k l * (C.cov1 C.Fval q i * C.hMat q j l + C.cov1 C.Fval q j * C.hMat q i l -
          C.cov1 C.Fval q l * C.hMat q i j + C.Fval q * C.cov02 C.hMat q l i j)) =
        C.Fup_c q i j * C.cov1 C.Fval q k * C.cov1 C.Fval q i * C.hMix q k j +
        C.Fup_c q i j * C.cov1 C.Fval q k * C.cov1 C.Fval q j * C.hMix q k i -
        C.Fup_c q i j * C.hMat q i j * (∑ l, C.ginv q k l * C.cov1 C.Fval q k * C.cov1 C.Fval q l) +
        C.Fval q * ∑ l, C.ginv q k l * C.cov1 C.Fval q k * (C.Fup_c q i j * C.cov02 C.hMat q l i j) := fun i j k => by
      have hm : ∀ a, ∑ l, C.ginv q k l * C.hMat q a l = C.hMix q k a := fun a => by
        unfold hMix; simp only [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun l _ => by rw [hhs a l]
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      have ha : ∑ l, C.Fup_c q i j * C.cov1 C.Fval q k * (C.ginv q k l * (C.cov1 C.Fval q i * C.hMat q j l)) =
          C.Fup_c q i j * C.cov1 C.Fval q k * C.cov1 C.Fval q i * C.hMix q k j := by
        rw [← hm j, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      have hb : ∑ l, C.Fup_c q i j * C.cov1 C.Fval q k * (C.ginv q k l * (C.cov1 C.Fval q j * C.hMat q i l)) =
          C.Fup_c q i j * C.cov1 C.Fval q k * C.cov1 C.Fval q j * C.hMix q k i := by
        rw [← hm i, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      have hc : ∑ l, C.Fup_c q i j * C.cov1 C.Fval q k * (C.ginv q k l * (C.cov1 C.Fval q l * C.hMat q i j)) =
          ∑ l, C.Fup_c q i j * C.hMat q i j * (C.ginv q k l * C.cov1 C.Fval q k * C.cov1 C.Fval q l) :=
        Finset.sum_congr rfl fun l _ => by ring
      have hd : ∑ l, C.Fup_c q i j * C.cov1 C.Fval q k * (C.ginv q k l * (C.Fval q * C.cov02 C.hMat q l i j)) =
          ∑ l, C.Fval q * (C.ginv q k l * C.cov1 C.Fval q k * (C.Fup_c q i j * C.cov02 C.hMat q l i j)) :=
        Finset.sum_congr rfl fun l _ => by ring
      rw [ha, hb, hc, hd]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have ht1 : ∑ i, ∑ j, ∑ k, C.Fup_c q i j * C.cov1 C.Fval q k * C.cov1 C.Fval q i * C.hMix q k j =
        ∑ i, ∑ j, ∑ k, C.Fup_c q i j * C.hMix q k i * C.cov1 C.Fval q k * C.cov1 C.Fval q j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by rw [hFs j i]; ring
    have ht2 : ∑ i, ∑ j, ∑ k, C.Fup_c q i j * C.cov1 C.Fval q k * C.cov1 C.Fval q j * C.hMix q k i =
        ∑ i, ∑ j, ∑ k, C.Fup_c q i j * C.hMix q k i * C.cov1 C.Fval q k * C.cov1 C.Fval q j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    have ht3 : ∑ i, ∑ j, ∑ k, C.Fup_c q i j * C.hMat q i j *
          (∑ l, C.ginv q k l * C.cov1 C.Fval q k * C.cov1 C.Fval q l) =
        (∑ i, ∑ j, C.Fup_c q i j * C.hMat q i j) * C.gradFSq q := by
      unfold gradFSq
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
    have ht4 : ∑ i, ∑ j, ∑ k, C.Fval q * ∑ l, C.ginv q k l * C.cov1 C.Fval q k *
          (C.Fup_c q i j * C.cov02 C.hMat q l i j) = C.Fval q * C.gradFSq q := by
      unfold gradFSq
      have hpull : ∑ i, ∑ j, ∑ k, C.Fval q * ∑ l, C.ginv q k l * C.cov1 C.Fval q k *
            (C.Fup_c q i j * C.cov02 C.hMat q l i j) =
          C.Fval q * ∑ i, ∑ j, ∑ k, ∑ l, C.ginv q k l * C.cov1 C.Fval q k *
            (C.Fup_c q i j * C.cov02 C.hMat q l i j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
      rw [hpull]; congr 1
      calc ∑ i, ∑ j, ∑ k, ∑ l, C.ginv q k l * C.cov1 C.Fval q k * (C.Fup_c q i j * C.cov02 C.hMat q l i j)
          = ∑ i, ∑ k, ∑ j, ∑ l, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, ∑ l, _ := Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ l, ∑ j, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k, ∑ l, ∑ i, ∑ j, _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ k, ∑ l, C.ginv q k l * C.cov1 C.Fval q k *
              ∑ i, ∑ j, C.Fup_c q i j * C.cov02 C.hMat q l i j := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ k, ∑ l, C.ginv q k l * C.cov1 C.Fval q k * C.cov1 C.Fval q l := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            rw [← C.eq_2_8 hq l]
    rw [ht1, ht2, ht3, ht4]; ring
  -- Step 3: Substitute `eq_3_2` for `X = cov2 F` and match the `2 F F^{jk} h_k^i ∇²_{ij} F` index order:
  have hF_term := C.eq_3_2 hq (Matrix.of fun i j => C.cov2 C.Fval q i j)
  simp only [Matrix.of_apply] at hF_term
  have hreidx : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      C.cov2 C.Fval q i j * C.Fup_c q j k * C.hMix q i k =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        C.Fup_c q i j * C.hMix q k i * C.cov2 C.Fval q k j := by
    calc ∑ i, ∑ j, ∑ k, C.cov2 C.Fval q i j * C.Fup_c q j k * C.hMix q i k
        = ∑ k, ∑ j, ∑ i, C.Fup_c q k j * C.hMix q i k * C.cov2 C.Fval q i j := by
          calc ∑ i, ∑ j, ∑ k, _ = ∑ i, ∑ k, ∑ j, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ k, ∑ i, ∑ j, _ := Finset.sum_comm
            _ = ∑ k, ∑ j, ∑ i, _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun i _ => by rw [hFs j k]; ring
      _ = _ := rfl
  have hhess_re : ∑ i, ∑ j, ∑ k, ∑ l,
      C.cov2 C.Fval q i j * C.Fhess_c q i j k l * (C.αMat q k l + c * C.Fval q * C.gMat q k l) =
      ∑ i, ∑ j, ∑ k, ∑ l,
        C.Fhess_c q i j k l * C.cov2 C.Fval q i j * (C.αMat q k l + c * C.Fval q * C.gMat q k l) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hmix_comb : 2 * (∑ i, ∑ j, ∑ k, C.Fup_c q i j * C.hMix q k i *
        (C.Fval q * C.cov2 C.Fval q k j + C.cov1 C.Fval q k * C.cov1 C.Fval q j)) =
      2 * C.Fval q * (∑ i, ∑ j, ∑ k, C.Fup_c q i j * C.hMix q k i * C.cov2 C.Fval q k j) +
      2 * (∑ i, ∑ j, ∑ k, C.Fup_c q i j * C.hMix q k i * C.cov1 C.Fval q k * C.cov1 C.Fval q j) := by
    simp only [mul_add, Finset.sum_add_distrib]
    have ha : ∑ i, ∑ j, ∑ k, C.Fup_c q i j * C.hMix q k i * (C.Fval q * C.cov2 C.Fval q k j) =
        C.Fval q * ∑ i, ∑ j, ∑ k, C.Fup_c q i j * C.hMix q k i * C.cov2 C.Fval q k j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have hb : ∑ i, ∑ j, ∑ k, C.Fup_c q i j * C.hMix q k i * (C.cov1 C.Fval q k * C.cov1 C.Fval q j) =
        ∑ i, ∑ j, ∑ k, C.Fup_c q i j * C.hMix q k i * C.cov1 C.Fval q k * C.cov1 C.Fval q j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    rw [ha, hb]; ring
  rw [hreidx] at hF_term
  linarith [hprod, hF_term, hΓ_term, hhess_re, hmix_comb]

/-! ### Lemma 6: Evolution of `∇F` (pp. 1057–1058) -/

/-- **Lemma 6** (§3, p. 1057):
`((∂_t - □) ∇F)_i = F^{kl,rs} ∇_i h_{rs} α_{kl} + 2 F^{kl} b^{rs} F (h²)_{rl} ∇_i h_{ks} + F^{kl}(h²)_{kl} ∇_i F + (F^{kl} h_l^m h_{ki} - F^{kl} h_{kl} h_i^m) ∇_m F + c (F^{kl} g_{ki} ∇_l F + F ∇_i tr(Ḟ))`. -/
theorem lemma_6 {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i : Fin n) :
    pt (fun p => C.cov1 C.Fval p i) q - C.box_cov (C.cov1 C.Fval) q i =
      (∑ k : Fin n, ∑ l : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        C.Fhess_c q k l r s * C.cov02 C.hMat q i r s * C.αMat q k l) +
      2 * (∑ k : Fin n, ∑ l : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        C.Fup_c q k l * C.bMat q r s * C.Fval q * C.h2Mat q r l * C.cov02 C.hMat q i k s) +
      (∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.h2Mat q k l) * C.cov1 C.Fval q i +
      (∑ m : Fin n,
        ((∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.hMix q m l * C.hMat q k i) -
         (∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.hMat q k l) * C.hMix q m i) * C.cov1 C.Fval q m) +
      c * ((∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.gMat q k i * C.cov1 C.Fval q l) +
        C.Fval q * C.cov1 C.trF q i) := by
  have hFs : ∀ a b, C.Fup_c q a b = C.Fup_c q b a := fun a b => by
    have := congrFun (congrFun (C.Fup_c_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have hgs : ∀ a b, C.gMat q a b = C.gMat q b a := fun a b => by
    have := congrFun (congrFun (C.gMat_symm q) b) a; simpa [Matrix.transpose_apply] using this
  have hhs : ∀ a b, C.hMat q a b = C.hMat q b a := fun a b => by
    have := congrFun (congrFun (C.hMat_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have hgi_s : ∀ a b, C.ginv q a b = C.ginv q b a := fun a b => by
    have := congrFun (congrFun (C.ginv_symm (q := q)) b) a; simpa [Matrix.transpose_apply] using this
  -- Step 1: `∂_t ∇_i F - (□ ∇F)_i = ∇_i (∂_t F - □F) + (∇_i □F - (□ ∇F)_i)`!
  have hcomm_pt : pt (fun p => C.cov1 C.Fval p i) q = C.cov1 (pt C.Fval) q i :=
    pt_pd_comm ((C.contDiffAt_Fval hq).of_le (by simp))
  have hev_dt : pt C.Fval =ᶠ[𝓝 q]
      fun p => C.box C.Fval p +
        (∑ k, ∑ l, C.Fup_c p k l * C.h2Mat p k l) * C.Fval p + c * C.trF p * C.Fval p := by
    filter_upwards [C.isOpen_Ω.mem_nhds hq] with p hp
    rw [C.lemma_2_9 hp]; ring
  have hF2_sm : ContDiffAt ℝ ∞ (fun p => ∑ k, ∑ l, C.Fup_c p k l * C.h2Mat p k l) q :=
    ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ =>
      (C.contDiffAt_Fup_entry hq k l).mul (C.contDiffAt_h2Mat_entry hq k l)
  -- Covariant derivative of `(h²)_{kl}`: `∇_i (h²)_{kl} = h_l^s ∇_i h_{ks} + h_k^r ∇_i h_{rl}`!
  have hcov_h2 : ∀ k l, C.cov02 C.h2Mat q i k l =
      (∑ s, C.hMix q s l * C.cov02 C.hMat q i k s) + ∑ r, C.hMix q r k * C.cov02 C.hMat q i r l := fun k l => by
    have heq : (fun p => C.h2Mat p k l) = fun p => ∑ r, ∑ s, C.ginv p r s * C.hMat p k r * C.hMat p s l := by
      funext p; unfold h2Mat; simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    have hpd_h2 : pd i (fun p => C.h2Mat p k l) q =
        ∑ r, ∑ s, (pd i (fun p => C.ginv p r s) q * C.hMat q k r * C.hMat q s l +
          C.ginv q r s * pd i (fun p => C.hMat p k r) q * C.hMat q s l +
          C.ginv q r s * C.hMat q k r * pd i (fun p => C.hMat p s l) q) := by
      rw [heq, pd_sum _ fun r _ => DifferentiableAt.fun_sum fun s _ =>
        (((C.contDiffAt_ginv_entry hq r s).mul (C.contDiffAt_hMat_entry hq k r)).mul
          (C.contDiffAt_hMat_entry hq s l)).differentiableAt (by simp)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pd_sum _ fun s _ =>
        (((C.contDiffAt_ginv_entry hq r s).mul (C.contDiffAt_hMat_entry hq k r)).mul
          (C.contDiffAt_hMat_entry hq s l)).differentiableAt (by simp)]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [pd_mul (((C.contDiffAt_ginv_entry hq r s).mul (C.contDiffAt_hMat_entry hq k r)).differentiableAt (by simp))
          ((C.contDiffAt_hMat_entry hq s l).differentiableAt (by simp)),
        pd_mul ((C.contDiffAt_ginv_entry hq r s).differentiableAt (by simp))
          ((C.contDiffAt_hMat_entry hq k r).differentiableAt (by simp))]
      ring
    have hgi_pd : ∀ r s, pd i (fun p => C.ginv p r s) q =
        -(∑ m, C.Γ q r i m * C.ginv q m s) - ∑ m, C.Γ q s i m * C.ginv q r m := fun r s => by
      have h0 := C.cov20_ginv_eq_zero hq i r s; unfold cov20 at h0; linarith
    have hh_pd : ∀ a b, pd i (fun p => C.hMat p a b) q =
        C.cov02 C.hMat q i a b + (∑ m, C.Γ q m i a * C.hMat q m b) +
          ∑ m, C.Γ q m i b * C.hMat q a m := fun a b => by unfold cov02; ring
    have hc_r : ∑ r, ∑ s, (∑ m, C.Γ q r i m * C.ginv q m s) * C.hMat q k r * C.hMat q s l =
        ∑ r, ∑ s, C.ginv q r s * (∑ m, C.Γ q m i r * C.hMat q k m) * C.hMat q s l := by
      calc ∑ r, ∑ s, (∑ m, C.Γ q r i m * C.ginv q m s) * C.hMat q k r * C.hMat q s l
          = ∑ r, ∑ s, ∑ m, C.Γ q r i m * C.ginv q m s * C.hMat q k r * C.hMat q s l :=
            Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by rw [Finset.sum_mul, Finset.sum_mul]
        _ = ∑ m, ∑ s, ∑ r, C.ginv q m s * (C.Γ q r i m * C.hMat q k r) * C.hMat q s l := by
            calc ∑ r, ∑ s, ∑ m, _ = ∑ r, ∑ m, ∑ s, _ := Finset.sum_congr rfl fun r _ => Finset.sum_comm
              _ = ∑ m, ∑ r, ∑ s, _ := Finset.sum_comm
              _ = ∑ m, ∑ s, ∑ r, _ := Finset.sum_congr rfl fun m _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun s _ =>
                  Finset.sum_congr rfl fun r _ => by ring
        _ = _ := Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum, Finset.sum_mul]
    have hc_s : ∑ r, ∑ s, (∑ m, C.Γ q s i m * C.ginv q r m) * C.hMat q k r * C.hMat q s l =
        ∑ r, ∑ s, C.ginv q r s * C.hMat q k r * ∑ m, C.Γ q m i s * C.hMat q m l := by
      calc ∑ r, ∑ s, (∑ m, C.Γ q s i m * C.ginv q r m) * C.hMat q k r * C.hMat q s l
          = ∑ r, ∑ s, ∑ m, C.Γ q s i m * C.ginv q r m * C.hMat q k r * C.hMat q s l :=
            Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by rw [Finset.sum_mul, Finset.sum_mul]
        _ = ∑ r, ∑ m, ∑ s, C.ginv q r m * C.hMat q k r * (C.Γ q s i m * C.hMat q s l) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun s _ => by ring
        _ = _ := Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
    have hc_k : ∑ r, ∑ s, C.ginv q r s * (∑ m, C.Γ q m i k * C.hMat q m r) * C.hMat q s l =
        ∑ m, C.Γ q m i k * C.h2Mat q m l := by
      calc ∑ r, ∑ s, C.ginv q r s * (∑ m, C.Γ q m i k * C.hMat q m r) * C.hMat q s l
          = ∑ m, C.Γ q m i k * ∑ r, ∑ s, C.hMat q m r * C.ginv q r s * C.hMat q s l := by
            have h1 : ∀ r s, C.ginv q r s * (∑ m, C.Γ q m i k * C.hMat q m r) * C.hMat q s l =
                ∑ m, C.Γ q m i k * (C.hMat q m r * C.ginv q r s * C.hMat q s l) := fun r s => by
              rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
            simp_rw [h1]
            calc ∑ r, ∑ s, ∑ m, _ = ∑ r, ∑ m, ∑ s, _ := Finset.sum_congr rfl fun r _ => Finset.sum_comm
              _ = ∑ m, ∑ r, ∑ s, _ := Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun m _ => by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
        _ = _ := Finset.sum_congr rfl fun m _ => by
            have h2m : ∑ r, ∑ s, C.hMat q m r * C.ginv q r s * C.hMat q s l = C.h2Mat q m l := by
              unfold h2Mat; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
            rw [h2m]
    have hc_l : ∑ r, ∑ s, C.ginv q r s * C.hMat q k r * (∑ m, C.Γ q m i l * C.hMat q s m) =
        ∑ m, C.Γ q m i l * C.h2Mat q k m := by
      calc ∑ r, ∑ s, C.ginv q r s * C.hMat q k r * (∑ m, C.Γ q m i l * C.hMat q s m)
          = ∑ m, C.Γ q m i l * ∑ r, ∑ s, C.hMat q k r * C.ginv q r s * C.hMat q s m := by
            have h1 : ∀ r s, C.ginv q r s * C.hMat q k r * (∑ m, C.Γ q m i l * C.hMat q s m) =
                ∑ m, C.Γ q m i l * (C.hMat q k r * C.ginv q r s * C.hMat q s m) := fun r s => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
            simp_rw [h1]
            calc ∑ r, ∑ s, ∑ m, _ = ∑ r, ∑ m, ∑ s, _ := Finset.sum_congr rfl fun r _ => Finset.sum_comm
              _ = ∑ m, ∑ r, ∑ s, _ := Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun m _ => by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
        _ = _ := Finset.sum_congr rfl fun m _ => by
            have h2m : ∑ r, ∑ s, C.hMat q k r * C.ginv q r s * C.hMat q s m = C.h2Mat q k m := by
              unfold h2Mat; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
            rw [h2m]
    have hmain1 : ∑ r, ∑ s, C.ginv q r s * C.cov02 C.hMat q i k r * C.hMat q s l =
        ∑ s, C.hMix q s l * C.cov02 C.hMat q i k s := by
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold hMix; simp only [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => by ring
    have hmain2 : ∑ r, ∑ s, C.ginv q r s * C.hMat q k r * C.cov02 C.hMat q i s l =
        ∑ r, C.hMix q r k * C.cov02 C.hMat q i r l := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
      unfold hMix; simp only [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by rw [hhs k r, hgi_s r s]
    conv_lhs => unfold cov02
    rw [hpd_h2]
    simp only [hgi_pd, hh_pd, sub_mul, add_mul, mul_add, neg_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [hc_r, hc_s, hc_k, hc_l, hmain1, hmain2]; linarith
  -- Covariant derivative of `F^{kl} (h²)_{kl}`:
  have hcov_Fh2 : C.cov1 (fun p => ∑ k, ∑ l, C.Fup_c p k l * C.h2Mat p k l) q i =
      (∑ k, ∑ l, ∑ r, ∑ s, C.Fhess_c q k l r s * C.cov02 C.hMat q i r s * C.h2Mat q k l) +
      2 * ∑ k, ∑ l, ∑ s, C.Fup_c q k l * C.hMix q s l * C.cov02 C.hMat q i k s := by
    unfold cov1
    rw [pd_sum _ fun k _ => DifferentiableAt.fun_sum fun l _ =>
      ((C.contDiffAt_Fup_entry hq k l).mul (C.contDiffAt_h2Mat_entry hq k l)).differentiableAt (by simp)]
    have ht : ∀ k, pd i (fun p => ∑ l, C.Fup_c p k l * C.h2Mat p k l) q =
        ∑ l, (pd i (fun p => C.Fup_c p k l) q * C.h2Mat q k l +
          C.Fup_c q k l * pd i (fun p => C.h2Mat p k l) q) := fun k => by
      rw [pd_sum _ fun l _ =>
        ((C.contDiffAt_Fup_entry hq k l).mul (C.contDiffAt_h2Mat_entry hq k l)).differentiableAt (by simp)]
      refine Finset.sum_congr rfl fun l _ =>
        pd_mul ((C.contDiffAt_Fup_entry hq k l).differentiableAt (by simp))
          ((C.contDiffAt_h2Mat_entry hq k l).differentiableAt (by simp))
    simp_rw [ht, Finset.sum_add_distrib]
    have hpd_F : ∀ k l, pd i (fun p => C.Fup_c p k l) q =
        C.cov20 C.Fup_c q i k l - (∑ m, C.Γ q k i m * C.Fup_c q m l) -
          ∑ m, C.Γ q l i m * C.Fup_c q k m := fun k l => by unfold cov20; ring
    have hpd_h2 : ∀ k l, pd i (fun p => C.h2Mat p k l) q =
        C.cov02 C.h2Mat q i k l + (∑ m, C.Γ q m i k * C.h2Mat q m l) +
          ∑ m, C.Γ q m i l * C.h2Mat q k m := fun k l => by unfold cov02; ring
    have hc1 : ∑ k, ∑ l, (∑ m, C.Γ q k i m * C.Fup_c q m l) * C.h2Mat q k l =
        ∑ k, ∑ l, C.Fup_c q k l * ∑ m, C.Γ q m i k * C.h2Mat q m l := by
      calc ∑ k, ∑ l, (∑ m, C.Γ q k i m * C.Fup_c q m l) * C.h2Mat q k l
          = ∑ k, ∑ l, ∑ m, C.Γ q k i m * C.Fup_c q m l * C.h2Mat q k l :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_mul _ _ _
        _ = ∑ m, ∑ l, ∑ k, C.Fup_c q m l * (C.Γ q k i m * C.h2Mat q k l) := by
            calc ∑ k, ∑ l, ∑ m, _ = ∑ k, ∑ m, ∑ l, _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
              _ = ∑ m, ∑ k, ∑ l, _ := Finset.sum_comm
              _ = ∑ m, ∑ l, ∑ k, _ := Finset.sum_congr rfl fun m _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ =>
                  Finset.sum_congr rfl fun k _ => by ring
        _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
    have hc2 : ∑ k, ∑ l, (∑ m, C.Γ q l i m * C.Fup_c q k m) * C.h2Mat q k l =
        ∑ k, ∑ l, C.Fup_c q k l * ∑ m, C.Γ q m i l * C.h2Mat q k m := by
      calc ∑ k, ∑ l, (∑ m, C.Γ q l i m * C.Fup_c q k m) * C.h2Mat q k l
          = ∑ k, ∑ l, ∑ m, C.Γ q l i m * C.Fup_c q k m * C.h2Mat q k l :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_mul _ _ _
        _ = ∑ k, ∑ m, ∑ l, C.Fup_c q k m * (C.Γ q l i m * C.h2Mat q k l) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring
        _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
    have hm1 : ∑ k, ∑ l, C.cov20 C.Fup_c q i k l * C.h2Mat q k l =
        ∑ k, ∑ l, ∑ r, ∑ s, C.Fhess_c q k l r s * C.cov02 C.hMat q i r s * C.h2Mat q k l := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [C.cov20_Fup hq i k l, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_mul _ _ _
    have hm2 : ∑ k, ∑ l, C.Fup_c q k l * C.cov02 C.h2Mat q i k l =
        2 * ∑ k, ∑ l, ∑ s, C.Fup_c q k l * C.hMix q s l * C.cov02 C.hMat q i k s := by
      simp_rw [hcov_h2, mul_add, Finset.sum_add_distrib]
      have ha : ∑ k, ∑ l, C.Fup_c q k l * ∑ s, C.hMix q s l * C.cov02 C.hMat q i k s =
          ∑ k, ∑ l, ∑ s, C.Fup_c q k l * C.hMix q s l * C.cov02 C.hMat q i k s := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      have hb : ∑ k, ∑ l, C.Fup_c q k l * ∑ r, C.hMix q r k * C.cov02 C.hMat q i r l =
          ∑ k, ∑ l, ∑ s, C.Fup_c q k l * C.hMix q s l * C.cov02 C.hMat q i k s := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by
          rw [hFs l k, C.cov02_hMat_symm_23 hq i s k]; ring
      rw [ha, hb]; ring
    simp only [hpd_F, hpd_h2, sub_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hc1, hc2, hm1, hm2]; ring
  -- Now differentiate `hev_dt` in `pd i` and add `lemma_4`!
  have hcov_dt : C.cov1 (pt C.Fval) q i =
      C.cov1 (C.box C.Fval) q i +
      C.cov1 (fun p => ∑ k, ∑ l, C.Fup_c p k l * C.h2Mat p k l) q i * C.Fval q +
      (∑ k, ∑ l, C.Fup_c q k l * C.h2Mat q k l) * C.cov1 C.Fval q i +
      c * C.cov1 C.trF q i * C.Fval q + c * C.trF q * C.cov1 C.Fval q i := by
    unfold cov1
    rw [pd_congr hev_dt,
      pd_add (((C.contDiffAt_box hq (C.contDiffAt_Fval hq)).add (hF2_sm.mul (C.contDiffAt_Fval hq))).differentiableAt (by simp))
        (((contDiffAt_const.mul (C.contDiffAt_trF hq)).mul (C.contDiffAt_Fval hq)).differentiableAt (by simp)),
      pd_add ((C.contDiffAt_box hq (C.contDiffAt_Fval hq)).differentiableAt (by simp))
        ((hF2_sm.mul (C.contDiffAt_Fval hq)).differentiableAt (by simp)),
      pd_mul (hF2_sm.differentiableAt (by simp)) ((C.contDiffAt_Fval hq).differentiableAt (by simp)),
      pd_mul ((contDiffAt_const.mul (C.contDiffAt_trF hq)).differentiableAt (by simp))
        ((C.contDiffAt_Fval hq).differentiableAt (by simp)),
      pd_const_mul c ((C.contDiffAt_trF hq).differentiableAt (by simp))]
    ring
  rw [hcomm_pt, hcov_dt]
  have h4 := C.lemma_4 hq (C.contDiffAt_Fval hq) i
  -- Rewrite the `hMix s l = ∑ r, b^{rs} (h²)_{rl}` term:
  have hb_term : (∑ k, ∑ l, ∑ s, C.Fup_c q k l * C.hMix q s l * C.cov02 C.hMat q i k s) * C.Fval q =
      ∑ k, ∑ l, ∑ r, ∑ s, C.Fup_c q k l * C.bMat q r s * C.Fval q * C.h2Mat q r l * C.cov02 C.hMat q i k s := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    have h1 : ∀ s, C.Fup_c q k l * C.hMix q s l * C.cov02 C.hMat q i k s * C.Fval q =
        ∑ r, C.Fup_c q k l * C.bMat q r s * C.Fval q * C.h2Mat q r l * C.cov02 C.hMat q i k s := fun s => by
      rw [← C.bMat_mul_h2Mat hq s l, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [h1]; exact Finset.sum_comm
  -- Combine `F^{kl,rs} ∇_i h_{rs} (∇²_{kl} F + F (h²)_{kl}) = F^{kl,rs} ∇_i h_{rs} α_{kl}`:
  have hα_comb : (∑ k, ∑ l, ∑ r, ∑ s, C.Fhess_c q k l r s * C.cov02 C.hMat q i r s * C.cov2 C.Fval q k l) +
      (∑ k, ∑ l, ∑ r, ∑ s, C.Fhess_c q k l r s * C.cov02 C.hMat q i r s * C.h2Mat q k l) * C.Fval q =
      ∑ k, ∑ l, ∑ r, ∑ s, C.Fhess_c q k l r s * C.cov02 C.hMat q i r s * C.αMat q k l := by
    unfold αMat; simp only [Matrix.of_apply]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => by ring
  -- Reindex the `c F^{kl} g_{li} ∇_k F` and `F^{kl}(h_k^m h_{li} - h_{kl} h_i^m) ∇_m F` terms:
  have hcurv_re : ∑ k, ∑ l, ∑ m,
      C.Fup_c q k l * (C.hMix q m k * C.hMat q l i - C.hMat q k l * C.hMix q m i) * C.cov1 C.Fval q m =
      ∑ m, ((∑ k, ∑ l, C.Fup_c q k l * C.hMix q m l * C.hMat q k i) -
        (∑ k, ∑ l, C.Fup_c q k l * C.hMat q k l) * C.hMix q m i) * C.cov1 C.Fval q m := by
    calc ∑ k, ∑ l, ∑ m, C.Fup_c q k l * (C.hMix q m k * C.hMat q l i - C.hMat q k l * C.hMix q m i) * C.cov1 C.Fval q m
        = ∑ m, ∑ k, ∑ l, (C.Fup_c q k l * C.hMix q m k * C.hMat q l i -
            C.Fup_c q k l * C.hMat q k l * C.hMix q m i) * C.cov1 C.Fval q m := by
          calc ∑ k, ∑ l, ∑ m, _ = ∑ k, ∑ m, ∑ l, _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
            _ = ∑ m, ∑ k, ∑ l, _ := Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ =>
                Finset.sum_congr rfl fun l _ => by ring
      _ = _ := Finset.sum_congr rfl fun m _ => by
          have hsub : ∑ k, ∑ l, (C.Fup_c q k l * C.hMix q m k * C.hMat q l i -
                C.Fup_c q k l * C.hMat q k l * C.hMix q m i) * C.cov1 C.Fval q m =
              (∑ k, ∑ l, C.Fup_c q k l * C.hMix q m k * C.hMat q l i * C.cov1 C.Fval q m) -
              (∑ k, ∑ l, C.Fup_c q k l * C.hMat q k l * C.hMix q m i * C.cov1 C.Fval q m) := by
            simp only [sub_mul, Finset.sum_sub_distrib]
          have hfirst : ∑ k, ∑ l, C.Fup_c q k l * C.hMix q m k * C.hMat q l i * C.cov1 C.Fval q m =
              (∑ k, ∑ l, C.Fup_c q k l * C.hMix q m l * C.hMat q k i) * C.cov1 C.Fval q m := by
            rw [Finset.sum_comm, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => by rw [hFs l k]
          have hsecond : ∑ k, ∑ l, C.Fup_c q k l * C.hMat q k l * C.hMix q m i * C.cov1 C.Fval q m =
              (∑ k, ∑ l, C.Fup_c q k l * C.hMat q k l) * C.hMix q m i * C.cov1 C.Fval q m := by
            rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
          rw [hsub, hfirst, hsecond, sub_mul]
  have hg_re : ∑ k, ∑ l, C.Fup_c q k l * C.gMat q l i * C.cov1 C.Fval q k =
      ∑ k, ∑ l, C.Fup_c q k l * C.gMat q k i * C.cov1 C.Fval q l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hFs l k]
  rw [hg_re] at h4
  have hc_comm : c * C.cov1 C.trF q i * C.Fval q = c * (C.Fval q * C.cov1 C.trF q i) := by ring
  rw [hcov_Fh2, add_mul, mul_assoc (2 : ℝ), mul_add c]
  linarith [h4, hb_term, hα_comb, hcurv_re, hc_comm]

/-! ### Lemma 7: Evolution of `β` (pp. 1058–1059, Eqs. (3.4)–(3.5)) -/

/-- **Lemma 7** (§3, pp. 1058–1059, Eqs. (3.4)–(3.5)):
`(∂_t - □) β = (F^{ij}(h²)_{ij} + c tr(Ḟ)) β + (F - F^{ij} h_{ij}) |∇F|² + F^{ij,kl} α_{ij} α_{kl} + 2 F^{ij} h_i^k ∇_k F ∇_j F + 2 b^{il} F^{jk} (2 ∇²_{ij} F · F (h²)_{kl} + F (h²)_{ij} · F (h²)_{kl}) + c R_β`. -/
theorem lemma_7 {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) :
    pt C.βVal q - C.box C.βVal q =
      ((∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.h2Mat q i j) + c * C.trF q) * C.βVal q +
      (C.Fval q - ∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.hMat q i j) * C.gradFSq q +
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        C.Fhess_c q i j k l * C.αMat q i j * C.αMat q k l) +
      2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        C.Fup_c q i j * C.hMix q k i * C.cov1 C.Fval q k * C.cov1 C.Fval q j) +
      2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        C.bMat q i l * C.Fup_c q j k *
          (2 * C.cov2 C.Fval q i j * (C.Fval q * C.h2Mat q k l) +
           (C.Fval q * C.h2Mat q i j) * (C.Fval q * C.h2Mat q k l))) +
      c * C.R_β q := by
  have hFs : ∀ a b, C.Fup_c q a b = C.Fup_c q b a := fun a b => by
    have := congrFun (congrFun (C.Fup_c_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have hhs : ∀ a b, C.hMat q a b = C.hMat q b a := fun a b => by
    have := congrFun (congrFun (C.hMat_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have h2s : ∀ a b, C.h2Mat q a b = C.h2Mat q b a := fun a b => by
    have := congrFun (congrFun (C.h2Mat_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have hbs : ∀ a b, C.bMat q a b = C.bMat q b a := fun a b => by
    have := congrFun (congrFun (C.bMat_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have hcov2_sym : ∀ a b, C.cov2 C.Fval q a b = C.cov2 C.Fval q b a := fun a b =>
    C.cov2_symm ((C.contDiffAt_Fval hq).of_le (by simp)) a b
  let Fh2 : (Fin n → ℝ) × ℝ → ℝ := fun p => ∑ i, ∑ j, C.Fup_c p i j * C.h2Mat p i j
  have hFh2_sm : ContDiffAt ℝ ∞ Fh2 q :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (C.contDiffAt_Fup_entry hq i j).mul (C.contDiffAt_h2Mat_entry hq i j)
  have hβ_fun : C.βVal = fun p => C.box C.Fval p + C.Fval p * Fh2 p := funext fun p => C.βVal_eq
  -- Split `(∂_t - □) β = (∂_t □F - □ □F - □(F Fh2)) + ∂_t (F Fh2)`:
  have hsplit_β : pt C.βVal q - C.box C.βVal q =
      (pt (C.box C.Fval) q - C.box (C.box C.Fval) q - C.box (fun p => C.Fval p * Fh2 p) q) +
      pt (fun p => C.Fval p * Fh2 p) q := by
    rw [hβ_fun,
      pt_add ((C.contDiffAt_box hq (C.contDiffAt_Fval hq)).differentiableAt (by simp))
        (((C.contDiffAt_Fval hq).mul hFh2_sm).differentiableAt (by simp)),
      C.box_add (C.contDiffAt_box hq (C.contDiffAt_Fval hq)) ((C.contDiffAt_Fval hq).mul hFh2_sm)]
    ring
  -- Eq. (3.4): `∂_t □F - □ □F - □(F Fh2) = c □(F trF) + [∂_t, □] F`!
  have heq_3_4 : pt (C.box C.Fval) q - C.box (C.box C.Fval) q - C.box (fun p => C.Fval p * Fh2 p) q =
      c * (C.trF q * C.box C.Fval q + C.Fval q * C.box C.trF q +
        2 * ∑ k, ∑ l, C.Fup_c q k l * C.cov1 C.trF q k * C.cov1 C.Fval q l) +
      (pt (C.box C.Fval) q - C.box (pt C.Fval) q) := by
    have hev_dt : pt C.Fval =ᶠ[𝓝 q]
        fun p => (C.box C.Fval p + C.Fval p * Fh2 p) + c * (C.trF p * C.Fval p) := by
      filter_upwards [C.isOpen_Ω.mem_nhds hq] with p hp
      dsimp only [Fh2]; rw [C.lemma_2_9 hp]; ring
    have hbox_dt : C.box (pt C.Fval) q =
        C.box (C.box C.Fval) q + C.box (fun p => C.Fval p * Fh2 p) q +
        c * (C.trF q * C.box C.Fval q + C.Fval q * C.box C.trF q +
          2 * ∑ k, ∑ l, C.Fup_c q k l * C.cov1 C.trF q k * C.cov1 C.Fval q l) := by
      have hcongr : C.box (pt C.Fval) q =
          C.box (fun p => (C.box C.Fval p + C.Fval p * Fh2 p) + c * (C.trF p * C.Fval p)) q := by
        let g : (Fin n → ℝ) × ℝ → ℝ :=
          fun p => (C.box C.Fval p + C.Fval p * Fh2 p) + c * (C.trF p * C.Fval p)
        change C.box (pt C.Fval) q = C.box g q
        unfold box cov2 covCov cov1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hpd1 : ∀ m, pd m (pt C.Fval) =ᶠ[𝓝 q] pd m g := fun m => by
          filter_upwards [hev_dt.eventuallyEq_nhds] with p hp; exact pd_congr hp
        rw [pd_congr (hpd1 j)]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun m _ => by rw [pd_congr hev_dt]
      rw [hcongr,
        C.box_add ((C.contDiffAt_box hq (C.contDiffAt_Fval hq)).add ((C.contDiffAt_Fval hq).mul hFh2_sm))
          (contDiffAt_const.mul ((C.contDiffAt_trF hq).mul (C.contDiffAt_Fval hq))),
        C.box_add (C.contDiffAt_box hq (C.contDiffAt_Fval hq)) ((C.contDiffAt_Fval hq).mul hFh2_sm),
        C.box_const_mul c ((C.contDiffAt_trF hq).mul (C.contDiffAt_Fval hq)),
        C.box_mul hq (C.contDiffAt_trF hq) (C.contDiffAt_Fval hq)]
    linarith
  -- Compute `∂_t (Fh2)` using `eq_3_2` and `lemma_2_8`!
  have hpt_Fh2 : pt Fh2 q =
      (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.h2Mat q i j * (C.αMat q k l + c * C.Fval q * C.gMat q k l)) +
      2 * C.Fval q * (∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * C.h2Mat q i j * C.h2Mat q k l) +
      2 * (∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * C.cov2 C.Fval q i j * C.h2Mat q k l) +
      2 * c * C.Fval q * (∑ i, ∑ j, C.Fup_c q i j * C.hMat q i j) := by
    dsimp only [Fh2]
    rw [pt_sum _ fun i _ => DifferentiableAt.fun_sum fun j _ =>
      ((C.contDiffAt_Fup_entry hq i j).mul (C.contDiffAt_h2Mat_entry hq i j)).differentiableAt (by simp)]
    have ht : ∀ i, pt (fun p => ∑ j, C.Fup_c p i j * C.h2Mat p i j) q =
        ∑ j, (C.h2Mat q i j * pt (fun p => C.Fup_c p i j) q +
          C.Fup_c q i j * pt (fun p => C.h2Mat p i j) q) := fun i => by
      rw [pt_sum _ fun j _ =>
        ((C.contDiffAt_Fup_entry hq i j).mul (C.contDiffAt_h2Mat_entry hq i j)).differentiableAt (by simp)]
      refine Finset.sum_congr rfl fun j _ => by
        rw [pt_mul ((C.contDiffAt_Fup_entry hq i j).differentiableAt (by simp))
          ((C.contDiffAt_h2Mat_entry hq i j).differentiableAt (by simp))]; ring
    simp_rw [ht, Finset.sum_add_distrib]
    have h1 := C.eq_3_2 hq (C.h2Mat q)
    -- Rewrite `∑ i j k, (h²)_{ij} F^{jk} h_k^i` via `h_k^i = b^{il} (h²)_{lk}`:
    have h1_b : ∑ i, ∑ j, ∑ k, C.h2Mat q i j * C.Fup_c q j k * C.hMix q i k =
        ∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * C.h2Mat q i j * C.h2Mat q k l := by
      have hsub : ∀ i j k, C.h2Mat q i j * C.Fup_c q j k * C.hMix q i k =
          ∑ l, C.bMat q i l * C.Fup_c q j k * C.h2Mat q i j * C.h2Mat q k l := fun i j k => by
        rw [← C.bMat_mul_h2Mat hq i k, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by rw [hbs l i, h2s l k]; ring
      simp_rw [hsub]
    -- Rewrite `∑ i j, F^{ij} ∂_t (h²)_{ij}` via `lemma_2_8` and `h_j^k = b^{kl} (h²)_{lj}`:
    have h2_part : ∑ i, ∑ j, C.Fup_c q i j * pt (fun p => C.h2Mat p i j) q =
        2 * (∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * C.cov2 C.Fval q i j * C.h2Mat q k l) +
        2 * c * C.Fval q * (∑ i, ∑ j, C.Fup_c q i j * C.hMat q i j) := by
      simp_rw [C.lemma_2_8 hq, mul_add, Finset.sum_add_distrib]
      have ha : ∑ i, ∑ j, C.Fup_c q i j * ∑ k, C.hMix q k j * C.cov2 C.Fval q i k =
          ∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * C.cov2 C.Fval q i j * C.h2Mat q k l := by
        calc ∑ i, ∑ j, C.Fup_c q i j * ∑ k, C.hMix q k j * C.cov2 C.Fval q i k
            = ∑ i, ∑ j, ∑ k, ∑ l, C.Fup_c q i j * (C.bMat q l k * C.h2Mat q l j) * C.cov2 C.Fval q i k := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
              rw [← C.bMat_mul_h2Mat hq k j, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
          _ = ∑ k, ∑ i, ∑ j, ∑ l, C.bMat q k l * C.Fup_c q i j * C.cov2 C.Fval q k i * C.h2Mat q j l := by
              calc ∑ i, ∑ j, ∑ k, ∑ l, _ = ∑ i, ∑ k, ∑ j, ∑ l, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
                _ = ∑ k, ∑ i, ∑ j, ∑ l, _ := Finset.sum_comm
                _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
                    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by
                      rw [hbs l k, hcov2_sym i k, h2s l j]; ring
          _ = _ := rfl
      have hb : ∑ i, ∑ j, C.Fup_c q i j * ∑ k, C.hMix q k i * C.cov2 C.Fval q j k =
          ∑ i, ∑ j, C.Fup_c q i j * ∑ k, C.hMix q k j * C.cov2 C.Fval q i k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hFs j i]
      have hc : ∑ i, ∑ j, C.Fup_c q i j * (2 * c * C.Fval q * C.hMat q i j) =
          2 * c * C.Fval q * ∑ i, ∑ j, C.Fup_c q i j * C.hMat q i j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hb, ha, hc]; ring
    have h1_hess : ∑ i, ∑ j, ∑ k, ∑ l,
        C.h2Mat q i j * C.Fhess_c q i j k l * (C.αMat q k l + c * C.Fval q * C.gMat q k l) =
        ∑ i, ∑ j, ∑ k, ∑ l,
          C.Fhess_c q i j k l * C.h2Mat q i j * (C.αMat q k l + c * C.Fval q * C.gMat q k l) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [h1, h1_b, h1_hess, h2_part]; ring
  -- Eq. (3.5): `∂_t (F Fh2) = (β + c F trF) Fh2 + F ∂_t Fh2`:
  have heq_3_5 : pt (fun p => C.Fval p * Fh2 p) q =
      (C.βVal q + c * C.Fval q * C.trF q) * Fh2 q + C.Fval q * pt Fh2 q := by
    rw [pt_mul ((C.contDiffAt_Fval hq).differentiableAt (by simp)) (hFh2_sm.differentiableAt (by simp)),
      C.lemma_2_9_β hq]
  -- Match the cross term `2 F^{ij} h_i^k F ∇²_{kj} F = 2 b^{il} F^{jk} (∇²_{ij} F) (F (h²)_{kl})` from Lemma 5!
  have h5_cross : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      C.Fup_c q i j * C.hMix q k i * (C.Fval q * C.cov2 C.Fval q k j + C.cov1 C.Fval q k * C.cov1 C.Fval q j) =
      (∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * C.cov2 C.Fval q i j * (C.Fval q * C.h2Mat q k l)) +
      (∑ i, ∑ j, ∑ k, C.Fup_c q i j * C.hMix q k i * C.cov1 C.Fval q k * C.cov1 C.Fval q j) := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · calc ∑ i, ∑ j, ∑ k, C.Fup_c q i j * C.hMix q k i * (C.Fval q * C.cov2 C.Fval q k j)
          = ∑ i, ∑ j, ∑ k, ∑ l, C.Fup_c q i j * (C.bMat q l k * C.h2Mat q l i) * (C.Fval q * C.cov2 C.Fval q k j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            rw [← C.bMat_mul_h2Mat hq k i, Finset.mul_sum, Finset.sum_mul]
        _ = ∑ k, ∑ j, ∑ i, ∑ l, C.bMat q k l * C.Fup_c q j i * C.cov2 C.Fval q k j * (C.Fval q * C.h2Mat q i l) := by
            calc ∑ i, ∑ j, ∑ k, ∑ l, _ = ∑ i, ∑ k, ∑ j, ∑ l, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ k, ∑ i, ∑ j, ∑ l, _ := Finset.sum_comm
              _ = ∑ k, ∑ j, ∑ i, ∑ l, _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
                  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by
                    rw [hbs l k, hFs i j, h2s l i]; ring
        _ = _ := rfl
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
  -- Combine `F^{ij,kl} (∇²_{ij} F + F (h²)_{ij}) (α_{kl} + c F g_{kl}) = F^{ij,kl} α_{ij} α_{kl} + c F F^{ij,kl} g_{kl} α_{ij}`:
  have hhess_comb : (∑ i, ∑ j, ∑ k, ∑ l,
        C.Fhess_c q i j k l * C.cov2 C.Fval q i j * (C.αMat q k l + c * C.Fval q * C.gMat q k l)) +
      C.Fval q * (∑ i, ∑ j, ∑ k, ∑ l,
        C.Fhess_c q i j k l * C.h2Mat q i j * (C.αMat q k l + c * C.Fval q * C.gMat q k l)) =
      (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.αMat q i j * C.αMat q k l) +
      c * (C.Fval q * ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.gMat q k l * C.αMat q i j) := by
    have hlhs : (∑ i, ∑ j, ∑ k, ∑ l,
          C.Fhess_c q i j k l * C.cov2 C.Fval q i j * (C.αMat q k l + c * C.Fval q * C.gMat q k l)) +
        C.Fval q * (∑ i, ∑ j, ∑ k, ∑ l,
          C.Fhess_c q i j k l * C.h2Mat q i j * (C.αMat q k l + c * C.Fval q * C.gMat q k l)) =
        ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.αMat q i j * (C.αMat q k l + c * C.Fval q * C.gMat q k l) := by
      unfold αMat; simp only [Matrix.of_apply]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hlhs]
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
  -- Combine the `2 b^{il} F^{jk}` terms:
  have hb_comb : 2 * (∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * C.cov2 C.Fval q i j * (C.Fval q * C.h2Mat q k l)) +
      C.Fval q * (2 * C.Fval q * (∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * C.h2Mat q i j * C.h2Mat q k l) +
        2 * (∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * C.cov2 C.Fval q i j * C.h2Mat q k l)) =
      2 * (∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k *
        (2 * C.cov2 C.Fval q i j * (C.Fval q * C.h2Mat q k l) +
         (C.Fval q * C.h2Mat q i j) * (C.Fval q * C.h2Mat q k l))) := by
    have h1 : C.Fval q * (2 * C.Fval q * ∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * C.h2Mat q i j * C.h2Mat q k l) =
        2 * ∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * ((C.Fval q * C.h2Mat q i j) * (C.Fval q * C.h2Mat q k l)) := by
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    have h2 : C.Fval q * (2 * ∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * C.cov2 C.Fval q i j * C.h2Mat q k l) =
        2 * ∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * C.cov2 C.Fval q i j * (C.Fval q * C.h2Mat q k l) := by
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    rw [mul_add, h1, h2]
    simp only [mul_add, Finset.sum_add_distrib]
    have h3 : ∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * (2 * C.cov2 C.Fval q i j * (C.Fval q * C.h2Mat q k l)) =
        2 * ∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * C.cov2 C.Fval q i j * (C.Fval q * C.h2Mat q k l) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    rw [h3]; ring
  have hβ_id : C.box C.Fval q + C.Fval q * Fh2 q = C.βVal q := C.βVal_eq.symm
  rw [hsplit_β, heq_3_4, heq_3_5, C.lemma_5 hq, h5_cross, hpt_Fh2]
  unfold R_β
  dsimp only [Fh2] at hβ_id ⊢
  have hβ_c : c * (C.trF q * C.box C.Fval q) + (c * C.Fval q * C.trF q) * (∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) =
      (c * C.trF q) * C.βVal q := by
    rw [← hβ_id]; ring
  have hF2_c : C.Fval q * (2 * c * C.Fval q * ∑ i, ∑ j, C.Fup_c q i j * C.hMat q i j) =
      c * (2 * C.Fval q ^ 2 * ∑ i, ∑ j, C.Fup_c q i j * C.hMat q i j) := by ring
  have hdist_l1 : c * (C.trF q * C.box C.Fval q + C.Fval q * C.box C.trF q +
        2 * ∑ k, ∑ l, C.Fup_c q k l * C.cov1 C.trF q k * C.cov1 C.Fval q l) =
      c * (C.trF q * C.box C.Fval q) + c * (C.Fval q * C.box C.trF q) +
      c * (2 * ∑ k, ∑ l, C.Fup_c q k l * C.cov1 C.trF q k * C.cov1 C.Fval q l) := by ring
  have hdist_l2 : C.Fval q *
        ((∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.h2Mat q i j * (C.αMat q k l + c * C.Fval q * C.gMat q k l)) +
          2 * C.Fval q * (∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * C.h2Mat q i j * C.h2Mat q k l) +
          2 * (∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * C.cov2 C.Fval q i j * C.h2Mat q k l) +
          2 * c * C.Fval q * (∑ i, ∑ j, C.Fup_c q i j * C.hMat q i j)) =
      C.Fval q * (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.h2Mat q i j * (C.αMat q k l + c * C.Fval q * C.gMat q k l)) +
      C.Fval q * (2 * C.Fval q * (∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * C.h2Mat q i j * C.h2Mat q k l) +
        2 * (∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * C.cov2 C.Fval q i j * C.h2Mat q k l)) +
      C.Fval q * (2 * c * C.Fval q * (∑ i, ∑ j, C.Fup_c q i j * C.hMat q i j)) := by ring
  have hdist_l3 : (C.βVal q + c * C.Fval q * C.trF q) * (∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) =
      (∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) * C.βVal q +
      (c * C.Fval q * C.trF q) * (∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) := by ring
  have hdist_r1 : ((∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) + c * C.trF q) * C.βVal q =
      (∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) * C.βVal q + (c * C.trF q) * C.βVal q := by ring
  have hdist_r2 : c * (C.Fval q * C.box C.trF q +
        2 * ∑ k, ∑ l, C.Fup_c q k l * C.cov1 C.trF q k * C.cov1 C.Fval q l +
        C.Fval q * ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.gMat q k l * C.αMat q i j +
        2 * C.Fval q ^ 2 * ∑ i, ∑ j, C.Fup_c q i j * C.hMat q i j) =
      c * (C.Fval q * C.box C.trF q) +
      c * (2 * ∑ k, ∑ l, C.Fup_c q k l * C.cov1 C.trF q k * C.cov1 C.Fval q l) +
      c * (C.Fval q * ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.gMat q k l * C.αMat q i j) +
      c * (2 * C.Fval q ^ 2 * ∑ i, ∑ j, C.Fup_c q i j * C.hMat q i j) := by ring
  linarith [hhess_comb, hb_comb, hβ_c, hF2_c, hdist_l1, hdist_l2, hdist_l3, hdist_r1, hdist_r2]

/-! ### Lemma 8: Evolution of `θ` (pp. 1060–1061, Eqs. (3.6)–(3.8)) -/

/-- Helper for Lemma 8: covariant gradient of `θ = b^{ij} ∇_i F ∇_j F`. -/
lemma cov1_θVal {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (k : Fin n) :
    C.cov1 C.θVal q k =
      (∑ i, ∑ j, C.cov20 C.bMat q k i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) +
      2 * (∑ i, ∑ j, C.bMat q i j * C.cov2 C.Fval q k i * C.cov1 C.Fval q j) := by
  have hbp : ∀ a b, C.bMat q a b = C.bMat q b a := fun a b => by
    have := congrFun (congrFun (C.bMat_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  conv_lhs => unfold cov1 θVal
  rw [pd_sum _ fun i _ => DifferentiableAt.fun_sum fun j _ =>
    (((C.contDiffAt_bMat_entry hq i j).mul (C.contDiffAt_cov1 (C.contDiffAt_Fval hq) i)).mul
      (C.contDiffAt_cov1 (C.contDiffAt_Fval hq) j)).differentiableAt (by simp)]
  have ht : ∀ i, pd k (fun r => ∑ j, C.bMat r i j * C.cov1 C.Fval r i * C.cov1 C.Fval r j) q =
      ∑ j, (pd k (fun r => C.bMat r i j) q * C.cov1 C.Fval q i * C.cov1 C.Fval q j +
        C.bMat q i j * pd k (fun r => C.cov1 C.Fval r i) q * C.cov1 C.Fval q j +
        C.bMat q i j * C.cov1 C.Fval q i * pd k (fun r => C.cov1 C.Fval r j) q) := fun i => by
    rw [pd_sum _ fun j _ =>
      (((C.contDiffAt_bMat_entry hq i j).mul (C.contDiffAt_cov1 (C.contDiffAt_Fval hq) i)).mul
        (C.contDiffAt_cov1 (C.contDiffAt_Fval hq) j)).differentiableAt (by simp)]
    refine Finset.sum_congr rfl fun j _ => by
      rw [pd_mul (((C.contDiffAt_bMat_entry hq i j).mul (C.contDiffAt_cov1 (C.contDiffAt_Fval hq) i)).differentiableAt (by simp))
          ((C.contDiffAt_cov1 (C.contDiffAt_Fval hq) j).differentiableAt (by simp)),
        pd_mul ((C.contDiffAt_bMat_entry hq i j).differentiableAt (by simp))
          ((C.contDiffAt_cov1 (C.contDiffAt_Fval hq) i).differentiableAt (by simp))]
      ring
  simp_rw [ht, Finset.sum_add_distrib]
  have hpd_b : ∀ i j, pd k (fun r => C.bMat r i j) q =
      C.cov20 C.bMat q k i j - (∑ m, C.Γ q i k m * C.bMat q m j) -
        ∑ m, C.Γ q j k m * C.bMat q i m := fun i j => by unfold cov20; ring
  have hpd_df : ∀ a, pd k (fun r => C.cov1 C.Fval r a) q =
      C.cov2 C.Fval q k a + ∑ m, C.Γ q m k a * C.cov1 C.Fval q m := fun a => by
    unfold cov2 covCov cov1; ring
  have hc1 : ∑ i, ∑ j, (∑ m, C.Γ q i k m * C.bMat q m j) * C.cov1 C.Fval q i * C.cov1 C.Fval q j =
      ∑ i, ∑ j, C.bMat q i j * (∑ m, C.Γ q m k i * C.cov1 C.Fval q m) * C.cov1 C.Fval q j := by
    calc ∑ i, ∑ j, (∑ m, C.Γ q i k m * C.bMat q m j) * C.cov1 C.Fval q i * C.cov1 C.Fval q j
        = ∑ i, ∑ j, ∑ m, C.Γ q i k m * C.bMat q m j * C.cov1 C.Fval q i * C.cov1 C.Fval q j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ m, ∑ j, ∑ i, C.bMat q m j * (C.Γ q i k m * C.cov1 C.Fval q i) * C.cov1 C.Fval q j := by
          calc ∑ i, ∑ j, ∑ m, _ = ∑ i, ∑ m, ∑ j, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ m, ∑ i, ∑ j, _ := Finset.sum_comm
            _ = ∑ m, ∑ j, ∑ i, _ := Finset.sum_congr rfl fun m _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun i _ => by ring
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum, Finset.sum_mul]
  have hc2 : ∑ i, ∑ j, (∑ m, C.Γ q j k m * C.bMat q i m) * C.cov1 C.Fval q i * C.cov1 C.Fval q j =
      ∑ i, ∑ j, C.bMat q i j * C.cov1 C.Fval q i * ∑ m, C.Γ q m k j * C.cov1 C.Fval q m := by
    calc ∑ i, ∑ j, (∑ m, C.Γ q j k m * C.bMat q i m) * C.cov1 C.Fval q i * C.cov1 C.Fval q j
        = ∑ i, ∑ j, ∑ m, C.Γ q j k m * C.bMat q i m * C.cov1 C.Fval q i * C.cov1 C.Fval q j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ i, ∑ m, ∑ j, C.bMat q i m * C.cov1 C.Fval q i * (C.Γ q j k m * C.cov1 C.Fval q j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  have hsym_term : ∑ i, ∑ j, C.bMat q i j * C.cov1 C.Fval q i * C.cov2 C.Fval q k j =
      ∑ i, ∑ j, C.bMat q i j * C.cov2 C.Fval q k i * C.cov1 C.Fval q j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hbp j i]; ring
  simp only [hpd_b, hpd_df, sub_mul, add_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hc1, hc2, hsym_term]; ring

/-- Helper for Lemma 8: second covariant derivative `∇²_{lk} θ`. -/
lemma cov2_θVal {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (l k : Fin n) :
    C.cov2 C.θVal q l k =
      (∑ i, ∑ j, C.cov2_20 C.bMat q l k i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) +
      2 * (∑ i, ∑ j, C.cov20 C.bMat q k i j * C.cov2 C.Fval q l i * C.cov1 C.Fval q j) +
      2 * (∑ i, ∑ j, C.cov20 C.bMat q l i j * C.cov2 C.Fval q k i * C.cov1 C.Fval q j) +
      2 * (∑ i, ∑ j, C.bMat q i j * C.cov2Cov (C.cov1 C.Fval) q l k i * C.cov1 C.Fval q j) +
      2 * (∑ i, ∑ j, C.bMat q i j * C.cov2 C.Fval q k i * C.cov2 C.Fval q l j) := by
  have hev : (fun p => C.cov1 C.θVal p k) =ᶠ[𝓝 q]
      fun p => (∑ i, ∑ j, C.cov20 C.bMat p k i j * C.cov1 C.Fval p i * C.cov1 C.Fval p j) +
        2 * (∑ i, ∑ j, C.bMat p i j * C.cov2 C.Fval p k i * C.cov1 C.Fval p j) := by
    filter_upwards [C.isOpen_Ω.mem_nhds hq] with p hp; exact C.cov1_θVal hp k
  have hcb_sm : ∀ a b d, ContDiffAt ℝ ∞ (fun p => C.cov20 C.bMat p a b d) q := fun a b d => by
    unfold cov20
    exact ((contDiffAt_pd (C.contDiffAt_bMat_entry hq b d)).add
      (ContDiffAt.sum fun m _ => (C.contDiffAt_Γ hq b a m).mul (C.contDiffAt_bMat_entry hq m d))).add
      (ContDiffAt.sum fun m _ => (C.contDiffAt_Γ hq d a m).mul (C.contDiffAt_bMat_entry hq b m))
  have hS1_diff : DifferentiableAt ℝ (fun p => ∑ i, ∑ j, C.cov20 C.bMat p k i j * C.cov1 C.Fval p i * C.cov1 C.Fval p j) q :=
    DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
      (((hcb_sm k i j).mul (C.contDiffAt_cov1 (C.contDiffAt_Fval hq) i)).mul
        (C.contDiffAt_cov1 (C.contDiffAt_Fval hq) j)).differentiableAt (by simp)
  have hS2_diff : DifferentiableAt ℝ (fun p => ∑ i, ∑ j, C.bMat p i j * C.cov2 C.Fval p k i * C.cov1 C.Fval p j) q :=
    DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
      (((C.contDiffAt_bMat_entry hq i j).mul (C.contDiffAt_cov2 hq (C.contDiffAt_Fval hq) k i)).mul
        (C.contDiffAt_cov1 (C.contDiffAt_Fval hq) j)).differentiableAt (by simp)
  conv_lhs => unfold cov2 covCov
  rw [pd_congr hev, pd_add hS1_diff (hS2_diff.const_mul 2), pd_const_mul 2 hS2_diff]
  simp_rw [C.cov1_θVal hq]
  have hd1 : pd l (fun p => ∑ i, ∑ j, C.cov20 C.bMat p k i j * C.cov1 C.Fval p i * C.cov1 C.Fval p j) q =
      ∑ i, ∑ j, (pd l (fun p => C.cov20 C.bMat p k i j) q * C.cov1 C.Fval q i * C.cov1 C.Fval q j +
        C.cov20 C.bMat q k i j * pd l (fun p => C.cov1 C.Fval p i) q * C.cov1 C.Fval q j +
        C.cov20 C.bMat q k i j * C.cov1 C.Fval q i * pd l (fun p => C.cov1 C.Fval p j) q) := by
    rw [pd_sum _ fun i _ => DifferentiableAt.fun_sum fun j _ =>
      (((hcb_sm k i j).mul (C.contDiffAt_cov1 (C.contDiffAt_Fval hq) i)).mul
        (C.contDiffAt_cov1 (C.contDiffAt_Fval hq) j)).differentiableAt (by simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pd_sum _ fun j _ =>
      (((hcb_sm k i j).mul (C.contDiffAt_cov1 (C.contDiffAt_Fval hq) i)).mul
        (C.contDiffAt_cov1 (C.contDiffAt_Fval hq) j)).differentiableAt (by simp)]
    refine Finset.sum_congr rfl fun j _ => by
      rw [pd_mul (((hcb_sm k i j).mul (C.contDiffAt_cov1 (C.contDiffAt_Fval hq) i)).differentiableAt (by simp))
          ((C.contDiffAt_cov1 (C.contDiffAt_Fval hq) j).differentiableAt (by simp)),
        pd_mul ((hcb_sm k i j).differentiableAt (by simp))
          ((C.contDiffAt_cov1 (C.contDiffAt_Fval hq) i).differentiableAt (by simp))]
      ring
  have hd2 : pd l (fun p => ∑ i, ∑ j, C.bMat p i j * C.cov2 C.Fval p k i * C.cov1 C.Fval p j) q =
      ∑ i, ∑ j, (pd l (fun p => C.bMat p i j) q * C.cov2 C.Fval q k i * C.cov1 C.Fval q j +
        C.bMat q i j * pd l (fun p => C.cov2 C.Fval p k i) q * C.cov1 C.Fval q j +
        C.bMat q i j * C.cov2 C.Fval q k i * pd l (fun p => C.cov1 C.Fval p j) q) := by
    rw [pd_sum _ fun i _ => DifferentiableAt.fun_sum fun j _ =>
      (((C.contDiffAt_bMat_entry hq i j).mul (C.contDiffAt_cov2 hq (C.contDiffAt_Fval hq) k i)).mul
        (C.contDiffAt_cov1 (C.contDiffAt_Fval hq) j)).differentiableAt (by simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pd_sum _ fun j _ =>
      (((C.contDiffAt_bMat_entry hq i j).mul (C.contDiffAt_cov2 hq (C.contDiffAt_Fval hq) k i)).mul
        (C.contDiffAt_cov1 (C.contDiffAt_Fval hq) j)).differentiableAt (by simp)]
    refine Finset.sum_congr rfl fun j _ => by
      rw [pd_mul (((C.contDiffAt_bMat_entry hq i j).mul (C.contDiffAt_cov2 hq (C.contDiffAt_Fval hq) k i)).differentiableAt (by simp))
          ((C.contDiffAt_cov1 (C.contDiffAt_Fval hq) j).differentiableAt (by simp)),
        pd_mul ((C.contDiffAt_bMat_entry hq i j).differentiableAt (by simp))
          ((C.contDiffAt_cov2 hq (C.contDiffAt_Fval hq) k i).differentiableAt (by simp))]
      ring
  have hpd_cb : ∀ i j, pd l (fun p => C.cov20 C.bMat p k i j) q =
      C.cov2_20 C.bMat q l k i j + (∑ m, C.Γ q m l k * C.cov20 C.bMat q m i j) -
      (∑ m, C.Γ q i l m * C.cov20 C.bMat q k m j) - (∑ m, C.Γ q j l m * C.cov20 C.bMat q k i m) :=
    fun i j => by unfold cov2_20; ring
  have hpd_b : ∀ i j, pd l (fun p => C.bMat p i j) q =
      C.cov20 C.bMat q l i j - (∑ m, C.Γ q i l m * C.bMat q m j) -
      ∑ m, C.Γ q j l m * C.bMat q i m := fun i j => by unfold cov20; ring
  have hpd_df : ∀ a, pd l (fun p => C.cov1 C.Fval p a) q =
      C.cov2 C.Fval q l a + ∑ m, C.Γ q m l a * C.cov1 C.Fval q m := fun a => by
    unfold cov2 covCov cov1; ring
  have hpd_d2f : ∀ i, pd l (fun p => C.cov2 C.Fval p k i) q =
      C.cov2Cov (C.cov1 C.Fval) q l k i + (∑ m, C.Γ q m l k * C.cov2 C.Fval q m i) +
      ∑ m, C.Γ q m l i * C.cov2 C.Fval q k m := fun i => by
    unfold cov2Cov cov02 cov2; simp only [Matrix.of_apply]; ring
  have hcb_sym : ∀ a b, C.cov20 C.bMat q k b a = C.cov20 C.bMat q k a b := fun a b => by
    rw [C.cov20_bMat hq k b a, C.cov20_bMat hq k a b]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
      rw [C.cov02_hMat_symm_23 hq k s r]; ring
  have hs1_c1 : ∑ i, ∑ j, (∑ m, C.Γ q i l m * C.cov20 C.bMat q k m j) * C.cov1 C.Fval q i * C.cov1 C.Fval q j =
      ∑ i, ∑ j, C.cov20 C.bMat q k i j * (∑ m, C.Γ q m l i * C.cov1 C.Fval q m) * C.cov1 C.Fval q j := by
    calc ∑ i, ∑ j, (∑ m, C.Γ q i l m * C.cov20 C.bMat q k m j) * C.cov1 C.Fval q i * C.cov1 C.Fval q j
        = ∑ i, ∑ j, ∑ m, C.Γ q i l m * C.cov20 C.bMat q k m j * C.cov1 C.Fval q i * C.cov1 C.Fval q j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ m, ∑ j, ∑ i, C.cov20 C.bMat q k m j * (C.Γ q i l m * C.cov1 C.Fval q i) * C.cov1 C.Fval q j := by
          calc ∑ i, ∑ j, ∑ m, _ = ∑ i, ∑ m, ∑ j, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ m, ∑ i, ∑ j, _ := Finset.sum_comm
            _ = ∑ m, ∑ j, ∑ i, _ := Finset.sum_congr rfl fun m _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun i _ => by ring
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum, Finset.sum_mul]
  have hs1_c2 : ∑ i, ∑ j, (∑ m, C.Γ q j l m * C.cov20 C.bMat q k i m) * C.cov1 C.Fval q i * C.cov1 C.Fval q j =
      ∑ i, ∑ j, C.cov20 C.bMat q k i j * C.cov1 C.Fval q i * ∑ m, C.Γ q m l j * C.cov1 C.Fval q m := by
    calc ∑ i, ∑ j, (∑ m, C.Γ q j l m * C.cov20 C.bMat q k i m) * C.cov1 C.Fval q i * C.cov1 C.Fval q j
        = ∑ i, ∑ j, ∑ m, C.Γ q j l m * C.cov20 C.bMat q k i m * C.cov1 C.Fval q i * C.cov1 C.Fval q j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ i, ∑ m, ∑ j, C.cov20 C.bMat q k i m * C.cov1 C.Fval q i * (C.Γ q j l m * C.cov1 C.Fval q j) := by
          refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  have hs1_sym : ∑ i, ∑ j, C.cov20 C.bMat q k i j * C.cov1 C.Fval q i * C.cov2 C.Fval q l j =
      ∑ i, ∑ j, C.cov20 C.bMat q k i j * C.cov2 C.Fval q l i * C.cov1 C.Fval q j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hcb_sym i j]; ring
  have hs2_c1 : ∑ i, ∑ j, (∑ m, C.Γ q i l m * C.bMat q m j) * C.cov2 C.Fval q k i * C.cov1 C.Fval q j =
      ∑ i, ∑ j, C.bMat q i j * (∑ m, C.Γ q m l i * C.cov2 C.Fval q k m) * C.cov1 C.Fval q j := by
    calc ∑ i, ∑ j, (∑ m, C.Γ q i l m * C.bMat q m j) * C.cov2 C.Fval q k i * C.cov1 C.Fval q j
        = ∑ i, ∑ j, ∑ m, C.Γ q i l m * C.bMat q m j * C.cov2 C.Fval q k i * C.cov1 C.Fval q j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ m, ∑ j, ∑ i, C.bMat q m j * (C.Γ q i l m * C.cov2 C.Fval q k i) * C.cov1 C.Fval q j := by
          calc ∑ i, ∑ j, ∑ m, _ = ∑ i, ∑ m, ∑ j, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ m, ∑ i, ∑ j, _ := Finset.sum_comm
            _ = ∑ m, ∑ j, ∑ i, _ := Finset.sum_congr rfl fun m _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun i _ => by ring
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum, Finset.sum_mul]
  have hs2_c2 : ∑ i, ∑ j, (∑ m, C.Γ q j l m * C.bMat q i m) * C.cov2 C.Fval q k i * C.cov1 C.Fval q j =
      ∑ i, ∑ j, C.bMat q i j * C.cov2 C.Fval q k i * ∑ m, C.Γ q m l j * C.cov1 C.Fval q m := by
    calc ∑ i, ∑ j, (∑ m, C.Γ q j l m * C.bMat q i m) * C.cov2 C.Fval q k i * C.cov1 C.Fval q j
        = ∑ i, ∑ j, ∑ m, C.Γ q j l m * C.bMat q i m * C.cov2 C.Fval q k i * C.cov1 C.Fval q j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ i, ∑ m, ∑ j, C.bMat q i m * C.cov2 C.Fval q k i * (C.Γ q j l m * C.cov1 C.Fval q j) := by
          refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  have hs_lk : ∑ m, C.Γ q m l k * ((∑ i, ∑ j, C.cov20 C.bMat q m i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) +
        2 * ∑ i, ∑ j, C.bMat q i j * C.cov2 C.Fval q m i * C.cov1 C.Fval q j) =
      (∑ i, ∑ j, (∑ m, C.Γ q m l k * C.cov20 C.bMat q m i j) * C.cov1 C.Fval q i * C.cov1 C.Fval q j) +
      2 * (∑ i, ∑ j, C.bMat q i j * (∑ m, C.Γ q m l k * C.cov2 C.Fval q m i) * C.cov1 C.Fval q j) := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · calc ∑ m, C.Γ q m l k * ∑ i, ∑ j, C.cov20 C.bMat q m i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j
          = ∑ m, ∑ i, ∑ j, C.Γ q m l k * (C.cov20 C.bMat q m i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        _ = ∑ i, ∑ j, ∑ m, C.Γ q m l k * C.cov20 C.bMat q m i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j := by
            calc ∑ m, ∑ i, ∑ j, _ = ∑ i, ∑ m, ∑ j, _ := Finset.sum_comm
              _ = ∑ i, ∑ j, ∑ m, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                  Finset.sum_congr rfl fun m _ => by ring
        _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [Finset.sum_mul, Finset.sum_mul]
    · rw [Finset.mul_sum]
      calc ∑ m, C.Γ q m l k * (2 * ∑ i, ∑ j, C.bMat q i j * C.cov2 C.Fval q m i * C.cov1 C.Fval q j)
          = ∑ m, ∑ i, ∑ j, 2 * (C.bMat q i j * (C.Γ q m l k * C.cov2 C.Fval q m i) * C.cov1 C.Fval q j) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i, ∑ j, ∑ m, 2 * (C.bMat q i j * (C.Γ q m l k * C.cov2 C.Fval q m i) * C.cov1 C.Fval q j) := by
            calc ∑ m, ∑ i, ∑ j, _ = ∑ i, ∑ m, ∑ j, _ := Finset.sum_comm
              _ = ∑ i, ∑ j, ∑ m, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  rw [hd1, hd2]
  simp only [hpd_cb, hpd_b, hpd_df, hpd_d2f, sub_mul, add_mul, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hs1_c1, hs1_c2, hs1_sym, hs2_c1, hs2_c2]
  simp only [mul_add, Finset.sum_add_distrib] at hs_lk
  linarith [hs_lk]

/-- Helper for Lemma 8: Equation (3.6) (`(∂_t - □) θ` Leibniz expansion). -/
lemma lemma_8_eq_3_6 {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) :
    pt C.θVal q - C.box C.θVal q =
      (∑ i, ∑ j, (pt (fun p => C.bMat p i j) q - C.box_20 C.bMat q i j) * C.cov1 C.Fval q i * C.cov1 C.Fval q j) +
      2 * (∑ i, ∑ j, C.bMat q i j * (pt (fun p => C.cov1 C.Fval p i) q - C.box_cov (C.cov1 C.Fval) q i) * C.cov1 C.Fval q j) -
      2 * (∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * C.cov2 C.Fval q i j * C.cov2 C.Fval q k l) +
      4 * (∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * C.cov2 C.Fval q i j * C.γMat q k l) := by
  have hFs : ∀ a b, C.Fup_c q a b = C.Fup_c q b a := fun a b => by
    have := congrFun (congrFun (C.Fup_c_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have hbs : ∀ a b, C.bMat q a b = C.bMat q b a := fun a b => by
    have := congrFun (congrFun (C.bMat_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have hcov2_sym : ∀ a b, C.cov2 C.Fval q a b = C.cov2 C.Fval q b a := fun a b =>
    C.cov2_symm ((C.contDiffAt_Fval hq).of_le (by simp)) a b
  have hγs : ∀ a b, C.γMat q a b = C.γMat q b a := fun a b => by
    have := congrFun (congrFun (C.γMat_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have hbox_θ : C.box C.θVal q =
      (∑ i, ∑ j, C.box_20 C.bMat q i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) +
      2 * (∑ i, ∑ j, C.bMat q i j * C.box_cov (C.cov1 C.Fval) q i * C.cov1 C.Fval q j) +
      2 * (∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i j * C.Fup_c q k l * C.cov2 C.Fval q k i * C.cov2 C.Fval q l j) -
      4 * (∑ k, ∑ l, ∑ i, ∑ p, C.Fup_c q k l * C.bMat q i p * C.γMat q p k * C.cov2 C.Fval q i l) := by
    unfold box
    simp only [C.cov2_θVal hq, mul_add, Finset.sum_add_distrib]
    have ht1 : ∑ l, ∑ k, C.Fup_c q l k * ∑ i, ∑ j, C.cov2_20 C.bMat q l k i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j =
        ∑ i, ∑ j, C.box_20 C.bMat q i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j := by
      unfold box_20
      calc ∑ l, ∑ k, C.Fup_c q l k * ∑ i, ∑ j, C.cov2_20 C.bMat q l k i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j
          = ∑ l, ∑ k, ∑ i, ∑ j, C.Fup_c q l k * C.cov2_20 C.bMat q l k i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j := by
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i, ∑ j, ∑ l, ∑ k, C.Fup_c q l k * C.cov2_20 C.bMat q l k i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j := by
            calc ∑ l, ∑ k, ∑ i, ∑ j, _ = ∑ l, ∑ i, ∑ k, ∑ j, _ := Finset.sum_congr rfl fun l _ => Finset.sum_comm
              _ = ∑ i, ∑ l, ∑ k, ∑ j, _ := Finset.sum_comm
              _ = ∑ i, ∑ l, ∑ j, ∑ k, _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
              _ = ∑ i, ∑ j, ∑ l, ∑ k, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => by
              rw [Finset.sum_mul, Finset.sum_mul]
    have ht23 : (∑ l, ∑ k, C.Fup_c q l k * (2 * ∑ i, ∑ j, C.cov20 C.bMat q k i j * C.cov2 C.Fval q l i * C.cov1 C.Fval q j)) +
        (∑ l, ∑ k, C.Fup_c q l k * (2 * ∑ i, ∑ j, C.cov20 C.bMat q l i j * C.cov2 C.Fval q k i * C.cov1 C.Fval q j)) =
        -4 * ∑ k, ∑ l, ∑ i, ∑ p, C.Fup_c q k l * C.bMat q i p * C.γMat q p k * C.cov2 C.Fval q i l := by
      have hsame : ∑ l, ∑ k, C.Fup_c q l k * (2 * ∑ i, ∑ j, C.cov20 C.bMat q l i j * C.cov2 C.Fval q k i * C.cov1 C.Fval q j) =
          ∑ l, ∑ k, C.Fup_c q l k * (2 * ∑ i, ∑ j, C.cov20 C.bMat q k i j * C.cov2 C.Fval q l i * C.cov1 C.Fval q j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by rw [hFs k l]
      have heval : ∑ l, ∑ k, C.Fup_c q l k * (2 * ∑ i, ∑ j, C.cov20 C.bMat q k i j * C.cov2 C.Fval q l i * C.cov1 C.Fval q j) =
          -2 * ∑ k, ∑ l, ∑ i, ∑ p, C.Fup_c q k l * C.bMat q i p * C.γMat q p k * C.cov2 C.Fval q i l := by
        have hγ_def : ∀ p k, C.γMat q p k = ∑ j, ∑ r, C.bMat q j r * C.cov1 C.Fval q j * C.cov02 C.hMat q k p r := fun p k => by
          unfold γMat; simp only [Matrix.of_apply]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
          rw [C.codazzi hq r p k, C.codazzi_symm_13 hq p r k, C.cov02_hMat_symm_23 hq k r p]
        have hinner : ∀ k l i,
            C.Fup_c q l k * (2 * ∑ j, C.cov20 C.bMat q k i j * C.cov2 C.Fval q l i * C.cov1 C.Fval q j) =
            (-2) * ∑ p, C.Fup_c q k l * C.bMat q i p * C.γMat q p k * C.cov2 C.Fval q i l := fun k l i => by
          have hl : C.Fup_c q l k * (2 * ∑ j, C.cov20 C.bMat q k i j * C.cov2 C.Fval q l i * C.cov1 C.Fval q j) =
              ∑ j, ∑ p, ∑ r, (-2) * (C.Fup_c q k l * C.bMat q i p *
                (C.bMat q j r * C.cov1 C.Fval q j * C.cov02 C.hMat q k p r) * C.cov2 C.Fval q i l) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [C.cov20_bMat hq k i j]
            simp only [neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun r _ => by rw [hFs l k, hcov2_sym l i]; ring
          have hr : (-2) * ∑ p, C.Fup_c q k l * C.bMat q i p * C.γMat q p k * C.cov2 C.Fval q i l =
              ∑ p, ∑ j, ∑ r, (-2) * (C.Fup_c q k l * C.bMat q i p *
                (C.bMat q j r * C.cov1 C.Fval q j * C.cov02 C.hMat q k p r) * C.cov2 C.Fval q i l) := by
            simp_rw [hγ_def]
            simp only [Finset.mul_sum, Finset.sum_mul]
          rw [hl, hr]; exact Finset.sum_comm
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => hinner k l i
      rw [hsame, heval]; ring
    have ht4 : ∑ l, ∑ k, C.Fup_c q l k * (2 * ∑ i, ∑ j, C.bMat q i j * C.cov2Cov (C.cov1 C.Fval) q l k i * C.cov1 C.Fval q j) =
        2 * ∑ i, ∑ j, C.bMat q i j * C.box_cov (C.cov1 C.Fval) q i * C.cov1 C.Fval q j := by
      unfold box_cov
      rw [Finset.mul_sum]
      calc ∑ l, ∑ k, C.Fup_c q l k * (2 * ∑ i, ∑ j, C.bMat q i j * C.cov2Cov (C.cov1 C.Fval) q l k i * C.cov1 C.Fval q j)
          = ∑ l, ∑ k, ∑ i, ∑ j, 2 * (C.bMat q i j * (C.Fup_c q l k * C.cov2Cov (C.cov1 C.Fval) q l k i) * C.cov1 C.Fval q j) := by
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i, ∑ j, ∑ l, ∑ k, 2 * (C.bMat q i j * (C.Fup_c q l k * C.cov2Cov (C.cov1 C.Fval) q l k i) * C.cov1 C.Fval q j) := by
            calc ∑ l, ∑ k, ∑ i, ∑ j, _ = ∑ l, ∑ i, ∑ k, ∑ j, _ := Finset.sum_congr rfl fun l _ => Finset.sum_comm
              _ = ∑ i, ∑ l, ∑ k, ∑ j, _ := Finset.sum_comm
              _ = ∑ i, ∑ l, ∑ j, ∑ k, _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
              _ = ∑ i, ∑ j, ∑ l, ∑ k, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    have ht5 : ∑ l, ∑ k, C.Fup_c q l k * (2 * ∑ i, ∑ j, C.bMat q i j * C.cov2 C.Fval q k i * C.cov2 C.Fval q l j) =
        2 * ∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i j * C.Fup_c q k l * C.cov2 C.Fval q k i * C.cov2 C.Fval q l j := by
      rw [Finset.mul_sum]
      calc ∑ l, ∑ k, C.Fup_c q l k * (2 * ∑ i, ∑ j, C.bMat q i j * C.cov2 C.Fval q k i * C.cov2 C.Fval q l j)
          = ∑ l, ∑ k, ∑ i, ∑ j, 2 * (C.bMat q i j * C.Fup_c q k l * C.cov2 C.Fval q k i * C.cov2 C.Fval q l j) := by
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [hFs l k]; ring
        _ = ∑ i, ∑ j, ∑ k, ∑ l, 2 * (C.bMat q i j * C.Fup_c q k l * C.cov2 C.Fval q k i * C.cov2 C.Fval q l j) := by
            calc ∑ l, ∑ k, ∑ i, ∑ j, _ = ∑ l, ∑ i, ∑ k, ∑ j, _ := Finset.sum_congr rfl fun l _ => Finset.sum_comm
              _ = ∑ i, ∑ l, ∑ k, ∑ j, _ := Finset.sum_comm
              _ = ∑ i, ∑ l, ∑ j, ∑ k, _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
              _ = ∑ i, ∑ j, ∑ l, ∑ k, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    linarith [ht1, ht23, ht4, ht5]
  have hpt_θ : pt C.θVal q =
      (∑ i, ∑ j, pt (fun p => C.bMat p i j) q * C.cov1 C.Fval q i * C.cov1 C.Fval q j) +
      2 * (∑ i, ∑ j, C.bMat q i j * pt (fun p => C.cov1 C.Fval p i) q * C.cov1 C.Fval q j) := by
    unfold θVal
    rw [pt_sum _ fun i _ => DifferentiableAt.fun_sum fun j _ =>
      (((C.contDiffAt_bMat_entry hq i j).mul (C.contDiffAt_cov1 (C.contDiffAt_Fval hq) i)).mul
        (C.contDiffAt_cov1 (C.contDiffAt_Fval hq) j)).differentiableAt (by simp)]
    have ht : ∀ i, pt (fun p => ∑ j, C.bMat p i j * C.cov1 C.Fval p i * C.cov1 C.Fval p j) q =
        ∑ j, (pt (fun p => C.bMat p i j) q * C.cov1 C.Fval q i * C.cov1 C.Fval q j +
          C.bMat q i j * pt (fun p => C.cov1 C.Fval p i) q * C.cov1 C.Fval q j +
          C.bMat q i j * C.cov1 C.Fval q i * pt (fun p => C.cov1 C.Fval p j) q) := fun i => by
      rw [pt_sum _ fun j _ =>
        (((C.contDiffAt_bMat_entry hq i j).mul (C.contDiffAt_cov1 (C.contDiffAt_Fval hq) i)).mul
          (C.contDiffAt_cov1 (C.contDiffAt_Fval hq) j)).differentiableAt (by simp)]
      refine Finset.sum_congr rfl fun j _ => by
        rw [pt_mul (((C.contDiffAt_bMat_entry hq i j).mul (C.contDiffAt_cov1 (C.contDiffAt_Fval hq) i)).differentiableAt (by simp))
            ((C.contDiffAt_cov1 (C.contDiffAt_Fval hq) j).differentiableAt (by simp)),
          pt_mul ((C.contDiffAt_bMat_entry hq i j).differentiableAt (by simp))
            ((C.contDiffAt_cov1 (C.contDiffAt_Fval hq) i).differentiableAt (by simp))]
        ring
    simp_rw [ht, Finset.sum_add_distrib]
    have hsym : ∑ i, ∑ j, C.bMat q i j * C.cov1 C.Fval q i * pt (fun p => C.cov1 C.Fval p j) q =
        ∑ i, ∑ j, C.bMat q i j * pt (fun p => C.cov1 C.Fval p i) q * C.cov1 C.Fval q j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hbs j i]; ring
    rw [hsym]; ring
  have h1 : (∑ i, ∑ j, pt (fun p => C.bMat p i j) q * C.cov1 C.Fval q i * C.cov1 C.Fval q j) -
      (∑ i, ∑ j, C.box_20 C.bMat q i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) =
      ∑ i, ∑ j, (pt (fun p => C.bMat p i j) q - C.box_20 C.bMat q i j) * C.cov1 C.Fval q i * C.cov1 C.Fval q j := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  have h2 : (∑ i, ∑ j, C.bMat q i j * pt (fun p => C.cov1 C.Fval p i) q * C.cov1 C.Fval q j) -
      (∑ i, ∑ j, C.bMat q i j * C.box_cov (C.cov1 C.Fval) q i * C.cov1 C.Fval q j) =
      ∑ i, ∑ j, C.bMat q i j * (pt (fun p => C.cov1 C.Fval p i) q - C.box_cov (C.cov1 C.Fval) q i) * C.cov1 C.Fval q j := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  have h3 : ∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i j * C.Fup_c q k l * C.cov2 C.Fval q k i * C.cov2 C.Fval q l j =
      ∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * C.cov2 C.Fval q i j * C.cov2 C.Fval q k l := by
    calc ∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i j * C.Fup_c q k l * C.cov2 C.Fval q k i * C.cov2 C.Fval q l j
        = ∑ i, ∑ k, ∑ l, ∑ j, C.bMat q i j * C.Fup_c q k l * C.cov2 C.Fval q i k * C.cov2 C.Fval q l j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          calc ∑ j, ∑ k, ∑ l, _ = ∑ k, ∑ j, ∑ l, _ := Finset.sum_comm
            _ = ∑ k, ∑ l, ∑ j, _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
                Finset.sum_congr rfl fun j _ => by rw [hcov2_sym k i]
      _ = _ := rfl
  have h4 : ∑ k, ∑ l, ∑ i, ∑ p, C.Fup_c q k l * C.bMat q i p * C.γMat q p k * C.cov2 C.Fval q i l =
      ∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * C.cov2 C.Fval q i j * C.γMat q k l := by
    calc ∑ k, ∑ l, ∑ i, ∑ p, C.Fup_c q k l * C.bMat q i p * C.γMat q p k * C.cov2 C.Fval q i l
        = ∑ i, ∑ l, ∑ k, ∑ p, C.bMat q i p * C.Fup_c q l k * C.cov2 C.Fval q i l * C.γMat q k p := by
          calc ∑ k, ∑ l, ∑ i, ∑ p, _ = ∑ k, ∑ i, ∑ l, ∑ p, _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
            _ = ∑ i, ∑ k, ∑ l, ∑ p, _ := Finset.sum_comm
            _ = ∑ i, ∑ l, ∑ k, ∑ p, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => by
                  rw [hFs k l, hγs p k]; ring
      _ = _ := rfl
  linarith [hpt_θ, hbox_θ, h1, h2, h3, h4]

/-- Helper for Lemma 8: Equation (3.7). -/
lemma lemma_8_eq_3_7 {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) :
    ∑ i, ∑ j, (pt (fun p => C.bMat p i j) q - C.box_20 C.bMat q i j) *
        C.cov1 C.Fval q i * C.cov1 C.Fval q j =
      (c * C.trF q - ∑ r, ∑ s, C.Fup_c q r s * C.h2Mat q r s) * C.θVal q +
      ((∑ k, ∑ l, C.Fup_c q k l * C.hMat q k l) + C.Fval q) * C.gradFSq q -
      (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q k l i j * C.γMat q i j * C.γMat q k l) -
      2 * (∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * C.γMat q i j * C.γMat q k l) -
      c * ((C.Fval q + ∑ k, ∑ l, C.Fup_c q k l * C.hMat q k l) *
        ∑ i, ∑ j, (C.bMat q * C.gMat q * C.bMat q) i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) := by
  have hγs : ∀ a b, C.γMat q a b = C.γMat q b a := fun a b => by
    have := congrFun (congrFun (C.γMat_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have hsplit : ∀ i j, (pt (fun p => C.bMat p i j) q - C.box_20 C.bMat q i j) *
        C.cov1 C.Fval q i * C.cov1 C.Fval q j =
      (c * C.trF q - ∑ r, ∑ s, C.Fup_c q r s * C.h2Mat q r s) *
        (C.bMat q i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) +
      ((∑ k, ∑ l, C.Fup_c q k l * C.hMat q k l) + C.Fval q) *
        (C.ginv q i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) -
      (∑ k, ∑ l, ∑ p, ∑ m, ∑ r, ∑ s,
        (2 * C.bMat q l m * C.Fup_c q k p + C.Fhess_c q k l p m) *
          C.bMat q i r * C.bMat q j s * C.cov02 C.hMat q r k l * C.cov02 C.hMat q s p m *
          C.cov1 C.Fval q i * C.cov1 C.Fval q j) -
      c * (C.Fval q + ∑ k, ∑ l, C.Fup_c q k l * C.hMat q k l) *
        ((C.bMat q * C.gMat q * C.bMat q) i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) := fun i j => by
    rw [C.lemma_2_7 hq i j]
    have hmul6 : (∑ k, ∑ l, ∑ p, ∑ m, ∑ r, ∑ s,
          (2 * C.bMat q l m * C.Fup_c q k p + C.Fhess_c q k l p m) *
            C.bMat q i r * C.bMat q j s * C.cov02 C.hMat q r k l * C.cov02 C.hMat q s p m) *
          C.cov1 C.Fval q i * C.cov1 C.Fval q j =
        ∑ k, ∑ l, ∑ p, ∑ m, ∑ r, ∑ s,
          (2 * C.bMat q l m * C.Fup_c q k p + C.Fhess_c q k l p m) *
            C.bMat q i r * C.bMat q j s * C.cov02 C.hMat q r k l * C.cov02 C.hMat q s p m *
            C.cov1 C.Fval q i * C.cov1 C.Fval q j := by
      simp_rw [Finset.sum_mul]
    rw [← hmul6]; ring
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hγ_quad : ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ m, ∑ r, ∑ s,
        (2 * C.bMat q l m * C.Fup_c q k p + C.Fhess_c q k l p m) *
          C.bMat q i r * C.bMat q j s * C.cov02 C.hMat q r k l * C.cov02 C.hMat q s p m *
          C.cov1 C.Fval q i * C.cov1 C.Fval q j =
      2 * (∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * C.γMat q i j * C.γMat q k l) +
      (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q k l i j * C.γMat q i j * C.γMat q k l) := by
    have hfactor : ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ m, ∑ r, ∑ s,
          (2 * C.bMat q l m * C.Fup_c q k p + C.Fhess_c q k l p m) *
            C.bMat q i r * C.bMat q j s * C.cov02 C.hMat q r k l * C.cov02 C.hMat q s p m *
            C.cov1 C.Fval q i * C.cov1 C.Fval q j =
        ∑ k, ∑ l, ∑ p, ∑ m,
          (2 * C.bMat q l m * C.Fup_c q k p + C.Fhess_c q k l p m) * C.γMat q k l * C.γMat q p m := by
      have hperm : ∀ f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℝ,
          ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ m, f i j k l p m =
          ∑ k, ∑ l, ∑ p, ∑ m, ∑ i, ∑ j, f i j k l p m := fun f => by
        calc ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ m, f i j k l p m
            = ∑ i, ∑ k, ∑ j, ∑ l, ∑ p, ∑ m, f i j k l p m := Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ k, ∑ i, ∑ j, ∑ l, ∑ p, ∑ m, f i j k l p m := Finset.sum_comm
          _ = ∑ k, ∑ i, ∑ l, ∑ j, ∑ p, ∑ m, f i j k l p m :=
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ k, ∑ l, ∑ i, ∑ j, ∑ p, ∑ m, f i j k l p m := Finset.sum_congr rfl fun k _ => Finset.sum_comm
          _ = ∑ k, ∑ l, ∑ i, ∑ p, ∑ j, ∑ m, f i j k l p m :=
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ k, ∑ l, ∑ p, ∑ i, ∑ j, ∑ m, f i j k l p m :=
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
          _ = ∑ k, ∑ l, ∑ p, ∑ i, ∑ m, ∑ j, f i j k l p m :=
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
                Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ k, ∑ l, ∑ p, ∑ m, ∑ i, ∑ j, f i j k l p m :=
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
                Finset.sum_congr rfl fun p _ => Finset.sum_comm
      rw [hperm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ => ?_
      unfold γMat; simp only [Matrix.of_apply]
      calc ∑ i, ∑ j, ∑ r, ∑ s,
              (2 * C.bMat q l m * C.Fup_c q k p + C.Fhess_c q k l p m) *
                C.bMat q i r * C.bMat q j s * C.cov02 C.hMat q r k l * C.cov02 C.hMat q s p m *
                C.cov1 C.Fval q i * C.cov1 C.Fval q j
          = ∑ i, ∑ r, ∑ j, ∑ s,
              (2 * C.bMat q l m * C.Fup_c q k p + C.Fhess_c q k l p m) *
                (C.bMat q i r * C.cov1 C.Fval q i * C.cov02 C.hMat q r k l) *
                (C.bMat q j s * C.cov1 C.Fval q j * C.cov02 C.hMat q s p m) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun s _ => by ring
        _ = _ := by
            let A := 2 * C.bMat q l m * C.Fup_c q k p + C.Fhess_c q k l p m
            let f : Fin n → Fin n → ℝ := fun i r => C.bMat q i r * C.cov1 C.Fval q i * C.cov02 C.hMat q r k l
            let g : Fin n → Fin n → ℝ := fun j s => C.bMat q j s * C.cov1 C.Fval q j * C.cov02 C.hMat q s p m
            change ∑ i, ∑ r, ∑ j, ∑ s, A * f i r * g j s = (A * ∑ i, ∑ r, f i r) * ∑ j, ∑ s, g j s
            symm
            calc (A * ∑ i, ∑ r, f i r) * ∑ j, ∑ s, g j s
                = (∑ i, A * ∑ r, f i r) * ∑ j, ∑ s, g j s := by
                    conv_lhs => lhs; rw [Finset.mul_sum]
              _ = ∑ i, (A * ∑ r, f i r) * ∑ j, ∑ s, g j s := Finset.sum_mul _ _ _
              _ = ∑ i, ∑ r, (A * f i r) * ∑ j, ∑ s, g j s :=
                  Finset.sum_congr rfl fun i _ => by
                    conv_lhs => lhs; rw [Finset.mul_sum]
                    rw [Finset.sum_mul]
              _ = ∑ i, ∑ r, ∑ j, ∑ s, A * f i r * g j s :=
                  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    rw [hfactor]
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
      calc ∑ k, ∑ l, ∑ p, ∑ m, 2 * C.bMat q l m * C.Fup_c q k p * C.γMat q k l * C.γMat q p m
          = ∑ l, ∑ k, ∑ p, ∑ m, 2 * (C.bMat q l m * C.Fup_c q k p * C.γMat q l k * C.γMat q p m) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ => by rw [hγs k l]; ring
        _ = _ := Finset.sum_congr rfl fun l _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    · calc ∑ k, ∑ l, ∑ p, ∑ m, C.Fhess_c q k l p m * C.γMat q k l * C.γMat q p m
          = ∑ p, ∑ m, ∑ k, ∑ l, C.Fhess_c q k l p m * C.γMat q p m * C.γMat q k l := by
            calc ∑ k, ∑ l, ∑ p, ∑ m, _ = ∑ k, ∑ p, ∑ l, ∑ m, _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
              _ = ∑ p, ∑ k, ∑ l, ∑ m, _ := Finset.sum_comm
              _ = ∑ p, ∑ k, ∑ m, ∑ l, _ := Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
              _ = ∑ p, ∑ m, ∑ k, ∑ l, _ := Finset.sum_congr rfl fun p _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ =>
                  Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
        _ = _ := rfl
  rw [hγ_quad]
  unfold θVal gradFSq; ring

/-- Helper for Lemma 8: Equation (3.8). -/
lemma lemma_8_eq_3_8 {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) :
    2 * (∑ i, ∑ j, C.bMat q i j *
        (pt (fun p => C.cov1 C.Fval p i) q - C.box_cov (C.cov1 C.Fval) q i) * C.cov1 C.Fval q j) =
      2 * (∑ k, ∑ l, C.Fup_c q k l * C.h2Mat q k l) * C.θVal q -
      2 * (∑ k, ∑ l, C.Fup_c q k l * C.hMat q k l) * C.gradFSq q +
      2 * (∑ i, ∑ j, ∑ k, C.Fup_c q i j * C.hMix q k i * C.cov1 C.Fval q k * C.cov1 C.Fval q j) +
      2 * (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q k l i j * C.αMat q i j * C.γMat q k l) +
      4 * (∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * (C.Fval q * C.h2Mat q i j) * C.γMat q k l) +
      c * (2 * (∑ k, ∑ l, ∑ j, (C.bMat q * C.gMat q) j k * C.Fup_c q k l * C.cov1 C.Fval q l * C.cov1 C.Fval q j) +
           2 * C.Fval q * (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.gMat q i j * C.γMat q k l)) := by
  have hFs : ∀ a b, C.Fup_c q a b = C.Fup_c q b a := fun a b => by
    have := congrFun (congrFun (C.Fup_c_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have hbs : ∀ a b, C.bMat q a b = C.bMat q b a := fun a b => by
    have := congrFun (congrFun (C.bMat_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have hgs : ∀ a b, C.gMat q a b = C.gMat q b a := fun a b => by
    have := congrFun (congrFun (C.gMat_symm q) b) a; simpa [Matrix.transpose_apply] using this
  have hbh_r : C.hMat q * C.bMat q = 1 := Matrix.mul_nonsing_inv _ (C.hMat_det_isUnit hq)
  have hsplit : ∀ i j, C.bMat q i j *
        (pt (fun p => C.cov1 C.Fval p i) q - C.box_cov (C.cov1 C.Fval) q i) * C.cov1 C.Fval q j =
      C.bMat q i j * C.cov1 C.Fval q j * (∑ k, ∑ l, ∑ r, ∑ s, C.Fhess_c q k l r s * C.cov02 C.hMat q i r s * C.αMat q k l) +
      2 * (C.bMat q i j * C.cov1 C.Fval q j * (∑ k, ∑ l, ∑ r, ∑ s, C.Fup_c q k l * C.bMat q r s * C.Fval q * C.h2Mat q r l * C.cov02 C.hMat q i k s)) +
      (∑ k, ∑ l, C.Fup_c q k l * C.h2Mat q k l) * (C.bMat q i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) +
      C.bMat q i j * C.cov1 C.Fval q j * (∑ m, (∑ k, ∑ l, C.Fup_c q k l * C.hMix q m l * C.hMat q k i) * C.cov1 C.Fval q m) -
      (∑ k, ∑ l, C.Fup_c q k l * C.hMat q k l) * (C.bMat q i j * C.cov1 C.Fval q j * ∑ m, C.hMix q m i * C.cov1 C.Fval q m) +
      c * (C.bMat q i j * C.cov1 C.Fval q j * (∑ k, ∑ l, C.Fup_c q k l * C.gMat q k i * C.cov1 C.Fval q l)) +
      c * (C.Fval q * (C.bMat q i j * C.cov1 C.Fval q j * C.cov1 C.trF q i)) := fun i j => by
    rw [C.lemma_6 hq i]
    have hm_sub : ∑ m, ((∑ k, ∑ l, C.Fup_c q k l * C.hMix q m l * C.hMat q k i) -
          (∑ k, ∑ l, C.Fup_c q k l * C.hMat q k l) * C.hMix q m i) * C.cov1 C.Fval q m =
        (∑ m, (∑ k, ∑ l, C.Fup_c q k l * C.hMix q m l * C.hMat q k i) * C.cov1 C.Fval q m) -
        (∑ k, ∑ l, C.Fup_c q k l * C.hMat q k l) * (∑ m, C.hMix q m i * C.cov1 C.Fval q m) := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [hm_sub]; ring
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hγ_sum : ∀ a b, ∑ i, ∑ j, C.bMat q i j * C.cov1 C.Fval q j * C.cov02 C.hMat q i a b = C.γMat q a b := fun a b => by
    unfold γMat; simp only [Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hbs i j]
  have ht1 : ∑ i, ∑ j, C.bMat q i j * C.cov1 C.Fval q j *
        (∑ k, ∑ l, ∑ r, ∑ s, C.Fhess_c q k l r s * C.cov02 C.hMat q i r s * C.αMat q k l) =
      ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q k l i j * C.αMat q i j * C.γMat q k l := by
    have h1 : ∑ i, ∑ j, C.bMat q i j * C.cov1 C.Fval q j *
          (∑ k, ∑ l, ∑ r, ∑ s, C.Fhess_c q k l r s * C.cov02 C.hMat q i r s * C.αMat q k l) =
        ∑ k, ∑ l, ∑ r, ∑ s, C.Fhess_c q k l r s * C.αMat q k l *
          (∑ i, ∑ j, C.bMat q i j * C.cov1 C.Fval q j * C.cov02 C.hMat q i r s) := by
      simp_rw [Finset.mul_sum]
      calc ∑ i, ∑ j, ∑ k, ∑ l, ∑ r, ∑ s, C.bMat q i j * C.cov1 C.Fval q j * (C.Fhess_c q k l r s * C.cov02 C.hMat q i r s * C.αMat q k l)
          = ∑ k, ∑ l, ∑ r, ∑ s, ∑ i, ∑ j, C.Fhess_c q k l r s * C.αMat q k l * (C.bMat q i j * C.cov1 C.Fval q j * C.cov02 C.hMat q i r s) := by
            calc ∑ i, ∑ j, ∑ k, ∑ l, ∑ r, ∑ s, _
                = ∑ i, ∑ k, ∑ j, ∑ l, ∑ r, ∑ s, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ k, ∑ i, ∑ j, ∑ l, ∑ r, ∑ s, _ := Finset.sum_comm
              _ = ∑ k, ∑ i, ∑ l, ∑ j, ∑ r, ∑ s, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ k, ∑ l, ∑ i, ∑ j, ∑ r, ∑ s, _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
              _ = ∑ k, ∑ l, ∑ i, ∑ r, ∑ j, ∑ s, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ k, ∑ l, ∑ r, ∑ i, ∑ j, ∑ s, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
              _ = ∑ k, ∑ l, ∑ r, ∑ i, ∑ s, ∑ j, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ k, ∑ l, ∑ r, ∑ s, ∑ i, ∑ j, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
                  Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
                  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = _ := rfl
    rw [h1]; simp_rw [hγ_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    unfold Fhess_c; rw [FhessComp_swap C.F (C.gMat_posDef hq) (C.hMat_posDef hq)]
  have ht2 : ∑ i, ∑ j, C.bMat q i j * C.cov1 C.Fval q j *
        (∑ k, ∑ l, ∑ r, ∑ s, C.Fup_c q k l * C.bMat q r s * C.Fval q * C.h2Mat q r l * C.cov02 C.hMat q i k s) =
      ∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * (C.Fval q * C.h2Mat q i j) * C.γMat q k l := by
    have h1 : ∑ i, ∑ j, C.bMat q i j * C.cov1 C.Fval q j *
          (∑ k, ∑ l, ∑ r, ∑ s, C.Fup_c q k l * C.bMat q r s * C.Fval q * C.h2Mat q r l * C.cov02 C.hMat q i k s) =
        ∑ k, ∑ l, ∑ r, ∑ s, C.Fup_c q k l * C.bMat q r s * C.Fval q * C.h2Mat q r l *
          (∑ i, ∑ j, C.bMat q i j * C.cov1 C.Fval q j * C.cov02 C.hMat q i k s) := by
      simp_rw [Finset.mul_sum]
      calc ∑ i, ∑ j, ∑ k, ∑ l, ∑ r, ∑ s, C.bMat q i j * C.cov1 C.Fval q j * (C.Fup_c q k l * C.bMat q r s * C.Fval q * C.h2Mat q r l * C.cov02 C.hMat q i k s)
          = ∑ k, ∑ l, ∑ r, ∑ s, ∑ i, ∑ j, C.Fup_c q k l * C.bMat q r s * C.Fval q * C.h2Mat q r l * (C.bMat q i j * C.cov1 C.Fval q j * C.cov02 C.hMat q i k s) := by
            calc ∑ i, ∑ j, ∑ k, ∑ l, ∑ r, ∑ s, _
                = ∑ i, ∑ k, ∑ j, ∑ l, ∑ r, ∑ s, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ k, ∑ i, ∑ j, ∑ l, ∑ r, ∑ s, _ := Finset.sum_comm
              _ = ∑ k, ∑ i, ∑ l, ∑ j, ∑ r, ∑ s, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ k, ∑ l, ∑ i, ∑ j, ∑ r, ∑ s, _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
              _ = ∑ k, ∑ l, ∑ i, ∑ r, ∑ j, ∑ s, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ k, ∑ l, ∑ r, ∑ i, ∑ j, ∑ s, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
              _ = ∑ k, ∑ l, ∑ r, ∑ i, ∑ s, ∑ j, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ k, ∑ l, ∑ r, ∑ s, ∑ i, ∑ j, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
                  Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
                  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = _ := rfl
    rw [h1]; simp_rw [hγ_sum]
    calc ∑ k, ∑ l, ∑ r, ∑ s, C.Fup_c q k l * C.bMat q r s * C.Fval q * C.h2Mat q r l * C.γMat q k s
        = ∑ r, ∑ l, ∑ k, ∑ s, C.bMat q r s * C.Fup_c q l k * (C.Fval q * C.h2Mat q r l) * C.γMat q k s := by
          calc ∑ k, ∑ l, ∑ r, ∑ s, _ = ∑ k, ∑ r, ∑ l, ∑ s, _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
            _ = ∑ r, ∑ k, ∑ l, ∑ s, _ := Finset.sum_comm
            _ = ∑ r, ∑ l, ∑ k, ∑ s, _ := Finset.sum_congr rfl fun r _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ =>
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => by rw [hFs k l]; ring
      _ = _ := rfl
  have ht4 : ∑ i, ∑ j, C.bMat q i j * C.cov1 C.Fval q j *
        (∑ m, (∑ k, ∑ l, C.Fup_c q k l * C.hMix q m l * C.hMat q k i) * C.cov1 C.Fval q m) =
      ∑ i, ∑ j, ∑ k, C.Fup_c q i j * C.hMix q k i * C.cov1 C.Fval q k * C.cov1 C.Fval q j := by
    have hbh_k : ∀ k, ∑ i, ∑ j, C.bMat q i j * C.cov1 C.Fval q j * C.hMat q k i = C.cov1 C.Fval q k := fun k => by
      rw [Finset.sum_comm]
      calc ∑ j, ∑ i, C.bMat q i j * C.cov1 C.Fval q j * C.hMat q k i
          = ∑ j, (C.hMat q * C.bMat q) k j * C.cov1 C.Fval q j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Matrix.mul_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = C.cov1 C.Fval q k := by rw [hbh_r]; simp [Matrix.one_apply]
    calc ∑ i, ∑ j, C.bMat q i j * C.cov1 C.Fval q j *
            (∑ m, (∑ k, ∑ l, C.Fup_c q k l * C.hMix q m l * C.hMat q k i) * C.cov1 C.Fval q m)
        = ∑ m, ∑ k, ∑ l, C.Fup_c q k l * C.hMix q m l * C.cov1 C.Fval q m *
            (∑ i, ∑ j, C.bMat q i j * C.cov1 C.Fval q j * C.hMat q k i) := by
          have h1 : ∀ i j, C.bMat q i j * C.cov1 C.Fval q j *
                (∑ m, (∑ k, ∑ l, C.Fup_c q k l * C.hMix q m l * C.hMat q k i) * C.cov1 C.Fval q m) =
              ∑ m, ∑ k, ∑ l, C.Fup_c q k l * C.hMix q m l * C.cov1 C.Fval q m *
                (C.bMat q i j * C.cov1 C.Fval q j * C.hMat q k i) := fun i j => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
          simp_rw [h1]
          calc ∑ i, ∑ j, ∑ m, ∑ k, ∑ l, _
              = ∑ i, ∑ m, ∑ j, ∑ k, ∑ l, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ m, ∑ i, ∑ j, ∑ k, ∑ l, _ := Finset.sum_comm
            _ = ∑ m, ∑ i, ∑ k, ∑ j, ∑ l, _ := Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ m, ∑ k, ∑ i, ∑ j, ∑ l, _ := Finset.sum_congr rfl fun m _ => Finset.sum_comm
            _ = ∑ m, ∑ k, ∑ i, ∑ l, ∑ j, _ := Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ m, ∑ k, ∑ l, ∑ i, ∑ j, _ := Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ =>
                Finset.sum_congr rfl fun l _ => by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ m, ∑ k, ∑ l, C.Fup_c q k l * C.hMix q m l * C.cov1 C.Fval q m * C.cov1 C.Fval q k := by
          simp_rw [hbh_k]
      _ = ∑ l, ∑ k, ∑ m, C.Fup_c q l k * C.hMix q m l * C.cov1 C.Fval q m * C.cov1 C.Fval q k := by
          calc ∑ m, ∑ k, ∑ l, _ = ∑ k, ∑ m, ∑ l, _ := Finset.sum_comm
            _ = ∑ k, ∑ l, ∑ m, _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
            _ = ∑ l, ∑ k, ∑ m, _ := Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ =>
                Finset.sum_congr rfl fun m _ => by rw [hFs k l]
      _ = _ := rfl
  have ht5 : ∑ i, ∑ j, C.bMat q i j * C.cov1 C.Fval q j * ∑ m, C.hMix q m i * C.cov1 C.Fval q m = C.gradFSq q := by
    have hbm : ∀ m j, ∑ i, C.hMix q m i * C.bMat q i j = C.ginv q m j := fun m j => by
      have hmul : C.hMix q * C.bMat q = C.ginv q := by
        unfold hMix; rw [Matrix.mul_assoc, hbh_r, Matrix.mul_one]
      exact congrFun (congrFun hmul m) j
    unfold gradFSq
    calc ∑ i, ∑ j, C.bMat q i j * C.cov1 C.Fval q j * ∑ m, C.hMix q m i * C.cov1 C.Fval q m
        = ∑ m, ∑ j, (∑ i, C.hMix q m i * C.bMat q i j) * C.cov1 C.Fval q m * C.cov1 C.Fval q j := by
          have h1 : ∀ i j, C.bMat q i j * C.cov1 C.Fval q j * ∑ m, C.hMix q m i * C.cov1 C.Fval q m =
              ∑ m, C.hMix q m i * C.bMat q i j * C.cov1 C.Fval q m * C.cov1 C.Fval q j := fun i j => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
          simp_rw [h1]
          calc ∑ i, ∑ j, ∑ m, _ = ∑ i, ∑ m, ∑ j, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ m, ∑ i, ∑ j, _ := Finset.sum_comm
            _ = ∑ m, ∑ j, ∑ i, _ := Finset.sum_congr rfl fun m _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by
                rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ m, ∑ j, C.ginv q m j * C.cov1 C.Fval q m * C.cov1 C.Fval q j := by simp_rw [hbm]
  have ht6 : ∑ i, ∑ j, C.bMat q i j * C.cov1 C.Fval q j *
        (∑ k, ∑ l, C.Fup_c q k l * C.gMat q k i * C.cov1 C.Fval q l) =
      ∑ k, ∑ l, ∑ j, (C.bMat q * C.gMat q) j k * C.Fup_c q k l * C.cov1 C.Fval q l * C.cov1 C.Fval q j := by
    calc ∑ i, ∑ j, C.bMat q i j * C.cov1 C.Fval q j *
            (∑ k, ∑ l, C.Fup_c q k l * C.gMat q k i * C.cov1 C.Fval q l)
        = ∑ k, ∑ l, ∑ j, (∑ i, C.bMat q j i * C.gMat q i k) * C.Fup_c q k l * C.cov1 C.Fval q l * C.cov1 C.Fval q j := by
          have h1 : ∀ i j, C.bMat q i j * C.cov1 C.Fval q j *
                (∑ k, ∑ l, C.Fup_c q k l * C.gMat q k i * C.cov1 C.Fval q l) =
              ∑ k, ∑ l, C.bMat q j i * C.gMat q i k * C.Fup_c q k l * C.cov1 C.Fval q l * C.cov1 C.Fval q j := fun i j => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by rw [hbs i j, hgs k i]; ring
          simp_rw [h1]
          calc ∑ i, ∑ j, ∑ k, ∑ l, _ = ∑ i, ∑ k, ∑ j, ∑ l, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ k, ∑ i, ∑ j, ∑ l, _ := Finset.sum_comm
            _ = ∑ k, ∑ i, ∑ l, ∑ j, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ k, ∑ l, ∑ i, ∑ j, _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
            _ = ∑ k, ∑ l, ∑ j, ∑ i, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
                Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      _ = _ := by simp only [Matrix.mul_apply]
  have ht7 : ∑ i, ∑ j, C.bMat q i j * C.cov1 C.Fval q j * C.cov1 C.trF q i =
      ∑ k, ∑ l, ∑ r, ∑ s, C.Fhess_c q k l r s * C.gMat q k l * C.γMat q r s := by
    simp_rw [C.cov1_trF hq]
    have h1 : ∑ i, ∑ j, C.bMat q i j * C.cov1 C.Fval q j *
          (∑ k, ∑ l, ∑ r, ∑ s, C.gMat q k l * C.Fhess_c q k l r s * C.cov02 C.hMat q i r s) =
        ∑ k, ∑ l, ∑ r, ∑ s, C.Fhess_c q k l r s * C.gMat q k l *
          (∑ i, ∑ j, C.bMat q i j * C.cov1 C.Fval q j * C.cov02 C.hMat q i r s) := by
      simp_rw [Finset.mul_sum]
      calc ∑ i, ∑ j, ∑ k, ∑ l, ∑ r, ∑ s, C.bMat q i j * C.cov1 C.Fval q j * (C.gMat q k l * C.Fhess_c q k l r s * C.cov02 C.hMat q i r s)
          = ∑ k, ∑ l, ∑ r, ∑ s, ∑ i, ∑ j, C.Fhess_c q k l r s * C.gMat q k l * (C.bMat q i j * C.cov1 C.Fval q j * C.cov02 C.hMat q i r s) := by
            calc ∑ i, ∑ j, ∑ k, ∑ l, ∑ r, ∑ s, _
                = ∑ i, ∑ k, ∑ j, ∑ l, ∑ r, ∑ s, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ k, ∑ i, ∑ j, ∑ l, ∑ r, ∑ s, _ := Finset.sum_comm
              _ = ∑ k, ∑ i, ∑ l, ∑ j, ∑ r, ∑ s, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ k, ∑ l, ∑ i, ∑ j, ∑ r, ∑ s, _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
              _ = ∑ k, ∑ l, ∑ i, ∑ r, ∑ j, ∑ s, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ k, ∑ l, ∑ r, ∑ i, ∑ j, ∑ s, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
              _ = ∑ k, ∑ l, ∑ r, ∑ i, ∑ s, ∑ j, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ k, ∑ l, ∑ r, ∑ s, ∑ i, ∑ j, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
                  Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
                  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = _ := rfl
    rw [h1]; simp_rw [hγ_sum]
  rw [ht1, ht2, ht4, ht5, ht6, ht7]
  unfold θVal; ring

/-- **Lemma 8** (§3, pp. 1060–1061, Eqs. (3.6)–(3.8)):
`(∂_t - □) θ = (F^{ij}(h²)_{ij} + c tr(Ḟ)) θ + (F - F^{ij} h_{ij}) |∇F|² + 2 F^{ij} h_i^k ∇_k F ∇_j F - F^{kl,ij} (γ_{ij} γ_{kl} - 2 α_{ij} γ_{kl}) - 2 b^{il} F^{jk} (γ_{ij} γ_{kl} - 2 α_{ij} γ_{kl} + ∇²_{ij} F ∇²_{kl} F) + c R_θ`. -/
theorem lemma_8 {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) :
    pt C.θVal q - C.box C.θVal q =
      ((∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.h2Mat q i j) + c * C.trF q) * C.θVal q +
      (C.Fval q - ∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.hMat q i j) * C.gradFSq q +
      2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        C.Fup_c q i j * C.hMix q k i * C.cov1 C.Fval q k * C.cov1 C.Fval q j) -
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        C.Fhess_c q k l i j * (C.γMat q i j * C.γMat q k l - 2 * C.αMat q i j * C.γMat q k l)) -
      2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        C.bMat q i l * C.Fup_c q j k *
          (C.γMat q i j * C.γMat q k l - 2 * C.αMat q i j * C.γMat q k l +
           C.cov2 C.Fval q i j * C.cov2 C.Fval q k l)) +
      c * C.R_θ q := by
  have hα_4 : (∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * C.cov2 C.Fval q i j * C.γMat q k l) +
      (∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * (C.Fval q * C.h2Mat q i j) * C.γMat q k l) =
      ∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * C.αMat q i j * C.γMat q k l := by
    unfold αMat; simp only [Matrix.of_apply]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ => by ring
  have hhess_exp : ∑ i, ∑ j, ∑ k, ∑ l,
        C.Fhess_c q k l i j * (C.γMat q i j * C.γMat q k l - 2 * C.αMat q i j * C.γMat q k l) =
      (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q k l i j * C.γMat q i j * C.γMat q k l) -
      2 * (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q k l i j * C.αMat q i j * C.γMat q k l) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ => by ring
  have hb_exp : ∑ i, ∑ j, ∑ k, ∑ l,
        C.bMat q i l * C.Fup_c q j k *
          (C.γMat q i j * C.γMat q k l - 2 * C.αMat q i j * C.γMat q k l +
           C.cov2 C.Fval q i j * C.cov2 C.Fval q k l) =
      (∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * C.γMat q i j * C.γMat q k l) -
      2 * (∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * C.αMat q i j * C.γMat q k l) +
      (∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * C.cov2 C.Fval q i j * C.cov2 C.Fval q k l) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [C.lemma_8_eq_3_6 hq, C.lemma_8_eq_3_7 hq, C.lemma_8_eq_3_8 hq, hhess_exp, hb_exp]
  unfold R_θ
  have h1 := hα_4
  linarith

end HarnackSphere.ChartFlow

import HarnackSphere.Commutators

/-!
# Main Harnack Evolution Equations (BIS1 §4, Propositions 9 & 12, Lemmas 10–11)

This module formalizes Section 4 of Bryan–Ivaki–Scheuer (*Comm. Anal. Geom.* 26 (2018),
pp. 1061–1067):

- **Proposition 9** (`proposition_9`, **Eqs. (4.1)–(4.3)**): evolution equation `(∂_t - □) χ₂`
  for `χ₂ = t (β - θ) + δ F`.
- **Lemma 10** (`lemma_10`, **Eqs. (4.4)–(4.8)**): explicit form of the remainder `R = R_β - R_θ`
  when `F = φ(H)` is a function of the mean curvature.
- **Lemma 11** (`lemma_11`, **Eqs. (4.9)–(4.10)**): evolution equation `(∂_t - □) χ₃`
  for `χ₃ = χ₂ + c t ζ(F)` when `F = φ(H)`.
- **Equation (4.13)** (`eq_4_13`): `∂_t tr(Ḟ) = F^{ij,kl} (α_{kl} + c F g_{kl}) g_{ij}`.
- **Proposition 12** (`proposition_12`, **Eqs. (4.11)–(4.16)**): evolution equation
  `(∂_t - □) χ₁` for `χ₁ = t (∂_t F - θ) + δ F = χ₂ + c t F tr(Ḟ)`.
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

/-! ### Definitions of `χ₁`, `χ₂`, `χ₃`, `R_rem`, and Parabolic Calculus Helpers -/

/-- Test quantity `χ₂ = t (β - θ) + δ F` (BIS1, Proposition 9, p. 1062). -/
def χ₂ (δ : ℝ) (q : (Fin n → ℝ) × ℝ) : ℝ :=
  q.2 * (C.βVal q - C.θVal q) + δ * C.Fval q

/-- Modified test quantity `χ₃ = χ₂ + c t ζ(F)` (BIS1, Lemma 11, p. 1065). -/
def χ₃ (δ : ℝ) (ζ : ℝ → ℝ) (q : (Fin n → ℝ) × ℝ) : ℝ :=
  C.χ₂ δ q + c * q.2 * ζ (C.Fval q)

/-- Test quantity `χ₁ = t (∂_t F - θ) + δ F` (BIS1, Proposition 12, p. 1066). -/
def χ₁ (δ : ℝ) (q : (Fin n → ℝ) × ℝ) : ℝ :=
  q.2 * (pt C.Fval q - C.θVal q) + δ * C.Fval q

/-- Remainder `R = R_β - R_θ` in Proposition 9 (Eq. (4.2), p. 1062). -/
def R_rem (q : (Fin n → ℝ) × ℝ) : ℝ :=
  C.R_β q - C.R_θ q

lemma χ₁_eq_χ₂_add {δ : ℝ} {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) :
    C.χ₁ δ q = C.χ₂ δ q + q.2 * c * C.trF q * C.Fval q := by
  unfold χ₁ χ₂
  rw [C.lemma_2_9_β hq]
  ring

lemma contDiffAt_χ₂ (δ : ℝ) {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) :
    ContDiffAt ℝ ∞ (C.χ₂ δ) q :=
  (contDiffAt_snd.mul ((C.contDiffAt_βVal hq).sub (C.contDiffAt_θVal hq))).add
    (contDiffAt_const.mul (C.contDiffAt_Fval hq))

lemma contDiffAt_χ₁ (δ : ℝ) {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) :
    ContDiffAt ℝ ∞ (C.χ₁ δ) q :=
  (contDiffAt_snd.mul ((contDiffAt_pt (C.contDiffAt_Fval hq)).sub (C.contDiffAt_θVal hq))).add
    (contDiffAt_const.mul (C.contDiffAt_Fval hq))

lemma contDiffAt_χ₃ (δ : ℝ) {ζ : ℝ → ℝ} {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω)
    (hζ : ContDiffAt ℝ ∞ ζ (C.Fval q)) :
    ContDiffAt ℝ ∞ (C.χ₃ δ ζ) q :=
  (C.contDiffAt_χ₂ δ hq).add
    ((contDiffAt_const.mul contDiffAt_snd).mul (hζ.comp q (C.contDiffAt_Fval hq)))

lemma pd_snd (i : Fin n) (q : (Fin n → ℝ) × ℝ) : pd i (fun p : (Fin n → ℝ) × ℝ => p.2) q = 0 := by
  unfold pd
  have h : HasFDerivAt (fun p : (Fin n → ℝ) × ℝ => p.2) (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ) q :=
    hasFDerivAt_snd
  rw [h.fderiv]
  rfl

lemma pt_snd (q : (Fin n → ℝ) × ℝ) : pt (fun p : (Fin n → ℝ) × ℝ => p.2) q = 1 := by
  unfold pt
  have h : HasFDerivAt (fun p : (Fin n → ℝ) × ℝ => p.2) (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ) q :=
    hasFDerivAt_snd
  rw [h.fderiv]
  rfl

lemma pt_t_mul {f : (Fin n → ℝ) × ℝ → ℝ} {q : (Fin n → ℝ) × ℝ} (hf : DifferentiableAt ℝ f q) :
    pt (fun p => p.2 * f p) q = f q + q.2 * pt f q := by
  rw [pt_mul differentiableAt_snd hf, pt_snd, one_mul]

lemma box_t_mul {f : (Fin n → ℝ) × ℝ → ℝ} {q : (Fin n → ℝ) × ℝ} (hf : ContDiffAt ℝ ∞ f q) :
    C.box (fun p => p.2 * f p) q = q.2 * C.box f q := by
  have h1 : ∀ j : Fin n, pd j (fun p => p.2 * f p) =ᶠ[𝓝 q] fun p => p.2 * pd j f p := fun j => by
    have hf1 : ContDiffAt ℝ (1 : ℕ∞) f q := hf.of_le (by simp)
    filter_upwards [hf1.eventually (by simp)] with p hp
    rw [pd_mul differentiableAt_snd (hp.differentiableAt one_ne_zero), pd_snd, zero_mul, zero_add]
  have h2 : ∀ i j : Fin n, C.cov2 (fun p => p.2 * f p) q i j = q.2 * C.cov2 f q i j := fun i j => by
    unfold cov2 covCov cov1
    rw [pd_congr (h1 j), pd_mul differentiableAt_snd ((contDiffAt_pd hf).differentiableAt (by simp)),
      pd_snd, zero_mul, zero_add]
    have hsum : ∑ m, C.Γ q m i j * pd m (fun p => p.2 * f p) q =
        q.2 * ∑ m, C.Γ q m i j * pd m f q := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [pd_mul differentiableAt_snd (hf.differentiableAt (by simp)), pd_snd, zero_mul, zero_add]
      ring
    rw [hsum]; ring
  unfold box
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [h2 i j]; ring

/-- Chain rule for `∂_t (ψ ∘ f)`. -/
lemma pt_comp {ψ : ℝ → ℝ} {f : (Fin n → ℝ) × ℝ → ℝ} {q : (Fin n → ℝ) × ℝ}
    (hψ : DifferentiableAt ℝ ψ (f q)) (hf : DifferentiableAt ℝ f q) :
    pt (fun p => ψ (f p)) q = deriv ψ (f q) * pt f q := by
  unfold pt
  have hc := hψ.hasDerivAt.comp_hasFDerivAt q hf.hasFDerivAt
  change fderiv ℝ (ψ ∘ f) q (dirT n) = deriv ψ (f q) * fderiv ℝ f q (dirT n)
  rw [hc.fderiv]
  simp [smul_eq_mul]

/-- Chain rule for `∂_k (ψ ∘ f)`. -/
lemma pd_comp {ψ : ℝ → ℝ} {f : (Fin n → ℝ) × ℝ → ℝ} {q : (Fin n → ℝ) × ℝ}
    (hψ : DifferentiableAt ℝ ψ (f q)) (hf : DifferentiableAt ℝ f q) (k : Fin n) :
    pd k (fun p => ψ (f p)) q = deriv ψ (f q) * pd k f q := by
  unfold pd
  have hc := hψ.hasDerivAt.comp_hasFDerivAt q hf.hasFDerivAt
  change fderiv ℝ (ψ ∘ f) q (dirS k) = deriv ψ (f q) * fderiv ℝ f q (dirS k)
  rw [hc.fderiv]
  simp [smul_eq_mul]

/-- Chain rule for `∇_k (ψ ∘ f)`. -/
lemma cov1_comp {ψ : ℝ → ℝ} {f : (Fin n → ℝ) × ℝ → ℝ} {q : (Fin n → ℝ) × ℝ}
    (hψ : DifferentiableAt ℝ ψ (f q)) (hf : DifferentiableAt ℝ f q) (k : Fin n) :
    C.cov1 (fun p => ψ (f p)) q k = deriv ψ (f q) * C.cov1 f q k :=
  pd_comp hψ hf k

/-- Second-order chain rule for `□ (ψ ∘ f)`. -/
lemma box_comp {ψ : ℝ → ℝ} {f : (Fin n → ℝ) × ℝ → ℝ} {q : (Fin n → ℝ) × ℝ}
    (hψ : ContDiffAt ℝ 2 ψ (f q)) (hf : ContDiffAt ℝ ∞ f q) :
    C.box (fun p => ψ (f p)) q =
      deriv (deriv ψ) (f q) * (∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.cov1 f q k * C.cov1 f q l) +
      deriv ψ (f q) * C.box f q := by
  have hψ1 : ContDiffAt ℝ (1 : ℕ∞) ψ (f q) := by exact_mod_cast hψ.of_le (by norm_num)
  have hψ'_diff : DifferentiableAt ℝ (deriv ψ) (f q) := by
    have hfd : ContDiffAt ℝ (1 : ℕ∞) (fun x => fderiv ℝ ψ x 1) (f q) :=
      (hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have heq : deriv ψ = fun x => fderiv ℝ ψ x 1 := funext fun x => rfl
    rw [heq]
    exact hfd.differentiableAt one_ne_zero
  have hf1 : ContDiffAt ℝ (1 : ℕ∞) f q := hf.of_le (by simp)
  have hpd1 : ∀ l : Fin n, pd l (fun p => ψ (f p)) =ᶠ[𝓝 q] fun p => deriv ψ (f p) * pd l f p := fun l => by
    filter_upwards [hf.continuousAt.eventually (hψ1.eventually (by simp)), hf1.eventually (by simp)] with p hp1 hp2
    exact pd_comp (hp1.differentiableAt one_ne_zero) (hp2.differentiableAt one_ne_zero) l
  have hcov2 : ∀ k l : Fin n, C.cov2 (fun p => ψ (f p)) q k l =
      deriv (deriv ψ) (f q) * C.cov1 f q k * C.cov1 f q l + deriv ψ (f q) * C.cov2 f q k l := fun k l => by
    have hcomp_diff : DifferentiableAt ℝ (fun p => deriv ψ (f p)) q :=
      hψ'_diff.comp q (hf.differentiableAt (by simp))
    have hpd_dψ : pd k (fun p => deriv ψ (f p)) q = deriv (deriv ψ) (f q) * pd k f q :=
      pd_comp hψ'_diff (hf.differentiableAt (by simp)) k
    unfold cov2 covCov cov1
    rw [pd_congr (hpd1 l), pd_mul hcomp_diff ((contDiffAt_pd hf).differentiableAt (by simp)), hpd_dψ]
    have hsum : ∑ m, C.Γ q m k l * pd m (fun p => ψ (f p)) q =
        deriv ψ (f q) * ∑ m, C.Γ q m k l * pd m f q := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [pd_comp (hψ.differentiableAt (by norm_num)) (hf.differentiableAt (by simp)) m]; ring
    rw [hsum]; ring
  unfold box
  simp only [hcov2, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring

/-- `(∂_t - □)(ψ ∘ f)` identity (used in Eq. (4.10) for `ζ(F)`). -/
lemma parabolic_comp {ψ : ℝ → ℝ} {f : (Fin n → ℝ) × ℝ → ℝ} {q : (Fin n → ℝ) × ℝ}
    (hψ : ContDiffAt ℝ 2 ψ (f q)) (hf : ContDiffAt ℝ ∞ f q) :
    pt (fun p => ψ (f p)) q - C.box (fun p => ψ (f p)) q =
      deriv ψ (f q) * (pt f q - C.box f q) -
      deriv (deriv ψ) (f q) * (∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.cov1 f q k * C.cov1 f q l) := by
  rw [pt_comp (hψ.differentiableAt (by norm_num)) (hf.differentiableAt (by simp)), C.box_comp hψ hf]
  ring

/-! ### Proposition 9: Evolution of `χ₂` (pp. 1062–1063, Eqs. (4.1)–(4.3)) -/

/-- **Proposition 9** (§4, pp. 1062–1063, **Eqs. (4.1)–(4.3)**):
For `δ ≠ 0` and `F ≠ 0`, `χ₂ = t (β - θ) + δ F` evolves by
`(∂_t - □) χ₂ = ((β - θ)/(δ F) + F^{ij}(h²)_{ij} + c tr(Ḟ)) χ₂ + t (F^{ij,kl} + 2 b^{il} F^{jk} - F^{ij} F^{kl}/(δ F)) η_{ij} η_{kl} + t c R`. -/
theorem proposition_9 {δ : ℝ} {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω)
    (hδ : δ ≠ 0) (hF : C.Fval q ≠ 0) :
    pt (C.χ₂ δ) q - C.box (C.χ₂ δ) q =
      ((C.βVal q - C.θVal q) / (δ * C.Fval q) +
        (∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.h2Mat q i j) + c * C.trF q) * C.χ₂ δ q +
      q.2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (C.Fhess_c q i j k l + 2 * C.bMat q i l * C.Fup_c q j k -
          C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q)) * C.ηMat q i j * C.ηMat q k l) +
      q.2 * c * C.R_rem q := by
  have hδF : δ * C.Fval q ≠ 0 := mul_ne_zero hδ hF
  have hFs : ∀ a b, C.Fup_c q a b = C.Fup_c q b a := fun a b => by
    have := congrFun (congrFun (C.Fup_c_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have hbs : ∀ a b, C.bMat q a b = C.bMat q b a := fun a b => by
    have := congrFun (congrFun (C.bMat_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have hαs : ∀ a b, C.αMat q a b = C.αMat q b a := fun a b => by
    have := congrFun (congrFun (C.αMat_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have hγs : ∀ a b, C.γMat q a b = C.γMat q b a := fun a b => by
    have := congrFun (congrFun (C.γMat_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  -- Step 1: Split `(∂_t - □) χ₂ = (β - θ) + t (∂_t - □)(β - θ) + δ (∂_t - □) F`:
  have hsplit : pt (C.χ₂ δ) q - C.box (C.χ₂ δ) q =
      (C.βVal q - C.θVal q) + q.2 * ((pt C.βVal q - C.box C.βVal q) - (pt C.θVal q - C.box C.θVal q)) +
      δ * (pt C.Fval q - C.box C.Fval q) := by
    unfold χ₂
    have hdiff_sub : ContDiffAt ℝ ∞ (fun p => C.βVal p - C.θVal p) q :=
      (C.contDiffAt_βVal hq).sub (C.contDiffAt_θVal hq)
    rw [pt_add ((contDiffAt_snd.mul hdiff_sub).differentiableAt (by simp))
        ((contDiffAt_const.mul (C.contDiffAt_Fval hq)).differentiableAt (by simp)),
      C.box_add (contDiffAt_snd.mul hdiff_sub) (contDiffAt_const.mul (C.contDiffAt_Fval hq)),
      pt_t_mul (hdiff_sub.differentiableAt (by simp)), C.box_t_mul hdiff_sub,
      pt_sub ((C.contDiffAt_βVal hq).differentiableAt (by simp)) ((C.contDiffAt_θVal hq).differentiableAt (by simp)),
      C.box_sub (C.contDiffAt_βVal hq) (C.contDiffAt_θVal hq),
      pt_const_mul δ ((C.contDiffAt_Fval hq).differentiableAt (by simp)),
      C.box_const_mul δ (C.contDiffAt_Fval hq)]
    ring
  -- Step 2: Eq. (4.3) — combine `(β - θ) + δ (∂_t - □) F` using `F^{ij} η_{ij} = β - θ`:
  have hFη2 : ∑ i, ∑ j, ∑ k, ∑ l, C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q) * C.ηMat q i j * C.ηMat q k l =
      (C.βVal q - C.θVal q) ^ 2 / (δ * C.Fval q) := by
    rw [← C.Fup_contract_ηMat hq]
    have hsq : (∑ i, ∑ j, C.Fup_c q i j * C.ηMat q i j) ^ 2 / (δ * C.Fval q) =
        (∑ i, ∑ j, C.Fup_c q i j * C.ηMat q i j) * (∑ k, ∑ l, C.Fup_c q k l * C.ηMat q k l) / (δ * C.Fval q) := by ring
    rw [hsq]
    have hmul : (∑ i, ∑ j, C.Fup_c q i j * C.ηMat q i j) * (∑ k, ∑ l, C.Fup_c q k l * C.ηMat q k l) =
        ∑ i, ∑ j, ∑ k, ∑ l, C.Fup_c q i j * C.ηMat q i j * (C.Fup_c q k l * C.ηMat q k l) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
    rw [hmul, Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun l _ => by ring
  have heq_4_3 : (C.βVal q - C.θVal q) + δ * (pt C.Fval q - C.box C.Fval q) =
      (C.βVal q - C.θVal q) / (δ * C.Fval q) * C.χ₂ δ q +
      ((∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) + c * C.trF q) * (δ * C.Fval q) -
      q.2 * (∑ i, ∑ j, ∑ k, ∑ l, C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q) * C.ηMat q i j * C.ηMat q k l) := by
    have hdtF : pt C.Fval q - C.box C.Fval q =
        ((∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) + c * C.trF q) * C.Fval q := by
      rw [C.lemma_2_9 hq]; ring
    rw [hdtF, hFη2]; unfold χ₂
    field_simp [hδF]
    ring
  -- Step 3: Subtract Lemma 8 from Lemma 7 line by line ((A)-(A') through (E)-(E')):
  have hC_diff : (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.αMat q i j * C.αMat q k l) +
      (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q k l i j * (C.γMat q i j * C.γMat q k l - 2 * C.αMat q i j * C.γMat q k l)) =
      ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.ηMat q i j * C.ηMat q k l := by
    have hswap : ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q k l i j * (C.γMat q i j * C.γMat q k l - 2 * C.αMat q i j * C.γMat q k l) =
        ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * (C.γMat q i j * C.γMat q k l - 2 * C.αMat q i j * C.γMat q k l) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      unfold Fhess_c; rw [FhessComp_swap C.F (C.gMat_posDef hq) (C.hMat_posDef hq)]
    have hcross : ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * (C.αMat q i j * C.γMat q k l) =
        ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * (C.γMat q i j * C.αMat q k l) := by
      calc ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * (C.αMat q i j * C.γMat q k l)
          = ∑ k, ∑ l, ∑ i, ∑ j, C.Fhess_c q k l i j * (C.γMat q k l * C.αMat q i j) := by
            calc ∑ i, ∑ j, ∑ k, ∑ l, _ = ∑ i, ∑ k, ∑ j, ∑ l, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ k, ∑ i, ∑ j, ∑ l, _ := Finset.sum_comm
              _ = ∑ k, ∑ i, ∑ l, ∑ j, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ k, ∑ l, ∑ i, ∑ j, _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
                  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                    unfold Fhess_c; rw [FhessComp_swap C.F (C.gMat_posDef hq) (C.hMat_posDef hq)]; ring
        _ = _ := rfl
    rw [hswap]
    unfold ηMat; simp only [Matrix.sub_apply]
    have hexp : ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * (C.αMat q i j - C.γMat q i j) * (C.αMat q k l - C.γMat q k l) =
        (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.αMat q i j * C.αMat q k l) +
        (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * (C.γMat q i j * C.γMat q k l)) -
        (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * (C.αMat q i j * C.γMat q k l)) -
        (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * (C.γMat q i j * C.αMat q k l)) := by
      have ht : ∀ i j k l, C.Fhess_c q i j k l * (C.αMat q i j - C.γMat q i j) * (C.αMat q k l - C.γMat q k l) =
          C.Fhess_c q i j k l * C.αMat q i j * C.αMat q k l +
          C.Fhess_c q i j k l * (C.γMat q i j * C.γMat q k l) -
          C.Fhess_c q i j k l * (C.αMat q i j * C.γMat q k l) -
          C.Fhess_c q i j k l * (C.γMat q i j * C.αMat q k l) := fun _ _ _ _ => by ring
      simp only [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hsplit2 : ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * (C.γMat q i j * C.γMat q k l - 2 * C.αMat q i j * C.γMat q k l) =
        (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * (C.γMat q i j * C.γMat q k l)) -
        2 * (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * (C.αMat q i j * C.γMat q k l)) := by
      have ht : ∀ i j k l, C.Fhess_c q i j k l * (C.γMat q i j * C.γMat q k l - 2 * C.αMat q i j * C.γMat q k l) =
          C.Fhess_c q i j k l * (C.γMat q i j * C.γMat q k l) -
          2 * (C.Fhess_c q i j k l * (C.αMat q i j * C.γMat q k l)) := fun _ _ _ _ => by ring
      simp only [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hsplit2, ← hcross]; ring
  have hD_diff : 2 * (∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k *
        (2 * C.cov2 C.Fval q i j * (C.Fval q * C.h2Mat q k l) +
         (C.Fval q * C.h2Mat q i j) * (C.Fval q * C.h2Mat q k l))) +
      2 * (∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k *
        (C.γMat q i j * C.γMat q k l - 2 * C.αMat q i j * C.γMat q k l +
         C.cov2 C.Fval q i j * C.cov2 C.Fval q k l)) =
      ∑ i, ∑ j, ∑ k, ∑ l, 2 * C.bMat q i l * C.Fup_c q j k * C.ηMat q i j * C.ηMat q k l := by
    -- Symmetry of `b^{il} F^{jk}` under `(i,j) ↔ (l,k)`:
    have hsym_bF : ∀ (A B : Matrix (Fin n) (Fin n) ℝ), Aᵀ = A → Bᵀ = B →
        ∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * (A i j * B k l) =
        ∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * (B i j * A k l) := fun A B hAs hBs => by
      have hA : ∀ a b, A b a = A a b := fun a b => by
        have := congrFun (congrFun hAs a) b; simpa [Matrix.transpose_apply] using this
      have hB : ∀ a b, B b a = B a b := fun a b => by
        have := congrFun (congrFun hBs a) b; simpa [Matrix.transpose_apply] using this
      calc ∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * (A i j * B k l)
          = ∑ l, ∑ k, ∑ j, ∑ i, C.bMat q l i * C.Fup_c q k j * (B l k * A j i) := by
            calc ∑ i, ∑ j, ∑ k, ∑ l, _
                = ∑ i, ∑ j, ∑ l, ∑ k, _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
              _ = ∑ i, ∑ l, ∑ j, ∑ k, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ l, ∑ i, ∑ j, ∑ k, _ := Finset.sum_comm
              _ = ∑ l, ∑ i, ∑ k, ∑ j, _ := Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ l, ∑ k, ∑ i, ∑ j, _ := Finset.sum_congr rfl fun l _ => Finset.sum_comm
              _ = ∑ l, ∑ k, ∑ j, ∑ i, _ := Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ =>
                  Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
                    rw [hbs i l, hFs j k, hA j i, hB l k]; ring
        _ = _ := rfl
    have hD2F_sym : (Matrix.of fun i j => C.cov2 C.Fval q i j)ᵀ = Matrix.of fun i j => C.cov2 C.Fval q i j := by
      ext a b; simp [Matrix.transpose_apply, C.cov2_symm ((C.contDiffAt_Fval hq).of_le (by simp))]
    have hFh2_sym : (Matrix.of fun i j => C.Fval q * C.h2Mat q i j)ᵀ = Matrix.of fun i j => C.Fval q * C.h2Mat q i j := by
      ext a b
      have h2 := congrFun (congrFun (C.h2Mat_symm hq) a) b
      simpa [Matrix.transpose_apply] using congrArg (C.Fval q * ·) h2
    have hα_exp : ∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * (C.αMat q i j * C.αMat q k l) =
        ∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k *
          (C.cov2 C.Fval q i j * C.cov2 C.Fval q k l +
           2 * C.cov2 C.Fval q i j * (C.Fval q * C.h2Mat q k l) +
           (C.Fval q * C.h2Mat q i j) * (C.Fval q * C.h2Mat q k l)) := by
      have hcross1 := hsym_bF (Matrix.of fun i j => C.cov2 C.Fval q i j)
        (Matrix.of fun i j => C.Fval q * C.h2Mat q i j) hD2F_sym hFh2_sym
      simp only [Matrix.of_apply] at hcross1
      have h1 : ∀ i j k l, C.bMat q i l * C.Fup_c q j k * (C.αMat q i j * C.αMat q k l) =
          C.bMat q i l * C.Fup_c q j k * (C.cov2 C.Fval q i j * C.cov2 C.Fval q k l) +
          C.bMat q i l * C.Fup_c q j k * (C.cov2 C.Fval q i j * (C.Fval q * C.h2Mat q k l)) +
          C.bMat q i l * C.Fup_c q j k * ((C.Fval q * C.h2Mat q i j) * C.cov2 C.Fval q k l) +
          C.bMat q i l * C.Fup_c q j k * ((C.Fval q * C.h2Mat q i j) * (C.Fval q * C.h2Mat q k l)) := fun i j k l => by
        unfold αMat; simp only [Matrix.of_apply]; ring
      have h2 : ∀ i j k l, C.bMat q i l * C.Fup_c q j k *
            (C.cov2 C.Fval q i j * C.cov2 C.Fval q k l +
             2 * C.cov2 C.Fval q i j * (C.Fval q * C.h2Mat q k l) +
             (C.Fval q * C.h2Mat q i j) * (C.Fval q * C.h2Mat q k l)) =
          C.bMat q i l * C.Fup_c q j k * (C.cov2 C.Fval q i j * C.cov2 C.Fval q k l) +
          2 * (C.bMat q i l * C.Fup_c q j k * (C.cov2 C.Fval q i j * (C.Fval q * C.h2Mat q k l))) +
          C.bMat q i l * C.Fup_c q j k * ((C.Fval q * C.h2Mat q i j) * (C.Fval q * C.h2Mat q k l)) := fun _ _ _ _ => by ring
      simp only [h1, h2, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith [hcross1]
    have hη_exp : ∑ i, ∑ j, ∑ k, ∑ l, 2 * C.bMat q i l * C.Fup_c q j k * C.ηMat q i j * C.ηMat q k l =
        2 * (∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k *
          (C.αMat q i j * C.αMat q k l - 2 * C.αMat q i j * C.γMat q k l + C.γMat q i j * C.γMat q k l)) := by
      have hcross2 := hsym_bF (C.αMat q) (C.γMat q) (C.αMat_symm hq) (C.γMat_symm hq)
      have h1 : ∀ i j k l, 2 * C.bMat q i l * C.Fup_c q j k * C.ηMat q i j * C.ηMat q k l =
          2 * (C.bMat q i l * C.Fup_c q j k * (C.αMat q i j * C.αMat q k l)) -
          2 * (C.bMat q i l * C.Fup_c q j k * (C.αMat q i j * C.γMat q k l)) -
          2 * (C.bMat q i l * C.Fup_c q j k * (C.γMat q i j * C.αMat q k l)) +
          2 * (C.bMat q i l * C.Fup_c q j k * (C.γMat q i j * C.γMat q k l)) := fun i j k l => by
        unfold ηMat; simp only [Matrix.sub_apply]; ring
      have h2 : ∀ i j k l, C.bMat q i l * C.Fup_c q j k *
            (C.αMat q i j * C.αMat q k l - 2 * C.αMat q i j * C.γMat q k l + C.γMat q i j * C.γMat q k l) =
          C.bMat q i l * C.Fup_c q j k * (C.αMat q i j * C.αMat q k l) -
          2 * (C.bMat q i l * C.Fup_c q j k * (C.αMat q i j * C.γMat q k l)) +
          C.bMat q i l * C.Fup_c q j k * (C.γMat q i j * C.γMat q k l) := fun _ _ _ _ => by ring
      simp only [h1, h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith [hcross2]
    rw [hη_exp]
    have hsplit_r : ∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k *
          (C.αMat q i j * C.αMat q k l - 2 * C.αMat q i j * C.γMat q k l + C.γMat q i j * C.γMat q k l) =
        (∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k * (C.αMat q i j * C.αMat q k l)) +
        (∑ i, ∑ j, ∑ k, ∑ l, C.bMat q i l * C.Fup_c q j k *
          (C.γMat q i j * C.γMat q k l - 2 * C.αMat q i j * C.γMat q k l)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ => by ring
    rw [hsplit_r, hα_exp, ← mul_add]
    refine congrArg (2 * ·) ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => by ring
  have hβθ : (pt C.βVal q - C.box C.βVal q) - (pt C.θVal q - C.box C.θVal q) =
      ((∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) + c * C.trF q) * (C.βVal q - C.θVal q) +
      (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.ηMat q i j * C.ηMat q k l) +
      (∑ i, ∑ j, ∑ k, ∑ l, 2 * C.bMat q i l * C.Fup_c q j k * C.ηMat q i j * C.ηMat q k l) +
      c * C.R_rem q := by
    rw [C.lemma_7 hq, C.lemma_8 hq]; unfold R_rem
    have hA : ((∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) + c * C.trF q) * C.βVal q -
        ((∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) + c * C.trF q) * C.θVal q =
        ((∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) + c * C.trF q) * (C.βVal q - C.θVal q) := by ring
    have hE : c * C.R_β q - c * C.R_θ q = c * (C.R_β q - C.R_θ q) := by ring
    linarith [hA, hC_diff, hD_diff, hE]
  -- Step 4: Combine everything into Eq. (4.1)!
  have hη_comb : ∑ i, ∑ j, ∑ k, ∑ l,
        (C.Fhess_c q i j k l + 2 * C.bMat q i l * C.Fup_c q j k -
          C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q)) * C.ηMat q i j * C.ηMat q k l =
      (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.ηMat q i j * C.ηMat q k l) +
      (∑ i, ∑ j, ∑ k, ∑ l, 2 * C.bMat q i l * C.Fup_c q j k * C.ηMat q i j * C.ηMat q k l) -
      (∑ i, ∑ j, ∑ k, ∑ l, C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q) * C.ηMat q i j * C.ηMat q k l) := by
    have ht : ∀ i j k l, (C.Fhess_c q i j k l + 2 * C.bMat q i l * C.Fup_c q j k -
          C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q)) * C.ηMat q i j * C.ηMat q k l =
        C.Fhess_c q i j k l * C.ηMat q i j * C.ηMat q k l +
        2 * C.bMat q i l * C.Fup_c q j k * C.ηMat q i j * C.ηMat q k l -
        C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q) * C.ηMat q i j * C.ηMat q k l := fun _ _ _ _ => by ring
    simp only [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hχ₂_id : q.2 * (C.βVal q - C.θVal q) + δ * C.Fval q = C.χ₂ δ q := rfl
  rw [hsplit, hβθ, hη_comb]
  have hlin1 : q.2 * (((∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) + c * C.trF q) * (C.βVal q - C.θVal q)) +
      ((∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) + c * C.trF q) * (δ * C.Fval q) =
      ((∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) + c * C.trF q) * C.χ₂ δ q := by
    rw [← hχ₂_id]; ring
  have hlin2 : q.2 * (((∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) + c * C.trF q) * (C.βVal q - C.θVal q) +
        (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.ηMat q i j * C.ηMat q k l) +
        (∑ i, ∑ j, ∑ k, ∑ l, 2 * C.bMat q i l * C.Fup_c q j k * C.ηMat q i j * C.ηMat q k l) +
        c * C.R_rem q) =
      q.2 * (((∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) + c * C.trF q) * (C.βVal q - C.θVal q)) +
      q.2 * (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.ηMat q i j * C.ηMat q k l) +
      q.2 * (∑ i, ∑ j, ∑ k, ∑ l, 2 * C.bMat q i l * C.Fup_c q j k * C.ηMat q i j * C.ηMat q k l) +
      q.2 * c * C.R_rem q := by ring
  have hlin3 : ((C.βVal q - C.θVal q) / (δ * C.Fval q) +
        (∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) + c * C.trF q) * C.χ₂ δ q =
      (C.βVal q - C.θVal q) / (δ * C.Fval q) * C.χ₂ δ q +
      ((∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) + c * C.trF q) * C.χ₂ δ q := by ring
  have hlin4 : q.2 * ((∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.ηMat q i j * C.ηMat q k l) +
        (∑ i, ∑ j, ∑ k, ∑ l, 2 * C.bMat q i l * C.Fup_c q j k * C.ηMat q i j * C.ηMat q k l) -
        (∑ i, ∑ j, ∑ k, ∑ l, C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q) * C.ηMat q i j * C.ηMat q k l)) =
      q.2 * (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.ηMat q i j * C.ηMat q k l) +
      q.2 * (∑ i, ∑ j, ∑ k, ∑ l, 2 * C.bMat q i l * C.Fup_c q j k * C.ηMat q i j * C.ηMat q k l) -
      q.2 * (∑ i, ∑ j, ∑ k, ∑ l, C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q) * C.ηMat q i j * C.ηMat q k l) := by ring
  linarith [heq_4_3, hlin1, hlin2, hlin3, hlin4]

/-! ### Lemma 10: Remainder `R` when `F = φ(H)` (p. 1064, Eqs. (4.4)–(4.8)) -/

/-- **Lemma 10** (§4, p. 1064, **Eqs. (4.4)–(4.8)**):
When `F = φ(H)` is a smooth scalar function of the mean curvature `H` with `φ'(H) ≠ 0`,
the remainder `R = R_β - R_θ` simplifies to Eq. (4.4). -/
theorem lemma_10 (hn : 1 ≤ n) (φ : ℝ → ℝ) (hφ : ContDiffOn ℝ ∞ φ (Set.Ioi 0))
    (hF_eq : C.F = scalarMeanCurvOp n hn φ hφ)
    {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω)
    (hφ'_ne : deriv φ (C.Hval q) ≠ 0) :
    C.R_rem q =
      2 * (n : ℝ) * deriv (deriv φ) (C.Hval q) * C.Fval q / deriv φ (C.Hval q) *
        (C.βVal q - C.θVal q) -
      (n : ℝ) * deriv (deriv φ) (C.Hval q) * (C.Fval q) ^ 2 / deriv φ (C.Hval q) *
        (∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.h2Mat q i j) +
      2 * (C.Fval q) ^ 2 * deriv φ (C.Hval q) * C.Hval q +
      (n : ℝ) * (2 * deriv (deriv φ) (C.Hval q) / deriv φ (C.Hval q) -
        (deriv (deriv φ) (C.Hval q)) ^ 2 * C.Fval q / (deriv φ (C.Hval q)) ^ 3 +
        deriv (deriv (deriv φ)) (C.Hval q) * C.Fval q / (deriv φ (C.Hval q)) ^ 2) *
        (∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) +
      (deriv φ (C.Hval q) * C.Hval q + C.Fval q) *
        (∑ i : Fin n, ∑ j : Fin n, (C.bMat q * C.gMat q * C.bMat q) i j *
          C.cov1 C.Fval q i * C.cov1 C.Fval q j) -
      2 * deriv φ (C.Hval q) * C.θVal q := by
  have hH_pos : ∀ p ∈ C.Ω, 0 < C.Hval p := fun p hp => by
    obtain ⟨P, Q, κ, hκ, hQP, _, _, _, hW⟩ :=
      exists_simultaneous_diagonalization (C.gMat_posDef hp) (C.hMat_posDef hp)
    unfold Hval hMix ginv
    rw [hW, Matrix.trace_mul_comm _ Q, ← Matrix.mul_assoc, hQP, Matrix.one_mul, Matrix.trace_diagonal]
    exact Finset.sum_pos (fun i _ => hκ i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hH_sm : ContDiffAt ℝ ∞ C.Hval q := C.contDiffAt_Hval hq
  have hφ_sm : ContDiffAt ℝ ∞ φ (C.Hval q) := hφ.contDiffAt (isOpen_Ioi.mem_nhds (hH_pos q hq))
  have hφ'_sm : ContDiffAt ℝ ∞ (deriv φ) (C.Hval q) :=
    (hφ.deriv_of_isOpen isOpen_Ioi (by simp)).contDiffAt (isOpen_Ioi.mem_nhds (hH_pos q hq))
  have hF_ev : C.Fval =ᶠ[𝓝 q] fun p => φ (C.Hval p) := by
    filter_upwards [C.isOpen_Ω.mem_nhds hq] with p hp
    unfold Fval; rw [hF_eq, scalarMeanCurvOp_bilinVal hn φ hφ (C.hMat_symm hp)]; rfl
  have htr_ev : C.trF =ᶠ[𝓝 q] fun p => (n : ℝ) * deriv φ (C.Hval p) := by
    filter_upwards [C.isOpen_Ω.mem_nhds hq] with p hp
    unfold trF; rw [hF_eq, scalarMeanCurvOp_trFdot hn φ hφ (C.gMat_posDef hp) (C.hMat_posDef hp)]; rfl
  have hFup_q : ∀ i j, C.Fup_c q i j = deriv φ (C.Hval q) * C.ginv q i j := fun i j => by
    unfold Fup_c; rw [hF_eq, scalarMeanCurvOp_Fup hn φ hφ (C.gMat_posDef hq) (C.hMat_posDef hq)]; rfl
  have hFhess_q : ∀ i j k l, C.Fhess_c q i j k l =
      deriv (deriv φ) (C.Hval q) * C.ginv q i j * C.ginv q k l := fun i j k l => by
    unfold Fhess_c; rw [hF_eq, scalarMeanCurvOp_FhessComp hn φ hφ (C.gMat_posDef hq) (C.hMat_posDef hq)]; rfl
  have hgi_s : ∀ a b, C.ginv q a b = C.ginv q b a := fun a b => by
    have := congrFun (congrFun (C.ginv_symm (q := q)) b) a; simpa [Matrix.transpose_apply] using this
  have hgs : ∀ a b, C.gMat q a b = C.gMat q b a := fun a b => by
    have := congrFun (congrFun (C.gMat_symm q) b) a; simpa [Matrix.transpose_apply] using this
  have hhs : ∀ a b, C.hMat q a b = C.hMat q b a := fun a b => by
    have := congrFun (congrFun (C.hMat_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have hg_tr : ∑ k : Fin n, ∑ l : Fin n, C.ginv q k l * C.gMat q k l = (n : ℝ) := by
    have hmul : C.ginv q * C.gMat q = 1 := Matrix.nonsing_inv_mul _ (C.gMat_det_isUnit hq)
    calc ∑ k, ∑ l, C.ginv q k l * C.gMat q k l
        = (C.ginv q * C.gMat q).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hgs k l]
      _ = (n : ℝ) := by rw [hmul, Matrix.trace_one, Fintype.card_fin]
  -- Gradient relation `∇_k F = φ'(H) ∇_k H`:
  have hcov1_F : ∀ k, C.cov1 C.Fval q k = deriv φ (C.Hval q) * C.cov1 C.Hval q k := fun k => by
    unfold cov1; rw [pd_congr hF_ev]
    exact C.cov1_comp (hφ_sm.differentiableAt (by simp)) (hH_sm.differentiableAt (by simp)) k
  have hcov1_H : ∀ k, C.cov1 C.Hval q k = C.cov1 C.Fval q k / deriv φ (C.Hval q) := fun k => by
    rw [hcov1_F k]; field_simp [hφ'_ne]
  -- `□ F = φ''(H) F^{kl} ∇_k H ∇_l H + φ'(H) □ H` ⇒ `□ H = (□ F) / φ'(H) - φ''(H) / φ'(H)^3 * F^{kl} ∇_k F ∇_l F`:
  have hbox_F : C.box C.Fval q =
      deriv (deriv φ) (C.Hval q) / (deriv φ (C.Hval q)) ^ 2 *
        (∑ k, ∑ l, C.Fup_c q k l * C.cov1 C.Fval q k * C.cov1 C.Fval q l) +
      deriv φ (C.Hval q) * C.box C.Hval q := by
    have hcongr : C.box C.Fval q = C.box (fun p => φ (C.Hval p)) q := by
      unfold box cov2 covCov cov1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hpd1 : ∀ m, pd m C.Fval =ᶠ[𝓝 q] pd m (fun p => φ (C.Hval p)) := fun m => by
        filter_upwards [hF_ev.eventuallyEq_nhds] with p hp; exact pd_congr hp
      rw [pd_congr (hpd1 j)]; congr 1; congr 1
      refine Finset.sum_congr rfl fun m _ => by rw [pd_congr hF_ev]
    rw [hcongr, C.box_comp (hφ_sm.of_le (by simp)) hH_sm]
    refine congrArg (· + deriv φ (C.Hval q) * C.box C.Hval q) ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by
      rw [hcov1_H k, hcov1_H l]; field_simp [hφ'_ne]
  -- Eq. (4.5): `□ tr(Ḟ) = n φ''/φ' □ F + n (φ'''/φ'² - φ''²/φ'³) F^{kl} ∇_k F ∇_l F`:
  have heq_4_5 : C.box C.trF q =
      (n : ℝ) * deriv (deriv φ) (C.Hval q) / deriv φ (C.Hval q) * C.box C.Fval q +
      (n : ℝ) * (deriv (deriv (deriv φ)) (C.Hval q) / (deriv φ (C.Hval q)) ^ 2 -
        (deriv (deriv φ) (C.Hval q)) ^ 2 / (deriv φ (C.Hval q)) ^ 3) *
        (∑ k, ∑ l, C.Fup_c q k l * C.cov1 C.Fval q k * C.cov1 C.Fval q l) := by
    have hcongr : C.box C.trF q = C.box (fun p => (n : ℝ) * deriv φ (C.Hval p)) q := by
      unfold box cov2 covCov cov1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hpd1 : ∀ m, pd m C.trF =ᶠ[𝓝 q] pd m (fun p => (n : ℝ) * deriv φ (C.Hval p)) := fun m => by
        filter_upwards [htr_ev.eventuallyEq_nhds] with p hp; exact pd_congr hp
      rw [pd_congr (hpd1 j)]; congr 1; congr 1
      refine Finset.sum_congr rfl fun m _ => by rw [pd_congr htr_ev]
    have hφ'H_sm : ContDiffAt ℝ ∞ (fun p => deriv φ (C.Hval p)) q := hφ'_sm.comp q hH_sm
    rw [hcongr, C.box_const_mul (n : ℝ) hφ'H_sm, C.box_comp (hφ'_sm.of_le (by simp)) hH_sm]
    have hbox_H : C.box C.Hval q =
        C.box C.Fval q / deriv φ (C.Hval q) -
        deriv (deriv φ) (C.Hval q) / (deriv φ (C.Hval q)) ^ 3 *
          (∑ k, ∑ l, C.Fup_c q k l * C.cov1 C.Fval q k * C.cov1 C.Fval q l) := by
      have h1 := hbox_F
      field_simp [hφ'_ne] at h1 ⊢
      linarith
    have hgradH : ∑ k, ∑ l, C.Fup_c q k l * C.cov1 C.Hval q k * C.cov1 C.Hval q l =
        (∑ k, ∑ l, C.Fup_c q k l * C.cov1 C.Fval q k * C.cov1 C.Fval q l) / (deriv φ (C.Hval q)) ^ 2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun l _ => by
        rw [hcov1_H k, hcov1_H l]; field_simp [hφ'_ne]
    rw [hbox_H, hgradH]
    field_simp [hφ'_ne]
    ring
  -- Eq. (4.6) + `α_{ij}` part: `F^{ij,kl} g_{kl} α_{ij} = n φ''/φ' * β`:
  have heq_4_6 : ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.gMat q k l * C.αMat q i j =
      (n : ℝ) * deriv (deriv φ) (C.Hval q) / deriv φ (C.Hval q) * C.βVal q := by
    simp_rw [hFhess_q]
    have h1 : ∀ i j, ∑ k, ∑ l, deriv (deriv φ) (C.Hval q) * C.ginv q i j * C.ginv q k l * C.gMat q k l * C.αMat q i j =
        (n : ℝ) * deriv (deriv φ) (C.Hval q) / deriv φ (C.Hval q) * (C.Fup_c q i j * C.αMat q i j) := fun i j => by
      have hpull : ∑ k, ∑ l, deriv (deriv φ) (C.Hval q) * C.ginv q i j * C.ginv q k l * C.gMat q k l * C.αMat q i j =
          (deriv (deriv φ) (C.Hval q) * C.ginv q i j * C.αMat q i j) * ∑ k, ∑ l, C.ginv q k l * C.gMat q k l := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      rw [hpull, hg_tr, hFup_q i j]; field_simp [hφ'_ne]
    simp_rw [h1]
    unfold βVal
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  -- `γ_{kl}` part: `F^{ij,kl} g_{ij} γ_{kl} = n φ''/φ' * θ`:
  have hγ_part : ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.gMat q i j * C.γMat q k l =
      (n : ℝ) * deriv (deriv φ) (C.Hval q) / deriv φ (C.Hval q) * C.θVal q := by
    simp_rw [hFhess_q]
    rw [← C.Fup_contract_γMat hq]
    calc ∑ i, ∑ j, ∑ k, ∑ l, deriv (deriv φ) (C.Hval q) * C.ginv q i j * C.ginv q k l * C.gMat q i j * C.γMat q k l
        = (∑ i, ∑ j, C.ginv q i j * C.gMat q i j) *
            ∑ k, ∑ l, deriv (deriv φ) (C.Hval q) * C.ginv q k l * C.γMat q k l := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      _ = (n : ℝ) * deriv (deriv φ) (C.Hval q) / deriv φ (C.Hval q) *
            ∑ k, ∑ l, C.Fup_c q k l * C.γMat q k l := by
          rw [hg_tr, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by rw [hFup_q k l]; field_simp [hφ'_ne]
  -- Eq. (4.7): `2 F^{kl} ∇_k tr(Ḟ) ∇_l F = 2 n φ''/φ' * F^{kl} ∇_k F ∇_l F`:
  have heq_4_7 : 2 * (∑ k, ∑ l, C.Fup_c q k l * C.cov1 C.trF q k * C.cov1 C.Fval q l) =
      2 * (n : ℝ) * deriv (deriv φ) (C.Hval q) / deriv φ (C.Hval q) *
        (∑ k, ∑ l, C.Fup_c q k l * C.cov1 C.Fval q k * C.cov1 C.Fval q l) := by
    have hcov1_tr : ∀ k, C.cov1 C.trF q k =
        (n : ℝ) * deriv (deriv φ) (C.Hval q) / deriv φ (C.Hval q) * C.cov1 C.Fval q k := fun k => by
      have hφ'H_diff : DifferentiableAt ℝ (fun p => deriv φ (C.Hval p)) q :=
        (hφ'_sm.comp q hH_sm).differentiableAt (by simp)
      unfold cov1; rw [pd_congr htr_ev, pd_const_mul (n : ℝ) hφ'H_diff]
      rw [pd_comp (hφ'_sm.differentiableAt (by simp)) (hH_sm.differentiableAt (by simp)) k]
      change (n : ℝ) * (deriv (deriv φ) (C.Hval q) * C.cov1 C.Hval q k) = _
      rw [hcov1_H k]
      change (n : ℝ) * (deriv (deriv φ) (C.Hval q) * (pd k C.Fval q / deriv φ (C.Hval q))) = _
      field_simp [hφ'_ne]
    simp_rw [hcov1_tr]
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
  -- `F^{ij} h_{ij} = φ'(H) H` and `(b g)_{jk} F^{kl} ∇_l F ∇_j F = φ'(H) θ`:
  have hFh : ∑ i, ∑ j, C.Fup_c q i j * C.hMat q i j = deriv φ (C.Hval q) * C.Hval q := by
    simp_rw [hFup_q]
    unfold Hval hMix
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hhs i j]; ring
  have hbgF : ∑ k, ∑ l, ∑ j, (C.bMat q * C.gMat q) j k * C.Fup_c q k l * C.cov1 C.Fval q l * C.cov1 C.Fval q j =
      deriv φ (C.Hval q) * C.θVal q := by
    have hmul : C.bMat q * C.gMat q * C.ginv q = C.bMat q := by
      unfold ginv; rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (C.gMat_det_isUnit hq), Matrix.mul_one]
    have h1 : ∀ l j, ∑ k, (C.bMat q * C.gMat q) j k * C.ginv q k l = C.bMat q j l := fun l j => by
      simpa [Matrix.mul_apply] using congrFun (congrFun hmul j) l
    simp_rw [hFup_q]
    unfold θVal
    calc ∑ k, ∑ l, ∑ j, (C.bMat q * C.gMat q) j k * (deriv φ (C.Hval q) * C.ginv q k l) * C.cov1 C.Fval q l * C.cov1 C.Fval q j
        = deriv φ (C.Hval q) * ∑ j, ∑ l, (∑ k, (C.bMat q * C.gMat q) j k * C.ginv q k l) * C.cov1 C.Fval q j * C.cov1 C.Fval q l := by
          rw [Finset.mul_sum]
          calc ∑ k, ∑ l, ∑ j, _ = ∑ k, ∑ j, ∑ l, _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
            _ = ∑ j, ∑ k, ∑ l, _ := Finset.sum_comm
            _ = ∑ j, ∑ l, ∑ k, _ := Finset.sum_congr rfl fun j _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun j _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
                rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by simp_rw [h1]
  -- Assemble `R_rem = R_β - R_θ` and substitute `C.box C.Fval q = C.βVal q - C.Fval q * ∑ F^{ij} (h²)_{ij}`!
  unfold R_rem R_β R_θ
  rw [heq_4_5, heq_4_6, hγ_part, heq_4_7, hFh, hbgF]
  have hbox_β : C.box C.Fval q = C.βVal q - C.Fval q * ∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j := by
    linarith [C.βVal_eq (q := q)]
  rw [hbox_β]
  ring

/-! ### Lemma 11: Evolution of `χ₃ = χ₂ + c t ζ(F)` when `F = φ(H)` (p. 1065, Eqs. (4.9)–(4.10)) -/

/-- **Lemma 11** (§4, p. 1065, **Eqs. (4.9)–(4.10)**):
When `F = φ(H)` with `φ'(H) ≠ 0`, `δ ≠ 0`, `F ≠ 0`, and `ζ` is smooth at `F`,
`χ₃ = χ₂ + c t ζ(F)` satisfies Eq. (4.9). -/
theorem lemma_11 (hn : 1 ≤ n) (φ : ℝ → ℝ) (hφ : ContDiffOn ℝ ∞ φ (Set.Ioi 0))
    (hF_eq : C.F = scalarMeanCurvOp n hn φ hφ)
    {δ : ℝ} {ζ : ℝ → ℝ} {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω)
    (hδ : δ ≠ 0) (hF : C.Fval q ≠ 0)
    (hφ'_ne : deriv φ (C.Hval q) ≠ 0)
    (hζ : ContDiffAt ℝ ∞ ζ (C.Fval q)) :
    pt (C.χ₃ δ ζ) q - C.box (C.χ₃ δ ζ) q =
      ((C.βVal q - C.θVal q) / (δ * C.Fval q) +
        (∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.h2Mat q i j) + c * C.trF q) * C.χ₂ δ q +
      c * ζ (C.Fval q) +
      q.2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (C.Fhess_c q i j k l + 2 * C.bMat q i l * C.Fup_c q j k -
          C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q)) * C.ηMat q i j * C.ηMat q k l) +
      c * q.2 *
        (2 * (n : ℝ) * deriv (deriv φ) (C.Hval q) * C.Fval q / deriv φ (C.Hval q) *
            (C.βVal q - C.θVal q) +
          (deriv ζ (C.Fval q) - (n : ℝ) * deriv (deriv φ) (C.Hval q) * C.Fval q / deriv φ (C.Hval q)) *
            (∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.h2Mat q i j) * C.Fval q +
          c * deriv ζ (C.Fval q) * C.trF q * C.Fval q +
          2 * (C.Fval q) ^ 2 * deriv φ (C.Hval q) * C.Hval q +
          ((n : ℝ) * (2 * deriv (deriv φ) (C.Hval q) / deriv φ (C.Hval q) -
              (deriv (deriv φ) (C.Hval q)) ^ 2 * C.Fval q / (deriv φ (C.Hval q)) ^ 3 +
              deriv (deriv (deriv φ)) (C.Hval q) * C.Fval q / (deriv φ (C.Hval q)) ^ 2) -
            deriv (deriv ζ) (C.Fval q)) *
            (∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) +
          (deriv φ (C.Hval q) * C.Hval q + C.Fval q) *
            (∑ i : Fin n, ∑ j : Fin n, (C.bMat q * C.gMat q * C.bMat q) i j *
              C.cov1 C.Fval q i * C.cov1 C.Fval q j) -
          2 * deriv φ (C.Hval q) * C.θVal q) := by
  have hζF_sm : ContDiffAt ℝ ∞ (fun p => ζ (C.Fval p)) q := hζ.comp q (C.contDiffAt_Fval hq)
  -- Split `(∂_t - □) χ₃ = (∂_t - □) χ₂ + c ζ(F) + c t (∂_t - □)(ζ ∘ F)`:
  have hsplit : pt (C.χ₃ δ ζ) q - C.box (C.χ₃ δ ζ) q =
      (pt (C.χ₂ δ) q - C.box (C.χ₂ δ) q) +
      c * ζ (C.Fval q) +
      c * q.2 * (pt (fun p => ζ (C.Fval p)) q - C.box (fun p => ζ (C.Fval p)) q) := by
    unfold χ₃
    have hfun : (fun p => C.χ₂ δ p + c * p.2 * ζ (C.Fval p)) =
        fun p => C.χ₂ δ p + c * (p.2 * ζ (C.Fval p)) := funext fun p => by ring
    rw [hfun,
      pt_add ((C.contDiffAt_χ₂ δ hq).differentiableAt (by simp))
        ((contDiffAt_const.mul (contDiffAt_snd.mul hζF_sm)).differentiableAt (by simp)),
      C.box_add (C.contDiffAt_χ₂ δ hq) (contDiffAt_const.mul (contDiffAt_snd.mul hζF_sm)),
      pt_const_mul c ((contDiffAt_snd.mul hζF_sm).differentiableAt (by simp)),
      C.box_const_mul c (contDiffAt_snd.mul hζF_sm),
      pt_t_mul (hζF_sm.differentiableAt (by simp)), C.box_t_mul hζF_sm]
    ring
  -- Eq. (4.10): `(∂_t - □)(ζ ∘ F) = ζ'(F)(F F^{ij}(h²)_{ij} + c F tr(Ḟ)) - ζ''(F) F^{kl} ∇_k F ∇_l F`:
  have heq_4_10 : pt (fun p => ζ (C.Fval p)) q - C.box (fun p => ζ (C.Fval p)) q =
      deriv ζ (C.Fval q) * C.Fval q * (∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) +
      c * deriv ζ (C.Fval q) * C.trF q * C.Fval q -
      deriv (deriv ζ) (C.Fval q) * (∑ k, ∑ l, C.Fup_c q k l * C.cov1 C.Fval q k * C.cov1 C.Fval q l) := by
    rw [C.parabolic_comp (hζ.of_le (by simp)) (C.contDiffAt_Fval hq), C.lemma_2_9 hq]
    ring
  rw [hsplit, C.proposition_9 hq hδ hF, C.lemma_10 hn φ hφ hF_eq hq hφ'_ne, heq_4_10]
  ring

/-! ### Equation (4.13) and Proposition 12: Evolution of `χ₁` (pp. 1066–1067, Eqs. (4.11)–(4.16)) -/

/-- **Equation (4.13)** (§4, p. 1066):
`∂_t tr(Ḟ) = F^{ij,kl} (α_{kl} + c F g_{kl}) g_{ij}`. -/
theorem eq_4_13 {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) :
    pt C.trF q =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        C.Fhess_c q i j k l * (C.αMat q k l + c * C.Fval q * C.gMat q k l) * C.gMat q i j := by
  have hFs : ∀ a b, C.Fup_c q a b = C.Fup_c q b a := fun a b => by
    have := congrFun (congrFun (C.Fup_c_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have hgs : ∀ a b, C.gMat q a b = C.gMat q b a := fun a b => by
    have := congrFun (congrFun (C.gMat_symm q) b) a; simpa [Matrix.transpose_apply] using this
  have htr_ev : C.trF =ᶠ[𝓝 q] fun p => ∑ i : Fin n, ∑ j : Fin n, C.gMat p i j * C.Fup_c p i j := by
    filter_upwards [C.isOpen_Ω.mem_nhds hq] with p hp
    unfold trF trFdot Fup_c; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hF_ji : Fup C.F (C.gMat p) (C.hMat p) j i = Fup C.F (C.gMat p) (C.hMat p) i j := by
      have := congrFun (congrFun (C.Fup_c_symm hp) i) j
      simpa [Fup_c, Matrix.transpose_apply] using this
    rw [hF_ji]
  rw [pt_congr htr_ev, pt_sum _ fun i _ => DifferentiableAt.fun_sum fun j _ =>
    ((C.contDiffAt_gMat_entry hq i j).mul (C.contDiffAt_Fup_entry hq i j)).differentiableAt (by simp)]
  have ht : ∀ i, pt (fun p => ∑ j, C.gMat p i j * C.Fup_c p i j) q =
      ∑ j, (C.gMat q i j * pt (fun p => C.Fup_c p i j) q +
        C.Fup_c q i j * pt (fun p => C.gMat p i j) q) := fun i => by
    rw [pt_sum _ fun j _ =>
      ((C.contDiffAt_gMat_entry hq i j).mul (C.contDiffAt_Fup_entry hq i j)).differentiableAt (by simp)]
    refine Finset.sum_congr rfl fun j _ => by
      rw [pt_mul ((C.contDiffAt_gMat_entry hq i j).differentiableAt (by simp))
        ((C.contDiffAt_Fup_entry hq i j).differentiableAt (by simp))]; ring
  simp_rw [ht, Finset.sum_add_distrib, C.eq_3_2 hq (C.gMat q), C.lemma_2_1 hq]
  have hcancel : 2 * C.Fval q * (∑ i, ∑ j, ∑ k, C.gMat q i j * C.Fup_c q j k * C.hMix q i k) +
      ∑ i, ∑ j, C.Fup_c q i j * (-2 * C.Fval q * C.hMat q i j) = 0 := by
    have hgh : ∀ j k, ∑ i, C.gMat q i j * C.hMix q i k = C.hMat q j k := fun j k => by
      have hmul : C.gMat q * C.hMix q = C.hMat q := by
        unfold hMix ginv; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (C.gMat_det_isUnit hq), Matrix.one_mul]
      have hjk := congrFun (congrFun hmul j) k
      rw [← hjk]; simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => by rw [hgs i j]
    have h1 : ∑ i, ∑ j, ∑ k, C.gMat q i j * C.Fup_c q j k * C.hMix q i k =
        ∑ j, ∑ k, C.Fup_c q j k * C.hMat q j k := by
      calc ∑ i, ∑ j, ∑ k, C.gMat q i j * C.Fup_c q j k * C.hMix q i k
          = ∑ j, ∑ k, C.Fup_c q j k * ∑ i, C.gMat q i j * C.hMix q i k := by
            calc ∑ i, ∑ j, ∑ k, _ = ∑ j, ∑ i, ∑ k, _ := Finset.sum_comm
              _ = ∑ j, ∑ k, ∑ i, _ := Finset.sum_congr rfl fun j _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by simp_rw [hgh]
    have h2 : ∑ i, ∑ j, C.Fup_c q i j * (-2 * C.Fval q * C.hMat q i j) =
        -(2 * C.Fval q * ∑ i, ∑ j, C.Fup_c q i j * C.hMat q i j) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2]; ring
  have hre : ∑ i, ∑ j, ∑ k, ∑ l, C.gMat q i j * C.Fhess_c q i j k l * (C.αMat q k l + c * C.Fval q * C.gMat q k l) =
      ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * (C.αMat q k l + c * C.Fval q * C.gMat q k l) * C.gMat q i j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  linarith [hcancel, hre]

/-- **Proposition 12** (§4, pp. 1066–1067, **Eqs. (4.11)–(4.16)**):
For a general curvature function `F`, `δ ≠ 0`, and `F ≠ 0`, `χ₁ = t (∂_t F - θ) + δ F` evolves by
Eq. (4.11). -/
theorem proposition_12 {δ : ℝ} {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω)
    (hδ : δ ≠ 0) (hF : C.Fval q ≠ 0) :
    pt (C.χ₁ δ) q - C.box (C.χ₁ δ) q =
      ((C.βVal q - C.θVal q) / (δ * C.Fval q) +
        (∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.h2Mat q i j) +
        c * ((δ - 1) / δ) * C.trF q) * C.χ₁ δ q +
      c * C.trF q * C.Fval q / δ * (q.2 * c * C.trF q + 2 * δ) +
      q.2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        C.Fhess_c q i j k l * (C.ηMat q i j + c * C.Fval q * C.gMat q i j) *
          (C.ηMat q k l + c * C.Fval q * C.gMat q k l)) +
      q.2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (2 * C.bMat q i l * C.Fup_c q j k - C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q)) *
          C.ηMat q i j * C.ηMat q k l) +
      q.2 * c * (2 * (C.Fval q) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.hMat q i j) +
        ((∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.hMat q i j) + C.Fval q) *
          (∑ i : Fin n, ∑ j : Fin n, (C.bMat q * C.gMat q * C.bMat q) i j *
            C.cov1 C.Fval q i * C.cov1 C.Fval q j) -
        2 * (∑ k : Fin n, ∑ l : Fin n, ∑ j : Fin n,
          (C.bMat q * C.gMat q) j k * C.Fup_c q k l * C.cov1 C.Fval q l * C.cov1 C.Fval q j)) := by
  have hδF : δ * C.Fval q ≠ 0 := mul_ne_zero hδ hF
  -- Step 1: Split `χ₁ = χ₂ + c t tr(Ḟ) F` locally near `q` and compute `(∂_t - □)(c t tr(Ḟ) F)` (Eq. (4.12)):
  have hev_χ₁ : C.χ₁ δ =ᶠ[𝓝 q] fun p => C.χ₂ δ p + c * (p.2 * (C.trF p * C.Fval p)) := by
    filter_upwards [C.isOpen_Ω.mem_nhds hq] with p hp
    rw [C.χ₁_eq_χ₂_add hp]; ring
  have htrF_sm : ContDiffAt ℝ ∞ (fun p => C.trF p * C.Fval p) q :=
    (C.contDiffAt_trF hq).mul (C.contDiffAt_Fval hq)
  have hsplit : pt (C.χ₁ δ) q - C.box (C.χ₁ δ) q =
      (pt (C.χ₂ δ) q - C.box (C.χ₂ δ) q) +
      q.2 * c * (C.trF q * C.Fval q * (∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) +
        c * (C.trF q) ^ 2 * C.Fval q + C.Fval q * pt C.trF q -
        C.Fval q * C.box C.trF q -
        2 * ∑ k, ∑ l, C.Fup_c q k l * C.cov1 C.trF q k * C.cov1 C.Fval q l) +
      c * C.trF q * C.Fval q := by
    have hpt_congr : pt (C.χ₁ δ) q = pt (fun p => C.χ₂ δ p + c * (p.2 * (C.trF p * C.Fval p))) q :=
      pt_congr hev_χ₁
    have hbox_congr : C.box (C.χ₁ δ) q = C.box (fun p => C.χ₂ δ p + c * (p.2 * (C.trF p * C.Fval p))) q := by
      let g := fun p => C.χ₂ δ p + c * (p.2 * (C.trF p * C.Fval p))
      change C.box (C.χ₁ δ) q = C.box g q
      unfold box cov2 covCov cov1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hpd1 : ∀ m, pd m (C.χ₁ δ) =ᶠ[𝓝 q] pd m g := fun m => by
        filter_upwards [hev_χ₁.eventuallyEq_nhds] with p hp; exact pd_congr hp
      rw [pd_congr (hpd1 j)]; congr 1; congr 1
      refine Finset.sum_congr rfl fun m _ => by rw [pd_congr hev_χ₁]
    rw [hpt_congr, hbox_congr,
      pt_add ((C.contDiffAt_χ₂ δ hq).differentiableAt (by simp))
        ((contDiffAt_const.mul (contDiffAt_snd.mul htrF_sm)).differentiableAt (by simp)),
      C.box_add (C.contDiffAt_χ₂ δ hq) (contDiffAt_const.mul (contDiffAt_snd.mul htrF_sm)),
      pt_const_mul c ((contDiffAt_snd.mul htrF_sm).differentiableAt (by simp)),
      C.box_const_mul c (contDiffAt_snd.mul htrF_sm),
      pt_t_mul (htrF_sm.differentiableAt (by simp)), C.box_t_mul htrF_sm,
      pt_mul ((C.contDiffAt_trF hq).differentiableAt (by simp)) ((C.contDiffAt_Fval hq).differentiableAt (by simp)),
      C.box_mul hq (C.contDiffAt_trF hq) (C.contDiffAt_Fval hq), C.lemma_2_9 hq]
    ring
  -- Step 2: Combine `F^{ij,kl}` quadratic forms into `F^{ij,kl} (η_{ij} + c F g_{ij}) (η_{kl} + c F g_{kl})` (Eq. (4.15)):
  have hhess_expand : ∑ i, ∑ j, ∑ k, ∑ l,
        C.Fhess_c q i j k l * (C.ηMat q i j + c * C.Fval q * C.gMat q i j) *
          (C.ηMat q k l + c * C.Fval q * C.gMat q k l) =
      (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.ηMat q i j * C.ηMat q k l) +
      2 * c * C.Fval q * (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.gMat q k l * C.ηMat q i j) +
      c ^ 2 * (C.Fval q) ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.gMat q k l * C.gMat q i j) := by
    have hcross : ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.gMat q i j * C.ηMat q k l =
        ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.gMat q k l * C.ηMat q i j := by
      calc ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.gMat q i j * C.ηMat q k l
          = ∑ k, ∑ l, ∑ i, ∑ j, C.Fhess_c q k l i j * C.gMat q i j * C.ηMat q k l := by
            calc ∑ i, ∑ j, ∑ k, ∑ l, _ = ∑ i, ∑ k, ∑ j, ∑ l, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ k, ∑ i, ∑ j, ∑ l, _ := Finset.sum_comm
              _ = ∑ k, ∑ i, ∑ l, ∑ j, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ k, ∑ l, ∑ i, ∑ j, _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
                  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                    unfold Fhess_c; rw [FhessComp_swap C.F (C.gMat_posDef hq) (C.hMat_posDef hq)]
        _ = _ := rfl
    have ht : ∀ i j k l, C.Fhess_c q i j k l * (C.ηMat q i j + c * C.Fval q * C.gMat q i j) *
          (C.ηMat q k l + c * C.Fval q * C.gMat q k l) =
        C.Fhess_c q i j k l * C.ηMat q i j * C.ηMat q k l +
        (c * C.Fval q) * (C.Fhess_c q i j k l * C.gMat q k l * C.ηMat q i j) +
        (c * C.Fval q) * (C.Fhess_c q i j k l * C.gMat q i j * C.ηMat q k l) +
        (c ^ 2 * (C.Fval q) ^ 2) * (C.Fhess_c q i j k l * C.gMat q k l * C.gMat q i j) := fun _ _ _ _ => by ring
    simp only [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hcross]; ring
  -- Also relate `pt C.trF q` and `R_β`, `R_θ` Hessian terms via `α - γ = η`:
  have hhess_pt : pt C.trF q =
      (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.gMat q k l * C.αMat q i j) +
      c * C.Fval q * (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.gMat q k l * C.gMat q i j) := by
    rw [C.eq_4_13 hq]
    have ht : ∀ i j k l, C.Fhess_c q i j k l * (C.αMat q k l + c * C.Fval q * C.gMat q k l) * C.gMat q i j =
        C.Fhess_c q i j k l * C.gMat q i j * C.αMat q k l +
        (c * C.Fval q) * (C.Fhess_c q i j k l * C.gMat q k l * C.gMat q i j) := fun _ _ _ _ => by ring
    simp only [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
    refine congrArg (· + c * C.Fval q * ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.gMat q k l * C.gMat q i j) ?_
    calc ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.gMat q i j * C.αMat q k l
        = ∑ k, ∑ l, ∑ i, ∑ j, C.Fhess_c q k l i j * C.gMat q i j * C.αMat q k l := by
          calc ∑ i, ∑ j, ∑ k, ∑ l, _ = ∑ i, ∑ k, ∑ j, ∑ l, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ k, ∑ i, ∑ j, ∑ l, _ := Finset.sum_comm
            _ = ∑ k, ∑ i, ∑ l, ∑ j, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ k, ∑ l, ∑ i, ∑ j, _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
                Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                  unfold Fhess_c; rw [FhessComp_swap C.F (C.gMat_posDef hq) (C.hMat_posDef hq)]
      _ = _ := rfl
  have hhess_γ : ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.gMat q i j * C.γMat q k l =
      ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.gMat q k l * C.γMat q i j := by
    calc ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.gMat q i j * C.γMat q k l
        = ∑ k, ∑ l, ∑ i, ∑ j, C.Fhess_c q k l i j * C.gMat q i j * C.γMat q k l := by
          calc ∑ i, ∑ j, ∑ k, ∑ l, _ = ∑ i, ∑ k, ∑ j, ∑ l, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ k, ∑ i, ∑ j, ∑ l, _ := Finset.sum_comm
            _ = ∑ k, ∑ i, ∑ l, ∑ j, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ k, ∑ l, ∑ i, ∑ j, _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
                Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                  unfold Fhess_c; rw [FhessComp_swap C.F (C.gMat_posDef hq) (C.hMat_posDef hq)]
      _ = _ := rfl
  have hhess_η_diff : (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.gMat q k l * C.αMat q i j) -
      (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.gMat q k l * C.γMat q i j) =
      ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.gMat q k l * C.ηMat q i j := by
    unfold ηMat; simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hprop9_η : ∑ i, ∑ j, ∑ k, ∑ l,
        (C.Fhess_c q i j k l + 2 * C.bMat q i l * C.Fup_c q j k -
          C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q)) * C.ηMat q i j * C.ηMat q k l =
      (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.ηMat q i j * C.ηMat q k l) +
      (∑ i, ∑ j, ∑ k, ∑ l,
        (2 * C.bMat q i l * C.Fup_c q j k - C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q)) *
          C.ηMat q i j * C.ηMat q k l) := by
    have ht : ∀ i j k l, (C.Fhess_c q i j k l + 2 * C.bMat q i l * C.Fup_c q j k -
          C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q)) * C.ηMat q i j * C.ηMat q k l =
        C.Fhess_c q i j k l * C.ηMat q i j * C.ηMat q k l +
        (2 * C.bMat q i l * C.Fup_c q j k - C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q)) *
          C.ηMat q i j * C.ηMat q k l := fun _ _ _ _ => by ring
    simp only [ht, Finset.sum_add_distrib]
  -- Step 3: Eq. (4.16) — algebraic identity combining the `χ₂` and `c t F tr(Ḟ)` terms into `χ₁`:
  have heq_4_16 : ((C.βVal q - C.θVal q) / (δ * C.Fval q) +
        (∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) + c * C.trF q) * C.χ₂ δ q +
      q.2 * c * (C.trF q * C.Fval q * (∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) +
        c * (C.trF q) ^ 2 * C.Fval q) +
      c * C.trF q * C.Fval q =
      ((C.βVal q - C.θVal q) / (δ * C.Fval q) +
        (∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) + c * ((δ - 1) / δ) * C.trF q) * C.χ₁ δ q +
      c * C.trF q * C.Fval q / δ * (q.2 * c * C.trF q + 2 * δ) := by
    rw [C.χ₁_eq_χ₂_add hq]
    unfold χ₂
    field_simp [hδ, hF]
    ring
  rw [hsplit, C.proposition_9 hq hδ hF, hprop9_η, hhess_expand, hhess_pt]
  unfold R_rem R_β R_θ
  rw [hhess_γ]
  have hhess_lin : 2 * C.Fval q * (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.gMat q k l * C.αMat q i j) -
      2 * C.Fval q * (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.gMat q k l * C.γMat q i j) =
      2 * C.Fval q * (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.gMat q k l * C.ηMat q i j) := by
    rw [← hhess_η_diff]; ring
  -- Expand products of `q.2 * c` and `q.2` so `linarith` closes immediately:
  let S_h2 := ∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j
  let S_Fh := ∑ i, ∑ j, C.Fup_c q i j * C.hMat q i j
  let S_Hηη := ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.ηMat q i j * C.ηMat q k l
  let S_Hgη := ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.gMat q k l * C.ηMat q i j
  let S_Hgg := ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.gMat q k l * C.gMat q i j
  let S_Hgα := ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.gMat q k l * C.αMat q i j
  let S_Hgγ := ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.gMat q k l * C.γMat q i j
  let S_bη := ∑ i, ∑ j, ∑ k, ∑ l,
    (2 * C.bMat q i l * C.Fup_c q j k - C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q)) *
      C.ηMat q i j * C.ηMat q k l
  let S_bgb := ∑ i, ∑ j, (C.bMat q * C.gMat q * C.bMat q) i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j
  let S_bgF := ∑ k, ∑ l, ∑ j, (C.bMat q * C.gMat q) j k * C.Fup_c q k l * C.cov1 C.Fval q l * C.cov1 C.Fval q j
  let S_trF := ∑ k, ∑ l, C.Fup_c q k l * C.cov1 C.trF q k * C.cov1 C.Fval q l
  change ((C.βVal q - C.θVal q) / (δ * C.Fval q) + S_h2 + c * C.trF q) * C.χ₂ δ q +
      q.2 * (S_Hηη + S_bη) +
      q.2 * c * ((C.Fval q * C.box C.trF q + 2 * S_trF + C.Fval q * S_Hgα + 2 * C.Fval q ^ 2 * S_Fh) -
        (-(S_Fh + C.Fval q) * S_bgb + 2 * S_bgF + 2 * C.Fval q * S_Hgγ)) +
      q.2 * c * (C.trF q * C.Fval q * S_h2 + c * C.trF q ^ 2 * C.Fval q +
        C.Fval q * (S_Hgα + c * C.Fval q * S_Hgg) - C.Fval q * C.box C.trF q - 2 * S_trF) +
      c * C.trF q * C.Fval q =
      ((C.βVal q - C.θVal q) / (δ * C.Fval q) + S_h2 + c * ((δ - 1) / δ) * C.trF q) * C.χ₁ δ q +
      c * C.trF q * C.Fval q / δ * (q.2 * c * C.trF q + 2 * δ) +
      q.2 * (S_Hηη + 2 * c * C.Fval q * S_Hgη + c ^ 2 * C.Fval q ^ 2 * S_Hgg) +
      q.2 * S_bη +
      q.2 * c * (2 * C.Fval q ^ 2 * S_Fh + (S_Fh + C.Fval q) * S_bgb - 2 * S_bgF)
  have h1 : S_Hgα - S_Hgγ = S_Hgη := hhess_η_diff
  have h2 : ((C.βVal q - C.θVal q) / (δ * C.Fval q) + S_h2 + c * C.trF q) * C.χ₂ δ q +
      q.2 * c * (C.trF q * C.Fval q * S_h2 + c * C.trF q ^ 2 * C.Fval q) +
      c * C.trF q * C.Fval q =
      ((C.βVal q - C.θVal q) / (δ * C.Fval q) + S_h2 + c * ((δ - 1) / δ) * C.trF q) * C.χ₁ δ q +
      c * C.trF q * C.Fval q / δ * (q.2 * c * C.trF q + 2 * δ) := heq_4_16
  have h3 : q.2 * c * (C.Fval q * S_Hgα - 2 * C.Fval q * S_Hgγ + C.Fval q * S_Hgα) =
      q.2 * (2 * c * C.Fval q * S_Hgη) := by rw [← h1]; ring
  calc _ = ((C.βVal q - C.θVal q) / (δ * C.Fval q) + S_h2 + c * C.trF q) * C.χ₂ δ q +
        q.2 * c * (C.trF q * C.Fval q * S_h2 + c * C.trF q ^ 2 * C.Fval q) +
        c * C.trF q * C.Fval q +
        q.2 * S_Hηη +
        q.2 * c * (C.Fval q * S_Hgα - 2 * C.Fval q * S_Hgγ + C.Fval q * S_Hgα) +
        q.2 * (c ^ 2 * C.Fval q ^ 2 * S_Hgg) +
        q.2 * S_bη +
        q.2 * c * (2 * C.Fval q ^ 2 * S_Fh + (S_Fh + C.Fval q) * S_bgb - 2 * S_bgF) := by ring
    _ = _ := by rw [h2, h3]; ring

end HarnackSphere.ChartFlow

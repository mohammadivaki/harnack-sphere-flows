import HarnackSphere.GlobalFlow
import HarnackSphere.MainEvolutions
import HarnackFlows.PDE.ParabolicMP

/-!
# Differential Harnack Inequalities on the Sphere and in Euclidean Space (BIS1 §5 & §1)

This module formalizes Section 5 and the main theorem (Theorem 1) of Bryan–Ivaki–Scheuer
(*Comm. Anal. Geom.* 26 (2018), pp. 1048, 1068–1074):

1. **Strict parabolic positivity maximum principles** on compact manifolds:
   `strict_parabolic_pos_linear` (via first-hitting time of `ε₀ / 2` for `e^{(C₀ + 1) t} q`)
   and `strict_parabolic_pos_first_zero` (for strictly positive RHS at first zero).
2. **Remark 13** (`remark_13_contracting`, `remark_13_expanding`, **Eqs. (5.1)–(5.6)**):
   Euclidean (`c = 0`) Harnack inequalities for contracting (`F = f^α`, `α > 0`, `δ ≥ α/(α+1)`)
   and expanding (`F = -f^{-β}`, `0 < β < 1`, `δ ≤ β/(β-1)`) flows by inverse-concave `f`.
3. **Theorem 15** (`theorem_15`, **Eqs. (5.8)–(5.13)**):
   Space-form (`c ≥ 0`) Harnack inequality for `F = f^p`, `0 < p ≤ 1`, convex `f`:
   `∂_t F - b^{ij} ∇_i F ∇_j F + (p / (p + 1)) F / t > 0` for all `t ∈ (0, T)`.
4. **Theorem 16** (`theorem_16_large_p`, `theorem_16_small_p`, **Eqs. (5.14)–(5.15)**):
   Stronger space-form (`c ≥ 0`) Harnack inequalities for `F = H^p` in both regimes
   `1/2 + 1/(2n) ≤ p < 1` and `0 < p ≤ 1/2 + 1/(2n) ∨ p = 1`.
5. **Theorem 1** (`theorem_1`, p. 1048): unified main theorem combining Theorems 15 and 16.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold
open HarnackFlows HarnackFlows.OperatorCurvatureFn
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

namespace HarnackSphere

/-! ## 1. Strict Parabolic Positivity Maximum Principles -/

section StrictParabolicMP

/-- Helper: if `f` is continuous on `[0, t₀]` (`0 < t₀`) and `a ≤ f s` for all `s ∈ [0, t₀)`,
then `a ≤ f t₀`. -/
private lemma le_at_right_endpoint_of_Ico {f : ℝ → ℝ} {t₀ a : ℝ} (ht₀ : 0 < t₀)
    (hcont : ContinuousOn f (Set.Icc 0 t₀))
    (hge : ∀ s ∈ Set.Ico 0 t₀, a ≤ f s) : a ≤ f t₀ := by
  let seq : ℕ → ℝ := fun k => t₀ * (1 - 1 / ((k : ℝ) + 2))
  have hmem : ∀ k : ℕ, seq k ∈ Set.Ico 0 t₀ := fun k => by
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlt1 : 1 / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one hk2]; linarith [Nat.cast_nonneg (α := ℝ) k]
    refine ⟨mul_nonneg ht₀.le (by linarith), ?_⟩
    have hpos : 0 < 1 / ((k : ℝ) + 2) := by positivity
    nlinarith
  have htend_seq : Tendsto seq atTop (𝓝 t₀) := by
    have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [one_div] using h1
    have hsub : Tendsto (fun k : ℕ => 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    simpa [seq] using hsub.const_mul t₀
  have hwithin : Tendsto seq atTop (𝓝[Set.Icc 0 t₀] t₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_seq
      (Eventually.of_forall fun k => ⟨(hmem k).1, (hmem k).2.le⟩)
  have hf_tend : Tendsto (f ∘ seq) atTop (𝓝 (f t₀)) :=
    (hcont t₀ ⟨ht₀.le, le_rfl⟩).tendsto.comp hwithin
  exact ge_of_tendsto hf_tend (Eventually.of_forall fun k => hge (seq k) (hmem k))

/-- **Strict parabolic positivity maximum principle (linear lower bound)**:
On a compact nonempty space `M`, if `q(y, 0) > 0` for all `y ∈ M` and at every spatial minimum
`(y, t)` (`t ∈ (0, t₁]`) with `q(y, t) > 0` we have `∂_t q(y, t) ≥ -C₀ q(y, t)`, then
`q(y, t) > 0` for all `(y, t) ∈ M × [0, t₁]`. -/
theorem strict_parabolic_pos_linear
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [Nonempty M]
    {t₁ : ℝ} (ht₁ : 0 < t₁) {q : M → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : M × ℝ => q p.1 p.2) (Set.univ ×ˢ Set.Icc 0 t₁))
    (hdiff_t : ∀ y : M, ∀ t ∈ Set.Ioc 0 t₁, DifferentiableAt ℝ (q y) t)
    (hinit : ∀ y : M, 0 < q y 0)
    (C₀ : ℝ) (_hC₀ : 0 ≤ C₀)
    (hpde : ∀ y : M, ∀ t ∈ Set.Ioc 0 t₁,
      IsMinOn (fun z => q z t) Set.univ y → 0 < q y t →
      -C₀ * q y t ≤ deriv (q y) t) :
    ∀ y : M, ∀ t ∈ Set.Icc 0 t₁, 0 < q y t := by
  -- Step 1: Uniform positive initial lower bound `ε₀ = min_{y ∈ M} q y 0 > 0`:
  have hcont0 : ContinuousOn (fun y : M => q y 0) Set.univ := by
    have hcomp : ContinuousOn ((fun p : M × ℝ => q p.1 p.2) ∘ fun y : M => (y, (0 : ℝ))) Set.univ :=
      hcont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun y _ => ⟨trivial, le_rfl, ht₁.le⟩
    exact hcomp
  obtain ⟨y_init, _, hy_init_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont0
  set ε₀ : ℝ := q y_init 0
  have hε₀_pos : 0 < ε₀ := hinit y_init
  -- Step 2: Weighted quantity `w(y, t) = exp((C₀ + 1) t) * q(y, t)` cannot hit `ε₀ / 2`!
  let lam : ℝ := C₀ + 1
  let w : M × ℝ → ℝ := fun p => Real.exp (lam * p.2) * q p.1 p.2
  have hw_cont : ContinuousOn w (Set.univ ×ˢ Set.Icc 0 t₁) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn).mul hcont
  by_contra hnot
  push Not at hnot
  obtain ⟨y_bad, t_bad, ht_bad, hq_bad⟩ := hnot
  let K : Set (M × ℝ) := Set.univ ×ˢ Set.Icc 0 t₁
  let S : Set (M × ℝ) := K ∩ w ⁻¹' Set.Iic (ε₀ / 2)
  have hK_comp : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hS_ne : S.Nonempty := by
    refine ⟨(y_bad, t_bad), ⟨trivial, ht_bad⟩, ?_⟩
    show Real.exp (lam * t_bad) * q y_bad t_bad ≤ ε₀ / 2
    have hle0 : Real.exp (lam * t_bad) * q y_bad t_bad ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hq_bad
    linarith
  have hS_comp : IsCompact S := by
    have hclosed : IsClosed S :=
      hw_cont.preimage_isClosed_of_isClosed (isClosed_univ.prod isClosed_Icc) isClosed_Iic
    exact hK_comp.of_isClosed_subset hclosed Set.inter_subset_left
  -- Minimize time `p.2` on `S` to obtain the FIRST hitting time `t₀` of `ε₀ / 2`!
  obtain ⟨⟨y₀, t₀⟩, ⟨⟨_, ht₀_Icc⟩, hw₀_le⟩, ht₀_min⟩ :=
    hS_comp.exists_isMinOn hS_ne continuous_snd.continuousOn
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀_Icc.1 with h0 | hpos
    · exfalso
      have h0' : t₀ = 0 := h0.symm
      have hw0 : w (y₀, t₀) = q y₀ 0 := by simp [w, h0']
      have hge : ε₀ ≤ q y₀ 0 := hy_init_min (Set.mem_univ y₀)
      have hle : w (y₀, t₀) ≤ ε₀ / 2 := hw₀_le
      linarith
    · exact hpos
  -- For every `y ∈ M` and every `s ∈ [0, t₀)`, `ε₀ / 2 < w(y, s)`:
  have hw_gt_before : ∀ y : M, ∀ s ∈ Set.Ico 0 t₀, ε₀ / 2 < w (y, s) := fun y s hs => by
    by_contra hle
    push Not at hle
    have hmemS : (y, s) ∈ S := ⟨⟨trivial, hs.1, hs.2.le.trans ht₀_Icc.2⟩, hle⟩
    have hmin_le : t₀ ≤ s := ht₀_min hmemS
    linarith [hs.2]
  -- By continuity on `[0, t₀]`, `ε₀ / 2 ≤ w(y, t₀)` for all `y ∈ M`:
  have hw_ge_t₀ : ∀ y : M, ε₀ / 2 ≤ w (y, t₀) := fun y => by
    have hcont_y : ContinuousOn (fun s => w (y, s)) (Set.Icc 0 t₀) :=
      hw_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs => ⟨trivial, hs.1, hs.2.trans ht₀_Icc.2⟩
    exact le_at_right_endpoint_of_Ico ht₀_pos hcont_y (fun s hs => (hw_gt_before y s hs).le)
  have hw₀_eq : w (y₀, t₀) = ε₀ / 2 := le_antisymm hw₀_le (hw_ge_t₀ y₀)
  have hq₀_pos : 0 < q y₀ t₀ := by
    have hpos_w : 0 < Real.exp (lam * t₀) * q y₀ t₀ := by
      show 0 < w (y₀, t₀); linarith
    exact pos_of_mul_pos_right hpos_w (Real.exp_pos _).le
  have hmin_space : IsMinOn (fun z => q z t₀) Set.univ y₀ := fun z _ => by
    have hle : w (y₀, t₀) ≤ w (z, t₀) := by rw [hw₀_eq]; exact hw_ge_t₀ z
    exact le_of_mul_le_mul_left hle (Real.exp_pos _)
  have hmin_time : IsMinOn (fun s => w (y₀, s)) (Set.Icc 0 t₀) t₀ := fun s hs => by
    change w (y₀, t₀) ≤ w (y₀, s)
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact le_rfl
    · rw [hw₀_eq]; exact (hw_gt_before y₀ s ⟨hs.1, hlt⟩).le
  -- Compute `deriv (s ↦ w(y₀, s)) t₀ ≤ 0` and contradict `hpde`:
  have hexp_d : HasDerivAt (fun s : ℝ => Real.exp (lam * s)) (lam * Real.exp (lam * t₀)) t₀ := by
    have hlin : HasDerivAt (fun s : ℝ => lam * s) lam t₀ := by
      simpa using (hasDerivAt_id t₀).const_mul lam
    simpa [mul_comm] using hlin.exp
  have hq_d : HasDerivAt (q y₀) (deriv (q y₀) t₀) t₀ :=
    (hdiff_t y₀ t₀ ⟨ht₀_pos, ht₀_Icc.2⟩).hasDerivAt
  have hw_d : HasDerivAt (fun s => w (y₀, s))
      ((lam * Real.exp (lam * t₀)) * q y₀ t₀ + Real.exp (lam * t₀) * deriv (q y₀) t₀) t₀ :=
    hexp_d.fun_mul hq_d
  have hw_d_np : deriv (fun s => w (y₀, s)) t₀ ≤ 0 :=
    deriv_nonpos_of_isMinOn_Icc ht₀_pos le_rfl hw_d.differentiableAt hmin_time
  rw [hw_d.deriv] at hw_d_np
  have hpde_0 := hpde y₀ t₀ ⟨ht₀_pos, ht₀_Icc.2⟩ hmin_space hq₀_pos
  have hcontra : 0 < (lam * Real.exp (lam * t₀)) * q y₀ t₀ + Real.exp (lam * t₀) * deriv (q y₀) t₀ := by
    have hge : Real.exp (lam * t₀) * q y₀ t₀ ≤
        (lam * Real.exp (lam * t₀)) * q y₀ t₀ + Real.exp (lam * t₀) * deriv (q y₀) t₀ := by
      have h1 : Real.exp (lam * t₀) * (-C₀ * q y₀ t₀) ≤ Real.exp (lam * t₀) * deriv (q y₀) t₀ :=
        mul_le_mul_of_nonneg_left hpde_0 (Real.exp_pos _).le
      dsimp only [lam]
      linarith
    have hpos : 0 < Real.exp (lam * t₀) * q y₀ t₀ := mul_pos (Real.exp_pos _) hq₀_pos
    linarith
  linarith

/-- **Strict parabolic positivity maximum principle (first-zero criterion)**:
On a compact nonempty space `M`, if `q(y, 0) > 0` for all `y ∈ M` and at every spatial minimum
`(y, t)` (`t ∈ (0, t₁]`) where `q(y, t) = 0` we have `∂_t q(y, t) > 0`, then
`q(y, t) > 0` for all `(y, t) ∈ M × [0, t₁]`. -/
theorem strict_parabolic_pos_first_zero
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [Nonempty M]
    {t₁ : ℝ} (_ht₁ : 0 < t₁) {q : M → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : M × ℝ => q p.1 p.2) (Set.univ ×ˢ Set.Icc 0 t₁))
    (hdiff_t : ∀ y : M, ∀ t ∈ Set.Ioc 0 t₁, DifferentiableAt ℝ (q y) t)
    (hinit : ∀ y : M, 0 < q y 0)
    (hpde : ∀ y : M, ∀ t ∈ Set.Ioc 0 t₁,
      IsMinOn (fun z => q z t) Set.univ y → q y t = 0 →
      0 < deriv (q y) t) :
    ∀ y : M, ∀ t ∈ Set.Icc 0 t₁, 0 < q y t := by
  by_contra hnot
  push Not at hnot
  obtain ⟨y_bad, t_bad, ht_bad, hq_bad⟩ := hnot
  let K : Set (M × ℝ) := Set.univ ×ˢ Set.Icc 0 t₁
  let S : Set (M × ℝ) := K ∩ (fun p : M × ℝ => q p.1 p.2) ⁻¹' Set.Iic 0
  have hK_comp : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hS_ne : S.Nonempty := ⟨(y_bad, t_bad), ⟨trivial, ht_bad⟩, hq_bad⟩
  have hS_comp : IsCompact S :=
    hK_comp.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed (isClosed_univ.prod isClosed_Icc) isClosed_Iic)
      Set.inter_subset_left
  obtain ⟨⟨y₀, t₀⟩, ⟨⟨_, ht₀_Icc⟩, hq₀_le⟩, ht₀_min⟩ :=
    hS_comp.exists_isMinOn hS_ne continuous_snd.continuousOn
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀_Icc.1 with h0 | hpos
    · exfalso; have h0' : t₀ = 0 := h0.symm
      have hpos0 := hinit y₀; have hle0 : q y₀ 0 ≤ 0 := by simpa [h0'] using hq₀_le
      linarith
    · exact hpos
  have hq_gt_before : ∀ y : M, ∀ s ∈ Set.Ico 0 t₀, 0 < q y s := fun y s hs => by
    by_contra hle
    push Not at hle
    have hmemS : (y, s) ∈ S := ⟨⟨trivial, hs.1, hs.2.le.trans ht₀_Icc.2⟩, hle⟩
    have hmin_le : t₀ ≤ s := ht₀_min hmemS
    linarith [hs.2]
  have hq_ge_t₀ : ∀ y : M, 0 ≤ q y t₀ := fun y => by
    have hcont_y : ContinuousOn (q y) (Set.Icc 0 t₀) :=
      hcont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs => ⟨trivial, hs.1, hs.2.trans ht₀_Icc.2⟩
    exact le_at_right_endpoint_of_Ico ht₀_pos hcont_y (fun s hs => (hq_gt_before y s hs).le)
  have hq₀_eq : q y₀ t₀ = 0 := le_antisymm hq₀_le (hq_ge_t₀ y₀)
  have hmin_space : IsMinOn (fun z => q z t₀) Set.univ y₀ := fun z _ => by
    change q y₀ t₀ ≤ q z t₀
    rw [hq₀_eq]; exact hq_ge_t₀ z
  have hmin_time : IsMinOn (q y₀) (Set.Icc 0 t₀) t₀ := fun s hs => by
    change q y₀ t₀ ≤ q y₀ s
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact le_rfl
    · rw [hq₀_eq]; exact (hq_gt_before y₀ s ⟨hs.1, hlt⟩).le
  have hd_np : deriv (q y₀) t₀ ≤ 0 :=
    deriv_nonpos_of_isMinOn_Icc ht₀_pos le_rfl (hdiff_t y₀ t₀ ⟨ht₀_pos, ht₀_Icc.2⟩) hmin_time
  have hd_pos := hpde y₀ t₀ ⟨ht₀_pos, ht₀_Icc.2⟩ hmin_space hq₀_eq
  linarith

end StrictParabolicMP

/-! ## 2. Monotonicity of Power and Mean-Curvature Operators & Chart Transfer -/

section PowerHelpers

variable {n : ℕ}

/-- Strict monotonicity of `powerOp f α` on `posCone n` for any `α ≠ 0` (both `α > 0` and `α < 0`). -/
theorem powerOp_mono (f : PosOneHomCurvatureFn n) {α : ℝ} (hα : α ≠ 0) :
    ∀ κ ∈ posCone n, ∀ i : Fin n, 0 < fderiv ℝ (powerOp f α).Φ κ (Pi.single i 1) := by
  intro κ hκ i
  have hf_pos : 0 < f.op.Φ κ := f.op_pos κ hκ
  have hf_diff : DifferentiableAt ℝ f.op.Φ κ :=
    (f.op.contDiffAt_Φ hκ).differentiableAt (by simp)
  have hpow_d : HasDerivAt (fun t : ℝ => realSgn α * t ^ α)
      (realSgn α * (α * (f.op.Φ κ) ^ (α - 1))) (f.op.Φ κ) :=
    (Real.hasDerivAt_rpow_const (Or.inl hf_pos.ne')).const_mul (realSgn α)
  have hcomp : HasFDerivAt (powerOp f α).Φ
      ((realSgn α * (α * (f.op.Φ κ) ^ (α - 1))) • fderiv ℝ f.op.Φ κ) κ :=
    hpow_d.comp_hasFDerivAt κ hf_diff.hasFDerivAt
  rw [hcomp.fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hsgn : realSgn α * (α * (f.op.Φ κ) ^ (α - 1)) = |α| * (f.op.Φ κ) ^ (α - 1) := by
    rw [← mul_assoc, realSgn_mul_self_of_ne_zero hα]
  rw [hsgn]
  exact mul_pos (mul_pos (abs_pos.mpr hα) (Real.rpow_pos_of_pos hf_pos _)) (f.op_mono κ hκ i)

/-- Real symmetric positive-definite matrices satisfy `Aᵀ = A`. -/
private lemma posDef_transpose {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) : Aᵀ = A := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq

/-- Positivity of `f.op.bilinVal g h` for `g, h` positive definite. -/
lemma posOneHom_bilinVal_pos (f : PosOneHomCurvatureFn n) {g h : Matrix (Fin n) (Fin n) ℝ}
    (hg : g.PosDef) (hh : h.PosDef) : 0 < f.op.bilinVal g h := by
  obtain ⟨P, Q, κ, hκ, hQP, hPQ, _, _, hW⟩ := exists_simultaneous_diagonalization hg hh
  unfold OperatorCurvatureFn.bilinVal
  rw [matSym_eq_self (posDef_transpose hh), hW, f.op.val_conj P Q _ hQP hPQ, f.op.val_diagonal]
  exact f.op_pos κ hκ

/-- Separated form of Lemma 14: `(f.op.bilinVal g h)⁻¹ * (∑ i j, f^{ij} η_{ij})² ≤ ∑ i j k l, f^{ik} h⁻¹_{jl} η_{ij} η_{kl}`. -/
lemma lemma_14_sep (f : PosOneHomCurvatureFn n) {g h η : Matrix (Fin n) (Fin n) ℝ}
    (hg : g.PosDef) (hh : h.PosDef) (hη : ηᵀ = η) :
    (f.op.bilinVal g h)⁻¹ * (∑ i : Fin n, ∑ j : Fin n, Fup f.op g h i j * η i j) ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        Fup f.op g h i k * h⁻¹ j l * η i j * η k l := by
  have h14 := lemma_14 f hg hh hη
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (Fup f.op g h i k * h⁻¹ j l - (f.op.bilinVal g h)⁻¹ * Fup f.op g h i j * Fup f.op g h k l) *
          η i j * η k l =
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        Fup f.op g h i k * h⁻¹ j l * η i j * η k l) -
      (f.op.bilinVal g h)⁻¹ * (∑ i : Fin n, ∑ j : Fin n, Fup f.op g h i j * η i j) ^ 2 := by
    have hsq : (f.op.bilinVal g h)⁻¹ * (∑ i : Fin n, ∑ j : Fin n, Fup f.op g h i j * η i j) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (f.op.bilinVal g h)⁻¹ * Fup f.op g h i j * Fup f.op g h k l * η i j * η k l := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    rw [hsq, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ => by ring
  linarith

/-- Positive definiteness preserved under congruence `Pᵀ * A * P` for invertible `P`. -/
lemma posDef_conj {P A : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P.det) (hA : A.PosDef) :
    (Pᵀ * A * P).PosDef := by
  refine posDef_of_symm_quad_pos (by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      posDef_transpose hA, Matrix.mul_assoc]) ?_
  intro v hv
  have hPv : P.mulVec v ≠ 0 := by
    intro h0; apply hv
    have := congrArg P⁻¹.mulVec h0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  have hdot : dotProduct v ((Pᵀ * A * P).mulVec v) = dotProduct (P.mulVec v) (A.mulVec (P.mulVec v)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  rw [hdot]; simpa [star_trivial] using hA.dotProduct_mulVec_pos hPv

/-- `trFdot (powerOp f p) g h > 0` for `p ≠ 0`, `g, h` positive definite. -/
lemma powerOp_trFdot_pos (hn : 1 ≤ n) (f : PosOneHomCurvatureFn n) {α : ℝ} (hα : α ≠ 0)
    {g h : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef) :
    0 < trFdot (powerOp f α) g h := by
  have hFup_pd : (Fup (powerOp f α) g h).PosDef := Fup_posDef (powerOp f α) (powerOp_mono f hα) hg hh
  have hg_u : IsUnit g.det := isUnit_iff_ne_zero.mpr hg.det_pos.ne'
  have hginv_pd : g⁻¹.PosDef := by
    have hinv_eq : g⁻¹ = (g⁻¹)ᵀ * g * g⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, posDef_transpose hg, Matrix.nonsing_inv_mul g hg_u, Matrix.one_mul]
    rw [hinv_eq]
    exact posDef_conj (by rw [Matrix.det_nonsing_inv]; exact hg_u.ringInverse) hg
  obtain ⟨R, S, μ, hμ, _, hRS, hRgR, hRFR, _⟩ := exists_simultaneous_diagonalization hginv_pd hFup_pd
  have hg_eq2 : g = R * Rᵀ := by
    have hmul : g⁻¹ * (R * Rᵀ) = 1 := by
      have h1 : g⁻¹ * R = Sᵀ := by
        have := congrArg (fun M => Sᵀ * M) hRgR
        simp only [Matrix.mul_one, ← Matrix.mul_assoc] at this
        have hSTR : Sᵀ * Rᵀ = 1 := by rw [← Matrix.transpose_mul, hRS, Matrix.transpose_one]
        rw [hSTR, Matrix.one_mul] at this
        exact this
      calc g⁻¹ * (R * Rᵀ) = (g⁻¹ * R) * Rᵀ := (Matrix.mul_assoc _ _ _).symm
        _ = Sᵀ * Rᵀ := by rw [h1]
        _ = (R * S)ᵀ := (Matrix.transpose_mul _ _).symm
        _ = 1 := by rw [hRS, Matrix.transpose_one]
    calc g = g * 1 := (Matrix.mul_one g).symm
      _ = g * (g⁻¹ * (R * Rᵀ)) := by rw [hmul]
      _ = (g * g⁻¹) * (R * Rᵀ) := (Matrix.mul_assoc _ _ _).symm
      _ = R * Rᵀ := by rw [Matrix.mul_nonsing_inv g hg_u, Matrix.one_mul]
  unfold trFdot
  have htr : (g * Fup (powerOp f α) g h).trace = (Rᵀ * Fup (powerOp f α) g h * R).trace := by
    calc (g * Fup (powerOp f α) g h).trace
        = ((R * Rᵀ) * Fup (powerOp f α) g h).trace := by rw [← hg_eq2]
      _ = (R * (Rᵀ * Fup (powerOp f α) g h)).trace := by rw [Matrix.mul_assoc]
      _ = (Rᵀ * Fup (powerOp f α) g h * R).trace := Matrix.trace_mul_comm R _
  rw [htr, hRFR, Matrix.trace_diagonal]
  exact Finset.sum_pos (fun i _ => hμ i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

/-- Smoothness of `x ↦ x ^ p` on `(0, ∞)`. -/
lemma contDiffOn_rpow_Ioi (p : ℝ) : ContDiffOn ℝ ∞ (fun x : ℝ => x ^ p) (Set.Ioi 0) :=
  fun _x hx => (Real.contDiffAt_rpow_const_of_ne hx.ne').contDiffWithinAt

/-- Mean-curvature power operator `H^p` as a `scalarMeanCurvOp`. -/
def HpowOp (n : ℕ) (hn : 1 ≤ n) (p : ℝ) : OperatorCurvatureFn n (posCone n) :=
  scalarMeanCurvOp n hn (fun x : ℝ => x ^ p) (contDiffOn_rpow_Ioi p)

lemma HpowOp_Φ (hn : 1 ≤ n) (p : ℝ) (κ : Fin n → ℝ) :
    (HpowOp n hn p).Φ κ = (∑ i : Fin n, κ i) ^ p := by
  simp [HpowOp, scalarMeanCurvOp, OperatorCurvatureFn.Φ, powerSumMap, powerSumVec]

lemma HpowOp_mono (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) :
    ∀ κ ∈ posCone n, ∀ i : Fin n, 0 < fderiv ℝ (HpowOp n hn p).Φ κ (Pi.single i 1) := by
  intro κ hκ i
  have hH_pos : 0 < ∑ j : Fin n, κ j :=
    Finset.sum_pos (fun j _ => hκ j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let L : (Fin n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun v => ∑ j : Fin n, v j
      map_add' := fun u v => Finset.sum_add_distrib
      map_smul' := fun r v => by simp [Finset.mul_sum] }
  have hfun : (HpowOp n hn p).Φ = fun v => (L v) ^ p := funext fun v => HpowOp_Φ hn p v
  have hpow_d : HasDerivAt (fun t : ℝ => t ^ p) (p * (L κ) ^ (p - 1)) (L κ) :=
    Real.hasDerivAt_rpow_const (Or.inl hH_pos.ne')
  have hcomp : HasFDerivAt (HpowOp n hn p).Φ ((p * (L κ) ^ (p - 1)) • L) κ := by
    rw [hfun]; exact hpow_d.comp_hasFDerivAt κ L.hasFDerivAt
  rw [hcomp.fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hLi : L (Pi.single i 1) = 1 := by simp [L, Pi.single_apply]
  rw [hLi, mul_one]
  exact mul_pos hp (Real.rpow_pos_of_pos hH_pos _)

lemma HpowOp_bilinVal_eq_powerOp (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p)
    {g h : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef) :
    (HpowOp n hn p).bilinVal g h = (powerOp (meanCurvFn hn) p).bilinVal g h := by
  rw [powerOp_bilinVal, realSgn_pos_of_pos hp, one_mul, meanCurvFn_op_bilinVal hn hg hh]
  exact scalarMeanCurvOp_bilinVal hn _ _ (posDef_transpose hh)

lemma deriv_rpow_1 {p H : ℝ} (hH : 0 < H) :
    deriv (fun x : ℝ => x ^ p) H = p * H ^ (p - 1) :=
  (Real.hasDerivAt_rpow_const (Or.inl hH.ne')).deriv

lemma deriv_rpow_2 {p H : ℝ} (hH : 0 < H) :
    deriv (deriv (fun x : ℝ => x ^ p)) H = p * (p - 1) * H ^ (p - 2) := by
  have hev : deriv (fun x : ℝ => x ^ p) =ᶠ[𝓝 H] fun x => p * x ^ (p - 1) := by
    filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hH] with x hx
    exact deriv_rpow_1 hx
  rw [hev.deriv_eq]
  have hd := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hH.ne')).const_mul p
  rw [hd.deriv]; ring_nf

lemma deriv_rpow_3 {p H : ℝ} (hH : 0 < H) :
    deriv (deriv (deriv (fun x : ℝ => x ^ p))) H = p * (p - 1) * (p - 2) * H ^ (p - 3) := by
  have hev : deriv (deriv (fun x : ℝ => x ^ p)) =ᶠ[𝓝 H] fun x => p * (p - 1) * x ^ (p - 2) := by
    filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hH] with x hx
    exact deriv_rpow_2 hx
  rw [hev.deriv_eq]
  have hd := (Real.hasDerivAt_rpow_const (p := p - 2) (Or.inl hH.ne')).const_mul (p * (p - 1))
  rw [hd.deriv]; ring_nf

/-- Eq. (5.15) algebraic gradient estimate in principal coordinates:
for `g, h` positive definite, `H = tr(g⁻¹ h)`, `0 < p ≤ 1`, and any covector `v : Fin n → ℝ`:
`(p + 1) H^p (vᵀ (b g b) v) - 2 p H^{p - 1} (vᵀ b v) ≥ ((1 - p) / H) H^{p - 1} (vᵀ g⁻¹ v)`. -/
lemma eq_5_15_grad_est {g h : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (v : Fin n → ℝ) :
    let H := (g⁻¹ * h).trace
    let F := H ^ p
    let F' := p * H ^ (p - 1)
    ((1 - p) * F / (F' * H ^ 2)) * (∑ i : Fin n, ∑ j : Fin n, (F' * g⁻¹ i j) * v i * v j) ≤
      (F' * H + F) * (∑ i : Fin n, ∑ j : Fin n, (h⁻¹ * g * h⁻¹) i j * v i * v j) -
      2 * F' * (∑ i : Fin n, ∑ j : Fin n, h⁻¹ i j * v i * v j) := by
  intro H F F'
  obtain ⟨P, Q, κ, hκ, hQP, hPQ, hPgP, hPhP, hW⟩ := exists_simultaneous_diagonalization hg hh
  have hP_unit : IsUnit P.det := by
    have : P.det * Q.det = 1 := by rw [← Matrix.det_mul, hPQ, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one this)
  have hH_eq : H = ∑ i : Fin n, κ i := by
    change (g⁻¹ * h).trace = _
    rw [hW, Matrix.trace_mul_comm _ Q, ← Matrix.mul_assoc, hQP, Matrix.one_mul, Matrix.trace_diagonal]
  have hg_inv : g⁻¹ = P * Pᵀ := by
    have hg_eq : g = Qᵀ * Q := by
      calc g = (P * Q)ᵀ * g * (P * Q) := by rw [hPQ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
        _ = Qᵀ * (Pᵀ * g * P) * Q := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Qᵀ * Q := by rw [hPgP, Matrix.mul_one]
    have hmul : g * (P * Pᵀ) = 1 := by
      rw [hg_eq]
      calc Qᵀ * Q * (P * Pᵀ) = Qᵀ * (Q * P) * Pᵀ := by simp only [Matrix.mul_assoc]
        _ = Qᵀ * Pᵀ := by rw [hQP, Matrix.mul_one]
        _ = (P * Q)ᵀ := (Matrix.transpose_mul P Q).symm
        _ = 1 := by rw [hPQ, Matrix.transpose_one]
    exact Matrix.inv_eq_right_inv hmul
  have hh_inv : h⁻¹ = P * Matrix.diagonal (fun i => (κ i)⁻¹) * Pᵀ := by
    have hh_eq : h = Qᵀ * Matrix.diagonal κ * Q := by
      calc h = (P * Q)ᵀ * h * (P * Q) := by rw [hPQ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
        _ = Qᵀ * (Pᵀ * h * P) * Q := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Qᵀ * Matrix.diagonal κ * Q := by rw [hPhP]
    have hmul : h * (P * Matrix.diagonal (fun i => (κ i)⁻¹) * Pᵀ) = 1 := by
      rw [hh_eq]
      calc Qᵀ * Matrix.diagonal κ * Q * (P * Matrix.diagonal (fun i => (κ i)⁻¹) * Pᵀ)
          = Qᵀ * (Matrix.diagonal κ * (Q * P) * Matrix.diagonal (fun i => (κ i)⁻¹)) * Pᵀ := by
              simp only [Matrix.mul_assoc]
        _ = Qᵀ * (Matrix.diagonal κ * Matrix.diagonal (fun i => (κ i)⁻¹)) * Pᵀ := by
              rw [hQP, Matrix.mul_one]
        _ = Qᵀ * Pᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              have h1 : (fun i => κ i * (κ i)⁻¹) = fun _ => (1 : ℝ) := funext fun i => mul_inv_cancel₀ (hκ i).ne'
              rw [h1, Matrix.diagonal_one, Matrix.mul_one]
        _ = (P * Q)ᵀ := (Matrix.transpose_mul P Q).symm
        _ = 1 := by rw [hPQ, Matrix.transpose_one]
    exact Matrix.inv_eq_right_inv hmul
  have hbgb : h⁻¹ * g * h⁻¹ = P * Matrix.diagonal (fun i => (κ i)⁻¹ ^ 2) * Pᵀ := by
    rw [hh_inv]
    calc P * Matrix.diagonal (fun i => (κ i)⁻¹) * Pᵀ * g * (P * Matrix.diagonal (fun i => (κ i)⁻¹) * Pᵀ)
        = P * Matrix.diagonal (fun i => (κ i)⁻¹) * (Pᵀ * g * P) * Matrix.diagonal (fun i => (κ i)⁻¹) * Pᵀ := by
            simp only [Matrix.mul_assoc]
      _ = P * (Matrix.diagonal (fun i => (κ i)⁻¹) * Matrix.diagonal (fun i => (κ i)⁻¹)) * Pᵀ := by
            rw [hPgP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = P * Matrix.diagonal (fun i => (κ i)⁻¹ ^ 2) * Pᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            refine congrArg (fun M => P * M * Pᵀ) (by ext i j; simp [Matrix.diagonal, sq])
  let w : Fin n → ℝ := Pᵀ.mulVec v
  have hquad : ∀ d : Fin n → ℝ,
      ∑ i : Fin n, ∑ j : Fin n, (P * Matrix.diagonal d * Pᵀ) i j * v i * v j =
      ∑ a : Fin n, d a * (w a) ^ 2 := fun d => by
    have hdot : ∑ i : Fin n, ∑ j : Fin n, (P * Matrix.diagonal d * Pᵀ) i j * v i * v j =
        dotProduct v ((P * Matrix.diagonal d * Pᵀ).mulVec v) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hdot, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      ← Matrix.mulVec_mulVec]
    change dotProduct w ((Matrix.diagonal d).mulVec w) = _
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hS_bgb : ∑ i, ∑ j, (h⁻¹ * g * h⁻¹) i j * v i * v j = ∑ a, (κ a)⁻¹ ^ 2 * (w a) ^ 2 := by
    rw [hbgb]; exact hquad _
  have hS_b : ∑ i, ∑ j, h⁻¹ i j * v i * v j = ∑ a, (κ a)⁻¹ * (w a) ^ 2 := by
    rw [hh_inv]; exact hquad _
  have hS_g : ∑ i, ∑ j, (F' * g⁻¹ i j) * v i * v j = F' * ∑ a, (w a) ^ 2 := by
    have hg1 : g⁻¹ = P * Matrix.diagonal (fun _ => (1 : ℝ)) * Pᵀ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hg_inv]
    have h1 : ∑ i, ∑ j, (F' * g⁻¹ i j) * v i * v j = F' * ∑ i, ∑ j, g⁻¹ i j * v i * v j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, hg1, hquad]; simp
  rw [hS_bgb, hS_b, hS_g]
  -- If `n = 0`, both sides are 0; otherwise `H > 0`:
  by_cases hne : Nonempty (Fin n)
  · obtain ⟨i₀⟩ := hne
    have hH_pos : 0 < H := by
      rw [hH_eq]; exact Finset.sum_pos (fun a _ => hκ a) ⟨i₀, Finset.mem_univ i₀⟩
    have hF_pos : 0 < F := Real.rpow_pos_of_pos hH_pos p
    have hF'_pos : 0 < F' := mul_pos hp0 (Real.rpow_pos_of_pos hH_pos _)
    have hF'H : F' * H = p * F := by
      change p * H ^ (p - 1) * H = p * H ^ p
      rw [mul_assoc, ← Real.rpow_add_one hH_pos.ne', sub_add_cancel]
    have hstep1 : (1 / H) * (∑ a, (κ a)⁻¹ * (w a) ^ 2) ≤ ∑ a, (κ a)⁻¹ ^ 2 * (w a) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have hκ_le_H : κ a ≤ H := by
        rw [hH_eq]
        exact Finset.single_le_sum (fun b _ => (hκ b).le) (Finset.mem_univ a)
      have hinv_le : 1 / H ≤ (κ a)⁻¹ := by
        rw [one_div]; exact inv_anti₀ (hκ a) hκ_le_H
      have hmul := mul_le_mul_of_nonneg_right hinv_le (mul_nonneg (inv_nonneg.mpr (hκ a).le) (sq_nonneg (w a)))
      linarith [show (κ a)⁻¹ * ((κ a)⁻¹ * w a ^ 2) = (κ a)⁻¹ ^ 2 * w a ^ 2 by ring,
                show 1 / H * ((κ a)⁻¹ * w a ^ 2) = 1 / H * ((κ a)⁻¹ * w a ^ 2) by rfl]
    have hstep2 : (1 / H) * (∑ a, (w a) ^ 2) ≤ ∑ a, (κ a)⁻¹ * (w a) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have hκ_le_H : κ a ≤ H := by
        rw [hH_eq]
        exact Finset.single_le_sum (fun b _ => (hκ b).le) (Finset.mem_univ a)
      have hinv_le : 1 / H ≤ (κ a)⁻¹ := by
        rw [one_div]; exact inv_anti₀ (hκ a) hκ_le_H
      exact mul_le_mul_of_nonneg_right hinv_le (sq_nonneg (w a))
    have hLHS : (1 - p) * F / (F' * H ^ 2) * (F' * ∑ a, w a ^ 2) =
        ((1 - p) * F / H) * ((1 / H) * ∑ a, w a ^ 2) := by
      field_simp [hF'_pos.ne', hH_pos.ne']
    have hRHS_ge1 : (F' * H + F) * ((1 / H) * ∑ a, (κ a)⁻¹ * w a ^ 2) - 2 * F' * ∑ a, (κ a)⁻¹ * w a ^ 2 ≤
        (F' * H + F) * ∑ a, (κ a)⁻¹ ^ 2 * w a ^ 2 - 2 * F' * ∑ a, (κ a)⁻¹ * w a ^ 2 := by
      have hcoeff : 0 ≤ F' * H + F := by positivity
      linarith [mul_le_mul_of_nonneg_left hstep1 hcoeff]
    have hmid : (F' * H + F) * ((1 / H) * ∑ a, (κ a)⁻¹ * w a ^ 2) - 2 * F' * ∑ a, (κ a)⁻¹ * w a ^ 2 =
        ((1 - p) * F / H) * ∑ a, (κ a)⁻¹ * w a ^ 2 := by
      have h2F' : F' = p * F / H := by rw [← hF'H]; field_simp [hH_pos.ne']
      rw [hF'H, h2F']; field_simp [hH_pos.ne']; ring
    have hcoeff2 : 0 ≤ (1 - p) * F / H := div_nonneg (mul_nonneg (by linarith) hF_pos.le) hH_pos.le
    have hRHS_ge2 := mul_le_mul_of_nonneg_left hstep2 hcoeff2
    linarith
  · have : IsEmpty (Fin n) := not_nonempty_iff.mp hne
    simp

/-- Auxiliary nonnegativity for Theorem 16's `η` quadratic form when `F = H^p`, `0 < p ≤ 1`,
`δ = p / (p + 1)`. -/
lemma HpowOp_eta_nonneg (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) (_hp1 : p ≤ 1)
    {g h η : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (hh : h.PosDef) (hη : ηᵀ = η) :
    let F := HpowOp n hn p
    let δ := p / (p + 1)
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (FhessComp F g h i j k l + 2 * h⁻¹ i l * Fup F g h j k -
        Fup F g h i j * Fup F g h k l / (δ * F.bilinVal g h)) * η i j * η k l := by
  intro F δ
  have hH_pos : 0 < (g⁻¹ * h).trace := by
    obtain ⟨P, Q, κ, hκ, hQP, _, _, _, hW⟩ := exists_simultaneous_diagonalization hg hh
    rw [hW, Matrix.trace_mul_comm _ Q, ← Matrix.mul_assoc, hQP, Matrix.one_mul, Matrix.trace_diagonal]
    exact Finset.sum_pos (fun i _ => hκ i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hF_val : F.bilinVal g h = (g⁻¹ * h).trace ^ p :=
    scalarMeanCurvOp_bilinVal hn _ _ (posDef_transpose hh)
  have hF_pos : 0 < F.bilinVal g h := by rw [hF_val]; exact Real.rpow_pos_of_pos hH_pos p
  have hFup : Fup F g h = (p * (g⁻¹ * h).trace ^ (p - 1)) • g⁻¹ := by
    dsimp only [F, HpowOp]
    rw [scalarMeanCurvOp_Fup hn _ _ hg hh, deriv_rpow_1 hH_pos]
  have hFhess : ∀ i j k l, FhessComp F g h i j k l =
      p * (p - 1) * (g⁻¹ * h).trace ^ (p - 2) * g⁻¹ i j * g⁻¹ k l := fun i j k l => by
    dsimp only [F, HpowOp]
    rw [scalarMeanCurvOp_FhessComp hn _ _ hg hh, deriv_rpow_2 hH_pos]
  -- Apply `lemma_14_sep` to `f = meanCurvFn hn` (`f.op.Fup = g⁻¹`, `f.op.bilinVal = H`):
  have h14 := lemma_14_sep (meanCurvFn hn) hg hh hη
  rw [meanCurvFn_op_Fup hn hg hh, meanCurvFn_op_bilinVal hn hg hh] at h14
  set H := (g⁻¹ * h).trace
  set S_gη := ∑ i : Fin n, ∑ j : Fin n, g⁻¹ i j * η i j
  have hηs : ∀ a b, η b a = η a b := fun a b => by
    have := congrFun (congrFun hη a) b; simpa [Matrix.transpose_apply] using this
  -- Rewrite each of the 3 terms in terms of `H` and `S_gη`:
  have ht1 : ∑ i, ∑ j, ∑ k, ∑ l, FhessComp F g h i j k l * η i j * η k l =
      p * (p - 1) * H ^ (p - 2) * S_gη ^ 2 := by
    simp_rw [hFhess]
    have hsq : S_gη ^ 2 = (∑ i, ∑ j, g⁻¹ i j * η i j) * (∑ k, ∑ l, g⁻¹ k l * η k l) := by ring
    rw [hsq]
    have hmul : p * (p - 1) * H ^ (p - 2) * ((∑ i, ∑ j, g⁻¹ i j * η i j) * (∑ k, ∑ l, g⁻¹ k l * η k l)) =
        ∑ i, ∑ j, ∑ k, ∑ l, p * (p - 1) * H ^ (p - 2) * g⁻¹ i j * g⁻¹ k l * η i j * η k l := by
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    exact hmul.symm
  have ht2 : ∑ i, ∑ j, ∑ k, ∑ l, 2 * h⁻¹ i l * Fup F g h j k * η i j * η k l =
      2 * (p * H ^ (p - 1)) * (∑ i, ∑ j, ∑ k, ∑ l, g⁻¹ i k * h⁻¹ j l * η i j * η k l) := by
    rw [hFup]
    calc ∑ i, ∑ j, ∑ k, ∑ l, 2 * h⁻¹ i l * ((p * H ^ (p - 1)) • g⁻¹) j k * η i j * η k l
        = ∑ j, ∑ i, ∑ k, ∑ l, (2 * (p * H ^ (p - 1))) * (g⁻¹ j k * h⁻¹ i l * η j i * η k l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
              simp only [Matrix.smul_apply, smul_eq_mul, hηs i j]; ring
      _ = _ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  have ht3 : ∑ i, ∑ j, ∑ k, ∑ l, Fup F g h i j * Fup F g h k l / (δ * F.bilinVal g h) * η i j * η k l =
      p * (p + 1) * H ^ (p - 2) * S_gη ^ 2 := by
    rw [hFup, hF_val]
    have hmul : ∑ i, ∑ j, ∑ k, ∑ l,
          ((p * H ^ (p - 1)) • g⁻¹) i j * ((p * H ^ (p - 1)) • g⁻¹) k l / (δ * H ^ p) * η i j * η k l =
        ((p * H ^ (p - 1)) ^ 2 / (δ * H ^ p)) * S_gη ^ 2 := by
      have hsq : S_gη ^ 2 = (∑ i, ∑ j, g⁻¹ i j * η i j) * (∑ k, ∑ l, g⁻¹ k l * η k l) := by ring
      rw [hsq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by
        simp only [Matrix.smul_apply, smul_eq_mul]; ring
    rw [hmul]
    have hpow : (H ^ (p - 1)) ^ 2 / H ^ p = H ^ (p - 2) := by
      rw [sq, ← Real.rpow_add hH_pos, ← Real.rpow_sub hH_pos]; congr 1; ring
    have hcoeff : (p * H ^ (p - 1)) ^ 2 / (δ * H ^ p) = p * (p + 1) * H ^ (p - 2) := by
      dsimp only [δ]
      have hp1_pos : (0 : ℝ) < p + 1 := by linarith
      have hHp_ne : H ^ p ≠ 0 := (Real.rpow_pos_of_pos hH_pos p).ne'
      calc (p * H ^ (p - 1)) ^ 2 / (p / (p + 1) * H ^ p)
          = p * (p + 1) * ((H ^ (p - 1)) ^ 2 / H ^ p) := by field_simp [hp0.ne', hp1_pos.ne', hHp_ne]
        _ = p * (p + 1) * H ^ (p - 2) := by rw [hpow]
    rw [hcoeff]
  have hsplit : ∑ i, ∑ j, ∑ k, ∑ l,
        (FhessComp F g h i j k l + 2 * h⁻¹ i l * Fup F g h j k -
          Fup F g h i j * Fup F g h k l / (δ * F.bilinVal g h)) * η i j * η k l =
      (∑ i, ∑ j, ∑ k, ∑ l, FhessComp F g h i j k l * η i j * η k l) +
      (∑ i, ∑ j, ∑ k, ∑ l, 2 * h⁻¹ i l * Fup F g h j k * η i j * η k l) -
      (∑ i, ∑ j, ∑ k, ∑ l, Fup F g h i j * Fup F g h k l / (δ * F.bilinVal g h) * η i j * η k l) := by
    have h : ∀ i j k l, (FhessComp F g h i j k l + 2 * h⁻¹ i l * Fup F g h j k -
          Fup F g h i j * Fup F g h k l / (δ * F.bilinVal g h)) * η i j * η k l =
        FhessComp F g h i j k l * η i j * η k l +
        2 * h⁻¹ i l * Fup F g h j k * η i j * η k l -
        Fup F g h i j * Fup F g h k l / (δ * F.bilinVal g h) * η i j * η k l := fun _ _ _ _ => by ring
    simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsplit, ht1, ht2, ht3]
  have h14_mul : 2 * (p * H ^ (p - 1)) * (H⁻¹ * S_gη ^ 2) ≤
      2 * (p * H ^ (p - 1)) * (∑ i, ∑ j, ∑ k, ∑ l, g⁻¹ i k * h⁻¹ j l * η i j * η k l) :=
    mul_le_mul_of_nonneg_left h14 (by positivity)
  have hpow2 : H ^ (p - 1) * H⁻¹ = H ^ (p - 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hH_pos]; congr 1; ring
  have h14_simp : 2 * (p * H ^ (p - 1)) * (H⁻¹ * S_gη ^ 2) = 2 * p * H ^ (p - 2) * S_gη ^ 2 := by
    calc 2 * (p * H ^ (p - 1)) * (H⁻¹ * S_gη ^ 2)
        = 2 * p * (H ^ (p - 1) * H⁻¹) * S_gη ^ 2 := by ring
      _ = 2 * p * H ^ (p - 2) * S_gη ^ 2 := by rw [hpow2]
  linarith

/-- Basis-change invariance of `∑ i j, F^{ij} (h²)_{ij} = tr(F^{··} h g⁻¹ h)`. -/
private lemma Fup_h2_conj_invar (F : OperatorCurvatureFn n (posCone n))
    {P g h : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P.det) (hg : g.PosDef) (hh : h.PosDef) :
    (∑ i : Fin n, ∑ j : Fin n, Fup F (Pᵀ * g * P) (Pᵀ * h * P) i j *
        ((Pᵀ * h * P) * (Pᵀ * g * P)⁻¹ * (Pᵀ * h * P)) i j) =
    (∑ i : Fin n, ∑ j : Fin n, Fup F g h i j * (h * g⁻¹ * h) i j) := by
  have hPT : IsUnit (Pᵀ).det := by simpa [Matrix.det_transpose] using hP
  have hg_u : IsUnit g.det := isUnit_iff_ne_zero.mpr hg.det_pos.ne'
  have hg'_pd : (Pᵀ * g * P).PosDef := posDef_conj hP hg
  have hh'_pd : (Pᵀ * h * P).PosDef := posDef_conj hP hh
  have htr_sum : ∀ (A B : Matrix (Fin n) (Fin n) ℝ), Bᵀ = B →
      ∑ i : Fin n, ∑ j : Fin n, A i j * B i j = (A * B).trace := fun A B hBs => by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (congrFun hBs i) j; simpa [Matrix.transpose_apply] using congrArg (A i j * ·) this.symm
  have hh2_sym_gen : ∀ {A B : Matrix (Fin n) (Fin n) ℝ}, A.PosDef → B.PosDef →
      (B * A⁻¹ * B)ᵀ = B * A⁻¹ * B := fun hA hB => by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
      posDef_transpose hB, posDef_transpose hA, Matrix.mul_assoc]
  rw [htr_sum _ _ (hh2_sym_gen hg'_pd hh'_pd), htr_sum _ _ (hh2_sym_gen hg hh)]
  have hW_conj : (Pᵀ * g * P)⁻¹ * matSym (Pᵀ * h * P) = P⁻¹ * (g⁻¹ * matSym h) * P := by
    rw [matSym_conj, weingarten_conj_basis hP hg_u]
  have hFup_conj : Fup F (Pᵀ * g * P) (Pᵀ * h * P) = P⁻¹ * Fup F g h * (Pᵀ)⁻¹ := by
    unfold Fup
    rw [hW_conj, F.gradOp_conj P⁻¹ P _ (Matrix.mul_nonsing_inv P hP) (Matrix.nonsing_inv_mul P hP),
      inv_conj_transpose hP hg_u]
    calc P⁻¹ * (F.gradOp (g⁻¹ * matSym h)) * P * (P⁻¹ * g⁻¹ * (Pᵀ)⁻¹)
        = P⁻¹ * (F.gradOp (g⁻¹ * matSym h)) * (P * P⁻¹) * g⁻¹ * (Pᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P⁻¹ * (F.gradOp (g⁻¹ * matSym h) * g⁻¹) * (Pᵀ)⁻¹ := by
          rw [Matrix.mul_nonsing_inv P hP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hh2_conj : (Pᵀ * h * P) * (Pᵀ * g * P)⁻¹ * (Pᵀ * h * P) = Pᵀ * (h * g⁻¹ * h) * P := by
    rw [inv_conj_transpose hP hg_u]
    calc Pᵀ * h * P * (P⁻¹ * g⁻¹ * (Pᵀ)⁻¹) * (Pᵀ * h * P)
        = Pᵀ * h * (P * P⁻¹) * g⁻¹ * ((Pᵀ)⁻¹ * Pᵀ) * h * P := by simp only [Matrix.mul_assoc]
      _ = Pᵀ * (h * g⁻¹ * h) * P := by
          rw [Matrix.mul_nonsing_inv P hP, Matrix.nonsing_inv_mul Pᵀ hPT, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [hFup_conj, hh2_conj]
  calc (P⁻¹ * Fup F g h * (Pᵀ)⁻¹ * (Pᵀ * (h * g⁻¹ * h) * P)).trace
      = (P⁻¹ * Fup F g h * ((Pᵀ)⁻¹ * Pᵀ) * (h * g⁻¹ * h) * P).trace := by simp only [Matrix.mul_assoc]
    _ = (P⁻¹ * (Fup F g h * (h * g⁻¹ * h)) * P).trace := by
        rw [Matrix.nonsing_inv_mul Pᵀ hPT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (P * (P⁻¹ * (Fup F g h * (h * g⁻¹ * h)))).trace := Matrix.trace_mul_comm _ P
    _ = (Fup F g h * (h * g⁻¹ * h)).trace := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP, Matrix.one_mul]

end PowerHelpers

/-! ## 3. Global Parabolic Transfer and Main Harnack Theorems (BIS1 §5 & §1) -/

section MainHarnackTheorems

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [CompactSpace M] [Nonempty M]
  [IsManifold I ∞ M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {gN : ContMDiffNondegenerateMetric (I := IN) (M := N)} {n : ℕ}

omit [I.Boundaryless] [CompactSpace M] [Nonempty M] [IsManifold I ∞ M] in
private lemma gMatAt_congr_point {c : ℝ} (S : SpaceFormFlow I M gN c n)
    {y₁ y₂ : M} (hy : y₁ = y₂) (t : ℝ) (e : Module.Basis (Fin n) ℝ (TangentSpace I y₂)) :
    S.gMatAt y₁ t (hy.symm ▸ e) = S.gMatAt y₂ t e := by
  subst hy; rfl

omit [I.Boundaryless] [CompactSpace M] [Nonempty M] [IsManifold I ∞ M] in
private lemma hMatAt_congr_point {c : ℝ} (S : SpaceFormFlow I M gN c n)
    {y₁ y₂ : M} (hy : y₁ = y₂) (t : ℝ) (e : Module.Basis (Fin n) ℝ (TangentSpace I y₂)) :
    S.hMatAt y₁ t (hy.symm ▸ e) = S.hMatAt y₂ t e := by
  subst hy; rfl

omit [CompactSpace M] [Nonempty M] in
/-- Positive definiteness of `S.gMatAt y t e` and `S.hMatAt y t e` for any basis `e` and `t ∈ S.U`. -/
private lemma gMatAt_posDef {c : ℝ} (S : SpaceFormFlow I M gN c n) {y : M} {t : ℝ} (ht : t ∈ S.U)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I y)) : (S.gMatAt y t e).PosDef := by
  let C := S.chartFlowAt y
  have hq := S.origin_mem_chartDomain y ht
  have hgC : C.gMat (S.chartOrigin y, t) = S.gMatAt (S.chartMap y (S.chartOrigin y)) t (S.chartBasis y hq.1) :=
    S.chartFlowAt_gMat y hq
  have hg_pd : (S.gMatAt (S.chartMap y (S.chartOrigin y)) t (S.chartBasis y hq.1)).PosDef := by
    rw [← hgC]; exact C.gMat_posDef hq
  let e' : Module.Basis (Fin n) ℝ (TangentSpace I (S.chartMap y (S.chartOrigin y))) :=
    (S.chartMap_origin y).symm ▸ e
  obtain ⟨P, hP, _, hg_tr, _⟩ := S.basis_change_matrices (S.chartMap y (S.chartOrigin y)) t (S.chartBasis y hq.1) e'
  have hpd' : (S.gMatAt (S.chartMap y (S.chartOrigin y)) t e').PosDef := by
    rw [hg_tr]; exact posDef_conj hP hg_pd
  rwa [gMatAt_congr_point S (S.chartMap_origin y) t e] at hpd'

omit [CompactSpace M] [Nonempty M] in
private lemma hMatAt_posDef {c : ℝ} (S : SpaceFormFlow I M gN c n) {y : M} {t : ℝ} (ht : t ∈ S.U)
    (e : Module.Basis (Fin n) ℝ (TangentSpace I y)) : (S.hMatAt y t e).PosDef := by
  let C := S.chartFlowAt y
  have hq := S.origin_mem_chartDomain y ht
  have hhC : C.hMat (S.chartOrigin y, t) = S.hMatAt (S.chartMap y (S.chartOrigin y)) t (S.chartBasis y hq.1) :=
    S.chartFlowAt_hMat y hq
  have hh_pd : (S.hMatAt (S.chartMap y (S.chartOrigin y)) t (S.chartBasis y hq.1)).PosDef := by
    rw [← hhC]; exact C.hMat_posDef hq
  let e' : Module.Basis (Fin n) ℝ (TangentSpace I (S.chartMap y (S.chartOrigin y))) :=
    (S.chartMap_origin y).symm ▸ e
  obtain ⟨P, hP, _, _, hh_tr⟩ := S.basis_change_matrices (S.chartMap y (S.chartOrigin y)) t (S.chartBasis y hq.1) e'
  have hpd' : (S.hMatAt (S.chartMap y (S.chartOrigin y)) t e').PosDef := by
    rw [hh_tr]; exact posDef_conj hP hh_pd
  rwa [hMatAt_congr_point S (S.chartMap_origin y) t e] at hpd'

omit [I.Boundaryless] [CompactSpace M] [Nonempty M] [IsManifold I ∞ M] in
/-- Time-differentiability transfer from a smooth chart representative `φ`. -/
private lemma differentiableAt_in_chart {c : ℝ} (S : SpaceFormFlow I M gN c n)
    {q : M → ℝ → ℝ} {y₀ : M} {t₀ : ℝ} (ht₀ : t₀ ∈ S.U)
    {φ : (Fin n → ℝ) × ℝ → ℝ}
    (hφ_sm : ContDiffAt ℝ ∞ φ (S.chartOrigin y₀, t₀))
    (heq : ∀ p ∈ S.chartDomain y₀, φ p = q (S.chartMap y₀ p.1) p.2) :
    DifferentiableAt ℝ (q y₀) t₀ := by
  let u₀ := S.chartOrigin y₀
  have hev_t : q y₀ =ᶠ[𝓝 t₀] fun s : ℝ => φ (u₀, s) := by
    filter_upwards [S.hU_open.mem_nhds ht₀] with s hs
    rw [heq (u₀, s) (S.origin_mem_chartDomain y₀ hs), S.chartMap_origin y₀]
  have hdiff_s : DifferentiableAt ℝ (fun s : ℝ => φ (u₀, s)) t₀ :=
    (hφ_sm.differentiableAt (by simp)).comp t₀ ((differentiableAt_const u₀).prodMk differentiableAt_id)
  exact hdiff_s.congr_of_eventuallyEq hev_t

omit [CompactSpace M] [Nonempty M] in
/-- Transfer of `∂_t q ≥ (∂_t - □) φ` at a spatial minimum `y₀` from `chartFlowAt y₀`. -/
private lemma deriv_ge_parabolic_in_chart {c : ℝ} (S : SpaceFormFlow I M gN c n)
    (hmono : ∀ κ ∈ posCone n, ∀ i : Fin n, 0 < fderiv ℝ S.F.Φ κ (Pi.single i 1))
    {q : M → ℝ → ℝ} {y₀ : M} {t₀ : ℝ} (ht₀ : t₀ ∈ S.U)
    {φ : (Fin n → ℝ) × ℝ → ℝ}
    (hφ_sm : ContDiffAt ℝ ∞ φ (S.chartOrigin y₀, t₀))
    (heq : ∀ p ∈ S.chartDomain y₀, φ p = q (S.chartMap y₀ p.1) p.2)
    (hmin : IsMinOn (fun z => q z t₀) Set.univ y₀) :
    DifferentiableAt ℝ (q y₀) t₀ ∧
      pt φ (S.chartOrigin y₀, t₀) - (S.chartFlowAt y₀).box φ (S.chartOrigin y₀, t₀) ≤
        deriv (q y₀) t₀ := by
  let C := S.chartFlowAt y₀
  let u₀ := S.chartOrigin y₀
  have hq₀ : (u₀, t₀) ∈ S.chartDomain y₀ := S.origin_mem_chartDomain y₀ ht₀
  have hev_t : q y₀ =ᶠ[𝓝 t₀] fun s : ℝ => φ (u₀, s) := by
    filter_upwards [S.hU_open.mem_nhds ht₀] with s hs
    rw [heq (u₀, s) (S.origin_mem_chartDomain y₀ hs), S.chartMap_origin y₀]
  have hdiff_q : DifferentiableAt ℝ (q y₀) t₀ :=
    differentiableAt_in_chart S ht₀ hφ_sm heq
  have hderiv_eq : deriv (q y₀) t₀ = pt φ (u₀, t₀) := by
    rw [hev_t.deriv_eq, pt_eq_deriv_t (hφ_sm.differentiableAt (by simp))]
  have hloc_min : IsLocalMin (fun u : Fin n → ℝ => φ (u, t₀)) u₀ := by
    have hopen_u : IsOpen (S.coordCLE ⁻¹' (extChartAt I y₀).target) :=
      (isOpen_extChartAt_target y₀).preimage S.coordCLE.continuous
    filter_upwards [hopen_u.mem_nhds hq₀.1] with u hu
    rw [heq (u, t₀) ⟨hu, ht₀⟩, heq (u₀, t₀) hq₀, S.chartMap_origin y₀]
    exact hmin (Set.mem_univ _)
  have hbox_nn : 0 ≤ C.box φ (u₀, t₀) :=
    C.box_nonneg_of_isLocalMin (Fup_posDef S.F hmono (C.gMat_posDef hq₀) (C.hMat_posDef hq₀))
      (hφ_sm.of_le (by simp)) hloc_min
  exact ⟨hdiff_q, by linarith⟩

omit [CompactSpace M] [Nonempty M] in
/-- Intrinsic zero-order coefficient `b(y, t) = (β - θ)/(δ F) + F^{ij}(h²)_{ij} + d · tr(Ḟ)`. -/
private def coeffChi1 {c : ℝ} (S : SpaceFormFlow I M gN c n) (δ d : ℝ) (p : M × ℝ) : ℝ :=
  let C := S.chartFlowAt p.1
  let q := (S.chartOrigin p.1, p.2)
  (C.βVal q - C.θVal q) / (δ * C.Fval q) +
    (∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.h2Mat q i j) + d * C.trF q

omit [CompactSpace M] [Nonempty M] in
private lemma chartFlowAt_Fh2_eq_std {c : ℝ} (S : SpaceFormFlow I M gN c n)
    (y₀ : M) {q : (Fin n → ℝ) × ℝ} (hq : q ∈ S.chartDomain y₀) :
    ∑ i : Fin n, ∑ j : Fin n, (S.chartFlowAt y₀).Fup_c q i j * (S.chartFlowAt y₀).h2Mat q i j =
    ∑ i : Fin n, ∑ j : Fin n,
      Fup S.F (S.gMatAt (S.chartMap y₀ q.1) q.2 S.stdBasis)
              (S.hMatAt (S.chartMap y₀ q.1) q.2 S.stdBasis) i j *
      (S.hMatAt (S.chartMap y₀ q.1) q.2 S.stdBasis *
        (S.gMatAt (S.chartMap y₀ q.1) q.2 S.stdBasis)⁻¹ *
        S.hMatAt (S.chartMap y₀ q.1) q.2 S.stdBasis) i j := by
  obtain ⟨P, hP, _, hg_tr, hh_tr⟩ :=
    S.basis_change_matrices (S.chartMap y₀ q.1) q.2 S.stdBasis (S.chartBasis y₀ hq.1)
  unfold ChartFlow.Fup_c ChartFlow.h2Mat ChartFlow.ginv
  rw [S.chartFlowAt_gMat y₀ hq, S.chartFlowAt_hMat y₀ hq, hg_tr, hh_tr]
  exact Fup_h2_conj_invar S.F hP (gMatAt_posDef S hq.2 S.stdBasis) (hMatAt_posDef S hq.2 S.stdBasis)

omit [CompactSpace M] [Nonempty M] in
private lemma continuousOn_coeffChi1 {c : ℝ} (S : SpaceFormFlow I M gN c n)
    {δ d : ℝ} (hδ : δ ≠ 0) (hF_ne : ∀ y : M, ∀ t ∈ S.U, S.F_speed y t ≠ 0) :
    ContinuousOn (coeffChi1 S δ d) ((Set.univ : Set M) ×ˢ S.U) := by
  intro p hp
  let C₀ := S.chartFlowAt p.1
  let φ : (Fin n → ℝ) × ℝ → ℝ := fun q =>
    (C₀.βVal q - C₀.θVal q) / (δ * C₀.Fval q) +
      (∑ i : Fin n, ∑ j : Fin n, C₀.Fup_c q i j * C₀.h2Mat q i j) + d * C₀.trF q
  have hq₀ := S.origin_mem_chartDomain p.1 hp.2
  have hF_ne0 : δ * C₀.Fval (S.chartOrigin p.1, p.2) ≠ 0 := by
    rw [S.chartFlowAt_Fval p.1 hq₀, S.chartMap_origin p.1]
    exact mul_ne_zero hδ (hF_ne p.1 p.2 hp.2)
  have hφ_cont : ContinuousAt φ (S.chartOrigin p.1, p.2) := by
    refine ((((C₀.contDiffAt_βVal hq₀).sub (C₀.contDiffAt_θVal hq₀)).continuousAt.div
      ((contDiffAt_const.mul (C₀.contDiffAt_Fval hq₀)).continuousAt) hF_ne0).add ?_).add
      ((contDiffAt_const.mul (C₀.contDiffAt_trF hq₀)).continuousAt)
    exact (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (C₀.contDiffAt_Fup_entry hq₀ i j).mul (C₀.contDiffAt_h2Mat_entry hq₀ i j)).continuousAt
  refine (S.continuousAt_of_chart hp.2 (φ := φ) hφ_cont ?_).continuousWithinAt
  intro q hq
  let y := S.chartMap p.1 q.1
  let Cy := S.chartFlowAt y
  have hqy := S.origin_mem_chartDomain y hq.2
  have hβ_eq : C₀.βVal q = Cy.βVal (S.chartOrigin y, q.2) := by
    rw [S.chartFlowAt_βVal p.1 hq, S.chartFlowAt_βVal y hqy, S.chartMap_origin y]
  have hθ_eq : C₀.θVal q = Cy.θVal (S.chartOrigin y, q.2) := by
    rw [S.chartFlowAt_θVal p.1 hq, S.chartFlowAt_θVal y hqy, S.chartMap_origin y]
  have hF_eq : C₀.Fval q = Cy.Fval (S.chartOrigin y, q.2) := by
    rw [S.chartFlowAt_Fval p.1 hq, S.chartFlowAt_Fval y hqy, S.chartMap_origin y]
  have htr_eq : C₀.trF q = Cy.trF (S.chartOrigin y, q.2) := by
    rw [S.chartFlowAt_trF p.1 hq, S.chartFlowAt_trF y hqy, S.chartMap_origin y]
  have hFh2_eq : ∑ i, ∑ j, C₀.Fup_c q i j * C₀.h2Mat q i j =
      ∑ i, ∑ j, Cy.Fup_c (S.chartOrigin y, q.2) i j * Cy.h2Mat (S.chartOrigin y, q.2) i j := by
    rw [chartFlowAt_Fh2_eq_std S p.1 hq, chartFlowAt_Fh2_eq_std S y hqy, S.chartMap_origin y]
  unfold coeffChi1
  dsimp only [φ]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· / ·) (congrArg₂ (· - ·) hβ_eq hθ_eq) (congrArg (δ * ·) hF_eq)) hFh2_eq)
    (congrArg (d * ·) htr_eq)

/-- Continuity of the coefficient `b(y, t) = ((β - θ)/(δ F) + F^{ij}(h²)_{ij} + d · tr(Ḟ))` on
compact `M × [0, t₁]` yields a uniform bound `C₀ ≥ 0` on `|b(y, t)|`. -/
private lemma exists_bound_coeff_chi1 {c : ℝ} (S : SpaceFormFlow I M gN c n)
    {δ d t₁ : ℝ} (hδ : δ ≠ 0) (hF_ne : ∀ y : M, ∀ t ∈ S.U, S.F_speed y t ≠ 0)
    (ht₁_pos : 0 < t₁) (ht₁_lt : t₁ < S.T) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ (y : M) (t : ℝ), t ∈ Set.Icc 0 t₁ →
        let C := S.chartFlowAt y
        let q := (S.chartOrigin y, t)
        |((C.βVal q - C.θVal q) / (δ * C.Fval q) +
          (∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.h2Mat q i j) + d * C.trF q)| ≤ C₀ := by
  have hK_sub : (Set.univ : Set M) ×ˢ Set.Icc 0 t₁ ⊆ (Set.univ : Set M) ×ˢ S.U :=
    Set.prod_mono Subset.rfl fun t ht => S.hIco ⟨ht.1, lt_of_le_of_lt ht.2 ht₁_lt⟩
  have habs_cont : ContinuousOn (fun p : M × ℝ => |coeffChi1 S δ d p|) ((Set.univ : Set M) ×ˢ Set.Icc 0 t₁) :=
    continuous_abs.comp_continuousOn ((continuousOn_coeffChi1 S hδ hF_ne).mono hK_sub)
  have hK_ne : ((Set.univ : Set M) ×ˢ Set.Icc (0 : ℝ) t₁).Nonempty :=
    ⟨(Classical.arbitrary M, 0), trivial, le_rfl, ht₁_pos.le⟩
  obtain ⟨p_max, _, hp_max⟩ := (isCompact_univ.prod isCompact_Icc).exists_isMaxOn hK_ne habs_cont
  refine ⟨|coeffChi1 S δ d p_max|, abs_nonneg _, fun y t ht => ?_⟩
  have h : |coeffChi1 S δ d (y, t)| ≤ |coeffChi1 S δ d p_max| := hp_max ⟨trivial, ht⟩
  simpa only [coeffChi1] using h

/-! ### Remark 13: Euclidean Space (`c = 0`), Inverse-Concave `f` (pp. 1068–1069) -/

/-- **Remark 13 (Contracting Euclidean flows, pp. 1068–1069, Eqs. (5.1)–(5.6))**:
For `c = 0`, inverse-concave `f`, `F = f^α` (`α > 0`), and `δ ≥ α / (α + 1)`,
`∂_t F - b^{ij} ∇_i F ∇_j F + (δ / t) F > 0` for all `t ∈ (0, T)`. -/
theorem remark_13_contracting
    (S : SpaceFormFlow I M gN 0 n)
    (f : PosOneHomCurvatureFn n)
    (hinv : ConcaveOn ℝ (posCone n) f.op.dualΦ)
    {α δ : ℝ} (hα : 0 < α) (hδ : α / (α + 1) ≤ δ)
    (hF_eq : S.F = powerOp f α) :
    ∀ y : M, ∀ t ∈ Set.Ioo 0 S.T, 0 < S.Q_harnack δ y t := by
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hα (by linarith)) hδ
  have hcond : 0 ≤ α + 1 - α / δ := by
    have h1 : α / δ ≤ α + 1 := by
      rw [div_le_iff₀ hδ_pos]
      have := mul_le_mul_of_nonneg_right hδ (by linarith : 0 ≤ α + 1)
      rw [div_mul_cancel₀ _ (by linarith)] at this
      linarith
    linarith
  have hmono : ∀ κ ∈ posCone n, ∀ i : Fin n, 0 < fderiv ℝ S.F.Φ κ (Pi.single i 1) := by
    rw [hF_eq]; exact powerOp_mono f hα.ne'
  have hF_pos : ∀ y : M, ∀ t ∈ S.U, 0 < S.F_speed y t := fun y t ht => by
    refine S.F_speed_pos (fun κ hκ => ?_) ht
    rw [hF_eq, powerOp_Φ, realSgn_pos_of_pos hα, one_mul]
    exact Real.rpow_pos_of_pos (f.op_pos κ hκ) α
  intro y_arg t_arg ht_arg
  let t₁ : ℝ := (t_arg + S.T) / 2
  have ht₁_pos : 0 < t₁ := by dsimp only [t₁]; linarith [ht_arg.1, ht_arg.2]
  have ht₁_lt : t₁ < S.T := by dsimp only [t₁]; linarith [ht_arg.2]
  have ht_mem : t_arg ∈ Set.Icc 0 t₁ := ⟨ht_arg.1.le, by dsimp only [t₁]; linarith [ht_arg.2]⟩
  obtain ⟨C₀, hC₀, hC₀_bd⟩ := exists_bound_coeff_chi1 S (δ := δ) (d := 0) hδ_pos.ne'
    (fun y t ht => (hF_pos y t ht).ne') ht₁_pos ht₁_lt
  have hpos_chi1 : ∀ y : M, ∀ t ∈ Set.Icc 0 t₁, 0 < S.chi1 δ y t := by
    refine strict_parabolic_pos_linear ht₁_pos
      ((S.continuousOn_chi1 δ).mono (Set.prod_mono Subset.rfl fun t ht => S.hIco ⟨ht.1, lt_of_le_of_lt ht.2 ht₁_lt⟩))
      ?_ ?_ C₀ hC₀ ?_
    · intro y t ht
      have htU : t ∈ S.U := S.hIco ⟨ht.1.le, lt_of_le_of_lt ht.2 ht₁_lt⟩
      exact differentiableAt_in_chart S htU
        ((S.chartFlowAt y).contDiffAt_χ₁ δ (S.origin_mem_chartDomain y htU))
        (fun p hp => S.chartFlowAt_chi1 y δ hp)
    · intro y
      unfold SpaceFormFlow.chi1
      rw [zero_mul, zero_add]
      exact mul_pos hδ_pos (hF_pos y 0 (S.hIco ⟨le_rfl, S.hT⟩))
    · intro y t ht hmin hchi_pos
      have htU : t ∈ S.U := S.hIco ⟨ht.1.le, lt_of_le_of_lt ht.2 ht₁_lt⟩
      let C := S.chartFlowAt y
      let q := (S.chartOrigin y, t)
      have hq : q ∈ C.Ω := S.origin_mem_chartDomain y htU
      have htr := (deriv_ge_parabolic_in_chart S hmono htU
        (C.contDiffAt_χ₁ δ hq) (fun p hp => S.chartFlowAt_chi1 y δ hp) hmin).2
      have hF_q : C.Fval q ≠ 0 := by
        rw [S.chartFlowAt_Fval y hq, S.chartMap_origin y]; exact (hF_pos y t htU).ne'
      have hp12 := C.proposition_12 hq hδ_pos.ne' hF_q
      have hχ₁_eq : C.χ₁ δ q = S.chi1 δ y t := by
        have h := S.chartFlowAt_chi1 y δ hq
        simpa [C, q, S.chartMap_origin y, ChartFlow.χ₁] using h
      -- With `c = 0`, Eq. (4.11) simplifies to Eq. (5.1), and Eq. (5.6) gives nonnegativity of the `η` term:
      have h56 : 0 ≤ (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.ηMat q i j * C.ηMat q k l) +
          (∑ i, ∑ j, ∑ k, ∑ l, (2 * C.bMat q i l * C.Fup_c q j k -
            C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q)) * C.ηMat q i j * C.ηMat q k l) := by
        have hraw := eq_5_6_inverse_concave f hinv hα.ne' hδ_pos.ne' hcond
          (C.gMat_posDef hq) (C.hMat_posDef hq) (C.ηMat_symm hq)
        have hF_C : C.F = powerOp f α := hF_eq
        have h1 : Fhess (powerOp f α) (C.gMat q) (C.hMat q) (C.ηMat q) (C.ηMat q) =
            ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.ηMat q i j * C.ηMat q k l := by
          rw [Fhess_eq_sum _ (C.gMat_posDef hq) (C.hMat_posDef hq) (C.ηMat_symm hq) (C.ηMat_symm hq)]
          simp only [ChartFlow.Fhess_c, hF_C]
        have h2 : 2 * (∑ i, ∑ j, ∑ k, ∑ l, (C.hMat q)⁻¹ i l * Fup (powerOp f α) (C.gMat q) (C.hMat q) j k *
              C.ηMat q i j * C.ηMat q k l) -
            (δ * (powerOp f α).bilinVal (C.gMat q) (C.hMat q))⁻¹ *
              (∑ i, ∑ j, Fup (powerOp f α) (C.gMat q) (C.hMat q) i j * C.ηMat q i j) ^ 2 =
            ∑ i, ∑ j, ∑ k, ∑ l, (2 * C.bMat q i l * C.Fup_c q j k -
              C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q)) * C.ηMat q i j * C.ηMat q k l := by
          unfold ChartFlow.Fval ChartFlow.Fup_c ChartFlow.bMat
          rw [hF_C]
          set Fv := (powerOp f α).bilinVal (C.gMat q) (C.hMat q)
          set Fu := Fup (powerOp f α) (C.gMat q) (C.hMat q)
          have hsq : (δ * Fv)⁻¹ * (∑ i, ∑ j, Fu i j * C.ηMat q i j) ^ 2 =
              ∑ i, ∑ j, ∑ k, ∑ l, Fu i j * Fu k l / (δ * Fv) * C.ηMat q i j * C.ηMat q k l := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by
              rw [div_eq_mul_inv]; ring
          have hmul2 : 2 * (∑ i, ∑ j, ∑ k, ∑ l, (C.hMat q)⁻¹ i l * Fu j k * C.ηMat q i j * C.ηMat q k l) =
              ∑ i, ∑ j, ∑ k, ∑ l, 2 * (C.hMat q)⁻¹ i l * Fu j k * C.ηMat q i j * C.ηMat q k l := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
          rw [hsq, hmul2, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ => by ring
        rw [← h1, ← h2]; dsimp only at hraw; linarith
      simp only [zero_mul, mul_zero, zero_div, add_zero] at hp12
      have hbd := hC₀_bd y t ⟨ht.1.le, ht.2⟩
      simp only [zero_mul, add_zero] at hbd
      have hcoeff_ge : -C₀ ≤ (C.βVal q - C.θVal q) / (δ * C.Fval q) +
          ∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j := (abs_le.mp hbd).1
      have hmul_b := mul_le_mul_of_nonneg_right hcoeff_ge hchi_pos.le
      have hmul_t : 0 ≤ t * ((∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.ηMat q i j * C.ηMat q k l) +
          (∑ i, ∑ j, ∑ k, ∑ l, (2 * C.bMat q i l * C.Fup_c q j k -
            C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q)) * C.ηMat q i j * C.ηMat q k l)) :=
        mul_nonneg ht.1.le h56
      change _ ≤ deriv (S.chi1 δ y) t
      rw [hχ₁_eq] at hp12
      dsimp only [q] at hp12 htr hmul_b
      linarith
  rw [S.Q_harnack_eq_div δ y_arg ht_arg.1.ne']
  exact div_pos (hpos_chi1 y_arg t_arg ht_mem) ht_arg.1

/-- **Remark 13 (Expanding Euclidean flows, pp. 1068–1069, Eqs. (5.1)–(5.6))**:
For `c = 0`, inverse-concave `f`, `F = -f^{-β}` (`0 < β < 1`), and `δ ≤ β / (β - 1)`,
`∂_t F - b^{ij} ∇_i F ∇_j F + (δ / t) F > 0` for all `t ∈ (0, T)`. -/
theorem remark_13_expanding
    (S : SpaceFormFlow I M gN 0 n)
    (f : PosOneHomCurvatureFn n)
    (hinv : ConcaveOn ℝ (posCone n) f.op.dualΦ)
    {β δ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : δ ≤ β / (β - 1))
    (hF_eq : S.F = powerOp f (-β)) :
    ∀ y : M, ∀ t ∈ Set.Ioo 0 S.T, 0 < S.Q_harnack δ y t := by
  have hβm1_neg : β - 1 < 0 := by linarith
  have hδ_neg : δ < 0 := lt_of_le_of_lt hδ (div_neg_of_pos_of_neg hβ0 hβm1_neg)
  have hα_ne : -β ≠ 0 := neg_ne_zero.mpr hβ0.ne'
  have hcond : 0 ≤ (-β) + 1 - (-β) / δ := by
    have h1 : β / (β - 1) ≥ δ := hδ
    have h2 : (-β) / δ ≤ 1 - β := by
      rw [div_le_iff_of_neg hδ_neg]
      have hmul := mul_le_mul_of_nonpos_right hδ hβm1_neg.le
      rw [div_mul_cancel₀ _ hβm1_neg.ne] at hmul
      linarith
    linarith
  have hmono : ∀ κ ∈ posCone n, ∀ i : Fin n, 0 < fderiv ℝ S.F.Φ κ (Pi.single i 1) := by
    rw [hF_eq]; exact powerOp_mono f hα_ne
  have hF_neg : ∀ y : M, ∀ t ∈ S.U, S.F_speed y t < 0 := fun y t ht => by
    let C := S.chartFlowAt y
    have hq := S.origin_mem_chartDomain y ht
    rw [← S.chartMap_origin y, ← S.chartFlowAt_Fval y hq]
    obtain ⟨P, Q, κ, hκ, hQP, hPQ, _, _, hW⟩ :=
      exists_simultaneous_diagonalization (C.gMat_posDef hq) (C.hMat_posDef hq)
    unfold ChartFlow.Fval OperatorCurvatureFn.bilinVal
    change S.F.val ((C.gMat (S.chartOrigin y, t))⁻¹ * matSym (C.hMat (S.chartOrigin y, t))) < 0
    rw [matSym_eq_self (C.hMat_symm hq), hW, S.F.val_conj P Q (Matrix.diagonal κ) hQP hPQ,
      S.F.val_diagonal, hF_eq, powerOp_Φ, realSgn_neg_of_neg (neg_lt_zero.mpr hβ0)]
    have hpos : 0 < (f.op.Φ κ) ^ (-β) := Real.rpow_pos_of_pos (f.op_pos κ hκ) (-β)
    linarith
  intro y_arg t_arg ht_arg
  let t₁ : ℝ := (t_arg + S.T) / 2
  have ht₁_pos : 0 < t₁ := by dsimp only [t₁]; linarith [ht_arg.1, ht_arg.2]
  have ht₁_lt : t₁ < S.T := by dsimp only [t₁]; linarith [ht_arg.2]
  have ht_mem : t_arg ∈ Set.Icc 0 t₁ := ⟨ht_arg.1.le, by dsimp only [t₁]; linarith [ht_arg.2]⟩
  obtain ⟨C₀, hC₀, hC₀_bd⟩ := exists_bound_coeff_chi1 S (δ := δ) (d := 0) hδ_neg.ne
    (fun y t ht => (hF_neg y t ht).ne) ht₁_pos ht₁_lt
  have hpos_chi1 : ∀ y : M, ∀ t ∈ Set.Icc 0 t₁, 0 < S.chi1 δ y t := by
    refine strict_parabolic_pos_linear ht₁_pos
      ((S.continuousOn_chi1 δ).mono (Set.prod_mono Subset.rfl fun t ht => S.hIco ⟨ht.1, lt_of_le_of_lt ht.2 ht₁_lt⟩))
      ?_ ?_ C₀ hC₀ ?_
    · intro y t ht
      have htU : t ∈ S.U := S.hIco ⟨ht.1.le, lt_of_le_of_lt ht.2 ht₁_lt⟩
      exact differentiableAt_in_chart S htU
        ((S.chartFlowAt y).contDiffAt_χ₁ δ (S.origin_mem_chartDomain y htU))
        (fun p hp => S.chartFlowAt_chi1 y δ hp)
    · intro y
      unfold SpaceFormFlow.chi1
      rw [zero_mul, zero_add]
      exact mul_pos_of_neg_of_neg hδ_neg (hF_neg y 0 (S.hIco ⟨le_rfl, S.hT⟩))
    · intro y t ht hmin hchi_pos
      have htU : t ∈ S.U := S.hIco ⟨ht.1.le, lt_of_le_of_lt ht.2 ht₁_lt⟩
      let C := S.chartFlowAt y
      let q := (S.chartOrigin y, t)
      have hq : q ∈ C.Ω := S.origin_mem_chartDomain y htU
      have htr := (deriv_ge_parabolic_in_chart S hmono htU
        (C.contDiffAt_χ₁ δ hq) (fun p hp => S.chartFlowAt_chi1 y δ hp) hmin).2
      have hF_q : C.Fval q ≠ 0 := by
        rw [S.chartFlowAt_Fval y hq, S.chartMap_origin y]; exact (hF_neg y t htU).ne
      have hp12 := C.proposition_12 hq hδ_neg.ne hF_q
      have hχ₁_eq : C.χ₁ δ q = S.chi1 δ y t := by
        have h := S.chartFlowAt_chi1 y δ hq
        simpa [C, q, S.chartMap_origin y, ChartFlow.χ₁] using h
      have h56 : 0 ≤ (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.ηMat q i j * C.ηMat q k l) +
          (∑ i, ∑ j, ∑ k, ∑ l, (2 * C.bMat q i l * C.Fup_c q j k -
            C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q)) * C.ηMat q i j * C.ηMat q k l) := by
        have hraw := eq_5_6_inverse_concave f hinv hα_ne hδ_neg.ne hcond
          (C.gMat_posDef hq) (C.hMat_posDef hq) (C.ηMat_symm hq)
        have hF_C : C.F = powerOp f (-β) := hF_eq
        have h1 : Fhess (powerOp f (-β)) (C.gMat q) (C.hMat q) (C.ηMat q) (C.ηMat q) =
            ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.ηMat q i j * C.ηMat q k l := by
          rw [Fhess_eq_sum _ (C.gMat_posDef hq) (C.hMat_posDef hq) (C.ηMat_symm hq) (C.ηMat_symm hq)]
          simp only [ChartFlow.Fhess_c, hF_C]
        have h2 : 2 * (∑ i, ∑ j, ∑ k, ∑ l, (C.hMat q)⁻¹ i l * Fup (powerOp f (-β)) (C.gMat q) (C.hMat q) j k *
              C.ηMat q i j * C.ηMat q k l) -
            (δ * (powerOp f (-β)).bilinVal (C.gMat q) (C.hMat q))⁻¹ *
              (∑ i, ∑ j, Fup (powerOp f (-β)) (C.gMat q) (C.hMat q) i j * C.ηMat q i j) ^ 2 =
            ∑ i, ∑ j, ∑ k, ∑ l, (2 * C.bMat q i l * C.Fup_c q j k -
              C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q)) * C.ηMat q i j * C.ηMat q k l := by
          unfold ChartFlow.Fval ChartFlow.Fup_c ChartFlow.bMat
          rw [hF_C]
          set Fv := (powerOp f (-β)).bilinVal (C.gMat q) (C.hMat q)
          set Fu := Fup (powerOp f (-β)) (C.gMat q) (C.hMat q)
          have hsq : (δ * Fv)⁻¹ * (∑ i, ∑ j, Fu i j * C.ηMat q i j) ^ 2 =
              ∑ i, ∑ j, ∑ k, ∑ l, Fu i j * Fu k l / (δ * Fv) * C.ηMat q i j * C.ηMat q k l := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by
              rw [div_eq_mul_inv]; ring
          have hmul2 : 2 * (∑ i, ∑ j, ∑ k, ∑ l, (C.hMat q)⁻¹ i l * Fu j k * C.ηMat q i j * C.ηMat q k l) =
              ∑ i, ∑ j, ∑ k, ∑ l, 2 * (C.hMat q)⁻¹ i l * Fu j k * C.ηMat q i j * C.ηMat q k l := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
          rw [hsq, hmul2, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ => by ring
        rw [← h1, ← h2]; dsimp only at hraw; linarith
      simp only [zero_mul, mul_zero, zero_div, add_zero] at hp12
      have hbd := hC₀_bd y t ⟨ht.1.le, ht.2⟩
      simp only [zero_mul, add_zero] at hbd
      have hcoeff_ge : -C₀ ≤ (C.βVal q - C.θVal q) / (δ * C.Fval q) +
          ∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j := (abs_le.mp hbd).1
      have hmul_b := mul_le_mul_of_nonneg_right hcoeff_ge hchi_pos.le
      have hmul_t : 0 ≤ t * ((∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * C.ηMat q i j * C.ηMat q k l) +
          (∑ i, ∑ j, ∑ k, ∑ l, (2 * C.bMat q i l * C.Fup_c q j k -
            C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q)) * C.ηMat q i j * C.ηMat q k l)) :=
        mul_nonneg ht.1.le h56
      change _ ≤ deriv (S.chi1 δ y) t
      rw [hχ₁_eq] at hp12
      dsimp only [q] at hp12 htr hmul_b
      linarith
  rw [S.Q_harnack_eq_div δ y_arg ht_arg.1.ne']
  exact div_pos (hpos_chi1 y_arg t_arg ht_mem) ht_arg.1

/-! ### Theorem 15: Convex `f`, `F = f^p`, `0 < p ≤ 1`, `c ≥ 0` (pp. 1070–1071) -/

/-- **Theorem 15** (§5, pp. 1070–1071, **Eqs. (5.8)–(5.13)**):
Let `f` be a strictly monotone, 1-homogeneous, convex curvature function, `0 < p ≤ 1`,
`F = f^p`, and `c ≥ 0`. Then under flow (1.1),
`∂_t F - b^{ij} ∇_i F ∇_j F + (p / (p + 1)) F / t > 0` for all `t ∈ (0, T)`. -/
theorem theorem_15 (hn : 1 ≤ n) {c : ℝ} (hc : 0 ≤ c)
    (S : SpaceFormFlow I M gN c n)
    (f : PosOneHomCurvatureFn n)
    (hconv : ConvexOn ℝ (posCone n) f.Φ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hF_eq : S.F = powerOp f p) :
    ∀ y : M, ∀ t ∈ Set.Ioo 0 S.T, 0 < S.Q_harnack (p / (p + 1)) y t := by
  let δ : ℝ := p / (p + 1)
  have hδ_pos : 0 < δ := div_pos hp0 (by linarith)
  have hmono : ∀ κ ∈ posCone n, ∀ i : Fin n, 0 < fderiv ℝ S.F.Φ κ (Pi.single i 1) := by
    rw [hF_eq]; exact powerOp_mono f hp0.ne'
  have hF_pos : ∀ y : M, ∀ t ∈ S.U, 0 < S.F_speed y t := fun y t ht => by
    refine S.F_speed_pos (fun κ hκ => ?_) ht
    rw [hF_eq, powerOp_Φ, realSgn_pos_of_pos hp0, one_mul]
    exact Real.rpow_pos_of_pos (f.op_pos κ hκ) p
  intro y_arg t_arg ht_arg
  let t₁ : ℝ := (t_arg + S.T) / 2
  have ht₁_pos : 0 < t₁ := by dsimp only [t₁]; linarith [ht_arg.1, ht_arg.2]
  have ht₁_lt : t₁ < S.T := by dsimp only [t₁]; linarith [ht_arg.2]
  have ht_mem : t_arg ∈ Set.Icc 0 t₁ := ⟨ht_arg.1.le, by dsimp only [t₁]; linarith [ht_arg.2]⟩
  let d_coeff : ℝ := c * ((δ - 1) / δ) - 2 * c * ((1 - p) / p)
  obtain ⟨C₀, hC₀, hC₀_bd⟩ := exists_bound_coeff_chi1 S (δ := δ) (d := d_coeff) hδ_pos.ne'
    (fun y t ht => (hF_pos y t ht).ne') ht₁_pos ht₁_lt
  have hpos_chi1 : ∀ y : M, ∀ t ∈ Set.Icc 0 t₁, 0 < S.chi1 δ y t := by
    refine strict_parabolic_pos_linear ht₁_pos
      ((S.continuousOn_chi1 δ).mono (Set.prod_mono Subset.rfl fun t ht => S.hIco ⟨ht.1, lt_of_le_of_lt ht.2 ht₁_lt⟩))
      ?_ ?_ C₀ hC₀ ?_
    · intro y t ht
      have htU : t ∈ S.U := S.hIco ⟨ht.1.le, lt_of_le_of_lt ht.2 ht₁_lt⟩
      exact differentiableAt_in_chart S htU
        ((S.chartFlowAt y).contDiffAt_χ₁ δ (S.origin_mem_chartDomain y htU))
        (fun p hp => S.chartFlowAt_chi1 y δ hp)
    · intro y
      unfold SpaceFormFlow.chi1
      rw [zero_mul, zero_add]
      exact mul_pos hδ_pos (hF_pos y 0 (S.hIco ⟨le_rfl, S.hT⟩))
    · intro y t ht hmin hchi_pos
      have htU : t ∈ S.U := S.hIco ⟨ht.1.le, lt_of_le_of_lt ht.2 ht₁_lt⟩
      let C := S.chartFlowAt y
      let q := (S.chartOrigin y, t)
      have hq : q ∈ C.Ω := S.origin_mem_chartDomain y htU
      have htr := (deriv_ge_parabolic_in_chart S hmono htU
        (C.contDiffAt_χ₁ δ hq) (fun p hp => S.chartFlowAt_chi1 y δ hp) hmin).2
      have hF_q_pos : 0 < C.Fval q := by
        rw [S.chartFlowAt_Fval y hq, S.chartMap_origin y]; exact hF_pos y t htU
      have hf_q_pos : 0 < f.op.bilinVal (C.gMat q) (C.hMat q) :=
        posOneHom_bilinVal_pos f (C.gMat_posDef hq) (C.hMat_posDef hq)
      have htrF_pos : 0 < C.trF q := by
        unfold ChartFlow.trF; rw [show C.F = powerOp f p from hF_eq]
        exact powerOp_trFdot_pos hn f hp0.ne' (C.gMat_posDef hq) (C.hMat_posDef hq)
      have hp12 := C.proposition_12 hq hδ_pos.ne' hF_q_pos.ne'
      have hχ₁_eq : C.χ₁ δ q = S.chi1 δ y t := by
        have h := S.chartFlowAt_chi1 y δ hq
        simpa [C, q, S.chartMap_origin y, ChartFlow.χ₁] using h
      have hF_C : C.F = powerOp f p := hF_eq
      -- 1. Eq. (5.9) via Lemma 14: `2 b^{il} F^{jk} η_{ij} η_{kl} ≥ (2 / (p F)) (F^{ij} η_{ij})²`:
      have h59 : (2 / (p * C.Fval q)) * (∑ i, ∑ j, C.Fup_c q i j * C.ηMat q i j) ^ 2 ≤
          ∑ i, ∑ j, ∑ k, ∑ l, 2 * C.bMat q i l * C.Fup_c q j k * C.ηMat q i j * C.ηMat q k l := by
        have h14 := lemma_14_sep f (C.gMat_posDef hq) (C.hMat_posDef hq) (C.ηMat_symm hq)
        have hFup_eq : C.Fup_c q = (p * (f.op.bilinVal (C.gMat q) (C.hMat q)) ^ (p - 1)) • Fup f.op (C.gMat q) (C.hMat q) := by
          unfold ChartFlow.Fup_c; rw [hF_C, eq_5_5_first f hp0.ne' (C.gMat_posDef hq) (C.hMat_posDef hq), abs_of_pos hp0]
        have hFval_eq : C.Fval q = (f.op.bilinVal (C.gMat q) (C.hMat q)) ^ p := by
          unfold ChartFlow.Fval; rw [hF_C, powerOp_bilinVal, realSgn_pos_of_pos hp0, one_mul]
        have hηs : ∀ a b, C.ηMat q b a = C.ηMat q a b := fun a b => by
          have := congrFun (congrFun (C.ηMat_symm hq) a) b; simpa [Matrix.transpose_apply] using this
        have hsum_Fη : ∑ i, ∑ j, C.Fup_c q i j * C.ηMat q i j =
            p * (f.op.bilinVal (C.gMat q) (C.hMat q)) ^ (p - 1) *
              ∑ i, ∑ j, Fup f.op (C.gMat q) (C.hMat q) i j * C.ηMat q i j := by
          rw [hFup_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by
            simp only [Matrix.smul_apply, smul_eq_mul]; ring
        have hquad_re : ∑ i, ∑ j, ∑ k, ∑ l, 2 * C.bMat q i l * C.Fup_c q j k * C.ηMat q i j * C.ηMat q k l =
            2 * (p * (f.op.bilinVal (C.gMat q) (C.hMat q)) ^ (p - 1)) *
              ∑ i, ∑ j, ∑ k, ∑ l, Fup f.op (C.gMat q) (C.hMat q) i k * (C.hMat q)⁻¹ j l * C.ηMat q i j * C.ηMat q k l := by
          rw [hFup_eq]
          calc ∑ i, ∑ j, ∑ k, ∑ l, 2 * C.bMat q i l * ((p * f.op.bilinVal (C.gMat q) (C.hMat q) ^ (p - 1)) •
                Fup f.op (C.gMat q) (C.hMat q)) j k * C.ηMat q i j * C.ηMat q k l
              = ∑ j, ∑ i, ∑ k, ∑ l, (2 * (p * f.op.bilinVal (C.gMat q) (C.hMat q) ^ (p - 1))) *
                  (Fup f.op (C.gMat q) (C.hMat q) j k * (C.hMat q)⁻¹ i l * C.ηMat q j i * C.ηMat q k l) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
                  Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
                    simp only [Matrix.smul_apply, smul_eq_mul, hηs i j]; unfold ChartFlow.bMat; ring
            _ = _ := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
        rw [hsum_Fη, hquad_re, hFval_eq]
        have hfac_pos : 0 < 2 * (p * f.op.bilinVal (C.gMat q) (C.hMat q) ^ (p - 1)) := by positivity
        have hmul := mul_le_mul_of_nonneg_left h14 hfac_pos.le
        have hpow : (f.op.bilinVal (C.gMat q) (C.hMat q) ^ (p - 1)) ^ 2 / f.op.bilinVal (C.gMat q) (C.hMat q) ^ p =
            f.op.bilinVal (C.gMat q) (C.hMat q) ^ (p - 1) * (f.op.bilinVal (C.gMat q) (C.hMat q))⁻¹ := by
          rw [sq, ← Real.rpow_add hf_q_pos, ← Real.rpow_sub hf_q_pos, ← Real.rpow_neg_one, ← Real.rpow_add hf_q_pos]
          congr 1; ring
        have hEq : 2 / (p * f.op.bilinVal (C.gMat q) (C.hMat q) ^ p) *
            (p * f.op.bilinVal (C.gMat q) (C.hMat q) ^ (p - 1) * ∑ i, ∑ j, Fup f.op (C.gMat q) (C.hMat q) i j * C.ηMat q i j) ^ 2 =
            2 * (p * f.op.bilinVal (C.gMat q) (C.hMat q) ^ (p - 1)) *
              ((f.op.bilinVal (C.gMat q) (C.hMat q))⁻¹ * (∑ i, ∑ j, Fup f.op (C.gMat q) (C.hMat q) i j * C.ηMat q i j) ^ 2) := by
          have hFp_ne : f.op.bilinVal (C.gMat q) (C.hMat q) ^ p ≠ 0 := (Real.rpow_pos_of_pos hf_q_pos p).ne'
          calc 2 / (p * f.op.bilinVal (C.gMat q) (C.hMat q) ^ p) *
                (p * f.op.bilinVal (C.gMat q) (C.hMat q) ^ (p - 1) * ∑ i, ∑ j, Fup f.op (C.gMat q) (C.hMat q) i j * C.ηMat q i j) ^ 2
              = 2 * p * ((f.op.bilinVal (C.gMat q) (C.hMat q) ^ (p - 1)) ^ 2 / f.op.bilinVal (C.gMat q) (C.hMat q) ^ p) *
                  (∑ i, ∑ j, Fup f.op (C.gMat q) (C.hMat q) i j * C.ηMat q i j) ^ 2 := by
                field_simp [hp0.ne', hFp_ne]
            _ = _ := by rw [hpow]; ring
        linarith
      -- 2. Eq. (5.10)–(5.11): combine with `-F^{ij} F^{kl}/(δ F) η_{ij} η_{kl}` and shift to `X = η + c F g`:
      let X : Matrix (Fin n) (Fin n) ℝ := C.ηMat q + (c * C.Fval q) • C.gMat q
      have hX_sym : Xᵀ = X := by
        dsimp only [X]; rw [Matrix.transpose_add, Matrix.transpose_smul, C.ηMat_symm hq, C.gMat_symm q]
      have hFX : ∑ i, ∑ j, C.Fup_c q i j * X i j =
          (∑ i, ∑ j, C.Fup_c q i j * C.ηMat q i j) + c * C.Fval q * C.trF q := by
        have htr_sum : ∑ i, ∑ j, C.Fup_c q i j * C.gMat q i j = C.trF q := by
          unfold ChartFlow.trF; rw [trFdot_eq_sum _ (C.gMat_posDef hq) (C.hMat_posDef hq)]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            unfold ChartFlow.Fup_c; ring
        dsimp only [X]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
        congr 1
        rw [← htr_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      have h510 : t * (((1 - p) / p) * (C.Fval q)⁻¹ * (∑ i, ∑ j, C.Fup_c q i j * X i j) ^ 2) -
          2 * c * ((1 - p) / p) * C.trF q * C.χ₁ δ q +
          2 * δ * c * ((1 - p) / p) * C.Fval q * C.trF q +
          t * c ^ 2 * ((1 - p) / p) * C.Fval q * (C.trF q) ^ 2 ≤
          t * (∑ i, ∑ j, ∑ k, ∑ l, (2 * C.bMat q i l * C.Fup_c q j k -
            C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q)) * C.ηMat q i j * C.ηMat q k l) := by
        have hsplit_b : ∑ i, ∑ j, ∑ k, ∑ l, (2 * C.bMat q i l * C.Fup_c q j k -
              C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q)) * C.ηMat q i j * C.ηMat q k l =
            (∑ i, ∑ j, ∑ k, ∑ l, 2 * C.bMat q i l * C.Fup_c q j k * C.ηMat q i j * C.ηMat q k l) -
            (∑ i, ∑ j, C.Fup_c q i j * C.ηMat q i j) ^ 2 / (δ * C.Fval q) := by
          have hsq : (∑ i, ∑ j, C.Fup_c q i j * C.ηMat q i j) ^ 2 / (δ * C.Fval q) =
              ∑ i, ∑ j, ∑ k, ∑ l, C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q) * C.ηMat q i j * C.ηMat q k l := by
            have h1 : (∑ i, ∑ j, C.Fup_c q i j * C.ηMat q i j) ^ 2 =
                (∑ i, ∑ j, C.Fup_c q i j * C.ηMat q i j) * (∑ k, ∑ l, C.Fup_c q k l * C.ηMat q k l) := by ring
            rw [h1, Finset.sum_mul, Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul, Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun l _ => by ring
          rw [hsq, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ => by ring
        have hstep : ((1 - p) / p) * (C.Fval q)⁻¹ * (∑ i, ∑ j, C.Fup_c q i j * C.ηMat q i j) ^ 2 ≤
            ∑ i, ∑ j, ∑ k, ∑ l, (2 * C.bMat q i l * C.Fup_c q j k -
              C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q)) * C.ηMat q i j * C.ηMat q k l := by
          rw [hsplit_b]
          have hcoef : 2 / (p * C.Fval q) * (∑ i, ∑ j, C.Fup_c q i j * C.ηMat q i j) ^ 2 -
              (∑ i, ∑ j, C.Fup_c q i j * C.ηMat q i j) ^ 2 / (δ * C.Fval q) =
              ((1 - p) / p) * (C.Fval q)⁻¹ * (∑ i, ∑ j, C.Fup_c q i j * C.ηMat q i j) ^ 2 := by
            dsimp only [δ]; field_simp [hp0.ne', hF_q_pos.ne']; ring
          linarith [h59]
        have hmul_t := mul_le_mul_of_nonneg_left hstep ht.1.le
        -- Eq. (5.11): `t * (F^{ij} η_{ij}) = χ₁ - δ F - t c F tr(Ḟ)`:
        have h511 : t * (∑ i, ∑ j, C.Fup_c q i j * C.ηMat q i j) =
            C.χ₁ δ q - δ * C.Fval q - t * c * C.Fval q * C.trF q := by
          rw [C.Fup_contract_ηMat hq, C.χ₁_eq_χ₂_add hq]; unfold ChartFlow.χ₂
          change t * (C.βVal q - C.θVal q) =
            (t * (C.βVal q - C.θVal q) + δ * C.Fval q + t * c * C.trF q * C.Fval q) -
            δ * C.Fval q - t * c * C.Fval q * C.trF q
          ring
        have hshift : t * (((1 - p) / p) * (C.Fval q)⁻¹ * (∑ i, ∑ j, C.Fup_c q i j * C.ηMat q i j) ^ 2) =
            t * (((1 - p) / p) * (C.Fval q)⁻¹ * (∑ i, ∑ j, C.Fup_c q i j * X i j) ^ 2) -
            2 * c * ((1 - p) / p) * C.trF q * C.χ₁ δ q +
            2 * δ * c * ((1 - p) / p) * C.Fval q * C.trF q +
            t * c ^ 2 * ((1 - p) / p) * C.Fval q * (C.trF q) ^ 2 := by
          rw [hFX]
          set A := ∑ i, ∑ j, C.Fup_c q i j * C.ηMat q i j
          have h511' : C.χ₁ δ q = t * A + δ * C.Fval q + t * c * C.Fval q * C.trF q := by linarith
          rw [h511']
          field_simp [hp0.ne', hF_q_pos.ne']
          ring
        linarith
      -- 3. Eq. (5.12): `F^{ij,kl} X_{ij} X_{kl} + ((1 - p)/p) F⁻¹ (F^{ij} X_{ij})² = p f^{p-1} f^{ij,kl} X_{ij} X_{kl} ≥ 0`:
      have h512 : 0 ≤ (∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * (C.ηMat q i j + c * C.Fval q * C.gMat q i j) *
            (C.ηMat q k l + c * C.Fval q * C.gMat q k l)) +
          ((1 - p) / p) * (C.Fval q)⁻¹ * (∑ i, ∑ j, C.Fup_c q i j * X i j) ^ 2 := by
        have h1 := eq_5_12 f hp0 (C.gMat_posDef hq) (C.hMat_posDef hq) hX_sym
        dsimp only at h1
        have hconv_op : ConvexOn ℝ (posCone n) f.op.Φ := by
          refine ⟨convex_posCone n, fun x hx y hy a b ha hb hab => ?_⟩
          rw [f.op_eq hx, f.op_eq hy, f.op_eq (convex_posCone n hx hy ha hb hab)]
          exact hconv.2 hx hy ha hb hab
        have hf_nn : 0 ≤ Fhess f.op (C.gMat q) (C.hMat q) X X :=
          Fhess_nonneg_of_convexOn f.op hconv_op (C.gMat_posDef hq) (C.hMat_posDef hq) hX_sym
        have hhess_eq : Fhess (powerOp f p) (C.gMat q) (C.hMat q) X X =
            ∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l * (C.ηMat q i j + c * C.Fval q * C.gMat q i j) *
              (C.ηMat q k l + c * C.Fval q * C.gMat q k l) := by
          rw [Fhess_eq_sum _ (C.gMat_posDef hq) (C.hMat_posDef hq) hX_sym hX_sym]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
              simp only [ChartFlow.Fhess_c, hF_C, X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have hF_eq1 : (powerOp f p).bilinVal (C.gMat q) (C.hMat q) = C.Fval q := by
          unfold ChartFlow.Fval; rw [hF_C]
        have hFup_eq1 : Fup (powerOp f p) (C.gMat q) (C.hMat q) = C.Fup_c q := by
          unfold ChartFlow.Fup_c; rw [hF_C]
        rw [hhess_eq, hF_eq1, hFup_eq1] at h1
        rw [h1]
        exact mul_nonneg (mul_nonneg hp0.le (Real.rpow_pos_of_pos hf_q_pos _).le) hf_nn
      -- 4. Eq. (5.13): gradient term `((F^{ij} h_{ij} + F) b^{ir} - 2 F^{ir}) b_r^j ∇_i F ∇_j F ≥ 0`:
      have h513 : 0 ≤ ((∑ i, ∑ j, C.Fup_c q i j * C.hMat q i j) + C.Fval q) *
            (∑ i, ∑ j, (C.bMat q * C.gMat q * C.bMat q) i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) -
          2 * (∑ k, ∑ l, ∑ j, (C.bMat q * C.gMat q) j k * C.Fup_c q k l *
            C.cov1 C.Fval q l * C.cov1 C.Fval q j) := by
        have hraw := eq_5_13 f hp0 hp1 (C.gMat_posDef hq) (C.hMat_posDef hq) (fun i => C.cov1 C.Fval q i)
        have hFup_eq : (p * (f.op.bilinVal (C.gMat q) (C.hMat q)) ^ (p - 1)) • Fup f.op (C.gMat q) (C.hMat q) =
            C.Fup_c q := by
          unfold ChartFlow.Fup_c; rw [hF_C, eq_5_5_first f hp0.ne' (C.gMat_posDef hq) (C.hMat_posDef hq), abs_of_pos hp0]
        have hFval_eq : (f.op.bilinVal (C.gMat q) (C.hMat q)) ^ p = C.Fval q := by
          unfold ChartFlow.Fval; rw [hF_C, powerOp_bilinVal, realSgn_pos_of_pos hp0, one_mul]
        dsimp only at hraw
        rw [hFup_eq, hFval_eq] at hraw
        set A : ℝ := (∑ a, ∑ c_1, C.Fup_c q a c_1 * C.hMat q a c_1) + C.Fval q
        set v : Fin n → ℝ := fun i => C.cov1 C.Fval q i
        have hbg_sym : ∀ r j, (C.gMat q * (C.hMat q)⁻¹) r j = (C.bMat q * C.gMat q) j r := fun r j => by
          have hT : (C.bMat q * C.gMat q)ᵀ = C.gMat q * (C.hMat q)⁻¹ := by
            rw [Matrix.transpose_mul, C.gMat_symm q, C.bMat_symm hq]; rfl
          have h := congrFun (congrFun hT r) j
          simpa [Matrix.transpose_apply] using h.symm
        have hFup_s : ∀ i r, C.Fup_c q i r = C.Fup_c q r i := fun i r => by
          have h := congrFun (congrFun (Fup_symm C.F (C.gMat_posDef hq) (C.hMat_posDef hq)) r) i
          simpa [Matrix.transpose_apply, ChartFlow.Fup_c] using h
        have hrewrite :
            ∑ i, ∑ r, ∑ j, (A * (C.hMat q)⁻¹ i r - 2 * C.Fup_c q i r) *
                (C.gMat q * (C.hMat q)⁻¹) r j * v i * v j =
            A * (∑ i, ∑ j, (C.bMat q * C.gMat q * C.bMat q) i j * v i * v j) -
            2 * (∑ k, ∑ l, ∑ j, (C.bMat q * C.gMat q) j k * C.Fup_c q k l * v l * v j) := by
          have hsplit : ∑ i, ∑ r, ∑ j, (A * (C.hMat q)⁻¹ i r - 2 * C.Fup_c q i r) *
                (C.gMat q * (C.hMat q)⁻¹) r j * v i * v j =
              (∑ i, ∑ r, ∑ j, A * ((C.hMat q)⁻¹ i r * (C.gMat q * (C.hMat q)⁻¹) r j) * v i * v j) -
              (∑ i, ∑ r, ∑ j, 2 * (C.Fup_c q i r * (C.gMat q * (C.hMat q)⁻¹) r j * v i * v j)) := by
            simp_rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
              Finset.sum_congr rfl fun j _ => by ring
          have ht1 : ∑ i, ∑ r, ∑ j, A * ((C.hMat q)⁻¹ i r * (C.gMat q * (C.hMat q)⁻¹) r j) * v i * v j =
              A * (∑ i, ∑ j, (C.bMat q * C.gMat q * C.bMat q) i j * v i * v j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            have hmul : (C.bMat q * C.gMat q * C.bMat q) i j =
                ∑ r, (C.hMat q)⁻¹ i r * (C.gMat q * (C.hMat q)⁻¹) r j := by
              rw [Matrix.mul_assoc]; exact Matrix.mul_apply
            rw [hmul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
          have ht2 : ∑ i, ∑ r, ∑ j, 2 * (C.Fup_c q i r * (C.gMat q * (C.hMat q)⁻¹) r j * v i * v j) =
              2 * (∑ k, ∑ l, ∑ j, (C.bMat q * C.gMat q) j k * C.Fup_c q k l * v l * v j) := by
            rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by
              rw [hbg_sym k j, hFup_s l k]; ring
          rw [hsplit, ht1, ht2]
        rw [← hrewrite]; exact hraw
      -- 5. All remaining non-`χ₁` terms are nonnegative (`0 ≤ c`, `0 < p ≤ 1`, `0 < t`, `0 < F`, `0 < trF`):
      have ht_pos : 0 < t := ht.1
      have hFh_nn : 0 ≤ ∑ i, ∑ j, C.Fup_c q i j * C.hMat q i j := by
        have hFup_eq : C.Fup_c q = (p * (f.op.bilinVal (C.gMat q) (C.hMat q)) ^ (p - 1)) • Fup f.op (C.gMat q) (C.hMat q) := by
          unfold ChartFlow.Fup_c; rw [hF_C, eq_5_5_first f hp0.ne' (C.gMat_posDef hq) (C.hMat_posDef hq), abs_of_pos hp0]
        rw [hFup_eq]
        have h1 : ∑ i, ∑ j, ((p * f.op.bilinVal (C.gMat q) (C.hMat q) ^ (p - 1)) • Fup f.op (C.gMat q) (C.hMat q)) i j *
              C.hMat q i j =
            p * f.op.bilinVal (C.gMat q) (C.hMat q) ^ (p - 1) *
              ∑ i, ∑ j, Fup f.op (C.gMat q) (C.hMat q) i j * C.hMat q i j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by
            simp only [Matrix.smul_apply, smul_eq_mul]; ring
        rw [h1, Fup_contract_h_eq f (C.gMat_posDef hq) (C.hMat_posDef hq)]
        positivity
      have hrem1 : 0 ≤ c * C.trF q * C.Fval q / δ * (t * c * C.trF q + 2 * δ) := by positivity
      have hrem2 : 0 ≤ 2 * δ * c * ((1 - p) / p) * C.Fval q * C.trF q := by
        have : 0 ≤ (1 - p) / p := div_nonneg (by linarith) hp0.le
        positivity
      have hrem3 : 0 ≤ t * c ^ 2 * ((1 - p) / p) * C.Fval q * (C.trF q) ^ 2 := by
        have : 0 ≤ (1 - p) / p := div_nonneg (by linarith) hp0.le
        positivity
      have hrem4 : 0 ≤ t * c * (2 * (C.Fval q) ^ 2 * (∑ i, ∑ j, C.Fup_c q i j * C.hMat q i j) +
          (((∑ i, ∑ j, C.Fup_c q i j * C.hMat q i j) + C.Fval q) *
            (∑ i, ∑ j, (C.bMat q * C.gMat q * C.bMat q) i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) -
          2 * (∑ k, ∑ l, ∑ j, (C.bMat q * C.gMat q) j k * C.Fup_c q k l *
            C.cov1 C.Fval q l * C.cov1 C.Fval q j))) :=
        mul_nonneg (mul_nonneg ht.1.le hc) (add_nonneg (by positivity) h513)
      have hrem5 : 0 ≤ t * ((∑ i, ∑ j, ∑ k, ∑ l, C.Fhess_c q i j k l *
            (C.ηMat q i j + c * C.Fval q * C.gMat q i j) *
            (C.ηMat q k l + c * C.Fval q * C.gMat q k l)) +
          ((1 - p) / p) * (C.Fval q)⁻¹ * (∑ i, ∑ j, C.Fup_c q i j * X i j) ^ 2) :=
        mul_nonneg ht.1.le h512
      rw [mul_add] at hrem5
      -- Combine with `-C₀ ≤ b(y, t)`:
      have hbd := (abs_le.mp (hC₀_bd y t ⟨ht.1.le, ht.2⟩)).1
      have hmul_b := mul_le_mul_of_nonneg_right hbd hchi_pos.le
      have hcoeff_split : ((C.βVal q - C.θVal q) / (δ * C.Fval q) +
            (∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) + c * ((δ - 1) / δ) * C.trF q) * C.χ₁ δ q -
          2 * c * ((1 - p) / p) * C.trF q * C.χ₁ δ q =
          ((C.βVal q - C.θVal q) / (δ * C.Fval q) +
            (∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) + d_coeff * C.trF q) * C.χ₁ δ q := by
        dsimp only [d_coeff]; ring
      change _ ≤ deriv (S.chi1 δ y) t
      rw [hχ₁_eq] at hp12 h510 hcoeff_split
      dsimp only [C, q] at hp12 htr h510 hrem1 hrem2 hrem3 hrem4 hrem5 hcoeff_split hmul_b
      linarith
  rw [S.Q_harnack_eq_div δ y_arg ht_arg.1.ne']
  exact div_pos (hpos_chi1 y_arg t_arg ht_mem) ht_arg.1

/-! ### Theorem 16: Stronger Harnack Inequalities for `F = H^p` (pp. 1072–1074) -/

/-- Helper: retag a `SpaceFormFlow` with an extensionally equal speed operator on positive-definite
pairs `(g, h)`, preserving `x`, `ν`, and all intrinsic flow quantities on `M × U`. -/
private def SpaceFormFlow.retagF {c : ℝ} (S : SpaceFormFlow I M gN c n)
    (F' : OperatorCurvatureFn n (posCone n))
    (hF_bilin : ∀ g h : Matrix (Fin n) (Fin n) ℝ, g.PosDef → h.PosDef → F'.bilinVal g h = S.F.bilinVal g h) :
    SpaceFormFlow I M gN c n where
  dimM := S.dimM
  dimN := S.dimN
  hcurv := S.hcurv
  T := S.T
  hT := S.hT
  U := S.U
  hU_open := S.hU_open
  hIco := S.hIco
  x := S.x
  hx_sm := S.hx_sm
  ν := S.ν
  hν_sm := S.hν_sm
  hν_unit := S.hν_unit
  hν_orth := S.hν_orth
  hg_pos := S.hg_pos
  hh_pos := S.hh_pos
  F := F'
  hflow := fun y t ht => by
    have h := S.hflow y t ht
    have hg := gMatAt_posDef S (y := y) ht S.stdBasis
    have hh := hMatAt_posDef S (y := y) ht S.stdBasis
    have heq := hF_bilin (S.gMatAt y t S.stdBasis) (S.hMatAt y t S.stdBasis) hg hh
    exact h.trans (congrArg (fun r : ℝ => (-r) • S.ν (y, t)) heq.symm)

omit [CompactSpace M] [Nonempty M] in
private lemma retagF_F_speed {c : ℝ} (S : SpaceFormFlow I M gN c n)
    (F' : OperatorCurvatureFn n (posCone n))
    (hF_bilin : ∀ g h : Matrix (Fin n) (Fin n) ℝ, g.PosDef → h.PosDef → F'.bilinVal g h = S.F.bilinVal g h)
    {y : M} {t : ℝ} (ht : t ∈ S.U) :
    (S.retagF F' hF_bilin).F_speed y t = S.F_speed y t := by
  unfold SpaceFormFlow.F_speed
  exact hF_bilin _ _ (gMatAt_posDef S ht S.stdBasis) (hMatAt_posDef S ht S.stdBasis)

omit [CompactSpace M] [Nonempty M] in
private lemma retagF_dtF {c : ℝ} (S : SpaceFormFlow I M gN c n)
    (F' : OperatorCurvatureFn n (posCone n))
    (hF_bilin : ∀ g h : Matrix (Fin n) (Fin n) ℝ, g.PosDef → h.PosDef → F'.bilinVal g h = S.F.bilinVal g h)
    {y : M} {t : ℝ} (ht : t ∈ S.U) :
    (S.retagF F' hF_bilin).dtF y t = S.dtF y t := by
  unfold SpaceFormFlow.dtF
  have hev : (fun s => (S.retagF F' hF_bilin).F_speed y s) =ᶠ[𝓝 t] (fun s => S.F_speed y s) :=
    Filter.eventually_of_mem (S.hU_open.mem_nhds ht) fun s hs => retagF_F_speed S F' hF_bilin hs
  exact hev.deriv_eq

omit [CompactSpace M] [Nonempty M] in
private lemma retagF_thetaVal {c : ℝ} (S : SpaceFormFlow I M gN c n)
    (F' : OperatorCurvatureFn n (posCone n))
    (hF_bilin : ∀ g h : Matrix (Fin n) (Fin n) ℝ, g.PosDef → h.PosDef → F'.bilinVal g h = S.F.bilinVal g h)
    {y : M} {t : ℝ} (ht : t ∈ S.U) :
    (S.retagF F' hF_bilin).thetaVal y t = S.thetaVal y t := by
  let S' := S.retagF F' hF_bilin
  let C := S.chartFlowAt y
  let C' := S'.chartFlowAt y
  let q := (S.chartOrigin y, t)
  have hq : q ∈ S.chartDomain y := S.origin_mem_chartDomain y ht
  have hq' : q ∈ S'.chartDomain y := hq
  have h1 := S'.chartFlowAt_θVal y hq'
  have h2 := S.chartFlowAt_θVal y hq
  dsimp only [q] at h1 h2
  rw [← S.chartMap_origin y]
  change S'.thetaVal (S'.chartMap y (S.chartOrigin y)) t = S.thetaVal (S.chartMap y (S.chartOrigin y)) t
  rw [← h1, ← h2]
  have hF_ev : C'.Fval =ᶠ[𝓝 q] C.Fval := by
    filter_upwards [C.isOpen_Ω.mem_nhds hq] with p hp
    unfold ChartFlow.Fval
    exact hF_bilin _ _ (C.gMat_posDef hp) (C.hMat_posDef hp)
  have hcov : ∀ i : Fin n, C'.cov1 C'.Fval q i = C.cov1 C.Fval q i := fun i => pd_congr hF_ev
  unfold ChartFlow.θVal
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change C.bMat q i j * C'.cov1 C'.Fval q i * C'.cov1 C'.Fval q j = _
  rw [hcov i, hcov j]

/-- Helper: retag a `SpaceFormFlow` whose speed is `powerOp (meanCurvFn hn) p` (`p > 0`) as a
`SpaceFormFlow` with speed `HpowOp n hn p`, preserving `x`, `ν`, and all intrinsic quantities. -/
def SpaceFormFlow.toHpowFlow (hn : 1 ≤ n) {c p : ℝ} (hp0 : 0 < p)
    (S : SpaceFormFlow I M gN c n) (hF_eq : S.F = powerOp (meanCurvFn hn) p) :
    SpaceFormFlow I M gN c n :=
  S.retagF (HpowOp n hn p) fun _ _ hg hh => by
    rw [hF_eq, HpowOp_bilinVal_eq_powerOp hn hp0 hg hh]

/-- **Theorem 16, Case 1** (§5, pp. 1072–1074, **Eqs. (5.14)–(5.15)**, `ζ ≠ 0`):
For `F = H^p` with `1/2 + 1/(2n) ≤ p < 1` and `c ≥ 0`,
`∂_t (H^p) - b^{ij} ∇_i (H^p) ∇_j (H^p) - (c p / (2 p - 1)) H^{2p - 1} + (p / (p + 1)) H^p / t > 0`
for all `t ∈ (0, T)`. -/
theorem theorem_16_large_p (hn : 1 ≤ n) {c : ℝ} (hc : 0 ≤ c)
    (S : SpaceFormFlow I M gN c n)
    {p : ℝ} (hp_lo : (1 : ℝ) / 2 + 1 / (2 * (n : ℝ)) ≤ p) (hp_hi : p < 1)
    (hF_eq : S.F = HpowOp n hn p) :
    ∀ y : M, ∀ t ∈ Set.Ioo 0 S.T,
      0 < S.dtF y t - S.thetaVal y t - c * p / (2 * p - 1) * (S.H_mean y t) ^ (2 * p - 1) +
        (p / (p + 1)) * S.F_speed y t / t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 < p := by
    have : (0 : ℝ) < 1 / 2 + 1 / (2 * (n : ℝ)) := by positivity
    linarith
  have h2p1_pos : 0 < 2 * p - 1 := by
    have : (1 : ℝ) / (n : ℝ) ≤ 2 * p - 1 := by
      have := mul_le_mul_of_nonneg_left hp_lo (by norm_num : (0 : ℝ) ≤ 2)
      have h2 : 2 * (1 / 2 + 1 / (2 * (n : ℝ))) = 1 + 1 / (n : ℝ) := by field_simp [hn_pos.ne']
      linarith
    have : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    linarith
  have hA_nn : 0 ≤ (n : ℝ) - 1 / (2 * p - 1) := by
    have h1 : 1 / (2 * p - 1) ≤ (n : ℝ) := by
      rw [div_le_iff₀ h2p1_pos]
      have := mul_le_mul_of_nonneg_left hp_lo (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
      have h2 : 2 * (n : ℝ) * (1 / 2 + 1 / (2 * (n : ℝ))) = (n : ℝ) + 1 := by field_simp [hn_pos.ne']
      linarith
    linarith
  -- Case split `c = 0` vs `c > 0`:
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · -- When `c = 0`, the claim is literally Theorem 15 for `f = meanCurvFn hn`!
    have hFb : ∀ g h : Matrix (Fin n) (Fin n) ℝ, g.PosDef → h.PosDef →
        (powerOp (meanCurvFn hn) p).bilinVal g h = S.F.bilinVal g h := fun _ _ hg hh => by
      rw [hF_eq, HpowOp_bilinVal_eq_powerOp hn hp0 hg hh]
    let S' := S.retagF (powerOp (meanCurvFn hn) p) hFb
    have h15 := theorem_15 hn (le_refl 0) S' (meanCurvFn hn) (meanCurvFn_convex hn) hp0 hp_hi.le rfl
    intro y t ht
    have htU : t ∈ S.U := S.hIco ⟨ht.1.le, ht.2⟩
    have hQ := h15 y t ht
    unfold SpaceFormFlow.Q_harnack at hQ
    rw [retagF_dtF S _ hFb htU, retagF_thetaVal S _ hFb htU, retagF_F_speed S _ hFb htU] at hQ
    simp only [zero_mul, zero_div, sub_zero]
    have hdiv : p / (p + 1) / t * S.F_speed y t = p / (p + 1) * S.F_speed y t / t := by ring
    linarith
  · -- When `c > 0`, apply `strict_parabolic_pos_first_zero` to `χ₃ = χ₂ + c t ζ(F)` via Lemma 11!
    let δ : ℝ := p / (p + 1)
    let A : ℝ := p * ((n : ℝ) - 1 / (2 * p - 1))
    let qexp : ℝ := 2 - 1 / p
    let ζ : ℝ → ℝ := fun F => A * F ^ qexp
    have hδ_pos : 0 < δ := div_pos hp0 (by linarith)
    have hA_nonneg : 0 ≤ A := mul_nonneg hp0.le hA_nn
    have hmono : ∀ κ ∈ posCone n, ∀ i : Fin n, 0 < fderiv ℝ S.F.Φ κ (Pi.single i 1) := by
      rw [hF_eq]; exact HpowOp_mono hn hp0
    have hF_pos : ∀ y : M, ∀ t ∈ S.U, 0 < S.F_speed y t := fun y t ht => by
      refine S.F_speed_pos (fun κ hκ => ?_) ht
      rw [hF_eq, HpowOp_Φ]
      exact Real.rpow_pos_of_pos (Finset.sum_pos (fun i _ => hκ i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) p
    have hζ_sm : ∀ x : ℝ, 0 < x → ContDiffAt ℝ ∞ ζ x := fun x hx =>
      contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hx.ne')
    have hζ_d1 : ∀ x : ℝ, 0 < x → deriv ζ x = A * qexp * x ^ (qexp - 1) := fun x hx => by
      have hd := (Real.hasDerivAt_rpow_const (p := qexp) (Or.inl hx.ne')).const_mul A
      rw [hd.deriv]; ring
    have hζ_d2 : ∀ x : ℝ, 0 < x → deriv (deriv ζ) x = A * qexp * (qexp - 1) * x ^ (qexp - 2) := fun x hx => by
      have hev : deriv ζ =ᶠ[𝓝 x] fun z => A * qexp * z ^ (qexp - 1) := by
        filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hx] with z hz; exact hζ_d1 z hz
      rw [hev.deriv_eq]
      have hd := (Real.hasDerivAt_rpow_const (p := qexp - 1) (Or.inl hx.ne')).const_mul (A * qexp)
      rw [hd.deriv]; ring_nf
    intro y_arg t_arg ht_arg
    let t₁ : ℝ := (t_arg + S.T) / 2
    have ht₁_pos : 0 < t₁ := by dsimp only [t₁]; linarith [ht_arg.1, ht_arg.2]
    have ht₁_lt : t₁ < S.T := by dsimp only [t₁]; linarith [ht_arg.2]
    have ht_mem : t_arg ∈ Set.Icc 0 t₁ := ⟨ht_arg.1.le, by dsimp only [t₁]; linarith [ht_arg.2]⟩
    have hcont_chi3 : ContinuousOn (fun p : M × ℝ => S.chi3 δ ζ p.1 p.2) ((Set.univ : Set M) ×ˢ Set.Icc 0 t₁) := by
      have hK_sub : (Set.univ : Set M) ×ˢ Set.Icc 0 t₁ ⊆ (Set.univ : Set M) ×ˢ S.U :=
        Set.prod_mono Subset.rfl fun t ht => S.hIco ⟨ht.1, lt_of_le_of_lt ht.2 ht₁_lt⟩
      have hζ_cont : ContinuousOn (fun p : M × ℝ => ζ (S.F_speed p.1 p.2)) ((Set.univ : Set M) ×ˢ S.U) :=
        fun p hp => (hζ_sm _ (hF_pos p.1 p.2 hp.2)).continuousAt.comp_continuousWithinAt
          (f := fun r : M × ℝ => S.F_speed r.1 r.2) (S.continuousOn_F_speed p hp)
      have h1 : ContinuousOn (fun p : M × ℝ => S.chi3 δ ζ p.1 p.2) ((Set.univ : Set M) ×ˢ S.U) :=
        (S.continuousOn_chi2 δ).add ((continuousOn_const.mul continuousOn_snd).mul hζ_cont)
      exact h1.mono hK_sub
    have hpos_chi3 : ∀ y : M, ∀ t ∈ Set.Icc 0 t₁, 0 < S.chi3 δ ζ y t := by
      refine strict_parabolic_pos_first_zero ht₁_pos hcont_chi3 ?_ ?_ ?_
      · intro y t ht
        have htU : t ∈ S.U := S.hIco ⟨ht.1.le, lt_of_le_of_lt ht.2 ht₁_lt⟩
        let C := S.chartFlowAt y
        have hq := S.origin_mem_chartDomain y htU
        have hFq : 0 < C.Fval (S.chartOrigin y, t) := by
          rw [S.chartFlowAt_Fval y hq, S.chartMap_origin y]; exact hF_pos y t htU
        exact differentiableAt_in_chart S htU
          (C.contDiffAt_χ₃ δ hq (hζ_sm _ hFq))
          (fun p hp => S.chartFlowAt_chi3 y δ ζ hp)
      · intro y
        unfold SpaceFormFlow.chi3 SpaceFormFlow.chi2 SpaceFormFlow.chi1
        simp only [zero_mul, mul_zero, sub_zero, zero_add, add_zero]
        exact mul_pos hδ_pos (hF_pos y 0 (S.hIco ⟨le_rfl, S.hT⟩))
      · intro y t ht hmin hchi3_zero
        have htU : t ∈ S.U := S.hIco ⟨ht.1.le, lt_of_le_of_lt ht.2 ht₁_lt⟩
        let C := S.chartFlowAt y
        let q := (S.chartOrigin y, t)
        have hq : q ∈ C.Ω := S.origin_mem_chartDomain y htU
        have hH_pos : 0 < C.Hval q := by
          rw [S.chartFlowAt_Hval y hq, S.chartMap_origin y]; exact S.H_mean_pos hn htU
        have hF_val : C.Fval q = (C.Hval q) ^ p := by
          unfold ChartFlow.Fval; rw [show C.F = HpowOp n hn p from hF_eq]
          exact scalarMeanCurvOp_bilinVal hn _ _ (C.hMat_symm hq)
        have hF_pos_q : 0 < C.Fval q := by rw [hF_val]; exact Real.rpow_pos_of_pos hH_pos p
        have htr := (deriv_ge_parabolic_in_chart S hmono htU
          (C.contDiffAt_χ₃ δ hq (hζ_sm _ hF_pos_q))
          (fun p hp => S.chartFlowAt_chi3 y δ ζ hp) hmin).2
        have hφ'_eq : deriv (fun x : ℝ => x ^ p) (C.Hval q) = p * (C.Hval q) ^ (p - 1) := deriv_rpow_1 hH_pos
        have hφ''_eq : deriv (deriv (fun x : ℝ => x ^ p)) (C.Hval q) = p * (p - 1) * (C.Hval q) ^ (p - 2) :=
          deriv_rpow_2 hH_pos
        have hφ'''_eq : deriv (deriv (deriv (fun x : ℝ => x ^ p))) (C.Hval q) =
            p * (p - 1) * (p - 2) * (C.Hval q) ^ (p - 3) := deriv_rpow_3 hH_pos
        have hφ'_pos : 0 < deriv (fun x : ℝ => x ^ p) (C.Hval q) := by rw [hφ'_eq]; positivity
        have h11 := C.lemma_11 hn (fun x : ℝ => x ^ p) (contDiffOn_rpow_Ioi p) hF_eq hq
          hδ_pos.ne' hF_pos_q.ne' hφ'_pos.ne' (hζ_sm _ hF_pos_q)
        -- At the zero `χ₃ = 0`: `χ₂ = -c t ζ(F)` and `β - θ = -δ F / t - c ζ(F)`:
        have hχ₃_q : C.χ₃ δ ζ q = 0 := by
          have h := S.chartFlowAt_chi3 y δ ζ hq
          simpa [C, q, S.chartMap_origin y, ChartFlow.χ₃, ChartFlow.χ₂, hchi3_zero] using h
        have hχ₂_q : C.χ₂ δ q = -(c * t * ζ (C.Fval q)) := by
          unfold ChartFlow.χ₃ at hχ₃_q; dsimp only [q] at hχ₃_q; linarith
        have hβθ_q : C.βVal q - C.θVal q = -(δ * C.Fval q) / t - c * ζ (C.Fval q) := by
          have h2 : t * (C.βVal q - C.θVal q) + δ * C.Fval q = -(c * t * ζ (C.Fval q)) := hχ₂_q
          field_simp [ht.1.ne']; linarith
        have htrF_eq : C.trF q = (n : ℝ) * (p * (C.Hval q) ^ (p - 1)) := by
          unfold ChartFlow.trF; rw [show C.F = HpowOp n hn p from hF_eq]; dsimp only [HpowOp]
          rw [scalarMeanCurvOp_trFdot hn _ _ (C.gMat_posDef hq) (C.hMat_posDef hq)]
          exact congrArg ((n : ℝ) * ·) hφ'_eq
        have hFup_q : ∀ i j, C.Fup_c q i j = p * (C.Hval q) ^ (p - 1) * C.ginv q i j := fun i j => by
          unfold ChartFlow.Fup_c; rw [show C.F = HpowOp n hn p from hF_eq]; dsimp only [HpowOp]
          rw [scalarMeanCurvOp_Fup hn _ _ (C.gMat_posDef hq) (C.hMat_posDef hq)]
          exact congrArg (· * C.ginv q i j) hφ'_eq
        -- Compute powers of `H := C.Hval q`:
        set H := C.Hval q
        have hFq_pow : (H ^ p) ^ qexp = H ^ (2 * p - 1) := by
          rw [← Real.rpow_mul hH_pos.le]; congr 1; dsimp only [qexp]; field_simp [hp0.ne']
        have hFq_pow1 : (H ^ p) ^ (qexp - 1) = H ^ (p - 1) := by
          rw [← Real.rpow_mul hH_pos.le]; congr 1; dsimp only [qexp]; field_simp [hp0.ne']; ring
        have hFq_pow2 : (H ^ p) ^ (qexp - 2) = H ^ (-1 : ℝ) := by
          rw [← Real.rpow_mul hH_pos.le]; congr 1; dsimp only [qexp]; field_simp [hp0.ne']; ring
        have hζ_val : ζ (C.Fval q) = A * H ^ (2 * p - 1) := by
          dsimp only [ζ]; rw [hF_val, hFq_pow]
        have hζ'_val : deriv ζ (C.Fval q) = A * qexp * H ^ (p - 1) := by
          rw [hζ_d1 _ hF_pos_q, hF_val, hFq_pow1]
        have hζ''_val : deriv (deriv ζ) (C.Fval q) = A * qexp * (qexp - 1) * H⁻¹ := by
          rw [hζ_d2 _ hF_pos_q, hF_val, hFq_pow2, Real.rpow_neg_one]
        -- Check each of the 6 pieces of Eq. (5.14) (pp. 1072–1074):
        -- Piece 1: `η` quadratic form `≥ 0`:
        have hη_nn : 0 ≤ ∑ i, ∑ j, ∑ k, ∑ l,
            (C.Fhess_c q i j k l + 2 * C.bMat q i l * C.Fup_c q j k -
              C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q)) * C.ηMat q i j * C.ηMat q k l := by
          have h := HpowOp_eta_nonneg hn hp0 hp_hi.le (C.gMat_posDef hq) (C.hMat_posDef hq) (C.ηMat_symm hq)
          simpa only [ChartFlow.Fhess_c, ChartFlow.bMat, ChartFlow.Fup_c, ChartFlow.Fval,
            show C.F = HpowOp n hn p from hF_eq] using h
        -- Piece 2: gradient estimate Eq. (5.15) + exact cancellation with `ζ''`:
        have hgrad_est : (1 - p) * (H ^ p) / ((p * H ^ (p - 1)) * H ^ 2) *
              (∑ i, ∑ j, C.Fup_c q i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) ≤
            (p * H ^ (p - 1) * H + H ^ p) *
              (∑ i, ∑ j, (C.bMat q * C.gMat q * C.bMat q) i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) -
            2 * (p * H ^ (p - 1)) * C.θVal q := by
          have h := eq_5_15_grad_est (C.gMat_posDef hq) (C.hMat_posDef hq) hp0 hp_hi.le
            (fun i => C.cov1 C.Fval q i)
          simp_rw [hFup_q]
          dsimp only [H, ChartFlow.Hval, ChartFlow.hMix, ChartFlow.ginv, ChartFlow.bMat, ChartFlow.θVal]
          exact h
        have hgrad_zero : (n : ℝ) * (2 * (p * (p - 1) * H ^ (p - 2)) / (p * H ^ (p - 1)) -
              (p * (p - 1) * H ^ (p - 2)) ^ 2 * H ^ p / (p * H ^ (p - 1)) ^ 3 +
              (p * (p - 1) * (p - 2) * H ^ (p - 3)) * H ^ p / (p * H ^ (p - 1)) ^ 2) -
            A * qexp * (qexp - 1) * H⁻¹ +
            (1 - p) * H ^ p / ((p * H ^ (p - 1)) * H ^ 2) = 0 := by
          have h1 : H ^ (p - 2) = H ^ (p - 1) * H⁻¹ := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hH_pos]; congr 1; ring
          have h2 : H ^ (p - 3) = H ^ (p - 1) * H⁻¹ ^ 2 := by
            rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le, ← Real.rpow_add hH_pos]
            congr 1; norm_num; ring
          have h3 : H ^ p = H ^ (p - 1) * H := by
            rw [← Real.rpow_add_one hH_pos.ne', sub_add_cancel]
          rw [h1, h2, h3]
          have hHp1 : H ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hH_pos _).ne'
          dsimp only [A, qexp]
          field_simp [hp0.ne', hH_pos.ne', hHp1, h2p1_pos.ne']
          ring
        -- Piece 3: `(F^{ij}(h²)_{ij})` term `≥ 0`:
        have hFh2_nn : 0 ≤ ∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j := by
          obtain ⟨P, Q, κ, hκ, hQP, hPQ, hPgP, hPhP, _⟩ :=
            exists_simultaneous_diagonalization (C.gMat_posDef hq) (C.hMat_posDef hq)
          have htr : ∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j = p * H ^ (p - 1) * ∑ a, κ a ^ 2 := by
            have h1 : ∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j =
                p * H ^ (p - 1) * (C.ginv q * C.h2Mat q).trace := by
              simp_rw [hFup_q]
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
              have h2s := congrFun (congrFun (C.h2Mat_symm hq) i) j
              simp only [Matrix.transpose_apply] at h2s; rw [h2s]; ring
            rw [h1]; congr 1
            have hW2 : C.ginv q * C.h2Mat q = (C.ginv q * C.hMat q) * (C.ginv q * C.hMat q) := by
              unfold ChartFlow.h2Mat; simp only [Matrix.mul_assoc]
            have hW_eq : C.ginv q * C.hMat q = P * Matrix.diagonal κ * Q := by
              have hg_inv : C.ginv q = P * Pᵀ := by
                have hg_eq : C.gMat q = Qᵀ * Q := by
                  calc C.gMat q = (P * Q)ᵀ * C.gMat q * (P * Q) := by rw [hPQ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
                    _ = Qᵀ * (Pᵀ * C.gMat q * P) * Q := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
                    _ = Qᵀ * Q := by rw [hPgP, Matrix.mul_one]
                have hmul : C.gMat q * (P * Pᵀ) = 1 := by
                  rw [hg_eq]
                  calc Qᵀ * Q * (P * Pᵀ) = Qᵀ * (Q * P) * Pᵀ := by simp only [Matrix.mul_assoc]
                    _ = (P * Q)ᵀ := by rw [hQP, Matrix.mul_one, Matrix.transpose_mul]
                    _ = 1 := by rw [hPQ, Matrix.transpose_one]
                exact Matrix.inv_eq_right_inv hmul
              have hh_eq : C.hMat q = Qᵀ * Matrix.diagonal κ * Q := by
                calc C.hMat q = (P * Q)ᵀ * C.hMat q * (P * Q) := by rw [hPQ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
                  _ = Qᵀ * (Pᵀ * C.hMat q * P) * Q := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
                  _ = Qᵀ * Matrix.diagonal κ * Q := by rw [hPhP]
              rw [hg_inv, hh_eq]
              calc P * Pᵀ * (Qᵀ * Matrix.diagonal κ * Q)
                  = P * ((Q * P)ᵀ * Matrix.diagonal κ * Q) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
                _ = P * Matrix.diagonal κ * Q := by rw [hQP, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc]
            rw [hW2, hW_eq]
            calc (P * Matrix.diagonal κ * Q * (P * Matrix.diagonal κ * Q)).trace
                = (P * (Matrix.diagonal κ * (Q * P) * Matrix.diagonal κ) * Q).trace := by simp only [Matrix.mul_assoc]
              _ = (Q * (P * (Matrix.diagonal κ * Matrix.diagonal κ))).trace := by
                  rw [hQP, Matrix.mul_one]; exact Matrix.trace_mul_comm _ Q
              _ = (Matrix.diagonal κ * Matrix.diagonal κ).trace := by
                  rw [← Matrix.mul_assoc, hQP, Matrix.one_mul]
              _ = ∑ a, κ a ^ 2 := by
                  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
                  refine Finset.sum_congr rfl fun a _ => by ring
          rw [htr]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => sq_nonneg _)
        have hFh2_coeff_nn : 0 ≤ deriv ζ (C.Fval q) * C.Fval q -
            (n : ℝ) * (p * (p - 1) * H ^ (p - 2)) * (C.Fval q) ^ 2 / (p * H ^ (p - 1)) - ζ (C.Fval q) := by
          rw [hζ'_val, hζ_val, hF_val]
          have h1 : H ^ (p - 1) * H ^ p = H ^ (2 * p - 1) := by
            rw [← Real.rpow_add hH_pos]; congr 1; ring
          have h2 : H ^ (p - 2) * (H ^ p) ^ 2 / H ^ (p - 1) = H ^ (2 * p - 1) := by
            rw [sq, ← Real.rpow_add hH_pos, ← Real.rpow_add hH_pos, ← Real.rpow_sub hH_pos]
            congr 1; ring
          have hHp1 : H ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hH_pos _).ne'
          have hsimp : A * qexp * H ^ (p - 1) * H ^ p -
              (n : ℝ) * (p * (p - 1) * H ^ (p - 2)) * (H ^ p) ^ 2 / (p * H ^ (p - 1)) - A * H ^ (2 * p - 1) =
              ((1 - p) / (2 * p - 1)) * H ^ (2 * p - 1) := by
            have hterm2 : (n : ℝ) * (p * (p - 1) * H ^ (p - 2)) * (H ^ p) ^ 2 / (p * H ^ (p - 1)) =
                (n : ℝ) * (p - 1) * (H ^ (p - 2) * (H ^ p) ^ 2 / H ^ (p - 1)) := by
              field_simp [hp0.ne', hHp1]
            rw [hterm2, h2, mul_assoc (A * qexp), h1]
            dsimp only [A, qexp]
            field_simp [hp0.ne', h2p1_pos.ne']; ring
          rw [hsimp]
          exact mul_nonneg (div_nonneg (by linarith) h2p1_pos.le) (Real.rpow_pos_of_pos hH_pos _).le
        -- Piece 4: non-`t` term `2 c ζ - 2 c n δ F'' F² / F' ≥ 0`:
        have hnon_t_nn : 0 ≤ 2 * c * ζ (C.Fval q) -
            2 * c * (n : ℝ) * δ * (p * (p - 1) * H ^ (p - 2)) * (C.Fval q) ^ 2 / (p * H ^ (p - 1)) := by
          have h1 : 0 ≤ 2 * c * ζ (C.Fval q) := by
            rw [hζ_val]; exact mul_nonneg (by positivity) (mul_nonneg hA_nonneg (Real.rpow_pos_of_pos hH_pos _).le)
          have h2 : 0 ≤ -(2 * c * (n : ℝ) * δ * (p * (p - 1) * H ^ (p - 2)) * (C.Fval q) ^ 2 / (p * H ^ (p - 1))) := by
            have hneg : p - 1 ≤ 0 := by linarith
            have hnum : 2 * c * (n : ℝ) * δ * (p * (p - 1) * H ^ (p - 2)) * (C.Fval q) ^ 2 ≤ 0 := by
              have hpos_rest : 0 ≤ 2 * c * (n : ℝ) * δ * p * H ^ (p - 2) * (C.Fval q) ^ 2 := by positivity
              have heq : 2 * c * (n : ℝ) * δ * (p * (p - 1) * H ^ (p - 2)) * (C.Fval q) ^ 2 =
                  (2 * c * (n : ℝ) * δ * p * H ^ (p - 2) * (C.Fval q) ^ 2) * (p - 1) := by ring
              rw [heq]; exact mul_nonpos_of_nonneg_of_nonpos hpos_rest hneg
            have hden : 0 < p * H ^ (p - 1) := by positivity
            linarith [div_nonpos_of_nonpos_of_nonneg hnum hden.le]
          linarith
        -- Piece 5: `c²` zero-order terms `c ζ²/(δ F) - 2 c n F'' F ζ / F' + c n (ζ' F - ζ) F' ≥ 0`:
        have hc2_nn : 0 ≤ c * (ζ (C.Fval q)) ^ 2 / (δ * C.Fval q) -
            2 * c * (n : ℝ) * (p * (p - 1) * H ^ (p - 2)) * C.Fval q / (p * H ^ (p - 1)) * ζ (C.Fval q) +
            c * (n : ℝ) * (deriv ζ (C.Fval q) * C.Fval q - ζ (C.Fval q)) * (p * H ^ (p - 1)) := by
          have hsq_nn : 0 ≤ c * (ζ (C.Fval q)) ^ 2 / (δ * C.Fval q) := by positivity
          have hlin_eq : -2 * c * (n : ℝ) * (p * (p - 1) * H ^ (p - 2)) * C.Fval q / (p * H ^ (p - 1)) * ζ (C.Fval q) +
              c * (n : ℝ) * (deriv ζ (C.Fval q) * C.Fval q - ζ (C.Fval q)) * (p * H ^ (p - 1)) =
              c * (n : ℝ) * A * (1 - p) * H ^ (3 * p - 2) := by
            rw [hζ'_val, hζ_val, hF_val]
            have hHp1 : H ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hH_pos _).ne'
            have h1 : H ^ (p - 1) * H ^ p = H ^ (2 * p - 1) := by
              rw [← Real.rpow_add hH_pos]; congr 1; ring
            have h2 : H ^ (2 * p - 1) * H ^ (p - 1) = H ^ (3 * p - 2) := by
              rw [← Real.rpow_add hH_pos]; congr 1; ring
            have h3 : H ^ (p - 2) * H ^ p / H ^ (p - 1) * H ^ (2 * p - 1) = H ^ (3 * p - 2) := by
              rw [← Real.rpow_add hH_pos, ← Real.rpow_sub hH_pos, ← Real.rpow_add hH_pos]
              congr 1; ring
            have hleft : -2 * c * (n : ℝ) * (p * (p - 1) * H ^ (p - 2)) * H ^ p / (p * H ^ (p - 1)) * (A * H ^ (2 * p - 1)) =
                -2 * c * (n : ℝ) * (p - 1) * A * (H ^ (p - 2) * H ^ p / H ^ (p - 1) * H ^ (2 * p - 1)) := by
              field_simp [hp0.ne', hHp1]
            rw [hleft, h3, mul_assoc (A * qexp), h1]
            have hright : c * (n : ℝ) * (A * qexp * H ^ (2 * p - 1) - A * H ^ (2 * p - 1)) * (p * H ^ (p - 1)) =
                c * (n : ℝ) * A * (qexp - 1) * p * (H ^ (2 * p - 1) * H ^ (p - 1)) := by ring
            rw [hright, h2]
            dsimp only [qexp]; field_simp [hp0.ne']; ring
          have hlin_nn : 0 ≤ c * (n : ℝ) * A * (1 - p) * H ^ (3 * p - 2) :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc_pos.le hn_pos.le) hA_nonneg) (by linarith))
              (Real.rpow_pos_of_pos hH_pos _).le
          have hneg_eq : -(2 * c * (n : ℝ) * (p * (p - 1) * H ^ (p - 2)) * C.Fval q / (p * H ^ (p - 1)) * ζ (C.Fval q)) =
              -2 * c * (n : ℝ) * (p * (p - 1) * H ^ (p - 2)) * C.Fval q / (p * H ^ (p - 1)) * ζ (C.Fval q) := by ring
          linarith
        -- Piece 6: strictly positive term `2 c t F² F' H > 0`!
        have hstrict_pos : 0 < c * t * (2 * (C.Fval q) ^ 2 * (p * H ^ (p - 1)) * H) := by
          have : 0 < 2 * (C.Fval q) ^ 2 * (p * H ^ (p - 1)) * H := by positivity
          exact mul_pos (mul_pos hc_pos ht.1) this
        -- Substitute Eq. (5.14) into Lemma 11 and close with strict positivity!
        rw [hχ₂_q, hβθ_q, htrF_eq, hφ'_eq, hφ''_eq, hφ'''_eq] at h11
        have h514 : pt (C.χ₃ δ ζ) q - C.box (C.χ₃ δ ζ) q =
            (2 * c * ζ (C.Fval q) -
              2 * c * (n : ℝ) * δ * (p * (p - 1) * H ^ (p - 2)) * (C.Fval q) ^ 2 / (p * H ^ (p - 1))) +
            t * (∑ i, ∑ j, ∑ k, ∑ l,
              (C.Fhess_c q i j k l + 2 * C.bMat q i l * C.Fup_c q j k -
                C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q)) * C.ηMat q i j * C.ηMat q k l) +
            c * t * (
              (c * (ζ (C.Fval q)) ^ 2 / (δ * C.Fval q) -
                2 * c * (n : ℝ) * (p * (p - 1) * H ^ (p - 2)) * C.Fval q / (p * H ^ (p - 1)) * ζ (C.Fval q) +
                c * (n : ℝ) * (deriv ζ (C.Fval q) * C.Fval q - ζ (C.Fval q)) * (p * H ^ (p - 1))) +
              2 * (C.Fval q) ^ 2 * (p * H ^ (p - 1)) * H +
              (deriv ζ (C.Fval q) * C.Fval q -
                (n : ℝ) * (p * (p - 1) * H ^ (p - 2)) * (C.Fval q) ^ 2 / (p * H ^ (p - 1)) - ζ (C.Fval q)) *
                (∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) +
              (((n : ℝ) * (2 * (p * (p - 1) * H ^ (p - 2)) / (p * H ^ (p - 1)) -
                  (p * (p - 1) * H ^ (p - 2)) ^ 2 * C.Fval q / (p * H ^ (p - 1)) ^ 3 +
                  (p * (p - 1) * (p - 2) * H ^ (p - 3)) * C.Fval q / (p * H ^ (p - 1)) ^ 2) -
                deriv (deriv ζ) (C.Fval q)) *
                (∑ i, ∑ j, C.Fup_c q i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) +
              (p * H ^ (p - 1) * H + C.Fval q) *
                (∑ i, ∑ j, (C.bMat q * C.gMat q * C.bMat q) i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) -
              2 * (p * H ^ (p - 1)) * C.θVal q)) := by
          rw [h11]
          have hq2 : q.2 = t := rfl
          rw [hq2]
          set S_η := ∑ i, ∑ j, ∑ k, ∑ l,
            (C.Fhess_c q i j k l + 2 * C.bMat q i l * C.Fup_c q j k -
              C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q)) * C.ηMat q i j * C.ηMat q k l
          set S_h2 := ∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j
          set S_gF := ∑ i, ∑ j, C.Fup_c q i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j
          set S_bgb := ∑ i, ∑ j, (C.bMat q * C.gMat q * C.bMat q) i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j
          set F1 := p * H ^ (p - 1)
          have hF1_ne : F1 ≠ 0 := (mul_pos hp0 (Real.rpow_pos_of_pos hH_pos _)).ne'
          field_simp [ht.1.ne', hδ_pos.ne', hF_pos_q.ne', hF1_ne]
          ring
        have hgrad_part_nn : 0 ≤ ((n : ℝ) * (2 * (p * (p - 1) * H ^ (p - 2)) / (p * H ^ (p - 1)) -
              (p * (p - 1) * H ^ (p - 2)) ^ 2 * C.Fval q / (p * H ^ (p - 1)) ^ 3 +
              (p * (p - 1) * (p - 2) * H ^ (p - 3)) * C.Fval q / (p * H ^ (p - 1)) ^ 2) -
            deriv (deriv ζ) (C.Fval q)) *
            (∑ i, ∑ j, C.Fup_c q i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) +
          (p * H ^ (p - 1) * H + C.Fval q) *
            (∑ i, ∑ j, (C.bMat q * C.gMat q * C.bMat q) i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) -
          2 * (p * H ^ (p - 1)) * C.θVal q := by
          rw [hζ''_val, hF_val]
          have hadd := add_le_add_left hgrad_est
            (((n : ℝ) * (2 * (p * (p - 1) * H ^ (p - 2)) / (p * H ^ (p - 1)) -
              (p * (p - 1) * H ^ (p - 2)) ^ 2 * H ^ p / (p * H ^ (p - 1)) ^ 3 +
              (p * (p - 1) * (p - 2) * H ^ (p - 3)) * H ^ p / (p * H ^ (p - 1)) ^ 2) -
              A * qexp * (qexp - 1) * H⁻¹) *
              (∑ i, ∑ j, C.Fup_c q i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j))
          have hlhs_zero : (((n : ℝ) * (2 * (p * (p - 1) * H ^ (p - 2)) / (p * H ^ (p - 1)) -
              (p * (p - 1) * H ^ (p - 2)) ^ 2 * H ^ p / (p * H ^ (p - 1)) ^ 3 +
              (p * (p - 1) * (p - 2) * H ^ (p - 3)) * H ^ p / (p * H ^ (p - 1)) ^ 2) -
              A * qexp * (qexp - 1) * H⁻¹) *
              (∑ i, ∑ j, C.Fup_c q i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j)) +
            (1 - p) * H ^ p / (p * H ^ (p - 1) * H ^ 2) *
              (∑ i, ∑ j, C.Fup_c q i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) = 0 := by
            rw [← add_mul, hgrad_zero, zero_mul]
          linarith
        have hct_pos : 0 < c * t := mul_pos hc_pos ht.1
        have hbracket_pos : 0 <
            c * t * ((c * (ζ (C.Fval q)) ^ 2 / (δ * C.Fval q) -
                2 * c * (n : ℝ) * (p * (p - 1) * H ^ (p - 2)) * C.Fval q / (p * H ^ (p - 1)) * ζ (C.Fval q) +
                c * (n : ℝ) * (deriv ζ (C.Fval q) * C.Fval q - ζ (C.Fval q)) * (p * H ^ (p - 1))) +
              2 * (C.Fval q) ^ 2 * (p * H ^ (p - 1)) * H +
              (deriv ζ (C.Fval q) * C.Fval q -
                (n : ℝ) * (p * (p - 1) * H ^ (p - 2)) * (C.Fval q) ^ 2 / (p * H ^ (p - 1)) - ζ (C.Fval q)) *
                (∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) +
              (((n : ℝ) * (2 * (p * (p - 1) * H ^ (p - 2)) / (p * H ^ (p - 1)) -
                  (p * (p - 1) * H ^ (p - 2)) ^ 2 * C.Fval q / (p * H ^ (p - 1)) ^ 3 +
                  (p * (p - 1) * (p - 2) * H ^ (p - 3)) * C.Fval q / (p * H ^ (p - 1)) ^ 2) -
                deriv (deriv ζ) (C.Fval q)) *
                (∑ i, ∑ j, C.Fup_c q i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) +
              (p * H ^ (p - 1) * H + C.Fval q) *
                (∑ i, ∑ j, (C.bMat q * C.gMat q * C.bMat q) i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) -
              2 * (p * H ^ (p - 1)) * C.θVal q)) := by
          have h1 : 0 < 2 * (C.Fval q) ^ 2 * (p * H ^ (p - 1)) * H := by positivity
          have h2 : 0 ≤ (deriv ζ (C.Fval q) * C.Fval q -
              (n : ℝ) * (p * (p - 1) * H ^ (p - 2)) * (C.Fval q) ^ 2 / (p * H ^ (p - 1)) - ζ (C.Fval q)) *
              (∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) := mul_nonneg hFh2_coeff_nn hFh2_nn
          exact mul_pos hct_pos (by linarith)
        have htη_nn : 0 ≤ t * (∑ i, ∑ j, ∑ k, ∑ l,
            (C.Fhess_c q i j k l + 2 * C.bMat q i l * C.Fup_c q j k -
              C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q)) * C.ηMat q i j * C.ηMat q k l) :=
          mul_nonneg ht.1.le hη_nn
        linarith
    -- Convert `0 < S.chi3 δ ζ y_arg t_arg` to the stated inequality by dividing by `t_arg > 0`!
    have hpos := hpos_chi3 y_arg t_arg ht_mem
    have htU : t_arg ∈ S.U := S.hIco ⟨ht_arg.1.le, ht_arg.2⟩
    let C := S.chartFlowAt y_arg
    have hq := S.origin_mem_chartDomain y_arg htU
    have hH_pos : 0 < S.H_mean y_arg t_arg := S.H_mean_pos hn htU
    have hF_eq_H : S.F_speed y_arg t_arg = (S.H_mean y_arg t_arg) ^ p := by
      rw [← S.chartMap_origin y_arg, ← S.chartFlowAt_Fval y_arg hq, ← S.chartFlowAt_Hval y_arg hq]
      unfold ChartFlow.Fval; rw [show C.F = HpowOp n hn p from hF_eq]
      exact scalarMeanCurvOp_bilinVal hn _ _ (C.hMat_symm hq)
    have htrF_eq_H : S.trFdot_val y_arg t_arg = (n : ℝ) * (p * (S.H_mean y_arg t_arg) ^ (p - 1)) := by
      have hH_eq : ((C.gMat (S.chartOrigin y_arg, t_arg))⁻¹ * C.hMat (S.chartOrigin y_arg, t_arg)).trace =
          S.H_mean y_arg t_arg := by
        change C.Hval (S.chartOrigin y_arg, t_arg) = _
        rw [S.chartFlowAt_Hval y_arg hq, S.chartMap_origin y_arg]
      rw [← S.chartMap_origin y_arg, ← S.chartFlowAt_trF y_arg hq]
      unfold ChartFlow.trF; rw [show C.F = HpowOp n hn p from hF_eq]; dsimp only [HpowOp]
      rw [scalarMeanCurvOp_trFdot hn _ _ (C.gMat_posDef hq) (C.hMat_posDef hq), hH_eq, deriv_rpow_1 hH_pos,
        S.chartMap_origin y_arg]
    have hchi3_eq : S.chi3 δ ζ y_arg t_arg / t_arg =
        S.dtF y_arg t_arg - S.thetaVal y_arg t_arg -
          c * p / (2 * p - 1) * (S.H_mean y_arg t_arg) ^ (2 * p - 1) +
        (p / (p + 1)) * S.F_speed y_arg t_arg / t_arg := by
      unfold SpaceFormFlow.chi3 SpaceFormFlow.chi2 SpaceFormFlow.chi1
      have hFtr : S.F_speed y_arg t_arg * S.trFdot_val y_arg t_arg =
          (n : ℝ) * p * (S.H_mean y_arg t_arg) ^ (2 * p - 1) := by
        rw [hF_eq_H, htrF_eq_H]
        have h1 : (S.H_mean y_arg t_arg) ^ p * (S.H_mean y_arg t_arg) ^ (p - 1) =
            (S.H_mean y_arg t_arg) ^ (2 * p - 1) := by
          rw [← Real.rpow_add hH_pos]; congr 1; ring
        calc (S.H_mean y_arg t_arg) ^ p * ((n : ℝ) * (p * (S.H_mean y_arg t_arg) ^ (p - 1)))
            = (n : ℝ) * p * ((S.H_mean y_arg t_arg) ^ p * (S.H_mean y_arg t_arg) ^ (p - 1)) := by ring
          _ = _ := by rw [h1]
      have hζ_H : ζ (S.F_speed y_arg t_arg) = A * (S.H_mean y_arg t_arg) ^ (2 * p - 1) := by
        dsimp only [ζ]; rw [hF_eq_H, ← Real.rpow_mul hH_pos.le]
        congr 2; dsimp only [qexp]; field_simp [hp0.ne']
      rw [mul_assoc (c * t_arg), hFtr, hζ_H]
      dsimp only [δ, A]
      field_simp [ht_arg.1.ne', h2p1_pos.ne']
      ring
    rw [← hchi3_eq]
    exact div_pos hpos ht_arg.1

/-- **Theorem 16, Case 2** (§5, pp. 1072–1074, **Eqs. (5.14)–(5.15)**, `ζ = 0`):
For `F = H^p` with `(0 < p ∧ p ≤ 1/2 + 1/(2n)) ∨ p = 1` and `c ≥ 0`,
`∂_t (H^p) - b^{ij} ∇_i (H^p) ∇_j (H^p) - c n p H^{2p - 1} + (p / (p + 1)) H^p / t > 0`
for all `t ∈ (0, T)`. -/
theorem theorem_16_small_p (hn : 1 ≤ n) {c : ℝ} (hc : 0 ≤ c)
    (S : SpaceFormFlow I M gN c n)
    {p : ℝ} (hp : (0 < p ∧ p ≤ (1 : ℝ) / 2 + 1 / (2 * (n : ℝ))) ∨ p = 1)
    (hF_eq : S.F = HpowOp n hn p) :
    ∀ y : M, ∀ t ∈ Set.Ioo 0 S.T,
      0 < S.dtF y t - S.thetaVal y t - c * (n : ℝ) * p * (S.H_mean y t) ^ (2 * p - 1) +
        (p / (p + 1)) * S.F_speed y t / t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 < p := by rcases hp with ⟨h0, _⟩ | rfl <;> linarith
  have hp1 : p ≤ 1 := by
    rcases hp with ⟨_, hle⟩ | rfl
    · have : (1 : ℝ) / (2 * (n : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      linarith
    · exact le_rfl
  have hgrad_coeff_nn : 0 ≤ (1 - p) * (1 - (n : ℝ) * (2 * p - 1)) := by
    rcases hp with ⟨_, hle⟩ | rfl
    · refine mul_nonneg (by linarith) ?_
      have h1 : 2 * (n : ℝ) * p ≤ (n : ℝ) + 1 := by
        have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
        have h2 : 2 * (n : ℝ) * (1 / 2 + 1 / (2 * (n : ℝ))) = (n : ℝ) + 1 := by
          field_simp [hn_pos.ne']
        linarith
      linarith
    · norm_num
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · -- When `c = 0`, identical to Theorem 15 for `f = meanCurvFn hn`!
    have hFb : ∀ g h : Matrix (Fin n) (Fin n) ℝ, g.PosDef → h.PosDef →
        (powerOp (meanCurvFn hn) p).bilinVal g h = S.F.bilinVal g h := fun _ _ hg hh => by
      rw [hF_eq, HpowOp_bilinVal_eq_powerOp hn hp0 hg hh]
    let S' := S.retagF (powerOp (meanCurvFn hn) p) hFb
    have h15 := theorem_15 hn (le_refl 0) S' (meanCurvFn hn) (meanCurvFn_convex hn) hp0 hp1 rfl
    intro y t ht
    have htU : t ∈ S.U := S.hIco ⟨ht.1.le, ht.2⟩
    have hQ := h15 y t ht
    unfold SpaceFormFlow.Q_harnack at hQ
    rw [retagF_dtF S _ hFb htU, retagF_thetaVal S _ hFb htU, retagF_F_speed S _ hFb htU] at hQ
    simp only [zero_mul, sub_zero]
    have hdiv : p / (p + 1) / t * S.F_speed y t = p / (p + 1) * S.F_speed y t / t := by ring
    linarith
  · -- When `c > 0`, apply `strict_parabolic_pos_first_zero` to `χ₂ = χ₃(ζ = 0)` via Lemma 11!
    let δ : ℝ := p / (p + 1)
    let ζ : ℝ → ℝ := fun _ => 0
    have hδ_pos : 0 < δ := div_pos hp0 (by linarith)
    have hmono : ∀ κ ∈ posCone n, ∀ i : Fin n, 0 < fderiv ℝ S.F.Φ κ (Pi.single i 1) := by
      rw [hF_eq]; exact HpowOp_mono hn hp0
    have hF_pos : ∀ y : M, ∀ t ∈ S.U, 0 < S.F_speed y t := fun y t ht => by
      refine S.F_speed_pos (fun κ hκ => ?_) ht
      rw [hF_eq, HpowOp_Φ]
      exact Real.rpow_pos_of_pos (Finset.sum_pos (fun i _ => hκ i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) p
    intro y_arg t_arg ht_arg
    let t₁ : ℝ := (t_arg + S.T) / 2
    have ht₁_pos : 0 < t₁ := by dsimp only [t₁]; linarith [ht_arg.1, ht_arg.2]
    have ht₁_lt : t₁ < S.T := by dsimp only [t₁]; linarith [ht_arg.2]
    have ht_mem : t_arg ∈ Set.Icc 0 t₁ := ⟨ht_arg.1.le, by dsimp only [t₁]; linarith [ht_arg.2]⟩
    have hpos_chi2 : ∀ y : M, ∀ t ∈ Set.Icc 0 t₁, 0 < S.chi2 δ y t := by
      refine strict_parabolic_pos_first_zero ht₁_pos
        ((S.continuousOn_chi2 δ).mono (Set.prod_mono Subset.rfl fun t ht => S.hIco ⟨ht.1, lt_of_le_of_lt ht.2 ht₁_lt⟩))
        ?_ ?_ ?_
      · intro y t ht
        have htU : t ∈ S.U := S.hIco ⟨ht.1.le, lt_of_le_of_lt ht.2 ht₁_lt⟩
        exact differentiableAt_in_chart S htU
          ((S.chartFlowAt y).contDiffAt_χ₂ δ (S.origin_mem_chartDomain y htU))
          (fun p hp => S.chartFlowAt_chi2 y δ hp)
      · intro y
        unfold SpaceFormFlow.chi2 SpaceFormFlow.chi1
        simp only [zero_mul, mul_zero, sub_zero, zero_add]
        exact mul_pos hδ_pos (hF_pos y 0 (S.hIco ⟨le_rfl, S.hT⟩))
      · intro y t ht hmin hchi2_zero
        have htU : t ∈ S.U := S.hIco ⟨ht.1.le, lt_of_le_of_lt ht.2 ht₁_lt⟩
        let C := S.chartFlowAt y
        let q := (S.chartOrigin y, t)
        have hq : q ∈ C.Ω := S.origin_mem_chartDomain y htU
        have hH_pos : 0 < C.Hval q := by
          rw [S.chartFlowAt_Hval y hq, S.chartMap_origin y]; exact S.H_mean_pos hn htU
        have hF_val : C.Fval q = (C.Hval q) ^ p := by
          unfold ChartFlow.Fval; rw [show C.F = HpowOp n hn p from hF_eq]
          exact scalarMeanCurvOp_bilinVal hn _ _ (C.hMat_symm hq)
        have hF_pos_q : 0 < C.Fval q := by rw [hF_val]; exact Real.rpow_pos_of_pos hH_pos p
        have htr := (deriv_ge_parabolic_in_chart S hmono htU
          (C.contDiffAt_χ₂ δ hq) (fun p hp => S.chartFlowAt_chi2 y δ hp) hmin).2
        have hφ'_eq : deriv (fun x : ℝ => x ^ p) (C.Hval q) = p * (C.Hval q) ^ (p - 1) := deriv_rpow_1 hH_pos
        have hφ''_eq : deriv (deriv (fun x : ℝ => x ^ p)) (C.Hval q) = p * (p - 1) * (C.Hval q) ^ (p - 2) :=
          deriv_rpow_2 hH_pos
        have hφ'''_eq : deriv (deriv (deriv (fun x : ℝ => x ^ p))) (C.Hval q) =
            p * (p - 1) * (p - 2) * (C.Hval q) ^ (p - 3) := deriv_rpow_3 hH_pos
        have hφ'_pos : 0 < deriv (fun x : ℝ => x ^ p) (C.Hval q) := by rw [hφ'_eq]; positivity
        have h11 := C.lemma_11 hn (fun x : ℝ => x ^ p) (contDiffOn_rpow_Ioi p) hF_eq hq
          hδ_pos.ne' hF_pos_q.ne' hφ'_pos.ne' (contDiffAt_const (c := (0 : ℝ)))
        have hχ₃_eq_χ₂ : C.χ₃ δ ζ = C.χ₂ δ := by funext r; simp [ChartFlow.χ₃, ζ]
        rw [hχ₃_eq_χ₂] at h11
        have hχ₂_q : C.χ₂ δ q = 0 := by
          have h := S.chartFlowAt_chi2 y δ hq
          simpa [C, q, S.chartMap_origin y, ChartFlow.χ₂, hchi2_zero] using h
        have hβθ_q : C.βVal q - C.θVal q = -(δ * C.Fval q) / t := by
          have h2 : t * (C.βVal q - C.θVal q) + δ * C.Fval q = 0 := hχ₂_q
          field_simp [ht.1.ne']; linarith
        have hFup_q : ∀ i j, C.Fup_c q i j = p * (C.Hval q) ^ (p - 1) * C.ginv q i j := fun i j => by
          unfold ChartFlow.Fup_c; rw [show C.F = HpowOp n hn p from hF_eq]; dsimp only [HpowOp]
          rw [scalarMeanCurvOp_Fup hn _ _ (C.gMat_posDef hq) (C.hMat_posDef hq)]
          exact congrArg (· * C.ginv q i j) hφ'_eq
        set H := C.Hval q
        have hη_nn : 0 ≤ ∑ i, ∑ j, ∑ k, ∑ l,
            (C.Fhess_c q i j k l + 2 * C.bMat q i l * C.Fup_c q j k -
              C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q)) * C.ηMat q i j * C.ηMat q k l := by
          have h := HpowOp_eta_nonneg hn hp0 hp1 (C.gMat_posDef hq) (C.hMat_posDef hq) (C.ηMat_symm hq)
          simpa only [ChartFlow.Fhess_c, ChartFlow.bMat, ChartFlow.Fup_c, ChartFlow.Fval,
            show C.F = HpowOp n hn p from hF_eq] using h
        have hgrad_est : (1 - p) * (H ^ p) / ((p * H ^ (p - 1)) * H ^ 2) *
              (∑ i, ∑ j, C.Fup_c q i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) ≤
            (p * H ^ (p - 1) * H + H ^ p) *
              (∑ i, ∑ j, (C.bMat q * C.gMat q * C.bMat q) i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) -
            2 * (p * H ^ (p - 1)) * C.θVal q := by
          have h := eq_5_15_grad_est (C.gMat_posDef hq) (C.hMat_posDef hq) hp0 hp1
            (fun i => C.cov1 C.Fval q i)
          simp_rw [hFup_q]
          dsimp only [H, ChartFlow.Hval, ChartFlow.hMix, ChartFlow.ginv, ChartFlow.bMat, ChartFlow.θVal]
          exact h
        have hgrad_quad_nn : 0 ≤ ∑ i, ∑ j, C.Fup_c q i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j := by
          have hpd := Fup_posDef S.F hmono (C.gMat_posDef hq) (C.hMat_posDef hq)
          have hdot : ∑ i, ∑ j, C.Fup_c q i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j =
              dotProduct (fun i => C.cov1 C.Fval q i) ((Fup S.F (C.gMat q) (C.hMat q)).mulVec (fun i => C.cov1 C.Fval q i)) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              unfold ChartFlow.Fup_c
              change Fup S.F (C.gMat q) (C.hMat q) i j * _ * _ = _
              ring
          rw [hdot]
          by_cases hv : (fun i => C.cov1 C.Fval q i) = 0
          · simp [hv]
          · exact (by simpa [star_trivial] using hpd.dotProduct_mulVec_pos hv : (0 : ℝ) < _).le
        have hgrad_tot_coeff_nn : 0 ≤ (n : ℝ) * (2 * (p * (p - 1) * H ^ (p - 2)) / (p * H ^ (p - 1)) -
              (p * (p - 1) * H ^ (p - 2)) ^ 2 * H ^ p / (p * H ^ (p - 1)) ^ 3 +
              (p * (p - 1) * (p - 2) * H ^ (p - 3)) * H ^ p / (p * H ^ (p - 1)) ^ 2) +
            (1 - p) * H ^ p / ((p * H ^ (p - 1)) * H ^ 2) := by
          have h1 : H ^ (p - 2) = H ^ (p - 1) * H⁻¹ := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hH_pos]; congr 1; ring
          have h2 : H ^ (p - 3) = H ^ (p - 1) * H⁻¹ ^ 2 := by
            rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le, ← Real.rpow_add hH_pos]
            congr 1; norm_num; ring
          have h3 : H ^ p = H ^ (p - 1) * H := by
            rw [← Real.rpow_add_one hH_pos.ne', sub_add_cancel]
          have hHp1 : H ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hH_pos _).ne'
          have heq : (n : ℝ) * (2 * (p * (p - 1) * H ^ (p - 2)) / (p * H ^ (p - 1)) -
                (p * (p - 1) * H ^ (p - 2)) ^ 2 * H ^ p / (p * H ^ (p - 1)) ^ 3 +
                (p * (p - 1) * (p - 2) * H ^ (p - 3)) * H ^ p / (p * H ^ (p - 1)) ^ 2) +
              (1 - p) * H ^ p / ((p * H ^ (p - 1)) * H ^ 2) =
              (1 - p) * (1 - (n : ℝ) * (2 * p - 1)) / (p * H) := by
            rw [h1, h2, h3]; field_simp [hp0.ne', hH_pos.ne', hHp1]; ring
          rw [heq]; exact div_nonneg hgrad_coeff_nn (by positivity)
        have hFh2_nn : 0 ≤ ∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j := by
          obtain ⟨P, Q, κ, hκ, hQP, hPQ, hPgP, hPhP, _⟩ :=
            exists_simultaneous_diagonalization (C.gMat_posDef hq) (C.hMat_posDef hq)
          have h1 : ∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j =
              p * H ^ (p - 1) * (C.ginv q * C.h2Mat q).trace := by
            simp_rw [hFup_q]
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            have h2s := congrFun (congrFun (C.h2Mat_symm hq) i) j
            simp only [Matrix.transpose_apply] at h2s; rw [h2s]; ring
          rw [h1]
          have htr_nn : 0 ≤ (C.ginv q * C.h2Mat q).trace := by
            have hW2 : C.ginv q * C.h2Mat q = (C.ginv q * C.hMat q) * (C.ginv q * C.hMat q) := by
              unfold ChartFlow.h2Mat; simp only [Matrix.mul_assoc]
            have hW_eq : C.ginv q * C.hMat q = P * Matrix.diagonal κ * Q := by
              have hg_inv : C.ginv q = P * Pᵀ := by
                have hg_eq : C.gMat q = Qᵀ * Q := by
                  calc C.gMat q = (P * Q)ᵀ * C.gMat q * (P * Q) := by rw [hPQ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
                    _ = Qᵀ * (Pᵀ * C.gMat q * P) * Q := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
                    _ = Qᵀ * Q := by rw [hPgP, Matrix.mul_one]
                have hmul : C.gMat q * (P * Pᵀ) = 1 := by
                  rw [hg_eq]
                  calc Qᵀ * Q * (P * Pᵀ) = Qᵀ * (Q * P) * Pᵀ := by simp only [Matrix.mul_assoc]
                    _ = (P * Q)ᵀ := by rw [hQP, Matrix.mul_one, Matrix.transpose_mul]
                    _ = 1 := by rw [hPQ, Matrix.transpose_one]
                exact Matrix.inv_eq_right_inv hmul
              have hh_eq : C.hMat q = Qᵀ * Matrix.diagonal κ * Q := by
                calc C.hMat q = (P * Q)ᵀ * C.hMat q * (P * Q) := by rw [hPQ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
                  _ = Qᵀ * (Pᵀ * C.hMat q * P) * Q := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
                  _ = Qᵀ * Matrix.diagonal κ * Q := by rw [hPhP]
              rw [hg_inv, hh_eq]
              calc P * Pᵀ * (Qᵀ * Matrix.diagonal κ * Q)
                  = P * ((Q * P)ᵀ * Matrix.diagonal κ * Q) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
                _ = P * Matrix.diagonal κ * Q := by rw [hQP, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc]
            rw [hW2, hW_eq]
            calc 0 ≤ ∑ a, κ a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
              _ = (Matrix.diagonal κ * Matrix.diagonal κ).trace := by
                  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
                  refine Finset.sum_congr rfl fun a _ => by ring
              _ = (Q * (P * (Matrix.diagonal κ * Matrix.diagonal κ))).trace := by
                  rw [← Matrix.mul_assoc, hQP, Matrix.one_mul]
              _ = (P * (Matrix.diagonal κ * (Q * P) * Matrix.diagonal κ) * Q).trace := by
                  rw [hQP, Matrix.mul_one, ← Matrix.trace_mul_comm _ Q]
              _ = (P * Matrix.diagonal κ * Q * (P * Matrix.diagonal κ * Q)).trace := by
                  simp only [Matrix.mul_assoc]
          exact mul_nonneg (by positivity) htr_nn
        have hF''_np : p * (p - 1) * H ^ (p - 2) ≤ 0 := by
          have hpos_rest : 0 ≤ p * H ^ (p - 2) := by positivity
          have heq : p * (p - 1) * H ^ (p - 2) = (p * H ^ (p - 2)) * (p - 1) := by ring
          rw [heq]; exact mul_nonpos_of_nonneg_of_nonpos hpos_rest (by linarith)
        have hnon_t_nn : 0 ≤ -(2 * c * (n : ℝ) * δ * (p * (p - 1) * H ^ (p - 2)) * (C.Fval q) ^ 2 / (p * H ^ (p - 1))) := by
          have hnum : 2 * c * (n : ℝ) * δ * (p * (p - 1) * H ^ (p - 2)) * (C.Fval q) ^ 2 ≤ 0 := by
            have hpos_rest : 0 ≤ 2 * c * (n : ℝ) * δ * (C.Fval q) ^ 2 := by positivity
            have heq : 2 * c * (n : ℝ) * δ * (p * (p - 1) * H ^ (p - 2)) * (C.Fval q) ^ 2 =
                (2 * c * (n : ℝ) * δ * (C.Fval q) ^ 2) * (p * (p - 1) * H ^ (p - 2)) := by ring
            rw [heq]; exact mul_nonpos_of_nonneg_of_nonpos hpos_rest hF''_np
          have hden : 0 < p * H ^ (p - 1) := by positivity
          linarith [div_nonpos_of_nonpos_of_nonneg hnum hden.le]
        have hFh2_term_nn : 0 ≤ -((n : ℝ) * (p * (p - 1) * H ^ (p - 2)) * (C.Fval q) ^ 2 / (p * H ^ (p - 1))) *
            (∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j) := by
          have hnum : (n : ℝ) * (p * (p - 1) * H ^ (p - 2)) * (C.Fval q) ^ 2 ≤ 0 := by
            have hpos_rest : 0 ≤ (n : ℝ) * (C.Fval q) ^ 2 := by positivity
            have heq : (n : ℝ) * (p * (p - 1) * H ^ (p - 2)) * (C.Fval q) ^ 2 =
                ((n : ℝ) * (C.Fval q) ^ 2) * (p * (p - 1) * H ^ (p - 2)) := by ring
            rw [heq]; exact mul_nonpos_of_nonneg_of_nonpos hpos_rest hF''_np
          have hden : 0 < p * H ^ (p - 1) := by positivity
          have hc_nn : 0 ≤ -((n : ℝ) * (p * (p - 1) * H ^ (p - 2)) * (C.Fval q) ^ 2 / (p * H ^ (p - 1))) := by
            linarith [div_nonpos_of_nonpos_of_nonneg hnum hden.le]
          exact mul_nonneg hc_nn hFh2_nn
        have hgrad_part_nn : 0 ≤ (n : ℝ) * (2 * (p * (p - 1) * H ^ (p - 2)) / (p * H ^ (p - 1)) -
              (p * (p - 1) * H ^ (p - 2)) ^ 2 * C.Fval q / (p * H ^ (p - 1)) ^ 3 +
              (p * (p - 1) * (p - 2) * H ^ (p - 3)) * C.Fval q / (p * H ^ (p - 1)) ^ 2) *
              (∑ i, ∑ j, C.Fup_c q i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) +
            (p * H ^ (p - 1) * H + C.Fval q) *
              (∑ i, ∑ j, (C.bMat q * C.gMat q * C.bMat q) i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) -
            2 * (p * H ^ (p - 1)) * C.θVal q := by
          rw [hF_val]
          have h1 := mul_nonneg hgrad_tot_coeff_nn hgrad_quad_nn
          rw [add_mul] at h1
          linarith [hgrad_est]
        -- Simplify `h11` with `ζ = 0`, `deriv ζ = 0`, `deriv (deriv ζ) = 0`:
        have hd1_zero : deriv (fun _ : ℝ => (0 : ℝ)) (C.Fval q) = 0 := deriv_const _ _
        have hd2_zero : deriv (deriv (fun _ : ℝ => (0 : ℝ))) (C.Fval q) = 0 := by
          have : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := funext fun _ => deriv_const _ _
          rw [this]; exact deriv_const _ _
        rw [hχ₂_q, hβθ_q, hφ'_eq, hφ''_eq, hφ'''_eq, hd1_zero, hd2_zero] at h11
        simp only [mul_zero, zero_mul, add_zero, sub_zero, zero_sub, neg_mul] at h11
        have h514 : pt (C.χ₂ δ) q - C.box (C.χ₂ δ) q =
            (-(2 * c * (n : ℝ) * δ * (p * (p - 1) * H ^ (p - 2)) * (C.Fval q) ^ 2 / (p * H ^ (p - 1)))) +
            t * (∑ i, ∑ j, ∑ k, ∑ l,
              (C.Fhess_c q i j k l + 2 * C.bMat q i l * C.Fup_c q j k -
                C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q)) * C.ηMat q i j * C.ηMat q k l) +
            c * t * (
              2 * (C.Fval q) ^ 2 * (p * H ^ (p - 1)) * H +
              (-((n : ℝ) * (p * (p - 1) * H ^ (p - 2)) * (C.Fval q) ^ 2 / (p * H ^ (p - 1))) *
                (∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j)) +
              ((n : ℝ) * (2 * (p * (p - 1) * H ^ (p - 2)) / (p * H ^ (p - 1)) -
                  (p * (p - 1) * H ^ (p - 2)) ^ 2 * C.Fval q / (p * H ^ (p - 1)) ^ 3 +
                  (p * (p - 1) * (p - 2) * H ^ (p - 3)) * C.Fval q / (p * H ^ (p - 1)) ^ 2) *
                  (∑ i, ∑ j, C.Fup_c q i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) +
                (p * H ^ (p - 1) * H + C.Fval q) *
                  (∑ i, ∑ j, (C.bMat q * C.gMat q * C.bMat q) i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) -
                2 * (p * H ^ (p - 1)) * C.θVal q)) := by
          rw [h11]
          have hq2 : q.2 = t := rfl
          rw [hq2]
          set S_η := ∑ i, ∑ j, ∑ k, ∑ l,
            (C.Fhess_c q i j k l + 2 * C.bMat q i l * C.Fup_c q j k -
              C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q)) * C.ηMat q i j * C.ηMat q k l
          set S_h2 := ∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j
          set S_gF := ∑ i, ∑ j, C.Fup_c q i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j
          set S_bgb := ∑ i, ∑ j, (C.bMat q * C.gMat q * C.bMat q) i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j
          set F1 := p * H ^ (p - 1)
          have hF1_ne : F1 ≠ 0 := (mul_pos hp0 (Real.rpow_pos_of_pos hH_pos _)).ne'
          field_simp [ht.1.ne', hF1_ne]
          ring
        have hstrict : 0 < 2 * (C.Fval q) ^ 2 * (p * H ^ (p - 1)) * H := by positivity
        have hct_pos : 0 < c * t := mul_pos hc_pos ht.1
        have hbr_pos : 0 < c * t * (2 * (C.Fval q) ^ 2 * (p * H ^ (p - 1)) * H +
            (-((n : ℝ) * (p * (p - 1) * H ^ (p - 2)) * (C.Fval q) ^ 2 / (p * H ^ (p - 1))) *
              (∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j)) +
            ((n : ℝ) * (2 * (p * (p - 1) * H ^ (p - 2)) / (p * H ^ (p - 1)) -
                (p * (p - 1) * H ^ (p - 2)) ^ 2 * C.Fval q / (p * H ^ (p - 1)) ^ 3 +
                (p * (p - 1) * (p - 2) * H ^ (p - 3)) * C.Fval q / (p * H ^ (p - 1)) ^ 2) *
                (∑ i, ∑ j, C.Fup_c q i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) +
              (p * H ^ (p - 1) * H + C.Fval q) *
                (∑ i, ∑ j, (C.bMat q * C.gMat q * C.bMat q) i j * C.cov1 C.Fval q i * C.cov1 C.Fval q j) -
              2 * (p * H ^ (p - 1)) * C.θVal q)) :=
          mul_pos hct_pos (by linarith)
        have htη_nn : 0 ≤ t * (∑ i, ∑ j, ∑ k, ∑ l,
            (C.Fhess_c q i j k l + 2 * C.bMat q i l * C.Fup_c q j k -
              C.Fup_c q i j * C.Fup_c q k l / (δ * C.Fval q)) * C.ηMat q i j * C.ηMat q k l) :=
          mul_nonneg ht.1.le hη_nn
        linarith
    -- Convert `0 < S.chi2 δ y_arg t_arg` to the stated inequality by dividing by `t_arg > 0`!
    have hpos := hpos_chi2 y_arg t_arg ht_mem
    have htU : t_arg ∈ S.U := S.hIco ⟨ht_arg.1.le, ht_arg.2⟩
    let C := S.chartFlowAt y_arg
    have hq := S.origin_mem_chartDomain y_arg htU
    have hH_pos : 0 < S.H_mean y_arg t_arg := S.H_mean_pos hn htU
    have hF_eq_H : S.F_speed y_arg t_arg = (S.H_mean y_arg t_arg) ^ p := by
      rw [← S.chartMap_origin y_arg, ← S.chartFlowAt_Fval y_arg hq, ← S.chartFlowAt_Hval y_arg hq]
      unfold ChartFlow.Fval; rw [show C.F = HpowOp n hn p from hF_eq]
      exact scalarMeanCurvOp_bilinVal hn _ _ (C.hMat_symm hq)
    have htrF_eq_H : S.trFdot_val y_arg t_arg = (n : ℝ) * (p * (S.H_mean y_arg t_arg) ^ (p - 1)) := by
      have hH_eq : ((C.gMat (S.chartOrigin y_arg, t_arg))⁻¹ * C.hMat (S.chartOrigin y_arg, t_arg)).trace =
          S.H_mean y_arg t_arg := by
        change C.Hval (S.chartOrigin y_arg, t_arg) = _
        rw [S.chartFlowAt_Hval y_arg hq, S.chartMap_origin y_arg]
      rw [← S.chartMap_origin y_arg, ← S.chartFlowAt_trF y_arg hq]
      unfold ChartFlow.trF; rw [show C.F = HpowOp n hn p from hF_eq]; dsimp only [HpowOp]
      rw [scalarMeanCurvOp_trFdot hn _ _ (C.gMat_posDef hq) (C.hMat_posDef hq), hH_eq, deriv_rpow_1 hH_pos,
        S.chartMap_origin y_arg]
    have hchi2_eq : S.chi2 δ y_arg t_arg / t_arg =
        S.dtF y_arg t_arg - S.thetaVal y_arg t_arg -
          c * (n : ℝ) * p * (S.H_mean y_arg t_arg) ^ (2 * p - 1) +
        (p / (p + 1)) * S.F_speed y_arg t_arg / t_arg := by
      unfold SpaceFormFlow.chi2 SpaceFormFlow.chi1
      have hFtr : S.F_speed y_arg t_arg * S.trFdot_val y_arg t_arg =
          (n : ℝ) * p * (S.H_mean y_arg t_arg) ^ (2 * p - 1) := by
        rw [hF_eq_H, htrF_eq_H]
        have h1 : (S.H_mean y_arg t_arg) ^ p * (S.H_mean y_arg t_arg) ^ (p - 1) =
            (S.H_mean y_arg t_arg) ^ (2 * p - 1) := by
          rw [← Real.rpow_add hH_pos]; congr 1; ring
        calc (S.H_mean y_arg t_arg) ^ p * ((n : ℝ) * (p * (S.H_mean y_arg t_arg) ^ (p - 1)))
            = (n : ℝ) * p * ((S.H_mean y_arg t_arg) ^ p * (S.H_mean y_arg t_arg) ^ (p - 1)) := by ring
          _ = _ := by rw [h1]
      rw [mul_assoc (c * t_arg), hFtr]
      dsimp only [δ]
      field_simp [ht_arg.1.ne']
      ring
    rw [← hchi2_eq]
    exact div_pos hpos ht_arg.1

/-! ### Theorem 1: Unified Main Theorem (BIS1, §1, p. 1048) -/

/-- **Theorem 1** (BIS1, §1, p. 1048):
Let `f` be a strictly monotone, 1-homogeneous, convex curvature function, `0 < p ≤ 1`,
`F = f^p`, and `c ≥ 0`. Let `x` be a strictly convex solution of `∂_t x = -F ν` in a space form
of constant sectional curvature `c ≥ 0`. Then:
1. For general convex `f`: `∂_t F - b^{ij} ∇_i F ∇_j F + (p / (p + 1)) F / t > 0`.
2. For `f = H` and `1/2 + 1/(2n) < p < 1`:
   `∂_t (H^p) - b^{ij} ∇_i (H^p) ∇_j (H^p) - (c p / (2 p - 1)) H^{2p - 1} + (p / (p + 1)) H^p / t > 0`.
3. For `f = H` and `0 < p ≤ 1/2 + 1/(2n)` or `p = 1`:
   `∂_t (H^p) - b^{ij} ∇_i (H^p) ∇_j (H^p) - c n p H^{2p - 1} + (p / (p + 1)) H^p / t > 0`. -/
theorem theorem_1 (hn : 1 ≤ n) {c : ℝ} (hc : 0 ≤ c)
    (S : SpaceFormFlow I M gN c n)
    (f : PosOneHomCurvatureFn n)
    (hconv : ConvexOn ℝ (posCone n) f.Φ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hF_eq : S.F = powerOp f p) :
    (∀ y : M, ∀ t ∈ Set.Ioo 0 S.T, 0 < S.Q_harnack (p / (p + 1)) y t) ∧
    (f = meanCurvFn hn → (1 : ℝ) / 2 + 1 / (2 * (n : ℝ)) < p → p < 1 →
      ∀ y : M, ∀ t ∈ Set.Ioo 0 S.T,
        0 < S.dtF y t - S.thetaVal y t - c * p / (2 * p - 1) * (S.H_mean y t) ^ (2 * p - 1) +
          (p / (p + 1)) * S.F_speed y t / t) ∧
    (f = meanCurvFn hn → ((0 < p ∧ p ≤ (1 : ℝ) / 2 + 1 / (2 * (n : ℝ))) ∨ p = 1) →
      ∀ y : M, ∀ t ∈ Set.Ioo 0 S.T,
        0 < S.dtF y t - S.thetaVal y t - c * (n : ℝ) * p * (S.H_mean y t) ^ (2 * p - 1) +
          (p / (p + 1)) * S.F_speed y t / t) := by
  refine ⟨theorem_15 hn hc S f hconv hp0 hp1 hF_eq, ?_, ?_⟩
  · rintro rfl hp_lo hp_hi y t ht
    have htU : t ∈ S.U := S.hIco ⟨ht.1.le, ht.2⟩
    let S_H := S.toHpowFlow hn hp0 hF_eq
    have h16 := theorem_16_large_p hn hc S_H hp_lo.le hp_hi rfl y t ht
    have hF_same : S_H.F_speed y t = S.F_speed y t := retagF_F_speed S _ _ htU
    have hdt_same : S_H.dtF y t = S.dtF y t := retagF_dtF S _ _ htU
    have hθ_same : S_H.thetaVal y t = S.thetaVal y t := retagF_thetaVal S _ _ htU
    have hH_same : S_H.H_mean y t = S.H_mean y t := rfl
    rwa [hdt_same, hθ_same, hH_same, hF_same] at h16
  · rintro rfl hp_case y t ht
    have htU : t ∈ S.U := S.hIco ⟨ht.1.le, ht.2⟩
    let S_H := S.toHpowFlow hn hp0 hF_eq
    have h16 := theorem_16_small_p hn hc S_H hp_case rfl y t ht
    have hF_same : S_H.F_speed y t = S.F_speed y t := retagF_F_speed S _ _ htU
    have hdt_same : S_H.dtF y t = S.dtF y t := retagF_dtF S _ _ htU
    have hθ_same : S_H.thetaVal y t = S.thetaVal y t := retagF_thetaVal S _ _ htU
    have hH_same : S_H.H_mean y t = S.H_mean y t := rfl
    rwa [hdt_same, hθ_same, hH_same, hF_same] at h16

end MainHarnackTheorems

end HarnackSphere

import HarnackSphere.SpaceFormFlow

/-!
# Basic Evolution Equations (BIS1 §3, Lemmas 2 & 3)

This module proves all nine evolution equations of **Lemma 2** and the Christoffel evolution
equation **Lemma 3 (Eq. (3.1))** of Bryan–Ivaki–Scheuer (*Comm. Anal. Geom.* 26 (2018),
pp. 1054–1055) for a strictly convex hypersurface evolving by `∂_t x = -F ν` in a Riemannian
space form `(N^{n+1}, gN)` of constant sectional curvature `c`:

1. `lemma_2_1`: `∂_t g_{ij} = -2 F h_{ij}`
2. `lemma_2_2`: `∇̄_t ν = ∇ F = g^{kl} (∇_l F) ∂_k x`
3. `lemma_2_3`: `∂_t h_{ij} = ∇_i ∇_j F - F (h²)_{ij} + c F g_{ij}`
4. `lemma_2_4`: `∂_t g^{ij} = 2 F h^{ij}`
5. `lemma_2_5`: `∂_t h_i^j = g^{jk} ∇_k ∇_i F + F (h²)_i^j + c F δ_i^j`
6. `lemma_2_6`: `(∂_t - □) h_{ij} = F^{kl,rs} ∇_i h_{kl} ∇_j h_{rs} + (F^{kl}(h²)_{kl} - c tr(Ḟ)) h_{ij} - (F + F^{kl} h_{kl}) (h²)_{ij} + c (F + F^{kl} h_{kl}) g_{ij}`
7. `lemma_2_7`: `(∂_t - □) h_i^j` (mixed form)
8. `lemma_2_8`: `(∂_t - □) F = F (F^{ij} (h²)_{ij} + c tr(Ḟ))`
9. `lemma_2_9`: `∂_t b^{ij} = -b^{ik} b^{jl} ∇_k ∇_l F + F g^{ij} - c F (b g b)^{ij}`
10. `lemma_3` (**Eq. (3.1)**): `∂_t Γ^k_{ij} = -g^{kl} (∇_i(F h_{jl}) + ∇_j(F h_{il}) - ∇_l(F h_{ij}))`.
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

/-! ### Helper: Ambient Derivative of `xt = -F ν` -/

lemma Di_xt_eq {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i : Fin n) :
    C.Di C.xt q i = (-C.cov1 C.Fval q i) • C.ν q + (-C.Fval q) • C.Di C.ν q i := by
  have hev : C.xt =ᶠ[𝓝 q] fun p => (-C.Fval p) • C.ν p := by
    filter_upwards [C.isOpen_Ω.mem_nhds hq] with p hp; exact C.hflow_eq hp
  have hcongr : C.Di C.xt q i = C.Di (fun p => (-C.Fval p) • C.ν p) q i := by
    unfold Di
    have h1 := gN.leviCivitaConnection.alongMap_congr
      (J := 𝓘(ℝ, (Fin n → ℝ) × ℝ)) (f := C.x) (V := C.xt)
      (W := fun p => (-C.Fval p) • C.ν p) (hev.mono fun _ h => h)
    exact congrArg (fun L => L (dirS i)) h1
  rw [hcongr]
  have hF_md : MDifferentiableAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) 𝓘(ℝ, ℝ) (fun p => -C.Fval p) q :=
    ((C.contDiffAt_Fval hq).neg.differentiableAt (by simp)).mdifferentiableAt
  have he := FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace IN) (C.x q)
  have hν_sc : MDifferentiableAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) 𝓘(ℝ, EN)
      (sectionCoord ℝ (F := EN) C.x C.ν (C.x q)) q :=
    mdifferentiableAt_sectionCoord C.x C.ν ((C.hν_sm q hq).mdifferentiableAt (by simp)) he
  have hsmul := gN.leviCivitaConnection.alongMap_smul (J := 𝓘(ℝ, (Fin n → ℝ) × ℝ))
    (f := C.x) (V := C.ν) (fun p => -C.Fval p) hF_md hν_sc
  have hdir := congrArg (fun L => L (dirS i)) hsmul
  change C.Di (fun p => (-C.Fval p) • C.ν p) q i =
      (-C.Fval q) • C.Di C.ν q i +
        (mvfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) (fun p => -C.Fval p) q (dirS i)) • C.ν q at hdir
  have hmv : mvfderiv 𝓘(ℝ, (Fin n → ℝ) × ℝ) (fun p => -C.Fval p) q (dirS i) = -C.cov1 C.Fval q i := by
    rw [TauCeti.mvfderiv_eq_fderiv_apply (fun p => -C.Fval p) q (dirS i)]
    exact pd_neg (i := i) ((C.contDiffAt_Fval hq).differentiableAt (by simp))
  rw [hmv] at hdir
  rw [hdir, add_comm]

/-- `gN(∇̄_t ν, ν) = 0`. -/
lemma gN_Dt_nu_nu {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) :
    gN (C.x q) (C.Dt C.ν q) (C.ν q) = 0 := by
  have hev : (fun p => gN (C.x p) (C.ν p) (C.ν p)) =ᶠ[𝓝 q] fun _ => (1 : ℝ) := by
    filter_upwards [C.isOpen_Ω.mem_nhds hq] with p hp; exact C.hν_unit p hp
  have h0 : pt (fun p => gN (C.x p) (C.ν p) (C.ν p)) q = 0 := by
    rw [pt_congr hev, pt_const]
  rw [C.pt_gN_pair hq ((C.hν_sm q hq).mdifferentiableAt (by simp))
    ((C.hν_sm q hq).mdifferentiableAt (by simp)), nondeg_symm gN (C.x q) (C.ν q)] at h0
  linarith

/-! ### Lemma 2, Items 1–5 -/

/-- **Lemma 2, item 1** (§3, p. 1054): `∂_t g_{ij} = -2 F h_{ij}`. -/
theorem lemma_2_1 {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j : Fin n) :
    pt (fun p => C.gMat p i j) q = -2 * C.Fval q * C.hMat q i j := by
  have h := C.pt_gN_pair hq ((C.contMDiffAt_xi hq i).mdifferentiableAt (by simp))
    ((C.contMDiffAt_xi hq j).mdifferentiableAt (by simp))
  change pt (fun p => C.gMat p i j) q = _ at h
  rw [h, C.Dt_xi_eq_Di_xt hq i, C.Dt_xi_eq_Di_xt hq j, C.Di_xt_eq hq i, C.Di_xt_eq hq j]
  simp only [map_add, FunLike.coe_add, Pi.add_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, C.hν_orth_xi hq, nondeg_symm gN (C.x q) (C.xi q i) (C.ν q),
    mul_zero, zero_add]
  rw [nondeg_symm gN (C.x q) (C.xi q i) (C.Di C.ν q j)]
  have hhs : C.hMat q j i = C.hMat q i j := by
    have := congrFun (congrFun (C.hMat_symm hq) i) j; simpa [Matrix.transpose_apply] using this
  change -C.Fval q * C.hMat q i j + -C.Fval q * C.hMat q j i = _
  rw [hhs]; ring

/-- Tangential pairing of `∇̄_t ν` with `∂_j x` equals `∇_j F`. -/
lemma gN_Dt_nu_xi {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (j : Fin n) :
    gN (C.x q) (C.Dt C.ν q) (C.xi q j) = C.cov1 C.Fval q j := by
  have hev : (fun p => gN (C.x p) (C.ν p) (C.xi p j)) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
    filter_upwards [C.isOpen_Ω.mem_nhds hq] with p hp; exact C.hν_orth_xi hp j
  have h0 : pt (fun p => gN (C.x p) (C.ν p) (C.xi p j)) q = 0 := by
    rw [pt_congr hev, pt_const]
  rw [C.pt_gN_pair hq ((C.hν_sm q hq).mdifferentiableAt (by simp))
    ((C.contMDiffAt_xi hq j).mdifferentiableAt (by simp)),
    C.Dt_xi_eq_Di_xt hq j, C.Di_xt_eq hq j] at h0
  simp only [map_add, map_smul, smul_eq_mul, C.hν_unit q hq,
    nondeg_symm gN (C.x q) (C.ν q) (C.Di C.ν q j), C.gN_Di_nu_nu hq j,
    mul_one, mul_zero, add_zero] at h0
  linarith

/-- **Normal evolution** (§3, p. 1054): `∇̄_t ν = ∇ F = ∑ k, (∑ l, g^{kl} ∇_l F) ∂_k x`. -/
theorem Dt_nu_eq {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) :
    C.Dt C.ν q = ∑ k : Fin n, (∑ l : Fin n, C.ginv q k l * C.cov1 C.Fval q l) • C.xi q k := by
  apply C.ambient_eq_of_pairings hq
  · intro j
    rw [C.gN_Dt_nu_xi hq j]
    simp only [map_sum, map_smul, clm_sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hmul : C.gMat q * C.ginv q = 1 := Matrix.mul_nonsing_inv _ (C.gMat_det_isUnit hq)
    have hgs : ∀ k, C.gMat q k j = C.gMat q j k := fun k => by
      have := congrFun (congrFun (C.gMat_symm q) j) k; simpa [Matrix.transpose_apply] using this
    calc C.cov1 C.Fval q j
        = ∑ l : Fin n, (C.gMat q * C.ginv q) j l * C.cov1 C.Fval q l := by
          rw [hmul]; simp [Matrix.one_apply]
      _ = ∑ l : Fin n, (∑ k : Fin n, C.gMat q j k * C.ginv q k l) * C.cov1 C.Fval q l := by
          simp only [Matrix.mul_apply]
      _ = ∑ k : Fin n, (∑ l : Fin n, C.ginv q k l * C.cov1 C.Fval q l) * C.gMat q k j := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun l _ => by rw [hgs k]; ring
  · rw [C.gN_Dt_nu_nu hq]
    simp only [map_sum, map_smul, clm_sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine (Finset.sum_eq_zero fun k _ => ?_).symm
    rw [nondeg_symm gN (C.x q), C.hν_orth_xi hq k, mul_zero]

/-- **Lemma 2, item 3** (§3, p. 1054): `∂_t h_{ij} = ∇_i ∇_j F - F (h²)_{ij} + c F g_{ij}`. -/
theorem lemma_2_3 {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j : Fin n) :
    pt (fun p => C.hMat p i j) q =
      C.cov2 C.Fval q i j - C.Fval q * C.h2Mat q i j + c * C.Fval q * C.gMat q i j := by
  have := nondegLCContMDiff gN
  have h := C.pt_gN_pair hq ((C.contMDiffAt_Di (C.hν_sm q hq) i).mdifferentiableAt (by simp))
    ((C.contMDiffAt_xi hq j).mdifferentiableAt (by simp))
  change pt (fun p => C.hMat p i j) q = _ at h
  -- Term 2: `gN(∇̄_i ν, ∇̄_t (∂_j x)) = -F (h²)_{ij}`!
  have ht2 : gN (C.x q) (C.Di C.ν q i) (C.Dt (fun p => C.xi p j) q) = -C.Fval q * C.h2Mat q i j := by
    rw [C.Dt_xi_eq_Di_xt hq j, C.Di_xt_eq hq j]
    simp only [map_add, map_smul, smul_eq_mul, C.gN_Di_nu_nu hq i, mul_zero, zero_add]
    rw [C.weingarten hq i]
    simp only [map_sum, map_smul, clm_sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hhs : ∀ a b, C.hMat q a b = C.hMat q b a := fun a b => by
      have := congrFun (congrFun (C.hMat_symm hq) b) a; simpa [Matrix.transpose_apply] using this
    have hgi_s : ∀ a b, C.ginv q a b = C.ginv q b a := fun a b => by
      have := congrFun (congrFun (C.ginv_symm (q := q)) b) a; simpa [Matrix.transpose_apply] using this
    have h2 : ∑ k : Fin n, C.hMix q k i * gN (C.x q) (C.xi q k) (C.Di C.ν q j) = C.h2Mat q i j := by
      have hpair : ∀ k, gN (C.x q) (C.xi q k) (C.Di C.ν q j) = C.hMat q k j := fun k => by
        rw [nondeg_symm gN (C.x q)]; change C.hMat q j k = C.hMat q k j; exact hhs j k
      simp_rw [hpair]
      unfold h2Mat hMix
      simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => by rw [hhs m i, hgi_s k m]; ring
    rw [h2]
  -- Term 1: `gN(∇̄_t (∇̄_i ν), ∂_j x) = ∇_i ∇_j F + c F g_{ij}` via `Dt_Di_sub`!
  have ht1 : gN (C.x q) (C.Dt (fun p => C.Di C.ν p i) q) (C.xi q j) =
      C.cov2 C.Fval q i j + c * C.Fval q * C.gMat q i j := by
    have hcomm := C.Dt_Di_sub (C.hν_sm q hq) i
    have hpair := congrArg (fun ξ => gN (C.x q) ξ (C.xi q j)) hcomm
    rw [map_sub, FunLike.coe_sub, Pi.sub_apply] at hpair
    change _ = nondegRm gN (C.x q) (C.xt q) (C.xi q i) (C.ν q) (C.xi q j) at hpair
    rw [C.hcurv, C.hflow_eq hq] at hpair
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      C.hν_unit q hq, nondeg_symm gN (C.x q) (C.xi q i) (C.ν q),
      C.hν_orth_xi hq i, C.hν_orth_xi hq j, mul_zero, mul_one, zero_sub] at hpair
    -- Compute `gN(∇̄_i (∇̄_t ν), ∂_j x) = ∇_i ∇_j F`:
    have hcov_dt : gN (C.x q) (C.Di (fun p => C.Dt C.ν p) q i) (C.xi q j) = C.cov2 C.Fval q i j := by
      have hp := C.pd_gN_pair hq ((C.contMDiffAt_Dt (C.hν_sm q hq)).mdifferentiableAt (by simp))
        ((C.contMDiffAt_xi hq j).mdifferentiableAt (by simp)) i
      have hev : (fun p => gN (C.x p) (C.Dt C.ν p) (C.xi p j)) =ᶠ[𝓝 q] fun p => C.cov1 C.Fval p j := by
        filter_upwards [C.isOpen_Ω.mem_nhds hq] with p hp; exact C.gN_Dt_nu_xi hp j
      rw [pd_congr hev, C.gauss_formula hq i j] at hp
      simp only [map_sub, map_sum, map_smul, smul_eq_mul, C.gN_Dt_nu_nu hq,
        mul_zero, sub_zero] at hp
      have hs : ∑ m, C.Γ q m i j * gN (C.x q) (C.Dt C.ν q) (C.xi q m) =
          ∑ m, C.Γ q m i j * C.cov1 C.Fval q m :=
        Finset.sum_congr rfl fun m _ => by rw [C.gN_Dt_nu_xi hq m]
      rw [hs] at hp
      unfold cov2 covCov; linarith
    change _ - _ = c * -(-C.Fval q * C.gMat q i j) at hpair
    linarith
  rw [h, ht1, ht2]; ring

/-- **Lemma 2, item 2** (§3, p. 1054): `∂_t g^{ij} = 2 F (g⁻¹ h g⁻¹)^{ij}`. -/
theorem lemma_2_2 {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j : Fin n) :
    pt (fun p => C.ginv p i j) q = 2 * C.Fval q * (C.ginv q * C.hMat q * C.ginv q) i j := by
  unfold ginv
  rw [pt_eq_pdir, pdir_matrix_inv ((C.contDiffAt_gMat hq).differentiableAt (by simp))
    (C.gMat_det_isUnit hq) i j]
  simp_rw [show ∀ k l, pdir (dirT n) (fun p => C.gMat p k l) q = pt (fun p => C.gMat p k l) q from
    fun _ _ => rfl, C.lemma_2_1 hq]
  simp only [Matrix.mul_apply]
  have h1 : ∑ k : Fin n, ∑ l : Fin n, C.ginv q i k * C.ginv q l j * (-2 * C.Fval q * C.hMat q k l) =
      -(2 * C.Fval q * ∑ l : Fin n, (∑ k : Fin n, C.ginv q i k * C.hMat q k l) * C.ginv q l j) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  change -∑ k : Fin n, ∑ l : Fin n, C.ginv q i k * C.ginv q l j * (-2 * C.Fval q * C.hMat q k l) = _
  rw [h1, neg_neg]; rfl

/-- **Lemma 2, item 4** (§3, p. 1054):
`∂_t h_i^j = g^{jk} ∇_k ∇_i F + F (h²)_i^j + c F δ_i^j` (with `hMix q j i = h_i^j`). -/
theorem lemma_2_4 {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (j i : Fin n) :
    pt (fun p => C.hMix p j i) q =
      (∑ k : Fin n, C.ginv q j k * C.cov2 C.Fval q i k) +
        C.Fval q * (C.hMix q * C.hMix q) j i + c * C.Fval q * (if j = i then 1 else 0) := by
  conv_lhs => unfold hMix; simp only [Matrix.mul_apply]
  rw [pt_sum _ fun k _ =>
    ((C.contDiffAt_ginv_entry hq j k).mul (C.contDiffAt_hMat_entry hq k i)).differentiableAt (by simp)]
  have hterm : ∀ k, pt (fun p => C.ginv p j k * C.hMat p k i) q =
      pt (fun p => C.ginv p j k) q * C.hMat q k i + C.ginv q j k * pt (fun p => C.hMat p k i) q :=
    fun k => pt_mul ((C.contDiffAt_ginv_entry hq j k).differentiableAt (by simp))
      ((C.contDiffAt_hMat_entry hq k i).differentiableAt (by simp))
  simp_rw [hterm, C.lemma_2_2 hq, C.lemma_2_3 hq, Finset.sum_add_distrib]
  have hcovsym : ∀ k, C.cov2 C.Fval q k i = C.cov2 C.Fval q i k := fun k =>
    C.cov2_symm ((C.contDiffAt_Fval hq).of_le (by simp)) k i
  have ht1 : ∑ k : Fin n, 2 * C.Fval q * (C.ginv q * C.hMat q * C.ginv q) j k * C.hMat q k i =
      2 * C.Fval q * (C.hMix q * C.hMix q) j i := by
    have hmul : (C.ginv q * C.hMat q * C.ginv q) * C.hMat q = C.hMix q * C.hMix q := by
      unfold hMix; simp only [Matrix.mul_assoc]
    conv_rhs => rw [← hmul, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have ht2 : ∑ k : Fin n, C.ginv q j k * (C.cov2 C.Fval q k i - C.Fval q * C.h2Mat q k i +
        c * C.Fval q * C.gMat q k i) =
      (∑ k : Fin n, C.ginv q j k * C.cov2 C.Fval q i k) -
      C.Fval q * (C.hMix q * C.hMix q) j i + c * C.Fval q * (if j = i then 1 else 0) := by
    simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have ha : ∑ k, C.ginv q j k * C.cov2 C.Fval q k i = ∑ k, C.ginv q j k * C.cov2 C.Fval q i k :=
      Finset.sum_congr rfl fun k _ => by rw [hcovsym k]
    have hb : ∑ k, C.ginv q j k * (C.Fval q * C.h2Mat q k i) = C.Fval q * (C.hMix q * C.hMix q) j i := by
      have hmul : C.ginv q * C.h2Mat q = C.hMix q * C.hMix q := by
        unfold h2Mat hMix; simp only [Matrix.mul_assoc]
      rw [← hmul]; simp only [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hc : ∑ k, C.ginv q j k * (c * C.Fval q * C.gMat q k i) =
        c * C.Fval q * (if j = i then 1 else 0) := by
      have hgi : C.ginv q * C.gMat q = 1 := Matrix.nonsing_inv_mul _ (C.gMat_det_isUnit hq)
      have hij := congrFun (congrFun hgi j) i
      simp only [Matrix.mul_apply, Matrix.one_apply] at hij
      rw [← hij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [ha, hb, hc]
  rw [ht1, ht2]; ring

/-! ### Simons' Identity & Lemma 2, Items 6–9 -/

/-- Commutation of covariant derivatives of `h` (**Simons' identity**):
`□ h_{ij} = F^{kl} ∇_i ∇_j h_{kl} + c tr(Ḟ) h_{ij} - c (F^{kl} h_{kl}) g_{ij} + (F^{kl} h_{kl}) (h²)_{ij} - (F^{kl} (h²)_{kl}) h_{ij}`. -/
theorem simons_box_h {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j : Fin n) :
    C.box_02 C.hMat q i j =
      (∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.cov2_02 C.hMat q i j k l) +
        c * C.trF q * C.hMat q i j -
        c * (∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.hMat q k l) * C.gMat q i j +
        (∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.hMat q k l) * C.h2Mat q i j -
        (∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.h2Mat q k l) * C.hMat q i j := by
  -- Step 1: Codazzi gives `∇_k ∇_l h_{ij} = ∇_k ∇_i h_{lj}` and `∇_i ∇_k h_{lj} = ∇_i ∇_j h_{kl}`!
  have hcovh_cod : ∀ a b d e, C.cov2_02 C.hMat q a b d e = C.cov2_02 C.hMat q a d b e := fun a b d e => by
    unfold cov2_02
    have hev : (fun p => C.cov02 C.hMat p b d e) =ᶠ[𝓝 q] fun p => C.cov02 C.hMat p d b e := by
      filter_upwards [C.isOpen_Ω.mem_nhds hq] with p hp; exact C.codazzi hp b d e
    rw [pd_congr hev]
    have hs1 : ∑ m, C.Γ q m a b * C.cov02 C.hMat q m d e = ∑ m, C.Γ q m a b * C.cov02 C.hMat q d m e :=
      Finset.sum_congr rfl fun m _ => by rw [C.codazzi hq m d e]
    have hs2 : ∑ m, C.Γ q m a d * C.cov02 C.hMat q b m e = ∑ m, C.Γ q m a d * C.cov02 C.hMat q m b e :=
      Finset.sum_congr rfl fun m _ => by rw [C.codazzi hq b m e]
    have hs3 : ∑ m, C.Γ q m a e * C.cov02 C.hMat q b d m = ∑ m, C.Γ q m a e * C.cov02 C.hMat q d b m :=
      Finset.sum_congr rfl fun m _ => by rw [C.codazzi hq b d m]
    rw [hs1, hs2, hs3]; ring
  have hcovh_sym34 : ∀ a b d e, C.cov2_02 C.hMat q a b d e = C.cov2_02 C.hMat q a b e d := fun a b d e => by
    unfold cov2_02
    have hev : (fun p => C.cov02 C.hMat p b d e) =ᶠ[𝓝 q] fun p => C.cov02 C.hMat p b e d := by
      filter_upwards [C.isOpen_Ω.mem_nhds hq] with p hp; exact C.cov02_hMat_symm_23 hp b d e
    rw [pd_congr hev]
    have hs1 : ∑ m, C.Γ q m a b * C.cov02 C.hMat q m d e = ∑ m, C.Γ q m a b * C.cov02 C.hMat q m e d :=
      Finset.sum_congr rfl fun m _ => by rw [C.cov02_hMat_symm_23 hq m d e]
    have hs2 : ∑ m, C.Γ q m a d * C.cov02 C.hMat q b m e = ∑ m, C.Γ q m a d * C.cov02 C.hMat q b e m :=
      Finset.sum_congr rfl fun m _ => by rw [C.cov02_hMat_symm_23 hq b m e]
    have hs3 : ∑ m, C.Γ q m a e * C.cov02 C.hMat q b d m = ∑ m, C.Γ q m a e * C.cov02 C.hMat q b m d :=
      Finset.sum_congr rfl fun m _ => by rw [C.cov02_hMat_symm_23 hq b d m]
    rw [hs1, hs2, hs3]; ring
  -- Step 2: For every `(k, l)`, commute `∇_k ∇_l h_{ij}` to `∇_i ∇_j h_{kl}` via `ricci_02` + `gauss_eq`!
  have hcomm_kl : ∀ k l, C.cov2_02 C.hMat q k l i j =
      C.cov2_02 C.hMat q i j k l -
        (∑ m, C.R_op q k i l m * C.hMat q m j) -
        (∑ m, C.R_op q k i j m * C.hMat q l m) := fun k l => by
    have h1 : C.cov2_02 C.hMat q k l i j = C.cov2_02 C.hMat q k i l j := hcovh_cod k l i j
    have h2 : C.cov2_02 C.hMat q i k l j = C.cov2_02 C.hMat q i j k l := by
      rw [hcovh_sym34 i k l j, hcovh_cod i k j l, hcovh_sym34 i j k l]
    have hric := C.ricci_02 hq (fun r s => C.contDiffAt_hMat_entry hq r s) k i l j
    linarith
  -- Step 3: Contract `F^{kl}` with `hcomm_kl` and substitute Gauss equation!
  have hgs : ∀ a b, C.gMat q a b = C.gMat q b a := fun a b => by
    have := congrFun (congrFun (C.gMat_symm q) b) a; simpa [Matrix.transpose_apply] using this
  have hhs : ∀ a b, C.hMat q a b = C.hMat q b a := fun a b => by
    have := congrFun (congrFun (C.hMat_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have hFs : ∀ a b, C.Fup_c q a b = C.Fup_c q b a := fun a b => by
    have := congrFun (congrFun (C.Fup_c_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have htr_eq : C.trF q = ∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.gMat q k l := by
    unfold trF trFdot
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      change C.gMat q k l * C.Fup_c q l k = _; rw [hFs l k]; ring
  -- Cancellation 1: `g * Fup * h` is symmetric!
  have hcancel1 : ∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.gMat q i l * C.hMat q k j =
      ∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.gMat q j k * C.hMat q l i := by
    have hsym := g_mul_Fup_mul_h_symm C.F (C.gMat_posDef hq) (C.hMat_posDef hq)
    have hij := congrFun (congrFun hsym j) i
    simp only [Matrix.transpose_apply, Matrix.mul_apply] at hij
    have hlhs : ∑ k, ∑ l, C.Fup_c q k l * C.gMat q i l * C.hMat q k j =
        (C.gMat q * C.Fup_c q * C.hMat q) i j := by
      simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => by rw [hFs l k]; ring
    have hrhs : ∑ k, ∑ l, C.Fup_c q k l * C.gMat q j k * C.hMat q l i =
        (C.gMat q * C.Fup_c q * C.hMat q) j i := by
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hlhs, hrhs]; exact hij
  -- Cancellation 2: `h * Fup * h * g⁻¹ * h` is symmetric!
  have hcancel2 : ∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.hMat q i l * C.h2Mat q k j =
      ∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.hMat q j k * C.h2Mat q l i := by
    have hsym := h_mul_Fup_mul_h2_symm C.F (C.gMat_posDef hq) (C.hMat_posDef hq)
    have hij := congrFun (congrFun hsym j) i
    have hmul_eq : C.hMat q * C.Fup_c q * C.hMat q * C.ginv q * C.hMat q =
        C.hMat q * C.Fup_c q * C.h2Mat q := by unfold h2Mat; simp only [Matrix.mul_assoc]
    change (C.hMat q * C.Fup_c q * C.hMat q * C.ginv q * C.hMat q) i j =
      (C.hMat q * C.Fup_c q * C.hMat q * C.ginv q * C.hMat q) j i at hij
    rw [hmul_eq] at hij
    have hlhs : ∑ k, ∑ l, C.Fup_c q k l * C.hMat q i l * C.h2Mat q k j =
        (C.hMat q * C.Fup_c q * C.h2Mat q) i j := by
      simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => by rw [hFs l k]; ring
    have hrhs : ∑ k, ∑ l, C.Fup_c q k l * C.hMat q j k * C.h2Mat q l i =
        (C.hMat q * C.Fup_c q * C.h2Mat q) j i := by
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hlhs, hrhs]; exact hij
  -- Helper: `∑ m, hMix m a * hMat m b = h2Mat a b`!
  have hhMix_h : ∀ a b, ∑ m : Fin n, C.hMix q m a * C.hMat q m b = C.h2Mat q a b := fun a b => by
    unfold hMix h2Mat; simp only [Matrix.mul_apply]
    have hgi_s : ∀ r s, C.ginv q r s = C.ginv q s r := fun r s => by
      have := congrFun (congrFun (C.ginv_symm (q := q)) s) r; simpa [Matrix.transpose_apply] using this
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by rw [hhs r a, hgi_s m r]; ring
  -- Evaluate the two curvature sums `S₁` and `S₂`:
  have hS1 : ∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * ∑ m : Fin n, C.R_op q k i l m * C.hMat q m j =
      c * (∑ k, ∑ l, C.Fup_c q k l * C.gMat q i l * C.hMat q k j) -
        c * C.trF q * C.hMat q i j +
        (∑ k, ∑ l, C.Fup_c q k l * C.hMat q i l * C.h2Mat q k j) -
        (∑ k, ∑ l, C.Fup_c q k l * C.hMat q k l) * C.h2Mat q i j := by
    have hinner : ∀ k l, ∑ m : Fin n, C.R_op q k i l m * C.hMat q m j =
        c * (C.gMat q i l * C.hMat q k j - C.gMat q k l * C.hMat q i j) +
        C.hMat q i l * C.h2Mat q k j - C.hMat q k l * C.h2Mat q i j := fun k l => by
      simp only [C.gauss_eq hq k i l, sub_mul, add_mul, mul_sub, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
      have ha : ∑ m, c * (C.gMat q i l * if m = k then 1 else 0) * C.hMat q m j =
          c * (C.gMat q i l * C.hMat q k j) := by
        rw [Finset.sum_eq_single k]
        · simp; ring
        · intro m _ hmk; simp [hmk]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      have hb : ∑ m, c * (C.gMat q k l * if m = i then 1 else 0) * C.hMat q m j =
          c * (C.gMat q k l * C.hMat q i j) := by
        rw [Finset.sum_eq_single i]
        · simp; ring
        · intro m _ hmi; simp [hmi]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have hc : ∑ m, C.hMat q i l * C.hMix q m k * C.hMat q m j = C.hMat q i l * C.h2Mat q k j := by
        rw [← hhMix_h k j, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      have hd : ∑ m, C.hMat q k l * C.hMix q m i * C.hMat q m j = C.hMat q k l * C.h2Mat q i j := by
        rw [← hhMix_h i j, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      rw [ha, hb, hc, hd]
    simp only [hinner, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, htr_eq]
    have hx1 : ∑ k, ∑ l, C.Fup_c q k l * (c * (C.gMat q i l * C.hMat q k j)) =
        c * ∑ k, ∑ l, C.Fup_c q k l * C.gMat q i l * C.hMat q k j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    have hx2 : ∑ k, ∑ l, C.Fup_c q k l * (c * (C.gMat q k l * C.hMat q i j)) =
        c * (∑ k, ∑ l, C.Fup_c q k l * C.gMat q k l) * C.hMat q i j := by
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => by ring
    have hx3 : ∑ k, ∑ l, C.Fup_c q k l * (C.hMat q i l * C.h2Mat q k j) =
        ∑ k, ∑ l, C.Fup_c q k l * C.hMat q i l * C.h2Mat q k j :=
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have hx4 : ∑ k, ∑ l, C.Fup_c q k l * (C.hMat q k l * C.h2Mat q i j) =
        (∑ k, ∑ l, C.Fup_c q k l * C.hMat q k l) * C.h2Mat q i j := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => by ring
    rw [hx1, hx2, hx3, hx4]
  have hS2 : ∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * ∑ m : Fin n, C.R_op q k i j m * C.hMat q l m =
      c * (∑ k, ∑ l, C.Fup_c q k l * C.hMat q k l) * C.gMat q i j -
        c * (∑ k, ∑ l, C.Fup_c q k l * C.gMat q j k * C.hMat q l i) +
        (∑ k, ∑ l, C.Fup_c q k l * C.h2Mat q k l) * C.hMat q i j -
        ∑ k, ∑ l, C.Fup_c q k l * C.hMat q j k * C.h2Mat q l i := by
    have hinner : ∀ k l, ∑ m : Fin n, C.R_op q k i j m * C.hMat q l m =
        c * (C.gMat q i j * C.hMat q l k - C.gMat q k j * C.hMat q l i) +
        C.hMat q i j * C.h2Mat q k l - C.hMat q k j * C.h2Mat q i l := fun k l => by
      simp only [C.gauss_eq hq k i j, sub_mul, add_mul, mul_sub, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
      have ha : ∑ m, c * (C.gMat q i j * if m = k then 1 else 0) * C.hMat q l m =
          c * (C.gMat q i j * C.hMat q l k) := by
        rw [Finset.sum_eq_single k]
        · simp; ring
        · intro m _ hmk; simp [hmk]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      have hb : ∑ m, c * (C.gMat q k j * if m = i then 1 else 0) * C.hMat q l m =
          c * (C.gMat q k j * C.hMat q l i) := by
        rw [Finset.sum_eq_single i]
        · simp; ring
        · intro m _ hmi; simp [hmi]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have hc : ∑ m, C.hMat q i j * C.hMix q m k * C.hMat q l m = C.hMat q i j * C.h2Mat q k l := by
        rw [← hhMix_h k l, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by rw [hhs l m]; ring
      have hd : ∑ m, C.hMat q k j * C.hMix q m i * C.hMat q l m = C.hMat q k j * C.h2Mat q i l := by
        rw [← hhMix_h i l, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by rw [hhs l m]; ring
      rw [ha, hb, hc, hd]
    simp only [hinner, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h2s : ∀ a b, C.h2Mat q a b = C.h2Mat q b a := fun a b => by
      have := congrFun (congrFun (C.h2Mat_symm hq) b) a; simpa [Matrix.transpose_apply] using this
    have hx1 : ∑ k, ∑ l, C.Fup_c q k l * (c * (C.gMat q i j * C.hMat q l k)) =
        c * (∑ k, ∑ l, C.Fup_c q k l * C.hMat q k l) * C.gMat q i j := by
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => by rw [hhs l k]; ring
    have hx2 : ∑ k, ∑ l, C.Fup_c q k l * (c * (C.gMat q k j * C.hMat q l i)) =
        c * ∑ k, ∑ l, C.Fup_c q k l * C.gMat q j k * C.hMat q l i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by rw [hgs k j]; ring
    have hx3 : ∑ k, ∑ l, C.Fup_c q k l * (C.hMat q i j * C.h2Mat q k l) =
        (∑ k, ∑ l, C.Fup_c q k l * C.h2Mat q k l) * C.hMat q i j := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => by ring
    have hx4 : ∑ k, ∑ l, C.Fup_c q k l * (C.hMat q k j * C.h2Mat q i l) =
        ∑ k, ∑ l, C.Fup_c q k l * C.hMat q j k * C.h2Mat q l i :=
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
        rw [hhs k j, h2s i l]; ring
    rw [hx1, hx2, hx3, hx4]
  unfold box_02
  simp_rw [hcomm_kl, mul_sub, Finset.sum_sub_distrib]
  rw [hS1, hS2, hcancel1, hcancel2]
  ring

/-- **Lemma 2, item 5** (§3, p. 1054):
`(∂_t - □) h_{ij} = F^{kl,rs} ∇_i h_{kl} ∇_j h_{rs} + (F^{kl}(h²)_{kl} - c tr(Ḟ)) h_{ij} - (F + F^{kl} h_{kl}) (h²)_{ij} + c (F + F^{kl} h_{kl}) g_{ij}`. -/
theorem lemma_2_5 {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j : Fin n) :
    pt (fun p => C.hMat p i j) q - C.box_02 C.hMat q i j =
      (∑ k : Fin n, ∑ l : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        C.Fhess_c q k l r s * C.cov02 C.hMat q i r s * C.cov02 C.hMat q j k l) +
        ((∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.h2Mat q k l) - c * C.trF q) * C.hMat q i j -
        (C.Fval q + ∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.hMat q k l) * C.h2Mat q i j +
        c * (C.Fval q + ∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.hMat q k l) * C.gMat q i j := by
  rw [C.lemma_2_3 hq i j, C.eq_2_9 hq i j, C.simons_box_h hq i j]
  ring

/-- **Lemma 2, item 6** (§3, p. 1055): mixed evolution `(∂_t - □) h_i^j` (with `hMix q j i = h_i^j`). -/
theorem lemma_2_6 {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (j i : Fin n) :
    pt (fun p => C.hMix p j i) q - (∑ m : Fin n, C.ginv q j m * C.box_02 C.hMat q m i) =
      (∑ m : Fin n, C.ginv q j m * ∑ k : Fin n, ∑ l : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        C.Fhess_c q k l r s * C.cov02 C.hMat q m r s * C.cov02 C.hMat q i k l) +
        ((∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.h2Mat q k l) - c * C.trF q) * C.hMix q j i +
        (C.Fval q - ∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.hMat q k l) * (C.hMix q * C.hMix q) j i +
        c * (C.Fval q + ∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.hMat q k l) *
          (if j = i then 1 else 0) := by
  -- Use `lemma_2_4`, `lemma_2_3`, and `lemma_2_5` contracted with `g^{jm}`!
  have h1 : pt (fun p => C.hMix p j i) q =
      (∑ m : Fin n, C.ginv q j m * pt (fun p => C.hMat p m i) q) +
        2 * C.Fval q * (C.hMix q * C.hMix q) j i := by
    rw [C.lemma_2_4 hq j i]
    simp_rw [C.lemma_2_3 hq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have ha : ∑ m, C.ginv q j m * C.cov2 C.Fval q m i = ∑ m, C.ginv q j m * C.cov2 C.Fval q i m :=
      Finset.sum_congr rfl fun m _ => by rw [C.cov2_symm ((C.contDiffAt_Fval hq).of_le (by simp))]
    have hb : ∑ m, C.ginv q j m * (C.Fval q * C.h2Mat q m i) = C.Fval q * (C.hMix q * C.hMix q) j i := by
      have hmul : C.ginv q * C.h2Mat q = C.hMix q * C.hMix q := by unfold h2Mat hMix; simp only [Matrix.mul_assoc]
      rw [← hmul]; simp only [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hc : ∑ m, C.ginv q j m * (c * C.Fval q * C.gMat q m i) =
        c * C.Fval q * (if j = i then 1 else 0) := by
      have hgi : C.ginv q * C.gMat q = 1 := Matrix.nonsing_inv_mul _ (C.gMat_det_isUnit hq)
      have hji := congrFun (congrFun hgi j) i
      simp only [Matrix.mul_apply, Matrix.one_apply] at hji
      rw [← hji, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [ha, hb, hc]; ring
  rw [h1]
  have hdiff : (∑ m, C.ginv q j m * pt (fun p => C.hMat p m i) q) -
      (∑ m, C.ginv q j m * C.box_02 C.hMat q m i) =
      ∑ m, C.ginv q j m * (pt (fun p => C.hMat p m i) q - C.box_02 C.hMat q m i) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ => by ring
  have hsub : (∑ m, C.ginv q j m * pt (fun p => C.hMat p m i) q) +
      2 * C.Fval q * (C.hMix q * C.hMix q) j i - (∑ m, C.ginv q j m * C.box_02 C.hMat q m i) =
      (∑ m, C.ginv q j m * (pt (fun p => C.hMat p m i) q - C.box_02 C.hMat q m i)) +
      2 * C.Fval q * (C.hMix q * C.hMix q) j i := by linarith
  rw [hsub]
  have hsplit_26 : ∑ m, C.ginv q j m * (pt (fun p => C.hMat p m i) q - C.box_02 C.hMat q m i) =
      (∑ m, C.ginv q j m * ∑ k, ∑ l, ∑ r, ∑ s,
        C.Fhess_c q k l r s * C.cov02 C.hMat q m r s * C.cov02 C.hMat q i k l) +
      (∑ m, C.ginv q j m * (((∑ k, ∑ l, C.Fup_c q k l * C.h2Mat q k l) - c * C.trF q) * C.hMat q m i)) -
      (∑ m, C.ginv q j m * ((C.Fval q + ∑ k, ∑ l, C.Fup_c q k l * C.hMat q k l) * C.h2Mat q m i)) +
      (∑ m, C.ginv q j m * (c * (C.Fval q + ∑ k, ∑ l, C.Fup_c q k l * C.hMat q k l) * C.gMat q m i)) := by
    have hpt : ∀ m, C.ginv q j m * (pt (fun p => C.hMat p m i) q - C.box_02 C.hMat q m i) =
        C.ginv q j m * (∑ k, ∑ l, ∑ r, ∑ s,
          C.Fhess_c q k l r s * C.cov02 C.hMat q m r s * C.cov02 C.hMat q i k l) +
        C.ginv q j m * (((∑ k, ∑ l, C.Fup_c q k l * C.h2Mat q k l) - c * C.trF q) * C.hMat q m i) -
        C.ginv q j m * ((C.Fval q + ∑ k, ∑ l, C.Fup_c q k l * C.hMat q k l) * C.h2Mat q m i) +
        C.ginv q j m * (c * (C.Fval q + ∑ k, ∑ l, C.Fup_c q k l * C.hMat q k l) * C.gMat q m i) := fun m => by
      rw [C.lemma_2_5 hq m i]; ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsplit_26]
  have ha : ∑ m, C.ginv q j m * (((∑ k, ∑ l, C.Fup_c q k l * C.h2Mat q k l) - c * C.trF q) * C.hMat q m i) =
      ((∑ k, ∑ l, C.Fup_c q k l * C.h2Mat q k l) - c * C.trF q) * C.hMix q j i := by
    unfold hMix; simp only [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hb : ∑ m, C.ginv q j m * ((C.Fval q + ∑ k, ∑ l, C.Fup_c q k l * C.hMat q k l) * C.h2Mat q m i) =
      (C.Fval q + ∑ k, ∑ l, C.Fup_c q k l * C.hMat q k l) * (C.hMix q * C.hMix q) j i := by
    have hmul : C.ginv q * C.h2Mat q = C.hMix q * C.hMix q := by unfold h2Mat hMix; simp only [Matrix.mul_assoc]
    rw [← hmul]; simp only [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hc : ∑ m, C.ginv q j m * (c * (C.Fval q + ∑ k, ∑ l, C.Fup_c q k l * C.hMat q k l) * C.gMat q m i) =
      c * (C.Fval q + ∑ k, ∑ l, C.Fup_c q k l * C.hMat q k l) * (if j = i then 1 else 0) := by
    have hgi : C.ginv q * C.gMat q = 1 := Matrix.nonsing_inv_mul _ (C.gMat_det_isUnit hq)
    have hji := congrFun (congrFun hgi j) i
    simp only [Matrix.mul_apply, Matrix.one_apply] at hji
    rw [← hji, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
  rw [ha, hb, hc]; ring

/-- **Lemma 2, item 9** (§3, p. 1055):
`∂_t F = □ F + F (F^{ij} (h²)_{ij} + c tr(Ḟ))`. -/
theorem lemma_2_9 {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) :
    pt C.Fval q =
      C.box C.Fval q +
        C.Fval q * ((∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.h2Mat q i j) + c * C.trF q) := by
  have hg_u : IsUnit (C.gMat q) := (Matrix.isUnit_iff_isUnit_det _).mpr (C.gMat_det_isUnit hq)
  have hΩ : (C.gMat q)⁻¹ * matSym (C.hMat q) ∈ C.F.Ω :=
    mem_Ω_of_posDef C.F (C.gMat_posDef hq) (C.hMat_posDef hq)
  have hbil_diff : DifferentiableAt ℝ (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
      C.F.bilinVal p.1 p.2) (C.gMat q, C.hMat q) :=
    (C.F.contDiffAt_bilinVal hg_u hΩ).differentiableAt (by simp)
  have hg_diff := (C.contDiffAt_gMat hq).differentiableAt (by simp)
  have hh_diff := (C.contDiffAt_hMat hq).differentiableAt (by simp)
  have hcomp := hbil_diff.hasFDerivAt.comp q (hg_diff.hasFDerivAt.prodMk hh_diff.hasFDerivAt)
  -- Express `pt Fval = (∂F/∂g)(pt gMat) + (∂F/∂h)(pt hMat)`:
  let dg := fderiv ℝ C.gMat q (dirT n)
  let dh := fderiv ℝ C.hMat q (dirT n)
  have hdg_entry : ∀ i j, dg i j = pt (fun p => C.gMat p i j) q := fun i j => by
    let ev : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hc := ev.hasFDerivAt.comp q hg_diff.hasFDerivAt
    unfold pt; change _ = fderiv ℝ (ev ∘ C.gMat) q (dirT n); rw [hc.fderiv]; rfl
  have hdh_entry : ∀ i j, dh i j = pt (fun p => C.hMat p i j) q := fun i j => by
    let ev : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hc := ev.hasFDerivAt.comp q hh_diff.hasFDerivAt
    unfold pt; change _ = fderiv ℝ (ev ∘ C.hMat) q (dirT n); rw [hc.fderiv]; rfl
  have hdh_sym : dhᵀ = dh := by
    ext i j; simp only [Matrix.transpose_apply, hdh_entry, C.lemma_2_3 hq]
    have h1 := C.cov2_symm ((C.contDiffAt_Fval hq).of_le (by simp)) j i
    have h2 : C.h2Mat q j i = C.h2Mat q i j := by
      have := congrFun (congrFun (C.h2Mat_symm hq) i) j; simpa [Matrix.transpose_apply] using this
    have h3 : C.gMat q j i = C.gMat q i j := by
      have := congrFun (congrFun (C.gMat_symm q) i) j; simpa [Matrix.transpose_apply] using this
    rw [h1, h2, h3]
  have hsplit : pt C.Fval q =
      fderiv ℝ (fun G => C.F.bilinVal G (C.hMat q)) (C.gMat q) dg +
      fderiv ℝ (C.F.bilinVal (C.gMat q)) (C.hMat q) dh := by
    have hp1 := hbil_diff.hasFDerivAt.comp (C.gMat q)
      ((hasFDerivAt_id (C.gMat q)).prodMk (hasFDerivAt_const (C.hMat q) (C.gMat q)))
    have hp2 := hbil_diff.hasFDerivAt.comp (C.hMat q)
      ((hasFDerivAt_const (C.gMat q) (C.hMat q)).prodMk (hasFDerivAt_id (C.hMat q)))
    have hf1 : fderiv ℝ (fun G => C.F.bilinVal G (C.hMat q)) (C.gMat q) =
        (fderiv ℝ (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
          C.F.bilinVal p.1 p.2) (C.gMat q, C.hMat q)).comp
          ((ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ)).prod 0) := hp1.fderiv
    have hf2 : fderiv ℝ (C.F.bilinVal (C.gMat q)) (C.hMat q) =
        (fderiv ℝ (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
          C.F.bilinVal p.1 p.2) (C.gMat q, C.hMat q)).comp
          (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ))) := hp2.fderiv
    unfold pt Fval
    change fderiv ℝ ((fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
        C.F.bilinVal p.1 p.2) ∘ fun p => (C.gMat p, C.hMat p)) q (dirT n) = _
    rw [hcomp.fderiv, hf1, hf2]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply]
    rw [← map_add]
    congr 1
    ext <;> simp [dg, dh]
  rw [hsplit, eq_2_6 C.F (C.gMat_posDef hq) (C.hMat_posDef hq),
    fderiv_bilinVal_eq_sum C.F (C.gMat_posDef hq) (C.hMat_posDef hq) hdh_sym]
  simp_rw [hdg_entry, hdh_entry, C.lemma_2_1 hq, C.lemma_2_3 hq]
  have hFs : ∀ a b, C.Fup_c q a b = C.Fup_c q b a := fun a b => by
    have := congrFun (congrFun (C.Fup_c_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have hhs : ∀ a b, C.hMat q a b = C.hMat q b a := fun a b => by
    have := congrFun (congrFun (C.hMat_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have ht1 : -(∑ i, ∑ j, ∑ l, C.Fup_c q l i * C.hMix q j l * (-2 * C.Fval q * C.hMat q i j)) =
      2 * C.Fval q * ∑ i, ∑ l, C.Fup_c q i l * C.h2Mat q i l := by
    have hsum_j : ∀ i l, ∑ j : Fin n, C.hMix q j l * C.hMat q i j = C.h2Mat q i l := fun i l => by
      unfold hMix h2Mat; simp only [Matrix.mul_apply]
      calc ∑ j, (∑ m, C.ginv q j m * C.hMat q m l) * C.hMat q i j
          = ∑ m, (∑ j, C.hMat q i j * C.ginv q j m) * C.hMat q m l := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = _ := rfl
    calc -(∑ i, ∑ j, ∑ l, C.Fup_c q l i * C.hMix q j l * (-2 * C.Fval q * C.hMat q i j))
        = 2 * C.Fval q * ∑ i, ∑ l, C.Fup_c q i l * ∑ j, C.hMix q j l * C.hMat q i j := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by rw [hFs l i]; ring
      _ = 2 * C.Fval q * ∑ i, ∑ l, C.Fup_c q i l * C.h2Mat q i l := by simp_rw [hsum_j]
  have htr_eq : C.trF q = ∑ i : Fin n, ∑ j : Fin n, C.Fup_c q i j * C.gMat q i j := by
    unfold trF trFdot; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      change C.gMat q i j * C.Fup_c q j i = _; rw [hFs j i]; ring
  change -(∑ i, ∑ j, ∑ l, C.Fup_c q l i * C.hMix q j l * (-2 * C.Fval q * C.hMat q i j)) +
      (∑ i, ∑ j, C.Fup_c q i j * (C.cov2 C.Fval q i j - C.Fval q * C.h2Mat q i j +
        c * C.Fval q * C.gMat q i j)) = _
  rw [ht1]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hx1 : ∑ i, ∑ j, C.Fup_c q i j * (C.Fval q * C.h2Mat q i j) =
      C.Fval q * ∑ i, ∑ j, C.Fup_c q i j * C.h2Mat q i j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  have hx2 : ∑ i, ∑ j, C.Fup_c q i j * (c * C.Fval q * C.gMat q i j) =
      c * C.Fval q * C.trF q := by
    rw [htr_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hx1, hx2]
  unfold box; ring

/-- Time derivative of `b^{ij} = (h⁻¹)^{ij}`:
`∂_t b^{ij} = -b^{ik} b^{jl} ∇_k ∇_l F + F g^{ij} - c F (b g b)^{ij}`. -/
theorem pt_bMat {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j : Fin n) :
    pt (fun p => C.bMat p i j) q =
      -(∑ k : Fin n, ∑ l : Fin n, C.bMat q i k * C.bMat q j l * C.cov2 C.Fval q k l) +
        C.Fval q * C.ginv q i j - c * C.Fval q * (C.bMat q * C.gMat q * C.bMat q) i j := by
  conv_lhs => unfold bMat
  rw [pt_eq_pdir, pdir_matrix_inv ((C.contDiffAt_hMat hq).differentiableAt (by simp))
    (C.hMat_det_isUnit hq) i j]
  simp_rw [show ∀ k l, pdir (dirT n) (fun p => C.hMat p k l) q = pt (fun p => C.hMat p k l) q from
    fun _ _ => rfl, C.lemma_2_3 hq]
  have hbs : ∀ a b, C.bMat q a b = C.bMat q b a := fun a b => by
    have := congrFun (congrFun (C.bMat_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have hbh_l : C.bMat q * C.hMat q = 1 := Matrix.nonsing_inv_mul _ (C.hMat_det_isUnit hq)
  have hbh_r : C.hMat q * C.bMat q = 1 := Matrix.mul_nonsing_inv _ (C.hMat_det_isUnit hq)
  have hterm2 : ∑ k : Fin n, ∑ l : Fin n, C.bMat q i k * C.bMat q l j * (C.Fval q * C.h2Mat q k l) =
      C.Fval q * C.ginv q i j := by
    have hmul : C.bMat q * C.h2Mat q * C.bMat q = C.ginv q := by
      unfold h2Mat
      calc C.bMat q * (C.hMat q * C.ginv q * C.hMat q) * C.bMat q
          = (C.bMat q * C.hMat q) * C.ginv q * (C.hMat q * C.bMat q) := by simp only [Matrix.mul_assoc]
        _ = C.ginv q := by rw [hbh_l, hbh_r, Matrix.one_mul, Matrix.mul_one]
    have hij := congrFun (congrFun hmul i) j
    rw [← hij]
    simp only [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hterm3 : ∑ k : Fin n, ∑ l : Fin n, C.bMat q i k * C.bMat q l j * (c * C.Fval q * C.gMat q k l) =
      c * C.Fval q * (C.bMat q * C.gMat q * C.bMat q) i j := by
    simp only [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hterm1 : ∑ k : Fin n, ∑ l : Fin n, C.bMat q i k * C.bMat q l j * C.cov2 C.Fval q k l =
      ∑ k : Fin n, ∑ l : Fin n, C.bMat q i k * C.bMat q j l * C.cov2 C.Fval q k l :=
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hbs l j]
  change -(∑ k, ∑ l, C.bMat q i k * C.bMat q l j *
      (C.cov2 C.Fval q k l - C.Fval q * C.h2Mat q k l + c * C.Fval q * C.gMat q k l)) = _
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hterm1, hterm2, hterm3]; ring

/-! ### Lemma 3 (Eq. (3.1)): Evolution of the Christoffel Symbols -/

/-- **Lemma 3 (Eq. (3.1), p. 1054)**:
`∂_t Γ^k_{ij} = -g^{kl} (∇_i(F h_{jl}) + ∇_j(F h_{il}) - ∇_l(F h_{ij}))`. -/
theorem lemma_3 {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (k i j : Fin n) :
    pt (fun p => C.Γ p k i j) q =
      -∑ l : Fin n, C.ginv q k l *
        (C.cov02 (fun p => C.Fval p • C.hMat p) q i j l +
         C.cov02 (fun p => C.Fval p • C.hMat p) q j i l -
         C.cov02 (fun p => C.Fval p • C.hMat p) q l i j) := by
  -- Step 1: General coordinate identity `∂_t Γ^k_{ij} = (1/2) g^{kl} (∇_i A_{jl} + ∇_j A_{il} - ∇_l A_{ij})`
  -- for `A_{ab}(p) = pt (gMat · a b) p = -2 F(p) h_{ab}(p)`!
  let A : (Fin n → ℝ) × ℝ → Matrix (Fin n) (Fin n) ℝ := fun p => (-2 * C.Fval p) • C.hMat p
  have hA_eq : ∀ a b, (fun p => pt (fun r => C.gMat r a b) p) =ᶠ[𝓝 q] fun p => A p a b := fun a b => by
    filter_upwards [C.isOpen_Ω.mem_nhds hq] with p hp
    simpa [A, Matrix.smul_apply, smul_eq_mul] using C.lemma_2_1 hp a b
  have hA_sm : ∀ a b, ContDiffAt ℝ ∞ (fun p => A p a b) q := fun a b => by
    simp only [A, Matrix.smul_apply, smul_eq_mul]
    exact (contDiffAt_const.mul (C.contDiffAt_Fval hq)).mul (C.contDiffAt_hMat_entry hq a b)
  -- Differentiate `Γ^k_{ij} = (1/2) ∑ l, g^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})` in `t`:
  have hdg_sm : ∀ r a b, ContDiffAt ℝ ∞ (pd r (fun p => C.gMat p a b)) q := fun r a b =>
    contDiffAt_pd (C.contDiffAt_gMat_entry hq a b)
  unfold Γ
  rw [pt_const_mul (1 / 2 : ℝ) (DifferentiableAt.fun_sum fun l _ =>
    ((C.contDiffAt_ginv_entry hq k l).mul (((hdg_sm i j l).add (hdg_sm j i l)).sub (hdg_sm l i j))).differentiableAt (by simp)),
    pt_sum _ fun l _ =>
      ((C.contDiffAt_ginv_entry hq k l).mul (((hdg_sm i j l).add (hdg_sm j i l)).sub (hdg_sm l i j))).differentiableAt (by simp)]
  have hterm : ∀ l, pt (fun p => C.ginv p k l *
        (pd i (fun r => C.gMat r j l) p + pd j (fun r => C.gMat r i l) p - pd l (fun r => C.gMat r i j) p)) q =
      pt (fun p => C.ginv p k l) q *
        (pd i (fun r => C.gMat r j l) q + pd j (fun r => C.gMat r i l) q - pd l (fun r => C.gMat r i j) q) +
      C.ginv q k l * (pd i (fun p => A p j l) q + pd j (fun p => A p i l) q - pd l (fun p => A p i j) q) := fun l => by
    rw [pt_mul ((C.contDiffAt_ginv_entry hq k l).differentiableAt (by simp))
      ((((hdg_sm i j l).add (hdg_sm j i l)).sub (hdg_sm l i j)).differentiableAt (by simp)),
      pt_sub (((hdg_sm i j l).add (hdg_sm j i l)).differentiableAt (by simp))
        ((hdg_sm l i j).differentiableAt (by simp)),
      pt_add ((hdg_sm i j l).differentiableAt (by simp)) ((hdg_sm j i l).differentiableAt (by simp)),
      pt_pd_comm ((C.contDiffAt_gMat_entry hq j l).of_le (by simp)),
      pt_pd_comm ((C.contDiffAt_gMat_entry hq i l).of_le (by simp)),
      pt_pd_comm ((C.contDiffAt_gMat_entry hq i j).of_le (by simp)),
      pd_congr (hA_eq j l), pd_congr (hA_eq i l), pd_congr (hA_eq i j)]
  simp_rw [hterm, Finset.sum_add_distrib]
  -- Simplify the first sum: `(1/2) ∑ l, (pt g^{kl}) * (2 Γ^m_{ij} g_{ml}) = -∑ l, g^{kl} ∑ m, Γ^m_{ij} A_{ml}`!
  have hkoszul : ∀ l, pd i (fun r => C.gMat r j l) q + pd j (fun r => C.gMat r i l) q -
      pd l (fun r => C.gMat r i j) q = 2 * ∑ m : Fin n, C.Γ q m i j * C.gMat q m l := fun l => by
    have h1 := C.pd_g_eq hq i j l
    have h2 := C.pd_g_eq hq j i l
    have h3 := C.pd_g_eq hq l i j
    have hgs : ∀ a b, C.gMat q a b = C.gMat q b a := fun a b => by
      have := congrFun (congrFun (C.gMat_symm q) b) a; simpa [Matrix.transpose_apply] using this
    have hsym1 : ∑ m, C.Γ q m j i * C.gMat q m l = ∑ m, C.Γ q m i j * C.gMat q m l :=
      Finset.sum_congr rfl fun m _ => by rw [C.Γ_symm q m j i]
    have hsym2 : ∑ m, C.Γ q m i l * C.gMat q j m = ∑ m, C.Γ q m l i * C.gMat q m j :=
      Finset.sum_congr rfl fun m _ => by rw [C.Γ_symm q m i l, hgs j m]
    have hsym3 : ∑ m, C.Γ q m j l * C.gMat q i m = ∑ m, C.Γ q m l j * C.gMat q i m :=
      Finset.sum_congr rfl fun m _ => by rw [C.Γ_symm q m j l]
    linarith
  have hsum1 : ∑ l : Fin n, pt (fun p => C.ginv p k l) q *
        (pd i (fun r => C.gMat r j l) q + pd j (fun r => C.gMat r i l) q - pd l (fun r => C.gMat r i j) q) =
      -2 * ∑ l : Fin n, C.ginv q k l * ∑ m : Fin n, C.Γ q m i j * A q m l := by
    simp_rw [hkoszul]
    have hpt_gi : ∀ l, pt (fun p => C.ginv p k l) q =
        -∑ r : Fin n, ∑ s : Fin n, C.ginv q k r * C.ginv q s l * A q r s := fun l => by
      unfold ginv
      rw [pt_eq_pdir, pdir_matrix_inv ((C.contDiffAt_gMat hq).differentiableAt (by simp))
        (C.gMat_det_isUnit hq) k l]
      congr 1; refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      change C.ginv q k r * C.ginv q s l * pdir (dirT n) (fun p => C.gMat p r s) q =
        C.ginv q k r * C.ginv q s l * A q r s
      have h := C.lemma_2_1 hq r s
      simpa [A, Matrix.smul_apply, smul_eq_mul, pt_eq_pdir] using congrArg (C.ginv q k r * C.ginv q s l * ·) h
    have hgi_r : C.gMat q * C.ginv q = 1 := Matrix.mul_nonsing_inv _ (C.gMat_det_isUnit hq)
    have hAs : ∀ a b, A q a b = A q b a := fun a b => by
      have := congrFun (congrFun (C.hMat_symm hq) b) a
      simp only [A, Matrix.smul_apply, smul_eq_mul]
      simpa [Matrix.transpose_apply] using congrArg ((-2 * C.Fval q) * ·) this
    simp_rw [hpt_gi]
    calc ∑ l, -(∑ r, ∑ s, C.ginv q k r * C.ginv q s l * A q r s) *
            (2 * ∑ m, C.Γ q m i j * C.gMat q m l)
        = -2 * ∑ r, ∑ m, C.ginv q k r * C.Γ q m i j * ∑ s, A q r s * ∑ l, C.gMat q m l * C.ginv q l s := by
          rw [Finset.mul_sum]
          have hgi_s : ∀ a b, C.ginv q a b = C.ginv q b a := fun a b => by
            have := congrFun (congrFun (C.ginv_symm (q := q)) b) a; simpa [Matrix.transpose_apply] using this
          calc ∑ l, -(∑ r, ∑ s, C.ginv q k r * C.ginv q s l * A q r s) *
                  (2 * ∑ m, C.Γ q m i j * C.gMat q m l)
              = ∑ l, ∑ r, ∑ s, ∑ m, (-2) * (C.ginv q k r * C.Γ q m i j * A q r s * (C.gMat q m l * C.ginv q l s)) := by
                refine Finset.sum_congr rfl fun l _ => ?_
                rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [mul_comm _ (2 * _), Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun m _ => by rw [hgi_s s l]; ring
            _ = ∑ r, ∑ l, ∑ s, ∑ m, (-2) * (C.ginv q k r * C.Γ q m i j * A q r s * (C.gMat q m l * C.ginv q l s)) :=
                Finset.sum_comm
            _ = ∑ r, ∑ m, ∑ s, ∑ l, (-2) * (C.ginv q k r * C.Γ q m i j * A q r s * (C.gMat q m l * C.ginv q l s)) := by
                refine Finset.sum_congr rfl fun r _ => ?_
                calc ∑ l, ∑ s, ∑ m, _ = ∑ l, ∑ m, ∑ s, _ := Finset.sum_congr rfl fun l _ => Finset.sum_comm
                  _ = ∑ m, ∑ l, ∑ s, _ := Finset.sum_comm
                  _ = ∑ m, ∑ s, ∑ l, _ := Finset.sum_congr rfl fun m _ => Finset.sum_comm
            _ = ∑ r, (-2) * ∑ m, C.ginv q k r * C.Γ q m i j * ∑ s, A q r s * ∑ l, C.gMat q m l * C.ginv q l s := by
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun l _ => by ring
      _ = -2 * ∑ r, ∑ m, C.ginv q k r * C.Γ q m i j * ∑ s, A q r s * (C.gMat q * C.ginv q) m s := by
          simp only [Matrix.mul_apply]
      _ = -2 * ∑ r, C.ginv q k r * ∑ m, C.Γ q m i j * A q m r := by
          rw [hgi_r]
          congr 1; refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
          simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
          rw [hAs r m]; ring
  -- Combine into `(1/2) ∑ l, g^{kl} (∇_i A_{jl} + ∇_j A_{il} - ∇_l A_{ij})`:
  have hcov_comb : ∀ l, pd i (fun p => A p j l) q + pd j (fun p => A p i l) q - pd l (fun p => A p i j) q -
      2 * ∑ m : Fin n, C.Γ q m i j * A q m l =
      C.cov02 A q i j l + C.cov02 A q j i l - C.cov02 A q l i j := fun l => by
    unfold cov02
    have hAs : ∀ a b, A q a b = A q b a := fun a b => by
      have := congrFun (congrFun (C.hMat_symm hq) b) a
      simp only [A, Matrix.smul_apply, smul_eq_mul]
      simpa [Matrix.transpose_apply] using congrArg ((-2 * C.Fval q) * ·) this
    have hs1 : ∑ m, C.Γ q m j i * A q m l = ∑ m, C.Γ q m i j * A q m l :=
      Finset.sum_congr rfl fun m _ => by rw [C.Γ_symm q m j i]
    have hs2 : ∑ m, C.Γ q m i l * A q j m = ∑ m, C.Γ q m l i * A q m j :=
      Finset.sum_congr rfl fun m _ => by rw [C.Γ_symm q m i l, hAs j m]
    have hs3 : ∑ m, C.Γ q m j l * A q i m = ∑ m, C.Γ q m l j * A q i m :=
      Finset.sum_congr rfl fun m _ => by rw [C.Γ_symm q m j l]
    linarith
  have hA_scale : ∀ a b d, C.cov02 A q a b d = (-2 : ℝ) * C.cov02 (fun p => C.Fval p • C.hMat p) q a b d := by
    intro a b d
    unfold cov02
    simp only [A, Matrix.smul_apply, smul_eq_mul]
    have hsm : (fun p => -2 * C.Fval p * C.hMat p b d) = fun p => (-2 : ℝ) * (C.Fval p * C.hMat p b d) := by
      funext p; ring
    rw [hsm, pd_const_mul (-2)
      (((C.contDiffAt_Fval hq).mul (C.contDiffAt_hMat_entry hq b d)).differentiableAt (by simp))]
    have hs1 : ∑ m, C.Γ q m a b * (-2 * C.Fval q * C.hMat q m d) =
        (-2 : ℝ) * ∑ m, C.Γ q m a b * (C.Fval q * C.hMat q m d) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    have hs2 : ∑ m, C.Γ q m a d * (-2 * C.Fval q * C.hMat q b m) =
        (-2 : ℝ) * ∑ m, C.Γ q m a d * (C.Fval q * C.hMat q b m) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [hs1, hs2]; ring
  rw [hsum1]
  calc (1 / 2 : ℝ) * (-2 * (∑ l, C.ginv q k l * ∑ m, C.Γ q m i j * A q m l) +
        ∑ l, C.ginv q k l * (pd i (fun p => A p j l) q + pd j (fun p => A p i l) q - pd l (fun p => A p i j) q))
      = (1 / 2 : ℝ) * ∑ l, C.ginv q k l *
          (pd i (fun p => A p j l) q + pd j (fun p => A p i l) q - pd l (fun p => A p i j) q -
            2 * ∑ m, C.Γ q m i j * A q m l) := by
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
    _ = (1 / 2 : ℝ) * ∑ l, C.ginv q k l * (C.cov02 A q i j l + C.cov02 A q j i l - C.cov02 A q l i j) := by
        simp_rw [hcov_comb]
    _ = -∑ l, C.ginv q k l *
          (C.cov02 (fun p => C.Fval p • C.hMat p) q i j l +
           C.cov02 (fun p => C.Fval p • C.hMat p) q j i l -
           C.cov02 (fun p => C.Fval p • C.hMat p) q l i j) := by
        simp_rw [hA_scale]
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring

/-- Expanded Codazzi form of **Lemma 3 (Eq. (3.1))**:
`∂_t Γ^k_{ij} = -g^{kl} ((∇_i F) h_{jl} + (∇_j F) h_{il} - (∇_l F) h_{ij} + F ∇_l h_{ij})`. -/
theorem lemma_3_codazzi {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (k i j : Fin n) :
    pt (fun p => C.Γ p k i j) q =
      -∑ l : Fin n, C.ginv q k l *
        (C.cov1 C.Fval q i * C.hMat q j l + C.cov1 C.Fval q j * C.hMat q i l -
          C.cov1 C.Fval q l * C.hMat q i j + C.Fval q * C.cov02 C.hMat q l i j) := by
  have hleib : ∀ a b d, C.cov02 (fun p => C.Fval p • C.hMat p) q a b d =
      C.cov1 C.Fval q a * C.hMat q b d + C.Fval q * C.cov02 C.hMat q a b d := fun a b d => by
    unfold cov02 cov1
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [pd_mul ((C.contDiffAt_Fval hq).differentiableAt (by simp))
      ((C.contDiffAt_hMat_entry hq b d).differentiableAt (by simp))]
    have hs1 : ∑ m, C.Γ q m a b * (C.Fval q * C.hMat q m d) = C.Fval q * ∑ m, C.Γ q m a b * C.hMat q m d := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    have hs2 : ∑ m, C.Γ q m a d * (C.Fval q * C.hMat q b m) = C.Fval q * ∑ m, C.Γ q m a d * C.hMat q b m := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [hs1, hs2]; ring
  rw [C.lemma_3 hq k i j]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hleib i j l, hleib j i l, hleib l i j, C.codazzi hq i j l, C.codazzi_symm_13 hq j i l]
  ring

/-! ### Lemma 2, Items 7 & 8: Evolution of `b^{ij}` under `∂_t - □` and `∂_t (h²)_{ij}` -/

/-- Second covariant derivative of a `(2, 0)` tensor `B^{ij}`:
`∇_l ∇_k B^{ij} = ∂_l (∇_k B^{ij}) - Γ^m_{lk} ∇_m B^{ij} + Γ^i_{lm} ∇_k B^{mj} + Γ^j_{lm} ∇_k B^{im}`. -/
def cov2_20 (B : (Fin n → ℝ) × ℝ → Matrix (Fin n) (Fin n) ℝ) (q : (Fin n → ℝ) × ℝ)
    (l k i j : Fin n) : ℝ :=
  pd l (fun p => C.cov20 B p k i j) q -
    ∑ m : Fin n, C.Γ q m l k * C.cov20 B q m i j +
    ∑ m : Fin n, C.Γ q i l m * C.cov20 B q k m j +
    ∑ m : Fin n, C.Γ q j l m * C.cov20 B q k i m

/-- `□ B^{ij} = F^{kl} ∇_k ∇_l B^{ij}` for a `(2, 0)` tensor `B`. -/
def box_20 (B : (Fin n → ℝ) × ℝ → Matrix (Fin n) (Fin n) ℝ) (q : (Fin n → ℝ) × ℝ)
    (i j : Fin n) : ℝ :=
  ∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.cov2_20 B q k l i j

/-- Covariant derivative of `b^{ij} = (h⁻¹)^{ij}`:
`∇_k b^{ij} = -b^{ir} b^{js} ∇_k h_{rs}`. -/
theorem cov20_bMat {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (k i j : Fin n) :
    C.cov20 C.bMat q k i j =
      -∑ r : Fin n, ∑ s : Fin n, C.bMat q i r * C.bMat q j s * C.cov02 C.hMat q k r s := by
  have hbs : ∀ a b, C.bMat q a b = C.bMat q b a := fun a b => by
    have := congrFun (congrFun (C.bMat_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have hbh_l : C.bMat q * C.hMat q = 1 := Matrix.nonsing_inv_mul _ (C.hMat_det_isUnit hq)
  have hbh_r : C.hMat q * C.bMat q = 1 := Matrix.mul_nonsing_inv _ (C.hMat_det_isUnit hq)
  have hpd_b : pd k (fun p => C.bMat p i j) q =
      -∑ r : Fin n, ∑ s : Fin n, C.bMat q i r * C.bMat q s j * pd k (fun p => C.hMat p r s) q := by
    conv_lhs => unfold bMat
    rw [pd_eq_pdir, pdir_matrix_inv ((C.contDiffAt_hMat hq).differentiableAt (by simp))
      (C.hMat_det_isUnit hq) i j]
    rfl
  have hpd_h : ∀ r s, pd k (fun p => C.hMat p r s) q =
      C.cov02 C.hMat q k r s + (∑ m, C.Γ q m k r * C.hMat q m s) +
        ∑ m, C.Γ q m k s * C.hMat q r m := fun r s => by unfold cov02; ring
  have h1 : ∑ r : Fin n, ∑ s : Fin n, C.bMat q i r * C.bMat q s j *
      ∑ m : Fin n, C.Γ q m k r * C.hMat q m s = ∑ m : Fin n, C.Γ q j k m * C.bMat q i m := by
    calc ∑ r, ∑ s, C.bMat q i r * C.bMat q s j * ∑ m, C.Γ q m k r * C.hMat q m s
        = ∑ r, ∑ m, C.bMat q i r * C.Γ q m k r * ∑ s, C.hMat q m s * C.bMat q s j := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ r, ∑ m, C.bMat q i r * C.Γ q m k r * (C.hMat q * C.bMat q) m j := by simp only [Matrix.mul_apply]
      _ = ∑ r, C.bMat q i r * C.Γ q j k r := by
          rw [hbh_r]; refine Finset.sum_congr rfl fun r _ => ?_
          simp [Matrix.one_apply]
      _ = ∑ m, C.Γ q j k m * C.bMat q i m := Finset.sum_congr rfl fun m _ => by ring
  have h2 : ∑ r : Fin n, ∑ s : Fin n, C.bMat q i r * C.bMat q s j *
      ∑ m : Fin n, C.Γ q m k s * C.hMat q r m = ∑ m : Fin n, C.Γ q i k m * C.bMat q m j := by
    calc ∑ r, ∑ s, C.bMat q i r * C.bMat q s j * ∑ m, C.Γ q m k s * C.hMat q r m
        = ∑ s, ∑ m, C.bMat q s j * C.Γ q m k s * ∑ r, C.bMat q i r * C.hMat q r m := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ s, ∑ m, C.bMat q s j * C.Γ q m k s * (C.bMat q * C.hMat q) i m := by simp only [Matrix.mul_apply]
      _ = ∑ s, C.bMat q s j * C.Γ q i k s := by
          rw [hbh_l]; refine Finset.sum_congr rfl fun s _ => ?_
          simp [Matrix.one_apply]
      _ = ∑ m, C.Γ q i k m * C.bMat q m j := Finset.sum_congr rfl fun m _ => by ring
  have h3 : ∑ r : Fin n, ∑ s : Fin n, C.bMat q i r * C.bMat q s j * C.cov02 C.hMat q k r s =
      ∑ r : Fin n, ∑ s : Fin n, C.bMat q i r * C.bMat q j s * C.cov02 C.hMat q k r s :=
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by rw [hbs s j]
  unfold cov20
  rw [hpd_b]
  simp only [hpd_h, mul_add, Finset.sum_add_distrib]
  rw [h1, h2, h3]; ring

/-- Second covariant derivative of `b^{ij}`:
`∇_l ∇_k b^{ij} = -b^{ir} b^{js} ∇_l ∇_k h_{rs} + b^{ia} b^{rd} b^{js} ∇_l h_{ad} ∇_k h_{rs} + b^{ir} b^{ja} b^{sd} ∇_l h_{ad} ∇_k h_{rs}`. -/
theorem cov2_20_bMat {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (l k i j : Fin n) :
    C.cov2_20 C.bMat q l k i j =
      -(∑ r : Fin n, ∑ s : Fin n, C.bMat q i r * C.bMat q j s * C.cov2_02 C.hMat q l k r s) +
      (∑ r : Fin n, ∑ s : Fin n, ∑ a : Fin n, ∑ d : Fin n,
        C.bMat q i a * C.bMat q r d * C.bMat q j s * C.cov02 C.hMat q l a d * C.cov02 C.hMat q k r s) +
      (∑ r : Fin n, ∑ s : Fin n, ∑ a : Fin n, ∑ d : Fin n,
        C.bMat q i r * C.bMat q j a * C.bMat q s d * C.cov02 C.hMat q l a d * C.cov02 C.hMat q k r s) := by
  have hcovh_sm : ∀ a b d, ContDiffAt ℝ ∞ (fun p => C.cov02 C.hMat p a b d) q := fun a b d => by
    unfold cov02
    exact ((contDiffAt_pd (C.contDiffAt_hMat_entry hq b d)).sub
      (ContDiffAt.sum fun m _ => (C.contDiffAt_Γ hq m a b).mul (C.contDiffAt_hMat_entry hq m d))).sub
      (ContDiffAt.sum fun m _ => (C.contDiffAt_Γ hq m a d).mul (C.contDiffAt_hMat_entry hq b m))
  have hev : (fun p => C.cov20 C.bMat p k i j) =ᶠ[𝓝 q]
      fun p => -∑ r : Fin n, ∑ s : Fin n, C.bMat p i r * C.bMat p j s * C.cov02 C.hMat p k r s := by
    filter_upwards [C.isOpen_Ω.mem_nhds hq] with p hp; exact C.cov20_bMat hp k i j
  have hterm_sm : ∀ r s, ContDiffAt ℝ ∞
      (fun p => C.bMat p i r * C.bMat p j s * C.cov02 C.hMat p k r s) q := fun r s =>
    ((C.contDiffAt_bMat_entry hq i r).mul (C.contDiffAt_bMat_entry hq j s)).mul (hcovh_sm k r s)
  have hpd_cov : pd l (fun p => C.cov20 C.bMat p k i j) q =
      -∑ r : Fin n, ∑ s : Fin n,
        (pd l (fun p => C.bMat p i r) q * C.bMat q j s * C.cov02 C.hMat q k r s +
         C.bMat q i r * pd l (fun p => C.bMat p j s) q * C.cov02 C.hMat q k r s +
         C.bMat q i r * C.bMat q j s * pd l (fun p => C.cov02 C.hMat p k r s) q) := by
    rw [pd_congr hev, pd_neg (DifferentiableAt.fun_sum fun r _ =>
      DifferentiableAt.fun_sum fun s _ => (hterm_sm r s).differentiableAt (by simp)),
      pd_sum _ fun r _ => DifferentiableAt.fun_sum fun s _ => (hterm_sm r s).differentiableAt (by simp)]
    congr 1; refine Finset.sum_congr rfl fun r _ => ?_
    rw [pd_sum _ fun s _ => (hterm_sm r s).differentiableAt (by simp)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [pd_mul (((C.contDiffAt_bMat_entry hq i r).mul (C.contDiffAt_bMat_entry hq j s)).differentiableAt (by simp))
        ((hcovh_sm k r s).differentiableAt (by simp)),
      pd_mul ((C.contDiffAt_bMat_entry hq i r).differentiableAt (by simp))
        ((C.contDiffAt_bMat_entry hq j s).differentiableAt (by simp))]
    ring
  have hpd_b_eq : ∀ u v, pd l (fun p => C.bMat p u v) q =
      C.cov20 C.bMat q l u v - (∑ m, C.Γ q u l m * C.bMat q m v) -
        ∑ m, C.Γ q v l m * C.bMat q u m := fun u v => by unfold cov20; ring
  have hpd_ch_eq : ∀ r s, pd l (fun p => C.cov02 C.hMat p k r s) q =
      C.cov2_02 C.hMat q l k r s + (∑ m, C.Γ q m l k * C.cov02 C.hMat q m r s) +
        (∑ m, C.Γ q m l r * C.cov02 C.hMat q k m s) +
        ∑ m, C.Γ q m l s * C.cov02 C.hMat q k r m := fun r s => by unfold cov2_02; ring
  -- Cancellation of all Christoffel sums:
  have hc_r : ∑ r, ∑ s, (∑ m, C.Γ q r l m * C.bMat q i m) * C.bMat q j s * C.cov02 C.hMat q k r s =
      ∑ r, ∑ s, C.bMat q i r * C.bMat q j s * ∑ m, C.Γ q m l r * C.cov02 C.hMat q k m s := by
    calc ∑ r, ∑ s, (∑ m, C.Γ q r l m * C.bMat q i m) * C.bMat q j s * C.cov02 C.hMat q k r s
        = ∑ r, ∑ s, ∑ m, C.Γ q r l m * C.bMat q i m * C.bMat q j s * C.cov02 C.hMat q k r s :=
          Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
            rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ m, ∑ s, ∑ r, C.bMat q i m * C.bMat q j s * (C.Γ q r l m * C.cov02 C.hMat q k r s) := by
          calc ∑ r, ∑ s, ∑ m, _ = ∑ r, ∑ m, ∑ s, _ := Finset.sum_congr rfl fun r _ => Finset.sum_comm
            _ = ∑ m, ∑ r, ∑ s, _ := Finset.sum_comm
            _ = ∑ m, ∑ s, ∑ r, _ := Finset.sum_congr rfl fun m _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun s _ =>
                Finset.sum_congr rfl fun r _ => by ring
      _ = _ := Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
  have hc_s : ∑ r, ∑ s, C.bMat q i r * (∑ m, C.Γ q s l m * C.bMat q j m) * C.cov02 C.hMat q k r s =
      ∑ r, ∑ s, C.bMat q i r * C.bMat q j s * ∑ m, C.Γ q m l s * C.cov02 C.hMat q k r m := by
    calc ∑ r, ∑ s, C.bMat q i r * (∑ m, C.Γ q s l m * C.bMat q j m) * C.cov02 C.hMat q k r s
        = ∑ r, ∑ s, ∑ m, C.bMat q i r * (C.Γ q s l m * C.bMat q j m) * C.cov02 C.hMat q k r s :=
          Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
            rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ r, ∑ m, ∑ s, C.bMat q i r * C.bMat q j m * (C.Γ q s l m * C.cov02 C.hMat q k r s) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun s _ => by ring
      _ = _ := Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
  have hc_i : ∑ m, C.Γ q i l m * C.cov20 C.bMat q k m j =
      -∑ r, ∑ s, (∑ m, C.Γ q i l m * C.bMat q m r) * C.bMat q j s * C.cov02 C.hMat q k r s := by
    simp_rw [C.cov20_bMat hq k _ j, mul_neg, Finset.sum_neg_distrib]
    congr 1
    calc ∑ m, C.Γ q i l m * ∑ r, ∑ s, C.bMat q m r * C.bMat q j s * C.cov02 C.hMat q k r s
        = ∑ m, ∑ r, ∑ s, C.Γ q i l m * (C.bMat q m r * C.bMat q j s * C.cov02 C.hMat q k r s) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
      _ = ∑ r, ∑ s, ∑ m, C.Γ q i l m * C.bMat q m r * C.bMat q j s * C.cov02 C.hMat q k r s := by
          calc ∑ m, ∑ r, ∑ s, _ = ∑ r, ∑ m, ∑ s, _ := Finset.sum_comm
            _ = ∑ r, ∑ s, ∑ m, _ := Finset.sum_congr rfl fun r _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
                Finset.sum_congr rfl fun m _ => by ring
      _ = _ := Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
          rw [Finset.sum_mul, Finset.sum_mul]
  have hc_j : ∑ m, C.Γ q j l m * C.cov20 C.bMat q k i m =
      -∑ r, ∑ s, C.bMat q i r * (∑ m, C.Γ q j l m * C.bMat q m s) * C.cov02 C.hMat q k r s := by
    simp_rw [C.cov20_bMat hq k i _, mul_neg, Finset.sum_neg_distrib]
    congr 1
    calc ∑ m, C.Γ q j l m * ∑ r, ∑ s, C.bMat q i r * C.bMat q m s * C.cov02 C.hMat q k r s
        = ∑ m, ∑ r, ∑ s, C.Γ q j l m * (C.bMat q i r * C.bMat q m s * C.cov02 C.hMat q k r s) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
      _ = ∑ r, ∑ s, ∑ m, C.bMat q i r * (C.Γ q j l m * C.bMat q m s) * C.cov02 C.hMat q k r s := by
          calc ∑ m, ∑ r, ∑ s, _ = ∑ r, ∑ m, ∑ s, _ := Finset.sum_comm
            _ = ∑ r, ∑ s, ∑ m, _ := Finset.sum_congr rfl fun r _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
                Finset.sum_congr rfl fun m _ => by ring
      _ = _ := Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
          rw [Finset.mul_sum, Finset.sum_mul]
  have hc_k : ∑ m, C.Γ q m l k * C.cov20 C.bMat q m i j =
      -∑ r, ∑ s, C.bMat q i r * C.bMat q j s * ∑ m, C.Γ q m l k * C.cov02 C.hMat q m r s := by
    simp_rw [C.cov20_bMat hq _ i j, mul_neg, Finset.sum_neg_distrib]
    congr 1
    calc ∑ m, C.Γ q m l k * ∑ r, ∑ s, C.bMat q i r * C.bMat q j s * C.cov02 C.hMat q m r s
        = ∑ m, ∑ r, ∑ s, C.Γ q m l k * (C.bMat q i r * C.bMat q j s * C.cov02 C.hMat q m r s) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
      _ = ∑ r, ∑ s, ∑ m, C.bMat q i r * C.bMat q j s * (C.Γ q m l k * C.cov02 C.hMat q m r s) := by
          calc ∑ m, ∑ r, ∑ s, _ = ∑ r, ∑ m, ∑ s, _ := Finset.sum_comm
            _ = ∑ r, ∑ s, ∑ m, _ := Finset.sum_congr rfl fun r _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
                Finset.sum_congr rfl fun m _ => by ring
      _ = _ := Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
  have hq1 : -(∑ r, ∑ s, C.cov20 C.bMat q l i r * C.bMat q j s * C.cov02 C.hMat q k r s) =
      ∑ r, ∑ s, ∑ a, ∑ d,
        C.bMat q i a * C.bMat q r d * C.bMat q j s * C.cov02 C.hMat q l a d * C.cov02 C.hMat q k r s := by
    simp_rw [C.cov20_bMat hq l i _, neg_mul, Finset.sum_neg_distrib, neg_neg]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => by ring
  have hq2 : -(∑ r, ∑ s, C.bMat q i r * C.cov20 C.bMat q l j s * C.cov02 C.hMat q k r s) =
      ∑ r, ∑ s, ∑ a, ∑ d,
        C.bMat q i r * C.bMat q j a * C.bMat q s d * C.cov02 C.hMat q l a d * C.cov02 C.hMat q k r s := by
    simp_rw [C.cov20_bMat hq l j _, mul_neg, neg_mul, Finset.sum_neg_distrib, neg_neg]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => by ring
  unfold cov2_20
  rw [hpd_cov, hc_i, hc_j, hc_k]
  simp only [hpd_b_eq, hpd_ch_eq, sub_mul, mul_sub, mul_add,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hc_r, hc_s]
  linarith [hq1, hq2]

/-- **Lemma 2, item 7** (§3, p. 1055):
`(∂_t - □) b^{ij} = -F^{rs}(h²)_{rs} b^{ij} + (F^{kl} h_{kl} + F) g^{ij} - (2 b^{lq} F^{kp} + F^{kl,pq}) b^{ir} b^{js} ∇_r h_{kl} ∇_s h_{pq} - c ((F + F^{kl} h_{kl}) (b g b)^{ij} - tr(Ḟ) b^{ij})`. -/
theorem lemma_2_7 {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j : Fin n) :
    pt (fun p => C.bMat p i j) q - C.box_20 C.bMat q i j =
      -(∑ r : Fin n, ∑ s : Fin n, C.Fup_c q r s * C.h2Mat q r s) * C.bMat q i j +
      ((∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.hMat q k l) + C.Fval q) * C.ginv q i j -
      (∑ k : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ m : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        (2 * C.bMat q l m * C.Fup_c q k p + C.Fhess_c q k l p m) *
          C.bMat q i r * C.bMat q j s * C.cov02 C.hMat q r k l * C.cov02 C.hMat q s p m) -
      c * ((C.Fval q + ∑ k : Fin n, ∑ l : Fin n, C.Fup_c q k l * C.hMat q k l) *
            (C.bMat q * C.gMat q * C.bMat q) i j -
           C.trF q * C.bMat q i j) := by
  have hbs : ∀ a b, C.bMat q a b = C.bMat q b a := fun a b => by
    have := congrFun (congrFun (C.bMat_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have hFs : ∀ a b, C.Fup_c q a b = C.Fup_c q b a := fun a b => by
    have := congrFun (congrFun (C.Fup_c_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have hbh_l : C.bMat q * C.hMat q = 1 := Matrix.nonsing_inv_mul _ (C.hMat_det_isUnit hq)
  have hbh_r : C.hMat q * C.bMat q = 1 := Matrix.mul_nonsing_inv _ (C.hMat_det_isUnit hq)
  -- Express `∂_t b^{ij} = -∑ r s, b^{ir} b^{js} ∂_t h_{rs}`:
  have hpt_b : pt (fun p => C.bMat p i j) q =
      -∑ r : Fin n, ∑ s : Fin n, C.bMat q i r * C.bMat q j s * pt (fun p => C.hMat p r s) q := by
    conv_lhs => unfold bMat
    rw [pt_eq_pdir, pdir_matrix_inv ((C.contDiffAt_hMat hq).differentiableAt (by simp))
      (C.hMat_det_isUnit hq) i j]
    congr 1; refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    change C.bMat q i r * C.bMat q s j * pt (fun p => C.hMat p r s) q = _
    rw [hbs s j]
  -- Express `□ b^{ij} = -(∑ r s, b^{ir} b^{js} □ h_{rs}) + 2 * Q`:
  let Q : ℝ := ∑ k : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ m : Fin n, ∑ r : Fin n, ∑ s : Fin n,
      C.bMat q l m * C.Fup_c q k p * C.bMat q i r * C.bMat q j s *
        C.cov02 C.hMat q r k l * C.cov02 C.hMat q s p m
  have hquad_1 : ∑ u : Fin n, ∑ v : Fin n, C.Fup_c q u v *
      ∑ r : Fin n, ∑ s : Fin n, ∑ a : Fin n, ∑ d : Fin n,
        C.bMat q i a * C.bMat q r d * C.bMat q j s * C.cov02 C.hMat q u a d * C.cov02 C.hMat q v r s = Q := by
    dsimp only [Q]
    simp_rw [Finset.mul_sum]
    -- Reorder `(u, v, r, s, a, d)` to `(k=u, l=d, p=v, m=r, r'=a, s'=s)`:
    calc ∑ u, ∑ v, ∑ r, ∑ s, ∑ a, ∑ d,
            C.Fup_c q u v * (C.bMat q i a * C.bMat q r d * C.bMat q j s * C.cov02 C.hMat q u a d * C.cov02 C.hMat q v r s)
        = ∑ u, ∑ d, ∑ v, ∑ r, ∑ a, ∑ s,
            C.bMat q d r * C.Fup_c q u v * C.bMat q i a * C.bMat q j s * C.cov02 C.hMat q a u d * C.cov02 C.hMat q s v r := by
          refine Finset.sum_congr rfl fun u _ => ?_
          -- Move `d` outward across `(v, r, s, a)` and `s` inward past `a`:
          calc ∑ v, ∑ r, ∑ s, ∑ a, ∑ d, _
              = ∑ v, ∑ r, ∑ s, ∑ d, ∑ a, _ :=
                Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun r _ =>
                  Finset.sum_congr rfl fun s _ => Finset.sum_comm
            _ = ∑ v, ∑ r, ∑ d, ∑ s, ∑ a, _ :=
                Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun r _ => Finset.sum_comm
            _ = ∑ v, ∑ d, ∑ r, ∑ s, ∑ a, _ :=
                Finset.sum_congr rfl fun v _ => Finset.sum_comm
            _ = ∑ d, ∑ v, ∑ r, ∑ s, ∑ a, _ := Finset.sum_comm
            _ = ∑ d, ∑ v, ∑ r, ∑ a, ∑ s, _ :=
                Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun v _ =>
                  Finset.sum_congr rfl fun r _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun v _ =>
                Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ =>
                  Finset.sum_congr rfl fun s _ => by
                    rw [hbs r d, C.codazzi hq u a d, C.codazzi_symm_13 hq v r s,
                      C.cov02_hMat_symm_23 hq s r v]; ring
      _ = _ := rfl
  have hquad_2 : ∑ u : Fin n, ∑ v : Fin n, C.Fup_c q u v *
      ∑ r : Fin n, ∑ s : Fin n, ∑ a : Fin n, ∑ d : Fin n,
        C.bMat q i r * C.bMat q j a * C.bMat q s d * C.cov02 C.hMat q u a d * C.cov02 C.hMat q v r s = Q := by
    dsimp only [Q]
    simp_rw [Finset.mul_sum]
    -- Reorder `(u, v, r, s, a, d)` to `(k=v, l=s, p=u, m=d, r'=r, s'=a)`:
    calc ∑ u, ∑ v, ∑ r, ∑ s, ∑ a, ∑ d,
            C.Fup_c q u v * (C.bMat q i r * C.bMat q j a * C.bMat q s d * C.cov02 C.hMat q u a d * C.cov02 C.hMat q v r s)
        = ∑ v, ∑ s, ∑ u, ∑ d, ∑ r, ∑ a,
            C.bMat q s d * C.Fup_c q v u * C.bMat q i r * C.bMat q j a * C.cov02 C.hMat q r v s * C.cov02 C.hMat q a u d := by
          calc ∑ u, ∑ v, ∑ r, ∑ s, ∑ a, ∑ d, _
              = ∑ v, ∑ u, ∑ r, ∑ s, ∑ a, ∑ d, _ := Finset.sum_comm
            _ = ∑ v, ∑ u, ∑ s, ∑ r, ∑ a, ∑ d, _ :=
                Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
            _ = ∑ v, ∑ s, ∑ u, ∑ r, ∑ a, ∑ d, _ :=
                Finset.sum_congr rfl fun v _ => Finset.sum_comm
            _ = ∑ v, ∑ s, ∑ u, ∑ r, ∑ d, ∑ a, _ :=
                Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun s _ =>
                  Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun r _ => Finset.sum_comm
            _ = ∑ v, ∑ s, ∑ u, ∑ d, ∑ r, ∑ a, _ :=
                Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun s _ =>
                  Finset.sum_congr rfl fun u _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun s _ =>
                Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun d _ =>
                  Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => by
                    rw [hFs u v, C.codazzi hq v r s, C.codazzi hq u a d]; ring
      _ = _ := rfl
  have hbox_lin : ∑ u : Fin n, ∑ v : Fin n, C.Fup_c q u v *
      (∑ r : Fin n, ∑ s : Fin n, C.bMat q i r * C.bMat q j s * C.cov2_02 C.hMat q u v r s) =
      ∑ r : Fin n, ∑ s : Fin n, C.bMat q i r * C.bMat q j s * C.box_02 C.hMat q r s := by
    unfold box_02
    simp_rw [Finset.mul_sum]
    calc ∑ u, ∑ v, ∑ r, ∑ s, C.Fup_c q u v * (C.bMat q i r * C.bMat q j s * C.cov2_02 C.hMat q u v r s)
        = ∑ u, ∑ r, ∑ v, ∑ s, _ := Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ r, ∑ u, ∑ v, ∑ s, _ := Finset.sum_comm
      _ = ∑ r, ∑ u, ∑ s, ∑ v, _ := Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ r, ∑ s, ∑ u, ∑ v, _ := Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have hbox_b : C.box_20 C.bMat q i j =
      -(∑ r : Fin n, ∑ s : Fin n, C.bMat q i r * C.bMat q j s * C.box_02 C.hMat q r s) + 2 * Q := by
    unfold box_20
    simp only [C.cov2_20_bMat hq, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [hbox_lin, hquad_1, hquad_2]; ring
  -- Combine `pt_b - box_b` and substitute `lemma_2_5`:
  have hsub : pt (fun p => C.bMat p i j) q - C.box_20 C.bMat q i j =
      -(∑ r : Fin n, ∑ s : Fin n, C.bMat q i r * C.bMat q j s *
          (pt (fun p => C.hMat p r s) q - C.box_02 C.hMat q r s)) - 2 * Q := by
    rw [hpt_b, hbox_b]
    have hd : ∑ r, ∑ s, C.bMat q i r * C.bMat q j s * (pt (fun p => C.hMat p r s) q - C.box_02 C.hMat q r s) =
        (∑ r, ∑ s, C.bMat q i r * C.bMat q j s * pt (fun p => C.hMat p r s) q) -
        (∑ r, ∑ s, C.bMat q i r * C.bMat q j s * C.box_02 C.hMat q r s) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hd]; ring
  -- Matrix contraction identities:
  have hbhb : ∑ r : Fin n, ∑ s : Fin n, C.bMat q i r * C.bMat q j s * C.hMat q r s = C.bMat q i j := by
    have hmul : C.bMat q * C.hMat q * C.bMat q = C.bMat q := by rw [hbh_l, Matrix.one_mul]
    have hij := congrFun (congrFun hmul i) j
    rw [← hij]; simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by rw [hbs s j]; ring
  have hbh2b : ∑ r : Fin n, ∑ s : Fin n, C.bMat q i r * C.bMat q j s * C.h2Mat q r s = C.ginv q i j := by
    have hmul : C.bMat q * C.h2Mat q * C.bMat q = C.ginv q := by
      unfold h2Mat
      calc C.bMat q * (C.hMat q * C.ginv q * C.hMat q) * C.bMat q
          = (C.bMat q * C.hMat q) * C.ginv q * (C.hMat q * C.bMat q) := by simp only [Matrix.mul_assoc]
        _ = C.ginv q := by rw [hbh_l, hbh_r, Matrix.one_mul, Matrix.mul_one]
    have hij := congrFun (congrFun hmul i) j
    rw [← hij]; simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by rw [hbs s j]; ring
  have hbgb : ∑ r : Fin n, ∑ s : Fin n, C.bMat q i r * C.bMat q j s * C.gMat q r s =
      (C.bMat q * C.gMat q * C.bMat q) i j := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by rw [hbs s j]; ring
  have hhess_b : ∑ r : Fin n, ∑ s : Fin n, C.bMat q i r * C.bMat q j s *
      (∑ k : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ m : Fin n,
        C.Fhess_c q k l p m * C.cov02 C.hMat q r p m * C.cov02 C.hMat q s k l) =
      ∑ k : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ m : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        C.Fhess_c q k l p m * C.bMat q i r * C.bMat q j s * C.cov02 C.hMat q r k l * C.cov02 C.hMat q s p m := by
    simp_rw [Finset.mul_sum]
    calc ∑ r, ∑ s, ∑ k, ∑ l, ∑ p, ∑ m,
            C.bMat q i r * C.bMat q j s * (C.Fhess_c q k l p m * C.cov02 C.hMat q r p m * C.cov02 C.hMat q s k l)
        = ∑ r, ∑ s, ∑ p, ∑ m, ∑ k, ∑ l,
            C.Fhess_c q p m k l * C.bMat q i r * C.bMat q j s * C.cov02 C.hMat q r p m * C.cov02 C.hMat q s k l := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          calc ∑ k, ∑ l, ∑ p, ∑ m, _
              = ∑ k, ∑ p, ∑ l, ∑ m, _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
            _ = ∑ p, ∑ k, ∑ l, ∑ m, _ := Finset.sum_comm
            _ = ∑ p, ∑ k, ∑ m, ∑ l, _ := Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
            _ = ∑ p, ∑ m, ∑ k, ∑ l, _ := Finset.sum_congr rfl fun p _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ =>
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
                  unfold Fhess_c
                  rw [FhessComp_swap C.F (C.gMat_posDef hq) (C.hMat_posDef hq)]; ring
      _ = ∑ p, ∑ m, ∑ k, ∑ l, ∑ r, ∑ s,
            C.Fhess_c q p m k l * C.bMat q i r * C.bMat q j s * C.cov02 C.hMat q r p m * C.cov02 C.hMat q s k l := by
          calc ∑ r, ∑ s, ∑ p, ∑ m, ∑ k, ∑ l, _
              = ∑ r, ∑ p, ∑ s, ∑ m, ∑ k, ∑ l, _ := Finset.sum_congr rfl fun r _ => Finset.sum_comm
            _ = ∑ p, ∑ r, ∑ s, ∑ m, ∑ k, ∑ l, _ := Finset.sum_comm
            _ = ∑ p, ∑ r, ∑ m, ∑ s, ∑ k, ∑ l, _ :=
                Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => Finset.sum_comm
            _ = ∑ p, ∑ m, ∑ r, ∑ s, ∑ k, ∑ l, _ := Finset.sum_congr rfl fun p _ => Finset.sum_comm
            _ = ∑ p, ∑ m, ∑ r, ∑ k, ∑ s, ∑ l, _ :=
                Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ =>
                  Finset.sum_congr rfl fun r _ => Finset.sum_comm
            _ = ∑ p, ∑ m, ∑ k, ∑ r, ∑ s, ∑ l, _ :=
                Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ => Finset.sum_comm
            _ = ∑ p, ∑ m, ∑ k, ∑ r, ∑ l, ∑ s, _ :=
                Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ =>
                  Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => Finset.sum_comm
            _ = ∑ p, ∑ m, ∑ k, ∑ l, ∑ r, ∑ s, _ :=
                Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ =>
                  Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = _ := rfl
  have hcombine_Q : (∑ k : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ m : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        (2 * C.bMat q l m * C.Fup_c q k p + C.Fhess_c q k l p m) *
          C.bMat q i r * C.bMat q j s * C.cov02 C.hMat q r k l * C.cov02 C.hMat q s p m) =
      2 * Q + ∑ k : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ m : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        C.Fhess_c q k l p m * C.bMat q i r * C.bMat q j s * C.cov02 C.hMat q r k l * C.cov02 C.hMat q s p m := by
    dsimp only [Q]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ =>
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  rw [hsub, hcombine_Q]
  have hsplit : ∑ r, ∑ s, C.bMat q i r * C.bMat q j s * (pt (fun p => C.hMat p r s) q - C.box_02 C.hMat q r s) =
      (∑ r, ∑ s, C.bMat q i r * C.bMat q j s *
        (∑ k, ∑ l, ∑ p, ∑ m, C.Fhess_c q k l p m * C.cov02 C.hMat q r p m * C.cov02 C.hMat q s k l)) +
      ((∑ k, ∑ l, C.Fup_c q k l * C.h2Mat q k l) - c * C.trF q) *
        (∑ r, ∑ s, C.bMat q i r * C.bMat q j s * C.hMat q r s) -
      (C.Fval q + ∑ k, ∑ l, C.Fup_c q k l * C.hMat q k l) *
        (∑ r, ∑ s, C.bMat q i r * C.bMat q j s * C.h2Mat q r s) +
      c * (C.Fval q + ∑ k, ∑ l, C.Fup_c q k l * C.hMat q k l) *
        (∑ r, ∑ s, C.bMat q i r * C.bMat q j s * C.gMat q r s) := by
    have hpt : ∀ r s, C.bMat q i r * C.bMat q j s * (pt (fun p => C.hMat p r s) q - C.box_02 C.hMat q r s) =
        C.bMat q i r * C.bMat q j s *
          (∑ k, ∑ l, ∑ p, ∑ m, C.Fhess_c q k l p m * C.cov02 C.hMat q r p m * C.cov02 C.hMat q s k l) +
        ((∑ k, ∑ l, C.Fup_c q k l * C.h2Mat q k l) - c * C.trF q) * (C.bMat q i r * C.bMat q j s * C.hMat q r s) -
        (C.Fval q + ∑ k, ∑ l, C.Fup_c q k l * C.hMat q k l) * (C.bMat q i r * C.bMat q j s * C.h2Mat q r s) +
        c * (C.Fval q + ∑ k, ∑ l, C.Fup_c q k l * C.hMat q k l) * (C.bMat q i r * C.bMat q j s * C.gMat q r s) :=
      fun r s => by rw [C.lemma_2_5 hq r s]; ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsplit, hhess_b, hbhb, hbh2b, hbgb]; ring

/-- **Lemma 2, item 8** (§3, p. 1055):
`∂_t (h²)_{ij} = h_j^k ∇²_{ik} F + h_i^k ∇²_{jk} F + 2 c F h_{ij}`. -/
theorem lemma_2_8 {q : (Fin n → ℝ) × ℝ} (hq : q ∈ C.Ω) (i j : Fin n) :
    pt (fun p => C.h2Mat p i j) q =
      (∑ k : Fin n, C.hMix q k j * C.cov2 C.Fval q i k) +
      (∑ k : Fin n, C.hMix q k i * C.cov2 C.Fval q j k) +
      2 * c * C.Fval q * C.hMat q i j := by
  have hhs : ∀ a b, C.hMat q a b = C.hMat q b a := fun a b => by
    have := congrFun (congrFun (C.hMat_symm hq) b) a; simpa [Matrix.transpose_apply] using this
  have hgi_s : ∀ a b, C.ginv q a b = C.ginv q b a := fun a b => by
    have := congrFun (congrFun (C.ginv_symm (q := q)) b) a; simpa [Matrix.transpose_apply] using this
  have hg_r : C.gMat q * C.ginv q = 1 := Matrix.mul_nonsing_inv _ (C.gMat_det_isUnit hq)
  have hg_l : C.ginv q * C.gMat q = 1 := Matrix.nonsing_inv_mul _ (C.gMat_det_isUnit hq)
  have h2_eq : (fun p => C.h2Mat p i j) =
      fun p => ∑ k : Fin n, ∑ l : Fin n, C.hMat p i k * C.ginv p k l * C.hMat p l j := by
    funext p; unfold h2Mat; simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [h2_eq, pt_sum _ fun k _ => DifferentiableAt.fun_sum fun l _ =>
    (((C.contDiffAt_hMat_entry hq i k).mul (C.contDiffAt_ginv_entry hq k l)).mul
      (C.contDiffAt_hMat_entry hq l j)).differentiableAt (by simp)]
  have hterm : ∀ k, pt (fun p => ∑ l, C.hMat p i k * C.ginv p k l * C.hMat p l j) q =
      ∑ l : Fin n, (pt (fun p => C.hMat p i k) q * C.ginv q k l * C.hMat q l j +
        C.hMat q i k * pt (fun p => C.ginv p k l) q * C.hMat q l j +
        C.hMat q i k * C.ginv q k l * pt (fun p => C.hMat p l j) q) := fun k => by
    rw [pt_sum _ fun l _ =>
      (((C.contDiffAt_hMat_entry hq i k).mul (C.contDiffAt_ginv_entry hq k l)).mul
        (C.contDiffAt_hMat_entry hq l j)).differentiableAt (by simp)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pt_mul (((C.contDiffAt_hMat_entry hq i k).mul (C.contDiffAt_ginv_entry hq k l)).differentiableAt (by simp))
        ((C.contDiffAt_hMat_entry hq l j).differentiableAt (by simp)),
      pt_mul ((C.contDiffAt_hMat_entry hq i k).differentiableAt (by simp))
        ((C.contDiffAt_ginv_entry hq k l).differentiableAt (by simp))]
    ring
  simp only [hterm, Finset.sum_add_distrib]
  -- Evaluate each of the 3 double sums:
  let h3ij : ℝ := (C.h2Mat q * C.hMix q) i j
  have hs1 : ∑ k, ∑ l, pt (fun p => C.hMat p i k) q * C.ginv q k l * C.hMat q l j =
      (∑ k, C.hMix q k j * C.cov2 C.Fval q i k) - C.Fval q * h3ij + c * C.Fval q * C.hMat q i j := by
    have hfac : ∀ k, ∑ l, pt (fun p => C.hMat p i k) q * C.ginv q k l * C.hMat q l j =
        pt (fun p => C.hMat p i k) q * C.hMix q k j := fun k => by
      unfold hMix; simp only [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hfac, C.lemma_2_3 hq]
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ha : ∑ k, C.cov2 C.Fval q i k * C.hMix q k j = ∑ k, C.hMix q k j * C.cov2 C.Fval q i k :=
      Finset.sum_congr rfl fun k _ => by ring
    have hb : ∑ k, C.Fval q * C.h2Mat q i k * C.hMix q k j = C.Fval q * h3ij := by
      dsimp only [h3ij]; simp only [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hc : ∑ k, c * C.Fval q * C.gMat q i k * C.hMix q k j = c * C.Fval q * C.hMat q i j := by
      have hmul : C.gMat q * C.hMix q = C.hMat q := by
        unfold hMix; rw [← Matrix.mul_assoc, hg_r, Matrix.one_mul]
      have hij := congrFun (congrFun hmul i) j
      rw [← hij]; simp only [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [ha, hb, hc]
  have hs2 : ∑ k, ∑ l, C.hMat q i k * pt (fun p => C.ginv p k l) q * C.hMat q l j =
      2 * C.Fval q * h3ij := by
    simp_rw [C.lemma_2_2 hq]
    have hmul : C.hMat q * (C.ginv q * C.hMat q * C.ginv q) * C.hMat q = C.h2Mat q * C.hMix q := by
      unfold h2Mat hMix; simp only [Matrix.mul_assoc]
    have hij := congrFun (congrFun hmul i) j
    dsimp only [h3ij]
    rw [← hij]
    calc ∑ k, ∑ l, C.hMat q i k * (2 * C.Fval q * (C.ginv q * C.hMat q * C.ginv q) k l) * C.hMat q l j
        = 2 * C.Fval q * ∑ l, (∑ k, C.hMat q i k * (C.ginv q * C.hMat q * C.ginv q) k l) * C.hMat q l j := by
          rw [Finset.mul_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = 2 * C.Fval q * (C.hMat q * (C.ginv q * C.hMat q * C.ginv q) * C.hMat q) i j := by
          congr 1
  have hs3 : ∑ k, ∑ l, C.hMat q i k * C.ginv q k l * pt (fun p => C.hMat p l j) q =
      (∑ l, C.hMix q l i * C.cov2 C.Fval q j l) - C.Fval q * h3ij + c * C.Fval q * C.hMat q i j := by
    rw [Finset.sum_comm]
    have hfac : ∀ l, ∑ k, C.hMat q i k * C.ginv q k l * pt (fun p => C.hMat p l j) q =
        C.hMix q l i * pt (fun p => C.hMat p l j) q := fun l => by
      unfold hMix; simp only [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by rw [hhs i k, hgi_s k l]; ring
    simp_rw [hfac, C.lemma_2_3 hq]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ha : ∑ l, C.hMix q l i * C.cov2 C.Fval q l j = ∑ l, C.hMix q l i * C.cov2 C.Fval q j l :=
      Finset.sum_congr rfl fun l _ => by rw [C.cov2_symm ((C.contDiffAt_Fval hq).of_le (by simp)) l j]
    have hb : ∑ l, C.hMix q l i * (C.Fval q * C.h2Mat q l j) = C.Fval q * h3ij := by
      have hmul : (C.h2Mat q * C.hMix q) i j = (C.hMix q)ᵀ.mulVec (fun l => C.h2Mat q l j) i := by
        -- Use symmetry of `h2Mat * hMix = h * g⁻¹ * h * g⁻¹ * h`:
        have hsym : (C.h2Mat q * C.hMix q)ᵀ = C.h2Mat q * C.hMix q := by
          unfold h2Mat hMix
          simp only [Matrix.transpose_mul, C.hMat_symm hq, C.ginv_symm (q := q), Matrix.mul_assoc]
        have hji := congrFun (congrFun hsym j) i
        simp only [Matrix.transpose_apply] at hji
        rw [hji]
        have h2s : ∀ a b, C.h2Mat q a b = C.h2Mat q b a := fun a b => by
          have := congrFun (congrFun (C.h2Mat_symm hq) b) a; simpa [Matrix.transpose_apply] using this
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun l _ => by rw [h2s j l]; ring
      dsimp only [h3ij]; rw [hmul]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    have hc : ∑ l, C.hMix q l i * (c * C.Fval q * C.gMat q l j) = c * C.Fval q * C.hMat q i j := by
      have hmul : (C.hMix q)ᵀ * C.gMat q = C.hMat q := by
        unfold hMix; rw [Matrix.transpose_mul, C.hMat_symm hq, C.ginv_symm (q := q),
          Matrix.mul_assoc, hg_l, Matrix.mul_one]
      have hij := congrFun (congrFun hmul i) j
      rw [← hij]; simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [ha, hb, hc]
  rw [hs1, hs2, hs3]; ring

end HarnackSphere.ChartFlow

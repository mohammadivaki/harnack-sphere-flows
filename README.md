# Formalization of `doi:10.4310/CAG.2018.v26.n5.a2`

> **Version formalized** · The [journal article](https://doi.org/10.4310/CAG.2018.v26.n5.a2) in *Communications in Analysis and Geometry*, Vol. 26, No. 5 (2018), pp. 1047–1077. All section, equation, and page references follow this edition.

Lean 4 (`v4.37.0`) formalization of *Harnack inequalities for evolving hypersurfaces on the sphere* by Paul Bryan, Mohammad N. Ivaki, and Julian Scheuer.

[Architecture](#architecture) · [Source Correspondence](#source-correspondence) · [Formalization Notes](#formalization-notes) · [Build and Verification](#build-and-verification)

## Source & Attribution

- **Title** · *Harnack inequalities for evolving hypersurfaces on the sphere*
- **Authors** · Paul Bryan, Mohammad N. Ivaki, and Julian Scheuer
- **Source** · *Comm. Anal. Geom.* **26** (2018), no. 5, 1047–1077 · [DOI 10.4310/CAG.2018.v26.n5.a2](https://doi.org/10.4310/CAG.2018.v26.n5.a2)
- **Adaptation** · The Lean proofs and this guide were prepared with AI assistance. The formalization follows the paper's normal-parametrization proofs (§2–§6) directly and imports only the curvature-operator and quadric-geometry foundations from [`harnack-curvature-flows`](https://github.com/mohammadivaki/harnack-curvature-flows/tree/e2ebf5a359d34fc9aade903a1a60eab513bf96a7) (zero direct or transitive imports of `HarnackFlows.Harnack.*`).
- **Formalization license** · The project specifies no separate license for the Lean code. Dependencies retain their own licenses.

## Architecture

- [**Theorem 1**](HarnackSphere/HarnackInequalities.lean#L2301) unifies the differential Harnack inequalities in space forms of constant sectional curvature $c \ge 0$ for strictly convex solutions of $\partial_t x = -F\nu$ with $F = f^p$, $0 < p \le 1$, where $f$ is strictly monotone, 1-homogeneous, and convex, together with the stronger mean-curvature-power estimates for $f = H$.
- [**Theorems 15 and 16**](HarnackSphere/HarnackInequalities.lean#L1133) establish the general convex $p$-power Harnack inequality (`theorem_15`) and the two stronger $H^p$ regimes (`theorem_16_large_p` for $\frac{1}{2} + \frac{1}{2n} \le p < 1$, and `theorem_16_small_p` for $0 < p \le \frac{1}{2} + \frac{1}{2n}$ or $p = 1$).
- [**Remark 13**](HarnackSphere/HarnackInequalities.lean#L894) recovers Andrews' Euclidean ($c = 0$) Harnack estimates for contracting ($F = f^\alpha$, $\alpha > 0$, $f$ inverse concave) and expanding ($F = -f^\alpha$, $\alpha < 0$, $f$ inverse concave) flows.
- [**Proposition 17**](HarnackSphere/PreservingConvexity.lean#L3298) proves preservation of strict convexity (with a uniform positive lower bound on the principal curvatures) for flows by $F = f^p$ ($0 < p < \infty$, $f$ strictly monotone, 1-homogeneous, convex) on $\mathbb{S}^{n+1}$, together with [polar duality on $\mathbb{S}^{n+1}$](HarnackSphere/PreservingConvexity.lean#L2757) and the curvature upper bound of [Makowski–Scheuer, Lemma 4.7](HarnackSphere/PreservingConvexity.lean#L2031) for the dual expanding flow (6.1).
- [**Concrete Witnesses**](HarnackSphere/Examples.lean) construct explicit closed-form shrinking spheres in $\mathbb{R}^{n+1}$ ($c = 0$) and shrinking/polar-dual expanding geodesic spheres under mean curvature flow in $\mathbb{S}^{n+1}$ ($c = 1$), proving non-vacuity of `SpaceFormFlow`, `SmoothSphereFlow`, and all main theorems.

[HarnackSphere.lean](HarnackSphere.lean) imports the entire project. All declarations belong to the namespace `HarnackSphere`.

## Source Correspondence

Page numbers refer to *Comm. Anal. Geom.* **26** (2018), no. 5, 1047–1077.

<details open>
<summary>Main declarations</summary>

- **Theorem 1** (p. 1048) · [`theorem_1`](HarnackSphere/HarnackInequalities.lean#L2301)
- **Lemma 2 (1)–(9)** (pp. 1054–1055) · [`ChartFlow.lemma_2_1`](HarnackSphere/BasicEvolutions.lean#L85), [`lemma_2_2`](HarnackSphere/BasicEvolutions.lean#L201), [`lemma_2_3`](HarnackSphere/BasicEvolutions.lean#L143), [`lemma_2_4`](HarnackSphere/BasicEvolutions.lean#L220), [`lemma_2_5`](HarnackSphere/BasicEvolutions.lean#L471), [`lemma_2_6`](HarnackSphere/BasicEvolutions.lean#L482), [`lemma_2_7`](HarnackSphere/BasicEvolutions.lean#L1095), [`lemma_2_8`](HarnackSphere/BasicEvolutions.lean#L1305), [`lemma_2_9`](HarnackSphere/BasicEvolutions.lean#L553)
- **Lemma 3 / Eq. (3.1)** (p. 1055) · [`ChartFlow.lemma_3`](HarnackSphere/BasicEvolutions.lean#L705)
- **Lemmas 4–8 / Eqs. (3.2)–(3.8)** (pp. 1056–1061) · [`ChartFlow.lemma_4`](HarnackSphere/Commutators.lean#L286), [`eq_3_2`](HarnackSphere/Commutators.lean#L756), [`eq_3_3`](HarnackSphere/Commutators.lean#L781), [`lemma_5`](HarnackSphere/Commutators.lean#L806), [`lemma_6`](HarnackSphere/Commutators.lean#L968), [`lemma_7`](HarnackSphere/Commutators.lean#L1247), [`lemma_8`](HarnackSphere/Commutators.lean#L2227)
- **Proposition 9 / Eqs. (4.1)–(4.3)** (pp. 1062–1064) · [`ChartFlow.proposition_9`](HarnackSphere/MainEvolutions.lean#L193)
- **Lemmas 10–11 / Eqs. (4.4)–(4.10)** (pp. 1064–1066) · [`ChartFlow.lemma_10`](HarnackSphere/MainEvolutions.lean#L444), [`ChartFlow.lemma_11`](HarnackSphere/MainEvolutions.lean#L636)
- **Proposition 12 / Eqs. (4.11)–(4.16)** (pp. 1066–1068) · [`ChartFlow.eq_4_13`](HarnackSphere/MainEvolutions.lean#L696), [`ChartFlow.proposition_12`](HarnackSphere/MainEvolutions.lean#L754)
- **Remark 13 / Eqs. (5.1)–(5.6)** (pp. 1068–1069) · [`remark_13_contracting`](HarnackSphere/HarnackInequalities.lean#L894), [`remark_13_expanding`](HarnackSphere/HarnackInequalities.lean#L1007)
- **Lemma 14 / Eq. (5.7)** (pp. 1069–1070) · [`lemma_14`](HarnackSphere/CurvatureFn.lean#L1000), [`lemma_14_sep`](HarnackSphere/HarnackInequalities.lean#L273)
- **Theorem 15 / Eqs. (5.8)–(5.13)** (pp. 1070–1071) · [`theorem_15`](HarnackSphere/HarnackInequalities.lean#L1133)
- **Theorem 16 / Eqs. (5.14)–(5.15)** (pp. 1072–1074) · [`theorem_16_large_p`](HarnackSphere/HarnackInequalities.lean#L1526), [`theorem_16_small_p`](HarnackSphere/HarnackInequalities.lean#L1962)
- **Proposition 17 / Eq. (6.1)** (p. 1074) · [`makowski_scheuer_lemma_4_7`](HarnackSphere/PreservingConvexity.lean#L2031), [`polar_duality_sphere`](HarnackSphere/PreservingConvexity.lean#L2757), [`proposition_17`](HarnackSphere/PreservingConvexity.lean#L3298)
- **Witnesses** · [`exists_euclid_shrinking_sphere_flow`](HarnackSphere/Examples.lean#L247), [`exists_sphere_mcf_and_dual_witness`](HarnackSphere/Examples.lean#L694)

</details>

<details>
<summary>§2 · Preliminaries (pp. 1050–1053)</summary>

- [CurvatureFn.lean](HarnackSphere/CurvatureFn.lean) constructs simultaneous diagonalization of $(g, h)$ ([`exists_simultaneous_diagonalization`](HarnackSphere/CurvatureFn.lean#L174)), the bilinear-form derivative formulas [(2.5)–(2.7)](HarnackSphere/CurvatureFn.lean#L427), power curvature operators [`powerOp`](HarnackSphere/CurvatureFn.lean#L1447) with [(5.5)](HarnackSphere/CurvatureFn.lean#L1471), [(5.12)](HarnackSphere/CurvatureFn.lean#L1563), [(5.13)](HarnackSphere/CurvatureFn.lean#L1166), and [(5.3)/(5.6)](HarnackSphere/CurvatureFn.lean#L1302), the inverse dual curvature function [`dualCurvFn`](HarnackSphere/CurvatureFn.lean#L1954) (proving 1-homogeneity, strict monotonicity, concavity [`dualCurv_concave`](HarnackSphere/CurvatureFn.lean#L1789), and boundary vanishing [`dualCurv_vanishes_on_boundary`](HarnackSphere/CurvatureFn.lean#L1940)), and the mean curvature function [`meanCurvFn`](HarnackSphere/CurvatureFn.lean#L2041).
- [SpaceFormFlow.lean](HarnackSphere/SpaceFormFlow.lean) defines ambient constant sectional curvature [`HasConstSectCurv`](HarnackSphere/SpaceFormFlow.lean#L580), local coordinate chart flows [`ChartFlow`](HarnackSphere/SpaceFormFlow.lean#L587), covariant derivatives and the linearized operator $\square = F^{ij}\nabla_i\nabla_j$ with product rule (2.4) ([`ChartFlow.box_mul`](HarnackSphere/SpaceFormFlow.lean#L1407)), Ricci identities (2.1)–(2.2) ([`ricci_cov`](HarnackSphere/SpaceFormFlow.lean#L1503), [`ricci_02`](HarnackSphere/SpaceFormFlow.lean#L1575)), Gauss and Codazzi equations ([`gauss_eq`](HarnackSphere/SpaceFormFlow.lean#L1769), [`codazzi`](HarnackSphere/SpaceFormFlow.lean#L1819)), and covariant derivatives of $F$ and $\operatorname{tr}(\dot F)$ in [(2.8)–(2.9)](HarnackSphere/SpaceFormFlow.lean#L1946).

</details>

<details>
<summary>§3 · Basic evolution equations (pp. 1053–1061)</summary>

- [BasicEvolutions.lean](HarnackSphere/BasicEvolutions.lean) derives all nine items of **Lemma 2** (`lemma_2_1` through `lemma_2_9`), including Simons' identity ([`simons_box_h`](HarnackSphere/BasicEvolutions.lean#L266)) for $(\partial_t - \square) h_{ij}$, the evolution of the inverse second fundamental form $b^{ij}$ ([`lemma_2_7`](HarnackSphere/BasicEvolutions.lean#L1095)), the evolution of $h_{ik}b^{kj}$ / $\operatorname{tr}(\dot F)$ ([`lemma_2_8`](HarnackSphere/BasicEvolutions.lean#L1305)), the evolution of $F$ ([`lemma_2_9`](HarnackSphere/BasicEvolutions.lean#L553)), and the Christoffel-symbol evolution **Lemma 3 / Eq. (3.1)** ([`lemma_3`](HarnackSphere/BasicEvolutions.lean#L705)).
- [Commutators.lean](HarnackSphere/Commutators.lean) introduces the symmetric tensors $\alpha_{ij}$, $\gamma_{ij}$, $\eta_{ij} = \alpha_{ij} - \gamma_{ij}$, $\beta = \partial_t F$, $\theta = b^{ij}\nabla_i F\nabla_j F$, and residual blocks $R_\beta$, $R_\theta$, and proves **Lemma 4** ([`lemma_4`](HarnackSphere/Commutators.lean#L286)), identities **(3.2)–(3.3)** ([`eq_3_2`](HarnackSphere/Commutators.lean#L756), [`eq_3_3`](HarnackSphere/Commutators.lean#L781)), **Lemma 5** ([`lemma_5`](HarnackSphere/Commutators.lean#L806)), **Lemma 6** ([`lemma_6`](HarnackSphere/Commutators.lean#L968)), **Lemma 7** ([`lemma_7`](HarnackSphere/Commutators.lean#L1247)), and **Lemma 8 / Eqs. (3.6)–(3.8)** ([`lemma_8`](HarnackSphere/Commutators.lean#L2227)).

</details>

<details>
<summary>§4 · Main evolution equations (pp. 1061–1068)</summary>

- [GlobalFlow.lean](HarnackSphere/GlobalFlow.lean) defines a global smooth strictly convex space-form flow [`SpaceFormFlow`](HarnackSphere/GlobalFlow.lean#L160) on a compact manifold $M$, proves basis independence of $F$, $H$, $\operatorname{tr}(\dot F)$, and $\theta = b^{ij}\nabla_i F\nabla_j F$, extracts a local `ChartFlow` around any point via [`SpaceFormFlow.chartFlowAt`](HarnackSphere/GlobalFlow.lean#L593), and transfers space-time interior extrema to local chart derivatives.
- [MainEvolutions.lean](HarnackSphere/MainEvolutions.lean) proves **Proposition 9 / Eqs. (4.1)–(4.3)** ([`ChartFlow.proposition_9`](HarnackSphere/MainEvolutions.lean#L193)) for $\chi_2 = t(\beta - \theta) + \delta F$, **Lemma 10 / Eqs. (4.4)–(4.8)** ([`ChartFlow.lemma_10`](HarnackSphere/MainEvolutions.lean#L444)) for $F = F(H)$, **Lemma 11 / Eqs. (4.9)–(4.10)** ([`ChartFlow.lemma_11`](HarnackSphere/MainEvolutions.lean#L636)) for $\chi_3 = \chi_2 + c t \zeta(H)$, identity **(4.13)** ([`ChartFlow.eq_4_13`](HarnackSphere/MainEvolutions.lean#L696)), and **Proposition 12 / Eqs. (4.11)–(4.16)** ([`ChartFlow.proposition_12`](HarnackSphere/MainEvolutions.lean#L754)) for $\chi_1 = t(\beta - \theta) + \delta F + c t F \operatorname{tr}(\dot F)$.

</details>

<details>
<summary>§5 · Harnack inequalities (pp. 1068–1074)</summary>

- [HarnackInequalities.lean](HarnackSphere/HarnackInequalities.lean) proves two compact-manifold parabolic maximum principles ([`strict_parabolic_pos_linear`](HarnackSphere/HarnackInequalities.lean#L71) and [`strict_parabolic_pos_first_zero`](HarnackSphere/HarnackInequalities.lean#L179)) and establishes:
  - **Remark 13** (pp. 1068–1069): Euclidean ($c = 0$) Harnack inequalities for inverse-concave contracting flows ([`remark_13_contracting`](HarnackSphere/HarnackInequalities.lean#L894)) and expanding flows ([`remark_13_expanding`](HarnackSphere/HarnackInequalities.lean#L1007)).
  - **Lemma 14** (pp. 1069–1070): quadratic form estimate [`lemma_14`](HarnackSphere/CurvatureFn.lean#L1000) and its separated-Hessian form [`lemma_14_sep`](HarnackSphere/HarnackInequalities.lean#L273).
  - **Theorem 15** (pp. 1070–1071): general $p$-power Harnack inequality [`theorem_15`](HarnackSphere/HarnackInequalities.lean#L1133) via Proposition 12, Lemma 14, and Eqs. (5.8)–(5.13).
  - **Theorem 16** (pp. 1072–1074): stronger $H^p$ Harnack inequalities [`theorem_16_large_p`](HarnackSphere/HarnackInequalities.lean#L1526) and [`theorem_16_small_p`](HarnackSphere/HarnackInequalities.lean#L1962) via Lemma 11 and the gradient estimate [`eq_5_15_grad_est`](HarnackSphere/HarnackInequalities.lean#L414).
  - **Theorem 1** (p. 1048): unified statement [`theorem_1`](HarnackSphere/HarnackInequalities.lean#L2301) combining Theorems 15 and 16.

</details>

<details>
<summary>§6 · Preserving convexity & concrete witnesses (p. 1074)</summary>

- [PreservingConvexity.lean](HarnackSphere/PreservingConvexity.lean) proves the quadric Gauss and constant-sectional-curvature identities ([`quadric_hasConstSectCurv`](HarnackSphere/PreservingConvexity.lean#L221), [`quadric_gauss`](HarnackSphere/PreservingConvexity.lean#L245), [`exists_unitSphere`](HarnackSphere/PreservingConvexity.lean#L290)), constructs the dual operator [`dualPowerOp`](HarnackSphere/PreservingConvexity.lean#L312) and proves concavity of its Hessian ([`dualPowerOp_Fhess_nonpos`](HarnackSphere/PreservingConvexity.lean#L335)), develops maximum Rayleigh quotient differentiation and test-vector / test-covector parabolic bounds ([`test_vec_field_box_02`](HarnackSphere/PreservingConvexity.lean#L1310), [`test_covec_field_box_20`](HarnackSphere/PreservingConvexity.lean#L1587)), and proves:
  - **Makowski–Scheuer [22, Lemma 4.7]**: uniform upper curvature bound [`makowski_scheuer_lemma_4_7`](HarnackSphere/PreservingConvexity.lean#L2031) for the dual expanding flow (6.1).
  - **Polar duality on $\mathbb{S}^{n+1}$**: [`polar_duality_sphere`](HarnackSphere/PreservingConvexity.lean#L2757), showing that the polar immersion $\tilde x$ satisfies $\tilde g = h g^{-1} h$, $\tilde h = h$, and Eq. (6.1) $\partial_t \tilde x = \tilde f(\tilde\kappa)^{-p}\tilde\nu$.
  - **Proposition 17**: [`proposition_17`](HarnackSphere/PreservingConvexity.lean#L3298) on a [`SmoothSphereFlow`](HarnackSphere/PreservingConvexity.lean#L2956), obtaining both strict convexity for all $t \in [0, T)$ and a uniform lower principal curvature bound $\kappa_i \ge \kappa_0 > 0$ via [`uniform_maxInvCurv_bound`](HarnackSphere/PreservingConvexity.lean#L2312).
- [Examples.lean](HarnackSphere/Examples.lean) constructs the compact unit sphere [`UnitSphere`](HarnackSphere/Examples.lean#L42), flat Euclidean metric [`euclidMetric`](HarnackSphere/Examples.lean#L132) with [`euclidMetric_hasConstSectCurv`](HarnackSphere/Examples.lean#L178), self-similar shrinking spheres in $\mathbb{R}^{n+1}$ for arbitrary $f$ and $p > 0$ ([`exists_euclid_shrinking_sphere_flow`](HarnackSphere/Examples.lean#L247)), and closed-form shrinking spherical mean curvature flow together with its exact polar-dual expanding flow in $\mathbb{S}^{n+1}$ ([`exists_sphere_mcf_and_dual_witness`](HarnackSphere/Examples.lean#L694)).

</details>

## Formalization Notes

1. **Direct normal-parametrization proofs (§2–§6).** The later paper Bryan–Ivaki–Scheuer (*J. Reine Angew. Math.* **764**, 2020) re-proves space-form Harnack inequalities via a tangential reparametrization. Here we formalize the 2018 *CAG* paper's own normal-parametrization proof route ($\partial_t x = -F\nu$, Lemmas 2–8, Propositions 9 and 12, Lemmas 10–11, Lemma 14, Theorems 15–16, and Proposition 17). [Verify.lean](Verify.lean) and [Replay.lean](Replay.lean) enforce that no `HarnackFlows.Harnack.*` module is imported directly or transitively.
2. **Convexity preservation in §6 (`proposition_17`).** The paper deduces Proposition 17 by passing to the polar dual flow (6.1) on $[0, T)$ and invoking Makowski–Scheuer [22, Lemma 4.7] for an upper bound on $\tilde\kappa_i = \kappa_i^{-1}$. Both components are formalized directly in [PreservingConvexity.lean](HarnackSphere/PreservingConvexity.lean): [`polar_duality_sphere`](HarnackSphere/PreservingConvexity.lean#L2757) derives Eq. (6.1) on $\mathbb{S}^{n+1}$ and [`makowski_scheuer_lemma_4_7`](HarnackSphere/PreservingConvexity.lean#L2031) proves the uniform curvature upper bound for the dual expanding flow. In addition, [`uniform_maxInvCurv_bound`](HarnackSphere/PreservingConvexity.lean#L2312) proves the equivalent uniform bound on $\max \kappa_i^{-1}$ directly from the evolution of $b^{ij}$ (`lemma_2_7`), yielding [`proposition_17`](HarnackSphere/PreservingConvexity.lean#L3298) cleanly for any `SmoothSphereFlow` without requiring a separate global immersion lift of the polar on open intervals.
3. **Strict inequality at positive times.** For `theorem_15` (`Q > 0`) and `theorem_16_large_p`/`theorem_16_small_p`, we state strict positivity on $(0, T)$ matching Theorem 1, Theorem 15, and Theorem 16, proved via compact-slice parabolic maximum principles (`strict_parabolic_pos_linear` and `strict_parabolic_pos_first_zero`) using the strict positivity at $t = 0$ ($\chi(y, 0) = \delta F(y, 0) > 0$) and strict negativity of the reaction term at a first zero.

## Build and Verification

With [elan](https://github.com/leanprover/elan) installed, run the following commands at the repository root:

```sh
lake exe cache get
lake build
lake env lean Verify.lean
lake env lean --run Replay.lean
```

The [toolchain](lean-toolchain) selects Lean `4.37.0`. The [manifest](lake-manifest.json) pins [`harnack_flows`](https://github.com/mohammadivaki/harnack-curvature-flows) (for `Curvature` and `Quadric` foundations only), [`PaperLib`](https://github.com/google-deepmind/formal-papers), [`TauCeti`](https://github.com/TauCetiProject/TauCeti), and [`mathlib`](https://github.com/leanprover-community/mathlib4).

[Verify.lean](Verify.lean) checks that [HarnackSphere.lean](HarnackSphere.lean) imports all 10 source modules (17,396 lines of Lean), rejects any `sorry`, `admit`, project axiom, or unsafe/partial declaration across all 1,039 declarations (including 858 theorems), verifies zero direct or transitive imports from `HarnackFlows.Harnack.*`, and guards 13 published proof routes. The only axiom dependencies are `propext`, `Classical.choice`, and `Quot.sound`.

[Replay.lean](Replay.lean) independently replays all 1,039 project declarations in Lean's kernel over the 18 direct external imports.

<details>
<summary>Inspect the theorem statements and axioms in Lean</summary>

```lean
import HarnackSphere
open HarnackSphere

#check theorem_1
#check theorem_15
#check theorem_16_large_p
#check theorem_16_small_p
#check remark_13_contracting
#check remark_13_expanding
#check lemma_14
#check ChartFlow.proposition_9
#check ChartFlow.lemma_10
#check ChartFlow.lemma_11
#check ChartFlow.proposition_12
#check makowski_scheuer_lemma_4_7
#check polar_duality_sphere
#check proposition_17
#check exists_euclid_shrinking_sphere_flow
#check exists_sphere_mcf_and_dual_witness

#print axioms theorem_1
#print axioms proposition_17
#print axioms exists_sphere_mcf_and_dual_witness
```

</details>

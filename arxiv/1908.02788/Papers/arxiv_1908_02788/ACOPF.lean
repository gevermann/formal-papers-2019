module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sogol Babaeinejadsarookolaee, Adam
   Birchfield, Richard D. Christie, Carleton Coffrin, Christopher DeMarco, Ruisheng Diao, Michael
   Ferris, Stéphane Fliscounakis, Scott Greene, Renke Huang, Cédric Josz, Roman Korab, Bernard
   Lesieutre, Jean Maeght, Terrence W. K. Mak, Daniel K. Molzahn, Thomas J. Overbye, Patrick
   Panciatici, Byungkwon Park, Jonathan Snodgrass, Ahmad Tbaileh, Pascal Van Hentenryck, Ray
   Zimmerman (Contributors to the IEEE PES PGLib-OPF Task Force), "The Power Grid Library for
   Benchmarking AC Optimal Power Flow Algorithms", arXiv:1908.02788v2 (2021-01-04; initially
   submitted 2019-08-07), https://arxiv.org/abs/1908.02788v2. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical models and properties translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.PolarLift
public import Papers.arxiv_1908_02788.Network

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# AC Optimal Power Flow Model, Second-Order Cone Relaxation, and Congested Benchmark Variants

Complete mathematical specification and structural theory of the AC Optimal Power Flow (AC-OPF)
benchmark problem (Model 1, Eqs. `(2a)`--`(2i)`), its Second-Order Cone (SOC) convex relaxation and
optimality-gap / infeasibility certificates (Section 3, Eq. `(3)`), synchronous condenser active
dispatch (Section 5.1.1), and congested Active Power Increase (API) and Small Angle Difference
(SAD) benchmark transformations (Section 6.2) from `arXiv:1908.02788`
(`main.tex`):

1. **Quadratic generation cost and complex generator bounds (Eqs. `(2a)`, `(2c)`, Section 5.1.1)**:
   `Network.genQuadCost` with convexity on `Set.univ` under `Network.HasNonnegQuadCost`, rectangular
   complex box bounds `IsComplexBoxBounded`, and synchronous condensers `Network.IsSyncCondenser`
   forcing zero active generation `Re(S^g_k) = 0`.
2. **Pi-circuit Ohm's law flows, branch losses, and global power conservation
   (Eqs. `(2e)`--`(2g)`)**:
   directed complex branch flows `Network.branchFlowFrom`, `Network.branchFlowTo`, and
   `Network.branchFlow`, exact complex, active, and reactive Pi-circuit branch loss identities,
   series resistive loss nonnegativity, and global active power conservation implying
   `∑ i, p^d_i ≤ ∑ k, Re(S^g_k)` on passive networks.
3. **Model 1 AC-OPF feasibility and reference-angle gauge reduction (Eqs. `(2b)`--`(2i)`)**:
   full nonconvex feasibility predicate `Network.IsACOPFFeasible`, achievable objective set
   `Network.acopfObjSet`, optimal values `Network.acopfOptValEReal` and `Network.acopfOptVal`, and
   unit-modulus phase-shift gauge invariance reducing any unanchored solution with `V_{ref} ≠ 0` to
   an objective-preserving feasible solution satisfying `arg(V_{ref}) = 0`.
4. **Second-Order Cone (SOC) relaxation, infeasibility certificate, and optimality gap (Section 3,
   Eq. `(3)`)**: lifted linear Ohm's law flows `Network.socFlowFrom` and `Network.socFlowTo`, conic
   feasibility `Network.IsSOCRelaxationFeasible` over `ProperCone.rotatedSecondOrderCone` and
   `ProperCone.secondOrderCone` with convexity of the relaxed feasible set, the valid relaxation
   theorem `Network.IsACOPFFeasible.isSOCRelaxationFeasible`, lower-bound theorems
   `Network.socOptValEReal_le_acopfOptValEReal` and `Network.socOptVal_le_acopfOptVal`, the
   infeasibility certificate
   `Network.not_exists_isACOPFFeasible_of_not_exists_isSOCRelaxationFeasible`,
   and the relative `optimalityGap` measure `(3)`.
5. **API and SAD congested network variants (Section 6.2)**: proportional active demand scaling
   `Network.withScaledActiveDemand` and uniform branch angle-difference tightening
   `Network.withUniformAngleBound` with monotonic optimal-cost ordering.

## Main declarations

- `Papers.arxiv_1908_02788.IsComplexBoxBounded`,
  `Papers.arxiv_1908_02788.Network.IsSyncCondenser`,
  `Papers.arxiv_1908_02788.Network.re_eq_zero_of_isSyncCondenser`
- `Papers.arxiv_1908_02788.Network.genQuadCost`,
  `Papers.arxiv_1908_02788.Network.convexOn_genQuadCost`
- `Papers.arxiv_1908_02788.Network.branchFlowFrom`,
  `Papers.arxiv_1908_02788.Network.branchFlowTo`,
  `Papers.arxiv_1908_02788.Network.branchFlow`,
  `Papers.arxiv_1908_02788.Network.branchFlowFrom_add_branchFlowTo`,
  `Papers.arxiv_1908_02788.Network.branchFlowFrom_add_branchFlowTo_re`,
  `Papers.arxiv_1908_02788.Network.branchFlowFrom_add_branchFlowTo_im`,
  `Papers.arxiv_1908_02788.Network.sum_active_nodal_balance`,
  `Papers.arxiv_1908_02788.Network.sum_pDemand_le_sum_gen_re`
- `Papers.arxiv_1908_02788.Network.IsACOPFFeasible`,
  `Papers.arxiv_1908_02788.Network.acopfObjSet`,
  `Papers.arxiv_1908_02788.Network.acopfOptValEReal`,
  `Papers.arxiv_1908_02788.Network.acopfOptVal`,
  `Papers.arxiv_1908_02788.Network.isACOPFFeasible_rotate_refBus`
- `Papers.arxiv_1908_02788.Network.socFlowFrom`,
  `Papers.arxiv_1908_02788.Network.socFlowTo`,
  `Papers.arxiv_1908_02788.Network.IsSOCRelaxationFeasible`,
  `Papers.arxiv_1908_02788.Network.convex_isSOCRelaxationFeasible`,
  `Papers.arxiv_1908_02788.Network.IsACOPFFeasible.isSOCRelaxationFeasible`,
  `Papers.arxiv_1908_02788.Network.socOptValEReal_le_acopfOptValEReal`,
  `Papers.arxiv_1908_02788.Network.socOptVal_le_acopfOptVal`,
  `Papers.arxiv_1908_02788.Network.not_exists_isACOPFFeasible_of_not_exists_isSOCRelaxationFeasible`
- `Papers.arxiv_1908_02788.optimalityGap`,
  `Papers.arxiv_1908_02788.optimalityGap_nonneg`,
  `Papers.arxiv_1908_02788.optimalityGap_eq_zero_iff`,
  `Papers.arxiv_1908_02788.optimalityGap_anti_relaxation`
- `Papers.arxiv_1908_02788.Network.withScaledActiveDemand`,
  `Papers.arxiv_1908_02788.Network.withUniformAngleBound`,
  `Papers.arxiv_1908_02788.Network.IsACOPFFeasible.mono_withUniformAngleBound`,
  `Papers.arxiv_1908_02788.Network.acopfOptValEReal_withUniformAngleBound_anti`

## Source correspondence

- Model 1 (`\label{model:acopf}`, lines 266--292):
  - Eq. `(2a)` (`\label{eq:acopf:obj}`): `Network.genQuadCost`, `Network.convexOn_genQuadCost`.
  - Eq. `(2b)` (`\label{eq:acopf:1}`): reference-angle anchor in `Network.IsACOPFFeasible` and
    phase-shift gauge reduction `Network.isACOPFFeasible_rotate_refBus`.
  - Eq. `(2c)` (`\label{eq:acopf:2}`) and Section 5.1.1 (line 660): `IsComplexBoxBounded`,
    `Network.IsSyncCondenser`, `Network.re_eq_zero_of_isSyncCondenser`.
  - Eqs. `(2d)`--`(2i)` (`\label{eq:acopf:3}`--`\label{eq:acopf:8}`): `Network.branchFlowFrom`,
    `Network.branchFlowTo`, `Network.branchFlow`, `Network.branchFlowFrom_add_branchFlowTo_re`,
    `Network.sum_active_nodal_balance`, `Network.sum_pDemand_le_sum_gen_re`,
    `Network.IsACOPFFeasible`.
- Section 3 (`\label{sec:motivation}`, lines 576--591) and Eq. `(3)` (`\label{eq:opt_gap}`):
  `Network.socFlowFrom`, `Network.socFlowTo`, `Network.IsSOCRelaxationFeasible`,
  `Network.IsACOPFFeasible.isSOCRelaxationFeasible`,
  `Network.socOptValEReal_le_acopfOptValEReal`,
  `Network.not_exists_isACOPFFeasible_of_not_exists_isSOCRelaxationFeasible`, `optimalityGap`,
  `optimalityGap_nonneg`, `optimalityGap_eq_zero_iff`, `optimalityGap_anti_relaxation`.
- Section 5.3 (line 794) and Section 6.2 (`\label{sec:congested}`, lines 1142--1288):
  `Network.withScaledActiveDemand`, `Network.withUniformAngleBound`,
  `Network.IsACOPFFeasible.mono_withUniformAngleBound`,
  `Network.acopfOptValEReal_withUniformAngleBound_anti`.
-/

@[expose] public section

namespace Papers.arxiv_1908_02788

/-! ### Complex rectangular box bounds and optimality gap formula -/

section ScalarAndComplexPrimitives

/-- Componentwise rectangular box bounds `lo ≤ z ≤ hi` on complex power variables in Eq. `(2c)`,
requiring `lo.re ≤ z.re ≤ hi.re` and `lo.im ≤ z.im ≤ hi.im`. -/
def IsComplexBoxBounded (lo hi z : ℂ) : Prop :=
  lo.re ≤ z.re ∧ z.re ≤ hi.re ∧ lo.im ≤ z.im ∧ z.im ≤ hi.im

lemma isComplexBoxBounded_def (lo hi z : ℂ) :
    IsComplexBoxBounded lo hi z ↔
      lo.re ≤ z.re ∧ z.re ≤ hi.re ∧ lo.im ≤ z.im ∧ z.im ≤ hi.im :=
  Iff.rfl

@[simp, grind =] lemma isComplexBoxBounded_iff (lo hi z : ℂ) :
    IsComplexBoxBounded lo hi z ↔
      lo.re ≤ z.re ∧ z.re ≤ hi.re ∧ lo.im ≤ z.im ∧ z.im ≤ hi.im :=
  Iff.rfl

/-- The complex rectangular box `{z : ℂ | IsComplexBoxBounded lo hi z}` is convex over `ℝ`. -/
theorem convex_isComplexBoxBounded (lo hi : ℂ) :
    Convex ℝ {z : ℂ | IsComplexBoxBounded lo hi z} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, isComplexBoxBounded_iff] at hx hy ⊢
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      lo.re = (a + b) * lo.re := by rw [hab, one_mul]
      _ ≤ a * x.re + b * y.re := by
        linarith [mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hy.1 hb]
  · calc
      a * x.re + b * y.re ≤ (a + b) * hi.re := by
        linarith [mul_le_mul_of_nonneg_left hx.2.1 ha, mul_le_mul_of_nonneg_left hy.2.1 hb]
      _ = hi.re := by rw [hab, one_mul]
  · calc
      lo.im = (a + b) * lo.im := by rw [hab, one_mul]
      _ ≤ a * x.im + 0 + (b * y.im + 0) := by
        linarith [mul_le_mul_of_nonneg_left hx.2.2.1 ha, mul_le_mul_of_nonneg_left hy.2.2.1 hb]
  · calc
      a * x.im + 0 + (b * y.im + 0) ≤ (a + b) * hi.im := by
        linarith [mul_le_mul_of_nonneg_left hx.2.2.2 ha, mul_le_mul_of_nonneg_left hy.2.2.2 hb]
      _ = hi.im := by rw [hab, one_mul]

/-- Relative optimality gap `(acHeuristic - acRelaxation) / acHeuristic` between a feasible AC-OPF
objective value and a convex relaxation bound from Eq. `(3)`. -/
noncomputable def optimalityGap (acHeuristic acRelaxation : ℝ) : ℝ :=
  (acHeuristic - acRelaxation) / acHeuristic

lemma optimalityGap_def :
    optimalityGap = fun acHeuristic acRelaxation : ℝ ↦
      (acHeuristic - acRelaxation) / acHeuristic :=
  rfl

@[simp, grind =] lemma optimalityGap_apply (acHeuristic acRelaxation : ℝ) :
    optimalityGap acHeuristic acRelaxation = (acHeuristic - acRelaxation) / acHeuristic :=
  rfl

/-- Whenever the feasible heuristic value is strictly positive and at least the relaxation bound,
the relative optimality gap is nonnegative. -/
theorem optimalityGap_nonneg {acHeuristic acRelaxation : ℝ} (hpos : 0 < acHeuristic)
    (hle : acRelaxation ≤ acHeuristic) :
    0 ≤ optimalityGap acHeuristic acRelaxation := by
  rw [optimalityGap_apply]
  exact div_nonneg (sub_nonneg.mpr hle) hpos.le

/-- For any nonzero heuristic objective value, the relative optimality gap vanishes if and only if
the heuristic and relaxation objective values coincide. -/
theorem optimalityGap_eq_zero_iff {acHeuristic acRelaxation : ℝ} (hne : acHeuristic ≠ 0) :
    optimalityGap acHeuristic acRelaxation = 0 ↔ acHeuristic = acRelaxation := by
  rw [optimalityGap_apply, div_eq_zero_iff, sub_eq_zero]
  exact or_iff_left hne

/-- For a fixed strictly positive heuristic value, tighter relaxation lower bounds `r₁ ≤ r₂`
produce smaller or equal optimality gaps. -/
theorem optimalityGap_anti_relaxation {acHeuristic r₁ r₂ : ℝ} (hpos : 0 < acHeuristic)
    (hr : r₁ ≤ r₂) :
    optimalityGap acHeuristic r₂ ≤ optimalityGap acHeuristic r₁ := by
  rw [optimalityGap_apply, optimalityGap_apply]
  exact div_le_div_of_nonneg_right (by linarith) hpos.le

end ScalarAndComplexPrimitives

namespace Network

/-! ### Synchronous condensers and quadratic generation cost `(2a)` -/

section CostAndGenerators

variable {Bus Gen Branch : Type*}

/-- Synchronous condenser predicate from Section 5.1.1: a generator `k` whose active power lower and
upper bounds are both zero (`p^{gl}_k = 0` and `p^{gu}_k = 0`). -/
def IsSyncCondenser (G : Network Bus Gen Branch) (k : Gen) : Prop :=
  G.pGenMin k = 0 ∧ G.pGenMax k = 0

lemma isSyncCondenser_def (G : Network Bus Gen Branch) (k : Gen) :
    G.IsSyncCondenser k ↔ G.pGenMin k = 0 ∧ G.pGenMax k = 0 :=
  Iff.rfl

@[simp, grind =] lemma isSyncCondenser_iff (G : Network Bus Gen Branch) (k : Gen) :
    G.IsSyncCondenser k ↔ G.pGenMin k = 0 ∧ G.pGenMax k = 0 :=
  Iff.rfl

/-- Under the complex generator box bounds `(2c)`, any synchronous condenser has zero active power
injection `Re(S^g_k) = 0`. -/
theorem re_eq_zero_of_isSyncCondenser {G : Network Bus Gen Branch} {k : Gen} {sGen : Gen → ℂ}
    (hsync : G.IsSyncCondenser k)
    (hbox : IsComplexBoxBounded (G.sGenMin k) (G.sGenMax k) (sGen k)) :
    (sGen k).re = 0 := by
  rw [isSyncCondenser_iff, pGenMin_apply, pGenMax_apply] at hsync
  rw [isComplexBoxBounded_iff] at hbox
  linarith

/-- Quadratic active power generation cost objective
`∑ k, (c_{2k} Re(S^g_k)^2 + c_{1k} Re(S^g_k) + c_{0k})` from Eq. `(2a)`. -/
noncomputable def genQuadCost (G : Network Bus Gen Branch) [Fintype Gen] (sGen : Gen → ℂ) : ℝ :=
  ∑ k : Gen, (G.c2 k * (sGen k).re ^ 2 + G.c1 k * (sGen k).re + G.c0 k)

lemma genQuadCost_def (G : Network Bus Gen Branch) [Fintype Gen] :
    G.genQuadCost =
      fun sGen : Gen → ℂ ↦
        ∑ k : Gen, (G.c2 k * (sGen k).re ^ 2 + G.c1 k * (sGen k).re + G.c0 k) :=
  rfl

@[simp, grind =] lemma genQuadCost_apply (G : Network Bus Gen Branch) [Fintype Gen]
    (sGen : Gen → ℂ) :
    G.genQuadCost sGen =
      ∑ k : Gen, (G.c2 k * (sGen k).re ^ 2 + G.c1 k * (sGen k).re + G.c0 k) :=
  rfl

/-- Under nonnegative quadratic cost coefficients (`G.HasNonnegQuadCost`), the active generation
cost `G.genQuadCost` is convex on `Set.univ`. -/
theorem convexOn_genQuadCost {G : Network Bus Gen Branch} [Fintype Gen]
    (hc2 : G.HasNonnegQuadCost) : ConvexOn ℝ Set.univ G.genQuadCost := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [smul_eq_mul, smul_eq_mul, genQuadCost_apply, genQuadCost_apply, genQuadCost_apply,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hc2k : 0 ≤ G.c2 k := hc2 k
  have hre : ((a • x + b • y) k).re = a * (x k).re + b * (y k).re := by
    simp [Complex.real_smul]
  rw [hre]
  have hb_eq : b = 1 - a := by linarith
  have hdiff :
      a * (G.c2 k * (x k).re ^ 2 + G.c1 k * (x k).re + G.c0 k) +
          b * (G.c2 k * (y k).re ^ 2 + G.c1 k * (y k).re + G.c0 k) -
        (G.c2 k * (a * (x k).re + b * (y k).re) ^ 2 +
          G.c1 k * (a * (x k).re + b * (y k).re) + G.c0 k) =
      G.c2 k * a * b * ((x k).re - (y k).re) ^ 2 := by
    rw [hb_eq]
    ring
  have hnonneg : 0 ≤ G.c2 k * a * b * ((x k).re - (y k).re) ^ 2 := by positivity
  linarith

end CostAndGenerators

/-! ### Ohm's law Pi-circuit branch flows `(2f)`--`(2g)` and branch loss identities -/

section BranchFlowsAndLosses

variable {Bus Gen Branch : Type*}

/-- Forward-end complex branch power flow `S_{lij}` from `i = fromBus l` toward `j = toBus l` in
Eq. `(2f)`. -/
noncomputable def branchFlowFrom (G : Network Bus Gen Branch) (v : Bus → ℂ) (l : Branch) : ℂ :=
  (star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)) *
      ((‖v (G.fromBus l)‖ : ℂ) ^ 2 / (‖G.branchTransformer l‖ : ℂ) ^ 2) -
    star (G.branchAdmittance l) *
      (v (G.fromBus l) * star (v (G.toBus l)) / G.branchTransformer l)

/-- Reverse-end complex branch power flow `S_{lji}` from `j = toBus l` toward `i = fromBus l` in
Eq. `(2g)`. -/
noncomputable def branchFlowTo (G : Network Bus Gen Branch) (v : Bus → ℂ) (l : Branch) : ℂ :=
  (star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)) *
      (‖v (G.toBus l)‖ : ℂ) ^ 2 -
    star (G.branchAdmittance l) *
      (star (v (G.fromBus l)) * v (G.toBus l) / star (G.branchTransformer l))

/-- Unified directed branch power flow `S_{lij}` on `(l, i, j) ∈ E ∪ E^R`, evaluating to
`branchFlowFrom` on forward orientation `(l, false)` and `branchFlowTo` on reverse orientation
`(l, true)`. -/
noncomputable def branchFlow (G : Network Bus Gen Branch) (v : Bus → ℂ) (d : Branch × Bool) : ℂ :=
  if d.2 then G.branchFlowTo v d.1 else G.branchFlowFrom v d.1

lemma branchFlowFrom_def (G : Network Bus Gen Branch) :
    G.branchFlowFrom = fun v l ↦
      (star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)) *
          ((‖v (G.fromBus l)‖ : ℂ) ^ 2 / (‖G.branchTransformer l‖ : ℂ) ^ 2) -
        star (G.branchAdmittance l) *
          (v (G.fromBus l) * star (v (G.toBus l)) / G.branchTransformer l) :=
  rfl

lemma branchFlowTo_def (G : Network Bus Gen Branch) :
    G.branchFlowTo = fun v l ↦
      (star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)) *
          (‖v (G.toBus l)‖ : ℂ) ^ 2 -
        star (G.branchAdmittance l) *
          (star (v (G.fromBus l)) * v (G.toBus l) / star (G.branchTransformer l)) :=
  rfl

lemma branchFlow_def (G : Network Bus Gen Branch) :
    G.branchFlow = fun v d ↦ if d.2 then G.branchFlowTo v d.1 else G.branchFlowFrom v d.1 :=
  rfl

@[simp, grind =] lemma branchFlowFrom_apply (G : Network Bus Gen Branch) (v : Bus → ℂ)
    (l : Branch) :
    G.branchFlowFrom v l =
      (star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)) *
          ((‖v (G.fromBus l)‖ : ℂ) ^ 2 / (‖G.branchTransformer l‖ : ℂ) ^ 2) -
        star (G.branchAdmittance l) *
          (v (G.fromBus l) * star (v (G.toBus l)) / G.branchTransformer l) :=
  rfl

@[simp, grind =] lemma branchFlowTo_apply (G : Network Bus Gen Branch) (v : Bus → ℂ)
    (l : Branch) :
    G.branchFlowTo v l =
      (star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)) *
          (‖v (G.toBus l)‖ : ℂ) ^ 2 -
        star (G.branchAdmittance l) *
          (star (v (G.fromBus l)) * v (G.toBus l) / star (G.branchTransformer l)) :=
  rfl

@[simp, grind =] lemma branchFlow_false (G : Network Bus Gen Branch) (v : Bus → ℂ) (l : Branch) :
    G.branchFlow v (l, false) = G.branchFlowFrom v l :=
  rfl

@[simp, grind =] lemma branchFlow_true (G : Network Bus Gen Branch) (v : Bus → ℂ) (l : Branch) :
    G.branchFlow v (l, true) = G.branchFlowTo v l :=
  rfl

private lemma mul_star_self_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = (‖z‖ : ℂ) ^ 2 := by
  rw [← Complex.ofReal_pow, Complex.sq_norm]
  apply Complex.ext
  · simp [Complex.normSq_apply]
  · simp; ring

private lemma ofReal_norm_sub_sq (w z : ℂ) :
    (‖w - z‖ : ℂ) ^ 2 = (‖w‖ : ℂ) ^ 2 + (‖z‖ : ℂ) ^ 2 - w * star z - star w * z := by
  rw [← mul_star_self_eq_ofReal_norm_sq (w - z), ← mul_star_self_eq_ofReal_norm_sq w,
    ← mul_star_self_eq_ofReal_norm_sq z, star_sub]
  ring

/-- **Complex Pi-circuit branch loss identity**: for nonzero transformer tap ratio `t_l ≠ 0`,
total complex power entering both ends of branch `l` decomposes into series impedance dissipation
across the transformer-referred voltage drop `V_i / T_l - V_j` and line-charging reactive injection
at the two shunt half-capacitors. -/
theorem branchFlowFrom_add_branchFlowTo (G : Network Bus Gen Branch) (v : Bus → ℂ) {l : Branch}
    (ht : G.tapRatio l ≠ 0) :
    G.branchFlowFrom v l + G.branchFlowTo v l =
      star (G.branchAdmittance l) *
          (‖v (G.fromBus l) / G.branchTransformer l - v (G.toBus l)‖ : ℂ) ^ 2 -
        Complex.I * ((G.bCharge l : ℂ) / 2) *
          ((‖v (G.fromBus l) / G.branchTransformer l‖ : ℂ) ^ 2 +
            (‖v (G.toBus l)‖ : ℂ) ^ 2) := by
  have hT : G.branchTransformer l ≠ 0 := (G.branchTransformer_ne_zero_iff l).mpr ht
  have hStarT : star (G.branchTransformer l) ≠ 0 := star_ne_zero.mpr hT
  rw [branchFlowFrom_apply, branchFlowTo_apply]
  have hnorm_div :
      (‖v (G.fromBus l)‖ : ℂ) ^ 2 / (‖G.branchTransformer l‖ : ℂ) ^ 2 =
        (‖v (G.fromBus l) / G.branchTransformer l‖ : ℂ) ^ 2 := by
    rw [← div_pow, ← Complex.ofReal_div, norm_div]
  have hcross₁ :
      v (G.fromBus l) * star (v (G.toBus l)) / G.branchTransformer l =
        (v (G.fromBus l) / G.branchTransformer l) * star (v (G.toBus l)) :=
    mul_div_right_comm _ _ _
  have hcross₂ :
      star (v (G.fromBus l)) * v (G.toBus l) / star (G.branchTransformer l) =
        star (v (G.fromBus l) / G.branchTransformer l) * v (G.toBus l) := by
    rw [star_div₀, mul_div_right_comm]
  rw [hnorm_div, hcross₁, hcross₂,
    ofReal_norm_sub_sq (v (G.fromBus l) / G.branchTransformer l) (v (G.toBus l))]
  field_simp [hT, hStarT]
  ring

/-- **Active Pi-circuit branch loss identity**: for nonzero tap ratio `t_l ≠ 0`, total active power
entering both ends of branch `l` equals the series resistive loss `g_l ‖V_i / T_l - V_j‖^2` (line
charging contributes zero active power). -/
theorem branchFlowFrom_add_branchFlowTo_re (G : Network Bus Gen Branch) (v : Bus → ℂ)
    {l : Branch} (ht : G.tapRatio l ≠ 0) :
    (G.branchFlowFrom v l + G.branchFlowTo v l).re =
      G.gBranch l * ‖v (G.fromBus l) / G.branchTransformer l - v (G.toBus l)‖ ^ 2 := by
  rw [branchFlowFrom_add_branchFlowTo G v ht]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_add, ← Complex.ofReal_div,
    ← Complex.ofReal_ofNat]
  simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, gBranch_apply,
    branchAdmittance_re]
  ring

/-- For any branch with nonzero tap ratio `t_l ≠ 0`, total active power loss across branch `l`
equals `g_l ‖V_i - T_l V_j‖^2 / t_l^2`. -/
theorem branchFlowFrom_add_branchFlowTo_re_eq_div_tapRatio_sq {G : Network Bus Gen Branch}
    (v : Bus → ℂ) {l : Branch} (ht : G.tapRatio l ≠ 0) :
    (G.branchFlowFrom v l + G.branchFlowTo v l).re =
      G.gBranch l *
        (‖v (G.fromBus l) - G.branchTransformer l * v (G.toBus l)‖ ^ 2 / G.tapRatio l ^ 2) := by
  have hT : G.branchTransformer l ≠ 0 := (G.branchTransformer_ne_zero_iff l).mpr ht
  have hsub :
      v (G.fromBus l) / G.branchTransformer l - v (G.toBus l) =
        (v (G.fromBus l) - G.branchTransformer l * v (G.toBus l)) / G.branchTransformer l := by
    rw [sub_div, mul_div_cancel_left₀ _ hT]
  rw [branchFlowFrom_add_branchFlowTo_re G v ht, hsub, norm_div, norm_branchTransformer, div_pow,
    sq_abs]

/-- **Reactive Pi-circuit branch loss identity**: for nonzero tap ratio `t_l ≠ 0`, total reactive
power entering both ends of branch `l` equals
`-b_l ‖V_i / T_l - V_j‖^2 - (b^c_l / 2) (‖V_i / T_l‖^2 + ‖V_j‖^2)`. -/
theorem branchFlowFrom_add_branchFlowTo_im (G : Network Bus Gen Branch) (v : Bus → ℂ)
    {l : Branch} (ht : G.tapRatio l ≠ 0) :
    (G.branchFlowFrom v l + G.branchFlowTo v l).im =
      -G.bBranch l * ‖v (G.fromBus l) / G.branchTransformer l - v (G.toBus l)‖ ^ 2 -
        G.bCharge l / 2 *
          (‖v (G.fromBus l) / G.branchTransformer l‖ ^ 2 + ‖v (G.toBus l)‖ ^ 2) := by
  rw [branchFlowFrom_add_branchFlowTo G v ht]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_add, ← Complex.ofReal_div,
    ← Complex.ofReal_ofNat]
  simp only [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    bBranch_apply, branchAdmittance_im]
  ring

/-- Whenever a branch has nonnegative series resistance `0 ≤ r_l` and nonzero tap ratio `t_l ≠ 0`,
its total active power loss is nonnegative. -/
theorem branchFlowFrom_add_branchFlowTo_re_nonneg {G : Network Bus Gen Branch} (v : Bus → ℂ)
    {l : Branch} (hr : 0 ≤ G.r l) (ht : G.tapRatio l ≠ 0) :
    0 ≤ (G.branchFlowFrom v l + G.branchFlowTo v l).re := by
  rw [branchFlowFrom_add_branchFlowTo_re G v ht, gBranch_apply]
  have hg : 0 ≤ G.r l / (G.r l ^ 2 + G.x l ^ 2) := div_nonneg hr (by positivity)
  positivity

/-- **Global active power conservation** under nodal power balance `(2e)`: summing net active bus
injections (generation minus demand minus bus shunt conductance dissipation) over all buses equals
the sum of total active power entering both ends of every branch. -/
theorem sum_active_nodal_balance {G : Network Bus Gen Branch} [Fintype Bus] [DecidableEq Bus]
    [Fintype Gen] [Fintype Branch] {sGen : Gen → ℂ} {v : Bus → ℂ} {sFlow : Branch × Bool → ℂ}
    (hbal : ∀ i : Bus,
      (∑ k ∈ Finset.univ.filter (fun k ↦ G.genBus k = i), sGen k) - G.sDemand i -
          G.yShunt i * (‖v i‖ : ℂ) ^ 2 =
        ∑ d ∈ Finset.univ.filter (fun d ↦ G.srcBus d = i), sFlow d) :
    ∑ i : Bus,
        ((∑ k ∈ Finset.univ.filter (fun k ↦ G.genBus k = i), (sGen k).re) -
          G.pDemand i - G.gShunt i * ‖v i‖ ^ 2) =
      ∑ l : Branch, (sFlow (l, false) + sFlow (l, true)).re := by
  have hlhs :
      ∀ i : Bus,
        (∑ k ∈ Finset.univ.filter (fun k ↦ G.genBus k = i), (sGen k).re) -
            G.pDemand i - G.gShunt i * ‖v i‖ ^ 2 =
          ∑ d ∈ Finset.univ.filter (fun d ↦ G.srcBus d = i), (sFlow d).re := by
    intro i
    have hi := congrArg Complex.re (hbal i)
    simp only [← Complex.ofReal_pow, Complex.sub_re, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← pDemand_apply,
      ← gShunt_apply] at hi
    exact hi
  simp_rw [hlhs]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Fintype.sum_bool, add_comm, Complex.add_re]

/-- On any passive network (`G.IsPassiveNetwork`) with nonzero branch transformer tap ratios
(`G.HasNonzeroTapRatio`), nodal power balance `(2e)` together with Ohm's law branch flow equations
`(2f)`--`(2g)` implies that total active power generation across all generators is at least total
active demand across all buses (`∑ i, p^d_i ≤ ∑ k, Re(S^g_k)`). -/
theorem sum_pDemand_le_sum_gen_re {G : Network Bus Gen Branch} [Fintype Bus] [DecidableEq Bus]
    [Fintype Gen] [Fintype Branch] {sGen : Gen → ℂ} {v : Bus → ℂ} {sFlow : Branch × Bool → ℂ}
    (hpass : G.IsPassiveNetwork) (htap : G.HasNonzeroTapRatio)
    (hbal : ∀ i : Bus,
      (∑ k ∈ Finset.univ.filter (fun k ↦ G.genBus k = i), sGen k) - G.sDemand i -
          G.yShunt i * (‖v i‖ : ℂ) ^ 2 =
        ∑ d ∈ Finset.univ.filter (fun d ↦ G.srcBus d = i), sFlow d)
    (hff : ∀ l : Branch, sFlow (l, false) = G.branchFlowFrom v l)
    (hft : ∀ l : Branch, sFlow (l, true) = G.branchFlowTo v l) :
    ∑ i : Bus, G.pDemand i ≤ ∑ k : Gen, (sGen k).re := by
  rcases hpass with ⟨hr, hg⟩
  have hcons := G.sum_active_nodal_balance hbal
  simp only [Finset.sum_sub_distrib] at hcons
  have hgen :
      ∑ i : Bus, ∑ k ∈ Finset.univ.filter (fun k ↦ G.genBus k = i), (sGen k).re =
        ∑ k : Gen, (sGen k).re :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  have hshunt : 0 ≤ ∑ i : Bus, G.gShunt i * ‖v i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hg i) (sq_nonneg _)
  have hloss : 0 ≤ ∑ l : Branch, (sFlow (l, false) + sFlow (l, true)).re := by
    refine Finset.sum_nonneg fun l _ ↦ ?_
    rw [hff l, hft l]
    exact G.branchFlowFrom_add_branchFlowTo_re_nonneg v (hr l) (htap l)
  linarith

end BranchFlowsAndLosses

/-! ### Model 1 AC-OPF feasibility `(2b)`--`(2i)` and reference-angle gauge reduction -/

section ACOPFModel

variable {Bus Gen Branch : Type*}

/-- Full AC-OPF feasibility predicate for Model 1, bundling constraints `(2b)`--`(2i)` on generator
complex injections `sGen`, bus complex voltages `v`, and directed branch complex flows `sFlow`. -/
def IsACOPFFeasible (G : Network Bus Gen Branch) [DecidableEq Bus] [Fintype Gen] [Fintype Branch]
    (sGen : Gen → ℂ) (v : Bus → ℂ) (sFlow : Branch × Bool → ℂ) : Prop :=
  Complex.arg (v G.refBus) = 0 ∧
    (∀ k : Gen, IsComplexBoxBounded (G.sGenMin k) (G.sGenMax k) (sGen k)) ∧
    (∀ i : Bus, G.vMin i ≤ ‖v i‖ ∧ ‖v i‖ ≤ G.vMax i) ∧
    (∀ i : Bus,
      (∑ k ∈ Finset.univ.filter (fun k ↦ G.genBus k = i), sGen k) - G.sDemand i -
          G.yShunt i * (‖v i‖ : ℂ) ^ 2 =
        ∑ d ∈ Finset.univ.filter (fun d ↦ G.srcBus d = i), sFlow d) ∧
    (∀ l : Branch, sFlow (l, false) = G.branchFlowFrom v l) ∧
    (∀ l : Branch, sFlow (l, true) = G.branchFlowTo v l) ∧
    (∀ d : Branch × Bool, ‖sFlow d‖ ≤ G.sMax d.1) ∧
    (∀ l : Branch,
      G.angleMin l ≤ Complex.arg (v (G.fromBus l) * star (v (G.toBus l))) ∧
        Complex.arg (v (G.fromBus l) * star (v (G.toBus l))) ≤ G.angleMax l)

lemma isACOPFFeasible_def (G : Network Bus Gen Branch) [DecidableEq Bus] [Fintype Gen]
    [Fintype Branch] (sGen : Gen → ℂ) (v : Bus → ℂ) (sFlow : Branch × Bool → ℂ) :
    G.IsACOPFFeasible sGen v sFlow ↔
      Complex.arg (v G.refBus) = 0 ∧
        (∀ k : Gen, IsComplexBoxBounded (G.sGenMin k) (G.sGenMax k) (sGen k)) ∧
        (∀ i : Bus, G.vMin i ≤ ‖v i‖ ∧ ‖v i‖ ≤ G.vMax i) ∧
        (∀ i : Bus,
          (∑ k ∈ Finset.univ.filter (fun k ↦ G.genBus k = i), sGen k) - G.sDemand i -
              G.yShunt i * (‖v i‖ : ℂ) ^ 2 =
            ∑ d ∈ Finset.univ.filter (fun d ↦ G.srcBus d = i), sFlow d) ∧
        (∀ l : Branch, sFlow (l, false) = G.branchFlowFrom v l) ∧
        (∀ l : Branch, sFlow (l, true) = G.branchFlowTo v l) ∧
        (∀ d : Branch × Bool, ‖sFlow d‖ ≤ G.sMax d.1) ∧
        (∀ l : Branch,
          G.angleMin l ≤ Complex.arg (v (G.fromBus l) * star (v (G.toBus l))) ∧
            Complex.arg (v (G.fromBus l) * star (v (G.toBus l))) ≤ G.angleMax l) :=
  Iff.rfl

@[simp, grind =] lemma isACOPFFeasible_iff (G : Network Bus Gen Branch) [DecidableEq Bus]
    [Fintype Gen] [Fintype Branch] (sGen : Gen → ℂ) (v : Bus → ℂ) (sFlow : Branch × Bool → ℂ) :
    G.IsACOPFFeasible sGen v sFlow ↔
      Complex.arg (v G.refBus) = 0 ∧
        (∀ k : Gen, IsComplexBoxBounded (G.sGenMin k) (G.sGenMax k) (sGen k)) ∧
        (∀ i : Bus, G.vMin i ≤ ‖v i‖ ∧ ‖v i‖ ≤ G.vMax i) ∧
        (∀ i : Bus,
          (∑ k ∈ Finset.univ.filter (fun k ↦ G.genBus k = i), sGen k) - G.sDemand i -
              G.yShunt i * (‖v i‖ : ℂ) ^ 2 =
            ∑ d ∈ Finset.univ.filter (fun d ↦ G.srcBus d = i), sFlow d) ∧
        (∀ l : Branch, sFlow (l, false) = G.branchFlowFrom v l) ∧
        (∀ l : Branch, sFlow (l, true) = G.branchFlowTo v l) ∧
        (∀ d : Branch × Bool, ‖sFlow d‖ ≤ G.sMax d.1) ∧
        (∀ l : Branch,
          G.angleMin l ≤ Complex.arg (v (G.fromBus l) * star (v (G.toBus l))) ∧
            Complex.arg (v (G.fromBus l) * star (v (G.toBus l))) ≤ G.angleMax l) :=
  Iff.rfl

/-- Any network admitting a feasible AC-OPF solution automatically has nonnegative branch thermal
limits (`G.HasNonnegThermalLimits`). -/
theorem IsACOPFFeasible.hasNonnegThermalLimits {G : Network Bus Gen Branch} [DecidableEq Bus]
    [Fintype Gen] [Fintype Branch] {sGen : Gen → ℂ} {v : Bus → ℂ} {sFlow : Branch × Bool → ℂ}
    (hfeas : G.IsACOPFFeasible sGen v sFlow) :
    G.HasNonnegThermalLimits :=
  fun l ↦ (norm_nonneg (sFlow (l, false))).trans (hfeas.2.2.2.2.2.2.1 (l, false))

/-- Set of achievable active generation cost values for feasible solutions of Model 1 (`AC-OPF`). -/
def acopfObjSet (G : Network Bus Gen Branch) [DecidableEq Bus] [Fintype Gen]
    [Fintype Branch] : Set ℝ :=
  {c : ℝ | ∃ (sGen : Gen → ℂ) (v : Bus → ℂ) (sFlow : Branch × Bool → ℂ),
    G.IsACOPFFeasible sGen v sFlow ∧ G.genQuadCost sGen = c}

lemma acopfObjSet_def (G : Network Bus Gen Branch) [DecidableEq Bus] [Fintype Gen]
    [Fintype Branch] :
    G.acopfObjSet =
      {c : ℝ | ∃ (sGen : Gen → ℂ) (v : Bus → ℂ) (sFlow : Branch × Bool → ℂ),
        G.IsACOPFFeasible sGen v sFlow ∧ G.genQuadCost sGen = c} :=
  rfl

@[simp, grind =] lemma mem_acopfObjSet_iff (G : Network Bus Gen Branch) [DecidableEq Bus]
    [Fintype Gen] [Fintype Branch] (c : ℝ) :
    c ∈ G.acopfObjSet ↔
      ∃ (sGen : Gen → ℂ) (v : Bus → ℂ) (sFlow : Branch × Bool → ℂ),
        G.IsACOPFFeasible sGen v sFlow ∧ G.genQuadCost sGen = c :=
  Iff.rfl

/-- Optimal objective value of Model 1 (`AC-OPF`) in `EReal`, equal to `⊤` when infeasible and `⊥`
when unbounded below. -/
noncomputable def acopfOptValEReal (G : Network Bus Gen Branch) [DecidableEq Bus] [Fintype Gen]
    [Fintype Branch] : EReal :=
  sInf (Real.toEReal '' G.acopfObjSet)

lemma acopfOptValEReal_def (G : Network Bus Gen Branch) [DecidableEq Bus] [Fintype Gen]
    [Fintype Branch] :
    G.acopfOptValEReal = sInf (Real.toEReal '' G.acopfObjSet) :=
  rfl

/-- Real-valued optimal objective value `sInf G.acopfObjSet` of Model 1 (`AC-OPF`), meaningful when
`G.acopfObjSet` is nonempty and bounded below (`BddBelow G.acopfObjSet`). -/
noncomputable def acopfOptVal (G : Network Bus Gen Branch) [DecidableEq Bus] [Fintype Gen]
    [Fintype Branch] : ℝ :=
  sInf G.acopfObjSet

lemma acopfOptVal_def (G : Network Bus Gen Branch) [DecidableEq Bus] [Fintype Gen]
    [Fintype Branch] :
    G.acopfOptVal = sInf G.acopfObjSet :=
  rfl

/-- Every feasible AC-OPF solution upper-bounds `G.acopfOptValEReal`. -/
theorem acopfOptValEReal_le_of_isACOPFFeasible {G : Network Bus Gen Branch} [DecidableEq Bus]
    [Fintype Gen] [Fintype Branch] {sGen : Gen → ℂ} {v : Bus → ℂ} {sFlow : Branch × Bool → ℂ}
    (hfeas : G.IsACOPFFeasible sGen v sFlow) :
    G.acopfOptValEReal ≤ (G.genQuadCost sGen : EReal) :=
  sInf_le ⟨G.genQuadCost sGen, ⟨sGen, v, sFlow, hfeas, rfl⟩, rfl⟩

/-- When `G.acopfObjSet` is bounded below, every feasible AC-OPF solution upper-bounds
`G.acopfOptVal`. -/
theorem acopfOptVal_le_of_isACOPFFeasible {G : Network Bus Gen Branch} [DecidableEq Bus]
    [Fintype Gen] [Fintype Branch] {sGen : Gen → ℂ} {v : Bus → ℂ} {sFlow : Branch × Bool → ℂ}
    (hbdd : BddBelow G.acopfObjSet) (hfeas : G.IsACOPFFeasible sGen v sFlow) :
    G.acopfOptVal ≤ G.genQuadCost sGen :=
  csInf_le hbdd ⟨sGen, v, sFlow, hfeas, rfl⟩

/-- `G.acopfOptValEReal = ⊤` if and only if Model 1 has no feasible AC-OPF solution. -/
theorem acopfOptValEReal_eq_top_iff (G : Network Bus Gen Branch) [DecidableEq Bus] [Fintype Gen]
    [Fintype Branch] :
    G.acopfOptValEReal = ⊤ ↔
      ¬ ∃ (sGen : Gen → ℂ) (v : Bus → ℂ) (sFlow : Branch × Bool → ℂ),
        G.IsACOPFFeasible sGen v sFlow := by
  rw [acopfOptValEReal_def, sInf_eq_top]
  constructor
  · rintro h ⟨sGen, v, sFlow, hfeas⟩
    exact EReal.coe_ne_top _ (h _ ⟨G.genQuadCost sGen, ⟨sGen, v, sFlow, hfeas, rfl⟩, rfl⟩)
  · rintro h _ ⟨c, ⟨sGen, v, sFlow, hfeas, rfl⟩, rfl⟩
    exact False.elim (h ⟨sGen, v, sFlow, hfeas⟩)

private lemma mul_unit_star_mul_unit {u : ℂ} (hu : ‖u‖ = 1) (z w : ℂ) :
    (u * z) * star (u * w) = z * star w := by
  have huu : u * star u = 1 := by
    rw [mul_star_self_eq_ofReal_norm_sq, hu, Complex.ofReal_one, one_pow]
  calc
    (u * z) * star (u * w) = (u * star u) * (z * star w) := by rw [star_mul]; ring
    _ = z * star w := by rw [huu, one_mul]

private lemma star_mul_unit_mul_unit {u : ℂ} (hu : ‖u‖ = 1) (z w : ℂ) :
    star (u * z) * (u * w) = star z * w := by
  have huu : u * star u = 1 := by
    rw [mul_star_self_eq_ofReal_norm_sq, hu, Complex.ofReal_one, one_pow]
  calc
    star (u * z) * (u * w) = (u * star u) * (star z * w) := by rw [star_mul]; ring
    _ = star z * w := by rw [huu, one_mul]

/-- Rotating all bus voltages by any unit-modulus complex phase factor `‖u‖ = 1` leaves forward
branch power flows `branchFlowFrom` invariant. -/
theorem branchFlowFrom_mul_unit {G : Network Bus Gen Branch} {u : ℂ} (hu : ‖u‖ = 1) (v : Bus → ℂ)
    (l : Branch) :
    G.branchFlowFrom (fun i ↦ u * v i) l = G.branchFlowFrom v l := by
  simp only [branchFlowFrom_apply, norm_mul, hu, one_mul, mul_unit_star_mul_unit hu]

/-- Rotating all bus voltages by any unit-modulus complex phase factor `‖u‖ = 1` leaves reverse
branch power flows `branchFlowTo` invariant. -/
theorem branchFlowTo_mul_unit {G : Network Bus Gen Branch} {u : ℂ} (hu : ‖u‖ = 1) (v : Bus → ℂ)
    (l : Branch) :
    G.branchFlowTo (fun i ↦ u * v i) l = G.branchFlowTo v l := by
  simp only [branchFlowTo_apply, norm_mul, hu, one_mul, star_mul_unit_mul_unit hu]

/-- **Reference-angle phase-shift gauge reduction**: given any `(sGen, v, sFlow)` satisfying the
gauge-invariant AC power flow constraints `(2c)`--`(2i)` with `v G.refBus ≠ 0`, rotating all bus
voltages by `u = star (v G.refBus) / ‖v G.refBus‖` (`‖u‖ = 1`) preserves `‖v i‖`,
`v i * star (v j)`, `branchFlowFrom`, `branchFlowTo`, `sGen`, `sFlow`, and `(2c)`--`(2i)` while
anchoring `Complex.arg (v' G.refBus) = 0` (`(2b)`). -/
theorem isACOPFFeasible_rotate_refBus {G : Network Bus Gen Branch} [DecidableEq Bus] [Fintype Gen]
    [Fintype Branch] {sGen : Gen → ℂ} {v : Bus → ℂ} {sFlow : Branch × Bool → ℂ}
    (href_ne : v G.refBus ≠ 0)
    (hgen : ∀ k : Gen, IsComplexBoxBounded (G.sGenMin k) (G.sGenMax k) (sGen k))
    (hv : ∀ i : Bus, G.vMin i ≤ ‖v i‖ ∧ ‖v i‖ ≤ G.vMax i)
    (hbal : ∀ i : Bus,
      (∑ k ∈ Finset.univ.filter (fun k ↦ G.genBus k = i), sGen k) - G.sDemand i -
          G.yShunt i * (‖v i‖ : ℂ) ^ 2 =
        ∑ d ∈ Finset.univ.filter (fun d ↦ G.srcBus d = i), sFlow d)
    (hff : ∀ l : Branch, sFlow (l, false) = G.branchFlowFrom v l)
    (hft : ∀ l : Branch, sFlow (l, true) = G.branchFlowTo v l)
    (hth : ∀ d : Branch × Bool, ‖sFlow d‖ ≤ G.sMax d.1)
    (hang : ∀ l : Branch,
      G.angleMin l ≤ Complex.arg (v (G.fromBus l) * star (v (G.toBus l))) ∧
        Complex.arg (v (G.fromBus l) * star (v (G.toBus l))) ≤ G.angleMax l) :
    G.IsACOPFFeasible sGen
      (fun i ↦ (star (v G.refBus) / (‖v G.refBus‖ : ℂ)) * v i) sFlow := by
  let u : ℂ := star (v G.refBus) / (‖v G.refBus‖ : ℂ)
  have hnorm_ne : ‖v G.refBus‖ ≠ 0 := norm_ne_zero_iff.mpr href_ne
  have hnorm_c_ne : (‖v G.refBus‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_ne
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self hnorm_ne
  have href_rot : u * v G.refBus = (‖v G.refBus‖ : ℂ) := by
    calc
      u * v G.refBus = (v G.refBus * star (v G.refBus)) / (‖v G.refBus‖ : ℂ) := by
        simp only [u]; ring
      _ = (‖v G.refBus‖ : ℂ) ^ 2 / (‖v G.refBus‖ : ℂ) := by rw [mul_star_self_eq_ofReal_norm_sq]
      _ = (‖v G.refBus‖ : ℂ) := by rw [sq, mul_div_cancel_right₀ _ hnorm_c_ne]
  rw [isACOPFFeasible_iff]
  refine ⟨?_, hgen, ?_, ?_, ?_, ?_, hth, ?_⟩
  · change Complex.arg (u * v G.refBus) = 0
    rw [href_rot]
    exact Complex.arg_ofReal_of_nonneg (norm_nonneg _)
  · intro i
    change G.vMin i ≤ ‖u * v i‖ ∧ ‖u * v i‖ ≤ G.vMax i
    rw [norm_mul, hu, one_mul]
    exact hv i
  · intro i
    change (∑ k ∈ Finset.univ.filter (fun k ↦ G.genBus k = i), sGen k) - G.sDemand i -
        G.yShunt i * (‖u * v i‖ : ℂ) ^ 2 =
      ∑ d ∈ Finset.univ.filter (fun d ↦ G.srcBus d = i), sFlow d
    rw [norm_mul, hu, one_mul]
    exact hbal i
  · intro l
    change sFlow (l, false) = G.branchFlowFrom (fun i ↦ u * v i) l
    rw [G.branchFlowFrom_mul_unit hu, hff l]
  · intro l
    change sFlow (l, true) = G.branchFlowTo (fun i ↦ u * v i) l
    rw [G.branchFlowTo_mul_unit hu, hft l]
  · intro l
    change G.angleMin l ≤ Complex.arg ((u * v (G.fromBus l)) * star (u * v (G.toBus l))) ∧
      Complex.arg ((u * v (G.fromBus l)) * star (u * v (G.toBus l))) ≤ G.angleMax l
    rw [mul_unit_star_mul_unit hu]
    exact hang l

end ACOPFModel

/-! ### Second-Order Cone (SOC) relaxation and infeasibility certificate (Section 3) -/

section SOCRelaxation

variable {Bus Gen Branch : Type*}

/-- Polar trigonometric representation of `(z * star w).re` via `ProperCone.polarLiftCos`. -/
theorem re_mul_star_eq_polarLiftCos (z w : ℂ) :
    (z * star w).re = ProperCone.polarLiftCos ‖z‖ ‖w‖ (Complex.arg z) (Complex.arg w) := by
  rw [ProperCone.polarLiftCos_apply, Real.cos_sub]
  have hz_re : ‖z‖ * Real.cos (Complex.arg z) = z.re := Complex.norm_mul_cos_arg z
  have hz_im : ‖z‖ * Real.sin (Complex.arg z) = z.im := Complex.norm_mul_sin_arg z
  have hw_re : ‖w‖ * Real.cos (Complex.arg w) = w.re := Complex.norm_mul_cos_arg w
  have hw_im : ‖w‖ * Real.sin (Complex.arg w) = w.im := Complex.norm_mul_sin_arg w
  calc
    (z * star w).re = z.re * w.re + z.im * w.im := by simp [Complex.mul_re]
    _ = (‖z‖ * Real.cos (Complex.arg z)) * (‖w‖ * Real.cos (Complex.arg w)) +
          (‖z‖ * Real.sin (Complex.arg z)) * (‖w‖ * Real.sin (Complex.arg w)) := by
        rw [hz_re, hw_re, hz_im, hw_im]
    _ = ‖z‖ * ‖w‖ *
          (Real.cos (Complex.arg z) * Real.cos (Complex.arg w) +
            Real.sin (Complex.arg z) * Real.sin (Complex.arg w)) := by ring

/-- Polar trigonometric representation of `(z * star w).im` via `ProperCone.polarLiftSin`. -/
theorem im_mul_star_eq_neg_polarLiftSin (z w : ℂ) :
    (z * star w).im = -ProperCone.polarLiftSin ‖z‖ ‖w‖ (Complex.arg z) (Complex.arg w) := by
  rw [ProperCone.polarLiftSin_apply, neg_neg, Real.sin_sub]
  have hz_re : ‖z‖ * Real.cos (Complex.arg z) = z.re := Complex.norm_mul_cos_arg z
  have hz_im : ‖z‖ * Real.sin (Complex.arg z) = z.im := Complex.norm_mul_sin_arg z
  have hw_re : ‖w‖ * Real.cos (Complex.arg w) = w.re := Complex.norm_mul_cos_arg w
  have hw_im : ‖w‖ * Real.sin (Complex.arg w) = w.im := Complex.norm_mul_sin_arg w
  calc
    (z * star w).im = z.im * w.re - z.re * w.im := by
      simp [Complex.mul_im]; ring
    _ = (‖z‖ * Real.sin (Complex.arg z)) * (‖w‖ * Real.cos (Complex.arg w)) -
          (‖z‖ * Real.cos (Complex.arg z)) * (‖w‖ * Real.sin (Complex.arg w)) := by
        rw [hz_im, hw_re, hz_re, hw_im]
    _ = ‖z‖ * ‖w‖ *
          (Real.sin (Complex.arg z) * Real.cos (Complex.arg w) -
            Real.cos (Complex.arg z) * Real.sin (Complex.arg w)) := by ring

/-- Linear lifted forward-end branch power flow in the SOC relaxation, replacing `‖V_i‖^2` by
`wDiag i` and `V_i V_j^*` by `wBranch l` in Eq. `(2f)`. -/
noncomputable def socFlowFrom (G : Network Bus Gen Branch) (wDiag : Bus → ℝ)
    (wBranch : Branch → ℂ) (l : Branch) : ℂ :=
  (star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)) *
      ((wDiag (G.fromBus l) : ℂ) / (‖G.branchTransformer l‖ : ℂ) ^ 2) -
    star (G.branchAdmittance l) * (wBranch l / G.branchTransformer l)

/-- Linear lifted reverse-end branch power flow in the SOC relaxation, replacing `‖V_j‖^2` by
`wDiag j` and `V_i^* V_j` by `star (wBranch l)` in Eq. `(2g)`. -/
noncomputable def socFlowTo (G : Network Bus Gen Branch) (wDiag : Bus → ℝ)
    (wBranch : Branch → ℂ) (l : Branch) : ℂ :=
  (star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)) *
      (wDiag (G.toBus l) : ℂ) -
    star (G.branchAdmittance l) * (star (wBranch l) / star (G.branchTransformer l))

lemma socFlowFrom_def (G : Network Bus Gen Branch) :
    G.socFlowFrom = fun wDiag wBranch l ↦
      (star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)) *
          ((wDiag (G.fromBus l) : ℂ) / (‖G.branchTransformer l‖ : ℂ) ^ 2) -
        star (G.branchAdmittance l) * (wBranch l / G.branchTransformer l) :=
  rfl

lemma socFlowTo_def (G : Network Bus Gen Branch) :
    G.socFlowTo = fun wDiag wBranch l ↦
      (star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)) *
          (wDiag (G.toBus l) : ℂ) -
        star (G.branchAdmittance l) * (star (wBranch l) / star (G.branchTransformer l)) :=
  rfl

@[simp, grind =] lemma socFlowFrom_apply (G : Network Bus Gen Branch) (wDiag : Bus → ℝ)
    (wBranch : Branch → ℂ) (l : Branch) :
    G.socFlowFrom wDiag wBranch l =
      (star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)) *
          ((wDiag (G.fromBus l) : ℂ) / (‖G.branchTransformer l‖ : ℂ) ^ 2) -
        star (G.branchAdmittance l) * (wBranch l / G.branchTransformer l) :=
  rfl

@[simp, grind =] lemma socFlowTo_apply (G : Network Bus Gen Branch) (wDiag : Bus → ℝ)
    (wBranch : Branch → ℂ) (l : Branch) :
    G.socFlowTo wDiag wBranch l =
      (star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)) *
          (wDiag (G.toBus l) : ℂ) -
        star (G.branchAdmittance l) * (star (wBranch l) / star (G.branchTransformer l)) :=
  rfl

/-- Evaluating `socFlowFrom` on the exact rank-1 voltage lift `wDiag i = ‖v i‖^2` and
`wBranch l = v (fromBus l) * star (v (toBus l))` recovers `branchFlowFrom` identically. -/
theorem socFlowFrom_lift (G : Network Bus Gen Branch) (v : Bus → ℂ) (l : Branch) :
    G.socFlowFrom (fun i ↦ ‖v i‖ ^ 2) (fun l ↦ v (G.fromBus l) * star (v (G.toBus l))) l =
      G.branchFlowFrom v l := by
  simp [socFlowFrom_apply, branchFlowFrom_apply]

/-- Evaluating `socFlowTo` on the exact rank-1 voltage lift `wDiag i = ‖v i‖^2` and
`wBranch l = v (fromBus l) * star (v (toBus l))` recovers `branchFlowTo` identically. -/
theorem socFlowTo_lift (G : Network Bus Gen Branch) (v : Bus → ℂ) (l : Branch) :
    G.socFlowTo (fun i ↦ ‖v i‖ ^ 2) (fun l ↦ v (G.fromBus l) * star (v (G.toBus l))) l =
      G.branchFlowTo v l := by
  simp only [socFlowTo_apply, branchFlowTo_apply, Complex.ofReal_pow, star_mul, star_star]
  rw [mul_comm (v (G.toBus l)) (star (v (G.fromBus l)))]

/-- Feasibility predicate for the Second-Order Cone (SOC) convex relaxation of Model 1 in Section 3,
formulated over complex generator injections `sGen`, lifted squared bus voltage magnitudes `wDiag`,
lifted Hermitian branch voltage products `wBranch`, and directed branch power flows `sFlow`. -/
def IsSOCRelaxationFeasible (G : Network Bus Gen Branch) [DecidableEq Bus] [Fintype Gen]
    [Fintype Branch] (sGen : Gen → ℂ) (wDiag : Bus → ℝ) (wBranch : Branch → ℂ)
    (sFlow : Branch × Bool → ℂ) : Prop :=
  (∀ k : Gen, IsComplexBoxBounded (G.sGenMin k) (G.sGenMax k) (sGen k)) ∧
    (∀ i : Bus, G.vMin i ^ 2 ≤ wDiag i ∧ wDiag i ≤ G.vMax i ^ 2) ∧
    (∀ l : Branch,
      ProperCone.polarLiftVec (wBranch l).re (wBranch l).im
          (wDiag (G.fromBus l)) (wDiag (G.toBus l)) ∈
        ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ))) ∧
    (∀ i : Bus,
      (∑ k ∈ Finset.univ.filter (fun k ↦ G.genBus k = i), sGen k) - G.sDemand i -
          G.yShunt i * (wDiag i : ℂ) =
        ∑ d ∈ Finset.univ.filter (fun d ↦ G.srcBus d = i), sFlow d) ∧
    (∀ l : Branch, sFlow (l, false) = G.socFlowFrom wDiag wBranch l) ∧
    (∀ l : Branch, sFlow (l, true) = G.socFlowTo wDiag wBranch l) ∧
    (∀ d : Branch × Bool,
      ProperCone.diskVec (sFlow d).re (sFlow d).im (G.sMax d.1) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ))) ∧
    (∀ l : Branch,
      Real.tan (G.angleMin l) * (wBranch l).re ≤ (wBranch l).im ∧
        (wBranch l).im ≤ Real.tan (G.angleMax l) * (wBranch l).re)

lemma isSOCRelaxationFeasible_def (G : Network Bus Gen Branch) [DecidableEq Bus] [Fintype Gen]
    [Fintype Branch] (sGen : Gen → ℂ) (wDiag : Bus → ℝ) (wBranch : Branch → ℂ)
    (sFlow : Branch × Bool → ℂ) :
    G.IsSOCRelaxationFeasible sGen wDiag wBranch sFlow ↔
      (∀ k : Gen, IsComplexBoxBounded (G.sGenMin k) (G.sGenMax k) (sGen k)) ∧
        (∀ i : Bus, G.vMin i ^ 2 ≤ wDiag i ∧ wDiag i ≤ G.vMax i ^ 2) ∧
        (∀ l : Branch,
          ProperCone.polarLiftVec (wBranch l).re (wBranch l).im
              (wDiag (G.fromBus l)) (wDiag (G.toBus l)) ∈
            ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ))) ∧
        (∀ i : Bus,
          (∑ k ∈ Finset.univ.filter (fun k ↦ G.genBus k = i), sGen k) - G.sDemand i -
              G.yShunt i * (wDiag i : ℂ) =
            ∑ d ∈ Finset.univ.filter (fun d ↦ G.srcBus d = i), sFlow d) ∧
        (∀ l : Branch, sFlow (l, false) = G.socFlowFrom wDiag wBranch l) ∧
        (∀ l : Branch, sFlow (l, true) = G.socFlowTo wDiag wBranch l) ∧
        (∀ d : Branch × Bool,
          ProperCone.diskVec (sFlow d).re (sFlow d).im (G.sMax d.1) ∈
            ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ))) ∧
        (∀ l : Branch,
          Real.tan (G.angleMin l) * (wBranch l).re ≤ (wBranch l).im ∧
            (wBranch l).im ≤ Real.tan (G.angleMax l) * (wBranch l).re) :=
  Iff.rfl

@[simp, grind =] lemma isSOCRelaxationFeasible_iff (G : Network Bus Gen Branch) [DecidableEq Bus]
    [Fintype Gen] [Fintype Branch] (sGen : Gen → ℂ) (wDiag : Bus → ℝ) (wBranch : Branch → ℂ)
    (sFlow : Branch × Bool → ℂ) :
    G.IsSOCRelaxationFeasible sGen wDiag wBranch sFlow ↔
      (∀ k : Gen, IsComplexBoxBounded (G.sGenMin k) (G.sGenMax k) (sGen k)) ∧
        (∀ i : Bus, G.vMin i ^ 2 ≤ wDiag i ∧ wDiag i ≤ G.vMax i ^ 2) ∧
        (∀ l : Branch,
          ProperCone.polarLiftVec (wBranch l).re (wBranch l).im
              (wDiag (G.fromBus l)) (wDiag (G.toBus l)) ∈
            ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ))) ∧
        (∀ i : Bus,
          (∑ k ∈ Finset.univ.filter (fun k ↦ G.genBus k = i), sGen k) - G.sDemand i -
              G.yShunt i * (wDiag i : ℂ) =
            ∑ d ∈ Finset.univ.filter (fun d ↦ G.srcBus d = i), sFlow d) ∧
        (∀ l : Branch, sFlow (l, false) = G.socFlowFrom wDiag wBranch l) ∧
        (∀ l : Branch, sFlow (l, true) = G.socFlowTo wDiag wBranch l) ∧
        (∀ d : Branch × Bool,
          ProperCone.diskVec (sFlow d).re (sFlow d).im (G.sMax d.1) ∈
            ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ))) ∧
        (∀ l : Branch,
          Real.tan (G.angleMin l) * (wBranch l).re ≤ (wBranch l).im ∧
            (wBranch l).im ≤ Real.tan (G.angleMax l) * (wBranch l).re) :=
  Iff.rfl

/-- **Convexity of the SOC relaxation feasible region**: the set of all tuples
`(sGen, wDiag, wBranch, sFlow)` satisfying `G.IsSOCRelaxationFeasible` is convex over `ℝ`. -/
theorem convex_isSOCRelaxationFeasible (G : Network Bus Gen Branch) [DecidableEq Bus] [Fintype Gen]
    [Fintype Branch] :
    Convex ℝ {x : (Gen → ℂ) × (Bus → ℝ) × (Branch → ℂ) × (Branch × Bool → ℂ) |
      G.IsSOCRelaxationFeasible x.1 x.2.1 x.2.2.1 x.2.2.2} := by
  rintro ⟨sGen₁, wDiag₁, wBranch₁, sFlow₁⟩ hx ⟨sGen₂, wDiag₂, wBranch₂, sFlow₂⟩ hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, isSOCRelaxationFeasible_iff] at hx hy ⊢
  rcases hx with ⟨hgen₁, hw₁, hrot₁, hbal₁, hff₁, hft₁, hth₁, hang₁⟩
  rcases hy with ⟨hgen₂, hw₂, hrot₂, hbal₂, hff₂, hft₂, hth₂, hang₂⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact convex_isComplexBoxBounded (G.sGenMin k) (G.sGenMax k) (hgen₁ k) (hgen₂ k) ha hb hab
  · intro i
    change G.vMin i ^ 2 ≤ a * wDiag₁ i + b * wDiag₂ i ∧
      a * wDiag₁ i + b * wDiag₂ i ≤ G.vMax i ^ 2
    exact ⟨by nlinarith [(hw₁ i).1, (hw₂ i).1], by nlinarith [(hw₁ i).2, (hw₂ i).2]⟩
  · intro l
    have hmem := ProperCone.convex_rotatedQuadraticCone
      (x := ((wBranch₁ l).re, (wBranch₁ l).im, wDiag₁ (G.fromBus l), wDiag₁ (G.toBus l)))
      ((ProperCone.mem_rotatedSecondOrderCone_polarLiftVec_iff _ _ _ _).mp (hrot₁ l))
      (y := ((wBranch₂ l).re, (wBranch₂ l).im, wDiag₂ (G.fromBus l), wDiag₂ (G.toBus l)))
      ((ProperCone.mem_rotatedSecondOrderCone_polarLiftVec_iff _ _ _ _).mp (hrot₂ l)) ha hb hab
    rw [ProperCone.mem_rotatedSecondOrderCone_polarLiftVec_iff]
    simpa [Complex.real_smul] using hmem
  · intro i
    have hb₁ := congrArg (fun z : ℂ ↦ (a : ℂ) * z) (hbal₁ i)
    have hb₂ := congrArg (fun z : ℂ ↦ (b : ℂ) * z) (hbal₂ i)
    have hsum := congrArg₂ (· + ·) hb₁ hb₂
    have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
      smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, mul_sub, Finset.sum_add_distrib,
      Finset.mul_sum] at hsum ⊢
    linear_combination hsum + G.sDemand i * hab_c
  · intro l
    have hf₁ := congrArg (fun z : ℂ ↦ (a : ℂ) * z) (hff₁ l)
    have hf₂ := congrArg (fun z : ℂ ↦ (b : ℂ) * z) (hff₂ l)
    have hsum := congrArg₂ (· + ·) hf₁ hf₂
    simp only [socFlowFrom_apply, Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply,
      Complex.real_smul, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul] at hsum ⊢
    linear_combination hsum
  · intro l
    have hf₁ := congrArg (fun z : ℂ ↦ (a : ℂ) * z) (hft₁ l)
    have hf₂ := congrArg (fun z : ℂ ↦ (b : ℂ) * z) (hft₂ l)
    have hsum := congrArg₂ (· + ·) hf₁ hf₂
    have hstar :
        star ((a : ℂ) * wBranch₁ l + (b : ℂ) * wBranch₂ l) =
          (a : ℂ) * star (wBranch₁ l) + (b : ℂ) * star (wBranch₂ l) := by
      simp
    simp only [socFlowTo_apply, Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply,
      Complex.real_smul, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul] at hsum ⊢
    rw [hstar]
    linear_combination hsum
  · intro d
    have hd₁ := (ProperCone.mem_secondOrderCone_diskVec_iff _ _ _).mp (hth₁ d)
    have hd₂ := (ProperCone.mem_secondOrderCone_diskVec_iff _ _ _).mp (hth₂ d)
    have hmem := ProperCone.convex_quadraticDisk_fixedRadius hd₁.1
      (x := ((sFlow₁ d).re, (sFlow₁ d).im)) hd₁.2
      (y := ((sFlow₂ d).re, (sFlow₂ d).im)) hd₂.2 ha hb hab
    rw [ProperCone.mem_secondOrderCone_diskVec_iff]
    refine ⟨hd₁.1, ?_⟩
    simpa [Complex.real_smul] using hmem
  · intro l
    have hre :
        ((a • wBranch₁ + b • wBranch₂) l).re = a * (wBranch₁ l).re + b * (wBranch₂ l).re := by
      simp [Complex.real_smul]
    have him :
        ((a • wBranch₁ + b • wBranch₂) l).im = a * (wBranch₁ l).im + b * (wBranch₂ l).im := by
      simp [Complex.real_smul]
    change Real.tan (G.angleMin l) * ((a • wBranch₁ + b • wBranch₂) l).re ≤
        ((a • wBranch₁ + b • wBranch₂) l).im ∧
      ((a • wBranch₁ + b • wBranch₂) l).im ≤
        Real.tan (G.angleMax l) * ((a • wBranch₁ + b • wBranch₂) l).re
    rw [hre, him]
    exact ⟨by nlinarith [(hang₁ l).1, (hang₂ l).1], by nlinarith [(hang₁ l).2, (hang₂ l).2]⟩

private lemma tan_le_tan_of_mem_Ioo {α β : ℝ} (hα : -(Real.pi / 2) < α) (hβ : β < Real.pi / 2)
    (hle : α ≤ β) : Real.tan α ≤ Real.tan β := by
  have hcosα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨hα, hle.trans_lt hβ⟩
  have hcosβ : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨hα.trans_le hle, hβ⟩
  have hsin : 0 ≤ Real.sin (β - α) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hle) (by linarith)
  have hdiff : Real.tan β - Real.tan α = Real.sin (β - α) / (Real.cos β * Real.cos α) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_sub]
    field_simp [hcosα.ne', hcosβ.ne']
  have hnonneg : 0 ≤ Real.sin (β - α) / (Real.cos β * Real.cos α) := by positivity
  linarith

private lemma tan_mul_re_bounds_of_arg_mem {z : ℂ} {θ₁ θ₂ : ℝ} (hθ₁ : -(Real.pi / 2) < θ₁)
    (hθ₂ : θ₂ < Real.pi / 2) (hlo : θ₁ ≤ Complex.arg z) (hhi : Complex.arg z ≤ θ₂) :
    Real.tan θ₁ * z.re ≤ z.im ∧ z.im ≤ Real.tan θ₂ * z.re := by
  have hcos : 0 < Real.cos (Complex.arg z) :=
    Real.cos_pos_of_mem_Ioo ⟨hθ₁.trans_le hlo, hhi.trans_lt hθ₂⟩
  have hz_re : z.re = ‖z‖ * Real.cos (Complex.arg z) := (Complex.norm_mul_cos_arg z).symm
  have hz_im : z.im = ‖z‖ * Real.sin (Complex.arg z) := (Complex.norm_mul_sin_arg z).symm
  have hre_nonneg : 0 ≤ z.re := by
    rw [hz_re]
    positivity
  have htan_eq : Real.tan (Complex.arg z) * z.re = z.im := by
    rw [Real.tan_eq_sin_div_cos, hz_re, hz_im]
    field_simp [hcos.ne']
  have htan_lo : Real.tan θ₁ ≤ Real.tan (Complex.arg z) :=
    tan_le_tan_of_mem_Ioo hθ₁ (hhi.trans_lt hθ₂) hlo
  have htan_hi : Real.tan (Complex.arg z) ≤ Real.tan θ₂ :=
    tan_le_tan_of_mem_Ioo (hθ₁.trans_le hlo) hθ₂ hhi
  exact ⟨(mul_le_mul_of_nonneg_right htan_lo hre_nonneg).trans_eq htan_eq,
    htan_eq.symm.trans_le (mul_le_mul_of_nonneg_right htan_hi hre_nonneg)⟩

/-- **Valid SOC Relaxation Theorem**: under nonnegative lower voltage bounds (`G.HasNonnegVMin`) and
branch phase angle bounds within `(-π / 2, π / 2)`, every feasible solution `(sGen, v, sFlow)` of
Model 1 lifts via `wDiag i = ‖v i‖^2` and `wBranch l = v (fromBus l) * star (v (toBus l))` to a
feasible solution of `G.IsSOCRelaxationFeasible` with identical generation and branch flows. -/
theorem IsACOPFFeasible.isSOCRelaxationFeasible {G : Network Bus Gen Branch} [DecidableEq Bus]
    [Fintype Gen] [Fintype Branch] {sGen : Gen → ℂ} {v : Bus → ℂ} {sFlow : Branch × Bool → ℂ}
    (hfeas : G.IsACOPFFeasible sGen v sFlow) (hvmin : G.HasNonnegVMin)
    (hang_pi : ∀ l : Branch, -(Real.pi / 2) < G.angleMin l ∧ G.angleMax l < Real.pi / 2) :
    G.IsSOCRelaxationFeasible sGen (fun i ↦ ‖v i‖ ^ 2)
      (fun l ↦ v (G.fromBus l) * star (v (G.toBus l))) sFlow := by
  rcases hfeas with ⟨_, hgen, hv, hbal, hff, hft, hth, hang⟩
  rw [isSOCRelaxationFeasible_iff]
  refine ⟨hgen, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨pow_le_pow_left₀ (hvmin i) (hv i).1 2, pow_le_pow_left₀ (norm_nonneg _) (hv i).2 2⟩
  · intro l
    rw [ProperCone.mem_rotatedSecondOrderCone_polarLiftVec_iff]
    refine ⟨sq_nonneg _, sq_nonneg _, ?_⟩
    let z := v (G.fromBus l) * star (v (G.toBus l))
    have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    change z.re ^ 2 + z.im ^ 2 ≤ ‖v (G.fromBus l)‖ ^ 2 * ‖v (G.toBus l)‖ ^ 2
    rw [hsq, norm_mul, norm_star, mul_pow]
  · intro i
    rw [Complex.ofReal_pow]
    exact hbal i
  · intro l
    rw [socFlowFrom_lift, hff l]
  · intro l
    rw [socFlowTo_lift, hft l]
  · intro d
    rw [ProperCone.mem_secondOrderCone_diskVec_iff]
    have hsmax : 0 ≤ G.sMax d.1 := (norm_nonneg (sFlow d)).trans (hth d)
    have hsq : (sFlow d).re ^ 2 + (sFlow d).im ^ 2 = ‖sFlow d‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    exact ⟨hsmax, hsq.trans_le (pow_le_pow_left₀ (norm_nonneg _) (hth d) 2)⟩
  · intro l
    exact tan_mul_re_bounds_of_arg_mem (hang_pi l).1 (hang_pi l).2 (hang l).1 (hang l).2

/-- Set of achievable active generation cost values for the SOC convex relaxation. -/
def socObjSet (G : Network Bus Gen Branch) [DecidableEq Bus] [Fintype Gen]
    [Fintype Branch] : Set ℝ :=
  {c : ℝ | ∃ (sGen : Gen → ℂ) (wDiag : Bus → ℝ) (wBranch : Branch → ℂ)
    (sFlow : Branch × Bool → ℂ),
    G.IsSOCRelaxationFeasible sGen wDiag wBranch sFlow ∧ G.genQuadCost sGen = c}

lemma socObjSet_def (G : Network Bus Gen Branch) [DecidableEq Bus] [Fintype Gen]
    [Fintype Branch] :
    G.socObjSet =
      {c : ℝ | ∃ (sGen : Gen → ℂ) (wDiag : Bus → ℝ) (wBranch : Branch → ℂ)
        (sFlow : Branch × Bool → ℂ),
        G.IsSOCRelaxationFeasible sGen wDiag wBranch sFlow ∧ G.genQuadCost sGen = c} :=
  rfl

@[simp, grind =] lemma mem_socObjSet_iff (G : Network Bus Gen Branch) [DecidableEq Bus]
    [Fintype Gen] [Fintype Branch] (c : ℝ) :
    c ∈ G.socObjSet ↔
      ∃ (sGen : Gen → ℂ) (wDiag : Bus → ℝ) (wBranch : Branch → ℂ) (sFlow : Branch × Bool → ℂ),
        G.IsSOCRelaxationFeasible sGen wDiag wBranch sFlow ∧ G.genQuadCost sGen = c :=
  Iff.rfl

/-- Optimal objective value of the SOC relaxation in `EReal`, equal to `⊤` when infeasible and `⊥`
when unbounded below. -/
noncomputable def socOptValEReal (G : Network Bus Gen Branch) [DecidableEq Bus] [Fintype Gen]
    [Fintype Branch] : EReal :=
  sInf (Real.toEReal '' G.socObjSet)

lemma socOptValEReal_def (G : Network Bus Gen Branch) [DecidableEq Bus] [Fintype Gen]
    [Fintype Branch] :
    G.socOptValEReal = sInf (Real.toEReal '' G.socObjSet) :=
  rfl

/-- Real-valued optimal objective value `sInf G.socObjSet` of the SOC relaxation, meaningful when
`G.socObjSet` is nonempty and bounded below (`BddBelow G.socObjSet`). -/
noncomputable def socOptVal (G : Network Bus Gen Branch) [DecidableEq Bus] [Fintype Gen]
    [Fintype Branch] : ℝ :=
  sInf G.socObjSet

lemma socOptVal_def (G : Network Bus Gen Branch) [DecidableEq Bus] [Fintype Gen]
    [Fintype Branch] :
    G.socOptVal = sInf G.socObjSet :=
  rfl

/-- Under `G.HasNonnegVMin` and branch angle bounds in `(-π / 2, π / 2)`, every achievable AC-OPF
objective value is also achievable in the SOC relaxation. -/
theorem acopfObjSet_subset_socObjSet {G : Network Bus Gen Branch} [DecidableEq Bus] [Fintype Gen]
    [Fintype Branch] (hvmin : G.HasNonnegVMin)
    (hang_pi : ∀ l : Branch, -(Real.pi / 2) < G.angleMin l ∧ G.angleMax l < Real.pi / 2) :
    G.acopfObjSet ⊆ G.socObjSet := by
  rintro c ⟨sGen, v, sFlow, hfeas, rfl⟩
  exact ⟨sGen, fun i ↦ ‖v i‖ ^ 2, fun l ↦ v (G.fromBus l) * star (v (G.toBus l)), sFlow,
    hfeas.isSOCRelaxationFeasible hvmin hang_pi, rfl⟩

/-- **SOC Relaxation Lower Bound (`EReal`)**: under `G.HasNonnegVMin` and branch angle bounds in
`(-π / 2, π / 2)`, the optimal SOC relaxation value never exceeds the optimal AC-OPF value. -/
theorem socOptValEReal_le_acopfOptValEReal {G : Network Bus Gen Branch} [DecidableEq Bus]
    [Fintype Gen] [Fintype Branch] (hvmin : G.HasNonnegVMin)
    (hang_pi : ∀ l : Branch, -(Real.pi / 2) < G.angleMin l ∧ G.angleMax l < Real.pi / 2) :
    G.socOptValEReal ≤ G.acopfOptValEReal :=
  sInf_le_sInf (Set.image_mono (G.acopfObjSet_subset_socObjSet hvmin hang_pi))

/-- **SOC Relaxation Lower Bound (`ℝ`)**: when `G.socObjSet` is bounded below and `G.acopfObjSet` is
nonempty, `G.socOptVal ≤ G.acopfOptVal`. -/
theorem socOptVal_le_acopfOptVal {G : Network Bus Gen Branch} [DecidableEq Bus] [Fintype Gen]
    [Fintype Branch] (hvmin : G.HasNonnegVMin)
    (hang_pi : ∀ l : Branch, -(Real.pi / 2) < G.angleMin l ∧ G.angleMax l < Real.pi / 2)
    (hbdd : BddBelow G.socObjSet) (hne : G.acopfObjSet.Nonempty) :
    G.socOptVal ≤ G.acopfOptVal :=
  csInf_le_csInf hbdd hne (G.acopfObjSet_subset_socObjSet hvmin hang_pi)

/-- **SOC Relaxation Infeasibility Certificate**: under `G.HasNonnegVMin` and branch angle bounds in
`(-π / 2, π / 2)`, infeasibility of the SOC convex relaxation certifies that no variable assignment
simultaneously satisfies the AC-OPF constraints of Model 1. -/
theorem not_exists_isACOPFFeasible_of_not_exists_isSOCRelaxationFeasible
    {G : Network Bus Gen Branch} [DecidableEq Bus] [Fintype Gen] [Fintype Branch]
    (hvmin : G.HasNonnegVMin)
    (hang_pi : ∀ l : Branch, -(Real.pi / 2) < G.angleMin l ∧ G.angleMax l < Real.pi / 2)
    (hnsoc : ¬ ∃ (sGen : Gen → ℂ) (wDiag : Bus → ℝ) (wBranch : Branch → ℂ)
      (sFlow : Branch × Bool → ℂ), G.IsSOCRelaxationFeasible sGen wDiag wBranch sFlow) :
    ¬ ∃ (sGen : Gen → ℂ) (v : Bus → ℂ) (sFlow : Branch × Bool → ℂ),
      G.IsACOPFFeasible sGen v sFlow := by
  rintro ⟨sGen, v, sFlow, hfeas⟩
  exact hnsoc ⟨sGen, fun i ↦ ‖v i‖ ^ 2, fun l ↦ v (G.fromBus l) * star (v (G.toBus l)), sFlow,
    hfeas.isSOCRelaxationFeasible hvmin hang_pi⟩

/-- **Zero Optimality Gap Global Optimality Certificate**: if `(sGen, v, sFlow)` is AC-OPF feasible
with nonzero objective `G.genQuadCost sGen ≠ 0`, `acRelaxation` lower-bounds every achievable AC-OPF
cost (for instance, any valid SOC relaxation lower bound), and
`optimalityGap (G.genQuadCost sGen) acRelaxation = 0`, then `(sGen, v, sFlow)` achieves a global
minimum of `G.genQuadCost` over all feasible AC-OPF solutions. -/
theorem genQuadCost_le_of_optimalityGap_eq_zero {G : Network Bus Gen Branch} [DecidableEq Bus]
    [Fintype Gen] [Fintype Branch] {sGen sGen' : Gen → ℂ} {v' : Bus → ℂ}
    {sFlow' : Branch × Bool → ℂ} {acRelaxation : ℝ} (hne : G.genQuadCost sGen ≠ 0)
    (hlb : ∀ c ∈ G.acopfObjSet, acRelaxation ≤ c)
    (hgap : optimalityGap (G.genQuadCost sGen) acRelaxation = 0)
    (hfeas' : G.IsACOPFFeasible sGen' v' sFlow') :
    G.genQuadCost sGen ≤ G.genQuadCost sGen' := by
  rw [(optimalityGap_eq_zero_iff hne).mp hgap]
  exact hlb (G.genQuadCost sGen') ⟨sGen', v', sFlow', hfeas', rfl⟩

end SOCRelaxation

/-! ### Congested API and SAD network variants (Section 6.2) -/

section CongestedVariants

variable {Bus Gen Branch : Type*}

/-- Proportional active demand scaling transformation for the Active Power Increase (API) benchmark
family of Section 6.2, replacing each nodal active demand `p^d_i` by `α * p^d_i` while preserving
reactive demands `q^d_i` and all other network parameters. -/
noncomputable def withScaledActiveDemand (G : Network Bus Gen Branch) (α : ℝ) :
    Network Bus Gen Branch :=
  { G with sDemand := fun i ↦ ⟨α * G.pDemand i, G.qDemand i⟩ }

lemma withScaledActiveDemand_def (G : Network Bus Gen Branch) (α : ℝ) :
    G.withScaledActiveDemand α = { G with sDemand := fun i ↦ ⟨α * G.pDemand i, G.qDemand i⟩ } :=
  rfl

@[simp, grind =] lemma sDemand_withScaledActiveDemand (G : Network Bus Gen Branch) (α : ℝ)
    (i : Bus) :
    (G.withScaledActiveDemand α).sDemand i = ⟨α * G.pDemand i, G.qDemand i⟩ :=
  rfl

@[simp, grind =] lemma pDemand_withScaledActiveDemand (G : Network Bus Gen Branch) (α : ℝ)
    (i : Bus) :
    (G.withScaledActiveDemand α).pDemand i = α * G.pDemand i :=
  rfl

@[simp, grind =] lemma qDemand_withScaledActiveDemand (G : Network Bus Gen Branch) (α : ℝ)
    (i : Bus) :
    (G.withScaledActiveDemand α).qDemand i = G.qDemand i :=
  rfl

@[simp, grind =] lemma withScaledActiveDemand_one (G : Network Bus Gen Branch) :
    G.withScaledActiveDemand 1 = G := by
  simp [withScaledActiveDemand_def, pDemand_apply, qDemand_apply]

@[simp, grind =] lemma withScaledActiveDemand_mul (G : Network Bus Gen Branch) (α β : ℝ) :
    (G.withScaledActiveDemand β).withScaledActiveDemand α = G.withScaledActiveDemand (α * β) := by
  simp only [withScaledActiveDemand_def, pDemand_apply, qDemand_apply, mul_assoc]

/-- On any passive network (`G.IsPassiveNetwork`) with nonzero tap ratios (`G.HasNonzeroTapRatio`),
if the scaled active demand `α * ∑ i, p^d_i` strictly exceeds aggregate maximum active generation
capacity `∑ k, p^{gu}_k`, then the API-scaled network `G.withScaledActiveDemand α` admits no
feasible AC-OPF solution. -/
theorem not_exists_isACOPFFeasible_withScaledActiveDemand {G : Network Bus Gen Branch}
    [Fintype Bus] [DecidableEq Bus] [Fintype Gen] [Fintype Branch] {α : ℝ}
    (hpass : G.IsPassiveNetwork) (htap : G.HasNonzeroTapRatio)
    (hcap : ∑ k : Gen, G.pGenMax k < α * ∑ i : Bus, G.pDemand i) :
    ¬ ∃ (sGen : Gen → ℂ) (v : Bus → ℂ) (sFlow : Branch × Bool → ℂ),
      (G.withScaledActiveDemand α).IsACOPFFeasible sGen v sFlow := by
  rintro ⟨sGen, v, sFlow, hfeas⟩
  have hpass' : (G.withScaledActiveDemand α).IsPassiveNetwork := hpass
  have htap' : (G.withScaledActiveDemand α).HasNonzeroTapRatio := htap
  have hdem := (G.withScaledActiveDemand α).sum_pDemand_le_sum_gen_re hpass' htap'
    hfeas.2.2.2.1 hfeas.2.2.2.2.1 hfeas.2.2.2.2.2.1
  simp only [pDemand_withScaledActiveDemand, ← Finset.mul_sum] at hdem
  have hgen_ub : ∑ k : Gen, (sGen k).re ≤ ∑ k : Gen, G.pGenMax k := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := (isComplexBoxBounded_iff _ _ _).mp (hfeas.2.1 k)
    rw [pGenMax_apply]
    exact hk.2.1
  linarith

/-- Uniform branch phase-angle difference bound modification for both the PGLib-OPF `30° = π / 6`
baseline (Section 5.3) and the Small Angle Difference (SAD) benchmark family (Section 6.2), setting
`angleMin l = -θMax` and `angleMax l = θMax` across all branches `l`. -/
noncomputable def withUniformAngleBound (G : Network Bus Gen Branch) (θMax : ℝ) :
    Network Bus Gen Branch :=
  { G with angleMin := fun _ ↦ -θMax, angleMax := fun _ ↦ θMax }

lemma withUniformAngleBound_def (G : Network Bus Gen Branch) (θMax : ℝ) :
    G.withUniformAngleBound θMax = { G with angleMin := fun _ ↦ -θMax, angleMax := fun _ ↦ θMax } :=
  rfl

@[simp, grind =] lemma angleMin_withUniformAngleBound (G : Network Bus Gen Branch) (θMax : ℝ)
    (l : Branch) :
    (G.withUniformAngleBound θMax).angleMin l = -θMax :=
  rfl

@[simp, grind =] lemma angleMax_withUniformAngleBound (G : Network Bus Gen Branch) (θMax : ℝ)
    (l : Branch) :
    (G.withUniformAngleBound θMax).angleMax l = θMax :=
  rfl

/-- Uniform angle-difference modification leaves quadratic generation costs invariant. -/
lemma genQuadCost_withUniformAngleBound (G : Network Bus Gen Branch) [Fintype Gen]
    (θMax : ℝ) (sGen : Gen → ℂ) :
    (G.withUniformAngleBound θMax).genQuadCost sGen = G.genQuadCost sGen :=
  rfl

/-- Uniform angle-difference modification leaves forward branch power flows invariant. -/
lemma branchFlowFrom_withUniformAngleBound (G : Network Bus Gen Branch) (θMax : ℝ)
    (v : Bus → ℂ) (l : Branch) :
    (G.withUniformAngleBound θMax).branchFlowFrom v l = G.branchFlowFrom v l :=
  rfl

/-- Uniform angle-difference modification leaves reverse branch power flows invariant. -/
lemma branchFlowTo_withUniformAngleBound (G : Network Bus Gen Branch) (θMax : ℝ)
    (v : Bus → ℂ) (l : Branch) :
    (G.withUniformAngleBound θMax).branchFlowTo v l = G.branchFlowTo v l :=
  rfl

/-- For the PGLib-OPF default `30° = π / 6` uniform angle difference bound of Section 5.3, all
branches satisfy `-(π / 2) < angleMin l` and `angleMax l < π / 2`. -/
theorem angleBounds_mem_Ioo_pi_div_two_withUniformAngleBound_pi_div_six
    (G : Network Bus Gen Branch) (l : Branch) :
    -(Real.pi / 2) < (G.withUniformAngleBound (Real.pi / 6)).angleMin l ∧
      (G.withUniformAngleBound (Real.pi / 6)).angleMax l < Real.pi / 2 := by
  simp only [angleMin_withUniformAngleBound, angleMax_withUniformAngleBound]
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- **SAD Feasibility Monotonicity**: relaxing a uniform branch angle difference bound from `θ₁` to
`θ₂ ≥ θ₁` preserves AC-OPF feasibility. -/
theorem IsACOPFFeasible.mono_withUniformAngleBound {G : Network Bus Gen Branch} [DecidableEq Bus]
    [Fintype Gen] [Fintype Branch] {θ₁ θ₂ : ℝ} {sGen : Gen → ℂ} {v : Bus → ℂ}
    {sFlow : Branch × Bool → ℂ} (hθ : θ₁ ≤ θ₂)
    (hfeas : (G.withUniformAngleBound θ₁).IsACOPFFeasible sGen v sFlow) :
    (G.withUniformAngleBound θ₂).IsACOPFFeasible sGen v sFlow := by
  rcases hfeas with ⟨href, hgen, hv, hbal, hff, hft, hth, hang⟩
  refine ⟨href, hgen, hv, hbal, hff, hft, hth, fun l ↦ ?_⟩
  have hl := hang l
  simp only [angleMin_withUniformAngleBound, angleMax_withUniformAngleBound] at hl ⊢
  exact ⟨(neg_le_neg hθ).trans hl.1, hl.2.trans hθ⟩

/-- **SAD Objective Set Monotonicity**: for `θ₁ ≤ θ₂`, every AC-OPF cost achievable under uniform
angle bound `θ₁` is achievable under `θ₂`. -/
theorem acopfObjSet_withUniformAngleBound_subset {G : Network Bus Gen Branch} [DecidableEq Bus]
    [Fintype Gen] [Fintype Branch] {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) :
    (G.withUniformAngleBound θ₁).acopfObjSet ⊆ (G.withUniformAngleBound θ₂).acopfObjSet := by
  rintro c ⟨sGen, v, sFlow, hfeas, rfl⟩
  exact ⟨sGen, v, sFlow, hfeas.mono_withUniformAngleBound hθ, rfl⟩

/-- **SAD Optimal Cost Monotonicity (`EReal`)**: tightening the uniform branch angle difference
bound from `θ₂` to `θ₁ ≤ θ₂` never decreases the optimal AC-OPF objective value. -/
theorem acopfOptValEReal_withUniformAngleBound_anti {G : Network Bus Gen Branch} [DecidableEq Bus]
    [Fintype Gen] [Fintype Branch] {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) :
    (G.withUniformAngleBound θ₂).acopfOptValEReal ≤
      (G.withUniformAngleBound θ₁).acopfOptValEReal :=
  sInf_le_sInf (Set.image_mono (G.acopfObjSet_withUniformAngleBound_subset hθ))

/-- **SAD Optimal Cost Monotonicity (`ℝ`)**: when `(G.withUniformAngleBound θ₂).acopfObjSet` is
bounded below and `(G.withUniformAngleBound θ₁).acopfObjSet` is nonempty, `θ₁ ≤ θ₂` implies
`(G.withUniformAngleBound θ₂).acopfOptVal ≤ (G.withUniformAngleBound θ₁).acopfOptVal`. -/
theorem acopfOptVal_withUniformAngleBound_anti {G : Network Bus Gen Branch} [DecidableEq Bus]
    [Fintype Gen] [Fintype Branch] {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂)
    (hbdd : BddBelow (G.withUniformAngleBound θ₂).acopfObjSet)
    (hne : (G.withUniformAngleBound θ₁).acopfObjSet.Nonempty) :
    (G.withUniformAngleBound θ₂).acopfOptVal ≤ (G.withUniformAngleBound θ₁).acopfOptVal :=
  csInf_le_csInf hbdd hne (G.acopfObjSet_withUniformAngleBound_subset hθ)

end CongestedVariants

/-! ### Joint non-vacuity witness on a two-bus passive transmission network -/

section NonVacuityWitness

/-- Concrete two-bus (`Bool`), single-generator (`Unit`), single-branch (`Unit`) passive AC
transmission network with strictly positive impedance, unit nominal transformer, `±30°` angle
difference bounds, and positive active load. -/
noncomputable def twoBusWitnessNetwork : Network Bool Unit Unit where
  refBus := false
  genBus _ := false
  fromBus _ := false
  toBus _ := true
  sDemand i := if i then 0 else 1
  yShunt _ := 0
  vMin _ := 9 / 10
  vMax _ := 11 / 10
  vNom _ := 1
  sGenMin _ := 0
  sGenMax _ := 2
  c2 _ := 1
  c1 _ := 1
  c0 _ := 0
  r _ := 1
  x _ := 1
  bCharge _ := 0
  tapRatio _ := 1
  phaseShift _ := 0
  sMax _ := 1
  angleMin _ := -(Real.pi / 6)
  angleMax _ := Real.pi / 6

/-- **Joint consistency and non-vacuity witness**: `twoBusWitnessNetwork` simultaneously satisfies
all standing physical network hypotheses (`HasNoSelfLoop`, `HasNonzeroImpedance`,
`HasNonzeroTapRatio`, `HasPosVMin`, `HasOrderedVBounds`, `HasNonnegThermalLimits`,
`IsPassiveNetwork`, `HasNonnegQuadCost`) and admits an explicit AC-OPF feasible (hence also
SOC-relaxation feasible) dispatch with strictly positive active generation and zero optimality gap
against its own SOC lower bound. -/
theorem twoBusWitnessNetwork_joint_consistent :
    twoBusWitnessNetwork.HasNoSelfLoop ∧
      twoBusWitnessNetwork.HasNonzeroImpedance ∧
      twoBusWitnessNetwork.HasNonzeroTapRatio ∧
      twoBusWitnessNetwork.HasPosVMin ∧
      twoBusWitnessNetwork.HasOrderedVBounds ∧
      twoBusWitnessNetwork.HasNonnegThermalLimits ∧
      twoBusWitnessNetwork.IsPassiveNetwork ∧
      twoBusWitnessNetwork.HasNonnegQuadCost ∧
      twoBusWitnessNetwork.IsACOPFFeasible (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) ∧
      twoBusWitnessNetwork.IsSOCRelaxationFeasible (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
        (fun _ ↦ 0) := by
  have hT : twoBusWitnessNetwork.branchTransformer () = 1 :=
    twoBusWitnessNetwork.branchTransformer_of_nominal rfl rfl
  have hfeas : twoBusWitnessNetwork.IsACOPFFeasible (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) := by
    rw [isACOPFFeasible_iff]
    refine ⟨Complex.arg_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _
      simp [twoBusWitnessNetwork]
    · intro _
      simp only [twoBusWitnessNetwork, norm_one]
      norm_num
    · intro i
      cases i <;> simp [twoBusWitnessNetwork]
    · rintro ⟨⟩
      rw [branchFlowFrom_apply, hT]
      simp [twoBusWitnessNetwork]
    · rintro ⟨⟩
      rw [branchFlowTo_apply, hT]
      simp [twoBusWitnessNetwork]
    · intro _
      simp [twoBusWitnessNetwork]
    · intro _
      simp only [twoBusWitnessNetwork, star_one, mul_one, Complex.arg_one]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hvpos : twoBusWitnessNetwork.HasPosVMin := fun _ ↦ by
    simp only [twoBusWitnessNetwork]; norm_num
  have hsoc_raw := hfeas.isSOCRelaxationFeasible hvpos.hasNonnegVMin fun _ ↦ by
    simp only [twoBusWitnessNetwork]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  simp only [norm_one, one_pow, star_one, mul_one] at hsoc_raw
  refine ⟨?_, ?_, ?_, hvpos, ?_, ?_, ?_, ?_, hfeas, hsoc_raw⟩
  · rintro ⟨⟩; decide
  · intro _; simp only [twoBusWitnessNetwork]; norm_num
  · intro _; simp only [twoBusWitnessNetwork]; norm_num
  · intro _; simp only [twoBusWitnessNetwork]; norm_num
  · intro _; simp only [twoBusWitnessNetwork]; norm_num
  · refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> simp [twoBusWitnessNetwork]
  · intro _; simp only [twoBusWitnessNetwork]; norm_num

end NonVacuityWitness

end Network

end Papers.arxiv_1908_02788

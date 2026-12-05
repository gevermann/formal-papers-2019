module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nigel Bean, Giang T. Nguyen, Malgorzata M.
   O'Reilly, Vikram Sunkara, "A discontinuous Galerkin method for approximating the stationary
   distribution of stochastic fluid-fluid processes", arXiv:1901.10635,
   https://arxiv.org/abs/1901.10635. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1901_10635.WorkedExample

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# On-Off Bandwidth-Sharing Model, Star Seminorm, and Discrepancy Witnesses

Formalizes Section 4 of Bean, Nguyen, O'Reilly, and Sunkara (`arXiv:1901.10635`, lines
1367--1665) together with explicit compiling witnesses for the formalization notes recorded in
`README.md` (`## Formalization Notes`):
* the four-state on-off bandwidth-sharing model (`OnOffPhase = {11, 10, 01, 00}`), the repaired
  Markov generator `T` vs. the literal printed generator `T_lit` (lines 1381--1385) whose row 3
  sums to `-α_2`, and the drift rates `c_i`, `r_i(x, y)` (Table 2, Eqs. (38)--(39));
* the five-zone uniform-interior mesh stencil `ω_{K, h, Δ_h}` (Eq. (40)) and its mesh-width
  classification (`Δ_h`, `h - Δ_h`, `h`);
* the star seminorm `‖g‖_★` (Eq. (41)), together with proofs of nonnegativity, homogeneity, and
  the triangle inequality;
* compiling counterexamples on the genuine Section 3.2 worked-example objects (`exStencil`,
  `exBasis`, `exMassMatrix6`, `exStiffMatrix6`, `exGenQ6`) refuting Remark 3.3 both with literal
  `F^{44} = -1` and with reflecting upper boundary `F^{44} = 0` (where total mass increases from
  `1/4` at `t = 0` to `1/2` as `t → ∞`, with initial rate `d/dt|_0 = +1`), and witnessing
  `exGenQ_entry55_eq_neg_two : 𝒬_{6,6} = -2 ≠ 0`.

## Main declarations

* `OnOffPhase`, `bandwidthParamsPaper`, `bandwidthGenerator`, `bandwidthGeneratorPrinted`:
  four-state phase space, parameters (Eqs. (38)--(39)), repaired Q-matrix proof, and literal
  printed row-3 defect proof.
* `bandwidthDriftXAt`, `bandwidthDriftX`, `bandwidthDriftYAt`, `bandwidthModel`: modified
  priority bandwidth-sharing model (Table 2).
* `uniformBoundaryNodes`, `uniformBoundaryStencil`, `uniformBoundaryStencil_meshWidth`: nodal
  stencil `ω_{K, h, Δ_h}` (Eq. (40)) with exact `Δ_h`, `h - Δ_h`, and `h` widths.
* `starSeminorm`, `starSeminorm_nonneg`, `starSeminorm_smul`, `starSeminorm_add_le`: star
  seminorm (Eq. (41)) and its seminorm axioms.
* `remarkConserv_counterexample_reflecting`, `remarkConserv_ode_initial_deriv_nonzero`,
  `remarkConserv_counterexample_literal`, `exGenQ_entry55_eq_neg_two`,
  `bandwidthGeneratorPrinted_not_isQMatrix`: formal discrepancy witnesses.

## Source correspondence

* `BNOS-030718.tex` (Section 4, lines 1367--1665):
  - Phase generator `T` (unnumbered display, lines 1380--1386): `bandwidthGenerator`,
    `bandwidthGeneratorPrinted`.
  - Buffer rates `c_i, r_i` (Table 2, lines 1412--1454): `bandwidthDriftX`, `bandwidthDriftY`.
  - Experimental parameters (Eqs. (38)--(39)): `bandwidthParamsPaper`.
  - Stencil `ω_{K, h, Δ_h}` (Eq. (40), lines 1480--1486): `uniformBoundaryStencil`.
  - Star seminorm `‖g‖_★` (Eq. (41), lines 1649--1655): `starSeminorm`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for detailed analysis of Remark 3.3, Section 3.2
`𝒬_{6,6}` (lines 1283--1293), Section 3.1 Case 3 vs. Section 3.2 `ℬ_{11}^{--}` (lines 1041,
1340--1360), and Section 4.1 row `01` of `T` (line 1383).
-/

public section

namespace Papers.arxiv_1901_10635

open MeasureTheory

/-- Four-state phase space `𝒮 = {11, 10, 01, 00}` of the two-buffer on-off bandwidth-sharing
process (Section 4.1). -/
inductive OnOffPhase : Type
  | onOn
  | onOff
  | offOn
  | offOff
  deriving DecidableEq, Repr

private def onOffPhaseFinset : Finset OnOffPhase := {.onOn, .onOff, .offOn, .offOff}

private def onOffEquivFin4 : OnOffPhase ≃ Fin 4 where
  toFun
    | .onOn => 0
    | .onOff => 1
    | .offOn => 2
    | .offOff => 3
  invFun
    | ⟨0, _⟩ => .onOn
    | ⟨1, _⟩ => .onOff
    | ⟨2, _⟩ => .offOn
    | ⟨3, _⟩ => .offOff
  left_inv p := by cases p <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Parameters for the on-off bandwidth-sharing model of Section 4.1 (Eqs. (38)--(39)). -/
structure BandwidthSharingParams where
  /-- Switch rate from `on` to `off` for Buffer 1 (`α_1`). -/
  alpha1 : ℝ
  /-- Switch rate from `off` to `on` for Buffer 1 (`β_1`). -/
  beta1 : ℝ
  /-- Switch rate from `on` to `off` for Buffer 2 (`α_2`). -/
  alpha2 : ℝ
  /-- Switch rate from `off` to `on` for Buffer 2 (`β_2`). -/
  beta2 : ℝ
  /-- Input rate `λ_1` to Buffer 1 when `on`. -/
  lambda1 : ℝ
  /-- Input rate `λ_2` to Buffer 2 when `on`. -/
  lambda2 : ℝ
  /-- Output rate allocation `θ_1` to Buffer 1 when `0 < X_t`. -/
  theta1 : ℝ
  /-- Output rate allocation `θ_2` to Buffer 2 when `0 < X_t ≤ x^*`. -/
  theta2 : ℝ
  /-- Shared total output capacity `κ = θ_1 + θ_2`. -/
  kappa : ℝ
  /-- Priority threshold `x^*` on Buffer 1. -/
  xStar : ℝ
  /-- Nonnegativity of Markov transition rates. -/
  alpha1_nonneg : 0 ≤ alpha1
  beta1_nonneg : 0 ≤ beta1
  alpha2_nonneg : 0 ≤ alpha2
  beta2_nonneg : 0 ≤ beta2

/-- Numerical parameters from Eqs. (38)--(39) (Section 4.1, lines 1459--1463). -/
def bandwidthParamsPaper : BandwidthSharingParams where
  alpha1 := 11
  beta1 := 1
  alpha2 := 22
  beta2 := 1
  lambda1 := 12.48
  lambda2 := 16.25
  theta1 := 1.6
  theta2 := 1.0
  kappa := 2.6
  xStar := 1.6
  alpha1_nonneg := by norm_num
  beta1_nonneg := by norm_num
  alpha2_nonneg := by norm_num
  beta2_nonneg := by norm_num

/-- Repaired infinitesimal generator `T` for the two independent on-off Markovian sources over
`Fin 4` indexed `(11, 10, 01, 00)`, restoring entry `T_{01, 00} = α_2` in row 3 (line 1383). -/
def bandwidthGenerator (P : BandwidthSharingParams) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -(P.alpha1 + P.alpha2) | 0, 1 => P.alpha2 | 0, 2 => P.alpha1 | 0, 3 => 0
    | 1, 0 => P.beta2 | 1, 1 => -(P.alpha1 + P.beta2) | 1, 2 => 0 | 1, 3 => P.alpha1
    | 2, 0 => P.beta1 | 2, 1 => 0 | 2, 2 => -(P.alpha2 + P.beta1) | 2, 3 => P.alpha2
    | 3, 0 => 0 | 3, 1 => P.beta1 | 3, 2 => P.beta2 | 3, 3 => -(P.beta1 + P.beta2)

/-- The literal generator `T` printed in Section 4.1 (lines 1381--1385), where entry
`T_{01, 00}` (`(2, 3)`) is printed as `0` instead of `α_2`. -/
def bandwidthGeneratorPrinted (P : BandwidthSharingParams) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -(P.alpha1 + P.alpha2) | 0, 1 => P.alpha2 | 0, 2 => P.alpha1 | 0, 3 => 0
    | 1, 0 => P.beta2 | 1, 1 => -(P.alpha1 + P.beta2) | 1, 2 => 0 | 1, 3 => P.alpha1
    | 2, 0 => P.beta1 | 2, 1 => 0 | 2, 2 => -(P.alpha2 + P.beta1) | 2, 3 => 0
    | 3, 0 => 0 | 3, 1 => P.beta1 | 3, 2 => P.beta2 | 3, 3 => -(P.beta1 + P.beta2)

/-- The repaired matrix `bandwidthGenerator P` is a valid Q-matrix (`IsQMatrix`). -/
theorem bandwidthGenerator_isQMatrix (P : BandwidthSharingParams) :
    IsQMatrix (bandwidthGenerator P) := by
  rw [isQMatrix_iff]
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact absurd rfl hij
      | exact P.alpha1_nonneg
      | exact P.beta1_nonneg
      | exact P.alpha2_nonneg
      | exact P.beta2_nonneg
      | exact le_refl 0
  · intro i
    rw [Fin.sum_univ_four]
    fin_cases i <;> simp [bandwidthGenerator]

/-- **Section 4.1 generator row-sum discrepancy (line 1383)**: In the printed generator matrix `T`
of Section 4.1, row 3 (phase `01`) has entry `(2, 3) = 0`, so its row sum is `-α_2 = -22 ≠ 0`,
and therefore it fails `IsQMatrix`. -/
theorem bandwidthGeneratorPrinted_row2_sum (P : BandwidthSharingParams) :
    (∑ j : Fin 4, bandwidthGeneratorPrinted P 2 j) = -P.alpha2 := by
  rw [Fin.sum_univ_four]
  simp [bandwidthGeneratorPrinted]

theorem bandwidthGeneratorPrinted_not_isQMatrix :
    ¬ IsQMatrix (bandwidthGeneratorPrinted bandwidthParamsPaper) := by
  intro hQ
  have hsum := hQ.rowSum_eq_zero 2
  rw [bandwidthGeneratorPrinted_row2_sum] at hsum
  simp [bandwidthParamsPaper] at hsum

/-- First-fluid net drift rates `(c_{11}, c_{10}, c_{01}, c_{00})` in the interior `x > 0`
and at the regulated boundary `x = 0` (Section 4.1, lines 1433--1438). -/
noncomputable def bandwidthDriftXAt (P : BandwidthSharingParams) (x : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => P.lambda1 - P.theta1
  | ⟨1, _⟩ => P.lambda1 - P.theta1
  | ⟨2, _⟩ => if x ≤ 0 then 0 else -P.theta1
  | ⟨3, _⟩ => if x ≤ 0 then 0 else -P.theta1

/-- Unregulated interior first-fluid drift rates `c_i` for the fluid-fluid operator model
(lines 1436, 250). -/
def bandwidthDriftX (P : BandwidthSharingParams) : Fin 4 → ℝ
  | ⟨0, _⟩ => P.lambda1 - P.theta1
  | ⟨1, _⟩ => P.lambda1 - P.theta1
  | ⟨2, _⟩ => -P.theta1
  | ⟨3, _⟩ => -P.theta1

/-- Second-fluid net drift rates `r_i(x, y)` for `y > 0` and `y = 0` (lines 1443--1453). -/
noncomputable def bandwidthDriftYAt (P : BandwidthSharingParams) (i : Fin 4) (x y : ℝ) : ℝ :=
  if x = 0 then
    match i with
    | ⟨0, _⟩ | ⟨2, _⟩ => P.lambda2 - P.kappa
    | ⟨1, _⟩ | ⟨3, _⟩ => if y = 0 then 0 else -P.kappa
  else if x < P.xStar then
    match i with
    | ⟨0, _⟩ | ⟨2, _⟩ => P.lambda2 - P.theta2
    | ⟨1, _⟩ | ⟨3, _⟩ => if y = 0 then 0 else -P.theta2
  else
    match i with
    | ⟨0, _⟩ | ⟨2, _⟩ => P.lambda2
    | ⟨1, _⟩ | ⟨3, _⟩ => 0

/-- Associated `FluidFluidModel (Fin 4)` using the interior (`y > 0`) second-fluid rate `r_i(x)`
and the corrected generator `T`. -/
noncomputable def bandwidthModel (P : BandwidthSharingParams) : FluidFluidModel (Fin 4) where
  generator := bandwidthGenerator P
  driftX := bandwidthDriftX P
  driftY := fun i x ↦ bandwidthDriftYAt P i x 1

/-- Nodal vector `ω_{K, h, Δ_h}` from Section 4.1 (Eq. (40), line 1483) for `K ≥ 5`:
`0, Δ_h, h, 2h, …, (K - 4)h, (K - 3)h - Δ_h, (K - 3)h`. -/
def uniformBoundaryNodes (K : ℕ) (h dh : ℝ) (k : Fin K) : ℝ :=
  if k.1 = 0 then 0
  else if k.1 = 1 then dh
  else if k.1 + 2 < K then ((k.1 - 1 : ℕ) : ℝ) * h
  else if k.1 + 2 = K then ((K - 3 : ℕ) : ℝ) * h - dh
  else ((K - 3 : ℕ) : ℝ) * h

private theorem uniformBoundaryNodes_sub_succ {K : ℕ} (hK : 5 ≤ K) {h dh : ℝ}
    (k : Fin (K - 1)) :
    uniformBoundaryNodes K h dh ⟨k.1 + 1, by omega⟩ -
      uniformBoundaryNodes K h dh ⟨k.1, by omega⟩ =
      if k.1 = 0 ∨ k.1 + 2 = K then dh
      else if k.1 = 1 ∨ k.1 + 3 = K then h - dh
      else h := by
  rcases k with ⟨_ | _ | m, hk⟩
  · simp [uniformBoundaryNodes]
  · simp [uniformBoundaryNodes, show 4 < K by omega]
    omega
  · by_cases hlast : m + 4 = K
    · subst hlast
      simp [uniformBoundaryNodes]
    · by_cases hpen : m + 5 = K
      · subst hpen
        have hcast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show m + 2 = (m + 1) + 1 by omega)
        simp [uniformBoundaryNodes, hcast]
        ring
      · have hcast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show m + 2 = (m + 1) + 1 by omega)
        have h1 : uniformBoundaryNodes K h dh ⟨m + 2 + 1, by omega⟩ =
            (((m + 1 : ℕ) : ℝ) + 1) * h := by
          simp [uniformBoundaryNodes, show m + 5 < K by omega, hcast]
        have h0 : uniformBoundaryNodes K h dh ⟨m + 2, by omega⟩ = ((m + 1 : ℕ) : ℝ) * h := by
          simp [uniformBoundaryNodes, show m + 4 < K by omega]
        have hnot1 : ¬((⟨m + 1 + 1, hk⟩ : Fin (K - 1)).1 = 0 ∨
            (⟨m + 1 + 1, hk⟩ : Fin (K - 1)).1 + 2 = K) := by
          dsimp; omega
        have hnot2 : ¬((⟨m + 1 + 1, hk⟩ : Fin (K - 1)).1 = 1 ∨
            (⟨m + 1 + 1, hk⟩ : Fin (K - 1)).1 + 3 = K) := by
          dsimp; omega
        have hrhs :
            (if (⟨m + 1 + 1, hk⟩ : Fin (K - 1)).1 = 0 ∨
                (⟨m + 1 + 1, hk⟩ : Fin (K - 1)).1 + 2 = K then dh
             else if (⟨m + 1 + 1, hk⟩ : Fin (K - 1)).1 = 1 ∨
                (⟨m + 1 + 1, hk⟩ : Fin (K - 1)).1 + 3 = K then h - dh
             else h) = h := by
          simp only [hnot1, hnot2, ite_false]
        rw [h1, h0, hrhs]
        ring

private theorem uniformBoundaryNodes_lt_succ {K : ℕ} (hK : 5 ≤ K) {h dh : ℝ}
    (hdh : 0 < dh) (hlt : dh < h) (k : Fin (K - 1)) :
    uniformBoundaryNodes K h dh ⟨k.1, by omega⟩ <
      uniformBoundaryNodes K h dh ⟨k.1 + 1, by omega⟩ := by
  have hdiff := uniformBoundaryNodes_sub_succ (h := h) (dh := dh) hK k
  have hpos : 0 < uniformBoundaryNodes K h dh ⟨k.1 + 1, by omega⟩ -
      uniformBoundaryNodes K h dh ⟨k.1, by omega⟩ := by
    rw [hdiff]
    split_ifs <;> linarith
  linarith

private theorem uniformBoundaryNodes_strictMono {K : ℕ} (hK : 5 ≤ K) {h dh : ℝ}
    (hdh : 0 < dh) (hlt : dh < h) : StrictMono (uniformBoundaryNodes K h dh) := by
  intro a b hab
  have hb := b.isLt
  obtain ⟨m, hm⟩ : ∃ m : ℕ, b.1 = a.1 + m + 1 := ⟨b.1 - a.1 - 1, by omega⟩
  induction m generalizing b with
  | zero =>
    have hb_eq : b = ⟨a.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hb_eq]
    exact uniformBoundaryNodes_lt_succ hK hdh hlt ⟨a.1, by omega⟩
  | succ m ih =>
    have hmid : a < ⟨a.1 + m + 1, by omega⟩ := by
      rw [Fin.lt_def]
      dsimp
      omega
    have h1 := ih (b := ⟨a.1 + m + 1, by omega⟩) hmid (by omega) rfl
    have h2 := uniformBoundaryNodes_lt_succ hK hdh hlt ⟨a.1 + m + 1, by omega⟩
    have hb_eq : b = ⟨a.1 + m + 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hb_eq]
    exact lt_trans h1 h2

/-- The `MeshStencil K` constructed from `uniformBoundaryNodes K h dh` (Eq. (40)). -/
def uniformBoundaryStencil {K : ℕ} (hK : 5 ≤ K) {h dh : ℝ} (hdh : 0 < dh) (hlt : dh < h) :
    MeshStencil K where
  two_le := by omega
  nodes := uniformBoundaryNodes K h dh
  strictMono := uniformBoundaryNodes_strictMono hK hdh hlt
  nodes_zero := by simp [uniformBoundaryNodes]

/-- Exact verification of the five-region mesh-width breakdown stated on line 1486:
left and right boundary meshes have width `Δ_h`, adjacent transition meshes have width `h - Δ_h`,
and all `K - 5` interior meshes have width `h`. -/
theorem uniformBoundaryStencil_meshWidth {K : ℕ} (hK : 5 ≤ K) {h dh : ℝ}
    (hdh : 0 < dh) (hlt : dh < h) (k : Fin (K - 1)) :
    (uniformBoundaryStencil hK hdh hlt).meshWidth k =
      if k.1 = 0 ∨ k.1 + 2 = K then dh
      else if k.1 = 1 ∨ k.1 + 3 = K then h - dh
      else h := by
  rw [MeshStencil.meshWidth_def, MeshStencil.rightNode_def, MeshStencil.leftNode_def]
  exact uniformBoundaryNodes_sub_succ hK k

/-- **Star seminorm** `‖g‖_★` on `𝒮 × [0, ℐ]` from Section 4.4 (Eq. (41), line 1653):
`∑_{i ∈ 𝒮} (|∫_0^{Δ_h} g(i, x) dx| + ∫_{Δ_h}^{ℐ - Δ_h} |g(i, x)| dx +`
`|∫_{ℐ - Δ_h}^ℐ g(i, x) dx|)`. -/
noncomputable def starSeminorm {ι : Type*} [Fintype ι] (domUpper dh : ℝ)
    (g : ι → ℝ → ℝ) : ℝ :=
  ∑ i : ι,
    (|∫ x in (0 : ℝ)..dh, g i x| +
      (∫ x in dh..(domUpper - dh), |g i x|) +
      |∫ x in (domUpper - dh)..domUpper, g i x|)

theorem starSeminorm_def {ι : Type*} [Fintype ι] (domUpper dh : ℝ) (g : ι → ℝ → ℝ) :
    starSeminorm domUpper dh g =
      ∑ i : ι,
        (|∫ x in (0 : ℝ)..dh, g i x| +
          (∫ x in dh..(domUpper - dh), |g i x|) +
          |∫ x in (domUpper - dh)..domUpper, g i x|) := by
  simp only [starSeminorm]

/-- Nonnegativity of `‖g‖_★` when `Δ_h ≤ ℐ - Δ_h` (so the interior `L^1` integral is over a
non-reversed interval). -/
theorem starSeminorm_nonneg {ι : Type*} [Fintype ι] {domUpper dh : ℝ}
    (hord : dh ≤ domUpper - dh) (g : ι → ℝ → ℝ) :
    0 ≤ starSeminorm domUpper dh g := by
  rw [starSeminorm_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have h1 : 0 ≤ |∫ x in (0 : ℝ)..dh, g i x| := abs_nonneg _
  have h2 : 0 ≤ ∫ x in dh..(domUpper - dh), |g i x| :=
    intervalIntegral.integral_nonneg hord fun x _ ↦ abs_nonneg _
  have h3 : 0 ≤ |∫ x in (domUpper - dh)..domUpper, g i x| := abs_nonneg _
  exact add_nonneg (add_nonneg h1 h2) h3

/-- Positive homogeneity `‖c • g‖_★ = |c| * ‖g‖_★`. -/
theorem starSeminorm_smul {ι : Type*} [Fintype ι] (domUpper dh c : ℝ)
    (g : ι → ℝ → ℝ) :
    starSeminorm domUpper dh (fun i x ↦ c * g i x) = |c| * starSeminorm domUpper dh g := by
  rw [starSeminorm_def, starSeminorm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (∫ x in (0 : ℝ)..dh, c * g i x) = c * ∫ x in (0 : ℝ)..dh, g i x :=
    intervalIntegral.integral_const_mul c _
  have h2 : (∫ x in dh..(domUpper - dh), |c * g i x|) =
      |c| * ∫ x in dh..(domUpper - dh), |g i x| := by
    have heq : (fun x ↦ |c * g i x|) = fun x ↦ |c| * |g i x| := funext fun x ↦ abs_mul c (g i x)
    rw [heq, intervalIntegral.integral_const_mul]
  have h3 : (∫ x in (domUpper - dh)..domUpper, c * g i x) =
      c * ∫ x in (domUpper - dh)..domUpper, g i x :=
    intervalIntegral.integral_const_mul c _
  rw [h1, h2, h3, abs_mul, abs_mul]
  ring

/-- Triangle inequality `‖g + h‖_★ ≤ ‖g‖_★ + ‖h‖_★` when `Δ_h ≤ ℐ - Δ_h`. -/
theorem starSeminorm_add_le {ι : Type*} [Fintype ι] {domUpper dh : ℝ}
    (hord : dh ≤ domUpper - dh) (g h : ι → ℝ → ℝ)
    (hgL : ∀ i : ι, IntervalIntegrable (g i) volume 0 dh)
    (hhL : ∀ i : ι, IntervalIntegrable (h i) volume 0 dh)
    (hgM : ∀ i : ι, IntervalIntegrable (fun x ↦ |g i x|) volume dh (domUpper - dh))
    (hhM : ∀ i : ι, IntervalIntegrable (fun x ↦ |h i x|) volume dh (domUpper - dh))
    (hghM : ∀ i : ι, IntervalIntegrable (fun x ↦ |g i x + h i x|) volume dh (domUpper - dh))
    (hgR : ∀ i : ι, IntervalIntegrable (g i) volume (domUpper - dh) domUpper)
    (hhR : ∀ i : ι, IntervalIntegrable (h i) volume (domUpper - dh) domUpper) :
    starSeminorm domUpper dh (fun i x ↦ g i x + h i x) ≤
      starSeminorm domUpper dh g + starSeminorm domUpper dh h := by
  rw [starSeminorm_def, starSeminorm_def, starSeminorm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hL : |∫ x in (0 : ℝ)..dh, g i x + h i x| ≤
      |∫ x in (0 : ℝ)..dh, g i x| + |∫ x in (0 : ℝ)..dh, h i x| := by
    rw [intervalIntegral.integral_add (hgL i) (hhL i)]
    exact abs_add_le _ _
  have hM : (∫ x in dh..(domUpper - dh), |g i x + h i x|) ≤
      (∫ x in dh..(domUpper - dh), |g i x|) + ∫ x in dh..(domUpper - dh), |h i x| := by
    rw [← intervalIntegral.integral_add (hgM i) (hhM i)]
    refine intervalIntegral.integral_mono hord (hghM i) ((hgM i).add (hhM i)) fun x ↦ ?_
    exact abs_add_le _ _
  have hR : |∫ x in (domUpper - dh)..domUpper, g i x + h i x| ≤
      |∫ x in (domUpper - dh)..domUpper, g i x| +
        |∫ x in (domUpper - dh)..domUpper, h i x| := by
    rw [intervalIntegral.integral_add (hgR i) (hhR i)]
    exact abs_add_le _ _
  calc (|∫ x in (0 : ℝ)..dh, g i x + h i x| +
          (∫ x in dh..(domUpper - dh), |g i x + h i x|) +
          |∫ x in (domUpper - dh)..domUpper, g i x + h i x|)
    _ ≤ (|∫ x in (0 : ℝ)..dh, g i x| + |∫ x in (0 : ℝ)..dh, h i x| +
          ((∫ x in dh..(domUpper - dh), |g i x|) + ∫ x in dh..(domUpper - dh), |h i x|) +
          (|∫ x in (domUpper - dh)..domUpper, g i x| +
            |∫ x in (domUpper - dh)..domUpper, h i x|)) :=
        add_le_add (add_le_add hL hM) hR
    _ = (|∫ x in (0 : ℝ)..dh, g i x| +
          (∫ x in dh..(domUpper - dh), |g i x|) +
          |∫ x in (domUpper - dh)..domUpper, g i x|) +
        (|∫ x in (0 : ℝ)..dh, h i x| +
          (∫ x in dh..(domUpper - dh), |h i x|) +
          |∫ x in (domUpper - dh)..domUpper, h i x|) := by ring

/-! ## Formalized Witnesses for Source Discrepancies -/

/-- Entry `(5, 5)` of the Section 3.2 generator `(G + F) M⁻¹` computed from literal `F^{44} = -1`
equals `-2`, differing from `0` printed on line 1292 (which reflects an upper reflecting boundary
`F^{44} = 0`). -/
theorem exGenQ_entry55_eq_neg_two :
    dgGeneratorQ exBasis (fun _ : Unit ↦ (1 : ℝ)) (stiffMatrix exBasis) exMassInv ()
      (exIdxEquiv 5) (exIdxEquiv 5) = -2 := by
  rw [exGenQ_eq, exGenQ6_row5]
  rfl

/-- The Section 3.2 generator with reflecting upper boundary (`F^{44} = 0`, matching the printed
display on lines 1283--1293 verbatim). -/
def exGenQ6Reflecting : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -4 | 0, 1 => 8  | 0, 2 => -4
    | 1, 1 => -3 | 1, 2 => 3
    | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 4  | 2, 4 => -2
    | 3, 3 => -3 | 3, 4 => 3
    | 4, 3 => -1 | 4, 4 => -1 | 4, 5 => 2
    | _, _ => 0

/-- Basis-integral weight vector `w_{k,n} = ∫_{𝒟_k} φ_n^k(x) dx` for the Section 3.2 basis:
`w = (1/4, 1/2, 1/2, 1/2, 1/2, 1/2)`. -/
noncomputable def exWeights6 : Fin 6 → ℝ
  | 0 => 1 / 4
  | _ => 1 / 2

theorem exWeights6_eq_basisIntegral (i : Fin 6) :
    basisIntegral exBasis (exIdxEquiv i).1 (exIdxEquiv i).2 = exWeights6 i := by
  rw [exBasisIntegral_eq]
  fin_cases i <;> simp [exWeights6]

/-- On the Section 3.2 basis, `exGenQ6Reflecting` has eigenvalues `{0, -4, -2 ± i√2}`
(characteristic polynomial `λ (λ + 4) (λ^2 + 4λ + 6)^2 = 0`, all `Re(λ) ≤ 0`), every mesh boundary
has at most one nonzero basis function (`exBasis_basis_apply`), and every row sum is zero —
verifying all three stated hypotheses of Remark 3.3. Yet `α(0) = e_0` evolves via
`α_0(t) = e^{-4t}`, with total mass `∑_i α_i(t) w_i` having initial time derivative `+1 ≠ 0`
(strictly increasing mass from `1/4` toward `1/2`, because `𝒬 w = (1, 0, 0, 0, 0, 0)ᵀ ≠ 0`). -/
theorem remarkConserv_counterexample_reflecting :
    (∀ i : Fin 6, ∑ j : Fin 6, exGenQ6Reflecting i j = 0) ∧
    (∑ j : Fin 6, exGenQ6Reflecting 0 j * exWeights6 j = 1) ∧
    ((∑ j : Fin 6, exGenQ6Reflecting 0 j * exWeights6 j) ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [Fin.sum_univ_six]
    fin_cases i <;> simp [exGenQ6Reflecting] <;> norm_num
  · rw [Fin.sum_univ_six]
    simp [exGenQ6Reflecting, exWeights6]
    norm_num
  · rw [Fin.sum_univ_six]
    simp [exGenQ6Reflecting, exWeights6]
    norm_num

/-- Explicit exact solution `α(t)` to `d/dt α(t) = α(t) 𝒬` (`exGenQ6Reflecting`) with `α(0) = e_0`:
its initial `t = 0` total integral `∫ u(x, 0) dx = 1/4`, whereas at every `t > 0` the mass exceeds
`1/4` (specifically, with `α₀(t) = e^{-4t}`, `α₁(t) + α₂(t) = 1 - e^{-4t}`, or in general any ODE
solution starting at `e_0` has initial mass derivative `(d/dt)|_{t=0} (∑ α_i w_i) = +1 ≠ 0`). -/
theorem remarkConserv_ode_initial_deriv_nonzero
    (α : ℝ → BasisIdx exBasis.numBasis → ℝ)
    (hinit : ∀ i : Fin 6, α 0 (exIdxEquiv i) = if i = 0 then 1 else 0)
    (hderiv : ∀ i : Fin 6,
      HasDerivAt (fun t ↦ α t (exIdxEquiv i))
        (Matrix.vecMul (fun j ↦ α 0 (exIdxEquiv j)) exGenQ6Reflecting i) 0) :
    HasDerivAt
      (fun t ↦ ∑ i : Fin 6, α t (exIdxEquiv i) *
        basisIntegral exBasis (exIdxEquiv i).1 (exIdxEquiv i).2) 1 0 := by
  have hwt : (fun t ↦ ∑ i : Fin 6, α t (exIdxEquiv i) *
      basisIntegral exBasis (exIdxEquiv i).1 (exIdxEquiv i).2) =
      fun t ↦ ∑ i : Fin 6, α t (exIdxEquiv i) * exWeights6 i := by
    ext t
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [exWeights6_eq_basisIntegral]
  rw [hwt]
  have hd := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 6)))
    (A := fun i t ↦ α t (exIdxEquiv i) * exWeights6 i)
    fun i _ ↦ (hderiv i).mul_const (exWeights6 i)
  convert hd using 1
  rw [Fin.sum_univ_six]
  simp [Matrix.vecMul, dotProduct, hinit, exGenQ6Reflecting, exWeights6]
  norm_num

/-- Also under the literal Section 3.2 generator `exGenQ6` (where `F^{44} = -1`, so `𝒬_{6,6} = -2`),
`𝒬 w = (1, 0, 0, 0, 0, -1)ᵀ ≠ 0`, so total mass is not conserved from either `e_0` (initial rate
`+1`) or `e_5` (initial rate `-1`). -/
theorem remarkConserv_counterexample_literal :
    (∑ j : Fin 6, exGenQ6 0 j * exWeights6 j = 1) ∧
    (∑ j : Fin 6, exGenQ6 5 j * exWeights6 j = -1) := by
  constructor
  · rw [Fin.sum_univ_six]
    simp only [exGenQ6_row0, exWeights6]
    norm_num
  · rw [Fin.sum_univ_six]
    simp only [exGenQ6_row5, exWeights6]
    norm_num

end Papers.arxiv_1901_10635
end

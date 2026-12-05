module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naghmeh Akhavan and James A. Yorke,
   "Population collapse in Elite-dominated societies: A differential equations model without
   differential equations", arXiv:1908.02870v1 (submitted 2019-08-07),
   https://arxiv.org/abs/1908.02870v1.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Downward Mobility HANDY Model and Equilibrium Analysis

This module formalizes Section 9 of Naghmeh Akhavan and James A. Yorke,
*Population collapse in Elite-dominated societies: A differential equations model without
differential equations* (`arXiv:1908.02870v1`, `main.tex`), which
extends the Elite-dominated HANDY model with downward social mobility from Elites to Commoners:

$$\begin{cases}
B_{Env}' = Q(B_{Env}) - H, & B_{Stor}' = H - F - \varepsilon B_{Stor}, \\
C' = G(Z) C + \mu E^2, & E' = G(\kappa Z) E - \mu E^2, \qquad (\mu > 0).
\end{cases}$$

We prove:
1. Nonexistence of strictly positive equilibria with $Z \ge 1$.
2. Exact repaired equilibrium characterization in the $Z < 1, \kappa Z \le 1$ regime (the source's
   `Eq. (9.5)` contains an extraneous `/\rho` factor, `Eq. (9.10)` for $E^e$ omits `1/\rho`, and
   `Eqs. (9.7)–(9.10)` reduce $B_{Env}^e$ to a quadratic whereas the actual equilibrium satisfies a
   cubic equation in $u = 1 - B_{Env}/\lambda$).
3. Characterization of the complementary $Z < 1 < \kappa Z$ regime ($E = \xi_2 / \mu$).
4. Explicit positive equilibrium witness at $(B_{Env}, B_{Stor}, C, E) = (2, 2, 1, 1)$ for valid
   Elite-dominated parameters, and a proof that the Table 1 parameter values admit no positive
   equilibrium in any $(Z, \kappa Z)$ regime.

## Main declarations

* `Papers.arxiv_1908_02870.IsHandyParams`, `Papers.arxiv_1908_02870.IsHandyMobilityParams`,
  `Papers.arxiv_1908_02870.handyQ`, `Papers.arxiv_1908_02870.handyZ`,
  `Papers.arxiv_1908_02870.handyF`, `Papers.arxiv_1908_02870.handyG`,
  `Papers.arxiv_1908_02870.IsDownwardMobilityEq`.
* `Papers.arxiv_1908_02870.not_isDownwardMobilityEq_of_one_le_Z`: nonexistence when $Z \ge 1$.
* `Papers.arxiv_1908_02870.isDownwardMobilityEq_iff_cubic`: repaired `iff` equilibrium
  characterization in the $Z < 1, \kappa Z \le 1$ regime.
* `Papers.arxiv_1908_02870.isDownwardMobilityEq_of_lt_one_lt_kappa_mul`: $Z < 1 < \kappa Z$
  regime equilibrium condition.
* `Papers.arxiv_1908_02870.exists_downwardMobilityEq_witness`,
  `Papers.arxiv_1908_02870.not_exists_isDownwardMobilityEq_table1`.

## Source correspondence

* Section 9 (`lines 828–868`), `Eqs. (9.1)–(9.10)`, Figure 4 (`lines 820–825`),
  Table 1 (`lines 919–940`).

## Formalization Notes

See `README.md` (`## Formalization Notes`) and `ErrataAndDiscussion.lean` for explicit
counterexamples disproving `Eqs. (9.5)` and `(9.7)–(9.10)` as printed, and for the
Figure 4 / Table 1 nonexistence note.
-/

@[expose] public section

namespace Papers.arxiv_1908_02870

section DownwardMobilityDefs

/-- Constant parameter conditions (`Eq. (5.7)`) for the Elite-dominated HANDY model:
$\lambda, \gamma, \varepsilon, \rho, \nu, \sigma > 0$, $\kappa > 1$, and $\xi_1 < 0 < \xi_2$. -/
def IsHandyParams (lam gam eps rho nu sigma kap xi1 xi2 : ℝ) : Prop :=
  0 < lam ∧ 0 < gam ∧ 0 < eps ∧ 0 < rho ∧ 0 < nu ∧ 0 < sigma ∧ 1 < kap ∧ xi1 < 0 ∧ 0 < xi2

/-- Definitional equality for `Papers.arxiv_1908_02870.IsHandyParams`. -/
lemma isHandyParams_def (lam gam eps rho nu sigma kap xi1 xi2 : ℝ) :
    IsHandyParams lam gam eps rho nu sigma kap xi1 xi2 =
      (0 < lam ∧ 0 < gam ∧ 0 < eps ∧ 0 < rho ∧ 0 < nu ∧ 0 < sigma ∧ 1 < kap ∧
        xi1 < 0 ∧ 0 < xi2) := rfl

/-- Parameter conditions for the downward-mobility HANDY model (`Eq. (9.1)`):
`IsHandyParams` together with $\mu > 0$. -/
def IsHandyMobilityParams (lam gam eps rho nu sigma kap xi1 xi2 mu : ℝ) : Prop :=
  IsHandyParams lam gam eps rho nu sigma kap xi1 xi2 ∧ 0 < mu

/-- Definitional equality for `Papers.arxiv_1908_02870.IsHandyMobilityParams`. -/
lemma isHandyMobilityParams_def (lam gam eps rho nu sigma kap xi1 xi2 mu : ℝ) :
    IsHandyMobilityParams lam gam eps rho nu sigma kap xi1 xi2 mu =
      (IsHandyParams lam gam eps rho nu sigma kap xi1 xi2 ∧ 0 < mu) := rfl

/-- Logistic environmental food regeneration rate $Q(B_{Env}) = \gamma B_{Env}(1 - B_{Env}/\lambda)$
(`Eq. (5.2)`). -/
noncomputable def handyQ (gam lam BEnv : ℝ) : ℝ :=
  gam * BEnv * (1 - BEnv / lam)

/-- Definitional equality for `Papers.arxiv_1908_02870.handyQ`. -/
lemma handyQ_def (gam lam BEnv : ℝ) : handyQ gam lam BEnv = gam * BEnv * (1 - BEnv / lam) := rfl

/-- Normalized per-capita stored food supply $Z = (B_{Stor}/\rho) / (C + \kappa E)$
(`Eq. (5.4)`). -/
noncomputable def handyZ (rho kap BStor C E : ℝ) : ℝ :=
  (BStor / rho) / (C + kap * E)

/-- Definitional equality for `Papers.arxiv_1908_02870.handyZ`. -/
lemma handyZ_def (rho kap BStor C E : ℝ) :
    handyZ rho kap BStor C E = (BStor / rho) / (C + kap * E) := rfl

/-- Total food consumption rate $F = \sigma \min(C + \kappa E, B_{Stor}/\rho)$ (`Eq. (5.5)`). -/
noncomputable def handyF (sigma rho kap BStor C E : ℝ) : ℝ :=
  sigma * min (C + kap * E) (BStor / rho)

/-- Definitional equality for `Papers.arxiv_1908_02870.handyF`. -/
lemma handyF_def (sigma rho kap BStor C E : ℝ) :
    handyF sigma rho kap BStor C E = sigma * min (C + kap * E) (BStor / rho) := rfl

/-- Per-capita growth rate function $G(z) = \xi_1 + (\xi_2 - \xi_1)\min(1, z)$ (`Eq. (5.6)`). -/
noncomputable def handyG (xi1 xi2 z : ℝ) : ℝ :=
  xi1 + (xi2 - xi1) * min 1 z

/-- Definitional equality for `Papers.arxiv_1908_02870.handyG`. -/
lemma handyG_def (xi1 xi2 z : ℝ) : handyG xi1 xi2 z = xi1 + (xi2 - xi1) * min 1 z := rfl

/-- Expresses `handyF` in terms of the normalized supply `handyZ` when $C + \kappa E > 0$. -/
lemma handyF_eq_mul_min_one_handyZ {sigma rho kap BStor C E : ℝ}
    (hden : 0 < C + kap * E) :
    handyF sigma rho kap BStor C E =
      sigma * (C + kap * E) * min 1 (handyZ rho kap BStor C E) := by
  rw [handyF_def, handyZ_def, mul_assoc, mul_min_of_nonneg _ _ hden.le, mul_one,
    mul_div_cancel₀ _ hden.ne']

/-- Positive equilibrium condition for the downward-mobility system (`Eq. (9.1)`):
$B_{Env}, B_{Stor}, C, E > 0$ and all four time derivatives vanish. -/
def IsDownwardMobilityEq (lam gam eps rho nu sigma kap xi1 xi2 mu : ℝ)
    (BEnv BStor C E : ℝ) : Prop :=
  0 < BEnv ∧ 0 < BStor ∧ 0 < C ∧ 0 < E ∧
    handyQ gam lam BEnv - nu * BEnv * C = 0 ∧
    nu * BEnv * C - handyF sigma rho kap BStor C E - eps * BStor = 0 ∧
    handyG xi1 xi2 (handyZ rho kap BStor C E) * C + mu * E ^ 2 = 0 ∧
    handyG xi1 xi2 (kap * handyZ rho kap BStor C E) * E - mu * E ^ 2 = 0

/-- Definitional equality for `Papers.arxiv_1908_02870.IsDownwardMobilityEq`. -/
lemma isDownwardMobilityEq_def (lam gam eps rho nu sigma kap xi1 xi2 mu BEnv BStor C E : ℝ) :
    IsDownwardMobilityEq lam gam eps rho nu sigma kap xi1 xi2 mu BEnv BStor C E =
      (0 < BEnv ∧ 0 < BStor ∧ 0 < C ∧ 0 < E ∧
        handyQ gam lam BEnv - nu * BEnv * C = 0 ∧
        nu * BEnv * C - handyF sigma rho kap BStor C E - eps * BStor = 0 ∧
        handyG xi1 xi2 (handyZ rho kap BStor C E) * C + mu * E ^ 2 = 0 ∧
        handyG xi1 xi2 (kap * handyZ rho kap BStor C E) * E - mu * E ^ 2 = 0) := rfl

end DownwardMobilityDefs

section EquilibriumAnalysis

/-- **Nonexistence of downward-mobility equilibria when $Z \ge 1$** (Section 9, lines
846–847): if $Z \ge 1$, then $G(Z) = G(\kappa Z) = \xi_2 > 0$, forcing $\xi_2(C + E) = 0$. -/
theorem not_isDownwardMobilityEq_of_one_le_Z
    {lam gam eps rho nu sigma kap xi1 xi2 mu BEnv BStor C E : ℝ}
    (hp : IsHandyMobilityParams lam gam eps rho nu sigma kap xi1 xi2 mu)
    (hZ : 1 ≤ handyZ rho kap BStor C E) :
    ¬ IsDownwardMobilityEq lam gam eps rho nu sigma kap xi1 xi2 mu BEnv BStor C E := by
  intro heq
  have hkZ : 1 ≤ kap * handyZ rho kap BStor C E := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ kap * handyZ rho kap BStor C E :=
          mul_le_mul hp.1.2.2.2.2.2.2.1.le hZ zero_le_one (by linarith [hp.1.2.2.2.2.2.2.1])
  have hGC : handyG xi1 xi2 (handyZ rho kap BStor C E) = xi2 := by
    rw [handyG_def, min_eq_left hZ]; ring
  have hGE : handyG xi1 xi2 (kap * handyZ rho kap BStor C E) = xi2 := by
    rw [handyG_def, min_eq_left hkZ]; ring
  have hsum : xi2 * (C + E) = 0 := by
    have hc := heq.2.2.2.2.2.2.1
    have he := heq.2.2.2.2.2.2.2
    rw [hGC] at hc; rw [hGE] at he
    linarith
  nlinarith [hp.1.2.2.2.2.2.2.2, heq.2.2.1, heq.2.2.2.1]

private lemma isDownwardMobilityEq_cubic_mp
    {lam gam eps rho nu sigma kap xi1 xi2 mu BEnv BStor C E : ℝ}
    (hp : IsHandyMobilityParams lam gam eps rho nu sigma kap xi1 xi2 mu)
    (hpos : 0 < BEnv ∧ 0 < BStor ∧ 0 < C ∧ 0 < E)
    (h : IsDownwardMobilityEq lam gam eps rho nu sigma kap xi1 xi2 mu BEnv BStor C E ∧
      handyZ rho kap BStor C E < 1 ∧ kap * handyZ rho kap BStor C E ≤ 1) :
    let u := 1 - BEnv / lam
    let A := gam * rho / (sigma + eps * rho)
    let B₀ := gam / nu
    let K₁ := (xi1 - xi2) / xi1 * (gam * lam / (sigma + eps * rho))
    let Ehat := K₁ * (1 - u) - B₀
    0 < u ∧ u < 1 ∧
      C = B₀ * u ∧
      BStor = A * BEnv * u ∧
      E = (xi1 - xi2) / (xi1 * rho) * BStor - C ∧
      xi1 * (1 - kap) * B₀ = mu * u * Ehat * (B₀ + kap * Ehat) ∧
      mu * E ≤ xi2 := by
  rcases hp with ⟨⟨hlam, hgam, heps, hrho, hnu, hsigma, hkap, hxi1, hxi2⟩, hmu⟩
  rcases hpos with ⟨hBEnv, hBStor, hC, hE⟩
  rcases h with ⟨heq, hZ_lt, hkZ_le⟩
  have hden_pos : 0 < C + kap * E := by positivity
  have hse_pos : 0 < sigma + eps * rho := by positivity
  dsimp only
  set u : ℝ := 1 - BEnv / lam
  set A : ℝ := gam * rho / (sigma + eps * rho)
  set B₀ : ℝ := gam / nu
  set K₁ : ℝ := (xi1 - xi2) / xi1 * (gam * lam / (sigma + eps * rho))
  set Ehat : ℝ := K₁ * (1 - u) - B₀
  have hu_BEnv : BEnv = lam * (1 - u) := by dsimp [u]; field_simp [hlam.ne']; ring
  have hq_eq : gam * BEnv * u = nu * BEnv * C := by
    have := heq.2.2.2.2.1; rw [handyQ_def] at this; linarith
  have hC_eq : C = B₀ * u := by
    have h1 : gam * u = nu * C := mul_left_cancel₀ hBEnv.ne' (by linarith)
    dsimp [B₀]; field_simp [hnu.ne']; linarith
  have hu_pos : 0 < u := by
    nlinarith [mul_pos hnu hC, show B₀ * u = C from hC_eq.symm, div_pos hgam hnu]
  have hu_lt : u < 1 := by
    have : 0 < BEnv / lam := div_pos hBEnv hlam
    dsimp [u]; linarith
  have hF_eq : handyF sigma rho kap BStor C E = sigma / rho * BStor := by
    rw [handyF_eq_mul_min_one_handyZ hden_pos, min_eq_right hZ_lt.le, handyZ_def]
    field_simp [hden_pos.ne', hrho.ne']
  have hBStor_eq : BStor = A * BEnv * u := by
    have h1 := heq.2.2.2.2.2.1
    rw [hF_eq] at h1
    have h2 : (sigma / rho + eps) * BStor = gam * BEnv * u := by linarith
    have h3 : (sigma + eps * rho) / rho * BStor = gam * BEnv * u := by
      have heq_coef : (sigma + eps * rho) / rho = sigma / rho + eps := by
        field_simp [hrho.ne']
      rwa [heq_coef]
    dsimp [A]
    field_simp [hse_pos.ne', hrho.ne'] at h3 ⊢
    linarith
  have hGC : handyG xi1 xi2 (handyZ rho kap BStor C E) =
      xi1 + (xi2 - xi1) * handyZ rho kap BStor C E := by
    rw [handyG_def, min_eq_right hZ_lt.le]
  have hGE : handyG xi1 xi2 (kap * handyZ rho kap BStor C E) =
      xi1 + (xi2 - xi1) * (kap * handyZ rho kap BStor C E) := by
    rw [handyG_def, min_eq_right hkZ_le]
  have hsum_G : xi1 * (C + E) + (xi2 - xi1) * (BStor / rho) = 0 := by
    have hc := heq.2.2.2.2.2.2.1
    have he := heq.2.2.2.2.2.2.2
    rw [hGC] at hc; rw [hGE] at he
    have hmul : handyZ rho kap BStor C E * C + kap * handyZ rho kap BStor C E * E =
        BStor / rho := by
      rw [handyZ_def]; field_simp [hden_pos.ne']
    calc xi1 * (C + E) + (xi2 - xi1) * (BStor / rho)
        = xi1 * (C + E) + (xi2 - xi1) *
            (handyZ rho kap BStor C E * C + kap * handyZ rho kap BStor C E * E) := by
            rw [hmul]
      _ = (xi1 + (xi2 - xi1) * handyZ rho kap BStor C E) * C + mu * E ^ 2 +
            ((xi1 + (xi2 - xi1) * (kap * handyZ rho kap BStor C E)) * E - mu * E ^ 2) := by
            ring
      _ = 0 := by rw [hc, he, add_zero]
  have hE_eq : E = (xi1 - xi2) / (xi1 * rho) * BStor - C := by
    have hne : xi1 * rho ≠ 0 := mul_ne_zero hxi1.ne hrho.ne'
    rw [eq_sub_iff_add_eq, div_mul_eq_mul_div, eq_div_iff hne]
    have h1 : xi1 * (C + E) * rho + (xi2 - xi1) * BStor = 0 := by
      have := congrArg (· * rho) hsum_G
      field_simp [hrho.ne'] at this
      linarith
    linarith
  have hE_u : E = u * Ehat := by
    rw [hE_eq, hBStor_eq, hC_eq, hu_BEnv]
    dsimp [Ehat, K₁, A, B₀]
    field_simp [hxi1.ne, hrho.ne', hse_pos.ne', hnu.ne']
  have hGE_simp : handyG xi1 xi2 (kap * handyZ rho kap BStor C E) =
      xi1 * (1 - kap) * C / (C + kap * E) := by
    rw [hGE, handyZ_def]
    have hbr : (xi2 - xi1) * (BStor / rho) = -xi1 * (C + E) := by linarith
    rw [eq_div_iff hden_pos.ne']
    calc (xi1 + (xi2 - xi1) * (kap * (BStor / rho / (C + kap * E)))) * (C + kap * E)
        = xi1 * (C + kap * E) + kap * ((xi2 - xi1) * (BStor / rho)) := by
            field_simp [hden_pos.ne']
      _ = xi1 * (C + kap * E) + kap * (-xi1 * (C + E)) := by rw [hbr]
      _ = xi1 * (1 - kap) * C := by ring
  have hEdot : xi1 * (1 - kap) * C = mu * E * (C + kap * E) := by
    have he := heq.2.2.2.2.2.2.2
    rw [hGE_simp] at he
    have h1 : xi1 * (1 - kap) * C / (C + kap * E) = mu * E := by
      have h2 : (xi1 * (1 - kap) * C / (C + kap * E) - mu * E) * E = 0 := by linarith
      linarith [(mul_eq_zero.mp h2).resolve_right hE.ne']
    exact (div_eq_iff hden_pos.ne').mp h1
  have hcubic : xi1 * (1 - kap) * B₀ = mu * u * Ehat * (B₀ + kap * Ehat) := by
    have h2 : xi1 * (1 - kap) * (B₀ * u) = mu * (u * Ehat) * (B₀ * u + kap * (u * Ehat)) := by
      rwa [← hC_eq, ← hE_u]
    have h3 : (xi1 * (1 - kap) * B₀ - mu * u * Ehat * (B₀ + kap * Ehat)) * u = 0 := by
      linarith [show mu * (u * Ehat) * (B₀ * u + kap * (u * Ehat)) =
        mu * u * Ehat * (B₀ + kap * Ehat) * u by ring]
    linarith [(mul_eq_zero.mp h3).resolve_right hu_pos.ne']
  have hmuE : mu * E ≤ xi2 := by
    have he := heq.2.2.2.2.2.2.2
    have hmu_eq : handyG xi1 xi2 (kap * handyZ rho kap BStor C E) = mu * E := by
      have h2 : (handyG xi1 xi2 (kap * handyZ rho kap BStor C E) - mu * E) * E = 0 := by
        linarith
      linarith [(mul_eq_zero.mp h2).resolve_right hE.ne']
    rw [← hmu_eq, hGE]
    have hkZ_pos : 0 ≤ kap * handyZ rho kap BStor C E := by
      rw [handyZ_def]; positivity
    nlinarith [show 0 < xi2 - xi1 by linarith]
  exact ⟨hu_pos, hu_lt, hC_eq, hBStor_eq, hE_eq, hcubic, hmuE⟩

private lemma isDownwardMobilityEq_cubic_mpr
    {lam gam eps rho nu sigma kap xi1 xi2 mu BEnv BStor C E : ℝ}
    (hp : IsHandyMobilityParams lam gam eps rho nu sigma kap xi1 xi2 mu)
    (hpos : 0 < BEnv ∧ 0 < BStor ∧ 0 < C ∧ 0 < E)
    (h :
      let u := 1 - BEnv / lam
      let A := gam * rho / (sigma + eps * rho)
      let B₀ := gam / nu
      let K₁ := (xi1 - xi2) / xi1 * (gam * lam / (sigma + eps * rho))
      let Ehat := K₁ * (1 - u) - B₀
      0 < u ∧ u < 1 ∧
        C = B₀ * u ∧
        BStor = A * BEnv * u ∧
        E = (xi1 - xi2) / (xi1 * rho) * BStor - C ∧
        xi1 * (1 - kap) * B₀ = mu * u * Ehat * (B₀ + kap * Ehat) ∧
        mu * E ≤ xi2) :
    IsDownwardMobilityEq lam gam eps rho nu sigma kap xi1 xi2 mu BEnv BStor C E ∧
      handyZ rho kap BStor C E < 1 ∧ kap * handyZ rho kap BStor C E ≤ 1 := by
  rcases hp with ⟨⟨hlam, hgam, heps, hrho, hnu, hsigma, hkap, hxi1, hxi2⟩, hmu⟩
  rcases hpos with ⟨hBEnv, hBStor, hC, hE⟩
  have hden_pos : 0 < C + kap * E := by positivity
  have hse_pos : 0 < sigma + eps * rho := by positivity
  dsimp only at h
  rcases h with ⟨hu_pos, hu_lt, hC_eq, hBStor_eq, hE_eq, hcubic, hmuE⟩
  set u : ℝ := 1 - BEnv / lam
  set A : ℝ := gam * rho / (sigma + eps * rho)
  set B₀ : ℝ := gam / nu
  set K₁ : ℝ := (xi1 - xi2) / xi1 * (gam * lam / (sigma + eps * rho))
  set Ehat : ℝ := K₁ * (1 - u) - B₀
  have hu_BEnv : BEnv = lam * (1 - u) := by dsimp [u]; field_simp [hlam.ne']; ring
  have hE_u : E = u * Ehat := by
    rw [hE_eq, hBStor_eq, hC_eq, hu_BEnv]
    dsimp [Ehat, K₁, A, B₀]
    field_simp [hxi1.ne, hrho.ne', hse_pos.ne', hnu.ne']
  have hsum_G : xi1 * (C + E) + (xi2 - xi1) * (BStor / rho) = 0 := by
    rw [hE_eq]
    field_simp [hxi1.ne, hrho.ne']
    ring
  have h2 : xi1 * (1 - kap) * C = mu * E * (C + kap * E) := by
    rw [hC_eq, hE_u]
    calc xi1 * (1 - kap) * (B₀ * u) = (xi1 * (1 - kap) * B₀) * u := by ring
      _ = (mu * u * Ehat * (B₀ + kap * Ehat)) * u := by rw [hcubic]
      _ = mu * (u * Ehat) * (B₀ * u + kap * (u * Ehat)) := by ring
  have hZ_lt : handyZ rho kap BStor C E < 1 := by
    rw [handyZ_def, div_lt_one hden_pos]
    have h1 : (xi2 - xi1) * (BStor / rho) = -xi1 * (C + E) := by linarith
    have h2' : -xi1 * (C + E) < -xi1 * (C + kap * E) :=
      mul_lt_mul_of_pos_left (by nlinarith [mul_lt_mul_of_pos_right hkap hE]) (by linarith)
    have h3 : -xi1 * (C + kap * E) < (xi2 - xi1) * (C + kap * E) := by
      nlinarith [mul_pos hxi2 hden_pos]
    have h4 : (xi2 - xi1) * (BStor / rho) < (xi2 - xi1) * (C + kap * E) :=
      h1 ▸ h2'.trans h3
    exact lt_of_mul_lt_mul_left h4 (by linarith)
  have hkZ_le : kap * handyZ rho kap BStor C E ≤ 1 := by
    rw [handyZ_def]
    have h1 : (xi2 - xi1) * (BStor / rho) = -xi1 * (C + E) := by linarith
    have h3 : (xi2 - xi1) * (C + kap * E - kap * (BStor / rho)) =
        (xi2 - mu * E) * (C + kap * E) := by
      calc (xi2 - xi1) * (C + kap * E - kap * (BStor / rho))
          = (xi2 - xi1) * (C + kap * E) - kap * ((xi2 - xi1) * (BStor / rho)) := by ring
        _ = (xi2 - xi1) * (C + kap * E) - kap * (-xi1 * (C + E)) := by rw [h1]
        _ = xi2 * (C + kap * E) - xi1 * (1 - kap) * C := by ring
        _ = xi2 * (C + kap * E) - mu * E * (C + kap * E) := by rw [h2]
        _ = (xi2 - mu * E) * (C + kap * E) := by ring
    have h4 : 0 ≤ (xi2 - xi1) * (C + kap * E - kap * (BStor / rho)) := by
      rw [h3]; exact mul_nonneg (sub_nonneg.mpr hmuE) hden_pos.le
    have h5 : kap * (BStor / rho) ≤ C + kap * E :=
      sub_nonneg.mp (nonneg_of_mul_nonneg_right h4 (by linarith))
    calc kap * ((BStor / rho) / (C + kap * E)) =
          (kap * (BStor / rho)) / (C + kap * E) := by ring
      _ ≤ 1 := (div_le_one hden_pos).mpr h5
  have hF_eq : handyF sigma rho kap BStor C E = sigma / rho * BStor := by
    rw [handyF_eq_mul_min_one_handyZ hden_pos, min_eq_right hZ_lt.le, handyZ_def]
    field_simp [hden_pos.ne', hrho.ne']
  have hQ_eq : handyQ gam lam BEnv - nu * BEnv * C = 0 := by
    rw [handyQ_def, hC_eq]
    dsimp [u, B₀]
    field_simp [hnu.ne', hlam.ne']
    ring
  have hBStor_dot : nu * BEnv * C - handyF sigma rho kap BStor C E - eps * BStor = 0 := by
    rw [hF_eq, hC_eq, hBStor_eq]
    dsimp [A, B₀]
    field_simp [hnu.ne', hse_pos.ne', hrho.ne']
    ring
  have hGE_val : handyG xi1 xi2 (kap * handyZ rho kap BStor C E) = mu * E := by
    rw [handyG_def, min_eq_right hkZ_le, handyZ_def]
    have hbr : (xi2 - xi1) * (BStor / rho) = -xi1 * (C + E) := by linarith
    calc xi1 + (xi2 - xi1) * (kap * (BStor / rho / (C + kap * E)))
        = (xi1 * (C + kap * E) + kap * ((xi2 - xi1) * (BStor / rho))) / (C + kap * E) := by
            field_simp [hden_pos.ne']
      _ = (xi1 * (C + kap * E) + kap * (-xi1 * (C + E))) / (C + kap * E) := by rw [hbr]
      _ = (xi1 * (1 - kap) * C) / (C + kap * E) := by ring
      _ = (mu * E * (C + kap * E)) / (C + kap * E) := by rw [h2]
      _ = mu * E := mul_div_cancel_right₀ _ hden_pos.ne'
  have hEdot_eq : handyG xi1 xi2 (kap * handyZ rho kap BStor C E) * E - mu * E ^ 2 = 0 := by
    rw [hGE_val]; ring
  have hCdot_eq : handyG xi1 xi2 (handyZ rho kap BStor C E) * C + mu * E ^ 2 = 0 := by
    have hGC_add_GE : handyG xi1 xi2 (handyZ rho kap BStor C E) * C +
        handyG xi1 xi2 (kap * handyZ rho kap BStor C E) * E = 0 := by
      rw [handyG_def, min_eq_right hZ_lt.le, handyG_def, min_eq_right hkZ_le, handyZ_def]
      have heq1 : (xi1 + (xi2 - xi1) * ((BStor / rho) / (C + kap * E))) * C +
          (xi1 + (xi2 - xi1) * (kap * ((BStor / rho) / (C + kap * E)))) * E =
          xi1 * (C + E) + (xi2 - xi1) * (BStor / rho) := by
        field_simp [hden_pos.ne']; ring
      rw [heq1]; exact hsum_G
    linarith
  exact ⟨⟨hBEnv, hBStor, hC, hE, hQ_eq, hBStor_dot, hCdot_eq, hEdot_eq⟩, hZ_lt, hkZ_le⟩

/-- **Repaired equilibrium characterization in the regime $Z < 1, \kappa Z \le 1$**: under
`IsHandyMobilityParams`, a positive state $(B_{Env}, B_{Stor}, C, E)$ with $Z < 1$ and
$\kappa Z \le 1$ is an equilibrium of `Eq. (9.1)` if and only if
$u := 1 - B_{Env}/\lambda \in (0, 1)$, $C = \frac{\gamma}{\nu} u$,
$B_{Stor} = \frac{\gamma \rho}{\sigma + \varepsilon \rho} B_{Env} u$,
$E = \frac{\xi_1 - \xi_2}{\xi_1 \rho} B_{Stor} - C$, the cubic balance
$\xi_1 (1 - \kappa) \frac{\gamma}{\nu} =
\mu u \widehat{E}(u)\left(\frac{\gamma}{\nu} + \kappa \widehat{E}(u)\right)$ holds (where
$\widehat{E}(u) = K_1 (1 - u) - \frac{\gamma}{\nu}$ and
$K_1 = \frac{\xi_1 - \xi_2}{\xi_1} \frac{\gamma \lambda}{\sigma + \varepsilon \rho}$),
and $\mu E \le \xi_2$. -/
theorem isDownwardMobilityEq_iff_cubic
    {lam gam eps rho nu sigma kap xi1 xi2 mu BEnv BStor C E : ℝ}
    (hp : IsHandyMobilityParams lam gam eps rho nu sigma kap xi1 xi2 mu)
    (hpos : 0 < BEnv ∧ 0 < BStor ∧ 0 < C ∧ 0 < E) :
    (IsDownwardMobilityEq lam gam eps rho nu sigma kap xi1 xi2 mu BEnv BStor C E ∧
      handyZ rho kap BStor C E < 1 ∧ kap * handyZ rho kap BStor C E ≤ 1) ↔
    let u := 1 - BEnv / lam
    let A := gam * rho / (sigma + eps * rho)
    let B₀ := gam / nu
    let K₁ := (xi1 - xi2) / xi1 * (gam * lam / (sigma + eps * rho))
    let Ehat := K₁ * (1 - u) - B₀
    0 < u ∧ u < 1 ∧
      C = B₀ * u ∧
      BStor = A * BEnv * u ∧
      E = (xi1 - xi2) / (xi1 * rho) * BStor - C ∧
      xi1 * (1 - kap) * B₀ = mu * u * Ehat * (B₀ + kap * Ehat) ∧
      mu * E ≤ xi2 :=
  ⟨isDownwardMobilityEq_cubic_mp hp hpos, isDownwardMobilityEq_cubic_mpr hp hpos⟩

/-- **Complementary downward-mobility equilibrium regime ($Z < 1 < \kappa Z$)**: any positive
equilibrium with $Z < 1 < \kappa Z$ satisfies $E = \xi_2 / \mu$ and
$(\xi_1 + (\xi_2 - \xi_1) Z) C + \xi_2^2 / \mu = 0$. -/
theorem isDownwardMobilityEq_of_lt_one_lt_kappa_mul
    {lam gam eps rho nu sigma kap xi1 xi2 mu BEnv BStor C E : ℝ}
    (hp : IsHandyMobilityParams lam gam eps rho nu sigma kap xi1 xi2 mu)
    (heq : IsDownwardMobilityEq lam gam eps rho nu sigma kap xi1 xi2 mu BEnv BStor C E)
    (hZ : handyZ rho kap BStor C E < 1) (hkZ : 1 < kap * handyZ rho kap BStor C E) :
    E = xi2 / mu ∧ (xi1 + (xi2 - xi1) * handyZ rho kap BStor C E) * C + xi2 ^ 2 / mu = 0 := by
  have hmu := hp.2
  have hE := heq.2.2.2.1
  have hGE : handyG xi1 xi2 (kap * handyZ rho kap BStor C E) = xi2 := by
    rw [handyG_def, min_eq_left hkZ.le]; ring
  have hEdot : (xi2 - mu * E) * E = 0 := by
    have := heq.2.2.2.2.2.2.2
    rw [hGE] at this
    linarith
  have hE_val : E = xi2 / mu := by
    have h1 := (mul_eq_zero.mp hEdot).resolve_right hE.ne'
    field_simp [hmu.ne']; linarith
  have hGC : handyG xi1 xi2 (handyZ rho kap BStor C E) =
      xi1 + (xi2 - xi1) * handyZ rho kap BStor C E := by
    rw [handyG_def, min_eq_right hZ.le]
  refine ⟨hE_val, ?_⟩
  have hc := heq.2.2.2.2.2.2.1
  rw [hGC] at hc
  calc (xi1 + (xi2 - xi1) * handyZ rho kap BStor C E) * C + xi2 ^ 2 / mu
      = (xi1 + (xi2 - xi1) * handyZ rho kap BStor C E) * C + mu * E ^ 2 := by
          rw [hE_val]; field_simp [hmu.ne']
    _ = 0 := hc

/-! ### 3. Concrete Positive Equilibrium and Table 1 Nonexistence Witnesses -/

/-- **Concrete positive downward-mobility equilibrium witness**: for valid Elite-dominated
parameters $(\lambda, \gamma, \varepsilon, \rho, \nu, \sigma, \kappa, \xi_1, \xi_2, \mu) =
(4, 2, 1/2, 2, 1, 1, 2, -1, 1, 1/3)$, the state $(B_{Env}, B_{Stor}, C, E) = (2, 2, 1, 1)$ is
a genuine positive equilibrium strictly inside the $Z < 1, \kappa Z \le 1$ regime ($Z = 1/3$,
$\kappa Z = 2/3$). -/
theorem exists_downwardMobilityEq_witness :
    IsHandyMobilityParams 4 2 (1 / 2) 2 1 1 2 (-1) 1 (1 / 3) ∧
      IsDownwardMobilityEq 4 2 (1 / 2) 2 1 1 2 (-1) 1 (1 / 3) 2 2 1 1 ∧
      handyZ 2 2 2 1 1 = 1 / 3 ∧ 2 * handyZ 2 2 2 1 1 = 2 / 3 := by
  refine ⟨⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩, by norm_num⟩, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [handyQ_def, handyF_def, handyG_def, handyZ_def]
      norm_num
  · simp only [handyZ_def]; norm_num
  · simp only [handyZ_def]; norm_num

/-- **Table 1 nonexistence of positive downward-mobility equilibria**: for the exact parameter
values listed in Table 1 (`lines 920–940`), the downward-mobility system `Eq. (9.1)`
admits no strictly positive equilibrium in any $(Z, \kappa Z)$ regime. -/
theorem not_exists_isDownwardMobilityEq_table1 :
    ¬ ∃ BEnv BStor C E : ℝ,
      IsDownwardMobilityEq 100 (1 / 100) (1 / 100000) 200 (167 / 10000000) (1 / 2000)
        (3 / 2) (-4 / 100) (2 / 100) (1 / 10000) BEnv BStor C E := by
  rintro ⟨BEnv, BStor, C, E, heq⟩
  have hp : IsHandyMobilityParams 100 (1 / 100) (1 / 100000) 200 (167 / 10000000)
      (1 / 2000) (3 / 2) (-4 / 100) (2 / 100) (1 / 10000) :=
    ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  set Z := handyZ 200 (3 / 2) BStor C E
  rcases le_or_gt 1 Z with hZ_ge | hZ_lt
  · exact not_isDownwardMobilityEq_of_one_le_Z hp hZ_ge heq
  · rcases le_or_gt ((3 / 2 : ℝ) * Z) 1 with hkZ_le | hkZ_gt
    · obtain ⟨hu_pos, hu_lt, hC_eq, hBS_eq, hE_eq, hcubic, -⟩ :=
        (isDownwardMobilityEq_iff_cubic hp ⟨heq.1, heq.2.1, heq.2.2.1, heq.2.2.2.1⟩).1
          ⟨heq, hZ_lt, hkZ_le⟩
      set u : ℝ := 1 - BEnv / 100
      set B₀ : ℝ := (1 / 100 : ℝ) / (167 / 10000000)
      set K₁ : ℝ := (-4 / 100 - 2 / 100) / (-4 / 100) *
        ((1 / 100) * 100 / (1 / 2000 + (1 / 100000) * 200))
      set Ehat : ℝ := K₁ * (1 - u) - B₀
      have hK1 : K₁ = 600 := by dsimp [K₁]; norm_num
      have hB0 : B₀ = 100000 / 167 := by dsimp [B₀]; norm_num
      have hE_u : E = u * Ehat := by
        rw [hE_eq, hBS_eq, hC_eq]
        dsimp [Ehat, K₁, B₀]
        have hu_BE : BEnv = 100 * (1 - u) := by dsimp [u]; ring
        rw [hu_BE]
        norm_num
        ring
      have hEhat_pos : 0 < Ehat := by
        by_contra hle
        have := mul_nonpos_of_nonneg_of_nonpos hu_pos.le (not_lt.mp hle)
        linarith [heq.2.2.2.1, hE_u]
      have hEhat_ub : Ehat ≤ 2 := by
        rw [show Ehat = K₁ * (1 - u) - B₀ from rfl, hK1, hB0]
        nlinarith
      have hu_ub : u < 1 / 200 := by
        have : 0 < 600 * (1 - u) - 100000 / 167 := by
          rw [← hK1, ← hB0]; exact hEhat_pos
        linarith
      have hLHS : 11 < (-4 / 100 : ℝ) * (1 - 3 / 2) * B₀ := by rw [hB0]; norm_num
      have hRHS : (1 / 10000 : ℝ) * u * Ehat * (B₀ + 3 / 2 * Ehat) ≤ 1 := by
        rw [hB0]
        have h1 : (1 / 10000 : ℝ) * u * Ehat ≤ 1 / 10000 * (1 / 200) * 2 := by
          gcongr
        have h2 : (100000 / 167 : ℝ) + 3 / 2 * Ehat ≤ 100000 / 167 + 3 := by linarith
        nlinarith
      linarith
    · obtain ⟨hE_val, _⟩ := isDownwardMobilityEq_of_lt_one_lt_kappa_mul hp heq hZ_lt hkZ_gt
      have hC_pos := heq.2.2.1
      have hE_pos := heq.2.2.2.1
      have hE_num : E = 200 := by rw [hE_val]; norm_num
      have hq_eq : (1 / 100 : ℝ) * BEnv * (1 - BEnv / 100) = (167 / 10000000) * BEnv * C := by
        have := heq.2.2.2.2.1; rw [handyQ_def] at this; linarith
      have hC_eq : C = (100000 / 167 : ℝ) * (1 - BEnv / 100) := by
        have h1 : (1 / 100 : ℝ) * (1 - BEnv / 100) = (167 / 10000000) * C :=
          mul_left_cancel₀ heq.1.ne' (by linarith)
        linarith
      have hden : 0 < C + (3 / 2 : ℝ) * E := by positivity
      have hF_eq : handyF (1 / 2000) 200 (3 / 2) BStor C E = (1 / 400000 : ℝ) * BStor := by
        rw [handyF_eq_mul_min_one_handyZ hden, min_eq_right hZ_lt.le]
        dsimp [Z]
        rw [handyZ_def]
        field_simp [hden.ne']
        ring
      have hBS_eq : BStor = 800 * BEnv * (1 - BEnv / 100) := by
        have h1 := heq.2.2.2.2.2.1
        rw [hF_eq] at h1
        linarith
      have hBS_ub : BStor / 200 ≤ 100 := by
        rw [hBS_eq]
        have hquad : BEnv * (1 - BEnv / 100) ≤ 25 := by
          nlinarith [sq_nonneg (BEnv - 50)]
        nlinarith
      have hkZ_ub : (3 / 2 : ℝ) * Z ≤ 1 / 2 := by
        dsimp [Z]
        rw [handyZ_def, hE_num]
        have hden_ge : (300 : ℝ) ≤ C + 3 / 2 * 200 := by linarith
        have hdiv : (BStor / 200) / (C + 3 / 2 * 200) ≤ 100 / 300 :=
          div_le_div₀ (by positivity) hBS_ub (by norm_num) hden_ge
        linarith
      linarith

end EquilibriumAnalysis

end Papers.arxiv_1908_02870

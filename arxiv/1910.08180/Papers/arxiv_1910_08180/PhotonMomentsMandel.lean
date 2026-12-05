module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sama Arjika, Manuel Calixto, Julio
   Guerrero, "Quantum statistical properties of multiphoton hypergeometric coherent states and
   the discrete circle representation", arXiv:1910.08180 (v1), https://arxiv.org/abs/1910.08180,
   DOI: https://doi.org/10.1063/1.5099683. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_1910_08180.StatisticalProperties

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Photon Moments, Log-Derivative Identities, and $k = 1$ Statistics

This module formalizes the photon-number moment and standard-deviation part of Section III.B
(`arXiv:1910.08180v1`) under standard Lean axioms. Mandel parameters, $k = 1$ monotonicity
criteria, and Appendix C are formalized in `Papers.arxiv_1910_08180.MandelParameter`,
`Papers.arxiv_1910_08180.MonotoneMandel`, and
`Papers.arxiv_1910_08180.NonlinearNumberStatistics`.

## Main declarations

* `Papers.arxiv_1910_08180.kHypercatMeanPhoton`,
  `Papers.arxiv_1910_08180.kHypercatSecondMoment`,
  `Papers.arxiv_1910_08180.kHypercatFactMoment2`,
  `Papers.arxiv_1910_08180.kHypercatPhotonVar`,
  `Papers.arxiv_1910_08180.kHypercatPhotonStd`: photon-number moments, variance, and standard
  deviation of $k$-hypercat states.
* `Papers.arxiv_1910_08180.inner_numberOp_kHypercat`,
  `Papers.arxiv_1910_08180.norm_sq_numberOp_kHypercat`,
  `Papers.arxiv_1910_08180.norm_sq_pMapPow_two_canonicalAnnihilationOp_kHypercat`:
  `BosonicFockSpace` unbounded-operator bridges for `numberOp` and $\hat{a}^2$.
* `Papers.arxiv_1910_08180.kHypercatMeanPhoton_eq_mul_deriv_div`,
  `Papers.arxiv_1910_08180.kHypercatFactMoment2_eq_sq_mul_iteratedDeriv_two_div`: general first
  and second log-derivative identities for ${}_p^k F_q^j(\alpha, \beta; x)$.
* `Papers.arxiv_1910_08180.canonical_kHypercatMeanPhoton`,
  `Papers.arxiv_1910_08180.canonical_kHypercatFactMoment2`,
  `Papers.arxiv_1910_08180.canonical_kHypercatPhotonStd`,
  `Papers.arxiv_1910_08180.perelomov_k1_meanPhoton`,
  `Papers.arxiv_1910_08180.perelomov_k1_photonStd`: canonical modulo-$k$ shifted formulas and
  $k = 1$ Perelomov $SU(1,1)$ closed forms with counterexamples.

## Source correspondence

* Section III.B (Eqs. 34--37, Figures 2--3, lines 584--635, `arXiv:1910.08180v1`):
  `kHypercatMeanPhoton`, `kHypercatSecondMoment`, `kHypercatFactMoment2`, `kHypercatPhotonVar`,
  `kHypercatPhotonStd`, `canonical_kHypercatMeanPhoton`, `perelomov_k1_meanPhoton`,
  `perelomov_k1_photonStd`.

## Formalization notes

* Eqs. (34) and (36)--(37) write unreduced shifts $j + k - 1$ and $j + 2k - 2$ without modulo-$k$
  reduction (`canonical_meanPhoton_ne_unreduced_shift`), and the shifted-$F$ ratio formulas hold
  for canonical ($p = q = 0$) states rather than general $(p, q)$
  (`perelomov_s1_meanPhoton_ne_shifted_ratio`).
* The captions of Figures 2 and 3 swap the $k = 1$ Perelomov $SU(1,1)$ mean photon number
  $\frac{2 s x}{1 - x}$ and standard deviation $\frac{\sqrt{2 s x}}{1 - x}$
  (`perelomov_k1_meanPhoton_ne_fig2_caption`, `perelomov_k1_photonStd_ne_fig3_caption`).
-/

public section
noncomputable section

namespace Papers.arxiv_1910_08180

open Filter Set
open scoped Topology ComplexConjugate BigOperators InnerProductSpace Real

/-! ### 1. Linear Photon Moments, Fock-Space Expectations, and Derivative Identities -/

/-- Mean photon number $\langle \hat{n}\rangle(\alpha, \beta; k, j; x)$ of a $k$-hypercat state,
with the common $x^j$ factor cancelled so $x = 0$ evaluates to $j$. -/
def kHypercatMeanPhoton {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) (x : ℝ) : ℝ :=
  (∑' n : ℕ, ((n * k + j : ℕ) : ℝ) * x ^ (n * k) / hypergeomRho α β (n * k + j)) /
    (∑' n : ℕ, x ^ (n * k) / hypergeomRho α β (n * k + j))

theorem kHypercatMeanPhoton_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) :
    kHypercatMeanPhoton α β k j = fun x ↦
      (∑' n : ℕ, ((n * k + j : ℕ) : ℝ) * x ^ (n * k) / hypergeomRho α β (n * k + j)) /
        (∑' n : ℕ, x ^ (n * k) / hypergeomRho α β (n * k + j)) := by rfl

@[simp, grind =]
theorem kHypercatMeanPhoton_apply {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) (x : ℝ) :
    kHypercatMeanPhoton α β k j x =
      (∑' n : ℕ, ((n * k + j : ℕ) : ℝ) * x ^ (n * k) / hypergeomRho α β (n * k + j)) /
        (∑' n : ℕ, x ^ (n * k) / hypergeomRho α β (n * k + j)) := by rfl

/-- Second photon-number moment $\langle \hat{n}^2\rangle(\alpha, \beta; k, j; x)$. -/
def kHypercatSecondMoment {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) (x : ℝ) : ℝ :=
  (∑' n : ℕ, ((n * k + j : ℕ) : ℝ) ^ 2 * x ^ (n * k) / hypergeomRho α β (n * k + j)) /
    (∑' n : ℕ, x ^ (n * k) / hypergeomRho α β (n * k + j))

theorem kHypercatSecondMoment_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) :
    kHypercatSecondMoment α β k j = fun x ↦
      (∑' n : ℕ, ((n * k + j : ℕ) : ℝ) ^ 2 * x ^ (n * k) / hypergeomRho α β (n * k + j)) /
        (∑' n : ℕ, x ^ (n * k) / hypergeomRho α β (n * k + j)) := by rfl

@[simp, grind =]
theorem kHypercatSecondMoment_apply {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) (x : ℝ) :
    kHypercatSecondMoment α β k j x =
      (∑' n : ℕ, ((n * k + j : ℕ) ^ 2 : ℝ) * x ^ (n * k) / hypergeomRho α β (n * k + j)) /
        (∑' n : ℕ, x ^ (n * k) / hypergeomRho α β (n * k + j)) := by simp [kHypercatSecondMoment]

/-- Second factorial photon moment $\langle \hat{a}^{\dagger 2}\hat{a}^2\rangle =
\langle \hat{n}(\hat{n} - 1)\rangle$ of a $k$-hypercat state. -/
def kHypercatFactMoment2 {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) (x : ℝ) : ℝ :=
  (∑' n : ℕ, ((n * k + j : ℕ) : ℝ) * (((n * k + j : ℕ) : ℝ) - 1) * x ^ (n * k) /
    hypergeomRho α β (n * k + j)) / (∑' n : ℕ, x ^ (n * k) / hypergeomRho α β (n * k + j))

theorem kHypercatFactMoment2_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) :
    kHypercatFactMoment2 α β k j = fun x ↦
      (∑' n : ℕ, ((n * k + j : ℕ) : ℝ) * (((n * k + j : ℕ) : ℝ) - 1) * x ^ (n * k) /
        hypergeomRho α β (n * k + j)) / (∑' n : ℕ, x ^ (n * k) / hypergeomRho α β (n * k + j)) := by
  rfl

@[simp, grind =]
theorem kHypercatFactMoment2_apply {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) (x : ℝ) :
    kHypercatFactMoment2 α β k j x =
      (∑' n : ℕ, ((n * k + j : ℕ) : ℝ) * (((n * k + j : ℕ) : ℝ) - 1) * x ^ (n * k) /
        hypergeomRho α β (n * k + j)) / (∑' n : ℕ, x ^ (n * k) / hypergeomRho α β (n * k + j)) := by
  rfl

/-- Photon-number variance $\sigma_{\hat{n}}^2 =
\langle \hat{n}^2\rangle - \langle \hat{n}\rangle^2$ of a $k$-hypercat state. -/
def kHypercatPhotonVar {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) (x : ℝ) : ℝ :=
  kHypercatSecondMoment α β k j x - (kHypercatMeanPhoton α β k j x) ^ 2

theorem kHypercatPhotonVar_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) :
    kHypercatPhotonVar α β k j = fun x ↦
      kHypercatSecondMoment α β k j x - (kHypercatMeanPhoton α β k j x) ^ 2 := by rfl

@[simp, grind =]
theorem kHypercatPhotonVar_apply {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) (x : ℝ) :
    kHypercatPhotonVar α β k j x =
      kHypercatSecondMoment α β k j x - (kHypercatMeanPhoton α β k j x) ^ 2 := by rfl

/-- Photon-number standard deviation $\sigma_{\hat{n}}(\alpha, \beta; k, j; x)$. -/
def kHypercatPhotonStd {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (kHypercatPhotonVar α β k j x)

theorem kHypercatPhotonStd_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) :
    kHypercatPhotonStd α β k j = fun x ↦ Real.sqrt (kHypercatPhotonVar α β k j x) := by rfl

@[simp, grind =]
theorem kHypercatPhotonStd_apply {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) (x : ℝ) :
    kHypercatPhotonStd α β k j x = Real.sqrt (kHypercatPhotonVar α β k j x) := by rfl

private lemma divMod_inj_mandel {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    Function.Injective (fun n : ℕ ↦ n * k + j) := fun _ _ hab ↦
  Nat.eq_of_mul_eq_mul_right hk (Nat.add_right_cancel hab)

private lemma weighted_tsum_div_eq_div_kHypercatNorm {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ)
    (w : ℕ → ℝ) (k j : ℕ) {x : ℝ} (hx : x ≠ 0 ∨ j = 0) :
    (∑' n : ℕ, w (n * k + j) * x ^ (n * k) / hypergeomRho α β (n * k + j)) /
        (∑' n : ℕ, x ^ (n * k) / hypergeomRho α β (n * k + j)) =
      (∑' n : ℕ, w (n * k + j) * x ^ (n * k + j) / hypergeomRho α β (n * k + j)) /
        kHypercatNorm α β k j x := by
  have hxj : x ^ j ≠ 0 := hx.elim (fun h ↦ pow_ne_zero j h) fun h ↦ by simp [h]
  have hnum : (∑' n : ℕ, w (n * k + j) * x ^ (n * k + j) / hypergeomRho α β (n * k + j)) =
      x ^ j * ∑' n : ℕ, w (n * k + j) * x ^ (n * k) / hypergeomRho α β (n * k + j) := by
    rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by rw [pow_add]; ring
  have hden : kHypercatNorm α β k j x =
      x ^ j * ∑' n : ℕ, x ^ (n * k) / hypergeomRho α β (n * k + j) := by
    rw [kHypercatNorm_def, ← tsum_mul_left]; exact tsum_congr fun n ↦ by rw [pow_add]; ring
  rw [hnum, hden, mul_div_mul_left _ _ hxj]

/-- Uncancelled series ratio formula for `kHypercatMeanPhoton` when $x \ne 0$ or $j = 0$. -/
theorem kHypercatMeanPhoton_eq_div_kHypercatNorm {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ)
    (k j : ℕ) {x : ℝ} (hx : x ≠ 0 ∨ j = 0) :
    kHypercatMeanPhoton α β k j x =
      (∑' n : ℕ, ((n * k + j : ℕ) : ℝ) * x ^ (n * k + j) / hypergeomRho α β (n * k + j)) /
        kHypercatNorm α β k j x :=
  weighted_tsum_div_eq_div_kHypercatNorm α β (fun m ↦ (m : ℝ)) k j hx

/-- Uncancelled series ratio formula for `kHypercatSecondMoment` when $x \ne 0$ or $j = 0$. -/
theorem kHypercatSecondMoment_eq_div_kHypercatNorm {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ)
    (k j : ℕ) {x : ℝ} (hx : x ≠ 0 ∨ j = 0) :
    kHypercatSecondMoment α β k j x =
      (∑' n : ℕ, ((n * k + j : ℕ) : ℝ) ^ 2 * x ^ (n * k + j) / hypergeomRho α β (n * k + j)) /
        kHypercatNorm α β k j x :=
  weighted_tsum_div_eq_div_kHypercatNorm α β (fun m ↦ (m : ℝ) ^ 2) k j hx

/-- Uncancelled series ratio formula for `kHypercatFactMoment2` when $x \ne 0$ or $j = 0$. -/
theorem kHypercatFactMoment2_eq_div_kHypercatNorm {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ)
    (k j : ℕ) {x : ℝ} (hx : x ≠ 0 ∨ j = 0) :
    kHypercatFactMoment2 α β k j x =
      (∑' n : ℕ, ((n * k + j : ℕ) : ℝ) * (((n * k + j : ℕ) : ℝ) - 1) * x ^ (n * k + j) /
        hypergeomRho α β (n * k + j)) / kHypercatNorm α β k j x :=
  weighted_tsum_div_eq_div_kHypercatNorm α β (fun m ↦ (m : ℝ) * ((m : ℝ) - 1)) k j hx

private lemma weighted_tsum_photonDist {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (w : ℕ → ℝ)
    {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {x : ℝ} (hx : x ≠ 0 ∨ j = 0) :
    (∑' n : ℕ, w (n * k + j) * x ^ (n * k) / hypergeomRho α β (n * k + j)) /
        (∑' n : ℕ, x ^ (n * k) / hypergeomRho α β (n * k + j)) =
      ∑' m : ℕ, w m * kHypercatPhotonDist α β k j m x := by
  rw [weighted_tsum_div_eq_div_kHypercatNorm α β w k j hx]
  have hsub : (∑' n : ℕ, w (n * k + j) * kHypercatPhotonDist α β k j (n * k + j) x) =
      (∑' n : ℕ, w (n * k + j) * x ^ (n * k + j) / hypergeomRho α β (n * k + j)) /
        kHypercatNorm α β k j x := by
    rw [div_eq_mul_inv, ← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    have hmod : (n * k + j) % k = j := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjk]
    rw [kHypercatPhotonDist_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h hmod)]
    ring
  rw [← hsub]
  let g : ℕ → ℝ := fun m ↦ w m * kHypercatPhotonDist α β k j m x
  refine Function.Injective.tsum_eq (f := g) (divMod_inj_mandel hk j) fun m hm ↦ ?_
  by_contra hcon
  have hmod : m % k ≠ j := fun h ↦
    hcon ⟨m / k, by dsimp only; rw [mul_comm, ← h, Nat.div_add_mod]⟩
  exact hm (by simp [g, kHypercatPhotonDist_apply, hmod])

/-- Mean photon number as the expectation $\sum_{m=0}^\infty m\,{}_p^k P_q^j(\alpha, \beta; m; x)$
of the photon-number probability distribution. -/
theorem kHypercatMeanPhoton_eq_tsum_photonDist {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ)
    {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {x : ℝ} (hx : x ≠ 0 ∨ j = 0) :
    kHypercatMeanPhoton α β k j x = ∑' m : ℕ, (m : ℝ) * kHypercatPhotonDist α β k j m x :=
  weighted_tsum_photonDist α β (fun m ↦ (m : ℝ)) hk hjk hx

/-- Second photon moment as $\sum_{m=0}^\infty m^2\,{}_p^k P_q^j(\alpha, \beta; m; x)$. -/
theorem kHypercatSecondMoment_eq_tsum_photonDist {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ)
    {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {x : ℝ} (hx : x ≠ 0 ∨ j = 0) :
    kHypercatSecondMoment α β k j x = ∑' m : ℕ, (m : ℝ) ^ 2 * kHypercatPhotonDist α β k j m x :=
  weighted_tsum_photonDist α β (fun m ↦ (m : ℝ) ^ 2) hk hjk hx

/-- Polynomial-weighted summability $\sum_{n=0}^\infty n^d r^n / {}_p\rho_q(n) < \infty$ on the
interior convergence domain via geometric slack. -/
theorem summable_pow_mul_pow_div_hypergeomRho {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) (d : ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : p < q + 1 ∨ (p = q + 1 ∧ r < 1)) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ d * r ^ n / hypergeomRho α β n) := by
  let R : ℝ := if p < q + 1 then r + 1 else (r + 1) / 2
  have hR_pos : 0 < R := by
    dsimp only [R]; split_ifs with h <;> [linarith; linarith [(hr.resolve_left h).2]]
  have hrR : r < R := by
    dsimp only [R]; split_ifs with h <;> [linarith; linarith [(hr.resolve_left h).2]]
  have hR_dom : p < q + 1 ∨ (p = q + 1 ∧ ‖(R : ℂ)‖ < 1) := by
    by_cases h : p < q + 1
    · exact Or.inl h
    · obtain ⟨hpq, hr1⟩ := hr.resolve_left h
      refine Or.inr ⟨hpq, ?_⟩
      rw [Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
      dsimp only [R]; rw [ite_eq_right_iff.mpr fun hc ↦ False.elim (h hc)]; linarith
  have hR_sum : Summable (fun n : ℕ ↦ R ^ n / hypergeomRho α β n) := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hR_pos.le] using
      summable_norm_pow_div_hypergeomRho hα hβ hR_dom
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ d * (r / R) ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one d (div_nonneg hr0 hR_pos.le)
      ((div_lt_one hR_pos).mpr hrR)
  refine Summable.of_norm_bounded_eventually_nat hR_sum ?_
  filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have hrho := hypergeomRho_pos hα hβ n
  rw [Real.norm_of_nonneg
    (div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) d) (pow_nonneg hr0 n)) hrho.le)]
  refine div_le_div_of_nonneg_right ?_ hrho.le
  rw [show (n : ℝ) ^ d * r ^ n = ((n : ℝ) ^ d * (r / R) ^ n) * R ^ n by
    rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero n hR_pos.ne')]]
  nlinarith [pow_pos hR_pos n]

private lemma interior_radius {p q : ℕ} {x : ℝ} (hpq : p < q + 1 ∨ (p = q + 1 ∧ |x| < 1)) :
    ∃ r : ℝ, 0 < r ∧ |x| < r ∧ (p < q + 1 ∨ (p = q + 1 ∧ r < 1)) := by
  by_cases h : p < q + 1
  · exact ⟨|x| + 1, by positivity, by linarith, Or.inl h⟩
  · obtain ⟨heq, hx1⟩ := hpq.resolve_left h
    exact ⟨(|x| + 1) / 2, by linarith [abs_nonneg x], by linarith, Or.inr ⟨heq, by linarith⟩⟩

private lemma summable_subseries_pow_mul {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) (d : ℕ) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {x : ℝ}
    (hpq : p < q + 1 ∨ (p = q + 1 ∧ |x| < 1)) :
    Summable (fun n : ℕ ↦
      ((n * k + j : ℕ) : ℝ) ^ d * x ^ (n * k) / hypergeomRho α β (n * k + j)) := by
  obtain ⟨r, hr_pos, hxr, hr_dom⟩ := interior_radius hpq
  have hparent := (summable_pow_mul_pow_div_hypergeomRho hα hβ d hr_pos.le hr_dom).comp_injective
    (divMod_inj_mandel hk j)
  refine Summable.of_norm_bounded (hparent.mul_left ((r ^ j)⁻¹)) fun n ↦ ?_
  have hrho := hypergeomRho_pos hα hβ (n * k + j)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (n * k + j)), abs_of_pos hrho, abs_pow]
  have hpow : |x| ^ (n * k) ≤ (r ^ j)⁻¹ * r ^ (n * k + j) := by
    rw [pow_add, mul_comm (r ^ (n * k)) (r ^ j), inv_mul_cancel_left₀ (pow_ne_zero j hr_pos.ne')]
    exact pow_le_pow_left₀ (abs_nonneg x) hxr.le (n * k)
  calc
    ((n * k + j : ℕ) : ℝ) ^ d * |x| ^ (n * k) / hypergeomRho α β (n * k + j)
      ≤ ((n * k + j : ℕ) : ℝ) ^ d * ((r ^ j)⁻¹ * r ^ (n * k + j)) /
          hypergeomRho α β (n * k + j) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (pow_nonneg (Nat.cast_nonneg _) d)) hrho.le
    _ = (r ^ j)⁻¹ * (((fun m : ℕ ↦ (m : ℝ) ^ d * r ^ m / hypergeomRho α β m) ∘
          fun n ↦ n * k + j) n) := by dsimp only [Function.comp_apply]; ring

private lemma weighted_ratio_at_zero {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) (w : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    (∑' n : ℕ, w (n * k + j) * (0 : ℝ) ^ (n * k) / hypergeomRho α β (n * k + j)) /
      (∑' n : ℕ, (0 : ℝ) ^ (n * k) / hypergeomRho α β (n * k + j)) = w j := by
  have hnum : (∑' n : ℕ, w (n * k + j) * (0 : ℝ) ^ (n * k) /
      hypergeomRho α β (n * k + j)) = w j / hypergeomRho α β j := by
    rw [tsum_eq_single 0] <;>
      [simp; (intro n hn; simp [zero_pow (Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero hn) hk))])]
  have hden : (∑' n : ℕ, (0 : ℝ) ^ (n * k) / hypergeomRho α β (n * k + j)) =
      1 / hypergeomRho α β j := by
    rw [tsum_eq_single 0] <;>
      [simp; (intro n hn; simp [zero_pow (Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero hn) hk))])]
  rw [hnum, hden, div_div_div_cancel_right₀ (hypergeomRho_pos hα hβ j).ne', div_one]

/-- Value of `kHypercatMeanPhoton` at $x = 0$: $\langle \hat{n}\rangle(\alpha, \beta; k, j; 0) = j$
for positive parameters and $k \ge 1$. -/
theorem kHypercatMeanPhoton_at_zero {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    kHypercatMeanPhoton α β k j 0 = (j : ℝ) :=
  weighted_ratio_at_zero hα hβ (fun m ↦ (m : ℝ)) hk j

/-- Value of `kHypercatSecondMoment` at $x = 0$: $\langle \hat{n}^2\rangle(\alpha, \beta; k, j; 0)
= j^2$. -/
theorem kHypercatSecondMoment_at_zero {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    kHypercatSecondMoment α β k j 0 = (j : ℝ) ^ 2 :=
  weighted_ratio_at_zero hα hβ (fun m ↦ (m : ℝ) ^ 2) hk j

/-- At $x = 0$, the photon-number variance vanishes for every $j$ ($k \ge 1$). -/
theorem kHypercatPhotonVar_at_zero {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    kHypercatPhotonVar α β k j 0 = 0 := by
  rw [kHypercatPhotonVar_apply, kHypercatSecondMoment_at_zero hα hβ hk j,
    kHypercatMeanPhoton_at_zero hα hβ hk j, sub_self]

/-- Normal-ordering decomposition
$\langle \hat{n}^2\rangle = \langle \hat{a}^{\dagger 2}\hat{a}^2\rangle + \langle \hat{n}\rangle$.
-/
theorem kHypercatSecondMoment_eq_factMoment2_add_mean {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {x : ℝ}
    (hpq : p < q + 1 ∨ (p = q + 1 ∧ |x| < 1)) :
    kHypercatSecondMoment α β k j x =
      kHypercatFactMoment2 α β k j x + kHypercatMeanPhoton α β k j x := by
  have hs1 : Summable (fun n : ℕ ↦ ((n * k + j : ℕ) : ℝ) * x ^ (n * k) /
      hypergeomRho α β (n * k + j)) := by simpa using summable_subseries_pow_mul hα hβ 1 hk j hpq
  have hs2 := summable_subseries_pow_mul hα hβ 2 hk j hpq
  have hsf : Summable (fun n : ℕ ↦
      ((n * k + j : ℕ) : ℝ) * (((n * k + j : ℕ) : ℝ) - 1) * x ^ (n * k) /
        hypergeomRho α β (n * k + j)) := (hs2.sub hs1).congr fun n ↦ by ring
  rw [kHypercatSecondMoment_apply, kHypercatFactMoment2_apply, kHypercatMeanPhoton_apply,
    ← add_div, ← hsf.tsum_add hs1]
  exact congrArg (· / _) (tsum_congr fun n ↦ by push_cast; ring)

private lemma summable_pow_photonDist {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) (d : ℕ) {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k)
    {x : ℝ} (hpq : p < q + 1 ∨ (p = q + 1 ∧ |x| < 1)) :
    Summable (fun m : ℕ ↦ (m : ℝ) ^ d * kHypercatPhotonDist α β k j m x) := by
  have hsub : Summable ((fun m : ℕ ↦ (m : ℝ) ^ d * kHypercatPhotonDist α β k j m x) ∘
      fun n : ℕ ↦ n * k + j) := by
    have hs := ((summable_subseries_pow_mul hα hβ d hk j hpq).mul_left (x ^ j)).div_const
      (kHypercatNorm α β k j x)
    refine hs.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    have hmod : (n * k + j) % k = j := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjk]
    rw [kHypercatPhotonDist_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h hmod), pow_add]
    ring
  refine (Function.Injective.summable_iff (divMod_inj_mandel hk j) fun m hm ↦ ?_).mp hsub
  have hmod : m % k ≠ j := fun h ↦
    hm ⟨m / k, by dsimp only; rw [mul_comm, ← h, Nat.div_add_mod]⟩
  simp [kHypercatPhotonDist_apply, hmod]

/-- Centered second-moment representation $\sigma_{\hat{n}}^2 = \sum_{m=0}^\infty
(m - \langle \hat{n}\rangle)^2\,{}_p^k P_q^j(\alpha, \beta; m; x)$. -/
theorem kHypercatPhotonVar_eq_tsum_centered_sq {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {x : ℝ}
    (hx0 : 0 ≤ x) (hpos : 0 < x ∨ j = 0)
    (hpq : p < q + 1 ∨ (p = q + 1 ∧ |x| < 1)) :
    kHypercatPhotonVar α β k j x =
      ∑' m : ℕ, ((m : ℝ) - kHypercatMeanPhoton α β k j x) ^ 2 *
        kHypercatPhotonDist α β k j m x := by
  have hx_ne : x ≠ 0 ∨ j = 0 := hpos.imp ne_of_gt id
  have hsum_norm : Summable (fun n : ℕ ↦ x ^ (n * k + j) / hypergeomRho α β (n * k + j)) := by
    refine ((summable_subseries_pow_mul hα hβ 0 hk j hpq).mul_left (x ^ j)).congr fun n ↦ ?_
    rw [pow_add]; ring
  have hs0 := (hasSum_kHypercatPhotonDist hα hβ hk hjk hx0 hpos hsum_norm).summable
  have hs1 : Summable (fun m : ℕ ↦ (m : ℝ) * kHypercatPhotonDist α β k j m x) := by
    simpa using summable_pow_photonDist hα hβ 1 hk hjk hpq
  have hs2 := summable_pow_photonDist hα hβ 2 hk hjk hpq
  set μ : ℝ := kHypercatMeanPhoton α β k j x
  have hcomb : (∑' m : ℕ, ((m : ℝ) - μ) ^ 2 * kHypercatPhotonDist α β k j m x) =
      (∑' m : ℕ, (m : ℝ) ^ 2 * kHypercatPhotonDist α β k j m x) -
        2 * μ * (∑' m : ℕ, (m : ℝ) * kHypercatPhotonDist α β k j m x) +
        μ ^ 2 * (∑' m : ℕ, kHypercatPhotonDist α β k j m x) := by
    have hts := hs2.tsum_sub (hs1.mul_left (2 * μ))
    have hts2 := (hs2.sub (hs1.mul_left (2 * μ))).tsum_add (hs0.mul_left (μ ^ 2))
    rw [← tsum_mul_left, ← tsum_mul_left, ← hts, ← hts2]
    exact tsum_congr fun m ↦ by ring
  rw [hcomb, ← kHypercatSecondMoment_eq_tsum_photonDist α β hk hjk hx_ne,
    ← kHypercatMeanPhoton_eq_tsum_photonDist α β hk hjk hx_ne,
    tsum_kHypercatPhotonDist_eq_one hα hβ hk hjk hx0 hpos hsum_norm,
    kHypercatPhotonVar_apply]
  dsimp only [μ]; ring

/-- Nonnegativity $\sigma_{\hat{n}}^2 \ge 0$ of `kHypercatPhotonVar` for $x \ge 0$ on the
convergence domain. -/
theorem kHypercatPhotonVar_nonneg {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {x : ℝ}
    (hx0 : 0 ≤ x) (hpq : p < q + 1 ∨ (p = q + 1 ∧ |x| < 1)) :
    0 ≤ kHypercatPhotonVar α β k j x := by
  by_cases hpos : 0 < x ∨ j = 0
  · rw [kHypercatPhotonVar_eq_tsum_centered_sq hα hβ hk hjk hx0 hpos hpq]
    exact tsum_nonneg fun m ↦ mul_nonneg (sq_nonneg _) (kHypercatPhotonDist_nonneg hα hβ k j m hx0)
  · push Not at hpos
    obtain rfl : x = 0 := le_antisymm hpos.1 hx0
    rw [kHypercatPhotonVar_at_zero hα hβ hk j]

private lemma hpq_of_norm_lt {p q : ℕ} {z : ℂ} (hz : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1)) :
    p < q + 1 ∨ (p = q + 1 ∧ |‖z‖ ^ 2| < 1) :=
  hz.imp id fun ⟨heq, hlt⟩ ↦
    ⟨heq, by rwa [abs_of_nonneg (sq_nonneg _), sq_lt_one_iff₀ (norm_nonneg z)]⟩

private lemma summable_kHypercat_of_dom {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {z : ℂ}
    (hz_dom : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1)) :
    Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ (n * k + j) / hypergeomRho α β (n * k + j)) := by
  refine ((summable_subseries_pow_mul hα hβ 0 hk j (hpq_of_norm_lt hz_dom)).mul_left
    ((‖z‖ ^ 2) ^ j)).congr fun n ↦ ?_
  rw [pow_add]; ring

private lemma norm_sq_eq_tsum_fock (φ : BosonicFockSpace) :
    ‖φ‖ ^ 2 = ∑' m : ℕ, ‖φ m‖ ^ 2 := by
  have hre : (⟪φ, φ⟫_ℂ).re = ‖φ‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [← hre, lp.inner_eq_tsum]
  have hterm : ∀ m : ℕ, ⟪φ m, φ m⟫_ℂ = ((‖φ m‖ ^ 2 : ℝ) : ℂ) := fun m ↦ by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  simp_rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]

/-- Every $k$-hypercat on the interior convergence domain belongs to the domain of `numberOp`. -/
theorem kHypercat_mem_numberOp_domain {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {z : ℂ}
    (hz : z ≠ 0 ∨ j = 0) (hz_dom : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1)) :
    kHypercat α β k j z ∈ numberOp.domain := by
  rw [mem_numberOp_domain_iff, memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  have hsum := summable_kHypercat_of_dom hα hβ hk j hz_dom
  refine (summable_pow_photonDist hα hβ 2 hk hjk (hpq_of_norm_lt hz_dom)).congr fun m ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_natCast, mul_pow,
    ← kHypercatPhotonProb_apply, kHypercatPhotonProb_eq_kHypercatPhotonDist hα hβ hk hjk m hz hsum]

/-- Hilbert-space expectation value $\langle z; \alpha, \beta; k, j \mid \hat{n} \mid
z; \alpha, \beta; k, j\rangle = \langle \hat{n}\rangle(\alpha, \beta; k, j; |z|^2)$. -/
theorem inner_numberOp_kHypercat {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {z : ℂ}
    (hz : z ≠ 0 ∨ j = 0) (hz_dom : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1)) :
    ⟪kHypercat α β k j z,
        numberOp ⟨kHypercat α β k j z,
          kHypercat_mem_numberOp_domain hα hβ hk hjk hz hz_dom⟩⟫_ℂ =
      (kHypercatMeanPhoton α β k j (‖z‖ ^ 2) : ℂ) := by
  have hsum := summable_kHypercat_of_dom hα hβ hk j hz_dom
  have hx : ‖z‖ ^ 2 ≠ 0 ∨ j = 0 := hz.imp (fun h ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr h)) id
  rw [lp.inner_eq_tsum, kHypercatMeanPhoton_eq_tsum_photonDist α β hk hjk hx, Complex.ofReal_tsum]
  refine tsum_congr fun m ↦ ?_
  rw [numberOp_apply_coe, RCLike.inner_apply]
  have hmul : (m : ℂ) * kHypercat α β k j z m * starRingEnd ℂ (kHypercat α β k j z m) =
      (m : ℂ) * (starRingEnd ℂ (kHypercat α β k j z m) * kHypercat α β k j z m) := by ring
  rw [hmul, Complex.conj_mul', ← Complex.ofReal_pow, ← kHypercatPhotonProb_apply,
    kHypercatPhotonProb_eq_kHypercatPhotonDist hα hβ hk hjk m hz hsum, Complex.ofReal_mul,
    Complex.ofReal_natCast]

/-- Squared norm $\|\hat{n}|z; \alpha, \beta; k, j\rangle\|^2 =
\langle \hat{n}^2\rangle(\alpha, \beta; k, j; |z|^2)$ on `BosonicFockSpace`. -/
theorem norm_sq_numberOp_kHypercat {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {z : ℂ}
    (hz : z ≠ 0 ∨ j = 0) (hz_dom : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1)) :
    ‖numberOp ⟨kHypercat α β k j z,
        kHypercat_mem_numberOp_domain hα hβ hk hjk hz hz_dom⟩‖ ^ 2 =
      kHypercatSecondMoment α β k j (‖z‖ ^ 2) := by
  have hsum := summable_kHypercat_of_dom hα hβ hk j hz_dom
  have hx : ‖z‖ ^ 2 ≠ 0 ∨ j = 0 := hz.imp (fun h ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr h)) id
  rw [norm_sq_eq_tsum_fock, kHypercatSecondMoment_eq_tsum_photonDist α β hk hjk hx]
  refine tsum_congr fun m ↦ ?_
  rw [numberOp_apply_coe, norm_mul, Complex.norm_natCast, mul_pow, ← kHypercatPhotonProb_apply,
    kHypercatPhotonProb_eq_kHypercatPhotonDist hα hβ hk hjk m hz hsum]

/-- Membership of `kHypercat α β k j z` in the domain of $\hat{a}^2$ on the interior convergence
domain. -/
theorem kHypercat_mem_pMapPow_two_canonicalAnnihilationOp_domain {p q : ℕ} {α : Fin p → ℝ}
    {β : Fin q → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} (hk : 1 ≤ k)
    (hjk : j < k) {z : ℂ} (hz : z ≠ 0 ∨ j = 0)
    (hz_dom : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1)) :
    kHypercat α β k j z ∈ (pMapPow canonicalAnnihilationOp 2).domain := by
  have hsum := summable_kHypercat_of_dom hα hβ hk j hz_dom
  have hpq := hpq_of_norm_lt hz_dom
  have hdom1 : kHypercat α β k j z ∈ canonicalAnnihilationOp.domain := by
    rw [mem_canonicalAnnihilationOp_domain_iff,
      memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
    have hs1 := (summable_pow_photonDist hα hβ 1 hk hjk hpq).comp_injective (add_left_injective 1)
    refine hs1.congr fun m ↦ ?_
    simp only [Function.comp_apply, pow_one, ENNReal.toReal_ofNat, Real.rpow_two, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1), Nat.cast_add, Nat.cast_one,
      ← kHypercatPhotonProb_apply,
      kHypercatPhotonProb_eq_kHypercatPhotonDist hα hβ hk hjk (m + 1) hz hsum]
  rw [show (2 : ℕ) = 1 + 1 from rfl, pMapPow_succ, pMapPow_one, mem_pMapMul_domain_iff]
  refine ⟨hdom1, ?_⟩
  rw [mem_canonicalAnnihilationOp_domain_iff,
    memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  have hs2 := ((summable_pow_photonDist hα hβ 2 hk hjk hpq).sub
    (summable_pow_photonDist hα hβ 1 hk hjk hpq)).comp_injective (add_left_injective 2)
  refine hs2.congr fun m ↦ ?_
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_ofNat, Real.rpow_two, canonicalAnnihilationOp_apply_coe, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1),
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1),
    ← kHypercatPhotonProb_apply,
    kHypercatPhotonProb_eq_kHypercatPhotonDist hα hβ hk hjk (m + 2) hz hsum]
  push_cast; ring

/-- Squared norm $\|\hat{a}^2 |z; \alpha, \beta; k, j\rangle\|^2 =
\langle \hat{a}^{\dagger 2}\hat{a}^2\rangle(\alpha, \beta; k, j; |z|^2)$. -/
theorem norm_sq_pMapPow_two_canonicalAnnihilationOp_kHypercat {p q : ℕ} {α : Fin p → ℝ}
    {β : Fin q → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} (hk : 1 ≤ k)
    (hjk : j < k) {z : ℂ} (hz : z ≠ 0 ∨ j = 0)
    (hz_dom : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1)) :
    ‖pMapPow canonicalAnnihilationOp 2
        ⟨kHypercat α β k j z,
          kHypercat_mem_pMapPow_two_canonicalAnnihilationOp_domain hα hβ hk hjk hz hz_dom⟩‖ ^ 2 =
      kHypercatFactMoment2 α β k j (‖z‖ ^ 2) := by
  have hsum := summable_kHypercat_of_dom hα hβ hk j hz_dom
  have hpq := hpq_of_norm_lt hz_dom
  have hx : ‖z‖ ^ 2 ≠ 0 ∨ j = 0 := hz.imp (fun h ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr h)) id
  let g : ℕ → ℝ := fun l ↦ (l : ℝ) * ((l : ℝ) - 1) * kHypercatPhotonDist α β k j l (‖z‖ ^ 2)
  have hg_sum : Summable g := by
    refine ((summable_pow_photonDist hα hβ 2 hk hjk hpq).sub
      (summable_pow_photonDist hα hβ 1 hk hjk hpq)).congr fun l ↦ ?_
    dsimp only [g]; ring
  have hg_shift : (∑' m : ℕ, g (m + 2)) = ∑' l : ℕ, g l := by
    have hs1 : Summable (fun l : ℕ ↦ g (l + 1)) := hg_sum.comp_injective (add_left_injective 1)
    rw [hg_sum.tsum_eq_zero_add, hs1.tsum_eq_zero_add,
      show g 0 = 0 by simp [g], show g 1 = 0 by simp [g], zero_add, zero_add]
  rw [norm_sq_eq_tsum_fock, kHypercatFactMoment2_apply,
    weighted_tsum_photonDist α β (fun l ↦ (l : ℝ) * ((l : ℝ) - 1)) hk hjk hx]
  change _ = ∑' l : ℕ, g l
  rw [← hg_shift]
  refine tsum_congr fun m ↦ ?_
  have hdom := kHypercat_mem_pMapPow_two_canonicalAnnihilationOp_domain hα hβ hk hjk hz hz_dom
  have hval : (pMapPow canonicalAnnihilationOp 2 ⟨kHypercat α β k j z, hdom⟩) m =
      (Real.sqrt (m + 1) : ℂ) * ((Real.sqrt ((m + 1 : ℕ) + 1) : ℂ) *
        kHypercat α β k j z (m + 2)) := by
    simpa [canonicalAnnihilationOp_def, Finset.prod_range_succ, Nat.add_assoc, mul_assoc] using
      pMapPow_fAnnihilationOp_apply_coe (fun _ ↦ 1) 2 (kHypercat α β k j z) hdom m
  rw [hval, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1),
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1),
    ← kHypercatPhotonProb_apply,
    kHypercatPhotonProb_eq_kHypercatPhotonDist hα hβ hk hjk (m + 2) hz hsum]
  dsimp only [g]; push_cast; ring

private lemma deriv1_term_bound {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) (m : ℕ) {y r : ℝ} (hr_pos : 0 < r) (hy_abs : |y| ≤ r) :
    ‖((m : ℝ) * y ^ (m - 1) / hypergeomRho α β m)‖ ≤
      r⁻¹ * ((m : ℝ) * r ^ m / hypergeomRho α β m) := by
  have hrho := hypergeomRho_pos hα hβ m
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg m), abs_pow,
    abs_of_pos hrho]
  cases m with
  | zero => simp
  | succ l =>
    have hpow : |y| ^ l ≤ r⁻¹ * r ^ (l + 1) := by
      rw [pow_succ, mul_comm (r ^ l) r, inv_mul_cancel_left₀ hr_pos.ne']
      exact pow_le_pow_left₀ (abs_nonneg y) hy_abs l
    calc
      ((l + 1 : ℕ) : ℝ) * |y| ^ l / hypergeomRho α β (l + 1)
        ≤ ((l + 1 : ℕ) : ℝ) * (r⁻¹ * r ^ (l + 1)) / hypergeomRho α β (l + 1) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) hrho.le
      _ = r⁻¹ * (((l + 1 : ℕ) : ℝ) * r ^ (l + 1) / hypergeomRho α β (l + 1)) := by ring

/-- Termwise first derivative of `kHypercatNorm` on the interior convergence domain. -/
theorem hasDerivAt_kHypercatNorm {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {x : ℝ}
    (hpq : p < q + 1 ∨ (p = q + 1 ∧ |x| < 1)) :
    HasDerivAt (kHypercatNorm α β k j)
      (∑' n : ℕ, ((n * k + j : ℕ) : ℝ) * x ^ (n * k + j - 1) / hypergeomRho α β (n * k + j))
      x := by
  obtain ⟨r, hr_pos, hxr, hr_dom⟩ := interior_radius hpq
  have hu : Summable (fun n : ℕ ↦
      r⁻¹ * (((n * k + j : ℕ) : ℝ) * r ^ (n * k + j) / hypergeomRho α β (n * k + j))) := by
    have h1 := (summable_pow_mul_pow_div_hypergeomRho hα hβ 1 hr_pos.le hr_dom).comp_injective
      (divMod_inj_mandel hk j)
    simpa [Function.comp_def] using h1.mul_left r⁻¹
  have hx_mem : x ∈ Ioo (-r) r := abs_lt.mp hxr
  have hg0 : Summable (fun n : ℕ ↦ x ^ (n * k + j) / hypergeomRho α β (n * k + j)) := by
    refine ((summable_subseries_pow_mul hα hβ 0 hk j hpq).mul_left (x ^ j)).congr fun n ↦ ?_
    rw [pow_add]; ring
  have hd := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ)
    (g := fun n y ↦ y ^ (n * k + j) / hypergeomRho α β (n * k + j))
    (g' := fun n y ↦ ((n * k + j : ℕ) : ℝ) * y ^ (n * k + j - 1) /
      hypergeomRho α β (n * k + j))
    hu isOpen_Ioo isPreconnected_Ioo
    (fun n y _ ↦ (hasDerivAt_pow (n * k + j) y).div_const _)
    (fun n y hy ↦ deriv1_term_bound hα hβ (n * k + j) hr_pos (abs_lt.mpr hy).le)
    hx_mem hg0 hx_mem
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ kHypercatNorm_def α β k j y)

/-- Log-derivative formula $\langle \hat{n}\rangle(\alpha, \beta; k, j; x) =
x\,\frac{d}{dx} {}_p^k F_q^j(\alpha, \beta; x) \big/ {}_p^k F_q^j(\alpha, \beta; x)$. -/
theorem kHypercatMeanPhoton_eq_mul_deriv_div {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {x : ℝ}
    (hx : x ≠ 0 ∨ j = 0) (hpq : p < q + 1 ∨ (p = q + 1 ∧ |x| < 1)) :
    kHypercatMeanPhoton α β k j x =
      x * deriv (kHypercatNorm α β k j) x / kHypercatNorm α β k j x := by
  rw [kHypercatMeanPhoton_eq_div_kHypercatNorm α β k j hx,
    (hasDerivAt_kHypercatNorm hα hβ hk j hpq).deriv, ← tsum_mul_left]
  refine congrArg (· / _) (tsum_congr fun n ↦ ?_)
  cases hm : n * k + j with
  | zero => simp
  | succ l => simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring

private lemma deriv2_term_bound {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) (m : ℕ) {y r : ℝ} (hr_pos : 0 < r) (hy_abs : |y| ≤ r) :
    ‖((m : ℝ) * ((m - 1 : ℕ) : ℝ) * y ^ (m - 2) / hypergeomRho α β m)‖ ≤
      (r ^ 2)⁻¹ * ((m : ℝ) ^ 2 * r ^ m / hypergeomRho α β m) := by
  have hrho := hypergeomRho_pos hα hβ m
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m),
    abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_of_pos hrho]
  rcases m with _ | _ | l
  · simp
  · simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, zero_div]
    positivity
  · have hpow : |y| ^ l ≤ (r ^ 2)⁻¹ * r ^ (l + 2) := by
      rw [pow_add, mul_comm (r ^ l) (r ^ 2), inv_mul_cancel_left₀ (pow_ne_zero 2 hr_pos.ne')]
      exact pow_le_pow_left₀ (abs_nonneg y) hy_abs l
    have hcoef : ((l + 2 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ) ≤ ((l + 2 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith
    have h1 : ((l + 2 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ) * |y| ^ l ≤
        ((l + 2 : ℕ) : ℝ) ^ 2 * ((r ^ 2)⁻¹ * r ^ (l + 2)) :=
      mul_le_mul hcoef hpow (pow_nonneg (abs_nonneg y) l) (sq_nonneg _)
    calc
      ((l + 2 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ) * |y| ^ l / hypergeomRho α β (l + 2)
        ≤ ((l + 2 : ℕ) : ℝ) ^ 2 * ((r ^ 2)⁻¹ * r ^ (l + 2)) / hypergeomRho α β (l + 2) :=
          div_le_div_of_nonneg_right h1 hrho.le
      _ = (r ^ 2)⁻¹ * (((l + 2 : ℕ) : ℝ) ^ 2 * r ^ (l + 2) / hypergeomRho α β (l + 2)) := by ring

/-- Termwise second derivative of `kHypercatNorm` on the interior convergence domain. -/
theorem hasDerivAt_deriv_kHypercatNorm {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {x : ℝ}
    (hpq : p < q + 1 ∨ (p = q + 1 ∧ |x| < 1)) :
    HasDerivAt (deriv (kHypercatNorm α β k j))
      (∑' n : ℕ, ((n * k + j : ℕ) : ℝ) * ((n * k + j - 1 : ℕ) : ℝ) * x ^ (n * k + j - 2) /
        hypergeomRho α β (n * k + j)) x := by
  obtain ⟨r, hr_pos, hxr, hr_dom⟩ := interior_radius hpq
  have hu : Summable (fun n : ℕ ↦ (r ^ 2)⁻¹ *
      (((n * k + j : ℕ) : ℝ) ^ 2 * r ^ (n * k + j) / hypergeomRho α β (n * k + j))) := by
    have h2 := (summable_pow_mul_pow_div_hypergeomRho hα hβ 2 hr_pos.le hr_dom).comp_injective
      (divMod_inj_mandel hk j)
    simpa [Function.comp_def] using h2.mul_left (r ^ 2)⁻¹
  have hu1 : Summable (fun n : ℕ ↦
      r⁻¹ * (((n * k + j : ℕ) : ℝ) * r ^ (n * k + j) / hypergeomRho α β (n * k + j))) := by
    have h1 := (summable_pow_mul_pow_div_hypergeomRho hα hβ 1 hr_pos.le hr_dom).comp_injective
      (divMod_inj_mandel hk j)
    simpa [Function.comp_def] using h1.mul_left r⁻¹
  have hx_mem : x ∈ Ioo (-r) r := abs_lt.mp hxr
  have hy_hpq : ∀ {y : ℝ}, y ∈ Ioo (-r) r → p < q + 1 ∨ (p = q + 1 ∧ |y| < 1) := fun hy ↦
    hr_dom.imp id fun ⟨heq, hr1⟩ ↦ ⟨heq, lt_trans (abs_lt.mpr hy) hr1⟩
  have hg0 := Summable.of_norm_bounded hu1 fun n ↦ deriv1_term_bound hα hβ (n * k + j) hr_pos hxr.le
  have hd := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ)
    (g := fun n y ↦ ((n * k + j : ℕ) : ℝ) * y ^ (n * k + j - 1) /
      hypergeomRho α β (n * k + j))
    (g' := fun n y ↦ ((n * k + j : ℕ) : ℝ) * ((n * k + j - 1 : ℕ) : ℝ) *
      y ^ (n * k + j - 2) / hypergeomRho α β (n * k + j))
    hu isOpen_Ioo isPreconnected_Ioo
    (fun n y _ ↦ by
      refine (((hasDerivAt_pow (n * k + j - 1) y).const_mul
        ((n * k + j : ℕ) : ℝ)).div_const _).congr_deriv ?_
      rw [Nat.sub_sub]; ring)
    (fun n y hy ↦ deriv2_term_bound hα hβ (n * k + j) hr_pos (abs_lt.mpr hy).le)
    hx_mem hg0 hx_mem
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx_mem] with y hy
  exact (hasDerivAt_kHypercatNorm hα hβ hk j (hy_hpq hy)).deriv

/-- Second-derivative formula $\langle \hat{a}^{\dagger 2}\hat{a}^2\rangle(\alpha, \beta; k, j; x)
= x^2\,\frac{d^2}{dx^2} {}_p^k F_q^j(\alpha, \beta; x) \big/ {}_p^k F_q^j(\alpha, \beta; x)$. -/
theorem kHypercatFactMoment2_eq_sq_mul_iteratedDeriv_two_div {p q : ℕ} {α : Fin p → ℝ}
    {β : Fin q → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k : ℕ} (hk : 1 ≤ k) (j : ℕ)
    {x : ℝ} (hx : x ≠ 0 ∨ j = 0) (hpq : p < q + 1 ∨ (p = q + 1 ∧ |x| < 1)) :
    kHypercatFactMoment2 α β k j x =
      x ^ 2 * iteratedDeriv 2 (kHypercatNorm α β k j) x / kHypercatNorm α β k j x := by
  rw [kHypercatFactMoment2_eq_div_kHypercatNorm α β k j hx,
    show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    (hasDerivAt_deriv_kHypercatNorm hα hβ hk j hpq).deriv, ← tsum_mul_left]
  refine congrArg (· / _) (tsum_congr fun n ↦ ?_)
  rcases hm : n * k + j with _ | _ | l
  · simp
  · simp
  · simp only [show l + 2 - 1 = l + 1 from rfl, show l + 2 - 2 = l from rfl]
    rw [pow_add x l 2]; push_cast; ring

/-! ### 2. Canonical Shifted-Index Identities, Counterexamples, and $k = 1$ Cases -/

private lemma empty_pos : ∀ i : Fin 0, 0 < (![] : Fin 0 → ℝ) i := fun i ↦ i.elim0

private lemma singleton_pos {a : ℝ} (ha : 0 < a) : ∀ i : Fin 1, 0 < (![a] : Fin 1 → ℝ) i :=
  Fin.forall_fin_one.mpr ha

/-- Cyclic shifted-index derivative identity for canonical ($p = q = 0$) $k$-cat normalizations:
$\frac{d}{dx} {}_0^k F_0^j(\cdot, \cdot; x) = {}_0^k F_0^{(j + k - 1) \bmod k}(\cdot, \cdot; x)$.
-/
theorem deriv_canonical_kHypercatNorm {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) (x : ℝ) :
    deriv (kHypercatNorm (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k j) x =
      kHypercatNorm (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k ((j + k - 1) % k) x := by
  have hpq : 0 < 0 + 1 ∨ (0 = 0 + 1 ∧ |x| < 1) := Or.inl zero_lt_one
  rw [(hasDerivAt_kHypercatNorm empty_pos empty_pos hk j hpq).deriv, kHypercatNorm_def]
  have hfac_cancel : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) * x ^ m / ((m + 1).factorial : ℝ) =
      x ^ m / (m.factorial : ℝ) := fun m ↦ by
    rw [Nat.factorial_succ, Nat.cast_mul,
      mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))]
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · rw [show (0 + k - 1) % k = k - 1 by rw [zero_add, Nat.mod_eq_of_lt (by omega)]]
    obtain ⟨r, hr_pos, hxr, hr_dom⟩ := interior_radius hpq
    have hu1 : Summable (fun n : ℕ ↦ r⁻¹ * (((n * k : ℕ) : ℝ) * r ^ (n * k) /
        hypergeomRho (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) (n * k))) := by
      have h1 := (summable_pow_mul_pow_div_hypergeomRho empty_pos empty_pos 1 hr_pos.le
        hr_dom).comp_injective (divMod_inj_mandel hk 0)
      simpa [Function.comp_def] using h1.mul_left r⁻¹
    have hsum : Summable (fun n : ℕ ↦ ((n * k + 0 : ℕ) : ℝ) * x ^ (n * k + 0 - 1) /
        hypergeomRho (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) (n * k + 0)) := by
      simpa using Summable.of_norm_bounded hu1 fun n ↦
        deriv1_term_bound empty_pos empty_pos (n * k) hr_pos hxr.le
    rw [hsum.tsum_eq_zero_add]
    simp only [Nat.add_zero, Nat.cast_zero, zero_mul, zero_div, zero_add,
      hypergeomRho_empty_empty]
    refine tsum_congr fun n ↦ ?_
    have hidx : (n + 1) * k = (n * k + (k - 1)) + 1 := by
      rw [Nat.add_mul, one_mul]; omega
    rw [hidx, Nat.add_sub_cancel, hfac_cancel]
  · rw [show (j + k - 1) % k = j - 1 by
      rw [show j + k - 1 = (j - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
    simp only [hypergeomRho_empty_empty]
    refine tsum_congr fun n ↦ ?_
    have hidx : n * k + j = (n * k + (j - 1)) + 1 := by omega
    rw [hidx, Nat.add_sub_cancel, hfac_cancel]

/-- Second iterated derivative of canonical $k$-cat normalizations:
$\frac{d^2}{dx^2} {}_0^k F_0^j(\cdot, \cdot; x) =
{}_0^k F_0^{(j + 2k - 2) \bmod k}(\cdot, \cdot; x)$. -/
theorem iteratedDeriv_two_canonical_kHypercatNorm {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) (x : ℝ) :
    iteratedDeriv 2 (kHypercatNorm (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k j) x =
      kHypercatNorm (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k ((j + 2 * k - 2) % k) x := by
  have hd1 : deriv (kHypercatNorm (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k j) =
      kHypercatNorm (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k ((j + k - 1) % k) :=
    funext (deriv_canonical_kHypercatNorm hk hjk)
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1,
    deriv_canonical_kHypercatNorm hk (Nat.mod_lt _ hk)]
  congr 1
  rw [show (j + k - 1) % k + k - 1 = (j + k - 1) % k + (k - 1) by omega, Nat.mod_add_mod,
    show j + k - 1 + (k - 1) = j + 2 * k - 2 by omega]

/-- Canonical ($p = q = 0$) shifted-index formula for `kHypercatMeanPhoton` ($x \ne 0$ or
$j = 0$). -/
theorem canonical_kHypercatMeanPhoton {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {x : ℝ}
    (hx : x ≠ 0 ∨ j = 0) :
    kHypercatMeanPhoton (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k j x =
      x * kHypercatNorm (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k ((j + k - 1) % k) x /
        kHypercatNorm (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k j x := by
  rw [kHypercatMeanPhoton_eq_mul_deriv_div empty_pos empty_pos hk j hx (Or.inl zero_lt_one),
    deriv_canonical_kHypercatNorm hk hjk]

/-- Canonical ($p = q = 0$) shifted-index formula for `kHypercatFactMoment2` ($x \ne 0$ or
$j = 0$). -/
theorem canonical_kHypercatFactMoment2 {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {x : ℝ}
    (hx : x ≠ 0 ∨ j = 0) :
    kHypercatFactMoment2 (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k j x =
      x ^ 2 * kHypercatNorm (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k ((j + 2 * k - 2) % k) x /
        kHypercatNorm (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k j x := by
  rw [kHypercatFactMoment2_eq_sq_mul_iteratedDeriv_two_div empty_pos empty_pos hk j hx
      (Or.inl zero_lt_one),
    iteratedDeriv_two_canonical_kHypercatNorm hk hjk]

/-- Canonical ($p = q = 0$) shifted-index formula for `kHypercatPhotonStd` ($x \ne 0$ or
$j = 0$). -/
theorem canonical_kHypercatPhotonStd {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {x : ℝ}
    (hx : x ≠ 0 ∨ j = 0) :
    kHypercatPhotonStd (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k j x =
      Real.sqrt
        (x ^ 2 * kHypercatNorm (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k ((j + 2 * k - 2) % k) x /
            kHypercatNorm (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k j x +
          x * kHypercatNorm (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k ((j + k - 1) % k) x /
            kHypercatNorm (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k j x -
          (x * kHypercatNorm (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k ((j + k - 1) % k) x /
            kHypercatNorm (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k j x) ^ 2) := by
  rw [kHypercatPhotonStd_apply, kHypercatPhotonVar_apply,
    kHypercatSecondMoment_eq_factMoment2_add_mean empty_pos empty_pos hk j (Or.inl zero_lt_one),
    canonical_kHypercatFactMoment2 hk hjk hx, canonical_kHypercatMeanPhoton hk hjk hx]

/-- Counterexample showing that omitting modulo-$k$ reduction on $j + k - 1$ fails for $1 \le j < k$
($k = 2, j = 1, x = 1$). -/
theorem canonical_meanPhoton_ne_unreduced_shift :
    kHypercatMeanPhoton (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 2 1 1 ≠
      1 * kHypercatNorm (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 2 (1 + 2 - 1) 1 /
        kHypercatNorm (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 2 1 1 := by
  rw [canonical_kHypercatMeanPhoton (by decide) (by decide) (Or.inl one_ne_zero)]
  have h1_sum : Summable (fun n : ℕ ↦ (1 : ℝ) ^ n /
      hypergeomRho (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) n) := by
    simpa using summable_norm_pow_div_hypergeomRho (w := (1 : ℂ))
      empty_pos empty_pos (Or.inl zero_lt_one)
  have hsum : Summable (fun n : ℕ ↦ (1 : ℝ) ^ (n * 2) /
      hypergeomRho (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) (n * 2)) :=
    summable_kHypercatNorm_pos empty_pos empty_pos (by decide : 1 ≤ 2) 0 (by simpa using h1_sum)
  have hdiff : kHypercatNorm (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 2 0 1 =
      1 + kHypercatNorm (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 2 2 1 := by
    rw [kHypercatNorm_def, kHypercatNorm_def]
    simpa [Nat.add_mul] using hsum.tsum_eq_zero_add
  have hden_pos : 0 < kHypercatNorm (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 2 1 1 :=
    kHypercatNorm_pos empty_pos empty_pos (by decide) 1 zero_le_one (Or.inl zero_lt_one) h1_sum
  simp only [show (1 + 2 - 1) % 2 = 0 from rfl, show 1 + 2 - 1 = 2 from rfl, one_mul]
  intro heq
  have hnum_eq := (div_left_inj₀ hden_pos.ne').mp heq
  linarith

private lemma canonical_k1_norm_eq_exp (x : ℝ) :
    kHypercatNorm (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 1 0 x = Real.exp x := by
  rw [kHypercatNorm_one_zero, genHypergeomReal_def, Real.exp_eq_exp_ℝ]
  simp_rw [hypergeomRho_empty_empty]
  exact (NormedSpace.expSeries_div_hasSum_exp x).tsum_eq

/-- Mean photon number $\langle \hat{n}\rangle(\cdot, \cdot; 1, 0; x) = x$ of a canonical coherent
state. -/
theorem canonical_k1_meanPhoton (x : ℝ) :
    kHypercatMeanPhoton (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 1 0 x = x := by
  rw [canonical_kHypercatMeanPhoton le_rfl Nat.zero_lt_one (Or.inr rfl), Nat.mod_one,
    canonical_k1_norm_eq_exp, mul_div_cancel_right₀ _ (Real.exp_ne_zero x)]

/-- Second factorial moment $\langle \hat{a}^{\dagger 2}\hat{a}^2\rangle(\cdot, \cdot; 1, 0; x) =
x^2$ of a canonical coherent state. -/
theorem canonical_k1_factMoment2 (x : ℝ) :
    kHypercatFactMoment2 (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 1 0 x = x ^ 2 := by
  rw [canonical_kHypercatFactMoment2 le_rfl Nat.zero_lt_one (Or.inr rfl), Nat.mod_one,
    canonical_k1_norm_eq_exp, mul_div_cancel_right₀ _ (Real.exp_ne_zero x)]

/-- Photon-number variance $\sigma_{\hat{n}}^2(\cdot, \cdot; 1, 0; x) = x$ of a canonical coherent
state. -/
theorem canonical_k1_photonVar (x : ℝ) :
    kHypercatPhotonVar (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 1 0 x = x := by
  rw [kHypercatPhotonVar_apply,
    kHypercatSecondMoment_eq_factMoment2_add_mean empty_pos empty_pos le_rfl 0 (Or.inl zero_lt_one),
    canonical_k1_factMoment2, canonical_k1_meanPhoton]
  ring

/-- Photon-number standard deviation $\sigma_{\hat{n}}(\cdot, \cdot; 1, 0; x) = \sqrt{x}$ of a
canonical coherent state. -/
theorem canonical_k1_photonStd (x : ℝ) :
    kHypercatPhotonStd (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 1 0 x = Real.sqrt x := by
  rw [kHypercatPhotonStd_apply, canonical_k1_photonVar]

/-- At $x = |z|^2$, the canonical coherent-state photon standard deviation equals $|z|$. -/
theorem canonical_k1_photonStd_norm_sq (z : ℂ) :
    kHypercatPhotonStd (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 1 0 (‖z‖ ^ 2) = ‖z‖ := by
  rw [canonical_k1_photonStd, Real.sqrt_sq (norm_nonneg z)]

private lemma hasDerivAt_one_sub_rpow_mandel {x : ℝ} (hx : x < 1) (p : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (1 - y) ^ p) (-p * (1 - x) ^ (p - 1)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  exact ((Real.hasDerivAt_rpow_const (Or.inl (by linarith : (1 : ℝ) - x ≠ 0))).comp x
    h1).congr_deriv (by ring)

private lemma hasDerivAt_perelomov_k1_norm (s : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (kHypercatNorm ![2 * s] (![] : Fin 0 → ℝ) 1 0)
      (2 * s * (1 - x) ^ (-2 * s - 1)) x := by
  refine ((hasDerivAt_one_sub_rpow_mandel (abs_lt.mp hx).2 (-2 * s)).congr_deriv ?_
    ).congr_of_eventuallyEq ?_
  · ring
  · filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
    rw [kHypercatNorm_one_zero, perelomov_genHypergeomReal_eq_rpow s hy]

private lemma hasDerivAt_deriv_perelomov_k1_norm (s : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (deriv (kHypercatNorm ![2 * s] (![] : Fin 0 → ℝ) 1 0))
      (2 * s * (2 * s + 1) * (1 - x) ^ (-2 * s - 2)) x := by
  refine (((hasDerivAt_one_sub_rpow_mandel (abs_lt.mp hx).2 (-2 * s - 1)).const_mul
    (2 * s)).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [show -2 * s - 1 - 1 = -2 * s - 2 by ring]; ring
  · filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
    exact (hasDerivAt_perelomov_k1_norm s hy).deriv

/-- Mean photon number $\langle \hat{n}\rangle(2s, \cdot; 1, 0; x) = \frac{2s x}{1 - x}$ of a
Perelomov $SU(1,1)$ coherent state ($s > 0$, $0 \le x < 1$). -/
theorem perelomov_k1_meanPhoton {s x : ℝ} (hs : 0 < s) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    kHypercatMeanPhoton ![2 * s] (![] : Fin 0 → ℝ) 1 0 x = 2 * s * x / (1 - x) := by
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith, hx1⟩
  have h1x : 0 < 1 - x := by linarith
  rw [kHypercatMeanPhoton_eq_mul_deriv_div (singleton_pos (by linarith)) empty_pos le_rfl 0
      (Or.inr rfl) (Or.inr ⟨rfl, hx_abs⟩),
    (hasDerivAt_perelomov_k1_norm s hx_abs).deriv, kHypercatNorm_one_zero,
    perelomov_genHypergeomReal_eq_rpow s hx_abs,
    show (1 - x) ^ (-2 * s) = (1 - x) ^ (-2 * s - 1) * (1 - x) by
      rw [← Real.rpow_add_one h1x.ne', sub_add_cancel]]
  have hrp_ne : (1 - x) ^ (-2 * s - 1) ≠ 0 := (Real.rpow_pos_of_pos h1x _).ne'
  field_simp

/-- Non-canonical counterexample showing that the shifted-index ratio
$x\,{}_p^k F_q^{(j + k - 1) \bmod k} / {}_p^k F_q^j$ fails for Perelomov $SU(1,1)$ ($s = 1$,
$k = 1, j = 0, x = 1/2$): the true mean is $2$, whereas the shifted ratio equals $1/2$. -/
theorem perelomov_s1_meanPhoton_ne_shifted_ratio :
    kHypercatMeanPhoton ![2] (![] : Fin 0 → ℝ) 1 0 (1 / 2) = 2 ∧
      (1 / 2 : ℝ) * kHypercatNorm ![2] (![] : Fin 0 → ℝ) 1 0 (1 / 2) /
          kHypercatNorm ![2] (![] : Fin 0 → ℝ) 1 0 (1 / 2) = 1 / 2 ∧
      kHypercatMeanPhoton ![2] (![] : Fin 0 → ℝ) 1 0 (1 / 2) ≠
        (1 / 2 : ℝ) * kHypercatNorm ![2] (![] : Fin 0 → ℝ) 1 0 (1 / 2) /
          kHypercatNorm ![2] (![] : Fin 0 → ℝ) 1 0 (1 / 2) := by
  have hmean : kHypercatMeanPhoton ![2] (![] : Fin 0 → ℝ) 1 0 (1 / 2) = 2 := by
    have h := perelomov_k1_meanPhoton (s := 1) (x := 1 / 2) zero_lt_one (by norm_num) (by norm_num)
    norm_num at h ⊢; exact h
  have hnorm_ne : kHypercatNorm ![2] (![] : Fin 0 → ℝ) 1 0 (1 / 2) ≠ 0 := by
    rw [kHypercatNorm_one_zero,
      show (![2] : Fin 1 → ℝ) = ![2 * 1] by norm_num,
      perelomov_genHypergeomReal_eq_rpow 1 (by norm_num)]
    exact (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hrat : (1 / 2 : ℝ) * kHypercatNorm ![2] (![] : Fin 0 → ℝ) 1 0 (1 / 2) /
      kHypercatNorm ![2] (![] : Fin 0 → ℝ) 1 0 (1 / 2) = 1 / 2 :=
    mul_div_cancel_right₀ _ hnorm_ne
  exact ⟨hmean, hrat, by rw [hmean, hrat]; norm_num⟩

/-- Counterexample to the swapped Perelomov $k = 1$ mean-photon formula at $2s = 2$, $x = 1/3$:
$\langle \hat{n}\rangle(2, \cdot; 1, 0; 1/3) = 1 \ne \sqrt{\frac{2(1/3)}{(1/3 - 1)^2}}$. -/
theorem perelomov_k1_meanPhoton_ne_fig2_caption :
    kHypercatMeanPhoton ![2] (![] : Fin 0 → ℝ) 1 0 (1 / 3) = 1 ∧
      kHypercatMeanPhoton ![2] (![] : Fin 0 → ℝ) 1 0 (1 / 3) ≠
        Real.sqrt (2 * (1 / 3 : ℝ) / ((1 / 3 : ℝ) - 1) ^ 2) := by
  have hmean : kHypercatMeanPhoton ![2] (![] : Fin 0 → ℝ) 1 0 (1 / 3) = 1 := by
    have h := perelomov_k1_meanPhoton (s := 1) (x := 1 / 3) zero_lt_one (by norm_num) (by norm_num)
    norm_num at h ⊢; exact h
  refine ⟨hmean, ?_⟩
  rw [hmean]
  intro heq
  have hsq := congrArg (· ^ 2) heq
  rw [Real.sq_sqrt (by positivity)] at hsq
  norm_num at hsq

/-- Second factorial moment $\langle \hat{a}^{\dagger 2}\hat{a}^2\rangle(2s, \cdot; 1, 0; x) =
\frac{2s(2s + 1) x^2}{(1 - x)^2}$ of a Perelomov $SU(1,1)$ coherent state ($s > 0$,
$0 \le x < 1$). -/
theorem perelomov_k1_factMoment2 {s x : ℝ} (hs : 0 < s) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    kHypercatFactMoment2 ![2 * s] (![] : Fin 0 → ℝ) 1 0 x =
      2 * s * (2 * s + 1) * x ^ 2 / (1 - x) ^ 2 := by
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith, hx1⟩
  have h1x : 0 < 1 - x := by linarith
  rw [kHypercatFactMoment2_eq_sq_mul_iteratedDeriv_two_div (singleton_pos (by linarith)) empty_pos
      le_rfl 0 (Or.inr rfl) (Or.inr ⟨rfl, hx_abs⟩),
    show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    (hasDerivAt_deriv_perelomov_k1_norm s hx_abs).deriv, kHypercatNorm_one_zero,
    perelomov_genHypergeomReal_eq_rpow s hx_abs,
    show (1 - x) ^ (-2 * s) = (1 - x) ^ (-2 * s - 2) * (1 - x) ^ 2 by
      rw [sq, ← mul_assoc, ← Real.rpow_add_one h1x.ne', ← Real.rpow_add_one h1x.ne']
      congr 1; ring]
  have hrp_ne : (1 - x) ^ (-2 * s - 2) ≠ 0 := (Real.rpow_pos_of_pos h1x _).ne'
  field_simp

/-- Photon-number variance $\sigma_{\hat{n}}^2(2s, \cdot; 1, 0; x) = \frac{2s x}{(1 - x)^2}$ of a
Perelomov $SU(1,1)$ coherent state ($s > 0$, $0 \le x < 1$). -/
theorem perelomov_k1_photonVar {s x : ℝ} (hs : 0 < s) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    kHypercatPhotonVar ![2 * s] (![] : Fin 0 → ℝ) 1 0 x = 2 * s * x / (1 - x) ^ 2 := by
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith, hx1⟩
  have h1x : 1 - x ≠ 0 := by linarith
  rw [kHypercatPhotonVar_apply,
    kHypercatSecondMoment_eq_factMoment2_add_mean (singleton_pos (by linarith)) empty_pos le_rfl 0
      (Or.inr ⟨rfl, hx_abs⟩),
    perelomov_k1_factMoment2 hs hx0 hx1, perelomov_k1_meanPhoton hs hx0 hx1]
  field_simp; ring

/-- Photon-number standard deviation $\sigma_{\hat{n}}(2s, \cdot; 1, 0; x) =
\frac{\sqrt{2s x}}{1 - x} = \sqrt{\frac{2s x}{(x - 1)^2}}$ of a Perelomov $SU(1,1)$ coherent state
($s > 0$, $0 \le x < 1$). -/
theorem perelomov_k1_photonStd {s x : ℝ} (hs : 0 < s) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    kHypercatPhotonStd ![2 * s] (![] : Fin 0 → ℝ) 1 0 x =
        Real.sqrt (2 * s * x / (x - 1) ^ 2) ∧
      kHypercatPhotonStd ![2 * s] (![] : Fin 0 → ℝ) 1 0 x = Real.sqrt (2 * s * x) / (1 - x) := by
  rw [kHypercatPhotonStd_apply, perelomov_k1_photonVar hs hx0 hx1]
  refine ⟨by congr 2; ring, ?_⟩
  rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by linarith : 0 ≤ 1 - x)]

/-- Counterexample to the swapped Perelomov $k = 1$ standard-deviation formula at $2s = 6$,
$x = 1/2$: $\sigma_{\hat{n}}(6, \cdot; 1, 0; 1/2) = 2\sqrt{3} \ne 6 = \frac{6(1/2)}{1 - 1/2}$. -/
theorem perelomov_k1_photonStd_ne_fig3_caption :
    kHypercatPhotonStd ![6] (![] : Fin 0 → ℝ) 1 0 (1 / 2) = 2 * Real.sqrt 3 ∧
      kHypercatPhotonStd ![6] (![] : Fin 0 → ℝ) 1 0 (1 / 2) ≠
        6 * (1 / 2 : ℝ) / (1 - (1 / 2 : ℝ)) := by
  have hstd : kHypercatPhotonStd ![6] (![] : Fin 0 → ℝ) 1 0 (1 / 2) = 2 * Real.sqrt 3 := by
    have h := (perelomov_k1_photonStd (s := 3) (x := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num)).2
    norm_num at h ⊢; linarith
  refine ⟨hstd, ?_⟩
  rw [hstd]
  intro heq
  have hsq := congrArg (· ^ 2) heq
  norm_num [mul_pow] at hsq

end Papers.arxiv_1910_08180
end

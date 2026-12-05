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
public import Papers.arxiv_1910_08180.KHypercatAppendixB
public import Papers.arxiv_1910_08180.KHypercatStates

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Photon Number Distributions and Low-Photon Projector Inflection Points

This module formalizes the first part of Section III.B of Arjika--Calixto--Guerrero
(`arXiv:1910.08180v1`): photon-number detection probabilities of $k$-hypercat states, canonical,
Perelomov $SU(1,1)$, and Susskind--Glogower specializations, small-amplitude convergence to number
states, the low-photon projector $\Pi_k$, its symbol $\Pi_k(\alpha, \beta; x)$, and exact
inflection points $z_c^2$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1910_08180.kHypercatPhotonProb`,
  `Papers.arxiv_1910_08180.kHypercatPhotonDist`,
  `Papers.arxiv_1910_08180.kHypercatPhotonProb_eq_kHypercatPhotonDist`,
  `Papers.arxiv_1910_08180.hasSum_kHypercatPhotonDist`,
  `Papers.arxiv_1910_08180.tendsto_kHypercatPhotonDist_nhdsGT_zero`,
  `Papers.arxiv_1910_08180.tendsto_norm_kHypercat_sub_phase_fockKet`.
* `Papers.arxiv_1910_08180.canonical_kHypercatPhotonDist`,
  `Papers.arxiv_1910_08180.perelomov_kHypercatPhotonDist`,
  `Papers.arxiv_1910_08180.susskindGlogower_kHypercatPhotonDist`,
  `Papers.arxiv_1910_08180.susskindGlogower_kHypercatPhotonDist_ne_literal`.
* `Papers.arxiv_1910_08180.lowPhotonProjector`, `Papers.arxiv_1910_08180.projectorSymbol`,
  `Papers.arxiv_1910_08180.inner_lowPhotonProjector_hypergeomCoherentState`,
  `Papers.arxiv_1910_08180.canonical_projectorSymbol_secondDeriv_eq_zero_iff`,
  `Papers.arxiv_1910_08180.perelomov_genHypergeomReal_eq_rpow`,
  `Papers.arxiv_1910_08180.perelomov_projectorSymbol_secondDeriv_eq_zero_iff`,
  `Papers.arxiv_1910_08180.canonical_k1_kHypercatPhotonDist_deriv_eq_zero_iff`.

## Source correspondence

* Section III.B (Eq. 33 and Figure 1, `arXiv:1910.08180v1`): `kHypercatPhotonProb`,
  `kHypercatPhotonDist`, `lowPhotonProjector`, `projectorSymbol`,
  `canonical_projectorSymbol_secondDeriv_eq_zero_iff`,
  `perelomov_projectorSymbol_secondDeriv_eq_zero_iff`.

## Formalization notes

* Susskind--Glogower ($s = 1/2$) satisfies
  ${}_1^k P_0^j(1, \cdot; m; x) = (1 - x^k) x^{m - j}\,\delta_{m \bmod k, j}$
  (`susskindGlogower_kHypercatPhotonDist`), whereas omitting $x^{m - j}$ fails for $m > j$
  (`susskindGlogower_kHypercatPhotonDist_ne_literal`, `not_summable_susskindGlogower_literal`).
* For canonical coherent states ($p = q = 0, k \ge 2$), $d^2 \Pi_k / dx^2 = 0$ on $(0, \infty)$ iff
  $z_c^2 = k - 1$ (`canonical_projectorSymbol_secondDeriv_eq_zero_iff`), whereas at $x = k$ the
  second derivative is positive (`canonical_projectorSymbol_secondDeriv_at_k_pos`).
-/

public section
noncomputable section

namespace Papers.arxiv_1910_08180

open Filter Set
open scoped Topology ComplexConjugate BigOperators InnerProductSpace Real

/-! ### 1. Photon Number Distribution of $k$-Hypercats and Number-State Limit -/

/-- Quantum probability $|\langle m \mid z; \alpha, \beta; k, j\rangle|^2$ of detecting $m$
photons in $|z; \alpha, \beta; k, j\rangle$. -/
def kHypercatPhotonProb {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j m : ℕ) (z : ℂ) : ℝ :=
  ‖⟪fockKet m, kHypercat α β k j z⟫_ℂ‖ ^ 2
theorem kHypercatPhotonProb_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) :
    kHypercatPhotonProb α β k j = fun m z ↦ ‖⟪fockKet m, kHypercat α β k j z⟫_ℂ‖ ^ 2 := by rfl
@[simp, grind =]
theorem kHypercatPhotonProb_apply {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j m : ℕ) (z : ℂ) :
    kHypercatPhotonProb α β k j m z = ‖kHypercat α β k j z m‖ ^ 2 := by simp [kHypercatPhotonProb]

/-- Radial photon-number probability profile ${}_p^k P_q^j(\alpha, \beta; m; x) =
{}_p^k F_q^j(\alpha, \beta; x)^{-1} \frac{x^m}{{}_p\rho_q(m)}\,\delta_{m \bmod k, j}$. -/
def kHypercatPhotonDist {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j m : ℕ) (x : ℝ) : ℝ :=
  if m % k = j then (x ^ m / hypergeomRho α β m) / kHypercatNorm α β k j x else 0
theorem kHypercatPhotonDist_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) :
    kHypercatPhotonDist α β k j = fun m x ↦
      if m % k = j then (x ^ m / hypergeomRho α β m) / kHypercatNorm α β k j x else 0 := by rfl
@[simp, grind =]
theorem kHypercatPhotonDist_apply {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j m : ℕ) (x : ℝ) :
    kHypercatPhotonDist α β k j m x =
      if m % k = j then (x ^ m / hypergeomRho α β m) / kHypercatNorm α β k j x else 0 := by rfl

private lemma divMod_inj_stat {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    Function.Injective (fun n : ℕ ↦ n * k + j) := fun _ _ hab ↦
  Nat.eq_of_mul_eq_mul_right hk (Nat.add_right_cancel hab)

private lemma kHypercatNorm_pos_of_subseries {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} {x : ℝ} (hx : 0 ≤ x) (hpos : 0 < x ∨ j = 0)
    (hsum : Summable (fun n : ℕ ↦ x ^ (n * k + j) / hypergeomRho α β (n * k + j))) :
    0 < kHypercatNorm α β k j x :=
  kHypercatNorm_def α β k j x ▸ lt_of_lt_of_le
    (div_pos (hpos.elim (fun hxp ↦ pow_pos hxp _) fun hj ↦ by simp [hj]) (hypergeomRho_pos hα hβ _))
    (Summable.le_tsum hsum 0 fun n _ ↦ div_nonneg (pow_nonneg hx _) (hypergeomRho_pos hα hβ _).le)

/-- Bridge between `kHypercatPhotonProb` and `kHypercatPhotonDist` at $x = |z|^2$. -/
theorem kHypercatPhotonProb_eq_kHypercatPhotonDist {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) (m : ℕ)
    {z : ℂ} (hz : z ≠ 0 ∨ j = 0)
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ (n * k + j) / hypergeomRho α β (n * k + j))) :
    kHypercatPhotonProb α β k j m z = kHypercatPhotonDist α β k j m (‖z‖ ^ 2) := by
  rw [kHypercatPhotonProb_apply, kHypercat_apply hα hβ hk hjk hz hsum m,
    kHypercatPhotonDist_apply]
  have hN : 0 ≤ kHypercatNorm α β k j (‖z‖ ^ 2) := kHypercatNorm_def α β k j (‖z‖ ^ 2) ▸
    tsum_nonneg fun n ↦ div_nonneg (pow_nonneg (sq_nonneg _) _) (hypergeomRho_pos hα hβ _).le
  split_ifs with hmod
  · simp only [norm_mul, norm_inv, Complex.norm_real, norm_pow,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hN,
      Real.sq_sqrt (hypergeomRho_pos hα hβ m).le, div_eq_mul_inv]
    ring
  · simp

/-- Nonnegativity of `kHypercatPhotonDist` for $x \ge 0$ and positive parameters. -/
theorem kHypercatPhotonDist_nonneg {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) (k j m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ kHypercatPhotonDist α β k j m x := by
  rw [kHypercatPhotonDist_apply]; split_ifs
  · exact div_nonneg (div_nonneg (pow_nonneg hx m) (hypergeomRho_pos hα hβ m).le)
      (kHypercatNorm_def α β k j x ▸
        tsum_nonneg fun n ↦ div_nonneg (pow_nonneg hx _) (hypergeomRho_pos hα hβ _).le)
  · exact le_rfl

/-- Total probability normalization $\sum_{m=0}^\infty {}_p^k P_q^j(\alpha, \beta; m; x) = 1$. -/
theorem hasSum_kHypercatPhotonDist {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {x : ℝ}
    (hx : 0 ≤ x) (hpos : 0 < x ∨ j = 0)
    (hsum : Summable (fun n : ℕ ↦ x ^ (n * k + j) / hypergeomRho α β (n * k + j))) :
    HasSum (fun m : ℕ ↦ kHypercatPhotonDist α β k j m x) 1 := by
  have hN_pos := kHypercatNorm_pos_of_subseries hα hβ hx hpos hsum
  have hsub : HasSum (fun n : ℕ ↦ kHypercatPhotonDist α β k j (n * k + j) x) 1 := by
    have hdiv := hsum.hasSum.div_const (kHypercatNorm α β k j x)
    rw [← kHypercatNorm_def, div_self hN_pos.ne'] at hdiv
    exact hdiv.congr_fun fun n ↦ by simp [kHypercatPhotonDist_apply,
      show (n * k + j) % k = j by rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjk]]
  refine (Function.Injective.hasSum_iff (divMod_inj_stat hk j) ?_).mp hsub
  intro m hm; rw [kHypercatPhotonDist_apply, ite_eq_right_iff]
  exact fun hmod ↦ False.elim (hm ⟨m / k, by dsimp only; rw [mul_comm, ← hmod, Nat.div_add_mod]⟩)

/-- Series identity $\sum_{m=0}^\infty {}_p^k P_q^j(\alpha, \beta; m; x) = 1$. -/
theorem tsum_kHypercatPhotonDist_eq_one {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {x : ℝ}
    (hx : 0 ≤ x) (hpos : 0 < x ∨ j = 0)
    (hsum : Summable (fun n : ℕ ↦ x ^ (n * k + j) / hypergeomRho α β (n * k + j))) :
    (∑' m : ℕ, kHypercatPhotonDist α β k j m x) = 1 :=
  (hasSum_kHypercatPhotonDist hα hβ hk hjk hx hpos hsum).tsum_eq

/-- Upper bound ${}_p^k P_q^j(\alpha, \beta; m; x) \le 1$ for all $x \ge 0$. -/
theorem kHypercatPhotonDist_le_one {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) (m : ℕ)
    {x : ℝ} (hx : 0 ≤ x)
    (hsum : Summable (fun n : ℕ ↦ x ^ (n * k + j) / hypergeomRho α β (n * k + j))) :
    kHypercatPhotonDist α β k j m x ≤ 1 := by
  by_cases hpos : 0 < x ∨ j = 0
  · have hs := hasSum_kHypercatPhotonDist hα hβ hk hjk hx hpos hsum
    exact hs.tsum_eq ▸
      Summable.le_tsum hs.summable m fun n _ ↦ kHypercatPhotonDist_nonneg hα hβ k j n hx
  · push Not at hpos; obtain ⟨hx0, hj0⟩ := hpos; obtain rfl : x = 0 := le_antisymm hx0 hx
    rw [kHypercatPhotonDist_apply]; split_ifs with hmod
    · rw [zero_pow (by rintro rfl; rw [Nat.zero_mod] at hmod; exact hj0 hmod.symm),
        zero_div, zero_div]; norm_num
    · norm_num

/-- Small-intensity limit $\lim_{x \to 0^+} {}_p^k P_q^j(\alpha, \beta; m; x) = \delta_{m, j}$ for
$0 \le j < k$ and $p \le q + 1$. -/
theorem tendsto_kHypercatPhotonDist_nhdsGT_zero {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) (hpq : p ≤ q + 1) {k j : ℕ} (hk : 1 ≤ k)
    (hjk : j < k) (m : ℕ) :
    Tendsto (fun x : ℝ ↦ kHypercatPhotonDist α β k j m x) (𝓝[>] 0)
      (𝓝 (if m = j then 1 else 0)) := by
  by_cases hmod : m % k = j
  · have hjm : j ≤ m := hmod ▸ Nat.mod_le m k
    let g : ℝ → ℝ := fun x ↦ ∑' n : ℕ, (x ^ k) ^ n / hypergeomRho α β (n * k + j)
    have hr_mem : p < q + 1 ∨ (p = q + 1 ∧ ‖((1 / 2 : ℝ) : ℂ)‖ < 1) :=
      hpq.lt_or_eq.imp id fun heq ↦ ⟨heq, by norm_num⟩
    have hsum_half :
        Summable (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ k) ^ n / hypergeomRho α β (n * k + j)) := by
      have h2 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n * k + j) / hypergeomRho α β (n * k + j)) :=
        summable_kHypercatNorm_pos hα hβ hk j
          (by simpa [Complex.norm_real] using summable_norm_pow_div_hypergeomRho hα hβ hr_mem)
      refine (h2.mul_left ((1 / 2 : ℝ) ^ j)⁻¹).congr fun n ↦ ?_
      rw [pow_add, mul_comm n k, pow_mul]
      have hne : (1 / 2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp
    have hg_cont : ContinuousOn g (Icc (-1 / 2) (1 / 2)) := by
      refine continuousOn_tsum (fun n ↦ by fun_prop) hsum_half fun n x hx ↦ ?_
      have habs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
      have hrho := hypergeomRho_pos hα hβ (n * k + j)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hrho, abs_pow, abs_pow]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg x) habs k) n) hrho.le
    have hg0 : g 0 = 1 / hypergeomRho α β j := by
      dsimp only [g]; rw [tsum_eq_single 0]
      · simp
      · intro n hn; simp [zero_pow (Nat.ne_of_gt hk), zero_pow hn]
    have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 (1 / hypergeomRho α β j)) :=
      hg0 ▸ tendsto_nhdsWithin_of_tendsto_nhds
        (hg_cont.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))).tendsto
    have hrho_ne : (1 / hypergeomRho α β j : ℝ) ≠ 0 :=
      one_div_ne_zero (hypergeomRho_pos hα hβ j).ne'
    have heq_ev : (fun x : ℝ ↦ kHypercatPhotonDist α β k j m x) =ᶠ[𝓝[>] 0]
        fun x : ℝ ↦ (x ^ (m - j) / hypergeomRho α β m) / g x := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      simp only [kHypercatPhotonDist_apply, hmod, ↓reduceIte, kHypercatNorm_def]
      have hnorm : (∑' n : ℕ, x ^ (n * k + j) / hypergeomRho α β (n * k + j)) = x ^ j * g x := by
        dsimp only [g]; rw [← tsum_mul_left]
        exact tsum_congr fun n ↦ by rw [pow_add, mul_comm n k, pow_mul]; ring
      have hxj : x ^ j ≠ 0 := pow_ne_zero j hx.ne'
      rw [hnorm, show x ^ m = x ^ j * x ^ (m - j) by rw [← pow_add, Nat.add_sub_of_le hjm]]
      field_simp
    refine Tendsto.congr' heq_ev.symm ?_
    split_ifs with hmj
    · subst hmj
      simpa only [Nat.sub_self, pow_zero, div_self hrho_ne, Pi.div_def] using
        Tendsto.div (tendsto_const_nhds (x := 1 / hypergeomRho α β m)) hg_lim hrho_ne
    · have hp0 : Tendsto (fun x : ℝ ↦ x ^ (m - j)) (𝓝[>] 0) (𝓝 0) := by
        simpa [zero_pow (by omega : m - j ≠ 0)] using
          tendsto_nhdsWithin_of_tendsto_nhds ((continuous_pow (m - j)).tendsto (0 : ℝ))
      have hnum : Tendsto (fun x : ℝ ↦ x ^ (m - j) / hypergeomRho α β m) (𝓝[>] 0) (𝓝 0) := by
        simpa using hp0.div_const (hypergeomRho α β m)
      simpa only [zero_div, Pi.div_def] using Tendsto.div hnum hg_lim hrho_ne
  · have hmj : m ≠ j := by rintro rfl; exact hmod (Nat.mod_eq_of_lt hjk)
    simp [kHypercatPhotonDist_apply, hmod, hmj]

/-- Hilbert-space number-state limit: as $z \to 0$ ($z \ne 0$), $|z; \alpha, \beta; k, j\rangle$
converges in `BosonicFockSpace` norm to $(z / |z|)^j |j\rangle$. -/
theorem tendsto_norm_kHypercat_sub_phase_fockKet {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) (hpq : p ≤ q + 1) {k j : ℕ} (hk : 1 ≤ k)
    (hjk : j < k) :
    Tendsto (fun z : ℂ ↦ ‖kHypercat α β k j z - (z / ‖z‖) ^ j • fockKet j‖) (𝓝[≠] 0) (𝓝 0) := by
  have hP := tendsto_kHypercatPhotonDist_nhdsGT_zero hα hβ hpq hk hjk j
  simp only [↓reduceIte] at hP
  have hsq_lim : Tendsto (fun z : ℂ ↦ ‖z‖ ^ 2) (𝓝[≠] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds
        ((by fun_prop : Continuous fun z : ℂ ↦ ‖z‖ ^ 2).tendsto 0),
      by filter_upwards [self_mem_nhdsWithin] with z hz
         exact sq_pos_of_pos (norm_pos_iff.mpr hz)⟩
  have hlim_rhs : Tendsto
      (fun z : ℂ ↦ Real.sqrt (2 - 2 * Real.sqrt (kHypercatPhotonDist α β k j j (‖z‖ ^ 2))))
      (𝓝[≠] 0) (𝓝 0) := by
    rw [← show Real.sqrt (2 - 2 * Real.sqrt 1) = 0 by norm_num]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul
        (Real.continuous_sqrt.continuousAt.tendsto.comp (hP.comp hsq_lim))))
  refine hlim_rhs.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with z hz0 hz1
  rw [Metric.mem_ball, dist_zero_right] at hz1
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hw : p < q + 1 ∨ (p = q + 1 ∧ ‖((‖z‖ ^ 2 : ℝ) : ℂ)‖ < 1) :=
    hpq.lt_or_eq.imp id fun heq ↦ ⟨heq, by
      rwa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), sq_lt_one_iff₀ hnorm_pos.le]⟩
  have hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ (n * k + j) / hypergeomRho α β (n * k + j)) := by
    refine summable_kHypercatNorm_pos hα hβ hk j ?_
    simpa [abs_of_nonneg (sq_nonneg ‖z‖), Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      using summable_norm_pow_div_hypergeomRho hα hβ hw
  have hnorm_cat : ‖kHypercat α β k j z‖ = 1 := norm_kHypercat hα hβ hk hjk (Or.inl hz0) hsum
  have hnorm_phase : ‖(z / ‖z‖) ^ j • fockKet j‖ = 1 := by
    rw [norm_smul, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
      div_self hnorm_pos.ne', one_pow, norm_fockKet, mul_one]
  have hre_inner : RCLike.re ⟪kHypercat α β k j z, (z / ‖z‖) ^ j • fockKet j⟫_ℂ =
      Real.sqrt (kHypercatPhotonDist α β k j j (‖z‖ ^ 2)) := by
    rw [inner_re_symm]
    change (⟪(z / ‖z‖) ^ j • fockKet j, kHypercat α β k j z⟫_ℂ).re = _
    rw [inner_smul_left, inner_fockKet_left, kHypercat_apply hα hβ hk hjk (Or.inl hz0) hsum j,
      kHypercatPhotonDist_apply]
    simp only [Nat.mod_eq_of_lt hjk, ↓reduceIte]
    have hnz : (‖z‖ : ℂ) ^ j ≠ 0 := pow_ne_zero j (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')
    have hphase_mul : starRingEnd ℂ ((z / (‖z‖ : ℂ)) ^ j) * z ^ j = ((‖z‖ ^ j : ℝ) : ℂ) := by
      rw [map_pow, map_div₀, Complex.conj_ofReal, div_pow, div_mul_eq_mul_div, ← mul_pow,
        Complex.conj_mul', sq, mul_pow, mul_div_cancel_right₀ _ hnz, Complex.ofReal_pow]
    rw [mul_left_comm, ← mul_div_assoc, hphase_mul, ← Complex.ofReal_inv, ← Complex.ofReal_div,
      ← Complex.ofReal_mul, Complex.ofReal_re,
      Real.sqrt_div (div_nonneg (pow_nonneg (sq_nonneg _) j) (hypergeomRho_pos hα hβ j).le),
      Real.sqrt_div (pow_nonneg (sq_nonneg _) j), ← pow_mul, mul_comm 2 j, pow_mul,
      Real.sqrt_sq (pow_nonneg hnorm_pos.le j)]
    ring
  have hsub_sq : ‖kHypercat α β k j z - (z / ‖z‖) ^ j • fockKet j‖ ^ 2 =
      2 - 2 * Real.sqrt (kHypercatPhotonDist α β k j j (‖z‖ ^ 2)) := by
    rw [norm_sub_sq (𝕜 := ℂ), hnorm_cat, hnorm_phase, hre_inner]; ring
  rw [← Real.sqrt_sq (norm_nonneg (kHypercat α β k j z - (z / ‖z‖) ^ j • fockKet j)), hsub_sq]

/-! ### 2. Canonical, Perelomov $SU(1,1)$, and Susskind--Glogower Specializations -/

/-- Canonical ($p = q = 0$) $k$-cat photon-number distribution. -/
theorem canonical_kHypercatPhotonDist (k j m : ℕ) (x : ℝ) :
    kHypercatPhotonDist (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k j m x =
      if m % k = j then
        x ^ m / ((m.factorial : ℝ) * kHypercatNorm (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k j x)
      else 0 := by rw [kHypercatPhotonDist_apply, hypergeomRho_empty_empty, div_div]

/-- Even ($k = 2, j = 0$) canonical cat photon-number distribution in terms of $\cosh x$. -/
theorem canonical_k2_j0_kHypercatPhotonDist (m : ℕ) (x : ℝ) :
    kHypercatPhotonDist (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 2 0 m x =
      if m % 2 = 0 then x ^ m / ((m.factorial : ℝ) * Real.cosh x) else 0 := by
  rw [canonical_kHypercatPhotonDist, canonical_k2_j0_kHypercatNorm]

/-- Odd ($k = 2, j = 1$) canonical cat photon-number distribution in terms of $\sinh x$. -/
theorem canonical_k2_j1_kHypercatPhotonDist (m : ℕ) (x : ℝ) :
    kHypercatPhotonDist (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 2 1 m x =
      if m % 2 = 1 then x ^ m / ((m.factorial : ℝ) * Real.sinh x) else 0 := by
  rw [canonical_kHypercatPhotonDist, canonical_k2_j1_kHypercatNorm]

/-- Perelomov $SU(1,1)$ ($p = 1, q = 0, \alpha = (2s)$) $k$-cat photon-number distribution. -/
theorem perelomov_kHypercatPhotonDist (s : ℝ) (k j m : ℕ) (x : ℝ) :
    kHypercatPhotonDist ![2 * s] (![] : Fin 0 → ℝ) k j m x =
      if m % k = j then ((ascPochhammer ℝ m).eval (2 * s) * x ^ m / (m.factorial : ℝ)) /
        kHypercatNorm ![2 * s] (![] : Fin 0 → ℝ) k j x else 0 := by
  rw [kHypercatPhotonDist_apply, hypergeomRho_singleton_empty, div_div_eq_mul_div,
    mul_comm (x ^ m)]

private lemma ascPochhammer_eval_one_stat (n : ℕ) :
    (ascPochhammer ℝ n).eval 1 = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ m ihm => rw [ascPochhammer_succ_eval, ihm, Nat.factorial_succ]; push_cast; ring

/-- Repaired exact Susskind--Glogower ($s = 1/2$, $\alpha = (1)$) $k$-cat photon-number
distribution on $0 \le x < 1$ (with $x > 0$ or $j = 0$). -/
theorem susskindGlogower_kHypercatPhotonDist {k : ℕ} (hk : 1 ≤ k) (j m : ℕ) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hpos : 0 < x ∨ j = 0) :
    kHypercatPhotonDist ![1] (![] : Fin 0 → ℝ) k j m x =
      if m % k = j then (1 - x ^ k) * x ^ (m - j) else 0 := by
  rw [kHypercatPhotonDist_apply, susskindGlogower_kHypercatNorm_eq_div hk j hx0 hx1,
    hypergeomRho_singleton_empty, ascPochhammer_eval_one_stat,
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), div_one]
  split_ifs with hmod
  · have hjm : j ≤ m := hmod ▸ Nat.mod_le m k
    have h1xk : 1 - x ^ k ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hx0 hx1 (Nat.ne_of_gt hk)).ne'
    rcases hpos with hxp | rfl
    · have hxj : x ^ j ≠ 0 := pow_ne_zero j hxp.ne'
      rw [show x ^ m = x ^ (m - j) * x ^ j by rw [← pow_add, Nat.sub_add_cancel hjm]]; field_simp
    · simp [div_eq_mul_inv, mul_comm]
  · rfl

/-- At the lowest mode $m = j$ ($0 \le j < k$), the Susskind--Glogower detection probability
equals $1 - x^k$, independent of $j$. -/
theorem susskindGlogower_kHypercatPhotonDist_self {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hpos : 0 < x ∨ j = 0) :
    kHypercatPhotonDist ![1] (![] : Fin 0 → ℝ) k j j x = 1 - x ^ k := by
  rw [susskindGlogower_kHypercatPhotonDist hk j j hx0 hx1 hpos]; simp [Nat.mod_eq_of_lt hjk]

/-- Counterexample showing that at $k = 2, j = 0, m = 2, x = 1/2$, the Susskind--Glogower
probability is $3/16 \ne 3/4 = 1 - (1/2)^2$. -/
theorem susskindGlogower_kHypercatPhotonDist_ne_literal :
    kHypercatPhotonDist ![1] (![] : Fin 0 → ℝ) 2 0 2 (1 / 2) = 3 / 16 ∧
      kHypercatPhotonDist ![1] (![] : Fin 0 → ℝ) 2 0 2 (1 / 2) ≠
        (if 2 % 2 = 0 then 1 - (1 / 2 : ℝ) ^ 2 else 0) := by
  have hval : kHypercatPhotonDist ![1] (![] : Fin 0 → ℝ) 2 0 2 (1 / 2) = 3 / 16 := by
    rw [susskindGlogower_kHypercatPhotonDist (by decide : 1 ≤ 2) 0 2 (by norm_num) (by norm_num)
      (Or.inr rfl)]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Divergence of $(1 - x^k)\,\delta_{m \bmod k, j}$ summed over $m \in \mathbb{N}$
($0 \le x < 1$). -/
theorem not_summable_susskindGlogower_literal {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ¬ Summable (fun m : ℕ ↦ if m % k = j then 1 - x ^ k else 0) := by
  intro hsum
  have hsub := hsum.comp_injective (divMod_inj_stat hk j)
  have hconst : (fun m : ℕ ↦ if m % k = j then 1 - x ^ k else 0) ∘ (fun n : ℕ ↦ n * k + j) =
      fun _ : ℕ ↦ 1 - x ^ k := by
    ext n; simp [show (n * k + j) % k = j by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjk]]
  rw [hconst] at hsub
  linarith [tendsto_nhds_unique tendsto_const_nhds hsub.tendsto_atTop_zero,
    sub_pos.mpr (pow_lt_one₀ hx0 hx1 (Nat.ne_of_gt hk))]

/-! ### 3. Low-Photon Projector $\Pi_k$ and Operator Symbol $\Pi_k(\alpha, \beta; x)$ -/

/-- Orthogonal projection $\Pi_k = \sum_{n=0}^{k-1} |n\rangle\langle n|$ onto
$\mathrm{span}\{|0\rangle, \dots, |k-1\rangle\}$. -/
def lowPhotonProjector (k : ℕ) : BosonicFockSpace →L[ℂ] BosonicFockSpace :=
  ∑ n ∈ Finset.range k, (innerSL ℂ (fockKet n)).smulRight (fockKet n)
theorem lowPhotonProjector_def (k : ℕ) : lowPhotonProjector k =
    ∑ n ∈ Finset.range k, (innerSL ℂ (fockKet n)).smulRight (fockKet n) := by rfl

/-- Finite Fock-ket expansion $\Pi_k \psi = \sum_{n=0}^{k-1} \langle n|\psi\rangle |n\rangle$. -/
theorem lowPhotonProjector_apply_eq_sum (k : ℕ) (ψ : BosonicFockSpace) :
    lowPhotonProjector k ψ = ∑ n ∈ Finset.range k, ⟪fockKet n, ψ⟫_ℂ • fockKet n := by
  simp [lowPhotonProjector]

@[simp, grind =]
theorem lowPhotonProjector_apply (k : ℕ) (ψ : BosonicFockSpace) (m : ℕ) :
    lowPhotonProjector k ψ m = if m < k then ψ m else 0 := by
  rw [lowPhotonProjector_apply_eq_sum]
  have hsum_coord : ∀ s : Finset ℕ,
      (∑ n ∈ s, (ψ n) • fockKet n) m = ∑ n ∈ s, ψ n * fockKet n m := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ih]
  simp only [inner_fockKet_left]
  rw [hsum_coord, Finset.sum_congr rfl fun n _ ↦ by rw [fockKet_apply]]
  split_ifs with hmk
  · rw [Finset.sum_eq_single m (fun n _ hnm ↦ by simp [Ne.symm hnm])
      (fun hm ↦ False.elim (hm (Finset.mem_range.mpr hmk)))]; simp
  · refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hnk := Finset.mem_range.mp hn; simp [show m ≠ n by omega]

/-- Action of `lowPhotonProjector k` on number basis kets $|m\rangle$. -/
@[simp]
theorem lowPhotonProjector_fockKet (k m : ℕ) :
    lowPhotonProjector k (fockKet m) = if m < k then fockKet m else 0 := by
  ext l; by_cases hmk : m < k <;> by_cases hlm : l = m <;>
    simp [lowPhotonProjector_apply, fockKet_apply, hmk, hlm]

/-- Finite-sum formula for the inner product $\langle \psi, \Pi_k \varphi \rangle$. -/
theorem inner_lowPhotonProjector (k : ℕ) (ψ φ : BosonicFockSpace) :
    ⟪ψ, lowPhotonProjector k φ⟫_ℂ = ∑ n ∈ Finset.range k, starRingEnd ℂ (ψ n) * φ n := by
  rw [lowPhotonProjector_apply_eq_sum, inner_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [inner_smul_right, inner_fockKet_left, inner_fockKet_right, mul_comm]

/-- Hilbert-space self-adjointness $(\Pi_k)^\dagger = \Pi_k$ of `lowPhotonProjector`. -/
@[simp]
theorem adjoint_lowPhotonProjector (k : ℕ) :
    ContinuousLinearMap.adjoint (lowPhotonProjector k) = lowPhotonProjector k := by
  ext ψ m
  rw [← inner_fockKet_left m, ContinuousLinearMap.adjoint_inner_right, lowPhotonProjector_fockKet]
  split_ifs with hmk <;> simp [lowPhotonProjector_apply, hmk]

/-- `lowPhotonProjector k` is a self-adjoint bounded operator on `BosonicFockSpace`. -/
theorem isSelfAdjoint_lowPhotonProjector (k : ℕ) : IsSelfAdjoint (lowPhotonProjector k) :=
  adjoint_lowPhotonProjector k

/-- Idempotence $\Pi_k^2 = \Pi_k$ of `lowPhotonProjector`. -/
@[simp]
theorem lowPhotonProjector_idem (k : ℕ) :
    (lowPhotonProjector k).comp (lowPhotonProjector k) = lowPhotonProjector k := by
  ext ψ m; simp only [ContinuousLinearMap.comp_apply, lowPhotonProjector_apply]; split_ifs <;> rfl

/-- Coherent-state operator symbol $\Pi_k(\alpha, \beta; x) =
\frac{\sum_{n=0}^{k-1} x^n / {}_p\rho_q(n)}{{}_p F_q(\alpha, \beta; x)}$ of $\Pi_k$. -/
def projectorSymbol {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (∑ n ∈ Finset.range k, x ^ n / hypergeomRho α β n) / genHypergeomReal α β x
theorem projectorSymbol_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k : ℕ) :
    projectorSymbol α β k = fun x ↦
      (∑ n ∈ Finset.range k, x ^ n / hypergeomRho α β n) / genHypergeomReal α β x := by rfl
@[simp, grind =]
theorem projectorSymbol_apply {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k : ℕ) (x : ℝ) :
    projectorSymbol α β k x =
      (∑ n ∈ Finset.range k, x ^ n / hypergeomRho α β n) / genHypergeomReal α β x := by rfl

/-- Expectation value $\mathrm{Re}\,\langle z; \alpha, \beta|\Pi_k|z; \alpha, \beta\rangle =
\Pi_k(\alpha, \beta; |z|^2)$ in a convergent hypergeometric coherent state. -/
theorem inner_lowPhotonProjector_hypergeomCoherentState {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) (k : ℕ) {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n)) :
    (⟪hypergeomCoherentState α β z,
        lowPhotonProjector k (hypergeomCoherentState α β z)⟫_ℂ).re =
      projectorSymbol α β k (‖z‖ ^ 2) := by
  rw [inner_lowPhotonProjector, projectorSymbol_apply]
  have hF_nonneg := (genHypergeomReal_pos (sq_nonneg _) hα hβ hsum).le
  have hterm : ∀ n : ℕ,
      starRingEnd ℂ (hypergeomCoherentState α β z n) * hypergeomCoherentState α β z n =
        ((((‖z‖ ^ 2) ^ n / hypergeomRho α β n) / genHypergeomReal α β (‖z‖ ^ 2) : ℝ) : ℂ) := by
    intro n
    rw [Complex.conj_mul', ← Complex.ofReal_pow, hypergeomCoherentState_apply hα hβ hsum n]
    congr 1
    simp only [norm_mul, norm_inv, Complex.norm_real, norm_pow,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
      Real.sq_sqrt hF_nonneg, Real.sq_sqrt (hypergeomRho_pos hα hβ n).le, div_eq_mul_inv]
    ring
  simp_rw [hterm, ← Complex.ofReal_sum, Complex.ofReal_re, Finset.sum_div]

/-! ### 4. Canonical Critical Inflection Point $z_c^2 = k - 1$ -/

private lemma canonical_genHypergeomReal_eq_exp_aux (x : ℝ) :
    genHypergeomReal (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) x = Real.exp x := by
  rw [genHypergeomReal_def, Real.exp_eq_exp_ℝ]; simp_rw [hypergeomRho_empty_empty]
  exact (NormedSpace.expSeries_div_hasSum_exp x).tsum_eq

/-- Closed-form canonical projector symbol $\Pi_k(\cdot, \cdot; x) =
e^{-x} \sum_{n=0}^{k-1} \frac{x^n}{n!}$. -/
theorem canonical_projectorSymbol_eq (k : ℕ) (x : ℝ) :
    projectorSymbol (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k x =
      Real.exp (-x) * ∑ n ∈ Finset.range k, x ^ n / (n.factorial : ℝ) := by
  rw [projectorSymbol_apply, canonical_genHypergeomReal_eq_exp_aux, Real.exp_neg, div_eq_inv_mul]
  simp_rw [hypergeomRho_empty_empty]

private lemma hasDerivAt_exp_neg_mul_sum_factorial (m : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-y) * ∑ n ∈ Finset.range (m + 1), y ^ n / (n.factorial : ℝ))
      (-Real.exp (-x) * (x ^ m / (m.factorial : ℝ))) x := by
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  induction m with
  | zero =>
    exact (hexp.congr_deriv (by simp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp)
  | succ m ih =>
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (m + 1) / ((m + 1).factorial : ℝ))
        (x ^ m / (m.factorial : ℝ)) x := by
      refine ((hasDerivAt_pow (m + 1) x).div_const ((m + 1).factorial : ℝ)).congr_deriv ?_
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    exact ((ih.add (hexp.mul hpow)).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        dsimp only; rw [Finset.sum_range_succ, mul_add]; rfl)

/-- Telescoping first derivative $\frac{d}{dx} \Pi_k(\cdot, \cdot; x) =
-e^{-x} \frac{x^{k-1}}{(k-1)!}$ for $k \ge 1$. -/
theorem hasDerivAt_canonical_projectorSymbol {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    HasDerivAt (projectorSymbol (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k)
      (-Real.exp (-x) * (x ^ (k - 1) / ((k - 1).factorial : ℝ))) x :=
  (hasDerivAt_exp_neg_mul_sum_factorial (k - 1) x).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by
      rw [canonical_projectorSymbol_eq, Nat.sub_add_cancel hk])

/-- Second derivative $\frac{d^2}{dx^2} \Pi_k(\cdot, \cdot; x) =
e^{-x} \frac{x^{k-2}}{(k-1)!}(x - (k - 1))$ for $k \ge 2$. -/
theorem hasDerivAt_deriv_canonical_projectorSymbol {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    HasDerivAt (deriv (projectorSymbol (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k))
      (Real.exp (-x) * (x ^ (k - 2) / ((k - 1).factorial : ℝ)) * (x - ((k : ℝ) - 1))) x := by
  have hk1 : 1 ≤ k := by omega
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ ((k - 2) + 1) / ((k - 1).factorial : ℝ))
      ((((k - 2 + 1 : ℕ) : ℝ) * x ^ (k - 2)) / ((k - 1).factorial : ℝ)) x := by
    simpa using (hasDerivAt_pow ((k - 2) + 1) x).div_const ((k - 1).factorial : ℝ)
  refine (((hexp.mul hpow).const_mul (-1 : ℝ)).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ?_)
  · rw [show (((k - 2 + 1 : ℕ) : ℝ)) = (k : ℝ) - 1 by
      rw [show k - 2 + 1 = k - 1 by omega, Nat.cast_sub hk1, Nat.cast_one], pow_succ]; ring
  · simp only [Pi.mul_apply]
    rw [(hasDerivAt_canonical_projectorSymbol hk1 y).deriv, show k - 1 = (k - 2) + 1 by omega]
    ring

/-- Second iterated derivative formula for the canonical projector symbol ($k \ge 2$). -/
theorem iteratedDeriv_two_canonical_projectorSymbol {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    iteratedDeriv 2 (projectorSymbol (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k) x =
      Real.exp (-x) * (x ^ (k - 2) / ((k - 1).factorial : ℝ)) * (x - ((k : ℝ) - 1)) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_canonical_projectorSymbol hk x).deriv

/-- For $k = 1$, $\Pi_1(\cdot, \cdot; x) = e^{-x}$ has $\Pi_1''(x) = e^{-x} > 0$ on
$\mathbb{R}$. -/
theorem canonical_projectorSymbol_one_secondDeriv_pos (x : ℝ) :
    iteratedDeriv 2 (projectorSymbol (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 1) x = Real.exp (-x) ∧
      0 < iteratedDeriv 2 (projectorSymbol (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 1) x := by
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have hd2 : iteratedDeriv 2 (projectorSymbol (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 1) x =
      Real.exp (-x) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (((hexp.const_mul (-1 : ℝ)).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        rw [(hasDerivAt_canonical_projectorSymbol le_rfl y).deriv]; simp)).deriv
  exact ⟨hd2, hd2.symm ▸ Real.exp_pos (-x)⟩

/-- Repaired exact inflection-point characterization for canonical CS: for $k \ge 2$ and $x > 0$,
$\frac{d^2}{dx^2} \Pi_k(\cdot, \cdot; x) = 0 \iff x = k - 1$. -/
theorem canonical_projectorSymbol_secondDeriv_eq_zero_iff {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx : 0 < x) :
    iteratedDeriv 2 (projectorSymbol (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k) x = 0 ↔
      x = (k : ℝ) - 1 := by
  rw [iteratedDeriv_two_canonical_projectorSymbol hk x]
  have hpre : 0 < Real.exp (-x) * (x ^ (k - 2) / ((k - 1).factorial : ℝ)) :=
    mul_pos (Real.exp_pos (-x))
      (div_pos (pow_pos hx (k - 2)) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
  rw [mul_eq_zero, or_iff_right hpre.ne', sub_eq_zero]

/-- Counterexample refuting $z_c^2 = k$: for every $k \ge 2$,
$\frac{d^2}{dx^2} \Pi_k(\cdot, \cdot; x)\big|_{x = k} > 0$. -/
theorem canonical_projectorSymbol_secondDeriv_at_k_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < iteratedDeriv 2 (projectorSymbol (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k) k := by
  rw [iteratedDeriv_two_canonical_projectorSymbol hk (k : ℝ),
    show (k : ℝ) - ((k : ℝ) - 1) = 1 by ring, mul_one]
  exact mul_pos (Real.exp_pos _)
    (div_pos (pow_pos (Nat.cast_pos.mpr (by omega)) (k - 2))
      (Nat.cast_pos.mpr (Nat.factorial_pos _)))

/-! ### 5. Perelomov $SU(1,1)$ Critical Inflection Point $z_c^2 = \frac{k - 1}{k + 2s - 2}$ -/

/-- Binomial series identity ${}_1 F_0(2s, \cdot; x) = (1 - x)^{-2s}$ on $|x| < 1$. -/
theorem perelomov_genHypergeomReal_eq_rpow (s : ℝ) {x : ℝ} (hx : |x| < 1) :
    genHypergeomReal ![2 * s] (![] : Fin 0 → ℝ) x = (1 - x) ^ (-2 * s) := by
  have hx_lt : x < 1 := (abs_lt.mp hx).2
  have hx_ball : x ∈ Metric.eball (0 : ℝ) 1 := by
    rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Real.norm_eq_abs,
      ENNReal.ofReal_lt_one]
  have hfps := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (2 * s)).hasSum hx_ball
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hfps
  have hterm : ∀ n : ℕ, Ring.choose (2 * s + (n : ℝ) - 1) n * x ^ n =
      x ^ n / hypergeomRho ![2 * s] (![] : Fin 0 → ℝ) n := fun n ↦ by
    rw [← Ring.multichoose_eq, hypergeomRho_singleton_empty, div_div_eq_mul_div, mul_comm,
      mul_div_assoc]
    congr 1
    have hmc := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (2 * s) n
    rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hmc
    exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (by linarith)
  simp_rw [hterm] at hfps
  rw [genHypergeomReal_def, hfps.tsum_eq, one_div, ← Real.rpow_neg (by linarith : 0 ≤ 1 - x)]
  congr 1; ring

/-- Closed-form Perelomov $SU(1,1)$ projector symbol on $|x| < 1$:
$\Pi_k(2s, \cdot; x) = (1 - x)^{2s} \sum_{n=0}^{k-1} \frac{(2s)_n}{n!} x^n$. -/
theorem perelomov_projectorSymbol_eq (s : ℝ) (k : ℕ) {x : ℝ} (hx : |x| < 1) :
    projectorSymbol ![2 * s] (![] : Fin 0 → ℝ) k x = (1 - x) ^ (2 * s) *
      ∑ n ∈ Finset.range k, (ascPochhammer ℝ n).eval (2 * s) * x ^ n / (n.factorial : ℝ) := by
  have hx_lt : x < 1 := (abs_lt.mp hx).2
  rw [projectorSymbol_apply, perelomov_genHypergeomReal_eq_rpow s hx,
    show (-2 : ℝ) * s = -(2 * s) by ring, Real.rpow_neg (by linarith : 0 ≤ 1 - x),
    div_inv_eq_mul, mul_comm]
  exact congrArg _ (Finset.sum_congr rfl fun n _ ↦ by
    rw [hypergeomRho_singleton_empty, div_div_eq_mul_div, mul_comm (x ^ n)])

private lemma hasDerivAt_one_sub_rpow {x : ℝ} (hx : x < 1) (p : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (1 - y) ^ p) (-p * (1 - x) ^ (p - 1)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  exact ((Real.hasDerivAt_rpow_const (Or.inl (by linarith : (1 : ℝ) - x ≠ 0))).comp x
    h1).congr_deriv (by ring)

private lemma hasDerivAt_perelomov_poly_aux (s : ℝ) (m : ℕ) {x : ℝ} (hx : x < 1) :
    HasDerivAt
      (fun y : ℝ ↦ (1 - y) ^ (2 * s) *
        ∑ n ∈ Finset.range (m + 1), (ascPochhammer ℝ n).eval (2 * s) * y ^ n / (n.factorial : ℝ))
      (-((ascPochhammer ℝ (m + 1)).eval (2 * s) / (m.factorial : ℝ)) *
        x ^ m * (1 - x) ^ (2 * s - 1)) x := by
  have h1x_pos : 0 < 1 - x := by linarith
  have hrpow := hasDerivAt_one_sub_rpow hx (2 * s)
  induction m with
  | zero =>
    refine (hrpow.congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp)
    rw [ascPochhammer_one, Polynomial.eval_X]; simp
  | succ m ih =>
    have hpow : HasDerivAt
        (fun y : ℝ ↦ (ascPochhammer ℝ (m + 1)).eval (2 * s) * y ^ (m + 1) /
          ((m + 1).factorial : ℝ))
        ((ascPochhammer ℝ (m + 1)).eval (2 * s) * x ^ m / (m.factorial : ℝ)) x := by
      refine (((hasDerivAt_pow (m + 1) x).const_mul
        ((ascPochhammer ℝ (m + 1)).eval (2 * s))).div_const
          ((m + 1).factorial : ℝ)).congr_deriv ?_
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have hsplit : (1 - x) ^ (2 * s) = (1 - x) ^ (2 * s - 1) * (1 - x) := by
      rw [← Real.rpow_add_one h1x_pos.ne', sub_add_cancel]
    refine ((ih.add (hrpow.mul hpow)).congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        dsimp only; rw [Finset.sum_range_succ, mul_add]; rfl)
    rw [hsplit, ascPochhammer_succ_eval (m + 1) (2 * s), Nat.factorial_succ, Nat.cast_mul,
      pow_succ]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp; push_cast; ring

/-- Telescoping first derivative $\frac{d}{dx} \Pi_k(2s, \cdot; x) =
-\frac{(2s)_k}{(k - 1)!} x^{k - 1} (1 - x)^{2s - 1}$ for $k \ge 1$ and $|x| < 1$. -/
theorem hasDerivAt_perelomov_projectorSymbol {k : ℕ} (hk : 1 ≤ k) (s : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (projectorSymbol ![2 * s] (![] : Fin 0 → ℝ) k)
      (-((ascPochhammer ℝ k).eval (2 * s) / ((k - 1).factorial : ℝ)) *
        x ^ (k - 1) * (1 - x) ^ (2 * s - 1)) x := by
  have hev : projectorSymbol ![2 * s] (![] : Fin 0 → ℝ) k =ᶠ[𝓝 x]
      fun y : ℝ ↦ (1 - y) ^ (2 * s) *
        ∑ n ∈ Finset.range k, (ascPochhammer ℝ n).eval (2 * s) * y ^ n / (n.factorial : ℝ) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
    exact perelomov_projectorSymbol_eq s k hy
  have hd := hasDerivAt_perelomov_poly_aux s (k - 1) (abs_lt.mp hx).2
  rw [Nat.sub_add_cancel hk] at hd
  exact hd.congr_of_eventuallyEq hev

/-- Second derivative $\frac{d^2}{dx^2} \Pi_k(2s, \cdot; x) =
\frac{(2s)_k}{(k - 1)!} x^{k - 2} (1 - x)^{2s - 2} \bigl((k + 2s - 2) x - (k - 1)\bigr)$ for
$k \ge 2$ and $|x| < 1$. -/
theorem hasDerivAt_deriv_perelomov_projectorSymbol {k : ℕ} (hk : 2 ≤ k) (s : ℝ) {x : ℝ}
    (hx : |x| < 1) :
    HasDerivAt (deriv (projectorSymbol ![2 * s] (![] : Fin 0 → ℝ) k))
      (((ascPochhammer ℝ k).eval (2 * s) / ((k - 1).factorial : ℝ)) * x ^ (k - 2) *
        (1 - x) ^ (2 * s - 2) * (((k : ℝ) + 2 * s - 2) * x - ((k : ℝ) - 1))) x := by
  have hk1 : 1 ≤ k := by omega
  have hx_lt : x < 1 := (abs_lt.mp hx).2
  have h1x_pos : 0 < 1 - x := by linarith
  have hev : deriv (projectorSymbol ![2 * s] (![] : Fin 0 → ℝ) k) =ᶠ[𝓝 x]
      fun y : ℝ ↦ (-((ascPochhammer ℝ k).eval (2 * s) / ((k - 1).factorial : ℝ))) *
        (y ^ ((k - 2) + 1) * (1 - y) ^ (2 * s - 1)) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
    rw [(hasDerivAt_perelomov_projectorSymbol hk1 s hy).deriv, show k - 1 = (k - 2) + 1 by omega]
    ring
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ ((k - 2) + 1))
      ((((k - 2 + 1 : ℕ) : ℝ)) * x ^ (k - 2)) x := by simpa using hasDerivAt_pow ((k - 2) + 1) x
  have hprod := (hpow.mul (hasDerivAt_one_sub_rpow hx_lt (2 * s - 1))).const_mul
    (-((ascPochhammer ℝ k).eval (2 * s) / ((k - 1).factorial : ℝ)))
  have hsplit : (1 - x) ^ (2 * s - 1) = (1 - x) ^ (2 * s - 2) * (1 - x) := by
    rw [← show 2 * s - 2 + 1 = 2 * s - 1 by ring, Real.rpow_add_one h1x_pos.ne']
  refine (hprod.congr_deriv ?_).congr_of_eventuallyEq hev
  rw [show (((k - 2 + 1 : ℕ) : ℝ)) = (k : ℝ) - 1 by
    rw [show k - 2 + 1 = k - 1 by omega, Nat.cast_sub hk1, Nat.cast_one],
    hsplit, show 2 * s - 1 - 1 = 2 * s - 2 by ring, pow_succ]
  ring

/-- Second iterated derivative formula for the Perelomov $SU(1,1)$ projector symbol on $|x| < 1$
($k \ge 2$). -/
theorem iteratedDeriv_two_perelomov_projectorSymbol {k : ℕ} (hk : 2 ≤ k) (s : ℝ) {x : ℝ}
    (hx : |x| < 1) :
    iteratedDeriv 2 (projectorSymbol ![2 * s] (![] : Fin 0 → ℝ) k) x =
      ((ascPochhammer ℝ k).eval (2 * s) / ((k - 1).factorial : ℝ)) * x ^ (k - 2) *
        (1 - x) ^ (2 * s - 2) * (((k : ℝ) + 2 * s - 2) * x - ((k : ℝ) - 1)) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_perelomov_projectorSymbol hk s hx).deriv

private lemma perelomov_secondDeriv_prefactor_pos (k : ℕ) {s x : ℝ} (hs : 0 < s)
    (hx0 : 0 < x) (hx1 : x < 1) :
    0 < ((ascPochhammer ℝ k).eval (2 * s) / ((k - 1).factorial : ℝ)) *
      x ^ (k - 2) * (1 - x) ^ (2 * s - 2) :=
  mul_pos (mul_pos (div_pos (ascPochhammer_pos k (2 * s) (by linarith))
    (Nat.cast_pos.mpr (Nat.factorial_pos _))) (pow_pos hx0 (k - 2)))
    (Real.rpow_pos_of_pos (by linarith) _)

/-- Exact inflection-point characterization for Perelomov $SU(1,1)$ CS: for $k \ge 2$, $s > 0$,
and $x \in (0, 1)$, $\Pi_k''(2s, \cdot; x) = 0 \iff x = \frac{k - 1}{k + 2s - 2}$. -/
theorem perelomov_projectorSymbol_secondDeriv_eq_zero_iff {k : ℕ} (hk : 2 ≤ k) {s : ℝ}
    (hs : 0 < s) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    iteratedDeriv 2 (projectorSymbol ![2 * s] (![] : Fin 0 → ℝ) k) x = 0 ↔
      x = ((k : ℝ) - 1) / ((k : ℝ) + 2 * s - 2) := by
  rw [iteratedDeriv_two_perelomov_projectorSymbol hk s (abs_lt.mpr ⟨by linarith, hx1⟩)]
  have hpre := perelomov_secondDeriv_prefactor_pos k hs hx0 hx1
  have hden : 0 < (k : ℝ) + 2 * s - 2 := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [mul_eq_zero, or_iff_right hpre.ne', sub_eq_zero]
  exact ⟨fun h ↦ eq_div_of_mul_eq hden.ne' (by linarith),
    fun h ↦ by rw [h, mul_div_cancel₀ _ hden.ne']⟩

/-- For $k \ge 2$ and $s > 0$, $z_c^2 = \frac{k - 1}{k + 2s - 2} \in (0, 1) \iff 2s > 1$. -/
theorem perelomov_projectorSymbol_critPoint_mem_Ioo_iff {k : ℕ} (hk : 2 ≤ k) {s : ℝ}
    (hs : 0 < s) :
    ((k : ℝ) - 1) / ((k : ℝ) + 2 * s - 2) ∈ Ioo (0 : ℝ) 1 ↔ 1 < 2 * s := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hden : 0 < (k : ℝ) + 2 * s - 2 := by linarith
  rw [mem_Ioo, and_iff_right (div_pos (by linarith) hden), div_lt_one hden]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Boundary regime $0 < 2s \le 1$: for $k \ge 2$ and $x \in (0, 1)$,
$\frac{d^2}{dx^2} \Pi_k(2s, \cdot; x) < 0$, so no interior inflection point exists on $(0, 1)$. -/
theorem perelomov_projectorSymbol_secondDeriv_neg_of_le_one {k : ℕ} (hk : 2 ≤ k) {s : ℝ}
    (hs : 0 < s) (hs1 : 2 * s ≤ 1) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    iteratedDeriv 2 (projectorSymbol ![2 * s] (![] : Fin 0 → ℝ) k) x < 0 := by
  rw [iteratedDeriv_two_perelomov_projectorSymbol hk s (abs_lt.mpr ⟨by linarith, hx1⟩)]
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact mul_neg_of_pos_of_neg (perelomov_secondDeriv_prefactor_pos k hs hx0 hx1) (by nlinarith)

/-! ### 6. Canonical Single-Mode Poisson Maxima at $x = m$ -/

/-- Closed-form Poisson distribution ${}_0^1 P_0^0(\cdot, \cdot; m; x) = e^{-x} x^m / m!$. -/
theorem canonical_k1_kHypercatPhotonDist (m : ℕ) (x : ℝ) :
    kHypercatPhotonDist (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 1 0 m x =
      Real.exp (-x) * x ^ m / (m.factorial : ℝ) := by
  rw [canonical_kHypercatPhotonDist, kHypercatNorm_one_zero,
    canonical_genHypergeomReal_eq_exp_aux, Real.exp_neg]
  simp [Nat.mod_one, div_eq_mul_inv]; ring

/-- Derivative $\frac{d}{dx}\bigl(e^{-x} x^m / m!\bigr) = \frac{e^{-x} x^{m-1}(m - x)}{m!}$ for
$m \ge 1$. -/
theorem hasDerivAt_canonical_k1_kHypercatPhotonDist {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    HasDerivAt (kHypercatPhotonDist (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 1 0 m)
      (Real.exp (-x) * x ^ (m - 1) * ((m : ℝ) - x) / (m.factorial : ℝ)) x := by
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ ((m - 1) + 1))
      ((((m - 1 + 1 : ℕ) : ℝ)) * x ^ (m - 1)) x := by simpa using hasDerivAt_pow ((m - 1) + 1) x
  refine (((hexp.mul hpow).div_const (m.factorial : ℝ)).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by
      dsimp only; rw [canonical_k1_kHypercatPhotonDist, Nat.sub_add_cancel hm]; rfl)
  rw [pow_succ, Nat.sub_add_cancel hm]; ring

/-- For $m \ge 1$ and $x > 0$, ${}_0^1 P_0^0(\cdot, \cdot; m; x)$ has a unique positive critical
point at $x = m$ (hence at $x = \nu k$ when $m = \nu k$). -/
theorem canonical_k1_kHypercatPhotonDist_deriv_eq_zero_iff {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : 0 < x) :
    deriv (kHypercatPhotonDist (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 1 0 m) x = 0 ↔
      x = (m : ℝ) := by
  rw [(hasDerivAt_canonical_k1_kHypercatPhotonDist hm x).deriv, div_eq_zero_iff,
    or_iff_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), mul_eq_zero,
    or_iff_right (mul_pos (Real.exp_pos (-x)) (pow_pos hx (m - 1))).ne', sub_eq_zero, eq_comm]

/-- Global maximum of ${}_0^1 P_0^0(\cdot, \cdot; m; x)$ on $[0, \infty)$ at $x = m$. -/
theorem canonical_k1_kHypercatPhotonDist_le_at_mode (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    kHypercatPhotonDist (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 1 0 m x ≤
      kHypercatPhotonDist (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 1 0 m m := by
  rw [canonical_k1_kHypercatPhotonDist, canonical_k1_kHypercatPhotonDist]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [pow_zero, mul_one, Nat.cast_zero, neg_zero, Real.exp_zero]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hbound : x / (m : ℝ) ≤ Real.exp (x / (m : ℝ) - 1) := by
      linarith [Real.add_one_le_exp (x / (m : ℝ) - 1)]
    have hpow := pow_le_pow_left₀ (div_nonneg hx hm_real.le) hbound m
    rw [div_pow, ← Real.exp_nat_mul, show (m : ℝ) * (x / (m : ℝ) - 1) = x - (m : ℝ) by field_simp,
      sub_eq_add_neg, Real.exp_add, div_le_iff₀ (pow_pos hm_real m)] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.exp_pos (-x)).le
    rwa [← mul_assoc, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul

end Papers.arxiv_1910_08180
end

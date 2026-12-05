module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Momenzadeh, S. Norouzpoor, "Study of New
   Class of q-fractional Derivative Operator and its Properties", arXiv:1905.11115v1 (submitted
   2019-05-27; source main.tex LastRevised 2020-01-29), https://arxiv.org/abs/1905.11115.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1905_11115.Defs

/-!
# Analytic and Inversion Properties of Generalized $(p, q)$-Fractional Operators

Linearity, continuity, boundedness, and left/right Caputo inversion laws for the generalized
$(p, q)$-fractional integral $J_{a^+, p, q}^\alpha$ and Caputo-type derivative
${}^c D_{a^+, p, q}^\alpha$ in M. Momenzadeh and S. Norouzpoor, *Study of New Class of
q-fractional Derivative Operator and its Properties* (`arXiv:1905.11115v1`, Section 2):

1. **Grid representations and kernel estimates**: finite-sum evaluation of `jacksonIntegralOn`
   and `pqFracInt` on $q$-geometric grids $a = x q^N$, and nonnegativity and monotonicity of
   $(x^p - a^p)_{q^p}^{(\alpha)}$.
2. **Proposition 4 (Linearity, continuity, and boundedness, Eq. 19)**: additivity and
   subtractivity of $J_{a^+, p, q}^\alpha$, continuity of $J_{0^+, p, q}^\alpha f$ on $[0, b]$,
   and explicit $L^\infty$ bounds at $a = 0$ and on $q$-geometric grids $a = x q^N$.
3. **Proposition 5 (Inversion identities, Eqs. 20–21)**: left-inverse identity
   ${}^c D_{a^+, p, q}^\alpha (J_{a^+, p, q}^\alpha f)(x) = f(x)$ and right-inverse Fundamental
   Theorem $J_{a^+, p, q}^\alpha ({}^c D_{a^+, p, q}^\alpha f)(x) = f(x) - f(a)$ for
   $\alpha \in (0, 1)$, both at $a = 0$ and on $q$-geometric grids $a = x q^N$, together with the
   discrete semigroup law for $J_{a^+, p, q}^\alpha$.

## Main declarations

* `Papers.arxiv_1905_11115.jacksonIntegralOn_grid`,
  `Papers.arxiv_1905_11115.jacksonIntegralOn_qDeriv_grid`,
  `Papers.arxiv_1905_11115.pqFracInt_self`,
  `Papers.arxiv_1905_11115.summable_pqFracInt_zero_series`,
  `Papers.arxiv_1905_11115.pqFracInt_grid_eq_sum`,
  `Papers.arxiv_1905_11115.pqSubPow_grid_nonneg`,
  `Papers.arxiv_1905_11115.pqSubPow_grid_mono`.
* `Papers.arxiv_1905_11115.pqFracInt_add`, `Papers.arxiv_1905_11115.pqFracInt_sub`,
  `Papers.arxiv_1905_11115.continuousOn_pqFracInt_zero`,
  `Papers.arxiv_1905_11115.abs_pqFracInt_zero_le`,
  `Papers.arxiv_1905_11115.abs_pqFracInt_zero_le_of_le`,
  `Papers.arxiv_1905_11115.abs_pqFracInt_grid_le`,
  `Papers.arxiv_1905_11115.abs_pqFracInt_grid_le_of_le`.
* `Papers.arxiv_1905_11115.caputoPQDeriv_pqFracInt_zero`,
  `Papers.arxiv_1905_11115.caputoPQDeriv_pqFracInt_zero_of_continuousOn`,
  `Papers.arxiv_1905_11115.pqFracInt_caputoPQDeriv_zero`,
  `Papers.arxiv_1905_11115.pqFracInt_pqFracInt_grid`,
  `Papers.arxiv_1905_11115.caputoPQDeriv_grid_eq_pqFracInt`,
  `Papers.arxiv_1905_11115.caputoPQDeriv_pqFracInt_grid`,
  `Papers.arxiv_1905_11115.pqFracInt_caputoPQDeriv_grid`.

## Source correspondence

* `main.tex` (`arXiv:1905.11115v1`, Section 2):
  - Proposition 4, Eq. (19) (lines 393–428): `pqFracInt_add`, `pqFracInt_sub`,
    `continuousOn_pqFracInt_zero`, `abs_pqFracInt_zero_le`, `abs_pqFracInt_zero_le_of_le`,
    `abs_pqFracInt_grid_le`, `abs_pqFracInt_grid_le_of_le`.
  - Proposition 5, Eqs. (20)–(21) (lines 435–462): `caputoPQDeriv_pqFracInt_zero`,
    `pqFracInt_caputoPQDeriv_zero`, `pqFracInt_pqFracInt_grid`,
    `caputoPQDeriv_pqFracInt_grid`, `pqFracInt_caputoPQDeriv_grid`.

## Formalization notes

* In the proof of Proposition 5 (line 458), the lower limit of the final Jackson integral is
  printed as `0` instead of `a` before evaluating to `f(x) - f(a)`; the genuine lower limit is `a`.
-/

public section

namespace Papers.arxiv_1905_11115

open Filter Finset QCalculus
open scoped Topology

/-! ### Shared power, $q$-Pochhammer, and finite-sum helpers -/

section Helpers

private lemma rpow_rpow_inv_eq' {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) : (x ^ p) ^ (1 / p) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma rpow_inv_rpow_eq' {p s : ℝ} (hp : 0 < p) (hs : 0 ≤ s) : (s ^ (1 / p)) ^ p = s := by
  rw [← Real.rpow_mul hs, one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma rpow_one_sub_mul_rpow {p x : ℝ} (hx : 0 < x) : x ^ (1 - p) * x ^ p = x := by
  rw [← Real.rpow_add hx, show 1 - p + p = 1 by ring, Real.rpow_one]

private lemma rpow_sub_one_mul_self {p x : ℝ} (hx : 0 < x) : x ^ (p - 1) * x = x ^ p := by
  rw [← Real.rpow_add_one hx.ne' (p - 1), sub_add_cancel]

private lemma rpow_sub_one_mul_rpow_one_sub {p x : ℝ} (hx : 0 < x) :
    x ^ (p - 1) * x ^ (1 - p) = 1 := by
  rw [← Real.rpow_add hx, show p - 1 + (1 - p) = 0 by ring, Real.rpow_zero]

private lemma mul_pow_rpow {p q x : ℝ} (hq0 : 0 ≤ q) (hx : 0 ≤ x) (n : ℕ) :
    (x * q ^ n) ^ p = x ^ p * (q ^ p) ^ n := by
  rw [Real.mul_rpow hx (pow_nonneg hq0 n), ← Real.rpow_natCast q n,
    ← Real.rpow_mul hq0, mul_comm (n : ℝ) p, Real.rpow_mul hq0, Real.rpow_natCast]

private lemma qNumberReal_mul_one_sub {p q : ℝ} (hq1 : q < 1) :
    qNumberReal q p * (1 - q) = 1 - q ^ p := by
  rw [qNumberReal_def, div_mul_cancel₀ _ (sub_pos.mpr hq1).ne']

private lemma qNumberReal_inv_mul_one_sub {p q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp : 0 < p) :
    (qNumberReal q p) ^ (-1 : ℝ) * (1 - q ^ p) = 1 - q := by
  rw [Real.rpow_neg_one, ← qNumberReal_mul_one_sub hq1,
    inv_mul_cancel_left₀ (qNumberReal_pos hq0 hq1 hp).ne']

private lemma qPochhammerInf_qp_ne_zero {Q a : ℝ} (hQ0 : 0 < Q) (hQ1 : Q < 1)
    (ha0 : 0 ≤ a) (ha1 : a < 1) : TauCeti.qPochhammerInf a Q ≠ 0 := by
  have hQ_norm : ‖Q‖ < 1 := by rw [Real.norm_of_nonneg hQ0.le]; exact hQ1
  exact TauCeti.qPochhammerInf_ne_zero hQ_norm fun k _ ↦ by
    linarith [(mul_le_of_le_one_right ha0 (pow_le_one₀ (n := k) hQ0.le hQ1.le)).trans_lt ha1]

private lemma qPochhammerInf_qp_nonneg {Q a : ℝ} (hQ0 : 0 < Q) (hQ1 : Q < 1) (ha1 : a < 1) :
    0 ≤ TauCeti.qPochhammerInf a Q := by
  have hQ_norm : ‖Q‖ < 1 := by rw [Real.norm_of_nonneg hQ0.le]; exact hQ1
  exact ge_of_tendsto (TauCeti.tendsto_qPochhammer hQ_norm a)
    (Eventually.of_forall fun k ↦ (TauCeti.qPochhammer_pos ha1 hQ0.le hQ1.le k).le)

private lemma qGammaReal_qp_eq {Q α : ℝ} (hQ0 : 0 < Q) (hQ1 : Q < 1) :
    qGammaReal Q α =
      (1 - Q) ^ (1 - α) * TauCeti.qPochhammerInf Q Q / TauCeti.qPochhammerInf (Q ^ α) Q := by
  have h1Q : 0 < 1 - Q := sub_pos.mpr hQ1
  have hQ_norm : ‖Q‖ < 1 := by rw [Real.norm_of_nonneg hQ0.le]; exact hQ1
  apply Complex.ofReal_injective
  rw [qGamma_ofReal hQ0 hQ1 α, qGamma_def]
  have h3 : ∀ a : ℝ, Complex.ofReal (TauCeti.qPochhammerInf a Q) =
      TauCeti.qPochhammerInf (a : ℂ) (Q : ℂ) := fun a ↦
    tendsto_nhds_unique
      ((Complex.continuous_ofReal.tendsto _).comp (TauCeti.tendsto_qPochhammer hQ_norm a))
      ((TauCeti.tendsto_qPochhammer (by simpa only [Complex.norm_real] using hQ_norm)
        (a : ℂ)).congr fun m ↦ by
        change TauCeti.qPochhammer (a : ℂ) (Q : ℂ) m = Complex.ofRealHom (TauCeti.qPochhammer a Q m)
        exact (TauCeti.map_qPochhammer Complex.ofRealHom a Q m).symm)
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow h1Q.le,
    ← Complex.ofReal_cpow hQ0.le α, ← h3 Q, ← h3 (Q ^ α)]
  simp only [Complex.ofReal_div, Complex.ofReal_mul]

private lemma pqSubPow_grid_eq {p q β b : ℝ} (hq0 : 0 < q) (hb : 0 < b)
    {m n : ℕ} (hmn : m ≤ n) :
    pqSubPow p q (b * q ^ m) (b * q ^ n) β =
      (b * q ^ m) ^ (p * β) *
        (TauCeti.qPochhammerInf ((q ^ p) ^ (n - m)) (q ^ p) /
          TauCeti.qPochhammerInf ((q ^ p) ^ β * (q ^ p) ^ (n - m)) (q ^ p)) := by
  have hbm : 0 < b * q ^ m := mul_pos hb (pow_pos hq0 m)
  have hbm_p : 0 < (b * q ^ m) ^ p := Real.rpow_pos_of_pos hbm p
  have hratio : (b * q ^ n) ^ p / (b * q ^ m) ^ p = (q ^ p) ^ (n - m) := by
    rw [Real.mul_rpow hb.le (pow_nonneg hq0.le n), Real.mul_rpow hb.le (pow_nonneg hq0.le m),
      mul_div_mul_left _ _ (Real.rpow_pos_of_pos hb p).ne', ← Real.rpow_natCast q n,
      ← Real.rpow_natCast q m, ← Real.rpow_mul hq0.le, ← Real.rpow_mul hq0.le,
      ← Real.rpow_sub hq0, show (n : ℝ) * p - (m : ℝ) * p = ((n - m : ℕ) : ℝ) * p by
        rw [Nat.cast_sub hmn]; ring,
      mul_comm ((n - m : ℕ) : ℝ) p, Real.rpow_mul hq0.le, Real.rpow_natCast]
  rw [pqSubPow_def, qSubPow_def]
  simp only [hbm_p.not_ge, ↓reduceIte]
  change ((b * q ^ m) ^ p) ^ β *
      (TauCeti.qPochhammerInf ((b * q ^ n) ^ p / (b * q ^ m) ^ p) (q ^ p) /
        TauCeti.qPochhammerInf ((q ^ p) ^ β * ((b * q ^ n) ^ p / (b * q ^ m) ^ p)) (q ^ p)) = _
  rw [hratio, ← Real.rpow_mul hbm.le]

private lemma pqSubPow_grid_zero_eq {p q β x : ℝ} (hq0 : 0 < q) (hx : 0 < x) (n : ℕ) :
    pqSubPow p q x (x * q ^ n) β =
      (x ^ p) ^ β *
        (TauCeti.qPochhammerInf ((q ^ p) ^ n) (q ^ p) /
          TauCeti.qPochhammerInf ((q ^ p) ^ β * (q ^ p) ^ n) (q ^ p)) := by
  have h := pqSubPow_grid_eq (p := p) (β := β) hq0 hx (Nat.zero_le n)
  simp only [pow_zero, mul_one, Nat.sub_zero, Real.rpow_mul hx.le] at h
  exact h

private lemma pqSubPow_grid_zero_shift {p q α x : ℝ} (hq0 : 0 < q) (hx : 0 < x) (n : ℕ) :
    pqSubPow p q x (x * q ^ n * q) (α - 1) =
      (x ^ p) ^ (α - 1) *
        (TauCeti.qPochhammerInf ((q ^ p) ^ n * (q ^ p)) (q ^ p) /
          TauCeti.qPochhammerInf ((q ^ p) ^ α * (q ^ p) ^ n) (q ^ p)) := by
  have harg : (q ^ p) ^ (α - 1) * (q ^ p) ^ n * (q ^ p) = (q ^ p) ^ α * (q ^ p) ^ n := by
    rw [mul_right_comm, rpow_sub_one_mul_self (Real.rpow_pos_of_pos hq0 p)]
  rw [show x * q ^ n * q = x * q ^ (n + 1) by rw [pow_succ]; ring,
    pqSubPow_grid_zero_eq hq0 hx (n + 1), pow_succ, ← mul_assoc, harg]

private noncomputable def qBinomCoeff (Q α : ℝ) (n : ℕ) : ℝ :=
  TauCeti.qPochhammer (Q ^ α) Q n / TauCeti.qPochhammer Q Q n

private lemma qBinomCoeff_zero (Q α : ℝ) : qBinomCoeff Q α 0 = 1 := by
  simp [qBinomCoeff]

private lemma qBinomCoeff_succ_eq {Q β : ℝ} (hQ0 : 0 < Q) (hQ1 : Q < 1) (j : ℕ) :
    qBinomCoeff Q β (j + 1) =
      qBinomCoeff Q β j * ((1 - Q ^ β * Q ^ j) / (1 - Q ^ (j + 1))) := by
  have hQ_norm : ‖Q‖ < 1 := by rw [Real.norm_of_nonneg hQ0.le]; exact hQ1
  have h1Q : 1 - Q ^ (j + 1) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hQ0.le hQ1 (Nat.succ_ne_zero j))).ne'
  dsimp only [qBinomCoeff]
  rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, ← pow_succ']
  field_simp [qPochhammer_self_ne_zero_of_norm_lt_one hQ_norm j, h1Q]

private lemma qBinomCoeff_neg_succ {Q α : ℝ} (hQ0 : 0 < Q) (hQ1 : Q < 1) (j : ℕ) :
    qBinomCoeff Q (-α) (j + 1) =
      qBinomCoeff Q (1 - α) j * ((1 - Q ^ (-α)) / (1 - Q ^ (j + 1))) := by
  have hQ_norm : ‖Q‖ < 1 := by rw [Real.norm_of_nonneg hQ0.le]; exact hQ1
  have h1Q : 1 - Q ^ (j + 1) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hQ0.le hQ1 (Nat.succ_ne_zero j))).ne'
  dsimp only [qBinomCoeff]
  rw [TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ, ← pow_succ',
    ← Real.rpow_add_one hQ0.ne' (-α), show -α + 1 = 1 - α by ring]
  field_simp [qPochhammer_self_ne_zero_of_norm_lt_one hQ_norm j, h1Q]

private lemma qBinomCoeff_step_sub {Q α : ℝ} (hQ0 : 0 < Q) (hQ1 : Q < 1) (j : ℕ) :
    qBinomCoeff Q (1 - α) (j + 1) * Q ^ (j + 1) -
        Q ^ (1 - α) * (qBinomCoeff Q (1 - α) j * Q ^ j) =
      qBinomCoeff Q (-α) (j + 1) * Q ^ (j + 1) := by
  have h1Q : 1 - Q ^ (j + 1) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hQ0.le hQ1 (Nat.succ_ne_zero j))).ne'
  have hpow : Q ^ (-α) * Q ^ (j + 1) = Q ^ (1 - α) * Q ^ j := by
    rw [pow_succ' Q j, ← mul_assoc, ← Real.rpow_add_one hQ0.ne' (-α), show -α + 1 = 1 - α by ring]
  rw [qBinomCoeff_succ_eq hQ0 hQ1 j, qBinomCoeff_neg_succ hQ0 hQ1 j]
  field_simp [h1Q]
  calc
    qBinomCoeff Q (1 - α) j *
        ((1 - Q ^ (1 - α) * Q ^ j) * Q ^ (j + 1) - Q ^ (1 - α) * Q ^ j * (1 - Q ^ (j + 1)))
        = qBinomCoeff Q (1 - α) j * (Q ^ (j + 1) - Q ^ (-α) * Q ^ (j + 1)) := by rw [hpow]; ring
    _ = _ := by ring

private lemma sum_range_qBinomCoeff_neg {Q α : ℝ} (hQ0 : 0 < Q) (hQ1 : Q < 1) (r : ℕ) :
    (∑ j ∈ Finset.range (r + 1), qBinomCoeff Q (-α) j * Q ^ j) = qBinomCoeff Q (1 - α) r := by
  induction r with
  | zero => simp [qBinomCoeff_zero]
  | succ r ih =>
    have h1Q : 1 - Q ^ (r + 1) ≠ 0 :=
      (sub_pos.mpr (pow_lt_one₀ hQ0.le hQ1 (Nat.succ_ne_zero r))).ne'
    have hpow : Q ^ (-α) * Q ^ (r + 1) = Q ^ (1 - α) * Q ^ r := by
      rw [pow_succ' Q r, ← mul_assoc, ← Real.rpow_add_one hQ0.ne' (-α), show -α + 1 = 1 - α by ring]
    rw [Finset.sum_range_succ, ih, qBinomCoeff_neg_succ hQ0 hQ1 r, qBinomCoeff_succ_eq hQ0 hQ1 r]
    field_simp [h1Q]
    calc
      qBinomCoeff Q (1 - α) r * (1 - Q ^ (r + 1) + (1 - Q ^ (-α)) * Q ^ (r + 1))
          = qBinomCoeff Q (1 - α) r * (1 - Q ^ (-α) * Q ^ (r + 1)) := by ring
      _ = _ := by rw [hpow]

private lemma sum_range_abel_diff (a u : ℕ → ℝ) (M : ℕ) :
    (∑ j ∈ Finset.range M, a j * (u j - u M)) =
      ∑ r ∈ Finset.range M, (∑ j ∈ Finset.range (r + 1), a j) * (u r - u (r + 1)) := by
  have htel : ∀ j ∈ Finset.range M,
      u j - u M = ∑ r ∈ Finset.range M, if j ≤ r then u r - u (r + 1) else 0 := by
    intro j hj
    have hfilt : (Finset.range M).filter (fun r ↦ j ≤ r) = Finset.Ico j M := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [← Finset.sum_filter, hfilt, Finset.sum_Ico_eq_sub _ (Finset.mem_range.mp hj).le,
      Finset.sum_range_sub' u M, Finset.sum_range_sub' u j]; ring
  calc
    (∑ j ∈ Finset.range M, a j * (u j - u M))
        = ∑ j ∈ Finset.range M, ∑ r ∈ Finset.range M,
            if j ≤ r then a j * (u r - u (r + 1)) else 0 :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [htel j hj, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
    _ = ∑ r ∈ Finset.range M,
          (∑ j ∈ Finset.range M, if j ≤ r then a j else 0) * (u r - u (r + 1)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    _ = _ := Finset.sum_congr rfl fun r hr ↦ by
          have hrm : r < M := Finset.mem_range.mp hr
          have hfilt : (Finset.range M).filter (fun j ↦ j ≤ r) = Finset.range (r + 1) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [← Finset.sum_filter, hfilt]

private lemma exists_grid_orbit_bound {q x : ℝ} (φ : ℝ → ℝ) (N : ℕ)
    (hzero : ∀ m : ℕ, N ≤ m → φ (x * q ^ m) = 0) :
    ∃ M₁, ∀ m : ℕ, |φ (x * q ^ m)| ≤ M₁ := by
  refine ⟨∑ k ∈ Finset.range N, |φ (x * q ^ k)|, fun m ↦ ?_⟩
  by_cases hlt : m < N
  · exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (φ (x * q ^ k))) (Finset.mem_range.mpr hlt)
  · rw [hzero m (Nat.not_lt.mp hlt), abs_zero]
    exact Finset.sum_nonneg fun k _ ↦ abs_nonneg (φ (x * q ^ k))

end Helpers

/-! ### Grid representations and kernel properties -/

section GridAndKernel

/-- Finite-sum evaluation of `jacksonIntegralOn` on the $q$-geometric grid $[x q^N, x]$:
$\int_{x q^N}^x g(w)\,d_q w = (1 - q) x \sum_{n=0}^{N-1} q^n g(x q^n)$ whenever the defining
Jackson series at `x` is summable. -/
theorem jacksonIntegralOn_grid {𝕜 : Type*} [NormedField 𝕜]
    (q : 𝕜) (g : 𝕜 → 𝕜) (x : 𝕜) (N : ℕ)
    (hs : Summable fun n : ℕ ↦ q ^ n * g (x * q ^ n)) :
    jacksonIntegralOn q g (x * q ^ N) x =
      (1 - q) * x * ∑ n ∈ Finset.range N, q ^ n * g (x * q ^ n) := by
  have hshift :
      (∑' n : ℕ, q ^ (n + N) * g (x * q ^ (n + N))) =
        q ^ N * ∑' n : ℕ, q ^ n * g (x * q ^ N * q ^ n) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [pow_add, mul_assoc x (q ^ N) (q ^ n), mul_comm (q ^ n) (q ^ N)]; ring
  rw [jacksonIntegralOn_def, jacksonIntegral_def, jacksonIntegral_def,
    ← hs.sum_add_tsum_nat_add N, mul_add, hshift,
    ← mul_assoc ((1 - q) * x), mul_assoc (1 - q) x (q ^ N), add_sub_cancel_right]

/-- Fundamental Theorem of $q$-Calculus on the $q$-geometric grid $[x q^N, x]$:
$\int_{x q^N}^x D_q f(w)\,d_q w = f(x) - f(x q^N)$. -/
theorem jacksonIntegralOn_qDeriv_grid {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (q : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) (N : ℕ)
    (hs : Summable fun n : ℕ ↦ q ^ n * qDeriv q f (x * q ^ n)) :
    jacksonIntegralOn q (qDeriv q f) (x * q ^ N) x = f x - f (x * q ^ N) := by
  rw [jacksonIntegralOn_grid q (qDeriv q f) x N hs, sum_range_qDeriv_eq]

/-- Evaluation of `pqFracInt` when the lower and upper limits coincide:
$J_{x^+, p, q}^\alpha f(x) = 0$ for $\alpha \ne 0$. -/
theorem pqFracInt_self (p q : ℝ) {α : ℝ} (hα : α ≠ 0) (f : ℝ → ℝ) (x : ℝ) :
    pqFracInt x p q α f x = 0 := by
  simp [pqFracInt_of_ne_zero x p q hα]

private lemma pqFracInt_series_term_eq {p q α x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) (f : ℝ → ℝ) (hx : 0 < x) (n : ℕ) :
    ((qNumberReal q p) ^ (1 - α) / qGammaReal (q ^ p) α) *
        ((1 - q) * x * (q ^ n * ((x * q ^ n) ^ (p - 1) * f (x * q ^ n) *
          pqSubPow p q x (x * q ^ n * q) (α - 1)))) =
      (qNumberReal q p) ^ (-α) * (1 - q ^ p) ^ α * x ^ (p * α) *
        (qBinomCoeff (q ^ p) α n * (q ^ p) ^ n * f (x * q ^ n)) := by
  set Q : ℝ := q ^ p
  have hQ_eq : q ^ p = Q := rfl
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hq0 p
  have hQ1 : Q < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
  have hpq_pos : 0 < qNumberReal q p := qNumberReal_pos hq0 hq1 hp
  have h1Q : 0 < 1 - Q := sub_pos.mpr hQ1
  have hQ_norm : ‖Q‖ < 1 := by rw [Real.norm_of_nonneg hQ0.le]; exact hQ1
  have hpre :
      (qNumberReal q p) ^ (1 - α) / qGammaReal Q α * ((1 - q) * x) =
        (qNumberReal q p) ^ (-α) * ((qGammaReal Q α)⁻¹ * ((1 - Q) * x ^ p)) * x ^ (1 - p) := by
    have hp_split : (qNumberReal q p) ^ (1 - α) = (qNumberReal q p) ^ (-α) * qNumberReal q p := by
      rw [← Real.rpow_add_one hpq_pos.ne']; congr 1; ring
    rw [hp_split,
      show ((qNumberReal q p) ^ (-α) * qNumberReal q p) / qGammaReal Q α * ((1 - q) * x) =
        (qNumberReal q p) ^ (-α) *
          ((qGammaReal Q α)⁻¹ * ((qNumberReal q p * (1 - q)) * x ^ p)) * x ^ (1 - p) by
        nth_rw 1 [← rpow_one_sub_mul_rpow (p := p) hx]; ring,
      qNumberReal_mul_one_sub hq1, hQ_eq]
  have hq_pow_match : x ^ (1 - p) * (q ^ n * (x * q ^ n) ^ (p - 1)) = Q ^ n := by
    have hq1' : q ^ n * (q ^ n) ^ (p - 1) = Q ^ n := by
      rw [← hQ_eq, ← Real.rpow_natCast q n, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0,
        ← Real.rpow_natCast (q ^ p) n, ← Real.rpow_mul hq0.le]; congr 1; ring
    rw [Real.mul_rpow hx.le (pow_nonneg hq0.le n),
      show x ^ (1 - p) * (q ^ n * (x ^ (p - 1) * (q ^ n) ^ (p - 1))) =
        (x ^ (p - 1) * x ^ (1 - p)) * (q ^ n * (q ^ n) ^ (p - 1)) by ring,
      rpow_sub_one_mul_rpow_one_sub hx, one_mul, hq1']
  have hpQ_ne : TauCeti.qPochhammerInf Q Q ≠ 0 := qPochhammerInf_qp_ne_zero hQ0 hQ1 hQ0.le hQ1
  have hpα_ne : TauCeti.qPochhammerInf (Q ^ α) Q ≠ 0 :=
    qPochhammerInf_qp_ne_zero hQ0 hQ1 (Real.rpow_nonneg hQ0.le α)
      (Real.rpow_lt_one hQ0.le hQ1 hα)
  have hpQn1_ne : TauCeti.qPochhammerInf (Q * Q ^ n) Q ≠ 0 := by
    rw [← pow_succ']
    exact qPochhammerInf_qp_ne_zero hQ0 hQ1 (pow_nonneg hQ0.le _)
      (pow_lt_one₀ hQ0.le hQ1 (Nat.succ_ne_zero n))
  have hpαn_ne : TauCeti.qPochhammerInf (Q ^ α * Q ^ n) Q ≠ 0 :=
    qPochhammerInf_qp_ne_zero hQ0 hQ1 (by positivity)
      ((mul_le_of_le_one_right (Real.rpow_nonneg hQ0.le α)
        (pow_le_one₀ (n := n) hQ0.le hQ1.le)).trans_lt (Real.rpow_lt_one hQ0.le hQ1 hα))
  have h1Q_inv : ((1 - Q) ^ (1 - α))⁻¹ * (1 - Q) = (1 - Q) ^ α := by
    rw [← Real.rpow_neg h1Q.le, ← Real.rpow_add_one h1Q.ne']; congr 1; ring
  have hxpa : x ^ p * (x ^ p) ^ (α - 1) = x ^ (p * α) := by
    rw [mul_comm (x ^ p), rpow_sub_one_mul_self hxp, ← Real.rpow_mul hx.le]
  dsimp only [qBinomCoeff]
  calc
    ((qNumberReal q p) ^ (1 - α) / qGammaReal Q α) *
        ((1 - q) * x * (q ^ n * ((x * q ^ n) ^ (p - 1) * f (x * q ^ n) *
          pqSubPow p q x (x * q ^ n * q) (α - 1))))
        = (qNumberReal q p) ^ (-α) * ((qGammaReal Q α)⁻¹ * ((1 - Q) * x ^ p)) *
            ((x ^ (1 - p) * (q ^ n * (x * q ^ n) ^ (p - 1))) *
              pqSubPow p q x (x * q ^ n * q) (α - 1) * f (x * q ^ n)) := by
            rw [← mul_assoc _ ((1 - q) * x), hpre]; ring
    _ = (qNumberReal q p) ^ (-α) * ((qGammaReal Q α)⁻¹ * ((1 - Q) * x ^ p)) *
          (Q ^ n * ((x ^ p) ^ (α - 1) *
            (TauCeti.qPochhammerInf (Q * Q ^ n) Q / TauCeti.qPochhammerInf (Q ^ α * Q ^ n) Q)) *
            f (x * q ^ n)) := by
          rw [hq_pow_match, pqSubPow_grid_zero_shift hq0 hx n, hQ_eq, mul_comm (Q ^ n) Q]
    _ = (qNumberReal q p) ^ (-α) *
          ((((1 - Q) ^ (1 - α))⁻¹ * (1 - Q)) * (x ^ p * (x ^ p) ^ (α - 1)) *
            ((TauCeti.qPochhammerInf (Q ^ α) Q / TauCeti.qPochhammerInf Q Q) *
              (TauCeti.qPochhammerInf (Q * Q ^ n) Q /
                TauCeti.qPochhammerInf (Q ^ α * Q ^ n) Q))) *
          Q ^ n * f (x * q ^ n) := by
          rw [qGammaReal_qp_eq hQ0 hQ1]; field_simp [hpQ_ne, hpα_ne, hpQn1_ne, hpαn_ne]
    _ = _ := by
          rw [h1Q_inv, hxpa, TauCeti.qPochhammerInf_eq_qPochhammer_mul hQ_norm Q n,
            TauCeti.qPochhammerInf_eq_qPochhammer_mul hQ_norm (Q ^ α) n]
          field_simp [qPochhammer_self_ne_zero_of_norm_lt_one hQ_norm n, hpQn1_ne, hpαn_ne]

/-- Summability of the defining Jackson series for `pqFracInt` on the $q$-orbit $\{x q^n\}$
when $0 < q < 1$, $0 < p$, $0 < \alpha$, $0 < x$, and $f$ is bounded on $\{x q^n\}$. -/
theorem summable_pqFracInt_zero_series {p q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf : ∃ M, ∀ n : ℕ, |f (x * q ^ n)| ≤ M) :
    Summable fun n : ℕ ↦
      q ^ n * ((x * q ^ n) ^ (p - 1) * f (x * q ^ n) *
        pqSubPow p q x (x * q ^ n * q) (α - 1)) := by
  obtain ⟨M, hM⟩ := hf
  have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hpq_pos : 0 < qNumberReal q p := qNumberReal_pos hq0 hq1 hp
  have hΓ_ne : qGammaReal (q ^ p) α ≠ 0 := (qGammaReal_pos hqp0 hqp1 hα).ne'
  let C : ℝ := ((qNumberReal q p) ^ (1 - α) / qGammaReal (q ^ p) α) * ((1 - q) * x)
  have hC : C ≠ 0 := by have := sub_pos.mpr hq1; dsimp only [C]; positivity
  have harg : ∀ n : ℕ, (x ^ p * (q ^ p) ^ n) ^ (1 / p) = x * q ^ n := fun n ↦ by
    rw [← mul_pow_rpow hq0.le hx.le n,
      rpow_rpow_inv_eq' hp (mul_nonneg hx.le (pow_nonneg hq0.le n))]
  have hs_base : Summable fun n : ℕ ↦
      qBinomCoeff (q ^ p) α n * (q ^ p) ^ n * f (x * q ^ n) := by
    refine (summable_qFracInt_series hqp0 hqp1 α (f := fun s ↦ f (s ^ (1 / p))) (t := x ^ p)
      (M := M) fun n ↦ by rw [harg]; exact hM n).congr fun n ↦ ?_
    dsimp only [qBinomCoeff]; rw [harg]
  refine ((hs_base.mul_left ((qNumberReal q p) ^ (-α) * (1 - q ^ p) ^ α * x ^ (p * α))).div_const
    C).congr fun n ↦ ?_
  rw [← pqFracInt_series_term_eq hq0 hq1 hp hα f hx n]
  dsimp only [C]; field_simp [hC, hΓ_ne, (Real.rpow_pos_of_pos hpq_pos (1 - α)).ne']

/-- Exact finite-sum representation of `pqFracInt` on the $q$-geometric grid $a = x q^N$:
$J_{(x q^N)^+, p, q}^\alpha f(x) = ([p]_q)^{-\alpha} (1 - q^p)^\alpha x^{p\alpha}
\sum_{n=0}^{N-1} \frac{(q^{p\alpha}; q^p)_n}{(q^p; q^p)_n} q^{pn} f(x q^n)$. -/
theorem pqFracInt_grid_eq_sum {p q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (N : ℕ)
    (hf : ∃ M, ∀ n : ℕ, |f (x * q ^ n)| ≤ M) :
    pqFracInt (x * q ^ N) p q α f x =
      (qNumberReal q p) ^ (-α) * (1 - q ^ p) ^ α * x ^ (p * α) *
        ∑ n ∈ Finset.range N, (TauCeti.qPochhammer ((q ^ p) ^ α) (q ^ p) n /
          TauCeti.qPochhammer (q ^ p) (q ^ p) n) * (q ^ p) ^ n * f (x * q ^ n) := by
  have hj := jacksonIntegralOn_grid q
    (fun w ↦ w ^ (p - 1) * f w * pqSubPow p q x (w * q) (α - 1)) x N
    (summable_pqFracInt_zero_series hq0 hq1 hp hα hx hf)
  rw [pqFracInt_of_ne_zero _ p q hα.ne', hj, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hterm := pqFracInt_series_term_eq hq0 hq1 hp hα f hx n
  dsimp only [qBinomCoeff] at hterm
  rw [mul_assoc ((qNumberReal q p) ^ (1 - α) / qGammaReal (q ^ p) α) ((1 - q) * x)]
  exact hterm

private lemma pqFracInt_grid_eval_sub {p q ν : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hν : 0 < ν) {g : ℝ → ℝ} {x : ℝ} (hx : 0 < x) {m N : ℕ} (hmN : m < N)
    (hg : ∃ M, ∀ n : ℕ, |g (x * q ^ n)| ≤ M) :
    pqFracInt (x * q ^ N) p q ν g (x * q ^ m) =
      (qNumberReal q p) ^ (-ν) * (1 - q ^ p) ^ ν * x ^ (p * ν) * ((q ^ p) ^ ν) ^ m *
        ∑ r ∈ Finset.range (N - m),
          qBinomCoeff (q ^ p) ν r * (q ^ p) ^ r * g (x * q ^ (m + r)) := by
  obtain ⟨M, hM⟩ := hg
  have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hxm : 0 < x * q ^ m := mul_pos hx (pow_pos hq0 m)
  have ha_eq : x * q ^ N = (x * q ^ m) * q ^ (N - m) := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hmN.le]
  have horb_m : ∃ M₀, ∀ r : ℕ, |g ((x * q ^ m) * q ^ r)| ≤ M₀ := ⟨M, fun r ↦ by
    rw [mul_assoc, ← pow_add]; exact hM (m + r)⟩
  have hxmp : (x * q ^ m) ^ (p * ν) = x ^ (p * ν) * ((q ^ p) ^ ν) ^ m := by
    rw [Real.mul_rpow hx.le (pow_nonneg hq0.le m), ← Real.rpow_natCast q m,
      ← Real.rpow_mul hq0.le, ← Real.rpow_natCast ((q ^ p) ^ ν) m,
      ← Real.rpow_mul hqp0.le, ← Real.rpow_mul hq0.le]
    congr 2; ring
  have hshift :
      pqFracInt (x * q ^ N) p q ν g (x * q ^ m) =
        pqFracInt ((x * q ^ m) * q ^ (N - m)) p q ν g (x * q ^ m) := by rw [← ha_eq]
  rw [hshift, pqFracInt_grid_eq_sum hq0 hq1 hp hν hxm (N - m) horb_m, hxmp]
  have hsum :
      (∑ r ∈ Finset.range (N - m),
          qBinomCoeff (q ^ p) ν r * (q ^ p) ^ r * g ((x * q ^ m) * q ^ r)) =
        ∑ r ∈ Finset.range (N - m),
          qBinomCoeff (q ^ p) ν r * (q ^ p) ^ r * g (x * q ^ (m + r)) :=
    Finset.sum_congr rfl fun r _ ↦ by rw [mul_assoc x, ← pow_add]
  dsimp only [qBinomCoeff] at hsum ⊢
  rw [hsum]; ring

/-- Nonnegativity of $(x^p - (x q^N)^p)_{q^p}^{(\alpha)}$ on the $q$-geometric grid for
$0 < q < 1$, $0 < p$, $0 < \alpha$, and $0 < x$. -/
theorem pqSubPow_grid_nonneg {p q α x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) (hx : 0 < x) (N : ℕ) :
    0 ≤ pqSubPow p q x (x * q ^ N) α := by
  rcases N with _ | m
  · simp [pqSubPow_self p q hx α]
  · have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
    have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
    have harg : (q ^ p) ^ α * ((x * q ^ (m + 1)) ^ p / x ^ p) < 1 := by
      rw [mul_pow_rpow hq0.le hx.le (m + 1), mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hx p).ne']
      exact (mul_le_of_le_one_right (Real.rpow_nonneg hqp0.le α)
        (pow_le_one₀ (n := m + 1) hqp0.le hqp1.le)).trans_lt (Real.rpow_lt_one hqp0.le hqp1 hα)
    exact (pqSubPow_pos hq0 hq1 hp hx (mul_nonneg hx.le (pow_nonneg hq0.le _))
      (mul_lt_of_lt_one_right hx (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero m))) harg).le

private lemma pqSubPow_grid_step_le {p q α b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) (hb : 0 < b) {m N : ℕ} (hmN : m < N) :
    pqSubPow p q (b * q ^ (m + 1)) (b * q ^ N) α ≤
      pqSubPow p q (b * q ^ m) (b * q ^ N) α := by
  set Q : ℝ := q ^ p
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hq0 p
  have hQ1 : Q < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hQ_norm : ‖Q‖ < 1 := by rw [Real.norm_of_nonneg hQ0.le]; exact hQ1
  let k : ℕ := N - (m + 1)
  have hbase_le : (b * q ^ (m + 1)) ^ (p * α) ≤ (b * q ^ m) ^ (p * α) :=
    Real.rpow_le_rpow (mul_nonneg hb.le (pow_nonneg hq0.le _))
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_succ m)) hb.le)
      (mul_nonneg hp.le hα.le)
  have hlt : ∀ j : ℕ, Q ^ α * Q ^ j < 1 := fun j ↦
    (mul_le_of_le_one_right (Real.rpow_nonneg hQ0.le α)
      (pow_le_one₀ (n := j) hQ0.le hQ1.le)).trans_lt (Real.rpow_lt_one hQ0.le hQ1 hα)
  have hp_num_nn : 0 ≤ TauCeti.qPochhammerInf (Q ^ (k + 1)) Q :=
    qPochhammerInf_qp_nonneg hQ0 hQ1 (pow_lt_one₀ hQ0.le hQ1 (Nat.succ_ne_zero k))
  have hp_den_pos : 0 < TauCeti.qPochhammerInf (Q ^ α * Q ^ (k + 1)) Q :=
    lt_of_le_of_ne (qPochhammerInf_qp_nonneg hQ0 hQ1 (hlt (k + 1)))
      (qPochhammerInf_qp_ne_zero hQ0 hQ1 (by positivity) (hlt (k + 1))).symm
  have hp_k_nn : 0 ≤ TauCeti.qPochhammerInf (Q ^ k) Q := by
    rcases k with _ | k'
    · rw [pow_zero, TauCeti.qPochhammerInf_eq_mul_shift hQ_norm 1, sub_self, zero_mul]
    · exact qPochhammerInf_qp_nonneg hQ0 hQ1 (pow_lt_one₀ hQ0.le hQ1 (Nat.succ_ne_zero k'))
  have hnum_le_den : 1 - Q ^ k ≤ 1 - Q ^ α * Q ^ k := by
    have := mul_le_mul_of_nonneg_right (Real.rpow_lt_one hQ0.le hQ1 hα).le (pow_nonneg hQ0.le k)
    linarith
  have hfrac_le :
      TauCeti.qPochhammerInf (Q ^ k) Q / TauCeti.qPochhammerInf (Q ^ α * Q ^ k) Q ≤
        TauCeti.qPochhammerInf (Q ^ (k + 1)) Q /
          TauCeti.qPochhammerInf (Q ^ α * Q ^ (k + 1)) Q := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hQ_norm (Q ^ k),
      TauCeti.qPochhammerInf_eq_mul_shift hQ_norm (Q ^ α * Q ^ k),
      ← pow_succ, mul_assoc (Q ^ α), ← pow_succ, mul_div_mul_comm]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      ((div_le_one (sub_pos.mpr (hlt k))).mpr hnum_le_den) (div_nonneg hp_num_nn hp_den_pos.le)
  rw [pqSubPow_grid_eq hq0 hb hmN, pqSubPow_grid_eq hq0 hb (Nat.le_of_succ_le hmN),
    show N - m = k + 1 by omega]
  exact mul_le_mul hbase_le hfrac_le
    (div_nonneg hp_k_nn (qPochhammerInf_qp_nonneg hQ0 hQ1 (hlt k)))
    (Real.rpow_nonneg (mul_nonneg hb.le (pow_nonneg hq0.le m)) _)

/-- Monotonicity of $(x^p - a^p)_{q^p}^{(\alpha)}$ along the $q$-geometric grid
$x = b q^m \le b$ with $a = b q^N$ and $m \le N$. -/
theorem pqSubPow_grid_mono {p q α b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) (hb : 0 < b) {m N : ℕ} (hmN : m ≤ N) :
    pqSubPow p q (b * q ^ m) (b * q ^ N) α ≤ pqSubPow p q b (b * q ^ N) α := by
  induction m with
  | zero => simp
  | succ m ih =>
    exact (pqSubPow_grid_step_le hq0 hq1 hp hα hb hmN).trans (ih (Nat.le_of_succ_le hmN))

end GridAndKernel

/-! ### Proposition 4: Linearity, continuity, and boundedness of $J_{a^+, p, q}^\alpha$ -/

section Proposition2

/-- Additivity of `pqFracInt` on $[a, x]$ when the defining Jackson series converge at $a$ and $x$
(Proposition 4, linearity). -/
theorem pqFracInt_add (a p q α : ℝ) {f g : ℝ → ℝ} (x : ℝ)
    (hfa : Summable fun n : ℕ ↦
      q ^ n * ((a * q ^ n) ^ (p - 1) * f (a * q ^ n) * pqSubPow p q x (a * q ^ n * q) (α - 1)))
    (hga : Summable fun n : ℕ ↦
      q ^ n * ((a * q ^ n) ^ (p - 1) * g (a * q ^ n) * pqSubPow p q x (a * q ^ n * q) (α - 1)))
    (hfx : Summable fun n : ℕ ↦
      q ^ n * ((x * q ^ n) ^ (p - 1) * f (x * q ^ n) * pqSubPow p q x (x * q ^ n * q) (α - 1)))
    (hgx : Summable fun n : ℕ ↦
      q ^ n * ((x * q ^ n) ^ (p - 1) * g (x * q ^ n) * pqSubPow p q x (x * q ^ n * q) (α - 1))) :
    pqFracInt a p q α (fun w ↦ f w + g w) x =
      pqFracInt a p q α f x + pqFracInt a p q α g x := by
  by_cases hα : α = 0
  · subst hα; simp
  · simp only [pqFracInt_of_ne_zero a p q hα]
    rw [show (fun w ↦ w ^ (p - 1) * (f w + g w) * pqSubPow p q x (w * q) (α - 1)) =
        fun w ↦ (w ^ (p - 1) * f w * pqSubPow p q x (w * q) (α - 1)) +
          (w ^ (p - 1) * g w * pqSubPow p q x (w * q) (α - 1)) by ext w; ring,
      jacksonIntegralOn_add q
        (f := fun w ↦ w ^ (p - 1) * f w * pqSubPow p q x (w * q) (α - 1))
        (g := fun w ↦ w ^ (p - 1) * g w * pqSubPow p q x (w * q) (α - 1))
        a x hfa hga hfx hgx]; ring

/-- Subtractivity of `pqFracInt` on $[a, x]$ when the defining Jackson series converge at $a$
and $x$ (Proposition 4, linearity). -/
theorem pqFracInt_sub (a p q α : ℝ) {f g : ℝ → ℝ} (x : ℝ)
    (hfa : Summable fun n : ℕ ↦
      q ^ n * ((a * q ^ n) ^ (p - 1) * f (a * q ^ n) * pqSubPow p q x (a * q ^ n * q) (α - 1)))
    (hga : Summable fun n : ℕ ↦
      q ^ n * ((a * q ^ n) ^ (p - 1) * g (a * q ^ n) * pqSubPow p q x (a * q ^ n * q) (α - 1)))
    (hfx : Summable fun n : ℕ ↦
      q ^ n * ((x * q ^ n) ^ (p - 1) * f (x * q ^ n) * pqSubPow p q x (x * q ^ n * q) (α - 1)))
    (hgx : Summable fun n : ℕ ↦
      q ^ n * ((x * q ^ n) ^ (p - 1) * g (x * q ^ n) * pqSubPow p q x (x * q ^ n * q) (α - 1))) :
    pqFracInt a p q α (fun w ↦ f w - g w) x =
      pqFracInt a p q α f x - pqFracInt a p q α g x := by
  by_cases hα : α = 0
  · subst hα; simp
  · simp only [pqFracInt_of_ne_zero a p q hα]
    rw [show (fun w ↦ w ^ (p - 1) * (f w - g w) * pqSubPow p q x (w * q) (α - 1)) =
        fun w ↦ (w ^ (p - 1) * f w * pqSubPow p q x (w * q) (α - 1)) -
          (w ^ (p - 1) * g w * pqSubPow p q x (w * q) (α - 1)) by ext w; ring,
      jacksonIntegralOn_sub q
        (f := fun w ↦ w ^ (p - 1) * f w * pqSubPow p q x (w * q) (α - 1))
        (g := fun w ↦ w ^ (p - 1) * g w * pqSubPow p q x (w * q) (α - 1))
        a x hfa hga hfx hgx]; ring

private lemma pqFracInt_zero_eq_qFracInt_of_nonneg {p q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) (f : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    pqFracInt 0 p q α f x =
      (qNumberReal q p) ^ (-α) * qFracInt (q ^ p) α (fun s ↦ f (s ^ (1 / p))) (x ^ p) := by
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [pqFracInt_zero_at_zero p q hα.ne', Real.zero_rpow hp.ne', qFracInt_zero hα.ne', mul_zero]
  · exact pqFracInt_zero_eq_qFracInt hq0 hq1 hp hα f hxpos

/-- Continuity of $x \mapsto J_{0^+, p, q}^\alpha f(x)$ on $[0, b]$ whenever $0 < q < 1$,
$0 < p$, $0 < \alpha$, $0 < b$, and $f$ is continuous on $[0, b]$ (Proposition 4, continuity). -/
theorem continuousOn_pqFracInt_zero {p q α b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) (hb : 0 < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 b)) :
    ContinuousOn (pqFracInt 0 p q α f) (Set.Icc 0 b) := by
  have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hg : ContinuousOn (fun s : ℝ ↦ f (s ^ (1 / p))) (Set.Icc 0 (b ^ p)) :=
    hf.comp (continuous_id.rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le)).continuousOn
      fun s hs ↦ ⟨Real.rpow_nonneg hs.1 _,
        (Real.rpow_le_rpow hs.1 hs.2 (one_div_nonneg.mpr hp.le)).trans_eq
          (rpow_rpow_inv_eq' hp hb.le)⟩
  exact (continuousOn_const.mul
    ((continuousOn_qFracInt hqp0 hqp1 hα (Real.rpow_pos_of_pos hb p) hg).comp
      (continuous_id.rpow_const fun _ ↦ Or.inr hp.le).continuousOn
      fun x (hx : x ∈ Set.Icc 0 b) ↦
        ⟨Real.rpow_nonneg hx.1 p, Real.rpow_le_rpow hx.1 hx.2 hp.le⟩)).congr
    fun x (hx : x ∈ Set.Icc 0 b) ↦ pqFracInt_zero_eq_qFracInt_of_nonneg hq0 hq1 hp hα f hx.1

/-- Pointwise bound at $a = 0$:
$\lvert J_{0^+, p, q}^\alpha f(x) \rvert \le \frac{([p]_q)^{-\alpha}}{\Gamma_{q^p}(\alpha + 1)}
x^{p\alpha} M$ for $0 < q < 1$, $0 < p$, $0 < \alpha$, $0 \le x$, and $\lvert f(t) \rvert \le M$
on $[0, x]$ (Proposition 4, Eq. 19 at $a = 0$). -/
theorem abs_pqFracInt_zero_le {p q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) {f : ℝ → ℝ} {x M : ℝ} (hx : 0 ≤ x)
    (hf : ∀ t ∈ Set.Icc 0 x, |f t| ≤ M) :
    |pqFracInt 0 p q α f x| ≤
      ((qNumberReal q p) ^ (-α) / qGammaReal (q ^ p) (α + 1)) * x ^ (p * α) * M := by
  have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hpq_pos : 0 < qNumberReal q p := qNumberReal_pos hq0 hq1 hp
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hf 0 ⟨le_rfl, hx⟩)
  rw [pqFracInt_zero_eq_qFracInt_of_nonneg hq0 hq1 hp hα f hx, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hpq_pos.le _)]
  have hq_le := abs_qFracInt_le hqp0 hqp1 hα (f := fun s ↦ f (s ^ (1 / p))) (t := x ^ p)
    (Real.rpow_nonneg hx p) hM fun n ↦ hf _ ⟨Real.rpow_nonneg (by positivity) _,
      (Real.rpow_le_rpow (by positivity)
        (mul_le_of_le_one_right (Real.rpow_nonneg hx p) (pow_le_one₀ hqp0.le hqp1.le))
        (one_div_nonneg.mpr hp.le)).trans_eq (rpow_rpow_inv_eq' hp hx)⟩
  calc
    (qNumberReal q p) ^ (-α) * |qFracInt (q ^ p) α (fun s ↦ f (s ^ (1 / p))) (x ^ p)|
        ≤ (qNumberReal q p) ^ (-α) *
            ((1 / qGammaReal (q ^ p) (α + 1)) * (x ^ p) ^ α * M) :=
          mul_le_mul_of_nonneg_left hq_le (Real.rpow_nonneg hpq_pos.le _)
    _ = ((qNumberReal q p) ^ (-α) / qGammaReal (q ^ p) (α + 1)) * x ^ (p * α) * M := by
          rw [← Real.rpow_mul hx]; ring

/-- Uniform bound on $[0, b]$ at $a = 0$:
$\lvert J_{0^+, p, q}^\alpha f(x) \rvert \le \frac{([p]_q)^{-\alpha}}{\Gamma_{q^p}(\alpha + 1)}
b^{p\alpha} M$ for $0 \le x \le b$ and $\lvert f(t) \rvert \le M$ on $[0, b]$. -/
theorem abs_pqFracInt_zero_le_of_le {p q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) {f : ℝ → ℝ} {x b M : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b)
    (hf : ∀ t ∈ Set.Icc 0 b, |f t| ≤ M) :
    |pqFracInt 0 p q α f x| ≤
      ((qNumberReal q p) ^ (-α) / qGammaReal (q ^ p) (α + 1)) * b ^ (p * α) * M := by
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hf 0 ⟨le_rfl, hx.trans hxb⟩)
  have hconst_nn : 0 ≤ (qNumberReal q p) ^ (-α) / qGammaReal (q ^ p) (α + 1) :=
    div_nonneg (Real.rpow_nonneg (qNumberReal_pos hq0 hq1 hp).le _)
      (qGammaReal_pos (Real.rpow_pos_of_pos hq0 p) (Real.rpow_lt_one hq0.le hq1 hp)
        (by linarith)).le
  exact (abs_pqFracInt_zero_le hq0 hq1 hp hα hx fun t ht ↦ hf t ⟨ht.1, ht.2.trans hxb⟩).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx hxb (mul_nonneg hp.le hα.le)) hconst_nn) hM)

private lemma pqSubPow_grid_telescoping {p q α x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) (hx : 0 < x) (N : ℕ) :
    (1 - q) * x * ∑ n ∈ Finset.range N,
        q ^ n * ((x * q ^ n) ^ (p - 1) * pqSubPow p q x (x * q ^ n * q) (α - 1)) =
      pqSubPow p q x (x * q ^ N) α / qNumberReal q (p * α) := by
  set Q : ℝ := q ^ p
  have hQ_eq : q ^ p = Q := rfl
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hq0 p
  have hQ1 : Q < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hQ_norm : ‖Q‖ < 1 := by rw [Real.norm_of_nonneg hQ0.le]; exact hQ1
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
  have hpα_pos : 0 < qNumberReal q (p * α) := qNumberReal_pos hq0 hq1 (mul_pos hp hα)
  have hstep : ∀ n : ℕ,
      qNumberReal q (p * α) * ((1 - q) * x) *
          (q ^ n * ((x * q ^ n) ^ (p - 1) * pqSubPow p q x (x * q ^ n * q) (α - 1))) =
        pqSubPow p q x (x * q ^ (n + 1)) α - pqSubPow p q x (x * q ^ n) α := by
    intro n
    have hxq_prod : x * (q ^ n * (x * q ^ n) ^ (p - 1)) = x ^ p * Q ^ n := by
      have hq1' : q ^ n * (q ^ n) ^ (p - 1) = Q ^ n := by
        rw [← hQ_eq, ← Real.rpow_natCast q n, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0,
          ← Real.rpow_natCast (q ^ p) n, ← Real.rpow_mul hq0.le]; congr 1; ring
      rw [Real.mul_rpow hx.le (pow_nonneg hq0.le n),
        show x * (q ^ n * (x ^ (p - 1) * (q ^ n) ^ (p - 1))) =
          (x ^ (p - 1) * x) * (q ^ n * (q ^ n) ^ (p - 1)) by ring,
        rpow_sub_one_mul_self hx, hq1']
    have h1Qpα : qNumberReal q (p * α) * (1 - q) = 1 - Q ^ α := by
      rw [qNumberReal_mul_one_sub hq1, ← Real.rpow_mul hq0.le]
    have hQαz_lt : Q ^ α * Q ^ n < 1 :=
      (mul_le_of_le_one_right (Real.rpow_nonneg hQ0.le α)
        (pow_le_one₀ (n := n) hQ0.le hQ1.le)).trans_lt (Real.rpow_lt_one hQ0.le hQ1 hα)
    have hden_ne : 1 - Q ^ α * Q ^ n ≠ 0 := by linarith
    have hsub1 : pqSubPow p q x (x * q ^ (n + 1)) α =
        (x ^ p) ^ α *
          (TauCeti.qPochhammerInf (Q * Q ^ n) Q /
            TauCeti.qPochhammerInf (Q ^ α * Q ^ n * Q) Q) := by
      rw [pqSubPow_grid_zero_eq hq0 hx (n + 1), hQ_eq, pow_succ']; congr 3; ring
    have hshift1 : TauCeti.qPochhammerInf (Q ^ n) Q =
        (1 - Q ^ n) * TauCeti.qPochhammerInf (Q * Q ^ n) Q := by
      rw [mul_comm Q (Q ^ n)]; exact TauCeti.qPochhammerInf_eq_mul_shift hQ_norm (Q ^ n)
    have hxpa : x ^ p * (x ^ p) ^ (α - 1) = (x ^ p) ^ α := by
      rw [mul_comm (x ^ p), rpow_sub_one_mul_self hxp]
    rw [hsub1, pqSubPow_grid_zero_eq hq0 hx n, pqSubPow_grid_zero_shift hq0 hx n, hQ_eq,
      mul_comm (Q ^ n) Q, hshift1, TauCeti.qPochhammerInf_eq_mul_shift hQ_norm (Q ^ α * Q ^ n)]
    set P1 : ℝ := TauCeti.qPochhammerInf (Q * Q ^ n) Q
    set P2 : ℝ := TauCeti.qPochhammerInf (Q ^ α * Q ^ n * Q) Q
    calc
      qNumberReal q (p * α) * ((1 - q) * x) * (q ^ n * ((x * q ^ n) ^ (p - 1) *
          ((x ^ p) ^ (α - 1) * (P1 / ((1 - Q ^ α * Q ^ n) * P2)))))
          = ((qNumberReal q (p * α) * (1 - q)) *
              ((x * (q ^ n * (x * q ^ n) ^ (p - 1))) * (x ^ p) ^ (α - 1)) * P1) /
              ((1 - Q ^ α * Q ^ n) * P2) := by ring
      _ = ((1 - Q ^ α) * ((x ^ p * (x ^ p) ^ (α - 1)) * Q ^ n) * P1) /
              ((1 - Q ^ α * Q ^ n) * P2) := by rw [h1Qpα, hxq_prod]; ring
      _ = (x ^ p) ^ α * (((1 - Q ^ α * Q ^ n) * P1) / ((1 - Q ^ α * Q ^ n) * P2)) -
            (x ^ p) ^ α * ((1 - Q ^ n) * P1 / ((1 - Q ^ α * Q ^ n) * P2)) := by
            rw [hxpa]; ring
      _ = _ := by rw [mul_div_mul_left P1 P2 hden_ne]
  rw [eq_div_iff hpα_pos.ne', mul_comm _ (qNumberReal q (p * α)), ← mul_assoc, Finset.mul_sum,
    Finset.sum_congr rfl fun n _ ↦ hstep n,
    Finset.sum_range_sub (fun n ↦ pqSubPow p q x (x * q ^ n) α) N,
    pow_zero, mul_one, pqSubPow_self p q hx α, sub_zero]

/-- Boundedness on the $q$-geometric grid $a = x q^N$:
$\lvert J_{a^+, p, q}^\alpha f(x) \rvert \le \frac{([p]_q)^{1-\alpha}}{[p\alpha]_q
\Gamma_{q^p}(\alpha)} (x^p - a^p)_{q^p}^{(\alpha)} M$ for $0 < q < 1$, $0 < p$, $0 < \alpha$,
$0 < x$, $a = x q^N$, and $\lvert f(x q^n) \rvert \le M$ for $0 \le n < N$
(Proposition 4, Eq. 19). -/
theorem abs_pqFracInt_grid_le {p q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) {f : ℝ → ℝ} {x M : ℝ} (hx : 0 < x) (N : ℕ)
    (hf_orb : ∃ M₀, ∀ n : ℕ, |f (x * q ^ n)| ≤ M₀)
    (hf : ∀ n ∈ Finset.range N, |f (x * q ^ n)| ≤ M) :
    |pqFracInt (x * q ^ N) p q α f x| ≤
      ((qNumberReal q p) ^ (1 - α) /
        (qNumberReal q (p * α) * qGammaReal (q ^ p) α)) *
        pqSubPow p q x (x * q ^ N) α * M := by
  have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hpq_pos : 0 < qNumberReal q p := qNumberReal_pos hq0 hq1 hp
  have hΓ_pos : 0 < qGammaReal (q ^ p) α := qGammaReal_pos hqp0 hqp1 hα
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hpre_nn : 0 ≤ ((qNumberReal q p) ^ (1 - α) / qGammaReal (q ^ p) α) * ((1 - q) * x) := by
    positivity
  have hkern_nn : ∀ n : ℕ,
      0 ≤ q ^ n * ((x * q ^ n) ^ (p - 1) * pqSubPow p q x (x * q ^ n * q) (α - 1)) := by
    intro n
    have hsub : 0 < pqSubPow p q x (x * q ^ n * q) (α - 1) := by
      refine pqSubPow_pos hq0 hq1 hp hx (by positivity)
        (by rw [show x * q ^ n * q = x * q ^ (n + 1) by rw [pow_succ]; ring]
            exact mul_lt_of_lt_one_right hx (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n))) ?_
      have hpow : (x * q ^ n * q) ^ p / x ^ p = (q ^ p) ^ (n + 1) := by
        rw [Real.mul_rpow (by positivity) hq0.le, mul_pow_rpow hq0.le hx.le n,
          show x ^ p * (q ^ p) ^ n * q ^ p = x ^ p * (q ^ p) ^ (n + 1) by rw [pow_succ]; ring,
          mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hx p).ne']
      rw [hpow, ← Real.rpow_natCast (q ^ p) (n + 1), ← Real.rpow_add hqp0,
        show α - 1 + ((n + 1 : ℕ) : ℝ) = α + (n : ℝ) by push_cast; ring]
      exact Real.rpow_lt_one hqp0.le hqp1 (by positivity)
    exact mul_nonneg (pow_nonneg hq0.le n)
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) hsub.le)
  have hj := jacksonIntegralOn_grid q
    (fun w ↦ w ^ (p - 1) * f w * pqSubPow p q x (w * q) (α - 1)) x N
    (summable_pqFracInt_zero_series hq0 hq1 hp hα hx hf_orb)
  rw [pqFracInt_of_ne_zero _ p q hα.ne', hj, ← mul_assoc, abs_mul, abs_of_nonneg hpre_nn]
  have hsum_le :
      |∑ n ∈ Finset.range N, q ^ n * ((x * q ^ n) ^ (p - 1) * f (x * q ^ n) *
          pqSubPow p q x (x * q ^ n * q) (α - 1))| ≤
        (∑ n ∈ Finset.range N,
          q ^ n * ((x * q ^ n) ^ (p - 1) * pqSubPow p q x (x * q ^ n * q) (α - 1))) * M := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
    rw [show q ^ n * ((x * q ^ n) ^ (p - 1) * f (x * q ^ n) *
          pqSubPow p q x (x * q ^ n * q) (α - 1)) =
        (q ^ n * ((x * q ^ n) ^ (p - 1) * pqSubPow p q x (x * q ^ n * q) (α - 1))) *
          f (x * q ^ n) by ring, abs_mul, abs_of_nonneg (hkern_nn n)]
    exact mul_le_mul_of_nonneg_left (hf n hn) (hkern_nn n)
  calc
    ((qNumberReal q p) ^ (1 - α) / qGammaReal (q ^ p) α) * ((1 - q) * x) *
        |∑ n ∈ Finset.range N, q ^ n * ((x * q ^ n) ^ (p - 1) * f (x * q ^ n) *
          pqSubPow p q x (x * q ^ n * q) (α - 1))|
        ≤ ((qNumberReal q p) ^ (1 - α) / qGammaReal (q ^ p) α) * ((1 - q) * x) *
            ((∑ n ∈ Finset.range N,
              q ^ n * ((x * q ^ n) ^ (p - 1) * pqSubPow p q x (x * q ^ n * q) (α - 1))) * M) :=
          mul_le_mul_of_nonneg_left hsum_le hpre_nn
    _ = ((qNumberReal q p) ^ (1 - α) /
          (qNumberReal q (p * α) * qGammaReal (q ^ p) α)) *
          pqSubPow p q x (x * q ^ N) α * M := by
          rw [← mul_assoc _ _ M, mul_assoc _ ((1 - q) * x),
            pqSubPow_grid_telescoping hq0 hq1 hp hα hx N]; ring

/-- Uniform grid bound on $[a, b]$ with $a = b q^N$ and $x = b q^m$ ($m \le N$):
$\lvert J_{a^+, p, q}^\alpha f(x) \rvert \le \frac{([p]_q)^{1-\alpha}}{[p\alpha]_q
\Gamma_{q^p}(\alpha)} (b^p - a^p)_{q^p}^{(\alpha)} M$. -/
theorem abs_pqFracInt_grid_le_of_le {p q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) {f : ℝ → ℝ} {b M : ℝ} (hb : 0 < b) {m N : ℕ} (hmN : m ≤ N)
    (hM : 0 ≤ M) (hf_orb : ∃ M₀, ∀ n : ℕ, |f (b * q ^ n)| ≤ M₀)
    (hf : ∀ n ∈ Finset.range N, |f (b * q ^ n)| ≤ M) :
    |pqFracInt (b * q ^ N) p q α f (b * q ^ m)| ≤
      ((qNumberReal q p) ^ (1 - α) /
        (qNumberReal q (p * α) * qGammaReal (q ^ p) α)) *
        pqSubPow p q b (b * q ^ N) α * M := by
  have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hpq_pos : 0 < qNumberReal q p := qNumberReal_pos hq0 hq1 hp
  have hpα_pos : 0 < qNumberReal q (p * α) := qNumberReal_pos hq0 hq1 (mul_pos hp hα)
  have hΓ_pos : 0 < qGammaReal (q ^ p) α := qGammaReal_pos hqp0 hqp1 hα
  have hxm : 0 < b * q ^ m := mul_pos hb (pow_pos hq0 m)
  have ha_eq : b * q ^ N = (b * q ^ m) * q ^ (N - m) := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hmN]
  obtain ⟨M₀, hM₀⟩ := hf_orb
  have horb_m : ∃ M₁, ∀ n : ℕ, |f ((b * q ^ m) * q ^ n)| ≤ M₁ := ⟨M₀, fun n ↦ by
    rw [mul_assoc, ← pow_add]; exact hM₀ (m + n)⟩
  have hbound_m : ∀ n ∈ Finset.range (N - m), |f ((b * q ^ m) * q ^ n)| ≤ M := fun n hn ↦ by
    rw [mul_assoc, ← pow_add]
    exact hf (m + n) (Finset.mem_range.mpr (by have := Finset.mem_range.mp hn; omega))
  have hconst_nn :
      0 ≤ (qNumberReal q p) ^ (1 - α) / (qNumberReal q (p * α) * qGammaReal (q ^ p) α) := by
    positivity
  calc
    |pqFracInt (b * q ^ N) p q α f (b * q ^ m)|
        = |pqFracInt ((b * q ^ m) * q ^ (N - m)) p q α f (b * q ^ m)| := by rw [← ha_eq]
    _ ≤ ((qNumberReal q p) ^ (1 - α) /
          (qNumberReal q (p * α) * qGammaReal (q ^ p) α)) *
          pqSubPow p q (b * q ^ m) (b * q ^ N) α * M := by
          rw [ha_eq]; exact abs_pqFracInt_grid_le hq0 hq1 hp hα hxm (N - m) horb_m hbound_m
    _ ≤ ((qNumberReal q p) ^ (1 - α) /
          (qNumberReal q (p * α) * qGammaReal (q ^ p) α)) *
          pqSubPow p q b (b * q ^ N) α * M :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pqSubPow_grid_mono hq0 hq1 hp hα hb hmN) hconst_nn) hM

end Proposition2

/-! ### Proposition 5: Inversion identities (Eqs. 20–21) and grid semigroup law -/

section Proposition3

/-- Left-inverse identity at $a = 0$:
$({}^c D_{0^+, p, q}^\alpha (J_{0^+, p, q}^\alpha f))(x) = f(x)$ for $0 < q < 1$, $0 < p$,
$0 < \alpha < 1$, $0 < x$, and bounded $f$ on $[0, x]$ (Proposition 5, Eq. 20 at $a = 0$). -/
theorem caputoPQDeriv_pqFracInt_zero {p q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα0 : 0 < α) (hα1 : α < 1) {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf : ∃ M, ∀ t ∈ Set.Icc 0 x, |f t| ≤ M) :
    caputoPQDeriv 0 p q α (pqFracInt 0 p q α f) x = f x := by
  obtain ⟨M, hM⟩ := hf
  have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hpq_pos : 0 < qNumberReal q p := qNumberReal_pos hq0 hq1 hp
  have hg_bdd : ∀ {T : ℝ}, 0 ≤ T → T ≤ x ^ p →
      ∀ u ∈ Set.Icc 0 T, |f (u ^ (1 / p))| ≤ M := by
    intro T _ hTx u hu
    have hup_le : u ^ (1 / p) ≤ x :=
      (Real.rpow_le_rpow hu.1 (hu.2.trans hTx) (one_div_nonneg.mpr hp.le)).trans_eq
        (rpow_rpow_inv_eq' hp hx.le)
    exact hM _ ⟨Real.rpow_nonneg hu.1 _, hup_le⟩
  have hcomp_y : ∀ {y : ℝ}, 0 < y → y ≤ x →
      pqFracInt 0 p q (1 - α) (pqFracInt 0 p q α f) y =
        (qNumberReal q p) ^ (-1 : ℝ) * qFracInt (q ^ p) 1 (fun u ↦ f (u ^ (1 / p))) (y ^ p) := by
    intro y hy hyx
    have hyp : 0 ≤ y ^ p := Real.rpow_nonneg hy.le p
    have hyp_le : y ^ p ≤ x ^ p := Real.rpow_le_rpow hy.le hyx hp.le
    have hinner : ∀ s ∈ Set.Icc 0 (y ^ p),
        pqFracInt 0 p q α f (s ^ (1 / p)) =
          (qNumberReal q p) ^ (-α) * qFracInt (q ^ p) α (fun u ↦ f (u ^ (1 / p))) s := by
      intro s hs
      rw [pqFracInt_zero_eq_qFracInt_of_nonneg hq0 hq1 hp hα0 f (Real.rpow_nonneg hs.1 _),
        rpow_inv_rpow_eq' hp hs.1]
    rw [pqFracInt_zero_eq_qFracInt hq0 hq1 hp h1α _ hy,
      qFracInt_congr hqp0.le hqp1.le (1 - α) hyp hinner,
      qFracInt_const_mul,
      qFracInt_qFracInt hqp0 hqp1 h1α hα0 hyp ⟨M, hg_bdd hyp hyp_le⟩,
      sub_add_cancel, ← mul_assoc, ← Real.rpow_add hpq_pos,
      show -(1 - α) + -α = (-1 : ℝ) by ring]
  rw [caputoPQDeriv_def, pqRLDeriv_of_lt_one 0 p q hα0 hα1, ← pqDiffOp_def]
  have hsub0 : (fun w ↦ pqFracInt 0 p q α f w - pqFracInt 0 p q α f 0) =
      pqFracInt 0 p q α f := by
    ext w; rw [pqFracInt_zero_at_zero p q hα0.ne', sub_zero]
  rw [hsub0, pqDiffOp_eq_qDeriv_rpow hq0 hq1 hp _ hx,
    qDeriv_of_ne_zero (Real.rpow_pos_of_pos hx p).ne']
  have hqx_pos : 0 < q * x := mul_pos hq0 hx
  have hqx_le : q * x ≤ x := mul_le_of_le_one_left hx.le hq1.le
  have harg1 : (x ^ p) ^ (1 / p) = x := rpow_rpow_inv_eq' hp hx.le
  have harg2 : ((q ^ p) * (x ^ p)) ^ (1 / p) = q * x := by
    rw [← Real.mul_rpow hq0.le hx.le, rpow_rpow_inv_eq' hp hqx_pos.le]
  rw [harg1, harg2, hcomp_y hx le_rfl, hcomp_y hqx_pos hqx_le]
  have hq_arg : (q * x) ^ p = q ^ p * x ^ p := Real.mul_rpow hq0.le hx.le
  rw [hq_arg, ← mul_sub, ← mul_div_assoc', ← qDeriv_of_ne_zero (Real.rpow_pos_of_pos hx p).ne',
    qDeriv_qFracInt hqp0 hqp1 one_pos (Real.rpow_pos_of_pos hx p)
      ⟨M, hg_bdd (Real.rpow_nonneg hx.le p) le_rfl⟩]
  simp only [sub_self, Real.rpow_zero, one_mul]
  rw [tsum_eq_single 0]
  · simp only [TauCeti.qPochhammer_zero, div_one, pow_zero, mul_one, one_mul]
    rw [rpow_rpow_inv_eq' hp hx.le, ← mul_assoc, Real.rpow_neg_one,
      mul_inv_cancel₀ hpq_pos.ne', one_mul]
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [TauCeti.qPochhammer_one_left_succ]

/-- Left-inverse identity at $a = 0$ for continuous $f$ on $[0, x]$:
$({}^c D_{0^+, p, q}^\alpha (J_{0^+, p, q}^\alpha f))(x) = f(x)$ for $0 < q < 1$, $0 < p$,
$0 < \alpha < 1$, $0 < x$, and `ContinuousOn f (Set.Icc 0 x)`. -/
theorem caputoPQDeriv_pqFracInt_zero_of_continuousOn {p q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα0 : 0 < α) (hα1 : α < 1) {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf : ContinuousOn f (Set.Icc 0 x)) :
    caputoPQDeriv 0 p q α (pqFracInt 0 p q α f) x = f x := by
  obtain ⟨t₀, _, ht₀⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr hx.le⟩ hf.abs
  exact caputoPQDeriv_pqFracInt_zero hq0 hq1 hp hα0 hα1 hx ⟨|f t₀|, fun t ht ↦ ht₀ ht⟩

/-- Right-inverse Fundamental Theorem at $a = 0$:
$J_{0^+, p, q}^\alpha ({}^c D_{0^+, p, q}^\alpha f)(x) = f(x) - f(0)$ for $0 < q < 1$, $0 < p$,
$0 < \alpha < 1$, $0 \le x$, `ContinuousAt f 0`, and bounded $w^{1-p} D_q f(w)$ on $(0, x]$
(Proposition 5, Eq. 21 at $a = 0$). -/
theorem pqFracInt_caputoPQDeriv_zero {p q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα0 : 0 < α) (hα1 : α < 1) {f : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hf0 : ContinuousAt f 0) (hf : ∃ M, ∀ w ∈ Set.Ioc 0 x, |pqDiffOp p q f w| ≤ M) :
    pqFracInt 0 p q α (caputoPQDeriv 0 p q α f) x = f x - f 0 := by
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [pqFracInt_zero_at_zero p q hα0.ne', sub_self]
  · obtain ⟨M, hM⟩ := hf
    have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
    have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    have hpq_pos : 0 < qNumberReal q p := qNumberReal_pos hq0 hq1 hp
    let g : ℝ → ℝ := fun s ↦ f (s ^ (1 / p))
    have hg0 : g 0 = f 0 := by dsimp only [g]; rw [Real.zero_rpow (one_div_ne_zero hp.ne')]
    have hcont_g0 : ContinuousAt g 0 := by
      have hc : Tendsto (fun s : ℝ ↦ s ^ (1 / p)) (nhds (0 : ℝ)) (nhds ((0 : ℝ) ^ (1 / p))) :=
        ((continuous_id.rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le)).continuousAt).tendsto
      rw [Real.zero_rpow (one_div_ne_zero hp.ne')] at hc
      change Tendsto (f ∘ fun s : ℝ ↦ s ^ (1 / p)) (nhds 0) (nhds (g 0))
      rw [hg0]; exact hf0.tendsto.comp hc
    have hdg_bdd : ∀ s ∈ Set.Ioc 0 (x ^ p), |qDeriv (q ^ p) g s| ≤ M / qNumberReal q p := by
      intro s hs
      have hsp_pos : 0 < s ^ (1 / p) := Real.rpow_pos_of_pos hs.1 _
      have hsp_le : s ^ (1 / p) ≤ x :=
        (Real.rpow_le_rpow hs.1.le hs.2 (one_div_nonneg.mpr hp.le)).trans_eq
          (rpow_rpow_inv_eq' hp hxpos.le)
      have hrel := pqDiffOp_eq_qDeriv_rpow hq0 hq1 hp f hsp_pos
      rw [rpow_inv_rpow_eq' hp hs.1.le] at hrel
      rw [le_div_iff₀' hpq_pos, ← abs_of_pos hpq_pos, ← abs_mul, ← hrel]
      exact hM _ ⟨hsp_pos, hsp_le⟩
    have hdg_icc : ∀ {T : ℝ}, 0 ≤ T → T ≤ x ^ p →
        ∃ M₁, ∀ s ∈ Set.Icc 0 T, |qDeriv (q ^ p) g s| ≤ M₁ := fun _ hTx ↦
      ⟨max (M / qNumberReal q p) |qDeriv (q ^ p) g 0|, fun s hs ↦ hs.1.eq_or_lt.elim
        (fun h ↦ h ▸ le_max_right _ _)
        (fun hspos ↦ (hdg_bdd s ⟨hspos, hs.2.trans hTx⟩).trans (le_max_left _ _))⟩
    have hcap_rel : ∀ {w : ℝ}, 0 < w → w ≤ x →
        caputoPQDeriv 0 p q α f w =
          (qNumberReal q p) ^ α * caputoQDeriv (q ^ p) α g (w ^ p) := by
      intro w hw hwx
      have hwp : 0 < w ^ p := Real.rpow_pos_of_pos hw p
      have hwp_le : w ^ p ≤ x ^ p := Real.rpow_le_rpow hw.le hwx hp.le
      have hq_fn : ∀ {y : ℝ}, 0 < y →
          pqFracInt 0 p q (1 - α) (fun u ↦ f u - f 0) y =
            (qNumberReal q p) ^ (-(1 - α)) *
              qFracInt (q ^ p) (1 - α) (fun s ↦ g s - g 0) (y ^ p) := fun {y} hy ↦ by
        rw [pqFracInt_zero_eq_qFracInt hq0 hq1 hp h1α _ hy]
        congr 2; ext s; dsimp only [g]; rw [Real.zero_rpow (one_div_ne_zero hp.ne')]
      rw [caputoPQDeriv_def, pqRLDeriv_of_lt_one 0 p q hα0 hα1, ← pqDiffOp_def,
        pqDiffOp_eq_qDeriv_rpow hq0 hq1 hp _ hw, qDeriv_of_ne_zero hwp.ne',
        rpow_rpow_inv_eq' hp hw.le,
        show ((q ^ p) * (w ^ p)) ^ (1 / p) = q * w by
          rw [← Real.mul_rpow hq0.le hw.le, rpow_rpow_inv_eq' hp (mul_pos hq0 hw).le],
        hq_fn hw, hq_fn (mul_pos hq0 hw), Real.mul_rpow hq0.le hw.le, ← mul_sub,
        ← mul_div_assoc', ← qDeriv_of_ne_zero hwp.ne']
      have hsub_eq_int : ∀ s ∈ Set.Icc 0 (w ^ p),
          g s - g 0 = qFracInt (q ^ p) 1 (qDeriv (q ^ p) g) s := by
        intro s hs
        have hstep := qFracInt_caputoQDeriv hqp0 hqp1 (show (0 : ℝ) < 1 / 2 by norm_num)
          (show (1 / 2 : ℝ) < 1 by norm_num) hs.1 hcont_g0
          ⟨M / qNumberReal q p, fun u hu ↦ hdg_bdd u ⟨hu.1, hu.2.trans (hs.2.trans hwp_le)⟩⟩
        have hcap12 : caputoQDeriv (q ^ p) (1 / 2) g =
            qFracInt (q ^ p) (1 / 2) (qDeriv (q ^ p) g) := by
          ext u; rw [caputoQDeriv_of_lt_one (q ^ p) (by norm_num) (by norm_num) g u]; norm_num
        rw [hcap12, qFracInt_qFracInt hqp0 hqp1 (by norm_num) (by norm_num) hs.1
          (hdg_icc hs.1 (hs.2.trans hwp_le)),
          show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num] at hstep
        exact hstep.symm
      have hqwp_le : q ^ p * w ^ p ≤ w ^ p := mul_le_of_le_one_left hwp.le hqp1.le
      have hderiv_congr :
          qDeriv (q ^ p) (qFracInt (q ^ p) (1 - α) (fun s ↦ g s - g 0)) (w ^ p) =
            qDeriv (q ^ p) (qFracInt (q ^ p) (1 - α + 1) (qDeriv (q ^ p) g)) (w ^ p) := by
        rw [qDeriv_of_ne_zero hwp.ne', qDeriv_of_ne_zero hwp.ne',
          qFracInt_congr hqp0.le hqp1.le (1 - α) hwp.le hsub_eq_int,
          qFracInt_congr hqp0.le hqp1.le (1 - α) (mul_nonneg hqp0.le hwp.le)
            (fun s hs ↦ hsub_eq_int s ⟨hs.1, hs.2.trans hqwp_le⟩),
          qFracInt_qFracInt hqp0 hqp1 h1α one_pos hwp.le (hdg_icc hwp.le hwp_le),
          qFracInt_qFracInt hqp0 hqp1 h1α one_pos (mul_nonneg hqp0.le hwp.le)
            (hdg_icc (mul_nonneg hqp0.le hwp.le) (hqwp_le.trans hwp_le))]
      have hpq_pow :
          qNumberReal q p * (qNumberReal q p) ^ (-(1 - α)) = (qNumberReal q p) ^ α := by
        rw [mul_comm, ← Real.rpow_add_one hpq_pos.ne', show -(1 - α) + 1 = α by ring]
      rw [hderiv_congr, qDeriv_qFracInt hqp0 hqp1 (by linarith) hwp (hdg_icc hwp.le hwp_le),
        show (1 - α) + 1 - 1 = 1 - α by ring,
        ← qFracInt_eq_tsum hqp0 hqp1 h1α (qDeriv (q ^ p) g) hwp,
        ← caputoQDeriv_of_lt_one (q ^ p) hα0 hα1 g (w ^ p), ← mul_assoc, hpq_pow]
    have hxp_pos : 0 < x ^ p := Real.rpow_pos_of_pos hxpos p
    rw [pqFracInt_zero_eq_qFracInt hq0 hq1 hp hα0 _ hxpos,
      qFracInt_of_pos hα0.ne' _ hxp_pos, jacksonIntegral_def]
    have htsum_eq :
        (∑' n : ℕ, (q ^ p) ^ n * (qSubPow (q ^ p) (x ^ p) ((q ^ p) * (x ^ p * (q ^ p) ^ n))
            (α - 1) * caputoPQDeriv 0 p q α f ((x ^ p * (q ^ p) ^ n) ^ (1 / p)))) =
          (qNumberReal q p) ^ α * ∑' n : ℕ, (q ^ p) ^ n *
            (qSubPow (q ^ p) (x ^ p) ((q ^ p) * (x ^ p * (q ^ p) ^ n)) (α - 1) *
              caputoQDeriv (q ^ p) α g (x ^ p * (q ^ p) ^ n)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      have hsn_pos : 0 < x ^ p * (q ^ p) ^ n := mul_pos hxp_pos (pow_pos hqp0 n)
      have hsp_le : (x ^ p * (q ^ p) ^ n) ^ (1 / p) ≤ x :=
        (Real.rpow_le_rpow hsn_pos.le
          (mul_le_of_le_one_right hxp_pos.le (pow_le_one₀ hqp0.le hqp1.le))
          (one_div_nonneg.mpr hp.le)).trans_eq (rpow_rpow_inv_eq' hp hxpos.le)
      rw [hcap_rel (Real.rpow_pos_of_pos hsn_pos _) hsp_le, rpow_inv_rpow_eq' hp hsn_pos.le]; ring
    rw [htsum_eq]
    have hcap_thm := qFracInt_caputoQDeriv hqp0 hqp1 hα0 hα1 hxp_pos.le hcont_g0
      ⟨M / qNumberReal q p, hdg_bdd⟩
    rw [qFracInt_of_pos hα0.ne' _ hxp_pos, jacksonIntegral_def] at hcap_thm
    set S : ℝ := ∑' n : ℕ, (q ^ p) ^ n *
      (qSubPow (q ^ p) (x ^ p) ((q ^ p) * (x ^ p * (q ^ p) ^ n)) (α - 1) *
        caputoQDeriv (q ^ p) α g (x ^ p * (q ^ p) ^ n))
    rw [show (qNumberReal q p) ^ (-α) * ((qGammaReal (q ^ p) α)⁻¹ * ((1 - q ^ p) * x ^ p *
          ((qNumberReal q p) ^ α * S))) =
        ((qNumberReal q p) ^ (-α) * (qNumberReal q p) ^ α) *
          ((qGammaReal (q ^ p) α)⁻¹ * ((1 - q ^ p) * x ^ p * S)) by ring,
      ← Real.rpow_add hpq_pos, neg_add_cancel, Real.rpow_zero, one_mul, hcap_thm, hg0]
    dsimp only [g]; rw [rpow_rpow_inv_eq' hp hxpos.le]

private lemma pqSubPow_grid_eq_zero_of_le {p q α x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hx : 0 < x) {k m : ℕ} (hkm : k ≤ m) :
    pqSubPow p q (x * q ^ m) (x * q ^ k) α = 0 := by
  set Q : ℝ := q ^ p
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hq0 p
  have hQ1 : Q < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hQ_norm : ‖Q‖ < 1 := by rw [Real.norm_of_nonneg hQ0.le]; exact hQ1
  have hxm_pos : 0 < (x * q ^ m) ^ p := Real.rpow_pos_of_pos (mul_pos hx (pow_pos hq0 m)) p
  have hratio : (x * q ^ k) ^ p / (x * q ^ m) ^ p = (Q ^ (m - k))⁻¹ := by
    rw [Real.mul_rpow hx.le (pow_nonneg hq0.le k), Real.mul_rpow hx.le (pow_nonneg hq0.le m),
      mul_div_mul_left _ _ (Real.rpow_pos_of_pos hx p).ne', ← Real.rpow_natCast q k,
      ← Real.rpow_natCast q m, ← Real.rpow_mul hq0.le, ← Real.rpow_mul hq0.le,
      ← Real.rpow_sub hq0]
    dsimp only [Q]
    rw [show (k : ℝ) * p - (m : ℝ) * p = -(p * ((m - k : ℕ) : ℝ)) by rw [Nat.cast_sub hkm]; ring,
      Real.rpow_neg hq0.le, Real.rpow_mul hq0.le, Real.rpow_natCast]
  rw [pqSubPow_def, qSubPow_def]
  simp only [hxm_pos.not_ge, ↓reduceIte]
  change ((x * q ^ m) ^ p) ^ α *
      (TauCeti.qPochhammerInf ((x * q ^ k) ^ p / (x * q ^ m) ^ p) Q /
        TauCeti.qPochhammerInf (Q ^ α * ((x * q ^ k) ^ p / (x * q ^ m) ^ p)) Q) = 0
  rw [hratio, TauCeti.qPochhammerInf_eq_qPochhammer_mul hQ_norm ((Q ^ (m - k))⁻¹) (m - k + 1),
    qPochhammer_inv_pow_eq_zero_of_lt hQ0.ne' (Nat.lt_succ_self (m - k)), zero_mul, zero_div,
    mul_zero]

private lemma pqFracInt_grid_eq_zero_of_le {p q ν : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hν : 0 < ν) {g : ℝ → ℝ} {x : ℝ} (hx : 0 < x) {N m : ℕ} (hNm : N ≤ m)
    (hg : ∃ M, ∀ k : ℕ, |g (x * q ^ k)| ≤ M) :
    pqFracInt (x * q ^ N) p q ν g (x * q ^ m) = 0 := by
  let d : ℕ := m - N
  have hm_eq : m = N + d := by omega
  let y : ℝ := x * q ^ m
  have hy : 0 < y := mul_pos hx (pow_pos hq0 m)
  obtain ⟨M, hM⟩ := hg
  have horb_y : ∃ M₁, ∀ j : ℕ, |g (y * q ^ j)| ≤ M₁ := ⟨M, fun j ↦ by
    dsimp only [y]; rw [mul_assoc, ← pow_add]; exact hM (m + j)⟩
  have harg_eq : ∀ j : ℕ, x * q ^ N * q ^ (j + d) = y * q ^ j := fun j ↦ by
    dsimp only [y]; rw [hm_eq, mul_assoc, ← pow_add, mul_assoc, ← pow_add]; congr 2; omega
  have hs_y := summable_pqFracInt_zero_series hq0 hq1 hp hν hy horb_y
  have hs_a : Summable fun j : ℕ ↦
      q ^ j * ((x * q ^ N * q ^ j) ^ (p - 1) * g (x * q ^ N * q ^ j) *
        pqSubPow p q y (x * q ^ N * q ^ j * q) (ν - 1)) := by
    rw [← summable_nat_add_iff d]
    refine (hs_y.mul_left (q ^ d)).congr fun j ↦ ?_
    rw [harg_eq j, pow_add, mul_comm (q ^ j) (q ^ d)]; ring
  rw [pqFracInt_of_ne_zero _ p q hν.ne', jacksonIntegralOn_def, jacksonIntegral_def,
    jacksonIntegral_def, ← hs_a.sum_add_tsum_nat_add d]
  have hhead : (∑ j ∈ Finset.range d,
      q ^ j * ((x * q ^ N * q ^ j) ^ (p - 1) * g (x * q ^ N * q ^ j) *
        pqSubPow p q y (x * q ^ N * q ^ j * q) (ν - 1))) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hjd : j < d := Finset.mem_range.mp hj
      have hsub0 : pqSubPow p q y (x * q ^ N * q ^ j * q) (ν - 1) = 0 := by
        dsimp only [y]
        rw [show x * q ^ N * q ^ j * q = x * q ^ (N + j + 1) by
          rw [mul_assoc x (q ^ N) (q ^ j), ← pow_add, mul_assoc x, ← pow_succ]]
        exact pqSubPow_grid_eq_zero_of_le hq0 hq1 hp hx (by omega)
      rw [hsub0, mul_zero, mul_zero]
  have htail :
      (1 - q) * (x * q ^ N) * ∑' j : ℕ,
          q ^ (j + d) * ((x * q ^ N * q ^ (j + d)) ^ (p - 1) * g (x * q ^ N * q ^ (j + d)) *
            pqSubPow p q y (x * q ^ N * q ^ (j + d) * q) (ν - 1)) =
        (1 - q) * y * ∑' j : ℕ,
          q ^ j * ((y * q ^ j) ^ (p - 1) * g (y * q ^ j) *
            pqSubPow p q y (y * q ^ j * q) (ν - 1)) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have hy_eq : x * q ^ N * q ^ d = y := by dsimp only [y]; rw [hm_eq, mul_assoc, ← pow_add]
    rw [harg_eq j, pow_add, ← hy_eq]; ring
  rw [hhead, zero_add, htail, sub_self, mul_zero]

private lemma caputoPQDeriv_grid_eq_zero_of_le {p q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα0 : 0 < α) (hα1 : α < 1) {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x) {N m : ℕ}
    (hNm : N ≤ m) (hf : ∃ M, ∀ k : ℕ, |f (x * q ^ k)| ≤ M) :
    caputoPQDeriv (x * q ^ N) p q α f (x * q ^ m) = 0 := by
  have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hpq_pos : 0 < qNumberReal q p := qNumberReal_pos hq0 hq1 hp
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hxm_ne : x * q ^ m ≠ 0 := (mul_pos hx (pow_pos hq0 m)).ne'
  obtain ⟨M, hM⟩ := hf
  have hdiff : ∃ M₀, ∀ k : ℕ, |f (x * q ^ k) - f (x * q ^ N)| ≤ M₀ :=
    ⟨M + |f (x * q ^ N)|, fun k ↦ (abs_sub _ _).trans (add_le_add_left (hM k) _)⟩
  have h1 := pqFracInt_grid_eq_zero_of_le hq0 hq1 hp h1α (g := fun w ↦ f w - f (x * q ^ N)) hx hNm
    hdiff
  have h2 := pqFracInt_grid_eq_zero_of_le hq0 hq1 hp h1α (g := fun w ↦ f w - f (x * q ^ N)) hx
    (by omega : N ≤ m + 1) hdiff
  rw [pqFracInt_of_ne_zero _ p q h1α.ne', show 1 - (1 - α) = α by ring,
    show 1 - α - 1 = -α by ring] at h1 h2
  have hc_ne : (qNumberReal q p) ^ α / qGammaReal (q ^ p) (1 - α) ≠ 0 :=
    div_ne_zero (Real.rpow_pos_of_pos hpq_pos α).ne' (qGammaReal_pos hqp0 hqp1 h1α).ne'
  rw [caputoPQDeriv_of_lt_one (x * q ^ N) p q hα0 hα1, qDeriv_of_ne_zero hxm_ne,
    show q * (x * q ^ m) = x * q ^ (m + 1) by rw [pow_succ]; ring,
    (mul_eq_zero.mp h1).resolve_left hc_ne, (mul_eq_zero.mp h2).resolve_left hc_ne,
    sub_self, zero_div, mul_zero, mul_zero]

/-- Discrete semigroup law on the $q$-geometric grid $a = x q^N$:
$J_{a^+, p, q}^\mu (J_{a^+, p, q}^\nu g)(x) = J_{a^+, p, q}^{\mu + \nu} g(x)$ for
$0 < q < 1$, $0 < p$, $0 < \mu$, $0 < \nu$, $0 < x$, and $q$-orbit-bounded $g$. -/
theorem pqFracInt_pqFracInt_grid {p q μ ν : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hμ : 0 < μ) (hν : 0 < ν) {g : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (N : ℕ)
    (hg : ∃ M, ∀ n : ℕ, |g (x * q ^ n)| ≤ M) :
    pqFracInt (x * q ^ N) p q μ (pqFracInt (x * q ^ N) p q ν g) x =
      pqFracInt (x * q ^ N) p q (μ + ν) g x := by
  have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hq_norm : ‖q ^ p‖ < 1 := by rw [Real.norm_of_nonneg hqp0.le]; exact hqp1
  have hpq_pos : 0 < qNumberReal q p := qNumberReal_pos hq0 hq1 hp
  have h1qp : 0 < 1 - q ^ p := sub_pos.mpr hqp1
  have hinner_orb := exists_grid_orbit_bound (pqFracInt (x * q ^ N) p q ν g) N
    fun m hm ↦ pqFracInt_grid_eq_zero_of_le hq0 hq1 hp hν hx hm hg
  rw [pqFracInt_grid_eq_sum hq0 hq1 hp hμ hx N hinner_orb,
    pqFracInt_grid_eq_sum hq0 hq1 hp (add_pos hμ hν) hx N hg]
  let Φ : ℕ → ℕ → ℝ := fun m r ↦
    qBinomCoeff (q ^ p) μ m * (q ^ p) ^ m *
      (((q ^ p) ^ ν) ^ m * (qBinomCoeff (q ^ p) ν r * (q ^ p) ^ r * g (x * q ^ (m + r))))
  have houter_sum :
      (∑ m ∈ Finset.range N,
          qBinomCoeff (q ^ p) μ m * (q ^ p) ^ m * pqFracInt (x * q ^ N) p q ν g (x * q ^ m)) =
        (qNumberReal q p) ^ (-ν) * (1 - q ^ p) ^ ν * x ^ (p * ν) *
          ∑ m ∈ Finset.range N, ∑ r ∈ Finset.range (N - m), Φ m r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [pqFracInt_grid_eval_sub hq0 hq1 hp hν hx (Finset.mem_range.mp hm) hg,
      show qBinomCoeff (q ^ p) μ m * (q ^ p) ^ m *
          ((qNumberReal q p) ^ (-ν) * (1 - q ^ p) ^ ν * x ^ (p * ν) * ((q ^ p) ^ ν) ^ m *
            ∑ r ∈ Finset.range (N - m),
              qBinomCoeff (q ^ p) ν r * (q ^ p) ^ r * g (x * q ^ (m + r))) =
        (qNumberReal q p) ^ (-ν) * (1 - q ^ p) ^ ν * x ^ (p * ν) *
          (qBinomCoeff (q ^ p) μ m * (q ^ p) ^ m * ((q ^ p) ^ ν) ^ m *
            ∑ r ∈ Finset.range (N - m),
              qBinomCoeff (q ^ p) ν r * (q ^ p) ^ r * g (x * q ^ (m + r))) by ring,
      Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun r _ ↦ by dsimp only [Φ]; ring)
  have hswap :
      (∑ m ∈ Finset.range N, ∑ r ∈ Finset.range (N - m), Φ m r) =
        ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1), Φ m (k - m) := by
    have hrow : ∀ m ∈ Finset.range N,
        (∑ r ∈ Finset.range (N - m), Φ m r) =
          ∑ k ∈ Finset.range N, if m ≤ k then Φ m (k - m) else 0 := by
      intro m hm
      have hmN : m < N := Finset.mem_range.mp hm
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun r _ ↦ m + r)
        (fun r hr ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega), Nat.le_add_right m r⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ by
          obtain ⟨hkN, hmk⟩ := Finset.mem_filter.mp hk
          have := Finset.mem_range.mp hkN
          exact ⟨k - m, Finset.mem_range.mpr (by omega), Nat.add_sub_of_le hmk⟩)
        (fun _ _ ↦ by simp)
    rw [Finset.sum_congr rfl hrow, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k < N := Finset.mem_range.mp hk
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext m; simp only [Finset.mem_filter, Finset.mem_range]; constructor <;> intro h <;> omega
  have hconv : ∀ k : ℕ,
      (∑ m ∈ Finset.range (k + 1), Φ m (k - m)) =
        qBinomCoeff (q ^ p) (μ + ν) k * (q ^ p) ^ k * g (x * q ^ k) := by
    intro k
    have hterm : ∀ m ∈ Finset.range (k + 1),
        Φ m (k - m) =
          (qBinomCoeff (q ^ p) μ m * ((q ^ p) ^ ν) ^ m * qBinomCoeff (q ^ p) ν (k - m)) *
            ((q ^ p) ^ k * g (x * q ^ k)) := by
      intro m hm
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      dsimp only [Φ]
      rw [Nat.add_sub_of_le hmk,
        show qBinomCoeff (q ^ p) μ m * (q ^ p) ^ m *
            (((q ^ p) ^ ν) ^ m *
              (qBinomCoeff (q ^ p) ν (k - m) * (q ^ p) ^ (k - m) * g (x * q ^ k))) =
          (qBinomCoeff (q ^ p) μ m * ((q ^ p) ^ ν) ^ m * qBinomCoeff (q ^ p) ν (k - m)) *
            (((q ^ p) ^ m * (q ^ p) ^ (k - m)) * g (x * q ^ k)) by ring,
        ← pow_add, Nat.add_sub_of_le hmk]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hqb := qBinomial_convolution hq_norm ((q ^ p) ^ μ) ((q ^ p) ^ ν) k
    rw [← Real.rpow_add hqp0] at hqb
    dsimp only [qBinomCoeff]; rw [hqb, mul_assoc]
  dsimp only [qBinomCoeff] at houter_sum hconv
  rw [houter_sum, hswap, Finset.sum_congr rfl (fun k _ ↦ hconv k), ← mul_assoc,
    show (qNumberReal q p) ^ (-μ) * (1 - q ^ p) ^ μ * x ^ (p * μ) *
        ((qNumberReal q p) ^ (-ν) * (1 - q ^ p) ^ ν * x ^ (p * ν)) =
      ((qNumberReal q p) ^ (-μ) * (qNumberReal q p) ^ (-ν)) *
        ((1 - q ^ p) ^ μ * (1 - q ^ p) ^ ν) * (x ^ (p * μ) * x ^ (p * ν)) by ring,
    ← Real.rpow_add hpq_pos, ← Real.rpow_add h1qp, ← Real.rpow_add hx,
    show -μ + -ν = -(μ + ν) by ring, show p * μ + p * ν = p * (μ + ν) by ring]

private lemma orbit_bound_of_pqDiffOp_bound {p q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) {f : ℝ → ℝ} {x M : ℝ} (hx : 0 < x)
    (hf : ∀ n : ℕ, |pqDiffOp p q f (x * q ^ n)| ≤ M) :
    ∃ M₀, ∀ n : ℕ, |f (x * q ^ n)| ≤ M₀ := by
  have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hpq_pos : 0 < qNumberReal q p := qNumberReal_pos hq0 hq1 hp
  have h1qp : 0 < 1 - q ^ p := sub_pos.mpr hqp1
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf 0)
  let C : ℝ := ((1 - q ^ p) / qNumberReal q p) * x ^ p * M
  have hC : 0 ≤ C := by positivity
  refine ⟨|f x| + C / (1 - q ^ p), fun n ↦ ?_⟩
  have h1q_eq : 1 - q = (1 - q ^ p) / qNumberReal q p :=
    eq_div_of_mul_eq hpq_pos.ne' (by rw [mul_comm]; exact qNumberReal_mul_one_sub hq1)
  have hterm_le : ∀ j : ℕ,
      |(1 - q) * x * (q ^ j * qDeriv q f (x * q ^ j))| ≤ C * (q ^ p) ^ j := by
    intro j
    have hxqj : 0 < x * q ^ j := mul_pos hx (pow_pos hq0 j)
    have hcoeff_nn : 0 ≤ ((1 - q ^ p) / qNumberReal q p) * x ^ p * (q ^ p) ^ j := by positivity
    rw [show (1 - q) * x * (q ^ j * qDeriv q f (x * q ^ j)) =
          ((1 - q ^ p) / qNumberReal q p) * x ^ p * (q ^ p) ^ j * pqDiffOp p q f (x * q ^ j) by
        rw [pqDiffOp_def,
          show (1 - q) * x * (q ^ j * qDeriv q f (x * q ^ j)) =
            (1 - q) * ((x * q ^ j) * ((x * q ^ j) ^ (p - 1) * (x * q ^ j) ^ (1 - p))) *
              qDeriv q f (x * q ^ j) by rw [rpow_sub_one_mul_rpow_one_sub hxqj, mul_one]; ring,
          show (1 - q) * ((x * q ^ j) * ((x * q ^ j) ^ (p - 1) * (x * q ^ j) ^ (1 - p))) *
              qDeriv q f (x * q ^ j) =
            (1 - q) * ((x * q ^ j) ^ (p - 1) * (x * q ^ j)) *
              ((x * q ^ j) ^ (1 - p) * qDeriv q f (x * q ^ j)) by ring,
          rpow_sub_one_mul_self hxqj, mul_pow_rpow hq0.le hx.le j, h1q_eq]; ring,
      abs_mul, abs_of_nonneg hcoeff_nn]
    dsimp only [C]
    exact (mul_le_mul_of_nonneg_left (hf j) hcoeff_nn).trans_eq (by ring)
  have hsum_le : |f x - f (x * q ^ n)| ≤ C / (1 - q ^ p) := by
    rw [← sum_range_qDeriv_eq q f x n, Finset.mul_sum]
    calc
      |∑ j ∈ Finset.range n, (1 - q) * x * (q ^ j * qDeriv q f (x * q ^ j))|
          ≤ ∑ j ∈ Finset.range n, C * (q ^ p) ^ j :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm_le j)
      _ = C * ∑ j ∈ Finset.range n, (q ^ p) ^ j := by rw [← Finset.mul_sum]
      _ ≤ C * (1 - q ^ p)⁻¹ :=
            mul_le_mul_of_nonneg_left
              (((summable_geometric_of_lt_one hqp0.le hqp1).sum_le_tsum (Finset.range n)
                fun _ _ ↦ pow_nonneg hqp0.le _).trans_eq
                (tsum_geometric_of_lt_one hqp0.le hqp1)) hC
      _ = C / (1 - q ^ p) := (div_eq_mul_inv C (1 - q ^ p)).symm
  have htri : |f (x * q ^ n)| ≤ |f x| + |f x - f (x * q ^ n)| := by
    simpa only [sub_sub_cancel, Real.norm_eq_abs] using norm_sub_le (f x) (f x - f (x * q ^ n))
  linarith

private lemma qBinomCoeff_abel_identity {Q α : ℝ} (hQ0 : 0 < Q) (hQ1 : Q < 1)
    (u : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), qBinomCoeff Q (1 - α) j * Q ^ j * (u j - u (m + 1))) -
        Q ^ (1 - α) *
          ∑ j ∈ Finset.range m, qBinomCoeff Q (1 - α) j * Q ^ j * (u (j + 1) - u (m + 1)) =
      ∑ r ∈ Finset.range (m + 1), qBinomCoeff Q (1 - α) r * (u r - u (r + 1)) := by
  rw [Finset.sum_range_succ' (fun j ↦ qBinomCoeff Q (1 - α) j * Q ^ j * (u j - u (m + 1))) m,
    Finset.mul_sum, add_sub_right_comm, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun k _ ↦ by
      simpa only [sub_mul, mul_assoc] using
        congrArg (· * (u (k + 1) - u (m + 1))) (qBinomCoeff_step_sub hQ0 hQ1 (α := α) k),
    show (∑ k ∈ Finset.range m,
        qBinomCoeff Q (-α) (k + 1) * (Q ^ (k + 1) * (u (k + 1) - u (m + 1)))) =
      ∑ k ∈ Finset.range m,
        qBinomCoeff Q (-α) (k + 1) * Q ^ (k + 1) * (u (k + 1) - u (m + 1)) from
      Finset.sum_congr rfl fun _ _ ↦ by ring,
    show qBinomCoeff Q (1 - α) 0 * Q ^ 0 * (u 0 - u (m + 1)) =
      qBinomCoeff Q (-α) 0 * Q ^ 0 * (u 0 - u (m + 1)) by simp only [qBinomCoeff_zero],
    ← Finset.sum_range_succ' (fun j ↦ qBinomCoeff Q (-α) j * Q ^ j * (u j - u (m + 1))) m,
    sum_range_abel_diff (fun j ↦ qBinomCoeff Q (-α) j * Q ^ j) u (m + 1)]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [sum_range_qBinomCoeff_neg hQ0 hQ1 r]

/-- Corollary 3 (unprefixed form used in Proposition 5's proof, `main.tex` line 456) on the
$q$-geometric grid $a = x q^N$:
$({}^c D_{a^+, p, q}^\alpha f)(x) = J_{a^+, p, q}^{1 - \alpha}(w^{1-p} D_q f)(x)$ for
$0 < q < 1$, $0 < p$, $0 < \alpha < 1$, $0 < x$, and $q$-orbit-bounded $w^{1-p} D_q f$. -/
theorem caputoPQDeriv_grid_eq_pqFracInt {p q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα0 : 0 < α) (hα1 : α < 1) {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (N : ℕ)
    (hf : ∃ M, ∀ n : ℕ, |pqDiffOp p q f (x * q ^ n)| ≤ M) :
    caputoPQDeriv (x * q ^ N) p q α f x =
      pqFracInt (x * q ^ N) p q (1 - α) (pqDiffOp p q f) x := by
  have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1α_ne : 1 - α ≠ 0 := h1α.ne'
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  obtain ⟨M, hM⟩ := hf
  have hf_orb : ∃ M₀, ∀ n : ℕ, |f (x * q ^ n)| ≤ M₀ :=
    orbit_bound_of_pqDiffOp_bound hq0 hq1 hp hx hM
  rcases N with _ | m
  · simpa only [pow_zero, mul_one, pqFracInt_self p q h1α_ne] using
      caputoPQDeriv_grid_eq_zero_of_le hq0 hq1 hp hα0 hα1 hx (le_refl 0) hf_orb
  · obtain ⟨M₀, hM₀⟩ := hf_orb
    have hqx : 0 < q * x := mul_pos hq0 hx
    have ha_qx : x * q ^ (m + 1) = (q * x) * q ^ m := by rw [pow_succ]; ring
    have hsum1 := pqFracInt_grid_eq_sum hq0 hq1 hp h1α
      (f := fun w ↦ f w - f (x * q ^ (m + 1))) hx (m + 1)
      ⟨M₀ + |f (x * q ^ (m + 1))|, fun n ↦ (abs_sub _ _).trans (add_le_add_left (hM₀ n) _)⟩
    have hsum2 := pqFracInt_grid_eq_sum hq0 hq1 hp h1α
      (f := fun w ↦ f w - f (x * q ^ (m + 1))) hqx m
      ⟨M₀ + |f (x * q ^ (m + 1))|, fun n ↦ by
        rw [show q * x * q ^ n = x * q ^ (n + 1) by rw [pow_succ]; ring]
        exact (abs_sub _ _).trans (add_le_add_left (hM₀ (n + 1)) _)⟩
    rw [pqFracInt_of_ne_zero _ p q h1α_ne, show 1 - (1 - α) = α by ring,
      show 1 - α - 1 = -α by ring] at hsum1 hsum2
    rw [← ha_qx] at hsum2
    rw [caputoPQDeriv_of_lt_one (x * q ^ (m + 1)) p q hα0 hα1, qDeriv_of_ne_zero hx.ne',
      mul_div_assoc', mul_comm (x ^ (1 - p)), mul_div_assoc, ← mul_assoc, mul_sub, hsum1, hsum2]
    have hqx_pow : (q * x) ^ (p * (1 - α)) = (q ^ p) ^ (1 - α) * x ^ (p * (1 - α)) := by
      rw [Real.mul_rpow hq0.le hx.le, ← Real.rpow_mul hq0.le, mul_comm p (1 - α),
        Real.rpow_mul hq0.le]
    have hqx_arg :
        (∑ n ∈ Finset.range m,
          (TauCeti.qPochhammer ((q ^ p) ^ (1 - α)) (q ^ p) n /
            TauCeti.qPochhammer (q ^ p) (q ^ p) n) * (q ^ p) ^ n *
            (f (q * x * q ^ n) - f (x * q ^ (m + 1)))) =
          ∑ n ∈ Finset.range m,
            qBinomCoeff (q ^ p) (1 - α) n * (q ^ p) ^ n *
              (f (x * q ^ (n + 1)) - f (x * q ^ (m + 1))) :=
      Finset.sum_congr rfl fun n _ ↦ by
        dsimp only [qBinomCoeff]; rw [show q * x * q ^ n = x * q ^ (n + 1) by rw [pow_succ]; ring]
    rw [hqx_pow, hqx_arg]
    set S₁ : ℝ := ∑ j ∈ Finset.range (m + 1),
      qBinomCoeff (q ^ p) (1 - α) j * (q ^ p) ^ j * (f (x * q ^ j) - f (x * q ^ (m + 1)))
    set S₂ : ℝ := ∑ j ∈ Finset.range m,
      qBinomCoeff (q ^ p) (1 - α) j * (q ^ p) ^ j * (f (x * q ^ (j + 1)) - f (x * q ^ (m + 1)))
    have hfactor :
        ((qNumberReal q p) ^ (-(1 - α)) * (1 - q ^ p) ^ (1 - α) * x ^ (p * (1 - α)) * S₁ -
          (qNumberReal q p) ^ (-(1 - α)) * (1 - q ^ p) ^ (1 - α) *
            ((q ^ p) ^ (1 - α) * x ^ (p * (1 - α))) * S₂) * (x ^ (1 - p) / ((1 - q) * x)) =
          (qNumberReal q p) ^ (-(1 - α)) * (1 - q ^ p) ^ (1 - α) * x ^ (p * (1 - α)) *
            ((x ^ (1 - p) / ((1 - q) * x)) * (S₁ - (q ^ p) ^ (1 - α) * S₂)) := by ring
    dsimp [S₁, S₂, qBinomCoeff] at hfactor
    have habel := qBinomCoeff_abel_identity hqp0 hqp1 (α := α) (fun r ↦ f (x * q ^ r)) m
    dsimp [qBinomCoeff] at habel
    dsimp [S₂, qBinomCoeff]
    rw [hfactor, habel, pqFracInt_grid_eq_sum hq0 hq1 hp h1α hx (m + 1) ⟨M, hM⟩, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hxr : 0 < x * q ^ r := mul_pos hx (pow_pos hq0 r)
    have hdiff_f : f (x * q ^ r) - f (x * q ^ (r + 1)) =
        (1 - q) * (x * q ^ r) * qDeriv q f (x * q ^ r) := by
      have h := apply_mul_eq_sub_qDeriv q f (x * q ^ r)
      rw [show q * (x * q ^ r) = x * q ^ (r + 1) by rw [pow_succ]; ring] at h; rw [h]; ring
    rw [hdiff_f, pqDiffOp_def,
      show x ^ (1 - p) / ((1 - q) * x) *
          (TauCeti.qPochhammer ((q ^ p) ^ (1 - α)) (q ^ p) r /
            TauCeti.qPochhammer (q ^ p) (q ^ p) r *
            ((1 - q) * (x * q ^ r) * qDeriv q f (x * q ^ r))) =
        (TauCeti.qPochhammer ((q ^ p) ^ (1 - α)) (q ^ p) r /
          TauCeti.qPochhammer (q ^ p) (q ^ p) r) *
          (((1 - q) * (x ^ (1 - p) * ((x * q ^ r) ^ (p - 1) * (x * q ^ r)))) / ((1 - q) * x)) *
          ((x * q ^ r) ^ (1 - p) * qDeriv q f (x * q ^ r)) by
        have h1 : x ^ (1 - p) * ((x * q ^ r) ^ (p - 1) * (x * q ^ r)) * (x * q ^ r) ^ (1 - p) =
            x ^ (1 - p) * (x * q ^ r) := by
          rw [mul_assoc (x ^ (1 - p)), mul_comm _ (x * q ^ r), mul_assoc (x * q ^ r),
            rpow_sub_one_mul_rpow_one_sub hxr, mul_one]
        calc
          _ = (TauCeti.qPochhammer ((q ^ p) ^ (1 - α)) (q ^ p) r /
                TauCeti.qPochhammer (q ^ p) (q ^ p) r) *
                (((1 - q) * (x ^ (1 - p) * (x * q ^ r))) / ((1 - q) * x)) *
                qDeriv q f (x * q ^ r) := by ring
          _ = (TauCeti.qPochhammer ((q ^ p) ^ (1 - α)) (q ^ p) r /
                TauCeti.qPochhammer (q ^ p) (q ^ p) r) *
                (((1 - q) * (x ^ (1 - p) * ((x * q ^ r) ^ (p - 1) * (x * q ^ r)) *
                  (x * q ^ r) ^ (1 - p))) / ((1 - q) * x)) *
                qDeriv q f (x * q ^ r) := by rw [h1]
          _ = _ := by ring,
      rpow_sub_one_mul_self hxr, mul_pow_rpow hq0.le hx.le r, ← mul_assoc (x ^ (1 - p)),
      rpow_one_sub_mul_rpow hx, mul_div_mul_left _ _ h1q.ne', mul_div_cancel_left₀ _ hx.ne']

/-- Left-inverse identity on the $q$-geometric grid $a = x q^N$ ($1 \le N$):
$({}^c D_{a^+, p, q}^\alpha (J_{a^+, p, q}^\alpha f))(x) = f(x)$ for $0 < q < 1$, $0 < p$,
$0 < \alpha < 1$, $0 < x$, and $q$-orbit-bounded $f$ (Proposition 5, Eq. 20 on $a = x q^N$). -/
theorem caputoPQDeriv_pqFracInt_grid {p q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα0 : 0 < α) (hα1 : α < 1) {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    {N : ℕ} (hN : 1 ≤ N) (hf : ∃ M, ∀ n : ℕ, |f (x * q ^ n)| ≤ M) :
    caputoPQDeriv (x * q ^ N) p q α (pqFracInt (x * q ^ N) p q α f) x = f x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have ha_qx : x * q ^ (m + 1) = (q * x) * q ^ m := by rw [pow_succ]; ring
  obtain ⟨M, hM⟩ := hf
  have hf_qx : ∃ M₀, ∀ n : ℕ, |f ((q * x) * q ^ n)| ≤ M₀ := ⟨M, fun n ↦ by
    rw [show q * x * q ^ n = x * q ^ (n + 1) by rw [pow_succ]; ring]; exact hM (n + 1)⟩
  rw [caputoPQDeriv_def, pqRLDeriv_of_lt_one (x * q ^ (m + 1)) p q hα0 hα1,
    show (fun w ↦ pqFracInt (x * q ^ (m + 1)) p q α f w -
        pqFracInt (x * q ^ (m + 1)) p q α f (x * q ^ (m + 1))) =
      pqFracInt (x * q ^ (m + 1)) p q α f by ext w; rw [pqFracInt_self p q hα0.ne', sub_zero],
    qDeriv_of_ne_zero hx.ne',
    pqFracInt_pqFracInt_grid hq0 hq1 hp (sub_pos.mpr hα1) hα0 hx (m + 1) ⟨M, hM⟩,
    show pqFracInt (x * q ^ (m + 1)) p q (1 - α) (pqFracInt (x * q ^ (m + 1)) p q α f) (q * x) =
      pqFracInt (x * q ^ (m + 1)) p q 1 f (q * x) by
      rw [ha_qx, pqFracInt_pqFracInt_grid hq0 hq1 hp (sub_pos.mpr hα1) hα0 (mul_pos hq0 hx) m hf_qx,
        sub_add_cancel],
    show (1 - α) + α = (1 : ℝ) by ring,
    pqFracInt_grid_eq_sum hq0 hq1 hp one_pos hx (m + 1) ⟨M, hM⟩,
    ha_qx, pqFracInt_grid_eq_sum hq0 hq1 hp one_pos (mul_pos hq0 hx) m hf_qx]
  simp only [Real.rpow_one, mul_one, div_self (qPochhammer_self_ne_zero_of_norm_lt_one
    (by rw [Real.norm_of_nonneg hqp0.le]; exact hqp1) _), one_mul]
  rw [show (∑ n ∈ Finset.range m, (q ^ p) ^ n * f (q * x * q ^ n)) =
        ∑ n ∈ Finset.range m, (q ^ p) ^ n * f (x * q ^ (n + 1)) from
      Finset.sum_congr rfl fun n _ ↦ by
        rw [show q * x * q ^ n = x * q ^ (n + 1) by rw [pow_succ]; ring],
    Real.mul_rpow hq0.le hx.le, Finset.sum_range_succ']
  simp only [pow_zero, mul_one, one_mul]
  rw [mul_add,
    show (qNumberReal q p) ^ (-1 : ℝ) * (1 - q ^ p) * (q ^ p * x ^ p) *
        ∑ n ∈ Finset.range m, (q ^ p) ^ n * f (x * q ^ (n + 1)) =
      (qNumberReal q p) ^ (-1 : ℝ) * (1 - q ^ p) * x ^ p *
        ∑ k ∈ Finset.range m, (q ^ p) ^ (k + 1) * f (x * q ^ (k + 1)) by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring,
    add_sub_cancel_left,
    show x ^ (1 - p) * ((qNumberReal q p) ^ (-1 : ℝ) * (1 - q ^ p) * x ^ p * f x / ((1 - q) * x)) =
      (((qNumberReal q p) ^ (-1 : ℝ) * (1 - q ^ p)) * (x ^ (1 - p) * x ^ p) * f x) /
        ((1 - q) * x) by ring,
    qNumberReal_inv_mul_one_sub hq0 hq1 hp, rpow_one_sub_mul_rpow hx,
    mul_div_cancel_left₀ _ (mul_ne_zero (sub_pos.mpr hq1).ne' hx.ne')]

/-- Right-inverse Fundamental Theorem on the $q$-geometric grid $a = x q^N$:
$J_{a^+, p, q}^\alpha ({}^c D_{a^+, p, q}^\alpha f)(x) = f(x) - f(a)$ for $0 < q < 1$, $0 < p$,
$0 < \alpha < 1$, $0 < x$, and $q$-orbit-bounded $w^{1-p} D_q f$
(Proposition 5, Eq. 21 on $a = x q^N$). -/
theorem pqFracInt_caputoPQDeriv_grid {p q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα0 : 0 < α) (hα1 : α < 1) {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (N : ℕ)
    (hf : ∃ M, ∀ n : ℕ, |pqDiffOp p q f (x * q ^ n)| ≤ M) :
    pqFracInt (x * q ^ N) p q α (caputoPQDeriv (x * q ^ N) p q α f) x =
      f x - f (x * q ^ N) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  obtain ⟨M, hM⟩ := hf
  have hf_orb := orbit_bound_of_pqDiffOp_bound hq0 hq1 hp hx hM
  rw [pqFracInt_grid_eq_sum hq0 hq1 hp hα0 hx N
      (exists_grid_orbit_bound (caputoPQDeriv (x * q ^ N) p q α f) N
        fun m hm ↦ caputoPQDeriv_grid_eq_zero_of_le hq0 hq1 hp hα0 hα1 hx hm hf_orb),
    Finset.sum_congr rfl fun m hm ↦ by
      have ha_eq : x * q ^ N = (x * q ^ m) * q ^ (N - m) := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Finset.mem_range.mp hm).le]
      rw [ha_eq, caputoPQDeriv_grid_eq_pqFracInt hq0 hq1 hp hα0 hα1 (mul_pos hx (pow_pos hq0 m))
        (N - m) ⟨M, fun n ↦ by rw [mul_assoc, ← pow_add]; exact hM (m + n)⟩, ← ha_eq],
    ← pqFracInt_grid_eq_sum hq0 hq1 hp hα0 hx N
      (exists_grid_orbit_bound (pqFracInt (x * q ^ N) p q (1 - α) (pqDiffOp p q f)) N
        fun m hm ↦ pqFracInt_grid_eq_zero_of_le hq0 hq1 hp h1α hx hm ⟨M, hM⟩),
    pqFracInt_pqFracInt_grid hq0 hq1 hp hα0 h1α hx N ⟨M, hM⟩,
    add_sub_cancel, pqFracInt_grid_eq_sum hq0 hq1 hp one_pos hx N ⟨M, hM⟩]
  simp only [Real.rpow_one, mul_one, div_self (qPochhammer_self_ne_zero_of_norm_lt_one
    (show ‖q ^ p‖ < 1 by
      rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hq0 p).le]
      exact Real.rpow_lt_one hq0.le hq1 hp)
    _), one_mul, ← sum_range_qDeriv_eq q f x N]
  rw [qNumberReal_inv_mul_one_sub hq0 hq1 hp, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hxn : 0 < x * q ^ n := mul_pos hx (pow_pos hq0 n)
  have h1 : x ^ p * (q ^ p) ^ n * (x * q ^ n) ^ (1 - p) = x * q ^ n := by
    rw [← mul_pow_rpow hq0.le hx.le n, ← rpow_sub_one_mul_self hxn, mul_comm _ (x * q ^ n),
      mul_assoc, rpow_sub_one_mul_rpow_one_sub hxn, mul_one]
  rw [pqDiffOp_def]; calc
    _ = (1 - q) * (x ^ p * (q ^ p) ^ n * (x * q ^ n) ^ (1 - p)) * qDeriv q f (x * q ^ n) := by ring
    _ = _ := by rw [h1]; ring

end Proposition3

end Papers.arxiv_1905_11115

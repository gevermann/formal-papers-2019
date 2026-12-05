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

public import Papers.arxiv_1910_08180.HypergeomSpecializations
public import Papers.arxiv_1910_08180.PhotonMomentsMandel

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Fano Factor, Mandel Parameter, Limits, and $k \ge 2$ Counterexamples

This module builds on `Papers.arxiv_1910_08180.PhotonMomentsMandel` to formalize the Fano
factor, Mandel parameter, derivative and canonical shifted-index formulas, small-amplitude and
large-amplitude limits, and Susskind--Glogower $k \ge 2$ sign-reversal counterexamples in Section
III.B (Eqs. 38--39, lines 636--688) of Arjika--Calixto--Guerrero (`arXiv:1910.08180v1`) under
standard Lean axioms. Global $k = 1$ monotone-$f$ and confluent classifications are in
`Papers.arxiv_1910_08180.MonotoneMandel`.

## Main declarations

* `Papers.arxiv_1910_08180.kHypercatFanoFactor`,
  `Papers.arxiv_1910_08180.kHypercatMandel`: Fano factor $\mathcal{F} = \sigma_{\hat{n}}^2 /
  \langle \hat{n}\rangle$ and Mandel parameter $\mathcal{Q} = \mathcal{F} - 1$, with general
  derivative ratio formula, canonical shifted-index formula, canonical $k = 1, 2$ closed forms,
  and Perelomov $SU(1,1)$ $k = 1$ closed form.
* `Papers.arxiv_1910_08180.tendsto_kHypercatMandel_zero_nhdsGT_zero`,
  `Papers.arxiv_1910_08180.kHypercatMandel_at_zero_of_pos`,
  `Papers.arxiv_1910_08180.tendsto_kHypercatMandel_pos_nhdsGT_zero`,
  `Papers.arxiv_1910_08180.tendsto_canonical_k2_j0_mandel_atTop`,
  `Papers.arxiv_1910_08180.tendsto_canonical_k2_j1_mandel_atTop`: small-amplitude limits
  $\lim_{x \to 0^+} \mathcal{Q}(\alpha, \beta; k, 0; x) = k - 1$ and
  $\mathcal{Q}(\alpha, \beta; k, j; 0) = -1$ ($1 \le j$), plus large-$x$ Poissonian asymptotics.
* `Papers.arxiv_1910_08180.susskindGlogower_kHypercatMeanPhoton`,
  `Papers.arxiv_1910_08180.susskindGlogower_kHypercatPhotonVar`,
  `Papers.arxiv_1910_08180.susskindGlogower_k2_j1_strictAnti_and_mandel_neg`,
  `Papers.arxiv_1910_08180.dualSG_k2_j0_strictMono_and_mandel_pos`: $k \ge 2$ counterexamples
  refuting the unqualified $k$-cat monotonicity rule.

## Source correspondence

* Section III.B, Eqs. (38)--(39) and lines 636--688 (`arXiv:1910.08180v1`):
  `kHypercatFanoFactor`, `kHypercatMandel`, `kHypercatMandel_eq_fanoFactor_sub_one`,
  `kHypercatMandel_eq_deriv_ratio`, `canonical_kHypercatMandel`,
  `tendsto_kHypercatMandel_zero_nhdsGT_zero`, `kHypercatMandel_at_zero_of_pos`,
  `tendsto_kHypercatMandel_pos_nhdsGT_zero`.

## Formalization notes

* Eq. (38) defines $\mathcal{F} = \langle \hat{n}^2\rangle / \langle \hat{n}\rangle$ instead of
  $\sigma_{\hat{n}}^2 / \langle \hat{n}\rangle$; for canonical coherent states ($k = 1$),
  $\sigma_{\hat{n}}^2 / \langle \hat{n}\rangle = 1$ whereas
  $\langle \hat{n}^2\rangle / \langle \hat{n}\rangle = x + 1 \ne 1$ for $x > 0$
  (`canonical_k1_secondMoment_div_mean_ne_one`).
* Eq. (39) holds literally (with modulo-$k$ shift) for canonical $p = q = 0$ cats, but fails for
  non-canonical $(p, q)$ (`perelomov_k1_mandel_ne_shifted_ratio`).
* At $j = 0, x = 0$, $\langle \hat{n}\rangle = 0$, so $k - 1$ is the $x \to 0^+$ limit rather than
  literal division at $x = 0$.
* Monotonicity of $f$ fails to determine $\mathrm{sgn}\,\mathcal{Q}$ for $k \ge 2$
  (`susskindGlogower_k2_j1_strictAnti_and_mandel_neg`, `dualSG_k2_j0_strictMono_and_mandel_pos`).
-/

public section
noncomputable section

namespace Papers.arxiv_1910_08180

open Filter Set
open scoped Topology ComplexConjugate BigOperators InnerProductSpace Real

private lemma empty_pos_mp : ∀ i : Fin 0, 0 < (![] : Fin 0 → ℝ) i := fun i ↦ i.elim0

private lemma singleton_pos_mp {a : ℝ} (ha : 0 < a) : ∀ i : Fin 1, 0 < (![a] : Fin 1 → ℝ) i :=
  Fin.forall_fin_one.mpr ha

/-! ### 1. Fano Factor, Mandel Parameter, Derivative Formulas, and Closed Forms -/

/-- Fano factor $\mathcal{F}(\alpha, \beta; k, j; x) =
\sigma_{\hat{n}}^2 / \langle \hat{n}\rangle$ (variance-to-mean ratio). -/
def kHypercatFanoFactor {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) (x : ℝ) : ℝ :=
  kHypercatPhotonVar α β k j x / kHypercatMeanPhoton α β k j x

theorem kHypercatFanoFactor_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) :
    kHypercatFanoFactor α β k j = fun x ↦
      kHypercatPhotonVar α β k j x / kHypercatMeanPhoton α β k j x := by rfl

@[simp, grind =]
theorem kHypercatFanoFactor_apply {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) (x : ℝ) :
    kHypercatFanoFactor α β k j x =
      kHypercatPhotonVar α β k j x / kHypercatMeanPhoton α β k j x := by rfl

/-- Mandel parameter $\mathcal{Q}(\alpha, \beta; k, j; x) =
(\sigma_{\hat{n}}^2 - \langle \hat{n}\rangle) / \langle \hat{n}\rangle$. -/
def kHypercatMandel {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) (x : ℝ) : ℝ :=
  (kHypercatPhotonVar α β k j x - kHypercatMeanPhoton α β k j x) /
    kHypercatMeanPhoton α β k j x

theorem kHypercatMandel_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) :
    kHypercatMandel α β k j = fun x ↦
      (kHypercatPhotonVar α β k j x - kHypercatMeanPhoton α β k j x) /
        kHypercatMeanPhoton α β k j x := by rfl

@[simp, grind =]
theorem kHypercatMandel_apply {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (k j : ℕ) (x : ℝ) :
    kHypercatMandel α β k j x =
      (kHypercatPhotonVar α β k j x - kHypercatMeanPhoton α β k j x) /
        kHypercatMeanPhoton α β k j x := by rfl

/-- Relation $\mathcal{Q} = \mathcal{F} - 1$ whenever $\langle \hat{n}\rangle \ne 0$. -/
theorem kHypercatMandel_eq_fanoFactor_sub_one {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ)
    (k j : ℕ) {x : ℝ} (hmean : kHypercatMeanPhoton α β k j x ≠ 0) :
    kHypercatMandel α β k j x = kHypercatFanoFactor α β k j x - 1 := by
  rw [kHypercatMandel_apply, kHypercatFanoFactor_apply, sub_div, div_self hmean]

/-- Second-factorial representation $\mathcal{Q} =
\langle \hat{a}^{\dagger 2}\hat{a}^2\rangle / \langle \hat{n}\rangle - \langle \hat{n}\rangle$.
-/
theorem kHypercatMandel_eq_factMoment2_div_mean_sub_mean {p q : ℕ} {α : Fin p → ℝ}
    {β : Fin q → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k : ℕ} (hk : 1 ≤ k) (j : ℕ)
    {x : ℝ} (hpq : p < q + 1 ∨ (p = q + 1 ∧ |x| < 1))
    (hmean : kHypercatMeanPhoton α β k j x ≠ 0) :
    kHypercatMandel α β k j x =
      kHypercatFactMoment2 α β k j x / kHypercatMeanPhoton α β k j x -
        kHypercatMeanPhoton α β k j x := by
  rw [kHypercatMandel_apply, kHypercatPhotonVar_apply,
    kHypercatSecondMoment_eq_factMoment2_add_mean hα hβ hk j hpq]
  field_simp; ring

private lemma divMod_inj_mp {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    Function.Injective (fun n : ℕ ↦ n * k + j) := fun _ _ hab ↦
  Nat.eq_of_mul_eq_mul_right hk (Nat.add_right_cancel hab)

private lemma summable_subseries_pow_mul_mp {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) (d : ℕ) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {x : ℝ}
    (hpq : p < q + 1 ∨ (p = q + 1 ∧ |x| < 1)) :
    Summable (fun n : ℕ ↦
      ((n * k + j : ℕ) : ℝ) ^ d * x ^ (n * k) / hypergeomRho α β (n * k + j)) := by
  let r : ℝ := if p < q + 1 then |x| + 1 else (|x| + 1) / 2
  have hr_pos : 0 < r := by
    dsimp only [r]; split_ifs with h
    · positivity
    · linarith [abs_nonneg x]
  have hxr : |x| < r := by
    dsimp only [r]; split_ifs with h
    · linarith
    · linarith [(hpq.resolve_left h).2]
  have hr_dom : p < q + 1 ∨ (p = q + 1 ∧ r < 1) := by
    by_cases h : p < q + 1
    · exact Or.inl h
    · refine Or.inr ⟨(hpq.resolve_left h).1, ?_⟩
      dsimp only [r]; simp [h]; linarith [(hpq.resolve_left h).2]
  have hparent := (summable_pow_mul_pow_div_hypergeomRho hα hβ d hr_pos.le hr_dom).comp_injective
    (divMod_inj_mp hk j)
  refine Summable.of_norm_bounded (hparent.mul_left (r ^ j)⁻¹) fun n ↦ ?_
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

/-- Strict positivity of the unshifted modular normalization sum
$\sum_{n=0}^\infty x^{nk} / {}_p\rho_q(nk + j)$ on $0 \le x$ in the convergence domain. -/
theorem kHypercatNorm_unshifted_pos {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {x : ℝ}
    (hx : 0 ≤ x) (hpq : p < q + 1 ∨ (p = q + 1 ∧ |x| < 1)) :
    0 < ∑' n : ℕ, x ^ (n * k) / hypergeomRho α β (n * k + j) := by
  have hsum := summable_subseries_pow_mul_mp hα hβ 0 hk j hpq
  simp only [pow_zero, one_mul] at hsum
  have h0 : (0 : ℝ) < x ^ (0 * k) / hypergeomRho α β (0 * k + j) := by
    simpa using inv_pos.mpr (hypergeomRho_pos hα hβ j)
  exact lt_of_lt_of_le h0 (hsum.le_tsum 0 fun n _ ↦
    div_nonneg (pow_nonneg hx _) (hypergeomRho_pos hα hβ _).le)

/-- Strict positivity $\langle \hat{n}\rangle(\alpha, \beta; k, j; x) > 0$ for $x > 0$ in the
convergence domain. -/
theorem kHypercatMeanPhoton_pos {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {x : ℝ}
    (hx : 0 < x) (hpq : p < q + 1 ∨ (p = q + 1 ∧ |x| < 1)) :
    0 < kHypercatMeanPhoton α β k j x := by
  rw [kHypercatMeanPhoton_apply]
  have hden := kHypercatNorm_unshifted_pos hα hβ hk j hx.le hpq
  have hsum : Summable (fun n : ℕ ↦ ((n * k + j : ℕ) : ℝ) * x ^ (n * k) /
      hypergeomRho α β (n * k + j)) := by
    simpa using summable_subseries_pow_mul_mp hα hβ 1 hk j hpq
  have h1 : 0 < ((1 * k + j : ℕ) : ℝ) * x ^ (1 * k) / hypergeomRho α β (1 * k + j) :=
    div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (pow_pos hx _)) (hypergeomRho_pos hα hβ _)
  have hnum : 0 < ∑' n : ℕ, ((n * k + j : ℕ) : ℝ) * x ^ (n * k) /
      hypergeomRho α β (n * k + j) :=
    lt_of_lt_of_le h1 (hsum.le_tsum 1 fun n _ ↦
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.le _))
        (hypergeomRho_pos hα hβ _).le)
  exact div_pos hnum hden

/-- General $(p, q)$ log-derivative formula for `kHypercatMandel`:
$\mathcal{Q} = x \left( \frac{({}_p^k F_q^j)''}{({}_p^k F_q^j)'} -
\frac{({}_p^k F_q^j)'}{{}_p^k F_q^j} \right)$. -/
theorem kHypercatMandel_eq_deriv_ratio {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {x : ℝ}
    (hx : 0 < x) (hpq : p < q + 1 ∨ (p = q + 1 ∧ |x| < 1)) :
    kHypercatMandel α β k j x =
      x * (iteratedDeriv 2 (kHypercatNorm α β k j) x / deriv (kHypercatNorm α β k j) x -
        deriv (kHypercatNorm α β k j) x / kHypercatNorm α β k j x) := by
  have hmean_pos := kHypercatMeanPhoton_pos hα hβ hk j hx hpq
  have hx_ne : x ≠ 0 ∨ j = 0 := Or.inl hx.ne'
  rw [kHypercatMandel_eq_factMoment2_div_mean_sub_mean hα hβ hk j hpq hmean_pos.ne',
    kHypercatFactMoment2_eq_sq_mul_iteratedDeriv_two_div hα hβ hk j hx_ne hpq,
    kHypercatMeanPhoton_eq_mul_deriv_div hα hβ hk j hx_ne hpq]
  have hd_ne : deriv (kHypercatNorm α β k j) x ≠ 0 := by
    intro hd0
    have hm := kHypercatMeanPhoton_eq_mul_deriv_div hα hβ hk j hx_ne hpq
    rw [hd0, mul_zero, zero_div] at hm
    exact hmean_pos.ne' hm
  have hF_ne : kHypercatNorm α β k j x ≠ 0 := by
    intro hF0
    have hm := kHypercatMeanPhoton_eq_mul_deriv_div hα hβ hk j hx_ne hpq
    rw [hF0, div_zero] at hm
    exact hmean_pos.ne' hm
  have hx0 : x ≠ 0 := hx.ne'
  field_simp

/-- Canonical ($p = q = 0$) shifted-index formula for `kHypercatMandel` with modulo-$k$ index
wrapping. -/
theorem canonical_kHypercatMandel {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {x : ℝ} (hx : 0 < x) :
    kHypercatMandel (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k j x =
      x * (kHypercatNorm (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k ((j + 2 * k - 2) % k) x /
          kHypercatNorm (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k ((j + k - 1) % k) x -
        kHypercatNorm (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k ((j + k - 1) % k) x /
          kHypercatNorm (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k j x) := by
  rw [kHypercatMandel_eq_deriv_ratio empty_pos_mp empty_pos_mp hk j hx (Or.inl zero_lt_one),
    deriv_canonical_kHypercatNorm hk hjk, iteratedDeriv_two_canonical_kHypercatNorm hk hjk]

/-- Canonical ($k = 1, j = 0$) coherent state has Fano factor $\mathcal{F} = 1$ and Mandel
parameter $\mathcal{Q} = 0$ for all $x \ne 0$. -/
theorem canonical_k1_fanoFactor_mandel {x : ℝ} (hx : x ≠ 0) :
    kHypercatFanoFactor (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 1 0 x = 1 ∧
      kHypercatMandel (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 1 0 x = 0 := by
  rw [kHypercatFanoFactor_apply, kHypercatMandel_apply, canonical_k1_photonVar,
    canonical_k1_meanPhoton, div_self hx, sub_self, zero_div]
  exact ⟨rfl, rfl⟩

/-- Sharpness counterexample against defining the Fano factor as
$\langle \hat{n}^2\rangle / \langle \hat{n}\rangle$: for canonical $k = 1$ coherent states
($x \ne 0$), $\langle \hat{n}^2\rangle / \langle \hat{n}\rangle = x + 1$, which at $x = 1$
equals $2 \ne 1 = \sigma_{\hat{n}}^2 / \langle \hat{n}\rangle$. -/
theorem canonical_k1_secondMoment_div_mean_ne_one :
    (∀ {x : ℝ}, x ≠ 0 →
        kHypercatSecondMoment (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 1 0 x /
          kHypercatMeanPhoton (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 1 0 x = x + 1) ∧
      kHypercatSecondMoment (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 1 0 1 /
          kHypercatMeanPhoton (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 1 0 1 ≠
        kHypercatFanoFactor (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 1 0 1 := by
  have hgen : ∀ {x : ℝ}, x ≠ 0 →
      kHypercatSecondMoment (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 1 0 x /
        kHypercatMeanPhoton (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 1 0 x = x + 1 := by
    intro x hx
    rw [kHypercatSecondMoment_eq_factMoment2_add_mean empty_pos_mp empty_pos_mp le_rfl 0
        (Or.inl zero_lt_one),
      canonical_k1_factMoment2, canonical_k1_meanPhoton]
    field_simp
  refine ⟨hgen, ?_⟩
  rw [hgen one_ne_zero, (canonical_k1_fanoFactor_mandel one_ne_zero).1]
  norm_num

/-- Perelomov $SU(1,1)$ ($k = 1, j = 0$) closed-form Fano factor $\mathcal{F} = (1 - x)^{-1}$ and
Mandel parameter $\mathcal{Q} = \frac{x}{1 - x} > 0$ for $s > 0$ and $0 < x < 1$. -/
theorem perelomov_k1_fanoFactor_mandel {s x : ℝ} (hs : 0 < s) (hx0 : 0 < x) (hx1 : x < 1) :
    kHypercatFanoFactor ![2 * s] (![] : Fin 0 → ℝ) 1 0 x = (1 - x)⁻¹ ∧
      kHypercatMandel ![2 * s] (![] : Fin 0 → ℝ) 1 0 x = x / (1 - x) := by
  have hmean : kHypercatMeanPhoton ![2 * s] (![] : Fin 0 → ℝ) 1 0 x = 2 * s * x / (1 - x) :=
    perelomov_k1_meanPhoton hs hx0.le hx1
  have hvar : kHypercatPhotonVar ![2 * s] (![] : Fin 0 → ℝ) 1 0 x = 2 * s * x / (1 - x) ^ 2 :=
    perelomov_k1_photonVar hs hx0.le hx1
  have h1x : 1 - x ≠ 0 := by linarith
  have hmean_ne : kHypercatMeanPhoton ![2 * s] (![] : Fin 0 → ℝ) 1 0 x ≠ 0 := by
    rw [hmean]; positivity
  have hF : kHypercatFanoFactor ![2 * s] (![] : Fin 0 → ℝ) 1 0 x = (1 - x)⁻¹ := by
    rw [kHypercatFanoFactor_apply, hvar, hmean]; field_simp
  refine ⟨hF, ?_⟩
  rw [kHypercatMandel_eq_fanoFactor_sub_one _ _ _ _ hmean_ne, hF]
  field_simp; ring

/-- Non-canonical counterexample to the shifted-normalization Mandel ratio formula: for Perelomov
$SU(1,1)$ ($s = 1, k = 1, j = 0, x = 1/2$), the true Mandel parameter is $\mathcal{Q} = 1$,
whereas the un-differentiated shifted-$F$ ratio equals $0$. -/
theorem perelomov_k1_mandel_ne_shifted_ratio :
    kHypercatMandel ![2] (![] : Fin 0 → ℝ) 1 0 (1 / 2) = 1 ∧
      kHypercatMandel ![2] (![] : Fin 0 → ℝ) 1 0 (1 / 2) ≠
        (1 / 2 : ℝ) * (kHypercatNorm ![2] (![] : Fin 0 → ℝ) 1 0 (1 / 2) /
            kHypercatNorm ![2] (![] : Fin 0 → ℝ) 1 0 (1 / 2) -
          kHypercatNorm ![2] (![] : Fin 0 → ℝ) 1 0 (1 / 2) /
            kHypercatNorm ![2] (![] : Fin 0 → ℝ) 1 0 (1 / 2)) := by
  have hQ : kHypercatMandel ![2] (![] : Fin 0 → ℝ) 1 0 (1 / 2) = 1 := by
    have h := (perelomov_k1_fanoFactor_mandel (s := 1) (x := 1 / 2) zero_lt_one (by norm_num)
      (by norm_num)).2
    rwa [show (2 * (1 : ℝ)) = 2 by norm_num,
      show ((1 / 2 : ℝ) / (1 - 1 / 2)) = 1 by norm_num] at h
  have hrhs : (1 / 2 : ℝ) * (kHypercatNorm ![2] (![] : Fin 0 → ℝ) 1 0 (1 / 2) /
        kHypercatNorm ![2] (![] : Fin 0 → ℝ) 1 0 (1 / 2) -
      kHypercatNorm ![2] (![] : Fin 0 → ℝ) 1 0 (1 / 2) /
        kHypercatNorm ![2] (![] : Fin 0 → ℝ) 1 0 (1 / 2)) = 0 := by simp
  exact ⟨hQ, by rw [hQ, hrhs]; norm_num⟩

/-- Even canonical $2$-cat ($k = 2, j = 0$):
$\mathcal{Q}(\cdot, \cdot; 2, 0; x) = \frac{x}{\sinh x \cosh x} > 0$ (super-Poissonian for
all $x > 0$). -/
theorem canonical_k2_j0_mandel {x : ℝ} (hx : 0 < x) :
    kHypercatMandel (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 2 0 x =
        x / (Real.sinh x * Real.cosh x) ∧
      0 < kHypercatMandel (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 2 0 x := by
  have hsh : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  have hch : 0 < Real.cosh x := Real.cosh_pos x
  have hQ : kHypercatMandel (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 2 0 x =
      x / (Real.sinh x * Real.cosh x) := by
    rw [canonical_kHypercatMandel (by decide) (by decide) hx]
    simp only [show (0 + 2 * 2 - 2) % 2 = 0 from rfl, show (0 + 2 - 1) % 2 = 1 from rfl,
      canonical_k2_j0_kHypercatNorm, canonical_k2_j1_kHypercatNorm]
    field_simp
    have hid : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
    exact hid
  exact ⟨hQ, hQ ▸ div_pos hx (mul_pos hsh hch)⟩

/-- Odd canonical $2$-cat ($k = 2, j = 1$):
$\mathcal{Q}(\cdot, \cdot; 2, 1; x) = -\frac{x}{\sinh x \cosh x} < 0$ (sub-Poissonian for
all $x > 0$). -/
theorem canonical_k2_j1_mandel {x : ℝ} (hx : 0 < x) :
    kHypercatMandel (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 2 1 x =
        -(x / (Real.sinh x * Real.cosh x)) ∧
      kHypercatMandel (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 2 1 x < 0 := by
  have hsh : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  have hch : 0 < Real.cosh x := Real.cosh_pos x
  have hQ : kHypercatMandel (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 2 1 x =
      -(x / (Real.sinh x * Real.cosh x)) := by
    rw [canonical_kHypercatMandel (by decide) (by decide) hx]
    simp only [show (1 + 2 * 2 - 2) % 2 = 1 from rfl, show (1 + 2 - 1) % 2 = 0 from rfl,
      canonical_k2_j0_kHypercatNorm, canonical_k2_j1_kHypercatNorm]
    field_simp
    linarith [Real.cosh_sq_sub_sinh_sq x]
  exact ⟨hQ, hQ ▸ neg_neg_of_pos (div_pos hx (mul_pos hsh hch))⟩

/-- Reduction of self-conjugate confluent ($a = b$) Mandel parameters to the canonical ($p = q = 0$)
Mandel parameter for all $k, j, x$. -/
theorem confluent_self_kHypercatMandel {a : ℝ} (ha : 0 < a) (k j : ℕ) (x : ℝ) :
    kHypercatMandel ![a] ![a] k j x =
      kHypercatMandel (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) k j x := by
  have hrho : ∀ n : ℕ, hypergeomRho ![a] ![a] n =
      hypergeomRho (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) n := fun n ↦ by
    rw [hypergeomRho_singleton_singleton, hypergeomRho_empty_empty,
      mul_div_cancel_right₀ _ (ascPochhammer_pos n a ha).ne']
  simp [kHypercatMandel_apply, kHypercatPhotonVar_apply, kHypercatSecondMoment_apply,
    kHypercatMeanPhoton_apply, hrho]

/-! ### 2. Small-Amplitude and Large-Amplitude Asymptotic Limits -/

/-- Small-amplitude limit at $j = 0$: for $p \le q + 1$ and $k \ge 1$,
$\lim_{x \to 0^+} \mathcal{Q}(\alpha, \beta; k, 0; x) = k - 1$. -/
theorem tendsto_kHypercatMandel_zero_nhdsGT_zero {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) (hpq : p ≤ q + 1) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (kHypercatMandel α β k 0) (𝓝[>] 0) (𝓝 ((k : ℝ) - 1)) := by
  have hr_mem : p < q + 1 ∨ (p = q + 1 ∧ |(1 / 2 : ℝ)| < 1) :=
    hpq.lt_or_eq.imp id fun heq ↦ ⟨heq, by norm_num⟩
  let g₀ : ℝ → ℝ := fun x ↦ ∑' n : ℕ, x ^ (n * k) / hypergeomRho α β (n * k)
  let g₁ : ℝ → ℝ := fun x ↦ ∑' n : ℕ, (((n + 1) * k : ℕ) : ℝ) * x ^ (n * k) /
    hypergeomRho α β ((n + 1) * k)
  let g₂ : ℝ → ℝ := fun x ↦ ∑' n : ℕ, (((n + 1) * k : ℕ) : ℝ) ^ 2 * x ^ (n * k) /
    hypergeomRho α β ((n + 1) * k)
  have hsum₀ : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n * k) / hypergeomRho α β (n * k)) := by
    simpa using summable_subseries_pow_mul_mp hα hβ 0 hk 0 hr_mem
  have hsum₁_raw := summable_subseries_pow_mul_mp hα hβ 1 hk 0 hr_mem
  have hsum₂_raw := summable_subseries_pow_mul_mp hα hβ 2 hk 0 hr_mem
  have hsum₁ : Summable (fun n : ℕ ↦
      (((n + 1) * k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n * k) / hypergeomRho α β ((n + 1) * k)) := by
    have hshift := ((summable_nat_add_iff 1).mpr hsum₁_raw).mul_left ((1 / 2 : ℝ) ^ k)⁻¹
    refine hshift.congr fun n ↦ ?_
    simp only [Nat.add_zero, Nat.add_mul, one_mul, pow_add]
    have hne : (1 / 2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    field_simp
  have hsum₂ : Summable (fun n : ℕ ↦
      (((n + 1) * k : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (n * k) / hypergeomRho α β ((n + 1) * k)) := by
    have hshift := ((summable_nat_add_iff 1).mpr hsum₂_raw).mul_left ((1 / 2 : ℝ) ^ k)⁻¹
    refine hshift.congr fun n ↦ ?_
    simp only [Nat.add_zero, Nat.add_mul, one_mul, pow_add]
    have hne : (1 / 2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    field_simp
  have hcont₀ : ContinuousOn g₀ (Icc (-1 / 2) (1 / 2)) :=
    continuousOn_tsum (fun n ↦ by fun_prop) hsum₀ fun n x hx ↦ by
      have habs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
      have hrho := hypergeomRho_pos hα hβ (n * k)
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hrho]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) habs _) hrho.le
  have hcont₁ : ContinuousOn g₁ (Icc (-1 / 2) (1 / 2)) :=
    continuousOn_tsum (fun n ↦ by fun_prop) hsum₁ fun n x hx ↦ by
      have habs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
      have hrho := hypergeomRho_pos hα hβ ((n + 1) * k)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow,
        abs_of_pos hrho]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) habs _) (Nat.cast_nonneg _))
        hrho.le
  have hcont₂ : ContinuousOn g₂ (Icc (-1 / 2) (1 / 2)) :=
    continuousOn_tsum (fun n ↦ by fun_prop) hsum₂ fun n x hx ↦ by
      have habs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
      have hrho := hypergeomRho_pos hα hβ ((n + 1) * k)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sq_nonneg _), abs_pow,
        abs_of_pos hrho]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) habs _) (sq_nonneg _))
        hrho.le
  have hg₀_zero : g₀ 0 = 1 := by
    dsimp only [g₀]; rw [tsum_eq_single 0] <;>
      [simp; (intro n hn; simp [zero_pow (Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero hn) hk))])]
  have hg₁_zero : g₁ 0 = (k : ℝ) / hypergeomRho α β k := by
    dsimp only [g₁]; rw [tsum_eq_single 0] <;>
      [simp; (intro n hn; simp [zero_pow (Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero hn) hk))])]
  have hg₂_zero : g₂ 0 = (k : ℝ) ^ 2 / hypergeomRho α β k := by
    dsimp only [g₂]; rw [tsum_eq_single 0] <;>
      [simp; (intro n hn; simp [zero_pow (Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero hn) hk))])]
  have hlim₀ : Tendsto g₀ (𝓝[>] 0) (𝓝 1) := hg₀_zero ▸ tendsto_nhdsWithin_of_tendsto_nhds
    (hcont₀.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))).tendsto
  have hlim₁ : Tendsto g₁ (𝓝[>] 0) (𝓝 ((k : ℝ) / hypergeomRho α β k)) :=
    hg₁_zero ▸ tendsto_nhdsWithin_of_tendsto_nhds
      (hcont₁.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))).tendsto
  have hlim₂ : Tendsto g₂ (𝓝[>] 0) (𝓝 ((k : ℝ) ^ 2 / hypergeomRho α β k)) :=
    hg₂_zero ▸ tendsto_nhdsWithin_of_tendsto_nhds
      (hcont₂.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))).tendsto
  have hev : kHypercatMandel α β k 0 =ᶠ[𝓝[>] 0]
      fun x : ℝ ↦ g₂ x / g₁ x - x ^ k * g₁ x / g₀ x - 1 := by
    have h_half : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [h_half] with x hx
    have hx_hpq : p < q + 1 ∨ (p = q + 1 ∧ |x| < 1) :=
      hpq.lt_or_eq.imp id fun heq ↦ ⟨heq, by rw [abs_of_pos hx.1]; linarith [hx.2]⟩
    have hx_d1 : Summable (fun n : ℕ ↦ ((n * k + 0 : ℕ) : ℝ) * x ^ (n * k) /
        hypergeomRho α β (n * k + 0)) := by
      simpa using summable_subseries_pow_mul_mp hα hβ 1 hk 0 hx_hpq
    have hx_d2 := summable_subseries_pow_mul_mp hα hβ 2 hk 0 hx_hpq
    have hm1 : (∑' n : ℕ, ((n * k + 0 : ℕ) : ℝ) * x ^ (n * k) / hypergeomRho α β (n * k + 0)) =
        x ^ k * g₁ x := by
      rw [hx_d1.tsum_eq_zero_add, show ((0 * k + 0 : ℕ) : ℝ) * x ^ (0 * k) / _ = 0 by simp,
        zero_add]
      dsimp only [g₁]; rw [← tsum_mul_left]
      exact tsum_congr fun n ↦ by
        simp only [Nat.add_zero, Nat.add_mul, one_mul, pow_add]; ring
    have hm2 : (∑' n : ℕ, ((n * k + 0 : ℕ) : ℝ) ^ 2 * x ^ (n * k) /
          hypergeomRho α β (n * k + 0)) =
        x ^ k * g₂ x := by
      rw [hx_d2.tsum_eq_zero_add, show ((0 * k + 0 : ℕ) : ℝ) ^ 2 * x ^ (0 * k) / _ = 0 by simp,
        zero_add]
      dsimp only [g₂]; rw [← tsum_mul_left]
      exact tsum_congr fun n ↦ by
        simp only [Nat.add_zero, Nat.add_mul, one_mul, pow_add]; ring
    have hg0_pos : 0 < g₀ x := kHypercatNorm_unshifted_pos hα hβ hk 0 hx.1.le hx_hpq
    have hg1_pos : 0 < g₁ x := by
      have hs1_x : Summable (fun n : ℕ ↦
          (((n + 1) * k : ℕ) : ℝ) * x ^ (n * k) / hypergeomRho α β ((n + 1) * k)) := by
        have h := ((summable_nat_add_iff 1).mpr hx_d1).mul_left (x ^ k)⁻¹
        refine h.congr fun n ↦ ?_
        simp only [Nat.add_zero, Nat.add_mul, one_mul, pow_add]
        have hxk : x ^ k ≠ 0 := pow_ne_zero k hx.1.ne'
        field_simp
      have hterm0 : 0 < (((0 + 1) * k : ℕ) : ℝ) * x ^ (0 * k) /
          hypergeomRho α β ((0 + 1) * k) := by
        simp only [zero_add, one_mul, zero_mul, pow_zero, mul_one]
        exact div_pos (Nat.cast_pos.mpr hk) (hypergeomRho_pos hα hβ k)
      exact lt_of_lt_of_le hterm0 (hs1_x.le_tsum 0 fun n _ ↦
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1.le _))
          (hypergeomRho_pos hα hβ _).le)
    have hxk : x ^ k ≠ 0 := pow_ne_zero k hx.1.ne'
    rw [kHypercatMandel_apply, kHypercatPhotonVar_apply, kHypercatSecondMoment_apply,
      kHypercatMeanPhoton_apply, hm2, hm1]
    change (x ^ k * g₂ x / g₀ x - (x ^ k * g₁ x / g₀ x) ^ 2 - x ^ k * g₁ x / g₀ x) /
        (x ^ k * g₁ x / g₀ x) = _
    have hg0_ne : g₀ x ≠ 0 := hg0_pos.ne'
    have hg1_ne : g₁ x ≠ 0 := hg1_pos.ne'
    field_simp
  have hk_ne : (k : ℝ) / hypergeomRho α β k ≠ 0 :=
    (div_pos (Nat.cast_pos.mpr hk) (hypergeomRho_pos hα hβ k)).ne'
  have hlim_rat : Tendsto (fun x : ℝ ↦ g₂ x / g₁ x) (𝓝[>] 0) (𝓝 (k : ℝ)) := by
    have hdiv := hlim₂.div hlim₁ hk_ne
    have hsimp : ((k : ℝ) ^ 2 / hypergeomRho α β k) / ((k : ℝ) / hypergeomRho α β k) = (k : ℝ) := by
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrho0 : hypergeomRho α β k ≠ 0 := (hypergeomRho_pos hα hβ k).ne'
      field_simp
    rwa [hsimp] at hdiv
  have hlim_pow : Tendsto (fun x : ℝ ↦ x ^ k * g₁ x / g₀ x) (𝓝[>] 0) (𝓝 0) := by
    have hxp : Tendsto (fun x : ℝ ↦ x ^ k) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_pow (by omega : k ≠ 0)] using
        tendsto_nhdsWithin_of_tendsto_nhds ((continuous_pow k).tendsto (0 : ℝ))
    have hdiv := (hxp.mul hlim₁).div hlim₀ one_ne_zero
    simp only [zero_mul, zero_div] at hdiv
    exact hdiv
  exact ((hlim_rat.sub hlim_pow).sub tendsto_const_nhds).congr'
    (by filter_upwards [hev] with x hx; exact hx.symm) |>.trans (by simp)

/-- At $x = 0$, every excited $k$-hypercat mode ($1 \le j$) has
$\mathcal{Q}(\alpha, \beta; k, j; 0) = -1$ (Fock number state $|j\rangle$). -/
theorem kHypercatMandel_at_zero_of_pos {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    kHypercatMandel α β k j 0 = -1 := by
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [kHypercatMandel_apply, kHypercatPhotonVar_at_zero hα hβ hk j,
    kHypercatMeanPhoton_at_zero hα hβ hk j, zero_sub, neg_div, div_self hj_ne]

/-- Small-amplitude limit for excited modes $1 \le j$:
$\lim_{x \to 0^+} \mathcal{Q}(\alpha, \beta; k, j; x) = -1$. -/
theorem tendsto_kHypercatMandel_pos_nhdsGT_zero {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) (hpq : p ≤ q + 1) {k j : ℕ} (hk : 1 ≤ k)
    (hj : 1 ≤ j) :
    Tendsto (kHypercatMandel α β k j) (𝓝[>] 0) (𝓝 (-1)) := by
  have hr_mem : p < q + 1 ∨ (p = q + 1 ∧ |(1 / 2 : ℝ)| < 1) :=
    hpq.lt_or_eq.imp id fun heq ↦ ⟨heq, by norm_num⟩
  let g₀ : ℝ → ℝ := fun x ↦ ∑' n : ℕ, x ^ (n * k) / hypergeomRho α β (n * k + j)
  let g₁ : ℝ → ℝ := fun x ↦ ∑' n : ℕ, ((n * k + j : ℕ) : ℝ) * x ^ (n * k) /
    hypergeomRho α β (n * k + j)
  let g₂ : ℝ → ℝ := fun x ↦ ∑' n : ℕ, ((n * k + j : ℕ) : ℝ) ^ 2 * x ^ (n * k) /
    hypergeomRho α β (n * k + j)
  have hsum₀ : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n * k) / hypergeomRho α β (n * k + j)) := by
    simpa using summable_subseries_pow_mul_mp hα hβ 0 hk j hr_mem
  have hsum₁ : Summable (fun n : ℕ ↦
      ((n * k + j : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n * k) / hypergeomRho α β (n * k + j)) := by
    simpa using summable_subseries_pow_mul_mp hα hβ 1 hk j hr_mem
  have hsum₂ := summable_subseries_pow_mul_mp hα hβ 2 hk j hr_mem
  have hcont₀ : ContinuousOn g₀ (Icc (-1 / 2) (1 / 2)) :=
    continuousOn_tsum (fun n ↦ by fun_prop) hsum₀ fun n x hx ↦ by
      have habs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
      have hrho := hypergeomRho_pos hα hβ (n * k + j)
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hrho]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) habs _) hrho.le
  have hcont₁ : ContinuousOn g₁ (Icc (-1 / 2) (1 / 2)) :=
    continuousOn_tsum (fun n ↦ by fun_prop) hsum₁ fun n x hx ↦ by
      have habs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
      have hrho := hypergeomRho_pos hα hβ (n * k + j)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow,
        abs_of_pos hrho]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) habs _) (Nat.cast_nonneg _))
        hrho.le
  have hcont₂ : ContinuousOn g₂ (Icc (-1 / 2) (1 / 2)) :=
    continuousOn_tsum (fun n ↦ by fun_prop) hsum₂ fun n x hx ↦ by
      have habs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
      have hrho := hypergeomRho_pos hα hβ (n * k + j)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sq_nonneg _), abs_pow,
        abs_of_pos hrho]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) habs _) (sq_nonneg _))
        hrho.le
  have hg₀_zero : g₀ 0 = 1 / hypergeomRho α β j := by
    dsimp only [g₀]; rw [tsum_eq_single 0] <;>
      [simp; (intro n hn; simp [zero_pow (Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero hn) hk))])]
  have hg₁_zero : g₁ 0 = (j : ℝ) / hypergeomRho α β j := by
    dsimp only [g₁]; rw [tsum_eq_single 0] <;>
      [simp; (intro n hn; simp [zero_pow (Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero hn) hk))])]
  have hg₂_zero : g₂ 0 = (j : ℝ) ^ 2 / hypergeomRho α β j := by
    dsimp only [g₂]; rw [tsum_eq_single 0] <;>
      [simp; (intro n hn; simp [zero_pow (Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero hn) hk))])]
  have hlim₀ : Tendsto g₀ (𝓝[>] 0) (𝓝 (1 / hypergeomRho α β j)) :=
    hg₀_zero ▸ tendsto_nhdsWithin_of_tendsto_nhds
      (hcont₀.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))).tendsto
  have hlim₁ : Tendsto g₁ (𝓝[>] 0) (𝓝 ((j : ℝ) / hypergeomRho α β j)) :=
    hg₁_zero ▸ tendsto_nhdsWithin_of_tendsto_nhds
      (hcont₁.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))).tendsto
  have hlim₂ : Tendsto g₂ (𝓝[>] 0) (𝓝 ((j : ℝ) ^ 2 / hypergeomRho α β j)) :=
    hg₂_zero ▸ tendsto_nhdsWithin_of_tendsto_nhds
      (hcont₂.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))).tendsto
  have hrho_ne : hypergeomRho α β j ≠ 0 := (hypergeomRho_pos hα hβ j).ne'
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmean_lim : Tendsto (kHypercatMeanPhoton α β k j) (𝓝[>] 0) (𝓝 (j : ℝ)) := by
    have hdiv := hlim₁.div hlim₀ (one_div_ne_zero hrho_ne)
    have hsimp : ((j : ℝ) / hypergeomRho α β j) / (1 / hypergeomRho α β j) = (j : ℝ) := by
      field_simp
    rw [hsimp] at hdiv
    refine hdiv.congr fun x ↦ ?_
    dsimp only [Pi.div_apply]
    rw [kHypercatMeanPhoton_apply]
  have hm2_lim : Tendsto (kHypercatSecondMoment α β k j) (𝓝[>] 0) (𝓝 ((j : ℝ) ^ 2)) := by
    have hdiv := hlim₂.div hlim₀ (one_div_ne_zero hrho_ne)
    have hsimp : ((j : ℝ) ^ 2 / hypergeomRho α β j) / (1 / hypergeomRho α β j) = (j : ℝ) ^ 2 := by
      field_simp
    rw [hsimp] at hdiv
    refine hdiv.congr fun x ↦ ?_
    dsimp only [Pi.div_apply]
    rw [kHypercatSecondMoment_apply]
  have hQ_lim := ((hm2_lim.sub (hmean_lim.pow 2)).sub hmean_lim).div hmean_lim hj_ne
  have hQ_lim' : Tendsto (kHypercatMandel α β k j) (𝓝[>] 0)
      (𝓝 ((((j : ℝ) ^ 2 - (j : ℝ) ^ 2) - (j : ℝ)) / (j : ℝ))) := by
    refine hQ_lim.congr fun x ↦ ?_
    dsimp only [Pi.div_apply, Pi.sub_apply, Pi.pow_apply]
    rw [kHypercatMandel_apply, kHypercatPhotonVar_apply]
  simpa only [sub_self, zero_sub, neg_div, div_self hj_ne] using hQ_lim'

/-- Large-amplitude asymptotic limit for canonical even $2$-cats ($j = 0$):
$\lim_{x \to \infty} \mathcal{Q}(\cdot, \cdot; 2, 0; x) = 0$. -/
theorem tendsto_canonical_k2_j0_mandel_atTop :
    Tendsto (kHypercatMandel (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 2 0) atTop (𝓝 0) := by
  have hev : kHypercatMandel (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 2 0 =ᶠ[atTop]
      fun x : ℝ ↦ x / (Real.sinh x * Real.cosh x) :=
    eventually_atTop.mpr ⟨1, fun x hx ↦ (canonical_k2_j0_mandel (by linarith)).1⟩
  have hlim : Tendsto (fun x : ℝ ↦ x / (Real.sinh x * Real.cosh x)) atTop (𝓝 0) := by
    have hid : ∀ x : ℝ, x / (Real.sinh x * Real.cosh x) =
        4 * (x * Real.exp (-2 * x)) / (1 - Real.exp (-4 * x)) := fun x ↦ by
      rw [Real.sinh_eq, Real.cosh_eq]
      have hsc : (Real.exp x - Real.exp (-x)) / 2 * ((Real.exp x + Real.exp (-x)) / 2) =
          (Real.exp (2 * x) - Real.exp (-2 * x)) / 4 := by
        have he2 : Real.exp x * Real.exp x = Real.exp (2 * x) := by
          rw [← Real.exp_add]; congr 1; ring
        have hem2 : Real.exp (-x) * Real.exp (-x) = Real.exp (-2 * x) := by
          rw [← Real.exp_add]; congr 1; ring
        calc ((Real.exp x - Real.exp (-x)) / 2) * ((Real.exp x + Real.exp (-x)) / 2)
            = (Real.exp x * Real.exp x - Real.exp (-x) * Real.exp (-x)) / 4 := by ring
          _ = (Real.exp (2 * x) - Real.exp (-2 * x)) / 4 := by rw [he2, hem2]
      rw [hsc, div_div_eq_mul_div, ← mul_div_mul_right _ _ (Real.exp_ne_zero (-2 * x))]
      have h1 : Real.exp (2 * x) * Real.exp (-2 * x) = 1 := by rw [← Real.exp_add]; simp
      have h2 : Real.exp (-2 * x) * Real.exp (-2 * x) = Real.exp (-4 * x) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [sub_mul, h1, h2]
      ring
    have hxexp : Tendsto (fun x : ℝ ↦ x * Real.exp (-2 * x)) atTop (𝓝 0) := by
      have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      have heq : (fun x : ℝ ↦ x * Real.exp (-2 * x)) =
          fun x ↦ (1 / 2 : ℝ) * (((fun t : ℝ ↦ t ^ 1 * Real.exp (-t)) ∘ (2 * ·)) x) := by
        ext x; dsimp only [Function.comp_apply]; rw [pow_one, neg_mul]; ring
      rw [heq]; simpa using h2.const_mul (1 / 2 : ℝ)
    have hden : Tendsto (fun x : ℝ ↦ 1 - Real.exp (-4 * x)) atTop (𝓝 1) := by
      have h4 : Tendsto (fun x : ℝ ↦ Real.exp (-4 * x)) atTop (𝓝 0) := by
        have hcomp := Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4)))
        refine hcomp.congr fun x ↦ ?_
        dsimp only [Function.comp_apply, id_eq]; congr 1; ring
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h4
    refine (((hxexp.const_mul 4).div hden one_ne_zero).congr fun x ↦ (hid x).symm).trans ?_
    simp
  exact hlim.congr' hev.symm

/-- Large-amplitude asymptotic limit for canonical odd $2$-cats ($j = 1$):
$\lim_{x \to \infty} \mathcal{Q}(\cdot, \cdot; 2, 1; x) = 0$. -/
theorem tendsto_canonical_k2_j1_mandel_atTop :
    Tendsto (kHypercatMandel (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 2 1) atTop (𝓝 0) := by
  have hev : kHypercatMandel (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 2 1 =ᶠ[atTop]
      fun x : ℝ ↦ -kHypercatMandel (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) 2 0 x :=
    eventually_atTop.mpr ⟨1, fun x hx ↦ by
      dsimp only
      rw [(canonical_k2_j1_mandel (by linarith)).1, (canonical_k2_j0_mandel (by linarith)).1]⟩
  exact (tendsto_canonical_k2_j0_mandel_atTop.neg.congr' hev.symm).trans (by simp)

/-! ### 3. Susskind--Glogower Closed Forms and $k \ge 2$ Sign-Reversal Counterexamples -/

/-- Closed-form Susskind--Glogower ($p = 1, q = 0, \alpha = (1)$) mean photon number
$\langle \hat{n}\rangle(1, \cdot; k, j; x) = j + \frac{k x^k}{1 - x^k}$ for $k \ge 1$ and
$0 \le x < 1$. -/
theorem susskindGlogower_kHypercatMeanPhoton {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x < 1) :
    kHypercatMeanPhoton ![1] (![] : Fin 0 → ℝ) k j x = (j : ℝ) + k * x ^ k / (1 - x ^ k) := by
  have hx_lt : x ^ k < 1 := pow_lt_one₀ hx0 hx1 (by omega)
  have hx_nn : 0 ≤ x ^ k := pow_nonneg hx0 k
  have hnorm : ‖x ^ k‖ < 1 := by rwa [Real.norm_of_nonneg hx_nn]
  have hrho : ∀ n : ℕ, hypergeomRho ![1] (![] : Fin 0 → ℝ) (n * k + j) = 1 := fun n ↦ by
    rw [hypergeomRho_singleton_empty, ascPochhammer_eval_one,
      div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  have hden : (∑' n : ℕ, x ^ (n * k) / hypergeomRho ![1] (![] : Fin 0 → ℝ) (n * k + j)) =
      (1 - x ^ k)⁻¹ := by
    simp_rw [hrho, div_one, pow_mul']
    exact tsum_geometric_of_lt_one hx_nn hx_lt
  have hnum : (∑' n : ℕ, ((n * k + j : ℕ) : ℝ) * x ^ (n * k) /
        hypergeomRho ![1] (![] : Fin 0 → ℝ) (n * k + j)) =
      (j : ℝ) * (1 - x ^ k)⁻¹ + (k : ℝ) * x ^ k / (1 - x ^ k) ^ 2 := by
    simp_rw [hrho, div_one, pow_mul']
    have hs_geom : Summable (fun n : ℕ ↦ (j : ℝ) * (x ^ k) ^ n) :=
      (summable_geometric_of_lt_one hx_nn hx_lt).mul_left (j : ℝ)
    have hs_coe : Summable (fun n : ℕ ↦ (n : ℝ) * (x ^ k) ^ n) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
    have hs_arith : Summable (fun n : ℕ ↦ ((n : ℝ) * (k : ℝ)) * (x ^ k) ^ n) :=
      (hs_coe.mul_left (k : ℝ)).congr fun n ↦ by ring
    have heq : (fun n : ℕ ↦ ((n * k + j : ℕ) : ℝ) * (x ^ k) ^ n) =
        fun n : ℕ ↦ (j : ℝ) * (x ^ k) ^ n + ((n : ℝ) * (k : ℝ)) * (x ^ k) ^ n := by
      ext n; push_cast; ring
    rw [heq, hs_geom.tsum_add hs_arith, tsum_mul_left, tsum_geometric_of_lt_one hx_nn hx_lt,
      show (∑' n : ℕ, ((n : ℝ) * (k : ℝ)) * (x ^ k) ^ n) =
        (k : ℝ) * ∑' n : ℕ, (n : ℝ) * (x ^ k) ^ n from by
          rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by ring,
      tsum_coe_mul_geometric_of_norm_lt_one hnorm]
    ring
  rw [kHypercatMeanPhoton_apply, hnum, hden]
  have h1x : 1 - x ^ k ≠ 0 := by linarith
  field_simp

/-- Closed-form Susskind--Glogower ($p = 1, q = 0, \alpha = (1)$) photon-number variance
$\sigma_{\hat{n}}^2(1, \cdot; k, j; x) = \frac{k^2 x^k}{(1 - x^k)^2}$ for $k \ge 1$ and
$0 \le x < 1$. -/
theorem susskindGlogower_kHypercatPhotonVar {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x < 1) :
    kHypercatPhotonVar ![1] (![] : Fin 0 → ℝ) k j x = (k : ℝ) ^ 2 * x ^ k / (1 - x ^ k) ^ 2 := by
  have hx_lt : x ^ k < 1 := pow_lt_one₀ hx0 hx1 (by omega)
  have hx_nn : 0 ≤ x ^ k := pow_nonneg hx0 k
  have hnorm : ‖x ^ k‖ < 1 := by rwa [Real.norm_of_nonneg hx_nn]
  have hrho : ∀ n : ℕ, hypergeomRho ![1] (![] : Fin 0 → ℝ) (n * k + j) = 1 := fun n ↦ by
    rw [hypergeomRho_singleton_empty, ascPochhammer_eval_one,
      div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  have hden : (∑' n : ℕ, x ^ (n * k) / hypergeomRho ![1] (![] : Fin 0 → ℝ) (n * k + j)) =
      (1 - x ^ k)⁻¹ := by
    simp_rw [hrho, div_one, pow_mul']; exact tsum_geometric_of_lt_one hx_nn hx_lt
  have hs0 : Summable (fun n : ℕ ↦ (x ^ k) ^ n) := summable_geometric_of_lt_one hx_nn hx_lt
  have hs1 : Summable (fun n : ℕ ↦ (n : ℝ) * (x ^ k) ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hs2 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * (x ^ k) ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
  have hts2 : (∑' n : ℕ, (n : ℝ) ^ 2 * (x ^ k) ^ n) =
      x ^ k * (1 + x ^ k) / (1 - x ^ k) ^ 3 := by
    have hs2_tail : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * (x ^ k) ^ (n + 1)) =
        x ^ k * (∑' n : ℕ, (n : ℝ) ^ 2 * (x ^ k) ^ n + 2 * ∑' n : ℕ, (n : ℝ) * (x ^ k) ^ n +
          ∑' n : ℕ, (x ^ k) ^ n) := by
      have heq : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 * (x ^ k) ^ (n + 1)) =
          fun n : ℕ ↦ x ^ k * ((n : ℝ) ^ 2 * (x ^ k) ^ n + 2 * ((n : ℝ) * (x ^ k) ^ n) +
            (x ^ k) ^ n) := by
        ext n; push_cast; rw [pow_succ]; ring
      rw [heq, tsum_mul_left, ((hs2.add (hs1.mul_left 2)).tsum_add hs0),
        hs2.tsum_add (hs1.mul_left 2), tsum_mul_left]
    have hS2_eq : (∑' n : ℕ, (n : ℝ) ^ 2 * (x ^ k) ^ n) =
        x ^ k * (∑' n : ℕ, (n : ℝ) ^ 2 * (x ^ k) ^ n + 2 * (x ^ k / (1 - x ^ k) ^ 2) +
          (1 - x ^ k)⁻¹) := by
      calc (∑' n : ℕ, (n : ℝ) ^ 2 * (x ^ k) ^ n)
          = ((0 : ℕ) : ℝ) ^ 2 * (x ^ k) ^ 0 +
              ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * (x ^ k) ^ (n + 1) := hs2.tsum_eq_zero_add
        _ = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * (x ^ k) ^ (n + 1) := by simp
        _ = x ^ k * (∑' n : ℕ, (n : ℝ) ^ 2 * (x ^ k) ^ n + 2 * (x ^ k / (1 - x ^ k) ^ 2) +
              (1 - x ^ k)⁻¹) := by
            rw [hs2_tail, tsum_coe_mul_geometric_of_norm_lt_one hnorm,
              tsum_geometric_of_lt_one hx_nn hx_lt]
    have h1x : 1 - x ^ k ≠ 0 := by linarith
    have hlin : (1 - x ^ k) * (∑' n : ℕ, (n : ℝ) ^ 2 * (x ^ k) ^ n) =
        x ^ k * (2 * (x ^ k / (1 - x ^ k) ^ 2) + (1 - x ^ k)⁻¹) := by
      rw [sub_mul, one_mul]
      nth_rw 1 [hS2_eq]
      ring
    have hmul : (∑' n : ℕ, (n : ℝ) ^ 2 * (x ^ k) ^ n) * (1 - x ^ k) ^ 3 =
        x ^ k * (1 + x ^ k) := by
      calc
        (∑' n : ℕ, (n : ℝ) ^ 2 * (x ^ k) ^ n) * (1 - x ^ k) ^ 3
          = (1 - x ^ k) ^ 2 * ((1 - x ^ k) * (∑' n : ℕ, (n : ℝ) ^ 2 * (x ^ k) ^ n)) := by ring
        _ = (1 - x ^ k) ^ 2 * (x ^ k * (2 * (x ^ k / (1 - x ^ k) ^ 2) + (1 - x ^ k)⁻¹)) := by
            rw [hlin]
        _ = x ^ k * (1 + x ^ k) := by field_simp; ring
    exact eq_div_of_mul_eq (pow_ne_zero 3 h1x) hmul
  have hnum2 : (∑' n : ℕ, ((n * k + j : ℕ) : ℝ) ^ 2 * x ^ (n * k) /
        hypergeomRho ![1] (![] : Fin 0 → ℝ) (n * k + j)) =
      (j : ℝ) ^ 2 * (1 - x ^ k)⁻¹ + 2 * (j : ℝ) * (k : ℝ) * (x ^ k / (1 - x ^ k) ^ 2) +
        (k : ℝ) ^ 2 * (x ^ k * (1 + x ^ k) / (1 - x ^ k) ^ 3) := by
    simp_rw [hrho, div_one, pow_mul']
    have heq : (fun n : ℕ ↦ ((n * k + j : ℕ) : ℝ) ^ 2 * (x ^ k) ^ n) =
        fun n : ℕ ↦ (j : ℝ) ^ 2 * (x ^ k) ^ n +
          2 * (j : ℝ) * (k : ℝ) * ((n : ℝ) * (x ^ k) ^ n) +
          (k : ℝ) ^ 2 * ((n : ℝ) ^ 2 * (x ^ k) ^ n) := by
      ext n; push_cast; ring
    rw [heq, ((hs0.mul_left _).add (hs1.mul_left _)).tsum_add (hs2.mul_left _),
      (hs0.mul_left _).tsum_add (hs1.mul_left _), tsum_mul_left, tsum_mul_left, tsum_mul_left,
      tsum_geometric_of_lt_one hx_nn hx_lt, tsum_coe_mul_geometric_of_norm_lt_one hnorm, hts2]
  rw [kHypercatPhotonVar_apply, kHypercatSecondMoment_apply, hnum2, hden,
    susskindGlogower_kHypercatMeanPhoton hk j hx0 hx1]
  have h1x : 1 - x ^ k ≠ 0 := by linarith
  field_simp; ring

/-- Strict monotonicity reversal for $k \ge 2$ ($j = 1$): for Susskind--Glogower
($p = 1, q = 0, \alpha = (1)$), $f(m) = 1/\sqrt{m}$ is strictly decreasing on $m \ge 1$, yet at
$k = 2, j = 1, x = 1/4$ the Mandel parameter is $\mathcal{Q} = -\frac{191}{255} < 0$. -/
theorem susskindGlogower_k2_j1_strictAnti_and_mandel_neg :
    StrictAntiOn (hypergeomDeformation ![1] (![] : Fin 0 → ℝ)) (Set.Ici 1) ∧
      kHypercatMandel ![1] (![] : Fin 0 → ℝ) 2 1 (1 / 4) = -191 / 255 ∧
      kHypercatMandel ![1] (![] : Fin 0 → ℝ) 2 1 (1 / 4) < 0 := by
  have hanti : StrictAntiOn (hypergeomDeformation ![1] (![] : Fin 0 → ℝ)) (Set.Ici 1) := by
    intro a ha b hb hab
    clear hb
    have hstep : ∀ n : ℕ, 1 ≤ n →
        hypergeomDeformation ![1] (![] : Fin 0 → ℝ) (n + 1) <
          hypergeomDeformation ![1] (![] : Fin 0 → ℝ) n := fun n hn ↦ by
      rw [hypergeomDeformation_susskindGlogower hn,
        hypergeomDeformation_susskindGlogower (by omega : 1 ≤ n + 1)]
      exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
        (Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast Nat.lt_succ_self n))
    induction b, hab using Nat.le_induction with
    | base => exact hstep a ha
    | succ b hlt ih => exact lt_trans (hstep b (le_trans ha (Nat.le_of_succ_le hlt))) ih
  have hQ : kHypercatMandel ![1] (![] : Fin 0 → ℝ) 2 1 (1 / 4) = -191 / 255 := by
    rw [kHypercatMandel_apply,
      susskindGlogower_kHypercatPhotonVar (by decide : 1 ≤ 2) 1 (by norm_num) (by norm_num),
      susskindGlogower_kHypercatMeanPhoton (by decide : 1 ≤ 2) 1 (by norm_num) (by norm_num)]
    norm_num
  exact ⟨hanti, hQ, by rw [hQ]; norm_num⟩

/-- Dual Susskind--Glogower ($p = 0, q = 1, \beta = (1)$) sign reversal for $k \ge 2$ ($j = 0$):
$f(m) = \sqrt{m}$ is strictly increasing on $m \ge 1$, yet at $k = 2, j = 0, x = 1/2$ we have
$\mathcal{Q} > 0$. -/
theorem dualSG_k2_j0_strictMono_and_mandel_pos :
    StrictMonoOn (hypergeomDeformation (![] : Fin 0 → ℝ) ![1]) (Set.Ici 1) ∧
      0 < kHypercatMandel (![] : Fin 0 → ℝ) ![1] 2 0 (1 / 2) := by
  have hmono : StrictMonoOn (hypergeomDeformation (![] : Fin 0 → ℝ) ![1]) (Set.Ici 1) := by
    intro a ha b hb hab
    clear hb
    have hstep : ∀ n : ℕ, 1 ≤ n →
        hypergeomDeformation (![] : Fin 0 → ℝ) ![1] n <
          hypergeomDeformation (![] : Fin 0 → ℝ) ![1] (n + 1) := fun n hn ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [hypergeomDeformation_succ, hypergeomDeformation_succ]
      simp only [Fin.prod_univ_one, Fin.isValue, Matrix.cons_val_zero, Fin.prod_univ_zero,
        div_one, Nat.cast_add, Nat.cast_one]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    induction b, hab using Nat.le_induction with
    | base => exact hstep a ha
    | succ b hlt ih => exact lt_trans ih (hstep b (le_trans ha (Nat.le_of_succ_le hlt)))
  have hx : (0 : ℝ) < 1 / 2 := by norm_num
  have hα := empty_pos_mp
  have hβ := singleton_pos_mp zero_lt_one
  have hk : (1 : ℕ) ≤ 2 := by decide
  have hpq : 0 < 1 + 1 ∨ (0 = 1 + 1 ∧ |(1 / 2 : ℝ)| < 1) := Or.inl (by omega)
  have hsum0 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n * 2) /
      hypergeomRho (![] : Fin 0 → ℝ) ![1] (n * 2 + 0)) := by
    simpa using summable_subseries_pow_mul_mp hα hβ 0 hk 0 hpq
  have hsum1 : Summable (fun n : ℕ ↦ ((n * 2 + 0 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n * 2) /
      hypergeomRho (![] : Fin 0 → ℝ) ![1] (n * 2 + 0)) := by
    simpa using summable_subseries_pow_mul_mp hα hβ 1 hk 0 hpq
  have hsum2 := summable_subseries_pow_mul_mp hα hβ 2 hk 0 hpq
  have hS_ge_one : 1 ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n * 2) /
      hypergeomRho (![] : Fin 0 → ℝ) ![1] (n * 2 + 0) := by
    calc (1 : ℝ)
        = (1 / 2 : ℝ) ^ (0 * 2) / hypergeomRho (![] : Fin 0 → ℝ) ![1] (0 * 2 + 0) := by simp
      _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n * 2) /
            hypergeomRho (![] : Fin 0 → ℝ) ![1] (n * 2 + 0) :=
          hsum0.le_tsum 0 fun n _ ↦
            div_nonneg (pow_nonneg (by positivity) _) (hypergeomRho_pos hα hβ _).le
  have hM1_le : (∑' n : ℕ, ((n * 2 + 0 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n * 2) /
      hypergeomRho (![] : Fin 0 → ℝ) ![1] (n * 2 + 0)) ≤ 1 / 3 := by
    have hgeom : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ (n + 1)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (add_left_injective 1)
    have hgeom_val : (∑' n : ℕ, (1 / 4 : ℝ) ^ (n + 1)) = 1 / 3 := by
      have ht := ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num)).tsum_eq_zero_add)
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at ht
      norm_num at ht ⊢; linarith
    rw [hsum1.tsum_eq_zero_add, show ((0 * 2 + 0 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (0 * 2) / _ = 0 by simp,
      zero_add, ← hgeom_val]
    refine ((summable_nat_add_iff 1).mpr hsum1).tsum_le_tsum (fun n ↦ ?_) hgeom
    rw [hypergeomRho_empty_singleton, ascPochhammer_eval_one, ← sq]
    have hle_fac : ((n + 1) * 2 : ℕ) ≤ (((n + 1) * 2).factorial : ℕ) := Nat.self_le_factorial _
    have hle_sq : (((n + 1) * 2 : ℕ) : ℝ) ≤ ((((n + 1) * 2).factorial : ℝ)) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (((n + 1) * 2).factorial : ℝ) :=
        Nat.one_le_cast.mpr (Nat.factorial_pos _)
      have h2 : (((n + 1) * 2 : ℕ) : ℝ) ≤ (((n + 1) * 2).factorial : ℝ) := by
        exact_mod_cast hle_fac
      nlinarith
    have hdiv_le : (((n + 1) * 2 + 0 : ℕ) : ℝ) / ((((n + 1) * 2).factorial : ℝ) ^ 2) ≤ 1 := by
      rw [Nat.add_zero, div_le_one (sq_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)))]
      exact hle_sq
    have hpow : (1 / 2 : ℝ) ^ ((n + 1) * 2) = (1 / 4 : ℝ) ^ (n + 1) := by
      rw [mul_comm (n + 1) 2, pow_mul]; norm_num
    rw [hpow, mul_div_right_comm]
    exact mul_le_of_le_one_left (pow_nonneg (by positivity) _) hdiv_le
  have hM2_ge : 2 * (∑' n : ℕ, ((n * 2 + 0 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n * 2) /
        hypergeomRho (![] : Fin 0 → ℝ) ![1] (n * 2 + 0)) ≤
      ∑' n : ℕ, ((n * 2 + 0 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (n * 2) /
        hypergeomRho (![] : Fin 0 → ℝ) ![1] (n * 2 + 0) := by
    rw [← tsum_mul_left]
    refine (hsum1.mul_left 2).tsum_le_tsum (fun n ↦ ?_) hsum2
    cases n with
    | zero => simp
    | succ m =>
      have hm2 : (2 : ℝ) ≤ ((m + 1) * 2 : ℝ) := by exact_mod_cast (by omega : 2 ≤ (m + 1) * 2)
      rw [mul_div_assoc', ← mul_assoc]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
        (pow_nonneg (by positivity) _)) (hypergeomRho_pos hα hβ _).le
      simp only [Nat.add_zero, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      nlinarith
  have hmean_pos := kHypercatMeanPhoton_pos hα hβ hk 0 hx hpq
  rw [kHypercatMandel_eq_fanoFactor_sub_one _ _ _ _ hmean_pos.ne', kHypercatFanoFactor_apply,
    kHypercatPhotonVar_apply, kHypercatSecondMoment_apply, kHypercatMeanPhoton_apply]
  set S := ∑' n : ℕ, (1 / 2 : ℝ) ^ (n * 2) / hypergeomRho (![] : Fin 0 → ℝ) ![1] (n * 2 + 0)
  set M₁ := ∑' n : ℕ, ((n * 2 + 0 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n * 2) /
    hypergeomRho (![] : Fin 0 → ℝ) ![1] (n * 2 + 0)
  set M₂ := ∑' n : ℕ, ((n * 2 + 0 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (n * 2) /
    hypergeomRho (![] : Fin 0 → ℝ) ![1] (n * 2 + 0)
  have hM1_pos : 0 < M₁ := by
    have ht1 : 0 < ((1 * 2 + 0 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (1 * 2) /
        hypergeomRho (![] : Fin 0 → ℝ) ![1] (1 * 2 + 0) :=
      div_pos (by norm_num) (hypergeomRho_pos hα hβ _)
    exact lt_of_lt_of_le ht1 (hsum1.le_tsum 1 fun n _ ↦
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) _))
        (hypergeomRho_pos hα hβ _).le)
  have hratio_ge : 2 ≤ M₂ / M₁ := (le_div_iff₀ hM1_pos).mpr hM2_ge
  have hmean_le : M₁ / S ≤ 1 / 3 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [hS_ge_one, hM1_le]
  have heq : (M₂ / S - (M₁ / S) ^ 2) / (M₁ / S) - 1 = M₂ / M₁ - M₁ / S - 1 := by
    have hS0 : S ≠ 0 := by linarith
    have hM0 : M₁ ≠ 0 := hM1_pos.ne'
    field_simp
  refine ⟨hmono, ?_⟩
  rw [heq]
  linarith

end Papers.arxiv_1910_08180
end

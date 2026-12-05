module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaldo Mandel, "Large finite products of
   small fractions", arXiv:1908.00839v2, https://arxiv.org/abs/1908.00839. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.DSlope

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Calculus.DSlope.Basic

/-!
# S-functions, C-functions, and Finite Product Definitions

Foundational definitions and local analytic characterizations from Arnaldo Mandel's
"Large finite products of small fractions" (`arXiv:1908.00839v2`), formalized in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_1908_00839.IsSFunction`: functions analytic at `0` satisfying
  `h 0 = 0`, `0 < deriv h 0`, `iteratedDeriv 2 h 0 = 0`, and `iteratedDeriv 2 h x ≤ 0`
  on `𝓝[>] 0`.
* `Papers.arxiv_1908_00839.IsCFunction`: locally nonconstant functions analytic at `0`
  satisfying `0 < H 0`, `deriv H 0 = 0`, and `iteratedDeriv 2 H x ≤ 0` on `𝓝[>] 0`.
* `Papers.arxiv_1908_00839.prop1_sFunction_iff_repaired`: repaired local Taylor
  characterization of S-functions, allowing any positive slope `α > 0` in the locally linear
  branch.
* `Papers.arxiv_1908_00839.prop1_literal_counterexample`: counterexample `h x = 2 * x` showing
  that the literal `h = id` clause of Proposition 1(2) in `arXiv:1908.00839v2` omits linear
  functions of slope `α ≠ 1`.
* `Papers.arxiv_1908_00839.prop2_cFunction_iff`: local Taylor characterization of
  C-functions (Proposition 4).
* `Papers.arxiv_1908_00839.IsCompatible`, `Papers.arxiv_1908_00839.truncIdx`,
  `Papers.arxiv_1908_00839.termCount`, `Papers.arxiv_1908_00839.prodD`,
  `Papers.arxiv_1908_00839.prodK`, `Papers.arxiv_1908_00839.prodE`,
  `Papers.arxiv_1908_00839.quotRatio`: parameter compatibility, truncation index, term count,
  and finite products `D_n`, `K_n`, `E_n`.
* S/C bridge, C-function closure under addition and multiplication, S-function closure under
  addition and multiplication by C-functions, and C-function characterization of the derivative
  of nonlinear S-functions.

## Source correspondence

* Proposition 1 (`products.tex` lines 218--234): `IsSFunction`,
  `prop1_sFunction_iff_repaired`, `prop1_literal_counterexample`.
* Compatibility and products (`products.tex` lines 236--256, 308--314):
  `IsCompatible`, `truncIdx`, `termCount`, `prodD`, `prodK`, `prodE`.
* Proposition 4 (`products.tex` lines 321--334): `IsCFunction`,
  `prop2_cFunction_iff`, and S/C correspondence via `quotRatio = dslope · 0`.
* Algebraic and differential closure (`products.tex` lines 474--477):
  `IsCFunction.add`, `IsCFunction.mul`, `IsSFunction.add`, `IsSFunction.cMul`,
  `IsSFunction.deriv_isCFunction`.

## Formalization notes

* `prop1_literal_counterexample` exhibits `h x = 2 * x` as an S-function that is neither `id`
  nor of the form `α * (x - lam * x ^ k) + O(x ^ (k + 1))` with `lam > 0, k ≥ 3`.
* `id_quotRatio_and_deriv_not_isCFunction` exhibits `id` as an S-function whose `quotRatio` and
  `deriv` fail to be C-functions (`IsSFunction.quotRatio_cases` and `IsSFunction.deriv_cases` give
  the exact dichotomy).
-/

public section

open Filter Topology

open scoped Nat

namespace Papers.arxiv_1908_00839

/-! ### Local analytic and derivative helpers -/

private lemma iteratedDeriv_two_eq (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma iteratedDeriv_add_two (f : ℝ → ℝ) (j : ℕ) :
    iteratedDeriv (j + 2) f = iteratedDeriv j (iteratedDeriv 2 f) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show j + 1 + 2 = (j + 2) + 1 by omega, iteratedDeriv_succ, ih, ← iteratedDeriv_succ]

private lemma analyticOrderAt_pow_zero (n : ℕ) :
    analyticOrderAt (fun x : ℝ ↦ x ^ n) 0 = n := by
  simpa [Pi.pow_def] using
    analyticOrderAt_centeredMonomial (𝕜 := ℝ) (z₀ := (0 : ℝ)) (n := n)

private lemma isBigO_one_of_continuousAt {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    f =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound (‖f 0‖ + 1) ?_
  filter_upwards [hf.tendsto.eventually (Metric.ball_mem_nhds (f 0) zero_lt_one)] with x hx
  rw [Real.dist_eq] at hx
  simp only [Real.norm_eq_abs, abs_one, mul_one]
  linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]

private lemma isBigO_pow_pow_of_le {m n : ℕ} (hmn : m ≤ n) :
    (fun x : ℝ ↦ x ^ n) =O[𝓝 0] fun x : ℝ ↦ x ^ m := by
  refine Asymptotics.IsBigO.of_bound' ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with x hx
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
  simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_of_le_one (abs_nonneg x) hx.le hmn

private lemma analytic_isBigO_pow_iff {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) {n : ℕ} :
    (f =O[𝓝 0] fun x : ℝ ↦ x ^ n) ↔ (n : ℕ∞) ≤ analyticOrderAt f 0 := by
  refine ⟨fun hO ↦ ?_, fun hn ↦ ?_⟩
  · simpa [analyticOrderAt_pow_zero] using hf.analyticOrderAt_le_of_isBigO hO
  · obtain ⟨g, hg, hfg⟩ := (natCast_le_analyticOrderAt hf).mp hn
    have hmul : (fun x : ℝ ↦ x ^ n * g x) =O[𝓝 0] fun x : ℝ ↦ x ^ n := by
      simpa using (Asymptotics.isBigO_refl (fun x : ℝ ↦ x ^ n) (𝓝 0)).mul
        (isBigO_one_of_continuousAt hg.continuousAt)
    exact hmul.congr' (hfg.mono fun x hx ↦ by simpa [sub_zero, smul_eq_mul] using hx.symm)
      EventuallyEq.rfl

private lemma deriv_sPoly (α lam : ℝ) (k : ℕ) (x : ℝ) :
    deriv (fun y : ℝ ↦ α * (y - lam * y ^ k)) x =
      α * (1 - (k : ℝ) * lam * x ^ (k - 1)) := by
  have hd : HasDerivAt (fun y : ℝ ↦ α * (y - lam * y ^ k))
      (α * (1 - lam * ((k : ℝ) * x ^ (k - 1)))) x :=
    HasDerivAt.const_mul α
      ((hasDerivAt_id x).fun_sub ((hasDerivAt_pow k x).const_mul lam))
  rw [hd.deriv]
  ring

private lemma eventually_iteratedDeriv_two_neg_of_neg {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    {k : ℕ} (hk : 2 ≤ k) (hzero : ∀ i, 2 ≤ i → i < k → iteratedDeriv i f 0 = 0)
    (hneg : iteratedDeriv k f 0 < 0) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), iteratedDeriv 2 f x < 0 := by
  set m := k - 2 with hm_def
  have hkm : k = m + 2 := by omega
  have hg : AnalyticAt ℝ (iteratedDeriv 2 f) 0 := by
    simpa only [iteratedDeriv_two_eq] using hf.deriv.deriv
  obtain ⟨G, hGa, hG⟩ := hg.exists_eventuallyEq_sum_add_pow_mul (m + 1)
  have hsum : ∀ᶠ x in 𝓝 0, iteratedDeriv 2 f x =
      x ^ m * (iteratedDeriv k f 0 / (m ! : ℝ) + x * G x) := by
    filter_upwards [hG] with x hx
    have hsum0 : ∑ i ∈ Finset.range m, (x ^ i / (i ! : ℝ)) •
        iteratedDeriv i (iteratedDeriv 2 f) 0 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [← iteratedDeriv_add_two, hzero (i + 2) (by omega) (by omega), smul_zero]
    rw [Finset.sum_range_succ, hsum0, zero_add, ← iteratedDeriv_add_two, ← hkm] at hx
    rw [hx, smul_eq_mul, smul_eq_mul, pow_succ]
    ring
  have hlim : Tendsto (fun x : ℝ ↦ iteratedDeriv k f 0 / (m ! : ℝ) + x * G x) (𝓝 0)
      (𝓝 (iteratedDeriv k f 0 / (m ! : ℝ))) := by
    simpa using tendsto_const_nhds.add (continuousAt_id.mul hGa.continuousAt)
  have hc_neg : iteratedDeriv k f 0 / (m ! : ℝ) < 0 :=
    div_neg_of_neg_of_pos hneg (Nat.cast_pos.mpr (Nat.factorial_pos m))
  filter_upwards [nhdsWithin_le_nhds hsum,
    nhdsWithin_le_nhds (hlim.eventually (gt_mem_nhds hc_neg)), self_mem_nhdsWithin]
    with x hx hfx hx0
  rw [Set.mem_Ioi] at hx0
  rw [hx]
  exact mul_neg_of_pos_of_neg (pow_pos hx0 m) hfx

private lemma eventually_iteratedDeriv_two_pos_of_pos {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    {k : ℕ} (hk : 2 ≤ k) (hzero : ∀ i, 2 ≤ i → i < k → iteratedDeriv i f 0 = 0)
    (hpos : 0 < iteratedDeriv k f 0) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < iteratedDeriv 2 f x := by
  have hneg := eventually_iteratedDeriv_two_neg_of_neg hf.neg hk
    (fun i hi2 hik ↦ by simp [hzero i hi2 hik]) (by simpa using neg_neg_iff_pos.mpr hpos)
  filter_upwards [hneg] with x hx
  simp only [iteratedDeriv_neg] at hx
  linarith

private lemma iteratedDeriv_lt_zero_of_eventually_nonpos {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    {k : ℕ} (hk : 2 ≤ k) (hzero : ∀ i, 2 ≤ i → i < k → iteratedDeriv i f 0 = 0)
    (hne : iteratedDeriv k f 0 ≠ 0)
    (hnonpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), iteratedDeriv 2 f x ≤ 0) :
    iteratedDeriv k f 0 < 0 := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exact hneg
  · exfalso
    obtain ⟨x, hx_pos, hx_nonpos⟩ :=
      ((eventually_iteratedDeriv_two_pos_of_pos hf hk hzero hpos).and hnonpos).exists
    linarith

private lemma not_eventuallyConst_iff_analyticOrderAt_ne_top {f : ℝ → ℝ} {z₀ : ℝ} :
    ¬ EventuallyConst f (𝓝 z₀) ↔ analyticOrderAt (fun x ↦ f x - f z₀) z₀ ≠ ⊤ :=
  eventuallyConst_iff_analyticOrderAt_sub_eq_top.not

/-- If a real analytic function on a connected set `U` is not constant on `U`, then it is not
locally constant at any point `z₀ ∈ U`. -/
lemma not_eventuallyConst_of_analyticOnNhd {H : ℝ → ℝ} {U : Set ℝ}
    (hH : AnalyticOnNhd ℝ H U) (hU : IsConnected U) {z₀ x y : ℝ}
    (hz₀ : z₀ ∈ U) (hx : x ∈ U) (hy : y ∈ U) (hne : H x ≠ H y) :
    ¬ EventuallyConst H (𝓝 z₀) := by
  intro hconst
  have hsub : AnalyticOnNhd ℝ (fun z ↦ H z - H z₀) U :=
    hH.sub (analyticOnNhd_const (v := H z₀))
  have hord : analyticOrderAt (fun z ↦ H z - H z₀) z₀ = ⊤ :=
    eventuallyConst_iff_analyticOrderAt_sub_eq_top.mp hconst
  have hfreq : ∃ᶠ w in 𝓝[≠] z₀, H w - H z₀ = 0 :=
    ((analyticOrderAt_eq_top.mp hord).filter_mono nhdsWithin_le_nhds).frequently
  have heq := hsub.eqOn_zero_of_preconnected_of_frequently_eq_zero hU.isPreconnected hz₀ hfreq
  exact hne ((sub_eq_zero.mp (heq hx)).trans (sub_eq_zero.mp (heq hy)).symm)

/-- If a real function is analytic on all of `ℝ` and nonconstant, then it is not locally
constant at `0`. -/
lemma not_eventuallyConst_zero_of_analyticOnNhd {H : ℝ → ℝ}
    (hH : AnalyticOnNhd ℝ H Set.univ) (hne : ∃ x y, H x ≠ H y) :
    ¬ EventuallyConst H (𝓝 0) := by
  obtain ⟨x, y, hxy⟩ := hne
  exact not_eventuallyConst_of_analyticOnNhd hH isConnected_univ trivial trivial trivial hxy

/-! ### S-functions and C-functions -/

/-- A real function `h` is an **S-function** if it is analytic at `0`, satisfies `h 0 = 0`,
`0 < deriv h 0`, `iteratedDeriv 2 h 0 = 0`, and `iteratedDeriv 2 h x ≤ 0` for positive `x`
sufficiently close to `0`. -/
def IsSFunction (h : ℝ → ℝ) : Prop :=
  AnalyticAt ℝ h 0 ∧ h 0 = 0 ∧ 0 < deriv h 0 ∧ iteratedDeriv 2 h 0 = 0 ∧
    ∀ᶠ x in 𝓝[>] (0 : ℝ), iteratedDeriv 2 h x ≤ 0

lemma isSFunction_iff (h : ℝ → ℝ) :
    IsSFunction h ↔ AnalyticAt ℝ h 0 ∧ h 0 = 0 ∧ 0 < deriv h 0 ∧
      iteratedDeriv 2 h 0 = 0 ∧ ∀ᶠ x in 𝓝[>] (0 : ℝ), iteratedDeriv 2 h x ≤ 0 := by
  rw [IsSFunction]

lemma isSFunction_iff_deriv (h : ℝ → ℝ) :
    IsSFunction h ↔ AnalyticAt ℝ h 0 ∧ h 0 = 0 ∧ 0 < deriv h 0 ∧
      deriv (deriv h) 0 = 0 ∧ ∀ᶠ x in 𝓝[>] (0 : ℝ), deriv (deriv h) x ≤ 0 := by
  simp only [isSFunction_iff, iteratedDeriv_two_eq]

lemma IsSFunction.analyticAt {h : ℝ → ℝ} (hs : IsSFunction h) : AnalyticAt ℝ h 0 :=
  (isSFunction_iff h).mp hs |>.1

lemma IsSFunction.apply_zero {h : ℝ → ℝ} (hs : IsSFunction h) : h 0 = 0 :=
  (isSFunction_iff h).mp hs |>.2.1

lemma IsSFunction.deriv_zero_pos {h : ℝ → ℝ} (hs : IsSFunction h) : 0 < deriv h 0 :=
  (isSFunction_iff h).mp hs |>.2.2.1

lemma IsSFunction.iteratedDeriv_two_zero {h : ℝ → ℝ} (hs : IsSFunction h) :
    iteratedDeriv 2 h 0 = 0 :=
  (isSFunction_iff h).mp hs |>.2.2.2.1

lemma IsSFunction.deriv_deriv_zero {h : ℝ → ℝ} (hs : IsSFunction h) :
    deriv (deriv h) 0 = 0 := by
  rw [← iteratedDeriv_two_eq]
  exact hs.iteratedDeriv_two_zero

lemma IsSFunction.eventually_iteratedDeriv_two_nonpos {h : ℝ → ℝ} (hs : IsSFunction h) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), iteratedDeriv 2 h x ≤ 0 :=
  (isSFunction_iff h).mp hs |>.2.2.2.2

lemma IsSFunction.deriv2_nonpos {h : ℝ → ℝ} (hs : IsSFunction h) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), deriv (deriv h) x ≤ 0 := by
  simpa only [← iteratedDeriv_two_eq] using hs.eventually_iteratedDeriv_two_nonpos

lemma IsSFunction.congr {h₁ h₂ : ℝ → ℝ} (h_eq : h₁ =ᶠ[𝓝 0] h₂) :
    IsSFunction h₁ ↔ IsSFunction h₂ := by
  have h2 : iteratedDeriv 2 h₁ =ᶠ[𝓝 0] iteratedDeriv 2 h₂ := by
    filter_upwards [h_eq.eventuallyEq_nhds] with x hx
    exact hx.iteratedDeriv_eq 2
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩ <;> rw [isSFunction_iff]
  · refine ⟨hs.analyticAt.congr h_eq, ?_, ?_, ?_, ?_⟩
    · rw [← h_eq.eq_of_nhds, hs.apply_zero]
    · rw [← h_eq.deriv_eq]; exact hs.deriv_zero_pos
    · rw [← h_eq.iteratedDeriv_eq 2]; exact hs.iteratedDeriv_two_zero
    · filter_upwards [nhdsWithin_le_nhds h2, hs.eventually_iteratedDeriv_two_nonpos]
        with x hx hle; rwa [← hx]
  · refine ⟨hs.analyticAt.congr h_eq.symm, ?_, ?_, ?_, ?_⟩
    · rw [h_eq.eq_of_nhds, hs.apply_zero]
    · rw [h_eq.deriv_eq]; exact hs.deriv_zero_pos
    · rw [h_eq.iteratedDeriv_eq 2]; exact hs.iteratedDeriv_two_zero
    · filter_upwards [nhdsWithin_le_nhds h2, hs.eventually_iteratedDeriv_two_nonpos]
        with x hx hle; rwa [hx]

lemma isSFunction_linear {α : ℝ} (hα : 0 < α) : IsSFunction (fun x : ℝ ↦ α * x) := by
  rw [isSFunction_iff]
  have h1 : deriv (fun x : ℝ ↦ α * x) = fun _ ↦ α := by ext x; simp
  refine ⟨by fun_prop, by simp, by simpa using hα, by simp [iteratedDeriv_two_eq, h1],
    Filter.Eventually.of_forall fun _ ↦ by simp [iteratedDeriv_two_eq, h1]⟩

lemma isSFunction_id : IsSFunction (id : ℝ → ℝ) := by
  have hid : (id : ℝ → ℝ) = fun x ↦ 1 * x := by ext x; simp
  rw [hid]
  exact isSFunction_linear zero_lt_one

lemma IsSFunction.const_mul {h : ℝ → ℝ} (hs : IsSFunction h) {c : ℝ} (hc : 0 < c) :
    IsSFunction (fun x ↦ c * h x) := by
  rw [isSFunction_iff]
  refine ⟨analyticAt_const.mul hs.analyticAt, by simp [hs.apply_zero], ?_, ?_, ?_⟩
  · rw [deriv_const_mul c hs.analyticAt.differentiableAt]
    exact mul_pos hc hs.deriv_zero_pos
  · rw [iteratedDeriv_const_mul_field, hs.iteratedDeriv_two_zero, mul_zero]
  · filter_upwards [hs.eventually_iteratedDeriv_two_nonpos] with x hx
    rw [iteratedDeriv_const_mul_field]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le hx

/-- A real function `H` is a **C-function** if it is analytic and locally nonconstant at `0`,
satisfies `0 < H 0`, `deriv H 0 = 0`, and `iteratedDeriv 2 H x ≤ 0` for positive `x`
sufficiently close to `0`. -/
def IsCFunction (H : ℝ → ℝ) : Prop :=
  AnalyticAt ℝ H 0 ∧ ¬ EventuallyConst H (𝓝 0) ∧ 0 < H 0 ∧ deriv H 0 = 0 ∧
    ∀ᶠ x in 𝓝[>] (0 : ℝ), iteratedDeriv 2 H x ≤ 0

lemma isCFunction_iff (H : ℝ → ℝ) :
    IsCFunction H ↔ AnalyticAt ℝ H 0 ∧ ¬ EventuallyConst H (𝓝 0) ∧ 0 < H 0 ∧
      deriv H 0 = 0 ∧ ∀ᶠ x in 𝓝[>] (0 : ℝ), iteratedDeriv 2 H x ≤ 0 := by
  rw [IsCFunction]

lemma isCFunction_iff_deriv (H : ℝ → ℝ) :
    IsCFunction H ↔ AnalyticAt ℝ H 0 ∧ ¬ EventuallyConst H (𝓝 0) ∧ 0 < H 0 ∧
      deriv H 0 = 0 ∧ ∀ᶠ x in 𝓝[>] (0 : ℝ), deriv (deriv H) x ≤ 0 := by
  simp only [isCFunction_iff, iteratedDeriv_two_eq]

lemma IsCFunction.analyticAt {H : ℝ → ℝ} (hc : IsCFunction H) : AnalyticAt ℝ H 0 :=
  (isCFunction_iff H).mp hc |>.1

lemma IsCFunction.not_eventuallyConst {H : ℝ → ℝ} (hc : IsCFunction H) :
    ¬ EventuallyConst H (𝓝 0) :=
  (isCFunction_iff H).mp hc |>.2.1

lemma IsCFunction.apply_zero_pos {H : ℝ → ℝ} (hc : IsCFunction H) : 0 < H 0 :=
  (isCFunction_iff H).mp hc |>.2.2.1

lemma IsCFunction.deriv_zero {H : ℝ → ℝ} (hc : IsCFunction H) : deriv H 0 = 0 :=
  (isCFunction_iff H).mp hc |>.2.2.2.1

lemma IsCFunction.eventually_iteratedDeriv_two_nonpos {H : ℝ → ℝ} (hc : IsCFunction H) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), iteratedDeriv 2 H x ≤ 0 :=
  (isCFunction_iff H).mp hc |>.2.2.2.2

lemma IsCFunction.deriv2_nonpos {H : ℝ → ℝ} (hc : IsCFunction H) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), deriv (deriv H) x ≤ 0 := by
  simpa only [← iteratedDeriv_two_eq] using hc.eventually_iteratedDeriv_two_nonpos

lemma IsCFunction.congr {H₁ H₂ : ℝ → ℝ} (h_eq : H₁ =ᶠ[𝓝 0] H₂) :
    IsCFunction H₁ ↔ IsCFunction H₂ := by
  have h2 : iteratedDeriv 2 H₁ =ᶠ[𝓝 0] iteratedDeriv 2 H₂ := by
    filter_upwards [h_eq.eventuallyEq_nhds] with x hx
    exact hx.iteratedDeriv_eq 2
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩ <;> rw [isCFunction_iff]
  · refine ⟨hc.analyticAt.congr h_eq, ?_, ?_, ?_, ?_⟩
    · rw [← h_eq.eventuallyConst_iff]; exact hc.not_eventuallyConst
    · rw [← h_eq.eq_of_nhds]; exact hc.apply_zero_pos
    · rw [← h_eq.deriv_eq]; exact hc.deriv_zero
    · filter_upwards [nhdsWithin_le_nhds h2, hc.eventually_iteratedDeriv_two_nonpos]
        with x hx hle; rwa [← hx]
  · refine ⟨hc.analyticAt.congr h_eq.symm, ?_, ?_, ?_, ?_⟩
    · rw [h_eq.eventuallyConst_iff]; exact hc.not_eventuallyConst
    · rw [h_eq.eq_of_nhds]; exact hc.apply_zero_pos
    · rw [h_eq.deriv_eq]; exact hc.deriv_zero
    · filter_upwards [nhdsWithin_le_nhds h2, hc.eventually_iteratedDeriv_two_nonpos]
        with x hx hle; rwa [hx]

lemma IsCFunction.const_mul {H : ℝ → ℝ} (hc : IsCFunction H) {c : ℝ} (hc₀ : 0 < c) :
    IsCFunction (fun x ↦ c * H x) := by
  rw [isCFunction_iff]
  refine ⟨analyticAt_const.mul hc.analyticAt, ?_, mul_pos hc₀ hc.apply_zero_pos, ?_, ?_⟩
  · intro hconst
    apply hc.not_eventuallyConst
    have heq : H = fun x ↦ c⁻¹ * (c * H x) := by
      ext x; rw [← mul_assoc, inv_mul_cancel₀ hc₀.ne', one_mul]
    rw [heq]
    exact hconst.comp (c⁻¹ * ·)
  · rw [deriv_const_mul c hc.analyticAt.differentiableAt, hc.deriv_zero, mul_zero]
  · filter_upwards [hc.eventually_iteratedDeriv_two_nonpos] with x hx
    rw [iteratedDeriv_const_mul_field]
    exact mul_nonpos_of_nonneg_of_nonpos hc₀.le hx

/-! ### Taylor characterizations of S-functions and C-functions -/

private lemma isSFunction_of_bigO {h : ℝ → ℝ} (hha : AnalyticAt ℝ h 0)
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) {k : ℕ} (hk : 3 ≤ k)
    (hO : (fun x ↦ h x - α * (x - lam * x ^ k)) =O[𝓝 0] fun x ↦ x ^ (k + 1)) :
    IsSFunction h := by
  set R : ℝ → ℝ := fun x ↦ h x - α * (x - lam * x ^ k)
  have hpa : AnalyticAt ℝ (fun x : ℝ ↦ α * (x - lam * x ^ k)) 0 := by fun_prop
  have hRa : AnalyticAt ℝ R 0 := hha.sub hpa
  have hR_deriv : ∀ i, i < k + 1 → iteratedDeriv i R 0 = 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hRa).mp
      ((analytic_isBigO_pow_iff hRa).mp hO)
  have hh_eq : ∀ i, i < k + 1 →
      iteratedDeriv i h 0 = iteratedDeriv i (fun x : ℝ ↦ α * (x - lam * x ^ k)) 0 := by
    intro i hi
    have hsplit : h = fun x ↦ R x + α * (x - lam * x ^ k) := by ext x; simp [R]
    rw [hsplit, iteratedDeriv_fun_add (hRa.contDiffAt.of_le le_top)
      (hpa.contDiffAt.of_le le_top), hR_deriv i hi, zero_add]
  have hp_deriv : ∀ i, iteratedDeriv i (fun x : ℝ ↦ α * (x - lam * x ^ k)) 0 =
      α * ((if i = 1 then 1 else 0) - lam * (if i = k then (k ! : ℝ) else 0)) := by
    intro i
    have hc1 : ContDiffAt ℝ i (fun x : ℝ ↦ x) 0 := by fun_prop
    have hc2 : ContDiffAt ℝ i (fun x : ℝ ↦ lam * x ^ k) 0 := by fun_prop
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub hc1 hc2,
      iteratedDeriv_fun_id_zero, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    split_ifs <;> simp
  have hh0 : h 0 = 0 := by
    simpa [iteratedDeriv_zero, hp_deriv, show (0 : ℕ) ≠ k by omega] using hh_eq 0 (by omega)
  have hh1 : deriv h 0 = α := by
    simpa [iteratedDeriv_one, hp_deriv, show (1 : ℕ) ≠ k by omega] using hh_eq 1 (by omega)
  have hzero : ∀ i, 2 ≤ i → i < k → iteratedDeriv i h 0 = 0 := by
    intro i hi2 hik
    rw [hh_eq i (by omega), hp_deriv, ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega)]
    ring
  have hhk : iteratedDeriv k h 0 = -(α * lam * (k ! : ℝ)) := by
    rw [hh_eq k (by omega), hp_deriv, ite_eq_right_iff.mpr (by omega),
      ite_eq_left_iff.mpr (by omega)]
    ring
  have hneg : iteratedDeriv k h 0 < 0 := by
    rw [hhk]
    have hfac : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    linarith [mul_pos (mul_pos hα hlam) hfac]
  rw [isSFunction_iff]
  exact ⟨hha, hh0, by linarith, hzero 2 le_rfl (by omega),
    (eventually_iteratedDeriv_two_neg_of_neg hha (by omega) hzero hneg).mono fun _ hx ↦ hx.le⟩

/-- Repaired local characterization of S-functions: a function `h` analytic at `0` is an
S-function if and only if either `h x = α * x` near `0` for some `α > 0`, or there exist
`α, lam > 0` and `k ≥ 3` such that `h x - α * (x - lam * x ^ k) = O(x ^ (k + 1))` near `0`. -/
theorem prop1_sFunction_iff_repaired {h : ℝ → ℝ} (hha : AnalyticAt ℝ h 0) :
    IsSFunction h ↔
      (∃ α > 0, h =ᶠ[𝓝 0] fun x ↦ α * x) ∨
      ∃ α > 0, ∃ lam > 0, ∃ k : ℕ, 3 ≤ k ∧
        (fun x ↦ h x - α * (x - lam * x ^ k)) =O[𝓝 0] fun x ↦ x ^ (k + 1) := by
  constructor
  · intro hs
    set α := deriv h 0
    have hα : 0 < α := hs.deriv_zero_pos
    set g : ℝ → ℝ := fun x ↦ h x - α * x
    have hga : AnalyticAt ℝ g 0 := hha.sub (by fun_prop)
    by_cases htop : analyticOrderAt g 0 = ⊤
    · left
      refine ⟨α, hα, (analyticOrderAt_eq_top.mp htop).mono fun x hx ↦ sub_eq_zero.mp hx⟩
    · right
      set k := analyticOrderNatAt g 0 with hk_def
      obtain ⟨hg_zero, hgk⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hga).mp
        (Nat.cast_analyticOrderNatAt htop).symm
      simp only [← hk_def] at hgk
      have hg_eq_h : ∀ i, 2 ≤ i → iteratedDeriv i g 0 = iteratedDeriv i h 0 := by
        intro i hi
        have hc1 : ContDiffAt ℝ i h 0 := hha.contDiffAt.of_le le_top
        have hc2 : ContDiffAt ℝ i (fun x : ℝ ↦ α * x) 0 := by fun_prop
        rw [show g = fun x ↦ h x - α * x from rfl, iteratedDeriv_fun_sub hc1 hc2,
          iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero,
          ite_eq_right_iff.mpr (by omega), mul_zero, sub_zero]
      have hg0 : iteratedDeriv 0 g 0 = 0 := by simp [g, hs.apply_zero]
      have hg1 : iteratedDeriv 1 g 0 = 0 := by
        rw [iteratedDeriv_one, deriv_fun_sub hha.differentiableAt (by fun_prop),
          deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one, sub_self]
      have hg2 : iteratedDeriv 2 g 0 = 0 := by rw [hg_eq_h 2 le_rfl, hs.iteratedDeriv_two_zero]
      have hk3 : 3 ≤ k := by
        by_contra! hk_lt
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with hk0 | hk1 | hk2
        · rw [hk0] at hgk; exact hgk hg0
        · rw [hk1] at hgk; exact hgk hg1
        · rw [hk2] at hgk; exact hgk hg2
      have hh_zero : ∀ i, 2 ≤ i → i < k → iteratedDeriv i h 0 = 0 := fun i hi2 hik ↦
        (hg_eq_h i hi2).symm.trans (hg_zero i hik)
      have hhk_ne : iteratedDeriv k h 0 ≠ 0 := by rw [← hg_eq_h k (by omega)]; exact hgk
      have hhk_neg : iteratedDeriv k h 0 < 0 :=
        iteratedDeriv_lt_zero_of_eventually_nonpos hha (by omega) hh_zero hhk_ne
          hs.eventually_iteratedDeriv_two_nonpos
      set lam : ℝ := -iteratedDeriv k h 0 / ((k ! : ℝ) * α)
      have hfac_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hlam : 0 < lam := div_pos (neg_pos.mpr hhk_neg) (mul_pos hfac_pos hα)
      refine ⟨α, hα, lam, hlam, k, hk3, ?_⟩
      obtain ⟨F, hFa, hF⟩ := hha.exists_eventuallyEq_sum_add_pow_mul (k + 1)
      have hrem : (fun x ↦ h x - α * (x - lam * x ^ k)) =ᶠ[𝓝 0]
          fun x ↦ x ^ (k + 1) * F x := by
        filter_upwards [hF] with x hx
        have hsum_split : ∑ i ∈ Finset.range (k + 1),
            (x ^ i / (i ! : ℝ)) • iteratedDeriv i h 0 = α * (x - lam * x ^ k) := by
          rw [Finset.sum_range_succ]
          have hrange : Finset.range k = insert 0 (insert 1 (Finset.Ico 2 k)) := by
            ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          have hico : ∑ i ∈ Finset.Ico 2 k, (x ^ i / (i ! : ℝ)) • iteratedDeriv i h 0 = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              rw [Finset.mem_Ico] at hi; rw [hh_zero i hi.1 hi.2, smul_zero]
          have hmid : ∑ i ∈ Finset.range k, (x ^ i / (i ! : ℝ)) • iteratedDeriv i h 0 =
              α * x := by
            rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hico]
            simp [hs.apply_zero, iteratedDeriv_one, α, mul_comm]
          have hlast : (x ^ k / (k ! : ℝ)) * iteratedDeriv k h 0 = -(α * lam * x ^ k) := by
            simp only [lam]; field_simp [hfac_pos.ne', hα.ne']
          rw [hmid, smul_eq_mul, hlast]; ring
        rw [hx, hsum_split]; simp [smul_eq_mul]
      have hbig : (fun x : ℝ ↦ x ^ (k + 1) * F x) =O[𝓝 0] fun x ↦ x ^ (k + 1) := by
        simpa using (Asymptotics.isBigO_refl (fun x : ℝ ↦ x ^ (k + 1)) (𝓝 0)).mul
          (isBigO_one_of_continuousAt hFa.continuousAt)
      exact hbig.congr' hrem.symm EventuallyEq.rfl
  · rintro (⟨α, hα, heq⟩ | ⟨α, hα, lam, hlam, k, hk, hO⟩)
    · exact (IsSFunction.congr heq).mpr (isSFunction_linear hα)
    · exact isSFunction_of_bigO hha hα hlam hk hO

/-- Counterexample showing that an S-function need not equal `id` when no higher-order Taylor
correction exists: `h x = 2 * x` is an S-function, is not `id`, and admits no asymptotic expansion
of the form `α * (x - lam * x ^ k) + O(x ^ (k + 1))` with `α, lam > 0` and `k ≥ 3`. -/
theorem prop1_literal_counterexample {h : ℝ → ℝ} (hh : ∀ x, h x = 2 * x) :
    IsSFunction h ∧ h ≠ id ∧
      ¬ ∃ α > 0, ∃ lam > 0, ∃ k ≥ 3,
        (fun x ↦ h x - α * (x - lam * x ^ k)) =O[𝓝 0] fun x ↦ x ^ (k + 1) := by
  have heq : h = fun x ↦ 2 * x := funext hh
  refine ⟨by rw [heq]; exact isSFunction_linear (by norm_num), ?_, ?_⟩
  · intro hid
    have h1 := congrFun hid 1
    rw [hh 1, id_eq] at h1
    norm_num at h1
  · rintro ⟨α, hα, lam, hlam, k, hk, hO⟩
    set R : ℝ → ℝ := fun x ↦ h x - α * (x - lam * x ^ k)
    have hRa : AnalyticAt ℝ R 0 := by
      have hReq : R = fun x ↦ 2 * x - α * (x - lam * x ^ k) := by ext x; simp [R, hh x]
      rw [hReq]; fun_prop
    have hRk := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hRa).mp
      ((analytic_isBigO_pow_iff hRa).mp hO) k (by omega)
    have hR_eq : R = fun x ↦ (2 - α) * x + (α * lam) * x ^ k := by
      ext x; simp only [R, hh x]; ring
    have hc1 : ContDiffAt ℝ k (fun x : ℝ ↦ (2 - α) * x) 0 := by fun_prop
    have hc2 : ContDiffAt ℝ k (fun x : ℝ ↦ (α * lam) * x ^ k) 0 := by fun_prop
    rw [hR_eq, iteratedDeriv_fun_add hc1 hc2, iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_id_zero, ite_eq_right_iff.mpr (by omega), mul_zero, zero_add,
      iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero,
      ite_eq_left_iff.mpr (by omega)] at hRk
    have hfac : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    linarith [mul_pos (mul_pos hα hlam) hfac]

private lemma isCFunction_of_bigO {H : ℝ → ℝ} (hHa : AnalyticAt ℝ H 0)
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) {k : ℕ} (hk : 2 ≤ k)
    (hO : (fun x ↦ H x - α * (1 - lam * x ^ k)) =O[𝓝 0] fun x ↦ x ^ (k + 1)) :
    IsCFunction H := by
  set R : ℝ → ℝ := fun x ↦ H x - α * (1 - lam * x ^ k)
  have hpa : AnalyticAt ℝ (fun x : ℝ ↦ α * (1 - lam * x ^ k)) 0 := by fun_prop
  have hRa : AnalyticAt ℝ R 0 := hHa.sub hpa
  have hR_deriv : ∀ i, i < k + 1 → iteratedDeriv i R 0 = 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hRa).mp
      ((analytic_isBigO_pow_iff hRa).mp hO)
  have hH_eq : ∀ i, i < k + 1 →
      iteratedDeriv i H 0 = iteratedDeriv i (fun x : ℝ ↦ α * (1 - lam * x ^ k)) 0 := by
    intro i hi
    have hsplit : H = fun x ↦ R x + α * (1 - lam * x ^ k) := by ext x; simp [R]
    rw [hsplit, iteratedDeriv_fun_add (hRa.contDiffAt.of_le le_top)
      (hpa.contDiffAt.of_le le_top), hR_deriv i hi, zero_add]
  have hp_deriv : ∀ i, iteratedDeriv i (fun x : ℝ ↦ α * (1 - lam * x ^ k)) 0 =
      α * ((if i = 0 then 1 else 0) - lam * (if i = k then (k ! : ℝ) else 0)) := by
    intro i
    have h1 : iteratedDeriv i (fun _ : ℝ ↦ (1 : ℝ)) 0 = if i = 0 then 1 else 0 := by
      cases i with
      | zero => simp
      | succ i => simp [iteratedDeriv_const]
    have hc1 : ContDiffAt ℝ i (fun _ : ℝ ↦ (1 : ℝ)) 0 := by fun_prop
    have hc2 : ContDiffAt ℝ i (fun x : ℝ ↦ lam * x ^ k) 0 := by fun_prop
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub hc1 hc2, h1,
      iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    split_ifs <;> simp
  have hH0 : H 0 = α := by
    simpa [iteratedDeriv_zero, hp_deriv, show (0 : ℕ) ≠ k by omega] using hH_eq 0 (by omega)
  have hH1 : deriv H 0 = 0 := by
    simpa [iteratedDeriv_one, hp_deriv, show (1 : ℕ) ≠ k by omega] using hH_eq 1 (by omega)
  have hzero : ∀ i, 2 ≤ i → i < k → iteratedDeriv i H 0 = 0 := by
    intro i hi2 hik
    rw [hH_eq i (by omega), hp_deriv, ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega)]
    ring
  have hHk : iteratedDeriv k H 0 = -(α * lam * (k ! : ℝ)) := by
    rw [hH_eq k (by omega), hp_deriv, ite_eq_right_iff.mpr (by omega),
      ite_eq_left_iff.mpr (by omega)]
    ring
  have hneg : iteratedDeriv k H 0 < 0 := by
    rw [hHk]
    have hfac : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    linarith [mul_pos (mul_pos hα hlam) hfac]
  have hnc : ¬ EventuallyConst H (𝓝 0) := by
    intro hconst
    obtain ⟨c, hc⟩ := hconst.eventuallyEq_const
    have heq_deriv : iteratedDeriv k H 0 = iteratedDeriv k (fun _ : ℝ ↦ c) 0 :=
      hc.iteratedDeriv_eq k
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [iteratedDeriv_const, Nat.succ_ne_zero, ite_false] at heq_deriv
    linarith
  rw [isCFunction_iff]
  exact ⟨hHa, hnc, by linarith, hH1,
    (eventually_iteratedDeriv_two_neg_of_neg hHa hk hzero hneg).mono fun _ hx ↦ hx.le⟩

/-- Local characterization of C-functions: a locally nonconstant function `H` analytic at `0`
is a C-function if and only if there exist `α, lam > 0` and `k ≥ 2` such that
`H x - α * (1 - lam * x ^ k) = O(x ^ (k + 1))` near `0`. -/
theorem prop2_cFunction_iff {H : ℝ → ℝ} (hHa : AnalyticAt ℝ H 0)
    (hHnc : ¬ EventuallyConst H (𝓝 0)) :
    IsCFunction H ↔
      ∃ α > 0, ∃ lam > 0, ∃ k : ℕ, 2 ≤ k ∧
        (fun x ↦ H x - α * (1 - lam * x ^ k)) =O[𝓝 0] fun x ↦ x ^ (k + 1) := by
  constructor
  · intro hc
    set α := H 0
    have hα : 0 < α := hc.apply_zero_pos
    set f : ℝ → ℝ := fun x ↦ H x - α
    have hfa : AnalyticAt ℝ f 0 := hHa.sub analyticAt_const
    have htop : analyticOrderAt f 0 ≠ ⊤ :=
      not_eventuallyConst_iff_analyticOrderAt_ne_top.mp hHnc
    set k := analyticOrderNatAt f 0 with hk_def
    obtain ⟨hf_zero, hfk⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hfa).mp
      (Nat.cast_analyticOrderNatAt htop).symm
    simp only [← hk_def] at hfk
    have hf_eq_H : ∀ i, 1 ≤ i → iteratedDeriv i f 0 = iteratedDeriv i H 0 := by
      intro i hi
      have hc1 : ContDiffAt ℝ i H 0 := hHa.contDiffAt.of_le le_top
      have hc2 : ContDiffAt ℝ i (fun _ : ℝ ↦ α) 0 := by fun_prop
      rw [show f = fun x ↦ H x - α from rfl, iteratedDeriv_fun_sub hc1 hc2]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      simp [iteratedDeriv_const]
    have hf0 : iteratedDeriv 0 f 0 = 0 := by simp [f, α]
    have hf1 : iteratedDeriv 1 f 0 = 0 := by
      rw [hf_eq_H 1 le_rfl, iteratedDeriv_one, hc.deriv_zero]
    have hk2 : 2 ≤ k := by
      by_contra! hk_lt
      rcases (by omega : k = 0 ∨ k = 1) with hk0 | hk1
      · rw [hk0] at hfk; exact hfk hf0
      · rw [hk1] at hfk; exact hfk hf1
    have hH_zero : ∀ i, 2 ≤ i → i < k → iteratedDeriv i H 0 = 0 := fun i hi2 hik ↦
      (hf_eq_H i (by omega)).symm.trans (hf_zero i hik)
    have hHk_ne : iteratedDeriv k H 0 ≠ 0 := by rw [← hf_eq_H k (by omega)]; exact hfk
    have hHk_neg : iteratedDeriv k H 0 < 0 :=
      iteratedDeriv_lt_zero_of_eventually_nonpos hHa hk2 hH_zero hHk_ne
        hc.eventually_iteratedDeriv_two_nonpos
    set lam : ℝ := -iteratedDeriv k H 0 / ((k ! : ℝ) * α)
    have hfac_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hlam : 0 < lam := div_pos (neg_pos.mpr hHk_neg) (mul_pos hfac_pos hα)
    refine ⟨α, hα, lam, hlam, k, hk2, ?_⟩
    obtain ⟨F, hFa, hF⟩ := hHa.exists_eventuallyEq_sum_add_pow_mul (k + 1)
    have hrem : (fun x ↦ H x - α * (1 - lam * x ^ k)) =ᶠ[𝓝 0]
        fun x ↦ x ^ (k + 1) * F x := by
      filter_upwards [hF] with x hx
      have hsum_split : ∑ i ∈ Finset.range (k + 1),
          (x ^ i / (i ! : ℝ)) • iteratedDeriv i H 0 = α * (1 - lam * x ^ k) := by
        rw [Finset.sum_range_succ]
        have hrange : Finset.range k = insert 0 (insert 1 (Finset.Ico 2 k)) := by
          ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        have hico : ∑ i ∈ Finset.Ico 2 k, (x ^ i / (i ! : ℝ)) • iteratedDeriv i H 0 = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            rw [Finset.mem_Ico] at hi; rw [hH_zero i hi.1 hi.2, smul_zero]
        have hmid : ∑ i ∈ Finset.range k, (x ^ i / (i ! : ℝ)) • iteratedDeriv i H 0 = α := by
          rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hico]
          simp [α, iteratedDeriv_one, hc.deriv_zero]
        have hlast : (x ^ k / (k ! : ℝ)) * iteratedDeriv k H 0 = -(α * lam * x ^ k) := by
          simp only [lam]; field_simp [hfac_pos.ne', hα.ne']
        rw [hmid, smul_eq_mul, hlast]; ring
      rw [hx, hsum_split]; simp [smul_eq_mul]
    have hbig : (fun x : ℝ ↦ x ^ (k + 1) * F x) =O[𝓝 0] fun x ↦ x ^ (k + 1) := by
      simpa using (Asymptotics.isBigO_refl (fun x : ℝ ↦ x ^ (k + 1)) (𝓝 0)).mul
        (isBigO_one_of_continuousAt hFa.continuousAt)
    exact hbig.congr' hrem.symm EventuallyEq.rfl
  · rintro ⟨α, hα, lam, hlam, k, hk, hO⟩
    exact isCFunction_of_bigO hHa hα hlam hk hO

/-! ### Parameter compatibility, truncation index, term count, and finite products -/

/-- Compatibility condition on parameters `(c, d, ε)`: `ε ≤ c * d`, and if `ε = c * d`, then
`1 < c * d`. -/
def IsCompatible (c d ε : ℝ) : Prop :=
  ε ≤ c * d ∧ (ε = c * d → 1 < c * d)

lemma isCompatible_iff (c d ε : ℝ) :
    IsCompatible c d ε ↔ ε ≤ c * d ∧ (ε = c * d → 1 < c * d) := by
  rw [IsCompatible]

lemma isCompatible_d_one (c ε : ℝ) :
    IsCompatible c 1 ε ↔ ε ≤ c ∧ (ε = c → 1 < c) := by
  simp [isCompatible_iff]

lemma isCompatible_mul_d_one (c d ε : ℝ) :
    IsCompatible (c * d) 1 ε ↔ IsCompatible c d ε := by
  simp [isCompatible_iff]

lemma IsCompatible.le {c d ε : ℝ} (h : IsCompatible c d ε) : ε ≤ c * d :=
  (isCompatible_iff c d ε).mp h |>.1

lemma IsCompatible.one_lt_of_eq {c d ε : ℝ} (h : IsCompatible c d ε) (heq : ε = c * d) :
    1 < c * d :=
  (isCompatible_iff c d ε).mp h |>.2 heq

lemma IsCompatible.of_lt {c d ε : ℝ} (h : ε < c * d) : IsCompatible c d ε :=
  (isCompatible_iff c d ε).mpr ⟨h.le, fun heq ↦ absurd heq h.ne⟩

/-- Truncation index `m(n) = ⌊n * ε / (c * d) - max a b / c⌋₊`, the largest index `m`
satisfying `(c * m + a) * d / n ≤ ε` and `(c * m + b) * d / n ≤ ε` once
`max a b / c ≤ n * ε / (c * d)`. -/
noncomputable def truncIdx (a b c d ε : ℝ) (n : ℕ) : ℕ :=
  Int.toNat ⌊(n : ℝ) * ε / (c * d) - max a b / c⌋

/-- Number of indices `j ∈ ℕ` satisfying `(c * j + a) * d / n ≤ ε` and
`(c * j + b) * d / n ≤ ε`; equals `0` for small `n` when `max a b / c > n * ε / (c * d)`,
and equals `truncIdx a b c d ε n + 1` once `max a b / c ≤ n * ε / (c * d)`. -/
noncomputable def termCount (a b c d ε : ℝ) (n : ℕ) : ℕ :=
  Int.toNat (⌊(n : ℝ) * ε / (c * d) - max a b / c⌋ + 1)

lemma truncIdx_def (a b c d ε : ℝ) (n : ℕ) :
    truncIdx a b c d ε n = Int.toNat ⌊(n : ℝ) * ε / (c * d) - max a b / c⌋ := by
  rw [truncIdx]

lemma termCount_def (a b c d ε : ℝ) (n : ℕ) :
    termCount a b c d ε n = Int.toNat (⌊(n : ℝ) * ε / (c * d) - max a b / c⌋ + 1) := by
  rw [termCount]

lemma truncIdx_d_one (a b c ε : ℝ) (n : ℕ) :
    truncIdx a b c 1 ε n = Int.toNat ⌊(n : ℝ) * ε / c - max a b / c⌋ := by
  simp [truncIdx_def]

lemma termCount_d_one (a b c ε : ℝ) (n : ℕ) :
    termCount a b c 1 ε n = Int.toNat (⌊(n : ℝ) * ε / c - max a b / c⌋ + 1) := by
  simp [termCount_def]

lemma truncIdx_symm (a b c d ε : ℝ) (n : ℕ) :
    truncIdx b a c d ε n = truncIdx a b c d ε n := by
  simp [truncIdx_def, max_comm]

lemma termCount_symm (a b c d ε : ℝ) (n : ℕ) :
    termCount b a c d ε n = termCount a b c d ε n := by
  simp [termCount_def, max_comm]

lemma truncIdx_mul_d_one (a b c d ε : ℝ) (hd : 0 < d) (n : ℕ) :
    truncIdx (a * d) (b * d) (c * d) 1 ε n = truncIdx a b c d ε n := by
  rw [truncIdx_d_one, truncIdx_def, ← max_mul_of_nonneg _ _ hd.le, mul_div_mul_right _ _ hd.ne']

lemma termCount_mul_d_one (a b c d ε : ℝ) (hd : 0 < d) (n : ℕ) :
    termCount (a * d) (b * d) (c * d) 1 ε n = termCount a b c d ε n := by
  rw [termCount_d_one, termCount_def, ← max_mul_of_nonneg _ _ hd.le, mul_div_mul_right _ _ hd.ne']

lemma cast_truncIdx_eq_floor {a b c d ε : ℝ} {n : ℕ}
    (h : max a b / c ≤ (n : ℝ) * ε / (c * d)) :
    (truncIdx a b c d ε n : ℤ) = ⌊(n : ℝ) * ε / (c * d) - max a b / c⌋ := by
  rw [truncIdx_def]
  exact Int.toNat_of_nonneg (Int.floor_nonneg.mpr (sub_nonneg.mpr h))

lemma truncIdx_cast_eq {a b c d ε : ℝ} {n : ℕ}
    (h : max a b / c ≤ (n : ℝ) * ε / (c * d)) :
    (truncIdx a b c d ε n : ℝ) = (⌊(n : ℝ) * ε / (c * d) - max a b / c⌋ : ℝ) := by
  exact_mod_cast cast_truncIdx_eq_floor h

lemma termCount_eq_truncIdx_add_one {a b c d ε : ℝ} {n : ℕ}
    (h : max a b / c ≤ (n : ℝ) * ε / (c * d)) :
    termCount a b c d ε n = truncIdx a b c d ε n + 1 := by
  have hz : 0 ≤ ⌊(n : ℝ) * ε / (c * d) - max a b / c⌋ := Int.floor_nonneg.mpr (sub_nonneg.mpr h)
  rw [termCount_def, truncIdx_def]; omega

lemma le_of_termCount_pos {a b c d ε : ℝ} {n : ℕ} (hpos : 0 < termCount a b c d ε n) :
    max a b / c ≤ (n : ℝ) * ε / (c * d) := by
  rw [termCount_def] at hpos
  have hz : 0 ≤ ⌊(n : ℝ) * ε / (c * d) - max a b / c⌋ := by omega
  exact sub_nonneg.mp (Int.floor_nonneg.mp hz)

lemma termCount_eq_truncIdx_add_one_of_pos {a b c d ε : ℝ} {n : ℕ}
    (hpos : 0 < termCount a b c d ε n) :
    termCount a b c d ε n = truncIdx a b c d ε n + 1 :=
  termCount_eq_truncIdx_add_one (le_of_termCount_pos hpos)

lemma truncIdx_le_sub {a b c d ε : ℝ} {n : ℕ}
    (h : max a b / c ≤ (n : ℝ) * ε / (c * d)) :
    (truncIdx a b c d ε n : ℝ) ≤ (n : ℝ) * ε / (c * d) - max a b / c := by
  rw [truncIdx_cast_eq h]; exact Int.floor_le _

lemma sub_one_lt_truncIdx (a b c d ε : ℝ) (n : ℕ) :
    (n : ℝ) * ε / (c * d) - max a b / c - 1 < (truncIdx a b c d ε n : ℝ) := by
  have h1 := Int.sub_one_lt_floor ((n : ℝ) * ε / (c * d) - max a b / c)
  have h2 : (⌊(n : ℝ) * ε / (c * d) - max a b / c⌋ : ℝ) ≤ (truncIdx a b c d ε n : ℝ) := by
    rw [truncIdx_def]; exact_mod_cast Int.self_le_toNat _
  exact h1.trans_le h2

lemma sub_lt_termCount (a b c d ε : ℝ) (n : ℕ) :
    (n : ℝ) * ε / (c * d) - max a b / c < (termCount a b c d ε n : ℝ) := by
  have h1 : (n : ℝ) * ε / (c * d) - max a b / c <
      ((⌊(n : ℝ) * ε / (c * d) - max a b / c⌋ + 1 : ℤ) : ℝ) := by
    push_cast; exact Int.lt_floor_add_one _
  have h2 : ((⌊(n : ℝ) * ε / (c * d) - max a b / c⌋ + 1 : ℤ) : ℝ) ≤
      (termCount a b c d ε n : ℝ) := by
    rw [termCount_def]; exact_mod_cast Int.self_le_toNat _
  exact h1.trans_le h2

lemma termCount_le_sub_add_one {a b c d ε : ℝ} {n : ℕ}
    (h : max a b / c ≤ (n : ℝ) * ε / (c * d)) :
    (termCount a b c d ε n : ℝ) ≤ (n : ℝ) * ε / (c * d) - max a b / c + 1 := by
  rw [termCount_eq_truncIdx_add_one h]; push_cast; linarith [truncIdx_le_sub h]

lemma lt_termCount_iff {a b c d ε : ℝ} (hc : 0 < c) (hd : 0 < d) {n : ℕ} (hn : n ≠ 0)
    (j : ℕ) :
    j < termCount a b c d ε n ↔
      (c * (j : ℝ) + a) * d / n ≤ ε ∧ (c * (j : ℝ) + b) * d / n ≤ ε := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have h_toNat : j < Int.toNat (⌊(n : ℝ) * ε / (c * d) - max a b / c⌋ + 1) ↔
      (j : ℤ) < ⌊(n : ℝ) * ε / (c * d) - max a b / c⌋ + 1 := by omega
  rw [termCount_def, h_toNat, Int.lt_add_one_iff, Int.le_floor, Int.cast_natCast,
    le_sub_iff_add_le]
  have h_equiv : (j : ℝ) + max a b / c ≤ (n : ℝ) * ε / (c * d) ↔
      (c * (j : ℝ) + max a b) * d / n ≤ ε := by
    calc (j : ℝ) + max a b / c ≤ (n : ℝ) * ε / (c * d)
        ↔ c * ((j : ℝ) + max a b / c) ≤ c * ((n : ℝ) * ε / (c * d)) :=
          (mul_le_mul_iff_right₀ hc).symm
      _ ↔ c * (j : ℝ) + max a b ≤ (n : ℝ) * ε / d := by
          have h1 : c * ((j : ℝ) + max a b / c) = c * (j : ℝ) + max a b := by field_simp [hc.ne']
          have h2 : c * ((n : ℝ) * ε / (c * d)) = (n : ℝ) * ε / d := by field_simp [hc.ne']
          rw [h1, h2]
      _ ↔ (c * (j : ℝ) + max a b) * d ≤ (n : ℝ) * ε := le_div_iff₀ hd
      _ ↔ (c * (j : ℝ) + max a b) * d / n ≤ ε := by rw [div_le_iff₀ hn_pos, mul_comm ε (n : ℝ)]
  rw [h_equiv, ← max_add_add_left (c * (j : ℝ)) a b]
  constructor
  · intro hle
    exact ⟨(by gcongr; exact le_max_left _ _ : _ ≤ _).trans hle,
      (by gcongr; exact le_max_right _ _ : _ ≤ _).trans hle⟩
  · rintro ⟨ha, hb⟩
    rw [div_le_iff₀ hn_pos, ← le_div_iff₀ hd] at ha hb ⊢
    exact max_le ha hb

lemma mem_range_termCount_iff {a b c d ε : ℝ} (hc : 0 < c) (hd : 0 < d) {n : ℕ} (hn : n ≠ 0)
    (j : ℕ) :
    j ∈ Finset.range (termCount a b c d ε n) ↔
      (c * (j : ℝ) + a) * d / n ≤ ε ∧ (c * (j : ℝ) + b) * d / n ≤ ε := by
  rw [Finset.mem_range, lt_termCount_iff hc hd hn]

lemma mem_range_termCount_le {a b c d ε : ℝ} (hc : 0 < c) (hd : 0 < d) {n : ℕ} (hn : n ≠ 0)
    {j : ℕ} (hj : j ∈ Finset.range (termCount a b c d ε n)) :
    (c * (j : ℝ) + a) * d / n ≤ ε ∧ (c * (j : ℝ) + b) * d / n ≤ ε :=
  (mem_range_termCount_iff hc hd hn j).mp hj

lemma le_truncIdx_iff {a b c d ε : ℝ} (hc : 0 < c) (hd : 0 < d) {n : ℕ} (hn : n ≠ 0)
    (h : max a b / c ≤ (n : ℝ) * ε / (c * d)) (j : ℕ) :
    j ≤ truncIdx a b c d ε n ↔
      (c * (j : ℝ) + a) * d / n ≤ ε ∧ (c * (j : ℝ) + b) * d / n ≤ ε := by
  rw [← Nat.lt_succ_iff, Nat.succ_eq_add_one, ← termCount_eq_truncIdx_add_one h]
  exact lt_termCount_iff hc hd hn j

lemma truncIdx_left_mul_div_le {a b c d ε : ℝ} (hc : 0 < c) (hd : 0 < d)
    {n : ℕ} (hn : n ≠ 0) (h : max a b / c ≤ (n : ℝ) * ε / (c * d)) :
    (c * (truncIdx a b c d ε n : ℝ) + a) * d / n ≤ ε :=
  ((le_truncIdx_iff hc hd hn h (truncIdx a b c d ε n)).mp le_rfl).1

lemma truncIdx_right_mul_div_le {a b c d ε : ℝ} (hc : 0 < c) (hd : 0 < d)
    {n : ℕ} (hn : n ≠ 0) (h : max a b / c ≤ (n : ℝ) * ε / (c * d)) :
    (c * (truncIdx a b c d ε n : ℝ) + b) * d / n ≤ ε :=
  ((le_truncIdx_iff hc hd hn h (truncIdx a b c d ε n)).mp le_rfl).2

lemma tendsto_truncIdx_atTop (a b : ℝ) {c d ε : ℝ} (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (truncIdx a b c d ε n : ℝ)) atTop atTop := by
  have hslope : 0 < ε / (c * d) := div_pos hε (mul_pos hc hd)
  rw [tendsto_atTop]
  intro B
  obtain ⟨N, hN⟩ := exists_nat_gt ((B + max a b / c + 1) / (ε / (c * d)))
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hmul := (div_lt_iff₀ hslope).mp (lt_of_lt_of_le hN hNn)
  linarith [sub_one_lt_truncIdx a b c d ε n, show (n : ℝ) * (ε / (c * d)) =
    (n : ℝ) * ε / (c * d) by ring]

lemma eventually_truncIdx_pos (a b : ℝ) {c d ε : ℝ} (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < truncIdx a b c d ε n := by
  filter_upwards [(tendsto_truncIdx_atTop a b hc hd hε).eventually_gt_atTop 0] with n hn
  exact Nat.cast_pos.mp hn

lemma eventually_linear_le_truncIdx (a b : ℝ) {c d ε : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * ε / (2 * (c * d)) ≤ (truncIdx a b c d ε n : ℝ) := by
  have hslope : 0 < ε / (2 * (c * d)) := div_pos hε (mul_pos two_pos (mul_pos hc hd))
  have hbig : ∀ᶠ n : ℕ in atTop, max a b / c + 1 ≤ (n : ℝ) * (ε / (2 * (c * d))) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hslope).eventually_ge_atTop _
  filter_upwards [hbig] with n hn
  have hhalf : (n : ℝ) * ε / (c * d) - (n : ℝ) * ε / (2 * (c * d)) =
      (n : ℝ) * (ε / (2 * (c * d))) := by ring
  linarith [sub_one_lt_truncIdx a b c d ε n, hhalf]

lemma eventually_termCount_eq_truncIdx_add_one (a b : ℝ) {c d ε : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, termCount a b c d ε n = truncIdx a b c d ε n + 1 := by
  have hslope : 0 < ε / (c * d) := div_pos hε (mul_pos hc hd)
  have hbig : ∀ᶠ n : ℕ in atTop, max a b / c ≤ (n : ℝ) * (ε / (c * d)) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hslope).eventually_ge_atTop _
  filter_upwards [hbig] with n hn
  exact termCount_eq_truncIdx_add_one (by simpa [mul_div_assoc] using hn)

lemma tendsto_termCount_atTop (a b : ℝ) {c d ε : ℝ} (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (termCount a b c d ε n : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_truncIdx_atTop a b hc hd hε)
  rw [truncIdx_def, termCount_def]
  exact_mod_cast (by omega : (⌊(n : ℝ) * ε / (c * d) - max a b / c⌋ : ℤ).toNat ≤
    (⌊(n : ℝ) * ε / (c * d) - max a b / c⌋ + 1 : ℤ).toNat)

lemma eventually_termCount_pos (a b : ℝ) {c d ε : ℝ} (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < termCount a b c d ε n := by
  filter_upwards [(tendsto_termCount_atTop a b hc hd hε).eventually_gt_atTop 0] with n hn
  exact Nat.cast_pos.mp hn

lemma eventually_linear_le_termCount (a b : ℝ) {c d ε : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * ε / (2 * (c * d)) ≤ (termCount a b c d ε n : ℝ) := by
  filter_upwards [eventually_linear_le_truncIdx a b hc hd hε,
    eventually_termCount_eq_truncIdx_add_one a b hc hd hε] with n hlin heq
  rw [heq]; push_cast; linarith

/-- The finite product `D_n(a, b, c, d, ε; h) = ∏_{j < termCount} h((cj+a)d/n) / h((cj+b)d/n)`. -/
noncomputable def prodD (a b c d ε : ℝ) (h : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range (termCount a b c d ε n),
    h ((c * (j : ℝ) + a) * d / (n : ℝ)) / h ((c * (j : ℝ) + b) * d / (n : ℝ))

/-- The rational comparison product `K_n(a, b, c, d, ε) = ∏_{j < termCount} (cj+a) / (cj+b)`. -/
noncomputable def prodK (a b c d ε : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range (termCount a b c d ε n),
    (c * (j : ℝ) + a) / (c * (j : ℝ) + b)

/-- The ratio `E_n(a, b, c, d, ε; h) = D_n(a, b, c, d, ε; h) / K_n(a, b, c, d, ε)`. -/
noncomputable def prodE (a b c d ε : ℝ) (h : ℝ → ℝ) (n : ℕ) : ℝ :=
  prodD a b c d ε h n / prodK a b c d ε n

/-- The normalized quotient function `H(x) = dslope h 0 x` (`h x / x` for `x ≠ 0` when `h 0 = 0`,
and `deriv h 0` at `x = 0`). -/
noncomputable def quotRatio (h : ℝ → ℝ) : ℝ → ℝ := dslope h 0

lemma prodD_def (a b c d ε : ℝ) (h : ℝ → ℝ) (n : ℕ) :
    prodD a b c d ε h n =
      ∏ j ∈ Finset.range (termCount a b c d ε n),
        h ((c * (j : ℝ) + a) * d / (n : ℝ)) / h ((c * (j : ℝ) + b) * d / (n : ℝ)) := by
  rw [prodD]

lemma prodK_def (a b c d ε : ℝ) (n : ℕ) :
    prodK a b c d ε n =
      ∏ j ∈ Finset.range (termCount a b c d ε n), (c * (j : ℝ) + a) / (c * (j : ℝ) + b) := by
  rw [prodK]

lemma prodE_def (a b c d ε : ℝ) (h : ℝ → ℝ) (n : ℕ) :
    prodE a b c d ε h n = prodD a b c d ε h n / prodK a b c d ε n := by
  rw [prodE]

lemma quotRatio_def (h : ℝ → ℝ) : quotRatio h = dslope h 0 := by rw [quotRatio]

lemma prodD_eq_range_truncIdx {a b c d ε : ℝ} {n : ℕ}
    (hmax : max a b / c ≤ (n : ℝ) * ε / (c * d)) (h : ℝ → ℝ) :
    prodD a b c d ε h n =
      ∏ j ∈ Finset.range (truncIdx a b c d ε n + 1),
        h ((c * (j : ℝ) + a) * d / (n : ℝ)) / h ((c * (j : ℝ) + b) * d / (n : ℝ)) := by
  rw [prodD_def, termCount_eq_truncIdx_add_one hmax]

lemma prodK_eq_range_truncIdx {a b c d ε : ℝ} {n : ℕ}
    (hmax : max a b / c ≤ (n : ℝ) * ε / (c * d)) :
    prodK a b c d ε n =
      ∏ j ∈ Finset.range (truncIdx a b c d ε n + 1), (c * (j : ℝ) + a) / (c * (j : ℝ) + b) := by
  rw [prodK_def, termCount_eq_truncIdx_add_one hmax]

@[simp]
lemma quotRatio_zero (h : ℝ → ℝ) : quotRatio h 0 = deriv h 0 := by
  rw [quotRatio_def, dslope_same]

lemma quotRatio_apply_ne (h : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    quotRatio h x = (h x - h 0) / x := by
  rw [quotRatio_def, dslope_of_ne h hx, slope_def_field, sub_zero]

lemma quotRatio_apply_of_zero {h : ℝ → ℝ} (h0 : h 0 = 0) {x : ℝ} (hx : x ≠ 0) :
    quotRatio h x = h x / x := by
  rw [quotRatio_apply_ne h hx, h0, sub_zero]

@[fun_prop]
lemma AnalyticAt.quotRatio {h : ℝ → ℝ} {z : ℝ} (hh : AnalyticAt ℝ h z) :
    AnalyticAt ℝ (quotRatio h) z := by
  rw [quotRatio_def]; exact hh.dslope 0

/-- Evaluating `prodD` at the identity function `id` reproduces the rational product `prodK`
whenever `d ≠ 0` and `n ≠ 0`. -/
lemma prodK_eq_prodD_id (a b c : ℝ) {d ε : ℝ} (hd : d ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    prodK a b c d ε n = prodD a b c d ε id n := by
  rw [prodK_def, prodD_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hr : d / (n : ℝ) ≠ 0 := div_ne_zero hd (Nat.cast_ne_zero.mpr hn)
  simp only [id_eq]; field_simp [hr]

lemma prodD_swap (a b c d ε : ℝ) (h : ℝ → ℝ) (n : ℕ) :
    prodD a b c d ε h n = (prodD b a c d ε h n)⁻¹ := by
  rw [prodD_def, prodD_def, termCount_symm, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ (inv_div _ _).symm

lemma prodK_swap (a b c d ε : ℝ) (n : ℕ) :
    prodK a b c d ε n = (prodK b a c d ε n)⁻¹ := by
  rw [prodK_def, prodK_def, termCount_symm, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ (inv_div _ _).symm

lemma prodE_swap (a b c d ε : ℝ) (h : ℝ → ℝ) (n : ℕ) :
    prodE a b c d ε h n = (prodE b a c d ε h n)⁻¹ := by
  rw [prodE_def, prodE_def, prodD_swap, prodK_swap, inv_div, div_eq_mul_inv, inv_inv, mul_comm,
    ← div_eq_mul_inv]

lemma prodE_eq_prodD_dslope {a b c d ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hd : d ≠ 0) {h : ℝ → ℝ} (hh0 : h 0 = 0) {n : ℕ} (hn : n ≠ 0) :
    prodE a b c d ε h n = prodD a b c d ε (dslope h 0) n := by
  rw [prodE_def, prodD_def, prodK_def, prodD_def, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hca : c * (j : ℝ) + a ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg hc (Nat.cast_nonneg j)) ha).ne'
  have hcb : c * (j : ℝ) + b ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg hc (Nat.cast_nonneg j)) hb).ne'
  have hr : d / (n : ℝ) ≠ 0 := div_ne_zero hd (Nat.cast_ne_zero.mpr hn)
  have hxa : (c * (j : ℝ) + a) * d / (n : ℝ) ≠ 0 := by rw [mul_div_assoc]; exact mul_ne_zero hca hr
  have hxb : (c * (j : ℝ) + b) * d / (n : ℝ) ≠ 0 := by rw [mul_div_assoc]; exact mul_ne_zero hcb hr
  rw [dslope_of_ne h hxa, dslope_of_ne h hxb, slope_def_field, slope_def_field,
    sub_zero, sub_zero, hh0, sub_zero, sub_zero]
  set x := (c * (j : ℝ) + a) * d / (n : ℝ)
  set y := (c * (j : ℝ) + b) * d / (n : ℝ)
  have hxy_eq : (c * (j : ℝ) + a) / (c * (j : ℝ) + b) = x / y := by
    dsimp only [x, y]; field_simp [hr]
  rw [hxy_eq]
  field_simp [hxa, hxb]

lemma prodE_eq_prodD_quotRatio {a b c d ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hd : d ≠ 0) {h : ℝ → ℝ} (hh0 : h 0 = 0) {n : ℕ} (hn : n ≠ 0) :
    prodE a b c d ε h n = prodD a b c d ε (quotRatio h) n := by
  rw [quotRatio_def]; exact prodE_eq_prodD_dslope ha hb hc hd hh0 hn

lemma prodD_mul_d_one (a b c : ℝ) {d : ℝ} (hd : 0 < d) (ε : ℝ) (h : ℝ → ℝ) (n : ℕ) :
    prodD (a * d) (b * d) (c * d) 1 ε h n = prodD a b c d ε h n := by
  rw [prodD_def, prodD_def, termCount_mul_d_one a b c d ε hd]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h1 : ((c * d) * (j : ℝ) + a * d) * 1 / (n : ℝ) = (c * (j : ℝ) + a) * d / (n : ℝ) := by ring
  have h2 : ((c * d) * (j : ℝ) + b * d) * 1 / (n : ℝ) = (c * (j : ℝ) + b) * d / (n : ℝ) := by ring
  rw [h1, h2]

lemma prodK_mul_d_one (a b c : ℝ) {d : ℝ} (hd : 0 < d) (ε : ℝ) (n : ℕ) :
    prodK (a * d) (b * d) (c * d) 1 ε n = prodK a b c d ε n := by
  rw [prodK_def, prodK_def, termCount_mul_d_one a b c d ε hd]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h1 : (c * d) * (j : ℝ) + a * d = (c * (j : ℝ) + a) * d := by ring
  have h2 : (c * d) * (j : ℝ) + b * d = (c * (j : ℝ) + b) * d := by ring
  rw [h1, h2, mul_div_mul_right _ _ hd.ne']

lemma prodE_mul_d_one (a b c : ℝ) {d : ℝ} (hd : 0 < d) (ε : ℝ) (h : ℝ → ℝ) (n : ℕ) :
    prodE (a * d) (b * d) (c * d) 1 ε h n = prodE a b c d ε h n := by
  rw [prodE_def, prodE_def, prodD_mul_d_one a b c hd, prodK_mul_d_one a b c hd]

/-! ### Correspondence between S-functions and C-functions -/

lemma dslope_id_mul {H : ℝ → ℝ} (hH : DifferentiableAt ℝ H 0) :
    dslope (fun x : ℝ ↦ x * H x) 0 = H := by
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [dslope_same]
    have hd : HasDerivAt (fun y : ℝ ↦ y * H y) (1 * H 0 + 0 * deriv H 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).fun_mul hH.hasDerivAt
    simpa using hd.deriv
  · rw [dslope_of_ne _ hx, slope_def_field]
    simp only [sub_zero, zero_mul]
    exact mul_div_cancel_left₀ (H x) hx

lemma quotRatio_id_mul {H : ℝ → ℝ} (hH : DifferentiableAt ℝ H 0) :
    quotRatio (fun x : ℝ ↦ x * H x) = H := by
  rw [quotRatio_def]; exact dslope_id_mul hH

lemma eventuallyConst_dslope_iff_eventuallyEq_linear {h : ℝ → ℝ} (hs : IsSFunction h) :
    EventuallyConst (dslope h 0) (𝓝 0) ↔ ∃ α > 0, h =ᶠ[𝓝 0] fun x ↦ α * x := by
  constructor
  · intro hconst
    obtain ⟨α, hα⟩ := hconst.eventuallyEq_const
    have h0 : dslope h 0 0 = α := hα.eq_of_nhds
    rw [dslope_same] at h0
    refine ⟨α, h0 ▸ hs.deriv_zero_pos, ?_⟩
    filter_upwards [hα] with x hx
    have hmul := sub_smul_dslope h 0 x
    rw [sub_zero, hs.apply_zero, sub_zero, smul_eq_mul, hx] at hmul
    exact hmul.symm.trans (mul_comm x α)
  · rintro ⟨α, _, heq⟩
    have hd : dslope h 0 =ᶠ[𝓝 0] dslope (fun x : ℝ ↦ α * x) 0 := heq.dslope
    have hconst : dslope (fun x : ℝ ↦ α * x) 0 = fun _ ↦ α := by
      ext x
      rcases eq_or_ne x 0 with rfl | hx
      · simp [dslope_same]
      · rw [dslope_of_ne _ hx, slope_def_field]; field_simp [hx]
    rw [hd.eventuallyConst_iff, hconst]
    exact EventuallyConst.const α

/-- The difference quotient `dslope h 0` of a nonlinear S-function is a C-function. -/
lemma IsSFunction.isCFunction_dslope {h : ℝ → ℝ} (hs : IsSFunction h)
    (hnl : ¬ EventuallyConst (dslope h 0) (𝓝 0)) : IsCFunction (dslope h 0) := by
  rcases (prop1_sFunction_iff_repaired hs.analyticAt).mp hs with hlin | hpow
  · exact absurd ((eventuallyConst_dslope_iff_eventuallyEq_linear hs).mpr hlin) hnl
  · obtain ⟨α, hα, lam, hlam, k, hk, hO⟩ := hpow
    have hk_pred : 2 ≤ k - 1 := by omega
    have hk_add : (k - 1) + 1 = k := by omega
    have hHa : AnalyticAt ℝ (dslope h 0) 0 := hs.analyticAt.dslope 0
    obtain ⟨C, _, hC⟩ := Asymptotics.isBigO_iff'.mp hO
    have hO_H : (fun x ↦ dslope h 0 x - α * (1 - lam * x ^ (k - 1))) =O[𝓝 0]
        fun x ↦ x ^ ((k - 1) + 1) := by
      refine Asymptotics.IsBigO.of_bound C ?_
      filter_upwards [hC] with x hx
      rw [hk_add]
      rcases eq_or_ne x 0 with rfl | hx0
      · have h0_ne : k - 1 ≠ 0 := by omega
        have hderiv : deriv h 0 = α := by
          have hp_an : AnalyticAt ℝ (fun y : ℝ ↦ α * (y - lam * y ^ k)) 0 := by fun_prop
          have hord : ((k + 1 : ℕ) : ℕ∞) ≤
              analyticOrderAt (fun y ↦ h y - α * (y - lam * y ^ k)) 0 :=
            (analytic_isBigO_pow_iff (hs.analyticAt.sub hp_an)).mp hO
          have h1 := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
            (hs.analyticAt.sub hp_an)).mp hord 1 (by omega)
          have hp_diff : DifferentiableAt ℝ (fun y : ℝ ↦ α * (y - lam * y ^ k)) 0 := by fun_prop
          have h1' : deriv (fun y ↦ h y - α * (y - lam * y ^ k)) 0 = 0 := by
            rw [← iteratedDeriv_one]
            exact h1
          rw [deriv_fun_sub hs.analyticAt.differentiableAt hp_diff, deriv_sPoly] at h1'
          have hpow0 : (0 : ℝ) ^ (k - 1) = 0 := zero_pow h0_ne
          linarith [show α * (1 - (k : ℝ) * lam * (0 : ℝ) ^ (k - 1)) = α by rw [hpow0]; ring]
        simp [dslope_same, hderiv, zero_pow h0_ne, zero_pow (by omega : k ≠ 0)]
      · have heq_div : dslope h 0 x - α * (1 - lam * x ^ (k - 1)) =
            (h x - α * (x - lam * x ^ k)) / x := by
          rw [dslope_of_ne h hx0, slope_def_field, sub_zero, hs.apply_zero, sub_zero]
          have hpow_k : x ^ k = x * x ^ (k - 1) := by conv_lhs => rw [← hk_add, pow_succ']
          rw [hpow_k]; field_simp [hx0]
        rw [heq_div, Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.mpr hx0)]
        simpa [Real.norm_eq_abs, abs_pow, pow_succ, ← mul_assoc] using hx
    exact isCFunction_of_bigO hHa hα hlam hk_pred hO_H

/-- The quotient ratio `quotRatio h` of a nonlinear S-function is a C-function. -/
lemma IsSFunction.isCFunction_quotRatio {h : ℝ → ℝ} (hs : IsSFunction h)
    (hnl : ¬ EventuallyConst (quotRatio h) (𝓝 0)) : IsCFunction (quotRatio h) := by
  rw [quotRatio_def] at hnl ⊢; exact hs.isCFunction_dslope hnl

/-- Dichotomy for S-functions: either `h x = α * x` near `0` with `α > 0`, or `quotRatio h`
is a C-function. -/
lemma IsSFunction.quotRatio_cases {h : ℝ → ℝ} (hs : IsSFunction h) :
    (∃ α > 0, h =ᶠ[𝓝 0] fun x ↦ α * x) ∨ IsCFunction (quotRatio h) := by
  by_cases hconst : EventuallyConst (quotRatio h) (𝓝 0)
  · left; rw [quotRatio_def] at hconst
    exact (eventuallyConst_dslope_iff_eventuallyEq_linear hs).mp hconst
  · right; exact hs.isCFunction_quotRatio hconst

/-- Multiplying any C-function `H` by `x` yields an S-function `x ↦ x * H x`. -/
lemma IsCFunction.isSFunction_id_mul {H : ℝ → ℝ} (hc : IsCFunction H) :
    IsSFunction (fun x : ℝ ↦ x * H x) := by
  obtain ⟨α, hα, lam, hlam, k, hk, hO⟩ :=
    (prop2_cFunction_iff hc.analyticAt hc.not_eventuallyConst).mp hc
  have hha : AnalyticAt ℝ (fun x : ℝ ↦ x * H x) 0 := analyticAt_id.mul hc.analyticAt
  have hO' : (fun x ↦ x * H x - α * (x - lam * x ^ (k + 1))) =O[𝓝 0]
      fun x ↦ x ^ ((k + 1) + 1) := by
    have hmul := (Asymptotics.isBigO_refl (fun x : ℝ ↦ x) (𝓝 0)).mul hO
    refine hmul.congr' (.of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · dsimp only; rw [pow_succ']; ring
    · dsimp only; ring
  exact isSFunction_of_bigO hha hα hlam (by omega) hO'

lemma IsCFunction.not_eventuallyConst_dslope_id_mul {H : ℝ → ℝ} (hc : IsCFunction H) :
    ¬ EventuallyConst (dslope (fun x : ℝ ↦ x * H x) 0) (𝓝 0) := by
  rw [dslope_id_mul hc.analyticAt.differentiableAt]; exact hc.not_eventuallyConst

lemma IsSFunction.of_isCFunction_dslope {h : ℝ → ℝ} (hh0 : h 0 = 0)
    (hc : IsCFunction (dslope h 0)) : IsSFunction h := by
  have heq : h = fun x ↦ x * dslope h 0 x := by
    ext x
    have hm := sub_smul_dslope h 0 x
    rw [sub_zero, hh0, sub_zero, smul_eq_mul] at hm
    exact hm.symm
  rw [heq]; exact hc.isSFunction_id_mul

lemma isSFunction_iff_linear_or_isCFunction_dslope {h : ℝ → ℝ} (hh0 : h 0 = 0) :
    IsSFunction h ↔ (∃ α > 0, h =ᶠ[𝓝 0] fun x ↦ α * x) ∨ IsCFunction (dslope h 0) := by
  refine ⟨fun hs ↦ by simpa [quotRatio_def] using hs.quotRatio_cases, ?_⟩
  rintro (⟨α, hα, heq⟩ | hc)
  · exact (IsSFunction.congr heq).mpr (isSFunction_linear hα)
  · exact IsSFunction.of_isCFunction_dslope hh0 hc

/-! ### Semiring, semimodule, and derivative closure -/

/-- The class of C-functions is closed under pointwise addition. -/
lemma IsCFunction.add {H₁ H₂ : ℝ → ℝ} (h₁ : IsCFunction H₁) (h₂ : IsCFunction H₂) :
    IsCFunction (H₁ + H₂) := by
  obtain ⟨α₁, hα₁, lam₁, hlam₁, k₁, hk₁, hO₁⟩ :=
    (prop2_cFunction_iff h₁.analyticAt h₁.not_eventuallyConst).mp h₁
  obtain ⟨α₂, hα₂, lam₂, hlam₂, k₂, hk₂, hO₂⟩ :=
    (prop2_cFunction_iff h₂.analyticAt h₂.not_eventuallyConst).mp h₂
  have ha : AnalyticAt ℝ (H₁ + H₂) 0 := h₁.analyticAt.add h₂.analyticAt
  have hα_ne : α₁ + α₂ ≠ 0 := (add_pos hα₁ hα₂).ne'
  rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · have hsum := (hO₁.add (hO₂.trans (isBigO_pow_pow_of_le (by omega)))).add
      ((isBigO_pow_pow_of_le (by omega) :
        (fun x : ℝ ↦ x ^ k₂) =O[𝓝 0] fun x ↦ x ^ (k₁ + 1)).const_mul_left (-(α₂ * lam₂)))
    have hsum' : (fun x ↦ (H₁ + H₂) x - (α₁ + α₂) * (1 - (α₁ * lam₁ / (α₁ + α₂)) * x ^ k₁))
        =O[𝓝 0] fun x ↦ x ^ (k₁ + 1) :=
      hsum.congr' (.of_forall fun x ↦ by simp only [Pi.add_apply]; field_simp [hα_ne]; ring)
        EventuallyEq.rfl
    exact isCFunction_of_bigO ha (add_pos hα₁ hα₂)
      (div_pos (mul_pos hα₁ hlam₁) (add_pos hα₁ hα₂)) hk₁ hsum'
  · subst heq
    have hsum := hO₁.add hO₂
    have hsum' : (fun x ↦ (H₁ + H₂) x -
        (α₁ + α₂) * (1 - ((α₁ * lam₁ + α₂ * lam₂) / (α₁ + α₂)) * x ^ k₁))
        =O[𝓝 0] fun x ↦ x ^ (k₁ + 1) :=
      hsum.congr' (.of_forall fun x ↦ by simp only [Pi.add_apply]; field_simp [hα_ne]; ring)
        EventuallyEq.rfl
    exact isCFunction_of_bigO ha (add_pos hα₁ hα₂)
      (div_pos (add_pos (mul_pos hα₁ hlam₁) (mul_pos hα₂ hlam₂)) (add_pos hα₁ hα₂)) hk₁ hsum'
  · have hsum := ((hO₁.trans (isBigO_pow_pow_of_le (by omega))).add hO₂).add
      ((isBigO_pow_pow_of_le (by omega) :
        (fun x : ℝ ↦ x ^ k₁) =O[𝓝 0] fun x ↦ x ^ (k₂ + 1)).const_mul_left (-(α₁ * lam₁)))
    have hsum' : (fun x ↦ (H₁ + H₂) x - (α₁ + α₂) * (1 - (α₂ * lam₂ / (α₁ + α₂)) * x ^ k₂))
        =O[𝓝 0] fun x ↦ x ^ (k₂ + 1) :=
      hsum.congr' (.of_forall fun x ↦ by simp only [Pi.add_apply]; field_simp [hα_ne]; ring)
        EventuallyEq.rfl
    exact isCFunction_of_bigO ha (add_pos hα₁ hα₂)
      (div_pos (mul_pos hα₂ hlam₂) (add_pos hα₁ hα₂)) hk₂ hsum'

/-- The class of C-functions is closed under pointwise multiplication. -/
lemma IsCFunction.mul {H₁ H₂ : ℝ → ℝ} (h₁ : IsCFunction H₁) (h₂ : IsCFunction H₂) :
    IsCFunction (H₁ * H₂) := by
  obtain ⟨α₁, hα₁, lam₁, hlam₁, k₁, hk₁, hO₁⟩ :=
    (prop2_cFunction_iff h₁.analyticAt h₁.not_eventuallyConst).mp h₁
  obtain ⟨α₂, hα₂, lam₂, hlam₂, k₂, hk₂, hO₂⟩ :=
    (prop2_cFunction_iff h₂.analyticAt h₂.not_eventuallyConst).mp h₂
  have ha : AnalyticAt ℝ (H₁ * H₂) 0 := h₁.analyticAt.mul h₂.analyticAt
  set R₁ : ℝ → ℝ := fun x ↦ H₁ x - α₁ * (1 - lam₁ * x ^ k₁)
  set R₂ : ℝ → ℝ := fun x ↦ H₂ x - α₂ * (1 - lam₂ * x ^ k₂)
  set p₁ : ℝ → ℝ := fun x ↦ α₁ * (1 - lam₁ * x ^ k₁)
  have hp₁_R₂ : (fun x ↦ p₁ x * R₂ x) =O[𝓝 0] fun x ↦ x ^ (k₂ + 1) := by
    simpa using (isBigO_one_of_continuousAt (by fun_prop : ContinuousAt p₁ 0)).mul hO₂
  have hR₁_H₂ : (fun x ↦ R₁ x * H₂ x) =O[𝓝 0] fun x ↦ x ^ (k₁ + 1) := by
    simpa using hO₁.mul (isBigO_one_of_continuousAt h₂.analyticAt.continuousAt)
  rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · have hsum := ((hR₁_H₂.add (hp₁_R₂.trans (isBigO_pow_pow_of_le (by omega)))).add
      ((isBigO_pow_pow_of_le (by omega) :
        (fun x : ℝ ↦ x ^ (k₁ + k₂)) =O[𝓝 0] fun x ↦ x ^ (k₁ + 1)).const_mul_left
          (α₁ * α₂ * lam₁ * lam₂))).add
      ((isBigO_pow_pow_of_le (by omega) :
        (fun x : ℝ ↦ x ^ k₂) =O[𝓝 0] fun x ↦ x ^ (k₁ + 1)).const_mul_left (-(α₁ * α₂ * lam₂)))
    exact isCFunction_of_bigO ha (mul_pos hα₁ hα₂) hlam₁ hk₁ <| hsum.congr'
      (.of_forall fun x ↦ by simp only [Pi.mul_apply, R₁, R₂, p₁, pow_add]; ring) EventuallyEq.rfl
  · subst heq
    have hsum := (hR₁_H₂.add hp₁_R₂).add
      ((isBigO_pow_pow_of_le (by omega) :
        (fun x : ℝ ↦ x ^ (k₁ + k₁)) =O[𝓝 0] fun x ↦ x ^ (k₁ + 1)).const_mul_left
          (α₁ * α₂ * lam₁ * lam₂))
    exact isCFunction_of_bigO ha (mul_pos hα₁ hα₂) (add_pos hlam₁ hlam₂) hk₁ <| hsum.congr'
      (.of_forall fun x ↦ by simp only [Pi.mul_apply, R₁, R₂, p₁, pow_add]; ring) EventuallyEq.rfl
  · have hsum := (((hR₁_H₂.trans (isBigO_pow_pow_of_le (by omega))).add hp₁_R₂).add
      ((isBigO_pow_pow_of_le (by omega) :
        (fun x : ℝ ↦ x ^ (k₁ + k₂)) =O[𝓝 0] fun x ↦ x ^ (k₂ + 1)).const_mul_left
          (α₁ * α₂ * lam₁ * lam₂))).add
      ((isBigO_pow_pow_of_le (by omega) :
        (fun x : ℝ ↦ x ^ k₁) =O[𝓝 0] fun x ↦ x ^ (k₂ + 1)).const_mul_left (-(α₁ * α₂ * lam₁)))
    exact isCFunction_of_bigO ha (mul_pos hα₁ hα₂) hlam₂ hk₂ <| hsum.congr'
      (.of_forall fun x ↦ by simp only [Pi.mul_apply, R₁, R₂, p₁, pow_add]; ring) EventuallyEq.rfl

/-- The class of S-functions is closed under pointwise addition. -/
lemma IsSFunction.add {h₁ h₂ : ℝ → ℝ} (hs₁ : IsSFunction h₁) (hs₂ : IsSFunction h₂) :
    IsSFunction (h₁ + h₂) := by
  rw [isSFunction_iff]
  refine ⟨hs₁.analyticAt.add hs₂.analyticAt, by simp [hs₁.apply_zero, hs₂.apply_zero], ?_, ?_, ?_⟩
  · rw [Pi.add_def, deriv_fun_add hs₁.analyticAt.differentiableAt hs₂.analyticAt.differentiableAt]
    exact add_pos hs₁.deriv_zero_pos hs₂.deriv_zero_pos
  · rw [Pi.add_def, iteratedDeriv_fun_add (hs₁.analyticAt.contDiffAt.of_le le_top)
      (hs₂.analyticAt.contDiffAt.of_le le_top), hs₁.iteratedDeriv_two_zero,
      hs₂.iteratedDeriv_two_zero, add_zero]
  · filter_upwards [nhdsWithin_le_nhds hs₁.analyticAt.eventually_analyticAt,
      nhdsWithin_le_nhds hs₂.analyticAt.eventually_analyticAt,
      hs₁.eventually_iteratedDeriv_two_nonpos,
      hs₂.eventually_iteratedDeriv_two_nonpos] with x ha₁ ha₂ hle₁ hle₂
    rw [Pi.add_def, iteratedDeriv_fun_add (ha₁.contDiffAt.of_le le_top)
      (ha₂.contDiffAt.of_le le_top)]
    exact add_nonpos hle₁ hle₂

/-- The class of S-functions is closed under pointwise multiplication by a C-function. -/
lemma IsSFunction.cMul {H h : ℝ → ℝ} (hc : IsCFunction H) (hs : IsSFunction h) :
    IsSFunction (H * h) := by
  obtain ⟨α₁, hα₁, lam₁, hlam₁, m, hm, hO₁⟩ :=
    (prop2_cFunction_iff hc.analyticAt hc.not_eventuallyConst).mp hc
  rcases (prop1_sFunction_iff_repaired hs.analyticAt).mp hs with hlin | hpow
  · obtain ⟨α₂, hα₂, heq⟩ := hlin
    have heq_mul : H * h =ᶠ[𝓝 0] fun x ↦ α₂ * (x * H x) := by
      filter_upwards [heq] with x hx; simp [hx]; ring
    exact (IsSFunction.congr heq_mul).mpr (hc.isSFunction_id_mul.const_mul hα₂)
  · obtain ⟨α₂, hα₂, lam₂, hlam₂, k, hk, hO₂⟩ := hpow
    have ha : AnalyticAt ℝ (H * h) 0 := hc.analyticAt.mul hs.analyticAt
    set R₁ : ℝ → ℝ := fun x ↦ H x - α₁ * (1 - lam₁ * x ^ m)
    set R₂ : ℝ → ℝ := fun x ↦ h x - α₂ * (x - lam₂ * x ^ k)
    set p₁ : ℝ → ℝ := fun x ↦ α₁ * (1 - lam₁ * x ^ m)
    have hp₁_R₂ : (fun x ↦ p₁ x * R₂ x) =O[𝓝 0] fun x ↦ x ^ (k + 1) := by
      simpa using (isBigO_one_of_continuousAt (by fun_prop : ContinuousAt p₁ 0)).mul hO₂
    have hh_O : h =O[𝓝 0] fun x : ℝ ↦ x := by
      have h_eq : h = fun x ↦ x * quotRatio h x := by
        ext x
        have hm := sub_smul_dslope h 0 x
        rw [sub_zero, hs.apply_zero, sub_zero, smul_eq_mul, ← quotRatio_def] at hm
        exact hm.symm
      have hq_cont : ContinuousAt (quotRatio h) 0 :=
        (AnalyticAt.quotRatio hs.analyticAt).continuousAt
      have hmul : (fun x : ℝ ↦ x * quotRatio h x) =O[𝓝 0] fun x : ℝ ↦ x := by
        simpa using (Asymptotics.isBigO_refl (fun x : ℝ ↦ x) (𝓝 0)).mul
          (isBigO_one_of_continuousAt hq_cont)
      rwa [h_eq]
    have hR₁_h : (fun x ↦ R₁ x * h x) =O[𝓝 0] fun x ↦ x ^ (m + 2) := by
      refine (hO₁.mul hh_O).congr' EventuallyEq.rfl (.of_forall fun x ↦ ?_)
      dsimp only; ring
    rcases lt_trichotomy (m + 1) k with hlt | heq | hgt
    · have hsum := ((hR₁_h.add (hp₁_R₂.trans (isBigO_pow_pow_of_le (by omega)))).add
        ((isBigO_pow_pow_of_le (by omega) :
          (fun x : ℝ ↦ x ^ (m + k)) =O[𝓝 0] fun x ↦ x ^ (m + 2)).const_mul_left
            (α₁ * α₂ * lam₁ * lam₂))).add
        ((isBigO_pow_pow_of_le (by omega) :
          (fun x : ℝ ↦ x ^ k) =O[𝓝 0] fun x ↦ x ^ (m + 2)).const_mul_left (-(α₁ * α₂ * lam₂)))
      exact isSFunction_of_bigO ha (mul_pos hα₁ hα₂) hlam₁ (by omega) <| hsum.congr'
        (.of_forall fun x ↦ by simp only [Pi.mul_apply, R₁, R₂, p₁, pow_add, pow_one]; ring)
        EventuallyEq.rfl
    · have hsum := ((hR₁_h.trans (isBigO_pow_pow_of_le (by omega))).add hp₁_R₂).add
        ((isBigO_pow_pow_of_le (by omega) :
          (fun x : ℝ ↦ x ^ (m + k)) =O[𝓝 0] fun x ↦ x ^ (k + 1)).const_mul_left
            (α₁ * α₂ * lam₁ * lam₂))
      exact isSFunction_of_bigO ha (mul_pos hα₁ hα₂) (add_pos hlam₁ hlam₂) hk <| hsum.congr'
        (.of_forall fun x ↦ by
          simp only [Pi.mul_apply, R₁, R₂, p₁, ← heq, pow_add, pow_one]; ring) EventuallyEq.rfl
    · have hsum := (((hR₁_h.trans (isBigO_pow_pow_of_le (by omega))).add hp₁_R₂).add
        ((isBigO_pow_pow_of_le (by omega) :
          (fun x : ℝ ↦ x ^ (m + k)) =O[𝓝 0] fun x ↦ x ^ (k + 1)).const_mul_left
            (α₁ * α₂ * lam₁ * lam₂))).add
        ((isBigO_pow_pow_of_le (by omega) :
          (fun x : ℝ ↦ x ^ (m + 1)) =O[𝓝 0] fun x ↦ x ^ (k + 1)).const_mul_left
            (-(α₁ * α₂ * lam₁)))
      exact isSFunction_of_bigO ha (mul_pos hα₁ hα₂) hlam₂ hk <| hsum.congr'
        (.of_forall fun x ↦ by simp only [Pi.mul_apply, R₁, R₂, p₁, pow_add, pow_one]; ring)
        EventuallyEq.rfl

/-- The derivative of a nonlinear S-function is a C-function. -/
lemma IsSFunction.deriv_isCFunction {h : ℝ → ℝ} (hs : IsSFunction h)
    (hnl : ¬ EventuallyConst (quotRatio h) (𝓝 0)) : IsCFunction (deriv h) := by
  rcases (prop1_sFunction_iff_repaired hs.analyticAt).mp hs with hlin | hpow
  · rw [quotRatio_def] at hnl
    exact absurd ((eventuallyConst_dslope_iff_eventuallyEq_linear hs).mpr hlin) hnl
  · obtain ⟨α, hα, lam, hlam, k, hk, hO⟩ := hpow
    set R : ℝ → ℝ := fun x ↦ h x - α * (x - lam * x ^ k)
    have hpa : AnalyticAt ℝ (fun x : ℝ ↦ α * (x - lam * x ^ k)) 0 := by fun_prop
    have hRa : AnalyticAt ℝ R 0 := hs.analyticAt.sub hpa
    have hord : ((k + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt R 0 := (analytic_isBigO_pow_iff hRa).mp hO
    have hR0 : R 0 = 0 := by
      simpa [iteratedDeriv_zero] using
        (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hRa).mp hord 0 (by omega)
    have hdO : deriv R =O[𝓝 0] fun x ↦ x ^ k :=
      (analytic_isBigO_pow_iff hRa.deriv).mpr ((analyticOrderAt_deriv_ge_iff hRa hR0).mpr hord)
    have hd_eq : deriv R =ᶠ[𝓝 0] fun x ↦ deriv h x - α * (1 - ((k : ℝ) * lam) * x ^ (k - 1)) := by
      filter_upwards [hs.analyticAt.eventually_analyticAt] with x hx
      have hp_diff : DifferentiableAt ℝ (fun y : ℝ ↦ α * (y - lam * y ^ k)) x := by fun_prop
      have hdx := deriv_fun_sub hx.differentiableAt hp_diff
      simp only [R, hdx, deriv_sPoly]
    have hO_deriv : (fun x ↦ deriv h x - α * (1 - ((k : ℝ) * lam) * x ^ (k - 1))) =O[𝓝 0]
        fun x ↦ x ^ ((k - 1) + 1) := by
      rw [show (k - 1) + 1 = k by omega]
      exact hdO.congr' hd_eq EventuallyEq.rfl
    exact isCFunction_of_bigO hs.analyticAt.deriv hα
      (mul_pos (Nat.cast_pos.mpr (by omega)) hlam) (by omega) hO_deriv

/-- The derivative of an S-function whose derivative is not locally constant at `0` is a
C-function. -/
lemma IsSFunction.deriv_isCFunction' {h : ℝ → ℝ} (hs : IsSFunction h)
    (hnl : ¬ EventuallyConst (deriv h) (𝓝 0)) : IsCFunction (deriv h) := by
  apply hs.deriv_isCFunction
  intro hconst
  rw [quotRatio_def] at hconst
  obtain ⟨α, _, heq⟩ := (eventuallyConst_dslope_iff_eventuallyEq_linear hs).mp hconst
  have hd : deriv h =ᶠ[𝓝 0] fun _ ↦ α := by
    filter_upwards [heq.eventuallyEq_nhds] with x hx
    rw [hx.deriv_eq, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
  exact hnl (hd.eventuallyConst_iff.mpr (EventuallyConst.const α))

/-- For any S-function `h`, `deriv h` is either locally constant with a positive value near `0`
or a C-function. -/
lemma IsSFunction.deriv_cases {h : ℝ → ℝ} (hs : IsSFunction h) :
    (∃ α > 0, deriv h =ᶠ[𝓝 0] fun _ ↦ α) ∨ IsCFunction (deriv h) := by
  by_cases hnl : EventuallyConst (deriv h) (𝓝 0)
  · left
    obtain ⟨α, hα⟩ := hnl.eventuallyEq_const
    exact ⟨α, (hα.eq_of_nhds : deriv h 0 = α) ▸ hs.deriv_zero_pos, hα⟩
  · right; exact hs.deriv_isCFunction' hnl

/-- Counterexample showing that neither the quotient ratio `quotRatio h` nor the derivative
`deriv h` of a general S-function is always a C-function: `id` is an S-function, while
`quotRatio id` and `deriv id` are everywhere `1`, hence locally constant at `0`. -/
theorem id_quotRatio_and_deriv_not_isCFunction :
    IsSFunction (id : ℝ → ℝ) ∧ ¬ IsCFunction (quotRatio (id : ℝ → ℝ)) ∧
      ¬ IsCFunction (deriv (id : ℝ → ℝ)) := by
  refine ⟨isSFunction_id, ?_, ?_⟩
  · intro hc
    apply hc.not_eventuallyConst
    have hq : quotRatio (id : ℝ → ℝ) = fun _ ↦ 1 := by
      ext x
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · rw [quotRatio_apply_of_zero (h := id) rfl hx]
        simp [hx]
    rw [hq]
    exact EventuallyConst.const (1 : ℝ)
  · intro hc
    apply hc.not_eventuallyConst
    have hd : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := by ext x; simp
    rw [hd]
    exact EventuallyConst.const (1 : ℝ)

end Papers.arxiv_1908_00839

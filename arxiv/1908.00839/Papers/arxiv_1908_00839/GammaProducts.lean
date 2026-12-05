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

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Gamma-function reduction and asymptotics for the linear product

This module formalizes the closed-form Gamma-function expression and asymptotic equivalence for
the linear finite product
`∏ j ∈ Finset.range (m n), (c * j + a) / (c * j + b)`
from Arnaldo Mandel's "Large finite products of small fractions" (`arXiv:1908.00839v2`,
`products.tex`).

## Main declarations

* `Papers.arxiv_1908_00839.isEquivalent_truncIdx_natCast`: asymptotic equivalence
  `Int.toNat ⌊n * ε / (c * d) - max a b / c⌋ ~ (ε / (c * d)) * n` as `n → ∞`.
* `Papers.arxiv_1908_00839.isEquivalent_termCount`: asymptotic equivalence
  `Int.toNat (⌊n * ε / (c * d) - max a b / c⌋ + 1) ~ (ε / (c * d)) * n` as `n → ∞`.
* `Papers.arxiv_1908_00839.prod_range_add_div_add_eq_gamma`: exact Gamma-ratio formula for
  `∏ j ∈ Finset.range k, (c * j + a) / (c * j + b)`.
* `Papers.arxiv_1908_00839.gamma_ratio_isEquivalent_rpow` and
  `Papers.arxiv_1908_00839.gamma_natCast_add_div_isEquivalent_rpow`:
  `Γ(k + 1 + α) / Γ(k + 1 + β) ~ k ^ (α - β)` and `Γ(k + α) / Γ(k + β) ~ k ^ (α - β)`.
* `Papers.arxiv_1908_00839.gamma_prod_isEquivalent_of_isEquivalent`: asymptotic formula for any
  term count `m n ~ r * n` with `r > 0`.
* `Papers.arxiv_1908_00839.prodK_raw_isEquivalent` and
  `Papers.arxiv_1908_00839.prodK_raw_isEquivalent_d_one`: specialized asymptotic equivalences
  for the paper's term count, in general `d > 0` form and `d = 1` form.
* `Papers.arxiv_1908_00839.gamma_prod_const_pos`: positivity of the leading Gamma constant.

## Source correspondence

* `products.tex`, definition of `m(n)` and `K_n(a, b, c, ε)` (lines 241--256) and Proposition 3
  Gamma-ratio asymptotic for `K_n` (lines 290--304).
-/

public section

open Filter Asymptotics
open scoped Topology

namespace Papers.arxiv_1908_00839

/-- As `n → ∞`, the integer truncation index `Int.toNat ⌊n * ε / (c * d) - max a b / c⌋`
is asymptotically equivalent to `(ε / (c * d)) * n`. -/
theorem isEquivalent_truncIdx_natCast (a b : ℝ) {c d ε : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hε : 0 < ε) :
    (fun n : ℕ ↦ ((Int.toNat ⌊(n : ℝ) * ε / (c * d) - max a b / c⌋ : ℕ) : ℝ)) ~[atTop]
      fun n : ℕ ↦ (ε / (c * d)) * (n : ℝ) := by
  let r : ℝ := ε / (c * d)
  let shift : ℝ := max a b / c
  have hr : 0 < r := div_pos hε (mul_pos hc hd)
  have h_bigO :
      (fun n : ℕ ↦ ((Int.toNat ⌊(n : ℝ) * ε / (c * d) - max a b / c⌋ : ℕ) : ℝ) -
        r * (n : ℝ)) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
    refine Asymptotics.isBigO_iff.mpr ⟨|shift| + 1, ?_⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (shift / r)] with n hn
    have h_arg_nonneg : 0 ≤ (n : ℝ) * ε / (c * d) - shift := by
      have h_mul : shift ≤ (n : ℝ) * r := (div_le_iff₀ hr).mp hn
      have h_eq : (n : ℝ) * ε / (c * d) = (n : ℝ) * r := by dsimp [r]; ring
      linarith
    have h_floor_nonneg : 0 ≤ ⌊(n : ℝ) * ε / (c * d) - shift⌋ :=
      Int.floor_nonneg.mpr h_arg_nonneg
    have h_cast :
        ((Int.toNat ⌊(n : ℝ) * ε / (c * d) - shift⌋ : ℕ) : ℝ) =
          (⌊(n : ℝ) * ε / (c * d) - shift⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h_floor_nonneg
    have h_lo : (n : ℝ) * ε / (c * d) - shift - 1 <
        (⌊(n : ℝ) * ε / (c * d) - shift⌋ : ℝ) := Int.sub_one_lt_floor _
    have h_hi : (⌊(n : ℝ) * ε / (c * d) - shift⌋ : ℝ) ≤
        (n : ℝ) * ε / (c * d) - shift := Int.floor_le _
    have h_eq : (n : ℝ) * ε / (c * d) = r * (n : ℝ) := by dsimp [r]; ring
    rw [h_cast]
    have h_abs : |(⌊(n : ℝ) * ε / (c * d) - shift⌋ : ℝ) - r * (n : ℝ)| ≤ |shift| + 1 := by
      rw [abs_le]
      constructor
      · have h_s : -|shift| ≤ -shift := neg_le_neg (le_abs_self shift)
        linarith
      · have h_s : -shift ≤ |shift| := neg_le_abs shift
        linarith
    simpa [Real.norm_eq_abs] using h_abs
  have h_littleO : (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] fun n : ℕ ↦ r * (n : ℝ) := by
    refine Asymptotics.isLittleO_const_left.mpr (Or.inr ?_)
    have h_norm :
        (norm ∘ fun n : ℕ ↦ r * (n : ℝ)) = fun n : ℕ ↦ r * (n : ℝ) := by
      ext n
      rw [Function.comp_apply, Real.norm_of_nonneg (mul_nonneg hr.le (Nat.cast_nonneg n))]
    rw [h_norm]
    exact tendsto_natCast_atTop_atTop.const_mul_atTop hr
  exact h_bigO.trans_isLittleO h_littleO

/-- As `n → ∞`, the product term count `Int.toNat (⌊n * ε / (c * d) - max a b / c⌋ + 1)`
is asymptotically equivalent to `(ε / (c * d)) * n`. -/
theorem isEquivalent_termCount (a b : ℝ) {c d ε : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hε : 0 < ε) :
    (fun n : ℕ ↦ ((Int.toNat (⌊(n : ℝ) * ε / (c * d) - max a b / c⌋ + 1) : ℕ) : ℝ)) ~[atTop]
      fun n : ℕ ↦ (ε / (c * d)) * (n : ℝ) := by
  let r : ℝ := ε / (c * d)
  let shift : ℝ := max a b / c
  have hr : 0 < r := div_pos hε (mul_pos hc hd)
  have h_base := isEquivalent_truncIdx_natCast a b hc hd hε
  have h_norm : Tendsto (norm ∘ fun n : ℕ ↦ (ε / (c * d)) * (n : ℝ)) atTop atTop := by
    have h_eq : (norm ∘ fun n : ℕ ↦ r * (n : ℝ)) = fun n : ℕ ↦ r * (n : ℝ) := by
      ext n
      rw [Function.comp_apply, Real.norm_of_nonneg (mul_nonneg hr.le (Nat.cast_nonneg n))]
    change Tendsto (norm ∘ fun n : ℕ ↦ r * (n : ℝ)) atTop atTop
    rw [h_eq]
    exact tendsto_natCast_atTop_atTop.const_mul_atTop hr
  refine (h_base.add_const_of_norm_tendsto_atTop (c := (1 : ℝ)) h_norm).congr_left ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (shift / r)] with n hn
  have h_arg_nonneg : 0 ≤ (n : ℝ) * ε / (c * d) - shift := by
    have h_mul : shift ≤ (n : ℝ) * r := (div_le_iff₀ hr).mp hn
    have h_eq : (n : ℝ) * ε / (c * d) = (n : ℝ) * r := by dsimp [r]; ring
    linarith
  have h_floor_nonneg : 0 ≤ ⌊(n : ℝ) * ε / (c * d) - shift⌋ :=
    Int.floor_nonneg.mpr h_arg_nonneg
  have h_toNat :
      Int.toNat (⌊(n : ℝ) * ε / (c * d) - shift⌋ + 1) =
        Int.toNat ⌊(n : ℝ) * ε / (c * d) - shift⌋ + 1 := by
    omega
  dsimp [shift] at h_toNat ⊢
  rw [h_toNat, Nat.cast_add, Nat.cast_one]

/-- Exact Gamma-function formula for the finite product of shifted linear ratios:
for positive `a, b, c` and any `k : ℕ`,
`∏ j ∈ Finset.range k, (c * j + a) / (c * j + b)` equals
`(Γ(b / c) / Γ(a / c)) * (Γ(k + a / c) / Γ(k + b / c))`. -/
theorem prod_range_add_div_add_eq_gamma {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (k : ℕ) :
    ∏ j ∈ Finset.range k, (c * (j : ℝ) + a) / (c * (j : ℝ) + b) =
      (Real.Gamma (b / c) / Real.Gamma (a / c)) *
        (Real.Gamma (k + a / c) / Real.Gamma (k + b / c)) := by
  have h_prod :
      ∏ j ∈ Finset.range k, (c * (j : ℝ) + a) / (c * (j : ℝ) + b) =
        (∏ j ∈ Finset.range k, (a / c + (j : ℝ))) /
          (∏ j ∈ Finset.range k, (b / c + (j : ℝ))) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hc0 : c ≠ 0 := hc.ne'
    have h1 : c * (j : ℝ) + b ≠ 0 := by positivity
    have h2 : b / c + (j : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have ha' : 0 < a / c := div_pos ha hc
  have hb' : 0 < b / c := div_pos hb hc
  have hΓa0 : Real.Gamma (a / c) ≠ 0 := (Real.Gamma_pos_of_pos ha').ne'
  have hΓb0 : Real.Gamma (b / c) ≠ 0 := (Real.Gamma_pos_of_pos hb').ne'
  have hΓkb0 : Real.Gamma ((k : ℝ) + b / c) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h_pa :
      ∏ j ∈ Finset.range k, (a / c + (j : ℝ)) =
        Real.Gamma (k + a / c) / Real.Gamma (a / c) := by
    rw [eq_div_iff hΓa0, Real.prod_range_add_mul_Gamma ha' k, add_comm (a / c) (k : ℝ)]
  have h_pb :
      ∏ j ∈ Finset.range k, (b / c + (j : ℝ)) =
        Real.Gamma (k + b / c) / Real.Gamma (b / c) := by
    rw [eq_div_iff hΓb0, Real.prod_range_add_mul_Gamma hb' k, add_comm (b / c) (k : ℝ)]
  rw [h_prod, h_pa, h_pb]
  field_simp

/-- Asymptotic equivalence `Γ(k + 1 + α) / Γ(k + 1 + β) ~ k ^ (α - β)` along `atTop`. -/
theorem gamma_ratio_isEquivalent_rpow (α β : ℝ) :
    (fun k : ℕ ↦ Real.Gamma (k + 1 + α) / Real.Gamma (k + 1 + β)) ~[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (α - β) := by
  have h_div := (Real.isEquivalent_Gamma_natCast_add_one_add α).div
    (Real.isEquivalent_Gamma_natCast_add_one_add β)
  refine h_div.trans_eventuallyEq ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply]
  rw [Real.rpow_sub hk_pos]
  field_simp

/-- Unshifted variant of the Gamma ratio asymptotic: `Γ(k + α) / Γ(k + β) ~ k ^ (α - β)`
along `atTop`. -/
theorem gamma_natCast_add_div_isEquivalent_rpow (α β : ℝ) :
    (fun k : ℕ ↦ Real.Gamma (k + α) / Real.Gamma (k + β)) ~[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (α - β) := by
  have h := gamma_ratio_isEquivalent_rpow (α - 1) (β - 1)
  refine (h.congr_left ?_).congr_right ?_
  · filter_upwards with k
    rw [show (k : ℝ) + 1 + (α - 1) = (k : ℝ) + α by ring,
      show (k : ℝ) + 1 + (β - 1) = (k : ℝ) + β by ring]
  · filter_upwards with k
    rw [show (α - 1) - (β - 1) = α - β by ring]

/-- Real powers preserve asymptotic equivalence when the comparison function is eventually
nonnegative. -/
theorem isEquivalent_rpow_const {α : Type*} {l : Filter α} {u v : α → ℝ}
    (huv : u ~[l] v) (hv : ∀ᶠ x in l, 0 ≤ v x) (s : ℝ) :
    (fun x ↦ (u x) ^ s) ~[l] fun x ↦ (v x) ^ s := by
  obtain ⟨φ, hφ, h_eq⟩ := huv.exists_eq_mul
  refine Asymptotics.isEquivalent_iff_exists_eq_mul.mpr ⟨fun x ↦ (φ x) ^ s, ?_, ?_⟩
  · simpa [Real.one_rpow] using hφ.rpow_const (.inl one_ne_zero)
  · filter_upwards [h_eq, hv, hφ.eventually_const_lt zero_lt_one] with x h_eq_x hv_x hφ_x
    simp only [Pi.mul_apply] at h_eq_x ⊢
    rw [h_eq_x, Real.mul_rpow hφ_x.le hv_x]

/-- General asymptotic formula for the linear-ratio product whenever the term count
`m : ℕ → ℕ` satisfies `m n ~ r * n` with `r > 0`. -/
theorem gamma_prod_isEquivalent_of_isEquivalent {a b c r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hr : 0 < r) {m : ℕ → ℕ}
    (hm : (fun n : ℕ ↦ (m n : ℝ)) ~[atTop] fun n : ℕ ↦ r * (n : ℝ)) :
    (fun n : ℕ ↦ ∏ j ∈ Finset.range (m n), (c * (j : ℝ) + a) / (c * (j : ℝ) + b)) ~[atTop]
      fun n : ℕ ↦
        (Real.Gamma (b / c) / Real.Gamma (a / c)) *
          r ^ ((a - b) / c) * (n : ℝ) ^ ((a - b) / c) := by
  have h_tendsto_rn : Tendsto (fun n : ℕ ↦ r * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hr
  have h_tendsto_m_real : Tendsto (fun n : ℕ ↦ (m n : ℝ)) atTop atTop :=
    hm.symm.tendsto_atTop h_tendsto_rn
  have h_tendsto_m : Tendsto m atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro N
    obtain ⟨n₀, hn₀⟩ := Filter.tendsto_atTop_atTop.mp h_tendsto_m_real N
    exact ⟨n₀, fun n hn ↦ Nat.cast_le.mp (hn₀ n hn)⟩
  have h_gamma := (gamma_natCast_add_div_isEquivalent_rpow (a / c) (b / c)).comp_tendsto
    h_tendsto_m
  have h_gamma' :
      (fun n : ℕ ↦ Real.Gamma (m n + a / c) / Real.Gamma (m n + b / c)) ~[atTop]
        fun n : ℕ ↦ (m n : ℝ) ^ ((a - b) / c) := by
    refine h_gamma.congr_right ?_
    filter_upwards with n
    simp [Function.comp_apply, sub_div]
  have h_nonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ r * (n : ℝ) :=
    Eventually.of_forall fun n ↦ mul_nonneg hr.le (Nat.cast_nonneg n)
  have h_rpow :
      (fun n : ℕ ↦ (m n : ℝ) ^ ((a - b) / c)) ~[atTop]
        fun n : ℕ ↦ r ^ ((a - b) / c) * (n : ℝ) ^ ((a - b) / c) := by
    refine (isEquivalent_rpow_const hm h_nonneg ((a - b) / c)).trans_eventuallyEq ?_
    filter_upwards with n
    rw [Real.mul_rpow hr.le (Nat.cast_nonneg n)]
  have h_ratio := h_gamma'.trans h_rpow
  have h_mul :=
    (Asymptotics.IsEquivalent.refl (l := atTop)
      (u := fun _ : ℕ ↦ Real.Gamma (b / c) / Real.Gamma (a / c))).mul h_ratio
  refine (h_mul.congr_left ?_).congr_right ?_
  · filter_upwards with n
    exact (prod_range_add_div_add_eq_gamma ha hb hc (m n)).symm
  · filter_upwards with n
    simp only [Pi.mul_apply, mul_assoc]

/-- Asymptotic equivalence for the linear product `K_n` with general scale parameter `d > 0`. -/
theorem prodK_raw_isEquivalent {a b c d ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε) :
    (fun n : ℕ ↦
      ∏ j ∈ Finset.range (Int.toNat (⌊(n : ℝ) * ε / (c * d) - max a b / c⌋ + 1)),
        (c * (j : ℝ) + a) / (c * (j : ℝ) + b)) ~[atTop]
      fun n : ℕ ↦ (Real.Gamma (b / c) / Real.Gamma (a / c)) *
        (ε / (c * d)) ^ ((a - b) / c) * (n : ℝ) ^ ((a - b) / c) :=
  gamma_prod_isEquivalent_of_isEquivalent ha hb hc (div_pos hε (mul_pos hc hd))
    (isEquivalent_termCount a b hc hd hε)

/-- Asymptotic equivalence for the linear product `K_n` in the normalized `d = 1` form. -/
theorem prodK_raw_isEquivalent_d_one {a b c ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hε : 0 < ε) :
    (fun n : ℕ ↦
      ∏ j ∈ Finset.range (Int.toNat (⌊(n : ℝ) * ε / c - max a b / c⌋ + 1)),
        (c * (j : ℝ) + a) / (c * (j : ℝ) + b)) ~[atTop]
      fun n : ℕ ↦ (Real.Gamma (b / c) / Real.Gamma (a / c)) *
        (ε / c) ^ ((a - b) / c) * (n : ℝ) ^ ((a - b) / c) := by
  simpa only [mul_one] using prodK_raw_isEquivalent ha hb hc one_pos hε

/-- Positivity of the leading constant in the asymptotic formula for `K_n`. -/
theorem gamma_prod_const_pos {a b c d ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε) :
    0 < (Real.Gamma (b / c) / Real.Gamma (a / c)) * (ε / (c * d)) ^ ((a - b) / c) :=
  mul_pos
    (div_pos (Real.Gamma_pos_of_pos (div_pos hb hc)) (Real.Gamma_pos_of_pos (div_pos ha hc)))
    (Real.rpow_pos_of_pos (div_pos hε (mul_pos hc hd)) _)

end Papers.arxiv_1908_00839

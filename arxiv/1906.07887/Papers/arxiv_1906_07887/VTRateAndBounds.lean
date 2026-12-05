module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kedar Tatwawadi, Shubham Chandak, "Tutorial
   on algebraic deletion correction codes", arXiv:1906.07887 (v1),
   https://arxiv.org/abs/1906.07887. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.VarshamovTenengolts
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_1906_07887.VTCodes

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Rate Lower Bound, Fourier Formula, and Maximality of $VT_0(n)$

This module formalizes Section 3.2 (items 1 and 2) of Kedar Tatwawadi and Shubham Chandak,
*Tutorial on algebraic deletion correction codes* (`arXiv:1906.07887v1`):
1. Partition identity $\sum_{a=0}^n |VT_a(n)| = 2^n$ (`sum_card_vtCode_eq_two_pow`) and the
   pigeonhole rate lower bound $\exists a,\, |VT_a(n)| \ge 2^n / (n + 1)$ (`exists_vtCode_card_ge`).
2. Concrete counterexample at $n = 4$ (`not_card_vtCode_zero_le_one`) to the reversed inequality
   $|VT_0(n)| \le |VT_1(n)|$ displayed in `main.tex:195` (since $|VT_0(4)| = 4 > 3 = |VT_1(4)|$).
3. Discrete Fourier product expansion and Ramanujan-sum divisor expansion of $(n + 1)|VT_a(n)|$,
   proving that $a = 0$ maximizes $|VT_a(n)|$: $|VT_a(n)| \le |VT_0(n)|$
   (`card_vtCode_le_zero`).

## Main declarations

* `vtCodeFinset`, `mem_vtCodeFinset_iff`, `coe_vtCodeFinset`: finite-set carrier of $VT_a(n)$.
* `sum_card_vtCode_eq_two_pow`, `exists_vtCode_card_ge`: partition identity and average-size
  lower bound (Section 3.2, Lemma, lines 181–192).
* `not_card_vtCode_zero_le_one`: counterexample at $n = 4$ to `main.tex:195`.
* `card_vtCode_le_zero`: proof that $|VT_a(n)| \le |VT_0(n)|$ for all $n$ and $a$ (Section 3.2,
  item 2, lines 193–195).

## Source correspondence

* `main.tex` (Section 3.2, lines 176–196):
  * Lemma (lines 181–192): `sum_card_vtCode_eq_two_pow`, `exists_vtCode_card_ge`.
  * Extremal sizes (lines 193–196): `not_card_vtCode_zero_le_one`, `card_vtCode_le_zero`
    (repaired from the displayed inequality typo at line 195; see `README.md`).
-/

public section

namespace Papers.arxiv_1906_07887

/-! ### Finite carrier and pigeonhole rate bound (Section 3.2, Lemma) -/

/-- Finite-set carrier of the binary VT code $VT_a(n)$. -/
def vtCodeFinset (n : ℕ) (a : ZMod (n + 1)) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter fun x : Fin n → ZMod 2 ↦ (TauCeti.vtSyndrome 1 x : ZMod (n + 1)) = a

theorem vtCodeFinset_def (n : ℕ) (a : ZMod (n + 1)) :
    vtCodeFinset n a =
      Finset.univ.filter fun x : Fin n → ZMod 2 ↦ (TauCeti.vtSyndrome 1 x : ZMod (n + 1)) = a := by
  rfl

@[simp]
theorem mem_vtCodeFinset_iff (n : ℕ) (a : ZMod (n + 1)) (x : Fin n → ZMod 2) :
    x ∈ vtCodeFinset n a ↔ x ∈ vtCode n a := by
  simp [vtCodeFinset, mem_vtCode_iff]

theorem coe_vtCodeFinset (n : ℕ) (a : ZMod (n + 1)) :
    (vtCodeFinset n a : Set (Fin n → ZMod 2)) = vtCode n a := by
  ext x
  simp

/-- **Section 3.2 (line 190)**: Every binary word $x \in \mathbb{F}_2^n$ lies in a unique
$VT_a(n)$, so $\sum_{a \in \mathbb{Z}_{n+1}} |VT_a(n)| = 2^n$. -/
theorem sum_card_vtCode_eq_two_pow (n : ℕ) :
    ∑ a : ZMod (n + 1), (vtCodeFinset n a).card = 2 ^ n := by
  have hpart :
      ∑ a : ZMod (n + 1), (vtCodeFinset n a).card =
        (Finset.univ : Finset (Fin n → ZMod 2)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp [vtCodeFinset]
    · intro a _ b _ hab
      simp only [Finset.disjoint_left, vtCodeFinset, Finset.mem_filter, Finset.mem_univ,
        true_and]
      intro x hxa hxb
      exact hab (hxa.symm.trans hxb)
  rw [hpart, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- **Lemma (Section 3.2, lines 181–186)**: There exists $a \in \mathbb{Z}_{n+1}$ such that
$|VT_a(n)| \ge \frac{2^n}{n + 1}$. -/
theorem exists_vtCode_card_ge (n : ℕ) :
    ∃ a : ZMod (n + 1), (2 : ℝ) ^ n / ((n : ℝ) + 1) ≤ ((vtCodeFinset n a).card : ℝ) := by
  by_contra h
  push Not at h
  have hsum_lt :
      ∑ a : ZMod (n + 1), ((vtCodeFinset n a).card : ℝ) <
        ∑ _a : ZMod (n + 1), (2 : ℝ) ^ n / ((n : ℝ) + 1) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a _ ↦ h a)
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at hsum_lt
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hne] at hsum_lt
  have hsum_eq : ∑ a : ZMod (n + 1), ((vtCodeFinset n a).card : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast sum_card_vtCode_eq_two_pow n
  linarith

/-! ### Extremal VT code sizes and counterexample to `main.tex:195` -/

/-- **Erratum counterexample (`main.tex:195`)**: At $n = 4$, $|VT_0(4)| = 4$ and
$|VT_1(4)| = 3$, disproving $|VT_0(n)| \le |VT_1(n)|$. -/
theorem not_card_vtCode_zero_le_one :
    (vtCodeFinset 4 0).card = 4 ∧ (vtCodeFinset 4 1).card = 3 ∧
      ¬ ((vtCodeFinset 4 0).card ≤ (vtCodeFinset 4 1).card) := by
  have h0 : (vtCodeFinset 4 0).card = 4 := by decide
  have h1 : (vtCodeFinset 4 1).card = 3 := by decide
  exact ⟨h0, h1, by omega⟩

/-! ### Fourier product expansion and maximality of $VT_0(n)$ -/

private noncomputable def primRoot (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / N)

private lemma norm_primRoot (N : ℕ) : ‖primRoot N‖ = 1 := by
  have harg :
      (2 * Real.pi * Complex.I / (N : ℂ)) = ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [primRoot, harg, Complex.norm_exp_ofReal_mul_I]

private lemma isPrimitiveRoot_primRoot {N : ℕ} (hN : N ≠ 0) :
    IsPrimitiveRoot (primRoot N) N :=
  Complex.isPrimitiveRoot_exp N hN

private lemma prod_one_add_root_of_unity {d : ℕ} {ζ : ℂ} (hd : 2 ≤ d)
    (hζ : IsPrimitiveRoot ζ d) :
    ∏ k ∈ Finset.range d, (1 + ζ ^ k) = if Even d then 0 else 2 := by
  split_ifs with hev
  · obtain ⟨m, rfl⟩ := hev
    have hm_pos : 0 < m := by omega
    have hm_lt : m < m + m := by omega
    have hsq : (ζ ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm m 2, two_mul]
      exact hζ.pow_eq_one
    have hne1 : ζ ^ m ≠ 1 := by
      intro h1
      have hdvd := hζ.dvd_of_pow_eq_one m h1
      have hle := Nat.le_of_dvd hm_pos hdvd
      omega
    have hm1 : ζ ^ m = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne1
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hm_lt) ?_
    rw [hm1]
    ring
  · have hodd : Odd d := Nat.not_even_iff_odd.mp hev
    have hcop2 : Nat.Coprime 2 d :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ hev (even_iff_two_dvd.mpr h)
    have hsplit0 : ∏ k ∈ Finset.range d, (1 + ζ ^ k) =
        2 * ∏ k ∈ Finset.Ico 1 d, (1 + ζ ^ k) := by
      have hIco : Finset.range d = insert 0 (Finset.Ico 1 d) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hIco, Finset.prod_insert (by simp)]
      norm_num
    rw [hsplit0]
    have hprod_ne : ∏ k ∈ Finset.Ico 1 d, (1 - ζ ^ k) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro k hk
      rw [Finset.mem_Ico] at hk
      intro h0
      have h1 : ζ ^ k = 1 := by linear_combination -h0
      have hdvd := hζ.dvd_of_pow_eq_one k h1
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    have hdouble :
        (∏ k ∈ Finset.Ico 1 d, (1 + ζ ^ k)) * (∏ k ∈ Finset.Ico 1 d, (1 - ζ ^ k)) =
        ∏ k ∈ Finset.Ico 1 d, (1 - ζ ^ k) := by
      rw [← Finset.prod_mul_distrib]
      have hsq : ∀ k ∈ Finset.Ico 1 d, (1 + ζ ^ k) * (1 - ζ ^ k) = 1 - ζ ^ ((2 * k) % d) := by
        intro k _
        have hmod : ζ ^ ((2 * k) % d) = ζ ^ (2 * k) := by
          conv_rhs => rw [← Nat.mod_add_div (2 * k) d, pow_add, pow_mul, hζ.pow_eq_one]
          simp
        rw [hmod]
        ring
      rw [Finset.prod_congr rfl hsq]
      have : NeZero d := ⟨by omega⟩
      let u2 : (ZMod d)ˣ := ZMod.unitOfCoprime 2 hcop2
      let inv2 : ℕ := (u2⁻¹ : (ZMod d)ˣ).val.val
      have hinv2 : (2 * inv2) % d = 1 := by
        have hu : (u2 : ZMod d) * ((u2⁻¹ : (ZMod d)ˣ) : ZMod d) = 1 := Units.mul_inv u2
        have hval := congrArg ZMod.val hu
        rw [ZMod.val_mul, ZMod.val_one'' (by omega)] at hval
        have hd_odd : d % 2 = 1 := Nat.odd_iff.mp (Nat.coprime_two_left.mp hcop2)
        have h2v : (2 : ZMod d).val = 2 := by
          simpa using ZMod.val_natCast_of_lt (a := 2) (n := d) (by omega)
        simpa [u2, inv2, ZMod.coe_unitOfCoprime, h2v] using hval
      refine Finset.prod_bij (fun k _ ↦ (2 * k) % d) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ico] at hk ⊢
        refine ⟨?_, Nat.mod_lt _ (by omega)⟩
        by_contra h0
        have hdvd : d ∣ 2 * k := Nat.dvd_of_mod_eq_zero (by omega)
        have hdk : d ∣ k := hcop2.symm.dvd_of_dvd_mul_left hdvd
        have hle := Nat.le_of_dvd (by omega) hdk
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_Ico] at hk₁ hk₂
        have hz : ((2 * k₁ : ℕ) : ZMod d) = ((2 * k₂ : ℕ) : ZMod d) :=
          (ZMod.natCast_eq_natCast_iff' _ _ _).mpr heq
        push_cast at hz
        have hz' : (u2 : ZMod d) * (k₁ : ZMod d) = (u2 : ZMod d) * (k₂ : ZMod d) := by
          simpa [u2, ZMod.coe_unitOfCoprime] using hz
        have hkz : (k₁ : ZMod d) = (k₂ : ZMod d) := by
          have hmul := congrArg (((u2⁻¹ : (ZMod d)ˣ) : ZMod d) * ·) hz'
          simpa [← mul_assoc] using hmul
        have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hkz
        rwa [Nat.mod_eq_of_lt hk₁.2, Nat.mod_eq_of_lt hk₂.2] at hmod
      · intro v hv
        rw [Finset.mem_Ico] at hv
        refine ⟨(inv2 * v) % d, Finset.mem_Ico.mpr ⟨?_, Nat.mod_lt _ (by omega)⟩, ?_⟩
        · by_contra h0
          have hdvd : d ∣ inv2 * v := Nat.dvd_of_mod_eq_zero (by omega)
          have hcop_inv : Nat.Coprime inv2 d := by
            refine Nat.coprime_of_mul_modEq_one 2 ?_
            rw [mul_comm]
            exact hinv2.trans (Nat.mod_eq_of_lt (by omega)).symm
          have hdv : d ∣ v := hcop_inv.symm.dvd_of_dvd_mul_left hdvd
          have hle := Nat.le_of_dvd (by omega) hdv
          omega
        · rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, Nat.mul_mod, hinv2,
            Nat.mul_mod_mod, one_mul, Nat.mod_eq_of_lt hv.2]
      · intro _ _
        rfl
    have hone : ∏ k ∈ Finset.Ico 1 d, (1 + ζ ^ k) = 1 :=
      mul_right_cancel₀ hprod_ne (by simpa using hdouble)
    rw [hone, mul_one]

private lemma prod_range_mul_one_add {g d : ℕ} {ζ : ℂ} (hζ : ζ ^ d = 1) :
    ∏ k ∈ Finset.range (g * d), (1 + ζ ^ k) = (∏ k ∈ Finset.range d, (1 + ζ ^ k)) ^ g := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Nat.succ_mul, Finset.prod_range_add, ih, pow_succ]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hpow : ζ ^ (g * d + k) = ζ ^ k := by
      rw [pow_add, mul_comm g d, pow_mul, hζ, one_pow, one_mul]
    rw [hpow]

private lemma fourier_vtCode_formula {n : ℕ} (a : ZMod (n + 1)) :
    ((n + 1 : ℂ) * ((vtCodeFinset n a).card : ℂ)) =
      ∑ r ∈ Finset.range (n + 1),
        (primRoot (n + 1)) ^ (r * ((n + 1 - a.val) % (n + 1))) *
          ∏ j : Fin n, (1 + (primRoot (n + 1)) ^ (r * (j.val + 1))) := by
  have hN0 : n + 1 ≠ 0 := Nat.succ_ne_zero n
  have hprim := isPrimitiveRoot_primRoot hN0
  have horth : ∀ x : Fin n → ZMod 2,
      (∑ r ∈ Finset.range (n + 1),
        (primRoot (n + 1)) ^ (r * ((TauCeti.vtSyndrome 1 x + (n + 1 - a.val)) % (n + 1)))) =
      if (TauCeti.vtSyndrome 1 x : ZMod (n + 1)) = a then (n + 1 : ℂ) else 0 := by
    intro x
    let m := (TauCeti.vtSyndrome 1 x + (n + 1 - a.val)) % (n + 1)
    have hm_lt : m < n + 1 := Nat.mod_lt _ (Nat.succ_pos n)
    have hm_iff : m = 0 ↔ (TauCeti.vtSyndrome 1 x : ZMod (n + 1)) = a := by
      have ha_lt : a.val < n + 1 := ZMod.val_lt a
      have ha_cast : (a.val : ZMod (n + 1)) = a := ZMod.natCast_zmod_val a
      constructor
      · intro hm0
        have hdvd : (n + 1) ∣ (TauCeti.vtSyndrome 1 x + (n + 1 - a.val)) :=
          Nat.dvd_of_mod_eq_zero hm0
        have hzeq : ((TauCeti.vtSyndrome 1 x + (n + 1 - a.val) : ℕ) : ZMod (n + 1)) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
        rw [Nat.cast_add, Nat.cast_sub ha_lt.le, ZMod.natCast_self, zero_sub, ha_cast] at hzeq
        linear_combination hzeq
      · intro hxeq
        have hzeq : ((TauCeti.vtSyndrome 1 x + (n + 1 - a.val) : ℕ) : ZMod (n + 1)) = 0 := by
          rw [Nat.cast_add, Nat.cast_sub ha_lt.le, ZMod.natCast_self, zero_sub, ha_cast, hxeq]
          ring
        exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hzeq)
    split_ifs with hxeq
    · have hm0 : m = 0 := hm_iff.mpr hxeq
      have hterm : ∀ r ∈ Finset.range (n + 1), (primRoot (n + 1)) ^ (r * m) = 1 := by
        intro r _
        simp [hm0]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one, Nat.cast_add, Nat.cast_one]
    · have hm0 : m ≠ 0 := fun h ↦ hxeq (hm_iff.mp h)
      have hne1 : (primRoot (n + 1)) ^ m ≠ 1 := by
        intro h1
        have hdvd := hprim.dvd_of_pow_eq_one m h1
        exact hm0 (Nat.eq_zero_of_dvd_of_lt hdvd hm_lt)
      have hcomm : (∑ r ∈ Finset.range (n + 1), (primRoot (n + 1)) ^ (r * m)) =
          ∑ r ∈ Finset.range (n + 1), ((primRoot (n + 1)) ^ m) ^ r := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [mul_comm, pow_mul]
      rw [hcomm, geom_sum_eq hne1, ← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow,
        sub_self, zero_div]
  have hcard_sum :
      ((n + 1 : ℂ) * ((vtCodeFinset n a).card : ℂ)) =
      ∑ x : Fin n → ZMod 2,
        ∑ r ∈ Finset.range (n + 1),
          (primRoot (n + 1)) ^ (r * ((TauCeti.vtSyndrome 1 x + (n + 1 - a.val)) % (n + 1))) := by
    simp_rw [horth, ← Finset.sum_filter, vtCodeFinset, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
  rw [hcard_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hpow_N : ∀ k : ℕ,
      (primRoot (n + 1)) ^ (r * (k % (n + 1))) = (primRoot (n + 1)) ^ (r * k) := by
    intro k
    have hmod := Nat.mod_add_div k (n + 1)
    have hmul : r * k = r * (k % (n + 1)) + (n + 1) * (r * (k / (n + 1))) := by
      calc
        r * k = r * (k % (n + 1) + (n + 1) * (k / (n + 1))) := by rw [hmod]
        _ = r * (k % (n + 1)) + (n + 1) * (r * (k / (n + 1))) := by ring
    rw [hmul, pow_add]
    have h1 : (primRoot (n + 1)) ^ ((n + 1) * (r * (k / (n + 1)))) = 1 := by
      rw [pow_mul, hprim.pow_eq_one, one_pow]
    rw [h1, mul_one]
  have hmod_pow : ∀ x : Fin n → ZMod 2,
      (primRoot (n + 1)) ^ (r * ((TauCeti.vtSyndrome 1 x + (n + 1 - a.val)) % (n + 1))) =
      (primRoot (n + 1)) ^ (r * ((n + 1 - a.val) % (n + 1))) *
        ∏ j : Fin n,
          (if (x j).val = 1 then (primRoot (n + 1)) ^ (r * (j.val + 1)) else 1) := by
    intro x
    rw [hpow_N (TauCeti.vtSyndrome 1 x + (n + 1 - a.val)), hpow_N (n + 1 - a.val),
      mul_add, pow_add, mul_comm ((primRoot (n + 1)) ^ (r * (n + 1 - a.val)))]
    congr 1
    rw [TauCeti.vtSyndrome_one_eq, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have h1v : (1 : ZMod 2).val = 1 := by decide
    rcases h01 (x j) with hx0 | hx1
    · simp [hx0]
    · simp [hx1, h1v]
  simp_rw [hmod_pow, ← Finset.mul_sum]
  congr 1
  have hpi :
      (∏ j : Fin n, (1 + (primRoot (n + 1)) ^ (r * (j.val + 1)))) =
      ∏ j : Fin n, ∑ y : ZMod 2,
        (if y.val = 1 then (primRoot (n + 1)) ^ (r * (j.val + 1)) else 1) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have huniv2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    have h1v : (1 : ZMod 2).val = 1 := by decide
    rw [huniv2, Finset.sum_pair (by decide)]
    simp [h1v]
  rw [hpi, Fintype.prod_sum]

private lemma exact_prod_vt_formula (n r : ℕ) :
    (∏ j : Fin n, (1 + (primRoot (n + 1)) ^ (r * (j.val + 1)))) =
      let d := (n + 1) / Nat.gcd r (n + 1)
      if Odd d then Complex.ofReal ((2 : ℝ) ^ ((n + 1) / d - 1)) else 0 := by
  have hN0 : n + 1 ≠ 0 := Nat.succ_ne_zero n
  have hprim := isPrimitiveRoot_primRoot hN0
  let g := Nat.gcd r (n + 1)
  let d := (n + 1) / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right r (Nat.succ_pos n)
  have hgd : g * d = n + 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right r (n + 1))
  have hd_pos : 0 < d :=
    Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) (Nat.gcd_dvd_right r (n + 1))) hg_pos
  have hN_div_d : (n + 1) / d = g := by
    rw [← hgd, Nat.mul_div_cancel _ hd_pos]
  have hprim_r : IsPrimitiveRoot ((primRoot (n + 1)) ^ r) d := by
    refine ⟨?_, ?_⟩
    · obtain ⟨q, hq⟩ := Nat.gcd_dvd_left r (n + 1)
      have hexp : r * d = (n + 1) * q := by
        calc
          r * d = (g * q) * d := by rw [hq]
          _ = (g * d) * q := by ring
          _ = (n + 1) * q := by rw [hgd]
      rw [← pow_mul, hexp, pow_mul, hprim.pow_eq_one, one_pow]
    · intro l hl
      rw [← pow_mul] at hl
      have hdvdN := hprim.dvd_of_pow_eq_one (r * l) hl
      obtain ⟨q, hq⟩ := Nat.gcd_dvd_left r (n + 1)
      rw [← hgd, hq, mul_assoc] at hdvdN
      have hdvd_ql : d ∣ q * l := Nat.dvd_of_mul_dvd_mul_left hg_pos hdvdN
      have hcop_dq : Nat.Coprime d q := by
        have hcop := Nat.coprime_div_gcd_div_gcd (m := r) (n := n + 1) hg_pos
        have hq_eq : r / g = q := by rw [hq, Nat.mul_div_cancel_left q hg_pos]
        rw [hq_eq] at hcop
        exact hcop.symm
      exact hcop_dq.dvd_of_dvd_mul_left hdvd_ql
  have hshift :
      2 * (∏ j : Fin n, (1 + (primRoot (n + 1)) ^ (r * (j.val + 1)))) =
      ∏ k ∈ Finset.range (n + 1), (1 + ((primRoot (n + 1)) ^ r) ^ k) := by
    rw [Finset.prod_range_succ']
    have h0 : 1 + ((primRoot (n + 1)) ^ r) ^ 0 = 2 := by norm_num
    rw [h0, mul_comm]
    congr 1
    rw [← Fin.prod_univ_eq_prod_range
      (fun k ↦ 1 + ((primRoot (n + 1)) ^ r) ^ (k + 1))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← pow_mul]
  have hrange :
      ∏ k ∈ Finset.range (n + 1), (1 + ((primRoot (n + 1)) ^ r) ^ k) =
      (∏ k ∈ Finset.range d, (1 + ((primRoot (n + 1)) ^ r) ^ k)) ^ g := by
    have hgd' : Finset.range (n + 1) = Finset.range (g * d) := congrArg Finset.range hgd.symm
    rw [hgd']
    exact prod_range_mul_one_add hprim_r.pow_eq_one
  rw [hrange] at hshift
  dsimp only
  rw [hN_div_d]
  by_cases hd1 : d = 1
  · have hodd1 : Odd d := by simp [hd1]
    split_ifs with hodd'
    · have hpr1 : (∏ k ∈ Finset.range d, (1 + ((primRoot (n + 1)) ^ r) ^ k)) = 2 := by
        simp [hd1]; norm_num
      rw [hpr1] at hshift
      have h2g : (2 : ℂ) ^ g = 2 * (2 : ℂ) ^ (g - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hg_pos, pow_succ']
      rw [h2g] at hshift
      simp only [Complex.ofReal_pow, Complex.ofReal_ofNat]
      linear_combination hshift / 2
    · exact absurd hodd1 hodd'
  · have hd2 : 2 ≤ d := by omega
    rw [prod_one_add_root_of_unity hd2 hprim_r] at hshift
    split_ifs at hshift with hev
    · have hnot_odd : ¬ Odd d := Nat.not_odd_iff_even.mpr hev
      split_ifs with hodd'
      · exact absurd hodd' hnot_odd
      · rw [zero_pow hg_pos.ne'] at hshift
        linear_combination hshift / 2
    · have hodd_d : Odd d := Nat.not_even_iff_odd.mp hev
      split_ifs with hodd'
      · have h2g : (2 : ℂ) ^ g = 2 * (2 : ℂ) ^ (g - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hg_pos, pow_succ']
        rw [h2g] at hshift
        simp only [Complex.ofReal_pow, Complex.ofReal_ofNat]
        linear_combination hshift / 2
      · exact absurd hodd_d hodd'

/-- **Section 3.2, item 2 (repaired upper bound, `main.tex:193–195`)**: Among all binary VT codes
of length $n$, $VT_0(n)$ achieves the maximum cardinality: $|VT_a(n)| \le |VT_0(n)|$. -/
theorem card_vtCode_le_zero (n : ℕ) (a : ZMod (n + 1)) :
    (vtCodeFinset n a).card ≤ (vtCodeFinset n 0).card := by
  have ha := congrArg Complex.re (fourier_vtCode_formula a)
  have h0 := congrArg Complex.re (fourier_vtCode_formula (0 : ZMod (n + 1)))
  have ha_lhs : (((n + 1 : ℂ) * ((vtCodeFinset n a).card : ℂ))).re =
      ((n : ℝ) + 1) * ((vtCodeFinset n a).card : ℝ) := by simp
  have h0_lhs : (((n + 1 : ℂ) * ((vtCodeFinset n 0).card : ℂ))).re =
      ((n : ℝ) + 1) * ((vtCodeFinset n 0).card : ℝ) := by simp
  rw [ha_lhs, Complex.re_sum] at ha
  rw [h0_lhs, Complex.re_sum] at h0
  have hle :
      ∑ r ∈ Finset.range (n + 1),
        ((primRoot (n + 1)) ^ (r * ((n + 1 - a.val) % (n + 1))) *
          ∏ j : Fin n, (1 + (primRoot (n + 1)) ^ (r * (j.val + 1)))).re ≤
      ∑ r ∈ Finset.range (n + 1),
        ((primRoot (n + 1)) ^ (r * ((n + 1 - (0 : ZMod (n + 1)).val) % (n + 1))) *
          ∏ j : Fin n, (1 + (primRoot (n + 1)) ^ (r * (j.val + 1)))).re := by
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [exact_prod_vt_formula n r]
    dsimp only
    simp only [ZMod.val_zero, Nat.sub_zero, Nat.mod_self, mul_zero, pow_zero, one_mul]
    split_ifs with hodd
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have hre_le : ((primRoot (n + 1)) ^ (r * ((n + 1 - a.val) % (n + 1)))).re ≤ 1 := by
        have hnorm : ‖(primRoot (n + 1)) ^ (r * ((n + 1 - a.val) % (n + 1)))‖ = 1 := by
          rw [norm_pow, norm_primRoot, one_pow]
        exact (Complex.re_le_norm _).trans hnorm.le
      have hpow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ ((n + 1) / ((n + 1) / Nat.gcd r (n + 1)) - 1) :=
        pow_nonneg (by norm_num) _
      nlinarith
    · simp
  have hreal : ((n : ℝ) + 1) * ((vtCodeFinset n a).card : ℝ) ≤
      ((n : ℝ) + 1) * ((vtCodeFinset n 0).card : ℝ) := by
    rw [ha, h0]
    exact hle
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact Nat.cast_le.mp (le_of_mul_le_mul_left hreal hpos)

end Papers.arxiv_1906_07887

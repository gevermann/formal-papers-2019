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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_1906_07887.VTCodes
public import Papers.arxiv_1906_07887.VTRateAndBounds

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Fourier and Ramanujan-Sum Divisor Expansion of Binary VT Code Cardinalities

This module establishes the discrete Fourier product identity and Ramanujan-sum divisor expansion
for $(n + 1)|VT_a(n)|$ (`fourier_vtCode_divisor_sum`) together with the elementary Ramanujan-sum
identities used in Section 3.2, item 2 (`main.tex:193–195`) of Kedar Tatwawadi and Shubham Chandak,
*Tutorial on algebraic deletion correction codes* (`arXiv:1906.07887v1`).

## Main declarations

* `vtPrimRoot`, `isPrimitiveRoot_vtPrimRoot`: canonical primitive $N$-th root of unity
  $\exp(2\pi i / N)$.
* `fourier_vtCode_formula`: discrete Fourier expansion of $(n + 1)|VT_a(n)|$.
* `ramanujan_sum_coprime_eq`, `ramanujan_sum_prime_eq`, `ramanujan_sum_prime_one`: Ramanujan-sum
  evaluations for coprime residues and prime moduli.
* `fourier_vtCode_divisor_sum`: divisor-sum expansion
  $(n + 1)|VT_a(n)| = \sum_{d \mid n+1,\, d\text{ odd}} 2^{(n+1)/d - 1} c_d(-a)$.

## Source correspondence

* `main.tex`:
  * Section 3.2, item 2 (lines 193–195): helper expansion for `card_vtCode_one_le`.
-/

public section

namespace Papers.arxiv_1906_07887

/-- Canonical primitive $N$-th root of unity $\exp(2\pi i / N)$ used in the Fourier expansion of
VT code sizes. -/
noncomputable def vtPrimRoot (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

theorem vtPrimRoot_def (N : ℕ) :
    vtPrimRoot N = Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) := by
  rfl

theorem norm_vtPrimRoot (N : ℕ) : ‖vtPrimRoot N‖ = 1 := by
  have harg :
      (2 * Real.pi * Complex.I / (N : ℂ)) = ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [vtPrimRoot, harg, Complex.norm_exp_ofReal_mul_I]

theorem isPrimitiveRoot_vtPrimRoot {N : ℕ} (hN : N ≠ 0) :
    IsPrimitiveRoot (vtPrimRoot N) N :=
  Complex.isPrimitiveRoot_exp N hN

theorem exists_mul_mod_eq_one {a d : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime a d) :
    ∃ inv : ℕ, (a * inv) % d = 1 := by
  have : NeZero d := ⟨by omega⟩
  let u : (ZMod d)ˣ := ZMod.unitOfCoprime a hcop
  refine ⟨(u⁻¹ : (ZMod d)ˣ).val.val, ?_⟩
  have hu : (u : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d) = 1 := Units.mul_inv u
  have hval := congrArg ZMod.val hu
  rw [ZMod.val_mul, ZMod.val_one'' (by omega), ZMod.coe_unitOfCoprime, ZMod.val_natCast,
    Nat.mod_mul_mod] at hval
  exact hval

theorem coprime_of_mul_mod_eq_one {a inv d : ℕ} (h : (a * inv) % d = 1) :
    Nat.Coprime inv d := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hdvd1 : Nat.gcd inv d ∣ a * inv := dvd_mul_of_dvd_right (Nat.gcd_dvd_left inv d) a
  have hdvd2 : Nat.gcd inv d ∣ d := Nat.gcd_dvd_right inv d
  have hdvd_mod : Nat.gcd inv d ∣ (a * inv) % d := (Nat.dvd_mod_iff hdvd2).mpr hdvd1
  rw [h] at hdvd_mod
  exact Nat.eq_one_of_dvd_one hdvd_mod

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
      obtain ⟨inv2, hinv2⟩ := exists_mul_mod_eq_one hd hcop2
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
        have h1 : k₁ % d = k₂ % d := Nat.ModEq.cancel_left_of_coprime hcop2.symm heq
        rw [Nat.mod_eq_of_lt hk₁.2, Nat.mod_eq_of_lt hk₂.2] at h1
        exact h1
      · intro v hv
        rw [Finset.mem_Ico] at hv
        refine ⟨(v * inv2) % d, Finset.mem_Ico.mpr ⟨?_, Nat.mod_lt _ (by omega)⟩, ?_⟩
        · by_contra h0
          have hdvd : d ∣ v * inv2 := Nat.dvd_of_mod_eq_zero (by omega)
          have hcop_inv : Nat.Coprime inv2 d := coprime_of_mul_mod_eq_one hinv2
          have hdv : d ∣ v := hcop_inv.symm.dvd_of_dvd_mul_right hdvd
          have hle := Nat.le_of_dvd (by omega) hdv
          omega
        · have h1 : (2 * ((v * inv2) % d)) % d = ((2 * inv2) * v) % d := by
            rw [Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod,
              show 2 * (v * inv2) = (2 * inv2) * v by ring]
          rw [h1, Nat.mul_mod, hinv2, Nat.mul_mod_mod, one_mul, Nat.mod_eq_of_lt hv.2]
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

/-- Discrete Fourier product identity for $(n + 1)|VT_a(n)|$. -/
theorem fourier_vtCode_formula {n : ℕ} (a : ZMod (n + 1)) :
    ((n + 1 : ℂ) * ((vtCodeFinset n a).card : ℂ)) =
      ∑ r ∈ Finset.range (n + 1),
        (vtPrimRoot (n + 1)) ^ (r * ((n + 1 - a.val) % (n + 1))) *
          ∏ j : Fin n, (1 + (vtPrimRoot (n + 1)) ^ (r * (j.val + 1))) := by
  have hN0 : n + 1 ≠ 0 := Nat.succ_ne_zero n
  have hprim := isPrimitiveRoot_vtPrimRoot hN0
  have horth : ∀ x : Fin n → ZMod 2,
      (∑ r ∈ Finset.range (n + 1),
        (vtPrimRoot (n + 1)) ^ (r * ((TauCeti.vtSyndrome 1 x + (n + 1 - a.val)) % (n + 1)))) =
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
      have hterm : ∀ r ∈ Finset.range (n + 1), (vtPrimRoot (n + 1)) ^ (r * m) = 1 := by
        intro r _
        simp [hm0]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one, Nat.cast_add, Nat.cast_one]
    · have hm0 : m ≠ 0 := fun h ↦ hxeq (hm_iff.mp h)
      have hne1 : (vtPrimRoot (n + 1)) ^ m ≠ 1 := by
        intro h1
        have hdvd := hprim.dvd_of_pow_eq_one m h1
        exact hm0 (Nat.eq_zero_of_dvd_of_lt hdvd hm_lt)
      have hcomm : (∑ r ∈ Finset.range (n + 1), (vtPrimRoot (n + 1)) ^ (r * m)) =
          ∑ r ∈ Finset.range (n + 1), ((vtPrimRoot (n + 1)) ^ m) ^ r := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [mul_comm, pow_mul]
      rw [hcomm, geom_sum_eq hne1, ← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow,
        sub_self, zero_div]
  have hcard_sum :
      ((n + 1 : ℂ) * ((vtCodeFinset n a).card : ℂ)) =
      ∑ x : Fin n → ZMod 2,
        ∑ r ∈ Finset.range (n + 1),
          (vtPrimRoot (n + 1)) ^ (r * ((TauCeti.vtSyndrome 1 x + (n + 1 - a.val)) % (n + 1))) := by
    simp_rw [horth, ← Finset.sum_filter, ← vtCodeFinset_def, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
  rw [hcard_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hpow_N : ∀ k : ℕ,
      (vtPrimRoot (n + 1)) ^ (r * (k % (n + 1))) = (vtPrimRoot (n + 1)) ^ (r * k) := by
    intro k
    have hmod := Nat.mod_add_div k (n + 1)
    have hmul : r * k = r * (k % (n + 1)) + (n + 1) * (r * (k / (n + 1))) := by
      calc
        r * k = r * (k % (n + 1) + (n + 1) * (k / (n + 1))) := by rw [hmod]
        _ = r * (k % (n + 1)) + (n + 1) * (r * (k / (n + 1))) := by ring
    rw [hmul, pow_add]
    have h1 : (vtPrimRoot (n + 1)) ^ ((n + 1) * (r * (k / (n + 1)))) = 1 := by
      rw [pow_mul, hprim.pow_eq_one, one_pow]
    rw [h1, mul_one]
  have hmod_pow : ∀ x : Fin n → ZMod 2,
      (vtPrimRoot (n + 1)) ^ (r * ((TauCeti.vtSyndrome 1 x + (n + 1 - a.val)) % (n + 1))) =
      (vtPrimRoot (n + 1)) ^ (r * ((n + 1 - a.val) % (n + 1))) *
        ∏ j : Fin n,
          (if (x j).val = 1 then (vtPrimRoot (n + 1)) ^ (r * (j.val + 1)) else 1) := by
    intro x
    rw [hpow_N (TauCeti.vtSyndrome 1 x + (n + 1 - a.val)), hpow_N (n + 1 - a.val),
      mul_add, pow_add, mul_comm ((vtPrimRoot (n + 1)) ^ (r * (n + 1 - a.val)))]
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
      (∏ j : Fin n, (1 + (vtPrimRoot (n + 1)) ^ (r * (j.val + 1)))) =
      ∏ j : Fin n, ∑ y : ZMod 2,
        (if y.val = 1 then (vtPrimRoot (n + 1)) ^ (r * (j.val + 1)) else 1) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have huniv2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    have h1v : (1 : ZMod 2).val = 1 := by decide
    rw [huniv2, Finset.sum_pair (by decide)]
    simp [h1v]
  rw [hpi, Fintype.prod_sum]

private lemma exact_prod_vt_formula (n r : ℕ) :
    (∏ j : Fin n, (1 + (vtPrimRoot (n + 1)) ^ (r * (j.val + 1)))) =
      let d := (n + 1) / Nat.gcd r (n + 1)
      if Odd d then Complex.ofReal ((2 : ℝ) ^ ((n + 1) / d - 1)) else 0 := by
  have hN0 : n + 1 ≠ 0 := Nat.succ_ne_zero n
  have hprim := isPrimitiveRoot_vtPrimRoot hN0
  let g := Nat.gcd r (n + 1)
  let d := (n + 1) / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right r (Nat.succ_pos n)
  have hgd : g * d = n + 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right r (n + 1))
  have hd_pos : 0 < d :=
    Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) (Nat.gcd_dvd_right r (n + 1))) hg_pos
  have hN_div_d : (n + 1) / d = g := by
    rw [← hgd, Nat.mul_div_cancel _ hd_pos]
  have hprim_r : IsPrimitiveRoot ((vtPrimRoot (n + 1)) ^ r) d := by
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
      2 * (∏ j : Fin n, (1 + (vtPrimRoot (n + 1)) ^ (r * (j.val + 1)))) =
      ∏ k ∈ Finset.range (n + 1), (1 + ((vtPrimRoot (n + 1)) ^ r) ^ k) := by
    rw [Finset.prod_range_succ']
    have h0 : 1 + ((vtPrimRoot (n + 1)) ^ r) ^ 0 = 2 := by norm_num
    rw [h0, mul_comm]
    congr 1
    rw [← Fin.prod_univ_eq_prod_range
      (fun k ↦ 1 + ((vtPrimRoot (n + 1)) ^ r) ^ (k + 1))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← pow_mul]
  have hrange :
      ∏ k ∈ Finset.range (n + 1), (1 + ((vtPrimRoot (n + 1)) ^ r) ^ k) =
      (∏ k ∈ Finset.range d, (1 + ((vtPrimRoot (n + 1)) ^ r) ^ k)) ^ g := by
    have hgd' : Finset.range (n + 1) = Finset.range (g * d) := congrArg Finset.range hgd.symm
    rw [hgd']
    exact prod_range_mul_one_add hprim_r.pow_eq_one
  rw [hrange] at hshift
  dsimp only
  rw [hN_div_d]
  by_cases hd1 : d = 1
  · have hodd1 : Odd d := by simp [hd1]
    split_ifs with hodd'
    · have hpr1 : (∏ k ∈ Finset.range d, (1 + ((vtPrimRoot (n + 1)) ^ r) ^ k)) = 2 := by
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

/-- Invariance of the Ramanujan sum $c_d(-a)$ across residues $a$ coprime to $d$. -/
theorem ramanujan_sum_coprime_eq {d a : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime a d) :
    (∑ u ∈ (Finset.range d).filter (fun u ↦ Nat.Coprime u d),
      (vtPrimRoot d) ^ (u * ((d - a % d) % d))) =
    ∑ u ∈ (Finset.range d).filter (fun u ↦ Nat.Coprime u d),
      (vtPrimRoot d) ^ (u * ((d - 1 % d) % d)) := by
  have hprim := isPrimitiveRoot_vtPrimRoot (by omega : d ≠ 0)
  have hpow_mod : ∀ k : ℕ, (vtPrimRoot d) ^ (k % d) = (vtPrimRoot d) ^ k := by
    intro k
    have hmod := Nat.mod_add_div k d
    conv_rhs => rw [← hmod, pow_add, pow_mul, hprim.pow_eq_one, one_pow, mul_one]
  have hneg_a : ∀ u : ℕ,
      (vtPrimRoot d) ^ (u * ((d - a % d) % d)) =
        (vtPrimRoot d) ^ ((u * a) * ((d - 1 % d) % d)) := by
    intro u
    rw [← hpow_mod (u * ((d - a % d) % d)), ← hpow_mod ((u * a) * ((d - 1 % d) % d))]
    congr 1
    have hmod_eq : (u * ((d - a % d) % d)) % d = ((u * a) * ((d - 1 % d) % d)) % d := by
      have hz : ((u * ((d - a % d) % d) : ℕ) : ZMod d) =
          (((u * a) * ((d - 1 % d) % d) : ℕ) : ZMod d) := by
        push_cast
        have ha_lt : a % d < d := Nat.mod_lt a (by omega)
        have h1_lt : 1 % d < d := Nat.mod_lt 1 (by omega)
        rw [ZMod.natCast_mod, Nat.cast_sub ha_lt.le, ZMod.natCast_self, zero_sub,
          ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_sub h1_lt.le, ZMod.natCast_self, zero_sub,
          ZMod.natCast_mod, Nat.cast_one]
        ring
      have : NeZero d := ⟨by omega⟩
      have hval := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_natCast] at hval
      exact hval
    exact hmod_eq
  simp_rw [hneg_a]
  obtain ⟨inv, hinv⟩ := exists_mul_mod_eq_one hd hcop
  refine Finset.sum_bij (fun u _ ↦ (u * a) % d) ?_ ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter, Finset.mem_range] at hu ⊢
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    obtain ⟨inv_u, hinv_u⟩ := exists_mul_mod_eq_one hd hu.2
    refine coprime_of_mul_mod_eq_one (a := inv * inv_u) (inv := (u * a) % d) ?_
    rw [Nat.mul_mod (inv * inv_u), Nat.mod_mod, ← Nat.mul_mod,
      show inv * inv_u * (u * a) = (a * inv) * (u * inv_u) by ring,
      Nat.mul_mod, hinv, hinv_u, one_mul, Nat.mod_eq_of_lt (by omega : 1 < d)]
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at hu₁ hu₂
    have h1 : u₁ % d = u₂ % d := Nat.ModEq.cancel_right_of_coprime hcop.symm heq
    rw [Nat.mod_eq_of_lt hu₁.1, Nat.mod_eq_of_lt hu₂.1] at h1
    exact h1
  · intro v hv
    rw [Finset.mem_filter, Finset.mem_range] at hv
    refine ⟨(v * inv) % d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.mod_lt _ (by omega)), ?_⟩, ?_⟩
    · obtain ⟨inv_v, hinv_v⟩ := exists_mul_mod_eq_one hd hv.2
      refine coprime_of_mul_mod_eq_one (a := a * inv_v) (inv := (v * inv) % d) ?_
      rw [Nat.mul_mod (a * inv_v), Nat.mod_mod, ← Nat.mul_mod,
        show a * inv_v * (v * inv) = (a * inv) * (v * inv_v) by ring,
        Nat.mul_mod, hinv, hinv_v, one_mul, Nat.mod_eq_of_lt (by omega : 1 < d)]
    · have h1 : (((v * inv) % d) * a) % d = ((a * inv) * v) % d := by
        rw [Nat.mul_mod _ a, Nat.mod_mod, ← Nat.mul_mod, show v * inv * a = (a * inv) * v by ring]
      rw [h1, Nat.mul_mod, hinv, Nat.mul_mod_mod, one_mul, Nat.mod_eq_of_lt hv.1]
  · intro u _
    rw [← hpow_mod (((u * a) % d) * ((d - 1 % d) % d)), Nat.mod_mul_mod,
      hpow_mod ((u * a) * ((d - 1 % d) % d))]

/-- For prime $p \mid a$, the Ramanujan sum $c_p(-a)$ equals $p - 1$. -/
theorem ramanujan_sum_prime_eq {p a : ℕ} (hp : Nat.Prime p) (hpa : p ∣ a) :
    (∑ u ∈ (Finset.range p).filter (fun u ↦ Nat.Coprime u p),
      (vtPrimRoot p) ^ (u * ((p - a % p) % p))) = (p - 1 : ℂ) := by
  have ha0 : a % p = 0 := Nat.mod_eq_zero_of_dvd hpa
  have hterm : ∀ u ∈ (Finset.range p).filter (fun u ↦ Nat.Coprime u p),
      (vtPrimRoot p) ^ (u * ((p - a % p) % p)) = 1 := by
    intro u _
    simp [ha0]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hphi : ((Finset.range p).filter (fun u ↦ Nat.Coprime u p)).card = p - 1 := by
    have hcomm : (Finset.range p).filter (fun u ↦ Nat.Coprime u p) =
        (Finset.range p).filter (fun u ↦ Nat.Coprime p u) := by
      ext u
      simp [Nat.coprime_comm]
    rw [hcomm, ← Nat.totient_eq_card_coprime, Nat.totient_prime hp]
  rw [hphi, Nat.cast_sub hp.one_lt.le, Nat.cast_one]

/-- For prime $p$, the Ramanujan sum $c_p(-1)$ equals $-1$. -/
theorem ramanujan_sum_prime_one {p : ℕ} (hp : Nat.Prime p) :
    (∑ u ∈ (Finset.range p).filter (fun u ↦ Nat.Coprime u p),
      (vtPrimRoot p) ^ (u * ((p - 1 % p) % p))) = -1 := by
  have hprim := isPrimitiveRoot_vtPrimRoot hp.ne_zero
  have hfilt : (Finset.range p).filter (fun u ↦ Nat.Coprime u p) =
      (Finset.range p).erase 0 := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hu, hcop⟩
      refine ⟨?_, hu⟩
      rintro rfl
      rw [Nat.coprime_zero_left] at hcop
      exact hp.ne_one hcop
    · rintro ⟨hu0, hu⟩
      exact ⟨hu, (hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hu0) hu)).symm⟩
  rw [hfilt]
  have h1mod : (p - 1 % p) % p = p - 1 := by
    have h1 : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
    have hlt : p - 1 < p := Nat.sub_lt hp.pos zero_lt_one
    rw [h1, Nat.mod_eq_of_lt hlt]
  simp_rw [h1mod]
  have hsum_all : (∑ u ∈ Finset.range p, (vtPrimRoot p) ^ (u * (p - 1))) = 0 := by
    have hne1 : (vtPrimRoot p) ^ (p - 1) ≠ 1 := by
      intro h1
      have hdvd := hprim.dvd_of_pow_eq_one (p - 1) h1
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hdvd
      have : p - 1 < p := Nat.sub_lt hp.pos zero_lt_one
      omega
    have hcomm : (∑ u ∈ Finset.range p, (vtPrimRoot p) ^ (u * (p - 1))) =
        ∑ u ∈ Finset.range p, ((vtPrimRoot p) ^ (p - 1)) ^ u := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [mul_comm, pow_mul]
    rw [hcomm, geom_sum_eq hne1, ← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow,
      sub_self, zero_div]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp.pos)] at hsum_all
  simp only [zero_mul, pow_zero] at hsum_all
  linear_combination hsum_all

/-- Ramanujan-sum odd-divisor expansion for $(n + 1)|VT_a(n)|$. -/
theorem fourier_vtCode_divisor_sum (n : ℕ) (a : ZMod (n + 1)) :
    ((n + 1 : ℝ) * ((vtCodeFinset n a).card : ℝ)) =
      ∑ d ∈ (n + 1).divisors,
        if Odd d then
          (2 : ℝ) ^ ((n + 1) / d - 1) *
            (∑ u ∈ (Finset.range d).filter (fun u ↦ Nat.Coprime u d),
              ((vtPrimRoot d) ^ (u * ((d - a.val % d) % d))).re)
        else 0 := by
  have hre := congrArg Complex.re (fourier_vtCode_formula a)
  have hlhs : (((n + 1 : ℂ) * ((vtCodeFinset n a).card : ℂ))).re =
      ((n + 1 : ℝ) * ((vtCodeFinset n a).card : ℝ)) := by simp
  rw [hlhs, Complex.re_sum] at hre
  rw [hre]
  have hfib :
      (∑ r ∈ Finset.range (n + 1),
        ((vtPrimRoot (n + 1)) ^ (r * ((n + 1 - a.val) % (n + 1))) *
          ∏ j : Fin n, (1 + (vtPrimRoot (n + 1)) ^ (r * (j.val + 1)))).re) =
      ∑ d ∈ (n + 1).divisors,
        ∑ r ∈ (Finset.range (n + 1)).filter (fun r ↦ (n + 1) / Nat.gcd r (n + 1) = d),
          ((vtPrimRoot (n + 1)) ^ (r * ((n + 1 - a.val) % (n + 1))) *
            ∏ j : Fin n, (1 + (vtPrimRoot (n + 1)) ^ (r * (j.val + 1)))).re := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext r
      simp only [Finset.mem_range, Finset.mem_biUnion, Nat.mem_divisors, Finset.mem_filter]
      constructor
      · intro hr
        refine ⟨(n + 1) / Nat.gcd r (n + 1),
          ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right r (n + 1)), Nat.succ_ne_zero n⟩, hr, rfl⟩
      · rintro ⟨_, _, hr, _⟩
        exact hr
    · intro d₁ _ d₂ _ hne
      rw [Function.onFun, Finset.disjoint_filter]
      intro r _ h1 h2
      exact hne (h1.symm.trans h2)
  rw [hfib]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Nat.mem_divisors] at hd
  rcases hd with ⟨hdvd, _⟩
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos n)
  let g := (n + 1) / d
  have hgd : g * d = n + 1 := Nat.div_mul_cancel hdvd
  have hg_pos : 0 < g := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hdvd) hd_pos
  have hprim := isPrimitiveRoot_vtPrimRoot (Nat.succ_ne_zero n)
  have hterm :
      ∀ r ∈ (Finset.range (n + 1)).filter (fun r ↦ (n + 1) / Nat.gcd r (n + 1) = d),
        ((vtPrimRoot (n + 1)) ^ (r * ((n + 1 - a.val) % (n + 1))) *
          ∏ j : Fin n, (1 + (vtPrimRoot (n + 1)) ^ (r * (j.val + 1)))).re =
        if Odd d then
          (2 : ℝ) ^ ((n + 1) / d - 1) *
            ((vtPrimRoot (n + 1)) ^ (r * ((n + 1 - a.val) % (n + 1)))).re
        else 0 := by
    intro r hr
    rw [Finset.mem_filter] at hr
    rw [exact_prod_vt_formula n r]
    dsimp only
    rw [hr.2]
    split_ifs with hodd
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_comm]
      ring
    · simp
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hodd
  · rw [← Finset.mul_sum]
    congr 1
    symm
    refine Finset.sum_bij (fun u _ ↦ u * g) ?_ ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter, Finset.mem_range] at hu ⊢
      have hug_lt : u * g < n + 1 := by
        rw [← hgd, mul_comm g d]
        exact Nat.mul_lt_mul_of_pos_right hu.1 hg_pos
      have hgcd_ug : Nat.gcd (u * g) (n + 1) = g := by
        rw [← hgd, mul_comm g d, Nat.gcd_mul_right, hu.2.gcd_eq_one, one_mul]
      exact ⟨hug_lt, by rw [hgcd_ug, ← hgd, Nat.mul_div_cancel_left d hg_pos]⟩
    · intro u₁ _ u₂ _ heq
      exact Nat.eq_of_mul_eq_mul_right hg_pos heq
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      have hgcd_r : Nat.gcd r (n + 1) = g := by
        have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_right r (n + 1))
        rw [hr.2] at hmul
        have hmul' : d * Nat.gcd r (n + 1) = d * g := by linarith [hgd]
        exact Nat.eq_of_mul_eq_mul_left hd_pos hmul'
      have hg_dvd_r : g ∣ r := hgcd_r ▸ Nat.gcd_dvd_left r (n + 1)
      obtain ⟨u, rfl⟩ := hg_dvd_r
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, mul_comm u g⟩
      · rw [← hgd] at hr
        exact Nat.lt_of_mul_lt_mul_left hr.1
      · rw [← hgd, mul_comm g u, mul_comm g d, Nat.gcd_mul_right] at hgcd_r
        exact Nat.coprime_iff_gcd_eq_one.mpr
          (Nat.eq_of_mul_eq_mul_right hg_pos (hgcd_r.trans (one_mul g).symm))
    · intro u _
      congr 1
      have hexp : (vtPrimRoot (n + 1)) ^ (u * g) = (vtPrimRoot d) ^ u := by
        simp only [vtPrimRoot, ← Complex.exp_nat_mul]
        congr 1
        have hg_ne : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
        have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        have hgd_c : ((n : ℂ) + 1) = (g : ℂ) * (d : ℂ) := by exact_mod_cast hgd.symm
        have hdiv_eq : ((u : ℂ) * (g : ℂ)) * (2 * Real.pi * Complex.I / ((g : ℂ) * (d : ℂ))) =
            (u : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ)) := by
          field_simp [hg_ne, hd_ne]
        push_cast
        rw [hgd_c]
        exact hdiv_eq
      have hprim_d := isPrimitiveRoot_vtPrimRoot hd_pos.ne_zero
      have hpow_mod_d : ∀ k : ℕ, (vtPrimRoot d) ^ (k % d) = (vtPrimRoot d) ^ k := by
        intro k
        have hmod := Nat.mod_add_div k d
        conv_rhs => rw [← hmod, pow_add, pow_mul, hprim_d.pow_eq_one, one_pow, mul_one]
      have h1 : (vtPrimRoot (n + 1)) ^ (u * g * ((n + 1 - a.val) % (n + 1))) =
          (vtPrimRoot d) ^ (u * (n + 1 - a.val)) := by
        rw [pow_mul, hexp, ← pow_mul, ← hpow_mod_d (u * ((n + 1 - a.val) % (n + 1))),
          ← hpow_mod_d (u * (n + 1 - a.val))]
        congr 1
        have hz : ((u * ((n + 1 - a.val) % (n + 1)) : ℕ) : ZMod d) =
            ((u * (n + 1 - a.val) : ℕ) : ZMod d) := by
          push_cast
          have hmod_z : (((n + 1 - a.val) % (n + 1) : ℕ) : ZMod d) =
              ((n + 1 - a.val : ℕ) : ZMod d) := by
            have hN_d : ((n : ZMod d) + 1) = 0 := by
              exact_mod_cast (ZMod.natCast_eq_zero_iff (n + 1) d).mpr hdvd
            have hdiv := Nat.mod_add_div (n + 1 - a.val) (n + 1)
            have hzdiv := congrArg (fun k : ℕ ↦ (k : ZMod d)) hdiv
            push_cast at hzdiv
            rw [hN_d, zero_mul, add_zero] at hzdiv
            exact hzdiv
          rw [hmod_z]
        have : NeZero d := ⟨hd_pos.ne'⟩
        have hval := congrArg ZMod.val hz
        rw [ZMod.val_natCast, ZMod.val_natCast] at hval
        exact hval
      have h2 : (vtPrimRoot d) ^ (u * ((d - a.val % d) % d)) =
          (vtPrimRoot d) ^ (u * (n + 1 - a.val)) := by
        rw [← hpow_mod_d (u * ((d - a.val % d) % d)), ← hpow_mod_d (u * (n + 1 - a.val))]
        congr 1
        have hz : ((u * ((d - a.val % d) % d) : ℕ) : ZMod d) =
            ((u * (n + 1 - a.val) : ℕ) : ZMod d) := by
          push_cast
          have ha_lt : a.val < n + 1 := ZMod.val_lt a
          have ham_lt : a.val % d < d := Nat.mod_lt _ hd_pos
          have hN_d : ((n + 1 : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
          rw [ZMod.natCast_mod, Nat.cast_sub ham_lt.le, ZMod.natCast_self, zero_sub,
            ZMod.natCast_mod, Nat.cast_sub ha_lt.le, hN_d, zero_sub]
        have : NeZero d := ⟨hd_pos.ne'⟩
        have hval := congrArg ZMod.val hz
        rw [ZMod.val_natCast, ZMod.val_natCast] at hval
        exact hval
      rw [h2, ← h1]
  · simp

end Papers.arxiv_1906_07887

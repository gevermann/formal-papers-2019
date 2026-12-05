module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Dular, "Cycles of Sums of Integers",
   arXiv:1905.01765, https://arxiv.org/abs/1905.01765. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorization.Basic
public import Papers.arxiv_1905_01765.Basic
public import Papers.arxiv_1905_01765.PrimePowerLifting
public import Papers.arxiv_1905_01765.WieferichAndBinomial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inseparable Prime-Power Periods and the Main Multiplicativity Theorem

This module formalizes the inseparable base cases (Proposition 5.9), the prime-power period
theorem (Theorem 5.10), and the main prime-factorization period theorem (unnumbered Introduction
Theorem and Theorem 5.11) of Bruno Dular's *Cycles of Sums of Integers* (`arXiv:1905.01765v2`,
May 2020, *The Fibonacci Quarterly*, vol. 58 no. 2, 126–139), building on the lifting results of
`Papers.arxiv_1905_01765.PrimePowerLifting`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero custom axioms.

## Main declarations

- `prop_base_case_one_mul`, `prop_base_case_two_mul`, `prop_base_case_three_mul`,
  `prop_base_case_one`, `prop_base_case_two`, `prop_base_case_three`: extraction of `p ^ v_p(n)`
  from the tuple length `n` modulo `p`, `p ^ 2`, and `p ^ 3`.
- `thm_power_primes`: for odd non-Wieferich primes `p` and `k ≥ 1`,
  `P(p ^ k, n) = p ^ (k - 1) * P(p, n)` for all `n > 0`.
- `thm_main`, `thm_main_prod`, `period_fifteen_four`, `period_forty_five_four`: exact formula for
  `P(m, n)` whenever all prime factors of `m` are odd and non-Wieferich, instantiated on
  composite non-Wieferich benchmarks (`m = 15`, `m = 45`).

## Source correspondence

- `main.tex` (Proposition 5.9): `prop_base_case_one`, `prop_base_case_two`,
  `prop_base_case_three`, `prop_base_case_one_mul`, `prop_base_case_two_mul`,
  `prop_base_case_three_mul`.
- `main.tex` (Theorem 5.10): `thm_power_primes`.
- `main.tex` (unnumbered Introduction Theorem and Theorem 5.11): `thm_main`, `thm_main_prod`.
-/

public section

namespace Papers.arxiv_1905_01765

/-! ### 1. Subtuple Extraction and the Inseparable Base Cases (Proposition 5.9) -/

private theorem period_congr_right {m n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (h : n₁ = n₂) :
    period m n₁ = period m n₂ := by
  subst h
  rfl

private def strideIdx (d M : ℕ) [NeZero d] (j : Fin M) : Fin (d * M) :=
  ⟨d * j.val, Nat.mul_lt_mul_of_pos_left j.isLt (NeZero.pos d)⟩

private def subtupleMap (m d M : ℕ) [NeZero d] :
    (Fin (d * M) → ZMod m) →ₗ[ZMod m] (Fin M → ZMod m) where
  toFun a j := a (strideIdx d M j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem subtupleMap_apply (m d M : ℕ) [NeZero d]
    (a : Fin (d * M) → ZMod m) (j : Fin M) :
    subtupleMap m d M a j = a (strideIdx d M j) :=
  rfl

private theorem subtupleMap_basicTuple (m d M : ℕ) [NeZero d] [NeZero M] :
    subtupleMap m d M (basicTuple m (d * M)) = basicTuple m M := by
  ext j
  rw [subtupleMap_apply, basicTuple_apply, basicTuple_apply]
  have hd : 0 < d := NeZero.pos d
  have hj0 : strideIdx d M j = 0 ↔ j = 0 := by
    rw [Fin.ext_iff, Fin.ext_iff]
    change d * j.val = 0 ↔ j.val = 0
    simp [hd.ne']
  simp [hj0]

private theorem strideIdx_add_ofNat_mul (d M : ℕ) [NeZero d] [NeZero M] (j : Fin M) (c : ℕ) :
    strideIdx d M j + Fin.ofNat (d * M) (d * c) = strideIdx d M (j + Fin.ofNat M c) := by
  open Fin.NatCast in
  apply Fin.ext
  simp only [strideIdx, Fin.ofNat_eq_cast, Fin.val_add, Fin.val_natCast, Nat.add_mod_mod]
  rw [← mul_add, Nat.mul_mod_mul_left]

private def IsSupportedOnMultiples (m d M : ℕ)
    (a : Fin (d * M) → ZMod m) : Prop :=
  ∀ i : Fin (d * M), ¬ d ∣ i.val → a i = 0

private theorem isSupportedOnMultiples_basicTuple (m d M : ℕ) [NeZero d] [NeZero M] :
    IsSupportedOnMultiples m d M (basicTuple m (d * M)) := by
  intro i hi
  have hi0 : i ≠ 0 := fun h => hi (by simp [h])
  exact basicTuple_of_ne_zero m (d * M) hi0

private theorem eq_of_isSupportedOnMultiples {m d M : ℕ} [NeZero d]
    {a b : Fin (d * M) → ZMod m}
    (ha : IsSupportedOnMultiples m d M a) (hb : IsSupportedOnMultiples m d M b)
    (hsub : subtupleMap m d M a = subtupleMap m d M b) :
    a = b := by
  ext i
  by_cases hdi : d ∣ i.val
  · obtain ⟨q, hq⟩ := hdi
    have hq_lt : q < M := by
      have hi_lt : d * q < d * M := hq ▸ i.isLt
      exact lt_of_mul_lt_mul_left' hi_lt
    have hi_eq : i = strideIdx d M ⟨q, hq_lt⟩ := Fin.ext hq
    rw [hi_eq]
    exact congr_fun hsub ⟨q, hq_lt⟩
  · rw [ha i hdi, hb i hdi]

private theorem iterate_stride_formula {m d M E' : ℕ} [NeZero d] [NeZero M]
    (hvan : ∀ j ≤ d * E', ¬ d ∣ j → ((d * E').choose j : ZMod m) = 0)
    (hcong : ∀ c ≤ E', ((d * E').choose (d * c) : ZMod m) = (E'.choose c : ZMod m))
    (a : Fin (d * M) → ZMod m) (i : Fin (d * M)) :
    (T m (d * M))^[d * E'] a i =
      ∑ c ∈ Finset.range (E' + 1),
        (E'.choose c : ZMod m) * a (i + Fin.ofNat (d * M) (d * c)) := by
  have hd : 0 < d := NeZero.pos d
  rw [prop_dev]
  let f : ℕ → ℕ := fun c => d * c
  have hf_inj : Function.Injective f := fun c₁ c₂ h => Nat.eq_of_mul_eq_mul_left hd h
  have hsub : (Finset.range (E' + 1)).image f ⊆ Finset.range (d * E' + 1) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨c, hc, rfl⟩
    rw [Finset.mem_range] at hc ⊢
    dsimp [f]
    nlinarith
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun c₁ _ c₂ _ h => hf_inj h)]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.mem_range] at hc
    dsimp [f]
    rw [hcong c (Nat.lt_succ_iff.mp hc)]
  · intro j hj hnot
    rw [Finset.mem_range] at hj
    have hndvd : ¬ d ∣ j := by
      rintro ⟨c, rfl⟩
      apply hnot
      refine Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr ?_, rfl⟩
      have : d * c ≤ d * E' := Nat.lt_succ_iff.mp hj
      exact Nat.lt_succ_of_le (le_of_mul_le_mul_left this hd)
    rw [hvan j (Nat.lt_succ_iff.mp hj) hndvd, zero_mul]

private theorem subtupleMap_iterate_stride {m d M E' : ℕ} [NeZero d] [NeZero M]
    (hvan : ∀ j ≤ d * E', ¬ d ∣ j → ((d * E').choose j : ZMod m) = 0)
    (hcong : ∀ c ≤ E', ((d * E').choose (d * c) : ZMod m) = (E'.choose c : ZMod m))
    (r : ℕ) (a : Fin (d * M) → ZMod m) :
    subtupleMap m d M ((T m (d * M))^[r * (d * E')] a) =
      (T m M)^[r * E'] (subtupleMap m d M a) := by
  induction r generalizing a with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul, Nat.succ_mul, Function.iterate_add_apply, Function.iterate_add_apply, ih]
    congr 1
    ext j
    rw [subtupleMap_apply, iterate_stride_formula hvan hcong, prop_dev]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [strideIdx_add_ofNat_mul, subtupleMap_apply]

private theorem isSupportedOnMultiples_iterate_stride {m d M E' : ℕ} [NeZero d] [NeZero M]
    (hvan : ∀ j ≤ d * E', ¬ d ∣ j → ((d * E').choose j : ZMod m) = 0)
    (hcong : ∀ c ≤ E', ((d * E').choose (d * c) : ZMod m) = (E'.choose c : ZMod m))
    (r : ℕ) {a : Fin (d * M) → ZMod m} (ha : IsSupportedOnMultiples m d M a) :
    IsSupportedOnMultiples m d M ((T m (d * M))^[r * (d * E')] a) := by
  induction r generalizing a with
  | zero => simpa using ha
  | succ r ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply]
    refine ih fun i hi => ?_
    rw [iterate_stride_formula hvan hcong]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hnot : ¬ d ∣ (i + Fin.ofNat (d * M) (d * c)).val := by
      open Fin.NatCast in
      intro hdvd
      simp only [Fin.ofNat_eq_cast, Fin.val_add, Fin.val_natCast, Nat.add_mod_mod] at hdvd
      have hdvd_sum : d ∣ i.val + d * c :=
        (Nat.dvd_mod_iff (dvd_mul_right d M)).mp hdvd
      exact hi ((Nat.dvd_add_left (dvd_mul_right d c)).mp hdvd_sum)
    rw [ha _ hnot, mul_zero]

private theorem period_stride_eq_of_dvd {m d M E' : ℕ} [NeZero d] [NeZero M]
    (hm : 0 < m) (hE' : 0 < E')
    (hvan : ∀ j ≤ d * E', ¬ d ∣ j → ((d * E').choose j : ZMod m) = 0)
    (hcong : ∀ c ≤ E', ((d * E').choose (d * c) : ZMod m) = (E'.choose c : ZMod m))
    (hdvd_sub : E' ∣ period m M)
    (hdvd_big : d * E' ∣ period m (d * M)) :
    period m (d * M) = d * period m M := by
  have hd : 0 < d := NeZero.pos d
  obtain ⟨m', hm'_eq⟩ := hdvd_sub
  have hm'_pos : 0 < m' := Nat.pos_of_mul_pos_left (hm'_eq ▸ period_pos hm)
  obtain ⟨N', hN', hper'⟩ :=
    HasCycleLength.eventually_periodic (hasCycleLength_period (n := M) hm)
  have hstep_big :
      (T m (d * M))^[N' * (d * E') + d * period m M] (basicTuple m (d * M)) =
        (T m (d * M))^[N' * (d * E')] (basicTuple m (d * M)) := by
    have hrew : N' * (d * E') + d * period m M = (N' + m') * (d * E') := by
      rw [hm'_eq]
      ring
    rw [hrew]
    refine eq_of_isSupportedOnMultiples
      (isSupportedOnMultiples_iterate_stride hvan hcong (N' + m')
        (isSupportedOnMultiples_basicTuple m d M))
      (isSupportedOnMultiples_iterate_stride hvan hcong N'
        (isSupportedOnMultiples_basicTuple m d M)) ?_
    rw [subtupleMap_iterate_stride hvan hcong, subtupleMap_iterate_stride hvan hcong,
      subtupleMap_basicTuple, add_mul, mul_comm m' E', ← hm'_eq]
    exact hper' (N' * E') (Nat.le_mul_of_pos_right N' hE')
  have hdvd1 : period m (d * M) ∣ d * period m M := by
    refine period_dvd_of_basic_eventually_periodic hm
      (Nat.mul_pos hd (period_pos hm))
      (Nat.mul_pos hN' (Nat.mul_pos hd hE')) fun k hk => ?_
    calc
      (T m (d * M))^[k + d * period m M] (basicTuple m (d * M))
          = (T m (d * M))^[(k - N' * (d * E')) + (N' * (d * E') + d * period m M)]
              (basicTuple m (d * M)) := by congr 1; omega
      _ = (T m (d * M))^[k - N' * (d * E')]
            ((T m (d * M))^[N' * (d * E') + d * period m M] (basicTuple m (d * M))) :=
            Function.iterate_add_apply _ _ _ _
      _ = (T m (d * M))^[k - N' * (d * E')]
            ((T m (d * M))^[N' * (d * E')] (basicTuple m (d * M))) := by rw [hstep_big]
      _ = (T m (d * M))^[k] (basicTuple m (d * M)) := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk]
  obtain ⟨rQ, hrQ_eq⟩ := hdvd_big
  have hQ_pos : 0 < period m (d * M) := period_pos (n := d * M) hm
  have hrQ_pos : 0 < rQ := Nat.pos_of_mul_pos_left (hrQ_eq ▸ hQ_pos)
  obtain ⟨N, hN, hper⟩ :=
    HasCycleLength.eventually_periodic (hasCycleLength_period (n := d * M) hm)
  have hstep_sub :
      (T m M)^[N * E' + rQ * E'] (basicTuple m M) =
        (T m M)^[N * E'] (basicTuple m M) := by
    rw [← subtupleMap_basicTuple m d M, ← subtupleMap_iterate_stride hvan hcong N,
      ← add_mul, ← subtupleMap_iterate_stride hvan hcong (N + rQ), add_mul, mul_comm rQ (d * E'),
      ← hrQ_eq, hper (N * (d * E')) (Nat.le_mul_of_pos_right N (Nat.mul_pos hd hE'))]
  have hdvd_sub' : period m M ∣ rQ * E' := by
    refine period_dvd_of_basic_eventually_periodic hm
      (Nat.mul_pos hrQ_pos hE') (Nat.mul_pos hN hE') fun k hk => ?_
    calc
      (T m M)^[k + rQ * E'] (basicTuple m M)
          = (T m M)^[(k - N * E') + (N * E' + rQ * E')] (basicTuple m M) := by congr 1; omega
      _ = (T m M)^[k - N * E'] ((T m M)^[N * E' + rQ * E'] (basicTuple m M)) :=
            Function.iterate_add_apply _ _ _ _
      _ = (T m M)^[k - N * E'] ((T m M)^[N * E'] (basicTuple m M)) := by rw [hstep_sub]
      _ = (T m M)^[k] (basicTuple m M) := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk]
  have hdvd2 : d * period m M ∣ period m (d * M) := by
    have hmul := Nat.mul_dvd_mul_left d hdvd_sub'
    rwa [show d * (rQ * E') = d * E' * rQ by ring, ← hrQ_eq] at hmul
  exact Nat.dvd_antisymm hdvd1 hdvd2

/-! #### Part (1) of Proposition 5.9 -/

private theorem not_vanishes_basicTuple_prime {p n' : ℕ} [NeZero n'] (hp : p.Prime)
    (hpn' : ¬ p ∣ n') (h2 : p ≠ 2 ∨ 1 < n') :
    ¬ Vanishes p n' (basicTuple p n') := by
  have : Fact p.Prime := ⟨hp⟩
  rintro ⟨t, ht, hzero⟩
  rcases h2 with hp_ne | hn'_gt
  · have hodd : Odd p := hp.odd_of_ne_two hp_ne
    have hsum := congr_arg (sumComponents p n') hzero
    rw [sumComponents_iterate_T, sumComponents_basicTuple, mul_one, map_zero] at hsum
    exact (isUnit_two_zmod_of_odd hodd).pow t |>.ne_zero hsum
  · rcases eq_or_ne p 2 with rfl | hp_ne
    · have hle : t ≤ 2 ^ t := Nat.le_of_lt (Nat.lt_two_pow_self)
      have hpow0 : (T 2 n')^[2 ^ t] (basicTuple 2 n') = 0 := by
        rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, hzero, T_iterate_zero]
      rw [lem_I_add_H_apply 2 n' t Nat.prime_two] at hpow0
      have h0 := congr_fun hpow0 0
      rw [Pi.add_apply, Pi.zero_apply, basicTuple_zero, leftShift_iterate_apply, zero_add] at h0
      have hne0 : Fin.ofNat n' (2 ^ t) = 0 := by
        by_contra hne
        rw [basicTuple_of_ne_zero 2 n' hne, add_zero] at h0
        exact one_ne_zero h0
      have hdvd : n' ∣ 2 ^ t := by
        open Fin.NatCast in
        have hval := congr_arg Fin.val hne0
        simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Fin.val_zero] at hval
        exact Nat.dvd_of_mod_eq_zero hval
      have hcop : Nat.Coprime n' (2 ^ t) :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr hpn').symm.pow_right t
      have hdvd1 : n' ∣ 1 := hcop.dvd_of_dvd_mul_right (by simpa using hdvd)
      exact absurd (Nat.le_of_dvd Nat.one_pos hdvd1) (by omega)
    · have hodd : Odd p := hp.odd_of_ne_two hp_ne
      have hsum := congr_arg (sumComponents p n') hzero
      rw [sumComponents_iterate_T, sumComponents_basicTuple, mul_one, map_zero] at hsum
      exact (isUnit_two_zmod_of_odd hodd).pow t |>.ne_zero hsum

private theorem pow_dvd_period_prime_mul {p k n' : ℕ} [NeZero n'] [NeZero (p ^ k)] (hp : p.Prime)
    (hvan : ∀ j ≤ p ^ k * 1, ¬ p ^ k ∣ j → ((p ^ k * 1).choose j : ZMod p) = 0)
    (hcong : ∀ c ≤ 1, ((p ^ k * 1).choose (p ^ k * c) : ZMod p) = ((1 : ℕ).choose c : ZMod p))
    (hnv : ¬ Vanishes p n' (basicTuple p n')) :
    p ^ k ∣ period p (p ^ k * n') := by
  let d := p ^ k
  let Q := period p (d * n')
  by_contra hndvd
  let s := Q % d
  let q := Q / d
  have hs_pos : 0 < s := Nat.pos_of_ne_zero (Nat.dvd_iff_mod_eq_zero.not.mp hndvd)
  have hs_lt : s < d := Nat.mod_lt Q (pow_pos hp.pos k)
  obtain ⟨N, hN, hper⟩ :=
    HasCycleLength.eventually_periodic (hasCycleLength_period (n := d * n') hp.pos)
  let a := (T p (d * n'))^[N * (d * 1)] (basicTuple p (d * n'))
  let b := (T p (d * n'))^[(N + q) * (d * 1)] (basicTuple p (d * n'))
  have ha_supp : IsSupportedOnMultiples p d n' a :=
    isSupportedOnMultiples_iterate_stride hvan hcong N (isSupportedOnMultiples_basicTuple p d n')
  have hb_supp : IsSupportedOnMultiples p d n' b :=
    isSupportedOnMultiples_iterate_stride hvan hcong (N + q)
      (isSupportedOnMultiples_basicTuple p d n')
  have hb_sub : subtupleMap p d n' b = (T p n')^[N + q] (basicTuple p n') := by
    have hst := subtupleMap_iterate_stride hvan hcong (N + q) (basicTuple p (d * n'))
    rw [subtupleMap_basicTuple, mul_one (N + q)] at hst
    exact hst
  have hb_ne : subtupleMap p d n' b ≠ 0 := by
    intro hz
    apply hnv
    exact ⟨N + q, Nat.add_pos_left hN q, hb_sub ▸ hz⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n', b (strideIdx d n' j₀) ≠ 0 := by
    by_contra! hall
    apply hb_ne
    ext j
    exact hall j
  let i₀ := strideIdx d n' j₀
  let i₁ := i₀ - Fin.ofNat (d * n') s
  have hnot_dvd_sub : ∀ r : ℕ, 0 < r → r < d → ¬ d ∣ (i₀ - Fin.ofNat (d * n') r).val := by
    intro r hr_pos hr_lt hdvd
    have hsum_eq : (i₀ - Fin.ofNat (d * n') r) + Fin.ofNat (d * n') r = i₀ := sub_add_cancel _ _
    have hval_eq := congr_arg Fin.val hsum_eq
    open Fin.NatCast in
    simp only [Fin.ofNat_eq_cast, Fin.val_add, Fin.val_natCast, Nat.add_mod_mod] at hval_eq
    have hdvd_i0 : d ∣ i₀.val := ⟨j₀.val, rfl⟩
    rw [← hval_eq] at hdvd_i0
    have hdvd_sum : d ∣ (i₀ - (r : Fin (d * n'))).val + r :=
      (Nat.dvd_mod_iff (dvd_mul_right d n')).mp hdvd_i0
    have hdvd_r : d ∣ r := (Nat.dvd_add_right hdvd).mp hdvd_sum
    exact absurd (Nat.le_of_dvd hr_pos hdvd_r) (not_le_of_gt hr_lt)
  have ha_i1 : a i₁ = 0 := ha_supp i₁ (hnot_dvd_sub s hs_pos hs_lt)
  have hstep_eq : (T p (d * n'))^[s] b = a := by
    have hQ_eq : N * (d * 1) + Q = s + (N + q) * (d * 1) := by
      have hdm : d * q + s = Q := Nat.div_add_mod Q d
      calc
        N * (d * 1) + Q = N * d + (d * q + s) := by rw [mul_one, hdm]
        _ = s + (N + q) * (d * 1) := by ring
    calc
      (T p (d * n'))^[s] b
          = (T p (d * n'))^[s + (N + q) * (d * 1)] (basicTuple p (d * n')) :=
            (Function.iterate_add_apply _ _ _ _).symm
      _ = (T p (d * n'))^[N * (d * 1) + Q] (basicTuple p (d * n')) := by rw [← hQ_eq]
      _ = a := hper (N * (d * 1)) (Nat.le_mul_of_pos_right N (mul_pos (pow_pos hp.pos k) one_pos))
  have hs_b : (T p (d * n'))^[s] b i₁ = b i₀ := by
    rw [prop_dev, Finset.sum_eq_single s]
    · simp [i₁, Nat.choose_self]
    · intro j hj hjs
      rw [Finset.mem_range] at hj
      have hj_lt : j < s := lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjs
      have hrew : i₁ + Fin.ofNat (d * n') j = i₀ - Fin.ofNat (d * n') (s - j) := by
        open Fin.NatCast in
        have hadd : Fin.ofNat (d * n') j + Fin.ofNat (d * n') (s - j) = Fin.ofNat (d * n') s := by
          simp only [Fin.ofNat_eq_cast, ← Nat.cast_add, Nat.add_sub_cancel' hj_lt.le]
        rw [eq_sub_iff_add_eq, add_assoc, hadd]
        exact sub_add_cancel _ _
      rw [hrew, hb_supp _ (hnot_dvd_sub (s - j) (by omega) (by omega)), mul_zero]
    · intro hs_mem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self s)) hs_mem
  rw [hstep_eq, ha_i1] at hs_b
  exact hj₀ hs_b.symm

/-- For a prime `p`, `k : ℕ`, and `n' > 0` not divisible by `p`, if `p ≠ 2 ∨ 1 < n' ∨ k = 0`,
then `P(p, p ^ k * n') = p ^ k * P(p, n')`. -/
theorem prop_base_case_one_mul {p k n' : ℕ} [NeZero n'] [NeZero (p ^ k * n')] (hp : p.Prime)
    (hpn' : ¬ p ∣ n') (h2 : p ≠ 2 ∨ 1 < n' ∨ k = 0) :
    period p (p ^ k * n') = p ^ k * period p n' := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [period_congr_right (show p ^ 0 * n' = n' by simp), pow_zero, one_mul]
  · have h2' : p ≠ 2 ∨ 1 < n' := by
      rcases h2 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hk0
    have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
    have hvan : ∀ j ≤ p ^ k * 1, ¬ p ^ k ∣ j → ((p ^ k * 1).choose j : ZMod p) = 0 := by
      intro j hj hndvd
      rw [mul_one] at hj ⊢
      have hj0 : j ≠ 0 := fun h => hndvd (h ▸ dvd_zero _)
      have hj_lt : j < p ^ k := lt_of_le_of_ne hj (fun h => hndvd (h ▸ dvd_rfl))
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_choose_pow hj0 hj_lt.ne)
    have hcong : ∀ c ≤ 1,
        ((p ^ k * 1).choose (p ^ k * c) : ZMod p) = ((1 : ℕ).choose c : ZMod p) := by
      intro c hc
      interval_cases c <;> simp
    have hnv := not_vanishes_basicTuple_prime hp hpn' h2'
    have hdvd_big : p ^ k * 1 ∣ period p (p ^ k * n') := by
      rw [mul_one]
      exact pow_dvd_period_prime_mul hp hvan hcong hnv
    simpa using period_stride_eq_of_dvd hp.pos Nat.one_pos hvan hcong (one_dvd _) hdvd_big

/-! #### Parts (2) and (3) of Proposition 5.9 -/

private def predStrideIdx (p M : ℕ) [NeZero p] (z : Fin M) : Fin (p * M) :=
  ⟨p * z.val + (p - 1), by
    have hp : 1 ≤ p := NeZero.pos p
    have hz : z.val + 1 ≤ M := z.isLt
    have hmul : p * (z.val + 1) ≤ p * M := Nat.mul_le_mul_left p hz
    have hp_sub : p - 1 < p := Nat.sub_lt hp one_pos
    rw [mul_add, mul_one] at hmul
    omega⟩

private def predResidueSum (m p M : ℕ) [NeZero p] :
    (Fin (p * M) → ZMod m) →+ ZMod m where
  toFun x := ∑ z : Fin M, x (predStrideIdx p M z)
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

private theorem predStrideIdx_not_dvd {p M : ℕ} [NeZero p] (hp : 2 ≤ p) (z : Fin M) :
    ¬ p ∣ (predStrideIdx p M z).val := by
  intro hdvd
  have hmod : (p * z.val + (p - 1)) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hmod
  omega

private theorem predResidueSum_eq_zero_of_supported {m p M : ℕ} [NeZero p]
    (hp : 2 ≤ p) {b : Fin (p * M) → ZMod m} (hb : IsSupportedOnMultiples m p M b) :
    predResidueSum m p M b = 0 := by
  change (∑ z : Fin M, b (predStrideIdx p M z)) = 0
  exact Finset.sum_eq_zero fun z _ => hb _ (predStrideIdx_not_dvd hp z)

private theorem predStrideIdx_add_mul_p (p M : ℕ) [NeZero p] [NeZero M] (z : Fin M) (c : ℕ) :
    predStrideIdx p M z + Fin.ofNat (p * M) (c * p) = predStrideIdx p M (z + Fin.ofNat M c) := by
  open Fin.NatCast in
  have hp : 1 ≤ p := NeZero.pos p
  apply Fin.ext
  simp only [predStrideIdx, Fin.ofNat_eq_cast, Fin.val_add, Fin.val_natCast, Nat.add_mod_mod]
  have hcong : p * (z.val + c) + (p - 1) ≡ p * ((z.val + c) % M) + (p - 1) [MOD p * M] :=
    ((Nat.mod_modEq (z.val + c) M).symm.mul_left' p).add_right (p - 1)
  have hrew : p * z.val + (p - 1) + c * p = p * (z.val + c) + (p - 1) := by ring
  have hlt : p * ((z.val + c) % M) + (p - 1) < p * M := by
    have hmod_lt : (z.val + c) % M + 1 ≤ M := Nat.mod_lt _ (NeZero.pos M)
    have hmul : p * ((z.val + c) % M + 1) ≤ p * M := Nat.mul_le_mul_left p hmod_lt
    have hp_sub : p - 1 < p := Nat.sub_lt hp one_pos
    rw [mul_add, mul_one] at hmul
    omega
  rw [hrew, hcong, Nat.mod_eq_of_lt hlt]

private theorem predStrideIdx_add_mul_p_succ (p M : ℕ) [NeZero p] [NeZero M]
    (z : Fin M) (a : ℕ) :
    predStrideIdx p M z + Fin.ofNat (p * M) (a * p + 1) =
      strideIdx p M (z + Fin.ofNat M (a + 1)) := by
  open Fin.NatCast in
  have hp : 1 ≤ p := NeZero.pos p
  apply Fin.ext
  simp only [predStrideIdx, strideIdx, Fin.ofNat_eq_cast, Fin.val_add, Fin.val_natCast,
    Nat.add_mod_mod]
  have hrew : p * z.val + (p - 1) + (a * p + 1) = p * (z.val + (a + 1)) := by
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp
    calc
      p * z.val + (p - 1) + (a * p + 1) = p * z.val + a * p + (p - 1 + 1) := by omega
      _ = p * z.val + a * p + p := by rw [hp1]
      _ = p * (z.val + (a + 1)) := by ring
  have hcong : p * (z.val + (a + 1)) ≡ p * ((z.val + (a + 1)) % M) [MOD p * M] :=
    (Nat.mod_modEq (z.val + (a + 1)) M).symm.mul_left' p
  have hlt : p * ((z.val + (a + 1)) % M) < p * M :=
    Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (NeZero.pos M)) hp
  rw [hrew, hcong, Nat.mod_eq_of_lt hlt]

private theorem predStrideIdx_add_dvd_iff {p M : ℕ} [NeZero p] [NeZero M] (hp : 2 ≤ p)
    (z : Fin M) (j : ℕ) :
    p ∣ (predStrideIdx p M z + Fin.ofNat (p * M) j).val ↔ j % p = 1 := by
  open Fin.NatCast in
  simp only [predStrideIdx, Fin.ofNat_eq_cast, Fin.val_add, Fin.val_natCast, Nat.add_mod_mod]
  rw [Nat.dvd_mod_iff (dvd_mul_right p M)]
  have hrew : p * z.val + (p - 1) + j = p * z.val + ((p - 1) + j) := by ring
  rw [hrew, Nat.dvd_add_right (dvd_mul_right p z.val), Nat.dvd_iff_mod_eq_zero, Nat.add_mod,
    Nat.mod_eq_of_lt (show p - 1 < p by omega)]
  constructor
  · intro hmod
    have hlt : j % p < p := Nat.mod_lt j (by omega)
    rcases eq_or_ne (j % p) 0 with hj0 | hj0
    · rw [hj0, add_zero, Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · have hlt2 : p - 1 + j % p < 2 * p := by omega
      have hge : p ≤ p - 1 + j % p := by omega
      have hsub : (p - 1 + j % p) % p = p - 1 + j % p - p := by
        conv_lhs => rw [← Nat.sub_add_cancel hge]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  · intro hj1
    rw [hj1, show p - 1 + 1 = p by omega, Nat.mod_self]

private theorem sum_strideIdx_eq_sumComponents {m p M : ℕ} [NeZero p]
    {b : Fin (p * M) → ZMod m} (hb : IsSupportedOnMultiples m p M b) :
    (∑ z : Fin M, b (strideIdx p M z)) = sumComponents m (p * M) b := by
  have hp : 0 < p := NeZero.pos p
  rw [sumComponents_apply]
  have hinj : Function.Injective (strideIdx p M) := fun z₁ z₂ h => by
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left hp (congr_arg Fin.val h)
  rw [← Finset.sum_image (f := b) (fun z₁ _ z₂ _ h => hinj h)]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hnot => ?_
  refine hb i fun ⟨q, hq⟩ => hnot ?_
  have hq_lt : q < M := lt_of_mul_lt_mul_left' (hq ▸ i.isLt)
  exact Finset.mem_image.mpr ⟨⟨q, hq_lt⟩, Finset.mem_univ _, Fin.ext hq.symm⟩

private theorem predResidueSum_leftShift_mul_p (m p M c : ℕ) [NeZero p] [NeZero M]
    (x : Fin (p * M) → ZMod m) :
    predResidueSum m p M (((leftShift m (p * M)) ^ (c * p)) x) = predResidueSum m p M x := by
  change (∑ z : Fin M, ((leftShift m (p * M)) ^ (c * p)) x (predStrideIdx p M z)) =
    ∑ z : Fin M, x (predStrideIdx p M z)
  have hpoint : ∀ z : Fin M,
      ((leftShift m (p * M)) ^ (c * p)) x (predStrideIdx p M z) =
        x (predStrideIdx p M (z + Fin.ofNat M c)) := fun z => by
    rw [pow_apply_eq_iterate, leftShift_iterate_apply, predStrideIdx_add_mul_p]
  simp_rw [hpoint]
  exact Equiv.sum_comp (Equiv.addRight (Fin.ofNat M c)) (fun z => x (predStrideIdx p M z))

private theorem nilpotent_perturbation_dvd {p s M q t : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : 2 < p) (hs : 1 ≤ s) (hq : 0 < q)
    {A A₀ : Module.End (ZMod (p ^ (s + 1))) (Fin (p * M) → ZMod (p ^ (s + 1)))}
    (hcomm : Commute A₀ A)
    (hD_div : ∀ x, ∃ u, (A - A₀) x = ((p ^ s : ℕ) : ZMod (p ^ (s + 1))) • u)
    {K₀ : ℕ} (hK₀_mod : K₀ ≡ 2 [MOD p])
    (hgA₀ : ∀ x,
      predResidueSum (p ^ (s + 1)) p M (A₀ x) =
        (K₀ : ZMod (p ^ (s + 1))) * predResidueSum (p ^ (s + 1)) p M x)
    {b : Fin (p * M) → ZMod (p ^ (s + 1))}
    (hgb : predResidueSum (p ^ (s + 1)) p M b = 0)
    (hAq_b : (A ^ q) b = b)
    (hgDb : predResidueSum (p ^ (s + 1)) p M ((A - A₀) b) =
      ((p ^ s : ℕ) : ZMod (p ^ (s + 1))) * (2 : ZMod (p ^ (s + 1))) ^ t) :
    p ∣ q := by
  let m := p ^ (s + 1)
  have hm_pos : 0 < m := pow_pos hp.pos (s + 1)
  have : NeZero m := ⟨hm_pos.ne'⟩
  let D := A - A₀
  have hcommD : Commute A₀ D := hcomm.sub_right (Commute.refl A₀)
  have hD_sq : D ^ 2 = 0 := by
    apply LinearMap.ext
    intro x
    ext i
    rw [sq, mul_apply_eq_comp, LinearMap.zero_apply, Pi.zero_apply]
    obtain ⟨u, hu⟩ := hD_div x
    obtain ⟨v, hv⟩ := hD_div u
    rw [hu, map_smul, hv, smul_smul, Pi.smul_apply, smul_eq_mul, ← Nat.cast_mul, ← pow_add]
    have hdvd : p ^ (s + 1) ∣ p ^ (s + s) := pow_dvd_pow p (by omega)
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdvd, zero_mul]
  have hD_mul : D * D = 0 := by
    rw [← sq]
    exact hD_sq
  have hA_eq : A = A₀ + D := (add_sub_cancel A₀ A).symm
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, (Nat.sub_add_cancel hq).symm⟩
  clear hq
  have hexp : ∀ n : ℕ, (A₀ + D) ^ (n + 1) = A₀ ^ (n + 1) + (n + 1) • (A₀ ^ n * D) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hDA : (A₀ ^ n * D) * A₀ = A₀ ^ (n + 1) * D := by
        rw [mul_assoc, ← hcommD.eq, ← mul_assoc, ← pow_succ]
      have hDD : (A₀ ^ n * D) * D = 0 := by
        rw [mul_assoc, hD_mul, mul_zero]
      calc
        (A₀ + D) ^ (n + 2)
            = ((A₀ + D) ^ (n + 1)) * (A₀ + D) := pow_succ _ (n + 1)
        _ = (A₀ ^ (n + 1) + (n + 1) • (A₀ ^ n * D)) * (A₀ + D) := by rw [ih]
        _ = A₀ ^ (n + 1) * A₀ + A₀ ^ (n + 1) * D +
              ((n + 1) • ((A₀ ^ n * D) * A₀) + (n + 1) • ((A₀ ^ n * D) * D)) := by
              simp only [add_mul, mul_add, smul_mul_assoc]
              rw [add_assoc, add_assoc, add_left_comm ((n + 1) • (A₀ ^ n * D * A₀))]
        _ = A₀ ^ (n + 2) + (n + 2) • (A₀ ^ (n + 1) * D) := by
              rw [← pow_succ A₀ (n + 1), hDA, hDD, smul_zero, add_zero, add_assoc,
                add_comm (A₀ ^ (n + 1) * D), ← succ_nsmul]
  have hgA₀_pow : ∀ n : ℕ, ∀ x,
      predResidueSum m p M ((A₀ ^ n) x) =
        (K₀ : ZMod m) ^ n * predResidueSum m p M x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x
      rw [pow_succ' A₀ n, mul_apply_eq_comp, hgA₀, ih, ← mul_assoc, ← pow_succ']
  have happly :
      predResidueSum m p M (((A₀ + D) ^ (r + 1)) b) = predResidueSum m p M b := by
    rw [← hA_eq, hAq_b]
  rw [hexp r, LinearMap.add_apply, map_add, hgA₀_pow (r + 1) b, hgb, mul_zero, zero_add,
    LinearMap.smul_apply, map_nsmul, mul_apply_eq_comp, hgA₀_pow r (D b), hgDb,
    nsmul_eq_mul] at happly
  have hps_K : ((p ^ s : ℕ) : ZMod m) * (K₀ : ZMod m) ^ r =
      ((p ^ s : ℕ) : ZMod m) * (2 : ZMod m) ^ r := by
    have hmod_m : p ^ s * K₀ ^ r ≡ p ^ s * 2 ^ r [MOD m] := by
      dsimp [m]
      rw [pow_succ]
      exact (hK₀_mod.pow r).mul_left' (p ^ s)
    have hcast : ((p ^ s * K₀ ^ r : ℕ) : ZMod m) = ((p ^ s * 2 ^ r : ℕ) : ZMod m) :=
      (ZMod.natCast_eq_natCast_iff _ _ m).mpr hmod_m
    simpa [Nat.cast_mul, Nat.cast_pow] using hcast
  have hprod0 :
      (((r + 1) * p ^ s : ℕ) : ZMod m) * (2 : ZMod m) ^ (r + t) = 0 := by
    have hrew :
        ((r + 1 : ℕ) : ZMod m) * ((K₀ : ZMod m) ^ r *
          (((p ^ s : ℕ) : ZMod m) * (2 : ZMod m) ^ t)) =
        (((r + 1 : ℕ) : ZMod m) * (((p ^ s : ℕ) : ZMod m) * (K₀ : ZMod m) ^ r)) *
          (2 : ZMod m) ^ t := by ring
    rw [hrew, hps_K] at happly
    have hrew2 :
        (((r + 1 : ℕ) : ZMod m) * (((p ^ s : ℕ) : ZMod m) * (2 : ZMod m) ^ r)) *
          (2 : ZMod m) ^ t =
        (((r + 1) * p ^ s : ℕ) : ZMod m) * (2 : ZMod m) ^ (r + t) := by
      rw [Nat.cast_mul, pow_add]
      ring
    rwa [hrew2] at happly
  have hodd_m : Odd m := (hp.odd_of_ne_two hp2.ne').pow
  have hu2 : IsUnit ((2 : ZMod m) ^ (r + t)) := (isUnit_two_zmod_of_odd hodd_m).pow (r + t)
  have hz : (((r + 1) * p ^ s : ℕ) : ZMod m) = 0 :=
    hu2.mul_right_cancel (by simpa using hprod0)
  have hdvd_m : p ^ (s + 1) ∣ (r + 1) * p ^ s := (ZMod.natCast_eq_zero_iff _ _).mp hz
  rw [pow_succ'] at hdvd_m
  exact (Nat.mul_dvd_mul_iff_right (pow_pos hp.pos s)).mp hdvd_m

private theorem step_period_p_sq {p M : ℕ} [NeZero M] [NeZero p] (hp : p.Prime) (hp2 : 2 < p)
    (hdivM : p ∣ period (p ^ 2) M) (hdivp : p ∣ period p (p * M)) :
    period (p ^ 2) (p * M) = p * period (p ^ 2) M := by
  have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
  have hvan : ∀ j ≤ p * p, ¬ p ∣ j → ((p * p).choose j : ZMod (p ^ 2)) = 0 := by
    intro j hj hndvd
    rw [← sq] at hj ⊢
    have hdvd : p ^ 2 ∣ (p ^ 2).choose j := by
      by_contra hnot
      have hpj :=
        (not_pow_dvd_choose_prime_pow_iff hp (s := 2) (by decide) (le_refl 2) hj).mp hnot
      exact hndvd (by simpa using hpj)
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hcong : ∀ c ≤ p, ((p * p).choose (p * c) : ZMod (p ^ 2)) = (p.choose c : ZMod (p ^ 2)) := by
    intro c _
    rw [← sq, mul_comm p c]
    have hbab := lem_babbage (k := 2) (m := c) hp (by decide)
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by simpa using hbab)
  suffices hdvd_big : p * p ∣ period (p ^ 2) (p * M) by
    exact period_stride_eq_of_dvd hp2_pos hp.pos hvan hcong hdivM hdvd_big
  let Q := period (p ^ 2) (p * M)
  have hp_dvd_Q : p ∣ Q :=
    dvd_trans hdivp (prop_div (dvd_pow_self p (by decide)) hp2_pos)
  obtain ⟨q, hQ_eq⟩ := hp_dvd_Q
  have hQ_pos : 0 < Q := period_pos (n := p * M) hp2_pos
  have hq_pos : 0 < q := Nat.pos_of_mul_pos_left (hQ_eq ▸ hQ_pos)
  obtain ⟨N, hN, hper⟩ :=
    HasCycleLength.eventually_periodic (hasCycleLength_period (n := p * M) hp2_pos)
  let t := N * (p * p)
  let b := (T (p ^ 2) (p * M))^[t] (basicTuple (p ^ 2) (p * M))
  have hb_supp : IsSupportedOnMultiples (p ^ 2) p M b :=
    isSupportedOnMultiples_iterate_stride hvan hcong N
      (isSupportedOnMultiples_basicTuple (p ^ 2) p M)
  let A : Module.End (ZMod (p ^ 2)) (Fin (p * M) → ZMod (p ^ 2)) := (T (p ^ 2) (p * M)) ^ p
  let A₀ : Module.End (ZMod (p ^ 2)) (Fin (p * M) → ZMod (p ^ 2)) :=
    1 + (leftShift (p ^ 2) (p * M)) ^ p
  have hcomm_LT : Commute (leftShift (p ^ 2) (p * M)) (T (p ^ 2) (p * M)) :=
    leftShift_comp_T (p ^ 2) (p * M)
  have hcomm : Commute A₀ A :=
    (Commute.one_left A).add_left ((hcomm_LT.pow_left p).pow_right p)
  have hD_div : ∀ x, ∃ u, (A - A₀) x = ((p ^ 1 : ℕ) : ZMod (p ^ 2)) • u := by
    intro x
    rw [pow_one]
    have hdiv_p : p ∣ p ^ 2 := dvd_pow_self p (by decide)
    refine exists_smul_of_modMap_eq_zero (q := p) hdiv_p hp2_pos ?_
    ext i
    rw [LinearMap.sub_apply, LinearMap.add_apply, one_apply_eq_self,
      pow_apply_eq_iterate, pow_apply_eq_iterate, map_sub, map_add, modMap_iterate_T]
    have hLS :
        modMap p (p ^ 2) (p * M) hdiv_p ((leftShift (p ^ 2) (p * M))^[p] x) i =
          (leftShift p (p * M))^[p] (modMap p (p ^ 2) (p * M) hdiv_p x) i := by
      simp [leftShift_iterate_apply]
    have hIH := congr_fun (lem_I_add_H_apply p (p * M) 1 hp
      (modMap p (p ^ 2) (p * M) hdiv_p x)) i
    rw [pow_one, Pi.add_apply] at hIH
    rw [Pi.sub_apply, Pi.add_apply, hLS, hIH, sub_self, Pi.zero_apply]
  have hgA₀ : ∀ x,
      predResidueSum (p ^ 2) p M (A₀ x) =
        (2 : ℕ) * predResidueSum (p ^ 2) p M x := by
    intro x
    have h1p : (leftShift (p ^ 2) (p * M)) ^ p = (leftShift (p ^ 2) (p * M)) ^ (1 * p) := by
      rw [one_mul]
    rw [LinearMap.add_apply, map_add, one_apply_eq_self, h1p,
      predResidueSum_leftShift_mul_p, Nat.cast_ofNat, two_mul]
  have hgb : predResidueSum (p ^ 2) p M b = 0 :=
    predResidueSum_eq_zero_of_supported hp.two_le hb_supp
  have hAq_b : (A ^ q) b = b := by
    dsimp [A, b]
    rw [← pow_mul, hQ_eq.symm, pow_apply_eq_iterate, ← Function.iterate_add_apply, add_comm Q t]
    exact hper t (Nat.le_mul_of_pos_right N (Nat.mul_pos hp.pos hp.pos))
  have hgDb : predResidueSum (p ^ 2) p M ((A - A₀) b) =
      ((p ^ 1 : ℕ) : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2)) ^ t := by
    rw [LinearMap.sub_apply, map_sub, hgA₀ b, hgb, mul_zero, sub_zero]
    have hAb : A b = (T (p ^ 2) (p * M))^[p] b := pow_apply_eq_iterate _ _ _
    rw [hAb]
    have hpoint : ∀ z : Fin M,
        (T (p ^ 2) (p * M))^[p] b (predStrideIdx p M z) =
          (p : ZMod (p ^ 2)) * b (strideIdx p M (z + Fin.ofNat M 1)) := by
      intro z
      rw [prop_dev, Finset.sum_eq_single 1]
      · have hidx := predStrideIdx_add_mul_p_succ p M z 0
        rw [zero_mul, zero_add] at hidx
        rw [Nat.choose_one_right, hidx]
      · intro j hj hj1
        rw [Finset.mem_range] at hj
        have hndvd : ¬ p ∣ (predStrideIdx p M z + Fin.ofNat (p * M) j).val := by
          rw [predStrideIdx_add_dvd_iff hp.two_le]
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hj_lt
          · rw [Nat.mod_self]
            exact zero_ne_one
          · rw [Nat.mod_eq_of_lt hj_lt]
            exact hj1
        rw [hb_supp _ hndvd, mul_zero]
      · intro h1
        exact absurd (Finset.mem_range.mpr (by omega)) h1
    change (∑ z : Fin M, (T (p ^ 2) (p * M))^[p] b (predStrideIdx p M z)) = _
    simp_rw [hpoint, ← Finset.mul_sum]
    have hperm :
        (∑ z : Fin M, b (strideIdx p M (z + Fin.ofNat M 1))) =
          ∑ z : Fin M, b (strideIdx p M z) :=
      Equiv.sum_comp (Equiv.addRight (Fin.ofNat M 1)) (fun z => b (strideIdx p M z))
    rw [hperm, sum_strideIdx_eq_sumComponents hb_supp]
    rw [show b = (T (p ^ 2) (p * M))^[t] (basicTuple (p ^ 2) (p * M)) from rfl,
      sumComponents_iterate_T, sumComponents_basicTuple, mul_one, pow_one]
  have hp_dvd_q : p ∣ q :=
    nilpotent_perturbation_dvd (s := 1) hp hp2 (le_refl 1) hq_pos hcomm hD_div
      Nat.ModEq.rfl hgA₀ hgb hAq_b hgDb
  have hfinal : p * p ∣ Q := by
    rw [hQ_eq]
    exact Nat.mul_dvd_mul_left p hp_dvd_q
  exact hfinal

/-- For an odd non-Wieferich prime `p`, `k : ℕ`, and `n' > 0` not divisible by `p`,
`P(p ^ 2, p ^ k * n') = p ^ k * P(p ^ 2, n')`. -/
theorem prop_base_case_two_mul {p k n' : ℕ} [NeZero n'] [NeZero (p ^ k * n')] (hp : p.Prime)
    (hp2 : 2 < p) (hnw : ¬ IsWieferichPrime p) (hpn' : ¬ p ∣ n') :
    period (p ^ 2) (p ^ k * n') = p ^ k * period (p ^ 2) n' := by
  have hp_P2_n' : p ∣ period (p ^ 2) n' := by
    rw [(prop_period_p_sq (n := n') hp hp2 hnw hpn').1]
    exact dvd_mul_right p _
  have : NeZero p := ⟨hp.ne_zero⟩
  suffices h : ∀ j : ℕ, period (p ^ 2) (p ^ j * n') = p ^ j * period (p ^ 2) n' by
    simpa [period_congr_right rfl] using h k
  intro j
  induction j with
  | zero =>
    rw [period_congr_right (show p ^ 0 * n' = n' by simp), pow_zero, one_mul]
  | succ j ih =>
    have hdivM : p ∣ period (p ^ 2) (p ^ j * n') := by
      rw [ih]
      exact dvd_mul_of_dvd_right hp_P2_n' (p ^ j)
    have hmul : p * (p ^ j * n') = p ^ (j + 1) * n' := by rw [pow_succ', mul_assoc]
    have hdivp : p ∣ period p (p * (p ^ j * n')) := by
      rw [period_congr_right hmul, prop_base_case_one_mul hp hpn' (Or.inl hp2.ne'), pow_succ']
      exact ⟨p ^ j * period p n', by ring⟩
    calc
      period (p ^ 2) (p ^ (j + 1) * n')
          = period (p ^ 2) (p * (p ^ j * n')) := period_congr_right hmul.symm
      _ = p * period (p ^ 2) (p ^ j * n') := step_period_p_sq hp hp2 hdivM hdivp
      _ = p ^ (j + 1) * period (p ^ 2) n' := by rw [ih, pow_succ']; ring

private theorem sum_choose_p_sq_mul_p_succ {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ((∑ a ∈ Finset.range p, (p ^ 2).choose (a * p + 1) : ℕ) : ZMod (p ^ 3)) =
      ((p ^ 2 : ℕ) : ZMod (p ^ 3)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hdiv_each : ∀ a < p, p ^ 2 ∣ (p ^ 2).choose (a * p + 1) := by
    intro a ha
    have hle : a * p + 1 ≤ p ^ 2 := by nlinarith
    by_contra hnot
    have hp_dvd :=
      (not_pow_dvd_choose_prime_pow_iff hp (s := 2) (by decide) (le_refl 2) hle).mp hnot
    rw [pow_one] at hp_dvd
    have hmod : (a * p + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hp_dvd
    rw [mul_comm a p, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hp.one_lt] at hmod
    omega
  let q : ℕ → ℕ := fun a => (p ^ 2).choose (a * p + 1) / p ^ 2
  have hsum_eq :
      (∑ a ∈ Finset.range p, (p ^ 2).choose (a * p + 1)) =
        p ^ 2 * ∑ a ∈ Finset.range p, q a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    exact (Nat.mul_div_cancel' (hdiv_each a (Finset.mem_range.mp ha))).symm
  have hq_mod : ∀ a < p, q a ≡ (p - 1).choose a [MOD p] := by
    intro a ha
    have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
    have hid := Nat.add_one_mul_choose_eq (p ^ 2 - 1) (a * p)
    rw [Nat.sub_add_cancel hp2_pos] at hid
    have hq_mul : p ^ 2 * (q a * (a * p + 1)) = p ^ 2 * (p ^ 2 - 1).choose (a * p) := by
      rw [← mul_assoc, Nat.mul_div_cancel' (hdiv_each a ha), ← hid]
    have hqa_eq : q a * (a * p + 1) = (p ^ 2 - 1).choose (a * p) :=
      Nat.eq_of_mul_eq_mul_left hp2_pos hq_mul
    have hap1_mod : a * p + 1 ≡ 1 [MOD p] := by
      rw [Nat.ModEq, mul_comm a p, Nat.mul_add_mod_self_left]
    have hq_mod1 : q a ≡ q a * (a * p + 1) [MOD p] := by
      simpa using (hap1_mod.mul_left (q a)).symm
    have hlucas :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p ^ 2 - 1) (k := a * p) (p := p)
    have hp2_sub : p ^ 2 - 1 = (p - 1) + p * (p - 1) := by
      have hp1 : 1 ≤ p := hp.pos
      zify [hp1, Nat.one_le_pow 2 p hp.pos]
      ring
    have hmod_n : (p ^ 2 - 1) % p = p - 1 := by
      rw [hp2_sub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hdiv_n : (p ^ 2 - 1) / p = p - 1 := by
      rw [hp2_sub, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add]
    have hmod_k : (a * p) % p = 0 := Nat.mul_mod_left a p
    have hdiv_k : (a * p) / p = a := Nat.mul_div_left a hp.pos
    rw [hmod_n, hdiv_n, hmod_k, hdiv_k, Nat.choose_zero_right, one_mul] at hlucas
    exact (hq_mod1.trans (hqa_eq ▸ Nat.ModEq.rfl)).trans hlucas
  have hsum_q_zmod : ((∑ a ∈ Finset.range p, q a : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_sum]
    have hcongr :
        (∑ a ∈ Finset.range p, (q a : ZMod p)) =
          ∑ a ∈ Finset.range p, ((p - 1).choose a : ZMod p) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr (hq_mod a (Finset.mem_range.mp ha))
    have hsum_choose : ∑ a ∈ Finset.range p, (p - 1).choose a = 2 ^ (p - 1) := by
      have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.pos).symm
      conv_lhs => rw [hp_eq]
      exact Nat.sum_range_choose (p - 1)
    rw [hcongr, ← Nat.cast_sum, hsum_choose, Nat.cast_pow, Nat.cast_ofNat]
    have h2_ne : (2 : ZMod p) ≠ 0 :=
      (isUnit_two_zmod_of_odd (hp.odd_of_ne_two hp2.ne')).ne_zero
    exact ZMod.pow_card_sub_one_eq_one h2_ne
  have hsum_q_mod : (∑ a ∈ Finset.range p, q a) ≡ 1 [MOD p] :=
    (ZMod.natCast_eq_natCast_iff _ 1 p).mp (by simpa using hsum_q_zmod)
  have hsum_mod : p ^ 2 * (∑ a ∈ Finset.range p, q a) ≡ p ^ 2 [MOD p ^ 3] := by
    rw [pow_succ (a := p) 2]
    simpa using hsum_q_mod.mul_left' (p ^ 2)
  rw [hsum_eq]
  exact (ZMod.natCast_eq_natCast_iff _ _ (p ^ 3)).mpr hsum_mod

private theorem step_period_p_cube {p M : ℕ} [NeZero M] [NeZero p] (hp : p.Prime) (hp2 : 2 < p)
    (hdivM : p ^ 2 ∣ period (p ^ 3) M) (hdivp2 : p ^ 2 ∣ period (p ^ 2) (p * M)) :
    period (p ^ 3) (p * M) = p * period (p ^ 3) M := by
  have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
  have hp3_pos : 0 < p ^ 3 := pow_pos hp.pos 3
  have hvan : ∀ j ≤ p * p ^ 2, ¬ p ∣ j → ((p * p ^ 2).choose j : ZMod (p ^ 3)) = 0 := by
    intro j hj hndvd
    have hp3_eq : p * p ^ 2 = p ^ 3 := by ring
    rw [hp3_eq] at hj ⊢
    have hdvd : p ^ 3 ∣ (p ^ 3).choose j := by
      by_contra hnot
      have hpj :=
        (not_pow_dvd_choose_prime_pow_iff hp (s := 3) (by decide) (le_refl 3) hj).mp hnot
      exact hndvd (by simpa using hpj)
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hcong : ∀ c ≤ p ^ 2,
      ((p * p ^ 2).choose (p * c) : ZMod (p ^ 3)) = ((p ^ 2).choose c : ZMod (p ^ 3)) := by
    intro c _
    have hp3_eq : p * p ^ 2 = p ^ 3 := by ring
    rw [hp3_eq, mul_comm p c]
    have hwol := lem_wolstenholme (k := 3) (m := c) hp (by decide)
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by simpa using hwol)
  suffices hdvd_big : p * p ^ 2 ∣ period (p ^ 3) (p * M) by
    exact period_stride_eq_of_dvd hp3_pos hp2_pos hvan hcong hdivM hdvd_big
  let Q := period (p ^ 3) (p * M)
  have hp2_dvd_Q : p ^ 2 ∣ Q :=
    dvd_trans hdivp2 (prop_div (pow_dvd_pow p (by decide : 2 ≤ 3)) hp3_pos)
  obtain ⟨q, hQ_eq⟩ := hp2_dvd_Q
  have hQ_pos : 0 < Q := period_pos (n := p * M) hp3_pos
  have hq_pos : 0 < q := Nat.pos_of_mul_pos_left (hQ_eq ▸ hQ_pos)
  obtain ⟨N, hN, hper⟩ :=
    HasCycleLength.eventually_periodic (hasCycleLength_period (n := p * M) hp3_pos)
  let t := N * (p * p ^ 2)
  let b := (T (p ^ 3) (p * M))^[t] (basicTuple (p ^ 3) (p * M))
  have hb_supp : IsSupportedOnMultiples (p ^ 3) p M b :=
    isSupportedOnMultiples_iterate_stride hvan hcong N
      (isSupportedOnMultiples_basicTuple (p ^ 3) p M)
  let A : Module.End (ZMod (p ^ 3)) (Fin (p * M) → ZMod (p ^ 3)) :=
    (T (p ^ 3) (p * M)) ^ (p ^ 2)
  let A₀ : Module.End (ZMod (p ^ 3)) (Fin (p * M) → ZMod (p ^ 3)) :=
    ∑ c ∈ Finset.range (p + 1),
      (((p ^ 2).choose (c * p) : ZMod (p ^ 3)) • (leftShift (p ^ 3) (p * M)) ^ (c * p))
  have hcomm_LT : Commute (leftShift (p ^ 3) (p * M)) (T (p ^ 3) (p * M)) :=
    leftShift_comp_T (p ^ 3) (p * M)
  have hcomm : Commute A₀ A := by
    refine Commute.sum_left _ _ _ fun c _ => ?_
    exact ((hcomm_LT.pow_left (c * p)).pow_right (p ^ 2)).smul_left _
  have hD_div : ∀ x, ∃ u, (A - A₀) x = ((p ^ 2 : ℕ) : ZMod (p ^ 3)) • u := by
    intro x
    have hdiv_p2 : p ^ 2 ∣ p ^ 3 := pow_dvd_pow p (by decide : 2 ≤ 3)
    refine exists_smul_of_modMap_eq_zero (q := p ^ 2) hdiv_p2 hp3_pos ?_
    rw [modMap_eq_zero_iff_dvd hdiv_p2 hp3_pos]
    have : NeZero (p ^ 3) := ⟨hp3_pos.ne'⟩
    intro i
    have hAi : A x i =
        ∑ j ∈ Finset.range (p ^ 2 + 1),
          ((p ^ 2).choose j : ZMod (p ^ 3)) * x (i + Fin.ofNat (p * M) j) := by
      rw [pow_apply_eq_iterate, prop_dev]
    have hA0i : A₀ x i =
        ∑ j ∈ (Finset.range (p ^ 2 + 1)).filter (fun j => p ∣ j),
          ((p ^ 2).choose j : ZMod (p ^ 3)) * x (i + Fin.ofNat (p * M) j) := by
      dsimp [A₀]
      rw [LinearMap.sum_apply, Finset.sum_apply]
      have himg : (Finset.range (p ^ 2 + 1)).filter (fun j => p ∣ j) =
          (Finset.range (p + 1)).image (fun c => c * p) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_image]
        constructor
        · rintro ⟨hj, ⟨c, rfl⟩⟩
          rw [mul_comm p c] at hj ⊢
          exact ⟨c, le_of_mul_le_mul_right (by simpa [sq] using hj) hp.pos, rfl⟩
        · rintro ⟨c, hc, rfl⟩
          exact ⟨by nlinarith, ⟨c, mul_comm c p⟩⟩
      rw [himg, Finset.sum_image (fun c₁ _ c₂ _ h => Nat.eq_of_mul_eq_mul_right hp.pos h)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, pow_apply_eq_iterate,
        leftShift_iterate_apply]
      rfl
    have hsub_i : (A - A₀) x i =
        ∑ j ∈ (Finset.range (p ^ 2 + 1)).filter (fun j => ¬ p ∣ j),
          ((p ^ 2).choose j : ZMod (p ^ 3)) * x (i + Fin.ofNat (p * M) j) := by
      rw [LinearMap.sub_apply, Pi.sub_apply, hAi, hA0i, sub_eq_iff_eq_add]
      have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range (p ^ 2 + 1))
        (fun j => p ∣ j)
        (fun j => ((p ^ 2).choose j : ZMod (p ^ 3)) * x (i + Fin.ofNat (p * M) j))).symm
      rw [add_comm (∑ x_1 ∈ (Finset.range (p ^ 2 + 1)).filter (fun j => p ∣ j), _)] at hsplit
      exact hsplit
    have hterm_div : ∀ j ∈ (Finset.range (p ^ 2 + 1)).filter (fun j => ¬ p ∣ j),
        ZMod.castHom hdiv_p2 (ZMod (p ^ 2))
          (((p ^ 2).choose j : ZMod (p ^ 3)) * x (i + Fin.ofNat (p * M) j)) = 0 := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      have hdvd_ch : p ^ 2 ∣ (p ^ 2).choose j := by
        by_contra hnot
        have hpj := (not_pow_dvd_choose_prime_pow_iff hp (s := 2) (by decide) (le_refl 2)
          (Nat.lt_succ_iff.mp hj.1)).mp hnot
        exact hj.2 (by simpa using hpj)
      rw [map_mul, map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_ch, zero_mul]
    have hcast0 : ZMod.castHom hdiv_p2 (ZMod (p ^ 2)) ((A - A₀) x i) = 0 := by
      rw [hsub_i, map_sum]
      exact Finset.sum_eq_zero hterm_div
    conv_lhs at hcast0 => rw [← ZMod.natCast_zmod_val ((A - A₀) x i)]
    rw [map_natCast, ZMod.natCast_eq_zero_iff] at hcast0
    exact hcast0
  let K₀ : ℕ := ∑ c ∈ Finset.range (p + 1), (p ^ 2).choose (c * p)
  have hK₀_mod : K₀ ≡ 2 [MOD p] := by
    have hK₀_zmod : (K₀ : ZMod p) = 2 := by
      dsimp [K₀]
      rw [Nat.cast_sum, Finset.sum_range_succ, ← Nat.sub_add_cancel hp.pos,
        Finset.sum_range_succ', Nat.sub_add_cancel hp.pos]
      have hmid :
          ∑ c ∈ Finset.range (p - 1),
            (((p ^ 2).choose ((c + 1) * p) : ℕ) : ZMod p) = 0 := by
        refine Finset.sum_eq_zero fun c hc => ?_
        rw [Finset.mem_range] at hc
        have hpos : (c + 1) * p ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero c) hp.ne_zero
        have hlt : (c + 1) * p < p ^ 2 := by
          have hc1 : c + 1 < p := by omega
          have hmul := Nat.mul_lt_mul_of_pos_right hc1 hp.pos
          rwa [← sq] at hmul
        exact (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_choose_pow hpos hlt.ne)
      rw [hmid, zero_add, zero_mul, Nat.choose_zero_right, ← sq, Nat.choose_self,
        Nat.cast_one]
      norm_num
    exact (ZMod.natCast_eq_natCast_iff K₀ 2 p).mp (by simpa using hK₀_zmod)
  have hgA₀ : ∀ x,
      predResidueSum (p ^ 3) p M (A₀ x) =
        (K₀ : ZMod (p ^ 3)) * predResidueSum (p ^ 3) p M x := by
    intro x
    dsimp [A₀, K₀]
    rw [LinearMap.sum_apply, map_sum, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [LinearMap.smul_apply, Nat.cast_smul_eq_nsmul, map_nsmul,
      predResidueSum_leftShift_mul_p, nsmul_eq_mul]
  have hgb : predResidueSum (p ^ 3) p M b = 0 :=
    predResidueSum_eq_zero_of_supported hp.two_le hb_supp
  have hAq_b : (A ^ q) b = b := by
    dsimp [A, b]
    rw [← pow_mul, hQ_eq.symm, pow_apply_eq_iterate, ← Function.iterate_add_apply, add_comm Q t]
    exact hper t (Nat.le_mul_of_pos_right N (Nat.mul_pos hp.pos hp2_pos))
  have hgDb : predResidueSum (p ^ 3) p M ((A - A₀) b) =
      ((p ^ 2 : ℕ) : ZMod (p ^ 3)) * (2 : ZMod (p ^ 3)) ^ t := by
    rw [LinearMap.sub_apply, map_sub, hgA₀ b, hgb, mul_zero, sub_zero]
    have hAb : A b = (T (p ^ 3) (p * M))^[p ^ 2] b := pow_apply_eq_iterate _ _ _
    rw [hAb]
    have hpoint : ∀ z : Fin M,
        (T (p ^ 3) (p * M))^[p ^ 2] b (predStrideIdx p M z) =
          ∑ a ∈ Finset.range p,
            ((p ^ 2).choose (a * p + 1) : ZMod (p ^ 3)) *
              b (strideIdx p M (z + Fin.ofNat M (a + 1))) := by
      intro z
      rw [prop_dev]
      let f : ℕ → ℕ := fun a => a * p + 1
      have hf_inj : Function.Injective f := fun a₁ a₂ h => by
        dsimp [f] at h
        exact Nat.eq_of_mul_eq_mul_right hp.pos (by omega)
      have hsub : (Finset.range p).image f ⊆ Finset.range (p ^ 2 + 1) := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨a, ha, rfl⟩
        rw [Finset.mem_range] at ha ⊢
        dsimp [f]
        nlinarith
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun a₁ _ a₂ _ h => hf_inj h)]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp [f]
        exact congrArg (fun idx => ((p ^ 2).choose (a * p + 1) : ZMod (p ^ 3)) * b idx)
          (predStrideIdx_add_mul_p_succ p M z a)
      · intro j hj hnot
        rw [Finset.mem_range] at hj
        have hndvd : ¬ p ∣ (predStrideIdx p M z + Fin.ofNat (p * M) j).val := by
          rw [predStrideIdx_add_dvd_iff hp.two_le]
          intro hmod1
          apply hnot
          have hj_eq : (j / p) * p + 1 = j := by
            have := Nat.div_add_mod j p
            rw [hmod1, mul_comm] at this
            exact this
          have hdiv_lt : j / p < p := by
            have hj_le : j ≤ p ^ 2 := Nat.lt_succ_iff.mp hj
            have hlt_mul : (j / p) * p < p * p := by nlinarith
            exact lt_of_mul_lt_mul_right' hlt_mul
          exact Finset.mem_image.mpr ⟨j / p, Finset.mem_range.mpr hdiv_lt, hj_eq⟩
        rw [hb_supp _ hndvd, mul_zero]
    change (∑ z : Fin M, (T (p ^ 3) (p * M))^[p ^ 2] b (predStrideIdx p M z)) = _
    simp_rw [hpoint]
    rw [Finset.sum_comm]
    have hinter : ∀ a ∈ Finset.range p,
        (∑ z : Fin M,
          ((p ^ 2).choose (a * p + 1) : ZMod (p ^ 3)) *
            b (strideIdx p M (z + Fin.ofNat M (a + 1)))) =
        ((p ^ 2).choose (a * p + 1) : ZMod (p ^ 3)) * (2 : ZMod (p ^ 3)) ^ t := by
      intro a _
      rw [← Finset.mul_sum]
      have hperm :
          (∑ z : Fin M, b (strideIdx p M (z + Fin.ofNat M (a + 1)))) =
            ∑ z : Fin M, b (strideIdx p M z) :=
        Equiv.sum_comp (Equiv.addRight (Fin.ofNat M (a + 1))) (fun z => b (strideIdx p M z))
      rw [hperm, sum_strideIdx_eq_sumComponents hb_supp]
      rw [show b = (T (p ^ 3) (p * M))^[t] (basicTuple (p ^ 3) (p * M)) from rfl,
        sumComponents_iterate_T, sumComponents_basicTuple, mul_one]
    rw [Finset.sum_congr rfl hinter, ← Finset.sum_mul, ← Nat.cast_sum,
      sum_choose_p_sq_mul_p_succ hp hp2]
  have hp_dvd_q : p ∣ q :=
    nilpotent_perturbation_dvd (s := 2) hp hp2 (by decide) hq_pos hcomm hD_div
      hK₀_mod hgA₀ hgb hAq_b hgDb
  have hfinal : p * p ^ 2 ∣ Q := by
    rw [mul_comm p (p ^ 2), hQ_eq]
    exact Nat.mul_dvd_mul_left (p ^ 2) hp_dvd_q
  exact hfinal

/-- For an odd non-Wieferich prime `p`, `k : ℕ`, and `n' > 0` not divisible by `p`,
`P(p ^ 3, p ^ k * n') = p ^ k * P(p ^ 3, n')`. -/
theorem prop_base_case_three_mul {p k n' : ℕ} [NeZero n'] [NeZero (p ^ k * n')] (hp : p.Prime)
    (hp2 : 2 < p) (hnw : ¬ IsWieferichPrime p) (hpn' : ¬ p ∣ n') :
    period (p ^ 3) (p ^ k * n') = p ^ k * period (p ^ 3) n' := by
  obtain ⟨hp2_n', hp3_n'⟩ := prop_period_p_sq (n := n') hp hp2 hnw hpn'
  have hp2_div_P3 : p ^ 2 ∣ period (p ^ 3) n' := hp3_n' ▸ dvd_mul_right (p ^ 2) _
  have : NeZero p := ⟨hp.ne_zero⟩
  suffices h : ∀ j : ℕ, period (p ^ 3) (p ^ j * n') = p ^ j * period (p ^ 3) n' by
    simpa [period_congr_right rfl] using h k
  intro j
  induction j with
  | zero =>
    rw [period_congr_right (show p ^ 0 * n' = n' by simp), pow_zero, one_mul]
  | succ j ih =>
    have hdivM : p ^ 2 ∣ period (p ^ 3) (p ^ j * n') := by
      rw [ih]
      exact dvd_mul_of_dvd_right hp2_div_P3 (p ^ j)
    have hmul : p * (p ^ j * n') = p ^ (j + 1) * n' := by rw [pow_succ', mul_assoc]
    have hdivp2 : p ^ 2 ∣ period (p ^ 2) (p * (p ^ j * n')) := by
      rw [period_congr_right hmul, prop_base_case_two_mul hp hp2 hnw hpn', hp2_n']
      exact ⟨p ^ j * period p n', by rw [pow_succ']; ring⟩
    calc
      period (p ^ 3) (p ^ (j + 1) * n')
          = period (p ^ 3) (p * (p ^ j * n')) := period_congr_right hmul.symm
      _ = p * period (p ^ 3) (p ^ j * n') := step_period_p_cube hp hp2 hdivM hdivp2
      _ = p ^ (j + 1) * period (p ^ 3) n' := by rw [ih, pow_succ']; ring

private lemma not_dvd_of_eq_ordProj_mul {p n n' : ℕ} [NeZero n] (hp : p.Prime)
    (hn : n = p ^ (n.factorization p) * n') : ¬ p ∣ n' := by
  have hn'_eq : n' = ordCompl[p] n := by
    have hdiv := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (hn.symm.trans hdiv.symm)
  exact hn'_eq ▸ Nat.not_dvd_ordCompl hp (NeZero.ne n)

/-- Proposition 5.9 (1) in `v_p(n)` form: for prime `p` and `n = p ^ k * n'` with
`k = n.factorization p`, if `p ≠ 2 ∨ 1 < n' ∨ k = 0`, then `P(p, n) = p ^ k * P(p, n')`. -/
theorem prop_base_case_one {p n n' : ℕ} [NeZero n] [NeZero n'] (hp : p.Prime)
    (hn : n = p ^ (n.factorization p) * n')
    (h2 : p ≠ 2 ∨ 1 < n' ∨ n.factorization p = 0) :
    period p n = p ^ (n.factorization p) * period p n' := by
  have hpn' : ¬ p ∣ n' := not_dvd_of_eq_ordProj_mul hp hn
  have : NeZero (p ^ (n.factorization p) * n') := ⟨hn ▸ NeZero.ne n⟩
  rw [period_congr_right hn]
  exact prop_base_case_one_mul hp hpn' h2

/-- Proposition 5.9 (2) in `v_p(n)` form: for an odd non-Wieferich prime `p` and
`n = p ^ k * n'` with `k = n.factorization p`, `P(p ^ 2, n) = p ^ k * P(p ^ 2, n')`. -/
theorem prop_base_case_two {p n n' : ℕ} [NeZero n] [NeZero n'] (hp : p.Prime) (hp2 : 2 < p)
    (hnw : ¬ IsWieferichPrime p) (hn : n = p ^ (n.factorization p) * n') :
    period (p ^ 2) n = p ^ (n.factorization p) * period (p ^ 2) n' := by
  have hpn' : ¬ p ∣ n' := not_dvd_of_eq_ordProj_mul hp hn
  have : NeZero (p ^ (n.factorization p) * n') := ⟨hn ▸ NeZero.ne n⟩
  rw [period_congr_right hn]
  exact prop_base_case_two_mul hp hp2 hnw hpn'

/-- Proposition 5.9 (3) in `v_p(n)` form: for an odd non-Wieferich prime `p` and
`n = p ^ k * n'` with `k = n.factorization p`, `P(p ^ 3, n) = p ^ k * P(p ^ 3, n')`. -/
theorem prop_base_case_three {p n n' : ℕ} [NeZero n] [NeZero n'] (hp : p.Prime) (hp2 : 2 < p)
    (hnw : ¬ IsWieferichPrime p) (hn : n = p ^ (n.factorization p) * n') :
    period (p ^ 3) n = p ^ (n.factorization p) * period (p ^ 3) n' := by
  have hpn' : ¬ p ∣ n' := not_dvd_of_eq_ordProj_mul hp hn
  have : NeZero (p ^ (n.factorization p) * n') := ⟨hn ▸ NeZero.ne n⟩
  rw [period_congr_right hn]
  exact prop_base_case_three_mul hp hp2 hnw hpn'

/-! ### 2. Period Modulo Arbitrary Powers of Odd Non-Wieferich Primes -/

/-- For every odd non-Wieferich prime `p`, `k ≥ 1`, and `n > 0`,
`P(p ^ k, n) = p ^ (k - 1) * P(p, n)`. -/
theorem thm_power_primes {p k n : ℕ} [NeZero n] (hp : p.Prime) (hp2 : 2 < p)
    (hnw : ¬ IsWieferichPrime p) (hk : 1 ≤ k) :
    period (p ^ k) n = p ^ (k - 1) * period p n := by
  let s := n.factorization p
  let n' := ordCompl[p] n
  have hn_eq : n = p ^ s * n' := (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
  have hn'_pos : 0 < n' := Nat.pos_of_mul_pos_left (hn_eq ▸ NeZero.pos n)
  have : NeZero n' := ⟨hn'_pos.ne'⟩
  have : NeZero (p ^ s * n') := ⟨hn_eq ▸ NeZero.ne n⟩
  have hpn' : ¬ p ∣ n' := Nat.not_dvd_ordCompl hp (NeZero.ne n)
  obtain ⟨hp2_n', hp3_n'⟩ := prop_period_p_sq (n := n') hp hp2 hnw hpn'
  have hP1 : period p n = p ^ s * period p n' := by
    rw [period_congr_right hn_eq]
    exact prop_base_case_one_mul hp hpn' (Or.inl hp2.ne')
  have hP2 : period (p ^ 2) n = p * period p n := by
    rw [period_congr_right hn_eq, prop_base_case_two_mul hp hp2 hnw hpn', hp2_n', hP1]
    ring
  have hP3 : period (p ^ 3) n = p * period (p ^ 2) n := by
    rw [hP2, period_congr_right hn_eq, prop_base_case_three_mul hp hp2 hnw hpn', hp3_n', hP1, sq]
    ring
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp
  · have hind := thm_induction_three (n := n) hp (le_refl 2) hP3 (k - 2)
    rw [Nat.add_sub_cancel' hk2, hP2, ← mul_assoc, ← pow_succ,
      show k - 2 + 1 = k - 1 by omega] at hind
    exact hind

/-! ### 3. Main Theorem: Period Formula via Prime Factorization -/

/-- Indexed prime-power product form of the main period theorem: if `m = ∏ i ∈ s, p i ^ k i`
where `p i` are pairwise distinct odd non-Wieferich primes and `k i ≥ 1`, then
`P(m, n) = s.lcm (fun i => p i ^ (k i - 1) * P(p i, n))`. -/
theorem thm_main_prod {ι : Type*} (s : Finset ι) (p k : ι → ℕ) (n : ℕ) [NeZero n]
    (hp_dist : (s : Set ι).Pairwise (fun i j => p i ≠ p j))
    (hp_prime : ∀ i ∈ s, (p i).Prime)
    (hp_odd : ∀ i ∈ s, 2 < p i)
    (hp_nw : ∀ i ∈ s, ¬ IsWieferichPrime (p i))
    (hk : ∀ i ∈ s, 1 ≤ k i) :
    period (∏ i ∈ s, p i ^ k i) n =
      s.lcm (fun i => p i ^ (k i - 1) * period (p i) n) := by
  have hf_pos : ∀ i ∈ s, 0 < p i ^ k i := fun i hi => pow_pos (hp_prime i hi).pos (k i)
  have hf_cop : (s : Set ι).Pairwise (fun i j => Nat.Coprime (p i ^ k i) (p j ^ k j)) := by
    intro i hi j hj hij
    have hcop_p : Nat.Coprime (p i) (p j) :=
      (Nat.coprime_primes (hp_prime i hi) (hp_prime j hj)).mpr (hp_dist hi hj hij)
    exact hcop_p.pow (k i) (k j)
  rw [thm_multiplicity s (fun i => p i ^ k i) n hf_pos hf_cop]
  refine Finset.lcm_congr rfl fun i hi => ?_
  exact thm_power_primes (hp_prime i hi) (hp_odd i hi) (hp_nw i hi) (hk i hi)

/-- Main theorem: for `m > 0` and `n > 0`, if every prime factor `p` of `m` is odd (`p > 2`)
and non-Wieferich, then
`P(m, n) = m.primeFactors.lcm (fun p => p ^ (m.factorization p - 1) * P(p, n))`. -/
theorem thm_main {m n : ℕ} [NeZero n] (hm : 0 < m)
    (hodd : ∀ p ∈ m.primeFactors, 2 < p)
    (hnw : ∀ p ∈ m.primeFactors, ¬ IsWieferichPrime p) :
    period m n =
      m.primeFactors.lcm (fun p => p ^ (m.factorization p - 1) * period p n) := by
  have hprod : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
    have h := Nat.prod_factorization_pow_eq_self hm.ne'
    rwa [Finsupp.prod, Nat.support_factorization] at h
  conv_lhs => rw [← hprod]
  exact thm_main_prod m.primeFactors id m.factorization n
    (fun _ _ _ _ hpq => hpq)
    (fun p hp => Nat.prime_of_mem_primeFactors hp)
    hodd hnw
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hm.ne'
      (Nat.dvd_of_mem_primeFactors hp))

private theorem not_isWieferichPrime_three : ¬ IsWieferichPrime 3 := by
  rw [isWieferichPrime_iff]
  decide

private theorem not_isWieferichPrime_five : ¬ IsWieferichPrime 5 := by
  rw [isWieferichPrime_iff]
  decide

/-- Concrete composite non-Wieferich instantiation of `thm_main` at `m = 15 = 3 * 5, n = 4`. -/
theorem period_fifteen_four : period 15 4 = Nat.lcm (period 3 4) (period 5 4) := by
  have h15 : (15 : ℕ) = 3 * 5 := by norm_num
  have hfac : (15 : ℕ).primeFactors = {3, 5} := by
    rw [h15, Nat.primeFactors_mul (by decide) (by decide), Nat.prime_three.primeFactors,
      Nat.prime_five.primeFactors]
    rfl
  have hodd : ∀ p ∈ (15 : ℕ).primeFactors, 2 < p := by
    rw [hfac]
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  have hnw : ∀ p ∈ (15 : ℕ).primeFactors, ¬ IsWieferichPrime p := by
    rw [hfac]
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact not_isWieferichPrime_three
    · exact not_isWieferichPrime_five
  have hmain := thm_main (m := 15) (n := 4) (by decide) hodd hnw
  have hv3 : (15 : ℕ).factorization 3 = 1 := by
    rw [h15, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.prime_three.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide)]
  have hv5 : (15 : ℕ).factorization 5 = 1 := by
    rw [h15, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.prime_five.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide)]
  rw [hfac, Finset.lcm_insert, Finset.lcm_singleton, lcm_eq_nat_lcm, normalize_eq, hv3, hv5]
    at hmain
  simpa using hmain

/-- Concrete composite prime-power instantiation of `thm_main` at `m = 45 = 3 ^ 2 * 5, n = 4`,
exercising both distinct odd non-Wieferich prime factors and prime exponent `k = 2 > 1`. -/
theorem period_forty_five_four : period 45 4 = Nat.lcm (3 * period 3 4) (period 5 4) := by
  have h45 : (45 : ℕ) = 3 ^ 2 * 5 := by norm_num
  have hfac : (45 : ℕ).primeFactors = {3, 5} := by
    rw [h45, Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_pow 3 (by decide),
      Nat.prime_three.primeFactors, Nat.prime_five.primeFactors]
    rfl
  have hodd : ∀ p ∈ (45 : ℕ).primeFactors, 2 < p := by
    rw [hfac]
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  have hnw : ∀ p ∈ (45 : ℕ).primeFactors, ¬ IsWieferichPrime p := by
    rw [hfac]
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact not_isWieferichPrime_three
    · exact not_isWieferichPrime_five
  have hmain := thm_main (m := 45) (n := 4) (by decide) hodd hnw
  have hv3 : (45 : ℕ).factorization 3 = 2 := by
    rw [h45, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.prime_three.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide)]
  have hv5 : (45 : ℕ).factorization 5 = 1 := by
    rw [h45, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.prime_five.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide)]
  rw [hfac, Finset.lcm_insert, Finset.lcm_singleton, lcm_eq_nat_lcm, normalize_eq, hv3, hv5]
    at hmain
  simpa using hmain

end Papers.arxiv_1905_01765

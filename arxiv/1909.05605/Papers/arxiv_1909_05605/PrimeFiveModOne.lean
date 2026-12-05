module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myunghyun Jung, Donggyun Kim, "Dynamic
   Structures of Monomials on $p$-adic Integers for Small Primes $p$", arXiv:1909.05605,
   https://arxiv.org/abs/1909.05605. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1909_05605.PrimeFive

import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Growing Cycles and Minimal Decompositions on $\mathbb{Z}_5$ ($m \equiv 1 \pmod 5$)

This module formalizes under standard Lean axioms the $m \equiv 1 \pmod 5$ growing-cycle counts
and Fan--Liao minimal decompositions from Section 5 of Myunghyun Jung and Donggyun Kim,
*Dynamic Structures of Monomials on $p$-adic Integers for Small Primes $p$* (`arXiv:1909.05605`):

1. **Growing cycles at every level $L \ge t + 1$** (where $t = \nu_5(m - 1) \ge 1$):
   - $m \equiv 1 \pmod{20}$ (`prop_Z5_mod20_eq_1`): $16 \cdot 5^{t - 1}$ growing $1$-cycles.
   - $m \equiv 6 \pmod{10}$ (`prop_Z5_mod10_eq_6`): $4 \cdot 5^{t - 1}$ growing $1$-cycles.
   - $m \equiv 11 \pmod{20}$ (`prop_Z5_mod20_eq_11`): $8 \cdot 5^{t - 1}$ growing $1$-cycles and
     $4 \cdot 5^{t - 1}$ growing $2$-cycles.
2. **Minimal decompositions of $\mathbb{Z}_5$ for $x \mapsto x^m$**:
   - $m \equiv 1 \pmod{20}$ (`minCompZ5Mod20Eq1`, `thm_Z5_mod20_eq_1`): fixed points
     $\{0, \pm 1, \pm \mathfrak{i}\}$, single-ball minimal components around
     $\pm 1, \pm \mathfrak{i}$, and attracting basin $5\mathbb{Z}_5$ of $\{0\}$.
   - $m \equiv 6 \pmod{10}$ (`minCompZ5Mod10Eq6`, `thm_Z5_mod10_eq_6`): fixed points $\{0, 1\}$,
     single-ball minimal components around $1$, attracting basin $5\mathbb{Z}_5$ of $\{0\}$, and
     $(2 + 5\mathbb{Z}_5) \cup (3 + 5\mathbb{Z}_5) \cup (4 + 5\mathbb{Z}_5)$ contained in the
     attracting basin of $1 + 5\mathbb{Z}_5$.
   - $m \equiv 11 \pmod{20}$ (`minCompZ5Mod20Eq11`, `thm_Z5_mod20_eq_11`): periodic points
     $\{0, \pm 1, \pm \mathfrak{i}\}$ (with fixed points $\{0, \pm 1\}$ and $2$-cycle
     $\{\mathfrak{i}, -\mathfrak{i}\}$), single-ball minimal components around $\pm 1$, two-ball
     minimal components around $\pm \mathfrak{i}$, and attracting basin $5\mathbb{Z}_5$ of $\{0\}$.

## Main declarations

- `Papers.arxiv_1909_05605.rootUnitZ5`,
  `Papers.arxiv_1909_05605.prop_Z5_mod20_eq_1`,
  `Papers.arxiv_1909_05605.prop_Z5_mod10_eq_6`,
  `Papers.arxiv_1909_05605.prop_Z5_mod20_eq_11`.
- `Papers.arxiv_1909_05605.minCompZ5Mod20Eq1`,
  `Papers.arxiv_1909_05605.thm_Z5_mod20_eq_1`,
  `Papers.arxiv_1909_05605.minCompZ5Mod10Eq6`,
  `Papers.arxiv_1909_05605.thm_Z5_mod10_eq_6`,
  `Papers.arxiv_1909_05605.minCompZ5Mod20Eq11`,
  `Papers.arxiv_1909_05605.thm_Z5_mod20_eq_11`.

## Source correspondence

- Section 5, Proposition 5.2 (1)--(3):
  `prop_Z5_mod20_eq_1`, `prop_Z5_mod10_eq_6`, `prop_Z5_mod20_eq_11`.
- Section 5, Theorem 5.3 (1)--(3):
  `minCompZ5Mod20Eq1`, `thm_Z5_mod20_eq_1`, `minCompZ5Mod10Eq6`, `thm_Z5_mod10_eq_6`,
  `minCompZ5Mod20Eq11`, `thm_Z5_mod20_eq_11`.

## Formalization Notes

None in the definitions and results formalized in this module.
-/

@[expose] public section

open Filter Set Polynomial
open scoped Topology

namespace Papers.arxiv_1909_05605

/-! ### 1. $5$-adic Valuation Laws and Growing-Cycle Helpers -/

section ModFiveOneHelpers

/-- The four nonzero Teichmüller $4$-th roots of unity in $\mathbb{Z}_5$:
`rootUnitZ5 0 = 1`, `rootUnitZ5 1 = -1`, `rootUnitZ5 2 = padicFiveI`, and
`rootUnitZ5 3 = -padicFiveI`. -/
noncomputable def rootUnitZ5 (j : Fin 4) : ℤ_[5] :=
  match j.val with
  | 0 => 1
  | 1 => -1
  | 2 => padicFiveI
  | _ => -padicFiveI

lemma rootUnitZ5_def (j : Fin 4) :
    rootUnitZ5 j =
      match j.val with
      | 0 => 1
      | 1 => -1
      | 2 => padicFiveI
      | _ => -padicFiveI := rfl

@[simp, grind =]
lemma rootUnitZ5_zero : rootUnitZ5 0 = 1 := rfl

@[simp, grind =]
lemma rootUnitZ5_one : rootUnitZ5 1 = -1 := rfl

@[simp, grind =]
lemma rootUnitZ5_two : rootUnitZ5 2 = padicFiveI := rfl

@[simp, grind =]
lemma rootUnitZ5_three : rootUnitZ5 3 = -padicFiveI := rfl

private lemma rootUnitZ5_pow_four (j : Fin 4) : rootUnitZ5 j ^ 4 = 1 := by
  rcases j with ⟨_ | _ | _ | _ | k, hk⟩
  · exact one_pow 4
  · change (-1 : ℤ_[5]) ^ 4 = 1; norm_num
  · exact padicFiveI_pow_four
  · change (-padicFiveI) ^ 4 = 1
    rw [show (-padicFiveI) ^ 4 = padicFiveI ^ 4 by ring, padicFiveI_pow_four]
  · omega

private lemma toZMod_rootUnitZ5 (j : Fin 4) :
    PadicInt.toZMod (rootUnitZ5 j) =
      match j.val with
      | 0 => 1
      | 1 => 4
      | 2 => 2
      | _ => 3 := by
  rcases j with ⟨_ | _ | _ | _ | k, hk⟩
  · exact map_one _
  · change PadicInt.toZMod (-1 : ℤ_[5]) = 4; rw [map_neg, map_one]; decide
  · exact toZMod_padicFiveI
  · exact toZMod_neg_padicFiveI
  · omega

private lemma disjoint_padicBall_rootUnitZ5 :
    Pairwise (fun j₁ j₂ : Fin 4 ↦
      Disjoint (padicBall 5 (rootUnitZ5 j₁) 1) (padicBall 5 (rootUnitZ5 j₂) 1)) := by
  intro j₁ j₂ hne
  refine disjoint_padicBall_five_one fun heq ↦ hne ?_
  rw [toZMod_rootUnitZ5, toZMod_rootUnitZ5] at heq
  rcases j₁ with ⟨_ | _ | _ | _ | k₁, hk₁⟩ <;> rcases j₂ with ⟨_ | _ | _ | _ | k₂, hk₂⟩
  all_goals first | rfl | omega | (exfalso; dsimp only at heq; revert heq; decide)

private lemma zmod_five_cases (r : ZMod 5) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
  revert r; decide

private lemma zmod_five_pow_four_of_ne_zero {r : ZMod 5} (hr : r ≠ 0) : r ^ 4 = 1 := by
  rcases zmod_five_cases r with rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hr rfl)
  all_goals decide

private lemma zmod_five_pow_mod_four {r : ZMod 5} (hr : r ≠ 0) (m : ℕ) :
    r ^ m = r ^ (m % 4) := by
  conv_lhs =>
    rw [← Nat.div_add_mod m 4, pow_add, pow_mul, zmod_five_pow_four_of_ne_zero hr, one_pow,
      one_mul]

private lemma five_dvd_iff_toZMod_eq_zero (x : ℤ_[5]) :
    (5 : ℤ_[5]) ∣ x ↔ PadicInt.toZMod x = 0 :=
  (PadicInt.toZMod_eq_zero_iff_dvd (p := 5) x).symm

private lemma five_pow_dvd_iff_le_enatVal (n : ℕ) (x : ℤ_[5]) :
    (5 : ℤ_[5]) ^ n ∣ x ↔ (n : ℕ∞) ≤ PadicInt.enatVal x := by
  simpa using (PadicInt.le_enatVal_iff_pow_dvd (p := 5) x n).symm

private lemma exists_pow_five_mul_not_dvd_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    ∃ k : ℕ, n = 5 ^ padicValNat 5 n * k ∧ ¬ 5 ∣ k := by
  let t := padicValNat 5 n
  have hv : PadicInt.enatVal (n : ℤ_[5]) = (t : ℕ∞) :=
    PadicInt.enatVal_natCast_eq_padicValNat hn
  have hiff : ∀ r : ℕ, (5 : ℤ_[5]) ^ r ∣ (n : ℤ_[5]) ↔ 5 ^ r ∣ n := fun r ↦ by
    simpa using PadicInt.pow_p_dvd_natCast_iff (p := 5) r n
  have hdvd : 5 ^ t ∣ n := by rw [← hiff t, five_pow_dvd_iff_le_enatVal, hv]
  have hndvd : ¬ 5 ^ (t + 1) ∣ n := by
    rw [← hiff (t + 1), five_pow_dvd_iff_le_enatVal, hv]
    exact mod_cast Nat.not_succ_le_self t
  rcases hdvd with ⟨k, hk⟩
  refine ⟨k, hk, fun h5k ↦ hndvd ?_⟩
  rcases h5k with ⟨q, rfl⟩
  exact ⟨q, by rw [hk, pow_succ]; ring⟩

private lemma one_le_padicValNat_five_of_dvd {n : ℕ} (hn : n ≠ 0) (h5 : 5 ∣ n) :
    1 ≤ padicValNat 5 n := by
  have hv : PadicInt.enatVal (n : ℤ_[5]) = (padicValNat 5 n : ℕ∞) :=
    PadicInt.enatVal_natCast_eq_padicValNat hn
  have hle : ((1 : ℕ) : ℕ∞) ≤ PadicInt.enatVal (n : ℤ_[5]) := by
    rw [← five_pow_dvd_iff_le_enatVal, pow_one]
    have hiff := PadicInt.pow_p_dvd_natCast_iff (p := 5) 1 n
    simp only [pow_one, Nat.cast_ofNat] at hiff
    exact hiff.mpr h5
  rw [hv] at hle
  exact Nat.cast_le.mp hle

private noncomputable def subballCenter5 (ζ : ℤ_[5]) (t l : ℕ) (a : Fin (5 ^ (t - 1)))
    (i : Fin 4) : ℤ_[5] :=
  ζ + (5 : ℤ_[5]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[5]) +
    (5 : ℤ_[5]) ^ (l + 2) * (a.val : ℤ_[5])

private lemma puncturedSubball_eq_padicBall_center (ζ : ℤ_[5]) (t l : ℕ)
    (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    puncturedSubball ζ t l a i = padicBall 5 (subballCenter5 ζ t l a i) (t + l + 1) := by
  rw [puncturedSubball_def]; rfl

private lemma cycleCylinder_singleton_toZModPow_Z5 (L : ℕ) (c : ℤ_[5]) :
    cycleCylinder L {PadicInt.toZModPow L c} = padicBall 5 c L := by
  ext x
  rw [mem_cycleCylinder_iff, Finset.mem_singleton, mem_padicBall_iff_toZModPow]

private lemma cycleCylinder_pair_toZModPow_Z5 (L : ℕ) (c₁ c₂ : ℤ_[5]) :
    cycleCylinder L {PadicInt.toZModPow L c₁, PadicInt.toZModPow L c₂} =
      padicBall 5 c₁ L ∪ padicBall 5 c₂ L := by
  ext x
  simp only [mem_cycleCylinder_iff, Finset.mem_insert, Finset.mem_singleton, Set.mem_union,
    mem_padicBall_iff_toZModPow]

private lemma mem_padicBall_neg_iff {c x : ℤ_[5]} {L : ℕ} :
    x ∈ padicBall 5 (-c) L ↔ -x ∈ padicBall 5 c L := by
  rw [mem_padicBall_iff, mem_padicBall_iff, show -x - c = -(x - -c) by ring, dvd_neg]

private lemma monomialPoly_eval_iter_two (m : ℕ) (x : ℤ_[5]) :
    (fun y ↦ (monomialPoly 5 m).eval y)^[2] x = x ^ (m ^ 2) := by
  rw [eval_monomialPoly, monomialMap_iterate]

private lemma enatVal_pow_sub_one_of_root_Z5 {ζ x : ℤ_[5]} {t k : ℕ}
    (hζ4 : ζ ^ 4 = 1) (hx : x ∈ padicBall 5 ζ 1) (hxne : x ≠ ζ)
    (hk : ¬ 5 ∣ k) (hζe : ζ ^ (5 ^ t * k) = 1) :
    PadicInt.enatVal (x ^ (5 ^ t * k) - 1) = PadicInt.enatVal (x - ζ) + (t : ℕ∞) := by
  have hge1 : (1 : ℕ∞) ≤ PadicInt.enatVal (x - ζ) := mem_padicBall_iff_enatVal.mp hx
  have hne_top : PadicInt.enatVal (x - ζ) ≠ ⊤ :=
    (PadicInt.enatVal_ne_top_iff _).mpr (sub_ne_zero.mpr hxne)
  let r : ℕ := (PadicInt.enatVal (x - ζ)).toNat
  have hr_eq : PadicInt.enatVal (x - ζ) = (r : ℕ∞) := (ENat.natCast_toNat hne_top).symm
  have hr1 : 1 ≤ r := by exact_mod_cast (hr_eq ▸ hge1)
  rcases enatVal_eq_natCast_iff_dvd.mp hr_eq with ⟨hdvd_r, hndvd_r1⟩
  let u : ℤ_[5] := divideByPPow 5 r (x - ζ)
  have hu_mul : (5 : ℤ_[5]) ^ r * u = x - ζ := pow_mul_divideByPPow hdvd_r
  have hu_ndvd : ¬ (5 : ℤ_[5]) ∣ u := fun hdu ↦ hndvd_r1 <| by
    rw [pow_succ, ← hu_mul]; exact mul_dvd_mul_left _ hdu
  have hζu_ndvd : ¬ (5 : ℤ_[5]) ∣ ζ ^ 3 * u := fun hdu ↦ hu_ndvd <| by
    rcases hdu with ⟨q, hq⟩
    refine ⟨ζ * q, ?_⟩
    calc u = ζ ^ 4 * u := by rw [hζ4, one_mul]
      _ = ζ * (ζ ^ 3 * u) := by ring
      _ = 5 * (ζ * q) := by rw [hq]; ring
  have hx_eq : x = ζ * (1 + (5 : ℤ_[5]) ^ r * (ζ ^ 3 * u)) := by
    calc x = ζ + (x - ζ) := by ring
      _ = ζ + ζ ^ 4 * ((5 : ℤ_[5]) ^ r * u) := by rw [hζ4, one_mul, hu_mul]
      _ = ζ * (1 + (5 : ℤ_[5]) ^ r * (ζ ^ 3 * u)) := by ring
  rw [hr_eq, hx_eq, mul_pow, hζe, one_mul,
    enatVal_one_add_five_pow_mul_pow_five_pow_mul_sub_one hr1 hk hζu_ndvd, Nat.cast_add]

private lemma enatVal_pow_succ_sub_self_Z5 {ζ x : ℤ_[5]} {t k : ℕ}
    (hζ4 : ζ ^ 4 = 1) (hx : x ∈ padicBall 5 ζ 1) (hxne : x ≠ ζ)
    (hk : ¬ 5 ∣ k) (hζe : ζ ^ (5 ^ t * k) = 1) :
    PadicInt.enatVal (x ^ (5 ^ t * k + 1) - x) = PadicInt.enatVal (x - ζ) + (t : ℕ∞) := by
  have hx_ndvd : ¬ (5 : ℤ_[5]) ∣ x := fun h5x ↦ by
    have hζ0 : PadicInt.toZMod ζ = 0 :=
      (mem_padicBall_five_one_iff_toZMod.mp hx).symm.trans ((five_dvd_iff_toZMod_eq_zero x).mp h5x)
    have h10 : (1 : ZMod 5) = 0 := by
      calc (1 : ZMod 5) = PadicInt.toZMod (ζ ^ 4) := by rw [hζ4, map_one]
        _ = (PadicInt.toZMod ζ) ^ 4 := map_pow _ _ _
        _ = 0 := by rw [hζ0]; decide
    exact one_ne_zero h10
  have hval_x : PadicInt.enatVal x = 0 := by
    change PadicInt.enatVal x = ((0 : ℕ) : ℕ∞)
    rw [enatVal_eq_natCast_iff_dvd]
    exact ⟨by simp, by simpa using hx_ndvd⟩
  have hfac : x ^ (5 ^ t * k + 1) - x = x * (x ^ (5 ^ t * k) - 1) := by rw [pow_succ']; ring
  rw [hfac, PadicInt.enatVal_mul, hval_x, zero_add,
    enatVal_pow_sub_one_of_root_Z5 hζ4 hx hxne hk hζe]

private lemma enatVal_monomial_sub_self_mod5_eq_1 {m t : ℕ} (hm : 2 ≤ m)
    (ht_eq : padicValNat 5 (m - 1) = t) {ζ x : ℤ_[5]} (hζ4 : ζ ^ 4 = 1) (hζm : ζ ^ (m - 1) = 1)
    (hx : x ∈ padicBall 5 ζ 1) (hxne : x ≠ ζ) :
    PadicInt.enatVal (x ^ m - x) = PadicInt.enatVal (x - ζ) + (t : ℕ∞) := by
  rcases exists_pow_five_mul_not_dvd_of_ne_zero (by omega : m - 1 ≠ 0) with ⟨k, hk_eq, hk5⟩
  rw [ht_eq] at hk_eq
  have hm_eq : m = 5 ^ t * k + 1 := by omega
  rw [hk_eq] at hζm
  conv_lhs => rw [hm_eq]
  exact enatVal_pow_succ_sub_self_Z5 hζ4 hx hxne hk5 hζm

private lemma enatVal_monomial_sq_sub_self_mod5_eq_1 {m t : ℕ} (hm : 2 ≤ m) (hm5 : m % 5 = 1)
    (ht_eq : padicValNat 5 (m - 1) = t) {ζ x : ℤ_[5]} (hζ4 : ζ ^ 4 = 1)
    (hζm2 : ζ ^ (m ^ 2 - 1) = 1) (hx : x ∈ padicBall 5 ζ 1) (hxne : x ≠ ζ) :
    PadicInt.enatVal (x ^ (m ^ 2) - x) = PadicInt.enatVal (x - ζ) + (t : ℕ∞) := by
  rcases exists_pow_five_mul_not_dvd_of_ne_zero (by omega : m - 1 ≠ 0) with ⟨k, hk_eq, hk5⟩
  rw [ht_eq] at hk_eq
  have hm2_ge : 4 ≤ m ^ 2 := by nlinarith
  have hm2_sub : m ^ 2 - 1 = 5 ^ t * (k * (m + 1)) := by
    have hmul : (m - 1) * (m + 1) = m ^ 2 - 1 := by
      zify [show 1 ≤ m by omega, show 1 ≤ m ^ 2 by omega]; ring
    calc m ^ 2 - 1 = (m - 1) * (m + 1) := hmul.symm
      _ = 5 ^ t * k * (m + 1) := by rw [hk_eq]
      _ = 5 ^ t * (k * (m + 1)) := mul_assoc _ _ _
  have hk'_ndvd : ¬ 5 ∣ k * (m + 1) := fun h ↦ by
    rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp h with h1 | h2
    · exact hk5 h1
    · omega
  have hm2_eq : m ^ 2 = 5 ^ t * (k * (m + 1)) + 1 := by omega
  rw [hm2_sub] at hζm2
  conv_lhs => rw [hm2_eq]
  exact enatVal_pow_succ_sub_self_Z5 hζ4 hx hxne hk'_ndvd hζm2

private lemma dvd_monomial_sub_neg_of_root_neg_Z5 {m t r : ℕ} (hm : 2 ≤ m)
    (ht_eq : padicValNat 5 (m - 1) = t) (hr : 1 ≤ r) {ζ x : ℤ_[5]} (hζ4 : ζ ^ 4 = 1)
    (hζm : ζ ^ (m - 1) = -1) (hx : x ∈ padicBall 5 ζ r) :
    (5 : ℤ_[5]) ^ (t + r) ∣ x ^ m - (-x) := by
  rcases exists_pow_five_mul_not_dvd_of_ne_zero (by omega : m - 1 ≠ 0) with ⟨k, hk_eq, _⟩
  rw [ht_eq] at hk_eq
  rcases mem_padicBall_iff_exists.mp hx with ⟨u, rfl⟩
  simp only [Nat.cast_ofNat]
  let w : ℤ_[5] := ζ ^ 3 * u
  have hx_eq : ζ + (5 : ℤ_[5]) ^ r * u = ζ * (1 + (5 : ℤ_[5]) ^ r * w) := by
    dsimp only [w]
    calc ζ + (5 : ℤ_[5]) ^ r * u
      _ = ζ + ζ ^ 4 * ((5 : ℤ_[5]) ^ r * u) := by rw [hζ4, one_mul]
      _ = ζ * (1 + (5 : ℤ_[5]) ^ r * (ζ ^ 3 * u)) := by ring
  rcases dvd_one_add_five_pow_mul_pow_five_pow_mul_sub hr w t k with ⟨v, hv⟩
  have hpow_dvd : (5 : ℤ_[5]) ^ (t + r) ∣ (1 + (5 : ℤ_[5]) ^ r * w) ^ (5 ^ t * k) - 1 := by
    refine ⟨(k : ℤ_[5]) * w + 5 * v, ?_⟩
    rw [show t + r = r + t by omega]
    rw [pow_succ] at hv
    linear_combination hv
  have hfac : (ζ + (5 : ℤ_[5]) ^ r * u) ^ m - -(ζ + (5 : ℤ_[5]) ^ r * u) =
      -(ζ + (5 : ℤ_[5]) ^ r * u) * ((1 + (5 : ℤ_[5]) ^ r * w) ^ (5 ^ t * k) - 1) := by
    have hm_eq : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm_eq, pow_succ', hx_eq, mul_pow, hζm, ← hx_eq]
    rw [hk_eq]
    ring
  rw [hfac]
  exact dvd_mul_of_dvd_right hpow_dvd _

private lemma growsAtLevel_singleton_of_enatVal_mod5_eq_1 {m L : ℕ} (hm5 : m % 5 = 1)
    (hL : 1 ≤ L) {ζ x : ℤ_[5]} (hζm : ζ ^ (m - 1) = 1) (hx : x ∈ padicBall 5 ζ 1)
    (hv : PadicInt.enatVal (x ^ m - x) = (L : ℕ∞)) :
    GrowsAtLevel (monomialPoly 5 m) L 1 {PadicInt.toZModPow L x} := by
  rcases enatVal_eq_natCast_iff_dvd.mp hv with ⟨hdvd, hndvd⟩
  have hcyc : IsCycleAtLevel (monomialPoly 5 m) L 1 {PadicInt.toZModPow L x} := by
    rw [isCycleAtLevel_singleton_iff, evalModPow_toZModPow, eval_monomialPoly_apply,
      monomialMap_apply]
    exact ⟨hL, ((PadicInt.toZModPow_eq_iff_dvd_sub L).mpr hdvd).symm⟩
  rw [growsAtLevel_iff_exists]
  refine ⟨hcyc, x, Finset.mem_singleton_self _, ?_, ?_⟩
  · rw [cycleMultiplier_one, eval_derivative_monomialPoly, map_mul, map_natCast, map_pow,
      mem_padicBall_five_one_iff_toZMod.mp hx, ← map_pow, hζm, map_one, mul_one,
      ← ZMod.natCast_mod m 5, hm5]
    simp
  · intro h0
    apply hndvd
    have h5 : (5 : ℤ_[5]) ∣ cycleShift (monomialPoly 5 m) L 1 x :=
      (five_dvd_iff_toZMod_eq_zero _).mpr h0
    have hmul := mul_dvd_mul_left ((5 : ℤ_[5]) ^ L) h5
    have hps := pow_mul_cycleShift hcyc (Finset.mem_singleton_self _)
    simp only [Nat.cast_ofNat, eval_monomialPoly_apply, monomialMap_apply,
      Function.iterate_one] at hps
    rwa [← pow_succ, hps] at hmul

private lemma growsAtLevel_one_of_subballCenter5 {m t : ℕ} (hm : 2 ≤ m) (hm5 : m % 5 = 1)
    (ht_eq : padicValNat 5 (m - 1) = t) {ζ : ℤ_[5]} (hζ4 : ζ ^ 4 = 1) (hζm : ζ ^ (m - 1) = 1)
    (l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    GrowsAtLevel (monomialPoly 5 m) (t + l + 1) 1
      {PadicInt.toZModPow (t + l + 1) (subballCenter5 ζ t l a i)} := by
  have ht1 : 1 ≤ t := ht_eq ▸ one_le_padicValNat_five_of_dvd (by omega) (by omega)
  let c := subballCenter5 ζ t l a i
  have hc_sub : c ∈ puncturedSubball ζ t l a i := by
    rw [puncturedSubball_eq_padicBall_center]; exact center_mem_padicBall 5 c (t + l + 1)
  have hv_c := enatVal_sub_eq_of_mem_puncturedSubball ht1 hc_sub
  have hc_ball : c ∈ padicBall 5 ζ 1 := by
    rw [mem_padicBall_iff_enatVal, hv_c]; exact_mod_cast (by omega : 1 ≤ l + 1)
  have hc_ne : c ≠ ζ := fun h ↦ by
    rw [h, sub_self, PadicInt.enatVal_zero] at hv_c
    exact ENat.natCast_ne_top _ hv_c.symm
  have hv_fc : PadicInt.enatVal (c ^ m - c) = ((t + l + 1 : ℕ) : ℕ∞) := by
    rw [enatVal_monomial_sub_self_mod5_eq_1 hm ht_eq hζ4 hζm hc_ball hc_ne, hv_c, ← Nat.cast_add]
    exact congrArg Nat.cast (by omega)
  exact growsAtLevel_singleton_of_enatVal_mod5_eq_1 hm5 (by omega) hζm hc_ball hv_fc

private lemma isMinimalSubset_puncturedSubball {m t : ℕ} (hm : 2 ≤ m) (hm5 : m % 5 = 1)
    (ht_eq : padicValNat 5 (m - 1) = t) {ζ : ℤ_[5]} (hζ4 : ζ ^ 4 = 1) (hζm : ζ ^ (m - 1) = 1)
    (l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    Dynamics.IsMinimalSubset (monomialMap 5 m) (puncturedSubball ζ t l a i) := by
  have ht1 : 1 ≤ t := ht_eq ▸ one_le_padicValNat_five_of_dvd (by omega) (by omega)
  have hg := growsAtLevel_one_of_subballCenter5 hm hm5 ht_eq hζ4 hζm l a i
  have h := isMinimalSubset_of_growsAtLevel (by decide : 3 ≤ 5) (by omega : 2 ≤ t + l + 1) hg
  rwa [eval_monomialPoly, cycleCylinder_singleton_toZModPow_Z5,
    ← puncturedSubball_eq_padicBall_center] at h

private lemma exists_subballCenter5_of_growsAtLevel_one {m t l : ℕ} (hm : 2 ≤ m) (hm5 : m % 5 = 1)
    (ht_eq : padicValNat 5 (m - 1) = t) {ζ x : ℤ_[5]} (hζ4 : ζ ^ 4 = 1) (hζm : ζ ^ (m - 1) = 1)
    (hx_ball : x ∈ padicBall 5 ζ 1)
    (hg : GrowsAtLevel (monomialPoly 5 m) (t + l + 1) 1 {PadicInt.toZModPow (t + l + 1) x}) :
    ∃ (a : Fin (5 ^ (t - 1))) (i : Fin 4),
      PadicInt.toZModPow (t + l + 1) x =
        PadicInt.toZModPow (t + l + 1) (subballCenter5 ζ t l a i) := by
  have ht1 : 1 ≤ t := ht_eq ▸ one_le_padicValNat_five_of_dvd (by omega) (by omega)
  have hx_cyl : x ∈ cycleCylinder (t + l + 1) {PadicInt.toZModPow (t + l + 1) x} :=
    Finset.mem_singleton_self _
  have hb0 : PadicInt.toZMod (cycleShift (monomialPoly 5 m) (t + l + 1) 1 x) ≠ 0 :=
    (hg.2 x hx_cyl).2
  have hval_b : cycleValB (monomialPoly 5 m) (t + l + 1) 1 x = 0 := by
    change PadicInt.enatVal (cycleShift (monomialPoly 5 m) (t + l + 1) 1 x) = ((0 : ℕ) : ℕ∞)
    rw [enatVal_eq_natCast_iff_dvd]
    exact ⟨by simp, by simpa [five_dvd_iff_toZMod_eq_zero] using hb0⟩
  have hv_fx : PadicInt.enatVal (x ^ m - x) = ((t + l + 1 : ℕ) : ℕ∞) := by
    have h := enatVal_iterate_sub_eq_add_cycleValB hg.1 hx_cyl
    rw [hval_b, add_zero] at h
    simpa [eval_monomialPoly_apply] using h
  have hxne : x ≠ ζ := fun hxeq ↦ by
    have hfix : x ^ m = x := by
      rw [hxeq, show m = (m - 1) + 1 by omega, pow_succ', hζm, mul_one]
    rw [hfix, sub_self, PadicInt.enatVal_zero] at hv_fx
    exact ENat.natCast_ne_top _ hv_fx.symm
  have hx_mem : x ∈ padicBall 5 ζ 1 \ {ζ} := ⟨hx_ball, hxne⟩
  rw [← biUnion_puncturedSubball ζ ht1, Set.mem_iUnion] at hx_mem
  rcases hx_mem with ⟨l', hx_mem⟩
  rw [Set.mem_iUnion] at hx_mem
  rcases hx_mem with ⟨a, hx_mem⟩
  rw [Set.mem_iUnion] at hx_mem
  rcases hx_mem with ⟨i, hx_sub⟩
  have hv_sub := enatVal_sub_eq_of_mem_puncturedSubball ht1 hx_sub
  have hveq : PadicInt.enatVal (x ^ m - x) = ((l' + 1 + t : ℕ) : ℕ∞) := by
    rw [enatVal_monomial_sub_self_mod5_eq_1 hm ht_eq hζ4 hζm hx_ball hxne, hv_sub, ← Nat.cast_add]
  have hl_eq : l' = l := by
    have hcast : l' + 1 + t = t + l + 1 := by exact_mod_cast hveq.symm.trans hv_fx
    omega
  subst l'
  refine ⟨a, i, ?_⟩
  rw [puncturedSubball_eq_padicBall_center, mem_padicBall_iff_toZModPow] at hx_sub
  exact hx_sub

private lemma eq_of_toZModPow_subballCenter5_eq (ζ : ℤ_[5]) {t : ℕ} (ht : 1 ≤ t) (l : ℕ)
    {a₁ a₂ : Fin (5 ^ (t - 1))} {i₁ i₂ : Fin 4}
    (hto : PadicInt.toZModPow (t + l + 1) (subballCenter5 ζ t l a₁ i₁) =
      PadicInt.toZModPow (t + l + 1) (subballCenter5 ζ t l a₂ i₂)) :
    a₁ = a₂ ∧ i₁ = i₂ := by
  let c₁ := subballCenter5 ζ t l a₁ i₁
  have hc₁_mem₁ : c₁ ∈ puncturedSubball ζ t l a₁ i₁ := by
    rw [puncturedSubball_eq_padicBall_center]; exact center_mem_padicBall 5 c₁ (t + l + 1)
  have hc₁_mem₂ : c₁ ∈ puncturedSubball ζ t l a₂ i₂ := by
    rw [puncturedSubball_eq_padicBall_center, mem_padicBall_iff_toZModPow]; exact hto
  by_contra hne
  have hne' : (l, a₁, i₁) ≠ (l, a₂, i₂) := fun h ↦ by
    have h2 : (a₁, i₁) = (a₂, i₂) := congrArg Prod.snd h
    exact hne ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  exact Set.disjoint_left.mp (pairwise_disjoint_puncturedSubball ζ ht hne') hc₁_mem₁ hc₁_mem₂

private lemma ncard_growsAtLevel_one_of_roots {m t L d : ℕ} (hm : 2 ≤ m) (hm5 : m % 5 = 1)
    (ht_eq : padicValNat 5 (m - 1) = t) (hL : t + 1 ≤ L) (roots : Fin d → ℤ_[5])
    (h4 : ∀ j, roots j ^ 4 = 1) (hm_root : ∀ j, roots j ^ (m - 1) = 1)
    (hdisj : Pairwise (fun j₁ j₂ ↦ Disjoint (padicBall 5 (roots j₁) 1) (padicBall 5 (roots j₂) 1)))
    (hcover : ∀ x : ℤ_[5], PadicInt.toZMod x ≠ 0 → (PadicInt.toZMod x) ^ m = PadicInt.toZMod x →
      ∃ j, x ∈ padicBall 5 (roots j) 1) :
    {σ : Finset (ZMod (5 ^ L)) | GrowsAtLevel (monomialPoly 5 m) L 1 σ}.ncard =
      4 * d * 5 ^ (t - 1) := by
  have ht1 : 1 ≤ t := ht_eq ▸ one_le_padicValNat_five_of_dvd (by omega) (by omega)
  obtain ⟨l, rfl⟩ : ∃ l, L = t + l + 1 := ⟨L - t - 1, by omega⟩
  let φ : Fin (5 ^ (t - 1)) × Fin 4 × Fin d → Finset (ZMod (5 ^ (t + l + 1))) :=
    fun p ↦ {PadicInt.toZModPow (t + l + 1) (subballCenter5 (roots p.2.2) t l p.1 p.2.1)}
  have hset : {σ : Finset (ZMod (5 ^ (t + l + 1))) |
      GrowsAtLevel (monomialPoly 5 m) (t + l + 1) 1 σ} = Set.range φ := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_range, Prod.exists, φ]
    constructor
    · intro hg
      rcases Finset.card_eq_one.mp hg.1.card_eq with ⟨u, rfl⟩
      rcases ZMod.ringHom_surjective (PadicInt.toZModPow (p := 5) (t + l + 1)) u with ⟨x, rfl⟩
      have hx_cyl : x ∈ cycleCylinder (t + l + 1) {PadicInt.toZModPow (t + l + 1) x} :=
        Finset.mem_singleton_self _
      have ha1 := (hg.2 x hx_cyl).1
      have hx_ne0 : PadicInt.toZMod x ≠ 0 := fun hx0 ↦ by
        rw [cycleMultiplier_one, eval_derivative_monomialPoly, map_mul, map_pow, hx0,
          zero_pow (by omega : m - 1 ≠ 0), mul_zero] at ha1
        exact zero_ne_one ha1
      have hrm : (PadicInt.toZMod x) ^ m = PadicInt.toZMod x := by
        have hdvd : (5 : ℤ_[5]) ^ (t + l + 1) ∣ x ^ m - x := by
          simpa [eval_monomialPoly_apply] using dvd_iterate_sub_of_mem_cycleCylinder hg.1 hx_cyl
        have hdvd1 : (5 : ℤ_[5]) ∣ x ^ m - x :=
          (dvd_pow_self (5 : ℤ_[5]) (by omega)).trans hdvd
        have h0 := (five_dvd_iff_toZMod_eq_zero _).mp hdvd1
        rw [map_sub, map_pow, sub_eq_zero] at h0
        exact h0
      rcases hcover x hx_ne0 hrm with ⟨j, hx_ball⟩
      rcases exists_subballCenter5_of_growsAtLevel_one hm hm5 ht_eq (h4 j) (hm_root j)
        hx_ball hg with ⟨a, i, hto⟩
      exact ⟨a, i, j, by rw [hto]⟩
    · rintro ⟨a, i, j, rfl⟩
      exact growsAtLevel_one_of_subballCenter5 hm hm5 ht_eq (h4 j) (hm_root j) l a i
  have hinj : Function.Injective φ := by
    rintro ⟨a₁, i₁, j₁⟩ ⟨a₂, i₂, j₂⟩ hφ
    have hto := Finset.singleton_injective hφ
    let c₁ := subballCenter5 (roots j₁) t l a₁ i₁
    have hc₁_mem₁ : c₁ ∈ puncturedSubball (roots j₁) t l a₁ i₁ := by
      rw [puncturedSubball_eq_padicBall_center]; exact center_mem_padicBall 5 c₁ (t + l + 1)
    have hc₁_mem₂ : c₁ ∈ puncturedSubball (roots j₂) t l a₂ i₂ := by
      rw [puncturedSubball_eq_padicBall_center, mem_padicBall_iff_toZModPow]; exact hto
    have hj_eq : j₁ = j₂ := by
      by_contra hne
      have hb₁ : c₁ ∈ padicBall 5 (roots j₁) 1 := by
        rw [mem_padicBall_iff_enatVal, enatVal_sub_eq_of_mem_puncturedSubball ht1 hc₁_mem₁]
        exact_mod_cast (by omega : 1 ≤ l + 1)
      have hb₂ : c₁ ∈ padicBall 5 (roots j₂) 1 := by
        rw [mem_padicBall_iff_enatVal, enatVal_sub_eq_of_mem_puncturedSubball ht1 hc₁_mem₂]
        exact_mod_cast (by omega : 1 ≤ l + 1)
      exact Set.disjoint_left.mp (hdisj hne) hb₁ hb₂
    subst hj_eq
    rcases eq_of_toZModPow_subballCenter5_eq (roots j₁) ht1 l hto with ⟨rfl, rfl⟩
    rfl
  rw [hset, Set.ncard_range_of_injective hinj]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  ring

private lemma padicFiveI_pow_mod20_eq_11 {m : ℕ} (hm : 2 ≤ m) (hm20 : m % 20 = 11) :
    padicFiveI ^ (m - 1) = -1 ∧ padicFiveI ^ (m ^ 2 - 1) = 1 := by
  have hm2_ge : 4 ≤ m ^ 2 := by nlinarith
  have h4 : (m ^ 2 - 1) % 4 = 0 := by
    have hsq : m ^ 2 % 4 = 1 := by rw [sq, Nat.mul_mod, show m % 4 = 3 by omega]
    omega
  exact ⟨by rw [padicFiveI_pow_mod_four, show (m - 1) % 4 = 2 by omega, padicFiveI_sq],
    by rw [padicFiveI_pow_mod_four, h4, pow_zero]⟩

private lemma dvd_subballCenter5_padicFiveI_mod20_eq_11 {m t : ℕ} (hm : 2 ≤ m)
    (hm20 : m % 20 = 11) (ht_eq : padicValNat 5 (m - 1) = t) (l : ℕ)
    (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    let c := subballCenter5 padicFiveI t l a i
    (5 : ℤ_[5]) ^ (t + l + 1) ∣ c ^ m - (-c) := by
  intro c
  have ht1 : 1 ≤ t := ht_eq ▸ one_le_padicValNat_five_of_dvd (by omega) (by omega)
  have hc_sub : c ∈ puncturedSubball padicFiveI t l a i := by
    rw [puncturedSubball_eq_padicBall_center]; exact center_mem_padicBall 5 c (t + l + 1)
  have hc_l1 : c ∈ padicBall 5 padicFiveI (l + 1) := by
    rw [mem_padicBall_iff_enatVal, enatVal_sub_eq_of_mem_puncturedSubball ht1 hc_sub]
  simpa only [add_assoc] using
    dvd_monomial_sub_neg_of_root_neg_Z5 hm ht_eq (by omega : 1 ≤ l + 1) padicFiveI_pow_four
      (padicFiveI_pow_mod20_eq_11 hm hm20).1 hc_l1

private lemma growsAtLevel_pair_of_subballCenter5_mod20_eq_11 {m t : ℕ} (hm : 2 ≤ m)
    (hm20 : m % 20 = 11) (ht_eq : padicValNat 5 (m - 1) = t) (l : ℕ)
    (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    let c := subballCenter5 padicFiveI t l a i
    GrowsAtLevel (monomialPoly 5 m) (t + l + 1) 2
      {PadicInt.toZModPow (t + l + 1) c, PadicInt.toZModPow (t + l + 1) (-c)} := by
  intro c
  have hm5 : m % 5 = 1 := by omega
  have ht1 : 1 ≤ t := ht_eq ▸ one_le_padicValNat_five_of_dvd (by omega) (by omega)
  have hodd : Odd m := Nat.odd_iff.mpr (by omega)
  have him2 : padicFiveI ^ (m ^ 2 - 1) = 1 := (padicFiveI_pow_mod20_eq_11 hm hm20).2
  have hc_sub : c ∈ puncturedSubball padicFiveI t l a i := by
    rw [puncturedSubball_eq_padicBall_center]; exact center_mem_padicBall 5 c (t + l + 1)
  have hv_c := enatVal_sub_eq_of_mem_puncturedSubball ht1 hc_sub
  have hc_ball : c ∈ padicBall 5 padicFiveI 1 := by
    rw [mem_padicBall_iff_enatVal, hv_c]; exact_mod_cast (by omega : 1 ≤ l + 1)
  have hc_ne : c ≠ padicFiveI := fun h ↦ by
    rw [h, sub_self, PadicInt.enatVal_zero] at hv_c
    exact ENat.natCast_ne_top _ hv_c.symm
  have hdvd_cm : (5 : ℤ_[5]) ^ (t + l + 1) ∣ c ^ m - (-c) :=
    dvd_subballCenter5_padicFiveI_mod20_eq_11 hm hm20 ht_eq l a i
  have hdvd_ncm : (5 : ℤ_[5]) ^ (t + l + 1) ∣ (-c) ^ m - c := by
    have heq : (-c) ^ m - c = -(c ^ m - (-c)) := by rw [hodd.neg_pow]; ring
    rw [heq, dvd_neg]; exact hdvd_cm
  have hne_mod :
      PadicInt.toZModPow (t + l + 1) c ≠ PadicInt.toZModPow (t + l + 1) (-c) := fun h ↦ by
    have h1 := congrArg (ZMod.castHom (dvd_pow_self 5 (by omega : t + l + 1 ≠ 0)) (ZMod 5)) h
    rw [ZMod.castHom_apply, ZMod.castHom_apply,
      PadicInt.cast_toZModPow_eq_toZMod (by omega), PadicInt.cast_toZModPow_eq_toZMod (by omega),
      map_neg, mem_padicBall_five_one_iff_toZMod.mp hc_ball, toZMod_padicFiveI] at h1
    exact (by decide : (2 : ZMod 5) ≠ -2) h1
  have hcyc : IsCycleAtLevel (monomialPoly 5 m) (t + l + 1) 2
      {PadicInt.toZModPow (t + l + 1) c, PadicInt.toZModPow (t + l + 1) (-c)} := by
    rw [isCycleAtLevel_pair_iff]
    refine ⟨by omega, hne_mod, ?_, ?_⟩
    · rw [evalModPow_toZModPow, eval_monomialPoly_apply, monomialMap_apply]
      exact ((PadicInt.toZModPow_eq_iff_dvd_sub (t + l + 1)).mpr hdvd_cm).symm
    · rw [evalModPow_toZModPow, eval_monomialPoly_apply, monomialMap_apply]
      exact ((PadicInt.toZModPow_eq_iff_dvd_sub (t + l + 1)).mpr hdvd_ncm).symm
  have hv_c2 : PadicInt.enatVal (c ^ (m ^ 2) - c) = ((t + l + 1 : ℕ) : ℕ∞) := by
    rw [enatVal_monomial_sq_sub_self_mod5_eq_1 hm hm5 ht_eq padicFiveI_pow_four him2 hc_ball hc_ne,
      hv_c, ← Nat.cast_add]
    exact congrArg Nat.cast (by omega)
  have hndvd : ¬ (5 : ℤ_[5]) ^ (t + l + 1 + 1) ∣ c ^ (m ^ 2) - c :=
    (enatVal_eq_natCast_iff_dvd.mp hv_c2).2
  rw [growsAtLevel_iff_exists]
  refine ⟨hcyc, c, by simp [mem_cycleCylinder_iff], ?_, ?_⟩
  · rw [cycleMultiplier_monomialPoly 5 m 2, map_mul, map_natCast, map_pow,
      mem_padicBall_five_one_iff_toZMod.mp hc_ball, ← map_pow, him2, map_one, mul_one,
      ← ZMod.natCast_mod (m ^ 2) 5, show m ^ 2 % 5 = 1 by rw [sq, Nat.mul_mod, hm5]]
    simp
  · intro h0
    apply hndvd
    have h5 : (5 : ℤ_[5]) ∣ cycleShift (monomialPoly 5 m) (t + l + 1) 2 c :=
      (five_dvd_iff_toZMod_eq_zero _).mpr h0
    have hmul := mul_dvd_mul_left ((5 : ℤ_[5]) ^ (t + l + 1)) h5
    have hps := pow_mul_cycleShift hcyc (x := c) (by simp [mem_cycleCylinder_iff])
    rw [monomialPoly_eval_iter_two] at hps
    simp only [Nat.cast_ofNat] at hps
    rwa [← pow_succ, hps] at hmul

private lemma isMinimalSubset_twoBall_mod20_eq_11 {m t : ℕ} (hm : 2 ≤ m) (hm20 : m % 20 = 11)
    (ht_eq : padicValNat 5 (m - 1) = t) (l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    let c := subballCenter5 padicFiveI t l a i
    Dynamics.IsMinimalSubset (monomialMap 5 m)
      (padicBall 5 c (t + l + 1) ∪ padicBall 5 (-c) (t + l + 1)) := by
  intro c
  have ht1 : 1 ≤ t := ht_eq ▸ one_le_padicValNat_five_of_dvd (by omega) (by omega)
  have hg := growsAtLevel_pair_of_subballCenter5_mod20_eq_11 hm hm20 ht_eq l a i
  have h := isMinimalSubset_of_growsAtLevel (by decide : 3 ≤ 5) (by omega : 2 ≤ t + l + 1) hg
  rwa [eval_monomialPoly, cycleCylinder_pair_toZModPow_Z5] at h

private lemma exists_subballCenter5_of_growsAtLevel_two_mod20_eq_11 {m t l : ℕ} (hm : 2 ≤ m)
    (hm20 : m % 20 = 11) (ht_eq : padicValNat 5 (m - 1) = t)
    {σ : Finset (ZMod (5 ^ (t + l + 1)))}
    (hg : GrowsAtLevel (monomialPoly 5 m) (t + l + 1) 2 σ) :
    ∃ (a : Fin (5 ^ (t - 1))) (i : Fin 4),
      let c := subballCenter5 padicFiveI t l a i
      σ = {PadicInt.toZModPow (t + l + 1) c, PadicInt.toZModPow (t + l + 1) (-c)} := by
  have hm5 : m % 5 = 1 := by omega
  have ht1 : 1 ≤ t := ht_eq ▸ one_le_padicValNat_five_of_dvd (by omega) (by omega)
  have hm2_ge : 4 ≤ m ^ 2 := by nlinarith
  have hm1_even : Even (m - 1) := ⟨(m - 1) / 2, by omega⟩
  have hm2_even : Even (m ^ 2 - 1) := by
    have : (m ^ 2 - 1) % 2 = 0 := by
      have hsq : m ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, show m % 2 = 1 by omega]
      omega
    exact ⟨(m ^ 2 - 1) / 2, by omega⟩
  have him2 : padicFiveI ^ (m ^ 2 - 1) = 1 := (padicFiveI_pow_mod20_eq_11 hm hm20).2
  rcases Finset.card_eq_two.mp hg.1.card_eq with ⟨u, v, huv, rfl⟩
  rcases isCycleAtLevel_pair_iff.mp hg.1 with ⟨-, -, hfu, _⟩
  rcases ZMod.ringHom_surjective (PadicInt.toZModPow (p := 5) (t + l + 1)) u with ⟨x, rfl⟩
  have hx_cyl : x ∈ cycleCylinder (t + l + 1) {PadicInt.toZModPow (t + l + 1) x, v} := by
    simp [mem_cycleCylinder_iff]
  have hno_fixed_root : ∀ {ζ : ℤ_[5]}, ζ ^ 4 = 1 → ζ ^ (m - 1) = 1 → ζ ^ (m ^ 2 - 1) = 1 →
      x ∈ padicBall 5 ζ 1 → False := fun {ζ} hζ4 hζm hζm2 hxζ ↦ by
    have hdvd2 : (5 : ℤ_[5]) ^ (t + l + 1) ∣ x ^ (m ^ 2) - x := by
      have h := dvd_iterate_sub_of_mem_cycleCylinder hg.1 hx_cyl
      rw [monomialPoly_eval_iter_two] at h
      simpa only [Nat.cast_ofNat] using h
    have hdvd1 : (5 : ℤ_[5]) ^ (t + l + 1) ∣ x ^ m - x := by
      by_cases hx_eq : x = ζ
      · have hfix : x ^ m = x := by
          rw [hx_eq, show m = (m - 1) + 1 by omega, pow_succ', hζm, mul_one]
        rw [hfix, sub_self]; exact dvd_zero _
      · rw [five_pow_dvd_iff_le_enatVal] at hdvd2 ⊢
        rw [enatVal_monomial_sub_self_mod5_eq_1 hm ht_eq hζ4 hζm hxζ hx_eq,
          ← enatVal_monomial_sq_sub_self_mod5_eq_1 hm hm5 ht_eq hζ4 hζm2 hxζ hx_eq]
        exact hdvd2
    have hfix_mod : evalModPow (monomialPoly 5 m) (t + l + 1) (PadicInt.toZModPow (t + l + 1) x) =
        PadicInt.toZModPow (t + l + 1) x := by
      rw [evalModPow_toZModPow, eval_monomialPoly_apply, monomialMap_apply]
      exact ((PadicInt.toZModPow_eq_iff_dvd_sub (t + l + 1)).mpr hdvd1).symm
    exact huv (hfu.symm.trans hfix_mod).symm
  have hw_ex : ∃ w : ℤ_[5], w ∈ cycleCylinder (t + l + 1) {PadicInt.toZModPow (t + l + 1) x, v} ∧
      w ∈ padicBall 5 padicFiveI 1 := by
    rcases zmod_five_cases (PadicInt.toZMod x) with h0 | h1 | h2 | h3 | h4
    · exfalso
      have ha1 := (hg.2 x hx_cyl).1
      rw [cycleMultiplier_monomialPoly 5 m 2, map_mul, map_pow, h0,
        zero_pow (by omega : m ^ 2 - 1 ≠ 0), mul_zero] at ha1
      exact zero_ne_one ha1
    · exact False.elim (hno_fixed_root (one_pow 4) (one_pow _) (one_pow _)
        (by rw [mem_padicBall_five_one_iff_toZMod, map_one]; exact h1))
    · exact ⟨x, hx_cyl, by rw [mem_padicBall_five_one_iff_toZMod, toZMod_padicFiveI]; exact h2⟩
    · refine ⟨x ^ m, ?_, ?_⟩
      · rw [mem_cycleCylinder_iff, ← monomialMap_apply, ← eval_monomialPoly_apply,
          ← evalModPow_toZModPow, hfu]
        simp
      · rw [mem_padicBall_five_one_iff_toZMod, toZMod_padicFiveI, map_pow, h3,
          zmod_five_pow_mod_four (by decide : (3 : ZMod 5) ≠ 0), show m % 4 = 3 by omega]
        decide
    · exact False.elim (hno_fixed_root (by norm_num) hm1_even.neg_one_pow hm2_even.neg_one_pow
        (by rw [mem_padicBall_five_one_iff_toZMod, map_neg, map_one, h4]; decide))
  rcases hw_ex with ⟨w, hw_cyl, hw_ball⟩
  have hb0 : PadicInt.toZMod (cycleShift (monomialPoly 5 m) (t + l + 1) 2 w) ≠ 0 :=
    (hg.2 w hw_cyl).2
  have hval_b : cycleValB (monomialPoly 5 m) (t + l + 1) 2 w = 0 := by
    change PadicInt.enatVal (cycleShift (monomialPoly 5 m) (t + l + 1) 2 w) = ((0 : ℕ) : ℕ∞)
    rw [enatVal_eq_natCast_iff_dvd]
    exact ⟨by simp, by simpa [five_dvd_iff_toZMod_eq_zero] using hb0⟩
  have hv_fw : PadicInt.enatVal (w ^ (m ^ 2) - w) = ((t + l + 1 : ℕ) : ℕ∞) := by
    have h := enatVal_iterate_sub_eq_add_cycleValB hg.1 hw_cyl
    rw [monomialPoly_eval_iter_two, hval_b, add_zero] at h
    exact h
  have hw_ne : w ≠ padicFiveI := fun hweq ↦ by
    have hfix : w ^ (m ^ 2) = w := by
      rw [hweq, show m ^ 2 = (m ^ 2 - 1) + 1 by omega, pow_succ', him2, mul_one]
    rw [hfix, sub_self, PadicInt.enatVal_zero] at hv_fw
    exact ENat.natCast_ne_top _ hv_fw.symm
  have hw_mem : w ∈ padicBall 5 padicFiveI 1 \ {padicFiveI} := ⟨hw_ball, hw_ne⟩
  rw [← biUnion_puncturedSubball padicFiveI ht1, Set.mem_iUnion] at hw_mem
  rcases hw_mem with ⟨l', hw_mem⟩
  rw [Set.mem_iUnion] at hw_mem
  rcases hw_mem with ⟨a, hw_mem⟩
  rw [Set.mem_iUnion] at hw_mem
  rcases hw_mem with ⟨i, hw_sub⟩
  have hv_sub := enatVal_sub_eq_of_mem_puncturedSubball ht1 hw_sub
  have hveq : PadicInt.enatVal (w ^ (m ^ 2) - w) = ((l' + 1 + t : ℕ) : ℕ∞) := by
    rw [enatVal_monomial_sq_sub_self_mod5_eq_1 hm hm5 ht_eq padicFiveI_pow_four him2 hw_ball hw_ne,
      hv_sub, ← Nat.cast_add]
  have hl_eq : l' = l := by
    have hcast : l' + 1 + t = t + l + 1 := by exact_mod_cast hveq.symm.trans hv_fw
    omega
  subst l'
  let c := subballCenter5 padicFiveI t l a i
  have hwc : PadicInt.toZModPow (t + l + 1) w = PadicInt.toZModPow (t + l + 1) c := by
    rw [puncturedSubball_eq_padicBall_center, mem_padicBall_iff_toZModPow] at hw_sub
    exact hw_sub
  have hfc : evalModPow (monomialPoly 5 m) (t + l + 1) (PadicInt.toZModPow (t + l + 1) c) =
      PadicInt.toZModPow (t + l + 1) (-c) := by
    rw [evalModPow_toZModPow, eval_monomialPoly_apply, monomialMap_apply]
    exact ((PadicInt.toZModPow_eq_iff_dvd_sub (t + l + 1)).mpr
      (dvd_subballCenter5_padicFiveI_mod20_eq_11 hm hm20 ht_eq l a i)).symm
  refine ⟨a, i, ?_⟩
  have horb := (hg.1.forall_mem (PadicInt.toZModPow (t + l + 1) w) hw_cyl).2.2
  rw [horb, hwc]
  ext z
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨j, hj, rfl⟩
    interval_cases j
    · exact Or.inl rfl
    · exact Or.inr (by simpa using hfc)
  · rintro (rfl | rfl)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, by simpa using hfc⟩

end ModFiveOneHelpers

/-! ### 2. Growing-Cycle Counts for $m \equiv 1 \pmod 5$ -/

section PropModFiveOne

/-- For $m \ge 2$ with $m \equiv 1 \pmod{20}$ and $t = \nu_5(m - 1)$, the monomial polynomial
$X^m$ over $\mathbb{Z}_5$ has exactly $16 \cdot 5^{t - 1}$ growing $1$-cycles at every level
$L \ge t + 1$. -/
theorem prop_Z5_mod20_eq_1 {m : ℕ} (hm : 2 ≤ m) (hm20 : m % 20 = 1) {L : ℕ}
    (hL : padicValNat 5 (m - 1) + 1 ≤ L) :
    {σ : Finset (ZMod (5 ^ L)) | GrowsAtLevel (monomialPoly 5 m) L 1 σ}.ncard =
      16 * 5 ^ (padicValNat 5 (m - 1) - 1) := by
  generalize ht_eq : padicValNat 5 (m - 1) = t at hL ⊢
  have hcard := ncard_growsAtLevel_one_of_roots hm (by omega : m % 5 = 1) ht_eq hL rootUnitZ5
    rootUnitZ5_pow_four
    (fun j ↦ by
      rcases (by omega : 4 ∣ m - 1) with ⟨q, hq⟩
      rw [hq, pow_mul, rootUnitZ5_pow_four j, one_pow])
    disjoint_padicBall_rootUnitZ5
    (fun x hx0 _ ↦ by
      rcases zmod_five_cases (PadicInt.toZMod x) with h0 | h1 | h2 | h3 | h4
      · exact False.elim (hx0 h0)
      · exact ⟨0, by rw [mem_padicBall_five_one_iff_toZMod, rootUnitZ5_zero, map_one]; exact h1⟩
      · exact ⟨2, by
          rw [mem_padicBall_five_one_iff_toZMod, rootUnitZ5_two, toZMod_padicFiveI]; exact h2⟩
      · exact ⟨3, by
          rw [mem_padicBall_five_one_iff_toZMod, rootUnitZ5_three, toZMod_neg_padicFiveI]; exact h3⟩
      · exact ⟨1, by
          rw [mem_padicBall_five_one_iff_toZMod, rootUnitZ5_one, map_neg, map_one, h4]; decide⟩)
  simpa only [show 4 * 4 = 16 by norm_num] using hcard

/-- For $m \ge 2$ with $m \equiv 6 \pmod{10}$ and $t = \nu_5(m - 1)$, the monomial polynomial
$X^m$ over $\mathbb{Z}_5$ has exactly $4 \cdot 5^{t - 1}$ growing $1$-cycles at every level
$L \ge t + 1$. -/
theorem prop_Z5_mod10_eq_6 {m : ℕ} (hm : 2 ≤ m) (hm10 : m % 10 = 6) {L : ℕ}
    (hL : padicValNat 5 (m - 1) + 1 ≤ L) :
    {σ : Finset (ZMod (5 ^ L)) | GrowsAtLevel (monomialPoly 5 m) L 1 σ}.ncard =
      4 * 5 ^ (padicValNat 5 (m - 1) - 1) := by
  generalize ht_eq : padicValNat 5 (m - 1) = t at hL ⊢
  have hm4_cases : m % 4 = 0 ∨ m % 4 = 2 := by omega
  have hcard := ncard_growsAtLevel_one_of_roots hm (by omega : m % 5 = 1) ht_eq hL
    (fun _ : Fin 1 ↦ (1 : ℤ_[5])) (fun _ ↦ one_pow 4) (fun _ ↦ one_pow _)
    (fun j₁ j₂ hne ↦ False.elim (hne (Subsingleton.elim j₁ j₂)))
    (fun x hx0 hrm ↦ ⟨0, by
      rw [mem_padicBall_five_one_iff_toZMod, map_one]
      rw [zmod_five_pow_mod_four hx0 m] at hrm
      rcases hm4_cases with hm4 | hm4 <;> rw [hm4] at hrm
      · simpa using hrm.symm
      · rcases zmod_five_cases (PadicInt.toZMod x) with h0 | h1 | h2 | h3 | h4
        · exact False.elim (hx0 h0)
        · exact h1
        · exfalso; rw [h2] at hrm; exact (by decide : (2 : ZMod 5) ^ 2 ≠ 2) hrm
        · exfalso; rw [h3] at hrm; exact (by decide : (3 : ZMod 5) ^ 2 ≠ 3) hrm
        · exfalso; rw [h4] at hrm; exact (by decide : (4 : ZMod 5) ^ 2 ≠ 4) hrm⟩)
  simpa only [mul_one] using hcard

/-- For $m \ge 2$ with $m \equiv 11 \pmod{20}$ and $t = \nu_5(m - 1)$, the monomial polynomial
$X^m$ over $\mathbb{Z}_5$ has exactly $8 \cdot 5^{t - 1}$ growing $1$-cycles and
$4 \cdot 5^{t - 1}$ growing $2$-cycles at every level $L \ge t + 1$. -/
theorem prop_Z5_mod20_eq_11 {m : ℕ} (hm : 2 ≤ m) (hm20 : m % 20 = 11) {L : ℕ}
    (hL : padicValNat 5 (m - 1) + 1 ≤ L) :
    {σ : Finset (ZMod (5 ^ L)) | GrowsAtLevel (monomialPoly 5 m) L 1 σ}.ncard =
        8 * 5 ^ (padicValNat 5 (m - 1) - 1) ∧
      {σ : Finset (ZMod (5 ^ L)) | GrowsAtLevel (monomialPoly 5 m) L 2 σ}.ncard =
        4 * 5 ^ (padicValNat 5 (m - 1) - 1) := by
  generalize ht_eq : padicValNat 5 (m - 1) = t at hL ⊢
  have ht1 : 1 ≤ t := ht_eq ▸ one_le_padicValNat_five_of_dvd (by omega) (by omega)
  have hm1_even : Even (m - 1) := ⟨(m - 1) / 2, by omega⟩
  refine ⟨?_, ?_⟩
  · let sign5 : Fin 2 → ℤ_[5] := fun j ↦ match j.val with | 0 => 1 | _ => -1
    have hcard := ncard_growsAtLevel_one_of_roots hm (by omega : m % 5 = 1) ht_eq hL sign5
      (fun j ↦ by rcases j with ⟨_ | _ | k, hk⟩; exacts [one_pow 4, by norm_num [sign5], by omega])
      (fun j ↦ by
        rcases j with ⟨_ | _ | k, hk⟩
        · exact one_pow _
        · simpa [sign5] using hm1_even.neg_one_pow
        · omega)
      (fun j₁ j₂ hne ↦ by
        rcases j₁ with ⟨_ | _ | k₁, hk₁⟩ <;> rcases j₂ with ⟨_ | _ | k₂, hk₂⟩
        · exact False.elim (hne rfl)
        · exact disjoint_padicBall_five_one (by
            change PadicInt.toZMod (1 : ℤ_[5]) ≠ PadicInt.toZMod (-1 : ℤ_[5])
            rw [map_one, map_neg, map_one]; decide)
        · omega
        · exact disjoint_padicBall_five_one (by
            change PadicInt.toZMod (-1 : ℤ_[5]) ≠ PadicInt.toZMod (1 : ℤ_[5])
            rw [map_neg, map_one]; decide)
        · exact False.elim (hne rfl)
        · omega
        · omega
        · omega
        · omega)
      (fun x hx0 hrm ↦ by
        rw [zmod_five_pow_mod_four hx0 m, show m % 4 = 3 by omega] at hrm
        rcases zmod_five_cases (PadicInt.toZMod x) with h0 | h1 | h2 | h3 | h4
        · exact False.elim (hx0 h0)
        · exact ⟨0, by rw [mem_padicBall_five_one_iff_toZMod]; simpa [sign5] using h1⟩
        · exfalso; rw [h2] at hrm; exact (by decide : (2 : ZMod 5) ^ 3 ≠ 2) hrm
        · exfalso; rw [h3] at hrm; exact (by decide : (3 : ZMod 5) ^ 3 ≠ 3) hrm
        · exact ⟨1, by
            rw [mem_padicBall_five_one_iff_toZMod, h4]; change (4 : ZMod 5) = PadicInt.toZMod (-1)
            rw [map_neg, map_one]; decide⟩)
    simpa only [show 4 * 2 = 8 by norm_num] using hcard
  · obtain ⟨l, rfl⟩ : ∃ l, L = t + l + 1 := ⟨L - t - 1, by omega⟩
    let φ₂ : Fin (5 ^ (t - 1)) × Fin 4 → Finset (ZMod (5 ^ (t + l + 1))) :=
      fun p ↦
        let c := subballCenter5 padicFiveI t l p.1 p.2
        {PadicInt.toZModPow (t + l + 1) c, PadicInt.toZModPow (t + l + 1) (-c)}
    have hset₂ : {σ : Finset (ZMod (5 ^ (t + l + 1))) |
        GrowsAtLevel (monomialPoly 5 m) (t + l + 1) 2 σ} = Set.range φ₂ := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_range, Prod.exists, φ₂]
      exact ⟨fun hg ↦
          let ⟨a, i, hσ⟩ := exists_subballCenter5_of_growsAtLevel_two_mod20_eq_11 hm hm20 ht_eq hg
          ⟨a, i, hσ.symm⟩,
        fun ⟨a, i, hσ⟩ ↦ hσ ▸ growsAtLevel_pair_of_subballCenter5_mod20_eq_11 hm hm20 ht_eq l a i⟩
    have hinj₂ : Function.Injective φ₂ := by
      rintro ⟨a₁, i₁⟩ ⟨a₂, i₂⟩ hφ
      let c₁ := subballCenter5 padicFiveI t l a₁ i₁
      let c₂ := subballCenter5 padicFiveI t l a₂ i₂
      have hmem : PadicInt.toZModPow (t + l + 1) c₁ ∈ φ₂ (a₂, i₂) := by
        rw [← hφ]; simp [φ₂, c₁]
      change PadicInt.toZModPow (t + l + 1) c₁ ∈
          ({PadicInt.toZModPow (t + l + 1) c₂, PadicInt.toZModPow (t + l + 1) (-c₂)} :
            Finset (ZMod (5 ^ (t + l + 1)))) at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hto | hneg
      · rcases eq_of_toZModPow_subballCenter5_eq padicFiveI ht1 l hto with ⟨rfl, rfl⟩; rfl
      · exfalso
        have h1 := congrArg
          (ZMod.castHom (dvd_pow_self 5 (by omega : t + l + 1 ≠ 0)) (ZMod 5)) hneg
        rw [ZMod.castHom_apply, ZMod.castHom_apply,
          PadicInt.cast_toZModPow_eq_toZMod (by omega),
          PadicInt.cast_toZModPow_eq_toZMod (by omega), map_neg] at h1
        have hmod_c : ∀ (a : Fin (5 ^ (t - 1))) (i : Fin 4),
            PadicInt.toZMod (subballCenter5 padicFiveI t l a i) = 2 := fun a i ↦ by
          have hb : subballCenter5 padicFiveI t l a i ∈ padicBall 5 padicFiveI 1 := by
            rw [mem_padicBall_iff_enatVal, enatVal_sub_eq_of_mem_puncturedSubball ht1
              (by rw [puncturedSubball_eq_padicBall_center]; exact center_mem_padicBall 5 _ _)]
            exact_mod_cast (by omega : 1 ≤ l + 1)
          rw [mem_padicBall_five_one_iff_toZMod.mp hb, toZMod_padicFiveI]
        rw [hmod_c a₁ i₁, hmod_c a₂ i₂] at h1
        exact (by decide : (2 : ZMod 5) ≠ -2) h1
    rw [hset₂, Set.ncard_range_of_injective hinj₂]
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
    ring

end PropModFiveOne

/-! ### 3. Minimal Decompositions for $m \equiv 1 \pmod 5$ -/

section ThmModFiveOne

private lemma range_iterate_of_isFixedPt_Z5 {f : ℤ_[5] → ℤ_[5]} {z : ℤ_[5]}
    (hfix : Function.IsFixedPt f z) :
    (Set.range fun n : ℕ ↦ f^[n] z) = {z} := by
  ext y
  simp only [Set.mem_range, Set.mem_singleton_iff]
  exact ⟨fun ⟨n, hn⟩ ↦ hn ▸ hfix.iterate n, fun hy ↦ ⟨0, hy.symm⟩⟩

private lemma fixedPts_eq_of_isMinimalDecomposition_Z5 {ι : Type*} {f : ℤ_[5] → ℤ_[5]}
    {P : Set ℤ_[5]} {M : ι → Set ℤ_[5]} {B : Set ℤ_[5]}
    (hdec : IsMinimalDecomposition f P M B) (hPfix : ∀ y ∈ P, Function.IsFixedPt f y) :
    {x : ℤ_[5] | Function.IsFixedPt f x} = P := by
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ hPfix x hx)
  rw [hdec.2.2.2.1.1]
  exact ⟨1, Nat.one_pos, hx⟩

private lemma roots_five_partition_by_roots :
    let P : Set ℤ_[5] := {0, 1, -1, padicFiveI, -padicFiveI}
    let U : Set ℤ_[5] :=
      (padicBall 5 1 1 \ {1}) ∪ (padicBall 5 (-1) 1 \ {-1}) ∪
        (padicBall 5 padicFiveI 1 \ {padicFiveI}) ∪ (padicBall 5 (-padicFiveI) 1 \ {-padicFiveI})
    let B : Set ℤ_[5] := padicBall 5 0 1 \ {0}
    P ∪ U ∪ B = Set.univ ∧ Disjoint P U ∧ Disjoint P B ∧ Disjoint U B := by
  intro P U B
  rcases roots_five_partition with ⟨huniv, hdisj⟩
  have hU_rw : U = (padicBall 5 1 1 \ {1}) ∪ (padicBall 5 4 1 \ {-1}) ∪
      (padicBall 5 2 1 \ {padicFiveI}) ∪ (padicBall 5 3 1 \ {-padicFiveI}) := by
    dsimp only [U]
    rw [padicBall_neg_one_five_one, padicBall_padicFiveI_one, padicBall_neg_padicFiveI_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← huniv, hU_rw]; ext x; simp only [P, B, Set.mem_union]; tauto
  · rw [hU_rw]; exact hdisj.mono_right (fun x hx ↦ by simp only [Set.mem_union] at hx ⊢; tauto)
  · exact hdisj.mono_right (fun x hx ↦ by simp only [B, Set.mem_union] at hx ⊢; tauto)
  · rw [hU_rw, Set.disjoint_left]
    rintro x (((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) | ⟨hx, _⟩) ⟨hx0, _⟩
    · exact Set.disjoint_left.mp
        (disjoint_padicBall_five_one (by rw [map_zero, map_one]; decide)) hx0 hx
    all_goals
      exact Set.disjoint_left.mp
        (disjoint_padicBall_five_one (by rw [map_zero, map_ofNat]; decide)) hx0 hx

private lemma puncturedSubball_subset_ball_one {ζ : ℤ_[5]} {t l : ℕ} (ht : 1 ≤ t)
    {a : Fin (5 ^ (t - 1))} {i : Fin 4} :
    puncturedSubball ζ t l a i ⊆ padicBall 5 ζ 1 := fun _ hx ↦ by
  rw [mem_padicBall_iff_enatVal, enatVal_sub_eq_of_mem_puncturedSubball ht hx]
  exact_mod_cast (by omega : 1 ≤ l + 1)

private lemma isClopen_finset_isMinimal_puncturedSubball {m t : ℕ} (hm : 2 ≤ m) (hm5 : m % 5 = 1)
    (ht_eq : padicValNat 5 (m - 1) = t) {ζ : ℤ_[5]} (hζ4 : ζ ^ 4 = 1) (hζm : ζ ^ (m - 1) = 1)
    (l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    IsClopen (puncturedSubball ζ t l a i) ∧
      (∃ S : Finset (ℤ_[5] × ℕ), puncturedSubball ζ t l a i = ⋃ cl ∈ S, padicBall 5 cl.1 cl.2) ∧
      Dynamics.IsMinimalSubset (monomialMap 5 m) (puncturedSubball ζ t l a i) := by
  have heq := puncturedSubball_eq_padicBall_center ζ t l a i
  exact ⟨heq ▸ isClopen_padicBall 5 (subballCenter5 ζ t l a i) (t + l + 1),
    ⟨{(subballCenter5 ζ t l a i, t + l + 1)}, by rw [heq]; simp⟩,
    isMinimalSubset_puncturedSubball hm hm5 ht_eq hζ4 hζm l a i⟩

/-- Minimal component
$M_{l,a,i,j} = \zeta_j + 5^{l+1}(i + 1) + 5^{l+2} a + 5^{t+l+1}\mathbb{Z}_5$
of $x \mapsto x^m$ on $\mathbb{Z}_5$ when $m \equiv 1 \pmod{20}$ and $t = \nu_5(m - 1)$,
where $\zeta_0 = 1$, $\zeta_1 = -1$, $\zeta_2 = \mathfrak{i}$, $\zeta_3 = -\mathfrak{i}$. -/
noncomputable def minCompZ5Mod20Eq1 (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4)
    (j : Fin 4) : Set ℤ_[5] :=
  puncturedSubball (rootUnitZ5 j) t l a i

lemma minCompZ5Mod20Eq1_def (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) (j : Fin 4) :
    minCompZ5Mod20Eq1 t l a i j = puncturedSubball (rootUnitZ5 j) t l a i := rfl

@[simp, grind =]
lemma minCompZ5Mod20Eq1_zero (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    minCompZ5Mod20Eq1 t l a i 0 = puncturedSubball 1 t l a i := rfl

@[simp, grind =]
lemma minCompZ5Mod20Eq1_one (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    minCompZ5Mod20Eq1 t l a i 1 = puncturedSubball (-1) t l a i := rfl

@[simp, grind =]
lemma minCompZ5Mod20Eq1_two (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    minCompZ5Mod20Eq1 t l a i 2 = puncturedSubball padicFiveI t l a i := rfl

@[simp, grind =]
lemma minCompZ5Mod20Eq1_three (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    minCompZ5Mod20Eq1 t l a i 3 = puncturedSubball (-padicFiveI) t l a i := rfl

private lemma biUnion_minCompZ5Mod20Eq1 {t : ℕ} (ht : 1 ≤ t) :
    (⋃ idx : ℕ × Fin (5 ^ (t - 1)) × Fin 4 × Fin 4,
        minCompZ5Mod20Eq1 t idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) =
      (padicBall 5 1 1 \ {1}) ∪ (padicBall 5 (-1) 1 \ {-1}) ∪
        (padicBall 5 padicFiveI 1 \ {padicFiveI}) ∪
        (padicBall 5 (-padicFiveI) 1 \ {-padicFiveI}) := by
  rw [← biUnion_puncturedSubball 1 ht, ← biUnion_puncturedSubball (-1) ht,
    ← biUnion_puncturedSubball padicFiveI ht, ← biUnion_puncturedSubball (-padicFiveI) ht]
  ext x
  simp only [minCompZ5Mod20Eq1_def, Set.mem_iUnion, Set.mem_union, Prod.exists]
  constructor
  · rintro ⟨l, a, i, ⟨_ | _ | _ | _ | k, hk⟩, hx⟩
    · exact Or.inl (Or.inl (Or.inl ⟨l, a, i, hx⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨l, a, i, hx⟩))
    · exact Or.inl (Or.inr ⟨l, a, i, hx⟩)
    · exact Or.inr ⟨l, a, i, hx⟩
    · omega
  · rintro (((⟨l, a, i, hx⟩ | ⟨l, a, i, hx⟩) | ⟨l, a, i, hx⟩) | ⟨l, a, i, hx⟩)
    · exact ⟨l, a, i, 0, hx⟩
    · exact ⟨l, a, i, 1, hx⟩
    · exact ⟨l, a, i, 2, hx⟩
    · exact ⟨l, a, i, 3, hx⟩

private lemma pairwise_disjoint_minCompZ5Mod20Eq1 {t : ℕ} (ht : 1 ≤ t) :
    Pairwise (fun p q : ℕ × Fin (5 ^ (t - 1)) × Fin 4 × Fin 4 ↦
      Disjoint (minCompZ5Mod20Eq1 t p.1 p.2.1 p.2.2.1 p.2.2.2)
        (minCompZ5Mod20Eq1 t q.1 q.2.1 q.2.2.1 q.2.2.2)) := by
  rintro ⟨l₁, a₁, i₁, j₁⟩ ⟨l₂, a₂, i₂, j₂⟩ hne
  dsimp only
  rw [minCompZ5Mod20Eq1_def, minCompZ5Mod20Eq1_def]
  by_cases hj : j₁ = j₂
  · subst hj
    have hne' : (l₁, a₁, i₁) ≠ (l₂, a₂, i₂) := fun h ↦ hne <| by
      have hl : l₁ = l₂ := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      have ha : a₁ = a₂ := congrArg Prod.fst h2
      have hi : i₁ = i₂ := congrArg Prod.snd h2
      subst hl ha hi; rfl
    have hd := @pairwise_disjoint_puncturedSubball (rootUnitZ5 j₁) t ht (l₁, a₁, i₁) (l₂, a₂, i₂)
      hne'
    exact hd
  · exact (disjoint_padicBall_rootUnitZ5 hj).mono
      (puncturedSubball_subset_ball_one ht) (puncturedSubball_subset_ball_one ht)

/-- Minimal decomposition of $x \mapsto x^m$ on $\mathbb{Z}_5$ for $m \ge 2$ with
$m \equiv 1 \pmod{20}$: with $t = \nu_5(m - 1)$, $\mathbb{Z}_5$ decomposes into the fixed-point
set $\{0, 1, -1, \mathfrak{i}, -\mathfrak{i}\}$, the pairwise-disjoint minimal balls
`minCompZ5Mod20Eq1 t l a i j`, and the attracting-basin remainder $5\mathbb{Z}_5 \setminus \{0\}$
of $\{0\}$. -/
theorem thm_Z5_mod20_eq_1 {m : ℕ} (hm : 2 ≤ m) (hm20 : m % 20 = 1) :
    let t := padicValNat 5 (m - 1)
    IsMinimalDecomposition (monomialMap 5 m) ({0, 1, -1, padicFiveI, -padicFiveI} : Set ℤ_[5])
      (fun idx : ℕ × Fin (5 ^ (t - 1)) × Fin 4 × Fin 4 ↦
        minCompZ5Mod20Eq1 t idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)
      (padicBall 5 0 1 \ {0}) ∧
    {x : ℤ_[5] | Function.IsFixedPt (monomialMap 5 m) x} = {0, 1, -1, padicFiveI, -padicFiveI} ∧
    attractingBasin (monomialMap 5 m) {0} = padicBall 5 0 1 := by
  dsimp only
  generalize ht_eq : padicValNat 5 (m - 1) = t
  have hm5 : m % 5 = 1 := by omega
  have hm4 : m % 4 = 1 := by omega
  have ht1 : 1 ≤ t := ht_eq ▸ one_le_padicValNat_five_of_dvd (by omega) (by omega)
  have hodd : Odd m := Nat.odd_iff.mpr (by omega)
  have hroot_pow : ∀ j : Fin 4, (rootUnitZ5 j) ^ (m - 1) = 1 := fun j ↦ by
    rcases (by omega : 4 ∣ m - 1) with ⟨q, hq⟩
    rw [hq, pow_mul, rootUnitZ5_pow_four j, one_pow]
  have hfix0 : Function.IsFixedPt (monomialMap 5 m) 0 := zero_pow (by omega)
  have hfix1 : Function.IsFixedPt (monomialMap 5 m) 1 := one_pow m
  have hfixn1 : Function.IsFixedPt (monomialMap 5 m) (-1) := hodd.neg_one_pow
  have hfixi : Function.IsFixedPt (monomialMap 5 m) padicFiveI := by
    change padicFiveI ^ m = padicFiveI
    rw [padicFiveI_pow_mod_four, hm4, pow_one]
  have hfixni : Function.IsFixedPt (monomialMap 5 m) (-padicFiveI) := by
    change (-padicFiveI) ^ m = -padicFiveI
    rw [neg_padicFiveI_pow_mod_four, hm4, pow_one]
  have hbas0 : attractingBasin (monomialMap 5 m) {0} = padicBall 5 0 1 :=
    attractingBasin_monomialMap_zero 5 hm
  let P : Set ℤ_[5] := {0, 1, -1, padicFiveI, -padicFiveI}
  let M : ℕ × Fin (5 ^ (t - 1)) × Fin 4 × Fin 4 → Set ℤ_[5] :=
    fun idx ↦ minCompZ5Mod20Eq1 t idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
  let B : Set ℤ_[5] := padicBall 5 0 1 \ {0}
  rcases roots_five_partition_by_roots with ⟨huniv_r, hPU, hPB, hUB⟩
  rw [← biUnion_minCompZ5Mod20Eq1 ht1] at huniv_r hPU hUB
  have hPfix : ∀ y ∈ P, Function.IsFixedPt (monomialMap 5 m) y := by
    rintro y (rfl | rfl | rfl | rfl | rfl)
    exacts [hfix0, hfix1, hfixn1, hfixi, hfixni]
  have hM : ∀ idx, IsClopen (M idx) ∧
      (∃ S : Finset (ℤ_[5] × ℕ), M idx = ⋃ cl ∈ S, padicBall 5 cl.1 cl.2) ∧
      Dynamics.IsMinimalSubset (monomialMap 5 m) (M idx) := fun ⟨l, a, i, j⟩ ↦
    isClopen_finset_isMinimal_puncturedSubball hm hm5 ht_eq (rootUnitZ5_pow_four j)
      (hroot_pow j) l a i
  have hdec : IsMinimalDecomposition (monomialMap 5 m) P M B :=
    isMinimalDecomposition_of_components huniv_r hPU hPB hUB
      (pairwise_disjoint_minCompZ5Mod20Eq1 ht1)
      (fun y hy ↦ ⟨1, Nat.one_pos, hPfix y hy⟩)
      (fun y hy ↦ by rw [(hPfix y hy).eq]; exact hy)
      (Set.toFinite _) hM
      (fun x hxB ↦ Or.inl ⟨0, by simp [P], by
        rw [range_iterate_of_isFixedPt_Z5 hfix0, hbas0]; exact hxB.1⟩)
  exact ⟨hdec, fixedPts_eq_of_isMinimalDecomposition_Z5 hdec hPfix, hbas0⟩

/-- Minimal component $M_{l,a,i} = 1 + 5^{l+1}(i + 1) + 5^{l+2} a + 5^{t+l+1}\mathbb{Z}_5$
of $x \mapsto x^m$ on $\mathbb{Z}_5$ when $m \equiv 6 \pmod{10}$ and $t = \nu_5(m - 1)$. -/
noncomputable def minCompZ5Mod10Eq6 (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) : Set ℤ_[5] :=
  puncturedSubball 1 t l a i

lemma minCompZ5Mod10Eq6_def (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    minCompZ5Mod10Eq6 t l a i = puncturedSubball 1 t l a i := rfl

private lemma mapsTo_monomialMap_ball_one_Z5 (m : ℕ) :
    Set.MapsTo (monomialMap 5 m) (padicBall 5 1 1) (padicBall 5 1 1) := by
  intro x hx
  rw [mem_padicBall_five_one_iff_toZMod] at hx ⊢
  rw [monomialMap_apply, map_pow, hx, map_one, one_pow]

private lemma mem_padicBall_one_iterate_two_of_even_Z5 {m : ℕ} (hm2 : 2 ∣ m) {x : ℤ_[5]}
    (hx : PadicInt.toZMod x ≠ 0) :
    (monomialMap 5 m)^[2] x ∈ padicBall 5 1 1 := by
  rw [mem_padicBall_five_one_iff_toZMod, map_one, monomialMap_iterate, map_pow]
  rcases hm2 with ⟨k, rfl⟩
  rw [show (2 * k) ^ 2 = 4 * k ^ 2 by ring, pow_mul, zmod_five_pow_four_of_ne_zero hx, one_pow]

/-- Minimal decomposition of $x \mapsto x^m$ on $\mathbb{Z}_5$ for $m \ge 2$ with
$m \equiv 6 \pmod{10}$: with $t = \nu_5(m - 1)$, $\mathbb{Z}_5$ decomposes into the fixed-point
set $\{0, 1\}$, the pairwise-disjoint minimal balls `minCompZ5Mod10Eq6 t l a i`, and the
attracting-basin remainder $(5\mathbb{Z}_5 \setminus \{0\}) \cup (2 + 5\mathbb{Z}_5) \cup
(3 + 5\mathbb{Z}_5) \cup (4 + 5\mathbb{Z}_5)$, where $5\mathbb{Z}_5$ is the attracting basin of
$\{0\}$ and $(2 + 5\mathbb{Z}_5) \cup (3 + 5\mathbb{Z}_5) \cup (4 + 5\mathbb{Z}_5)$ lies in the
attracting basin of $1 + 5\mathbb{Z}_5$. -/
theorem thm_Z5_mod10_eq_6 {m : ℕ} (hm : 2 ≤ m) (hm10 : m % 10 = 6) :
    let t := padicValNat 5 (m - 1)
    IsMinimalDecomposition (monomialMap 5 m) ({0, 1} : Set ℤ_[5])
      (fun idx : ℕ × Fin (5 ^ (t - 1)) × Fin 4 ↦
        minCompZ5Mod10Eq6 t idx.1 idx.2.1 idx.2.2)
      ((padicBall 5 0 1 \ {0}) ∪ padicBall 5 2 1 ∪ padicBall 5 3 1 ∪ padicBall 5 4 1) ∧
    {x : ℤ_[5] | Function.IsFixedPt (monomialMap 5 m) x} = {0, 1} ∧
    attractingBasin (monomialMap 5 m) {0} = padicBall 5 0 1 ∧
    padicBall 5 2 1 ∪ padicBall 5 3 1 ∪ padicBall 5 4 1 ⊆
      attractingBasin (monomialMap 5 m) (padicBall 5 1 1) := by
  dsimp only
  generalize ht_eq : padicValNat 5 (m - 1) = t
  have hm5 : m % 5 = 1 := by omega
  have hm2 : 2 ∣ m := by omega
  have ht1 : 1 ≤ t := ht_eq ▸ one_le_padicValNat_five_of_dvd (by omega) (by omega)
  have hfix0 : Function.IsFixedPt (monomialMap 5 m) 0 := zero_pow (by omega)
  have hfix1 : Function.IsFixedPt (monomialMap 5 m) 1 := one_pow m
  have hbas0 : attractingBasin (monomialMap 5 m) {0} = padicBall 5 0 1 :=
    attractingBasin_monomialMap_zero 5 hm
  have hiter2_ball1 : ∀ x ∈ padicBall 5 2 1 ∪ padicBall 5 3 1 ∪ padicBall 5 4 1,
      (monomialMap 5 m)^[2] x ∈ padicBall 5 1 1 := fun x hx ↦ by
    apply mem_padicBall_one_iterate_two_of_even_Z5 hm2
    rcases hx with (hx | hx) | hx <;>
      (rw [mem_padicBall_five_one_iff_toZMod.mp hx, map_ofNat]; decide)
  have hbas234 : padicBall 5 2 1 ∪ padicBall 5 3 1 ∪ padicBall 5 4 1 ⊆
      attractingBasin (monomialMap 5 m) (padicBall 5 1 1) := fun x hx ↦
    mem_attractingBasin_of_mapsTo_of_mem_iterate (n₀ := 2) (mapsTo_monomialMap_ball_one_Z5 m)
      (hiter2_ball1 x hx)
  let P : Set ℤ_[5] := {0, 1}
  let M : ℕ × Fin (5 ^ (t - 1)) × Fin 4 → Set ℤ_[5] :=
    fun idx ↦ minCompZ5Mod10Eq6 t idx.1 idx.2.1 idx.2.2
  let B : Set ℤ_[5] :=
    (padicBall 5 0 1 \ {0}) ∪ padicBall 5 2 1 ∪ padicBall 5 3 1 ∪ padicBall 5 4 1
  have hunionM : (⋃ idx, M idx) = padicBall 5 1 1 \ {1} := by
    rw [← biUnion_puncturedSubball 1 ht1]
    ext x; simp only [M, minCompZ5Mod10Eq6_def, Set.mem_iUnion, Prod.exists]
  have huniv : P ∪ (⋃ idx, M idx) ∪ B = Set.univ := by
    rw [hunionM, ← univ_eq_union_padicBall_five_one]
    ext x
    simp only [P, B, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff]
    have h0 : x = 0 → x ∈ padicBall 5 0 1 := fun h ↦ h ▸ center_mem_padicBall 5 0 1
    have h1 : x = 1 → x ∈ padicBall 5 1 1 := fun h ↦ h ▸ center_mem_padicBall 5 1 1
    tauto
  have hPM : Disjoint P (⋃ idx, M idx) := by
    rw [hunionM, Set.disjoint_left]
    rintro x (rfl | rfl) ⟨hx1, hne1⟩
    · have h : (0 : ZMod 5) = 1 := by simpa using mem_padicBall_five_one_iff_toZMod.mp hx1
      exact (by decide : (0 : ZMod 5) ≠ 1) h
    · exact hne1 rfl
  have hPB : Disjoint P B := by
    rw [Set.disjoint_left]
    rintro x (rfl | rfl) (((⟨hx, hne⟩ | hx) | hx) | hx)
    · exact hne rfl
    all_goals
      have h := mem_padicBall_five_one_iff_toZMod.mp hx
      try rw [map_zero] at h
      try rw [map_one] at h
      try rw [map_ofNat] at h
      revert h; decide
  have hMB : Disjoint (⋃ idx, M idx) B := by
    rw [hunionM, Set.disjoint_left]
    rintro x ⟨hx1, _⟩ (((⟨hx, _⟩ | hx) | hx) | hx)
    all_goals
      have h := (mem_padicBall_five_one_iff_toZMod.mp hx1).symm.trans
        (mem_padicBall_five_one_iff_toZMod.mp hx)
      rw [map_one] at h
      try rw [map_zero] at h
      try rw [map_ofNat] at h
      revert h; decide
  have hPfix : ∀ y ∈ P, Function.IsFixedPt (monomialMap 5 m) y := by
    rintro y (rfl | rfl); exacts [hfix0, hfix1]
  have hM : ∀ idx, IsClopen (M idx) ∧
      (∃ S : Finset (ℤ_[5] × ℕ), M idx = ⋃ cl ∈ S, padicBall 5 cl.1 cl.2) ∧
      Dynamics.IsMinimalSubset (monomialMap 5 m) (M idx) := fun ⟨l, a, i⟩ ↦
    isClopen_finset_isMinimal_puncturedSubball hm hm5 ht_eq (one_pow 4) (one_pow _) l a i
  have hdec : IsMinimalDecomposition (monomialMap 5 m) P M B :=
    isMinimalDecomposition_of_components huniv hPM hPB hMB
      (pairwise_disjoint_puncturedSubball 1 ht1)
      (fun y hy ↦ ⟨1, Nat.one_pos, hPfix y hy⟩)
      (fun y hy ↦ by rw [(hPfix y hy).eq]; exact hy)
      (Set.toFinite _) hM
      (fun x hxB ↦ by
        rcases hxB with ((⟨hx0, _⟩ | hx2) | hx3) | hx4
        · exact Or.inl ⟨0, by simp [P], by
            rw [range_iterate_of_isFixedPt_Z5 hfix0, hbas0]; exact hx0⟩
        all_goals
          have hx234 : x ∈ padicBall 5 2 1 ∪ padicBall 5 3 1 ∪ padicBall 5 4 1 := by
            first | exact Or.inl (Or.inl hx2) | exact Or.inl (Or.inr hx3) | exact Or.inr hx4
          have hfx : (monomialMap 5 m)^[2] x ∈ padicBall 5 1 1 := hiter2_ball1 x hx234
          by_cases hfx1 : (monomialMap 5 m)^[2] x = 1
          · refine Or.inl ⟨1, by simp [P], ?_⟩
            rw [range_iterate_of_isFixedPt_Z5 hfix1]
            exact mem_attractingBasin_of_mapsTo_of_mem_iterate (n₀ := 2)
              (fun y hy ↦ by rw [Set.mem_singleton_iff] at hy ⊢; rw [hy]; exact hfix1.eq) hfx1
          · have hfx_mem : (monomialMap 5 m)^[2] x ∈ ⋃ idx, M idx := by
              rw [hunionM]; exact ⟨hfx, hfx1⟩
            rcases Set.mem_iUnion.mp hfx_mem with ⟨idx, hidx⟩
            exact Or.inr ⟨idx, mem_attractingBasin_of_mapsTo_of_mem_iterate (n₀ := 2)
              (hM idx).2.2.mapsTo hidx⟩)
  exact ⟨hdec, fixedPts_eq_of_isMinimalDecomposition_Z5 hdec hPfix, hbas0, hbas234⟩

/-- Minimal component $M_{l,a,i,j}$ of $x \mapsto x^m$ on $\mathbb{Z}_5$ when
$m \equiv 11 \pmod{20}$ and $t = \nu_5(m - 1)$:
- $j = 0$: $1 + 5^{l+1}(i + 1) + 5^{l+2} a + 5^{t+l+1}\mathbb{Z}_5$,
- $j = 1$: $-1 + 5^{l+1}(i + 1) + 5^{l+2} a + 5^{t+l+1}\mathbb{Z}_5$,
- $j = 2$: $(c + 5^{t+l+1}\mathbb{Z}_5) \cup (-c + 5^{t+l+1}\mathbb{Z}_5)$, where
  $c = \mathfrak{i} + 5^{l+1}(i + 1) + 5^{l+2} a$. -/
noncomputable def minCompZ5Mod20Eq11 (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4)
    (j : Fin 3) : Set ℤ_[5] :=
  match j.val with
  | 0 => puncturedSubball 1 t l a i
  | 1 => puncturedSubball (-1) t l a i
  | _ =>
    let c : ℤ_[5] :=
      padicFiveI + (5 : ℤ_[5]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[5]) +
        (5 : ℤ_[5]) ^ (l + 2) * (a.val : ℤ_[5])
    padicBall 5 c (t + l + 1) ∪ padicBall 5 (-c) (t + l + 1)

lemma minCompZ5Mod20Eq11_def (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) (j : Fin 3) :
    minCompZ5Mod20Eq11 t l a i j =
      match j.val with
      | 0 => puncturedSubball 1 t l a i
      | 1 => puncturedSubball (-1) t l a i
      | _ =>
        let c : ℤ_[5] :=
          padicFiveI + (5 : ℤ_[5]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[5]) +
            (5 : ℤ_[5]) ^ (l + 2) * (a.val : ℤ_[5])
        padicBall 5 c (t + l + 1) ∪ padicBall 5 (-c) (t + l + 1) := rfl

@[simp, grind =]
lemma minCompZ5Mod20Eq11_zero (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    minCompZ5Mod20Eq11 t l a i 0 = puncturedSubball 1 t l a i := rfl

@[simp, grind =]
lemma minCompZ5Mod20Eq11_one (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    minCompZ5Mod20Eq11 t l a i 1 = puncturedSubball (-1) t l a i := rfl

@[simp, grind =]
lemma minCompZ5Mod20Eq11_two (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    minCompZ5Mod20Eq11 t l a i 2 =
      let c : ℤ_[5] :=
        padicFiveI + (5 : ℤ_[5]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[5]) +
          (5 : ℤ_[5]) ^ (l + 2) * (a.val : ℤ_[5])
      padicBall 5 c (t + l + 1) ∪ padicBall 5 (-c) (t + l + 1) := rfl

private lemma biUnion_minCompZ5Mod20Eq11 {t : ℕ} (ht : 1 ≤ t) :
    (⋃ idx : ℕ × Fin (5 ^ (t - 1)) × Fin 4 × Fin 3,
        minCompZ5Mod20Eq11 t idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) =
      (padicBall 5 1 1 \ {1}) ∪ (padicBall 5 (-1) 1 \ {-1}) ∪
        (padicBall 5 padicFiveI 1 \ {padicFiveI}) ∪
        (padicBall 5 (-padicFiveI) 1 \ {-padicFiveI}) := by
  have hbi_neg :
      (⋃ (l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4),
          padicBall 5 (-(subballCenter5 padicFiveI t l a i)) (t + l + 1)) =
        padicBall 5 (-padicFiveI) 1 \ {-padicFiveI} := by
    ext x
    simp only [Set.mem_iUnion, mem_padicBall_neg_iff, ← puncturedSubball_eq_padicBall_center,
      Set.mem_sdiff, Set.mem_singleton_iff]
    have hmem := Set.ext_iff.mp (biUnion_puncturedSubball padicFiveI ht) (-x)
    simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff] at hmem
    rw [hmem, neg_eq_iff_eq_neg]
  rw [← biUnion_puncturedSubball 1 ht, ← biUnion_puncturedSubball (-1) ht,
    ← biUnion_puncturedSubball padicFiveI ht, ← hbi_neg]
  ext x
  simp only [Set.mem_iUnion, Set.mem_union, Prod.exists]
  constructor
  · rintro ⟨l, a, i, ⟨_ | _ | _ | k, hk⟩, hx⟩
    · exact Or.inl (Or.inl (Or.inl ⟨l, a, i, hx⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨l, a, i, hx⟩))
    · change x ∈ padicBall 5 (subballCenter5 padicFiveI t l a i) (t + l + 1) ∪
        padicBall 5 (-(subballCenter5 padicFiveI t l a i)) (t + l + 1) at hx
      rcases hx with hx1 | hx2
      · exact Or.inl (Or.inr ⟨l, a, i, by rwa [puncturedSubball_eq_padicBall_center]⟩)
      · exact Or.inr ⟨l, a, i, hx2⟩
    · omega
  · rintro (((⟨l, a, i, hx⟩ | ⟨l, a, i, hx⟩) | ⟨l, a, i, hx⟩) | ⟨l, a, i, hx⟩)
    · exact ⟨l, a, i, 0, hx⟩
    · exact ⟨l, a, i, 1, hx⟩
    · refine ⟨l, a, i, 2, Or.inl ?_⟩
      change x ∈ padicBall 5 (subballCenter5 padicFiveI t l a i) (t + l + 1)
      rwa [← puncturedSubball_eq_padicBall_center]
    · exact ⟨l, a, i, 2, Or.inr hx⟩

private lemma pairwise_disjoint_minCompZ5Mod20Eq11 {t : ℕ} (ht : 1 ≤ t) :
    Pairwise (fun p q : ℕ × Fin (5 ^ (t - 1)) × Fin 4 × Fin 3 ↦
      Disjoint (minCompZ5Mod20Eq11 t p.1 p.2.1 p.2.2.1 p.2.2.2)
        (minCompZ5Mod20Eq11 t q.1 q.2.1 q.2.2.1 q.2.2.2)) := by
  rintro ⟨l₁, a₁, i₁, j₁⟩ ⟨l₂, a₂, i₂, j₂⟩ hne
  dsimp only
  by_cases hj : j₁ = j₂
  · subst hj
    have hne' : (l₁, a₁, i₁) ≠ (l₂, a₂, i₂) := fun h ↦ hne <| by
      have hl : l₁ = l₂ := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      have ha : a₁ = a₂ := congrArg Prod.fst h2
      have hi : i₁ = i₂ := congrArg Prod.snd h2
      subst hl ha hi; rfl
    rcases j₁ with ⟨_ | _ | _ | k, hk⟩
    · exact @pairwise_disjoint_puncturedSubball 1 t ht (l₁, a₁, i₁) (l₂, a₂, i₂) hne'
    · exact @pairwise_disjoint_puncturedSubball (-1) t ht (l₁, a₁, i₁) (l₂, a₂, i₂) hne'
    · rw [Set.disjoint_left]
      intro x hx₁ hx₂
      change x ∈ padicBall 5 (subballCenter5 padicFiveI t l₁ a₁ i₁) (t + l₁ + 1) ∪
        padicBall 5 (-(subballCenter5 padicFiveI t l₁ a₁ i₁)) (t + l₁ + 1) at hx₁
      change x ∈ padicBall 5 (subballCenter5 padicFiveI t l₂ a₂ i₂) (t + l₂ + 1) ∪
        padicBall 5 (-(subballCenter5 padicFiveI t l₂ a₂ i₂)) (t + l₂ + 1) at hx₂
      have hdisj_i : Disjoint (padicBall 5 padicFiveI 1) (padicBall 5 (-padicFiveI) 1) :=
        disjoint_padicBall_five_one (by rw [toZMod_padicFiveI, toZMod_neg_padicFiveI]; decide)
      have hdp := @pairwise_disjoint_puncturedSubball padicFiveI t ht (l₁, a₁, i₁) (l₂, a₂, i₂) hne'
      rcases hx₁ with hx₁ | hx₁ <;> rcases hx₂ with hx₂ | hx₂
      · exact Set.disjoint_left.mp hdp
          (by rwa [puncturedSubball_eq_padicBall_center])
          (by rwa [puncturedSubball_eq_padicBall_center])
      · exact Set.disjoint_left.mp hdisj_i
          (puncturedSubball_subset_ball_one ht (by rwa [puncturedSubball_eq_padicBall_center]))
          (mem_padicBall_neg_iff.mpr (puncturedSubball_subset_ball_one ht
            (by rw [puncturedSubball_eq_padicBall_center]; exact mem_padicBall_neg_iff.mp hx₂)))
      · exact Set.disjoint_right.mp hdisj_i
          (mem_padicBall_neg_iff.mpr (puncturedSubball_subset_ball_one ht
            (by rw [puncturedSubball_eq_padicBall_center]; exact mem_padicBall_neg_iff.mp hx₁)))
          (puncturedSubball_subset_ball_one ht (by rwa [puncturedSubball_eq_padicBall_center]))
      · exact Set.disjoint_left.mp hdp
          (by rw [puncturedSubball_eq_padicBall_center]; exact mem_padicBall_neg_iff.mp hx₁)
          (by rw [puncturedSubball_eq_padicBall_center]; exact mem_padicBall_neg_iff.mp hx₂)
    · omega
  · let bucket : ZMod 5 → ℕ := fun r ↦ if r = 1 then 0 else if r = 4 then 1 else 2
    have hbucket : ∀ (l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) (j : Fin 3) {x : ℤ_[5]},
        x ∈ minCompZ5Mod20Eq11 t l a i j → bucket (PadicInt.toZMod x) = j.val :=
      fun l a i j x hx ↦ by
      rcases j with ⟨_ | _ | _ | k, hk⟩
      · have h1 : PadicInt.toZMod x = 1 := by
          simpa using mem_padicBall_five_one_iff_toZMod.mp (puncturedSubball_subset_ball_one ht hx)
        rw [h1]; dsimp only [bucket]; decide
      · have h4 : PadicInt.toZMod x = 4 := by
          have hb := puncturedSubball_subset_ball_one ht hx
          rw [padicBall_neg_one_five_one] at hb
          exact (mem_padicBall_five_one_iff_toZMod.mp hb).trans (map_ofNat _ 4)
        rw [h4]; dsimp only [bucket]; decide
      · change x ∈ padicBall 5 (subballCenter5 padicFiveI t l a i) (t + l + 1) ∪
          padicBall 5 (-(subballCenter5 padicFiveI t l a i)) (t + l + 1) at hx
        rcases hx with hxa | hxb
        · have h2 : PadicInt.toZMod x = 2 := by
            have hb := puncturedSubball_subset_ball_one ht
              (by rwa [puncturedSubball_eq_padicBall_center])
            rw [mem_padicBall_five_one_iff_toZMod.mp hb, toZMod_padicFiveI]
          rw [h2]; dsimp only [bucket]; decide
        · have h3 : PadicInt.toZMod x = 3 := by
            have hb := puncturedSubball_subset_ball_one ht
              (by rw [puncturedSubball_eq_padicBall_center]; exact mem_padicBall_neg_iff.mp hxb)
            have hneg := mem_padicBall_five_one_iff_toZMod.mp hb
            rw [map_neg, toZMod_padicFiveI] at hneg
            calc PadicInt.toZMod x = -(-PadicInt.toZMod x) := (neg_neg _).symm
              _ = -(2 : ZMod 5) := by rw [hneg]
              _ = 3 := by decide
          rw [h3]; dsimp only [bucket]; decide
      · omega
    exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hj (Fin.ext ((hbucket l₁ a₁ i₁ j₁ hx₁).symm.trans (hbucket l₂ a₂ i₂ j₂ hx₂)))

/-- Minimal decomposition of $x \mapsto x^m$ on $\mathbb{Z}_5$ for $m \ge 2$ with
$m \equiv 11 \pmod{20}$: with $t = \nu_5(m - 1)$, $\mathbb{Z}_5$ decomposes into the periodic-point
set $\{0, 1, -1, \mathfrak{i}, -\mathfrak{i}\}$ (consisting of the three fixed points $\{0, 1, -1\}$
and the $2$-cycle $\{\mathfrak{i}, -\mathfrak{i}\}$), the pairwise-disjoint minimal components
`minCompZ5Mod20Eq11 t l a i j`, and the attracting-basin remainder $5\mathbb{Z}_5 \setminus \{0\}$
of $\{0\}$. -/
theorem thm_Z5_mod20_eq_11 {m : ℕ} (hm : 2 ≤ m) (hm20 : m % 20 = 11) :
    let t := padicValNat 5 (m - 1)
    IsMinimalDecomposition (monomialMap 5 m) ({0, 1, -1, padicFiveI, -padicFiveI} : Set ℤ_[5])
      (fun idx : ℕ × Fin (5 ^ (t - 1)) × Fin 4 × Fin 3 ↦
        minCompZ5Mod20Eq11 t idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)
      (padicBall 5 0 1 \ {0}) ∧
    {x : ℤ_[5] | Function.IsFixedPt (monomialMap 5 m) x} = {0, 1, -1} ∧
    monomialMap 5 m padicFiveI = -padicFiveI ∧
    monomialMap 5 m (-padicFiveI) = padicFiveI ∧
    attractingBasin (monomialMap 5 m) {0} = padicBall 5 0 1 := by
  dsimp only
  generalize ht_eq : padicValNat 5 (m - 1) = t
  have hm5 : m % 5 = 1 := by omega
  have hm4 : m % 4 = 3 := by omega
  have ht1 : 1 ≤ t := ht_eq ▸ one_le_padicValNat_five_of_dvd (by omega) (by omega)
  have hodd : Odd m := Nat.odd_iff.mpr (by omega)
  have hm1_even : Even (m - 1) := ⟨(m - 1) / 2, by omega⟩
  have hfix0 : Function.IsFixedPt (monomialMap 5 m) 0 := zero_pow (by omega)
  have hfix1 : Function.IsFixedPt (monomialMap 5 m) 1 := one_pow m
  have hfixn1 : Function.IsFixedPt (monomialMap 5 m) (-1) := hodd.neg_one_pow
  have hfi : monomialMap 5 m padicFiveI = -padicFiveI := by
    change padicFiveI ^ m = -padicFiveI
    rw [padicFiveI_pow_mod_four, hm4, padicFiveI_pow_three]
  have hfni : monomialMap 5 m (-padicFiveI) = padicFiveI := by
    change (-padicFiveI) ^ m = padicFiveI
    rw [hodd.neg_pow, show padicFiveI ^ m = -padicFiveI from hfi, neg_neg]
  have hbas0 : attractingBasin (monomialMap 5 m) {0} = padicBall 5 0 1 :=
    attractingBasin_monomialMap_zero 5 hm
  let P : Set ℤ_[5] := {0, 1, -1, padicFiveI, -padicFiveI}
  let M : ℕ × Fin (5 ^ (t - 1)) × Fin 4 × Fin 3 → Set ℤ_[5] :=
    fun idx ↦ minCompZ5Mod20Eq11 t idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
  let B : Set ℤ_[5] := padicBall 5 0 1 \ {0}
  rcases roots_five_partition_by_roots with ⟨huniv_r, hPU, hPB, hUB⟩
  rw [← biUnion_minCompZ5Mod20Eq11 ht1] at huniv_r hPU hUB
  have hPper : P ⊆ Function.periodicPts (monomialMap 5 m) := by
    rintro z (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨1, Nat.one_pos, hfix0⟩
    · exact ⟨1, Nat.one_pos, hfix1⟩
    · exact ⟨1, Nat.one_pos, hfixn1⟩
    · exact ⟨2, by decide, by change monomialMap 5 m (monomialMap 5 m _) = _; rw [hfi, hfni]⟩
    · exact ⟨2, by decide, by change monomialMap 5 m (monomialMap 5 m _) = _; rw [hfni, hfi]⟩
  have hPmaps : Set.MapsTo (monomialMap 5 m) P P := by
    rintro z (rfl | rfl | rfl | rfl | rfl)
    exacts [by rw [hfix0.eq]; simp [P], by rw [hfix1.eq]; simp [P], by rw [hfixn1.eq]; simp [P],
      by rw [hfi]; simp [P], by rw [hfni]; simp [P]]
  have hM : ∀ idx, IsClopen (M idx) ∧
      (∃ S : Finset (ℤ_[5] × ℕ), M idx = ⋃ cl ∈ S, padicBall 5 cl.1 cl.2) ∧
      Dynamics.IsMinimalSubset (monomialMap 5 m) (M idx) := by
    classical
    rintro ⟨l, a, i, ⟨_ | _ | _ | k, hk⟩⟩
    · exact isClopen_finset_isMinimal_puncturedSubball hm hm5 ht_eq (one_pow 4) (one_pow _) l a i
    · exact isClopen_finset_isMinimal_puncturedSubball hm hm5 ht_eq (by norm_num)
        hm1_even.neg_one_pow l a i
    · let c := subballCenter5 padicFiveI t l a i
      have hMeq : M (l, a, i, ⟨2, hk⟩) =
          padicBall 5 c (t + l + 1) ∪ padicBall 5 (-c) (t + l + 1) := rfl
      refine ⟨hMeq ▸ (isClopen_padicBall 5 c (t + l + 1)).union
          (isClopen_padicBall 5 (-c) (t + l + 1)),
        ⟨{(c, t + l + 1), (-c, t + l + 1)}, by rw [hMeq]; ext x; simp⟩, ?_⟩
      rw [hMeq]
      exact isMinimalSubset_twoBall_mod20_eq_11 hm hm20 ht_eq l a i
    · omega
  have hdec : IsMinimalDecomposition (monomialMap 5 m) P M B :=
    isMinimalDecomposition_of_components huniv_r hPU hPB hUB
      (pairwise_disjoint_minCompZ5Mod20Eq11 ht1) hPper hPmaps (Set.toFinite _) hM
      (fun x hxB ↦ Or.inl ⟨0, by simp [P], by
        rw [range_iterate_of_isFixedPt_Z5 hfix0, hbas0]; exact hxB.1⟩)
  have hfix_set : {x : ℤ_[5] | Function.IsFixedPt (monomialMap 5 m) x} = {0, 1, -1} := by
    refine Subset.antisymm (fun x hx ↦ ?_)
      (by rintro x (rfl | rfl | rfl); exacts [hfix0, hfix1, hfixn1])
    have hxP : x ∈ P := by rw [hdec.2.2.2.1.1]; exact ⟨1, Nat.one_pos, hx⟩
    rcases hxP with rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · exact False.elim ((by decide : (2 : ZMod 5) ≠ 3)
        (by simpa [toZMod_padicFiveI, toZMod_neg_padicFiveI] using
          congrArg PadicInt.toZMod (hx.eq.symm.trans hfi)))
    · exact False.elim ((by decide : (3 : ZMod 5) ≠ 2)
        (by simpa [toZMod_padicFiveI, toZMod_neg_padicFiveI] using
          congrArg PadicInt.toZMod (hx.eq.symm.trans hfni)))
  exact ⟨hdec, hfix_set, hfi, hfni, hbas0⟩

end ThmModFiveOne

end Papers.arxiv_1909_05605

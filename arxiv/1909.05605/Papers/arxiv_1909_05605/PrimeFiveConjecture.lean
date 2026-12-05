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
# Growing $4$-Cycles on $\mathbb{Z}_5$ ($m \equiv \pm 2 \pmod 5$)

This module formalizes and proves unconditionally under standard Lean axioms the growing-cycle
counts for $m \equiv \pm 2 \pmod 5$ from Section 5 of Myunghyun Jung and Donggyun Kim, *Dynamic
Structures of Monomials on $p$-adic Integers for Small Primes $p$* (`arXiv:1909.05605`); the
minimal-decomposition examples for $m \equiv 17 \pmod{20}$ and counterexamples for
$m \equiv 7 \pmod{20}$ are formalized in `Papers.arxiv_1909_05605.PrimeFiveExample`:

1. **Exact $5$-adic valuation identities for $m \mp \mathfrak{i}$**: for every $m \equiv \pm 2
   \pmod 5$, $\nu_5(m - \mathfrak{i}) + \nu_5(m + \mathfrak{i}) = \nu_5(m^2 + 1)$,
   $\min\{\nu_5(m - \mathfrak{i}), \nu_5(m + \mathfrak{i})\} = 0$,
   $\max\{\nu_5(m - \mathfrak{i}), \nu_5(m + \mathfrak{i})\} = \nu_5(m^2 + 1)$, and
   $\nu_5(m^4 - 1) = \nu_5(m^2 + 1) \ge 1$.
2. **Unconditional proof of Conjecture 5.6 (1)--(2)**: writing $t = \nu_5(m^2 + 1) =
   \max\{\nu_5(m - \mathfrak{i}), \nu_5(m + \mathfrak{i})\}$, at every level $L \ge t + 1$ the
   monomial polynomial $X^m$ over $\mathbb{Z}_5$ has exactly $5^{t - 1}$ growing $4$-cycles when
   $m \equiv \pm 2 \pmod{10}$ (`conj_Z5_mod10_eq_pm2`) and $4 \cdot 5^{t - 1}$ growing $4$-cycles
   when $m \equiv \pm 7 \pmod{10}$ (`conj_Z5_mod10_eq_pm7`), together with a counterexample to
   the literal $\min$ formula (`counterexample_conj_Z5_min_formula`).

## Main declarations

- `Papers.arxiv_1909_05605.enatVal_sub_add_enatVal_add_padicFiveI`,
  `Papers.arxiv_1909_05605.min_enatVal_sub_add_padicFiveI_eq_zero`,
  `Papers.arxiv_1909_05605.max_enatVal_sub_add_padicFiveI_eq`,
  `Papers.arxiv_1909_05605.padicValNat_five_pow_four_sub_one`.
- `Papers.arxiv_1909_05605.activeRootZ5`,
  `Papers.arxiv_1909_05605.shellCenter5`,
  `Papers.arxiv_1909_05605.growsAtLevel_four_orbit_of_shellCenter`.
- `Papers.arxiv_1909_05605.conj_Z5_mod10_eq_pm2`,
  `Papers.arxiv_1909_05605.conj_Z5_mod10_eq_pm7`,
  `Papers.arxiv_1909_05605.counterexample_conj_Z5_min_formula`.

## Source correspondence

- Section 5, Conjecture 5.6 (1)--(2):
  `enatVal_sub_add_enatVal_add_padicFiveI`, `min_enatVal_sub_add_padicFiveI_eq_zero`,
  `max_enatVal_sub_add_padicFiveI_eq`, `padicValNat_five_pow_four_sub_one`,
  `conj_Z5_mod10_eq_pm2`, `conj_Z5_mod10_eq_pm7`, `counterexample_conj_Z5_min_formula`.

## Formalization Notes

In Section 5, Conjecture 5.6 of `arXiv:1909.05605`, the
parameter $t$ is written as $t = \min\{\nu_5(m \mp \mathfrak{i})\}$. Whenever $m \equiv \pm 2
\pmod 5$, exactly one of $m - \mathfrak{i}$ and $m + \mathfrak{i}$ is a unit in $\mathbb{Z}_5$,
so $\min\{\nu_5(m - \mathfrak{i}), \nu_5(m + \mathfrak{i})\} = 0$ for every such $m$, whereas
$\max\{\nu_5(m - \mathfrak{i}), \nu_5(m + \mathfrak{i})\} = \nu_5(m^2 + 1) \ge 1$ is the
exponent governing the growing $4$-cycle count (`counterexample_conj_Z5_min_formula` witnesses
$m = 7$, where $\min = 0$, $\max = 2$, and the level-$3$ growing $4$-cycle count is $20 \neq 4$).
With $t = \nu_5(m^2 + 1)$, parts (1) and (2) hold unconditionally.
-/

@[expose] public section

open Filter Set Polynomial
open scoped Topology

namespace Papers.arxiv_1909_05605

/-! ### 1. Valuation Identities for $m \mp \mathfrak{i}$ and $5$-adic LTE Helpers -/

section ValuationIdentities

private lemma five_dvd_iff_toZMod_eq_zero_conj (x : ℤ_[5]) :
    (5 : ℤ_[5]) ∣ x ↔ PadicInt.toZMod x = 0 :=
  (PadicInt.toZMod_eq_zero_iff_dvd (p := 5) x).symm

private lemma five_pow_dvd_iff_le_enatVal_conj (n : ℕ) (x : ℤ_[5]) :
    (5 : ℤ_[5]) ^ n ∣ x ↔ (n : ℕ∞) ≤ PadicInt.enatVal x := by
  simpa using (PadicInt.le_enatVal_iff_pow_dvd (p := 5) x n).symm

private lemma enatVal_eq_zero_of_toZMod_ne_zero {x : ℤ_[5]} (hx : PadicInt.toZMod x ≠ 0) :
    PadicInt.enatVal x = 0 := by
  change PadicInt.enatVal x = ((0 : ℕ) : ℕ∞)
  rw [enatVal_eq_natCast_iff_dvd]
  exact ⟨by simp, by simpa [five_dvd_iff_toZMod_eq_zero_conj] using hx⟩

lemma padicValNat_five_eq_of_eq_mul {n k q : ℕ} (hn : n = 5 ^ k * q) (hq0 : q ≠ 0)
    (hq5 : ¬ 5 ∣ q) : padicValNat 5 n = k := by
  have hn0 : n ≠ 0 := by rw [hn]; exact mul_ne_zero (pow_ne_zero k (by decide)) hq0
  have hv : PadicInt.enatVal (n : ℤ_[5]) = (k : ℕ∞) := by
    rw [enatVal_eq_natCast_iff_dvd, PadicInt.pow_p_dvd_natCast_iff (p := 5) k n,
      PadicInt.pow_p_dvd_natCast_iff (p := 5) (k + 1) n, hn]
    refine ⟨dvd_mul_right _ _, fun hdvd ↦ hq5 ?_⟩
    rw [pow_succ] at hdvd
    exact (mul_dvd_mul_iff_left (pow_ne_zero k (by decide : 5 ≠ 0))).mp hdvd
  exact_mod_cast (PadicInt.enatVal_natCast_eq_padicValNat (p := 5) hn0).symm.trans hv

lemma exists_pow_five_mul_not_dvd {n : ℕ} (hn : n ≠ 0) :
    ∃ k : ℕ, n = 5 ^ padicValNat 5 n * k ∧ ¬ 5 ∣ k := by
  let t := padicValNat 5 n
  have hv : PadicInt.enatVal (n : ℤ_[5]) = (t : ℕ∞) := PadicInt.enatVal_natCast_eq_padicValNat hn
  have hiff : ∀ r : ℕ, (5 : ℤ_[5]) ^ r ∣ (n : ℤ_[5]) ↔ 5 ^ r ∣ n := fun r ↦ by
    simpa using PadicInt.pow_p_dvd_natCast_iff (p := 5) r n
  rcases (by rw [← hiff t, five_pow_dvd_iff_le_enatVal_conj, hv] : 5 ^ t ∣ n) with ⟨k, hk⟩
  refine ⟨k, hk, fun ⟨q, hq⟩ ↦ ?_⟩
  have hndvd : ¬ 5 ^ (t + 1) ∣ n := by
    rw [← hiff (t + 1), five_pow_dvd_iff_le_enatVal_conj, hv]
    exact mod_cast Nat.not_succ_le_self t
  exact hndvd ⟨q, by rw [hk, hq, pow_succ]; ring⟩

private lemma one_le_padicValNat_five_of_dvd_conj {n : ℕ} (hn : n ≠ 0) (h5 : 5 ∣ n) :
    1 ≤ padicValNat 5 n := by
  have hle : ((1 : ℕ) : ℕ∞) ≤ (padicValNat 5 n : ℕ∞) := by
    rw [← PadicInt.enatVal_natCast_eq_padicValNat (p := 5) hn, ← five_pow_dvd_iff_le_enatVal_conj,
      pow_one]
    have hiff := PadicInt.pow_p_dvd_natCast_iff (p := 5) 1 n
    simp only [pow_one, Nat.cast_ofNat] at hiff
    exact hiff.mpr h5
  exact Nat.cast_le.mp hle

/-- Sum of $5$-adic valuations of $m - \mathfrak{i}$ and $m + \mathfrak{i}$ equals
$\nu_5(m^2 + 1)$ for every $m \in \mathbb{N}$. -/
theorem enatVal_sub_add_enatVal_add_padicFiveI {m : ℕ} :
    PadicInt.enatVal ((m : ℤ_[5]) - padicFiveI) + PadicInt.enatVal ((m : ℤ_[5]) + padicFiveI) =
      (padicValNat 5 (m ^ 2 + 1) : ℕ∞) := by
  have hprod :
      ((m : ℤ_[5]) - padicFiveI) * ((m : ℤ_[5]) + padicFiveI) = ((m ^ 2 + 1 : ℕ) : ℤ_[5]) := by
    push_cast; linear_combination -padicFiveI_sq
  rw [← PadicInt.enatVal_mul, hprod, PadicInt.enatVal_natCast_eq_padicValNat (Nat.succ_ne_zero _)]

/-- Whenever $m \equiv \pm 2 \pmod 5$, at least one of $m - \mathfrak{i}$ and $m + \mathfrak{i}$ is
a unit in $\mathbb{Z}_5$, so $\min\{\nu_5(m - \mathfrak{i}), \nu_5(m + \mathfrak{i})\} = 0$. -/
theorem min_enatVal_sub_add_padicFiveI_eq_zero {m : ℕ} (hm5 : m % 5 = 2 ∨ m % 5 = 3) :
    min (PadicInt.enatVal ((m : ℤ_[5]) - padicFiveI))
      (PadicInt.enatVal ((m : ℤ_[5]) + padicFiveI)) = 0 := by
  rcases hm5 with h2 | h3
  · have hmod : PadicInt.toZMod ((m : ℤ_[5]) + padicFiveI) ≠ 0 := by
      rw [map_add, map_natCast, toZMod_padicFiveI, ← ZMod.natCast_mod m 5, h2]; decide
    rw [enatVal_eq_zero_of_toZMod_ne_zero hmod, min_eq_right zero_le]
  · have hmod : PadicInt.toZMod ((m : ℤ_[5]) - padicFiveI) ≠ 0 := by
      rw [map_sub, map_natCast, toZMod_padicFiveI, ← ZMod.natCast_mod m 5, h3]; decide
    rw [enatVal_eq_zero_of_toZMod_ne_zero hmod, min_eq_left zero_le]

/-- Whenever $m \equiv \pm 2 \pmod 5$, the larger of $\nu_5(m - \mathfrak{i})$ and
$\nu_5(m + \mathfrak{i})$ equals $\nu_5(m^2 + 1)$. -/
theorem max_enatVal_sub_add_padicFiveI_eq {m : ℕ} (hm5 : m % 5 = 2 ∨ m % 5 = 3) :
    max (PadicInt.enatVal ((m : ℤ_[5]) - padicFiveI))
      (PadicInt.enatVal ((m : ℤ_[5]) + padicFiveI)) = (padicValNat 5 (m ^ 2 + 1) : ℕ∞) := by
  have hsum := enatVal_sub_add_enatVal_add_padicFiveI (m := m)
  have hmin := min_enatVal_sub_add_padicFiveI_eq_zero hm5
  rcases le_total (PadicInt.enatVal ((m : ℤ_[5]) - padicFiveI))
      (PadicInt.enatVal ((m : ℤ_[5]) + padicFiveI)) with hle | hle
  · rw [min_eq_left hle] at hmin; rw [max_eq_right hle, ← hsum, hmin, zero_add]
  · rw [min_eq_right hle] at hmin; rw [max_eq_left hle, ← hsum, hmin, add_zero]

/-- Whenever $m \equiv \pm 2 \pmod 5$, $\nu_5(m^4 - 1) = \nu_5(m^2 + 1) \ge 1$. -/
theorem padicValNat_five_pow_four_sub_one {m : ℕ} (hm5 : m % 5 = 2 ∨ m % 5 = 3) :
    padicValNat 5 (m ^ 4 - 1) = padicValNat 5 (m ^ 2 + 1) ∧ 1 ≤ padicValNat 5 (m ^ 2 + 1) := by
  have hm2 : 2 ≤ m := by omega
  have hm2_ge : 4 ≤ m ^ 2 := Nat.pow_le_pow_left hm2 2
  have hm4_ge : 16 ≤ m ^ 4 := Nat.pow_le_pow_left hm2 4
  have hm2_mod : m ^ 2 % 5 = 4 := by rw [sq, Nat.mul_mod]; rcases hm5 with h | h <;> rw [h]
  have hfac : m ^ 4 - 1 = (m ^ 2 - 1) * (m ^ 2 + 1) := by
    zify [show 1 ≤ m ^ 2 by omega, show 1 ≤ m ^ 4 by omega]; ring
  have hval_sub : PadicInt.enatVal ((m ^ 2 - 1 : ℕ) : ℤ_[5]) = 0 :=
    enatVal_eq_zero_of_toZMod_ne_zero fun h0 ↦
      (by omega : ¬ 5 ∣ m ^ 2 - 1) ((ZMod.natCast_eq_zero_iff (m ^ 2 - 1) 5).mp (by simpa using h0))
  have hval_eq :
      PadicInt.enatVal ((m ^ 4 - 1 : ℕ) : ℤ_[5]) = PadicInt.enatVal ((m ^ 2 + 1 : ℕ) : ℤ_[5]) := by
    rw [hfac, Nat.cast_mul, PadicInt.enatVal_mul, hval_sub, zero_add]
  rw [PadicInt.enatVal_natCast_eq_padicValNat (by omega : m ^ 4 - 1 ≠ 0),
    PadicInt.enatVal_natCast_eq_padicValNat (Nat.succ_ne_zero _)] at hval_eq
  exact ⟨by exact_mod_cast hval_eq,
    one_le_padicValNat_five_of_dvd_conj (Nat.succ_ne_zero _) (by omega)⟩

end ValuationIdentities

/-! ### 2. Uniform Double-Counting Proof of Growing $4$-Cycle Counts -/

section ConjectureProof

private lemma fin4_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  rcases j with ⟨_ | _ | _ | _ | k, hk⟩
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
    Or.inr (Or.inr (Or.inr rfl)), by omega]

private lemma fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  rcases k with ⟨_ | _ | _ | n, hn⟩
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by omega]

/-- The four nonzero Teichmüller roots of unity $1, -1, \mathfrak{i}, -\mathfrak{i}$ in
$\mathbb{Z}_5$, indexed by `Fin 4`. -/
noncomputable def activeRootZ5 (j : Fin 4) : ℤ_[5] :=
  match j.val with | 0 => 1 | 1 => -1 | 2 => padicFiveI | _ => -padicFiveI

lemma activeRootZ5_def (j : Fin 4) :
    activeRootZ5 j = match j.val with | 0 => 1 | 1 => -1 | 2 => padicFiveI | _ => -padicFiveI :=
  rfl

lemma activeRootZ5_pow_four (j : Fin 4) : activeRootZ5 j ^ 4 = 1 := by
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · exact one_pow 4
  · change (-1 : ℤ_[5]) ^ 4 = 1; norm_num
  · exact padicFiveI_pow_four
  · change (-padicFiveI) ^ 4 = 1
    rw [show (-padicFiveI) ^ 4 = padicFiveI ^ 4 by ring, padicFiveI_pow_four]

private lemma toZMod_activeRootZ5 (j : Fin 4) :
    PadicInt.toZMod (activeRootZ5 j) =
      match j.val with | 0 => 1 | 1 => 4 | 2 => 2 | _ => 3 := by
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · exact map_one _
  · change PadicInt.toZMod (-1 : ℤ_[5]) = 4; rw [map_neg, map_one]; decide
  · exact toZMod_padicFiveI
  · exact toZMod_neg_padicFiveI

lemma disjoint_padicBall_activeRootZ5 :
    Pairwise (fun j₁ j₂ : Fin 4 ↦
      Disjoint (padicBall 5 (activeRootZ5 j₁) 1) (padicBall 5 (activeRootZ5 j₂) 1)) := by
  intro j₁ j₂ hne
  refine disjoint_padicBall_five_one fun heq ↦ hne ?_
  rw [toZMod_activeRootZ5, toZMod_activeRootZ5] at heq
  rcases fin4_cases j₁ with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j₂ with rfl | rfl | rfl | rfl
  all_goals first | rfl | (exfalso; revert heq; decide)

private lemma zmod_five_cases_conj (r : ZMod 5) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
  revert r; decide

private lemma zmod_five_pow_four_eq_one {r : ZMod 5} (hr : r ≠ 0) : r ^ 4 = 1 := by
  rcases zmod_five_cases_conj r with rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hr rfl)
  all_goals decide

/-- Canonical center $\zeta + 5^{l+1}(i + 1) + 5^{l+2} a$ of the punctured subball
`puncturedSubball ζ t l a i` in $\mathbb{Z}_5$. -/
noncomputable def shellCenter5 (ζ : ℤ_[5]) (t l : ℕ) (a : Fin (5 ^ (t - 1)))
    (i : Fin 4) : ℤ_[5] :=
  ζ + 5 ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[5]) + 5 ^ (l + 2) * (a.val : ℤ_[5])

lemma shellCenter5_def (ζ : ℤ_[5]) (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    shellCenter5 ζ t l a i =
      ζ + 5 ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[5]) + 5 ^ (l + 2) * (a.val : ℤ_[5]) := rfl

lemma puncturedSubball_eq_shellCenter5 (ζ : ℤ_[5]) (t l : ℕ)
    (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    puncturedSubball ζ t l a i = padicBall 5 (shellCenter5 ζ t l a i) (t + l + 1) := by
  rw [puncturedSubball_def]; rfl

lemma eq_of_toZModPow_shellCenter5_eq (ζ : ℤ_[5]) {t L : ℕ} (ht : 1 ≤ t) (l : ℕ)
    (hL : L = t + l + 1) {a₁ a₂ : Fin (5 ^ (t - 1))} {i₁ i₂ : Fin 4}
    (hto : PadicInt.toZModPow L (shellCenter5 ζ t l a₁ i₁) =
      PadicInt.toZModPow L (shellCenter5 ζ t l a₂ i₂)) :
    a₁ = a₂ ∧ i₁ = i₂ := by
  subst hL
  let c₁ := shellCenter5 ζ t l a₁ i₁
  have hc₁ : c₁ ∈ puncturedSubball ζ t l a₁ i₁ := by
    rw [puncturedSubball_eq_shellCenter5]; exact center_mem_padicBall 5 c₁ (t + l + 1)
  have hc₂ : c₁ ∈ puncturedSubball ζ t l a₂ i₂ := by
    rw [puncturedSubball_eq_shellCenter5, mem_padicBall_iff_toZModPow]; exact hto
  by_contra hne
  have hne' : (l, a₁, i₁) ≠ (l, a₂, i₂) := fun h ↦
    hne ⟨congrArg (Prod.fst ∘ Prod.snd) h, congrArg (Prod.snd ∘ Prod.snd) h⟩
  exact Set.disjoint_left.mp (pairwise_disjoint_puncturedSubball ζ ht hne') hc₁ hc₂

private lemma enatVal_pow_succ_sub_self_conj {ζ x : ℤ_[5]} {t k : ℕ}
    (hζ4 : ζ ^ 4 = 1) (hx : x ∈ padicBall 5 ζ 1) (hxne : x ≠ ζ)
    (hk : ¬ 5 ∣ k) (hζe : ζ ^ (5 ^ t * k) = 1) :
    PadicInt.enatVal (x ^ (5 ^ t * k + 1) - x) = PadicInt.enatVal (x - ζ) + (t : ℕ∞) := by
  have hx_ne0 : PadicInt.toZMod x ≠ 0 := fun hx0 ↦ by
    have hζ0 := (mem_padicBall_five_one_iff_toZMod.mp hx).symm.trans hx0
    exact one_ne_zero (calc (1 : ZMod 5) = PadicInt.toZMod (ζ ^ 4) := by rw [hζ4, map_one]
      _ = (PadicInt.toZMod ζ) ^ 4 := map_pow _ _ _
      _ = 0 := by rw [hζ0]; decide)
  let r : ℕ := (PadicInt.enatVal (x - ζ)).toNat
  have hr_eq : PadicInt.enatVal (x - ζ) = (r : ℕ∞) :=
    (ENat.natCast_toNat ((PadicInt.enatVal_ne_top_iff _).mpr (sub_ne_zero.mpr hxne))).symm
  have hr1 : 1 ≤ r := by exact_mod_cast (hr_eq ▸ mem_padicBall_iff_enatVal.mp hx)
  rcases enatVal_eq_natCast_iff_dvd.mp hr_eq with ⟨hdvd_r, hndvd_r1⟩
  let u : ℤ_[5] := divideByPPow 5 r (x - ζ)
  have hu_mul : (5 : ℤ_[5]) ^ r * u = x - ζ := pow_mul_divideByPPow hdvd_r
  have hζu_ndvd : ¬ (5 : ℤ_[5]) ∣ ζ ^ 3 * u := fun ⟨q, hq⟩ ↦ hndvd_r1 <| by
    rw [pow_succ, ← hu_mul]
    exact mul_dvd_mul_left _ ⟨ζ * q, by linear_combination -u * hζ4 + ζ * hq⟩
  have hx_eq : x = ζ * (1 + (5 : ℤ_[5]) ^ r * (ζ ^ 3 * u)) := by
    linear_combination -hu_mul - (5 : ℤ_[5]) ^ r * u * hζ4
  rw [show x ^ (5 ^ t * k + 1) - x = x * (x ^ (5 ^ t * k) - 1) by rw [pow_succ']; ring,
    PadicInt.enatVal_mul, enatVal_eq_zero_of_toZMod_ne_zero hx_ne0, zero_add, hr_eq, hx_eq,
    mul_pow, hζe, one_mul, enatVal_one_add_five_pow_mul_pow_five_pow_mul_sub_one hr1 hk hζu_ndvd,
    Nat.cast_add]

private lemma enatVal_pow_four_sub_self_mod5_pm2 {m t : ℕ} (hm : 2 ≤ m)
    (hm5 : m % 5 = 2 ∨ m % 5 = 3) (ht_eq : padicValNat 5 (m ^ 2 + 1) = t)
    {ζ x : ℤ_[5]} (hζ4 : ζ ^ 4 = 1) (hζm4 : ζ ^ (m ^ 4 - 1) = 1)
    (hx : x ∈ padicBall 5 ζ 1) (hxne : x ≠ ζ) :
    PadicInt.enatVal (x ^ (m ^ 4) - x) = PadicInt.enatVal (x - ζ) + (t : ℕ∞) := by
  have hm4_ge : 16 ≤ m ^ 4 := Nat.pow_le_pow_left hm 4
  rcases exists_pow_five_mul_not_dvd (by omega : m ^ 4 - 1 ≠ 0) with ⟨k, hk_eq, hk5⟩
  rw [(padicValNat_five_pow_four_sub_one hm5).1, ht_eq] at hk_eq
  rw [hk_eq] at hζm4
  conv_lhs => rw [show m ^ 4 = 5 ^ t * k + 1 by omega]
  exact enatVal_pow_succ_sub_self_conj hζ4 hx hxne hk5 hζm4

private lemma enatVal_pow_two_sub_self_mod5_pm2 {m : ℕ} (hm : 2 ≤ m)
    (hm5 : m % 5 = 2 ∨ m % 5 = 3) {ζ x : ℤ_[5]} (hζ4 : ζ ^ 4 = 1)
    (hζm2 : ζ ^ (m ^ 2 - 1) = 1) (hx : x ∈ padicBall 5 ζ 1) (hxne : x ≠ ζ) :
    PadicInt.enatVal (x ^ (m ^ 2) - x) = PadicInt.enatVal (x - ζ) := by
  have hm2_ge : 4 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
  have hm2_mod : m ^ 2 % 5 = 4 := by rw [sq, Nat.mul_mod]; rcases hm5 with h | h <;> rw [h]
  have h := enatVal_pow_succ_sub_self_conj (t := 0) hζ4 hx hxne (by omega : ¬ 5 ∣ m ^ 2 - 1)
    (by simpa using hζm2)
  simpa only [pow_zero, one_mul, Nat.sub_add_cancel (by omega : 1 ≤ m ^ 2), Nat.cast_zero,
    add_zero] using h

private lemma monomialPoly_eval_iter (m k : ℕ) (x : ℤ_[5]) :
    (fun y ↦ (monomialPoly 5 m).eval y)^[k] x = x ^ (m ^ k) := by
  rw [eval_monomialPoly, monomialMap_iterate]

/-- For $m \ge 2$ with $m \equiv \pm 2 \pmod 5$ and $t = \nu_5(m^2 + 1)$, the $4$-element orbit
of `shellCenter5 ζ t l a i` modulo $5^{t+l+1}$ is a growing $4$-cycle at level $t + l + 1$. -/
theorem growsAtLevel_four_orbit_of_shellCenter {m t l : ℕ} (hm : 2 ≤ m)
    (hm5 : m % 5 = 2 ∨ m % 5 = 3) (ht_eq : padicValNat 5 (m ^ 2 + 1) = t)
    {ζ : ℤ_[5]} (hζ4 : ζ ^ 4 = 1) (hζm2 : ζ ^ (m ^ 2 - 1) = 1) (hζm4 : ζ ^ (m ^ 4 - 1) = 1)
    (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    let c := shellCenter5 ζ t l a i
    let u := PadicInt.toZModPow (t + l + 1) c
    let σ := (Finset.range 4).image (fun k ↦ (evalModPow (monomialPoly 5 m) (t + l + 1))^[k] u)
    u ∈ σ ∧ GrowsAtLevel (monomialPoly 5 m) (t + l + 1) 4 σ := by
  intro c u σ
  have ht1 : 1 ≤ t := ht_eq ▸ (padicValNat_five_pow_four_sub_one hm5).2
  have hv_c : PadicInt.enatVal (c - ζ) = ((l + 1 : ℕ) : ℕ∞) :=
    enatVal_sub_eq_of_mem_puncturedSubball ht1
      (by rw [puncturedSubball_eq_shellCenter5]; exact center_mem_padicBall 5 c (t + l + 1))
  have hc_ball : c ∈ padicBall 5 ζ 1 := by
    rw [mem_padicBall_iff_enatVal, hv_c]; exact_mod_cast (by omega : 1 ≤ l + 1)
  have hc_ne : c ≠ ζ := fun h ↦ by
    rw [h, sub_self, PadicInt.enatVal_zero] at hv_c; exact ENat.natCast_ne_top _ hv_c.symm
  have hv4 : PadicInt.enatVal (c ^ (m ^ 4) - c) = ((t + l + 1 : ℕ) : ℕ∞) := by
    rw [enatVal_pow_four_sub_self_mod5_pm2 hm hm5 ht_eq hζ4 hζm4 hc_ball hc_ne, hv_c,
      ← Nat.cast_add]
    exact congrArg Nat.cast (by omega)
  rcases enatVal_eq_natCast_iff_dvd.mp hv4 with ⟨hdvd4, hndvd4⟩
  have hndvd2 : ¬ (5 : ℤ_[5]) ^ (t + l + 1) ∣ c ^ (m ^ 2) - c := by
    rw [five_pow_dvd_iff_le_enatVal_conj,
      enatVal_pow_two_sub_self_mod5_pm2 hm hm5 hζ4 hζm2 hc_ball hc_ne, hv_c]
    exact_mod_cast (by omega : ¬ t + l + 1 ≤ l + 1)
  have hper4 : Function.IsPeriodicPt (evalModPow (monomialPoly 5 m) (t + l + 1)) 4 u := by
    change (evalModPow (monomialPoly 5 m) (t + l + 1))^[4] u = u
    rw [evalModPow_iterate_toZModPow, monomialPoly_eval_iter]
    exact ((PadicInt.toZModPow_eq_iff_dvd_sub (t + l + 1)).mpr hdvd4).symm
  have hmin4 : Function.minimalPeriod (evalModPow (monomialPoly 5 m) (t + l + 1)) u = 4 := by
    have hdvd_p := hper4.minimalPeriod_dvd
    have hpos := hper4.minimalPeriod_pos (by decide)
    have hle := Nat.le_of_dvd (by decide) hdvd_p
    have hndvd_p2 : ¬ Function.minimalPeriod (evalModPow (monomialPoly 5 m) (t + l + 1)) u ∣ 2 :=
      fun hd ↦ hndvd2 <| (PadicInt.toZModPow_eq_iff_dvd_sub (t + l + 1)).mp <| by
        have h2 : (evalModPow (monomialPoly 5 m) (t + l + 1))^[2] u = u :=
          Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr hd
        rw [evalModPow_iterate_toZModPow, monomialPoly_eval_iter] at h2; exact h2.symm
    set d := Function.minimalPeriod (evalModPow (monomialPoly 5 m) (t + l + 1)) u
    interval_cases d <;> simp_all
  have hcyc := isCycleAtLevel_of_minimalPeriod (by omega : 1 ≤ t + l + 1) (by decide) hmin4
  have hu_mem : u ∈ σ := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by decide), rfl⟩
  have hm4_mod5 : m ^ 4 % 5 = 1 := by
    have hm2_mod5 : m ^ 2 % 5 = 4 := by rw [sq, Nat.mul_mod]; rcases hm5 with h | h <;> rw [h]
    rw [show m ^ 4 = m ^ 2 * m ^ 2 by ring, Nat.mul_mod, hm2_mod5]
  refine ⟨hu_mem, growsAtLevel_iff_exists.mpr ⟨hcyc, c, hu_mem, ?_, fun h0 ↦ hndvd4 ?_⟩⟩
  · rw [cycleMultiplier_monomialPoly 5 m 4, map_mul, map_natCast, map_pow,
      mem_padicBall_five_one_iff_toZMod.mp hc_ball, ← map_pow, hζm4, map_one, mul_one,
      ← ZMod.natCast_mod (m ^ 4) 5, hm4_mod5]; simp
  · have hmul := mul_dvd_mul_left ((5 : ℤ_[5]) ^ (t + l + 1))
      ((five_dvd_iff_toZMod_eq_zero_conj _).mpr h0)
    have hps := pow_mul_cycleShift hcyc (x := c) hu_mem
    rw [monomialPoly_eval_iter] at hps; simp only [Nat.cast_ofNat] at hps
    rwa [← pow_succ, hps] at hmul

private lemma ncard_growsAtLevel_four_of_roots {m t L d : ℕ} (hm : 2 ≤ m)
    (hm5 : m % 5 = 2 ∨ m % 5 = 3) (ht_eq : padicValNat 5 (m ^ 2 + 1) = t) (hL : t + 1 ≤ L)
    (roots : Fin d → ℤ_[5]) (h4 : ∀ j, roots j ^ 4 = 1)
    (hm2_root : ∀ j, roots j ^ (m ^ 2 - 1) = 1) (hm4_root : ∀ j, roots j ^ (m ^ 4 - 1) = 1)
    (hdisj : Pairwise (fun j₁ j₂ ↦ Disjoint (padicBall 5 (roots j₁) 1) (padicBall 5 (roots j₂) 1)))
    (hcover : ∀ x : ℤ_[5], PadicInt.toZMod x ≠ 0 →
      (PadicInt.toZMod x) ^ (m ^ 4) = PadicInt.toZMod x → ∃ j, x ∈ padicBall 5 (roots j) 1) :
    {σ : Finset (ZMod (5 ^ L)) | GrowsAtLevel (monomialPoly 5 m) L 4 σ}.ncard =
      d * 5 ^ (t - 1) := by
  classical
  have ht1 : 1 ≤ t := ht_eq ▸ (padicValNat_five_pow_four_sub_one hm5).2
  have hm4_ge : 16 ≤ m ^ 4 := Nat.pow_le_pow_left hm 4
  obtain ⟨l, rfl⟩ : ∃ l, L = t + l + 1 := ⟨L - t - 1, by omega⟩
  let φ : Fin (5 ^ (t - 1)) × Fin 4 × Fin d → ZMod (5 ^ (t + l + 1)) :=
    fun p ↦ PadicInt.toZModPow (t + l + 1) (shellCenter5 (roots p.2.2) t l p.1 p.2.1)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨a₁, i₁, j₁⟩ ⟨a₂, i₂, j₂⟩ hφ
    let c₁ := shellCenter5 (roots j₁) t l a₁ i₁
    have hc₁ : c₁ ∈ puncturedSubball (roots j₁) t l a₁ i₁ := by
      rw [puncturedSubball_eq_shellCenter5]; exact center_mem_padicBall 5 c₁ (t + l + 1)
    have hc₂ : c₁ ∈ puncturedSubball (roots j₂) t l a₂ i₂ := by
      rw [puncturedSubball_eq_shellCenter5, mem_padicBall_iff_toZModPow]; exact hφ
    have hj_eq : j₁ = j₂ := by
      by_contra hne
      have hb : ∀ {j a i}, c₁ ∈ puncturedSubball (roots j) t l a i →
          c₁ ∈ padicBall 5 (roots j) 1 := fun h ↦ by
        rw [mem_padicBall_iff_enatVal, enatVal_sub_eq_of_mem_puncturedSubball ht1 h]
        exact_mod_cast (by omega : 1 ≤ l + 1)
      exact Set.disjoint_left.mp (hdisj hne) (hb hc₁) (hb hc₂)
    subst hj_eq
    rcases eq_of_toZModPow_shellCenter5_eq (roots j₁) ht1 l rfl hφ with ⟨rfl, rfl⟩; rfl
  let U : Finset (ZMod (5 ^ (t + l + 1))) := Finset.univ.image φ
  have hU_card : U.card = 4 * (d * 5 ^ (t - 1)) := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; ring
  let G : Finset (Finset (ZMod (5 ^ (t + l + 1)))) :=
    Finset.univ.filter (fun σ ↦ GrowsAtLevel (monomialPoly 5 m) (t + l + 1) 4 σ)
  have hG_disj : (G : Set (Finset (ZMod (5 ^ (t + l + 1))))).PairwiseDisjoint id :=
    fun _ h₁ _ h₂ hne ↦
      ((Finset.mem_filter.mp h₁).2.1.eq_or_disjoint (Finset.mem_filter.mp h₂).2.1).resolve_left
        fun ⟨heq, _⟩ ↦ hne heq
  have hbiUnion : G.biUnion id = U := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, id_eq,
      Finset.mem_image, Prod.exists, U, G]
    refine ⟨fun ⟨σ, hg, huσ⟩ ↦ ?_, fun ⟨a, i, j, hu⟩ ↦ ?_⟩
    · rcases ZMod.ringHom_surjective (PadicInt.toZModPow (p := 5) (t + l + 1)) u with ⟨x, rfl⟩
      have hx_ne0 : PadicInt.toZMod x ≠ 0 := fun hx0 ↦ by
        have ha1 := (hg.2 x huσ).1
        rw [cycleMultiplier_monomialPoly 5 m 4, map_mul, map_pow, hx0,
          zero_pow (by omega : m ^ 4 - 1 ≠ 0), mul_zero] at ha1
        exact zero_ne_one ha1
      have hrm4 : (PadicInt.toZMod x) ^ (m ^ 4) = PadicInt.toZMod x := by
        have hdvd : (5 : ℤ_[5]) ^ (t + l + 1) ∣ x ^ (m ^ 4) - x := by
          have h := dvd_iterate_sub_of_mem_cycleCylinder hg.1 huσ
          rw [monomialPoly_eval_iter] at h; simpa only [Nat.cast_ofNat] using h
        have h0 := (five_dvd_iff_toZMod_eq_zero_conj _).mp
          ((dvd_pow_self (5 : ℤ_[5]) (by omega)).trans hdvd)
        rw [map_sub, map_pow, sub_eq_zero] at h0; exact h0
      rcases hcover x hx_ne0 hrm4 with ⟨j, hx_ball⟩
      have hv_fx : PadicInt.enatVal (x ^ (m ^ 4) - x) = ((t + l + 1 : ℕ) : ℕ∞) := by
        have h := enatVal_iterate_sub_eq_add_cycleValB hg.1 huσ
        rw [monomialPoly_eval_iter, cycleValB_def,
          enatVal_eq_zero_of_toZMod_ne_zero (hg.2 x huσ).2, add_zero] at h
        exact h
      have hx_ne : x ≠ roots j := fun hxeq ↦ by
        have hfix : x ^ (m ^ 4) = x := by
          rw [hxeq, show m ^ 4 = (m ^ 4 - 1) + 1 by omega, pow_succ', hm4_root j, mul_one]
        rw [hfix, sub_self, PadicInt.enatVal_zero] at hv_fx; exact ENat.natCast_ne_top _ hv_fx.symm
      have hx_mem : x ∈ padicBall 5 (roots j) 1 \ {roots j} := ⟨hx_ball, hx_ne⟩
      rw [← biUnion_puncturedSubball (roots j) ht1] at hx_mem
      simp only [Set.mem_iUnion] at hx_mem
      rcases hx_mem with ⟨l', a, i, hx_sub⟩
      have hveq : PadicInt.enatVal (x ^ (m ^ 4) - x) = ((l' + 1 + t : ℕ) : ℕ∞) := by
        rw [enatVal_pow_four_sub_self_mod5_pm2 hm hm5 ht_eq (h4 j) (hm4_root j) hx_ball hx_ne,
          enatVal_sub_eq_of_mem_puncturedSubball ht1 hx_sub, ← Nat.cast_add]
      have hl_eq : l' = l := by
        have hcast : l' + 1 + t = t + l + 1 := by exact_mod_cast hveq.symm.trans hv_fx
        omega
      subst l'
      rw [puncturedSubball_eq_shellCenter5, mem_padicBall_iff_toZModPow] at hx_sub
      exact ⟨a, i, j, hx_sub.symm⟩
    · subst hu
      rcases growsAtLevel_four_orbit_of_shellCenter (l := l) hm hm5 ht_eq (h4 j) (hm2_root j)
        (hm4_root j) a i with ⟨hu_mem, hg⟩
      exact ⟨_, hg, hu_mem⟩
  have hdouble : 4 * G.card = 4 * (d * 5 ^ (t - 1)) := by
    calc 4 * G.card = ∑ _σ ∈ G, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ σ ∈ G, σ.card := Finset.sum_congr rfl fun _ hσ ↦
            ((Finset.mem_filter.mp hσ).2.1.card_eq).symm
      _ = (G.biUnion id).card := (Finset.card_biUnion hG_disj).symm
      _ = 4 * (d * 5 ^ (t - 1)) := by rw [hbiUnion, hU_card]
  have hset : {σ : Finset (ZMod (5 ^ (t + l + 1))) |
      GrowsAtLevel (monomialPoly 5 m) (t + l + 1) 4 σ} = (G : Set _) := by ext σ; simp [G]
  rw [hset, Set.ncard_coe_finset, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hdouble]

/-- Unconditional growing $4$-cycle count for $m \ge 2$ with $m \equiv \pm 2 \pmod{10}$: writing
$t = \nu_5(m^2 + 1) = \max\{\nu_5(m - \mathfrak{i}), \nu_5(m + \mathfrak{i})\}$, at every level
$L \ge t + 1$ the monomial polynomial $X^m$ over $\mathbb{Z}_5$ has exactly $5^{t - 1}$ growing
$4$-cycles. -/
theorem conj_Z5_mod10_eq_pm2 {m : ℕ} (hm : 2 ≤ m) (hm10 : m % 10 = 2 ∨ m % 10 = 8) {L : ℕ}
    (hL : padicValNat 5 (m ^ 2 + 1) + 1 ≤ L) :
    {σ : Finset (ZMod (5 ^ L)) | GrowsAtLevel (monomialPoly 5 m) L 4 σ}.ncard =
      5 ^ (padicValNat 5 (m ^ 2 + 1) - 1) := by
  generalize ht_eq : padicValNat 5 (m ^ 2 + 1) = t at hL ⊢
  have hm5 : m % 5 = 2 ∨ m % 5 = 3 := by omega
  have hm2 : 2 ∣ m := by omega
  have hcard := ncard_growsAtLevel_four_of_roots hm hm5 ht_eq hL (fun _ : Fin 1 ↦ (1 : ℤ_[5]))
    (fun _ ↦ one_pow 4) (fun _ ↦ one_pow _) (fun _ ↦ one_pow _)
    (fun j₁ j₂ hne ↦ False.elim (hne (Subsingleton.elim j₁ j₂)))
    (fun x hx0 hrm4 ↦ by
      rcases hm2 with ⟨k, rfl⟩
      have h1 : (PadicInt.toZMod x) ^ ((2 * k) ^ 4) = 1 := by
        rw [show (2 * k) ^ 4 = 4 * (4 * k ^ 4) by ring, pow_mul, zmod_five_pow_four_eq_one hx0,
          one_pow]
      exact ⟨0, by rw [mem_padicBall_five_one_iff_toZMod, map_one, ← hrm4, h1]⟩)
  simpa using hcard

/-- Unconditional growing $4$-cycle count for $m \ge 2$ with $m \equiv \pm 7 \pmod{10}$: writing
$t = \nu_5(m^2 + 1) = \max\{\nu_5(m - \mathfrak{i}), \nu_5(m + \mathfrak{i})\}$, at every level
$L \ge t + 1$ the monomial polynomial $X^m$ over $\mathbb{Z}_5$ has exactly $4 \cdot 5^{t - 1}$
growing $4$-cycles. -/
theorem conj_Z5_mod10_eq_pm7 {m : ℕ} (hm : 2 ≤ m) (hm10 : m % 10 = 7 ∨ m % 10 = 3) {L : ℕ}
    (hL : padicValNat 5 (m ^ 2 + 1) + 1 ≤ L) :
    {σ : Finset (ZMod (5 ^ L)) | GrowsAtLevel (monomialPoly 5 m) L 4 σ}.ncard =
      4 * 5 ^ (padicValNat 5 (m ^ 2 + 1) - 1) := by
  generalize ht_eq : padicValNat 5 (m ^ 2 + 1) = t at hL ⊢
  have hm5 : m % 5 = 2 ∨ m % 5 = 3 := by omega
  have hm_odd : m % 4 = 1 ∨ m % 4 = 3 := by omega
  have hm2_mod4 : m ^ 2 % 4 = 1 := by rw [sq, Nat.mul_mod]; rcases hm_odd with h | h <;> rw [h]
  have hm4_mod4 : m ^ 4 % 4 = 1 := by
    rw [show m ^ 4 = m ^ 2 * m ^ 2 by ring, Nat.mul_mod, hm2_mod4]
  have hm2_ge : 4 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
  have hm4_ge : 16 ≤ m ^ 4 := Nat.pow_le_pow_left hm 4
  exact ncard_growsAtLevel_four_of_roots hm hm5 ht_eq hL activeRootZ5 activeRootZ5_pow_four
    (fun j ↦ by
      rcases (by omega : 4 ∣ m ^ 2 - 1) with ⟨q, hq⟩
      rw [hq, pow_mul, activeRootZ5_pow_four j, one_pow])
    (fun j ↦ by
      rcases (by omega : 4 ∣ m ^ 4 - 1) with ⟨q, hq⟩
      rw [hq, pow_mul, activeRootZ5_pow_four j, one_pow])
    disjoint_padicBall_activeRootZ5
    (fun x hx0 _ ↦ by
      rcases zmod_five_cases_conj (PadicInt.toZMod x) with h0 | h1 | h2 | h3 | h4
      · exact False.elim (hx0 h0)
      · exact ⟨0, by rw [mem_padicBall_five_one_iff_toZMod, toZMod_activeRootZ5]; exact h1⟩
      · exact ⟨2, by rw [mem_padicBall_five_one_iff_toZMod, toZMod_activeRootZ5]; exact h2⟩
      · exact ⟨3, by rw [mem_padicBall_five_one_iff_toZMod, toZMod_activeRootZ5]; exact h3⟩
      · exact ⟨1, by rw [mem_padicBall_five_one_iff_toZMod, toZMod_activeRootZ5]; exact h4⟩)

/-- Counterexample showing that $t = \min\{\nu_5(m - \mathfrak{i}), \nu_5(m + \mathfrak{i})\}$
collapses to $0$ for every $m \equiv \pm 2 \pmod 5$; at $m = 7 \equiv 7 \pmod{10}$, the minimum is
$0$ while the maximum is $\nu_5(7^2 + 1) = 2$, and the level-$3$ growing $4$-cycle count is
$20 \neq 4$. -/
theorem counterexample_conj_Z5_min_formula :
    (∀ m : ℕ, m % 5 = 2 ∨ m % 5 = 3 →
      min (PadicInt.enatVal ((m : ℤ_[5]) - padicFiveI))
        (PadicInt.enatVal ((m : ℤ_[5]) + padicFiveI)) = 0) ∧
      2 ≤ 7 ∧ 7 % 10 = 7 ∧
      min (PadicInt.enatVal ((7 : ℤ_[5]) - padicFiveI))
        (PadicInt.enatVal ((7 : ℤ_[5]) + padicFiveI)) = 0 ∧
      max (PadicInt.enatVal ((7 : ℤ_[5]) - padicFiveI))
        (PadicInt.enatVal ((7 : ℤ_[5]) + padicFiveI)) = 2 ∧
      {σ : Finset (ZMod (5 ^ 3)) | GrowsAtLevel (monomialPoly 5 7) 3 4 σ}.ncard = 20 ∧
      20 ≠ 4 := by
  have hv7 : padicValNat 5 (7 ^ 2 + 1) = 2 :=
    padicValNat_five_eq_of_eq_mul (q := 2) (by decide) (by decide) (by decide)
  have hmax7 : max (PadicInt.enatVal ((7 : ℤ_[5]) - padicFiveI))
      (PadicInt.enatVal ((7 : ℤ_[5]) + padicFiveI)) = 2 := by
    have h := max_enatVal_sub_add_padicFiveI_eq (m := 7) (Or.inl (by decide))
    rw [hv7] at h; exact_mod_cast h
  have hncard7 :
      {σ : Finset (ZMod (5 ^ 3)) | GrowsAtLevel (monomialPoly 5 7) 3 4 σ}.ncard = 20 := by
    have h := conj_Z5_mod10_eq_pm7 (m := 7) (by decide) (Or.inl (by decide)) (L := 3)
      (by rw [hv7])
    rw [hv7] at h; simpa using h
  refine ⟨fun _ hm5 ↦ min_enatVal_sub_add_padicFiveI_eq_zero hm5, by decide, by decide,
    min_enatVal_sub_add_padicFiveI_eq_zero (m := 7) (Or.inl (by decide)),
    hmax7, hncard7, by decide⟩

end ConjectureProof


end Papers.arxiv_1909_05605

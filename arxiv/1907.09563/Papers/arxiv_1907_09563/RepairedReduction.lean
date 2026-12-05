module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Gauwin, Anca Muscholl, Michael
   Raskin, "Minimization of visibly pushdown automata is NP-complete", arXiv:1907.09563,
   https://arxiv.org/abs/1907.09563, DOI: https://doi.org/10.23638/LMCS-16(1:14)2020. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.GCD.Basic
public import Papers.arxiv_1907_09563.Immersion
public import Papers.arxiv_1907_09563.UnaryCycles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Repaired Binary-Alphabet Reduction from 3-Colorability to `MinImmersion`

Formalizes the repaired binary-alphabet `{0, 1}` Section 3 construction for Gauwin–Muscholl–Raskin
(`arXiv:1907.09563`), resolving the three discrepancies documented in `SourceSection3Audit.lean`
and `README.md` (`## Formalization Notes`) while preserving the full structure of Section 3:

* Parameters (`n ≥ 1`): `K = n + 3` counting periods (`p₁ = c₀`, `p₂ = c₁`, `p₃ = c₂`, and
  per-vertex periods `a_i = c_{3 + i}` for `i < n`), dispatch cycle length
  `m = 2(1 + n + n² + 2K²) + 2`, periods `c_t = 4Km + 2(t + 1)`, and target bound
  `N = 3m + ∑_{t < K} c_t = 3m + 4K²m + K(K + 1)`.
* Elementary `lcm` separation (`repBound_lt_lcm_m`, `repBound_lt_lcm_period`) requiring no
  prime-finding in polynomial time.
* Repaired `lem:cycles` (`repaired_lem_cycles`), repaired `lem:disjoint-cycles`
  (`repaired_lem_disjoint_cycles`), and repaired `lem:red` (`repaired_lem_red`).
-/

public section

namespace Papers.arxiv_1907_09563

/-! ### Parameters and elementary `lcm` separation bounds -/

/-- Number of counting cycles `K = n + 3`: three dispatch markers `p₁, p₂, p₃` and one
per-vertex counting cycle `a_i` for each `i < n`. -/
@[expose]
public def repK (n : ℕ) : ℕ := n + 3

/-- Even dispatch cycle length `m = 2(1 + n + n² + 2K²) + 2`, large enough to house all vertex
and edge slots and guarantee `Nat.lcm m c_t > N`. -/
@[expose]
public def repM (n : ℕ) : ℕ :=
  2 * (1 + n + n * n + 2 * repK n * repK n) + 2

/-- Length of the `t`-th counting cycle (`0 ≤ t < repK n`): `c_t = 4Km + 2(t + 1)`. -/
@[expose]
public def repPeriod (n t : ℕ) : ℕ :=
  4 * repK n * repM n + 2 * (t + 1)

/-- Exact target immersion size bound `N = 3m + ∑_{t < K} c_t = 3m + 4K²m + K(K + 1)`. -/
@[expose]
public def repBound (n : ℕ) : ℕ :=
  3 * repM n + 4 * repK n * repK n * repM n + repK n * (repK n + 1)

public theorem repK_pos (n : ℕ) : 0 < repK n := by unfold repK; omega

public theorem repM_pos (n : ℕ) : 0 < repM n := by unfold repM; omega

public theorem repM_gt_one (n : ℕ) : 1 < repM n := by unfold repM repK; nlinarith

public theorem repM_even (n : ℕ) : repM n % 2 = 0 := by unfold repM; omega

public theorem repPeriod_pos (n t : ℕ) : 0 < repPeriod n t := by unfold repPeriod; omega

private lemma sum_range_two_mul_succ (k : ℕ) :
    ∑ t ∈ Finset.range k, 2 * (t + 1) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

public theorem sum_repPeriod (n : ℕ) :
    ∑ t : Fin (repK n), repPeriod n t.val =
      4 * repK n * repK n * repM n + repK n * (repK n + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun t => repPeriod n t)]
  simp only [repPeriod, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    sum_range_two_mul_succ]
  ring

public theorem repBound_eq (n : ℕ) :
    repBound n = 3 * repM n + ∑ t : Fin (repK n), repPeriod n t.val := by
  rw [sum_repPeriod, repBound]
  ring

/-- `Nat.lcm (repM n) (repPeriod n t) > repBound n` for every `t < repK n`. -/
public theorem repBound_lt_lcm_m (n : ℕ) {t : ℕ} (ht : t < repK n) :
    repBound n < Nat.lcm (repM n) (repPeriod n t) := by
  set K := repK n
  set m := repM n
  have hK : 3 ≤ K := by unfold K repK; omega
  have hm : 4 * K * K + 4 ≤ m := by
    have : m = 2 * (1 + n + n * n + 2 * K * K) + 2 := rfl
    nlinarith
  have hgcd : Nat.gcd m (repPeriod n t) ≤ 2 * K := by
    have heq : repPeriod n t = 2 * (t + 1) + (4 * K) * m := by
      change 4 * K * m + 2 * (t + 1) = 2 * (t + 1) + (4 * K) * m; ring
    rw [heq, Nat.gcd_add_mul_right_right]
    exact le_trans (Nat.gcd_le_right m (by omega)) (by omega)
  have hmul : Nat.gcd m (repPeriod n t) * Nat.lcm m (repPeriod n t) = m * repPeriod n t :=
    Nat.gcd_mul_lcm m (repPeriod n t)
  have hper_gt : 4 * K * m < repPeriod n t := by
    change 4 * K * m < 4 * K * m + 2 * (t + 1); omega
  have hprod : 2 * K * (2 * m * m) < 2 * K * Nat.lcm m (repPeriod n t) := by
    have h1 : Nat.gcd m (repPeriod n t) * Nat.lcm m (repPeriod n t) ≤
        2 * K * Nat.lcm m (repPeriod n t) := Nat.mul_le_mul_right _ hgcd
    nlinarith
  have hlcm_gt : 2 * m * m < Nat.lcm m (repPeriod n t) :=
    lt_of_mul_lt_mul_left hprod (Nat.zero_le _)
  have hbound_lt : repBound n < 2 * m * m := by
    unfold repBound
    change 3 * m + 4 * K * K * m + K * (K + 1) < 2 * m * m
    nlinarith
  exact lt_trans hbound_lt hlcm_gt

/-- `Nat.lcm (repPeriod n t₁) (repPeriod n t₂) > repBound n` for all distinct `t₁, t₂ < repK n`. -/
public theorem repBound_lt_lcm_period (n : ℕ) {t₁ t₂ : ℕ}
    (ht₁ : t₁ < repK n) (ht₂ : t₂ < repK n) (hne : t₁ ≠ t₂) :
    repBound n < Nat.lcm (repPeriod n t₁) (repPeriod n t₂) := by
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · rw [Nat.lcm_comm]
    exact this ht₂ ht₁ hne.symm (by omega)
  set K := repK n
  set m := repM n
  have hK : 3 ≤ K := by unfold K repK; omega
  have hm : 4 * K * K + 4 ≤ m := by
    have : m = 2 * (1 + n + n * n + 2 * K * K) + 2 := rfl
    nlinarith
  have hdiff : repPeriod n t₂ = repPeriod n t₁ + 2 * (t₂ - t₁) := by
    unfold repPeriod; omega
  have hgcd : Nat.gcd (repPeriod n t₁) (repPeriod n t₂) ≤ 2 * K := by
    rw [hdiff, Nat.gcd_self_add_right]
    exact le_trans (Nat.gcd_le_right _ (by omega)) (by omega)
  have hmul : Nat.gcd (repPeriod n t₁) (repPeriod n t₂) *
      Nat.lcm (repPeriod n t₁) (repPeriod n t₂) = repPeriod n t₁ * repPeriod n t₂ :=
    Nat.gcd_mul_lcm _ _
  have hp1 : 4 * K * m < repPeriod n t₁ := by
    change 4 * K * m < 4 * K * m + 2 * (t₁ + 1); omega
  have hp2 : 4 * K * m < repPeriod n t₂ := by
    change 4 * K * m < 4 * K * m + 2 * (t₂ + 1); omega
  have hprod : 2 * K * (2 * m * m) < 2 * K * Nat.lcm (repPeriod n t₁) (repPeriod n t₂) := by
    have h1 : Nat.gcd (repPeriod n t₁) (repPeriod n t₂) *
        Nat.lcm (repPeriod n t₁) (repPeriod n t₂) ≤
        2 * K * Nat.lcm (repPeriod n t₁) (repPeriod n t₂) := Nat.mul_le_mul_right _ hgcd
    have h2 : (4 * K * m) * (4 * K * m) < repPeriod n t₁ * repPeriod n t₂ :=
      Nat.mul_lt_mul_of_lt_of_lt hp1 hp2
    have h3 : 2 * K * (2 * m * m) ≤ (4 * K * m) * (4 * K * m) := by nlinarith
    omega
  have hlcm_gt : 2 * m * m < Nat.lcm (repPeriod n t₁) (repPeriod n t₂) :=
    lt_of_mul_lt_mul_left hprod (Nat.zero_le _)
  have hbound_lt : repBound n < 2 * m * m := by
    unfold repBound
    change 3 * m + 4 * K * K * m + K * (K + 1) < 2 * m * m
    nlinarith
  exact lt_trans hbound_lt hlcm_gt

/-! ### Repaired Section 3 language family `L_0^{rep}, …, L_{n-1}^{rep}` -/

/-- Dispatch-cycle vertex slot `2(1 + i)` for vertex `i < n`. -/
@[expose]
public def vertexSlot (i : ℕ) : ℕ := 2 * (1 + i)

/-- Dispatch-cycle edge slot `2(1 + n + u·n + v)` for ordered pair `(u, v)` (`u < v < n`). -/
@[expose]
public def edgeSlot (n u v : ℕ) : ℕ := 2 * (1 + n + u * n + v)

public theorem vertexSlot_lt_repM {n i : ℕ} (hi : i < n) : vertexSlot i < repM n := by
  unfold vertexSlot repM repK; nlinarith

public theorem edgeSlot_lt_repM {n u v : ℕ} (hu : u < n) (hv : v < n) :
    edgeSlot n u v < repM n := by
  unfold edgeSlot repM repK; nlinarith

public theorem vertexSlot_eq (i : ℕ) : vertexSlot i = 2 * (1 + i) := rfl

public theorem edgeSlot_eq (n u v : ℕ) : edgeSlot n u v = 2 * (1 + n + u * n + v) := rfl

/-- Target counting-cycle index (`Fin (repK n)`) at dispatch position `d` for vertex `i`:
* `d % m = 0` → `0` (`p₁`),
* `d % m = 1` → `1` (`p₂`),
* odd `d % m ≥ 3` → `2` (`p₃`),
* `d % m = vertexSlot i` → `3 + i` (`a_i`),
* `d % m = edgeSlot n u v` with `u < v < n`, `adj u v = true`, and `i ∈ {u, v}` → `3 + i` (`a_i`),
* all other positions → `none`. -/
@[expose]
public def repPosIdx {n : ℕ} (adj : Fin n → Fin n → Bool) (i : Fin n) (d : ℕ) :
    Option (Fin (repK n)) :=
  let r := d % repM n
  if r = 0 then some ⟨0, repK_pos n⟩
  else if r = 1 then some ⟨1, by unfold repK; omega⟩
  else if r % 2 = 1 then some ⟨2, by unfold repK; omega⟩
  else
    let idx := r / 2 - 1
    if idx = i.val then some ⟨3 + i.val, by unfold repK; omega⟩
    else if h : n ≤ idx ∧ idx < n + n * n then
      let e := idx - n
      let u := e / n
      let v := e % n
      if huv : u < n ∧ v < n ∧ u < v then
        if (i.val = u ∨ i.val = v) ∧ adj ⟨u, huv.1⟩ ⟨v, huv.2.1⟩ = true then
          some ⟨3 + i.val, by unfold repK; omega⟩
        else none
      else none
    else none

/-- The repaired language family `L_i^{rep} ⊆ 0* 1 0*` for a graph `(Fin n, adj)`. -/
@[expose]
public def repairedLangs {n : ℕ} (adj : Fin n → Fin n → Bool) (i : Fin n) : Language Bool :=
  { w | ∃ (a b : ℕ) (t : Fin (repK n)), repPosIdx adj i a = some t ∧ repPeriod n t.val ∣ b ∧
      w = List.replicate a false ++ true :: List.replicate b false }

public theorem repPosIdx_mem_four {n : ℕ} (adj : Fin n → Fin n → Bool) (i : Fin n) (a : ℕ)
    (t : Fin (repK n)) (ht : repPosIdx adj i a = some t) :
    t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 + i.val := by
  dsimp only [repPosIdx] at ht
  split_ifs at ht <;> simp only [Option.some.injEq] at ht
  · exact Or.inl (congrArg Fin.val ht.symm)
  · exact Or.inr (Or.inl (congrArg Fin.val ht.symm))
  · exact Or.inr (Or.inr (Or.inl (congrArg Fin.val ht.symm)))
  · exact Or.inr (Or.inr (Or.inr (congrArg Fin.val ht.symm)))
  · exact Or.inr (Or.inr (Or.inr (congrArg Fin.val ht.symm)))

public theorem repPosIdx_eq_some_iff_lt {n : ℕ} (adj : Fin n → Fin n → Bool) (i : Fin n)
    {d : ℕ} (hd : d < repM n) (t : Fin (repK n)) :
    repPosIdx adj i d = some t ↔
      (d = 0 ∧ t.val = 0) ∨
      (d = 1 ∧ t.val = 1) ∨
      (3 ≤ d ∧ d % 2 = 1 ∧ t.val = 2) ∨
      (d = vertexSlot i.val ∧ t.val = 3 + i.val) ∨
      (∃ u v : Fin n, u.val < v.val ∧ (i.val = u.val ∨ i.val = v.val) ∧
        adj u v = true ∧ d = edgeSlot n u.val v.val ∧ t.val = 3 + i.val) := by
  by_cases h0 : d = 0
  · have hval : repPosIdx adj i d = some ⟨0, repK_pos n⟩ := by subst h0; simp [repPosIdx]
    rw [hval, Option.some.injEq, Fin.ext_iff]
    constructor
    · intro h; exact Or.inl ⟨h0, h.symm⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -, -⟩ | ⟨h, -⟩ | ⟨_, _, -, -, -, h, -⟩)
      · exact h.symm
      · omega
      · omega
      · unfold vertexSlot at h; omega
      · unfold edgeSlot at h; omega
  · by_cases h1 : d = 1
    · have hval : repPosIdx adj i d = some ⟨1, by unfold repK; omega⟩ := by
        subst h1; simp [repPosIdx, Nat.mod_eq_of_lt hd]
      rw [hval, Option.some.injEq, Fin.ext_iff]
      constructor
      · intro h; exact Or.inr (Or.inl ⟨h1, h.symm⟩)
      · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -, -⟩ | ⟨h, -⟩ | ⟨_, _, -, -, -, h, -⟩)
        · omega
        · exact h.symm
        · omega
        · unfold vertexSlot at h; omega
        · unfold edgeSlot at h; omega
    · by_cases hodd : d % 2 = 1
      · have hval : repPosIdx adj i d = some ⟨2, by unfold repK; omega⟩ := by
          dsimp only [repPosIdx]; simp [Nat.mod_eq_of_lt hd, h0, h1, hodd]
        rw [hval, Option.some.injEq, Fin.ext_iff]
        constructor
        · intro h; exact Or.inr (Or.inr (Or.inl ⟨by omega, hodd, h.symm⟩))
        · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨_, _, -, -, -, h, -⟩)
          · omega
          · omega
          · exact h.symm
          · unfold vertexSlot at h; omega
          · unfold edgeSlot at h; omega
      · by_cases hidx_i : d / 2 - 1 = i.val
        · have hval : repPosIdx adj i d = some ⟨3 + i.val, by unfold repK; omega⟩ := by
            dsimp only [repPosIdx]; simp [Nat.mod_eq_of_lt hd, h0, h1, hodd, hidx_i]
          rw [hval, Option.some.injEq, Fin.ext_iff]
          constructor
          · intro h
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold vertexSlot; omega, h.symm⟩)))
          · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h⟩ | ⟨_, _, -, -, -, h, -⟩)
            · omega
            · omega
            · omega
            · exact h.symm
            · unfold edgeSlot at h; omega
        · by_cases hrange : n ≤ d / 2 - 1 ∧ d / 2 - 1 < n + n * n
          · have hn_pos : 0 < n := by omega
            have hu_lt : (d / 2 - 1 - n) / n < n := Nat.div_lt_of_lt_mul (by omega)
            have hv_lt : (d / 2 - 1 - n) % n < n := Nat.mod_lt _ hn_pos
            have he_eq : (d / 2 - 1 - n) / n * n + (d / 2 - 1 - n) % n = d / 2 - 1 - n := by
              rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
            by_cases huv : (d / 2 - 1 - n) / n < n ∧ (d / 2 - 1 - n) % n < n ∧
                (d / 2 - 1 - n) / n < (d / 2 - 1 - n) % n
            · by_cases hcond : (i.val = (d / 2 - 1 - n) / n ∨ i.val = (d / 2 - 1 - n) % n) ∧
                  adj ⟨_, huv.1⟩ ⟨_, huv.2.1⟩ = true
              · have hval : repPosIdx adj i d = some ⟨3 + i.val, by unfold repK; omega⟩ := by
                  dsimp only [repPosIdx]
                  simp only [Nat.mod_eq_of_lt hd, h0, h1, hodd, hidx_i, ↓reduceIte]
                  rw [dite_eq_left hrange, dite_eq_left huv, ite_eq_left hcond]
                rw [hval, Option.some.injEq, Fin.ext_iff]
                constructor
                · intro h
                  refine Or.inr (Or.inr (Or.inr (Or.inr
                    ⟨⟨_, huv.1⟩, ⟨_, huv.2.1⟩, huv.2.2, hcond.1, hcond.2, ?_, h.symm⟩)))
                  unfold edgeSlot; dsimp only; omega
                · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨_, _, -, -, -, -, h⟩)
                  · omega
                  · omega
                  · omega
                  · unfold vertexSlot at h; omega
                  · exact h.symm
              · have hval : repPosIdx adj i d = none := by
                  dsimp only [repPosIdx]
                  simp only [Nat.mod_eq_of_lt hd, h0, h1, hodd, hidx_i, ↓reduceIte]
                  rw [dite_eq_left hrange, dite_eq_left huv, ite_eq_right hcond]
                rw [hval]
                simp only [reduceCtorEq, false_iff]
                rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨u', v', -, hiuv', hadj', heq, -⟩)
                · omega
                · omega
                · omega
                · unfold vertexSlot at h; omega
                · unfold edgeSlot at heq
                  have hsum : u'.val * n + v'.val = (d / 2 - 1 - n) / n * n + (d / 2 - 1 - n) % n :=
                    by omega
                  have hu_eq : u'.val = (d / 2 - 1 - n) / n := by
                    have h1 := congrArg (· / n) hsum
                    rw [Nat.mul_comm u'.val, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt v'.isLt,
                      Nat.add_zero, Nat.mul_comm _ n, Nat.mul_add_div hn_pos,
                      Nat.div_eq_of_lt hv_lt, Nat.add_zero] at h1
                    exact h1
                  have hv_eq : v'.val = (d / 2 - 1 - n) % n := by
                    have h1 := congrArg (· % n) hsum
                    rw [Nat.mul_comm u'.val, Nat.mul_add_mod, Nat.mod_eq_of_lt v'.isLt,
                      Nat.mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt hv_lt] at h1
                    exact h1
                  have hu' : u' = ⟨_, huv.1⟩ := Fin.ext hu_eq
                  have hv' : v' = ⟨_, huv.2.1⟩ := Fin.ext hv_eq
                  subst hu'; subst hv'
                  exact hcond ⟨hiuv', hadj'⟩
            · have hval : repPosIdx adj i d = none := by
                dsimp only [repPosIdx]
                simp only [Nat.mod_eq_of_lt hd, h0, h1, hodd, hidx_i, ↓reduceIte]
                rw [dite_eq_left hrange, dite_eq_right huv]
              rw [hval]
              simp only [reduceCtorEq, false_iff]
              rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨u', v', huv', -, -, heq, -⟩)
              · omega
              · omega
              · omega
              · unfold vertexSlot at h; omega
              · unfold edgeSlot at heq
                have hsum : u'.val * n + v'.val = (d / 2 - 1 - n) / n * n + (d / 2 - 1 - n) % n :=
                  by omega
                have hu_eq : u'.val = (d / 2 - 1 - n) / n := by
                  have h1 := congrArg (· / n) hsum
                  rw [Nat.mul_comm u'.val, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt v'.isLt,
                    Nat.add_zero, Nat.mul_comm _ n, Nat.mul_add_div hn_pos,
                    Nat.div_eq_of_lt hv_lt, Nat.add_zero] at h1
                  exact h1
                have hv_eq : v'.val = (d / 2 - 1 - n) % n := by
                  have h1 := congrArg (· % n) hsum
                  rw [Nat.mul_comm u'.val, Nat.mul_add_mod, Nat.mod_eq_of_lt v'.isLt,
                    Nat.mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt hv_lt] at h1
                  exact h1
                exact huv ⟨hu_lt, hv_lt, by omega⟩
          · have hval : repPosIdx adj i d = none := by
              dsimp only [repPosIdx]
              simp only [Nat.mod_eq_of_lt hd, h0, h1, hodd, hidx_i, ↓reduceIte]
              rw [dite_eq_right hrange]
            rw [hval]
            simp only [reduceCtorEq, false_iff]
            rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨u', v', -, -, -, heq, -⟩)
            · omega
            · omega
            · omega
            · unfold vertexSlot at h; omega
            · unfold edgeSlot at heq
              have hu' := u'.isLt; have hv' := v'.isLt
              have hlt : n + u'.val * n + v'.val < n + n * n := by nlinarith
              omega

public theorem repPosIdx_mod {n : ℕ} (adj : Fin n → Fin n → Bool) (i : Fin n) (d : ℕ) :
    repPosIdx adj i (d % repM n) = repPosIdx adj i d := by
  simp only [repPosIdx, Nat.mod_mod]

public theorem repPosIdx_add_mul_m {n : ℕ} (adj : Fin n → Fin n → Bool) (i : Fin n) (k d : ℕ) :
    repPosIdx adj i (k * repM n + d) = repPosIdx adj i d := by
  simp only [repPosIdx, Nat.mul_add_mod_self_right]

public theorem repPosIdx_zero {n : ℕ} (adj : Fin n → Fin n → Bool) (i : Fin n) :
    repPosIdx adj i 0 = some ⟨0, repK_pos n⟩ := by
  simp [repPosIdx]

public theorem repPosIdx_one {n : ℕ} (adj : Fin n → Fin n → Bool) (i : Fin n) :
    repPosIdx adj i 1 = some ⟨1, by unfold repK; omega⟩ := by
  have hm : 1 < repM n := by unfold repM repK; nlinarith
  simp [repPosIdx, Nat.mod_eq_of_lt hm]

public theorem repPosIdx_odd_ge_three {n : ℕ} (adj : Fin n → Fin n → Bool) (i : Fin n) {d : ℕ}
    (hd1 : 3 ≤ d) (hdm : d < repM n) (hodd : d % 2 = 1) :
    repPosIdx adj i d = some ⟨2, by unfold repK; omega⟩ := by
  simp only [repPosIdx, Nat.mod_eq_of_lt hdm]
  have h0 : d ≠ 0 := by omega
  have h1 : d ≠ 1 := by omega
  simp [h0, h1, hodd]

public theorem repPosIdx_vertexSlot {n : ℕ} (adj : Fin n → Fin n → Bool) (i j : Fin n) :
    repPosIdx adj i (vertexSlot j.val) =
      if j = i then some ⟨3 + i.val, by unfold repK; omega⟩ else none := by
  have hlt : vertexSlot j.val < repM n := vertexSlot_lt_repM j.isLt
  unfold repPosIdx
  simp only [Nat.mod_eq_of_lt hlt]
  have h0 : vertexSlot j.val ≠ 0 := by unfold vertexSlot; omega
  have h1 : vertexSlot j.val ≠ 1 := by unfold vertexSlot; omega
  have hev : vertexSlot j.val % 2 ≠ 1 := by unfold vertexSlot; omega
  have hidx : vertexSlot j.val / 2 - 1 = j.val := by unfold vertexSlot; omega
  simp only [h0, h1, hev, hidx, ↓reduceIte]
  by_cases hji : j = i
  · subst hji; simp
  · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
    have hlt_n : ¬ (n ≤ j.val ∧ j.val < n + n * n) := by have := j.isLt; omega
    simp [hji, hne, hlt_n]

public theorem repPosIdx_edgeSlot {n : ℕ} (adj : Fin n → Fin n → Bool) (i u v : Fin n)
    (huv : u.val < v.val) :
    repPosIdx adj i (edgeSlot n u.val v.val) =
      if (i = u ∨ i = v) ∧ adj u v = true then
        some ⟨3 + i.val, by unfold repK; omega⟩
      else none := by
  have hlt : edgeSlot n u.val v.val < repM n := edgeSlot_lt_repM u.isLt v.isLt
  unfold repPosIdx
  simp only [Nat.mod_eq_of_lt hlt]
  have h0 : edgeSlot n u.val v.val ≠ 0 := by unfold edgeSlot; omega
  have h1 : edgeSlot n u.val v.val ≠ 1 := by unfold edgeSlot; omega
  have hev : edgeSlot n u.val v.val % 2 ≠ 1 := by unfold edgeSlot; omega
  have hidx : edgeSlot n u.val v.val / 2 - 1 = n + u.val * n + v.val := by unfold edgeSlot; omega
  have hne_i : n + u.val * n + v.val ≠ i.val := by have := i.isLt; omega
  have hn_pos : 0 < n := by have := u.isLt; omega
  have hrange : n ≤ n + u.val * n + v.val ∧ n + u.val * n + v.val < n + n * n := by
    have hu := u.isLt; have hv := v.isLt
    constructor
    · omega
    · nlinarith
  have he : n + u.val * n + v.val - n = u.val * n + v.val := by omega
  have hu_eq : (u.val * n + v.val) / n = u.val := by
    rw [Nat.mul_comm u.val n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
  have hv_eq : (u.val * n + v.val) % n = v.val := by
    rw [Nat.mul_comm u.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
  simp only [h0, h1, hev, hidx, hne_i, hrange, he, hu_eq, hv_eq, u.isLt, v.isLt, huv, and_self,
    Fin.eta, ↓reduceIte, ↓reduceDIte]
  have hiff : (i.val = u.val ∨ i.val = v.val) ↔ (i = u ∨ i = v) := by
    simp [Fin.ext_iff]
  simp only [hiff]

/-! ### Forward direction: any proper `r`-coloring yields an immersion of size `r·m + ∑ c_t` -/

/-- Forward construction: any proper `r`-coloring `χ : Fin n → Fin r` yields a concrete immersion
for `repairedLangs adj` on `r` dispatch `m`-cycles plus `K = n + 3` counting cycles (size
`r * repM n + ∑ t, repPeriod n t`). -/
public theorem repaired_immersion_of_coloring {n r : ℕ} {adj : Fin n → Fin n → Bool}
    (χ : Fin n → Fin r) (hχ : ∀ u v, adj u v = true → χ u ≠ χ v) :
    Nonempty (Immersion (repairedLangs adj)
      (Fin (r * repM n + ∑ t : Fin (repK n), repPeriod n t.val))) := by
  classical
  let periods : Fin (repK n) → ℕ := fun t => repPeriod n t.val
  have hper : ∀ t, 0 < periods t := fun t => repPeriod_pos n t.val
  let target : Fin r → Fin (repM n) → Option (Fin (repK n)) := fun col pos =>
    if pos.val = 0 then some ⟨0, repK_pos n⟩
    else if pos.val = 1 then some ⟨1, by unfold repK; omega⟩
    else if pos.val % 2 = 1 then some ⟨2, by unfold repK; omega⟩
    else
      let idx := pos.val / 2 - 1
      if hlt : idx < n then
        some ⟨3 + idx, by unfold repK; omega⟩
      else if hr : n ≤ idx ∧ idx < n + n * n then
        let e := idx - n
        let u := e / n
        let v := e % n
        if huv : u < n ∧ v < n ∧ u < v then
          if adj ⟨u, huv.1⟩ ⟨v, huv.2.1⟩ = true then
            if χ ⟨u, huv.1⟩ = col then some ⟨3 + u, by unfold repK; omega⟩
            else if χ ⟨v, huv.2.1⟩ = col then some ⟨3 + v, by unfold repK; omega⟩
            else none
          else none
        else none
      else none
  let G := dispatchCountingGraph (repM_pos n) periods hper target
  let acceptOf : Fin n → Set (Fin (repK n)) := fun i =>
    { ⟨0, repK_pos n⟩, ⟨1, by unfold repK; omega⟩, ⟨2, by unfold repK; omega⟩,
      ⟨3 + i.val, by unfold repK; omega⟩ }
  have htarget_iff' : ∀ (i : Fin n) (d : ℕ) (hd : d < repM n) (t : Fin (repK n)),
      (target (χ i) ⟨d, hd⟩ = some t ∧ t ∈ acceptOf i) ↔
      repPosIdx adj i d = some t := by
    intro i d hd t
    dsimp only [target, repPosIdx]
    simp only [Nat.mod_eq_of_lt hd]
    by_cases h0 : d = 0
    · simp only [h0, ↓reduceIte, Option.some.injEq]
      exact ⟨fun h => h.1, fun h => ⟨h, by simp [acceptOf, ← h]⟩⟩
    · simp only [h0, ↓reduceIte]
      by_cases h1 : d = 1
      · simp only [h1, ↓reduceIte, Option.some.injEq]
        exact ⟨fun h => h.1, fun h => ⟨h, by simp [acceptOf, ← h]⟩⟩
      · simp only [h1, ↓reduceIte]
        by_cases hodd : d % 2 = 1
        · simp only [hodd, ↓reduceIte, Option.some.injEq]
          exact ⟨fun h => h.1, fun h => ⟨h, by simp [acceptOf, ← h]⟩⟩
        · simp only [hodd, ↓reduceIte]
          by_cases hidx_n : d / 2 - 1 < n
          · have hnot_r : ¬ (n ≤ d / 2 - 1 ∧ d / 2 - 1 < n + n * n) := by omega
            rw [dite_eq_left hidx_n, dite_eq_right hnot_r]
            by_cases heq_i : d / 2 - 1 = i.val
            · simp only [heq_i, ↓reduceIte, Option.some.injEq]
              exact ⟨fun h => h.1, fun h => ⟨h, by simp [acceptOf, ← h]⟩⟩
            · simp only [heq_i, ↓reduceIte, reduceCtorEq, iff_false, not_and]
              intro ht hacc
              have hteq : t = ⟨3 + (d / 2 - 1), by unfold repK; omega⟩ := Option.some.inj ht.symm
              subst hteq
              simp only [acceptOf, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff] at hacc
              omega
          · have hne_i : d / 2 - 1 ≠ i.val := by have := i.isLt; omega
            rw [dite_eq_right hidx_n, ite_eq_right hne_i]
            by_cases hrange : n ≤ d / 2 - 1 ∧ d / 2 - 1 < n + n * n
            · rw [dite_eq_left hrange, dite_eq_left hrange]
              by_cases huv : (d / 2 - 1 - n) / n < n ∧ (d / 2 - 1 - n) % n < n ∧
                  (d / 2 - 1 - n) / n < (d / 2 - 1 - n) % n
              · rw [dite_eq_left huv, dite_eq_left huv]
                by_cases hadj : adj ⟨(d / 2 - 1 - n) / n, huv.1⟩
                    ⟨(d / 2 - 1 - n) % n, huv.2.1⟩ = true
                · simp only [hadj, and_true, ↓reduceIte]
                  have hcol_ne : χ ⟨(d / 2 - 1 - n) / n, huv.1⟩ ≠
                      χ ⟨(d / 2 - 1 - n) % n, huv.2.1⟩ := hχ _ _ hadj
                  by_cases hiu : i.val = (d / 2 - 1 - n) / n
                  · have hi_eq : i = ⟨(d / 2 - 1 - n) / n, huv.1⟩ := Fin.ext hiu
                    have hcu : χ ⟨(d / 2 - 1 - n) / n, huv.1⟩ = χ i := congrArg χ hi_eq.symm
                    simp only [hcu, hiu, true_or, ↓reduceIte, Option.some.injEq]
                    exact ⟨fun h => h.1, fun h => ⟨h, by simp [acceptOf, ← h, hiu]⟩⟩
                  · by_cases hiv : i.val = (d / 2 - 1 - n) % n
                    · have hi_eq : i = ⟨(d / 2 - 1 - n) % n, huv.2.1⟩ := Fin.ext hiv
                      have hcv : χ ⟨(d / 2 - 1 - n) % n, huv.2.1⟩ = χ i := congrArg χ hi_eq.symm
                      have hcu_ne : χ ⟨(d / 2 - 1 - n) / n, huv.1⟩ ≠ χ i := hcv ▸ hcol_ne
                      simp only [hcu_ne, hcv, hiv, or_true, ↓reduceIte, Option.some.injEq]
                      exact ⟨fun h => h.1, fun h => ⟨h, by simp [acceptOf, ← h, hiv]⟩⟩
                    · simp only [hiu, hiv, or_self, ↓reduceIte, reduceCtorEq, iff_false, not_and]
                      split_ifs with hcu hcv
                      · intro ht hacc
                        have hteq : t = ⟨3 + (d / 2 - 1 - n) / n, by unfold repK; omega⟩ :=
                          Option.some.inj ht.symm
                        subst hteq
                        simp only [acceptOf, Set.mem_insert_iff, Set.mem_singleton_iff,
                          Fin.mk.injEq] at hacc
                        generalize (d / 2 - 1 - n) / n = u at hiu hacc
                        omega
                      · intro ht hacc
                        have hteq : t = ⟨3 + (d / 2 - 1 - n) % n, by unfold repK; omega⟩ :=
                          Option.some.inj ht.symm
                        subst hteq
                        simp only [acceptOf, Set.mem_insert_iff, Set.mem_singleton_iff,
                          Fin.mk.injEq] at hacc
                        generalize (d / 2 - 1 - n) % n = v at hiv hacc
                        omega
                      · intro ht; cases ht
                · simp [hadj]
              · rw [dite_eq_right huv, dite_eq_right huv]
                simp
            · rw [dite_eq_right hrange, dite_eq_right hrange]
              simp
  have htarget_iff : ∀ (i : Fin n) (a : ℕ) (t : Fin (repK n)),
      (target (χ i) ⟨a % repM n, Nat.mod_lt a (repM_pos n)⟩ = some t ∧ t ∈ acceptOf i) ↔
      repPosIdx adj i a = some t := fun i a t => by
    rw [← repPosIdx_mod]
    exact htarget_iff' i (a % repM n) (Nat.mod_lt a (repM_pos n)) t
  have hI : Immersion (repairedLangs adj) (DispatchCountingState r (repM n) (repK n) periods) := {
    graph := G
    sub := fun i =>
      ⟨Sum.inl (χ i, ⟨0, repM_pos n⟩),
       { q | ∃ t ∈ acceptOf i, q = Sum.inr ⟨t, ⟨0, hper t⟩⟩ }⟩
    accepts := fun i => by
      rw [dispatchCountingGraph_subDFA_language]
      ext w
      change (∃ a b t, target (χ i) ⟨a % repM n, Nat.mod_lt a (repM_pos n)⟩ = some t ∧
          t ∈ acceptOf i ∧ periods t ∣ b ∧
          w = List.replicate a false ++ true :: List.replicate b false) ↔
        ∃ a b t, repPosIdx adj i a = some t ∧ repPeriod n t.val ∣ b ∧
          w = List.replicate a false ++ true :: List.replicate b false
      constructor
      · rintro ⟨a, b, t, htar, hacc, hdvd, rfl⟩
        exact ⟨a, b, t, (htarget_iff i a t).1 ⟨htar, hacc⟩, hdvd, rfl⟩
      · rintro ⟨a, b, t, hpos, hdvd, rfl⟩
        obtain ⟨htar, hacc⟩ := (htarget_iff i a t).2 hpos
        exact ⟨a, b, t, htar, hacc, hdvd, rfl⟩
  }
  have hcard : Fintype.card (DispatchCountingState r (repM n) (repK n) periods) =
      r * repM n + ∑ t : Fin (repK n), repPeriod n t.val :=
    card_dispatchCountingState r (repM n) (repK n) periods
  exact ⟨hI.reindex ((Fintype.equivFin _).trans (finCongr hcard))⟩

/-! ### Structural lemmas for immersions of `repairedLangs` (`lem:cycles`, `lem:disjoint-cycles`) -/

private lemma rep_replicate_inj {a₁ a₂ : ℕ} {w₁ w₂ : List Bool}
    (h : List.replicate a₁ false ++ true :: w₁ = List.replicate a₂ false ++ true :: w₂) :
    a₁ = a₂ ∧ w₁ = w₂ := by
  induction a₁ generalizing a₂ with
  | zero =>
    cases a₂ with
    | zero => simpa using h
    | succ a₂ => simp [List.replicate_succ] at h
  | succ a₁ ih =>
    cases a₂ with
    | zero => simp [List.replicate_succ] at h
    | succ a₂ =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨ha, hw⟩ := ih h
      exact ⟨congrArg Nat.succ ha, hw⟩

private lemma repaired_isPeriodVertex {n : ℕ} {adj : Fin n → Fin n → Bool} {Q : Type*}
    (I : Immersion (repairedLangs adj) Q) (i : Fin n) {a : ℕ} {t : Fin (repK n)} {s : Q}
    (hs : zeroPow I.graph (I.sub i).init a = some s)
    (ht : repPosIdx adj i a = some t) :
    IsPeriodVertex I.graph (repPeriod n t.val) s := by
  have hmem0 : List.replicate a false ++ [true] ∈ (I.sub i).language := by
    rw [I.accepts i]
    exact ⟨a, 0, t, ht, dvd_zero _, rfl⟩
  rcases hmem0 with ⟨q, hq, _⟩
  rw [TransitionGraph.evalFrom_append] at hq
  have hs' : I.graph.evalFrom (I.sub i).init (List.replicate a false) = some s := hs
  rw [hs', Option.bind_some] at hq
  simp only [TransitionGraph.evalFrom_cons, TransitionGraph.evalFrom_nil] at hq
  cases hst : I.graph.step s true with
  | none => simp [hst] at hq
  | some q' =>
    simp only [hst, Option.bind_some, Option.some.injEq] at hq
    subst hq
    refine ⟨q', (I.sub i).accept, hst, ?_⟩
    ext w
    change (∃ r, I.graph.evalFrom q' w = some r ∧ r ∈ (I.sub i).accept) ↔
      ∃ k, w = List.replicate (k * repPeriod n t.val) false
    have hiff : (∃ r, I.graph.evalFrom q' w = some r ∧ r ∈ (I.sub i).accept) ↔
        List.replicate a false ++ true :: w ∈ repairedLangs adj i := by
      rw [← I.accepts i, SubDFA.mem_language_iff, TransitionGraph.evalFrom_append, hs',
        Option.bind_some, TransitionGraph.evalFrom_cons, hst]
      rfl
    rw [hiff]
    constructor
    · rintro ⟨a', b, t', ht', htb, heq⟩
      obtain ⟨rfl, hw⟩ := rep_replicate_inj heq
      have hteq : t' = t := Option.some.inj (ht'.symm.trans ht)
      subst hteq
      rcases htb with ⟨k, rfl⟩
      exact ⟨k, by rw [hw, Nat.mul_comm]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨a, k * repPeriod n t.val, t, ht, dvd_mul_left _ k, rfl⟩

private lemma repaired_exists_special {n : ℕ} {adj : Fin n → Fin n → Bool} {Q : Type*} [Finite Q]
    (I : Immersion (repairedLangs adj) Q) (i : Fin n) :
    ∃ r s c, zeroPow I.graph (I.sub i).init (r * repM n) = some s ∧
      IsSimpleZeroCycle I.graph s c := by
  classical
  have hinf : ∀ t : ℕ, (zeroPow I.graph (I.sub i).init t).isSome := by
    intro t
    have hmem : List.replicate (t * repM n) false ++ [true] ∈ (I.sub i).language := by
      rw [I.accepts i]
      refine ⟨t * repM n, 0, ⟨0, repK_pos n⟩, ?_, dvd_zero _, rfl⟩
      rw [show t * repM n = t * repM n + 0 by omega, repPosIdx_add_mul_m, repPosIdx_zero]
    rcases hmem with ⟨q, hq, -⟩
    rw [TransitionGraph.evalFrom_append] at hq
    cases hz : I.graph.evalFrom (I.sub i).init (List.replicate (t * repM n) false) with
    | none => simp [hz] at hq
    | some u =>
      have hle : t ≤ t * repM n := Nat.le_mul_of_pos_right t (repM_pos n)
      have hsplit : t + (t * repM n - t) = t * repM n := by omega
      have hzp : zeroPow I.graph (I.sub i).init (t + (t * repM n - t)) = some u := by
        simpa [zeroPow_eq_evalFrom, hsplit] using hz
      rw [zeroPow_add] at hzp
      cases h : zeroPow I.graph (I.sub i).init t with
      | none => simp [h] at hzp
      | some _ => rfl
  obtain ⟨r, u, c, hr, hcyc⟩ := exists_simpleZeroCycle_of_forall_zeroPow hinf
  have hle : r ≤ r * repM n := Nat.le_mul_of_pos_right r (repM_pos n)
  have hsum : r + (r * repM n - r) = r * repM n := by omega
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (hinf (r * repM n))
  have hreach_us : ZeroReach I.graph u s :=
    ⟨r * repM n - r, by rw [← zeroPow_add_of_eq hr, hsum, hs]⟩
  have hmem_s : s ∈ zeroCycleFinset I.graph u c :=
    hcyc.toIsZeroCycle.mem_zeroCycleFinset_of_zeroReach hreach_us
  exact ⟨r, s, c, hs, (hcyc.of_mem hmem_s).1⟩

private lemma repaired_m_dvd_cycle {n k : ℕ} (hk : k ≤ repBound n)
    {adj : Fin n → Fin n → Bool} (I : Immersion (repairedLangs adj) (Fin k))
    (i : Fin n) {r c : ℕ} {s : Fin k}
    (hs : zeroPow I.graph (I.sub i).init (r * repM n) = some s)
    (hcyc : IsSimpleZeroCycle I.graph s c) :
    repM n ∣ c := by
  have h12 : Fintype.card (Fin k) < Nat.lcm (repPeriod n 0) (repPeriod n 1) := by
    simpa using lt_of_le_of_lt hk (repBound_lt_lcm_period n (by unfold repK; omega)
      (by unfold repK; omega) (by decide))
  have h13 : Fintype.card (Fin k) < Nat.lcm (repPeriod n 0) (repPeriod n 2) := by
    simpa using lt_of_le_of_lt hk (repBound_lt_lcm_period n (by unfold repK; omega)
      (by unfold repK; omega) (by decide))
  have h23 : Fintype.card (Fin k) < Nat.lcm (repPeriod n 1) (repPeriod n 2) := by
    simpa using lt_of_le_of_lt hk (repBound_lt_lcm_period n (by unfold repK; omega)
      (by unfold repK; omega) (by decide))
  have hsp : ∀ d, zeroPow I.graph (I.sub i).init (r * repM n + d) = zeroPow I.graph s d :=
    fun d => zeroPow_add_of_eq hs d
  have hmod0 : c % repM n = 0 := by
    by_contra hne
    set δ := c % repM n
    have hδ_pos : 0 < δ := Nat.pos_of_ne_zero hne
    have hδ_lt : δ < repM n := Nat.mod_lt c (repM_pos n)
    have hdiv : c = (c / repM n) * repM n + δ := by
      rw [Nat.mul_comm]
      exact (Nat.div_add_mod c (repM n)).symm
    have hstep_δ : zeroPow I.graph (I.sub i).init ((r + c / repM n) * repM n + δ) = some s := by
      have h1 : (r + c / repM n) * repM n + δ = r * repM n + c := by
        rw [Nat.add_mul, Nat.add_assoc, ← hdiv]
      rw [h1, hsp c, hcyc.2.1]
    have hs_p1 : IsPeriodVertex I.graph (repPeriod n 0) s :=
      repaired_isPeriodVertex I i (a := r * repM n + 0) (t := ⟨0, repK_pos n⟩)
        (by rw [hsp 0]; rfl) (by rw [repPosIdx_add_mul_m, repPosIdx_zero])
    by_cases hδ1 : δ = 1
    · have hs_p2 : IsPeriodVertex I.graph (repPeriod n 1) s :=
        repaired_isPeriodVertex I i (t := ⟨1, by unfold repK; omega⟩) hstep_δ
          (by rw [repPosIdx_add_mul_m, hδ1, repPosIdx_one])
      exact isPeriodVertex_not_both (repPeriod_pos n 0) (repPeriod_pos n 1) h12 hs_p1 hs_p2
    · by_cases hodd : δ % 2 = 1
      · have hs_p3 : IsPeriodVertex I.graph (repPeriod n 2) s :=
          repaired_isPeriodVertex I i (t := ⟨2, by unfold repK; omega⟩) hstep_δ
            (by rw [repPosIdx_add_mul_m, repPosIdx_odd_ge_three adj i (by omega) hδ_lt hodd])
        exact isPeriodVertex_not_both (repPeriod_pos n 0) (repPeriod_pos n 2) h13 hs_p1 hs_p3
      · have hm_even := repM_even n
        have hδ1_lt : δ + 1 < repM n := by omega
        have hδ1_odd : (δ + 1) % 2 = 1 := by omega
        obtain ⟨s1, hs1⟩ := Option.isSome_iff_exists.1 (hcyc.toIsZeroCycle.zeroPow_isSome 1)
        have hs1_p2 : IsPeriodVertex I.graph (repPeriod n 1) s1 :=
          repaired_isPeriodVertex I i (a := r * repM n + 1) (t := ⟨1, by unfold repK; omega⟩)
            (by rw [hsp 1, hs1]) (by rw [repPosIdx_add_mul_m, repPosIdx_one])
        have hs1_eq : zeroPow I.graph (I.sub i).init ((r + c / repM n) * repM n + (δ + 1)) =
            some s1 := by
          rw [← Nat.add_assoc, zeroPow_add_of_eq hstep_δ, hs1]
        have hs1_p3 : IsPeriodVertex I.graph (repPeriod n 2) s1 :=
          repaired_isPeriodVertex I i (t := ⟨2, by unfold repK; omega⟩) hs1_eq
            (by rw [repPosIdx_add_mul_m, repPosIdx_odd_ge_three adj i (by omega) hδ1_lt hδ1_odd])
        exact isPeriodVertex_not_both (repPeriod_pos n 1) (repPeriod_pos n 2) h23 hs1_p2 hs1_p3
  exact Nat.dvd_of_mod_eq_zero hmod0

private lemma repaired_special_blocks_disjoint {n k : ℕ} (hk : k ≤ repBound n)
    {adj : Fin n → Fin n → Bool} (I : Immersion (repairedLangs adj) (Fin k))
    {i₁ i₂ : Fin n} {r₁ r₂ c₁ c₂ : ℕ} {s₁ s₂ : Fin k}
    (hs₁ : zeroPow I.graph (I.sub i₁).init (r₁ * repM n) = some s₁)
    (hs₂ : zeroPow I.graph (I.sub i₂).init (r₂ * repM n) = some s₂)
    (hc₁ : IsSimpleZeroCycle I.graph s₁ c₁) (hc₂ : IsSimpleZeroCycle I.graph s₂ c₂)
    {d₁ d₂ : ℕ} (hd₁ : d₁ < repM n) (hd₂ : d₂ < repM n)
    (heq : zeroPow I.graph s₁ d₁ = zeroPow I.graph s₂ d₂) :
    s₁ = s₂ ∧ d₁ = d₂ := by
  have hm_even := repM_even n
  have hmc₁ : repM n ∣ c₁ := repaired_m_dvd_cycle hk I i₁ hs₁ hc₁
  have hmc₂ : repM n ∣ c₂ := repaired_m_dvd_cycle hk I i₂ hs₂ hc₂
  have h12 : Fintype.card (Fin k) < Nat.lcm (repPeriod n 0) (repPeriod n 1) := by
    simpa using lt_of_le_of_lt hk (repBound_lt_lcm_period n (by unfold repK; omega)
      (by unfold repK; omega) (by decide))
  have h13 : Fintype.card (Fin k) < Nat.lcm (repPeriod n 0) (repPeriod n 2) := by
    simpa using lt_of_le_of_lt hk (repBound_lt_lcm_period n (by unfold repK; omega)
      (by unfold repK; omega) (by decide))
  have h23 : Fintype.card (Fin k) < Nat.lcm (repPeriod n 1) (repPeriod n 2) := by
    simpa using lt_of_le_of_lt hk (repBound_lt_lcm_period n (by unfold repK; omega)
      (by unfold repK; omega) (by decide))
  obtain ⟨v, hv₁⟩ := Option.isSome_iff_exists.1 (hc₁.toIsZeroCycle.zeroPow_isSome d₁)
  have hv₂ : zeroPow I.graph s₂ d₂ = some v := heq.symm.trans hv₁
  have hmem₁ : v ∈ zeroCycleFinset I.graph s₁ c₁ :=
    hc₁.toIsZeroCycle.mem_zeroCycleFinset_of_zeroReach ⟨d₁, hv₁⟩
  have hmem₂ : v ∈ zeroCycleFinset I.graph s₂ c₂ :=
    hc₂.toIsZeroCycle.mem_zeroCycleFinset_of_zeroReach ⟨d₂, hv₂⟩
  obtain ⟨hceq, _⟩ := hc₁.eq_of_inter hc₂ hmem₁ hmem₂
  subst hceq
  have hback : ∀ {a b : ℕ} {ia ib : Fin n} {ra rb : ℕ} {sa sb : Fin k},
      zeroPow I.graph (I.sub ia).init (ra * repM n) = some sa →
      zeroPow I.graph (I.sub ib).init (rb * repM n) = some sb →
      IsSimpleZeroCycle I.graph sa c₁ → IsSimpleZeroCycle I.graph sb c₁ →
      a < repM n → b < repM n → a ≤ b →
      zeroPow I.graph sa a = zeroPow I.graph sb b → a = b := by
    intro a b ia ib ra rb sa sb hsa hsb hca hcb ha hb hab hEq
    by_contra hne
    set δ := b - a
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < repM n := by omega
    have ha_le : a ≤ c₁ := le_trans (le_of_lt ha) (Nat.le_of_dvd hca.1 hmc₁)
    have hsb_δ : zeroPow I.graph sb δ = some sa := by
      have h1 : zeroPow I.graph sa (a + (c₁ - a)) = some sa := by
        rw [show a + (c₁ - a) = c₁ by omega, hca.2.1]
      rw [zeroPow_add, hEq, ← zeroPow_add] at h1
      have hsum : b + (c₁ - a) = 1 * c₁ + δ := by omega
      rw [hsum, hcb.toIsZeroCycle.zeroPow_add_mul δ 1] at h1
      exact h1
    have hsb_δ' : zeroPow I.graph (I.sub ib).init (rb * repM n + δ) = some sa := by
      rw [zeroPow_add_of_eq hsb, hsb_δ]
    have hsa_p1 : IsPeriodVertex I.graph (repPeriod n 0) sa :=
      repaired_isPeriodVertex I ia (t := ⟨0, repK_pos n⟩) hsa
        (by rw [show ra * repM n = ra * repM n + 0 by omega, repPosIdx_add_mul_m, repPosIdx_zero])
    by_cases hδ1 : δ = 1
    · have hsa_p2 : IsPeriodVertex I.graph (repPeriod n 1) sa :=
        repaired_isPeriodVertex I ib (t := ⟨1, by unfold repK; omega⟩) hsb_δ'
          (by rw [repPosIdx_add_mul_m, hδ1, repPosIdx_one])
      exact isPeriodVertex_not_both (repPeriod_pos n 0) (repPeriod_pos n 1) h12 hsa_p1 hsa_p2
    · by_cases hodd : δ % 2 = 1
      · have hsa_p3 : IsPeriodVertex I.graph (repPeriod n 2) sa :=
          repaired_isPeriodVertex I ib (t := ⟨2, by unfold repK; omega⟩) hsb_δ'
            (by rw [repPosIdx_add_mul_m, repPosIdx_odd_ge_three adj ib (by omega) hδ_lt hodd])
        exact isPeriodVertex_not_both (repPeriod_pos n 0) (repPeriod_pos n 2) h13 hsa_p1 hsa_p3
      · have hδ1_lt : δ + 1 < repM n := by omega
        have hδ1_odd : (δ + 1) % 2 = 1 := by omega
        obtain ⟨u1, hu1⟩ := Option.isSome_iff_exists.1 (hca.toIsZeroCycle.zeroPow_isSome 1)
        have hu1_p2 : IsPeriodVertex I.graph (repPeriod n 1) u1 :=
          repaired_isPeriodVertex I ia (a := ra * repM n + 1) (t := ⟨1, by unfold repK; omega⟩)
            (by rw [zeroPow_add_of_eq hsa, hu1]) (by rw [repPosIdx_add_mul_m, repPosIdx_one])
        have hu1_p3 : IsPeriodVertex I.graph (repPeriod n 2) u1 :=
          repaired_isPeriodVertex I ib (a := rb * repM n + (δ + 1))
            (t := ⟨2, by unfold repK; omega⟩)
            (by rw [← Nat.add_assoc, zeroPow_add_of_eq hsb_δ', hu1])
            (by rw [repPosIdx_add_mul_m, repPosIdx_odd_ge_three adj ib (by omega) hδ1_lt hδ1_odd])
        exact isPeriodVertex_not_both (repPeriod_pos n 1) (repPeriod_pos n 2) h23 hu1_p2 hu1_p3
  have hd_eq : d₁ = d₂ := by
    rcases le_total d₁ d₂ with hle | hle
    · exact hback hs₁ hs₂ hc₁ hc₂ hd₁ hd₂ hle heq
    · exact (hback hs₂ hs₁ hc₂ hc₁ hd₂ hd₁ hle heq.symm).symm
  subst hd_eq
  refine ⟨?_, rfl⟩
  have hd1_le : d₁ ≤ c₁ := le_trans (le_of_lt hd₁) (Nat.le_of_dvd hc₁.1 hmc₁)
  have h1 : zeroPow I.graph s₁ (d₁ + (c₁ - d₁)) = some s₁ := by
    rw [show d₁ + (c₁ - d₁) = c₁ by omega, hc₁.2.1]
  have h2 : zeroPow I.graph s₂ (d₁ + (c₁ - d₁)) = some s₂ := by
    rw [show d₁ + (c₁ - d₁) = c₁ by omega, hc₂.2.1]
  rw [zeroPow_add, heq, ← zeroPow_add] at h1
  exact Option.some.inj (h1.symm.trans h2)

/-- Converse core: any immersion `I` of `repairedLangs adj` of size `k ≤ repBound n` (`0 < n`,
symmetric irreflexive `adj`) extracts a proper coloring `χ : Fin n → Fin r` with `r ≤ 3` such that
`r * repM n + ∑ t, repPeriod n t ≤ k`. -/
private theorem repaired_coloring_and_size_bound {n k : ℕ} (hn : 0 < n) (hk : k ≤ repBound n)
    {adj : Fin n → Fin n → Bool} (hsymm : ∀ u v, adj u v = adj v u)
    (hirrefl : ∀ u, adj u u = false)
    (I : Immersion (repairedLangs adj) (Fin k)) :
    ∃ (r : ℕ) (χ : Fin n → Fin r),
      r ≤ 3 ∧ (∀ u v, adj u v = true → χ u ≠ χ v) ∧
      r * repM n + ∑ t : Fin (repK n), repPeriod n t.val ≤ k ∧
      (∃ (dispSpec : Fin r → Fin k) (dispLen : Fin r → ℕ)
         (cntSpec : Fin (repK n) → Fin k) (cntLen : Fin (repK n) → ℕ),
        (∀ a, IsSimpleZeroCycle I.graph (dispSpec a) (dispLen a) ∧
          IsPeriodVertex I.graph (repPeriod n 0) (dispSpec a) ∧ repM n ∣ dispLen a) ∧
        (∀ t, IsSimpleZeroCycle I.graph (cntSpec t) (cntLen t) ∧
          repPeriod n t.val ∣ cntLen t) ∧
        (∀ a b, a ≠ b → Disjoint (zeroCycleFinset I.graph (dispSpec a) (dispLen a))
          (zeroCycleFinset I.graph (dispSpec b) (dispLen b)) ∨
          (zeroCycleFinset I.graph (dispSpec a) (dispLen a) =
            zeroCycleFinset I.graph (dispSpec b) (dispLen b) ∧ dispSpec a ≠ dispSpec b)) ∧
        (∀ a t, Disjoint (zeroCycleFinset I.graph (dispSpec a) (dispLen a))
          (zeroCycleFinset I.graph (cntSpec t) (cntLen t))) ∧
        (∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (zeroCycleFinset I.graph (cntSpec t₁) (cntLen t₁))
          (zeroCycleFinset I.graph (cntSpec t₂) (cntLen t₂))) ∧
        (∀ i : Fin n, ∃ ri, zeroPow I.graph (I.sub i).init (ri * repM n) =
          some (dispSpec (χ i)))) := by
  classical
  have hspec : ∀ i : Fin n, ∃ r s c,
      zeroPow I.graph (I.sub i).init (r * repM n) = some s ∧ IsSimpleZeroCycle I.graph s c :=
    fun i => repaired_exists_special I i
  choose r_i s_i c_i hs_i hcyc_i using hspec
  have hmc : ∀ i : Fin n, repM n ∣ c_i i := fun i =>
    repaired_m_dvd_cycle hk I i (hs_i i) (hcyc_i i)
  -- For each `t : Fin (repK n)`, extract a simple `0`-cycle of length divisible by `repPeriod n t`.
  have hcnt_exists : ∀ t : Fin (repK n), ∃ u c,
      IsSimpleZeroCycle I.graph u c ∧ repPeriod n t.val ∣ c := by
    intro t
    by_cases ht0 : t.val = 0
    · rw [ht0]
      have hpv := repaired_isPeriodVertex I ⟨0, hn⟩ (t := ⟨0, repK_pos n⟩) (hs_i ⟨0, hn⟩)
        (by rw [show r_i ⟨0, hn⟩ * repM n = r_i ⟨0, hn⟩ * repM n + 0 by omega,
          repPosIdx_add_mul_m, repPosIdx_zero])
      rcases hpv with ⟨_, _, _, hlang⟩
      obtain ⟨_, u, c, _, hcyc, hdvd⟩ := rem_unary_general (repPeriod_pos n 0) hlang
      exact ⟨u, c, hcyc, hdvd⟩
    · by_cases ht1 : t.val = 1
      · rw [ht1]
        obtain ⟨v, hv⟩ :=
          Option.isSome_iff_exists.1 ((hcyc_i ⟨0, hn⟩).toIsZeroCycle.zeroPow_isSome 1)
        have hpv := repaired_isPeriodVertex I ⟨0, hn⟩ (a := r_i ⟨0, hn⟩ * repM n + 1)
          (t := ⟨1, by unfold repK; omega⟩)
          (by rw [zeroPow_add_of_eq (hs_i ⟨0, hn⟩), hv])
          (by rw [repPosIdx_add_mul_m, repPosIdx_one])
        rcases hpv with ⟨_, _, _, hlang⟩
        obtain ⟨_, u, c, _, hcyc, hdvd⟩ := rem_unary_general (repPeriod_pos n 1) hlang
        exact ⟨u, c, hcyc, hdvd⟩
      · by_cases ht2 : t.val = 2
        · rw [ht2]
          obtain ⟨v, hv⟩ :=
            Option.isSome_iff_exists.1 ((hcyc_i ⟨0, hn⟩).toIsZeroCycle.zeroPow_isSome 3)
          have h3m : 3 < repM n := by unfold repM repK; nlinarith
          have hpv := repaired_isPeriodVertex I ⟨0, hn⟩ (a := r_i ⟨0, hn⟩ * repM n + 3)
            (t := ⟨2, by unfold repK; omega⟩)
            (by rw [zeroPow_add_of_eq (hs_i ⟨0, hn⟩), hv])
            (by rw [repPosIdx_add_mul_m, repPosIdx_odd_ge_three adj ⟨0, hn⟩ (by omega) h3m rfl])
          rcases hpv with ⟨_, _, _, hlang⟩
          obtain ⟨_, u, c, _, hcyc, hdvd⟩ := rem_unary_general (repPeriod_pos n 2) hlang
          exact ⟨u, c, hcyc, hdvd⟩
        · have hi_lt : t.val - 3 < n := by have := t.isLt; unfold repK at this; omega
          let idx : Fin n := ⟨t.val - 3, hi_lt⟩
          have ht_val : t.val = 3 + idx.val := by dsimp [idx]; omega
          rw [ht_val]
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1
            ((hcyc_i idx).toIsZeroCycle.zeroPow_isSome (vertexSlot idx.val))
          have hpv := repaired_isPeriodVertex I idx
            (a := r_i idx * repM n + vertexSlot idx.val)
            (t := ⟨3 + idx.val, by unfold repK; omega⟩)
            (by rw [zeroPow_add_of_eq (hs_i idx), hv])
            (by rw [repPosIdx_add_mul_m, repPosIdx_vertexSlot]; simp)
          rcases hpv with ⟨_, _, _, hlang⟩
          obtain ⟨_, u, c, _, hcyc, hdvd⟩ :=
            rem_unary_general (repPeriod_pos n (3 + idx.val)) hlang
          exact ⟨u, c, hcyc, hdvd⟩
  choose cntSpec cntLen hcnt_cyc hcnt_dvd using hcnt_exists
  -- Pairwise disjointness among counting cycles and between counting cycles and dispatch cycles.
  have hcnt_disj : ∀ t₁ t₂ : Fin (repK n), t₁ ≠ t₂ →
      Disjoint (zeroCycleFinset I.graph (cntSpec t₁) (cntLen t₁))
        (zeroCycleFinset I.graph (cntSpec t₂) (cntLen t₂)) := by
    intro t₁ t₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨hceq, _⟩ := (hcnt_cyc t₁).eq_of_inter (hcnt_cyc t₂) hv₁ hv₂
    have hd : Nat.lcm (repPeriod n t₁.val) (repPeriod n t₂.val) ∣ cntLen t₁ :=
      Nat.lcm_dvd (hcnt_dvd t₁) (hceq ▸ hcnt_dvd t₂)
    have hle1 := Nat.le_of_dvd (hcnt_cyc t₁).1 hd
    have hle2 : cntLen t₁ ≤ k := by simpa using (hcnt_cyc t₁).le_card
    have hlcm := repBound_lt_lcm_period n t₁.isLt t₂.isLt (Fin.val_ne_of_ne hne)
    omega
  have hdisp_cnt_disj : ∀ (i : Fin n) (t : Fin (repK n)),
      Disjoint (zeroCycleFinset I.graph (s_i i) (c_i i))
        (zeroCycleFinset I.graph (cntSpec t) (cntLen t)) := by
    intro i t
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨hceq, _⟩ := (hcyc_i i).eq_of_inter (hcnt_cyc t) hv₁ hv₂
    have hd : Nat.lcm (repM n) (repPeriod n t.val) ∣ c_i i :=
      Nat.lcm_dvd (hmc i) (hceq ▸ hcnt_dvd t)
    have hle1 := Nat.le_of_dvd (hcyc_i i).1 hd
    have hle2 : c_i i ≤ k := by simpa using (hcyc_i i).le_card
    have hlcm := repBound_lt_lcm_m n t.isLt
    omega
  -- Collect distinct special vertices `S_spec` and their disjoint `m`-blocks.
  let S_spec : Finset (Fin k) := Finset.univ.image s_i
  let r := S_spec.card
  let eSpec : Fin r ≃ S_spec := S_spec.equivFin.symm
  let dispSpec : Fin r → Fin k := fun a => (eSpec a).val
  have hrep_a : ∀ a : Fin r, ∃ i : Fin n, s_i i = dispSpec a := by
    intro a
    have hmem : dispSpec a ∈ S_spec := (eSpec a).property
    simpa [S_spec] using hmem
  choose repIdx hrepIdx using hrep_a
  let dispLen : Fin r → ℕ := fun a => c_i (repIdx a)
  let blockA : Fin r → Finset (Fin k) := fun a =>
    (Finset.range (repM n)).image fun d =>
      (zeroPow I.graph (dispSpec a) d).get
        ((hrepIdx a ▸ hcyc_i (repIdx a)).toIsZeroCycle.zeroPow_isSome d)
  have hblockA_card : ∀ a : Fin r, (blockA a).card = repM n := by
    intro a
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range (repM n)
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [Finset.mem_coe, Finset.mem_range] at hd₁ hd₂
      dsimp only at heq
      have hzp : zeroPow I.graph (dispSpec a) d₁ = zeroPow I.graph (dispSpec a) d₂ := by
        have h1 := Option.some_get ((hrepIdx a ▸ hcyc_i (repIdx a)).toIsZeroCycle.zeroPow_isSome d₁)
        have h2 := Option.some_get ((hrepIdx a ▸ hcyc_i (repIdx a)).toIsZeroCycle.zeroPow_isSome d₂)
        rw [← h1, ← h2, heq]
      exact (repaired_special_blocks_disjoint hk I (hrepIdx a ▸ hs_i (repIdx a))
        (hrepIdx a ▸ hs_i (repIdx a)) (hrepIdx a ▸ hcyc_i (repIdx a))
        (hrepIdx a ▸ hcyc_i (repIdx a)) hd₁ hd₂ hzp).2
  have hblockA_disj : Pairwise (fun a b : Fin r => Disjoint (blockA a) (blockA b)) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [blockA, Finset.mem_image, Finset.mem_range] at hv₁ hv₂
    rcases hv₁ with ⟨d₁, hd₁, h1⟩
    rcases hv₂ with ⟨d₂, hd₂, h2⟩
    have hzp : zeroPow I.graph (dispSpec a) d₁ = zeroPow I.graph (dispSpec b) d₂ := by
      have g1 := Option.some_get ((hrepIdx a ▸ hcyc_i (repIdx a)).toIsZeroCycle.zeroPow_isSome d₁)
      have g2 := Option.some_get ((hrepIdx b ▸ hcyc_i (repIdx b)).toIsZeroCycle.zeroPow_isSome d₂)
      rw [← g1, ← g2, h1, h2]
    have hEq := (repaired_special_blocks_disjoint hk I (hrepIdx a ▸ hs_i (repIdx a))
      (hrepIdx b ▸ hs_i (repIdx b)) (hrepIdx a ▸ hcyc_i (repIdx a))
      (hrepIdx b ▸ hcyc_i (repIdx b)) hd₁ hd₂ hzp).1
    exact hab (eSpec.injective (Subtype.ext hEq))
  have hblockA_sub : ∀ a : Fin r,
      blockA a ⊆ zeroCycleFinset I.graph (dispSpec a) (dispLen a) := by
    intro a v hv
    simp only [blockA, Finset.mem_image, Finset.mem_range] at hv
    rcases hv with ⟨d, _, rfl⟩
    exact (hrepIdx a ▸ hcyc_i (repIdx a)).toIsZeroCycle.mem_zeroCycleFinset_of_zeroReach
      ⟨d, (Option.some_get _).symm⟩
  let V₁ : Finset (Fin k) := Finset.univ.biUnion blockA
  let V₂ : Finset (Fin k) := Finset.univ.biUnion fun t : Fin (repK n) =>
    zeroCycleFinset I.graph (cntSpec t) (cntLen t)
  have hV₁_card : V₁.card = r * repM n := by
    rw [Finset.card_biUnion (fun a _ b _ hab => hblockA_disj hab)]
    simp [hblockA_card]
  have hV₂_card : ∑ t : Fin (repK n), repPeriod n t.val ≤ V₂.card := by
    rw [Finset.card_biUnion (fun t₁ _ t₂ _ hne => hcnt_disj t₁ t₂ hne)]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [(hcnt_cyc t).card_zeroCycleFinset]
    exact Nat.le_of_dvd (hcnt_cyc t).1 (hcnt_dvd t)
  have hV₁_V₂_disj : Disjoint V₁ V₂ := by
    rw [Finset.disjoint_biUnion_left]
    intro a _
    rw [Finset.disjoint_biUnion_right]
    intro t _
    exact Finset.disjoint_of_subset_left (hblockA_sub a)
      (hrepIdx a ▸ hdisp_cnt_disj (repIdx a) t)
  have htot : r * repM n + ∑ t : Fin (repK n), repPeriod n t.val ≤ k := by
    have hle : (V₁ ∪ V₂).card ≤ k := by simpa using Finset.card_le_univ (V₁ ∪ V₂)
    rw [Finset.card_union_of_disjoint hV₁_V₂_disj, hV₁_card] at hle
    omega
  have hr_le3 : r ≤ 3 := by
    have hbound := repBound_eq n
    have hm_pos := repM_pos n
    nlinarith
  -- Coloring `χ i := eSpec.symm ⟨s_i i, _⟩`.
  let χ : Fin n → Fin r := fun i =>
    eSpec.symm ⟨s_i i, Finset.mem_image_of_mem s_i (Finset.mem_univ i)⟩
  have hdisp_χ : ∀ i : Fin n, dispSpec (χ i) = s_i i := by
    intro i
    simp [dispSpec, χ]
  have hχ_proper : ∀ u v : Fin n, adj u v = true → χ u ≠ χ v := by
    intro u v huv heq
    have hne : u ≠ v := by
      intro h; subst h; rw [hirrefl u] at huv; cases huv
    have hsu_eq : s_i u = s_i v := by
      have := congrArg dispSpec heq
      simpa [hdisp_χ] using this
    wlog hlt : u.val < v.val generalizing u v
    · exact this v u (hsymm u v ▸ huv) heq.symm hne.symm hsu_eq.symm (by omega)
    let pos := edgeSlot n u.val v.val
    obtain ⟨w, hwu⟩ := Option.isSome_iff_exists.1 ((hcyc_i u).toIsZeroCycle.zeroPow_isSome pos)
    have hwv : zeroPow I.graph (s_i v) pos = some w := hsu_eq ▸ hwu
    have hpv_u : IsPeriodVertex I.graph (repPeriod n (3 + u.val)) w :=
      repaired_isPeriodVertex I u (a := r_i u * repM n + pos)
        (t := ⟨3 + u.val, by unfold repK; omega⟩)
        (by rw [zeroPow_add_of_eq (hs_i u), hwu])
        (by rw [repPosIdx_add_mul_m, repPosIdx_edgeSlot adj u u v hlt]; simp [huv])
    have hpv_v : IsPeriodVertex I.graph (repPeriod n (3 + v.val)) w :=
      repaired_isPeriodVertex I v (a := r_i v * repM n + pos)
        (t := ⟨3 + v.val, by unfold repK; omega⟩)
        (by rw [zeroPow_add_of_eq (hs_i v), hwv])
        (by rw [repPosIdx_add_mul_m, repPosIdx_edgeSlot adj v u v hlt]; simp [huv])
    have hlcm : Fintype.card (Fin k) <
        Nat.lcm (repPeriod n (3 + u.val)) (repPeriod n (3 + v.val)) := by
      simpa using lt_of_le_of_lt hk (repBound_lt_lcm_period n
        (by unfold repK; omega) (by unfold repK; omega) (by omega))
    exact isPeriodVertex_not_both (repPeriod_pos n _) (repPeriod_pos n _) hlcm hpv_u hpv_v
  refine ⟨r, χ, hr_le3, hχ_proper, htot, dispSpec, dispLen, cntSpec, cntLen,
    ?_, fun t => ⟨hcnt_cyc t, hcnt_dvd t⟩, ?_, ?_, hcnt_disj,
    fun i => ⟨r_i i, by rw [hdisp_χ, hs_i]⟩⟩
  · intro a
    refine ⟨hrepIdx a ▸ hcyc_i (repIdx a), ?_, hmc (repIdx a)⟩
    exact repaired_isPeriodVertex I (repIdx a) (t := ⟨0, repK_pos n⟩)
      (hrepIdx a ▸ hs_i (repIdx a))
      (by rw [show r_i (repIdx a) * repM n = r_i (repIdx a) * repM n + 0 by omega,
        repPosIdx_add_mul_m, repPosIdx_zero])
  · intro a b hab
    by_cases hdisj : Disjoint (zeroCycleFinset I.graph (dispSpec a) (dispLen a))
        (zeroCycleFinset I.graph (dispSpec b) (dispLen b))
    · exact Or.inl hdisj
    · rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨v, hva, hvb⟩
      have hca := hrepIdx a ▸ hcyc_i (repIdx a)
      have hcb := hrepIdx b ▸ hcyc_i (repIdx b)
      exact Or.inr ⟨(hca.eq_of_inter hcb hva hvb).2, fun h => hab (eSpec.injective (Subtype.ext h))⟩
  · intro a t
    exact hrepIdx a ▸ hdisp_cnt_disj (repIdx a) t

/-- **Repaired Lemma `lem:disjoint-cycles` (`main.tex:784-792`)**: for any minimal immersion `I`
of size `k ≤ repBound n` (`0 < n`), `Fin k` is partitioned into `r ≤ 3` disjoint dispatch
`m`-cycles and `K = n + 3` disjoint counting cycles of exact lengths `repPeriod n t`, with
`k = r * repM n + ∑ t, repPeriod n t`. -/
public theorem repaired_lem_disjoint_cycles {n k : ℕ} (hn : 0 < n) (hk : k ≤ repBound n)
    {adj : Fin n → Fin n → Bool} (hsymm : ∀ u v, adj u v = adj v u)
    (hirrefl : ∀ u, adj u u = false)
    (I : Immersion (repairedLangs adj) (Fin k)) (hmin : IsMinimalImmersion (repairedLangs adj) I) :
    ∃ (r : ℕ) (dispSpec : Fin r → Fin k) (cntSpec : Fin (repK n) → Fin k),
      r ≤ 3 ∧
      k = r * repM n + ∑ t : Fin (repK n), repPeriod n t.val ∧
      (∀ a, IsSimpleZeroCycle I.graph (dispSpec a) (repM n) ∧
        IsPeriodVertex I.graph (repPeriod n 0) (dispSpec a)) ∧
      (∀ t, IsSimpleZeroCycle I.graph (cntSpec t) (repPeriod n t.val)) ∧
      (∀ a b, a ≠ b → Disjoint (zeroCycleFinset I.graph (dispSpec a) (repM n))
        (zeroCycleFinset I.graph (dispSpec b) (repM n))) ∧
      (∀ a t, Disjoint (zeroCycleFinset I.graph (dispSpec a) (repM n))
        (zeroCycleFinset I.graph (cntSpec t) (repPeriod n t.val))) ∧
      (∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (zeroCycleFinset I.graph (cntSpec t₁) (repPeriod n t₁.val))
        (zeroCycleFinset I.graph (cntSpec t₂) (repPeriod n t₂.val))) ∧
      (Finset.univ.biUnion (fun a : Fin r => zeroCycleFinset I.graph (dispSpec a) (repM n)) ∪
       Finset.univ.biUnion (fun t : Fin (repK n) =>
         zeroCycleFinset I.graph (cntSpec t) (repPeriod n t.val)) = Finset.univ) := by
  classical
  obtain ⟨r, χ, hr3, hχ, hge, dispSpec, dispLen, cntSpec, cntLen,
    hdisp, hcnt, hdisp_rel, hdisp_cnt, hcnt_disj, hreach_i⟩ :=
    repaired_coloring_and_size_bound hn hk hsymm hirrefl I
  -- By minimality, `k ≤ r * repM n + ∑ t, repPeriod n t`, forcing exact equality everywhere!
  have hle : k ≤ r * repM n + ∑ t : Fin (repK n), repPeriod n t.val := by
    simpa using hmin _ (repaired_immersion_of_coloring χ hχ)
  have hk_eq : k = r * repM n + ∑ t : Fin (repK n), repPeriod n t.val := le_antisymm hle hge
  -- Show that all `r` dispatch cycles are pairwise disjoint!
  have hdisp_disj : ∀ a b : Fin r, a ≠ b →
      Disjoint (zeroCycleFinset I.graph (dispSpec a) (dispLen a))
        (zeroCycleFinset I.graph (dispSpec b) (dispLen b)) := by
    intro a b hab
    rcases hdisp_rel a b hab with hd | ⟨hset_eq, _⟩
    · exact hd
    · -- `dispSpec b` lies on `dispSpec a`'s cycle; show `m ∣ δ`, so every `i` of color `a` is
      -- non-adjacent to every `j` of color `b`, allowing us to merge colors `a` and `b` into a
      -- proper `(r - 1)`-coloring, contradicting minimality!
      exfalso
      have hb_mem : dispSpec b ∈ zeroCycleFinset I.graph (dispSpec a) (dispLen a) := by
        rw [hset_eq]
        exact mem_zeroCycleFinset_iff.2 ⟨0, (hdisp b).1.1, rfl⟩
      rw [mem_zeroCycleFinset_iff] at hb_mem
      rcases hb_mem with ⟨δ, _, hδ⟩
      -- Show `∀ i j, χ i = a → χ j = b → adj i j = false`.
      have hno_edge : ∀ i j : Fin n, χ i = a → χ j = b → adj i j = false := by
        intro i j hχi hχj
        by_contra hadj
        have huv : adj i j = true := Bool.eq_true_of_not_eq_false hadj
        have hne : i ≠ j := fun h => by subst h; rw [hirrefl i] at huv; cases huv
        obtain ⟨ri, hri⟩ := hreach_i i
        obtain ⟨rj, hrj⟩ := hreach_i j
        rw [hχi] at hri
        rw [hχj] at hrj
        -- Show `repM n ∣ δ`: `zeroPow (dispSpec a) ((δ / m) * m)` is reached from `I.sub i` at
        -- `(ri + δ / m) * m`, and advancing by `δ % m` reaches `dispSpec b = zeroPow _ 0`.
        have hdiv : δ = (δ / repM n) * repM n + δ % repM n := by
          rw [Nat.mul_comm]
          exact (Nat.div_add_mod δ (repM n)).symm
        obtain ⟨sm, hsm⟩ := Option.isSome_iff_exists.1
          ((hdisp a).1.toIsZeroCycle.zeroPow_isSome ((δ / repM n) * repM n))
        have hsm_mem : sm ∈ zeroCycleFinset I.graph (dispSpec a) (dispLen a) :=
          (hdisp a).1.toIsZeroCycle.mem_zeroCycleFinset_of_zeroReach ⟨_, hsm⟩
        have hsm_cyc : IsSimpleZeroCycle I.graph sm (dispLen a) := ((hdisp a).1.of_mem hsm_mem).1
        have hsm_reach : zeroPow I.graph (I.sub i).init ((ri + δ / repM n) * repM n) = some sm := by
          rw [Nat.add_mul, zeroPow_add_of_eq hri, hsm]
        have hsm_step : zeroPow I.graph sm (δ % repM n) = zeroPow I.graph (dispSpec b) 0 := by
          rw [zeroPow_zero, ← hδ]
          rw [← zeroPow_add_of_eq hsm, ← hdiv]
        have hmod0 : δ % repM n = 0 :=
          (repaired_special_blocks_disjoint hk I hsm_reach hrj hsm_cyc (hdisp b).1
            (Nat.mod_lt δ (repM_pos n)) (repM_pos n) hsm_step).2
        have hsb_from_i : zeroPow I.graph (I.sub i).init ((ri + δ / repM n) * repM n) =
            some (dispSpec b) := by
          rw [Nat.add_mul, zeroPow_add_of_eq hri, ← Nat.add_zero ((δ / repM n) * repM n),
            ← hmod0, ← hdiv, hδ]
        -- Now both `i` and `j` reach `dispSpec b` at multiples of `repM n`, giving a contradiction
        -- at `edgeSlot n i j` (or `edgeSlot n j i`).
        have hcontra : ∀ {u v : Fin n} {ru rv : ℕ},
            u.val < v.val → adj u v = true →
            zeroPow I.graph (I.sub u).init (ru * repM n) = some (dispSpec b) →
            zeroPow I.graph (I.sub v).init (rv * repM n) = some (dispSpec b) → False := by
          intro u v ru rv hlt huv' hru hrv
          let pos := edgeSlot n u.val v.val
          obtain ⟨w, hw⟩ :=
            Option.isSome_iff_exists.1 ((hdisp b).1.toIsZeroCycle.zeroPow_isSome pos)
          have hpv_u : IsPeriodVertex I.graph (repPeriod n (3 + u.val)) w :=
            repaired_isPeriodVertex I u (a := ru * repM n + pos)
              (t := ⟨3 + u.val, by unfold repK; omega⟩)
              (by rw [zeroPow_add_of_eq hru, hw])
              (by rw [repPosIdx_add_mul_m, repPosIdx_edgeSlot adj u u v hlt]; simp [huv'])
          have hpv_v : IsPeriodVertex I.graph (repPeriod n (3 + v.val)) w :=
            repaired_isPeriodVertex I v (a := rv * repM n + pos)
              (t := ⟨3 + v.val, by unfold repK; omega⟩)
              (by rw [zeroPow_add_of_eq hrv, hw])
              (by rw [repPosIdx_add_mul_m, repPosIdx_edgeSlot adj v u v hlt]; simp [huv'])
          have hlcm : Fintype.card (Fin k) <
              Nat.lcm (repPeriod n (3 + u.val)) (repPeriod n (3 + v.val)) := by
            simpa using lt_of_le_of_lt hk (repBound_lt_lcm_period n
              (by unfold repK; omega) (by unfold repK; omega) (by omega))
          exact isPeriodVertex_not_both (repPeriod_pos n _) (repPeriod_pos n _) hlcm hpv_u hpv_v
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact hcontra hlt huv hsb_from_i hrj
        · exact hcontra hgt (hsymm i j ▸ huv) hrj hsb_from_i
      -- Build a proper `(r - 1)`-coloring by merging color `b` into color `a`.
      have hr_ge2 : 2 ≤ r := by
        have hcard : ({a, b} : Finset (Fin r)).card ≤ Fintype.card (Fin r) := Finset.card_le_univ _
        rw [Finset.card_pair hab, Fintype.card_fin] at hcard
        exact hcard
      let colMap : Fin r → Fin (r - 1) := fun c =>
        let c' := if c = b then a else c
        if hlt : c'.val < b.val then ⟨c'.val, by omega⟩
        else ⟨c'.val - 1, by
          have hc'ne : c' ≠ b := by
            dsimp only [c']; split_ifs with hcb
            · exact hab
            · exact hcb
          have : c'.val ≠ b.val := Fin.val_ne_of_ne hc'ne
          have := c'.isLt
          omega⟩
      have hcolMap_proper : ∀ u v : Fin n, adj u v = true → colMap (χ u) ≠ colMap (χ v) := by
        intro u v huv heq
        have hχne : χ u ≠ χ v := hχ u v huv
        have hval := congrArg Fin.val heq
        set cu := if χ u = b then a else χ u
        set cv := if χ v = b then a else χ v
        have hcol_val : ∀ c : Fin r, (colMap c).val =
            if (if c = b then a else c).val < b.val then (if c = b then a else c).val
            else (if c = b then a else c).val - 1 := by
          intro c
          dsimp only [colMap]
          split_ifs <;> rfl
        rw [hcol_val (χ u), hcol_val (χ v)] at hval
        change (if cu.val < b.val then cu.val else cu.val - 1) =
          (if cv.val < b.val then cv.val else cv.val - 1) at hval
        have hcune : cu ≠ b := by dsimp [cu]; split_ifs with h <;> [exact hab; exact h]
        have hcvne : cv ≠ b := by dsimp [cv]; split_ifs with h <;> [exact hab; exact h]
        have hcucv : cu = cv := by
          apply Fin.ext
          have hu_ne : cu.val ≠ b.val := Fin.val_ne_of_ne hcune
          have hv_ne : cv.val ≠ b.val := Fin.val_ne_of_ne hcvne
          split_ifs at hval <;> omega
        dsimp only [cu, cv] at hcucv
        split_ifs at hcucv with hub hvb hvb
        · exact hχne (hub.trans hvb.symm)
        · have h1 := hno_edge v u hcucv.symm hub
          rw [hsymm v u, huv] at h1; cases h1
        · have h1 := hno_edge u v hcucv hvb
          rw [huv] at h1; cases h1
        · exact hχne hcucv
      have hsmaller : k ≤ (r - 1) * repM n + ∑ t : Fin (repK n), repPeriod n t.val := by
        simpa using hmin _ (repaired_immersion_of_coloring (fun i => colMap (χ i)) hcolMap_proper)
      have hm_pos := repM_pos n
      have hmul_lt : (r - 1) * repM n < r * repM n :=
        Nat.mul_lt_mul_of_pos_right (by omega) hm_pos
      omega
  -- All `r` dispatch cycles and `K` counting cycles are pairwise disjoint, forcing exact lengths.
  let U_disp : Finset (Fin k) := Finset.univ.biUnion fun a : Fin r =>
    zeroCycleFinset I.graph (dispSpec a) (dispLen a)
  let U_cnt : Finset (Fin k) := Finset.univ.biUnion fun t : Fin (repK n) =>
    zeroCycleFinset I.graph (cntSpec t) (cntLen t)
  have hU_disp_card : U_disp.card = ∑ a : Fin r, dispLen a := by
    rw [Finset.card_biUnion (fun a _ b _ hab => hdisp_disj a b hab)]
    exact Finset.sum_congr rfl fun a _ => (hdisp a).1.card_zeroCycleFinset
  have hU_cnt_card : U_cnt.card = ∑ t : Fin (repK n), cntLen t := by
    rw [Finset.card_biUnion (fun t₁ _ t₂ _ hne => hcnt_disj t₁ t₂ hne)]
    exact Finset.sum_congr rfl fun t _ => (hcnt t).1.card_zeroCycleFinset
  have hU_disj : Disjoint U_disp U_cnt := by
    rw [Finset.disjoint_biUnion_left]
    intro a _
    rw [Finset.disjoint_biUnion_right]
    intro t _
    exact hdisp_cnt a t
  have hsum_disp_ge : r * repM n ≤ ∑ a : Fin r, dispLen a := by
    calc r * repM n = ∑ _a : Fin r, repM n := by simp
      _ ≤ ∑ a : Fin r, dispLen a :=
        Finset.sum_le_sum fun a _ => Nat.le_of_dvd (hdisp a).1.1 (hdisp a).2.2
  have hsum_cnt_ge : ∑ t : Fin (repK n), repPeriod n t.val ≤ ∑ t : Fin (repK n), cntLen t :=
    Finset.sum_le_sum fun t _ => Nat.le_of_dvd (hcnt t).1.1 (hcnt t).2
  have hU_le : (U_disp ∪ U_cnt).card ≤ k := by simpa using Finset.card_le_univ (U_disp ∪ U_cnt)
  rw [Finset.card_union_of_disjoint hU_disj, hU_disp_card, hU_cnt_card] at hU_le
  have hsum_disp_eq : ∑ a : Fin r, dispLen a = ∑ _a : Fin r, repM n := by
    have : ∑ _a : Fin r, repM n = r * repM n := by simp
    omega
  have hsum_cnt_eq : ∑ t : Fin (repK n), cntLen t = ∑ t : Fin (repK n), repPeriod n t.val := by
    omega
  have hdispLen_eq : ∀ a : Fin r, dispLen a = repM n := by
    intro a
    by_contra hne
    have hge_a : repM n ≤ dispLen a := Nat.le_of_dvd (hdisp a).1.1 (hdisp a).2.2
    have hgt_a : repM n < dispLen a := lt_of_le_of_ne hge_a (Ne.symm hne)
    have hlt := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin r)))
      (f := fun _ => repM n) (g := dispLen)
      (fun x _ => Nat.le_of_dvd (hdisp x).1.1 (hdisp x).2.2) ⟨a, Finset.mem_univ a, hgt_a⟩
    omega
  have hcntLen_eq : ∀ t : Fin (repK n), cntLen t = repPeriod n t.val := by
    intro t
    by_contra hne
    have hge_t : repPeriod n t.val ≤ cntLen t := Nat.le_of_dvd (hcnt t).1.1 (hcnt t).2
    have hgt_t : repPeriod n t.val < cntLen t := lt_of_le_of_ne hge_t (Ne.symm hne)
    have hlt := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin (repK n))))
      (f := fun x => repPeriod n x.val) (g := cntLen)
      (fun x _ => Nat.le_of_dvd (hcnt x).1.1 (hcnt x).2) ⟨t, Finset.mem_univ t, hgt_t⟩
    omega
  have hU_univ : U_disp ∪ U_cnt = Finset.univ :=
    Finset.eq_univ_of_card _ (by
      rw [Finset.card_union_of_disjoint hU_disj, hU_disp_card, hU_cnt_card, hsum_disp_eq,
        hsum_cnt_eq]
      simp [hk_eq])
  refine ⟨r, dispSpec, cntSpec, hr3, hk_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a; exact ⟨hdispLen_eq a ▸ (hdisp a).1, (hdisp a).2.1⟩
  · intro t; exact hcntLen_eq t ▸ (hcnt t).1
  · intro a b hab; simpa only [hdispLen_eq] using hdisp_disj a b hab
  · intro a t; simpa only [hdispLen_eq, hcntLen_eq] using hdisp_cnt a t
  · intro t₁ t₂ hne; simpa only [hcntLen_eq] using hcnt_disj t₁ t₂ hne
  · simpa only [U_disp, U_cnt, hdispLen_eq, hcntLen_eq] using hU_univ

/-- **Repaired Lemma `lem:cycles` (`main.tex:705-714`)**: in any minimal immersion `I` of size
`k ≤ repBound n` (`0 < n`), every simple `c`-cycle of `I.graph` satisfies EXACTLY ONE of:
1. it contains a `p₁`-vertex (`repPeriod n 0`) and `repM n ∣ c`;
2. `repPeriod n t.val ∣ c` for a unique `t : Fin (repK n)`. -/
public theorem repaired_lem_cycles {n k : ℕ} (hn : 0 < n) (hk : k ≤ repBound n)
    {adj : Fin n → Fin n → Bool} (hsymm : ∀ u v, adj u v = adj v u)
    (hirrefl : ∀ u, adj u u = false)
    (I : Immersion (repairedLangs adj) (Fin k)) (hmin : IsMinimalImmersion (repairedLangs adj) I)
    {s : Fin k} {c : ℕ} (hcyc : IsSimpleZeroCycle I.graph s c) :
    (((∃ v ∈ zeroCycleFinset I.graph s c, IsPeriodVertex I.graph (repPeriod n 0) v) ∧
        repM n ∣ c) ∧ ¬ (∃! t : Fin (repK n), repPeriod n t.val ∣ c)) ∨
    ((∃! t : Fin (repK n), repPeriod n t.val ∣ c) ∧
      ¬ ((∃ v ∈ zeroCycleFinset I.graph s c, IsPeriodVertex I.graph (repPeriod n 0) v) ∧
        repM n ∣ c)) := by
  obtain ⟨r, dispSpec, cntSpec, -, -, hdisp, hcnt, -, -, -, huniv⟩ :=
    repaired_lem_disjoint_cycles hn hk hsymm hirrefl I hmin
  have hs_mem : s ∈ Finset.univ.biUnion
        (fun a : Fin r => zeroCycleFinset I.graph (dispSpec a) (repM n)) ∪
      Finset.univ.biUnion (fun t : Fin (repK n) =>
        zeroCycleFinset I.graph (cntSpec t) (repPeriod n t.val)) := by
    rw [huniv]; exact Finset.mem_univ s
  have hs_self : s ∈ zeroCycleFinset I.graph s c :=
    mem_zeroCycleFinset_iff.2 ⟨0, hcyc.1, rfl⟩
  rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion] at hs_mem
  rcases hs_mem with ⟨a, -, hsa⟩ | ⟨t, -, hst⟩
  · left
    obtain ⟨hc_eq, hset_eq⟩ := hcyc.eq_of_inter (hdisp a).1 hs_self hsa
    refine ⟨⟨⟨dispSpec a, ?_, (hdisp a).2⟩, hc_eq ▸ dvd_refl _⟩, ?_⟩
    · rw [hset_eq]
      exact mem_zeroCycleFinset_iff.2 ⟨0, (hdisp a).1.1, rfl⟩
    · rintro ⟨t, ht, -⟩
      have hd : Nat.lcm (repM n) (repPeriod n t.val) ∣ c := Nat.lcm_dvd (hc_eq ▸ dvd_refl _) ht
      have hle1 := Nat.le_of_dvd hcyc.1 hd
      have hle2 : c ≤ k := by simpa using hcyc.le_card
      have hlcm := repBound_lt_lcm_m n t.isLt
      omega
  · right
    obtain ⟨hc_eq, _⟩ := hcyc.eq_of_inter (hcnt t) hs_self hst
    refine ⟨⟨t, hc_eq ▸ dvd_refl _, fun t' ht' => ?_⟩, ?_⟩
    · by_contra hne
      have hd : Nat.lcm (repPeriod n t.val) (repPeriod n t'.val) ∣ c :=
        Nat.lcm_dvd (hc_eq ▸ dvd_refl _) ht'
      have hle1 := Nat.le_of_dvd hcyc.1 hd
      have hle2 : c ≤ k := by simpa using hcyc.le_card
      have hlcm := repBound_lt_lcm_period n t.isLt t'.isLt (Fin.val_ne_of_ne (Ne.symm hne))
      omega
    · rintro ⟨-, hm_dvd⟩
      have hd : Nat.lcm (repM n) (repPeriod n t.val) ∣ c :=
        Nat.lcm_dvd hm_dvd (hc_eq ▸ dvd_refl _)
      have hle1 := Nat.le_of_dvd hcyc.1 hd
      have hle2 : c ≤ k := by simpa using hcyc.le_card
      have hlcm := repBound_lt_lcm_m n t.isLt
      omega

/-- **Repaired Lemma `lem:red` (`main.tex:816-819`)**: for any graph `(Fin n, adj)` with `n ≥ 1`,
`G` is 3-colorable if and only if `repairedLangs adj` admits an immersion of size at most
`repBound n`. -/
public theorem repaired_lem_red {n : ℕ} (hn : 0 < n) {adj : Fin n → Fin n → Bool}
    (hsymm : ∀ u v, adj u v = adj v u) (hirrefl : ∀ u, adj u u = false) :
    (∃ χ : Fin n → Fin 3, ∀ u v, adj u v = true → χ u ≠ χ v) ↔
      ∃ k ≤ repBound n, Nonempty (Immersion (repairedLangs adj) (Fin k)) := by
  constructor
  · rintro ⟨χ, hχ⟩
    refine ⟨repBound n, le_rfl, ?_⟩
    rw [repBound_eq n]
    exact repaired_immersion_of_coloring χ hχ
  · rintro ⟨k, hk, ⟨I⟩⟩
    obtain ⟨r, χ, hr3, hχ, -⟩ := repaired_coloring_and_size_bound hn hk hsymm hirrefl I
    refine ⟨fun i => ⟨(χ i).val, lt_of_lt_of_le (χ i).isLt hr3⟩, ?_⟩
    intro u v huv hEq
    exact hχ u v huv (Fin.ext (congrArg (Fin.val (n := 3)) hEq))

end Papers.arxiv_1907_09563

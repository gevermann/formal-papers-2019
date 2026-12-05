module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Hrubeš, Sivaramakrishnan Natarajan
   Ramamoorthy, Anup Rao, and Amir Yehudayoff, "Lower Bounds on Balancing Sets and Depth-2
   Threshold Circuits", lipics-icalp-2019-72, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.72.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2019_72.BalancingSets
public import Papers.lipics_icalp_2019_72.PolynomialDegree
public import Papers.lipics_icalp_2019_72.PrimeGaps

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Galvin's Problem and $\tau$-Balancing Set Families (Jansen's Question)

This module formalizes Section 5 of Hrubeš, Natarajan Ramamoorthy, Rao, and Yehudayoff
(ICALP 2019):

1. **Galvin's exactly balancing set families** (`IsExactlyBalancingFamily`,
   `galvinNum` = $\mathrm{G}(n)$):
   - Galvin's upper bound (`galvinNum_le_half`) and Theorem 5
     (`theorem5_galvinNum_exact`, `theorem5_galvinNum_asymptotic`).
2. **$\tau$-balancing set families** (`IsTauBalancingFamily`,
   `jansenNum` = $\mathrm{J}(n, \tau)$):
   - Counterexample to literal Theorem 6(1) when odd-sized sets are allowed
     (`theorem6_part1_counterexample_odd_sets`), sharp repairs for even-sized sets
     (`theorem6_part1_even_sets`) and arbitrary sets (`theorem6_part1_general`),
   - Claim 19 (`claim19_exists_avoiding_set`) and Theorem 6(2)
     (`theorem6_part2_jansenNum_lower_bound`).
-/

public section

namespace Papers.lipics_icalp_2019_72

open MvPolynomial Finset Filter

section GalvinAndTheorem5

/-- **Definition 14** (`paper.md:200`):
For `4 ∣ n`, a family `S : Fin k → Finset (Fin n)` is *exactly balancing* if each `S i` has size
`n / 2` and every subset `X ⊆ Fin n` of size `n / 2` satisfies `2 * |X ∩ S i| = |S i|` for some
`i`. -/
@[expose] def IsExactlyBalancingFamily (n : ℕ) {k : ℕ} (S : Fin k → Finset (Fin n)) : Prop :=
  (∀ i, (S i).card = n / 2) ∧
    ∀ X : Finset (Fin n), X.card = n / 2 → ∃ i : Fin k, 2 * (X ∩ S i).card = (S i).card

/-- `G(n)`: the minimum size `k` of an exactly balancing set family on `Fin n`. -/
@[expose] noncomputable def galvinNum (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ S : Fin k → Finset (Fin n), IsExactlyBalancingFamily n S}

/-- **Galvin's upper bound** (`paper.md:204`):
For `4 ∣ n` with `4 ≤ n`, `G(n) ≤ n / 2` via `n / 2` consecutive intervals of length `n / 2`. -/
theorem galvinNum_le_half {n : ℕ} (h4 : 4 ∣ n) (hn : 4 ≤ n) :
    galvinNum n ≤ n / 2 := by
  let k := n / 2
  let S : Fin k → Finset (Fin n) := fun i =>
    Finset.univ.filter (fun u : Fin n => i.val ≤ u.val ∧ u.val < i.val + k)
  have hS_card : ∀ i : Fin k, (S i).card = k := fun i => by
    have hbij : S i = (Finset.Ico i.val (i.val + k)).attach.image
        (fun x => (⟨x.val, by
          have hx := Finset.mem_Ico.mp x.property
          omega⟩ : Fin n)) := by
      ext u
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
      constructor
      · intro hu; exact ⟨u.val, hu, Fin.ext rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ha
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Nat.card_Ico]; omega
    · intro x y hxy; exact Subtype.ext (congrArg Fin.val hxy)
  have hS : IsExactlyBalancingFamily n S := by
    refine ⟨hS_card, fun X hX => ?_⟩
    -- Discrete intermediate value theorem along `i = 0, 1, ..., k - 1`, plus complement `S 0^c`
    let f : ℕ → ℕ := fun i =>
      (X ∩ Finset.univ.filter (fun u : Fin n => i ≤ u.val ∧ u.val < i + k)).card
    have hf_step : ∀ i : ℕ, i < k → (f (i + 1) : ℤ) - (f i : ℤ) ∈ ({-1, 0, 1} : Set ℤ) := by
      intro i hi
      let Ii : Finset (Fin n) := Finset.univ.filter (fun u : Fin n => i ≤ u.val ∧ u.val < i + k)
      let Ii1 : Finset (Fin n) :=
        Finset.univ.filter (fun u : Fin n => i + 1 ≤ u.val ∧ u.val < i + 1 + k)
      let a : Fin n := ⟨i, by omega⟩
      let b : Fin n := ⟨i + k, by omega⟩
      have hrel : Ii1 = insert b (Ii.erase a) := by
        ext u
        simp only [Ii, Ii1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, ne_eq, Fin.ext_iff]
        change (i + 1 ≤ u.val ∧ u.val < i + 1 + k) ↔
          u.val = i + k ∨ (u.val ≠ i ∧ i ≤ u.val ∧ u.val < i + k)
        omega
      have ha_mem : a ∈ Ii := by simp [Ii, a]; omega
      have hb_not : b ∉ Ii.erase a := by simp [Ii, b]
      have hXrel : X ∩ Ii1 = (if b ∈ X then insert b (X ∩ (Ii.erase a)) else X ∩ (Ii.erase a)) := by
        rw [hrel]
        split_ifs with hbX
        · ext u; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨huX, rfl | hu⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨huX, hu⟩
          · rintro (rfl | ⟨huX, hu⟩)
            · exact ⟨hbX, Or.inl rfl⟩
            · exact ⟨huX, Or.inr hu⟩
        · ext u; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨huX, rfl | hu⟩
            · exact (hbX huX).elim
            · exact ⟨huX, hu⟩
          · rintro ⟨huX, hu⟩
            exact ⟨huX, Or.inr hu⟩
      have hXer : X ∩ (Ii.erase a) = (X ∩ Ii).erase a := by
        ext u; simp [Finset.mem_inter, Finset.mem_erase]; tauto
      have hcard_er : (X ∩ (Ii.erase a)).card =
          if a ∈ X then (X ∩ Ii).card - 1 else (X ∩ Ii).card := by
        rw [hXer]
        split_ifs with haX
        · exact Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨haX, ha_mem⟩)
        · rw [Finset.erase_eq_of_notMem (fun h => haX (Finset.mem_inter.mp h).1)]
      have hcard_i1 : (X ∩ Ii1).card =
          (if b ∈ X then 1 else 0) + (X ∩ (Ii.erase a)).card := by
        rw [hXrel]
        split_ifs with hbX
        · rw [Finset.card_insert_of_notMem (fun h => hb_not (Finset.mem_inter.mp h).2)]; omega
        · omega
      have hf1 : f (i + 1) = (X ∩ Ii1).card := rfl
      have hf0 : f i = (X ∩ Ii).card := rfl
      have ha_le : a ∈ X → 1 ≤ (X ∩ Ii).card := fun haX =>
        Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨haX, ha_mem⟩⟩
      rw [hf1, hf0, hcard_i1, hcard_er]
      by_cases haX : a ∈ X <;> by_cases hbX : b ∈ X
      · have := ha_le haX
        simp only [haX, hbX, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff]
        right; left; omega
      · have := ha_le haX
        simp only [haX, hbX, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff]
        left; omega
      · simp only [haX, hbX, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff]
        right; right; omega
      · simp only [haX, hbX, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff]
        right; left; omega
    have hfk : f 0 + f k = k := by
      let I0 : Finset (Fin n) := Finset.univ.filter (fun u : Fin n => 0 ≤ u.val ∧ u.val < 0 + k)
      let Ik : Finset (Fin n) := Finset.univ.filter (fun u : Fin n => k ≤ u.val ∧ u.val < k + k)
      have hdisj : Disjoint (X ∩ I0) (X ∩ Ik) := by
        rw [Finset.disjoint_left]
        intro u hu0 huk
        have h0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu0).2).2
        have hk := (Finset.mem_filter.mp (Finset.mem_inter.mp huk).2).2
        omega
      have hunion : (X ∩ I0) ∪ (X ∩ Ik) = X := by
        ext u
        simp only [Finset.mem_union, Finset.mem_inter, I0, Ik, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
        · intro hu
          by_cases h : u.val < k
          · left; exact ⟨hu, Nat.zero_le _, by omega⟩
          · right; exact ⟨hu, by omega, by omega⟩
      have := Finset.card_union_of_disjoint hdisj
      rw [hunion, hX] at this
      exact this.symm
    let target := n / 4
    have h2target : 2 * target = k := by rcases h4 with ⟨m, rfl⟩; omega
    -- By discrete IVT, since `f 0 + f k = 2 * target`, there is `i < k` with `f i = target`.
    have hex_i : ∃ i < k, f i = target := by
      by_cases h0 : f 0 = target
      · exact ⟨0, by omega, h0⟩
      · by_cases hlt0 : f 0 < target
        · -- `f 0 < target < f k`, take largest `j < k` with `f j < target`
          let s := (Finset.range k).filter (fun j => f j < target)
          have hs_ne : s.Nonempty :=
            ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt0⟩⟩
          let j := s.max' hs_ne
          have hj_mem := Finset.mem_filter.mp (Finset.max'_mem s hs_ne)
          have hj_lt : j < k := Finset.mem_range.mp hj_mem.1
          have hfj_lt : f j < target := hj_mem.2
          have hfj1_ge : target ≤ f (j + 1) := by
            by_cases hjk : j + 1 = k
            · rw [hjk]; omega
            · by_contra hlt1
              push Not at hlt1
              have hmem1 : j + 1 ∈ s :=
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt1⟩
              have := Finset.le_max' s (j + 1) hmem1
              omega
          have hstep := hf_step j hj_lt
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hstep
          have hfj1_eq : f (j + 1) = target := by omega
          have hj1_lt : j + 1 < k := by
            by_contra hge
            have : j + 1 = k := by omega
            rw [this] at hfj1_eq
            omega
          exact ⟨j + 1, hj1_lt, hfj1_eq⟩
        · -- `target < f 0`, so `f k < target`; take largest `j < k` with `target < f j`
          have hgt0 : target < f 0 := by omega
          let s := (Finset.range k).filter (fun j => target < f j)
          have hs_ne : s.Nonempty :=
            ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgt0⟩⟩
          let j := s.max' hs_ne
          have hj_mem := Finset.mem_filter.mp (Finset.max'_mem s hs_ne)
          have hj_lt : j < k := Finset.mem_range.mp hj_mem.1
          have hfj_gt : target < f j := hj_mem.2
          have hfj1_le : f (j + 1) ≤ target := by
            by_cases hjk : j + 1 = k
            · rw [hjk]; omega
            · by_contra hgt1
              push Not at hgt1
              have hmem1 : j + 1 ∈ s :=
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgt1⟩
              have := Finset.le_max' s (j + 1) hmem1
              omega
          have hstep := hf_step j hj_lt
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hstep
          have hfj1_eq : f (j + 1) = target := by omega
          have hj1_lt : j + 1 < k := by
            by_contra hge
            have : j + 1 = k := by omega
            rw [this] at hfj1_eq
            omega
          exact ⟨j + 1, hj1_lt, hfj1_eq⟩
    rcases hex_i with ⟨i, hik, hfi⟩
    refine ⟨⟨i, hik⟩, ?_⟩
    rw [hS_card ⟨i, hik⟩]
    change 2 * f i = k
    omega
  exact Nat.sInf_le ⟨S, hS⟩

/-- **Theorem 5 (exact $\mu(n / 2)$ form)** (`paper.md:76, 333`):
If `4 ∣ n`, `4 ≤ n`, and `3 * n < 8 * μ(n / 2)`, then `μ(n / 2) ≤ G(n)`. -/
theorem theorem5_galvinNum_exact {n : ℕ} (h4 : 4 ∣ n) (hn : 4 ≤ n)
    (hmu : 3 * n < 8 * largestPrimeLe (n / 2)) :
    largestPrimeLe (n / 2) ≤ galvinNum n := by
  let p := largestPrimeLe (n / 2)
  have heven : Even n := by rcases h4 with ⟨m, rfl⟩; exact ⟨2 * m, by omega⟩
  have h2p_le : 2 * p ≤ n := by have := largestPrimeLe_le (n / 2); omega
  have hnonempty :
      {k : ℕ | ∃ S : Fin k → Finset (Fin n), IsExactlyBalancingFamily n S}.Nonempty := by
    -- The `galvinNum_le_half` construction witnesses `n / 2` is in the set; reuse `Finset.univ`?
    -- Take all `(n / 2)`-subsets; any `X` of size `n / 2` intersects one in `n / 4` elements:
    let allHalf := (Finset.univ : Finset (Fin n)).powersetCard (n / 2)
    let e : Fin allHalf.card ≃ {s : Finset (Fin n) // s ∈ allHalf} :=
      Fintype.equivOfCardEq (by simp)
    refine ⟨allHalf.card, fun i => (e i).val, fun i => ?_, fun X hX => ?_⟩
    · exact (Finset.mem_powersetCard.mp (e i).property).2
    · obtain ⟨A, hA_sub, hA_card⟩ :=
        Finset.exists_subset_card_eq (show n / 4 ≤ X.card by omega)
      have hXc_card : (Finset.univ \ X).card = n / 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hX]
        omega
      obtain ⟨B, hB_sub, hB_card⟩ :=
        Finset.exists_subset_card_eq (show n / 4 ≤ (Finset.univ \ X).card by omega)
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro a haA haB
        exact (Finset.mem_sdiff.mp (hB_sub haB)).2 (hA_sub haA)
      let S₀ := A ∪ B
      have hS₀_card : S₀.card = n / 2 := by
        rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card]
        rcases h4 with ⟨m, rfl⟩; omega
      have hS₀_mem : S₀ ∈ allHalf := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS₀_card⟩
      refine ⟨e.symm ⟨S₀, hS₀_mem⟩, ?_⟩
      simp only [Equiv.apply_symm_apply]
      have hinter : X ∩ S₀ = A := by
        ext a
        simp only [S₀, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨haX, haA | haB⟩
          · exact haA
          · exact ((Finset.mem_sdiff.mp (hB_sub haB)).2 haX).elim
        · intro haA; exact ⟨hA_sub haA, Or.inl haA⟩
      rw [hinter, hA_card, hS₀_card]
      rcases h4 with ⟨m, rfl⟩; omega
  refine le_csInf hnonempty ?_
  rintro k ⟨S, hS⟩
  obtain ⟨R, _, hR_card⟩ := Finset.exists_subset_card_eq
    (show n - 2 * p ≤ (Finset.univ : Finset (Fin n)).card by simp)
  let T : Fin k → Finset ℕ := fun _ => {n / 4}
  have hT_range : ∀ i : Fin k, ∀ t ∈ T i, 1 ≤ t ∧ t < p := by
    intro i t ht
    rw [Finset.mem_singleton.mp ht]
    dsimp [p]
    omega
  have hSR : ∀ i : Fin k, ∀ t ∈ T i, (S i ∩ R).card < t := by
    intro i t ht
    rw [Finset.mem_singleton.mp ht]
    have hle : (S i ∩ R).card ≤ R.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hcov : ∀ X : Finset (Fin n), X.card = n / 2 → ∃ i : Fin k, (X ∩ S i).card ∈ T i := by
    intro X hX
    obtain ⟨i, hi⟩ := hS.2 X hX
    refine ⟨i, ?_⟩
    rw [Finset.mem_singleton]
    have := hS.1 i
    rcases h4 with ⟨m, rfl⟩
    omega
  have hp_le := lemma17_general_degree_lower_bound heven hn S T hT_range R hR_card hSR hcov
  simpa [T] using hp_le

/-- **Theorem 5 (asymptotic $n / 2 - o(n)$ form)**
(`paper.md:76, 143`):
For every `ε > 0`, eventually for all `4 ∣ n`, `(1 / 2 - ε) * n ≤ G(n)`. -/
theorem theorem5_galvinNum_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 4 ∣ n → (1 / 2 - ε) * (n : ℝ) ≤ (galvinNum n : ℝ) := by
  let δ : ℝ := min (1 / 8 : ℝ) (2 * ε)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  obtain ⟨M, hM⟩ := eventually_largestPrimeLe_ge hδ
  refine ⟨max 4 (2 * M), fun n hn h4 => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hM_half : M ≤ n / 2 := by have := le_trans (le_max_right _ _) hn; omega
  have hp_ge := hM (n / 2) hM_half
  have hcast_half : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
    rcases h4 with ⟨m, rfl⟩
    have : 4 * m / 2 = 2 * m := by omega
    rw [this]; push_cast; ring
  rw [hcast_half] at hp_ge
  have hmu : 3 * n < 8 * largestPrimeLe (n / 2) := by
    have hδ_le : δ ≤ 1 / 8 := min_le_left _ _
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1 : (7 / 16 : ℝ) * (n : ℝ) ≤ (largestPrimeLe (n / 2) : ℝ) := by nlinarith
    have h2 : (3 : ℝ) * (n : ℝ) < 8 * (largestPrimeLe (n / 2) : ℝ) := by linarith
    exact_mod_cast h2
  have hlb : (largestPrimeLe (n / 2) : ℝ) ≤ (galvinNum n : ℝ) := by
    exact_mod_cast theorem5_galvinNum_exact h4 hn4 hmu
  have hδ_le2 : δ ≤ 2 * ε := min_le_right _ _
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  nlinarith

end GalvinAndTheorem5

section TauBalancingAndTheorem6

/-- **Definition 15** (`paper.md:208`):
For even `n` and positive `τ`, a family `S : Fin k → Finset (Fin n)` with
`2 * τ ≤ |S i| ≤ n - 2 * τ` is *`τ`-balancing* if for every `X ⊆ Fin n` of size `n / 2`, there is
`i` such that `|S i| / 2 - τ < |X ∩ S i| < |S i| / 2 + τ` (encoded without truncation as
`|S i| < 2 * |X ∩ S i| + 2 * τ ∧ 2 * |X ∩ S i| < |S i| + 2 * τ`). -/
@[expose] def IsTauBalancingFamily (n τ : ℕ) {k : ℕ} (S : Fin k → Finset (Fin n)) : Prop :=
  (∀ i, 2 * τ ≤ (S i).card ∧ (S i).card + 2 * τ ≤ n) ∧
    ∀ X : Finset (Fin n), 2 * X.card = n →
      ∃ i : Fin k, (S i).card < 2 * (X ∩ S i).card + 2 * τ ∧
        2 * (X ∩ S i).card < (S i).card + 2 * τ

/-- `J(n, τ)`: the minimum size `k` of a `τ`-balancing set family on `Fin n`. -/
@[expose] noncomputable def jansenNum (n τ : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ S : Fin k → Finset (Fin n), IsTauBalancingFamily n τ S}

/-- Whenever `1 ≤ τ` and `4 * τ ≤ n`, a `τ`-balancing set family exists
(the family of all `(2 * τ)`-subsets of `Fin n`). -/
theorem exists_tauBalancingFamily {n τ : ℕ} (hτ : 1 ≤ τ) (h4τ : 4 * τ ≤ n) :
    ∃ k : ℕ, ∃ S : Fin k → Finset (Fin n), IsTauBalancingFamily n τ S := by
  let all2τ := (Finset.univ : Finset (Fin n)).powersetCard (2 * τ)
  let e : Fin all2τ.card ≃ {s : Finset (Fin n) // s ∈ all2τ} :=
    Fintype.equivOfCardEq (by simp)
  refine ⟨all2τ.card, fun i => (e i).val, fun i => ?_, fun X hX => ?_⟩
  · have hcard := (Finset.mem_powersetCard.mp (e i).property).2
    dsimp only; omega
  · obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq (show τ ≤ X.card by omega)
    have hXc_card : (Finset.univ \ X).card = X.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin]
      omega
    obtain ⟨B, hB_sub, hB_card⟩ :=
      Finset.exists_subset_card_eq (show τ ≤ (Finset.univ \ X).card by omega)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro a haA haB
      exact (Finset.mem_sdiff.mp (hB_sub haB)).2 (hA_sub haA)
    let S₀ := A ∪ B
    have hS₀_card : S₀.card = 2 * τ := by
      rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card]; omega
    have hS₀_mem : S₀ ∈ all2τ := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS₀_card⟩
    refine ⟨e.symm ⟨S₀, hS₀_mem⟩, ?_⟩
    simp only [Equiv.apply_symm_apply]
    have hinter : X ∩ S₀ = A := by
      ext a; simp only [S₀, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨haX, haA | haB⟩
        · exact haA
        · exact ((Finset.mem_sdiff.mp (hB_sub haB)).2 haX).elim
      · intro haA; exact ⟨hA_sub haA, Or.inl haA⟩
    rw [hinter, hA_card, hS₀_card]
    omega

/-- Replacing each set in a `τ`-balancing family with its complement when `|S i| > n / 2`
preserves `IsTauBalancingFamily` and ensures `|S' i| ≤ n / 2`. -/
private lemma isTauBalancingFamily_compl_half {n τ k : ℕ} {S : Fin k → Finset (Fin n)}
    (hS : IsTauBalancingFamily n τ S) :
    ∃ S' : Fin k → Finset (Fin n),
      IsTauBalancingFamily n τ S' ∧ ∀ i, (S' i).card ≤ n / 2 := by
  let S' : Fin k → Finset (Fin n) := fun i =>
    if (S i).card ≤ n / 2 then S i else Finset.univ \ S i
  refine ⟨S', ⟨fun i => ?_, fun X hX => ?_⟩, fun i => ?_⟩
  · dsimp only [S']
    split_ifs with h
    · exact hS.1 i
    · have hcard : (Finset.univ \ S i).card = n - (S i).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have h1 := hS.1 i
      rw [hcard]; omega
  · obtain ⟨i, hlo, hhi⟩ := hS.2 X hX
    refine ⟨i, ?_⟩
    dsimp only [S']
    split_ifs with h
    · exact ⟨hlo, hhi⟩
    · have hcard : (Finset.univ \ S i).card = n - (S i).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have hinter : (X ∩ (Finset.univ \ S i)).card = X.card - (X ∩ S i).card := by
        have heq : X ∩ (Finset.univ \ S i) = X \ (X ∩ S i) := by
          ext a; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
        rw [heq, Finset.card_sdiff_of_subset Finset.inter_subset_left]
      have hSle : (S i).card ≤ n := by simpa using Finset.card_le_univ (S i)
      have hXle : (X ∩ S i).card ≤ X.card := Finset.card_le_card Finset.inter_subset_left
      rw [hcard, hinter]
      omega
  · dsimp only [S']
    split_ifs with h
    · exact h
    · have hcard : (Finset.univ \ S i).card = n - (S i).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have hSle : (S i).card ≤ n := by simpa using Finset.card_le_univ (S i)
      rw [hcard]; omega

/-- **Counterexample to literal Theorem 6(1) when odd-sized sets are permitted**
(see `README.md`, `## Formalization Notes`):
For `n = 6 = 2 * 3` (`p = 3` prime) and `τ = 1`, the two 3-element sets
`{0, 1, 2}` and `{0, 1, 3}` form a `1`-balancing family under Definition 15, so
`J(6, 1) ≤ 2 < 3 = 6 / (4 * 1 - 2)`. -/
theorem theorem6_part1_counterexample_odd_sets :
    jansenNum 6 1 ≤ 2 ∧ (jansenNum 6 1 : ℝ) < (6 : ℝ) / (4 * 1 - 2) := by
  let S : Fin 2 → Finset (Fin 6) := ![{0, 1, 2}, {0, 1, 3}]
  have hS : IsTauBalancingFamily 6 1 S := by
    refine ⟨fun i => ?_, fun X hX => ?_⟩
    · fin_cases i <;> decide
    · by_cases h0 : (X ∩ ({0, 1, 2} : Finset (Fin 6))).card = 1 ∨
          (X ∩ ({0, 1, 2} : Finset (Fin 6))).card = 2
      · refine ⟨0, ?_⟩
        simp only [S, Matrix.cons_val_zero]
        have hc : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by decide
        omega
      · refine ⟨1, ?_⟩
        simp only [S, Matrix.cons_val_one, Matrix.cons_val_zero]
        have hle3 : (X ∩ ({0, 1, 2} : Finset (Fin 6))).card ≤ 3 :=
          (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
        have hcases : (X ∩ ({0, 1, 2} : Finset (Fin 6))).card = 0 ∨
            (X ∩ ({0, 1, 2} : Finset (Fin 6))).card = 3 := by omega
        have hc : ({0, 1, 3} : Finset (Fin 6)).card = 3 := by decide
        rcases hcases with hzero | hthree
        · -- `X` is disjoint from `{0, 1, 2}`, hence `X = {3, 4, 5}`, so `X ∩ {0, 1, 3} = {3}`
          have hsub : X ⊆ ({3, 4, 5} : Finset (Fin 6)) := by
            intro a ha
            have ha_not : a ∉ ({0, 1, 2} : Finset (Fin 6)) := by
              intro hm
              have := Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨ha, hm⟩⟩
              omega
            fin_cases a <;> simp_all
          have hXeq : X = {3, 4, 5} :=
            Finset.eq_of_subset_of_card_le hsub (by
              have : ({3, 4, 5} : Finset (Fin 6)).card = 3 := by decide
              omega)
          rw [hXeq, hc]
          have hinter : (({3, 4, 5} : Finset (Fin 6)) ∩ {0, 1, 3}).card = 1 := by decide
          omega
        · -- `X = {0, 1, 2}`, so `X ∩ {0, 1, 3} = {0, 1}`
          have hsub : ({0, 1, 2} : Finset (Fin 6)) ⊆ X := by
            have h1 : X ∩ ({0, 1, 2} : Finset (Fin 6)) = {0, 1, 2} :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_right
                (by
                  have : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by decide
                  omega)
            exact h1 ▸ Finset.inter_subset_left
          have hXeq : X = {0, 1, 2} :=
            (Finset.eq_of_subset_of_card_le hsub
              (by
                have : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by decide
                omega)).symm
          rw [hXeq, hc]
          have hinter : (({0, 1, 2} : Finset (Fin 6)) ∩ {0, 1, 3}).card = 2 := by decide
          omega
  have hle : jansenNum 6 1 ≤ 2 := Nat.sInf_le ⟨S, hS⟩
  refine ⟨hle, ?_⟩
  have hleR : (jansenNum 6 1 : ℝ) ≤ 2 := by exact_mod_cast hle
  linarith

/-- **Theorem 6, Part 1 (even-sized sets, sharp repair matching the paper's proof)**
(`paper.md:80, 310-313`):
If `p` is prime, `1 ≤ τ`, and `S : Fin k → Finset (Fin (2 * p))` is a `τ`-balancing set family
in which every `S i` has even cardinality, then `2 * p / (4 * τ - 2) ≤ k`. -/
theorem theorem6_part1_even_sets {p τ k : ℕ} (hp : p.Prime) (hτ : 1 ≤ τ)
    (S : Fin k → Finset (Fin (2 * p))) (hS : IsTauBalancingFamily (2 * p) τ S)
    (heven_S : ∀ i : Fin k, Even (S i).card) :
    (2 * (p : ℝ)) / (4 * (τ : ℝ) - 2) ≤ (k : ℝ) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hmu : largestPrimeLe ((2 * p) / 2) = p := by
    rw [Nat.mul_div_cancel_left p (by omega : 0 < 2)]
    exact largestPrimeLe_of_prime hp
  let T : Fin k → Finset ℕ := fun i =>
    (Finset.range p).filter (fun t =>
      (S i).card < 2 * t + 2 * τ ∧ 2 * t < (S i).card + 2 * τ)
  have hT_range : ∀ i : Fin k, ∀ t ∈ T i, 1 ≤ t ∧ t < largestPrimeLe ((2 * p) / 2) := by
    intro i t ht
    rw [hmu]
    simp only [T, Finset.mem_filter, Finset.mem_range] at ht
    have hlo := (hS.1 i).1
    omega
  have hR_card : (∅ : Finset (Fin (2 * p))).card = 2 * p - 2 * largestPrimeLe ((2 * p) / 2) := by
    rw [hmu]; simp
  have hSR : ∀ i : Fin k, ∀ t ∈ T i, (S i ∩ (∅ : Finset (Fin (2 * p)))).card < t := by
    intro i t ht
    have h1 := (hT_range i t ht).1
    simp; omega
  have hcov : ∀ X : Finset (Fin (2 * p)), X.card = (2 * p) / 2 →
      ∃ i : Fin k, (X ∩ S i).card ∈ T i := by
    intro X hX
    have h2X : 2 * X.card = 2 * p := by omega
    obtain ⟨i, hlo, hhi⟩ := hS.2 X h2X
    refine ⟨i, ?_⟩
    simp only [T, Finset.mem_filter, Finset.mem_range]
    have hhi_S := (hS.1 i).2
    exact ⟨by omega, hlo, hhi⟩
  have hp_le := lemma17_general_degree_lower_bound ⟨p, by omega⟩ (by omega)
    S T hT_range ∅ hR_card hSR hcov
  rw [hmu] at hp_le
  have hT_card : ∀ i : Fin k, (T i).card ≤ 2 * τ - 1 := by
    intro i
    rcases heven_S i with ⟨m, hm⟩
    have hsub : T i ⊆ Finset.Ico (m + 1 - τ) (m + τ) := by
      intro t ht
      simp only [T, Finset.mem_filter, Finset.mem_range] at ht
      rw [Finset.mem_Ico]
      have hlo := (hS.1 i).1
      omega
    calc (T i).card ≤ (Finset.Ico (m + 1 - τ) (m + τ)).card := Finset.card_le_card hsub
      _ = (m + τ) - (m + 1 - τ) := Nat.card_Ico _ _
      _ = 2 * τ - 1 := by
        have hlo := (hS.1 i).1
        omega
  have hsum_le : ∑ i : Fin k, (T i).card ≤ k * (2 * τ - 1) := by
    calc ∑ i : Fin k, (T i).card
        ≤ ∑ _i : Fin k, (2 * τ - 1) := Finset.sum_le_sum fun i _ => hT_card i
      _ = k * (2 * τ - 1) := by simp
  have hnat : p ≤ k * (2 * τ - 1) := hp_le.trans hsum_le
  have hdenom : (0 : ℝ) < 4 * (τ : ℝ) - 2 := by
    have : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
    linarith
  rw [div_le_iff₀ hdenom]
  have hnatR : (p : ℝ) ≤ (k : ℝ) * (2 * (τ : ℝ) - 1) := by
    have hsub : ((2 * τ - 1 : ℕ) : ℝ) = 2 * (τ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h1 : (p : ℝ) ≤ (k : ℝ) * ((2 * τ - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [hsub] at h1; linarith
  linarith

/-- **Theorem 6, Part 1 (unrestricted Definition 15, allowing odd-sized sets)**:
If `p` is prime, `1 ≤ τ`, and `4 * τ ≤ 2 * p`, then `2 * p / (4 * τ) ≤ J(2 * p, τ)`
(tight at `p = 3, τ = 1` where `J(6, 1) = 2 = ⌈6 / 4⌉`). -/
theorem theorem6_part1_general {p τ : ℕ} (hp : p.Prime) (hτ : 1 ≤ τ) (h4τ : 4 * τ ≤ 2 * p) :
    (2 * (p : ℝ)) / (4 * (τ : ℝ)) ≤ (jansenNum (2 * p) τ : ℝ) := by
  have hne :
      {k : ℕ | ∃ S : Fin k → Finset (Fin (2 * p)), IsTauBalancingFamily (2 * p) τ S}.Nonempty := by
    obtain ⟨k, S, hS⟩ := exists_tauBalancingFamily hτ h4τ
    exact ⟨k, S, hS⟩
  rcases Nat.sInf_mem hne with ⟨S, hS⟩
  set k := jansenNum (2 * p) τ
  have hp2 : 2 ≤ p := hp.two_le
  have hmu : largestPrimeLe ((2 * p) / 2) = p := by
    rw [Nat.mul_div_cancel_left p (by omega : 0 < 2)]
    exact largestPrimeLe_of_prime hp
  let T : Fin k → Finset ℕ := fun i =>
    (Finset.range p).filter (fun t =>
      (S i).card < 2 * t + 2 * τ ∧ 2 * t < (S i).card + 2 * τ)
  have hT_range : ∀ i : Fin k, ∀ t ∈ T i, 1 ≤ t ∧ t < largestPrimeLe ((2 * p) / 2) := by
    intro i t ht
    rw [hmu]
    simp only [T, Finset.mem_filter, Finset.mem_range] at ht
    have hlo := (hS.1 i).1
    omega
  have hR_card : (∅ : Finset (Fin (2 * p))).card = 2 * p - 2 * largestPrimeLe ((2 * p) / 2) := by
    rw [hmu]; simp
  have hSR : ∀ i : Fin k, ∀ t ∈ T i, (S i ∩ (∅ : Finset (Fin (2 * p)))).card < t := by
    intro i t ht
    have h1 := (hT_range i t ht).1
    simp; omega
  have hcov : ∀ X : Finset (Fin (2 * p)), X.card = (2 * p) / 2 →
      ∃ i : Fin k, (X ∩ S i).card ∈ T i := by
    intro X hX
    have h2X : 2 * X.card = 2 * p := by omega
    obtain ⟨i, hlo, hhi⟩ := hS.2 X h2X
    refine ⟨i, ?_⟩
    simp only [T, Finset.mem_filter, Finset.mem_range]
    have hhi_S := (hS.1 i).2
    exact ⟨by omega, hlo, hhi⟩
  have hp_le := lemma17_general_degree_lower_bound ⟨p, by omega⟩ (by omega)
    S T hT_range ∅ hR_card hSR hcov
  rw [hmu] at hp_le
  have hT_card : ∀ i : Fin k, (T i).card ≤ 2 * τ := by
    intro i
    have hlo := (hS.1 i).1
    let a := (S i).card / 2 + 1 - τ
    have hsub : T i ⊆ Finset.Ico a (a + 2 * τ) := by
      intro t ht
      simp only [T, Finset.mem_filter, Finset.mem_range] at ht
      rw [Finset.mem_Ico]
      dsimp [a]
      omega
    calc (T i).card ≤ (Finset.Ico a (a + 2 * τ)).card := Finset.card_le_card hsub
      _ = 2 * τ := by rw [Nat.card_Ico]; omega
  have hsum_le : ∑ i : Fin k, (T i).card ≤ k * (2 * τ) := by
    calc ∑ i : Fin k, (T i).card
        ≤ ∑ _i : Fin k, (2 * τ) := Finset.sum_le_sum fun i _ => hT_card i
      _ = k * (2 * τ) := by simp
  have hnat : p ≤ k * (2 * τ) := hp_le.trans hsum_le
  have hdenom : (0 : ℝ) < 4 * (τ : ℝ) := by
    have : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
    linarith
  rw [div_le_iff₀ hdenom]
  have hnatR : (p : ℝ) ≤ (k : ℝ) * (2 * (τ : ℝ)) := by exact_mod_cast hnat
  linarith

/-- **Claim 19 (unconditional sharp form)** (`paper.md:316`):
Given `1 ≤ τ`, `S : Fin k → Finset (Fin n)` with `2 * τ ≤ |S i|` for all `i`,
`7 * τ * k ≤ n`, and `448 * m ≤ n`, there exists `R ⊆ Fin n` of size `m` such that
`2 * |S i ∩ R| + 2 * τ ≤ |S i|` for every `i : Fin k`. -/
theorem claim19_exists_avoiding_set {n τ k m : ℕ} (hτ : 1 ≤ τ)
    (S : Fin k → Finset (Fin n)) (hS_lo : ∀ i, 2 * τ ≤ (S i).card)
    (hk : 7 * τ * k ≤ n) (hm : 448 * m ≤ n) :
    ∃ R : Finset (Fin n), R.card = m ∧
      ∀ i : Fin k, 2 * (S i ∩ R).card + 2 * τ ≤ (S i).card := by
  let I_small : Finset (Fin k) := Finset.univ.filter (fun i => (S i).card ≤ 6 * τ)
  let I_big : Finset (Fin k) := Finset.univ.filter (fun i => 6 * τ < (S i).card)
  let V₀ : Finset (Fin n) := Finset.univ \ I_small.biUnion S
  have hU_card : (I_small.biUnion S).card ≤ 6 * τ * k := by
    calc (I_small.biUnion S).card
        ≤ ∑ i ∈ I_small, (S i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ I_small, (6 * τ) := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ = 6 * τ * I_small.card := by simp [mul_comm]
      _ ≤ 6 * τ * k := Nat.mul_le_mul_left (6 * τ) (by simpa using Finset.card_le_univ I_small)
  have hV₀_ge : n ≤ 7 * V₀.card := by
    have hV₀ : V₀.card = n - (I_small.biUnion S).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have h67 : 7 * (6 * τ * k) = 6 * (7 * τ * k) := by ring
    omega
  let d : Fin k → ℕ := fun i => (S i).card / 2 - τ + 1
  have hd_ge3 : ∀ i ∈ I_big, 3 ≤ d i := fun i hi => by
    have := (Finset.mem_filter.mp hi).2; dsimp [d]; omega
  let q : ℝ := 1 / 32
  obtain ⟨R', hR'_sub, hR'_avoid, hR'_card⟩ :=
    exists_subset_avoiding_large_intersections V₀ I_big S d
      (fun i hi => le_trans (by omega) (hd_ge3 i hi)) (q := q)
      (by norm_num [q]) (by norm_num [q])
  have hchoose_le : ∀ i ∈ I_big,
      (((S i ∩ V₀).card.choose (d i) : ℕ) : ℝ) * q ^ (d i) ≤ 1 / 64 := by
    intro i hi
    have hbig : 6 * τ < (S i).card := (Finset.mem_filter.mp hi).2
    have hdi3 : 3 ≤ d i := hd_ge3 i hi
    have hSle : (S i ∩ V₀).card ≤ 3 * d i := by
      have h1 : (S i ∩ V₀).card ≤ (S i).card := Finset.card_le_card Finset.inter_subset_left
      dsimp [d]; omega
    have hch : (S i ∩ V₀).card.choose (d i) ≤ 8 ^ (d i) := by
      calc (S i ∩ V₀).card.choose (d i)
          ≤ (3 * d i).choose (d i) := Nat.choose_le_choose (d i) hSle
        _ ≤ 2 ^ (3 * d i) := Nat.choose_le_two_pow _ _
        _ = (2 ^ 3) ^ (d i) := by rw [pow_mul]
        _ = 8 ^ (d i) := by norm_num
    have hchR : (((S i ∩ V₀).card.choose (d i) : ℕ) : ℝ) ≤ (8 : ℝ) ^ (d i) := by
      exact_mod_cast hch
    calc (((S i ∩ V₀).card.choose (d i) : ℕ) : ℝ) * q ^ (d i)
        ≤ (8 : ℝ) ^ (d i) * q ^ (d i) :=
          mul_le_mul_of_nonneg_right hchR (pow_nonneg (by norm_num) _)
      _ = (8 * q) ^ (d i) := (mul_pow 8 q (d i)).symm
      _ ≤ (8 * q) ^ 3 := pow_le_pow_of_le_one (by norm_num [q]) (by norm_num [q]) hdi3
      _ = 1 / 64 := by norm_num [q]
  have hsum_le : ∑ i ∈ I_big, (((S i ∩ V₀).card.choose (d i) : ℕ) : ℝ) * q ^ (d i) ≤
      (k : ℝ) / 64 := by
    calc ∑ i ∈ I_big, (((S i ∩ V₀).card.choose (d i) : ℕ) : ℝ) * q ^ (d i)
        ≤ ∑ _i ∈ I_big, (1 / 64 : ℝ) := Finset.sum_le_sum hchoose_le
      _ = (I_big.card : ℝ) / 64 := by simp [div_eq_mul_inv]
      _ ≤ (k : ℝ) / 64 := by
          have : (I_big.card : ℝ) ≤ (k : ℝ) := by
            exact_mod_cast (by simpa using Finset.card_le_univ I_big)
          linarith
  have hm_le_R' : m ≤ R'.card := by
    have hk_le_n : 7 * k ≤ n := by
      have : 7 * 1 * k ≤ 7 * τ * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 7 hτ)
      omega
    have hkR : (7 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le_n
    have hV₀R : (n : ℝ) ≤ 7 * (V₀.card : ℝ) := by exact_mod_cast hV₀_ge
    have hmR : 448 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
    have hR'R : (m : ℝ) ≤ (R'.card : ℝ) := by
      dsimp only [q] at hR'_card
      linarith
    exact_mod_cast hR'R
  obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq hm_le_R'
  refine ⟨R, hR_card, fun i => ?_⟩
  by_cases hi : (S i).card ≤ 6 * τ
  · have hdisj : Disjoint (S i) R := by
      rw [Finset.disjoint_left]
      intro a ha haR
      have haV₀ : a ∈ V₀ := hR'_sub (hR_sub haR)
      have haU : a ∈ I_small.biUnion S :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, ha⟩
      exact (Finset.mem_sdiff.mp haV₀).2 haU
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty]
    have := hS_lo i
    omega
  · have hi_big : i ∈ I_big := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
    have hlt := hR'_avoid i hi_big
    have hle : (S i ∩ R).card ≤ (S i ∩ R').card :=
      Finset.card_le_card (Finset.inter_subset_inter_left hR_sub)
    dsimp [d] at hlt
    omega

/-- **Theorem 6, Part 2 (unconditional strengthened form)**
(`paper.md:81, 317-330`):
There exists `N` such that for every even `n ≥ N` and every positive `τ` with `4 * τ ≤ n`,
`n / (7 * τ) ≤ J(n, τ)` (which in particular implies `(n - O(n^{0.98})) / (7 * τ) ≤ J(n, τ)`
with zero additive error term). -/
theorem theorem6_part2_jansenNum_lower_bound :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ∀ τ : ℕ, 1 ≤ τ → 4 * τ ≤ n →
      (n : ℝ) / (7 * (τ : ℝ)) ≤ (jansenNum n τ : ℝ) := by
  obtain ⟨M, hM⟩ := eventually_largestPrimeLe_ge (ε := 1 / 448) (by norm_num)
  refine ⟨max 20 (2 * M), fun n hn heven τ hτ h4τ => ?_⟩
  have hn20 : 20 ≤ n := le_trans (le_max_left _ _) hn
  have hM_half : M ≤ n / 2 := by have := le_trans (le_max_right _ _) hn; omega
  have hp_ge := hM (n / 2) hM_half
  let p := largestPrimeLe (n / 2)
  have h2p_le : 2 * p ≤ n := by have := largestPrimeLe_le (n / 2); omega
  have hcast_half : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
    rcases heven with ⟨m, rfl⟩
    have : (m + m) / 2 = m := by omega
    rw [this]; push_cast; ring
  rw [hcast_half] at hp_ge
  have hm_bound : 448 * (n - 2 * p) ≤ n := by
    have h1 : (448 : ℝ) * ((n - 2 * p : ℕ) : ℝ) ≤ (n : ℝ) := by
      rw [Nat.cast_sub h2p_le]; push_cast; linarith
    exact_mod_cast h1
  have hp_big : 447 * n ≤ 896 * p := by
    have : (447 : ℝ) * (n : ℝ) ≤ 896 * (p : ℝ) := by linarith
    exact_mod_cast this
  have hne : {k : ℕ | ∃ S : Fin k → Finset (Fin n), IsTauBalancingFamily n τ S}.Nonempty := by
    obtain ⟨k, S, hS⟩ := exists_tauBalancingFamily hτ h4τ
    exact ⟨k, S, hS⟩
  rcases Nat.sInf_mem hne with ⟨S₀, hS₀⟩
  set k := jansenNum n τ
  obtain ⟨S, hS, hS_half⟩ := isTauBalancingFamily_compl_half hS₀
  by_contra hlt
  push Not at hlt
  have h7τk_lt : 7 * τ * k < n := by
    have hτ_pos : (0 : ℝ) < 7 * (τ : ℝ) := by
      have : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
      linarith
    rw [lt_div_iff₀ hτ_pos] at hlt
    have : (7 * τ * k : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    obtain ⟨X, _, hX⟩ := Finset.exists_subset_card_eq
      (show n / 2 ≤ (Finset.univ : Finset (Fin n)).card by simp; omega)
    rcases heven with ⟨m, rfl⟩
    obtain ⟨i, _⟩ := hS.2 X (by omega)
    exact Fin.elim0 (hk_eq ▸ i)
  have h7τ_lt : 7 * τ < n := by
    have : 7 * τ * 1 ≤ 7 * τ * k := Nat.mul_le_mul_left (7 * τ) hk1
    omega
  obtain ⟨R, hR_card, hSR⟩ :=
    claim19_exists_avoiding_set hτ S (fun i => (hS.1 i).1) h7τk_lt.le hm_bound
  let T : Fin k → Finset ℕ := fun i =>
    (Finset.range p).filter (fun t =>
      (S i).card < 2 * t + 2 * τ ∧ 2 * t < (S i).card + 2 * τ)
  have hT_range : ∀ i : Fin k, ∀ t ∈ T i, 1 ≤ t ∧ t < p := by
    intro i t ht
    simp only [T, Finset.mem_filter, Finset.mem_range] at ht
    have hlo := (hS.1 i).1
    omega
  have hSR_T : ∀ i : Fin k, ∀ t ∈ T i, (S i ∩ R).card < t := by
    intro i t ht
    simp only [T, Finset.mem_filter, Finset.mem_range] at ht
    have := hSR i
    omega
  have hcov : ∀ X : Finset (Fin n), X.card = n / 2 → ∃ i : Fin k, (X ∩ S i).card ∈ T i := by
    intro X hX
    have h2X : 2 * X.card = n := by rcases heven with ⟨m, rfl⟩; omega
    obtain ⟨i, hlo, hhi⟩ := hS.2 X h2X
    refine ⟨i, ?_⟩
    simp only [T, Finset.mem_filter, Finset.mem_range]
    have hSi := hS_half i
    -- `2 * |X ∩ S i| < n / 2 + 2 * τ < n / 2 + 2 * n / 7 = 11 * n / 14`, so `|X ∩ S i| < p`
    exact ⟨by omega, hlo, hhi⟩
  have hp_le :=
    lemma17_general_degree_lower_bound heven (by omega) S T hT_range R hR_card hSR_T hcov
  have hT_card : ∀ i : Fin k, (T i).card ≤ 2 * τ := by
    intro i
    have hlo := (hS.1 i).1
    let a := (S i).card / 2 + 1 - τ
    have hsub : T i ⊆ Finset.Ico a (a + 2 * τ) := by
      intro t ht
      simp only [T, Finset.mem_filter, Finset.mem_range] at ht
      rw [Finset.mem_Ico]
      dsimp [a]
      omega
    calc (T i).card ≤ (Finset.Ico a (a + 2 * τ)).card := Finset.card_le_card hsub
      _ = 2 * τ := by rw [Nat.card_Ico]; omega
  have hsum_le : ∑ i : Fin k, (T i).card ≤ 2 * τ * k := by
    calc ∑ i : Fin k, (T i).card
        ≤ ∑ _i : Fin k, (2 * τ) := Finset.sum_le_sum fun i _ => hT_card i
      _ = 2 * τ * k := by simp [mul_comm]
  have hp_le_2τk : p ≤ 2 * τ * k := hp_le.trans hsum_le
  -- `447 * n ≤ 896 * p ≤ 896 * 2 * τ * k = 256 * (7 * τ * k) < 256 * n`, contradiction!
  have h896 : 896 * p ≤ 896 * (2 * τ * k) := Nat.mul_le_mul_left 896 hp_le_2τk
  have hring : 896 * (2 * τ * k) = 256 * (7 * τ * k) := by ring
  omega

end TauBalancingAndTheorem6

end Papers.lipics_icalp_2019_72

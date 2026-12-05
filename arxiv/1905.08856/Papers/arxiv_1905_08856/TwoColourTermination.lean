module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne-Laure Ehresmann, Manuel Lafond, Lata
   Narayanan, Jaroslav Opatrny, "Distributed Pattern Formation in a Ring", arXiv:1905.08856,
   https://arxiv.org/abs/1905.08856. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1905_08856.TwoColourInvariants
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blue-Agent Displacement, Distance Potential, and Termination (Section 2.1 and Section 2.3)

Formalizes the destination block, displacement, and configuration distance $d(\mathcal{C})$
(Section 2.1), Lemma 2.5, Lemma 2.6 ( for
both even $k$ and odd $k$ from Section 2.3 ), the general excess-$d$
termination engine (`cappedRunFrom_terminates_excess`), and Theorem 2.1 (
for both even $k$ and odd $k$).

## Main definitions

- `destBlock`: destination block of the `i`-th blue agent.
- `bluePositions`, `bluePosAt`, `blueBlockAt`: sorted blue-agent positions and block indices.
- `displacement`, `configDist`: individual blue-agent displacement and configuration distance
  $d(\mathcal{C})$.

## Main results

- `displacement_nonneg`: under `HasNonNegSuffix hk nb C 0`, every blue agent has non-negative
  displacement.
- `configDist_eq_suffixPotential`: exact algebraic identity $d(\mathcal{C}) = \sum_{j=1}^{k-1}
  y(\mathcal{C}, j, k - j)$ on valid configurations.
- `lemma_potential_properties`: Lemma 2.5.
- `lemma_displ`, `lemma_displ_odd`: Lemma 2.6 and Section 2.3 odd-$k$
  3-round decrease.
- `cappedRunFrom_terminates_excess`: general excess-$d$ termination engine for arbitrary cap.
- `theorem_termination`, `theorem_termination_odd`: Theorem 2.1 for
  even $k$ and arbitrary (including odd) $k$.
-/

public section

namespace Papers.arxiv_1905_08856

/-! ### Destination block, blue-agent positions, displacement, and distance $d(\mathcal{C})$ -/

/-- Destination block of the `i`-th blue agent (0-indexed from left to right starting at block 0):
the smallest block `ℓ < k` whose cumulative desired blue count `∑_{m ≤ ℓ} nb m` exceeds `i`. -/
def destBlock {k : ℕ} (nb : Fin k → ℕ) (i : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k)).filter fun ℓ : Fin k ↦
    ∑ m : Fin k with m.val < ℓ.val, nb m ≤ i).card - 1

/-- Linear clockwise order on ring positions `Fin k × Fin p`. -/
def ringIdxLe {k p : ℕ} (u v : Fin k × Fin p) : Prop :=
  ringIdx u ≤ ringIdx v

instance instDecidableRelRingIdxLe {k p : ℕ} : DecidableRel (@ringIdxLe k p) :=
  fun u v ↦ inferInstanceAs (Decidable (ringIdx u ≤ ringIdx v))

theorem ringIdx_injective {k p : ℕ} : Function.Injective (@ringIdx k p) := by
  intro u v heq
  have h1 := u.2.isLt
  have h2 := v.2.isLt
  rw [ringIdx_eq, ringIdx_eq] at heq
  have hq : u.1.val = v.1.val := by
    have hd1 : (u.1.val * p + u.2.val) / p = u.1.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h1, Nat.add_zero]
    have hd2 : (v.1.val * p + v.2.val) / p = v.1.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2, Nat.add_zero]
    rw [← hd1, ← hd2, heq]
  have hr : u.2.val = v.2.val := by rw [hq] at heq; omega
  exact Prod.ext (Fin.ext hq) (Fin.ext hr)

local instance instAntisymmRingIdxLe {k p : ℕ} : Std.Antisymm (@ringIdxLe k p) where
  antisymm _ _ h1 h2 := ringIdx_injective (le_antisymm h1 h2)

local instance instTotalRingIdxLe {k p : ℕ} : Std.Total (@ringIdxLe k p) where
  total u v := le_total (ringIdx u) (ringIdx v)

local instance instTransRingIdxLe {k p : ℕ} : IsTrans (Fin k × Fin p) (@ringIdxLe k p) where
  trans _ _ _ := le_trans

/-- Sorted list of all ring positions `(j, s)` occupied by blue agents in configuration `C`,
in strictly increasing `ringIdx` order. -/
def bluePositions {k p : ℕ} (C : Config k p TwoColour) : List (Fin k × Fin p) :=
  (Finset.univ.filter fun pos : Fin k × Fin p ↦ C pos.1 pos.2 = TwoColour.blue).sort
    (@ringIdxLe k p)

theorem bluePositions_length {k p : ℕ} (C : Config k p TwoColour) :
    (bluePositions C).length = totalBlue C := by
  unfold bluePositions
  rw [Finset.length_sort]
  exact (totalBlue_eq_card_prod C).symm

/-- Position of the `i`-th blue agent (0-indexed from left to right) in configuration `C`. -/
def bluePosAt {k p : ℕ} (C : Config k p TwoColour) (i : Fin (totalBlue C)) : Fin k × Fin p :=
  (bluePositions C)[i.val]'(by rw [bluePositions_length]; exact i.isLt)

/-- Block containing the `i`-th blue agent (0-indexed from left to right) in configuration `C`. -/
def blueBlockAt {k p : ℕ} (C : Config k p TwoColour) (i : Fin (totalBlue C)) : Fin k :=
  (bluePosAt C i).1

/-- Displacement of the `i`-th blue agent in configuration `C`:
its current block index minus its destination block index. -/
def displacement {k p : ℕ} (nb : Fin k → ℕ) (C : Config k p TwoColour)
    (i : Fin (totalBlue C)) : ℤ :=
  ((blueBlockAt C i).val : ℤ) - (destBlock nb i.val : ℤ)

/-- Distance $d(\mathcal{C})$ of a configuration `C`: sum of displacements of all blue agents. -/
def configDist {k p : ℕ} (nb : Fin k → ℕ) (C : Config k p TwoColour) : ℤ :=
  ∑ i : Fin (totalBlue C), displacement nb C i

theorem blueBlockAt_eq_fst {k p : ℕ} (C : Config k p TwoColour) (i : Fin (totalBlue C)) :
    blueBlockAt C i = (bluePosAt C i).1 := by rfl

theorem displacement_eq {k p : ℕ} (nb : Fin k → ℕ) (C : Config k p TwoColour)
    (i : Fin (totalBlue C)) :
    displacement nb C i = ((blueBlockAt C i).val : ℤ) - (destBlock nb i.val : ℤ) := by rfl

theorem configDist_eq_sum {k p : ℕ} (nb : Fin k → ℕ) (C : Config k p TwoColour) :
    configDist nb C = ∑ i : Fin (totalBlue C), displacement nb C i := by rfl

theorem bluePosAt_is_blue {k p : ℕ} (C : Config k p TwoColour) (i : Fin (totalBlue C)) :
    C (bluePosAt C i).1 (bluePosAt C i).2 = TwoColour.blue := by
  have hmem : bluePosAt C i ∈ bluePositions C := List.getElem_mem _
  unfold bluePositions at hmem
  rw [Finset.mem_sort, Finset.mem_filter] at hmem
  exact hmem.2

theorem bluePosAt_strictMono_ringIdx {k p : ℕ} (C : Config k p TwoColour)
    {i₁ i₂ : Fin (totalBlue C)} (hlt : i₁ < i₂) :
    ringIdx (bluePosAt C i₁) < ringIdx (bluePosAt C i₂) := by
  have hle : ringIdx (bluePosAt C i₁) ≤ ringIdx (bluePosAt C i₂) := by
    have hsort : (bluePositions C).Pairwise (@ringIdxLe k p) := by
      unfold bluePositions
      exact Finset.pairwise_sort _ _
    exact List.pairwise_iff_getElem.mp hsort i₁.val i₂.val
      (by rw [bluePositions_length]; exact i₁.isLt)
      (by rw [bluePositions_length]; exact i₂.isLt) hlt
  have hnd : (bluePositions C).Nodup := by
    unfold bluePositions
    exact Finset.sort_nodup _ _
  have hne : bluePosAt C i₁ ≠ bluePosAt C i₂ := by
    intro heq
    have hidx : (⟨i₁.val, by rw [bluePositions_length]; exact i₁.isLt⟩ :
        Fin (bluePositions C).length) =
        ⟨i₂.val, by rw [bluePositions_length]; exact i₂.isLt⟩ :=
      List.nodup_iff_injective_getElem.mp hnd heq
    have hval := congrArg Fin.val hidx
    exact ne_of_lt hlt (Fin.ext hval)
  have hring_ne : ringIdx (bluePosAt C i₁) ≠ ringIdx (bluePosAt C i₂) :=
    fun h ↦ hne (ringIdx_injective h)
  omega

theorem blueBlockAt_mono {k p : ℕ} (C : Config k p TwoColour)
    {i₁ i₂ : Fin (totalBlue C)} (hle : i₁ ≤ i₂) :
    (blueBlockAt C i₁).val ≤ (blueBlockAt C i₂).val := by
  by_cases heq : i₁ = i₂
  · rw [heq]
  · have hlt := bluePosAt_strictMono_ringIdx C (lt_of_le_of_ne hle heq)
    rw [ringIdx_lt_iff] at hlt
    rcases hlt with h | ⟨h, _⟩
    · exact le_of_lt h
    · exact le_of_eq (congrArg Fin.val h)

theorem bluePosAt_bijective_blue {k p : ℕ} (C : Config k p TwoColour) (pos : Fin k × Fin p)
    (hblue : C pos.1 pos.2 = TwoColour.blue) :
    ∃! i : Fin (totalBlue C), bluePosAt C i = pos := by
  have hmem : pos ∈ bluePositions C := by
    unfold bluePositions
    rw [Finset.mem_sort, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hblue⟩
  obtain ⟨idx, hidx_lt, hget⟩ := List.mem_iff_getElem.mp hmem
  have hidx_lt' : idx < totalBlue C := by rwa [bluePositions_length] at hidx_lt
  have hpos_idx : bluePosAt C ⟨idx, hidx_lt'⟩ = pos := hget
  refine ⟨⟨idx, hidx_lt'⟩, hpos_idx, fun j hj ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := bluePosAt_strictMono_ringIdx C hlt
    rw [hj, hpos_idx] at this; omega
  · have := bluePosAt_strictMono_ringIdx C hgt
    rw [hj, hpos_idx] at this; omega

theorem card_blueBlockAt_eq {k p : ℕ} (C : Config k p TwoColour) (j : Fin k) :
    (Finset.univ.filter fun i : Fin (totalBlue C) ↦ blueBlockAt C i = j).card =
      blueCount (C j) := by
  rw [blueCount_eq_card]
  refine Finset.card_bij (fun i _ ↦ (bluePosAt C i).2) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hblue := bluePosAt_is_blue C i
    rwa [show (bluePosAt C i).1 = j from hi] at hblue
  · intro i₁ hi₁ i₂ hi₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    have hpos : bluePosAt C i₁ = bluePosAt C i₂ :=
      Prod.ext (hi₁.trans hi₂.symm) h
    obtain ⟨i₀, _, huniq⟩ := bluePosAt_bijective_blue C (bluePosAt C i₁) (bluePosAt_is_blue C i₁)
    exact (huniq i₁ rfl).trans (huniq i₂ hpos.symm).symm
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨i, hi, _⟩ := bluePosAt_bijective_blue C (j, s) hs
    refine ⟨i, ?_, by rw [hi]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [blueBlockAt_eq_fst, hi]

theorem destBlock_spec {k : ℕ} {nb : Fin k → ℕ} {i : ℕ} (hi : i < ∑ j : Fin k, nb j) :
    destBlock nb i < k ∧
      (∑ m : Fin k with m.val < destBlock nb i, nb m) ≤ i ∧
        i < ∑ m : Fin k with m.val ≤ destBlock nb i, nb m := by
  have hk : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    simp at hi
  let S : Finset (Fin k) := Finset.univ.filter fun ℓ : Fin k ↦
    ∑ m : Fin k with m.val < ℓ.val, nb m ≤ i
  have h0_mem : (⟨0, hk⟩ : Fin k) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hempty : (Finset.univ.filter fun m : Fin k ↦ m.val < 0) = ∅ := by ext m; simp
    rw [hempty, Finset.sum_empty]
    omega
  have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨⟨0, hk⟩, h0_mem⟩
  have hS_le : S.card ≤ k := by
    calc S.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
      _ = k := by simp
  have hdown : ∀ a b : Fin k, a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact le_trans (Finset.sum_le_sum_of_subset fun m hm ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      exact lt_of_lt_of_le hm hab) hb
  have hS_eq : S = Finset.univ.filter fun ℓ : Fin k ↦ ℓ.val < S.card := by
    have hsub : S ⊆ Finset.univ.filter fun ℓ : Fin k ↦ ℓ.val < S.card := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hinc : (Finset.univ.filter fun a : Fin k ↦ a.val ≤ x.val) ⊆ S := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact hdown a x ha hx
      have hcard := Finset.card_le_card hinc
      have hxcard : (Finset.univ.filter fun a : Fin k ↦ a.val ≤ x.val).card = x.val + 1 := by
        have hbij : (Finset.univ.filter fun a : Fin k ↦ a.val ≤ x.val).card =
            (Finset.range (x.val + 1)).card := by
          refine Finset.card_bij (fun a _ ↦ a.val) ?_ ?_ ?_
          · intro a ha; simp_all [Nat.lt_succ_iff]
          · intro _ _ _ _ h; exact Fin.ext h
          · intro m hm
            have hm' : m ≤ x.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            exact ⟨⟨m, lt_of_le_of_lt hm' x.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
        rw [hbij, Finset.card_range]
      omega
    have hcard_eq : S.card = (Finset.univ.filter fun ℓ : Fin k ↦ ℓ.val < S.card).card := by
      have hbij : (Finset.univ.filter fun ℓ : Fin k ↦ ℓ.val < S.card).card =
          (Finset.range S.card).card := by
        refine Finset.card_bij (fun a _ ↦ a.val) ?_ ?_ ?_
        · intro a ha; simp_all
        · intro _ _ _ _ h; exact Fin.ext h
        · intro m hm
          have hm' : m < S.card := Finset.mem_range.mp hm
          exact ⟨⟨m, lt_of_lt_of_le hm' hS_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
      rw [hbij, Finset.card_range]
    exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
  have hd_eq : destBlock nb i = S.card - 1 := rfl
  refine ⟨by omega, ?_, ?_⟩
  · have hmem : (⟨destBlock nb i, by omega⟩ : Fin k) ∈ S := by
      have : (⟨destBlock nb i, by omega⟩ : Fin k) ∈
          Finset.univ.filter fun ℓ : Fin k ↦ ℓ.val < S.card := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rwa [hS_eq]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem
  · by_cases htop : S.card = k
    · have huniv : (Finset.univ.filter fun m : Fin k ↦ m.val ≤ destBlock nb i) = Finset.univ := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hd_eq, htop]
        have := m.isLt; omega
      rw [huniv]
      exact hi
    · have hnot : (⟨S.card, by omega⟩ : Fin k) ∉ S := by
        intro hm
        have hm' : (⟨S.card, by omega⟩ : Fin k) ∈
            Finset.univ.filter fun ℓ : Fin k ↦ ℓ.val < S.card := by
          rwa [← hS_eq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm'
        omega
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      have hfeq : (Finset.univ.filter fun m : Fin k ↦ m.val ≤ destBlock nb i) =
          (Finset.univ.filter fun m : Fin k ↦ m.val < S.card) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hd_eq]; omega
      rw [hfeq]
      exact hnot

theorem destBlock_eq_iff {k : ℕ} {nb : Fin k → ℕ} {i : ℕ} (hi : i < ∑ j : Fin k, nb j)
    (ℓ : Fin k) :
    destBlock nb i = ℓ.val ↔
      (∑ m : Fin k with m.val < ℓ.val, nb m) ≤ i ∧
        i < ∑ m : Fin k with m.val ≤ ℓ.val, nb m := by
  obtain ⟨hlt, hlo, hhi⟩ := destBlock_spec hi
  constructor
  · intro h; rw [← h]; exact ⟨hlo, hhi⟩
  · rintro ⟨h1, h2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · have hsub : (Finset.univ.filter fun m : Fin k ↦ m.val ≤ destBlock nb i) ⊆
          (Finset.univ.filter fun m : Fin k ↦ m.val < ℓ.val) := by
        intro m hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢; omega
      have hsum_le := Finset.sum_le_sum_of_subset (f := nb) hsub
      omega
    · have hsub : (Finset.univ.filter fun m : Fin k ↦ m.val ≤ ℓ.val) ⊆
          (Finset.univ.filter fun m : Fin k ↦ m.val < destBlock nb i) := by
        intro m hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢; omega
      have hsum_le := Finset.sum_le_sum_of_subset (f := nb) hsub
      omega

theorem destBlock_mono {k : ℕ} {nb : Fin k → ℕ} {i₁ i₂ : ℕ}
    (hle : i₁ ≤ i₂) (hi₂ : i₂ < ∑ j : Fin k, nb j) :
    destBlock nb i₁ ≤ destBlock nb i₂ := by
  obtain ⟨_, hlo₁, _⟩ := destBlock_spec (lt_of_le_of_lt hle hi₂)
  obtain ⟨_, _, hhi₂⟩ := destBlock_spec hi₂
  by_contra hgt
  have hsub : (Finset.univ.filter fun m : Fin k ↦ m.val ≤ destBlock nb i₂) ⊆
      (Finset.univ.filter fun m : Fin k ↦ m.val < destBlock nb i₁) := by
    intro m hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢; omega
  have hsum_le := Finset.sum_le_sum_of_subset (f := nb) hsub
  omega

theorem card_destBlock_eq {k : ℕ} (nb : Fin k → ℕ) (ℓ : Fin k) :
    (Finset.univ.filter fun i : Fin (∑ j : Fin k, nb j) ↦ destBlock nb i.val = ℓ.val).card =
      nb ℓ := by
  set lo := ∑ m : Fin k with m.val < ℓ.val, nb m
  set hi := ∑ m : Fin k with m.val ≤ ℓ.val, nb m
  have hdiff : hi = lo + nb ℓ := by
    have hsplit : (Finset.univ.filter fun m : Fin k ↦ m.val ≤ ℓ.val) =
        insert ℓ (Finset.univ.filter fun m : Fin k ↦ m.val < ℓ.val) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        by_cases heq : m.val = ℓ.val
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr (by omega)
      · rintro (rfl | h) <;> omega
    have hnotmem : ℓ ∉ Finset.univ.filter (fun m : Fin k ↦ m.val < ℓ.val) := by simp
    simp only [hi, lo, hsplit, Finset.sum_insert hnotmem]
    omega
  have hhi_le : hi ≤ ∑ j : Fin k, nb j :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hbij : (Finset.univ.filter fun i : Fin (∑ j : Fin k, nb j) ↦
      destBlock nb i.val = ℓ.val).card = (Finset.range (nb ℓ)).card := by
    refine Finset.card_bij (fun i _ ↦ i.val - lo) ?_ ?_ ?_
    · intro i hi_mem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem
      have hspec := (destBlock_eq_iff i.isLt ℓ).mp hi_mem
      simp only [Finset.mem_range]
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have h1 := (destBlock_eq_iff i₁.isLt ℓ).mp hi₁
      have h2 := (destBlock_eq_iff i₂.isLt ℓ).mp hi₂
      exact Fin.ext (by omega)
    · intro s hs
      have hs_lt : s < nb ℓ := Finset.mem_range.mp hs
      refine ⟨⟨lo + s, by omega⟩, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [destBlock_eq_iff (by omega) ℓ]
      exact ⟨by omega, by omega⟩
  rw [hbij, Finset.card_range]

/-- Under `HasNonNegSuffix hk nb C 0`, every blue agent's displacement is non-negative:
its current block index is at least its destination block index. -/
theorem displacement_nonneg {k p : ℕ} {hk : 0 < k} {nb : Fin k → ℕ} {C : Config k p TwoColour}
    (hvalid : IsValidTwo nb C) (hinv : HasNonNegSuffix hk nb C 0)
    (i : Fin (totalBlue C)) :
    0 ≤ displacement nb C i := by
  unfold displacement
  suffices hle : destBlock nb i.val ≤ (blueBlockAt C i).val by omega
  by_contra hgt
  have htot := isValidTwo_totalBlue hvalid
  have hj_lt : (blueBlockAt C i).val + 1 < k := by
    obtain ⟨hd_lt, _, _⟩ := destBlock_spec (show i.val < ∑ j : Fin k, nb j by
      rw [← htot]; exact i.isLt)
    omega
  set J := (blueBlockAt C i).val + 1
  have hpref_nonpos : cumSurplus nb C ⟨0, hk⟩ J ≤ 0 :=
    (hasNonNegSuffix_bounds hinv (by omega) hj_lt).1
  have hpref_eq := cumSurplus_zero_start_eq_sum hk nb C (le_of_lt hj_lt)
  rw [hpref_eq] at hpref_nonpos
  have hsum_le : ∑ m : Fin k with m.val < J, blueCount (C m) ≤
      ∑ m : Fin k with m.val < J, nb m := by
    simp_rw [surplus_eq] at hpref_nonpos
    rw [Finset.sum_sub_distrib] at hpref_nonpos
    have h1 : (∑ m : Fin k with m.val < J, (blueCount (C m) : ℤ)) =
        ((∑ m : Fin k with m.val < J, blueCount (C m) : ℕ) : ℤ) := (Nat.cast_sum _ _).symm
    have h2 : (∑ m : Fin k with m.val < J, (nb m : ℤ)) =
        ((∑ m : Fin k with m.val < J, nb m : ℕ) : ℤ) := (Nat.cast_sum _ _).symm
    omega
  have hblue_ge : i.val + 1 ≤ ∑ m : Fin k with m.val < J, blueCount (C m) := by
    have hcard_eq : ∑ m : Fin k with m.val < J, blueCount (C m) =
        (Finset.univ.filter fun a : Fin (totalBlue C) ↦ (blueBlockAt C a).val < J).card := by
      have hbi : (Finset.univ.filter fun a : Fin (totalBlue C) ↦ (blueBlockAt C a).val < J) =
          (Finset.univ.filter fun m : Fin k ↦ m.val < J).biUnion
            (fun m ↦ Finset.univ.filter fun a : Fin (totalBlue C) ↦ blueBlockAt C a = m) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun h ↦ ⟨blueBlockAt C a, h, rfl⟩, fun ⟨m, hm, heq⟩ ↦ by rwa [heq]⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun m _ ↦ (card_blueBlockAt_eq C m).symm
      · intro m₁ _ m₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro a ha₁ ha₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
        exact hne (ha₁.symm.trans ha₂)
    rw [hcard_eq]
    have hsub : (Finset.univ.filter fun a : Fin (totalBlue C) ↦ a.val ≤ i.val) ⊆
        (Finset.univ.filter fun a : Fin (totalBlue C) ↦ (blueBlockAt C a).val < J) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      have hm := blueBlockAt_mono C (show a ≤ i from ha)
      omega
    have hcard_le := Finset.card_le_card hsub
    have hcard_i : (Finset.univ.filter fun a : Fin (totalBlue C) ↦ a.val ≤ i.val).card =
        i.val + 1 := by
      have hbij : (Finset.univ.filter fun a : Fin (totalBlue C) ↦ a.val ≤ i.val).card =
          (Finset.range (i.val + 1)).card := by
        refine Finset.card_bij (fun a _ ↦ a.val) ?_ ?_ ?_
        · intro a ha; simp_all [Nat.lt_succ_iff]
        · intro _ _ _ _ h; exact Fin.ext h
        · intro m hm
          have hm' : m ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          exact ⟨⟨m, lt_of_le_of_lt hm' i.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
      rw [hbij, Finset.card_range]
    omega
  have hreq_le : ∑ m : Fin k with m.val < J, nb m ≤ i.val := by
    obtain ⟨_, hlo, _⟩ := destBlock_spec
      (show i.val < ∑ j : Fin k, nb j by rw [← htot]; exact i.isLt)
    have hsub : (Finset.univ.filter fun m : Fin k ↦ m.val < J) ⊆
        (Finset.univ.filter fun m : Fin k ↦ m.val < destBlock nb i.val) := by
      intro m hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢; omega
    exact le_trans (Finset.sum_le_sum_of_subset hsub) hlo
  omega

/-- Exact identity between the sum of blue-agent displacements $d(\mathcal{C})$ and the
suffix-sum potential $\sum_{j=1}^{k-1} y(\mathcal{C}, j, k - j)$ on valid configurations. -/
theorem configDist_eq_suffixPotential {k p : ℕ} {nb : Fin k → ℕ} {C : Config k p TwoColour}
    (hvalid : IsValidTwo nb C) :
    configDist nb C = suffixPotential nb C := by
  have hsum_blue :
      (∑ i : Fin (totalBlue C), ((blueBlockAt C i).val : ℤ)) =
        ∑ j : Fin k, (j.val : ℤ) * (blueCount (C j) : ℤ) := by
    have hpart : (Finset.univ : Finset (Fin (totalBlue C))) =
        Finset.univ.biUnion
          (fun j : Fin k ↦ Finset.univ.filter fun i : Fin (totalBlue C) ↦ blueBlockAt C i = j) := by
      ext i; simp
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin (totalBlue C) ↦ blueBlockAt C i = j),
          ((blueBlockAt C i).val : ℤ) =
          ∑ _ ∈ Finset.univ.filter (fun i : Fin (totalBlue C) ↦ blueBlockAt C i = j),
            (j.val : ℤ) :=
        Finset.sum_congr rfl fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; rw [hi]
      rw [hcongr, Finset.sum_const, card_blueBlockAt_eq, nsmul_eq_mul, mul_comm]
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact hne (hi₁.symm.trans hi₂)
  have hsum_dest :
      (∑ i : Fin (totalBlue C), (destBlock nb i.val : ℤ)) =
        ∑ j : Fin k, (j.val : ℤ) * (nb j : ℤ) := by
    have htot := isValidTwo_totalBlue hvalid
    have hcast : (∑ i : Fin (totalBlue C), (destBlock nb i.val : ℤ)) =
        ∑ i : Fin (∑ j : Fin k, nb j), (destBlock nb i.val : ℤ) := by
      refine Finset.sum_bij (fun i _ ↦ (⟨i.val, by rw [← htot]; exact i.isLt⟩ :
          Fin (∑ j : Fin k, nb j)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ ↦ ⟨⟨i.val, by rw [htot]; exact i.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hcast]
    have hpart : (Finset.univ : Finset (Fin (∑ j : Fin k, nb j))) =
        Finset.univ.biUnion (fun ℓ : Fin k ↦
          Finset.univ.filter fun i : Fin (∑ j : Fin k, nb j) ↦ destBlock nb i.val = ℓ.val) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      obtain ⟨hlt, _, _⟩ := destBlock_spec i.isLt
      exact ⟨⟨destBlock nb i.val, hlt⟩, rfl⟩
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin (∑ j : Fin k, nb j) ↦
            destBlock nb i.val = ℓ.val), (destBlock nb i.val : ℤ) =
          ∑ _ ∈ Finset.univ.filter (fun i : Fin (∑ j : Fin k, nb j) ↦
            destBlock nb i.val = ℓ.val), (ℓ.val : ℤ) :=
        Finset.sum_congr rfl fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; rw [hi]
      rw [hcongr, Finset.sum_const, card_destBlock_eq, nsmul_eq_mul, mul_comm]
    · intro ℓ₁ _ ℓ₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact hne (Fin.ext (hi₁.symm.trans hi₂))
  have hdist_eq : configDist nb C = ∑ j : Fin k, (j.val : ℤ) * surplus nb C j := by
    unfold configDist displacement
    rw [Finset.sum_sub_distrib, hsum_blue, hsum_dest, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [surplus_eq]
    ring
  rw [hdist_eq, suffixPotential_eq_sum]
  have hsuf_eq : ∀ j : Fin k,
      (if 0 < j.val then cumSurplus nb C j (k - j.val) else 0) =
        ∑ m : Fin k, if 0 < j.val ∧ j.val ≤ m.val then surplus nb C m else 0 := by
    intro j
    by_cases hj : 0 < j.val
    · simp only [hj, ↓reduceIte, true_and]
      rw [cumSurplus_eq_sum_range, ← Finset.sum_filter]
      refine Finset.sum_bij (fun s hs ↦ ⟨j.val + s, by
        have := Finset.mem_range.mp hs; omega⟩) ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro s₁ _ s₂ _ h; have := congrArg Fin.val h; dsimp at this; omega
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        refine ⟨m.val - j.val, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
      · intro s hs
        have hs_lt : s < k - j.val := Finset.mem_range.mp hs
        congr 1; ext; simp [shiftBlock_val, Nat.mod_eq_of_lt (show j.val + s < k by omega)]
    · simp [hj]
  simp_rw [hsuf_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter fun j : Fin k ↦ 0 < j.val ∧ j.val ≤ m.val).card = m.val := by
    have hbij : (Finset.univ.filter fun j : Fin k ↦ 0 < j.val ∧ j.val ≤ m.val).card =
        (Finset.range m.val).card := by
      refine Finset.card_bij (fun j _ ↦ j.val - 1) ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        exact Fin.ext (by omega)
      · intro s hs
        have hs_lt : s < m.val := Finset.mem_range.mp hs
        exact ⟨⟨s + 1, lt_of_le_of_lt hs_lt m.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Nat.succ_pos s, hs_lt⟩⟩, rfl⟩
    rw [hbij, Finset.card_range]
  rw [hcard]

/-! ### Lemma 2.5 and Lemma 2.6 -/

theorem satisfiesTwo_of_configDist_eq_zero {k p : ℕ} {hk : 0 < k} {nb : Fin k → ℕ}
    {C : Config k p TwoColour} (hvalid : IsValidTwo nb C)
    (hinv : HasNonNegSuffix hk nb C 0) (hdist : configDist nb C = 0) :
    SatisfiesTwo nb C := by
  rw [configDist_eq_suffixPotential hvalid, suffixPotential_eq_sum] at hdist
  have hall : ∀ j : Fin k, 0 < j.val → cumSurplus nb C j (k - j.val) = 0 := by
    intro j hj
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
      split_ifs with hi
      · exact (hasNonNegSuffix_bounds hinv hi i.isLt).2
      · exact le_rfl).mp hdist j (Finset.mem_univ j)
    simpa [hj] using hzero
  have hpref0 : ∀ m : ℕ, m ≤ k → cumSurplus nb C ⟨0, hk⟩ m = 0 := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0; simp
    · by_cases hmk : m = k
      · subst hmk; rw [cumSurplus_full, hasNonNegSuffix_total hinv]
      · have hsuf := hall ⟨m, by omega⟩ (by dsimp only; omega)
        have hadd := cumSurplus_prefix_add_suffix hk nb C (show m < k by omega)
        rw [hasNonNegSuffix_total hinv] at hadd
        linarith
  rw [satisfiesTwo_iff]
  intro j
  have h1 := hpref0 (j.val + 1) j.isLt
  have h2 := hpref0 j.val (le_of_lt j.isLt)
  rw [cumSurplus_succ] at h1
  have hsh : shiftBlock ⟨0, hk⟩ j.val = j := by
    ext; simp [shiftBlock_val, Nat.mod_eq_of_lt j.isLt]
  rw [hsh] at h1
  have hsurp0 : surplus nb C j = 0 := by linarith
  rw [surplus_eq] at hsurp0
  omega

/-- **Lemma 2.5**:
let `C t` be the configuration after `t` rounds of Algorithm 2
starting from a valid configuration normalized with $y(\mathcal{C}_0, 0) = 0$. Then:
1. $d(\mathcal{C}_t) \ge 0$,
2. $d(\mathcal{C}_{t+1}) \le d(\mathcal{C}_t)$, and
3. if $d(\mathcal{C}_t) = 0$, every block satisfies $n_b(S_j) = n_b(j)$ and no agent ever moves
   again (`algo2RoundPerm = 1` and configuration stays constant for all subsequent rounds). -/
theorem lemma_potential_properties {k p : ℕ} (hk : 0 < k) {nb : Fin k → ℕ} (hnb : ∀ j, nb j ≤ p)
    (r₀ : ℕ) {C₀ : Config k p TwoColour} (hvalid : IsValidTwo nb C₀)
    (hmax : maxCumSurplus nb C₀ ⟨0, hk⟩ = 0) (t : ℕ) :
    let C := algo2RunFrom nb hnb r₀ C₀
    0 ≤ configDist nb (C t) ∧
      configDist nb (C (t + 1)) ≤ configDist nb (C t) ∧
      (configDist nb (C t) = 0 →
        SatisfiesTwo nb (C t) ∧
          ∀ s : ℕ, t ≤ s →
            algo2RoundPerm nb hnb (r₀ + s) (C s) = 1 ∧ C s = C t) := by
  intro C
  have hinv0 := hasNonNegSuffix_of_maxCumSurplus_eq hk nb C₀ (sum_surplus_eq_zero hvalid) hmax
  have hinv_t := hasNonNegSuffix_cappedRunFrom (minBlueReq nb) hnb r₀ le_rfl hinv0 t
  have hval_t := isValidTwo_cappedRunFrom (minBlueReq nb) hnb r₀ hvalid t
  have hval_t1 := isValidTwo_cappedRunFrom (minBlueReq nb) hnb r₀ hvalid (t + 1)
  refine ⟨?_, ?_, ?_⟩
  · change 0 ≤ configDist nb (algo2RunFrom nb hnb r₀ C₀ t)
    rw [algo2RunFrom_eq, configDist_eq_suffixPotential hval_t]
    exact suffixPotential_nonneg hinv_t
  · change configDist nb (algo2RunFrom nb hnb r₀ C₀ (t + 1)) ≤
      configDist nb (algo2RunFrom nb hnb r₀ C₀ t)
    rw [algo2RunFrom_eq, algo2RunFrom_eq, cappedRunFrom_succ,
      configDist_eq_suffixPotential (by simpa only [cappedRunFrom_succ] using hval_t1),
      configDist_eq_suffixPotential hval_t]
    exact suffixPotential_cappedStep_le (minBlueReq nb) hnb (r₀ + t) le_rfl hinv_t
  · intro hdist0
    have hsat : SatisfiesTwo nb (C t) := by
      have hdist0' : configDist nb (cappedRunFrom (minBlueReq nb) nb hnb r₀ C₀ t) = 0 := by
        simpa only [C, algo2RunFrom_eq] using hdist0
      simpa only [C, algo2RunFrom_eq] using
        satisfiesTwo_of_configDist_eq_zero hval_t hinv_t hdist0'
    refine ⟨hsat, fun s hs ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
    have hsat' : ∀ j, nb j ≤ blueCount (C t j) := fun j ↦
      le_of_eq (satisfiesTwo_iff.mp hsat j).symm
    have hconst : ∀ n : ℕ, C (t + n) = C t := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have hstep : C (t + (n + 1)) =
            cappedStep (minBlueReq nb) nb hnb (r₀ + (t + n)) (C (t + n)) := by
          simp only [C, algo2RunFrom_eq, ← Nat.add_assoc, cappedRunFrom_succ]
        rw [hstep, ih]
        exact cappedStep_eq_self_of_forall_ge (minBlueReq nb) nb hnb _ _ hsat'
    have hcm := hconst m
    refine ⟨?_, hcm⟩
    rw [hcm, algo2RoundPerm_eq]
    exact cappedRoundPerm_eq_one_of_forall_ge (minBlueReq nb) nb hnb _ _ hsat'

private theorem exists_active_deficit_pair {k p : ℕ} {hk : 0 < k} {nb : Fin k → ℕ}
    (hpos : ∀ j, 0 < nb j) {C : Config k p TwoColour} {d : ℤ}
    (hd : 0 ≤ d) (hinv : HasNonNegSuffix hk nb C d)
    (hdef : ∃ j : Fin k, blueCount (C j) < nb j) :
    ∃ (j : Fin k) (hj_lt : j.val + 1 < k),
      blueCount (C j) < nb j ∧ 0 < blueCount (C ⟨j.val + 1, hj_lt⟩) := by
  let S : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ blueCount (C j) < nb j
  have hne : S.Nonempty := by
    obtain ⟨j, hj⟩ := hdef
    exact ⟨j, by simp [S, hj]⟩
  let j := S.max' hne
  have hj_mem : j ∈ S := Finset.max'_mem S hne
  have hj_def : blueCount (C j) < nb j := (Finset.mem_filter.mp hj_mem).2
  have hlast := hasNonNegSuffix_last_ge hd hinv
  have hj_lt : j.val + 1 < k := by
    have hne_last : j ≠ ⟨k - 1, by omega⟩ := by
      intro heq; rw [heq] at hj_def; omega
    have hj_isLt : j.val < k := j.isLt
    by_contra hge
    apply hne_last
    ext
    dsimp only
    omega
  have hnext_not : (⟨j.val + 1, hj_lt⟩ : Fin k) ∉ S := by
    intro hmem
    have hle := Finset.le_max' S ⟨j.val + 1, hj_lt⟩ hmem
    change j.val + 1 ≤ j.val at hle
    omega
  have hnext_ge : nb ⟨j.val + 1, hj_lt⟩ ≤ blueCount (C ⟨j.val + 1, hj_lt⟩) := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnext_not
    exact hnext_not
  exact ⟨j, hj_lt, hj_def, lt_of_lt_of_le (hpos ⟨j.val + 1, hj_lt⟩) hnext_ge⟩

private theorem suffixPotential_strict_drop_if_active {k p : ℕ} {hk : 0 < k} {cap : ℕ}
    (hcap : 0 < cap) {nb : Fin k → ℕ} (hnb : ∀ j, nb j ≤ p)
    (r : ℕ) {C : Config k p TwoColour} {d : ℤ}
    (hd : 0 ≤ d) (hinv : HasNonNegSuffix hk nb C d)
    {j : Fin k} (hj_lt : j.val + 1 < k) (hdef : blueCount (C j) < nb j)
    (hblue : 0 < blueCount (C ⟨j.val + 1, hj_lt⟩)) (hact : IsActiveLeft k r j) :
    suffixPotential nb (cappedStep cap nb hnb r C) ≤ suffixPotential nb C - 1 := by
  have heq := suffixPotential_cappedStep_eq cap hnb r hd hinv
  let j1 : Fin k := ⟨j.val + 1, hj_lt⟩
  have hterm_ge : 1 ≤
      (if h : 0 < j1.val ∧ IsActiveLeft k r ⟨j1.val - 1, by omega⟩ then
        (transferAmount cap (nb ⟨j1.val - 1, by omega⟩) (C ⟨j1.val - 1, by omega⟩) (C j1) : ℤ)
      else 0) := by
    have hj1_pos : 0 < j1.val := by simp [j1]
    have hprev : (⟨j1.val - 1, by omega⟩ : Fin k) = j := Fin.ext (by simp [j1])
    have hcond : 0 < j1.val ∧ IsActiveLeft k r ⟨j1.val - 1, by omega⟩ := ⟨hj1_pos, by rwa [hprev]⟩
    simp only [hcond, and_self, ↓reduceDIte]
    simp only [hprev]
    rw [transferAmount_of_lt cap _ _ _ hdef]
    have : 1 ≤ min cap (min (nb j - blueCount (C j)) (blueCount (C j1))) := by
      have : 0 < blueCount (C j1) := hblue
      omega
    exact_mod_cast this
  have hsum_ge : 1 ≤ ∑ i : Fin k,
      (if h : 0 < i.val ∧ IsActiveLeft k r ⟨i.val - 1, by omega⟩ then
        (transferAmount cap (nb ⟨i.val - 1, by omega⟩) (C ⟨i.val - 1, by omega⟩) (C i) : ℤ)
      else 0) := by
    have hnonneg_term : ∀ i : Fin k, 0 ≤
        (if h : 0 < i.val ∧ IsActiveLeft k r ⟨i.val - 1, by omega⟩ then
          (transferAmount cap (nb ⟨i.val - 1, by omega⟩) (C ⟨i.val - 1, by omega⟩) (C i) : ℤ)
        else 0) := by
      intro i
      split_ifs
      · exact Nat.cast_nonneg _
      · exact le_rfl
    exact le_trans hterm_ge
      (Finset.single_le_sum (fun i _ ↦ hnonneg_term i) (Finset.mem_univ j1))
  linarith

private theorem blueCount_eq_of_suffixPotential_eq {k p : ℕ} {hk : 0 < k} {cap : ℕ}
    {nb : Fin k → ℕ} (hnb : ∀ j, nb j ≤ p) (r : ℕ) {C : Config k p TwoColour} {d : ℤ}
    (hd : 0 ≤ d) (hinv : HasNonNegSuffix hk nb C d)
    (heq : suffixPotential nb (cappedStep cap nb hnb r C) = suffixPotential nb C) :
    ∀ j : Fin k, blueCount (cappedStep cap nb hnb r C j) = blueCount (C j) := by
  have hdrop := suffixPotential_cappedStep_eq cap hnb r hd hinv
  have hsum0 : ∑ j : Fin k,
      (if h : 0 < j.val ∧ IsActiveLeft k r ⟨j.val - 1, by omega⟩ then
        (transferAmount cap (nb ⟨j.val - 1, by omega⟩) (C ⟨j.val - 1, by omega⟩) (C j) : ℤ)
      else 0) = 0 := by linarith
  have hall0 : ∀ j : Fin k, 0 < j.val → IsActiveLeft k r ⟨j.val - 1, by omega⟩ →
      transferAmount cap (nb ⟨j.val - 1, by omega⟩) (C ⟨j.val - 1, by omega⟩) (C j) = 0 := by
    intro j hj hact
    have hnonneg_term : ∀ i : Fin k, 0 ≤
        (if h : 0 < i.val ∧ IsActiveLeft k r ⟨i.val - 1, by omega⟩ then
          (transferAmount cap (nb ⟨i.val - 1, by omega⟩) (C ⟨i.val - 1, by omega⟩) (C i) : ℤ)
        else 0) := by
      intro i
      split_ifs
      · exact Nat.cast_nonneg _
      · exact le_rfl
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnonneg_term i).mp hsum0 j
      (Finset.mem_univ j)
    have hcond : 0 < j.val ∧ IsActiveLeft k r ⟨j.val - 1, by omega⟩ := ⟨hj, hact⟩
    simp only [hcond, and_self, ↓reduceDIte] at h0
    exact_mod_cast h0
  have hlast := hasNonNegSuffix_last_ge hd hinv
  have hm0 : ∀ m : Fin (k / 2),
      transferAmount cap (nb (windowLeft r m)) (C (windowLeft r m)) (C (windowRight r m)) = 0 := by
    intro m
    by_cases hwrap : (windowLeft r m).val = k - 1
    · have heqL : windowLeft r m = ⟨k - 1, by omega⟩ := Fin.ext hwrap
      rw [heqL]
      exact transferAmount_eq_zero_of_ge cap _ _ _ hlast
    · have hlt : (windowLeft r m).val + 1 < k := by have := (windowLeft r m).isLt; omega
      let jR : Fin k := ⟨(windowLeft r m).val + 1, hlt⟩
      have hR : windowRight r m = jR := by
        rw [windowRight_eq_nextBlock]; ext; rw [nextBlock_val, Nat.mod_eq_of_lt hlt]
      have hL : (⟨jR.val - 1, by omega⟩ : Fin k) = windowLeft r m := Fin.ext (by simp [jR])
      have hact := isActiveLeft_windowLeft r m
      rw [← hL] at hact
      have h := hall0 jR (by simp [jR]) hact
      simpa [hL, hR] using h
  intro j
  by_cases hlt : relOffset r j < 2 * (k / 2)
  · set m : Fin (k / 2) := ⟨relOffset r j / 2, by omega⟩
    by_cases heven : relOffset r j % 2 = 0
    · have hjL := windowLeft_eq_of_relOffset r hlt heven
      rw [← hjL, blueCount_cappedStep_windowLeft, hm0 m, Nat.add_zero]
    · have hodd : relOffset r j % 2 = 1 := by omega
      have hjR := windowRight_eq_of_relOffset r hlt hodd
      rw [← hjR, blueCount_cappedStep_windowRight, hm0 m, Nat.sub_zero]
  · exact blueCount_cappedStep_outside cap nb hnb r C hlt

private theorem exists_deficit_of_configDist_pos {k p : ℕ} {nb : Fin k → ℕ}
    {C : Config k p TwoColour} (hvalid : IsValidTwo nb C) (hdpos : 0 < configDist nb C) :
    ∃ j : Fin k, blueCount (C j) < nb j := by
  by_contra hall
  push Not at hall
  have htot := isValidTwo_totalBlue hvalid
  rw [totalBlue_eq_sum] at htot
  have hsat : ∀ j : Fin k, blueCount (C j) = nb j := fun j ↦ by
    by_contra hne
    have hgt : nb j < blueCount (C j) := lt_of_le_of_ne (hall j) (Ne.symm hne)
    have hstrict : ∑ i : Fin k, nb i < ∑ i : Fin k, blueCount (C i) :=
      Finset.sum_lt_sum (fun i _ ↦ hall i) ⟨j, Finset.mem_univ j, hgt⟩
    omega
  have hdist0 : configDist nb C = 0 := by
    rw [configDist_eq_suffixPotential hvalid, suffixPotential_eq_sum]
    apply Finset.sum_eq_zero
    intro j _
    split_ifs
    · rw [cumSurplus_eq_sum_range]
      apply Finset.sum_eq_zero
      intro s _
      rw [surplus_eq, hsat]; ring
    · rfl
  omega

/-- Generalized 2-round potential decrease for even `k ≥ 2`, any `cap ≥ 1`, and any `d ≥ 0`. -/
theorem suffixPotential_drop_two_even {k p : ℕ} (hk : 0 < k) (heven : Even k) {cap : ℕ}
    (hcap : 0 < cap) {nb : Fin k → ℕ} (hnb : ∀ j, nb j ≤ p) (hpos : ∀ j, 0 < nb j)
    (r₀ : ℕ) {C : Config k p TwoColour} {d : ℤ} (hd : 0 ≤ d)
    (hinv : HasNonNegSuffix hk nb C d) (hdef : ∃ j : Fin k, blueCount (C j) < nb j) :
    suffixPotential nb (cappedRunFrom cap nb hnb r₀ C 2) ≤ suffixPotential nb C - 1 := by
  have hrun2 : cappedRunFrom cap nb hnb r₀ C 2 =
      cappedStep cap nb hnb (r₀ + 1) (cappedStep cap nb hnb r₀ C) := by
    simp only [cappedRunFrom_succ, cappedRunFrom_zero, Nat.add_zero]
  rw [hrun2]
  have hinv1 := hasNonNegSuffix_cappedStep cap hnb r₀ hd hinv
  have hle1 := suffixPotential_cappedStep_le cap hnb r₀ hd hinv
  have hle2 := suffixPotential_cappedStep_le cap hnb (r₀ + 1) hd hinv1
  by_cases hdrop1 : suffixPotential nb (cappedStep cap nb hnb r₀ C) < suffixPotential nb C
  · linarith
  · have heq1 : suffixPotential nb (cappedStep cap nb hnb r₀ C) = suffixPotential nb C := by omega
    obtain ⟨j, hj_lt, hj_def, hj_blue⟩ := exists_active_deficit_pair hpos hd hinv hdef
    by_cases hact0 : IsActiveLeft k r₀ j
    · exfalso
      have := suffixPotential_strict_drop_if_active hcap hnb r₀ hd hinv hj_lt hj_def hj_blue hact0
      omega
    · have hact1 : IsActiveLeft k (r₀ + 1) j :=
        (isActiveLeft_succ_iff_not_of_even heven r₀ j).mpr hact0
      have hcnt := blueCount_eq_of_suffixPotential_eq hnb r₀ hd hinv heq1
      have hdrop2 := suffixPotential_strict_drop_if_active hcap hnb (r₀ + 1) hd hinv1 hj_lt
        (by rwa [hcnt j]) (by rwa [hcnt ⟨j.val + 1, hj_lt⟩]) hact1
      linarith

/-- Generalized 3-round potential decrease for ANY `k ≥ 2` (even or odd!), any `cap ≥ 1`, and
any excess `d ≥ 0` (Section 2.3  and Section 3). -/
theorem suffixPotential_drop_three {k p : ℕ} (hk : 2 ≤ k) {cap : ℕ} (hcap : 0 < cap)
    {nb : Fin k → ℕ} (hnb : ∀ j, nb j ≤ p) (hpos : ∀ j, 0 < nb j)
    (r₀ : ℕ) {C : Config k p TwoColour} {d : ℤ} (hd : 0 ≤ d)
    (hinv : HasNonNegSuffix (by omega : 0 < k) nb C d)
    (hdef : ∃ j : Fin k, blueCount (C j) < nb j) :
    suffixPotential nb (cappedRunFrom cap nb hnb r₀ C 3) ≤ suffixPotential nb C - 1 := by
  set C1 := cappedStep cap nb hnb r₀ C
  set C2 := cappedStep cap nb hnb (r₀ + 1) C1
  set C3 := cappedStep cap nb hnb (r₀ + 2) C2
  have hrun3 : cappedRunFrom cap nb hnb r₀ C 3 = C3 := by
    simp only [C3, C2, C1, cappedRunFrom_succ, cappedRunFrom_zero, Nat.add_zero]
  rw [hrun3]
  have hinv1 : HasNonNegSuffix (by omega : 0 < k) nb C1 d :=
    hasNonNegSuffix_cappedStep cap hnb r₀ hd hinv
  have hinv2 : HasNonNegSuffix (by omega : 0 < k) nb C2 d :=
    hasNonNegSuffix_cappedStep cap hnb (r₀ + 1) hd hinv1
  have hle1 : suffixPotential nb C1 ≤ suffixPotential nb C :=
    suffixPotential_cappedStep_le cap hnb r₀ hd hinv
  have hle2 : suffixPotential nb C2 ≤ suffixPotential nb C1 :=
    suffixPotential_cappedStep_le cap hnb (r₀ + 1) hd hinv1
  have hle3 : suffixPotential nb C3 ≤ suffixPotential nb C2 :=
    suffixPotential_cappedStep_le cap hnb (r₀ + 2) hd hinv2
  by_cases hdrop1 : suffixPotential nb C1 < suffixPotential nb C
  · linarith
  · have heq1 : suffixPotential nb C1 = suffixPotential nb C := by omega
    by_cases hdrop2 : suffixPotential nb C2 < suffixPotential nb C1
    · linarith
    · have heq2 : suffixPotential nb C2 = suffixPotential nb C1 := by omega
      obtain ⟨j, hj_lt, hj_def, hj_blue⟩ := exists_active_deficit_pair hpos hd hinv hdef
      have hcnt1 := blueCount_eq_of_suffixPotential_eq hnb r₀ hd hinv heq1
      have hcnt2 := blueCount_eq_of_suffixPotential_eq hnb (r₀ + 1) hd hinv1 heq2
      rcases exists_isActiveLeft_within_three hk r₀ j with hact0 | hact1 | hact2
      · exfalso
        have hlt1 : suffixPotential nb C1 ≤ suffixPotential nb C - 1 :=
          suffixPotential_strict_drop_if_active hcap hnb r₀ hd hinv hj_lt hj_def hj_blue hact0
        omega
      · exfalso
        have hlt2 : suffixPotential nb C2 ≤ suffixPotential nb C1 - 1 :=
          suffixPotential_strict_drop_if_active hcap hnb (r₀ + 1) hd hinv1 hj_lt
            (by rwa [hcnt1 j]) (by rwa [hcnt1 ⟨j.val + 1, hj_lt⟩]) hact1
        omega
      · have hdrop3 : suffixPotential nb C3 ≤ suffixPotential nb C2 - 1 :=
          suffixPotential_strict_drop_if_active hcap hnb (r₀ + 2) hd hinv2 hj_lt
            (by rw [hcnt2 j, hcnt1 j]; exact hj_def)
            (by rw [hcnt2 ⟨j.val + 1, hj_lt⟩, hcnt1 ⟨j.val + 1, hj_lt⟩]; exact hj_blue) hact2
        linarith

/-- **Lemma 2.6**:
for even $k > 0$, positive $n_b(j) > 0$, and a valid configuration `C` with
$y(\mathcal{C}, 0) = 0$ and $d(\mathcal{C}) > 0$, after at most 2 rounds of Algorithm 2 the
distance decreases by at least 1. -/
theorem lemma_displ {k p : ℕ} (hk : 0 < k) (heven : Even k) {nb : Fin k → ℕ}
    (hnb : ∀ j, nb j ≤ p) (hpos : ∀ j, 0 < nb j)
    (r₀ : ℕ) {C : Config k p TwoColour} (hvalid : IsValidTwo nb C)
    (hmax : maxCumSurplus nb C ⟨0, hk⟩ = 0) (hdpos : 0 < configDist nb C) :
    configDist nb (algo2RunFrom nb hnb r₀ C 2) ≤ configDist nb C - 1 := by
  have hinv := hasNonNegSuffix_of_maxCumSurplus_eq hk nb C (sum_surplus_eq_zero hvalid) hmax
  have hdef := exists_deficit_of_configDist_pos hvalid hdpos
  have hval2 := isValidTwo_cappedRunFrom (minBlueReq nb) hnb r₀ hvalid 2
  rw [algo2RunFrom_eq, configDist_eq_suffixPotential hval2, configDist_eq_suffixPotential hvalid]
  exact suffixPotential_drop_two_even hk heven (minBlueReq_pos hk hpos) hnb hpos r₀ le_rfl hinv hdef

/-- **Section 2.3 3-round distance decrease**:
for ANY $k \ge 2$ (in particular odd $k \ge 3$), after at most 3 rounds of Algorithm 2
the distance decreases by at least 1. -/
theorem lemma_displ_odd {k p : ℕ} (hk : 2 ≤ k) {nb : Fin k → ℕ}
    (hnb : ∀ j, nb j ≤ p) (hpos : ∀ j, 0 < nb j)
    (r₀ : ℕ) {C : Config k p TwoColour} (hvalid : IsValidTwo nb C)
    (hmax : maxCumSurplus nb C ⟨0, by omega⟩ = 0) (hdpos : 0 < configDist nb C) :
    configDist nb (algo2RunFrom nb hnb r₀ C 3) ≤ configDist nb C - 1 := by
  have hinv := hasNonNegSuffix_of_maxCumSurplus_eq (by omega) nb C (sum_surplus_eq_zero hvalid) hmax
  have hdef := exists_deficit_of_configDist_pos hvalid hdpos
  have hval3 := isValidTwo_cappedRunFrom (minBlueReq nb) hnb r₀ hvalid 3
  rw [algo2RunFrom_eq, configDist_eq_suffixPotential hval3, configDist_eq_suffixPotential hvalid]
  exact suffixPotential_drop_three hk (minBlueReq_pos (by omega) hpos) hnb hpos r₀ le_rfl hinv hdef

/-! ### General excess-$d$ termination and Theorem 2.1 -/

/-- General termination theorem for `cappedRunFrom` with ANY `0 < k`, `cap ≥ 1`, `0 < nb j ≤ p`,
and `∑ j, nb j ≤ totalBlue C` (total excess `d ≥ 0`, no normalization assumed on `C`):
terminates within at most `(if k % 2 = 0 then 2 else 3) * (totalBlue C * (k - 1))` rounds with
`∀ j, nb j ≤ blueCount (C_T j)` and no further agent movement. -/
theorem cappedRunFrom_terminates_excess {k p : ℕ} (hk : 0 < k) {cap : ℕ} (hcap : 0 < cap)
    {nb : Fin k → ℕ} (hnb : ∀ j, nb j ≤ p) (hpos : ∀ j, 0 < nb j)
    (r₀ : ℕ) {C : Config k p TwoColour} (hexcess : ∑ j : Fin k, nb j ≤ totalBlue C) :
    let T := (if k % 2 = 0 then 2 else 3) * (totalBlue C * (k - 1))
    (∀ j : Fin k, nb j ≤ blueCount (cappedRunFrom cap nb hnb r₀ C T j)) ∧
      ∀ t : ℕ, T ≤ t →
        cappedRoundPerm cap nb hnb (r₀ + t) (cappedRunFrom cap nb hnb r₀ C t) = 1 ∧
          cappedRunFrom cap nb hnb r₀ C t = cappedRunFrom cap nb hnb r₀ C T := by
  intro T
  have hsum_nonneg : 0 ≤ ∑ j : Fin k, surplus nb C j := by
    simp_rw [surplus_eq]
    rw [Finset.sum_sub_distrib]
    have h1 : (∑ j : Fin k, (blueCount (C j) : ℤ)) = (totalBlue C : ℤ) := by
      rw [totalBlue_eq_sum, Nat.cast_sum]
    have h2 : (∑ j : Fin k, (nb j : ℤ)) = ((∑ j : Fin k, nb j : ℕ) : ℤ) :=
      (Nat.cast_sum _ _).symm
    omega
  obtain ⟨i₀, hi₀⟩ := exists_maxCumSurplus_eq_total hk nb C hsum_nonneg
  let s := i₀.val
  let nb' := rotateReq s nb
  let hnb' := rotateReq_le s hnb
  let C' := rotateConfig s C
  let r₀' := r₀ + (k - s % k)
  have hpos' : ∀ j, 0 < nb' j := fun j ↦ by
    rw [show nb' j = nb (shiftBlock j s) from rotateReq_apply s nb j]
    exact hpos (shiftBlock j s)
  have hsum' : ∑ j : Fin k, surplus nb' C' j = ∑ j : Fin k, surplus nb C j :=
    Fintype.sum_bijective (fun j : Fin k ↦ shiftBlock j s) (shiftBlock_bijective s)
      _ _ fun j ↦ by
        simp only [nb', C', surplus_eq, rotateConfig_apply, rotateReq_apply]
  have hmax' : maxCumSurplus nb' C' ⟨0, hk⟩ = ∑ j : Fin k, surplus nb' C' j := by
    rw [maxCumSurplus_rotate, hsum']
    have hsh : shiftBlock ⟨0, hk⟩ s = i₀ := by
      ext; simp [shiftBlock_val, s, Nat.mod_eq_of_lt i₀.isLt]
    rw [hsh, hi₀]
  have hinv0 := hasNonNegSuffix_of_maxCumSurplus_eq hk nb' C' rfl hmax'
  have hd0 : 0 ≤ ∑ j : Fin k, surplus nb' C' j := by omega
  have htot' : totalBlue C' = totalBlue C := totalBlue_rotateConfig s C
  have hreached : ∀ j : Fin k, nb' j ≤ blueCount (cappedRunFrom cap nb' hnb' r₀' C' T j) := by
    by_cases hk1 : k = 1
    · intro j
      have hsum_single : ∑ m : Fin k, nb' m = nb' j := by
        have : (Finset.univ : Finset (Fin k)) = {j} := by
          ext m; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; omega
        rw [this, Finset.sum_singleton]
      have htot_single : totalBlue (cappedRunFrom cap nb' hnb' r₀' C' T) =
          blueCount (cappedRunFrom cap nb' hnb' r₀' C' T j) := by
        rw [totalBlue_eq_sum]
        have : (Finset.univ : Finset (Fin k)) = {j} := by
          ext m; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; omega
        rw [this, Finset.sum_singleton]
      rw [← htot_single, totalBlue_cappedRunFrom, htot', ← hsum_single]
      have hsum_nb : ∑ m : Fin k, nb' m = ∑ m : Fin k, nb m :=
        Fintype.sum_bijective (fun m : Fin k ↦ shiftBlock m s) (shiftBlock_bijective s)
          _ _ fun _ ↦ rotateReq_apply s nb _
      rw [hsum_nb]
      exact hexcess
    · have hk2 : 2 ≤ k := by omega
      let step : ℕ := if k % 2 = 0 then 2 else 3
      have hstep_drop : ∀ t : ℕ,
          (∃ j : Fin k, blueCount (cappedRunFrom cap nb' hnb' r₀' C' t j) < nb' j) →
          suffixPotential nb' (cappedRunFrom cap nb' hnb' r₀' C' (t + step)) ≤
            suffixPotential nb' (cappedRunFrom cap nb' hnb' r₀' C' t) - 1 := by
        intro t hdef
        rw [cappedRunFrom_add]
        have hinv_t := hasNonNegSuffix_cappedRunFrom cap hnb' r₀' hd0 hinv0 t
        by_cases hev : k % 2 = 0
        · have hs2 : step = 2 := by simp [step, hev]
          rw [hs2]
          exact suffixPotential_drop_two_even hk (Nat.even_iff.mpr hev) hcap hnb' hpos'
            (r₀' + t) hd0 hinv_t hdef
        · have hs3 : step = 3 := by simp [step, hev]
          rw [hs3]
          exact suffixPotential_drop_three hk2 hcap hnb' hpos' (r₀' + t) hd0 hinv_t hdef
      have hkey : ∀ m : ℕ,
          (∀ j : Fin k, nb' j ≤ blueCount (cappedRunFrom cap nb' hnb' r₀' C' (step * m) j)) ∨
            suffixPotential nb' (cappedRunFrom cap nb' hnb' r₀' C' (step * m)) ≤
              suffixPotential nb' C' - (m : ℤ) := by
        intro m
        induction m with
        | zero => right; simp
        | succ m ih =>
          rcases ih with hsat | hle
          · left
            have hconst : ∀ n, cappedRunFrom cap nb' hnb' r₀' C' (step * m + n) =
                cappedRunFrom cap nb' hnb' r₀' C' (step * m) := by
              intro n
              induction n with
              | zero => rfl
              | succ n ihn =>
                rw [← Nat.add_assoc, cappedRunFrom_succ, ihn]
                exact cappedStep_eq_self_of_forall_ge cap nb' hnb' _ _ hsat
            have heq : step * (m + 1) = step * m + step := by ring
            rw [heq, hconst step]
            exact hsat
          · by_cases hsat : ∀ j : Fin k,
                nb' j ≤ blueCount (cappedRunFrom cap nb' hnb' r₀' C' (step * m) j)
            · left
              have hconst : ∀ n, cappedRunFrom cap nb' hnb' r₀' C' (step * m + n) =
                  cappedRunFrom cap nb' hnb' r₀' C' (step * m) := by
                intro n
                induction n with
                | zero => rfl
                | succ n ihn =>
                  rw [← Nat.add_assoc, cappedRunFrom_succ, ihn]
                  exact cappedStep_eq_self_of_forall_ge cap nb' hnb' _ _ hsat
              have heq : step * (m + 1) = step * m + step := by ring
              rw [heq, hconst step]
              exact hsat
            · right
              push Not at hsat
              have hdrop := hstep_drop (step * m) hsat
              have heq : step * (m + 1) = step * m + step := by ring
              rw [heq]
              push_cast
              linarith
      have hbound := suffixPotential_le_bound hk nb' C'
      rw [htot'] at hbound
      have hT_eq : T = step * (totalBlue C * (k - 1)) := rfl
      rcases hkey (totalBlue C * (k - 1)) with hsat | hle
      · rw [hT_eq]; exact hsat
      · by_contra hnot
        push Not at hnot
        obtain ⟨j, hj⟩ := hnot
        have hdrop := hstep_drop T ⟨j, hj⟩
        have hinv_after := hasNonNegSuffix_cappedRunFrom cap hnb' r₀' hd0 hinv0 (T + step)
        have hnonneg := suffixPotential_nonneg hinv_after
        rw [hT_eq] at hdrop
        linarith
  have hge_T : ∀ j : Fin k, nb j ≤ blueCount (cappedRunFrom cap nb hnb r₀ C T j) := by
    intro j
    obtain ⟨j₀, hj₀⟩ := (shiftBlock_bijective s).2 j
    have h1 := hreached j₀
    have hrot : cappedRunFrom cap nb' hnb' r₀' C' T =
        rotateConfig s (cappedRunFrom cap nb hnb r₀ C T) :=
      (rotateConfig_cappedRunFrom cap nb hnb r₀ s C T).symm
    rw [hrot, rotateConfig_apply] at h1
    have hj_eq : shiftBlock j₀ s = j := hj₀
    have hnb_eq : nb' j₀ = nb j := by dsimp only [nb']; rw [rotateReq_apply, hj_eq]
    rw [hnb_eq, hj_eq] at h1
    exact h1
  refine ⟨hge_T, fun t ht ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hconst : ∀ n, cappedRunFrom cap nb hnb r₀ C (T + n) = cappedRunFrom cap nb hnb r₀ C T := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← Nat.add_assoc, cappedRunFrom_succ, ih]
      exact cappedStep_eq_self_of_forall_ge cap nb hnb _ _ hge_T
  refine ⟨?_, hconst m⟩
  rw [hconst m]
  exact cappedRoundPerm_eq_one_of_forall_ge cap nb hnb _ _ hge_T

/-- **Theorem 2.1**:
given even $k > 0$, $n_b(j) > 0$ and $n_r(j) \ge 0$ with $n_b(j) + n_r(j) = p$ for all $j$, and
any valid input configuration `C`, Algorithm 2 reaches a configuration
with $n_b(S_j) = n_b(j)$ and $n_r(S_j) = n_r(j)$ in every block within at most
$2 \cdot N_b \cdot (k - 1) \le 2 n k$ steps ($O(nk)$), and after this configuration is reached no
agent ever moves again. -/
theorem theorem_termination {k p : ℕ} (hk : 0 < k) (heven : Even k)
    {nb nr : Fin k → ℕ} (hsum : ∀ j, nb j + nr j = p) (hpos : ∀ j, 0 < nb j)
    {C : Config k p TwoColour} (hvalid : IsValidTwo nb C) :
    let hnb : ∀ j, nb j ≤ p := fun j ↦ by have := hsum j; omega
    let T := 2 * (totalBlue C * (k - 1))
    T ≤ 2 * (k * p) * k ∧
      (∀ j : Fin k, blueCount (algo2Run nb hnb C T j) = nb j ∧
        redCount (algo2Run nb hnb C T j) = nr j) ∧
      ∀ t : ℕ, T ≤ t →
        algo2RoundPerm nb hnb t (algo2Run nb hnb C t) = 1 ∧
          algo2Run nb hnb C t = algo2Run nb hnb C T := by
  intro hnb T
  obtain ⟨hge, hstay⟩ := cappedRunFrom_terminates_excess hk (minBlueReq_pos hk hpos) hnb hpos 0
    (le_of_eq (isValidTwo_totalBlue hvalid).symm)
  have hmod : k % 2 = 0 := Nat.even_iff.mp heven
  have hT_eq : (if k % 2 = 0 then 2 else 3) * (totalBlue C * (k - 1)) = T := by simp [hmod, T]
  rw [hT_eq] at hge hstay
  have hbound : T ≤ 2 * (k * p) * k := by
    have htb : totalBlue C ≤ k * p := totalBlue_le C
    have hk1 : k - 1 ≤ k := Nat.sub_le k 1
    have hmul : totalBlue C * (k - 1) ≤ (k * p) * k := Nat.mul_le_mul htb hk1
    calc T = 2 * (totalBlue C * (k - 1)) := rfl
      _ ≤ 2 * (k * p * k) := Nat.mul_le_mul_left 2 hmul
      _ = 2 * (k * p) * k := by ring
  have hvalT := isValidTwo_cappedRunFrom (minBlueReq nb) hnb 0 hvalid T
  have hsat : ∀ j : Fin k, blueCount (algo2Run nb hnb C T j) = nb j := by
    intro j
    rw [algo2Run_eq, algo2RunFrom_eq]
    by_contra hne
    have hgt : nb j < blueCount (cappedRunFrom (minBlueReq nb) nb hnb 0 C T j) :=
      lt_of_le_of_ne (hge j) (Ne.symm hne)
    have hstrict : ∑ i : Fin k, nb i <
        ∑ i : Fin k, blueCount (cappedRunFrom (minBlueReq nb) nb hnb 0 C T i) :=
      Finset.sum_lt_sum (fun i _ ↦ hge i) ⟨j, Finset.mem_univ j, hgt⟩
    have htot := isValidTwo_totalBlue hvalT
    rw [totalBlue_eq_sum] at htot
    omega
  refine ⟨hbound, fun j ↦ ⟨hsat j, ?_⟩, fun t ht ↦ ?_⟩
  · have hbr := blueCount_add_redCount (algo2Run nb hnb C T j)
    have hbn := hsum j
    have hb := hsat j
    omega
  · simpa only [Nat.zero_add, algo2Run_eq, algo2RunFrom_eq, algo2RoundPerm_eq] using hstay t ht

/-- **Section 2.3 Termination for arbitrary (including odd) $k > 0$**:
for ANY positive $k$ (odd or even), Algorithm 2 reaches the desired
final configuration within at most $3 \cdot N_b \cdot (k - 1) \le 3 n k$ steps ($O(nk)$), and
no agent ever moves again. -/
theorem theorem_termination_odd {k p : ℕ} (hk : 0 < k)
    {nb nr : Fin k → ℕ} (hsum : ∀ j, nb j + nr j = p) (hpos : ∀ j, 0 < nb j)
    {C : Config k p TwoColour} (hvalid : IsValidTwo nb C) :
    let hnb : ∀ j, nb j ≤ p := fun j ↦ by have := hsum j; omega
    let T := 3 * (totalBlue C * (k - 1))
    T ≤ 3 * (k * p) * k ∧
      (∀ j : Fin k, blueCount (algo2Run nb hnb C T j) = nb j ∧
        redCount (algo2Run nb hnb C T j) = nr j) ∧
      ∀ t : ℕ, T ≤ t →
        algo2RoundPerm nb hnb t (algo2Run nb hnb C t) = 1 ∧
          algo2Run nb hnb C t = algo2Run nb hnb C T := by
  intro hnb T
  obtain ⟨hge, hstay⟩ := cappedRunFrom_terminates_excess hk (minBlueReq_pos hk hpos) hnb hpos 0
    (le_of_eq (isValidTwo_totalBlue hvalid).symm)
  set T₀ := (if k % 2 = 0 then 2 else 3) * (totalBlue C * (k - 1))
  have hT₀_le : T₀ ≤ T := by
    have hstep : (if k % 2 = 0 then 2 else 3) ≤ 3 := by split_ifs <;> omega
    exact Nat.mul_le_mul_right _ hstep
  have hconst_T : cappedRunFrom (minBlueReq nb) nb hnb 0 C T =
      cappedRunFrom (minBlueReq nb) nb hnb 0 C T₀ := (hstay T hT₀_le).2
  have hge' : ∀ j : Fin k, nb j ≤ blueCount (cappedRunFrom (minBlueReq nb) nb hnb 0 C T j) := by
    rw [hconst_T]; exact hge
  have hbound : T ≤ 3 * (k * p) * k := by
    have htb : totalBlue C ≤ k * p := totalBlue_le C
    have hk1 : k - 1 ≤ k := Nat.sub_le k 1
    have hmul : totalBlue C * (k - 1) ≤ (k * p) * k := Nat.mul_le_mul htb hk1
    calc T = 3 * (totalBlue C * (k - 1)) := rfl
      _ ≤ 3 * (k * p * k) := Nat.mul_le_mul_left 3 hmul
      _ = 3 * (k * p) * k := by ring
  have hvalT := isValidTwo_cappedRunFrom (minBlueReq nb) hnb 0 hvalid T
  have hsat : ∀ j : Fin k, blueCount (algo2Run nb hnb C T j) = nb j := by
    intro j
    rw [algo2Run_eq, algo2RunFrom_eq]
    by_contra hne
    have hgt : nb j < blueCount (cappedRunFrom (minBlueReq nb) nb hnb 0 C T j) :=
      lt_of_le_of_ne (hge' j) (Ne.symm hne)
    have hstrict : ∑ i : Fin k, nb i <
        ∑ i : Fin k, blueCount (cappedRunFrom (minBlueReq nb) nb hnb 0 C T i) :=
      Finset.sum_lt_sum (fun i _ ↦ hge' i) ⟨j, Finset.mem_univ j, hgt⟩
    have htot := isValidTwo_totalBlue hvalT
    rw [totalBlue_eq_sum] at htot
    omega
  refine ⟨hbound, fun j ↦ ⟨hsat j, ?_⟩, fun t ht ↦ ?_⟩
  · have hbr := blueCount_add_redCount (algo2Run nb hnb C T j)
    have hbn := hsum j
    have hb := hsat j
    omega
  · have ht' := hstay t (le_trans hT₀_le ht)
    rw [← hconst_T] at ht'
    simpa only [Nat.zero_add, algo2Run_eq, algo2RunFrom_eq, algo2RoundPerm_eq] using ht'

end Papers.arxiv_1905_08856

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tai Do Duc, Bernhard Schmidt, "Unique
   Differences in Symmetric Subsets of $\mathbb{F}_p$", arXiv:1902.05195 (v1),
   https://arxiv.org/abs/1902.05195. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Embedding.Basic
public import Papers.arxiv_1902_05195.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

/-!
# Linear System Setup and Smith Normal Form Minor Congruence

This module formalizes Sections 3 and 4 of *Unique Differences in Symmetric Subsets of
$\mathbb{F}_p$*:

1. Half-system symmetric representations (`IsSymRep`) and cardinality parity of symmetric subsets
   of $\mathbb{F}_p$ for odd primes $p$, together with the lower bound $|A| \ge 4$ when $p \ge 5$
   and $A$ is nonempty, symmetric, and has no unique difference.
2. Construction of the homogeneous integer linear system $M a = 0$ over $\mathbb{F}_p$ whose rows
   are all of type 1 or type 2 (`exists_coeffMatrix_of_isSymRep`,
   `exists_coeffMatrix_of_not_hasUniqueDifference`).
3. Proof via integer Smith normal form (`Matrix.exists_rect_smith_normal_form`) that the largest
   invariant factor $d_r$ of $M$ is divisible by $p$, and consequently every $r \times r$ minor of
   $M$ is divisible by $p$, where $r = \mathrm{rank}_{\mathbb{Q}}(M)$
   (`prime_dvd_minor_of_isCoeffMatrix`).
4. Extraction of a nonsingular $r \times r$ submatrix of an integer matrix of rational rank $r$
   (`exists_nonsingular_submatrix_of_rank`).

## Main declarations

- `Papers.arxiv_1902_05195.card_erase_zero_eq_two_mul_half`,
  `Papers.arxiv_1902_05195.even_card_erase_zero`,
  `Papers.arxiv_1902_05195.card_eq_two_mul_half_add_one_of_zero_mem`,
  `Papers.arxiv_1902_05195.card_eq_two_mul_half_of_zero_notMem`,
  `Papers.arxiv_1902_05195.exists_isSymRep`: half-system representation and parity for symmetric
  subsets of `ZMod p`.
- `Papers.arxiv_1902_05195.four_le_card_of_not_hasUniqueDifference`,
  `Papers.arxiv_1902_05195.two_le_half_card_of_not_hasUniqueDifference`: lower bound `|A| ≥ 4`.
- `Papers.arxiv_1902_05195.exists_coeffMatrix_of_isSymRep`,
  `Papers.arxiv_1902_05195.exists_coeffMatrix_of_not_hasUniqueDifference`: existence of the
  type-1 / type-2 coefficient matrix `M`.
- `Papers.arxiv_1902_05195.rank_pos_of_isCoeffMatrix`,
  `Papers.arxiv_1902_05195.rank_map_rat_le`,
  `Papers.arxiv_1902_05195.prime_dvd_last_invariant_factor_of_isCoeffMatrix`,
  `Papers.arxiv_1902_05195.prime_dvd_minor_of_isCoeffMatrix`: rational rank bounds and Theorem 4.1
  (divisibility of every `r × r` minor of `M` by `p`).
- `Papers.arxiv_1902_05195.exists_nonsingular_submatrix_of_rank`: existence of a nonsingular
  `r × r` submatrix for any square integer matrix of rational rank `r`.

## Source correspondence

Corresponds to Section 3 (Set-up, Eqs. (6)–(9)) and Section 4 (Theorem 4.1) of
`arXiv:1902.05195v1`.
-/

public section

namespace Papers.arxiv_1902_05195

open scoped Matrix

/-! ### Auxiliary arithmetic and summation helpers -/

private lemma natCast_ne_zero_of_lt_prime {p : ℕ} [Fact p.Prime] (k : ℕ)
    (hk0 : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h
  have hle : p ≤ k := Nat.le_of_dvd hk0 hdvd
  omega

private lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  simpa using natCast_ne_zero_of_lt_prime (p := p) 2 (by omega) (by omega)

private lemma three_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) : (3 : ZMod p) ≠ 0 := by
  simpa using natCast_ne_zero_of_lt_prime (p := p) 3 (by omega) (by omega)

private lemma four_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) : (4 : ZMod p) ≠ 0 := by
  simpa using natCast_ne_zero_of_lt_prime (p := p) 4 (by omega) (by omega)

private lemma zmod_val_add_neg_val {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    x.val + (-x).val = p := by
  have hx_lt : x.val < p := ZMod.val_lt x
  have hnx_ne : -x ≠ 0 := neg_ne_zero.mpr hx
  have hnx_lt : (-x).val < p := ZMod.val_lt (-x)
  have hx_pos : 0 < x.val := Nat.pos_of_ne_zero fun h ↦
    hx (by simpa [h] using (ZMod.natCast_zmod_val x).symm)
  have hnx_pos : 0 < (-x).val := Nat.pos_of_ne_zero fun h ↦
    hnx_ne (by simpa [h] using (ZMod.natCast_zmod_val (-x)).symm)
  have hmod : (x.val + (-x).val) % p = 0 := by
    have hval := ZMod.val_add x (-x)
    rw [add_neg_cancel, ZMod.val_zero] at hval
    exact hval.symm
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hq1 : q = 1 := by nlinarith
  rw [hq1, mul_one] at hq
  exact hq

private lemma sum_two_ite_mul {m : ℕ} {R : Type*} [Ring R]
    {i j : Fin m} (hji : j ≠ i) (c s : R) (x : Fin m → R) :
    (∑ t : Fin m, (if t = i then c else if t = j then s else 0) * x t) =
      c * x i + s * x j := by
  have h1 := Finset.add_sum_erase Finset.univ
    (fun t : Fin m ↦ (if t = i then c else if t = j then s else 0) * x t)
    (Finset.mem_univ i)
  rw [← h1]
  simp only [↓reduceIte]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  have h2 : (∑ t ∈ Finset.univ.erase i,
      (if t = i then c else if t = j then s else 0) * x t) = s * x j := by
    rw [Finset.sum_eq_single j]
    · simp [hji]
    · intro t ht htj
      have hti : t ≠ i := (Finset.mem_erase.mp ht).1
      simp [hti, htj]
    · intro h
      exact absurd hj_mem h
  rw [h2]

private lemma sum_three_ite_mul {m : ℕ} {R : Type*} [Ring R]
    {i j l : Fin m} (hji : j ≠ i) (hli : l ≠ i) (hjl : j ≠ l)
    (c s t : R) (x : Fin m → R) :
    (∑ u : Fin m,
        (if u = i then c else if u = j then s else if u = l then t else 0) * x u) =
      c * x i + s * x j + t * x l := by
  have h1 := Finset.add_sum_erase Finset.univ
    (fun u : Fin m ↦
      (if u = i then c else if u = j then s else if u = l then t else 0) * x u)
    (Finset.mem_univ i)
  rw [← h1]
  simp only [↓reduceIte]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  have h2 := Finset.add_sum_erase (Finset.univ.erase i)
    (fun u : Fin m ↦
      (if u = i then c else if u = j then s else if u = l then t else 0) * x u)
    hj_mem
  rw [← h2]
  simp only [hji, ↓reduceIte]
  have hl_mem : l ∈ (Finset.univ.erase i).erase j :=
    Finset.mem_erase.mpr ⟨hjl.symm, Finset.mem_erase.mpr ⟨hli, Finset.mem_univ l⟩⟩
  have h3 : (∑ u ∈ (Finset.univ.erase i).erase j,
      (if u = i then c else if u = j then s else if u = l then t else 0) * x u) = t * x l := by
    rw [Finset.sum_eq_single l]
    · simp [hli, hjl.symm]
    · intro u hu hul
      have huj : u ≠ j := (Finset.mem_erase.mp hu).1
      have hui : u ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
      simp [hui, huj, hul]
    · intro h
      exact absurd hl_mem h
  rw [h3, add_assoc]

/-! ### Part 1: Section 3 Set-up (`IsSymRep`, parity, `|A| ≥ 4`, and linear system) -/

private lemma half_filter_spec {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {A : Finset (ZMod p)} (hAsym : IsSymmetric A) :
    let H := (A.erase 0).filter (fun x : ZMod p ↦ x.val ≤ (p - 1) / 2)
    Disjoint H (H.image (fun x : ZMod p ↦ -x)) ∧
      H ∪ H.image (fun x : ZMod p ↦ -x) = A.erase 0 ∧
      H.card = A.card / 2 ∧
      (A.erase 0).card = 2 * H.card := by
  classical
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp_eq : p = 2 * ((p - 1) / 2) + 1 := by
    obtain ⟨k, rfl⟩ := hp_odd
    omega
  set H : Finset (ZMod p) := (A.erase 0).filter (fun x : ZMod p ↦ x.val ≤ (p - 1) / 2)
  set Hneg : Finset (ZMod p) := H.image (fun x : ZMod p ↦ -x)
  have hdisj : Disjoint H Hneg := by
    rw [Finset.disjoint_left]
    intro z hzH hzNeg
    rw [Finset.mem_filter, Finset.mem_erase] at hzH
    rw [Finset.mem_image] at hzNeg
    obtain ⟨y, hyH, hyz⟩ := hzNeg
    rw [Finset.mem_filter] at hyH
    have hsum : z.val + (-z).val = p := zmod_val_add_neg_val hzH.1.1
    have hny : -z = y := by rw [← hyz, neg_neg]
    rw [hny] at hsum
    omega
  have hunion : H ∪ Hneg = A.erase 0 := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_erase, H, Hneg]
    constructor
    · rintro (⟨hx, -⟩ | ⟨y, ⟨⟨hy0, hyA⟩, -⟩, rfl⟩)
      · exact hx
      · exact ⟨neg_ne_zero.mpr hy0, hAsym.neg_mem hyA⟩
    · rintro ⟨hx0, hxA⟩
      by_cases hle : x.val ≤ (p - 1) / 2
      · exact Or.inl ⟨⟨hx0, hxA⟩, hle⟩
      · refine Or.inr ⟨-x, ⟨⟨neg_ne_zero.mpr hx0, hAsym.neg_mem hxA⟩, ?_⟩, neg_neg x⟩
        have hsum : x.val + (-x).val = p := zmod_val_add_neg_val hx0
        omega
  have hcard_neg : Hneg.card = H.card := Finset.card_image_of_injective H neg_injective
  have hcard_erase : (A.erase 0).card = 2 * H.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_neg, two_mul]
  have hcard_half : H.card = A.card / 2 := by
    by_cases h0 : (0 : ZMod p) ∈ A
    · have h1 : (A.erase 0).card + 1 = A.card := Finset.card_erase_add_one h0
      omega
    · have h1 : A.erase 0 = A := Finset.erase_eq_of_notMem h0
      rw [h1] at hcard_erase
      omega
  exact ⟨hdisj, hunion, hcard_half, hcard_erase⟩

/-- For an odd prime `p` and a symmetric subset `A ⊆ ZMod p`, the nonzero part `A.erase 0` has
cardinality `2 * (A.card / 2)`. -/
theorem card_erase_zero_eq_two_mul_half {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {A : Finset (ZMod p)} (hAsym : IsSymmetric A) :
    (A.erase 0).card = 2 * (A.card / 2) := by
  obtain ⟨-, -, hhalf, herase⟩ := half_filter_spec hp2 hAsym
  rw [herase, hhalf]

/-- For an odd prime `p` and a symmetric subset `A ⊆ ZMod p`, `(A.erase 0).card` is even. -/
theorem even_card_erase_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {A : Finset (ZMod p)} (hAsym : IsSymmetric A) :
    Even (A.erase 0).card := by
  rw [card_erase_zero_eq_two_mul_half hp2 hAsym, two_mul]
  exact ⟨A.card / 2, rfl⟩

/-- For an odd prime `p` and a symmetric subset `A ⊆ ZMod p` containing `0`, `A.card` is odd and
equals `2 * (A.card / 2) + 1`. -/
theorem card_eq_two_mul_half_add_one_of_zero_mem {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {A : Finset (ZMod p)} (hAsym : IsSymmetric A) (h0 : (0 : ZMod p) ∈ A) :
    A.card = 2 * (A.card / 2) + 1 := by
  have h1 : (A.erase 0).card + 1 = A.card := Finset.card_erase_add_one h0
  have h2 := card_erase_zero_eq_two_mul_half hp2 hAsym
  omega

/-- For an odd prime `p` and a symmetric subset `A ⊆ ZMod p` not containing `0`, `A.card` is even
and equals `2 * (A.card / 2)`. -/
theorem card_eq_two_mul_half_of_zero_notMem {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {A : Finset (ZMod p)} (hAsym : IsSymmetric A) (h0 : (0 : ZMod p) ∉ A) :
    A.card = 2 * (A.card / 2) := by
  have h1 : A.erase 0 = A := Finset.erase_eq_of_notMem h0
  have h2 := card_erase_zero_eq_two_mul_half hp2 hAsym
  rwa [h1] at h2

/-- Every symmetric subset `A ⊆ ZMod p` (for an odd prime `p`) admits a symmetric half-system
representation `a : Fin (A.card / 2) → ZMod p`. -/
theorem exists_isSymRep {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {A : Finset (ZMod p)} (hAsym : IsSymmetric A) :
    ∃ a : Fin (A.card / 2) → ZMod p, IsSymRep A a := by
  classical
  set H : Finset (ZMod p) := (A.erase 0).filter (fun x : ZMod p ↦ x.val ≤ (p - 1) / 2)
  obtain ⟨hdisj, hunion, hhalf, -⟩ := half_filter_spec hp2 hAsym
  let e : H ≃ Fin (A.card / 2) := H.equivFinOfCardEq hhalf
  refine ⟨fun i ↦ (e.symm i : ZMod p), (isSymRep_iff).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i
    have hmem : (e.symm i : ZMod p) ∈ A.erase 0 := (Finset.mem_filter.mp (e.symm i).2).1
    exact (Finset.mem_erase.mp hmem).1
  · intro i
    have hmem : (e.symm i : ZMod p) ∈ A.erase 0 := (Finset.mem_filter.mp (e.symm i).2).1
    exact (Finset.mem_erase.mp hmem).2
  · intro i j hij
    refine ⟨fun heq ↦ hij (e.symm.injective (Subtype.ext heq)), fun hneg ↦ ?_⟩
    have hiH : (e.symm i : ZMod p) ∈ H := (e.symm i).2
    have hjH : (e.symm j : ZMod p) ∈ H := (e.symm j).2
    have hiNeg : (e.symm i : ZMod p) ∈ H.image (fun x : ZMod p ↦ -x) := by
      rw [Finset.mem_image]
      exact ⟨(e.symm j : ZMod p), hjH, hneg.symm⟩
    exact Finset.disjoint_left.mp hdisj hiH hiNeg
  · intro x hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      have hmem : x ∈ H ∪ H.image (fun y : ZMod p ↦ -y) := by
        rw [hunion]
        exact Finset.mem_erase.mpr ⟨hx0, hx⟩
      rcases Finset.mem_union.mp hmem with hxH | hxNeg
      · refine ⟨e ⟨x, hxH⟩, Or.inl ?_⟩
        simp
      · rw [Finset.mem_image] at hxNeg
        obtain ⟨y, hyH, hyx⟩ := hxNeg
        refine ⟨e ⟨y, hyH⟩, Or.inr ?_⟩
        simp [hyx]

/-- If `p ≥ 5` is prime and `A ⊆ ZMod p` is a nonempty symmetric subset without a unique
difference, then `4 ≤ A.card`. -/
theorem four_le_card_of_not_hasUniqueDifference {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {A : Finset (ZMod p)} (hAne : A.Nonempty) (hAsym : IsSymmetric A)
    (hno : ¬ HasUniqueDifference A) : 4 ≤ A.card := by
  by_contra hlt
  push Not at hlt
  have hpos : 1 ≤ A.card := Finset.Nonempty.card_pos hAne
  by_cases h1 : A.card = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    exact hno (hasUniqueDifference_singleton x)
  · have hhalf : A.card / 2 = 1 := by omega
    obtain ⟨a, ha⟩ := exists_isSymRep (by omega : p ≠ 2) hAsym
    obtain ⟨ha_ne, ha_mem, -, ha_cover⟩ := isSymRep_iff.mp ha
    let i0 : Fin (A.card / 2) := ⟨0, by omega⟩
    set x : ZMod p := a i0
    have hx_ne : x ≠ 0 := ha_ne i0
    have hx_mem : x ∈ A := ha_mem i0
    have hA_sub : ∀ y ∈ A, y = 0 ∨ y = x ∨ y = -x := by
      intro y hy
      rcases ha_cover y hy with rfl | ⟨j, hj⟩
      · exact Or.inl rfl
      · have hji : j = i0 := Fin.ext (by omega)
        subst hji
        exact Or.inr hj
    have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
    have h3ne : (3 : ZMod p) ≠ 0 := three_ne_zero_zmod hp5
    have h4ne : (4 : ZMod p) ≠ 0 := four_ne_zero_zmod hp5
    obtain ⟨u, hu, v, hv, hne, hsub⟩ :=
      (not_hasUniqueDifference_iff_of_isSymmetric hAsym).mp hno x hx_mem
    have hsub' : u - v = 2 * x := by simpa [two_nsmul, two_mul] using hsub
    rcases hA_sub u hu with rfl | rfl | rfl <;> rcases hA_sub v hv with rfl | rfl | rfl
    · have : (2 : ZMod p) * x = 0 := by linear_combination -hsub'
      exact (mul_eq_zero.mp this).elim h2ne hx_ne
    · have : (3 : ZMod p) * x = 0 := by linear_combination -hsub'
      exact (mul_eq_zero.mp this).elim h3ne hx_ne
    · have : x = 0 := by linear_combination -hsub'
      exact hx_ne this
    · have : x = 0 := by linear_combination -hsub'
      exact hx_ne this
    · have : (2 : ZMod p) * x = 0 := by linear_combination -hsub'
      exact (mul_eq_zero.mp this).elim h2ne hx_ne
    · exact hne.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
    · have : (3 : ZMod p) * x = 0 := by linear_combination -hsub'
      exact (mul_eq_zero.mp this).elim h3ne hx_ne
    · have : (4 : ZMod p) * x = 0 := by linear_combination -hsub'
      exact (mul_eq_zero.mp this).elim h4ne hx_ne
    · have : (2 : ZMod p) * x = 0 := by linear_combination -hsub'
      exact (mul_eq_zero.mp this).elim h2ne hx_ne

/-- Corollary of `four_le_card_of_not_hasUniqueDifference`: the half-system size `m = A.card / 2`
is at least `2`. -/
theorem two_le_half_card_of_not_hasUniqueDifference {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {A : Finset (ZMod p)} (hAne : A.Nonempty) (hAsym : IsSymmetric A)
    (hno : ¬ HasUniqueDifference A) : 2 ≤ A.card / 2 := by
  have h4 := four_le_card_of_not_hasUniqueDifference hp5 hAne hAsym hno
  omega

private lemma row_of_two_add_sign_eq_zero {p m : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {A : Finset (ZMod p)} {a : Fin m → ZMod p} (ha : IsSymRep A a) (h0 : (0 : ZMod p) ∈ A)
    {i j : Fin m} {s : ℤ} (hs : s = 1 ∨ s = -1)
    (heq : (2 : ZMod p) * a i + (s : ZMod p) * a j = 0) :
    ∃ v : Fin m → ℤ, (∑ k : Fin m, (v k : ZMod p) * a k = 0) ∧
      (IsTypeOneRowAt i v ∨ IsTypeTwoRowAt ((0 : ZMod p) ∈ A) i v) := by
  obtain ⟨ha_ne, -, -, -⟩ := isSymRep_iff.mp ha
  have h3ne : (3 : ZMod p) ≠ 0 := three_ne_zero_zmod hp5
  have hji : j ≠ i := by
    rintro rfl
    rcases hs with rfl | rfl
    · have : (3 : ZMod p) * a j = 0 := by push_cast at heq; linear_combination heq
      exact (mul_eq_zero.mp this).elim h3ne (ha_ne j)
    · have : a j = 0 := by push_cast at heq; linear_combination heq
      exact ha_ne j this
  refine ⟨fun k ↦ if k = i then 2 else if k = j then s else 0, ?_, ?_⟩
  · have hsum : (∑ k : Fin m,
        ((if k = i then (2 : ℤ) else if k = j then s else 0 : ℤ) : ZMod p) * a k) =
        (2 : ZMod p) * a i + (s : ZMod p) * a j := by
      have hcast : ∀ k : Fin m,
          ((if k = i then (2 : ℤ) else if k = j then s else 0 : ℤ) : ZMod p) =
            if k = i then (2 : ZMod p) else if k = j then (s : ZMod p) else 0 := by
        intro k
        split_ifs <;> simp
      simp_rw [hcast]
      exact sum_two_ite_mul hji (2 : ZMod p) (s : ZMod p) a
    rw [hsum, heq]
  · exact Or.inr (isTypeTwoRowAt_iff.mpr (Or.inl ⟨h0, j, s, hji, hs, rfl⟩))

private lemma row_of_case_one {p m : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {A : Finset (ZMod p)} {a : Fin m → ZMod p} (ha : IsSymRep A a)
    {i j : Fin m} {s t : ℤ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hne : (s : ZMod p) * a j ≠ -a i ∨ (t : ZMod p) * a i ≠ -a i)
    (heq : (2 : ZMod p) * a i + (s : ZMod p) * a j + (t : ZMod p) * a i = 0) :
    ∃ v : Fin m → ℤ, (∑ k : Fin m, (v k : ZMod p) * a k = 0) ∧
      (IsTypeOneRowAt i v ∨ IsTypeTwoRowAt ((0 : ZMod p) ∈ A) i v) := by
  obtain ⟨ha_ne, -, ha_disj, -⟩ := isSymRep_iff.mp ha
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h4ne : (4 : ZMod p) ≠ 0 := four_ne_zero_zmod hp5
  have hji : j ≠ i := by
    rintro rfl
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · have : (4 : ZMod p) * a j = 0 := by push_cast at heq; linear_combination heq
      exact (mul_eq_zero.mp this).elim h4ne (ha_ne j)
    · have : (2 : ZMod p) * a j = 0 := by push_cast at heq; linear_combination heq
      exact (mul_eq_zero.mp this).elim h2ne (ha_ne j)
    · have : (2 : ZMod p) * a j = 0 := by push_cast at heq; linear_combination heq
      exact (mul_eq_zero.mp this).elim h2ne (ha_ne j)
    · push_cast at hne
      exact hne.elim (fun h ↦ h (by ring)) (fun h ↦ h (by ring))
  have ht1 : t = 1 := by
    rcases ht with rfl | rfl
    · rfl
    · exfalso
      have hdisj := ha_disj i j hji.symm
      rcases hs with rfl | rfl
      · have : a i = -a j := by push_cast at heq; linear_combination heq
        exact hdisj.2 this
      · have : a i = a j := by push_cast at heq; linear_combination heq
        exact hdisj.1 this
  subst ht1
  have h3eq : (3 : ZMod p) * a i + (s : ZMod p) * a j = 0 := by
    push_cast at heq
    linear_combination heq
  refine ⟨fun k ↦ if k = i then 3 else if k = j then s else 0, ?_, ?_⟩
  · have hcast : ∀ k : Fin m,
        ((if k = i then (3 : ℤ) else if k = j then s else 0 : ℤ) : ZMod p) =
          if k = i then (3 : ZMod p) else if k = j then (s : ZMod p) else 0 := by
      intro k
      split_ifs <;> simp
    simp_rw [hcast]
    rw [sum_two_ite_mul hji (3 : ZMod p) (s : ZMod p) a, h3eq]
  · exact Or.inl (isTypeOneRowAt_iff.mpr ⟨j, s, hji, hs, rfl⟩)

private lemma row_of_two_add_sign_add_sign_eq_zero {p m : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {A : Finset (ZMod p)} {a : Fin m → ZMod p} (ha : IsSymRep A a)
    {i j l : Fin m} {s t : ℤ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hne : (s : ZMod p) * a j ≠ -a i ∨ (t : ZMod p) * a l ≠ -a i)
    (heq : (2 : ZMod p) * a i + (s : ZMod p) * a j + (t : ZMod p) * a l = 0) :
    ∃ v : Fin m → ℤ, (∑ k : Fin m, (v k : ZMod p) * a k = 0) ∧
      (IsTypeOneRowAt i v ∨ IsTypeTwoRowAt ((0 : ZMod p) ∈ A) i v) := by
  by_cases hli : l = i
  · subst hli
    exact row_of_case_one hp5 ha hs ht hne heq
  · by_cases hji : j = i
    · subst hji
      exact row_of_case_one hp5 ha ht hs hne.symm (by linear_combination heq)
    · obtain ⟨ha_ne, -, ha_disj, -⟩ := isSymRep_iff.mp ha
      have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
      have hjl : j ≠ l := by
        rintro rfl
        have hdisj := ha_disj i j (Ne.symm hji)
        rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
        · have : (2 : ZMod p) * (a i + a j) = 0 := by push_cast at heq; linear_combination heq
          rcases mul_eq_zero.mp this with h2 | hij
          · exact h2ne h2
          · exact hdisj.2 (eq_neg_of_add_eq_zero_left hij)
        · have : (2 : ZMod p) * a i = 0 := by push_cast at heq; linear_combination heq
          exact (mul_eq_zero.mp this).elim h2ne (ha_ne i)
        · have : (2 : ZMod p) * a i = 0 := by push_cast at heq; linear_combination heq
          exact (mul_eq_zero.mp this).elim h2ne (ha_ne i)
        · have : (2 : ZMod p) * (a i - a j) = 0 := by push_cast at heq; linear_combination heq
          rcases mul_eq_zero.mp this with h2 | hij
          · exact h2ne h2
          · exact hdisj.1 (sub_eq_zero.mp hij)
      refine ⟨fun k ↦ if k = i then 2 else if k = j then s else if k = l then t else 0, ?_, ?_⟩
      · have hcast : ∀ k : Fin m,
            ((if k = i then (2 : ℤ) else if k = j then s else if k = l then t else 0 : ℤ) :
              ZMod p) =
              if k = i then (2 : ZMod p) else if k = j then (s : ZMod p)
                else if k = l then (t : ZMod p) else 0 := by
          intro k
          split_ifs <;> simp
        simp_rw [hcast]
        rw [sum_three_ite_mul hji hli hjl (2 : ZMod p) (s : ZMod p) (t : ZMod p) a, heq]
      · exact Or.inr (isTypeTwoRowAt_iff.mpr (Or.inr ⟨j, l, s, t, hji, hli, hjl, hs, ht, rfl⟩))

private lemma exists_row_of_isSymRep {p m : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {A : Finset (ZMod p)} (hAsym : IsSymmetric A) (hno : ¬ HasUniqueDifference A)
    {a : Fin m → ZMod p} (ha : IsSymRep A a) (i : Fin m) :
    ∃ v : Fin m → ℤ, (∑ k : Fin m, (v k : ZMod p) * a k = 0) ∧
      (IsTypeOneRowAt i v ∨ IsTypeTwoRowAt ((0 : ZMod p) ∈ A) i v) := by
  obtain ⟨ha_ne, ha_mem, -, ha_cover⟩ := isSymRep_iff.mp ha
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  obtain ⟨u, hu, w, hw, hne, hsub⟩ :=
    (not_hasUniqueDifference_iff_of_isSymmetric hAsym).mp hno (a i) (ha_mem i)
  have hu' : -u ∈ A := hAsym.neg_mem hu
  have heq : (2 : ZMod p) * a i + (-u) + w = 0 := by
    have hsub' : u - w = (2 : ZMod p) * a i := by simpa [two_nsmul, two_mul] using hsub
    linear_combination -hsub'
  have hne' : -u ≠ -a i ∨ w ≠ -a i := by
    rcases hne with h1 | h2
    · exact Or.inl (fun h ↦ h1 (by linear_combination -h))
    · exact Or.inr h2
  have hrep : ∀ x ∈ A, x = 0 ∨
      ∃ (j : Fin m) (s : ℤ), (s = 1 ∨ s = -1) ∧ x = (s : ZMod p) * a j := by
    intro x hx
    rcases ha_cover x hx with rfl | ⟨j, rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨j, 1, Or.inl rfl, by simp⟩
    · exact Or.inr ⟨j, -1, Or.inr rfl, by simp⟩
  rcases hrep (-u) hu' with hu0 | ⟨j, s, hs, hu_eq⟩
  · have h0A : (0 : ZMod p) ∈ A := hu0 ▸ hu'
    rcases hrep w hw with hw0 | ⟨l, t, ht, hw_eq⟩
    · rw [hu0, hw0, add_zero, add_zero] at heq
      exact absurd heq (mul_ne_zero h2ne (ha_ne i))
    · rw [hu0, hw_eq, add_zero] at heq
      exact row_of_two_add_sign_eq_zero hp5 ha h0A ht heq
  · rcases hrep w hw with hw0 | ⟨l, t, ht, hw_eq⟩
    · have h0A : (0 : ZMod p) ∈ A := hw0 ▸ hw
      rw [hu_eq, hw0, add_zero] at heq
      exact row_of_two_add_sign_eq_zero hp5 ha h0A hs heq
    · rw [hu_eq, hw_eq] at heq hne'
      exact row_of_two_add_sign_add_sign_eq_zero hp5 ha hs ht hne' heq

/-- Given any symmetric half-representation `a : Fin m → ZMod p` of a symmetric subset `A ⊆ ZMod p`
without a unique difference (`p ≥ 5` prime), there exists an `m × m` integer coefficient matrix `M`
satisfying `IsCoeffMatrix A a M`, with every row of type 1 or type 2. -/
theorem exists_coeffMatrix_of_isSymRep {p m : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {A : Finset (ZMod p)} (hAsym : IsSymmetric A) (hno : ¬ HasUniqueDifference A)
    {a : Fin m → ZMod p} (ha : IsSymRep A a) :
    ∃ M : Matrix (Fin m) (Fin m) ℤ, IsCoeffMatrix A a M := by
  classical
  have hrows : ∀ i : Fin m, ∃ v : Fin m → ℤ, (∑ k : Fin m, (v k : ZMod p) * a k = 0) ∧
      (IsTypeOneRowAt i v ∨ IsTypeTwoRowAt ((0 : ZMod p) ∈ A) i v) :=
    fun i ↦ exists_row_of_isSymRep hp5 hAsym hno ha i
  choose row hrow_eq hrow_type using hrows
  refine ⟨Matrix.of row, isCoeffMatrix_iff.mpr ⟨ha, ?_, ?_⟩⟩
  · intro i
    exact hrow_eq i
  · intro i
    exact hrow_type i

/-- For a prime `p ≥ 5` and a symmetric subset `A ⊆ ZMod p` without a unique difference, there
exist a symmetric half-representation `a : Fin (A.card / 2) → ZMod p` and an integer coefficient
matrix `M` satisfying `IsCoeffMatrix A a M`. -/
theorem exists_coeffMatrix_of_not_hasUniqueDifference {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {A : Finset (ZMod p)} (hAsym : IsSymmetric A) (hno : ¬ HasUniqueDifference A) :
    ∃ (a : Fin (A.card / 2) → ZMod p) (M : Matrix (Fin (A.card / 2)) (Fin (A.card / 2)) ℤ),
      IsCoeffMatrix A a M := by
  obtain ⟨a, ha⟩ := exists_isSymRep (by omega : p ≠ 2) hAsym
  obtain ⟨M, hM⟩ := exists_coeffMatrix_of_isSymRep hp5 hAsym hno ha
  exact ⟨a, M, hM⟩

/-! ### Part 2: Section 4 — Theorem 4.1 (Smith Normal Form minor congruence) -/

/-- The rational rank of a square `m × m` integer matrix is at most `m`. -/
theorem rank_map_rat_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) :
    (M.map (Int.castRingHom ℚ)).rank ≤ m :=
  Matrix.rank_le_width _

/-- The rational rank of a coefficient matrix `M` with `1 ≤ m` is at least `1`. -/
theorem rank_pos_of_isCoeffMatrix {p m : ℕ}
    {A : Finset (ZMod p)} {a : Fin m → ZMod p} {M : Matrix (Fin m) (Fin m) ℤ}
    (hm : 1 ≤ m) (hM : IsCoeffMatrix A a M) :
    1 ≤ (M.map (Int.castRingHom ℚ)).rank := by
  by_contra hlt
  have hr0 : (M.map (Int.castRingHom ℚ)).rank = 0 := by omega
  have hrange : LinearMap.range (M.map (Int.castRingHom ℚ)).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp hr0
  let i0 : Fin m := ⟨0, by omega⟩
  have hmem : (M.map (Int.castRingHom ℚ)) *ᵥ Pi.single i0 (1 : ℚ) ∈
      LinearMap.range (M.map (Int.castRingHom ℚ)).mulVecLin :=
    ⟨Pi.single i0 (1 : ℚ), rfl⟩
  rw [hrange, Submodule.mem_bot] at hmem
  have hval : ((M.map (Int.castRingHom ℚ)) *ᵥ Pi.single i0 (1 : ℚ)) i0 = 0 :=
    congrFun hmem i0
  have hdiag : ((M.map (Int.castRingHom ℚ)) *ᵥ Pi.single i0 (1 : ℚ)) i0 = (M i0 i0 : ℚ) := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hdiag] at hval
  have hM0 : M i0 i0 = 0 := Int.cast_eq_zero.mp hval
  rcases (isCoeffMatrix_iff.mp hM).2.2 i0 with h1 | h2
  · have := h1.apply_self
    omega
  · have := h2.apply_self
    omega

private lemma map_mul_ringHom {l m n : ℕ} {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) :
    (A * B).map f = A.map f * B.map f := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

private lemma map_one_ringHom {m : ℕ} {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) :
    ((1 : Matrix (Fin m) (Fin m) R).map f) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij]

private lemma map_mulVec_ringHom {l m : ℕ} {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (A : Matrix (Fin l) (Fin m) R) (v : Fin m → R) :
    (fun i ↦ f ((A *ᵥ v) i)) = A.map f *ᵥ (fun j ↦ f (v j)) := by
  ext i
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

private lemma isUnit_det_map_gl {m : ℕ} {R : Type*} [CommRing R]
    (f : ℤ →+* R) (U : GL (Fin m) ℤ) :
    IsUnit (((U : Matrix (Fin m) (Fin m) ℤ).map f).det) := by
  change IsUnit (f.mapMatrix (U : Matrix (Fin m) (Fin m) ℤ)).det
  rw [← f.map_det]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp U.isUnit).map f

private lemma rectDiagonal_eq_diagonal_ite {m r : ℕ} {R : Type*} [Zero R] (d : Fin r → R) :
    Matrix.rectDiagonal m m d =
      Matrix.diagonal (fun i : Fin m ↦ if h : (i : ℕ) < r then d ⟨i, h⟩ else 0) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : (i : ℕ) < r
    · rw [Matrix.rectDiagonal_apply_same m m d i i rfl hi, Matrix.diagonal_apply_eq]
      simp [hi]
    · rw [Matrix.rectDiagonal_apply_of_ge m m d (Nat.le_of_not_lt hi), Matrix.diagonal_apply_eq]
      simp [hi]
  · rw [Matrix.rectDiagonal_apply_ne m m d (Fin.val_ne_of_ne hij), Matrix.diagonal_apply_ne _ hij]

private lemma map_rectDiagonal {m r : ℕ} {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (d : Fin r → R) :
    (Matrix.rectDiagonal m m d).map f =
      Matrix.diagonal (fun i : Fin m ↦ if h : (i : ℕ) < r then f (d ⟨i, h⟩) else 0) := by
  rw [rectDiagonal_eq_diagonal_ite]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.map_apply, Matrix.diagonal_apply_eq]
    split_ifs <;> simp
  · simp [Matrix.map_apply, Matrix.diagonal_apply_ne _ hij]

private lemma card_fin_filter_lt {m r : ℕ} (hrm : r ≤ m) :
    (Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < r)).card = r := by
  have heq : Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < r) =
      Finset.univ.image (Fin.castLE hrm) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      exact ⟨⟨i.1, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.2
  rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hrm), Finset.card_fin]

private lemma rank_eq_of_rect_smith_normal_form {m r : ℕ} (hrm : r ≤ m)
    {M : Matrix (Fin m) (Fin m) ℤ} {U V : GL (Fin m) ℤ} {d : Fin r → ℤ}
    (hd_pos : ∀ i : Fin r, 0 < d i)
    (hSNF : (U : Matrix (Fin m) (Fin m) ℤ) * M * (V : Matrix (Fin m) (Fin m) ℤ) =
      Matrix.rectDiagonal m m d) :
    (M.map (Int.castRingHom ℚ)).rank = r := by
  classical
  let f := Int.castRingHom ℚ
  have hmap : (U : Matrix (Fin m) (Fin m) ℤ).map f * M.map f *
      (V : Matrix (Fin m) (Fin m) ℤ).map f = (Matrix.rectDiagonal m m d).map f := by
    rw [← map_mul_ringHom, ← map_mul_ringHom, hSNF]
  have hrank_eq : (M.map f).rank = ((Matrix.rectDiagonal m m d).map f).rank := by
    rw [← hmap,
      Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_map_gl f V),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_map_gl f U)]
  rw [hrank_eq, map_rectDiagonal, Matrix.rank_diagonal, Fintype.card_subtype]
  have hfilt : (Finset.univ.filter (fun i : Fin m ↦
      (if h : (i : ℕ) < r then f (d ⟨i, h⟩) else 0) ≠ 0)) =
      Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < r) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : (i : ℕ) < r
    · simp only [hi, ↓reduceDIte, iff_true, ne_eq, f]
      exact Int.cast_ne_zero.mpr (ne_of_gt (hd_pos ⟨i, hi⟩))
    · simp [hi]
  rw [hfilt, card_fin_filter_lt hrm]

private lemma not_exists_int_lift_sol {p m : ℕ}
    {A : Finset (ZMod p)} {a : Fin m → ZMod p} {M : Matrix (Fin m) (Fin m) ℤ}
    (hm : 1 ≤ m) (hM : IsCoeffMatrix A a M)
    {y : Fin m → ℤ} (hMy : M *ᵥ y = 0) (hy_mod : ∀ j : Fin m, (y j : ZMod p) = a j) :
    False := by
  obtain ⟨hrep, -, hrows⟩ := isCoeffMatrix_iff.mp hM
  obtain ⟨ha_ne, -, ha_disj, -⟩ := isSymRep_iff.mp hrep
  have hy_pos : ∀ j : Fin m, 0 < |y j| := by
    intro j
    apply abs_pos.mpr
    intro h0
    have := hy_mod j
    rw [h0, Int.cast_zero] at this
    exact ha_ne j this.symm
  have hy_abs_ne : ∀ i j : Fin m, i ≠ j → |y i| ≠ |y j| := by
    intro i j hij habs
    rcases abs_eq_abs.mp habs with heq | hneg
    · have : a i = a j := by rw [← hy_mod i, ← hy_mod j, heq]
      exact (ha_disj i j hij).1 this
    · have : a i = -a j := by rw [← hy_mod i, ← hy_mod j, hneg, Int.cast_neg]
      exact (ha_disj i j hij).2 this
  have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨k, -, hk_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin m)) (fun j : Fin m ↦ |y j|) huniv_ne
  have hk_pos : 0 < |y k| := hy_pos k
  have hk_strict : ∀ j : Fin m, j ≠ k → |y j| < |y k| := fun j hjk ↦
    lt_of_le_of_ne (hk_max j (Finset.mem_univ j)) (hy_abs_ne j k hjk)
  have hrow_eq : ∑ j : Fin m, M k j * y j = 0 := by
    have := congrFun hMy k
    simpa [Matrix.mulVec, dotProduct] using this
  rcases hrows k with h1 | h2
  · obtain ⟨j, s, hjk, hs, hMk⟩ := isTypeOneRowAt_iff.mp h1
    have hsum : 3 * y k + s * y j = 0 := by
      have h' := sum_two_ite_mul hjk (3 : ℤ) s y
      rw [hMk] at hrow_eq
      linarith
    have hjk_lt : |y j| < |y k| := hk_strict j hjk
    have habs_eq : 3 * |y k| = |y j| := by
      have h3 : (3 : ℤ) * y k = -(s * y j) := by linarith
      have := congrArg (fun z : ℤ ↦ |z|) h3
      rw [abs_mul, abs_neg, abs_mul] at this
      rcases hs with rfl | rfl <;> norm_num at this <;> linarith
    linarith
  · rcases isTypeTwoRowAt_iff.mp h2 with ⟨-, j, s, hjk, hs, hMk⟩ |
        ⟨j, l, s, t, hjk, hlk, hjl, hs, ht, hMk⟩
    · have hsum : 2 * y k + s * y j = 0 := by
        have h' := sum_two_ite_mul hjk (2 : ℤ) s y
        rw [hMk] at hrow_eq
        linarith
      have hjk_lt : |y j| < |y k| := hk_strict j hjk
      have habs_eq : 2 * |y k| = |y j| := by
        have h2' : (2 : ℤ) * y k = -(s * y j) := by linarith
        have := congrArg (fun z : ℤ ↦ |z|) h2'
        rw [abs_mul, abs_neg, abs_mul] at this
        rcases hs with rfl | rfl <;> norm_num at this <;> linarith
      linarith
    · have hsum : 2 * y k + s * y j + t * y l = 0 := by
        have h' := sum_three_ite_mul hjk hlk hjl (2 : ℤ) s t y
        rw [hMk] at hrow_eq
        linarith
      have hjk_lt : |y j| < |y k| := hk_strict j hjk
      have hlk_lt : |y l| < |y k| := hk_strict l hlk
      have habs_le : 2 * |y k| ≤ |y j| + |y l| := by
        have h2' : (2 : ℤ) * y k = -(s * y j) + -(t * y l) := by linarith
        have h1 : |2 * y k| ≤ |-(s * y j)| + |-(t * y l)| := by
          rw [h2']
          exact abs_add_le _ _
        rw [abs_mul, abs_neg, abs_mul, abs_neg, abs_mul] at h1
        rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num at h1 <;> linarith
      linarith

private lemma exists_invariant_factor_dvd_of_snf {p m r : ℕ} [Fact p.Prime]
    {A : Finset (ZMod p)} {a : Fin m → ZMod p} {M : Matrix (Fin m) (Fin m) ℤ}
    (hm : 1 ≤ m) (hM : IsCoeffMatrix A a M)
    {U V : GL (Fin m) ℤ} {d : Fin r → ℤ}
    (hSNF : (U : Matrix (Fin m) (Fin m) ℤ) * M * (V : Matrix (Fin m) (Fin m) ℤ) =
      Matrix.rectDiagonal m m d) :
    ∃ i : Fin r, (p : ℤ) ∣ d i := by
  by_contra hndvd
  push Not at hndvd
  let f := Int.castRingHom (ZMod p)
  set C : Matrix (Fin m) (Fin m) ℤ := ((V⁻¹ : GL (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ)
  set Cinv : Matrix (Fin m) (Fin m) ℤ := (V : Matrix (Fin m) (Fin m) ℤ)
  set B : Matrix (Fin m) (Fin m) ℤ := ((U⁻¹ : GL (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ)
  have hCCinv : C * Cinv = 1 := by
    change ((V⁻¹ : GL (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ) * (V : Matrix (Fin m) (Fin m) ℤ) = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hCinvC : Cinv * C = 1 := by
    change (V : Matrix (Fin m) (Fin m) ℤ) * ((V⁻¹ : GL (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hBU : B * (U : Matrix (Fin m) (Fin m) ℤ) = 1 := by
    change ((U⁻¹ : GL (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ) * (U : Matrix (Fin m) (Fin m) ℤ) = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hUM : (U : Matrix (Fin m) (Fin m) ℤ) * M = Matrix.rectDiagonal m m d * C := by
    calc (U : Matrix (Fin m) (Fin m) ℤ) * M
        = (U : Matrix (Fin m) (Fin m) ℤ) * M * (Cinv * C) := by rw [hCinvC, Matrix.mul_one]
      _ = ((U : Matrix (Fin m) (Fin m) ℤ) * M * Cinv) * C := by simp only [Matrix.mul_assoc]
      _ = Matrix.rectDiagonal m m d * C := by rw [hSNF]
  have hM_fac : M = B * (Matrix.rectDiagonal m m d * C) := by
    calc M = (B * (U : Matrix (Fin m) (Fin m) ℤ)) * M := by rw [hBU, Matrix.one_mul]
      _ = B * ((U : Matrix (Fin m) (Fin m) ℤ) * M) := by rw [Matrix.mul_assoc]
      _ = B * (Matrix.rectDiagonal m m d * C) := by rw [hUM]
  let b : Fin m → ZMod p := C.map f *ᵥ a
  have hDb : (Matrix.rectDiagonal m m d).map f *ᵥ b = 0 := by
    calc (Matrix.rectDiagonal m m d).map f *ᵥ (C.map f *ᵥ a)
        = ((Matrix.rectDiagonal m m d).map f * C.map f) *ᵥ a := by rw [Matrix.mulVec_mulVec]
      _ = (Matrix.rectDiagonal m m d * C).map f *ᵥ a := by rw [← map_mul_ringHom]
      _ = ((U : Matrix (Fin m) (Fin m) ℤ) * M).map f *ᵥ a := by rw [← hUM]
      _ = ((U : Matrix (Fin m) (Fin m) ℤ).map f * M.map f) *ᵥ a := by rw [map_mul_ringHom]
      _ = (U : Matrix (Fin m) (Fin m) ℤ).map f *ᵥ (M.map f *ᵥ a) := by rw [Matrix.mulVec_mulVec]
      _ = (U : Matrix (Fin m) (Fin m) ℤ).map f *ᵥ 0 := by rw [hM.mulVec_eq_zero]
      _ = 0 := Matrix.mulVec_zero _
  have hb_zero : ∀ i : Fin m, (i : ℕ) < r → b i = 0 := by
    intro i hi
    have h0 := congrFun hDb i
    rw [map_rectDiagonal, Matrix.mulVec_diagonal] at h0
    simp only [hi, ↓reduceDIte, Pi.zero_apply] at h0
    have hd_ne : f (d ⟨i, hi⟩) ≠ 0 := by
      intro hd0
      exact hndvd ⟨i, hi⟩ ((ZMod.intCast_zmod_eq_zero_iff_dvd (d ⟨i, hi⟩) p).mp hd0)
    exact (mul_eq_zero.mp h0).resolve_left hd_ne
  let c : Fin m → ℤ := fun i ↦ ((b i).val : ℤ)
  have hc_mod : ∀ i : Fin m, f (c i) = b i := by
    intro i
    simp [c, f]
  have hc_zero : ∀ i : Fin m, (i : ℕ) < r → c i = 0 := by
    intro i hi
    simp [c, hb_zero i hi]
  let y : Fin m → ℤ := Cinv *ᵥ c
  have hDc : Matrix.rectDiagonal m m d *ᵥ c = 0 := by
    ext i
    rw [Matrix.rectDiagonal_mulVec_apply]
    simp only [Pi.zero_apply]
    split_ifs with h
    · rw [hc_zero ⟨i, h.2⟩ h.1, mul_zero]
    · rfl
  have hMy : M *ᵥ y = 0 := by
    calc M *ᵥ y
        = (B * (Matrix.rectDiagonal m m d * C)) *ᵥ (Cinv *ᵥ c) := by rw [hM_fac]
      _ = B *ᵥ (Matrix.rectDiagonal m m d *ᵥ ((C * Cinv) *ᵥ c)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = B *ᵥ (Matrix.rectDiagonal m m d *ᵥ c) := by rw [hCCinv, Matrix.one_mulVec]
      _ = B *ᵥ 0 := by rw [hDc]
      _ = 0 := Matrix.mulVec_zero _
  have hy_mod : ∀ j : Fin m, (y j : ZMod p) = a j := by
    have hfun : (fun j : Fin m ↦ f (y j)) = a := by
      calc (fun j : Fin m ↦ f ((Cinv *ᵥ c) j))
          = Cinv.map f *ᵥ (fun j : Fin m ↦ f (c j)) := map_mulVec_ringHom f Cinv c
        _ = Cinv.map f *ᵥ b := by congr 1; funext j; exact hc_mod j
        _ = (Cinv.map f * C.map f) *ᵥ a := by rw [Matrix.mulVec_mulVec]
        _ = (Cinv * C).map f *ᵥ a := by rw [← map_mul_ringHom]
        _ = (1 : Matrix (Fin m) (Fin m) ℤ).map f *ᵥ a := by rw [hCinvC]
        _ = 1 *ᵥ a := by rw [map_one_ringHom]
        _ = a := Matrix.one_mulVec a
    intro j
    exact congrFun hfun j
  exact not_exists_int_lift_sol hm hM hMy hy_mod

/-- In any integer Smith normal form `U * M * V = rectDiagonal m m d` of a coefficient matrix `M`
with `1 ≤ m`, the rank `r` is positive and `p` divides the largest invariant factor
`d ⟨r - 1, _⟩`. -/
theorem prime_dvd_last_invariant_factor_of_isCoeffMatrix {p m r : ℕ} [Fact p.Prime]
    {A : Finset (ZMod p)} {a : Fin m → ZMod p} {M : Matrix (Fin m) (Fin m) ℤ}
    (hm : 1 ≤ m) (hM : IsCoeffMatrix A a M)
    {U V : GL (Fin m) ℤ} {d : Fin r → ℤ}
    (hd_dvd : ∀ i j : Fin r, i ≤ j → d i ∣ d j)
    (hSNF : (U : Matrix (Fin m) (Fin m) ℤ) * M * (V : Matrix (Fin m) (Fin m) ℤ) =
      Matrix.rectDiagonal m m d) :
    ∃ hr : 1 ≤ r, (p : ℤ) ∣ d ⟨r - 1, by omega⟩ := by
  obtain ⟨i, hi_dvd⟩ := exists_invariant_factor_dvd_of_snf hm hM hSNF
  have hr : 1 ≤ r := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact Fin.elim0 i)
  refine ⟨hr, dvd_trans hi_dvd (hd_dvd i ⟨r - 1, by omega⟩ ?_)⟩
  exact Nat.le_sub_one_of_lt i.2

/-- If `M` is the `m × m` integer coefficient matrix (`1 ≤ m`) of the homogeneous linear system
associated to a symmetric subset `A ⊆ ZMod p`, and `r = (M.map (Int.castRingHom ℚ)).rank`, then
every `r × r` minor of `M` is divisible by `p`. -/
theorem prime_dvd_minor_of_isCoeffMatrix {p m : ℕ} [Fact p.Prime]
    {A : Finset (ZMod p)} {a : Fin m → ZMod p} {M : Matrix (Fin m) (Fin m) ℤ}
    (hm : 1 ≤ m) (hM : IsCoeffMatrix A a M)
    (ρ κ : Fin (M.map (Int.castRingHom ℚ)).rank → Fin m) :
    (p : ℤ) ∣ (M.submatrix ρ κ).det := by
  classical
  obtain ⟨r', -, hr'm, U, V, d, hd_pos, -, hSNF⟩ := Matrix.exists_rect_smith_normal_form M
  have hr_eq : (M.map (Int.castRingHom ℚ)).rank = r' :=
    rank_eq_of_rect_smith_normal_form hr'm hd_pos hSNF
  obtain ⟨i0, hi0_dvd⟩ := exists_invariant_factor_dvd_of_snf hm hM hSNF
  let f := Int.castRingHom (ZMod p)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change f (M.submatrix ρ κ).det = 0
  rw [f.map_det_submatrix M ρ κ]
  by_contra hdet
  have hsub_rank : ((M.map f).submatrix ρ κ).rank = (M.map (Int.castRingHom ℚ)).rank := by
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
  have hle_M : (M.map (Int.castRingHom ℚ)).rank ≤ (M.map f).rank := by
    rw [← hsub_rank]
    exact Matrix.rank_submatrix_le (M.map f) ρ κ
  have hmap_SNF : (U : Matrix (Fin m) (Fin m) ℤ).map f * M.map f *
      (V : Matrix (Fin m) (Fin m) ℤ).map f = (Matrix.rectDiagonal m m d).map f := by
    rw [← map_mul_ringHom, ← map_mul_ringHom, hSNF]
  have hrank_M : (M.map f).rank = ((Matrix.rectDiagonal m m d).map f).rank := by
    rw [← hmap_SNF,
      Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_map_gl f V),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_map_gl f U)]
  let w : Fin m → ZMod p := fun i ↦ if h : (i : ℕ) < r' then f (d ⟨i, h⟩) else 0
  have hrank_D : ((Matrix.rectDiagonal m m d).map f).rank =
      (Finset.univ.filter (fun i : Fin m ↦ w i ≠ 0)).card := by
    rw [map_rectDiagonal, Matrix.rank_diagonal, Fintype.card_subtype]
  set T : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ w i ≠ 0)
  set S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < r')
  have hTS : T ⊂ S := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ i, ?_⟩
      by_contra hge
      exact hi.2 (by simp [w, hge])
    · intro heq
      let j0 : Fin m := ⟨i0.1, lt_of_lt_of_le i0.2 hr'm⟩
      have hj0_S : j0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j0, i0.2⟩
      rw [← heq, Finset.mem_filter] at hj0_S
      have h0 : w j0 = 0 := by
        simp only [w, j0, i0.2, ↓reduceDIte, f]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (d i0) p).mpr hi0_dvd
      exact hj0_S.2 h0
  have hlt : T.card < r' := by
    calc T.card < S.card := Finset.card_lt_card hTS
      _ = r' := card_fin_filter_lt hr'm
  omega

/-! ### Part 3: Nonsingular maximal-rank submatrix extraction -/

private lemma exists_row_embedding_linearIndependent {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℚ) :
    ∃ ρ : Fin A.rank ↪ Fin k, LinearIndependent ℚ (A.submatrix ρ id).row := by
  classical
  obtain ⟨κ, f, hf_inj, hspan, hli⟩ := exists_linearIndependent' ℚ A.row
  have hfin : Finite κ := Finite.of_injective f hf_inj
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = A.rank := by
    rw [A.rank_eq_finrank_span_row, ← hspan, finrank_span_eq_card hli]
  let e : Fin A.rank ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  let ρ : Fin A.rank ↪ Fin k := ⟨f ∘ e, hf_inj.comp e.injective⟩
  refine ⟨ρ, ?_⟩
  have hrow : (A.submatrix ρ id).row = (A.row ∘ f) ∘ e := by
    ext i j
    rfl
  rw [hrow]
  exact hli.comp e e.injective

/-- Every square integer matrix `M : Matrix (Fin m) (Fin m) ℤ` of rational rank `r` contains an
`r × r` submatrix with nonzero integer determinant. -/
theorem exists_nonsingular_submatrix_of_rank {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) :
    let r := (M.map (Int.castRingHom ℚ)).rank
    ∃ (ρ κ : Fin r ↪ Fin m), (M.submatrix ρ κ).det ≠ 0 := by
  let f := Int.castRingHom ℚ
  let A : Matrix (Fin m) (Fin m) ℚ := M.map f
  obtain ⟨ρ, hρ⟩ := exists_row_embedding_linearIndependent A
  let B : Matrix (Fin A.rank) (Fin m) ℚ := A.submatrix ρ id
  have hBrank : B.rank = A.rank := by
    rw [hρ.rank_matrix, Fintype.card_fin]
  have hBTrank : Bᵀ.rank = A.rank := by
    rw [Matrix.rank_transpose, hBrank]
  obtain ⟨κ', hκ'⟩ := exists_row_embedding_linearIndependent Bᵀ
  let e : Fin A.rank ≃ Fin Bᵀ.rank := Fin.castOrderIso hBTrank.symm |>.toEquiv
  let κ : Fin A.rank ↪ Fin m := e.toEmbedding.trans κ'
  refine ⟨ρ, κ, ?_⟩
  have hC_li : LinearIndependent ℚ ((A.submatrix ρ κ)ᵀ).row := by
    have hrow : ((A.submatrix ρ κ)ᵀ).row = (Bᵀ.submatrix κ' id).row ∘ e := by
      ext i j
      rfl
    rw [hrow]
    exact hκ'.comp e e.injective
  have hC_det : (A.submatrix ρ κ).det ≠ 0 := by
    rw [← Matrix.det_transpose]
    intro h0
    obtain ⟨v, hv_ne, hv_eq⟩ := (Matrix.exists_vecMul_eq_zero_iff (M := (A.submatrix ρ κ)ᵀ)).mpr h0
    have hinj := Matrix.vecMul_injective_iff.mpr hC_li
    exact hv_ne (hinj (by simpa using hv_eq))
  intro hM0
  apply hC_det
  rw [← f.map_det_submatrix M ρ κ, hM0, map_zero]

end Papers.arxiv_1902_05195

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steven S Poon, "Partition function of the cyclic group", arXiv:1906.00366,
https://arxiv.org/abs/1906.00366. Original paper copyright (c) 2019 The author. Released under
the CC BY license (International 4.0) (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.Nat.Factorization.Basic
public import Papers.arxiv_1906_00366.Defs
public import TauCeti.Analysis.Fourier.ZMod

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Complex

/-!
# Generating Polynomial $F_m(x, y, z)$ and Root-of-Unity Evaluations

This module formalizes the generating polynomial $F_m(x, y, z)$ for distinct-part integer
partitions with bounded part size, the divisor-endomorphism fiber decomposition
$d \mapsto d / (u, d)$, and the closed-form product and coefficient expansions of
$F_m(1, \lambda_m^u, z)$ at $m$-th roots of unity.

## Main declarations

- **Generating polynomial $F_m(x, y, z)$**: `Papers.arxiv_1906_00366.fPoly`,
  `Papers.arxiv_1906_00366.fPoly_def`, `Papers.arxiv_1906_00366.fPoly_zero`,
  `Papers.arxiv_1906_00366.fPoly_one`, `Papers.arxiv_1906_00366.fPoly_of_two_le`,
  `Papers.arxiv_1906_00366.fPoly_succ_of_pos`,
  `Papers.arxiv_1906_00366.one_add_mul_fPoly_one`,
  `Papers.arxiv_1906_00366.fPoly_one_eq_sum`.
- **Divisor endomorphism $d \mapsto d / \gcd(u, d)$**: `Papers.arxiv_1906_00366.divisorEndo`,
  `Papers.arxiv_1906_00366.divisorEndo_def`,
  `Papers.arxiv_1906_00366.coprimeFactorPart`,
  `Papers.arxiv_1906_00366.coprimeFactorPart_def`,
  `Papers.arxiv_1906_00366.commonFactorPart`,
  `Papers.arxiv_1906_00366.commonFactorPart_def`,
  `Papers.arxiv_1906_00366.image_divisorEndo`,
  `Papers.arxiv_1906_00366.mem_divisors_and_divisorEndo_eq_iff`,
  `Papers.arxiv_1906_00366.divisorEndo_fiber_inj`,
  `Papers.arxiv_1906_00366.sum_totient_fiber_divisorEndo`.
- **Root-of-unity evaluations of $F_m(1, \lambda_m^u, z)$**:
  `Papers.arxiv_1906_00366.rootOfUnity`, `Papers.arxiv_1906_00366.rootOfUnity_def`,
  `Papers.arxiv_1906_00366.rootOfUnity_eq_exp`,
  `Papers.arxiv_1906_00366.isPrimitiveRoot_rootOfUnity`,
  `Papers.arxiv_1906_00366.one_add_mul_fPoly_one_rootOfUnity`,
  `Papers.arxiv_1906_00366.fPoly_one_rootOfUnity`,
  `Papers.arxiv_1906_00366.fPoly_one_rootOfUnity_eq_sum`.

## Source correspondence

Corresponds to `stevenspoon2019partition.tex`
(`arXiv:1906.00366`):

- : `Papers.arxiv_1906_00366.fPoly` and its recurrence lemmas.
- : `Papers.arxiv_1906_00366.fPoly_one_eq_sum`.
- : `Papers.arxiv_1906_00366.divisorEndo`,
  `Papers.arxiv_1906_00366.image_divisorEndo`,
  `Papers.arxiv_1906_00366.mem_divisors_and_divisorEndo_eq_iff`, and
  `Papers.arxiv_1906_00366.sum_totient_fiber_divisorEndo`.
- : `Papers.arxiv_1906_00366.one_add_mul_fPoly_one_rootOfUnity` and
  `Papers.arxiv_1906_00366.fPoly_one_rootOfUnity`.
- : `Papers.arxiv_1906_00366.fPoly_one_rootOfUnity_eq_sum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1906_00366

/-! ### The generating polynomial $F_m(x, y, z)$ -/

/-- Generating polynomial $F_m(x, y, z) = \prod_{j=1}^{m-1} (x + z y^j)$ for $m \ge 1$,
with the convention $F_0(x, y, z) = 0$ and $F_1(x, y, z) = 1$. -/
def fPoly (m : ℕ) (x y z : ℂ) : ℂ :=
  if m = 0 then 0 else ∏ j ∈ Finset.Icc 1 (m - 1), (x + z * y ^ j)

/-- Definitional unfolding of `fPoly`. -/
theorem fPoly_def (m : ℕ) (x y z : ℂ) :
    fPoly m x y z = if m = 0 then 0 else ∏ j ∈ Finset.Icc 1 (m - 1), (x + z * y ^ j) := rfl

@[simp, grind =]
theorem fPoly_zero (x y z : ℂ) : fPoly 0 x y z = 0 := rfl

@[simp, grind =]
theorem fPoly_one (x y z : ℂ) : fPoly 1 x y z = 1 := by
  simp [fPoly]

/-- Product representation of $F_m(x, y, z)$ for $m \ge 2$. -/
theorem fPoly_of_two_le {m : ℕ} (hm : 2 ≤ m) (x y z : ℂ) :
    fPoly m x y z = ∏ j ∈ Finset.Icc 1 (m - 1), (x + z * y ^ j) := by
  have hm0 : m ≠ 0 := by omega
  simp [fPoly, hm0]

/-- Multiplicative step recurrence $F_{m+1}(x, y, z) = F_m(x, y, z) (x + z y^m)$ for $m > 0$. -/
theorem fPoly_succ_of_pos {m : ℕ} (hm : 0 < m) (x y z : ℂ) :
    fPoly (m + 1) x y z = fPoly m x y z * (x + z * y ^ m) := by
  have hm0 : m ≠ 0 := hm.ne'
  have hm1 : m + 1 ≠ 0 := by omega
  simp only [fPoly, hm0, hm1, ↓reduceIte, Nat.add_sub_cancel]
  have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
  rw [hIcc, Finset.prod_insert hnot, mul_comm]

/-- For $m > 0$, multiplying $F_m(1, y, z)$ by $(1 + z)$ includes the $j = 0$ factor
$\prod_{j=0}^{m-1} (1 + z y^j)$. -/
theorem one_add_mul_fPoly_one {m : ℕ} (hm : 0 < m) (y z : ℂ) :
    (1 + z) * fPoly m 1 y z = ∏ j ∈ Finset.range m, (1 + z * y ^ j) := by
  have hm0 : m ≠ 0 := hm.ne'
  simp only [fPoly, hm0, ↓reduceIte]
  have hrange : Finset.range m = insert 0 (Finset.Icc 1 (m - 1)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnot : 0 ∉ Finset.Icc 1 (m - 1) := by simp
  rw [hrange, Finset.prod_insert hnot]
  simp

/-! ### Generating function expansion for $q_{m-1,t}(n)$ -/

private lemma card_powersetCard_Icc_notMem_top (M t n : ℕ) :
    (((Finset.Icc 1 (M + 1)).powersetCard t).filter
        (fun S ↦ S.sum id = n ∧ M + 1 ∉ S)).card =
      (((Finset.Icc 1 M).powersetCard t).filter (fun S ↦ S.sum id = n)).card := by
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hsub, hcard⟩, hsum, hnot⟩
    refine ⟨⟨fun x hx ↦ ?_, hcard⟩, hsum⟩
    have hxI := hsub hx
    have hxne : x ≠ M + 1 := fun h ↦ hnot (h ▸ hx)
    omega
  · rintro ⟨⟨hsub, hcard⟩, hsum⟩
    refine ⟨⟨fun x hx ↦ ⟨(hsub hx).1, by have := (hsub hx).2; omega⟩, hcard⟩, hsum, ?_⟩
    intro hm
    have := (hsub hm).2
    omega

private lemma card_powersetCard_Icc_mem_top_zero (M n : ℕ) :
    (((Finset.Icc 1 (M + 1)).powersetCard 0).filter
        (fun S ↦ S.sum id = n ∧ M + 1 ∈ S)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS
  rw [Finset.powersetCard_zero, Finset.mem_singleton] at hS
  subst hS
  simp

private lemma card_powersetCard_Icc_mem_top_lt (M t n : ℕ) (hn : n < M + 1) :
    (((Finset.Icc 1 (M + 1)).powersetCard (t + 1)).filter
        (fun S ↦ S.sum id = n ∧ M + 1 ∈ S)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS
  rintro ⟨hsum, hmem⟩
  have hle : M + 1 ≤ S.sum id := by
    rw [← Finset.add_sum_erase S id hmem, id_eq]
    omega
  omega

private lemma card_powersetCard_Icc_mem_top_add (M t k : ℕ) :
    (((Finset.Icc 1 (M + 1)).powersetCard (t + 1)).filter
        (fun S ↦ S.sum id = k + (M + 1) ∧ M + 1 ∈ S)).card =
      (((Finset.Icc 1 M).powersetCard t).filter (fun T ↦ T.sum id = k)).card := by
  refine Finset.card_bij (fun S _ ↦ S.erase (M + 1)) ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    rcases hS with ⟨⟨hsub, hcard⟩, hsum, hmem⟩
    have hTsub : S.erase (M + 1) ⊆ Finset.Icc 1 M := fun x hx ↦ by
      rcases Finset.mem_erase.mp hx with ⟨hxne, hxS⟩
      have hxI := Finset.mem_Icc.mp (hsub hxS)
      exact Finset.mem_Icc.mpr ⟨hxI.1, by omega⟩
    have hTcard : (S.erase (M + 1)).card = t := by
      rw [Finset.card_erase_of_mem hmem, hcard]
      simp
    have hTsum : (S.erase (M + 1)).sum id = k := by
      have hser := Finset.add_sum_erase S id hmem
      simp only [id_eq] at hser hsum ⊢
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hTsub, hTcard⟩, hTsum⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    have h1 := (Finset.mem_filter.mp hS₁).2.2
    have h2 := (Finset.mem_filter.mp hS₂).2.2
    rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    rcases hT with ⟨⟨hsub, hcard⟩, hsum⟩
    have hnot : M + 1 ∉ T := fun hm ↦ by
      have := (Finset.mem_Icc.mp (hsub hm)).2
      omega
    refine ⟨insert (M + 1) T, ?_, Finset.erase_insert hnot⟩
    have hSsub : insert (M + 1) T ⊆ Finset.Icc 1 (M + 1) :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
        fun x hx ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hsub hx)).1,
          by have := (Finset.mem_Icc.mp (hsub hx)).2; omega⟩⟩
    have hScard : (insert (M + 1) T).card = t + 1 := by
      rw [Finset.card_insert_of_notMem hnot, hcard]
    have hSsum : (insert (M + 1) T).sum id = k + (M + 1) := by
      rw [Finset.sum_insert hnot]
      simp only [id_eq] at hsum ⊢
      omega
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hSsub, hScard⟩, hSsum, Finset.mem_insert_self _ _⟩

private lemma intPartixCount_succ_max_part (M t n : ℕ) :
    intPartixCount ((M + 1 : ℕ) : ℤ) (t : ℤ) (n : ℤ) =
      intPartixCount (M : ℤ) (t : ℤ) (n : ℤ) +
        intPartixCount (M : ℤ) ((t : ℤ) - 1) ((n : ℤ) - ((M + 1 : ℕ) : ℤ)) := by
  rw [intPartixCount_nat_eq_card_powersetCard, intPartixCount_nat_eq_card_powersetCard]
  let F := ((Finset.Icc 1 (M + 1)).powersetCard t).filter (fun S ↦ S.sum id = n)
  have hsplit : F = F.filter (fun S ↦ M + 1 ∉ S) ∪ F.filter (fun S ↦ M + 1 ∈ S) := by
    ext S
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint (F.filter (fun S ↦ M + 1 ∉ S)) (F.filter (fun S ↦ M + 1 ∈ S)) := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hcard_split : F.card =
      (F.filter (fun S ↦ M + 1 ∉ S)).card + (F.filter (fun S ↦ M + 1 ∈ S)).card := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hsplit]
  have hnot_eq : (F.filter (fun S ↦ M + 1 ∉ S)).card =
      (((Finset.Icc 1 M).powersetCard t).filter (fun S ↦ S.sum id = n)).card := by
    have hfilt : F.filter (fun S ↦ M + 1 ∉ S) =
        ((Finset.Icc 1 (M + 1)).powersetCard t).filter (fun S ↦ S.sum id = n ∧ M + 1 ∉ S) := by
      ext S; simp [F, and_assoc]
    rw [hfilt, card_powersetCard_Icc_notMem_top]
  rw [hcard_split, hnot_eq]
  congr 1
  have hmem_filt : F.filter (fun S ↦ M + 1 ∈ S) =
      ((Finset.Icc 1 (M + 1)).powersetCard t).filter (fun S ↦ S.sum id = n ∧ M + 1 ∈ S) := by
    ext S; simp [F, and_assoc]
  rw [hmem_filt]
  rcases t with _ | t
  · have ht1 : (0 : ℤ) - 1 < 0 := by omega
    simp only [Nat.cast_zero]
    rw [card_powersetCard_Icc_mem_top_zero, intPartixCount_of_mid_neg _ ht1]
  · by_cases hn : n < M + 1
    · have hn1 : (n : ℤ) - ((M + 1 : ℕ) : ℤ) < 0 := by omega
      rw [card_powersetCard_Icc_mem_top_lt M t n hn, intPartixCount_of_right_neg _ _ hn1]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hn)
      have ht1 : ((t + 1 : ℕ) : ℤ) - 1 = (t : ℤ) := by push_cast; ring
      have hn1 : ((k + (M + 1) : ℕ) : ℤ) - ((M + 1 : ℕ) : ℤ) = (k : ℤ) := by omega
      rw [ht1, hn1, card_powersetCard_Icc_mem_top_add, intPartixCount_nat_eq_card_powersetCard]

private lemma tri_le_succ (M : ℕ) : M * (M + 1) / 2 ≤ (M + 1) * (M + 2) / 2 :=
  Nat.div_le_div_right (by nlinarith)

private lemma tri_add_succ (M : ℕ) : M * (M + 1) / 2 + (M + 1) = (M + 1) * (M + 2) / 2 := by
  have hdiv : 2 ∣ M * (M + 1) := Even.two_dvd (Nat.even_mul_succ_self M)
  obtain ⟨k, hk⟩ := hdiv
  rw [hk, Nat.mul_div_cancel_left k (by decide : 0 < 2)]
  have hmul : (M + 1) * (M + 2) = 2 * (k + (M + 1)) := by
    calc (M + 1) * (M + 2) = M * (M + 1) + 2 * (M + 1) := by ring
      _ = 2 * (k + (M + 1)) := by rw [hk]; ring
  rw [hmul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- Generating-function expansion $F_m(1, y, z) = \sum_{n, t} q_{m-1, t}(n)\, y^n z^t$ for
$m > 0$. -/
theorem fPoly_one_eq_sum {m : ℕ} (hm : 0 < m) (y z : ℂ) :
    fPoly m 1 y z =
      ∑ n ∈ Finset.Icc 0 ((m - 1) * m / 2),
        ∑ t ∈ Finset.Icc 0 (m - 1),
          (intPartixCount ((m : ℤ) - 1) t n : ℂ) * y ^ n * z ^ t := by
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, m = M + 1 := ⟨m - 1, by omega⟩
  have hm_sub : ((M + 1 : ℕ) : ℤ) - 1 = (M : ℤ) := by push_cast; ring
  simp only [Nat.add_sub_cancel, hm_sub]
  clear hm hm_sub
  induction M with
  | zero =>
    simp
  | succ M ih =>
    rw [fPoly_succ_of_pos (Nat.succ_pos M), ih, Nat.succ_eq_add_one]
    set S : ℂ := ∑ n ∈ Finset.Icc 0 (M * (M + 1) / 2),
      ∑ t ∈ Finset.Icc 0 M, (intPartixCount (M : ℤ) (t : ℤ) (n : ℤ) : ℂ) * y ^ n * z ^ t
    have hsplit_sum :
        (∑ n ∈ Finset.Icc 0 ((M + 1) * (M + 2) / 2),
          ∑ t ∈ Finset.Icc 0 (M + 1),
            (intPartixCount ((M + 1 : ℕ) : ℤ) (t : ℤ) (n : ℤ) : ℂ) * y ^ n * z ^ t) =
        (∑ n ∈ Finset.Icc 0 ((M + 1) * (M + 2) / 2),
          ∑ t ∈ Finset.Icc 0 (M + 1),
            (intPartixCount (M : ℤ) (t : ℤ) (n : ℤ) : ℂ) * y ^ n * z ^ t) +
        (∑ n ∈ Finset.Icc 0 ((M + 1) * (M + 2) / 2),
          ∑ t ∈ Finset.Icc 0 (M + 1),
            (intPartixCount (M : ℤ) ((t : ℤ) - 1) ((n : ℤ) - ((M + 1 : ℕ) : ℤ)) : ℂ) *
              y ^ n * z ^ t) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [intPartixCount_succ_max_part]
      push_cast
      ring
    have hfirst :
        (∑ n ∈ Finset.Icc 0 ((M + 1) * (M + 2) / 2),
          ∑ t ∈ Finset.Icc 0 (M + 1),
            (intPartixCount (M : ℤ) (t : ℤ) (n : ℤ) : ℂ) * y ^ n * z ^ t) = S := by
      have hinner : ∀ n : ℕ,
          (∑ t ∈ Finset.Icc 0 (M + 1),
            (intPartixCount (M : ℤ) (t : ℤ) (n : ℤ) : ℂ) * y ^ n * z ^ t) =
          ∑ t ∈ Finset.Icc 0 M,
            (intPartixCount (M : ℤ) (t : ℤ) (n : ℤ) : ℂ) * y ^ n * z ^ t := by
        intro n
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.le_succ M)) fun t ht hnot ↦ ?_
        rw [Finset.mem_Icc] at ht hnot
        have hlt : (M : ℤ) < (t : ℤ) := by omega
        rw [intPartixCount_eq_zero_of_lt_t (Int.natCast_nonneg M) hlt]
        simp
      simp_rw [hinner]
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (tri_le_succ M)) fun n hn hnot ↦ ?_
      rw [Finset.mem_Icc] at hn hnot
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hgt : (M : ℤ) * ((M : ℤ) + 1) / 2 < (n : ℤ) := by
        have hcast : ((M * (M + 1) / 2 : ℕ) : ℤ) = (M : ℤ) * ((M : ℤ) + 1) / 2 := by
          push_cast; rfl
        omega
      rw [intPartixCount_eq_zero_of_n_gt (Int.natCast_nonneg M) hgt]
      simp
    have hsecond :
        (∑ n ∈ Finset.Icc 0 ((M + 1) * (M + 2) / 2),
          ∑ t ∈ Finset.Icc 0 (M + 1),
            (intPartixCount (M : ℤ) ((t : ℤ) - 1) ((n : ℤ) - ((M + 1 : ℕ) : ℤ)) : ℂ) *
              y ^ n * z ^ t) =
        z * y ^ (M + 1) * S := by
      have hinner : ∀ n : ℕ,
          (∑ t ∈ Finset.Icc 0 (M + 1),
            (intPartixCount (M : ℤ) ((t : ℤ) - 1) ((n : ℤ) - ((M + 1 : ℕ) : ℤ)) : ℂ) *
              y ^ n * z ^ t) =
          ∑ t' ∈ Finset.Icc 0 M,
            (intPartixCount (M : ℤ) (t' : ℤ) ((n : ℤ) - ((M + 1 : ℕ) : ℤ)) : ℂ) *
              y ^ n * z ^ (t' + 1) := by
        intro n
        have hIcc : Finset.Icc 0 (M + 1) = insert 0 (Finset.Icc 1 (M + 1)) := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hz0 : intPartixCount (M : ℤ) ((0 : ℤ) - 1) ((n : ℤ) - ((M + 1 : ℕ) : ℤ)) = 0 :=
          intPartixCount_of_mid_neg _ (by omega) _
        simp only [Nat.cast_zero]
        rw [hz0]
        simp only [Nat.cast_zero, zero_mul, zero_add]
        refine Finset.sum_bij (fun t _ ↦ t - 1)
          (fun t ht ↦ by
            have := Finset.mem_Icc.mp ht
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun t₁ ht₁ t₂ ht₂ h ↦ by
            have h1 := Finset.mem_Icc.mp ht₁
            have h2 := Finset.mem_Icc.mp ht₂
            omega)
          (fun t' ht' ↦ by
            have h1 := Finset.mem_Icc.mp ht'
            exact ⟨t' + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun t ht ↦ by
            have h1 := Finset.mem_Icc.mp ht
            have ht_sub : (t : ℤ) - 1 = ((t - 1 : ℕ) : ℤ) := by omega
            have ht_add : t - 1 + 1 = t := by omega
            rw [ht_sub, ht_add])
      simp_rw [hinner]
      have houter :
          (∑ n ∈ Finset.Icc 0 ((M + 1) * (M + 2) / 2),
            ∑ t' ∈ Finset.Icc 0 M,
              (intPartixCount (M : ℤ) (t' : ℤ) ((n : ℤ) - ((M + 1 : ℕ) : ℤ)) : ℂ) *
                y ^ n * z ^ (t' + 1)) =
          ∑ n' ∈ Finset.Icc 0 (M * (M + 1) / 2),
            ∑ t' ∈ Finset.Icc 0 M,
              (intPartixCount (M : ℤ) (t' : ℤ) (n' : ℤ) : ℂ) *
                y ^ (n' + (M + 1)) * z ^ (t' + 1) := by
        have htri_ge : M + 1 ≤ (M + 1) * (M + 2) / 2 :=
          (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by nlinarith)
        have hIcc_n : Finset.Icc 0 ((M + 1) * (M + 2) / 2) =
            Finset.Icc 0 M ∪ Finset.Icc (M + 1) ((M + 1) * (M + 2) / 2) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj_n : Disjoint (Finset.Icc 0 M) (Finset.Icc (M + 1) ((M + 1) * (M + 2) / 2)) := by
          rw [Finset.disjoint_left]; intro n h1 h2
          rw [Finset.mem_Icc] at h1 h2; omega
        rw [hIcc_n, Finset.sum_union hdisj_n]
        have hlow :
            ∑ n ∈ Finset.Icc 0 M,
              ∑ t' ∈ Finset.Icc 0 M,
                (intPartixCount (M : ℤ) (t' : ℤ) ((n : ℤ) - ((M + 1 : ℕ) : ℤ)) : ℂ) *
                  y ^ n * z ^ (t' + 1) = 0 := by
          refine Finset.sum_eq_zero fun n hn ↦ Finset.sum_eq_zero fun t' _ ↦ ?_
          have h1 := (Finset.mem_Icc.mp hn).2
          rw [intPartixCount_of_right_neg _ _ (by omega)]
          simp
        rw [hlow, zero_add]
        refine Finset.sum_bij (fun n _ ↦ n - (M + 1))
          (fun n hn ↦ by
            have h1 := Finset.mem_Icc.mp hn
            have htri := tri_add_succ M
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun n₁ hn₁ n₂ hn₂ h ↦ by
            have h1 := Finset.mem_Icc.mp hn₁
            have h2 := Finset.mem_Icc.mp hn₂
            omega)
          (fun n' hn' ↦ by
            have h1 := Finset.mem_Icc.mp hn'
            have htri := tri_add_succ M
            exact ⟨n' + (M + 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun n hn ↦ by
            have h1 := Finset.mem_Icc.mp hn
            have hn_sub : (n : ℤ) - ((M + 1 : ℕ) : ℤ) = ((n - (M + 1) : ℕ) : ℤ) := by omega
            have hn_add : n - (M + 1) + (M + 1) = n := by omega
            rw [hn_sub, hn_add])
      rw [houter]
      simp only [S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n' _ ↦ Finset.sum_congr rfl fun t' _ ↦ ?_
      rw [pow_add, pow_succ]
      ring
    rw [hsplit_sum, hfirst, hsecond]
    ring

/-! ### Divisor endomorphism $d \mapsto d / \gcd(u, d)$ and fiber decomposition -/

/-- Divisor endomorphism $H_{m,u}(d) = d / \gcd(u, d)$ sending divisors of $m$ to divisors
of $m / \gcd(u, m)$. -/
def divisorEndo (u d : ℕ) : ℕ :=
  d / Nat.gcd u d

/-- Definitional unfolding of `divisorEndo`. -/
theorem divisorEndo_def (u d : ℕ) : divisorEndo u d = d / Nat.gcd u d := rfl

/-- Coprime prime-power part $u_\perp$ of $u$ relative to $d'$: the product of prime-power
factors $p^{v_p(u)}$ of $u$ for primes $p$ coprime to $d'$ (and `0` when $u = 0$). -/
def coprimeFactorPart (u d' : ℕ) : ℕ :=
  if u = 0 then 0
  else ∏ p ∈ u.primeFactors.filter (fun p ↦ Nat.Coprime p d'), p ^ u.factorization p

/-- Definitional unfolding of `coprimeFactorPart`. -/
theorem coprimeFactorPart_def (u d' : ℕ) :
    coprimeFactorPart u d' =
      if u = 0 then 0
      else ∏ p ∈ u.primeFactors.filter (fun p ↦ Nat.Coprime p d'), p ^ u.factorization p := rfl

/-- Common-factor prime-power part $u_\parallel = u / u_\perp$ of $u$ relative to $d'$. -/
def commonFactorPart (u d' : ℕ) : ℕ :=
  u / coprimeFactorPart u d'

/-- Definitional unfolding of `commonFactorPart`. -/
theorem commonFactorPart_def (u d' : ℕ) :
    commonFactorPart u d' = u / coprimeFactorPart u d' := rfl

private lemma coprimeFactorPart_pos {u : ℕ} (hu : 0 < u) (d' : ℕ) :
    0 < coprimeFactorPart u d' := by
  rw [coprimeFactorPart_def]
  simp only [hu.ne', ↓reduceIte]
  refine Finset.prod_pos fun p hp ↦ ?_
  have hp_prime : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
  exact pow_pos hp_prime.pos _

private lemma commonFactorPart_eq_prod {u : ℕ} (hu : 0 < u) (d' : ℕ) :
    commonFactorPart u d' =
      ∏ p ∈ u.primeFactors.filter (fun p ↦ ¬ Nat.Coprime p d'), p ^ u.factorization p := by
  have hsplit : u =
      (∏ p ∈ u.primeFactors.filter (fun p ↦ Nat.Coprime p d'), p ^ u.factorization p) *
        (∏ p ∈ u.primeFactors.filter (fun p ↦ ¬ Nat.Coprime p d'), p ^ u.factorization p) := by
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_primeFactors_pow_factorization hu.ne'
  rw [commonFactorPart_def, coprimeFactorPart_def]
  simp only [hu.ne', ↓reduceIte]
  have hpos :
      0 < ∏ p ∈ u.primeFactors.filter (fun p ↦ Nat.Coprime p d'), p ^ u.factorization p := by
    simpa [coprimeFactorPart_def, hu.ne'] using coprimeFactorPart_pos hu d'
  conv_lhs => arg 1; rw [hsplit]
  exact Nat.mul_div_cancel_left _ hpos

private lemma commonFactorPart_pos {u : ℕ} (hu : 0 < u) (d' : ℕ) :
    0 < commonFactorPart u d' := by
  rw [commonFactorPart_eq_prod hu]
  refine Finset.prod_pos fun p hp ↦ ?_
  have hp_prime : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
  exact pow_pos hp_prime.pos _

private lemma coprimeFactorPart_mul_commonFactorPart {u : ℕ} (hu : 0 < u) (d' : ℕ) :
    coprimeFactorPart u d' * commonFactorPart u d' = u := by
  rw [coprimeFactorPart_def]
  simp only [hu.ne', ↓reduceIte]
  rw [commonFactorPart_eq_prod hu, Finset.prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization hu.ne').symm

private lemma coprimeFactorPart_coprime_right {u : ℕ} (hu : 0 < u) (d' : ℕ) :
    Nat.Coprime (coprimeFactorPart u d') d' := by
  rw [coprimeFactorPart_def]
  simp only [hu.ne', ↓reduceIte]
  refine Nat.Coprime.prod_left fun p hp ↦ ?_
  exact (Finset.mem_filter.mp hp).2.pow_left _

private lemma coprimeFactorPart_coprime_commonFactorPart {u : ℕ} (hu : 0 < u) (d' : ℕ) :
    Nat.Coprime (coprimeFactorPart u d') (commonFactorPart u d') := by
  rw [coprimeFactorPart_def]
  simp only [hu.ne', ↓reduceIte]
  rw [commonFactorPart_eq_prod hu]
  refine Nat.Coprime.prod_left fun p hp ↦ Nat.Coprime.prod_right fun q hq ↦ ?_
  have hp_mem := Finset.mem_filter.mp hp
  have hq_mem := Finset.mem_filter.mp hq
  have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp_mem.1).1
  have hq_prime : q.Prime := (Nat.mem_primeFactors.mp hq_mem.1).1
  have hpq : p ≠ q := fun h ↦ hq_mem.2 (h ▸ hp_mem.2)
  exact ((Nat.coprime_primes hp_prime hq_prime).mpr hpq).pow _ _

private lemma coprimeFactorPart_facts {u : ℕ} (hu : 0 < u) (d' : ℕ) :
    u = coprimeFactorPart u d' * commonFactorPart u d' ∧
      Nat.Coprime (coprimeFactorPart u d') (commonFactorPart u d') ∧
      Nat.Coprime (coprimeFactorPart u d') d' :=
  ⟨(coprimeFactorPart_mul_commonFactorPart hu d').symm,
    coprimeFactorPart_coprime_commonFactorPart hu d',
    coprimeFactorPart_coprime_right hu d'⟩

private lemma prime_dvd_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {p : ℕ} (hp : p.Prime) (h : p ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact absurd h hp.not_dvd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with hfa | hfs
    · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
    · obtain ⟨x, hx, hfx⟩ := ih hfs
      exact ⟨x, Finset.mem_insert_of_mem hx, hfx⟩

private lemma prime_dvd_right_of_dvd_commonFactorPart {u : ℕ} (hu : 0 < u) (d' : ℕ)
    {p : ℕ} (hp : p.Prime) (hpd : p ∣ commonFactorPart u d') : p ∣ d' := by
  rw [commonFactorPart_eq_prod hu] at hpd
  obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod _ _ hp hpd
  have hq_mem := Finset.mem_filter.mp hq
  have hq_prime : q.Prime := (Nat.mem_primeFactors.mp hq_mem.1).1
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp (hp.dvd_of_dvd_pow hpq)
  rw [heq]
  exact hq_prime.coprime_iff_not_dvd.not_left.mp hq_mem.2

private lemma commonFactorPart_dvd_of_dvd_div_gcd {m u d' : ℕ} (hm : 0 < m) (hu : 0 < u)
    (hd' : d' ∣ m / Nat.gcd u m) : commonFactorPart u d' ∣ m := by
  have hg_pos : 0 < Nat.gcd u m := Nat.gcd_pos_of_pos_left m hu
  have hg_dvd : Nat.gcd u m ∣ m := Nat.gcd_dvd_right u m
  have hpar_dvd_u : commonFactorPart u d' ∣ u :=
    ⟨coprimeFactorPart u d', by rw [mul_comm, coprimeFactorPart_mul_commonFactorPart hu]⟩
  rw [← Nat.factorization_le_iff_dvd (commonFactorPart_pos hu d').ne' hm.ne']
  intro p
  by_cases hp : p.Prime
  · by_cases hpd : p ∣ commonFactorPart u d'
    · have hp_dvd_d' : p ∣ d' := prime_dvd_right_of_dvd_commonFactorPart hu d' hp hpd
      have hquot_pos : 0 < m / Nat.gcd u m := Nat.div_pos (Nat.le_of_dvd hm hg_dvd) hg_pos
      have hd'_pos : 0 < d' := Nat.pos_of_dvd_of_pos hd' hquot_pos
      have hv_d' : 1 ≤ d'.factorization p :=
        (hp.dvd_iff_one_le_factorization hd'_pos.ne').mp hp_dvd_d'
      have hv_le_quot : d'.factorization p ≤ (m / Nat.gcd u m).factorization p :=
        (Nat.factorization_le_iff_dvd hd'_pos.ne' hquot_pos.ne').mpr hd' p
      rw [Nat.factorization_div hg_dvd, Finsupp.tsub_apply, Nat.factorization_gcd hu.ne' hm.ne',
        Finsupp.inf_apply] at hv_le_quot
      have hv_par_le_u : (commonFactorPart u d').factorization p ≤ u.factorization p :=
        (Nat.factorization_le_iff_dvd (commonFactorPart_pos hu d').ne' hu.ne').mpr hpar_dvd_u p
      omega
    · have h0 : (commonFactorPart u d').factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hpd
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma divisorEndo_mul_fiber {u d' dPerp : ℕ} (hu : 0 < u)
    (hdPerp : dPerp ∣ coprimeFactorPart u d') :
    divisorEndo u (dPerp * commonFactorPart u d' * d') = d' := by
  set uPerp := coprimeFactorPart u d'
  set uPar := commonFactorPart u d'
  obtain ⟨hu_eq, hcop1, hcop2⟩ := coprimeFactorPart_facts hu d'
  have hcop_left : Nat.Coprime uPerp (uPar * d') := hcop1.mul_right hcop2
  have hcop_right : Nat.Coprime uPar dPerp := hcop1.symm.coprime_dvd_right hdPerp
  have hgcd : Nat.gcd u (dPerp * uPar * d') = dPerp * uPar := by
    have h1 : Nat.gcd (dPerp * (uPar * d')) uPerp = dPerp := by
      rw [hcop_left.symm.gcd_mul_right_cancel]
      exact Nat.gcd_eq_left hdPerp
    have h2 : Nat.gcd (dPerp * (uPar * d')) uPar = uPar := by
      rw [hcop_right.symm.gcd_mul_left_cancel]
      exact Nat.gcd_eq_right (dvd_mul_right uPar d')
    calc Nat.gcd u (dPerp * uPar * d')
        = Nat.gcd (dPerp * (uPar * d')) (uPerp * uPar) := by
          rw [hu_eq, mul_assoc dPerp uPar d', Nat.gcd_comm]
      _ = Nat.gcd (dPerp * (uPar * d')) uPerp * Nat.gcd (dPerp * (uPar * d')) uPar :=
          hcop1.gcd_mul (dPerp * (uPar * d'))
      _ = dPerp * uPar := by rw [h1, h2]
  rw [divisorEndo_def, hgcd, Nat.mul_div_cancel_left _ (mul_pos (Nat.pos_of_dvd_of_pos hdPerp
    (coprimeFactorPart_pos hu d')) (commonFactorPart_pos hu d'))]

/-- For positive integers $m$ and $u$, the image of the divisors of $m$ under
$d \mapsto d / \gcd(u, d)$ equals the set of divisors of $m / \gcd(u, m)$. -/
theorem image_divisorEndo {m u : ℕ} (hm : 0 < m) (hu : 0 < u) :
    m.divisors.image (divisorEndo u) = (m / Nat.gcd u m).divisors := by
  have hg_pos : 0 < Nat.gcd u m := Nat.gcd_pos_of_pos_left m hu
  have hg_dvd : Nat.gcd u m ∣ m := Nat.gcd_dvd_right u m
  have hquot_pos : 0 < m / Nat.gcd u m := Nat.div_pos (Nat.le_of_dvd hm hg_dvd) hg_pos
  ext d'
  simp only [Finset.mem_image, Nat.mem_divisors]
  constructor
  · rintro ⟨d, ⟨hd_dvd, _⟩, rfl⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hm
    have hg1_pos : 0 < Nat.gcd u d := Nat.gcd_pos_of_pos_left d hu
    have hg1_dvd_d : Nat.gcd u d ∣ d := Nat.gcd_dvd_right u d
    refine ⟨?_, hquot_pos.ne'⟩
    obtain ⟨k, hk⟩ := hd_dvd
    have hcop_gcd : Nat.Coprime (u / Nat.gcd u d) (d / Nat.gcd u d) :=
      Nat.coprime_div_gcd_div_gcd hg1_pos
    have hgcd_mul : Nat.gcd u (d * k) ∣ Nat.gcd u d * k := by
      have hu_fac : u = Nat.gcd u d * (u / Nat.gcd u d) :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_left u d)).symm
      have hd_fac : d = Nat.gcd u d * (d / Nat.gcd u d) :=
        (Nat.mul_div_cancel' hg1_dvd_d).symm
      conv_lhs =>
        arg 1
        rw [hu_fac]
      conv_lhs =>
        arg 2
        rw [hd_fac, mul_assoc]
      rw [Nat.gcd_mul_left, Nat.gcd_comm (u / Nat.gcd u d),
        hcop_gcd.symm.gcd_mul_left_cancel, Nat.gcd_comm]
      exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_left _ _)
    have hmul_dvd : d * Nat.gcd u m ∣ m * Nat.gcd u d := by
      calc d * Nat.gcd u m = d * Nat.gcd u (d * k) := by rw [hk]
        _ ∣ d * (Nat.gcd u d * k) := Nat.mul_dvd_mul_left d hgcd_mul
        _ = (d * k) * Nat.gcd u d := by ring
        _ = m * Nat.gcd u d := by rw [hk]
    have hstep1 : divisorEndo u d * Nat.gcd u m ∣ m := by
      refine Nat.dvd_of_mul_dvd_mul_right hg1_pos ?_
      calc divisorEndo u d * Nat.gcd u m * Nat.gcd u d
          = (divisorEndo u d * Nat.gcd u d) * Nat.gcd u m := by ring
        _ = d * Nat.gcd u m := by rw [divisorEndo_def, Nat.div_mul_cancel hg1_dvd_d]
        _ ∣ m * Nat.gcd u d := hmul_dvd
    refine Nat.dvd_of_mul_dvd_mul_right hg_pos ?_
    rwa [Nat.div_mul_cancel hg_dvd]
  · rintro ⟨hd'_dvd, _⟩
    have hd'_pos : 0 < d' := Nat.pos_of_dvd_of_pos hd'_dvd hquot_pos
    refine ⟨1 * commonFactorPart u d' * d', ⟨?_, hm.ne'⟩,
      divisorEndo_mul_fiber hu (one_dvd _)⟩
    rw [one_mul]
    have hd'_dvd_m : d' ∣ m := hd'_dvd.trans (Nat.div_dvd_of_dvd hg_dvd)
    rw [← Nat.factorization_le_iff_dvd
      (mul_pos (commonFactorPart_pos hu d') hd'_pos).ne' hm.ne']
    intro p
    rw [Nat.factorization_mul (commonFactorPart_pos hu d').ne' hd'_pos.ne', Finsupp.add_apply]
    by_cases hp : p.Prime
    · by_cases hpd : p ∣ commonFactorPart u d'
      · have hp_dvd_d' : p ∣ d' := prime_dvd_right_of_dvd_commonFactorPart hu d' hp hpd
        have hpar_dvd_u : commonFactorPart u d' ∣ u :=
          ⟨coprimeFactorPart u d', by rw [mul_comm, coprimeFactorPart_mul_commonFactorPart hu]⟩
        have hv_par_le_u : (commonFactorPart u d').factorization p ≤ u.factorization p :=
          (Nat.factorization_le_iff_dvd (commonFactorPart_pos hu d').ne' hu.ne').mpr hpar_dvd_u p
        have hv_d' : 1 ≤ d'.factorization p :=
          (hp.dvd_iff_one_le_factorization hd'_pos.ne').mp hp_dvd_d'
        have hv_le_quot : d'.factorization p ≤ (m / Nat.gcd u m).factorization p :=
          (Nat.factorization_le_iff_dvd hd'_pos.ne' hquot_pos.ne').mpr hd'_dvd p
        rw [Nat.factorization_div hg_dvd, Finsupp.tsub_apply, Nat.factorization_gcd hu.ne' hm.ne',
          Finsupp.inf_apply] at hv_le_quot
        omega
      · have h0 : (commonFactorPart u d').factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hpd
        have hv_le_m : d'.factorization p ≤ m.factorization p :=
          (Nat.factorization_le_iff_dvd hd'_pos.ne' hm.ne').mpr hd'_dvd_m p
        omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Characterization of the preimage fiber $\{d \mid m : d / \gcd(u, d) = d'\}$: a divisor
$d \mid m$ satisfies $d / \gcd(u, d) = d'$ if and only if $d = d_\perp u_\parallel d'$ for some
$d_\perp \mid \gcd(m, u_\perp)$. -/
theorem mem_divisors_and_divisorEndo_eq_iff {m u d d' : ℕ} (hm : 0 < m) (hu : 0 < u)
    (hd' : d' ∈ (m / Nat.gcd u m).divisors) :
    d ∈ m.divisors ∧ divisorEndo u d = d' ↔
      ∃ dPerp ∈ (Nat.gcd m (coprimeFactorPart u d')).divisors,
        d = dPerp * commonFactorPart u d' * d' := by
  have hg_pos : 0 < Nat.gcd u m := Nat.gcd_pos_of_pos_left m hu
  have hg_dvd : Nat.gcd u m ∣ m := Nat.gcd_dvd_right u m
  have hquot_pos : 0 < m / Nat.gcd u m := Nat.div_pos (Nat.le_of_dvd hm hg_dvd) hg_pos
  have hd'_dvd : d' ∣ m / Nat.gcd u m := (Nat.mem_divisors.mp hd').1
  have hd'_pos : 0 < d' := Nat.pos_of_dvd_of_pos hd'_dvd hquot_pos
  set uPerp := coprimeFactorPart u d'
  set uPar := commonFactorPart u d'
  obtain ⟨hu_eq, hcop1, hcop2⟩ := coprimeFactorPart_facts hu d'
  constructor
  · rintro ⟨hd_mem, hendo⟩
    have hd_dvd_m : d ∣ m := (Nat.mem_divisors.mp hd_mem).1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_m hm
    have hg1_pos : 0 < Nat.gcd u d := Nat.gcd_pos_of_pos_left d hu
    have hg1_dvd_d : Nat.gcd u d ∣ d := Nat.gcd_dvd_right u d
    have hd_eq_gcd_d' : d = Nat.gcd u d * d' := by
      calc d = d / Nat.gcd u d * Nat.gcd u d := (Nat.div_mul_cancel hg1_dvd_d).symm
        _ = divisorEndo u d * Nat.gcd u d := rfl
        _ = d' * Nat.gcd u d := by rw [hendo]
        _ = Nat.gcd u d * d' := mul_comm _ _
    have huPar_dvd_gcd : uPar ∣ Nat.gcd u d := by
      refine Nat.dvd_gcd ⟨uPerp, by rw [mul_comm, hu_eq]⟩ ?_
      rw [← Nat.factorization_le_iff_dvd (commonFactorPart_pos hu d').ne' hd_pos.ne']
      intro p
      by_cases hp : p.Prime
      · by_cases hpd : p ∣ uPar
        · have hp_dvd_d' : p ∣ d' := prime_dvd_right_of_dvd_commonFactorPart hu d' hp hpd
          have hv_d' : 1 ≤ d'.factorization p :=
            (hp.dvd_iff_one_le_factorization hd'_pos.ne').mp hp_dvd_d'
          have h1 : d.factorization p =
              min (u.factorization p) (d.factorization p) + d'.factorization p := by
            conv_lhs => rw [hd_eq_gcd_d']
            rw [Nat.factorization_mul hg1_pos.ne' hd'_pos.ne', Finsupp.add_apply,
              Nat.factorization_gcd hu.ne' hd_pos.ne', Finsupp.inf_apply]
          have huPar_dvd_u : uPar ∣ u := ⟨uPerp, by rw [mul_comm, hu_eq]⟩
          have hv_par_le_u : uPar.factorization p ≤ u.factorization p :=
            (Nat.factorization_le_iff_dvd (commonFactorPart_pos hu d').ne' hu.ne').mpr huPar_dvd_u p
          dsimp only [uPar] at hv_par_le_u ⊢
          omega
        · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
          exact Nat.zero_le _
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    obtain ⟨dPerp, hdPerp_eq⟩ := huPar_dvd_gcd
    have hd_fac : d = dPerp * uPar * d' := by
      rw [hd_eq_gcd_d', hdPerp_eq]
      ring
    have hdPerp_dvd_uPerp : dPerp ∣ uPerp := by
      have hdPerp_uPar_dvd_u : dPerp * uPar ∣ uPerp * uPar := by
        rw [← hu_eq, mul_comm, ← hdPerp_eq]
        exact Nat.gcd_dvd_left u d
      exact Nat.dvd_of_mul_dvd_mul_right (commonFactorPart_pos hu d') hdPerp_uPar_dvd_u
    have hdPerp_dvd_m : dPerp ∣ m :=
      (dvd_mul_of_dvd_left (dvd_mul_right dPerp uPar) d').trans (hd_fac ▸ hd_dvd_m)
    have hgcd_gm : 0 < Nat.gcd m uPerp := Nat.gcd_pos_of_pos_left uPerp hm
    refine ⟨dPerp, Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hdPerp_dvd_m hdPerp_dvd_uPerp, hgcd_gm.ne'⟩,
      hd_fac⟩
  · rintro ⟨dPerp, hdPerp_mem, rfl⟩
    have hdPerp_dvd_gcd : dPerp ∣ Nat.gcd m uPerp := (Nat.mem_divisors.mp hdPerp_mem).1
    have hdPerp_dvd_m : dPerp ∣ m := hdPerp_dvd_gcd.trans (Nat.gcd_dvd_left m uPerp)
    have hdPerp_dvd_uPerp : dPerp ∣ uPerp := hdPerp_dvd_gcd.trans (Nat.gcd_dvd_right m uPerp)
    have hd'_dvd_m : d' ∣ m := hd'_dvd.trans (Nat.div_dvd_of_dvd hg_dvd)
    have hcop_dPerp_par : Nat.Coprime dPerp uPar := hcop1.coprime_dvd_left hdPerp_dvd_uPerp
    have hcop_dPerp_d' : Nat.Coprime dPerp d' := hcop2.coprime_dvd_left hdPerp_dvd_uPerp
    have hpar_d'_dvd_m : uPar * d' ∣ m := by
      rw [← Nat.factorization_le_iff_dvd
        (mul_pos (commonFactorPart_pos hu d') hd'_pos).ne' hm.ne']
      intro p
      rw [Nat.factorization_mul (commonFactorPart_pos hu d').ne' hd'_pos.ne', Finsupp.add_apply]
      by_cases hp : p.Prime
      · by_cases hpd : p ∣ uPar
        · have hp_dvd_d' : p ∣ d' := prime_dvd_right_of_dvd_commonFactorPart hu d' hp hpd
          have huPar_dvd_u : uPar ∣ u := ⟨uPerp, by rw [mul_comm, hu_eq]⟩
          have hv_par_le_u : uPar.factorization p ≤ u.factorization p :=
            (Nat.factorization_le_iff_dvd (commonFactorPart_pos hu d').ne' hu.ne').mpr huPar_dvd_u p
          have hv_d' : 1 ≤ d'.factorization p :=
            (hp.dvd_iff_one_le_factorization hd'_pos.ne').mp hp_dvd_d'
          have hv_le_quot : d'.factorization p ≤ (m / Nat.gcd u m).factorization p :=
            (Nat.factorization_le_iff_dvd hd'_pos.ne' hquot_pos.ne').mpr hd'_dvd p
          rw [Nat.factorization_div hg_dvd, Finsupp.tsub_apply, Nat.factorization_gcd hu.ne' hm.ne',
            Finsupp.inf_apply] at hv_le_quot
          dsimp only [uPar] at hv_par_le_u ⊢
          omega
        · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
          have hv_le_m : d'.factorization p ≤ m.factorization p :=
            (Nat.factorization_le_iff_dvd hd'_pos.ne' hm.ne').mpr hd'_dvd_m p
          omega
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    have hprod_dvd_m : dPerp * uPar * d' ∣ m := by
      rw [mul_assoc]
      exact (hcop_dPerp_par.mul_right hcop_dPerp_d').mul_dvd_of_dvd_of_dvd hdPerp_dvd_m
        hpar_d'_dvd_m
    exact ⟨Nat.mem_divisors.mpr ⟨hprod_dvd_m, hm.ne'⟩,
      divisorEndo_mul_fiber hu hdPerp_dvd_uPerp⟩

/-- Injectivity of the fiber parameterization $d_\perp \mapsto d_\perp u_\parallel d'$ when
$u > 0$ and $d' > 0$. -/
theorem divisorEndo_fiber_inj {u d' : ℕ} (hu : 0 < u) (hd' : 0 < d') :
    Function.Injective (fun dPerp ↦ dPerp * commonFactorPart u d' * d') := by
  intro a b hab
  have hpos : 0 < commonFactorPart u d' * d' := mul_pos (commonFactorPart_pos hu d') hd'
  have hab' : a * (commonFactorPart u d' * d') = b * (commonFactorPart u d' * d') := by
    simpa [mul_assoc] using hab
  exact (Nat.mul_left_inj hpos.ne').mp hab'

private lemma totient_prime_mul_of_dvd {p b : ℕ} (hp : p.Prime) (hb : 0 < b) (hpb : p ∣ b) :
    (p * b).totient = p * b.totient := by
  set k := b.factorization p
  have hk_pos : 1 ≤ k := (hp.dvd_iff_one_le_factorization hb.ne').mp hpb
  have hpk_dvd : p ^ k ∣ b := Nat.ordProj_dvd b p
  obtain ⟨c, hc⟩ := hpk_dvd
  have hc_pos : 0 < c := Nat.pos_of_mul_pos_left (hc ▸ hb)
  have hnot_dvd : ¬ p ∣ c := by
    intro hpc
    have hpow_dvd : p ^ (k + 1) ∣ b := by
      rw [hc, pow_succ]
      exact mul_dvd_mul_left (p ^ k) hpc
    have hle := (hp.pow_dvd_iff_le_factorization hb.ne').mp hpow_dvd
    dsimp only [k] at hle
    omega
  have hcop : Nat.Coprime (p ^ k) c := (hp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left k
  have hcop1 : Nat.Coprime (p ^ (k + 1)) c := (hp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left (k + 1)
  have hmul_eq : p * b = p ^ (k + 1) * c := by
    rw [hc, pow_succ']
    ring
  rw [hmul_eq, hc, Nat.totient_mul hcop1, Nat.totient_mul hcop,
    Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hp (by omega)]
  have hk_sub : k + 1 - 1 = k := by omega
  have hpow_k : p ^ k = p * p ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ']
  rw [hk_sub, hpow_k]
  ring

private lemma totient_mul_of_prime_factors_dvd {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hdvd : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ b) :
    (a * b).totient = a * b.totient := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt ha) with rfl | ha1
    · simp
    · set p := a.minFac
      have hp : p.Prime := Nat.minFac_prime ha1.ne'
      have hpa : p ∣ a := Nat.minFac_dvd a
      obtain ⟨a', ha'⟩ := hpa
      have ha'_pos : 0 < a' := Nat.pos_of_mul_pos_left (ha' ▸ ha)
      have ha'_lt : a' < a := by
        rw [ha']
        exact lt_mul_of_one_lt_left ha'_pos hp.one_lt
      have hpb : p ∣ b := hdvd p hp (ha' ▸ dvd_mul_right p a')
      have hdvd' : ∀ q : ℕ, q.Prime → q ∣ a' → q ∣ b := fun q hq hqa' ↦
        hdvd q hq (ha' ▸ dvd_mul_of_dvd_right hqa' p)
      rw [ha', mul_assoc,
        totient_prime_mul_of_dvd hp (mul_pos ha'_pos hb) (dvd_mul_of_dvd_right hpb a'),
        ih a' ha'_lt ha'_pos hdvd', mul_assoc]

/-- Totient fiber sum for $H_{m,u}^{-1}(d')$:
$\sum_{d_\perp \mid \gcd(m, u_\perp)} \varphi(d_\perp u_\parallel d') = \gcd(m, u)\,\varphi(d')$.
-/
theorem sum_totient_fiber_divisorEndo {m u d' : ℕ} (hm : 0 < m) (hu : 0 < u)
    (hd' : d' ∈ (m / Nat.gcd u m).divisors) :
    ∑ dPerp ∈ (Nat.gcd m (coprimeFactorPart u d')).divisors,
      (dPerp * commonFactorPart u d' * d').totient =
        Nat.gcd m u * d'.totient := by
  have hg_pos : 0 < Nat.gcd u m := Nat.gcd_pos_of_pos_left m hu
  have hg_dvd : Nat.gcd u m ∣ m := Nat.gcd_dvd_right u m
  have hquot_pos : 0 < m / Nat.gcd u m := Nat.div_pos (Nat.le_of_dvd hm hg_dvd) hg_pos
  have hd'_dvd : d' ∣ m / Nat.gcd u m := (Nat.mem_divisors.mp hd').1
  have hd'_pos : 0 < d' := Nat.pos_of_dvd_of_pos hd'_dvd hquot_pos
  set uPerp := coprimeFactorPart u d'
  set uPar := commonFactorPart u d'
  obtain ⟨hu_eq, hcop1, hcop2⟩ := coprimeFactorPart_facts hu d'
  have hcop_left : Nat.Coprime uPerp (uPar * d') := hcop1.mul_right hcop2
  have hsum_split :
      ∑ dPerp ∈ (Nat.gcd m uPerp).divisors, (dPerp * uPar * d').totient =
        (∑ dPerp ∈ (Nat.gcd m uPerp).divisors, dPerp.totient) * (uPar * d').totient := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun dPerp hdPerp ↦ ?_
    have hdPerp_dvd : dPerp ∣ uPerp :=
      (Nat.mem_divisors.mp hdPerp).1.trans (Nat.gcd_dvd_right m uPerp)
    rw [mul_assoc, Nat.totient_mul (hcop_left.coprime_dvd_left hdPerp_dvd)]
  rw [hsum_split, Nat.sum_totient,
    totient_mul_of_prime_factors_dvd (commonFactorPart_pos hu d') hd'_pos
      (fun _ hp hpd ↦ prime_dvd_right_of_dvd_commonFactorPart hu d' hp hpd)]
  have hpar_dvd_m : uPar ∣ m := commonFactorPart_dvd_of_dvd_div_gcd hm hu hd'_dvd
  obtain ⟨m', hm'⟩ := hpar_dvd_m
  have hgcd_eq : Nat.gcd m uPerp * uPar = Nat.gcd m u := by
    calc Nat.gcd m uPerp * uPar
        = Nat.gcd (uPar * m') uPerp * uPar := by rw [hm']
      _ = Nat.gcd m' uPerp * uPar := by rw [hcop1.symm.gcd_mul_left_cancel]
      _ = uPar * Nat.gcd m' uPerp := mul_comm _ _
      _ = Nat.gcd (uPar * m') (uPar * uPerp) := (Nat.gcd_mul_left uPar m' uPerp).symm
      _ = Nat.gcd m u := by rw [← hm', mul_comm uPar uPerp, ← hu_eq]
  rw [← mul_assoc, hgcd_eq]

/-! ### Evaluations of $F_m(1, \lambda_m^u, z)$ at $m$-th roots of unity -/

/-- Canonical primitive $m$-th root of unity $\lambda_m = e^{2\pi i / m}$ defined via the
standard additive character on $\mathbb{Z}/m\mathbb{Z}$. -/
noncomputable def rootOfUnity (m : ℕ) [NeZero m] : ℂ :=
  ZMod.stdAddChar (1 : ZMod m)

/-- Definitional unfolding of `rootOfUnity`. -/
theorem rootOfUnity_def (m : ℕ) [NeZero m] :
    rootOfUnity m = ZMod.stdAddChar (1 : ZMod m) := rfl

/-- Exponential formula $\lambda_m = \exp(2\pi i / m)$. -/
theorem rootOfUnity_eq_exp (m : ℕ) [NeZero m] :
    rootOfUnity m = Complex.exp (2 * Real.pi * Complex.I / m) := by
  have h1 : (1 : ZMod m) = ((1 : ℤ) : ZMod m) := by norm_cast
  rw [rootOfUnity_def, h1, ZMod.stdAddChar_coe]
  simp

/-- $\lambda_m$ is a primitive $m$-th root of unity in $\mathbb{C}$. -/
theorem isPrimitiveRoot_rootOfUnity (m : ℕ) [NeZero m] :
    IsPrimitiveRoot (rootOfUnity m) m := by
  rw [rootOfUnity_eq_exp]
  exact Complex.isPrimitiveRoot_exp m (NeZero.ne m)

private lemma poly_X_pow_sub_one_eq_prod_primitiveRoot {α : ℕ} (hα : 0 < α) {η : ℂ}
    (hη : IsPrimitiveRoot η α) :
    (Polynomial.X ^ α - 1 : Polynomial ℂ) =
      ∏ r ∈ Finset.range α, (Polynomial.X - Polynomial.C (η ^ r)) := by
  have hmonicL : (Polynomial.X ^ α - 1 : Polynomial ℂ).Monic :=
    Polynomial.monic_X_pow_sub_C 1 hα.ne'
  have hmonicR : (∏ r ∈ Finset.range α, (Polynomial.X - Polynomial.C (η ^ r))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hdegL : (Polynomial.X ^ α - 1 : Polynomial ℂ).natDegree = α := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  have hdegR : (∏ r ∈ Finset.range α, (Polynomial.X - Polynomial.C (η ^ r))).natDegree = α := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]
  have hdvd : (∏ r ∈ Finset.range α, (Polynomial.X - Polynomial.C (η ^ r))) ∣
      (Polynomial.X ^ α - 1 : Polynomial ℂ) := by
    refine Finset.prod_dvd_of_coprime ?_ fun r _ ↦ ?_
    · intro r₁ hr₁ r₂ hr₂ hne
      refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_
      rw [isUnit_iff_ne_zero, sub_ne_zero]
      exact fun heq ↦ hne (hη.pow_inj (Finset.mem_range.mp hr₁) (Finset.mem_range.mp hr₂) heq)
    · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, ← pow_mul, mul_comm r α,
        pow_mul, hη.pow_eq_one, one_pow, sub_self]
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmonicR hmonicL hdvd (by omega)

private lemma prod_one_add_mul_primitiveRoot_pow {α : ℕ} (hα : 0 < α) {η : ℂ}
    (hη : IsPrimitiveRoot η α) (z : ℂ) :
    ∏ r ∈ Finset.range α, (1 + z * η ^ r) = 1 - (-z) ^ α := by
  by_cases hz : z = 0
  · subst hz
    simp [zero_pow hα.ne']
  · have hpoly := congrArg (Polynomial.eval (-z⁻¹))
      (poly_X_pow_sub_one_eq_prod_primitiveRoot hα hη)
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C] at hpoly
    have hfac : ∀ r ∈ Finset.range α, 1 + z * η ^ r = (-z) * (-z⁻¹ - η ^ r) := fun r _ ↦ by
      field_simp [hz]
      ring
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, ← hpoly]
    have hinv : (-z) ^ α * ((-z⁻¹) ^ α - 1) = ((-z) * (-z⁻¹)) ^ α - (-z) ^ α := by
      rw [mul_sub, mul_pow, mul_one]
    have hmul1 : (-z) * (-z⁻¹) = 1 := by
      field_simp [hz]
    rw [hinv, hmul1, one_pow]

/-- Cleared-denominator identity for $m > 0$ (`[NeZero m]`) and $u \in \mathbb{N}$:
$(1 + z) F_m(1, \lambda_m^u, z) = (1 - (-z)^{m / \gcd(m, u)})^{\gcd(m, u)}$. -/
theorem one_add_mul_fPoly_one_rootOfUnity {m : ℕ} (u : ℕ) [NeZero m] (z : ℂ) :
    (1 + z) * fPoly m 1 (rootOfUnity m ^ u) z =
      (1 - (-z) ^ (m / Nat.gcd m u)) ^ Nat.gcd m u := by
  have hm : 0 < m := NeZero.pos m
  set α := m / Nat.gcd m u
  set β := Nat.gcd m u
  set η := rootOfUnity m ^ u
  have hβ_dvd : β ∣ m := Nat.gcd_dvd_left m u
  have hβ_pos : 0 < β := Nat.gcd_pos_of_pos_left u hm
  have hm_eq : m = α * β := (Nat.div_mul_cancel hβ_dvd).symm
  have hα_pos : 0 < α := Nat.div_pos (Nat.le_of_dvd hm hβ_dvd) hβ_pos
  have hη : IsPrimitiveRoot η α :=
    (isPrimitiveRoot_rootOfUnity m).pow_div_gcd u (by positivity)
  rw [one_add_mul_fPoly_one hm, hm_eq]
  have hreindex :
      ∏ j ∈ Finset.range (α * β), (1 + z * η ^ j) =
        ∏ q ∈ Finset.range β, ∏ r ∈ Finset.range α, (1 + z * η ^ (α * q + r)) := by
    rw [← Finset.prod_product' (s := Finset.range β) (t := Finset.range α)]
    symm
    refine Finset.prod_bij (fun (p : ℕ × ℕ) _ ↦ α * p.1 + p.2)
      (fun p hp ↦ by
        rcases Finset.mem_product.mp hp with ⟨hq, hr⟩
        rw [Finset.mem_range] at hq hr ⊢
        nlinarith)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        rcases Finset.mem_product.mp hp₁ with ⟨_, hr₁⟩
        rcases Finset.mem_product.mp hp₂ with ⟨_, hr₂⟩
        rw [Finset.mem_range] at hr₁ hr₂
        have hq : p₁.1 = p₂.1 := by
          have h1 := congrArg (· / α) h
          rw [Nat.mul_add_div hα_pos, Nat.mul_add_div hα_pos,
            Nat.div_eq_of_lt hr₁, Nat.div_eq_of_lt hr₂] at h1
          omega
        have hr : p₁.2 = p₂.2 := by
          have h2 := congrArg (· % α) h
          rw [Nat.mul_add_mod, Nat.mul_add_mod,
            Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at h2
          exact h2
        exact Prod.ext hq hr)
      (fun j hj ↦ by
        rw [Finset.mem_range] at hj
        refine ⟨(j / α, j % α), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
          Finset.mem_range.mpr (Nat.mod_lt j hα_pos)⟩, Nat.div_add_mod j α⟩
        exact Nat.div_lt_of_lt_mul (by linarith))
      (fun _ _ ↦ rfl)
  rw [hreindex]
  have hinner : ∀ q ∈ Finset.range β,
      ∏ r ∈ Finset.range α, (1 + z * η ^ (α * q + r)) = 1 - (-z) ^ α := by
    intro q _
    have hpow : ∀ r ∈ Finset.range α, 1 + z * η ^ (α * q + r) = 1 + z * η ^ r := fun r _ ↦ by
      rw [pow_add, pow_mul, hη.pow_eq_one, one_pow, one_mul]
    rw [Finset.prod_congr rfl hpow, prod_one_add_mul_primitiveRoot_pow hα_pos hη]
  rw [Finset.prod_congr rfl hinner, Finset.prod_const, Finset.card_range]

/-- Closed-form rational evaluation of $F_m(1, \lambda_m^u, z)$ for $m > 0$, $u \in \mathbb{N}$,
and $1 + z \ne 0$:
$$F_m(1, \lambda_m^u, z) = \frac{(1 - (-z)^{m / \gcd(m, u)})^{\gcd(m, u)}}{1 + z}.$$ -/
theorem fPoly_one_rootOfUnity {m : ℕ} (u : ℕ) [NeZero m] {z : ℂ} (hz : 1 + z ≠ 0) :
    fPoly m 1 (rootOfUnity m ^ u) z =
      (1 - (-z) ^ (m / Nat.gcd m u)) ^ Nat.gcd m u / (1 + z) := by
  apply eq_div_of_mul_eq hz
  rw [mul_comm]
  exact one_add_mul_fPoly_one_rootOfUnity u z

/-! ### Coefficient expansion of $F_m(1, \lambda_m^u, z)$ -/

private lemma one_add_mul_choose_sum_eq {m : ℕ} (u : ℕ) (hm : 0 < m) (z : ℂ) :
    (1 + z) *
      (∑ j ∈ Finset.range m,
        ((Nat.gcd m u - 1).choose (j / (m / Nat.gcd m u)) : ℂ) *
          (-1 : ℂ) ^ (j / (m / Nat.gcd m u) + j) * z ^ j) =
      (1 - (-z) ^ (m / Nat.gcd m u)) ^ Nat.gcd m u := by
  set α := m / Nat.gcd m u
  set β := Nat.gcd m u
  have hβ_dvd : β ∣ m := Nat.gcd_dvd_left m u
  have hβ_pos : 0 < β := Nat.gcd_pos_of_pos_left u hm
  have hm_eq : m = α * β := (Nat.div_mul_cancel hβ_dvd).symm
  have hα_pos : 0 < α := Nat.div_pos (Nat.le_of_dvd hm hβ_dvd) hβ_pos
  rw [hm_eq]
  have hreindex :
      (∑ j ∈ Finset.range (α * β),
        ((β - 1).choose (j / α) : ℂ) * (-1 : ℂ) ^ (j / α + j) * z ^ j) =
      (∑ q ∈ Finset.range β, ((β - 1).choose q : ℂ) * (-1 : ℂ) ^ q * (-z) ^ (α * q)) *
        (∑ r ∈ Finset.range α, (-z) ^ r) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product' (s := Finset.range β) (t := Finset.range α)]
    symm
    refine Finset.sum_bij (fun (p : ℕ × ℕ) _ ↦ α * p.1 + p.2)
      (fun p hp ↦ by
        rcases Finset.mem_product.mp hp with ⟨hq, hr⟩
        rw [Finset.mem_range] at hq hr ⊢
        nlinarith)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        rcases Finset.mem_product.mp hp₁ with ⟨_, hr₁⟩
        rcases Finset.mem_product.mp hp₂ with ⟨_, hr₂⟩
        rw [Finset.mem_range] at hr₁ hr₂
        have hq : p₁.1 = p₂.1 := by
          have h1 := congrArg (· / α) h
          rw [Nat.mul_add_div hα_pos, Nat.mul_add_div hα_pos,
            Nat.div_eq_of_lt hr₁, Nat.div_eq_of_lt hr₂] at h1
          omega
        have hr : p₁.2 = p₂.2 := by
          have h2 := congrArg (· % α) h
          rw [Nat.mul_add_mod, Nat.mul_add_mod,
            Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at h2
          exact h2
        exact Prod.ext hq hr)
      (fun j hj ↦ by
        rw [Finset.mem_range] at hj
        refine ⟨(j / α, j % α), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
          Finset.mem_range.mpr (Nat.mod_lt j hα_pos)⟩, Nat.div_add_mod j α⟩
        exact Nat.div_lt_of_lt_mul (by linarith))
      (fun p hp ↦ by
        rcases Finset.mem_product.mp hp with ⟨_, hr⟩
        rw [Finset.mem_range] at hr
        have hdiv : (α * p.1 + p.2) / α = p.1 := by
          rw [Nat.mul_add_div hα_pos, Nat.div_eq_of_lt hr, add_zero]
        have hsign : (-1 : ℂ) ^ (p.1 + (α * p.1 + p.2)) * z ^ (α * p.1 + p.2) =
            (-1 : ℂ) ^ p.1 * (-z) ^ (α * p.1) * (-z) ^ p.2 := by
          rw [neg_eq_neg_one_mul z, mul_pow, mul_pow, pow_add (-1 : ℂ), pow_add (-1 : ℂ)]
          ring
        rw [hdiv, mul_assoc _ ((-1 : ℂ) ^ (p.1 + (α * p.1 + p.2))) _, hsign]
        ring)
  have hbinom :
      (∑ q ∈ Finset.range β, ((β - 1).choose q : ℂ) * (-1 : ℂ) ^ q * (-z) ^ (α * q)) =
        (1 - (-z) ^ α) ^ (β - 1) := by
    have hβ1 : β - 1 + 1 = β := Nat.sub_add_cancel hβ_pos
    have hb := (Commute.all (-((-z) ^ α)) 1).add_pow (β - 1)
    rw [hβ1, add_comm] at hb
    rw [sub_eq_add_neg, hb]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul ((-z) ^ α), mul_pow]
    ring
  have hgeom : (1 + z) * (∑ r ∈ Finset.range α, (-z) ^ r) = 1 - (-z) ^ α := by
    have h1z : 1 + z = 1 - (-z) := by ring
    rw [h1z, mul_neg_geom_sum]
  rw [hreindex, hbinom, ← mul_assoc, mul_comm (1 + z), mul_assoc, hgeom, ← pow_succ,
    Nat.sub_add_cancel hβ_pos]

private lemma continuous_fPoly (m : ℕ) (x y : ℂ) : Continuous (fun z : ℂ ↦ fPoly m x y z) := by
  by_cases hm : m = 0
  · subst hm
    simpa using continuous_const
  · simp only [fPoly, hm, ↓reduceIte]
    fun_prop

private lemma continuous_choose_sum (m u : ℕ) :
    Continuous (fun z : ℂ ↦
      ∑ j ∈ Finset.range m,
        ((Nat.gcd m u - 1).choose (j / (m / Nat.gcd m u)) : ℂ) *
          (-1 : ℂ) ^ (j / (m / Nat.gcd m u) + j) * z ^ j) := by
  fun_prop

/-- Polynomial coefficient expansion of $F_m(1, \lambda_m^u, z)$ valid for all $m > 0$
(`[NeZero m]`), $u \in \mathbb{N}$, and $z \in \mathbb{C}$ (including $z = -1$):
$$F_m(1, \lambda_m^u, z) = \sum_{j=0}^{m-1}
  \binom{\gcd(m, u) - 1}{\lfloor j / (m / \gcd(m, u)) \rfloor}
  (-1)^{\lfloor j / (m / \gcd(m, u)) \rfloor + j} z^j.$$ -/
theorem fPoly_one_rootOfUnity_eq_sum {m : ℕ} (u : ℕ) [NeZero m] (z : ℂ) :
    fPoly m 1 (rootOfUnity m ^ u) z =
      ∑ j ∈ Finset.range m,
        ((Nat.gcd m u - 1).choose (j / (m / Nat.gcd m u)) : ℂ) *
          (-1 : ℂ) ^ (j / (m / Nat.gcd m u) + j) * z ^ j := by
  have hm : 0 < m := NeZero.pos m
  have hne_neg_one : ∀ w : ℂ, w ≠ -1 →
      fPoly m 1 (rootOfUnity m ^ u) w =
        ∑ j ∈ Finset.range m,
          ((Nat.gcd m u - 1).choose (j / (m / Nat.gcd m u)) : ℂ) *
            (-1 : ℂ) ^ (j / (m / Nat.gcd m u) + j) * w ^ j := by
    intro w hw
    have h1w : 1 + w ≠ 0 := by
      intro h0
      apply hw
      linear_combination h0
    apply mul_left_cancel₀ h1w
    rw [one_add_mul_fPoly_one_rootOfUnity u w, one_add_mul_choose_sum_eq u hm w]
  by_cases hz : z = -1
  · subst hz
    let seq : ℕ → ℂ := fun n ↦ (-1 : ℂ) + Complex.ofReal ((n : ℝ) + 1)⁻¹
    have hseq_ne : ∀ n : ℕ, seq n ≠ -1 := by
      intro n h
      have h0 : Complex.ofReal ((n : ℝ) + 1)⁻¹ = 0 := by
        dsimp only [seq] at h
        linear_combination h
      have h0R : ((n : ℝ) + 1)⁻¹ = 0 := Complex.ofReal_eq_zero.mp h0
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      exact inv_ne_zero hn1 h0R
    have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds (-1 : ℂ)) := by
      have h1R : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1C :
          Filter.Tendsto (fun n : ℕ ↦ Complex.ofReal ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
        simpa only [Function.comp_def, Complex.ofReal_zero] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp h1R
      simpa [seq] using h1C.const_add (-1 : ℂ)
    have hlimL := (continuous_fPoly m 1 (rootOfUnity m ^ u)).continuousAt.tendsto.comp hseq_tendsto
    have hlimR := (continuous_choose_sum m u).continuousAt.tendsto.comp hseq_tendsto
    have heq_seq : (fun n ↦ fPoly m 1 (rootOfUnity m ^ u) (seq n)) =
        (fun n ↦ ∑ j ∈ Finset.range m,
          ((Nat.gcd m u - 1).choose (j / (m / Nat.gcd m u)) : ℂ) *
            (-1 : ℂ) ^ (j / (m / Nat.gcd m u) + j) * seq n ^ j) :=
      funext fun n ↦ hne_neg_one (seq n) (hseq_ne n)
    change Filter.Tendsto (fun n ↦ fPoly m 1 (rootOfUnity m ^ u) (seq n)) Filter.atTop _ at hlimL
    rw [heq_seq] at hlimL
    exact tendsto_nhds_unique hlimL hlimR
  · exact hne_neg_one z hz

/-! ### Non-vacuity checks -/

example : fPoly 1 1 2 3 = 1 := fPoly_one 1 2 3

example : fPoly 4 1 1 1 = 8 := by
  rw [fPoly_of_two_le (by decide)]
  norm_num [Finset.prod_Icc_succ_top]

example : (12 : ℕ).divisors.image (divisorEndo 18) = ({1, 2} : Finset ℕ) := by
  rw [image_divisorEndo (m := 12) (u := 18) (by decide) (by decide)]
  decide

example : divisorEndo 18 12 = 2 := by
  decide

example : fPoly 6 1 (rootOfUnity 6 ^ 2) (-1) =
    ∑ j ∈ Finset.range 6,
      ((Nat.gcd 6 2 - 1).choose (j / (6 / Nat.gcd 6 2)) : ℂ) *
        (-1 : ℂ) ^ (j / (6 / Nat.gcd 6 2) + j) * (-1 : ℂ) ^ j :=
  fPoly_one_rootOfUnity_eq_sum 2 (-1)

end Papers.arxiv_1906_00366

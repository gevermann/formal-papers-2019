module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annalisa Cerquetti, "Exact Good-Turing
   characterization of the two-parameter Poisson-Dirichlet superpopulation model",
   arXiv:1901.09665, https://arxiv.org/abs/1901.09665. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_1901_09665.SuperpopulationModel
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Superpopulation Species Counts, Kingman's EPPF, and Exact Good-Turing Estimation

This module formalizes under standard Lean axioms the infinite species-sampling abundance
counts ($K_n$, $C_{l,n}$, $N_{1,n}$), the induced sample partition and Kingman's exchangeable
partition probability function (EPPF), and the general superpopulation exact Good-Turing theorem
expressing $\mathbb{E}[\tilde{P}_1 \mid N_{1,n} = l]$ in three equivalent forms.

## Main declarations

* `Papers.arxiv_1901_09665.superpopAbundance`,
  `Papers.arxiv_1901_09665.superpopDistinctSpecies`,
  `Papers.arxiv_1901_09665.superpopFreqCount`,
  `Papers.arxiv_1901_09665.superpopFirstCount`: sample counts $N_{j,n}$, $K_n$, $C_{l,n}$, and
  $N_{1,n}$, together with their expectations `integral_superpopDistinctSpecies`,
  `integral_superpopDistinctSpecies_eq_structural`, `integral_superpopFreqCount`, and
  `integral_superpopFreqCount_eq_structural`.
* `Papers.arxiv_1901_09665.sampleFinpartition`,
  `Papers.arxiv_1901_09665.orderedPartsEquiv`,
  `Papers.arxiv_1901_09665.orderedAppearanceSpecies`,
  `Papers.arxiv_1901_09665.orderedSpeciesFreq`,
  `Papers.arxiv_1901_09665.kingmanEPPF`: the induced partition of $\mathrm{Fin}\,n$, blocks
  ordered by first appearance, ordered species frequencies $\tilde{P}_{j+1}$, and Kingman's EPPF
  (`measureReal_sampleFinpartition_eq_kingmanEPPF`,
  `setIntegral_orderedSpeciesFreq_sampleFinpartition`, `kingmanEPPF_congr_perm`).
* `IsRandomDiscreteDist.integral_superpopFirstPickFreq_cond_eq_tsum_ratio`,
  `IsRandomDiscreteDist.integral_superpopFirstPickFreq_cond_eq_structural_ratio`,
  `IsRandomDiscreteDist.integral_superpopFirstPickFreq_cond_eq_freqCount_ratio`:
  the three exact posterior expectation identities for $\mathbb{E}[\tilde{P}_1 \mid N_{1,n} = l]$
  under a general random discrete superpopulation.

## Source correspondence

* Expected distinct species (Eq. (7)):
  `IsRandomDiscreteDist.integral_superpopDistinctSpecies`,
  `IsRandomDiscreteDist.integral_superpopDistinctSpecies_eq_structural`.
* Expected frequency counts (Eq. (8)):
  `IsRandomDiscreteDist.integral_superpopFreqCount`,
  `IsRandomDiscreteDist.integral_superpopFreqCount_eq_structural`.
* Kingman's exchangeable partition probability function (Eq. (9)):
  `IsRandomDiscreteDist.measureReal_sampleFinpartition_eq_kingmanEPPF`,
  `IsRandomDiscreteDist.kingmanEPPF_congr_perm`.
* General superpopulation exact Good-Turing identities (Eqs. (17)–(18)):
  `IsRandomDiscreteDist.integral_superpopFirstPickFreq_cond_eq_tsum_ratio`,
  `IsRandomDiscreteDist.integral_superpopFirstPickFreq_cond_eq_structural_ratio`,
  `IsRandomDiscreteDist.integral_superpopFirstPickFreq_cond_eq_freqCount_ratio`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Finset

namespace Papers.arxiv_1901_09665

/-! ### 1. Infinite species sampling counts and expectations -/

/-- Sample abundance $N_{j,n}(x) = \#\{i \in \mathrm{Fin}\,n \mid x_i = j\}$ of species $j$ in
sample tuple $x$. -/
def superpopAbundance {n : ℕ} (x : Fin n → ℕ) (j : ℕ) : ℕ :=
  #{i : Fin n | x i = j}

/-- Definitional unfolding of `superpopAbundance`. -/
@[simp, grind =]
theorem superpopAbundance_def {n : ℕ} (x : Fin n → ℕ) (j : ℕ) :
    superpopAbundance x j = #{i : Fin n | x i = j} := by
  rfl

/-- Number $K_n(x)$ of distinct species observed in sample $x : \mathrm{Fin}\,n \to \mathbb{N}$. -/
def superpopDistinctSpecies {n : ℕ} (x : Fin n → ℕ) : ℕ :=
  (Finset.univ.image x).card

/-- Definitional unfolding of `superpopDistinctSpecies`. -/
@[simp, grind =]
theorem superpopDistinctSpecies_def {n : ℕ} (x : Fin n → ℕ) :
    superpopDistinctSpecies x = (Finset.univ.image x).card := by
  rfl

/-- Number $C_{l,n}(x)$ of distinct species observed with exact multiplicity $l$ in sample $x$. -/
def superpopFreqCount {n : ℕ} (l : ℕ) (x : Fin n → ℕ) : ℕ :=
  #{j ∈ Finset.univ.image x | superpopAbundance x j = l}

/-- Definitional unfolding of `superpopFreqCount`. -/
@[simp, grind =]
theorem superpopFreqCount_def {n : ℕ} (l : ℕ) (x : Fin n → ℕ) :
    superpopFreqCount l x = #{j ∈ Finset.univ.image x | superpopAbundance x j = l} := by
  rfl

/-- Sample multiplicity $N_{1,n}(x) = N_{x_0, n}(x)$ of the first encountered species. -/
def superpopFirstCount {n : ℕ} (hn : 0 < n) (x : Fin n → ℕ) : ℕ :=
  superpopAbundance x (x ⟨0, hn⟩)

/-- Definitional unfolding of `superpopFirstCount`. -/
@[simp, grind =]
theorem superpopFirstCount_def {n : ℕ} (hn : 0 < n) (x : Fin n → ℕ) :
    superpopFirstCount hn x = superpopAbundance x (x ⟨0, hn⟩) := by
  rfl

/-- Upper bound $K_n(x) \le n$. -/
theorem superpopDistinctSpecies_le {n : ℕ} (x : Fin n → ℕ) :
    superpopDistinctSpecies x ≤ n := by
  simpa [superpopDistinctSpecies] using
    Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := x)

/-- Upper bound $C_{l,n}(x) \le n$. -/
theorem superpopFreqCount_le {n : ℕ} (l : ℕ) (x : Fin n → ℕ) :
    superpopFreqCount l x ≤ n :=
  (Finset.card_filter_le _ _).trans (superpopDistinctSpecies_le x)

/-- Under a valid discrete distribution $p$, summing $\prod_{i=0}^{n-1} p(x_i)$ over all tuples
whose exact set of hits of species $j$ equals $A \subseteq \mathrm{Fin}\,n$ yields
$p_j^{|A|} (1 - p_j)^{n - |A|}$. -/
private lemma tsum_sampleProd_indicator_fiber {p : ℕ → ℝ} (h0 : ∀ k, 0 ≤ p k) (h1 : HasSum p 1)
    (j : ℕ) :
    ∀ {n : ℕ} (A : Finset (Fin n)),
      (∑' x : Fin n → ℕ,
        if Finset.univ.filter (fun i ↦ x i = j) = A then ∏ i : Fin n, p (x i) else 0) =
      p j ^ A.card * (1 - p j) ^ (n - A.card)
  | 0, A => by
    have hA : A = ∅ := Finset.eq_empty_of_isEmpty A
    subst hA
    rw [tsum_fintype, Fintype.sum_unique]
    simp
  | n + 1, A => by
    let B : Finset (Fin n) := A.preimage Fin.succ (Fin.succ_injective (n := n)).injOn
    have hsplit_sum :
        (∑' x : Fin (n + 1) → ℕ,
          if Finset.univ.filter (fun i ↦ x i = j) = A then ∏ i : Fin (n + 1), p (x i) else 0) =
        ∑' k : ℕ, p k * ∑' y : Fin n → ℕ,
          if Finset.univ.filter (fun i ↦ Fin.cons (α := fun _ ↦ ℕ) k y i = j) = A then
            ∏ i : Fin n, p (y i)
          else 0 := by
      let e : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) := (Fin.consEquiv fun _ ↦ ℕ).symm
      rw [← e.symm.tsum_eq]
      have hsumm : Summable fun q : ℕ × (Fin n → ℕ) ↦
          if Finset.univ.filter (fun i ↦ e.symm q i = j) = A then
            ∏ i : Fin (n + 1), p (e.symm q i)
          else 0 := by
        refine Summable.of_nonneg_of_le
          (fun q ↦ by split_ifs <;> [exact sampleProd_nonneg h0 _; exact le_rfl])
          (fun q ↦ by split_ifs <;> [exact le_rfl; exact sampleProd_nonneg h0 _])
          ((Equiv.summable_iff e.symm).mpr (hasSum_sampleProd h0 h1 (n + 1)).summable)
      rw [hsumm.tsum_prod]
      congr 1 with k
      rw [← tsum_mul_left]
      congr 1 with y
      have hcons : (e.symm (k, y) : Fin (n + 1) → ℕ) = Fin.cons (α := fun _ ↦ ℕ) k y := rfl
      have hprod : (∏ i : Fin (n + 1), p (Fin.cons (α := fun _ ↦ ℕ) k y i)) =
          p k * ∏ i : Fin n, p (y i) := by
        rw [Fin.prod_univ_succ]; rfl
      rw [hcons]
      split_ifs <;> [exact hprod; simp]
    rw [hsplit_sum]
    have ih := tsum_sampleProd_indicator_fiber h0 h1 j B
    by_cases h0A : (0 : Fin (n + 1)) ∈ A
    · have hcardA : A.card = B.card + 1 := by
        have hA_eq : A = insert 0 (B.map ⟨Fin.succ, Fin.succ_injective (n := n)⟩) := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [h0A]
          · intro r
            simp [B]
        rw [hA_eq, Finset.card_insert_of_notMem (by simp), Finset.card_map]
      have hsub : n + 1 - A.card = n - B.card := by omega
      have hcond : ∀ (k : ℕ) (y : Fin n → ℕ),
          (Finset.univ.filter (fun i ↦ Fin.cons (α := fun _ ↦ ℕ) k y i = j) = A) ↔
            (k = j ∧ Finset.univ.filter (fun r ↦ y r = j) = B) := by
        intro k y
        constructor
        · intro hEq
          have hk : k = j := by
            have h0m : (0 : Fin (n + 1)) ∈
                Finset.univ.filter (fun i ↦ Fin.cons (α := fun _ ↦ ℕ) k y i = j) := by
              rw [hEq]; exact h0A
            simpa using h0m
          refine ⟨hk, ?_⟩
          ext r
          have hr := Finset.ext_iff.mp hEq r.succ
          simpa [B] using hr
        · rintro ⟨rfl, hyB⟩
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [h0A]
          · intro r
            have hr := Finset.ext_iff.mp hyB r
            simpa [B] using hr
      rw [tsum_eq_single j]
      · simp_rw [hcond j, true_and]
        rw [ih, hsub, hcardA, pow_succ', mul_assoc]
      · intro k hkj
        simp_rw [hcond k, hkj, false_and]
        simp
    · have hcardA : A.card = B.card := by
        have hA_eq : A = B.map ⟨Fin.succ, Fin.succ_injective (n := n)⟩ := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [h0A]
          · intro r
            simp [B]
        rw [hA_eq, Finset.card_map]
      have hB_le : B.card ≤ n := by
        simpa using Finset.card_le_univ B
      have hsub : n + 1 - A.card = (n - B.card) + 1 := by omega
      have hcond : ∀ (k : ℕ) (y : Fin n → ℕ),
          (Finset.univ.filter (fun i ↦ Fin.cons (α := fun _ ↦ ℕ) k y i = j) = A) ↔
            (k ≠ j ∧ Finset.univ.filter (fun r ↦ y r = j) = B) := by
        intro k y
        constructor
        · intro hEq
          have hk : k ≠ j := by
            intro hkj
            have h0m : (0 : Fin (n + 1)) ∈
                Finset.univ.filter (fun i ↦ Fin.cons (α := fun _ ↦ ℕ) k y i = j) := by
              simp [hkj]
            rw [hEq] at h0m
            exact h0A h0m
          refine ⟨hk, ?_⟩
          ext r
          have hr := Finset.ext_iff.mp hEq r.succ
          simpa [B] using hr
        · rintro ⟨hkj, hyB⟩
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [hkj, h0A]
          · intro r
            have hr := Finset.ext_iff.mp hyB r
            simpa [B] using hr
      have hterm : ∀ k : ℕ,
          p k * (∑' y : Fin n → ℕ,
            if Finset.univ.filter (fun i ↦ Fin.cons (α := fun _ ↦ ℕ) k y i = j) = A then
              ∏ i : Fin n, p (y i) else 0) =
          (if k = j then 0 else p k) * (p j ^ B.card * (1 - p j) ^ (n - B.card)) := by
        intro k
        by_cases hkj : k = j
        · subst hkj
          have hfalse : ∀ y : Fin n → ℕ,
              (Finset.univ.filter (fun i ↦ Fin.cons (α := fun _ ↦ ℕ) k y i = k) = A) = False := by
            intro y
            rw [hcond k y]
            simp
          simp_rw [hfalse, ite_false, tsum_zero, mul_zero]
          simp
        · have htrue : ∀ y : Fin n → ℕ,
              (Finset.univ.filter (fun i ↦ Fin.cons (α := fun _ ↦ ℕ) k y i = j) = A) =
                (Finset.univ.filter (fun r ↦ y r = j) = B) := by
            intro y
            rw [hcond k y, eq_iff_iff]
            exact and_iff_right hkj
          simp_rw [htrue, ih, ite_eq_right hkj]
      simp_rw [hterm]
      rw [tsum_mul_right]
      have hsum_compl : (∑' k : ℕ, if k = j then 0 else p k) = 1 - p j := by
        have hadd : (∑' k : ℕ, if k = j then p k else 0) +
            (∑' k : ℕ, if k = j then 0 else p k) = ∑' k : ℕ, p k := by
          rw [← Summable.tsum_add]
          · congr 1 with k; split_ifs <;> simp
          · refine Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact h0 k; exact le_rfl])
              (fun k ↦ by split_ifs <;> [exact le_rfl; exact h0 k]) h1.summable
          · refine Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact le_rfl; exact h0 k])
              (fun k ↦ by split_ifs <;> [exact h0 k; exact le_rfl]) h1.summable
        rw [tsum_ite_eq, h1.tsum_eq] at hadd
        linarith
      rw [hsum_compl, hsub, hcardA, pow_succ]
      ring

/-- Conditional binomial probability under fixed discrete weights $p$:
$\sum_{x : N_{j,n}(x) = l} \prod_i p(x_i) = \binom{n}{l} p_j^l (1 - p_j)^{n - l}$. -/
lemma tsum_sampleProd_abundance_eq {p : ℕ → ℝ} (h0 : ∀ k, 0 ≤ p k) (h1 : HasSum p 1)
    {n : ℕ} (j l : ℕ) :
    (∑' x : Fin n → ℕ,
      if superpopAbundance x j = l then ∏ i : Fin n, p (x i) else 0) =
    (n.choose l : ℝ) * p j ^ l * (1 - p j) ^ (n - l) := by
  have hpart : ∀ x : Fin n → ℕ,
      (if superpopAbundance x j = l then ∏ i : Fin n, p (x i) else 0) =
      ∑ A ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun A ↦ A.card = l),
        if Finset.univ.filter (fun i ↦ x i = j) = A then ∏ i : Fin n, p (x i) else 0 := by
    intro x
    by_cases hxl : superpopAbundance x j = l
    · rw [ite_eq_left hxl, Finset.sum_eq_single (Finset.univ.filter (fun i ↦ x i = j))]
      · simp
      · intro A _ hA
        exact ite_eq_right hA.symm
      · intro hnot
        exfalso
        apply hnot
        simp [superpopAbundance] at hxl
        simp [hxl]
    · rw [ite_eq_right hxl, Finset.sum_eq_zero]
      intro A hA
      rw [Finset.mem_filter] at hA
      refine ite_eq_right fun hEq ↦ hxl ?_
      simpa [superpopAbundance, hEq] using hA.2
  simp_rw [hpart]
  have hsummA : ∀ A ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun A ↦ A.card = l),
      Summable fun x : Fin n → ℕ ↦
        if Finset.univ.filter (fun i ↦ x i = j) = A then ∏ i : Fin n, p (x i) else 0 := by
    intro A _
    refine Summable.of_nonneg_of_le
      (fun x ↦ by split_ifs <;> [exact sampleProd_nonneg h0 x; exact le_rfl])
      (fun x ↦ by split_ifs <;> [exact le_rfl; exact sampleProd_nonneg h0 x])
      (hasSum_sampleProd h0 h1 n).summable
  rw [Summable.tsum_finsetSum hsummA]
  have hsumA :
      (∑ A ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun A ↦ A.card = l),
        (∑' x : Fin n → ℕ,
          if Finset.univ.filter (fun i ↦ x i = j) = A then ∏ i : Fin n, p (x i) else 0)) =
      ∑ A ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun A ↦ A.card = l),
        p j ^ l * (1 - p j) ^ (n - l) := by
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [Finset.mem_filter] at hA
    rw [tsum_sampleProd_indicator_fiber h0 h1 j A, hA.2]
  rw [hsumA, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 2
  have hpowerset :
      (Finset.univ : Finset (Finset (Fin n))).filter (fun A ↦ A.card = l) =
        (Finset.univ : Finset (Fin n)).powersetCard l := by
    ext A
    simp [Finset.mem_powersetCard]
  rw [hpowerset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Conditional probability under fixed discrete weights $p$ that species $j$ appears at least
once in a sample of size $n$:
$\sum_{x : N_{j,n}(x) > 0} \prod_i p(x_i) = 1 - (1 - p_j)^n$. -/
private lemma tsum_sampleProd_abundance_pos {p : ℕ → ℝ} (h0 : ∀ k, 0 ≤ p k) (h1 : HasSum p 1)
    {n : ℕ} (j : ℕ) :
    (∑' x : Fin n → ℕ,
      if 0 < superpopAbundance x j then ∏ i : Fin n, p (x i) else 0) =
    1 - (1 - p j) ^ n := by
  have hadd :
      (∑' x : Fin n → ℕ, if superpopAbundance x j = 0 then ∏ i : Fin n, p (x i) else 0) +
      (∑' x : Fin n → ℕ, if 0 < superpopAbundance x j then ∏ i : Fin n, p (x i) else 0) =
      ∑' x : Fin n → ℕ, ∏ i : Fin n, p (x i) := by
    rw [← Summable.tsum_add]
    · congr 1 with x
      rcases Nat.eq_zero_or_pos (superpopAbundance x j) with h | h
      · rw [ite_eq_left h, ite_eq_right (by omega), add_zero]
      · rw [ite_eq_right h.ne', ite_eq_left h, zero_add]
    · refine Summable.of_nonneg_of_le
        (fun x ↦ by split_ifs <;> [exact sampleProd_nonneg h0 x; exact le_rfl])
        (fun x ↦ by split_ifs <;> [exact le_rfl; exact sampleProd_nonneg h0 x])
        (hasSum_sampleProd h0 h1 n).summable
    · refine Summable.of_nonneg_of_le
        (fun x ↦ by split_ifs <;> [exact sampleProd_nonneg h0 x; exact le_rfl])
        (fun x ↦ by split_ifs <;> [exact le_rfl; exact sampleProd_nonneg h0 x])
        (hasSum_sampleProd h0 h1 n).summable
  rw [tsum_sampleProd_abundance_eq h0 h1 j 0, (hasSum_sampleProd h0 h1 n).tsum_eq] at hadd
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero, one_mul] at hadd
  linarith

/-- **Expected number of distinct species** in a sample of size $n$ from a random discrete
superpopulation $P$:
$\mathbb{E}[K_n] = \int_\Omega (\sum_{j=0}^\infty (1 - (1 - P_\omega(j))^n))\,d\mu(\omega)$. -/
theorem IsRandomDiscreteDist.integral_superpopDistinctSpecies
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) (n : ℕ) :
    ∫ z, (superpopDistinctSpecies z.2 : ℝ) ∂superpopJointMeasure μ P n =
      ∫ ω, (∑' j : ℕ, (1 - (1 - P ω j) ^ n)) ∂μ := by
  let _ := hP.isProbabilityMeasure
  let _ := hP.isProbabilityMeasure_superpopJointMeasure n
  have hmeas_K : Measurable fun z : Ω × (Fin n → ℕ) ↦ (superpopDistinctSpecies z.2 : ℝ) :=
    (measurable_of_countable (fun x : Fin n → ℕ ↦ (superpopDistinctSpecies x : ℝ))).comp
      measurable_snd
  have hint_K : Integrable (fun z : Ω × (Fin n → ℕ) ↦ (superpopDistinctSpecies z.2 : ℝ))
      (superpopJointMeasure μ P n) := by
    refine Integrable.of_bound hmeas_K.aestronglyMeasurable n ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast superpopDistinctSpecies_le z.2
  rw [superpopJointMeasure_of_measurable hP.measurable] at hint_K ⊢
  rw [Measure.integral_compProd hint_K]
  refine integral_congr_ae ?_
  filter_upwards [hP.ae_nonneg, hP.ae_hasSum, hP.ae_le_one] with ω h0 h1 hp1
  rw [Kernel.comap_apply, integral_speciesSampleKernel_of_hasSum h0 h1]
  have hK_tsum : ∀ x : Fin n → ℕ,
      (superpopDistinctSpecies x : ℝ) =
        ∑' j : ℕ, if 0 < superpopAbundance x j then (1 : ℝ) else 0 := by
    intro x
    rw [tsum_eq_sum (s := Finset.univ.image x)]
    · have hsum1 :
          (∑ j ∈ Finset.univ.image x,
            (if 0 < superpopAbundance x j then (1 : ℝ) else 0)) =
          ∑ _j ∈ Finset.univ.image x, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_image] at hj
        rcases hj with ⟨i, _, rfl⟩
        have hpos : 0 < superpopAbundance x (x i) :=
          Finset.card_pos.mpr ⟨i, by simp⟩
        exact ite_eq_left hpos
      rw [hsum1, Finset.sum_const, nsmul_eq_mul, mul_one, superpopDistinctSpecies]
    · intro j hj
      have hzero : ¬ 0 < superpopAbundance x j := by
        intro hpos
        rw [superpopAbundance, Finset.card_pos] at hpos
        rcases hpos with ⟨i, hi⟩
        rw [Finset.mem_filter] at hi
        exact hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.2⟩)
      exact ite_eq_right hzero
  have hnonneg_term : ∀ j : ℕ, 0 ≤ 1 - (1 - P ω j) ^ n := fun j ↦
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (hp1 j)) (sub_le_self _ (h0 j)))
  have hbound_term : ∀ j : ℕ, 1 - (1 - P ω j) ^ n ≤ n * P ω j := by
    intro j
    have hq0 : 0 ≤ P ω j := h0 j
    have hq1 : P ω j ≤ 1 := hp1 j
    clear hint_K hmeas_K hK_tsum hnonneg_term
    induction n with
    | zero => simp
    | succ m ihm =>
      have hm1 : 0 ≤ 1 - P ω j := sub_nonneg.mpr hq1
      have hpow_le : (1 - P ω j) ^ m ≤ 1 := pow_le_one₀ hm1 (sub_le_self _ hq0)
      calc
        1 - (1 - P ω j) ^ (m + 1)
          = (1 - (1 - P ω j) ^ m) + P ω j * (1 - P ω j) ^ m := by rw [pow_succ]; ring
        _ ≤ m * P ω j + P ω j * 1 :=
            add_le_add ihm (mul_le_mul_of_nonneg_left hpow_le hq0)
        _ = (m + 1 : ℕ) * P ω j := by push_cast; ring
  have hsum_j : Summable fun j : ℕ ↦ 1 - (1 - P ω j) ^ n :=
    Summable.of_nonneg_of_le hnonneg_term hbound_term (h1.summable.mul_left (n : ℝ))
  have hsum_x : Summable fun x : Fin n → ℕ ↦
      (∏ i : Fin n, P ω (x i)) * (superpopDistinctSpecies x : ℝ) := by
    refine Summable.of_nonneg_of_le
      (fun x ↦ mul_nonneg (sampleProd_nonneg h0 x) (Nat.cast_nonneg _))
      (fun x ↦ ?_) ((hasSum_sampleProd h0 h1 n).summable.mul_right (n : ℝ))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast superpopDistinctSpecies_le x)
      (sampleProd_nonneg h0 x)
  rw [← ENNReal.toReal_ofReal (tsum_nonneg fun x ↦
      mul_nonneg (sampleProd_nonneg h0 x) (Nat.cast_nonneg _)),
    ← ENNReal.toReal_ofReal (tsum_nonneg hnonneg_term)]
  congr 1
  rw [ENNReal.ofReal_tsum_of_nonneg
      (fun x ↦ mul_nonneg (sampleProd_nonneg h0 x) (Nat.cast_nonneg _)) hsum_x,
    ENNReal.ofReal_tsum_of_nonneg hnonneg_term hsum_j]
  trans ∑' x : Fin n → ℕ, ∑' j : ℕ,
      ENNReal.ofReal (if 0 < superpopAbundance x j then ∏ i : Fin n, P ω (x i) else 0)
  · congr 1 with x
    rw [hK_tsum x]
    have hfin_j : Summable fun j : ℕ ↦ if 0 < superpopAbundance x j then (1 : ℝ) else 0 :=
      summable_of_ne_finset_zero (s := Finset.univ.image x) fun j hj ↦ by
        have hzero : ¬ 0 < superpopAbundance x j := by
          intro hpos
          rw [superpopAbundance, Finset.card_pos] at hpos
          rcases hpos with ⟨i, hi⟩
          rw [Finset.mem_filter] at hi
          exact hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.2⟩)
        exact ite_eq_right hzero
    rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
      (fun j ↦ mul_nonneg (sampleProd_nonneg h0 x) (by split_ifs <;> norm_num))
      (hfin_j.mul_left _)]
    congr 1 with j
    split_ifs <;> simp
  · rw [tsum_comm]
    congr 1 with j
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun x ↦ by split_ifs <;> [exact sampleProd_nonneg h0 x; exact le_rfl])
      (Summable.of_nonneg_of_le
        (fun x ↦ by split_ifs <;> [exact sampleProd_nonneg h0 x; exact le_rfl])
        (fun x ↦ by split_ifs <;> [exact le_rfl; exact sampleProd_nonneg h0 x])
        (hasSum_sampleProd h0 h1 n).summable),
      tsum_sampleProd_abundance_pos h0 h1 j]

/-- **Expected number of distinct species** in terms of `structuralMeasure μ P`:
$\mathbb{E}[K_n] = \int q^{-1} (1 - (1 - q)^n)\,d\nu(q)$. -/
theorem IsRandomDiscreteDist.integral_superpopDistinctSpecies_eq_structural
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) (n : ℕ) :
    ∫ z, (superpopDistinctSpecies z.2 : ℝ) ∂superpopJointMeasure μ P n =
      ∫ q, q⁻¹ * (1 - (1 - q) ^ n) ∂structuralMeasure μ P := by
  rw [hP.integral_superpopDistinctSpecies n]
  refine hP.integral_tsum_eq_structuralMeasure
    (f := fun q ↦ 1 - (1 - q) ^ n)
    (measurable_const.sub ((measurable_const.sub measurable_id).pow_const n))
    (by simp)
    (fun q hq ↦ sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hq.2) (sub_le_self _ hq.1)))
    ⟨n, Nat.cast_nonneg n, fun q hq ↦ ?_⟩
  induction n with
  | zero => simp
  | succ m ihm =>
    have hpow_le : (1 - q) ^ m ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hq.2) (sub_le_self _ hq.1.le)
    calc
      1 - (1 - q) ^ (m + 1) = (1 - (1 - q) ^ m) + q * (1 - q) ^ m := by rw [pow_succ]; ring
      _ ≤ m * q + q * 1 := add_le_add ihm (mul_le_mul_of_nonneg_left hpow_le hq.1.le)
      _ = (m + 1 : ℕ) * q := by push_cast; ring

/-- **Expected frequency count** $\mathbb{E}[C_{l,n}]$ for $1 \le l$ under a random discrete
superpopulation $P$:
$\mathbb{E}[C_{l,n}] = \int_\Omega (\sum_{j=0}^\infty \binom{n}{l} P_\omega(j)^l
  (1 - P_\omega(j))^{n - l})\,d\mu(\omega)$. -/
theorem IsRandomDiscreteDist.integral_superpopFreqCount
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    ∫ z, (superpopFreqCount l z.2 : ℝ) ∂superpopJointMeasure μ P n =
      ∫ ω, (∑' j : ℕ, (n.choose l : ℝ) * P ω j ^ l * (1 - P ω j) ^ (n - l)) ∂μ := by
  let _ := hP.isProbabilityMeasure
  let _ := hP.isProbabilityMeasure_superpopJointMeasure n
  have hmeas_C : Measurable fun z : Ω × (Fin n → ℕ) ↦ (superpopFreqCount l z.2 : ℝ) :=
    (measurable_of_countable (fun x : Fin n → ℕ ↦ (superpopFreqCount l x : ℝ))).comp
      measurable_snd
  have hint_C : Integrable (fun z : Ω × (Fin n → ℕ) ↦ (superpopFreqCount l z.2 : ℝ))
      (superpopJointMeasure μ P n) := by
    refine Integrable.of_bound hmeas_C.aestronglyMeasurable n ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast superpopFreqCount_le l z.2
  rw [superpopJointMeasure_of_measurable hP.measurable] at hint_C ⊢
  rw [Measure.integral_compProd hint_C]
  refine integral_congr_ae ?_
  filter_upwards [hP.ae_nonneg, hP.ae_hasSum, hP.ae_le_one] with ω h0 h1 hp1
  rw [Kernel.comap_apply, integral_speciesSampleKernel_of_hasSum h0 h1]
  have hC_tsum : ∀ x : Fin n → ℕ,
      (superpopFreqCount l x : ℝ) =
        ∑' j : ℕ, if superpopAbundance x j = l then (1 : ℝ) else 0 := by
    intro x
    rw [tsum_eq_sum (s := Finset.univ.image x)]
    · simp [superpopFreqCount, Finset.sum_boole]
    · intro j hj
      have hzero : superpopAbundance x j = 0 := by
        rw [superpopAbundance, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hxi
        exact hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hxi⟩)
      have hne : superpopAbundance x j ≠ l := by omega
      exact ite_eq_right hne
  have hnonneg_term : ∀ j : ℕ,
      0 ≤ (n.choose l : ℝ) * P ω j ^ l * (1 - P ω j) ^ (n - l) := fun j ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (h0 j) l))
      (pow_nonneg (sub_nonneg.mpr (hp1 j)) _)
  have hbound_term : ∀ j : ℕ,
      (n.choose l : ℝ) * P ω j ^ l * (1 - P ω j) ^ (n - l) ≤ (n.choose l : ℝ) * P ω j := by
    intro j
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
    have hpow1 : P ω j ^ (m + 1) ≤ P ω j := by
      calc
        P ω j ^ (m + 1) = P ω j * P ω j ^ m := pow_succ' _ _
        _ ≤ P ω j * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (h0 j) (hp1 j)) (h0 j)
        _ = P ω j := mul_one _
    have hpow2 : (1 - P ω j) ^ (n - (m + 1)) ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr (hp1 j)) (sub_le_self _ (h0 j))
    calc
      (n.choose (m + 1) : ℝ) * P ω j ^ (m + 1) * (1 - P ω j) ^ (n - (m + 1))
        ≤ (n.choose (m + 1) : ℝ) * P ω j ^ (m + 1) * 1 :=
          mul_le_mul_of_nonneg_left hpow2 (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (h0 j) _))
      _ = (n.choose (m + 1) : ℝ) * P ω j ^ (m + 1) := mul_one _
      _ ≤ (n.choose (m + 1) : ℝ) * P ω j :=
          mul_le_mul_of_nonneg_left hpow1 (Nat.cast_nonneg _)
  have hsum_j : Summable fun j : ℕ ↦
      (n.choose l : ℝ) * P ω j ^ l * (1 - P ω j) ^ (n - l) :=
    Summable.of_nonneg_of_le hnonneg_term hbound_term (h1.summable.mul_left _)
  have hsum_x : Summable fun x : Fin n → ℕ ↦
      (∏ i : Fin n, P ω (x i)) * (superpopFreqCount l x : ℝ) := by
    refine Summable.of_nonneg_of_le
      (fun x ↦ mul_nonneg (sampleProd_nonneg h0 x) (Nat.cast_nonneg _))
      (fun x ↦ mul_le_mul_of_nonneg_left (by exact_mod_cast superpopFreqCount_le l x)
        (sampleProd_nonneg h0 x))
      ((hasSum_sampleProd h0 h1 n).summable.mul_right (n : ℝ))
  rw [← ENNReal.toReal_ofReal (tsum_nonneg fun x ↦
      mul_nonneg (sampleProd_nonneg h0 x) (Nat.cast_nonneg _)),
    ← ENNReal.toReal_ofReal (tsum_nonneg hnonneg_term)]
  congr 1
  rw [ENNReal.ofReal_tsum_of_nonneg
      (fun x ↦ mul_nonneg (sampleProd_nonneg h0 x) (Nat.cast_nonneg _)) hsum_x,
    ENNReal.ofReal_tsum_of_nonneg hnonneg_term hsum_j]
  trans ∑' x : Fin n → ℕ, ∑' j : ℕ,
      ENNReal.ofReal (if superpopAbundance x j = l then ∏ i : Fin n, P ω (x i) else 0)
  · congr 1 with x
    rw [hC_tsum x]
    have hfin_j : Summable fun j : ℕ ↦ if superpopAbundance x j = l then (1 : ℝ) else 0 :=
      summable_of_ne_finset_zero (s := Finset.univ.image x) fun j hj ↦ by
        have hzero : superpopAbundance x j = 0 := by
          rw [superpopAbundance, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _ hxi
          exact hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hxi⟩)
        have hne : superpopAbundance x j ≠ l := by omega
        exact ite_eq_right hne
    rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
      (fun j ↦ mul_nonneg (sampleProd_nonneg h0 x) (by split_ifs <;> norm_num))
      (hfin_j.mul_left _)]
    congr 1 with j
    split_ifs <;> simp
  · rw [tsum_comm]
    congr 1 with j
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun x ↦ by split_ifs <;> [exact sampleProd_nonneg h0 x; exact le_rfl])
      (Summable.of_nonneg_of_le
        (fun x ↦ by split_ifs <;> [exact sampleProd_nonneg h0 x; exact le_rfl])
        (fun x ↦ by split_ifs <;> [exact le_rfl; exact sampleProd_nonneg h0 x])
        (hasSum_sampleProd h0 h1 n).summable),
      tsum_sampleProd_abundance_eq h0 h1 j l]

/-- **Expected frequency count** $\mathbb{E}[C_{l,n}]$ for $1 \le l$ in terms of
`structuralMeasure μ P`:
$\mathbb{E}[C_{l,n}] = \binom{n}{l} \int q^{l-1} (1 - q)^{n - l}\,d\nu(q)$. -/
theorem IsRandomDiscreteDist.integral_superpopFreqCount_eq_structural
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    ∫ z, (superpopFreqCount l z.2 : ℝ) ∂superpopJointMeasure μ P n =
      (n.choose l : ℝ) *
        ∫ q, q ^ (l - 1) * (1 - q) ^ (n - l) ∂structuralMeasure μ P := by
  rw [hP.integral_superpopFreqCount n hl]
  have h1 :
      ∫ ω, (∑' j : ℕ, (n.choose l : ℝ) * P ω j ^ l * (1 - P ω j) ^ (n - l)) ∂μ =
      ∫ q, q⁻¹ * ((n.choose l : ℝ) * q ^ l * (1 - q) ^ (n - l)) ∂structuralMeasure μ P := by
    refine hP.integral_tsum_eq_structuralMeasure
      (f := fun q ↦ (n.choose l : ℝ) * q ^ l * (1 - q) ^ (n - l))
      (((measurable_const.mul (measurable_id.pow_const l)).mul
        ((measurable_const.sub measurable_id).pow_const (n - l))))
      (by
        have hl0 : l ≠ 0 := by omega
        simp [zero_pow hl0])
      (fun q hq ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq.1 l))
        (pow_nonneg (sub_nonneg.mpr hq.2) _))
      ⟨n.choose l, Nat.cast_nonneg _, fun q hq ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
    have hpow1 : q ^ (m + 1) ≤ q := by
      calc
        q ^ (m + 1) = q * q ^ m := pow_succ' _ _
        _ ≤ q * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hq.1.le hq.2) hq.1.le
        _ = q := mul_one _
    have hpow2 : (1 - q) ^ (n - (m + 1)) ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr hq.2) (sub_le_self _ hq.1.le)
    calc
      (n.choose (m + 1) : ℝ) * q ^ (m + 1) * (1 - q) ^ (n - (m + 1))
        ≤ (n.choose (m + 1) : ℝ) * q ^ (m + 1) * 1 :=
          mul_le_mul_of_nonneg_left hpow2 (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq.1.le _))
      _ = (n.choose (m + 1) : ℝ) * q ^ (m + 1) := mul_one _
      _ ≤ (n.choose (m + 1) : ℝ) * q := mul_le_mul_of_nonneg_left hpow1 (Nat.cast_nonneg _)
  rw [h1, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hP.ae_mem_Ioc_structuralMeasure] with q hq
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  have hq0 : q ≠ 0 := hq.1.ne'
  simp only [Nat.add_sub_cancel]
  rw [pow_succ']
  field_simp [hq0]

/-! ### 2. Induced sample partition, ordered appearance species, and Kingman's EPPF -/

/-- The finite partition of $\mathrm{Fin}\,n$ induced by a sample tuple
$x : \mathrm{Fin}\,n \to \mathbb{N}$, whose blocks are the nonempty fibers
$\{i \in \mathrm{Fin}\,n \mid x_i = j\}$ for $j \in \mathrm{range}(x)$. -/
noncomputable def sampleFinpartition {n : ℕ} (x : Fin n → ℕ) :
    Finpartition (Finset.univ : Finset (Fin n)) := by
  classical
  exact Finpartition.ofSetoid
    { r := fun i₁ i₂ ↦ x i₁ = x i₂
      iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ }

/-- Characterization of the blocks of `sampleFinpartition x`: a subset $B \subseteq \mathrm{Fin}\,n$
is a block if and only if $B = \{i \mid x_i = j\}$ for some observed species $j$ in `x`. -/
theorem mem_parts_sampleFinpartition {n : ℕ} {x : Fin n → ℕ} {B : Finset (Fin n)} :
    B ∈ (sampleFinpartition x).parts ↔
      ∃ j ∈ Finset.univ.image x, ({i : Fin n | x i = j} : Finset (Fin n)) = B := by
  classical
  constructor
  · intro hB
    obtain ⟨i, hi⟩ := (sampleFinpartition x).nonempty_of_mem_parts hB
    have hpart : (sampleFinpartition x).part i = B :=
      (sampleFinpartition x).part_eq_of_mem hB hi
    refine ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i), ?_⟩
    rw [← hpart]
    ext r
    have hmem : r ∈ (sampleFinpartition x).part i ↔ x i = x r :=
      Finpartition.mem_part_ofSetoid_iff_rel
    simpa [eq_comm] using hmem.symm
  · rintro ⟨j, hj, rfl⟩
    rw [Finset.mem_image] at hj
    rcases hj with ⟨i, _, rfl⟩
    have hpart : ({r : Fin n | x r = x i} : Finset (Fin n)) = (sampleFinpartition x).part i := by
      ext r
      have hmem : r ∈ (sampleFinpartition x).part i ↔ x i = x r :=
        Finpartition.mem_part_ofSetoid_iff_rel
      simpa [eq_comm] using hmem.symm
    rw [hpart]
    exact (sampleFinpartition x).part_mem.mpr (Finset.mem_univ i)

/-- Two sample indices lie in the same block of `sampleFinpartition x` iff they have equal
species labels. -/
theorem sampleFinpartition_eq_iff {n : ℕ} {x y : Fin n → ℕ} :
    sampleFinpartition x = sampleFinpartition y ↔
      ∀ i₁ i₂ : Fin n, (x i₁ = x i₂ ↔ y i₁ = y i₂) := by
  classical
  constructor
  · intro h i₁ i₂
    have hmem : i₂ ∈ (sampleFinpartition x).part i₁ ↔ i₂ ∈ (sampleFinpartition y).part i₁ := by
      rw [h]
    change i₂ ∈ (Finpartition.ofSetoid
      { r := fun a b ↦ x a = x b
        iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ }).part i₁ ↔
      i₂ ∈ (Finpartition.ofSetoid
      { r := fun a b ↦ y a = y b
        iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ }).part i₁ at hmem
    rw [Finpartition.mem_part_ofSetoid_iff_rel, Finpartition.mem_part_ofSetoid_iff_rel] at hmem
    exact hmem
  · intro h
    ext B
    rw [mem_parts_sampleFinpartition, mem_parts_sampleFinpartition]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [Finset.mem_image] at hj
      rcases hj with ⟨i₁, _, rfl⟩
      refine ⟨y i₁, Finset.mem_image_of_mem y (Finset.mem_univ i₁), ?_⟩
      ext i₂
      simpa using (h i₂ i₁).symm
    · rintro ⟨j, hj, rfl⟩
      rw [Finset.mem_image] at hj
      rcases hj with ⟨i₁, _, rfl⟩
      refine ⟨x i₁, Finset.mem_image_of_mem x (Finset.mem_univ i₁), ?_⟩
      ext i₂
      simpa using h i₂ i₁

/-- Membership in the block of `sampleFinpartition x` containing index `a`. -/
theorem mem_part_sampleFinpartition {n : ℕ} (x : Fin n → ℕ) (a b : Fin n) :
    b ∈ (sampleFinpartition x).part a ↔ x a = x b := by
  classical
  change b ∈ (Finpartition.ofSetoid
    { r := fun i₁ i₂ ↦ x i₁ = x i₂
      iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ }).part a ↔ x a = x b
  exact Finpartition.mem_part_ofSetoid_iff_rel

/-- The number of blocks of `sampleFinpartition x` equals `superpopDistinctSpecies x`. -/
@[simp, grind =]
theorem parts_card_sampleFinpartition {n : ℕ} (x : Fin n → ℕ) :
    (sampleFinpartition x).parts.card = superpopDistinctSpecies x := by
  rw [superpopDistinctSpecies_def]
  symm
  refine Finset.card_bij (fun j _ ↦ ({i : Fin n | x i = j} : Finset (Fin n))) ?_ ?_ ?_
  · intro j hj
    exact mem_parts_sampleFinpartition.mpr ⟨j, hj, rfl⟩
  · intro j₁ hj₁ j₂ _ hEq
    rw [Finset.mem_image] at hj₁
    rcases hj₁ with ⟨i, _, rfl⟩
    have hi : i ∈ ({r : Fin n | x r = x i} : Finset (Fin n)) := by simp
    rw [hEq] at hi
    simpa [eq_comm] using hi
  · intro B hB
    rcases mem_parts_sampleFinpartition.mp hB with ⟨j, hj, hBj⟩
    exact ⟨j, hj, hBj⟩

/-- For $1 \le l$, the number of blocks of size $l$ in `sampleFinpartition x` equals
`superpopFreqCount l x`. -/
theorem card_filter_parts_sampleFinpartition {n : ℕ} (x : Fin n → ℕ) {l : ℕ} (_hl : 1 ≤ l) :
    #{B ∈ (sampleFinpartition x).parts | B.card = l} = superpopFreqCount l x := by
  rw [superpopFreqCount_def]
  symm
  refine Finset.card_bij (fun j _ ↦ ({i : Fin n | x i = j} : Finset (Fin n))) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨mem_parts_sampleFinpartition.mpr ⟨j, hj.1, rfl⟩, hj.2⟩
  · intro j₁ hj₁ j₂ _ hEq
    rw [Finset.mem_filter, Finset.mem_image] at hj₁
    rcases hj₁.1 with ⟨i, _, rfl⟩
    have hi : i ∈ ({r : Fin n | x r = x i} : Finset (Fin n)) := by simp
    rw [hEq] at hi
    simpa [eq_comm] using hi
  · intro B hB
    rw [Finset.mem_filter] at hB
    rcases mem_parts_sampleFinpartition.mp hB.1 with ⟨j, hj, hBj⟩
    refine ⟨j, Finset.mem_filter.mpr ⟨hj, ?_⟩, hBj⟩
    simpa [superpopAbundance, ← hBj] using hB.2

/-- Minimum element of a block $B \in \pi.\mathrm{parts}$ of a partition of $\mathrm{Fin}\,n$. -/
def partMin {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) (B : π.parts) : Fin n :=
  B.1.min' (π.nonempty_of_mem_parts B.2)

private lemma partMin_injective {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) :
    Function.Injective (partMin π) := by
  intro B₁ B₂ hEq
  apply Subtype.ext
  have h1 : partMin π B₁ ∈ B₁.1 := Finset.min'_mem B₁.1 (π.nonempty_of_mem_parts B₁.2)
  have h2 : partMin π B₂ ∈ B₂.1 := Finset.min'_mem B₂.1 (π.nonempty_of_mem_parts B₂.2)
  rw [← hEq] at h2
  exact π.eq_of_mem_parts B₁.2 B₂.2 h1 h2

/-- Canonical ordering equivalence `Fin π.parts.card ≃ π.parts` of the blocks of a partition $\pi$
of $\mathrm{Fin}\,n$ in increasing order of their least element (order of first appearance). -/
noncomputable def orderedPartsEquiv {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    Fin π.parts.card ≃ π.parts := by
  let S : Finset (Fin n) := Finset.univ.map ⟨partMin π, partMin_injective π⟩
  have hS : S.card = π.parts.card := by
    simp [S]
  exact (S.orderIsoOfFin hS).toEquiv.trans
    { toFun := fun m ↦
        ⟨π.part m.1, π.part_mem.mpr (Finset.mem_univ m.1)⟩
      invFun := fun B ↦
        ⟨partMin π B, Finset.mem_map.mpr ⟨B, Finset.mem_univ B, rfl⟩⟩
      left_inv := fun m ↦ by
        rcases Finset.mem_map.mp m.2 with ⟨B, _, hmB⟩
        apply Subtype.ext
        dsimp
        have hpart : π.part m.1 = B.1 :=
          π.part_eq_of_mem B.2 (hmB ▸ Finset.min'_mem B.1 (π.nonempty_of_mem_parts B.2))
        simpa [partMin, hpart] using hmB
      right_inv := fun B ↦ by
        apply Subtype.ext
        exact π.part_eq_of_mem B.2 (Finset.min'_mem B.1 (π.nonempty_of_mem_parts B.2)) }

/-- The least element of `(orderedPartsEquiv π j).1` equals the $j$-th sorted block minimum. -/
theorem partMin_orderedPartsEquiv_strictMono {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    StrictMono (fun j : Fin π.parts.card ↦
      ((orderedPartsEquiv π j).1).min' (π.nonempty_of_mem_parts (orderedPartsEquiv π j).2)) := by
  let S : Finset (Fin n) := Finset.univ.map ⟨partMin π, partMin_injective π⟩
  have hS : S.card = π.parts.card := by simp [S]
  have heq : (fun j : Fin π.parts.card ↦
      ((orderedPartsEquiv π j).1).min' (π.nonempty_of_mem_parts (orderedPartsEquiv π j).2)) =
      fun j ↦ (S.orderEmbOfFin hS) j := by
    ext j
    have hm : (S.orderEmbOfFin hS j) ∈ S := S.orderEmbOfFin_mem hS j
    rcases Finset.mem_map.mp hm with ⟨B, _, hB⟩
    have hpart : π.part (S.orderEmbOfFin hS j) = B.1 :=
      π.part_eq_of_mem B.2 (hB ▸ Finset.min'_mem B.1 (π.nonempty_of_mem_parts B.2))
    have hmin_eq : ((orderedPartsEquiv π j).1).min'
        (π.nonempty_of_mem_parts (orderedPartsEquiv π j).2) = partMin π B := by
      have h1 : (orderedPartsEquiv π j).1 = π.part (S.orderEmbOfFin hS j) := rfl
      simp_rw [partMin]
      simp [h1.trans hpart]
    rw [hmin_eq]
    exact congrArg Fin.val hB
  rw [heq]
  exact (S.orderEmbOfFin hS).strictMono

/-- Positivity of `π.parts.card` whenever $0 < n$. -/
theorem parts_card_pos_of_pos {n : ℕ} (hn : 0 < n)
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    0 < π.parts.card := by
  refine Finset.card_pos.mpr (π.parts_nonempty ?_)
  rw [Finset.bot_eq_empty]
  exact Finset.nonempty_iff_ne_empty.mp ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- For $0 < n$, the initial block `orderedPartsEquiv π ⟨0, _⟩` is the block containing `⟨0, hn⟩`,
and its minimum element is `⟨0, hn⟩`. -/
theorem orderedPartsEquiv_zero_eq_part_zero {n : ℕ} (hn : 0 < n)
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    (orderedPartsEquiv π ⟨0, parts_card_pos_of_pos hn π⟩).1 = π.part ⟨0, hn⟩ := by
  let S : Finset (Fin n) := Finset.univ.map ⟨partMin π, partMin_injective π⟩
  have hS : S.card = π.parts.card := by simp [S]
  change π.part (S.orderEmbOfFin hS ⟨0, parts_card_pos_of_pos hn π⟩) = π.part ⟨0, hn⟩
  rw [Finset.orderEmbOfFin_zero hS (parts_card_pos_of_pos hn π)]
  have h0S : (⟨0, hn⟩ : Fin n) ∈ S := by
    let B0 : π.parts := ⟨π.part ⟨0, hn⟩, π.part_mem.mpr (Finset.mem_univ _)⟩
    have hmin0 : partMin π B0 = ⟨0, hn⟩ := by
      apply le_antisymm
      · exact Finset.min'_le B0.1 ⟨0, hn⟩ (π.mem_part (Finset.mem_univ _))
      · exact Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
    exact Finset.mem_map.mpr ⟨B0, Finset.mem_univ B0, hmin0⟩
  have hminS : S.min' (Finset.card_pos.mp (hS.symm ▸ parts_card_pos_of_pos hn π)) = ⟨0, hn⟩ :=
    le_antisymm (Finset.min'_le S ⟨0, hn⟩ h0S) (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
  rw [hminS]

/-- The $j$-th distinct species label observed in sample $x$ in order of first appearance
(defaulting to $0$ when $j \ge K_n(x)$). -/
noncomputable def orderedAppearanceSpecies {n : ℕ} (x : Fin n → ℕ) (j : ℕ) : ℕ :=
  if h : j < (sampleFinpartition x).parts.card then
    let B := orderedPartsEquiv (sampleFinpartition x) ⟨j, h⟩
    x (B.1.min' ((sampleFinpartition x).nonempty_of_mem_parts B.2))
  else 0

/-- Definitional unfolding of `orderedAppearanceSpecies`. -/
theorem orderedAppearanceSpecies_def {n : ℕ} (x : Fin n → ℕ) (j : ℕ) :
    orderedAppearanceSpecies x j =
      if h : j < (sampleFinpartition x).parts.card then
        let B := orderedPartsEquiv (sampleFinpartition x) ⟨j, h⟩
        x (B.1.min' ((sampleFinpartition x).nonempty_of_mem_parts B.2))
      else 0 := by
  rfl

/-- Population frequency $\tilde{P}_{j+1} = P_\omega(\text{orderedAppearanceSpecies } x\, j)$ of
the $(j+1)$-th distinct species encountered in order of appearance. -/
noncomputable def orderedSpeciesFreq {Ω : Type*} (P : Ω → ℕ → ℝ) {n : ℕ}
    (ω : Ω) (x : Fin n → ℕ) (j : ℕ) : ℝ :=
  P ω (orderedAppearanceSpecies x j)

/-- Definitional unfolding of `orderedSpeciesFreq`. -/
@[simp, grind =]
theorem orderedSpeciesFreq_apply {Ω : Type*} (P : Ω → ℕ → ℝ) {n : ℕ}
    (ω : Ω) (x : Fin n → ℕ) (j : ℕ) :
    orderedSpeciesFreq P ω x j = P ω (orderedAppearanceSpecies x j) := by
  rfl

/-- Measurability of `(ω, x) ↦ orderedSpeciesFreq P ω x j` whenever `P` is measurable. -/
theorem measurable_orderedSpeciesFreq {Ω : Type*} [MeasurableSpace Ω]
    {P : Ω → ℕ → ℝ} (hP : Measurable P) (n j : ℕ) :
    Measurable fun z : Ω × (Fin n → ℕ) ↦ orderedSpeciesFreq P z.1 z.2 j := by
  have heval : Measurable fun q : (ℕ → ℝ) × ℕ ↦ q.1 q.2 :=
    measurable_from_prod_countable_left fun k ↦ measurable_pi_apply k
  have hidx : Measurable fun x : Fin n → ℕ ↦ orderedAppearanceSpecies x j :=
    measurable_of_countable _
  have hcomp : Measurable (fun z : Ω × (Fin n → ℕ) ↦ P z.1 (orderedAppearanceSpecies z.2 j)) :=
    heval.comp ((hP.comp measurable_fst).prodMk (hidx.comp measurable_snd))
  simpa only [orderedSpeciesFreq_apply] using hcomp

/-- For $n > 0$, the initial ordered species label `orderedAppearanceSpecies x 0` is `x ⟨0, hn⟩`. -/
@[simp, grind =]
theorem orderedAppearanceSpecies_zero {n : ℕ} (hn : 0 < n) (x : Fin n → ℕ) :
    orderedAppearanceSpecies x 0 = x ⟨0, hn⟩ := by
  classical
  have hpos : 0 < (sampleFinpartition x).parts.card :=
    parts_card_pos_of_pos hn (sampleFinpartition x)
  rw [orderedAppearanceSpecies_def, dite_eq_left hpos]
  dsimp only
  have hB0 : (orderedPartsEquiv (sampleFinpartition x) ⟨0, hpos⟩).1 =
      (sampleFinpartition x).part ⟨0, hn⟩ :=
    orderedPartsEquiv_zero_eq_part_zero hn (sampleFinpartition x)
  set i₀ := ((orderedPartsEquiv (sampleFinpartition x) ⟨0, hpos⟩).1).min'
    ((sampleFinpartition x).nonempty_of_mem_parts
      (orderedPartsEquiv (sampleFinpartition x) ⟨0, hpos⟩).2)
  have hi₀ : i₀ ∈ (sampleFinpartition x).part ⟨0, hn⟩ := by
    rw [← hB0]
    exact Finset.min'_mem _ _
  have hi₀' : i₀ ∈ (Finpartition.ofSetoid
      { r := fun a b ↦ x a = x b
        iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ }).part ⟨0, hn⟩ := hi₀
  exact (Finpartition.mem_part_ofSetoid_iff_rel.mp hi₀').symm

/-- For $n > 0$, the initial ordered species frequency $\tilde{P}_1$ agrees with
`superpopFirstPickFreq P hn (ω, x)`. -/
theorem orderedSpeciesFreq_zero_eq_superpopFirstPickFreq {Ω : Type*} (P : Ω → ℕ → ℝ)
    {n : ℕ} (hn : 0 < n) (ω : Ω) (x : Fin n → ℕ) :
    orderedSpeciesFreq P ω x 0 = superpopFirstPickFreq P hn (ω, x) := by
  rw [orderedSpeciesFreq_apply, orderedAppearanceSpecies_zero hn x, superpopFirstPickFreq_apply]

/-- Kingman's exchangeable partition probability function (EPPF) induced by a random discrete
superpopulation $P$: for block sizes $m : \mathrm{Fin}\,k \to \mathbb{N}$,
$p(m_1, \dots, m_k) = \sum_{f : \mathrm{Fin}\,k \hookrightarrow \mathbb{N}}
  \int_\Omega \prod_{j=0}^{k-1} P_\omega(f(j))^{m_j}\,d\mu(\omega)$. -/
noncomputable def kingmanEPPF {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : Ω → ℕ → ℝ) {k : ℕ} (m : Fin k → ℕ) : ℝ :=
  ∑' f : Fin k ↪ ℕ, ∫ ω, (∏ j : Fin k, P ω (f j) ^ m j) ∂μ

/-- Definitional unfolding of `kingmanEPPF`. -/
theorem kingmanEPPF_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : Ω → ℕ → ℝ) {k : ℕ} (m : Fin k → ℕ) :
    kingmanEPPF μ P m = ∑' f : Fin k ↪ ℕ, ∫ ω, (∏ j : Fin k, P ω (f j) ^ m j) ∂μ := by
  rfl

private lemma prod_pow_le_prod {p : ℕ → ℝ} (h0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {k : ℕ} {m : Fin k → ℕ} (hm : ∀ j, 1 ≤ m j) (f : Fin k → ℕ) :
    ∏ j : Fin k, p (f j) ^ m j ≤ ∏ j : Fin k, p (f j) := by
  refine Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (h0 (f j)) _) fun j _ ↦ ?_
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (hm j)
  rw [hr, pow_succ']
  calc
    p (f j) * p (f j) ^ r ≤ p (f j) * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (h0 (f j)) (hp1 (f j))) (h0 (f j))
    _ = p (f j) := mul_one _

private lemma summable_kingman_pointwise {p : ℕ → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : HasSum p 1)
    {k : ℕ} {m : Fin k → ℕ} (hm : ∀ j, 1 ≤ m j) :
    Summable (fun f : Fin k ↪ ℕ ↦ ∏ j : Fin k, p (f j) ^ m j) ∧
      (∑' f : Fin k ↪ ℕ, ∏ j : Fin k, p (f j) ^ m j) ≤ 1 := by
  have hp1 : ∀ i, p i ≤ 1 := fun i ↦
    (Summable.le_tsum h1.summable i fun r _ ↦ h0 r).trans_eq h1.tsum_eq
  have hsum_all : Summable fun g : Fin k → ℕ ↦ ∏ j : Fin k, p (g j) ^ m j :=
    Summable.of_nonneg_of_le
      (fun g ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg (h0 (g j)) _)
      (fun g ↦ prod_pow_le_prod h0 hp1 hm g)
      (hasSum_sampleProd h0 h1 k).summable
  have hinj : Function.Injective (fun f : Fin k ↪ ℕ ↦ (f : Fin k → ℕ)) := DFunLike.coe_injective
  have hsum_emb : Summable fun f : Fin k ↪ ℕ ↦ ∏ j : Fin k, p (f j) ^ m j :=
    hsum_all.comp_injective hinj
  refine ⟨hsum_emb, ?_⟩
  calc
    (∑' f : Fin k ↪ ℕ, ∏ j : Fin k, p (f j) ^ m j)
      ≤ ∑' g : Fin k → ℕ, ∏ j : Fin k, p (g j) ^ m j :=
        tsum_comp_le_tsum_of_inj hsum_all
          (fun g ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg (h0 _) _) hinj
    _ ≤ ∑' g : Fin k → ℕ, ∏ j : Fin k, p (g j) :=
        Summable.tsum_le_tsum (fun g ↦ prod_pow_le_prod h0 hp1 hm g)
          hsum_all (hasSum_sampleProd h0 h1 k).summable
    _ = 1 := (hasSum_sampleProd h0 h1 k).tsum_eq

/-- Summability of the expectation series defining `kingmanEPPF μ P m` whenever every multiplicity
satisfies $1 \le m_j$. -/
theorem IsRandomDiscreteDist.summable_kingmanEPPF
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) {k : ℕ} {m : Fin k → ℕ} (hm : ∀ j, 1 ≤ m j) :
    Summable fun f : Fin k ↪ ℕ ↦ ∫ ω, (∏ j : Fin k, P ω (f j) ^ m j) ∂μ := by
  let _ := hP.isProbabilityMeasure
  have hm_f : ∀ f : Fin k ↪ ℕ, AEStronglyMeasurable (fun ω ↦ ∏ j : Fin k, P ω (f j) ^ m j) μ :=
    fun f ↦ (Finset.measurable_prod Finset.univ fun j _ ↦
      (((measurable_pi_apply (f j)).comp hP.measurable).pow_const (m j))).aestronglyMeasurable
  have hint_f : ∀ f : Fin k ↪ ℕ, Integrable (fun ω ↦ ∏ j : Fin k, P ω (f j) ^ m j) μ := by
    intro f
    refine Integrable.of_bound (hm_f f) 1 ?_
    filter_upwards [hP.ae_nonneg, hP.ae_le_one] with ω h0 hp1
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ pow_nonneg (h0 _) _)]
    exact Finset.prod_le_one₀ (fun j _ ↦ pow_nonneg (h0 _) _)
      (fun j _ ↦ pow_le_one₀ (h0 _) (hp1 _))
  refine summable_of_sum_le (c := 1) (fun f ↦ integral_nonneg_of_ae ?_) fun u ↦ ?_
  · filter_upwards [hP.ae_nonneg] with ω h0
    exact Finset.prod_nonneg fun j _ ↦ pow_nonneg (h0 _) _
  · rw [← integral_finsetSum u fun f _ ↦ hint_f f]
    have hle1 : (∫ ω, ∑ f ∈ u, ∏ j : Fin k, P ω (f j) ^ m j ∂μ) ≤ ∫ _ : Ω, (1 : ℝ) ∂μ := by
      refine integral_mono_ae (integrable_finsetSum u fun f _ ↦ hint_f f) (integrable_const 1) ?_
      filter_upwards [hP.ae_nonneg, hP.ae_hasSum] with ω h0 h1
      have hpt := summable_kingman_pointwise h0 h1 hm
      exact (Summable.sum_le_tsum u
        (fun f _ ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg (h0 _) _) hpt.1).trans hpt.2
    simpa using hle1

/-- Fubini interchange for `kingmanEPPF`: when $\forall j,\, 1 \le m_j$,
`kingmanEPPF μ P m = ∫ ω, (∑' f : Fin k ↪ ℕ, ∏ j : Fin k, P ω (f j) ^ m j) ∂μ`. -/
theorem IsRandomDiscreteDist.kingmanEPPF_eq_integral_tsum
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) {k : ℕ} {m : Fin k → ℕ} (hm : ∀ j, 1 ≤ m j) :
    kingmanEPPF μ P m =
      ∫ ω, (∑' f : Fin k ↪ ℕ, ∏ j : Fin k, P ω (f j) ^ m j) ∂μ := by
  let _ := hP.isProbabilityMeasure
  have : Countable (Fin k ↪ ℕ) :=
    Function.Injective.countable (f := fun f : Fin k ↪ ℕ ↦ (f : Fin k → ℕ)) DFunLike.coe_injective
  rw [kingmanEPPF_def]
  symm
  have hm_f : ∀ f : Fin k ↪ ℕ, AEStronglyMeasurable (fun ω ↦ ∏ j : Fin k, P ω (f j) ^ m j) μ :=
    fun f ↦ (Finset.measurable_prod Finset.univ fun j _ ↦
      (((measurable_pi_apply (f j)).comp hP.measurable).pow_const (m j))).aestronglyMeasurable
  refine MeasureTheory.integral_tsum hm_f ?_
  rw [← lintegral_tsum fun f ↦ (hm_f f).eNorm]
  have hae : ∀ᵐ ω ∂μ, (∑' f : Fin k ↪ ℕ, ‖∏ j : Fin k, P ω (f j) ^ m j‖ₑ) ≤ 1 := by
    filter_upwards [hP.ae_nonneg, hP.ae_hasSum] with ω h0 h1
    have hpt := summable_kingman_pointwise h0 h1 hm
    have heq : (fun f : Fin k ↪ ℕ ↦ ‖∏ j : Fin k, P ω (f j) ^ m j‖ₑ) =
        fun f ↦ ENNReal.ofReal (∏ j : Fin k, P ω (f j) ^ m j) := by
      ext f
      exact Real.eNorm_eq_ofReal (Finset.prod_nonneg fun j _ ↦ pow_nonneg (h0 _) _)
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
      (fun f ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg (h0 _) _) hpt.1]
    exact ENNReal.ofReal_le_one.mpr hpt.2
  have hle : (∫⁻ ω, ∑' f : Fin k ↪ ℕ, ‖∏ j : Fin k, P ω (f j) ^ m j‖ₑ ∂μ) ≤ 1 :=
    (lintegral_mono_ae hae).trans_eq (by simp)
  exact ne_top_of_le_ne_top ENNReal.one_ne_top hle

end Papers.arxiv_1901_09665

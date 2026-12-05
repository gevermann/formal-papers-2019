module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcos Matabuena, "Energy distance and
   kernel mean embedding for two sample survival test", arXiv:1901.00833 (v1),
   https://arxiv.org/abs/1901.00833v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Resampling.PermutationTest
public import Papers.arxiv_1901_00833.CensoredStatistics

import Mathlib.Tactic.Positivity

/-!
# Exact Two-Sample Censored Permutation Test & Finite-Sample Null Validity

Formalization of Section 5.2 of Marcos Matabuena, *"Energy distance and kernel mean embedding for
two sample survival test"*, `arXiv:1901.00833v1`, proved in Lean under standard Lean axioms.

## Main declarations

- `poolSamples`, `subsetGroup0`, `subsetGroup1`, `twoSamplePermPValue`,
  `inv_choose_le_twoSamplePermPValue`, `twoSamplePermPValue_le_one`,
  `twoSamplePermPValue_eq_randomizationPValue`, `measureReal_twoSamplePermPValue_le`,
  `measureReal_twoSamplePermPValue_censoredEnergyUStat_le`,
  `measureReal_twoSamplePermPValue_censoredMmdUStat_le`,
  `measureReal_twoSamplePermPValue_scaledCensoredEnergyStat_le`,
  `measureReal_twoSamplePermPValue_scaledCensoredMmdStat_le`: exact $\binom{n_0 + n_1}{n_0}$
  subset-combination permutation $p$-value and finite-sample super-uniform Type-I error validity
  under null exchangeability ($P_0 = P_1$ and $Q_0 = Q_1$).

## Source correspondence

From `document.tex` (`arXiv:1901.00833v1`, Section 5.2,
lines 1019–1034):

- `twoSamplePermPValue`, `inv_choose_le_twoSamplePermPValue`, `twoSamplePermPValue_le_one`,
  `twoSamplePermPValue_eq_randomizationPValue`, `measureReal_twoSamplePermPValue_le` and
  instantiations on `censoredEnergyUStat`, `censoredMmdUStat`, `scaledCensoredEnergyStat`, and
  `scaledCensoredMmdStat`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_1901_00833

section PermutationTest

/-- Pooled vector `Fin.append X₀ X₁ : Fin (n₀ + n₁) → α` combining Group 0 and Group 1. -/
def poolSamples {α : Type*} {n₀ n₁ : ℕ} (X₀ : Fin n₀ → α) (X₁ : Fin n₁ → α) :
    Fin (n₀ + n₁) → α :=
  Fin.append X₀ X₁

theorem poolSamples_def {α : Type*} {n₀ n₁ : ℕ} (X₀ : Fin n₀ → α) (X₁ : Fin n₁ → α) :
    poolSamples X₀ X₁ = Fin.append X₀ X₁ := by rfl

/-- Ordered group-0 subsample extracted from pooled vector `Z : Fin (n₀ + n₁) → α` on an
`n₀`-element subset `S`. -/
def subsetGroup0 {α : Type*} {n₀ n₁ : ℕ} (S : Finset (Fin (n₀ + n₁))) (hS : S.card = n₀)
    (Z : Fin (n₀ + n₁) → α) : Fin n₀ → α :=
  fun i ↦ Z (S.orderEmbOfFin hS i)

/-- Ordered group-1 complement subsample extracted from pooled vector `Z : Fin (n₀ + n₁) → α` on
`Sᶜ`. -/
def subsetGroup1 {α : Type*} {n₀ n₁ : ℕ} (S : Finset (Fin (n₀ + n₁))) (hS : S.card = n₀)
    (Z : Fin (n₀ + n₁) → α) : Fin n₁ → α :=
  fun j ↦ Z (Sᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hS]; omega) j)

private def initialSubset (n₀ n₁ : ℕ) : Finset (Fin (n₀ + n₁)) :=
  Finset.univ.map ⟨Fin.castAdd n₁, Fin.castAdd_injective n₀ n₁⟩

private lemma card_initialSubset (n₀ n₁ : ℕ) : (initialSubset n₀ n₁).card = n₀ := by
  simp [initialSubset]

private lemma mem_initialSubset_iff {n₀ n₁ : ℕ} (k : Fin (n₀ + n₁)) :
    k ∈ initialSubset n₀ n₁ ↔ k.1 < n₀ := by
  simp only [initialSubset, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
  refine ⟨?_, fun hk ↦ ⟨⟨k.1, hk⟩, Fin.ext rfl⟩⟩
  rintro ⟨i, rfl⟩; exact i.2

private lemma natAdd_inj {n₀ n₁ : ℕ} :
    Function.Injective (Fin.natAdd n₀ : Fin n₁ → Fin (n₀ + n₁)) :=
  fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

private lemma initialSubset_compl (n₀ n₁ : ℕ) :
    (initialSubset n₀ n₁)ᶜ = Finset.univ.map ⟨Fin.natAdd n₀, natAdd_inj⟩ := by
  ext k
  simp only [Finset.mem_compl, mem_initialSubset_iff, Finset.mem_map, Finset.mem_univ,
    Function.Embedding.coeFn_mk, true_and]
  refine ⟨fun hk ↦ ⟨⟨k.1 - n₀, by omega⟩, Fin.ext (by simp; omega)⟩, ?_⟩
  rintro ⟨j, rfl⟩; simp

private lemma orderEmbOfFin_initialSubset (n₀ n₁ : ℕ) (i : Fin n₀) :
    (initialSubset n₀ n₁).orderEmbOfFin (card_initialSubset n₀ n₁) i = Fin.castAdd n₁ i := by
  have hfn : (Fin.castAdd n₁ : Fin n₀ → Fin (n₀ + n₁)) =
      (initialSubset n₀ n₁).orderEmbOfFin (card_initialSubset n₀ n₁) :=
    Finset.orderEmbOfFin_unique (card_initialSubset n₀ n₁)
      (fun k ↦ (mem_initialSubset_iff (Fin.castAdd n₁ k)).mpr k.2) fun _ _ h ↦ h
  exact congrFun hfn.symm i

private lemma orderEmbOfFin_initialSubset_compl (n₀ n₁ : ℕ) (j : Fin n₁) :
    ((initialSubset n₀ n₁)ᶜ).orderEmbOfFin
        (by rw [Finset.card_compl, Fintype.card_fin, card_initialSubset]; omega) j =
      Fin.natAdd n₀ j := by
  have hfn : (Fin.natAdd n₀ : Fin n₁ → Fin (n₀ + n₁)) =
      ((initialSubset n₀ n₁)ᶜ).orderEmbOfFin
        (by rw [Finset.card_compl, Fintype.card_fin, card_initialSubset]; omega) :=
    Finset.orderEmbOfFin_unique _
      (fun k ↦ by
        rw [initialSubset_compl, Finset.mem_map]
        exact ⟨k, Finset.mem_univ _, rfl⟩)
      fun a b hab ↦ Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hab)
  exact congrFun hfn.symm j

private lemma subsetGroup0_initialSubset {α : Type*} {n₀ n₁ : ℕ} (X₀ : Fin n₀ → α)
    (X₁ : Fin n₁ → α) :
    subsetGroup0 (initialSubset n₀ n₁) (card_initialSubset n₀ n₁) (poolSamples X₀ X₁) = X₀ := by
  ext i; simp [subsetGroup0, poolSamples, orderEmbOfFin_initialSubset, Fin.append_left]

private lemma subsetGroup1_initialSubset {α : Type*} {n₀ n₁ : ℕ} (X₀ : Fin n₀ → α)
    (X₁ : Fin n₁ → α) :
    subsetGroup1 (initialSubset n₀ n₁) (card_initialSubset n₀ n₁) (poolSamples X₀ X₁) = X₁ := by
  ext j; simp [subsetGroup1, poolSamples, orderEmbOfFin_initialSubset_compl, Fin.append_right]

/-- Exact two-sample $\binom{n_0 + n_1}{n_0}$ subset-combination permutation $p$-value
for a two-sample censored test statistic `θ`. -/
noncomputable def twoSamplePermPValue {n₀ n₁ : ℕ}
    (θ : (Fin n₀ → ℝ) → (Fin n₀ → Bool) → (Fin n₁ → ℝ) → (Fin n₁ → Bool) → ℝ)
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) : ℝ := by
  classical
  exact (((Finset.univ : Finset (Fin (n₀ + n₁))).powersetCard n₀).filter fun S ↦
    if hS : S.card = n₀ then
      θ X₀ δ₀ X₁ δ₁ ≤
        θ (subsetGroup0 S hS (poolSamples X₀ X₁)) (subsetGroup0 S hS (poolSamples δ₀ δ₁))
          (subsetGroup1 S hS (poolSamples X₀ X₁)) (subsetGroup1 S hS (poolSamples δ₀ δ₁))
    else False).card / (Nat.choose (n₀ + n₁) n₀ : ℝ)

theorem twoSamplePermPValue_def {n₀ n₁ : ℕ}
    (θ : (Fin n₀ → ℝ) → (Fin n₀ → Bool) → (Fin n₁ → ℝ) → (Fin n₁ → Bool) → ℝ)
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) :
    twoSamplePermPValue θ X₀ δ₀ X₁ δ₁ =
      (by
        classical
        exact (((Finset.univ : Finset (Fin (n₀ + n₁))).powersetCard n₀).filter fun S ↦
          if hS : S.card = n₀ then
            θ X₀ δ₀ X₁ δ₁ ≤
              θ (subsetGroup0 S hS (poolSamples X₀ X₁)) (subsetGroup0 S hS (poolSamples δ₀ δ₁))
                (subsetGroup1 S hS (poolSamples X₀ X₁)) (subsetGroup1 S hS (poolSamples δ₀ δ₁))
          else False).card / (Nat.choose (n₀ + n₁) n₀ : ℝ)) := by rfl

/-- The exact permutation $p$-value is always at least $\binom{n_0 + n_1}{n_0}^{-1}$. -/
theorem inv_choose_le_twoSamplePermPValue {n₀ n₁ : ℕ}
    (θ : (Fin n₀ → ℝ) → (Fin n₀ → Bool) → (Fin n₁ → ℝ) → (Fin n₁ → Bool) → ℝ)
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) :
    1 / (Nat.choose (n₀ + n₁) n₀ : ℝ) ≤ twoSamplePermPValue θ X₀ δ₀ X₁ δ₁ := by
  classical
  rw [twoSamplePermPValue_def]
  have hmem : initialSubset n₀ n₁ ∈
      ((Finset.univ : Finset (Fin (n₀ + n₁))).powersetCard n₀).filter fun S ↦
        if hS : S.card = n₀ then
          θ X₀ δ₀ X₁ δ₁ ≤
            θ (subsetGroup0 S hS (poolSamples X₀ X₁)) (subsetGroup0 S hS (poolSamples δ₀ δ₁))
              (subsetGroup1 S hS (poolSamples X₀ X₁)) (subsetGroup1 S hS (poolSamples δ₀ δ₁))
        else False := by
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_initialSubset n₀ n₁⟩, ?_⟩
    rw [dite_eq_left (card_initialSubset n₀ n₁), subsetGroup0_initialSubset,
      subsetGroup0_initialSubset, subsetGroup1_initialSubset, subsetGroup1_initialSubset]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.one_le_card.mpr ⟨_, hmem⟩)
    (Nat.cast_nonneg _)

/-- The exact permutation $p$-value is always at most $1$. -/
theorem twoSamplePermPValue_le_one {n₀ n₁ : ℕ}
    (θ : (Fin n₀ → ℝ) → (Fin n₀ → Bool) → (Fin n₁ → ℝ) → (Fin n₁ → Bool) → ℝ)
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) :
    twoSamplePermPValue θ X₀ δ₀ X₁ δ₁ ≤ 1 := by
  classical
  rw [twoSamplePermPValue_def]
  have hpos : (0 : ℝ) < (Nat.choose (n₀ + n₁) n₀ : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right n₀ n₁))
  rw [div_le_one hpos]
  exact_mod_cast
    (calc (((Finset.univ : Finset (Fin (n₀ + n₁))).powersetCard n₀).filter _).card
        ≤ ((Finset.univ : Finset (Fin (n₀ + n₁))).powersetCard n₀).card := Finset.card_filter_le _ _
      _ = Nat.choose (n₀ + n₁) n₀ := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])

/-- Pooled two-sample statistic evaluating `θ` on the first `n₀` and last `n₁` coordinates of
`Z : Fin (n₀ + n₁) → ℝ × Bool`. -/
noncomputable def pooledStat {n₀ n₁ : ℕ}
    (θ : (Fin n₀ → ℝ) → (Fin n₀ → Bool) → (Fin n₁ → ℝ) → (Fin n₁ → Bool) → ℝ)
    (Z : Fin (n₀ + n₁) → ℝ × Bool) : ℝ :=
  θ (fun i ↦ (Z (Fin.castAdd n₁ i)).1) (fun i ↦ (Z (Fin.castAdd n₁ i)).2)
    (fun j ↦ (Z (Fin.natAdd n₀ j)).1) (fun j ↦ (Z (Fin.natAdd n₀ j)).2)

private lemma pooledStat_subset_perm {n₀ n₁ : ℕ}
    {θ : (Fin n₀ → ℝ) → (Fin n₀ → Bool) → (Fin n₁ → ℝ) → (Fin n₁ → Bool) → ℝ}
    (hθ_perm : ∀ (π₀ : Equiv.Perm (Fin n₀)) (π₁ : Equiv.Perm (Fin n₁))
      (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool),
      θ (X₀ ∘ π₀) (δ₀ ∘ π₀) (X₁ ∘ π₁) (δ₁ ∘ π₁) = θ X₀ δ₀ X₁ δ₁)
    (Z : Fin (n₀ + n₁) → ℝ × Bool) (σ : Equiv.Perm (Fin (n₀ + n₁))) :
    let S : Finset (Fin (n₀ + n₁)) := (initialSubset n₀ n₁).image σ
    ∀ (hS : S.card = n₀),
      pooledStat θ (fun k ↦ Z (σ k)) =
        θ (subsetGroup0 S hS (fun k ↦ (Z k).1)) (subsetGroup0 S hS (fun k ↦ (Z k).2))
          (subsetGroup1 S hS (fun k ↦ (Z k).1)) (subsetGroup1 S hS (fun k ↦ (Z k).2)) := by
  intro S hS
  let f₀ : Fin n₀ → Fin (n₀ + n₁) := fun i ↦ σ (Fin.castAdd n₁ i)
  let f₁ : Fin n₁ → Fin (n₀ + n₁) := fun j ↦ σ (Fin.natAdd n₀ j)
  have hf₀_mem : ∀ i, f₀ i ∈ S := fun i ↦
    Finset.mem_image.mpr ⟨Fin.castAdd n₁ i, (mem_initialSubset_iff _).mpr i.2, rfl⟩
  have hf₁_mem : ∀ j, f₁ j ∈ Sᶜ := fun j ↦ by
    rw [Finset.mem_compl, Finset.mem_image]
    rintro ⟨k, hk, hkeq⟩
    have h1 : k = Fin.natAdd n₀ j := σ.injective hkeq
    rw [h1, mem_initialSubset_iff] at hk
    simp at hk
  let e₀' : Fin n₀ ≃ S := Equiv.ofBijective (fun i ↦ ⟨f₀ i, hf₀_mem i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h ↦ Fin.castAdd_injective n₀ n₁ (σ.injective (Subtype.mk.inj h)),
       by simp [hS]⟩)
  let e₁' : Fin n₁ ≃ (Sᶜ : Finset (Fin (n₀ + n₁))) := Equiv.ofBijective (fun j ↦ ⟨f₁ j, hf₁_mem j⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h ↦ natAdd_inj (σ.injective (Subtype.mk.inj h)),
       by simp [Fintype.card_fin, hS]⟩)
  let o₀ : Fin n₀ ≃ S :=
    Equiv.ofBijective (fun i ↦ ⟨S.orderEmbOfFin hS i, Finset.orderEmbOfFin_mem S hS i⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun a b h ↦ (S.orderEmbOfFin hS).injective (Subtype.mk.inj h), by simp [hS]⟩)
  let o₁ : Fin n₁ ≃ (Sᶜ : Finset (Fin (n₀ + n₁))) :=
    Equiv.ofBijective (fun j ↦ ⟨Sᶜ.orderEmbOfFin
      (by rw [Finset.card_compl, Fintype.card_fin, hS]; omega) j,
      Finset.orderEmbOfFin_mem Sᶜ _ j⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun a b h ↦ (Sᶜ.orderEmbOfFin _).injective (Subtype.mk.inj h),
         by simp [Fintype.card_fin, hS]⟩)
  let π₀ : Equiv.Perm (Fin n₀) := e₀'.trans o₀.symm
  let π₁ : Equiv.Perm (Fin n₁) := e₁'.trans o₁.symm
  have hπ₀ : ∀ i, S.orderEmbOfFin hS (π₀ i) = f₀ i := fun i ↦ by
    have h0 : o₀ (π₀ i) = e₀' i := by simp only [π₀, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact congrArg Subtype.val h0
  have hπ₁ : ∀ j, Sᶜ.orderEmbOfFin
      (by rw [Finset.card_compl, Fintype.card_fin, hS]; omega) (π₁ j) = f₁ j := fun j ↦ by
    have h1 : o₁ (π₁ j) = e₁' j := by simp only [π₁, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact congrArg Subtype.val h1
  have h1 := hθ_perm π₀ π₁ (subsetGroup0 S hS (fun k ↦ (Z k).1))
    (subsetGroup0 S hS (fun k ↦ (Z k).2)) (subsetGroup1 S hS (fun k ↦ (Z k).1))
    (subsetGroup1 S hS (fun k ↦ (Z k).2))
  rw [← h1]
  have hX0 : ((subsetGroup0 S hS (fun k ↦ (Z k).1)) ∘ π₀) = fun i ↦ (Z (σ (Fin.castAdd n₁ i))).1 :=
    funext fun i ↦ by simp [subsetGroup0, hπ₀, f₀]
  have hδ0 : ((subsetGroup0 S hS (fun k ↦ (Z k).2)) ∘ π₀) = fun i ↦ (Z (σ (Fin.castAdd n₁ i))).2 :=
    funext fun i ↦ by simp [subsetGroup0, hπ₀, f₀]
  have hX1 : ((subsetGroup1 S hS (fun k ↦ (Z k).1)) ∘ π₁) = fun j ↦ (Z (σ (Fin.natAdd n₀ j))).1 :=
    funext fun j ↦ by simp [subsetGroup1, hπ₁, f₁]
  have hδ1 : ((subsetGroup1 S hS (fun k ↦ (Z k).2)) ∘ π₁) = fun j ↦ (Z (σ (Fin.natAdd n₀ j))).2 :=
    funext fun j ↦ by simp [subsetGroup1, hπ₁, f₁]
  rw [hX0, hδ0, hX1, hδ1]; rfl

private lemma sum_perm_eq_choose_mul_sum_subset {n₀ n₁ : ℕ}
    (F : (S : Finset (Fin (n₀ + n₁))) → S.card = n₀ → ℝ) :
    (∑ σ : Equiv.Perm (Fin (n₀ + n₁)),
        F ((initialSubset n₀ n₁).image σ)
          (by rw [Finset.card_image_of_injective _ σ.injective, card_initialSubset])) =
      ((Nat.factorial n₀ * Nat.factorial n₁ : ℕ) : ℝ) *
        ∑ S ∈ ((Finset.univ : Finset (Fin (n₀ + n₁))).powersetCard n₀).attach,
          F S.1 (Finset.mem_powersetCard.mp S.2).2 := by
  classical
  have hmaps : ∀ σ : Equiv.Perm (Fin (n₀ + n₁)),
      (initialSubset n₀ n₁).image σ ∈ (Finset.univ : Finset (Fin (n₀ + n₁))).powersetCard n₀ :=
    fun σ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_image_of_injective _ σ.injective, card_initialSubset]⟩
  have hfib_sum : (∑ σ : Equiv.Perm (Fin (n₀ + n₁)),
        F ((initialSubset n₀ n₁).image σ)
          (by rw [Finset.card_image_of_injective _ σ.injective, card_initialSubset])) =
      ∑ S ∈ (Finset.univ : Finset (Fin (n₀ + n₁))).powersetCard n₀,
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n₀ + n₁)) ↦
          (initialSubset n₀ n₁).image σ = S),
          F ((initialSubset n₀ n₁).image σ)
            (by rw [Finset.card_image_of_injective _ σ.injective, card_initialSubset]) :=
    (Finset.sum_fiberwise_of_maps_to (fun σ _ ↦ hmaps σ) _).symm
  have hfib_card : ∀ S : Finset (Fin (n₀ + n₁)), S.card = n₀ →
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (n₀ + n₁)) ↦
          (initialSubset n₀ n₁).image σ = S).card =
        Nat.factorial n₀ * Nat.factorial n₁ := by
    intro S hS
    have hcomp_card : Sᶜ.card = n₁ := by
      rw [Finset.card_compl, Fintype.card_fin, hS]; omega
    let eS_fun : Fin n₀ ⊕ Fin n₁ → Fin (n₀ + n₁) :=
      Sum.elim (S.orderEmbOfFin hS) (Sᶜ.orderEmbOfFin hcomp_card)
    have heS_inj : Function.Injective eS_fun := by
      rintro (a | a) (b | b) h
      · exact congrArg Sum.inl ((S.orderEmbOfFin hS).injective h)
      · exfalso
        have ha := Finset.orderEmbOfFin_mem S hS a
        have hb := Finset.orderEmbOfFin_mem Sᶜ hcomp_card b
        change (S.orderEmbOfFin hS) a = (Sᶜ.orderEmbOfFin hcomp_card) b at h
        rw [h] at ha; exact (Finset.mem_compl.mp hb) ha
      · exfalso
        have ha := Finset.orderEmbOfFin_mem Sᶜ hcomp_card a
        have hb := Finset.orderEmbOfFin_mem S hS b
        change (Sᶜ.orderEmbOfFin hcomp_card) a = (S.orderEmbOfFin hS) b at h
        rw [← h] at hb; exact (Finset.mem_compl.mp ha) hb
      · exact congrArg Sum.inr ((Sᶜ.orderEmbOfFin hcomp_card).injective h)
    let eS : Fin n₀ ⊕ Fin n₁ ≃ Fin (n₀ + n₁) :=
      Equiv.ofBijective eS_fun
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨heS_inj, by simp [Fintype.card_sum]⟩)
    let g₀ : Equiv.Perm (Fin (n₀ + n₁)) := finSumFinEquiv.symm.trans eS
    have hg₀_mem : ∀ i : Fin n₀, g₀ (Fin.castAdd n₁ i) ∈ S := fun i ↦ by
      change eS (finSumFinEquiv.symm (Fin.castAdd n₁ i)) ∈ S
      rw [finSumFinEquiv_symm_apply_castAdd]
      exact Finset.orderEmbOfFin_mem S hS i
    have hg₀_img : (initialSubset n₀ n₁).image g₀ = S := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
        rw [mem_initialSubset_iff] at hk
        exact hg₀_mem ⟨k.1, hk⟩
      · rw [Finset.card_image_of_injective _ g₀.injective, card_initialSubset, hS]
    let pack : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁) → Equiv.Perm (Fin (n₀ + n₁)) :=
      fun ⟨π₀, π₁⟩ ↦
        (finSumFinEquiv.symm.trans ((Equiv.sumCongr π₀ π₁).trans finSumFinEquiv)).trans g₀
    have hpack_inj : Function.Injective pack := by
      rintro ⟨π₀, π₁⟩ ⟨π₀', π₁'⟩ heq
      have h1 : finSumFinEquiv.symm.trans ((Equiv.sumCongr π₀ π₁).trans finSumFinEquiv) =
          finSumFinEquiv.symm.trans ((Equiv.sumCongr π₀' π₁').trans finSumFinEquiv) := by
        ext x
        have hx := congrArg (fun p : Equiv.Perm (Fin (n₀ + n₁)) ↦ g₀.symm (p x)) heq
        exact congrArg Fin.val (by simpa [pack] using hx)
      have h2 : Equiv.sumCongr π₀ π₁ = Equiv.sumCongr π₀' π₁' := by
        ext x
        · have hx := congrArg (fun p : Equiv.Perm (Fin (n₀ + n₁)) ↦
            finSumFinEquiv.symm (p (finSumFinEquiv x))) h1
          simpa using hx
      ext i
      · have hi := congrArg (fun p : Equiv.Perm (Fin n₀ ⊕ Fin n₁) ↦ p (Sum.inl i)) h2
        exact congrArg Fin.val (by simpa using hi)
      · have hj := congrArg (fun p : Equiv.Perm (Fin n₀ ⊕ Fin n₁) ↦ p (Sum.inr i)) h2
        exact congrArg Fin.val (by simpa using hj)
    have hpack_mem : ∀ p, pack p ∈ Finset.univ.filter fun σ : Equiv.Perm (Fin (n₀ + n₁)) ↦
        (initialSubset n₀ n₁).image σ = S := fun ⟨π₀, π₁⟩ ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
        rw [mem_initialSubset_iff] at hk
        let i : Fin n₀ := ⟨k.1, hk⟩
        have hkeq : k = finSumFinEquiv (Sum.inl i) := by ext; rfl
        rw [hkeq]
        have heq_apply : pack (π₀, π₁) (finSumFinEquiv (Sum.inl i)) =
            g₀ (Fin.castAdd n₁ (π₀ i)) := by
          simp [pack, finSumFinEquiv_apply_left]
        rw [heq_apply]
        exact hg₀_mem (π₀ i)
      · rw [Finset.card_image_of_injective _ (pack (π₀, π₁)).injective, card_initialSubset, hS]
    have hpack_surj : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n₀ + n₁)) ↦
        (initialSubset n₀ n₁).image σ = S), ∃ p, pack p = σ := by
      intro σ hσ
      have hσ_img := (Finset.mem_filter.mp hσ).2
      let ψ : Equiv.Perm (Fin (n₀ + n₁)) := σ.trans g₀.symm
      have hψ_init : ∀ k ∈ initialSubset n₀ n₁, ψ k ∈ initialSubset n₀ n₁ := fun k hk ↦ by
        have h1 : σ k ∈ S := hσ_img ▸ Finset.mem_image_of_mem σ hk
        rw [← hg₀_img, Finset.mem_image] at h1
        rcases h1 with ⟨k', hk', hk'eq⟩
        have heq : ψ k = k' := by
          change g₀.symm (σ k) = k'
          rw [← hk'eq, Equiv.symm_apply_apply]
        rwa [heq]
      have hψ_compl : ∀ k ∈ (initialSubset n₀ n₁)ᶜ, ψ k ∈ (initialSubset n₀ n₁)ᶜ := fun k hk ↦ by
        rw [Finset.mem_compl] at hk ⊢
        intro hmem
        have h1 : g₀ (ψ k) ∈ S := hg₀_img ▸ Finset.mem_image_of_mem g₀ hmem
        have h2 : σ k ∈ S := by simpa [ψ] using h1
        rw [← hσ_img, Finset.mem_image] at h2
        rcases h2 with ⟨k', hk', hk'eq⟩
        exact hk ((σ.injective hk'eq) ▸ hk')
      let f₀ : Fin n₀ → Fin n₀ := fun i ↦
        ⟨(ψ (Fin.castAdd n₁ i)).1, (mem_initialSubset_iff _).mp
          (hψ_init _ ((mem_initialSubset_iff _).mpr i.2))⟩
      let f₁ : Fin n₁ → Fin n₁ := fun j ↦
        ⟨(ψ (Fin.natAdd n₀ j)).1 - n₀, by
          have hc := hψ_compl (Fin.natAdd n₀ j) (by simp [mem_initialSubset_iff])
          have hmem := Finset.mem_compl.mp hc
          rw [mem_initialSubset_iff] at hmem; omega⟩
      have hf₀_inj : Function.Injective f₀ := fun a b hab ↦ by
        have hval : (ψ (Fin.castAdd n₁ a)).1 = (ψ (Fin.castAdd n₁ b)).1 := by
          simpa [f₀] using congrArg Fin.val hab
        exact Fin.castAdd_injective n₀ n₁ (ψ.injective (Fin.ext hval))
      have hf₁_inj : Function.Injective f₁ := fun a b hab ↦ by
        have ha_ge : n₀ ≤ (ψ (Fin.natAdd n₀ a)).1 := by
          have hc := hψ_compl (Fin.natAdd n₀ a) (by simp [mem_initialSubset_iff])
          have hmem := Finset.mem_compl.mp hc
          rw [mem_initialSubset_iff] at hmem; exact not_lt.mp hmem
        have hb_ge : n₀ ≤ (ψ (Fin.natAdd n₀ b)).1 := by
          have hc := hψ_compl (Fin.natAdd n₀ b) (by simp [mem_initialSubset_iff])
          have hmem := Finset.mem_compl.mp hc
          rw [mem_initialSubset_iff] at hmem; exact not_lt.mp hmem
        have hval : (ψ (Fin.natAdd n₀ a)).1 - n₀ = (ψ (Fin.natAdd n₀ b)).1 - n₀ := by
          simpa [f₁] using congrArg Fin.val hab
        exact natAdd_inj (ψ.injective (Fin.ext (by omega)))
      let π₀ : Equiv.Perm (Fin n₀) :=
        Equiv.ofBijective f₀ (Finite.injective_iff_bijective.mp hf₀_inj)
      let π₁ : Equiv.Perm (Fin n₁) :=
        Equiv.ofBijective f₁ (Finite.injective_iff_bijective.mp hf₁_inj)
      refine ⟨(π₀, π₁), ?_⟩
      ext k
      have hpack_eval : pack (π₀, π₁) k =
          g₀ (finSumFinEquiv ((Equiv.sumCongr π₀ π₁) (finSumFinEquiv.symm k))) := rfl
      rw [hpack_eval]
      rcases lt_or_ge k.1 n₀ with hk | hk
      · let i : Fin n₀ := ⟨k.1, hk⟩
        have hkeq : k = finSumFinEquiv (Sum.inl i) := by ext; rfl
        rw [hkeq, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl,
          finSumFinEquiv_apply_left]
        have hcast : Fin.castAdd n₁ (π₀ i) = ψ (Fin.castAdd n₁ i) := by
          ext; simp [π₀, f₀]
        rw [hcast]
        simp [ψ]
      · let j : Fin n₁ := ⟨k.1 - n₀, by omega⟩
        have hkeq : k = finSumFinEquiv (Sum.inr j) := by ext; simp [j]; omega
        rw [hkeq, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr,
          finSumFinEquiv_apply_right]
        have hnat : Fin.natAdd n₀ (π₁ j) = ψ (Fin.natAdd n₀ j) := by
          have hj_ge : n₀ ≤ (ψ (Fin.natAdd n₀ j)).1 := by
            have hc := hψ_compl (Fin.natAdd n₀ j) (by simp [mem_initialSubset_iff])
            have hmem := Finset.mem_compl.mp hc
            rw [mem_initialSubset_iff] at hmem; exact not_lt.mp hmem
          ext; simp [π₁, f₁]; omega
        rw [hnat]
        simp [ψ]
    have hcard_prod : Nat.factorial n₀ * Nat.factorial n₁ =
        (Finset.univ : Finset (Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁))).card := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
        Fintype.card_fin, Fintype.card_fin]
    rw [hcard_prod]
    symm
    exact Finset.card_bij (fun p _ ↦ pack p) (fun p _ ↦ hpack_mem p)
      (fun _ _ _ _ h ↦ hpack_inj h) (fun σ hσ ↦ by
        obtain ⟨p, hp⟩ := hpack_surj σ hσ; exact ⟨p, Finset.mem_univ _, hp⟩)
  rw [hfib_sum, ← Finset.sum_attach ((Finset.univ : Finset (Fin (n₀ + n₁))).powersetCard n₀)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hS : S.1.card = n₀ := (Finset.mem_powersetCard.mp S.2).2
  have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n₀ + n₁)) ↦
      (initialSubset n₀ n₁).image σ = S.1),
      F ((initialSubset n₀ n₁).image σ)
        (by rw [Finset.card_image_of_injective _ σ.injective, card_initialSubset]) = F S.1 hS := by
    intro σ hσ
    have heq : (initialSubset n₀ n₁).image σ = S.1 := (Finset.mem_filter.mp hσ).2
    have hproof : ∀ T (hT : T.card = n₀), T = S.1 → F T hT = F S.1 hS := by
      rintro _ _ rfl; rfl
    exact hproof _ _ heq
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfib_card S.1 hS]

/-- Exact equality between the $\binom{n_0 + n_1}{n_0}$ subset-combination permutation $p$-value
`twoSamplePermPValue θ X₀ δ₀ X₁ δ₁` and the full $(n_0 + n_1)!$-orbit group randomization
$p$-value `ProbabilityTheory.randomizationPValue` on the pooled vector whenever `θ` is invariant
under within-group permutations. -/
theorem twoSamplePermPValue_eq_randomizationPValue {n₀ n₁ : ℕ}
    {θ : (Fin n₀ → ℝ) → (Fin n₀ → Bool) → (Fin n₁ → ℝ) → (Fin n₁ → Bool) → ℝ}
    (hθ_perm : ∀ (π₀ : Equiv.Perm (Fin n₀)) (π₁ : Equiv.Perm (Fin n₁))
      (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool),
      θ (X₀ ∘ π₀) (δ₀ ∘ π₀) (X₁ ∘ π₁) (δ₁ ∘ π₁) = θ X₀ δ₀ X₁ δ₁)
    (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool) :
    twoSamplePermPValue θ X₀ δ₀ X₁ δ₁ =
      ProbabilityTheory.randomizationPValue (DomMulAct (Equiv.Perm (Fin (n₀ + n₁))))
        (pooledStat θ) (Fin.append (fun i ↦ (X₀ i, δ₀ i)) (fun j ↦ (X₁ j, δ₁ j))) := by
  classical
  let Z : Fin (n₀ + n₁) → ℝ × Bool := Fin.append (fun i ↦ (X₀ i, δ₀ i)) (fun j ↦ (X₁ j, δ₁ j))
  have hZ_stat : pooledStat θ Z = θ X₀ δ₀ X₁ δ₁ := by
    simp [pooledStat, Z, Fin.append_left, Fin.append_right]
  have hZ1 : (fun k ↦ (Z k).1) = poolSamples X₀ X₁ := by
    ext k; rcases lt_or_ge k.1 n₀ with hk | hk
    · let i : Fin n₀ := ⟨k.1, hk⟩
      have hkeq : k = Fin.castAdd n₁ i := by ext; rfl
      rw [hkeq]; simp [Z, poolSamples, Fin.append_left]
    · let j : Fin n₁ := ⟨k.1 - n₀, by omega⟩
      have hkeq : k = Fin.natAdd n₀ j := by ext; simp [j]; omega
      rw [hkeq]; simp [Z, poolSamples, Fin.append_right]
  have hZ2 : (fun k ↦ (Z k).2) = poolSamples δ₀ δ₁ := by
    ext k; rcases lt_or_ge k.1 n₀ with hk | hk
    · let i : Fin n₀ := ⟨k.1, hk⟩
      have hkeq : k = Fin.castAdd n₁ i := by ext; rfl
      rw [hkeq]; simp [Z, poolSamples, Fin.append_left]
    · let j : Fin n₁ := ⟨k.1 - n₀, by omega⟩
      have hkeq : k = Fin.natAdd n₀ j := by ext; simp [j]; omega
      rw [hkeq]; simp [Z, poolSamples, Fin.append_right]
  let F : (S : Finset (Fin (n₀ + n₁))) → S.card = n₀ → ℝ := fun S hS ↦
    if θ X₀ δ₀ X₁ δ₁ ≤
        θ (subsetGroup0 S hS (poolSamples X₀ X₁)) (subsetGroup0 S hS (poolSamples δ₀ δ₁))
          (subsetGroup1 S hS (poolSamples X₀ X₁)) (subsetGroup1 S hS (poolSamples δ₀ δ₁))
    then 1 else 0
  have hsum_perm :
      ((ProbabilityTheory.orbitGeCount (DomMulAct (Equiv.Perm (Fin (n₀ + n₁))))
          (pooledStat θ) Z : ℕ) : ℝ) =
        ∑ σ : Equiv.Perm (Fin (n₀ + n₁)),
          F ((initialSubset n₀ n₁).image σ)
            (by rw [Finset.card_image_of_injective _ σ.injective, card_initialSubset]) := by
    rw [ProbabilityTheory.orbitGeCount_def, Finset.card_filter, Nat.cast_sum]
    have hcomp :
        (∑ x : DomMulAct (Equiv.Perm (Fin (n₀ + n₁))),
          ((if pooledStat θ Z ≤ pooledStat θ (x • Z) then 1 else 0 : ℕ) : ℝ)) =
        ∑ σ : Equiv.Perm (Fin (n₀ + n₁)),
          ((if pooledStat θ Z ≤ pooledStat θ (DomMulAct.mk σ • Z) then 1 else 0 : ℕ) : ℝ) :=
      Fintype.sum_equiv (DomMulAct.mk.symm) _ _ fun _ ↦ rfl
    rw [hcomp]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hact : (DomMulAct.mk σ • Z) = fun k ↦ Z (σ k) := rfl
    have hcard_S : ((initialSubset n₀ n₁).image σ).card = n₀ := by
      rw [Finset.card_image_of_injective _ σ.injective, card_initialSubset]
    rw [hact, hZ_stat, pooledStat_subset_perm hθ_perm Z σ hcard_S, hZ1, hZ2]
    dsimp [F]; split_ifs <;> simp
  have hsum_sub :
      ((((Finset.univ : Finset (Fin (n₀ + n₁))).powersetCard n₀).filter fun S ↦
        if hS : S.card = n₀ then
          θ X₀ δ₀ X₁ δ₁ ≤
            θ (subsetGroup0 S hS (poolSamples X₀ X₁)) (subsetGroup0 S hS (poolSamples δ₀ δ₁))
              (subsetGroup1 S hS (poolSamples X₀ X₁)) (subsetGroup1 S hS (poolSamples δ₀ δ₁))
        else False).card : ℝ) =
        (∑ S ∈ ((Finset.univ : Finset (Fin (n₀ + n₁))).powersetCard n₀).attach,
          F S.1 (Finset.mem_powersetCard.mp S.2).2) := by
    rw [Finset.card_filter, Nat.cast_sum,
      ← Finset.sum_attach ((Finset.univ : Finset (Fin (n₀ + n₁))).powersetCard n₀)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hS : S.1.card = n₀ := (Finset.mem_powersetCard.mp S.2).2
    have hd : (if hS' : S.1.card = n₀ then
          θ X₀ δ₀ X₁ δ₁ ≤
            θ (subsetGroup0 S.1 hS' (poolSamples X₀ X₁))
              (subsetGroup0 S.1 hS' (poolSamples δ₀ δ₁))
              (subsetGroup1 S.1 hS' (poolSamples X₀ X₁))
              (subsetGroup1 S.1 hS' (poolSamples δ₀ δ₁))
        else False) =
        (θ X₀ δ₀ X₁ δ₁ ≤
          θ (subsetGroup0 S.1 hS (poolSamples X₀ X₁)) (subsetGroup0 S.1 hS (poolSamples δ₀ δ₁))
            (subsetGroup1 S.1 hS (poolSamples X₀ X₁))
            (subsetGroup1 S.1 hS (poolSamples δ₀ δ₁))) := dite_eq_left hS
    have hite : (if
          if hS' : S.1.card = n₀ then
            θ X₀ δ₀ X₁ δ₁ ≤
              θ (subsetGroup0 S.1 hS' (poolSamples X₀ X₁))
                (subsetGroup0 S.1 hS' (poolSamples δ₀ δ₁))
                (subsetGroup1 S.1 hS' (poolSamples X₀ X₁))
                (subsetGroup1 S.1 hS' (poolSamples δ₀ δ₁))
          else False
        then 1 else 0 : ℝ) =
        (if θ X₀ δ₀ X₁ δ₁ ≤
            θ (subsetGroup0 S.1 hS (poolSamples X₀ X₁)) (subsetGroup0 S.1 hS (poolSamples δ₀ δ₁))
              (subsetGroup1 S.1 hS (poolSamples X₀ X₁))
              (subsetGroup1 S.1 hS (poolSamples δ₀ δ₁))
        then 1 else 0) := by
      split_ifs with h1 <;> simp_all
    simpa [F] using hite
  rw [ProbabilityTheory.randomizationPValue_def, hsum_perm,
    sum_perm_eq_choose_mul_sum_subset F, twoSamplePermPValue_def, hsum_sub]
  have hcardG : Fintype.card (DomMulAct (Equiv.Perm (Fin (n₀ + n₁)))) =
      Nat.factorial (n₀ + n₁) := by
    rw [Fintype.card_congr DomMulAct.mk.symm, Fintype.card_perm, Fintype.card_fin]
  have hfact_eq : (Nat.factorial (n₀ + n₁) : ℝ) =
      ((Nat.factorial n₀ * Nat.factorial n₁ : ℕ) : ℝ) * (Nat.choose (n₀ + n₁) n₀ : ℝ) := by
    have h := Nat.add_choose_mul_factorial_mul_factorial n₀ n₁
    rw [Nat.add_comm n₀ n₁, Nat.choose_symm_add] at h
    rw [Nat.add_comm n₁ n₀] at h
    exact_mod_cast (by linarith : Nat.factorial (n₀ + n₁) =
      (Nat.factorial n₀ * Nat.factorial n₁) * Nat.choose (n₀ + n₁) n₀)
  have hf_ne : ((Nat.factorial n₀ * Nat.factorial n₁ : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero n₀) (Nat.factorial_ne_zero n₁))
  have hc_ne : (Nat.choose (n₀ + n₁) n₀ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right n₀ n₁)).ne'
  rw [hcardG, hfact_eq]
  field_simp [hf_ne, hc_ne]

private lemma measurable_pooledStat {n₀ n₁ : ℕ}
    {θ : (Fin n₀ → ℝ) → (Fin n₀ → Bool) → (Fin n₁ → ℝ) → (Fin n₁ → Bool) → ℝ}
    (hθ_meas :
      Measurable fun p : (Fin n₀ → ℝ) × (Fin n₀ → Bool) × (Fin n₁ → ℝ) × (Fin n₁ → Bool) ↦
        θ p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Measurable (pooledStat θ) := by
  have hm1 : Measurable fun Z : Fin (n₀ + n₁) → ℝ × Bool ↦
      fun i : Fin n₀ ↦ (Z (Fin.castAdd n₁ i)).1 :=
    measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply _)
  have hm2 : Measurable fun Z : Fin (n₀ + n₁) → ℝ × Bool ↦
      fun i : Fin n₀ ↦ (Z (Fin.castAdd n₁ i)).2 :=
    measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply _)
  have hm3 : Measurable fun Z : Fin (n₀ + n₁) → ℝ × Bool ↦
      fun j : Fin n₁ ↦ (Z (Fin.natAdd n₀ j)).1 :=
    measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply _)
  have hm4 : Measurable fun Z : Fin (n₀ + n₁) → ℝ × Bool ↦
      fun j : Fin n₁ ↦ (Z (Fin.natAdd n₀ j)).2 :=
    measurable_pi_iff.mpr fun j ↦ measurable_snd.comp (measurable_pi_apply _)
  exact hθ_meas.comp (hm1.prodMk (hm2.prodMk (hm3.prodMk hm4)))

private lemma measurable_kmWeight_uncurry {n : ℕ} :
    Measurable fun p : (Fin n → ℝ) × (Fin n → Bool) ↦ kmWeight p.1 p.2 :=
  measurable_pi_iff.mpr fun i ↦ measurable_kmWeight_pair i

private lemma measurable_censoredEnergyUStat_uncurry {n₀ n₁ : ℕ} (α : ℝ) :
    Measurable fun p : (Fin n₀ → ℝ) × (Fin n₀ → Bool) × (Fin n₁ → ℝ) × (Fin n₁ → Bool) ↦
      censoredEnergyUStat α p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hmX₀ :
      Measurable fun p : (Fin n₀ → ℝ) × (Fin n₀ → Bool) × (Fin n₁ → ℝ) × (Fin n₁ → Bool) ↦ p.1 :=
    measurable_fst
  have hmδ₀ :
      Measurable fun p : (Fin n₀ → ℝ) × (Fin n₀ → Bool) × (Fin n₁ → ℝ) × (Fin n₁ → Bool) ↦
        p.2.1 := measurable_fst.comp measurable_snd
  have hmX₁ :
      Measurable fun p : (Fin n₀ → ℝ) × (Fin n₀ → Bool) × (Fin n₁ → ℝ) × (Fin n₁ → Bool) ↦
        p.2.2.1 := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hmδ₁ :
      Measurable fun p : (Fin n₀ → ℝ) × (Fin n₀ → Bool) × (Fin n₁ → ℝ) × (Fin n₁ → Bool) ↦
        p.2.2.2 := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hmW₀ :
      Measurable fun p : (Fin n₀ → ℝ) × (Fin n₀ → Bool) × (Fin n₁ → ℝ) × (Fin n₁ → Bool) ↦
        kmWeight p.1 p.2.1 := measurable_kmWeight_uncurry.comp (hmX₀.prodMk hmδ₀)
  have hmW₁ :
      Measurable fun p : (Fin n₀ → ℝ) × (Fin n₀ → Bool) × (Fin n₁ → ℝ) × (Fin n₁ → Bool) ↦
        kmWeight p.2.2.1 p.2.2.2 := measurable_kmWeight_uncurry.comp (hmX₁.prodMk hmδ₁)
  simp_rw [censoredEnergyUStat_def]
  have hmcross_num :
      Measurable fun p : (Fin n₀ → ℝ) × (Fin n₀ → Bool) × (Fin n₁ → ℝ) × (Fin n₁ → Bool) ↦
        ∑ i : Fin n₀, ∑ j : Fin n₁,
          kmWeight p.1 p.2.1 i * kmWeight p.2.2.1 p.2.2.2 j * |p.1 i - p.2.2.1 j| ^ α :=
    Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      (((measurable_pi_apply i).comp hmW₀).mul ((measurable_pi_apply j).comp hmW₁)).mul
        ((continuous_abs.measurable.comp
          (((measurable_pi_apply i).comp hmX₀).sub ((measurable_pi_apply j).comp hmX₁))).pow_const
            α)
  have hmcross_den :
      Measurable fun p : (Fin n₀ → ℝ) × (Fin n₀ → Bool) × (Fin n₁ → ℝ) × (Fin n₁ → Bool) ↦
        ∑ i : Fin n₀, ∑ j : Fin n₁, kmWeight p.1 p.2.1 i * kmWeight p.2.2.1 p.2.2.2 j :=
    Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_pi_apply i).comp hmW₀).mul ((measurable_pi_apply j).comp hmW₁)
  have hm0_num :
      Measurable fun p : (Fin n₀ → ℝ) × (Fin n₀ → Bool) × (Fin n₁ → ℝ) × (Fin n₁ → Bool) ↦
        ∑ i : Fin n₀, ∑ j ∈ Finset.univ.erase i,
          kmWeight p.1 p.2.1 i * kmWeight p.1 p.2.1 j * |p.1 i - p.1 j| ^ α :=
    Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      (((measurable_pi_apply i).comp hmW₀).mul ((measurable_pi_apply j).comp hmW₀)).mul
        ((continuous_abs.measurable.comp
          (((measurable_pi_apply i).comp hmX₀).sub ((measurable_pi_apply j).comp hmX₀))).pow_const
            α)
  have hm0_den :
      Measurable fun p : (Fin n₀ → ℝ) × (Fin n₀ → Bool) × (Fin n₁ → ℝ) × (Fin n₁ → Bool) ↦
        ∑ i : Fin n₀, ∑ j ∈ Finset.univ.erase i, kmWeight p.1 p.2.1 i * kmWeight p.1 p.2.1 j :=
    Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      ((measurable_pi_apply i).comp hmW₀).mul ((measurable_pi_apply j).comp hmW₀)
  have hm1_num :
      Measurable fun p : (Fin n₀ → ℝ) × (Fin n₀ → Bool) × (Fin n₁ → ℝ) × (Fin n₁ → Bool) ↦
        ∑ i : Fin n₁, ∑ j ∈ Finset.univ.erase i,
          kmWeight p.2.2.1 p.2.2.2 i * kmWeight p.2.2.1 p.2.2.2 j * |p.2.2.1 i - p.2.2.1 j| ^ α :=
    Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      (((measurable_pi_apply i).comp hmW₁).mul ((measurable_pi_apply j).comp hmW₁)).mul
        ((continuous_abs.measurable.comp
          (((measurable_pi_apply i).comp hmX₁).sub ((measurable_pi_apply j).comp hmX₁))).pow_const
            α)
  have hm1_den :
      Measurable fun p : (Fin n₀ → ℝ) × (Fin n₀ → Bool) × (Fin n₁ → ℝ) × (Fin n₁ → Bool) ↦
        ∑ i : Fin n₁, ∑ j ∈ Finset.univ.erase i,
          kmWeight p.2.2.1 p.2.2.2 i * kmWeight p.2.2.1 p.2.2.2 j :=
    Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      ((measurable_pi_apply i).comp hmW₁).mul ((measurable_pi_apply j).comp hmW₁)
  exact ((measurable_const.mul (hmcross_num.div hmcross_den)).sub (hm0_num.div hm0_den)).sub
    (hm1_num.div hm1_den)

private lemma measurable_censoredMmdUStat_uncurry {n₀ n₁ : ℕ} {K : ℝ → ℝ → ℝ}
    (hK : Measurable (Function.uncurry K)) :
    Measurable fun p : (Fin n₀ → ℝ) × (Fin n₀ → Bool) × (Fin n₁ → ℝ) × (Fin n₁ → Bool) ↦
      censoredMmdUStat K p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hmX₀ :
      Measurable fun p : (Fin n₀ → ℝ) × (Fin n₀ → Bool) × (Fin n₁ → ℝ) × (Fin n₁ → Bool) ↦ p.1 :=
    measurable_fst
  have hmδ₀ :
      Measurable fun p : (Fin n₀ → ℝ) × (Fin n₀ → Bool) × (Fin n₁ → ℝ) × (Fin n₁ → Bool) ↦
        p.2.1 := measurable_fst.comp measurable_snd
  have hmX₁ :
      Measurable fun p : (Fin n₀ → ℝ) × (Fin n₀ → Bool) × (Fin n₁ → ℝ) × (Fin n₁ → Bool) ↦
        p.2.2.1 := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hmδ₁ :
      Measurable fun p : (Fin n₀ → ℝ) × (Fin n₀ → Bool) × (Fin n₁ → ℝ) × (Fin n₁ → Bool) ↦
        p.2.2.2 := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hmW₀ :
      Measurable fun p : (Fin n₀ → ℝ) × (Fin n₀ → Bool) × (Fin n₁ → ℝ) × (Fin n₁ → Bool) ↦
        kmWeight p.1 p.2.1 := measurable_kmWeight_uncurry.comp (hmX₀.prodMk hmδ₀)
  have hmW₁ :
      Measurable fun p : (Fin n₀ → ℝ) × (Fin n₀ → Bool) × (Fin n₁ → ℝ) × (Fin n₁ → Bool) ↦
        kmWeight p.2.2.1 p.2.2.2 := measurable_kmWeight_uncurry.comp (hmX₁.prodMk hmδ₁)
  simp_rw [censoredMmdUStat_def]
  have hm0_num :
      Measurable fun p : (Fin n₀ → ℝ) × (Fin n₀ → Bool) × (Fin n₁ → ℝ) × (Fin n₁ → Bool) ↦
        ∑ i : Fin n₀, ∑ j ∈ Finset.univ.erase i,
          kmWeight p.1 p.2.1 i * kmWeight p.1 p.2.1 j * K (p.1 i) (p.1 j) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      (((measurable_pi_apply i).comp hmW₀).mul ((measurable_pi_apply j).comp hmW₀)).mul
        (hK.comp (((measurable_pi_apply i).comp hmX₀).prodMk ((measurable_pi_apply j).comp hmX₀)))
  have hm0_den :
      Measurable fun p : (Fin n₀ → ℝ) × (Fin n₀ → Bool) × (Fin n₁ → ℝ) × (Fin n₁ → Bool) ↦
        ∑ i : Fin n₀, ∑ j ∈ Finset.univ.erase i, kmWeight p.1 p.2.1 i * kmWeight p.1 p.2.1 j :=
    Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      ((measurable_pi_apply i).comp hmW₀).mul ((measurable_pi_apply j).comp hmW₀)
  have hm1_num :
      Measurable fun p : (Fin n₀ → ℝ) × (Fin n₀ → Bool) × (Fin n₁ → ℝ) × (Fin n₁ → Bool) ↦
        ∑ i : Fin n₁, ∑ j ∈ Finset.univ.erase i,
          kmWeight p.2.2.1 p.2.2.2 i * kmWeight p.2.2.1 p.2.2.2 j * K (p.2.2.1 i) (p.2.2.1 j) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      (((measurable_pi_apply i).comp hmW₁).mul ((measurable_pi_apply j).comp hmW₁)).mul
        (hK.comp (((measurable_pi_apply i).comp hmX₁).prodMk ((measurable_pi_apply j).comp hmX₁)))
  have hm1_den :
      Measurable fun p : (Fin n₀ → ℝ) × (Fin n₀ → Bool) × (Fin n₁ → ℝ) × (Fin n₁ → Bool) ↦
        ∑ i : Fin n₁, ∑ j ∈ Finset.univ.erase i,
          kmWeight p.2.2.1 p.2.2.2 i * kmWeight p.2.2.1 p.2.2.2 j :=
    Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      ((measurable_pi_apply i).comp hmW₁).mul ((measurable_pi_apply j).comp hmW₁)
  have hmcross_num :
      Measurable fun p : (Fin n₀ → ℝ) × (Fin n₀ → Bool) × (Fin n₁ → ℝ) × (Fin n₁ → Bool) ↦
        ∑ i : Fin n₀, ∑ j : Fin n₁,
          kmWeight p.1 p.2.1 i * kmWeight p.2.2.1 p.2.2.2 j * K (p.1 i) (p.2.2.1 j) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      (((measurable_pi_apply i).comp hmW₀).mul ((measurable_pi_apply j).comp hmW₁)).mul
        (hK.comp (((measurable_pi_apply i).comp hmX₀).prodMk ((measurable_pi_apply j).comp hmX₁)))
  have hmcross_den :
      Measurable fun p : (Fin n₀ → ℝ) × (Fin n₀ → Bool) × (Fin n₁ → ℝ) × (Fin n₁ → Bool) ↦
        ∑ i : Fin n₀, ∑ j : Fin n₁, kmWeight p.1 p.2.1 i * kmWeight p.2.2.1 p.2.2.2 j :=
    Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_pi_apply i).comp hmW₀).mul ((measurable_pi_apply j).comp hmW₁)
  exact ((hm0_num.div hm0_den).add (hm1_num.div hm1_den)).sub
    (measurable_const.mul (hmcross_num.div hmcross_den))

private lemma map_pooled_censoredObs_eq_pi {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n₀ n₁ : ℕ} {T₀ C₀ : Fin n₀ → Ω → ℝ} {T₁ C₁ : Fin n₁ → Ω → ℝ}
    (hT₀ : ∀ i, Measurable (T₀ i)) (hC₀ : ∀ i, Measurable (C₀ i))
    (hT₁ : ∀ j, Measurable (T₁ j)) (hC₁ : ∀ j, Measurable (C₁ j))
    (hIndep : iIndepFun (Fin.append (fun i ω ↦ (T₀ i ω, C₀ i ω)) (fun j ω ↦ (T₁ j ω, C₁ j ω))) μ)
    {P Q : Measure ℝ}
    (hLaw₀ : ∀ i, HasLaw (fun ω ↦ (T₀ i ω, C₀ i ω)) (P.prod Q) μ)
    (hLaw₁ : ∀ j, HasLaw (fun ω ↦ (T₁ j ω, C₁ j ω)) (P.prod Q) μ) :
    μ.map (fun ω ↦ Fin.append
        (fun i ↦ censoredObs (T₀ i) (C₀ i) ω)
        (fun j ↦ censoredObs (T₁ j) (C₁ j) ω)) =
      Measure.pi fun _ : Fin (n₀ + n₁) ↦ (P.prod Q).map (censoredObs Prod.fst Prod.snd) := by
  let pairs : Fin (n₀ + n₁) → Ω → ℝ × ℝ :=
    Fin.append (fun i ω ↦ (T₀ i ω, C₀ i ω)) (fun j ω ↦ (T₁ j ω, C₁ j ω))
  let obs : Fin (n₀ + n₁) → Ω → ℝ × Bool :=
    fun k ω ↦ censoredObs Prod.fst Prod.snd (pairs k ω)
  have hobs_eq : (fun ω ↦ Fin.append
      (fun i ↦ censoredObs (T₀ i) (C₀ i) ω) (fun j ↦ censoredObs (T₁ j) (C₁ j) ω)) =
      fun ω k ↦ obs k ω := by
    ext ω k
    · rcases lt_or_ge k.1 n₀ with hk | hk
      · let i : Fin n₀ := ⟨k.1, hk⟩
        have hkeq : k = Fin.castAdd n₁ i := by ext; rfl
        rw [hkeq, Fin.append_left]
        simp only [obs, pairs, Fin.append_left, censoredObs_apply, censoredTime_def]
      · let j : Fin n₁ := ⟨k.1 - n₀, by omega⟩
        have hkeq : k = Fin.natAdd n₀ j := by ext; simp [j]; omega
        rw [hkeq, Fin.append_right]
        simp only [obs, pairs, Fin.append_right, censoredObs_apply, censoredTime_def]
    · rcases lt_or_ge k.1 n₀ with hk | hk
      · let i : Fin n₀ := ⟨k.1, hk⟩
        have hkeq : k = Fin.castAdd n₁ i := by ext; rfl
        rw [hkeq, Fin.append_left]
        simp only [obs, pairs, Fin.append_left, censoredObs_apply, eventIndicator_def]
      · let j : Fin n₁ := ⟨k.1 - n₀, by omega⟩
        have hkeq : k = Fin.natAdd n₀ j := by ext; simp [j]; omega
        rw [hkeq, Fin.append_right]
        simp only [obs, pairs, Fin.append_right, censoredObs_apply, eventIndicator_def]
  have hcObs_meas : Measurable (censoredObs (Prod.fst : ℝ × ℝ → ℝ) Prod.snd) :=
    measurable_censoredObs measurable_fst measurable_snd
  have hobs_indep : iIndepFun obs μ :=
    hIndep.comp (fun _ ↦ censoredObs Prod.fst Prod.snd) (fun _ ↦ hcObs_meas)
  have hobs_aem : ∀ k, AEMeasurable (obs k) μ := fun k ↦ by
    refine hcObs_meas.aemeasurable.comp_aemeasurable ?_
    rcases lt_or_ge k.1 n₀ with hk | hk
    · let i : Fin n₀ := ⟨k.1, hk⟩
      have hkeq : k = Fin.castAdd n₁ i := by ext; rfl
      rw [hkeq]; simp only [pairs, Fin.append_left]
      exact ((hT₀ i).prodMk (hC₀ i)).aemeasurable
    · let j : Fin n₁ := ⟨k.1 - n₀, by omega⟩
      have hkeq : k = Fin.natAdd n₀ j := by ext; simp [j]; omega
      rw [hkeq]; simp only [pairs, Fin.append_right]
      exact ((hT₁ j).prodMk (hC₁ j)).aemeasurable
  have hlaw_obs : ∀ k, μ.map (obs k) = (P.prod Q).map (censoredObs Prod.fst Prod.snd) := fun k ↦ by
    rcases lt_or_ge k.1 n₀ with hk | hk
    · let i : Fin n₀ := ⟨k.1, hk⟩
      have hkeq : k = Fin.castAdd n₁ i := by ext; rfl
      rw [hkeq]; simp only [obs, pairs, Fin.append_left]
      change μ.map (censoredObs Prod.fst Prod.snd ∘ fun ω ↦ (T₀ i ω, C₀ i ω)) = _
      rw [← Measure.map_map hcObs_meas ((hT₀ i).prodMk (hC₀ i)), (hLaw₀ i).map_eq]
    · let j : Fin n₁ := ⟨k.1 - n₀, by omega⟩
      have hkeq : k = Fin.natAdd n₀ j := by ext; simp [j]; omega
      rw [hkeq]; simp only [obs, pairs, Fin.append_right]
      change μ.map (censoredObs Prod.fst Prod.snd ∘ fun ω ↦ (T₁ j ω, C₁ j ω)) = _
      rw [← Measure.map_map hcObs_meas ((hT₁ j).prodMk (hC₁ j)), (hLaw₁ j).map_eq]
  rw [hobs_eq, hobs_indep.map_fun_eq_pi_map hobs_aem]
  simp_rw [hlaw_obs]

/-- **Finite-sample permutation Type-I error validity**: under the null hypothesis
$P_0 = P_1 = P$ and $Q_0 = Q_1 = Q$ with mutually independent i.i.d. observations
$(T_{ji}, C_{ji})$, for any within-group permutation-invariant Borel measurable statistic $\theta$
and any significance level $\alpha \ge 0$, the exact $\binom{n_0 + n_1}{n_0}$ subset-combination
permutation $p$-value satisfies $\mathbb{P}(\mathrm{twoSamplePermPValue} \le \alpha) \le \alpha$.
-/
theorem measureReal_twoSamplePermPValue_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n₀ n₁ : ℕ} {T₀ C₀ : Fin n₀ → Ω → ℝ} {T₁ C₁ : Fin n₁ → Ω → ℝ}
    (hT₀ : ∀ i, Measurable (T₀ i)) (hC₀ : ∀ i, Measurable (C₀ i))
    (hT₁ : ∀ j, Measurable (T₁ j)) (hC₁ : ∀ j, Measurable (C₁ j))
    (hIndep : iIndepFun (Fin.append (fun i ω ↦ (T₀ i ω, C₀ i ω)) (fun j ω ↦ (T₁ j ω, C₁ j ω))) μ)
    {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hLaw₀ : ∀ i, HasLaw (fun ω ↦ (T₀ i ω, C₀ i ω)) (P.prod Q) μ)
    (hLaw₁ : ∀ j, HasLaw (fun ω ↦ (T₁ j ω, C₁ j ω)) (P.prod Q) μ)
    {θ : (Fin n₀ → ℝ) → (Fin n₀ → Bool) → (Fin n₁ → ℝ) → (Fin n₁ → Bool) → ℝ}
    (hθ_perm : ∀ (π₀ : Equiv.Perm (Fin n₀)) (π₁ : Equiv.Perm (Fin n₁))
      (X₀ : Fin n₀ → ℝ) (δ₀ : Fin n₀ → Bool) (X₁ : Fin n₁ → ℝ) (δ₁ : Fin n₁ → Bool),
      θ (X₀ ∘ π₀) (δ₀ ∘ π₀) (X₁ ∘ π₁) (δ₁ ∘ π₁) = θ X₀ δ₀ X₁ δ₁)
    (hθ_meas :
      Measurable fun p : (Fin n₀ → ℝ) × (Fin n₀ → Bool) × (Fin n₁ → ℝ) × (Fin n₁ → Bool) ↦
        θ p.1 p.2.1 p.2.2.1 p.2.2.2)
    {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω : Ω | twoSamplePermPValue θ
        (fun i ↦ censoredTime (T₀ i) (C₀ i) ω)
        (fun i ↦ eventIndicator (T₀ i) (C₀ i) ω)
        (fun j ↦ censoredTime (T₁ j) (C₁ j) ω)
        (fun j ↦ eventIndicator (T₁ j) (C₁ j) ω) ≤ α} ≤ α := by
  let ψ : Ω → Fin (n₀ + n₁) → ℝ × Bool := fun ω ↦
    Fin.append (fun i ↦ censoredObs (T₀ i) (C₀ i) ω) (fun j ↦ censoredObs (T₁ j) (C₁ j) ω)
  have hψ_meas : Measurable ψ := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    rcases lt_or_ge k.1 n₀ with hk | hk
    · let i : Fin n₀ := ⟨k.1, hk⟩
      have hkeq : k = Fin.castAdd n₁ i := by ext; rfl
      rw [hkeq]; simp only [ψ, Fin.append_left]
      exact measurable_censoredObs (hT₀ i) (hC₀ i)
    · let j : Fin n₁ := ⟨k.1 - n₀, by omega⟩
      have hkeq : k = Fin.natAdd n₀ j := by ext; simp [j]; omega
      rw [hkeq]; simp only [ψ, Fin.append_right]
      exact measurable_censoredObs (hT₁ j) (hC₁ j)
  let ν : Measure (ℝ × Bool) := (P.prod Q).map (censoredObs Prod.fst Prod.snd)
  have hmap_eq : μ.map ψ = Measure.pi fun _ : Fin (n₀ + n₁) ↦ ν :=
    map_pooled_censoredObs_eq_pi hT₀ hC₀ hT₁ hC₁ hIndep hLaw₀ hLaw₁
  let E : Set (Fin (n₀ + n₁) → ℝ × Bool) :=
    {Z | ProbabilityTheory.randomizationPValue (DomMulAct (Equiv.Perm (Fin (n₀ + n₁))))
      (pooledStat θ) Z ≤ α}
  have hE_meas : MeasurableSet E := measurableSet_le
    (ProbabilityTheory.measurable_randomizationPValue _ (measurable_pooledStat hθ_meas))
    measurable_const
  have hpre : {ω : Ω | twoSamplePermPValue θ
      (fun i ↦ censoredTime (T₀ i) (C₀ i) ω)
      (fun i ↦ eventIndicator (T₀ i) (C₀ i) ω)
      (fun j ↦ censoredTime (T₁ j) (C₁ j) ω)
      (fun j ↦ eventIndicator (T₁ j) (C₁ j) ω) ≤ α} = ψ ⁻¹' E := by
    ext ω
    change twoSamplePermPValue θ _ _ _ _ ≤ α ↔
      ProbabilityTheory.randomizationPValue (DomMulAct (Equiv.Perm (Fin (n₀ + n₁))))
        (pooledStat θ) (ψ ω) ≤ α
    rw [twoSamplePermPValue_eq_randomizationPValue hθ_perm]
    simp only [ψ, censoredObs_apply]
  rw [hpre, ← map_measureReal_apply hψ_meas hE_meas, hmap_eq]
  exact ProbabilityTheory.measureReal_randomizationPValue_le _
    (ProbabilityTheory.isGroupInvariantLaw_domMulAct_pi ν) (measurable_pooledStat hθ_meas) hα

/-- Finite-sample Type-I error bound for `censoredEnergyUStat α` under null exchangeability. -/
theorem measureReal_twoSamplePermPValue_censoredEnergyUStat_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n₀ n₁ : ℕ} {T₀ C₀ : Fin n₀ → Ω → ℝ}
    {T₁ C₁ : Fin n₁ → Ω → ℝ} (hT₀ : ∀ i, Measurable (T₀ i)) (hC₀ : ∀ i, Measurable (C₀ i))
    (hT₁ : ∀ j, Measurable (T₁ j)) (hC₁ : ∀ j, Measurable (C₁ j))
    (hIndep : iIndepFun (Fin.append (fun i ω ↦ (T₀ i ω, C₀ i ω)) (fun j ω ↦ (T₁ j ω, C₁ j ω))) μ)
    {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hLaw₀ : ∀ i, HasLaw (fun ω ↦ (T₀ i ω, C₀ i ω)) (P.prod Q) μ)
    (hLaw₁ : ∀ j, HasLaw (fun ω ↦ (T₁ j ω, C₁ j ω)) (P.prod Q) μ)
    (α : ℝ) {level : ℝ} (hlevel : 0 ≤ level) :
    μ.real {ω : Ω | twoSamplePermPValue (censoredEnergyUStat α)
        (fun i ↦ censoredTime (T₀ i) (C₀ i) ω)
        (fun i ↦ eventIndicator (T₀ i) (C₀ i) ω)
        (fun j ↦ censoredTime (T₁ j) (C₁ j) ω)
        (fun j ↦ eventIndicator (T₁ j) (C₁ j) ω) ≤ level} ≤ level :=
  measureReal_twoSamplePermPValue_le hT₀ hC₀ hT₁ hC₁ hIndep hLaw₀ hLaw₁
    (censoredEnergyUStat_comp_perm α) (measurable_censoredEnergyUStat_uncurry α) hlevel

/-- Finite-sample Type-I error bound for `censoredMmdUStat K` under null exchangeability for any
jointly measurable kernel `K`. -/
theorem measureReal_twoSamplePermPValue_censoredMmdUStat_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n₀ n₁ : ℕ} {T₀ C₀ : Fin n₀ → Ω → ℝ}
    {T₁ C₁ : Fin n₁ → Ω → ℝ} (hT₀ : ∀ i, Measurable (T₀ i)) (hC₀ : ∀ i, Measurable (C₀ i))
    (hT₁ : ∀ j, Measurable (T₁ j)) (hC₁ : ∀ j, Measurable (C₁ j))
    (hIndep : iIndepFun (Fin.append (fun i ω ↦ (T₀ i ω, C₀ i ω)) (fun j ω ↦ (T₁ j ω, C₁ j ω))) μ)
    {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hLaw₀ : ∀ i, HasLaw (fun ω ↦ (T₀ i ω, C₀ i ω)) (P.prod Q) μ)
    (hLaw₁ : ∀ j, HasLaw (fun ω ↦ (T₁ j ω, C₁ j ω)) (P.prod Q) μ)
    {K : ℝ → ℝ → ℝ} (hK : Measurable (Function.uncurry K)) {level : ℝ} (hlevel : 0 ≤ level) :
    μ.real {ω : Ω | twoSamplePermPValue (censoredMmdUStat K)
        (fun i ↦ censoredTime (T₀ i) (C₀ i) ω)
        (fun i ↦ eventIndicator (T₀ i) (C₀ i) ω)
        (fun j ↦ censoredTime (T₁ j) (C₁ j) ω)
        (fun j ↦ eventIndicator (T₁ j) (C₁ j) ω) ≤ level} ≤ level :=
  measureReal_twoSamplePermPValue_le hT₀ hC₀ hT₁ hC₁ hIndep hLaw₀ hLaw₁
    (censoredMmdUStat_comp_perm K) (measurable_censoredMmdUStat_uncurry hK) hlevel

/-- Finite-sample Type-I error bound for `scaledCensoredEnergyStat α` under null exchangeability. -/
theorem measureReal_twoSamplePermPValue_scaledCensoredEnergyStat_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n₀ n₁ : ℕ} {T₀ C₀ : Fin n₀ → Ω → ℝ}
    {T₁ C₁ : Fin n₁ → Ω → ℝ} (hT₀ : ∀ i, Measurable (T₀ i)) (hC₀ : ∀ i, Measurable (C₀ i))
    (hT₁ : ∀ j, Measurable (T₁ j)) (hC₁ : ∀ j, Measurable (C₁ j))
    (hIndep : iIndepFun (Fin.append (fun i ω ↦ (T₀ i ω, C₀ i ω)) (fun j ω ↦ (T₁ j ω, C₁ j ω))) μ)
    {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hLaw₀ : ∀ i, HasLaw (fun ω ↦ (T₀ i ω, C₀ i ω)) (P.prod Q) μ)
    (hLaw₁ : ∀ j, HasLaw (fun ω ↦ (T₁ j ω, C₁ j ω)) (P.prod Q) μ)
    (α : ℝ) {level : ℝ} (hlevel : 0 ≤ level) :
    μ.real {ω : Ω | twoSamplePermPValue (scaledCensoredEnergyStat α)
        (fun i ↦ censoredTime (T₀ i) (C₀ i) ω)
        (fun i ↦ eventIndicator (T₀ i) (C₀ i) ω)
        (fun j ↦ censoredTime (T₁ j) (C₁ j) ω)
        (fun j ↦ eventIndicator (T₁ j) (C₁ j) ω) ≤ level} ≤ level :=
  measureReal_twoSamplePermPValue_le hT₀ hC₀ hT₁ hC₁ hIndep hLaw₀ hLaw₁
    (scaledCensoredEnergyStat_comp_perm α)
    (by
      simp_rw [scaledCensoredEnergyStat_def]
      exact measurable_const.mul (measurable_censoredEnergyUStat_uncurry α))
    hlevel

/-- Finite-sample Type-I error bound for `scaledCensoredMmdStat K` under null exchangeability for
any jointly measurable kernel `K`. -/
theorem measureReal_twoSamplePermPValue_scaledCensoredMmdStat_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n₀ n₁ : ℕ} {T₀ C₀ : Fin n₀ → Ω → ℝ}
    {T₁ C₁ : Fin n₁ → Ω → ℝ} (hT₀ : ∀ i, Measurable (T₀ i)) (hC₀ : ∀ i, Measurable (C₀ i))
    (hT₁ : ∀ j, Measurable (T₁ j)) (hC₁ : ∀ j, Measurable (C₁ j))
    (hIndep : iIndepFun (Fin.append (fun i ω ↦ (T₀ i ω, C₀ i ω)) (fun j ω ↦ (T₁ j ω, C₁ j ω))) μ)
    {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hLaw₀ : ∀ i, HasLaw (fun ω ↦ (T₀ i ω, C₀ i ω)) (P.prod Q) μ)
    (hLaw₁ : ∀ j, HasLaw (fun ω ↦ (T₁ j ω, C₁ j ω)) (P.prod Q) μ)
    {K : ℝ → ℝ → ℝ} (hK : Measurable (Function.uncurry K)) {level : ℝ} (hlevel : 0 ≤ level) :
    μ.real {ω : Ω | twoSamplePermPValue (scaledCensoredMmdStat K)
        (fun i ↦ censoredTime (T₀ i) (C₀ i) ω)
        (fun i ↦ eventIndicator (T₀ i) (C₀ i) ω)
        (fun j ↦ censoredTime (T₁ j) (C₁ j) ω)
        (fun j ↦ eventIndicator (T₁ j) (C₁ j) ω) ≤ level} ≤ level :=
  measureReal_twoSamplePermPValue_le hT₀ hC₀ hT₁ hC₁ hIndep hLaw₀ hLaw₁
    (scaledCensoredMmdStat_comp_perm K)
    (by
      simp_rw [scaledCensoredMmdStat_def]
      exact measurable_const.mul (measurable_censoredMmdUStat_uncurry hK))
    hlevel

end PermutationTest

end Papers.arxiv_1901_00833

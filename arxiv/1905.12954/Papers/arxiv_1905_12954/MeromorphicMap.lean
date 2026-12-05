module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Pradovera, "Interpolatory Rational
   Model Order Reduction of Parametric Problems Lacking Uniform Inf-Sup Stability",
   arXiv:1905.12954v2, https://arxiv.org/abs/1905.12954v2,
   DOI: https://doi.org/10.1137/19M1269695. Original paper copyright (c) 2019-2020 Davide Pradovera,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.ModuleBarycentricLagrange

/-!
# Simple-Pole Meromorphic Maps, Pole Reordering, and Barycentric Cauchy Series

Formalizes the simple-pole meromorphic solution map framework of Davide Pradovera, *Interpolatory
rational model order reduction of parametric problems lacking uniform inf-sup stability*
(`RMOR.tex`, `arXiv:1905.12954v2`), establishing:

1. **Simple-pole meromorphic maps and pole separation (`meromorphicPoleMap`)**:
   - Countable pole sets tending to infinity (`‖pole i‖ → ∞`), uniform positive separation from
     compact sets, and tie-breaking monotone pole permutations
     (`exists_perm_monotone_of_tendsto_atTop`, `exists_perm_monotone_dist_pole`,
     `exists_perm_tiebreak_at`).
2. **Hilbert orthogonal series and barycentric Cauchy identities**:
   - Pairwise-orthogonal Parseval summability
     (`summable_iff_summable_norm_sq_of_pairwise_orthogonal`,
     `norm_tsum_sq_of_pairwise_orthogonal`), termwise divided-difference and remainder identities
     under both orthogonal square-summable (`moduleDividedDiff_meromorphicPoleMap_of_orthogonal`,
     `norm_moduleDividedDiff_meromorphicPoleMap_sq`,
     `eval_smul_meromorphicPoleMap_sub_moduleInterpolate_of_orthogonal`) and non-orthogonal
     norm-summable (`moduleDividedDiff_meromorphicPoleMap_of_summable_norm`,
     `ofReal_norm_moduleDividedDiff_meromorphicPoleMap_sq`,
     `eval_smul_meromorphicPoleMap_sub_moduleInterpolate_of_summable_norm`) residue regimes.

## Main declarations

* `meromorphicPoleMap`, `meromorphicPoleMap_def`, `meromorphicPoleMap_apply`,
  `finite_setOf_norm_pole_le`, `countable_of_tendsto_norm_cofinite_atTop`,
  `exists_pos_le_norm_pole_sub_of_isCompact`, `exists_perm_monotone_of_tendsto_atTop`,
  `exists_perm_monotone_dist_pole`, `exists_perm_tiebreak_at`.
* `summable_iff_summable_norm_sq_of_pairwise_orthogonal`, `norm_tsum_sq_of_pairwise_orthogonal`,
  `summable_meromorphicPoleMap_of_orthogonal`, `summable_meromorphicPoleMap_of_summable_norm`,
  `summable_dividedDiffTerm_of_summable_norm`,
  `moduleDividedDiff_meromorphicPoleMap_of_orthogonal`,
  `norm_moduleDividedDiff_meromorphicPoleMap_sq`,
  `eval_smul_meromorphicPoleMap_sub_moduleInterpolate_of_orthogonal`,
  `norm_meromorphicPoleMap_sub_inv_smul_moduleInterpolate_le`,
  `moduleDividedDiff_meromorphicPoleMap_of_summable_norm`,
  `ofReal_norm_moduleDividedDiff_meromorphicPoleMap_sq`,
  `norm_moduleDividedDiff_meromorphicPoleMap_le`,
  `eval_smul_meromorphicPoleMap_sub_moduleInterpolate_of_summable_norm`.

## Source correspondence

* `RMOR.tex`:
  - Section 2.1 (`\label{eq:map_decomposition}`), Section 3.2 (`\label{lem:optimal_j}`),
    Section 3.3 (`\label{eq:error_equivalent_sum}`), and Section 3.4 (`\label{lem:optimal_j_no}`).

-/

@[expose] public section

namespace Papers.arxiv_1905_12954

open Bornology Filter Function Metric Polynomial Set
open scoped ComplexConjugate InnerProductSpace NNReal ENNReal Real Topology

/-! ### Section 1: Simple-pole meromorphic maps, pole separation, and Hilbert series -/

section MeromorphicPoleMap

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Simple-pole Banach/Hilbert-space-valued meromorphic map `∑' i : ι, (pole i - μ)⁻¹ • v i`
associated with poles `pole : ι → ℂ` and residues `v : ι → V` (totalized via `0⁻¹ = 0` at poles
and `0` when non-summable). -/
noncomputable def meromorphicPoleMap (pole : ι → ℂ) (v : ι → V) (μ : ℂ) : V :=
  ∑' i : ι, (pole i - μ)⁻¹ • v i

/-- Unapplied unfolding equation for `meromorphicPoleMap`. -/
theorem meromorphicPoleMap_def :
    meromorphicPoleMap (ι := ι) (V := V) =
      fun pole v μ ↦ ∑' i : ι, (pole i - μ)⁻¹ • v i := rfl

@[simp, grind =]
theorem meromorphicPoleMap_apply (pole : ι → ℂ) (v : ι → V) (μ : ℂ) :
    meromorphicPoleMap pole v μ = ∑' i : ι, (pole i - μ)⁻¹ • v i := rfl

/-- Reindexing poles and residues along an equivalence leaves `meromorphicPoleMap` unchanged. -/
theorem meromorphicPoleMap_comp_equiv {α : Type*} (σ : α ≃ ι) (pole : ι → ℂ) (v : ι → V)
    (μ : ℂ) : meromorphicPoleMap (pole ∘ σ) (v ∘ σ) μ = meromorphicPoleMap pole v μ :=
  σ.tsum_eq fun i ↦ (pole i - μ)⁻¹ • v i

/-- Over a finite index type `ι`, `meromorphicPoleMap` reduces to a finite sum. -/
theorem meromorphicPoleMap_eq_sum [Fintype ι] (pole : ι → ℂ) (v : ι → V) (μ : ℂ) :
    meromorphicPoleMap pole v μ = ∑ i : ι, (pole i - μ)⁻¹ • v i :=
  tsum_fintype _

end MeromorphicPoleMap

section PoleSeparation

variable {ι : Type*} {pole : ι → ℂ}

/-- If `‖pole i‖ → +∞` along `Filter.cofinite`, then `{i : ι | ‖pole i‖ ≤ R}` is finite for every
radius `R : ℝ`. -/
theorem finite_setOf_norm_pole_le (hpole : Tendsto (fun i ↦ ‖pole i‖) cofinite atTop) (R : ℝ) :
    {i : ι | ‖pole i‖ ≤ R}.Finite :=
  (eventually_cofinite.mp (hpole.eventually (eventually_gt_atTop R))).subset
    fun _ (hi : ‖pole _‖ ≤ R) hlt ↦ not_le_of_gt hlt hi

/-- Any pole family with `‖pole i‖ → +∞` along `Filter.cofinite` has a countable index type `ι`. -/
theorem countable_of_tendsto_norm_cofinite_atTop
    (hpole : Tendsto (fun i ↦ ‖pole i‖) cofinite atTop) : Countable ι := by
  have hunion : (Set.univ : Set ι) = ⋃ n : ℕ, {i : ι | ‖pole i‖ ≤ (n : ℝ)} := by
    ext i; simp only [mem_univ, mem_iUnion, mem_ofPred, true_iff]
    exact ⟨⌈‖pole i‖⌉₊, Nat.le_ceil _⟩
  rw [← countable_univ_iff, hunion]
  exact countable_iUnion fun n ↦ (finite_setOf_norm_pole_le hpole (n : ℝ)).countable

private lemma exists_pos_le_one_norm_sub_finset (pole : ι → ℂ) {E : Set ℂ} (hE : IsCompact E)
    (hE_ne : E.Nonempty) (t : Finset ι) (ht : ∀ i ∈ t, pole i ∉ E) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i ∈ t, ∀ μ ∈ E, δ ≤ ‖pole i - μ‖ := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
  | insert a s _ ih =>
    obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hδ₁⟩ := ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
    obtain ⟨μ₀, hμ₀_mem, hμ₀_min⟩ := hE.exists_isMinOn hE_ne
      (continuous_const.sub continuous_id).norm.continuousOn
    have hpa_pos : 0 < ‖pole a - μ₀‖ := norm_pos_iff.mpr <| sub_ne_zero.mpr fun heq ↦
      ht a (Finset.mem_insert_self a s) (heq ▸ hμ₀_mem)
    refine ⟨min δ₁ ‖pole a - μ₀‖, lt_min hδ₁_pos hpa_pos, (min_le_left _ _).trans hδ₁_le,
      fun i hi μ hμ ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact (min_le_right _ _).trans (hμ₀_min hμ)
    · exact (min_le_left _ _).trans (hδ₁ i his μ hμ)

/-- If `‖pole i‖ → +∞` along `Filter.cofinite` and `E : Set ℂ` is compact and disjoint from
`Set.range pole`, then `‖pole i - μ‖` is uniformly bounded below by some `δ > 0` on `E × ι`. -/
theorem exists_pos_le_norm_pole_sub_of_isCompact
    (hpole : Tendsto (fun i ↦ ‖pole i‖) cofinite atTop) {E : Set ℂ} (hE : IsCompact E)
    (hdisj : Disjoint E (Set.range pole)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ ∈ E, ∀ i : ι, δ ≤ ‖pole i - μ‖ := by
  rcases E.eq_empty_or_nonempty with rfl | hE_ne
  · exact ⟨1, one_pos, fun _ hμ ↦ False.elim hμ⟩
  · obtain ⟨R, hR⟩ := hE.isBounded.subset_closedBall (0 : ℂ)
    let R₀ : ℝ := max R 0
    have hfin := finite_setOf_norm_pole_le hpole (R₀ + 1)
    obtain ⟨δ, hδ_pos, hδ_le_one, hδ_fin⟩ := exists_pos_le_one_norm_sub_finset pole hE hE_ne
      hfin.toFinset fun i _ hmem ↦ Set.disjoint_left.mp hdisj hmem ⟨i, rfl⟩
    refine ⟨δ, hδ_pos, fun μ hμ i ↦ ?_⟩
    by_cases hi : ‖pole i‖ ≤ R₀ + 1
    · exact hδ_fin i (hfin.mem_toFinset.mpr hi) μ hμ
    · push Not at hi
      have hμR : ‖μ‖ ≤ R₀ := (mem_closedBall_zero_iff.mp (hR hμ)).trans (le_max_left R 0)
      linarith [norm_sub_norm_le (pole i) μ]

/-- Pointwise pole separation: for `μ ∉ Set.range pole` under `‖pole i‖ → +∞` along `cofinite`,
there exists `δ > 0` with `∀ i : ι, δ ≤ ‖pole i - μ‖`. -/
theorem exists_pos_le_norm_pole_sub (hpole : Tendsto (fun i ↦ ‖pole i‖) cofinite atTop) {μ : ℂ}
    (hμ : μ ∉ Set.range pole) : ∃ δ : ℝ, 0 < δ ∧ ∀ i : ι, δ ≤ ‖pole i - μ‖ := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_le_norm_pole_sub_of_isCompact hpole isCompact_singleton
    (Set.disjoint_singleton_left.mpr hμ)
  exact ⟨δ, hδ_pos, hδ μ (mem_singleton μ)⟩

end PoleSeparation

section PolePermutations

/-- Any real sequence `f : ℕ → ℝ` tending to `+∞` admits a permutation `σ : Equiv.Perm ℕ` such
that `k ↦ f (σ k)` is monotone nondecreasing. -/
theorem exists_perm_monotone_of_tendsto_atTop {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    ∃ σ : Equiv.Perm ℕ, Monotone (fun k ↦ f (σ k)) := by
  let lt' : ℕ → ℕ → Prop := fun i j ↦ f i < f j ∨ (f i = f j ∧ i < j)
  have hirrefl : ∀ i, ¬ lt' i i := fun _ h ↦ h.elim (lt_irrefl _) (fun h2 ↦ lt_irrefl _ h2.2)
  have htrans : ∀ {i j k}, lt' i j → lt' j k → lt' i k := by
    rintro i j k (hij | ⟨heq₁, hij⟩) (hjk | ⟨heq₂, hjk⟩)
    · exact Or.inl (hij.trans hjk)
    · exact Or.inl (heq₂ ▸ hij)
    · exact Or.inl (heq₁.symm ▸ hjk)
    · exact Or.inr ⟨heq₁.trans heq₂, hij.trans hjk⟩
  have htrich : ∀ {i j}, i ≠ j → lt' i j ∨ lt' j i := fun {i j} hne ↦ by
    rcases lt_trichotomy (f i) (f j) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact (Nat.lt_or_gt_of_ne hne).imp (fun h ↦ Or.inr ⟨heq, h⟩) (fun h ↦ Or.inr ⟨heq.symm, h⟩)
    · exact Or.inr (Or.inl hgt)
  have hfin : ∀ j : ℕ, {i : ℕ | lt' i j}.Finite := fun j ↦ by
    have hev : ∀ᶠ i : ℕ in atTop, f j < f i := hf.eventually (eventually_gt_atTop (f j))
    rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at hev
    exact hev.subset fun _ hi ↦ not_lt.mpr (hi.elim le_of_lt fun h2 ↦ h2.1.le)
  let F : ℕ → Finset ℕ := fun j ↦ (hfin j).toFinset
  let rk : ℕ → ℕ := fun j ↦ (F j).card
  have hrk_lt : ∀ {i j}, lt' i j → rk i < rk j := fun {i j} hij ↦
    Finset.card_lt_card ⟨fun _ hx ↦ (hfin j).mem_toFinset.mpr
      (htrans ((hfin i).mem_toFinset.mp hx) hij),
      fun hsub ↦ hirrefl i ((hfin i).mem_toFinset.mp (hsub ((hfin j).mem_toFinset.mpr hij)))⟩
  have hinj : Injective rk := fun _ _ heq ↦ by
    by_contra hne; exact (htrich hne).elim (fun h ↦ (hrk_lt h).ne heq)
      (fun h ↦ (hrk_lt h).ne heq.symm)
  have himg : ∀ j : ℕ, (F j).image rk = Finset.range (rk j) := fun j ↦ by
    refine Finset.eq_of_subset_of_card_le (fun _ hm ↦ ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_range.mpr (hrk_lt ((hfin j).mem_toFinset.mp hi))
    · rw [Finset.card_range, Finset.card_image_of_injective _ hinj]
  have hsurj : Surjective rk := fun n ↦ by
    classical
    let A : Finset ℕ := (Finset.range (n + 1)).image rk
    have hcardA : A.card = n + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hex : ∃ m ∈ A, n ≤ m := by
      by_contra! hlt
      have hle := Finset.card_le_card (fun m hm ↦ Finset.mem_range.mpr (hlt m hm))
      rw [hcardA, Finset.card_range] at hle; omega
    obtain ⟨m, hmA, hnm⟩ := hex
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmA
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · exact ⟨j, rfl⟩
    · obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp (himg j ▸ Finset.mem_range.mpr hlt)
      exact ⟨i, hi_eq⟩
  let e : ℕ ≃ ℕ := Equiv.ofBijective rk ⟨hinj, hsurj⟩
  refine ⟨e.symm, fun a b hab ↦ ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · rcases htrich (e.symm.injective.ne hlt.ne) with (hflt | ⟨hfeq, _⟩) | hba'
    · exact hflt.le
    · exact hfeq.le
    · have hgt : e (e.symm b) < e (e.symm a) := hrk_lt hba'
      rw [e.apply_symm_apply, e.apply_symm_apply] at hgt; omega

/-- For any pole sequence `pole : ℕ → ℂ` with `‖pole k‖ → +∞` and any center `μ₀ : ℂ`, there
exists a permutation `σ : Equiv.Perm ℕ` ordering the poles by nondecreasing `‖pole (σ k) - μ₀‖`. -/
theorem exists_perm_monotone_dist_pole {pole : ℕ → ℂ}
    (hpole : Tendsto (fun k ↦ ‖pole k‖) atTop atTop) (μ₀ : ℂ) :
    ∃ σ : Equiv.Perm ℕ, Monotone (fun k ↦ ‖pole (σ k) - μ₀‖) := by
  refine exists_perm_monotone_of_tendsto_atTop (f := fun k ↦ ‖pole k - μ₀‖) ?_
  have hsub : Tendsto (fun k : ℕ ↦ ‖pole k‖ - ‖μ₀‖) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-‖μ₀‖) hpole
  exact tendsto_atTop_mono (fun k ↦ norm_sub_norm_le (pole k) μ₀) hsub

/-- Tie-breaking level-set swap: for any coercive sequence `f : ℕ → ℝ`, cutoff index `N : ℕ`, and
secondary weight `g : ℕ → ℝ`, there exists `σ : Equiv.Perm ℕ` fixing every `j < N`, preserving `f`
pointwise (`f (σ k) = f k`), and maximizing `g` at `N` over `{k > N | f (σ k) = f (σ N)}`. -/
theorem exists_perm_tiebreak_at {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) (N : ℕ) (g : ℕ → ℝ) :
    ∃ σ : Equiv.Perm ℕ, (∀ j < N, σ j = j) ∧ (∀ k, f (σ k) = f k) ∧
      ∀ k > N, f (σ k) = f (σ N) → g (σ k) ≤ g (σ N) := by
  classical
  have hfin : {k : ℕ | N ≤ k ∧ f k = f N}.Finite := by
    have hev : ∀ᶠ k : ℕ in atTop, f N < f k := hf.eventually (eventually_gt_atTop (f N))
    rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at hev
    exact hev.subset fun _ hk ↦ not_lt.mpr hk.2.le
  obtain ⟨m, hmL, hmax⟩ := Finset.exists_max_image hfin.toFinset g
    ⟨N, hfin.mem_toFinset.mpr ⟨le_rfl, rfl⟩⟩
  obtain ⟨hNm, hfm⟩ := hfin.mem_toFinset.mp hmL
  have hfix : ∀ i, f (Equiv.swap N m i) = f i := fun i ↦ by
    by_cases hiN : i = N
    · subst hiN; rw [Equiv.swap_apply_left, hfm]
    · by_cases him : i = m
      · subst him; rw [Equiv.swap_apply_right, hfm]
      · rw [Equiv.swap_apply_of_ne_of_ne hiN him]
  refine ⟨Equiv.swap N m, fun _ hj ↦ Equiv.swap_apply_of_ne_of_ne hj.ne (hj.trans_le hNm).ne,
    hfix, fun k hk hfk ↦ ?_⟩
  have hge : N ≤ Equiv.swap N m k := by
    by_contra hlt; push Not at hlt
    have hswap := Equiv.swap_apply_of_ne_of_ne hlt.ne (hlt.trans_le hNm).ne
    rw [Equiv.swap_apply_self] at hswap; omega
  rw [hfix k, hfix N] at hfk
  simpa only [Equiv.swap_apply_left] using
    hmax (Equiv.swap N m k) (hfin.mem_toFinset.mpr ⟨hge, by rw [hfix, hfk]⟩)

end PolePermutations

section HilbertOrthogonalSeries

private lemma orthogonalFamily_span_singleton {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {w : ι → V} (hw : Pairwise fun i j ↦ ⟪w i, w j⟫_ℂ = 0) :
    OrthogonalFamily ℂ (fun i ↦ ↥(ℂ ∙ w i)) (fun i ↦ (ℂ ∙ w i).subtypeₗᵢ) := by
  intro i j hij x y
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.2
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp y.2
  change ⟪(x : V), (y : V)⟫_ℂ = 0
  rw [← ha, ← hb, inner_smul_left, inner_smul_right, hw hij, mul_zero, mul_zero]

/-- In a complete complex Hilbert space, a pairwise orthogonal family `w : ι → V` is summable if
and only if `fun i ↦ ‖w i‖ ^ 2` is summable. -/
theorem summable_iff_summable_norm_sq_of_pairwise_orthogonal {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {w : ι → V}
    (hw : Pairwise fun i j ↦ ⟪w i, w j⟫_ℂ = 0) : Summable w ↔ Summable fun i ↦ ‖w i‖ ^ 2 :=
  (orthogonalFamily_span_singleton hw).summable_iff_norm_sq_summable
    fun i ↦ ⟨w i, Submodule.mem_span_singleton_self (w i)⟩

/-- Parseval identity `‖∑' i, w i‖ ^ 2 = ∑' i, ‖w i‖ ^ 2` for pairwise orthogonal square-summable
families in a complete complex Hilbert space. -/
theorem norm_tsum_sq_of_pairwise_orthogonal {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {w : ι → V}
    (hw : Pairwise fun i j ↦ ⟪w i, w j⟫_ℂ = 0) (hsq : Summable fun i ↦ ‖w i‖ ^ 2) :
    ‖∑' i, w i‖ ^ 2 = ∑' i, ‖w i‖ ^ 2 := by
  have hsum : Summable w := (summable_iff_summable_norm_sq_of_pairwise_orthogonal hw).mpr hsq
  exact tendsto_nhds_unique_of_forall (hsum.hasSum.norm.pow 2) hsq.hasSum fun s ↦
    (orthogonalFamily_span_singleton hw).norm_sum
      (fun i ↦ ⟨w i, Submodule.mem_span_singleton_self (w i)⟩) s

/-- Unconditional Hilbert-space summability of `i ↦ (pole i - μ)⁻¹ • v i` off `Set.range pole` for
pairwise orthogonal square-summable residues `v`. -/
theorem summable_meromorphicPoleMap_of_orthogonal {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {pole : ι → ℂ}
    (hpole : Tendsto (fun i ↦ ‖pole i‖) cofinite atTop) {v : ι → V}
    (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0) (hv : Summable fun i ↦ ‖v i‖ ^ 2)
    {μ : ℂ} (hμ : μ ∉ Set.range pole) : Summable fun i : ι ↦ (pole i - μ)⁻¹ • v i := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_le_norm_pole_sub hpole hμ
  have hw_orth : Pairwise fun i j ↦ ⟪(pole i - μ)⁻¹ • v i, (pole j - μ)⁻¹ • v j⟫_ℂ = 0 :=
    fun _ _ hij ↦ by simp only [inner_smul_left, inner_smul_right, horth hij, mul_zero]
  rw [summable_iff_summable_norm_sq_of_pairwise_orthogonal hw_orth]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) (hv.mul_left (δ⁻¹ ^ 2))
  rw [norm_smul, mul_pow, norm_inv]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (inv_anti₀ hδ_pos (hδ i)) 2) (sq_nonneg _)

/-- Unconditional Banach/Hilbert-space summability of `i ↦ (pole i - μ)⁻¹ • v i` off
`Set.range pole` for norm-summable residues `v`. -/
theorem summable_meromorphicPoleMap_of_summable_norm {ι V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] {pole : ι → ℂ}
    (hpole : Tendsto (fun i ↦ ‖pole i‖) cofinite atTop) {v : ι → V}
    (hv : Summable fun i ↦ ‖v i‖) {μ : ℂ} (hμ : μ ∉ Set.range pole) :
    Summable fun i : ι ↦ (pole i - μ)⁻¹ • v i := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_le_norm_pole_sub hpole hμ
  refine Summable.of_norm_bounded (hv.mul_left δ⁻¹) fun i ↦ ?_
  rw [norm_smul, norm_inv]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ_pos (hδ i)) (norm_nonneg _)

end HilbertOrthogonalSeries

/-! ### Section 2: Barycentric Cauchy-series, Parseval, and remainder identities -/

section BarycentricCauchySeries

private lemma eq_zero_or_natDegree_lt_of_mem_degreeLE {Q : ℂ[X]} {N m : ℕ}
    (hQ : Q ∈ Polynomial.degreeLE ℂ N) (hN : N < m) : Q = 0 ∨ Q.natDegree < m := by
  by_cases hQ0 : Q = 0
  · exact Or.inl hQ0
  · exact Or.inr ((Polynomial.natDegree_le_of_degree_le
      (Polynomial.mem_degreeLE.mp hQ)).trans_lt hN)

private lemma norm_eval_le_sum_coeff_mul_pow {Q : ℂ[X]} {N : ℕ}
    (hQ : Q ∈ Polynomial.degreeLE ℂ N) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖Q.eval z‖ ≤ (∑ k ∈ Finset.range (N + 1), ‖Q.coeff k‖) * ‖z‖ ^ N := by
  have hdeg : Q.natDegree < N + 1 := by
    by_cases hQ0 : Q = 0
    · subst hQ0; simp
    · exact Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le
        (Polynomial.mem_degreeLE.mp hQ))
  rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hz (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) (norm_nonneg _)

/-- Uniform bound on `‖Q.eval (pole i) / (Lagrange.nodal Ξ id).eval (pole i)‖` across `i : ι`
when `‖pole i‖ → +∞` along `cofinite`, `Q ∈ Polynomial.degreeLE ℂ N`, and `N < Ξ.card`. -/
theorem exists_norm_eval_div_nodal_le {ι : Type*} {pole : ι → ℂ}
    (hpole : Tendsto (fun i ↦ ‖pole i‖) cofinite atTop) {Ξ : Finset ℂ} {N : ℕ} {Q : ℂ[X]}
    (hQ : Q ∈ Polynomial.degreeLE ℂ N) (hN : N < Ξ.card) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i : ι, ‖Q.eval (pole i) / (Lagrange.nodal Ξ id).eval (pole i)‖ ≤ M := by
  obtain ⟨R, hR⟩ := Ξ.finite_toSet.isCompact.isBounded.subset_closedBall (0 : ℂ)
  let R₁ : ℝ := max (2 * max R 0) 2
  have hfin := finite_setOf_norm_pole_le hpole R₁
  let C_poly : ℝ := (∑ k ∈ Finset.range (N + 1), ‖Q.coeff k‖) * (2 : ℝ) ^ Ξ.card
  let C_fin : ℝ := ∑ i ∈ hfin.toFinset, ‖Q.eval (pole i) / (Lagrange.nodal Ξ id).eval (pole i)‖
  refine ⟨C_poly + C_fin, add_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (by positivity)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), fun i ↦ ?_⟩
  by_cases hi : ‖pole i‖ ≤ R₁
  · have hle : ‖Q.eval (pole i) / (Lagrange.nodal Ξ id).eval (pole i)‖ ≤ C_fin :=
      Finset.single_le_sum (f := fun j ↦ ‖Q.eval (pole j) / (Lagrange.nodal Ξ id).eval (pole j)‖)
        (fun _ _ ↦ norm_nonneg _) (hfin.mem_toFinset.mpr hi)
    linarith [mul_nonneg (Finset.sum_nonneg fun k (_ : k ∈ Finset.range (N + 1)) ↦
      norm_nonneg (Q.coeff k)) (pow_nonneg zero_le_two Ξ.card)]
  · push Not at hi
    have hz_ge_two : 2 ≤ ‖pole i‖ := (le_max_right _ _).trans hi.le
    have hz_ge_one : 1 ≤ ‖pole i‖ := by linarith
    have hnod_ge : (‖pole i‖ / 2) ^ Ξ.card ≤ ‖(Lagrange.nodal Ξ id).eval (pole i)‖ := by
      rw [Lagrange.eval_nodal, norm_prod, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun μ' hμ' ↦ ?_
      dsimp only [id_eq]
      have hμ'_le : 2 * ‖μ'‖ ≤ R₁ := (mul_le_mul_of_nonneg_left
        ((mem_closedBall_zero_iff.mp (hR hμ')).trans (le_max_left R 0)) zero_le_two).trans
        (le_max_left _ _)
      linarith [norm_sub_norm_le (pole i) μ']
    have hQ_le : ‖Q.eval (pole i)‖ ≤
        (∑ k ∈ Finset.range (N + 1), ‖Q.coeff k‖) * ‖pole i‖ ^ Ξ.card :=
      (norm_eval_le_sum_coeff_mul_pow hQ hz_ge_one).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz_ge_one hN.le)
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    have hdiv_le : ‖Q.eval (pole i) / (Lagrange.nodal Ξ id).eval (pole i)‖ ≤ C_poly := by
      rw [norm_div]
      refine (div_le_div₀ (by positivity) hQ_le (by positivity) hnod_ge).trans_eq ?_
      dsimp only [C_poly]; rw [div_pow]
      have hpow_ne : ‖pole i‖ ^ Ξ.card ≠ 0 := by positivity
      have h2_ne : (2 : ℝ) ^ Ξ.card ≠ 0 := by positivity
      field_simp [hpow_ne, h2_ne]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ hfin.toFinset) ↦
      norm_nonneg (Q.eval (pole j) / (Lagrange.nodal Ξ id).eval (pole j))]

/-- Master `HasSum` expansion of `Lagrange.moduleDividedDiff` applied to `Q • meromorphicPoleMap`
whenever the pole series converges unconditionally at each sample node in `Ξ`. -/
theorem hasSum_moduleDividedDiff_meromorphicPoleMap_of_summable {ι V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {pole : ι → ℂ} {v : ι → V} {Ξ : Finset ℂ}
    (hΞ : ∀ μ' ∈ Ξ, μ' ∉ Set.range pole) {N : ℕ} {Q : ℂ[X]}
    (hQ : Q ∈ Polynomial.degreeLE ℂ N) (hN : N < Ξ.card)
    (hsum : ∀ μ' ∈ Ξ, Summable fun i : ι ↦ (pole i - μ')⁻¹ • v i) :
    HasSum (fun i : ι ↦ (Q.eval (pole i) / (Lagrange.nodal Ξ id).eval (pole i)) • v i)
      (Lagrange.moduleDividedDiff Ξ id (fun μ' ↦ Q.eval μ' • meromorphicPoleMap pole v μ')) := by
  have hQ_deg := eq_zero_or_natDegree_lt_of_mem_degreeLE hQ hN
  rw [Lagrange.moduleDividedDiff_apply]
  have hnode : ∀ μ' ∈ Ξ,
      HasSum (fun i : ι ↦
          ((Lagrange.nodal Ξ id).derivative.eval μ')⁻¹ • (Q.eval μ' • ((pole i - μ')⁻¹ • v i)))
        (((Lagrange.nodal Ξ id).derivative.eval μ')⁻¹ •
          (Q.eval μ' • meromorphicPoleMap pole v μ')) := fun μ' hμ' ↦
    ((hsum μ' hμ').hasSum.const_smul (Q.eval μ')).const_smul _
  refine (hasSum_sum hnode).congr_fun fun i ↦ ?_
  have hp_ne : ∀ μ' ∈ Ξ, pole i ≠ μ' := fun μ' hμ' heq ↦ hΞ μ' hμ' ⟨i, heq⟩
  have hterm : (∑ x ∈ Ξ,
        ((Lagrange.nodal Ξ id).derivative.eval x)⁻¹ • (Q.eval x • ((pole i - x)⁻¹ • v i))) =
      Lagrange.moduleDividedDiff Ξ id (fun μ' ↦ (Q.eval μ' / (pole i - μ')) • v i) := by
    rw [Lagrange.moduleDividedDiff_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [id_eq, smul_smul, div_eq_mul_inv]
  rw [hterm]
  exact (Lagrange.moduleDividedDiff_eval_div_sub_smul (injOn_id (s := (Ξ : Set ℂ)))
    hp_ne hQ_deg (v i)).symm

private lemma hasSum_eval_smul_sub_moduleInterpolate_of_summable {ι V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {pole : ι → ℂ} {v : ι → V} {Ξ : Finset ℂ}
    (hΞ : ∀ μ' ∈ Ξ, μ' ∉ Set.range pole) {N : ℕ} {Q : ℂ[X]}
    (hQ : Q ∈ Polynomial.degreeLE ℂ N) (hN : N < Ξ.card) {μ : ℂ} (hμ : μ ∉ Set.range pole)
    (hsum_nodes : ∀ μ' ∈ Ξ, Summable fun i : ι ↦ (pole i - μ')⁻¹ • v i)
    (hsum_μ : Summable fun i : ι ↦ (pole i - μ)⁻¹ • v i) :
    HasSum (fun i : ι ↦
        (Lagrange.nodal Ξ id).eval μ •
          ((Q.eval (pole i) / ((pole i - μ) * (Lagrange.nodal Ξ id).eval (pole i))) • v i))
      (Q.eval μ • meromorphicPoleMap pole v μ -
        Lagrange.moduleInterpolate Ξ id
          (fun μ' ↦ Q.eval μ' • meromorphicPoleMap pole v μ') μ) := by
  have hQ_deg := eq_zero_or_natDegree_lt_of_mem_degreeLE hQ hN
  have h1 : HasSum (fun i : ι ↦ (Q.eval μ / (pole i - μ)) • v i)
      (Q.eval μ • meromorphicPoleMap pole v μ) :=
    (hsum_μ.hasSum.const_smul (Q.eval μ)).congr_fun fun _ ↦ by rw [smul_smul, div_eq_mul_inv]
  have h2 : HasSum (fun i : ι ↦
        Lagrange.moduleInterpolate Ξ id (fun μ' ↦ (Q.eval μ' / (pole i - μ')) • v i) μ)
      (Lagrange.moduleInterpolate Ξ id
        (fun μ' ↦ Q.eval μ' • meromorphicPoleMap pole v μ') μ) := by
    rw [Lagrange.moduleInterpolate_apply]
    have hnode : ∀ μ' ∈ Ξ, HasSum
        (fun i : ι ↦ (Lagrange.basis Ξ id μ').eval μ • (Q.eval μ' • ((pole i - μ')⁻¹ • v i)))
        ((Lagrange.basis Ξ id μ').eval μ •
          (Q.eval μ' • meromorphicPoleMap pole v μ')) := fun μ' hμ' ↦
      ((hsum_nodes μ' hμ').hasSum.const_smul (Q.eval μ')).const_smul _
    refine (hasSum_sum hnode).congr_fun fun i ↦ ?_
    rw [Lagrange.moduleInterpolate_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [smul_smul, div_eq_mul_inv]
  refine (h1.sub h2).congr_fun fun i ↦ ?_
  have hp_ne : ∀ μ' ∈ Ξ, pole i ≠ μ' := fun μ' hμ' heq ↦ hΞ μ' hμ' ⟨i, heq⟩
  have hpμ : pole i ≠ μ := fun heq ↦ hμ ⟨i, heq⟩
  have hid := Lagrange.eval_div_sub_smul_sub_moduleInterpolate
    (injOn_id (s := (Ξ : Set ℂ))) hp_ne hQ_deg (v i) hpμ
  dsimp only [id_eq] at hid
  rw [hid, smul_smul, mul_div_assoc]

/-- Summability of `(‖v i‖ ^ 2 / ‖ω_Ξ(pole i)‖ ^ 2) * ‖Q(pole i)‖ ^ 2` under square-summable
residues. -/
theorem summable_norm_dividedDiffTerm_sq_of_orthogonal {ι V : Type*} [NormedAddCommGroup V]
    {pole : ι → ℂ} (hpole : Tendsto (fun i ↦ ‖pole i‖) cofinite atTop) {v : ι → V}
    (hv : Summable fun i ↦ ‖v i‖ ^ 2) {Ξ : Finset ℂ} {N : ℕ} {Q : ℂ[X]}
    (hQ : Q ∈ Polynomial.degreeLE ℂ N) (hN : N < Ξ.card) :
    Summable fun i : ι ↦
      (‖v i‖ ^ 2 / ‖(Lagrange.nodal Ξ id).eval (pole i)‖ ^ 2) * ‖Q.eval (pole i)‖ ^ 2 := by
  obtain ⟨M, _, hM⟩ := exists_norm_eval_div_nodal_le hpole hQ hN
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_) (hv.mul_left (M ^ 2))
  have hle : ‖Q.eval (pole i) / (Lagrange.nodal Ξ id).eval (pole i)‖ ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hM i) 2
  rw [norm_div, div_pow] at hle
  calc (‖v i‖ ^ 2 / ‖(Lagrange.nodal Ξ id).eval (pole i)‖ ^ 2) * ‖Q.eval (pole i)‖ ^ 2
      = (‖Q.eval (pole i)‖ ^ 2 / ‖(Lagrange.nodal Ξ id).eval (pole i)‖ ^ 2) * ‖v i‖ ^ 2 := by ring
    _ ≤ M ^ 2 * ‖v i‖ ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- Summability of `‖v i‖ * (‖Q(pole i)‖ / ‖ω_Ξ(pole i)‖)` under norm-summable residues. -/
theorem summable_norm_dividedDiffTerm_of_summable_norm {ι V : Type*} [NormedAddCommGroup V]
    {pole : ι → ℂ} (hpole : Tendsto (fun i ↦ ‖pole i‖) cofinite atTop) {v : ι → V}
    (hv : Summable fun i ↦ ‖v i‖) {Ξ : Finset ℂ} {N : ℕ} {Q : ℂ[X]}
    (hQ : Q ∈ Polynomial.degreeLE ℂ N) (hN : N < Ξ.card) :
    Summable fun i : ι ↦ ‖v i‖ * (‖Q.eval (pole i)‖ / ‖(Lagrange.nodal Ξ id).eval (pole i)‖) := by
  obtain ⟨M, _, hM⟩ := exists_norm_eval_div_nodal_le hpole hQ hN
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_) (hv.mul_left M)
  have hle := hM i; rw [norm_div] at hle
  exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_eq (mul_comm _ _)

section OrthogonalResidues

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {pole : ι → ℂ} {v : ι → V} {Ξ : Finset ℂ} {N : ℕ} {Q : ℂ[X]}

/-- Summability of `(Q(pole i) / ω_Ξ(pole i)) • v i` for pairwise orthogonal square-summable
residues. -/
theorem summable_dividedDiffTerm_of_orthogonal
    (hpole : Tendsto (fun i ↦ ‖pole i‖) cofinite atTop)
    (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0) (hv : Summable fun i ↦ ‖v i‖ ^ 2)
    (hΞ : ∀ μ' ∈ Ξ, μ' ∉ Set.range pole) (hQ : Q ∈ Polynomial.degreeLE ℂ N) (hN : N < Ξ.card) :
    Summable fun i : ι ↦ (Q.eval (pole i) / (Lagrange.nodal Ξ id).eval (pole i)) • v i :=
  (hasSum_moduleDividedDiff_meromorphicPoleMap_of_summable hΞ hQ hN
    fun _ hμ' ↦ summable_meromorphicPoleMap_of_orthogonal hpole horth hv (hΞ _ hμ')).summable

/-- Exact divided-difference Cauchy-series identity for `Q • meromorphicPoleMap pole v` under
pairwise orthogonal square-summable residues. -/
theorem moduleDividedDiff_meromorphicPoleMap_of_orthogonal
    (hpole : Tendsto (fun i ↦ ‖pole i‖) cofinite atTop)
    (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0) (hv : Summable fun i ↦ ‖v i‖ ^ 2)
    (hΞ : ∀ μ' ∈ Ξ, μ' ∉ Set.range pole) (hQ : Q ∈ Polynomial.degreeLE ℂ N) (hN : N < Ξ.card) :
    Lagrange.moduleDividedDiff Ξ id (fun μ' ↦ Q.eval μ' • meromorphicPoleMap pole v μ') =
      ∑' i : ι, (Q.eval (pole i) / (Lagrange.nodal Ξ id).eval (pole i)) • v i :=
  (hasSum_moduleDividedDiff_meromorphicPoleMap_of_summable hΞ hQ hN
    fun _ hμ' ↦ summable_meromorphicPoleMap_of_orthogonal hpole horth hv (hΞ _ hμ')).tsum_eq.symm

/-- Orthogonal Parseval identity for `Lagrange.moduleDividedDiff` on `Q • meromorphicPoleMap`
with pairwise orthogonal square-summable residues. -/
theorem norm_moduleDividedDiff_meromorphicPoleMap_sq
    (hpole : Tendsto (fun i ↦ ‖pole i‖) cofinite atTop)
    (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0) (hv : Summable fun i ↦ ‖v i‖ ^ 2)
    (hΞ : ∀ μ' ∈ Ξ, μ' ∉ Set.range pole) (hQ : Q ∈ Polynomial.degreeLE ℂ N) (hN : N < Ξ.card) :
    ‖Lagrange.moduleDividedDiff Ξ id (fun μ' ↦ Q.eval μ' • meromorphicPoleMap pole v μ')‖ ^ 2 =
      ∑' i : ι,
        (‖v i‖ ^ 2 / ‖(Lagrange.nodal Ξ id).eval (pole i)‖ ^ 2) * ‖Q.eval (pole i)‖ ^ 2 := by
  rw [moduleDividedDiff_meromorphicPoleMap_of_orthogonal hpole horth hv hΞ hQ hN]
  have hw_orth : Pairwise fun i j ↦
      ⟪(Q.eval (pole i) / (Lagrange.nodal Ξ id).eval (pole i)) • v i,
        (Q.eval (pole j) / (Lagrange.nodal Ξ id).eval (pole j)) • v j⟫_ℂ = 0 :=
    fun _ _ hij ↦ by simp only [inner_smul_left, inner_smul_right, horth hij, mul_zero]
  have hw_eq : (fun i : ι ↦ ‖(Q.eval (pole i) / (Lagrange.nodal Ξ id).eval (pole i)) • v i‖ ^ 2) =
      fun i : ι ↦
        (‖v i‖ ^ 2 / ‖(Lagrange.nodal Ξ id).eval (pole i)‖ ^ 2) * ‖Q.eval (pole i)‖ ^ 2 := by
    ext i; rw [norm_smul, norm_div, mul_pow, div_pow]; ring
  have hsq : Summable fun i : ι ↦
      ‖(Q.eval (pole i) / (Lagrange.nodal Ξ id).eval (pole i)) • v i‖ ^ 2 := by
    rw [hw_eq]; exact summable_norm_dividedDiffTerm_sq_of_orthogonal hpole hv hQ hN
  rw [norm_tsum_sq_of_pairwise_orthogonal hw_orth hsq, hw_eq]

/-- Summability of the rational remainder pole series under pairwise orthogonal square-summable
residues. -/
theorem summable_interpErrorTerm_of_orthogonal
    (hpole : Tendsto (fun i ↦ ‖pole i‖) cofinite atTop)
    (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0) (hv : Summable fun i ↦ ‖v i‖ ^ 2)
    (hQ : Q ∈ Polynomial.degreeLE ℂ N) (hN : N < Ξ.card) {μ : ℂ} (hμ : μ ∉ Set.range pole) :
    Summable fun i : ι ↦
      (Q.eval (pole i) / ((pole i - μ) * (Lagrange.nodal Ξ id).eval (pole i))) • v i := by
  let w : ι → V := fun i ↦ (Q.eval (pole i) / (Lagrange.nodal Ξ id).eval (pole i)) • v i
  have hw_orth : Pairwise fun i j ↦ ⟪w i, w j⟫_ℂ = 0 :=
    fun _ _ hij ↦ by simp only [w, inner_smul_left, inner_smul_right, horth hij, mul_zero]
  have hw_sq : Summable fun i ↦ ‖w i‖ ^ 2 :=
    (summable_norm_dividedDiffTerm_sq_of_orthogonal hpole hv hQ hN).congr fun i ↦ by
      dsimp only [w]; rw [norm_smul, norm_div, mul_pow, div_pow]; ring
  refine (summable_meromorphicPoleMap_of_orthogonal hpole hw_orth hw_sq hμ).congr fun i ↦ ?_
  dsimp only [w]; rw [smul_smul, div_mul_eq_div_div_swap, inv_mul_eq_div]

/-- Cleared-denominator rational remainder series identity off `Set.range pole` for pairwise
orthogonal square-summable residues. -/
theorem eval_smul_meromorphicPoleMap_sub_moduleInterpolate_of_orthogonal
    (hpole : Tendsto (fun i ↦ ‖pole i‖) cofinite atTop)
    (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0) (hv : Summable fun i ↦ ‖v i‖ ^ 2)
    (hΞ : ∀ μ' ∈ Ξ, μ' ∉ Set.range pole) (hQ : Q ∈ Polynomial.degreeLE ℂ N) (hN : N < Ξ.card)
    {μ : ℂ} (hμ : μ ∉ Set.range pole) :
    Q.eval μ • meromorphicPoleMap pole v μ -
        Lagrange.moduleInterpolate Ξ id
          (fun μ' ↦ Q.eval μ' • meromorphicPoleMap pole v μ') μ =
      (Lagrange.nodal Ξ id).eval μ •
        ∑' i : ι,
          (Q.eval (pole i) / ((pole i - μ) * (Lagrange.nodal Ξ id).eval (pole i))) • v i :=
  (hasSum_eval_smul_sub_moduleInterpolate_of_summable hΞ hQ hN hμ
    (fun _ hμ' ↦ summable_meromorphicPoleMap_of_orthogonal hpole horth hv (hΞ _ hμ'))
    (summable_meromorphicPoleMap_of_orthogonal hpole horth hv hμ)).unique
    ((summable_interpErrorTerm_of_orthogonal hpole horth hv hQ hN hμ).hasSum.const_smul _)

/-- Pointwise rational approximation error bound in terms of `Lagrange.moduleDividedDiff` for
pairwise orthogonal square-summable residues when `Q.eval μ ≠ 0` and `∀ i, δ ≤ ‖pole i - μ‖`
(`0 < δ`). -/
theorem norm_meromorphicPoleMap_sub_inv_smul_moduleInterpolate_le
    (hpole : Tendsto (fun i ↦ ‖pole i‖) cofinite atTop)
    (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0) (hv : Summable fun i ↦ ‖v i‖ ^ 2)
    (hΞ : ∀ μ' ∈ Ξ, μ' ∉ Set.range pole) (hQ : Q ∈ Polynomial.degreeLE ℂ N) (hN : N < Ξ.card)
    {μ : ℂ} (hQμ : Q.eval μ ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hδ_le : ∀ i : ι, δ ≤ ‖pole i - μ‖) :
    ‖meromorphicPoleMap pole v μ -
        (Q.eval μ)⁻¹ • Lagrange.moduleInterpolate Ξ id
          (fun μ' ↦ Q.eval μ' • meromorphicPoleMap pole v μ') μ‖ ≤
      (‖(Lagrange.nodal Ξ id).eval μ‖ / (‖Q.eval μ‖ * δ)) *
        ‖Lagrange.moduleDividedDiff Ξ id
          (fun μ' ↦ Q.eval μ' • meromorphicPoleMap pole v μ')‖ := by
  have hμ : μ ∉ Set.range pole := by
    rintro ⟨i, rfl⟩; have h0 := hδ_le i; rw [sub_self, norm_zero] at h0; linarith
  let eTerm : ι → V := fun i ↦
    (Q.eval (pole i) / ((pole i - μ) * (Lagrange.nodal Ξ id).eval (pole i))) • v i
  have herr_id : meromorphicPoleMap pole v μ -
        (Q.eval μ)⁻¹ • Lagrange.moduleInterpolate Ξ id
          (fun μ' ↦ Q.eval μ' • meromorphicPoleMap pole v μ') μ =
      ((Q.eval μ)⁻¹ * (Lagrange.nodal Ξ id).eval μ) • ∑' i : ι, eTerm i := by
    calc meromorphicPoleMap pole v μ -
          (Q.eval μ)⁻¹ • Lagrange.moduleInterpolate Ξ id
            (fun μ' ↦ Q.eval μ' • meromorphicPoleMap pole v μ') μ
        = (Q.eval μ)⁻¹ • (Q.eval μ • meromorphicPoleMap pole v μ -
            Lagrange.moduleInterpolate Ξ id
              (fun μ' ↦ Q.eval μ' • meromorphicPoleMap pole v μ') μ) := by
          rw [smul_sub, inv_smul_smul₀ hQμ]
      _ = ((Q.eval μ)⁻¹ * (Lagrange.nodal Ξ id).eval μ) • ∑' i : ι, eTerm i := by
          rw [eval_smul_meromorphicPoleMap_sub_moduleInterpolate_of_orthogonal
            hpole horth hv hΞ hQ hN hμ, smul_smul]
  have he_orth : Pairwise fun i j ↦ ⟪eTerm i, eTerm j⟫_ℂ = 0 :=
    fun _ _ hij ↦ by simp only [eTerm, inner_smul_left, inner_smul_right, horth hij, mul_zero]
  have he_sq : Summable fun i ↦ ‖eTerm i‖ ^ 2 :=
    (summable_iff_summable_norm_sq_of_pairwise_orthogonal he_orth).mp
      (summable_interpErrorTerm_of_orthogonal hpole horth hv hQ hN hμ)
  have hd_sq := summable_norm_dividedDiffTerm_sq_of_orthogonal hpole hv hQ hN
  have hterm_le : ∀ i : ι, ‖eTerm i‖ ^ 2 ≤ (δ⁻¹ ^ 2) *
      ((‖v i‖ ^ 2 / ‖(Lagrange.nodal Ξ id).eval (pole i)‖ ^ 2) * ‖Q.eval (pole i)‖ ^ 2) := by
    intro i
    have hinv_sq : ‖(pole i - μ)⁻¹‖ ^ 2 ≤ δ⁻¹ ^ 2 := by
      rw [norm_inv]; exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hδ (hδ_le i)) 2
    have heq : ‖eTerm i‖ ^ 2 = ‖(pole i - μ)⁻¹‖ ^ 2 *
        ((‖v i‖ ^ 2 / ‖(Lagrange.nodal Ξ id).eval (pole i)‖ ^ 2) * ‖Q.eval (pole i)‖ ^ 2) := by
      dsimp only [eTerm]; rw [norm_smul, norm_div, norm_mul, norm_inv, mul_pow, div_pow, mul_pow]
      ring
    rw [heq]; exact mul_le_mul_of_nonneg_right hinv_sq (by positivity)
  set D := Lagrange.moduleDividedDiff Ξ id (fun μ' ↦ Q.eval μ' • meromorphicPoleMap pole v μ')
  have hsq_le : ‖∑' i : ι, eTerm i‖ ^ 2 ≤ (δ⁻¹ * ‖D‖) ^ 2 := by
    rw [norm_tsum_sq_of_pairwise_orthogonal he_orth he_sq, mul_pow,
      norm_moduleDividedDiff_meromorphicPoleMap_sq hpole horth hv hΞ hQ hN, ← tsum_mul_left]
    exact he_sq.tsum_le_tsum hterm_le (hd_sq.mul_left (δ⁻¹ ^ 2))
  have hnorm_e : ‖∑' i : ι, eTerm i‖ ≤ δ⁻¹ * ‖D‖ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le
  rw [herr_id, norm_smul, norm_mul, norm_inv]
  calc (‖Q.eval μ‖⁻¹ * ‖(Lagrange.nodal Ξ id).eval μ‖) * ‖∑' i : ι, eTerm i‖
      ≤ (‖Q.eval μ‖⁻¹ * ‖(Lagrange.nodal Ξ id).eval μ‖) * (δ⁻¹ * ‖D‖) :=
        mul_le_mul_of_nonneg_left hnorm_e (by positivity)
    _ = (‖(Lagrange.nodal Ξ id).eval μ‖ / (‖Q.eval μ‖ * δ)) * ‖D‖ := by
        rw [div_eq_mul_inv, mul_inv]; ring

end OrthogonalResidues

section NormSummableResidues

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  {pole : ι → ℂ} {v : ι → V} {Ξ : Finset ℂ} {N : ℕ} {Q : ℂ[X]}

/-- Summability of `(Q(pole i) / ω_Ξ(pole i)) • v i` under norm-summable residues. -/
theorem summable_dividedDiffTerm_of_summable_norm
    (hpole : Tendsto (fun i ↦ ‖pole i‖) cofinite atTop) (hv : Summable fun i ↦ ‖v i‖)
    (hQ : Q ∈ Polynomial.degreeLE ℂ N) (hN : N < Ξ.card) :
    Summable fun i : ι ↦ (Q.eval (pole i) / (Lagrange.nodal Ξ id).eval (pole i)) • v i :=
  Summable.of_norm_bounded (summable_norm_dividedDiffTerm_of_summable_norm hpole hv hQ hN)
    fun _ ↦ by rw [norm_smul, norm_div, mul_comm]

/-- Exact divided-difference Cauchy-series identity for `Q • meromorphicPoleMap pole v` under
norm-summable (not necessarily orthogonal) residues. -/
theorem moduleDividedDiff_meromorphicPoleMap_of_summable_norm
    (hpole : Tendsto (fun i ↦ ‖pole i‖) cofinite atTop) (hv : Summable fun i ↦ ‖v i‖)
    (hΞ : ∀ μ' ∈ Ξ, μ' ∉ Set.range pole) (hQ : Q ∈ Polynomial.degreeLE ℂ N) (hN : N < Ξ.card) :
    Lagrange.moduleDividedDiff Ξ id (fun μ' ↦ Q.eval μ' • meromorphicPoleMap pole v μ') =
      ∑' i : ι, (Q.eval (pole i) / (Lagrange.nodal Ξ id).eval (pole i)) • v i :=
  (hasSum_moduleDividedDiff_meromorphicPoleMap_of_summable hΞ hQ hN
    fun _ hμ' ↦ summable_meromorphicPoleMap_of_summable_norm hpole hv (hΞ _ hμ')).tsum_eq.symm

/-- Triangle-inequality `ℓ¹` upper bound on `Lagrange.moduleDividedDiff` of `Q • meromorphicPoleMap`
under norm-summable residues. -/
theorem norm_moduleDividedDiff_meromorphicPoleMap_le
    (hpole : Tendsto (fun i ↦ ‖pole i‖) cofinite atTop) (hv : Summable fun i ↦ ‖v i‖)
    (hΞ : ∀ μ' ∈ Ξ, μ' ∉ Set.range pole) (hQ : Q ∈ Polynomial.degreeLE ℂ N) (hN : N < Ξ.card) :
    ‖Lagrange.moduleDividedDiff Ξ id (fun μ' ↦ Q.eval μ' • meromorphicPoleMap pole v μ')‖ ≤
      ∑' i : ι, ‖v i‖ * (‖Q.eval (pole i)‖ / ‖(Lagrange.nodal Ξ id).eval (pole i)‖) := by
  rw [moduleDividedDiff_meromorphicPoleMap_of_summable_norm hpole hv hΞ hQ hN]
  have hsum := summable_dividedDiffTerm_of_summable_norm hpole hv hQ hN
  have hnorm : Summable fun i : ι ↦
      ‖(Q.eval (pole i) / (Lagrange.nodal Ξ id).eval (pole i)) • v i‖ :=
    (summable_norm_dividedDiffTerm_of_summable_norm hpole hv hQ hN).congr
      fun _ ↦ by rw [norm_smul, norm_div, mul_comm]
  exact (le_of_tendsto_of_tendsto hsum.hasSum.norm hnorm.hasSum
    (Eventually.of_forall fun s ↦ norm_sum_le s _)).trans_eq
    (tsum_congr fun _ ↦ by rw [norm_smul, norm_div, mul_comm])

/-- Summability of the rational remainder pole series under norm-summable residues. -/
theorem summable_interpErrorTerm_of_summable_norm
    (hpole : Tendsto (fun i ↦ ‖pole i‖) cofinite atTop) (hv : Summable fun i ↦ ‖v i‖)
    (hQ : Q ∈ Polynomial.degreeLE ℂ N) (hN : N < Ξ.card) {μ : ℂ} (hμ : μ ∉ Set.range pole) :
    Summable fun i : ι ↦
      (Q.eval (pole i) / ((pole i - μ) * (Lagrange.nodal Ξ id).eval (pole i))) • v i := by
  let w : ι → V := fun i ↦ (Q.eval (pole i) / (Lagrange.nodal Ξ id).eval (pole i)) • v i
  have hw_norm : Summable fun i ↦ ‖w i‖ :=
    (summable_norm_dividedDiffTerm_of_summable_norm hpole hv hQ hN).congr fun i ↦ by
      dsimp only [w]; rw [norm_smul, norm_div, mul_comm]
  refine (summable_meromorphicPoleMap_of_summable_norm hpole hw_norm hμ).congr fun i ↦ ?_
  dsimp only [w]; rw [smul_smul, div_mul_eq_div_div_swap, inv_mul_eq_div]

/-- Cleared-denominator rational remainder series identity off `Set.range pole` for norm-summable
residues. -/
theorem eval_smul_meromorphicPoleMap_sub_moduleInterpolate_of_summable_norm
    (hpole : Tendsto (fun i ↦ ‖pole i‖) cofinite atTop) (hv : Summable fun i ↦ ‖v i‖)
    (hΞ : ∀ μ' ∈ Ξ, μ' ∉ Set.range pole) (hQ : Q ∈ Polynomial.degreeLE ℂ N) (hN : N < Ξ.card)
    {μ : ℂ} (hμ : μ ∉ Set.range pole) :
    Q.eval μ • meromorphicPoleMap pole v μ -
        Lagrange.moduleInterpolate Ξ id
          (fun μ' ↦ Q.eval μ' • meromorphicPoleMap pole v μ') μ =
      (Lagrange.nodal Ξ id).eval μ •
        ∑' i : ι,
          (Q.eval (pole i) / ((pole i - μ) * (Lagrange.nodal Ξ id).eval (pole i))) • v i :=
  (hasSum_eval_smul_sub_moduleInterpolate_of_summable hΞ hQ hN hμ
    (fun _ hμ' ↦ summable_meromorphicPoleMap_of_summable_norm hpole hv (hΞ _ hμ'))
    (summable_meromorphicPoleMap_of_summable_norm hpole hv hμ)).unique
    ((summable_interpErrorTerm_of_summable_norm hpole hv hQ hN hμ).hasSum.const_smul _)

end NormSummableResidues

/-- Double-series Gram identity for the squared norm of `Lagrange.moduleDividedDiff` applied to
`Q • meromorphicPoleMap pole v` under norm-summable (not necessarily orthogonal) residues. -/
theorem ofReal_norm_moduleDividedDiff_meromorphicPoleMap_sq {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {pole : ι → ℂ}
    (hpole : Tendsto (fun i ↦ ‖pole i‖) cofinite atTop) {v : ι → V}
    (hv : Summable fun i ↦ ‖v i‖) {Ξ : Finset ℂ} (hΞ : ∀ μ' ∈ Ξ, μ' ∉ Set.range pole)
    {N : ℕ} {Q : ℂ[X]} (hQ : Q ∈ Polynomial.degreeLE ℂ N) (hN : N < Ξ.card) :
    ((‖Lagrange.moduleDividedDiff Ξ id
        (fun μ' ↦ Q.eval μ' • meromorphicPoleMap pole v μ')‖ ^ 2 : ℝ) : ℂ) =
      ∑' i : ι, ∑' j : ι,
        (⟪v j, v i⟫_ℂ /
          ((Lagrange.nodal Ξ id).eval (pole i) *
            starRingEnd ℂ ((Lagrange.nodal Ξ id).eval (pole j)))) *
          Q.eval (pole i) * starRingEnd ℂ (Q.eval (pole j)) := by
  set D := Lagrange.moduleDividedDiff Ξ id (fun μ' ↦ Q.eval μ' • meromorphicPoleMap pole v μ')
  let w : ι → V := fun i ↦ (Q.eval (pole i) / (Lagrange.nodal Ξ id).eval (pole i)) • v i
  have hw_sum : Summable w := summable_dividedDiffTerm_of_summable_norm hpole hv hQ hN
  have hD_eq : D = ∑' i : ι, w i :=
    moduleDividedDiff_meromorphicPoleMap_of_summable_norm hpole hv hΞ hQ hN
  have hnorm_inner : ((‖D‖ ^ 2 : ℝ) : ℂ) = ⟪D, D⟫_ℂ := by
    push_cast; exact (inner_self_eq_norm_sq_to_K D).symm
  have houter : ⟪∑' j : ι, w j, ∑' i : ι, w i⟫_ℂ = ∑' i : ι, ⟪∑' j : ι, w j, w i⟫_ℂ :=
    (innerSL ℂ (∑' j : ι, w j)).map_tsum hw_sum
  rw [hnorm_inner, hD_eq, houter]
  refine tsum_congr fun i ↦ ?_
  have hinner_r : ⟪w i, ∑' j : ι, w j⟫_ℂ = ∑' j : ι, ⟪w i, w j⟫_ℂ :=
    (innerSL ℂ (w i)).map_tsum hw_sum
  have hconj : ⟪∑' j : ι, w j, w i⟫_ℂ = ∑' j : ι, ⟪w j, w i⟫_ℂ := by
    rw [← inner_conj_symm, hinner_r, ← Complex.conjCLE_apply, Complex.conjCLE.map_tsum]
    exact tsum_congr fun j ↦ by rw [Complex.conjCLE_apply, inner_conj_symm]
  rw [hconj]
  refine tsum_congr fun j ↦ ?_
  dsimp only [w]; rw [inner_smul_left, inner_smul_right, map_div₀]; ring

end BarycentricCauchySeries


end Papers.arxiv_1905_12954

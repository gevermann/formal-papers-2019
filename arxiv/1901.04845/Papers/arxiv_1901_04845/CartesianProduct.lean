module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez and
   Raúl González-Silva, "Semi-Grundy Function, an hereditary approach to Grundy function",
   arXiv:1901.04845 (v1), https://arxiv.org/abs/1901.04845. Original paper copyright (c) 2019
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_1901_04845.SemiGrundy

/-!
# Semi-Grundy Functions on Generalized Lexicographic Products

This module formalizes Section 4 ("semi-Grundy function on the cartesian product") of
Hortensia Galeana-Sánchez and Raúl González-Silva, *"Semi-Grundy Function, an hereditary approach
to Grundy function"* (`arXiv:1901.04845v1`), studying semi-Grundy and tight semi-Grundy functions
on the generalized dependent lexicographic product `Digraph.sigmaLexProd`
($\sigma(D, \alpha)$):

1. **Iterative kernel-peeling existence and maximum-value upper bound**:
   `Papers.arxiv_1901_04845.IsKernelPerfect.exists_isSemiGrundy_sigmaLexProd`,
   `Papers.arxiv_1901_04845.IsKernelPerfect.exists_isTightSemiGrundy_sigmaLexProd`,
   `Papers.arxiv_1901_04845.IsKernelPerfect.exists_isTightSemiGrundy_sigmaLexProd_of_nonempty`, and
   the peeled-layer upper bounds
   `Papers.arxiv_1901_04845.IsKernelPerfect.exists_isTightSemiGrundy_sigmaLexProd_sSup_le`,
   `Papers.arxiv_1901_04845.IsKernelPerfect.exists_isSemiGrundy_sigmaLexProd_sSup_le`, and
   `Papers.arxiv_1901_04845.IsKernelPerfect.exists_isTightSemiGrundy_sigmaLexProd_sSup_le_sum`.
2. **Necessary conditions on base semi-kernels and fiber semi-Grundy functions**:
   fiber restriction `Papers.arxiv_1901_04845.IsSemiGrundy.of_sigmaLexProd_fiber`, projected
   minimum-fiber and zero-fiber base semi-kernels
   `Papers.arxiv_1901_04845.IsSemiGrundy.isSemiKernel_of_sigmaLexProd` and
   `Papers.arxiv_1901_04845.IsTightSemiGrundy.isSemiKernel_of_sigmaLexProd`, and the combined
   converse implications
   `Papers.arxiv_1901_04845.exists_isSemiKernel_and_forall_exists_isSemiGrundy_of_sigmaLexProd` and
   `Papers.arxiv_1901_04845.exists_isSemiKernel_and_forall_exists_isTightSemiGrundy_of_sigmaLexProd`
   without finiteness assumptions on the base digraph.
3. **Closed-form valuation and exact maximum under level-uniform fiber maxima**:
   the levelwise fiber maximum `Papers.arxiv_1901_04845.sigmaLexProdFiberMax` and cumulative
   valuation `Papers.arxiv_1901_04845.sigmaLexProdSemiGrundy`, proving
   `Papers.arxiv_1901_04845.isGreatest_sigmaLexProdFiberMax`,
   `Papers.arxiv_1901_04845.sigmaLexProdFiberMax_apply_eq`,
   `Papers.arxiv_1901_04845.isGreatest_range_sigmaLexProdSemiGrundy`,
   `Papers.arxiv_1901_04845.sSup_range_sigmaLexProdSemiGrundy`,
   `Papers.arxiv_1901_04845.IsTightSemiGrundy.isSemiGrundy_sigmaLexProdSemiGrundy`,
   `Papers.arxiv_1901_04845.IsTightSemiGrundy.isTightSemiGrundy_sigmaLexProdSemiGrundy`,
   `Papers.arxiv_1901_04845.IsTightSemiGrundy.exists_isTightSemiGrundy_sigmaLexProd_sSup_eq`, and
   `Papers.arxiv_1901_04845.IsTightSemiGrundy.exists_isSemiGrundy_sigmaLexProd_sSup_eq`.
4. **Sharpness and non-degenerate intended-domain benchmark witnesses**:
   orientation preservation `Papers.arxiv_1901_04845.IsOriented.sigmaLexProd`, sink-fiber kernel
   restriction `Papers.arxiv_1901_04845.IsKernelSet.of_sigmaLexProd_isSink`, sharpness of fiber
   tightness in
   `Papers.arxiv_1901_04845.exists_not_isSemiGrundy_sigmaLexProdSemiGrundy_of_not_tight`,
   and the `13`-vertex oriented benchmark `Papers.arxiv_1901_04845.sigmaLexProdBenchmarkDigraph`
   over `Papers.arxiv_1901_04845.semiGrundyExGrundyLt` possessing neither a kernel nor a Grundy
   function while satisfying all hypotheses and exact conclusions (`max = 5`) of Section 4
   simultaneously.

## Main declarations

- `Papers.arxiv_1901_04845.IsKernelPerfect.exists_isSemiGrundy_sigmaLexProd`,
  `Papers.arxiv_1901_04845.IsKernelPerfect.exists_isTightSemiGrundy_sigmaLexProd`,
  `Papers.arxiv_1901_04845.IsKernelPerfect.exists_isTightSemiGrundy_sigmaLexProd_of_nonempty`,
  `Papers.arxiv_1901_04845.IsKernelPerfect.exists_isTightSemiGrundy_sigmaLexProd_sSup_le`,
  `Papers.arxiv_1901_04845.IsKernelPerfect.exists_isSemiGrundy_sigmaLexProd_sSup_le`,
  `Papers.arxiv_1901_04845.IsKernelPerfect.exists_isTightSemiGrundy_sigmaLexProd_sSup_le_sum`
- `Papers.arxiv_1901_04845.IsSemiGrundy.of_sigmaLexProd_fiber`,
  `Papers.arxiv_1901_04845.IsSemiGrundy.isSemiKernel_of_sigmaLexProd`,
  `Papers.arxiv_1901_04845.IsTightSemiGrundy.isSemiKernel_of_sigmaLexProd`,
  `Papers.arxiv_1901_04845.exists_isSemiKernel_and_forall_exists_isSemiGrundy_of_sigmaLexProd`,
  `Papers.arxiv_1901_04845.exists_isSemiKernel_and_forall_exists_isTightSemiGrundy_of_sigmaLexProd`
- `Papers.arxiv_1901_04845.sigmaLexProdFiberMax`,
  `Papers.arxiv_1901_04845.isGreatest_sigmaLexProdFiberMax`,
  `Papers.arxiv_1901_04845.sigmaLexProdFiberMax_apply_eq`,
  `Papers.arxiv_1901_04845.sigmaLexProdSemiGrundy`,
  `Papers.arxiv_1901_04845.sigmaLexProdSemiGrundy_apply`,
  `Papers.arxiv_1901_04845.sigmaLexProdSemiGrundy_of_eq_zero`,
  `Papers.arxiv_1901_04845.isGreatest_range_sigmaLexProdSemiGrundy`,
  `Papers.arxiv_1901_04845.sSup_range_sigmaLexProdSemiGrundy`,
  `Papers.arxiv_1901_04845.IsTightSemiGrundy.isSemiGrundy_sigmaLexProdSemiGrundy`,
  `Papers.arxiv_1901_04845.IsTightSemiGrundy.isTightSemiGrundy_sigmaLexProdSemiGrundy`,
  `Papers.arxiv_1901_04845.IsTightSemiGrundy.exists_isTightSemiGrundy_sigmaLexProd_sSup_eq`,
  `Papers.arxiv_1901_04845.IsTightSemiGrundy.exists_isSemiGrundy_sigmaLexProd_sSup_eq`
- `Papers.arxiv_1901_04845.IsOriented.sigmaLexProd`,
  `Papers.arxiv_1901_04845.IsKernelSet.of_sigmaLexProd_isSink`,
  `Papers.arxiv_1901_04845.exists_not_isSemiGrundy_sigmaLexProdSemiGrundy_of_not_tight`,
  `Papers.arxiv_1901_04845.SigmaLexProdBenchmarkFiber`,
  `Papers.arxiv_1901_04845.sigmaLexProdBenchmarkDigraph`,
  `Papers.arxiv_1901_04845.sigmaLexProdBenchmarkBaseVal`,
  `Papers.arxiv_1901_04845.sigmaLexProdBenchmarkFiberVal`,
  `Papers.arxiv_1901_04845.sigmaLexProdBenchmark_properties`

## Source correspondence

- `semigrundy-arxiv.tex` (`arXiv:1901.04845v1`, Section 4, under the standing consecutiveness
  convention of Remark 3.3, lines 415–429):
  - Theorem 4.1 (`\label{teo:1}`, lines 440–635):
    `IsKernelPerfect.exists_isSemiGrundy_sigmaLexProd`,
    `IsKernelPerfect.exists_isTightSemiGrundy_sigmaLexProd`,
    `IsKernelPerfect.exists_isTightSemiGrundy_sigmaLexProd_of_nonempty`.
  - Corollary 4.2 (`\label{teo:2}`, lines 639–652):
    `IsKernelPerfect.exists_isTightSemiGrundy_sigmaLexProd_sSup_le`,
    `IsKernelPerfect.exists_isSemiGrundy_sigmaLexProd_sSup_le`,
    `IsKernelPerfect.exists_isTightSemiGrundy_sigmaLexProd_sSup_le_sum`.
  - Theorem 4.3 (lines 654–696):
    `IsSemiGrundy.of_sigmaLexProd_fiber`,
    `IsSemiGrundy.isSemiKernel_of_sigmaLexProd`,
    `IsTightSemiGrundy.isSemiKernel_of_sigmaLexProd`,
    `exists_isSemiKernel_and_forall_exists_isSemiGrundy_of_sigmaLexProd`,
    `exists_isSemiKernel_and_forall_exists_isTightSemiGrundy_of_sigmaLexProd`.
  - Theorem 4.4 (lines 699–764):
    `sigmaLexProdFiberMax`, `isGreatest_sigmaLexProdFiberMax`,
    `sigmaLexProdFiberMax_apply_eq`, `sigmaLexProdSemiGrundy`,
    `sigmaLexProdSemiGrundy_of_eq_zero`,
    `isGreatest_range_sigmaLexProdSemiGrundy`,
    `sSup_range_sigmaLexProdSemiGrundy`,
    `IsTightSemiGrundy.isSemiGrundy_sigmaLexProdSemiGrundy`,
    `IsTightSemiGrundy.isTightSemiGrundy_sigmaLexProdSemiGrundy`,
    `IsTightSemiGrundy.exists_isTightSemiGrundy_sigmaLexProd_sSup_eq`,
    `IsTightSemiGrundy.exists_isSemiGrundy_sigmaLexProd_sSup_eq`.
-/

public section

open _root_.Digraph

namespace Papers.arxiv_1901_04845

private lemma csSup_range_eq_of_exists_of_forall_le {α : Type*} {f : α → ℕ} {m : ℕ}
    (hex : ∃ x : α, f x = m) (hle : ∀ x : α, f x ≤ m) : sSup (Set.range f) = m :=
  IsGreatest.csSup_eq ⟨hex, by rintro _ ⟨x, rfl⟩; exact hle x⟩

private lemma finset_range_succ_eq_Iic (n : ℕ) : Finset.range (n + 1) = Finset.Iic n := by
  ext k; simp only [Finset.mem_range, Finset.mem_Iic, Nat.lt_succ_iff]

/-! ### 1. Iterative Kernel-Peeling and Upper Bounds on Generalized Lexicographic Products -/

section KernelPeeling

private lemma le_finsum_sSup_add_card_of_fiber_ne {V : Type*} [Finite V] {W : V → Type*}
    [∀ u, Finite (W u)] (f : ∀ u : V, W u → ℕ) (S : (Σ u : V, W u) → ℕ)
    (hne_f : ∀ ⦃u : V⦄ ⦃x y : W u⦄, S ⟨u, x⟩ ≠ S ⟨u, y⟩ → f u x ≠ f u y) {m : ℕ}
    (hcov : ∀ i ≤ m, ∃ p : Σ u : V, W u, S p = i) :
    m + 1 ≤ (∑ᶠ u : V, sSup (Set.range (f u))) + Nat.card V := by
  classical
  cases nonempty_fintype V
  let R : ∀ u : V, Finset ℕ := fun u ↦ (Set.finite_range (f u)).toFinset
  let T : Finset (Σ _ : V, ℕ) := Finset.univ.sigma R
  let φ : ℕ → Σ _ : V, ℕ := fun i ↦
    if hi : i ≤ m then ⟨(hcov i hi).choose.1, f (hcov i hi).choose.1 (hcov i hi).choose.2⟩
    else ⟨(hcov 0 (Nat.zero_le m)).choose.1, 0⟩
  have hφ_mem : ∀ i ∈ Finset.range (m + 1), φ i ∈ T := by
    intro i hi
    have hle : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [φ, hle, ↓reduceDIte, T, Finset.mem_sigma, Finset.mem_univ, true_and, R,
      Set.Finite.mem_toFinset]
    exact ⟨(hcov i hle).choose.2, rfl⟩
  have hφ_inj : Set.InjOn φ (Finset.range (m + 1)) := by
    intro i hi j hj hij
    by_contra hne
    have hle_i : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hi))
    have hle_j : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hj))
    simp only [φ, hle_i, hle_j, ↓reduceDIte] at hij
    have hSi : S (hcov i hle_i).choose = i := (hcov i hle_i).choose_spec
    have hSj : S (hcov j hle_j).choose = j := (hcov j hle_j).choose_spec
    rcases hp_i : (hcov i hle_i).choose with ⟨u_i, x_i⟩
    rcases hp_j : (hcov j hle_j).choose with ⟨u_j, x_j⟩
    rw [hp_i] at hSi hij; rw [hp_j] at hSj hij
    dsimp only at hij
    injection hij with hu hval; subst hu
    exact hne_f (by omega : S ⟨u_i, x_i⟩ ≠ S ⟨u_i, x_j⟩) hval
  have hcard_le_T : m + 1 ≤ T.card := by
    calc
      m + 1 = (Finset.range (m + 1)).card := (Finset.card_range _).symm
      _ = ((Finset.range (m + 1)).image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
      _ ≤ T.card := Finset.card_le_card fun z hz ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz; exact hφ_mem i hi
  have hR_le : ∀ u : V, (R u).card ≤ sSup (Set.range (f u)) + 1 := fun u ↦ by
    refine (Finset.card_le_card fun k hk ↦ Finset.mem_range.mpr ?_).trans_eq (Finset.card_range _)
    exact Nat.lt_succ_of_le
      (le_csSup (Set.finite_range (f u)).bddAbove ((Set.Finite.mem_toFinset _).mp hk))
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  calc
    m + 1 ≤ T.card := hcard_le_T
    _ = ∑ u : V, (R u).card := Finset.card_sigma Finset.univ R
    _ ≤ ∑ u : V, (sSup (Set.range (f u)) + 1) := Finset.sum_le_sum fun u _ ↦ hR_le u
    _ = (∑ u : V, sSup (Set.range (f u))) + Fintype.card V := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

private theorem exists_peeled_semiGrundy_sigmaLexProd {V : Type*} [Finite V] {W : V → Type*}
    [∀ u, Finite (W u)] {D : Digraph V} {α : ∀ u : V, Digraph (W u)} {f : ∀ u : V, W u → ℕ}
    (hD : IsKernelPerfect D) (hf : ∀ u : V, IsSemiGrundy (α u) (f u)) :
    ∃ S : (Σ u : V, W u) → ℕ,
      IsSemiGrundy (sigmaLexProd D α) S ∧
        (∀ ⦃k : ℕ⦄, (∃ p : Σ u : V, W u, k ≤ S p) → ∃ q : Σ u : V, W u, S q = k) ∧
        ∀ p : Σ u : V, W u, S p + 1 ≤ (∑ᶠ u : V, sSup (Set.range (f u))) + Nat.card V := by
  let P := Σ u : V, W u
  let chooseKer : Set V → Set V := fun X ↦ Subtype.val '' (hD X).choose
  have hker_sub : ∀ X : Set V, chooseKer X ⊆ X := by rintro X _ ⟨x, -, rfl⟩; exact x.2
  have hker_ind : ∀ X : Set V, IsIndepSet D (chooseKer X) := fun X ↦
    isIndepSet_induce_iff.mp (hD X).choose_spec.isIndepSet
  have hker_abs : ∀ (X : Set V) ⦃z : V⦄, z ∈ X → z ∉ chooseKer X →
      ∃ y ∈ chooseKer X, D.Adj z y := fun X z hzX hzK ↦ by
    obtain ⟨y, hy, hzy⟩ := (hD X).choose_spec.exists_adj_of_notMem
      (z := ⟨z, hzX⟩) (fun hm ↦ hzK ⟨⟨z, hzX⟩, hm, rfl⟩)
    exact ⟨y.1, ⟨y, hy, rfl⟩, induce_adj.mp hzy⟩
  have hker_ne : ∀ {X : Set V}, X.Nonempty → (chooseKer X).Nonempty := fun {X} hX ↦
    have : Nonempty X := hX.to_subtype
    (hD X).choose_spec.nonempty.image Subtype.val
  let remBase : Set P → Set V := fun A ↦ {u : V | ∃ w : W u, ⟨u, w⟩ ∉ A}
  let minVal : Set P → V → ℕ := fun A u ↦ sInf (f u '' {w : W u | ⟨u, w⟩ ∉ A})
  let stepLayer : Set P → Set P := fun A ↦
    {p : P | p ∉ A ∧ p.1 ∈ chooseKer (remBase A) ∧ f p.1 p.2 = minVal A p.1}
  let peeled : ℕ → Set P := Nat.rec ∅ fun _ A ↦ A ∪ stepLayer A
  let layer : ℕ → Set P := fun i ↦ stepLayer (peeled i)
  have hpeeled_succ : ∀ i : ℕ, peeled (i + 1) = peeled i ∪ layer i := fun _ ↦ rfl
  have hpeeled_mono : Monotone peeled :=
    monotone_nat_of_le_succ fun i ↦ by rw [hpeeled_succ]; exact Set.subset_union_left
  have hlayer_disj : ∀ {i j : ℕ}, i ≠ j → Disjoint (layer i) (layer j) := by
    have hlt : ∀ {i j : ℕ}, i < j → Disjoint (layer i) (layer j) := fun {i j} hij ↦
      Set.disjoint_left.mpr fun p hpi hpj ↦
        hpj.1 (hpeeled_mono (Nat.succ_le_of_lt hij) (.inr hpi))
    exact fun {i j} hne ↦ (lt_or_gt_of_ne hne).elim hlt fun hgt ↦ (hlt hgt).symm
  have hex_mem_layer_of_ker : ∀ {i : ℕ} {y : V}, y ∈ chooseKer (remBase (peeled i)) →
      ∃ w : W y, ⟨y, w⟩ ∈ layer i := fun {i y} hy ↦ by
    obtain ⟨w₀, hw₀⟩ := hker_sub (remBase (peeled i)) hy
    obtain ⟨w, hw_unp, hfw⟩ := Nat.sInf_mem (s := f y '' {w : W y | ⟨y, w⟩ ∉ peeled i})
      ⟨f y w₀, w₀, hw₀, rfl⟩
    exact ⟨w, hw_unp, hy, hfw⟩
  have hlayer_ne_of_notMem : ∀ {i : ℕ} {p : P}, p ∉ peeled i → (layer i).Nonempty :=
    fun {i p} hp ↦ by
      obtain ⟨y, hy⟩ := hker_ne (X := remBase (peeled i)) ⟨p.1, p.2, hp⟩
      obtain ⟨w, hw⟩ := hex_mem_layer_of_ker hy
      exact ⟨⟨y, w⟩, hw⟩
  have hunpeeled_card : ∀ n : ℕ, Set.univ \ peeled n = ∅ ∨
      (Set.univ \ peeled n).ncard + n ≤ (Set.univ : Set P).ncard := by
    intro n; induction n with
    | zero => exact .inr (by change (Set.univ \ ∅).ncard + 0 ≤ _; simp)
    | succ n ih =>
      rcases ih with hemp | hle
      · refine .inl (Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_)
        have hp' : p ∈ Set.univ \ peeled n := ⟨trivial, fun hpn ↦ hp.2 (.inl hpn)⟩
        rw [hemp] at hp'; exact hp'
      · rcases (Set.univ \ peeled n).eq_empty_or_nonempty with hemp | ⟨p₀, hp₀⟩
        · refine .inl (Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_)
          have hp' : p ∈ Set.univ \ peeled n := ⟨trivial, fun hpn ↦ hp.2 (.inl hpn)⟩
          rw [hemp] at hp'; exact hp'
        · obtain ⟨q, hq⟩ := hlayer_ne_of_notMem hp₀.2
          have hssub : Set.univ \ peeled (n + 1) ⊂ Set.univ \ peeled n :=
            ⟨fun p hp ↦ ⟨trivial, fun hpn ↦ hp.2 (.inl hpn)⟩,
              fun hsub ↦ (hsub ⟨trivial, hq.1⟩).2 (.inr hq)⟩
          have hlt_c := Set.ncard_lt_ncard hssub (Set.finite_univ.subset (Set.subset_univ _))
          exact .inr (by omega)
  have hpeeled_all : ∀ p : P, p ∈ peeled ((Set.univ : Set P).ncard + 1) := fun p ↦ by
    by_contra hp
    have hemp := (hunpeeled_card ((Set.univ : Set P).ncard + 1)).resolve_right (by omega)
    have hmem : p ∈ Set.univ \ peeled ((Set.univ : Set P).ncard + 1) := ⟨trivial, hp⟩
    rw [hemp] at hmem; exact hmem
  have hex_lt : ∀ (n : ℕ) (p : P), p ∈ peeled n → ∃ i < n, p ∈ layer i := by
    intro n; induction n with
    | zero => intro _ hp; exact False.elim hp
    | succ n ih =>
      intro p hp; rcases hp with hpn | hpl
      · obtain ⟨i, hi, hpi⟩ := ih p hpn; exact ⟨i, Nat.lt_succ_of_lt hi, hpi⟩
      · exact ⟨n, Nat.lt_succ_self n, hpl⟩
  have hex_layer : ∀ p : P, ∃ i : ℕ, p ∈ layer i := fun p ↦
    let ⟨i, _, hpi⟩ := hex_lt ((Set.univ : Set P).ncard + 1) p (hpeeled_all p); ⟨i, hpi⟩
  let S : P → ℕ := fun p ↦ (hex_layer p).choose
  have hS_mem : ∀ p : P, p ∈ layer (S p) := fun p ↦ (hex_layer p).choose_spec
  have hS_eq_of_mem : ∀ {p : P} {k : ℕ}, p ∈ layer k → S p = k := fun {p k} hpk ↦
    Classical.byContradiction fun hne ↦ Set.disjoint_left.mp (hlayer_disj hne) (hS_mem p) hpk
  have hlt_f_of_layer_lt : ∀ {j k : ℕ} {u : V} {x y : W u},
      j < k → (⟨u, x⟩ : P) ∈ layer j → (⟨u, y⟩ : P) ∈ layer k → f u x < f u y := by
    intro j k u x y hjk hux huy; by_contra hnot
    have hmem : (⟨u, y⟩ : P) ∈ peeled (j + 1) := by
      rcases Classical.em ((⟨u, y⟩ : P) ∈ peeled j) with huy_j | huy_j
      · exact .inl huy_j
      · exact .inr ⟨huy_j, hux.2.1,
          le_antisymm ((le_of_not_gt hnot).trans_eq hux.2.2) (Nat.sInf_le ⟨y, huy_j, rfl⟩)⟩
    exact huy.1 (hpeeled_mono (Nat.succ_le_of_lt hjk) hmem)
  have hmem_layer_of_eq_f : ∀ {k : ℕ} {u : V} {x z : W u},
      (⟨u, x⟩ : P) ∈ layer k → f u z = f u x → (⟨u, z⟩ : P) ∈ layer k := fun {k u x z} hux heq ↦
    ⟨fun huz ↦ let ⟨j, hjk, huz_j⟩ := hex_lt k ⟨u, z⟩ huz
      (hlt_f_of_layer_lt hjk huz_j hux).ne heq, hux.2.1, heq.trans hux.2.2⟩
  have hsemi : IsSemiGrundy (sigmaLexProd D α) S := by
    rw [isSemiGrundy_iff]; refine ⟨fun x y hxy heq ↦ ?_, fun x y hxy hlt ↦ ?_⟩
    · rcases x with ⟨u, wx⟩; rcases y with ⟨v, wy⟩
      have hx := hS_mem ⟨u, wx⟩
      have hy : (⟨v, wy⟩ : P) ∈ layer (S ⟨u, wx⟩) := heq ▸ hS_mem ⟨v, wy⟩
      by_cases huv : u = v
      · subst huv
        exact (hf u).ne_of_adj
          ((sigmaLexProd_adj_mk_self_of_not_adj α (hD.isLoopless u) wx wy).mp hxy)
          (hy.2.2.trans hx.2.2.symm)
      · exact hker_ind (remBase (peeled (S ⟨u, wx⟩))) hx.2.1 hy.2.1
          ((sigmaLexProd_adj_mk_of_ne D α huv wx wy).mp hxy)
    · rcases x with ⟨u, wx⟩; rcases y with ⟨v, wy⟩
      have hx := hS_mem ⟨u, wx⟩; have hy := hS_mem ⟨v, wy⟩
      by_cases huv : u = v
      · subst huv
        obtain ⟨wz, hyz, hfwz⟩ := (hf u).exists_adj_eq_of_adj_lt
          ((sigmaLexProd_adj_mk_self_of_not_adj α (hD.isLoopless u) wx wy).mp hxy)
          (hlt_f_of_layer_lt hlt hx hy)
        exact ⟨⟨u, wz⟩, (sigmaLexProd_adj D α _ _).mpr (.inl ⟨rfl, hyz⟩),
          hS_eq_of_mem (hmem_layer_of_eq_f hx hfwz)⟩
      · have hadjD : D.Adj u v := (sigmaLexProd_adj_mk_of_ne D α huv wx wy).mp hxy
        have hv_rem : v ∈ remBase (peeled (S ⟨u, wx⟩)) :=
          ⟨wy, fun hp ↦ hy.1 (hpeeled_mono (le_of_lt hlt) hp)⟩
        obtain ⟨w, hw_ker, hvw⟩ := hker_abs (remBase (peeled (S ⟨u, wx⟩))) hv_rem
          (fun hv_ker ↦ hker_ind _ hx.2.1 hv_ker hadjD)
        obtain ⟨wz, hwz⟩ := hex_mem_layer_of_ker hw_ker
        exact ⟨⟨w, wz⟩, (sigmaLexProd_adj D α _ _).mpr (.inr hvw), hS_eq_of_mem hwz⟩
  have hcontig : ∀ ⦃k : ℕ⦄, (∃ p : P, k ≤ S p) → ∃ q : P, S q = k := fun {k} ⟨p, hkp⟩ ↦ by
    obtain ⟨q, hq⟩ := hlayer_ne_of_notMem (p := p) (fun hp ↦ (hS_mem p).1 (hpeeled_mono hkp hp))
    exact ⟨q, hS_eq_of_mem hq⟩
  refine ⟨S, hsemi, hcontig, fun p₀ ↦ le_finsum_sSup_add_card_of_fiber_ne f S ?_ ?_⟩
  · intro u x y hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hlt_f_of_layer_lt hlt (hS_mem ⟨u, x⟩) (hS_mem ⟨u, y⟩)).ne
    · exact (hlt_f_of_layer_lt hgt (hS_mem ⟨u, y⟩) (hS_mem ⟨u, x⟩)).ne'
  · exact fun i hi ↦ hcontig ⟨p₀, hi⟩

/-- If `D` is a finite kernel-perfect digraph and every finite fiber digraph `α v` (`v : V`) admits
a semi-Grundy function, then the generalized lexicographic product `sigmaLexProd D α` admits a
semi-Grundy function. -/
theorem IsKernelPerfect.exists_isSemiGrundy_sigmaLexProd {V : Type*} [Finite V] {W : V → Type*}
    [∀ v, Finite (W v)] {D : Digraph V} {α : ∀ v : V, Digraph (W v)} (hD : IsKernelPerfect D)
    (hα : ∀ v : V, ∃ f : W v → ℕ, IsSemiGrundy (α v) f) :
    ∃ S : (Σ v : V, W v) → ℕ, IsSemiGrundy (sigmaLexProd D α) S := by
  obtain ⟨S, hS, -, -⟩ :=
    exists_peeled_semiGrundy_sigmaLexProd hD (fun v ↦ (hα v).choose_spec)
  exact ⟨S, hS⟩

/-- If `D` is a finite kernel-perfect digraph, every finite fiber digraph `α v` (`v : V`) admits a
semi-Grundy function, and `Σ v : V, W v` is nonempty, then `sigmaLexProd D α` admits a tight
semi-Grundy function. -/
theorem IsKernelPerfect.exists_isTightSemiGrundy_sigmaLexProd {V : Type*} [Finite V]
    {W : V → Type*} [∀ v, Finite (W v)] [Nonempty (Σ v : V, W v)] {D : Digraph V}
    {α : ∀ v : V, Digraph (W v)} (hD : IsKernelPerfect D)
    (hα : ∀ v : V, ∃ f : W v → ℕ, IsSemiGrundy (α v) f) :
    ∃ S : (Σ v : V, W v) → ℕ, IsTightSemiGrundy (sigmaLexProd D α) S := by
  obtain ⟨S, hS, hcontig, -⟩ :=
    exists_peeled_semiGrundy_sigmaLexProd hD (fun v ↦ (hα v).choose_spec)
  exact ⟨S, hS, hcontig ⟨Classical.arbitrary _, Nat.zero_le _⟩, fun p _ hk ↦ hcontig ⟨p, hk⟩⟩

/-- If `D` is a finite nonempty kernel-perfect digraph and every finite nonempty fiber digraph
`α v` (`v : V`) admits a semi-Grundy function, then `sigmaLexProd D α` admits a tight semi-Grundy
function. -/
theorem IsKernelPerfect.exists_isTightSemiGrundy_sigmaLexProd_of_nonempty {V : Type*} [Finite V]
    [Nonempty V] {W : V → Type*} [∀ v, Finite (W v)] [∀ v, Nonempty (W v)] {D : Digraph V}
    {α : ∀ v : V, Digraph (W v)} (hD : IsKernelPerfect D)
    (hα : ∀ v : V, ∃ f : W v → ℕ, IsSemiGrundy (α v) f) :
    ∃ S : (Σ v : V, W v) → ℕ, IsTightSemiGrundy (sigmaLexProd D α) S :=
  have : Nonempty (Σ v : V, W v) := ⟨⟨Classical.arbitrary V, Classical.arbitrary _⟩⟩
  IsKernelPerfect.exists_isTightSemiGrundy_sigmaLexProd hD hα

/-- If `D` is a finite nonempty kernel-perfect digraph and each finite nonempty fiber `α u` has a
semi-Grundy function `f u`, then `sigmaLexProd D α` possesses a tight semi-Grundy function `S`
satisfying `sSup (Set.range S) + 1 ≤ (∑ᶠ u : V, sSup (Set.range (f u))) + Nat.card V` and
`sSup (Set.range S) ≤ (∑ᶠ u : V, sSup (Set.range (f u))) + Nat.card V - 1`. -/
theorem IsKernelPerfect.exists_isTightSemiGrundy_sigmaLexProd_sSup_le {V : Type*} [Finite V]
    [Nonempty V] {W : V → Type*} [∀ u, Finite (W u)] [∀ u, Nonempty (W u)] {D : Digraph V}
    {α : ∀ u : V, Digraph (W u)} {f : ∀ u : V, W u → ℕ} (hD : IsKernelPerfect D)
    (hf : ∀ u : V, IsSemiGrundy (α u) (f u)) :
    ∃ S : (Σ u : V, W u) → ℕ,
      IsTightSemiGrundy (sigmaLexProd D α) S ∧
        sSup (Set.range S) + 1 ≤ (∑ᶠ u : V, sSup (Set.range (f u))) + Nat.card V ∧
        sSup (Set.range S) ≤ (∑ᶠ u : V, sSup (Set.range (f u))) + Nat.card V - 1 := by
  have : Nonempty (Σ u : V, W u) := ⟨⟨Classical.arbitrary V, Classical.arbitrary _⟩⟩
  obtain ⟨S, hS, hcontig, hbound⟩ := exists_peeled_semiGrundy_sigmaLexProd hD hf
  obtain ⟨p_max, hp_max⟩ :=
    Nat.sSup_mem (Set.range_nonempty S) (Set.finite_range S).bddAbove
  have hle : sSup (Set.range S) + 1 ≤ (∑ᶠ u : V, sSup (Set.range (f u))) + Nat.card V :=
    hp_max ▸ hbound p_max
  exact ⟨S, ⟨hS, hcontig ⟨p_max, Nat.zero_le _⟩, fun p _ hk ↦ hcontig ⟨p, hk⟩⟩, hle, by omega⟩

/-- If `D` is a finite nonempty kernel-perfect digraph and each finite nonempty fiber `α u` has a
semi-Grundy function `f u`, then `sigmaLexProd D α` possesses a semi-Grundy function `S` satisfying
`sSup (Set.range S) ≤ (∑ᶠ u : V, sSup (Set.range (f u))) + Nat.card V - 1`. -/
theorem IsKernelPerfect.exists_isSemiGrundy_sigmaLexProd_sSup_le {V : Type*} [Finite V]
    [Nonempty V] {W : V → Type*} [∀ u, Finite (W u)] [∀ u, Nonempty (W u)] {D : Digraph V}
    {α : ∀ u : V, Digraph (W u)} {f : ∀ u : V, W u → ℕ} (hD : IsKernelPerfect D)
    (hf : ∀ u : V, IsSemiGrundy (α u) (f u)) :
    ∃ S : (Σ u : V, W u) → ℕ,
      IsSemiGrundy (sigmaLexProd D α) S ∧
        sSup (Set.range S) ≤ (∑ᶠ u : V, sSup (Set.range (f u))) + Nat.card V - 1 := by
  obtain ⟨S, hS, -, hle⟩ :=
    IsKernelPerfect.exists_isTightSemiGrundy_sigmaLexProd_sSup_le hD hf
  exact ⟨S, hS.isSemiGrundy, hle⟩

/-- `Fintype`-indexed specialization of `exists_isTightSemiGrundy_sigmaLexProd_sSup_le`, bounding
the maximum value of `S` by `(∑ u : V, sSup (Set.range (f u))) + Fintype.card V - 1`. -/
theorem IsKernelPerfect.exists_isTightSemiGrundy_sigmaLexProd_sSup_le_sum {V : Type*} [Fintype V]
    [Nonempty V] {W : V → Type*} [∀ u, Finite (W u)] [∀ u, Nonempty (W u)] {D : Digraph V}
    {α : ∀ u : V, Digraph (W u)} {f : ∀ u : V, W u → ℕ} (hD : IsKernelPerfect D)
    (hf : ∀ u : V, IsSemiGrundy (α u) (f u)) :
    ∃ S : (Σ u : V, W u) → ℕ,
      IsTightSemiGrundy (sigmaLexProd D α) S ∧
        sSup (Set.range S) + 1 ≤ (∑ u : V, sSup (Set.range (f u))) + Fintype.card V ∧
        sSup (Set.range S) ≤ (∑ u : V, sSup (Set.range (f u))) + Fintype.card V - 1 := by
  obtain ⟨S, hS, hle₁, hle₂⟩ :=
    IsKernelPerfect.exists_isTightSemiGrundy_sigmaLexProd_sSup_le hD hf
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] at hle₁ hle₂
  exact ⟨S, hS, hle₁, hle₂⟩

end KernelPeeling

/-! ### 2. Necessary Conditions: Base Semi-Kernel and Fiber Semi-Grundy Functions -/

section NecessaryConditions

/-- Restricting any semi-Grundy function `S` on `sigmaLexProd D α` to the fiber over a base vertex
`v : V` yields a semi-Grundy function `x ↦ S ⟨v, x⟩` on `α v`. -/
theorem IsSemiGrundy.of_sigmaLexProd_fiber {V : Type*} {W : V → Type*} {D : Digraph V}
    {α : ∀ v : V, Digraph (W v)} {S : (Σ v : V, W v) → ℕ}
    (hS : IsSemiGrundy (sigmaLexProd D α) S) (v : V) :
    IsSemiGrundy (α v) (fun x ↦ S ⟨v, x⟩) := by
  rw [isSemiGrundy_iff]
  refine ⟨fun x y hxy ↦ hS.ne_of_adj ((sigmaLexProd_adj_mk_self D α v x y).mpr (.inl hxy)),
    fun x y hxy hlt ↦ ?_⟩
  have hadj : (sigmaLexProd D α).Adj ⟨v, x⟩ ⟨v, y⟩ :=
    (sigmaLexProd_adj_mk_self D α v x y).mpr (.inl hxy)
  obtain ⟨⟨w, z⟩, hyz, hSz⟩ := hS.exists_adj_eq_of_adj_lt hadj hlt
  by_cases hvw : v = w
  · subst hvw
    have hv_noloop : ¬ D.Adj v v := fun hvv ↦
      hS.isLoopless ⟨v, x⟩ ((sigmaLexProd_adj_mk_self D α v x x).mpr (.inr hvv))
    exact ⟨z, (sigmaLexProd_adj_mk_self_of_not_adj α hv_noloop y z).mp hyz, hSz⟩
  · have hadjD : D.Adj v w := (sigmaLexProd_adj_mk_of_ne D α hvw y z).mp hyz
    exact False.elim
      (hS.ne_of_adj ((sigmaLexProd_adj_mk_of_ne D α hvw x z).mpr hadjD) hSz)

/-- On nonempty base and fiber vertex types, the set of base vertices whose fibers intersect the
minimum-value fiber `{p | S p = sInf (Set.range S)}` of any semi-Grundy function `S` on
`sigmaLexProd D α` is a semi-kernel of `D`. -/
theorem IsSemiGrundy.isSemiKernel_of_sigmaLexProd {V : Type*} [Nonempty V] {W : V → Type*}
    [∀ v, Nonempty (W v)] {D : Digraph V} {α : ∀ v : V, Digraph (W v)}
    {S : (Σ v : V, W v) → ℕ} (hS : IsSemiGrundy (sigmaLexProd D α) S) :
    IsSemiKernel D {u : V | ∃ x : W u, S ⟨u, x⟩ = sInf (Set.range S)} := by
  have : Nonempty (Σ v : V, W v) := ⟨⟨Classical.arbitrary V, Classical.arbitrary _⟩⟩
  let A : Set V := {u : V | ∃ x : W u, S ⟨u, x⟩ = sInf (Set.range S)}
  obtain ⟨⟨u₀, x₀⟩, hx₀⟩ := Nat.sInf_mem (Set.range_nonempty S)
  have hA_ind : IsIndepSet D A := fun u ⟨x, hx⟩ v ⟨w, hw⟩ huv ↦
    hS.ne_of_adj ((sigmaLexProd_adj D α ⟨u, x⟩ ⟨v, w⟩).mpr (.inr huv)) (hw.trans hx.symm)
  rw [isSemiKernel_iff]
  refine ⟨⟨u₀, x₀, hx₀⟩, hA_ind, fun u ⟨x, hx⟩ w huw ↦ ?_⟩
  let y : W w := Classical.arbitrary (W w)
  have hadj : (sigmaLexProd D α).Adj ⟨u, x⟩ ⟨w, y⟩ :=
    (sigmaLexProd_adj D α ⟨u, x⟩ ⟨w, y⟩).mpr (.inr huw)
  have hlt : S ⟨u, x⟩ < S ⟨w, y⟩ :=
    lt_of_le_of_ne (hx.symm ▸ Nat.sInf_le ⟨⟨w, y⟩, rfl⟩) (hS.ne_of_adj hadj).symm
  obtain ⟨⟨v, vz⟩, hyz, hSvz⟩ := hS.exists_adj_eq_of_adj_lt hadj hlt
  have hvA : v ∈ A := ⟨vz, hSvz.trans hx⟩
  have hwv : w ≠ v := fun heq ↦ hA_ind ⟨x, hx⟩ (heq ▸ hvA) huw
  exact ⟨v, hvA, (sigmaLexProd_adj_mk_of_ne D α hwv y vz).mp hyz⟩

/-- When every fiber `W v` is nonempty, the set of base vertices whose fibers intersect the zero
fiber `{p | S p = 0}` of any tight semi-Grundy function `S` on `sigmaLexProd D α` is a semi-kernel
of `D`. -/
theorem IsTightSemiGrundy.isSemiKernel_of_sigmaLexProd {V : Type*} {W : V → Type*}
    [∀ v, Nonempty (W v)] {D : Digraph V} {α : ∀ v : V, Digraph (W v)}
    {S : (Σ v : V, W v) → ℕ} (hS : IsTightSemiGrundy (sigmaLexProd D α) S) :
    IsSemiKernel D {u : V | ∃ x : W u, S ⟨u, x⟩ = 0} := by
  obtain ⟨p₀, hp₀⟩ := hS.zero_mem_range
  have : Nonempty V := ⟨p₀.1⟩
  have hmin : sInf (Set.range S) = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨p₀, hp₀⟩)
  simpa only [hmin] using hS.isSemiGrundy.isSemiKernel_of_sigmaLexProd

/-- On nonempty base and fiber vertex types, if `sigmaLexProd D α` admits a semi-Grundy function,
then `D` possesses a semi-kernel and each fiber digraph `α v` admits a semi-Grundy function. -/
theorem exists_isSemiKernel_and_forall_exists_isSemiGrundy_of_sigmaLexProd {V : Type*}
    [Nonempty V] {W : V → Type*} [∀ v, Nonempty (W v)] {D : Digraph V}
    {α : ∀ v : V, Digraph (W v)}
    (h : ∃ S : (Σ v : V, W v) → ℕ, IsSemiGrundy (sigmaLexProd D α) S) :
    (∃ A : Set V, IsSemiKernel D A) ∧ ∀ v : V, ∃ s : W v → ℕ, IsSemiGrundy (α v) s := by
  obtain ⟨S, hS⟩ := h
  exact ⟨⟨_, hS.isSemiKernel_of_sigmaLexProd⟩, fun v ↦ ⟨_, hS.of_sigmaLexProd_fiber v⟩⟩

/-- On a nonempty base type and finite nonempty fiber vertex types, if `sigmaLexProd D α` admits a
semi-Grundy function, then `D` possesses a semi-kernel and each fiber digraph `α v` admits a tight
semi-Grundy function. -/
theorem exists_isSemiKernel_and_forall_exists_isTightSemiGrundy_of_sigmaLexProd {V : Type*}
    [Nonempty V] {W : V → Type*} [∀ v, Finite (W v)] [∀ v, Nonempty (W v)] {D : Digraph V}
    {α : ∀ v : V, Digraph (W v)}
    (h : ∃ S : (Σ v : V, W v) → ℕ, IsSemiGrundy (sigmaLexProd D α) S) :
    (∃ A : Set V, IsSemiKernel D A) ∧ ∀ v : V, ∃ s : W v → ℕ, IsTightSemiGrundy (α v) s := by
  obtain ⟨S, hS⟩ := h
  exact ⟨⟨_, hS.isSemiKernel_of_sigmaLexProd⟩,
    fun v ↦ ⟨_, (hS.of_sigmaLexProd_fiber v).isTightSemiGrundy_normalizeSemiGrundy⟩⟩

end NecessaryConditions

/-! ### 3. Closed-Form Valuation and Exact Maximum under Level-Uniform Fiber Maxima -/

section UniformFiberMaxima

/-- Maximum fiber value attained by `s v` across all base vertices `v : V` in the level fiber
`f ⁻¹' {i}`. -/
@[expose] noncomputable def sigmaLexProdFiberMax {V : Type*} {W : V → Type*} (f : V → ℕ)
    (s : ∀ u : V, W u → ℕ) (i : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ v : V, f v = i ∧ k ∈ Set.range (s v)}

/-- Definitional unfolding of `Papers.arxiv_1901_04845.sigmaLexProdFiberMax`. -/
lemma sigmaLexProdFiberMax_def {V : Type*} {W : V → Type*} (f : V → ℕ)
    (s : ∀ u : V, W u → ℕ) (i : ℕ) :
    sigmaLexProdFiberMax f s i = sSup {k : ℕ | ∃ v : V, f v = i ∧ k ∈ Set.range (s v)} := rfl

/-- When `V` and all fibers `W u` are finite, each fiber `W u` is nonempty, and `f` is a tight
semi-Grundy function on `D`, for every `i ≤ sSup (Set.range f)` the level-`i` fiber value set is
nonempty and attains its greatest element at `sigmaLexProdFiberMax f s i`. -/
theorem isGreatest_sigmaLexProdFiberMax {V : Type*} [Finite V] {W : V → Type*}
    [∀ u, Finite (W u)] [∀ u, Nonempty (W u)] {D : Digraph V} {f : V → ℕ}
    (hf : IsTightSemiGrundy D f) (s : ∀ u : V, W u → ℕ) {i : ℕ}
    (hi : i ≤ sSup (Set.range f)) :
    IsGreatest {k : ℕ | ∃ v : V, f v = i ∧ k ∈ Set.range (s v)}
      (sigmaLexProdFiberMax f s i) := by
  let K : Set ℕ := {k : ℕ | ∃ v : V, f v = i ∧ k ∈ Set.range (s v)}
  obtain ⟨v₀, hv₀⟩ := hf.exists_eq_of_le_sSup hi
  have hK_ne : K.Nonempty := ⟨s v₀ (Classical.arbitrary (W v₀)), v₀, hv₀, _, rfl⟩
  have hK_fin : K.Finite :=
    (Set.finite_range (fun p : Σ v : V, W v ↦ s p.1 p.2)).subset fun k ⟨v, _, w, hw⟩ ↦
      ⟨⟨v, w⟩, hw⟩
  exact ⟨Nat.sSup_mem hK_ne hK_fin.bddAbove, fun _ hk ↦ le_csSup hK_fin.bddAbove hk⟩

/-- When all fibers `W u` are finite and nonempty and `sSup (Set.range (s u))` depends only on
`f u`, `sigmaLexProdFiberMax f s (f u)` coincides with `sSup (Set.range (s u))`. -/
theorem sigmaLexProdFiberMax_apply_eq {V : Type*} {W : V → Type*} [∀ u, Finite (W u)]
    [∀ u, Nonempty (W u)] {f : V → ℕ} {s : ∀ u : V, W u → ℕ}
    (hmax : ∀ ⦃u v : V⦄, f u = f v → sSup (Set.range (s u)) = sSup (Set.range (s v)))
    (u : V) :
    sigmaLexProdFiberMax f s (f u) = sSup (Set.range (s u)) := by
  obtain ⟨x₀, hx₀⟩ := Nat.sSup_mem (Set.range_nonempty (s u)) (Set.finite_range (s u)).bddAbove
  refine IsGreatest.csSup_eq ⟨⟨u, rfl, x₀, hx₀⟩, ?_⟩
  rintro k ⟨v, hvu, x, rfl⟩
  rw [hmax hvu.symm]
  exact le_csSup (Set.finite_range (s v)).bddAbove ⟨x, rfl⟩

/-- Cumulative block semi-Grundy valuation on `Σ u : V, W u` built from a base valuation
`f : V → ℕ` and fiber valuations `s : ∀ u : V, W u → ℕ`, mapping `p = ⟨u, x⟩` to
`(∑ j ∈ Finset.range (f u), sigmaLexProdFiberMax f s j) + f u + s u x`. -/
@[expose] noncomputable def sigmaLexProdSemiGrundy {V : Type*} {W : V → Type*} (f : V → ℕ)
    (s : ∀ u : V, W u → ℕ) (p : Σ u : V, W u) : ℕ :=
  (∑ j ∈ Finset.range (f p.1), sigmaLexProdFiberMax f s j) + f p.1 + s p.1 p.2

/-- Definitional unfolding of `Papers.arxiv_1901_04845.sigmaLexProdSemiGrundy`. -/
lemma sigmaLexProdSemiGrundy_def {V : Type*} {W : V → Type*} (f : V → ℕ)
    (s : ∀ u : V, W u → ℕ) (p : Σ u : V, W u) :
    sigmaLexProdSemiGrundy f s p =
      (∑ j ∈ Finset.range (f p.1), sigmaLexProdFiberMax f s j) + f p.1 + s p.1 p.2 := rfl

/-- Evaluation of `Papers.arxiv_1901_04845.sigmaLexProdSemiGrundy` at `p`. -/
@[simp, grind =] theorem sigmaLexProdSemiGrundy_apply {V : Type*} {W : V → Type*} (f : V → ℕ)
    (s : ∀ u : V, W u → ℕ) (p : Σ u : V, W u) :
    sigmaLexProdSemiGrundy f s p =
      (∑ j ∈ Finset.range (f p.1), sigmaLexProdFiberMax f s j) + f p.1 + s p.1 p.2 := rfl

/-- On the zero fiber `f u = 0`, `sigmaLexProdSemiGrundy f s ⟨u, x⟩` reduces to `s u x`. -/
theorem sigmaLexProdSemiGrundy_of_eq_zero {V : Type*} {W : V → Type*} {f : V → ℕ}
    (s : ∀ u : V, W u → ℕ) {u : V} (hu : f u = 0) (x : W u) :
    sigmaLexProdSemiGrundy f s ⟨u, x⟩ = s u x := by simp [hu]

private lemma sigmaLexProdSemiGrundy_lt_of_lt {V : Type*} {W : V → Type*} [∀ u, Finite (W u)]
    [∀ u, Nonempty (W u)] {f : V → ℕ} {s : ∀ u : V, W u → ℕ}
    (hmax : ∀ ⦃u v : V⦄, f u = f v → sSup (Set.range (s u)) = sSup (Set.range (s v)))
    {u v : V} (hlt : f u < f v) (x : W u) (y : W v) :
    sigmaLexProdSemiGrundy f s ⟨u, x⟩ < sigmaLexProdSemiGrundy f s ⟨v, y⟩ := by
  have hsx : s u x ≤ sigmaLexProdFiberMax f s (f u) := by
    rw [sigmaLexProdFiberMax_apply_eq hmax u]
    exact le_csSup (Set.finite_range (s u)).bddAbove ⟨x, rfl⟩
  have hsum_le : ∑ j ∈ Finset.range (f u + 1), sigmaLexProdFiberMax f s j ≤
      ∑ j ∈ Finset.range (f v), sigmaLexProdFiberMax f s j :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt hlt))
  have hstep := (Finset.sum_range_succ (sigmaLexProdFiberMax f s) (f u)).symm
  simp only [sigmaLexProdSemiGrundy_apply]
  omega

/-- When `V` and all fibers `W u` are finite, each fiber `W u` is nonempty, and `f` is a tight
semi-Grundy function on `D` with level-uniform fiber maxima `hmax`, the range of
`sigmaLexProdSemiGrundy f s` attains its greatest element at
`sSup (Set.range f) + ∑ i ∈ Finset.Iic (sSup (Set.range f)), sigmaLexProdFiberMax f s i`. -/
theorem isGreatest_range_sigmaLexProdSemiGrundy {V : Type*} [Finite V]
    {W : V → Type*} [∀ u, Finite (W u)] [∀ u, Nonempty (W u)] {D : Digraph V} {f : V → ℕ}
    {s : ∀ u : V, W u → ℕ} (hf : IsTightSemiGrundy D f)
    (hmax : ∀ ⦃u v : V⦄, f u = f v → sSup (Set.range (s u)) = sSup (Set.range (s v))) :
    IsGreatest (Set.range (sigmaLexProdSemiGrundy f s))
      (sSup (Set.range f) +
        ∑ i ∈ Finset.Iic (sSup (Set.range f)), sigmaLexProdFiberMax f s i) := by
  obtain ⟨u₀, hu₀⟩ := Nat.sSup_mem ⟨0, hf.zero_mem_range⟩ (Set.finite_range f).bddAbove
  obtain ⟨x₀, hx₀⟩ :=
    Nat.sSup_mem (Set.range_nonempty (s u₀)) (Set.finite_range (s u₀)).bddAbove
  have hmn : sigmaLexProdFiberMax f s (sSup (Set.range f)) = sSup (Set.range (s u₀)) := by
    rw [← hu₀, sigmaLexProdFiberMax_apply_eq hmax u₀]
  refine ⟨⟨⟨u₀, x₀⟩, ?_⟩, ?_⟩
  · simp only [sigmaLexProdSemiGrundy_apply, hu₀, hx₀, ← hmn, ← finset_range_succ_eq_Iic,
      Finset.sum_range_succ]
    omega
  · rintro _ ⟨⟨u, x⟩, rfl⟩
    have hfu : f u ≤ sSup (Set.range f) := le_csSup (Set.finite_range f).bddAbove ⟨u, rfl⟩
    have hsx : s u x ≤ sigmaLexProdFiberMax f s (f u) := by
      rw [sigmaLexProdFiberMax_apply_eq hmax u]
      exact le_csSup (Set.finite_range (s u)).bddAbove ⟨x, rfl⟩
    have hsum_le : ∑ j ∈ Finset.range (f u + 1), sigmaLexProdFiberMax f s j ≤
        ∑ i ∈ Finset.Iic (sSup (Set.range f)), sigmaLexProdFiberMax f s i := by
      rw [← finset_range_succ_eq_Iic]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hfu 1))
    have hstep := (Finset.sum_range_succ (sigmaLexProdFiberMax f s) (f u)).symm
    simp only [sigmaLexProdSemiGrundy_apply]
    omega

/-- When `V` and all fibers `W u` are finite, each fiber `W u` is nonempty, and `f` is a tight
semi-Grundy function on `D` with level-uniform fiber maxima `hmax`, the supremum of
`sigmaLexProdSemiGrundy f s` equals
`sSup (Set.range f) + ∑ i ∈ Finset.Iic (sSup (Set.range f)), sigmaLexProdFiberMax f s i`. -/
theorem sSup_range_sigmaLexProdSemiGrundy {V : Type*} [Finite V]
    {W : V → Type*} [∀ u, Finite (W u)] [∀ u, Nonempty (W u)] {D : Digraph V} {f : V → ℕ}
    {s : ∀ u : V, W u → ℕ} (hf : IsTightSemiGrundy D f)
    (hmax : ∀ ⦃u v : V⦄, f u = f v → sSup (Set.range (s u)) = sSup (Set.range (s v))) :
    sSup (Set.range (sigmaLexProdSemiGrundy f s)) =
      sSup (Set.range f) +
        ∑ i ∈ Finset.Iic (sSup (Set.range f)), sigmaLexProdFiberMax f s i :=
  (isGreatest_range_sigmaLexProdSemiGrundy hf hmax).csSup_eq

/-- If `f` is a tight semi-Grundy function on `D` and each `s u` is a tight semi-Grundy function on
`α u` whose maximum depends only on `f u`, then `sigmaLexProdSemiGrundy f s` is a semi-Grundy
function on `sigmaLexProd D α`. -/
theorem IsTightSemiGrundy.isSemiGrundy_sigmaLexProdSemiGrundy {V : Type*}
    {W : V → Type*} [∀ u, Finite (W u)] [∀ u, Nonempty (W u)] {D : Digraph V}
    {α : ∀ u : V, Digraph (W u)} {f : V → ℕ} {s : ∀ u : V, W u → ℕ}
    (hf : IsTightSemiGrundy D f) (hs : ∀ u : V, IsTightSemiGrundy (α u) (s u))
    (hmax : ∀ ⦃u v : V⦄, f u = f v → sSup (Set.range (s u)) = sSup (Set.range (s v))) :
    IsSemiGrundy (sigmaLexProd D α) (sigmaLexProdSemiGrundy f s) := by
  rw [isSemiGrundy_iff]
  refine ⟨fun p q hpq heq ↦ ?_, fun p q hpq hlt ↦ ?_⟩
  · rcases p with ⟨u, x⟩; rcases q with ⟨v, y⟩
    by_cases huv : u = v
    · subst huv
      have hadjα : (α u).Adj x y :=
        (sigmaLexProd_adj_mk_self_of_not_adj α (hf.isSemiGrundy.isLoopless u) x y).mp hpq
      simp only [sigmaLexProdSemiGrundy_apply] at heq
      exact (hs u).isSemiGrundy.ne_of_adj hadjα (by omega)
    · have hadjD : D.Adj u v := (sigmaLexProd_adj_mk_of_ne D α huv x y).mp hpq
      rcases lt_or_gt_of_ne (hf.isSemiGrundy.ne_of_adj hadjD) with hfv_lt | hfu_lt
      · exact (sigmaLexProdSemiGrundy_lt_of_lt hmax hfv_lt y x).ne heq
      · exact (sigmaLexProdSemiGrundy_lt_of_lt hmax hfu_lt x y).ne' heq
  · rcases p with ⟨u, x⟩; rcases q with ⟨v, y⟩
    by_cases huv : u = v
    · subst huv
      have hadjα : (α u).Adj x y :=
        (sigmaLexProd_adj_mk_self_of_not_adj α (hf.isSemiGrundy.isLoopless u) x y).mp hpq
      simp only [sigmaLexProdSemiGrundy_apply] at hlt
      obtain ⟨z, hyz, hsz⟩ := (hs u).isSemiGrundy.exists_adj_eq_of_adj_lt hadjα (by omega)
      exact ⟨⟨u, z⟩, (sigmaLexProd_adj D α _ _).mpr (.inl ⟨rfl, hyz⟩), by simp [hsz]⟩
    · have hadjD : D.Adj u v := (sigmaLexProd_adj_mk_of_ne D α huv x y).mp hpq
      have hfu_lt : f u < f v := by
        rcases lt_or_gt_of_ne (hf.isSemiGrundy.ne_of_adj hadjD) with hfv_lt | hfu_lt
        · exact False.elim ((sigmaLexProdSemiGrundy_lt_of_lt hmax hfv_lt y x).not_gt hlt)
        · exact hfu_lt
      obtain ⟨w, hvw, hfw⟩ := hf.isSemiGrundy.exists_adj_eq_of_adj_lt hadjD hfu_lt
      have hsx_le : s u x ≤ sSup (Set.range (s w)) := by
        rw [← hmax hfw.symm]; exact le_csSup (Set.finite_range (s u)).bddAbove ⟨x, rfl⟩
      obtain ⟨z, hsz⟩ := (hs w).exists_eq_of_le_sSup hsx_le
      exact ⟨⟨w, z⟩, (sigmaLexProd_adj D α _ _).mpr (.inr hvw), by simp [hfw, hsz]⟩

/-- If `f` is a tight semi-Grundy function on `D` and each `s u` is a tight semi-Grundy function on
`α u` whose maximum depends only on `f u`, then `sigmaLexProdSemiGrundy f s` is a tight semi-Grundy
function on `sigmaLexProd D α`. -/
theorem IsTightSemiGrundy.isTightSemiGrundy_sigmaLexProdSemiGrundy {V : Type*} [Finite V]
    {W : V → Type*} [∀ u, Finite (W u)] [∀ u, Nonempty (W u)] {D : Digraph V}
    {α : ∀ u : V, Digraph (W u)} {f : V → ℕ} {s : ∀ u : V, W u → ℕ}
    (hf : IsTightSemiGrundy D f) (hs : ∀ u : V, IsTightSemiGrundy (α u) (s u))
    (hmax : ∀ ⦃u v : V⦄, f u = f v → sSup (Set.range (s u)) = sSup (Set.range (s v))) :
    IsTightSemiGrundy (sigmaLexProd D α) (sigmaLexProdSemiGrundy f s) := by
  rw [isTightSemiGrundy_iff_forall_le_sSup]
  refine ⟨hf.isSemiGrundy_sigmaLexProdSemiGrundy hs hmax, fun k hk ↦ ?_⟩
  rw [sSup_range_sigmaLexProdSemiGrundy hf hmax] at hk
  let m := sigmaLexProdFiberMax f s
  suffices hcov : ∀ i ≤ sSup (Set.range f),
      ∀ r ≤ i + ∑ j ∈ Finset.Iic i, m j, ∃ p : Σ u : V, W u, sigmaLexProdSemiGrundy f s p = r from
    hcov (sSup (Set.range f)) le_rfl k hk
  intro i; induction i with
  | zero =>
    intro hi r hr
    obtain ⟨u₀, hu₀⟩ := hf.exists_eq_of_le_sSup hi
    have hm₀ : m 0 = sSup (Set.range (s u₀)) := by
      change sigmaLexProdFiberMax f s 0 = _; rw [← hu₀, sigmaLexProdFiberMax_apply_eq hmax u₀]
    rw [← finset_range_succ_eq_Iic, Finset.sum_range_one, zero_add, hm₀] at hr
    obtain ⟨x₀, hx₀⟩ := (hs u₀).exists_eq_of_le_sSup hr
    exact ⟨⟨u₀, x₀⟩, by simp [hu₀, hx₀]⟩
  | succ i ih =>
    intro hi r hr
    have hsplit : i + 1 + ∑ j ∈ Finset.Iic (i + 1), m j =
        (i + ∑ j ∈ Finset.Iic i, m j) + 1 + m (i + 1) := by
      rw [← finset_range_succ_eq_Iic, ← finset_range_succ_eq_Iic, Finset.sum_range_succ]; omega
    by_cases hprev : r ≤ i + ∑ j ∈ Finset.Iic i, m j
    · exact ih (Nat.le_of_succ_le hi) r hprev
    · set base := (∑ j ∈ Finset.range (i + 1), m j) + (i + 1)
      have hbase_eq : base = (i + ∑ j ∈ Finset.Iic i, m j) + 1 := by
        dsimp [base]; rw [finset_range_succ_eq_Iic]; omega
      obtain ⟨u, hu⟩ := hf.exists_eq_of_le_sSup hi
      have hmi : m (i + 1) = sSup (Set.range (s u)) := by
        change sigmaLexProdFiberMax f s (i + 1) = _; rw [← hu, sigmaLexProdFiberMax_apply_eq hmax u]
      obtain ⟨x, hx⟩ := (hs u).exists_eq_of_le_sSup (k := r - base) (by omega)
      refine ⟨⟨u, x⟩, ?_⟩
      simp only [sigmaLexProdSemiGrundy_apply, hu, hx]
      change base + (r - base) = r; omega

/-- Under level-uniform fiber maxima on finite base and finite nonempty fiber vertex types,
`sigmaLexProd D α` possesses a tight semi-Grundy function `S` of exact maximum value
`sSup (Set.range f) + ∑ i ∈ Finset.Iic (sSup (Set.range f)), sigmaLexProdFiberMax f s i`. -/
theorem IsTightSemiGrundy.exists_isTightSemiGrundy_sigmaLexProd_sSup_eq {V : Type*} [Finite V]
    {W : V → Type*} [∀ u, Finite (W u)] [∀ u, Nonempty (W u)] {D : Digraph V}
    {α : ∀ u : V, Digraph (W u)} {f : V → ℕ} {s : ∀ u : V, W u → ℕ}
    (hf : IsTightSemiGrundy D f) (hs : ∀ u : V, IsTightSemiGrundy (α u) (s u))
    (hmax : ∀ ⦃u v : V⦄, f u = f v → sSup (Set.range (s u)) = sSup (Set.range (s v))) :
    ∃ S : (Σ u : V, W u) → ℕ,
      IsTightSemiGrundy (sigmaLexProd D α) S ∧
        sSup (Set.range S) =
          sSup (Set.range f) +
            ∑ i ∈ Finset.Iic (sSup (Set.range f)), sigmaLexProdFiberMax f s i :=
  ⟨sigmaLexProdSemiGrundy f s, hf.isTightSemiGrundy_sigmaLexProdSemiGrundy hs hmax,
    sSup_range_sigmaLexProdSemiGrundy hf hmax⟩

/-- Under level-uniform fiber maxima on finite base and finite nonempty fiber vertex types,
`sigmaLexProd D α` possesses a semi-Grundy function `S` of exact maximum value
`sSup (Set.range f) + ∑ i ∈ Finset.Iic (sSup (Set.range f)), sigmaLexProdFiberMax f s i`. -/
theorem IsTightSemiGrundy.exists_isSemiGrundy_sigmaLexProd_sSup_eq {V : Type*} [Finite V]
    {W : V → Type*} [∀ u, Finite (W u)] [∀ u, Nonempty (W u)] {D : Digraph V}
    {α : ∀ u : V, Digraph (W u)} {f : V → ℕ} {s : ∀ u : V, W u → ℕ}
    (hf : IsTightSemiGrundy D f) (hs : ∀ u : V, IsTightSemiGrundy (α u) (s u))
    (hmax : ∀ ⦃u v : V⦄, f u = f v → sSup (Set.range (s u)) = sSup (Set.range (s v))) :
    ∃ S : (Σ u : V, W u) → ℕ,
      IsSemiGrundy (sigmaLexProd D α) S ∧
        sSup (Set.range S) =
          sSup (Set.range f) +
            ∑ i ∈ Finset.Iic (sSup (Set.range f)), sigmaLexProdFiberMax f s i :=
  ⟨sigmaLexProdSemiGrundy f s, hf.isSemiGrundy_sigmaLexProdSemiGrundy hs hmax,
    sSup_range_sigmaLexProdSemiGrundy hf hmax⟩

end UniformFiberMaxima

/-! ### 4. Structural Helpers, Tightness Sharpness, and Intended-Domain Benchmark Witness -/

section BenchmarkAndSharpness

/-- Generalized lexicographic products preserve orientation (`IsOriented`). -/
theorem IsOriented.sigmaLexProd {V : Type*} {W : V → Type*} {D : Digraph V}
    {α : ∀ v : V, Digraph (W v)} (hD : D.IsOriented) (hα : ∀ v : V, (α v).IsOriented) :
    (_root_.Digraph.sigmaLexProd D α).IsOriented := by
  rw [isOriented_iff]; rintro ⟨u, x⟩ ⟨v, y⟩ hpq hqp
  by_cases huv : u = v
  · subst huv
    have hnoloop : ¬ D.Adj u u := fun huu ↦ isOriented_iff.mp hD huu huu
    exact isOriented_iff.mp (hα u)
      ((sigmaLexProd_adj_mk_self_of_not_adj α hnoloop x y).mp hpq)
      ((sigmaLexProd_adj_mk_self_of_not_adj α hnoloop y x).mp hqp)
  · exact isOriented_iff.mp hD
      ((sigmaLexProd_adj_mk_of_ne D α huv x y).mp hpq)
      ((sigmaLexProd_adj_mk_of_ne D α (Ne.symm huv) y x).mp hqp)

/-- Restricting any kernel `N` of `sigmaLexProd D α` to the fiber over a sink `v` of `D` yields a
kernel of `α v`. -/
theorem IsKernelSet.of_sigmaLexProd_isSink {V : Type*} {W : V → Type*} {D : Digraph V}
    {α : ∀ v : V, Digraph (W v)} {N : Set (Σ v : V, W v)}
    (hN : IsKernelSet (sigmaLexProd D α) N) {v : V} (hv : D.IsSink v) :
    IsKernelSet (α v) {w : W v | (⟨v, w⟩ : Σ u : V, W u) ∈ N} := by
  rw [isKernelSet_iff]
  refine ⟨isIndepSet_iff.mpr fun w₁ hw₁ w₂ hw₂ hadj ↦
      hN.isIndepSet hw₁ hw₂ ((sigmaLexProd_adj_mk_self D α v w₁ w₂).mpr (.inl hadj)),
    fun w hw ↦ ?_⟩
  obtain ⟨⟨u, y⟩, huy, hadj⟩ := hN.exists_adj_of_notMem hw
  by_cases hvu : v = u
  · subst hvu
    exact ⟨y, huy, (sigmaLexProd_adj_mk_self_of_not_adj α (isSink_iff.mp hv v) w y).mp hadj⟩
  · exact False.elim (isSink_iff.mp hv u ((sigmaLexProd_adj_mk_of_ne D α hvu w y).mp hadj))

/-- Sharpness of fiber tightness (`IsTightSemiGrundy`) in `sigmaLexProdSemiGrundy`: there exist a
finite nonempty oriented base digraph `D`, oriented fiber digraphs `α u`, a tight semi-Grundy
function `f` on `D`, and semi-Grundy functions `s u` on `α u` with uniform level maxima such that
`s 2` omits `0` and `sigmaLexProdSemiGrundy f s` fails to be a semi-Grundy function on
`sigmaLexProd D α`. -/
theorem exists_not_isSemiGrundy_sigmaLexProdSemiGrundy_of_not_tight :
    ∃ (D : Digraph (Fin 3)) (α : Fin 3 → Digraph (Fin 3)) (f : Fin 3 → ℕ)
      (s : Fin 3 → Fin 3 → ℕ),
      (sigmaLexProd D α).IsOriented ∧
        IsTightSemiGrundy D f ∧
        (∀ u : Fin 3, IsSemiGrundy (α u) (s u)) ∧
        (∀ ⦃u v : Fin 3⦄, f u = f v → sSup (Set.range (s u)) = sSup (Set.range (s v))) ∧
        0 ∉ Set.range (s 2) ∧
        ¬ IsSemiGrundy (sigmaLexProd D α) (sigmaLexProdSemiGrundy f s) := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩
  let α : Fin 3 → Digraph (Fin 3) := fun _ ↦ semiGrundyExGrundyLt
  let f : Fin 3 → ℕ := ![0, 1, 0]
  let s : Fin 3 → Fin 3 → ℕ := ![![1, 0, 2], ![1, 0, 2], ![2, 1, 2]]
  have horientD : D.IsOriented := by
    rw [isOriented_iff]; intro u v huv hvu; revert huv hvu; fin_cases u <;> fin_cases v <;> decide
  have horientEx : semiGrundyExGrundyLt.IsOriented := by
    rw [isOriented_iff]; intro u v huv hvu
    rw [semiGrundyExGrundyLt_adj] at huv hvu; revert huv hvu; fin_cases u <;> fin_cases v <;> decide
  have hf_semi : IsSemiGrundy D f := by
    rw [isSemiGrundy_iff]; refine ⟨?_, ?_⟩
    · intro u v huv; rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · intro u v huv hlt; rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨2, .inr ⟨rfl, rfl⟩, rfl⟩
      · exact False.elim (Nat.not_lt_zero _ hlt)
  have hf_sup : sSup (Set.range f) = 1 :=
    csSup_range_eq_of_exists_of_forall_le ⟨1, rfl⟩ fun u ↦ by fin_cases u <;> decide
  have hf_tight : IsTightSemiGrundy D f :=
    isTightSemiGrundy_iff_forall_le_sSup.mpr ⟨hf_semi, fun k hk ↦ by
      rw [hf_sup] at hk
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]⟩
  have hs0 : IsSemiGrundy semiGrundyExGrundyLt ![1, 0, 2] := by
    rw [isSemiGrundy_iff]; refine ⟨?_, ?_⟩
    · intro x y hxy; rw [semiGrundyExGrundyLt_adj] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · intro x y hxy hlt; rw [semiGrundyExGrundyLt_adj] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact False.elim (Nat.not_lt_zero _ hlt)
  have hs2 : IsSemiGrundy semiGrundyExGrundyLt ![2, 1, 2] := by
    rw [isSemiGrundy_iff]; refine ⟨?_, ?_⟩
    · intro x y hxy; rw [semiGrundyExGrundyLt_adj] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · intro x y hxy hlt; rw [semiGrundyExGrundyLt_adj] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact False.elim (by change 2 < 1 at hlt; omega)
  have hs_all : ∀ u : Fin 3, IsSemiGrundy (α u) (s u) := fun u ↦ by
    fin_cases u; exacts [hs0, hs0, hs2]
  have hs_sup : ∀ u : Fin 3, sSup (Set.range (s u)) = 2 := fun u ↦ by
    fin_cases u
    · exact csSup_range_eq_of_exists_of_forall_le ⟨2, rfl⟩ fun x ↦ by fin_cases x <;> decide
    · exact csSup_range_eq_of_exists_of_forall_le ⟨2, rfl⟩ fun x ↦ by fin_cases x <;> decide
    · exact csSup_range_eq_of_exists_of_forall_le ⟨0, rfl⟩ fun x ↦ by fin_cases x <;> decide
  have hmax : ∀ ⦃u v : Fin 3⦄, f u = f v → sSup (Set.range (s u)) = sSup (Set.range (s v)) :=
    fun u v _ ↦ (hs_sup u).trans (hs_sup v).symm
  have hnot0 : 0 ∉ Set.range (s 2) := by rintro ⟨x, hx⟩; revert hx; fin_cases x <;> decide
  refine ⟨D, α, f, s, IsOriented.sigmaLexProd horientD (fun _ ↦ horientEx), hf_tight, hs_all, hmax,
    hnot0, fun hS ↦ ?_⟩
  have hm0 : sigmaLexProdFiberMax f s 0 = 2 := by
    have h := sigmaLexProdFiberMax_apply_eq hmax 0; simpa [f, hs_sup 0] using h
  have hadj01 : (sigmaLexProd D α).Adj ⟨0, 1⟩ ⟨1, 1⟩ :=
    (sigmaLexProd_adj D α _ _).mpr (.inr (.inl ⟨rfl, rfl⟩))
  have hS01 : sigmaLexProdSemiGrundy f s ⟨0, 1⟩ = 0 := by simp [f, s]
  have hS11 : sigmaLexProdSemiGrundy f s ⟨1, 1⟩ = 3 := by simp [f, s, hm0]
  obtain ⟨⟨w, z⟩, hwz, hSwz⟩ :=
    hS.exists_adj_eq_of_adj_lt hadj01 (by rw [hS01, hS11]; decide)
  rw [hS01] at hSwz
  have hw2 : w = 2 := by
    by_cases h1w : (1 : Fin 3) = w
    · subst h1w
      have hadjα : semiGrundyExGrundyLt.Adj 1 z :=
        (sigmaLexProd_adj_mk_self_of_not_adj α
          (fun h11 ↦ isOriented_iff.mp horientD h11 h11) 1 z).mp hwz
      rw [semiGrundyExGrundyLt_adj] at hadjα; revert hadjα; fin_cases z <;> decide
    · rcases (sigmaLexProd_adj_mk_of_ne D α h1w 1 z).mp hwz with ⟨h10, -⟩ | ⟨-, rfl⟩
      · exact False.elim (by revert h10; decide)
      · rfl
  subst hw2
  exact hnot0 ⟨z, by simpa [f] using hSwz⟩

/-- Fiber vertex types for the `13`-vertex intended-domain benchmark over `semiGrundyExGrundyLt`:
sink `1` carries `Fin 5` and sources `0, 2` carry `ZMod 4`. -/
@[expose] def SigmaLexProdBenchmarkFiber : Fin 3 → Type
  | 0 => ZMod 4
  | 1 => Fin 5
  | 2 => ZMod 4

/-- Definitional unfolding of `Papers.arxiv_1901_04845.SigmaLexProdBenchmarkFiber`. -/
lemma sigmaLexProdBenchmarkFiber_def :
    SigmaLexProdBenchmarkFiber = fun u : Fin 3 ↦ match u with
      | 0 => ZMod 4
      | 1 => Fin 5
      | 2 => ZMod 4 := rfl

/-- Each benchmark fiber vertex type `SigmaLexProdBenchmarkFiber u` is finite. -/
instance instFiniteSigmaLexProdBenchmarkFiber (u : Fin 3) :
    Finite (SigmaLexProdBenchmarkFiber u) := by
  fin_cases u <;> dsimp [SigmaLexProdBenchmarkFiber] <;> infer_instance

/-- Each benchmark fiber vertex type `SigmaLexProdBenchmarkFiber u` is nonempty. -/
instance instNonemptySigmaLexProdBenchmarkFiber (u : Fin 3) :
    Nonempty (SigmaLexProdBenchmarkFiber u) := by
  fin_cases u <;> dsimp [SigmaLexProdBenchmarkFiber] <;> infer_instance

/-- Fiber digraph family over `semiGrundyExGrundyLt` placing `semiGrundyExNoKernel` over the sink
`1` and `directedCycleZModFour` over the sources `0` and `2`. -/
@[expose] def sigmaLexProdBenchmarkDigraph : ∀ u : Fin 3, Digraph (SigmaLexProdBenchmarkFiber u)
  | 0 => directedCycleZModFour
  | 1 => semiGrundyExNoKernel
  | 2 => directedCycleZModFour

/-- Definitional unfolding of `Papers.arxiv_1901_04845.sigmaLexProdBenchmarkDigraph`. -/
lemma sigmaLexProdBenchmarkDigraph_def :
    sigmaLexProdBenchmarkDigraph =
      fun u : Fin 3 ↦ match u with
        | 0 => directedCycleZModFour
        | 1 => semiGrundyExNoKernel
        | 2 => directedCycleZModFour := rfl

/-- Base Grundy (and tight semi-Grundy) valuation `![1, 0, 1]` on `semiGrundyExGrundyLt`. -/
@[expose] def sigmaLexProdBenchmarkBaseVal : Fin 3 → ℕ := ![1, 0, 1]

/-- Definitional unfolding of `Papers.arxiv_1901_04845.sigmaLexProdBenchmarkBaseVal`. -/
lemma sigmaLexProdBenchmarkBaseVal_def : sigmaLexProdBenchmarkBaseVal = ![1, 0, 1] := rfl

/-- Fiber tight semi-Grundy valuations on `sigmaLexProdBenchmarkDigraph`: distinct parity Grundy
functions of maximum `1` over `0` and `2`, and `![0, 1, 3, 2, 1]` of maximum `3` over `1`. -/
@[expose] def sigmaLexProdBenchmarkFiberVal : ∀ u : Fin 3, SigmaLexProdBenchmarkFiber u → ℕ
  | 0 => fun x : ZMod 4 ↦ x.val % 2
  | 1 => ![0, 1, 3, 2, 1]
  | 2 => fun x : ZMod 4 ↦ (x.val + 1) % 2

/-- Definitional unfolding of `Papers.arxiv_1901_04845.sigmaLexProdBenchmarkFiberVal`. -/
lemma sigmaLexProdBenchmarkFiberVal_def :
    sigmaLexProdBenchmarkFiberVal =
      fun u : Fin 3 ↦ match u with
        | 0 => fun x : ZMod 4 ↦ x.val % 2
        | 1 => ![0, 1, 3, 2, 1]
        | 2 => fun x : ZMod 4 ↦ (x.val + 1) % 2 := rfl

/-- Non-degenerate intended-domain benchmark for generalized lexicographic products:
`sigmaLexProd semiGrundyExGrundyLt sigmaLexProdBenchmarkDigraph` is oriented, possesses neither a
kernel nor a Grundy function, jointly satisfies the kernel-perfection, tight semi-Grundy, and
level-uniform fiber-maximum hypotheses, and carries the tight semi-Grundy valuation
`sigmaLexProdSemiGrundy sigmaLexProdBenchmarkBaseVal sigmaLexProdBenchmarkFiberVal` of exact
maximum value `5` alongside its projected base semi-kernel. -/
theorem sigmaLexProdBenchmark_properties :
    let D := semiGrundyExGrundyLt
    let α := sigmaLexProdBenchmarkDigraph
    let f := sigmaLexProdBenchmarkBaseVal
    let s := sigmaLexProdBenchmarkFiberVal
    (sigmaLexProd D α).IsOriented ∧
      (¬ ∃ N : Set (Σ u : Fin 3, SigmaLexProdBenchmarkFiber u),
        IsKernelSet (sigmaLexProd D α) N) ∧
      (¬ ∃ g : (Σ u : Fin 3, SigmaLexProdBenchmarkFiber u) → ℕ,
        IsGrundy (sigmaLexProd D α) g) ∧
      IsKernelPerfect D ∧
      IsTightSemiGrundy D f ∧
      (∀ u : Fin 3, IsTightSemiGrundy (α u) (s u)) ∧
      (∀ ⦃u v : Fin 3⦄, f u = f v → sSup (Set.range (s u)) = sSup (Set.range (s v))) ∧
      IsTightSemiGrundy (sigmaLexProd D α) (sigmaLexProdSemiGrundy f s) ∧
      IsSemiKernel D {u : Fin 3 | ∃ x, sigmaLexProdSemiGrundy f s ⟨u, x⟩ = 0} ∧
      sSup (Set.range (sigmaLexProdSemiGrundy f s)) = 5 := by
  let D := semiGrundyExGrundyLt
  let α := sigmaLexProdBenchmarkDigraph
  let f := sigmaLexProdBenchmarkBaseVal
  let s := sigmaLexProdBenchmarkFiberVal
  have hD_loop : D.IsLoopless := fun u hu ↦ by
    rw [semiGrundyExGrundyLt_adj] at hu; revert hu; fin_cases u <;> decide
  have hD_trans : IsTrans (Fin 3) D.Adj := ⟨fun u v w huv hvw ↦ by
    rw [semiGrundyExGrundyLt_adj] at huv hvw ⊢
    revert huv hvw; fin_cases u <;> fin_cases v <;> fin_cases w <;> decide⟩
  have hD_acyc : D.IsAcyclic := isAcyclic_of_isLoopless_isTrans hD_loop hD_trans
  have horientZ4 : directedCycleZModFour.IsOriented := by
    rw [isOriented_iff]; intro x y hxy hyx; rw [directedCycleZModFour_adj] at hxy hyx
    have htwo : (2 : ZMod 4) = 0 := by
      have hx : x + (2 : ZMod 4) = x :=
        calc x + 2 = x + 1 + 1 := by ring
          _ = y + 1 := by rw [← hxy]
          _ = x := hyx.symm
      simpa using congrArg (-x + ·) hx
    exact absurd htwo (by decide)
  have horientα : ∀ u : Fin 3, (α u).IsOriented := fun u ↦ by
    fin_cases u; exacts [horientZ4, isOriented_semiGrundyExNoKernel, horientZ4]
  have hsink1 : D.IsSink 1 := isSink_iff.mpr fun y hy ↦ by
    rw [semiGrundyExGrundyLt_adj] at hy; revert hy; fin_cases y <;> decide
  have hno_ker : ¬ ∃ N : Set (Σ u : Fin 3, SigmaLexProdBenchmarkFiber u),
      IsKernelSet (sigmaLexProd D α) N := fun ⟨N, hN⟩ ↦
    not_exists_isKernelSet_semiGrundyExNoKernel
      ⟨_, IsKernelSet.of_sigmaLexProd_isSink hN hsink1⟩
  have hf_grundy : IsGrundy D f := by
    rw [isGrundy_iff]; refine ⟨?_, fun u k hk ↦ ?_⟩
    · intro x y hxy; rw [semiGrundyExGrundyLt_adj] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · fin_cases u
      · change k < 1 at hk; obtain rfl : k = 0 := by omega
        exact ⟨1, by simp [D], rfl⟩
      · exact False.elim (Nat.not_lt_zero k hk)
      · change k < 1 at hk; obtain rfl : k = 0 := by omega
        exact ⟨1, by simp [D], rfl⟩
  have hf_tight : IsTightSemiGrundy D f := IsGrundy.isTightSemiGrundy hf_grundy
  have hs_tight : ∀ u : Fin 3, IsTightSemiGrundy (α u) (s u) := fun u ↦ by
    fin_cases u
    · exact IsGrundy.isTightSemiGrundy isGrundy_directedCycleZModFour_mod_two
    · exact isTightSemiGrundy_semiGrundyExNoKernel
    · exact IsGrundy.isTightSemiGrundy isGrundy_directedCycleZModFour_succ_mod_two
  have hs0_sup : sSup (Set.range (s 0)) = 1 :=
    csSup_range_eq_of_exists_of_forall_le (f := fun x : ZMod 4 ↦ x.val % 2) ⟨1, rfl⟩ fun x ↦ by
      fin_cases x <;> decide
  have hs1_sup : sSup (Set.range (s 1)) = 3 :=
    csSup_range_eq_of_exists_of_forall_le (f := ![0, 1, 3, 2, 1]) ⟨2, rfl⟩ fun x ↦ by
      fin_cases x <;> decide
  have hs2_sup : sSup (Set.range (s 2)) = 1 :=
    csSup_range_eq_of_exists_of_forall_le (f := fun x : ZMod 4 ↦ (x.val + 1) % 2) ⟨0, rfl⟩
      fun x ↦ by fin_cases x <;> decide
  have hmax : ∀ ⦃u v : Fin 3⦄, f u = f v → sSup (Set.range (s u)) = sSup (Set.range (s v)) := by
    intro u v huv; fin_cases u <;> fin_cases v <;>
      first | rfl | exact hs0_sup.trans hs2_sup.symm | exact hs2_sup.trans hs0_sup.symm |
        exact False.elim (by revert huv; decide)
  have hf_sup : sSup (Set.range f) = 1 :=
    csSup_range_eq_of_exists_of_forall_le ⟨0, rfl⟩ fun u : Fin 3 ↦ by fin_cases u <;> decide
  have hm0 : sigmaLexProdFiberMax f s 0 = 3 :=
    (sigmaLexProdFiberMax_apply_eq hmax 1).trans hs1_sup
  have hm1 : sigmaLexProdFiberMax f s 1 = 1 :=
    (sigmaLexProdFiberMax_apply_eq hmax 0).trans hs0_sup
  have hS_tight : IsTightSemiGrundy (sigmaLexProd D α) (sigmaLexProdSemiGrundy f s) :=
    hf_tight.isTightSemiGrundy_sigmaLexProdSemiGrundy hs_tight hmax
  have hS_sup : sSup (Set.range (sigmaLexProdSemiGrundy f s)) = 5 := by
    rw [sSup_range_sigmaLexProdSemiGrundy hf_tight hmax, hf_sup, ← finset_range_succ_eq_Iic,
      Finset.sum_range_succ, Finset.sum_range_one, hm0, hm1]
    rfl
  exact ⟨IsOriented.sigmaLexProd hD_acyc.isOriented horientα, hno_ker,
    fun ⟨_, hg⟩ ↦ hno_ker ⟨_, hg.isKernelSet_zeroFiber⟩,
    _root_.Digraph.IsAcyclic.isKernelPerfect hD_acyc, hf_tight,
    hs_tight, hmax, hS_tight, hS_tight.isSemiKernel_of_sigmaLexProd, hS_sup⟩

end BenchmarkAndSharpness

end Papers.arxiv_1901_04845

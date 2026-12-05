module

public import PaperLib.Topology.Compactification.AlexandroffDuplicate
public import Mathlib.Topology.Order.LowerUpperTopology
public import Papers.arxiv_1907_08762.Defs

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Constructions
import Mathlib.Topology.Sequences

/-!
# $Ps$-Tychonoff Topological Spaces

This module formalizes Section 3 of Sagarmoy Bag, Ram Chandra Manna, and Sourav Kanti Patra,
"$Ps$-normal and $Ps$-Tychonoff spaces", `arXiv:1907.08762v1` (2019), establishing the basic
theory of $Ps$-Tychonoff spaces, their relation to $C$-Tychonoff, $L$-Tychonoff, and $Ps$-normal
spaces, preservation under homeomorphisms, disjoint topological sums, and arbitrary subspaces, as
well as separation examples and connections to the Alexandroff duplicate.

## Main declarations

- `Papers.arxiv_1907_08762.isPsTychonoff_of_t35Space`: every Tychonoff (`T35Space`) space is
  $Ps$-Tychonoff.
- `Papers.arxiv_1907_08762.IsLTychonoff.isCTychonoff`,
  `Papers.arxiv_1907_08762.IsPsTychonoff.isCTychonoff`: every $L$-Tychonoff or $Ps$-Tychonoff
  space is $C$-Tychonoff (Theorem 3.2).
- `Papers.arxiv_1907_08762.not_isPsTychonoff_of_isPseudocompact_of_not_t35Space`,
  `Papers.arxiv_1907_08762.not_isPsTychonoff_cofiniteReal`,
  `Papers.arxiv_1907_08762.not_isPsNormal_cofiniteReal`,
  `Papers.arxiv_1907_08762.counterexample_theorem_3_3`: sharp intended version of Theorem 3.3,
  applications to $(\mathbb{R}, \tau_{\mathrm{cofinite}})$, and a counterexample to the literal
  conclusion "$X$ is not $Ps$-normal" printed in Theorem 3.3.
- `Papers.arxiv_1907_08762.IsPsTychonoffWitness.continuous_of_frechetUrysohnSpace`: any witness
  of $Ps$-Tychonoffness on a Fréchet–Urysohn space is continuous (Theorem 3.4).
- `Papers.arxiv_1907_08762.isPsTychonoff_of_isLTychonoff_of_subset_isLindelof`: sufficient
  condition for an $L$-Tychonoff space to be $Ps$-Tychonoff (Theorem 3.5).
- `Papers.arxiv_1907_08762.isPsTychonoff_of_homeomorph`,
  `Papers.arxiv_1907_08762.isPsTychonoff_iff_of_homeomorph`: topological invariance of
  $Ps$-Tychonoffness (Theorem 3.6).
- `Papers.arxiv_1907_08762.isPsTychonoff_sigma`: additivity of $Ps$-Tychonoffness under
  arbitrary disjoint sums (Theorem 3.7).
- `Papers.arxiv_1907_08762.isPsTychonoff_of_t1Space_of_forall_isPseudocompactSet_finite`:
  $T_1$ spaces whose pseudocompact subsets are all finite are $Ps$-Tychonoff (Theorem 3.8).
- `Papers.arxiv_1907_08762.IsPsTychonoff.isPsNormal_of_frechetUrysohnSpace_of_lindelofSpace`:
  every $Ps$-Tychonoff Fréchet–Urysohn Lindelöf space is $Ps$-normal (Theorem 3.10).
- `Papers.arxiv_1907_08762.IsPsTychonoff.subtype`: $Ps$-Tychonoffness is hereditary
  (Theorem 3.13).
- `Papers.arxiv_1907_08762.isPsTychonoff_of_isPsTychonoff_alexandroffDuplicate`: hereditary
  descent from the Alexandroff duplicate $A(X)$ (`TopologicalSpace.AlexandroffDuplicate X`),
  relating to Questions 3.14 and 3.15.

## Source correspondence

- `main.tex` (Section 3, lines 185–280):
  - Tychonoff implies $Ps$-Tychonoff (`main.tex:193`): `isPsTychonoff_of_t35Space`.
  - Theorem 3.2 (`main.tex:195-197`): `IsPsTychonoff.isCTychonoff`
    (and `IsLTychonoff.isCTychonoff`).
  - Theorem 3.3 (`main.tex:199-203`): `not_isPsTychonoff_of_isPseudocompact_of_not_t35Space`,
    `not_isPsTychonoff_cofiniteReal`, `not_isPsNormal_cofiniteReal`, `counterexample_theorem_3_3`.
  - Theorem 3.4 (`main.tex:205-207`): `IsPsTychonoffWitness.continuous_of_frechetUrysohnSpace`.
  - Theorem 3.5 (`main.tex:209-211`): `isPsTychonoff_of_isLTychonoff_of_subset_isLindelof`.
  - Theorem 3.6 (`main.tex:213-215`): `isPsTychonoff_of_homeomorph`,
    `isPsTychonoff_iff_of_homeomorph`.
  - Theorem 3.7 (`main.tex:217-219`): `isPsTychonoff_sigma`.
  - Theorem 3.8 (`main.tex:221-227`):
    `isPsTychonoff_of_t1Space_of_forall_isPseudocompactSet_finite`.
  - Theorem 3.10 (`main.tex:241-247`):
    `IsPsTychonoff.isPsNormal_of_frechetUrysohnSpace_of_lindelofSpace`.
  - Theorem 3.13 (`main.tex:259-267`): `IsPsTychonoff.subtype`.
  - Alexandroff duplicate & Questions 3.14–3.15 (`main.tex:269-279`):
    `isPsTychonoff_of_isPsTychonoff_alexandroffDuplicate`.

## Formalization Notes

- Theorem 3.3 (`main.tex:200`) states: "If $X$ is Pseudocompact but not Tychonoff, then $X$ is not
  $Ps$-normal", and line 203 concludes "Therefore $\mathbb{R}$ with co-finite topology is not
  $Ps$-normal." As confirmed by line 191 ("On using the arguments of Theorems 2.1, 2.5, 2.9, 2.2,
  2.4, 2.8 closely, we get the following properties respectively"), the intended conclusion of
  Theorem 3.3 is "then $X$ is not $Ps$-Tychonoff"
  (`not_isPsTychonoff_of_isPseudocompact_of_not_t35Space`).
  The literal statement fails for any finite indiscrete space with at least two points such as
  `(Fin 2, ⊤)`, which is compact (hence pseudocompact) and normal (hence $Ps$-normal) but not
  $T_0$ (hence not Tychonoff), as verified in `counterexample_theorem_3_3`. Note that
  $(\mathbb{R}, \tau_{\mathrm{cofinite}})$ is indeed neither $Ps$-Tychonoff nor $Ps$-normal.
- Example 3.11 (`main.tex:252`) writes `\{(x,\infty): a \in \mathbb{R}\}` with a variable typo `x`
  for `a`; the intended upper topology on $\mathbb{R}$ is `Topology.WithUpper ℝ`.
- Questions 3.14 and 3.15 (`main.tex:273-279`), asking whether the Alexandroff duplicate
  $A(X)$ (`TopologicalSpace.AlexandroffDuplicate X`) inherits $Ps$-normality or $Ps$-Tychonoffness
  from $X$, remain open in the source paper and are not assumed as axioms.
-/

public section

namespace Papers.arxiv_1907_08762

open Filter Function Set Topology

universe u v w

/-! ### Basic implications: Tychonoff, $L$-Tychonoff, $Ps$-Tychonoff, and $C$-Tychonoff -/

section BasicImplications

variable {X : Type u} [TopologicalSpace X]

/-- Every Tychonoff (`T35Space`) topological space is $Ps$-Tychonoff, witnessed by the identity
map `id : X → X`. -/
theorem isPsTychonoff_of_t35Space [T35Space X] : IsPsTychonoff X :=
  ⟨X, inferInstance, id, inferInstance, Function.bijective_id,
    fun K _ ↦ isHomeomorphOn_homeomorph (Homeomorph.refl X) K⟩

/-- Every $L$-Tychonoff space is $C$-Tychonoff, since every compact subset is Lindelöf. -/
theorem IsLTychonoff.isCTychonoff (hX : IsLTychonoff X) : IsCTychonoff X := by
  obtain ⟨Y, tY, f, hT35, hbij, hlind⟩ := hX
  exact ⟨Y, tY, f, hT35, hbij, fun K hK ↦ hlind K hK.isLindelof⟩

/-- Theorem 3.2: Every $Ps$-Tychonoff space is $C$-Tychonoff, since every compact subset is
pseudocompact. -/
theorem IsPsTychonoff.isCTychonoff (hX : IsPsTychonoff X) : IsCTychonoff X := by
  obtain ⟨Y, tY, f, hT35, hbij, hps⟩ := hX
  exact ⟨Y, tY, f, hT35, hbij, fun K hK ↦ hps K (isPseudocompactSet_of_isCompact hK)⟩

end BasicImplications

/-! ### Theorem 3.3: Pseudocompact non-Tychonoff spaces and cofinite $\mathbb{R}$ -/

section Theorem3_3

private theorem t35Space_of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [T35Space Y] (e : X ≃ₜ Y) : T35Space X :=
  { toT0Space := ⟨fun _ _ hab ↦
      e.injective (Inseparable.eq (e.isInducing.inseparable_iff.mpr hab))⟩
    toCompletelyRegularSpace := e.isInducing.completelyRegularSpace }

private theorem normalSpace_of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [NormalSpace Y] (e : X ≃ₜ Y) : NormalSpace X :=
  e.isClosedEmbedding.normalSpace

/-- Theorem 3.3 (sharp intended statement): If $X$ is pseudocompact but not Tychonoff (`T35Space`),
then $X$ is not $Ps$-Tychonoff. -/
theorem not_isPsTychonoff_of_isPseudocompact_of_not_t35Space {X : Type u} [TopologicalSpace X]
    (hps : TopologicalSpace.IsPseudocompact X) (hnot : ¬ T35Space X) : ¬ IsPsTychonoff X := by
  rintro ⟨Y, tY, f, hT35, hbij, hcomp⟩
  have huniv : IsPseudocompactSet (Set.univ : Set X) := isPseudocompactSet_univ_iff.mpr hps
  let e : X ≃ₜ Y := (hcomp Set.univ huniv).toHomeomorphOfBijective hbij
  exact hnot (t35Space_of_homeomorph e)

/-- The cofinite topology on $\mathbb{R}$ is compact, hence pseudocompact. -/
theorem isPseudocompact_cofiniteReal :
    @TopologicalSpace.IsPseudocompact ℝ (TopologicalSpace.cofinite) := by
  let _ : TopologicalSpace ℝ := TopologicalSpace.cofinite
  have hcomp : CompactSpace ℝ := by
    refine ⟨isCompact_of_finite_subcover fun {ι} U hUo hUcov ↦ ?_⟩
    classical
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hUcov (mem_univ (0 : ℝ)))
    have hfin : (U i₀)ᶜ.Finite := hUo i₀ ⟨0, hi₀⟩
    have hex : ∀ x : ℝ, ∃ i : ι, x ∈ U i := fun x ↦ mem_iUnion.mp (hUcov (mem_univ x))
    choose idx hidx using hex
    refine ⟨insert i₀ (hfin.toFinset.image idx), fun x _ ↦ ?_⟩
    by_cases hx : x ∈ U i₀
    · exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self i₀ _, hx⟩
    · refine mem_iUnion₂.mpr ⟨idx x, Finset.mem_insert_of_mem ?_, hidx x⟩
      exact Finset.mem_image_of_mem idx (hfin.mem_toFinset.mpr hx)
  exact @TopologicalSpace.IsPseudocompact.of_compactSpace ℝ TopologicalSpace.cofinite hcomp

private theorem not_countable_compl_union_compl_real {U V : Set ℝ} (hdisj : Disjoint U V) :
    ¬ (Uᶜ.Countable ∧ Vᶜ.Countable) := by
  rintro ⟨hUc, hVc⟩
  have huniv : (Set.univ : Set ℝ) ⊆ Uᶜ ∪ Vᶜ := by
    intro x _
    by_cases hx : x ∈ U
    · exact Or.inr fun hxV ↦ Set.disjoint_left.mp hdisj hx hxV
    · exact Or.inl hx
  exact Cardinal.not_countable_real ((hUc.union hVc).mono huniv)

/-- The cofinite topology on $\mathbb{R}$ is not Hausdorff and hence not Tychonoff. -/
theorem not_t35Space_cofiniteReal : ¬ @T35Space ℝ (TopologicalSpace.cofinite) := by
  intro hT35
  have hcl1 : @IsClosed ℝ TopologicalSpace.cofinite ({(1 : ℝ)} : Set ℝ) := by
    rw [← @isOpen_compl_iff ℝ _ TopologicalSpace.cofinite]
    intro _
    simp
  obtain ⟨g, hg_cont, hg0, hg1⟩ :=
    @CompletelyRegularSpace.completely_regular ℝ TopologicalSpace.cofinite
      hT35.toCompletelyRegularSpace (0 : ℝ) {(1 : ℝ)} hcl1 (by simp)
  let φ : ℝ → ℝ := fun x ↦ (g x : ℝ)
  have hφ : @Continuous ℝ ℝ TopologicalSpace.cofinite inferInstance φ :=
    @Continuous.comp ℝ unitInterval ℝ TopologicalSpace.cofinite inferInstance inferInstance
      (g := Subtype.val) (f := g) continuous_subtype_val hg_cont
  let A : Set ℝ := φ ⁻¹' Set.Iic (1 / 2)
  let B : Set ℝ := φ ⁻¹' Set.Ici (1 / 2)
  have hAcl : @IsClosed ℝ TopologicalSpace.cofinite A :=
    @IsClosed.preimage ℝ ℝ TopologicalSpace.cofinite inferInstance φ hφ (Set.Iic (1 / 2))
      isClosed_Iic
  have hBcl : @IsClosed ℝ TopologicalSpace.cofinite B :=
    @IsClosed.preimage ℝ ℝ TopologicalSpace.cofinite inferInstance φ hφ (Set.Ici (1 / 2))
      isClosed_Ici
  have h1nA : (1 : ℝ) ∈ Aᶜ := by
    change ¬ ((g 1 : ℝ) ≤ 1 / 2)
    have hg1' : g 1 = 1 := hg1 (mem_singleton (1 : ℝ))
    rw [hg1']
    norm_num
  have h0nB : (0 : ℝ) ∈ Bᶜ := by
    change ¬ (1 / 2 ≤ (g 0 : ℝ))
    rw [hg0]
    norm_num
  have hAfin : A.Finite := by
    have ho : @IsOpen ℝ TopologicalSpace.cofinite Aᶜ :=
      (@isOpen_compl_iff ℝ A TopologicalSpace.cofinite).mpr hAcl
    have hfin : (Aᶜ)ᶜ.Finite := ho ⟨1, h1nA⟩
    rwa [compl_compl] at hfin
  have hBfin : B.Finite := by
    have ho : @IsOpen ℝ TopologicalSpace.cofinite Bᶜ :=
      (@isOpen_compl_iff ℝ B TopologicalSpace.cofinite).mpr hBcl
    have hfin : (Bᶜ)ᶜ.Finite := ho ⟨0, h0nB⟩
    rwa [compl_compl] at hfin
  have huniv : (Set.univ : Set ℝ) = A ∪ B := by
    ext x
    simp only [mem_univ, mem_union, A, B, mem_preimage, mem_Iic, mem_Ici, true_iff]
    exact le_total (φ x) (1 / 2)
  have hfin_univ : (Set.univ : Set ℝ).Finite := huniv ▸ hAfin.union hBfin
  have huniv_inf : ¬ (Set.univ : Set ℝ).Finite := Set.infinite_univ
  exact huniv_inf hfin_univ

/-- Corollary of Theorem 3.3: $(\mathbb{R}, \tau_{\mathrm{cofinite}})$ is not $Ps$-Tychonoff. -/
theorem not_isPsTychonoff_cofiniteReal : ¬ @IsPsTychonoff ℝ (TopologicalSpace.cofinite) :=
  @not_isPsTychonoff_of_isPseudocompact_of_not_t35Space ℝ TopologicalSpace.cofinite
    isPseudocompact_cofiniteReal not_t35Space_cofiniteReal

/-- $(\mathbb{R}, \tau_{\mathrm{cofinite}})$ is also not $Ps$-normal, confirming that the
conclusion stated at `main.tex:203` holds individually even though Theorem 3.3's general statement
applies to $Ps$-Tychonoffness. -/
theorem not_isPsNormal_cofiniteReal : ¬ @IsPsNormal ℝ (TopologicalSpace.cofinite) := by
  rintro ⟨Y, tY, f, hNorm, hbij, hcomp⟩
  let _ : TopologicalSpace ℝ := TopologicalSpace.cofinite
  have huniv : IsPseudocompactSet (Set.univ : Set ℝ) :=
    isPseudocompactSet_univ_iff.mpr isPseudocompact_cofiniteReal
  let e : ℝ ≃ₜ Y := (hcomp Set.univ huniv).toHomeomorphOfBijective hbij
  have _ : NormalSpace ℝ := normalSpace_of_homeomorph e
  have hcl0 : IsClosed ({(0 : ℝ)} : Set ℝ) := by
    rw [← isOpen_compl_iff]
    intro _
    simp
  have hcl1 : IsClosed ({(1 : ℝ)} : Set ℝ) := by
    rw [← isOpen_compl_iff]
    intro _
    simp
  obtain ⟨U, V, hUo, hVo, h0U, h1V, hdisj⟩ :=
    normal_separation hcl0 hcl1 (Set.disjoint_singleton.mpr zero_ne_one)
  have hUc : Uᶜ.Countable := (hUo ⟨0, h0U (mem_singleton 0)⟩).countable
  have hVc : Vᶜ.Countable := (hVo ⟨1, h1V (mem_singleton 1)⟩).countable
  exact not_countable_compl_union_compl_real hdisj ⟨hUc, hVc⟩

/-- Counterexample to the literal wording of Theorem 3.3 (`main.tex:200`): `Fin 2` equipped with
the indiscrete topology `⊤` is compact (hence pseudocompact) and normal (hence $Ps$-normal), yet
not $T_0$ (hence not Tychonoff). -/
theorem counterexample_theorem_3_3 :
    ∃ (X : Type) (tX : TopologicalSpace X),
      @TopologicalSpace.IsPseudocompact X tX ∧ ¬ @T35Space X tX ∧ @IsPsNormal X tX := by
  refine ⟨Fin 2, ⊤, ?_, ?_, ?_⟩
  · let _ : TopologicalSpace (Fin 2) := ⊤
    exact TopologicalSpace.IsPseudocompact.of_compactSpace
  · intro hT35
    let _ : TopologicalSpace (Fin 2) := ⊤
    have _ : T0Space (Fin 2) := hT35.toT0Space
    have hinsep : Inseparable (0 : Fin 2) 1 := by
      rw [inseparable_iff_forall_isOpen]
      intro U hUo
      rw [TopologicalSpace.isOpen_top_iff] at hUo
      rcases hUo with rfl | rfl <;> simp
    exact absurd hinsep.eq (by decide)
  · let _ : TopologicalSpace (Fin 2) := ⊤
    have hnorm : NormalSpace (Fin 2) := by
      refine ⟨fun s t hs ht hdisj ↦ ?_⟩
      rw [← isOpen_compl_iff, TopologicalSpace.isOpen_top_iff] at hs ht
      rcases hs with hsc | hsc
      · have hs_eq : s = Set.univ := compl_empty_iff.mp hsc
        rcases ht with htc | htc
        · have ht_eq : t = Set.univ := compl_empty_iff.mp htc
          rw [hs_eq, ht_eq, disjoint_self] at hdisj
          exact absurd hdisj (by simp)
        · have ht_eq : t = ∅ := compl_univ_iff.mp htc
          rw [ht_eq]
          exact SeparatedNhds.empty_right s
      · have hs_eq : s = ∅ := compl_univ_iff.mp hsc
        rw [hs_eq]
        exact SeparatedNhds.empty_left t
    exact ⟨Fin 2, ⊤, id, hnorm, Function.bijective_id,
      fun K _ ↦ isHomeomorphOn_homeomorph (Homeomorph.refl (Fin 2)) K⟩

end Theorem3_3

/-! ### Theorems 3.4, 3.5, 3.6, and 3.10: Continuity, Lindelöf envelopes, invariance, normality -/

section StructuralTheorems

variable {X : Type u} {Y : Type v}
variable [TopologicalSpace X] [TopologicalSpace Y]

/-- Theorem 3.4: If $X$ is a Fréchet–Urysohn space and $f : X \to Y$ is a witness of
$Ps$-Tychonoffness of $X$, then $f$ is continuous. -/
theorem IsPsTychonoffWitness.continuous_of_frechetUrysohnSpace [FrechetUrysohnSpace X]
    {f : X → Y} (hf : IsPsTychonoffWitness f) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro F hF
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hux
  let K : Set X := insert x (Set.range u)
  have hKcomp : IsCompact K := hux.isCompact_insert_range
  have hfK : IsHomeomorphOn f K := hf.2.2 K (isPseudocompactSet_of_isCompact hKcomp)
  have hfu : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)) :=
    (hfK.tendsto_iff (fun n ↦ Or.inr (mem_range_self n)) (Or.inl rfl)).mpr hux
  exact hF.mem_of_tendsto hfu (Eventually.of_forall hu)

/-- Theorem 3.5: If $X$ is $L$-Tychonoff and every pseudocompact subset of $X$ is contained in a
Lindelöf subset of $X$, then $X$ is $Ps$-Tychonoff. -/
theorem isPsTychonoff_of_isLTychonoff_of_subset_isLindelof (hX : IsLTychonoff X)
    (hsub : ∀ K : Set X, IsPseudocompactSet K → ∃ A : Set X, IsLindelof A ∧ K ⊆ A) :
    IsPsTychonoff X := by
  obtain ⟨Y, tY, f, hT35, hbij, hlind⟩ := hX
  refine ⟨Y, tY, f, hT35, hbij, fun K hK ↦ ?_⟩
  obtain ⟨A, hA, hKA⟩ := hsub K hK
  exact (hlind A hA).mono hKA

/-- Theorem 3.6: $Ps$-Tychonoffness is preserved under homeomorphisms. -/
theorem isPsTychonoff_of_homeomorph {Z : Type u}
    [TopologicalSpace Z] (e : X ≃ₜ Z) (hX : IsPsTychonoff X) :
    IsPsTychonoff Z := by
  obtain ⟨Y, tY, f, hT35, hbij, hcomp⟩ := hX
  refine ⟨Y, tY, f ∘ e.symm, hT35, hbij.comp e.symm.bijective, fun K hK ↦ ?_⟩
  have hpre : IsPseudocompactSet (e.symm '' K) :=
    (isPseudocompactSet_image_homeomorph e.symm).mpr hK
  exact (isHomeomorphOn_homeomorph e.symm K).comp (hcomp (e.symm '' K) hpre)

/-- Theorem 3.6 (equivalence form): Homeomorphic spaces have the same $Ps$-Tychonoff status. -/
theorem isPsTychonoff_iff_of_homeomorph {Z : Type u}
    [TopologicalSpace Z] (e : X ≃ₜ Z) :
    IsPsTychonoff X ↔ IsPsTychonoff Z :=
  ⟨isPsTychonoff_of_homeomorph e, isPsTychonoff_of_homeomorph e.symm⟩

/-- Theorem 3.10: Every $Ps$-Tychonoff Fréchet–Urysohn Lindelöf space is $Ps$-normal. -/
theorem IsPsTychonoff.isPsNormal_of_frechetUrysohnSpace_of_lindelofSpace
    [FrechetUrysohnSpace X] [LindelofSpace X] (hX : IsPsTychonoff X) : IsPsNormal X := by
  obtain ⟨Y, tY, f, hT35, hbij, hcomp⟩ := hX
  have hf_cont : Continuous f :=
    IsPsTychonoffWitness.continuous_of_frechetUrysohnSpace ⟨hT35, hbij, hcomp⟩
  have hYlind : @LindelofSpace Y tY := by
    rw [← isLindelof_univ_iff, ← hbij.2.range_eq]
    exact isLindelof_range hf_cont
  have _ : RegularSpace Y := inferInstance
  exact ⟨Y, tY, f, inferInstance, hbij, hcomp⟩

end StructuralTheorems

/-! ### Theorem 3.7: Additivity of $Ps$-Tychonoffness -/

section Additivity

private theorem t35Space_sigma {Λ : Type w} {Y : Λ → Type u}
    [∀ α, TopologicalSpace (Y α)] [∀ α, T35Space (Y α)] : T35Space (Σ α, Y α) := by
  refine { toT0Space := ⟨fun p q hpq ↦ ?_⟩, toCompletelyRegularSpace := ⟨?_⟩ }
  · rcases p with ⟨α, x⟩
    rcases q with ⟨β, y⟩
    by_cases hαβ : α = β
    · subst hαβ
      have hxy : Inseparable x y :=
        Topology.IsOpenEmbedding.sigmaMk.isInducing.inseparable_iff.mp hpq
      exact congrArg (Sigma.mk α) (Inseparable.eq hxy)
    · exfalso
      have hmem := (inseparable_iff_forall_isOpen.mp hpq (Set.range (Sigma.mk α))
        Topology.IsOpenEmbedding.sigmaMk.isOpen_range).mp (mem_range_self x)
      obtain ⟨_, h_eq⟩ := hmem
      exact hαβ (Sigma.mk.inj_iff.mp h_eq).1
  · rintro ⟨α, x⟩ K hKo hxK
    have hUo : IsOpen (Sigma.mk α ⁻¹' Kᶜ) := isOpen_sigma_iff.mp hKo.isOpen_compl α
    obtain ⟨g, hg_cont, hgx, hg1⟩ :=
      completelyRegularSpace_iff_isOpen.mp inferInstance x (Sigma.mk α ⁻¹' Kᶜ) hUo hxK
    classical
    refine ⟨fun q ↦ if h : q.1 = α then g (h ▸ q.2) else 1, ?_, ?_, ?_⟩
    · rw [continuous_sigma_iff]
      intro β
      by_cases hβα : β = α
      · subst hβα
        simpa using hg_cont
      · have hconst : (fun y : Y β ↦ if h : β = α then g (h ▸ y) else (1 : unitInterval)) =
            fun _ ↦ 1 := by
          ext y
          simp [hβα]
        rw [hconst]
        exact continuous_const
    · simp [hgx]
    · intro q hqK
      by_cases hqα : q.1 = α
      · rcases q with ⟨β, y⟩
        dsimp at hqα
        subst hqα
        have hyK : y ∈ (Sigma.mk β ⁻¹' Kᶜ)ᶜ := by simpa using hqK
        simpa using hg1 hyK
      · simp [hqα]

private theorem isPseudocompactSet_preimage_sigmaMk {Λ : Type w} {X : Λ → Type u}
    [∀ α, TopologicalSpace (X α)] {K : Set (Σ α, X α)} (hK : IsPseudocompactSet K) (α : Λ) :
    IsPseudocompactSet (Sigma.mk α ⁻¹' K) := by
  by_cases hne : (Sigma.mk α ⁻¹' K).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    classical
    let r : (Σ β, X β) → X α := fun q ↦ if h : q.1 = α then h ▸ q.2 else x₀
    have hr_cont : Continuous r := by
      rw [continuous_sigma_iff]
      intro β
      by_cases hβα : β = α
      · subst hβα
        have hid : (fun y : X β ↦ r ⟨β, y⟩) = id := funext fun y ↦ dite_eq_left rfl
        rw [hid]
        exact continuous_id
      · have hc : (fun y : X β ↦ r ⟨β, y⟩) = fun _ ↦ x₀ :=
          funext fun y ↦ dite_eq_right (fun h ↦ absurd h hβα)
        rw [hc]
        exact continuous_const
    have himg : r '' K = Sigma.mk α ⁻¹' K := by
      ext x
      constructor
      · rintro ⟨⟨β, y⟩, hqK, rfl⟩
        by_cases hβα : β = α
        · subst hβα
          simpa [r] using hqK
        · simpa [r, hβα] using hx₀
      · intro hxK
        exact ⟨⟨α, x⟩, hxK, by simp [r]⟩
    rw [← himg]
    exact hK.image hr_cont
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact isPseudocompactSet_of_isCompact Set.finite_empty.isCompact

private theorem finite_support_of_isPseudocompactSet_sigma {Λ : Type w} {X : Λ → Type u}
    [∀ α, TopologicalSpace (X α)] {K : Set (Σ α, X α)} (hK : IsPseudocompactSet K) :
    {α : Λ | (Sigma.mk α ⁻¹' K).Nonempty}.Finite := by
  by_contra hinf
  rw [Set.not_finite] at hinf
  have _ : Infinite {α : Λ | (Sigma.mk α ⁻¹' K).Nonempty} := hinf.to_subtype
  let u := Infinite.natEmbedding {α : Λ | (Sigma.mk α ⁻¹' K).Nonempty}
  let α : ℕ → Λ := fun n ↦ (u n).1
  have hα_inj : Function.Injective α := fun m n hmn ↦
    u.injective (Subtype.ext hmn)
  have hex : ∀ n : ℕ, ∃ x : X (α n), ⟨α n, x⟩ ∈ K := fun n ↦ (u n).2
  choose x hxK using hex
  classical
  let φ : (Σ β, X β) → ℝ := fun q ↦
    if h : ∃ n : ℕ, α n = q.1 then Nat.cast (Classical.choose h) else 0
  have hφ_cont : Continuous φ := by
    rw [continuous_sigma_iff]
    intro β
    by_cases hβ : ∃ n : ℕ, α n = β
    · have hc : (fun y : X β ↦ φ ⟨β, y⟩) = fun _ ↦ Nat.cast (Classical.choose hβ) :=
        funext fun _ ↦ by simp [φ, hβ]
      rw [hc]
      exact continuous_const
    · have hc : (fun y : X β ↦ φ ⟨β, y⟩) = fun _ ↦ 0 :=
        funext fun _ ↦ dite_eq_right (fun h ↦ absurd h hβ)
      rw [hc]
      exact continuous_const
  have hbnd : Bornology.IsBounded (Set.range (fun p : K ↦ φ p.1)) :=
    hK.isBounded_range ⟨fun p : K ↦ φ p.1, hφ_cont.comp continuous_subtype_val⟩
  obtain ⟨C, hC⟩ := hbnd.subset_closedBall (0 : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt C
  have hmem : (N : ℝ) ∈ Set.range (fun p : K ↦ φ p.1) := by
    refine ⟨⟨⟨α N, x N⟩, hxK N⟩, ?_⟩
    have hexN : ∃ n : ℕ, α n = α N := ⟨N, rfl⟩
    have hch : Classical.choose hexN = N := hα_inj (Classical.choose_spec hexN)
    simp [φ, hexN, hch]
  have hle : (N : ℝ) ≤ C := by
    have hdist := Metric.mem_closedBall.mp (hC hmem)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Nat.cast_nonneg N)] at hdist
    exact hdist
  linarith

private theorem isHomeomorphOn_sigmaMap {Λ : Type w} {X : Λ → Type u} {Y : Λ → Type u}
    [∀ α, TopologicalSpace (X α)] [∀ α, TopologicalSpace (Y α)]
    {f : ∀ α, X α → Y α} {K : Set (Σ α, X α)}
    (hfK : ∀ α, IsHomeomorphOn (f α) (Sigma.mk α ⁻¹' K)) :
    IsHomeomorphOn (Sigma.map id f) K := by
  let F : (Σ α, X α) → (Σ α, Y α) := Sigma.map id f
  choose h_fib hh_fib using hfK
  let fwd : K → (F '' K) := fun p ↦ ⟨F p.1, mem_image_of_mem F p.2⟩
  have h_inv_ex : ∀ q : (F '' K), ∃ (x : X q.1.1),
      (⟨q.1.1, x⟩ : Σ α, X α) ∈ K ∧ f q.1.1 x = q.1.2 := by
    rintro ⟨⟨α, y⟩, ⟨β, x⟩, hxC, h_eq⟩
    have hβα : β = α := (Sigma.mk.inj_iff.mp h_eq).1
    subst hβα
    have hfx : f β x = y := eq_of_heq (Sigma.mk.inj_iff.mp h_eq).2
    exact ⟨x, hxC, hfx⟩
  let bwd : (F '' K) → K := fun q ↦
    let α := q.1.1
    let hy_img : q.1.2 ∈ f α '' (Sigma.mk α ⁻¹' K) := by
      obtain ⟨x, hxC, hfx⟩ := h_inv_ex q
      exact ⟨x, hxC, hfx⟩
    let x_sub := (h_fib α).symm ⟨q.1.2, hy_img⟩
    ⟨⟨α, x_sub.1⟩, x_sub.2⟩
  have h_fwd_eq : ∀ (α : Λ) (x : Sigma.mk α ⁻¹' K),
      ((h_fib α x : Y α)) = f α x.1 := fun α x ↦ hh_fib α x
  refine ⟨{
    toFun := fwd
    invFun := bwd
    left_inv := fun ⟨⟨α, x⟩, hxC⟩ ↦ by
      apply Subtype.ext
      dsimp [bwd, fwd, F, Sigma.map]
      have h_eq : h_fib α ⟨x, hxC⟩ = ⟨f α x, ⟨x, hxC, rfl⟩⟩ := Subtype.ext (h_fwd_eq α ⟨x, hxC⟩)
      have h_symm : (h_fib α).symm ⟨f α x, ⟨x, hxC, rfl⟩⟩ = ⟨x, hxC⟩ :=
        (h_fib α).symm_apply_eq.mpr h_eq.symm
      rw [h_symm]
    right_inv := fun ⟨⟨α, y⟩, ⟨β, x⟩, hxC, h_eq⟩ ↦ by
      apply Subtype.ext
      have hβα : β = α := (Sigma.mk.inj_iff.mp h_eq).1
      subst hβα
      have hfx : f β x = y := eq_of_heq (Sigma.mk.inj_iff.mp h_eq).2
      subst hfx
      dsimp [bwd, fwd, F, Sigma.map]
      have h_eq' : h_fib β ⟨x, hxC⟩ = ⟨f β x, ⟨x, hxC, rfl⟩⟩ := Subtype.ext (h_fwd_eq β ⟨x, hxC⟩)
      have h_symm : (h_fib β).symm ⟨f β x, ⟨x, hxC, rfl⟩⟩ = ⟨x, hxC⟩ :=
        (h_fib β).symm_apply_eq.mpr h_eq'.symm
      rw [h_symm]
    continuous_toFun := by
      rw [continuous_iff_continuousAt]
      rintro ⟨⟨α, x⟩, hxC⟩
      let sliceX : (Sigma.mk α ⁻¹' K) → K := fun z ↦ ⟨⟨α, z.1⟩, z.2⟩
      let sliceY : (f α '' (Sigma.mk α ⁻¹' K)) → (F '' K) :=
        fun w ↦ ⟨⟨α, w.1⟩, by
          obtain ⟨z, hzC, hfz⟩ := w.2
          exact ⟨⟨α, z⟩, hzC, by simp [F, Sigma.map, hfz]⟩⟩
      have hsliceY_cont : Continuous sliceY :=
        (continuous_sigmaMk.comp continuous_subtype_val).subtype_mk _
      have h_comp : fwd ∘ sliceX = sliceY ∘ (h_fib α) := by
        ext z
        · rfl
        · simp [fwd, sliceX, sliceY, F, Sigma.map, h_fwd_eq α z]
      have h_ind_slice : IsInducing sliceX := {
        eq_induced := by
          ext U
          rw [isOpen_induced_iff]
          constructor
          · intro hU
            obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hU
            refine ⟨Subtype.val ⁻¹' (Sigma.mk α '' V),
              (Topology.IsOpenEmbedding.sigmaMk.isOpenMap _ hVo).preimage continuous_subtype_val,
              ?_⟩
            ext z
            simp [sliceX]
          · rintro ⟨W, hWo, rfl⟩
            exact hWo.preimage ((continuous_sigmaMk.comp continuous_subtype_val).subtype_mk _)
      }
      have h_open_slice : Topology.IsOpenEmbedding sliceX := {
        toIsEmbedding := {
          toIsInducing := h_ind_slice
          injective := fun a b h ↦ by
            have h1 := Sigma.mk.inj_iff.mp (congrArg Subtype.val h)
            exact Subtype.ext (eq_of_heq h1.2)
        }
        isOpen_range := by
          have hr : Set.range sliceX = Subtype.val ⁻¹' Set.range (Sigma.mk α) := by
            ext ⟨⟨β, y⟩, hyC⟩
            simp only [Set.mem_range, Set.mem_preimage, sliceX, Subtype.mk.injEq, Sigma.mk.inj_iff]
            constructor
            · rintro ⟨z, rfl, h_eq⟩
              obtain rfl := eq_of_heq h_eq
              exact ⟨z.1, rfl, HEq.rfl⟩
            · rintro ⟨z, rfl, h_eq⟩
              obtain rfl := eq_of_heq h_eq
              exact ⟨⟨z, hyC⟩, rfl, HEq.rfl⟩
          rw [hr]
          exact Topology.IsOpenEmbedding.sigmaMk.isOpen_range.preimage continuous_subtype_val
      }
      have h_at : ContinuousAt (fwd ∘ sliceX) ⟨x, hxC⟩ := by
        rw [h_comp]
        exact hsliceY_cont.continuousAt.comp (h_fib α).continuous.continuousAt
      exact h_open_slice.continuousAt_iff.mp h_at
    continuous_invFun := by
      rw [continuous_iff_continuousAt]
      rintro ⟨⟨α, y⟩, ⟨β, x⟩, hxC, h_eq⟩
      have hβα : β = α := (Sigma.mk.inj_iff.mp h_eq).1
      subst hβα
      have hfx : f β x = y := eq_of_heq (Sigma.mk.inj_iff.mp h_eq).2
      subst hfx
      let sliceX : (Sigma.mk β ⁻¹' K) → K := fun z ↦ ⟨⟨β, z.1⟩, z.2⟩
      let sliceY : (f β '' (Sigma.mk β ⁻¹' K)) → (F '' K) :=
        fun w ↦ ⟨⟨β, w.1⟩, by
          obtain ⟨z, hzC, hfz⟩ := w.2
          exact ⟨⟨β, z⟩, hzC, by simp [F, Sigma.map, hfz]⟩⟩
      have hsliceX_cont : Continuous sliceX :=
        (continuous_sigmaMk.comp continuous_subtype_val).subtype_mk _
      have h_ind_sliceY : IsInducing sliceY := {
        eq_induced := by
          ext U
          rw [isOpen_induced_iff]
          constructor
          · intro hU
            obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hU
            refine ⟨Subtype.val ⁻¹' (Sigma.mk β '' V),
              (Topology.IsOpenEmbedding.sigmaMk.isOpenMap _ hVo).preimage continuous_subtype_val,
              ?_⟩
            ext w
            simp [sliceY]
          · rintro ⟨W, hWo, rfl⟩
            exact hWo.preimage ((continuous_sigmaMk.comp continuous_subtype_val).subtype_mk _)
      }
      have h_open_sliceY : Topology.IsOpenEmbedding sliceY := {
        toIsEmbedding := {
          toIsInducing := h_ind_sliceY
          injective := fun a b h ↦ by
            have h1 := Sigma.mk.inj_iff.mp (congrArg Subtype.val h)
            exact Subtype.ext (eq_of_heq h1.2)
        }
        isOpen_range := by
          have hr : Set.range sliceY = Subtype.val ⁻¹' Set.range (Sigma.mk β) := by
            ext ⟨⟨γ, y'⟩, hy'⟩
            simp only [Set.mem_range, Set.mem_preimage, sliceY, Subtype.mk.injEq,
              Sigma.mk.inj_iff]
            constructor
            · rintro ⟨w, rfl, h_eq⟩
              obtain rfl := eq_of_heq h_eq
              exact ⟨w.1, rfl, HEq.rfl⟩
            · rintro ⟨w, rfl, h_eq⟩
              obtain rfl := eq_of_heq h_eq
              obtain ⟨⟨δ, z⟩, hzC, hfz⟩ := hy'
              obtain ⟨hδβ, h_eq2⟩ := Sigma.mk.inj_iff.mp hfz
              subst hδβ
              obtain rfl := eq_of_heq h_eq2
              exact ⟨⟨f δ z, ⟨z, hzC, rfl⟩⟩, rfl, HEq.rfl⟩
          rw [hr]
          exact Topology.IsOpenEmbedding.sigmaMk.isOpen_range.preimage continuous_subtype_val
      }
      have h_comp : bwd ∘ sliceY = sliceX ∘ (h_fib β).symm := by
        ext w
        · rfl
        · rfl
      have h_at : ContinuousAt (bwd ∘ sliceY) ⟨f β x, ⟨x, hxC, rfl⟩⟩ := by
        rw [h_comp]
        exact hsliceX_cont.continuousAt.comp (h_fib β).symm.continuous.continuousAt
      exact h_open_sliceY.continuousAt_iff.mp h_at
  }, fun _ ↦ rfl⟩

/-- **Theorem 3.7** (`main.tex:217-219`): $Ps$-Tychonoffness is an additive property (preserved
under arbitrary topological disjoint unions). -/
theorem isPsTychonoff_sigma {Λ : Type w} {X : Λ → Type u}
    [∀ α, TopologicalSpace (X α)] (hX : ∀ α : Λ, IsPsTychonoff (X α)) :
    IsPsTychonoff (Σ α, X α) := by
  classical
  choose Y tY f hT35 hbij hps using hX
  let _ : ∀ α, TopologicalSpace (Y α) := tY
  let F : (Σ α, X α) → (Σ α, Y α) := Sigma.map id f
  have hF_bij : Function.Bijective F := by
    refine ⟨fun ⟨α, x⟩ ⟨β, y⟩ h ↦ ?_, fun ⟨α, y⟩ ↦ ?_⟩
    · have hαβ : α = β := (Sigma.mk.inj_iff.mp h).1
      subst hαβ
      have hxy : f α x = f α y := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      exact congrArg (Sigma.mk α) ((hbij α).1 hxy)
    · obtain ⟨x, rfl⟩ := (hbij α).2 y
      exact ⟨⟨α, x⟩, rfl⟩
  refine ⟨Σ α, Y α, inferInstance, F, @t35Space_sigma Λ Y tY hT35, hF_bij, fun K hK ↦ ?_⟩
  exact @isHomeomorphOn_sigmaMap Λ X Y _ tY f K
    (fun α ↦ hps α (Sigma.mk α ⁻¹' K) (isPseudocompactSet_preimage_sigmaMk hK α))

end Additivity

/-! ### Theorem 3.8, Theorem 3.13, and Alexandroff Duplicate Descent -/

section DiscreteWitnessAndHereditary

/-- **Theorem 3.8** (`main.tex:221-227`): If $X$ is a $T_1$ space and every pseudocompact subset
of $X$ is finite, then $X$ is $Ps$-Tychonoff. -/
theorem isPsTychonoff_of_t1Space_of_forall_isPseudocompactSet_finite
    {X : Type u} [tX : TopologicalSpace X] [hT1X : T1Space X]
    (hfin : ∀ K : Set X, IsPseudocompactSet K → K.Finite) :
    IsPsTychonoff X := by
  let td : TopologicalSpace X := ⊥
  have hT35 : @T35Space X td := {
    toT0Space := ⟨fun a b hab ↦
      by_contra fun hne ↦ by
        have hopen_a : @IsOpen X td {a} := by
          rw [show td = ⊥ from rfl]
          trivial
        have hmem := (inseparable_iff_forall_isOpen.mp hab {a} hopen_a).mp rfl
        exact hne hmem.symm⟩
    toCompletelyRegularSpace := ⟨fun x K _ hxK ↦ by
      classical
      refine ⟨fun z ↦ if z = x then 0 else 1,
        ⟨fun _ _ ↦ by rw [show td = ⊥ from rfl]; trivial⟩,
        by simp, fun z hzK ↦ ite_eq_right fun hzx : z = x ↦ hxK (hzx ▸ hzK)⟩⟩
  }
  refine ⟨X, td, id, hT35, Function.bijective_id, fun K hK ↦ ?_⟩
  have hK_fin : K.Finite := hfin K hK
  have : Finite K := hK_fin.to_subtype
  let tK : TopologicalSpace K := TopologicalSpace.induced Subtype.val tX
  let tImg : TopologicalSpace (id '' K) := TopologicalSpace.induced Subtype.val td
  have hT1K : @T1Space K tK := @Subtype.t1Space X tX hT1X (fun x ↦ x ∈ K)
  have hDiscImg : @DiscreteTopology (id '' K) tImg :=
    ⟨le_bot_iff.mp fun s _ ↦ isOpen_induced_iff.mpr ⟨Subtype.val '' s, trivial, by
      ext x
      simp⟩⟩
  change @IsHomeomorphOn X X tX td id K
  refine ⟨@Homeomorph.mk K (id '' K) tK tImg
    ⟨fun x ↦ ⟨x.1, ⟨x.1, x.2, rfl⟩⟩,
     fun y ↦ ⟨y.1, by obtain ⟨z, hz, rfl⟩ := y.2; exact hz⟩,
     fun _ ↦ rfl,
     fun _ ↦ rfl⟩
    ((@continuous_iff_isClosed (X := K) (Y := id '' K)).mpr fun s _ ↦
      @Set.Finite.isClosed K tK hT1K _ (Set.toFinite _))
    ⟨fun _ _ ↦ by rw [hDiscImg.eq_bot]; trivial⟩, fun _ ↦ rfl⟩

/-- **Theorem 3.13** (`main.tex:259-267`): Every subspace of a $Ps$-Tychonoff space is
$Ps$-Tychonoff ($Ps$-Tychonoffness is a hereditary property). -/
theorem IsPsTychonoff.subtype {X : Type u} [TopologicalSpace X]
    (hX : IsPsTychonoff X) (A : Set X) : IsPsTychonoff A := by
  obtain ⟨Y, tY, f, hT35, hbij, hps⟩ := hX
  let _ : TopologicalSpace Y := tY
  have _ : T35Space Y := hT35
  let Y' : Set Y := f '' A
  let g : A → Y' := fun x ↦ ⟨f x.1, mem_image_of_mem f x.2⟩
  have hg_bij : Function.Bijective g := by
    refine ⟨fun a b h ↦ Subtype.ext (hbij.1 (congrArg Subtype.val h)), ?_⟩
    rintro ⟨y, x, hxA, rfl⟩
    exact ⟨⟨x, hxA⟩, rfl⟩
  refine ⟨Y', inferInstance, g, inferInstance, hg_bij, fun K hK ↦ ?_⟩
  let K_X : Set X := Subtype.val '' K
  have hKX_ps : IsPseudocompactSet K_X := hK.image continuous_subtype_val
  obtain ⟨hKX, hhKX⟩ := hps K_X hKX_ps
  have hyA_of : ∀ y : K_X, y.1 ∈ A := by
    intro y
    obtain ⟨z, _, hzy⟩ := y.2
    rw [← hzy]
    exact z.2
  let eK : K ≃ₜ K_X := {
    toFun := fun x ↦ ⟨x.1.1, mem_image_of_mem Subtype.val x.2⟩
    invFun := fun y ↦ ⟨⟨y.1, hyA_of y⟩, by
      obtain ⟨z, hzK, hzy⟩ := y.2
      have hz_eq : (⟨y.1, hyA_of y⟩ : A) = z := Subtype.ext hzy.symm
      rw [hz_eq]
      exact hzK⟩
    left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
    right_inv := fun _ ↦ Subtype.ext rfl
    continuous_toFun :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        (fun x ↦ mem_image_of_mem Subtype.val x.2)
    continuous_invFun :=
      (continuous_subtype_val.subtype_mk hyA_of).subtype_mk (fun y ↦ by
        obtain ⟨z, hzK, hzy⟩ := y.2
        have hz_eq : (⟨y.1, hyA_of y⟩ : A) = z := Subtype.ext hzy.symm
        rw [hz_eq]
        exact hzK)
  }
  have hyY'_of : ∀ y : (f '' K_X), y.1 ∈ Y' := by
    intro y
    obtain ⟨_, ⟨x, _, rfl⟩, hfy⟩ := y.2
    rw [← hfy]
    exact mem_image_of_mem f x.2
  let eImg : (f '' K_X) ≃ₜ (g '' K) := {
    toFun := fun y ↦ ⟨⟨y.1, hyY'_of y⟩, by
      obtain ⟨_, ⟨x, hxK, rfl⟩, hfy⟩ := y.2
      exact ⟨x, hxK, Subtype.ext hfy⟩⟩
    invFun := fun z ↦ ⟨z.1.1, by
      obtain ⟨x, hxK, hgx⟩ := z.2
      exact ⟨x.1, mem_image_of_mem Subtype.val hxK, congrArg Subtype.val hgx⟩⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
    continuous_toFun :=
      (continuous_subtype_val.subtype_mk hyY'_of).subtype_mk (fun y ↦ by
        obtain ⟨_, ⟨x, hxK, rfl⟩, hfy⟩ := y.2
        exact ⟨x, hxK, Subtype.ext hfy⟩)
    continuous_invFun :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun z ↦ by
        obtain ⟨x, hxK, hgx⟩ := z.2
        exact ⟨x.1, mem_image_of_mem Subtype.val hxK, congrArg Subtype.val hgx⟩)
  }
  refine ⟨eK.trans (hKX.trans eImg), fun x ↦ ?_⟩
  apply Subtype.ext
  exact hhKX (eK x)

/-- Hereditary descent for Questions 3.14–3.15 (`main.tex:269-279`): if the Alexandroff
duplicate $A(X)$ (`TopologicalSpace.AlexandroffDuplicate X`) is $Ps$-Tychonoff, then $X$ is
$Ps$-Tychonoff. -/
theorem isPsTychonoff_of_isPsTychonoff_alexandroffDuplicate
    {X : Type u} [TopologicalSpace X]
    (hA : IsPsTychonoff (TopologicalSpace.AlexandroffDuplicate X)) :
    IsPsTychonoff X := by
  have hemb := TopologicalSpace.AlexandroffDuplicate.isClosedEmbedding_inl (X := X)
  have hsub : IsPsTychonoff (Set.range (TopologicalSpace.AlexandroffDuplicate.inl :
      X → TopologicalSpace.AlexandroffDuplicate X)) :=
    hA.subtype (Set.range TopologicalSpace.AlexandroffDuplicate.inl)
  exact isPsTychonoff_of_homeomorph hemb.toHomeomorph.symm hsub

end DiscreteWitnessAndHereditary

end Papers.arxiv_1907_08762

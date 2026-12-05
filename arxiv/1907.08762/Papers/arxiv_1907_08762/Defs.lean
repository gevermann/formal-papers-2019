module

public import PaperLib.Topology.Compactness.Pseudocompact
public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Separation.Regular

import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Core Definitions for $Ps$-Normal and $Ps$-Tychonoff Spaces

This module formalizes the foundational definitions of $C$-normal, $CC$-normal, $L$-normal,
$Ps$-normal, $C$-Tychonoff, $L$-Tychonoff, and $Ps$-Tychonoff topological spaces from Section 1
and Section 3 of Sagarmoy Bag, Ram Chandra Manna, and Sourav Kanti Patra, "$Ps$-normal and
$Ps$-Tychonoff spaces", `arXiv:1907.08762v1` (2019).

## Main declarations

- `Papers.arxiv_1907_08762.IsPseudocompactSet`: set-level pseudocompactness predicate
  (`TopologicalSpace.IsPseudocompact s`), matching the paper's notion of a pseudocompact subspace.
- `Papers.arxiv_1907_08762.IsHomeomorphOn`: predicate asserting that the restriction
  $f|_K : K \to f(K)$ of a map $f : X \to Y$ to a subspace $K \subseteq X$ is a homeomorphism.
- `Papers.arxiv_1907_08762.IsCNormalWitness`, `Papers.arxiv_1907_08762.IsCNormal`,
  `Papers.arxiv_1907_08762.IsCCNormalWitness`, `Papers.arxiv_1907_08762.IsCCNormal`,
  `Papers.arxiv_1907_08762.IsLNormalWitness`, `Papers.arxiv_1907_08762.IsLNormal`,
  `Papers.arxiv_1907_08762.IsPsNormalWitness`, `Papers.arxiv_1907_08762.IsPsNormal`:
  witness predicates and space properties for $C$-normality, $CC$-normality, $L$-normality, and
  $Ps$-normality.
- `Papers.arxiv_1907_08762.IsCTychonoffWitness`, `Papers.arxiv_1907_08762.IsCTychonoff`,
  `Papers.arxiv_1907_08762.IsLTychonoffWitness`, `Papers.arxiv_1907_08762.IsLTychonoff`,
  `Papers.arxiv_1907_08762.IsPsTychonoffWitness`, `Papers.arxiv_1907_08762.IsPsTychonoff`:
  witness predicates and space properties for $C$-Tychonoffness, $L$-Tychonoffness, and
  $Ps$-Tychonoffness.

## Source correspondence

- `main.tex` (Section 1, lines 72–82; Section 3, lines 187–189):
  - Pseudocompact subspace (`main.tex:72`): `IsPseudocompactSet`.
  - Definition 1.1 (`main.tex:74-76`): `IsCNormalWitness`, `IsCNormal`, `IsCCNormalWitness`,
    `IsCCNormal`, `IsLNormalWitness`, `IsLNormal`.
  - Definition 1.2 (`main.tex:80-82`): `IsCTychonoffWitness`, `IsCTychonoff`,
    `IsLTychonoffWitness`, `IsLTychonoff`.
  - Abstract (`main.tex:66`) & Definition 3.1 (`main.tex:187-189`): `IsPsNormalWitness`,
    `IsPsNormal`, `IsPsTychonoffWitness`, `IsPsTychonoff`.

## Formalization Notes

None in the definitions themselves.
-/

@[expose] public section

namespace Papers.arxiv_1907_08762

open Filter Function Set Topology

universe u v w

/-! ### Set-level pseudocompactness and subspace homeomorphism restriction -/

section SubspacePredicates

variable {X : Type u} {Y : Type v} {Z : Type w}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A subset $K \subseteq X$ is *pseudocompact* if $K$ equipped with the subspace topology is a
pseudocompact topological space (`TopologicalSpace.IsPseudocompact K`). -/
def IsPseudocompactSet (K : Set X) : Prop :=
  TopologicalSpace.IsPseudocompact K

/-- Definitional unfolding of `IsPseudocompactSet`. -/
lemma isPseudocompactSet_def (K : Set X) :
    IsPseudocompactSet K = TopologicalSpace.IsPseudocompact K :=
  rfl

/-- Equivalence characterization of `IsPseudocompactSet`. -/
@[simp, grind =]
lemma isPseudocompactSet_iff {K : Set X} :
    IsPseudocompactSet K ↔ TopologicalSpace.IsPseudocompact K :=
  Iff.rfl

/-- `Set.univ` is a pseudocompact subset of $X$ if and only if $X$ is pseudocompact. -/
theorem isPseudocompactSet_univ_iff :
    IsPseudocompactSet (Set.univ : Set X) ↔ TopologicalSpace.IsPseudocompact X := by
  rw [isPseudocompactSet_iff]
  exact ⟨fun h ↦ @TopologicalSpace.IsPseudocompact.of_continuous_surjective
      (Set.univ : Set X) X _ _ h Subtype.val continuous_subtype_val
      fun x ↦ ⟨⟨x, mem_univ x⟩, rfl⟩,
    fun h ↦ @TopologicalSpace.IsPseudocompact.of_continuous_surjective
      X (Set.univ : Set X) _ _ h (fun x ↦ ⟨x, mem_univ x⟩)
      (continuous_id.subtype_mk _) fun ⟨x, _⟩ ↦ ⟨x, rfl⟩⟩

/-- Every compact subset of $X$ is pseudocompact. -/
theorem isPseudocompactSet_of_isCompact {K : Set X} (hK : IsCompact K) :
    IsPseudocompactSet K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact TopologicalSpace.IsPseudocompact.of_compactSpace

/-- Every countably compact subset of $X$ is pseudocompact. -/
theorem isPseudocompactSet_of_isCountablyCompact {K : Set X} (hK : IsCountablyCompact K) :
    IsPseudocompactSet K := by
  have : CountablyCompactSpace K := isCountablyCompact_iff_countablyCompactSpace.mp hK
  exact inferInstanceAs (TopologicalSpace.IsPseudocompact K)

/-- The image of a pseudocompact subset under a continuous map is pseudocompact. -/
theorem IsPseudocompactSet.image {K : Set X} (hK : IsPseudocompactSet K) {f : X → Y}
    (hf : Continuous f) : IsPseudocompactSet (f '' K) := by
  have : TopologicalSpace.IsPseudocompact K := hK
  exact TopologicalSpace.IsPseudocompact.image hf.continuousOn

/-- Homeomorphisms preserve set-level pseudocompactness. -/
theorem isPseudocompactSet_image_homeomorph (e : X ≃ₜ Y) {K : Set X} :
    IsPseudocompactSet (e '' K) ↔ IsPseudocompactSet K := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image e.continuous⟩
  have hpre : e.symm '' (e '' K) = K := by
    ext x
    simp
  rw [← hpre]
  exact h.image e.symm.continuous

/-- The restriction $f|_K : K \to f(K)$ of a map $f : X \to Y$ to a subspace $K \subseteq X$ is a
homeomorphism. -/
def IsHomeomorphOn (f : X → Y) (K : Set X) : Prop :=
  ∃ h : K ≃ₜ (f '' K), ∀ x : K, (h x : Y) = f x

/-- Definitional unfolding of `IsHomeomorphOn`. -/
lemma isHomeomorphOn_def (f : X → Y) (K : Set X) :
    IsHomeomorphOn f K = ∃ h : K ≃ₜ (f '' K), ∀ x : K, (h x : Y) = f x :=
  rfl

/-- Equivalence characterization of `IsHomeomorphOn`. -/
@[simp, grind =]
lemma isHomeomorphOn_iff {f : X → Y} {K : Set X} :
    IsHomeomorphOn f K ↔ ∃ h : K ≃ₜ (f '' K), ∀ x : K, (h x : Y) = f x :=
  Iff.rfl

/-- `IsHomeomorphOn f K` implies `ContinuousOn f K`. -/
theorem IsHomeomorphOn.continuousOn {f : X → Y} {K : Set X} (hf : IsHomeomorphOn f K) :
    ContinuousOn f K := by
  obtain ⟨h, hh⟩ := hf
  rw [continuousOn_iff_continuous_domRestrict]
  have h_eq : K.domRestrict f = Subtype.val ∘ h := by
    ext x
    exact (hh x).symm
  rw [h_eq]
  exact continuous_subtype_val.comp h.continuous

/-- `IsHomeomorphOn f K` preserves sequential limits inside $K$. -/
theorem IsHomeomorphOn.tendsto_iff {f : X → Y} {K : Set X} (hf : IsHomeomorphOn f K)
    {x : ℕ → X} (hxK : ∀ n, x n ∈ K) {a : X} (haK : a ∈ K) :
    Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f a)) ↔ Tendsto x atTop (𝓝 a) := by
  obtain ⟨h, hh⟩ := hf
  let xSub : ℕ → K := fun n ↦ ⟨x n, hxK n⟩
  let aSub : K := ⟨a, haK⟩
  have h1 : Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f a)) ↔
      Tendsto (fun n ↦ h (xSub n)) atTop (𝓝 (h aSub)) := by
    have h_val : (fun n ↦ f (x n)) = fun n ↦ (h (xSub n) : Y) := by
      ext n
      exact (hh (xSub n)).symm
    have ha_val : f a = (h aSub : Y) := (hh aSub).symm
    rw [h_val, ha_val, tendsto_subtype_rng]
  exact h1.trans
    ((h.isInducing.tendsto_nhds_iff (f := xSub) (l := atTop) (y := aSub)).symm.trans
      tendsto_subtype_rng)

/-- Restricting a subspace homeomorphism to a smaller subset $A \subseteq K$ yields a subspace
homeomorphism on $A$. -/
theorem IsHomeomorphOn.mono {f : X → Y} {A K : Set X} (hf : IsHomeomorphOn f K) (hAK : A ⊆ K) :
    IsHomeomorphOn f A := by
  obtain ⟨h, hh⟩ := hf
  let fwd : A → f '' A := fun x ↦ ⟨f x.1, mem_image_of_mem f x.2⟩
  let bwd : f '' A → A := fun y ↦
    let ky : f '' K := ⟨y.1, image_mono hAK y.2⟩
    let kx : K := h.symm ky
    have hkxA : kx.1 ∈ A := by
      obtain ⟨a, haA, hfa⟩ := y.2
      have h_eq : h ⟨a, hAK haA⟩ = ky := Subtype.ext ((hh ⟨a, hAK haA⟩).trans hfa)
      have hk_eq : kx = ⟨a, hAK haA⟩ := h.symm_apply_eq.mpr h_eq.symm
      exact hk_eq ▸ haA
    ⟨kx.1, hkxA⟩
  refine ⟨{
    toFun := fwd
    invFun := bwd
    left_inv := fun ⟨x, hxA⟩ ↦ by
      apply Subtype.ext
      dsimp [bwd, fwd]
      have h_eq : h ⟨x, hAK hxA⟩ = ⟨f x, image_mono hAK (mem_image_of_mem f hxA)⟩ :=
        Subtype.ext (hh ⟨x, hAK hxA⟩)
      exact congrArg Subtype.val (h.symm_apply_eq.mpr h_eq.symm)
    right_inv := fun ⟨y, a, haA, hfa⟩ ↦ by
      apply Subtype.ext
      dsimp [bwd, fwd]
      have h_eq : h ⟨a, hAK haA⟩ = ⟨y, image_mono hAK ⟨a, haA, hfa⟩⟩ :=
        Subtype.ext ((hh ⟨a, hAK haA⟩).trans hfa)
      have hk_eq : h.symm ⟨y, image_mono hAK ⟨a, haA, hfa⟩⟩ = ⟨a, hAK haA⟩ :=
        h.symm_apply_eq.mpr h_eq.symm
      rw [hk_eq]
      exact hfa
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      have h_eq : (fun x : A ↦ f x.1) = Subtype.val ∘ h ∘ Set.inclusion hAK := by
        ext x
        exact (hh (Set.inclusion hAK x)).symm
      rw [h_eq]
      exact continuous_subtype_val.comp (h.continuous.comp (continuous_inclusion hAK))
    continuous_invFun := by
      refine Continuous.subtype_mk ?_ _
      let incl : (f '' A) → (f '' K) := Set.inclusion (image_mono hAK)
      have h_eq : (fun y : f '' A ↦ (bwd y).1) = Subtype.val ∘ h.symm ∘ incl := funext fun _ ↦ rfl
      rw [h_eq]
      exact continuous_subtype_val.comp
        (h.symm.continuous.comp (continuous_inclusion (image_mono hAK)))
  }, fun _ ↦ rfl⟩

/-- Composition of maps preserves `IsHomeomorphOn`. -/
theorem IsHomeomorphOn.comp {f : X → Y} {g : Y → Z} {K : Set X}
    (hf : IsHomeomorphOn f K) (hg : IsHomeomorphOn g (f '' K)) :
    IsHomeomorphOn (g ∘ f) K := by
  obtain ⟨hf_h, hhf⟩ := hf
  obtain ⟨hg_h, hhg⟩ := hg
  let imgEq : (f '' K) ≃ₜ ((g ∘ f) '' K) :=
    hg_h.trans (Homeomorph.setCongr (Set.image_image g f K))
  refine ⟨hf_h.trans imgEq, fun x ↦ ?_⟩
  change (hg_h (hf_h x) : Z) = g (f x)
  rw [hhg (hf_h x), hhf x]

/-- If $f : X \to Y$ is a homeomorphism and $K \subseteq X$, then `IsHomeomorphOn f K`. -/
theorem isHomeomorphOn_homeomorph (e : X ≃ₜ Y) (K : Set X) :
    IsHomeomorphOn e K := by
  refine ⟨{
    toFun := fun x ↦ ⟨e x.1, mem_image_of_mem e x.2⟩
    invFun := fun y ↦ ⟨e.symm y.1, by
      obtain ⟨x, hxK, hxe⟩ := y.2
      rw [← hxe, e.symm_apply_apply]
      exact hxK⟩
    left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
    right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
    continuous_toFun :=
      (e.continuous.comp continuous_subtype_val).subtype_mk (fun x ↦ mem_image_of_mem e x.2)
    continuous_invFun :=
      (e.symm.continuous.comp continuous_subtype_val).subtype_mk (fun y ↦ by
        obtain ⟨x, hxK, hxe⟩ := y.2
        simp only [Function.comp_apply, ← hxe, e.symm_apply_apply]
        exact hxK)
  }, fun _ ↦ rfl⟩

/-- Any continuous injection into a Hausdorff space restricts to a homeomorphism on every compact
subset $K \subseteq X$. -/
theorem IsHomeomorphOn.of_continuous_injective_of_isCompact [T2Space Y] {f : X → Y}
    (hf : Continuous f) (hinj : Function.Injective f) {K : Set X} (hK : IsCompact K) :
    IsHomeomorphOn f K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let fK : K → f '' K := fun x ↦ ⟨f x.1, mem_image_of_mem f x.2⟩
  have hfK_cont : Continuous fK := (hf.comp continuous_subtype_val).subtype_mk _
  have hfK_bij : Function.Bijective fK := ⟨
    fun a b hab ↦ Subtype.ext (hinj (congrArg Subtype.val hab)),
    fun ⟨_, a, haK, rfl⟩ ↦ ⟨⟨a, haK⟩, rfl⟩⟩
  let h : K ≃ₜ (f '' K) := hfK_cont.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective fK hfK_bij)
  exact ⟨h, fun _ ↦ rfl⟩

/-- If $f : X \to Y$ is bijective and `IsHomeomorphOn f Set.univ`, then $X \simeqₜ Y$. -/
noncomputable def IsHomeomorphOn.toHomeomorphOfBijective {f : X → Y}
    (hf : IsHomeomorphOn f Set.univ) (hbij : Function.Bijective f) : X ≃ₜ Y := by
  let eX : X ≃ₜ (Set.univ : Set X) := (Homeomorph.Set.univ X).symm
  have himg : f '' Set.univ = Set.univ := Set.image_univ_of_surjective hbij.2
  let eY : (f '' (Set.univ : Set X)) ≃ₜ Y :=
    (Homeomorph.setCongr himg).trans (Homeomorph.Set.univ Y)
  exact eX.trans (hf.choose.trans eY)

end SubspacePredicates

/-! ### Definitions 1.1, 1.2, and 3.1: $C$-, $CC$-, $L$-, and $Ps$-normality and Tychonoffness -/

section WitnessDefinitions

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map $f : X \to Y$ is a *witness of $C$-normality* of $X$ if $Y$ is normal, $f$ is bijective,
and $f|_K : K \to f(K)$ is a homeomorphism for every compact subset $K \subseteq X$. -/
def IsCNormalWitness (f : X → Y) : Prop :=
  NormalSpace Y ∧ Function.Bijective f ∧ ∀ K : Set X, IsCompact K → IsHomeomorphOn f K

@[simp, grind =]
lemma isCNormalWitness_iff {f : X → Y} :
    IsCNormalWitness f ↔
      NormalSpace Y ∧ Function.Bijective f ∧ ∀ K : Set X, IsCompact K → IsHomeomorphOn f K :=
  Iff.rfl

/-- A map $f : X \to Y$ is a *witness of $CC$-normality* of $X$ if $Y$ is normal, $f$ is bijective,
and $f|_K : K \to f(K)$ is a homeomorphism for every countably compact subset $K \subseteq X$. -/
def IsCCNormalWitness (f : X → Y) : Prop :=
  NormalSpace Y ∧ Function.Bijective f ∧ ∀ K : Set X, IsCountablyCompact K → IsHomeomorphOn f K

@[simp, grind =]
lemma isCCNormalWitness_iff {f : X → Y} :
    IsCCNormalWitness f ↔
      NormalSpace Y ∧ Function.Bijective f ∧
        ∀ K : Set X, IsCountablyCompact K → IsHomeomorphOn f K :=
  Iff.rfl

/-- A map $f : X \to Y$ is a *witness of $L$-normality* of $X$ if $Y$ is normal, $f$ is bijective,
and $f|_K : K \to f(K)$ is a homeomorphism for every Lindelöf subset $K \subseteq X$. -/
def IsLNormalWitness (f : X → Y) : Prop :=
  NormalSpace Y ∧ Function.Bijective f ∧ ∀ K : Set X, IsLindelof K → IsHomeomorphOn f K

@[simp, grind =]
lemma isLNormalWitness_iff {f : X → Y} :
    IsLNormalWitness f ↔
      NormalSpace Y ∧ Function.Bijective f ∧ ∀ K : Set X, IsLindelof K → IsHomeomorphOn f K :=
  Iff.rfl

/-- A map $f : X \to Y$ is a *witness of $Ps$-normality* of $X$ if $Y$ is normal, $f$ is bijective,
and $f|_K : K \to f(K)$ is a homeomorphism for every pseudocompact subset $K \subseteq X$. -/
def IsPsNormalWitness (f : X → Y) : Prop :=
  NormalSpace Y ∧ Function.Bijective f ∧ ∀ K : Set X, IsPseudocompactSet K → IsHomeomorphOn f K

@[simp, grind =]
lemma isPsNormalWitness_iff {f : X → Y} :
    IsPsNormalWitness f ↔
      NormalSpace Y ∧ Function.Bijective f ∧
        ∀ K : Set X, IsPseudocompactSet K → IsHomeomorphOn f K :=
  Iff.rfl

/-- A map $f : X \to Y$ is a *witness of $C$-Tychonoffness* of $X$ if $Y$ is Tychonoff
(`T35Space Y`), $f$ is bijective, and $f|_K : K \to f(K)$ is a homeomorphism for every compact
subset $K \subseteq X$. -/
def IsCTychonoffWitness (f : X → Y) : Prop :=
  T35Space Y ∧ Function.Bijective f ∧ ∀ K : Set X, IsCompact K → IsHomeomorphOn f K

@[simp, grind =]
lemma isCTychonoffWitness_iff {f : X → Y} :
    IsCTychonoffWitness f ↔
      T35Space Y ∧ Function.Bijective f ∧ ∀ K : Set X, IsCompact K → IsHomeomorphOn f K :=
  Iff.rfl

/-- A map $f : X \to Y$ is a *witness of $L$-Tychonoffness* of $X$ if $Y$ is Tychonoff
(`T35Space Y`), $f$ is bijective, and $f|_K : K \to f(K)$ is a homeomorphism for every Lindelöf
subset $K \subseteq X$. -/
def IsLTychonoffWitness (f : X → Y) : Prop :=
  T35Space Y ∧ Function.Bijective f ∧ ∀ K : Set X, IsLindelof K → IsHomeomorphOn f K

@[simp, grind =]
lemma isLTychonoffWitness_iff {f : X → Y} :
    IsLTychonoffWitness f ↔
      T35Space Y ∧ Function.Bijective f ∧ ∀ K : Set X, IsLindelof K → IsHomeomorphOn f K :=
  Iff.rfl

/-- A map $f : X \to Y$ is a *witness of $Ps$-Tychonoffness* of $X$ if $Y$ is Tychonoff
(`T35Space Y`), $f$ is bijective, and $f|_K : K \to f(K)$ is a homeomorphism for every
pseudocompact subset $K \subseteq X$. -/
def IsPsTychonoffWitness (f : X → Y) : Prop :=
  T35Space Y ∧ Function.Bijective f ∧ ∀ K : Set X, IsPseudocompactSet K → IsHomeomorphOn f K

@[simp, grind =]
lemma isPsTychonoffWitness_iff {f : X → Y} :
    IsPsTychonoffWitness f ↔
      T35Space Y ∧ Function.Bijective f ∧
        ∀ K : Set X, IsPseudocompactSet K → IsHomeomorphOn f K :=
  Iff.rfl

end WitnessDefinitions

section SpaceDefinitions

/-- A space $X$ is *$C$-normal* if there exists a normal space $Y$ and a witness $f : X \to Y$ of
$C$-normality of $X$. -/
def IsCNormal (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type u) (_ : TopologicalSpace Y) (f : X → Y), IsCNormalWitness f

@[simp, grind =]
lemma isCNormal_iff (X : Type u) [TopologicalSpace X] :
    IsCNormal X ↔ ∃ (Y : Type u) (_ : TopologicalSpace Y) (f : X → Y), IsCNormalWitness f :=
  Iff.rfl

/-- A space $X$ is *$CC$-normal* if there exists a normal space $Y$ and a witness $f : X \to Y$ of
$CC$-normality of $X$. -/
def IsCCNormal (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type u) (_ : TopologicalSpace Y) (f : X → Y), IsCCNormalWitness f

@[simp, grind =]
lemma isCCNormal_iff (X : Type u) [TopologicalSpace X] :
    IsCCNormal X ↔ ∃ (Y : Type u) (_ : TopologicalSpace Y) (f : X → Y), IsCCNormalWitness f :=
  Iff.rfl

/-- A space $X$ is *$L$-normal* if there exists a normal space $Y$ and a witness $f : X \to Y$ of
$L$-normality of $X$. -/
def IsLNormal (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type u) (_ : TopologicalSpace Y) (f : X → Y), IsLNormalWitness f

@[simp, grind =]
lemma isLNormal_iff (X : Type u) [TopologicalSpace X] :
    IsLNormal X ↔ ∃ (Y : Type u) (_ : TopologicalSpace Y) (f : X → Y), IsLNormalWitness f :=
  Iff.rfl

/-- A space $X$ is *$Ps$-normal* if there exists a normal space $Y$ and a witness $f : X \to Y$ of
$Ps$-normality of $X$. -/
def IsPsNormal (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type u) (_ : TopologicalSpace Y) (f : X → Y), IsPsNormalWitness f

@[simp, grind =]
lemma isPsNormal_iff (X : Type u) [TopologicalSpace X] :
    IsPsNormal X ↔ ∃ (Y : Type u) (_ : TopologicalSpace Y) (f : X → Y), IsPsNormalWitness f :=
  Iff.rfl

/-- A space $X$ is *$C$-Tychonoff* if there exists a Tychonoff space $Y$ and a witness
$f : X \to Y$ of $C$-Tychonoffness of $X$. -/
def IsCTychonoff (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type u) (_ : TopologicalSpace Y) (f : X → Y), IsCTychonoffWitness f

@[simp, grind =]
lemma isCTychonoff_iff (X : Type u) [TopologicalSpace X] :
    IsCTychonoff X ↔
      ∃ (Y : Type u) (_ : TopologicalSpace Y) (f : X → Y), IsCTychonoffWitness f :=
  Iff.rfl

/-- A space $X$ is *$L$-Tychonoff* if there exists a Tychonoff space $Y$ and a witness
$f : X \to Y$ of $L$-Tychonoffness of $X$. -/
def IsLTychonoff (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type u) (_ : TopologicalSpace Y) (f : X → Y), IsLTychonoffWitness f

@[simp, grind =]
lemma isLTychonoff_iff (X : Type u) [TopologicalSpace X] :
    IsLTychonoff X ↔
      ∃ (Y : Type u) (_ : TopologicalSpace Y) (f : X → Y), IsLTychonoffWitness f :=
  Iff.rfl

/-- A space $X$ is *$Ps$-Tychonoff* if there exists a Tychonoff space $Y$ and a witness
$f : X \to Y$ of $Ps$-Tychonoffness of $X$. -/
def IsPsTychonoff (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type u) (_ : TopologicalSpace Y) (f : X → Y), IsPsTychonoffWitness f

@[simp, grind =]
lemma isPsTychonoff_iff (X : Type u) [TopologicalSpace X] :
    IsPsTychonoff X ↔
      ∃ (Y : Type u) (_ : TopologicalSpace Y) (f : X → Y), IsPsTychonoffWitness f :=
  Iff.rfl

end SpaceDefinitions

end Papers.arxiv_1907_08762

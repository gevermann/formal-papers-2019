module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Kumar Acharyya, Rakesh Bharati, and
   A. Deb Ray, "Rings and subrings of continuous functions with countable range",
   arXiv:1912.01826 (v1), https://arxiv.org/abs/1912.01826v1. Original paper copyright (c) 2019
   Sudip Kumar Acharyya, Rakesh Bharati, and A. Deb Ray, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Topology.Compactification.Poset
public import PaperLib.Topology.Compactification.StoneCechChar
public import Papers.arxiv_1912_01826.Defs

/-!
# Structure Spaces of Intermediate Rings and Banaschewski Compactification

Formalization of Section 2 of Acharyya, Bharati, and Deb Ray (*Rings and subrings of continuous
functions with countable range*, `arXiv:1912.01826v1`) under standard Lean axioms:

1. **Fixed maximal ideals and the canonical embedding $\psi_A : X \to \mathrm{Max}(A)$**:
   maximality of $M_{A,x} = \{f \in A \mid f(x) = 0\}$, classification of fixed maximal ideals of
   $A \in \Sigma_c(X)$, continuity and dense range of $\psi_A(x) = M_{A,x}$, inducingness on
   zero-dimensional spaces, and dense topological embedding on $T_0$ zero-dimensional spaces.
2. **Compact-space fixedness and structure space Hausdorffness**: every proper ideal of
   $A \in \Sigma_c(Y)$ on a compact space $Y$ is fixed, every prime ideal vanishes at a unique
   point on a compact $T_0$ zero-dimensional space, and $\mathrm{Max}(A)$ is compact Hausdorff
   with zero-product separation of distinct maximal ideals.
3. **$C$-extension property and Banaschewski compactification $\beta_0 X$**: universe-polymorphic
   definitions `HasCExtensionProperty` and `IsBanaschewskiCompactification`, dominance from the
   $C$-extension property, and uniqueness up to `TopologicalSpace.CompactificationEquiv`.
4. **Zero-dimensionality and Banaschewski equivalence of $\mathrm{Max}(A)$**: zero-dimensionality
   of $\mathrm{Max}(A)$ via clopen idempotent zero loci, the $C$-extension property of
   $(\psi_A, \mathrm{Max}(A))$ via prime ideal pullback in $C_c(Y)$, equivalence with
   $\beta_0 X$ independent of $A \in \Sigma_c(X)$, and equivalence with $\beta X$ when $X$ is
   strongly zero-dimensional (`ZeroDimensionalSpace (StoneCech X)`).

## Main declarations

- `Papers.arxiv_1912_01826.isMaximal_fixedMaximalIdeal`,
  `Papers.arxiv_1912_01826.isFixedIdeal_iff_exists_eq_fixedMaximalIdeal`,
  `Papers.arxiv_1912_01826.isFixedIdeal_and_isMaximal_iff`,
  `Papers.arxiv_1912_01826.IsCountableIntermediateRing.fixedMaximalMap`,
  `Papers.arxiv_1912_01826.IsCountableIntermediateRing.continuous_fixedMaximalMap`,
  `Papers.arxiv_1912_01826.IsCountableIntermediateRing.denseRange_fixedMaximalMap`,
  `Papers.arxiv_1912_01826.IsCountableIntermediateRing.isInducing_fixedMaximalMap`,
  `Papers.arxiv_1912_01826.IsCountableIntermediateRing.isDenseEmbedding_fixedMaximalMap`.
- `Papers.arxiv_1912_01826.isFixedIdeal_of_compactSpace`,
  `Papers.arxiv_1912_01826.exists_forall_eq_zero_of_ne_top`,
  `Papers.arxiv_1912_01826.exists_eq_fixedMaximalIdeal_of_isMaximal`,
  `Papers.arxiv_1912_01826.existsUnique_forall_eq_zero_of_isPrime`.
- `Papers.arxiv_1912_01826.compactSpace_maximalSpectrum`,
  `Papers.arxiv_1912_01826.t2Space_maximalSpectrum`,
  `Papers.arxiv_1912_01826.exists_mul_eq_zero_of_ne_maximal`.
- `Papers.arxiv_1912_01826.isHausdorffCompactification_fixedMaximalMap`,
  `Papers.arxiv_1912_01826.maximalSpectrumCompactification`.
- `Papers.arxiv_1912_01826.HasCExtensionProperty`,
  `Papers.arxiv_1912_01826.IsBanaschewskiCompactification`,
  `Papers.arxiv_1912_01826.HasCExtensionProperty.isBanaschewskiCompactification`,
  `Papers.arxiv_1912_01826.IsBanaschewskiCompactification.compactificationEquiv`.
- `Papers.arxiv_1912_01826.zeroDimensionalSpace_maximalSpectrum`,
  `Papers.arxiv_1912_01826.hasCExtensionProperty_fixedMaximalMap`,
  `Papers.arxiv_1912_01826.isBanaschewskiCompactification_fixedMaximalMap`,
  `Papers.arxiv_1912_01826.maximalSpectrumCompactificationEquiv`,
  `Papers.arxiv_1912_01826.mk_maximalSpectrumCompactification_eq`,
  `Papers.arxiv_1912_01826.maximalSpectrumCompactificationEquivStoneCech`,
  `Papers.arxiv_1912_01826.mk_maximalSpectrumCompactification_eq_top`,
  `Papers.arxiv_1912_01826.maximalSpectrumHomeomorphStoneCech`.

## Source correspondence

Source paper: `arXiv:1912.01826v1` (*Rings and subrings of continuous functions with countable
range*, by S. K. Acharyya, R. Bharati, and A. Deb Ray).

- Theorem 2.1 (`\label{t-2.1}`): `compactSpace_maximalSpectrum`, `t2Space_maximalSpectrum`,
  `exists_mul_eq_zero_of_ne_maximal`.
- Section 2, lines 110–111 (fixed maximal ideals and $\psi_A : X \to \mathrm{Max}(A)$):
  `isMaximal_fixedMaximalIdeal`, `isFixedIdeal_iff_exists_eq_fixedMaximalIdeal`,
  `isFixedIdeal_and_isMaximal_iff`, `IsCountableIntermediateRing.fixedMaximalMap`,
  `IsCountableIntermediateRing.continuous_fixedMaximalMap`,
  `IsCountableIntermediateRing.denseRange_fixedMaximalMap`,
  `IsCountableIntermediateRing.isInducing_fixedMaximalMap`,
  `IsCountableIntermediateRing.isDenseEmbedding_fixedMaximalMap`.
- Theorem 2.2 (`\label{t-2.2}`): `isHausdorffCompactification_fixedMaximalMap`,
  `maximalSpectrumCompactification`.
- Section 2, Definitions (lines 132–144): `HasCExtensionProperty`,
  `IsBanaschewskiCompactification`, `HasCExtensionProperty.isBanaschewskiCompactification`,
  `IsBanaschewskiCompactification.compactificationEquiv`.
- Theorem 2.7 (`\label{t-2.7}`):
  - Part (1): `zeroDimensionalSpace_maximalSpectrum`.
  - Part (2): `hasCExtensionProperty_fixedMaximalMap`,
    `isBanaschewskiCompactification_fixedMaximalMap`,
    `maximalSpectrumCompactificationEquiv`, `mk_maximalSpectrumCompactification_eq`.
  - Part (3): `maximalSpectrumCompactificationEquivStoneCech`,
    `mk_maximalSpectrumCompactification_eq_top`, `maximalSpectrumHomeomorphStoneCech`.
-/

@[expose] public section

namespace Papers.arxiv_1912_01826

open Filter Function Set Topology

universe u v w

/-! ### 1. Fixed maximal ideals and the canonical map $\psi_A : X \to \mathrm{Max}(A)$ -/

section FixedMaximalMap

variable {X : Type*} [TopologicalSpace X] (A : Subring C(X, ℝ))

/-- An ideal $I$ of a subring $A \le C(X, \mathbb{R})$ is fixed if and only if
$I \le M_{A,x}$ for some $x \in X$. -/
theorem isFixedIdeal_iff_exists_le_fixedMaximalIdeal {I : Ideal A} :
    ContinuousMap.IsFixedIdeal I ↔ ∃ x : X, I ≤ ContinuousMap.fixedMaximalIdeal A x := by
  rw [ContinuousMap.isFixedIdeal_iff_exists_forall]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, fun f hf ↦ hx f hf⟩, fun ⟨x, hx⟩ ↦ ⟨x, fun f hf ↦ hx hf⟩⟩

variable [IsCountableIntermediateRing A]

/-- In any countable-range intermediate ring $A \in \Sigma_c(X)$, the fixed ideal
$M_{A,x} = \{f \in A \mid f(x) = 0\}$ is maximal for every $x \in X$. -/
theorem isMaximal_fixedMaximalIdeal (x : X) : (ContinuousMap.fixedMaximalIdeal A x).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun r ↦
    ⟨⟨ContinuousMap.const X r, IsCountableIntermediateRing.const_mem r⟩, rfl⟩

/-- A maximal ideal $M \in \mathrm{Max}(A)$ of $A \in \Sigma_c(X)$ is fixed if and only if
$M = M_{A,x}$ for some $x \in X$. -/
theorem isFixedIdeal_iff_exists_eq_fixedMaximalIdeal (M : MaximalSpectrum A) :
    ContinuousMap.IsFixedIdeal M.asIdeal ↔
      ∃ x : X, M.asIdeal = ContinuousMap.fixedMaximalIdeal A x := by
  rw [isFixedIdeal_iff_exists_le_fixedMaximalIdeal]
  refine ⟨fun ⟨x, hle⟩ ↦ ⟨x, M.isMaximal.eq_of_le (isMaximal_fixedMaximalIdeal A x).ne_top hle⟩, ?_⟩
  rintro ⟨x, hx⟩
  exact ⟨x, hx.le⟩

/-- An ideal $I$ of $A \in \Sigma_c(X)$ is both fixed and maximal if and only if $I = M_{A,x}$ for
some $x \in X$. -/
theorem isFixedIdeal_and_isMaximal_iff {I : Ideal A} :
    ContinuousMap.IsFixedIdeal I ∧ I.IsMaximal ↔
      ∃ x : X, I = ContinuousMap.fixedMaximalIdeal A x := by
  refine ⟨fun ⟨hfix, hmax⟩ ↦ (isFixedIdeal_iff_exists_eq_fixedMaximalIdeal A ⟨I, hmax⟩).mp hfix, ?_⟩
  rintro ⟨x, rfl⟩
  exact ⟨ContinuousMap.isFixedIdeal_fixedMaximalIdeal A x, isMaximal_fixedMaximalIdeal A x⟩

namespace IsCountableIntermediateRing

/-- The canonical fixed-maximal-ideal map $\psi_A : X \to \mathrm{Max}(A)$ given by
$\psi_A(x) = M_{A,x}$. -/
def fixedMaximalMap (x : X) : MaximalSpectrum A :=
  ⟨ContinuousMap.fixedMaximalIdeal A x, isMaximal_fixedMaximalIdeal A x⟩

/-- Definitional unfolding of `IsCountableIntermediateRing.fixedMaximalMap`. -/
theorem fixedMaximalMap_def (x : X) :
    fixedMaximalMap A x =
      ⟨ContinuousMap.fixedMaximalIdeal A x, isMaximal_fixedMaximalIdeal A x⟩ :=
  rfl

@[simp, grind =]
theorem asIdeal_fixedMaximalMap (x : X) :
    (fixedMaximalMap A x).asIdeal = ContinuousMap.fixedMaximalIdeal A x :=
  rfl

/-- Membership of $f \in A$ in the fixed maximal ideal $\psi_A(x)$ holds iff $f(x) = 0$. -/
theorem mem_fixedMaximalMap_iff {x : X} {f : A} :
    f ∈ (fixedMaximalMap A x).asIdeal ↔ f.1 x = 0 :=
  Iff.rfl

/-- The preimage of the basic closed set $V_{\mathrm{max}}(\{f\})$ under $\psi_A$ is the zero
set $Z(f)$. -/
@[simp]
theorem preimage_zeroLocus_singleton_fixedMaximalMap (f : A) :
    fixedMaximalMap A ⁻¹' MaximalSpectrum.zeroLocus ({f} : Set A) = f.1.zeroSet := by
  ext x
  simp [MaximalSpectrum.mem_zeroLocus, ContinuousMap.mem_zeroSet_iff]

/-- The preimage of the basic open set $D_{\mathrm{max}}(f)$ under $\psi_A$ is the cozero set
$X \setminus Z(f)$. -/
@[simp]
theorem preimage_basicOpen_fixedMaximalMap (f : A) :
    fixedMaximalMap A ⁻¹' (MaximalSpectrum.basicOpen f : Set (MaximalSpectrum A)) =
      (f.1.zeroSet)ᶜ := by
  ext x
  simp [MaximalSpectrum.mem_basicOpen, ContinuousMap.mem_zeroSet_iff]

/-- For every topological space $X$ and $A \in \Sigma_c(X)$, the map
$\psi_A : X \to \mathrm{Max}(A)$ is continuous. -/
@[continuity, fun_prop]
theorem continuous_fixedMaximalMap : Continuous (fixedMaximalMap A) := by
  refine MaximalSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr ?_
  rintro _ ⟨f, rfl⟩
  rw [preimage_basicOpen_fixedMaximalMap]
  exact f.1.isClosed_zeroSet.isOpen_compl

/-- The vanishing ideal of $\psi_A(X)$ in $A \in \Sigma_c(X)$ is the zero ideal $\bot$. -/
@[simp]
theorem vanishingIdeal_range_fixedMaximalMap :
    MaximalSpectrum.vanishingIdeal (Set.range (fixedMaximalMap A)) = ⊥ := by
  ext f
  rw [MaximalSpectrum.mem_vanishingIdeal, Submodule.mem_bot]
  refine ⟨fun h ↦ Subtype.ext (ContinuousMap.ext fun x ↦ h (fixedMaximalMap A x) ⟨x, rfl⟩), ?_⟩
  rintro rfl _ ⟨x, rfl⟩
  rfl

/-- For every topological space $X$ and $A \in \Sigma_c(X)$, the image $\psi_A(X)$ is dense in
$\mathrm{Max}(A)$. -/
theorem denseRange_fixedMaximalMap : DenseRange (fixedMaximalMap A) := by
  rw [DenseRange, dense_iff_closure_eq, ← MaximalSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    vanishingIdeal_range_fixedMaximalMap, Submodule.bot_coe]
  ext M
  simp [MaximalSpectrum.mem_zeroLocus]

/-- On a zero-dimensional space $X$, $\psi_A : X \to \mathrm{Max}(A)$ is a topological inducing
map. -/
theorem isInducing_fixedMaximalMap [ZeroDimensionalSpace X] :
    Topology.IsInducing (fixedMaximalMap A) := by
  rw [isInducing_iff_nhds]
  intro x
  refine Filter.ext fun S ↦ ?_
  rw [Filter.mem_comap]
  refine ⟨fun hS ↦ ?_, fun ⟨U, hU, hUS⟩ ↦
    Filter.mem_of_superset ((continuous_fixedMaximalMap A).continuousAt hU) hUS⟩
  obtain ⟨W, ⟨Z, hZ, rfl⟩, hxZ, hZS⟩ :=
    isTopologicalBasis_compl_countableZeroSets.mem_nhds_iff.mp hS
  have hZ_img : Z ∈ {Z' : Set X | ∃ f : A, f.1.zeroSet = Z'} := by
    rw [image_zeroSet_eq_countableZeroSets]
    exact hZ
  obtain ⟨f, rfl⟩ := hZ_img
  refine ⟨(MaximalSpectrum.basicOpen f : Set (MaximalSpectrum A)),
    (MaximalSpectrum.basicOpen f).isOpen.mem_nhds ?_, ?_⟩
  · change f ∉ (fixedMaximalMap A x).asIdeal
    simpa [mem_fixedMaximalMap_iff] using hxZ
  · rw [preimage_basicOpen_fixedMaximalMap]
    exact hZS

/-- On a $T_0$ zero-dimensional space $X$, $\psi_A : X \to \mathrm{Max}(A)$ is injective. -/
theorem injective_fixedMaximalMap [ZeroDimensionalSpace X] [T0Space X] :
    Function.Injective (fixedMaximalMap A) :=
  (isInducing_fixedMaximalMap A).isEmbedding.injective

/-- On a $T_0$ zero-dimensional space $X$, $\psi_A : X \to \mathrm{Max}(A)$ is a topological
embedding. -/
theorem isEmbedding_fixedMaximalMap [ZeroDimensionalSpace X] [T0Space X] :
    Topology.IsEmbedding (fixedMaximalMap A) :=
  (isInducing_fixedMaximalMap A).isEmbedding

/-- On a $T_0$ zero-dimensional space $X$, $\psi_A : X \to \mathrm{Max}(A)$ is a dense topological
embedding. -/
theorem isDenseEmbedding_fixedMaximalMap [ZeroDimensionalSpace X] [T0Space X] :
    IsDenseEmbedding (fixedMaximalMap A) :=
  { isEmbedding_fixedMaximalMap A with dense := denseRange_fixedMaximalMap A }

end IsCountableIntermediateRing

end FixedMaximalMap

/-! ### 2. Compact-space fixedness, unique prime vanishing, and Theorem 2.1 -/

section CompactFixedAndGelfand

/-- On a compact topological space $Y$, every proper ideal $I$ of $A \in \Sigma_c(Y)$ is fixed. -/
theorem isFixedIdeal_of_compactSpace {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {A : Subring C(Y, ℝ)} [IsCountableIntermediateRing A] {I : Ideal A} (hI : I ≠ ⊤) :
    ContinuousMap.IsFixedIdeal I := by
  by_contra hnot
  rw [ContinuousMap.isFixedIdeal_def, Set.not_nonempty_iff_eq_empty] at hnot
  have hcov : (Set.univ : Set Y) ⊆ ⋃ f ∈ (I : Set A), (f.1.zeroSet)ᶜ := by
    intro y _
    by_contra hy
    simp only [Set.mem_iUnion, Set.mem_compl_iff, not_exists, not_not] at hy
    have hy_in : y ∈ ⋂ f ∈ I, f.1.zeroSet := by
      simp only [Set.mem_iInter]
      exact fun f hf ↦ hy f hf
    rw [hnot] at hy_in
    exact hy_in
  obtain ⟨s, hsI, hs_fin, hscov⟩ := isCompact_univ.elim_finite_subcover_image
    (fun f _ ↦ f.1.isClosed_zeroSet.isOpen_compl) hcov
  let u : A := ∑ f ∈ hs_fin.toFinset, f ^ 2
  have huI : u ∈ I := I.sum_mem fun f hf ↦
    I.pow_mem_of_mem (hsI (hs_fin.mem_toFinset.mp hf)) 2 (by omega)
  have hu_pos : ∀ y : Y, 0 < u.1 y := by
    intro y
    have hy_in : y ∈ ⋃ f ∈ s, (f.1.zeroSet)ᶜ := hscov (Set.mem_univ y)
    simp only [Set.mem_iUnion, Set.mem_compl_iff, ContinuousMap.mem_zeroSet_iff] at hy_in
    obtain ⟨f, hfs, hfy⟩ := hy_in
    have hsum_eq : u.1 y = ∑ g ∈ hs_fin.toFinset, (g.1 y) ^ 2 := by
      change ((∑ g ∈ hs_fin.toFinset, g ^ 2 : A) : C(Y, ℝ)) y = _
      push_cast
      simp
    rw [hsum_eq]
    exact Finset.sum_pos' (fun g _ ↦ sq_nonneg (g.1 y))
      ⟨f, hs_fin.mem_toFinset.mpr hfs, sq_pos_of_ne_zero hfy⟩
  have hu_ne : ∀ y : Y, u.1 y ≠ 0 := fun y ↦ (hu_pos y).ne'
  let vC : C(Y, ℝ) := ⟨fun y ↦ (u.1 y)⁻¹, u.1.continuous.inv₀ hu_ne⟩
  have hv_mem : vC ∈ A := by
    refine IsCountableIntermediateRing.mem_of_mem_countableBoundedSubring ⟨?_, ?_⟩
    · refine ((IsCountableIntermediateRing.countable_range u).image Inv.inv).mono ?_
      rintro _ ⟨y, rfl⟩
      exact ⟨u.1 y, ⟨y, rfl⟩, rfl⟩
    · exact ContinuousMap.mem_boundedSubring_iff_isBounded_range.mpr
        ((isCompact_univ.image vC.continuous).isBounded.subset fun _ ⟨y, hy⟩ ↦
          ⟨y, Set.mem_univ y, hy⟩)
  let v : A := ⟨vC, hv_mem⟩
  have huv : u * v = 1 := by
    ext y
    change u.1 y * (u.1 y)⁻¹ = 1
    exact mul_inv_cancel₀ (hu_ne y)
  exact hI (Ideal.eq_top_of_isUnit_mem I (huv ▸ I.mul_mem_right v huI) isUnit_one)

/-- On a compact topological space $Y$, every proper ideal $I$ of $A \in \Sigma_c(Y)$ vanishes at
some point $y \in Y$. -/
theorem exists_forall_eq_zero_of_ne_top {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {A : Subring C(Y, ℝ)} [IsCountableIntermediateRing A] {I : Ideal A} (hI : I ≠ ⊤) :
    ∃ y : Y, ∀ f ∈ I, f.1 y = 0 :=
  ContinuousMap.isFixedIdeal_iff_exists_forall.mp (isFixedIdeal_of_compactSpace hI)

/-- On a compact topological space $Y$, every maximal ideal of $A \in \Sigma_c(Y)$ is of the form
$M_{A,y}$ for some $y \in Y$. -/
theorem exists_eq_fixedMaximalIdeal_of_isMaximal {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (A : Subring C(Y, ℝ)) [IsCountableIntermediateRing A] {M : Ideal A} (hM : M.IsMaximal) :
    ∃ y : Y, M = ContinuousMap.fixedMaximalIdeal A y :=
  (isFixedIdeal_and_isMaximal_iff A).mp ⟨isFixedIdeal_of_compactSpace hM.ne_top, hM⟩

/-- On a compact $T_0$ zero-dimensional space $Y$, every prime ideal $P$ of $A \in \Sigma_c(Y)$
vanishes at a unique point $y \in Y$. -/
theorem existsUnique_forall_eq_zero_of_isPrime {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [ZeroDimensionalSpace Y] [T0Space Y] {A : Subring C(Y, ℝ)} [IsCountableIntermediateRing A]
    {P : Ideal A} (hP : P.IsPrime) :
    ∃! y : Y, ∀ g ∈ P, g.1 y = 0 := by
  obtain ⟨y, hy⟩ := exists_forall_eq_zero_of_ne_top hP.ne_top
  refine ⟨y, hy, fun y' hy' ↦ ?_⟩
  have hle' : P ≤ ContinuousMap.fixedMaximalIdeal A y' := fun g hg ↦ hy' g hg
  have hle : P ≤ ContinuousMap.fixedMaximalIdeal A y := fun g hg ↦ hy g hg
  have hmax_eq : ContinuousMap.fixedMaximalIdeal A y' = ContinuousMap.fixedMaximalIdeal A y :=
    Ring.IsGelfandRing.unique_maximal_of_isPrime hP
      (isMaximal_fixedMaximalIdeal A y') (isMaximal_fixedMaximalIdeal A y) hle' hle
  exact IsCountableIntermediateRing.injective_fixedMaximalMap A (MaximalSpectrum.ext hmax_eq)

section StructureSpaceT2

variable {X : Type*} [TopologicalSpace X] (A : Subring C(X, ℝ))

/-- **Theorem 2.1 (compactness)**: the maximal spectrum $\mathrm{Max}(A)$ of any
$A \le C(X, \mathbb{R})$ is quasi-compact. -/
theorem compactSpace_maximalSpectrum : CompactSpace (MaximalSpectrum A) :=
  inferInstance

variable [IsCountableIntermediateRing A]

/-- **Theorem 2.1 (Hausdorffness)**: the maximal spectrum $\mathrm{Max}(A)$ of any
$A \in \Sigma_c(X)$ is Hausdorff ($T_2$). -/
theorem t2Space_maximalSpectrum : T2Space (MaximalSpectrum A) :=
  inferInstance

/-- **Theorem 2.1 (zero-product separation)**: any two distinct maximal ideals $M_1 \neq M_2$ of
$A \in \Sigma_c(X)$ admit elements $a \notin M_1$ and $b \notin M_2$ with $ab = 0$. -/
theorem exists_mul_eq_zero_of_ne_maximal {M₁ M₂ : Ideal A}
    (hM₁ : M₁.IsMaximal) (hM₂ : M₂.IsMaximal) (hne : M₁ ≠ M₂) :
    ∃ a b : A, a ∉ M₁ ∧ b ∉ M₂ ∧ a * b = 0 :=
  Ring.IsGelfandRing.exists_mul_eq_zero_of_ne_maximal hM₁ hM₂ hne

end StructureSpaceT2

end CompactFixedAndGelfand

/-! ### 3. Hausdorff compactification $(\psi_A, \mathrm{Max}(A))$ and Banaschewski property -/

section BanaschewskiDefs

/-- For a topological space $X$ and a map $\alpha : X \to K$, `HasCExtensionProperty α` asserts
that every continuous map $f : X \to Y$ into a compact Hausdorff zero-dimensional space
$Y : \mathrm{Type}\ u$ extends uniquely to a continuous map $g : K \to Y$ with $g \circ \alpha = f$.
-/
def HasCExtensionProperty {X : Type u} {K : Type v}
    [TopologicalSpace X] [TopologicalSpace K] (α : X → K) : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [ZeroDimensionalSpace Y]
    (f : X → Y), Continuous f → ∃! g : K → Y, Continuous g ∧ g ∘ α = f

/-- A map $\alpha : X \to K$ is a *Banaschewski compactification* of $X$ if $(K, \alpha)$ is a
zero-dimensional Hausdorff compactification of $X$ dominating every zero-dimensional Hausdorff
compactification $(Y, \gamma)$ of $X$ ($Y : \mathrm{Type}\ u$). -/
def IsBanaschewskiCompactification {X : Type u} {K : Type v}
    [TopologicalSpace X] [TopologicalSpace K] (α : X → K) : Prop :=
  TopologicalSpace.IsHausdorffCompactification α ∧ ZeroDimensionalSpace K ∧
    ∀ (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [ZeroDimensionalSpace Y]
      (γ : X → Y), TopologicalSpace.IsHausdorffCompactification γ →
        ∃ q : K → Y, Continuous q ∧ q ∘ α = γ

/-- Any zero-dimensional Hausdorff compactification enjoying the $C$-extension property is a
Banaschewski compactification. -/
theorem HasCExtensionProperty.isBanaschewskiCompactification {X : Type u} {K : Type v}
    [TopologicalSpace X] [TopologicalSpace K] {α : X → K}
    (hext : HasCExtensionProperty α)
    (hα : TopologicalSpace.IsHausdorffCompactification α) [ZeroDimensionalSpace K] :
    IsBanaschewskiCompactification α :=
  ⟨hα, ‹ZeroDimensionalSpace K›, fun Y _ _ _ _ γ hγ ↦
    let ⟨q, hq, _⟩ := hext Y γ hγ.continuous; ⟨q, hq⟩⟩

/-- Any two same-universe Banaschewski compactifications $(K_1, \alpha_1)$ and $(K_2, \alpha_2)$
of $X$ are canonically equivalent via `TopologicalSpace.CompactificationEquiv`. -/
noncomputable def IsBanaschewskiCompactification.compactificationEquiv {X : Type u}
    {K₁ : Type u} {K₂ : Type u} [TopologicalSpace X] [TopologicalSpace K₁] [TopologicalSpace K₂]
    {α₁ : X → K₁} {α₂ : X → K₂}
    (h₁ : IsBanaschewskiCompactification α₁) (h₂ : IsBanaschewskiCompactification α₂) :
    TopologicalSpace.CompactificationEquiv α₁ α₂ := by
  have := h₁.1.compactSpace; have := h₁.1.t2Space; have := h₁.2.1
  have := h₂.1.compactSpace; have := h₂.1.t2Space; have := h₂.2.1
  let q₁₂ : K₁ → K₂ := (h₁.2.2 K₂ α₂ h₂.1).choose
  have hq₁₂ : Continuous q₁₂ ∧ q₁₂ ∘ α₁ = α₂ := (h₁.2.2 K₂ α₂ h₂.1).choose_spec
  let q₂₁ : K₂ → K₁ := (h₂.2.2 K₁ α₁ h₁.1).choose
  have hq₂₁ : Continuous q₂₁ ∧ q₂₁ ∘ α₂ = α₁ := (h₂.2.2 K₁ α₁ h₁.1).choose_spec
  have hleft : q₂₁ ∘ q₁₂ = id := h₁.1.eq_of_continuous_comp_eq h₁.1
    (hq₂₁.1.comp hq₁₂.1) continuous_id (by rw [Function.comp_assoc, hq₁₂.2, hq₂₁.2]) rfl
  have hright : q₁₂ ∘ q₂₁ = id := h₂.1.eq_of_continuous_comp_eq h₂.1
    (hq₁₂.1.comp hq₂₁.1) continuous_id (by rw [Function.comp_assoc, hq₂₁.2, hq₁₂.2]) rfl
  exact ⟨⟨⟨q₁₂, q₂₁, congrFun hleft, congrFun hright⟩, hq₁₂.1, hq₂₁.1⟩, hq₁₂.2⟩

end BanaschewskiDefs

section MaximalSpectrumCompactification

variable {X : Type u} [TopologicalSpace X] [ZeroDimensionalSpace X] [T0Space X]
  (A : Subring C(X, ℝ)) [IsCountableIntermediateRing A]

/-- **Theorem 2.2**: for every $T_0$ zero-dimensional space $X$ and every $A \in \Sigma_c(X)$,
the pair $(\psi_A, \mathrm{Max}(A))$ is a Hausdorff compactification of $X$. -/
theorem isHausdorffCompactification_fixedMaximalMap :
    TopologicalSpace.IsHausdorffCompactification
      (IsCountableIntermediateRing.fixedMaximalMap A) :=
  ⟨compactSpace_maximalSpectrum A, t2Space_maximalSpectrum A,
    IsCountableIntermediateRing.isDenseEmbedding_fixedMaximalMap A⟩

/-- The structure space $\mathrm{Max}(A)$ packaged as a bundled
`TopologicalSpace.HausdorffCompactification X`. -/
def maximalSpectrumCompactification : TopologicalSpace.HausdorffCompactification X :=
  TopologicalSpace.HausdorffCompactification.ofIsHausdorffCompactification
    (isHausdorffCompactification_fixedMaximalMap A)

@[simp]
theorem carrier_maximalSpectrumCompactification :
    (maximalSpectrumCompactification A : Type u) = MaximalSpectrum A :=
  rfl

@[simp]
theorem emb_maximalSpectrumCompactification :
    (maximalSpectrumCompactification A).emb =
      IsCountableIntermediateRing.fixedMaximalMap A :=
  rfl

end MaximalSpectrumCompactification

/-! ### 4. Zero-dimensionality and Banaschewski equivalence of $\mathrm{Max}(A)$ (Theorem 2.7) -/

section Theorem2_7

section Part1

variable {X : Type*} [TopologicalSpace X] (A : Subring C(X, ℝ))

/-- For an idempotent element $e \in A$, the maximal zero locus $V_{\mathrm{max}}(\{e\})$ is
clopen in $\mathrm{Max}(A)$ (as the complement of $V_{\mathrm{max}}(\{1 - e\})$). -/
theorem isClopen_zeroLocus_singleton_of_isIdempotentElem {e : A} (he : IsIdempotentElem e) :
    IsClopen (MaximalSpectrum.zeroLocus ({e} : Set A)) := by
  refine ⟨MaximalSpectrum.isClosed_zeroLocus {e}, ?_⟩
  have hcompl : MaximalSpectrum.zeroLocus ({e} : Set A) =
      (MaximalSpectrum.zeroLocus ({1 - e} : Set A))ᶜ := by
    ext M
    simp only [MaximalSpectrum.mem_zeroLocus, Set.singleton_subset_iff, Set.mem_compl_iff]
    refine ⟨fun heM h1eM ↦ ?_, fun h1eM ↦ ?_⟩
    · have h1 : (1 : A) ∈ M.asIdeal := by
        simpa using M.asIdeal.add_mem heM h1eM
      exact M.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem M.asIdeal h1 isUnit_one)
    · have hmul : e * (1 - e) ∈ M.asIdeal := by
        have h0 : e * (1 - e) = 0 := by
          rw [mul_sub, mul_one, he.eq, sub_self]
        rw [h0]
        exact M.asIdeal.zero_mem
      exact (M.isMaximal.isPrime.mem_or_mem hmul).resolve_right h1eM
  rw [hcompl]
  exact (MaximalSpectrum.isClosed_zeroLocus {1 - e}).isOpen_compl

variable [IsCountableIntermediateRing A]

/-- **Theorem 2.7 (1)**: the maximal spectrum $\mathrm{Max}(A)$ of any $A \in \Sigma_c(X)$ is a
zero-dimensional topological space. -/
theorem zeroDimensionalSpace_maximalSpectrum : ZeroDimensionalSpace (MaximalSpectrum A) := by
  rw [zeroDimensionalSpace_iff_nhds_hasBasis_isClopen]
  intro M
  refine (MaximalSpectrum.isTopologicalBasis_basic_opens.nhds_hasBasis).to_hasBasis' ?_ ?_
  · rintro _ ⟨⟨f, rfl⟩, hfM⟩
    have hf_notMem : f ∉ M.asIdeal := hfM
    have hsup : M.asIdeal ⊔ Ideal.span ({f} : Set A) = ⊤ :=
      M.isMaximal.1.2 (M.asIdeal ⊔ Ideal.span ({f} : Set A))
        (lt_of_le_of_ne le_sup_left fun h ↦
          hf_notMem (h ▸ Submodule.mem_sup_right (Ideal.subset_span rfl)))
    have h1 : (1 : A) ∈ M.asIdeal ⊔ Ideal.span ({f} : Set A) := by
      rw [hsup]
      exact Submodule.mem_top
    obtain ⟨g, hgM, k, hk_span, hgk⟩ := Submodule.mem_sup.mp h1
    obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton'.mp hk_span
    have h1g : 1 - g = h * f := (eq_sub_iff_add_eq'.mpr hgk).symm
    obtain ⟨e, he_idem, ⟨u, he_eq⟩, ⟨v, h1e_eq⟩⟩ :=
      IsCountableIntermediateRing.exists_isIdempotentElem_dvd A g
    refine ⟨MaximalSpectrum.zeroLocus ({e} : Set A),
      ⟨isClopen_zeroLocus_singleton_of_isIdempotentElem A he_idem, ?_⟩, ?_⟩
    · simp only [MaximalSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
      exact he_eq ▸ M.asIdeal.mul_mem_right u hgM
    · intro N hNe
      have heN : e ∈ N.asIdeal := hNe (Set.mem_singleton e)
      change f ∉ N.asIdeal
      intro hfN
      have h1gN : 1 - g ∈ N.asIdeal := h1g ▸ N.asIdeal.mul_mem_left h hfN
      have h1eN : 1 - e ∈ N.asIdeal := h1e_eq ▸ N.asIdeal.mul_mem_right v h1gN
      have h1N : (1 : A) ∈ N.asIdeal := by
        simpa using N.asIdeal.add_mem heN h1eN
      exact N.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem N.asIdeal h1N isUnit_one)
  · rintro S ⟨hS_clopen, hMS⟩
    exact hS_clopen.isOpen.mem_nhds hMS

end Part1

section CExtension

variable {X : Type u} [TopologicalSpace X]

private def pullbackCountableRangeHom (A : Subring C(X, ℝ)) [IsCountableIntermediateRing A]
    {Y : Type u} [TopologicalSpace Y] [CompactSpace Y] (f : C(X, Y)) :
    countableRangeSubring Y →+* A where
  toFun g :=
    ⟨g.1.comp f, IsCountableIntermediateRing.mem_of_mem_countableBoundedSubring
      (comp_mem_countableBoundedSubring_of_compactSpace g.2 f)⟩
  map_one' := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
  map_zero' := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
  map_add' _ _ := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)

private theorem existsUnique_zero_of_pullback (A : Subring C(X, ℝ))
    [IsCountableIntermediateRing A] {Y : Type u} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [ZeroDimensionalSpace Y] (f : C(X, Y)) (M : MaximalSpectrum A) :
    ∃! y : Y, ∀ g : countableRangeSubring Y, pullbackCountableRangeHom A f g ∈ M.asIdeal →
      g.1 y = 0 :=
  existsUnique_forall_eq_zero_of_isPrime
    (M.isMaximal.isPrime.comap (pullbackCountableRangeHom A f))

/-- **Theorem 2.7 (2a)**: for any topological space $X$ and $A \in \Sigma_c(X)$, the canonical map
$\psi_A : X \to \mathrm{Max}(A)$ enjoys the $C$-extension property. -/
theorem hasCExtensionProperty_fixedMaximalMap (A : Subring C(X, ℝ))
    [IsCountableIntermediateRing A] :
    HasCExtensionProperty (IsCountableIntermediateRing.fixedMaximalMap A) := by
  intro Y _ _ _ _ f hf
  let fC : C(X, Y) := ⟨f, hf⟩
  let fExt : MaximalSpectrum A → Y := fun M ↦ (existsUnique_zero_of_pullback A fC M).choose
  have hfExt_spec : ∀ M : MaximalSpectrum A,
      (∀ g : countableRangeSubring Y, pullbackCountableRangeHom A fC g ∈ M.asIdeal →
        g.1 (fExt M) = 0) ∧
        ∀ y' : Y, (∀ g : countableRangeSubring Y, pullbackCountableRangeHom A fC g ∈ M.asIdeal →
          g.1 y' = 0) → y' = fExt M :=
    fun M ↦ (existsUnique_zero_of_pullback A fC M).choose_spec
  have hcomm : fExt ∘ IsCountableIntermediateRing.fixedMaximalMap A = f := by
    funext x
    refine ((hfExt_spec (IsCountableIntermediateRing.fixedMaximalMap A x)).2 (f x) ?_).symm
    intro g hg
    exact hg
  have hcont : Continuous fExt := by
    rw [continuous_iff_continuousAt]
    intro M
    rw [ContinuousAt, tendsto_nhds]
    intro W hW hMW
    obtain ⟨V, hVc, hyV, hVW⟩ := exists_isClopen_mem_of_isOpen hW hMW
    obtain ⟨g₁, hg₁_bdd, hg₁_one, hg₁_zero, _, _⟩ :=
      exists_mem_countableBoundedSubring_eq_one_eq_zero_of_isClopen hVc
    obtain ⟨g₂, hg₂_bdd, hg₂_one, hg₂_zero, _, _⟩ :=
      exists_mem_countableBoundedSubring_eq_one_eq_zero_of_isClopen hVc.compl
    let g₁C : countableRangeSubring Y :=
      ⟨g₁, countableBoundedSubring_le_countableRangeSubring Y hg₁_bdd⟩
    let g₂C : countableRangeSubring Y :=
      ⟨g₂, countableBoundedSubring_le_countableRangeSubring Y hg₂_bdd⟩
    have hg₁₂ : g₁C * g₂C = 0 := by
      ext y
      change g₁ y * g₂ y = 0
      by_cases hy : y ∈ V
      · simp [hg₂_zero y (not_not.mpr hy)]
      · simp [hg₁_zero y hy]
    have hg₁_notMem : pullbackCountableRangeHom A fC g₁C ∉ M.asIdeal := by
      intro hmem
      have h0 : g₁ (fExt M) = 0 := (hfExt_spec M).1 g₁C hmem
      linarith [hg₁_one (fExt M) hyV]
    refine Filter.mem_of_superset
      ((MaximalSpectrum.basicOpen (pullbackCountableRangeHom A fC g₁C)).isOpen.mem_nhds
        hg₁_notMem) ?_
    intro N hN
    have hg₁N : g₁C ∉ N.asIdeal.comap (pullbackCountableRangeHom A fC) := hN
    have hprodN : g₁C * g₂C ∈ N.asIdeal.comap (pullbackCountableRangeHom A fC) := by
      rw [hg₁₂]
      exact (N.asIdeal.comap (pullbackCountableRangeHom A fC)).zero_mem
    have hg₂N : pullbackCountableRangeHom A fC g₂C ∈ N.asIdeal :=
      ((N.isMaximal.isPrime.comap (pullbackCountableRangeHom A fC)).mem_or_mem
        hprodN).resolve_left hg₁N
    have hg₂_eq0 : g₂ (fExt N) = 0 := (hfExt_spec N).1 g₂C hg₂N
    by_cases hNV : fExt N ∈ V
    · exact hVW hNV
    · linarith [hg₂_one (fExt N) hNV]
  refine ⟨fExt, ⟨hcont, hcomm⟩, fun g ⟨hg_cont, hg_comm⟩ ↦ ?_⟩
  exact hg_cont.ext_on (IsCountableIntermediateRing.denseRange_fixedMaximalMap A) hcont
    fun _ ⟨x, hx⟩ ↦ hx ▸ (congrFun hg_comm x).trans (congrFun hcomm x).symm

end CExtension

section BanaschewskiEquiv

variable {X : Type u} [TopologicalSpace X] [ZeroDimensionalSpace X] [T0Space X]

/-- **Theorem 2.7 (2b)**: for every $T_0$ zero-dimensional space $X$ and $A \in \Sigma_c(X)$,
$(\psi_A, \mathrm{Max}(A))$ is a Banaschewski compactification of $X$. -/
theorem isBanaschewskiCompactification_fixedMaximalMap (A : Subring C(X, ℝ))
    [IsCountableIntermediateRing A] :
    IsBanaschewskiCompactification (IsCountableIntermediateRing.fixedMaximalMap A) :=
  have := zeroDimensionalSpace_maximalSpectrum A
  (hasCExtensionProperty_fixedMaximalMap A).isBanaschewskiCompactification
    (isHausdorffCompactification_fixedMaximalMap A)

/-- **Theorem 2.7 (2c)**: for any two intermediate rings $A, B \in \Sigma_c(X)$ on a $T_0$
zero-dimensional space $X$, $(\psi_A, \mathrm{Max}(A))$ and $(\psi_B, \mathrm{Max}(B))$ are
canonically equivalent Hausdorff compactifications of $X$. -/
noncomputable def maximalSpectrumCompactificationEquiv
    (A B : Subring C(X, ℝ)) [IsCountableIntermediateRing A] [IsCountableIntermediateRing B] :
    TopologicalSpace.CompactificationEquiv
      (IsCountableIntermediateRing.fixedMaximalMap A)
      (IsCountableIntermediateRing.fixedMaximalMap B) :=
  (isBanaschewskiCompactification_fixedMaximalMap A).compactificationEquiv
    (isBanaschewskiCompactification_fixedMaximalMap B)

/-- In `TopologicalSpace.CompactificationClass X`, all intermediate rings $A, B \in \Sigma_c(X)$
yield the same compactification class. -/
theorem mk_maximalSpectrumCompactification_eq_of_isCountableIntermediateRing
    (A B : Subring C(X, ℝ)) [IsCountableIntermediateRing A] [IsCountableIntermediateRing B] :
    TopologicalSpace.CompactificationClass.mk (maximalSpectrumCompactification A) =
      TopologicalSpace.CompactificationClass.mk (maximalSpectrumCompactification B) :=
  TopologicalSpace.CompactificationClass.mk_eq_mk_iff.mpr
    ⟨⟨(maximalSpectrumCompactificationEquiv A B).toHomeomorph,
      (maximalSpectrumCompactificationEquiv A B).apply_iota⟩⟩

/-- **Theorem 2.7 (2d)**: in `TopologicalSpace.CompactificationClass X`, the structure space of
every $A \in \Sigma_c(X)$ has the same compactification class as that of $C_c(X)$. -/
theorem mk_maximalSpectrumCompactification_eq
    (A : Subring C(X, ℝ)) [IsCountableIntermediateRing A] :
    TopologicalSpace.CompactificationClass.mk (maximalSpectrumCompactification A) =
      TopologicalSpace.CompactificationClass.mk
        (maximalSpectrumCompactification (countableRangeSubring X)) :=
  mk_maximalSpectrumCompactification_eq_of_isCountableIntermediateRing A (countableRangeSubring X)

/-- When $X$ is strongly zero-dimensional (`ZeroDimensionalSpace (StoneCech X)`), the
Stone--Čech compactification $(\beta X, \eta_X)$ is a Banaschewski compactification of $X$. -/
theorem isBanaschewskiCompactification_stoneCechUnit
    [ZeroDimensionalSpace (StoneCech X)] :
    IsBanaschewskiCompactification (stoneCechUnit : X → StoneCech X) := by
  have : T35Space X :=
    (isHausdorffCompactification_fixedMaximalMap (countableRangeSubring X)).t35Space
  refine ⟨TopologicalSpace.isHausdorffCompactification_stoneCechUnit, ‹_›,
    fun Y _ _ _ _ γ hγ ↦ ?_⟩
  obtain ⟨q, hq, _⟩ := hγ.existsUnique_continuous_stoneCech_comp_eq
  exact ⟨q, hq⟩

/-- **Theorem 2.7 (3a)**: when $X$ is strongly zero-dimensional
(`ZeroDimensionalSpace (StoneCech X)`), $(\psi_A, \mathrm{Max}(A))$ is equivalent as a Hausdorff
compactification to $(\beta X, \eta_X)$. -/
noncomputable def maximalSpectrumCompactificationEquivStoneCech
    (A : Subring C(X, ℝ)) [IsCountableIntermediateRing A] [ZeroDimensionalSpace (StoneCech X)] :
    TopologicalSpace.CompactificationEquiv
      (IsCountableIntermediateRing.fixedMaximalMap A) (stoneCechUnit : X → StoneCech X) :=
  (isBanaschewskiCompactification_fixedMaximalMap A).compactificationEquiv
    isBanaschewskiCompactification_stoneCechUnit

/-- **Theorem 2.7 (3b)**: when $X$ is strongly zero-dimensional, the compactification class of
$\mathrm{Max}(A)$ equals the top element $\top = [\beta X, \eta_X]$ of
`TopologicalSpace.CompactificationClass X`. -/
theorem mk_maximalSpectrumCompactification_eq_top
    (A : Subring C(X, ℝ)) [IsCountableIntermediateRing A] [ZeroDimensionalSpace (StoneCech X)] :
    have : T35Space X := (isHausdorffCompactification_fixedMaximalMap A).t35Space
    TopologicalSpace.CompactificationClass.mk (maximalSpectrumCompactification A) =
      (⊤ : TopologicalSpace.CompactificationClass X) := by
  have : T35Space X := (isHausdorffCompactification_fixedMaximalMap A).t35Space
  rw [TopologicalSpace.CompactificationClass.eq_top_iff_nonempty_equiv_stoneCech]
  exact ⟨⟨(maximalSpectrumCompactificationEquivStoneCech A).toHomeomorph,
    (maximalSpectrumCompactificationEquivStoneCech A).apply_iota⟩⟩

/-- **Theorem 2.7 (3c)**: when $X$ is strongly zero-dimensional, $\mathrm{Max}(A)$ is canonically
homeomorphic to `StoneCech X`. -/
noncomputable def maximalSpectrumHomeomorphStoneCech
    (A : Subring C(X, ℝ)) [IsCountableIntermediateRing A] [ZeroDimensionalSpace (StoneCech X)] :
    MaximalSpectrum A ≃ₜ StoneCech X :=
  (maximalSpectrumCompactificationEquivStoneCech A).toHomeomorph

end BanaschewskiEquiv

end Theorem2_7

/-! ### 5. Non-vacuity witness on $\mathbb{N}$ -/

section NatWitness

/-- The Stone--Čech compactification `StoneCech ℕ` of the discrete space $\mathbb{N}$ is
zero-dimensional (via the homeomorphism `Ultrafilter ℕ ≃ₜ StoneCech ℕ`). -/
theorem zeroDimensionalSpace_stoneCech_nat : ZeroDimensionalSpace (StoneCech ℕ) := by
  let e : Ultrafilter ℕ ≃ₜ StoneCech ℕ :=
    (TopologicalSpace.compactificationEquivStoneCechOfDiscrete (I := ℕ)).toHomeomorph
  refine ZeroDimensionalSpace.of_hasBasis fun z ↦ ?_
  have hnhds : 𝓝 z = Filter.map e (𝓝 (e.symm z)) := by
    rw [e.map_nhds_eq, e.apply_symm_apply]
  refine ⟨Set (Ultrafilter ℕ),
    fun U ↦ U ∈ ultrafilterBasis ℕ ∧ e.symm z ∈ U,
    fun U ↦ e '' U, ?_, ?_⟩
  · rintro U ⟨⟨s, rfl⟩, _⟩
    exact ⟨e.isClosedMap _ (ultrafilter_isClosed_basic s),
      e.isOpenMap _ (ultrafilter_isOpen_basic s)⟩
  · rw [hnhds]
    exact ultrafilterBasis_is_basis.nhds_hasBasis.map e

/-- Concrete witness on $\mathbb{N}$: $\mathrm{Max}(C_c(\mathbb{N})) \simeq_{\mathrm{t}}
\beta \mathbb{N}$. -/
noncomputable def maximalSpectrumHomeomorphStoneCech_nat :
    MaximalSpectrum (countableRangeSubring ℕ) ≃ₜ StoneCech ℕ :=
  have := zeroDimensionalSpace_stoneCech_nat
  maximalSpectrumHomeomorphStoneCech (countableRangeSubring ℕ)

end NatWitness

end Papers.arxiv_1912_01826

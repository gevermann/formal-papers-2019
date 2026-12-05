module

public import PaperLib.Topology.Cardinal.Tightness
public import PaperLib.Topology.Order.SorgenfreyPlane
public import Papers.arxiv_1907_08762.Defs

import PaperLib.Topology.Compactness.CountablyParacompact
import Mathlib.Topology.Irreducible
import Mathlib.Topology.Sequences

/-!
# $Ps$-Normal Spaces (Section 2)

This module formalizes all theorems and examples from Section 2 of Sagarmoy Bag, Ram Chandra Manna,
and Sourav Kanti Patra, "$Ps$-normal and $Ps$-Tychonoff spaces", `arXiv:1907.08762v1` (2019).

## Main declarations

- `Papers.arxiv_1907_08762.isPsNormal_of_normalSpace`,
  `Papers.arxiv_1907_08762.IsPsNormal.isCCNormal`,
  `Papers.arxiv_1907_08762.IsCCNormal.isCNormal`: the hierarchy from normality through
  $Ps$-normality and $CC$-normality to $C$-normality (Theorem 2.1 and Section 2 hierarchy).
- `Papers.arxiv_1907_08762.isPsNormal_of_isCNormal_of_subset_isCompact`,
  `Papers.arxiv_1907_08762.isPsNormal_of_isCCNormal_of_subset_isCountablyCompact`:
  sufficient conditions upgrading $C$-normality and $CC$-normality to $Ps$-normality
  (Theorem 2.2(a)–(b)).
- `Papers.arxiv_1907_08762.isCNormal_sorgenfreyPlane`,
  `Papers.arxiv_1907_08762.not_normalSpace_sorgenfreyPlane`,
  `Papers.arxiv_1907_08762.isPsNormal_sorgenfreyPlane`: the Sorgenfrey plane
  $\mathbb{R}_{\ell} \times \mathbb{R}_{\ell}$ as a $Ps$-normal non-normal space (Example 2.3).
- `Papers.arxiv_1907_08762.isPsNormal_of_homeomorph`,
  `Papers.arxiv_1907_08762.isPsNormal_iff_of_homeomorph`: topological invariance of $Ps$-normality
  (Theorem 2.4).
- `Papers.arxiv_1907_08762.not_isPsNormal_of_isPseudocompact_of_not_normalSpace`: obstruction
  for pseudocompact non-normal spaces (Theorem 2.5).
- `Papers.arxiv_1907_08762.not_isPsNormal_of_irreducibleSpace_of_not_normalSpace`,
  `Papers.arxiv_1907_08762.isCCNormal_cocountableReal`,
  `Papers.arxiv_1907_08762.not_isPsNormal_cocountableReal`: irreducible non-normal spaces and
  $(\mathbb{R}, \tau_c)$ separating $CC$-normality from $Ps$-normality (Example 2.6).
- `Papers.arxiv_1907_08762.isPseudocompactSet_sigma_iff`,
  `Papers.arxiv_1907_08762.isPsNormal_sigma`: characterization of pseudocompact subsets in
  topological sums and additivity of $Ps$-normality (Theorems 2.7 and 2.8).
- `Papers.arxiv_1907_08762.IsPsNormalWitness.continuous_of_frechetUrysohnSpace`: continuity of
  $Ps$-normality witnesses on Fréchet–Urysohn spaces (Theorem 2.9).

## Source correspondence

- `main.tex` (Section 2, lines 88–183):
  - Theorem 2.1 (`main.tex:90-96`): `IsPsNormal.isCCNormal` (plus `isPsNormal_of_normalSpace` and
    `IsCCNormal.isCNormal` from `main.tex:98-101`).
  - Theorem 2.2 (`main.tex:103-117`): `isPsNormal_of_isCNormal_of_subset_isCompact` (part (a)) and
    `isPsNormal_of_isCCNormal_of_subset_isCountablyCompact` (part (b)).
  - Example 2.3 (`main.tex:121-123`): `isCNormal_sorgenfreyPlane`,
    `not_normalSpace_sorgenfreyPlane`, `isPsNormal_sorgenfreyPlane`.
  - Theorem 2.4 (`main.tex:125-132`): `isPsNormal_of_homeomorph`, `isPsNormal_iff_of_homeomorph`.
  - Theorem 2.5 (`main.tex:134-140`): `not_isPsNormal_of_isPseudocompact_of_not_normalSpace`.
  - Example 2.6 (`main.tex:144-148`): `not_isPsNormal_of_irreducibleSpace_of_not_normalSpace`,
    `isCCNormal_cocountableReal`, `isPseudocompact_cocountableReal`,
    `not_normalSpace_cocountableReal`, `not_isPsNormal_cocountableReal`.
  - Theorem 2.7 (`main.tex:150-159`): `isPseudocompactSet_sigma_iff`.
  - Theorem 2.8 (`main.tex:161-167`): `isPsNormal_sigma`.
  - Theorem 2.9 (`main.tex:171-181`): `IsPsNormalWitness.continuous_of_frechetUrysohnSpace`.

## Formalization Notes

- In Theorem 2.2(b) (`main.tex:107`) and the end of its proof (`main.tex:116`), the source
  writes "$Ps$-compact" as a typographical slip for "$Ps$-normal"; formalized with conclusion
  `IsPsNormal X`.
- In Example 2.6 (`main.tex:145`), the source writes "$(\mathbb{R},\tau_c)$ is $CC$-compact" as a
  typographical slip for "$CC$-normal" (matching lines 78 and 142); formalized as
  `isCCNormal_cocountableReal`.
- In the proof of Theorem 2.8 (`main.tex:166`), the source writes "each $X_\alpha$ is
  pseudocompact" as a typographical slip for "each $X_\alpha$ is $Ps$-normal" (as stated in
  Theorem 2.8 and used in the subsequent sentence); formalized with hypothesis
  `∀ α, IsPsNormal (X α)`.
-/

public section

namespace Papers.arxiv_1907_08762

open Filter Function Set Topology

universe u v w

/-! ### Hierarchy and sufficient conditions (Theorems 2.1 and 2.2) -/

section Hierarchy

variable {X : Type u} [TopologicalSpace X]

/-- Every normal space is $Ps$-normal, witnessed by the identity homeomorphism (`main.tex:98`). -/
theorem isPsNormal_of_normalSpace [NormalSpace X] : IsPsNormal X :=
  ⟨X, ‹TopologicalSpace X›, id, ‹NormalSpace X›, Function.bijective_id,
    fun K _ ↦ ⟨{
      toFun := fun x ↦ ⟨x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨y.1, by obtain ⟨z, hz, rfl⟩ := y.2; exact hz⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _
    }, fun _ ↦ rfl⟩⟩

/-- **Theorem 2.1** (`main.tex:90-96`): Every $Ps$-normal space is $CC$-normal. -/
theorem IsPsNormal.isCCNormal (hX : IsPsNormal X) : IsCCNormal X := by
  obtain ⟨Y, tY, f, hnorm, hbij, hps⟩ := hX
  exact ⟨Y, tY, f, hnorm, hbij, fun K hK ↦ hps K (isPseudocompactSet_of_isCountablyCompact hK)⟩

/-- Every $CC$-normal space is $C$-normal (`main.tex:98`). -/
theorem IsCCNormal.isCNormal (hX : IsCCNormal X) : IsCNormal X := by
  obtain ⟨Y, tY, f, hnorm, hbij, hcc⟩ := hX
  exact ⟨Y, tY, f, hnorm, hbij, fun K hK ↦ hcc K hK.isCountablyCompact⟩

/-- **Theorem 2.2(a)** (`main.tex:105`): If $X$ is $C$-normal and every pseudocompact subset of
$X$ is contained in a compact subset of $X$, then $X$ is $Ps$-normal. -/
theorem isPsNormal_of_isCNormal_of_subset_isCompact (hX : IsCNormal X)
    (hsub : ∀ K : Set X, IsPseudocompactSet K → ∃ A : Set X, IsCompact A ∧ K ⊆ A) :
    IsPsNormal X := by
  obtain ⟨Y, tY, f, hnorm, hbij, hc⟩ := hX
  refine ⟨Y, tY, f, hnorm, hbij, fun K hK ↦ ?_⟩
  obtain ⟨A, hA_comp, hKA⟩ := hsub K hK
  exact (hc A hA_comp).mono hKA

/-- **Theorem 2.2(b)** (`main.tex:107`): If $X$ is $CC$-normal and every pseudocompact subset of
$X$ is contained in a countably compact subset of $X$, then $X$ is $Ps$-normal. -/
theorem isPsNormal_of_isCCNormal_of_subset_isCountablyCompact (hX : IsCCNormal X)
    (hsub : ∀ K : Set X, IsPseudocompactSet K → ∃ A : Set X, IsCountablyCompact A ∧ K ⊆ A) :
    IsPsNormal X := by
  obtain ⟨Y, tY, f, hnorm, hbij, hcc⟩ := hX
  refine ⟨Y, tY, f, hnorm, hbij, fun K hK ↦ ?_⟩
  obtain ⟨A, hA_cc, hKA⟩ := hsub K hK
  exact (hcc A hA_cc).mono hKA

end Hierarchy

/-! ### Example 2.3: The Sorgenfrey plane $\mathbb{R}_{\ell} \times \mathbb{R}_{\ell}$ -/

section SorgenfreyPlaneExample

open TopologicalSpace (SorgenfreyLine)

/-- The Sorgenfrey plane $\mathbb{R}_{\ell} \times \mathbb{R}_{\ell}$ is $C$-normal, witnessed by
the continuous bijection `Prod.map SorgenfreyLine.toReal SorgenfreyLine.toReal` onto the Euclidean
plane $\mathbb{R} \times \mathbb{R}$ (Theorem 1.2 of AlZahrani–Kalantan 2017, cited in
`main.tex:122`). -/
theorem isCNormal_sorgenfreyPlane : IsCNormal (SorgenfreyLine × SorgenfreyLine) := by
  let f : SorgenfreyLine × SorgenfreyLine → ℝ × ℝ :=
    Prod.map SorgenfreyLine.toReal SorgenfreyLine.toReal
  have hf_cont : Continuous f :=
    SorgenfreyLine.continuous_toReal.prodMap SorgenfreyLine.continuous_toReal
  have hf_bij : Function.Bijective f :=
    (SorgenfreyLine.equivReal.prodCongr SorgenfreyLine.equivReal).bijective
  exact ⟨ℝ × ℝ, inferInstance, f, inferInstance, hf_bij,
    fun K hK ↦ IsHomeomorphOn.of_continuous_injective_of_isCompact hf_cont hf_bij.1 hK⟩

/-- The Sorgenfrey plane $\mathbb{R}_{\ell} \times \mathbb{R}_{\ell}$ is not normal
(`main.tex:122`). -/
theorem not_normalSpace_sorgenfreyPlane : ¬ NormalSpace (SorgenfreyLine × SorgenfreyLine) :=
  SorgenfreyLine.not_normalSpace_prod

private lemma isCompact_of_isPseudocompactSet_sorgenfreyLine {A : Set SorgenfreyLine}
    (hA : IsPseudocompactSet A) : IsCompact A := by
  classical
  have hps : TopologicalSpace.IsPseudocompact A := hA
  have hcc : CountablyCompactSpace A := CountablyCompactSpace.of_isPseudocompact
  have hlind : LindelofSpace A :=
    isLindelof_iff_lindelofSpace.mp (HereditarilyLindelofSpace.isLindelof A)
  rw [isCompact_iff_compactSpace]
  refine ⟨isCompact_of_finite_subcover fun {ι} U hUo hUcov ↦ ?_⟩
  obtain ⟨t, ht_cnt, ht_cov⟩ := isLindelof_univ.elim_countable_subcover U hUo hUcov
  have : Countable t := ht_cnt.to_subtype
  obtain ⟨s, hs_cov⟩ := (isCountablyCompact_univ_iff.mpr hcc).elim_finite_subcover
    (U := fun i : t ↦ U i.1) (fun i ↦ hUo i.1) (ht_cov.trans (by rw [iUnion_subtype]))
  refine ⟨s.image Subtype.val, hs_cov.trans fun x hx ↦ ?_⟩
  obtain ⟨i, his, hxi⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨i.1, Finset.mem_image_of_mem _ his, hxi⟩

/-- **Example 2.3** (`main.tex:121-123`): The Sorgenfrey plane
$\mathbb{R}_{\ell} \times \mathbb{R}_{\ell}$ is $Ps$-normal (while failing to be normal). -/
theorem isPsNormal_sorgenfreyPlane : IsPsNormal (SorgenfreyLine × SorgenfreyLine) := by
  refine isPsNormal_of_isCNormal_of_subset_isCompact isCNormal_sorgenfreyPlane fun S hS ↦ ?_
  let S₁ : Set SorgenfreyLine := Prod.fst '' S
  let S₂ : Set SorgenfreyLine := Prod.snd '' S
  have hS₁ : IsCompact S₁ :=
    isCompact_of_isPseudocompactSet_sorgenfreyLine (hS.image continuous_fst)
  have hS₂ : IsCompact S₂ :=
    isCompact_of_isPseudocompactSet_sorgenfreyLine (hS.image continuous_snd)
  refine ⟨S₁ ×ˢ S₂, hS₁.prod hS₂, fun p hp ↦ ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩⟩

end SorgenfreyPlaneExample

/-! ### Topological invariance, pseudocompact obstruction, and Example 2.6 -/

section InvarianceAndObstruction

/-- **Theorem 2.4** (`main.tex:125-132`): $Ps$-normality is a topological property. -/
theorem isPsNormal_of_homeomorph {X Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Z] (e : X ≃ₜ Z) (hX : IsPsNormal X) :
    IsPsNormal Z := by
  obtain ⟨Y, tY, f, hnorm, hbij, hps⟩ := hX
  let e' : Z ≃ₜ X := e.symm
  let g : Z → Y := f ∘ e'
  have hg_bij : Function.Bijective g := hbij.comp e'.bijective
  refine ⟨Y, tY, g, hnorm, hg_bij, fun K hK ↦ ?_⟩
  have heK : IsPseudocompactSet (e' '' K) := (isPseudocompactSet_image_homeomorph e').mpr hK
  have hfK : @IsHomeomorphOn X Y _ tY f (e' '' K) := hps (e' '' K) heK
  exact (isHomeomorphOn_homeomorph e' K).comp hfK

/-- Equivalence form of **Theorem 2.4**: homeomorphic spaces have the same $Ps$-normality. -/
theorem isPsNormal_iff_of_homeomorph {X Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Z] (e : X ≃ₜ Z) :
    IsPsNormal X ↔ IsPsNormal Z :=
  ⟨isPsNormal_of_homeomorph e, isPsNormal_of_homeomorph e.symm⟩

/-- **Theorem 2.5** (`main.tex:134-140`): If $X$ is pseudocompact but not normal, then $X$ is not
$Ps$-normal. -/
theorem not_isPsNormal_of_isPseudocompact_of_not_normalSpace {X : Type u} [TopologicalSpace X]
    (hps : TopologicalSpace.IsPseudocompact X) (hnot : ¬ NormalSpace X) :
    ¬ IsPsNormal X := by
  rintro ⟨Y, tY, f, hnorm, hbij, hps_witness⟩
  have huniv : IsPseudocompactSet (Set.univ : Set X) := isPseudocompactSet_univ_iff.mpr hps
  let e : @Homeomorph X Y _ tY :=
    @IsHomeomorphOn.toHomeomorphOfBijective X Y _ tY f (hps_witness Set.univ huniv) hbij
  exact hnot e.symm.normalSpace

/-- Every irreducible topological space is pseudocompact, since every real-valued continuous
function on an irreducible space is constant (`main.tex:145-147`). -/
theorem isPseudocompact_of_irreducibleSpace {X : Type*} [TopologicalSpace X]
    [IrreducibleSpace X] : TopologicalSpace.IsPseudocompact X := by
  rw [TopologicalSpace.isPseudocompact_iff]
  intro f
  rw [Metric.isBounded_iff_subset_closedBall (c := f (Classical.arbitrary X))]
  refine ⟨0, ?_⟩
  rintro _ ⟨x, rfl⟩
  have h_eq : f x = f (Classical.arbitrary X) := by
    by_contra hne
    obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := t2_separation hne
    obtain ⟨z, _, hzU, hzV⟩ := IrreducibleSpace.toPreirreducibleSpace.isPreirreducible_univ
      (f ⁻¹' U) (f ⁻¹' V) (hUo.preimage f.continuous) (hVo.preimage f.continuous)
      ⟨x, mem_univ x, hxU⟩ ⟨Classical.arbitrary X, mem_univ _, hyV⟩
    exact Set.disjoint_left.mp hUV hzU hzV
  simp [h_eq]

/-- **Example 2.6 (general form)** (`main.tex:147`): Every irreducible space that is not normal is
not $Ps$-normal. -/
theorem not_isPsNormal_of_irreducibleSpace_of_not_normalSpace {X : Type u} [TopologicalSpace X]
    [IrreducibleSpace X] (hnot : ¬ NormalSpace X) : ¬ IsPsNormal X :=
  not_isPsNormal_of_isPseudocompact_of_not_normalSpace isPseudocompact_of_irreducibleSpace hnot

/-- The cocountable topology on $\mathbb{R}$ is irreducible (`main.tex:144-147`). -/
theorem irreducibleSpace_cocountableReal :
    @IrreducibleSpace ℝ (TopologicalSpace.cocountableTopology ℝ) := by
  let _ : TopologicalSpace ℝ := TopologicalSpace.cocountableTopology ℝ
  refine @IrreducibleSpace.mk ℝ (TopologicalSpace.cocountableTopology ℝ)
    ⟨fun U V hUo hVo hU hV ↦ ?_⟩ ⟨0⟩
  obtain ⟨x, _, hxU⟩ := hU
  obtain ⟨y, _, hyV⟩ := hV
  rcases TopologicalSpace.isOpen_cocountableTopology_iff.mp hUo with rfl | hUc
  · exact False.elim hxU
  rcases TopologicalSpace.isOpen_cocountableTopology_iff.mp hVo with rfl | hVc
  · exact False.elim hyV
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty] at h_empty
  have huniv : (Set.univ : Set ℝ) ⊆ Uᶜ ∪ Vᶜ := by
    intro z _
    by_cases hzU : z ∈ U
    · exact Or.inr fun hzV ↦ by
        have : z ∈ univ ∩ (U ∩ V) := ⟨mem_univ z, hzU, hzV⟩
        rw [h_empty] at this
        exact this
    · exact Or.inl hzU
  exact not_countable_univ ((hUc.union hVc).mono huniv)

/-- **Example 2.6** (`main.tex:144-146`): $(\mathbb{R}, \tau_c)$ with the cocountable topology is
pseudocompact. -/
theorem isPseudocompact_cocountableReal :
    @TopologicalSpace.IsPseudocompact ℝ (TopologicalSpace.cocountableTopology ℝ) := by
  let _ : TopologicalSpace ℝ := TopologicalSpace.cocountableTopology ℝ
  have : IrreducibleSpace ℝ := irreducibleSpace_cocountableReal
  exact isPseudocompact_of_irreducibleSpace

/-- **Example 2.6** (`main.tex:145`): $(\mathbb{R}, \tau_c)$ with the cocountable topology is not
normal. -/
theorem not_normalSpace_cocountableReal :
    ¬ @NormalSpace ℝ (TopologicalSpace.cocountableTopology ℝ) := by
  let _ : TopologicalSpace ℝ := TopologicalSpace.cocountableTopology ℝ
  intro hnorm
  have hc₀ : IsClosed ({(0 : ℝ)} : Set ℝ) :=
    TopologicalSpace.isClosed_cocountableTopology_iff.mpr (Or.inr (Set.countable_singleton 0))
  have hc₁ : IsClosed ({(1 : ℝ)} : Set ℝ) :=
    TopologicalSpace.isClosed_cocountableTopology_iff.mpr (Or.inr (Set.countable_singleton 1))
  obtain ⟨U, V, hUo, hVo, h0U, h1V, hUV⟩ :=
    normal_separation hc₀ hc₁ (Set.disjoint_singleton.mpr zero_ne_one)
  have : IrreducibleSpace ℝ := irreducibleSpace_cocountableReal
  obtain ⟨z, _, hz⟩ := IrreducibleSpace.toPreirreducibleSpace.isPreirreducible_univ U V hUo hVo
    ⟨0, mem_univ 0, h0U (mem_singleton 0)⟩ ⟨1, mem_univ 1, h1V (mem_singleton 1)⟩
  exact Set.disjoint_left.mp hUV hz.1 hz.2

/-- **Example 2.6** (`main.tex:144-146`): $(\mathbb{R}, \tau_c)$ with the cocountable topology is
not $Ps$-normal. -/
theorem not_isPsNormal_cocountableReal :
    ¬ @IsPsNormal ℝ (TopologicalSpace.cocountableTopology ℝ) :=
  @not_isPsNormal_of_isPseudocompact_of_not_normalSpace ℝ (TopologicalSpace.cocountableTopology ℝ)
    isPseudocompact_cocountableReal not_normalSpace_cocountableReal

/-- **Example 2.6** (`main.tex:145`): $(\mathbb{R}, \tau_c)$ with the cocountable topology is
$CC$-normal (since every countably compact subset of $(\mathbb{R}, \tau_c)$ is finite, the
identity map onto discrete $\mathbb{R}$ is a $CC$-normal witness). -/
theorem isCCNormal_cocountableReal :
    @IsCCNormal ℝ (TopologicalSpace.cocountableTopology ℝ) := by
  classical
  let tc : TopologicalSpace ℝ := TopologicalSpace.cocountableTopology ℝ
  let td : TopologicalSpace ℝ := ⊥
  have hnorm : @NormalSpace ℝ td :=
    ⟨fun A B _ _ hAB ↦ ⟨A, B, trivial, trivial, subset_rfl, subset_rfl, hAB⟩⟩
  refine ⟨ℝ, td, id, hnorm, Function.bijective_id, fun K hK ↦ ?_⟩
  have hK_fin : K.Finite := by
    by_contra hK_inf
    change K.Infinite at hK_inf
    let e := hK_inf.natEmbedding
    let x : ℕ → ℝ := Subtype.val ∘ e
    have hx_inj : Function.Injective x := Subtype.val_injective.comp e.injective
    have hx_mem : ∀ᶠ n in atTop, x n ∈ K := Eventually.of_forall fun n ↦ (e n).2
    obtain ⟨a, haK, hac⟩ := (@IsCountablyCompact.seq_clusterPt ℝ tc K hK) x hx_mem
    let k : ℕ := if h : ∃ m : ℕ, x m = a then Classical.choose h + 1 else 0
    have h_ne : ∀ n ∈ Set.Ici k, x n ≠ a := by
      intro n hn hxn
      by_cases hex : ∃ m : ℕ, x m = a
      · have hm : Classical.choose hex = n := hx_inj ((Classical.choose_spec hex).trans hxn.symm)
        have hle : Classical.choose hex + 1 ≤ n := by simpa [k, hex] using hn
        omega
      · exact hex ⟨n, hxn⟩
    let S : Set ℝ := x '' Set.Ici k
    have hS_cnt : S.Countable := (Set.to_countable (Set.Ici k)).image x
    have hU_open : @IsOpen ℝ tc Sᶜ :=
      TopologicalSpace.isOpen_cocountableTopology_iff.mpr (Or.inr (by simpa using hS_cnt))
    have haU : a ∈ Sᶜ := by
      rintro ⟨n, hn, rfl⟩
      exact h_ne n hn rfl
    let _ : TopologicalSpace ℝ := tc
    have hfreq := (mapClusterPt_atTop_iff_forall_mem_closure.mp hac) k
    obtain ⟨y, hyU, hyS⟩ := mem_closure_iff.mp hfreq Sᶜ hU_open haU
    exact hyU hyS
  have : Finite K := hK_fin.to_subtype
  let tK : TopologicalSpace K := @instTopologicalSpaceSubtype ℝ (fun x ↦ x ∈ K) tc
  let tImg : TopologicalSpace (id '' K) := @instTopologicalSpaceSubtype ℝ (fun x ↦ x ∈ id '' K) td
  have hT1K : @T1Space K tK := by
    let _ : TopologicalSpace ℝ := tc
    have : T1Space ℝ :=
      ⟨fun x ↦ TopologicalSpace.isClosed_cocountableTopology_iff.mpr
        (Or.inr (Set.countable_singleton x))⟩
    exact Subtype.t1Space
  have hDiscImg : @DiscreteTopology (id '' K) tImg :=
    ⟨le_bot_iff.mp fun s _ ↦ isOpen_induced_iff.mpr ⟨Subtype.val '' s, trivial, by
      ext x
      simp⟩⟩
  refine ⟨@Homeomorph.mk K (id '' K) tK tImg
    ⟨fun x ↦ ⟨x.1, ⟨x.1, x.2, rfl⟩⟩,
     fun y ↦ ⟨y.1, by obtain ⟨z, hz, rfl⟩ := y.2; exact hz⟩,
     fun _ ↦ rfl,
     fun _ ↦ rfl⟩
    ((@continuous_iff_isClosed (X := K) (Y := id '' K)).mpr fun s _ ↦
      @Set.Finite.isClosed K tK hT1K _ (Set.toFinite _))
    ⟨fun _ _ ↦ by rw [hDiscImg.eq_bot]; trivial⟩, fun _ ↦ rfl⟩

end InvarianceAndObstruction

/-! ### Topological sums and Fréchet–Urysohn continuity (Theorems 2.7, 2.8, and 2.9) -/

section SumsAndFrechet

/-- **Theorem 2.7** (`main.tex:150-159`): In a topological disjoint union
$X = \bigoplus_{\alpha \in \Lambda} X_\alpha$, a subset $C \subseteq X$ is pseudocompact if and
only if $\{\alpha \in \Lambda : C \cap X_\alpha \neq \emptyset\}$ is finite and each slice
$C \cap X_\alpha$ is pseudocompact in $X_\alpha$. -/
theorem isPseudocompactSet_sigma_iff {Λ : Type*} {X : Λ → Type u}
    [∀ α, TopologicalSpace (X α)] {C : Set (Σ α, X α)} :
    IsPseudocompactSet C ↔
      {α : Λ | (C ∩ Set.range (Sigma.mk α)).Nonempty}.Finite ∧
        ∀ α : Λ, IsPseudocompactSet (Sigma.mk α ⁻¹' C) := by
  classical
  let Λ₀ : Set Λ := {α : Λ | (C ∩ Set.range (Sigma.mk α)).Nonempty}
  constructor
  · intro hC
    have hpsC : TopologicalSpace.IsPseudocompact C := hC
    refine ⟨?_, fun α ↦ ?_⟩
    · by_contra hinf
      change Λ₀.Infinite at hinf
      let e := hinf.natEmbedding
      have hex : ∀ n : ℕ, ∃ p : C, p.1.1 = (e n).1 := by
        intro n
        rcases (e n).2 with ⟨q, hqC, x, hqx⟩
        exact ⟨⟨q, hqC⟩, by dsimp; rw [← hqx]⟩
      choose p hp using hex
      let g : C → ℝ := fun q ↦
        if h : ∃ n : ℕ, (e n).1 = q.1.1 then ((Classical.choose h : ℕ) : ℝ) else 0
      have hg_cont : Continuous g := by
        rw [continuous_iff_continuousAt]
        intro q
        let O : Set C := {r : C | r.1.1 = q.1.1}
        have hOo : IsOpen O := by
          have : O = Subtype.val ⁻¹' Set.range (Sigma.mk q.1.1) := by
            ext r
            simp only [O, mem_ofPred_eq, mem_preimage, mem_range]
            refine ⟨fun h ↦ ⟨h ▸ r.1.2, ?_⟩, fun ⟨x, hx⟩ ↦ by rw [← hx]⟩
            obtain ⟨⟨β, y⟩, hrC⟩ := r
            change β = q.1.1 at h
            subst h
            rfl
          rw [this]
          exact Topology.IsOpenEmbedding.sigmaMk.isOpen_range.preimage continuous_subtype_val
        refine (continuous_const (y := g q)).continuousAt.congr ?_
        filter_upwards [hOo.mem_nhds rfl] with r hr
        dsimp [O] at hr
        simp only [g, hr]
      obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
        (hpsC.isBounded_range ⟨g, hg_cont⟩)
      let m : ℕ := ⌈max M 0⌉₊ + 1
      have hex_m : ∃ n : ℕ, (e n).1 = (p m).1.1 := ⟨m, (hp m).symm⟩
      have hch_m : Classical.choose hex_m = m :=
        e.injective (Subtype.ext ((Classical.choose_spec hex_m).trans (hp m)))
      have hgm : g (p m) = (m : ℝ) := by
        simp only [g, hex_m, ↓reduceDIte, hch_m]
      have habs : |g (p m)| ≤ M := by
        simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using
          hM (mem_range_self (p m))
      rw [hgm, abs_of_nonneg (by positivity)] at habs
      have hm_le : (m : ℝ) ≤ M := habs
      push_cast [m] at hm_le
      linarith [le_max_left M 0, Nat.le_ceil (max M 0)]
    · rw [isPseudocompactSet_iff, TopologicalSpace.isPseudocompact_iff]
      intro f
      let A : Set C := {p : C | p.1.1 = α}
      have hAo : IsOpen A := by
        have : A = Subtype.val ⁻¹' Set.range (Sigma.mk α) := by
          ext r
          simp only [A, mem_ofPred_eq, mem_preimage, mem_range]
          refine ⟨fun h ↦ ⟨h ▸ r.1.2, ?_⟩, fun ⟨x, hx⟩ ↦ by rw [← hx]⟩
          obtain ⟨⟨β, y⟩, hrC⟩ := r
          change β = α at h
          subst h
          rfl
        rw [this]
        exact Topology.IsOpenEmbedding.sigmaMk.isOpen_range.preimage continuous_subtype_val
      have hAc : IsClosed A := by
        rw [← isOpen_compl_iff]
        have : Aᶜ = Subtype.val ⁻¹' (⋃ (β : Λ) (_ : β ≠ α), Set.range (Sigma.mk β)) := by
          ext r
          simp only [A, mem_compl_iff, mem_ofPred_eq, mem_preimage, mem_iUnion, mem_range]
          exact ⟨fun h ↦ ⟨r.1.1, h, r.1.2, rfl⟩,
            fun ⟨β, hβα, x, hx⟩ h ↦ hβα (by rw [← hx] at h; exact h)⟩
        rw [this]
        exact (isOpen_iUnion fun β ↦ isOpen_iUnion fun _ ↦
          Topology.IsOpenEmbedding.sigmaMk.isOpen_range).preimage continuous_subtype_val
      let F : C → ℝ := fun p ↦
        if h : p.1.1 = α then f ⟨h ▸ p.1.2, by
          obtain ⟨⟨β, y⟩, hpC⟩ := p
          change β = α at h
          subst h
          exact hpC⟩ else 0
      have hF_cont : Continuous F := by
        rw [continuous_iff_continuousAt]
        intro p
        by_cases hp : p.1.1 = α
        · let gA : A → Sigma.mk α ⁻¹' C :=
            fun q ↦ ⟨q.2 ▸ q.1.1.2, by
              obtain ⟨⟨⟨β, y⟩, hqC⟩, hβα⟩ := q
              change β = α at hβα
              subst hβα
              exact hqC⟩
          have hgA_cont : Continuous gA := by
            refine Continuous.subtype_mk ?_ _
            rw [continuous_iff_continuousAt]
            intro q
            have hemb : IsEmbedding (Sigma.mk α : X α → Σ β, X β) :=
              Topology.IsOpenEmbedding.sigmaMk.isEmbedding
            rw [hemb.isInducing.continuousAt_iff]
            have h_eq : ((Sigma.mk α : X α → Σ β, X β) ∘ fun z : A ↦ (gA z).1) =
                Subtype.val ∘ (Subtype.val : A → C) := by
              ext r
              · obtain ⟨⟨⟨β, y⟩, hrC⟩, hβα⟩ := r
                exact hβα.symm
              · obtain ⟨⟨⟨β, y⟩, hrC⟩, hβα⟩ := r
                change β = α at hβα
                subst hβα
                rfl
            change ContinuousAt (((Sigma.mk α : X α → Σ β, X β) ∘ fun z : A ↦ (gA z).1)) q
            rw [h_eq]
            exact (continuous_subtype_val.comp continuous_subtype_val).continuousAt
          let G : C → ℝ := fun z ↦ if h : z ∈ A then f (gA ⟨z, h⟩) else 0
          have hG_on : ContinuousOn G A := by
            rw [continuousOn_iff_continuous_domRestrict]
            have h_res : A.domRestrict G = f ∘ gA := by
              ext q
              simp [Set.domRestrict, G, q.2]
            rw [h_res]
            exact f.continuous.comp hgA_cont
          have hFG : EqOn F G A := by
            intro q hq
            dsimp [F, G, gA]
            by_cases h₁ : q.1.1 = α
            · by_cases h₂ : q ∈ A
              · simp [h₁, h₂]
              · exact absurd hq h₂
            · exact absurd hq h₁
          exact (hG_on.congr hFG).continuousAt (hAo.mem_nhds hp)
        · refine (continuous_const (y := (0 : ℝ))).continuousAt.congr ?_
          filter_upwards [hAc.isOpen_compl.mem_nhds hp] with q hq
          have hq' : q.1.1 ≠ α := hq
          dsimp [F]
          split_ifs with h
          · exact absurd h hq'
          · rfl
      have hsub : Set.range f ⊆ Set.range F := by
        rintro _ ⟨⟨x, hx⟩, rfl⟩
        refine ⟨⟨⟨α, x⟩, hx⟩, ?_⟩
        simp [F]
      exact (hpsC.isBounded_range ⟨F, hF_cont⟩).subset hsub
  · rintro ⟨hfin, hfib⟩
    rw [isPseudocompactSet_iff, TopologicalSpace.isPseudocompact_iff]
    intro f
    let slice : ∀ α : Λ, (Sigma.mk α ⁻¹' C) → C := fun α x ↦ ⟨⟨α, x.1⟩, x.2⟩
    have hslice_cont : ∀ α : Λ, Continuous (slice α) := fun α ↦
      (continuous_sigmaMk.comp continuous_subtype_val).subtype_mk _
    have h_cov : Set.range f ⊆ ⋃ α ∈ Λ₀, Set.range (f ∘ slice α) := by
      rintro _ ⟨⟨⟨α, x⟩, hxC⟩, rfl⟩
      have hα : α ∈ Λ₀ := ⟨⟨α, x⟩, hxC, x, rfl⟩
      exact mem_biUnion hα ⟨⟨x, hxC⟩, rfl⟩
    refine ((Bornology.isBounded_biUnion hfin).mpr fun α _ ↦ ?_).subset h_cov
    exact (hfib α).isBounded_range ⟨f ∘ slice α, f.continuous.comp (hslice_cont α)⟩

private theorem normalSpace_sigma {Λ : Type*} {Y : Λ → Type*}
    [∀ α, TopologicalSpace (Y α)] [∀ α, NormalSpace (Y α)] :
    NormalSpace (Σ α, Y α) where
  normal A B hA hB hAB := by
    have hsep : ∀ α : Λ, ∃ U V : Set (Y α), IsOpen U ∧ IsOpen V ∧
        Sigma.mk α ⁻¹' A ⊆ U ∧ Sigma.mk α ⁻¹' B ⊆ V ∧ Disjoint U V := by
      intro α
      refine normal_separation (hA.preimage continuous_sigmaMk) (hB.preimage continuous_sigmaMk) ?_
      rw [Set.disjoint_left]
      intro y hyA hyB
      exact Set.disjoint_left.mp hAB hyA hyB
    choose U V hUo hVo hAU hBV hUV using hsep
    refine ⟨⋃ α : Λ, Sigma.mk α '' U α, ⋃ α : Λ, Sigma.mk α '' V α,
      isOpen_iUnion fun α ↦ Topology.IsOpenEmbedding.sigmaMk.isOpenMap _ (hUo α),
      isOpen_iUnion fun α ↦ Topology.IsOpenEmbedding.sigmaMk.isOpenMap _ (hVo α),
      fun ⟨α, y⟩ hyA ↦ mem_iUnion.mpr ⟨α, mem_image_of_mem _ (hAU α hyA)⟩,
      fun ⟨α, y⟩ hyB ↦ mem_iUnion.mpr ⟨α, mem_image_of_mem _ (hBV α hyB)⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨α, rfl⟩, y, hyU, rfl⟩ ⟨_, ⟨β, rfl⟩, z, hzV, h_eq⟩
    have hβα : β = α := (Sigma.mk.inj_iff.mp h_eq).1
    subst hβα
    have hyz : z = y := eq_of_heq (Sigma.mk.inj_iff.mp h_eq).2
    subst hyz
    exact Set.disjoint_left.mp (hUV β) hyU hzV

/-- **Theorem 2.8** (`main.tex:161-167`): $Ps$-normality is an additive property (preserved under
arbitrary topological disjoint unions). -/
theorem isPsNormal_sigma {Λ : Type w} {X : Λ → Type u}
    [∀ α, TopologicalSpace (X α)] (hX : ∀ α : Λ, IsPsNormal (X α)) :
    IsPsNormal (Σ α, X α) := by
  classical
  choose Y tY f hnorm hbij hps using hX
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
  refine ⟨Σ α, Y α, inferInstance, F, @normalSpace_sigma Λ Y tY hnorm, hF_bij, fun C hC ↦ ?_⟩
  have hC_fib : ∀ α : Λ, IsPseudocompactSet (Sigma.mk α ⁻¹' C) :=
    (isPseudocompactSet_sigma_iff.mp hC).2
  choose h_fib hh_fib using fun α : Λ ↦ hps α (Sigma.mk α ⁻¹' C) (hC_fib α)
  let fwd : C → (F '' C) := fun p ↦ ⟨F p.1, mem_image_of_mem F p.2⟩
  have h_inv_ex : ∀ q : (F '' C), ∃ (x : X q.1.1),
      (⟨q.1.1, x⟩ : Σ α, X α) ∈ C ∧ f q.1.1 x = q.1.2 := by
    rintro ⟨⟨α, y⟩, ⟨β, x⟩, hxC, h_eq⟩
    have hβα : β = α := (Sigma.mk.inj_iff.mp h_eq).1
    subst hβα
    have hfx : f β x = y := eq_of_heq (Sigma.mk.inj_iff.mp h_eq).2
    exact ⟨x, hxC, hfx⟩
  let bwd : (F '' C) → C := fun q ↦
    let α := q.1.1
    let hy_img : q.1.2 ∈ f α '' (Sigma.mk α ⁻¹' C) := by
      obtain ⟨x, hxC, hfx⟩ := h_inv_ex q
      exact ⟨x, hxC, hfx⟩
    let x_sub := (h_fib α).symm ⟨q.1.2, hy_img⟩
    ⟨⟨α, x_sub.1⟩, x_sub.2⟩
  have h_fwd_eq : ∀ (α : Λ) (x : Sigma.mk α ⁻¹' C),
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
      let sliceX : (Sigma.mk α ⁻¹' C) → C := fun z ↦ ⟨⟨α, z.1⟩, z.2⟩
      let sliceY : (f α '' (Sigma.mk α ⁻¹' C)) → (F '' C) :=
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
      let sliceX : (Sigma.mk β ⁻¹' C) → C := fun z ↦ ⟨⟨β, z.1⟩, z.2⟩
      let sliceY : (f β '' (Sigma.mk β ⁻¹' C)) → (F '' C) :=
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

/-- **Theorem 2.9** (`main.tex:171-181`): If $X$ is $Ps$-normal and Fréchet–Urysohn, then any
witness $f : X \to Y$ of $Ps$-normality is continuous. -/
theorem IsPsNormalWitness.continuous_of_frechetUrysohnSpace {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [FrechetUrysohnSpace X]
    {f : X → Y} (hf : IsPsNormalWitness f) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro F hF
  rw [← closure_eq_iff_isClosed]
  refine Subset.antisymm (fun x hx ↦ ?_) subset_closure
  obtain ⟨a, haF, ha_lim⟩ := mem_closure_iff_seq_limit.mp hx
  let K : Set X := insert x (Set.range a)
  have hK_comp : IsCompact K := ha_lim.isCompact_insert_range
  have hK_hom : IsHomeomorphOn f K := hf.2.2 K (isPseudocompactSet_of_isCompact hK_comp)
  have hf_lim : Tendsto (fun n ↦ f (a n)) atTop (𝓝 (f x)) :=
    (hK_hom.tendsto_iff (fun n ↦ Or.inr ⟨n, rfl⟩) (Or.inl rfl)).mpr ha_lim
  exact hF.mem_of_tendsto hf_lim (Eventually.of_forall haF)

end SumsAndFrechet

end Papers.arxiv_1907_08762

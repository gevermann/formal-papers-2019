module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthé van der Lee, "Elementary Proof of a
   Theorem of Hawkes, Isaacs and Özaydın", arXiv:1907.00513, https://arxiv.org/abs/1907.00513.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1907_00513.BrownInverseTotient
public import Papers.arxiv_1907_00513.CosetPoset
public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
public import TauCeti.RepresentationTheory.Induction.Permutation

import PaperLib.Order.MobiusInversion.Inversion

/-!
# S. Bouc's Identity and the Chain Permutation-Character Difference Formula

This module formalizes S. Bouc's subgroup-to-coset Möbius identity, the fixed-poset Möbius
expansion $\varphi_{-1}(g) = \sum_{\kappa \in \mathcal{K}^g} \mu_g(\kappa, G)$, and the
Hawkes–Isaacs–Özaydın chain permutation-character difference lemma applied to the dual coset poset
$\langle \mathcal{K}, \supseteq \rangle$ from Matthé van der Lee, *Elementary Proof of a Theorem
of Hawkes, Isaacs and Özaydın* (`arXiv:1907.00513`, `main.tex`,
Section 6 lines 508–514).

## Main declarations

* **S. Bouc's Möbius identity and fixed-poset formula for $\varphi_{-1}$**:
  - `Papers.arxiv_1907_00513.cosetMu`, `Papers.arxiv_1907_00513.fixedCosetMu`,
    `Papers.arxiv_1907_00513.cosetMu_ofRightCoset_top`,
    `Papers.arxiv_1907_00513.index_mul_subgroupMu_top_eq_sum_rightCosetFinset_cosetMu`,
    `Papers.arxiv_1907_00513.brownPhiInv_eq_sum_fixedCosetFinset_cosetMu`,
    `Papers.arxiv_1907_00513.brownPhiInv_eq_finsum_fixedBy_fixedCosetMu`:
    $[G : H]\,\mu_G(H, G) = \sum_{\kappa \in H \backslash G} \mu_{\mathcal{K}}(\kappa, G)$ and
    $\varphi_{-1}(g) = \sum_{\kappa \in \mathcal{K}^g} \mu_g(\kappa, G)$.
* **Hawkes–Isaacs–Özaydın chain permutation-character difference**:
  - `Papers.arxiv_1907_00513.ProperBotChain`, `Papers.arxiv_1907_00513.EvenBotChains`,
    `Papers.arxiv_1907_00513.OddBotChains`,
    `Papers.arxiv_1907_00513.finsum_fixedBy_mu_bot_eq_sub_natCard_fixedPoints`,
    `Papers.arxiv_1907_00513.finsum_fixedBy_mu_bot_cast_eq_char_ofMulAction_sub`,
    `Papers.arxiv_1907_00513.finsum_fixedBy_mu_bot_cast_mem_virtualCharacters`,
    `Papers.arxiv_1907_00513.finsum_fixedBy_orderDual_mu_bot_eq_finsum_fixedBy_mu_top`.
  - `Papers.arxiv_1907_00513.EvenCosetChains`, `Papers.arxiv_1907_00513.OddCosetChains`,
    `Papers.arxiv_1907_00513.brownPhiInv_eq_sub_natCard_fixedPoints`,
    `Papers.arxiv_1907_00513.brownPhiInv_cast_eq_char_ofMulAction_sub`,
    `Papers.arxiv_1907_00513.brownPhiInv_eq_char_ofMulAction_sub`,
    `Papers.arxiv_1907_00513.exists_mulAction_char_sub_eq_brownPhiInv_cast`,
    `Papers.arxiv_1907_00513.exists_mulAction_char_sub_eq_brownPhiInv`: realization of
    $\varphi_{-1}$ as a difference of two finite permutation characters.

## Source correspondence

All references are to `main.tex`, Section 6 (lines 508–514):
* **S. Bouc's identity, convexity of $\mathcal{K}^g$, and coset-poset Möbius formula (lines
  508–512)**:
  `Papers.arxiv_1907_00513.fixedCosetMu_eq_cosetMu`,
  `Papers.arxiv_1907_00513.rightCosetFinset_subset_fixedCosetFinset_iff`,
  `Papers.arxiv_1907_00513.index_mul_subgroupMu_top_eq_sum_rightCosetFinset_cosetMu`,
  `Papers.arxiv_1907_00513.index_mul_subgroupMu_top_eq_finsum_quotient_rightRel`,
  `Papers.arxiv_1907_00513.brownPhiInv_eq_sum_fixedCosetFinset_cosetMu`,
  `Papers.arxiv_1907_00513.brownPhiInv_eq_finsum_fixedBy_fixedCosetMu`.
* **Hawkes–Isaacs–Özaydın Lemma 2.8 on $\langle \mathcal{K}, \supseteq \rangle$ (lines 513–514)**:
  `Papers.arxiv_1907_00513.finsum_fixedBy_mu_bot_cast_eq_char_ofMulAction_sub`,
  `Papers.arxiv_1907_00513.finsum_fixedBy_orderDual_mu_bot_eq_finsum_fixedBy_mu_top`,
  `Papers.arxiv_1907_00513.brownPhiInv_cast_eq_char_ofMulAction_sub`,
  `Papers.arxiv_1907_00513.brownPhiInv_eq_char_ofMulAction_sub`,
  `Papers.arxiv_1907_00513.exists_mulAction_char_sub_eq_brownPhiInv_cast`,
  `Papers.arxiv_1907_00513.exists_mulAction_char_sub_eq_brownPhiInv`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1907_00513

open MulOpposite
open scoped Pointwise SubgroupOrder

namespace CosetOrder

/-- Classical membership decidability in `MulAction.fixedBy P g`, scoped to `CosetOrder`. -/
noncomputable scoped instance instDecidableMemFixedBy {G P : Type*} [Monoid G] [MulAction G P]
    (g : G) (x : P) : Decidable (x ∈ MulAction.fixedBy P g) := Classical.dec _

/-- Classical equality decidability on `CosetPoset G`, scoped to `CosetOrder`. -/
noncomputable scoped instance instDecidableEqCosetPoset {G : Type*} [Group G] :
    DecidableEq (CosetPoset G) :=
  Classical.decEq _

/-- Classical order decidability on `CosetPoset G`, scoped to `CosetOrder`. -/
noncomputable scoped instance instDecidableLECosetPoset {G : Type*} [Group G] :
    DecidableLE (CosetPoset G) :=
  Classical.decRel _

/-- Classical strict-order decidability on `CosetPoset G`, scoped to `CosetOrder`. -/
noncomputable scoped instance instDecidableLTCosetPoset {G : Type*} [Group G] :
    DecidableLT (CosetPoset G) :=
  Classical.decRel _

/-- Canonical `LocallyFiniteOrder` instance on `CosetPoset G` for a finite group `G`, scoped to
`CosetOrder`. -/
noncomputable scoped instance instLocallyFiniteOrderCosetPoset {G : Type*} [Group G] [Finite G] :
    LocallyFiniteOrder (CosetPoset G) :=
  let _ : Fintype (CosetPoset G) := Fintype.ofFinite (CosetPoset G)
  Fintype.toLocallyFiniteOrder

/-- Compatibility of `CovariantClass G P HSMul.hSMul LE.le` with passing to `Pᵒᵈ`, scoped to
`CosetOrder`. -/
scoped instance instCovariantClassOrderDualLE {G P : Type*} [SMul G P] [Preorder P]
    [hcov : CovariantClass G P HSMul.hSMul LE.le] :
    CovariantClass G Pᵒᵈ HSMul.hSMul LE.le :=
  ⟨fun g _ _ (h : OrderDual.ofDual _ ≤ OrderDual.ofDual _) ↦ hcov.elim g h⟩

end CosetOrder

open scoped CosetOrder

/-! ### 1. Coset-poset Möbius function, S. Bouc's identity, and fixed-poset formula for `φ_{-1}` -/

section FixedByEndpoints

/-- The bottom element `⊥` of an `OrderBot` `G`-poset `P` viewed inside `MulAction.fixedBy P g`. -/
def fixedByBot {G P : Type*} [Group G] [PartialOrder P] [OrderBot P] [MulAction G P]
    [CovariantClass G P HSMul.hSMul LE.le] (g : G) : MulAction.fixedBy P g :=
  ⟨⊥, MulAction.mem_fixedBy.mpr (smul_bot g)⟩

@[simp]
theorem coe_fixedByBot {G P : Type*} [Group G] [PartialOrder P] [OrderBot P] [MulAction G P]
    [CovariantClass G P HSMul.hSMul LE.le] (g : G) :
    (fixedByBot (P := P) g : P) = ⊥ := by rfl

/-- The top element `⊤` of an `OrderTop` `G`-poset `P` viewed inside `MulAction.fixedBy P g`. -/
def fixedByTop {G P : Type*} [Group G] [PartialOrder P] [OrderTop P] [MulAction G P]
    [CovariantClass G P HSMul.hSMul LE.le] (g : G) : MulAction.fixedBy P g :=
  ⟨⊤, MulAction.mem_fixedBy.mpr (smul_top g)⟩

@[simp]
theorem coe_fixedByTop {G P : Type*} [Group G] [PartialOrder P] [OrderTop P] [MulAction G P]
    [CovariantClass G P HSMul.hSMul LE.le] (g : G) :
    (fixedByTop (P := P) g : P) = ⊤ := by rfl

end FixedByEndpoints

section CosetPosetMoebius

variable {G : Type*} [Group G] [Finite G]

variable (G) in
/-- The finite set of all cosets in `CosetPoset G` for a finite group `G`. -/
noncomputable def cosetFinset : Finset (CosetPoset G) :=
  (Set.toFinite (Set.univ : Set (CosetPoset G))).toFinset

variable (G) in
/-- Definitional unfolding of `cosetFinset`. -/
theorem cosetFinset_def :
    cosetFinset G = (Set.toFinite (Set.univ : Set (CosetPoset G))).toFinset := by rfl

@[simp]
theorem mem_cosetFinset (κ : CosetPoset G) : κ ∈ cosetFinset G := by
  rw [cosetFinset_def, Set.Finite.mem_toFinset]
  exact Set.mem_univ κ

/-- The finite set `H \ G` of right cosets of `H ≤ G` inside `CosetPoset G`. -/
noncomputable def rightCosetFinset (H : Subgroup G) : Finset (CosetPoset G) :=
  (cosetFinset G).filter (fun κ ↦ κ.leftSubgroup = H)

/-- Definitional unfolding of `rightCosetFinset`. -/
theorem rightCosetFinset_def (H : Subgroup G) :
    rightCosetFinset H = (cosetFinset G).filter (fun κ ↦ κ.leftSubgroup = H) := by rfl

@[simp, grind =]
theorem mem_rightCosetFinset {H : Subgroup G} {κ : CosetPoset G} :
    κ ∈ rightCosetFinset H ↔ κ.leftSubgroup = H := by
  rw [rightCosetFinset_def, Finset.mem_filter, and_iff_right (mem_cosetFinset κ)]

/-- Membership in `rightCosetFinset H` holds iff `κ = CosetPoset.ofRightCoset H x` for some `x`. -/
theorem mem_rightCosetFinset_iff_exists {H : Subgroup G} {κ : CosetPoset G} :
    κ ∈ rightCosetFinset H ↔ ∃ x : G, κ = CosetPoset.ofRightCoset H x := by
  rw [mem_rightCosetFinset, CosetPoset.exists_ofRightCoset_iff_leftSubgroup_eq]

/-- The cardinality of `rightCosetFinset H` equals the subgroup index `[G : H]`. -/
@[simp]
theorem card_rightCosetFinset (H : Subgroup G) : (rightCosetFinset H).card = H.index := by
  classical
  let _ : Fintype (CosetPoset G) := Fintype.ofFinite (CosetPoset G)
  rw [← CosetPoset.natCard_leftSubgroup_eq H, Nat.card_eq_fintype_card,
    ← Fintype.card_coe (rightCosetFinset H)]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_rightCosetFinset)

variable (G) in
/-- The finite set `𝓚^g` of cosets in `CosetPoset G` fixed by `g ∈ G`. -/
noncomputable def fixedCosetFinset (g : G) : Finset (CosetPoset G) :=
  (cosetFinset G).filter (fun κ ↦ g • κ = κ)

variable (G) in
/-- Definitional unfolding of `fixedCosetFinset`. -/
theorem fixedCosetFinset_def (g : G) :
    fixedCosetFinset G g = (cosetFinset G).filter (fun κ ↦ g • κ = κ) := by rfl

@[simp, grind =]
theorem mem_fixedCosetFinset {g : G} {κ : CosetPoset G} :
    κ ∈ fixedCosetFinset G g ↔ g • κ = κ := by
  rw [fixedCosetFinset_def, Finset.mem_filter, and_iff_right (mem_cosetFinset κ)]

/-- A coset `κ` belongs to `fixedCosetFinset G g` if and only if `g ∈ κ.leftSubgroup`. -/
theorem mem_fixedCosetFinset_iff_mem_leftSubgroup {g : G} {κ : CosetPoset G} :
    κ ∈ fixedCosetFinset G g ↔ g ∈ κ.leftSubgroup := by
  rw [mem_fixedCosetFinset, CosetPoset.smul_eq_self_iff]

/-- Every right coset in `H \ G` belongs to `𝓚^g` if and only if `g ∈ H`. -/
@[simp, grind =]
theorem rightCosetFinset_subset_fixedCosetFinset_iff {H : Subgroup G} {g : G} :
    rightCosetFinset H ⊆ fixedCosetFinset G g ↔ g ∈ H := by
  refine ⟨fun hsub ↦ ?_, fun hg _ hκ ↦ ?_⟩
  · simpa [mem_fixedCosetFinset_iff_mem_leftSubgroup] using
      hsub (by simp : CosetPoset.ofSubgroup H ∈ rightCosetFinset H)
  · rw [mem_fixedCosetFinset_iff_mem_leftSubgroup, mem_rightCosetFinset.mp hκ]
    exact hg

variable (G) in
/-- The canonical integer Möbius function `μ_𝓚(κ₁, κ₂)` of `CosetPoset G`. -/
noncomputable def cosetMu (κ₁ κ₂ : CosetPoset G) : ℤ :=
  (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (CosetPoset G)) κ₁ κ₂

variable (G) in
/-- Definitional unfolding of `cosetMu`. -/
theorem cosetMu_def (κ₁ κ₂ : CosetPoset G) :
    cosetMu G κ₁ κ₂ = (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (CosetPoset G)) κ₁ κ₂ := by rfl

variable (G) in
/-- The intrinsic integer Möbius function `μ_g(κ₁, κ₂)` of the fixed-point poset
`MulAction.fixedBy (CosetPoset G) g` (`𝓚^g`). -/
noncomputable def fixedCosetMu (g : G) (κ₁ κ₂ : MulAction.fixedBy (CosetPoset G) g) : ℤ :=
  (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (MulAction.fixedBy (CosetPoset G) g)) κ₁ κ₂

variable (G) in
/-- Definitional unfolding of `fixedCosetMu`. -/
theorem fixedCosetMu_def (g : G) (κ₁ κ₂ : MulAction.fixedBy (CosetPoset G) g) :
    fixedCosetMu G g κ₁ κ₂ =
      (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (MulAction.fixedBy (CosetPoset G) g)) κ₁ κ₂ := by
  rfl

/-- Because `𝓚^g` is an order-convex subset of `CosetPoset G`, its intrinsic Möbius function
`fixedCosetMu G g` agrees with `cosetMu G`. -/
theorem fixedCosetMu_eq_cosetMu (g : G) (κ₁ κ₂ : MulAction.fixedBy (CosetPoset G) g) :
    fixedCosetMu G g κ₁ κ₂ = cosetMu G κ₁.1 κ₂.1 := by
  rw [fixedCosetMu_def, cosetMu_def]
  exact IncidenceAlgebra.mu_subtype_of_ordConnected (CosetPoset.ordConnected_fixedBy g) κ₁ κ₂

/-- At any identity coset `CosetPoset.ofSubgroup H`, the coset-poset Möbius value to `⊤` agrees
with the subgroup-lattice Möbius value `subgroupMu G H ⊤`. -/
@[simp]
theorem cosetMu_ofSubgroup_top (H : Subgroup G) :
    cosetMu G (CosetPoset.ofSubgroup H) ⊤ = subgroupMu G H ⊤ := by
  classical
  let aSub : Set.Icc H (⊤ : Subgroup G) := ⟨H, le_rfl, le_top⟩
  let bSub : Set.Icc H (⊤ : Subgroup G) := ⟨⊤, le_top, le_rfl⟩
  let e := CosetPoset.iccOfSubgroupTopOrderIso H
  have ha : (e aSub : CosetPoset G) = CosetPoset.ofSubgroup H :=
    CosetPoset.iccOfSubgroupTopOrderIso_apply H aSub
  have hb : (e bSub : CosetPoset G) = ⊤ :=
    (CosetPoset.iccOfSubgroupTopOrderIso_apply H bSub).trans (CosetPoset.ofSubgroup_top G)
  calc
    cosetMu G (CosetPoset.ofSubgroup H) ⊤
      = IncidenceAlgebra.mu ℤ (e aSub).1 (e bSub).1 := by rw [cosetMu_def, ha, hb]
    _ = IncidenceAlgebra.mu ℤ (e aSub) (e bSub) := (IncidenceAlgebra.mu_subtype_Icc _ _).symm
    _ = IncidenceAlgebra.mu ℤ aSub bSub := e.mu_map aSub bSub
    _ = IncidenceAlgebra.mu ℤ H (⊤ : Subgroup G) := IncidenceAlgebra.mu_subtype_Icc aSub bSub
    _ = subgroupMu G H ⊤ := (subgroupMu_eq_mu H ⊤).symm

/-- For every subgroup `H ≤ G` and every `x ∈ G`, `μ_𝓚(Hx, G) = μ_G(H, G)`. -/
@[simp]
theorem cosetMu_ofRightCoset_top (H : Subgroup G) (x : G) :
    cosetMu G (CosetPoset.ofRightCoset H x) ⊤ = subgroupMu G H ⊤ := by
  rw [cosetMu_def, ← CosetPoset.rightTranslateOrderIso_ofSubgroup x H,
    ← CosetPoset.rightTranslateOrderIso_top x,
    (CosetPoset.rightTranslateOrderIso x).mu_map, ← cosetMu_def, cosetMu_ofSubgroup_top]

/-- For every coset `κ : CosetPoset G`, `μ_𝓚(κ, G) = μ_G(κ.leftSubgroup, G)`. -/
theorem cosetMu_top_eq_subgroupMu_leftSubgroup (κ : CosetPoset G) :
    cosetMu G κ ⊤ = subgroupMu G κ.leftSubgroup ⊤ := by
  obtain ⟨x, hx⟩ := κ.nonempty_coe
  conv_lhs => rw [CosetPoset.eq_ofRightCoset_leftSubgroup hx]
  exact cosetMu_ofRightCoset_top κ.leftSubgroup x

/-- S. Bouc's coset-poset Möbius identity over `rightCosetFinset H`:
`[G : H] * μ_G(H, G) = ∑_{κ ∈ H \ G} μ_𝓚(κ, G)`. -/
theorem index_mul_subgroupMu_top_eq_sum_rightCosetFinset_cosetMu (H : Subgroup G) :
    (H.index : ℤ) * subgroupMu G H ⊤ = ∑ κ ∈ rightCosetFinset H, cosetMu G κ ⊤ := by
  have hcongr : ∑ κ ∈ rightCosetFinset H, cosetMu G κ ⊤ =
      ∑ _κ ∈ rightCosetFinset H, subgroupMu G H ⊤ :=
    Finset.sum_congr rfl fun κ hκ ↦ by
      rw [cosetMu_top_eq_subgroupMu_leftSubgroup, mem_rightCosetFinset.mp hκ]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_rightCosetFinset]

/-- S. Bouc's coset-poset Möbius identity indexed directly over the right-coset quotient
`Quotient (QuotientGroup.rightRel H)`. -/
theorem index_mul_subgroupMu_top_eq_finsum_quotient_rightRel (H : Subgroup G) :
    (H.index : ℤ) * subgroupMu G H ⊤ =
      ∑ᶠ q : Quotient (QuotientGroup.rightRel H),
        cosetMu G (CosetPoset.rightCosetFiberEquiv H q).1 ⊤ := by
  classical
  let _ : Fintype (Quotient (QuotientGroup.rightRel H)) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  have hcongr : ∑ q : Quotient (QuotientGroup.rightRel H),
      cosetMu G (CosetPoset.rightCosetFiberEquiv H q).1 ⊤ =
      ∑ _q : Quotient (QuotientGroup.rightRel H), subgroupMu G H ⊤ :=
    Finset.sum_congr rfl fun q _ ↦ by
      rw [cosetMu_top_eq_subgroupMu_leftSubgroup, (CosetPoset.rightCosetFiberEquiv H q).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H), Subgroup.index_eq_card]

/-- Fixed-coset Möbius expansion of `brownPhiInv`: `φ_{-1}(g) = ∑_{κ ∈ 𝓚^g} μ_𝓚(κ, G)`. -/
theorem brownPhiInv_eq_sum_fixedCosetFinset_cosetMu (g : G) :
    brownPhiInv G g = ∑ κ ∈ fixedCosetFinset G g, cosetMu G κ ⊤ := by
  rw [brownPhiInv_eq_sum_filter_mem]
  have hmaps : ∀ κ ∈ fixedCosetFinset G g,
      κ.leftSubgroup ∈ (subgroupFinset G).filter (fun H ↦ g ∈ H) :=
    fun κ hκ ↦ Finset.mem_filter.mpr ⟨mem_subgroupFinset κ.leftSubgroup,
      mem_fixedCosetFinset_iff_mem_leftSubgroup.mp hκ⟩
  have hpart : ∑ κ ∈ fixedCosetFinset G g, cosetMu G κ ⊤ =
      ∑ H ∈ (subgroupFinset G).filter (fun H ↦ g ∈ H),
        ∑ κ ∈ (fixedCosetFinset G g).filter (fun κ ↦ κ.leftSubgroup = H), cosetMu G κ ⊤ :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  rw [hpart]
  refine Finset.sum_congr rfl fun H hH ↦ ?_
  have hg : g ∈ H := (Finset.mem_filter.mp hH).2
  have hfib : (fixedCosetFinset G g).filter (fun κ ↦ κ.leftSubgroup = H) = rightCosetFinset H := by
    ext κ
    simp only [Finset.mem_filter, mem_fixedCosetFinset_iff_mem_leftSubgroup, mem_rightCosetFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hg, h⟩⟩
  rw [hfib, index_mul_subgroupMu_top_eq_sum_rightCosetFinset_cosetMu]

/-- Intrinsic fixed-poset Möbius expansion of `brownPhiInv`:
`φ_{-1}(g) = ∑_{κ ∈ 𝓚^g} μ_g(κ, G)`, where `μ_g` is the Möbius function of the poset `𝓚^g`. -/
theorem brownPhiInv_eq_finsum_fixedBy_fixedCosetMu (g : G) :
    brownPhiInv G g =
      ∑ᶠ κ : MulAction.fixedBy (CosetPoset G) g, fixedCosetMu G g κ (fixedByTop g) := by
  classical
  let _ : Fintype (MulAction.fixedBy (CosetPoset G) g) := Fintype.ofFinite _
  rw [brownPhiInv_eq_sum_fixedCosetFinset_cosetMu, finsum_eq_sum_of_fintype]
  refine Finset.sum_bij (fun κ hκ ↦ ⟨κ, MulAction.mem_fixedBy.mpr (mem_fixedCosetFinset.mp hκ)⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
    (fun κ _ ↦ ⟨κ.1, mem_fixedCosetFinset.mpr (MulAction.mem_fixedBy.mp κ.2), rfl⟩)
    (fun κ hκ ↦ (fixedCosetMu_eq_cosetMu g
      ⟨κ, MulAction.mem_fixedBy.mpr (mem_fixedCosetFinset.mp hκ)⟩ (fixedByTop g)).symm)

end CosetPosetMoebius

/-! ### 2. Hawkes–Isaacs–Özaydın chain permutation-character difference and dual posets -/

section ChainPermutationDifference

/-- Every group element acting monotonically on a partial order `P` preserves strict inequality
in both directions. -/
theorem smul_lt_smul_iff_of_covariant {G P : Type*} [Group G] [PartialOrder P]
    [MulAction G P] [CovariantClass G P HSMul.hSMul LE.le] (g : G) {x y : P} :
    g • x < g • y ↔ x < y := by
  have hle : ∀ {a b : P}, g • a ≤ g • b ↔ a ≤ b :=
    ⟨fun h ↦ by simpa using smul_le_smul_left g⁻¹ h, fun h ↦ smul_le_smul_left g h⟩
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hle, hle]

/-- The type of strictly increasing `r`-tuples `⊥ < c₀ < ⋯ < c_{r-1}` of non-bottom elements in a
partially ordered set `P` with bottom element `⊥`. At `r = 0`, `ProperBotChain P 0` consists of a
single empty chain corresponding to `{⊥}`. -/
@[expose]
def ProperBotChain (P : Type*) [PartialOrder P] [OrderBot P] (r : ℕ) : Type _ :=
  {c : Fin r → P // StrictMono c ∧ ∀ i, ⊥ < c i}

/-- For a finite poset `P` with `⊥`, `ProperBotChain P r` is finite for every `r : ℕ`. -/
instance instFiniteProperBotChain (P : Type*) [PartialOrder P] [OrderBot P] [Finite P] (r : ℕ) :
    Finite (ProperBotChain P r) := Subtype.finite

/-- Coordinatewise `G`-action on `ProperBotChain P r` induced by an order-preserving `G`-action on
`P`. -/
instance instMulActionProperBotChain (G P : Type*) [Group G] [PartialOrder P] [OrderBot P]
    [MulAction G P] [CovariantClass G P HSMul.hSMul LE.le] (r : ℕ) :
    MulAction G (ProperBotChain P r) where
  smul g c := ⟨fun i ↦ g • c.1 i,
    ⟨fun _ _ hij ↦ (smul_lt_smul_iff_of_covariant g).mpr (c.2.1 hij),
      fun i ↦ calc
        (⊥ : P) = g • ⊥ := (smul_bot g).symm
        _ < g • c.1 i := (smul_lt_smul_iff_of_covariant g).mpr (c.2.2 i)⟩⟩
  one_smul c := Subtype.ext (funext fun i ↦ one_smul G (c.1 i))
  mul_smul g₁ g₂ c := Subtype.ext (funext fun i ↦ mul_smul g₁ g₂ (c.1 i))

@[simp, grind =]
theorem ProperBotChain.coe_smul_apply {G P : Type*} [Group G] [PartialOrder P] [OrderBot P]
    [MulAction G P] [CovariantClass G P HSMul.hSMul LE.le] {r : ℕ} (g : G)
    (c : ProperBotChain P r) (i : Fin r) :
    (g • c).1 i = g • c.1 i := by rfl

/-- A chain `c : ProperBotChain P r` is fixed by `g ∈ G` if and only if every coordinate `c.1 i` is
fixed by `g`. -/
theorem ProperBotChain.smul_eq_self_iff {G P : Type*} [Group G] [PartialOrder P] [OrderBot P]
    [MulAction G P] [CovariantClass G P HSMul.hSMul LE.le] {r : ℕ} {g : G}
    {c : ProperBotChain P r} :
    g • c = c ↔ ∀ i, g • c.1 i = c.1 i :=
  ⟨fun h i ↦ congr_fun (congr_arg Subtype.val h) i, fun h ↦ Subtype.ext (funext h)⟩

private lemma natCard_fixedPoints_properBotChain_zero {G P : Type*} [Group G] [PartialOrder P]
    [OrderBot P] [MulAction G P] [CovariantClass G P HSMul.hSMul LE.le] (g : G) :
    Nat.card {c : ProperBotChain P 0 // g • c = c} = 1 := by
  let c₀ : ProperBotChain P 0 := ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  have _ : Unique {c : ProperBotChain P 0 // g • c = c} :=
    { default := ⟨c₀, Subtype.ext (funext fun i ↦ i.elim0)⟩
      uniq := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ i.elim0)) }
  exact Nat.card_unique

private lemma natCard_fixedPoints_properBotChain_succ {G P : Type*} [Group G] [PartialOrder P]
    [OrderBot P] [MulAction G P] [CovariantClass G P HSMul.hSMul LE.le]
    [LocallyFiniteOrder P] (g : G) (m : ℕ)
    [DecidableLT (MulAction.fixedBy P g)] [Fintype (MulAction.fixedBy P g)] :
    Nat.card {c : ProperBotChain P (m + 1) // g • c = c} =
      ∑ x : MulAction.fixedBy P g,
        (IncidenceAlgebra.strictChains (fixedByBot (P := P) g) x m).card := by
  let b : MulAction.fixedBy P g := fixedByBot g
  rw [← Finset.card_sigma, ← Fintype.card_coe (Finset.univ.sigma fun x : MulAction.fixedBy P g ↦
    IncidenceAlgebra.strictChains b x m), ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun ⟨c, hc⟩ ↦
        let hfix := ProperBotChain.smul_eq_self_iff.mp hc
        let x : MulAction.fixedBy P g := ⟨c.1 (Fin.last m), MulAction.mem_fixedBy.mpr (hfix _)⟩
        let z : Fin m → MulAction.fixedBy P g :=
          fun i ↦ ⟨c.1 i.castSucc, MulAction.mem_fixedBy.mpr (hfix i.castSucc)⟩
        ⟨⟨x, z⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ x,
          IncidenceAlgebra.mem_strictChains.mpr
            ⟨c.2.2 (Fin.last m),
              fun i ↦ Finset.mem_Ioo.mpr ⟨c.2.2 i.castSucc, c.2.1 (Fin.castSucc_lt_last i)⟩,
              fun _ _ hij ↦ c.2.1 (Fin.castSucc_lt_castSucc_iff.mp hij)⟩⟩⟩
      invFun := fun ⟨⟨x, z⟩, hz⟩ ↦
        let hch := IncidenceAlgebra.mem_strictChains.mp (Finset.mem_sigma.mp hz).2
        let f : Fin (m + 1) → P := Fin.snoc (fun i ↦ (z i).1) x.1
        ⟨⟨f, ⟨fun i j hij ↦ by
            refine Fin.lastCases ?_ (fun j' ↦ ?_) j hij
            · refine Fin.lastCases (fun h ↦ (lt_irrefl _ h).elim) (fun i' _ ↦ ?_) i
              simpa [f, Fin.snoc_castSucc, Fin.snoc_last] using (Finset.mem_Ioo.mp (hch.2.1 i')).2
            · refine Fin.lastCases
                (fun h ↦ (lt_irrefl _ (h.trans (Fin.castSucc_lt_last j'))).elim)
                (fun i' h ↦ ?_) i
              simpa [f, Fin.snoc_castSucc] using hch.2.2 (Fin.castSucc_lt_castSucc_iff.mp h),
          fun j ↦ Fin.lastCases
            (by simpa [f, Fin.snoc_last] using (show ⊥ < x.1 from hch.1))
            (fun i' ↦ by
              simpa [f, Fin.snoc_castSucc] using
                (show ⊥ < (z i').1 from (Finset.mem_Ioo.mp (hch.2.1 i')).1)) j⟩⟩,
          ProperBotChain.smul_eq_self_iff.mpr fun j ↦
            Fin.lastCases (by simpa [f, Fin.snoc_last] using MulAction.mem_fixedBy.mp x.2)
              (fun i' ↦ by simpa [f, Fin.snoc_castSucc] using MulAction.mem_fixedBy.mp (z i').2) j⟩
      left_inv := fun ⟨⟨c, _⟩, _⟩ ↦
        Subtype.ext (Subtype.ext (funext fun j ↦
          Fin.lastCases (by simp [Fin.snoc_last]) (fun i ↦ by simp [Fin.snoc_castSucc]) j))
      right_inv := fun ⟨⟨x, z⟩, _⟩ ↦
        Subtype.ext <| Sigma.ext (Subtype.ext (by simp [Fin.snoc_last]))
          (heq_of_eq (funext fun i ↦ Subtype.ext (by simp [Fin.snoc_castSucc]))) }

/-- The finite `G`-set of even-length proper strict chains `⊥ < c₀ < ⋯ < c_{r-1}` in a finite
`OrderBot` poset `P` (`0 ≤ r ≤ |P|`, `Even r`). -/
@[expose]
def EvenBotChains (P : Type*) [PartialOrder P] [OrderBot P] : Type _ :=
  Σ r : {r : Fin (Nat.card P + 1) // Even r.1}, ProperBotChain P r.1

/-- The finite `G`-set of odd-length proper strict chains `⊥ < c₀ < ⋯ < c_{r-1}` in a finite
`OrderBot` poset `P` (`0 ≤ r ≤ |P|`, `Odd r`). -/
@[expose]
def OddBotChains (P : Type*) [PartialOrder P] [OrderBot P] : Type _ :=
  Σ r : {r : Fin (Nat.card P + 1) // Odd r.1}, ProperBotChain P r.1

/-- `EvenBotChains P` is finite when `P` is finite. -/
instance instFiniteEvenBotChains (P : Type*) [PartialOrder P] [OrderBot P] [Finite P] :
    Finite (EvenBotChains P) := Finite.instSigma

/-- `OddBotChains P` is finite when `P` is finite. -/
instance instFiniteOddBotChains (P : Type*) [PartialOrder P] [OrderBot P] [Finite P] :
    Finite (OddBotChains P) := Finite.instSigma

/-- Fiberwise `G`-action on `EvenBotChains P`. -/
instance instMulActionEvenBotChains (G P : Type*) [Group G] [PartialOrder P] [OrderBot P]
    [MulAction G P] [CovariantClass G P HSMul.hSMul LE.le] :
    MulAction G (EvenBotChains P) where
  smul g z := ⟨z.1, g • z.2⟩
  one_smul z := Sigma.ext rfl (heq_of_eq (one_smul G z.2))
  mul_smul g₁ g₂ z := Sigma.ext rfl (heq_of_eq (mul_smul g₁ g₂ z.2))

/-- Fiberwise `G`-action on `OddBotChains P`. -/
instance instMulActionOddBotChains (G P : Type*) [Group G] [PartialOrder P] [OrderBot P]
    [MulAction G P] [CovariantClass G P HSMul.hSMul LE.le] :
    MulAction G (OddBotChains P) where
  smul g z := ⟨z.1, g • z.2⟩
  one_smul z := Sigma.ext rfl (heq_of_eq (one_smul G z.2))
  mul_smul g₁ g₂ z := Sigma.ext rfl (heq_of_eq (mul_smul g₁ g₂ z.2))

private lemma natCard_fixedPoints_sigma_properBotChain {G P : Type*} [Group G] [PartialOrder P]
    [OrderBot P] [Finite P] [MulAction G P] [CovariantClass G P HSMul.hSMul LE.le]
    (pred : ℕ → Prop) [DecidablePred pred] (g : G) :
    Nat.card {z : Σ r : {r : Fin (Nat.card P + 1) // pred r.1}, ProperBotChain P r.1 //
        (⟨z.1, g • z.2⟩ : Σ r : {r : Fin (Nat.card P + 1) // pred r.1}, ProperBotChain P r.1) = z} =
      ∑ r ∈ (Finset.range (Nat.card P + 1)).filter pred,
        Nat.card {c : ProperBotChain P r // g • c = c} := by
  classical
  let e : {z : Σ r : {r : Fin (Nat.card P + 1) // pred r.1}, ProperBotChain P r.1 //
        (⟨z.1, g • z.2⟩ : Σ r : {r : Fin (Nat.card P + 1) // pred r.1}, ProperBotChain P r.1) = z} ≃
      Σ r : {r : Fin (Nat.card P + 1) // pred r.1}, {c : ProperBotChain P r.1 // g • c = c} :=
    { toFun := fun ⟨⟨r, c⟩, hz⟩ ↦ ⟨r, ⟨c, by simpa using (Sigma.mk.inj hz).2⟩⟩
      invFun := fun ⟨r, ⟨c, hc⟩⟩ ↦ ⟨⟨r, c⟩, Sigma.ext rfl (heq_of_eq hc)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let _ : Fintype {r : Fin (Nat.card P + 1) // pred r.1} := Fintype.ofFinite _
  rw [Nat.card_congr e, Nat.card_sigma]
  refine Finset.sum_bij (fun r _ ↦ r.1.1)
    (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r.1.2, r.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (Fin.ext h))
    (fun k hk ↦ ⟨⟨⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩,
      (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- For any finite `OrderBot` poset `P` equipped with an order-preserving action of a group `G`
and any `g ∈ G`, the sum `∑_{x ∈ P^g} μ_{P^g}(⊥, x)` equals the number of `g`-fixed even-length
proper chains minus the number of `g`-fixed odd-length proper chains in `P`. -/
theorem finsum_fixedBy_mu_bot_eq_sub_natCard_fixedPoints {G P : Type*} [Group G] [PartialOrder P]
    [OrderBot P] [Finite P] [MulAction G P] [CovariantClass G P HSMul.hSMul LE.le]
    [LocallyFiniteOrder P] [DecidableEq P] (g : G) :
    (∑ᶠ x : MulAction.fixedBy P g,
        (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (MulAction.fixedBy P g))
          (fixedByBot g) x) =
      (Nat.card {z : EvenBotChains P // g • z = z} : ℤ) -
        (Nat.card {z : OddBotChains P // g • z = z} : ℤ) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype (MulAction.fixedBy P g) := Fintype.ofFinite _
  let b : MulAction.fixedBy P g := fixedByBot g
  let N : ℕ := Nat.card P + 1
  rw [finsum_eq_sum_of_fintype]
  have hhall : ∀ x : MulAction.fixedBy P g,
      (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (MulAction.fixedBy P g)) b x =
        (if b = x then 1 else 0) +
          ∑ r ∈ Finset.Ico 1 N,
            (-1 : ℤ) ^ r • ((IncidenceAlgebra.strictChains b x (r - 1)).card : ℤ) := fun x ↦ by
    refine IncidenceAlgebra.mu_apply_eq_alternating_sum_strictChains ?_
    have h1 : (Finset.Ioc b x).card ≤ Fintype.card (MulAction.fixedBy P g) := Finset.card_le_univ _
    have h2 : Fintype.card (MulAction.fixedBy P g) ≤ Fintype.card P := Fintype.card_subtype_le _
    have h3 : Fintype.card P = Nat.card P := (Nat.card_eq_fintype_card (α := P)).symm
    dsimp [N]; omega
  rw [Finset.sum_congr rfl fun x _ ↦ hhall x, Finset.sum_add_distrib]
  have hdiag : (∑ x : MulAction.fixedBy P g, if b = x then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_eq_single b (fun x _ hxb ↦ ite_eq_right hxb.symm)
      (fun hb ↦ (hb (Finset.mem_univ b)).elim), ite_eq_left rfl]
  rw [hdiag, Finset.sum_comm]
  have htail : ∑ r ∈ Finset.Ico 1 N,
      ∑ x : MulAction.fixedBy P g,
        (-1 : ℤ) ^ r • ((IncidenceAlgebra.strictChains b x (r - 1)).card : ℤ) =
      ∑ r ∈ Finset.Ico 1 N,
        (-1 : ℤ) ^ r * (Nat.card {c : ProperBotChain P r // g • c = c} : ℤ) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp_rw [zsmul_eq_mul, ← Finset.mul_sum, ← Nat.cast_sum]
    congr 1
    have hcard := natCard_fixedPoints_properBotChain_succ (G := G) (P := P) g (r - 1)
    rw [Nat.sub_add_cancel (Finset.mem_Ico.mp hr).1] at hcard
    exact_mod_cast hcard.symm
  have hr : Finset.range N = Finset.cons 0 (Finset.Ico 1 N)
      (fun h0 ↦ Nat.not_succ_le_zero 0 (Finset.mem_Ico.mp h0).1) := by
    ext r; simp only [Finset.mem_range, Finset.mem_cons, Finset.mem_Ico]; dsimp [N]; omega
  have hrange : (1 : ℤ) +
      ∑ r ∈ Finset.Ico 1 N,
        (-1 : ℤ) ^ r * (Nat.card {c : ProperBotChain P r // g • c = c} : ℤ) =
      ∑ r ∈ Finset.range N,
        (-1 : ℤ) ^ r * (Nat.card {c : ProperBotChain P r // g • c = c} : ℤ) := by
    rw [hr, Finset.sum_cons, pow_zero, one_mul, natCard_fixedPoints_properBotChain_zero,
      Nat.cast_one]
  rw [htail, hrange]
  have hsplit : Finset.range N = (Finset.range N).filter Even ∪ (Finset.range N).filter Odd := by
    ext r; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hm ↦ (Nat.even_or_odd r).imp (fun he ↦ ⟨hm, he⟩) (fun ho ↦ ⟨hm, ho⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint ((Finset.range N).filter Even) ((Finset.range N).filter Odd) :=
    Finset.disjoint_filter.mpr fun _ _ he ho ↦ (Nat.not_odd_iff_even.mpr he) ho
  have heven : Nat.card {z : EvenBotChains P // g • z = z} =
      ∑ r ∈ (Finset.range N).filter Even, Nat.card {c : ProperBotChain P r // g • c = c} :=
    natCard_fixedPoints_sigma_properBotChain Even g
  have hodd : Nat.card {z : OddBotChains P // g • z = z} =
      ∑ r ∈ (Finset.range N).filter Odd, Nat.card {c : ProperBotChain P r // g • c = c} :=
    natCard_fixedPoints_sigma_properBotChain Odd g
  rw [hsplit, Finset.sum_union hdisj, heven, hodd, Nat.cast_sum, Nat.cast_sum, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun r hr ↦ by rw [((Finset.mem_filter.mp hr).2).neg_one_pow, one_mul]
  · exact Finset.sum_congr rfl fun r hr ↦ by
      rw [((Finset.mem_filter.mp hr).2).neg_one_pow, neg_one_mul]

/-- Over any field `k`, the fixed-poset Möbius sum `g ↦ ∑_{x ∈ P^g} μ_{P^g}(⊥, x)` on a finite
`OrderBot` `G`-poset `P` is the difference of the permutation characters of `EvenBotChains P` and
`OddBotChains P`. -/
theorem finsum_fixedBy_mu_bot_cast_eq_char_ofMulAction_sub (k : Type*) [Field k] {G P : Type*}
    [Group G] [PartialOrder P] [OrderBot P] [Finite P] [MulAction G P]
    [CovariantClass G P HSMul.hSMul LE.le] [LocallyFiniteOrder P] [DecidableEq P] (g : G) :
    ((∑ᶠ x : MulAction.fixedBy P g,
        (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (MulAction.fixedBy P g))
          (fixedByBot g) x : ℤ) : k) =
      (Representation.ofMulAction k G (EvenBotChains P)).character g -
        (Representation.ofMulAction k G (OddBotChains P)).character g := by
  rw [finsum_fixedBy_mu_bot_eq_sub_natCard_fixedPoints, Int.cast_sub, Int.cast_natCast,
    Int.cast_natCast, TauCeti.char_ofMulAction, TauCeti.char_ofMulAction]

/-- Over any field `k`, the fixed-poset Möbius sum `g ↦ ∑_{x ∈ P^g} μ_{P^g}(⊥, x)` on a finite
`OrderBot` `G`-poset `P` belongs to `TauCeti.virtualCharacters k G`. -/
theorem finsum_fixedBy_mu_bot_cast_mem_virtualCharacters (k : Type*) [Field k] {G P : Type*}
    [Group G] [PartialOrder P] [OrderBot P] [Finite P] [MulAction G P]
    [CovariantClass G P HSMul.hSMul LE.le] [LocallyFiniteOrder P] [DecidableEq P] :
    (fun g : G ↦ ((∑ᶠ x : MulAction.fixedBy P g,
        (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (MulAction.fixedBy P g))
          (fixedByBot g) x : ℤ) : k)) ∈ TauCeti.virtualCharacters k G := by
  have : Module.Finite k (MonoidAlgebra k (EvenBotChains P)) :=
    Module.Finite.of_basis (MonoidAlgebra.basis (EvenBotChains P) k)
  have : Module.Finite k (MonoidAlgebra k (OddBotChains P)) :=
    Module.Finite.of_basis (MonoidAlgebra.basis (OddBotChains P) k)
  rw [TauCeti.mem_virtualCharacters_iff_exists_eq_character_sub_character]
  refine ⟨FDRep.ofShrink (Representation.ofMulAction k G (EvenBotChains P)),
    FDRep.ofShrink (Representation.ofMulAction k G (OddBotChains P)), ?_⟩
  funext g
  rw [Pi.sub_apply, FDRep.character_ofShrink, FDRep.character_ofShrink,
    finsum_fixedBy_mu_bot_cast_eq_char_ofMulAction_sub]

/-- Order isomorphism identifying `MulAction.fixedBy Pᵒᵈ g` with `(MulAction.fixedBy P g)ᵒᵈ`. -/
def fixedByOrderDualIso {G P : Type*} [Group G] [PartialOrder P] [MulAction G P] (g : G) :
    MulAction.fixedBy Pᵒᵈ g ≃o (MulAction.fixedBy P g)ᵒᵈ where
  toFun x := OrderDual.toDual ⟨OrderDual.ofDual x.1, x.2⟩
  invFun y := ⟨OrderDual.toDual (OrderDual.ofDual y).1, (OrderDual.ofDual y).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- On any finite `OrderTop` `G`-poset `P`, the bottom-anchored fixed-poset Möbius sum on the
dual poset `Pᵒᵈ` agrees with the top-anchored fixed-poset Möbius sum `∑_{x ∈ P^g} μ_{P^g}(x, ⊤)`
on `P`. -/
theorem finsum_fixedBy_orderDual_mu_bot_eq_finsum_fixedBy_mu_top {G P : Type*} [Group G]
    [PartialOrder P] [OrderTop P] [Finite P] [MulAction G P]
    [CovariantClass G P HSMul.hSMul LE.le] [LocallyFiniteOrder P] [DecidableEq P] (g : G) :
    (∑ᶠ x : MulAction.fixedBy Pᵒᵈ g,
        (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (MulAction.fixedBy Pᵒᵈ g))
          (fixedByBot g) x) =
      ∑ᶠ y : MulAction.fixedBy P g,
        (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (MulAction.fixedBy P g))
          y (fixedByTop g) := by
  classical
  let _ : Fintype (MulAction.fixedBy Pᵒᵈ g) := Fintype.ofFinite _
  let _ : Fintype (MulAction.fixedBy P g) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  let iso := fixedByOrderDualIso (G := G) (P := P) g
  refine Finset.sum_bij (fun x _ ↦ OrderDual.ofDual (iso x)) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ iso.injective (OrderDual.ofDual.injective h))
    (fun y _ ↦ ⟨iso.symm (OrderDual.toDual y), Finset.mem_univ _, by simp⟩) (fun x _ ↦ ?_)
  have hmap := iso.mu_map (𝕜 := ℤ) (fixedByBot g) x
  have hbot : iso (fixedByBot g) = OrderDual.toDual (fixedByTop (P := P) g) := rfl
  have hx : iso x = OrderDual.toDual (OrderDual.ofDual (iso x)) := rfl
  rw [← hmap, hbot, hx, IncidenceAlgebra.mu_toDual]
  rfl

/-- The `G`-set of even-length proper strict coset chains in `(CosetPoset G)ᵒᵈ` (proper
coset chains below `G` in `CosetPoset G`). -/
@[expose]
def EvenCosetChains (G : Type*) [Group G] : Type _ := EvenBotChains (CosetPoset G)ᵒᵈ

/-- The `G`-set of odd-length proper strict coset chains in `(CosetPoset G)ᵒᵈ` (proper
coset chains below `G` in `CosetPoset G`). -/
@[expose]
def OddCosetChains (G : Type*) [Group G] : Type _ := OddBotChains (CosetPoset G)ᵒᵈ

/-- `EvenCosetChains G` is finite for every finite group `G`. -/
instance instFiniteEvenCosetChains (G : Type*) [Group G] [Finite G] :
    Finite (EvenCosetChains G) := instFiniteEvenBotChains (CosetPoset G)ᵒᵈ

/-- `OddCosetChains G` is finite for every finite group `G`. -/
instance instFiniteOddCosetChains (G : Type*) [Group G] [Finite G] :
    Finite (OddCosetChains G) := instFiniteOddBotChains (CosetPoset G)ᵒᵈ

/-- Left-translation `G`-action on `EvenCosetChains G`. -/
instance instMulActionEvenCosetChains (G : Type*) [Group G] :
    MulAction G (EvenCosetChains G) := instMulActionEvenBotChains G (CosetPoset G)ᵒᵈ

/-- Left-translation `G`-action on `OddCosetChains G`. -/
instance instMulActionOddCosetChains (G : Type*) [Group G] :
    MulAction G (OddCosetChains G) := instMulActionOddBotChains G (CosetPoset G)ᵒᵈ

/-- Characteristic-free fixed-point difference identity for `brownPhiInv`: for every `g ∈ G`,
`φ_{-1}(g)` equals the number of `g`-fixed even-length coset chains minus the number of `g`-fixed
odd-length coset chains. -/
theorem brownPhiInv_eq_sub_natCard_fixedPoints {G : Type*} [Group G] [Finite G] (g : G) :
    brownPhiInv G g =
      (Nat.card {x : EvenCosetChains G // g • x = x} : ℤ) -
        (Nat.card {x : OddCosetChains G // g • x = x} : ℤ) := by
  rw [brownPhiInv_eq_finsum_fixedBy_fixedCosetMu]
  simp_rw [fixedCosetMu_def]
  rw [← finsum_fixedBy_orderDual_mu_bot_eq_finsum_fixedBy_mu_top,
    finsum_fixedBy_mu_bot_eq_sub_natCard_fixedPoints]
  rfl

/-- Over any field `k`, `(brownPhiInv G g : k)` is the difference of the permutation characters of
`G` on `EvenCosetChains G` and `OddCosetChains G`. -/
theorem brownPhiInv_cast_eq_char_ofMulAction_sub (k : Type*) [Field k] {G : Type*} [Group G]
    [Finite G] (g : G) :
    (brownPhiInv G g : k) =
      (Representation.ofMulAction k G (EvenCosetChains G)).character g -
        (Representation.ofMulAction k G (OddCosetChains G)).character g := by
  rw [brownPhiInv_eq_sub_natCard_fixedPoints, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    TauCeti.char_ofMulAction, TauCeti.char_ofMulAction]

/-- Over `ℂ`, `(brownPhiInv G g : ℂ)` is the difference of the complex permutation characters of
`G` on `EvenCosetChains G` and `OddCosetChains G`. -/
theorem brownPhiInv_eq_char_ofMulAction_sub {G : Type*} [Group G] [Finite G] (g : G) :
    (brownPhiInv G g : ℂ) =
      (Representation.ofMulAction ℂ G (EvenCosetChains G)).character g -
        (Representation.ofMulAction ℂ G (OddCosetChains G)).character g :=
  brownPhiInv_cast_eq_char_ofMulAction_sub ℂ g

/-- Over any field `k`, `g ↦ (brownPhiInv G g : k)` is a difference of two finite permutation
characters of `G`. -/
theorem exists_mulAction_char_sub_eq_brownPhiInv_cast.{u, v} (k : Type u) [Field k]
    (G : Type v) [Group G] [Finite G] :
    ∃ (X Y : Type v) (_ : Finite X) (_ : Finite Y) (_ : MulAction G X) (_ : MulAction G Y),
      ∀ g : G, (brownPhiInv G g : k) =
        (Representation.ofMulAction k G X).character g -
          (Representation.ofMulAction k G Y).character g :=
  ⟨EvenCosetChains G, OddCosetChains G, inferInstance, inferInstance, inferInstance, inferInstance,
    brownPhiInv_cast_eq_char_ofMulAction_sub k⟩

/-- Over `ℂ`, `g ↦ (brownPhiInv G g : ℂ)` is a difference of two finite permutation characters of
`G`. -/
theorem exists_mulAction_char_sub_eq_brownPhiInv.{v} (G : Type v) [Group G] [Finite G] :
    ∃ (X Y : Type v) (_ : Finite X) (_ : Finite Y) (_ : MulAction G X) (_ : MulAction G Y),
      ∀ g : G, (brownPhiInv G g : ℂ) =
        (Representation.ofMulAction ℂ G X).character g -
          (Representation.ofMulAction ℂ G Y).character g :=
  exists_mulAction_char_sub_eq_brownPhiInv_cast ℂ G

end ChainPermutationDifference

end Papers.arxiv_1907_00513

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

public import PaperLib.GroupTheory.Coset.Affine
public import Mathlib.GroupTheory.Index

import Mathlib.Algebra.Order.Group.Action

/-!
# The Inclusive Coset Poset $\mathcal{K}$, $G$-Action, and Fixed-Point Subposets $\mathcal{K}^g$

This module formalizes the inclusive coset poset $\mathcal{K} = \{Hx \mid H \le G,\, x \in G\}$
(including $G$ itself as $\top$), its canonical left-direction subgroup $\kappa * \kappa^{-1}$, the
right-coset fiber bijection of size $[G : H]$, the order-compatible left-translation $G$-action on
$\mathcal{K}$, and order-convexity of the fixed-point subposets $\mathcal{K}^g$ from Matthé van der
Lee, *Elementary Proof of a Theorem of Hawkes, Isaacs and Özaydın* (`arXiv:1907.00513`,
`main.tex`, Section 6 lines 505–512).

## Main declarations

* **Inclusive coset poset $\mathcal{K}$ and canonical left-direction subgroup**:
  - `Papers.arxiv_1907_00513.CosetPoset`: `{S : Set G // Subgroup.IsMulCoset S}` ordered by
    `⊆`.
  - `Papers.arxiv_1907_00513.CosetPoset.ofSubgroup`,
    `Papers.arxiv_1907_00513.CosetPoset.ofLeftCoset`,
    `Papers.arxiv_1907_00513.CosetPoset.ofRightCoset`,
    `Papers.arxiv_1907_00513.CosetPoset.leftSubgroup`,
    `Papers.arxiv_1907_00513.CosetPoset.rightCosetFiberEquiv`: coset constructors,
    $Hx = x(x^{-1}Hx)$, unique left-direction subgroup, and the right-coset fiber bijection of
    size $[G : H]$.
* **Order-compatible $G$-action and fixed-point posets $\mathcal{K}^g$**:
  - `Papers.arxiv_1907_00513.instMulActionCosetPoset`,
    `Papers.arxiv_1907_00513.instCovariantClassCosetPosetLE`,
    `Papers.arxiv_1907_00513.CosetPoset.smulOrderIso`,
    `Papers.arxiv_1907_00513.CosetPoset.rightTranslateOrderIso`: left- and right-translation
    order automorphisms on `CosetPoset G`.
  - `Papers.arxiv_1907_00513.CosetPoset.smul_ofRightCoset_eq_self_iff`,
    `Papers.arxiv_1907_00513.CosetPoset.smul_eq_self_iff`,
    `Papers.arxiv_1907_00513.CosetPoset.isUpperSet_fixedBy`,
    `Papers.arxiv_1907_00513.CosetPoset.ordConnected_fixedBy`: fixed-coset characterization
    $g \cdot (Hx) = Hx \iff g \in H$ and order-convexity of $\mathcal{K}^g$.

## Source correspondence

All references are to `main.tex`, Section 6 (lines 505–512):
* **Coset poset $\mathcal{K}$, $G$-action, and fixed points (lines 506–507)**:
  `Papers.arxiv_1907_00513.CosetPoset`,
  `Papers.arxiv_1907_00513.CosetPoset.ofRightCoset`,
  `Papers.arxiv_1907_00513.CosetPoset.ofRightCoset_eq_ofLeftCoset_conj`,
  `Papers.arxiv_1907_00513.CosetPoset.exists_ofRightCoset`,
  `Papers.arxiv_1907_00513.instMulActionCosetPoset`,
  `Papers.arxiv_1907_00513.instCovariantClassCosetPosetLE`,
  `Papers.arxiv_1907_00513.CosetPoset.smulOrderIso`,
  `Papers.arxiv_1907_00513.CosetPoset.smul_ofRightCoset_eq_self_iff`,
  `Papers.arxiv_1907_00513.CosetPoset.smul_eq_self_iff`.
* **Convexity of $\mathcal{K}^g$ and interval embedding $[H, \top] \simeq [Hx, \top]$ (line
  512)**: `Papers.arxiv_1907_00513.CosetPoset.ordConnected_fixedBy`,
  `Papers.arxiv_1907_00513.CosetPoset.iccOfSubgroupTopOrderIso`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1907_00513

open MulOpposite
open scoped Pointwise

/-! ### 1. The inclusive coset poset `CosetPoset G` and canonical left-direction subgroups -/

section CosetPosetBasic

variable {G : Type*} [Group G]

variable (G) in
/-- The inclusive coset poset `𝓚 = {Hx | H ≤ G, x ∈ G}` of a group `G`, modeled as the subtype of
all coset subsets of `G` (including `Set.univ` as `⊤`), ordered by set inclusion. -/
def CosetPoset : Type _ := {S : Set G // Subgroup.IsMulCoset S}

/-- Construct an element of `CosetPoset G` from a subset `S ⊆ G` and `Subgroup.IsMulCoset S`. -/
def CosetPoset.mk (S : Set G) (hS : Subgroup.IsMulCoset S) : CosetPoset G := ⟨S, hS⟩

/-- Definitional unfolding of `CosetPoset.mk`. -/
theorem CosetPoset.mk_def (S : Set G) (hS : Subgroup.IsMulCoset S) :
    CosetPoset.mk S hS = ⟨S, hS⟩ := rfl

variable (G) in
/-- Coercion to `Set G` and membership on `CosetPoset G`. -/
instance instSetLikeCosetPoset : SetLike (CosetPoset G) G := ⟨Subtype.val, Subtype.val_injective⟩

variable (G) in
/-- Partial order on `CosetPoset G` ordered by subset inclusion `⊆`. -/
instance instPartialOrderCosetPoset : PartialOrder (CosetPoset G) := .ofSetLike (CosetPoset G)

/-- Extensionality for `CosetPoset G` via group-element membership. -/
@[ext]
theorem CosetPoset.ext {κ₁ κ₂ : CosetPoset G} (h : ∀ x, x ∈ κ₁ ↔ x ∈ κ₂) : κ₁ = κ₂ :=
  SetLike.ext h

@[simp, norm_cast]
theorem CosetPoset.coe_mk (S : Set G) (hS : Subgroup.IsMulCoset S) :
    (CosetPoset.mk S hS : Set G) = S := rfl

@[simp, grind =]
theorem CosetPoset.mem_mk {S : Set G} {hS : Subgroup.IsMulCoset S} {x : G} :
    x ∈ CosetPoset.mk S hS ↔ x ∈ S := Iff.rfl

/-- Every element of `CosetPoset G` coerces to a coset subset of `G`. -/
theorem CosetPoset.isMulCoset_coe (κ : CosetPoset G) : Subgroup.IsMulCoset (κ : Set G) := κ.2

/-- Every coset in `CosetPoset G` is nonempty as a subset of `G`. -/
theorem CosetPoset.nonempty_coe (κ : CosetPoset G) : (κ : Set G).Nonempty := κ.2.nonempty

variable (G) in
/-- For a finite group `G`, the inclusive coset poset `CosetPoset G` is finite. -/
instance instFiniteCosetPoset [Finite G] : Finite (CosetPoset G) := Subtype.finite

variable (G) in
/-- The ambient group `G` (`Set.univ`) as the top element `⊤` of `CosetPoset G`. -/
instance instTopCosetPoset : Top (CosetPoset G) :=
  ⟨CosetPoset.mk Set.univ Subgroup.isMulCoset_univ⟩

variable (G) in
/-- `CosetPoset G` has top element `⊤` corresponding to `G` itself (`Set.univ`). -/
instance instOrderTopCosetPoset : OrderTop (CosetPoset G) where
  top := ⊤
  le_top _ _ _ := trivial

variable (G) in
/-- Default `Inhabited` instance on `CosetPoset G` given by `⊤`. -/
instance instInhabitedCosetPoset : Inhabited (CosetPoset G) := ⟨⊤⟩

variable (G) in
@[simp, norm_cast]
theorem CosetPoset.coe_top : ((⊤ : CosetPoset G) : Set G) = Set.univ := rfl

@[simp]
theorem CosetPoset.mem_top (x : G) : x ∈ (⊤ : CosetPoset G) := trivial

/-- Embed a subgroup `H ≤ G` into `CosetPoset G` as its identity coset `(H : Set G)`. -/
def CosetPoset.ofSubgroup (H : Subgroup G) : CosetPoset G :=
  CosetPoset.mk (H : Set G) (Subgroup.isMulCoset_coe H)

/-- Definitional unfolding of `CosetPoset.ofSubgroup`. -/
theorem CosetPoset.ofSubgroup_def (H : Subgroup G) :
    CosetPoset.ofSubgroup H = CosetPoset.mk (H : Set G) (Subgroup.isMulCoset_coe H) := rfl

@[simp]
theorem CosetPoset.coe_ofSubgroup (H : Subgroup G) :
    (CosetPoset.ofSubgroup H : Set G) = (H : Set G) := rfl

@[simp, grind =]
theorem CosetPoset.mem_ofSubgroup {H : Subgroup G} {x : G} :
    x ∈ CosetPoset.ofSubgroup H ↔ x ∈ H := Iff.rfl

variable (G) in
@[simp]
theorem CosetPoset.ofSubgroup_top : CosetPoset.ofSubgroup (⊤ : Subgroup G) = ⊤ :=
  CosetPoset.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ Subgroup.mem_top x⟩

@[simp, grind =]
theorem CosetPoset.ofSubgroup_le_ofSubgroup {H K : Subgroup G} :
    CosetPoset.ofSubgroup H ≤ CosetPoset.ofSubgroup K ↔ H ≤ K := Iff.rfl

variable (G) in
/-- `CosetPoset.ofSubgroup` is injective. -/
theorem CosetPoset.ofSubgroup_injective : Function.Injective (CosetPoset.ofSubgroup (G := G)) :=
  fun _ _ h ↦ SetLike.ext fun x ↦ SetLike.ext_iff.mp h x

/-- The left coset `g • (H : Set G)` as an element of `CosetPoset G`. -/
def CosetPoset.ofLeftCoset (g : G) (H : Subgroup G) : CosetPoset G :=
  CosetPoset.mk (g • (H : Set G)) (Subgroup.isMulCoset_leftCoset g H)

/-- Definitional unfolding of `CosetPoset.ofLeftCoset`. -/
theorem CosetPoset.ofLeftCoset_def (g : G) (H : Subgroup G) :
    CosetPoset.ofLeftCoset g H =
      CosetPoset.mk (g • (H : Set G)) (Subgroup.isMulCoset_leftCoset g H) := rfl

@[simp, norm_cast]
theorem CosetPoset.coe_ofLeftCoset (g : G) (H : Subgroup G) :
    (CosetPoset.ofLeftCoset g H : Set G) = g • (H : Set G) := rfl

@[simp, grind =]
theorem CosetPoset.mem_ofLeftCoset {g x : G} {H : Subgroup G} :
    x ∈ CosetPoset.ofLeftCoset g H ↔ g⁻¹ * x ∈ H := by
  change x ∈ g • (H : Set G) ↔ g⁻¹ * x ∈ (H : Set G)
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]

/-- The right coset `Hx` (`MulOpposite.op x • (H : Set G)`) as an element of `CosetPoset G`. -/
def CosetPoset.ofRightCoset (H : Subgroup G) (x : G) : CosetPoset G :=
  CosetPoset.mk (op x • (H : Set G)) (Subgroup.isMulCoset_rightCoset x H)

/-- Definitional unfolding of `CosetPoset.ofRightCoset`. -/
theorem CosetPoset.ofRightCoset_def (H : Subgroup G) (x : G) :
    CosetPoset.ofRightCoset H x =
      CosetPoset.mk (op x • (H : Set G)) (Subgroup.isMulCoset_rightCoset x H) := rfl

@[simp, norm_cast]
theorem CosetPoset.coe_ofRightCoset (H : Subgroup G) (x : G) :
    (CosetPoset.ofRightCoset H x : Set G) = op x • (H : Set G) := rfl

@[simp, grind =]
theorem CosetPoset.mem_ofRightCoset {H : Subgroup G} {x y : G} :
    y ∈ CosetPoset.ofRightCoset H x ↔ y * x⁻¹ ∈ H := by
  change y ∈ op x • (H : Set G) ↔ y * x⁻¹ ∈ H
  refine ⟨?_, fun hy ↦ ⟨y * x⁻¹, hy, inv_mul_cancel_right y x⟩⟩
  rintro ⟨h, hh, hxy⟩
  change h * x = y at hxy
  subst hxy
  simpa using hh

theorem CosetPoset.self_mem_ofRightCoset (H : Subgroup G) (x : G) :
    x ∈ CosetPoset.ofRightCoset H x := by
  rw [CosetPoset.mem_ofRightCoset, mul_inv_cancel]
  exact H.one_mem

@[simp]
theorem CosetPoset.ofRightCoset_one (H : Subgroup G) :
    CosetPoset.ofRightCoset H 1 = CosetPoset.ofSubgroup H :=
  SetLike.coe_injective (by simp)

@[simp]
theorem CosetPoset.ofRightCoset_top (x : G) :
    CosetPoset.ofRightCoset (⊤ : Subgroup G) x = ⊤ :=
  CosetPoset.ext fun _ ↦ by simp

/-- Every right coset `Hx = x(x⁻¹ H x)` is simultaneously a left coset of the conjugate subgroup
`x⁻¹ H x`. -/
theorem CosetPoset.ofRightCoset_eq_ofLeftCoset_conj (H : Subgroup G) (x : G) :
    CosetPoset.ofRightCoset H x =
      CosetPoset.ofLeftCoset x (H.map (MulAut.conj x⁻¹).toMonoidHom) :=
  SetLike.coe_injective (Subgroup.rightCoset_eq_leftCoset_map_conj x H)

/-- Every element of `CosetPoset G` is of the form `Hx` for some `H ≤ G` and `x ∈ G`. -/
theorem CosetPoset.exists_ofRightCoset (κ : CosetPoset G) :
    ∃ (H : Subgroup G) (x : G), κ = CosetPoset.ofRightCoset H x := by
  obtain ⟨x, H, hκ⟩ := Subgroup.isMulCoset_iff_exists_rightCoset.mp κ.2
  exact ⟨H, x, SetLike.coe_injective hκ⟩

/-- Two right cosets `H₁ x₁` and `H₂ x₂` in `CosetPoset G` are equal if and only if `H₁ = H₂` and
`x₂ * x₁⁻¹ ∈ H₁`. -/
@[simp, grind =]
theorem CosetPoset.ofRightCoset_eq_iff {H₁ H₂ : Subgroup G} {x₁ x₂ : G} :
    CosetPoset.ofRightCoset H₁ x₁ = CosetPoset.ofRightCoset H₂ x₂ ↔
      H₁ = H₂ ∧ x₂ * x₁⁻¹ ∈ H₁ := by
  rw [← SetLike.coe_set_eq, CosetPoset.coe_ofRightCoset, CosetPoset.coe_ofRightCoset,
    Subgroup.rightCoset_eq_rightCoset_iff]

/-- The unique left-direction subgroup `H ≤ G` of a coset `κ : CosetPoset G` (with underlying
carrier `κ * κ⁻¹`), satisfying `κ = H x` for every `x ∈ κ`. -/
noncomputable def CosetPoset.leftSubgroup (κ : CosetPoset G) : Subgroup G :=
  κ.2.isMulTernaryClosed.leftDirectionSubgroup κ.nonempty_coe.some_mem

/-- Definitional unfolding of `CosetPoset.leftSubgroup`. -/
theorem CosetPoset.leftSubgroup_def (κ : CosetPoset G) :
    κ.leftSubgroup = κ.2.isMulTernaryClosed.leftDirectionSubgroup κ.nonempty_coe.some_mem := rfl

/-- The carrier of `κ.leftSubgroup` is the pointwise product `(κ : Set G) * (κ : Set G)⁻¹`. -/
theorem CosetPoset.coe_leftSubgroup (κ : CosetPoset G) :
    (κ.leftSubgroup : Set G) = (κ : Set G) * (κ : Set G)⁻¹ :=
  κ.2.isMulTernaryClosed.coe_leftDirectionSubgroup_eq_mul_inv κ.nonempty_coe.some_mem

@[simp, grind =]
theorem CosetPoset.leftSubgroup_ofRightCoset (H : Subgroup G) (x : G) :
    (CosetPoset.ofRightCoset H x).leftSubgroup = H :=
  SetLike.coe_injective <|
    ((CosetPoset.ofRightCoset H x).coe_leftSubgroup).trans
      (Subgroup.rightCoset_mul_inv_rightCoset x H)

@[simp, grind =]
theorem CosetPoset.leftSubgroup_ofSubgroup (H : Subgroup G) :
    (CosetPoset.ofSubgroup H).leftSubgroup = H := by
  rw [← CosetPoset.ofRightCoset_one, CosetPoset.leftSubgroup_ofRightCoset]

variable (G) in
@[simp]
theorem CosetPoset.leftSubgroup_top : (⊤ : CosetPoset G).leftSubgroup = ⊤ := by
  rw [← CosetPoset.ofSubgroup_top, CosetPoset.leftSubgroup_ofSubgroup]

/-- For every `x ∈ κ`, the coset `κ` equals the right coset
`CosetPoset.ofRightCoset κ.leftSubgroup x`. -/
theorem CosetPoset.eq_ofRightCoset_leftSubgroup {κ : CosetPoset G} {x : G} (hx : x ∈ κ) :
    κ = CosetPoset.ofRightCoset κ.leftSubgroup x := by
  apply SetLike.coe_injective
  have hdir : κ.leftSubgroup = κ.2.isMulTernaryClosed.leftDirectionSubgroup hx :=
    κ.2.isMulTernaryClosed.leftDirectionSubgroup_eq κ.nonempty_coe.some_mem hx
  rw [CosetPoset.coe_ofRightCoset, hdir]
  exact κ.2.isMulTernaryClosed.eq_op_smul_leftDirectionSubgroup hx

/-- Any coset `κ : CosetPoset G` containing `1 : G` equals
`CosetPoset.ofSubgroup κ.leftSubgroup`. -/
theorem CosetPoset.eq_ofSubgroup_leftSubgroup_of_one_mem {κ : CosetPoset G} (h1 : (1 : G) ∈ κ) :
    κ = CosetPoset.ofSubgroup κ.leftSubgroup := by
  rw [← CosetPoset.ofRightCoset_one]
  exact CosetPoset.eq_ofRightCoset_leftSubgroup h1

/-- Inclusion of cosets implies inclusion of their left-direction subgroups. -/
theorem CosetPoset.leftSubgroup_mono {κ₁ κ₂ : CosetPoset G} (h : κ₁ ≤ κ₂) :
    κ₁.leftSubgroup ≤ κ₂.leftSubgroup := by
  rw [← SetLike.coe_subset_coe, CosetPoset.coe_leftSubgroup, CosetPoset.coe_leftSubgroup]
  exact Set.mul_subset_mul h (Set.inv_subset_inv.mpr h)

/-- A coset `κ` is a right coset of `H` if and only if `κ.leftSubgroup = H`. -/
theorem CosetPoset.exists_ofRightCoset_iff_leftSubgroup_eq {κ : CosetPoset G} {H : Subgroup G} :
    (∃ x : G, κ = CosetPoset.ofRightCoset H x) ↔ κ.leftSubgroup = H := by
  refine ⟨by rintro ⟨x, rfl⟩; exact CosetPoset.leftSubgroup_ofRightCoset H x, fun hH ↦ ?_⟩
  obtain ⟨x, hx⟩ := κ.nonempty_coe
  exact ⟨x, hH ▸ CosetPoset.eq_ofRightCoset_leftSubgroup hx⟩

/-- Canonical bijection between the quotient `H \ G` (`Quotient (QuotientGroup.rightRel H)`) of
right cosets of `H` in `G` and the fiber `{κ : CosetPoset G // κ.leftSubgroup = H}`. -/
noncomputable def CosetPoset.rightCosetFiberEquiv (H : Subgroup G) :
    Quotient (QuotientGroup.rightRel H) ≃ {κ : CosetPoset G // κ.leftSubgroup = H} where
  toFun := Quotient.lift
    (fun x : G ↦ ⟨CosetPoset.ofRightCoset H x, CosetPoset.leftSubgroup_ofRightCoset H x⟩)
    (fun _ _ hxy ↦ Subtype.ext <| CosetPoset.ofRightCoset_eq_iff.mpr
      ⟨rfl, QuotientGroup.rightRel_apply.mp hxy⟩)
  invFun κ := Quotient.mk'' κ.1.nonempty_coe.some
  left_inv q := Quotient.inductionOn' q fun x ↦ by
    apply Quotient.sound'
    rw [QuotientGroup.rightRel_apply]
    have hmem : (CosetPoset.ofRightCoset H x).nonempty_coe.some ∈ CosetPoset.ofRightCoset H x :=
      (CosetPoset.ofRightCoset H x).nonempty_coe.some_mem
    rw [CosetPoset.mem_ofRightCoset] at hmem
    simpa [mul_inv_rev, inv_inv] using H.inv_mem hmem
  right_inv κ := Subtype.ext <| by
    have hx : κ.1.nonempty_coe.some ∈ κ.1 := κ.1.nonempty_coe.some_mem
    exact (κ.2 ▸ CosetPoset.eq_ofRightCoset_leftSubgroup hx).symm

@[simp, grind =]
theorem CosetPoset.rightCosetFiberEquiv_mk (H : Subgroup G) (x : G) :
    (CosetPoset.rightCosetFiberEquiv H (Quotient.mk'' x) : CosetPoset G) =
      CosetPoset.ofRightCoset H x := rfl

/-- The number of cosets in `CosetPoset G` whose left-direction subgroup is `H` equals `[G : H]`. -/
theorem CosetPoset.natCard_leftSubgroup_eq (H : Subgroup G) :
    Nat.card {κ : CosetPoset G // κ.leftSubgroup = H} = H.index := by
  rw [← Nat.card_congr (CosetPoset.rightCosetFiberEquiv H),
    Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H), Subgroup.index_eq_card]

end CosetPosetBasic

/-! ### 2. Left-translation `G`-action, order compatibility, and fixed-point posets `𝓚^g` -/

section CosetPosetAction

variable {G : Type*} [Group G]

variable (G) in
/-- Left-translation action `g • (Hx) = gHx` of `G` on `CosetPoset G`. -/
instance instMulActionCosetPoset : MulAction G (CosetPoset G) where
  smul g κ := CosetPoset.mk (g • (κ : Set G)) (κ.2.smul g)
  one_smul κ := SetLike.coe_injective (one_smul G (κ : Set G))
  mul_smul g₁ g₂ κ := SetLike.coe_injective (mul_smul g₁ g₂ (κ : Set G))

@[simp, norm_cast]
theorem CosetPoset.coe_smul (g : G) (κ : CosetPoset G) :
    ((g • κ : CosetPoset G) : Set G) = g • (κ : Set G) := rfl

@[simp, grind =]
theorem CosetPoset.mem_smul_iff {g x : G} {κ : CosetPoset G} :
    x ∈ g • κ ↔ g⁻¹ * x ∈ κ := by
  change x ∈ g • (κ : Set G) ↔ g⁻¹ * x ∈ (κ : Set G)
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]

@[simp]
theorem CosetPoset.smul_ofLeftCoset (g x : G) (H : Subgroup G) :
    g • CosetPoset.ofLeftCoset x H = CosetPoset.ofLeftCoset (g * x) H :=
  SetLike.coe_injective (smul_smul g x (H : Set G))

variable (G) in
/-- The left-translation action of `G` on `CosetPoset G` is compatible with subset inclusion. -/
instance instCovariantClassCosetPosetLE : CovariantClass G (CosetPoset G) HSMul.hSMul LE.le :=
  ⟨fun _ _ _ h ↦ Set.smul_set_mono h⟩

/-- Left translation by `g ∈ G` as an order automorphism of `CosetPoset G`. -/
def CosetPoset.smulOrderIso (g : G) : CosetPoset G ≃o CosetPoset G where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := ⟨fun h ↦ by simpa using smul_le_smul_left g⁻¹ h, fun h ↦ smul_le_smul_left g h⟩

@[simp, grind =]
theorem CosetPoset.smulOrderIso_apply (g : G) (κ : CosetPoset G) :
    CosetPoset.smulOrderIso g κ = g • κ := rfl

@[simp, grind =]
theorem CosetPoset.smulOrderIso_symm_apply (g : G) (κ : CosetPoset G) :
    (CosetPoset.smulOrderIso g).symm κ = g⁻¹ • κ := rfl

@[simp]
theorem CosetPoset.smul_le_smul_iff (g : G) {κ₁ κ₂ : CosetPoset G} :
    g • κ₁ ≤ g • κ₂ ↔ κ₁ ≤ κ₂ :=
  (CosetPoset.smulOrderIso g).map_rel_iff

@[simp]
theorem CosetPoset.smul_lt_smul_iff (g : G) {κ₁ κ₂ : CosetPoset G} :
    g • κ₁ < g • κ₂ ↔ κ₁ < κ₂ :=
  (CosetPoset.smulOrderIso g).lt_iff_lt

/-- Right translation `κ ↦ κ x` (`MulOpposite.op x • (κ : Set G)`) as an order automorphism of
`CosetPoset G`. -/
def CosetPoset.rightTranslateOrderIso (x : G) : CosetPoset G ≃o CosetPoset G where
  toFun κ := CosetPoset.mk (op x • (κ : Set G)) (κ.2.op_smul x)
  invFun κ := CosetPoset.mk (op x⁻¹ • (κ : Set G)) (κ.2.op_smul x⁻¹)
  left_inv κ := SetLike.coe_injective <| by
    change op x⁻¹ • (op x • (κ : Set G)) = (κ : Set G)
    rw [← mul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]
  right_inv κ := SetLike.coe_injective <| by
    change op x • (op x⁻¹ • (κ : Set G)) = (κ : Set G)
    rw [← mul_smul, ← op_mul, inv_mul_cancel, op_one, one_smul]
  map_rel_iff' {κ₁ κ₂} := by
    refine ⟨fun h y hy ↦ ?_, fun h ↦ Set.smul_set_mono h⟩
    have hmem : y * x ∈ op x • (κ₂ : Set G) := h ⟨y, hy, rfl⟩
    rcases hmem with ⟨z, hz, hzx⟩
    change z * x = y * x at hzx
    exact (mul_left_inj x).mp hzx ▸ hz

@[simp, norm_cast]
theorem CosetPoset.coe_rightTranslateOrderIso (x : G) (κ : CosetPoset G) :
    (CosetPoset.rightTranslateOrderIso x κ : Set G) = op x • (κ : Set G) := rfl

@[simp, grind =]
theorem CosetPoset.rightTranslateOrderIso_ofSubgroup (x : G) (H : Subgroup G) :
    CosetPoset.rightTranslateOrderIso x (CosetPoset.ofSubgroup H) =
      CosetPoset.ofRightCoset H x := rfl

theorem CosetPoset.rightTranslateOrderIso_top (x : G) :
    CosetPoset.rightTranslateOrderIso x (⊤ : CosetPoset G) = ⊤ :=
  SetLike.coe_injective (Set.eq_univ_of_forall fun y ↦
    ⟨y * x⁻¹, trivial, inv_mul_cancel_right y x⟩)

/-- An element `g ∈ G` fixes a right coset `Hx` under left translation (`g • (Hx) = Hx`) if and
only if `g ∈ H`. -/
@[grind =]
theorem CosetPoset.smul_ofRightCoset_eq_self_iff {H : Subgroup G} {x g : G} :
    g • CosetPoset.ofRightCoset H x = CosetPoset.ofRightCoset H x ↔ g ∈ H := by
  constructor
  · intro h
    have hmem : g * x ∈ g • CosetPoset.ofRightCoset H x := by
      rw [CosetPoset.mem_smul_iff, inv_mul_cancel_left]
      exact CosetPoset.self_mem_ofRightCoset H x
    rw [h, CosetPoset.mem_ofRightCoset, mul_inv_cancel_right] at hmem
    exact hmem
  · intro hg
    ext y
    rw [CosetPoset.mem_smul_iff, CosetPoset.mem_ofRightCoset, CosetPoset.mem_ofRightCoset,
      mul_assoc]
    exact H.mul_mem_cancel_left (H.inv_mem hg)

/-- An element `g ∈ G` fixes an arbitrary coset `κ : CosetPoset G` if and only if
`g ∈ κ.leftSubgroup`. -/
@[simp]
theorem CosetPoset.smul_eq_self_iff {g : G} {κ : CosetPoset G} :
    g • κ = κ ↔ g ∈ κ.leftSubgroup := by
  obtain ⟨x, hx⟩ := κ.nonempty_coe
  conv_lhs => rw [CosetPoset.eq_ofRightCoset_leftSubgroup hx]
  exact CosetPoset.smul_ofRightCoset_eq_self_iff

/-- Membership in the fixed-point set `MulAction.fixedBy (CosetPoset G) g` (`𝓚^g`) holds if and
only if `g ∈ κ.leftSubgroup`. -/
theorem CosetPoset.mem_fixedBy_iff {g : G} {κ : CosetPoset G} :
    κ ∈ MulAction.fixedBy (CosetPoset G) g ↔ g ∈ κ.leftSubgroup :=
  MulAction.mem_fixedBy.trans CosetPoset.smul_eq_self_iff

/-- The fixed-point subset `𝓚^g = MulAction.fixedBy (CosetPoset G) g` is an upper set in
`CosetPoset G`. -/
theorem CosetPoset.isUpperSet_fixedBy (g : G) :
    IsUpperSet (MulAction.fixedBy (CosetPoset G) g) :=
  fun _ _ hle hmem ↦
    CosetPoset.mem_fixedBy_iff.mpr (CosetPoset.leftSubgroup_mono hle
      (CosetPoset.mem_fixedBy_iff.mp hmem))

/-- The fixed-point subset `𝓚^g = MulAction.fixedBy (CosetPoset G) g` is an order-convex subset
of `CosetPoset G`. -/
theorem CosetPoset.ordConnected_fixedBy (g : G) :
    (MulAction.fixedBy (CosetPoset G) g).OrdConnected :=
  ⟨fun _ hx _ _ _ hz ↦ CosetPoset.isUpperSet_fixedBy g hz.1 hx⟩

/-- Order isomorphism between the subgroup interval `[H, ⊤]` in `Subgroup G` and the coset
interval `[CosetPoset.ofSubgroup H, ⊤]` in `CosetPoset G`. -/
noncomputable def CosetPoset.iccOfSubgroupTopOrderIso (H : Subgroup G) :
    Set.Icc H (⊤ : Subgroup G) ≃o Set.Icc (CosetPoset.ofSubgroup H) (⊤ : CosetPoset G) where
  toFun K := ⟨CosetPoset.ofSubgroup K.1, ⟨CosetPoset.ofSubgroup_le_ofSubgroup.mpr K.2.1, le_top⟩⟩
  invFun κ := ⟨κ.1.leftSubgroup, ⟨by simpa using CosetPoset.leftSubgroup_mono κ.2.1, le_top⟩⟩
  left_inv K := Subtype.ext (CosetPoset.leftSubgroup_ofSubgroup K.1)
  right_inv κ := Subtype.ext <|
    (CosetPoset.eq_ofSubgroup_leftSubgroup_of_one_mem (κ.2.1 H.one_mem)).symm
  map_rel_iff' := Iff.rfl

@[simp]
theorem CosetPoset.iccOfSubgroupTopOrderIso_apply (H : Subgroup G)
    (K : Set.Icc H (⊤ : Subgroup G)) :
    (CosetPoset.iccOfSubgroupTopOrderIso H K : CosetPoset G) = CosetPoset.ofSubgroup K.1 := rfl

end CosetPosetAction

end Papers.arxiv_1907_00513

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Bezhanishvili, Jim de Groot, Yde
   Venema, "Coalgebraic Geometric Logic: Basic Theory", arXiv:1903.08837,
   https://arxiv.org/abs/1903.08837, DOI: https://doi.org/10.46298/LMCS-18(4:10)2022. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1903_08837.MonotoneFrame
public import Papers.arxiv_1903_08837.OpenLiftings
import all Papers.arxiv_1903_08837.Defs

/-!
# The Monotone Neighbourhood Functor on Compact Hausdorff Spaces and Its Logic

Formalizes Sections 4.2 and 4.3 (`L1361-1725`) of
`cgl-lmcs-revision1.tex` (`arXiv:1903.08837v7`, LMCS 18(4:10),
2022): the monotone neighbourhood functor `monNbhdTopFunctor` (`D_kh`) on `CompHaus` into
`TopCat`, objectwise Stone-type duality `pt(M(opn X)) ≃ₜ D_kh X` (`monDualHomeo`), the
endofunctor `monNbhdFunctor` on `CompHaus`, the natural frame isomorphism `eta` (`etaFrmNatIso`,
`etaNatIso`), the dual equivalence `Alg(M_kr) ≌ Coalg(D_kh)ᵒᵖ` (`monAlgDualEquiv`), and the
monotone geometric modal signature `monSig` with Scott-continuity, monotonicity,
characteristicness, and box/diamond semantics.

## Main definitions

- `MonNbhd`, `dbox`, `ddiamond`, `dboxOpen`, `ddiamondOpen`, `MonNbhd.map`, `monNbhdTopFunctor`:
  monotone neighbourhood space `D_kh X` and its functor `CompHaus ⥤ TopCat`
  (`def-monotone-functor` / `def-mon-khaus`, `lem-Df-well`).
- `zeta`, `theta`, `monDualHomeo`: objectwise homeomorphism `Locale.PT (MonFrame (Opens X)) ≃ₜ
  MonNbhd X` (`thm:D-M-dual-obj`, `def:theta`).
- `monNbhdFunctor`, `eta`, `etaFrmNatIso`, `etaNatIso`, `monAlgDualEquiv`: endofunctor `D_kh` on
  `CompHaus`, natural isomorphism `M(opn X) ≅ opn(D_kh X)` (`def-eta`), and dual equivalence
  `Endofunctor.Algebra monKRFrmFunctor ≌ (Endofunctor.Coalgebra monNbhdFunctor)ᵒᵖ`
  (`thm:mon-full-duality`).
- `MonOp`, `monBoxLifting`, `monDiamondLifting`, `monSig`: monotone geometric modal signature
  `(□, ◇)` on `CompHaus` (`subsec:mon-lan`).

## Main results

- `MonNbhd.sSup_directed_mem_iff`, `MonNbhd.compl_sSup_directed_mem_iff`,
  `continuous_monNbhd_map`: directed-join characterizations and continuity of `MonNbhd.map`
  (`lem-Df-well`).
- `compl_mem_zeta_iff`, `open_mem_zeta_iff`, `theta_zeta`, `zeta_theta`, `continuous_zeta`,
  `continuous_theta`: objectwise duality equivalences and continuity (`lem:DM-2`,
  `thm:D-M-dual-obj`).
- `instCompactSpaceMonNbhd`, `instT2SpaceMonNbhd`, `eta_naturality`: compactness and Hausdorff
  separation of `MonNbhd X` and naturality of `eta` (`lem-mon-dual`).
- `monBoxLifting_isScottCont`, `monDiamondLifting_isScottCont`, `monBoxLifting_isMonotone`,
  `monDiamondLifting_isMonotone`, `monSig_isScottCont`, `monSig_isMonotone`,
  `monSig_isCharacteristic`, `GML.models_monBox_iff`, `GML.models_monDiamond_iff`:
  Scott-continuity, monotonicity, characteristicness, and box/diamond semantics for `monSig`.

## Source correspondence

- `cgl-lmcs-revision1.tex` (`arXiv:1903.08837v7`, `L1361-1725`):
  - §4.2 (`L1361-1685`):
    - `def-monotone-functor` / `def-mon-khaus` (`L1366-1383`), `lem-Df-well` (`L1385-1414`):
      `MonNbhd`, `dbox`, `ddiamond`, `MonNbhd.map`, `continuous_monNbhd_map`, `monNbhdTopFunctor`
    - `thm:D-M-dual-obj` (`L1423-1428`), `zeta` (`L1433-1440`), `def:theta` (`L1449-1464`),
      `lem:DM-2` (`L1504-1533`): `zeta`, `theta`, `compl_mem_zeta_iff`, `open_mem_zeta_iff`,
      `monDualHomeo`
    - Endofunctor corollary (`L1596-1598`), `def-eta` (`L1615-1621`), `lem-mon-dual`
      (`L1625-1672`), `thm:mon-full-duality` (`L1676-1681`): `monNbhdFunctor`, `eta`,
      `eta_naturality`, `etaFrmNatIso`, `etaNatIso`, `monAlgDualEquiv`
  - §4.3 `subsec:mon-lan` (`L1687-1725`): `MonOp`, `monBoxLifting`, `monDiamondLifting`,
    `monSig`, `monSig_isScottCont`, `monSig_isMonotone`, `monSig_isCharacteristic`,
    `GML.models_monBox_iff`, `GML.models_monDiamond_iff`

## Formalization notes

None.

## References

- N. Bezhanishvili, J. de Groot, and Y. Venema, *Coalgebraic Geometric Logic: Basic Theory*,
  `arXiv:1903.08837v7`, LMCS 18(4:10), 2022, DOI: `10.46298/LMCS-18(4:10)2022`.
- B. F. Chellas, *Modal Logic: An Introduction*, Cambridge University Press, 1980.
- H. H. Hansen, *Monotonic modal logics*, Master's thesis, Institute for Logic, Language and
  Computation, University of Amsterdam, 2003.
-/

public section

namespace Papers.arxiv_1903_08837

open CategoryTheory Order TopologicalSpace Locale

universe u u_Φ v

private lemma directedOn_exists_upper_finset {α : Type*} [Preorder α] {A : Set α}
    (hAne : A.Nonempty) (hAdir : DirectedOn (· ≤ ·) A) (F : Finset α)
    (hFA : (F : Set α) ⊆ A) : ∃ b ∈ A, ∀ c ∈ F, c ≤ b := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨b, hb⟩ := hAne
    exact ⟨b, hb, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert a s _ ih =>
    have hsA : (s : Set α) ⊆ A := fun x hx ↦ hFA (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
    obtain ⟨b₀, hb₀A, hb₀⟩ := ih hsA
    have haA : a ∈ A := hFA (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
    obtain ⟨b, hbA, hab, hb₀b⟩ := hAdir a haA b₀ hb₀A
    refine ⟨b, hbA, fun c hc ↦ ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hcs
    · exact hab
    · exact (hb₀ c hcs).trans hb₀b

/-! ### Monotone neighbourhood space `D_kh X` and functor `CompHaus ⥤ TopCat` (§4.2) -/

section MonNbhdDef

/-- The monotone neighbourhood space `D_kh X`: collections `W` of subsets of `X` such that
`u ∈ W` iff `u` contains a closed subset `c` whose open supersets all belong to `W`. -/
structure MonNbhd (X : Type u) [TopologicalSpace X] : Type u where
  /-- Underlying family of subsets of `X`. -/
  carrier : Set (Set X)
  /-- Closed-regularity defining condition for membership in `W`. -/
  mem_iff : ∀ u : Set X, u ∈ carrier ↔
    ∃ c ⊆ u, IsClosed c ∧ ∀ b : Opens X, c ⊆ (b : Set X) → (b : Set X) ∈ carrier

instance instSetLikeMonNbhd (X : Type u) [TopologicalSpace X] : SetLike (MonNbhd X) (Set X) where
  coe W := W.carrier
  coe_injective := by intro ⟨_, _⟩ ⟨_, _⟩ h; congr

@[ext]
theorem MonNbhd.ext {X : Type u} [TopologicalSpace X] {W₁ W₂ : MonNbhd X}
    (h : ∀ u : Set X, u ∈ W₁ ↔ u ∈ W₂) : W₁ = W₂ :=
  SetLike.ext h

theorem mem_monNbhd_mk {X : Type u} [TopologicalSpace X] {carrier : Set (Set X)} {h}
    {u : Set X} : u ∈ (⟨carrier, h⟩ : MonNbhd X) ↔ u ∈ carrier := Iff.rfl

/-- Every element `W : MonNbhd X` is upward-closed under subset inclusion. -/
theorem MonNbhd.mem_of_subset {X : Type u} [TopologicalSpace X] {W : MonNbhd X} {u v : Set X}
    (hu : u ∈ W) (huv : u ⊆ v) : v ∈ W := by
  obtain ⟨c, hcu, hc, hopen⟩ := (W.mem_iff u).mp hu
  exact (W.mem_iff v).mpr ⟨c, hcu.trans huv, hc, hopen⟩

/-- A closed set belongs to `W : MonNbhd X` iff all of its open supersets belong to `W`. -/
theorem MonNbhd.isClosed_mem_iff_forall_opens {X : Type u} [TopologicalSpace X] {W : MonNbhd X}
    {c : Set X} (hc : IsClosed c) :
    c ∈ W ↔ ∀ b : Opens X, c ⊆ (b : Set X) → (b : Set X) ∈ W :=
  ⟨fun hcW _ hcb ↦ W.mem_of_subset hcW hcb,
   fun hopen ↦ (W.mem_iff c).mpr ⟨c, Set.Subset.rfl, hc, hopen⟩⟩

/-- Membership `u ∈ W` is equivalent to containing a closed subset `c ∈ W`. -/
theorem MonNbhd.mem_iff_exists_closed {X : Type u} [TopologicalSpace X] {W : MonNbhd X}
    {u : Set X} : u ∈ W ↔ ∃ c ⊆ u, IsClosed c ∧ c ∈ W := by
  refine ⟨fun hu ↦ ?_, fun ⟨c, hcu, _, hcW⟩ ↦ W.mem_of_subset hcW hcu⟩
  obtain ⟨c, hcu, hc, hopen⟩ := (W.mem_iff u).mp hu
  exact ⟨c, hcu, hc, (W.isClosed_mem_iff_forall_opens hc).mpr hopen⟩

/-- Elements of `MonNbhd X` are uniquely determined by the closed sets they contain. -/
theorem MonNbhd.ext_closed {X : Type u} [TopologicalSpace X] {W₁ W₂ : MonNbhd X}
    (h : ∀ c : Set X, IsClosed c → (c ∈ W₁ ↔ c ∈ W₂)) : W₁ = W₂ := by
  ext u
  rw [MonNbhd.mem_iff_exists_closed, MonNbhd.mem_iff_exists_closed]
  exact exists_congr fun c ↦ and_congr_right fun _ ↦
    and_congr_right fun hc ↦ h c hc

/-- Elements of `MonNbhd X` are uniquely determined by complements of open sets they contain. -/
theorem MonNbhd.ext_compl_opens {X : Type u} [TopologicalSpace X] {W₁ W₂ : MonNbhd X}
    (h : ∀ a : Opens X, (a : Set X)ᶜ ∈ W₁ ↔ (a : Set X)ᶜ ∈ W₂) : W₁ = W₂ := by
  refine MonNbhd.ext_closed fun c hc ↦ ?_
  have h1 := h ⟨cᶜ, hc.isOpen_compl⟩
  simpa using h1

/-- Forgetful embedding of `MonNbhd X` into upward-closed families `SetD X`. -/
def MonNbhd.toSetD {X : Type u} [TopologicalSpace X] (W : MonNbhd X) : SetD X where
  carrier := W.carrier
  isUpper _ _ hab ha := W.mem_of_subset ha hab

@[simp]
theorem MonNbhd.mem_toSetD {X : Type u} [TopologicalSpace X] (W : MonNbhd X) (s : Set X) :
    s ∈ W.toSetD ↔ s ∈ W := by
  rfl

/-- In a compact space, `W : MonNbhd X` contains a nonempty directed union of opens iff it
contains one of the opens. -/
theorem MonNbhd.sSup_directed_mem_iff {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (W : MonNbhd X) {A : Set (Opens X)} (hne : A.Nonempty) (hdir : DirectedOn (· ≤ ·) A) :
    ((sSup A : Opens X) : Set X) ∈ W ↔ ∃ a ∈ A, (a : Set X) ∈ W := by
  refine ⟨fun hW ↦ ?_, fun ⟨a, haA, haW⟩ ↦ W.mem_of_subset haW (SetLike.coe_subset_coe.mpr
    (le_sSup haA))⟩
  obtain ⟨k, hksub, hkclosed, hopen⟩ := (W.mem_iff _).mp hW
  rw [Opens.coe_sSup] at hksub
  obtain ⟨F, hFA, hFfin, hkF⟩ :=
    hkclosed.isCompact.elim_finite_subcover_image (fun b _ ↦ b.isOpen) hksub
  obtain ⟨a, haA, ha⟩ :=
    directedOn_exists_upper_finset hne hdir hFfin.toFinset (by simpa using hFA)
  refine ⟨a, haA, hopen a ?_⟩
  exact hkF.trans (Set.iUnion₂_subset fun b hbF ↦ ha b (hFfin.mem_toFinset.mpr hbF))

/-- In a compact space, `W : MonNbhd X` contains the complement of a nonempty directed union of
opens iff it contains the complement of every open in the family. -/
theorem MonNbhd.compl_sSup_directed_mem_iff {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (W : MonNbhd X) {A : Set (Opens X)} (hne : A.Nonempty) (hdir : DirectedOn (· ≤ ·) A) :
    ((sSup A : Opens X) : Set X)ᶜ ∈ W ↔ ∀ a ∈ A, (a : Set X)ᶜ ∈ W := by
  refine ⟨fun hW a haA ↦ W.mem_of_subset hW (Set.compl_subset_compl.mpr
    (SetLike.coe_subset_coe.mpr (le_sSup haA))), fun hall ↦ ?_⟩
  refine (W.isClosed_mem_iff_forall_opens (sSup A).isOpen.isClosed_compl).mpr fun o ho ↦ ?_
  have ho_cov : (o : Set X)ᶜ ⊆ ⋃ a ∈ A, (a : Set X) := by
    rw [← Opens.coe_sSup]
    exact Set.compl_subset_comm.mp ho
  obtain ⟨F, hFA, hFfin, hoF⟩ :=
    o.isOpen.isClosed_compl.isCompact.elim_finite_subcover_image (fun b _ ↦ b.isOpen) ho_cov
  obtain ⟨a, haA, ha⟩ :=
    directedOn_exists_upper_finset hne hdir hFfin.toFinset (by simpa using hFA)
  have ho_sub : (o : Set X)ᶜ ⊆ (a : Set X) :=
    hoF.trans (Set.iUnion₂_subset fun b hbF ↦ ha b (hFfin.mem_toFinset.mpr hbF))
  exact W.mem_of_subset (hall a haA) (Set.compl_subset_comm.mp ho_sub)

/-- Subbasic box open `⊡ a = {W | a ∈ W}` in `MonNbhd X`. -/
@[expose] def dbox {X : Type u} [TopologicalSpace X] (a : Opens X) : Set (MonNbhd X) :=
  {W | (a : Set X) ∈ W}

/-- Subbasic diamond open `◈ a = {W | X \ a ∉ W}` in `MonNbhd X`. -/
@[expose] def ddiamond {X : Type u} [TopologicalSpace X] (a : Opens X) : Set (MonNbhd X) :=
  {W | (a : Set X)ᶜ ∉ W}

/-- Subbase topology on `MonNbhd X` generated by `dbox a` and `ddiamond a` for `a : Opens X`. -/
instance instTopologicalSpaceMonNbhd (X : Type u) [TopologicalSpace X] :
    TopologicalSpace (MonNbhd X) :=
  TopologicalSpace.generateFrom (Set.range (dbox (X := X)) ∪ Set.range (ddiamond (X := X)))

theorem isOpen_dbox {X : Type u} [TopologicalSpace X] (a : Opens X) : IsOpen (dbox a) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨a, rfl⟩)

theorem isOpen_ddiamond {X : Type u} [TopologicalSpace X] (a : Opens X) : IsOpen (ddiamond a) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨a, rfl⟩)

/-- Subbasic box open `dbox a` bundled in `Opens (MonNbhd X)`. -/
@[expose] def dboxOpen {X : Type u} [TopologicalSpace X] (a : Opens X) : Opens (MonNbhd X) :=
  ⟨dbox a, isOpen_dbox a⟩

/-- Subbasic diamond open `ddiamond a` bundled in `Opens (MonNbhd X)`. -/
@[expose] def ddiamondOpen {X : Type u} [TopologicalSpace X] (a : Opens X) : Opens (MonNbhd X) :=
  ⟨ddiamond a, isOpen_ddiamond a⟩

@[simp]
theorem mem_dboxOpen {X : Type u} [TopologicalSpace X] (a : Opens X) (W : MonNbhd X) :
    W ∈ dboxOpen a ↔ (a : Set X) ∈ W := Iff.rfl

@[simp]
theorem mem_ddiamondOpen {X : Type u} [TopologicalSpace X] (a : Opens X) (W : MonNbhd X) :
    W ∈ ddiamondOpen a ↔ (a : Set X)ᶜ ∉ W := Iff.rfl

/-- Functorial action `D_kh f` on `MonNbhd X → MonNbhd Y` for continuous maps between compact
and Hausdorff spaces (`lem-Df-well`). -/
def MonNbhd.map {X Y : Type u} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (f : C(X, Y)) (W : MonNbhd X) : MonNbhd Y where
  carrier := {a : Set Y | f ⁻¹' a ∈ W}
  mem_iff a := by
    refine ⟨fun ha ↦ ?_, ?_⟩
    · obtain ⟨c, hcsub, hcclosed, hcopen⟩ := (W.mem_iff (f ⁻¹' a)).mp ha
      refine ⟨f '' c, Set.image_subset_iff.mpr hcsub, hcclosed.isCompact.image f.continuous
        |>.isClosed, fun b hcb ↦ ?_⟩
      exact hcopen (Opens.comap f b) (Set.image_subset_iff.mp hcb)
    · rintro ⟨c', hc'sub, hc'closed, hc'open⟩
      refine (W.mem_iff (f ⁻¹' a)).mpr ⟨f ⁻¹' c', Set.preimage_mono hc'sub,
        hc'closed.preimage f.continuous, fun u hu ↦ ?_⟩
      have hcl : IsClosed (f '' (u : Set X)ᶜ) :=
        (u.isOpen.isClosed_compl.isCompact.image f.continuous).isClosed
      let b : Opens Y := ⟨(f '' (u : Set X)ᶜ)ᶜ, hcl.isOpen_compl⟩
      have hcb : c' ⊆ (b : Set Y) := by
        rintro _ hy ⟨x, hxu, rfl⟩
        exact hxu (hu hy)
      have hbu : f ⁻¹' (b : Set Y) ⊆ (u : Set X) := by
        intro x hx
        by_contra hxu
        exact hx ⟨x, hxu, rfl⟩
      exact W.mem_of_subset (hc'open b hcb) hbu

@[simp]
theorem mem_monNbhd_map {X Y : Type u} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (f : C(X, Y)) (W : MonNbhd X) (a : Set Y) :
    a ∈ MonNbhd.map f W ↔ f ⁻¹' a ∈ W := Iff.rfl

theorem MonNbhd.preimage_dbox {X Y : Type u} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (f : C(X, Y)) (a : Opens Y) :
    MonNbhd.map f ⁻¹' dbox a = dbox (Opens.comap f a) := by
  ext W; rfl

theorem MonNbhd.preimage_ddiamond {X Y : Type u} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (f : C(X, Y)) (a : Opens Y) :
    MonNbhd.map f ⁻¹' ddiamond a = ddiamond (Opens.comap f a) := by
  ext W; rfl

/-- Continuity of `MonNbhd.map f` (`lem-Df-well`). -/
theorem continuous_monNbhd_map {X Y : Type u} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (f : C(X, Y)) : Continuous (MonNbhd.map f) := by
  rw [continuous_generateFrom_iff]
  rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
  · rw [MonNbhd.preimage_dbox]
    exact isOpen_dbox (Opens.comap f a)
  · rw [MonNbhd.preimage_ddiamond]
    exact isOpen_ddiamond (Opens.comap f a)

theorem MonNbhd.map_id {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    MonNbhd.map (ContinuousMap.id X) = id := by
  ext W a; rfl

theorem MonNbhd.map_comp {X Y Z : Type u} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z]
    (f : C(X, Y)) (g : C(Y, Z)) :
    MonNbhd.map (g.comp f) = MonNbhd.map g ∘ MonNbhd.map f := by
  ext W a; rfl

/-- The monotone neighbourhood functor `D_kh : CompHaus ⥤ TopCat` (`def-monotone-functor`). -/
@[expose] def monNbhdTopFunctor : CompHaus.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (MonNbhd X)
  map f := TopCat.ofHom ⟨MonNbhd.map f.hom.hom, continuous_monNbhd_map f.hom.hom⟩
  map_id _ := by ext W a; rfl
  map_comp _ _ := by ext W a; rfl

@[simp]
theorem monNbhdTopFunctor_obj (X : CompHaus.{u}) :
    monNbhdTopFunctor.obj X = TopCat.of (MonNbhd X) := rfl

theorem monNbhdTopFunctor_map_apply {X Y : CompHaus.{u}} (f : X ⟶ Y) (W : MonNbhd X) :
    monNbhdTopFunctor.map f W = MonNbhd.map f.hom.hom W := rfl

end MonNbhdDef

/-! ### Objectwise duality `pt(M(opn X)) ≃ₜ D_kh X` (`thm:D-M-dual-obj`) -/

section ObjectwiseDuality

private def zetaCarrier {X : Type u} [TopologicalSpace X]
    (p : PT (MonFrame (Opens X))) : Set (Set X) :=
  {u | ∃ a : Opens X, (a : Set X)ᶜ ⊆ u ∧ ¬ p (MonFrame.diamond a)}

/-- Map `ζ : pt(M(opn X)) → D_kh X` sending `p` to `↑{X \ a | p(◇a) = ⊥}`. -/
def zeta (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (p : PT (MonFrame (Opens X))) : MonNbhd X where
  carrier := zetaCarrier p
  mem_iff u := by
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, hpa⟩
      exact ⟨(a : Set X)ᶜ, ha, a.isOpen.isClosed_compl, fun b hb ↦ ⟨a, hb, hpa⟩⟩
    · rintro ⟨c, hcu, hc, hopen⟩
      let a₀ : Opens X := ⟨cᶜ, hc.isOpen_compl⟩
      refine ⟨a₀, by simp [a₀, hcu], fun hpa₀ ↦ ?_⟩
      have _ : Order.IsRegularFrame (Opens X) :=
        Opens.isRegularFrame_iff_regularSpace.mpr inferInstance
      have ha₀ : a₀ = sSup {a' : Opens X | Order.RatherBelow a' a₀} :=
        Order.IsRegularFrame.eq_sSup_ratherBelow a₀
      have hsup : p (MonFrame.diamond (sSup {a' : Opens X | Order.RatherBelow a' a₀})) :=
        ha₀ ▸ hpa₀
      rw [MonFrame.diamond_sSup_directed (Order.nonempty_ratherBelow a₀)
        (Order.directedOn_ratherBelow a₀)] at hsup
      simp only [map_iSup, iSup_Prop_eq, exists_prop] at hsup
      obtain ⟨a', ha'_rb, hpa'⟩ := hsup
      have hcb : c ⊆ ((a'ᶜ : Opens X) : Set X) := by
        intro x hxc
        have htop : (a'ᶜ ⊔ a₀ : Opens X) = ⊤ := ha'_rb
        have hx : x ∈ (a'ᶜ ⊔ a₀ : Opens X) := by rw [htop]; trivial
        exact hx.resolve_right fun hxa₀ ↦ hxa₀ hxc
      obtain ⟨d, hdsub, hpd⟩ := hopen a'ᶜ hcb
      have had : a' ≤ d := by
        intro x hxa'
        by_contra hxd
        have hxac : x ∈ (a'ᶜ : Opens X) := hdsub hxd
        have hbot : x ∈ (a' ⊓ a'ᶜ : Opens X) := ⟨hxa', hxac⟩
        rw [inf_compl_eq_bot] at hbot
        exact hbot
      exact hpd (OrderHomClass.mono p (MonFrame.diamond_mono had) hpa')

@[simp]
theorem mem_zeta_iff {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (p : PT (MonFrame (Opens X))) (u : Set X) :
    u ∈ zeta X p ↔ ∃ a : Opens X, (a : Set X)ᶜ ⊆ u ∧ ¬ p (MonFrame.diamond a) := by
  dsimp [zeta, zetaCarrier]
  rfl

/-- Map `θ : D_kh X → pt(M(opn X))` sending `W` to the generator assignment
`□a ↦ (a ∈ W)` and `◇a ↦ (X \ a ∉ W)` (`def:theta`). -/
noncomputable def theta (X : Type u) [TopologicalSpace X] [CompactSpace X]
    (W : MonNbhd X) : PT (MonFrame (Opens X)) :=
  MonFrame.lift (fun a : Opens X ↦ (a : Set X) ∈ W) (fun a : Opens X ↦ (a : Set X)ᶜ ∉ W)
    (fun a x ↦ by
      change (a ⊓ x : Opens X).1 ∈ W → (a : Set X) ∈ W
      intro h; exact W.mem_of_subset h Set.inter_subset_left)
    (fun a x hax ↦ by
      apply eq_false
      rintro ⟨ha, hnx⟩
      have hsub : (a : Set X) ⊆ (x : Set X)ᶜ := fun z hza hzx ↦ by
        have hz : z ∈ a ⊓ x := ⟨hza, hzx⟩
        rw [hax] at hz
        exact hz
      exact hnx (W.mem_of_subset ha hsub))
    (fun A hne hdir ↦ by
      apply propext
      simpa only [iSup_Prop_eq, exists_prop] using W.sSup_directed_mem_iff hne hdir)
    (fun a x ↦ by
      change (a : Set X)ᶜ ∉ W → ((a ⊔ x : Opens X) : Set X)ᶜ ∉ W
      intro ha hax
      exact ha (W.mem_of_subset hax (Set.compl_subset_compl.mpr Set.subset_union_left)))
    (fun a x hax ↦ by
      classical
      apply eq_true
      by_cases hx : (x : Set X)ᶜ ∈ W
      · refine Or.inl (W.mem_of_subset hx fun z hzx ↦ ?_)
        have hz : z ∈ a ⊔ x := by rw [hax]; trivial
        exact hz.resolve_right hzx
      · exact Or.inr hx)
    (fun A hne hdir ↦ by
      apply propext
      have hiff := W.compl_sSup_directed_mem_iff hne hdir
      simp only [iSup_Prop_eq, exists_prop]
      rw [← not_iff_not] at hiff
      simpa [not_forall] using hiff)

@[simp]
theorem theta_box {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (W : MonNbhd X) (a : Opens X) :
    theta X W (MonFrame.box a) ↔ (a : Set X) ∈ W := by
  dsimp [theta]
  rw [MonFrame.lift_box]

@[simp]
theorem theta_diamond {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (W : MonNbhd X) (a : Opens X) :
    theta X W (MonFrame.diamond a) ↔ (a : Set X)ᶜ ∉ W := by
  dsimp [theta]
  rw [MonFrame.lift_diamond]

/-- First equivalence of `lem:DM-2`: `X \ a ∈ W_p ↔ ¬ p(◇a)`. -/
theorem compl_mem_zeta_iff {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (p : PT (MonFrame (Opens X))) (a : Opens X) :
    (a : Set X)ᶜ ∈ zeta X p ↔ ¬ p (MonFrame.diamond a) := by
  rw [mem_zeta_iff]
  refine ⟨?_, fun hpa ↦ ⟨a, Set.Subset.rfl, hpa⟩⟩
  rintro ⟨b, hba, hpb⟩
  have hab : a ≤ b := Set.compl_subset_compl.mp hba
  exact fun hpa ↦ hpb (OrderHomClass.mono p (MonFrame.diamond_mono hab) hpa)

/-- Second equivalence of `lem:DM-2`: `a ∈ W_p ↔ p(□a)`. -/
theorem open_mem_zeta_iff {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (p : PT (MonFrame (Opens X))) (a : Opens X) :
    (a : Set X) ∈ zeta X p ↔ p (MonFrame.box a) := by
  rw [mem_zeta_iff]
  refine ⟨?_, fun hpa ↦ ?_⟩
  · rintro ⟨b, hba, hpb⟩
    have hab : a ⊔ b = ⊤ := Opens.ext (Set.eq_univ_iff_forall.mpr fun x ↦ by
      by_cases hxb : x ∈ b
      · exact Or.inr hxb
      · exact Or.inl (hba hxb))
    have htop : p (MonFrame.box a ⊔ MonFrame.diamond b) := by
      rw [MonFrame.box_sup_diamond_eq_top hab, map_top]; trivial
    rw [map_sup] at htop
    exact htop.resolve_right hpb
  · have _ : Order.IsRegularFrame (Opens X) :=
      Opens.isRegularFrame_iff_regularSpace.mpr inferInstance
    have ha : a = sSup {a' : Opens X | Order.RatherBelow a' a} :=
      Order.IsRegularFrame.eq_sSup_ratherBelow a
    have hsup : p (MonFrame.box (sSup {a' : Opens X | Order.RatherBelow a' a})) := ha ▸ hpa
    rw [MonFrame.box_sSup_directed (Order.nonempty_ratherBelow a)
      (Order.directedOn_ratherBelow a)] at hsup
    simp only [map_iSup, iSup_Prop_eq, exists_prop] at hsup
    obtain ⟨a', ha'_rb, hpa'⟩ := hsup
    refine ⟨a'ᶜ, ?_, fun hpc ↦ ?_⟩
    · intro x hxc
      have hx : x ∈ (a'ᶜ ⊔ a : Opens X) := by rw [show a'ᶜ ⊔ a = ⊤ from ha'_rb]; trivial
      exact hx.resolve_left hxc
    · have hbot : p (MonFrame.box a' ⊓ MonFrame.diamond a'ᶜ) := by
        rw [map_inf]; exact ⟨hpa', hpc⟩
      rw [MonFrame.box_inf_diamond_eq_bot inf_compl_eq_bot, map_bot] at hbot
      exact hbot

@[simp]
theorem theta_zeta {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (p : PT (MonFrame (Opens X))) : theta X (zeta X p) = p := by
  apply MonFrame.ext_hom
  · intro a; apply propext
    exact (theta_box (zeta X p) a).trans (open_mem_zeta_iff p a)
  · intro a; apply propext
    exact (theta_diamond (zeta X p) a).trans
      ((not_congr (compl_mem_zeta_iff p a)).trans not_not)

@[simp]
theorem zeta_theta {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (W : MonNbhd X) : zeta X (theta X W) = W := by
  refine MonNbhd.ext_compl_opens fun a ↦ ?_
  rw [compl_mem_zeta_iff, theta_diamond, not_not]

theorem continuous_zeta (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    Continuous (zeta X) := by
  rw [continuous_generateFrom_iff]
  rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
  · have heq : zeta X ⁻¹' dbox a = {p : PT (MonFrame (Opens X)) | p (MonFrame.box a)} := by
      ext p; exact open_mem_zeta_iff p a
    rw [heq]
    exact (Locale.PT.isOpen_iff _ _).mpr ⟨MonFrame.box a, rfl⟩
  · have heq : zeta X ⁻¹' ddiamond a = {p : PT (MonFrame (Opens X)) | p (MonFrame.diamond a)} := by
      ext p
      change (a : Set X)ᶜ ∉ zeta X p ↔ p (MonFrame.diamond a)
      rw [compl_mem_zeta_iff, not_not]
    rw [heq]
    exact (Locale.PT.isOpen_iff _ _).mpr ⟨MonFrame.diamond a, rfl⟩

theorem continuous_theta (X : Type u) [TopologicalSpace X] [CompactSpace X] :
    Continuous (theta X) := by
  rw [continuous_def]
  intro U hU
  obtain ⟨u, rfl⟩ := (Locale.PT.isOpen_iff _ U).mp hU
  clear hU
  induction u using MonFrame.closure_induction with
  | hbox a =>
    have heq : theta X ⁻¹' {p | p (MonFrame.box a)} = dbox a := by
      ext W; exact theta_box W a
    rw [heq]
    exact isOpen_dbox a
  | hdiamond a =>
    have heq : theta X ⁻¹' {p | p (MonFrame.diamond a)} = ddiamond a := by
      ext W; exact theta_diamond W a
    rw [heq]
    exact isOpen_ddiamond a
  | htop =>
    have heq : theta X ⁻¹' {p : PT (MonFrame (Opens X)) | p ⊤} = Set.univ := by
      ext W; simp [map_top]
    rw [heq]
    exact isOpen_univ
  | hinf x y ihx ihy =>
    have heq : theta X ⁻¹' {p : PT (MonFrame (Opens X)) | p (x ⊓ y)} =
        (theta X ⁻¹' {p | p x}) ∩ (theta X ⁻¹' {p | p y}) := by
      ext W; simp [map_inf]
    rw [heq]
    exact ihx.inter ihy
  | hsSup S hS =>
    have heq : theta X ⁻¹' {p : PT (MonFrame (Opens X)) | p (sSup S)} =
        ⋃ v ∈ S, theta X ⁻¹' {p | p v} := by
      ext W
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, map_sSup, sSup_Prop_eq,
        Set.mem_image, exists_exists_and_eq_and, Set.mem_iUnion, exists_prop]
    rw [heq]
    exact isOpen_biUnion hS

/-- Objectwise homeomorphism `pt(M(opn X)) ≃ₜ D_kh X` (`thm:D-M-dual-obj`). -/
@[expose] noncomputable def monDualHomeo (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : PT (MonFrame (Opens X)) ≃ₜ MonNbhd X where
  toFun := zeta X
  invFun := theta X
  left_inv := theta_zeta
  right_inv := zeta_theta
  continuous_toFun := continuous_zeta X
  continuous_invFun := continuous_theta X

@[simp]
theorem monDualHomeo_apply {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (p : PT (MonFrame (Opens X))) : monDualHomeo X p = zeta X p := rfl

@[simp]
theorem monDualHomeo_symm_apply {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (W : MonNbhd X) : (monDualHomeo X).symm W = theta X W := rfl

end ObjectwiseDuality

/-! ### Endofunctor `D_kh` on `CompHaus`, `η`, and `Alg(M_kr) ≌ Coalg(D_kh)ᵒᵖ` (§4.2) -/

section CompHausDuality

instance instCompactSpaceMonNbhd {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    CompactSpace (MonNbhd X) :=
  let _ : Order.IsCompactFrame (Opens X) := Opens.isCompactFrame_iff_compactSpace.mpr inferInstance
  let _ : Order.IsRegularFrame (Opens X) := Opens.isRegularFrame_iff_regularSpace.mpr inferInstance
  let _ : CompactSpace (PT (MonFrame (Opens X))) :=
    Locale.PT.compactSpace_of_isCompactFrame_of_isRegularFrame
  (monDualHomeo X).compactSpace

instance instT2SpaceMonNbhd {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    T2Space (MonNbhd X) :=
  let _ : Order.IsRegularFrame (Opens X) := Opens.isRegularFrame_iff_regularSpace.mpr inferInstance
  let _ : T2Space (PT (MonFrame (Opens X))) := Locale.PT.t2Space_of_isRegularFrame
  (monDualHomeo X).t2Space

/-- Endofunctor `D_kh : CompHaus ⥤ CompHaus` sending `X` to `MonNbhd X`. -/
@[expose] def monNbhdFunctor : CompHaus.{u} ⥤ CompHaus.{u} where
  obj X := CompHaus.of (MonNbhd X)
  map f := CompHausLike.ofHom _ ⟨MonNbhd.map f.hom.hom, continuous_monNbhd_map f.hom.hom⟩
  map_id _ := by ext W a; rfl
  map_comp _ _ := by ext W a; rfl

@[simp]
theorem monNbhdFunctor_obj_coe (X : CompHaus.{u}) :
    (monNbhdFunctor.obj X : Type u) = MonNbhd X := rfl

theorem monNbhdFunctor_map_apply {X Y : CompHaus.{u}} (f : X ⟶ Y) (W : MonNbhd X) :
    monNbhdFunctor.map f W = MonNbhd.map f.hom.hom W := rfl

private def homeoOpensOrderIso {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) : Opens α ≃o Opens β where
  toFun u := Opens.comap ⟨e.symm, e.symm.continuous⟩ u
  invFun v := Opens.comap ⟨e, e.continuous⟩ v
  left_inv u := by ext x; simp
  right_inv v := by ext y; simp
  map_rel_iff' {u₁ u₂} := by
    refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ h hy⟩
    have := h (show e x ∈ Opens.comap ⟨e.symm, e.symm.continuous⟩ u₁ by simpa using hx)
    simpa using this

/-- Natural frame isomorphism `η_X : M(opn X) ≅ opn(D_kh X)` (`def-eta`). -/
noncomputable def eta (X : CompHaus.{u}) :
    Frm.of (MonFrame (Opens X)) ≅ Frm.of (Opens (MonNbhd X)) :=
  let _ : Order.IsCompactFrame (Opens X) := Opens.isCompactFrame_iff_compactSpace.mpr inferInstance
  let _ : Order.IsRegularFrame (Opens X) := Opens.isRegularFrame_iff_regularSpace.mpr inferInstance
  let _ : Order.IsSpatial (MonFrame (Opens X)) :=
    Order.IsCompactFrame.isSpatial_of_isRegularFrame
  Frm.Iso.mk ((Locale.spatialOpenOrderIso (MonFrame (Opens X))).trans
    (homeoOpensOrderIso (monDualHomeo X)))

@[simp]
theorem eta_hom_box (X : CompHaus.{u}) (a : Opens X) :
    (eta X).hom (MonFrame.box a) = dboxOpen a := by
  ext W
  dsimp [eta, homeoOpensOrderIso]
  change ((monDualHomeo X).symm W) (MonFrame.box a) ↔ (a : Set X) ∈ W
  rw [monDualHomeo_symm_apply, theta_box]

@[simp]
theorem eta_hom_diamond (X : CompHaus.{u}) (a : Opens X) :
    (eta X).hom (MonFrame.diamond a) = ddiamondOpen a := by
  ext W
  dsimp [eta, homeoOpensOrderIso]
  change ((monDualHomeo X).symm W) (MonFrame.diamond a) ↔ (a : Set X)ᶜ ∉ W
  rw [monDualHomeo_symm_apply, theta_diamond]

@[simp]
theorem eta_inv_dboxOpen (X : CompHaus.{u}) (a : Opens X) :
    (eta X).inv (dboxOpen a) = MonFrame.box a := by
  rw [← eta_hom_box X a]
  exact Frm.inv_hom_apply (eta X) (MonFrame.box a)

@[simp]
theorem eta_inv_ddiamondOpen (X : CompHaus.{u}) (a : Opens X) :
    (eta X).inv (ddiamondOpen a) = MonFrame.diamond a := by
  rw [← eta_hom_diamond X a]
  exact Frm.inv_hom_apply (eta X) (MonFrame.diamond a)

/-- Naturality of `η` with respect to morphisms in `CompHaus` (`lem-mon-dual`). -/
theorem eta_naturality {X Y : CompHaus.{u}} (f : X ⟶ Y) :
    monFrameFunctor.map (Frm.ofHom (Opens.comap f.hom.hom)) ≫ (eta X).hom =
      (eta Y).hom ≫ Frm.ofHom (Opens.comap (monNbhdFunctor.map f).hom.hom) := by
  apply Frm.hom_ext
  apply MonFrame.ext_hom
  · intro a
    change (eta X).hom (monFrameMap (Opens.comap f.hom.hom) (MonFrame.box a)) =
      Opens.comap (monNbhdFunctor.map f).hom.hom ((eta Y).hom (MonFrame.box a))
    rw [monFrameMap_box, eta_hom_box, eta_hom_box]
    ext W; rfl
  · intro a
    change (eta X).hom (monFrameMap (Opens.comap f.hom.hom) (MonFrame.diamond a)) =
      Opens.comap (monNbhdFunctor.map f).hom.hom ((eta Y).hom (MonFrame.diamond a))
    rw [monFrameMap_diamond, eta_hom_diamond, eta_hom_diamond]
    ext W; rfl

/-- Natural isomorphism `(compHausOpToFrm ⋙ monFrameFunctor) ≅ monNbhdFunctor.op ⋙ compHausOpToFrm`
in `Frm` (`lem-mon-dual`). -/
noncomputable def etaFrmNatIso :
    (compHausToTop.op ⋙ topCatOpToFrm.{u}) ⋙ monFrameFunctor.{u} ≅
      monNbhdFunctor.{u}.op ⋙ (compHausToTop.op ⋙ topCatOpToFrm.{u}) :=
  NatIso.ofComponents (fun X ↦ eta X.unop) fun f ↦ eta_naturality f.unop

/-- Natural isomorphism
`monNbhdFunctor ⋙ compHausToKRFrmOp ≅ compHausToKRFrmOp ⋙ monKRFrmFunctor.op` in `KRFrmCatᵒᵖ`
(`lem-mon-dual`). -/
noncomputable def etaNatIso :
    monNbhdFunctor.{u} ⋙ Locale.compHausToKRFrmOp.{u} ≅
      Locale.compHausToKRFrmOp.{u} ⋙ monKRFrmFunctor.{u}.op :=
  NatIso.ofComponents
    (fun X ↦ (ObjectProperty.isoMk Locale.KRFrmProp (eta X)).op)
    (fun {X Y} f ↦ Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (by
      exact (eta_naturality f).symm)))

@[simp]
theorem etaFrmNatIso_hom_app (X : CompHaus.{u}ᵒᵖ) :
    etaFrmNatIso.{u}.hom.app X = (eta X.unop).hom := by
  rfl

@[simp]
theorem etaFrmNatIso_inv_app (X : CompHaus.{u}ᵒᵖ) :
    etaFrmNatIso.{u}.inv.app X = (eta X.unop).inv := by
  rfl

@[simp]
theorem etaNatIso_hom_app_unop_hom (X : CompHaus.{u}) :
    (etaNatIso.{u}.hom.app X).unop.hom = (eta X).hom := by
  rfl

@[simp]
theorem etaNatIso_inv_app_unop_hom (X : CompHaus.{u}) :
    (etaNatIso.{u}.inv.app X).unop.hom = (eta X).inv := by
  rfl

private def algebraEquivCoalgebraOp {C : Type*} [Category C] (F : C ⥤ C) :
    Endofunctor.Algebra F ≌ (Endofunctor.Coalgebra F.op)ᵒᵖ where
  functor :=
    { obj := fun A ↦ Opposite.op ⟨Opposite.op A.a, A.str.op⟩
      map := fun {A B} f ↦ Quiver.Hom.op
        { f := f.f.op
          h := by
            change B.str.op ≫ F.op.map f.f.op = f.f.op ≫ A.str.op
            exact congrArg Quiver.Hom.op f.h } }
  inverse :=
    { obj := fun V ↦ ⟨V.unop.V.unop, V.unop.str.unop⟩
      map := fun {V W} g ↦
        { f := g.unop.f.unop
          h := by
            change F.map g.unop.f.unop ≫ W.unop.str.unop = V.unop.str.unop ≫ g.unop.f.unop
            exact congrArg Quiver.Hom.unop g.unop.h } }
  unitIso := NatIso.ofComponents (fun A ↦ Endofunctor.Algebra.isoMk (Iso.refl A.a))
    fun _ ↦ by apply Endofunctor.Algebra.ext; simp
  counitIso := NatIso.ofComponents
    (fun V ↦ (Endofunctor.Coalgebra.isoMk (Iso.refl V.unop.V)).op)
    fun _ ↦ Quiver.Hom.unop_inj (by apply Endofunctor.Coalgebra.ext; simp)

private def coalgMapFunctor {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    (T_C : C ⥤ C) (T_D : D ⥤ D) (α : T_C ⋙ F ⟶ F ⋙ T_D) :
    Endofunctor.Coalgebra T_C ⥤ Endofunctor.Coalgebra T_D where
  obj V := ⟨F.obj V.V, F.map V.str ≫ α.app V.V⟩
  map {V₁ V₂} f :=
    { f := F.map f.f
      h := by
        dsimp
        have hnat : α.app V₁.V ≫ T_D.map (F.map f.f) = F.map (T_C.map f.f) ≫ α.app V₂.V :=
          (α.naturality f.f).symm
        rw [Category.assoc, hnat, ← Category.assoc, ← F.map_comp, f.h, F.map_comp,
          Category.assoc] }

private def coalgebraEquivOfEquiv {C D : Type*} [Category C] [Category D]
    (E : C ≌ D) (T_C : C ⥤ C) (T_D : D ⥤ D) (α : T_C ⋙ E.functor ≅ E.functor ⋙ T_D) :
    Endofunctor.Coalgebra T_C ≌ Endofunctor.Coalgebra T_D :=
  let β : T_D ⋙ E.inverse ⟶ E.inverse ⋙ T_C :=
    { app := fun Y ↦ E.inverse.map (T_D.map (E.counitIso.inv.app Y)) ≫
        E.inverse.map (α.inv.app (E.inverse.obj Y)) ≫ E.unitIso.inv.app (T_C.obj (E.inverse.obj Y))
      naturality := fun {Y₁ Y₂} g ↦ by
        dsimp
        have h1 : T_D.map g ≫ T_D.map (E.counitIso.inv.app Y₂) =
            T_D.map (E.counitIso.inv.app Y₁) ≫ T_D.map (E.functor.map (E.inverse.map g)) := by
          rw [← T_D.map_comp, ← T_D.map_comp]
          exact congrArg T_D.map (E.counitIso.inv.naturality g)
        have h2 : T_D.map (E.functor.map (E.inverse.map g)) ≫ α.inv.app (E.inverse.obj Y₂) =
            α.inv.app (E.inverse.obj Y₁) ≫ E.functor.map (T_C.map (E.inverse.map g)) := by
          simpa using α.inv.naturality (E.inverse.map g)
        have h3 : E.unitIso.inv.app (T_C.obj (E.inverse.obj Y₁)) ≫ T_C.map (E.inverse.map g) =
            E.inverse.map (E.functor.map (T_C.map (E.inverse.map g))) ≫
              E.unitIso.inv.app (T_C.obj (E.inverse.obj Y₂)) := by
          simp
        rw [← E.inverse.map_comp_assoc, h1, E.inverse.map_comp_assoc,
          ← E.inverse.map_comp_assoc (T_D.map (E.functor.map (E.inverse.map g))), h2,
          E.inverse.map_comp_assoc, Category.assoc, Category.assoc, h3,
          ← Category.assoc, ← Category.assoc] }
  { functor := coalgMapFunctor E.functor T_C T_D α.hom
    inverse := coalgMapFunctor E.inverse T_D T_C β
    unitIso := NatIso.ofComponents (fun V ↦ Endofunctor.Coalgebra.isoMk (E.unitIso.app V.V) (by
      dsimp [coalgMapFunctor, β]
      have htri : E.counitIso.inv.app (E.functor.obj V.V) =
          E.functor.map (E.unitIso.hom.app V.V) := by
        have h := congrArg (· ≫ E.counitIso.inv.app (E.functor.obj V.V))
          (E.functor_unitIso_comp V.V)
        rw [Category.assoc, Iso.hom_inv_id_app] at h
        simpa using h.symm
      have hnat : α.hom.app V.V ≫ T_D.map (E.functor.map (E.unitIso.hom.app V.V)) =
          E.functor.map (T_C.map (E.unitIso.hom.app V.V)) ≫
            α.hom.app (E.inverse.obj (E.functor.obj V.V)) := by
        simpa using (α.hom.naturality (E.unitIso.hom.app V.V)).symm
      have hcomm : α.hom.app V.V ≫ T_D.map (E.counitIso.inv.app (E.functor.obj V.V)) ≫
          α.inv.app (E.inverse.obj (E.functor.obj V.V)) =
          E.functor.map (T_C.map (E.unitIso.hom.app V.V)) := by
        rw [htri, ← Category.assoc, hnat, Category.assoc, Iso.hom_inv_id_app]
        simp
      have hmid : E.inverse.map (E.functor.map V.str ≫ α.hom.app V.V) ≫
          E.inverse.map (T_D.map (E.counitIso.inv.app (E.functor.obj V.V))) ≫
          E.inverse.map (α.inv.app (E.inverse.obj (E.functor.obj V.V))) =
          E.inverse.map (E.functor.map (V.str ≫ T_C.map (E.unitIso.hom.app V.V))) := by
        rw [← E.inverse.map_comp, ← E.inverse.map_comp]
        simp only [Category.assoc]
        rw [hcomm, E.functor.map_comp]
      have hnatU : E.unitIso.hom.app V.V ≫
          E.inverse.map (E.functor.map (V.str ≫ T_C.map (E.unitIso.hom.app V.V))) =
          (V.str ≫ T_C.map (E.unitIso.hom.app V.V)) ≫
            E.unitIso.hom.app (T_C.obj (E.inverse.obj (E.functor.obj V.V))) := by
        simp
      symm
      rw [← Category.assoc (E.inverse.map (T_D.map _)),
        ← Category.assoc (E.inverse.map (E.functor.map V.str ≫ α.hom.app V.V)),
        hmid, ← Category.assoc, hnatU, Category.assoc, Iso.hom_inv_id_app]
      simp))
      fun f ↦ by
        apply Endofunctor.Coalgebra.ext
        change f.f ≫ E.unitIso.hom.app _ =
          E.unitIso.hom.app _ ≫ E.inverse.map (E.functor.map f.f)
        simp
    counitIso := NatIso.ofComponents (fun W ↦ Endofunctor.Coalgebra.isoMk (E.counitIso.app W.V) (by
      dsimp [coalgMapFunctor, β]
      have hfu : E.functor.map (E.unitIso.inv.app (T_C.obj (E.inverse.obj W.V))) =
          E.counitIso.hom.app (E.functor.obj (T_C.obj (E.inverse.obj W.V))) := by
        have h := congrArg
          (E.functor.map (E.unitIso.inv.app (T_C.obj (E.inverse.obj W.V))) ≫ ·)
          (E.functor_unitIso_comp (T_C.obj (E.inverse.obj W.V)))
        rw [← Category.assoc, ← E.functor.map_comp, Iso.inv_hom_id_app] at h
        simpa using h.symm
      have h1 : ∀ {Z : D} (k : T_D.obj W.V ⟶ Z),
          E.functor.map (E.inverse.map W.str) ≫ E.counitIso.hom.app (T_D.obj W.V) ≫ k =
          E.counitIso.hom.app W.V ≫ W.str ≫ k := by
        intro Z k
        have hnat : E.functor.map (E.inverse.map W.str) ≫ E.counitIso.hom.app (T_D.obj W.V) =
            E.counitIso.hom.app W.V ≫ W.str := by simp
        rw [← Category.assoc, hnat, Category.assoc]
      have h2 : ∀ {Z : D} (k : T_D.obj (E.functor.obj (E.inverse.obj W.V)) ⟶ Z),
          E.functor.map (E.inverse.map (T_D.map (E.counitIso.inv.app W.V))) ≫
            E.counitIso.hom.app (T_D.obj (E.functor.obj (E.inverse.obj W.V))) ≫ k =
          E.counitIso.hom.app (T_D.obj W.V) ≫ T_D.map (E.counitIso.inv.app W.V) ≫ k := by
        intro Z k
        have hnat : E.functor.map (E.inverse.map (T_D.map (E.counitIso.inv.app W.V))) ≫
            E.counitIso.hom.app (T_D.obj (E.functor.obj (E.inverse.obj W.V))) =
            E.counitIso.hom.app (T_D.obj W.V) ≫ T_D.map (E.counitIso.inv.app W.V) := by simp
        rw [← Category.assoc, hnat, Category.assoc]
      have h3 : ∀ {Z : D} (k : E.functor.obj (T_C.obj (E.inverse.obj W.V)) ⟶ Z),
          E.functor.map (E.inverse.map (α.inv.app (E.inverse.obj W.V))) ≫
            E.counitIso.hom.app (E.functor.obj (T_C.obj (E.inverse.obj W.V))) ≫ k =
          E.counitIso.hom.app (T_D.obj (E.functor.obj (E.inverse.obj W.V))) ≫
            α.inv.app (E.inverse.obj W.V) ≫ k := by
        intro Z k
        have hnat : E.functor.map (E.inverse.map (α.inv.app (E.inverse.obj W.V))) ≫
            E.counitIso.hom.app (E.functor.obj (T_C.obj (E.inverse.obj W.V))) =
            E.counitIso.hom.app (T_D.obj (E.functor.obj (E.inverse.obj W.V))) ≫
              α.inv.app (E.inverse.obj W.V) := by simp
        rw [← Category.assoc, hnat, Category.assoc]
      simp only [E.functor.map_comp, Category.assoc]
      rw [hfu, h3, ← Category.assoc (α.inv.app _), Iso.inv_hom_id_app, Category.id_comp, h2, h1,
        ← T_D.map_comp, Iso.inv_hom_id_app]
      simp))
      fun f ↦ by
        apply Endofunctor.Coalgebra.ext
        change E.functor.map (E.inverse.map f.f) ≫ E.counitIso.hom.app _ =
          E.counitIso.hom.app _ ≫ f.f
        simp
    functor_unitIso_comp := fun X ↦ by
      apply Endofunctor.Coalgebra.ext
      change E.functor.map (E.unitIso.hom.app X.V) ≫
          E.counitIso.hom.app (E.functor.obj X.V) = 𝟙 (E.functor.obj X.V)
      exact E.functor_unitIso_comp X.V }

/-- Full dual equivalence `Alg(M_kr) ≌ Coalg(D_kh)ᵒᵖ` (`thm:mon-full-duality`). -/
noncomputable def monAlgDualEquiv :
    Endofunctor.Algebra monKRFrmFunctor.{u} ≌ (Endofunctor.Coalgebra monNbhdFunctor.{u})ᵒᵖ :=
  (algebraEquivCoalgebraOp monKRFrmFunctor).trans
    (coalgebraEquivOfEquiv Locale.compHausEquivKRFrmOp monNbhdFunctor
      monKRFrmFunctor.op etaNatIso).symm.op

end CompHausDuality

/-! ### Monotone geometric modal logic signature (§4.3 `subsec:mon-lan`) -/

section MonotoneModalLogic

/-- Modal operator indices `□` and `◇` for the monotone neighbourhood signature on `CompHaus`. -/
inductive MonOp : Type
  | box
  | diamond
  deriving DecidableEq

/-- Unary box open predicate lifting `λ^□` for `monNbhdFunctor`: `λ^□_X(a) = ⊡a`. -/
@[expose] def monBoxLifting : OpenPredLifting compHausToTop.{u} monNbhdFunctor.{u} 1 where
  app _ a := dboxOpen (a 0)
  naturality _ _ := by ext W; rfl

/-- Unary diamond open predicate lifting `λ^◇` for `monNbhdFunctor`: `λ^◇_X(a) = ◈a`. -/
@[expose] def monDiamondLifting : OpenPredLifting compHausToTop.{u} monNbhdFunctor.{u} 1 where
  app _ a := ddiamondOpen (a 0)
  naturality _ _ := by ext W; rfl

@[simp]
theorem monBoxLifting_app (X : CompHaus.{u}) (a : Fin 1 → Opens (compHausToTop.obj X)) :
    monBoxLifting.{u}.app X a = dboxOpen (a 0) := rfl

@[simp]
theorem monDiamondLifting_app (X : CompHaus.{u}) (a : Fin 1 → Opens (compHausToTop.obj X)) :
    monDiamondLifting.{u}.app X a = ddiamondOpen (a 0) := rfl

/-- `monBoxLifting` is Scott-continuous over nonempty directed families of opens. -/
theorem monBoxLifting_isScottCont : monBoxLifting.{u}.IsScottCont := by
  intro i X a A hAne hAdir
  rcases Fin.eq_zero i with rfl
  let a' : Fin 1 → Opens X := a
  let A' : Set (Opens X) := A
  refine le_antisymm ?_ (iSup₂_le fun b hb W hW ↦ ?_)
  · intro W hW
    let W' : MonNbhd X := W
    change ((Function.update a' 0 (sSup A') 0 : Opens X) : Set X) ∈ W' at hW
    rw [Function.update_self] at hW
    obtain ⟨b, hbA, hbW⟩ := (W'.sSup_directed_mem_iff hAne hAdir).mp hW
    rw [Opens.mem_iSup]
    refine ⟨b, ?_⟩
    rw [Opens.mem_iSup]
    refine ⟨hbA, ?_⟩
    change ((Function.update a' 0 b 0 : Opens X) : Set X) ∈ W'
    rw [Function.update_self]
    exact hbW
  · let W' : MonNbhd X := W
    let b' : Opens X := b
    change ((Function.update a' 0 b' 0 : Opens X) : Set X) ∈ W' at hW
    change ((Function.update a' 0 (sSup A') 0 : Opens X) : Set X) ∈ W'
    rw [Function.update_self] at hW ⊢
    exact W'.mem_of_subset hW (SetLike.coe_subset_coe.mpr (le_sSup (α := Opens X) hb))

/-- `monDiamondLifting` is Scott-continuous over nonempty directed families of opens. -/
theorem monDiamondLifting_isScottCont : monDiamondLifting.{u}.IsScottCont := by
  intro i X a A hAne hAdir
  rcases Fin.eq_zero i with rfl
  let a' : Fin 1 → Opens X := a
  let A' : Set (Opens X) := A
  refine le_antisymm ?_ (iSup₂_le fun b hb W hW ↦ ?_)
  · intro W hW
    let W' : MonNbhd X := W
    change ((Function.update a' 0 (sSup A') 0 : Opens X) : Set X)ᶜ ∉ W' at hW
    rw [Function.update_self] at hW
    have hnot : ¬ ∀ b ∈ A', (b : Set X)ᶜ ∈ W' := by
      intro hall
      exact hW ((W'.compl_sSup_directed_mem_iff hAne hAdir).mpr hall)
    push Not at hnot
    obtain ⟨b, hbA, hbW⟩ := hnot
    rw [Opens.mem_iSup]
    refine ⟨b, ?_⟩
    rw [Opens.mem_iSup]
    refine ⟨hbA, ?_⟩
    change ((Function.update a' 0 b 0 : Opens X) : Set X)ᶜ ∉ W'
    rw [Function.update_self]
    exact hbW
  · let W' : MonNbhd X := W
    let b' : Opens X := b
    change ((Function.update a' 0 b' 0 : Opens X) : Set X)ᶜ ∉ W' at hW
    change ((Function.update a' 0 (sSup A') 0 : Opens X) : Set X)ᶜ ∉ W'
    rw [Function.update_self] at hW ⊢
    exact fun hmem ↦ hW (W'.mem_of_subset hmem (Set.compl_subset_compl.mpr
      (SetLike.coe_subset_coe.mpr (le_sSup (α := Opens X) hb))))

/-- `monBoxLifting` is monotone. -/
theorem monBoxLifting_isMonotone : monBoxLifting.{u}.IsMonotone :=
  monBoxLifting.isMonotone_of_isScottCont monBoxLifting_isScottCont

/-- `monDiamondLifting` is monotone. -/
theorem monDiamondLifting_isMonotone : monDiamondLifting.{u}.IsMonotone :=
  monDiamondLifting.isMonotone_of_isScottCont monDiamondLifting_isScottCont

/-- The geometric modal signature `(□, ◇)` for `monNbhdFunctor : CompHaus ⥤ CompHaus`. -/
@[expose] def monSig : GeometricModalSig compHausToTop.{u} monNbhdFunctor.{u} where
  Op := MonOp
  arity _ := 1
  lifting
    | .box => monBoxLifting.{u}
    | .diamond => monDiamondLifting.{u}

@[simp]
theorem monSig_lifting_box : monSig.{u}.lifting .box = monBoxLifting.{u} := rfl

@[simp]
theorem monSig_lifting_diamond : monSig.{u}.lifting .diamond = monDiamondLifting.{u} := rfl

/-- `monSig` is Scott-continuous. -/
theorem monSig_isScottCont : monSig.{u}.IsScottCont
  | .box => monBoxLifting_isScottCont
  | .diamond => monDiamondLifting_isScottCont

/-- `monSig` is monotone. -/
theorem monSig_isMonotone : monSig.{u}.IsMonotone :=
  monSig.isMonotone_of_isScottCont monSig_isScottCont

/-- `monSig` is characteristic: `{⊡a, ◈a | a ∈ Ω X}` generates the topology on `D_kh X`. -/
theorem monSig_isCharacteristic : monSig.{u}.IsCharacteristic := by
  intro X
  change instTopologicalSpaceMonNbhd X = _
  rw [instTopologicalSpaceMonNbhd]
  congr 1
  ext s
  simp only [Set.mem_union, Set.mem_range]
  constructor
  · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨.box, fun _ ↦ a, rfl⟩
    · exact ⟨.diamond, fun _ ↦ a, rfl⟩
  · rintro ⟨op, a, rfl⟩
    let a' : Fin 1 → Opens (compHausToTop.obj X) := a
    cases op with
    | box => exact Or.inl ⟨a' 0, rfl⟩
    | diamond => exact Or.inr ⟨a' 0, rfl⟩

/-- Box semantics on a geometric `monNbhdFunctor`-model: `x ⊩ □φ` iff `⟦φ⟧ ∈ γ(x)`. -/
theorem GML.models_monBox_iff {Φ : Type u_Φ}
    (X : GeometricModel compHausToTop.{u} monNbhdFunctor.{u} Φ)
    (x : compHausToTop.obj X.coalg.V)
    (φ : GML.{u_Φ, 0, v} Φ monSig.{u}.Op monSig.{u}.arity) :
    (GML.mod .box (fun _ ↦ φ)).models monSig.{u} X x ↔
      (φ.eval monSig.{u} X : Set (compHausToTop.obj X.coalg.V)) ∈
        (show MonNbhd X.coalg.V from X.coalg.str x) := by
  rw [GML.models_iff]; rfl

/-- Diamond semantics on a geometric `monNbhdFunctor`-model:
`x ⊩ ◇φ` iff `(X \ ⟦φ⟧) ∉ γ(x)`. -/
theorem GML.models_monDiamond_iff {Φ : Type u_Φ}
    (X : GeometricModel compHausToTop.{u} monNbhdFunctor.{u} Φ)
    (x : compHausToTop.obj X.coalg.V)
    (φ : GML.{u_Φ, 0, v} Φ monSig.{u}.Op monSig.{u}.arity) :
    (GML.mod .diamond (fun _ ↦ φ)).models monSig.{u} X x ↔
      ((φ.eval monSig.{u} X : Set (compHausToTop.obj X.coalg.V)))ᶜ ∉
        (show MonNbhd X.coalg.V from X.coalg.str x) := by
  rw [GML.models_iff]; rfl

end MonotoneModalLogic

end Papers.arxiv_1903_08837

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejamol P. R., P. G. Romeo, "Ideal
   categories of rings and ring of cones", arXiv:1908.05074 (v1),
   https://arxiv.org/abs/1908.05074v1.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Semisimple.Homological
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Papers.arxiv_1908_05074.ConeRing
public import Papers.arxiv_1908_05074.IdealCategories
public import Papers.arxiv_1908_05074.ProperCategories
public import Papers.arxiv_1908_05074.RingOfCones

import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Projection

/-!
# Counterexamples and Sharpness Witnesses for Cones and Ideal Categories

This module formalizes concrete counterexamples and sharpness witnesses complementing the cone-ring
and ideal-category theorems of Sreejamol P. R. and P. G. Romeo, *Ideal categories of rings and the
ring of cones* (`arXiv:1908.05074v1`), under standard Lean axioms.

Specifically, we construct and verify:
- **Definition 5(2) non-uniqueness (`main.tex:171-172`)**: in the `RR`-proper category
  `PrincipalLeftIdealCat (Matrix (Fin 2) (Fin 2) (ZMod 2))`, a nonempty bounded-above subset can
  have multiple maximal elements (`not_unique_maximal_of_bddAbove_matrix_fin_two_zmod_two`);
- **Lemma 3 non-epimorphic components (`main.tex:249-251`)**: in the `RR`-proper category
  `PrincipalLeftIdealCat (ZMod 2)`, the reduced proper cone of `rhoCone 1` fails to have
  epimorphic component at `⊥` (`not_epi_rhoCone_one_reduce_bot_zmod_two`,
  `not_forall_epi_reduce_component_zmod_two`);
- **Theorem 3 non-unitality (`main.tex:345-347, 63`)**: `FDSubspaceCat`, the category of
  finite-dimensional rational subspaces of `ℕ →₀ ℚ` with linear maps, is a concrete nontrivial
  `RR`-proper category whose subobject poset is not bounded above
  (`not_bddAbove_univ_fdSubspaceCat`), so its ring of proper cones lacks a multiplicative identity
  (`not_exists_mul_identity_properCone_fdSubspaceCat`, `nontrivial_properCone_fdSubspaceCat`);
- **Section 4 sharpness (`main.tex:436`)**: neither the Euclidean domain `ℤ` nor the von Neumann
  regular non-semisimple ring `ℕ → ℚ` yields an `RR`-proper principal ideal category
  (`not_rrProperCategory_principalLeftIdealCat_int`,
  `not_rrProperCategory_principalRightIdealCat_int`,
  `not_rrProperCategory_principalLeftIdealCat_nat_fun_rat`,
  `not_rrProperCategory_principalRightIdealCat_nat_fun_rat`, and an explicit bounded-above ascending
  chain witness `not_exists_maximal_of_bddAbove_principalLeftIdealCat_nat_fun_rat`).

## Main declarations

- `Papers.arxiv_1908_05074.not_unique_maximal_of_bddAbove_matrix_fin_two_zmod_two`:
  two incomparable maximal ideals in a bounded-above set over `Matrix (Fin 2) (Fin 2) (ZMod 2)`.
- `Papers.arxiv_1908_05074.rrProperCategory_principalLeftIdealCat_zmod_two`,
  `Papers.arxiv_1908_05074.img_rhoCone_one_reduce_bot_ne_maxImg_zmod_two`,
  `Papers.arxiv_1908_05074.not_epi_rhoCone_one_reduce_bot_zmod_two`,
  `Papers.arxiv_1908_05074.not_forall_epi_reduce_component_zmod_two`:
  refutation of universal epimorphicity of reduced-cone components.
- `Papers.arxiv_1908_05074.FDSubspaceCat`,
  `Papers.arxiv_1908_05074.FDSubspaceCat.instRRProperCategory`,
  `Papers.arxiv_1908_05074.not_bddAbove_univ_fdSubspaceCat`,
  `Papers.arxiv_1908_05074.not_exists_mul_identity_properCone_fdSubspaceCat`,
  `Papers.arxiv_1908_05074.nontrivial_properCone_fdSubspaceCat`:
  non-unital `RR`-proper category of finite-dimensional subspaces of `ℕ →₀ ℚ`.
- `Papers.arxiv_1908_05074.not_rrProperCategory_principalLeftIdealCat_int`,
  `Papers.arxiv_1908_05074.not_rrProperCategory_principalRightIdealCat_int`,
  `Papers.arxiv_1908_05074.not_rrProperCategory_principalLeftIdealCat_nat_fun_rat`,
  `Papers.arxiv_1908_05074.not_rrProperCategory_principalRightIdealCat_nat_fun_rat`,
  `Papers.arxiv_1908_05074.not_exists_maximal_of_bddAbove_principalLeftIdealCat_nat_fun_rat`:
  sharpness counterexamples on `ℤ` and `ℕ → ℚ`.

## Source correspondence

References to `main.tex` (`arXiv:1908.05074v1`):
- Section 3, Definition 5(2) (lines 171–172):
  `not_unique_maximal_of_bddAbove_matrix_fin_two_zmod_two`.
- Section 3, Lemma 3 (lines 249–251): `img_rhoCone_one_reduce_bot_ne_maxImg_zmod_two`,
  `not_epi_rhoCone_one_reduce_bot_zmod_two`, `not_forall_epi_reduce_component_zmod_two`.
- Section 3, Theorem 3 (lines 345–347 vs. line 63): `FDSubspaceCat`,
  `not_bddAbove_univ_fdSubspaceCat`, `not_exists_mul_identity_properCone_fdSubspaceCat`,
  `nontrivial_properCone_fdSubspaceCat`.
- Section 4 (line 436): `not_rrProperCategory_principalLeftIdealCat_int`,
  `not_rrProperCategory_principalRightIdealCat_int`,
  `not_rrProperCategory_principalLeftIdealCat_nat_fun_rat`,
  `not_rrProperCategory_principalRightIdealCat_nat_fun_rat`,
  `not_exists_maximal_of_bddAbove_principalLeftIdealCat_nat_fun_rat`.
-/

public section

namespace Papers.arxiv_1908_05074

open CategoryTheory

/-! ### Definition 5(2): non-uniqueness of maximal elements in bounded-above sets -/

section Definition5Counterexample

/-- In `PrincipalLeftIdealCat (Matrix (Fin 2) (Fin 2) (ZMod 2))` (which is `RR`-proper by
`rrProperCategory_principalLeftIdealCat_matrix_fin_two_zmod_two`), the two-element set of
orthogonal rank-one principal left ideals `{Re₀₀, Re₁₁}` is nonempty and bounded above by `⊤`,
yet admits two distinct maximal elements. -/
theorem not_unique_maximal_of_bddAbove_matrix_fin_two_zmod_two :
    ∃ S : Set (PrincipalLeftIdealCat (Matrix (Fin 2) (Fin 2) (ZMod 2))),
      S.Nonempty ∧ BddAbove S ∧
        ¬ ∃! m : PrincipalLeftIdealCat (Matrix (Fin 2) (Fin 2) (ZMod 2)),
          Maximal (· ∈ S) m := by
  let e₀₀ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![1, 0], ![0, 0]]
  let e₁₁ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![0, 0], ![0, 1]]
  let I₀ : PrincipalLeftIdealCat (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    PrincipalLeftIdealCat.span e₀₀
  let I₁ : PrincipalLeftIdealCat (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    PrincipalLeftIdealCat.span e₁₁
  have h00 : e₀₀ * e₀₀ = e₀₀ := by decide
  have h11 : e₁₁ * e₁₁ = e₁₁ := by decide
  have h01 : e₀₀ * e₁₁ = 0 := by decide
  have h10 : e₁₁ * e₀₀ = 0 := by decide
  have h0ne : e₀₀ ≠ 0 := by decide
  have h1ne : e₁₁ ≠ 0 := by decide
  have hn01 : ¬ I₀ ≤ I₁ := by
    intro hle
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp
      ((PrincipalLeftIdealCat.le_iff_ideal_le.mp hle) (Ideal.mem_span_singleton_self e₀₀))
    apply h0ne
    calc e₀₀ = e₀₀ * e₀₀ := h00.symm
      _ = (r * e₁₁) * e₀₀ := by rw [hr]
      _ = r * (e₁₁ * e₀₀) := mul_assoc r e₁₁ e₀₀
      _ = 0 := by rw [h10, mul_zero]
  have hn10 : ¬ I₁ ≤ I₀ := by
    intro hle
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp
      ((PrincipalLeftIdealCat.le_iff_ideal_le.mp hle) (Ideal.mem_span_singleton_self e₁₁))
    apply h1ne
    calc e₁₁ = e₁₁ * e₁₁ := h11.symm
      _ = (r * e₀₀) * e₁₁ := by rw [hr]
      _ = r * (e₀₀ * e₁₁) := mul_assoc r e₀₀ e₁₁
      _ = 0 := by rw [h01, mul_zero]
  let S : Set (PrincipalLeftIdealCat (Matrix (Fin 2) (Fin 2) (ZMod 2))) := {I₀, I₁}
  refine ⟨S, ⟨I₀, Or.inl rfl⟩, ⟨⊤, fun _ _ ↦ le_top⟩, ?_⟩
  have hmax0 : Maximal (· ∈ S) I₀ := ⟨Or.inl rfl, fun y hy hle ↦ by
    rcases hy with rfl | rfl
    · exact le_rfl
    · exact (hn01 hle).elim⟩
  have hmax1 : Maximal (· ∈ S) I₁ := ⟨Or.inr rfl, fun y hy hle ↦ by
    rcases hy with rfl | rfl
    · exact (hn10 hle).elim
    · exact le_rfl⟩
  rintro ⟨m, _, hm⟩
  have hm0 : I₀ = m := hm I₀ hmax0
  have hm1 : I₁ = m := hm I₁ hmax1
  exact hn01 (hm0.trans hm1.symm).le

end Definition5Counterexample

/-! ### Lemma 3: reduced proper cones need not have all components epimorphic -/

section Lemma3Counterexample

/-- `ZMod 2` is von Neumann regular. Declared as a theorem rather than a global instance. -/
theorem isVonNeumannRegular_zmod_two : Ring.IsVonNeumannRegular (ZMod 2) :=
  ⟨fun x ↦ ⟨1, by revert x; decide⟩⟩

/-- `ZMod 2` is a semisimple ring. Declared as a theorem rather than a global instance. -/
theorem isSemisimpleRing_zmod_two : IsSemisimpleRing (ZMod 2) := by
  let _ : Ring.IsVonNeumannRegular (ZMod 2) := isVonNeumannRegular_zmod_two
  rw [Ring.isSemisimpleRing_iff_isVonNeumannRegular_and_isNoetherianRing]
  exact ⟨isVonNeumannRegular_zmod_two, @isNoetherian_of_finite (ZMod 2) _ _ _ _ inferInstance⟩

/-- `PrincipalLeftIdealCat (ZMod 2)` is an `RR`-proper category. -/
theorem rrProperCategory_principalLeftIdealCat_zmod_two :
    let _ : IsSemisimpleRing (ZMod 2) := isSemisimpleRing_zmod_two
    RRProperCategory (PrincipalLeftIdealCat (ZMod 2)) :=
  let _ : IsSemisimpleRing (ZMod 2) := isSemisimpleRing_zmod_two
  PrincipalLeftIdealCat.instRRProperCategory

/-- For `γ = (rhoCone (1 : ZMod 2)).toCone`, the image of `γ.reduce.component ⊥` is `⊥`, which
differs from `γ.maxImg = ⊤`. -/
theorem img_rhoCone_one_reduce_bot_ne_maxImg_zmod_two :
    let _ : IsSemisimpleRing (ZMod 2) := isSemisimpleRing_zmod_two
    img ((PrincipalLeftIdealCat.rhoCone (1 : ZMod 2)).toCone.reduce.component ⊥) ≠
      (PrincipalLeftIdealCat.rhoCone (1 : ZMod 2)).toCone.maxImg := by
  intro _
  let γ := PrincipalLeftIdealCat.rhoCone (1 : ZMod 2)
  rw [ProperCone.toCone_reduce, ProperCone.toCone_maxImg]
  have hcomp : γ.component (⊥ : PrincipalLeftIdealCat (ZMod 2)) = 0 :=
    PrincipalLeftIdealCat.isZero_bot.eq_of_src _ _
  have himg : img (γ.component (⊥ : PrincipalLeftIdealCat (ZMod 2))) = ⊥ := by
    rw [hcomp, img_zero_hom]
    exact (eq_zeroObj_of_isZero PrincipalLeftIdealCat.isZero_bot).symm
  rw [himg, PrincipalLeftIdealCat.rhoCone_vertex]
  intro heq
  have h1mem : (1 : ZMod 2) ∈ (⊥ : Ideal (ZMod 2)) := by
    rw [← PrincipalLeftIdealCat.bot_ideal, heq, PrincipalLeftIdealCat.span_ideal]
    exact Ideal.mem_span_singleton_self (1 : ZMod 2)
  have h10 : (1 : ZMod 2) = 0 := (Submodule.mem_bot (ZMod 2)).mp h1mem
  revert h10
  decide

/-- At vertex `⊥`, the reduced cone of `(PrincipalLeftIdealCat.rhoCone (1 : ZMod 2)).toCone` fails
to have an epimorphic component. -/
theorem not_epi_rhoCone_one_reduce_bot_zmod_two :
    let _ : IsSemisimpleRing (ZMod 2) := isSemisimpleRing_zmod_two
    ¬ Epi ((PrincipalLeftIdealCat.rhoCone (1 : ZMod 2)).toCone.reduce.component ⊥) := by
  intro _
  rw [Cone.epi_reduce_component_iff,
    ← Cone.img_reduce_component (PrincipalLeftIdealCat.rhoCone (1 : ZMod 2)).toCone ⊥]
  exact img_rhoCone_one_reduce_bot_ne_maxImg_zmod_two

/-- Counterexample: not every component `γ.reduce.component a` of a reduced cone in an
`RR`-proper category is an epimorphism. -/
theorem not_forall_epi_reduce_component_zmod_two :
    let _ : IsSemisimpleRing (ZMod 2) := isSemisimpleRing_zmod_two
    ¬ ∀ (γ : Cone (PrincipalLeftIdealCat (ZMod 2))) (a : PrincipalLeftIdealCat (ZMod 2)),
      Epi (γ.reduce.component a) := by
  intro _
  exact fun h ↦ not_epi_rhoCone_one_reduce_bot_zmod_two
    (h (PrincipalLeftIdealCat.rhoCone (1 : ZMod 2)).toCone ⊥)

end Lemma3Counterexample

/-! ### Theorem 3: non-unital `RR`-proper category `FDSubspaceCat` -/

/-- The category of finite-dimensional rational subspaces of `ℕ →₀ ℚ` with `ℚ`-linear maps. -/
@[ext] structure FDSubspaceCat where
  /-- The underlying `ℚ`-subspace of `ℕ →₀ ℚ`. -/
  subspace : Submodule ℚ (ℕ →₀ ℚ)
  /-- Witness that `subspace` is finite-dimensional over `ℚ`. -/
  finiteDim : Module.Finite ℚ subspace

namespace FDSubspaceCat

/-- Morphisms in `FDSubspaceCat`: `ℚ`-linear maps between finite-dimensional subspaces. -/
@[ext] structure Hom (V W : FDSubspaceCat) where
  /-- The underlying `ℚ`-linear map. -/
  toLinearMap : V.subspace →ₗ[ℚ] W.subspace

/-- Small category structure on `FDSubspaceCat` with diagrammatic composition. -/
noncomputable instance instSmallCategory : SmallCategory FDSubspaceCat where
  Hom := Hom
  id _ := ⟨LinearMap.id⟩
  comp f g := ⟨g.toLinearMap.comp f.toLinearMap⟩

/-- Extensionality for morphisms in `FDSubspaceCat` via pointwise equality. -/
theorem hom_ext {V W : FDSubspaceCat} {f g : V ⟶ W}
    (h : ∀ x : V.subspace, f.toLinearMap x = g.toLinearMap x) : f = g :=
  Hom.ext (LinearMap.ext h)

@[simp, grind =]
theorem id_toLinearMap (V : FDSubspaceCat) :
    (𝟙 V : Hom V V).toLinearMap = LinearMap.id := rfl

@[simp, grind =]
theorem comp_toLinearMap {U V W : FDSubspaceCat} (f : U ⟶ V) (g : V ⟶ W) :
    (f ≫ g).toLinearMap = g.toLinearMap.comp f.toLinearMap := rfl

/-- Partial order on `FDSubspaceCat` given by subspace inclusion. -/
instance instPartialOrder : PartialOrder FDSubspaceCat where
  le V W := V.subspace ≤ W.subspace
  le_refl _ := le_refl _
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := FDSubspaceCat.ext (le_antisymm h₁ h₂)

theorem le_def {V W : FDSubspaceCat} : (V ≤ W) = (V.subspace ≤ W.subspace) := rfl

@[simp, grind =]
theorem le_iff_subspace_le {V W : FDSubspaceCat} : V ≤ W ↔ V.subspace ≤ W.subspace := Iff.rfl

/-- Lattice structure on `FDSubspaceCat` extending `instPartialOrder` without a diamond. -/
noncomputable instance instLattice : Lattice FDSubspaceCat where
  __ := instPartialOrder
  sup V W :=
    ⟨V.subspace ⊔ W.subspace,
      let _ := V.finiteDim; let _ := W.finiteDim
      Submodule.finiteDimensional_sup V.subspace W.subspace⟩
  le_sup_left V W := le_sup_left (a := V.subspace) (b := W.subspace)
  le_sup_right V W := le_sup_right (a := V.subspace) (b := W.subspace)
  sup_le V W U := sup_le (a := V.subspace) (b := W.subspace) (c := U.subspace)
  inf V W :=
    ⟨V.subspace ⊓ W.subspace,
      let _ := V.finiteDim
      Submodule.finiteDimensional_inf_left V.subspace W.subspace⟩
  inf_le_left V W := inf_le_left (a := V.subspace) (b := W.subspace)
  inf_le_right V W := inf_le_right (a := V.subspace) (b := W.subspace)
  le_inf U V W := le_inf (a := V.subspace) (b := W.subspace) (c := U.subspace)

example : (instLattice).toPartialOrder = instPartialOrder := rfl

@[simp, grind =]
theorem sup_subspace (V W : FDSubspaceCat) : (V ⊔ W).subspace = V.subspace ⊔ W.subspace := rfl

@[simp, grind =]
theorem inf_subspace (V W : FDSubspaceCat) : (V ⊓ W).subspace = V.subspace ⊓ W.subspace := rfl

/-- Least element `⊥` in `FDSubspaceCat` given by the zero subspace. -/
noncomputable instance instOrderBot : OrderBot FDSubspaceCat where
  bot := ⟨⊥, inferInstance⟩
  bot_le V := bot_le (a := V.subspace)

@[simp, grind =]
theorem bot_subspace : (⊥ : FDSubspaceCat).subspace = ⊥ := rfl

/-- Subobject inclusions in `FDSubspaceCat` via `Submodule.inclusion`. -/
noncomputable instance instCategoryWithSubobjects : CategoryWithSubobjects FDSubspaceCat where
  incl hab := ⟨Submodule.inclusion hab⟩
  incl_refl _ := hom_ext fun _ ↦ rfl
  incl_trans _ _ := hom_ext fun _ ↦ rfl
  mono_incl {_ K} _ := ⟨fun {I} _ _ hcomp ↦
    hom_ext fun x ↦ Subtype.ext
      (congrArg (fun k : I ⟶ K ↦ (k.toLinearMap x : ℕ →₀ ℚ)) hcomp)⟩
  of_comp_incl {I _ K h} _ _ hcomp :=
    ⟨fun y hy ↦ (show (h.toLinearMap ⟨y, hy⟩ : ℕ →₀ ℚ) = y from
        congrArg (fun k : I ⟶ K ↦ (k.toLinearMap ⟨y, hy⟩ : ℕ →₀ ℚ)) hcomp) ▸
          (h.toLinearMap ⟨y, hy⟩).2,
      hom_ext fun x ↦ Subtype.ext
        (congrArg (fun k : I ⟶ K ↦ (k.toLinearMap x : ℕ →₀ ℚ)) hcomp)⟩

@[simp, grind =]
theorem incl_toLinearMap_val {V W : FDSubspaceCat} (hab : V ≤ W) (x : V.subspace) :
    ((incl hab).toLinearMap x : ℕ →₀ ℚ) = x := rfl

/-- Zero morphism in `FDSubspaceCat` given by the zero linear map. -/
noncomputable instance instZeroHom (V W : FDSubspaceCat) : Zero (V ⟶ W) := ⟨⟨0⟩⟩
/-- Pointwise addition of morphisms in `FDSubspaceCat`. -/
noncomputable instance instAddHom (V W : FDSubspaceCat) : Add (V ⟶ W) :=
  ⟨fun f g ↦ ⟨f.toLinearMap + g.toLinearMap⟩⟩
/-- Pointwise negation of morphisms in `FDSubspaceCat`. -/
noncomputable instance instNegHom (V W : FDSubspaceCat) : Neg (V ⟶ W) :=
  ⟨fun f ↦ ⟨-f.toLinearMap⟩⟩
/-- Pointwise subtraction of morphisms in `FDSubspaceCat`. -/
noncomputable instance instSubHom (V W : FDSubspaceCat) : Sub (V ⟶ W) :=
  ⟨fun f g ↦ ⟨f.toLinearMap - g.toLinearMap⟩⟩

/-- Additive commutative group structure on hom-sets of `FDSubspaceCat`. -/
noncomputable instance instAddCommGroupHom (V W : FDSubspaceCat) : AddCommGroup (V ⟶ W) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_assoc _ _ _ := Hom.ext (add_assoc _ _ _)
  add_comm _ _ := Hom.ext (add_comm _ _)
  zero_add _ := Hom.ext (zero_add _)
  add_zero _ := Hom.ext (add_zero _)
  neg_add_cancel _ := Hom.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := Hom.ext (sub_eq_add_neg _ _)

@[simp, grind =]
theorem zero_toLinearMap (V W : FDSubspaceCat) : (0 : V ⟶ W).toLinearMap = 0 := rfl

@[simp, grind =]
theorem add_toLinearMap {V W : FDSubspaceCat} (f g : V ⟶ W) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := rfl

@[simp, grind =]
theorem neg_toLinearMap {V W : FDSubspaceCat} (f : V ⟶ W) :
    (-f).toLinearMap = -f.toLinearMap := rfl

@[simp, grind =]
theorem sub_toLinearMap {V W : FDSubspaceCat} (f g : V ⟶ W) :
    (f - g).toLinearMap = f.toLinearMap - g.toLinearMap := rfl

/-- Preadditive structure on `FDSubspaceCat`. -/
noncomputable instance instPreadditive : Preadditive FDSubspaceCat where
  homGroup := instAddCommGroupHom
  add_comp _ _ _ f f' g :=
    Hom.ext (LinearMap.comp_add f.toLinearMap f'.toLinearMap g.toLinearMap)
  comp_add _ _ _ f g g' :=
    Hom.ext (LinearMap.add_comp f.toLinearMap g'.toLinearMap g.toLinearMap)

/-- The zero subspace `⊥` is a zero object in `FDSubspaceCat`. -/
theorem isZero_bot : Limits.IsZero (⊥ : FDSubspaceCat) where
  unique_to V :=
    ⟨{ default := 0
       uniq := fun f ↦ hom_ext fun x ↦ by
         have hx : x = 0 := Subtype.ext
           ((Submodule.mem_bot ℚ).mp
             (show (x : ℕ →₀ ℚ) ∈ (⊥ : Submodule ℚ (ℕ →₀ ℚ)) from bot_subspace ▸ x.2))
         rw [hx, map_zero, map_zero] }⟩
  unique_from V :=
    ⟨{ default := 0
       uniq := fun f ↦ hom_ext fun x ↦ Subtype.ext
         ((Submodule.mem_bot ℚ).mp
           (show (f.toLinearMap x : ℕ →₀ ℚ) ∈ (⊥ : Submodule ℚ (ℕ →₀ ℚ)) from
             bot_subspace ▸ (f.toLinearMap x).2)) }⟩

/-- `FDSubspaceCat` has a zero object, witnessed by `⊥`. -/
noncomputable instance instHasZeroObject : Limits.HasZeroObject FDSubspaceCat := ⟨⟨⊥, isZero_bot⟩⟩
/-- `FDSubspaceCat` is preadditive with zero object. -/
instance instIsPreadditiveWithZero : IsPreadditiveWithZero FDSubspaceCat where

private theorem exists_proj (V : FDSubspaceCat) :
    ∃ π : (ℕ →₀ ℚ) →ₗ[ℚ] V.subspace, ∀ x : V.subspace, π x = x := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl V.subspace
  exact ⟨V.subspace.projectionOnto C hC, Submodule.projectionOnto_apply_left hC⟩

/-- Every inclusion in `FDSubspaceCat` splits by linear projection. -/
instance instHasSplitInclusions : HasSplitInclusions FDSubspaceCat where
  exists_retraction {V _} _ := by
    obtain ⟨π, hπ⟩ := exists_proj V
    refine ⟨⟨π.comp (Submodule.subtype _)⟩, hom_ext fun x ↦ ?_⟩
    exact hπ x

/-- Normal category structure on `FDSubspaceCat`. -/
instance instNormalCategory : NormalCategory FDSubspaceCat where
  exists_normalFactorization {V W} f := by
    let K : Submodule ℚ V.subspace := LinearMap.ker f.toLinearMap
    obtain ⟨C, hKC⟩ := Submodule.exists_isCompl K
    have hCK : IsCompl C K := hKC.symm
    have hV₀_le : C.map V.subspace.subtype ≤ V.subspace := by
      rintro _ ⟨y, _, rfl⟩
      exact y.2
    have hW₀_le : (LinearMap.range f.toLinearMap).map W.subspace.subtype ≤ W.subspace := by
      rintro _ ⟨y, _, rfl⟩
      exact y.2
    let V₀ : FDSubspaceCat :=
      ⟨C.map V.subspace.subtype, let _ := V.finiteDim; Submodule.finiteDimensional_of_le hV₀_le⟩
    let W₀ : FDSubspaceCat :=
      ⟨(LinearMap.range f.toLinearMap).map W.subspace.subtype,
        let _ := W.finiteDim; Submodule.finiteDimensional_of_le hW₀_le⟩
    let projC : V.subspace →ₗ[ℚ] C := C.projectionOnto K hCK
    let eC : C ≃ₗ[ℚ] V₀.subspace := V.subspace.equivSubtypeMap C
    let eR : LinearMap.range f.toLinearMap ≃ₗ[ℚ] W₀.subspace :=
      W.subspace.equivSubtypeMap (LinearMap.range f.toLinearMap)
    let e : V ⟶ V₀ := ⟨eC.toLinearMap.comp projC⟩
    have he : IsRetraction (show V₀ ≤ V from hV₀_le) e := hom_ext fun x ↦ by
      have hinc : (incl (show V₀ ≤ V from hV₀_le)).toLinearMap x = (eC.symm x : V.subspace) :=
        Subtype.ext rfl
      change eC (projC ((incl (show V₀ ≤ V from hV₀_le)).toLinearMap x)) = x
      rw [hinc, Submodule.projectionOnto_apply_left hCK, eC.apply_symm_apply]
    let uMap₀ : C →ₗ[ℚ] LinearMap.range f.toLinearMap :=
      f.toLinearMap.rangeRestrict.comp C.subtype
    have hu_inj : Function.Injective uMap₀ := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker] at hc
      have hcf : f.toLinearMap (c : V.subspace) = 0 := congrArg Subtype.val hc
      have hcK : (c : V.subspace) ∈ K := LinearMap.mem_ker.mpr hcf
      have hmem : (c : V.subspace) ∈ K ⊓ C := ⟨hcK, c.2⟩
      rw [hKC.disjoint.eq_bot, Submodule.mem_bot] at hmem
      exact Subtype.ext hmem
    have hu_surj : Function.Surjective uMap₀ := by
      rintro ⟨y, x, rfl⟩
      have hx : x ∈ K ⊔ C := by
        rw [hKC.codisjoint.eq_top]
        trivial
      obtain ⟨k, hk, c, hc, hkc⟩ := Submodule.mem_sup.mp hx
      refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
      change f.toLinearMap c = f.toLinearMap x
      have hk0 : f.toLinearMap k = 0 := LinearMap.mem_ker.mp hk
      calc f.toLinearMap c = f.toLinearMap k + f.toLinearMap c := by rw [hk0, zero_add]
        _ = f.toLinearMap (k + c) := (map_add f.toLinearMap k c).symm
        _ = f.toLinearMap x := by rw [hkc]
    let uEquiv : V₀.subspace ≃ₗ[ℚ] W₀.subspace :=
      eC.symm.trans ((LinearEquiv.ofBijective uMap₀ ⟨hu_inj, hu_surj⟩).trans eR)
    let u : V₀ ⟶ W₀ := ⟨uEquiv.toLinearMap⟩
    let uInv : W₀ ⟶ V₀ := ⟨uEquiv.symm.toLinearMap⟩
    have huIso : IsIso u := ⟨⟨uInv, hom_ext fun x ↦ uEquiv.symm_apply_apply x,
      hom_ext fun y ↦ uEquiv.apply_symm_apply y⟩⟩
    have hfac : e ≫ u ≫ incl (show W₀ ≤ W from hW₀_le) = f := hom_ext fun x ↦ by
      have hproj_diff : projC (x - (projC x : V.subspace)) = 0 := by
        rw [map_sub, Submodule.projectionOnto_apply_left hCK, sub_self]
      have hdiffK : x - (projC x : V.subspace) ∈ K :=
        (Submodule.projectionOnto_apply_eq_zero_iff hCK).mp hproj_diff
      have hfeq : f.toLinearMap (projC x : V.subspace) = f.toLinearMap x := by
        have hk0 : f.toLinearMap (x - (projC x : V.subspace)) = 0 := LinearMap.mem_ker.mp hdiffK
        rw [map_sub, sub_eq_zero] at hk0
        exact hk0.symm
      apply Subtype.ext
      change (uEquiv (eC (projC x)) : ℕ →₀ ℚ) = (f.toLinearMap x : ℕ →₀ ℚ)
      dsimp [uEquiv]
      rw [eC.symm_apply_apply]
      change (f.toLinearMap (projC x : V.subspace) : ℕ →₀ ℚ) = (f.toLinearMap x : ℕ →₀ ℚ)
      rw [hfeq]
    exact ⟨V₀, W₀, hV₀_le, hW₀_le, e, u, he, huIso, hfac⟩
  exists_idempotent_normalCone U := by
    obtain ⟨π, hπ⟩ := exists_proj U
    let γ : NormalCone FDSubspaceCat :=
      { vertex := U
        component := fun V ↦ ⟨π.comp V.subspace.subtype⟩
        incl_comp := fun {_ _} _ ↦ hom_ext fun _ ↦ rfl
        exists_isIso := ⟨U, by
          have hid : (⟨π.comp U.subspace.subtype⟩ : U ⟶ U) = 𝟙 U := hom_ext fun x ↦ hπ x
          rw [hid]
          infer_instance⟩ }
    exact ⟨γ, rfl, hom_ext fun x ↦ hπ x⟩

/-- Preadditive proper category structure on `FDSubspaceCat`. -/
instance instPreadditiveProperCategory : PreadditiveProperCategory FDSubspaceCat where

/-- `FDSubspaceCat` is a Type 0 concrete `RR`-proper category. -/
instance instRRProperCategory : RRProperCategory FDSubspaceCat where
  rel_complemented {A B X} hAX hXB := by
    have hAX' : A.subspace ≤ X.subspace := le_iff_subspace_le.mp hAX
    have hXB' : X.subspace ≤ B.subspace := le_iff_subspace_le.mp hXB
    obtain ⟨K, hXK⟩ := Submodule.exists_isCompl X.subspace
    let Ysub : Submodule ℚ (ℕ →₀ ℚ) := (A.subspace ⊔ K) ⊓ B.subspace
    have hYfin : Module.Finite ℚ Ysub :=
      let _ := B.finiteDim; Submodule.finiteDimensional_of_le inf_le_right
    let Y : FDSubspaceCat := ⟨Ysub, hYfin⟩
    refine ⟨Y, le_iff_subspace_le.mpr (le_inf le_sup_left (hAX'.trans hXB')),
      le_iff_subspace_le.mpr inf_le_right, ?_, ?_⟩
    · apply FDSubspaceCat.ext
      rw [inf_subspace]
      change X.subspace ⊓ ((A.subspace ⊔ K) ⊓ B.subspace) = A.subspace
      calc X.subspace ⊓ ((A.subspace ⊔ K) ⊓ B.subspace)
          = (A.subspace ⊔ K) ⊓ X.subspace := by
              rw [← inf_assoc, inf_right_comm, inf_eq_left.mpr hXB', inf_comm]
        _ = A.subspace := by
              rw [sup_inf_assoc_of_le K hAX', inf_comm, hXK.disjoint.eq_bot, sup_bot_eq]
    · apply FDSubspaceCat.ext
      rw [sup_subspace]
      change X.subspace ⊔ ((A.subspace ⊔ K) ⊓ B.subspace) = B.subspace
      rw [← sup_inf_assoc_of_le (A.subspace ⊔ K) hXB', ← sup_assoc, sup_eq_left.mpr hAX',
        hXK.codisjoint.eq_top, top_inf_eq]
  exists_maximal_of_bddAbove := by
    rintro S hSne ⟨B, hB⟩
    classical
    let P : ℕ → Prop := fun d ↦
      ∃ m ∈ S, Module.finrank ℚ B.subspace - Module.finrank ℚ m.subspace = d
    have hex : ∃ d, P d := by
      obtain ⟨m₀, hm₀⟩ := hSne
      exact ⟨_, m₀, hm₀, rfl⟩
    let d₀ : ℕ := Nat.find hex
    obtain ⟨m, hmS, hmd⟩ := Nat.find_spec hex
    refine ⟨m, hmS, fun y hy hmy ↦ ?_⟩
    have hmy' : m.subspace ≤ y.subspace := le_iff_subspace_le.mp hmy
    have hyB' : y.subspace ≤ B.subspace := le_iff_subspace_le.mp (hB hy)
    have _ := B.finiteDim
    have _ := m.finiteDim
    have _ := y.finiteDim
    have hmy_fin : Module.finrank ℚ m.subspace ≤ Module.finrank ℚ y.subspace :=
      Submodule.finrank_mono hmy'
    have h_yB := Submodule.finrank_mono hyB'
    have hfin_eq : Module.finrank ℚ m.subspace = Module.finrank ℚ y.subspace := by
      by_contra hne
      have hlt : Module.finrank ℚ m.subspace < Module.finrank ℚ y.subspace :=
        lt_of_le_of_ne hmy_fin hne
      have hlt_sub :
          Module.finrank ℚ B.subspace - Module.finrank ℚ y.subspace < d₀ := by
        dsimp [d₀]
        rw [← hmd]
        omega
      exact Nat.find_min hex hlt_sub ⟨y, hy, rfl⟩
    exact (FDSubspaceCat.ext (Submodule.eq_of_le_of_finrank_eq hmy' hfin_eq)).ge

end FDSubspaceCat

/-- `Set.univ : Set FDSubspaceCat` is not bounded above, since finite-dimensional subspaces of
`ℕ →₀ ℚ` contain no upper bound accommodating all basis vectors `Finsupp.single n 1`. -/
theorem not_bddAbove_univ_fdSubspaceCat : ¬ BddAbove (Set.univ : Set FDSubspaceCat) := by
  rintro ⟨B, hB⟩
  have hmem : ∀ n : ℕ, Finsupp.single n (1 : ℚ) ∈ B.subspace := fun n ↦ by
    let Vn : FDSubspaceCat :=
      ⟨Submodule.span ℚ {Finsupp.single n (1 : ℚ)},
        Module.Finite.span_of_finite ℚ (Set.finite_singleton _)⟩
    have hle : Vn ≤ B := hB trivial
    exact hle (Submodule.mem_span_singleton_self _)
  let v : ℕ → B.subspace := fun n ↦ ⟨Finsupp.single n (1 : ℚ), hmem n⟩
  have hv_comp : B.subspace.subtype ∘ v = fun n : ℕ ↦ Finsupp.single n (1 : ℚ) := rfl
  have hli : LinearIndependent ℚ v :=
    LinearIndependent.of_comp B.subspace.subtype
      (hv_comp ▸ Finsupp.linearIndependent_single_one ℚ ℕ)
  have _ := B.finiteDim
  exact Module.Finite.not_linearIndependent_of_infinite v hli

/-- `FDSubspaceCat` is an `RR`-proper category whose ring of proper cones lacks a
multiplicative identity. -/
theorem not_exists_mul_identity_properCone_fdSubspaceCat :
    ¬ ∃ e : ProperCone FDSubspaceCat,
      ∀ γ : ProperCone FDSubspaceCat, e * γ = γ ∧ γ * e = γ := by
  rw [ProperCone.exists_mul_identity_iff_bddAbove_univ]
  exact not_bddAbove_univ_fdSubspaceCat

/-- The non-unital ring `ProperCone FDSubspaceCat` is nontrivial, containing both `0` and a proper
cone supported on a one-dimensional subspace. -/
theorem nontrivial_properCone_fdSubspaceCat : Nontrivial (ProperCone FDSubspaceCat) := by
  let V₀ : FDSubspaceCat :=
    ⟨Submodule.span ℚ {Finsupp.single (0 : ℕ) (1 : ℚ)},
      Module.Finite.span_of_finite ℚ (Set.finite_singleton _)⟩
  obtain ⟨γ, hγ⟩ := ProperCategory.exists_properCone V₀
  refine ⟨⟨γ, 0, fun heq ↦ ?_⟩⟩
  have hv : V₀ = zeroObj FDSubspaceCat := by
    rw [← hγ, heq, ProperCone.zero_vertex]
  rw [← eq_zeroObj_of_isZero FDSubspaceCat.isZero_bot] at hv
  have hmem : Finsupp.single (0 : ℕ) (1 : ℚ) ∈ (⊥ : Submodule ℚ (ℕ →₀ ℚ)) := by
    rw [← FDSubspaceCat.bot_subspace, ← hv]
    exact Submodule.mem_span_singleton_self _
  have h0 : Finsupp.single (0 : ℕ) (1 : ℚ) = 0 := (Submodule.mem_bot ℚ).mp hmem
  exact (Finsupp.single_ne_zero.mpr one_ne_zero) h0

/-! ### Section 4 (`main.tex:436`): sharpness on `ℤ` and `ℕ → ℚ` -/

section Section4Counterexamples

/-- For any lattice structure on `PrincipalLeftIdealCat ℤ` extending its inclusion partial order,
`PrincipalLeftIdealCat ℤ` is not an `RR`-proper category. -/
theorem not_rrProperCategory_principalLeftIdealCat_int
    (instL : Lattice (PrincipalLeftIdealCat ℤ))
    (hpo : instL.toPartialOrder = PrincipalLeftIdealCat.instPartialOrder) :
    ¬ @RRProperCategory (PrincipalLeftIdealCat ℤ) _ _ instL
      (cast (congrArg (@CategoryWithSubobjects (PrincipalLeftIdealCat ℤ) _) hpo.symm)
        PrincipalLeftIdealCat.instCategoryWithSubobjects) :=
  fun hRR ↦ Int.not_isVonNeumannRegular
    (@IsSemisimpleRing.instIsVonNeumannRegular ℤ _
      (isSemisimpleRing_of_rrProperCategory_principalLeftIdealCat instL hpo hRR))

/-- For any lattice structure on `PrincipalRightIdealCat ℤ` extending its inclusion partial order,
`PrincipalRightIdealCat ℤ` is not an `RR`-proper category. -/
theorem not_rrProperCategory_principalRightIdealCat_int
    (instL : Lattice (PrincipalRightIdealCat ℤ))
    (hpo : instL.toPartialOrder = PrincipalRightIdealCat.instPartialOrder) :
    ¬ @RRProperCategory (PrincipalRightIdealCat ℤ) _ _ instL
      (cast (congrArg (@CategoryWithSubobjects (PrincipalRightIdealCat ℤ) _) hpo.symm)
        PrincipalRightIdealCat.instCategoryWithSubobjects) :=
  fun hRR ↦ Int.not_isVonNeumannRegular
    (@IsSemisimpleRing.instIsVonNeumannRegular ℤ _
      (isSemisimpleRing_of_rrProperCategory_principalRightIdealCat instL hpo hRR))

/-- Over the von Neumann regular non-semisimple ring `ℕ → ℚ`, `PrincipalLeftIdealCat (ℕ → ℚ)` is
not an `RR`-proper category. -/
theorem not_rrProperCategory_principalLeftIdealCat_nat_fun_rat :
    ¬ RRProperCategory (PrincipalLeftIdealCat (ℕ → ℚ)) :=
  mt rrProperCategory_principalLeftIdealCat_iff.mp Ring.not_isSemisimpleRing_nat_fun_rat

/-- Over the von Neumann regular non-semisimple ring `ℕ → ℚ`, `PrincipalRightIdealCat (ℕ → ℚ)` is
not an `RR`-proper category. -/
theorem not_rrProperCategory_principalRightIdealCat_nat_fun_rat :
    ¬ RRProperCategory (PrincipalRightIdealCat (ℕ → ℚ)) :=
  mt rrProperCategory_principalRightIdealCat_iff.mp Ring.not_isSemisimpleRing_nat_fun_rat

/-- Explicit bounded-above ascending chain in `PrincipalLeftIdealCat (ℕ → ℚ)` with no maximal
element, generated by prefix indicator functions `q n k = if k < n then 1 else 0`. -/
theorem not_exists_maximal_of_bddAbove_principalLeftIdealCat_nat_fun_rat :
    ∃ S : Set (PrincipalLeftIdealCat (ℕ → ℚ)),
      S.Nonempty ∧ BddAbove S ∧ ¬ ∃ m : PrincipalLeftIdealCat (ℕ → ℚ), Maximal (· ∈ S) m := by
  let q : ℕ → (ℕ → ℚ) := fun n k ↦ if k < n then (1 : ℚ) else 0
  let S : Set (PrincipalLeftIdealCat (ℕ → ℚ)) :=
    Set.range (fun n : ℕ ↦ PrincipalLeftIdealCat.span (q n))
  refine ⟨S, ⟨PrincipalLeftIdealCat.span (q 0), 0, rfl⟩, ⟨⊤, fun _ _ ↦ le_top⟩, ?_⟩
  rintro ⟨m, ⟨n, rfl⟩, hm⟩
  have hmul : q n = q n * q (n + 1) := by
    funext k
    dsimp [q]
    split_ifs with h1 h2
    · exact (mul_one 1).symm
    · exact absurd (Nat.lt_succ_of_lt h1) h2
    · exact (zero_mul _).symm
    · exact (zero_mul _).symm
  have hle : PrincipalLeftIdealCat.span (q n) ≤ PrincipalLeftIdealCat.span (q (n + 1)) := by
    rw [PrincipalLeftIdealCat.le_iff_ideal_le, PrincipalLeftIdealCat.span_ideal,
      PrincipalLeftIdealCat.span_ideal, Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_span_singleton'.mpr ⟨q n, hmul.symm⟩
  have hge : PrincipalLeftIdealCat.span (q (n + 1)) ≤ PrincipalLeftIdealCat.span (q n) :=
    hm ⟨n + 1, rfl⟩ hle
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp
    ((PrincipalLeftIdealCat.le_iff_ideal_le.mp hge) (Ideal.mem_span_singleton_self (q (n + 1))))
  have hn : (r * q n) n = q (n + 1) n := congrFun hr n
  have h01 : (0 : ℚ) = 1 := by
    dsimp [q] at hn
    simp at hn
  exact zero_ne_one h01

end Section4Counterexamples

end Papers.arxiv_1908_05074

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
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import Papers.arxiv_1908_05074.ConeRing
public import Papers.arxiv_1908_05074.IdealCategories

import Mathlib.Tactic.NoncommRing
import PaperLib.RingTheory.Noncommutative.VRing

/-!
# Ring of Cones of Ideal Categories and Iterated Ideal Categories

This module formalizes the Section 4 ring-of-cones theorems from Sreejamol P. R. and P. G. Romeo,
*Ideal categories of rings and the ring of cones* (`arXiv:1908.05074v1`), under standard Lean
axioms.

Specifically, we prove:
- `PrincipalLeftIdealCat R` and `PrincipalRightIdealCat R` are `RR`-proper categories if and only
  if `R` is semisimple (within von Neumann regular rings, and more generally for any unital ring `R`
  equipped with any lattice structure on `PrincipalLeftIdealCat R` or `PrincipalRightIdealCat R`
  extending the subobject inclusion order);
- over a von Neumann regular ring `R`, `rhoCone : R →* ProperCone (PrincipalLeftIdealCat R)` and
  `lamCone : R → ProperCone (PrincipalRightIdealCat R)` classify all proper cones, yielding
  multiplicative equivalences `ProperCone (PrincipalLeftIdealCat R) ≃* R` and
  `ProperCone (PrincipalRightIdealCat R) ≃* Rᵐᵒᵖ`;
- over a semisimple ring `R`, these strengthen to ring isomorphisms
  `ProperCone (PrincipalLeftIdealCat R) ≃+* R` and `ProperCone (PrincipalRightIdealCat R) ≃+* Rᵐᵒᵖ`
  respecting cone direct sums `((rhoCone a).osum (rhoCone b)).maxImg = span (a + b)`;
- iterating the construction over `ProperCone (PrincipalLeftIdealCat R)` yields `RR`-proper
  iterated ideal categories and ring isomorphisms back to `R` and `Rᵐᵒᵖ`;
- `Matrix (Fin 2) (Fin 2) (ZMod 2)` furnishes a finite noncommutative semisimple showcase whose
  proper-cone ring is noncommutative.

## Main declarations

- `Papers.arxiv_1908_05074.PrincipalLeftIdealCat.isRelativelyComplemented`,
  `Papers.arxiv_1908_05074.PrincipalRightIdealCat.isRelativelyComplemented`,
  `Papers.arxiv_1908_05074.PrincipalLeftIdealCat.wellFoundedGT`,
  `Papers.arxiv_1908_05074.PrincipalRightIdealCat.wellFoundedGT`,
  `Papers.arxiv_1908_05074.PrincipalLeftIdealCat.instRRProperCategory`,
  `Papers.arxiv_1908_05074.PrincipalRightIdealCat.instRRProperCategory`: `RRProperCategory`
  structure on principal ideal categories of semisimple rings.
- `Papers.arxiv_1908_05074.isSemisimpleRing_of_rrProperCategory_principalLeftIdealCat`,
  `Papers.arxiv_1908_05074.isSemisimpleRing_of_rrProperCategory_principalRightIdealCat`,
  `Papers.arxiv_1908_05074.rrProperCategory_principalLeftIdealCat_iff`,
  `Papers.arxiv_1908_05074.rrProperCategory_principalRightIdealCat_iff`: sharp characterization of
  semisimplicity via `RRProperCategory`.
- `Papers.arxiv_1908_05074.PrincipalLeftIdealCat.properConeMulEquiv`,
  `Papers.arxiv_1908_05074.PrincipalLeftIdealCat.properConeRingEquiv`,
  `Papers.arxiv_1908_05074.PrincipalRightIdealCat.properConeMulEquivOp`,
  `Papers.arxiv_1908_05074.PrincipalRightIdealCat.properConeRingEquivOp`: classification of proper
  cones and ring isomorphisms `𝒫𝕃(R) ≃+* R` and `𝒫ℝ(R) ≃+* Rᵐᵒᵖ`.
- `Papers.arxiv_1908_05074.isSemisimpleRing_properCone_principalLeftIdealCat`,
  `Papers.arxiv_1908_05074.isSemisimpleRing_properCone_principalRightIdealCat`,
  `Papers.arxiv_1908_05074.rrProperCategory_iteratedLeft`,
  `Papers.arxiv_1908_05074.rrProperCategory_iteratedRight`,
  `Papers.arxiv_1908_05074.iteratedLeftRingEquiv`,
  `Papers.arxiv_1908_05074.iteratedRightRingEquiv`: iterated ideal categories and rings of cones.
- `Papers.arxiv_1908_05074.isSemisimpleRing_matrix_fin_two_zmod_two`,
  `Papers.arxiv_1908_05074.exists_noncomm_properCone_matrix_fin_two_zmod_two`: noncommutative
  finite matrix witness.

## Source correspondence

References to `main.tex` (`arXiv:1908.05074v1`) Section 4:
- Line 436 (`RR`-proper ideal categories): `PrincipalLeftIdealCat.instRRProperCategory`,
  `PrincipalRightIdealCat.instRRProperCategory`, `rrProperCategory_principalLeftIdealCat_iff`,
  `rrProperCategory_principalRightIdealCat_iff`,
  `isSemisimpleRing_of_rrProperCategory_principalLeftIdealCat`,
  `isSemisimpleRing_of_rrProperCategory_principalRightIdealCat`.
- Lines 437–441 (ring of cones `𝒫𝕃(R)` and `𝒫ℝ(R)`): `PrincipalLeftIdealCat.properConeMulEquiv`,
  `PrincipalLeftIdealCat.rhoCone_osum_maxImg`, `PrincipalLeftIdealCat.properConeRingEquiv`,
  `PrincipalRightIdealCat.properConeMulEquivOp`, `PrincipalRightIdealCat.lamCone_osum_maxImg`,
  `PrincipalRightIdealCat.properConeRingEquivOp`.
- Line 443 (iterated ideal categories and rings of cones):
  `rrProperCategory_iteratedLeft`, `rrProperCategory_iteratedRight`, `iteratedLeftRingEquiv`,
  `iteratedRightRingEquiv`.
-/

public section

namespace Papers.arxiv_1908_05074

open CategoryTheory

universe u

/-! ### `RRProperCategory` characterization of principal ideal categories -/

section RRProperIdealCategories

namespace PrincipalLeftIdealCat

/-- Over a von Neumann regular ring `R`, the lattice `PrincipalLeftIdealCat R` is relatively
complemented. -/
theorem isRelativelyComplemented {R : Type u} [Ring R] [Ring.IsVonNeumannRegular R] :
    IsRelativelyComplemented (PrincipalLeftIdealCat R) :=
  fun _ _ _ hAX hXB ↦ exists_relCompl hAX hXB

/-- Over a semisimple ring `R`, `PrincipalLeftIdealCat R` satisfies the ascending chain condition
(`WellFoundedGT`). -/
theorem wellFoundedGT {R : Type u} [Ring R] [IsSemisimpleRing R] :
    WellFoundedGT (PrincipalLeftIdealCat R) :=
  Subrelation.wf (fun {I J} (h : J < I) ↦
      (lt_iff_le_not_ge.mpr ⟨h.le, h.not_ge⟩ : J.ideal < I.ideal))
    (InvImage.wf ideal (@wellFounded_gt (Ideal R) _ inferInstance))

/-- Over a semisimple ring `R`, `PrincipalLeftIdealCat R` is an `RR`-proper category. -/
instance instRRProperCategory {R : Type u} [Ring R] [IsSemisimpleRing R] :
    RRProperCategory (PrincipalLeftIdealCat R) where
  rel_complemented := isRelativelyComplemented
  exists_maximal_of_bddAbove S hS _ :=
    WellFoundedGT.exists_maximal wellFoundedGT S hS

end PrincipalLeftIdealCat

namespace PrincipalRightIdealCat

/-- Over a von Neumann regular ring `R`, the lattice `PrincipalRightIdealCat R` is relatively
complemented. -/
theorem isRelativelyComplemented {R : Type u} [Ring R] [Ring.IsVonNeumannRegular R] :
    IsRelativelyComplemented (PrincipalRightIdealCat R) :=
  fun _ _ _ hAX hXB ↦ exists_relCompl hAX hXB

/-- Over a semisimple ring `R`, `PrincipalRightIdealCat R` satisfies the ascending chain condition
(`WellFoundedGT`), via Artinianity and `PrincipalLeftIdealCat.rightAnnihilatorOrderIso`. -/
theorem wellFoundedGT {R : Type u} [Ring R] [IsSemisimpleRing R] :
    WellFoundedGT (PrincipalRightIdealCat R) := by
  have hltIdeal : WellFoundedLT (Ideal R) := inferInstance
  have hltLeft : WellFoundedLT (PrincipalLeftIdealCat R) :=
    Subrelation.wf (fun {I J} (h : I < J) ↦
        (lt_iff_le_not_ge.mpr ⟨h.le, h.not_ge⟩ : I.ideal < J.ideal))
      (InvImage.wf PrincipalLeftIdealCat.ideal (@wellFounded_lt (Ideal R) _ hltIdeal))
  refine Subrelation.wf (fun {I J} (h : J < I) ↦ ?_)
    (InvImage.wf (fun X : PrincipalRightIdealCat R ↦
      PrincipalLeftIdealCat.rightAnnihilatorOrderIso.symm (OrderDual.toDual X))
      (@wellFounded_lt (PrincipalLeftIdealCat R) _ hltLeft))
  exact PrincipalLeftIdealCat.rightAnnihilatorOrderIso.symm.lt_iff_lt.mpr
    (OrderDual.toDual_lt_toDual.mpr h)

/-- Over a semisimple ring `R`, `PrincipalRightIdealCat R` is an `RR`-proper category. -/
instance instRRProperCategory {R : Type u} [Ring R] [IsSemisimpleRing R] :
    RRProperCategory (PrincipalRightIdealCat R) where
  rel_complemented := isRelativelyComplemented
  exists_maximal_of_bddAbove S hS _ :=
    WellFoundedGT.exists_maximal wellFoundedGT S hS

end PrincipalRightIdealCat

private lemma partialSums_spec {R : Type u} [Ring R] (e : ℕ → R)
    (he : Ring.IsOrthogonalIdempotentSeq e) :
    let q : ℕ → R := fun n ↦ ∑ i ∈ Finset.range n, e i
    ∀ n : ℕ, IsIdempotentElem (q n) ∧ q n * e n = 0 ∧ e n * q n = 0 ∧
      q n * q (n + 1) = q n ∧ q (n + 1) * q n = q n ∧ q (n + 1) * e n = e n ∧
      e n * q (n + 1) = e n := by
  intro q n
  have hqe : ∀ m : ℕ, q m * e m = 0 ∧ e m * q m = 0 := fun m ↦ by
    refine ⟨?_, ?_⟩
    · dsimp [q]; rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun i hi ↦ he.mul_eq_zero (Finset.mem_range.mp hi).ne
    · dsimp [q]; rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun i hi ↦ he.mul_eq_zero (Finset.mem_range.mp hi).ne'
  have hidem : ∀ m : ℕ, IsIdempotentElem (q m) := fun m ↦ by
    induction m with
    | zero => simp [q, IsIdempotentElem]
    | succ m ih =>
      have hsucc : q (m + 1) = q m + e m := by simp [q, Finset.sum_range_succ]
      rw [IsIdempotentElem, hsucc, add_mul, mul_add, mul_add, ih.eq, (hqe m).1, (hqe m).2,
        (he.isIdempotentElem m).eq, add_zero, zero_add]
  have hsucc : q (n + 1) = q n + e n := by simp [q, Finset.sum_range_succ]
  refine ⟨hidem n, (hqe n).1, (hqe n).2, ?_, ?_, ?_, ?_⟩
  · rw [hsucc, mul_add, (hidem n).eq, (hqe n).1, add_zero]
  · rw [hsucc, add_mul, (hidem n).eq, (hqe n).2, add_zero]
  · rw [hsucc, add_mul, (hqe n).1, zero_add, (he.isIdempotentElem n).eq]
  · rw [hsucc, mul_add, (hqe n).2, zero_add, (he.isIdempotentElem n).eq]

private lemma properCategory_of_partialOrder_eq {C : Type u} [SmallCategory C]
    {po₁ po₂ : PartialOrder C} (hpo : po₁ = po₂)
    (cws : @CategoryWithSubobjects C _ po₂)
    (h : @ProperCategory C _ po₁
      (cast (congrArg (@CategoryWithSubobjects C _) hpo.symm) cws)) :
    @ProperCategory C _ po₂ cws := by
  cases hpo; exact h

/-- Sharp converse for `PrincipalLeftIdealCat R`: if `PrincipalLeftIdealCat R` admits an
`RR`-proper structure for *any* lattice extending its inclusion partial order, then `R` is
semisimple. -/
theorem isSemisimpleRing_of_rrProperCategory_principalLeftIdealCat {R : Type u} [Ring R]
    (instL : Lattice (PrincipalLeftIdealCat R))
    (hpo : instL.toPartialOrder = PrincipalLeftIdealCat.instPartialOrder)
    (hRR : @RRProperCategory (PrincipalLeftIdealCat R) _ _ instL
      (cast (congrArg (@CategoryWithSubobjects (PrincipalLeftIdealCat R) _) hpo.symm)
        PrincipalLeftIdealCat.instCategoryWithSubobjects)) :
    IsSemisimpleRing R := by
  rw [Ring.isSemisimpleRing_iff_isVonNeumannRegular_and_not_exists_isOrthogonalIdempotentSeq]
  refine ⟨?_, ?_⟩
  · exact properCategory_principalLeftIdealCat_iff.mp
      (properCategory_of_partialOrder_eq hpo PrincipalLeftIdealCat.instCategoryWithSubobjects
        hRR.toProperCategory)
  · rintro ⟨e, he⟩
    let q : ℕ → R := fun n ↦ ∑ i ∈ Finset.range n, e i
    let L : ℕ → PrincipalLeftIdealCat R := fun n ↦ PrincipalLeftIdealCat.span (q n)
    have hbdd : @BddAbove (PrincipalLeftIdealCat R) instL.toPartialOrder.toPreorder.toLE
        (Set.range L) := by
      refine ⟨PrincipalLeftIdealCat.span 1, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact show @LE.le _ instL.toPartialOrder.toLE (L n) (PrincipalLeftIdealCat.span 1) from
        hpo ▸ (le_top : L n ≤ ⊤)
    obtain ⟨m, ⟨k, rfl⟩, hm⟩ := @RRProperCategory.exists_maximal_of_bddAbove
      (PrincipalLeftIdealCat R) _ _ instL
      (cast (congrArg (@CategoryWithSubobjects (PrincipalLeftIdealCat R) _) hpo.symm)
        PrincipalLeftIdealCat.instCategoryWithSubobjects)
      hRR (Set.range L) ⟨L 0, 0, rfl⟩ hbdd
    have hspec := partialSums_spec e he k
    have hle_canon : L k ≤ L (k + 1) := by
      rw [PrincipalLeftIdealCat.le_iff_ideal_le, PrincipalLeftIdealCat.span_ideal,
        PrincipalLeftIdealCat.span_ideal, Ideal.span_singleton_le_iff_mem]
      exact Ideal.mem_span_singleton'.mpr ⟨q k, hspec.2.2.2.1⟩
    have hle_L : @LE.le (PrincipalLeftIdealCat R) instL.toPartialOrder.toLE (L k) (L (k + 1)) :=
      hpo ▸ hle_canon
    have hge_canon : L (k + 1) ≤ L k :=
      hpo ▸ hm ⟨k + 1, rfl⟩ hle_L
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp
      ((PrincipalLeftIdealCat.le_iff_ideal_le.mp hge_canon) (Ideal.mem_span_singleton_self _))
    have hek : e k = 0 := by
      calc e k = q (k + 1) * e k := hspec.2.2.2.2.2.1.symm
        _ = (r * q k) * e k := by rw [hr]
        _ = r * (q k * e k) := mul_assoc r (q k) (e k)
        _ = 0 := by rw [hspec.2.1, mul_zero]
    exact he.ne_zero k hek

/-- Sharp converse for `PrincipalRightIdealCat R`: if `PrincipalRightIdealCat R` admits an
`RR`-proper structure for *any* lattice extending its inclusion partial order, then `R` is
semisimple. -/
theorem isSemisimpleRing_of_rrProperCategory_principalRightIdealCat {R : Type u} [Ring R]
    (instL : Lattice (PrincipalRightIdealCat R))
    (hpo : instL.toPartialOrder = PrincipalRightIdealCat.instPartialOrder)
    (hRR : @RRProperCategory (PrincipalRightIdealCat R) _ _ instL
      (cast (congrArg (@CategoryWithSubobjects (PrincipalRightIdealCat R) _) hpo.symm)
        PrincipalRightIdealCat.instCategoryWithSubobjects)) :
    IsSemisimpleRing R := by
  rw [Ring.isSemisimpleRing_iff_isVonNeumannRegular_and_not_exists_isOrthogonalIdempotentSeq]
  refine ⟨?_, ?_⟩
  · exact properCategory_principalRightIdealCat_iff.mp
      (properCategory_of_partialOrder_eq hpo PrincipalRightIdealCat.instCategoryWithSubobjects
        hRR.toProperCategory)
  · rintro ⟨e, he⟩
    let q : ℕ → R := fun n ↦ ∑ i ∈ Finset.range n, e i
    let L : ℕ → PrincipalRightIdealCat R := fun n ↦ PrincipalRightIdealCat.span (q n)
    have hbdd : @BddAbove (PrincipalRightIdealCat R) instL.toPartialOrder.toPreorder.toLE
        (Set.range L) := by
      refine ⟨PrincipalRightIdealCat.span 1, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact show @LE.le _ instL.toPartialOrder.toLE (L n) (PrincipalRightIdealCat.span 1) from
        hpo ▸ (le_top : L n ≤ ⊤)
    obtain ⟨m, ⟨k, rfl⟩, hm⟩ := @RRProperCategory.exists_maximal_of_bddAbove
      (PrincipalRightIdealCat R) _ _ instL
      (cast (congrArg (@CategoryWithSubobjects (PrincipalRightIdealCat R) _) hpo.symm)
        PrincipalRightIdealCat.instCategoryWithSubobjects)
      hRR (Set.range L) ⟨L 0, 0, rfl⟩ hbdd
    have hspec := partialSums_spec e he k
    have hle_canon : L k ≤ L (k + 1) := by
      rw [PrincipalRightIdealCat.le_iff_ideal_le, PrincipalRightIdealCat.span_ideal,
        Submodule.span_singleton_le_iff_mem]
      exact mem_rightSpan_singleton_iff.mpr ⟨q k, hspec.2.2.2.2.1⟩
    have hle_L : @LE.le (PrincipalRightIdealCat R) instL.toPartialOrder.toLE (L k) (L (k + 1)) :=
      hpo ▸ hle_canon
    have hge_canon : L (k + 1) ≤ L k :=
      hpo ▸ hm ⟨k + 1, rfl⟩ hle_L
    obtain ⟨r, hr⟩ := mem_rightSpan_singleton_iff.mp
      ((PrincipalRightIdealCat.le_iff_ideal_le.mp hge_canon) (Submodule.mem_span_singleton_self _))
    have hek : e k = 0 := by
      calc e k = e k * q (k + 1) := hspec.2.2.2.2.2.2.symm
        _ = e k * (q k * r) := by rw [hr]
        _ = (e k * q k) * r := (mul_assoc (e k) (q k) r).symm
        _ = 0 := by rw [hspec.2.2.1, zero_mul]
    exact he.ne_zero k hek

/-- Over a von Neumann regular ring `R`, `PrincipalLeftIdealCat R` is `RR`-proper if and only if
`R` is semisimple. -/
theorem rrProperCategory_principalLeftIdealCat_iff {R : Type u} [Ring R]
    [Ring.IsVonNeumannRegular R] :
    RRProperCategory (PrincipalLeftIdealCat R) ↔ IsSemisimpleRing R :=
  ⟨fun h ↦ isSemisimpleRing_of_rrProperCategory_principalLeftIdealCat
      PrincipalLeftIdealCat.instLattice rfl h,
   fun _ ↦ PrincipalLeftIdealCat.instRRProperCategory⟩

/-- Over a von Neumann regular ring `R`, `PrincipalRightIdealCat R` is `RR`-proper if and only if
`R` is semisimple. -/
theorem rrProperCategory_principalRightIdealCat_iff {R : Type u} [Ring R]
    [Ring.IsVonNeumannRegular R] :
    RRProperCategory (PrincipalRightIdealCat R) ↔ IsSemisimpleRing R :=
  ⟨fun h ↦ isSemisimpleRing_of_rrProperCategory_principalRightIdealCat
      PrincipalRightIdealCat.instLattice rfl h,
   fun _ ↦ PrincipalRightIdealCat.instRRProperCategory⟩

end RRProperIdealCategories

/-! ### Classification of proper cones and ring isomorphisms `𝒫𝕃(R) ≃+* R`, `𝒫ℝ(R) ≃+* Rᵐᵒᵖ` -/

namespace PrincipalLeftIdealCat

section MultiplicativeEquiv

/-- The canonical map `a ↦ rhoCone a` from `R` to `ProperCone (PrincipalLeftIdealCat R)` is
unconditionally injective. -/
theorem rhoCone_injective {R : Type u} [Ring R] :
    Function.Injective (rhoCone (R := R)) := by
  intro a b h
  have hv := congrArg (fun γ : ProperCone (PrincipalLeftIdealCat R) ↦
    (Hom.toFun (γ.component ⊤) ⟨1, top_ideal (R := R) ▸ Submodule.mem_top⟩ : R)) h
  simpa using hv

/-- Over a von Neumann regular ring `R`, every proper cone in `PrincipalLeftIdealCat R` is of the
form `rhoCone a` for some `a : R`. -/
theorem exists_eq_rhoCone {R : Type u} [Ring R] [Ring.IsVonNeumannRegular R]
    (γ : ProperCone (PrincipalLeftIdealCat R)) : ∃ a : R, γ = rhoCone a := by
  obtain ⟨c, _⟩ := γ.exists_epi
  have hepi_top : Epi (γ.component ⊤) := by
    have hcomp : incl (le_top : c ≤ ⊤) ≫ γ.component ⊤ = γ.component c := γ.incl_comp le_top
    have _ : Epi (incl (le_top : c ≤ ⊤) ≫ γ.component ⊤) :=
      hcomp.symm ▸ ‹Epi (γ.component c)›
    exact epi_of_epi (incl (le_top : c ≤ ⊤)) (γ.component ⊤)
  obtain ⟨b, hb⟩ := surjective_span γ.vertex
  let f : span (1 : R) ⟶ span b := eqToHom top_eq_span_one.symm ≫ γ.component ⊤ ≫ eqToHom hb.symm
  obtain ⟨s, hs, hf⟩ := exists_eq_rho f
  have hepi_rho : Epi (rho 1 s b hs) := by
    rw [← hf]
    exact epi_comp (eqToHom top_eq_span_one.symm) (γ.component ⊤ ≫ eqToHom hb.symm)
  have hL : Semigroup.GreenL (1 * s) b := (epi_rho_iff_greenL hs).mp hepi_rho
  have hv_span : span b = span s := by
    rw [one_mul] at hL
    exact (span_eq_span_iff_greenL.mpr hL).symm
  have hv : γ.vertex = (rhoCone s).vertex := hb.symm.trans hv_span
  refine ⟨s, ProperCone.ext_of_vertex_eq hv fun I ↦ hom_ext fun x ↦ ?_⟩
  have htop_val : ∀ y : (⊤ : PrincipalLeftIdealCat R).ideal,
      (Hom.toFun (γ.component ⊤) y : R) = (y : R) * s := by
    intro y
    let y' : (span (1 : R)).ideal :=
      ⟨(y : R), Ideal.mem_span_singleton'.mpr ⟨(y : R), mul_one (y : R)⟩⟩
    have hy : (eqToHom top_eq_span_one.symm).toFun y' = y :=
      Subtype.ext (eqToHom_toFun_val top_eq_span_one.symm y')
    have h1 := congrArg (fun k : span 1 ⟶ span b ↦ (Hom.toFun k y' : R)) hf
    simp only [f, comp_toFun_val, eqToHom_toFun_val, rho_val] at h1
    rw [hy] at h1
    exact h1
  have hI : γ.component I = incl (le_top : I ≤ ⊤) ≫ γ.component ⊤ := (γ.incl_comp le_top).symm
  rw [comp_toFun_val, eqToHom_toFun_val, rhoCone_component_val, hI, comp_toFun_val, htop_val,
    incl_val]

/-- Over a von Neumann regular ring `R`, `rhoCone : R → ProperCone (PrincipalLeftIdealCat R)` is
surjective. -/
theorem rhoCone_surjective {R : Type u} [Ring R] [Ring.IsVonNeumannRegular R] :
    Function.Surjective (rhoCone (R := R)) :=
  fun γ ↦ let ⟨a, ha⟩ := exists_eq_rhoCone γ; ⟨a, ha.symm⟩

/-- `rhoCone (1 : R)` is the multiplicative identity `1` in
`ProperCone (PrincipalLeftIdealCat R)`. -/
theorem rhoCone_one {R : Type u} [Ring R] :
    rhoCone (1 : R) = (1 : ProperCone (PrincipalLeftIdealCat R)) := by
  have hv : (rhoCone (1 : R)).vertex = (1 : ProperCone (PrincipalLeftIdealCat R)).vertex :=
    top_eq_span_one.symm
  refine ProperCone.ext_of_vertex_eq hv fun I ↦ hom_ext fun x ↦ ?_
  rw [comp_toFun_val, eqToHom_toFun_val, rhoCone_component_val, ProperCone.one_component, incl_val,
    mul_one]

/-- Over a von Neumann regular ring `R`, `rhoCone` preserves multiplication:
`rhoCone (a * b) = rhoCone a * rhoCone b`. -/
theorem rhoCone_mul {R : Type u} [Ring R] [Ring.IsVonNeumannRegular R] (a b : R) :
    rhoCone (a * b) = rhoCone a * rhoCone b := by
  have hmem : a * b ∈ Ideal.span ({b} : Set R) := Ideal.mem_span_singleton'.mpr ⟨a, rfl⟩
  have hle : span (a * b) ≤ (rhoCone b).vertex :=
    (Ideal.span_singleton_le_iff_mem _).mpr hmem
  have hEpi : Epi (rho a b (a * b) (Ideal.mem_span_singleton_self (a * b))) :=
    epi_rho_of_greenL (Ideal.mem_span_singleton_self (a * b)) (Semigroup.GreenL.refl _)
  have hfac : IsCanonicalFactorization ((rhoCone b).component (span a)) hle
      (rho a b (a * b) (Ideal.mem_span_singleton_self (a * b))) :=
    ⟨hEpi, hom_ext fun _ ↦ rfl⟩
  have hv : (rhoCone (a * b)).vertex = (rhoCone a * rhoCone b).vertex :=
    (img_eq_of_isCanonicalFactorization hfac).symm
  refine ProperCone.ext_of_vertex_eq hv fun I ↦ hom_ext fun x ↦ ?_
  have hepi := epiPart_eq_of_isCanonicalFactorization hfac
  have hval : ∀ y : (span a).ideal,
      (Hom.toFun (epiPart ((rhoCone b).component (span a))) y : R) = (y : R) * b := fun y ↦ by
    rw [hepi, comp_toFun_val, eqToHom_toFun_val, rho_val]
  calc (Hom.toFun ((rhoCone (a * b)).component I ≫ eqToHom hv) x : R)
      = (x : R) * (a * b) := by rw [comp_toFun_val, eqToHom_toFun_val, rhoCone_component_val]
    _ = ((x : R) * a) * b := (mul_assoc (x : R) a b).symm
    _ = (Hom.toFun (epiPart ((rhoCone b).component (span a)))
          ⟨(x : R) * a, Ideal.mem_span_singleton'.mpr ⟨(x : R), rfl⟩⟩ : R) :=
        (hval ⟨(x : R) * a, Ideal.mem_span_singleton'.mpr ⟨(x : R), rfl⟩⟩).symm
    _ = (Hom.toFun ((rhoCone a * rhoCone b).component I) x : R) := rfl

/-- Over a von Neumann regular ring `R`, evaluating a proper cone at `⊤` (`⟨1, _⟩`) gives a
multiplicative isomorphism `ProperCone (PrincipalLeftIdealCat R) ≃* R` inverse to `rhoCone`. -/
noncomputable def properConeMulEquiv {R : Type u} [Ring R] [Ring.IsVonNeumannRegular R] :
    ProperCone (PrincipalLeftIdealCat R) ≃* R where
  toFun γ := (Hom.toFun (γ.component ⊤) ⟨1, top_ideal (R := R) ▸ Submodule.mem_top⟩ : R)
  invFun := rhoCone
  left_inv γ := by
    obtain ⟨a, rfl⟩ := exists_eq_rhoCone γ
    change rhoCone (1 * a) = rhoCone a
    rw [one_mul]
  right_inv a := one_mul a
  map_mul' γ δ := by
    obtain ⟨a, rfl⟩ := exists_eq_rhoCone γ
    obtain ⟨b, rfl⟩ := exists_eq_rhoCone δ
    rw [← rhoCone_mul]
    change (1 : R) * (a * b) = (1 * a) * (1 * b)
    simp

@[simp, grind =]
theorem properConeMulEquiv_apply {R : Type u} [Ring R] [Ring.IsVonNeumannRegular R]
    (γ : ProperCone (PrincipalLeftIdealCat R)) :
    properConeMulEquiv γ =
      (Hom.toFun (γ.component ⊤) ⟨1, top_ideal (R := R) ▸ Submodule.mem_top⟩ : R) := by
  rfl

@[simp, grind =]
theorem properConeMulEquiv_symm_apply {R : Type u} [Ring R] [Ring.IsVonNeumannRegular R] (a : R) :
    properConeMulEquiv.symm a = rhoCone a := by
  rfl

end MultiplicativeEquiv

section RingEquiv

/-- Over a semisimple ring `R`, `rhoCone (0 : R)` equals
`0 : ProperCone (PrincipalLeftIdealCat R)`. -/
theorem rhoCone_zero {R : Type u} [Ring R] [IsSemisimpleRing R] :
    rhoCone (0 : R) = (0 : ProperCone (PrincipalLeftIdealCat R)) := by
  have hv : (rhoCone (0 : R)).vertex = (0 : ProperCone (PrincipalLeftIdealCat R)).vertex :=
    eq_zeroObj_of_isZero isZero_bot
  refine ProperCone.ext_of_vertex_eq hv fun I ↦ hom_ext fun x ↦ ?_
  rw [comp_toFun_val, eqToHom_toFun_val, rhoCone_component_val, ProperCone.zero_component,
    zero_toFun_val, mul_zero]

private lemma rhoCone_osum_component_val {R : Type u} [Ring R] [IsSemisimpleRing R]
    (a b : R) (I : PrincipalLeftIdealCat R) (x : I.ideal) :
    (Hom.toFun (((rhoCone a).osum (rhoCone b)).component I) x : R) = (x : R) * (a + b) := by
  rw [ProperCone.osum_component, add_toFun_val, comp_toFun_val, comp_toFun_val,
    incl_val, incl_val, rhoCone_component_val, rhoCone_component_val, mul_add]

/-- The maximum component image of the cone direct sum `(rhoCone a).osum (rhoCone b)` is
`span (a + b)`. -/
theorem rhoCone_osum_maxImg {R : Type u} [Ring R] [IsSemisimpleRing R] (a b : R) :
    ((rhoCone a).osum (rhoCone b)).maxImg = span (a + b) := by
  let ξ := (rhoCone a).osum (rhoCone b)
  have himg_span : ∀ c : R, img (ξ.component (span c)) = span (c * (a + b)) := fun c ↦ by
    have hmem : c * (a + b) ∈ (span a ⊔ span b).ideal := by
      let hc := (ξ.component (span c)).toFun ⟨c, Ideal.mem_span_singleton_self c⟩
      have hval : (hc : R) = c * (a + b) :=
        rhoCone_osum_component_val a b (span c) ⟨c, Ideal.mem_span_singleton_self c⟩
      exact hval ▸ hc.2
    have hle : span (c * (a + b)) ≤ ξ.vertex :=
      (Ideal.span_singleton_le_iff_mem _).mpr hmem
    let q : span c ⟶ span (c * (a + b)) :=
      rho c (a + b) (c * (a + b)) (Ideal.mem_span_singleton_self _)
    have hEpi : Epi q :=
      epi_rho_of_greenL (Ideal.mem_span_singleton_self _) (Semigroup.GreenL.refl _)
    have hfac : q ≫ incl hle = ξ.component (span c) := hom_ext fun x ↦ by
      change (x : R) * (a + b) = _
      exact (rhoCone_osum_component_val a b (span c) x).symm
    exact img_eq_of_isCanonicalFactorization ⟨hEpi, hfac⟩
  refine Cone.maxImg_eq_of_img_le (fun I ↦ ?_) ⟨span 1, ?_⟩
  · obtain ⟨c, rfl⟩ := surjective_span I
    rw [himg_span c, le_iff_ideal_le, span_ideal, span_ideal, Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_span_singleton'.mpr ⟨c, rfl⟩
  · rw [himg_span 1, one_mul]

/-- Over a semisimple ring `R`, `rhoCone` preserves addition:
`rhoCone (a + b) = rhoCone a + rhoCone b`. -/
theorem rhoCone_add {R : Type u} [Ring R] [IsSemisimpleRing R] (a b : R) :
    rhoCone (a + b) = rhoCone a + rhoCone b := by
  let ξ := (rhoCone a).osum (rhoCone b)
  have hv : (rhoCone (a + b)).vertex = (rhoCone a + rhoCone b).vertex :=
    (rhoCone_osum_maxImg a b).symm
  refine ProperCone.ext_of_vertex_eq hv fun I ↦ hom_ext fun x ↦ ?_
  have hcomp : (rhoCone a + rhoCone b).component I ≫ incl ξ.maxImg_le_vertex = ξ.component I :=
    ProperCone.add_component_comp_incl (rhoCone a) (rhoCone b) I
  change (Hom.toFun ((rhoCone (a + b)).component I ≫ eqToHom hv) x : R) =
    (Hom.toFun ((rhoCone a + rhoCone b).component I) x : R)
  rw [comp_toFun_val, eqToHom_toFun_val, rhoCone_component_val]
  calc (x : R) * (a + b) = (Hom.toFun (ξ.component I) x : R) :=
        (rhoCone_osum_component_val a b I x).symm
    _ = (Hom.toFun ((rhoCone a + rhoCone b).component I ≫ incl ξ.maxImg_le_vertex) x : R) := by
        rw [hcomp]
    _ = (Hom.toFun ((rhoCone a + rhoCone b).component I) x : R) := by
        rw [comp_toFun_val]; rfl

/-- Over a semisimple ring `R`, evaluating at `⊤` yields a ring isomorphism
`ProperCone (PrincipalLeftIdealCat R) ≃+* R` inverse to `rhoCone`. -/
noncomputable def properConeRingEquiv {R : Type u} [Ring R] [IsSemisimpleRing R] :
    ProperCone (PrincipalLeftIdealCat R) ≃+* R where
  __ := properConeMulEquiv
  map_add' γ δ := by
    obtain ⟨a, rfl⟩ := exists_eq_rhoCone γ
    obtain ⟨b, rfl⟩ := exists_eq_rhoCone δ
    rw [← rhoCone_add]
    change properConeMulEquiv (rhoCone (a + b)) =
      properConeMulEquiv (rhoCone a) + properConeMulEquiv (rhoCone b)
    simp only [properConeMulEquiv_apply, rhoCone_component_val, one_mul]

@[simp, grind =]
theorem properConeRingEquiv_apply {R : Type u} [Ring R] [IsSemisimpleRing R]
    (γ : ProperCone (PrincipalLeftIdealCat R)) :
    properConeRingEquiv γ =
      (Hom.toFun (γ.component ⊤) ⟨1, top_ideal (R := R) ▸ Submodule.mem_top⟩ : R) := by
  rfl

@[simp, grind =]
theorem properConeRingEquiv_symm_apply {R : Type u} [Ring R] [IsSemisimpleRing R] (a : R) :
    properConeRingEquiv.symm a = rhoCone a := by
  rfl

end RingEquiv

end PrincipalLeftIdealCat

namespace PrincipalRightIdealCat

private lemma right_top_eq_span_one {R : Type u} [Ring R] :
    (⊤ : PrincipalRightIdealCat R) = span 1 :=
  rfl

private lemma right_zero_toFun_val {R : Type u} [Ring R] (I J : PrincipalRightIdealCat R)
    (x : I.ideal) : (Hom.toFun (0 : I ⟶ J) x : R) = 0 :=
  rfl

private lemma right_add_toFun_val {R : Type u} [Ring R] {I J : PrincipalRightIdealCat R}
    (f g : I ⟶ J) (x : I.ideal) :
    (Hom.toFun (f + g) x : R) = (Hom.toFun f x : R) + (Hom.toFun g x : R) :=
  rfl

section MultiplicativeEquiv

/-- The canonical map `a ↦ lamCone a` from `R` to `ProperCone (PrincipalRightIdealCat R)` is
unconditionally injective. -/
theorem lamCone_injective {R : Type u} [Ring R] :
    Function.Injective (lamCone (R := R)) := by
  intro a b h
  have hv := congrArg (fun γ : ProperCone (PrincipalRightIdealCat R) ↦
    (Hom.toFun (γ.component ⊤) ⟨1, top_ideal (R := R) ▸ Submodule.mem_top⟩ : R)) h
  simpa using hv

/-- Over a von Neumann regular ring `R`, every proper cone in `PrincipalRightIdealCat R` is of the
form `lamCone a` for some `a : R`. -/
theorem exists_eq_lamCone {R : Type u} [Ring R] [Ring.IsVonNeumannRegular R]
    (γ : ProperCone (PrincipalRightIdealCat R)) : ∃ a : R, γ = lamCone a := by
  obtain ⟨c, _⟩ := γ.exists_epi
  have hepi_top : Epi (γ.component ⊤) := by
    have hcomp : incl (le_top : c ≤ ⊤) ≫ γ.component ⊤ = γ.component c := γ.incl_comp le_top
    have _ : Epi (incl (le_top : c ≤ ⊤) ≫ γ.component ⊤) :=
      hcomp.symm ▸ ‹Epi (γ.component c)›
    exact epi_of_epi (incl (le_top : c ≤ ⊤)) (γ.component ⊤)
  obtain ⟨b, hb⟩ := surjective_span γ.vertex
  have htop : (⊤ : PrincipalRightIdealCat R) = span 1 := right_top_eq_span_one
  let f : span (1 : R) ⟶ span b := eqToHom htop.symm ≫ γ.component ⊤ ≫ eqToHom hb.symm
  obtain ⟨s, hs, hf⟩ := exists_eq_lam f
  have hepi_lam : Epi (lam 1 s b hs) := by
    rw [← hf]
    exact epi_comp (eqToHom htop.symm) (γ.component ⊤ ≫ eqToHom hb.symm)
  have hR : Semigroup.GreenR (s * 1) b := (epi_lam_iff_greenR hs).mp hepi_lam
  have hv_span : span b = span s := by
    rw [mul_one] at hR
    exact (span_eq_span_iff_greenR.mpr hR).symm
  have hv : γ.vertex = (lamCone s).vertex := hb.symm.trans hv_span
  refine ⟨s, ProperCone.ext_of_vertex_eq hv fun I ↦ hom_ext fun x ↦ ?_⟩
  have htop_val : ∀ y : (⊤ : PrincipalRightIdealCat R).ideal,
      (Hom.toFun (γ.component ⊤) y : R) = s * (y : R) := by
    intro y
    let y' : (span (1 : R)).ideal :=
      ⟨(y : R), mem_rightSpan_singleton_iff.mpr ⟨(y : R), one_mul (y : R)⟩⟩
    have hy : (eqToHom htop.symm).toFun y' = y :=
      Subtype.ext (eqToHom_toFun_val htop.symm y')
    have h1 := congrArg (fun k : span 1 ⟶ span b ↦ (Hom.toFun k y' : R)) hf
    simp only [f, comp_toFun_val, eqToHom_toFun_val, lam_val] at h1
    rw [hy] at h1
    exact h1
  have hI : γ.component I = incl (le_top : I ≤ ⊤) ≫ γ.component ⊤ := (γ.incl_comp le_top).symm
  rw [comp_toFun_val, eqToHom_toFun_val, lamCone_component_val, hI, comp_toFun_val, htop_val,
    incl_val]

/-- Over a von Neumann regular ring `R`, `lamCone : R → ProperCone (PrincipalRightIdealCat R)` is
surjective. -/
theorem lamCone_surjective {R : Type u} [Ring R] [Ring.IsVonNeumannRegular R] :
    Function.Surjective (lamCone (R := R)) :=
  fun γ ↦ let ⟨a, ha⟩ := exists_eq_lamCone γ; ⟨a, ha.symm⟩

/-- `lamCone (1 : R)` is the multiplicative identity `1` in
`ProperCone (PrincipalRightIdealCat R)`. -/
theorem lamCone_one {R : Type u} [Ring R] :
    lamCone (1 : R) = (1 : ProperCone (PrincipalRightIdealCat R)) := by
  have hv : (lamCone (1 : R)).vertex = (1 : ProperCone (PrincipalRightIdealCat R)).vertex :=
    right_top_eq_span_one.symm
  refine ProperCone.ext_of_vertex_eq hv fun I ↦ hom_ext fun x ↦ ?_
  rw [comp_toFun_val, eqToHom_toFun_val, lamCone_component_val, ProperCone.one_component, incl_val,
    one_mul]

/-- Over a von Neumann regular ring `R`, `lamCone` reverses multiplication:
`lamCone (b * a) = lamCone a * lamCone b`. -/
theorem lamCone_mul {R : Type u} [Ring R] [Ring.IsVonNeumannRegular R] (a b : R) :
    lamCone (b * a) = lamCone a * lamCone b := by
  have hmem : b * a ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R) :=
    mem_rightSpan_singleton_iff.mpr ⟨a, rfl⟩
  have hle : span (b * a) ≤ (lamCone b).vertex :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hmem
  have hEpi : Epi (lam a b (b * a) (Submodule.mem_span_singleton_self (b * a))) :=
    epi_lam_of_greenR (Submodule.mem_span_singleton_self (b * a)) (Semigroup.GreenR.refl _)
  have hfac : IsCanonicalFactorization ((lamCone b).component (span a)) hle
      (lam a b (b * a) (Submodule.mem_span_singleton_self (b * a))) :=
    ⟨hEpi, hom_ext fun _ ↦ rfl⟩
  have hv : (lamCone (b * a)).vertex = (lamCone a * lamCone b).vertex :=
    (img_eq_of_isCanonicalFactorization hfac).symm
  refine ProperCone.ext_of_vertex_eq hv fun I ↦ hom_ext fun x ↦ ?_
  have hepi := epiPart_eq_of_isCanonicalFactorization hfac
  have hval : ∀ y : (span a).ideal,
      (Hom.toFun (epiPart ((lamCone b).component (span a))) y : R) = b * (y : R) := fun y ↦ by
    rw [hepi, comp_toFun_val, eqToHom_toFun_val, lam_val]
  calc (Hom.toFun ((lamCone (b * a)).component I ≫ eqToHom hv) x : R)
      = (b * a) * (x : R) := by rw [comp_toFun_val, eqToHom_toFun_val, lamCone_component_val]
    _ = b * (a * (x : R)) := mul_assoc b a (x : R)
    _ = (Hom.toFun (epiPart ((lamCone b).component (span a)))
          ⟨a * (x : R), mem_rightSpan_singleton_iff.mpr ⟨(x : R), rfl⟩⟩ : R) :=
        (hval ⟨a * (x : R), mem_rightSpan_singleton_iff.mpr ⟨(x : R), rfl⟩⟩).symm
    _ = (Hom.toFun ((lamCone a * lamCone b).component I) x : R) := rfl

/-- Over a von Neumann regular ring `R`, evaluating at `⊤` (`⟨1, _⟩`) in `Rᵐᵒᵖ` gives a
multiplicative equivalence `ProperCone (PrincipalRightIdealCat R) ≃* Rᵐᵒᵖ`. -/
noncomputable def properConeMulEquivOp {R : Type u} [Ring R] [Ring.IsVonNeumannRegular R] :
    ProperCone (PrincipalRightIdealCat R) ≃* Rᵐᵒᵖ where
  toFun γ :=
    MulOpposite.op (Hom.toFun (γ.component ⊤) ⟨1, top_ideal (R := R) ▸ Submodule.mem_top⟩ : R)
  invFun a := lamCone a.unop
  left_inv γ := by
    obtain ⟨a, rfl⟩ := exists_eq_lamCone γ
    change lamCone (a * 1) = lamCone a
    rw [mul_one]
  right_inv a := MulOpposite.unop_injective (mul_one a.unop)
  map_mul' γ δ := by
    obtain ⟨a, rfl⟩ := exists_eq_lamCone γ
    obtain ⟨b, rfl⟩ := exists_eq_lamCone δ
    rw [← lamCone_mul]
    change MulOpposite.op ((b * a) * 1) =
      MulOpposite.op (a * 1) * MulOpposite.op (b * 1)
    simp

@[simp, grind =]
theorem properConeMulEquivOp_apply {R : Type u} [Ring R] [Ring.IsVonNeumannRegular R]
    (γ : ProperCone (PrincipalRightIdealCat R)) :
    properConeMulEquivOp γ =
      MulOpposite.op (Hom.toFun (γ.component ⊤) ⟨1, top_ideal (R := R) ▸ Submodule.mem_top⟩ : R) :=
  by rfl

@[simp, grind =]
theorem properConeMulEquivOp_symm_apply {R : Type u} [Ring R] [Ring.IsVonNeumannRegular R]
    (a : Rᵐᵒᵖ) :
    properConeMulEquivOp.symm a = lamCone a.unop := by
  rfl

end MultiplicativeEquiv

section RingEquiv

/-- Over a semisimple ring `R`, `lamCone (0 : R)` equals
`0 : ProperCone (PrincipalRightIdealCat R)`. -/
theorem lamCone_zero {R : Type u} [Ring R] [IsSemisimpleRing R] :
    lamCone (0 : R) = (0 : ProperCone (PrincipalRightIdealCat R)) := by
  have hv : (lamCone (0 : R)).vertex = (0 : ProperCone (PrincipalRightIdealCat R)).vertex :=
    eq_zeroObj_of_isZero isZero_bot
  refine ProperCone.ext_of_vertex_eq hv fun I ↦ hom_ext fun x ↦ ?_
  rw [comp_toFun_val, eqToHom_toFun_val, lamCone_component_val, ProperCone.zero_component,
    right_zero_toFun_val, zero_mul]

private lemma lamCone_osum_component_val {R : Type u} [Ring R] [IsSemisimpleRing R]
    (a b : R) (I : PrincipalRightIdealCat R) (x : I.ideal) :
    (Hom.toFun (((lamCone a).osum (lamCone b)).component I) x : R) = (a + b) * (x : R) := by
  rw [ProperCone.osum_component, right_add_toFun_val, comp_toFun_val, comp_toFun_val,
    incl_val, incl_val, lamCone_component_val, lamCone_component_val, add_mul]

/-- The maximum component image of the cone direct sum `(lamCone a).osum (lamCone b)` is
`span (a + b)`. -/
theorem lamCone_osum_maxImg {R : Type u} [Ring R] [IsSemisimpleRing R] (a b : R) :
    ((lamCone a).osum (lamCone b)).maxImg = span (a + b) := by
  let ξ := (lamCone a).osum (lamCone b)
  have himg_span : ∀ c : R, img (ξ.component (span c)) = span ((a + b) * c) := fun c ↦ by
    have hmem : (a + b) * c ∈ (span a ⊔ span b).ideal := by
      let hc := (ξ.component (span c)).toFun ⟨c, Submodule.mem_span_singleton_self c⟩
      have hval : (hc : R) = (a + b) * c :=
        lamCone_osum_component_val a b (span c) ⟨c, Submodule.mem_span_singleton_self c⟩
      exact hval ▸ hc.2
    have hle : span ((a + b) * c) ≤ ξ.vertex :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr hmem
    let q : span c ⟶ span ((a + b) * c) :=
      lam c (a + b) ((a + b) * c) (Submodule.mem_span_singleton_self _)
    have hEpi : Epi q := epi_lam_of_greenR (Submodule.mem_span_singleton_self _)
      (Semigroup.GreenR.refl _)
    have hfac : q ≫ incl hle = ξ.component (span c) := hom_ext fun x ↦ by
      change (a + b) * (x : R) = _
      exact (lamCone_osum_component_val a b (span c) x).symm
    exact img_eq_of_isCanonicalFactorization ⟨hEpi, hfac⟩
  refine Cone.maxImg_eq_of_img_le (fun I ↦ ?_) ⟨span 1, ?_⟩
  · obtain ⟨c, rfl⟩ := surjective_span I
    rw [himg_span c, le_iff_ideal_le, span_ideal, span_ideal, Submodule.span_singleton_le_iff_mem]
    exact mem_rightSpan_singleton_iff.mpr ⟨c, rfl⟩
  · rw [himg_span 1, mul_one]

/-- Over a semisimple ring `R`, `lamCone` preserves addition:
`lamCone (a + b) = lamCone a + lamCone b`. -/
theorem lamCone_add {R : Type u} [Ring R] [IsSemisimpleRing R] (a b : R) :
    lamCone (a + b) = lamCone a + lamCone b := by
  let ξ := (lamCone a).osum (lamCone b)
  have hv : (lamCone (a + b)).vertex = (lamCone a + lamCone b).vertex :=
    (lamCone_osum_maxImg a b).symm
  refine ProperCone.ext_of_vertex_eq hv fun I ↦ hom_ext fun x ↦ ?_
  have hcomp : (lamCone a + lamCone b).component I ≫ incl ξ.maxImg_le_vertex = ξ.component I :=
    ProperCone.add_component_comp_incl (lamCone a) (lamCone b) I
  change (Hom.toFun ((lamCone (a + b)).component I ≫ eqToHom hv) x : R) =
    (Hom.toFun ((lamCone a + lamCone b).component I) x : R)
  rw [comp_toFun_val, eqToHom_toFun_val, lamCone_component_val]
  calc (a + b) * (x : R) = (Hom.toFun (ξ.component I) x : R) :=
        (lamCone_osum_component_val a b I x).symm
    _ = (Hom.toFun ((lamCone a + lamCone b).component I ≫ incl ξ.maxImg_le_vertex) x : R) := by
        rw [hcomp]
    _ = (Hom.toFun ((lamCone a + lamCone b).component I) x : R) := by
        rw [comp_toFun_val]; rfl

/-- Over a semisimple ring `R`, evaluating at `⊤` yields a ring isomorphism
`ProperCone (PrincipalRightIdealCat R) ≃+* Rᵐᵒᵖ` with inverse `a ↦ lamCone a.unop`. -/
noncomputable def properConeRingEquivOp {R : Type u} [Ring R] [IsSemisimpleRing R] :
    ProperCone (PrincipalRightIdealCat R) ≃+* Rᵐᵒᵖ where
  __ := properConeMulEquivOp
  map_add' γ δ := by
    obtain ⟨a, rfl⟩ := exists_eq_lamCone γ
    obtain ⟨b, rfl⟩ := exists_eq_lamCone δ
    rw [← lamCone_add]
    change properConeMulEquivOp (lamCone (a + b)) =
      properConeMulEquivOp (lamCone a) + properConeMulEquivOp (lamCone b)
    simp only [properConeMulEquivOp_apply, lamCone_component_val, mul_one, MulOpposite.op_add]

@[simp, grind =]
theorem properConeRingEquivOp_apply {R : Type u} [Ring R] [IsSemisimpleRing R]
    (γ : ProperCone (PrincipalRightIdealCat R)) :
    properConeRingEquivOp γ =
      MulOpposite.op (Hom.toFun (γ.component ⊤) ⟨1, top_ideal (R := R) ▸ Submodule.mem_top⟩ : R) :=
  by rfl

@[simp, grind =]
theorem properConeRingEquivOp_symm_apply {R : Type u} [Ring R] [IsSemisimpleRing R] (a : Rᵐᵒᵖ) :
    properConeRingEquivOp.symm a = lamCone a.unop := by
  rfl

end RingEquiv

end PrincipalRightIdealCat

/-! ### Iterated ideal categories and rings of cones (`main.tex:443`) -/

section IteratedCones

/-- For a semisimple ring `R`, the ring of proper cones `ProperCone (PrincipalLeftIdealCat R)` is
semisimple. Declared as a theorem rather than a global instance to prevent typeclass cycles. -/
theorem isSemisimpleRing_properCone_principalLeftIdealCat {R : Type u} [Ring R]
    [IsSemisimpleRing R] :
    IsSemisimpleRing (ProperCone (PrincipalLeftIdealCat R)) :=
  (PrincipalLeftIdealCat.properConeRingEquiv (R := R)).symm.isSemisimpleRing

/-- If `R` is a semisimple ring, then its opposite ring `Rᵐᵒᵖ` is also semisimple. -/
theorem isSemisimpleRing_mulOpposite_of_isSemisimpleRing {R : Type u} [Ring R]
    [IsSemisimpleRing R] : IsSemisimpleRing Rᵐᵒᵖ := by
  rw [Ring.isSemisimpleRing_iff_isVonNeumannRegular_and_not_exists_isOrthogonalIdempotentSeq]
  refine ⟨inferInstance, ?_⟩
  rintro ⟨e, he⟩
  have hR :=
    (Ring.isSemisimpleRing_iff_isVonNeumannRegular_and_not_exists_isOrthogonalIdempotentSeq R).mp
      inferInstance
  refine hR.2 ⟨fun n ↦ (e n).unop, fun n h ↦ he.ne_zero n (MulOpposite.unop_injective h),
    fun n ↦ ?_, fun m n hmn ↦ ?_⟩
  · rw [IsIdempotentElem, ← MulOpposite.unop_mul, (he.isIdempotentElem n).eq]
  · dsimp only
    rw [← MulOpposite.unop_mul, he.mul_eq_zero hmn.symm, MulOpposite.unop_zero]

/-- For a semisimple ring `R`, `ProperCone (PrincipalRightIdealCat R)` is semisimple. Declared as a
theorem rather than a global instance to prevent typeclass cycles. -/
theorem isSemisimpleRing_properCone_principalRightIdealCat {R : Type u} [Ring R]
    [IsSemisimpleRing R] :
    IsSemisimpleRing (ProperCone (PrincipalRightIdealCat R)) :=
  let _ : IsSemisimpleRing Rᵐᵒᵖ := isSemisimpleRing_mulOpposite_of_isSemisimpleRing
  (PrincipalRightIdealCat.properConeRingEquivOp (R := R)).symm.isSemisimpleRing

/-- The iterated principal left ideal category over `ProperCone (PrincipalLeftIdealCat R)` is
`RR`-proper when `R` is semisimple. -/
theorem rrProperCategory_iteratedLeft {R : Type u} [Ring R] [IsSemisimpleRing R] :
    let _ : IsSemisimpleRing (ProperCone (PrincipalLeftIdealCat R)) :=
      isSemisimpleRing_properCone_principalLeftIdealCat
    RRProperCategory (PrincipalLeftIdealCat (ProperCone (PrincipalLeftIdealCat R))) :=
  let _ : IsSemisimpleRing (ProperCone (PrincipalLeftIdealCat R)) :=
    isSemisimpleRing_properCone_principalLeftIdealCat
  PrincipalLeftIdealCat.instRRProperCategory

/-- The iterated principal right ideal category over `ProperCone (PrincipalLeftIdealCat R)` is
`RR`-proper when `R` is semisimple. -/
theorem rrProperCategory_iteratedRight {R : Type u} [Ring R] [IsSemisimpleRing R] :
    let _ : IsSemisimpleRing (ProperCone (PrincipalLeftIdealCat R)) :=
      isSemisimpleRing_properCone_principalLeftIdealCat
    RRProperCategory (PrincipalRightIdealCat (ProperCone (PrincipalLeftIdealCat R))) :=
  let _ : IsSemisimpleRing (ProperCone (PrincipalLeftIdealCat R)) :=
    isSemisimpleRing_properCone_principalLeftIdealCat
  PrincipalRightIdealCat.instRRProperCategory

/-- Iterated ring-of-cones isomorphism
`ProperCone (PrincipalLeftIdealCat (ProperCone (PrincipalLeftIdealCat R))) ≃+* R`. -/
noncomputable def iteratedLeftRingEquiv {R : Type u} [Ring R] [IsSemisimpleRing R] :
    let _ : IsSemisimpleRing (ProperCone (PrincipalLeftIdealCat R)) :=
      isSemisimpleRing_properCone_principalLeftIdealCat
    ProperCone (PrincipalLeftIdealCat (ProperCone (PrincipalLeftIdealCat R))) ≃+* R :=
  let _ : IsSemisimpleRing (ProperCone (PrincipalLeftIdealCat R)) :=
    isSemisimpleRing_properCone_principalLeftIdealCat
  (PrincipalLeftIdealCat.properConeRingEquiv
    (R := ProperCone (PrincipalLeftIdealCat R))).trans
    (PrincipalLeftIdealCat.properConeRingEquiv (R := R))

/-- Iterated dual ring-of-cones isomorphism
`ProperCone (PrincipalRightIdealCat (ProperCone (PrincipalLeftIdealCat R))) ≃+* Rᵐᵒᵖ`. -/
noncomputable def iteratedRightRingEquiv {R : Type u} [Ring R] [IsSemisimpleRing R] :
    let _ : IsSemisimpleRing (ProperCone (PrincipalLeftIdealCat R)) :=
      isSemisimpleRing_properCone_principalLeftIdealCat
    ProperCone (PrincipalRightIdealCat (ProperCone (PrincipalLeftIdealCat R))) ≃+* Rᵐᵒᵖ :=
  let _ : IsSemisimpleRing (ProperCone (PrincipalLeftIdealCat R)) :=
    isSemisimpleRing_properCone_principalLeftIdealCat
  (PrincipalRightIdealCat.properConeRingEquivOp
    (R := ProperCone (PrincipalLeftIdealCat R))).trans
    (RingEquiv.op (PrincipalLeftIdealCat.properConeRingEquiv (R := R)))

end IteratedCones

/-! ### Non-vacuity and noncommutative witness on `Matrix (Fin 2) (Fin 2) (ZMod 2)` -/

section MatrixShowcase

/-- `Matrix (Fin 2) (Fin 2) (ZMod 2)` is a finite noncommutative semisimple ring. -/
theorem isSemisimpleRing_matrix_fin_two_zmod_two :
    IsSemisimpleRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  let _ : Ring.IsVonNeumannRegular (ZMod 2) := ⟨fun x ↦ ⟨1, by revert x; decide⟩⟩
  rw [Ring.isSemisimpleRing_iff_isVonNeumannRegular_and_isNoetherianRing]
  exact ⟨PaperLib.RingTheory.Noncommutative.Matrix.instIsVonNeumannRegular,
    @isNoetherian_of_finite (Matrix (Fin 2) (Fin 2) (ZMod 2)) _ _ _ _ inferInstance⟩

/-- `PrincipalLeftIdealCat (Matrix (Fin 2) (Fin 2) (ZMod 2))` is an `RR`-proper category. -/
theorem rrProperCategory_principalLeftIdealCat_matrix_fin_two_zmod_two :
    let _ : IsSemisimpleRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
      isSemisimpleRing_matrix_fin_two_zmod_two
    RRProperCategory (PrincipalLeftIdealCat (Matrix (Fin 2) (Fin 2) (ZMod 2))) :=
  let _ : IsSemisimpleRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    isSemisimpleRing_matrix_fin_two_zmod_two
  PrincipalLeftIdealCat.instRRProperCategory

/-- `PrincipalRightIdealCat (Matrix (Fin 2) (Fin 2) (ZMod 2))` is an `RR`-proper category. -/
theorem rrProperCategory_principalRightIdealCat_matrix_fin_two_zmod_two :
    let _ : IsSemisimpleRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
      isSemisimpleRing_matrix_fin_two_zmod_two
    RRProperCategory (PrincipalRightIdealCat (Matrix (Fin 2) (Fin 2) (ZMod 2))) :=
  let _ : IsSemisimpleRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    isSemisimpleRing_matrix_fin_two_zmod_two
  PrincipalRightIdealCat.instRRProperCategory

/-- Noncommutativity witness: `ProperCone (PrincipalLeftIdealCat (Matrix (Fin 2) (Fin 2) (ZMod 2)))`
contains noncommuting proper cones. -/
theorem exists_noncomm_properCone_matrix_fin_two_zmod_two :
    ∃ γ δ : ProperCone (PrincipalLeftIdealCat (Matrix (Fin 2) (Fin 2) (ZMod 2))),
      γ * δ ≠ δ * γ := by
  let _ : IsSemisimpleRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    isSemisimpleRing_matrix_fin_two_zmod_two
  let a : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![0, 1], ![0, 0]]
  let b : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![0, 0], ![1, 0]]
  refine ⟨PrincipalLeftIdealCat.rhoCone a, PrincipalLeftIdealCat.rhoCone b, ?_⟩
  rw [← PrincipalLeftIdealCat.rhoCone_mul, ← PrincipalLeftIdealCat.rhoCone_mul]
  intro h
  have hab := PrincipalLeftIdealCat.rhoCone_injective h
  have h00 : (a * b) 0 0 = (b * a) 0 0 := congrArg (fun M ↦ M 0 0) hab
  revert h00
  decide

end MatrixShowcase

end Papers.arxiv_1908_05074

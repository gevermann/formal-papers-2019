module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Iturrioz, "Rough sets and
   three-valued structures", arXiv:1905.09926, https://arxiv.org/abs/1905.09926v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1905_09926.RoughSetAlgebra
public import PaperLib.Order.Lattice.LukasiewiczAlgebra.PrimeFilter
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Rough Sets and Three-Valued Structures — Section 3 (Part 2): Representation Theorem

Formalization of the second half of Section 3 (pp. 599–602) of Luisa Iturrioz,
*"Rough sets and three-valued structures"*, `arXiv:1905.09926v1` (`2019-05-19`, published in
*Logic at Work*, Chapter 33, Physica-Verlag, 1999, pp. 596–603;
`main.tex`, lines 206–305).

## Main declarations

- **Prime-filter chain classes and modal prime-filter lemmas**:
  `Papers.arxiv_1905_09926.eqvClass_chainRel_eq`,
  `Papers.arxiv_1905_09926.primeFilter_mem_of_nabla_mem`,
  `Papers.arxiv_1905_09926.primeFilter_delta_mem_bbrInv`.
- **Stone approximation identities `(1)`–`(6)`**:
  `Papers.arxiv_1905_09926.upperApprox_chainRel_stoneSet_nabla`,
  `Papers.arxiv_1905_09926.upperApprox_chainRel_stoneSet`,
  `Papers.arxiv_1905_09926.lowerApprox_chainRel_stoneSet_delta`,
  `Papers.arxiv_1905_09926.lowerApprox_chainRel_stoneSet`,
  `Papers.arxiv_1905_09926.stoneSet_inv_nabla_eq`,
  `Papers.arxiv_1905_09926.stoneSet_inv_delta_eq`.
- **Theorem 3.2 (Representation Theorem)**:
  `Papers.arxiv_1905_09926.roughRepHom`,
  `Papers.arxiv_1905_09926.roughRepHom_injective`,
  `Papers.arxiv_1905_09926.RoughSetImage`,
  `Papers.arxiv_1905_09926.RoughSetImage.instThreeValuedLukasiewiczAlgebra`,
  `Papers.arxiv_1905_09926.roughSetImageEmbedding`,
  `Papers.arxiv_1905_09926.roughSetImageEmbedding_injective`,
  `Papers.arxiv_1905_09926.roughRepCore`,
  `Papers.arxiv_1905_09926.roughRepCore_bijective`,
  `Papers.arxiv_1905_09926.roughRepEquiv`.
- **Concrete positive and non-surjectivity witnesses**:
  `Papers.arxiv_1905_09926.kleeneThreeChain_primeFilter_dichotomy`,
  `Papers.arxiv_1905_09926.kleeneThreeChain_roughRepHom_bijective`,
  `Papers.arxiv_1905_09926.kleeneThreeChainRoughRepEquiv`,
  `Papers.arxiv_1905_09926.natSet_chainRel_eq`,
  `Papers.arxiv_1905_09926.natSet_roughRepHom_not_surjective`.

## Source correspondence

- `main.tex`, lines 210–215 (prime filters $Ob$, involution
  $g(P) = \neg \sim P$, Kleene comparability, and equivalence relation $R_{Ob}$, building on
  `InvolutionLattice.DeMorganAlgebra.PrimeFilter`, `InvolutionLattice.DeMorganAlgebra.bbrInv`,
  `Order.ThreeValuedLukasiewiczAlgebra.bbrInv_comparable`, and
  `Order.ThreeValuedLukasiewiczAlgebra.chainRel`): `eqvClass_chainRel_eq`.
- `main.tex`, lines 221–225 (**Lemma 3.1**):
  `primeFilter_mem_of_nabla_mem`.
- `main.tex`, lines 230–234 (**Lemma 3.2**):
  `primeFilter_delta_mem_bbrInv`.
- `main.tex`, lines 247–299 (monadic approximation space
  `(Ob, R_{Ob})`, Stone homomorphism `Order.ThreeValuedLukasiewiczAlgebra.stoneHom`, and
  identities `(1)`–`(6)`):
  `upperApprox_chainRel_stoneSet_nabla`, `upperApprox_chainRel_stoneSet`,
  `lowerApprox_chainRel_stoneSet_delta`, `lowerApprox_chainRel_stoneSet`,
  `stoneSet_inv_nabla_eq`, `stoneSet_inv_delta_eq`.
- `main.tex`, lines 243–304 (**Theorem 3.2: Representation
  Theorem**, image subalgebra $B^*$, and isomorphism $h : A \simeq B^*$):
  `roughRepHom`, `roughRepHom_injective`, `RoughSetImage`,
  `RoughSetImage.instThreeValuedLukasiewiczAlgebra`, `roughSetImageEmbedding`,
  `roughSetImageEmbedding_injective`, `roughRepCore`, `roughRepCore_bijective`, `roughRepEquiv`,
  `kleeneThreeChainRoughRepEquiv`, `natSet_roughRepHom_not_surjective`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1905_09926

open Order InvolutionLattice InvolutionLattice.DeMorganAlgebra Order.ThreeValuedLukasiewiczAlgebra
open scoped SetRel

/-! ### Prime-Filter Chains, Białynicki-Birula–Rasiowa Involution, and Lemmas 3.1–3.2 -/

section PrimeFilterLemmas

variable {A : Type*} [ThreeValuedLukasiewiczAlgebra A]

/-- Every equivalence class of `chainRel A` has at most two elements: `|P| = {P, g(P)}`. -/
theorem eqvClass_chainRel_eq (P : PrimeFilter A) :
    eqvClass (chainRel A) P = {P, bbrInv P} := by
  ext Q
  simp only [mem_eqvClass_iff, chainRel_iff_eq_or_eq_bbrInv, Set.mem_insert_iff,
    Set.mem_singleton_iff]

/-- In a three-valued Łukasiewicz algebra, if `g(P) ⊆ P` and `∇ x ∈ P`, then `x ∈ P`. -/
theorem primeFilter_mem_of_nabla_mem {P : PrimeFilter A} (hP : bbrInv P ≤ P) {x : A}
    (hx : nabla x ∈ P) : x ∈ P := by
  by_contra hxnot
  have hinvbbr : inv x ∈ bbrInv P := by
    rw [mem_bbrInv_iff, InvolutionLattice.inv_inv]
    exact hxnot
  have hinvP : inv x ∈ P := hP hinvbbr
  have hmeet : x ⊓ inv x ∈ P := by
    rw [inf_inv_eq_inv_inf_nabla]
    exact P.inf_mem hinvP hx
  exact hxnot (PrimeFilter.inf_mem_iff.mp hmeet).1

/-- In a three-valued Łukasiewicz algebra, if `g(P) ⊆ P` and `x ∈ g(P)`, then `Δ x ∈ g(P)`. -/
theorem primeFilter_delta_mem_bbrInv {P : PrimeFilter A} (hP : bbrInv P ≤ P) {x : A}
    (hx : x ∈ bbrInv P) : delta x ∈ bbrInv P := by
  by_contra hnot
  have htop : delta x ⊔ inv (delta x) ∈ bbrInv P := by
    rw [delta_sup_inv_delta]
    exact (bbrInv P).top_mem
  have hinvDelta : inv (delta x) ∈ P :=
    hP ((PrimeFilter.sup_mem_iff.mp htop).resolve_left hnot)
  rw [inv_delta] at hinvDelta
  have hxP : x ∈ P := hP hx
  have hmeet : x ⊓ inv x ∈ P := by
    have hswap : x ⊓ nabla (inv x) = x ⊓ inv x := by
      calc
        x ⊓ nabla (inv x) = inv (inv x) ⊓ nabla (inv x) := by rw [InvolutionLattice.inv_inv]
        _ = inv x ⊓ inv (inv x) := (inf_inv_eq_inv_inf_nabla (inv x)).symm
        _ = x ⊓ inv x := by rw [InvolutionLattice.inv_inv, inf_comm]
    rw [← hswap]
    exact P.inf_mem hxP hinvDelta
  exact (mem_bbrInv_iff.mp hx) (PrimeFilter.inf_mem_iff.mp hmeet).2

end PrimeFilterLemmas

/-! ### Stone Homomorphism and Approximation Identities `(1)`–`(6)` -/

section StoneIdentities

variable {A : Type*} [ThreeValuedLukasiewiczAlgebra A]

/-- Upper approximation fixes Stone sets of possibilities: `M s(∇ x) = s(∇ x)`. -/
theorem upperApprox_chainRel_stoneSet_nabla (x : A) :
    upperApprox (chainRel A) (stoneSet (nabla x)) = stoneSet (nabla x) := by
  apply Set.Subset.antisymm _ (subset_upperApprox (stoneSet (nabla x)))
  intro P hP
  obtain ⟨Q, hQ, hQP⟩ := mem_upperApprox_iff.mp hP
  rw [mem_stoneSet_iff] at hQ ⊢
  rcases hQP with hle | hge
  · exact P.mem_of_le le_rfl (hle hQ)
  · by_contra hnot
    have htop : nabla x ⊔ inv (nabla x) ∈ P := by
      rw [sup_inv_nabla]
      exact P.top_mem
    have hinvP : inv (nabla x) ∈ P := (PrimeFilter.sup_mem_iff.mp htop).resolve_left hnot
    have hbot : inv (nabla x) ⊓ nabla x ∈ Q := Q.inf_mem (hge hinvP) hQ
    rw [inf_comm, nabla_inf_inv_nabla] at hbot
    exact Q.bot_notMem hbot

/-- Upper approximation of a Stone set equals the Stone set of its possibility:
`M s(x) = s(∇ x)`. -/
@[simp]
theorem upperApprox_chainRel_stoneSet (x : A) :
    upperApprox (chainRel A) (stoneSet x) = stoneSet (nabla x) := by
  apply Set.Subset.antisymm
  · calc
      upperApprox (chainRel A) (stoneSet x)
        ⊆ upperApprox (chainRel A) (stoneSet (nabla x)) :=
          upperApprox_mono (chainRel A) (stoneSet_le_iff.mpr (le_nabla x))
      _ = stoneSet (nabla x) := upperApprox_chainRel_stoneSet_nabla x
  · intro P hP
    rw [mem_stoneSet_iff] at hP
    rcases bbrInv_comparable P with hle | hge
    · have hbbr : bbrInv (bbrInv P) ≤ bbrInv P := by simpa only [bbrInv_bbrInv] using hle
      have hxbbr : x ∈ bbrInv P := primeFilter_mem_of_nabla_mem hbbr (hle hP)
      exact mem_upperApprox_iff.mpr ⟨bbrInv P, hxbbr, Or.inr hle⟩
    · exact subset_upperApprox (stoneSet x) (primeFilter_mem_of_nabla_mem hge hP)

/-- Lower approximation fixes Stone sets of necessities: `L s(Δ x) = s(Δ x)`. -/
theorem lowerApprox_chainRel_stoneSet_delta (x : A) :
    lowerApprox (chainRel A) (stoneSet (delta x)) = stoneSet (delta x) := by
  apply Set.Subset.antisymm (lowerApprox_subset (stoneSet (delta x)))
  intro P hP
  rw [mem_stoneSet_iff] at hP
  rw [mem_lowerApprox_iff]
  intro Q hPQ
  rw [mem_stoneSet_iff]
  rcases (chainRel_iff_eq_or_eq_bbrInv.mp hPQ) with rfl | rfl
  · exact hP
  · by_contra hnot
    have hinvP : inv (delta x) ∈ P := by
      classical
      rwa [mem_bbrInv_iff, not_not] at hnot
    have hbot : delta x ⊓ inv (delta x) ∈ P := P.inf_mem hP hinvP
    rw [delta_inf_inv_delta] at hbot
    exact P.bot_notMem hbot

/-- Lower approximation of a Stone set equals the Stone set of its necessity:
`L s(x) = s(Δ x)`. -/
@[simp]
theorem lowerApprox_chainRel_stoneSet (x : A) :
    lowerApprox (chainRel A) (stoneSet x) = stoneSet (delta x) := by
  apply Set.Subset.antisymm
  · intro P hP
    rw [mem_lowerApprox_iff] at hP
    have hxP : x ∈ P := hP P ((chainRel A).refl P)
    have hxbbr : x ∈ bbrInv P := hP (bbrInv P) (bbrInv_comparable P)
    rw [mem_stoneSet_iff]
    rcases bbrInv_comparable P with hle | hge
    · have hbbr : bbrInv (bbrInv P) ≤ bbrInv P := by simpa only [bbrInv_bbrInv] using hle
      have hx' : x ∈ bbrInv (bbrInv P) := by simpa only [bbrInv_bbrInv] using hxP
      simpa only [bbrInv_bbrInv] using primeFilter_delta_mem_bbrInv hbbr hx'
    · exact hge (primeFilter_delta_mem_bbrInv hge hxbbr)
  · calc
      stoneSet (delta x)
        = lowerApprox (chainRel A) (stoneSet (delta x)) :=
          (lowerApprox_chainRel_stoneSet_delta x).symm
      _ ⊆ lowerApprox (chainRel A) (stoneSet x) :=
          lowerApprox_mono (chainRel A) (stoneSet_le_iff.mpr (delta_le x))

/-- Stone set of `∼ ∇ x` equals the complement `(s(∇ x))ᶜ = (M s(x))ᶜ`. -/
theorem stoneSet_inv_nabla_eq (x : A) :
    stoneSet (InvolutionLattice.inv (nabla x)) = (stoneSet (nabla x))ᶜ ∧
      stoneSet (InvolutionLattice.inv (nabla x)) = (upperApprox (chainRel A) (stoneSet x))ᶜ := by
  have h1 : stoneSet (InvolutionLattice.inv (nabla x)) = (stoneSet (nabla x))ᶜ := by
    ext P
    rw [Set.mem_compl_iff, mem_stoneSet_iff, mem_stoneSet_iff, inv_nabla_mem_iff_not_nabla_mem]
  exact ⟨h1, by rw [upperApprox_chainRel_stoneSet, h1]⟩

/-- Stone set of `∼ Δ x` equals the complement `(s(Δ x))ᶜ = (L s(x))ᶜ`. -/
theorem stoneSet_inv_delta_eq (x : A) :
    stoneSet (InvolutionLattice.inv (delta x)) = (stoneSet (delta x))ᶜ ∧
      stoneSet (InvolutionLattice.inv (delta x)) = (lowerApprox (chainRel A) (stoneSet x))ᶜ := by
  have h1 : stoneSet (InvolutionLattice.inv (delta x)) = (stoneSet (delta x))ᶜ := by
    ext P
    rw [Set.mem_compl_iff, mem_stoneSet_iff, mem_stoneSet_iff, inv_delta_mem_iff_not_delta_mem]
  exact ⟨h1, by rw [lowerApprox_chainRel_stoneSet, h1]⟩

end StoneIdentities

/-! ### Theorem 3.2 (Representation Theorem) -/

section RepresentationTheorem

/-- Canonical three-valued Łukasiewicz algebra homomorphism
`h : A → RoughSet (chainRel A)` sending `x` to `(L s(x), M s(x)) = (s(Δ x), s(∇ x))`. -/
def roughRepHom (A : Type*) [ThreeValuedLukasiewiczAlgebra A] :
    LukasiewiczThreeHom A (RoughSet (chainRel A)) where
  toFun x := RoughSet.ofSet (chainRel A) (stoneSet x)
  map_sup' x y := by
    apply RoughSet.ext
    · rw [RoughSet.lower_ofSet, RoughSet.lower_sup, RoughSet.lower_ofSet, RoughSet.lower_ofSet,
        lowerApprox_chainRel_stoneSet, lowerApprox_chainRel_stoneSet,
        lowerApprox_chainRel_stoneSet, delta_sup, stoneSet_sup]
    · rw [RoughSet.upper_ofSet, RoughSet.upper_sup, RoughSet.upper_ofSet, RoughSet.upper_ofSet,
        upperApprox_chainRel_stoneSet, upperApprox_chainRel_stoneSet,
        upperApprox_chainRel_stoneSet, nabla_sup, stoneSet_sup]
  map_inf' x y := by
    apply RoughSet.ext
    · rw [RoughSet.lower_ofSet, RoughSet.lower_inf, RoughSet.lower_ofSet, RoughSet.lower_ofSet,
        lowerApprox_chainRel_stoneSet, lowerApprox_chainRel_stoneSet,
        lowerApprox_chainRel_stoneSet, delta_inf, stoneSet_inf]
    · rw [RoughSet.upper_ofSet, RoughSet.upper_inf, RoughSet.upper_ofSet, RoughSet.upper_ofSet,
        upperApprox_chainRel_stoneSet, upperApprox_chainRel_stoneSet,
        upperApprox_chainRel_stoneSet, nabla_inf, stoneSet_inf]
  map_top' := by
    apply RoughSet.ext
    · rw [RoughSet.lower_ofSet, RoughSet.lower_top, stoneSet_top, lowerApprox_univ]
    · rw [RoughSet.upper_ofSet, RoughSet.upper_top, stoneSet_top, upperApprox_univ]
  map_bot' := by
    apply RoughSet.ext
    · rw [RoughSet.lower_ofSet, RoughSet.lower_bot, stoneSet_bot, lowerApprox_empty]
    · rw [RoughSet.upper_ofSet, RoughSet.upper_bot, stoneSet_bot, upperApprox_empty]
  map_inv' x := by
    apply RoughSet.ext
    · rw [RoughSet.lower_ofSet, RoughSet.lower_inv, RoughSet.upper_ofSet,
        lowerApprox_chainRel_stoneSet, ← inv_nabla, (stoneSet_inv_nabla_eq x).2]
    · rw [RoughSet.upper_ofSet, RoughSet.upper_inv, RoughSet.lower_ofSet,
        upperApprox_chainRel_stoneSet, ← inv_delta, (stoneSet_inv_delta_eq x).2]
  map_nabla' x := by
    apply RoughSet.ext
    · rw [RoughSet.lower_ofSet, RoughSet.lower_nabla, RoughSet.upper_ofSet,
        lowerApprox_chainRel_stoneSet, delta_nabla, upperApprox_chainRel_stoneSet]
    · rw [RoughSet.upper_ofSet, RoughSet.upper_nabla, RoughSet.upper_ofSet,
        upperApprox_chainRel_stoneSet, upperApprox_chainRel_stoneSet, nabla_nabla]

theorem roughRepHom_apply {A : Type*} [ThreeValuedLukasiewiczAlgebra A] (x : A) :
    roughRepHom A x = RoughSet.ofSet (chainRel A) (stoneSet x) := rfl

@[simp, grind =]
theorem lower_roughRepHom {A : Type*} [ThreeValuedLukasiewiczAlgebra A] (x : A) :
    (roughRepHom A x).lower = stoneSet (delta x) := by
  rw [roughRepHom_apply, RoughSet.lower_ofSet, lowerApprox_chainRel_stoneSet]

@[simp, grind =]
theorem upper_roughRepHom {A : Type*} [ThreeValuedLukasiewiczAlgebra A] (x : A) :
    (roughRepHom A x).upper = stoneSet (nabla x) := by
  rw [roughRepHom_apply, RoughSet.upper_ofSet, upperApprox_chainRel_stoneSet]

/-- `roughRepHom A` is injective by Moisil's determination principle and injectivity of the Stone
map. -/
theorem roughRepHom_injective (A : Type*) [ThreeValuedLukasiewiczAlgebra A] :
    Function.Injective (roughRepHom A) := by
  intro x y hxy
  have hlower : stoneSet (delta x) = stoneSet (delta y) := by
    rw [← lower_roughRepHom x, ← lower_roughRepHom y, hxy]
  have hupper : stoneSet (nabla x) = stoneSet (nabla y) := by
    rw [← upper_roughRepHom x, ← upper_roughRepHom y, hxy]
  exact eq_of_nabla_eq_of_delta_eq (stoneSet_injective hupper) (stoneSet_injective hlower)

/-- The collection `B^* = {(L s(x), M s(x)) : x ∈ A}` of rough-set images of `A`, forming a
three-valued Łukasiewicz subalgebra of `RoughSet (chainRel A)`. -/
def RoughSetImage (A : Type*) [ThreeValuedLukasiewiczAlgebra A] : Type _ :=
  {p : RoughSet (chainRel A) // ∃ x : A, p = roughRepHom A x}

namespace RoughSetImage

variable {A : Type*} [ThreeValuedLukasiewiczAlgebra A]

/-- Underlying rough set in `RoughSet (chainRel A)`. -/
@[coe] def val (p : RoughSetImage A) : RoughSet (chainRel A) := p.1

theorem val_def (p : RoughSetImage A) : p.val = p.1 := rfl

instance instCoeOut : CoeOut (RoughSetImage A) (RoughSet (chainRel A)) := ⟨val⟩

theorem val_injective : Function.Injective (val (A := A)) := Subtype.coe_injective

@[ext]
theorem ext {p q : RoughSetImage A} (h : (p : RoughSet (chainRel A)) = q) : p = q :=
  val_injective h

@[simp, norm_cast]
theorem val_inj {p q : RoughSetImage A} : (p : RoughSet (chainRel A)) = q ↔ p = q :=
  val_injective.eq_iff

instance instPartialOrder : PartialOrder (RoughSetImage A) :=
  PartialOrder.lift val val_injective

@[simp, norm_cast]
theorem val_le_val {p q : RoughSetImage A} : (p : RoughSet (chainRel A)) ≤ q ↔ p ≤ q :=
  Iff.rfl

instance instDistribLattice : DistribLattice (RoughSetImage A) :=
  { instPartialOrder with
    sup p q := ⟨(p : RoughSet (chainRel A)) ⊔ q, by
      obtain ⟨x, hx⟩ := p.2
      obtain ⟨y, hy⟩ := q.2
      refine ⟨x ⊔ y, ?_⟩
      change p.1 ⊔ q.1 = roughRepHom A (x ⊔ y)
      rw [hx, hy, map_sup]⟩
    inf p q := ⟨(p : RoughSet (chainRel A)) ⊓ q, by
      obtain ⟨x, hx⟩ := p.2
      obtain ⟨y, hy⟩ := q.2
      refine ⟨x ⊓ y, ?_⟩
      change p.1 ⊓ q.1 = roughRepHom A (x ⊓ y)
      rw [hx, hy, map_inf]⟩
    le_sup_left _ _ := le_sup_left (α := RoughSet (chainRel A))
    le_sup_right _ _ := le_sup_right (α := RoughSet (chainRel A))
    sup_le _ _ _ h₁ h₂ := sup_le (α := RoughSet (chainRel A)) h₁ h₂
    inf_le_left _ _ := inf_le_left (α := RoughSet (chainRel A))
    inf_le_right _ _ := inf_le_right (α := RoughSet (chainRel A))
    le_inf _ _ _ h₁ h₂ := le_inf (α := RoughSet (chainRel A)) h₁ h₂
    le_sup_inf _ _ _ := le_sup_inf (α := RoughSet (chainRel A)) }

instance instBoundedOrder : BoundedOrder (RoughSetImage A) where
  top := ⟨⊤, ⟨⊤, (map_top (roughRepHom A)).symm⟩⟩
  bot := ⟨⊥, ⟨⊥, (map_bot (roughRepHom A)).symm⟩⟩
  le_top _ := le_top (α := RoughSet (chainRel A))
  bot_le _ := bot_le (α := RoughSet (chainRel A))

instance instInhabited : Inhabited (RoughSetImage A) := ⟨⊥⟩

@[simp, norm_cast]
theorem val_sup (p q : RoughSetImage A) :
    ((p ⊔ q : RoughSetImage A) : RoughSet (chainRel A)) = (p : RoughSet (chainRel A)) ⊔ q :=
  rfl

@[simp, norm_cast]
theorem val_inf (p q : RoughSetImage A) :
    ((p ⊓ q : RoughSetImage A) : RoughSet (chainRel A)) = (p : RoughSet (chainRel A)) ⊓ q :=
  rfl

@[simp, norm_cast]
theorem val_top : ((⊤ : RoughSetImage A) : RoughSet (chainRel A)) = ⊤ := rfl

@[simp, norm_cast]
theorem val_bot : ((⊥ : RoughSetImage A) : RoughSet (chainRel A)) = ⊥ := rfl

/-- Three-valued Łukasiewicz algebra structure on the image subalgebra `RoughSetImage A` (`B^*`).
-/
instance instThreeValuedLukasiewiczAlgebra : ThreeValuedLukasiewiczAlgebra (RoughSetImage A) where
  inv p := ⟨InvolutionLattice.inv (p : RoughSet (chainRel A)), by
    obtain ⟨x, hx⟩ := p.2
    refine ⟨InvolutionLattice.inv x, ?_⟩
    change InvolutionLattice.inv p.1 = roughRepHom A (InvolutionLattice.inv x)
    rw [hx, (roughRepHom A).map_inv]⟩
  inv_antitone _ _ h := InvolutionLattice.inv_antitone (L := RoughSet (chainRel A)) h
  inv_inv _ := ext (InvolutionLattice.inv_inv _)
  nabla p := ⟨nabla (p : RoughSet (chainRel A)), by
    obtain ⟨x, hx⟩ := p.2
    refine ⟨nabla x, ?_⟩
    change nabla p.1 = roughRepHom A (nabla x)
    rw [hx, (roughRepHom A).map_nabla]⟩
  inv_sup_nabla _ := ext (inv_sup_nabla _)
  inf_inv_eq_inv_inf_nabla _ := ext (inf_inv_eq_inv_inf_nabla _)
  nabla_inf _ _ := ext (nabla_inf _ _)

@[simp, norm_cast]
theorem val_inv (p : RoughSetImage A) :
    ((InvolutionLattice.inv p : RoughSetImage A) : RoughSet (chainRel A)) =
      InvolutionLattice.inv (p : RoughSet (chainRel A)) :=
  rfl

@[simp, norm_cast]
theorem val_nabla (p : RoughSetImage A) :
    ((nabla p : RoughSetImage A) : RoughSet (chainRel A)) = nabla (p : RoughSet (chainRel A)) :=
  rfl

end RoughSetImage

/-- Canonical subalgebra embedding `RoughSetImage A ↪ RoughSet (chainRel A)`. -/
def roughSetImageEmbedding (A : Type*) [ThreeValuedLukasiewiczAlgebra A] :
    LukasiewiczThreeHom (RoughSetImage A) (RoughSet (chainRel A)) where
  toFun p := p
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  map_inv' _ := rfl
  map_nabla' _ := rfl

/-- The subalgebra embedding `roughSetImageEmbedding A` is injective. -/
theorem roughSetImageEmbedding_injective (A : Type*) [ThreeValuedLukasiewiczAlgebra A] :
    Function.Injective (roughSetImageEmbedding A) :=
  RoughSetImage.val_injective

/-- Corestricted three-valued Łukasiewicz homomorphism `h : A → RoughSetImage A`. -/
def roughRepCore (A : Type*) [ThreeValuedLukasiewiczAlgebra A] :
    LukasiewiczThreeHom A (RoughSetImage A) where
  toFun x := ⟨roughRepHom A x, x, rfl⟩
  map_sup' x y := RoughSetImage.ext (map_sup (roughRepHom A) x y)
  map_inf' x y := RoughSetImage.ext (map_inf (roughRepHom A) x y)
  map_top' := RoughSetImage.ext (map_top (roughRepHom A))
  map_bot' := RoughSetImage.ext (map_bot (roughRepHom A))
  map_inv' x := RoughSetImage.ext ((roughRepHom A).map_inv x)
  map_nabla' x := RoughSetImage.ext ((roughRepHom A).map_nabla x)

/-- `roughRepCore A` is bijective onto `RoughSetImage A`. -/
theorem roughRepCore_bijective (A : Type*) [ThreeValuedLukasiewiczAlgebra A] :
    Function.Bijective (roughRepCore A) :=
  ⟨fun _ _ h ↦ roughRepHom_injective A (congrArg RoughSetImage.val h),
    fun ⟨_, x, hx⟩ ↦ ⟨x, RoughSetImage.ext hx.symm⟩⟩

/-- Every three-valued Łukasiewicz algebra `A` is isomorphic to the algebra `RoughSetImage A` of
rough subsets of the prime-filter approximation space `(PrimeFilter A, chainRel A)`. -/
noncomputable def roughRepEquiv (A : Type*) [ThreeValuedLukasiewiczAlgebra A] :
    LukasiewiczThreeEquiv A (RoughSetImage A) :=
  LukasiewiczThreeEquiv.ofBijective (roughRepCore A) (roughRepCore_bijective A)

@[simp]
theorem roughRepEquiv_apply {A : Type*} [ThreeValuedLukasiewiczAlgebra A] (x : A) :
    roughRepEquiv A x = ⟨roughRepHom A x, x, rfl⟩ := by
  rw [roughRepEquiv, LukasiewiczThreeEquiv.coe_ofBijective]
  rfl

theorem roughRepEquiv_coe {A : Type*} [ThreeValuedLukasiewiczAlgebra A] (x : A) :
    ((roughRepEquiv A x : RoughSetImage A) : RoughSet (chainRel A)) = roughRepHom A x := by
  rw [roughRepEquiv_apply]
  rfl

/-- Factorization of `roughRepHom A` through `roughRepEquiv A` and `roughSetImageEmbedding A`. -/
theorem roughRepHom_eq_comp (A : Type*) [ThreeValuedLukasiewiczAlgebra A] :
    (roughRepHom A : A → RoughSet (chainRel A)) =
      roughSetImageEmbedding A ∘ roughRepEquiv A := by
  funext x
  exact (roughRepEquiv_coe x).symm

end RepresentationTheorem

/-! ### Concrete Positive and Separation Witnesses for Representation -/

section ConcreteRepresentationWitnesses

/-- Every prime filter of `KleeneThreeChain` is either `topPrimeFilter` or `midPrimeFilter`. -/
theorem kleeneThreeChain_primeFilter_dichotomy (P : PrimeFilter KleeneThreeChain) :
    P = KleeneThreeChain.topPrimeFilter ∨ P = KleeneThreeChain.midPrimeFilter := by
  by_cases hmid : KleeneThreeChain.mid ∈ P
  · right
    ext x
    rw [KleeneThreeChain.mem_midPrimeFilter_iff]
    cases x
    · exact ⟨fun h ↦ False.elim (P.bot_notMem h), fun h ↦ by rcases h with h | h <;> cases h⟩
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hmid⟩
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ P.top_mem⟩
  · left
    ext x
    rw [KleeneThreeChain.mem_topPrimeFilter_iff]
    cases x
    · exact ⟨fun h ↦ False.elim (P.bot_notMem h), fun h ↦ by cases h⟩
    · exact ⟨fun h ↦ False.elim (hmid h), fun h ↦ by cases h⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ P.top_mem⟩

/-- Positive non-Boolean representation witness: on `KleeneThreeChain`, `roughRepHom` is bijective
onto the entire rough-set algebra `RoughSet (chainRel KleeneThreeChain)`. -/
theorem kleeneThreeChain_roughRepHom_bijective :
    Function.Bijective (roughRepHom KleeneThreeChain) := by
  refine ⟨roughRepHom_injective KleeneThreeChain, fun p ↦ ?_⟩
  have hrel : KleeneThreeChain.midPrimeFilter ~[chainRel KleeneThreeChain]
      KleeneThreeChain.topPrimeFilter := KleeneThreeChain.midPrimeFilter_chainRel_topPrimeFilter
  have hclosed : ∀ (S : Set (PrimeFilter KleeneThreeChain)),
      upperApprox (chainRel KleeneThreeChain) S = S → S = ∅ ∨ S = Set.univ := by
    intro S hS
    by_cases hne : S.Nonempty
    · right
      apply Set.eq_univ_of_forall
      intro P
      obtain ⟨Q, hQS⟩ := hne
      rw [← hS, mem_upperApprox_iff]
      refine ⟨Q, hQS, ?_⟩
      rcases kleeneThreeChain_primeFilter_dichotomy Q with rfl | rfl <;>
        rcases kleeneThreeChain_primeFilter_dichotomy P with rfl | rfl
      · exact (chainRel KleeneThreeChain).refl _
      · exact hrel.symm
      · exact hrel
      · exact (chainRel KleeneThreeChain).refl _
    · left
      exact Set.not_nonempty_iff_eq_empty.mp hne
  rcases hclosed p.lower p.mem_approxClosedSubalgebra.1 with hl | hl <;>
    rcases hclosed p.upper p.mem_approxClosedSubalgebra.2 with hu | hu
  · refine ⟨KleeneThreeChain.bot, RoughSet.ext ?_ ?_⟩
    · rw [lower_roughRepHom, show KleeneThreeChain.bot = ⊥ from rfl, delta_bot, stoneSet_bot, hl]
    · rw [upper_roughRepHom, show KleeneThreeChain.bot = ⊥ from rfl, nabla_bot, stoneSet_bot, hu]
  · refine ⟨KleeneThreeChain.mid, RoughSet.ext ?_ ?_⟩
    · rw [lower_roughRepHom, hl]
      exact stoneSet_bot
    · rw [upper_roughRepHom, hu]
      exact stoneSet_top
  · exfalso
    have hmem : KleeneThreeChain.topPrimeFilter ∈ (∅ : Set (PrimeFilter KleeneThreeChain)) := by
      rw [← hu]
      exact p.lower_subset_upper (by rw [hl]; trivial)
    exact hmem
  · refine ⟨KleeneThreeChain.top, RoughSet.ext ?_ ?_⟩
    · rw [lower_roughRepHom, show KleeneThreeChain.top = ⊤ from rfl, delta_top, stoneSet_top, hl]
    · rw [upper_roughRepHom, show KleeneThreeChain.top = ⊤ from rfl, nabla_top, stoneSet_top, hu]

/-- Full representation isomorphism `KleeneThreeChain ≃ RoughSet (chainRel KleeneThreeChain)`. -/
noncomputable def kleeneThreeChainRoughRepEquiv :
    LukasiewiczThreeEquiv KleeneThreeChain (RoughSet (chainRel KleeneThreeChain)) :=
  LukasiewiczThreeEquiv.ofBijective (roughRepHom KleeneThreeChain)
    kleeneThreeChain_roughRepHom_bijective

section BooleanWitnesses

/-- Local three-valued Łukasiewicz algebra instance on a Boolean algebra with `∇ = id`. -/
local instance instBooleanThreeValuedLukasiewiczAlgebra (B : Type*) [BooleanAlgebra B] :
    ThreeValuedLukasiewiczAlgebra B :=
  BooleanAlgebra.toThreeValuedLukasiewiczAlgebra B

/-- On any Boolean algebra `B` (seen as a three-valued Łukasiewicz algebra), every prime filter
fixes `bbrInv` and `chainRel B` coincides with equality. -/
theorem chainRel_eq_of_boolean (B : Type*) [BooleanAlgebra B]
    {P Q : PrimeFilter B} : P ~[chainRel B] Q ↔ P = Q := by
  have hbbr : ∀ R : PrimeFilter B, bbrInv R = R := by
    intro R
    ext x
    rw [mem_bbrInv_iff, BooleanAlgebra.inv_eq_compl]
    refine ⟨fun hnc ↦ ?_, fun hx hxc ↦ ?_⟩
    · have htop : x ⊔ xᶜ ∈ R := by rw [sup_compl_eq_top]; exact R.top_mem
      exact (PrimeFilter.sup_mem_iff.mp htop).resolve_right hnc
    · have hbot : x ⊓ xᶜ ∈ R := R.inf_mem hx hxc
      rw [inf_compl_eq_bot] at hbot
      exact R.bot_notMem hbot
  rw [chainRel_iff_eq_or_eq_bbrInv, hbbr P, or_self, eq_comm]

/-- On the Boolean algebra `Set ℕ`, `chainRel (Set ℕ)` coincides with equality `=`. -/
theorem natSet_chainRel_eq (P Q : PrimeFilter (Set ℕ)) :
    P ~[chainRel (Set ℕ)] Q ↔ P = Q :=
  chainRel_eq_of_boolean (Set ℕ)

/-- Concrete non-surjectivity witness: on the infinite Boolean algebra `Set ℕ`, `roughRepHom (Set
ℕ)` is not surjective onto `RoughSet (chainRel (Set ℕ))`, showing `RoughSetImage A` can be a
proper subalgebra of `RoughSet (chainRel A)`. -/
theorem natSet_roughRepHom_not_surjective :
    ¬ Function.Surjective (roughRepHom (Set ℕ)) := by
  intro hsurj
  let principalPrime : ℕ → PrimeFilter (Set ℕ) := fun n ↦
    ⟨Order.PFilter.principal ({n} : Set ℕ),
      { compl_ideal :=
          { IsLowerSet := fun x y hxy hy hx ↦
              hy ((Order.PFilter.principal ({n} : Set ℕ)).mem_of_le hxy hx)
            Nonempty := ⟨∅, fun h ↦ by
              change ({n} : Set ℕ) ≤ ∅ at h
              exact Set.notMem_empty n (h rfl)⟩
            Directed := fun x hx y hy ↦ ⟨x ∪ y, fun hxy ↦ by
              change ({n} : Set ℕ) ≤ x ∪ y at hxy
              have hn : n ∈ x ∪ y := hxy rfl
              exact hn.elim (fun hnx ↦ hx (Set.singleton_subset_iff.mpr hnx))
                (fun hny ↦ hy (Set.singleton_subset_iff.mpr hny)),
              Set.subset_union_left, Set.subset_union_right⟩ } }⟩
  have hmem_principal : ∀ (n : ℕ) (S : Set ℕ), S ∈ principalPrime n ↔ n ∈ S := by
    intro n S
    change ({n} : Set ℕ) ≤ S ↔ n ∈ S
    exact Set.singleton_subset_iff
  let X : Set (PrimeFilter (Set ℕ)) := Set.range principalPrime
  obtain ⟨S, hS⟩ := hsurj (RoughSet.ofSet (chainRel (Set ℕ)) X)
  have hupper_eq : upperApprox (chainRel (Set ℕ)) X = X := by
    ext P
    simp only [mem_upperApprox_iff, natSet_chainRel_eq]
    exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx, fun hP ↦ ⟨P, hP, rfl⟩⟩
  have hS_eq : stoneSet S = X := by
    have h1 := congrArg RoughSet.upper hS
    rw [upper_roughRepHom, RoughSet.upper_ofSet, hupper_eq] at h1
    exact h1
  have hS_univ : S = Set.univ := by
    apply Set.eq_univ_of_forall
    intro n
    have hP : principalPrime n ∈ stoneSet S := by
      rw [hS_eq]
      exact ⟨n, rfl⟩
    exact (hmem_principal n S).mp hP
  have hX_univ : X = Set.univ := by
    rw [← hS_eq, hS_univ]
    exact stoneSet_top
  have hcof : Filter.NeBot (Filter.cofinite : Filter ℕ) :=
    ⟨mt Filter.cofinite_eq_bot_iff.mp fun h ↦ @not_finite ℕ inferInstance h⟩
  let u : Ultrafilter ℕ := Ultrafilter.of (Filter.cofinite : Filter ℕ)
  let U : PrimeFilter (Set ℕ) :=
    ⟨(Order.IsPFilter.of_def (F := (u : Filter ℕ).sets)
        ⟨Set.univ, Filter.univ_mem⟩
        (fun x hx y hy ↦ ⟨x ∩ y, Filter.inter_mem hx hy,
          Set.inter_subset_left, Set.inter_subset_right⟩)
        (fun hxy hx ↦ Filter.mem_of_superset hx hxy)).toPFilter,
      { compl_ideal :=
          { IsLowerSet := fun _ _ hxy hy hx ↦ hy (Filter.mem_of_superset hx hxy)
            Nonempty := ⟨∅, Ultrafilter.empty_notMem⟩
            Directed := fun x hx y hy ↦ ⟨x ∪ y, fun hxy ↦ by
              rcases (Ultrafilter.union_mem_iff.mp hxy) with h | h
              · exact hx h
              · exact hy h,
              Set.subset_union_left, Set.subset_union_right⟩ } }⟩
  have hU_mem : U ∈ X := by
    rw [hX_univ]
    trivial
  obtain ⟨n, hn⟩ := hU_mem
  have hcof_mem : ({n} : Set ℕ)ᶜ ∈ (Filter.cofinite : Filter ℕ) :=
    Filter.mem_cofinite.mpr (by simp)
  have hcompl_in_u : ({n} : Set ℕ)ᶜ ∈ u := Ultrafilter.of_le _ hcof_mem
  have hnot_in_u : ({n} : Set ℕ) ∉ u := Ultrafilter.compl_mem_iff_notMem.mp hcompl_in_u
  have hin_principal : ({n} : Set ℕ) ∈ principalPrime n := (hmem_principal n {n}).mpr rfl
  rw [hn] at hin_principal
  exact hnot_in_u hin_principal

end BooleanWitnesses

end ConcreteRepresentationWitnesses

end Papers.arxiv_1905_09926

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitya Mani, Simon Rubinstein-Salzedo,
   "Diophantine Tuples over $\mathbb{Z}_p$", arXiv:1902.09048 (v1),
   https://arxiv.org/abs/1902.09048. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.Padics.RingHoms

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.NumberTheory.LocalField.Squares
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.Padics.DyadicUnits
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Diophantine Tuples, Product Haar Measures, and Local Square Criteria

This module formalizes the foundational definitions, classical examples, product Haar and counting
probability measures, coset measure formulas, and local square characterizations for Diophantine
and $D(r)$ $m$-tuples (`arXiv:1902.09048v1`) over commutative semirings, finite rings and fields,
valuation rings $\mathcal{O}_K$ of nonarchimedean local fields, and rings $\mathbb{Z}_p$ of
$p$-adic integers, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1902_09048.IsDrTuple`, `Papers.arxiv_1902_09048.IsDiophTuple`,
  `Papers.arxiv_1902_09048.diophTupleSet`: $D(r)$ and Diophantine $m$-tuples over any
  commutative semiring, with functoriality, permutation/restriction invariance, and `Fin.snoc`
  extension characterizations.
* `Papers.arxiv_1902_09048.diophantusQuadruple`,
  `Papers.arxiv_1902_09048.diophantusClearedQuadruple`,
  `Papers.arxiv_1902_09048.fermatQuadruple`, `Papers.arxiv_1902_09048.eulerQuintuple`,
  `Papers.arxiv_1902_09048.gibbsSextuple`: classical rational and integral witnesses.
* `Papers.arxiv_1902_09048.diophTripleExt`, `Papers.arxiv_1902_09048.drUnitSqTripleExt`,
  `Papers.arxiv_1902_09048.exists_isDiophTuple_four_extending_three`: algebraic extension of any
  Diophantine triple (and any $D(u^2)$ triple for a unit $u$) to a quadruple over an arbitrary
  commutative semiring.
* `Papers.arxiv_1902_09048.diophMeasure`, `Papers.arxiv_1902_09048.finCountingProb`,
  `Papers.arxiv_1902_09048.diophFin`, `Papers.arxiv_1902_09048.localRingHaarMeasure`,
  `Papers.arxiv_1902_09048.localRingProdMeasure`, `Papers.arxiv_1902_09048.diophLocalRing`,
  `Papers.arxiv_1902_09048.padicHaarMeasure`, `Papers.arxiv_1902_09048.padicProdMeasure`,
  `Papers.arxiv_1902_09048.diophPadic`: general product-measure density $\mathrm{dioph}_m^r(R)$
  and its canonical specializations to finite rings, $\mathcal{O}_K$, and $\mathbb{Z}_p$, together
  with quotient coset measure formulas and topological-ring isomorphism invariance.
* `Papers.arxiv_1902_09048.natCard_quotient_maximalIdeal_pow_localRing`,
  `Papers.arxiv_1902_09048.isSquare_localRing_of_isUnit_iff`,
  `Papers.arxiv_1902_09048.isSquare_padicInt_two_of_isUnit_iff`,
  `Papers.arxiv_1902_09048.isUnit_padicInt_iff_toZMod_ne_zero`,
  `Papers.arxiv_1902_09048.isSquare_padicInt_of_odd_of_isUnit_iff`: quotient cardinalities and
  local square criteria in $\mathcal{O}_K$, $\mathbb{Z}_2$, and odd $\mathbb{Z}_p$.

## Source correspondence

* §1, Definitions 1.1–1.2 (`main.tex` lines 171–179): `IsDiophTuple`, `IsDrTuple`, `diophTupleSet`.
* §1, classical examples and triple extension (`main.tex` lines 169–186): `diophantusQuadruple`,
  `diophantusClearedQuadruple`, `fermatQuadruple`, `eulerQuintuple`, `gibbsSextuple`,
  `diophTripleExt`, `exists_isDiophTuple_four_extending_three`.
* §1, Definition 1.3 (`main.tex` lines 195–200): `diophMeasure`, `diophFin`, `diophLocalRing`,
  `diophPadic`.
* §2 (`main.tex` lines 212–222, 233–235): 2-adic square characterizations on units and elements of
  valuation $2k$.
* §3, Remark 3.2 (`main.tex` lines 268–270) and §7 (`main.tex` lines 732–758): odd residue
  characteristic local square characterizations on $\mathcal{O}_K$ and $\mathbb{Z}_p$.
-/

public section

open MeasureTheory ValuativeRel IsNonarchimedeanLocalField
open scoped ENNReal

namespace Papers.arxiv_1902_09048

/-! ### Core $D(r)$ and Diophantine Tuple Definitions -/

/-- An $m$-tuple $a : \mathrm{Fin}\,m \to R$ over a commutative semiring $R$ is a $D(r)$ $m$-tuple
if $a_i a_j + r$ is a square in $R$ for all indices $i < j$. -/
def IsDrTuple {R : Type*} [CommSemiring R] {m : ℕ} (r : R) (a : Fin m → R) : Prop :=
  ∀ i j : Fin m, i < j → IsSquare (a i * a j + r)

/-- Unfolding characterization of `IsDrTuple`. -/
theorem isDrTuple_def {R : Type*} [CommSemiring R] {m : ℕ} (r : R) (a : Fin m → R) :
    IsDrTuple r a ↔ ∀ i j : Fin m, i < j → IsSquare (a i * a j + r) := by rfl

/-- Symmetric index characterization of `IsDrTuple` over all distinct index pairs $i \ne j$. -/
@[grind =]
theorem isDrTuple_iff_ne {R : Type*} [CommSemiring R] {m : ℕ} {r : R} {a : Fin m → R} :
    IsDrTuple r a ↔ ∀ i j : Fin m, i ≠ j → IsSquare (a i * a j + r) := by
  rw [isDrTuple_def]
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ h i j hij.ne⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact h i j hlt
  · exact absurd rfl hij
  · rw [mul_comm]; exact h j i hgt

/-- An $m$-tuple $a : \mathrm{Fin}\,m \to R$ over a commutative semiring $R$ is a Diophantine
$m$-tuple if it is a $D(1)$ $m$-tuple. -/
def IsDiophTuple {R : Type*} [CommSemiring R] {m : ℕ} (a : Fin m → R) : Prop :=
  IsDrTuple 1 a

/-- Unfolding characterization of `IsDiophTuple`. -/
theorem isDiophTuple_def {R : Type*} [CommSemiring R] {m : ℕ} (a : Fin m → R) :
    IsDiophTuple a ↔ ∀ i j : Fin m, i < j → IsSquare (a i * a j + 1) := by rfl

/-- Equivalence between `IsDiophTuple` and `IsDrTuple 1`. -/
@[simp, grind =]
theorem isDiophTuple_iff_isDrTuple_one {R : Type*} [CommSemiring R] {m : ℕ} (a : Fin m → R) :
    IsDiophTuple a ↔ IsDrTuple 1 a := by rfl

/-- Symmetric index characterization of `IsDiophTuple` over all distinct index pairs $i \ne j$. -/
theorem isDiophTuple_iff_ne {R : Type*} [CommSemiring R] {m : ℕ} {a : Fin m → R} :
    IsDiophTuple a ↔ ∀ i j : Fin m, i ≠ j → IsSquare (a i * a j + 1) := by
  rw [isDiophTuple_iff_isDrTuple_one, isDrTuple_iff_ne]

/-- The set $\mathrm{Dioph}_m^r(R) \subseteq R^m$ of $D(r)$ $m$-tuples over $R$. -/
def diophTupleSet {R : Type*} [CommSemiring R] (m : ℕ) (r : R) : Set (Fin m → R) :=
  {a | IsDrTuple r a}

/-- Unfolding equation for `diophTupleSet`. -/
theorem diophTupleSet_def {R : Type*} [CommSemiring R] (m : ℕ) (r : R) :
    diophTupleSet m r = {a | IsDrTuple r a} := by rfl

/-- Membership in `diophTupleSet m r` is `IsDrTuple r a`. -/
@[simp, grind =]
theorem mem_diophTupleSet {R : Type*} [CommSemiring R] {m : ℕ} {r : R} {a : Fin m → R} :
    a ∈ diophTupleSet m r ↔ IsDrTuple r a := by rfl

/-- Every $0$-tuple is vacuously a $D(r)$ tuple. -/
@[simp]
theorem isDrTuple_zero {R : Type*} [CommSemiring R] (r : R) (a : Fin 0 → R) :
    IsDrTuple r a := fun i ↦ i.elim0

/-- Every $1$-tuple is vacuously a $D(r)$ tuple. -/
@[simp]
theorem isDrTuple_one {R : Type*} [CommSemiring R] (r : R) (a : Fin 1 → R) :
    IsDrTuple r a := fun _ _ hij ↦ by omega

/-- The set of $D(r)$ $0$-tuples is all of $R^0$. -/
@[simp]
theorem diophTupleSet_zero {R : Type*} [CommSemiring R] (r : R) :
    diophTupleSet 0 r = Set.univ := Set.eq_univ_of_forall (isDrTuple_zero r)

/-- The set of $D(r)$ $1$-tuples is all of $R^1$. -/
@[simp]
theorem diophTupleSet_one {R : Type*} [CommSemiring R] (r : R) :
    diophTupleSet 1 r = Set.univ := Set.eq_univ_of_forall (isDrTuple_one r)

/-- A pair $(a_0, a_1)$ is a $D(r)$ pair if and only if $a_0 a_1 + r$ is a square. -/
theorem isDrTuple_two_iff {R : Type*} [CommSemiring R] {r : R} {a : Fin 2 → R} :
    IsDrTuple r a ↔ IsSquare (a 0 * a 1 + r) := by
  refine ⟨fun h ↦ h 0 1 (by decide), fun h i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> first | exact h | exact absurd hij (by decide)

/-- A triple $(a_0, a_1, a_2)$ is a $D(r)$ triple if and only if $a_0 a_1 + r$, $a_0 a_2 + r$, and
$a_1 a_2 + r$ are squares. -/
theorem isDrTuple_three_iff {R : Type*} [CommSemiring R] {r : R} {a : Fin 3 → R} :
    IsDrTuple r a ↔
      IsSquare (a 0 * a 1 + r) ∧ IsSquare (a 0 * a 2 + r) ∧ IsSquare (a 1 * a 2 + r) := by
  refine ⟨fun h ↦ ⟨h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide)⟩, ?_⟩
  rintro ⟨h01, h02, h12⟩ i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact h01 | exact h02 | exact h12 | exact absurd hij (by decide)

/-- A quadruple $(a_0, a_1, a_2, a_3)$ is a $D(r)$ quadruple if and only if all six pairwise
expressions $a_i a_j + r$ ($0 \le i < j \le 3$) are squares. -/
theorem isDrTuple_four_iff {R : Type*} [CommSemiring R] {r : R} {a : Fin 4 → R} :
    IsDrTuple r a ↔
      IsSquare (a 0 * a 1 + r) ∧ IsSquare (a 0 * a 2 + r) ∧ IsSquare (a 0 * a 3 + r) ∧
        IsSquare (a 1 * a 2 + r) ∧ IsSquare (a 1 * a 3 + r) ∧ IsSquare (a 2 * a 3 + r) := by
  refine ⟨fun h ↦ ⟨h 0 1 (by decide), h 0 2 (by decide), h 0 3 (by decide),
    h 1 2 (by decide), h 1 3 (by decide), h 2 3 (by decide)⟩, ?_⟩
  rintro ⟨h01, h02, h03, h12, h13, h23⟩ i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23
          | exact absurd hij (by decide)

/-- Ring homomorphisms preserve $D(r)$ $m$-tuples. -/
theorem IsDrTuple.map {R S : Type*} [CommSemiring R] [CommSemiring S] {m : ℕ} {r : R}
    {a : Fin m → R} (h : IsDrTuple r a) (f : R →+* S) : IsDrTuple (f r) (f ∘ a) := by
  intro i j hij
  obtain ⟨s, hs⟩ := h i j hij
  exact ⟨f s, by simp [Function.comp_apply, ← map_mul, ← map_add, hs]⟩

/-- Ring equivalences preserve and reflect $D(r)$ $m$-tuples. -/
theorem IsDrTuple.ringEquiv_iff {R S : Type*} [CommSemiring R] [CommSemiring S] {m : ℕ}
    (e : R ≃+* S) {r : R} {a : Fin m → R} :
    IsDrTuple (e r) (e ∘ a) ↔ IsDrTuple r a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map e.toRingHom⟩
  have h' := h.map e.symm.toRingHom
  have hr : e.symm (e r) = r := e.symm_apply_apply r
  have ha : (e.symm : S → R) ∘ (e ∘ a) = a := funext fun i ↦ e.symm_apply_apply (a i)
  rwa [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hr, ha] at h'

/-- Restricting or permuting a $D(r)$ $m$-tuple along an injective index map yields a $D(r)$
tuple. -/
theorem IsDrTuple.comp_injective {R : Type*} [CommSemiring R] {k m : ℕ} {r : R} {a : Fin m → R}
    (h : IsDrTuple r a) {f : Fin k → Fin m} (hf : Function.Injective f) :
    IsDrTuple r (a ∘ f) := by
  rw [isDrTuple_iff_ne] at h ⊢
  exact fun i j hij ↦ h (f i) (f j) (hf.ne hij)

/-- Appending $d$ via `Fin.snoc` yields a $D(r)$ $(m+1)$-tuple if and only if the prefix $a$ is a
$D(r)$ $m$-tuple and $a_i d + r$ is a square for every $i$. -/
theorem IsDrTuple.snoc_iff {R : Type*} [CommSemiring R] {m : ℕ} {r : R} {a : Fin m → R} {d : R} :
    IsDrTuple r (Fin.snoc a d) ↔ IsDrTuple r a ∧ ∀ i : Fin m, IsSquare (a i * d + r) := by
  refine ⟨fun h ↦ ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · simpa [Fin.snoc_castSucc] using
      h i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
  · simpa [Fin.snoc_castSucc, Fin.snoc_last] using
      h i.castSucc (Fin.last m) (Fin.castSucc_lt_last i)
  · rintro ⟨ha, hd⟩ i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast k => simpa [Fin.snoc_castSucc, Fin.snoc_last] using hd k
    | cast l =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt_of_ge (Fin.le_last _))
      | cast k =>
        simpa [Fin.snoc_castSucc] using ha k l (Fin.castSucc_lt_castSucc_iff.mp hij)

/-- When $r$ is a square, appending $0$ extends any $D(r)$ $m$-tuple to a $D(r)$ $(m+1)$-tuple. -/
theorem IsDrTuple.snoc_zero {R : Type*} [CommSemiring R] {m : ℕ} {r : R} {a : Fin m → R}
    (ha : IsDrTuple r a) (hr : IsSquare r) : IsDrTuple r (Fin.snoc a 0) :=
  IsDrTuple.snoc_iff.mpr ⟨ha, fun _ ↦ by simpa using hr⟩

/-! ### Classical Witnesses and Algebraic Triple-to-Quadruple Extension -/

/-- Diophantus's classical rational Diophantine quadruple $(1/16, 33/16, 17/4, 105/16)$. -/
def diophantusQuadruple : Fin 4 → ℚ := ![1 / 16, 33 / 16, 17 / 4, 105 / 16]

/-- Unfolding equation for `diophantusQuadruple`. -/
theorem diophantusQuadruple_def : diophantusQuadruple = ![1 / 16, 33 / 16, 17 / 4, 105 / 16] := by
  rfl

/-- Diophantus's quadruple $(1/16, 33/16, 17/4, 105/16)$ is a rational Diophantine quadruple. -/
theorem isDiophTuple_diophantusQuadruple : IsDiophTuple diophantusQuadruple := by
  rw [isDiophTuple_iff_isDrTuple_one, isDrTuple_four_iff, diophantusQuadruple_def]
  exact ⟨⟨17 / 16, by norm_num⟩, ⟨9 / 8, by norm_num⟩, ⟨19 / 16, by norm_num⟩,
    ⟨25 / 8, by norm_num⟩, ⟨61 / 16, by norm_num⟩, ⟨43 / 8, by norm_num⟩⟩

/-- Diophantus's cleared-denominator integer quadruple $(1, 33, 68, 105)$. -/
def diophantusClearedQuadruple : Fin 4 → ℤ := ![1, 33, 68, 105]

/-- Unfolding equation for `diophantusClearedQuadruple`. -/
theorem diophantusClearedQuadruple_def : diophantusClearedQuadruple = ![1, 33, 68, 105] := by rfl

/-- Clearing denominators in Diophantus's quadruple yields an integer $D(256)$ quadruple. -/
theorem isDrTuple_diophantusClearedQuadruple : IsDrTuple (256 : ℤ) diophantusClearedQuadruple := by
  rw [isDrTuple_four_iff, diophantusClearedQuadruple_def]
  exact ⟨⟨17, by norm_num⟩, ⟨18, by norm_num⟩, ⟨19, by norm_num⟩,
    ⟨50, by norm_num⟩, ⟨61, by norm_num⟩, ⟨86, by norm_num⟩⟩

/-- Fermat's integer Diophantine quadruple $(1, 3, 8, 120)$. -/
def fermatQuadruple : Fin 4 → ℤ := ![1, 3, 8, 120]

/-- Unfolding equation for `fermatQuadruple`. -/
theorem fermatQuadruple_def : fermatQuadruple = ![1, 3, 8, 120] := by rfl

/-- Fermat's quadruple $(1, 3, 8, 120)$ is an integer Diophantine quadruple. -/
theorem isDiophTuple_fermatQuadruple : IsDiophTuple fermatQuadruple := by
  rw [isDiophTuple_iff_isDrTuple_one, isDrTuple_four_iff, fermatQuadruple_def]
  exact ⟨⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨11, by norm_num⟩,
    ⟨5, by norm_num⟩, ⟨19, by norm_num⟩, ⟨31, by norm_num⟩⟩

/-- Euler's rational Diophantine quintuple $(1, 3, 8, 120, 777480 / 8288641)$ extending Fermat's
quadruple. -/
def eulerQuintuple : Fin 5 → ℚ := ![1, 3, 8, 120, 777480 / 8288641]

/-- Unfolding equation for `eulerQuintuple`. -/
theorem eulerQuintuple_def : eulerQuintuple = ![1, 3, 8, 120, 777480 / 8288641] := by rfl

/-- Euler's quintuple $(1, 3, 8, 120, 777480 / 8288641)$ is a rational Diophantine quintuple. -/
theorem isDiophTuple_eulerQuintuple : IsDiophTuple eulerQuintuple := by
  have hsnoc : eulerQuintuple = Fin.snoc (![(1 : ℚ), 3, 8, 120]) (777480 / 8288641) := by
    ext i; fin_cases i <;> rfl
  rw [hsnoc, isDiophTuple_iff_isDrTuple_one, IsDrTuple.snoc_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [isDrTuple_four_iff]
    exact ⟨⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨11, by norm_num⟩,
      ⟨5, by norm_num⟩, ⟨19, by norm_num⟩, ⟨31, by norm_num⟩⟩
  · fin_cases i
    · exact ⟨3011 / 2879, by norm_num⟩
    · exact ⟨3259 / 2879, by norm_num⟩
    · exact ⟨3809 / 2879, by norm_num⟩
    · exact ⟨10079 / 2879, by norm_num⟩

/-- Gibbs's rational Diophantine sextuple
$(11/192, 35/192, 155/27, 512/27, 1235/48, 180873/16)$. -/
def gibbsSextuple : Fin 6 → ℚ := ![11 / 192, 35 / 192, 155 / 27, 512 / 27, 1235 / 48, 180873 / 16]

/-- Unfolding equation for `gibbsSextuple`. -/
theorem gibbsSextuple_def :
    gibbsSextuple = ![11 / 192, 35 / 192, 155 / 27, 512 / 27, 1235 / 48, 180873 / 16] := by rfl

/-- Gibbs's sextuple $(11/192, 35/192, 155/27, 512/27, 1235/48, 180873/16)$ is a rational
Diophantine sextuple. -/
theorem isDiophTuple_gibbsSextuple : IsDiophTuple gibbsSextuple := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  · exact ⟨193 / 192, by norm_num [gibbsSextuple]⟩
  · exact ⟨83 / 72, by norm_num [gibbsSextuple]⟩
  · exact ⟨13 / 9, by norm_num [gibbsSextuple]⟩
  · exact ⟨151 / 96, by norm_num [gibbsSextuple]⟩
  · exact ⟨815 / 32, by norm_num [gibbsSextuple]⟩
  · exact ⟨103 / 72, by norm_num [gibbsSextuple]⟩
  · exact ⟨19 / 9, by norm_num [gibbsSextuple]⟩
  · exact ⟨229 / 96, by norm_num [gibbsSextuple]⟩
  · exact ⟨1453 / 32, by norm_num [gibbsSextuple]⟩
  · exact ⟨283 / 27, by norm_num [gibbsSextuple]⟩
  · exact ⟨439 / 36, by norm_num [gibbsSextuple]⟩
  · exact ⟨1019 / 4, by norm_num [gibbsSextuple]⟩
  · exact ⟨199 / 9, by norm_num [gibbsSextuple]⟩
  · exact ⟨463, by norm_num [gibbsSextuple]⟩
  · exact ⟨8629 / 16, by norm_num [gibbsSextuple]⟩

/-- The Arkin–Hoggatt–Strauss fourth element $a + b + c + 2abc + 2xyz$ extending a Diophantine
triple $(a, b, c)$ with square roots $ab + 1 = x^2$, $ac + 1 = y^2$, $bc + 1 = z^2$ over any
commutative semiring. -/
def diophTripleExt {R : Type*} [CommSemiring R] (a b c x y z : R) : R :=
  a + b + c + 2 * a * b * c + 2 * x * y * z

/-- Unfolding equation for `diophTripleExt`. -/
theorem diophTripleExt_def {R : Type*} [CommSemiring R] (a b c x y z : R) :
    diophTripleExt a b c x y z = a + b + c + 2 * a * b * c + 2 * x * y * z := by rfl

/-- The fourth element $(u^{-1})^2 (u^2(a + b + c) + 2abc + 2xyz)$ extending a $D(u^2)$ triple
$(a, b, c)$ for a unit $u \in R^\times$ over any commutative semiring. -/
def drUnitSqTripleExt {R : Type*} [CommSemiring R] (u : Rˣ) (a b c x y z : R) : R :=
  (u⁻¹ : Rˣ).val ^ 2 * ((u : R) ^ 2 * (a + b + c) + 2 * a * b * c + 2 * x * y * z)

/-- Unfolding equation for `drUnitSqTripleExt`. -/
theorem drUnitSqTripleExt_def {R : Type*} [CommSemiring R] (u : Rˣ) (a b c x y z : R) :
    drUnitSqTripleExt u a b c x y z =
      (u⁻¹ : Rˣ).val ^ 2 * ((u : R) ^ 2 * (a + b + c) + 2 * a * b * c + 2 * x * y * z) := by rfl

/-- Explicit quadruple extension of a $D(u^2)$ triple $(a, b, c)$ for a unit $u \in R^\times$ over
any commutative semiring. -/
theorem isDrTuple_drUnitSqTripleExt {R : Type*} [CommSemiring R] (u : Rˣ) {a b c x y z : R}
    (hx : a * b + (u : R) ^ 2 = x * x) (hy : a * c + (u : R) ^ 2 = y * y)
    (hz : b * c + (u : R) ^ 2 = z * z) :
    IsDrTuple ((u : R) ^ 2) ![a, b, c, drUnitSqTripleExt u a b c x y z] := by
  have hu4 : (u : R) ^ 2 = (u⁻¹ : Rˣ).val ^ 2 * (u : R) ^ 4 := by
    calc (u : R) ^ 2 = ((u : R) * (u⁻¹ : Rˣ).val) ^ 2 * (u : R) ^ 2 := by
            rw [u.mul_inv, one_pow, one_mul]
      _ = (u⁻¹ : Rˣ).val ^ 2 * (u : R) ^ 4 := by ring
  have hkey {p q r₀ wp wq wr : R} (hpq : p * q + (u : R) ^ 2 = wp * wp)
      (hpr : p * r₀ + (u : R) ^ 2 = wq * wq) (hqr : q * r₀ + (u : R) ^ 2 = wr * wr) :
      p * ((u⁻¹ : Rˣ).val ^ 2 * ((u : R) ^ 2 * (p + q + r₀) + 2 * p * q * r₀ +
        2 * wp * wq * wr)) + (u : R) ^ 2 =
        ((u⁻¹ : Rˣ).val * (p * wr + wp * wq)) * ((u⁻¹ : Rˣ).val * (p * wr + wp * wq)) := by
    calc _ = p * ((u⁻¹ : Rˣ).val ^ 2 * ((u : R) ^ 2 * (p + q + r₀) + 2 * p * q * r₀ +
              2 * wp * wq * wr)) + (u⁻¹ : Rˣ).val ^ 2 * (u : R) ^ 4 := by rw [← hu4]
      _ = (u⁻¹ : Rˣ).val ^ 2 * (p ^ 2 * (q * r₀ + (u : R) ^ 2) + 2 * p * wp * wq * wr +
            (p * q + (u : R) ^ 2) * (p * r₀ + (u : R) ^ 2)) := by ring
      _ = (u⁻¹ : Rˣ).val ^ 2 * (p ^ 2 * (wr * wr) + 2 * p * wp * wq * wr +
            (wp * wp) * (wq * wq)) := by rw [hpq, hpr, hqr]
      _ = _ := by ring
  rw [isDrTuple_four_iff]
  refine ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨(u⁻¹ : Rˣ).val * (a * z + x * y), ?_⟩, ⟨z, hz⟩,
    ⟨(u⁻¹ : Rˣ).val * (b * y + x * z), ?_⟩, ⟨(u⁻¹ : Rˣ).val * (c * x + y * z), ?_⟩⟩
  · simpa [drUnitSqTripleExt_def] using hkey hx hy hz
  · have hb := hkey (p := b) (q := a) (r₀ := c) (by rwa [mul_comm]) hz hy
    have hperm : (u⁻¹ : Rˣ).val ^ 2 * ((u : R) ^ 2 * (b + a + c) + 2 * b * a * c +
          2 * x * z * y) = drUnitSqTripleExt u a b c x y z := by
      rw [drUnitSqTripleExt_def]; ring
    simpa [hperm] using hb
  · have hc := hkey (p := c) (q := a) (r₀ := b) (by rwa [mul_comm]) (by rwa [mul_comm]) hx
    have hperm : (u⁻¹ : Rˣ).val ^ 2 * ((u : R) ^ 2 * (c + a + b) + 2 * c * a * b +
          2 * y * z * x) = drUnitSqTripleExt u a b c x y z := by
      rw [drUnitSqTripleExt_def]; ring
    simpa [hperm] using hc

/-- Explicit quadruple extension of a Diophantine triple $(a, b, c)$ with given square-root
witnesses over any commutative semiring. -/
theorem isDiophTuple_diophTripleExt {R : Type*} [CommSemiring R] {a b c x y z : R}
    (hx : a * b + 1 = x * x) (hy : a * c + 1 = y * y) (hz : b * c + 1 = z * z) :
    IsDiophTuple ![a, b, c, diophTripleExt a b c x y z] := by
  have h := isDrTuple_drUnitSqTripleExt (1 : Rˣ) (by simpa using hx) (by simpa using hy)
    (by simpa using hz)
  have hext : drUnitSqTripleExt (1 : Rˣ) a b c x y z = diophTripleExt a b c x y z := by
    simp [drUnitSqTripleExt_def, diophTripleExt_def]
  simpa [hext] using h

/-- Every $D(u^2)$ triple for a unit $u \in R^\times$ over an arbitrary commutative semiring
extends via `Fin.snoc` to a $D(u^2)$ quadruple. -/
theorem exists_isDrTuple_four_extending_three_unit_sq {R : Type*} [CommSemiring R] (u : Rˣ)
    {a : Fin 3 → R} (ha : IsDrTuple ((u : R) ^ 2) a) :
    ∃ d : R, IsDrTuple ((u : R) ^ 2) (Fin.snoc a d) := by
  rw [isDrTuple_three_iff] at ha
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ := ha
  refine ⟨drUnitSqTripleExt u (a 0) (a 1) (a 2) x y z, ?_⟩
  convert isDrTuple_drUnitSqTripleExt u hx hy hz using 1
  ext i; fin_cases i <;> rfl

/-- Every Diophantine triple over an arbitrary commutative semiring extends via `Fin.snoc` to a
Diophantine quadruple. -/
theorem exists_isDiophTuple_four_extending_three {R : Type*} [CommSemiring R] {a : Fin 3 → R}
    (ha : IsDiophTuple a) : ∃ d : R, IsDiophTuple (Fin.snoc a d) := by
  simpa using exists_isDrTuple_four_extending_three_unit_sq (1 : Rˣ) (by simpa using ha)

/-! ### General Product Measure $\mathrm{dioph}_m^r(R)$ and Ring Isomorphism Invariance -/

/-- The real-valued product measure $\mathrm{dioph}_m^r(R) = \mu^{\otimes m}(\mathrm{Dioph}_m^r(R))$
of the set of $D(r)$ $m$-tuples in $R^m$ with respect to a measure $\mu$ on $R$. -/
noncomputable def diophMeasure {R : Type*} [CommSemiring R] [MeasurableSpace R]
    (μ : Measure R) (m : ℕ) (r : R) : ℝ :=
  (Measure.pi fun _ : Fin m ↦ μ).real (diophTupleSet m r)

/-- Unfolding equation for `diophMeasure`. -/
theorem diophMeasure_def {R : Type*} [CommSemiring R] [MeasurableSpace R]
    (μ : Measure R) (m : ℕ) (r : R) :
    diophMeasure μ m r = (Measure.pi fun _ : Fin m ↦ μ).real (diophTupleSet m r) := by rfl

/-- `diophMeasure` is always nonnegative. -/
theorem diophMeasure_nonneg {R : Type*} [CommSemiring R] [MeasurableSpace R]
    (μ : Measure R) (m : ℕ) (r : R) : 0 ≤ diophMeasure μ m r :=
  measureReal_nonneg

/-- When $\mu$ is a probability measure, $\mathrm{dioph}_m^r(R) \le 1$. -/
theorem diophMeasure_le_one {R : Type*} [CommSemiring R] [MeasurableSpace R]
    (μ : Measure R) [IsProbabilityMeasure μ] (m : ℕ) (r : R) : diophMeasure μ m r ≤ 1 := by
  rw [diophMeasure_def, ← probReal_univ (μ := Measure.pi fun _ : Fin m ↦ μ)]
  exact measureReal_mono (Set.subset_univ _)

/-- For a probability measure $\mu$, $\mathrm{dioph}_0^r(R) = 1$. -/
@[simp]
theorem diophMeasure_zero {R : Type*} [CommSemiring R] [MeasurableSpace R]
    (μ : Measure R) [IsProbabilityMeasure μ] (r : R) : diophMeasure μ 0 r = 1 := by
  simp [diophMeasure_def]

/-- For a probability measure $\mu$, $\mathrm{dioph}_1^r(R) = 1$. -/
@[simp]
theorem diophMeasure_one {R : Type*} [CommSemiring R] [MeasurableSpace R]
    (μ : Measure R) [IsProbabilityMeasure μ] (r : R) : diophMeasure μ 1 r = 1 := by
  simp [diophMeasure_def]

/-- Invariance of `diophMeasure` under a bimeasurable ring isomorphism pushing $\mu$ to $\nu$. -/
theorem diophMeasure_ringEquiv {R S : Type*} [CommSemiring R] [CommSemiring S]
    [MeasurableSpace R] [MeasurableSpace S] {μ : Measure R} [SigmaFinite μ] {ν : Measure S}
    (e : R ≃+* S) (he : Measurable e) (hesym : Measurable e.symm)
    (hmap : Measure.map e μ = ν) (m : ℕ) (r : R) :
    diophMeasure μ m r = diophMeasure ν m (e r) := by
  subst hmap
  let em : R ≃ᵐ S := ⟨e.toEquiv, he, hesym⟩
  have _ : SigmaFinite (Measure.map em μ) := em.sigmaFinite_map
  let emPi : (Fin m → R) ≃ᵐ (Fin m → S) := MeasurableEquiv.piCongrRight fun _ ↦ em
  have hmp : MeasurePreserving emPi
      (Measure.pi fun _ : Fin m ↦ μ) (Measure.pi fun _ : Fin m ↦ Measure.map em μ) :=
    measurePreserving_pi (fun _ : Fin m ↦ μ) (fun _ : Fin m ↦ Measure.map em μ)
      (fun _ ↦ ⟨em.measurable, rfl⟩)
  rw [diophMeasure_def, diophMeasure_def, measureReal_def, measureReal_def]
  have heq : (Measure.pi fun _ : Fin m ↦ Measure.map (e : R → S) μ) (diophTupleSet m (e r)) =
      (Measure.pi fun _ : Fin m ↦ μ) (diophTupleSet m r) := by
    change (Measure.pi fun _ : Fin m ↦ Measure.map em μ) (diophTupleSet m (e r)) = _
    rw [← hmp.map_eq, emPi.map_apply]
    congr 1; ext a; exact IsDrTuple.ringEquiv_iff e
  rw [heq]

/-! ### Finite Ring and Finite Field Specialization (`finCountingProb`, `diophFin`) -/

/-- Normalized counting measure $|R|^{-1} \cdot \#$ on a finite type $R$ equipped with the discrete
measurable space $\top$. -/
noncomputable def finCountingProb (R : Type*) [Finite R] : @Measure R ⊤ :=
  let _ : MeasurableSpace R := ⊤
  let _ : Fintype R := Fintype.ofFinite R
  (Fintype.card R : ℝ≥0∞)⁻¹ • Measure.count

/-- Unfolding equation for `finCountingProb`. -/
theorem finCountingProb_def (R : Type*) [Finite R] :
    finCountingProb R =
      (let _ : Fintype R := Fintype.ofFinite R
       @SMul.smul ℝ≥0∞ (@Measure R ⊤) _ (Fintype.card R : ℝ≥0∞)⁻¹ (@Measure.count R ⊤)) := by rfl

/-- Normalized counting measure on a nonempty finite type is a probability measure. -/
theorem finCountingProb_isProbabilityMeasure (R : Type*) [Finite R] [Nonempty R] :
    @IsProbabilityMeasure R ⊤ (finCountingProb R) := by
  let _ : MeasurableSpace R := ⊤
  let _ : MeasurableSingletonClass R := ⟨fun _ ↦ trivial⟩
  let _ : Fintype R := Fintype.ofFinite R
  refine ⟨?_⟩
  rw [finCountingProb_def, Subsingleton.elim (Fintype.ofFinite R) ‹Fintype R›]
  change ((Fintype.card R : ℝ≥0∞)⁻¹ • Measure.count) Set.univ = 1
  rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card]
  have hcast : ((Fintype.card R : ENat) : ℝ≥0∞) = (Fintype.card R : ℝ≥0∞) := rfl
  rw [hcast]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_pos.ne') (ENNReal.natCast_ne_top _)

/-- Normalized counting measure on any finite type is a finite measure. -/
theorem finCountingProb_isFiniteMeasure (R : Type*) [Finite R] :
    @IsFiniteMeasure R ⊤ (finCountingProb R) := by
  rcases isEmpty_or_nonempty R with hE | _
  · let _ : MeasurableSpace R := ⊤
    exact ⟨by rw [Set.univ_eq_empty_iff.mpr hE]; simp⟩
  · let _ : MeasurableSpace R := ⊤
    have _ := finCountingProb_isProbabilityMeasure R
    infer_instance

/-- Exact evaluation of the product of `finCountingProb R` on any subset $S \subseteq R^m$. -/
theorem finCountingProb_pi_real_eq_natCard_div (R : Type*) [Finite R] (m : ℕ)
    (S : Set (Fin m → R)) :
    (let _ : MeasurableSpace R := ⊤; Measure.pi fun _ : Fin m ↦ finCountingProb R).real S =
      (Nat.card S : ℝ) / (Nat.card R : ℝ) ^ m := by
  classical
  let _ : MeasurableSpace R := ⊤
  let _ : MeasurableSingletonClass R := ⟨fun _ ↦ trivial⟩
  have _ : IsFiniteMeasure (finCountingProb R) := finCountingProb_isFiniteMeasure R
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have _ : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 ↦ finCountingProb R) := ⟨by
      have huniv : (Set.univ : Set (Fin 0 → R)) = Set.univ.pi fun _ ↦ Set.univ := by ext; simp
      rw [huniv, Measure.pi_pi]; simp⟩
    rcases Set.eq_empty_or_nonempty S with rfl | ⟨x, hx⟩
    · simp
    · have hS : S = Set.univ := Set.eq_univ_of_forall fun y ↦ by rwa [Subsingleton.elim y x]
      rw [hS]; simp
  · rcases isEmpty_or_nonempty R with hE | _
    · have _ : IsEmpty (Fin m → R) := ⟨fun f ↦ hE.false (f ⟨0, hm⟩)⟩
      rw [Set.eq_empty_of_isEmpty S]; simp
    · let _ : Fintype R := Fintype.ofFinite R
      have _ := finCountingProb_isProbabilityMeasure R
      set ν : Measure (Fin m → R) := Measure.pi fun _ : Fin m ↦ finCountingProb R
      have _ : IsProbabilityMeasure ν := inferInstance
      have hsing_meas (x : Fin m → R) : MeasurableSet ({x} : Set (Fin m → R)) := by
        rw [show ({x} : Set (Fin m → R)) = Set.univ.pi fun i ↦ {x i} by ext; simp [funext_iff]]
        exact MeasurableSet.univ_pi fun _ ↦ trivial
      have hpt (x : Fin m → R) : ν.real {x} = ((Nat.card R : ℝ) ^ m)⁻¹ := by
        rw [measureReal_def,
          show ({x} : Set (Fin m → R)) = Set.univ.pi fun i ↦ {x i} by ext; simp [funext_iff],
          Measure.pi_pi]
        have h1 (i : Fin m) : finCountingProb R {x i} = (Nat.card R : ℝ≥0∞)⁻¹ := by
          rw [finCountingProb_def, Subsingleton.elim (Fintype.ofFinite R) ‹Fintype R›,
            Nat.card_eq_fintype_card]
          change ((Fintype.card R : ℝ≥0∞)⁻¹ • Measure.count) {x i} = _; simp
        simp_rw [h1]
        rw [Finset.prod_const, Finset.card_fin, ← ENNReal.inv_pow, ENNReal.toReal_inv,
          ENNReal.toReal_pow, ENNReal.toReal_natCast]
      have hdisj : Set.PairwiseDisjoint (↑S.toFinset) (fun x : Fin m → R ↦ ({x} : Set _)) :=
        fun _ _ _ _ hxy ↦ Set.disjoint_singleton.mpr hxy
      change ν.real S = _
      conv_lhs => rw [show S = ⋃ x ∈ S.toFinset, ({x} : Set (Fin m → R)) by ext; simp]
      rw [measureReal_biUnion_finset hdisj (fun x _ ↦ hsing_meas x)
        (fun x _ ↦ measure_ne_top ν {x})]
      simp_rw [hpt]
      rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      congr 1
      have hcard : S.toFinset.card = Nat.card S := by
        rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
        exact Nat.card_congr ⟨fun x ↦ ⟨x.1, Set.mem_toFinset.mp x.2⟩,
          fun x ↦ ⟨x.1, Set.mem_toFinset.mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      exact_mod_cast hcard

/-- Normalized counting density $\mathrm{dioph}_m^r(R) = |\mathrm{Dioph}_m^r(R)| / |R|^m$ on a
finite commutative semiring $R$. -/
noncomputable def diophFin (R : Type*) [CommSemiring R] [Finite R] (m : ℕ) (r : R) : ℝ :=
  @diophMeasure R _ ⊤ (finCountingProb R) m r

/-- Unfolding equation for `diophFin`. -/
theorem diophFin_def (R : Type*) [CommSemiring R] [Finite R] (m : ℕ) (r : R) :
    diophFin R m r = @diophMeasure R _ ⊤ (finCountingProb R) m r := by rfl

/-- Exact cardinality formula $\mathrm{dioph}_m^r(R) = |\mathrm{Dioph}_m^r(R)| / |R|^m$ over a
finite commutative semiring $R$. -/
theorem diophFin_eq_natCard_div (R : Type*) [CommSemiring R] [Finite R] (m : ℕ) (r : R) :
    diophFin R m r = (Nat.card (diophTupleSet m r) : ℝ) / (Nat.card R : ℝ) ^ m := by
  rw [diophFin_def, @diophMeasure_def R _ ⊤]
  exact finCountingProb_pi_real_eq_natCard_div R m (diophTupleSet m r)

/-- Finset filter cardinality formula for `diophFin` when `R` carries a `Fintype` instance. -/
theorem diophFin_eq_card_filter (R : Type*) [CommSemiring R] [Fintype R] (m : ℕ) (r : R)
    [DecidablePred (IsDrTuple (m := m) r)] :
    diophFin R m r =
      ((Finset.univ.filter (IsDrTuple (m := m) r)).card : ℝ) / (Fintype.card R : ℝ) ^ m := by
  rw [diophFin_eq_natCard_div, Nat.card_eq_fintype_card (α := R)]
  congr 2
  have hequiv : diophTupleSet m r ≃ {a : Fin m → R // a ∈ Finset.univ.filter (IsDrTuple r)} :=
    ⟨fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
     fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Ring isomorphism invariance of `diophFin`. -/
theorem diophFin_ringEquiv {R S : Type*} [CommSemiring R] [CommSemiring S] [Finite R] [Finite S]
    (e : R ≃+* S) (m : ℕ) (r : R) :
    diophFin S m (e r) = diophFin R m r := by
  rw [diophFin_eq_natCard_div, diophFin_eq_natCard_div, Nat.card_congr e.toEquiv]
  congr 2
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨e.symm ∘ x.1, (IsDrTuple.ringEquiv_iff e).mp ?_⟩
      invFun := fun x ↦ ⟨e ∘ x.1, (IsDrTuple.ringEquiv_iff e).mpr x.2⟩
      left_inv := fun x ↦ Subtype.ext (funext fun i ↦ e.apply_symm_apply (x.1 i))
      right_inv := fun x ↦ Subtype.ext (funext fun i ↦ e.symm_apply_apply (x.1 i)) }
  have hcomp : (e : R → S) ∘ ((e.symm : S → R) ∘ x.1) = x.1 :=
    funext fun i ↦ e.apply_symm_apply (x.1 i)
  rw [hcomp]; exact x.2

/-! ### Topological Measurability & Haar Coset Helper -/

/-- In a compact Hausdorff semiring with continuous multiplication, the set of squares is closed. -/
theorem isClosed_isSquare {R : Type*} [Semiring R] [TopologicalSpace R] [CompactSpace R]
    [T2Space R] [ContinuousMul R] : IsClosed {x : R | IsSquare x} := by
  rw [show {x : R | IsSquare x} = Set.range (fun y : R ↦ y * y) by ext; simp [IsSquare, eq_comm]]
  exact (isCompact_range (continuous_id.mul continuous_id)).isClosed

/-- In a compact Hausdorff topological commutative semiring, $\mathrm{Dioph}_m^r(R)$ is closed in
$R^m$. -/
theorem isClosed_diophTupleSet {R : Type*} [CommSemiring R] [TopologicalSpace R] [CompactSpace R]
    [T2Space R] [IsTopologicalSemiring R] (m : ℕ) (r : R) :
    IsClosed (diophTupleSet m r) := by
  have heq : diophTupleSet m r = ⋂ i : Fin m, ⋂ j : Fin m, ⋂ (_ : i < j),
      (fun a : Fin m → R ↦ a i * a j + r) ⁻¹' {x : R | IsSquare x} := by
    ext a; simp [diophTupleSet_def, isDrTuple_def]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_isSquare.preimage (((continuous_apply i).mul (continuous_apply j)).add
      continuous_const)

/-- General coset measure formula for a continuous surjective additive homomorphism onto a finite
discrete group under a left-invariant Borel probability measure. -/
theorem measureReal_preimage_surjective_addMonoidHom
    {G Q : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G] [AddCommGroup Q] [Finite Q]
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsAddLeftInvariant μ]
    (φ : G →+ Q) (hsurj : Function.Surjective φ) (hopen : IsOpen (φ.ker : Set G))
    (S : Set Q) :
    μ.real (φ ⁻¹' S) = (Nat.card S : ℝ) / (Nat.card Q : ℝ) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let H : AddSubgroup G := φ.ker
  let eQ : G ⧸ H ≃+ Q := QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj
  have hcardQ : H.index = Nat.card Q := by
    rw [AddSubgroup.index_eq_card, Nat.card_congr eQ.toEquiv]
  have _ : H.FiniteIndex := ⟨by rw [hcardQ]; exact Nat.card_pos.ne'⟩
  have hidx_ne : (H.index : ℝ≥0∞) ≠ 0 := by exact_mod_cast H.index_pos.ne'
  have hH_mul : (H.index : ℝ≥0∞) * μ (H : Set G) = 1 := by
    rw [AddSubgroup.index_mul_measure H hopen.measurableSet μ, measure_univ]
  have hμH : μ (H : Set G) = (H.index : ℝ≥0∞)⁻¹ := by
    calc μ (H : Set G) = (H.index : ℝ≥0∞)⁻¹ * ((H.index : ℝ≥0∞) * μ (H : Set G)) :=
          (ENNReal.inv_mul_cancel_left hidx_ne (ENNReal.natCast_ne_top _)).symm
      _ = (H.index : ℝ≥0∞)⁻¹ := by rw [hH_mul, mul_one]
  have hpre_pt (q : Q) : ∃ g : G, φ ⁻¹' {q} = (-g + ·) ⁻¹' (H : Set G) := by
    obtain ⟨g, rfl⟩ := hsurj q
    refine ⟨g, Set.ext fun x ↦ ?_⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, H, AddMonoidHom.mem_ker,
      map_add, map_neg]
    rw [neg_add_eq_zero, eq_comm]
  have hfiber (q : Q) : μ.real (φ ⁻¹' {q}) = ((Nat.card Q : ℝ))⁻¹ := by
    obtain ⟨g, hg⟩ := hpre_pt q
    rw [hg, measureReal_def, measure_preimage_add, hμH, hcardQ, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  have hfiber_meas (q : Q) : MeasurableSet (φ ⁻¹' {q}) := by
    obtain ⟨g, hg⟩ := hpre_pt q
    rw [hg]; exact (hopen.preimage (continuous_const.add continuous_id)).measurableSet
  have hdisj : Set.PairwiseDisjoint (↑S.toFinset) (fun q : Q ↦ φ ⁻¹' {q}) :=
    fun _ _ _ _ hne ↦ Disjoint.preimage _ (Set.disjoint_singleton.mpr hne)
  rw [show φ ⁻¹' S = ⋃ q ∈ S.toFinset, φ ⁻¹' {q} by ext; simp,
    measureReal_biUnion_finset hdisj (fun q _ ↦ hfiber_meas q)]
  simp_rw [hfiber]
  rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  congr 1
  have hcard : S.toFinset.card = Nat.card S := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr ⟨fun x ↦ ⟨x.1, Set.mem_toFinset.mp x.2⟩,
      fun x ↦ ⟨x.1, Set.mem_toFinset.mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact_mod_cast hcard

/-! ### Valuation Ring $\mathcal{O}_K$ Haar Measure Specialization & Coset Formulas -/

/-- Normalized Borel Haar probability measure on the compact valuation ring $\mathcal{O}_K$ of a
nonarchimedean local field $K$. -/
noncomputable def localRingHaarMeasure (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] : @Measure 𝒪[K] (borel 𝒪[K]) :=
  let _ : MeasurableSpace 𝒪[K] := borel 𝒪[K]
  let _ : BorelSpace 𝒪[K] := ⟨rfl⟩
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts 𝒪[K])

/-- Unfolding equation for `localRingHaarMeasure`. -/
theorem localRingHaarMeasure_def (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    localRingHaarMeasure K =
      (let _ : MeasurableSpace 𝒪[K] := borel 𝒪[K]
       let _ : BorelSpace 𝒪[K] := ⟨rfl⟩
       Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts 𝒪[K])) := by rfl

/-- `localRingHaarMeasure K` is an additive Haar measure on $\mathcal{O}_K$. -/
theorem localRingHaarMeasure_isAddHaarMeasure (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    @Measure.IsAddHaarMeasure 𝒪[K] _ _ (borel 𝒪[K]) (localRingHaarMeasure K) := by
  let _ : MeasurableSpace 𝒪[K] := borel 𝒪[K]
  let _ : BorelSpace 𝒪[K] := ⟨rfl⟩
  rw [localRingHaarMeasure_def]; exact Measure.isAddHaarMeasure_addHaarMeasure _

/-- `localRingHaarMeasure K` is left-addition invariant on $\mathcal{O}_K$. -/
theorem localRingHaarMeasure_isAddLeftInvariant (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    @Measure.IsAddLeftInvariant 𝒪[K] (borel 𝒪[K]) _ (localRingHaarMeasure K) := by
  let _ : MeasurableSpace 𝒪[K] := borel 𝒪[K]
  let _ : BorelSpace 𝒪[K] := ⟨rfl⟩
  have _ : Measure.IsAddHaarMeasure (localRingHaarMeasure K) :=
    localRingHaarMeasure_isAddHaarMeasure K
  infer_instance

/-- `localRingHaarMeasure K` is a probability measure on $\mathcal{O}_K$. -/
theorem localRingHaarMeasure_isProbabilityMeasure (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    @IsProbabilityMeasure 𝒪[K] (borel 𝒪[K]) (localRingHaarMeasure K) := by
  let _ : MeasurableSpace 𝒪[K] := borel 𝒪[K]
  let _ : BorelSpace 𝒪[K] := ⟨rfl⟩
  exact ⟨by rw [localRingHaarMeasure_def]; exact Measure.addHaarMeasure_self⟩

/-- Product Haar probability measure on $\mathcal{O}_K^m$. -/
noncomputable def localRingProdMeasure (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (m : ℕ) :
    @Measure (Fin m → 𝒪[K])
      (@MeasurableSpace.pi (Fin m) (fun _ ↦ 𝒪[K]) (fun _ ↦ borel 𝒪[K])) :=
  let _ : MeasurableSpace 𝒪[K] := borel 𝒪[K]
  Measure.pi fun _ : Fin m ↦ localRingHaarMeasure K

/-- Unfolding equation for `localRingProdMeasure`. -/
theorem localRingProdMeasure_def (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (m : ℕ) :
    localRingProdMeasure K m =
      (let _ : MeasurableSpace 𝒪[K] := borel 𝒪[K]
       Measure.pi fun _ : Fin m ↦ localRingHaarMeasure K) := by rfl

/-- By second countability of $\mathcal{O}_K$, the product measurable space on $\mathcal{O}_K^m$
coincides with the Borel $\sigma$-algebra `borel (Fin m → 𝒪[K])`. -/
theorem measurableSpace_pi_localRing_eq_borel (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (m : ℕ) :
    @MeasurableSpace.pi (Fin m) (fun _ ↦ 𝒪[K]) (fun _ ↦ borel 𝒪[K]) =
      borel (Fin m → 𝒪[K]) := by
  let _ : MeasurableSpace 𝒪[K] := borel 𝒪[K]
  let _ : BorelSpace 𝒪[K] := ⟨rfl⟩
  have _ : SecondCountableTopology K :=
    TauCeti.instSecondCountableTopologyOfIsNonarchimedeanLocalField
  have _ : SecondCountableTopology 𝒪[K] :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  exact BorelSpace.measurable_eq (α := Fin m → 𝒪[K])

/-- `localRingProdMeasure K m` is a probability measure on $\mathcal{O}_K^m$. -/
theorem localRingProdMeasure_isProbabilityMeasure (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (m : ℕ) :
    @IsProbabilityMeasure (Fin m → 𝒪[K])
      (@MeasurableSpace.pi (Fin m) (fun _ ↦ 𝒪[K]) (fun _ ↦ borel 𝒪[K]))
      (localRingProdMeasure K m) := by
  let _ : MeasurableSpace 𝒪[K] := borel 𝒪[K]
  have _ := localRingHaarMeasure_isProbabilityMeasure K
  rw [localRingProdMeasure_def]; infer_instance

/-- `localRingProdMeasure K m` is left-addition invariant on $\mathcal{O}_K^m$. -/
theorem localRingProdMeasure_isAddLeftInvariant (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (m : ℕ) :
    @Measure.IsAddLeftInvariant (Fin m → 𝒪[K])
      (@MeasurableSpace.pi (Fin m) (fun _ ↦ 𝒪[K]) (fun _ ↦ borel 𝒪[K])) _
      (localRingProdMeasure K m) := by
  let _ : MeasurableSpace 𝒪[K] := borel 𝒪[K]
  let _ : BorelSpace 𝒪[K] := ⟨rfl⟩
  have _ := localRingHaarMeasure_isProbabilityMeasure K
  have _ := localRingHaarMeasure_isAddLeftInvariant K
  rw [localRingProdMeasure_def]; infer_instance

/-- Real-valued Haar measure $\mathrm{dioph}_m^r(\mathcal{O}_K)$ of $D(r)$ $m$-tuples in
$\mathcal{O}_K^m$. -/
noncomputable def diophLocalRing (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (m : ℕ) (r : 𝒪[K]) : ℝ :=
  @diophMeasure 𝒪[K] _ (borel 𝒪[K]) (localRingHaarMeasure K) m r

/-- Unfolding equation for `diophLocalRing`. -/
theorem diophLocalRing_def (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (m : ℕ) (r : 𝒪[K]) :
    diophLocalRing K m r = @diophMeasure 𝒪[K] _ (borel 𝒪[K]) (localRingHaarMeasure K) m r := by
  rfl

/-- `diophLocalRing K m r` equals the real measure of `diophTupleSet m r` under
`localRingProdMeasure K m`. -/
theorem diophLocalRing_eq_prodMeasure_real (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (m : ℕ) (r : 𝒪[K]) :
    diophLocalRing K m r = (localRingProdMeasure K m).real (diophTupleSet m r) := by
  rw [diophLocalRing_def, localRingProdMeasure_def, @diophMeasure_def 𝒪[K] _ (borel 𝒪[K])]

/-- Measurability of $\mathrm{Dioph}_m^r(\mathcal{O}_K)$ in the product measurable space on
$\mathcal{O}_K^m$. -/
theorem measurableSet_diophTupleSet_localRing (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (m : ℕ) (r : 𝒪[K]) :
    @MeasurableSet (Fin m → 𝒪[K])
      (@MeasurableSpace.pi (Fin m) (fun _ ↦ 𝒪[K]) (fun _ ↦ borel 𝒪[K]))
      (diophTupleSet m r) := by
  rw [measurableSpace_pi_localRing_eq_borel]
  let _ : MeasurableSpace (Fin m → 𝒪[K]) := borel (Fin m → 𝒪[K])
  let _ : BorelSpace (Fin m → 𝒪[K]) := ⟨rfl⟩
  exact (isClosed_diophTupleSet m r).measurableSet

/-- Countable disjoint union formula for `(localRingProdMeasure K m).real`. -/
theorem localRingProdMeasure_real_iUnion_nat (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (m : ℕ)
    {A : ℕ → Set (Fin m → 𝒪[K])}
    (hmeas : ∀ n, @MeasurableSet (Fin m → 𝒪[K])
      (@MeasurableSpace.pi (Fin m) (fun _ ↦ 𝒪[K]) (fun _ ↦ borel 𝒪[K])) (A n))
    (hdisj : Pairwise (Function.onFun Disjoint A)) :
    (localRingProdMeasure K m).real (⋃ n : ℕ, A n) =
      ∑' n : ℕ, (localRingProdMeasure K m).real (A n) := by
  let _ : MeasurableSpace 𝒪[K] := borel 𝒪[K]
  have _ := localRingProdMeasure_isProbabilityMeasure K m
  rw [measureReal_def, measure_iUnion hdisj hmeas,
    ENNReal.tsum_toReal_eq (fun n ↦ measure_ne_top _ (A n))]
  rfl

/-- Cardinality of the quotient $\mathcal{O}_K / \mathfrak{m}_K^k$ is $|\kappa_K|^k$. -/
theorem natCard_quotient_maximalIdeal_pow_localRing (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (k : ℕ) :
    Nat.card (𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K] ^ k) = Nat.card 𝓀[K] ^ k :=
  TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow k

/-- Exact Haar measure of the preimage in $\mathcal{O}_K^m$ of any set $S$ of congruence classes
modulo $\mathfrak{m}_K^k$. -/
theorem localRingProdMeasure_real_preimage_quotient (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (m k : ℕ)
    (S : Set (Fin m → (𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K] ^ k))) :
    (localRingProdMeasure K m).real
        {a : Fin m → 𝒪[K] |
          (fun i ↦ Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[K] ^ k) (a i)) ∈ S} =
      (Nat.card S : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ (m * k) := by
  let _ : MeasurableSpace 𝒪[K] := borel 𝒪[K]
  let _ : BorelSpace 𝒪[K] := ⟨rfl⟩
  let _ : BorelSpace (Fin m → 𝒪[K]) := ⟨measurableSpace_pi_localRing_eq_borel K m⟩
  have _ := localRingProdMeasure_isProbabilityMeasure K m
  have _ := localRingProdMeasure_isAddLeftInvariant K m
  let Ik : Ideal 𝒪[K] := IsLocalRing.maximalIdeal 𝒪[K] ^ k
  have _ : Finite (𝒪[K] ⧸ Ik) := Nat.finite_of_card_ne_zero <| by
    rw [natCard_quotient_maximalIdeal_pow_localRing]; exact pow_ne_zero k Nat.card_pos.ne'
  let φ : (Fin m → 𝒪[K]) →+ (Fin m → 𝒪[K] ⧸ Ik) :=
    AddMonoidHom.mk' (fun a i ↦ Ideal.Quotient.mk Ik (a i)) (fun _ _ ↦ by ext; simp)
  have hsurj : Function.Surjective φ := fun b ↦
    ⟨fun i ↦ (Ideal.Quotient.mk_surjective (b i)).choose,
     funext fun i ↦ (Ideal.Quotient.mk_surjective (b i)).choose_spec⟩
  have hIk_open : IsOpen (Ik : Set 𝒪[K]) := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    have hclosed : IsClosed (Ik : Set 𝒪[K]) := by
      rw [show (Ik : Set 𝒪[K]) = Set.range (fun x : 𝒪[K] ↦ ϖ ^ k * x) by
        ext; simp [Ik, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
          dvd_def, eq_comm]]
      exact (isCompact_range (continuous_const.mul continuous_id)).isClosed
    have _ : Ik.toAddSubgroup.FiniteIndex :=
      ⟨by change Nat.card (𝒪[K] ⧸ Ik) ≠ 0; rw [natCard_quotient_maximalIdeal_pow_localRing]
          exact pow_ne_zero k Nat.card_pos.ne'⟩
    exact Ik.toAddSubgroup.isOpen_of_isClosed_of_finiteIndex hclosed
  have hopen : IsOpen (φ.ker : Set (Fin m → 𝒪[K])) := by
    rw [show (φ.ker : Set (Fin m → 𝒪[K])) = Set.univ.pi fun _ ↦ (Ik : Set 𝒪[K]) by
      ext a; change φ a = 0 ↔ _; simp [φ, funext_iff, Ideal.Quotient.eq_zero_iff_mem]]
    exact isOpen_set_pi Set.finite_univ fun _ _ ↦ hIk_open
  have h := measureReal_preimage_surjective_addMonoidHom (localRingProdMeasure K m) φ hsurj
    hopen S
  have hcardQ : Nat.card (Fin m → 𝒪[K] ⧸ Ik) = Nat.card 𝓀[K] ^ (m * k) := by
    rw [Nat.card_pi]; simp [Ik, natCard_quotient_maximalIdeal_pow_localRing, ← pow_mul, mul_comm]
  rw [hcardQ, Nat.cast_pow] at h
  exact h

/-- Single-coordinate quotient coset measure formula on $\mathcal{O}_K$. -/
theorem localRingHaarMeasure_real_preimage_quotient (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (k : ℕ)
    (S : Set (𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K] ^ k)) :
    (localRingHaarMeasure K).real
        {x : 𝒪[K] | Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[K] ^ k) x ∈ S} =
      (Nat.card S : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ k := by
  let _ : MeasurableSpace 𝒪[K] := borel 𝒪[K]
  have _ := localRingHaarMeasure_isProbabilityMeasure K
  let e1 : (Fin 1 → 𝒪[K]) ≃ᵐ 𝒪[K] := MeasurableEquiv.funUnique (Fin 1) 𝒪[K]
  have hmp : MeasurePreserving e1 (localRingProdMeasure K 1) (localRingHaarMeasure K) := by
    rw [localRingProdMeasure_def]; exact measurePreserving_funUnique (localRingHaarMeasure K) _
  let S1 : Set (Fin 1 → (𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K] ^ k)) := {f | f 0 ∈ S}
  have hcard : Nat.card S1 = Nat.card S := Nat.card_congr
    ⟨fun f ↦ ⟨f.1 0, f.2⟩, fun x ↦ ⟨fun _ ↦ x.1, x.2⟩,
     fun _ ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl), fun _ ↦ rfl⟩
  have h1 := localRingProdMeasure_real_preimage_quotient K 1 k S1
  rw [one_mul, hcard] at h1
  rw [← h1, measureReal_def, measureReal_def, ← hmp.map_eq, e1.map_apply]; rfl

/-! ### $p$-adic Integers $\mathbb{Z}_p$ Haar Measure Specialization & Coset Bridges -/

/-- Normalized Borel Haar probability measure on $\mathbb{Z}_p$. -/
noncomputable def padicHaarMeasure (p : ℕ) [Fact p.Prime] : @Measure ℤ_[p] (borel ℤ_[p]) :=
  let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
  let _ : BorelSpace ℤ_[p] := ⟨rfl⟩
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts ℤ_[p])

/-- Unfolding equation for `padicHaarMeasure`. -/
theorem padicHaarMeasure_def (p : ℕ) [Fact p.Prime] :
    padicHaarMeasure p =
      (let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
       let _ : BorelSpace ℤ_[p] := ⟨rfl⟩
       Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts ℤ_[p])) := by rfl

/-- `padicHaarMeasure p` is an additive Haar measure on $\mathbb{Z}_p$. -/
theorem padicHaarMeasure_isAddHaarMeasure (p : ℕ) [Fact p.Prime] :
    @Measure.IsAddHaarMeasure ℤ_[p] _ _ (borel ℤ_[p]) (padicHaarMeasure p) := by
  let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
  let _ : BorelSpace ℤ_[p] := ⟨rfl⟩
  rw [padicHaarMeasure_def]; exact Measure.isAddHaarMeasure_addHaarMeasure _

/-- `padicHaarMeasure p` is left-addition invariant on $\mathbb{Z}_p$. -/
theorem padicHaarMeasure_isAddLeftInvariant (p : ℕ) [Fact p.Prime] :
    @Measure.IsAddLeftInvariant ℤ_[p] (borel ℤ_[p]) _ (padicHaarMeasure p) := by
  let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
  let _ : BorelSpace ℤ_[p] := ⟨rfl⟩
  have _ : Measure.IsAddHaarMeasure (padicHaarMeasure p) := padicHaarMeasure_isAddHaarMeasure p
  infer_instance

/-- `padicHaarMeasure p` is a probability measure on $\mathbb{Z}_p$. -/
theorem padicHaarMeasure_isProbabilityMeasure (p : ℕ) [Fact p.Prime] :
    @IsProbabilityMeasure ℤ_[p] (borel ℤ_[p]) (padicHaarMeasure p) := by
  let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
  let _ : BorelSpace ℤ_[p] := ⟨rfl⟩
  exact ⟨by rw [padicHaarMeasure_def]; exact Measure.addHaarMeasure_self⟩

/-- Product Haar probability measure on $\mathbb{Z}_p^m$. -/
noncomputable def padicProdMeasure (m p : ℕ) [Fact p.Prime] :
    @Measure (Fin m → ℤ_[p])
      (@MeasurableSpace.pi (Fin m) (fun _ ↦ ℤ_[p]) (fun _ ↦ borel ℤ_[p])) :=
  let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
  Measure.pi fun _ : Fin m ↦ padicHaarMeasure p

/-- Unfolding equation for `padicProdMeasure`. -/
theorem padicProdMeasure_def (m p : ℕ) [Fact p.Prime] :
    padicProdMeasure m p =
      (let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
       Measure.pi fun _ : Fin m ↦ padicHaarMeasure p) := by rfl

/-- By second countability of $\mathbb{Z}_p$, the product measurable space on $\mathbb{Z}_p^m$
coincides with the Borel $\sigma$-algebra `borel (Fin m → ℤ_[p])`. -/
theorem measurableSpace_pi_padic_eq_borel (m p : ℕ) [Fact p.Prime] :
    @MeasurableSpace.pi (Fin m) (fun _ ↦ ℤ_[p]) (fun _ ↦ borel ℤ_[p]) =
      borel (Fin m → ℤ_[p]) := by
  let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
  let _ : BorelSpace ℤ_[p] := ⟨rfl⟩
  exact BorelSpace.measurable_eq (α := Fin m → ℤ_[p])

/-- `padicProdMeasure m p` is a probability measure on $\mathbb{Z}_p^m$. -/
theorem padicProdMeasure_isProbabilityMeasure (m p : ℕ) [Fact p.Prime] :
    @IsProbabilityMeasure (Fin m → ℤ_[p])
      (@MeasurableSpace.pi (Fin m) (fun _ ↦ ℤ_[p]) (fun _ ↦ borel ℤ_[p]))
      (padicProdMeasure m p) := by
  let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
  have _ := padicHaarMeasure_isProbabilityMeasure p
  rw [padicProdMeasure_def]; infer_instance

/-- `padicProdMeasure m p` is left-addition invariant on $\mathbb{Z}_p^m$. -/
theorem padicProdMeasure_isAddLeftInvariant (m p : ℕ) [Fact p.Prime] :
    @Measure.IsAddLeftInvariant (Fin m → ℤ_[p])
      (@MeasurableSpace.pi (Fin m) (fun _ ↦ ℤ_[p]) (fun _ ↦ borel ℤ_[p])) _
      (padicProdMeasure m p) := by
  let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
  let _ : BorelSpace ℤ_[p] := ⟨rfl⟩
  have _ := padicHaarMeasure_isProbabilityMeasure p
  have _ := padicHaarMeasure_isAddLeftInvariant p
  rw [padicProdMeasure_def]; infer_instance

/-- Real-valued Haar measure $\mathrm{dioph}_m^r(\mathbb{Z}_p)$ of $D(r)$ $m$-tuples in
$\mathbb{Z}_p^m$. -/
noncomputable def diophPadic (m p : ℕ) [Fact p.Prime] (r : ℤ_[p]) : ℝ :=
  @diophMeasure ℤ_[p] _ (borel ℤ_[p]) (padicHaarMeasure p) m r

/-- Unfolding equation for `diophPadic`. -/
theorem diophPadic_def (m p : ℕ) [Fact p.Prime] (r : ℤ_[p]) :
    diophPadic m p r = @diophMeasure ℤ_[p] _ (borel ℤ_[p]) (padicHaarMeasure p) m r := by rfl

/-- `diophPadic m p r` equals the real measure of `diophTupleSet m r` under
`padicProdMeasure m p`. -/
theorem diophPadic_eq_prodMeasure_real (m p : ℕ) [Fact p.Prime] (r : ℤ_[p]) :
    diophPadic m p r = (padicProdMeasure m p).real (diophTupleSet m r) := by
  rw [diophPadic_def, padicProdMeasure_def, @diophMeasure_def ℤ_[p] _ (borel ℤ_[p])]

/-- Measurability of $\mathrm{Dioph}_m^r(\mathbb{Z}_p)$ in the product measurable space on
$\mathbb{Z}_p^m$. -/
theorem measurableSet_diophTupleSet_padic (m p : ℕ) [Fact p.Prime] (r : ℤ_[p]) :
    @MeasurableSet (Fin m → ℤ_[p])
      (@MeasurableSpace.pi (Fin m) (fun _ ↦ ℤ_[p]) (fun _ ↦ borel ℤ_[p]))
      (diophTupleSet m r) := by
  rw [measurableSpace_pi_padic_eq_borel]
  let _ : MeasurableSpace (Fin m → ℤ_[p]) := borel (Fin m → ℤ_[p])
  let _ : BorelSpace (Fin m → ℤ_[p]) := ⟨rfl⟩
  exact (isClosed_diophTupleSet m r).measurableSet

/-- Countable disjoint union formula for `(padicProdMeasure m p).real`. -/
theorem padicProdMeasure_real_iUnion_nat (m p : ℕ) [Fact p.Prime]
    {A : ℕ → Set (Fin m → ℤ_[p])}
    (hmeas : ∀ n, @MeasurableSet (Fin m → ℤ_[p])
      (@MeasurableSpace.pi (Fin m) (fun _ ↦ ℤ_[p]) (fun _ ↦ borel ℤ_[p])) (A n))
    (hdisj : Pairwise (Function.onFun Disjoint A)) :
    (padicProdMeasure m p).real (⋃ n : ℕ, A n) =
      ∑' n : ℕ, (padicProdMeasure m p).real (A n) := by
  let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
  have _ := padicProdMeasure_isProbabilityMeasure m p
  rw [measureReal_def, measure_iUnion hdisj hmeas,
    ENNReal.tsum_toReal_eq (fun n ↦ measure_ne_top _ (A n))]
  rfl

/-- `Padic.integerRingEquiv p : 𝒪[ℚ_[p]] ≃+* ℤ_[p]` is continuous. -/
theorem continuous_integerRingEquiv (p : ℕ) [Fact p.Prime] :
    Continuous (Padic.integerRingEquiv p) := by
  refine PadicInt.isOpenEmbedding_coe.isInducing.continuous_iff.mpr ?_
  have heq : ((Subtype.val : ℤ_[p] → ℚ_[p]) ∘ ⇑(Padic.integerRingEquiv p)) = Subtype.val := by
    ext x; exact Padic.coe_integerRingEquiv_apply p x
  change Continuous ((Subtype.val : ℤ_[p] → ℚ_[p]) ∘ ⇑(Padic.integerRingEquiv p))
  rw [heq]
  exact continuous_subtype_val

/-- `(Padic.integerRingEquiv p).symm : ℤ_[p] → 𝒪[ℚ_[p]]` is continuous. -/
theorem continuous_integerRingEquiv_symm (p : ℕ) [Fact p.Prime] :
    Continuous (Padic.integerRingEquiv p).symm := by
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  have heq : ((Subtype.val : 𝒪[ℚ_[p]] → ℚ_[p]) ∘ ⇑(Padic.integerRingEquiv p).symm) =
      Subtype.val := by
    ext x; exact Padic.coe_integerRingEquiv_symm_apply p x
  change Continuous ((Subtype.val : 𝒪[ℚ_[p]] → ℚ_[p]) ∘ ⇑(Padic.integerRingEquiv p).symm)
  rw [heq]
  exact PadicInt.isOpenEmbedding_coe.continuous

/-- `Padic.integerRingEquiv p` as a homeomorphism `𝒪[ℚ_[p]] ≃ₜ ℤ_[p]`. -/
noncomputable def integerRingHomeomorph (p : ℕ) [Fact p.Prime] : 𝒪[ℚ_[p]] ≃ₜ ℤ_[p] where
  toEquiv := (Padic.integerRingEquiv p).toEquiv
  continuous_toFun := continuous_integerRingEquiv p
  continuous_invFun := continuous_integerRingEquiv_symm p

/-- Unfolding equation for `integerRingHomeomorph` on elements. -/
@[simp, grind =]
theorem integerRingHomeomorph_apply (p : ℕ) [Fact p.Prime] (x : 𝒪[ℚ_[p]]) :
    integerRingHomeomorph p x = Padic.integerRingEquiv p x := by rfl

/-- Unfolding equation for `(integerRingHomeomorph p).symm` on elements. -/
@[simp, grind =]
theorem integerRingHomeomorph_symm_apply (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    (integerRingHomeomorph p).symm x = (Padic.integerRingEquiv p).symm x := by rfl

private noncomputable def integerRingMeasurableEquiv (p : ℕ) [Fact p.Prime] :
    @MeasurableEquiv 𝒪[ℚ_[p]] ℤ_[p] (borel 𝒪[ℚ_[p]]) (borel ℤ_[p]) :=
  let _ : MeasurableSpace 𝒪[ℚ_[p]] := borel 𝒪[ℚ_[p]]; let _ : BorelSpace 𝒪[ℚ_[p]] := ⟨rfl⟩
  let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]; let _ : BorelSpace ℤ_[p] := ⟨rfl⟩
  (integerRingHomeomorph p).toMeasurableEquiv

/-- By Haar probability uniqueness, `Padic.integerRingEquiv p` pushes `localRingHaarMeasure ℚ_[p]`
to `padicHaarMeasure p`. -/
theorem map_integerRingEquiv_localRingHaarMeasure (p : ℕ) [Fact p.Prime] :
    @Measure.map 𝒪[ℚ_[p]] ℤ_[p] (borel 𝒪[ℚ_[p]]) (borel ℤ_[p])
      (Padic.integerRingEquiv p) (localRingHaarMeasure ℚ_[p]) = padicHaarMeasure p := by
  let _ : MeasurableSpace 𝒪[ℚ_[p]] := borel 𝒪[ℚ_[p]]
  let _ : BorelSpace 𝒪[ℚ_[p]] := ⟨rfl⟩
  let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
  let _ : BorelSpace ℤ_[p] := ⟨rfl⟩
  have _ := localRingHaarMeasure_isProbabilityMeasure ℚ_[p]
  have _ := localRingHaarMeasure_isAddLeftInvariant ℚ_[p]
  have hm : Measurable (Padic.integerRingEquiv p : 𝒪[ℚ_[p]] → ℤ_[p]) :=
    (integerRingMeasurableEquiv p).measurable
  set ν : Measure ℤ_[p] := Measure.map (Padic.integerRingEquiv p) (localRingHaarMeasure ℚ_[p])
  have _ : IsProbabilityMeasure ν := inferInstance
  have _ : Measure.IsAddLeftInvariant ν := by
    refine ⟨fun c ↦ Measure.ext fun s hs ↦ ?_⟩
    obtain ⟨c₀, rfl⟩ := (Padic.integerRingEquiv p).surjective c
    have hadd : Measurable fun x : ℤ_[p] ↦ Padic.integerRingEquiv p c₀ + x :=
      (continuous_const.add continuous_id).measurable
    rw [Measure.map_apply hadd hs, Measure.map_apply hm (hadd hs), Measure.map_apply hm hs]
    have hpre : (fun x : 𝒪[ℚ_[p]] ↦ c₀ + x) ⁻¹' ((Padic.integerRingEquiv p) ⁻¹' s) =
        (Padic.integerRingEquiv p) ⁻¹'
          ((fun y : ℤ_[p] ↦ Padic.integerRingEquiv p c₀ + y) ⁻¹' s) := by
      ext x; simp [map_add]
    rw [← hpre, measure_preimage_add]
  symm
  rw [padicHaarMeasure_def]
  exact (Measure.addHaarMeasure_eq_iff (⊤ : TopologicalSpace.PositiveCompacts ℤ_[p]) ν).mpr
    (measure_univ (μ := ν))

/-- Product-level measure preservation of coordinatewise `Padic.integerRingEquiv p`. -/
theorem map_integerRingEquiv_localRingProdMeasure (m p : ℕ) [Fact p.Prime] :
    @Measure.map (Fin m → 𝒪[ℚ_[p]]) (Fin m → ℤ_[p])
      (@MeasurableSpace.pi (Fin m) (fun _ ↦ 𝒪[ℚ_[p]]) (fun _ ↦ borel 𝒪[ℚ_[p]]))
      (@MeasurableSpace.pi (Fin m) (fun _ ↦ ℤ_[p]) (fun _ ↦ borel ℤ_[p]))
      (fun a i ↦ Padic.integerRingEquiv p (a i)) (localRingProdMeasure ℚ_[p] m) =
      padicProdMeasure m p := by
  let _ : MeasurableSpace 𝒪[ℚ_[p]] := borel 𝒪[ℚ_[p]]
  let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
  have _ := localRingHaarMeasure_isProbabilityMeasure ℚ_[p]
  have _ := padicHaarMeasure_isProbabilityMeasure p
  have hmp : MeasurePreserving (fun (a : Fin m → 𝒪[ℚ_[p]]) i ↦ Padic.integerRingEquiv p (a i))
      (localRingProdMeasure ℚ_[p] m) (padicProdMeasure m p) := by
    rw [localRingProdMeasure_def, padicProdMeasure_def]
    exact measurePreserving_pi (fun _ : Fin m ↦ localRingHaarMeasure ℚ_[p])
      (fun _ : Fin m ↦ padicHaarMeasure p)
      (fun _ ↦ ⟨(integerRingMeasurableEquiv p).measurable,
        map_integerRingEquiv_localRingHaarMeasure p⟩)
  exact hmp.map_eq

/-- Exact agreement between `diophPadic` on $\mathbb{Z}_p$ and `diophLocalRing` on
$\mathcal{O}_{\mathbb{Q}_p}$. -/
theorem diophPadic_eq_diophLocalRing (m p : ℕ) [Fact p.Prime] (r : ℤ_[p]) :
    diophPadic m p r = diophLocalRing ℚ_[p] m ((Padic.integerRingEquiv p).symm r) := by
  let _ : MeasurableSpace 𝒪[ℚ_[p]] := borel 𝒪[ℚ_[p]]
  let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
  have _ := localRingHaarMeasure_isProbabilityMeasure ℚ_[p]
  symm
  rw [diophLocalRing_def, diophPadic_def]
  have h := diophMeasure_ringEquiv (μ := localRingHaarMeasure ℚ_[p]) (ν := padicHaarMeasure p)
    (Padic.integerRingEquiv p) (integerRingMeasurableEquiv p).measurable
    (integerRingMeasurableEquiv p).symm.measurable
    (map_integerRingEquiv_localRingHaarMeasure p) m ((Padic.integerRingEquiv p).symm r)
  simpa using h

/-- Exact Haar measure of `PadicInt.toZModPow k` congruence-class preimages in $\mathbb{Z}_p^m$. -/
theorem padicProdMeasure_real_preimage_toZModPow (m p : ℕ) [Fact p.Prime] (k : ℕ)
    (S : Set (Fin m → ZMod (p ^ k))) :
    (padicProdMeasure m p).real
        {a : Fin m → ℤ_[p] | (fun i ↦ PadicInt.toZModPow k (a i)) ∈ S} =
      (Nat.card S : ℝ) / (p : ℝ) ^ (m * k) := by
  let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
  let _ : BorelSpace ℤ_[p] := ⟨rfl⟩
  let _ : BorelSpace (Fin m → ℤ_[p]) := ⟨measurableSpace_pi_padic_eq_borel m p⟩
  have _ := padicProdMeasure_isProbabilityMeasure m p
  have _ := padicProdMeasure_isAddLeftInvariant m p
  have _ : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  let φ : (Fin m → ℤ_[p]) →+ (Fin m → ZMod (p ^ k)) :=
    AddMonoidHom.mk' (fun a i ↦ PadicInt.toZModPow k (a i)) (fun _ _ ↦ by ext; simp)
  have hsurj : Function.Surjective φ := fun b ↦
    ⟨fun i ↦ (ZMod.ringHom_surjective (PadicInt.toZModPow k) (b i)).choose,
     funext fun i ↦ (ZMod.ringHom_surjective (PadicInt.toZModPow k) (b i)).choose_spec⟩
  have hopen : IsOpen (φ.ker : Set (Fin m → ℤ_[p])) :=
    (isOpen_discrete ({0} : Set _)).preimage
      (continuous_pi fun i ↦ (PadicInt.continuous_toZModPow k).comp (continuous_apply i))
  have h := measureReal_preimage_surjective_addMonoidHom (padicProdMeasure m p) φ hsurj hopen S
  have hcardQ : Nat.card (Fin m → ZMod (p ^ k)) = p ^ (m * k) := by
    rw [Nat.card_pi]; simp [← pow_mul, mul_comm]
  rw [hcardQ, Nat.cast_pow] at h
  exact h

/-- Finset-filter version of `padicProdMeasure_real_preimage_toZModPow`. -/
theorem padicProdMeasure_real_preimage_toZModPow_filter (m p : ℕ) [Fact p.Prime] (k : ℕ)
    (P : (Fin m → ZMod (p ^ k)) → Prop) [DecidablePred P] :
    (padicProdMeasure m p).real
        {a : Fin m → ℤ_[p] | P (fun i ↦ PadicInt.toZModPow k (a i))} =
      ((Finset.univ.filter P).card : ℝ) / (p : ℝ) ^ (m * k) := by
  have _ : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  change (padicProdMeasure m p).real
      {a : Fin m → ℤ_[p] | (fun i ↦ PadicInt.toZModPow k (a i)) ∈ {b | P b}} = _
  rw [padicProdMeasure_real_preimage_toZModPow m p k {b | P b}]
  congr 1
  have hequiv : {b : Fin m → ZMod (p ^ k) | P b} ≃ {b // b ∈ Finset.univ.filter P} :=
    ⟨fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
     fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Exact Haar measure of `PadicInt.toZMod` congruence-class preimages in $\mathbb{Z}_p^m$. -/
theorem padicProdMeasure_real_preimage_toZMod (m p : ℕ) [Fact p.Prime]
    (S : Set (Fin m → ZMod p)) :
    (padicProdMeasure m p).real
        {a : Fin m → ℤ_[p] | (fun i ↦ PadicInt.toZMod (a i)) ∈ S} =
      (Nat.card S : ℝ) / (p : ℝ) ^ m := by
  let e1 : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
  have hto1 (x : ℤ_[p]) : e1 (PadicInt.toZModPow 1 x) = PadicInt.toZMod x := by
    rw [← PadicInt.cast_toZModPow_eq_toZMod (p := p) (n := 1) one_ne_zero x,
      PadicInt.toZModPow_eq_natCast_appr x 1, map_natCast,
      ZMod.cast_natCast (dvd_pow_self p one_ne_zero)]
  let S1 : Set (Fin m → ZMod (p ^ 1)) := {b | (fun i ↦ e1 (b i)) ∈ S}
  have hset : {a : Fin m → ℤ_[p] | (fun i ↦ PadicInt.toZMod (a i)) ∈ S} =
      {a : Fin m → ℤ_[p] | (fun i ↦ PadicInt.toZModPow 1 (a i)) ∈ S1} := by
    ext a; simp only [Set.mem_ofPred_eq, S1, hto1]
  have hcard : Nat.card S1 = Nat.card S := Nat.card_congr
    ⟨fun x ↦ ⟨fun i ↦ e1 (x.1 i), x.2⟩,
     fun y ↦ ⟨fun i ↦ e1.symm (y.1 i), by
       change (fun i ↦ e1 (e1.symm (y.1 i))) ∈ S
       simp [y.2]⟩,
     fun x ↦ Subtype.ext (funext fun i ↦ e1.symm_apply_apply (x.1 i)),
     fun y ↦ Subtype.ext (funext fun i ↦ e1.apply_symm_apply (y.1 i))⟩
  rw [hset, padicProdMeasure_real_preimage_toZModPow m p 1 S1, mul_one, hcard]

/-! ### Local Square Characterizations in $\mathcal{O}_K$, $\mathbb{Z}_2$, and Odd $\mathbb{Z}_p$ -/

/-- An element of $\mathcal{O}_K$ is a square in $\mathcal{O}_K$ if and only if its image in $K$
is a square in $K$. -/
theorem isSquare_coe_localRing_iff {K : Type*} [Field K] [ValuativeRel K]
    (x : 𝒪[K]) : IsSquare (x : K) ↔ IsSquare x := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ⟨(y : K), by exact_mod_cast hy⟩⟩
  refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
  rw [Valuation.mem_integer_iff, ← pow_le_one_iff two_ne_zero, ← map_pow, sq, ← hy]
  exact x.2

/-- When $\mathrm{char}\,\kappa_K \ne 2$, $2$ is a unit in $\mathcal{O}_K$. -/
theorem isUnit_two_localRing_of_ringChar_ne_two {K : Type*} [Field K] [ValuativeRel K]
    (hchar : ringChar 𝓀[K] ≠ 2) : IsUnit (2 : 𝒪[K]) := by
  have h2 : ¬ ringChar 𝓀[K] ∣ 2 := fun hdvd ↦ by
    rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two _ hdvd with h1 | h2
    · exact CharP.ringChar_ne_one h1
    · exact hchar h2
  simpa using (IsLocalRing.isUnit_natCast_iff_not_dvd (R := 𝒪[K]) (n := 2)).mpr h2

/-- For a unit $x \in \mathcal{O}_K^\times$ in odd residue characteristic
($\mathrm{char}\,\kappa_K \ne 2$), $x$ is a square in $\mathcal{O}_K$ if and only if its residue in
$\kappa_K$ is a square. -/
theorem isSquare_localRing_of_isUnit_iff {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (hchar : ringChar 𝓀[K] ≠ 2) {x : 𝒪[K]} (hx : IsUnit x) :
    IsSquare x ↔ IsSquare (IsLocalRing.residue 𝒪[K] x) := by
  obtain ⟨u, rfl⟩ := hx
  have h2 : IsUnit (2 : 𝒪[K]) := isUnit_two_localRing_of_ringChar_ne_two hchar
  have hL : IsSquare (u : 𝒪[K]) ↔ IsSquare (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u) := by
    rw [← Units.isSquare_coe_iff (a := Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u)]
    exact (isSquare_coe_localRing_iff (u : 𝒪[K])).symm
  rw [hL, TauCeti.isSquare_unitsMap_subtype_iff h2 u, ← Units.isSquare_coe_iff]
  rfl

/-- Uniformizer-unit square characterization in $\mathcal{O}_K$ for odd residue characteristic:
for a uniformizer $\pi$ and unit $u \in \mathcal{O}_K^\times$, $\pi^n u$ is a square in
$\mathcal{O}_K$ if and only if $n$ is even and $\overline{u}$ is a square in $\kappa_K$. -/
theorem isSquare_pow_uniformizer_mul_unit_iff {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (hchar : ringChar 𝓀[K] ≠ 2) {π : 𝒪[K]} (hπ : Irreducible π) (n : ℕ) (u : 𝒪[K]ˣ) :
    IsSquare (π ^ n * (u : 𝒪[K])) ↔
      Even n ∧ IsSquare (IsLocalRing.residue 𝒪[K] (u : 𝒪[K])) := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨⟨k, hk⟩, husq⟩ ↦ ?_⟩
  · have hy0 : y ≠ 0 := fun h0 ↦ by
      have hp0 : π ^ n * (u : 𝒪[K]) ≠ 0 := mul_ne_zero (pow_ne_zero n hπ.ne_zero) u.ne_zero
      exact hp0 (by simp [hy, h0])
    obtain ⟨k, v, hyv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy0 hπ
    have hmul : (u : 𝒪[K]) * π ^ n = ((v * v : 𝒪[K]ˣ) : 𝒪[K]) * π ^ (2 * k) := by
      calc (u : 𝒪[K]) * π ^ n = π ^ n * (u : 𝒪[K]) := mul_comm _ _
        _ = y * y := hy
        _ = ((v : 𝒪[K]) * π ^ k) * ((v : 𝒪[K]) * π ^ k) := by rw [← hyv]
        _ = ((v * v : 𝒪[K]ˣ) : 𝒪[K]) * π ^ (2 * k) := by push_cast; ring
    have hn : n = 2 * k := by
      have hv1 := IsDiscreteValuationRing.addVal_def (π ^ n * (u : 𝒪[K])) u hπ n (mul_comm _ _)
      have hv2 := IsDiscreteValuationRing.addVal_def (π ^ n * (u : 𝒪[K])) (v * v) hπ (2 * k)
        (by rw [mul_comm, hmul])
      exact Nat.cast_injective (hv1.symm.trans hv2)
    subst hn
    have huv : (u : 𝒪[K]) = (v : 𝒪[K]) * (v : 𝒪[K]) :=
      mul_right_cancel₀ (pow_ne_zero (2 * k) hπ.ne_zero) hmul
    exact ⟨⟨k, by omega⟩, (isSquare_localRing_of_isUnit_iff hchar u.isUnit).mp ⟨(v : 𝒪[K]), huv⟩⟩
  · obtain ⟨w, hw⟩ := (isSquare_localRing_of_isUnit_iff hchar u.isUnit).mpr husq
    exact ⟨π ^ k * w, by rw [hk, hw]; ring⟩

/-- Valuation-and-unit decomposition characterization of nonzero squares in $\mathcal{O}_K$ for
odd residue characteristic. -/
theorem isSquare_localRing_of_ne_zero_iff {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (hchar : ringChar 𝓀[K] ≠ 2) {π : 𝒪[K]} (hπ : Irreducible π) {x : 𝒪[K]} (hx : x ≠ 0) :
    IsSquare x ↔
      ∃ (n : ℕ) (u : 𝒪[K]ˣ), x = π ^ n * (u : 𝒪[K]) ∧
        IsDiscreteValuationRing.addVal 𝒪[K] x = n ∧
        Even n ∧ IsSquare (IsLocalRing.residue 𝒪[K] (u : 𝒪[K])) := by
  obtain ⟨n, u, hxu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hπ
  have hx' : x = π ^ n * (u : 𝒪[K]) := by rw [hxu, mul_comm]
  have hval := IsDiscreteValuationRing.addVal_def x u hπ n hxu
  refine ⟨fun hsq ↦ ?_, fun ⟨m, v, hxv, _, hm, hvsq⟩ ↦ ?_⟩
  · rw [hx', isSquare_pow_uniformizer_mul_unit_iff hchar hπ n u] at hsq
    exact ⟨n, u, hx', hval, hsq.1, hsq.2⟩
  · rw [hxv]; exact (isSquare_pow_uniformizer_mul_unit_iff hchar hπ m v).mpr ⟨hm, hvsq⟩

/-- Modulo $\mathfrak{m}_K^{2k+1}$ characterization of squares of exact valuation $2k$ in
$\mathcal{O}_K$ when $\mathrm{char}\,\kappa_K \ne 2$. -/
theorem addVal_eq_two_mul_and_isSquare_localRing_iff {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (hchar : ringChar 𝓀[K] ≠ 2) {π : 𝒪[K]} (hπ : Irreducible π) (k : ℕ) (x : 𝒪[K]) :
    (IsDiscreteValuationRing.addVal 𝒪[K] x = (2 * k : ℕ) ∧ IsSquare x) ↔
      ∃ u : 𝒪[K], IsLocalRing.residue 𝒪[K] u ≠ 0 ∧
        IsSquare (IsLocalRing.residue 𝒪[K] u) ∧
        x - π ^ (2 * k) * u ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ (2 * k + 1) := by
  constructor
  · rintro ⟨hval, hsq⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [IsDiscreteValuationRing.addVal_zero] at hval
      exact absurd hval.symm WithTop.coe_ne_top
    obtain ⟨n, u, hxu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hπ
    have hn : n = 2 * k := Nat.cast_injective
      ((IsDiscreteValuationRing.addVal_def x u hπ n hxu).symm.trans hval)
    subst hn
    have hx' : x = π ^ (2 * k) * (u : 𝒪[K]) := by rw [hxu, mul_comm]
    have husq := ((isSquare_pow_uniformizer_mul_unit_iff hchar hπ (2 * k) u).mp (hx' ▸ hsq)).2
    exact ⟨(u : 𝒪[K]), (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr u.isUnit, husq,
      by rw [hx', sub_self]; exact zero_mem _⟩
  · rintro ⟨u, hune, husq, hmem⟩
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
    obtain ⟨z, hz⟩ := hmem
    have hxz : x = π ^ (2 * k) * (u + π * z) := by linear_combination hz
    have hres_eq : IsLocalRing.residue 𝒪[K] (u + π * z) = IsLocalRing.residue 𝒪[K] u := by
      simp [map_add, map_mul, (hπ.residue_eq_zero_iff_dvd π).mpr dvd_rfl]
    obtain ⟨w, hw⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (hres_eq ▸ hune)
    refine ⟨IsDiscreteValuationRing.addVal_def x w hπ (2 * k) (by rw [hxz, ← hw, mul_comm]), ?_⟩
    rw [hxz, ← hw]
    exact (isSquare_pow_uniformizer_mul_unit_iff hchar hπ (2 * k) w).mpr
      ⟨⟨k, by omega⟩, by rwa [hw, hres_eq]⟩

/-- For a $2$-adic integer $u \in \mathbb{Z}_2$ that is a unit, $u$ is a square in $\mathbb{Z}_2$
if and only if $u \equiv 1 \pmod 8$. -/
theorem isSquare_padicInt_two_of_isUnit_iff {u : ℤ_[2]} (hu : IsUnit u) :
    IsSquare u ↔ PadicInt.toZModPow 3 u = 1 := by
  simpa using PadicInt.isSquare_mul_iff_toZModPow_three_eq (a := u) (c := 1) hu isUnit_one

/-- A $p$-adic integer $x$ is a unit if and only if `PadicInt.toZMod x ≠ 0`. -/
theorem isUnit_padicInt_iff_toZMod_ne_zero {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} :
    IsUnit x ↔ PadicInt.toZMod x ≠ 0 := by
  rw [← not_iff_not, not_not, PadicInt.not_isUnit_iff_dvd, PadicInt.toZMod_eq_zero_iff_dvd]

/-- A $p$-adic integer $x$ is a unit if and only if $x \ne 0$ and `x.valuation = 0`. -/
theorem isUnit_padicInt_iff_ne_zero_and_valuation_eq_zero {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} :
    IsUnit x ↔ x ≠ 0 ∧ x.valuation = 0 := by
  refine ⟨fun hx ↦ ⟨hx.ne_zero, PadicInt.valuation_eq_zero_of_isUnit hx⟩, fun ⟨hx0, hv⟩ ↦ ?_⟩
  rw [PadicInt.isUnit_iff, PadicInt.norm_eq_zpow_neg_valuation hx0, hv]; simp

/-- In $\mathbb{Z}_2$, an element $x$ satisfies $x \ne 0$, $v_2(x) = 2k$, and
$x \in \square(\mathbb{Z}_2)$ if and only if $x \equiv 2^{2k} \pmod{2^{2k+3}}$. -/
theorem ne_zero_and_valuation_eq_two_mul_and_isSquare_padicInt_two_iff (k : ℕ) (x : ℤ_[2]) :
    (x ≠ 0 ∧ x.valuation = 2 * k ∧ IsSquare x) ↔
      PadicInt.toZModPow (2 * k + 3) x = (2 : ZMod (2 ^ (2 * k + 3))) ^ (2 * k) := by
  constructor
  · rintro ⟨hx0, hval, ⟨y, rfl⟩⟩
    have hy0 : y ≠ 0 := fun hy ↦ hx0 (by simp [hy])
    have hyval : y.valuation = k := by have := PadicInt.valuation_mul hy0 hy0; omega
    have hy_spec : y = (PadicInt.unitCoeff hy0 : ℤ_[2]) * (2 : ℤ_[2]) ^ k := by
      simpa [hyval] using PadicInt.unitCoeff_spec hy0
    obtain ⟨w, hw⟩ := PadicInt.eight_dvd_sq_sub_one_of_isUnit (PadicInt.unitCoeff hy0).isUnit
    have hdvd : (2 : ℤ_[2]) ^ (2 * k + 3) ∣ y * y - (2 : ℤ_[2]) ^ (2 * k) := by
      refine ⟨w, ?_⟩
      calc y * y - (2 : ℤ_[2]) ^ (2 * k)
          = ((PadicInt.unitCoeff hy0 : ℤ_[2]) * (2 : ℤ_[2]) ^ k) *
              ((PadicInt.unitCoeff hy0 : ℤ_[2]) * (2 : ℤ_[2]) ^ k) - (2 : ℤ_[2]) ^ (2 * k) := by
              nth_rw 1 [hy_spec]; nth_rw 2 [hy_spec]
        _ = ((PadicInt.unitCoeff hy0 : ℤ_[2]) ^ 2 - 1) * (2 : ℤ_[2]) ^ (2 * k) := by ring
        _ = 8 * w * (2 : ℤ_[2]) ^ (2 * k) := by rw [hw]
        _ = (2 : ℤ_[2]) ^ (2 * k + 3) * w := by ring
    have heq := (PadicInt.toZModPow_eq_iff_dvd_sub (2 * k + 3)
      (x := (2 : ℤ_[2]) ^ (2 * k)) (y := y * y)).mpr hdvd
    simpa [map_pow, map_ofNat] using heq.symm
  · intro hmod
    have hx0 : x ≠ 0 := by
      rintro rfl; rw [map_zero] at hmod
      have hcast : (((2 ^ (2 * k) : ℕ) : ZMod (2 ^ (2 * k + 3)))) = 0 := by
        simpa [Nat.cast_pow] using hmod.symm
      exact absurd (Nat.le_of_dvd (by positivity) ((ZMod.natCast_eq_zero_iff _ _).mp hcast))
        (not_le_of_gt (Nat.pow_lt_pow_right (by norm_num) (by omega)))
    obtain ⟨w, hw⟩ : (2 : ℤ_[2]) ^ (2 * k + 3) ∣ x - (2 : ℤ_[2]) ^ (2 * k) :=
      (PadicInt.toZModPow_eq_iff_dvd_sub (2 * k + 3)).mp (by
        simpa [map_pow, map_ofNat] using hmod.symm)
    have hx_eq : x = ((2 : ℕ) : ℤ_[2]) ^ (2 * k) * (1 + 8 * w) := by
      push_cast; linear_combination hw
    have hu : IsUnit (1 + 8 * w) := PadicInt.isUnit_one_add_of_dvd ⟨4 * w, by ring⟩
    have hu_mod : PadicInt.toZModPow 3 (1 + 8 * w) = 1 := by
      have heq := (PadicInt.toZModPow_eq_iff_dvd_sub 3 (x := 1) (y := 1 + 8 * w)).mpr ⟨w, by ring⟩
      simpa using heq.symm
    obtain ⟨z, hz⟩ : IsSquare (1 + 8 * w) :=
      (isSquare_padicInt_two_of_isUnit_iff hu).mpr hu_mod
    have hx_sq : IsSquare x := ⟨(2 : ℤ_[2]) ^ k * z, by rw [hx_eq, hz]; push_cast; ring⟩
    have hx_val : x.valuation = 2 * k := by
      rw [hx_eq, PadicInt.valuation_mul (pow_ne_zero _ (by norm_num)) hu.ne_zero,
        PadicInt.valuation_pow, PadicInt.valuation_p, mul_one,
        PadicInt.valuation_eq_zero_of_isUnit hu, add_zero]
    exact ⟨hx0, hx_val, hx_sq⟩

/-- For $k \ge 1$, `x.valuation = 2 * k` automatically implies $x \ne 0$, so
`(x.valuation = 2 * k ∧ IsSquare x) ↔ PadicInt.toZModPow (2 * k + 3) x = 2 ^ (2 * k)`. -/
theorem valuation_eq_two_mul_and_isSquare_padicInt_two_iff_of_pos {k : ℕ} (hk : 0 < k)
    (x : ℤ_[2]) :
    (x.valuation = 2 * k ∧ IsSquare x) ↔
      PadicInt.toZModPow (2 * k + 3) x = (2 : ZMod (2 ^ (2 * k + 3))) ^ (2 * k) := by
  rw [← ne_zero_and_valuation_eq_two_mul_and_isSquare_padicInt_two_iff]
  refine ⟨fun ⟨hv, hsq⟩ ↦ ⟨?_, hv, hsq⟩, fun ⟨_, hv, hsq⟩ ↦ ⟨hv, hsq⟩⟩
  rintro rfl; simp only [PadicInt.valuation_zero] at hv; omega

/-- Residue characteristic of $\mathbb{Q}_p$ equals $p$. -/
theorem ringChar_residueField_padic (p : ℕ) [Fact p.Prime] :
    ringChar 𝓀[ℚ_[p]] = p := by
  let _ : Fintype 𝓀[ℚ_[p]] := Fintype.ofFinite 𝓀[ℚ_[p]]
  have hcard : Fintype.card 𝓀[ℚ_[p]] = p := by
    rw [← Nat.card_eq_fintype_card]; exact Padic.natCard_residueField p
  obtain ⟨n, _, hn⟩ := FiniteField.card 𝓀[ℚ_[p]] (ringChar 𝓀[ℚ_[p]])
  have hdvd' : ringChar 𝓀[ℚ_[p]] ∣ Fintype.card 𝓀[ℚ_[p]] := by
    rw [hn]; exact dvd_pow_self _ n.ne_zero
  have hdvd : ringChar 𝓀[ℚ_[p]] ∣ p := by rwa [hcard] at hdvd'
  exact ((Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd).resolve_left CharP.ringChar_ne_one

/-- Canonical ring isomorphism $\kappa_{\mathbb{Q}_p} \simeq+* \mathbb{Z}/p\mathbb{Z}$ sending
the residue of $(`Padic.integerRingEquiv p`).symm x` to `PadicInt.toZMod x`. -/
noncomputable def padicResidueEquivZMod (p : ℕ) [Fact p.Prime] :
    𝓀[ℚ_[p]] ≃+* ZMod p :=
  (IsLocalRing.ResidueField.mapEquiv (Padic.integerRingEquiv p)).trans PadicInt.residueField

/-- Compatibility of `padicResidueEquivZMod` with `IsLocalRing.residue` and `PadicInt.toZMod`. -/
theorem padicResidueEquivZMod_symm_residue (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    padicResidueEquivZMod p (IsLocalRing.residue 𝒪[ℚ_[p]] ((Padic.integerRingEquiv p).symm x)) =
      PadicInt.toZMod x := by
  change PadicInt.residueField
    (IsLocalRing.ResidueField.map (Padic.integerRingEquiv p : 𝒪[ℚ_[p]] →+* ℤ_[p])
      (IsLocalRing.residue 𝒪[ℚ_[p]] ((Padic.integerRingEquiv p).symm x))) = _
  rw [IsLocalRing.ResidueField.map_residue]
  have h : (Padic.integerRingEquiv p : 𝒪[ℚ_[p]] →+* ℤ_[p]) ((Padic.integerRingEquiv p).symm x) =
      x := (Padic.integerRingEquiv p).apply_symm_apply x
  rw [h]; rfl

/-- For an odd prime $p$ and a unit $u \in \mathbb{Z}_p$, $u$ is a square in $\mathbb{Z}_p$ if and
only if `PadicInt.toZMod u` is a square in `ZMod p`. -/
theorem isSquare_padicInt_of_odd_of_isUnit_iff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {u : ℤ_[p]} (hu : IsUnit u) :
    IsSquare u ↔ IsSquare (PadicInt.toZMod u) := by
  have hchar : ringChar 𝓀[ℚ_[p]] ≠ 2 := by rw [ringChar_residueField_padic p]; exact hp
  let uO : 𝒪[ℚ_[p]] := (Padic.integerRingEquiv p).symm u
  have huO : IsUnit uO := hu.map (Padic.integerRingEquiv p).symm
  have hsq1 : IsSquare u ↔ IsSquare uO :=
    ⟨fun ⟨s, hs⟩ ↦ ⟨(Padic.integerRingEquiv p).symm s, by simp [uO, ← map_mul, hs]⟩,
     fun ⟨t, ht⟩ ↦ ⟨Padic.integerRingEquiv p t, by
       simpa [uO, map_mul] using congrArg (Padic.integerRingEquiv p) ht⟩⟩
  rw [hsq1, isSquare_localRing_of_isUnit_iff hchar huO, ← padicResidueEquivZMod_symm_residue p u]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨padicResidueEquivZMod p s, by rw [← map_mul]; exact congrArg _ hs⟩,
    fun ⟨t, ht⟩ ↦ ⟨(padicResidueEquivZMod p).symm t,
      (padicResidueEquivZMod p).injective (by rw [map_mul, RingEquiv.apply_symm_apply]; exact ht)⟩⟩

/-- Full square characterization for nonzero elements of $\mathbb{Z}_p$ when $p \ne 2$. -/
theorem isSquare_padicInt_of_odd_of_ne_zero_iff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {x : ℤ_[p]} (hx : x ≠ 0) :
    IsSquare x ↔
      Even x.valuation ∧ IsSquare (PadicInt.toZMod (PadicInt.unitCoeff hx : ℤ_[p])) := by
  set u : ℤ_[p]ˣ := PadicInt.unitCoeff hx
  have hx_eq : x = (p : ℤ_[p]) ^ x.valuation * (u : ℤ_[p]) := by
    rw [mul_comm]; exact PadicInt.unitCoeff_spec hx
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨⟨k, hk⟩, husq⟩ ↦ ?_⟩
  · have hy0 : y ≠ 0 := fun h ↦ hx (by simp [hy, h])
    have hval : x.valuation = 2 * y.valuation := by
      rw [hy, PadicInt.valuation_mul hy0 hy0]; omega
    refine ⟨⟨y.valuation, by omega⟩, ?_⟩
    set uy : ℤ_[p]ˣ := PadicInt.unitCoeff hy0
    have hy_eq : y = (uy : ℤ_[p]) * (p : ℤ_[p]) ^ y.valuation := PadicInt.unitCoeff_spec hy0
    have hmul : (p : ℤ_[p]) ^ (2 * y.valuation) * (u : ℤ_[p]) =
        (p : ℤ_[p]) ^ (2 * y.valuation) * ((uy : ℤ_[p]) * (uy : ℤ_[p])) := by
      calc (p : ℤ_[p]) ^ (2 * y.valuation) * (u : ℤ_[p]) = y * y := by rw [← hval, ← hx_eq, hy]
        _ = ((uy : ℤ_[p]) * (p : ℤ_[p]) ^ y.valuation) *
              ((uy : ℤ_[p]) * (p : ℤ_[p]) ^ y.valuation) := by nth_rw 1 [hy_eq]; nth_rw 2 [hy_eq]
        _ = _ := by ring
    have hp0 : (p : ℤ_[p]) ^ (2 * y.valuation) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    exact (isSquare_padicInt_of_odd_of_isUnit_iff hp u.isUnit).mp
      ⟨(uy : ℤ_[p]), mul_left_cancel₀ hp0 hmul⟩
  · obtain ⟨w, hw⟩ := (isSquare_padicInt_of_odd_of_isUnit_iff hp u.isUnit).mpr husq
    exact ⟨(p : ℤ_[p]) ^ k * w, by rw [hx_eq, hk, hw]; ring⟩

/-- Modulo $p^{2k+1}$ characterization of squares of exact valuation $2k$ in $\mathbb{Z}_p$ for
an odd prime $p$. -/
theorem ne_zero_and_valuation_eq_two_mul_and_isSquare_padicInt_of_odd_iff
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (k : ℕ) (x : ℤ_[p]) :
    (x ≠ 0 ∧ x.valuation = 2 * k ∧ IsSquare x) ↔
      ∃ b : ZMod p, b ≠ 0 ∧ IsSquare b ∧
        ∃ u : ℤ_[p], PadicInt.toZMod u = b ∧
          PadicInt.toZModPow (2 * k + 1) x =
            PadicInt.toZModPow (2 * k + 1) ((p : ℤ_[p]) ^ (2 * k) * u) := by
  constructor
  · rintro ⟨hx0, hval, hsq⟩
    obtain ⟨_, husq⟩ := (isSquare_padicInt_of_odd_of_ne_zero_iff hp hx0).mp hsq
    set u : ℤ_[p]ˣ := PadicInt.unitCoeff hx0
    have hx_eq : x = (p : ℤ_[p]) ^ (2 * k) * (u : ℤ_[p]) := by
      rw [← hval, mul_comm]; exact PadicInt.unitCoeff_spec hx0
    exact ⟨PadicInt.toZMod (u : ℤ_[p]), isUnit_padicInt_iff_toZMod_ne_zero.mp u.isUnit,
      husq, (u : ℤ_[p]), rfl, by rw [hx_eq]⟩
  · rintro ⟨b, hb0, hbsq, u, hub, hmod⟩
    obtain ⟨z, hz⟩ : (p : ℤ_[p]) ^ (2 * k + 1) ∣ x - (p : ℤ_[p]) ^ (2 * k) * u :=
      (PadicInt.toZModPow_eq_iff_dvd_sub (2 * k + 1)).mp hmod.symm
    have hx_eq : x = (p : ℤ_[p]) ^ (2 * k) * (u + (p : ℤ_[p]) * z) := by linear_combination hz
    have hto : PadicInt.toZMod (u + (p : ℤ_[p]) * z) = b := by
      simp [map_add, map_mul, (PadicInt.toZMod_eq_zero_iff_dvd _).mpr dvd_rfl, hub]
    have hw_unit : IsUnit (u + (p : ℤ_[p]) * z) :=
      isUnit_padicInt_iff_toZMod_ne_zero.mpr (hto ▸ hb0)
    obtain ⟨w, hw⟩ : IsSquare (u + (p : ℤ_[p]) * z) :=
      (isSquare_padicInt_of_odd_of_isUnit_iff hp hw_unit).mpr (hto ▸ hbsq)
    have hp_ne : (p : ℤ_[p]) ^ (2 * k) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    have hx_val : x.valuation = 2 * k := by
      rw [hx_eq, PadicInt.valuation_mul hp_ne hw_unit.ne_zero, PadicInt.valuation_pow,
        PadicInt.valuation_p, mul_one, PadicInt.valuation_eq_zero_of_isUnit hw_unit, add_zero]
    exact ⟨hx_eq ▸ mul_ne_zero hp_ne hw_unit.ne_zero, hx_val,
      ⟨(p : ℤ_[p]) ^ k * w, by rw [hx_eq, hw]; ring⟩⟩

end Papers.arxiv_1902_09048

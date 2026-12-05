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

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Papers.arxiv_1902_09048.Defs

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Quadratic Characters, Primitive $D(r)$ Tuples, and Residue Reduction

This module formalizes finite-field and residue-field quadratic characters, primitive $D(r)$
$m$-tuples $\widetilde{\mathrm{Dioph}}_m^r(R)$ and their product measures
$\widetilde{\mathrm{dioph}}_m^r(R)$ (`arXiv:1902.09048v1`), exact residue-reduction identities in
odd residue characteristic, quantitative discrepancy bounds between $\mathrm{dioph}_m^r$ and
$\widetilde{\mathrm{dioph}}_m^r$ (and between $\mathcal{O}_K$ / $\mathbb{Z}_p$ and
$\kappa_K$ / $\mathbb{F}_p$), and zero-shift ($r = 0$) unit-coset lower bounds,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1902_09048.finQuadChar`, `Papers.arxiv_1902_09048.card_isSquare_ne_zero_eq`,
  `Papers.arxiv_1902_09048.card_not_isSquare_eq`,
  `Papers.arxiv_1902_09048.finQuadChar_ringEquiv`: multiplicative quadratic character on any
  `[Field F] [Finite F]` without `Fintype` or `DecidableEq` signature assumptions, together with
  square/nonsquare cardinalities $(|F| - 1)/2$ in odd characteristic and ring isomorphism
  invariance.
* `Papers.arxiv_1902_09048.residueQuadChar`,
  `Papers.arxiv_1902_09048.residueQuadChar_eq_one_iff`,
  `Papers.arxiv_1902_09048.residueQuadChar_eq_neg_one_iff`,
  `Papers.arxiv_1902_09048.residueQuadChar_padic_eq`: quadratic character on $\mathcal{O}_K$ via
  reduction to $\kappa_K$, Hensel square criteria in odd residue characteristic, and compatibility
  with `quadraticChar (ZMod p)` on $\mathbb{Z}_p$.
* `Papers.arxiv_1902_09048.IsPrimDrTuple`, `Papers.arxiv_1902_09048.primDiophTupleSet`,
  `Papers.arxiv_1902_09048.primDiophMeasure`, `Papers.arxiv_1902_09048.primDiophFin`,
  `Papers.arxiv_1902_09048.primDiophLocalRing`, `Papers.arxiv_1902_09048.primDiophPadic`:
  primitive $D(r)$ $m$-tuples and their normalized counting and Haar product measures.
* `Papers.arxiv_1902_09048.isPrimDrTuple_localRing_iff_residue`,
  `Papers.arxiv_1902_09048.isPrimDrTuple_padicInt_iff_toZMod`,
  `Papers.arxiv_1902_09048.image_residue_primDiophTupleSet_eq`,
  `Papers.arxiv_1902_09048.image_toZMod_primDiophTupleSet_eq`,
  `Papers.arxiv_1902_09048.primDiophLocalRing_eq_primDiophFin`,
  `Papers.arxiv_1902_09048.primDiophPadic_eq_primDiophFin`: exact correspondence and measure
  preservation of primitive $D(r)$ $m$-tuples under reduction modulo $\mathfrak{m}_K$ and modulo
  $p$ in odd residue characteristic.
* `Papers.arxiv_1902_09048.diophFin_sub_primDiophFin_le`,
  `Papers.arxiv_1902_09048.diophLocalRing_sub_primDiophLocalRing_le`,
  `Papers.arxiv_1902_09048.abs_diophLocalRing_sub_diophFin_le`,
  `Papers.arxiv_1902_09048.abs_diophPadic_sub_diophFin_le`,
  `Papers.arxiv_1902_09048.abs_diophPadic_three_sub_diophFin_le`: quantitative upper bounds
  $(m + \binom{m}{2})/q$ (and $6/p$ for $m = 3$) on the discrepancy between full and primitive
  $D(r)$ tuple densities and between local-ring and residue-field densities when $r$ is a unit.
* `Papers.arxiv_1902_09048.diophFin_zero_ge`,
  `Papers.arxiv_1902_09048.diophLocalRing_zero_ge`,
  `Papers.arxiv_1902_09048.diophPadic_zero_ge`: positive uniform lower bounds
  $2 ((q - 1) / (2q))^m$ on $\mathrm{dioph}_m^0$ for $m \ge 1$ in odd residue characteristic.

## Source correspondence

* §5, Definition 5.1 (`main.tex` lines 490–495): `IsPrimDrTuple`, `primDiophTupleSet`,
  `primDiophPadic`, `primDiophFin`, `image_toZMod_primDiophTupleSet_eq`,
  `primDiophPadic_eq_primDiophFin`.
* §5, Proof of Theorem 5.2 (`main.tex` lines 656–662): `abs_diophPadic_three_sub_diophFin_le`.
* §6 (`main.tex` line 675) and §7 (`main.tex` lines 735, 755, 767): `finQuadChar`,
  `residueQuadChar`, `primDiophLocalRing_eq_primDiophFin`, `abs_diophLocalRing_sub_diophFin_le`,
  `abs_diophPadic_sub_diophFin_le`.

## Formalization notes

* For $r = 0$, the asymptotic formulas $\frac{1}{8} + O(1/p)$ ($m = 3$) and
  $2^{-\binom{m}{2}} + O(p^{-1/2})$ ($m \ge 4$) in §5–§7 require $r \ne 0$: when $r = 0$ and
  $m \ge 1$, the nonzero-square and nonsquare unit cosets each contribute $((q - 1)/(2q))^m$ to
  $\mathrm{dioph}_m^0$, yielding the lower bounds `diophFin_zero_ge`, `diophLocalRing_zero_ge`, and
  `diophPadic_zero_ge` of order $2^{1 - m}$ rather than $2^{-\binom{m}{2}}$ for $m \ge 3$.
-/

public section

open MeasureTheory ValuativeRel IsNonarchimedeanLocalField
open scoped ENNReal

namespace Papers.arxiv_1902_09048

/-! ### Finite-Field and Residue-Field Quadratic Characters -/

/-- Multiplicative quadratic character $\chi : F \to \mathbb{Z}$ on a finite field $F$, taking
values $0$ at $0$, $1$ on nonzero squares, and $-1$ on nonsquares, defined without requiring
`Fintype` or `DecidableEq` instances in signatures. -/
noncomputable def finQuadChar (F : Type*) [Field F] [Finite F] (x : F) : ℤ :=
  let _ : Fintype F := Fintype.ofFinite F
  let _ : DecidableEq F := Classical.decEq F
  quadraticChar F x

/-- Unfolding equation for `finQuadChar`. -/
theorem finQuadChar_def (F : Type*) [Field F] [Finite F] (x : F) :
    finQuadChar F x =
      (let _ : Fintype F := Fintype.ofFinite F
       let _ : DecidableEq F := Classical.decEq F
       quadraticChar F x) := by rfl

/-- Agreement of `finQuadChar` with `quadraticChar` when `Fintype` and `DecidableEq` instances are
available. -/
@[simp]
theorem finQuadChar_eq_quadraticChar (F : Type*) [Field F] [Fintype F] [DecidableEq F] (x : F) :
    finQuadChar F x = quadraticChar F x := by
  rw [finQuadChar_def]
  simp only [quadraticChar_apply, quadraticCharFun]
  split_ifs <;> rfl

/-- `finQuadChar` vanishes at $0$. -/
@[simp]
theorem finQuadChar_zero (F : Type*) [Field F] [Finite F] : finQuadChar F 0 = 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  classical simp

/-- `finQuadChar` maps $1$ to $1$. -/
@[simp]
theorem finQuadChar_one (F : Type*) [Field F] [Finite F] : finQuadChar F 1 = 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  classical simp

/-- Multiplicativity of `finQuadChar` on a finite field $F$. -/
theorem finQuadChar_mul {F : Type*} [Field F] [Finite F] (x y : F) :
    finQuadChar F (x * y) = finQuadChar F x * finQuadChar F y := by
  let _ : Fintype F := Fintype.ofFinite F
  classical simpa using map_mul (quadraticChar F) x y

/-- `finQuadChar` takes the value $1$ on any nonzero square $x^2$ ($x \ne 0$). -/
theorem finQuadChar_sq_of_ne_zero {F : Type*} [Field F] [Finite F] {x : F} (hx : x ≠ 0) :
    finQuadChar F (x ^ 2) = 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  classical exact quadraticChar_sq_one' hx

/-- The square of `finQuadChar F x` is $1$ for any nonzero $x \in F$. -/
theorem sq_finQuadChar_of_ne_zero {F : Type*} [Field F] [Finite F] {x : F} (hx : x ≠ 0) :
    finQuadChar F x ^ 2 = 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  classical exact quadraticChar_sq_one hx

/-- `finQuadChar F x = 0` if and only if $x = 0$. -/
theorem finQuadChar_eq_zero_iff {F : Type*} [Field F] [Finite F] {x : F} :
    finQuadChar F x = 0 ↔ x = 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  classical simpa using quadraticChar_eq_zero_iff (a := x)

/-- `finQuadChar F x = 1` if and only if $x \ne 0$ and $x$ is a square in $F$. -/
theorem finQuadChar_eq_one_iff {F : Type*} [Field F] [Finite F] {x : F} :
    finQuadChar F x = 1 ↔ x ≠ 0 ∧ IsSquare x := by
  let _ : Fintype F := Fintype.ofFinite F
  classical
  rw [finQuadChar_eq_quadraticChar]
  by_cases hx : x = 0
  · subst hx; simp
  · rw [quadraticChar_one_iff_isSquare hx]; simp [hx]

/-- `finQuadChar F x = -1` if and only if $x \ne 0$ and $x$ is not a square in $F$. -/
theorem finQuadChar_eq_neg_one_iff {F : Type*} [Field F] [Finite F] {x : F} :
    finQuadChar F x = -1 ↔ x ≠ 0 ∧ ¬ IsSquare x := by
  let _ : Fintype F := Fintype.ofFinite F
  classical
  rw [finQuadChar_eq_quadraticChar, quadraticChar_neg_one_iff_not_isSquare]
  exact ⟨fun h ↦ ⟨fun h0 ↦ h (h0 ▸ IsSquare.zero), h⟩, fun h ↦ h.2⟩

/-- On nonzero elements of $F$, `finQuadChar` takes values in $\{1, -1\}$. -/
theorem finQuadChar_dichotomy {F : Type*} [Field F] [Finite F] {x : F} (hx : x ≠ 0) :
    finQuadChar F x = 1 ∨ finQuadChar F x = -1 := by
  let _ : Fintype F := Fintype.ofFinite F
  classical simpa using quadraticChar_dichotomy hx

/-- In a finite field $F$ of odd characteristic, there are exactly $(|F| - 1) / 2$ nonzero
squares, and $2$ divides $|F| - 1$. -/
private theorem card_squares_and_nonsquares_aux {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) :
    Nat.card {x : F // x ≠ 0 ∧ IsSquare x} = (Nat.card F - 1) / 2 ∧
      Nat.card {x : F // ¬ IsSquare x} = (Nat.card F - 1) / 2 ∧
      2 * ((Nat.card F - 1) / 2) = Nat.card F - 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  classical
  let S₁ : Finset F := Finset.univ.filter fun x : F ↦ x ≠ 0 ∧ IsSquare x
  let S₂ : Finset F := Finset.univ.filter fun x : F ↦ ¬ IsSquare x
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    (Finset.mem_filter.mp hx₂).2 (Finset.mem_filter.mp hx₁).2.2
  have h0 : (0 : F) ∉ S₁ ∪ S₂ := by simp [S₁, S₂, IsSquare.zero]
  have huniv : (Finset.univ : Finset F) = insert 0 (S₁ ∪ S₂) := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, S₁, S₂,
      Finset.mem_filter, true_and, true_iff]
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · by_cases hsq : IsSquare x
      · exact Or.inr (Or.inl ⟨hx0, hsq⟩)
      · exact Or.inr (Or.inr hsq)
  have hcard_sum : S₁.card + S₂.card = Fintype.card F - 1 := by
    have h1 : Fintype.card F = 1 + (S₁.card + S₂.card) := by
      rw [← Finset.card_univ, huniv, Finset.card_insert_of_notMem h0,
        Finset.card_union_of_disjoint hdisj]
      omega
    omega
  have hsum0 : ∑ x : F, quadraticChar F x = 0 := quadraticChar_sum_zero hchar
  rw [huniv, Finset.sum_insert h0, quadraticChar_zero, zero_add,
    Finset.sum_union hdisj] at hsum0
  have hsum1 : ∑ x ∈ S₁, quadraticChar F x = (S₁.card : ℤ) := by
    have heq : ∀ x ∈ S₁, quadraticChar F x = 1 := fun x hx ↦
      (quadraticChar_one_iff_isSquare (Finset.mem_filter.mp hx).2.1).mpr
        (Finset.mem_filter.mp hx).2.2
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum2 : ∑ x ∈ S₂, quadraticChar F x = -(S₂.card : ℤ) := by
    have heq : ∀ x ∈ S₂, quadraticChar F x = -1 := fun x hx ↦
      quadraticChar_neg_one_iff_not_isSquare.mpr (Finset.mem_filter.mp hx).2
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  rw [hsum1, hsum2] at hsum0
  have heq_card : S₁.card = S₂.card := by omega
  have hc1 : Nat.card {x : F // x ≠ 0 ∧ IsSquare x} = S₁.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hc2 : Nat.card {x : F // ¬ IsSquare x} = S₂.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hc1, hc2, Nat.card_eq_fintype_card (α := F)]
  omega

/-- In a finite field $F$ of odd characteristic, the number of nonzero squares in $F$ is
$(|F| - 1) / 2$. -/
theorem card_isSquare_ne_zero_eq {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2) :
    Nat.card {x : F // x ≠ 0 ∧ IsSquare x} = (Nat.card F - 1) / 2 :=
  (card_squares_and_nonsquares_aux hchar).1

/-- In a finite field $F$ of odd characteristic, the number of nonsquares in $F$ is
$(|F| - 1) / 2$. -/
theorem card_not_isSquare_eq {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2) :
    Nat.card {x : F // ¬ IsSquare x} = (Nat.card F - 1) / 2 :=
  (card_squares_and_nonsquares_aux hchar).2.1

/-- Ring isomorphism invariance of `finQuadChar`. -/
theorem finQuadChar_ringEquiv {F E : Type*} [Field F] [Finite F] [Field E] [Finite E]
    (e : F ≃+* E) (x : F) :
    finQuadChar E (e x) = finQuadChar F x := by
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype E := Fintype.ofFinite E
  classical
  have h0 : e x = 0 ↔ x = 0 := map_eq_zero_iff e e.injective
  have hsq : IsSquare (e x) ↔ IsSquare x :=
    ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm y, e.injective (by simp [hy])⟩,
     fun ⟨z, hz⟩ ↦ ⟨e z, by simp [← map_mul, hz]⟩⟩
  simp only [finQuadChar_eq_quadraticChar, quadraticChar_apply, quadraticCharFun, h0, hsq]

/-- Quadratic character on the valuation ring $\mathcal{O}_K$ of a nonarchimedean local field $K$,
defined by composing the residue map $\mathcal{O}_K \to \kappa_K$ with `finQuadChar 𝓀[K]`. -/
noncomputable def residueQuadChar (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (x : 𝒪[K]) : ℤ :=
  finQuadChar 𝓀[K] (IsLocalRing.residue 𝒪[K] x)

/-- Unfolding equation for `residueQuadChar`. -/
theorem residueQuadChar_def (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (x : 𝒪[K]) :
    residueQuadChar K x = finQuadChar 𝓀[K] (IsLocalRing.residue 𝒪[K] x) := by rfl

/-- Multiplicativity of `residueQuadChar` on $\mathcal{O}_K$. -/
theorem residueQuadChar_mul {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (x y : 𝒪[K]) :
    residueQuadChar K (x * y) = residueQuadChar K x * residueQuadChar K y := by
  rw [residueQuadChar_def, map_mul, finQuadChar_mul]; rfl

/-- `residueQuadChar` maps $1 \in \mathcal{O}_K$ to $1$. -/
@[simp]
theorem residueQuadChar_one (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    residueQuadChar K 1 = 1 := by
  rw [residueQuadChar_def, map_one, finQuadChar_one]

/-- `residueQuadChar` maps $0 \in \mathcal{O}_K$ to $0$. -/
@[simp]
theorem residueQuadChar_zero (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    residueQuadChar K 0 = 0 := by
  rw [residueQuadChar_def, map_zero, finQuadChar_zero]

/-- `residueQuadChar K x = 0` if and only if $x$ is not a unit in $\mathcal{O}_K$. -/
theorem residueQuadChar_eq_zero_iff {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {x : 𝒪[K]} :
    residueQuadChar K x = 0 ↔ ¬ IsUnit x := by
  rw [residueQuadChar_def, finQuadChar_eq_zero_iff]
  exact (not_iff_comm.mp (IsLocalRing.residue_ne_zero_iff_isUnit x)).symm

/-- In odd residue characteristic, `residueQuadChar K x = 1` if and only if $x$ is a unit square in
$\mathcal{O}_K$. -/
theorem residueQuadChar_eq_one_iff {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2) {x : 𝒪[K]} :
    residueQuadChar K x = 1 ↔ IsUnit x ∧ IsSquare x := by
  rw [residueQuadChar_def, finQuadChar_eq_one_iff, IsLocalRing.residue_ne_zero_iff_isUnit]
  exact ⟨fun ⟨hu, hsq⟩ ↦ ⟨hu, (isSquare_localRing_of_isUnit_iff hchar hu).mpr hsq⟩,
    fun ⟨hu, hsq⟩ ↦ ⟨hu, (isSquare_localRing_of_isUnit_iff hchar hu).mp hsq⟩⟩

/-- In odd residue characteristic, `residueQuadChar K x = -1` if and only if $x$ is a unit in
$\mathcal{O}_K$ that is not a square in $\mathcal{O}_K$. -/
theorem residueQuadChar_eq_neg_one_iff {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2) {x : 𝒪[K]} :
    residueQuadChar K x = -1 ↔ IsUnit x ∧ ¬ IsSquare x := by
  rw [residueQuadChar_def, finQuadChar_eq_neg_one_iff, IsLocalRing.residue_ne_zero_iff_isUnit]
  exact ⟨fun ⟨hu, hnsq⟩ ↦ ⟨hu, fun hsq ↦ hnsq ((isSquare_localRing_of_isUnit_iff hchar hu).mp hsq)⟩,
    fun ⟨hu, hnsq⟩ ↦ ⟨hu, fun hsq ↦ hnsq ((isSquare_localRing_of_isUnit_iff hchar hu).mpr hsq)⟩⟩

/-- Compatibility between `residueQuadChar ℚ_[p]` on $\mathcal{O}_{\mathbb{Q}_p}$ and
`quadraticChar (ZMod p)` via `PadicInt.toZMod`. -/
theorem residueQuadChar_padic_eq (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    residueQuadChar ℚ_[p] ((Padic.integerRingEquiv p).symm x) =
      quadraticChar (ZMod p) (PadicInt.toZMod x) := by
  rw [← padicResidueEquivZMod_symm_residue p x, ← finQuadChar_eq_quadraticChar (ZMod p),
    finQuadChar_ringEquiv (padicResidueEquivZMod p), residueQuadChar_def]

/-! ### Primitive $D(r)$ $m$-Tuples and Residue Reduction -/

/-- An $m$-tuple $a : \mathrm{Fin}\,m \to R$ over a commutative semiring $R$ is a primitive
$D(r)$ $m$-tuple if it is a $D(r)$ $m$-tuple, every coordinate $a_i$ is a unit in $R$, and every
off-diagonal expression $a_i a_j + r$ ($i \ne j$) is a unit in $R$. -/
def IsPrimDrTuple {R : Type*} [CommSemiring R] {m : ℕ} (r : R) (a : Fin m → R) : Prop :=
  IsDrTuple r a ∧ (∀ i : Fin m, IsUnit (a i)) ∧ ∀ i j : Fin m, i ≠ j → IsUnit (a i * a j + r)

/-- Unfolding characterization of `IsPrimDrTuple`. -/
theorem isPrimDrTuple_def {R : Type*} [CommSemiring R] {m : ℕ} (r : R) (a : Fin m → R) :
    IsPrimDrTuple r a ↔
      IsDrTuple r a ∧ (∀ i : Fin m, IsUnit (a i)) ∧
        ∀ i j : Fin m, i ≠ j → IsUnit (a i * a j + r) := by rfl

/-- Every primitive $D(r)$ $m$-tuple is a $D(r)$ $m$-tuple. -/
theorem IsPrimDrTuple.isDrTuple {R : Type*} [CommSemiring R] {m : ℕ} {r : R} {a : Fin m → R}
    (h : IsPrimDrTuple r a) : IsDrTuple r a :=
  h.1

/-- Over a field $F$, an $m$-tuple $a$ is a primitive $D(r)$ $m$-tuple if and only if it is a
$D(r)$ $m$-tuple with $a_i \ne 0$ for all $i$ and $a_i a_j + r \ne 0$ for all $i \ne j$. -/
theorem isPrimDrTuple_field_iff {F : Type*} [Field F] {m : ℕ} {r : F} {a : Fin m → F} :
    IsPrimDrTuple r a ↔
      IsDrTuple r a ∧ (∀ i : Fin m, a i ≠ 0) ∧ ∀ i j : Fin m, i ≠ j → a i * a j + r ≠ 0 := by
  simp [isPrimDrTuple_def, isUnit_iff_ne_zero]

/-- Over $\mathbb{Z}_p$, an $m$-tuple $a$ is a primitive $D(r)$ $m$-tuple if and only if it is a
$D(r)$ $m$-tuple whose coordinates $a_i$ and pairwise expressions $a_i a_j + r$ ($i \ne j$) are
nonzero of $p$-adic valuation $0$. -/
theorem isPrimDrTuple_padicInt_iff {p : ℕ} [Fact p.Prime] {m : ℕ} {r : ℤ_[p]}
    {a : Fin m → ℤ_[p]} :
    IsPrimDrTuple r a ↔
      IsDrTuple r a ∧ (∀ i : Fin m, a i ≠ 0 ∧ (a i).valuation = 0) ∧
        ∀ i j : Fin m, i ≠ j → a i * a j + r ≠ 0 ∧ (a i * a j + r).valuation = 0 := by
  simp [isPrimDrTuple_def, isUnit_padicInt_iff_ne_zero_and_valuation_eq_zero]

/-- Ring equivalences preserve and reflect primitive $D(r)$ $m$-tuples. -/
theorem IsPrimDrTuple.ringEquiv_iff {R S : Type*} [CommSemiring R] [CommSemiring S] {m : ℕ}
    (e : R ≃+* S) {r : R} {a : Fin m → R} :
    IsPrimDrTuple (e r) (e ∘ a) ↔ IsPrimDrTuple r a := by
  have hu {x : R} : IsUnit (e x) ↔ IsUnit x :=
    ⟨fun h ↦ by simpa using h.map e.symm.toRingHom, fun h ↦ h.map e.toRingHom⟩
  simp only [isPrimDrTuple_def, IsDrTuple.ringEquiv_iff e, Function.comp_apply, hu]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun i j ↦
    imp_congr_right fun _ ↦ ?_
  rw [← map_mul, ← map_add, hu]

/-- The set $\widetilde{\mathrm{Dioph}}_m^r(R) \subseteq R^m$ of primitive $D(r)$ $m$-tuples over
$R$. -/
def primDiophTupleSet {R : Type*} [CommSemiring R] (m : ℕ) (r : R) : Set (Fin m → R) :=
  {a | IsPrimDrTuple r a}

/-- Unfolding equation for `primDiophTupleSet`. -/
theorem primDiophTupleSet_def {R : Type*} [CommSemiring R] (m : ℕ) (r : R) :
    primDiophTupleSet m r = {a | IsPrimDrTuple r a} := by rfl

/-- Membership in `primDiophTupleSet m r` is `IsPrimDrTuple r a`. -/
@[simp, grind =]
theorem mem_primDiophTupleSet {R : Type*} [CommSemiring R] {m : ℕ} {r : R} {a : Fin m → R} :
    a ∈ primDiophTupleSet m r ↔ IsPrimDrTuple r a := by rfl

/-- Every primitive $D(r)$ $m$-tuple belongs to `diophTupleSet m r`. -/
theorem primDiophTupleSet_subset_diophTupleSet {R : Type*} [CommSemiring R] (m : ℕ) (r : R) :
    primDiophTupleSet m r ⊆ diophTupleSet m r :=
  fun _ ha ↦ mem_diophTupleSet.mpr ha.isDrTuple

/-- Real-valued product measure $\widetilde{\mathrm{dioph}}_m^r(R) =
\mu^{\otimes m}(\widetilde{\mathrm{Dioph}}_m^r(R))$ of primitive $D(r)$ $m$-tuples in $R^m$. -/
noncomputable def primDiophMeasure {R : Type*} [CommSemiring R] [MeasurableSpace R]
    (μ : Measure R) (m : ℕ) (r : R) : ℝ :=
  (Measure.pi fun _ : Fin m ↦ μ).real (primDiophTupleSet m r)

/-- Unfolding equation for `primDiophMeasure`. -/
theorem primDiophMeasure_def {R : Type*} [CommSemiring R] [MeasurableSpace R]
    (μ : Measure R) (m : ℕ) (r : R) :
    primDiophMeasure μ m r = (Measure.pi fun _ : Fin m ↦ μ).real (primDiophTupleSet m r) := by rfl

/-- Invariance of `primDiophMeasure` under a bimeasurable ring isomorphism pushing $\mu$ to
$\nu$. -/
theorem primDiophMeasure_ringEquiv {R S : Type*} [CommSemiring R] [CommSemiring S]
    [MeasurableSpace R] [MeasurableSpace S] {μ : Measure R} [SigmaFinite μ] {ν : Measure S}
    (e : R ≃+* S) (he : Measurable e) (hesym : Measurable e.symm)
    (hmap : Measure.map e μ = ν) (m : ℕ) (r : R) :
    primDiophMeasure μ m r = primDiophMeasure ν m (e r) := by
  subst hmap
  let em : R ≃ᵐ S := ⟨e.toEquiv, he, hesym⟩
  have _ : SigmaFinite (Measure.map em μ) := em.sigmaFinite_map
  let emPi : (Fin m → R) ≃ᵐ (Fin m → S) := MeasurableEquiv.piCongrRight fun _ ↦ em
  have hmp : MeasurePreserving emPi
      (Measure.pi fun _ : Fin m ↦ μ) (Measure.pi fun _ : Fin m ↦ Measure.map em μ) :=
    measurePreserving_pi (fun _ : Fin m ↦ μ) (fun _ : Fin m ↦ Measure.map em μ)
      (fun _ ↦ ⟨em.measurable, rfl⟩)
  rw [primDiophMeasure_def, primDiophMeasure_def, measureReal_def, measureReal_def]
  have heq : (Measure.pi fun _ : Fin m ↦ Measure.map (e : R → S) μ) (primDiophTupleSet m (e r)) =
      (Measure.pi fun _ : Fin m ↦ μ) (primDiophTupleSet m r) := by
    change (Measure.pi fun _ : Fin m ↦ Measure.map em μ) (primDiophTupleSet m (e r)) = _
    rw [← hmp.map_eq, emPi.map_apply]
    congr 1; ext a; exact IsPrimDrTuple.ringEquiv_iff e
  rw [heq]

/-- Normalized counting density $\widetilde{\mathrm{dioph}}_m^r(R) =
|\widetilde{\mathrm{Dioph}}_m^r(R)| / |R|^m$ on a finite commutative semiring $R$. -/
noncomputable def primDiophFin (R : Type*) [CommSemiring R] [Finite R] (m : ℕ) (r : R) : ℝ :=
  @primDiophMeasure R _ ⊤ (finCountingProb R) m r

/-- Unfolding equation for `primDiophFin`. -/
theorem primDiophFin_def (R : Type*) [CommSemiring R] [Finite R] (m : ℕ) (r : R) :
    primDiophFin R m r = @primDiophMeasure R _ ⊤ (finCountingProb R) m r := by rfl

/-- Exact cardinality formula $\widetilde{\mathrm{dioph}}_m^r(R) =
|\widetilde{\mathrm{Dioph}}_m^r(R)| / |R|^m$ over a finite commutative semiring $R$. -/
theorem primDiophFin_eq_natCard_div (R : Type*) [CommSemiring R] [Finite R] (m : ℕ) (r : R) :
    primDiophFin R m r = (Nat.card (primDiophTupleSet m r) : ℝ) / (Nat.card R : ℝ) ^ m := by
  rw [primDiophFin_def, @primDiophMeasure_def R _ ⊤]
  exact finCountingProb_pi_real_eq_natCard_div R m (primDiophTupleSet m r)

/-- Ring isomorphism invariance of `primDiophFin`. -/
theorem primDiophFin_ringEquiv {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Finite R] [Finite S] (e : R ≃+* S) (m : ℕ) (r : R) :
    primDiophFin S m (e r) = primDiophFin R m r := by
  rw [primDiophFin_eq_natCard_div, primDiophFin_eq_natCard_div, Nat.card_congr e.toEquiv]
  congr 2
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨e.symm ∘ x.1, (IsPrimDrTuple.ringEquiv_iff e).mp ?_⟩
      invFun := fun x ↦ ⟨e ∘ x.1, (IsPrimDrTuple.ringEquiv_iff e).mpr x.2⟩
      left_inv := fun x ↦ Subtype.ext (funext fun i ↦ e.apply_symm_apply (x.1 i))
      right_inv := fun x ↦ Subtype.ext (funext fun i ↦ e.symm_apply_apply (x.1 i)) }
  have hcomp : (e : R → S) ∘ ((e.symm : S → R) ∘ x.1) = x.1 :=
    funext fun i ↦ e.apply_symm_apply (x.1 i)
  rw [hcomp]; exact x.2

/-- Real-valued Haar measure $\widetilde{\mathrm{dioph}}_m^r(\mathcal{O}_K)$ of primitive $D(r)$
$m$-tuples in $\mathcal{O}_K^m$. -/
noncomputable def primDiophLocalRing (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (m : ℕ) (r : 𝒪[K]) : ℝ :=
  @primDiophMeasure 𝒪[K] _ (borel 𝒪[K]) (localRingHaarMeasure K) m r

/-- Unfolding equation for `primDiophLocalRing`. -/
theorem primDiophLocalRing_def (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (m : ℕ) (r : 𝒪[K]) :
    primDiophLocalRing K m r =
      @primDiophMeasure 𝒪[K] _ (borel 𝒪[K]) (localRingHaarMeasure K) m r := by rfl

/-- `primDiophLocalRing K m r` equals the real measure of `primDiophTupleSet m r` under
`localRingProdMeasure K m`. -/
theorem primDiophLocalRing_eq_prodMeasure_real (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (m : ℕ) (r : 𝒪[K]) :
    primDiophLocalRing K m r = (localRingProdMeasure K m).real (primDiophTupleSet m r) := by
  rw [primDiophLocalRing_def, localRingProdMeasure_def, @primDiophMeasure_def 𝒪[K] _ (borel 𝒪[K])]

/-- Real-valued Haar measure $\widetilde{\mathrm{dioph}}_m^r(\mathbb{Z}_p)$ of primitive $D(r)$
$m$-tuples in $\mathbb{Z}_p^m$. -/
noncomputable def primDiophPadic (m p : ℕ) [Fact p.Prime] (r : ℤ_[p]) : ℝ :=
  @primDiophMeasure ℤ_[p] _ (borel ℤ_[p]) (padicHaarMeasure p) m r

/-- Unfolding equation for `primDiophPadic`. -/
theorem primDiophPadic_def (m p : ℕ) [Fact p.Prime] (r : ℤ_[p]) :
    primDiophPadic m p r = @primDiophMeasure ℤ_[p] _ (borel ℤ_[p]) (padicHaarMeasure p) m r := by
  rfl

/-- `primDiophPadic m p r` equals the real measure of `primDiophTupleSet m r` under
`padicProdMeasure m p`. -/
theorem primDiophPadic_eq_prodMeasure_real (m p : ℕ) [Fact p.Prime] (r : ℤ_[p]) :
    primDiophPadic m p r = (padicProdMeasure m p).real (primDiophTupleSet m r) := by
  rw [primDiophPadic_def, padicProdMeasure_def, @primDiophMeasure_def ℤ_[p] _ (borel ℤ_[p])]

/-- Exact agreement between `primDiophPadic` on $\mathbb{Z}_p$ and `primDiophLocalRing` on
$\mathcal{O}_{\mathbb{Q}_p}$. -/
theorem primDiophPadic_eq_primDiophLocalRing (m p : ℕ) [Fact p.Prime] (r : ℤ_[p]) :
    primDiophPadic m p r = primDiophLocalRing ℚ_[p] m ((Padic.integerRingEquiv p).symm r) := by
  let _ : MeasurableSpace 𝒪[ℚ_[p]] := borel 𝒪[ℚ_[p]]
  let _ : BorelSpace 𝒪[ℚ_[p]] := ⟨rfl⟩
  let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
  let _ : BorelSpace ℤ_[p] := ⟨rfl⟩
  have _ := localRingHaarMeasure_isProbabilityMeasure ℚ_[p]
  symm
  rw [primDiophLocalRing_def, primDiophPadic_def]
  have h := primDiophMeasure_ringEquiv (μ := localRingHaarMeasure ℚ_[p]) (ν := padicHaarMeasure p)
    (Padic.integerRingEquiv p) (continuous_integerRingEquiv p).measurable
    (continuous_integerRingEquiv_symm p).measurable
    (map_integerRingEquiv_localRingHaarMeasure p) m ((Padic.integerRingEquiv p).symm r)
  simpa using h

/-- Exact Haar measure of the preimage in $\mathcal{O}_K^m$ of any subset $S \subseteq \kappa_K^m$
under coordinatewise residue reduction. -/
theorem localRingProdMeasure_real_preimage_residue (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (m : ℕ) (S : Set (Fin m → 𝓀[K])) :
    (localRingProdMeasure K m).real
        {a : Fin m → 𝒪[K] | (fun i ↦ IsLocalRing.residue 𝒪[K] (a i)) ∈ S} =
      (Nat.card S : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ m := by
  let e1 : (𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K] ^ 1) ≃+* 𝓀[K] :=
    Ideal.quotEquivOfEq (pow_one (IsLocalRing.maximalIdeal 𝒪[K]))
  have hmk (x : 𝒪[K]) :
      e1 (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[K] ^ 1) x) =
        IsLocalRing.residue 𝒪[K] x := rfl
  let S1 : Set (Fin m → (𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K] ^ 1)) :=
    {b | (fun i ↦ e1 (b i)) ∈ S}
  have hset : {a : Fin m → 𝒪[K] | (fun i ↦ IsLocalRing.residue 𝒪[K] (a i)) ∈ S} =
      {a : Fin m → 𝒪[K] |
        (fun i ↦ Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[K] ^ 1) (a i)) ∈ S1} := by
    ext a; simp only [Set.mem_ofPred_eq, S1, hmk]
  have hcard : Nat.card S1 = Nat.card S := Nat.card_congr
    ⟨fun x ↦ ⟨fun i ↦ e1 (x.1 i), x.2⟩,
     fun y ↦ ⟨fun i ↦ e1.symm (y.1 i), by
       change (fun i ↦ e1 (e1.symm (y.1 i))) ∈ S; simp [y.2]⟩,
     fun x ↦ Subtype.ext (funext fun i ↦ e1.symm_apply_apply (x.1 i)),
     fun y ↦ Subtype.ext (funext fun i ↦ e1.apply_symm_apply (y.1 i))⟩
  rw [hset, localRingProdMeasure_real_preimage_quotient K m 1 S1, mul_one, hcard]

/-- In odd residue characteristic, an $m$-tuple in $\mathcal{O}_K^m$ is a primitive $D(r)$
$m$-tuple if and only if its coordinatewise residue in $\kappa_K^m$ is a primitive $D(\bar r)$
$m$-tuple. -/
theorem isPrimDrTuple_localRing_iff_residue {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2)
    {m : ℕ} {r : 𝒪[K]} {a : Fin m → 𝒪[K]} :
    IsPrimDrTuple r a ↔
      IsPrimDrTuple (IsLocalRing.residue 𝒪[K] r) (fun i ↦ IsLocalRing.residue 𝒪[K] (a i)) := by
  have hunit (x : 𝒪[K]) : IsUnit x ↔ IsUnit (IsLocalRing.residue 𝒪[K] x) := by
    rw [isUnit_iff_ne_zero, IsLocalRing.residue_ne_zero_iff_isUnit]
  constructor
  · rintro ⟨hdr, ha, hij⟩
    refine ⟨?_, fun i ↦ (hunit (a i)).mp (ha i), fun i j hne ↦ ?_⟩
    · simpa [Function.comp_def] using hdr.map (IsLocalRing.residue 𝒪[K])
    · simpa [map_add, map_mul] using (hunit (a i * a j + r)).mp (hij i j hne)
  · rintro ⟨hdr, ha, hij⟩
    have ha' (i : Fin m) : IsUnit (a i) := (hunit (a i)).mpr (ha i)
    have hij' (i j : Fin m) (hne : i ≠ j) : IsUnit (a i * a j + r) :=
      (hunit (a i * a j + r)).mpr (by simpa [map_add, map_mul] using hij i j hne)
    refine ⟨(isDrTuple_def _ _).mpr fun i j hlt ↦ ?_, ha', hij'⟩
    rw [isSquare_localRing_of_isUnit_iff hchar (hij' i j hlt.ne), map_add, map_mul]
    exact (isDrTuple_def _ _).mp hdr i j hlt

/-- For an odd prime $p$, an $m$-tuple in $\mathbb{Z}_p^m$ is a primitive $D(r)$ $m$-tuple if and
only if its reduction in $(\mathbb{Z}/p\mathbb{Z})^m$ is a primitive $D(\bar r)$ $m$-tuple. -/
theorem isPrimDrTuple_padicInt_iff_toZMod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {m : ℕ} {r : ℤ_[p]} {a : Fin m → ℤ_[p]} :
    IsPrimDrTuple r a ↔ IsPrimDrTuple (PadicInt.toZMod r) (fun i ↦ PadicInt.toZMod (a i)) := by
  have hunit (x : ℤ_[p]) : IsUnit x ↔ IsUnit (PadicInt.toZMod x) := by
    rw [isUnit_iff_ne_zero, isUnit_padicInt_iff_toZMod_ne_zero]
  constructor
  · rintro ⟨hdr, ha, hij⟩
    refine ⟨?_, fun i ↦ (hunit (a i)).mp (ha i), fun i j hne ↦ ?_⟩
    · simpa [Function.comp_def] using hdr.map PadicInt.toZMod
    · simpa [map_add, map_mul] using (hunit (a i * a j + r)).mp (hij i j hne)
  · rintro ⟨hdr, ha, hij⟩
    have ha' (i : Fin m) : IsUnit (a i) := (hunit (a i)).mpr (ha i)
    have hij' (i j : Fin m) (hne : i ≠ j) : IsUnit (a i * a j + r) :=
      (hunit (a i * a j + r)).mpr (by simpa [map_add, map_mul] using hij i j hne)
    refine ⟨(isDrTuple_def _ _).mpr fun i j hlt ↦ ?_, ha', hij'⟩
    rw [isSquare_padicInt_of_odd_of_isUnit_iff hp (hij' i j hlt.ne), map_add, map_mul]
    exact (isDrTuple_def _ _).mp hdr i j hlt

/-- In odd residue characteristic, the image of `primDiophTupleSet m r` under coordinatewise
residue reduction $\mathcal{O}_K^m \to \kappa_K^m$ equals `primDiophTupleSet m r̄`. -/
theorem image_residue_primDiophTupleSet_eq (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2)
    (m : ℕ) (r : 𝒪[K]) :
    (fun (a : Fin m → 𝒪[K]) i ↦ IsLocalRing.residue 𝒪[K] (a i)) '' primDiophTupleSet m r =
      primDiophTupleSet m (IsLocalRing.residue 𝒪[K] r) := by
  ext b
  simp only [Set.mem_image, mem_primDiophTupleSet]
  refine ⟨?_, fun hb ↦ ?_⟩
  · rintro ⟨a, ha, rfl⟩
    exact (isPrimDrTuple_localRing_iff_residue hchar).mp ha
  · refine ⟨fun i ↦ (Ideal.Quotient.mk_surjective (b i)).choose, ?_, ?_⟩
    · rw [isPrimDrTuple_localRing_iff_residue hchar]
      convert hb with i
      exact (Ideal.Quotient.mk_surjective (b i)).choose_spec
    · ext i; exact (Ideal.Quotient.mk_surjective (b i)).choose_spec

/-- For an odd prime $p$, the image of `primDiophTupleSet m r` under coordinatewise reduction
$\mathbb{Z}_p^m \to (\mathbb{Z}/p\mathbb{Z})^m$ equals
`primDiophTupleSet m (PadicInt.toZMod r)`. -/
theorem image_toZMod_primDiophTupleSet_eq (m p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (r : ℤ_[p]) :
    (fun (a : Fin m → ℤ_[p]) i ↦ PadicInt.toZMod (a i)) '' primDiophTupleSet m r =
      primDiophTupleSet m (PadicInt.toZMod r) := by
  ext b
  simp only [Set.mem_image, mem_primDiophTupleSet]
  refine ⟨?_, fun hb ↦ ?_⟩
  · rintro ⟨a, ha, rfl⟩
    exact (isPrimDrTuple_padicInt_iff_toZMod hp).mp ha
  · have hsurj := ZMod.ringHom_surjective (PadicInt.toZMod (p := p))
    refine ⟨fun i ↦ (hsurj (b i)).choose, ?_, ?_⟩
    · rw [isPrimDrTuple_padicInt_iff_toZMod hp]
      convert hb with i
      exact (hsurj (b i)).choose_spec
    · ext i; exact (hsurj (b i)).choose_spec

/-- In odd residue characteristic, the Haar density of primitive $D(r)$ $m$-tuples over
$\mathcal{O}_K$ equals the counting density of primitive $D(\bar r)$ $m$-tuples over $\kappa_K$. -/
theorem primDiophLocalRing_eq_primDiophFin (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2)
    (m : ℕ) (r : 𝒪[K]) :
    primDiophLocalRing K m r = primDiophFin 𝓀[K] m (IsLocalRing.residue 𝒪[K] r) := by
  rw [primDiophLocalRing_eq_prodMeasure_real, primDiophFin_eq_natCard_div]
  have hset : primDiophTupleSet m r =
      {a : Fin m → 𝒪[K] |
        (fun i ↦ IsLocalRing.residue 𝒪[K] (a i)) ∈
          primDiophTupleSet m (IsLocalRing.residue 𝒪[K] r)} := by
    ext a; exact isPrimDrTuple_localRing_iff_residue hchar
  rw [hset, localRingProdMeasure_real_preimage_residue]

/-- For an odd prime $p$, the Haar density of primitive $D(r)$ $m$-tuples over $\mathbb{Z}_p$
equals the counting density of primitive $D(\bar r)$ $m$-tuples over $\mathbb{Z}/p\mathbb{Z}$. -/
theorem primDiophPadic_eq_primDiophFin (m p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (r : ℤ_[p]) :
    primDiophPadic m p r = primDiophFin (ZMod p) m (PadicInt.toZMod r) := by
  rw [primDiophPadic_eq_prodMeasure_real, primDiophFin_eq_natCard_div]
  have hset : primDiophTupleSet m r =
      {a : Fin m → ℤ_[p] |
        (fun i ↦ PadicInt.toZMod (a i)) ∈ primDiophTupleSet m (PadicInt.toZMod r)} := by
    ext a; exact isPrimDrTuple_padicInt_iff_toZMod hp
  rw [hset, padicProdMeasure_real_preimage_toZMod, Nat.card_zmod]

/-! ### Discrepancy Bounds Between $\mathrm{dioph}_m^r$ and $\widetilde{\mathrm{dioph}}_m^r$ -/

/-- Closedness of the set of units in any compact Hausdorff semiring with continuous
multiplication. -/
private theorem isClosed_isUnit {R : Type*} [CommSemiring R] [TopologicalSpace R] [CompactSpace R]
    [T2Space R] [ContinuousMul R] : IsClosed {x : R | IsUnit x} := by
  have heq : {x : R | IsUnit x} = Prod.fst '' {p : R × R | p.1 * p.2 = 1} := by
    ext x; simp [isUnit_iff_exists_inv]
  rw [heq]
  exact ((isClosed_singleton.preimage (continuous_fst.mul continuous_snd)).isCompact.image
    continuous_fst).isClosed

/-- In a compact Hausdorff topological commutative semiring, $\widetilde{\mathrm{Dioph}}_m^r(R)$
is closed in $R^m$. -/
theorem isClosed_primDiophTupleSet {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalSemiring R] (m : ℕ) (r : R) :
    IsClosed (primDiophTupleSet m r) := by
  have heq : primDiophTupleSet m r =
      diophTupleSet m r ∩ (⋂ i : Fin m, (fun a : Fin m → R ↦ a i) ⁻¹' {x : R | IsUnit x}) ∩
        ⋂ i : Fin m, ⋂ j : Fin m, ⋂ (_ : i ≠ j),
          (fun a : Fin m → R ↦ a i * a j + r) ⁻¹' {x : R | IsUnit x} := by
    ext a; simp [primDiophTupleSet_def, isPrimDrTuple_def, Set.mem_inter_iff, and_assoc]
  rw [heq]
  refine ((isClosed_diophTupleSet m r).inter ?_).inter ?_
  · exact isClosed_iInter fun i ↦ isClosed_isUnit.preimage (continuous_apply i)
  · exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_isUnit.preimage (((continuous_apply i).mul (continuous_apply j)).add
        continuous_const)

/-- Measurability of $\widetilde{\mathrm{Dioph}}_m^r(\mathcal{O}_K)$ in the product measurable
space on $\mathcal{O}_K^m$. -/
theorem measurableSet_primDiophTupleSet_localRing (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (m : ℕ) (r : 𝒪[K]) :
    @MeasurableSet (Fin m → 𝒪[K])
      (@MeasurableSpace.pi (Fin m) (fun _ ↦ 𝒪[K]) (fun _ ↦ borel 𝒪[K]))
      (primDiophTupleSet m r) := by
  rw [measurableSpace_pi_localRing_eq_borel]
  let _ : MeasurableSpace (Fin m → 𝒪[K]) := borel (Fin m → 𝒪[K])
  let _ : BorelSpace (Fin m → 𝒪[K]) := ⟨rfl⟩
  exact (isClosed_primDiophTupleSet m r).measurableSet

/-- Finite-field counting bound on the non-primitive locus where some coordinate $b_i = 0$ or some
pair $b_i b_j + r = 0$ ($i < j$) for $r \ne 0$. -/
private theorem card_nonPrimLocus_div_le {F : Type*} [Field F] [Finite F] (m : ℕ) {r : F}
    (hr : r ≠ 0) :
    (Nat.card {b : Fin m → F | (∃ i : Fin m, b i = 0) ∨
        ∃ i j : Fin m, i < j ∧ b i * b j + r = 0} : ℝ) / (Nat.card F : ℝ) ^ m ≤
      ((m : ℝ) + (m.choose 2 : ℝ)) / (Nat.card F : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hemp : {b : Fin 0 → F | (∃ i : Fin 0, b i = 0) ∨
        ∃ i j : Fin 0, i < j ∧ b i * b j + r = 0} = ∅ := by ext b; simp
    rw [hemp]; simp
  · let _ : Fintype F := Fintype.ofFinite F
    classical
    set q : ℕ := Fintype.card F
    have hq_pos : 0 < q := Fintype.card_pos
    let Bad : Set (Fin m → F) := {b | (∃ i : Fin m, b i = 0) ∨
      ∃ i j : Fin m, i < j ∧ b i * b j + r = 0}
    let A (i : Fin m) : Finset (Fin m → F) := Finset.univ.filter fun b ↦ b i = 0
    let P : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 < p.2
    let B (p : Fin m × Fin m) : Finset (Fin m → F) :=
      Finset.univ.filter fun b ↦ b p.1 * b p.2 + r = 0
    have hsub : Bad.toFinset ⊆ (Finset.univ.biUnion A) ∪ (P.biUnion B) := by
      intro b hb
      rw [Set.mem_toFinset] at hb
      rcases hb with ⟨i, hi⟩ | ⟨i, j, hij, hijr⟩
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hijr⟩⟩)
    have hcard_compl (j : Fin m) : Fintype.card ({k : Fin m // k ≠ j} → F) = q ^ (m - 1) := by
      have hj1 : Fintype.card {x : Fin m // x = j} = 1 := Fintype.card_unique
      rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin, hj1]
    have hA (i : Fin m) : (A i).card ≤ q ^ (m - 1) := by
      rw [← Fintype.card_coe, ← hcard_compl i]
      refine Fintype.card_le_of_injective (fun x k ↦ x.1 k.1) fun x y hxy ↦ Subtype.ext <|
        funext fun k ↦ ?_
      by_cases hk : k = i
      · subst hk; exact (Finset.mem_filter.mp x.2).2.trans (Finset.mem_filter.mp y.2).2.symm
      · exact congrFun hxy ⟨k, hk⟩
    have hB (p : Fin m × Fin m) (hp : p ∈ P) : (B p).card ≤ q ^ (m - 1) := by
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.ne
      rw [← Fintype.card_coe, ← hcard_compl p.2]
      refine Fintype.card_le_of_injective (fun x k ↦ x.1 k.1) fun x y hxy ↦ Subtype.ext <|
        funext fun k ↦ ?_
      by_cases hk : k = p.2
      · subst hk
        have hp1 : x.1 p.1 = y.1 p.1 := congrFun hxy ⟨p.1, hne⟩
        have hx0 : x.1 p.1 * x.1 p.2 + r = 0 := (Finset.mem_filter.mp x.2).2
        have hy0 : x.1 p.1 * y.1 p.2 + r = 0 := hp1 ▸ (Finset.mem_filter.mp y.2).2
        have hnz : x.1 p.1 ≠ 0 := fun h0 ↦ hr (by simpa [h0] using hx0)
        exact mul_left_cancel₀ hnz (add_right_cancel (hx0.trans hy0.symm))
      · exact congrFun hxy ⟨k, hk⟩
    have hP_card : P.card = m.choose 2 := by
      let P' : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.2 < p.1
      have hdisj : Disjoint P P' := Finset.disjoint_left.mpr fun p h1 h2 ↦
        lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hunion : P ∪ P' = (Finset.univ : Finset (Fin m)).offDiag := by
        ext ⟨i, j⟩
        simp only [Finset.mem_union, P, P', Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_offDiag]
        exact ⟨fun h ↦ h.elim ne_of_lt (Ne.symm ∘ ne_of_lt),
          fun hne ↦ (lt_or_gt_of_ne hne).imp id id⟩
      have hswap : P' = P.map ⟨Prod.swap, Prod.swap_injective⟩ := by
        ext ⟨i, j⟩; simp [P, P']
      have h2 : P.card + P.card = m * m - m := by
        calc P.card + P.card = P.card + P'.card := by rw [hswap, Finset.card_map]
          _ = (P ∪ P').card := (Finset.card_union_of_disjoint hdisj).symm
          _ = ((Finset.univ : Finset (Fin m)).offDiag).card := by rw [hunion]
          _ = m * m - m := by simp [Finset.offDiag_card]
      have hmul : m * m - m = m * (m - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      rw [Nat.choose_two_right, ← hmul]
      omega
    have hBad_le : Bad.toFinset.card ≤ (m + m.choose 2) * q ^ (m - 1) := by
      calc Bad.toFinset.card
          ≤ ((Finset.univ.biUnion A) ∪ (P.biUnion B)).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ.biUnion A).card + (P.biUnion B).card := Finset.card_union_le _ _
        _ ≤ (∑ i : Fin m, (A i).card) + ∑ p ∈ P, (B p).card :=
            add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
        _ ≤ (∑ _ : Fin m, q ^ (m - 1)) + ∑ _ ∈ P, q ^ (m - 1) :=
            add_le_add (Finset.sum_le_sum fun i _ ↦ hA i) (Finset.sum_le_sum fun p hp ↦ hB p hp)
        _ = m * q ^ (m - 1) + P.card * q ^ (m - 1) := by simp
        _ = (m + m.choose 2) * q ^ (m - 1) := by rw [hP_card, add_mul]
    have hcard_Bad : Nat.card Bad = Bad.toFinset.card := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    have hcard_F : Nat.card F = q := Nat.card_eq_fintype_card
    rw [hcard_Bad, hcard_F]
    have hpow : (q : ℝ) ^ m = (q : ℝ) * (q : ℝ) ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    have hq_ne : (q : ℝ) ^ (m - 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq_pos.ne')
    calc (Bad.toFinset.card : ℝ) / (q : ℝ) ^ m
        ≤ (((m + m.choose 2) * q ^ (m - 1) : ℕ) : ℝ) / (q : ℝ) ^ m := by gcongr
      _ = (((m : ℝ) + (m.choose 2 : ℝ)) * (q : ℝ) ^ (m - 1)) /
            ((q : ℝ) * (q : ℝ) ^ (m - 1)) := by rw [hpow]; push_cast; rfl
      _ = ((m : ℝ) + (m.choose 2 : ℝ)) / (q : ℝ) := mul_div_mul_right _ _ hq_ne

/-- Over any finite commutative semiring $R$, $\widetilde{\mathrm{dioph}}_m^r(R) \le
\mathrm{dioph}_m^r(R)$. -/
theorem primDiophFin_le_diophFin (R : Type*) [CommSemiring R] [Finite R] (m : ℕ) (r : R) :
    primDiophFin R m r ≤ diophFin R m r := by
  let _ : MeasurableSpace R := ⊤
  have _ : IsFiniteMeasure (finCountingProb R) := finCountingProb_isFiniteMeasure R
  rw [primDiophFin_def, diophFin_def, @primDiophMeasure_def R _ ⊤, @diophMeasure_def R _ ⊤]
  exact measureReal_mono (primDiophTupleSet_subset_diophTupleSet m r)

/-- Over a finite field $F$, for any $r \ne 0$ and $m \in \mathbb{N}$,
$\mathrm{dioph}_m^r(F) - \widetilde{\mathrm{dioph}}_m^r(F) \le (m + \binom{m}{2}) / |F|$. -/
theorem diophFin_sub_primDiophFin_le {F : Type*} [Field F] [Finite F] (m : ℕ) {r : F}
    (hr : r ≠ 0) :
    diophFin F m r - primDiophFin F m r ≤
      ((m : ℝ) + (m.choose 2 : ℝ)) / (Nat.card F : ℝ) := by
  let _ : Fintype F := Fintype.ofFinite F
  classical
  have hadd : Nat.card (diophTupleSet m r) =
      Nat.card (primDiophTupleSet m r) +
        Nat.card (diophTupleSet m r \ primDiophTupleSet m r : Set (Fin m → F)) := by
    simp only [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    rw [← Finset.card_union_of_disjoint
        (Set.disjoint_toFinset.mpr disjoint_sdiff_self_right),
      Set.toFinset_sdiff,
      Finset.union_sdiff_of_subset
        (Set.toFinset_subset_toFinset.mpr (primDiophTupleSet_subset_diophTupleSet m r))]
  let Bad : Set (Fin m → F) := {b | (∃ i : Fin m, b i = 0) ∨
    ∃ i j : Fin m, i < j ∧ b i * b j + r = 0}
  have hsub : diophTupleSet m r \ primDiophTupleSet m r ⊆ Bad := by
    rintro b ⟨hbd, hbp⟩
    rw [mem_primDiophTupleSet, isPrimDrTuple_field_iff] at hbp
    push Not at hbp
    have hbp' := hbp (mem_diophTupleSet.mp hbd)
    by_cases h0 : ∃ i : Fin m, b i = 0
    · exact Or.inl h0
    · push Not at h0
      obtain ⟨i, j, hij, hijr⟩ := hbp' h0
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Or.inr ⟨i, j, hlt, hijr⟩
      · exact Or.inr ⟨j, i, hgt, by rwa [mul_comm]⟩
  have hle : Nat.card (diophTupleSet m r \ primDiophTupleSet m r : Set (Fin m → F)) ≤
      Nat.card Bad := Nat.card_mono (Set.toFinite Bad) hsub
  calc diophFin F m r - primDiophFin F m r
      = (Nat.card (diophTupleSet m r \ primDiophTupleSet m r : Set (Fin m → F)) : ℝ) /
          (Nat.card F : ℝ) ^ m := by
            rw [diophFin_eq_natCard_div, primDiophFin_eq_natCard_div, hadd]
            push_cast; ring
    _ ≤ (Nat.card Bad : ℝ) / (Nat.card F : ℝ) ^ m := by gcongr
    _ ≤ ((m : ℝ) + (m.choose 2 : ℝ)) / (Nat.card F : ℝ) := card_nonPrimLocus_div_le m hr

/-- Over $\mathcal{O}_K$, $\widetilde{\mathrm{dioph}}_m^r(\mathcal{O}_K) \le
\mathrm{dioph}_m^r(\mathcal{O}_K)$. -/
theorem primDiophLocalRing_le_diophLocalRing (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (m : ℕ) (r : 𝒪[K]) :
    primDiophLocalRing K m r ≤ diophLocalRing K m r := by
  let _ : MeasurableSpace 𝒪[K] := borel 𝒪[K]
  have _ := localRingProdMeasure_isProbabilityMeasure K m
  rw [primDiophLocalRing_eq_prodMeasure_real, diophLocalRing_eq_prodMeasure_real]
  exact measureReal_mono (primDiophTupleSet_subset_diophTupleSet m r)

/-- Over $\mathcal{O}_K$, for any unit $r \in \mathcal{O}_K^\times$ and $m \in \mathbb{N}$,
$\mathrm{dioph}_m^r(\mathcal{O}_K) - \widetilde{\mathrm{dioph}}_m^r(\mathcal{O}_K) \le
(m + \binom{m}{2}) / |\kappa_K|$. -/
theorem diophLocalRing_sub_primDiophLocalRing_le {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (m : ℕ) {r : 𝒪[K]} (hr : IsUnit r) :
    diophLocalRing K m r - primDiophLocalRing K m r ≤
      ((m : ℝ) + (m.choose 2 : ℝ)) / (Nat.card 𝓀[K] : ℝ) := by
  let _ : MeasurableSpace 𝒪[K] := borel 𝒪[K]
  have _ := localRingProdMeasure_isProbabilityMeasure K m
  have hmeas_d := measurableSet_diophTupleSet_localRing K m r
  have hmeas_p := measurableSet_primDiophTupleSet_localRing K m r
  have hunion : diophTupleSet m r =
      primDiophTupleSet m r ∪ (diophTupleSet m r \ primDiophTupleSet m r) :=
    (Set.union_sdiff_cancel (primDiophTupleSet_subset_diophTupleSet m r)).symm
  have hdiff : diophLocalRing K m r - primDiophLocalRing K m r =
      (localRingProdMeasure K m).real (diophTupleSet m r \ primDiophTupleSet m r) := by
    rw [diophLocalRing_eq_prodMeasure_real, primDiophLocalRing_eq_prodMeasure_real]
    conv_lhs => enter [1]; rw [hunion]
    rw [measureReal_union disjoint_sdiff_self_right (hmeas_d.diff hmeas_p)]
    ring
  let Bad : Set (Fin m → 𝓀[K]) := {b | (∃ i : Fin m, b i = 0) ∨
    ∃ i j : Fin m, i < j ∧ b i * b j + IsLocalRing.residue 𝒪[K] r = 0}
  have hsub : diophTupleSet m r \ primDiophTupleSet m r ⊆
      {a : Fin m → 𝒪[K] | (fun i ↦ IsLocalRing.residue 𝒪[K] (a i)) ∈ Bad} := by
    rintro a ⟨had, hap⟩
    rw [mem_primDiophTupleSet, isPrimDrTuple_def] at hap
    push Not at hap
    have hap' := hap (mem_diophTupleSet.mp had)
    by_cases h0 : ∃ i : Fin m, ¬ IsUnit (a i)
    · obtain ⟨i, hi⟩ := h0
      exact Or.inl ⟨i, not_not.mp ((IsLocalRing.residue_ne_zero_iff_isUnit (a i)).not.mpr hi)⟩
    · push Not at h0
      obtain ⟨i, j, hij, hiju⟩ := hap' h0
      have hij0 : IsLocalRing.residue 𝒪[K] (a i) * IsLocalRing.residue 𝒪[K] (a j) +
          IsLocalRing.residue 𝒪[K] r = 0 := by
        rw [← map_mul, ← map_add]
        exact not_not.mp ((IsLocalRing.residue_ne_zero_iff_isUnit _).not.mpr hiju)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Or.inr ⟨i, j, hlt, hij0⟩
      · exact Or.inr ⟨j, i, hgt, by rwa [mul_comm]⟩
  have hr_ne : IsLocalRing.residue 𝒪[K] r ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit r).mpr hr
  calc diophLocalRing K m r - primDiophLocalRing K m r
      = (localRingProdMeasure K m).real (diophTupleSet m r \ primDiophTupleSet m r) := hdiff
    _ ≤ (localRingProdMeasure K m).real
          {a : Fin m → 𝒪[K] | (fun i ↦ IsLocalRing.residue 𝒪[K] (a i)) ∈ Bad} :=
        measureReal_mono hsub
    _ = (Nat.card Bad : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ m :=
        localRingProdMeasure_real_preimage_residue K m Bad
    _ ≤ ((m : ℝ) + (m.choose 2 : ℝ)) / (Nat.card 𝓀[K] : ℝ) :=
        card_nonPrimLocus_div_le m hr_ne

/-- In odd residue characteristic, for any unit $r \in \mathcal{O}_K^\times$ and $m \in \mathbb{N}$,
$|\mathrm{dioph}_m^r(\mathcal{O}_K) - \mathrm{dioph}_m^{\bar r}(\kappa_K)| \le
(m + \binom{m}{2}) / |\kappa_K|$. -/
theorem abs_diophLocalRing_sub_diophFin_le {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2)
    (m : ℕ) {r : 𝒪[K]} (hr : IsUnit r) :
    |diophLocalRing K m r - diophFin 𝓀[K] m (IsLocalRing.residue 𝒪[K] r)| ≤
      ((m : ℝ) + (m.choose 2 : ℝ)) / (Nat.card 𝓀[K] : ℝ) := by
  have h1 := primDiophLocalRing_le_diophLocalRing K m r
  have h2 := diophLocalRing_sub_primDiophLocalRing_le m hr
  have h3 := primDiophFin_le_diophFin 𝓀[K] m (IsLocalRing.residue 𝒪[K] r)
  have h4 := diophFin_sub_primDiophFin_le m ((IsLocalRing.residue_ne_zero_iff_isUnit r).mpr hr)
  have heq := primDiophLocalRing_eq_primDiophFin K hchar m r
  rw [abs_le]
  constructor <;> linarith

/-- Over $\mathbb{Z}_p$, $\widetilde{\mathrm{dioph}}_m^r(\mathbb{Z}_p) \le
\mathrm{dioph}_m^r(\mathbb{Z}_p)$. -/
theorem primDiophPadic_le_diophPadic (m p : ℕ) [Fact p.Prime] (r : ℤ_[p]) :
    primDiophPadic m p r ≤ diophPadic m p r := by
  rw [primDiophPadic_eq_primDiophLocalRing, diophPadic_eq_diophLocalRing]
  exact primDiophLocalRing_le_diophLocalRing ℚ_[p] m _

/-- For an odd prime $p$ and $r \in \mathbb{Z}_p$ with $\bar r \ne 0 \in \mathbb{Z}/p\mathbb{Z}$,
$|\mathrm{dioph}_m^r(\mathbb{Z}_p) - \mathrm{dioph}_m^{\bar r}(\mathbb{Z}/p\mathbb{Z})| \le
(m + \binom{m}{2}) / p$. -/
theorem abs_diophPadic_sub_diophFin_le (m : ℕ) {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {r : ℤ_[p]} (hr : PadicInt.toZMod r ≠ 0) :
    |diophPadic m p r - diophFin (ZMod p) m (PadicInt.toZMod r)| ≤
      ((m : ℝ) + (m.choose 2 : ℝ)) / (p : ℝ) := by
  have hchar : ringChar 𝓀[ℚ_[p]] ≠ 2 := by rw [ringChar_residueField_padic p]; exact hp
  let rO : 𝒪[ℚ_[p]] := (Padic.integerRingEquiv p).symm r
  have hrO : IsUnit rO :=
    (isUnit_padicInt_iff_toZMod_ne_zero.mpr hr).map (Padic.integerRingEquiv p).symm
  have hfin : diophFin (ZMod p) m (PadicInt.toZMod r) =
      diophFin 𝓀[ℚ_[p]] m (IsLocalRing.residue 𝒪[ℚ_[p]] rO) := by
    rw [← padicResidueEquivZMod_symm_residue p r]
    exact diophFin_ringEquiv (padicResidueEquivZMod p) m (IsLocalRing.residue 𝒪[ℚ_[p]] rO)
  rw [diophPadic_eq_diophLocalRing, hfin]
  have h := abs_diophLocalRing_sub_diophFin_le hchar m hrO
  rwa [Padic.natCard_residueField p] at h

/-- For an odd prime $p$ and $r \in \mathbb{Z}_p$ with $\bar r \ne 0 \in \mathbb{Z}/p\mathbb{Z}$,
$|\mathrm{dioph}_3^r(\mathbb{Z}_p) - \mathrm{dioph}_3^{\bar r}(\mathbb{Z}/p\mathbb{Z})| \le
6 / p$. -/
theorem abs_diophPadic_three_sub_diophFin_le {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {r : ℤ_[p]} (hr : PadicInt.toZMod r ≠ 0) :
    |diophPadic 3 p r - diophFin (ZMod p) 3 (PadicInt.toZMod r)| ≤ 6 / (p : ℝ) := by
  have h := abs_diophPadic_sub_diophFin_le 3 hp hr
  norm_num at h
  exact h

/-! ### Zero-Shift ($r = 0$) Unit-Coset Lower Bounds -/

/-- Over a finite field $F$ of odd characteristic, for $m \ge 1$, the two disjoint families of
constant-character unit $m$-tuples (all nonzero squares and all nonsquares) yield
$2 ((|F| - 1) / (2 |F|))^m \le \widetilde{\mathrm{dioph}}_m^0(F)$. -/
theorem primDiophFin_zero_ge {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2)
    {m : ℕ} (hm : 1 ≤ m) :
    2 * (((Nat.card F : ℝ) - 1) / (2 * (Nat.card F : ℝ))) ^ m ≤ primDiophFin F m 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  classical
  let U₁ : Finset (Fin m → F) := Finset.univ.filter fun a ↦ ∀ i, a i ≠ 0 ∧ IsSquare (a i)
  let U₂ : Finset (Fin m → F) := Finset.univ.filter fun a ↦ ∀ i, ¬ IsSquare (a i)
  have hdisj : Disjoint U₁ U₂ := Finset.disjoint_left.mpr fun a ha1 ha2 ↦
    (Finset.mem_filter.mp ha2).2 ⟨0, hm⟩ ((Finset.mem_filter.mp ha1).2 ⟨0, hm⟩).2
  let P : Finset (Fin m → F) := (primDiophTupleSet m (0 : F)).toFinset
  have hsub : U₁ ∪ U₂ ⊆ P := by
    intro a ha
    rw [Set.mem_toFinset, mem_primDiophTupleSet, isPrimDrTuple_field_iff]
    rcases Finset.mem_union.mp ha with ha1 | ha2
    · have ha1' := (Finset.mem_filter.mp ha1).2
      refine ⟨(isDrTuple_def _ _).mpr fun i j _ ↦ ?_, fun i ↦ (ha1' i).1, fun i j _ ↦ ?_⟩
      · rw [add_zero]; exact (ha1' i).2.mul (ha1' j).2
      · rw [add_zero]; exact mul_ne_zero (ha1' i).1 (ha1' j).1
    · have ha2' := (Finset.mem_filter.mp ha2).2
      have hnz (i : Fin m) : a i ≠ 0 := fun h0 ↦ ha2' i (h0 ▸ IsSquare.zero)
      refine ⟨(isDrTuple_def _ _).mpr fun i j _ ↦ ?_, hnz, fun i j _ ↦ ?_⟩
      · rw [add_zero]
        have hχi : finQuadChar F (a i) = -1 :=
          finQuadChar_eq_neg_one_iff.mpr ⟨hnz i, ha2' i⟩
        have hχj : finQuadChar F (a j) = -1 :=
          finQuadChar_eq_neg_one_iff.mpr ⟨hnz j, ha2' j⟩
        have hχ : finQuadChar F (a i * a j) = 1 := by rw [finQuadChar_mul, hχi, hχj]; norm_num
        exact (finQuadChar_eq_one_iff.mp hχ).2
      · rw [add_zero]; exact mul_ne_zero (hnz i) (hnz j)
  have hU1_card : U₁.card = ((Nat.card F - 1) / 2) ^ m := by
    calc U₁.card = Fintype.card U₁ := (Fintype.card_coe U₁).symm
      _ = Fintype.card (Fin m → {x : F // x ≠ 0 ∧ IsSquare x}) := Fintype.card_congr
          { toFun := fun x i ↦ ⟨x.1 i, (Finset.mem_filter.mp x.2).2 i⟩
            invFun := fun f ↦ ⟨fun i ↦ (f i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun i ↦ (f i).2⟩⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
      _ = ((Nat.card F - 1) / 2) ^ m := by
          rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card,
            card_isSquare_ne_zero_eq hchar]
  have hU2_card : U₂.card = ((Nat.card F - 1) / 2) ^ m := by
    calc U₂.card = Fintype.card U₂ := (Fintype.card_coe U₂).symm
      _ = Fintype.card (Fin m → {x : F // ¬ IsSquare x}) := Fintype.card_congr
          { toFun := fun x i ↦ ⟨x.1 i, (Finset.mem_filter.mp x.2).2 i⟩
            invFun := fun f ↦ ⟨fun i ↦ (f i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun i ↦ (f i).2⟩⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
      _ = ((Nat.card F - 1) / 2) ^ m := by
          rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card,
            card_not_isSquare_eq hchar]
  have hP_ge : 2 * ((Nat.card F - 1) / 2) ^ m ≤ Nat.card (primDiophTupleSet m (0 : F)) := by
    have hc : Nat.card (primDiophTupleSet m (0 : F)) = P.card := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    rw [hc]
    calc 2 * ((Nat.card F - 1) / 2) ^ m
        = U₁.card + U₂.card := by rw [hU1_card, hU2_card]; ring
      _ = (U₁ ∪ U₂).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ P.card := Finset.card_le_card hsub
  have heven := (card_squares_and_nonsquares_aux hchar).2.2
  have h1le : 1 ≤ Nat.card F := Nat.card_pos
  have hhalf : (((Nat.card F - 1) / 2 : ℕ) : ℝ) = ((Nat.card F : ℝ) - 1) / 2 := by
    have h2 : ((2 * ((Nat.card F - 1) / 2) : ℕ) : ℝ) = ((Nat.card F - 1 : ℕ) : ℝ) := by
      exact_mod_cast heven
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h1le, Nat.cast_one] at h2
    linarith
  rw [primDiophFin_eq_natCard_div]
  calc 2 * (((Nat.card F : ℝ) - 1) / (2 * (Nat.card F : ℝ))) ^ m
      = (2 * (((Nat.card F : ℝ) - 1) / 2) ^ m) / (Nat.card F : ℝ) ^ m := by
          rw [div_mul_eq_div_div, div_pow, mul_div_assoc]
    _ = ((2 * ((Nat.card F - 1) / 2) ^ m : ℕ) : ℝ) / (Nat.card F : ℝ) ^ m := by
          rw [← hhalf]; push_cast; rfl
    _ ≤ (Nat.card (primDiophTupleSet m (0 : F)) : ℝ) / (Nat.card F : ℝ) ^ m := by gcongr

/-- Over a finite field $F$ of odd characteristic, for $m \ge 1$,
$2 ((|F| - 1) / (2 |F|))^m \le \mathrm{dioph}_m^0(F)$. -/
theorem diophFin_zero_ge {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2)
    {m : ℕ} (hm : 1 ≤ m) :
    2 * (((Nat.card F : ℝ) - 1) / (2 * (Nat.card F : ℝ))) ^ m ≤ diophFin F m 0 :=
  (primDiophFin_zero_ge hchar hm).trans (primDiophFin_le_diophFin F m 0)

/-- Over $\mathcal{O}_K$ in odd residue characteristic, for $m \ge 1$,
$2 ((|\kappa_K| - 1) / (2 |\kappa_K|))^m \le \mathrm{dioph}_m^0(\mathcal{O}_K)$. -/
theorem diophLocalRing_zero_ge {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2)
    {m : ℕ} (hm : 1 ≤ m) :
    2 * (((Nat.card 𝓀[K] : ℝ) - 1) / (2 * (Nat.card 𝓀[K] : ℝ))) ^ m ≤ diophLocalRing K m 0 := by
  calc 2 * (((Nat.card 𝓀[K] : ℝ) - 1) / (2 * (Nat.card 𝓀[K] : ℝ))) ^ m
      ≤ primDiophFin 𝓀[K] m 0 := primDiophFin_zero_ge hchar hm
    _ = primDiophLocalRing K m 0 := by
          simpa using (primDiophLocalRing_eq_primDiophFin K hchar m 0).symm
    _ ≤ diophLocalRing K m 0 := primDiophLocalRing_le_diophLocalRing K m 0

/-- Over $\mathbb{Z}_p$ for an odd prime $p$ and $m \ge 1$,
$2 ((p - 1) / (2 p))^m \le \mathrm{dioph}_m^0(\mathbb{Z}_p)$. -/
theorem diophPadic_zero_ge {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {m : ℕ} (hm : 1 ≤ m) :
    2 * (((p : ℝ) - 1) / (2 * (p : ℝ))) ^ m ≤ diophPadic m p 0 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  calc 2 * (((p : ℝ) - 1) / (2 * (p : ℝ))) ^ m
      = 2 * (((Nat.card (ZMod p) : ℝ) - 1) / (2 * (Nat.card (ZMod p) : ℝ))) ^ m := by
          rw [Nat.card_zmod]
    _ ≤ primDiophFin (ZMod p) m 0 := primDiophFin_zero_ge hchar hm
    _ = primDiophPadic m p 0 := by
          simpa using (primDiophPadic_eq_primDiophFin m p hp 0).symm
    _ ≤ diophPadic m p 0 := primDiophPadic_le_diophPadic m p 0

end Papers.arxiv_1902_09048

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tai Do Duc, Bernhard Schmidt, "Unique
   Differences in Symmetric Subsets of $\mathbb{F}_p$", arXiv:1902.05195 (v1),
   https://arxiv.org/abs/1902.05195. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Cyclotomic.PrimeAutomorphism
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

import Mathlib.Analysis.MeanInequalities
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic

/-!
# Cyclotomic Mean Square Norm and Cassels's Identity

This module formalizes cyclotomic integers $\mathbb{Z}[\zeta_m] \subseteq \mathbb{C}$, $n$-Weil
numbers, the ring-of-integers equivalence $\mathbb{Z}[\zeta_m] \simeq_a \mathcal{O}_K$ for
$K = \mathbb{Q}(\zeta_m)$, the mean square norm $\mathcal{M}(Y)$, the AM-GM lower bound
$\mathcal{M}(Y) \ge 1$ for nonzero $Y \in \mathbb{Z}[\zeta_m]$, and Cassels's identity relating
$\mathcal{M}(X)$ to pairwise differences in $\mathbb{Z}[\zeta_{m'}]$.

## Main declarations

- `Papers.arxiv_1902_05195.zeta`: the canonical primitive $m$-th root of unity
  $\zeta_m = \exp(2\pi i / m) \in \mathbb{C}$.
- `Papers.arxiv_1902_05195.cyclotomicInt`: the subalgebra
  $\mathbb{Z}[\zeta_m] \subseteq \mathbb{C}$.
- `Papers.arxiv_1902_05195.IsWeilNumber`: predicate asserting $Y \in \mathbb{Z}[\zeta_m]$ and
  $|Y|^2 = n$.
- `Papers.arxiv_1902_05195.cyclotomicIntEquivRingOfIntegers`: canonical $\mathbb{Z}$-algebra
  equivalence between $\mathbb{Z}[\zeta_m]$ and the ring of integers of
  `Complex.cyclotomicIntermediateField m`.
- `Papers.arxiv_1902_05195.meanSqNorm`: the mean square norm
  $\mathcal{M}(Y) = \frac{1}{\varphi(m)} \sum_{\sigma} |Y^\sigma|^2$.
- `Papers.arxiv_1902_05195.one_le_meanSqNorm`: AM-GM lower bound $\mathcal{M}(Y) \ge 1$ for
  nonzero $Y \in \mathbb{Z}[\zeta_m]$.
- `Papers.arxiv_1902_05195.cassels_meanSqNorm_eq_sum`: Cassels's identity
  $(p - 1)\mathcal{M}(X) = \sum_{i < j} \mathcal{M}(X_i - X_j)$.

## Source correspondence

Corresponds to the preliminaries of Section 7 (Application to Weil Numbers), specifically
Eq. (26) and Result 7.1 of `arXiv:1902.05195v1`.
-/

public section

namespace Papers.arxiv_1902_05195

/-! ### Primitive roots of unity, cyclotomic integers, and Weil numbers -/

/-- The canonical primitive `m`-th root of unity `\zeta_m = \exp(2\pi i / m)` in `ℂ`. -/
noncomputable def zeta (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))

theorem zeta_def (m : ℕ) :
    zeta m = Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) := by
  rfl

/-- For `m ≠ 0`, `zeta m` is a primitive `m`-th root of unity in `ℂ`. -/
theorem isPrimitiveRoot_zeta {m : ℕ} (hm : m ≠ 0) : IsPrimitiveRoot (zeta m) m := by
  rw [zeta_def]
  exact Complex.isPrimitiveRoot_exp m hm

/-- The `m`-th power of `zeta m` equals `1`. -/
theorem zeta_pow_eq_one (m : ℕ) : zeta m ^ m = 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact pow_zero _
  · exact (isPrimitiveRoot_zeta hm).pow_eq_one

/-- For every `m : ℕ`, `zeta m` is nonzero. -/
theorem zeta_ne_zero (m : ℕ) : zeta m ≠ 0 := by
  rw [zeta_def]
  exact Complex.exp_ne_zero _

/-- The first root of unity `zeta 1` equals `1`. -/
theorem zeta_one : zeta 1 = 1 := by
  simpa using zeta_pow_eq_one 1

/-- If `m₁ ∣ m₂` with `m₂ ≠ 0`, then `zeta m₁ = zeta m₂ ^ (m₂ / m₁)`. -/
theorem zeta_eq_pow_of_dvd {m₁ m₂ : ℕ} (hm₂ : m₂ ≠ 0) (hdvd : m₁ ∣ m₂) :
    zeta m₁ = zeta m₂ ^ (m₂ / m₁) := by
  have hm₁ : m₁ ≠ 0 := fun h ↦ hm₂ (by rw [h, zero_dvd_iff] at hdvd; exact hdvd)
  rw [zeta_def, zeta_def, ← Complex.exp_nat_mul]
  congr 1
  have hmul : (m₂ / m₁ : ℕ) * m₁ = m₂ := Nat.div_mul_cancel hdvd
  have hmulC : ((m₂ / m₁ : ℕ) : ℂ) * (m₁ : ℂ) = (m₂ : ℂ) := by
    exact_mod_cast hmul
  have hm₁C : (m₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm₁
  have hm₂C : (m₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm₂
  field_simp [hm₁C, hm₂C]
  rw [mul_comm, hmulC]

/-- Complex conjugation maps `zeta m` to `(zeta m)⁻¹`. -/
theorem starRingEnd_zeta (m : ℕ) : starRingEnd ℂ (zeta m) = (zeta m)⁻¹ := by
  rw [zeta_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

/-- For `m ≠ 0`, complex conjugation maps `zeta m` to `zeta m ^ (m - 1)`. -/
theorem starRingEnd_zeta_eq_pow {m : ℕ} (hm : m ≠ 0) :
    starRingEnd ℂ (zeta m) = zeta m ^ (m - 1) := by
  rw [starRingEnd_zeta]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm)]
  exact zeta_pow_eq_one m

/-- The ring of cyclotomic integers `\mathbb{Z}[\zeta_m]` as a `ℤ`-subalgebra of `ℂ`. -/
noncomputable def cyclotomicInt (m : ℕ) : Subalgebra ℤ ℂ :=
  Algebra.adjoin ℤ ({zeta m} : Set ℂ)

theorem cyclotomicInt_def (m : ℕ) :
    cyclotomicInt m = Algebra.adjoin ℤ ({zeta m} : Set ℂ) := by
  rfl

/-- The generator `zeta m` lies in `cyclotomicInt m`. -/
theorem zeta_mem_cyclotomicInt (m : ℕ) : zeta m ∈ cyclotomicInt m := by
  rw [cyclotomicInt_def]
  exact Algebra.subset_adjoin (Set.mem_singleton (zeta m))

/-- For nonzero `m`, `zeta m` lies in `Complex.cyclotomicIntermediateField m`. -/
theorem zeta_mem_cyclotomicIntermediateField {m : ℕ} [NeZero m] :
    zeta m ∈ Complex.cyclotomicIntermediateField m :=
  Complex.mem_cyclotomicIntermediateField_of_pow_eq_one (zeta_pow_eq_one m)

/-- Every cyclotomic integer in `\mathbb{Z}[\zeta_m]` belongs to the cyclotomic field
`\mathbb{Q}(\zeta_m)`. -/
theorem cyclotomicInt_le_cyclotomicIntermediateField {m : ℕ} [NeZero m] :
    ∀ Y ∈ cyclotomicInt m, Y ∈ Complex.cyclotomicIntermediateField m := by
  intro Y hY
  rw [cyclotomicInt_def] at hY
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hY
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact zeta_mem_cyclotomicIntermediateField
  · intro r
    exact intCast_mem (Complex.cyclotomicIntermediateField m) r
  · intro x y _ _ hx hy
    exact add_mem hx hy
  · intro x y _ _ hx hy
    exact mul_mem hx hy

/-- If `m₁ ∣ m₂` with `m₂ ≠ 0`, then `\mathbb{Z}[\zeta_{m₁}] ≤ \mathbb{Z}[\zeta_{m₂}]`. -/
theorem cyclotomicInt_le_of_dvd {m₁ m₂ : ℕ} (hm₂ : m₂ ≠ 0) (hdvd : m₁ ∣ m₂) :
    cyclotomicInt m₁ ≤ cyclotomicInt m₂ := by
  rw [cyclotomicInt_def, Algebra.adjoin_le_iff, Set.singleton_subset_iff,
    zeta_eq_pow_of_dvd hm₂ hdvd]
  exact pow_mem (zeta_mem_cyclotomicInt m₂) _

/-- Complex conjugation preserves `\mathbb{Z}[\zeta_m]` for `m ≠ 0`. -/
theorem starRingEnd_mem_cyclotomicInt {m : ℕ} (hm : m ≠ 0) {Y : ℂ} (hY : Y ∈ cyclotomicInt m) :
    starRingEnd ℂ Y ∈ cyclotomicInt m := by
  rw [cyclotomicInt_def] at hY
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hY
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx, starRingEnd_zeta_eq_pow hm]
    exact pow_mem (zeta_mem_cyclotomicInt m) _
  · intro r
    simpa only [eq_intCast, map_intCast] using intCast_mem (cyclotomicInt m) r
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro x y _ _ hx hy
    rw [map_mul]
    exact mul_mem hx hy

/-- An element `Y ∈ \mathbb{Z}[\zeta_m]` is an `n`-Weil number if `|Y|^2 = n`
(equivalently `Y * starRingEnd ℂ Y = n`). -/
def IsWeilNumber (m n : ℕ) (Y : ℂ) : Prop :=
  Y ∈ cyclotomicInt m ∧ Complex.normSq Y = (n : ℝ)

theorem isWeilNumber_def (m n : ℕ) (Y : ℂ) :
    IsWeilNumber m n Y = (Y ∈ cyclotomicInt m ∧ Complex.normSq Y = (n : ℝ)) := by
  rfl

@[simp]
theorem isWeilNumber_iff {m n : ℕ} {Y : ℂ} :
    IsWeilNumber m n Y ↔ Y ∈ cyclotomicInt m ∧ Complex.normSq Y = (n : ℝ) := by
  rfl

/-- An element `Y` is an `n`-Weil number in `\mathbb{Z}[\zeta_m]` if and only if
`Y ∈ \mathbb{Z}[\zeta_m]` and `Y * starRingEnd ℂ Y = n`. -/
theorem isWeilNumber_iff_mul_conj {m n : ℕ} {Y : ℂ} :
    IsWeilNumber m n Y ↔ Y ∈ cyclotomicInt m ∧ Y * starRingEnd ℂ Y = (n : ℂ) := by
  rw [isWeilNumber_iff, Complex.mul_conj, ← Complex.ofReal_natCast, Complex.ofReal_inj]

/-! ### Galois automorphisms and ring of integers bridge -/

private lemma ringHom_eq_on_cyclotomicIntermediateField {m : ℕ} {f g : ℂ →+* ℂ}
    (h : ∀ z : ℂ, z ^ m = 1 → f z = g z) {Y : ℂ}
    (hY : Y ∈ Complex.cyclotomicIntermediateField m) : f Y = g Y := by
  let F : IntermediateField ℚ ℂ := (f.eqLocusField g).toIntermediateField fun q ↦ by
    change f (algebraMap ℚ ℂ q) = g (algebraMap ℚ ℂ q)
    simp
  have hle : Complex.cyclotomicIntermediateField m ≤ F :=
    Complex.cyclotomicIntermediateField_le_iff.mpr fun z _ hz ↦ h z hz
  exact hle hY

private lemma normSq_eq_one_of_pow_eq_one {k : ℕ} (hk : k ≠ 0) {z : ℂ} (hz : z ^ k = 1) :
    Complex.normSq z = 1 := by
  have hpow : Complex.normSq z ^ k = 1 := by
    rw [← map_pow, hz, map_one]
  exact (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg z) hk).mp hpow

/-- On `\mathbb{Q}(\zeta_m)`, complex conjugation coincides with the cyclotomic automorphism
corresponding to `-1 ∈ (ZMod m)ˣ`. -/
theorem starRingEnd_eq_cyclotomicRingHom_neg_one {m : ℕ} [NeZero m] {Y : ℂ}
    (hY : Y ∈ Complex.cyclotomicIntermediateField m) :
    starRingEnd ℂ Y = Complex.cyclotomicRingHom m (-1) Y := by
  refine ringHom_eq_on_cyclotomicIntermediateField (fun z hz ↦ ?_) hY
  rw [Complex.cyclotomicRingHom_apply_of_pow_eq_one (-1) hz]
  have hmul_conj : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, normSq_eq_one_of_pow_eq_one (NeZero.ne m) hz, Complex.ofReal_one]
  have hz0 : z ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at hmul_conj
    exact zero_ne_one hmul_conj
  have hmod : (((-1 : (ZMod m)ˣ) : ZMod m).val + 1) ≡ 0 [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp
  have hmul_pow : z * z ^ (((-1 : (ZMod m)ˣ) : ZMod m).val) = 1 := by
    rw [mul_comm, ← pow_succ, pow_eq_pow_of_modEq hmod hz, pow_zero]
  exact mul_left_cancel₀ hz0 (hmul_conj.trans hmul_pow.symm)

/-- Complex conjugation preserves the cyclotomic field `\mathbb{Q}(\zeta_m)`. -/
theorem starRingEnd_mem_cyclotomicIntermediateField {m : ℕ} [NeZero m] {Y : ℂ}
    (hY : Y ∈ Complex.cyclotomicIntermediateField m) :
    starRingEnd ℂ Y ∈ Complex.cyclotomicIntermediateField m := by
  rw [starRingEnd_eq_cyclotomicRingHom_neg_one hY, Complex.cyclotomicRingHom_apply]
  change Complex.cyclotomicRingEquiv m (-1) (⟨Y, hY⟩ : Complex.cyclotomicIntermediateField m) ∈ _
  rw [Complex.cyclotomicRingEquiv_coe]
  exact (Complex.cyclotomicSubfieldAut m (-1) ⟨Y, hY⟩).2

/-- Cyclotomic automorphisms commute with complex conjugation on `\mathbb{Q}(\zeta_m)`. -/
theorem cyclotomicRingHom_starRingEnd {m : ℕ} [NeZero m] (u : (ZMod m)ˣ) {Y : ℂ}
    (hY : Y ∈ Complex.cyclotomicIntermediateField m) :
    Complex.cyclotomicRingHom m u (starRingEnd ℂ Y) =
      starRingEnd ℂ (Complex.cyclotomicRingHom m u Y) := by
  change ((Complex.cyclotomicRingHom m u).comp (starRingEnd ℂ)) Y =
    ((starRingEnd ℂ).comp (Complex.cyclotomicRingHom m u)) Y
  refine ringHom_eq_on_cyclotomicIntermediateField (fun z hz ↦ ?_) hY
  have hzc : (starRingEnd ℂ z) ^ m = 1 := by
    rw [← map_pow, hz, map_one]
  simp only [RingHom.comp_apply]
  rw [Complex.cyclotomicRingHom_apply_of_pow_eq_one u hzc,
    Complex.cyclotomicRingHom_apply_of_pow_eq_one u hz, map_pow]

/-- Cyclotomic automorphisms preserve `\mathbb{Z}[\zeta_m]`. -/
theorem cyclotomicRingHom_mem_cyclotomicInt {m : ℕ} [NeZero m] (u : (ZMod m)ˣ) {Y : ℂ}
    (hY : Y ∈ cyclotomicInt m) : Complex.cyclotomicRingHom m u Y ∈ cyclotomicInt m := by
  rw [cyclotomicInt_def] at hY
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hY
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx, Complex.cyclotomicRingHom_apply_of_pow_eq_one u (zeta_pow_eq_one m)]
    exact pow_mem (zeta_mem_cyclotomicInt m) _
  · intro r
    simpa only [eq_intCast, map_intCast] using intCast_mem (cyclotomicInt m) r
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro x y _ _ hx hy
    rw [map_mul]
    exact mul_mem hx hy

/-- Restriction compatibility of `Complex.cyclotomicRingHom` along divisibility `m₁ ∣ m₂`. -/
theorem cyclotomicRingHom_eq_of_dvd {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hdvd : m₁ ∣ m₂)
    (u : (ZMod m₂)ˣ) {Y : ℂ} (hY : Y ∈ Complex.cyclotomicIntermediateField m₁) :
    Complex.cyclotomicRingHom m₂ u Y =
      Complex.cyclotomicRingHom m₁ (ZMod.unitsMap hdvd u) Y := by
  refine ringHom_eq_on_cyclotomicIntermediateField (fun z hz ↦ ?_) hY
  obtain ⟨k, hk⟩ := hdvd
  have hz₂ : z ^ m₂ = 1 := by
    rw [hk, pow_mul, hz, one_pow]
  rw [Complex.cyclotomicRingHom_apply_of_pow_eq_one u hz₂,
    Complex.cyclotomicRingHom_apply_of_pow_eq_one (ZMod.unitsMap ⟨k, hk⟩ u) hz]
  refine pow_eq_pow_of_modEq ?_ hz
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.unitsMap_val,
    ← ZMod.castHom_apply (R := ZMod m₁) (h := ⟨k, hk⟩) (u : ZMod m₂)]
  conv_rhs => rw [← ZMod.natCast_zmod_val (u : ZMod m₂)]
  rw [map_natCast]

/-- The canonical primitive `m`-th root of unity viewed as an element of
`Complex.cyclotomicIntermediateField m`. -/
noncomputable def zetaInField (m : ℕ) [NeZero m] : Complex.cyclotomicIntermediateField m :=
  ⟨zeta m, zeta_mem_cyclotomicIntermediateField⟩

theorem zetaInField_def (m : ℕ) [NeZero m] :
    zetaInField m = ⟨zeta m, zeta_mem_cyclotomicIntermediateField⟩ := by
  rfl

@[simp]
theorem coe_zetaInField (m : ℕ) [NeZero m] : (zetaInField m : ℂ) = zeta m := by
  rfl

/-- `zetaInField m` is a primitive `m`-th root of unity in
`Complex.cyclotomicIntermediateField m`. -/
theorem isPrimitiveRoot_zetaInField (m : ℕ) [NeZero m] : IsPrimitiveRoot (zetaInField m) m := by
  refine (IsPrimitiveRoot.iff_def _ m).mpr ⟨Subtype.ext (zeta_pow_eq_one m), fun l hl ↦ ?_⟩
  have hl' : zeta m ^ l = 1 := by
    simpa [coe_zetaInField] using congrArg Subtype.val hl
  exact (isPrimitiveRoot_zeta (NeZero.ne m)).dvd_of_pow_eq_one l hl'

private noncomputable def adjoinZetaEquivCyclotomicInt (m : ℕ) [NeZero m] :
    Algebra.adjoin ℤ ({zetaInField m} : Set (Complex.cyclotomicIntermediateField m)) ≃ₐ[ℤ]
      cyclotomicInt m :=
  let ι : Complex.cyclotomicIntermediateField m →ₐ[ℤ] ℂ :=
    (Complex.cyclotomicIntermediateField m).val.restrictScalars ℤ
  have hmap :
      Subalgebra.map ι (Algebra.adjoin ℤ ({zetaInField m} : Set _)) = cyclotomicInt m := by
    rw [cyclotomicInt_def, AlgHom.map_adjoin, Set.image_singleton]
    rfl
  (Subalgebra.equivMapOfInjective
    (Algebra.adjoin ℤ ({zetaInField m} : Set (Complex.cyclotomicIntermediateField m)))
    ι Subtype.val_injective).trans (Subalgebra.equivOfEq _ _ hmap)

/-- Canonical `ℤ`-algebra equivalence between `cyclotomicInt m` and the ring of integers of
`Complex.cyclotomicIntermediateField m`. -/
noncomputable def cyclotomicIntEquivRingOfIntegers (m : ℕ) [NeZero m] :
    cyclotomicInt m ≃ₐ[ℤ] NumberField.RingOfIntegers (Complex.cyclotomicIntermediateField m) := by
  have : IsCyclotomicExtension ({m} : Set ℕ) ℚ (Complex.cyclotomicIntermediateField m) :=
    Complex.isCyclotomicExtension_cyclotomicIntermediateField m
  exact (adjoinZetaEquivCyclotomicInt m).symm.trans
    (isPrimitiveRoot_zetaInField m).adjoinEquivRingOfIntegers

/-- `cyclotomicIntEquivRingOfIntegers` preserves the underlying complex value. -/
theorem coe_cyclotomicIntEquivRingOfIntegers (m : ℕ) [NeZero m] (x : cyclotomicInt m) :
    ((cyclotomicIntEquivRingOfIntegers m x : Complex.cyclotomicIntermediateField m) : ℂ) = x := by
  have : IsCyclotomicExtension ({m} : Set ℕ) ℚ (Complex.cyclotomicIntermediateField m) :=
    Complex.isCyclotomicExtension_cyclotomicIntermediateField m
  have hdef : cyclotomicIntEquivRingOfIntegers m x =
      (isPrimitiveRoot_zetaInField m).adjoinEquivRingOfIntegers
        ((adjoinZetaEquivCyclotomicInt m).symm x) := by
    rfl
  have hcoe :
      (((isPrimitiveRoot_zetaInField m).adjoinEquivRingOfIntegers
          ((adjoinZetaEquivCyclotomicInt m).symm x) :
          Complex.cyclotomicIntermediateField m)) =
        ((adjoinZetaEquivCyclotomicInt m).symm x : Complex.cyclotomicIntermediateField m) := by
    simp
  rw [hdef, hcoe]
  exact congrArg Subtype.val ((adjoinZetaEquivCyclotomicInt m).apply_symm_apply x)

/-- The inverse of `cyclotomicIntEquivRingOfIntegers` preserves the underlying complex value. -/
theorem coe_cyclotomicIntEquivRingOfIntegers_symm (m : ℕ) [NeZero m]
    (x : NumberField.RingOfIntegers (Complex.cyclotomicIntermediateField m)) :
    ((cyclotomicIntEquivRingOfIntegers m).symm x : ℂ) =
      ((x : Complex.cyclotomicIntermediateField m) : ℂ) := by
  simpa using (coe_cyclotomicIntEquivRingOfIntegers m
    ((cyclotomicIntEquivRingOfIntegers m).symm x)).symm

/-- An element `Y ∈ \mathbb{Q}(\zeta_m)` belongs to `\mathbb{Z}[\zeta_m]` if and only if it is
integral over `\mathbb{Z}`. -/
theorem mem_cyclotomicInt_iff_isIntegral {m : ℕ} [NeZero m] {Y : ℂ}
    (hY : Y ∈ Complex.cyclotomicIntermediateField m) :
    Y ∈ cyclotomicInt m ↔ IsIntegral ℤ (⟨Y, hY⟩ : Complex.cyclotomicIntermediateField m) := by
  constructor
  · intro hmem
    have hval : (cyclotomicIntEquivRingOfIntegers m ⟨Y, hmem⟩ :
        Complex.cyclotomicIntermediateField m) = ⟨Y, hY⟩ :=
      Subtype.ext (coe_cyclotomicIntEquivRingOfIntegers m ⟨Y, hmem⟩)
    rw [← hval]
    exact (cyclotomicIntEquivRingOfIntegers m ⟨Y, hmem⟩).2
  · intro hint
    let y : NumberField.RingOfIntegers (Complex.cyclotomicIntermediateField m) := ⟨⟨Y, hY⟩, hint⟩
    have hcoe : ((cyclotomicIntEquivRingOfIntegers m).symm y : ℂ) = Y :=
      coe_cyclotomicIntEquivRingOfIntegers_symm m y
    rw [← hcoe]
    exact ((cyclotomicIntEquivRingOfIntegers m).symm y).2

/-- The ring of integers of `Complex.cyclotomicIntermediateField m` is an `{m}`-cyclotomic
extension of `ℤ`. -/
theorem isCyclotomicExtension_ringOfIntegers (m : ℕ) [NeZero m] :
    IsCyclotomicExtension ({m} : Set ℕ) ℤ
      (NumberField.RingOfIntegers (Complex.cyclotomicIntermediateField m)) := by
  have : IsCyclotomicExtension ({m} : Set ℕ) ℚ (Complex.cyclotomicIntermediateField m) :=
    Complex.isCyclotomicExtension_cyclotomicIntermediateField m
  exact IsCyclotomicExtension.ringOfIntegers

/-! ### Mean square norm -/

/-- The mean square norm `\mathcal{M}(Y) = \frac{1}{\varphi(m)} \sum_{\sigma} |Y^\sigma|^2`
of an element `Y ∈ \mathbb{Q}(\zeta_m)`. -/
noncomputable def meanSqNorm (m : ℕ) [NeZero m] (Y : ℂ) : ℝ :=
  ((Nat.totient m : ℝ))⁻¹ *
    ∑ u : (ZMod m)ˣ, Complex.normSq (Complex.cyclotomicRingHom m u Y)

theorem meanSqNorm_def (m : ℕ) [NeZero m] (Y : ℂ) :
    meanSqNorm m Y =
      ((Nat.totient m : ℝ))⁻¹ *
        ∑ u : (ZMod m)ˣ, Complex.normSq (Complex.cyclotomicRingHom m u Y) := by
  rfl

/-- The mean square norm `meanSqNorm m Y` is nonnegative. -/
theorem meanSqNorm_nonneg (m : ℕ) [NeZero m] (Y : ℂ) : 0 ≤ meanSqNorm m Y := by
  rw [meanSqNorm_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)

@[simp]
theorem meanSqNorm_zero (m : ℕ) [NeZero m] : meanSqNorm m 0 = 0 := by
  simp [meanSqNorm_def]

/-- The mean square norm `meanSqNorm m Y` vanishes if and only if `Y = 0`. -/
theorem meanSqNorm_eq_zero_iff (m : ℕ) [NeZero m] (Y : ℂ) : meanSqNorm m Y = 0 ↔ Y = 0 := by
  constructor
  · intro h
    rw [meanSqNorm_def] at h
    have htot : ((Nat.totient m : ℝ))⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos m)).ne')
    have hsum : ∑ u : (ZMod m)ˣ, Complex.normSq (Complex.cyclotomicRingHom m u Y) = 0 :=
      (mul_eq_zero.mp h).resolve_left htot
    have h1 : Complex.normSq (Complex.cyclotomicRingHom m 1 Y) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp hsum 1
        (Finset.mem_univ 1)
    have hY1 : Complex.cyclotomicRingHom m 1 Y = 0 := Complex.normSq_eq_zero.mp h1
    rw [Complex.cyclotomicRingHom_apply] at hY1
    exact (Complex.cyclotomicRingEquiv m 1).injective (hY1.trans (map_zero _).symm)
  · rintro rfl
    exact meanSqNorm_zero m

/-- The mean square norm is invariant under negation. -/
theorem meanSqNorm_neg (m : ℕ) [NeZero m] (Y : ℂ) : meanSqNorm m (-Y) = meanSqNorm m Y := by
  simp [meanSqNorm_def]

/-- The mean square norm of a difference is symmetric in its two arguments. -/
theorem meanSqNorm_sub_comm (m : ℕ) [NeZero m] (X Y : ℂ) :
    meanSqNorm m (X - Y) = meanSqNorm m (Y - X) := by
  rw [← neg_sub Y X, meanSqNorm_neg]

private lemma ofReal_normSq_cyclotomicRingHom {m : ℕ} [NeZero m] (u : (ZMod m)ˣ) {Y : ℂ}
    (hY : Y ∈ Complex.cyclotomicIntermediateField m) :
    (Complex.normSq (Complex.cyclotomicRingHom m u Y) : ℂ) =
      Complex.cyclotomicRingHom m u (Y * starRingEnd ℂ Y) := by
  rw [← Complex.mul_conj, ← cyclotomicRingHom_starRingEnd u hY, ← map_mul]

/-- The mean square norm written as the average over the Galois group
`\mathrm{Gal}(\mathbb{Q}(\zeta_m)/\mathbb{Q})` of `(Y \overline{Y})^\sigma`. -/
theorem meanSqNorm_eq_gal_sum {m : ℕ} [NeZero m]
    [Fintype Gal(Complex.cyclotomicIntermediateField m/ℚ)] {Y : ℂ}
    (hY : Y ∈ Complex.cyclotomicIntermediateField m) :
    (meanSqNorm m Y : ℂ) =
      ((Nat.totient m : ℂ))⁻¹ *
        ∑ σ : Gal(Complex.cyclotomicIntermediateField m/ℚ),
          (σ ⟨Y * starRingEnd ℂ Y,
            mul_mem hY (starRingEnd_mem_cyclotomicIntermediateField hY)⟩ : ℂ) := by
  rw [meanSqNorm_def, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum]
  congr 1
  refine Fintype.sum_equiv (Complex.cyclotomicGalEquivUnitsZMod m).toEquiv.symm _ _ fun u ↦ ?_
  rw [ofReal_normSq_cyclotomicRingHom u hY, Complex.cyclotomicRingHom_apply]
  let x : Complex.cyclotomicIntermediateField m :=
    ⟨Y * starRingEnd ℂ Y, mul_mem hY (starRingEnd_mem_cyclotomicIntermediateField hY)⟩
  change Complex.cyclotomicRingEquiv m u x =
    (((Complex.cyclotomicGalEquivUnitsZMod m).symm u) x : ℂ)
  rw [Complex.cyclotomicRingEquiv_coe, Complex.cyclotomicSubfieldAut_def]

/-- Every `n`-Weil number in `\mathbb{Z}[\zeta_m]` has mean square norm equal to `n`. -/
theorem meanSqNorm_of_isWeilNumber {m n : ℕ} [NeZero m] {Y : ℂ} (hY : IsWeilNumber m n Y) :
    meanSqNorm m Y = (n : ℝ) := by
  obtain ⟨hYint, hYmul⟩ := isWeilNumber_iff_mul_conj.mp hY
  have hYfield : Y ∈ Complex.cyclotomicIntermediateField m :=
    cyclotomicInt_le_cyclotomicIntermediateField Y hYint
  have hterm : ∀ u : (ZMod m)ˣ, Complex.normSq (Complex.cyclotomicRingHom m u Y) = (n : ℝ) := by
    intro u
    apply Complex.ofReal_injective
    rw [ofReal_normSq_cyclotomicRingHom u hYfield, hYmul, map_natCast, Complex.ofReal_natCast]
  rw [meanSqNorm_def]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
  have htot : (Nat.totient m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos m)).ne'
  rw [← mul_assoc, inv_mul_cancel₀ htot, one_mul]

/-- Multiplying by any root of unity preserves `meanSqNorm`. -/
theorem meanSqNorm_mul_of_pow_eq_one {m k : ℕ} [NeZero m] (hk : k ≠ 0) (Y : ℂ) {η : ℂ}
    (hη : η ^ k = 1) : meanSqNorm m (Y * η) = meanSqNorm m Y := by
  rw [meanSqNorm_def, meanSqNorm_def]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_mul, map_mul]
  have hpow : (Complex.cyclotomicRingHom m u η) ^ k = 1 := by
    rw [← map_pow, hη, map_one]
  rw [normSq_eq_one_of_pow_eq_one hk hpow, mul_one]

/-- Multiplying by a natural power of `zeta m` preserves `meanSqNorm`. -/
theorem meanSqNorm_mul_pow_zeta {m : ℕ} [NeZero m] (Y : ℂ) (k : ℕ) :
    meanSqNorm m (Y * zeta m ^ k) = meanSqNorm m Y :=
  meanSqNorm_mul_of_pow_eq_one (NeZero.ne m) Y (by rw [← pow_mul, mul_comm, pow_mul,
    zeta_pow_eq_one, one_pow])

/-- Multiplying by an integer power of `zeta m` preserves `meanSqNorm`. -/
theorem meanSqNorm_mul_zpow_zeta {m : ℕ} [NeZero m] (Y : ℂ) (k : ℤ) :
    meanSqNorm m (Y * zeta m ^ k) = meanSqNorm m Y := by
  refine meanSqNorm_mul_of_pow_eq_one (NeZero.ne m) Y ?_
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, zeta_pow_eq_one, one_zpow]

/-- The mean square norm is independent of the ambient cyclotomic level `m`. -/
theorem meanSqNorm_eq_of_dvd {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hdvd : m₁ ∣ m₂) {Y : ℂ}
    (hY : Y ∈ Complex.cyclotomicIntermediateField m₁) :
    meanSqNorm m₂ Y = meanSqNorm m₁ Y := by
  classical
  let f : (ZMod m₂)ˣ →* (ZMod m₁)ˣ := ZMod.unitsMap hdvd
  have hsurj : Function.Surjective f := ZMod.unitsMap_surjective hdvd
  have hfiber_card : ∀ v : (ZMod m₁)ˣ,
      (Finset.univ.filter (fun u : (ZMod m₂)ˣ ↦ f u = v)).card = Fintype.card f.ker := by
    intro v
    obtain ⟨u₀, rfl⟩ := hsurj v
    refine Finset.card_bij (fun u hu ↦ (⟨u * u₀⁻¹, ?_⟩ : f.ker))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ mul_right_cancel (congrArg Subtype.val h)) ?_
    · rw [MonoidHom.mem_ker, map_mul, map_inv, (Finset.mem_filter.mp hu).2, mul_inv_cancel]
    · intro ⟨k, hk⟩ _
      refine ⟨k * u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Subtype.ext (mul_inv_cancel_right k u₀)⟩
      rw [map_mul, MonoidHom.mem_ker.mp hk, one_mul]
  have hcard_tot : Nat.totient m₂ = Fintype.card f.ker * Nat.totient m₁ := by
    rw [← ZMod.card_units_eq_totient m₂, ← ZMod.card_units_eq_totient m₁]
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := f) (s := (Finset.univ : Finset (ZMod m₂)ˣ))
      (t := (Finset.univ : Finset (ZMod m₁)ˣ)) (fun _ _ ↦ Finset.mem_univ _)
    simp only [Finset.card_univ] at hsum
    rw [hsum]
    simp_rw [hfiber_card, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  let g : (ZMod m₁)ˣ → ℝ := fun v ↦ Complex.normSq (Complex.cyclotomicRingHom m₁ v Y)
  have hsum_eq :
      ∑ u : (ZMod m₂)ˣ, Complex.normSq (Complex.cyclotomicRingHom m₂ u Y) =
        (Fintype.card f.ker : ℝ) * ∑ v : (ZMod m₁)ˣ, g v := by
    have h1 :
        ∑ u : (ZMod m₂)ˣ, Complex.normSq (Complex.cyclotomicRingHom m₂ u Y) =
          ∑ u : (ZMod m₂)ˣ, g (f u) :=
      Finset.sum_congr rfl fun u _ ↦ by dsimp only [g]; rw [cyclotomicRingHom_eq_of_dvd hdvd u hY]
    rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    calc
      ∑ u ∈ Finset.univ.filter (fun u : (ZMod m₂)ˣ ↦ f u = v), g (f u)
        = ∑ _u ∈ Finset.univ.filter (fun u : (ZMod m₂)ˣ ↦ f u = v), g v :=
          Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]
      _ = (Fintype.card f.ker : ℝ) * g v := by
          rw [Finset.sum_const, hfiber_card v, nsmul_eq_mul]
  have hker_ne : (Fintype.card f.ker : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
  rw [meanSqNorm_def, meanSqNorm_def, hsum_eq, hcard_tot, Nat.cast_mul, mul_inv]
  dsimp only [g]
  field_simp [hker_ne]

/-! ### AM-GM lower bound -/

/-- Every nonzero cyclotomic integer `Y ∈ \mathbb{Z}[\zeta_m]` satisfies `\mathcal{M}(Y) ≥ 1`. -/
theorem one_le_meanSqNorm {m : ℕ} [NeZero m] {Y : ℂ} (hY : Y ∈ cyclotomicInt m) (hY0 : Y ≠ 0) :
    1 ≤ meanSqNorm m Y := by
  classical
  have : IsCyclotomicExtension ({m} : Set ℕ) ℚ (Complex.cyclotomicIntermediateField m) :=
    Complex.isCyclotomicExtension_cyclotomicIntermediateField m
  have : NumberField (Complex.cyclotomicIntermediateField m) :=
    IsCyclotomicExtension.numberField {m} ℚ (Complex.cyclotomicIntermediateField m)
  have : IsGalois ℚ (Complex.cyclotomicIntermediateField m) :=
    IsCyclotomicExtension.isGalois {m} ℚ (Complex.cyclotomicIntermediateField m)
  let P : ℝ := ∏ u : (ZMod m)ˣ, Complex.normSq (Complex.cyclotomicRingHom m u Y)
  have hP_pos : 0 < P := by
    refine Finset.prod_pos fun u _ ↦ Complex.normSq_pos.mpr ?_
    intro hzero
    rw [Complex.cyclotomicRingHom_apply] at hzero
    exact hY0 ((Complex.cyclotomicRingEquiv m u).injective (hzero.trans (map_zero _).symm))
  have hYfield : Y ∈ Complex.cyclotomicIntermediateField m :=
    cyclotomicInt_le_cyclotomicIntermediateField Y hY
  have hYmul_int : Y * starRingEnd ℂ Y ∈ cyclotomicInt m :=
    mul_mem hY (starRingEnd_mem_cyclotomicInt (NeZero.ne m) hY)
  let xO : NumberField.RingOfIntegers (Complex.cyclotomicIntermediateField m) :=
    cyclotomicIntEquivRingOfIntegers m ⟨Y * starRingEnd ℂ Y, hYmul_int⟩
  have hxO_coe : ((xO : Complex.cyclotomicIntermediateField m) : ℂ) = Y * starRingEnd ℂ Y :=
    coe_cyclotomicIntEquivRingOfIntegers m ⟨Y * starRingEnd ℂ Y, hYmul_int⟩
  have hP_eq_int : P = ((Algebra.norm ℤ xO : ℤ) : ℝ) := by
    apply Complex.ofReal_injective
    have hP_C :
        (P : ℂ) =
          ∏ σ : Gal(Complex.cyclotomicIntermediateField m/ℚ),
            (σ (xO : Complex.cyclotomicIntermediateField m) : ℂ) := by
      simp only [P, Complex.ofReal_prod]
      refine Fintype.prod_equiv (Complex.cyclotomicGalEquivUnitsZMod m).toEquiv.symm _ _
        fun u ↦ ?_
      rw [ofReal_normSq_cyclotomicRingHom u hYfield, ← hxO_coe, Complex.cyclotomicRingHom_apply,
        Complex.cyclotomicRingEquiv_coe, Complex.cyclotomicSubfieldAut_def]
      rfl
    have hprod_coe :
        (∏ σ : Gal(Complex.cyclotomicIntermediateField m/ℚ),
            (σ (xO : Complex.cyclotomicIntermediateField m) : ℂ)) =
          ((∏ σ : Gal(Complex.cyclotomicIntermediateField m/ℚ),
              σ (xO : Complex.cyclotomicIntermediateField m) :
              Complex.cyclotomicIntermediateField m) : ℂ) :=
      (map_prod (Complex.cyclotomicIntermediateField m).val _ _).symm
    rw [hP_C, hprod_coe, ← Algebra.norm_eq_prod_automorphisms, ← Algebra.coe_norm_int xO]
    simp
  have hP_ge_one : 1 ≤ P := by
    rw [hP_eq_int] at hP_pos ⊢
    have hpos_int : (0 : ℤ) < Algebra.norm ℤ xO := by exact_mod_cast hP_pos
    have hge_int : (1 : ℤ) ≤ Algebra.norm ℤ xO := by omega
    exact_mod_cast hge_int
  have htot_ne : (Nat.totient m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos m)).ne'
  have hAMGM := Real.geom_mean_le_arith_mean_weighted
    (Finset.univ : Finset (ZMod m)ˣ)
    (fun _ ↦ ((Nat.totient m : ℝ))⁻¹)
    (fun u ↦ Complex.normSq (Complex.cyclotomicRingHom m u Y))
    (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
    (by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul,
        mul_inv_cancel₀ htot_ne])
    (fun _ _ ↦ Complex.normSq_nonneg _)
  have hLHS :
      (∏ u : (ZMod m)ˣ,
          Complex.normSq (Complex.cyclotomicRingHom m u Y) ^ ((Nat.totient m : ℝ))⁻¹) =
        P ^ ((Nat.totient m : ℝ))⁻¹ :=
    Real.finsetProd_rpow Finset.univ
      (fun u : (ZMod m)ˣ ↦ Complex.normSq (Complex.cyclotomicRingHom m u Y))
      (fun _ _ ↦ Complex.normSq_nonneg _) _
  have hRHS :
      (∑ u : (ZMod m)ˣ,
          ((Nat.totient m : ℝ))⁻¹ * Complex.normSq (Complex.cyclotomicRingHom m u Y)) =
        meanSqNorm m Y := by
    rw [← Finset.mul_sum, meanSqNorm_def]
  rw [hLHS, hRHS] at hAMGM
  exact (Real.one_le_rpow hP_ge_one (inv_nonneg.mpr (Nat.cast_nonneg _))).trans hAMGM

/-! ### Cassels's identity -/

private lemma zeta_pow_zmod_add {p : ℕ} [NeZero p] (a b : ZMod p) :
    zeta p ^ (a + b).val = zeta p ^ a.val * zeta p ^ b.val := by
  rw [← pow_add]
  refine pow_eq_pow_of_modEq ?_ (zeta_pow_eq_one p)
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val]

private lemma zeta_pow_zmod_mul {p : ℕ} [NeZero p] (a b : ZMod p) :
    zeta p ^ (a * b).val = zeta p ^ (a.val * b.val) := by
  refine pow_eq_pow_of_modEq ?_ (zeta_pow_eq_one p)
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val]

private lemma starRingEnd_zeta_pow_zmod {p : ℕ} [NeZero p] (a : ZMod p) :
    starRingEnd ℂ (zeta p ^ a.val) = zeta p ^ (-a).val := by
  have h1 : zeta p ^ a.val * starRingEnd ℂ (zeta p ^ a.val) = 1 := by
    rw [map_pow, ← mul_pow, starRingEnd_zeta, mul_inv_cancel₀ (zeta_ne_zero p), one_pow]
  have h2 : zeta p ^ a.val * zeta p ^ (-a).val = 1 := by
    rw [← zeta_pow_zmod_add, add_neg_cancel, ZMod.val_zero, pow_zero]
  exact mul_left_cancel₀ (pow_ne_zero a.val (zeta_ne_zero p)) (h1.trans h2.symm)

private lemma sum_units_zmod_zeta_pow_eq {p : ℕ} [Fact p.Prime] (d : ZMod p) :
    ∑ u : (ZMod p)ˣ, zeta p ^ ((u : ZMod p) * d).val = if d = 0 then (p : ℂ) - 1 else -1 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  split_ifs with hd
  · subst hd
    simp only [mul_zero, ZMod.val_zero, pow_zero, Finset.sum_const, Finset.card_univ,
      ZMod.card_units_eq_totient, Nat.totient_prime hp, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  · let ud : (ZMod p)ˣ := Units.mk0 d hd
    have hperm :
        ∑ u : (ZMod p)ˣ, zeta p ^ ((u : ZMod p) * d).val =
          ∑ u : (ZMod p)ˣ, zeta p ^ (u : ZMod p).val := by
      refine Fintype.sum_equiv (Equiv.mulRight ud) _ _ fun u ↦ ?_
      simp [ud]
    rw [hperm]
    have hsum_all : ∑ a : ZMod p, zeta p ^ a.val = 0 := by
      have hfin : ∑ i : Fin p, zeta p ^ (i : ℕ) = ∑ a : ZMod p, zeta p ^ a.val := by
        refine Fintype.sum_equiv (ZMod.finEquiv p).toEquiv _ _ fun i ↦ ?_
        cases p with
        | zero => exact (hp.ne_zero rfl).elim
        | succ k => rfl
      rw [← hfin, Fin.sum_univ_eq_sum_range]
      exact (isPrimitiveRoot_zeta hp.ne_zero).geom_sum_eq_zero hp.one_lt
    have hunits_eq :
        ∑ u : (ZMod p)ˣ, zeta p ^ (u : ZMod p).val =
          ∑ a ∈ Finset.univ.erase (0 : ZMod p), zeta p ^ a.val := by
      refine Finset.sum_bij (fun u _ ↦ (u : ZMod p)) ?_ ?_ ?_ ?_
      · intro u _
        exact Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩
      · intro u₁ _ u₂ _ h
        exact Units.ext h
      · intro a ha
        have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
        exact ⟨Units.mk0 a ha0, Finset.mem_univ _, rfl⟩
      · intro u _
        rfl
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
      (fun a : ZMod p ↦ zeta p ^ a.val) (Finset.mem_univ (0 : ZMod p))
    rw [ZMod.val_zero, pow_zero, hsum_all, ← hunits_eq] at hsplit
    linear_combination hsplit

private lemma sum_all_eq_two_mul_sum_lt {p : ℕ} (f : Fin p → Fin p → ℂ)
    (hdiag : ∀ i, f i i = 0) (hsym : ∀ i j, f i j = f j i) :
    ∑ i : Fin p, ∑ j : Fin p, f i j =
      2 * ∑ i : Fin p, ∑ j ∈ Finset.univ.filter (i < ·), f i j := by
  have hinner : ∀ i : Fin p,
      ∑ j : Fin p, f i j =
        (∑ j ∈ Finset.univ.filter (i < ·), f i j) +
          (∑ j ∈ Finset.univ.filter (· < i), f i j) := by
    intro i
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin p))
      (fun j : Fin p ↦ i < j) (fun j ↦ f i j)
    rw [← hpart]
    congr 1
    have hnot :
        ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ ¬ i < j), f i j =
          ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j < i), f i j := by
      have hsub : Finset.univ.filter (fun j : Fin p ↦ ¬ i < j) =
          insert i (Finset.univ.filter (fun j : Fin p ↦ j < i)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_lt,
          le_iff_eq_or_lt, eq_comm]
      rw [hsub, Finset.sum_insert (by simp), hdiag i, zero_add]
    exact hnot
  simp_rw [hinner, Finset.sum_add_distrib]
  have hswap :
      (∑ i : Fin p, ∑ j ∈ Finset.univ.filter (· < i), f i j) =
        ∑ i : Fin p, ∑ j ∈ Finset.univ.filter (i < ·), f i j := by
    calc
      (∑ i : Fin p, ∑ j ∈ Finset.univ.filter (· < i), f i j)
        = ∑ i : Fin p, ∑ j : Fin p, if j < i then f i j else 0 := by
            simp_rw [Finset.sum_filter]
      _ = ∑ j : Fin p, ∑ i : Fin p, if j < i then f i j else 0 := Finset.sum_comm
      _ = ∑ j : Fin p, ∑ i : Fin p, if j < i then f j i else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs
            · exact hsym i j
            · rfl
      _ = ∑ i : Fin p, ∑ j ∈ Finset.univ.filter (i < ·), f i j := by
            simp_rw [← Finset.sum_filter]
  rw [hswap, two_mul]

/-- Prime-level Cassels identity for any tuple `z : Fin p → ℂ`. -/
theorem sum_units_zmod_normSq_sum_mul_zeta {p : ℕ} [Fact p.Prime] (z : Fin p → ℂ) :
    ∑ u : (ZMod p)ˣ, Complex.normSq (∑ i : Fin p, z i * zeta p ^ ((u : ZMod p).val * (i : ℕ))) =
      ∑ i : Fin p, ∑ j ∈ Finset.univ.filter (i < ·), Complex.normSq (z i - z j) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  let c : Fin p → Fin p → ℂ := fun i j ↦ z i * starRingEnd ℂ (z j)
  let d : Fin p → Fin p → ZMod p := fun i j ↦ (i : ZMod p) - (j : ZMod p)
  have hLHS :
      ∑ u : (ZMod p)ˣ,
          (Complex.normSq (∑ i : Fin p, z i * zeta p ^ ((u : ZMod p).val * (i : ℕ))) : ℂ) =
        ((p : ℂ) * ∑ i : Fin p, c i i) - ∑ i : Fin p, ∑ j : Fin p, c i j := by
    have hexpand : ∀ u : (ZMod p)ˣ,
        (Complex.normSq (∑ i : Fin p, z i * zeta p ^ ((u : ZMod p).val * (i : ℕ))) : ℂ) =
          ∑ i : Fin p, ∑ j : Fin p, c i j * zeta p ^ ((u : ZMod p) * d i j).val := by
      intro u
      rw [← Complex.mul_conj, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul]
      have hi : zeta p ^ ((u : ZMod p).val * (i : ℕ)) =
          zeta p ^ ((u : ZMod p) * (i : ZMod p)).val := by
        rw [zeta_pow_zmod_mul, ZMod.val_natCast_of_lt i.isLt]
      have hj : starRingEnd ℂ (zeta p ^ ((u : ZMod p).val * (j : ℕ))) =
          zeta p ^ (-((u : ZMod p) * (j : ZMod p))).val := by
        rw [← starRingEnd_zeta_pow_zmod, zeta_pow_zmod_mul, ZMod.val_natCast_of_lt j.isLt]
      rw [hi, hj]
      calc
        z i * zeta p ^ ((u : ZMod p) * (i : ZMod p)).val *
            (starRingEnd ℂ (z j) * zeta p ^ (-((u : ZMod p) * (j : ZMod p))).val)
          = c i j * (zeta p ^ ((u : ZMod p) * (i : ZMod p)).val *
              zeta p ^ (-((u : ZMod p) * (j : ZMod p))).val) := by dsimp only [c]; ring
        _ = c i j * zeta p ^ ((u : ZMod p) * (i : ZMod p) + -((u : ZMod p) * (j : ZMod p))).val :=
            by rw [← zeta_pow_zmod_add]
        _ = c i j * zeta p ^ ((u : ZMod p) * d i j).val := by
            rw [show (u : ZMod p) * (i : ZMod p) + -((u : ZMod p) * (j : ZMod p)) =
              (u : ZMod p) * d i j by dsimp only [d]; ring]
    calc
      ∑ u : (ZMod p)ˣ,
          (Complex.normSq (∑ i : Fin p, z i * zeta p ^ ((u : ZMod p).val * (i : ℕ))) : ℂ)
        = ∑ i : Fin p, ∑ u : (ZMod p)ˣ, ∑ j : Fin p,
            c i j * zeta p ^ ((u : ZMod p) * d i j).val := by
            simp_rw [hexpand]; exact Finset.sum_comm
      _ = ∑ i : Fin p, ∑ j : Fin p, c i j * ∑ u : (ZMod p)ˣ,
            zeta p ^ ((u : ZMod p) * d i j).val := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ i : Fin p, ∑ j : Fin p, ((if i = j then (p : ℂ) * c i j else 0) - c i j) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [sum_units_zmod_zeta_pow_eq]
            have hdiff : d i j = 0 ↔ i = j := by
              dsimp only [d]; rw [sub_eq_zero]
              refine ⟨fun h ↦ Fin.ext ?_, fun h ↦ by subst h; rfl⟩
              simpa [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] using
                congrArg ZMod.val h
            by_cases hij : i = j
            · rw [hdiff.mpr hij]; simp [hij]; ring
            · simp [hij, show d i j ≠ 0 from fun h ↦ hij (hdiff.mp h)]
      _ = ((p : ℂ) * ∑ i : Fin p, c i i) - ∑ i : Fin p, ∑ j : Fin p, c i j := by
            simp_rw [Finset.sum_sub_distrib]
            congr 1
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by simp
  have hRHS_double :
      ∑ i : Fin p, ∑ j : Fin p, (Complex.normSq (z i - z j) : ℂ) =
        2 * (((p : ℂ) * ∑ i : Fin p, c i i) - ∑ i : Fin p, ∑ j : Fin p, c i j) := by
    have hterm : ∀ i j : Fin p,
        (Complex.normSq (z i - z j) : ℂ) = (c i i + c j j) - (c i j + c j i) := fun i j ↦ by
      dsimp only [c]; rw [← Complex.mul_conj, map_sub]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin p, ∑ _j : Fin p, c i i) = (p : ℂ) * ∑ i : Fin p, c i i := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
    have h2 : (∑ _i : Fin p, ∑ j : Fin p, c j j) = (p : ℂ) * ∑ i : Fin p, c i i := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : (∑ i : Fin p, ∑ j : Fin p, c j i) = ∑ i : Fin p, ∑ j : Fin p, c i j :=
      Finset.sum_comm
    rw [h1, h2, h3]; ring
  have hRHS_sym :
      ∑ i : Fin p, ∑ j : Fin p, (Complex.normSq (z i - z j) : ℂ) =
        2 * ∑ i : Fin p, ∑ j ∈ Finset.univ.filter (i < ·),
          (Complex.normSq (z i - z j) : ℂ) :=
    sum_all_eq_two_mul_sum_lt (fun i j ↦ (Complex.normSq (z i - z j) : ℂ)) (fun _ ↦ by simp)
      fun i j ↦ by rw [← neg_sub (z j) (z i), Complex.normSq_neg]
  rw [hLHS, Complex.ofReal_sum]
  simp_rw [Complex.ofReal_sum]
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [← hRHS_double, hRHS_sym]

/-- Cassels's identity for elements `X i ∈ \mathbb{Q}(\zeta_{m'})` with `p.Coprime m'`. -/
theorem cassels_meanSqNorm_eq_sum_of_mem_field {p m' : ℕ} [Fact p.Prime] [NeZero m']
    (hcop : p.Coprime m') (X : Fin p → ℂ)
    (hX : ∀ i : Fin p, X i ∈ Complex.cyclotomicIntermediateField m') :
    ((p : ℝ) - 1) * meanSqNorm (p * m') (∑ i : Fin p, X i * zeta p ^ (i : ℕ)) =
      ∑ i : Fin p, ∑ j ∈ Finset.univ.filter (i < ·), meanSqNorm m' (X i - X j) := by
  have hp : p.Prime := Fact.out
  let e : (ZMod (p * m'))ˣ ≃* (ZMod p)ˣ × (ZMod m')ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits
  have he1 : ∀ u : (ZMod (p * m'))ˣ, (e u).1 = ZMod.unitsMap (dvd_mul_right p m') u := fun u ↦ by
    ext
    change (ZMod.chineseRemainder hcop (u : ZMod (p * m'))).1 = _
    rw [ZMod.unitsMap_val]
    exact Prod.fst_zmod_cast _
  have he2 : ∀ u : (ZMod (p * m'))ˣ, (e u).2 = ZMod.unitsMap (dvd_mul_left m' p) u := fun u ↦ by
    ext
    change (ZMod.chineseRemainder hcop (u : ZMod (p * m'))).2 = _
    rw [ZMod.unitsMap_val]
    exact Prod.snd_zmod_cast _
  let F : (ZMod p)ˣ × (ZMod m')ˣ → ℝ := fun uv ↦
    Complex.normSq
      (∑ i : Fin p,
        Complex.cyclotomicRingHom m' uv.2 (X i) * zeta p ^ ((uv.1 : ZMod p).val * (i : ℕ)))
  have hsum_units :
      ∑ u : (ZMod (p * m'))ˣ,
          Complex.normSq
            (Complex.cyclotomicRingHom (p * m') u (∑ i : Fin p, X i * zeta p ^ (i : ℕ))) =
        ∑ i : Fin p, ∑ j ∈ Finset.univ.filter (i < ·),
          ∑ u₂ : (ZMod m')ˣ,
            Complex.normSq (Complex.cyclotomicRingHom m' u₂ (X i - X j)) := by
    calc
      ∑ u : (ZMod (p * m'))ˣ,
          Complex.normSq
            (Complex.cyclotomicRingHom (p * m') u (∑ i : Fin p, X i * zeta p ^ (i : ℕ)))
        = ∑ u : (ZMod (p * m'))ˣ, F (e u) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            dsimp only [F]
            congr 1
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_mul, map_pow, he2 u, cyclotomicRingHom_eq_of_dvd (dvd_mul_left m' p) u (hX i),
              cyclotomicRingHom_eq_of_dvd (dvd_mul_right p m') u
                zeta_mem_cyclotomicIntermediateField,
              ← he1 u, Complex.cyclotomicRingHom_apply_of_pow_eq_one (e u).1 (zeta_pow_eq_one p),
              ← pow_mul]
      _ = ∑ u₂ : (ZMod m')ˣ, ∑ u₁ : (ZMod p)ˣ, F (u₁, u₂) :=
            (Fintype.sum_equiv e.toEquiv _ F fun _ ↦ rfl).trans (Fintype.sum_prod_type_right F)
      _ = ∑ u₂ : (ZMod m')ˣ, ∑ i : Fin p, ∑ j ∈ Finset.univ.filter (i < ·),
            Complex.normSq (Complex.cyclotomicRingHom m' u₂ (X i - X j)) := by
            refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
            dsimp only [F]
            rw [sum_units_zmod_normSq_sum_mul_zeta
              (fun i ↦ Complex.cyclotomicRingHom m' u₂ (X i))]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← map_sub (Complex.cyclotomicRingHom m' u₂)]
      _ = ∑ i : Fin p, ∑ j ∈ Finset.univ.filter (i < ·), ∑ u₂ : (ZMod m')ˣ,
            Complex.normSq (Complex.cyclotomicRingHom m' u₂ (X i - X j)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have htot : (Nat.totient (p * m') : ℝ) = ((p : ℝ) - 1) * (Nat.totient m' : ℝ) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_sub hp.one_lt.le,
      Nat.cast_one]
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  rw [meanSqNorm_def, hsum_units, htot, mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hp1,
    one_mul]
  simp_rw [meanSqNorm_def, ← Finset.mul_sum]

/-- Cassels's identity: for a prime `p` coprime to `m'` and `X i ∈ \mathbb{Z}[\zeta_{m'}]`,
`(p - 1) \mathcal{M}(\sum_i X_i \zeta_p^i) = \sum_{i < j} \mathcal{M}(X_i - X_j)`. -/
theorem cassels_meanSqNorm_eq_sum {p m' : ℕ} [Fact p.Prime] [NeZero m']
    (hcop : p.Coprime m') (X : Fin p → ℂ) (hX : ∀ i : Fin p, X i ∈ cyclotomicInt m') :
    ((p : ℝ) - 1) * meanSqNorm (p * m') (∑ i : Fin p, X i * zeta p ^ (i : ℕ)) =
      ∑ i : Fin p, ∑ j ∈ Finset.univ.filter (i < ·), meanSqNorm m' (X i - X j) :=
  cassels_meanSqNorm_eq_sum_of_mem_field hcop X fun i ↦
    cyclotomicInt_le_cyclotomicIntermediateField (X i) (hX i)

end Papers.arxiv_1902_05195

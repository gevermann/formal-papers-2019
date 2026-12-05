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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_1902_09048.Reduction

import Mathlib.Data.Nat.PrimeFin
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# $D(r)$ Triples over Finite Fields, $\mathbb{Z}_p$, and $\mathcal{O}_K$

This module formalizes quadratic polynomial character sums over finite fields of odd
characteristic, exact cardinalities and counting densities of $D(r)$ triples and primitive $D(r)$
triples over finite fields $\mathbb{F}_q$ and prime fields $\mathbb{Z}/p\mathbb{Z}$, uniform
local-ring and $p$-adic error bounds, and the $O(1/p)$ asymptotic independence theorems for
$\mathrm{dioph}_3^r(\mathbb{Z}_p)$ and $\mathrm{dioph}_3^r(\mathcal{O}_{K_i})$ when $r \ne 0$,
together with counterexamples at $p = 3$ and $r = 0$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1902_09048.sum_quadraticChar_quadratic`,
  `Papers.arxiv_1902_09048.finsum_finQuadChar_quadratic_of_disc_eq_zero`,
  `Papers.arxiv_1902_09048.finsum_finQuadChar_quadratic_of_disc_ne_zero`,
  `Papers.arxiv_1902_09048.finsum_finQuadChar_quadratic`,
  `Papers.arxiv_1902_09048.sum_legendreSym_quadratic`: evaluation of the quadratic character sum
  $\sum_{c \in F} \chi(a_2 c^2 + a_1 c + a_0)$ in terms of the discriminant
  $\Delta = a_1^2 - 4 a_0 a_2$ over finite fields of odd characteristic and over
  $\mathbb{Z}/p\mathbb{Z}$.
* `Papers.arxiv_1902_09048.natCard_drTriple_mul_eq_zero_of_finQuadChar_eq_one`,
  `Papers.arxiv_1902_09048.natCard_drTriple_zmod_mul_eq_zero_of_legendreSym_eq_one`,
  `Papers.arxiv_1902_09048.natCard_drTriple_mul_eq_zero_of_finQuadChar_eq_neg_one`,
  `Papers.arxiv_1902_09048.natCard_drTriple_zmod_mul_eq_zero_of_legendreSym_eq_neg_one`:
  cardinalities of coordinate-vanishing $D(r)$ triples ($a_0 a_1 a_2 = 0$).
* `Papers.arxiv_1902_09048.four_mul_natCard_drTriple_pairZero_eq`,
  `Papers.arxiv_1902_09048.real_natCard_drTriple_pairZero_eq`,
  `Papers.arxiv_1902_09048.four_mul_natCard_drTriple_zmod_pairZero_eq`,
  `Papers.arxiv_1902_09048.real_natCard_drTriple_zmod_pairZero_eq`: exact cardinalities of
  nonzero-coordinate $D(r)$ triples where $(a_0 a_1 + r)(a_1 a_2 + r)(a_0 a_2 + r) = 0$.
* `Papers.arxiv_1902_09048.eight_mul_natCard_primDiophTupleSet_three_eq`,
  `Papers.arxiv_1902_09048.primDiophFin_three_eq`,
  `Papers.arxiv_1902_09048.primDiophFin_zmod_three_eq`: exact counts and densities of primitive
  $D(r)$ triples $\widetilde{\mathrm{dioph}}_3^r$ over $\mathbb{F}_q$ and $\mathbb{Z}/p\mathbb{Z}$.
* `Papers.arxiv_1902_09048.eight_mul_natCard_diophTupleSet_three_eq`,
  `Papers.arxiv_1902_09048.diophFin_three_eq`,
  `Papers.arxiv_1902_09048.diophFin_zmod_three_eq`: exact counts and densities
  $\mathrm{dioph}_3^r(\mathbb{F}_q)$ and $\mathrm{dioph}_3^r(\mathbb{Z}/p\mathbb{Z})$.
* `Papers.arxiv_1902_09048.abs_diophLocalRing_three_sub_one_div_eight_le`,
  `Papers.arxiv_1902_09048.abs_diophPadic_three_sub_one_div_eight_le`,
  `Papers.arxiv_1902_09048.exists_abs_diophPadic_three_sub_one_div_eight_le`,
  `Papers.arxiv_1902_09048.isBigO_diophPadic_three_sub_one_div_eight`,
  `Papers.arxiv_1902_09048.isBigO_diophLocalRing_three_sub_one_div_eight`: uniform $9/q$ and
  $9/p$ bounds and $O(1/p)$ asymptotics for $r \ne 0$.
* `Papers.arxiv_1902_09048.real_natCard_drTriple_zmod_three_one_pairZero_ne_printed`,
  `Papers.arxiv_1902_09048.diophFin_zmod_three_one_ne_printed`,
  `Papers.arxiv_1902_09048.primDiophFin_zmod_three_two_ne_printed`,
  `Papers.arxiv_1902_09048.real_natCard_drTriple_zmod_three_two_pairZero_ne_printed`,
  `Papers.arxiv_1902_09048.diophFin_zmod_three_two_ne_printed`,
  `Papers.arxiv_1902_09048.not_isBigO_diophPadic_three_zero_sub_one_div_eight`,
  `Papers.arxiv_1902_09048.not_isBigO_diophLocalRing_three_zero_sub_one_div_eight`,
  `Papers.arxiv_1902_09048.not_isBigO_diophLocalRing_nthPrime_three_zero`:
  counterexamples witnessing the lower-order finite-field coefficient slips and the $r \ne 0$
  requirement in the $O(1/p)$ asymptotic formulas.

## Source correspondence

* §5, Lemma 5.4 (`main.tex` lines 511–518): `sum_quadraticChar_quadratic`,
  `finsum_finQuadChar_quadratic`, `sum_legendreSym_quadratic`.
* §5, Lemmas 5.5–5.8 and Theorem 5.3 (`main.tex` lines 505–653):
  `natCard_drTriple_mul_eq_zero_of_finQuadChar_eq_one`,
  `natCard_drTriple_mul_eq_zero_of_finQuadChar_eq_neg_one`,
  `four_mul_natCard_drTriple_pairZero_eq`, `primDiophFin_three_eq`, `diophFin_three_eq`, and their
  `ZMod p` specializations.
* §5, Theorem 5.2 (`main.tex` lines 497–500, 655–665):
  `exists_abs_diophPadic_three_sub_one_div_eight_le`,
  `isBigO_diophPadic_three_sub_one_div_eight`.
* §7, first asymptotic theorem (`main.tex` lines 767–773):
  `abs_diophLocalRing_three_sub_one_div_eight_le`,
  `isBigO_diophLocalRing_three_sub_one_div_eight`.

## Formalization notes

* In `arXiv:1902.09048v1` §5 (`main.tex` lines 505–508, 545–653), three lower-order sign and
  root-multiplicity slips in the finite-field subcounts of Lemmas 5.7 and 5.8 alter the $p^1$ and
  $p^0$ coefficients of Lemma 5.7, the $p^{-3}$ coefficient of Lemma 5.8, and consequently the
  $p^{-2}$ and $p^{-3}$ coefficients of Theorem 5.3 (leaving the $1/8$ main term and the
  $(6 + 3(r/p))/(8p)$ subleading term unchanged); explicit counterexamples on
  $\mathbb{Z}/3\mathbb{Z}$ at $r = 1$ and $r = 2$ and the repaired exact formulas are formalized
  below.
* In `arXiv:1902.09048v1` §5 Theorem 5.2 (`main.tex` lines 497–500) and §7 (`main.tex` lines
  769–772), the $O(1/p)$ asymptotic formulas require $r \ne 0$: for $r = 0$,
  $\mathrm{dioph}_3^0(\mathbb{Z}_p) \ge 2((p - 1)/(2p))^3 \to 1/4 \ne 1/8$, witnessed below by
  `not_isBigO_diophPadic_three_zero_sub_one_div_eight` and
  `not_isBigO_diophLocalRing_three_zero_sub_one_div_eight`.
-/

public section

open MeasureTheory ValuativeRel IsNonarchimedeanLocalField

namespace Papers.arxiv_1902_09048

/-! ### Quadratic Polynomial Character Sums -/

private theorem legendreSym_eq_quadraticChar (p : ℕ) [Fact p.Prime] (a : ℤ) :
    legendreSym p a = quadraticChar (ZMod p) (a : ZMod p) := rfl

private theorem zmod_intCast_ne_zero_of_not_dvd {p : ℕ} {r : ℤ} (hr : ¬ (p : ℤ) ∣ r) :
    (r : ZMod p) ≠ 0 := by
  rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem sum_quadraticChar_sub {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (d : F) : ∑ u : F, quadraticChar F (u - d) = 0 := by
  rw [Fintype.sum_equiv (Equiv.subRight d) (fun u ↦ quadraticChar F (u - d))
    (fun v ↦ quadraticChar F v) (fun _ ↦ rfl)]
  exact quadraticChar_sum_zero hchar

private theorem sum_quadraticChar_sq_sub {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (d : F) :
    ∑ t : F, quadraticChar F (t ^ 2 - d) =
      if d = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  have hcomp := TauCeti.sum_comp_mul_sq hchar (one_ne_zero (α := F))
    (fun u : F ↦ quadraticChar F (u - d))
  simp only [one_mul, smul_eq_mul, add_mul] at hcomp
  rw [hcomp, Finset.sum_add_distrib, sum_quadraticChar_sub hchar d, zero_add]
  have h2 : ∑ u : F, quadraticChar F u * quadraticChar F (u - d) =
      quadraticChar F (-1) * ∑ u : F, quadraticChar F (u * (d - u)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← map_mul, ← map_mul]; congr 1; ring
  have hneg1 : quadraticChar F (-1) * quadraticChar F (-1) = 1 := by
    rw [← sq]; exact quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)
  rw [h2, TauCeti.sum_quadraticChar_mul_sub hchar d, ← mul_assoc, hneg1, one_mul]

/-- Character sum of a quadratic polynomial $a_2 c^2 + a_1 c + a_0$ ($a_2 \ne 0$) over a finite
field $F$ of odd characteristic: the sum equals $(|F| - 1)\chi(a_2)$ when the discriminant
$a_1^2 - 4 a_0 a_2 = 0$, and $-\chi(a_2)$ otherwise. -/
theorem sum_quadraticChar_quadratic {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {a₂ : F} (ha₂ : a₂ ≠ 0) (a₁ a₀ : F) :
    ∑ c : F, quadraticChar F (a₂ * c ^ 2 + a₁ * c + a₀) =
      if a₁ ^ 2 - 4 * a₀ * a₂ = 0 then ((Fintype.card F : ℤ) - 1) * quadraticChar F a₂
      else -quadraticChar F a₂ := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have h2a : 2 * a₂ ≠ 0 := mul_ne_zero h2 ha₂
  have hsq2 : quadraticChar F ((2 : F) ^ 2) = 1 := quadraticChar_sq_one' h2
  have hsqa : quadraticChar F a₂ * quadraticChar F a₂ = 1 := by
    rw [← sq]; exact quadraticChar_sq_one ha₂
  set d : F := a₁ ^ 2 - 4 * a₀ * a₂
  have hterm (c : F) : quadraticChar F (a₂ * c ^ 2 + a₁ * c + a₀) =
      quadraticChar F a₂ * quadraticChar F ((2 * a₂ * c + a₁) ^ 2 - d) := by
    have hid : (2 * a₂ * c + a₁) ^ 2 - d =
        (2 : F) ^ 2 * a₂ * (a₂ * c ^ 2 + a₁ * c + a₀) := by dsimp [d]; ring
    rw [hid, map_mul, map_mul, hsq2, one_mul, ← mul_assoc, hsqa, one_mul]
  simp_rw [hterm, ← Finset.mul_sum]
  have hbij : Function.Bijective (fun c : F ↦ 2 * a₂ * c + a₁) :=
    (Equiv.addRight a₁).bijective.comp (mulLeft_bijective₀ (2 * a₂) h2a)
  rw [Fintype.sum_bijective (fun c : F ↦ 2 * a₂ * c + a₁) hbij _
    (fun t : F ↦ quadraticChar F (t ^ 2 - d)) (fun _ ↦ rfl),
    sum_quadraticChar_sq_sub hchar d]
  split_ifs <;> ring

/-- `finsum` form of the quadratic polynomial character sum over a finite field $F$ of odd
characteristic when the discriminant $a_1^2 - 4 a_0 a_2$ vanishes. -/
theorem finsum_finQuadChar_quadratic_of_disc_eq_zero {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) {a₂ : F} (ha₂ : a₂ ≠ 0) {a₁ a₀ : F}
    (hd : a₁ ^ 2 - 4 * a₀ * a₂ = 0) :
    (∑ᶠ c : F, finQuadChar F (a₂ * c ^ 2 + a₁ * c + a₀)) =
      ((Nat.card F : ℤ) - 1) * finQuadChar F a₂ := by
  let _ : Fintype F := Fintype.ofFinite F
  classical
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  simp_rw [finQuadChar_eq_quadraticChar]
  rw [sum_quadraticChar_quadratic hchar ha₂ a₁ a₀, ite_eq_left_iff.mpr fun h ↦ absurd hd h]

/-- `finsum` form of the quadratic polynomial character sum over a finite field $F$ of odd
characteristic when the discriminant $a_1^2 - 4 a_0 a_2$ is nonzero. -/
theorem finsum_finQuadChar_quadratic_of_disc_ne_zero {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) {a₂ : F} (ha₂ : a₂ ≠ 0) {a₁ a₀ : F}
    (hd : a₁ ^ 2 - 4 * a₀ * a₂ ≠ 0) :
    (∑ᶠ c : F, finQuadChar F (a₂ * c ^ 2 + a₁ * c + a₀)) = -finQuadChar F a₂ := by
  let _ : Fintype F := Fintype.ofFinite F
  classical
  rw [finsum_eq_sum_of_fintype]
  simp_rw [finQuadChar_eq_quadraticChar]
  rw [sum_quadraticChar_quadratic hchar ha₂ a₁ a₀, ite_eq_right_iff.mpr fun h ↦ absurd h hd]

/-- Combined `finsum` form of the quadratic polynomial character sum over `[Field F] [Finite F]
[DecidableEq F]`. -/
theorem finsum_finQuadChar_quadratic {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {a₂ : F} (ha₂ : a₂ ≠ 0) (a₁ a₀ : F) :
    (∑ᶠ c : F, finQuadChar F (a₂ * c ^ 2 + a₁ * c + a₀)) =
      if a₁ ^ 2 - 4 * a₀ * a₂ = 0 then ((Nat.card F : ℤ) - 1) * finQuadChar F a₂
      else -finQuadChar F a₂ := by
  split_ifs with hd
  · exact finsum_finQuadChar_quadratic_of_disc_eq_zero hchar ha₂ hd
  · exact finsum_finQuadChar_quadratic_of_disc_ne_zero hchar ha₂ hd

/-- Quadratic polynomial character sum over $\mathbb{Z}/p\mathbb{Z}$ for an odd prime $p$. -/
theorem sum_zmod_quadraticChar_quadratic {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a₂ : ZMod p} (ha₂ : a₂ ≠ 0) (a₁ a₀ : ZMod p) :
    ∑ c : ZMod p, quadraticChar (ZMod p) (a₂ * c ^ 2 + a₁ * c + a₀) =
      if a₁ ^ 2 - 4 * a₀ * a₂ = 0 then ((p : ℤ) - 1) * quadraticChar (ZMod p) a₂
      else -quadraticChar (ZMod p) a₂ := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  simpa [ZMod.card] using sum_quadraticChar_quadratic hchar ha₂ a₁ a₀

/-- Legendre-symbol sum of an integer quadratic polynomial $a_2 c^2 + a_1 c + a_0$ modulo an odd
prime $p$ when $p \nmid a_2$. -/
theorem sum_legendreSym_quadratic {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a₂ : ℤ} (ha₂ : (a₂ : ZMod p) ≠ 0) (a₁ a₀ : ℤ) :
    ∑ c : ZMod p, legendreSym p (a₂ * (c.val : ℤ) ^ 2 + a₁ * (c.val : ℤ) + a₀) =
      if ((a₁ ^ 2 - 4 * a₀ * a₂ : ℤ) : ZMod p) = 0 then ((p : ℤ) - 1) * legendreSym p a₂
      else -legendreSym p a₂ := by
  simp_rw [legendreSym_eq_quadraticChar]
  have hterm (c : ZMod p) :
      ((a₂ * (c.val : ℤ) ^ 2 + a₁ * (c.val : ℤ) + a₀ : ℤ) : ZMod p) =
        (a₂ : ZMod p) * c ^ 2 + (a₁ : ZMod p) * c + (a₀ : ZMod p) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  simp_rw [hterm]
  have hdisc : ((a₁ ^ 2 - 4 * a₀ * a₂ : ℤ) : ZMod p) =
      (a₁ : ZMod p) ^ 2 - 4 * (a₀ : ZMod p) * (a₂ : ZMod p) := by push_cast; ring
  rw [hdisc]
  exact sum_zmod_quadraticChar_quadratic hp ha₂ (a₁ : ZMod p) (a₀ : ZMod p)

/-! ### Private Character Indicators and Triple-Sum Reindexing Helpers -/

private def nzInd {F : Type*} [Field F] [Fintype F] [DecidableEq F] (x : F) : ℤ :=
  quadraticChar F x ^ 2

private def indSq {F : Type*} [Field F] [Fintype F] [DecidableEq F] (x : F) : ℤ :=
  2 + quadraticChar F x - quadraticChar F x ^ 2

private def indNzSq {F : Type*} [Field F] [Fintype F] [DecidableEq F] (x : F) : ℤ :=
  quadraticChar F x + quadraticChar F x ^ 2

private theorem indSq_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] (x : F) :
    indSq x = 2 + quadraticChar F x - quadraticChar F x ^ 2 := rfl

private theorem indNzSq_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] (x : F) :
    indNzSq x = quadraticChar F x + quadraticChar F x ^ 2 := rfl

private theorem nzInd_eq_ite {F : Type*} [Field F] [Fintype F] [DecidableEq F] (x : F) :
    nzInd x = if x = 0 then 0 else 1 := by
  change quadraticChar F x ^ 2 = _
  by_cases hx : x = 0
  · subst hx; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    exact quadraticChar_sq_one hx

private theorem nzInd_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    nzInd (0 : F) = 0 := by simp [nzInd_eq_ite]

private theorem nzInd_of_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {x : F} (hx : x ≠ 0) : nzInd x = 1 := by simp [nzInd_eq_ite, hx]

private theorem nzInd_inv {F : Type*} [Field F] [Fintype F] [DecidableEq F] (x : F) :
    nzInd x⁻¹ = nzInd x := by simp [nzInd_eq_ite]

private theorem sum_nzInd_sub_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (x₀ : F) (g : F → ℤ) :
    ∑ x : F, nzInd (x - x₀) * g x = (∑ x : F, g x) - g x₀ := by
  have hpt (x : F) : nzInd (x - x₀) * g x = g x - if x = x₀ then g x₀ else 0 := by
    simp only [nzInd_eq_ite, sub_eq_zero]
    by_cases hx : x = x₀ <;> simp [hx]
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, Fintype.sum_ite_eq']

private theorem sum_nzInd_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F] (g : F → ℤ) :
    ∑ x : F, nzInd x * g x = (∑ x : F, g x) - g 0 := by
  simpa using sum_nzInd_sub_mul (0 : F) g

private theorem sum_one_sub_nzInd_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (g : F → ℤ) : ∑ x : F, (1 - nzInd x) * g x = g 0 := by
  have h := sum_nzInd_mul g
  have hsub : (∑ x : F, (1 - nzInd x) * g x) =
      (∑ x : F, g x) - ∑ x : F, nzInd x * g x := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  linarith

private theorem sum_quadraticChar_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    ∑ x : F, quadraticChar F x ^ 2 = (Fintype.card F : ℤ) - 1 := by
  have h := sum_nzInd_mul (fun _ : F ↦ (1 : ℤ))
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact h

private theorem indSq_eq_ite {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [DecidablePred (IsSquare : F → Prop)] (x : F) :
    indSq x = if IsSquare x then 2 else 0 := by
  rw [indSq_def]
  by_cases hx : x = 0
  · subst hx; simp [IsSquare.zero]
  · by_cases hsq : IsSquare x
    · simp [hsq, (quadraticChar_one_iff_isSquare hx).mpr hsq]
    · simp [hsq, quadraticChar_neg_one_iff_not_isSquare.mpr hsq]

private theorem indNzSq_eq_ite {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [DecidablePred (IsSquare : F → Prop)] (x : F) :
    indNzSq x = if x ≠ 0 ∧ IsSquare x then 2 else 0 := by
  rw [indNzSq_def]
  by_cases hx : x = 0
  · subst hx; simp
  · by_cases hsq : IsSquare x
    · simp [hx, hsq, (quadraticChar_one_iff_isSquare hx).mpr hsq]
    · simp [hx, hsq, quadraticChar_neg_one_iff_not_isSquare.mpr hsq]

private theorem ite_and_mul (P Q : Prop) [Decidable P] [Decidable Q] (n : ℤ) :
    (if P ∧ Q then n else 0) = (if Q then 1 else 0) * (if P then n else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private theorem eight_mul_ite_and_three (P₁ P₂ P₃ : Prop) [Decidable P₁] [Decidable P₂]
    [Decidable P₃] :
    8 * (if P₁ ∧ P₂ ∧ P₃ then (1 : ℤ) else 0) =
      (if P₁ then 2 else 0) * (if P₂ then 2 else 0) * (if P₃ then 2 else 0) := by
  by_cases h1 : P₁ <;> by_cases h2 : P₂ <;> by_cases h3 : P₃ <;> simp [h1, h2, h3]

private theorem one_sub_nzInd_mul_three {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a b c : F) :
    1 - nzInd a * nzInd b * nzInd c = if a * b * c = 0 then 1 else 0 := by
  simp only [nzInd_eq_ite, mul_eq_zero]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp [ha, hb, hc]

private theorem nzInd_mul_three {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a b c : F) :
    nzInd a * nzInd b * nzInd c = if a * b * c ≠ 0 then 1 else 0 := by
  simp only [nzInd_eq_ite, ne_eq, mul_eq_zero]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp [ha, hb, hc]

private theorem sum_indSq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) :
    ∑ x : F, indSq x = (Fintype.card F : ℤ) + 1 := by
  simp_rw [indSq_def]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, quadraticChar_sum_zero hchar, sum_quadraticChar_sq]
  ring

private theorem sum_quadraticChar_pure_quad {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {A r : F} (hA : A ≠ 0) (hr : r ≠ 0) :
    ∑ c : F, quadraticChar F (A * c ^ 2 + r) = -quadraticChar F A := by
  have hpt (c : F) : A * c ^ 2 + r = A * c ^ 2 + 0 * c + r := by ring
  simp_rw [hpt]
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]
    exact mul_ne_zero (Ring.two_ne_zero hchar) (Ring.two_ne_zero hchar)
  have hdisc : (0 : F) ^ 2 - 4 * r * A ≠ 0 := by simpa using mul_ne_zero (mul_ne_zero h4 hr) hA
  rw [sum_quadraticChar_quadratic hchar hA 0 r, ite_eq_right_iff.mpr fun h ↦ absurd h hdisc]

private theorem sum_quadraticChar_sq_quadratic {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {A : F} (hA : A ≠ 0) (r : F) :
    ∑ c : F, quadraticChar F (A * c ^ 2 + r) ^ 2 =
      (Fintype.card F : ℤ) - 1 - quadraticChar F (-r) * quadraticChar F A := by
  change ∑ c : F, nzInd (A * c ^ 2 + r) = _
  simp_rw [nzInd_eq_ite]
  have heq (c : F) : (A * c ^ 2 + r = 0) ↔ (c ^ 2 = -r * A⁻¹) := by
    constructor
    · intro h
      have h1 : A * c ^ 2 = -r := eq_neg_of_add_eq_zero_left h
      calc c ^ 2 = A⁻¹ * (A * c ^ 2) := by rw [← mul_assoc, inv_mul_cancel₀ hA, one_mul]
        _ = -r * A⁻¹ := by rw [h1, mul_comm]
    · intro h
      calc A * c ^ 2 + r = A * (-r * A⁻¹) + r := by rw [h]
        _ = -(r * (A * A⁻¹)) + r := by ring
        _ = 0 := by rw [mul_inv_cancel₀ hA, mul_one, neg_add_cancel]
  have hpt (c : F) : (if A * c ^ 2 + r = 0 then (0 : ℤ) else 1) =
      1 - if c ^ 2 = -r * A⁻¹ then 1 else 0 := by simp only [heq]; split_ifs <;> rfl
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hboole : (∑ c : F, if c ^ 2 = -r * A⁻¹ then (1 : ℤ) else 0) =
      ({c : F | c ^ 2 = -r * A⁻¹}.toFinset.card : ℤ) := by
    rw [Finset.sum_boole, Set.toFinset_ofPred]
  have hinv : quadraticChar F A⁻¹ = quadraticChar F A := by
    have hmul : quadraticChar F A * quadraticChar F A⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hA, map_one]
    have hsq : quadraticChar F A * quadraticChar F A = 1 := by
      rw [← sq]; exact quadraticChar_sq_one hA
    exact mul_left_cancel₀ (quadraticChar_eq_zero_iff.not.mpr hA) (hmul.trans hsq.symm)
  rw [hboole, quadraticChar_card_sqrts hchar (-r * A⁻¹), map_mul, hinv]
  ring

private theorem sum_quadraticChar_mul_sub_const {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {r : F} (hr : r ≠ 0) :
    ∑ a : F, quadraticChar F a * quadraticChar F (a - r) = -1 := by
  have hpt (a : F) : quadraticChar F a * quadraticChar F (a - r) =
      quadraticChar F (1 * a ^ 2 + (-r) * a + 0) := by rw [← map_mul]; congr 1; ring
  simp_rw [hpt]
  have hd : (-r) ^ 2 - 4 * 0 * (1 : F) ≠ 0 := by simpa [sq_eq_zero_iff] using hr
  rw [sum_quadraticChar_quadratic hchar (one_ne_zero (α := F)) (-r) 0,
    ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hd, map_one]

private theorem sum_quadraticChar_sq_mul_sub_const {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hchar : ringChar F ≠ 2) (r : F) :
    ∑ a : F, quadraticChar F a ^ 2 * quadraticChar F (a - r) = -quadraticChar F (-r) := by
  change ∑ a : F, nzInd a * quadraticChar F (a - r) = _
  rw [sum_nzInd_mul, sum_quadraticChar_sub hchar r, zero_sub, zero_sub]

private theorem sum_prod_linear {F : Type*} [Fintype F] (f g : F → ℤ) (c₁ c₂ : ℤ) :
    (∑ α : F, ∑ β : F, f α * f β * (c₁ + c₂ * (g α * g β))) =
      c₁ * (∑ α : F, f α) * (∑ β : F, f β) +
        c₂ * (∑ α : F, f α * g α) * (∑ β : F, f β * g β) := by
  have hprod (u : F → ℤ) (c : ℤ) :
      (∑ α : F, ∑ β : F, c * u α * u β) = c * (∑ α : F, u α) * (∑ β : F, u β) := by
    rw [mul_assoc, ← Finset.sum_mul_sum, ← Finset.mul_sum, mul_assoc]
  calc (∑ α : F, ∑ β : F, f α * f β * (c₁ + c₂ * (g α * g β)))
      = (∑ α : F, ∑ β : F, c₁ * f α * f β) +
          ∑ α : F, ∑ β : F, c₂ * (f α * g α) * (f β * g β) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun β _ ↦ by ring
    _ = _ := by rw [hprod f c₁, hprod (fun α ↦ f α * g α) c₂]

private theorem natCard_fin3_eq_triple_sum {F : Type*} [Fintype F]
    (P : (Fin 3 → F) → Prop) [DecidablePred P] :
    (Nat.card {a : Fin 3 → F | P a} : ℤ) =
      ∑ a : F, ∑ b : F, ∑ c : F, if P ![a, b, c] then 1 else 0 := by
  let e : (Fin 3 → F) ≃ F × F × F :=
    { toFun := fun f ↦ (f 0, f 1, f 2)
      invFun := fun t ↦ ![t.1, t.2.1, t.2.2]
      left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  have hcard : Nat.card {a : Fin 3 → F | P a} =
      Fintype.card {t : F × F × F // P ![t.1, t.2.1, t.2.2]} := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun x ↦ ⟨e x.1, by simpa [e] using (e.left_inv x.1 ▸ x.2)⟩
        invFun := fun y ↦ ⟨e.symm y.1, y.2⟩
        left_inv := fun x ↦ Subtype.ext (e.left_inv x.1)
        right_inv := fun y ↦ Subtype.ext (e.right_inv y.1) }
  rw [hcard, Fintype.card_subtype, ← Finset.sum_boole, ← Finset.univ_product_univ,
    ← Finset.univ_product_univ]
  simp_rw [Finset.sum_product]

private theorem sum_units_triple_prod {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (r : F) (w : F → ℤ) :
    (∑ a : F, ∑ b : F, ∑ c : F,
        nzInd a * nzInd b * nzInd c * w (a * b + r) * w (b * c + r) * w (a * c + r)) =
      ∑ α : F, ∑ β : F, nzInd (α - r) * nzInd (β - r) * w α * w β *
        ∑ γ : F, nzInd γ * w ((α - r) * (β - r) * γ ^ 2 + r) := by
  rw [Finset.sum_comm (f := fun a b ↦ _)]
  have hinner (b : F) :
      (∑ a : F, ∑ c : F,
          nzInd a * nzInd b * nzInd c * w (a * b + r) * w (b * c + r) * w (a * c + r)) =
        nzInd b * ∑ α : F, ∑ β : F, nzInd (α - r) * nzInd (β - r) * w α * w β *
          w ((α - r) * (β - r) * (b⁻¹) ^ 2 + r) := by
    by_cases hb : b = 0
    · subst hb; simp [nzInd_zero]
    · rw [nzInd_of_ne_zero hb, one_mul]
      have hbijA : Function.Bijective (fun a : F ↦ a * b + r) :=
        (Equiv.addRight r).bijective.comp (mulRight_bijective₀ b hb)
      have hbijC : Function.Bijective (fun c : F ↦ b * c + r) :=
        (Equiv.addRight r).bijective.comp (mulLeft_bijective₀ b hb)
      refine Fintype.sum_bijective (fun a ↦ a * b + r) hbijA _ _ fun a ↦ ?_
      refine Fintype.sum_bijective (fun c ↦ b * c + r) hbijC _ _ fun c ↦ ?_
      have hna : nzInd (a * b + r - r) = nzInd a := by
        rw [add_sub_cancel_right]
        by_cases ha : a = 0
        · subst ha; simp [nzInd_zero]
        · rw [nzInd_of_ne_zero (mul_ne_zero ha hb), nzInd_of_ne_zero ha]
      have hnc : nzInd (b * c + r - r) = nzInd c := by
        rw [add_sub_cancel_right]
        by_cases hc : c = 0
        · subst hc; simp [nzInd_zero]
        · rw [nzInd_of_ne_zero (mul_ne_zero hb hc), nzInd_of_ne_zero hc]
      have hac : (a * b + r - r) * (b * c + r - r) * (b⁻¹) ^ 2 + r = a * c + r := by
        rw [add_sub_cancel_right, add_sub_cancel_right]
        calc a * b * (b * c) * (b⁻¹) ^ 2 + r
            = a * c * (b * b⁻¹) ^ 2 + r := by ring
          _ = a * c + r := by rw [mul_inv_cancel₀ hb, one_pow, mul_one]
      rw [hna, hnc, hac]; ring
  simp_rw [hinner]
  rw [← Fintype.sum_bijective Inv.inv inv_involutive.bijective
    (fun γ ↦ nzInd γ * ∑ α : F, ∑ β : F, nzInd (α - r) * nzInd (β - r) * w α * w β *
      w ((α - r) * (β - r) * γ ^ 2 + r))
    (fun b ↦ nzInd b * ∑ α : F, ∑ β : F, nzInd (α - r) * nzInd (β - r) * w α * w β *
      w ((α - r) * (β - r) * (b⁻¹) ^ 2 + r))
    (fun γ ↦ by rw [nzInd_inv, inv_inv])]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  exact Finset.sum_congr rfl fun γ _ ↦ by ring

/-- Parameterized evaluation of the unit triple sum for any linear combination
$w(x) = A_0 + \chi(x) + B_0 \chi(x)^2$. -/
private theorem sum_units_quad_combo {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {r : F} (hr : r ≠ 0) (A₀ B₀ : ℤ) :
    let w : F → ℤ := fun x ↦ A₀ + quadraticChar F x + B₀ * quadraticChar F x ^ 2
    let q : ℤ := (Fintype.card F : ℤ)
    (∑ a : F, ∑ b : F, ∑ c : F,
        nzInd a * nzInd b * nzInd c * w (a * b + r) * w (b * c + r) * w (a * c + r)) =
      (A₀ * (q - 1) + B₀ * (q - 2) - quadraticChar F r) ^ 3 -
        (1 + B₀ * quadraticChar F (-r)) ^ 3 := by
  intro w q
  rw [sum_units_triple_prod]
  have hw_sum : ∑ x : F, w x = A₀ * q + B₀ * (q - 1) := by
    dsimp [w]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, quadraticChar_sum_zero hchar,
      sum_quadraticChar_sq]
    dsimp [q]; ring
  have hw_r : w r = A₀ + quadraticChar F r + B₀ := by
    dsimp [w]; rw [quadraticChar_sq_one hr]; ring
  have hinner (α β : F) :
      nzInd (α - r) * nzInd (β - r) * w α * w β *
          (∑ γ : F, nzInd γ * w ((α - r) * (β - r) * γ ^ 2 + r)) =
        (nzInd (α - r) * w α) * (nzInd (β - r) * w β) *
          ((A₀ * (q - 1) + B₀ * (q - 2) - quadraticChar F r) +
            (-1 - B₀ * quadraticChar F (-r)) *
              (quadraticChar F (α - r) * quadraticChar F (β - r))) := by
    by_cases hα : α = r
    · subst hα; simp [nzInd_zero]
    · by_cases hβ : β = r
      · subst hβ; simp [nzInd_zero]
      · have hA : (α - r) * (β - r) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hα) (sub_ne_zero.mpr hβ)
        have hγ : ∑ γ : F, nzInd γ * w ((α - r) * (β - r) * γ ^ 2 + r) =
            (A₀ * (q - 1) + B₀ * (q - 2) - quadraticChar F r) +
              (-1 - B₀ * quadraticChar F (-r)) *
                (quadraticChar F (α - r) * quadraticChar F (β - r)) := by
          rw [sum_nzInd_mul]
          have h0 : w (((α - r) * (β - r)) * 0 ^ 2 + r) = A₀ + quadraticChar F r + B₀ := by
            simpa using hw_r
          have hall : ∑ γ : F, w (((α - r) * (β - r)) * γ ^ 2 + r) =
              A₀ * q - quadraticChar F ((α - r) * (β - r)) +
                B₀ * (q - 1 - quadraticChar F (-r) * quadraticChar F ((α - r) * (β - r))) := by
            dsimp [w]
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              sum_quadraticChar_pure_quad hchar hA hr, sum_quadraticChar_sq_quadratic hchar hA r]
            dsimp [q]; ring
          rw [hall, h0, map_mul]; ring
        rw [hγ]; ring
  simp_rw [hinner]
  rw [sum_prod_linear (fun α ↦ nzInd (α - r) * w α) (fun α ↦ quadraticChar F (α - r))]
  have hS1 : ∑ α : F, nzInd (α - r) * w α = A₀ * (q - 1) + B₀ * (q - 2) - quadraticChar F r := by
    rw [sum_nzInd_sub_mul, hw_sum, hw_r]; ring
  have hS2 : ∑ α : F, nzInd (α - r) * w α * quadraticChar F (α - r) =
      -1 - B₀ * quadraticChar F (-r) := by
    have hrm (α : F) : nzInd (α - r) * w α * quadraticChar F (α - r) =
        A₀ * quadraticChar F (α - r) + quadraticChar F α * quadraticChar F (α - r) +
          B₀ * (quadraticChar F α ^ 2 * quadraticChar F (α - r)) := by
      dsimp [w]
      by_cases hα : α = r
      · subst hα; simp [nzInd_zero]
      · rw [nzInd_of_ne_zero (sub_ne_zero.mpr hα)]; ring
    simp_rw [hrm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_quadraticChar_sub hchar r, sum_quadraticChar_mul_sub_const hchar hr,
      sum_quadraticChar_sq_mul_sub_const hchar r]
    ring
  rw [hS1, hS2]; ring

/-! ### Coordinate-Vanishing $D(r)$ Triples -/

/-- Over a finite field $F$ of odd characteristic, when $\chi(r) = 1$, twice the number of $D(r)$
triples $(a_0, a_1, a_2) \in F^3$ satisfying $a_0 a_1 a_2 = 0$ equals $3 |F|^2 - 1$. -/
theorem two_mul_natCard_drTriple_mul_eq_zero_of_finQuadChar_eq_one
    {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2)
    {r : F} (hr : finQuadChar F r = 1) :
    2 * (Nat.card {a : Fin 3 → F | IsDrTuple r a ∧ a 0 * a 1 * a 2 = 0} : ℤ) =
      3 * (Nat.card F : ℤ) ^ 2 - 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  classical
  obtain ⟨_, hrsq⟩ := finQuadChar_eq_one_iff.mp hr
  set q : ℤ := (Fintype.card F : ℤ)
  have hcardF : (Nat.card F : ℤ) = q := by rw [Nat.card_eq_fintype_card]
  rw [hcardF, natCard_fin3_eq_triple_sum]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  have hind_r : indSq r = 2 := by rw [indSq_eq_ite, ite_eq_left_iff.mpr fun h ↦ absurd hrsq h]
  have hlin (u : F) (hu : u ≠ 0) : ∑ c : F, indSq (u * c + r) = q + 1 := by
    have hbij : Function.Bijective (fun c : F ↦ u * c + r) :=
      (Equiv.addRight r).bijective.comp (mulLeft_bijective₀ u hu)
    rw [Fintype.sum_bijective (fun c ↦ u * c + r) hbij _ indSq (fun _ ↦ rfl)]
    exact sum_indSq hchar
  have hpt (a b c : F) :
      8 * (if IsDrTuple r ![a, b, c] ∧ a * b * c = 0 then (1 : ℤ) else 0) =
        (1 - nzInd a * nzInd b * nzInd c) *
          (indSq (a * b + r) * indSq (a * c + r) * indSq (b * c + r)) := by
    rw [ite_and_mul, ← mul_assoc, mul_comm 8, mul_assoc, ← one_sub_nzInd_mul_three]
    congr 1
    rw [isDrTuple_three_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, eight_mul_ite_and_three, indSq_eq_ite, mul_assoc]
  suffices h8 :
      8 * (∑ a : F, ∑ b : F, ∑ c : F,
          if IsDrTuple r ![a, b, c] ∧ a * b * c = 0 then (1 : ℤ) else 0) =
        4 * (3 * q ^ 2 - 1) by linarith
  simp_rw [Finset.mul_sum, hpt]
  have hsplit (a b c : F) :
      (1 - nzInd a * nzInd b * nzInd c) *
          (indSq (a * b + r) * indSq (a * c + r) * indSq (b * c + r)) =
        (1 - nzInd a) * (indSq (a * b + r) * indSq (a * c + r) * indSq (b * c + r)) +
        nzInd a * ((1 - nzInd b) *
          (indSq (a * b + r) * indSq (a * c + r) * indSq (b * c + r))) +
        nzInd a * nzInd b * (1 - nzInd c) *
          (indSq (a * b + r) * indSq (a * c + r) * indSq (b * c + r)) := by ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hS1 : (∑ a : F, ∑ b : F, ∑ c : F,
      (1 - nzInd a) * (indSq (a * b + r) * indSq (a * c + r) * indSq (b * c + r))) =
      4 * q ^ 2 + 8 * q - 4 := by
    simp_rw [← Finset.mul_sum]; rw [sum_one_sub_nzInd_mul]
    simp only [zero_mul, zero_add, hind_r]
    have hb_split (b : F) : (∑ c : F, 2 * 2 * indSq (b * c + r)) =
        (if b = 0 then 8 * q else 4 * (q + 1)) := by
      by_cases hb : b = 0
      · subst hb
        simp only [zero_mul, zero_add, hind_r, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ↓reduceIte]; dsimp [q]; ring
      · simp only [hb, ↓reduceIte]; rw [← Finset.mul_sum, hlin b hb]; ring
    have hite (b : F) : (if b = 0 then 8 * q else 4 * (q + 1)) =
        4 * (q + 1) + if b = 0 then 8 * q - 4 * (q + 1) else 0 := by
      by_cases hb : b = 0 <;> simp [hb]
    simp_rw [hb_split, hite, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Fintype.sum_ite_eq']; dsimp [q]; ring
  have hS2 : (∑ a : F, ∑ b : F, ∑ c : F,
      nzInd a * ((1 - nzInd b) *
        (indSq (a * b + r) * indSq (a * c + r) * indSq (b * c + r)))) = 4 * q ^ 2 - 4 := by
    have hinner (a : F) : (∑ b : F, ∑ c : F, nzInd a * ((1 - nzInd b) *
        (indSq (a * b + r) * indSq (a * c + r) * indSq (b * c + r)))) =
        nzInd a * (4 * (q + 1)) := by
      by_cases ha : a = 0
      · subst ha; simp [nzInd_zero]
      · simp only [nzInd_of_ne_zero ha, one_mul, ← Finset.mul_sum]; rw [sum_one_sub_nzInd_mul]
        simp only [mul_zero, zero_mul, zero_add, hind_r]
        have hc_eq : (∑ c : F, 2 * indSq (a * c + r) * 2) = 4 * ∑ c : F, indSq (a * c + r) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
        rw [hc_eq, hlin a ha]
    simp_rw [hinner]; rw [sum_nzInd_mul]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [q]; ring
  have hS3 : (∑ a : F, ∑ b : F, ∑ c : F,
      nzInd a * nzInd b * (1 - nzInd c) *
        (indSq (a * b + r) * indSq (a * c + r) * indSq (b * c + r))) =
      4 * q ^ 2 - 8 * q + 4 := by
    have hinnerC (a b : F) : (∑ c : F, nzInd a * nzInd b * (1 - nzInd c) *
        (indSq (a * b + r) * indSq (a * c + r) * indSq (b * c + r))) =
        nzInd a * (nzInd b * (4 * indSq (a * b + r))) := by
      have hc1 (c : F) : nzInd a * nzInd b * (1 - nzInd c) *
          (indSq (a * b + r) * indSq (a * c + r) * indSq (b * c + r)) = (1 - nzInd c) *
          (nzInd a * nzInd b * (indSq (a * b + r) * indSq (a * c + r) * indSq (b * c + r))) := by
        ring
      simp_rw [hc1]; rw [sum_one_sub_nzInd_mul]; simp only [mul_zero, zero_add, hind_r]; ring
    have hinnerB (a : F) : (∑ b : F, nzInd a * (nzInd b * (4 * indSq (a * b + r)))) =
        nzInd a * (4 * (q - 1)) := by
      by_cases ha : a = 0
      · subst ha; simp [nzInd_zero]
      · simp only [nzInd_of_ne_zero ha, one_mul]; rw [sum_nzInd_mul]
        simp only [mul_zero, zero_add, hind_r, ← Finset.mul_sum]; rw [hlin a ha]; ring
    simp_rw [hinnerC, hinnerB]; rw [sum_nzInd_mul]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [q]; ring
  rw [hS1, hS2, hS3]; ring

/-- Over a finite field $F$ of odd characteristic, when $\chi(r) = 1$, the number of $D(r)$
triples $(a_0, a_1, a_2) \in F^3$ with $a_0 a_1 a_2 = 0$ is $(3 |F|^2 - 1) / 2$. -/
theorem natCard_drTriple_mul_eq_zero_of_finQuadChar_eq_one
    {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2)
    {r : F} (hr : finQuadChar F r = 1) :
    Nat.card {a : Fin 3 → F | IsDrTuple r a ∧ a 0 * a 1 * a 2 = 0} =
      (3 * Nat.card F ^ 2 - 1) / 2 := by
  have h2 := two_mul_natCard_drTriple_mul_eq_zero_of_finQuadChar_eq_one hchar hr
  have hpos : 1 ≤ 3 * Nat.card F ^ 2 := by have := Nat.card_pos (α := F); nlinarith
  have hnat : 2 * Nat.card {a : Fin 3 → F | IsDrTuple r a ∧ a 0 * a 1 * a 2 = 0} =
      3 * Nat.card F ^ 2 - 1 := Nat.cast_injective (R := ℤ) <| by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hpos, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_pow, Nat.cast_one]
    exact h2
  omega

/-- Real-cast cardinality of coordinate-vanishing $D(r)$ triples over $F$ when $\chi(r) = 1$. -/
theorem real_natCard_drTriple_mul_eq_zero_of_finQuadChar_eq_one
    {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2)
    {r : F} (hr : finQuadChar F r = 1) :
    (Nat.card {a : Fin 3 → F | IsDrTuple r a ∧ a 0 * a 1 * a 2 = 0} : ℝ) =
      (3 * (Nat.card F : ℝ) ^ 2 - 1) / 2 := by
  have h2 : (2 : ℝ) * (Nat.card {a : Fin 3 → F | IsDrTuple r a ∧ a 0 * a 1 * a 2 = 0} : ℝ) =
      3 * (Nat.card F : ℝ) ^ 2 - 1 := by
    exact_mod_cast two_mul_natCard_drTriple_mul_eq_zero_of_finQuadChar_eq_one hchar hr
  linarith

/-- Over $\mathbb{Z}/p\mathbb{Z}$ for an odd prime $p$ and $r \in \mathbb{Z}$ with
$(\frac{r}{p}) = 1$, the number of $D(r)$ triples $(a_0, a_1, a_2)$ with $a_0 a_1 a_2 = 0$ is
$(3 p^2 - 1) / 2$. -/
theorem natCard_drTriple_zmod_mul_eq_zero_of_legendreSym_eq_one
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {r : ℤ} (hr : legendreSym p r = 1) :
    Nat.card {a : Fin 3 → ZMod p | IsDrTuple (r : ZMod p) a ∧ a 0 * a 1 * a 2 = 0} =
      (3 * p ^ 2 - 1) / 2 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have hr' : finQuadChar (ZMod p) (r : ZMod p) = 1 := by
    rwa [finQuadChar_eq_quadraticChar, ← legendreSym_eq_quadraticChar]
  simpa [Nat.card_zmod] using natCard_drTriple_mul_eq_zero_of_finQuadChar_eq_one hchar hr'

/-- Real-cast cardinality of coordinate-vanishing $D(r)$ triples over $\mathbb{Z}/p\mathbb{Z}$
for an odd prime $p$ when $(\frac{r}{p}) = 1$. -/
theorem real_natCard_drTriple_zmod_mul_eq_zero_of_legendreSym_eq_one
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {r : ℤ} (hr : legendreSym p r = 1) :
    (Nat.card {a : Fin 3 → ZMod p | IsDrTuple (r : ZMod p) a ∧ a 0 * a 1 * a 2 = 0} : ℝ) =
      (3 * (p : ℝ) ^ 2 - 1) / 2 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have hr' : finQuadChar (ZMod p) (r : ZMod p) = 1 := by
    rwa [finQuadChar_eq_quadraticChar, ← legendreSym_eq_quadraticChar]
  simpa [Nat.card_zmod] using real_natCard_drTriple_mul_eq_zero_of_finQuadChar_eq_one hchar hr'

/-- Over a finite field $F$, when $\chi(r) = -1$, no $D(r)$ triple $(a_0, a_1, a_2) \in F^3$ has
$a_0 a_1 a_2 = 0$. -/
theorem natCard_drTriple_mul_eq_zero_of_finQuadChar_eq_neg_one
    {F : Type*} [Field F] [Finite F] {r : F} (hr : finQuadChar F r = -1) :
    Nat.card {a : Fin 3 → F | IsDrTuple r a ∧ a 0 * a 1 * a 2 = 0} = 0 := by
  have hnsq : ¬ IsSquare r := (finQuadChar_eq_neg_one_iff.mp hr).2
  have hemp : {a : Fin 3 → F | IsDrTuple r a ∧ a 0 * a 1 * a 2 = 0} = ∅ := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hdr h0
    rw [isDrTuple_three_iff] at hdr
    rcases mul_eq_zero.mp h0 with h01 | ha2
    · rcases mul_eq_zero.mp h01 with ha0 | ha1
      · exact hnsq (by simpa [ha0] using hdr.1)
      · exact hnsq (by simpa [ha1] using hdr.1)
    · exact hnsq (by simpa [ha2] using hdr.2.1)
  rw [hemp]; simp

/-- Over $\mathbb{Z}/p\mathbb{Z}$, when $(\frac{r}{p}) = -1$, no $D(r)$ triple $(a_0, a_1, a_2)$
has $a_0 a_1 a_2 = 0$. -/
theorem natCard_drTriple_zmod_mul_eq_zero_of_legendreSym_eq_neg_one
    {p : ℕ} [Fact p.Prime] {r : ℤ} (hr : legendreSym p r = -1) :
    Nat.card {a : Fin 3 → ZMod p | IsDrTuple (r : ZMod p) a ∧ a 0 * a 1 * a 2 = 0} = 0 := by
  have hr' : finQuadChar (ZMod p) (r : ZMod p) = -1 := by
    rwa [finQuadChar_eq_quadraticChar, ← legendreSym_eq_quadraticChar]
  exact natCard_drTriple_mul_eq_zero_of_finQuadChar_eq_neg_one hr'

private theorem four_mul_natCard_drTriple_mul_eq_zero
    {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2) {r : F} (hr : r ≠ 0) :
    4 * (Nat.card {a : Fin 3 → F | IsDrTuple r a ∧ a 0 * a 1 * a 2 = 0} : ℤ) =
      (1 + finQuadChar F r) * (3 * (Nat.card F : ℤ) ^ 2 - 1) := by
  rcases finQuadChar_dichotomy hr with h1 | hneg1
  · have h2 := two_mul_natCard_drTriple_mul_eq_zero_of_finQuadChar_eq_one hchar h1
    rw [h1]; linarith
  · rw [natCard_drTriple_mul_eq_zero_of_finQuadChar_eq_neg_one hneg1, hneg1]; ring

/-! ### Primitive $D(r)$ Triples and Nonzero-Coordinate Pair-Zero Triples -/

private theorem isPrimDrTuple_three_field_iff {F : Type*} [Field F] {r a b c : F} :
    IsPrimDrTuple r ![a, b, c] ↔
      ((a * b + r ≠ 0 ∧ IsSquare (a * b + r)) ∧
        (b * c + r ≠ 0 ∧ IsSquare (b * c + r)) ∧
        (a * c + r ≠ 0 ∧ IsSquare (a * c + r))) ∧ a * b * c ≠ 0 := by
  rw [isPrimDrTuple_field_iff, isDrTuple_three_iff]
  have hall_a : (∀ i : Fin 3, (![a, b, c] : Fin 3 → F) i ≠ 0) ↔ a * b * c ≠ 0 := by
    simp only [mul_ne_zero_iff]
    refine ⟨fun h ↦ ⟨⟨h 0, h 1⟩, h 2⟩, fun ⟨⟨ha, hb⟩, hc⟩ i ↦ ?_⟩
    fin_cases i <;> assumption
  have hall_p : (∀ i j : Fin 3, i ≠ j → (![a, b, c] : Fin 3 → F) i *
        (![a, b, c] : Fin 3 → F) j + r ≠ 0) ↔
      a * b + r ≠ 0 ∧ b * c + r ≠ 0 ∧ a * c + r ≠ 0 := by
    refine ⟨fun h ↦ ⟨h 0 1 (by decide), h 1 2 (by decide), h 0 2 (by decide)⟩, ?_⟩
    rintro ⟨hab, hbc, hac⟩ i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact hab
      | exact hac
      | exact hbc
      | (dsimp; rw [mul_comm]; exact hab)
      | (dsimp; rw [mul_comm]; exact hac)
      | (dsimp; rw [mul_comm]; exact hbc)
  rw [hall_a, hall_p]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  tauto

/-- Over a finite field $F$ of odd characteristic, for $r \ne 0$, eight times the number of
primitive $D(r)$ triples equals $(|F| - 2 - \chi(r))^3 - (1 + \chi(-r))^3$. -/
theorem eight_mul_natCard_primDiophTupleSet_three_eq
    {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2) {r : F} (hr : r ≠ 0) :
    8 * (Nat.card (primDiophTupleSet 3 r) : ℤ) =
      ((Nat.card F : ℤ) - 2 - finQuadChar F r) ^ 3 - (1 + finQuadChar F (-r)) ^ 3 := by
  let _ : Fintype F := Fintype.ofFinite F
  classical
  rw [Nat.card_eq_fintype_card (α := F), finQuadChar_eq_quadraticChar,
    finQuadChar_eq_quadraticChar, primDiophTupleSet_def, natCard_fin3_eq_triple_sum,
    Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  have hpt (a b c : F) :
      8 * (if IsPrimDrTuple r ![a, b, c] then (1 : ℤ) else 0) =
        nzInd a * nzInd b * nzInd c *
          (0 + quadraticChar F (a * b + r) + 1 * quadraticChar F (a * b + r) ^ 2) *
          (0 + quadraticChar F (b * c + r) + 1 * quadraticChar F (b * c + r) ^ 2) *
          (0 + quadraticChar F (a * c + r) + 1 * quadraticChar F (a * c + r) ^ 2) := by
    simp only [isPrimDrTuple_three_field_iff, zero_add, one_mul, ← indNzSq_def]
    rw [ite_and_mul, ← mul_assoc, mul_comm 8, mul_assoc, ← nzInd_mul_three,
      eight_mul_ite_and_three, ← indNzSq_eq_ite, ← indNzSq_eq_ite, ← indNzSq_eq_ite]
    ring
  simp_rw [hpt]
  have h := sum_units_quad_combo hchar hr 0 1
  dsimp only at h; rw [h]; ring

/-- Expanded polynomial form of `8 * Nat.card (primDiophTupleSet 3 r)` over a finite field $F$ of
odd characteristic for $r \ne 0$. -/
theorem eight_mul_natCard_primDiophTupleSet_three_eq_expanded
    {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2) {r : F} (hr : r ≠ 0) :
    8 * (Nat.card (primDiophTupleSet 3 r) : ℤ) =
      ((Nat.card F : ℤ) ^ 3 - 6 * (Nat.card F : ℤ) ^ 2 + 15 * (Nat.card F : ℤ) - 18) +
        (-3 * (Nat.card F : ℤ) ^ 2 + 12 * (Nat.card F : ℤ) - 13) * finQuadChar F r -
        4 * finQuadChar F (-r) := by
  rw [eight_mul_natCard_primDiophTupleSet_three_eq hchar hr]
  rcases finQuadChar_dichotomy hr with h1 | h1 <;>
    rcases finQuadChar_dichotomy (neg_ne_zero.mpr hr) with h2 | h2 <;> rw [h1, h2] <;> ring

/-- Exact density $\widetilde{\mathrm{dioph}}_3^r(F)$ of primitive $D(r)$ triples over a finite
field $F$ of odd characteristic for $r \ne 0$. -/
theorem primDiophFin_three_eq
    {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2) {r : F} (hr : r ≠ 0) :
    primDiophFin F 3 r =
      1 / 8 - (6 + 3 * (finQuadChar F r : ℝ)) / (8 * (Nat.card F : ℝ)) +
        (15 + 12 * (finQuadChar F r : ℝ)) / (8 * (Nat.card F : ℝ) ^ 2) -
        (18 + 13 * (finQuadChar F r : ℝ) + 4 * (finQuadChar F (-r) : ℝ)) /
          (8 * (Nat.card F : ℝ) ^ 3) := by
  have h8 : (8 : ℝ) * (Nat.card (primDiophTupleSet 3 r) : ℝ) =
      ((Nat.card F : ℝ) ^ 3 - 6 * (Nat.card F : ℝ) ^ 2 + 15 * (Nat.card F : ℝ) - 18) +
        (-3 * (Nat.card F : ℝ) ^ 2 + 12 * (Nat.card F : ℝ) - 13) * (finQuadChar F r : ℝ) -
        4 * (finQuadChar F (-r) : ℝ) := by
    exact_mod_cast eight_mul_natCard_primDiophTupleSet_three_eq_expanded hchar hr
  have hq : (Nat.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [primDiophFin_eq_natCard_div]; field_simp; linarith

/-- Over $\mathbb{Z}/p\mathbb{Z}$ for an odd prime $p$ and $r \in \mathbb{Z}$ with $p \nmid r$,
eight times the number of primitive $D(r)$ triples equals
$(p - 2 - (\frac{r}{p}))^3 - (1 + (\frac{-r}{p}))^3$. -/
theorem eight_mul_natCard_primDiophTupleSet_three_zmod_eq
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {r : ℤ} (hr : ¬ (p : ℤ) ∣ r) :
    8 * (Nat.card (primDiophTupleSet 3 (r : ZMod p)) : ℤ) =
      ((p : ℤ) - 2 - legendreSym p r) ^ 3 - (1 + legendreSym p (-r)) ^ 3 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have h := eight_mul_natCard_primDiophTupleSet_three_eq hchar (zmod_intCast_ne_zero_of_not_dvd hr)
  rwa [Nat.card_zmod, finQuadChar_eq_quadraticChar, finQuadChar_eq_quadraticChar,
    ← Int.cast_neg, ← legendreSym_eq_quadraticChar, ← legendreSym_eq_quadraticChar] at h

/-- Exact density $\widetilde{\mathrm{dioph}}_3^r(\mathbb{Z}/p\mathbb{Z})$ of primitive $D(r)$
triples over $\mathbb{Z}/p\mathbb{Z}$ for an odd prime $p$ and $r \in \mathbb{Z}$ with
$p \nmid r$. -/
theorem primDiophFin_zmod_three_eq
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {r : ℤ} (hr : ¬ (p : ℤ) ∣ r) :
    primDiophFin (ZMod p) 3 (r : ZMod p) =
      1 / 8 - (6 + 3 * (legendreSym p r : ℝ)) / (8 * (p : ℝ)) +
        (15 + 12 * (legendreSym p r : ℝ)) / (8 * (p : ℝ) ^ 2) -
        (18 + 13 * (legendreSym p r : ℝ) + 4 * (legendreSym p (-r) : ℝ)) /
          (8 * (p : ℝ) ^ 3) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have h := primDiophFin_three_eq hchar (zmod_intCast_ne_zero_of_not_dvd hr)
  rwa [Nat.card_zmod, finQuadChar_eq_quadraticChar, finQuadChar_eq_quadraticChar,
    ← Int.cast_neg, ← legendreSym_eq_quadraticChar, ← legendreSym_eq_quadraticChar] at h

private theorem eight_mul_natCard_drTriple_mul_ne_zero_eq
    {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2) {r : F} (hr : r ≠ 0) :
    8 * (Nat.card {a : Fin 3 → F | IsDrTuple r a ∧ a 0 * a 1 * a 2 ≠ 0} : ℤ) =
      ((Nat.card F : ℤ) - finQuadChar F r) ^ 3 + (finQuadChar F (-r) - 1) ^ 3 := by
  let _ : Fintype F := Fintype.ofFinite F
  classical
  rw [Nat.card_eq_fintype_card (α := F), finQuadChar_eq_quadraticChar,
    finQuadChar_eq_quadraticChar, natCard_fin3_eq_triple_sum, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  have hpt (a b c : F) :
      8 * (if IsDrTuple r ![a, b, c] ∧ (![a, b, c] : Fin 3 → F) 0 *
            (![a, b, c] : Fin 3 → F) 1 * (![a, b, c] : Fin 3 → F) 2 ≠ 0 then (1 : ℤ) else 0) =
        nzInd a * nzInd b * nzInd c *
          (2 + quadraticChar F (a * b + r) + (-1) * quadraticChar F (a * b + r) ^ 2) *
          (2 + quadraticChar F (b * c + r) + (-1) * quadraticChar F (b * c + r) ^ 2) *
          (2 + quadraticChar F (a * c + r) + (-1) * quadraticChar F (a * c + r) ^ 2) := by
    rw [isDrTuple_three_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, neg_one_mul, ← sub_eq_add_neg, ← indSq_def]
    have hcomm : (IsSquare (a * b + r) ∧ IsSquare (a * c + r) ∧ IsSquare (b * c + r)) ↔
        (IsSquare (a * b + r) ∧ IsSquare (b * c + r) ∧ IsSquare (a * c + r)) := by tauto
    simp only [hcomm]
    rw [ite_and_mul, ← mul_assoc, mul_comm 8, mul_assoc, ← nzInd_mul_three,
      eight_mul_ite_and_three, ← indSq_eq_ite, ← indSq_eq_ite, ← indSq_eq_ite]
    ring
  simp_rw [hpt]
  have h := sum_units_quad_combo hchar hr 2 (-1)
  dsimp only at h; rw [h]; ring

/-- Over a finite field $F$ of odd characteristic, for $r \ne 0$, four times the number of $D(r)$
triples $(a_0, a_1, a_2) \in F^3$ satisfying $(a_0 a_1 + r)(a_1 a_2 + r)(a_0 a_2 + r) = 0$ and
$a_0 a_1 a_2 \ne 0$ equals $3 |F|^2 - 6 |F| + 7 - 6(|F| - 1)\chi(r) + 4 \chi(-r)$. -/
theorem four_mul_natCard_drTriple_pairZero_eq
    {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2) {r : F} (hr : r ≠ 0) :
    4 * (Nat.card {a : Fin 3 → F | IsDrTuple r a ∧
        (a 0 * a 1 + r) * (a 1 * a 2 + r) * (a 0 * a 2 + r) = 0 ∧
        a 0 * a 1 * a 2 ≠ 0} : ℤ) =
      3 * (Nat.card F : ℤ) ^ 2 - 6 * (Nat.card F : ℤ) + 7 -
        6 * ((Nat.card F : ℤ) - 1) * finQuadChar F r + 4 * finQuadChar F (-r) := by
  have hpart : (Nat.card {a : Fin 3 → F | IsDrTuple r a ∧ a 0 * a 1 * a 2 ≠ 0} : ℤ) =
      (Nat.card (primDiophTupleSet 3 r) : ℤ) +
        (Nat.card {a : Fin 3 → F | IsDrTuple r a ∧
          (a 0 * a 1 + r) * (a 1 * a 2 + r) * (a 0 * a 2 + r) = 0 ∧
          a 0 * a 1 * a 2 ≠ 0} : ℤ) := by
    let _ : Fintype F := Fintype.ofFinite F
    classical
    rw [primDiophTupleSet_def, natCard_fin3_eq_triple_sum, natCard_fin3_eq_triple_sum,
      natCard_fin3_eq_triple_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [isPrimDrTuple_three_field_iff, isDrTuple_three_iff, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_eq_zero]
    by_cases hnz : a * b * c = 0
    · simp [hnz]
    · by_cases hdr : IsSquare (a * b + r) ∧ IsSquare (a * c + r) ∧ IsSquare (b * c + r)
      · rcases hdr with ⟨h1, h2, h3⟩
        by_cases hpz : (a * b + r = 0 ∨ b * c + r = 0) ∨ a * c + r = 0
        · have hnp : ¬(a * b + r ≠ 0 ∧ b * c + r ≠ 0 ∧ a * c + r ≠ 0) := by tauto
          simp [hnz, h1, h2, h3, hpz, hnp]
        · have hp : a * b + r ≠ 0 ∧ b * c + r ≠ 0 ∧ a * c + r ≠ 0 := by tauto
          simp [hnz, h1, h2, h3, hp]
      · have hnp : ¬((a * b + r ≠ 0 ∧ IsSquare (a * b + r)) ∧
            (b * c + r ≠ 0 ∧ IsSquare (b * c + r)) ∧
            (a * c + r ≠ 0 ∧ IsSquare (a * c + r))) := by tauto
        simp [hdr, hnp]
  have hnz := eight_mul_natCard_drTriple_mul_ne_zero_eq hchar hr
  have hpr := eight_mul_natCard_primDiophTupleSet_three_eq hchar hr
  have hsub : 8 * (Nat.card {a : Fin 3 → F | IsDrTuple r a ∧
      (a 0 * a 1 + r) * (a 1 * a 2 + r) * (a 0 * a 2 + r) = 0 ∧ a 0 * a 1 * a 2 ≠ 0} : ℤ) =
      (((Nat.card F : ℤ) - finQuadChar F r) ^ 3 + (finQuadChar F (-r) - 1) ^ 3) -
        (((Nat.card F : ℤ) - 2 - finQuadChar F r) ^ 3 - (1 + finQuadChar F (-r)) ^ 3) := by linarith
  have hdiff : 8 * (Nat.card {a : Fin 3 → F | IsDrTuple r a ∧
      (a 0 * a 1 + r) * (a 1 * a 2 + r) * (a 0 * a 2 + r) = 0 ∧ a 0 * a 1 * a 2 ≠ 0} : ℤ) =
      2 * (3 * (Nat.card F : ℤ) ^ 2 - 6 * (Nat.card F : ℤ) + 7 -
        6 * ((Nat.card F : ℤ) - 1) * finQuadChar F r + 4 * finQuadChar F (-r)) := by
    rw [hsub]
    rcases finQuadChar_dichotomy hr with h1 | h1 <;>
      rcases finQuadChar_dichotomy (neg_ne_zero.mpr hr) with h2 | h2 <;> rw [h1, h2] <;> ring
  linarith

/-- Real-cast cardinality of $D(r)$ triples $(a_0, a_1, a_2) \in F^3$ with
$(a_0 a_1 + r)(a_1 a_2 + r)(a_0 a_2 + r) = 0$ and $a_0 a_1 a_2 \ne 0$ over a finite field $F$ of
odd characteristic for $r \ne 0$. -/
theorem real_natCard_drTriple_pairZero_eq
    {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2) {r : F} (hr : r ≠ 0) :
    (Nat.card {a : Fin 3 → F | IsDrTuple r a ∧
        (a 0 * a 1 + r) * (a 1 * a 2 + r) * (a 0 * a 2 + r) = 0 ∧
        a 0 * a 1 * a 2 ≠ 0} : ℝ) =
      (3 * (Nat.card F : ℝ) ^ 2 - 6 * (Nat.card F : ℝ) + 7) / 4 -
        (3 * (Nat.card F : ℝ) - 3) / 2 * (finQuadChar F r : ℝ) + (finQuadChar F (-r) : ℝ) := by
  have h4 : (4 : ℝ) * (Nat.card {a : Fin 3 → F | IsDrTuple r a ∧
      (a 0 * a 1 + r) * (a 1 * a 2 + r) * (a 0 * a 2 + r) = 0 ∧ a 0 * a 1 * a 2 ≠ 0} : ℝ) =
      3 * (Nat.card F : ℝ) ^ 2 - 6 * (Nat.card F : ℝ) + 7 -
        6 * ((Nat.card F : ℝ) - 1) * (finQuadChar F r : ℝ) + 4 * (finQuadChar F (-r) : ℝ) := by
    exact_mod_cast four_mul_natCard_drTriple_pairZero_eq hchar hr
  linarith

/-- Over $\mathbb{Z}/p\mathbb{Z}$ for an odd prime $p$ and $r \in \mathbb{Z}$ with $p \nmid r$,
four times the number of $D(r)$ triples satisfying $(a_0 a_1 + r)(a_1 a_2 + r)(a_0 a_2 + r) = 0$
and $a_0 a_1 a_2 \ne 0$ equals
$3 p^2 - 6 p + 7 - 6(p - 1)(\frac{r}{p}) + 4(\frac{-r}{p})$. -/
theorem four_mul_natCard_drTriple_zmod_pairZero_eq
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {r : ℤ} (hr : ¬ (p : ℤ) ∣ r) :
    4 * (Nat.card {a : Fin 3 → ZMod p | IsDrTuple (r : ZMod p) a ∧
        (a 0 * a 1 + (r : ZMod p)) * (a 1 * a 2 + (r : ZMod p)) *
          (a 0 * a 2 + (r : ZMod p)) = 0 ∧ a 0 * a 1 * a 2 ≠ 0} : ℤ) =
      3 * (p : ℤ) ^ 2 - 6 * (p : ℤ) + 7 -
        6 * ((p : ℤ) - 1) * legendreSym p r + 4 * legendreSym p (-r) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have h := four_mul_natCard_drTriple_pairZero_eq hchar (zmod_intCast_ne_zero_of_not_dvd hr)
  rwa [Nat.card_zmod, finQuadChar_eq_quadraticChar, finQuadChar_eq_quadraticChar,
    ← Int.cast_neg, ← legendreSym_eq_quadraticChar, ← legendreSym_eq_quadraticChar] at h

/-- Real-cast cardinality of $D(r)$ triples over $\mathbb{Z}/p\mathbb{Z}$ satisfying
$(a_0 a_1 + r)(a_1 a_2 + r)(a_0 a_2 + r) = 0$ and $a_0 a_1 a_2 \ne 0$ for an odd prime $p$ and
$r \in \mathbb{Z}$ with $p \nmid r$. -/
theorem real_natCard_drTriple_zmod_pairZero_eq
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {r : ℤ} (hr : ¬ (p : ℤ) ∣ r) :
    (Nat.card {a : Fin 3 → ZMod p | IsDrTuple (r : ZMod p) a ∧
        (a 0 * a 1 + (r : ZMod p)) * (a 1 * a 2 + (r : ZMod p)) *
          (a 0 * a 2 + (r : ZMod p)) = 0 ∧ a 0 * a 1 * a 2 ≠ 0} : ℝ) =
      (3 * (p : ℝ) ^ 2 - 6 * (p : ℝ) + 7) / 4 -
        (3 * (p : ℝ) - 3) / 2 * (legendreSym p r : ℝ) + (legendreSym p (-r) : ℝ) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have h := real_natCard_drTriple_pairZero_eq hchar (zmod_intCast_ne_zero_of_not_dvd hr)
  rwa [Nat.card_zmod, finQuadChar_eq_quadraticChar, finQuadChar_eq_quadraticChar,
    ← Int.cast_neg, ← legendreSym_eq_quadraticChar, ← legendreSym_eq_quadraticChar] at h

/-! ### Full $D(r)$ Triple Count and Density over $\mathbb{F}_q$ and $\mathbb{Z}/p\mathbb{Z}$ -/

/-- Over a finite field $F$ of odd characteristic, for $r \ne 0$, eight times the total number of
$D(r)$ triples equals $|F|^3 + (6 + 3\chi(r)) |F|^2 + 3 |F| + (4\chi(-r) - 6 - 3\chi(r))$. -/
theorem eight_mul_natCard_diophTupleSet_three_eq
    {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2) {r : F} (hr : r ≠ 0) :
    8 * (Nat.card (diophTupleSet 3 r) : ℤ) =
      (Nat.card F : ℤ) ^ 3 + (6 + 3 * finQuadChar F r) * (Nat.card F : ℤ) ^ 2 +
        3 * (Nat.card F : ℤ) + (4 * finQuadChar F (-r) - 6 - 3 * finQuadChar F r) := by
  have hpart : (Nat.card (diophTupleSet 3 r) : ℤ) =
      (Nat.card {a : Fin 3 → F | IsDrTuple r a ∧ a 0 * a 1 * a 2 = 0} : ℤ) +
        (Nat.card {a : Fin 3 → F | IsDrTuple r a ∧ a 0 * a 1 * a 2 ≠ 0} : ℤ) := by
    let _ : Fintype F := Fintype.ofFinite F
    classical
    rw [diophTupleSet_def, natCard_fin3_eq_triple_sum, natCard_fin3_eq_triple_sum,
      natCard_fin3_eq_triple_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    by_cases hdr : IsDrTuple r ![a, b, c] <;> by_cases h0 : a * b * c = 0 <;> simp [hdr, h0]
  have hz := four_mul_natCard_drTriple_mul_eq_zero hchar hr
  have hnz := eight_mul_natCard_drTriple_mul_ne_zero_eq hchar hr
  have hsum : 8 * (Nat.card (diophTupleSet 3 r) : ℤ) =
      2 * ((1 + finQuadChar F r) * (3 * (Nat.card F : ℤ) ^ 2 - 1)) +
        (((Nat.card F : ℤ) - finQuadChar F r) ^ 3 + (finQuadChar F (-r) - 1) ^ 3) := by linarith
  rw [hsum]
  rcases finQuadChar_dichotomy hr with h1 | h1 <;>
    rcases finQuadChar_dichotomy (neg_ne_zero.mpr hr) with h2 | h2 <;> rw [h1, h2] <;> ring

/-- Exact counting density $\mathrm{dioph}_3^r(F)$ of $D(r)$ triples over a finite field $F$ of
odd characteristic for $r \ne 0$. -/
theorem diophFin_three_eq
    {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2) {r : F} (hr : r ≠ 0) :
    diophFin F 3 r =
      1 / 8 + (6 + 3 * (finQuadChar F r : ℝ)) / (8 * (Nat.card F : ℝ)) +
        3 / (8 * (Nat.card F : ℝ) ^ 2) +
        (4 * (finQuadChar F (-r) : ℝ) - 6 - 3 * (finQuadChar F r : ℝ)) /
          (8 * (Nat.card F : ℝ) ^ 3) := by
  have h8 : (8 : ℝ) * (Nat.card (diophTupleSet 3 r) : ℝ) =
      (Nat.card F : ℝ) ^ 3 + (6 + 3 * (finQuadChar F r : ℝ)) * (Nat.card F : ℝ) ^ 2 +
        3 * (Nat.card F : ℝ) +
        (4 * (finQuadChar F (-r) : ℝ) - 6 - 3 * (finQuadChar F r : ℝ)) := by
    exact_mod_cast eight_mul_natCard_diophTupleSet_three_eq hchar hr
  have hq : (Nat.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [diophFin_eq_natCard_div]; field_simp; linarith

/-- Over $\mathbb{Z}/p\mathbb{Z}$ for an odd prime $p$ and $r \in \mathbb{Z}$ with $p \nmid r$,
eight times the number of $D(r)$ triples equals
$p^3 + (6 + 3(\frac{r}{p})) p^2 + 3 p + (4(\frac{-r}{p}) - 6 - 3(\frac{r}{p}))$. -/
theorem eight_mul_natCard_diophTupleSet_three_zmod_eq
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {r : ℤ} (hr : ¬ (p : ℤ) ∣ r) :
    8 * (Nat.card (diophTupleSet 3 (r : ZMod p)) : ℤ) =
      (p : ℤ) ^ 3 + (6 + 3 * legendreSym p r) * (p : ℤ) ^ 2 +
        3 * (p : ℤ) + (4 * legendreSym p (-r) - 6 - 3 * legendreSym p r) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have h := eight_mul_natCard_diophTupleSet_three_eq hchar (zmod_intCast_ne_zero_of_not_dvd hr)
  rwa [Nat.card_zmod, finQuadChar_eq_quadraticChar, finQuadChar_eq_quadraticChar,
    ← Int.cast_neg, ← legendreSym_eq_quadraticChar, ← legendreSym_eq_quadraticChar] at h

/-- Exact counting density $\mathrm{dioph}_3^r(\mathbb{Z}/p\mathbb{Z})$ of $D(r)$ triples over
$\mathbb{Z}/p\mathbb{Z}$ for an odd prime $p$ and $r \in \mathbb{Z}$ with $p \nmid r$. -/
theorem diophFin_zmod_three_eq
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {r : ℤ} (hr : ¬ (p : ℤ) ∣ r) :
    diophFin (ZMod p) 3 (r : ZMod p) =
      1 / 8 + (6 + 3 * (legendreSym p r : ℝ)) / (8 * (p : ℝ)) +
        3 / (8 * (p : ℝ) ^ 2) +
        (4 * (legendreSym p (-r) : ℝ) - 6 - 3 * (legendreSym p r : ℝ)) /
          (8 * (p : ℝ) ^ 3) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have h := diophFin_three_eq hchar (zmod_intCast_ne_zero_of_not_dvd hr)
  rwa [Nat.card_zmod, finQuadChar_eq_quadraticChar, finQuadChar_eq_quadraticChar,
    ← Int.cast_neg, ← legendreSym_eq_quadraticChar, ← legendreSym_eq_quadraticChar] at h

/-! ### Counterexamples on $\mathbb{Z}/3\mathbb{Z}$ at $r = 1$ and $r = 2$ -/

private theorem legendreSym_three_vals :
    legendreSym 3 1 = 1 ∧ legendreSym 3 (-1) = -1 ∧
      legendreSym 3 2 = -1 ∧ legendreSym 3 (-2) = 1 :=
  ⟨legendreSym.at_one 3, (@legendreSym.eq_neg_one_iff 3 _ (-1)).mpr (by decide),
    (@legendreSym.eq_neg_one_iff 3 _ 2).mpr (by decide),
    (legendreSym.eq_one_iff 3 (by decide)).mpr ⟨1, by decide⟩⟩

/-- Over $\mathbb{Z}/3\mathbb{Z}$ at $r = 1$, there are $0$ triples $(a_0, a_1, a_2) \in
\mathrm{Dioph}_3^1(\mathbb{Z}/3\mathbb{Z})$ with
$(a_0 a_1 + 1)(a_1 a_2 + 1)(a_0 a_2 + 1) = 0$ and $a_0 a_1 a_2 \ne 0$, whereas the unamended
formula evaluates to $15 / 4$. -/
theorem real_natCard_drTriple_zmod_three_one_pairZero_ne_printed :
    Nat.card {a : Fin 3 → ZMod 3 | IsDrTuple (1 : ZMod 3) a ∧
        (a 0 * a 1 + 1) * (a 1 * a 2 + 1) * (a 0 * a 2 + 1) = 0 ∧ a 0 * a 1 * a 2 ≠ 0} = 0 ∧
      ((3 * (3 : ℝ) ^ 2 + 3 * (3 : ℝ) + 4) / 4 - (3 * (3 : ℝ) + 3) / 4 * (legendreSym 3 1 : ℝ) +
          13 / 4 * (legendreSym 3 (-1) : ℝ)) = 15 / 4 ∧
      (Nat.card {a : Fin 3 → ZMod 3 | IsDrTuple (1 : ZMod 3) a ∧
          (a 0 * a 1 + 1) * (a 1 * a 2 + 1) * (a 0 * a 2 + 1) = 0 ∧ a 0 * a 1 * a 2 ≠ 0} : ℝ) ≠
        (3 * (3 : ℝ) ^ 2 + 3 * (3 : ℝ) + 4) / 4 - (3 * (3 : ℝ) + 3) / 4 * (legendreSym 3 1 : ℝ) +
          13 / 4 * (legendreSym 3 (-1) : ℝ) := by
  obtain ⟨hl1, hln1, _, _⟩ := legendreSym_three_vals
  have h4 := four_mul_natCard_drTriple_zmod_pairZero_eq (p := 3) (by decide) (r := 1) (by omega)
  simp only [Int.cast_one] at h4; rw [hl1, hln1] at h4
  have hc : Nat.card {a : Fin 3 → ZMod 3 | IsDrTuple (1 : ZMod 3) a ∧
      (a 0 * a 1 + 1) * (a 1 * a 2 + 1) * (a 0 * a 2 + 1) = 0 ∧ a 0 * a 1 * a 2 ≠ 0} = 0 := by
    omega
  exact ⟨hc, by rw [hl1, hln1]; norm_num, by rw [hc, hl1, hln1]; norm_num⟩

/-- Over $\mathbb{Z}/3\mathbb{Z}$ at $r = 1$, $\mathrm{dioph}_3^1(\mathbb{Z}/3\mathbb{Z}) =
13 / 27$, whereas the unamended formula evaluates to $67 / 108$. -/
theorem diophFin_zmod_three_one_ne_printed :
    diophFin (ZMod 3) 3 1 = 13 / 27 ∧
      (1 / 8 + (6 + 3 * (legendreSym 3 1 : ℝ)) / (8 * (3 : ℝ)) +
          (21 + 6 * (legendreSym 3 1 : ℝ)) / (8 * (3 : ℝ) ^ 2) +
          (24 * (legendreSym 3 (-1) : ℝ) - 10 - 21 * (legendreSym 3 1 : ℝ)) /
            (8 * (3 : ℝ) ^ 3)) = 67 / 108 ∧
      diophFin (ZMod 3) 3 1 ≠
        1 / 8 + (6 + 3 * (legendreSym 3 1 : ℝ)) / (8 * (3 : ℝ)) +
          (21 + 6 * (legendreSym 3 1 : ℝ)) / (8 * (3 : ℝ) ^ 2) +
          (24 * (legendreSym 3 (-1) : ℝ) - 10 - 21 * (legendreSym 3 1 : ℝ)) /
            (8 * (3 : ℝ) ^ 3) := by
  obtain ⟨hl1, hln1, _, _⟩ := legendreSym_three_vals
  have hd := diophFin_zmod_three_eq (p := 3) (by decide) (r := 1) (by omega)
  simp only [Int.cast_one] at hd; rw [hl1, hln1] at hd
  have hd' : diophFin (ZMod 3) 3 1 = 13 / 27 := by linarith
  exact ⟨hd', by rw [hl1, hln1]; norm_num, by rw [hd', hl1, hln1]; norm_num⟩

/-- Over $\mathbb{Z}/3\mathbb{Z}$ at $r = 2$,
$\widetilde{\mathrm{dioph}}_3^2(\mathbb{Z}/3\mathbb{Z}) = 0$, whereas the unamended formula
evaluates to $1 / 54$. -/
theorem primDiophFin_zmod_three_two_ne_printed :
    primDiophFin (ZMod 3) 3 2 = 0 ∧
      (1 / 8 - (6 + 3 * (legendreSym 3 2 : ℝ)) / (8 * (3 : ℝ)) +
          (15 + 12 * (legendreSym 3 2 : ℝ)) / (8 * (3 : ℝ) ^ 2) -
          (16 + 13 * (legendreSym 3 2 : ℝ) + 2 * (legendreSym 3 (-2) : ℝ)) / (8 * (3 : ℝ) ^ 3)) =
        1 / 54 ∧
      primDiophFin (ZMod 3) 3 2 ≠
        1 / 8 - (6 + 3 * (legendreSym 3 2 : ℝ)) / (8 * (3 : ℝ)) +
          (15 + 12 * (legendreSym 3 2 : ℝ)) / (8 * (3 : ℝ) ^ 2) -
          (16 + 13 * (legendreSym 3 2 : ℝ) + 2 * (legendreSym 3 (-2) : ℝ)) /
            (8 * (3 : ℝ) ^ 3) := by
  obtain ⟨_, _, hl2, hln2⟩ := legendreSym_three_vals
  have hp := primDiophFin_zmod_three_eq (p := 3) (by decide) (r := 2) (by omega)
  simp only [Int.cast_ofNat] at hp; rw [hl2, hln2] at hp
  have hp' : primDiophFin (ZMod 3) 3 2 = 0 := by linarith
  exact ⟨hp', by rw [hl2, hln2]; norm_num, by rw [hp', hl2, hln2]; norm_num⟩

/-- Over $\mathbb{Z}/3\mathbb{Z}$ at $r = 2$, there are $8$ triples $(a_0, a_1, a_2) \in
\mathrm{Dioph}_3^2(\mathbb{Z}/3\mathbb{Z})$ with
$(a_0 a_1 + 2)(a_1 a_2 + 2)(a_0 a_2 + 2) = 0$ and $a_0 a_1 a_2 \ne 0$, whereas the unamended
formula evaluates to $65 / 4$. -/
theorem real_natCard_drTriple_zmod_three_two_pairZero_ne_printed :
    Nat.card {a : Fin 3 → ZMod 3 | IsDrTuple (2 : ZMod 3) a ∧
        (a 0 * a 1 + 2) * (a 1 * a 2 + 2) * (a 0 * a 2 + 2) = 0 ∧
        a 0 * a 1 * a 2 ≠ 0} = 8 ∧
      ((3 * (3 : ℝ) ^ 2 + 3 * (3 : ℝ) + 4) / 4 -
          (3 * (3 : ℝ) + 3) / 4 * (legendreSym 3 2 : ℝ) +
          13 / 4 * (legendreSym 3 (-2) : ℝ)) = 65 / 4 ∧
      (Nat.card {a : Fin 3 → ZMod 3 | IsDrTuple (2 : ZMod 3) a ∧
          (a 0 * a 1 + 2) * (a 1 * a 2 + 2) * (a 0 * a 2 + 2) = 0 ∧
          a 0 * a 1 * a 2 ≠ 0} : ℝ) ≠
        (3 * (3 : ℝ) ^ 2 + 3 * (3 : ℝ) + 4) / 4 -
          (3 * (3 : ℝ) + 3) / 4 * (legendreSym 3 2 : ℝ) +
          13 / 4 * (legendreSym 3 (-2) : ℝ) := by
  obtain ⟨_, _, hl2, hln2⟩ := legendreSym_three_vals
  have h4 := four_mul_natCard_drTriple_zmod_pairZero_eq (p := 3) (by decide) (r := 2) (by omega)
  simp only [Int.cast_ofNat] at h4
  rw [hl2, hln2] at h4
  have hc : Nat.card {a : Fin 3 → ZMod 3 | IsDrTuple (2 : ZMod 3) a ∧
      (a 0 * a 1 + 2) * (a 1 * a 2 + 2) * (a 0 * a 2 + 2) = 0 ∧
      a 0 * a 1 * a 2 ≠ 0} = 8 := by omega
  refine ⟨hc, by rw [hl2, hln2]; norm_num, by rw [hc, hl2, hln2]; norm_num⟩

/-- Over $\mathbb{Z}/3\mathbb{Z}$ at $r = 2$, $\mathrm{dioph}_3^2(\mathbb{Z}/3\mathbb{Z}) =
8 / 27$, whereas the unamended formula evaluates to $67 / 108$. -/
theorem diophFin_zmod_three_two_ne_printed :
    diophFin (ZMod 3) 3 2 = 8 / 27 ∧
      (1 / 8 + (6 + 3 * (legendreSym 3 2 : ℝ)) / (8 * (3 : ℝ)) +
          (21 + 6 * (legendreSym 3 2 : ℝ)) / (8 * (3 : ℝ) ^ 2) +
          (24 * (legendreSym 3 (-2) : ℝ) - 10 - 21 * (legendreSym 3 2 : ℝ)) /
            (8 * (3 : ℝ) ^ 3)) = 67 / 108 ∧
      diophFin (ZMod 3) 3 2 ≠
        1 / 8 + (6 + 3 * (legendreSym 3 2 : ℝ)) / (8 * (3 : ℝ)) +
          (21 + 6 * (legendreSym 3 2 : ℝ)) / (8 * (3 : ℝ) ^ 2) +
          (24 * (legendreSym 3 (-2) : ℝ) - 10 - 21 * (legendreSym 3 2 : ℝ)) /
            (8 * (3 : ℝ) ^ 3) := by
  obtain ⟨_, _, hl2, hln2⟩ := legendreSym_three_vals
  have hd := diophFin_zmod_three_eq (p := 3) (by decide) (r := 2) (by omega)
  simp only [Int.cast_ofNat] at hd
  rw [hl2, hln2] at hd
  have hd' : diophFin (ZMod 3) 3 2 = 8 / 27 := by linarith
  refine ⟨hd', by rw [hl2, hln2]; norm_num, by rw [hd', hl2, hln2]; norm_num⟩

/-! ### Uniform Error Bounds, $O(1/p)$ Asymptotics, and $r = 0$ Counterexamples -/

private theorem ringChar_ge_three_and_le_natCard {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) :
    3 ≤ ringChar F ∧ ringChar F ≤ Nat.card F := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨n, _, hn⟩ := FiniteField.card F (ringChar F)
  have hcard : Nat.card F = (ringChar F) ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card, hn]
  have hle : ringChar F ≤ Nat.card F := by rw [hcard]; exact Nat.le_self_pow n.ne_zero _
  have hne0 : ringChar F ≠ 0 := fun h0 ↦
    Nat.card_pos.ne' (by rw [hcard, h0, zero_pow n.ne_zero])
  have hne1 : ringChar F ≠ 1 := CharP.ringChar_ne_one
  exact ⟨by omega, hle⟩

/-- Over a finite field $F$ of odd characteristic, for any $r \ne 0$,
$|\mathrm{dioph}_3^r(F) - 1 / 8| \le 3 / |F|$. -/
theorem abs_diophFin_three_sub_one_div_eight_le
    {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2) {r : F} (hr : r ≠ 0) :
    |diophFin F 3 r - 1 / 8| ≤ 3 / (Nat.card F : ℝ) := by
  obtain ⟨h3, hle⟩ := ringChar_ge_three_and_le_natCard hchar
  have hq3 : (3 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast h3.trans hle
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  rw [diophFin_three_eq hchar hr]
  set q : ℝ := (Nat.card F : ℝ)
  have hdiff :
      1 / 8 + (6 + 3 * (finQuadChar F r : ℝ)) / (8 * q) + 3 / (8 * q ^ 2) +
          (4 * (finQuadChar F (-r) : ℝ) - 6 - 3 * (finQuadChar F r : ℝ)) / (8 * q ^ 3) - 1 / 8 =
        ((6 + 3 * (finQuadChar F r : ℝ)) * q ^ 2 + 3 * q +
          (4 * (finQuadChar F (-r) : ℝ) - 6 - 3 * (finQuadChar F r : ℝ))) / (8 * q ^ 3) := by
    field_simp; ring
  rw [hdiff, abs_le]
  have hden_pos : 0 < 8 * q ^ 3 := by positivity
  constructor
  · rw [← neg_div, div_le_div_iff₀ hq_pos hden_pos]
    rcases finQuadChar_dichotomy hr with h1 | h1 <;>
      rcases finQuadChar_dichotomy (neg_ne_zero.mpr hr) with h2 | h2 <;>
      rw [h1, h2] <;> push_cast <;> nlinarith
  · rw [div_le_div_iff₀ hden_pos hq_pos]
    rcases finQuadChar_dichotomy hr with h1 | h1 <;>
      rcases finQuadChar_dichotomy (neg_ne_zero.mpr hr) with h2 | h2 <;>
      rw [h1, h2] <;> push_cast <;> nlinarith

/-- Over the valuation ring $\mathcal{O}_K$ of a nonarchimedean local field $K$ of odd residue
characteristic, for any unit $r \in \mathcal{O}_K^\times$,
$|\mathrm{dioph}_3^r(\mathcal{O}_K) - 1 / 8| \le 9 / |\kappa_K|$. -/
theorem abs_diophLocalRing_three_sub_one_div_eight_le
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (hchar : ringChar 𝓀[K] ≠ 2) {r : 𝒪[K]} (hr : IsUnit r) :
    |diophLocalRing K 3 r - 1 / 8| ≤ 9 / (Nat.card 𝓀[K] : ℝ) := by
  have hred := abs_diophLocalRing_sub_diophFin_le hchar 3 hr
  norm_num at hred
  have hr_res : IsLocalRing.residue 𝒪[K] r ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit r).mpr hr
  have hfin := abs_diophFin_three_sub_one_div_eight_le hchar hr_res
  calc |diophLocalRing K 3 r - 1 / 8|
      ≤ |diophLocalRing K 3 r - diophFin 𝓀[K] 3 (IsLocalRing.residue 𝒪[K] r)| +
          |diophFin 𝓀[K] 3 (IsLocalRing.residue 𝒪[K] r) - 1 / 8| := abs_sub_le _ _ _
    _ ≤ 6 / (Nat.card 𝓀[K] : ℝ) + 3 / (Nat.card 𝓀[K] : ℝ) := add_le_add hred hfin
    _ = 9 / (Nat.card 𝓀[K] : ℝ) := by ring

/-- Residue-characteristic form of the uniform local-ring bound: when
$\mathrm{char}\,\kappa_K \ne 2$ and $r \in \mathcal{O}_K^\times$,
$|\mathrm{dioph}_3^r(\mathcal{O}_K) - 1 / 8| \le 9 / \mathrm{char}\,\kappa_K$. -/
theorem abs_diophLocalRing_three_sub_one_div_eight_le_ringChar
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (hchar : ringChar 𝓀[K] ≠ 2) {r : 𝒪[K]} (hr : IsUnit r) :
    |diophLocalRing K 3 r - 1 / 8| ≤ 9 / (ringChar 𝓀[K] : ℝ) := by
  obtain ⟨h3, hle⟩ := ringChar_ge_three_and_le_natCard hchar
  have hp_pos : (0 : ℝ) < (ringChar 𝓀[K] : ℝ) := by exact_mod_cast (by omega : 0 < ringChar 𝓀[K])
  have hle_real : (ringChar 𝓀[K] : ℝ) ≤ (Nat.card 𝓀[K] : ℝ) := by exact_mod_cast hle
  exact (abs_diophLocalRing_three_sub_one_div_eight_le hchar hr).trans
    (div_le_div_of_nonneg_left (by norm_num) hp_pos hle_real)

/-- For an odd prime $p$ and $r \in \mathbb{Z}_p$ with $\bar r \ne 0 \in \mathbb{Z}/p\mathbb{Z}$,
$|\mathrm{dioph}_3^r(\mathbb{Z}_p) - 1 / 8| \le 9 / p$. -/
theorem abs_diophPadic_three_sub_one_div_eight_le
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {r : ℤ_[p]} (hr : PadicInt.toZMod r ≠ 0) :
    |diophPadic 3 p r - 1 / 8| ≤ 9 / (p : ℝ) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have hred := abs_diophPadic_three_sub_diophFin_le hp hr
  have hfin := abs_diophFin_three_sub_one_div_eight_le hchar hr
  rw [Nat.card_zmod] at hfin
  calc |diophPadic 3 p r - 1 / 8|
      ≤ |diophPadic 3 p r - diophFin (ZMod p) 3 (PadicInt.toZMod r)| +
          |diophFin (ZMod p) 3 (PadicInt.toZMod r) - 1 / 8| := abs_sub_le _ _ _
    _ ≤ 6 / (p : ℝ) + 3 / (p : ℝ) := add_le_add hred hfin
    _ = 9 / (p : ℝ) := by ring

/-- Quantitative $O(1/p)$ bound across all primes $p$ for fixed nonzero $r \in \mathbb{Z}$:
there exists $C \ge 0$ such that $|\mathrm{dioph}_3^r(\mathbb{Z}_p) - 1 / 8| \le C / p$ for every
prime $p$. -/
theorem exists_abs_diophPadic_three_sub_one_div_eight_le {r : ℤ} (hr : r ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime],
      |diophPadic 3 p (r : ℤ_[p]) - 1 / 8| ≤ C / (p : ℝ) := by
  set C : ℝ := max 9 ((max 2 r.natAbs : ℕ) : ℝ)
  refine ⟨C, by positivity, fun p _ ↦ ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  by_cases hle : p ≤ max 2 r.natAbs
  · let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
    have _ := padicHaarMeasure_isProbabilityMeasure p
    have h0 : 0 ≤ diophPadic 3 p (r : ℤ_[p]) := by
      rw [diophPadic_def]; exact diophMeasure_nonneg _ _ _
    have h1 : diophPadic 3 p (r : ℤ_[p]) ≤ 1 := by
      rw [diophPadic_def]; exact diophMeasure_le_one _ _ _
    have habs : |diophPadic 3 p (r : ℤ_[p]) - 1 / 8| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hpC : (p : ℝ) ≤ C := (Nat.cast_le.mpr hle).trans (le_max_right _ _)
    calc |diophPadic 3 p (r : ℤ_[p]) - 1 / 8|
        ≤ 1 := habs
      _ = (p : ℝ) / (p : ℝ) := (div_self hp_pos.ne').symm
      _ ≤ C / (p : ℝ) := div_le_div_of_nonneg_right hpC hp_pos.le
  · push Not at hle
    have hp2 : p ≠ 2 := by have := le_max_left 2 r.natAbs; omega
    have hpr : r.natAbs < p := lt_of_le_of_lt (le_max_right 2 r.natAbs) hle
    have hto : PadicInt.toZMod (r : ℤ_[p]) ≠ 0 := by
      rw [map_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro hdvd
      have hle_abs := Nat.le_of_dvd (Int.natAbs_pos.mpr hr) (Int.natCast_dvd.mp hdvd)
      omega
    exact (abs_diophPadic_three_sub_one_div_eight_le hp2 hto).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hp_pos.le)

/-- For fixed nonzero $r \in \mathbb{Z}$, $\mathrm{dioph}_3^r(\mathbb{Z}_p) - 1 / 8 = O(1 / p)$
along primes $p \to \infty$. -/
theorem isBigO_diophPadic_three_sub_one_div_eight {r : ℤ} (hr : r ≠ 0) :
    (fun p : {p : ℕ // p.Prime} ↦
      let _ : Fact p.1.Prime := ⟨p.2⟩
      diophPadic 3 p.1 (r : ℤ_[p.1]) - 1 / 8) =O[Filter.atTop]
    (fun p : {p : ℕ // p.Prime} ↦ 1 / (p.1 : ℝ)) := by
  obtain ⟨C, _, hC⟩ := exists_abs_diophPadic_three_sub_one_div_eight_le hr
  refine Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun p ↦ ?_)
  let _ : Fact p.1.Prime := ⟨p.2⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg p.1)),
    mul_one_div]
  exact hC p.1

/-- For fixed nonzero $r \in \mathbb{Z}$ and any sequence $K_i$ of nonarchimedean local fields
(in particular characteristic-$0$ local fields) whose residue characteristics
$p_i = \mathrm{char}\,\kappa_{K_i}$ tend to $\infty$,
$\mathrm{dioph}_3^r(\mathcal{O}_{K_i}) - 1 / 8 = O(1 / p_i)$. -/
theorem isBigO_diophLocalRing_three_sub_one_div_eight.{u} {r : ℤ} (hr : r ≠ 0)
    (K : ℕ → Type u) [∀ i, Field (K i)] [∀ i, ValuativeRel (K i)]
    [∀ i, TopologicalSpace (K i)] [∀ i, IsNonarchimedeanLocalField (K i)]
    (hp : Filter.Tendsto (fun i ↦ ringChar 𝓀[K i]) Filter.atTop Filter.atTop) :
    (fun i ↦ diophLocalRing (K i) 3 (r : 𝒪[K i]) - 1 / 8) =O[Filter.atTop]
    (fun i ↦ 1 / (ringChar 𝓀[K i] : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 9 ?_
  filter_upwards [hp.eventually_gt_atTop (max 2 r.natAbs)] with i hi
  have hchar2 : ringChar 𝓀[K i] ≠ 2 := by have := le_max_left 2 r.natAbs; omega
  have hgt : r.natAbs < ringChar 𝓀[K i] := lt_of_le_of_lt (le_max_right 2 r.natAbs) hi
  have hres_ne : IsLocalRing.residue 𝒪[K i] (r : 𝒪[K i]) ≠ 0 := by
    rw [map_intCast]
    intro h0
    have hdvd := (CharP.intCast_eq_zero_iff 𝓀[K i] (ringChar 𝓀[K i]) r).mp h0
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hr) (Int.natCast_dvd.mp hdvd)
    omega
  have hu : IsUnit (r : 𝒪[K i]) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hres_ne
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)), mul_one_div]
  exact abs_diophLocalRing_three_sub_one_div_eight_le_ringChar hchar2 hu

private theorem two_mul_cube_ge_of_ge_seven {x : ℝ} (hx : 7 ≤ x) :
    89 / 2744 ≤ 2 * ((x - 1) / (2 * x)) ^ 3 - 1 / 8 := by
  have hx_pos : 0 < 2 * x := by linarith
  have hbase : (3 / 7 : ℝ) ≤ (x - 1) / (2 * x) := by
    rw [div_le_div_iff₀ (by norm_num) hx_pos]; linarith
  have hpow : (3 / 7 : ℝ) ^ 3 ≤ ((x - 1) / (2 * x)) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hbase 3
  linarith

private theorem false_of_pos_gap_and_inv_bound {y : ℝ} {n : ℕ} {C : ℝ}
    (hy : 89 / 2744 ≤ y) (hn : ⌈32 * max C 0⌉₊ + 1 ≤ n)
    (hb : ‖y‖ ≤ C * ‖(1 : ℝ) / (n : ℝ)‖) : False := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (one_div_nonneg.mpr hn_pos.le)] at hb
  have hlt : (1 / 32 : ℝ) < C * (1 / (n : ℝ)) :=
    lt_of_lt_of_le (by linarith) ((le_abs_self y).trans hb)
  have hmul : (1 / 32 : ℝ) * (n : ℝ) < C * ((1 / (n : ℝ)) * (n : ℝ)) := by
    simpa [mul_assoc] using mul_lt_mul_of_pos_right hlt hn_pos
  rw [one_div_mul_cancel hn_pos.ne', mul_one] at hmul
  have hceil : 32 * max C 0 + 1 ≤ (n : ℝ) := by
    have hle_nat : ((⌈32 * max C 0⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    rw [Nat.cast_add, Nat.cast_one] at hle_nat
    linarith [Nat.le_ceil (32 * max C 0)]
  linarith [le_max_left C 0]

/-- When $r = 0$, $\mathrm{char}\,\kappa_K \ne 2$, and $|\kappa_K| \ge 7$,
$\mathrm{dioph}_3^0(\mathcal{O}_K) - 1 / 8 \ge 89 / 2744$. -/
theorem diophLocalRing_three_zero_sub_one_div_eight_ge
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (hchar : ringChar 𝓀[K] ≠ 2) (hq : 7 ≤ Nat.card 𝓀[K]) :
    89 / 2744 ≤ diophLocalRing K 3 0 - 1 / 8 := by
  have hge := diophLocalRing_zero_ge (K := K) hchar (m := 3) (by decide)
  have hq_real : (7 : ℝ) ≤ (Nat.card 𝓀[K] : ℝ) := by exact_mod_cast hq
  linarith [two_mul_cube_ge_of_ge_seven hq_real]

/-- When $r = 0$ and $p \ge 7$ is prime,
$\mathrm{dioph}_3^0(\mathbb{Z}_p) - 1 / 8 \ge 89 / 2744$. -/
theorem diophPadic_three_zero_sub_one_div_eight_ge
    {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    89 / 2744 ≤ diophPadic 3 p 0 - 1 / 8 := by
  have hge := diophPadic_zero_ge (p := p) (by omega) (m := 3) (by decide)
  have hp_real : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  linarith [two_mul_cube_ge_of_ge_seven hp_real]

/-- Counterexample at $r = 0$: $\mathrm{dioph}_3^0(\mathbb{Z}_p) - 1 / 8$ is not $O(1 / p)$ along
primes $p \to \infty$. -/
theorem not_isBigO_diophPadic_three_zero_sub_one_div_eight :
    ¬ ((fun p : {p : ℕ // p.Prime} ↦
          let _ : Fact p.1.Prime := ⟨p.2⟩
          diophPadic 3 p.1 0 - 1 / 8) =O[Filter.atTop]
        (fun p : {p : ℕ // p.Prime} ↦ 1 / (p.1 : ℝ))) := by
  intro hO
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
  have _ : Nonempty {p : ℕ // p.Prime} := ⟨⟨2, Nat.prime_two⟩⟩
  obtain ⟨p₀, hp₀⟩ := Filter.eventually_atTop.mp hC
  obtain ⟨p₁, hp₁_ge, hp₁_prime⟩ :=
    Nat.exists_infinite_primes (max (max p₀.1 7) (⌈32 * max C 0⌉₊ + 1))
  let _ : Fact p₁.Prime := ⟨hp₁_prime⟩
  have hp₀_le : p₀ ≤ ⟨p₁, hp₁_prime⟩ :=
    (le_max_left p₀.1 7).trans ((le_max_left _ _).trans hp₁_ge)
  have hp7 : 7 ≤ p₁ := (le_max_right p₀.1 7).trans ((le_max_left _ _).trans hp₁_ge)
  exact false_of_pos_gap_and_inv_bound
    (diophPadic_three_zero_sub_one_div_eight_ge (p := p₁) hp7)
    ((le_max_right _ _).trans hp₁_ge) (hp₀ ⟨p₁, hp₁_prime⟩ hp₀_le)

/-- Counterexample at $r = 0$ for any sequence $K_i$ of nonarchimedean local fields (in particular
characteristic-$0$ local fields) with $\mathrm{char}\,\kappa_{K_i} \to \infty$:
$\mathrm{dioph}_3^0(\mathcal{O}_{K_i}) - 1 / 8$ is not $O(1 / \mathrm{char}\,\kappa_{K_i})$. -/
theorem not_isBigO_diophLocalRing_three_zero_sub_one_div_eight.{u}
    (K : ℕ → Type u) [∀ i, Field (K i)] [∀ i, ValuativeRel (K i)]
    [∀ i, TopologicalSpace (K i)] [∀ i, IsNonarchimedeanLocalField (K i)]
    (hp : Filter.Tendsto (fun i ↦ ringChar 𝓀[K i]) Filter.atTop Filter.atTop) :
    ¬ ((fun i ↦ diophLocalRing (K i) 3 0 - 1 / 8) =O[Filter.atTop]
        (fun i ↦ 1 / (ringChar 𝓀[K i] : ℝ))) := by
  intro hO
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
  obtain ⟨i, hbound, hgt⟩ := (hC.and (hp.eventually_gt_atTop (max 7 (⌈32 * max C 0⌉₊ + 1)))).exists
  have hp7 : 7 ≤ ringChar 𝓀[K i] := (le_max_left _ _).trans hgt.le
  have hchar2 : ringChar 𝓀[K i] ≠ 2 := by omega
  obtain ⟨_, hle_q⟩ := ringChar_ge_three_and_le_natCard (F := 𝓀[K i]) hchar2
  exact false_of_pos_gap_and_inv_bound
    (diophLocalRing_three_zero_sub_one_div_eight_ge (K := K i) hchar2 (hp7.trans hle_q))
    ((le_max_right _ _).trans hgt.le) hbound

/-- Explicit counterexample at $r = 0$ on the genuine sequence $K_i = \mathbb{Q}_{p_i}$ where
$p_i$ is the $i$-th prime (`Nat.nth Nat.Prime i`). -/
theorem not_isBigO_diophLocalRing_nthPrime_three_zero :
    ¬ ((fun i : ℕ ↦
          let _ : Fact (Nat.nth Nat.Prime i).Prime :=
            ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i⟩
          diophLocalRing ℚ_[Nat.nth Nat.Prime i] 3 0 - 1 / 8) =O[Filter.atTop]
        (fun i : ℕ ↦
          let _ : Fact (Nat.nth Nat.Prime i).Prime :=
            ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i⟩
          1 / (ringChar 𝓀[ℚ_[Nat.nth Nat.Prime i]] : ℝ))) := by
  let _ : ∀ i : ℕ, Fact (Nat.nth Nat.Prime i).Prime :=
    fun i ↦ ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i⟩
  have htend : Filter.Tendsto
      (fun i : ℕ ↦ ringChar 𝓀[ℚ_[Nat.nth Nat.Prime i]]) Filter.atTop Filter.atTop := by
    simp_rw [ringChar_residueField_padic]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  exact not_isBigO_diophLocalRing_three_zero_sub_one_div_eight
    (fun i ↦ ℚ_[Nat.nth Nat.Prime i]) htend

end Papers.arxiv_1902_09048

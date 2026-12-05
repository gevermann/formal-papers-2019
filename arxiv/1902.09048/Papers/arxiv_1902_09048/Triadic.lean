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

public import Papers.arxiv_1902_09048.PairsAndTriadic
public import TauCeti.NumberTheory.LocalField.TotallyRamified
public import TauCeti.NumberTheory.LocalField.WorkedExamples.TriadicSqrtThree

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Ring.Compact
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Triadic $D(r)$ $m$-Tuples over $\mathbb{Z}_3$ and Totally Ramified Extensions

This module formalizes §4 (Lemma 4.2 and Theorem 4.1) and §7 (Theorem 7.2) of
`arXiv:1902.09048` (`arXiv:1902.09048v1`), computing the exact product Haar measure
$\mathrm{dioph}_m^r(\mathcal{O}_K)$ for all $m \ge 2$ whenever $|\kappa_K| = 3$ and $\chi(r) = 1$,
specializing to $\mathbb{Z}_3$, arbitrary finite totally ramified extensions $K / \mathbb{Q}_3$,
and the concrete quadratic extension $\mathbb{Q}_3(\sqrt{3})$, and exhibiting explicit
counterexamples at $(m, r) = (2, 1)$ to the printed formula in Theorems 4.1 and 7.2, under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_1902_09048.exists_residue_eq_zero_of_isDrTuple_three_of_natCard_eq_three`,
  `Papers.arxiv_1902_09048.exists_toZMod_eq_zero_of_isDrTuple_three`: Lemma 4.2 showing that
  every $D(r)$ triple over $\mathcal{O}_K$ (when $|\kappa_K| = 3$ and $\chi(r) = 1$) or
  $\mathbb{Z}_3$ (when $(r / 3) = 1$) has at least one coordinate in the maximal ideal.
* `Papers.arxiv_1902_09048.diophLocalRing_of_natCard_eq_three`,
  `Papers.arxiv_1902_09048.diophPadic_three_of_quadraticChar_eq_one`,
  `Papers.arxiv_1902_09048.diophLocalRing_totallyRamified_padicThree`,
  `Papers.arxiv_1902_09048.diophLocalRing_triadicSqrtThree_one`: repaired exact formula
  $\mathrm{dioph}_m^r = (m^2 + 15m + 8) / (8 \cdot 3^m)$ for $m \ge 2$ and $\chi(r) = 1$.
* `Papers.arxiv_1902_09048.diophPadic_two_three_one_ne_printed`,
  `Papers.arxiv_1902_09048.diophLocalRing_triadicSqrtThree_two_one_ne_printed`: explicit
  disproofs at $m = 2, r = 1$ where $\mathrm{dioph}_2^1 = 7 / 12 \ne 91 / 162$.

## Source correspondence

* §4, Lemma 4.2 (`main.tex` lines 442–448):
  `exists_residue_eq_zero_of_isDrTuple_three_of_natCard_eq_three`,
  `exists_toZMod_eq_zero_of_isDrTuple_three`.
* §4, Theorem 4.1 (`main.tex` lines 431–484) and §7, Theorem 7.2 (`main.tex` lines 760–766):
  `diophLocalRing_of_natCard_eq_three`, `diophPadic_three_of_quadraticChar_eq_one`,
  `diophLocalRing_totallyRamified_padicThree`, `diophLocalRing_triadicSqrtThree_one`.

## Formalization notes

* In `arXiv:1902.09048v1` §4 Theorem 4.1 (`main.tex` lines 434, 470–483) and §7 Theorem 7.2
  (`main.tex` line 764), Case 3a omitted the probability factor $3^{-2}$ for the two nonzero
  residues modulo $3$ when multiplying $\sum_{k=1}^\infty \mu(A_{2k}) = 1/36$ by $3^{-(m-2)}$ and
  summed over ordered pairs $m(m-1)$ rather than unordered pairs $\binom{m}{2} = m(m-1)/2$,
  giving $\frac{m(m-1)}{36 \cdot 3^m}$ instead of $\frac{m(m-1)}{8 \cdot 3^m}$ and hence
  $\frac{m^2 + 71m + 36}{36 \cdot 3^m}$ instead of $\frac{m^2 + 15m + 8}{8 \cdot 3^m}$. At
  $m = 2, r = 1$,
  $\mathrm{dioph}_2^1(\mathbb{Z}_3) = \mathrm{dioph}_2^1(\mathcal{O}_{\mathbb{Q}_3(\sqrt{3})}) =
  7/12 \ne 91/162$.
-/

public section

open MeasureTheory ValuativeRel IsNonarchimedeanLocalField
open scoped ENNReal BigOperators

namespace Papers.arxiv_1902_09048

/-! ### Section 4, Lemma 4.2: Three-Element Field Helpers and Triple Vanishing -/

/-- Any field `k` with `Nat.card k = 3` has `ringChar k = 3`. -/
private theorem ringChar_eq_three_of_natCard_eq_three
    {k : Type*} [Field k] (hk : Nat.card k = 3) :
    ringChar k = 3 := by
  have _ : Finite k := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype k := Fintype.ofFinite k
  have hcard : Fintype.card k = 3 := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨n, _, hn⟩ := FiniteField.card k (ringChar k)
  rw [hcard] at hn
  have hdvd : ringChar k ∣ 3 := by rw [hn]; exact dvd_pow_self _ n.ne_zero
  exact (Nat.prime_three.eq_one_or_self_of_dvd _ hdvd).resolve_left CharP.ringChar_ne_one

/-- In a field `k` with `Nat.card k = 3`, `-1 ≠ 1`. -/
private theorem neg_one_ne_one_of_natCard_eq_three {k : Type*} [Field k] (hk : Nat.card k = 3) :
    (-1 : k) ≠ 1 := by
  have hchar := ringChar_eq_three_of_natCard_eq_three hk
  have _ : CharP k 3 := hchar ▸ ringChar.charP k
  intro h
  have h2 : ((2 : ℕ) : k) = 0 := by
    norm_num
    linear_combination -h
  have hdvd : 3 ∣ 2 := (CharP.cast_eq_zero_iff k 3 2).mp h2
  omega

/-- Every element of a field `k` with `Nat.card k = 3` equals `0`, `1`, or `-1`. -/
private theorem natCard_eq_three_elem_eq {k : Type*} [Field k] (hk : Nat.card k = 3) (x : k) :
    x = 0 ∨ x = 1 ∨ x = -1 := by
  have _ : Finite k := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype k := Fintype.ofFinite k
  classical
  have hne : (-1 : k) ≠ 1 := neg_one_ne_one_of_natCard_eq_three hk
  let S : Finset k := {0, 1, -1}
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hne.symm]
    simp [zero_ne_one, eq_comm]
  have huniv : S = Finset.univ := Finset.eq_univ_of_card S (by
    rw [hScard, ← Nat.card_eq_fintype_card, hk])
  have hx : x ∈ S := huniv ▸ Finset.mem_univ x
  simpa [S] using hx

/-- In a field `k` with `Nat.card k = 3`, `1 + 1 = -1`. -/
private theorem one_add_one_eq_neg_one_of_natCard_eq_three {k : Type*} [Field k]
    (hk : Nat.card k = 3) :
    (1 : k) + 1 = -1 := by
  have hchar := ringChar_eq_three_of_natCard_eq_three hk
  have _ : CharP k 3 := hchar ▸ ringChar.charP k
  have h3 : ((3 : ℕ) : k) = 0 := (CharP.cast_eq_zero_iff k 3 3).mpr dvd_rfl
  norm_num at h3
  linear_combination h3

/-- In a field `k` with `Nat.card k = 3`, `-1` is not a square. -/
private theorem not_isSquare_neg_one_of_natCard_eq_three {k : Type*} [Field k]
    (hk : Nat.card k = 3) :
    ¬ IsSquare (-1 : k) := by
  have hne : (-1 : k) ≠ 1 := neg_one_ne_one_of_natCard_eq_three hk
  rintro ⟨y, hy⟩
  rcases natCard_eq_three_elem_eq hk y with rfl | rfl | rfl
  · simp at hy
  · rw [one_mul] at hy; exact hne hy
  · rw [neg_mul_neg, one_mul] at hy; exact hne hy

/-- When `Nat.card 𝓀[K] = 3` and `residueQuadChar K r = 1`, `r` is a unit with residue `1`. -/
private theorem isUnit_and_residue_eq_one_of_natCard_eq_three {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (hk : Nat.card 𝓀[K] = 3) {r : 𝒪[K]} (hr : residueQuadChar K r = 1) :
    IsUnit r ∧ IsLocalRing.residue 𝒪[K] r = 1 := by
  have hchar : ringChar 𝓀[K] ≠ 2 := by
    rw [ringChar_eq_three_of_natCard_eq_three hk]; decide
  obtain ⟨hu, _⟩ := (residueQuadChar_eq_one_iff hchar).mp hr
  have hres_ne : IsLocalRing.residue 𝒪[K] r ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit r).mpr hu
  have hres_sq : IsSquare (IsLocalRing.residue 𝒪[K] r) := by
    rw [residueQuadChar_def] at hr
    exact (finQuadChar_eq_one_iff.mp hr).2
  refine ⟨hu, ?_⟩
  rcases natCard_eq_three_elem_eq hk (IsLocalRing.residue 𝒪[K] r) with h0 | h1 | hm1
  · exact absurd h0 hres_ne
  · exact h1
  · exact absurd (hm1 ▸ hres_sq) (not_isSquare_neg_one_of_natCard_eq_three hk)

/-- If $|\kappa_K| = 3$ and $\chi(r) = 1$, then every $D(r)$ triple
$(a_0, a_1, a_2) \in \mathcal{O}_K^3$ has at least one coordinate in $\mathfrak{m}_K$. -/
theorem exists_residue_eq_zero_of_isDrTuple_three_of_natCard_eq_three
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (hk : Nat.card 𝓀[K] = 3) {r : 𝒪[K]} (hr : residueQuadChar K r = 1)
    {a : Fin 3 → 𝒪[K]} (ha : IsDrTuple r a) :
    ∃ i : Fin 3, IsLocalRing.residue 𝒪[K] (a i) = 0 := by
  by_contra h
  push Not at h
  obtain ⟨_, hr1⟩ := isUnit_and_residue_eq_one_of_natCard_eq_three hk hr
  have h2eq := one_add_one_eq_neg_one_of_natCard_eq_three hk
  have hnsq := not_isSquare_neg_one_of_natCard_eq_three hk
  have hb (i : Fin 3) :
      IsLocalRing.residue 𝒪[K] (a i) = 1 ∨ IsLocalRing.residue 𝒪[K] (a i) = -1 := by
    rcases natCard_eq_three_elem_eq hk (IsLocalRing.residue 𝒪[K] (a i)) with h0 | h1 | hm1
    · exact absurd h0 (h i)
    · exact Or.inl h1
    · exact Or.inr hm1
  have hpigeon : ∃ i j : Fin 3, i < j ∧
      IsLocalRing.residue 𝒪[K] (a i) = IsLocalRing.residue 𝒪[K] (a j) := by
    rcases hb 0 with h0 | h0 <;> rcases hb 1 with h1 | h1 <;> rcases hb 2 with h2 | h2
    · exact ⟨0, 1, by decide, h0.trans h1.symm⟩
    · exact ⟨0, 1, by decide, h0.trans h1.symm⟩
    · exact ⟨0, 2, by decide, h0.trans h2.symm⟩
    · exact ⟨1, 2, by decide, h1.trans h2.symm⟩
    · exact ⟨1, 2, by decide, h1.trans h2.symm⟩
    · exact ⟨0, 2, by decide, h0.trans h2.symm⟩
    · exact ⟨0, 1, by decide, h0.trans h1.symm⟩
    · exact ⟨0, 1, by decide, h0.trans h1.symm⟩
  obtain ⟨i, j, hij, heq⟩ := hpigeon
  obtain ⟨s, hs⟩ := ((isDrTuple_def _ _).mp ha) i j hij
  have hres_sq : IsSquare (IsLocalRing.residue 𝒪[K] (a i * a j + r)) :=
    ⟨IsLocalRing.residue 𝒪[K] s, by rw [← map_mul, hs]⟩
  have hprod : IsLocalRing.residue 𝒪[K] (a i) * IsLocalRing.residue 𝒪[K] (a j) = 1 := by
    rw [← heq]
    rcases hb i with h1 | hm1
    · rw [h1, mul_one]
    · rw [hm1, neg_mul_neg, mul_one]
  have hsum : IsLocalRing.residue 𝒪[K] (a i * a j + r) = -1 := by
    rw [map_add, map_mul, hprod, hr1, h2eq]
  exact hnsq (hsum ▸ hres_sq)

/-- Over $\mathbb{Z}_3$, if $(r / 3) = 1$, then every $D(r)$ triple
$(a_0, a_1, a_2) \in \mathbb{Z}_3^3$ has at least one coordinate divisible by $3$. -/
theorem exists_toZMod_eq_zero_of_isDrTuple_three
    {r : ℤ_[3]} (hr : quadraticChar (ZMod 3) (PadicInt.toZMod r) = 1)
    {a : Fin 3 → ℤ_[3]} (ha : IsDrTuple r a) :
    ∃ i : Fin 3, PadicInt.toZMod (a i) = 0 := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let e := Padic.integerRingEquiv 3
  have hrO : residueQuadChar ℚ_[3] (e.symm r) = 1 := by
    rw [residueQuadChar_padic_eq 3 r]; exact hr
  have haO : IsDrTuple (e.symm r) (e.symm ∘ a) := (IsDrTuple.ringEquiv_iff e.symm).mpr ha
  obtain ⟨i, hi⟩ := exists_residue_eq_zero_of_isDrTuple_three_of_natCard_eq_three
    (Padic.natCard_residueField 3) hrO haO
  change IsLocalRing.residue 𝒪[ℚ_[3]] (e.symm (a i)) = 0 at hi
  refine ⟨i, ?_⟩
  rw [← padicResidueEquivZMod_symm_residue 3 (a i), hi, map_zero]

/-! ### Section 4, Theorem 4.1 & Section 7, Theorem 7.2: Exact Measure Formula -/

/-- Exact evaluation of `∑' k : ℕ, (2 : ℝ) / 3 ^ (2 * k + 4) = 1 / 36`. -/
private theorem tsum_two_div_three_pow_two_mul_add_four :
    (∑' k : ℕ, (2 : ℝ) / (3 : ℝ) ^ (2 * k + 4)) = 1 / 36 := by
  have hterm (k : ℕ) : (2 : ℝ) / (3 : ℝ) ^ (2 * k + 4) = (2 / 81 : ℝ) * (1 / 9 : ℝ) ^ k := by
    have hpow : (3 : ℝ) ^ (2 * k + 4) = 81 * (9 : ℝ) ^ k := by
      calc (3 : ℝ) ^ (2 * k + 4) = (3 : ℝ) ^ 4 * ((3 : ℝ) ^ 2) ^ k := by
            rw [pow_add, pow_mul]; ring
        _ = 81 * (9 : ℝ) ^ k := by norm_num
    rw [hpow, one_div, inv_pow, div_eq_mul_inv, mul_inv]
    ring
  simp_rw [hterm, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 9 : ℝ) < 1)]
  norm_num

/-- Equivalences splitting `Fin 2 ⊕ {t : Fin m // t ≠ p.1.1 ∧ t ≠ p.1.2}` onto `Fin m` for an
ordered pair `p : {p : Fin m × Fin m // p.1 < p.2}`. -/
private def pairSplitEquiv {m : ℕ} (p : {p : Fin m × Fin m // p.1 < p.2}) :
    Fin 2 ⊕ {t : Fin m // t ≠ p.1.1 ∧ t ≠ p.1.2} ≃ Fin m where
  toFun
    | .inl 0 => p.1.1
    | .inl 1 => p.1.2
    | .inr t => t.1
  invFun t :=
    if h1 : t = p.1.1 then .inl 0
    else if h2 : t = p.1.2 then .inl 1
    else .inr ⟨t, h1, h2⟩
  left_inv x := by
    rcases x with i | t
    · fin_cases i
      · simp
      · simp [p.2.ne']
    · simp [t.2.1, t.2.2]
  right_inv t := by
    by_cases h1 : t = p.1.1
    · subst h1; simp
    · by_cases h2 : t = p.1.2
      · subst h2; simp [h1]
      · simp [h1, h2]

@[simp]
private theorem pairSplitEquiv_inl_zero {m : ℕ} (p : {p : Fin m × Fin m // p.1 < p.2}) :
    pairSplitEquiv p (.inl 0) = p.1.1 := rfl

@[simp]
private theorem pairSplitEquiv_inl_one {m : ℕ} (p : {p : Fin m × Fin m // p.1 < p.2}) :
    pairSplitEquiv p (.inl 1) = p.1.2 := rfl

@[simp]
private theorem pairSplitEquiv_inr {m : ℕ} (p : {p : Fin m × Fin m // p.1 < p.2})
    (t : {t : Fin m // t ≠ p.1.1 ∧ t ≠ p.1.2}) :
    pairSplitEquiv p (.inr t) = t.1 := rfl

/-- Cardinality of the complement `{t : Fin m // t ≠ p.1.1 ∧ t ≠ p.1.2}` is `m - 2`. -/
private theorem card_pairSplitCompl {m : ℕ} (p : {p : Fin m × Fin m // p.1 < p.2}) :
    Fintype.card {t : Fin m // t ≠ p.1.1 ∧ t ≠ p.1.2} = m - 2 := by
  have hcard := Fintype.card_congr (pairSplitEquiv p)
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  omega

/-- Product Haar measure of a set defined independently on a pair of coordinates `p` and on the
remaining `m - 2` coordinates factors as the product of the two measures. -/
private theorem localRingProdMeasure_pairSplit_preimage
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {m : ℕ} (p : {p : Fin m × Fin m // p.1 < p.2})
    (S : Set (Fin 2 → 𝒪[K])) (T : Set ({t : Fin m // t ≠ p.1.1 ∧ t ≠ p.1.2} → 𝒪[K])) :
    (localRingProdMeasure K m).real
        {a : Fin m → 𝒪[K] | (fun t : Fin 2 ↦ a (pairSplitEquiv p (.inl t))) ∈ S ∧
          (fun t ↦ a t.1) ∈ T} =
      (localRingProdMeasure K 2).real S *
        (@Measure.pi {t : Fin m // t ≠ p.1.1 ∧ t ≠ p.1.2} (fun _ ↦ 𝒪[K]) _
          (fun _ ↦ borel 𝒪[K]) (fun _ ↦ localRingHaarMeasure K)).real T := by
  let _ : MeasurableSpace 𝒪[K] := borel 𝒪[K]
  have _ := localRingHaarMeasure_isProbabilityMeasure K
  let ι' := Fin 2 ⊕ {t : Fin m // t ≠ p.1.1 ∧ t ≠ p.1.2}
  let e1 : (Fin m → 𝒪[K]) ≃ᵐ (ι' → 𝒪[K]) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ 𝒪[K]) (pairSplitEquiv p)).symm
  let e2 : (ι' → 𝒪[K]) ≃ᵐ
      ((Fin 2 → 𝒪[K]) × ({t : Fin m // t ≠ p.1.1 ∧ t ≠ p.1.2} → 𝒪[K])) :=
    MeasurableEquiv.sumPiEquivProdPi fun _ : ι' ↦ 𝒪[K]
  let e : (Fin m → 𝒪[K]) ≃ᵐ
      ((Fin 2 → 𝒪[K]) × ({t : Fin m // t ≠ p.1.1 ∧ t ≠ p.1.2} → 𝒪[K])) :=
    e1.trans e2
  have hmp1 : MeasurePreserving e1 (localRingProdMeasure K m)
      (Measure.pi fun _ : ι' ↦ localRingHaarMeasure K) := by
    rw [localRingProdMeasure_def]
    exact (measurePreserving_piCongrLeft (fun _ : Fin m ↦ localRingHaarMeasure K)
      (pairSplitEquiv p)).symm
  have hmp2 : MeasurePreserving e2 (Measure.pi fun _ : ι' ↦ localRingHaarMeasure K)
      ((localRingProdMeasure K 2).prod
        (Measure.pi fun _ : {t : Fin m // t ≠ p.1.1 ∧ t ≠ p.1.2} ↦ localRingHaarMeasure K)) := by
    rw [localRingProdMeasure_def]
    exact measurePreserving_sumPiEquivProdPi fun _ : ι' ↦ localRingHaarMeasure K
  have hmp : MeasurePreserving e (localRingProdMeasure K m)
      ((localRingProdMeasure K 2).prod
        (Measure.pi fun _ : {t : Fin m // t ≠ p.1.1 ∧ t ≠ p.1.2} ↦ localRingHaarMeasure K)) :=
    hmp1.trans hmp2
  have hpre : e ⁻¹' (S ×ˢ T) =
      {a : Fin m → 𝒪[K] | (fun t : Fin 2 ↦ a (pairSplitEquiv p (.inl t))) ∈ S ∧
        (fun t ↦ a t.1) ∈ T} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, e, e1, e2,
      MeasurableEquiv.trans_apply]
    rfl
  rw [← hpre, measureReal_def, hmp.measure_preimage_equiv (S ×ˢ T), ← measureReal_def,
    measureReal_prod_prod]

/-- The zero-locus hyperplane `{a : Fin m → 𝒪[K] | a p.1.1 * a p.1.2 + r = 0}` has measure `0`
when `r ≠ 0`. -/
private theorem localRingProdMeasure_pair_mul_add_eq_zero
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {m : ℕ} (p : {p : Fin m × Fin m // p.1 < p.2}) {r : 𝒪[K]} (hr : r ≠ 0) :
    (localRingProdMeasure K m).real {a : Fin m → 𝒪[K] | a p.1.1 * a p.1.2 + r = 0} = 0 := by
  have hset : {a : Fin m → 𝒪[K] | a p.1.1 * a p.1.2 + r = 0} =
      {a : Fin m → 𝒪[K] |
        (fun t : Fin 2 ↦ a (pairSplitEquiv p (.inl t))) ∈
          {b : Fin 2 → 𝒪[K] | b 0 * b 1 + r = 0} ∧
        (fun t : {t : Fin m // t ≠ p.1.1 ∧ t ≠ p.1.2} ↦ a t.1) ∈ Set.univ} := by
    ext a; simp [pairSplitEquiv_inl_zero, pairSplitEquiv_inl_one]
  rw [hset, localRingProdMeasure_pairSplit_preimage,
    localRingProdMeasure_real_mul_add_eq_zero hr, zero_mul]

/-- The set `{x : 𝒪[K] | IsDiscreteValuationRing.addVal 𝒪[K] x = (n : ℕ)}` is Borel measurable. -/
private theorem measurableSet_addVal_eq_nat (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : ℕ) :
    @MeasurableSet 𝒪[K] (borel 𝒪[K])
      {x : 𝒪[K] | IsDiscreteValuationRing.addVal 𝒪[K] x = (n : ℕ)} := by
  let _ : MeasurableSpace 𝒪[K] := borel 𝒪[K]
  let _ : BorelSpace 𝒪[K] := ⟨rfl⟩
  have hopen1 : IsOpen ((IsLocalRing.maximalIdeal 𝒪[K] ^ n : Ideal 𝒪[K]) : Set 𝒪[K]) :=
    IsLocalRing.isOpen_maximalIdeal_pow (R := 𝒪[K]) n
  have hopen2 : IsOpen ((IsLocalRing.maximalIdeal 𝒪[K] ^ (n + 1) : Ideal 𝒪[K]) : Set 𝒪[K]) :=
    IsLocalRing.isOpen_maximalIdeal_pow (R := 𝒪[K]) (n + 1)
  have heq : {x : 𝒪[K] | IsDiscreteValuationRing.addVal 𝒪[K] x = (n : ℕ)} =
      ((IsLocalRing.maximalIdeal 𝒪[K] ^ n : Ideal 𝒪[K]) : Set 𝒪[K]) \
        ((IsLocalRing.maximalIdeal 𝒪[K] ^ (n + 1) : Ideal 𝒪[K]) : Set 𝒪[K]) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, SetLike.mem_coe,
      TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal]
    cases hv : IsDiscreteValuationRing.addVal 𝒪[K] x with
    | top => simp
    | coe v =>
      norm_cast
      omega
  rw [heq]
  exact hopen1.measurableSet.diff hopen2.measurableSet

/-- `pairValStratumLocalRing K r k` is measurable in the product measurable space on
`Fin 2 → 𝒪[K]`. -/
private theorem measurableSet_pairValStratumLocalRing (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (r : 𝒪[K]) (k : ℕ) :
    @MeasurableSet (Fin 2 → 𝒪[K])
      (@MeasurableSpace.pi (Fin 2) (fun _ ↦ 𝒪[K]) (fun _ ↦ borel 𝒪[K]))
      (pairValStratumLocalRing K r k) := by
  rw [measurableSpace_pi_localRing_eq_borel]
  let _ : MeasurableSpace 𝒪[K] := borel 𝒪[K]
  let _ : BorelSpace 𝒪[K] := ⟨rfl⟩
  let _ : MeasurableSpace (Fin 2 → 𝒪[K]) := borel (Fin 2 → 𝒪[K])
  let _ : BorelSpace (Fin 2 → 𝒪[K]) := ⟨rfl⟩
  have hcont : Continuous (fun a : Fin 2 → 𝒪[K] ↦ a 0 * a 1 + r) :=
    ((continuous_apply 0).mul (continuous_apply 1)).add continuous_const
  have hopen_ne : IsOpen {a : Fin 2 → 𝒪[K] | a 0 * a 1 + r ≠ 0} :=
    isOpen_ne.preimage hcont
  have hmeas_val :
      MeasurableSet {a : Fin 2 → 𝒪[K] |
        IsDiscreteValuationRing.addVal 𝒪[K] (a 0 * a 1 + r) = (2 * k : ℕ)} :=
    (measurableSet_addVal_eq_nat K (2 * k)).preimage hcont.measurable
  have hclosed_sq : IsClosed {a : Fin 2 → 𝒪[K] | IsSquare (a 0 * a 1 + r)} :=
    isClosed_isSquare.preimage hcont
  have heq : pairValStratumLocalRing K r k =
      {a : Fin 2 → 𝒪[K] | a 0 * a 1 + r ≠ 0} ∩
        {a : Fin 2 → 𝒪[K] | IsDiscreteValuationRing.addVal 𝒪[K] (a 0 * a 1 + r) = (2 * k : ℕ)} ∩
        {a : Fin 2 → 𝒪[K] | IsSquare (a 0 * a 1 + r)} := by
    ext a; simp [mem_pairValStratumLocalRing, and_assoc]
  rw [heq]
  exact (hopen_ne.measurableSet.inter hmeas_val).inter hclosed_sq.measurableSet

/-- Exact product Haar measure of the Case 3a stratum for a single unordered pair `p` and
valuation parameter `k + 1` when `Nat.card 𝓀[K] = 3` and `residueQuadChar K r = 1`. -/
private theorem localRingProdMeasure_pairStratumSlice
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (hk : Nat.card 𝓀[K] = 3) {m : ℕ} (p : {p : Fin m × Fin m // p.1 < p.2})
    {r : 𝒪[K]} (hr : residueQuadChar K r = 1) (k : ℕ) :
    (localRingProdMeasure K m).real
        {a : Fin m → 𝒪[K] |
          (fun t : Fin 2 ↦ a (pairSplitEquiv p (.inl t))) ∈
            pairValStratumLocalRing K r (k + 1) ∧
          ∀ t : Fin m, t ≠ p.1.1 → t ≠ p.1.2 → IsLocalRing.residue 𝒪[K] (a t) = 0} =
      ((2 : ℝ) / (3 : ℝ) ^ (2 * k + 4)) * (1 / (3 : ℝ) ^ (m - 2)) := by
  let _ : MeasurableSpace 𝒪[K] := borel 𝒪[K]
  let _ : BorelSpace 𝒪[K] := ⟨rfl⟩
  have _ := localRingHaarMeasure_isProbabilityMeasure K
  have hchar : ringChar 𝓀[K] ≠ 2 := by
    rw [ringChar_eq_three_of_natCard_eq_three hk]; decide
  obtain ⟨hu, _⟩ := isUnit_and_residue_eq_one_of_natCard_eq_three hk hr
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hrs : r = (hu.unit : 𝒪[K]) * π ^ 0 := by simp
  have hpair := localRingProdMeasure_pairValStratum hchar hπ hrs (k + 1)
  have hlt : 0 < 2 * (k + 1) := by omega
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, hk] at hpair
  have hpair_simp :
      (localRingProdMeasure K 2).real (pairValStratumLocalRing K r (k + 1)) =
        (2 : ℝ) / (3 : ℝ) ^ (2 * k + 4) := by
    rw [hpair]
    have hexp : 2 * (k + 1) + 2 = 2 * k + 4 := by ring
    rw [hexp]
    push_cast
    ring
  let T : Set ({t : Fin m // t ≠ p.1.1 ∧ t ≠ p.1.2} → 𝒪[K]) :=
    Set.univ.pi fun _ ↦ {x : 𝒪[K] | IsLocalRing.residue 𝒪[K] x = 0}
  have hset :
      {a : Fin m → 𝒪[K] |
        (fun t : Fin 2 ↦ a (pairSplitEquiv p (.inl t))) ∈
          pairValStratumLocalRing K r (k + 1) ∧
        ∀ t : Fin m, t ≠ p.1.1 → t ≠ p.1.2 → IsLocalRing.residue 𝒪[K] (a t) = 0} =
      {a : Fin m → 𝒪[K] |
        (fun t : Fin 2 ↦ a (pairSplitEquiv p (.inl t))) ∈
          pairValStratumLocalRing K r (k + 1) ∧
        (fun t : {t : Fin m // t ≠ p.1.1 ∧ t ≠ p.1.2} ↦ a t.1) ∈ T} := by
    ext a
    simp only [Set.mem_ofPred_eq, T, Set.mem_pi, Set.mem_univ, forall_true_left, Subtype.forall,
      and_imp]
  have h1coord :
      (localRingHaarMeasure K).real {x : 𝒪[K] | IsLocalRing.residue 𝒪[K] x = 0} = 1 / 3 := by
    have hpre0 : {x : 𝒪[K] | IsLocalRing.residue 𝒪[K] x = 0} =
        {x : 𝒪[K] | Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[K] ^ 1) x ∈
          ({0} : Set (𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K] ^ 1))} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Ideal.Quotient.eq_zero_iff_mem,
        pow_one, IsLocalRing.residue_eq_zero_iff]
    rw [hpre0, localRingHaarMeasure_real_preimage_quotient, hk]
    simp
  have hT_real :
      (@Measure.pi {t : Fin m // t ≠ p.1.1 ∧ t ≠ p.1.2} (fun _ ↦ 𝒪[K]) _
        (fun _ ↦ borel 𝒪[K]) (fun _ ↦ localRingHaarMeasure K)).real T =
      1 / (3 : ℝ) ^ (m - 2) := by
    rw [measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
      card_pairSplitCompl p, ENNReal.toReal_pow, ← measureReal_def, h1coord, one_div_pow]
  rw [hset, localRingProdMeasure_pairSplit_preimage, hpair_simp, hT_real]

/-- If $K$ is a nonarchimedean local field with $|\kappa_K| = 3$ and $r \in \mathcal{O}_K$
satisfies $\chi(r) = 1$, then for every $m \ge 2$,
$\mathrm{dioph}_m^r(\mathcal{O}_K) = (m^2 + 15m + 8) / (8 \cdot 3^m)$. -/
theorem diophLocalRing_of_natCard_eq_three
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (hk : Nat.card 𝓀[K] = 3) {m : ℕ} (hm : 2 ≤ m) {r : 𝒪[K]} (hr : residueQuadChar K r = 1) :
    diophLocalRing K m r =
      ((m : ℝ) ^ 2 + 15 * (m : ℝ) + 8) / (8 * (3 : ℝ) ^ m) := by
  classical
  let _ : MeasurableSpace 𝒪[K] := borel 𝒪[K]
  let _ : BorelSpace 𝒪[K] := ⟨rfl⟩
  have _ := localRingHaarMeasure_isProbabilityMeasure K
  have _ := localRingProdMeasure_isProbabilityMeasure K m
  have hchar : ringChar 𝓀[K] ≠ 2 := by
    rw [ringChar_eq_three_of_natCard_eq_three hk]; decide
  obtain ⟨hu_r, hr1⟩ := isUnit_and_residue_eq_one_of_natCard_eq_three hk hr
  have hr_ne0 : r ≠ 0 := hu_r.ne_zero
  have hr_sq : IsSquare r := ((residueQuadChar_eq_one_iff hchar).mp hr).2
  have h2eq : (1 : 𝓀[K]) + 1 = -1 := one_add_one_eq_neg_one_of_natCard_eq_three hk
  have hnsq : ¬ IsSquare (-1 : 𝓀[K]) := not_isSquare_neg_one_of_natCard_eq_three hk
  let PairIdx := {p : Fin m × Fin m // p.1 < p.2}
  let Z (p : PairIdx) : Set (Fin m → 𝒪[K]) := {a | a p.1.1 * a p.1.2 + r = 0}
  let ZAll : Set (Fin m → 𝒪[K]) := ⋃ p : PairIdx, Z p
  have hZ_meas (p : PairIdx) :
      @MeasurableSet (Fin m → 𝒪[K])
        (@MeasurableSpace.pi (Fin m) (fun _ ↦ 𝒪[K]) (fun _ ↦ borel 𝒪[K])) (Z p) := by
    rw [measurableSpace_pi_localRing_eq_borel]
    let _ : MeasurableSpace (Fin m → 𝒪[K]) := borel (Fin m → 𝒪[K])
    let _ : BorelSpace (Fin m → 𝒪[K]) := ⟨rfl⟩
    have hcont : Continuous (fun a : Fin m → 𝒪[K] ↦ a p.1.1 * a p.1.2 + r) :=
      ((continuous_apply p.1.1).mul (continuous_apply p.1.2)).add continuous_const
    exact (isClosed_singleton.preimage hcont).measurableSet
  have hZAll_null : (localRingProdMeasure K m) ZAll = 0 := by
    refine measure_iUnion_null fun p ↦ ?_
    have hr0 := localRingProdMeasure_pair_mul_add_eq_zero K p hr_ne0
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hr0
    exact hr0.resolve_right (measure_ne_top _ _)
  let resTuple (a : Fin m → 𝒪[K]) : Fin m → 𝓀[K] := fun i ↦ IsLocalRing.residue 𝒪[K] (a i)
  have hres_preimage_meas (U : Set (Fin m → 𝓀[K])) :
      @MeasurableSet (Fin m → 𝒪[K])
        (@MeasurableSpace.pi (Fin m) (fun _ ↦ 𝒪[K]) (fun _ ↦ borel 𝒪[K])) (resTuple ⁻¹' U) := by
    let _ : Finite 𝓀[K] := Nat.finite_of_card_ne_zero (by omega)
    let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
    classical
    have hopen_m : IsOpen ((IsLocalRing.maximalIdeal 𝒪[K] : Ideal 𝒪[K]) : Set 𝒪[K]) :=
      IsLocalRing.isOpen_maximalIdeal (R := 𝒪[K])
    have hfiber_meas (c : 𝓀[K]) :
        @MeasurableSet 𝒪[K] (borel 𝒪[K]) {x : 𝒪[K] | IsLocalRing.residue 𝒪[K] x = c} := by
      obtain ⟨x₀, rfl⟩ := IsLocalRing.residue_surjective (R := 𝒪[K]) c
      have heq : {x : 𝒪[K] | IsLocalRing.residue 𝒪[K] x = IsLocalRing.residue 𝒪[K] x₀} =
          (fun x : 𝒪[K] ↦ x - x₀) ⁻¹'
            ((IsLocalRing.maximalIdeal 𝒪[K] : Ideal 𝒪[K]) : Set 𝒪[K]) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe,
          ← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
      rw [heq]
      exact (hopen_m.preimage (continuous_id.sub continuous_const)).measurableSet
    have hpt_meas (b : Fin m → 𝓀[K]) :
        @MeasurableSet (Fin m → 𝒪[K])
          (@MeasurableSpace.pi (Fin m) (fun _ ↦ 𝒪[K]) (fun _ ↦ borel 𝒪[K]))
          (resTuple ⁻¹' {b}) := by
      have heq : resTuple ⁻¹' {b} =
          Set.univ.pi fun i : Fin m ↦ {x : 𝒪[K] | IsLocalRing.residue 𝒪[K] x = b i} := by
        ext a; simp [resTuple, funext_iff]
      rw [heq]
      exact MeasurableSet.univ_pi fun i ↦ hfiber_meas (b i)
    have hunion : resTuple ⁻¹' U = ⋃ b ∈ U.toFinset, resTuple ⁻¹' {b} := by
      ext a; simp
    rw [hunion]
    exact Finset.measurableSet_biUnion _ fun b _ ↦ hpt_meas b
  let C1 : Set (Fin m → 𝒪[K]) :=
    {a | ∀ i : Fin m, IsLocalRing.residue 𝒪[K] (a i) = 0}
  let C2 : Set (Fin m → 𝒪[K]) :=
    {a | (Finset.univ.filter fun i : Fin m ↦ IsLocalRing.residue 𝒪[K] (a i) ≠ 0).card = 1}
  let C3a (p : PairIdx) (k : ℕ) : Set (Fin m → 𝒪[K]) :=
    {a | (fun t : Fin 2 ↦ a (pairSplitEquiv p (.inl t))) ∈
          pairValStratumLocalRing K r (k + 1) ∧
        ∀ t : Fin m, t ≠ p.1.1 → t ≠ p.1.2 → IsLocalRing.residue 𝒪[K] (a t) = 0}
  let C3 : Set (Fin m → 𝒪[K]) := ⋃ p : PairIdx, ⋃ k : ℕ, C3a p k
  have hC1_meas :
      @MeasurableSet (Fin m → 𝒪[K])
        (@MeasurableSpace.pi (Fin m) (fun _ ↦ 𝒪[K]) (fun _ ↦ borel 𝒪[K])) C1 := by
    have hset : C1 = resTuple ⁻¹' ({0} : Set (Fin m → 𝓀[K])) := by
      ext a; simp [C1, resTuple, funext_iff]
    rw [hset]
    exact hres_preimage_meas _
  have hC2_meas :
      @MeasurableSet (Fin m → 𝒪[K])
        (@MeasurableSpace.pi (Fin m) (fun _ ↦ 𝒪[K]) (fun _ ↦ borel 𝒪[K])) C2 := by
    have hset : C2 = resTuple ⁻¹'
        {b : Fin m → 𝓀[K] | (Finset.univ.filter fun i : Fin m ↦ b i ≠ 0).card = 1} := rfl
    rw [hset]
    exact hres_preimage_meas _
  have hC3a_meas (p : PairIdx) (k : ℕ) :
      @MeasurableSet (Fin m → 𝒪[K])
        (@MeasurableSpace.pi (Fin m) (fun _ ↦ 𝒪[K]) (fun _ ↦ borel 𝒪[K])) (C3a p k) := by
    let eProj : (Fin m → 𝒪[K]) ≃ᵐ (Fin 2 ⊕ {t : Fin m // t ≠ p.1.1 ∧ t ≠ p.1.2} → 𝒪[K]) :=
      (MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ 𝒪[K]) (pairSplitEquiv p)).symm
    let eProd := MeasurableEquiv.sumPiEquivProdPi
      (fun _ : Fin 2 ⊕ {t : Fin m // t ≠ p.1.1 ∧ t ≠ p.1.2} ↦ 𝒪[K])
    let T : Set ({t : Fin m // t ≠ p.1.1 ∧ t ≠ p.1.2} → 𝒪[K]) :=
      Set.univ.pi fun _ ↦ {x : 𝒪[K] | IsLocalRing.residue 𝒪[K] x = 0}
    have hT_meas :
        @MeasurableSet ({t : Fin m // t ≠ p.1.1 ∧ t ≠ p.1.2} → 𝒪[K])
          (@MeasurableSpace.pi _ (fun _ ↦ 𝒪[K]) (fun _ ↦ borel 𝒪[K])) T := by
      refine MeasurableSet.univ_pi fun _ ↦ ?_
      have hopen0 : IsOpen ((IsLocalRing.maximalIdeal 𝒪[K] : Ideal 𝒪[K]) : Set 𝒪[K]) :=
        IsLocalRing.isOpen_maximalIdeal (R := 𝒪[K])
      have heq0 : {x : 𝒪[K] | IsLocalRing.residue 𝒪[K] x = 0} =
          ((IsLocalRing.maximalIdeal 𝒪[K] : Ideal 𝒪[K]) : Set 𝒪[K]) := by
        ext x; exact IsLocalRing.residue_eq_zero_iff x
      rw [heq0]
      exact hopen0.measurableSet
    have hset : C3a p k = (eProj.trans eProd) ⁻¹' (pairValStratumLocalRing K r (k + 1) ×ˢ T) := by
      ext a
      simp only [C3a, T, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ,
        forall_true_left, Set.mem_ofPred_eq, eProj, eProd, MeasurableEquiv.trans_apply]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun t ↦ h2 t.1 t.2.1 t.2.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun t ht1 ht2 ↦ h2 ⟨t, ht1, ht2⟩⟩
    rw [hset]
    exact (eProj.trans eProd).measurable
      ((measurableSet_pairValStratumLocalRing K r (k + 1)).prod hT_meas)
  have hC3_meas :
      @MeasurableSet (Fin m → 𝒪[K])
        (@MeasurableSpace.pi (Fin m) (fun _ ↦ 𝒪[K]) (fun _ ↦ borel 𝒪[K])) C3 :=
    MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun k ↦ hC3a_meas p k
  -- Helper: if `residue (a i) = 0` or `residue (a j) = 0`, then `a i * a j + r` is a unit square
  -- and nonzero.
  have hzero_pair {a : Fin m → 𝒪[K]} {i j : Fin m}
      (hz : IsLocalRing.residue 𝒪[K] (a i) = 0 ∨ IsLocalRing.residue 𝒪[K] (a j) = 0) :
      a i * a j + r ≠ 0 ∧ IsSquare (a i * a j + r) := by
    have hres : IsLocalRing.residue 𝒪[K] (a i * a j + r) = 1 := by
      rw [map_add, map_mul, hr1]
      rcases hz with hzi | hzj
      · rw [hzi, zero_mul, zero_add]
      · rw [hzj, mul_zero, zero_add]
    have hu : IsUnit (a i * a j + r) :=
      (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (hres ▸ one_ne_zero)
    refine ⟨hu.ne_zero, (isSquare_localRing_of_isUnit_iff hchar hu).mpr ?_⟩
    rw [hres]; exact IsSquare.one
  -- Helper: inside `C3a p k`, the pair `(a p.1.1, a p.1.2)` has nonzero distinct residues.
  have hC3a_pair_res {a : Fin m → 𝒪[K]} {p : PairIdx} {k : ℕ} (ha : a ∈ C3a p k) :
      IsLocalRing.residue 𝒪[K] (a p.1.1) ≠ 0 ∧ IsLocalRing.residue 𝒪[K] (a p.1.2) ≠ 0 ∧
        IsLocalRing.residue 𝒪[K] (a p.1.1) ≠ IsLocalRing.residue 𝒪[K] (a p.1.2) := by
    obtain ⟨hstr, _⟩ := ha
    rw [mem_pairValStratumLocalRing] at hstr
    simp only [pairSplitEquiv_inl_zero, pairSplitEquiv_inl_one] at hstr
    obtain ⟨_, hval, _⟩ := hstr
    have hmem_m : a p.1.1 * a p.1.2 + r ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ 1 := by
      rw [TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal, hval]
      exact_mod_cast (by omega : 1 ≤ 2 * (k + 1))
    rw [pow_one, ← IsLocalRing.residue_eq_zero_iff, map_add, map_mul, hr1] at hmem_m
    have hprod_neg1 :
        IsLocalRing.residue 𝒪[K] (a p.1.1) * IsLocalRing.residue 𝒪[K] (a p.1.2) = -1 :=
      eq_neg_of_add_eq_zero_left hmem_m
    have hne1 : IsLocalRing.residue 𝒪[K] (a p.1.1) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hprod_neg1; simp at hprod_neg1
    have hne2 : IsLocalRing.residue 𝒪[K] (a p.1.2) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hprod_neg1; simp at hprod_neg1
    have hneq : IsLocalRing.residue 𝒪[K] (a p.1.1) ≠ IsLocalRing.residue 𝒪[K] (a p.1.2) := by
      intro heq
      rw [← heq] at hprod_neg1
      rcases natCard_eq_three_elem_eq hk (IsLocalRing.residue 𝒪[K] (a p.1.1)) with h0 | h1 | hm1
      · exact hne1 h0
      · rw [h1, one_mul] at hprod_neg1
        exact neg_one_ne_one_of_natCard_eq_three hk hprod_neg1.symm
      · rw [hm1, neg_mul_neg, one_mul] at hprod_neg1
        exact neg_one_ne_one_of_natCard_eq_three hk hprod_neg1.symm
    exact ⟨hne1, hne2, hneq⟩
  -- Set equality: `diophTupleSet m r \ ZAll = C1 ∪ C2 ∪ C3`.
  have hpart : diophTupleSet m r \ ZAll = C1 ∪ C2 ∪ C3 := by
    ext a
    simp only [Set.mem_sdiff, mem_diophTupleSet, ZAll, Set.mem_iUnion, Z, Set.mem_ofPred_eq,
      Set.mem_union, C1, C2, C3, C3a]
    constructor
    · rintro ⟨hdr, hnz⟩
      push Not at hnz
      let nz : Finset (Fin m) :=
        Finset.univ.filter fun i : Fin m ↦ IsLocalRing.residue 𝒪[K] (a i) ≠ 0
      have hcard_le : nz.card ≤ 2 := by
        by_contra hgt
        push Not at hgt
        have h3 : 3 ≤ nz.card := by omega
        obtain ⟨s3, hs3_sub, hs3_card⟩ := Finset.exists_subset_card_eq h3
        let e3 : Fin 3 ≃ s3 :=
          (Fintype.equivFinOfCardEq ((Fintype.card_coe s3).trans hs3_card)).symm
        let f3 : Fin 3 → Fin m := fun t ↦ (e3 t).1
        have hf3_inj : Function.Injective f3 := Subtype.val_injective.comp e3.injective
        have hdr3 : IsDrTuple r (a ∘ f3) := hdr.comp_injective hf3_inj
        obtain ⟨t, ht⟩ :=
          exists_residue_eq_zero_of_isDrTuple_three_of_natCard_eq_three hk hr hdr3
        have ht_mem : f3 t ∈ nz := hs3_sub (e3 t).2
        exact (Finset.mem_filter.mp ht_mem).2 ht
      have hcard_cases : nz.card = 0 ∨ nz.card = 1 ∨ nz.card = 2 := by omega
      rcases hcard_cases with h0 | h1 | h2
      · left; left
        intro i
        by_contra hi
        have hmem : i ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        rw [Finset.card_eq_zero.mp h0] at hmem
        exact Finset.notMem_empty i hmem
      · left; right; exact h1
      · right
        obtain ⟨x, y, hxy_ne, hnz_eq⟩ := Finset.card_eq_two.mp h2
        have hx_nz : IsLocalRing.residue 𝒪[K] (a x) ≠ 0 := by
          have hx_mem : x ∈ nz := hnz_eq ▸ Finset.mem_insert_self _ _
          exact (Finset.mem_filter.mp hx_mem).2
        have hy_nz : IsLocalRing.residue 𝒪[K] (a y) ≠ 0 := by
          have hy_mem : y ∈ nz := hnz_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          exact (Finset.mem_filter.mp hy_mem).2
        have hcompl_zero : ∀ t : Fin m, t ≠ x → t ≠ y → IsLocalRing.residue 𝒪[K] (a t) = 0 := by
          intro t htx hty
          by_contra ht_nz
          have ht_mem : t ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_nz⟩
          rw [hnz_eq, Finset.mem_insert, Finset.mem_singleton] at ht_mem
          rcases ht_mem with rfl | rfl
          · exact htx rfl
          · exact hty rfl
        have hxy_ordered :
            ∃ p : PairIdx, p.1.1 = x ∧ p.1.2 = y ∨ p.1.1 = y ∧ p.1.2 = x := by
          rcases lt_or_gt_of_ne hxy_ne with hlt | hgt
          · exact ⟨⟨(x, y), hlt⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨(y, x), hgt⟩, Or.inr ⟨rfl, rfl⟩⟩
        obtain ⟨p, hp_cases⟩ := hxy_ordered
        have hp1_nz : IsLocalRing.residue 𝒪[K] (a p.1.1) ≠ 0 := by
          rcases hp_cases with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption
        have hp2_nz : IsLocalRing.residue 𝒪[K] (a p.1.2) ≠ 0 := by
          rcases hp_cases with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> assumption
        have hp_compl :
            ∀ t : Fin m, t ≠ p.1.1 → t ≠ p.1.2 → IsLocalRing.residue 𝒪[K] (a t) = 0 := by
          rcases hp_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; exact hcompl_zero
          · rw [h1, h2]; exact fun t ht1 ht2 ↦ hcompl_zero t ht2 ht1
        have hp_sq : IsSquare (a p.1.1 * a p.1.2 + r) :=
          ((isDrTuple_def _ _).mp hdr) p.1.1 p.1.2 p.2
        have hp_ne : a p.1.1 * a p.1.2 + r ≠ 0 := hnz p
        obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
        obtain ⟨n, u, hnu, hval_eq, ⟨k, hk2⟩, _⟩ :=
          (isSquare_localRing_of_ne_zero_iff hchar hπ hp_ne).mp hp_sq
        have hres_diff :
            IsLocalRing.residue 𝒪[K] (a p.1.1) ≠ IsLocalRing.residue 𝒪[K] (a p.1.2) := by
          intro heq
          obtain ⟨s, hs⟩ := hp_sq
          have hres_sq : IsSquare (IsLocalRing.residue 𝒪[K] (a p.1.1 * a p.1.2 + r)) :=
            ⟨IsLocalRing.residue 𝒪[K] s, by rw [← map_mul, hs]⟩
          have hprod :
              IsLocalRing.residue 𝒪[K] (a p.1.1) * IsLocalRing.residue 𝒪[K] (a p.1.2) = 1 := by
            rw [← heq]
            rcases natCard_eq_three_elem_eq hk (IsLocalRing.residue 𝒪[K] (a p.1.1)) with
                h0 | h1 | hm1
            · exact absurd h0 hp1_nz
            · rw [h1, mul_one]
            · rw [hm1, neg_mul_neg, mul_one]
          have hsum : IsLocalRing.residue 𝒪[K] (a p.1.1 * a p.1.2 + r) = -1 := by
            rw [map_add, map_mul, hprod, hr1, h2eq]
          exact hnsq (hsum ▸ hres_sq)
        have hn_pos : 1 ≤ n := by
          by_contra hn0
          have hn_eq0 : n = 0 := by omega
          rw [hn_eq0, pow_zero, one_mul] at hnu
          have hu_res : IsLocalRing.residue 𝒪[K] (a p.1.1 * a p.1.2 + r) ≠ 0 := by
            rw [hnu]; exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr u.isUnit
          have hprod_neg1 :
              IsLocalRing.residue 𝒪[K] (a p.1.1) * IsLocalRing.residue 𝒪[K] (a p.1.2) = -1 := by
            rcases natCard_eq_three_elem_eq hk (IsLocalRing.residue 𝒪[K] (a p.1.1)) with
                h0 | h1 | hm1
            · exact absurd h0 hp1_nz
            · rcases natCard_eq_three_elem_eq hk (IsLocalRing.residue 𝒪[K] (a p.1.2)) with
                  h0' | h1' | hm1'
              · exact absurd h0' hp2_nz
              · exact absurd (h1.trans h1'.symm) hres_diff
              · rw [h1, hm1', one_mul]
            · rcases natCard_eq_three_elem_eq hk (IsLocalRing.residue 𝒪[K] (a p.1.2)) with
                  h0' | h1' | hm1'
              · exact absurd h0' hp2_nz
              · rw [hm1, h1', mul_one]
              · exact absurd (hm1.trans hm1'.symm) hres_diff
          apply hu_res
          rw [map_add, map_mul, hprod_neg1, hr1, neg_add_cancel]
        have hk_pos : 1 ≤ k := by omega
        refine ⟨p, k - 1, ?_, hp_compl⟩
        rw [mem_pairValStratumLocalRing]
        simp only [pairSplitEquiv_inl_zero, pairSplitEquiv_inl_one]
        refine ⟨hp_ne, ?_, hp_sq⟩
        rw [hval_eq, show 2 * (k - 1 + 1) = n by omega]
    · rintro ((hc1 | hc2) | ⟨p, k, hstr, hcompl⟩)
      · refine ⟨(isDrTuple_def _ _).mpr fun i j _ ↦ (hzero_pair (Or.inl (hc1 i))).2, ?_⟩
        rintro ⟨p, hp⟩
        exact (hzero_pair (Or.inl (hc1 p.1.1))).1 hp
      · refine ⟨(isDrTuple_def _ _).mpr fun i j hij ↦ ?_, ?_⟩
        · have hz : IsLocalRing.residue 𝒪[K] (a i) = 0 ∨ IsLocalRing.residue 𝒪[K] (a j) = 0 := by
            by_contra hboth
            push Not at hboth
            have hsub : ({i, j} : Finset (Fin m)) ⊆
                Finset.univ.filter fun t : Fin m ↦ IsLocalRing.residue 𝒪[K] (a t) ≠ 0 := by
              intro t ht
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.1⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.2⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_pair hij.ne, hc2] at hle
            omega
          exact (hzero_pair hz).2
        · rintro ⟨p, hp⟩
          have hz : IsLocalRing.residue 𝒪[K] (a p.1.1) = 0 ∨
              IsLocalRing.residue 𝒪[K] (a p.1.2) = 0 := by
            by_contra hboth
            push Not at hboth
            have hsub : ({p.1.1, p.1.2} : Finset (Fin m)) ⊆
                Finset.univ.filter fun t : Fin m ↦ IsLocalRing.residue 𝒪[K] (a t) ≠ 0 := by
              intro t ht
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.1⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.2⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_pair p.2.ne, hc2] at hle
            omega
          exact (hzero_pair hz).1 hp
      · rw [mem_pairValStratumLocalRing] at hstr
        simp only [pairSplitEquiv_inl_zero, pairSplitEquiv_inl_one] at hstr
        refine ⟨(isDrTuple_def _ _).mpr fun i j hij ↦ ?_, ?_⟩
        · by_cases hi1 : i = p.1.1
          · subst hi1
            by_cases hj2 : j = p.1.2
            · subst hj2; exact hstr.2.2
            · exact (hzero_pair (Or.inr (hcompl j hij.ne' hj2))).2
          · by_cases hi2 : i = p.1.2
            · have hlt : p.1.2 < j := hi2 ▸ hij
              exact (hzero_pair (Or.inr (hcompl j (ne_of_gt (lt_trans p.2 hlt))
                (ne_of_gt hlt)))).2
            · exact (hzero_pair (Or.inl (hcompl i hi1 hi2))).2
        · rintro ⟨q, hq⟩
          by_cases hq1 : q.1.1 = p.1.1
          · by_cases hq2 : q.1.2 = p.1.2
            · rw [hq1, hq2] at hq; exact hstr.1 hq
            · exact (hzero_pair (Or.inr (hcompl q.1.2 (hq1 ▸ q.2.ne') hq2))).1 hq
          · by_cases hq12 : q.1.1 = p.1.2
            · have hlt : p.1.2 < q.1.2 := hq12 ▸ q.2
              exact (hzero_pair (Or.inr (hcompl q.1.2 (ne_of_gt (lt_trans p.2 hlt))
                (ne_of_gt hlt)))).1 hq
            · exact (hzero_pair (Or.inl (hcompl q.1.1 hq1 hq12))).1 hq
  -- Disjointness of `C1`, `C2`, and `C3a p k`.
  have hdisj_C1_C2 : Disjoint C1 C2 := Set.disjoint_left.mpr fun a ha1 ha2 ↦ by
    have hemp : (Finset.univ.filter fun i : Fin m ↦ IsLocalRing.residue 𝒪[K] (a i) ≠ 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro i _; exact not_not.mpr (ha1 i)
    change (Finset.univ.filter fun i : Fin m ↦ IsLocalRing.residue 𝒪[K] (a i) ≠ 0).card = 1 at ha2
    rw [hemp, Finset.card_empty] at ha2
    omega
  have hdisj_C1_C3 : Disjoint C1 C3 := Set.disjoint_left.mpr fun a ha1 ha3 ↦ by
    simp only [C3, Set.mem_iUnion] at ha3
    obtain ⟨p, k, hpk⟩ := ha3
    exact (hC3a_pair_res hpk).1 (ha1 p.1.1)
  have hdisj_C2_C3 : Disjoint C2 C3 := Set.disjoint_left.mpr fun a ha2 ha3 ↦ by
    simp only [C3, Set.mem_iUnion] at ha3
    obtain ⟨p, k, hpk⟩ := ha3
    obtain ⟨h1, h2, _⟩ := hC3a_pair_res hpk
    have hsub : ({p.1.1, p.1.2} : Finset (Fin m)) ⊆
        Finset.univ.filter fun i : Fin m ↦ IsLocalRing.residue 𝒪[K] (a i) ≠ 0 := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair p.2.ne, ha2] at hle
    omega
  have hdisj_C3a_k (p : PairIdx) : Pairwise (Function.onFun Disjoint (C3a p)) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro a ⟨h1, _⟩ ⟨h2, _⟩
    rw [mem_pairValStratumLocalRing] at h1 h2
    have hval := h1.2.1.symm.trans h2.2.1
    have heq : 2 * (k₁ + 1) = 2 * (k₂ + 1) := Nat.cast_injective hval
    exact hne (by omega)
  have hdisj_C3a_p : Pairwise (Function.onFun Disjoint fun p : PairIdx ↦ ⋃ k : ℕ, C3a p k) := by
    intro p₁ p₂ hne
    rw [Function.onFun, Set.disjoint_left]
    simp only [Set.mem_iUnion]
    rintro a ⟨k₁, h1⟩ ⟨k₂, h2⟩
    obtain ⟨hp1_1, hp1_2, _⟩ := hC3a_pair_res h1
    have hmem1 : p₁.1.1 = p₂.1.1 ∨ p₁.1.1 = p₂.1.2 := by
      by_contra hnot; push Not at hnot
      exact hp1_1 (h2.2 p₁.1.1 hnot.1 hnot.2)
    have hmem2 : p₁.1.2 = p₂.1.1 ∨ p₁.1.2 = p₂.1.2 := by
      by_contra hnot; push Not at hnot
      exact hp1_2 (h2.2 p₁.1.2 hnot.1 hnot.2)
    apply hne
    apply Subtype.ext
    rcases hmem1 with h11 | h12 <;> rcases hmem2 with h21 | h22
    · exact absurd (h11.trans h21.symm) p₁.2.ne
    · exact Prod.ext h11 h22
    · have hlt : p₂.1.2 < p₂.1.1 := h12 ▸ h21 ▸ p₁.2
      exact absurd hlt (lt_asymm p₂.2)
    · exact absurd (h12.trans h22.symm) p₁.2.ne
  -- Compute `(localRingProdMeasure K m).real C1 = 1 / 3 ^ m`.
  have hC1_real : (localRingProdMeasure K m).real C1 = 1 / (3 : ℝ) ^ m := by
    have hset : C1 = {a : Fin m → 𝒪[K] |
        (fun i ↦ IsLocalRing.residue 𝒪[K] (a i)) ∈ ({0} : Set (Fin m → 𝓀[K]))} := by
      ext a; simp [C1, funext_iff]
    rw [hset, localRingProdMeasure_real_preimage_residue, hk]
    simp
  -- Compute `(localRingProdMeasure K m).real C2 = 2 * m / 3 ^ m`.
  have hC2_real : (localRingProdMeasure K m).real C2 = 2 * (m : ℝ) / (3 : ℝ) ^ m := by
    let S2 : Set (Fin m → 𝓀[K]) :=
      {b | (Finset.univ.filter fun i : Fin m ↦ b i ≠ 0).card = 1}
    have hset : C2 = {a : Fin m → 𝒪[K] | (fun i ↦ IsLocalRing.residue 𝒪[K] (a i)) ∈ S2} := rfl
    have hcard_S2 : Nat.card S2 = 2 * m := by
      let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
      rw [Nat.card_eq_fintype_card]
      have hcard_nz : Fintype.card {x : 𝓀[K] // x ≠ 0} = 2 := by
        have hcard0 : Fintype.card {x : 𝓀[K] // x = 0} = 1 :=
          @Fintype.card_unique {x : 𝓀[K] // x = 0} _ _
        rw [Fintype.card_subtype_compl, hcard0, ← Nat.card_eq_fintype_card, hk]
      have hfilt_single (q : Fin m × {x : 𝓀[K] // x ≠ 0}) :
          (Finset.univ.filter fun j : Fin m ↦ (if j = q.1 then q.2.1 else 0) ≠ 0) = {q.1} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hj : j = q.1 <;> simp [hj, q.2.2]
      have heq : Fintype.card S2 = Fintype.card (Fin m × {x : 𝓀[K] // x ≠ 0}) := by
        refine Fintype.card_congr
          { toFun := fun b ↦
              let i := (Finset.card_eq_one.mp b.2).choose
              have hi : b.1 i ≠ 0 := by
                have hmem : i ∈ Finset.univ.filter fun j : Fin m ↦ b.1 j ≠ 0 := by
                  rw [(Finset.card_eq_one.mp b.2).choose_spec]; exact Finset.mem_singleton_self i
                exact (Finset.mem_filter.mp hmem).2
              (i, ⟨b.1 i, hi⟩)
            invFun := fun q ↦
              ⟨fun j ↦ if j = q.1 then q.2.1 else 0, by
                change (Finset.univ.filter fun j : Fin m ↦
                  (if j = q.1 then q.2.1 else 0) ≠ 0).card = 1
                rw [hfilt_single q, Finset.card_singleton]⟩
            left_inv := fun b ↦ by
              ext j
              dsimp only
              set i := (Finset.card_eq_one.mp b.2).choose
              have hspec := (Finset.card_eq_one.mp b.2).choose_spec
              by_cases hj : j = i
              · rw [hj, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
                by_contra hbj
                have hmem : j ∈ Finset.univ.filter fun t : Fin m ↦ b.1 t ≠ 0 :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hbj⟩
                rw [hspec, Finset.mem_singleton] at hmem
                exact hj hmem
            right_inv := fun q ↦ by
              have hq1 : (Finset.univ.filter fun j : Fin m ↦
                  (if j = q.1 then q.2.1 else 0) ≠ 0).card = 1 :=
                (congrArg Finset.card (hfilt_single q)).trans (Finset.card_singleton q.1)
              have hsp := (Finset.card_eq_one.mp hq1).choose_spec
              have hchoose : (Finset.card_eq_one.mp hq1).choose = q.1 :=
                Finset.singleton_injective (hsp.symm.trans (hfilt_single q))
              ext
              · exact congrArg Fin.val hchoose
              · dsimp only
                rw [hchoose, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] }
      rw [heq, Fintype.card_prod, Fintype.card_fin, hcard_nz, mul_comm]
    rw [hset, localRingProdMeasure_real_preimage_residue, hcard_S2, hk]
    push_cast
    rfl
  -- Compute `(localRingProdMeasure K m).real C3 = m * (m - 1) / (8 * 3 ^ m)`.
  have hC3_pair (p : PairIdx) :
      (localRingProdMeasure K m).real (⋃ k : ℕ, C3a p k) =
        (1 / 36 : ℝ) * (1 / (3 : ℝ) ^ (m - 2)) := by
    rw [localRingProdMeasure_real_iUnion_nat K m (fun k ↦ hC3a_meas p k) (hdisj_C3a_k p),
      tsum_congr fun k ↦ localRingProdMeasure_pairStratumSlice K hk p hr k,
      tsum_mul_right, tsum_two_div_three_pow_two_mul_add_four]
  have hPairIdx_card : Fintype.card PairIdx = m.choose 2 := by
    let upper : Finset (Fin m × Fin m) := Finset.univ.filter fun e ↦ e.1 < e.2
    have hcoe : Fintype.card PairIdx = upper.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        ⟨fun p ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩⟩,
         fun p ↦ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hbij : upper.card = ((Finset.univ : Finset (Fin m)).powersetCard 2).card := by
      refine Finset.card_bij (fun e _ ↦ {e.1, e.2}) ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_filter] at he
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair he.2.ne⟩
      · intro e₁ he₁ e₂ he₂ heq
        rw [Finset.mem_filter] at he₁ he₂
        have hm1 : e₁.1 ∈ ({e₂.1, e₂.2} : Finset (Fin m)) := heq ▸ Finset.mem_insert_self _ _
        have hm2 : e₁.2 ∈ ({e₂.1, e₂.2} : Finset (Fin m)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
        · exact absurd (h1.trans h2.symm) he₁.2.ne
        · exact Prod.ext h1 h2
        · exact absurd (lt_trans (h1 ▸ he₂.2 : e₂.1 < e₁.1) (h2 ▸ he₁.2 : e₁.1 < e₂.1))
            (lt_irrefl _)
        · exact absurd (h1.trans h2.symm) he₁.2.ne
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs.2
        rcases lt_or_gt_of_ne hxy with hlt | hlt
        · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
            by simpa using Finset.pair_comm y x⟩
    rw [hcoe, hbij, Finset.card_powersetCard, Finset.card_fin]
  have hC3_real :
      (localRingProdMeasure K m).real C3 =
        (m : ℝ) * ((m : ℝ) - 1) / (8 * (3 : ℝ) ^ m) := by
    have hC3_eq : C3 = ⋃ p ∈ (Finset.univ : Finset PairIdx), ⋃ k : ℕ, C3a p k := by
      ext a; simp [C3]
    rw [hC3_eq, measureReal_biUnion_finset
      (fun p₁ _ p₂ _ hne ↦ hdisj_C3a_p hne)
      (fun p _ ↦ MeasurableSet.iUnion fun k ↦ hC3a_meas p k)
      (fun p _ ↦ measure_ne_top _ _)]
    simp_rw [hC3_pair]
    rw [Finset.sum_const, Finset.card_univ, hPairIdx_card, nsmul_eq_mul]
    have hchoose : (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
      have h2 : 2 * m.choose 2 = m * (m - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
      have h2r : ((2 * m.choose 2 : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by exact_mod_cast h2
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m),
        Nat.cast_one] at h2r
      linarith
    have hpow : (3 : ℝ) ^ m = 9 * (3 : ℝ) ^ (m - 2) := by
      calc (3 : ℝ) ^ m = (3 : ℝ) ^ (2 + (m - 2)) := by congr 1; omega
        _ = 9 * (3 : ℝ) ^ (m - 2) := by rw [pow_add]; norm_num
    rw [hchoose, hpow]
    have hp0 : (3 : ℝ) ^ (m - 2) ≠ 0 := by positivity
    field_simp [hp0]
    ring
  -- Combine `C1`, `C2`, `C3` and simplify to `(m^2 + 15m + 8) / (8 * 3^m)`.
  rw [diophLocalRing_eq_prodMeasure_real, ← measureReal_sdiff_null (by
    rw [measureReal_def, hZAll_null]; simp), hpart,
    measureReal_union (Disjoint.union_left hdisj_C1_C3 hdisj_C2_C3) hC3_meas,
    measureReal_union hdisj_C1_C2 hC2_meas, hC1_real, hC2_real, hC3_real]
  have hp0 : (3 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [hp0]
  ring

/-- For any $r \in \mathbb{Z}_3$ with $(r / 3) = 1$ and any $m \ge 2$,
$\mathrm{dioph}_m^r(\mathbb{Z}_3) = (m^2 + 15m + 8) / (8 \cdot 3^m)$. -/
theorem diophPadic_three_of_quadraticChar_eq_one
    {m : ℕ} (hm : 2 ≤ m) {r : ℤ_[3]}
    (hr : quadraticChar (ZMod 3) (PadicInt.toZMod r) = 1) :
    diophPadic m 3 r =
      ((m : ℝ) ^ 2 + 15 * (m : ℝ) + 8) / (8 * (3 : ℝ) ^ m) := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let e := Padic.integerRingEquiv 3
  rw [diophPadic_eq_diophLocalRing]
  refine diophLocalRing_of_natCard_eq_three (Padic.natCard_residueField 3) hm ?_
  rw [residueQuadChar_padic_eq 3 r]
  exact hr

/-- If $K / \mathbb{Q}_3$ is a finite totally ramified extension and $r \in \mathcal{O}_K$
satisfies $\chi(r) = 1$, then for every $m \ge 2$,
$\mathrm{dioph}_m^r(\mathcal{O}_K) = (m^2 + 15m + 8) / (8 \cdot 3^m)$. -/
theorem diophLocalRing_totallyRamified_padicThree
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[3] K] [ValuativeExtension ℚ_[3] K]
    (htot : TauCeti.IsTotallyRamified ℚ_[3] K)
    {m : ℕ} (hm : 2 ≤ m) {r : 𝒪[K]} (hr : residueQuadChar K r = 1) :
    diophLocalRing K m r =
      ((m : ℝ) ^ 2 + 15 * (m : ℝ) + 8) / (8 * (3 : ℝ) ^ m) := by
  have hk : Nat.card 𝓀[K] = 3 := by
    rw [TauCeti.natCard_residueField (K := ℚ_[3]) (L := K), htot.inertiaDegree_eq_one,
      Padic.natCard_residueField 3, pow_one]
  exact diophLocalRing_of_natCard_eq_three hk hm hr

/-- Specialization to the totally ramified quadratic extension $K = \mathbb{Q}_3(\sqrt{3})$ at
$r = 1$:
$\mathrm{dioph}_m^1(\mathcal{O}_{\mathbb{Q}_3(\sqrt{3})}) = (m^2 + 15m + 8) / (8 \cdot 3^m)$
for all $m \ge 2$. -/
theorem diophLocalRing_triadicSqrtThree_one {m : ℕ} (hm : 2 ≤ m) :
    diophLocalRing TauCeti.TriadicSqrtThree m 1 =
      ((m : ℝ) ^ 2 + 15 * (m : ℝ) + 8) / (8 * (3 : ℝ) ^ m) :=
  diophLocalRing_totallyRamified_padicThree TauCeti.TriadicSqrtThree.isTotallyRamified hm
    (residueQuadChar_one _)

/-! ### Explicit Erratum Disproofs at $m = 2, r = 1$ -/

/-- Over $\mathbb{Z}_3$ at $m = 2, r = 1$, $\mathrm{dioph}_2^1(\mathbb{Z}_3) = 7 / 12$, whereas
$(2^2 + 71 \cdot 2 + 36) / (36 \cdot 3^2) = 91 / 162 \ne 7 / 12$. -/
theorem diophPadic_two_three_one_ne_printed :
    diophPadic 2 3 1 = 7 / 12 ∧
      (((2 : ℝ) ^ 2 + 71 * (2 : ℝ) + 36) / (36 * (3 : ℝ) ^ 2)) = 91 / 162 ∧
      diophPadic 2 3 1 ≠
        ((2 : ℝ) ^ 2 + 71 * (2 : ℝ) + 36) / (36 * (3 : ℝ) ^ 2) := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h1 : quadraticChar (ZMod 3) (PadicInt.toZMod (1 : ℤ_[3])) = 1 := by
    rw [map_one, map_one]
  have hd : diophPadic 2 3 1 = 7 / 12 := by
    rw [diophPadic_three_of_quadraticChar_eq_one (by decide) h1]
    norm_num
  refine ⟨hd, by norm_num, ?_⟩
  rw [hd]
  norm_num

/-- Over $K = \mathbb{Q}_3(\sqrt{3})$ at $m = 2, r = 1$,
$\mathrm{dioph}_2^1(\mathcal{O}_{\mathbb{Q}_3(\sqrt{3})}) = 7 / 12$, whereas
$(2^2 + 71 \cdot 2 + 36) / (36 \cdot 3^2) = 91 / 162 \ne 7 / 12$. -/
theorem diophLocalRing_triadicSqrtThree_two_one_ne_printed :
    diophLocalRing TauCeti.TriadicSqrtThree 2 1 = 7 / 12 ∧
      (((2 : ℝ) ^ 2 + 71 * (2 : ℝ) + 36) / (36 * (3 : ℝ) ^ 2)) = 91 / 162 ∧
      diophLocalRing TauCeti.TriadicSqrtThree 2 1 ≠
        ((2 : ℝ) ^ 2 + 71 * (2 : ℝ) + 36) / (36 * (3 : ℝ) ^ 2) := by
  have hd : diophLocalRing TauCeti.TriadicSqrtThree 2 1 = 7 / 12 := by
    rw [diophLocalRing_triadicSqrtThree_one (by decide)]
    norm_num
  refine ⟨hd, by norm_num, ?_⟩
  rw [hd]
  norm_num

end Papers.arxiv_1902_09048

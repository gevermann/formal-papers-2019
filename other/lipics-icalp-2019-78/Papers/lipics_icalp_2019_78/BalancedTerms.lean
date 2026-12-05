module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kumar, Rafael Oliveira, and
   Ramprasad Saptharishi, "Towards Optimal Depth Reductions for Syntactically Multilinear
   Circuits", lipics-icalp-2019-78, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.78. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2019_78.Frontier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Balanced Frontier Term Decompositions (Section 5)

This module establishes the low-`varNorm` polynomial extraction lemmas, parse-tree frontier
factorization (giving exact coordinatewise `sup` equality of `Var`), and the rank-decreasing
balanced sum-of-products term decompositions for gate nodes `[k]` and gate-pair quotient nodes
`[k : j]` used to compile Theorem 20 in `Balancing.lean`.
-/

public section

namespace Papers.lipics_icalp_2019_78

open Cslib.Circuits Cslib.Circuits.Arithmetic

universe u

variable {K : Type u} {n g : ℕ}

/-! ### Auxiliary degree-vector and low-`varNorm` polynomial lemmas -/

/-- `Var(u : v) ≤ Var(u)` coordinatewise for all wires `u, v`. -/
theorem quotientVar_le_wireVar (p : Program (arithSignature K) n g) (u v : Wire n g) (i : Fin n) :
    quotientVar p u v i ≤ wireVar p u i := by
  by_cases hreach : RightReachable p u v
  · have h : quotientVar p u v i + wireVar p v i ≤ wireVar p u i :=
      quotientVar_add_wireVar_le p hreach i
    omega
  · rw [quotientVar_eq_zero_of_not_rightReachable p hreach]
    exact Nat.zero_le _

/-- A polynomial whose support is coordinatewise bounded by a zero vector is constant. -/
theorem poly_eq_const_of_varNorm_eq_zero [CommSemiring K] {f : MvPolynomial (Fin n) K}
    {d : Fin n → ℕ} (hd : varNorm d = 0)
    (hsupp : ∀ m ∈ f.support, ∀ i : Fin n, m i ≤ d i) :
    f = MvPolynomial.C (f.coeff 0) := by
  have hd0 : ∀ i : Fin n, d i = 0 := fun i => congrFun (varNorm_eq_zero_iff.mp hd) i
  ext m
  rw [MvPolynomial.coeff_C]
  split_ifs with hm
  · subst hm; rfl
  · by_contra hne
    have hmem : m ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
    apply hm
    ext i
    have hi := hsupp m hmem i
    rw [hd0 i] at hi
    exact (Nat.le_zero.mp hi).symm

/-- A vector `d : Fin n → ℕ` with `varNorm d = 1` is a single unit basis vector `Pi.single i₀ 1`. -/
theorem exists_single_of_varNorm_eq_one {d : Fin n → ℕ} (hd : varNorm d = 1) :
    ∃ i₀ : Fin n, d = Pi.single i₀ 1 := by
  have hex : ∃ i₀ : Fin n, 0 < d i₀ := by
    by_contra hall
    push Not at hall
    have h0 : varNorm d = 0 := varNorm_eq_zero_iff.mpr (funext fun i => Nat.le_zero.mp (hall i))
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨i₀, ?_⟩
  have hsum : d i₀ + ∑ i ∈ Finset.univ.erase i₀, d i = 1 := by
    rw [Finset.add_sum_erase Finset.univ d (Finset.mem_univ i₀)]
    exact hd
  have hrest : ∑ i ∈ Finset.univ.erase i₀, d i = 0 := by omega
  have hdi₀ : d i₀ = 1 := by omega
  funext i
  by_cases hi : i = i₀
  · subst hi; simp [hdi₀]
  · simp only [Pi.single_eq_of_ne hi]
    have hle : d i ≤ ∑ j ∈ Finset.univ.erase i₀, d j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    omega

/-- A polynomial whose support is coordinatewise bounded by `Pi.single i₀ 1` is affine in `X i₀`. -/
theorem poly_eq_affine_of_varNorm_eq_one [CommSemiring K] {f : MvPolynomial (Fin n) K}
    {i₀ : Fin n} (hsupp : ∀ m ∈ f.support, ∀ i : Fin n, m i ≤ (Pi.single i₀ 1 : Fin n → ℕ) i) :
    f = MvPolynomial.C (f.coeff 0) +
      MvPolynomial.C (f.coeff (Finsupp.single i₀ 1)) * MvPolynomial.X i₀ := by
  ext m
  have hadd : (MvPolynomial.C (f.coeff 0) +
      MvPolynomial.C (f.coeff (Finsupp.single i₀ 1)) * MvPolynomial.X i₀).coeff m =
      (MvPolynomial.C (f.coeff 0)).coeff m +
      (MvPolynomial.C (f.coeff (Finsupp.single i₀ 1)) * MvPolynomial.X i₀).coeff m := by
    simp [AddMonoidAlgebra.coeff_add]
  rw [hadd, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  by_cases hm0 : m = 0
  · subst hm0
    have hne : ¬ (Finsupp.single i₀ (1 : ℕ) = 0) := by
      intro h
      have := congrArg (fun g : Fin n →₀ ℕ => g i₀) h
      simp at this
    simp [hne]
  · have h0ne : ¬ ((0 : Fin n →₀ ℕ) = m) := Ne.symm hm0
    by_cases hm1 : m = Finsupp.single i₀ 1
    · subst hm1
      simp [h0ne]
    · have h1ne : ¬ (Finsupp.single i₀ (1 : ℕ) = m) := Ne.symm hm1
      simp only [h0ne, h1ne, ↓reduceIte, mul_zero, add_zero]
      by_contra hnz
      have hmem : m ∈ f.support := MvPolynomial.mem_support_iff.mpr hnz
      have hother : ∀ i : Fin n, i ≠ i₀ → m i = 0 := by
        intro i hi
        have hle := hsupp m hmem i
        simp only [Pi.single_eq_of_ne hi] at hle
        exact Nat.le_zero.mp hle
      have hmi₀ : m i₀ ≤ 1 := by
        have hle := hsupp m hmem i₀
        simpa using hle
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmi₀ with h0 | h1
      · apply hm0
        ext i
        by_cases hi : i = i₀
        · subst hi; simp [h0]
        · simp [hother i hi]
      · apply hm1
        ext i
        by_cases hi : i = i₀
        · subst hi; simp [h1]
        · simp [hother i hi, Ne.symm hi]

/-! ### Parse-tree frontier factorization for exact `sup` equality -/

/-- Every parse-tree rooted at a wire `u` with `2 ≤ m ≤ |Var(u)|` has its degree vector dominated
by some term in the reachable `m`-frontier decomposition of `u`. -/
private theorem parseTree_frontier_factor (p : Program (arithSignature K) n g) {m : ℕ}
    (hm : 2 ≤ m) :
    ∀ {u : Wire n g} (T : ParseTree p u), m ≤ varNorm (wireVar p u) →
      (∃ k ∈ mulFrontierReachable p m u, ∀ i : Fin n,
        T.degVec i ≤ quotientVar p u (.gate k) i +
          wireVar p (gateChild p k 0) i + wireVar p (gateChild p k 1) i) ∨
      (∃ kb ∈ addFrontierReachable p m u, ∀ i : Fin n,
        T.degVec i ≤ quotientVar p u (.gate kb.1) i +
          wireVar p (gateChild p kb.1 kb.2) i)
  | .input i, .input _, hu => by
    have h1 : varNorm (wireVar p (.input i)) = 1 := by simp
    omega
  | .gate k, .const _ c hline, hu => by
    have h0 : varNorm (wireVar p (.gate k)) = 0 := by
      rw [wireVar_const p k c hline]; simp
    omega
  | .gate k, .addLeft _ w₁ w₂ hline T₁, hu => by
    by_cases hw₁ : varNorm (wireVar p w₁) < m
    · right
      refine ⟨(k, 0), mem_addFrontierReachable.mpr
        ⟨mem_addFrontier.mpr ⟨by rw [hline], hu, by rwa [gateChild_add_zero hline]⟩,
          RightReachable.refl p (.gate k)⟩, fun i => ?_⟩
      rw [quotientVar_self, Pi.zero_apply, zero_add, gateChild_add_zero hline]
      exact T₁.degVec_le_wireVar i
    · push Not at hw₁
      rcases parseTree_frontier_factor p hm T₁ hw₁ with ⟨k', hk', hdeg⟩ | ⟨kb, hkb, hdeg⟩
      · obtain ⟨hk'f, hreach⟩ := mem_mulFrontierReachable.mp hk'
        left
        refine ⟨k', mem_mulFrontierReachable.mpr ⟨hk'f,
          RightReachable.trans (rightReachable_add_children p k hline).1 hreach⟩, fun i => ?_⟩
        have hq : quotientVar p w₁ (.gate k') i ≤ quotientVar p (.gate k) (.gate k') i :=
          quotientVar_le_of_rightReachable p (rightReachable_add_children p k hline).1 i
        have hi := hdeg i
        change T₁.degVec i ≤ _
        omega
      · obtain ⟨hkbf, hreach⟩ := mem_addFrontierReachable.mp hkb
        right
        refine ⟨kb, mem_addFrontierReachable.mpr ⟨hkbf,
          RightReachable.trans (rightReachable_add_children p k hline).1 hreach⟩, fun i => ?_⟩
        have hq : quotientVar p w₁ (.gate kb.1) i ≤ quotientVar p (.gate k) (.gate kb.1) i :=
          quotientVar_le_of_rightReachable p (rightReachable_add_children p k hline).1 i
        have hi := hdeg i
        change T₁.degVec i ≤ _
        omega
  | .gate k, .addRight _ w₁ w₂ hline T₂, hu => by
    by_cases hw₂ : varNorm (wireVar p w₂) < m
    · right
      refine ⟨(k, 1), mem_addFrontierReachable.mpr
        ⟨mem_addFrontier.mpr ⟨by rw [hline], hu, by rwa [gateChild_add_one hline]⟩,
          RightReachable.refl p (.gate k)⟩, fun i => ?_⟩
      rw [quotientVar_self, Pi.zero_apply, zero_add, gateChild_add_one hline]
      exact T₂.degVec_le_wireVar i
    · push Not at hw₂
      rcases parseTree_frontier_factor p hm T₂ hw₂ with ⟨k', hk', hdeg⟩ | ⟨kb, hkb, hdeg⟩
      · obtain ⟨hk'f, hreach⟩ := mem_mulFrontierReachable.mp hk'
        left
        refine ⟨k', mem_mulFrontierReachable.mpr ⟨hk'f,
          RightReachable.trans (rightReachable_add_children p k hline).2 hreach⟩, fun i => ?_⟩
        have hq : quotientVar p w₂ (.gate k') i ≤ quotientVar p (.gate k) (.gate k') i :=
          quotientVar_le_of_rightReachable p (rightReachable_add_children p k hline).2 i
        have hi := hdeg i
        change T₂.degVec i ≤ _
        omega
      · obtain ⟨hkbf, hreach⟩ := mem_addFrontierReachable.mp hkb
        right
        refine ⟨kb, mem_addFrontierReachable.mpr ⟨hkbf,
          RightReachable.trans (rightReachable_add_children p k hline).2 hreach⟩, fun i => ?_⟩
        have hq : quotientVar p w₂ (.gate kb.1) i ≤ quotientVar p (.gate k) (.gate kb.1) i :=
          quotientVar_le_of_rightReachable p (rightReachable_add_children p k hline).2 i
        have hi := hdeg i
        change T₂.degVec i ≤ _
        omega
  | .gate k, .mul _ w₁ w₂ hline T₁ T₂, hu => by
    by_cases hw₂ : varNorm (wireVar p w₂) < m
    · left
      refine ⟨k, mem_mulFrontierReachable.mpr
        ⟨mem_mulFrontier.mpr ⟨by rw [hline], hu, by rwa [gateChild_mul_one hline]⟩,
          RightReachable.refl p (.gate k)⟩, fun i => ?_⟩
      rw [quotientVar_self, Pi.zero_apply, zero_add, gateChild_mul_zero hline,
        gateChild_mul_one hline]
      exact Nat.add_le_add (T₁.degVec_le_wireVar i) (T₂.degVec_le_wireVar i)
    · push Not at hw₂
      have hlt2 := (wireRank_lt_of_line_mul p k hline).2
      rcases parseTree_frontier_factor p hm T₂ hw₂ with ⟨k', hk', hdeg⟩ | ⟨kb, hkb, hdeg⟩
      · obtain ⟨hk'f, hreach⟩ := mem_mulFrontierReachable.mp hk'
        have hne : Wire.gate (inputCount := n) k ≠ Wire.gate k' := by
          intro heq
          obtain ⟨T_r⟩ := hreach
          have hle := T_r.wireRank_le
          rw [← heq] at hle
          omega
        left
        refine ⟨k', mem_mulFrontierReachable.mpr ⟨hk'f,
          RightReachable.trans (rightReachable_mul_right p k hline) hreach⟩, fun i => ?_⟩
        have hq : quotientVar p (.gate k) (.gate k') i =
            wireVar p w₁ i + quotientVar p w₂ (.gate k') i :=
          congrFun (quotientVar_mul_of_rightReachable p k (.gate k') w₁ w₂
            hne hline hreach) i
        have h1 : T₁.degVec i ≤ wireVar p w₁ i := T₁.degVec_le_wireVar i
        have h2 := hdeg i
        change T₁.degVec i + T₂.degVec i ≤ _
        omega
      · obtain ⟨hkbf, hreach⟩ := mem_addFrontierReachable.mp hkb
        have hne : Wire.gate (inputCount := n) k ≠ Wire.gate kb.1 := by
          intro heq
          obtain ⟨T_r⟩ := hreach
          have hle := T_r.wireRank_le
          rw [← heq] at hle
          omega
        right
        refine ⟨kb, mem_addFrontierReachable.mpr ⟨hkbf,
          RightReachable.trans (rightReachable_mul_right p k hline) hreach⟩, fun i => ?_⟩
        have hq : quotientVar p (.gate k) (.gate kb.1) i =
            wireVar p w₁ i + quotientVar p w₂ (.gate kb.1) i :=
          congrFun (quotientVar_mul_of_rightReachable p k (.gate kb.1) w₁ w₂
            hne hline hreach) i
        have h1 : T₁.degVec i ≤ wireVar p w₁ i := T₁.degVec_le_wireVar i
        have h2 := hdeg i
        change T₁.degVec i + T₂.degVec i ≤ _
        omega

/-- Every `v`-snipped parse-tree rooted at `u` with `1 ≤ m ≤ |Var(u : v)|` has its degree vector
dominated by some term in the reachable `m`-quotient frontier decomposition of `(u, v)`. -/
private theorem snippedParseTree_frontier_factor (p : Program (arithSignature K) n g) {m : ℕ}
    (hm : 1 ≤ m) {v : Wire n g} :
    ∀ {u : Wire n g} (T : SnippedParseTree p v u), m ≤ varNorm (quotientVar p u v) →
      (∃ k ∈ mulQuotientFrontierReachable p m u v, ∀ i : Fin n,
        T.degVec i ≤ quotientVar p u (.gate k) i +
          wireVar p (gateChild p k 0) i + quotientVar p (gateChild p k 1) v i) ∨
      (∃ kb ∈ addQuotientFrontierReachable p m u v, ∀ i : Fin n,
        T.degVec i ≤ quotientVar p u (.gate kb.1) i +
          quotientVar p (gateChild p kb.1 kb.2) v i)
  | _, .here, hu => by
    rw [quotientVar_self] at hu
    simp at hu
    omega
  | .gate k, .addLeft _ w₁ w₂ hne hline T₁, hu => by
    by_cases hw₁ : varNorm (quotientVar p w₁ v) < m
    · right
      refine ⟨(k, 0), mem_addQuotientFrontierReachable.mpr
        ⟨mem_addQuotientFrontier.mpr ⟨by rw [hline], hu, by rwa [gateChild_add_zero hline]⟩,
          RightReachable.refl p (.gate k), by rw [gateChild_add_zero hline]; exact ⟨T₁⟩⟩,
        fun i => ?_⟩
      rw [quotientVar_self, Pi.zero_apply, zero_add, gateChild_add_zero hline]
      exact T₁.degVec_le_quotientVar i
    · push Not at hw₁
      rcases snippedParseTree_frontier_factor p hm T₁ hw₁ with ⟨k', hk', hdeg⟩ | ⟨kb, hkb, hdeg⟩
      · obtain ⟨hk'f, hreach1, hreach2⟩ := mem_mulQuotientFrontierReachable.mp hk'
        left
        refine ⟨k', mem_mulQuotientFrontierReachable.mpr ⟨hk'f,
          RightReachable.trans (rightReachable_add_children p k hline).1 hreach1, hreach2⟩,
          fun i => ?_⟩
        have hq : quotientVar p w₁ (.gate k') i ≤ quotientVar p (.gate k) (.gate k') i :=
          quotientVar_le_of_rightReachable p (rightReachable_add_children p k hline).1 i
        have hi := hdeg i
        change T₁.degVec i ≤ _
        omega
      · obtain ⟨hkbf, hreach1, hreach2⟩ := mem_addQuotientFrontierReachable.mp hkb
        right
        refine ⟨kb, mem_addQuotientFrontierReachable.mpr ⟨hkbf,
          RightReachable.trans (rightReachable_add_children p k hline).1 hreach1, hreach2⟩,
          fun i => ?_⟩
        have hq : quotientVar p w₁ (.gate kb.1) i ≤ quotientVar p (.gate k) (.gate kb.1) i :=
          quotientVar_le_of_rightReachable p (rightReachable_add_children p k hline).1 i
        have hi := hdeg i
        change T₁.degVec i ≤ _
        omega
  | .gate k, .addRight _ w₁ w₂ hne hline T₂, hu => by
    by_cases hw₂ : varNorm (quotientVar p w₂ v) < m
    · right
      refine ⟨(k, 1), mem_addQuotientFrontierReachable.mpr
        ⟨mem_addQuotientFrontier.mpr ⟨by rw [hline], hu, by rwa [gateChild_add_one hline]⟩,
          RightReachable.refl p (.gate k), by rw [gateChild_add_one hline]; exact ⟨T₂⟩⟩,
        fun i => ?_⟩
      rw [quotientVar_self, Pi.zero_apply, zero_add, gateChild_add_one hline]
      exact T₂.degVec_le_quotientVar i
    · push Not at hw₂
      rcases snippedParseTree_frontier_factor p hm T₂ hw₂ with ⟨k', hk', hdeg⟩ | ⟨kb, hkb, hdeg⟩
      · obtain ⟨hk'f, hreach1, hreach2⟩ := mem_mulQuotientFrontierReachable.mp hk'
        left
        refine ⟨k', mem_mulQuotientFrontierReachable.mpr ⟨hk'f,
          RightReachable.trans (rightReachable_add_children p k hline).2 hreach1, hreach2⟩,
          fun i => ?_⟩
        have hq : quotientVar p w₂ (.gate k') i ≤ quotientVar p (.gate k) (.gate k') i :=
          quotientVar_le_of_rightReachable p (rightReachable_add_children p k hline).2 i
        have hi := hdeg i
        change T₂.degVec i ≤ _
        omega
      · obtain ⟨hkbf, hreach1, hreach2⟩ := mem_addQuotientFrontierReachable.mp hkb
        right
        refine ⟨kb, mem_addQuotientFrontierReachable.mpr ⟨hkbf,
          RightReachable.trans (rightReachable_add_children p k hline).2 hreach1, hreach2⟩,
          fun i => ?_⟩
        have hq : quotientVar p w₂ (.gate kb.1) i ≤ quotientVar p (.gate k) (.gate kb.1) i :=
          quotientVar_le_of_rightReachable p (rightReachable_add_children p k hline).2 i
        have hi := hdeg i
        change T₂.degVec i ≤ _
        omega
  | .gate k, .mul _ w₁ w₂ hne hline T₁ T₂, hu => by
    by_cases hw₂ : varNorm (quotientVar p w₂ v) < m
    · left
      refine ⟨k, mem_mulQuotientFrontierReachable.mpr
        ⟨mem_mulQuotientFrontier.mpr ⟨by rw [hline], hu, by rwa [gateChild_mul_one hline]⟩,
          RightReachable.refl p (.gate k), by rw [gateChild_mul_one hline]; exact ⟨T₂⟩⟩,
        fun i => ?_⟩
      rw [quotientVar_self, Pi.zero_apply, zero_add, gateChild_mul_zero hline,
        gateChild_mul_one hline]
      exact Nat.add_le_add (T₁.degVec_le_wireVar i) (T₂.degVec_le_quotientVar i)
    · push Not at hw₂
      have hlt2 := (wireRank_lt_of_line_mul p k hline).2
      rcases snippedParseTree_frontier_factor p hm T₂ hw₂ with ⟨k', hk', hdeg⟩ | ⟨kb, hkb, hdeg⟩
      · obtain ⟨hk'f, hreach1, hreach2⟩ := mem_mulQuotientFrontierReachable.mp hk'
        have hne' : Wire.gate (inputCount := n) k ≠ Wire.gate k' := by
          intro heq
          obtain ⟨T_r⟩ := hreach1
          have hle := T_r.wireRank_le
          rw [← heq] at hle
          omega
        left
        refine ⟨k', mem_mulQuotientFrontierReachable.mpr ⟨hk'f,
          RightReachable.trans (rightReachable_mul_right p k hline) hreach1, hreach2⟩,
          fun i => ?_⟩
        have hq : quotientVar p (.gate k) (.gate k') i =
            wireVar p w₁ i + quotientVar p w₂ (.gate k') i :=
          congrFun (quotientVar_mul_of_rightReachable p k (.gate k') w₁ w₂
            hne' hline hreach1) i
        have h1 : T₁.degVec i ≤ wireVar p w₁ i := T₁.degVec_le_wireVar i
        have h2 := hdeg i
        change T₁.degVec i + T₂.degVec i ≤ _
        omega
      · obtain ⟨hkbf, hreach1, hreach2⟩ := mem_addQuotientFrontierReachable.mp hkb
        have hne' : Wire.gate (inputCount := n) k ≠ Wire.gate kb.1 := by
          intro heq
          obtain ⟨T_r⟩ := hreach1
          have hle := T_r.wireRank_le
          rw [← heq] at hle
          omega
        right
        refine ⟨kb, mem_addQuotientFrontierReachable.mpr ⟨hkbf,
          RightReachable.trans (rightReachable_mul_right p k hline) hreach1, hreach2⟩,
          fun i => ?_⟩
        have hq : quotientVar p (.gate k) (.gate kb.1) i =
            wireVar p w₁ i + quotientVar p w₂ (.gate kb.1) i :=
          congrFun (quotientVar_mul_of_rightReachable p k (.gate kb.1) w₁ w₂
            hne' hline hreach1) i
        have h1 : T₁.degVec i ≤ wireVar p w₁ i := T₁.degVec_le_wireVar i
        have h2 := hdeg i
        change T₁.degVec i + T₂.degVec i ≤ _
        omega

/-! ### Virtual nodes (`[k]` and `[k : j]`), rank ordering, and balanced term specifications -/

/-- Virtual nodes of the balanced circuit: gate nodes `inl k` (`[k]`) and gate-pair quotient nodes
`inr (k, j)` (`[k : j]`). Cardinality is `g + g²`, independent of `n`. -/
abbrev BalNode (g : ℕ) := Fin g ⊕ (Fin g × Fin g)

/-- The cardinality of `BalNode g` is `g + g ^ 2`. -/
theorem card_balNode (g : ℕ) : Fintype.card (BalNode g) = g + g ^ 2 := by
  simp [BalNode, Fintype.card_sum, Fintype.card_prod, sq]

/-- References used inside balanced product terms: either an input variable or a virtual node. -/
abbrev BalRef (n g : ℕ) := Fin n ⊕ BalNode g

/-- The polynomial represented by a virtual node. -/
@[expose] noncomputable def balNodePoly [CommSemiring K] (p : Program (arithSignature K) n g) :
    BalNode g → MvPolynomial (Fin n) K
  | .inl k => wirePoly p (.gate k)
  | .inr (k, j) => gateQuotient p (.gate k) (.gate j)

/-- `balNodePoly` on a gate wire node. -/
@[simp] theorem balNodePoly_inl [CommSemiring K] (p : Program (arithSignature K) n g) (k : Fin g) :
    balNodePoly p (.inl k) = wirePoly p (.gate k) := by
  rfl

/-- `balNodePoly` on a gate-pair quotient node. -/
@[simp] theorem balNodePoly_inr [CommSemiring K] (p : Program (arithSignature K) n g)
    (k j : Fin g) :
    balNodePoly p (.inr (k, j)) = gateQuotient p (.gate k) (.gate j) := by
  rfl

/-- The formal degree vector represented by a virtual node. -/
@[expose] noncomputable def balNodeVar (p : Program (arithSignature K) n g) :
    BalNode g → (Fin n → ℕ)
  | .inl k => wireVar p (.gate k)
  | .inr (k, j) => quotientVar p (.gate k) (.gate j)

/-- `balNodeVar` on a gate wire node. -/
@[simp] theorem balNodeVar_inl (p : Program (arithSignature K) n g) (k : Fin g) :
    balNodeVar p (.inl k) = wireVar p (.gate k) := by
  rfl

/-- `balNodeVar` on a gate-pair quotient node. -/
@[simp] theorem balNodeVar_inr (p : Program (arithSignature K) n g) (k j : Fin g) :
    balNodeVar p (.inr (k, j)) = quotientVar p (.gate k) (.gate j) := by
  rfl

/-- Topological rank of a virtual node: `2 * |Var(k)|` for wire nodes and `2 * |Var(k : j)| + 1`
for quotient nodes. Every factor of a balanced decomposition of `N` with `|Var(N)| ≥ 2` has
strictly smaller `balNodeRank`. -/
noncomputable def balNodeRank (p : Program (arithSignature K) n g) : BalNode g → ℕ
  | .inl k => 2 * varNorm (wireVar p (.gate k))
  | .inr (k, j) => 2 * varNorm (quotientVar p (.gate k) (.gate j)) + 1

/-- The polynomial represented by a balanced factor reference. -/
@[expose] noncomputable def balRefPoly [CommSemiring K] (p : Program (arithSignature K) n g) :
    BalRef n g → MvPolynomial (Fin n) K
  | .inl i => MvPolynomial.X i
  | .inr N => balNodePoly p N

/-- `balRefPoly` on an input variable reference. -/
@[simp] theorem balRefPoly_inl [CommSemiring K] (p : Program (arithSignature K) n g) (i : Fin n) :
    balRefPoly p (.inl i) = MvPolynomial.X i := by
  rfl

/-- `balRefPoly` on a virtual node reference. -/
@[simp] theorem balRefPoly_inr [CommSemiring K] (p : Program (arithSignature K) n g)
    (N : BalNode g) :
    balRefPoly p (.inr N) = balNodePoly p N := by
  rfl

/-- The formal degree vector represented by a balanced factor reference. -/
@[expose] noncomputable def balRefVar (p : Program (arithSignature K) n g) :
    BalRef n g → (Fin n → ℕ)
  | .inl i => Pi.single i 1
  | .inr N => balNodeVar p N

/-- `balRefVar` on an input variable reference. -/
@[simp] theorem balRefVar_inl (p : Program (arithSignature K) n g) (i : Fin n) :
    balRefVar p (.inl i) = Pi.single i 1 := by
  rfl

/-- `balRefVar` on a virtual node reference. -/
@[simp] theorem balRefVar_inr (p : Program (arithSignature K) n g) (N : BalNode g) :
    balRefVar p (.inr N) = balNodeVar p N := by
  rfl

private def balRefOfWire : Wire n g → BalRef n g
  | .input i => .inl i
  | .gate k => .inr (.inl k)

private theorem balRefPoly_ofWire [CommSemiring K] (p : Program (arithSignature K) n g)
    (w : Wire n g) : balRefPoly p (balRefOfWire w) = wirePoly p w := by
  cases w <;> simp [balRefOfWire]

private theorem balRefVar_ofWire (p : Program (arithSignature K) n g) (w : Wire n g) :
    balRefVar p (balRefOfWire w) = wireVar p w := by
  cases w <;> simp [balRefOfWire]

/-- Any virtual node `N'` with `2 * |Var(N')| ≤ |Var(N)|` and `|Var(N)| ≥ 2` has strictly smaller
`balNodeRank` than `N`. -/
theorem balNodeRank_lt_of_two_mul_le (p : Program (arithSignature K) n g)
    {N N' : BalNode g} (hN : 2 ≤ varNorm (balNodeVar p N))
    (hle : 2 * varNorm (balNodeVar p N') ≤ varNorm (balNodeVar p N)) :
    balNodeRank p N' < balNodeRank p N := by
  cases N with
  | inl k =>
    cases N' with
    | inl k' => dsimp only [balNodeRank, balNodeVar] at hN hle ⊢; omega
    | inr kj => dsimp only [balNodeRank, balNodeVar] at hN hle ⊢; omega
  | inr kj =>
    cases N' with
    | inl k' => dsimp only [balNodeRank, balNodeVar] at hN hle ⊢; omega
    | inr kj' => dsimp only [balNodeRank, balNodeVar] at hN hle ⊢; omega

/-- Balanced frontier product terms for a wire node `k` with `|Var(k)| ≥ 2`. -/
theorem exists_wire_balanced_terms [CommSemiring K]
    (p : Program (arithSignature K) n g) (hrh : IsRightHeavy p) (k : Fin g)
    (hk : 2 ≤ varNorm (wireVar p (.gate k))) :
    ∃ terms : List (List (BalRef n g)),
      terms.length ≤ 3 * g ∧
      wirePoly p (.gate k) = (terms.map fun fs => (fs.map (balRefPoly p)).prod).sum ∧
      (∀ fs ∈ terms,
        fs.length ≤ 3 ∧
        (∀ i : Fin n, (fs.map fun r => balRefVar p r i).sum ≤ wireVar p (.gate k) i) ∧
        (∀ r ∈ fs, 2 * varNorm (balRefVar p r) ≤ varNorm (wireVar p (.gate k)))) ∧
      (∀ i : Fin n, ∃ fs ∈ terms, wireVar p (.gate k) i ≤
        (fs.map fun r => balRefVar p r i).sum) := by
  classical
  set t := varNorm (wireVar p (.gate k))
  set m := t / 2 + 1
  have hm2 : 2 ≤ m := by omega
  have hmt : m ≤ t := by omega
  let mulL := (mulFrontierReachable p m (.gate k)).toList
  let addL := (addFrontierReachable p m (.gate k)).toList
  let termsMul : List (List (BalRef n g)) :=
    mulL.map fun k' =>
      [.inr (.inr (k, k')), balRefOfWire (gateChild p k' 0), balRefOfWire (gateChild p k' 1)]
  let termsAdd : List (List (BalRef n g)) :=
    addL.map fun kb =>
      [.inr (.inr (k, kb.1)), balRefOfWire (gateChild p kb.1 kb.2)]
  refine ⟨termsMul ++ termsAdd, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append]
    have h1 : termsMul.length ≤ g := by
      simpa [termsMul, mulL] using card_mulFrontierReachable_le p m (.gate k)
    have h2 : termsAdd.length ≤ 2 * g := by
      simpa [termsAdd, addL] using card_addFrontierReachable_le p m (.gate k)
    omega
  · rw [frontier_decomp_wire_reachable p hm2 hmt, List.map_append, List.sum_append]
    congr 1
    · simp only [termsMul, List.map_map, Function.comp_def, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, balRefPoly_inr, balNodePoly_inr, balRefPoly_ofWire]
      have hsum : (mulL.map fun k' => gateQuotient p (.gate k) (.gate k') *
          (wirePoly p (gateChild p k' 0) * wirePoly p (gateChild p k' 1))).sum =
          ∑ k' ∈ mulFrontierReachable p m (.gate k),
            gateQuotient p (.gate k) (.gate k') *
              (wirePoly p (gateChild p k' 0) * wirePoly p (gateChild p k' 1)) := by
        simp [mulL]
      rw [hsum]
      refine Finset.sum_congr rfl fun k' _ => mul_assoc _ _ _
    · simp only [termsAdd, List.map_map, Function.comp_def, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, balRefPoly_inr, balNodePoly_inr, balRefPoly_ofWire]
      simp [addL]
  · intro fs hfs
    rcases List.mem_append.mp hfs with hm_mem | ha_mem
    · obtain ⟨k', hk'_list, rfl⟩ := List.mem_map.mp hm_mem
      have hk' := Finset.mem_toList.mp hk'_list
      obtain ⟨hk'f, hreach⟩ := mem_mulFrontierReachable.mp hk'
      obtain ⟨hop, hk'ge, hk'lt⟩ := mem_mulFrontier.mp hk'f
      obtain ⟨w₁, w₂, hline⟩ := line_eq_mul_vec hop
      have hc0 := gateChild_mul_zero hline
      have hc1 := gateChild_mul_one hline
      have hrh_k' : varNorm (wireVar p w₁) ≤ varNorm (wireVar p w₂) := hrh k' w₁ w₂ hline
      have hobs16 := quotientVar_add_wireVar_le p hreach
      have hnorm_sum : varNorm (quotientVar p (.gate k) (.gate k')) +
          varNorm (wireVar p (.gate k')) ≤ t := by
        rw [← varNorm_add]
        exact varNorm_mono hobs16
      refine ⟨by simp, fun i => ?_, fun r hr => ?_⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          balRefVar_inr, balNodeVar_inr, balRefVar_ofWire, hc0, hc1]
        have hmul := congrFun (wireVar_mul p k' w₁ w₂ hline) i
        rw [Pi.add_apply] at hmul
        have h16 : quotientVar p (.gate k) (.gate k') i + wireVar p (.gate k') i ≤
            wireVar p (.gate k) i := hobs16 i
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · simp only [balRefVar_inr, balNodeVar_inr]; omega
        · rw [balRefVar_ofWire, hc0]; rw [hc1] at hk'lt; omega
        · rw [balRefVar_ofWire, hc1]; rw [hc1] at hk'lt; omega
    · obtain ⟨⟨k₁, b⟩, hkb_list, rfl⟩ := List.mem_map.mp ha_mem
      have hkb := Finset.mem_toList.mp hkb_list
      obtain ⟨hkbf, hreach⟩ := mem_addFrontierReachable.mp hkb
      obtain ⟨hop, hkbge, hkblt⟩ := mem_addFrontier.mp hkbf
      dsimp only at hreach hop hkbge hkblt
      obtain ⟨w₁, w₂, hline⟩ := line_eq_add_vec hop
      have hobs16 := quotientVar_add_wireVar_le p hreach
      have hnorm_sum : varNorm (quotientVar p (.gate k) (.gate k₁)) +
          varNorm (wireVar p (.gate k₁)) ≤ t := by
        rw [← varNorm_add]
        exact varNorm_mono hobs16
      refine ⟨by simp, fun i => ?_, fun r hr => ?_⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          balRefVar_inr, balNodeVar_inr, balRefVar_ofWire]
        have hchild : wireVar p (gateChild p k₁ b) i ≤ wireVar p (.gate k₁) i := by
          have ha := wireVar_add p k₁ w₁ w₂ hline i
          fin_cases b
          · change wireVar p (gateChild p k₁ 0) i ≤ _
            rw [gateChild_add_zero hline]; exact (le_max_left _ _).trans ha.ge
          · change wireVar p (gateChild p k₁ 1) i ≤ _
            rw [gateChild_add_one hline]; exact (le_max_right _ _).trans ha.ge
        have h16 : quotientVar p (.gate k) (.gate k₁) i + wireVar p (.gate k₁) i ≤
            wireVar p (.gate k) i := hobs16 i
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · simp only [balRefVar_inr, balNodeVar_inr]; omega
        · rw [balRefVar_ofWire]; omega
  · intro i
    let _ := parseTreeFintype p (.gate k)
    have _ := parseTree_nonempty p (.gate k)
    rw [wireVar_eq_sup]
    obtain ⟨T, -, hT⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun T : ParseTree p (.gate k) => T.degVec i)
    rw [hT]
    rcases parseTree_frontier_factor p hm2 T hmt with ⟨k', hk', hdeg⟩ | ⟨kb, hkb, hdeg⟩
    · refine ⟨[.inr (.inr (k, k')), balRefOfWire (gateChild p k' 0),
        balRefOfWire (gateChild p k' 1)],
        List.mem_append_left _ (List.mem_map.mpr ⟨k', Finset.mem_toList.mpr hk', rfl⟩), ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        balRefVar_inr, balNodeVar_inr, balRefVar_ofWire]
      have := hdeg i
      omega
    · refine ⟨[.inr (.inr (k, kb.1)), balRefOfWire (gateChild p kb.1 kb.2)],
        List.mem_append_right _ (List.mem_map.mpr ⟨kb, Finset.mem_toList.mpr hkb, rfl⟩), ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        balRefVar_inr, balNodeVar_inr, balRefVar_ofWire]
      exact hdeg i

/-- Every wire that can reach a gate wire `.gate j` along rightmost paths is itself a gate wire. -/
private theorem exists_gate_of_rightReachable_gate (p : Program (arithSignature K) n g)
    {w : Wire n g} {j : Fin g} (h : RightReachable p w (.gate j)) :
    ∃ k : Fin g, w = .gate k := by
  cases w with
  | gate k => exact ⟨k, rfl⟩
  | input i =>
    exact absurd h (not_rightReachable_input_of_ne p i (v := .gate j) (by simp))

private theorem list_sum_map_le_const {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ)
    (h : ∀ x ∈ l, f x ≤ c) : (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := h a List.mem_cons_self
    have hl := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    nlinarith

private theorem list_sum_flatMap {α β R : Type*} [AddCommMonoid R] (l : List α) (f : α → List β)
    (g : β → R) : ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [ih]

/-- Every wire with `2 ≤ |Var(w)|` is a gate wire. -/
private theorem exists_gate_of_two_le_varNorm (p : Program (arithSignature K) n g)
    {w : Wire n g} (hw : 2 ≤ varNorm (wireVar p w)) :
    ∃ k : Fin g, w = .gate k := by
  cases w with
  | gate k => exact ⟨k, rfl⟩
  | input i =>
    have h1 : varNorm (wireVar p (.input i)) = 1 := by simp
    omega

/-- Balanced frontier product terms for a quotient node `(k, j)` with `|Var(k : j)| ≥ 2`. -/
theorem exists_quotient_balanced_terms [CommSemiring K]
    (p : Program (arithSignature K) n g) (hrh : IsRightHeavy p) (k j : Fin g)
    (hkj : 2 ≤ varNorm (quotientVar p (.gate k) (.gate j))) :
    ∃ terms : List (List (BalRef n g)),
      terms.length ≤ 3 * g ^ 2 + 3 * g ∧
      gateQuotient p (.gate k) (.gate j) =
        (terms.map fun fs => (fs.map (balRefPoly p)).prod).sum ∧
      (∀ fs ∈ terms,
        fs.length ≤ 5 ∧
        (∀ i : Fin n, (fs.map fun r => balRefVar p r i).sum ≤
          quotientVar p (.gate k) (.gate j) i) ∧
        (∀ r ∈ fs, 2 * varNorm (balRefVar p r) ≤
          varNorm (quotientVar p (.gate k) (.gate j)))) ∧
      (∀ i : Fin n, ∃ fs ∈ terms, quotientVar p (.gate k) (.gate j) i ≤
        (fs.map fun r => balRefVar p r i).sum) := by
  classical
  set t := varNorm (quotientVar p (.gate k) (.gate j))
  set m := t / 2 + 1
  have hm1 : 1 ≤ m := by omega
  have hmt : m ≤ t := by omega
  let mulL := (mulQuotientFrontierReachable p m (.gate k) (.gate j)).toList
  let addL := (addQuotientFrontierReachable p m (.gate k) (.gate j)).toList
  -- For each `k' ∈ mulL`, build its `≤ max 1 (3 * g)` expanded product terms of length `≤ 5`.
  have hmul_expand : ∀ k' ∈ mulQuotientFrontierReachable p m (.gate k) (.gate j),
      ∃ ts : List (List (BalRef n g)),
        ts.length ≤ 3 * g + 1 ∧
        gateQuotient p (.gate k) (.gate k') * wirePoly p (gateChild p k' 0) *
          gateQuotient p (gateChild p k' 1) (.gate j) =
          (ts.map fun fs => (fs.map (balRefPoly p)).prod).sum ∧
        (∀ fs ∈ ts,
          fs.length ≤ 5 ∧
          (∀ i : Fin n, (fs.map fun r => balRefVar p r i).sum ≤
            quotientVar p (.gate k) (.gate j) i) ∧
          (∀ r ∈ fs, 2 * varNorm (balRefVar p r) ≤ t)) ∧
        (∀ i : Fin n, ∃ fs ∈ ts,
          quotientVar p (.gate k) (.gate k') i + wireVar p (gateChild p k' 0) i +
            quotientVar p (gateChild p k' 1) (.gate j) i ≤
            (fs.map fun r => balRefVar p r i).sum) := by
    intro k' hk'
    obtain ⟨hk'f, hreach1, hreach2⟩ := mem_mulQuotientFrontierReachable.mp hk'
    obtain ⟨hop, hk'ge, hk'lt⟩ := mem_mulQuotientFrontier.mp hk'f
    obtain ⟨w₁, w₂, hline⟩ := line_eq_mul_vec hop
    have hc0 := gateChild_mul_zero hline
    have hc1 := gateChild_mul_one hline
    have hreach2' : RightReachable p w₂ (.gate j) := by rwa [← hc1]
    obtain ⟨j₂, hj₂⟩ := exists_gate_of_rightReachable_gate p hreach2'
    have hne_k'j : Wire.gate (inputCount := n) k' ≠ Wire.gate j := by
      intro heq
      rw [heq, quotientVar_self] at hk'ge
      simp at hk'ge
    have hqmul := quotientVar_mul_of_rightReachable p k' (.gate j) w₁ w₂ hne_k'j hline hreach2'
    have hreach_k'j : RightReachable p (.gate k') (.gate j) :=
      RightReachable.trans (rightReachable_mul_right p k' hline) hreach2'
    have hobs16 := quotientVar_add_quotientVar_le p hreach1 hreach_k'j
    have hsum_le : ∀ i : Fin n,
        quotientVar p (.gate k) (.gate k') i + wireVar p w₁ i + quotientVar p w₂ (.gate j) i ≤
          quotientVar p (.gate k) (.gate j) i := by
      intro i
      have h1 : quotientVar p (.gate k) (.gate k') i + quotientVar p (.gate k') (.gate j) i ≤
          quotientVar p (.gate k) (.gate j) i := hobs16 i
      have h2 : quotientVar p (.gate k') (.gate j) i =
          wireVar p w₁ i + quotientVar p w₂ (.gate j) i := congrFun hqmul i
      omega
    have hnorm_sum : varNorm (quotientVar p (.gate k) (.gate k')) +
        varNorm (quotientVar p (.gate k') (.gate j)) ≤ t := by
      rw [← varNorm_add]
      exact varNorm_mono hobs16
    have hw₁_le_t : varNorm (wireVar p w₁) ≤ t := by
      have hqnorm : varNorm (wireVar p w₁) ≤ varNorm (quotientVar p (.gate k') (.gate j)) := by
        rw [hqmul, varNorm_add]; omega
      omega
    by_cases hsmall : 2 * varNorm (wireVar p w₁) ≤ t
    · refine ⟨[[.inr (.inr (k, k')), balRefOfWire w₁, .inr (.inr (j₂, j))]],
        by simp, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          List.prod_cons, List.prod_nil, mul_one, balRefPoly_inr, balNodePoly_inr,
          balRefPoly_ofWire, hc0, hc1, hj₂]
        ring
      · intro fs hfs
        simp only [List.mem_singleton] at hfs
        subst hfs
        refine ⟨by simp, fun i => ?_, fun r hr => ?_⟩
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            balRefVar_inr, balNodeVar_inr, balRefVar_ofWire, ← hj₂]
          have := hsum_le i; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · simp only [balRefVar_inr, balNodeVar_inr]; omega
          · rw [balRefVar_ofWire]; exact hsmall
          · simp only [balRefVar_inr, balNodeVar_inr]; rw [← hj₂]; rw [hc1] at hk'lt; omega
      · intro i
        refine ⟨[.inr (.inr (k, k')), balRefOfWire w₁, .inr (.inr (j₂, j))],
          List.mem_singleton_self _, ?_⟩
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          balRefVar_inr, balNodeVar_inr, balRefVar_ofWire, hc0, hc1, hj₂]
        omega
    · have hw₁_ge2 : 2 ≤ varNorm (wireVar p w₁) := by omega
      obtain ⟨k₁, rfl⟩ := exists_gate_of_two_le_varNorm p hw₁_ge2
      obtain ⟨wterms, hwlen, hwpoly, hwprops, hwsup⟩ :=
        exists_wire_balanced_terms p hrh k₁ hw₁_ge2
      refine ⟨wterms.map fun fs => [.inr (.inr (k, k'))] ++ fs ++ [.inr (.inr (j₂, j))],
        by simpa using hwlen.trans (Nat.le_succ _), ?_, ?_, ?_⟩
      · rw [hc0, hc1, hj₂, hwpoly, List.map_map]
        have hdist : ∀ (ls : List (List (BalRef n g))),
            gateQuotient p (.gate k) (.gate k') *
              (ls.map fun fs => (fs.map (balRefPoly p)).prod).sum *
              gateQuotient p (.gate j₂) (.gate j) =
            (ls.map fun fs =>
              (([Sum.inr (Sum.inr (k, k'))] ++ fs ++ [Sum.inr (Sum.inr (j₂, j))]).map
                (balRefPoly p)).prod).sum := by
          intro ls
          induction ls with
          | nil => simp
          | cons fs rest ih =>
            simp only [List.map_cons, List.sum_cons, List.map_append, List.prod_append,
              List.map_nil, List.prod_cons, List.prod_nil, mul_one, balRefPoly_inr,
              balNodePoly_inr] at ih ⊢
            rw [← ih]
            ring
        exact hdist wterms
      · intro fs hfs
        obtain ⟨fs', hfs', rfl⟩ := List.mem_map.mp hfs
        obtain ⟨hflen, hfvar, hfsmall⟩ := hwprops fs' hfs'
        refine ⟨by simp; omega, fun i => ?_, fun r hr => ?_⟩
        · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero, balRefVar_inr, balNodeVar_inr, ← hj₂]
          have h1 := hfvar i
          have h2 := hsum_le i
          omega
        · simp only [List.mem_append, List.mem_singleton] at hr
          rcases hr with (rfl | hmem) | rfl
          · simp only [balRefVar_inr, balNodeVar_inr]; omega
          · have h1 := hfsmall r hmem; omega
          · simp only [balRefVar_inr, balNodeVar_inr]; rw [← hj₂]; rw [hc1] at hk'lt; omega
      · intro i
        obtain ⟨fs', hfs', hge⟩ := hwsup i
        refine ⟨[.inr (.inr (k, k'))] ++ fs' ++ [.inr (.inr (j₂, j))],
          List.mem_map.mpr ⟨fs', hfs', rfl⟩, ?_⟩
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, balRefVar_inr, balNodeVar_inr, hc0, hc1, hj₂]
        omega
  -- Assemble the `mul` terms (flatMapped over `mulL`) and `add` terms (mapped over `addL`).
  let mulTermsOf : Fin g → List (List (BalRef n g)) := fun k' =>
    if h : k' ∈ mulQuotientFrontierReachable p m (.gate k) (.gate j) then
      Classical.choose (hmul_expand k' h)
    else []
  let termsMul : List (List (BalRef n g)) := mulL.flatMap mulTermsOf
  let addTermOf : Fin g × Fin 2 → List (BalRef n g) := fun kb =>
    if h : kb ∈ addQuotientFrontierReachable p m (.gate k) (.gate j) then
      let hreach2 := (mem_addQuotientFrontierReachable.mp h).2.2
      let j₂ := Classical.choose (exists_gate_of_rightReachable_gate p hreach2)
      [.inr (.inr (k, kb.1)), .inr (.inr (j₂, j))]
    else []
  let termsAdd : List (List (BalRef n g)) := addL.map addTermOf
  refine ⟨termsMul ++ termsAdd, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append]
    have hmul_len : termsMul.length ≤ g * (3 * g + 1) := by
      have h1 : termsMul.length ≤ mulL.length * (3 * g + 1) := by
        dsimp only [termsMul]
        rw [List.length_flatMap]
        refine list_sum_map_le_const mulL (fun k' => (mulTermsOf k').length) (3 * g + 1) ?_
        intro k' hk'
        have hk'm : k' ∈ mulQuotientFrontierReachable p m (.gate k) (.gate j) :=
          Finset.mem_toList.mp hk'
        simp only [mulTermsOf, hk'm, ↓reduceDIte]
        exact (Classical.choose_spec (hmul_expand k' hk'm)).1
      have h2 : mulL.length ≤ g := by
        simpa [mulL] using card_mulQuotientFrontierReachable_le p m (.gate k) (.gate j)
      exact h1.trans (Nat.mul_le_mul_right _ h2)
    have hadd_len : termsAdd.length ≤ 2 * g := by
      simpa [termsAdd, addL] using card_addQuotientFrontierReachable_le p m (.gate k) (.gate j)
    nlinarith
  · rw [frontier_decomp_quotient_reachable p hm1 hmt, List.map_append, List.sum_append]
    congr 1
    · have hflat : (termsMul.map fun fs => (fs.map (balRefPoly p)).prod).sum =
          (mulL.map fun k' => ((mulTermsOf k').map fun fs =>
            (fs.map (balRefPoly p)).prod).sum).sum :=
        list_sum_flatMap mulL mulTermsOf fun fs => (fs.map (balRefPoly p)).prod
      rw [hflat]
      have hcongr : (mulL.map fun k' => ((mulTermsOf k').map fun fs =>
            (fs.map (balRefPoly p)).prod).sum) =
          mulL.map fun k' => gateQuotient p (.gate k) (.gate k') *
            wirePoly p (gateChild p k' 0) * gateQuotient p (gateChild p k' 1) (.gate j) := by
        refine List.map_congr_left fun k' hk' => ?_
        have hk'm := Finset.mem_toList.mp hk'
        simp only [mulTermsOf, hk'm, ↓reduceDIte]
        exact (Classical.choose_spec (hmul_expand k' hk'm)).2.1.symm
      rw [hcongr]
      simp [mulL]
    · have hcongr : (termsAdd.map fun fs => (fs.map (balRefPoly p)).prod) =
          addL.map fun kb => gateQuotient p (.gate k) (.gate kb.1) *
            gateQuotient p (gateChild p kb.1 kb.2) (.gate j) := by
        dsimp only [termsAdd]
        rw [List.map_map]
        refine List.map_congr_left fun kb hkb => ?_
        have hkbm := Finset.mem_toList.mp hkb
        simp only [Function.comp_apply, addTermOf, hkbm, ↓reduceDIte, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one, balRefPoly_inr, balNodePoly_inr]
        have hj₂ := Classical.choose_spec (exists_gate_of_rightReachable_gate p
          (mem_addQuotientFrontierReachable.mp hkbm).2.2)
        rw [← hj₂]
      rw [hcongr]
      simp [addL]
  · intro fs hfs
    rcases List.mem_append.mp hfs with hm_mem | ha_mem
    · obtain ⟨k', hk'_list, hfs_mem⟩ := List.mem_flatMap.mp hm_mem
      have hk'm := Finset.mem_toList.mp hk'_list
      simp only [mulTermsOf, hk'm, ↓reduceDIte] at hfs_mem
      exact (Classical.choose_spec (hmul_expand k' hk'm)).2.2.1 fs hfs_mem
    · obtain ⟨⟨k₁, b⟩, hkb_list, rfl⟩ := List.mem_map.mp ha_mem
      have hkbm := Finset.mem_toList.mp hkb_list
      obtain ⟨hkbf, hreach1, hreach2⟩ := mem_addQuotientFrontierReachable.mp hkbm
      obtain ⟨hop, hkbge, hkblt⟩ := mem_addQuotientFrontier.mp hkbf
      dsimp only at hreach1 hreach2 hop hkbge hkblt
      obtain ⟨w₁, w₂, hline⟩ := line_eq_add_vec hop
      have hne_kbj : Wire.gate (inputCount := n) k₁ ≠ Wire.gate j := by
        intro heq
        rw [heq, quotientVar_self] at hkbge
        simp at hkbge
      have hreach_kbj : RightReachable p (.gate k₁) (.gate j) := by
        fin_cases b
        · change RightReachable p (gateChild p k₁ 0) (.gate j) at hreach2
          rw [gateChild_add_zero hline] at hreach2
          exact RightReachable.trans (rightReachable_add_children p k₁ hline).1 hreach2
        · change RightReachable p (gateChild p k₁ 1) (.gate j) at hreach2
          rw [gateChild_add_one hline] at hreach2
          exact RightReachable.trans (rightReachable_add_children p k₁ hline).2 hreach2
      have hobs16 := quotientVar_add_quotientVar_le p hreach1 hreach_kbj
      have hnorm_sum : varNorm (quotientVar p (.gate k) (.gate k₁)) +
          varNorm (quotientVar p (.gate k₁) (.gate j)) ≤ t := by
        rw [← varNorm_add]
        exact varNorm_mono hobs16
      have hj₂ := Classical.choose_spec (exists_gate_of_rightReachable_gate p hreach2)
      simp only [addTermOf, hkbm, ↓reduceDIte]
      refine ⟨by simp, fun i => ?_, fun r hr => ?_⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          balRefVar_inr, balNodeVar_inr, ← hj₂]
        have hchild : quotientVar p (gateChild p k₁ b) (.gate j) i ≤
            quotientVar p (.gate k₁) (.gate j) i := by
          have ha := quotientVar_add_of_ne p k₁ (.gate j) w₁ w₂ hne_kbj hline i
          fin_cases b
          · change quotientVar p (gateChild p k₁ 0) (.gate j) i ≤ _
            rw [gateChild_add_zero hline]; exact (le_max_left _ _).trans ha.ge
          · change quotientVar p (gateChild p k₁ 1) (.gate j) i ≤ _
            rw [gateChild_add_one hline]; exact (le_max_right _ _).trans ha.ge
        have h16 : quotientVar p (.gate k) (.gate k₁) i +
            quotientVar p (.gate k₁) (.gate j) i ≤ quotientVar p (.gate k) (.gate j) i :=
          hobs16 i
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · simp only [balRefVar_inr, balNodeVar_inr]; omega
        · simp only [balRefVar_inr, balNodeVar_inr]; rw [← hj₂]; omega
  · intro i
    have hreach_kj : RightReachable p (.gate k) (.gate j) := by
      by_contra hnr
      have h0 : varNorm (quotientVar p (.gate k) (.gate j)) = 0 := by
        rw [quotientVar_eq_zero_of_not_rightReachable p hnr]; simp
      omega
    let _ := snippedParseTreeFintype p (.gate j) (.gate k)
    have _ : Nonempty (SnippedParseTree p (.gate j) (.gate k)) := hreach_kj
    rw [quotientVar_eq_sup]
    obtain ⟨T, -, hT⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun T : SnippedParseTree p (.gate j) (.gate k) => T.degVec i)
    rw [hT]
    rcases snippedParseTree_frontier_factor p hm1 T hmt with ⟨k', hk', hdeg⟩ | ⟨kb, hkb, hdeg⟩
    · obtain ⟨fs, hfs, hfs_ge⟩ := (Classical.choose_spec (hmul_expand k' hk')).2.2.2 i
      refine ⟨fs, List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨k', Finset.mem_toList.mpr hk', by simpa [mulTermsOf, hk'] using hfs⟩), ?_⟩
      have := hdeg i
      omega
    · have hj₂ := Classical.choose_spec (exists_gate_of_rightReachable_gate p
        (mem_addQuotientFrontierReachable.mp hkb).2.2)
      refine ⟨addTermOf kb, List.mem_append_right _
        (List.mem_map.mpr ⟨kb, Finset.mem_toList.mpr hkb, rfl⟩), ?_⟩
      simp only [addTermOf, hkb, ↓reduceDIte, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, balRefVar_inr, balNodeVar_inr, ← hj₂]
      exact hdeg i


end Papers.lipics_icalp_2019_78

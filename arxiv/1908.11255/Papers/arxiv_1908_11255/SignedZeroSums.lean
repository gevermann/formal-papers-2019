module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vishesh Jain, "Quantitative invertibility of random matrices: a combinatorial perspective",
arXiv:1908.11255v3 (2021-09-03), https://arxiv.org/abs/1908.11255, published in Discrete Analysis
2021:10 (doi:10.19086/da.27994, published 2021-09-06). Original paper copyright (c) 2019-2021
Vishesh Jain, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.Kneser
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Coset.Card

/-!
# Cauchy–Davenport and Signed Zero-Sum Counts over `ZMod p × ZMod p`

Additive-combinatorial and signed zero-sum counting preliminaries over `ZMod p × ZMod p`:

- The Cauchy–Davenport lower bound on `ZMod p × ZMod p` derived from Kneser's theorem and
  Lagrange's theorem, together with its iterated-sumset corollary.
- The signed zero-solution count `rkCount` (counting `2k`-term signed sums equal to `0` with at
  least `(1 + α) k` distinct coordinates) and the upper bound comparing `rkCount v k (-1)` to
  `rkCount v k α`.

## Main declarations

- `cauchy_davenport_zmod_prod`,
  `cauchy_davenport_zmod_prod_real`: Cauchy–Davenport bound
  `min (p ^ 2) (#A + #B - p) ≤ #(A + B)` in `ZMod p × ZMod p`.
- `iterSumset`, `iterated_sumset_card_zmod_prod`: iterated
  sumsets and their cardinality lower bound in `ZMod p × ZMod p`.
- `signedSum`, `signedZeroSols`, `rkCount`:
  signed `2k`-sums and the count `R_k^α(v)` of solutions with at least `(1 + α) k` distinct
  indices.
- `rkCount_neg_one_le`: bound comparing `rkCount v k (-1)` to `rkCount v k α`.

## Source correspondence

- `main.tex` (`arXiv:1908.11255v3`):
  - Equation (8): `cauchy_davenport_zmod_prod`, `iterated_sumset_card_zmod_prod`.
  - Definition 5.2: `signedSum`, `signedZeroSols`, `rkCount`.
  - Lemma 5.3: `rkCount_neg_one_le`.

-/

public section

open scoped Pointwise

namespace Papers.arxiv_1908_11255

/-! ### Cauchy–Davenport on `ZMod p × ZMod p` -/

section CauchyDavenport

/-- Cauchy–Davenport theorem in `ZMod p × ZMod p` for prime `p`: any nonempty finite subsets
`A, B ⊆ ZMod p × ZMod p` satisfy `min (p ^ 2) (A.card + B.card - p) ≤ (A + B).card`. -/
theorem cauchy_davenport_zmod_prod {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p × ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    min (p ^ 2) (A.card + B.card - p) ≤ (A + B).card := by
  have hp : p.Prime := Fact.out
  have hAB : (A + B).Nonempty := hA.add hB
  set H := (A + B).addStabilizer
  have hkneser : A.card + B.card ≤ (A + B).card + H.card :=
    Finset.card_add_card_le_card_add_add_card_stabilizer hA hB
  have hH_dvd_AB : H.card ∣ (A + B).card := Finset.card_addStabilizer_dvd_card hAB
  have hH_dvd_G : H.card ∣ p ^ 2 := by
    rw [Finset.card_addStabilizer_eq_natCard hAB, Nat.card_eq_fintype_card]
    have hdvd :=
      AddSubgroup.card_addSubgroup_dvd_card (AddAction.stabilizer (ZMod p × ZMod p) (A + B))
    simpa [Nat.card_prod, ZMod.card, sq] using hdvd
  have hH_pos : 0 < H.card := Finset.card_addStabilizer_pos hAB
  rcases (Nat.dvd_prime_pow hp).mp hH_dvd_G with ⟨e, he, hHeq⟩
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2) with rfl | rfl | rfl
  · simp only [pow_zero] at hHeq
    have hp1 : 1 ≤ p := hp.one_le
    exact le_trans (min_le_right _ _) (by omega)
  · simp only [pow_one] at hHeq
    exact le_trans (min_le_right _ _) (by omega)
  · have hAB_pos : 0 < (A + B).card := hAB.card_pos
    have hp2_le : p ^ 2 ≤ (A + B).card := by
      rw [← hHeq]
      exact Nat.le_of_dvd hAB_pos hH_dvd_AB
    exact le_trans (min_le_left _ _) hp2_le

/-- Real-valued form of the Cauchy–Davenport theorem in `ZMod p × ZMod p`. -/
theorem cauchy_davenport_zmod_prod_real {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p × ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    min ((p : ℝ) ^ 2) ((A.card : ℝ) + (B.card : ℝ) - (p : ℝ)) ≤ ((A + B).card : ℝ) := by
  have hnat := cauchy_davenport_zmod_prod hA hB
  by_cases hle : p ^ 2 ≤ A.card + B.card - p
  · rw [min_eq_left hle] at hnat
    have hnatR : ((p : ℝ) ^ 2) ≤ ((A + B).card : ℝ) := by exact_mod_cast hnat
    exact le_trans (min_le_left _ _) hnatR
  · push Not at hle
    rw [min_eq_right hle.le] at hnat
    by_cases hp_le : p ≤ A.card + B.card
    · have hnatR : ((A.card : ℝ) + (B.card : ℝ) - (p : ℝ)) ≤ ((A + B).card : ℝ) := by
        have h1 : A.card + B.card ≤ (A + B).card + p := by omega
        have h2 : ((A.card : ℝ) + (B.card : ℝ)) ≤ ((A + B).card : ℝ) + (p : ℝ) := by
          exact_mod_cast h1
        linarith
      exact le_trans (min_le_right _ _) hnatR
    · have hneg : (A.card : ℝ) + (B.card : ℝ) - (p : ℝ) ≤ 0 := by
        have h1 : A.card + B.card ≤ p := by omega
        have h2 : ((A.card : ℝ) + (B.card : ℝ)) ≤ (p : ℝ) := by exact_mod_cast h1
        linarith
      exact le_trans (min_le_right _ _) (le_trans hneg (Nat.cast_nonneg _))

/-- The `t`-fold iterated sumset of a finset `A` in an additive commutative monoid, with
`iterSumset 0 A = {0}` and `iterSumset (t + 1) A = iterSumset t A + A`. -/
def iterSumset {G : Type*} [AddCommMonoid G] [DecidableEq G] : ℕ → Finset G → Finset G
  | 0, _ => {0}
  | t + 1, A => iterSumset t A + A

lemma iterSumset_def {G : Type*} [AddCommMonoid G] [DecidableEq G] (t : ℕ) (A : Finset G) :
    iterSumset (t + 1) A = iterSumset t A + A := by
  rfl

@[simp]
lemma iterSumset_zero {G : Type*} [AddCommMonoid G] [DecidableEq G] (A : Finset G) :
    iterSumset 0 A = {0} := by
  rfl

@[simp]
lemma iterSumset_one {G : Type*} [AddCommMonoid G] [DecidableEq G] (A : Finset G) :
    iterSumset 1 A = A := by
  rw [iterSumset_def, iterSumset_zero]
  ext x
  simp [Finset.mem_add]

lemma iterSumset_nonempty {G : Type*} [AddCommMonoid G] [DecidableEq G] {t : ℕ} {A : Finset G}
    (hA : A.Nonempty) : (iterSumset t A).Nonempty := by
  induction t with
  | zero => exact Finset.singleton_nonempty 0
  | succ t ih => exact ih.add hA

/-- Iterated Cauchy–Davenport lower bound in `ZMod p × ZMod p`: for `1 ≤ t` and nonempty
`A : Finset (ZMod p × ZMod p)`, `min (p ^ 2) (t * #A - t * p) ≤ #(iterSumset t A)`. -/
theorem iterated_sumset_card_zmod_prod {p : ℕ} [Fact p.Prime] {t : ℕ} (ht : 1 ≤ t)
    {A : Finset (ZMod p × ZMod p)} (hA : A.Nonempty) :
    min ((p : ℝ) ^ 2) ((t : ℝ) * (A.card : ℝ) - (t : ℝ) * (p : ℝ)) ≤
      ((iterSumset t A).card : ℝ) := by
  have hstrong : ∀ m : ℕ, 1 ≤ m →
      min ((p : ℝ) ^ 2) ((m : ℝ) * (A.card : ℝ) - ((m - 1 : ℕ) : ℝ) * (p : ℝ)) ≤
        ((iterSumset m A).card : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · simp only [Nat.reduceAdd, Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_one,
          one_mul, iterSumset_one]
        exact min_le_right _ _
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have hih := ih hm1
        have hcd := cauchy_davenport_zmod_prod_real (iterSumset_nonempty (t := m) hA) hA
        rw [← iterSumset_def] at hcd
        by_cases hfull : (p : ℝ) ^ 2 ≤ ((iterSumset m A).card : ℝ)
        · have hge : ((iterSumset m A).card : ℝ) ≤ ((iterSumset (m + 1) A).card : ℝ) := by
            obtain ⟨a, ha⟩ := hA
            have hsub : (iterSumset m A).image (· + a) ⊆ iterSumset (m + 1) A := by
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
              exact Finset.add_mem_add hy ha
            have hc := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ (add_left_injective a)] at hc
            exact_mod_cast hc
          exact le_trans (min_le_left _ _) (le_trans hfull hge)
        · have hmin_eq :
              min ((p : ℝ) ^ 2) ((m : ℝ) * (A.card : ℝ) - ((m - 1 : ℕ) : ℝ) * (p : ℝ)) =
                (m : ℝ) * (A.card : ℝ) - ((m - 1 : ℕ) : ℝ) * (p : ℝ) := by
            by_cases hcmp : (p : ℝ) ^ 2 ≤ (m : ℝ) * (A.card : ℝ) - ((m - 1 : ℕ) : ℝ) * (p : ℝ)
            · rw [min_eq_left hcmp] at hih
              exact absurd hih hfull
            · exact min_eq_right (le_of_not_ge hcmp)
          rw [hmin_eq] at hih
          have hsub_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
            have : (m - 1) + 1 = m := Nat.sub_add_cancel hm1
            exact_mod_cast this
          have hgoal :
              min ((p : ℝ) ^ 2) (((m + 1 : ℕ) : ℝ) * (A.card : ℝ) - ((m : ℕ) : ℝ) * (p : ℝ)) ≤
                min ((p : ℝ) ^ 2) (((iterSumset m A).card : ℝ) + (A.card : ℝ) - (p : ℝ)) := by
            apply min_le_min_left
            have hle_rhs :
                ((m + 1 : ℕ) : ℝ) * (A.card : ℝ) - ((m : ℕ) : ℝ) * (p : ℝ) ≤
                  ((iterSumset m A).card : ℝ) + (A.card : ℝ) - (p : ℝ) := by
              have hstep :
                  ((m + 1 : ℕ) : ℝ) * (A.card : ℝ) - ((m : ℕ) : ℝ) * (p : ℝ) =
                    (m : ℝ) * (A.card : ℝ) - ((m - 1 : ℕ) : ℝ) * (p : ℝ) +
                      (A.card : ℝ) - (p : ℝ) := by
                push_cast
                rw [← hsub_cast]
                ring
              linarith
            exact hle_rhs
          exact le_trans hgoal hcd
  refine le_trans (min_le_min_left _ ?_) (hstrong t ht)
  have ht_cast : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast Nat.sub_le t 1
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  nlinarith

end CauchyDavenport

/-! ### Signed zero-sum counts `R_k^α(v)` -/

section RkCount

/-- The signed `2k`-sum `∑ j, (± v (f j))` in `ZMod p × ZMod p`, where `ε j = true` selects
`+v (f j)` and `ε j = false` selects `-v (f j)`. -/
def signedSum {ι : Type*} {p : ℕ} (v : ι → ZMod p × ZMod p) (k : ℕ)
    (ε : Fin (2 * k) → Bool) (f : Fin (2 * k) → ι) : ZMod p × ZMod p :=
  ∑ j : Fin (2 * k), if ε j then v (f j) else -v (f j)

lemma signedSum_def {ι : Type*} {p : ℕ} (v : ι → ZMod p × ZMod p) (k : ℕ)
    (ε : Fin (2 * k) → Bool) (f : Fin (2 * k) → ι) :
    signedSum v k ε f = ∑ j : Fin (2 * k), if ε j then v (f j) else -v (f j) := by
  rfl

lemma signedSum_comp_equiv {ι : Type*} {p : ℕ} (v : ι → ZMod p × ZMod p) (k : ℕ)
    (ε : Fin (2 * k) → Bool) (f : Fin (2 * k) → ι) (σ : Equiv.Perm (Fin (2 * k))) :
    signedSum v k (ε ∘ σ) (f ∘ σ) = signedSum v k ε f := by
  rw [signedSum_def, signedSum_def]
  exact Equiv.sum_comp σ (fun j ↦ if ε j then v (f j) else -v (f j))

lemma signedSum_comp {ι₁ ι₂ : Type*} {p : ℕ} (v : ι₂ → ZMod p × ZMod p) (g : ι₁ → ι₂)
    (k : ℕ) (ε : Fin (2 * k) → Bool) (f : Fin (2 * k) → ι₁) :
    signedSum (v ∘ g) k ε f = signedSum v k ε (g ∘ f) := by
  rfl

/-- The finset of sign-index pairs `(ε, f)` satisfying `signedSum v k ε f = 0` and having at least
`(1 + α) * k` distinct indices in the image of `f`. -/
noncomputable def signedZeroSols {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (v : ι → ZMod p × ZMod p) (k : ℕ) (α : ℝ) :
    Finset ((Fin (2 * k) → Bool) × (Fin (2 * k) → ι)) := by
  classical
  exact Finset.univ.filter fun q ↦
    signedSum v k q.1 q.2 = 0 ∧ (1 + α) * (k : ℝ) ≤ ((Finset.univ.image q.2).card : ℝ)

lemma mem_signedZeroSols {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (v : ι → ZMod p × ZMod p) (k : ℕ) (α : ℝ)
    {q : (Fin (2 * k) → Bool) × (Fin (2 * k) → ι)} :
    q ∈ signedZeroSols v k α ↔
      signedSum v k q.1 q.2 = 0 ∧ (1 + α) * (k : ℝ) ≤ ((Finset.univ.image q.2).card : ℝ) := by
  classical
  simp [signedZeroSols]

/-- The count `R_k^α(v)` of sign-index pairs `(ε, f)` with `signedSum v k ε f = 0` and at least
`(1 + α) * k` distinct indices. -/
noncomputable def rkCount {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (v : ι → ZMod p × ZMod p) (k : ℕ) (α : ℝ) : ℕ :=
  (signedZeroSols v k α).card

lemma rkCount_def {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (v : ι → ZMod p × ZMod p) (k : ℕ) (α : ℝ) :
    rkCount v k α = (signedZeroSols v k α).card := by
  rfl

/-- At `α = -1`, `rkCount v k (-1)` counts all sign-index pairs with `signedSum v k ε f = 0`. -/
lemma rkCount_neg_one {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (v : ι → ZMod p × ZMod p) (k : ℕ) :
    rkCount v k (-1) =
      (Finset.univ.filter fun q : (Fin (2 * k) → Bool) × (Fin (2 * k) → ι) ↦
        signedSum v k q.1 q.2 = 0).card := by
  classical
  rw [rkCount_def]
  congr 1
  ext q
  simp only [mem_signedZeroSols, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact And.left
  · intro h
    refine ⟨h, ?_⟩
    norm_num

/-- `rkCount v k α` is antitone in `α`. -/
lemma rkCount_anti {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (v : ι → ZMod p × ZMod p) (k : ℕ) {α β : ℝ} (h : α ≤ β) :
    rkCount v k β ≤ rkCount v k α := by
  classical
  rw [rkCount_def, rkCount_def]
  apply Finset.card_le_card
  intro q hq
  rw [mem_signedZeroSols] at hq ⊢
  refine ⟨hq.1, le_trans ?_ hq.2⟩
  gcongr

/-- Total-space upper bound `rkCount v k α ≤ (2 * Fintype.card ι) ^ (2 * k)`. -/
lemma rkCount_le_total {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (v : ι → ZMod p × ZMod p) (k : ℕ) (α : ℝ) :
    rkCount v k α ≤ (2 * Fintype.card ι) ^ (2 * k) := by
  rw [rkCount_def]
  calc (signedZeroSols v k α).card
      ≤ Fintype.card ((Fin (2 * k) → Bool) × (Fin (2 * k) → ι)) := Finset.card_le_univ _
    _ = (2 * Fintype.card ι) ^ (2 * k) := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, mul_pow]

/-- `rkCount` is invariant under reindexing the domain by an equivalence `e : ι₁ ≃ ι₂`. -/
lemma rkCount_comp_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {p : ℕ}
    (v : ι₂ → ZMod p × ZMod p) (e : ι₁ ≃ ι₂) (k : ℕ) (α : ℝ) :
    rkCount (v ∘ e) k α = rkCount v k α := by
  classical
  rw [rkCount_def, rkCount_def]
  refine Finset.card_bij (fun q _ ↦ (q.1, e ∘ q.2)) ?_ ?_ ?_
  · intro q hq
    rw [mem_signedZeroSols] at hq ⊢
    refine ⟨?_, ?_⟩
    · simpa [signedSum, Function.comp] using hq.1
    · have himg : Finset.univ.image (e ∘ q.2) = (Finset.univ.image q.2).image e := by
        ext x
        simp
      rw [himg, Finset.card_image_of_injective _ e.injective]
      exact hq.2
  · intro q₁ _ q₂ _ h
    simp only [Prod.mk.injEq] at h
    ext j
    · exact congrFun h.1 j
    · exact e.injective (congrFun h.2 j)
  · intro q hq
    refine ⟨(q.1, e.symm ∘ q.2), ?_, ?_⟩
    · rw [mem_signedZeroSols] at hq ⊢
      refine ⟨?_, ?_⟩
      · simpa [signedSum, Function.comp] using hq.1
      · have himg : Finset.univ.image (e.symm ∘ q.2) = (Finset.univ.image q.2).image e.symm := by
          ext x
          simp
        rw [himg, Finset.card_image_of_injective _ e.symm.injective]
        exact hq.2
    · ext j
      · rfl
      · simp

end RkCount

/-! ### Comparison between `R_k^{-1}(v)` and `R_k^α(v)` -/

section Lemma52

private lemma choose_le_exp_div_pow (n m : ℕ) (hm : 1 ≤ m) :
    (n.choose m : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h1 : (n.choose m : ℝ) * (m.factorial : ℝ) ≤ (n : ℝ) ^ m := by
    have hnat : n.choose m * m.factorial ≤ n ^ m := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n m
    exact_mod_cast hnat
  have h2 : ((m : ℝ) ^ m) / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) :=
    Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hpow_le : (m : ℝ) ^ m ≤ Real.exp (m : ℝ) * (m.factorial : ℝ) :=
    (div_le_iff₀ hfac_pos).mp h2
  have hexp : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp] at hpow_le
  have hmul : (n.choose m : ℝ) * (m : ℝ) ^ m ≤ (Real.exp 1) ^ m * (n : ℝ) ^ m := by
    calc (n.choose m : ℝ) * (m : ℝ) ^ m
        ≤ (n.choose m : ℝ) * ((Real.exp 1) ^ m * (m.factorial : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
      _ = (Real.exp 1) ^ m * ((n.choose m : ℝ) * (m.factorial : ℝ)) := by ring
      _ ≤ (Real.exp 1) ^ m * (n : ℝ) ^ m := by
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hm_pos m)]
  exact hmul

private lemma exp_monotone_aux {k n : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n)
    {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2 * (k : ℝ)) :
    Real.exp x * (n : ℝ) ^ x * x ^ (2 * (k : ℝ) - x) ≤
      Real.exp y * (n : ℝ) ^ y * y ^ (2 * (k : ℝ) - y) := by
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have hn_ge : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hn_pos : 0 < (n : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    linarith
  let g : ℝ → ℝ := fun t ↦ t + t * Real.log (n : ℝ) + (2 * (k : ℝ) - t) * Real.log t
  have hval : ∀ t : ℝ, 0 < t →
      Real.exp t * (n : ℝ) ^ t * t ^ (2 * (k : ℝ) - t) = Real.exp (g t) := by
    intro t ht
    rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos ht, ← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [g]
    ring
  rw [hval x hx_pos, hval y hy_pos]
  apply Real.exp_le_exp.mpr
  have hderiv :
      ∀ t ∈ Set.Icc x y, HasDerivAt g (Real.log (n : ℝ) - Real.log t + 2 * (k : ℝ) / t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hx_pos ht.1
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have h1 : HasDerivAt (fun u ↦ u + u * Real.log (n : ℝ)) (1 + 1 * Real.log (n : ℝ)) t :=
      (hasDerivAt_id t).add ((hasDerivAt_id t).mul_const (Real.log (n : ℝ)))
    have h2 : HasDerivAt (fun u ↦ (2 * (k : ℝ) - u) * Real.log u)
        ((-1) * Real.log t + (2 * (k : ℝ) - t) * t⁻¹) t := by
      have ha : HasDerivAt (fun u ↦ 2 * (k : ℝ) - u) (0 - 1) t :=
        (hasDerivAt_const t (2 * (k : ℝ))).sub (hasDerivAt_id t)
      have hb : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_ne
      convert ha.mul hb using 1
      ring
    have hsum := h1.add h2
    convert hsum using 1
    field_simp [ht_ne]
    ring
  have hmono : MonotoneOn g (Set.Icc x y) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y)
    · exact fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      have ht_mem : t ∈ Set.Icc x y := interior_subset ht
      have ht_pos : 0 < t := lt_of_lt_of_le hx_pos ht_mem.1
      have ht_le_n : t ≤ (n : ℝ) := le_trans (le_trans ht_mem.2 hy) hn_ge
      have hlog : Real.log t ≤ Real.log (n : ℝ) := Real.log_le_log ht_pos ht_le_n
      have hdiv : 0 ≤ 2 * (k : ℝ) / t := by positivity
      linarith
  exact hmono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy

private lemma four_exp_const_le_forty {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    4 * Real.exp (1 + α) * (1 + α) ^ (1 - α) ≤ 40 := by
  have h1a : 1 + α ≤ Real.exp α := by
    have := Real.add_one_le_exp α
    linarith
  have h1a_pos : 0 < 1 + α := by linarith
  have hpow : (1 + α) ^ (1 - α) ≤ (Real.exp α) ^ (1 - α) :=
    Real.rpow_le_rpow h1a_pos.le h1a (by linarith)
  have hexp_mul : (Real.exp α) ^ (1 - α) = Real.exp (α * (1 - α)) := by
    rw [← Real.exp_mul]
  have hexp_comb : Real.exp (1 + α) * (Real.exp α) ^ (1 - α) ≤ Real.exp 2 := by
    rw [hexp_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have he2 : Real.exp 2 ≤ 10 := by
    have hlt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he1_nonneg : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [hsq]
    nlinarith
  calc 4 * Real.exp (1 + α) * (1 + α) ^ (1 - α)
      ≤ 4 * Real.exp (1 + α) * (Real.exp α) ^ (1 - α) := by
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 4 * (Real.exp (1 + α) * (Real.exp α) ^ (1 - α)) := by ring
    _ ≤ 4 * Real.exp 2 := by
        exact mul_le_mul_of_nonneg_left hexp_comb (by norm_num)
    _ ≤ 4 * 10 := by linarith
    _ = 40 := by norm_num

/-- Upper bound comparing `rkCount v k (-1)` to `rkCount v k α`: for `2 * k ≤ n`, `α ∈ [0, 1]`,
and any `v : Fin n → ZMod p × ZMod p`,
`rkCount v k (-1) ≤ rkCount v k α + (40 * k ^ (1 - α) * n ^ (1 + α)) ^ k`. -/
theorem rkCount_neg_one_le {k n p : ℕ} (hkn : 2 * k ≤ n) (v : Fin n → ZMod p × ZMod p)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (rkCount v k (-1) : ℝ) ≤
      (rkCount v k α : ℝ) + (40 * (k : ℝ) ^ (1 - α) * (n : ℝ) ^ (1 + α)) ^ k := by
  classical
  rcases eq_or_ne k 0 with rfl | hk0
  · have h_eq : rkCount v 0 (-1) = rkCount v 0 α := by
      rw [rkCount_def, rkCount_def]
      congr 1
      ext q
      simp only [mem_signedZeroSols, Nat.cast_zero, mul_zero]
    rw [h_eq, pow_zero]
    linarith
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hsub : signedZeroSols v k α ⊆ signedZeroSols v k (-1) := by
    intro q hq
    rw [mem_signedZeroSols] at hq ⊢
    refine ⟨hq.1, ?_⟩
    norm_num
  have hcard_split :
      rkCount v k (-1) =
        rkCount v k α + (signedZeroSols v k (-1) \ signedZeroSols v k α).card := by
    rw [rkCount_def, rkCount_def, add_comm, Finset.card_sdiff_add_card_eq_card hsub]
  set m : ℕ := Nat.ceil ((1 + α) * (k : ℝ)) - 1
  have h1ak_pos : 0 < (1 + α) * (k : ℝ) := by positivity
  have hceil_pos : 1 ≤ Nat.ceil ((1 + α) * (k : ℝ)) := by
    exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr h1ak_pos)
  have hm_lt : (m : ℝ) < (1 + α) * (k : ℝ) := by
    have hlt_nat : m < Nat.ceil ((1 + α) * (k : ℝ)) := Nat.sub_lt hceil_pos Nat.zero_lt_one
    exact (Nat.lt_ceil).mp hlt_nat
  have hm_le_real : (m : ℝ) ≤ (1 + α) * (k : ℝ) := hm_lt.le
  have hlt_iff_le_m : ∀ c : ℕ, (c : ℝ) < (1 + α) * (k : ℝ) → c ≤ m := by
    intro c hc
    have h1 : c < Nat.ceil ((1 + α) * (k : ℝ)) := (Nat.lt_ceil).mpr hc
    omega
  have hdiff_sub :
      signedZeroSols v k (-1) \ signedZeroSols v k α ⊆
        (Finset.univ.powersetCard m).biUnion fun S ↦
          (Finset.univ : Finset (Fin (2 * k) → Bool)) ×ˢ
            (Finset.univ.filter fun f : Fin (2 * k) → Fin n ↦ ∀ j, f j ∈ S) := by
    intro q hq
    rw [Finset.mem_sdiff, mem_signedZeroSols, mem_signedZeroSols] at hq
    have hlt : ((Finset.univ.image q.2).card : ℝ) < (1 + α) * (k : ℝ) := by
      by_contra hge
      push Not at hge
      exact hq.2 ⟨hq.1.1, hge⟩
    have hcard_le_m : (Finset.univ.image q.2).card ≤ m := hlt_iff_le_m _ hlt
    have hm_le_n : m ≤ n := by
      have hm_le_2k : (m : ℝ) ≤ 2 * (k : ℝ) := by
        have : (1 + α) * (k : ℝ) ≤ 2 * (k : ℝ) := by nlinarith
        linarith
      have h2k_le_n : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      exact_mod_cast le_trans hm_le_2k h2k_le_n
    obtain ⟨S, himg_sub, hS_card⟩ :=
      Finset.exists_subsuperset_card_eq (Finset.subset_univ (Finset.univ.image q.2)) hcard_le_m
        (by simpa using hm_le_n)
    rw [Finset.mem_biUnion]
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS_card.2⟩, ?_⟩
    rw [Finset.mem_product]
    refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_⟩⟩
    exact himg_sub (Finset.mem_image_of_mem q.2 (Finset.mem_univ j))
  have hdiff_card :
      (signedZeroSols v k (-1) \ signedZeroSols v k α).card ≤
        n.choose m * (2 ^ (2 * k) * m ^ (2 * k)) := by
    calc (signedZeroSols v k (-1) \ signedZeroSols v k α).card
        ≤ ((Finset.univ.powersetCard m).biUnion fun S : Finset (Fin n) ↦
            (Finset.univ : Finset (Fin (2 * k) → Bool)) ×ˢ
              (Finset.univ.filter fun f : Fin (2 * k) → Fin n ↦ ∀ j, f j ∈ S)).card :=
          Finset.card_le_card hdiff_sub
      _ ≤ ∑ S ∈ Finset.univ.powersetCard m,
            ((Finset.univ : Finset (Fin (2 * k) → Bool)) ×ˢ
              (Finset.univ.filter fun f : Fin (2 * k) → Fin n ↦ ∀ j, f j ∈ S)).card :=
          Finset.card_biUnion_le
      _ = ∑ _S ∈ Finset.univ.powersetCard m, (2 ^ (2 * k) * m ^ (2 * k)) := by
          apply Finset.sum_congr rfl
          intro S hS
          have hS_card : S.card = m := (Finset.mem_powersetCard.mp hS).2
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin]
          congr 1
          have hcard_f :
              (Finset.univ.filter fun f : Fin (2 * k) → Fin n ↦ ∀ j, f j ∈ S).card =
                Fintype.card (Fin (2 * k) → S) := by
            refine Finset.card_bij (fun f hf j ↦ ⟨f j, (Finset.mem_filter.mp hf).2 j⟩) ?_ ?_ ?_
            · intro f _; exact Finset.mem_univ _
            · intro f₁ _ f₂ _ h
              funext j
              exact congrArg Subtype.val (congrFun h j)
            · intro g _
              refine ⟨fun j ↦ (g j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ (g j).2⟩,
                ?_⟩
              funext j
              rfl
          rw [hcard_f, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hS_card]
      _ = n.choose m * (2 ^ (2 * k) * m ^ (2 * k)) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
  have hcast_split : (rkCount v k (-1) : ℝ) =
      (rkCount v k α : ℝ) + ((signedZeroSols v k (-1) \ signedZeroSols v k α).card : ℝ) := by
    exact_mod_cast hcard_split
  rw [hcast_split]
  gcongr
  rcases eq_or_ne m 0 with hm0 | hm_ne
  · rw [hm0, zero_pow (by omega : 2 * k ≠ 0), mul_zero, mul_zero] at hdiff_card
    have hzero : ((signedZeroSols v k (-1) \ signedZeroSols v k α).card : ℝ) = 0 := by
      exact_mod_cast Nat.eq_zero_of_le_zero hdiff_card
    rw [hzero]
    positivity
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm_ne
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hdiff_R :
      ((signedZeroSols v k (-1) \ signedZeroSols v k α).card : ℝ) ≤
        (n.choose m : ℝ) * (2 : ℝ) ^ (2 * k) * (m : ℝ) ^ (2 * k) := by
    have hR : ((signedZeroSols v k (-1) \ signedZeroSols v k α).card : ℝ) ≤
        ((n.choose m * (2 ^ (2 * k) * m ^ (2 * k)) : ℕ) : ℝ) := by exact_mod_cast hdiff_card
    push_cast at hR
    linarith
  have hchoose := choose_le_exp_div_pow n m hm1
  have hstep1 :
      (n.choose m : ℝ) * (2 : ℝ) ^ (2 * k) * (m : ℝ) ^ (2 * k) ≤
        (4 : ℝ) ^ k * (Real.exp (m : ℝ) * (n : ℝ) ^ (m : ℝ) *
          (m : ℝ) ^ (2 * (k : ℝ) - (m : ℝ))) := by
    have h4 : (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    have hexp_m : (Real.exp 1) ^ m = Real.exp (m : ℝ) := by
      rw [← Real.exp_nat_mul, mul_one]
    have hnm : (n : ℝ) ^ m = (n : ℝ) ^ (m : ℝ) := (Real.rpow_natCast (n : ℝ) m).symm
    have hmpow : (m : ℝ) ^ (2 * k) / (m : ℝ) ^ m = (m : ℝ) ^ (2 * (k : ℝ) - (m : ℝ)) := by
      rw [← Real.rpow_natCast (m : ℝ) (2 * k), ← Real.rpow_natCast (m : ℝ) m,
        ← Real.rpow_sub hm_pos]
      push_cast
      rfl
    have h_alg :
        (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m * (2 : ℝ) ^ (2 * k) * (m : ℝ) ^ (2 * k) =
          (4 : ℝ) ^ k * (Real.exp (m : ℝ) * (n : ℝ) ^ (m : ℝ) *
            (m : ℝ) ^ (2 * (k : ℝ) - (m : ℝ))) := by
      rw [div_pow, mul_pow, hexp_m, hnm, h4, ← hmpow]
      ring
    rw [← h_alg]
    have hnonneg : 0 ≤ (2 : ℝ) ^ (2 * k) * (m : ℝ) ^ (2 * k) := by positivity
    calc (n.choose m : ℝ) * (2 : ℝ) ^ (2 * k) * (m : ℝ) ^ (2 * k)
        = (n.choose m : ℝ) * ((2 : ℝ) ^ (2 * k) * (m : ℝ) ^ (2 * k)) := by ring
      _ ≤ (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m * ((2 : ℝ) ^ (2 * k) * (m : ℝ) ^ (2 * k)) :=
          mul_le_mul_of_nonneg_right hchoose hnonneg
      _ = (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m * (2 : ℝ) ^ (2 * k) * (m : ℝ) ^ (2 * k) := by ring
  have h1ak_le_2k : (1 + α) * (k : ℝ) ≤ 2 * (k : ℝ) := by nlinarith
  have hmono := exp_monotone_aux hk hkn hm_ge1 hm_le_real h1ak_le_2k
  have hstep2 :
      (4 : ℝ) ^ k * (Real.exp ((1 + α) * (k : ℝ)) * (n : ℝ) ^ ((1 + α) * (k : ℝ)) *
          ((1 + α) * (k : ℝ)) ^ (2 * (k : ℝ) - (1 + α) * (k : ℝ))) =
        (4 * Real.exp (1 + α) * (1 + α) ^ (1 - α) * (k : ℝ) ^ (1 - α) * (n : ℝ) ^ (1 + α)) ^ k := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have h1a_pos : (0 : ℝ) < 1 + α := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      linarith
    have hexp_k : Real.exp ((1 + α) * (k : ℝ)) = (Real.exp (1 + α)) ^ k := by
      rw [mul_comm, Real.exp_nat_mul]
    have hn_k : (n : ℝ) ^ ((1 + α) * (k : ℝ)) = ((n : ℝ) ^ (1 + α)) ^ k := by
      rw [Real.rpow_mul hn_pos.le, Real.rpow_natCast]
    have hdiff_exp : 2 * (k : ℝ) - (1 + α) * (k : ℝ) = (1 - α) * (k : ℝ) := by ring
    have h1ak_k :
        ((1 + α) * (k : ℝ)) ^ ((1 - α) * (k : ℝ)) =
          ((1 + α) ^ (1 - α) * (k : ℝ) ^ (1 - α)) ^ k := by
      rw [Real.mul_rpow h1a_pos.le hk_pos.le, Real.rpow_mul h1a_pos.le, Real.rpow_mul hk_pos.le,
        Real.rpow_natCast, Real.rpow_natCast, mul_pow]
    rw [hexp_k, hn_k, hdiff_exp, h1ak_k]
    ring
  have hconst := four_exp_const_le_forty hα0 hα1
  calc ((signedZeroSols v k (-1) \ signedZeroSols v k α).card : ℝ)
      ≤ (n.choose m : ℝ) * (2 : ℝ) ^ (2 * k) * (m : ℝ) ^ (2 * k) := hdiff_R
    _ ≤ (4 : ℝ) ^ k * (Real.exp (m : ℝ) * (n : ℝ) ^ (m : ℝ) *
          (m : ℝ) ^ (2 * (k : ℝ) - (m : ℝ))) := hstep1
    _ ≤ (4 : ℝ) ^ k * (Real.exp ((1 + α) * (k : ℝ)) * (n : ℝ) ^ ((1 + α) * (k : ℝ)) *
          ((1 + α) * (k : ℝ)) ^ (2 * (k : ℝ) - (1 + α) * (k : ℝ))) := by
        exact mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (4 * Real.exp (1 + α) * (1 + α) ^ (1 - α) *
          (k : ℝ) ^ (1 - α) * (n : ℝ) ^ (1 + α)) ^ k := hstep2
    _ ≤ (40 * (k : ℝ) ^ (1 - α) * (n : ℝ) ^ (1 + α)) ^ k := by
        gcongr

end Lemma52

end Papers.arxiv_1908_11255

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iordanis Kerenidis, Anupam Prakash, Dániel
   Szilágyi, "Quantum algorithms for Second-Order Cone Programming and Support Vector Machines",
   arXiv:1908.06720, https://arxiv.org/abs/1908.06720, DOI:
   https://doi.org/10.22331/q-2021-04-08-427. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Efficient Vector State Tomography (Section 2.4, Theorem 3)

Formalization of Theorem 3 (`vector state tomography`, `main.tex:369-371`; Kerenidis–Prakash 2018)
built directly on `Cslib.Quantum.measure` (`CslibFrontier.Foundations.Quantum.Measurement`) and
independent finite product distributions `Cslib.Probability.PMF.pi`
(`CslibFrontier.Probability.Product`).

Given any unit vector `x ∈ ℝ^n` (`n ≥ 2`) and precision `δ > 0`:
1. **Stage 1 (magnitude estimation)**: measure `|x⟩` independently `N₁ = ⌈256 n ln n / δ²⌉` times
   in the computational basis, producing unit vector `y` with `y_i = √p̂_i`.
2. **Stage 2 (sign estimation)**: given `y`, measure the interference state
   `½|0⟩(|x⟩ + |y⟩) + ½|1⟩(|x⟩ - |y⟩)` independently `N₂ = ⌈128 n ln n / δ²⌉` times, setting
   `σ_i = +1` if outcome `(false, i)` occurs at least as often as `(true, i)` and `-1` otherwise,
   and returning `x̄_i = σ_i y_i`.

Using an elementary Bernstein bound on `Cslib.Probability.PMF.pi`, we prove deterministically
`‖x̄‖ = 1` for every measurement transcript, total sample count `N₁ + N₂ = O(n ln n / δ²)`, and
success probability at least `1 - 1 / n^(83/100)` that `‖x - x̄‖ ≤ √7 δ`.

## Main definitions

* `tomographyRealState`: complex state `|x⟩` for a real unit vector `x`.
* `tomographySignState`: interference state `½|0⟩(|x⟩ + |y⟩) + ½|1⟩(|x⟩ - |y⟩)`.
* `tomographyMagEstimate`: Stage-1 magnitude estimate `y` from `N₁` computational-basis outcomes.
* `tomographyEstimate`: Stage-2 signed unit-vector estimate `x̄`.
* `tomographyN1`, `tomographyN2`: explicit `O(n ln n / δ²)` sample counts.
* `tomographyDistribution`: joint two-stage measurement PMF on `EuclideanSpace ℝ (Fin n)`.

## Main results

* `theorem3_vector_state_tomography`: Theorem 3 (`main.tex:369-371`).
* `witness_theorem3_nonvacuous`: concrete non-degenerate witness (`n = 2`, `x = (3/5, -4/5)`).
-/

public section

namespace Papers.arxiv_1908_06720

open Cslib.Quantum Cslib.Probability.PMF

/-! ### Elementary Exponential, PMF, and Bernstein Concentration Bounds on `PMF.pi` -/

private theorem pmf_sum_toReal {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have htsum : ∑ a : α, p a = 1 := by
    have h := p.tsum_coe
    rwa [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun a _ ↦ PMF.apply_ne_top p a, htsum, ENNReal.toReal_one]

private theorem pmf_toOuterMeasure_le_one {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← p.tsum_coe]
  exact tsum_le_tsum (fun a ↦ Set.indicator_le_self s p a)

private theorem pmf_toOuterMeasure_ne_top {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one p s)

private theorem pmf_toOuterMeasure_union_le {α : Type*} (p : PMF α) (s t : Set α) :
    p.toOuterMeasure (s ∪ t) ≤ p.toOuterMeasure s + p.toOuterMeasure t := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
  refine tsum_le_tsum fun a ↦ ?_
  by_cases hs : a ∈ s
  · by_cases ht : a ∈ t
    · simp [Set.indicator, hs, ht]
    · simp [Set.indicator, hs, ht]
  · by_cases ht : a ∈ t
    · simp [Set.indicator, hs, ht]
    · simp [Set.indicator, hs, ht]

private theorem pmf_toOuterMeasure_biUnion_finset_le {α ι : Type*}
    (p : PMF α) (S : Finset ι) (f : ι → Set α) :
    p.toOuterMeasure (⋃ i ∈ S, f i) ≤ ∑ i ∈ S, p.toOuterMeasure (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [PMF.toOuterMeasure_apply]
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (pmf_toOuterMeasure_union_le p (f a) (⋃ i ∈ s, f i)).trans (add_le_add le_rfl ih)

/-- Elementary quadratic bound `exp u ≤ 1 + u + u²` for all `|u| ≤ 1`. -/
private theorem exp_le_one_add_add_sq {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have hbound := Real.exp_bound (x := u) hu (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hbound
  have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  have hrem : |u| ^ 3 * ((3 + 1 : ℕ) / ((3 : ℕ).factorial * (3 : ℕ))) ≤ u ^ 2 / 2 := by
    rw [hfac]
    have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
    have hcube : |u| ^ 3 ≤ |u| ^ 2 := by nlinarith [abs_nonneg u, sq_nonneg |u|]
    nlinarith [sq_nonneg u]
  have hle := (abs_le.mp hbound).2
  linarith

/-- Product expectation of a multiplicative function under `Cslib.Probability.PMF.pi`. -/
private theorem sum_pi_mul_prod {N : ℕ} {α : Type*} [Fintype α] (p : PMF α) (g : α → ℝ) :
    ∑ ω : Fin N → α, ((pi (fun _ : Fin N ↦ p)) ω).toReal * ∏ t : Fin N, g (ω t) =
      (∑ a : α, (p a).toReal * g a) ^ N := by
  have h1 : ∀ ω : Fin N → α,
      ((pi (fun _ : Fin N ↦ p)) ω).toReal * ∏ t : Fin N, g (ω t) =
        ∏ t : Fin N, ((p (ω t)).toReal * g (ω t)) := by
    intro ω
    rw [pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun (_ : Fin N) (a : α) ↦ (p a).toReal * g a)]
  simp

/-- One-sided Bernstein / Chernoff tail bound for i.i.d. bounded functions under `PMF.pi`:
if `|f a - μ| ≤ 1 / s` (for `s > 0`) where `μ = ∑ a, (p a).toReal * f a`, and
`v ≥ ∑ a, (p a).toReal * (f a - μ)²`, then
`Pr[∑_{t : Fin N} (f (ω t) - μ) ≥ N * τ] ≤ exp (-s * N * τ + s² * N * v)`. -/
private theorem pmf_pi_bernstein_upper {N : ℕ} {α : Type*} [Fintype α] (p : PMF α)
    (f : α → ℝ) {s τ v : ℝ} (hs : 0 < s)
    (hbd : ∀ a, |s * (f a - ∑ b, (p b).toReal * f b)| ≤ 1)
    (hvar : ∑ a, (p a).toReal * (f a - ∑ b, (p b).toReal * f b) ^ 2 ≤ v) :
    ((pi (fun _ : Fin N ↦ p)).toOuterMeasure
      {ω | (N : ℝ) * τ ≤ ∑ t : Fin N, (f (ω t) - ∑ b, (p b).toReal * f b)}).toReal ≤
        Real.exp (-s * N * τ + s ^ 2 * N * v) := by
  classical
  set μ : ℝ := ∑ b : α, (p b).toReal * f b
  set q : PMF (Fin N → α) := pi (fun _ : Fin N ↦ p)
  set E : Finset (Fin N → α) :=
    Finset.univ.filter (fun ω ↦ (N : ℝ) * τ ≤ ∑ t : Fin N, (f (ω t) - μ))
  have hmeas : (q.toOuterMeasure {ω | (N : ℝ) * τ ≤ ∑ t : Fin N, (f (ω t) - μ)}).toReal =
      ∑ ω ∈ E, (q ω).toReal := by
    have hset : {ω : Fin N → α | (N : ℝ) * τ ≤ ∑ t : Fin N, (f (ω t) - μ)} = (E : Set _) := by
      ext ω; simp [E]
    rw [hset, PMF.toOuterMeasure_apply_fintype]
    have hne : ∀ ω ∈ Finset.univ,
        Set.indicator (E : Set (Fin N → α)) (fun x ↦ q x) ω ≠ ⊤ := fun ω _ ↦ by
      by_cases hω : ω ∈ E
      · simp [Set.indicator, hω, PMF.apply_ne_top]
      · simp [Set.indicator, hω]
    rw [ENNReal.toReal_sum hne, ← Finset.sum_subset (Finset.subset_univ E)]
    · refine Finset.sum_congr rfl fun ω hω ↦ by simp [Set.indicator, hω]
    · intro ω _ hω; simp [Set.indicator, hω]
  rw [hmeas]
  have hmgf1 : ∑ a : α, (p a).toReal * Real.exp (s * (f a - μ)) ≤ Real.exp (s ^ 2 * v) := by
    have hstep1 : ∑ a : α, (p a).toReal * Real.exp (s * (f a - μ)) ≤
        ∑ a : α, (p a).toReal * (1 + s * (f a - μ) + (s * (f a - μ)) ^ 2) := by
      refine Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (exp_le_one_add_add_sq (hbd a)) ENNReal.toReal_nonneg
    have hp1 : ∑ a : α, (p a).toReal = 1 := pmf_sum_toReal p
    have hmean0 : ∑ a : α, (p a).toReal * (f a - μ) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
      dsimp only [μ]; ring
    have hexpand : ∑ a : α, (p a).toReal * (1 + s * (f a - μ) + (s * (f a - μ)) ^ 2) =
        1 + s ^ 2 * ∑ a : α, (p a).toReal * (f a - μ) ^ 2 := by
      have hterm : ∀ a : α,
          (p a).toReal * (1 + s * (f a - μ) + (s * (f a - μ)) ^ 2) =
            (p a).toReal + s * ((p a).toReal * (f a - μ)) +
              s ^ 2 * ((p a).toReal * (f a - μ) ^ 2) := fun a ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hp1, hmean0, mul_zero, add_zero]
    calc ∑ a : α, (p a).toReal * Real.exp (s * (f a - μ))
        ≤ 1 + s ^ 2 * ∑ a : α, (p a).toReal * (f a - μ) ^ 2 := by linarith [hstep1, hexpand]
      _ ≤ 1 + s ^ 2 * v := by
          gcongr
      _ ≤ Real.exp (s ^ 2 * v) := by linarith [Real.add_one_le_exp (s ^ 2 * v)]
  have hmgfN : ∑ ω : Fin N → α,
        (q ω).toReal * Real.exp (s * ∑ t : Fin N, (f (ω t) - μ)) ≤
      Real.exp (s ^ 2 * N * v) := by
    have hprod : ∀ ω : Fin N → α,
        Real.exp (s * ∑ t : Fin N, (f (ω t) - μ)) =
          ∏ t : Fin N, Real.exp (s * (f (ω t) - μ)) := fun ω ↦ by
      rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [hprod]
    rw [sum_pi_mul_prod p (fun a ↦ Real.exp (s * (f a - μ)))]
    have hnonneg : 0 ≤ ∑ a : α, (p a).toReal * Real.exp (s * (f a - μ)) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (le_of_lt (Real.exp_pos _))
    calc (∑ a : α, (p a).toReal * Real.exp (s * (f a - μ))) ^ N
        ≤ (Real.exp (s ^ 2 * v)) ^ N := pow_le_pow_left₀ hnonneg hmgf1 N
      _ = Real.exp ((N : ℝ) * (s ^ 2 * v)) := (Real.exp_nat_mul _ N).symm
      _ = Real.exp (s ^ 2 * N * v) := by congr 1; ring
  have hmarkov : Real.exp (s * (N : ℝ) * τ) * ∑ ω ∈ E, (q ω).toReal ≤
      Real.exp (s ^ 2 * N * v) := by
    calc Real.exp (s * (N : ℝ) * τ) * ∑ ω ∈ E, (q ω).toReal
        = ∑ ω ∈ E, (q ω).toReal * Real.exp (s * ((N : ℝ) * τ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ ↦ by rw [mul_comm, mul_assoc]
      _ ≤ ∑ ω ∈ E, (q ω).toReal * Real.exp (s * ∑ t : Fin N, (f (ω t) - μ)) := by
          refine Finset.sum_le_sum fun ω hω ↦ ?_
          have hcond : (N : ℝ) * τ ≤ ∑ t : Fin N, (f (ω t) - μ) :=
            (Finset.mem_filter.mp hω).2
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcond (le_of_lt hs)))
            ENNReal.toReal_nonneg
      _ ≤ ∑ ω : Fin N → α, (q ω).toReal * Real.exp (s * ∑ t : Fin N, (f (ω t) - μ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) fun _ _ _ ↦
            mul_nonneg ENNReal.toReal_nonneg (le_of_lt (Real.exp_pos _))
      _ ≤ Real.exp (s ^ 2 * N * v) := hmgfN
  have hexp_pos : 0 < Real.exp (s * (N : ℝ) * τ) := Real.exp_pos _
  have hdiv : ∑ ω ∈ E, (q ω).toReal ≤ Real.exp (s ^ 2 * N * v) / Real.exp (s * (N : ℝ) * τ) :=
    (le_div_iff₀' hexp_pos).mpr hmarkov
  rw [← Real.exp_sub] at hdiv
  refine hdiv.trans_eq ?_
  congr 1; ring

/-- Two-sided Bernstein tail bound for i.i.d. bounded functions under `PMF.pi`. -/
private theorem pmf_pi_bernstein_abs {N : ℕ} {α : Type*} [Fintype α] (p : PMF α)
    (f : α → ℝ) {s τ v : ℝ} (hs : 0 < s)
    (hbd : ∀ a, |s * (f a - ∑ b, (p b).toReal * f b)| ≤ 1)
    (hvar : ∑ a, (p a).toReal * (f a - ∑ b, (p b).toReal * f b) ^ 2 ≤ v) :
    ((pi (fun _ : Fin N ↦ p)).toOuterMeasure
      {ω | (N : ℝ) * τ ≤ |∑ t : Fin N, (f (ω t) - ∑ b, (p b).toReal * f b)|}).toReal ≤
        2 * Real.exp (-s * N * τ + s ^ 2 * N * v) := by
  set μ : ℝ := ∑ b : α, (p b).toReal * f b
  set q : PMF (Fin N → α) := pi (fun _ : Fin N ↦ p)
  have hup := pmf_pi_bernstein_upper (N := N) p f hs hbd hvar (τ := τ)
  have hμneg : ∑ b : α, (p b).toReal * (-f b) = -μ := by
    simp_rw [mul_neg, Finset.sum_neg_distrib]; rfl
  have hbd_neg : ∀ a, |s * (-f a - ∑ b, (p b).toReal * (-f b))| ≤ 1 := by
    intro a; rw [hμneg]
    have heq : s * (-f a - -μ) = -(s * (f a - μ)) := by ring
    rw [heq, abs_neg]; exact hbd a
  have hvar_neg : ∑ a, (p a).toReal * (-f a - ∑ b, (p b).toReal * (-f b)) ^ 2 ≤ v := by
    rw [hμneg]
    have heq : ∀ a, (-f a - -μ) ^ 2 = (f a - μ) ^ 2 := fun a ↦ by ring
    simp_rw [heq]; exact hvar
  have hlo := pmf_pi_bernstein_upper (N := N) p (fun a ↦ -f a) hs hbd_neg hvar_neg (τ := τ)
  have hsub : {ω : Fin N → α | (N : ℝ) * τ ≤ |∑ t : Fin N, (f (ω t) - μ)|} ⊆
      {ω | (N : ℝ) * τ ≤ ∑ t : Fin N, (f (ω t) - μ)} ∪
      {ω | (N : ℝ) * τ ≤ ∑ t : Fin N, (-f (ω t) - ∑ b, (p b).toReal * (-f b))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.mp hω with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      have hsum : ∑ t : Fin N, (-f (ω t) - ∑ b, (p b).toReal * -f b) =
          -(∑ t : Fin N, (f (ω t) - μ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [hμneg]; ring
      rw [hsum]; exact h
  have hmono := q.toOuterMeasure.mono hsub
  have hunion := pmf_toOuterMeasure_union_le q
    {ω | (N : ℝ) * τ ≤ ∑ t : Fin N, (f (ω t) - μ)}
    {ω | (N : ℝ) * τ ≤ ∑ t : Fin N, (-f (ω t) - ∑ b, (p b).toReal * (-f b))}
  have hne : ∀ s : Set (Fin N → α), q.toOuterMeasure s ≠ ⊤ := pmf_toOuterMeasure_ne_top q
  have hle_enn : q.toOuterMeasure {ω | (N : ℝ) * τ ≤ |∑ t : Fin N, (f (ω t) - μ)|} ≤
      q.toOuterMeasure {ω | (N : ℝ) * τ ≤ ∑ t : Fin N, (f (ω t) - μ)} +
      q.toOuterMeasure {ω | (N : ℝ) * τ ≤ ∑ t : Fin N, (-f (ω t) - ∑ b, (p b).toReal * (-f b))} :=
    hmono.trans hunion
  have htoReal : (q.toOuterMeasure {ω | (N : ℝ) * τ ≤ |∑ t : Fin N, (f (ω t) - μ)|}).toReal ≤
      (q.toOuterMeasure {ω | (N : ℝ) * τ ≤ ∑ t : Fin N, (f (ω t) - μ)}).toReal +
      (q.toOuterMeasure
        {ω | (N : ℝ) * τ ≤ ∑ t : Fin N, (-f (ω t) - ∑ b, (p b).toReal * (-f b))}).toReal := by
    rw [← ENNReal.toReal_add (hne _) (hne _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne _, hne _⟩) hle_enn
  linarith

/-! ### Tomography States, Estimators, and Joint Distribution -/

/-- Quantum state `|x⟩ ∈ ℂ^n` associated with a real vector `x ∈ ℝ^n`. -/
@[expose] def tomographyRealState {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (x.ofLp i : ℂ))

theorem norm_tomographyRealState {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖tomographyRealState x‖ = ‖x‖ := by
  have hsq : ‖tomographyRealState x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [tomographyRealState]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Two-register interference state `½|0⟩(|x⟩ + |y⟩) + ½|1⟩(|x⟩ - |y⟩)` (`kerenidis2018quantum`,
Algorithm 1 / Theorem 3) on `Bool × Fin n`. -/
@[expose] noncomputable def tomographySignState {n : ℕ}
    (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℂ (Bool × Fin n) :=
  WithLp.toLp 2 fun p ↦
    match p.1 with
    | false => (((x.ofLp p.2 + y.ofLp p.2) / 2 : ℝ) : ℂ)
    | true  => (((x.ofLp p.2 - y.ofLp p.2) / 2 : ℝ) : ℂ)

theorem norm_tomographySignState {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ‖tomographySignState x y‖ = 1 := by
  have hsq : ‖tomographySignState x y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, tomographySignState, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_add_distrib]
    have hpar : ∀ i : Fin n,
        ((x.ofLp i - y.ofLp i) / 2) ^ 2 + ((x.ofLp i + y.ofLp i) / 2) ^ 2 =
          (x.ofLp i ^ 2 + y.ofLp i ^ 2) / 2 := fun i ↦ by ring
    simp_rw [hpar, ← Finset.sum_div, Finset.sum_add_distrib]
    have hxsq : ∑ i : Fin n, x.ofLp i ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq x
      rw [hx, one_pow] at h
      simpa only [Real.norm_eq_abs, sq_abs] using h.symm
    have hysq : ∑ i : Fin n, y.ofLp i ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq y
      rw [hy, one_pow] at h
      simpa only [Real.norm_eq_abs, sq_abs] using h.symm
    rw [hxsq, hysq]; norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

/-- Stage-1 sample count `N₁ = ⌈256 n ln n / δ²⌉` (always `≥ 1` for `n ≥ 2, δ > 0`). -/
@[expose] noncomputable def tomographyN1 (n : ℕ) (δ : ℝ) : ℕ :=
  max 1 ⌈256 * (n : ℝ) * Real.log (n : ℝ) / δ ^ 2⌉₊

/-- Stage-2 sample count `N₂ = ⌈128 n ln n / δ²⌉` (always `≥ 1` for `n ≥ 2, δ > 0`). -/
@[expose] noncomputable def tomographyN2 (n : ℕ) (δ : ℝ) : ℕ :=
  max 1 ⌈128 * (n : ℝ) * Real.log (n : ℝ) / δ ^ 2⌉₊

/-- Stage-1 empirical magnitude vector `y_i = √(count(i) / N₁)` from `N₁` basis outcomes. -/
@[expose] noncomputable def tomographyMagEstimate {n N₁ : ℕ} (ω₁ : Fin N₁ → Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    Real.sqrt (((Finset.univ.filter (fun t : Fin N₁ ↦ ω₁ t = i)).card : ℝ) / (N₁ : ℝ))

theorem norm_tomographyMagEstimate {n N₁ : ℕ} (hN₁ : 0 < N₁) (ω₁ : Fin N₁ → Fin n) :
    ‖tomographyMagEstimate ω₁‖ = 1 := by
  have hsq : ‖tomographyMagEstimate ω₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin n,
        ‖(tomographyMagEstimate ω₁).ofLp i‖ ^ 2 =
          ((Finset.univ.filter (fun t : Fin N₁ ↦ ω₁ t = i)).card : ℝ) / (N₁ : ℝ) := fun i ↦ by
      simp only [tomographyMagEstimate, Real.norm_eq_abs, sq_abs]
      exact Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    simp_rw [hterm, ← Finset.sum_div]
    have hcard : (∑ i : Fin n, ((Finset.univ.filter (fun t : Fin N₁ ↦ ω₁ t = i)).card : ℝ)) =
        (N₁ : ℝ) := by
      rw [← Nat.cast_sum]
      have hnat : ∑ i : Fin n, (Finset.univ.filter (fun t : Fin N₁ ↦ ω₁ t = i)).card = N₁ := by
        simpa [Finset.card_univ] using
          (Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin N₁)))
            (t := (Finset.univ : Finset (Fin n))) (g := ω₁))
      exact_mod_cast hnat
    rw [hcard, div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN₁))]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

/-- Stage-2 signed estimate `x̄_i = σ_i y_i` where `σ_i = +1` if `(false, i)` is observed at least
as often as `(true, i)` and `-1` otherwise. -/
@[expose] noncomputable def tomographyEstimate {n N₁ N₂ : ℕ}
    (ω₁ : Fin N₁ → Fin n) (ω₂ : Fin N₂ → Bool × Fin n) : EuclideanSpace ℝ (Fin n) :=
  let y := tomographyMagEstimate ω₁
  WithLp.toLp 2 fun i ↦
    let c0 := (Finset.univ.filter (fun t : Fin N₂ ↦ ω₂ t = (false, i))).card
    let c1 := (Finset.univ.filter (fun t : Fin N₂ ↦ ω₂ t = (true, i))).card
    (if c1 ≤ c0 then (1 : ℝ) else -1) * y.ofLp i

theorem norm_tomographyEstimate {n N₁ N₂ : ℕ} (hN₁ : 0 < N₁)
    (ω₁ : Fin N₁ → Fin n) (ω₂ : Fin N₂ → Bool × Fin n) :
    ‖tomographyEstimate ω₁ ω₂‖ = 1 := by
  have hsq : ‖tomographyEstimate ω₁ ω₂‖ ^ 2 = ‖tomographyMagEstimate ω₁‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [tomographyEstimate, Real.norm_eq_abs, sq_abs]
    split_ifs <;> ring
  rw [norm_tomographyMagEstimate hN₁ ω₁] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

/-- Joint PMF of the two-stage vector state tomography algorithm on `EuclideanSpace ℝ (Fin n)`
for a unit vector `x` and precision `δ > 0`. -/
@[expose] noncomputable def tomographyDistribution {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) (δ : ℝ) :
    PMF (EuclideanSpace ℝ (Fin n)) :=
  let N₁ := tomographyN1 n δ
  let N₂ := tomographyN2 n δ
  have hN₁ : 0 < N₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  let hxC : ‖tomographyRealState x‖ = 1 := by rw [norm_tomographyRealState, hx]
  let p₁ : PMF (Fin N₁ → Fin n) := pi (fun _ : Fin N₁ ↦ measure (tomographyRealState x) hxC)
  p₁.bind fun ω₁ ↦
    let y := tomographyMagEstimate ω₁
    let hyC : ‖tomographySignState x y‖ = 1 :=
      norm_tomographySignState hx (norm_tomographyMagEstimate hN₁ ω₁)
    let p₂ : PMF (Fin N₂ → Bool × Fin n) :=
      pi (fun _ : Fin N₂ ↦ measure (tomographySignState x y) hyC)
    p₂.map (fun ω₂ ↦ tomographyEstimate ω₁ ω₂)

/-! ### Stage-1 and Stage-2 Concentration Lemmas -/

private theorem stage1_coord_prob_le {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) {δ : ℝ} (hδ : 0 < δ) (i : Fin n) :
    let N₁ := tomographyN1 n δ
    let hxC : ‖tomographyRealState x‖ = 1 := by rw [norm_tomographyRealState, hx]
    ((pi (fun _ : Fin N₁ ↦ measure (tomographyRealState x) hxC)).toOuterMeasure
      {ω₁ | (N₁ : ℝ) * (δ / (4 * Real.sqrt (n : ℝ)) * |x.ofLp i| + δ ^ 2 / (8 * (n : ℝ))) ≤
        |∑ t : Fin N₁, ((if ω₁ t = i then (1 : ℝ) else 0) - x.ofLp i ^ 2)|}).toReal ≤
      2 / (n : ℝ) ^ 4 := by
  classical
  intro N₁ hxC
  have hN₁_pos : 0 < N₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hN₁_real : 0 < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁_pos
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hN₁_ge : 256 * (n : ℝ) * Real.log (n : ℝ) / δ ^ 2 ≤ (N₁ : ℝ) := by
    calc 256 * (n : ℝ) * Real.log (n : ℝ) / δ ^ 2
        ≤ (⌈256 * (n : ℝ) * Real.log (n : ℝ) / δ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (N₁ : ℝ) := Nat.cast_le.mpr (le_max_right 1 _)
  let f : Fin n → ℝ := fun a ↦ if a = i then 1 else 0
  let p : PMF (Fin n) := measure (tomographyRealState x) hxC
  have hμ : ∑ b : Fin n, (p b).toReal * f b = x.ofLp i ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp [p, f, tomographyRealState, ENNReal.toReal_ofReal (sq_nonneg _)]
    · intro b _ hb; simp [f, hb]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hvar : ∑ a : Fin n, (p a).toReal * (f a - x.ofLp i ^ 2) ^ 2 ≤ x.ofLp i ^ 2 := by
    have hterm : ∀ a : Fin n, (p a).toReal * (f a - x.ofLp i ^ 2) ^ 2 =
        (p a).toReal * (f a ^ 2 - 2 * x.ofLp i ^ 2 * f a + x.ofLp i ^ 4) := fun a ↦ by ring
    simp_rw [hterm, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hf2 : ∑ a : Fin n, (p a).toReal * f a ^ 2 = x.ofLp i ^ 2 := by
      have heq : ∀ a : Fin n, f a ^ 2 = f a := fun a ↦ by dsimp only [f]; split_ifs <;> norm_num
      simp_rw [heq]; exact hμ
    have hmid : ∑ a : Fin n, (p a).toReal * (2 * x.ofLp i ^ 2 * f a) = 2 * x.ofLp i ^ 4 := by
      have heq : ∀ a : Fin n, (p a).toReal * (2 * x.ofLp i ^ 2 * f a) =
          (2 * x.ofLp i ^ 2) * ((p a).toReal * f a) := fun a ↦ by ring
      simp_rw [heq, ← Finset.mul_sum, hμ]; ring
    have hlast : ∑ a : Fin n, (p a).toReal * x.ofLp i ^ 4 = x.ofLp i ^ 4 := by
      rw [← Finset.sum_mul, pmf_sum_toReal p, one_mul]
    rw [hf2, hmid, hlast]
    nlinarith [sq_nonneg (x.ofLp i ^ 2)]
  set τ : ℝ := δ / (4 * Real.sqrt (n : ℝ)) * |x.ofLp i| + δ ^ 2 / (8 * (n : ℝ))
  have hτ_pos : 0 < τ := by positivity
  let s : ℝ := if τ ≤ 2 * x.ofLp i ^ 2 then τ / (2 * x.ofLp i ^ 2) else 1
  have hs_pos : 0 < s := by
    dsimp only [s]; split_ifs with h
    · have hxp : 0 < 2 * x.ofLp i ^ 2 := lt_of_lt_of_le hτ_pos h
      exact div_pos hτ_pos hxp
    · exact zero_lt_one
  have hs_le1 : s ≤ 1 := by
    dsimp only [s]; split_ifs with h
    · have hxp : 0 < 2 * x.ofLp i ^ 2 := lt_of_lt_of_le hτ_pos h
      exact (div_le_one hxp).mpr h
    · exact le_rfl
  have hbd : ∀ a : Fin n, |s * (f a - ∑ b, (p b).toReal * f b)| ≤ 1 := by
    intro a
    rw [hμ, abs_mul, abs_of_pos hs_pos]
    have hxle : x.ofLp i ^ 2 ≤ 1 := by
      have h := EuclideanSpace.norm_sq_eq x
      rw [hx, one_pow] at h
      have hsingle : ‖x.ofLp i‖ ^ 2 ≤ ∑ j : Fin n, ‖x.ofLp j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin n ↦ ‖x.ofLp j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      simp only [Real.norm_eq_abs, sq_abs] at h hsingle
      linarith
    have hfa : |f a - x.ofLp i ^ 2| ≤ 1 := by
      have hx0 : 0 ≤ x.ofLp i ^ 2 := sq_nonneg _
      dsimp only [f]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    calc s * |f a - x.ofLp i ^ 2| ≤ 1 * 1 :=
          mul_le_mul hs_le1 hfa (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hbern := pmf_pi_bernstein_abs (N := N₁) p f hs_pos hbd (v := x.ofLp i ^ 2)
    (by rw [hμ]; exact hvar) (τ := τ)
  have hmatch :
      {ω₁ : Fin N₁ → Fin n |
        (N₁ : ℝ) * (δ / (4 * Real.sqrt (n : ℝ)) * |x.ofLp i| + δ ^ 2 / (8 * (n : ℝ))) ≤
          |∑ t : Fin N₁, ((if ω₁ t = i then (1 : ℝ) else 0) - x.ofLp i ^ 2)|} =
      {ω | (N₁ : ℝ) * τ ≤ |∑ t : Fin N₁, (f (ω t) - ∑ b, (p b).toReal * f b)|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hμ, τ]
    rfl
  rw [← hmatch] at hbern
  have hexp_le : -s * (N₁ : ℝ) * τ + s ^ 2 * (N₁ : ℝ) * x.ofLp i ^ 2 ≤ -4 * Real.log (n : ℝ) := by
    have hquad : (N₁ : ℝ) * δ ^ 2 / (64 * (n : ℝ)) ≤
        s * (N₁ : ℝ) * τ - s ^ 2 * (N₁ : ℝ) * x.ofLp i ^ 2 := by
      dsimp only [s]
      split_ifs with h
      · have hxp : 0 < x.ofLp i ^ 2 := by linarith
        have halg : (τ / (2 * x.ofLp i ^ 2)) * (N₁ : ℝ) * τ -
            (τ / (2 * x.ofLp i ^ 2)) ^ 2 * (N₁ : ℝ) * x.ofLp i ^ 2 =
            (N₁ : ℝ) * τ ^ 2 / (4 * x.ofLp i ^ 2) := by field_simp; ring
        rw [halg]
        have hτsq : δ ^ 2 / (16 * (n : ℝ)) * x.ofLp i ^ 2 ≤ τ ^ 2 := by
          have h1 : δ / (4 * Real.sqrt (n : ℝ)) * |x.ofLp i| ≤ τ := by
            dsimp only [τ]; linarith [show (0 : ℝ) ≤ δ ^ 2 / (8 * (n : ℝ)) by positivity]
          have h2 := pow_le_pow_left₀ (by positivity) h1 2
          have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
          calc δ ^ 2 / (16 * (n : ℝ)) * x.ofLp i ^ 2
              = (δ / (4 * Real.sqrt (n : ℝ)) * |x.ofLp i|) ^ 2 := by
                rw [mul_pow, div_pow, mul_pow, hsq, sq_abs]; ring
            _ ≤ τ ^ 2 := h2
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h16 : δ ^ 2 * x.ofLp i ^ 2 ≤ 16 * (n : ℝ) * τ ^ 2 := by
          have h16' : δ ^ 2 * x.ofLp i ^ 2 / (16 * (n : ℝ)) ≤ τ ^ 2 := by
            rwa [div_mul_eq_mul_div] at hτsq
          have h16'' := (div_le_iff₀ (by positivity : (0 : ℝ) < 16 * (n : ℝ))).mp h16'
          linarith
        calc (N₁ : ℝ) * δ ^ 2 * (4 * x.ofLp i ^ 2)
            = 4 * (N₁ : ℝ) * (δ ^ 2 * x.ofLp i ^ 2) := by ring
          _ ≤ 4 * (N₁ : ℝ) * (16 * (n : ℝ) * τ ^ 2) :=
              mul_le_mul_of_nonneg_left h16 (by positivity)
          _ = (N₁ : ℝ) * τ ^ 2 * (64 * (n : ℝ)) := by ring
      · have hbig : 2 * x.ofLp i ^ 2 ≤ τ := le_of_not_ge h
        have hτ2 : δ ^ 2 / (8 * (n : ℝ)) ≤ τ := by
          dsimp only [τ]; linarith [show (0 : ℝ) ≤ δ / (4 * Real.sqrt (n : ℝ)) * |x.ofLp i|
            by positivity]
        have hstep : (N₁ : ℝ) * (τ / 2) ≤ 1 * (N₁ : ℝ) * τ - 1 ^ 2 * (N₁ : ℝ) * x.ofLp i ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left hbig (le_of_lt hN₁_real)
          linarith
        have hstep2 : (N₁ : ℝ) * δ ^ 2 / (64 * (n : ℝ)) ≤ (N₁ : ℝ) * (τ / 2) := by
          calc (N₁ : ℝ) * δ ^ 2 / (64 * (n : ℝ))
              ≤ (N₁ : ℝ) * δ ^ 2 / (16 * (n : ℝ)) := by
                gcongr; norm_num
            _ = (N₁ : ℝ) * (δ ^ 2 / (8 * (n : ℝ)) / 2) := by ring
            _ ≤ (N₁ : ℝ) * (τ / 2) := by gcongr
        linarith
    have hN1_bound : 4 * Real.log (n : ℝ) ≤ (N₁ : ℝ) * δ ^ 2 / (64 * (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul := (div_le_iff₀ (sq_pos_of_pos hδ)).mp hN₁_ge
      linarith
    linarith
  calc ((pi (fun _ : Fin N₁ ↦ p)).toOuterMeasure _).toReal
      ≤ 2 * Real.exp (-s * (N₁ : ℝ) * τ + s ^ 2 * (N₁ : ℝ) * x.ofLp i ^ 2) := hbern
    _ ≤ 2 * Real.exp (-4 * Real.log (n : ℝ)) := by
        gcongr
    _ = 2 / (n : ℝ) ^ 4 := by
        have hexp : Real.exp (-4 * Real.log (n : ℝ)) = ((n : ℝ) ^ 4)⁻¹ := by
          rw [show -4 * Real.log (n : ℝ) = -((4 : ℕ) * Real.log (n : ℝ)) by norm_num,
            Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos]
        rw [hexp, div_eq_mul_inv]

private theorem stage1_failure_prob_le {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    let N₁ := tomographyN1 n δ
    let hxC : ‖tomographyRealState x‖ = 1 := by rw [norm_tomographyRealState, hx]
    ((pi (fun _ : Fin N₁ ↦ measure (tomographyRealState x) hxC)).toOuterMeasure
      {ω₁ | ¬ ∀ i : Fin n,
        |((tomographyMagEstimate ω₁).ofLp i - |x.ofLp i|)| ≤ δ / (2 * Real.sqrt (n : ℝ))}).toReal ≤
      2 / (n : ℝ) ^ 3 := by
  classical
  intro N₁ hxC
  have hN₁_pos : 0 < N₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hN₁_real : 0 < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁_pos
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hN₁_ge : 256 * (n : ℝ) * Real.log (n : ℝ) / δ ^ 2 ≤ (N₁ : ℝ) := by
    calc 256 * (n : ℝ) * Real.log (n : ℝ) / δ ^ 2
        ≤ (⌈256 * (n : ℝ) * Real.log (n : ℝ) / δ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (N₁ : ℝ) := Nat.cast_le.mpr (le_max_right 1 _)
  set q₁ : PMF (Fin N₁ → Fin n) := pi (fun _ : Fin N₁ ↦ measure (tomographyRealState x) hxC)
  let bad : Fin n → Set (Fin N₁ → Fin n) := fun i ↦
    {ω₁ | (N₁ : ℝ) * (δ / (4 * Real.sqrt (n : ℝ)) * |x.ofLp i| + δ ^ 2 / (8 * (n : ℝ))) ≤
      |∑ t : Fin N₁,
        ((if ω₁ t = i then (1 : ℝ) else 0) - x.ofLp i ^ 2)|}
  have hsub_union : {ω₁ : Fin N₁ → Fin n | ¬ ∀ i : Fin n,
      |((tomographyMagEstimate ω₁).ofLp i - |x.ofLp i|)| ≤ δ / (2 * Real.sqrt (n : ℝ))} ⊆
      ⋃ i : Fin n, bad i := by
    intro ω₁ hω₁
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hω₁
    rcases hω₁ with ⟨i, hi⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    simp only [bad, Set.mem_ofPred_eq]
    by_contra hlt
    push Not at hlt
    set pHat : ℝ := ((Finset.univ.filter (fun t : Fin N₁ ↦ ω₁ t = i)).card : ℝ) / (N₁ : ℝ)
    have hpHat_nonneg : 0 ≤ pHat := div_nonneg (Nat.cast_nonneg _) (le_of_lt hN₁_real)
    have hsum_eq : ∑ t : Fin N₁, ((if ω₁ t = i then (1 : ℝ) else 0) - x.ofLp i ^ 2) =
        (N₁ : ℝ) * (pHat - x.ofLp i ^ 2) := by
      rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      dsimp only [pHat]; field_simp
    rw [hsum_eq, abs_mul, abs_of_pos hN₁_real] at hlt
    have hdiff : |pHat - x.ofLp i ^ 2| ≤
        δ / (4 * Real.sqrt (n : ℝ)) * |x.ofLp i| + δ ^ 2 / (8 * (n : ℝ)) :=
      le_of_lt ((mul_lt_mul_iff_right₀ hN₁_real).mp hlt)
    have hy_eq : (tomographyMagEstimate ω₁).ofLp i = Real.sqrt pHat := rfl
    have hy_nonneg : 0 ≤ Real.sqrt pHat := Real.sqrt_nonneg _
    have hsq_bound : (Real.sqrt pHat - |x.ofLp i|) ^ 2 ≤ (δ / (2 * Real.sqrt (n : ℝ))) ^ 2 := by
      by_cases hbig : δ / (2 * Real.sqrt (n : ℝ)) ≤ |x.ofLp i|
      · have hpos_x : 0 < |x.ofLp i| := lt_of_lt_of_le (by positivity) hbig
        have hdenom : |x.ofLp i| ≤ Real.sqrt pHat + |x.ofLp i| := by linarith
        have hfac : |(Real.sqrt pHat - |x.ofLp i|)| * (Real.sqrt pHat + |x.ofLp i|) =
            |pHat - x.ofLp i ^ 2| := by
          rw [← abs_of_nonneg (by linarith : 0 ≤ Real.sqrt pHat + |x.ofLp i|), ← abs_mul]
          congr 1
          have h1 : Real.sqrt pHat ^ 2 = pHat := Real.sq_sqrt hpHat_nonneg
          have h2 : |x.ofLp i| ^ 2 = x.ofLp i ^ 2 := sq_abs _
          nlinarith
        have hlin : |(Real.sqrt pHat - |x.ofLp i|)| ≤ δ / (2 * Real.sqrt (n : ℝ)) := by
          have hmul : |(Real.sqrt pHat - |x.ofLp i|)| * |x.ofLp i| ≤
              δ / (2 * Real.sqrt (n : ℝ)) * |x.ofLp i| := by
            calc |(Real.sqrt pHat - |x.ofLp i|)| * |x.ofLp i|
                ≤ |(Real.sqrt pHat - |x.ofLp i|)| * (Real.sqrt pHat + |x.ofLp i|) :=
                  mul_le_mul_of_nonneg_left hdenom (abs_nonneg _)
              _ = |pHat - x.ofLp i ^ 2| := hfac
              _ ≤ δ / (4 * Real.sqrt (n : ℝ)) * |x.ofLp i| + δ ^ 2 / (8 * (n : ℝ)) := hdiff
              _ ≤ δ / (4 * Real.sqrt (n : ℝ)) * |x.ofLp i| +
                    δ / (4 * Real.sqrt (n : ℝ)) * |x.ofLp i| := by
                  have hterm2 : δ ^ 2 / (8 * (n : ℝ)) ≤
                      δ / (4 * Real.sqrt (n : ℝ)) * |x.ofLp i| := by
                    calc δ ^ 2 / (8 * (n : ℝ))
                        = δ / (4 * Real.sqrt (n : ℝ)) * (δ / (2 * Real.sqrt (n : ℝ))) := by
                          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
                            Real.mul_self_sqrt (le_of_lt hn_pos)
                          field_simp; nlinarith [hsq]
                      _ ≤ δ / (4 * Real.sqrt (n : ℝ)) * |x.ofLp i| :=
                          mul_le_mul_of_nonneg_left hbig (by positivity)
                  linarith
              _ = δ / (2 * Real.sqrt (n : ℝ)) * |x.ofLp i| := by ring
          exact (mul_le_mul_iff_left₀ hpos_x).mp hmul
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hlin 2
      · have hsmall : |x.ofLp i| ≤ δ / (2 * Real.sqrt (n : ℝ)) := le_of_not_ge hbig
        have hstep1 : (Real.sqrt pHat - |x.ofLp i|) ^ 2 ≤ |pHat - x.ofLp i ^ 2| := by
          have hle_add : |(Real.sqrt pHat - |x.ofLp i|)| ≤ Real.sqrt pHat + |x.ofLp i| := by
            rw [abs_le]; constructor <;> linarith [abs_nonneg (x.ofLp i)]
          have h1 : Real.sqrt pHat ^ 2 = pHat := Real.sq_sqrt hpHat_nonneg
          have h2 : |x.ofLp i| ^ 2 = x.ofLp i ^ 2 := sq_abs _
          calc (Real.sqrt pHat - |x.ofLp i|) ^ 2
              = |(Real.sqrt pHat - |x.ofLp i|)| * |(Real.sqrt pHat - |x.ofLp i|)| := by
                rw [← sq, sq_abs]
            _ ≤ |(Real.sqrt pHat - |x.ofLp i|)| * (Real.sqrt pHat + |x.ofLp i|) :=
                mul_le_mul_of_nonneg_left hle_add (abs_nonneg _)
            _ = |pHat - x.ofLp i ^ 2| := by
                rw [← abs_of_nonneg (by linarith [abs_nonneg (x.ofLp i)] :
                  0 ≤ Real.sqrt pHat + |x.ofLp i|), ← abs_mul]
                congr 1; nlinarith
        calc (Real.sqrt pHat - |x.ofLp i|) ^ 2
            ≤ δ / (4 * Real.sqrt (n : ℝ)) * |x.ofLp i| + δ ^ 2 / (8 * (n : ℝ)) :=
              hstep1.trans hdiff
          _ ≤ δ / (4 * Real.sqrt (n : ℝ)) * (δ / (2 * Real.sqrt (n : ℝ))) +
                δ ^ 2 / (8 * (n : ℝ)) := by
              gcongr
          _ = (δ / (2 * Real.sqrt (n : ℝ))) ^ 2 := by
              have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
              field_simp; nlinarith [hsq]
    have habs_le := sq_le_sq.mp hsq_bound
    rw [abs_of_nonneg (by positivity : 0 ≤ δ / (2 * Real.sqrt (n : ℝ)))] at habs_le
    rw [hy_eq] at hi
    linarith
  have hcoord_prob : ∀ i : Fin n, (q₁.toOuterMeasure (bad i)).toReal ≤ 2 / (n : ℝ) ^ 4 :=
    fun i ↦ stage1_coord_prob_le hn hx hδ i
  have hmono := q₁.toOuterMeasure.mono hsub_union
  have hunion :
      q₁.toOuterMeasure (⋃ i : Fin n, bad i) ≤ ∑ i : Fin n, q₁.toOuterMeasure (bad i) := by
    simpa [Set.biUnion_univ] using pmf_toOuterMeasure_biUnion_finset_le q₁
      (Finset.univ : Finset (Fin n)) bad
  have hsum_ne_top : (∑ i : Fin n, q₁.toOuterMeasure (bad i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ pmf_toOuterMeasure_ne_top _ _
  have htot := ENNReal.toReal_mono hsum_ne_top (hmono.trans hunion)
  rw [ENNReal.toReal_sum fun i _ ↦ pmf_toOuterMeasure_ne_top _ _] at htot
  calc (q₁.toOuterMeasure _).toReal
      ≤ ∑ i : Fin n, (q₁.toOuterMeasure (bad i)).toReal := htot
    _ ≤ ∑ _i : Fin n, (2 / (n : ℝ) ^ 4) := Finset.sum_le_sum fun i _ ↦ hcoord_prob i
    _ = (n : ℝ) * (2 / (n : ℝ) ^ 4) := by simp
    _ = 2 / (n : ℝ) ^ 3 := by field_simp

private theorem stage2_failure_prob_le {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) {δ : ℝ} (hδ : 0 < δ)
    (ω₁ : Fin (tomographyN1 n δ) → Fin n)
    (hω₁ : ∀ i : Fin n,
      |((tomographyMagEstimate ω₁).ofLp i - |x.ofLp i|)| ≤ δ / (2 * Real.sqrt (n : ℝ))) :
    let N₁ := tomographyN1 n δ
    let N₂ := tomographyN2 n δ
    have hN₁ : 0 < N₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    let hyC : ‖tomographySignState x (tomographyMagEstimate ω₁)‖ = 1 :=
      norm_tomographySignState hx (norm_tomographyMagEstimate hN₁ ω₁)
    ((pi (fun _ : Fin N₂ ↦
        measure (tomographySignState x (tomographyMagEstimate ω₁)) hyC)).toOuterMeasure
      {ω₂ | Real.sqrt 7 * δ < ‖x - tomographyEstimate ω₁ ω₂‖}).toReal ≤
      1 / (n : ℝ) ^ 3 := by
  classical
  intro N₁ N₂ hN₁ hyC
  set y := tomographyMagEstimate ω₁
  have hN₂_pos : 0 < N₂ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hN₂_real : 0 < (N₂ : ℝ) := Nat.cast_pos.mpr hN₂_pos
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hN₂_ge : 128 * (n : ℝ) * Real.log (n : ℝ) / δ ^ 2 ≤ (N₂ : ℝ) := by
    calc 128 * (n : ℝ) * Real.log (n : ℝ) / δ ^ 2
        ≤ (⌈128 * (n : ℝ) * Real.log (n : ℝ) / δ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (N₂ : ℝ) := Nat.cast_le.mpr (le_max_right 1 _)
  set q₂ : PMF (Fin N₂ → Bool × Fin n) :=
    pi (fun _ : Fin N₂ ↦ measure (tomographySignState x y) hyC)
  let bigSet : Finset (Fin n) := Finset.univ.filter (fun i ↦ δ / Real.sqrt (n : ℝ) < |x.ofLp i|)
  let badSign : Fin n → Set (Fin N₂ → Bool × Fin n) := fun i ↦
    {ω₂ |
      let c0 := (Finset.univ.filter (fun t : Fin N₂ ↦ ω₂ t = (false, i))).card
      let c1 := (Finset.univ.filter (fun t : Fin N₂ ↦ ω₂ t = (true, i))).card
      (0 < x.ofLp i ∧ c0 < c1) ∨ (x.ofLp i < 0 ∧ c1 ≤ c0)}
  have hsub_union :
      {ω₂ : Fin N₂ → Bool × Fin n | Real.sqrt 7 * δ < ‖x - tomographyEstimate ω₁ ω₂‖} ⊆
      ⋃ i ∈ bigSet, badSign i := by
    intro ω₂ hω₂
    simp only [Set.mem_ofPred_eq] at hω₂
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    have hnorm_sq : ‖x - tomographyEstimate ω₁ ω₂‖ ^ 2 ≤ 7 * δ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ i : Fin n,
          ‖(x - tomographyEstimate ω₁ ω₂).ofLp i‖ ^ 2 ≤ 7 * δ ^ 2 / (n : ℝ) := by
        intro i
        have hy_nonneg : 0 ≤ y.ofLp i := Real.sqrt_nonneg _
        have hdiff_i := hω₁ i
        rw [Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply]
        by_cases hbig : δ / Real.sqrt (n : ℝ) < |x.ofLp i|
        · have hi_mem : i ∈ bigSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbig⟩
          have hok := hnot i hi_mem
          simp only [badSign, Set.mem_ofPred_eq, not_or, not_and_or, not_lt, not_le] at hok
          have hsign_eq : (tomographyEstimate ω₁ ω₂).ofLp i =
              if 0 ≤ x.ofLp i then y.ofLp i else -y.ofLp i := by
            dsimp only [tomographyEstimate]
            rcases lt_trichotomy (x.ofLp i) 0 with hneg | hzero | hpos
            · have hgt : (Finset.univ.filter (fun t : Fin N₂ ↦ ω₂ t = (false, i))).card <
                  (Finset.univ.filter (fun t : Fin N₂ ↦ ω₂ t = (true, i))).card := by
                rcases hok.2 with h1 | h2
                · linarith
                · exact h2
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt)),
                ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hneg))]; ring
            · exfalso
              rw [hzero, abs_zero] at hbig
              linarith [show (0 : ℝ) < δ / Real.sqrt (n : ℝ) by positivity]
            · have hle : (Finset.univ.filter (fun t : Fin N₂ ↦ ω₂ t = (true, i))).card ≤
                  (Finset.univ.filter (fun t : Fin N₂ ↦ ω₂ t = (false, i))).card := by
                rcases hok.1 with h1 | h2
                · linarith
                · exact h2
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h),
                ite_eq_left_iff.mpr (fun h ↦ absurd (le_of_lt hpos) h)]; ring
          rw [hsign_eq]
          have habs_eq : |x.ofLp i - (if 0 ≤ x.ofLp i then y.ofLp i else -y.ofLp i)| =
              |(y.ofLp i - |x.ofLp i|)| := by
            split_ifs with h0
            · rw [abs_of_nonneg h0, abs_sub_comm]
            · rw [abs_of_neg (lt_of_not_ge h0)]; congr 1; ring
          rw [habs_eq]
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiff_i 2
          have hsqn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
          calc |(y.ofLp i - |x.ofLp i|)| ^ 2
              ≤ (δ / (2 * Real.sqrt (n : ℝ))) ^ 2 := hsq
            _ = δ ^ 2 / (4 * (n : ℝ)) := by rw [div_pow, mul_pow, hsqn]; ring
            _ ≤ 7 * δ ^ 2 / (n : ℝ) := by
                rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith [sq_nonneg δ]
        · have hsmall : |x.ofLp i| ≤ δ / Real.sqrt (n : ℝ) := le_of_not_gt hbig
          have hy_le : y.ofLp i ≤ 3 * δ / (2 * Real.sqrt (n : ℝ)) := by
            have h1 := (abs_le.mp hdiff_i).2
            have h32 : 3 * δ / (2 * Real.sqrt (n : ℝ)) =
                δ / Real.sqrt (n : ℝ) + δ / (2 * Real.sqrt (n : ℝ)) := by ring
            linarith
          have hest_abs : |(tomographyEstimate ω₁ ω₂).ofLp i| = y.ofLp i := by
            dsimp only [tomographyEstimate]
            split_ifs
            · simp [y, abs_of_nonneg hy_nonneg]
            · simp [y, abs_of_nonneg hy_nonneg]
          have htri : |x.ofLp i - (tomographyEstimate ω₁ ω₂).ofLp i| ≤
              5 * δ / (2 * Real.sqrt (n : ℝ)) := by
            calc |x.ofLp i - (tomographyEstimate ω₁ ω₂).ofLp i|
                ≤ |x.ofLp i| + |(tomographyEstimate ω₁ ω₂).ofLp i| := abs_sub _ _
              _ = |x.ofLp i| + y.ofLp i := by rw [hest_abs]
              _ ≤ δ / Real.sqrt (n : ℝ) + 3 * δ / (2 * Real.sqrt (n : ℝ)) := add_le_add hsmall hy_le
              _ = 5 * δ / (2 * Real.sqrt (n : ℝ)) := by ring
          have hsq := pow_le_pow_left₀ (abs_nonneg _) htri 2
          have hsqn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
          calc |x.ofLp i - (tomographyEstimate ω₁ ω₂).ofLp i| ^ 2
              ≤ (5 * δ / (2 * Real.sqrt (n : ℝ))) ^ 2 := hsq
            _ = 25 * δ ^ 2 / (4 * (n : ℝ)) := by rw [div_pow, mul_pow, mul_pow, hsqn]; ring
            _ ≤ 7 * δ ^ 2 / (n : ℝ) := by
                rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith [sq_nonneg δ]
      calc ∑ i : Fin n, ‖(x - tomographyEstimate ω₁ ω₂).ofLp i‖ ^ 2
          ≤ ∑ _i : Fin n, (7 * δ ^ 2 / (n : ℝ)) := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (n : ℝ) * (7 * δ ^ 2 / (n : ℝ)) := by simp
        _ = 7 * δ ^ 2 := by field_simp
    have hlt_sq : 7 * δ ^ 2 < ‖x - tomographyEstimate ω₁ ω₂‖ ^ 2 := by
      have h := pow_lt_pow_left₀ hω₂ (by positivity) (by norm_num : 2 ≠ 0)
      rwa [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)] at h
    linarith
  have hbig_prob : ∀ i ∈ bigSet, (q₂.toOuterMeasure (badSign i)).toReal ≤ 1 / (n : ℝ) ^ 4 := by
    intro i hi_mem
    have hbig : δ / Real.sqrt (n : ℝ) < |x.ofLp i| := (Finset.mem_filter.mp hi_mem).2
    have hxi_pos : 0 < |x.ofLp i| := lt_trans (by positivity) hbig
    have hhalf : δ / (2 * Real.sqrt (n : ℝ)) = (δ / Real.sqrt (n : ℝ)) / 2 := by ring
    have hy_lo : |x.ofLp i| / 2 < y.ofLp i := by
      have h1 := (abs_le.mp (hω₁ i)).1
      linarith
    have hy_hi : y.ofLp i < 3 * |x.ofLp i| / 2 := by
      have h2 := (abs_le.mp (hω₁ i)).2
      linarith
    let p : PMF (Bool × Fin n) := measure (tomographySignState x y) hyC
    let sgn : ℝ := if 0 < x.ofLp i then 1 else -1
    let f : Bool × Fin n → ℝ := fun a ↦
      if a = (false, i) then -sgn else if a = (true, i) then sgn else 0
    have hq0 : (p (false, i)).toReal = (x.ofLp i + y.ofLp i) ^ 2 / 4 := by
      simp only [p, measure_apply, tomographySignState]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ENNReal.toReal_ofReal (sq_nonneg _)]
      ring
    have hq1 : (p (true, i)).toReal = (x.ofLp i - y.ofLp i) ^ 2 / 4 := by
      simp only [p, measure_apply, tomographySignState]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ENNReal.toReal_ofReal (sq_nonneg _)]
      ring
    have hμ : ∑ a : Bool × Fin n, (p a).toReal * f a = -(|x.ofLp i| * y.ofLp i) := by
      let S2 : Finset (Bool × Fin n) := {(false, i), (true, i)}
      have hsub : ∑ a : Bool × Fin n, (p a).toReal * f a = ∑ a ∈ S2, (p a).toReal * f a := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S2) fun a _ ha ↦ ?_
        have h0 : a ≠ (false, i) := fun h ↦ ha (by simp [S2, h])
        have h1 : a ≠ (true, i) := fun h ↦ ha (by simp [S2, h])
        simp [f, h0, h1]
      rw [hsub]
      have hne : (false, i) ∉ ({(true, i)} : Finset (Bool × Fin n)) := by simp
      simp only [S2, Finset.sum_insert hne, Finset.sum_singleton]
      have hf0 : f (false, i) = -sgn := by simp [f]
      have hf1 : f (true, i) = sgn := by simp [f]
      rw [hf0, hf1, hq0, hq1]
      dsimp only [sgn]
      split_ifs with hp
      · rw [abs_of_pos hp]; ring
      · have hneg : x.ofLp i < 0 := lt_of_le_of_ne (le_of_not_gt hp) (fun h0 ↦ by
          rw [h0, abs_zero] at hxi_pos; linarith)
        rw [abs_of_neg hneg]; ring
    have hvar : ∑ a : Bool × Fin n, (p a).toReal * (f a - ∑ b, (p b).toReal * f b) ^ 2 ≤
        2 * x.ofLp i ^ 2 := by
      have hsub_var : ∑ a : Bool × Fin n, (p a).toReal * (f a - ∑ b, (p b).toReal * f b) ^ 2 ≤
          ∑ a : Bool × Fin n, (p a).toReal * f a ^ 2 := by
        set μf := ∑ b : Bool × Fin n, (p b).toReal * f b
        have hexp : ∑ a : Bool × Fin n, (p a).toReal * (f a - μf) ^ 2 =
            (∑ a : Bool × Fin n, (p a).toReal * f a ^ 2) - μf ^ 2 := by
          have hterm : ∀ a, (p a).toReal * (f a - μf) ^ 2 =
              (p a).toReal * f a ^ 2 - 2 * μf * ((p a).toReal * f a) +
                (p a).toReal * μf ^ 2 := fun a ↦ by ring
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul, pmf_sum_toReal p, one_mul]
          dsimp only [μf]; ring
        rw [hexp]; nlinarith [sq_nonneg μf]
      have hsq2 : ∑ a : Bool × Fin n, (p a).toReal * f a ^ 2 =
          (x.ofLp i ^ 2 + y.ofLp i ^ 2) / 2 := by
        let S2 : Finset (Bool × Fin n) := {(false, i), (true, i)}
        have hsub : ∑ a : Bool × Fin n, (p a).toReal * f a ^ 2 =
            ∑ a ∈ S2, (p a).toReal * f a ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ S2) fun a _ ha ↦ ?_
          have h0 : a ≠ (false, i) := fun h ↦ ha (by simp [S2, h])
          have h1 : a ≠ (true, i) := fun h ↦ ha (by simp [S2, h])
          simp [f, h0, h1]
        rw [hsub]
        have hne : (false, i) ∉ ({(true, i)} : Finset (Bool × Fin n)) := by simp
        simp only [S2, Finset.sum_insert hne, Finset.sum_singleton]
        have hf0 : f (false, i) ^ 2 = 1 := by dsimp only [f, sgn]; simp
        have hf1 : f (true, i) ^ 2 = 1 := by dsimp only [f, sgn]; simp
        rw [hf0, hf1, hq0, hq1]; ring
      have hy_sq : y.ofLp i ^ 2 ≤ 9 / 4 * x.ofLp i ^ 2 := by
        have h1 : 0 ≤ y.ofLp i := Real.sqrt_nonneg _
        have h2 := pow_le_pow_left₀ h1 (le_of_lt hy_hi) 2
        nlinarith [sq_abs (x.ofLp i)]
      nlinarith [sq_nonneg (x.ofLp i)]
    have hbd : ∀ a : Bool × Fin n,
        |(1 / 8 : ℝ) * (f a - ∑ b, (p b).toReal * f b)| ≤ 1 := by
      intro a
      rw [hμ, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      have hfa : |f a| ≤ 1 := by dsimp only [f, sgn]; split_ifs <;> norm_num
      have hxle : |x.ofLp i| ≤ 1 := by
        have h := EuclideanSpace.norm_sq_eq x
        rw [hx, one_pow] at h
        have hsingle : ‖x.ofLp i‖ ^ 2 ≤ ∑ j : Fin n, ‖x.ofLp j‖ ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin n ↦ ‖x.ofLp j‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        simp only [Real.norm_eq_abs, sq_abs] at h hsingle
        have habs := sq_le_sq.mp (by rw [one_pow, sq_abs]; linarith : |x.ofLp i| ^ 2 ≤ 1 ^ 2)
        simpa [abs_abs] using habs
      have hyle : y.ofLp i ≤ 1 := by
        have h := EuclideanSpace.norm_sq_eq y
        rw [norm_tomographyMagEstimate hN₁ ω₁, one_pow] at h
        have hsingle : ‖y.ofLp i‖ ^ 2 ≤ ∑ j : Fin n, ‖y.ofLp j‖ ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin n ↦ ‖y.ofLp j‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        simp only [Real.norm_eq_abs, sq_abs] at h hsingle
        have habs := sq_le_sq.mp (by rw [one_pow]; linarith : y.ofLp i ^ 2 ≤ 1 ^ 2)
        rwa [abs_of_nonneg (show 0 ≤ y.ofLp i from Real.sqrt_nonneg _), abs_one] at habs
      have htri : |f a - -(|x.ofLp i| * y.ofLp i)| ≤ 2 := by
        have hy_nn : 0 ≤ y.ofLp i := Real.sqrt_nonneg _
        calc |f a - -(|x.ofLp i| * y.ofLp i)|
            = |f a + |x.ofLp i| * y.ofLp i| := by ring_nf
          _ ≤ |f a| + |(|x.ofLp i| * y.ofLp i)| := abs_add_le _ _
          _ = |f a| + |x.ofLp i| * y.ofLp i := by
              rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) hy_nn)]
          _ ≤ 1 + 1 * 1 := by nlinarith
          _ = 2 := by norm_num
      linarith
    have hsub_bad : badSign i ⊆
        {ω₂ | (N₂ : ℝ) * (x.ofLp i ^ 2 / 2) ≤
          ∑ t : Fin N₂, (f (ω₂ t) - ∑ b, (p b).toReal * f b)} := by
      intro ω₂ hω₂
      simp only [badSign, Set.mem_ofPred_eq] at hω₂ ⊢
      rw [hμ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_neg, sub_neg_eq_add]
      have hsum_f : ∑ t : Fin N₂, f (ω₂ t) =
          sgn * (((Finset.univ.filter (fun t : Fin N₂ ↦ ω₂ t = (true, i))).card : ℝ) -
            ((Finset.univ.filter (fun t : Fin N₂ ↦ ω₂ t = (false, i))).card : ℝ)) := by
        have hdecomp : ∀ t : Fin N₂, f (ω₂ t) =
            sgn * (if ω₂ t = (true, i) then (1 : ℝ) else 0) -
              sgn * (if ω₂ t = (false, i) then (1 : ℝ) else 0) := fun t ↦ by
          dsimp only [f]
          by_cases h0 : ω₂ t = (false, i)
          · simp [h0]
          · by_cases h1 : ω₂ t = (true, i)
            · simp [h1]
            · simp [h0, h1]
        simp_rw [hdecomp, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
        ring
      rw [hsum_f]
      have hnonneg_sum : 0 ≤ sgn *
          (((Finset.univ.filter (fun t : Fin N₂ ↦ ω₂ t = (true, i))).card : ℝ) -
            ((Finset.univ.filter (fun t : Fin N₂ ↦ ω₂ t = (false, i))).card : ℝ)) := by
        rcases hω₂ with ⟨hp, hlt⟩ | ⟨hneg, hle⟩
        · have hsgn : sgn = 1 := ite_eq_left_iff.mpr (fun h ↦ absurd hp h)
          rw [hsgn, one_mul]
          have hreal : ((Finset.univ.filter (fun t : Fin N₂ ↦ ω₂ t = (false, i))).card : ℝ) <
              ((Finset.univ.filter (fun t : Fin N₂ ↦ ω₂ t = (true, i))).card : ℝ) := by
            exact_mod_cast hlt
          linarith
        · have hsgn : sgn = -1 :=
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (le_of_lt hneg)))
          rw [hsgn]
          have hreal : ((Finset.univ.filter (fun t : Fin N₂ ↦ ω₂ t = (true, i))).card : ℝ) ≤
              ((Finset.univ.filter (fun t : Fin N₂ ↦ ω₂ t = (false, i))).card : ℝ) := by
            exact_mod_cast hle
          linarith
      have hgap : x.ofLp i ^ 2 / 2 ≤ |x.ofLp i| * y.ofLp i := by
        have h := mul_le_mul_of_nonneg_left (le_of_lt hy_lo) (abs_nonneg (x.ofLp i))
        have hsq : |x.ofLp i| * (|x.ofLp i| / 2) = x.ofLp i ^ 2 / 2 := by
          rw [← mul_div_assoc, ← sq, sq_abs]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hgap (le_of_lt hN₂_real)
      linarith
    have hbern := pmf_pi_bernstein_upper (N := N₂) p f (s := 1 / 8) (τ := x.ofLp i ^ 2 / 2)
      (v := 2 * x.ofLp i ^ 2) (by norm_num) hbd hvar
    have hmono := ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
      (q₂.toOuterMeasure.mono hsub_bad)
    have hexp_le : -(1 / 8 : ℝ) * (N₂ : ℝ) * (x.ofLp i ^ 2 / 2) +
        (1 / 8 : ℝ) ^ 2 * (N₂ : ℝ) * (2 * x.ofLp i ^ 2) ≤ -4 * Real.log (n : ℝ) := by
      have hxsq : δ ^ 2 / (n : ℝ) ≤ x.ofLp i ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) (le_of_lt hbig) 2
        rw [div_pow, Real.sq_sqrt (le_of_lt hn_pos), sq_abs] at hsq
        exact hsq
      have hN2_bound : 4 * Real.log (n : ℝ) ≤ (N₂ : ℝ) * δ ^ 2 / (32 * (n : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hmul := (div_le_iff₀ (sq_pos_of_pos hδ)).mp hN₂_ge
        linarith
      have hcoeff : -(1 / 8 : ℝ) * (N₂ : ℝ) * (x.ofLp i ^ 2 / 2) +
          (1 / 8 : ℝ) ^ 2 * (N₂ : ℝ) * (2 * x.ofLp i ^ 2) =
          -((N₂ : ℝ) * x.ofLp i ^ 2 / 32) := by ring
      rw [hcoeff]
      have hcomp : (N₂ : ℝ) * δ ^ 2 / (32 * (n : ℝ)) ≤ (N₂ : ℝ) * x.ofLp i ^ 2 / 32 := by
        have h := mul_le_mul_of_nonneg_left hxsq (le_of_lt hN₂_real)
        have h1 : (N₂ : ℝ) * (δ ^ 2 / (n : ℝ)) / 32 = (N₂ : ℝ) * δ ^ 2 / (32 * (n : ℝ)) := by ring
        linarith
      linarith
    calc (q₂.toOuterMeasure (badSign i)).toReal
        ≤ Real.exp (-(1 / 8 : ℝ) * (N₂ : ℝ) * (x.ofLp i ^ 2 / 2) +
            (1 / 8 : ℝ) ^ 2 * (N₂ : ℝ) * (2 * x.ofLp i ^ 2)) := hmono.trans hbern
      _ ≤ Real.exp (-4 * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hexp_le
      _ = 1 / (n : ℝ) ^ 4 := by
          have hexp : Real.exp (-4 * Real.log (n : ℝ)) = ((n : ℝ) ^ 4)⁻¹ := by
            rw [show -4 * Real.log (n : ℝ) = -((4 : ℕ) * Real.log (n : ℝ)) by norm_num,
              Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos]
          rw [hexp, one_div]
  have hmono := q₂.toOuterMeasure.mono hsub_union
  have hunion := pmf_toOuterMeasure_biUnion_finset_le q₂ bigSet badSign
  have hsum_ne_top : (∑ i ∈ bigSet, q₂.toOuterMeasure (badSign i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ pmf_toOuterMeasure_ne_top _ _
  have htot := ENNReal.toReal_mono hsum_ne_top (hmono.trans hunion)
  rw [ENNReal.toReal_sum fun i _ ↦ pmf_toOuterMeasure_ne_top _ _] at htot
  have hcard_le : (bigSet.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_univ bigSet).trans_eq (Fintype.card_fin n)
  calc (q₂.toOuterMeasure _).toReal
      ≤ ∑ i ∈ bigSet, (q₂.toOuterMeasure (badSign i)).toReal := htot
    _ ≤ ∑ _i ∈ bigSet, (1 / (n : ℝ) ^ 4) := Finset.sum_le_sum fun i hi ↦ hbig_prob i hi
    _ = (bigSet.card : ℝ) * (1 / (n : ℝ) ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (1 / (n : ℝ) ^ 4) := by gcongr
    _ = 1 / (n : ℝ) ^ 3 := by field_simp

/-! ### Theorem 3 (`vector state tomography`, `main.tex:369-371`) -/

/-- **Theorem 3** (`vector state tomography`, `main.tex:369-371`; Kerenidis–Prakash 2018):
for every dimension `n ≥ 2`, unit vector `x ∈ ℝ^n`, and precision `δ > 0`, the two-stage quantum
vector state tomography distribution `tomographyDistribution x hx δ` satisfies:
1. Every estimate `x̄` in its support is a unit vector (`‖x̄‖ = 1`).
2. Total sample count `N₁ + N₂ = O(n ln n / δ²)` (specifically
   `tomographyN1 n δ + tomographyN2 n δ ≤ 384 * n * ln n / δ² + 4`).
3. With probability at least `1 - 1 / n^(83/100)`, the estimate satisfies `‖x - x̄‖ ≤ √7 δ`. -/
theorem theorem3_vector_state_tomography {n : ℕ} (hn : 2 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    (∀ xBar ∈ (tomographyDistribution x hx δ).support, ‖xBar‖ = 1) ∧
    ((tomographyN1 n δ + tomographyN2 n δ : ℕ) : ℝ) ≤
      384 * (n : ℝ) * Real.log (n : ℝ) / δ ^ 2 + 4 ∧
    1 - 1 / (n : ℝ) ^ (83 / 100 : ℝ) ≤
      ((tomographyDistribution x hx δ).toOuterMeasure
        {xBar | ‖x - xBar‖ ≤ Real.sqrt 7 * δ}).toReal := by
  classical
  set N₁ := tomographyN1 n δ
  set N₂ := tomographyN2 n δ
  have hN₁_pos : 0 < N₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  refine ⟨?_, ?_, ?_⟩
  · intro xBar hxBar
    simp only [tomographyDistribution, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hxBar
    rcases hxBar with ⟨ω₁, _, ω₂, _, rfl⟩
    exact norm_tomographyEstimate hN₁_pos ω₁ ω₂
  · have h1 : (N₁ : ℝ) ≤ 256 * (n : ℝ) * Real.log (n : ℝ) / δ ^ 2 + 2 := by
      dsimp only [N₁, tomographyN1]
      rcases max_cases 1 ⌈256 * (n : ℝ) * Real.log (n : ℝ) / δ ^ 2⌉₊ with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; simp only [Nat.cast_one]
        linarith [show (0 : ℝ) < 256 * (n : ℝ) * Real.log (n : ℝ) / δ ^ 2 by positivity]
      · rw [h]
        have hlt := Nat.ceil_lt_add_one
          (show (0 : ℝ) ≤ 256 * (n : ℝ) * Real.log (n : ℝ) / δ ^ 2 by positivity)
        linarith
    have h2 : (N₂ : ℝ) ≤ 128 * (n : ℝ) * Real.log (n : ℝ) / δ ^ 2 + 2 := by
      dsimp only [N₂, tomographyN2]
      rcases max_cases 1 ⌈128 * (n : ℝ) * Real.log (n : ℝ) / δ ^ 2⌉₊ with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; simp only [Nat.cast_one]
        linarith [show (0 : ℝ) < 128 * (n : ℝ) * Real.log (n : ℝ) / δ ^ 2 by positivity]
      · rw [h]
        have hlt := Nat.ceil_lt_add_one
          (show (0 : ℝ) ≤ 128 * (n : ℝ) * Real.log (n : ℝ) / δ ^ 2 by positivity)
        linarith
    have hsum : 256 * (n : ℝ) * Real.log (n : ℝ) / δ ^ 2 +
        128 * (n : ℝ) * Real.log (n : ℝ) / δ ^ 2 =
        384 * (n : ℝ) * Real.log (n : ℝ) / δ ^ 2 := by ring
    push_cast
    linarith
  · set dist := tomographyDistribution x hx δ
    set bad : Set (EuclideanSpace ℝ (Fin n)) := {xBar | Real.sqrt 7 * δ < ‖x - xBar‖}
    set good : Set (EuclideanSpace ℝ (Fin n)) := {xBar | ‖x - xBar‖ ≤ Real.sqrt 7 * δ}
    have hne_dist : ∀ s : Set (EuclideanSpace ℝ (Fin n)), dist.toOuterMeasure s ≠ ⊤ :=
      pmf_toOuterMeasure_ne_top dist
    have hcompl : dist.toOuterMeasure good + dist.toOuterMeasure bad = 1 := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
      have hpt : ∀ z : EuclideanSpace ℝ (Fin n),
          Set.indicator good dist z + Set.indicator bad dist z = dist z := by
        intro z
        by_cases hz : ‖x - z‖ ≤ Real.sqrt 7 * δ
        · have hg : z ∈ good := hz
          have hb : z ∉ bad := by simp only [bad, Set.mem_ofPred_eq]; linarith
          simp [Set.indicator, hg, hb]
        · have hg : z ∉ good := hz
          have hb : z ∈ bad := by simp only [bad, Set.mem_ofPred_eq]; exact lt_of_not_ge hz
          simp [Set.indicator, hg, hb]
      simp_rw [hpt]
      exact dist.tsum_coe
    have hcompl_real :
        (dist.toOuterMeasure good).toReal = 1 - (dist.toOuterMeasure bad).toReal := by
      have h1 := congrArg ENNReal.toReal hcompl
      rw [ENNReal.toReal_add (hne_dist _) (hne_dist _), ENNReal.toReal_one] at h1
      linarith
    rw [hcompl_real]
    have hbad_le : (dist.toOuterMeasure bad).toReal ≤ 3 / (n : ℝ) ^ 3 := by
      let hxC : ‖tomographyRealState x‖ = 1 := by rw [norm_tomographyRealState, hx]
      let p₁ : PMF (Fin N₁ → Fin n) := pi (fun _ : Fin N₁ ↦ measure (tomographyRealState x) hxC)
      let p₂ : (Fin N₁ → Fin n) → PMF (Fin N₂ → Bool × Fin n) := fun ω₁ ↦
        pi (fun _ : Fin N₂ ↦
          measure (tomographySignState x (tomographyMagEstimate ω₁))
            (norm_tomographySignState hx (norm_tomographyMagEstimate hN₁_pos ω₁)))
      let good₁ : Set (Fin N₁ → Fin n) :=
        {ω₁ | ∀ i : Fin n,
          |((tomographyMagEstimate ω₁).ofLp i - |x.ofLp i|)| ≤ δ / (2 * Real.sqrt (n : ℝ))}
      have hbind : dist.toOuterMeasure bad =
          ∑ ω₁ : Fin N₁ → Fin n,
            p₁ ω₁ *
              ((p₂ ω₁).toOuterMeasure
                {ω₂ | Real.sqrt 7 * δ < ‖x - tomographyEstimate ω₁ ω₂‖}) := by
        dsimp only [dist, tomographyDistribution]
        rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
        refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_
        congr 1
        rw [PMF.toOuterMeasure_map_apply]
        rfl
      rw [hbind, ENNReal.toReal_sum fun ω₁ _ ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (pmf_toOuterMeasure_ne_top _ _)]
      have hsplit : ∑ ω₁ : Fin N₁ → Fin n,
            (p₁ ω₁ *
              ((p₂ ω₁).toOuterMeasure
                {ω₂ | Real.sqrt 7 * δ < ‖x - tomographyEstimate ω₁ ω₂‖})).toReal ≤
          ∑ ω₁ : Fin N₁ → Fin n,
            ((if ω₁ ∈ good₁ then (p₁ ω₁).toReal * (1 / (n : ℝ) ^ 3) else 0) +
             (if ω₁ ∉ good₁ then (p₁ ω₁).toReal else 0)) := by
        refine Finset.sum_le_sum fun ω₁ _ ↦ ?_
        rw [ENNReal.toReal_mul]
        by_cases hg : ω₁ ∈ good₁
        · simp only [hg, not_true_eq_false, ↓reduceIte, add_zero]
          exact mul_le_mul_of_nonneg_left (stage2_failure_prob_le hn hx hδ ω₁ hg)
            ENNReal.toReal_nonneg
        · simp only [hg, not_false_eq_true, ↓reduceIte, zero_add]
          have hle1 : ((p₂ ω₁).toOuterMeasure
              {ω₂ | Real.sqrt 7 * δ < ‖x - tomographyEstimate ω₁ ω₂‖}).toReal ≤ 1 := by
            have := pmf_toOuterMeasure_le_one (p₂ ω₁)
              {ω₂ | Real.sqrt 7 * δ < ‖x - tomographyEstimate ω₁ ω₂‖}
            exact (ENNReal.toReal_le_toReal (pmf_toOuterMeasure_ne_top _ _) ENNReal.one_ne_top).mpr
              this
          calc (p₁ ω₁).toReal * _ ≤ (p₁ ω₁).toReal * 1 :=
                mul_le_mul_of_nonneg_left hle1 ENNReal.toReal_nonneg
            _ = (p₁ ω₁).toReal := mul_one _
      rw [Finset.sum_add_distrib] at hsplit
      have hterm1 : ∑ ω₁ : Fin N₁ → Fin n,
            (if ω₁ ∈ good₁ then (p₁ ω₁).toReal * (1 / (n : ℝ) ^ 3) else 0) ≤
          1 / (n : ℝ) ^ 3 := by
        calc ∑ ω₁ : Fin N₁ → Fin n,
              (if ω₁ ∈ good₁ then (p₁ ω₁).toReal * (1 / (n : ℝ) ^ 3) else 0)
            ≤ ∑ ω₁ : Fin N₁ → Fin n, (p₁ ω₁).toReal * (1 / (n : ℝ) ^ 3) := by
              refine Finset.sum_le_sum fun ω₁ _ ↦ ?_
              split_ifs
              · exact le_rfl
              · exact mul_nonneg ENNReal.toReal_nonneg (by positivity)
          _ = (∑ ω₁ : Fin N₁ → Fin n, (p₁ ω₁).toReal) * (1 / (n : ℝ) ^ 3) :=
              (Finset.sum_mul _ _ _).symm
          _ = 1 / (n : ℝ) ^ 3 := by rw [pmf_sum_toReal p₁, one_mul]
      have hterm2 : ∑ ω₁ : Fin N₁ → Fin n, (if ω₁ ∉ good₁ then (p₁ ω₁).toReal else 0) ≤
          2 / (n : ℝ) ^ 3 := by
        have hbad_eq : (p₁.toOuterMeasure {ω₁ | ω₁ ∉ good₁}).toReal =
            ∑ ω₁ : Fin N₁ → Fin n, (if ω₁ ∉ good₁ then (p₁ ω₁).toReal else 0) := by
          rw [PMF.toOuterMeasure_apply_fintype,
            ENNReal.toReal_sum fun ω₁ _ ↦ by
              by_cases h : ω₁ ∉ good₁
              · simp [Set.indicator, h, PMF.apply_ne_top]
              · simp [Set.indicator, h]]
          refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_
          by_cases h : ω₁ ∉ good₁ <;> simp [Set.indicator, h]
        rw [← hbad_eq]
        exact stage1_failure_prob_le hn hx hδ
      have h12 : (1 : ℝ) / (n : ℝ) ^ 3 + 2 / (n : ℝ) ^ 3 = 3 / (n : ℝ) ^ 3 := by ring
      linarith
    have h3_le : 3 / (n : ℝ) ^ 3 ≤ 1 / (n : ℝ) ^ (83 / 100 : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hrpow_le : (n : ℝ) ^ (83 / 100 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      rw [Real.rpow_one] at hrpow_le
      have hrpow_pos : 0 < (n : ℝ) ^ (83 / 100 : ℝ) := Real.rpow_pos_of_pos hn_pos _
      rw [div_le_div_iff₀ (pow_pos hn_pos 3) hrpow_pos]
      calc 3 * (n : ℝ) ^ (83 / 100 : ℝ) ≤ 3 * (n : ℝ) := by gcongr
        _ ≤ 1 * (n : ℝ) ^ 3 := by nlinarith [sq_nonneg ((n : ℝ) - 2)]
    linarith

/-- Unconditional non-degenerate witness for Theorem 3 (`vector state tomography`): `n = 2`,
unit vector `x = (3 / 5, -4 / 5)` (mixed signs, non-basis), and `δ = 1 / 2`. -/
theorem witness_theorem3_nonvacuous :
    ∃ (x : EuclideanSpace ℝ (Fin 2)) (hx : ‖x‖ = 1) (δ : ℝ),
      0 < δ ∧ x.ofLp 0 > 0 ∧ x.ofLp 1 < 0 ∧
      (∀ xBar ∈ (tomographyDistribution x hx δ).support, ‖xBar‖ = 1) ∧
      1 - 1 / (2 : ℝ) ^ (83 / 100 : ℝ) ≤
        ((tomographyDistribution x hx δ).toOuterMeasure
          {xBar | ‖x - xBar‖ ≤ Real.sqrt 7 * δ}).toReal := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, -4 / 5]
  have hx : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [x]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  rcases theorem3_vector_state_tomography (n := 2) le_rfl x hx (by norm_num : (0 : ℝ) < 1 / 2)
    with ⟨hunit, _, hprob⟩
  refine ⟨x, hx, 1 / 2, by norm_num, by norm_num [x], by norm_num [x], hunit, by simpa using hprob⟩

end Papers.arxiv_1908_06720

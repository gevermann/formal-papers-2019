module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcos Matabuena, "Energy distance and
   kernel mean embedding for two sample survival test", arXiv:1901.00833 (v1),
   https://arxiv.org/abs/1901.00833v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_1901_00833.KaplanMeierConsistency

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import Papers.arxiv_1901_00833.StuteExpectationAux

/-!
# Stute Expectation Bounds and Kaplan–Meier U-Statistic Consistency

Finite-sample Stute expectation bounds for Kaplan–Meier integrals and U-statistics under
independent atomless right censoring in Lean under standard Lean axioms, supporting the censored
two-sample energy-distance and kernel-mean-embedding tests of `arXiv:1901.00833v1`.

## Main declarations

- `Papers.arxiv_1901_00833.integrable_sum_kmWeight_mul`,
  `Papers.arxiv_1901_00833.integral_sum_kmWeight_mul_le`: finite-sample integrability and Stute
  expectation bound $\mathbb{E}[\sum_i W_{i:n}\,\varphi(X_i)] \le \int \varphi\,\mathrm{d}P'$ for
  all Borel measurable $\varphi \ge 0$ integrable against `censoredLimitMeasure P Q`.

## Source correspondence

From `document.tex` (`arXiv:1901.00833v1`):
- Section 5.1, lines 860–942 (Eqs. 19–26) and Section 5.3.2, lines 1292–1377: Stute's (1994)
  finite-sample Kaplan–Meier moment bound (`integral_sum_kmWeight_mul_le`).

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_1901_00833

/-! ### 1. Stute's Finite-Sample Kaplan–Meier Expectation Bound -/

section StuteExpectationBound

private lemma integral_card_filter_pi (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (p : ℝ → Prop) [DecidablePred p] (hp : MeasurableSet {x | p x}) :
    ∀ (m : ℕ) (f : ℕ → ℝ),
      ∫ c, f ((Finset.univ.filter fun j : Fin m ↦ p (c j)).card) ∂(Measure.pi fun _ : Fin m ↦ Q) =
        ∑ k ∈ Finset.range (m + 1),
          (m.choose k : ℝ) * (Q.real {x | p x}) ^ k * (1 - Q.real {x | p x}) ^ (m - k) * f k
  | 0, f => by simp
  | m + 1, f => by
    let pr : ℝ := Q.real {x | p x}
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ Q) 0
    have hcard : ∀ c : Fin (m + 1) → ℝ,
        (Finset.univ.filter fun j : Fin (m + 1) ↦ p (c j)).card =
          (if p (c 0) then 1 else 0) +
            (Finset.univ.filter fun r : Fin m ↦ p (c (Fin.succ r))).card := fun c ↦ by
      simp only [Finset.card_filter]
      exact Fin.sum_univ_succAbove (fun j ↦ if p (c j) then 1 else 0) 0
    let G : ℝ × (Fin m → ℝ) → ℝ := fun q ↦
      f ((if p q.1 then 1 else 0) + (Finset.univ.filter fun r : Fin m ↦ p (q.2 r)).card)
    have hG_meas : Measurable G := by
      have hcnt : Measurable fun q : ℝ × (Fin m → ℝ) ↦
          (if p q.1 then 1 else 0) + (Finset.univ.filter fun r : Fin m ↦ p (q.2 r)).card := by
        have heq : (fun q : ℝ × (Fin m → ℝ) ↦
            ((Finset.univ.filter fun r : Fin m ↦ p (q.2 r)).card : ℕ)) =
            fun q ↦ ∑ r : Fin m, if p (q.2 r) then 1 else 0 := by
          ext q; exact Finset.card_filter _ _
        change Measurable fun q : ℝ × (Fin m → ℝ) ↦
          (if p q.1 then 1 else 0) + (fun q : ℝ × (Fin m → ℝ) ↦
            (Finset.univ.filter fun r : Fin m ↦ p (q.2 r)).card) q
        rw [heq]
        exact (Measurable.ite (hp.preimage measurable_fst) measurable_const measurable_const).add
          (Finset.measurable_sum Finset.univ fun r _ ↦ Measurable.ite
            (hp.preimage ((measurable_pi_apply r).comp measurable_snd))
            measurable_const measurable_const)
      exact measurable_of_countable f |>.comp hcnt
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ k ≤ m + 1, ‖f k‖ ≤ B := by
      let S := (Finset.range (m + 2)).image (fun k ↦ ‖f k‖)
      refine ⟨S.max' (by simp [S]), fun k hk ↦ Finset.le_max' S ‖f k‖ ?_⟩
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
    have hG_int : Integrable G (Q.prod (Measure.pi fun _ : Fin m ↦ Q)) := by
      refine (integrable_const B).mono' hG_meas.aestronglyMeasurable (ae_of_all _ fun q ↦ hB _ ?_)
      have hle : (Finset.univ.filter fun r : Fin m ↦ p (q.2 r)).card ≤ m :=
        (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m)
      split_ifs <;> omega
    have hcomp : ∀ c : Fin (m + 1) → ℝ,
        f ((Finset.univ.filter fun j : Fin (m + 1) ↦ p (c j)).card) = G (e c) := fun c ↦ by
      dsimp [G, e]
      rw [hcard c]
      rfl
    simp_rw [hcomp]
    rw [hmp.integral_comp' G, integral_prod _ hG_int]
    let I₁ := ∫ y : Fin m → ℝ, f (1 + (Finset.univ.filter fun r : Fin m ↦ p (y r)).card)
      ∂(Measure.pi fun _ : Fin m ↦ Q)
    let I₀ := ∫ y : Fin m → ℝ, f ((Finset.univ.filter fun r : Fin m ↦ p (y r)).card)
      ∂(Measure.pi fun _ : Fin m ↦ Q)
    have hinner : (fun x : ℝ ↦ ∫ y : Fin m → ℝ, G (x, y) ∂(Measure.pi fun _ : Fin m ↦ Q)) =
        fun x ↦ if p x then I₁ else I₀ := by
      ext x; by_cases hx : p x <;> simp [G, hx, I₁, I₀]
    have hsplit_Q : ∫ x : ℝ, (if p x then I₁ else I₀) ∂Q = pr * I₁ + (1 - pr) * I₀ := by
      have heq : (fun x : ℝ ↦ if p x then I₁ else I₀) =
          fun x ↦ I₀ + (I₁ - I₀) * ({y | p y}).indicator (fun _ ↦ (1 : ℝ)) x := by
        ext x; by_cases hx : p x <;> simp [hx]
      have hind_p : (∫ x : ℝ, ({y | p y}).indicator (fun _ ↦ (1 : ℝ)) x ∂Q) = pr := by
        change (∫ x : ℝ, ({y | p y}).indicator (1 : ℝ → ℝ) x ∂Q) = pr
        rw [integral_indicator_one hp]
      rw [heq, integral_add (integrable_const I₀)
        (((integrable_const (1 : ℝ)).indicator hp).const_mul (I₁ - I₀)),
        integral_const, probReal_univ, one_smul, integral_const_mul, hind_p]
      ring
    rw [hinner, hsplit_Q]
    dsimp [I₁, I₀]
    rw [integral_card_filter_pi Q p hp m (fun k ↦ f (1 + k)), integral_card_filter_pi Q p hp m f]
    change pr * ∑ k ∈ Finset.range (m + 1),
          (m.choose k : ℝ) * pr ^ k * (1 - pr) ^ (m - k) * f (1 + k) +
        (1 - pr) * ∑ k ∈ Finset.range (m + 1),
          (m.choose k : ℝ) * pr ^ k * (1 - pr) ^ (m - k) * f k =
      ∑ k ∈ Finset.range (m + 2),
        ((m + 1).choose k : ℝ) * pr ^ k * (1 - pr) ^ (m + 1 - k) * f k
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_range_succ' _ (m + 1),
      Finset.sum_range_succ _ m]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
      Nat.choose_self, Nat.sub_self, Nat.succ_sub_succ_eq_sub]
    have hsum_add :
        (∑ k ∈ Finset.range m,
            (1 - pr) * ((m.choose (k + 1) : ℝ) * pr ^ (k + 1) *
              (1 - pr) ^ (m - (k + 1)) * f (k + 1))) +
          ∑ k ∈ Finset.range m,
            pr * ((m.choose k : ℝ) * pr ^ k * (1 - pr) ^ (m - k) * f (k + 1)) =
        ∑ k ∈ Finset.range m,
          ((m + 1).choose (k + 1) : ℝ) * pr ^ (k + 1) * (1 - pr) ^ (m - k) * f (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k + 1 ≤ m := Finset.mem_range.mp hk
      have hpow1 : (1 - pr) * (1 - pr) ^ (m - (k + 1)) = (1 - pr) ^ (m - k) := by
        rw [← pow_succ', show m - (k + 1) + 1 = m - k by omega]
      rw [Nat.choose_succ_succ, Nat.cast_add]
      calc (1 - pr) * ((m.choose (k + 1) : ℝ) * pr ^ (k + 1) *
              (1 - pr) ^ (m - (k + 1)) * f (k + 1)) +
            pr * ((m.choose k : ℝ) * pr ^ k * (1 - pr) ^ (m - k) * f (k + 1))
          = (m.choose (k + 1) : ℝ) * pr ^ (k + 1) *
              ((1 - pr) * (1 - pr) ^ (m - (k + 1))) * f (k + 1) +
            (m.choose k : ℝ) * (pr * pr ^ k) * (1 - pr) ^ (m - k) * f (k + 1) := by ring
        _ = ((m.choose k : ℝ) + (m.choose (k + 1) : ℝ)) * pr ^ (k + 1) *
              (1 - pr) ^ (m - k) * f (k + 1) := by rw [hpow1, ← pow_succ']; ring
    have hrhs_split :
        (∑ k ∈ Finset.range (m + 1),
            ((m + 1).choose (k + 1) : ℝ) * pr ^ (k + 1) * (1 - pr) ^ (m - k) * f (k + 1)) =
          (∑ k ∈ Finset.range m,
              ((m + 1).choose (k + 1) : ℝ) * pr ^ (k + 1) * (1 - pr) ^ (m - k) * f (k + 1)) +
            pr ^ (m + 1) * f (m + 1) := by
      rw [Finset.sum_range_succ _ m, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero]; ring
    have hsplit2 :
        (∑ x ∈ Finset.range (m + 1),
            pr * ((m.choose x : ℝ) * pr ^ x * (1 - pr) ^ (m - x) * f (1 + x))) =
          (∑ x ∈ Finset.range m,
              pr * ((m.choose x : ℝ) * pr ^ x * (1 - pr) ^ (m - x) * f (x + 1))) +
            pr ^ (m + 1) * f (m + 1) := by
      rw [Finset.sum_range_succ _ m, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero]
      simp_rw [show ∀ x : ℕ, 1 + x = x + 1 from fun x ↦ by omega]
      rw [pow_succ']; ring
    have hsplit3 :
        (∑ x ∈ Finset.range (m + 1),
            (1 - pr) * ((m.choose x : ℝ) * pr ^ x * (1 - pr) ^ (m - x) * f x)) =
          (1 - pr) ^ (m + 1) * f 0 +
            ∑ x ∈ Finset.range m,
              (1 - pr) * ((m.choose (x + 1) : ℝ) * pr ^ (x + 1) *
                (1 - pr) ^ (m - (x + 1)) * f (x + 1)) := by
      rw [Finset.sum_range_succ' _ m, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
        Nat.sub_zero, pow_succ']; ring
    have hsplit2' :
        (∑ x ∈ Finset.range m,
            pr * ((m.choose x : ℝ) * pr ^ x * (1 - pr) ^ (m - x) * f (1 + x))) +
          pr * (pr ^ m * 1 * f (1 + m)) =
        (∑ x ∈ Finset.range m,
            pr * ((m.choose x : ℝ) * pr ^ x * (1 - pr) ^ (m - x) * f (x + 1))) +
          pr ^ (m + 1) * f (m + 1) := by
      have hsucc :
          (∑ x ∈ Finset.range (m + 1),
              pr * ((m.choose x : ℝ) * pr ^ x * (1 - pr) ^ (m - x) * f (1 + x))) =
            (∑ x ∈ Finset.range m,
                pr * ((m.choose x : ℝ) * pr ^ x * (1 - pr) ^ (m - x) * f (1 + x))) +
              pr * (pr ^ m * 1 * f (1 + m)) := by
        rw [Finset.sum_range_succ _ m, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero,
          one_mul, mul_one]
      rw [← hsucc, hsplit2]
    rw [hrhs_split, ← hsum_add]
    calc (∑ x ∈ Finset.range m,
            pr * ((m.choose x : ℝ) * pr ^ x * (1 - pr) ^ (m - x) * f (1 + x))) +
          pr * (pr ^ m * 1 * f (1 + m)) +
          ∑ i ∈ Finset.range (m + 1),
            (1 - pr) * ((m.choose i : ℝ) * pr ^ i * (1 - pr) ^ (m - i) * f i)
        = ((∑ x ∈ Finset.range m,
              pr * ((m.choose x : ℝ) * pr ^ x * (1 - pr) ^ (m - x) * f (x + 1))) +
            pr ^ (m + 1) * f (m + 1)) +
            ((1 - pr) ^ (m + 1) * f 0 +
              ∑ x ∈ Finset.range m,
                (1 - pr) * ((m.choose (x + 1) : ℝ) * pr ^ (x + 1) *
                  (1 - pr) ^ (m - (x + 1)) * f (x + 1))) := by
          rw [hsplit2', hsplit3]
      _ = (∑ k ∈ Finset.range m,
              (1 - pr) * ((m.choose (k + 1) : ℝ) * pr ^ (k + 1) *
                (1 - pr) ^ (m - (k + 1)) * f (k + 1)) +
            ∑ k ∈ Finset.range m,
              pr * ((m.choose k : ℝ) * pr ^ k * (1 - pr) ^ (m - k) * f (k + 1))) +
            pr ^ (m + 1) * f (m + 1) +
          (1 - pr) ^ (m + 1) * f 0 := by ring

private lemma mul_survivalFun_integral_inv_card_le_one (Q : Measure ℝ) [IsProbabilityMeasure Q]
    [NullSingletonClass Q] (m : ℕ) (t : ℝ) :
    ((m + 1 : ℕ) : ℝ) * survivalFun Q t *
        (∫ c, (1 / (((Finset.univ.filter fun j : Fin m ↦ t ≤ c j).card : ℝ) + 1))
          ∂(Measure.pi fun _ : Fin m ↦ Q)) ≤ 1 := by
  have hp_eq : Q.real {x | t ≤ x} = survivalFun Q t := by
    have hsing := measureReal_singleton_eq_sub_survivalFun Q t
    have h0 : Q.real {t} = 0 := by simp [measureReal_def, measure_singleton]
    change Q.real (Set.Ici t) = survivalFun Q t; linarith
  let p : ℝ := Q.real {x | t ≤ x}
  have hp_le : p ≤ 1 := measureReal_le_one
  rw [← hp_eq]
  rw [integral_card_filter_pi Q (fun x ↦ t ≤ x) measurableSet_Ici m (fun k ↦ 1 / ((k : ℝ) + 1)),
    Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      ((m + 1 : ℕ) : ℝ) * p *
          ((m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k) * (1 / ((k : ℝ) + 1))) =
        ((m + 1).choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (m + 1 - (k + 1)) := fun k _ ↦ by
    have hchoose : ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) =
        ((m + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m k
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.succ_sub_succ_eq_sub]
    calc ((m + 1 : ℕ) : ℝ) * p *
          ((m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k) * (1 / ((k : ℝ) + 1)))
        = (((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ)) * (p * p ^ k) * (1 - p) ^ (m - k) /
            ((k : ℝ) + 1) := by ring
      _ = ((m + 1).choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (m - k) := by
          rw [hchoose, ← pow_succ']; field_simp [hk1_ne]
  rw [Finset.sum_congr rfl hterm]
  have hbinom : 1 = (1 - p) ^ (m + 1) +
      ∑ k ∈ Finset.range (m + 1),
        ((m + 1).choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (m + 1 - (k + 1)) := by
    have h1 := add_pow p (1 - p) (m + 1)
    rw [add_sub_cancel, one_pow, Finset.sum_range_succ' _ (m + 1)] at h1
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, mul_one] at h1
    have hsum :
        (∑ k ∈ Finset.range (m + 1),
            p ^ (k + 1) * (1 - p) ^ (m + 1 - (k + 1)) * ((m + 1).choose (k + 1) : ℝ)) =
          ∑ k ∈ Finset.range (m + 1),
            ((m + 1).choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (m + 1 - (k + 1)) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have hnn : 0 ≤ (1 - p) ^ (m + 1) := pow_nonneg (sub_nonneg.mpr hp_le) (m + 1)
  linarith

private lemma lintegral_sum_kmWeight_mul_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {T C : Fin n → Ω → ℝ} {P Q : Measure ℝ}
    [NullSingletonClass P] [NullSingletonClass Q]
    (hIndep : iIndepFun (fun i ω ↦ (T i ω, C i ω)) μ)
    (hTC : ∀ i, IndepFun (T i) (C i) μ) (hT : ∀ i, HasLaw (T i) P μ)
    (hC : ∀ i, HasLaw (C i) Q μ) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω, (∑ i : Fin n,
        ENNReal.ofReal (kmWeight (fun j ↦ censoredTime (T j) (C j) ω)
          (fun j ↦ eventIndicator (T j) (C j) ω) i) *
          φ (censoredTime (T i) (C i) ω)) ∂μ ≤
      ∫⁻ x, φ x ∂(censoredLimitMeasure P Q) := by
  cases n with
  | zero => simp
  | succ m =>
    let _ : IsProbabilityMeasure P := (hT 0).isProbabilityMeasure_iff.mp inferInstance
    let _ : IsProbabilityMeasure Q := (hC 0).isProbabilityMeasure_iff.mp inferInstance
    have hpair_law : ∀ i : Fin (m + 1), HasLaw (fun ω ↦ (T i ω, C i ω)) (P.prod Q) μ :=
      fun i ↦ (hTC i).hasLaw_prod (hT i) (hC i)
    let Z : Ω → Fin (m + 1) → ℝ × ℝ := fun ω i ↦ (T i ω, C i ω)
    have hZ_aem : AEMeasurable Z μ := .of_eval fun i ↦ (hpair_law i).aemeasurable
    let ν := Measure.pi fun _ : Fin (m + 1) ↦ P.prod Q
    have hZ_map : μ.map Z = ν := by
      rw [hIndep.map_fun_eq_pi_map (fun i ↦ (hpair_law i).aemeasurable),
        show (fun i : Fin (m + 1) ↦ μ.map fun ω ↦ (T i ω, C i ω)) = fun _ ↦ P.prod Q from
          funext fun i ↦ (hpair_law i).map_eq]
    let Xz : (Fin (m + 1) → ℝ × ℝ) → Fin (m + 1) → ℝ := fun z j ↦ min (z j).1 (z j).2
    let δz : (Fin (m + 1) → ℝ × ℝ) → Fin (m + 1) → Bool := fun z j ↦ decide ((z j).1 ≤ (z j).2)
    have hXz : ∀ j, Measurable fun z : Fin (m + 1) → ℝ × ℝ ↦ Xz z j := fun j ↦
      (measurable_fst.comp (measurable_pi_apply j)).min
        (measurable_snd.comp (measurable_pi_apply j))
    have hδz : ∀ j, Measurable fun z : Fin (m + 1) → ℝ × ℝ ↦ δz z j := fun j ↦ by
      have heq : (fun z : Fin (m + 1) → ℝ × ℝ ↦ δz z j) =
          fun z ↦ if (z j).1 ≤ (z j).2 then true else false := by
        ext z; dsimp [δz]; by_cases h : (z j).1 ≤ (z j).2 <;> simp [h]
      rw [heq]
      exact Measurable.ite (measurableSet_le (measurable_fst.comp (measurable_pi_apply j))
        (measurable_snd.comp (measurable_pi_apply j))) measurable_const measurable_const
    let G : Fin (m + 1) → (Fin (m + 1) → ℝ × ℝ) → ℝ≥0∞ := fun i z ↦
      ENNReal.ofReal (kmWeight (Xz z) (δz z) i) * φ (Xz z i)
    have hG_meas : ∀ i, Measurable (G i) := fun i ↦
      (measurable_kmWeight_sample hXz hδz i).ennreal_ofReal.mul (hφ.comp (hXz i))
    have hpull : ∫⁻ ω, (∑ i : Fin (m + 1),
          ENNReal.ofReal (kmWeight (fun j ↦ censoredTime (T j) (C j) ω)
            (fun j ↦ eventIndicator (T j) (C j) ω) i) *
            φ (censoredTime (T i) (C i) ω)) ∂μ =
        ∑ i : Fin (m + 1), ∫⁻ z, G i z ∂ν := by
      have heq : ∀ ω, (∑ i : Fin (m + 1),
          ENNReal.ofReal (kmWeight (fun j ↦ censoredTime (T j) (C j) ω)
            (fun j ↦ eventIndicator (T j) (C j) ω) i) *
            φ (censoredTime (T i) (C i) ω)) =
          (fun z ↦ ∑ i : Fin (m + 1), G i z) (Z ω) := fun ω ↦ by
        simp [G, Xz, δz, Z]
      simp_rw [heq]
      rw [← lintegral_map' (Finset.measurable_sum Finset.univ fun i _ ↦ hG_meas i).aemeasurable
        hZ_aem, hZ_map, lintegral_finsetSum Finset.univ (fun i _ ↦ hG_meas i)]
    rw [hpull]
    have hterm_le : ∀ i : Fin (m + 1),
        ∫⁻ z, G i z ∂ν ≤
          ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ)) * ∫⁻ x, φ x ∂(censoredLimitMeasure P Q) :=
      fun i ↦ by
        let ei := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ × ℝ) i
        have hmpi := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ P.prod Q) i
        let eu := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin m)
        have hmpu := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m) (fun _ ↦ P) (fun _ ↦ Q)
        have hGi_eq : ∀ z : Fin (m + 1) → ℝ × ℝ,
            G i z = ENNReal.ofReal (if (z i).1 ≤ (z i).2 then 1 else 0) *
              ENNReal.ofReal (auxKmFactor (z i).1
                (fun r ↦ min (z (i.succAbove r)).1 (z (i.succAbove r)).2)
                (fun r ↦ decide ((z (i.succAbove r)).1 ≤ (z (i.succAbove r)).2))) *
              φ (z i).1 := fun z ↦ by
          dsimp [G, Xz, δz]
          rw [kmWeight_eq_auxKmFactor]
          by_cases hle : (z i).1 ≤ (z i).2
          · have hdec : decide ((z i).1 ≤ (z i).2) = true := decide_eq_true hle
            have hmin : min (z i).1 (z i).2 = (z i).1 := min_eq_left hle
            rw [ite_eq_left hdec, ite_eq_left hle, one_mul, ENNReal.ofReal_one, one_mul]
            simp [Function.comp_def, hmin]
          · simp [hle]
        let H_inner : (ℝ × ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) → ℝ≥0∞ := fun p ↦
          ENNReal.ofReal (if p.1.1 ≤ p.1.2 then 1 else 0) *
            ENNReal.ofReal (auxKmFactor p.1.1 (fun r ↦ min (p.2.1 r) (p.2.2 r))
              (fun r ↦ decide (p.2.1 r ≤ p.2.2 r))) *
            φ p.1.1
        have hH_meas : Measurable H_inner := by
          have hm_ind : Measurable fun p : (ℝ × ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) ↦
              (if p.1.1 ≤ p.1.2 then (1 : ℝ) else 0) :=
            Measurable.ite (measurableSet_le (measurable_fst.comp measurable_fst)
              (measurable_snd.comp measurable_fst)) measurable_const measurable_const
          have hm_X : Measurable fun p : (ℝ × ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) ↦
              fun r : Fin m ↦ min (p.2.1 r) (p.2.2 r) :=
            measurable_pi_iff.mpr fun r ↦
              ((measurable_pi_apply r).comp (measurable_fst.comp measurable_snd)).min
                ((measurable_pi_apply r).comp (measurable_snd.comp measurable_snd))
          have hm_d : Measurable fun p : (ℝ × ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) ↦
              fun r : Fin m ↦ decide (p.2.1 r ≤ p.2.2 r) :=
            measurable_pi_iff.mpr fun r ↦ by
              have heq : (fun p : (ℝ × ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) ↦
                  decide (p.2.1 r ≤ p.2.2 r)) =
                  fun p ↦ if p.2.1 r ≤ p.2.2 r then true else false := by
                ext p; by_cases h : p.2.1 r ≤ p.2.2 r <;> simp [h]
              rw [heq]
              exact Measurable.ite (measurableSet_le
                ((measurable_pi_apply r).comp (measurable_fst.comp measurable_snd))
                ((measurable_pi_apply r).comp (measurable_snd.comp measurable_snd)))
                measurable_const measurable_const
          have hm_aux : Measurable fun p : (ℝ × ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) ↦
              auxKmFactor p.1.1 (fun r ↦ min (p.2.1 r) (p.2.2 r))
                (fun r ↦ decide (p.2.1 r ≤ p.2.2 r)) :=
            measurable_auxKmFactor.comp
              ((hm_X.prodMk hm_d).prodMk (measurable_fst.comp measurable_fst))
          exact (hm_ind.ennreal_ofReal.mul hm_aux.ennreal_ofReal).mul
            (hφ.comp (measurable_fst.comp measurable_fst))
        let e_tot : (Fin (m + 1) → ℝ × ℝ) ≃ᵐ
            (ℝ × ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) :=
          ei.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (ℝ × ℝ)) eu)
        have hGi_comp : ∀ z, G i z = H_inner (e_tot z) := fun z ↦ by
          rw [hGi_eq z]; rfl
        have hmp_tot : MeasurePreserving e_tot ν
            ((P.prod Q).prod
              ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q))) :=
          (MeasurePreserving.id (P.prod Q) |>.prod hmpu).comp hmpi
        have hGi_eq_comp : (fun z ↦ G i z) = fun z ↦ H_inner (e_tot z) :=
          funext hGi_comp
        rw [hGi_eq_comp, MeasurePreserving.lintegral_comp_emb hmp_tot e_tot.measurableEmbedding
          H_inner, lintegral_prod _ hH_meas.aemeasurable]
        have hstep1 : ∀ tc : ℝ × ℝ,
            (∫⁻ Tc : (Fin m → ℝ) × (Fin m → ℝ), H_inner (tc, Tc)
                ∂((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q))) ≤
              ENNReal.ofReal (if tc.1 ≤ tc.2 then 1 else 0) *
                ENNReal.ofReal
                  (∫ c, (1 / (((Finset.univ.filter fun j : Fin m ↦ tc.1 ≤ c j).card : ℝ) + 1))
                    ∂(Measure.pi fun _ : Fin m ↦ Q)) *
                φ tc.1 := fun tc ↦ by
          have hmeas_Tc : Measurable fun Tc : (Fin m → ℝ) × (Fin m → ℝ) ↦ H_inner (tc, Tc) :=
            hH_meas.comp (measurable_const.prodMk measurable_id)
          rw [lintegral_prod_symm _ hmeas_Tc.aemeasurable]
          have hinner_T : ∀ c : Fin m → ℝ,
              (∫⁻ T' : Fin m → ℝ, H_inner (tc, (T', c)) ∂(Measure.pi fun _ : Fin m ↦ P)) ≤
                ENNReal.ofReal (if tc.1 ≤ tc.2 then 1 else 0) *
                  ENNReal.ofReal
                    (1 / (((Finset.univ.filter fun j : Fin m ↦ tc.1 ≤ c j).card : ℝ) + 1)) *
                  φ tc.1 := fun c ↦ by
            have hconst_prod :
                (fun T' : Fin m → ℝ ↦ H_inner (tc, (T', c))) =
                  fun T' ↦ (ENNReal.ofReal (if tc.1 ≤ tc.2 then 1 else 0) * φ tc.1) *
                    ENNReal.ofReal
                      (auxKmFactor tc.1 (fun r ↦ min (T' r) (c r))
                        (fun r ↦ decide (T' r ≤ c r))) := by
              ext T'; dsimp only [H_inner]; ring
            rw [hconst_prod,
              lintegral_const_mul _ (measurable_auxKmFactor_censored tc.1 c).ennreal_ofReal]
            have hint_T : Integrable
                (fun T' : Fin m → ℝ ↦
                  auxKmFactor tc.1 (fun r ↦ min (T' r) (c r)) (fun r ↦ decide (T' r ≤ c r)))
                (Measure.pi fun _ : Fin m ↦ P) :=
              (integrable_const (1 : ℝ)).mono'
                (measurable_auxKmFactor_censored tc.1 c).aestronglyMeasurable
                (ae_of_all _ fun T' ↦ by
                  rw [Real.norm_of_nonneg (auxKmFactor_nonneg _ _ _)]
                  exact auxKmFactor_le_one _ _ _)
            rw [← ofReal_integral_eq_lintegral_ofReal hint_T
              (ae_of_all _ fun _ ↦ auxKmFactor_nonneg _ _ _)]
            calc (ENNReal.ofReal (if tc.1 ≤ tc.2 then 1 else 0) * φ tc.1) *
                  ENNReal.ofReal
                    (∫ T', auxKmFactor tc.1 (fun r ↦ min (T' r) (c r)) (fun r ↦ decide (T' r ≤ c r))
                      ∂Measure.pi fun _ ↦ P)
                ≤ (ENNReal.ofReal (if tc.1 ≤ tc.2 then 1 else 0) * φ tc.1) *
                    ENNReal.ofReal
                      (1 / (((Finset.univ.filter fun j : Fin m ↦ tc.1 ≤ c j).card : ℝ) + 1)) :=
                  mul_le_mul_right (ENNReal.ofReal_le_ofReal (integral_auxKmFactor_le m P tc.1 c)) _
              _ = ENNReal.ofReal (if tc.1 ≤ tc.2 then 1 else 0) *
                    ENNReal.ofReal
                      (1 / (((Finset.univ.filter fun j : Fin m ↦ tc.1 ≤ c j).card : ℝ) + 1)) *
                    φ tc.1 := by ring
          refine (lintegral_mono hinner_T).trans_eq ?_
          have hm_card : Measurable fun c : Fin m → ℝ ↦
              (1 / (((Finset.univ.filter fun j : Fin m ↦ tc.1 ≤ c j).card : ℝ) + 1)) := by
            have heq : (fun c : Fin m → ℝ ↦
                ((Finset.univ.filter fun j : Fin m ↦ tc.1 ≤ c j).card : ℝ)) =
                fun c ↦ ∑ j : Fin m, if tc.1 ≤ c j then (1 : ℝ) else 0 := by
              ext c; rw [Finset.card_filter, Nat.cast_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
            exact measurable_const.div ((heq ▸ Finset.measurable_sum Finset.univ fun j _ ↦
              Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply j))
                measurable_const measurable_const).add measurable_const)
          have hint_card : Integrable
              (fun c : Fin m → ℝ ↦
                1 / (((Finset.univ.filter fun j : Fin m ↦ tc.1 ≤ c j).card : ℝ) + 1))
              (Measure.pi fun _ : Fin m ↦ Q) :=
            (integrable_const (1 : ℝ)).mono' hm_card.aestronglyMeasurable
              (ae_of_all _ fun c ↦ by
                have hcard_nn' : (0 : ℝ) ≤
                    ((Finset.univ.filter fun j : Fin m ↦ tc.1 ≤ c j).card : ℝ) :=
                  Nat.cast_nonneg _
                have hden : (0 : ℝ) <
                    ((Finset.univ.filter fun j : Fin m ↦ tc.1 ≤ c j).card : ℝ) + 1 := by
                  linarith
                rw [Real.norm_of_nonneg (one_div_nonneg.mpr hden.le), div_le_one hden]
                linarith)
          have hpull_c :
              (fun c : Fin m → ℝ ↦
                ENNReal.ofReal (if tc.1 ≤ tc.2 then 1 else 0) *
                  ENNReal.ofReal
                    (1 / (((Finset.univ.filter fun j : Fin m ↦ tc.1 ≤ c j).card : ℝ) + 1)) *
                  φ tc.1) =
                fun c ↦ (ENNReal.ofReal (if tc.1 ≤ tc.2 then 1 else 0) * φ tc.1) *
                  ENNReal.ofReal
                    (1 / (((Finset.univ.filter fun j : Fin m ↦ tc.1 ≤ c j).card : ℝ) + 1)) := by
            ext c; ring
          have hcard_nn : ∀ c : Fin m → ℝ,
              0 ≤ 1 / (((Finset.univ.filter fun j : Fin m ↦ tc.1 ≤ c j).card : ℝ) + 1) :=
            fun _ ↦ by positivity
          rw [hpull_c, lintegral_const_mul _ hm_card.ennreal_ofReal,
            ← ofReal_integral_eq_lintegral_ofReal hint_card (ae_of_all _ hcard_nn)]
          ring
        refine (lintegral_mono hstep1).trans ?_
        let gQ : ℝ → ℝ := fun t ↦
          ∫ c, (1 / (((Finset.univ.filter fun j : Fin m ↦ t ≤ c j).card : ℝ) + 1))
            ∂(Measure.pi fun _ : Fin m ↦ Q)
        have hgQ_meas : Measurable gQ := by
          have hgQ_eq : gQ = fun t ↦ ∑ k ∈ Finset.range (m + 1),
              (m.choose k : ℝ) * (survivalFun Q t) ^ k * (1 - survivalFun Q t) ^ (m - k) *
                (1 / ((k : ℝ) + 1)) := by
            ext t
            have hp_eq : Q.real {x | t ≤ x} = survivalFun Q t := by
              have hsing := measureReal_singleton_eq_sub_survivalFun Q t
              have h0 : Q.real {t} = 0 := by simp [measureReal_def, measure_singleton]
              change Q.real (Set.Ici t) = survivalFun Q t; linarith
            dsimp [gQ]
            rw [integral_card_filter_pi Q (fun x ↦ t ≤ x) measurableSet_Ici m
              (fun k ↦ 1 / ((k : ℝ) + 1)), hp_eq]
          rw [hgQ_eq]
          exact Finset.measurable_sum _ fun k _ ↦
            (((measurable_const.mul ((measurable_survivalFun Q).pow_const k)).mul
              ((measurable_const.sub (measurable_survivalFun Q)).pow_const (m - k))).mul
              measurable_const)
        have hmeas_tc : Measurable fun tc : ℝ × ℝ ↦
            ENNReal.ofReal (if tc.1 ≤ tc.2 then 1 else 0) * ENNReal.ofReal (gQ tc.1) * φ tc.1 :=
          ((Measurable.ite (measurableSet_le measurable_fst measurable_snd)
            measurable_const measurable_const).ennreal_ofReal.mul
            (hgQ_meas.comp measurable_fst).ennreal_ofReal).mul (hφ.comp measurable_fst)
        rw [lintegral_prod _ hmeas_tc.aemeasurable]
        have hstep2 : ∀ t : ℝ,
            (∫⁻ c₀ : ℝ,
                ENNReal.ofReal (if t ≤ c₀ then 1 else 0) * ENNReal.ofReal (gQ t) * φ t ∂Q) =
              ENNReal.ofReal (survivalFun Q t * gQ t) * φ t := fun t ↦ by
          have hind_c₀ : (∫⁻ c₀ : ℝ, ENNReal.ofReal (if t ≤ c₀ then 1 else 0) ∂Q) =
              ENNReal.ofReal (survivalFun Q t) := by
            have heq : (fun c₀ : ℝ ↦ ENNReal.ofReal (if t ≤ c₀ then (1 : ℝ) else 0)) =
                (Set.Ici t).indicator 1 := by ext c₀; by_cases h : t ≤ c₀ <;> simp [h]
            have hp_eq : Q.real (Set.Ici t) = survivalFun Q t := by
              have hsing := measureReal_singleton_eq_sub_survivalFun Q t
              have h0 : Q.real {t} = 0 := by simp [measureReal_def, measure_singleton]
              linarith
            rw [heq, lintegral_indicator_one measurableSet_Ici, ← hp_eq, measureReal_def,
              ENNReal.ofReal_toReal (measure_ne_top Q _)]
          have hm_ind : Measurable fun c₀ : ℝ ↦
              ENNReal.ofReal (if t ≤ c₀ then (1 : ℝ) else 0) :=
            (Measurable.ite (measurableSet_le measurable_const measurable_id)
              measurable_const measurable_const).ennreal_ofReal
          have hpull_t :
              (fun c₀ : ℝ ↦
                ENNReal.ofReal (if t ≤ c₀ then 1 else 0) * ENNReal.ofReal (gQ t) * φ t) =
                fun c₀ ↦ ENNReal.ofReal (if t ≤ c₀ then 1 else 0) *
                  (ENNReal.ofReal (gQ t) * φ t) := by
            ext c₀; ring
          rw [hpull_t, lintegral_mul_const _ hm_ind, hind_c₀, ← mul_assoc,
            ← ENNReal.ofReal_mul (survivalFun_nonneg Q t)]
        simp_rw [hstep2]
        have hae_P : ∀ᵐ t ∂P,
            ENNReal.ofReal (survivalFun Q t * gQ t) * φ t ≤
              ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ)) * (posObsSet P Q).indicator φ t := by
          filter_upwards [compl_mem_ae_iff.mpr (measure_survivalFun_eq_zero P)] with t htP
          change survivalFun P t ≠ 0 at htP
          have hSP_pos : 0 < survivalFun P t :=
            lt_of_le_of_ne (survivalFun_nonneg P t) (Ne.symm htP)
          by_cases hSQ_pos : 0 < survivalFun Q t
          · have ht_mem : t ∈ posObsSet P Q := mem_posObsSet_iff.mpr ⟨hSP_pos, hSQ_pos⟩
            rw [Set.indicator_of_mem ht_mem]
            refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
            have hle := mul_survivalFun_integral_inv_card_le_one Q m t
            change ((m + 1 : ℕ) : ℝ) * survivalFun Q t * gQ t ≤ 1 at hle
            rw [mul_assoc] at hle
            exact (le_div_iff₀' (by positivity)).mpr hle
          · have hSQ_zero : survivalFun Q t = 0 :=
              le_antisymm (not_lt.mp hSQ_pos) (survivalFun_nonneg Q t)
            rw [hSQ_zero, zero_mul, ENNReal.ofReal_zero, zero_mul]
            exact bot_le
        refine (lintegral_mono_ae hae_P).trans_eq ?_
        rw [lintegral_const_mul _ (hφ.indicator (measurableSet_posObsSet P Q)),
          lintegral_indicator (measurableSet_posObsSet P Q), ← censoredLimitMeasure_def]
    calc (∑ i : Fin (m + 1), ∫⁻ z, G i z ∂ν)
        ≤ ∑ _i : Fin (m + 1),
            ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ)) * ∫⁻ x, φ x ∂(censoredLimitMeasure P Q) :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = (((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ))) *
            ∫⁻ x, φ x ∂(censoredLimitMeasure P Q) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      _ = ∫⁻ x, φ x ∂(censoredLimitMeasure P Q) := by
          have h1 : (((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ))) = 1 := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
              mul_one_div_cancel (by positivity), ENNReal.ofReal_one]
          rw [h1, one_mul]

/-- Finite-sample integrability of Kaplan–Meier weighted sums under mutually independent
identically distributed right-censored observations with atomless failure and censoring laws. -/
theorem integrable_sum_kmWeight_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {T C : Fin n → Ω → ℝ} {P Q : Measure ℝ}
    [NullSingletonClass P] [NullSingletonClass Q]
    (hIndep : iIndepFun (fun i ω ↦ (T i ω, C i ω)) μ)
    (hTC : ∀ i, IndepFun (T i) (C i) μ) (hT : ∀ i, HasLaw (T i) P μ)
    (hC : ∀ i, HasLaw (C i) Q μ) {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_int : Integrable φ (censoredLimitMeasure P Q)) :
    Integrable
      (fun ω ↦ ∑ i : Fin n,
        kmWeight (fun j ↦ censoredTime (T j) (C j) ω)
          (fun j ↦ eventIndicator (T j) (C j) ω) i * φ (censoredTime (T i) (C i) ω)) μ := by
  let T' : Fin n → Ω → ℝ := fun i ↦ (hT i).aemeasurable.mk
  let C' : Fin n → Ω → ℝ := fun i ↦ (hC i).aemeasurable.mk
  have hT_ae : ∀ i, T' i =ᵐ[μ] T i := fun i ↦ (hT i).aemeasurable.ae_eq_mk.symm
  have hC_ae : ∀ i, C' i =ᵐ[μ] C i := fun i ↦ (hC i).aemeasurable.ae_eq_mk.symm
  have hXm : ∀ i, Measurable (censoredTime (T' i) (C' i)) := fun i ↦
    measurable_censoredTime (hT i).aemeasurable.measurable_mk (hC i).aemeasurable.measurable_mk
  have hδm : ∀ i, Measurable (eventIndicator (T' i) (C' i)) := fun i ↦
    measurable_eventIndicator (hT i).aemeasurable.measurable_mk (hC i).aemeasurable.measurable_mk
  let S' : Ω → ℝ := fun ω ↦ ∑ i : Fin n,
    kmWeight (fun j ↦ censoredTime (T' j) (C' j) ω)
      (fun j ↦ eventIndicator (T' j) (C' j) ω) i * φ (censoredTime (T' i) (C' i) ω)
  have hS'_meas : Measurable S' := Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_kmWeight_sample hXm hδm i).mul (hφ_meas.comp (hXm i))
  have hae_eq : S' =ᵐ[μ] fun ω ↦ ∑ i : Fin n,
      kmWeight (fun j ↦ censoredTime (T j) (C j) ω)
        (fun j ↦ eventIndicator (T j) (C j) ω) i * φ (censoredTime (T i) (C i) ω) := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hT_ae i).and (hC_ae i)] with ω hω
    dsimp [S']
    simp_rw [censoredTime_def, eventIndicator_def, (hω _).1, (hω _).2]
  refine (Integrable.congr ⟨hS'_meas.aestronglyMeasurable, ?_⟩ hae_eq)
  have henorm : ∀ ω, ‖S' ω‖ₑ = ∑ i : Fin n,
      ENNReal.ofReal (kmWeight (fun j ↦ censoredTime (T' j) (C' j) ω)
        (fun j ↦ eventIndicator (T' j) (C' j) ω) i) *
        ENNReal.ofReal (φ (censoredTime (T' i) (C' i) ω)) := fun ω ↦ by
    have hnn : 0 ≤ S' ω := Finset.sum_nonneg fun i _ ↦
      mul_nonneg (kmWeight_nonneg _ _ _) (hφ_nn _)
    rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_sum_of_nonneg
      (fun i _ ↦ mul_nonneg (kmWeight_nonneg _ _ _) (hφ_nn _))]
    exact Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_mul (kmWeight_nonneg _ _ _)
  rw [HasFiniteIntegral]
  simp_rw [henorm]
  have hIndep' : iIndepFun (fun i ω ↦ (T' i ω, C' i ω)) μ :=
    hIndep.congr fun i ↦ (hT_ae i).symm.prodMk (hC_ae i).symm
  have hTC' : ∀ i, IndepFun (T' i) (C' i) μ := fun i ↦ (hTC i).congr (hT_ae i).symm (hC_ae i).symm
  have hT' : ∀ i, HasLaw (T' i) P μ := fun i ↦ (hT i).congr (hT_ae i)
  have hC' : ∀ i, HasLaw (C' i) Q μ := fun i ↦ (hC i).congr (hC_ae i)
  refine (lintegral_sum_kmWeight_mul_le hIndep' hTC' hT' hC' hφ_meas.ennreal_ofReal).trans_lt ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hφ_int (ae_of_all _ hφ_nn)]
  exact ENNReal.ofReal_lt_top

/-- **Stute's Finite-Sample Kaplan–Meier Expectation Bound**: for mutually independent identically
distributed right-censored observations $(T_i, C_i)$ ($i \in \mathrm{Fin}\,n$) under independent
atomless failure law $P$ and censoring law $Q$, and any Borel measurable $\varphi : \mathbb{R} \to
\mathbb{R}$ with $\varphi \ge 0$ and `Integrable φ (censoredLimitMeasure P Q)`,
$$\mathbb{E}\!\left[\sum_{i=1}^n W_{i:n}\,\varphi(X_i)\right]
  \le \int \varphi(x)\,\mathrm{d}P'(x).$$ -/
theorem integral_sum_kmWeight_mul_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {T C : Fin n → Ω → ℝ} {P Q : Measure ℝ}
    [NullSingletonClass P] [NullSingletonClass Q]
    (hIndep : iIndepFun (fun i ω ↦ (T i ω, C i ω)) μ)
    (hTC : ∀ i, IndepFun (T i) (C i) μ) (hT : ∀ i, HasLaw (T i) P μ)
    (hC : ∀ i, HasLaw (C i) Q μ) {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_int : Integrable φ (censoredLimitMeasure P Q)) :
    ∫ ω, (∑ i : Fin n,
        kmWeight (fun j ↦ censoredTime (T j) (C j) ω)
          (fun j ↦ eventIndicator (T j) (C j) ω) i * φ (censoredTime (T i) (C i) ω)) ∂μ ≤
      ∫ x, φ x ∂(censoredLimitMeasure P Q) := by
  have hint := integrable_sum_kmWeight_mul hIndep hTC hT hC hφ_meas hφ_nn hφ_int
  have hnn : ∀ ω, 0 ≤ ∑ i : Fin n,
      kmWeight (fun j ↦ censoredTime (T j) (C j) ω)
        (fun j ↦ eventIndicator (T j) (C j) ω) i * φ (censoredTime (T i) (C i) ω) := fun ω ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (kmWeight_nonneg _ _ _) (hφ_nn _)
  have hle_ofReal :
      ENNReal.ofReal (∫ ω, (∑ i : Fin n,
        kmWeight (fun j ↦ censoredTime (T j) (C j) ω)
          (fun j ↦ eventIndicator (T j) (C j) ω) i * φ (censoredTime (T i) (C i) ω)) ∂μ) ≤
        ENNReal.ofReal (∫ x, φ x ∂(censoredLimitMeasure P Q)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
      ofReal_integral_eq_lintegral_ofReal hφ_int (ae_of_all _ hφ_nn)]
    have heq : ∀ ω,
        ENNReal.ofReal (∑ i : Fin n,
          kmWeight (fun j ↦ censoredTime (T j) (C j) ω)
            (fun j ↦ eventIndicator (T j) (C j) ω) i * φ (censoredTime (T i) (C i) ω)) =
          ∑ i : Fin n,
            ENNReal.ofReal (kmWeight (fun j ↦ censoredTime (T j) (C j) ω)
              (fun j ↦ eventIndicator (T j) (C j) ω) i) *
              ENNReal.ofReal (φ (censoredTime (T i) (C i) ω)) := fun ω ↦ by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (kmWeight_nonneg _ _ _) (hφ_nn _))]
      exact Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_mul (kmWeight_nonneg _ _ _)
    simp_rw [heq]
    exact lintegral_sum_kmWeight_mul_le hIndep hTC hT hC hφ_meas.ennreal_ofReal
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hφ_nn)).mp hle_ofReal

end StuteExpectationBound

end Papers.arxiv_1901_00833

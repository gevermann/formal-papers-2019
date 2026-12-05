module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashantkumar Patel, "Some Approximation
   Properties of New Families of Positive Linear Operators", arXiv:1904.08635v1,
   https://arxiv.org/abs/1904.08635v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.Korovkin
public import PaperLib.Analysis.Approximation.WeightedKorovkin
public import Papers.arxiv_1904_08635.OperatorAndMoments

import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Positive Linear Operator Maps on Weighted and Compact Function Spaces

Establishes continuity and quadratic growth preservation of `patelOpIci β n` on `[0, ∞)` and
packages the operators `P_n^{[β]}` as positive linear maps (`→ₚ[ℝ]`) on
`ContinuousMap.QuadWeightedSpace` (`C_{x^2}[0, ∞)`) and on `C(Set.Icc a b, ℝ)` for `0 ≤ a ≤ b`,
providing the bridge to Korovkin and Gadzhiev-type convergence theorems in Prashantkumar Patel,
*Some Approximation Properties of New Families of Positive Linear Operators* (`arXiv:1904.08635v1`,
*FILOMAT*).

## Main declarations
- `Papers.arxiv_1904_08635.continuous_patelOpIci_of_quadBounded`
- `Papers.arxiv_1904_08635.isQuadBounded_patelOpIci`
- `Papers.arxiv_1904_08635.patelPosLinearMap`, `Papers.arxiv_1904_08635.patelPosLinearMap_apply`
- `Papers.arxiv_1904_08635.extendIccToQuadWeighted`,
  `Papers.arxiv_1904_08635.extendIccToQuadWeighted_apply`
- `Papers.arxiv_1904_08635.patelPosLinearMapIcc`,
  `Papers.arxiv_1904_08635.patelPosLinearMapIcc_apply`

## Source correspondence
- `Family_of_New_Positive_Linear_Operators_for_arxis.tex`:
  Section 4 (Theorem 1) and Section 4.3 (Weighted approximation, Theorem 5).

## Formalization notes
None in these operator continuity and positive-linear-map constructions.
-/

@[expose] public section

open Filter Set Topology
open scoped BoundedContinuousFunction

namespace Papers.arxiv_1904_08635

private lemma patelWeight_le_exp_mul {β R x : ℝ} {n : ℕ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hx0 : 0 ≤ x) (hR0 : 0 ≤ R) (hxR : x ≤ R) (k : ℕ) :
    patelWeight β ((n : ℝ) * x) k ≤
      Real.exp ((n : ℝ) * R) * patelWeight β ((n : ℝ) * R) k := by
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnx0 : 0 ≤ (n : ℝ) * x := mul_nonneg hn hx0
  have hnxR : (n : ℝ) * x ≤ (n : ℝ) * R := mul_le_mul_of_nonneg_left hxR hn
  have harg0 : 0 ≤ (n : ℝ) * x + β * (k : ℝ) := by positivity
  have hargR0 : 0 ≤ (n : ℝ) * R + β * (k : ℝ) := by positivity
  have harg_le : (n : ℝ) * x + β * (k : ℝ) ≤ (n : ℝ) * R + β * (k : ℝ) := by linarith
  have hpow : ((n : ℝ) * x + β * (k : ℝ)) ^ k ≤ ((n : ℝ) * R + β * (k : ℝ)) ^ k :=
    pow_le_pow_left₀ harg0 harg_le k
  have hexp : Real.exp (-((n : ℝ) * x + β * (k : ℝ))) ≤
      Real.exp ((n : ℝ) * R) * Real.exp (-((n : ℝ) * R + β * (k : ℝ))) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    linarith
  have hnonnegR :
      0 ≤ (1 - β) * (((n : ℝ) * R + β * (k : ℝ)) ^ k / (k.factorial : ℝ)) :=
    mul_nonneg h1β (div_nonneg (pow_nonneg hargR0 k) (Nat.cast_nonneg _))
  rw [patelWeight_def, patelWeight_def]
  calc
    (1 - β) * (((n : ℝ) * x + β * (k : ℝ)) ^ k / (k.factorial : ℝ)) *
        Real.exp (-((n : ℝ) * x + β * (k : ℝ)))
      ≤ (1 - β) * (((n : ℝ) * R + β * (k : ℝ)) ^ k / (k.factorial : ℝ)) *
          (Real.exp ((n : ℝ) * R) * Real.exp (-((n : ℝ) * R + β * (k : ℝ)))) := by
        refine mul_le_mul ?_ hexp (Real.exp_pos _).le hnonnegR
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)) h1β
    _ = Real.exp ((n : ℝ) * R) * ((1 - β) *
          (((n : ℝ) * R + β * (k : ℝ)) ^ k / (k.factorial : ℝ)) *
          Real.exp (-((n : ℝ) * R + β * (k : ℝ)))) := by ring

/-- Continuity of `patelOpIci β n f` on `[0, ∞)` whenever `f` is quadratically bounded. -/
theorem continuous_patelOpIci_of_quadBounded {β M : ℝ} (n : ℕ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {f : Set.Ici (0 : ℝ) → ℝ} (hf : ∀ t : Set.Ici (0 : ℝ), |f t| ≤ M * (1 + (t : ℝ) ^ 2)) :
    Continuous (patelOpIci β n f) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hx₀0 : (0 : ℝ) ≤ (x₀ : ℝ) := x₀.2
  let R : ℝ := (x₀ : ℝ) + 1
  have hR0 : 0 ≤ R := by dsimp [R]; linarith
  let S : Set (Set.Ici (0 : ℝ)) := {x : Set.Ici (0 : ℝ) | (x : ℝ) ≤ R}
  have hS_nhds : S ∈ 𝓝 x₀ := by
    have hlt : x₀ < ⟨R, hR0⟩ := Subtype.mk_lt_mk.mpr (by dsimp [R]; linarith)
    exact Filter.mem_of_superset (Iic_mem_nhds hlt) fun x hx ↦ hx
  let u : ℕ → ℝ := fun k ↦
    Real.exp ((n : ℝ) * R) * M *
      (patelWeight β ((n : ℝ) * R) k * (k : ℝ) ^ 0 +
        ((n : ℝ) ^ 2)⁻¹ * (patelWeight β ((n : ℝ) * R) k * (k : ℝ) ^ 2))
  have hαR : 0 ≤ (n : ℝ) * R := mul_nonneg (Nat.cast_nonneg n) hR0
  have hu : Summable u := by
    have hs0 := summable_patelWeight_mul_nat_pow 0 ((n : ℝ) * R) hαR hβ0 hβ1
    have hs2 := summable_patelWeight_mul_nat_pow 2 ((n : ℝ) * R) hαR hβ0 hβ1
    exact (hs0.add (hs2.mul_left (((n : ℝ) ^ 2)⁻¹))).mul_left (Real.exp ((n : ℝ) * R) * M)
  have hbound : ∀ (k : ℕ) (x : Set.Ici (0 : ℝ)), x ∈ S →
      ‖patelWeight β ((n : ℝ) * (x : ℝ)) k *
        f ⟨(k : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)⟩‖ ≤ u k := by
    intro k x hxS
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (patelWeight_nonneg hβ0 hβ1.le
        (mul_nonneg (Nat.cast_nonneg n) x.2) k)]
    have hw := patelWeight_le_exp_mul (n := n) hβ0 hβ1.le x.2 hR0 hxS k
    have hfk := hf ⟨(k : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)⟩
    calc
      patelWeight β ((n : ℝ) * (x : ℝ)) k *
          |f ⟨(k : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)⟩|
        ≤ (Real.exp ((n : ℝ) * R) * patelWeight β ((n : ℝ) * R) k) *
            (M * (1 + ((k : ℝ) / (n : ℝ)) ^ 2)) :=
          mul_le_mul hw hfk (abs_nonneg _)
            (mul_nonneg (Real.exp_pos _).le (patelWeight_nonneg hβ0 hβ1.le hαR k))
      _ = u k := by
          dsimp [u]
          rw [div_pow, pow_zero]
          ring
  have hunif : TendstoUniformlyOn
      (fun t : Finset ℕ ↦ fun x : Set.Ici (0 : ℝ) ↦
        ∑ k ∈ t, patelWeight β ((n : ℝ) * (x : ℝ)) k *
          f ⟨(k : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)⟩)
      (patelOpIci β n f) atTop S :=
    tendstoUniformlyOn_tsum hu hbound
  have hcont_on : ContinuousOn (patelOpIci β n f) S := by
    refine hunif.continuousOn (Frequently.of_forall fun (t : Finset ℕ) ↦ Continuous.continuousOn ?_)
    have hterm : ∀ k ∈ t, Continuous fun x : Set.Ici (0 : ℝ) ↦
        patelWeight β ((n : ℝ) * (x : ℝ)) k *
          f ⟨(k : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)⟩ := by
      intro k _
      simp only [patelWeight_def]
      fun_prop
    fun_prop
  exact hcont_on.continuousAt hS_nhds

/-- `patelOpIci β n` preserves quadratic growth bounds on `[0, ∞)` for `n ≥ 1` and `0 ≤ β < 1`. -/
theorem isQuadBounded_patelOpIci {β : ℝ} {n : ℕ} (hn : 1 ≤ n) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (f : ContinuousMap.QuadWeightedSpace) :
    ContinuousMap.IsQuadBounded (patelOpIci β n f) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  let C : ℝ := ‖f‖ * (1 + 1 / (1 - β) ^ 2 + (1 + 2 * β) / ((n : ℝ) * (1 - β) ^ 3) +
    β * (1 + 2 * β) / ((n : ℝ) ^ 2 * (1 - β) ^ 4))
  refine (ContinuousMap.isQuadBounded_iff (patelOpIci β n f)).mpr ⟨C, fun x ↦ ?_⟩
  rw [patelOpIci_eq_patelOpEval]
  have hs_abs : Summable fun k : ℕ ↦
      patelWeight β ((n : ℝ) * (x : ℝ)) k * |f ⟨max ((k : ℝ) / (n : ℝ)) 0, le_max_right _ 0⟩| :=
    summable_patelOpEval_of_quadBounded x.2 hβ0 hβ1
      (f := fun t ↦ |f ⟨max t 0, le_max_right t 0⟩|) (M := ‖f‖) fun t ht ↦ by
        have hmax : max t 0 = t := max_eq_left ht
        simpa [abs_abs, hmax] using f.abs_apply_le_norm_mul ⟨t, ht⟩
  have hs_rhs : Summable fun k : ℕ ↦
      patelWeight β ((n : ℝ) * (x : ℝ)) k * (‖f‖ * (1 + ((k : ℝ) / (n : ℝ)) ^ 2)) :=
    summable_patelOpEval_of_quadBounded x.2 hβ0 hβ1
      (f := fun t ↦ ‖f‖ * (1 + t ^ 2)) (M := ‖f‖) fun t _ ↦ by
        rw [abs_of_nonneg (by positivity)]
  have hs0 : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * (x : ℝ)) k * (1 : ℝ) := by
    simpa using summable_patelWeight ((n : ℝ) * (x : ℝ)) hβ0 hβ1
  have hs2 : Summable fun k : ℕ ↦
      patelWeight β ((n : ℝ) * (x : ℝ)) k * ((k : ℝ) / (n : ℝ)) ^ 2 := by
    have h2 := Summable.mul_left (((n : ℝ) ^ 2)⁻¹)
      (summable_patelWeight_mul_nat_pow 2 ((n : ℝ) * (x : ℝ))
        (mul_nonneg (Nat.cast_nonneg n) x.2) hβ0 hβ1)
    refine h2.congr fun k ↦ ?_
    rw [div_pow]; ring
  have h1 := patelOpEval_one n x.2 hβ0 hβ1
  have h2 := patelOpEval_sq hn x.2 hβ0 hβ1
  have hstep1 : |patelOpEval β n (fun t ↦ f ⟨max t 0, le_max_right t 0⟩) (x : ℝ)| ≤
      ‖f‖ * (1 + ((x : ℝ) ^ 2 / (1 - β) ^ 2 +
        (x : ℝ) * (1 + 2 * β) / ((n : ℝ) * (1 - β) ^ 3) +
        β * (1 + 2 * β) / ((n : ℝ) ^ 2 * (1 - β) ^ 4))) := by
    calc
      |patelOpEval β n (fun t ↦ f ⟨max t 0, le_max_right t 0⟩) (x : ℝ)|
        ≤ patelOpEval β n (fun t ↦ |f ⟨max t 0, le_max_right t 0⟩|) (x : ℝ) :=
          abs_patelOpEval_le x.2 hβ0 hβ1.le hs_abs
      _ ≤ patelOpEval β n (fun t ↦ ‖f‖ * (1 + t ^ 2)) (x : ℝ) :=
          patelOpEval_mono x.2 hβ0 hβ1.le hs_abs hs_rhs fun t ht ↦ by
            have hmax : max t 0 = t := max_eq_left ht
            simpa [hmax] using f.abs_apply_le_norm_mul ⟨t, ht⟩
      _ = ‖f‖ * patelOpEval β n (fun t ↦ 1 + t ^ 2) (x : ℝ) :=
          patelOpEval_smul β n ‖f‖ (fun t ↦ 1 + t ^ 2) (x : ℝ)
      _ = ‖f‖ * (patelOpEval β n (fun _ ↦ 1) (x : ℝ) +
            patelOpEval β n (fun t ↦ t ^ 2) (x : ℝ)) :=
          congrArg (fun z ↦ ‖f‖ * z) (patelOpEval_add hs0 hs2)
      _ = ‖f‖ * (1 + ((x : ℝ) ^ 2 / (1 - β) ^ 2 +
            (x : ℝ) * (1 + 2 * β) / ((n : ℝ) * (1 - β) ^ 3) +
            β * (1 + 2 * β) / ((n : ℝ) ^ 2 * (1 - β) ^ 4))) :=
          congrArg (fun z ↦ ‖f‖ * z) (congrArg₂ (· + ·) h1 h2)
  have hx0 : (1 : ℝ) ≤ 1 + (x : ℝ) ^ 2 := by nlinarith [sq_nonneg (x : ℝ)]
  have hx1 : (x : ℝ) ≤ 1 + (x : ℝ) ^ 2 := by nlinarith [x.2]
  have hx2 : (x : ℝ) ^ 2 ≤ 1 + (x : ℝ) ^ 2 := by linarith
  have hc1 : (x : ℝ) ^ 2 / (1 - β) ^ 2 ≤ (1 + (x : ℝ) ^ 2) * (1 / (1 - β) ^ 2) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, one_mul]
    exact mul_le_mul_of_nonneg_right hx2 (by positivity)
  have hc2 : (x : ℝ) * (1 + 2 * β) / ((n : ℝ) * (1 - β) ^ 3) ≤
      (1 + (x : ℝ) ^ 2) * ((1 + 2 * β) / ((n : ℝ) * (1 - β) ^ 3)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_right hx1 (by positivity)
  have hc3 : β * (1 + 2 * β) / ((n : ℝ) ^ 2 * (1 - β) ^ 4) ≤
      (1 + (x : ℝ) ^ 2) * (β * (1 + 2 * β) / ((n : ℝ) ^ 2 * (1 - β) ^ 4)) := by
    have hpos : 0 ≤ β * (1 + 2 * β) / ((n : ℝ) ^ 2 * (1 - β) ^ 4) := by positivity
    nlinarith [sq_nonneg (x : ℝ)]
  have hsum : 1 + ((x : ℝ) ^ 2 / (1 - β) ^ 2 +
      (x : ℝ) * (1 + 2 * β) / ((n : ℝ) * (1 - β) ^ 3) +
      β * (1 + 2 * β) / ((n : ℝ) ^ 2 * (1 - β) ^ 4)) ≤
      (1 + (x : ℝ) ^ 2) * (1 + 1 / (1 - β) ^ 2 +
        (1 + 2 * β) / ((n : ℝ) * (1 - β) ^ 3) +
        β * (1 + 2 * β) / ((n : ℝ) ^ 2 * (1 - β) ^ 4)) := by
    linarith
  have hstep2 :
      ‖f‖ * (1 + ((x : ℝ) ^ 2 / (1 - β) ^ 2 +
        (x : ℝ) * (1 + 2 * β) / ((n : ℝ) * (1 - β) ^ 3) +
        β * (1 + 2 * β) / ((n : ℝ) ^ 2 * (1 - β) ^ 4))) ≤ C * (1 + (x : ℝ) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hsum (norm_nonneg f)
    have heq : ‖f‖ * ((1 + (x : ℝ) ^ 2) * (1 + 1 / (1 - β) ^ 2 +
        (1 + 2 * β) / ((n : ℝ) * (1 - β) ^ 3) +
        β * (1 + 2 * β) / ((n : ℝ) ^ 2 * (1 - β) ^ 4))) = C * (1 + (x : ℝ) ^ 2) := by
      dsimp [C]; ring
    linarith
  exact hstep1.trans hstep2

private lemma summable_patelOpEval_quadSpace {β : ℝ} (n : ℕ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (f : ContinuousMap.QuadWeightedSpace) (x : Set.Ici (0 : ℝ)) :
    Summable fun k : ℕ ↦
      patelWeight β ((n : ℝ) * (x : ℝ)) k *
        f ⟨max ((k : ℝ) / (n : ℝ)) 0, le_max_right _ 0⟩ :=
  summable_patelOpEval_of_quadBounded x.2 hβ0 hβ1
    (f := fun t ↦ f ⟨max t 0, le_max_right t 0⟩) (M := ‖f‖) fun t ht ↦ by
      have hmax : max t 0 = t := max_eq_left ht
      simpa [hmax] using f.abs_apply_le_norm_mul ⟨t, ht⟩

/-- The positive linear operator `P_n^{[β]} : C_{x^2}[0, ∞) →ₚ[ℝ] C_{x^2}[0, ∞)`. -/
noncomputable def patelPosLinearMap {β : ℝ} {n : ℕ} (hn : 1 ≤ n) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ContinuousMap.QuadWeightedSpace →ₚ[ℝ] ContinuousMap.QuadWeightedSpace where
  toFun f :=
    ⟨⟨patelOpIci β n f, continuous_patelOpIci_of_quadBounded n hβ0 hβ1 f.abs_apply_le_norm_mul⟩,
      isQuadBounded_patelOpIci hn hβ0 hβ1 f⟩
  map_add' f g := ContinuousMap.QuadWeightedSpace.ext_apply fun x ↦ by
    change patelOpIci β n (f + g) x = patelOpIci β n f x + patelOpIci β n g x
    rw [patelOpIci_eq_patelOpEval, patelOpIci_eq_patelOpEval, patelOpIci_eq_patelOpEval]
    exact patelOpEval_add
      (summable_patelOpEval_quadSpace n hβ0 hβ1 f x)
      (summable_patelOpEval_quadSpace n hβ0 hβ1 g x)
  map_smul' c f := ContinuousMap.QuadWeightedSpace.ext_apply fun x ↦ by
    rw [RingHom.id_apply, ContinuousMap.QuadWeightedSpace.smul_apply]
    change patelOpIci β n (c • f) x = c * patelOpIci β n f x
    rw [patelOpIci_eq_patelOpEval, patelOpIci_eq_patelOpEval]
    exact patelOpEval_smul β n c (fun t ↦ f ⟨max t 0, le_max_right t 0⟩) (x : ℝ)
  monotone' f g hfg x := by
    change patelOpIci β n f x ≤ patelOpIci β n g x
    rw [patelOpIci_eq_patelOpEval, patelOpIci_eq_patelOpEval]
    exact patelOpEval_mono x.2 hβ0 hβ1.le
      (summable_patelOpEval_quadSpace n hβ0 hβ1 f x)
      (summable_patelOpEval_quadSpace n hβ0 hβ1 g x)
      fun t _ ↦ hfg ⟨max t 0, le_max_right t 0⟩

/-- Pointwise evaluation of `patelPosLinearMap`. -/
@[simp]
theorem patelPosLinearMap_apply {β : ℝ} {n : ℕ} (hn : 1 ≤ n) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (f : ContinuousMap.QuadWeightedSpace) (x : Set.Ici (0 : ℝ)) :
    patelPosLinearMap hn hβ0 hβ1 f x = patelOpIci β n f x :=
  rfl

/-- Clamping `t ∈ [0, ∞)` into `[a, b]` for `a ≤ b`. -/
def clampToIcc {a b : ℝ} (hab : a ≤ b) (t : Set.Ici (0 : ℝ)) : Set.Icc a b :=
  ⟨max a (min b (t : ℝ)), ⟨le_max_left a _, max_le hab (min_le_left b _)⟩⟩

/-- Clamping an element of `[a, b]` leaves it unchanged. -/
@[simp]
theorem clampToIcc_of_mem {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (x : Set.Icc a b) :
    clampToIcc hab ⟨(x : ℝ), le_trans ha x.2.1⟩ = x := by
  ext
  simp only [clampToIcc, min_eq_right x.2.2, max_eq_right x.2.1]

/-- Positive linear extension of `C(Set.Icc a b, ℝ)` to `QuadWeightedSpace` via clamping. -/
noncomputable def extendIccToQuadWeighted {a b : ℝ} (hab : a ≤ b) :
    C(Set.Icc a b, ℝ) →ₚ[ℝ] ContinuousMap.QuadWeightedSpace where
  toFun g :=
    let gcont : C(Set.Ici (0 : ℝ), ℝ) :=
      g.comp ⟨clampToIcc hab, Continuous.subtype_mk
        (continuous_const.max (continuous_const.min continuous_subtype_val)) _⟩
    let gbddIcc : Set.Icc a b →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact g
    let gbdd : Set.Ici (0 : ℝ) →ᵇ ℝ :=
      { toContinuousMap := gcont
        map_bounded' := by
          refine ⟨2 * ‖gbddIcc‖, fun x y ↦ ?_⟩
          have hx : ‖g (clampToIcc hab x)‖ ≤ ‖gbddIcc‖ :=
            gbddIcc.norm_coe_le_norm (clampToIcc hab x)
          have hy : ‖g (clampToIcc hab y)‖ ≤ ‖gbddIcc‖ :=
            gbddIcc.norm_coe_le_norm (clampToIcc hab y)
          calc
            dist (gcont x) (gcont y) ≤ ‖gcont x‖ + ‖gcont y‖ := dist_le_norm_add_norm _ _
            _ ≤ ‖gbddIcc‖ + ‖gbddIcc‖ := add_le_add hx hy
            _ = 2 * ‖gbddIcc‖ := by ring }
    ContinuousMap.QuadWeightedSpace.ofBounded gbdd
  map_add' _ _ := ContinuousMap.QuadWeightedSpace.ext_apply fun _ ↦ rfl
  map_smul' _ _ := ContinuousMap.QuadWeightedSpace.ext_apply fun _ ↦ rfl
  monotone' _ _ hfg x := hfg (clampToIcc hab x)

/-- Pointwise evaluation of `extendIccToQuadWeighted`. -/
@[simp]
theorem extendIccToQuadWeighted_apply {a b : ℝ} (hab : a ≤ b)
    (g : C(Set.Icc a b, ℝ)) (t : Set.Ici (0 : ℝ)) :
    extendIccToQuadWeighted hab g t = g (clampToIcc hab t) := by
  dsimp only [extendIccToQuadWeighted]
  exact ContinuousMap.QuadWeightedSpace.ofBounded_apply _ t

/-- Positive linear restriction of `QuadWeightedSpace` to `C(Set.Icc a b, ℝ)`. -/
def restrictQuadWeightedToIcc {a b : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b) :
    ContinuousMap.QuadWeightedSpace →ₚ[ℝ] C(Set.Icc a b, ℝ) where
  toFun f :=
    f.toContinuousMap.comp
      ⟨fun x : Set.Icc a b ↦ ⟨(x : ℝ), le_trans ha x.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  monotone' _ _ hfg x := hfg ⟨(x : ℝ), le_trans ha x.2.1⟩

/-- Pointwise evaluation of `restrictQuadWeightedToIcc`. -/
@[simp]
theorem restrictQuadWeightedToIcc_apply {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (f : ContinuousMap.QuadWeightedSpace) (x : Set.Icc a b) :
    restrictQuadWeightedToIcc ha hab f x = f ⟨(x : ℝ), le_trans ha x.2.1⟩ :=
  rfl

/-- The positive linear operator `P_n^{[β]}` acting on `C(Set.Icc a b, ℝ)` for `0 ≤ a ≤ b`
by extending `g` constantly outside `[a, b]`. -/
noncomputable def patelPosLinearMapIcc {a b β : ℝ} {n : ℕ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hn : 1 ≤ n) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    C(Set.Icc a b, ℝ) →ₚ[ℝ] C(Set.Icc a b, ℝ) :=
  (restrictQuadWeightedToIcc ha hab).comp
    ((patelPosLinearMap hn hβ0 hβ1).comp (extendIccToQuadWeighted hab))

/-- Pointwise evaluation of `patelPosLinearMapIcc`. -/
@[simp]
theorem patelPosLinearMapIcc_apply {a b β : ℝ} {n : ℕ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hn : 1 ≤ n) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (g : C(Set.Icc a b, ℝ)) (x : Set.Icc a b) :
    patelPosLinearMapIcc ha hab hn hβ0 hβ1 g x =
      patelOpIci β n (fun t ↦ g (clampToIcc hab t)) ⟨(x : ℝ), le_trans ha x.2.1⟩ := by
  simp only [patelPosLinearMapIcc, PositiveLinearMap.comp_apply, PositiveLinearMap.coe_toLinearMap,
    restrictQuadWeightedToIcc_apply, patelPosLinearMap_apply]
  congr 1

end Papers.arxiv_1904_08635

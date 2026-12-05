module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashantkumar Patel, "Some Approximation
   Properties of New Families of Positive Linear Operators", arXiv:1904.08635v1,
   https://arxiv.org/abs/1904.08635v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.SteklovModulus
public import Papers.arxiv_1904_08635.MomentBounds

import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Local Approximation Estimates via Moduli of Smoothness and Local Lipschitz Spaces

Formalizes Section 4.1 of Prashantkumar Patel, *Some Approximation Properties of New Families of
Positive Linear Operators* (`arXiv:1904.08635v1`, *FILOMAT*):

- **Theorem 2**: local approximation estimate for bounded continuous functions
  `f : Set.Ici (0 : ℝ) →ᵇ ℝ` in terms of the second-order modulus of smoothness
  `Metric.secondModulusIci` (with explicit DeVore–Lorentz constant `C = 40` via Peetre's
  `K₂`-functional) and the first-order modulus of continuity `Metric.modulusOfContinuity`, proved
  via the auxiliary moment-preserving operator `\widetilde{P}_n^{[β]}` (Eq. `(4.3)`).
- **Theorem 3**: quantitative error bound for continuous functions that are locally `Lip α`
  (`0 < α ≤ 1`) on a nonempty subset `E ⊆ [0, ∞)` in terms of `Metric.infDist x E`.

## Main declarations
- `Papers.arxiv_1904_08635.patelShiftPt`, `Papers.arxiv_1904_08635.auxPatelOpIci`,
  `Papers.arxiv_1904_08635.auxPatelOpIci_sub_id_eq_zero`,
  `Papers.arxiv_1904_08635.abs_auxPatelOpIci_le`,
  `Papers.arxiv_1904_08635.abs_auxPatelOpIci_sub_le_of_isTwiceBoundedDiffIci`,
  `Papers.arxiv_1904_08635.abs_patelOpIci_sub_le_local_modulus` (Theorem 2).
- `Papers.arxiv_1904_08635.IsLocallyLipOnIci`,
  `Papers.arxiv_1904_08635.IsLocallyLipOnIci.closure`,
  `Papers.arxiv_1904_08635.patelOpEval_abs_sub_rpow_le`,
  `Papers.arxiv_1904_08635.abs_patelOpIci_sub_le_locallyLip` (Theorem 3).

## Source correspondence
- `Family_of_New_Positive_Linear_Operators_for_arxis.tex`:
  Section 4.1, Theorem 2 (Eqs. `(4.2)`–`(4.8)`) and Theorem 3 (Eq. `(4.9)`).

## Formalization notes
- Theorem 3 omits `E ≠ ∅` (`E.Nonempty`), whereas for `E = ∅` the local Lipschitz hypothesis
  holds vacuously for `M_f = 0` or `M_f = 1` and no closest point in `closure E` exists; see
  `theorem3_empty_set_counterexample` in `SubexponentialConvergence.lean` and `README.md`
  (`## Formalization Notes`, Note 7). (Theorem 3 also uses the corrected `δ²(x) = x(1 + x) + 1/n`
  from Lemma 4.)
-/

@[expose] public section

open Filter Set Topology
open scoped BoundedContinuousFunction

namespace Papers.arxiv_1904_08635

/-! ### Auxiliary shifted operator `\widetilde{P}_n^{[β]}` and Theorem 2 -/

/-- Shift point `(β + n x (1 - β)) / (n (1 - β)²)` used to define the auxiliary operator
`\widetilde{P}_n^{[β]}` in Eq. `(4.3)`. -/
noncomputable def patelShiftPt (β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (β + (n : ℝ) * x * (1 - β)) / ((n : ℝ) * (1 - β) ^ 2)

/-- Definitional equation for `patelShiftPt`. -/
lemma patelShiftPt_def (β : ℝ) (n : ℕ) (x : ℝ) :
    patelShiftPt β n x = (β + (n : ℝ) * x * (1 - β)) / ((n : ℝ) * (1 - β) ^ 2) := rfl

/-- Nonnegativity of `patelShiftPt β n x` for `1 ≤ n`, `0 ≤ x`, and `0 ≤ β < 1`. -/
lemma patelShiftPt_nonneg {β x : ℝ} {n : ℕ} (hn : 1 ≤ n) (hx : 0 ≤ x) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) : 0 ≤ patelShiftPt β n x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  rw [patelShiftPt_def]
  positivity

/-- Displacement formula `patelShiftPt β n x - x = β (1 + n x (1 - β)) / (n (1 - β)²)`. -/
lemma patelShiftPt_sub_eq {β x : ℝ} {n : ℕ} (hn : 1 ≤ n) (hβ1 : β < 1) :
    patelShiftPt β n x - x =
      β * (1 + (n : ℝ) * x * (1 - β)) / ((n : ℝ) * (1 - β) ^ 2) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  rw [patelShiftPt_def]
  field_simp [hn_ne, h1β]
  ring

/-- Auxiliary linear operator `\widetilde{P}_n^{[β]}(f, x)` from Eq. `(4.3)`. -/
noncomputable def auxPatelOpIci (β : ℝ) (n : ℕ) (f : Set.Ici (0 : ℝ) → ℝ)
    (x : Set.Ici (0 : ℝ)) : ℝ :=
  patelOpIci β n f x - f ⟨max (patelShiftPt β n (x : ℝ)) 0, le_max_right _ 0⟩ + f x

/-- Definitional equation for `auxPatelOpIci`. -/
lemma auxPatelOpIci_def (β : ℝ) (n : ℕ) (f : Set.Ici (0 : ℝ) → ℝ) (x : Set.Ici (0 : ℝ)) :
    auxPatelOpIci β n f x =
      patelOpIci β n f x - f ⟨max (patelShiftPt β n (x : ℝ)) 0, le_max_right _ 0⟩ + f x := rfl

private lemma sub_sq_le_two_mul_one_add_sq (t y : ℝ) :
    (t - y) ^ 2 ≤ 2 * (1 + y ^ 2) * (1 + t ^ 2) := by
  have h1 : (t - y) ^ 2 ≤ 2 * (t ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (t + y)]
  have h2 : t ^ 2 + y ^ 2 ≤ (1 + y ^ 2) * (1 + t ^ 2) := by nlinarith [sq_nonneg (t * y)]
  linarith

private lemma abs_sub_le_one_add_mul_one_add_sq (t y : ℝ) :
    |t - y| ≤ (1 + |y|) * (1 + t ^ 2) := by
  have h1 : |t - y| ≤ |t| + |y| := abs_sub t y
  have h2 : |t| ≤ 1 + t ^ 2 := by
    have : |t| ^ 2 = t ^ 2 := sq_abs t
    nlinarith [abs_nonneg t, sq_nonneg (|t| - 1)]
  nlinarith [abs_nonneg y, sq_nonneg t]

private lemma summable_patelOpIci_of_quadBounded {β M : ℝ} (n : ℕ) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {f : Set.Ici (0 : ℝ) → ℝ}
    (hf : ∀ t : ℝ, ∀ ht : 0 ≤ t, |f ⟨t, ht⟩| ≤ M * (1 + t ^ 2)) (x : Set.Ici (0 : ℝ)) :
    Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * (x : ℝ)) k *
      f ⟨max ((k : ℝ) / (n : ℝ)) 0, le_max_right _ 0⟩ := by
  have hx0 : 0 ≤ (x : ℝ) := x.2
  refine summable_patelOpEval_of_quadBounded (n := n)
    (f := fun t ↦ f ⟨max t 0, le_max_right t 0⟩) hx0 hβ0 hβ1 (M := M) fun t ht ↦ ?_
  have hmax : (⟨max t 0, le_max_right t 0⟩ : Set.Ici (0 : ℝ)) = ⟨t, ht⟩ :=
    Subtype.ext (max_eq_left ht)
  rw [hmax]
  exact hf t ht

private lemma summable_patelOpIci_bcf {β : ℝ} (n : ℕ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (f : Set.Ici (0 : ℝ) →ᵇ ℝ) (x : Set.Ici (0 : ℝ)) :
    Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * (x : ℝ)) k *
      f ⟨max ((k : ℝ) / (n : ℝ)) 0, le_max_right _ 0⟩ := by
  refine summable_patelOpIci_of_quadBounded n hβ0 hβ1 (M := ‖f‖) (fun t ht ↦ ?_) x
  have h1 : |f ⟨t, ht⟩| ≤ ‖f‖ := by
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm ⟨t, ht⟩
  exact h1.trans (le_mul_of_one_le_right (norm_nonneg f) (by linarith [sq_nonneg t]))

/-- Linearity under subtraction for `auxPatelOpIci` on `Set.Ici (0 : ℝ) →ᵇ ℝ`. -/
theorem auxPatelOpIci_sub {β : ℝ} {n : ℕ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (f g : Set.Ici (0 : ℝ) →ᵇ ℝ) (x : Set.Ici (0 : ℝ)) :
    auxPatelOpIci β n (fun t ↦ f t - g t) x =
      auxPatelOpIci β n f x - auxPatelOpIci β n g x := by
  simp only [auxPatelOpIci_def, patelOpIci_eq_patelOpEval]
  rw [patelOpEval_sub
    (f := fun t : ℝ ↦ f ⟨max t 0, le_max_right t 0⟩)
    (g := fun t : ℝ ↦ g ⟨max t 0, le_max_right t 0⟩)
    (summable_patelOpIci_bcf n hβ0 hβ1 f x)
    (summable_patelOpIci_bcf n hβ0 hβ1 g x)]
  ring

/-- **Equation `(4.4)`**: `\widetilde{P}_n^{[β]}(t - x, x) = 0`. -/
theorem auxPatelOpIci_sub_id_eq_zero {β : ℝ} {n : ℕ} (hn : 1 ≤ n) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (x : Set.Ici (0 : ℝ)) :
    auxPatelOpIci β n (fun t : Set.Ici (0 : ℝ) ↦ (t : ℝ) - (x : ℝ)) x = 0 := by
  have hx0 : 0 ≤ (x : ℝ) := x.2
  have hshift_nn := patelShiftPt_nonneg hn hx0 hβ0 hβ1
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let y₀ : Set.Ici (0 : ℝ) := ⟨patelShiftPt β n (x : ℝ), hshift_nn⟩
  have hshift_pt : (⟨max (patelShiftPt β n (x : ℝ)) 0, le_max_right _ 0⟩ : Set.Ici (0 : ℝ)) =
      y₀ := Subtype.ext (max_eq_left hshift_nn)
  have heq : patelOpIci β n (fun t : Set.Ici (0 : ℝ) ↦ (t : ℝ) - (x : ℝ)) x =
      patelOpEval β n (fun t : ℝ ↦ t - (x : ℝ)) (x : ℝ) := by
    rw [patelOpIci_eq_patelOpEval]
    simp only [patelOpEval_def]
    congr 1; ext k
    rw [max_eq_left (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n))]
  have hy₀_val : (y₀ : ℝ) = patelShiftPt β n (x : ℝ) := rfl
  rw [auxPatelOpIci_def, hshift_pt, heq, patelOpEval_central_one hn hx0 hβ0 hβ1]
  simp only [sub_self, add_zero]
  rw [hy₀_val, patelShiftPt_def]
  have hfrac1 : (x : ℝ) * β / (1 - β) =
      (x : ℝ) * β * ((n : ℝ) * (1 - β)) / ((n : ℝ) * (1 - β) ^ 2) := by
    rw [show (n : ℝ) * (1 - β) ^ 2 = (1 - β) * ((n : ℝ) * (1 - β)) by ring,
      mul_div_mul_right _ _ (mul_ne_zero hn_ne h1β)]
  have h1β_sq : (1 - β) ^ 2 ≠ 0 := pow_ne_zero 2 h1β
  have hden : (n : ℝ) * (1 - β) ^ 2 ≠ 0 := mul_ne_zero hn_ne h1β_sq
  have hx_frac : (x : ℝ) =
      (x : ℝ) * ((n : ℝ) * (1 - β) ^ 2) / ((n : ℝ) * (1 - β) ^ 2) :=
    (mul_div_cancel_right₀ (x : ℝ) hden).symm
  rw [hfrac1, ← add_div]
  nth_rw 3 [hx_frac]
  rw [← sub_div, ← sub_div, div_eq_zero_iff]
  left; ring

private lemma abs_patelOpIci_le_norm {β : ℝ} (n : ℕ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (f : Set.Ici (0 : ℝ) →ᵇ ℝ) (x : Set.Ici (0 : ℝ)) :
    |patelOpIci β n f x| ≤ ‖f‖ := by
  have hx0 : 0 ≤ (x : ℝ) := x.2
  rw [patelOpIci_eq_patelOpEval]
  have hs_abs : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * (x : ℝ)) k *
      |f ⟨max ((k : ℝ) / (n : ℝ)) 0, le_max_right _ 0⟩| := by
    refine summable_patelOpEval_of_quadBounded (n := n)
      (f := fun t ↦ |f ⟨max t 0, le_max_right t 0⟩|) hx0 hβ0 hβ1 (M := ‖f‖) fun t _ ↦ ?_
    rw [abs_abs]
    have h1 : |f ⟨max t 0, le_max_right t 0⟩| ≤ ‖f‖ := by
      simpa [Real.norm_eq_abs] using f.norm_coe_le_norm ⟨max t 0, le_max_right t 0⟩
    exact h1.trans (le_mul_of_one_le_right (norm_nonneg f) (by linarith [sq_nonneg t]))
  have hs_const : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * (x : ℝ)) k * ‖f‖ :=
    Summable.mul_right ‖f‖ (summable_patelWeight ((n : ℝ) * (x : ℝ)) hβ0 hβ1)
  have h1 := abs_patelOpEval_le (f := fun t ↦ f ⟨max t 0, le_max_right t 0⟩) hx0 hβ0 hβ1.le hs_abs
  have h2 := patelOpEval_mono (f := fun t ↦ |f ⟨max t 0, le_max_right t 0⟩|)
    (g := fun _ ↦ ‖f‖) hx0 hβ0 hβ1.le hs_abs hs_const fun t _ ↦ by
      simpa [Real.norm_eq_abs] using f.norm_coe_le_norm ⟨max t 0, le_max_right t 0⟩
  have h3 : patelOpEval β n (fun _ ↦ ‖f‖) (x : ℝ) = ‖f‖ := by
    rw [show (fun _ : ℝ ↦ ‖f‖) = (fun _ : ℝ ↦ ‖f‖ * 1) by ext; ring,
      patelOpEval_smul (f := fun _ ↦ (1 : ℝ)), patelOpEval_one n hx0 hβ0 hβ1, mul_one]
  exact h1.trans (h2.trans_eq h3)

/-- **Equation `(4.7)`**: `|\widetilde{P}_n^{[β]}(f, x)| ≤ 3 ‖f‖` for `f ∈ C_B[0, ∞)`. -/
theorem abs_auxPatelOpIci_le {β : ℝ} {n : ℕ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (f : Set.Ici (0 : ℝ) →ᵇ ℝ) (x : Set.Ici (0 : ℝ)) :
    |auxPatelOpIci β n f x| ≤ 3 * ‖f‖ := by
  rw [auxPatelOpIci_def]
  have h1 := abs_patelOpIci_le_norm n hβ0 hβ1 f x
  have h2 : |f ⟨max (patelShiftPt β n (x : ℝ)) 0, le_max_right _ 0⟩| ≤ ‖f‖ := by
    simpa [Real.norm_eq_abs] using
      f.norm_coe_le_norm ⟨max (patelShiftPt β n (x : ℝ)) 0, le_max_right _ 0⟩
  have h3 : |f x| ≤ ‖f‖ := by
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
  calc
    |patelOpIci β n f x - f ⟨max (patelShiftPt β n (x : ℝ)) 0, le_max_right _ 0⟩ + f x|
      ≤ |patelOpIci β n f x - f ⟨max (patelShiftPt β n (x : ℝ)) 0, le_max_right _ 0⟩| + |f x| :=
        abs_add_le _ _
    _ ≤ (|patelOpIci β n f x| + |f ⟨max (patelShiftPt β n (x : ℝ)) 0, le_max_right _ 0⟩|) +
          |f x| := add_le_add (abs_sub _ _) le_rfl
    _ ≤ (‖f‖ + ‖f‖) + ‖f‖ := by linarith
    _ = 3 * ‖f‖ := by ring

/-- **Equation `(4.6)`**: quadratic bound on `|\widetilde{P}_n^{[β]}(g, x) - g(x)|` for
`g ∈ W²[0, ∞)`. -/
theorem abs_auxPatelOpIci_sub_le_of_isTwiceBoundedDiffIci {β : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {g : Set.Ici (0 : ℝ) →ᵇ ℝ}
    (hg : g.IsTwiceBoundedDiffIci) (x : Set.Ici (0 : ℝ)) :
    |auxPatelOpIci β n g x - g x| ≤
      g.secondDerivSupNormIci *
        ((1 + (2 + (n : ℝ)) * β ^ 2) / ((n : ℝ) * (1 - β) ^ 4) *
            ((x : ℝ) * (1 + (x : ℝ)) + 1 / (n : ℝ)) +
          (β * (1 + (n : ℝ) * (x : ℝ) * (1 - β)) / ((n : ℝ) * (1 - β) ^ 2)) ^ 2) := by
  have hx0 : 0 ≤ (x : ℝ) := x.2
  have hshift_nn := patelShiftPt_nonneg hn hx0 hβ0 hβ1
  let y₀ : Set.Ici (0 : ℝ) := ⟨patelShiftPt β n (x : ℝ), hshift_nn⟩
  let R : Set.Ici (0 : ℝ) → ℝ := fun t ↦ g t - g x - g.derivIci x * ((t : ℝ) - (x : ℝ))
  let M : ℝ := g.secondDerivSupNormIci
  have hM : 0 ≤ M := BoundedContinuousFunction.secondDerivSupNormIci_nonneg g
  have hR_bd : ∀ t : Set.Ici (0 : ℝ), |R t| ≤ (M / 2) * ((t : ℝ) - (x : ℝ)) ^ 2 :=
    BoundedContinuousFunction.taylor_sq_bound_of_isTwiceBoundedDiffIci hg x
  have hshift_id : ⟨max (patelShiftPt β n (x : ℝ)) 0, le_max_right _ 0⟩ = y₀ :=
    Subtype.ext (max_eq_left hshift_nn)
  have hlin_id : patelOpIci β n (fun t : Set.Ici (0 : ℝ) ↦ (t : ℝ) - (x : ℝ)) x =
      (y₀ : ℝ) - (x : ℝ) := by
    have h0 := auxPatelOpIci_sub_id_eq_zero hn hβ0 hβ1 x
    rw [auxPatelOpIci_def, hshift_id] at h0
    linarith
  have hlin_one : patelOpIci β n (fun _ : Set.Ici (0 : ℝ) ↦ (1 : ℝ)) x = 1 := by
    rw [patelOpIci_eq_patelOpEval]
    exact patelOpEval_one n hx0 hβ0 hβ1
  let extR : ℝ → ℝ := fun t ↦ R ⟨max t 0, le_max_right t 0⟩
  have hextR_bd : ∀ t : ℝ, 0 ≤ t → |extR t| ≤ (M / 2) * (t - (x : ℝ)) ^ 2 := by
    intro t ht
    have h1 := hR_bd ⟨max t 0, le_max_right t 0⟩
    simpa [extR, max_eq_left ht] using h1
  have hs_R : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * (x : ℝ)) k *
      extR ((k : ℝ) / (n : ℝ)) := by
    refine summable_patelOpEval_of_quadBounded (n := n) (f := extR) hx0 hβ0 hβ1
      (M := (M / 2) * 2 * (1 + (x : ℝ) ^ 2)) fun t ht ↦ ?_
    calc
      |extR t| ≤ (M / 2) * (t - (x : ℝ)) ^ 2 := hextR_bd t ht
      _ ≤ (M / 2) * (2 * (1 + (x : ℝ) ^ 2) * (1 + t ^ 2)) :=
          mul_le_mul_of_nonneg_left (sub_sq_le_two_mul_one_add_sq t (x : ℝ)) (by positivity)
      _ = (M / 2) * 2 * (1 + (x : ℝ) ^ 2) * (1 + t ^ 2) := by ring
  have hs_absR : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * (x : ℝ)) k *
      |extR ((k : ℝ) / (n : ℝ))| := by
    refine summable_patelOpEval_of_quadBounded (n := n) (f := fun t ↦ |extR t|) hx0 hβ0 hβ1
      (M := (M / 2) * 2 * (1 + (x : ℝ) ^ 2)) fun t ht ↦ ?_
    rw [abs_abs]
    calc
      |extR t| ≤ (M / 2) * (t - (x : ℝ)) ^ 2 := hextR_bd t ht
      _ ≤ (M / 2) * (2 * (1 + (x : ℝ) ^ 2) * (1 + t ^ 2)) :=
          mul_le_mul_of_nonneg_left (sub_sq_le_two_mul_one_add_sq t (x : ℝ)) (by positivity)
      _ = (M / 2) * 2 * (1 + (x : ℝ) ^ 2) * (1 + t ^ 2) := by ring
  have hs_sq : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * (x : ℝ)) k *
      ((M / 2) * (((k : ℝ) / (n : ℝ)) - (x : ℝ)) ^ 2) := by
    refine summable_patelOpEval_of_quadBounded (n := n)
      (f := fun t ↦ (M / 2) * (t - (x : ℝ)) ^ 2) hx0 hβ0 hβ1
      (M := (M / 2) * 2 * (1 + (x : ℝ) ^ 2)) fun t _ ↦ ?_
    rw [abs_of_nonneg (by positivity)]
    calc
      (M / 2) * (t - (x : ℝ)) ^ 2
        ≤ (M / 2) * (2 * (1 + (x : ℝ) ^ 2) * (1 + t ^ 2)) :=
          mul_le_mul_of_nonneg_left (sub_sq_le_two_mul_one_add_sq t (x : ℝ)) (by positivity)
      _ = (M / 2) * 2 * (1 + (x : ℝ) ^ 2) * (1 + t ^ 2) := by ring
  have hdecomp : auxPatelOpIci β n g x - g x = patelOpIci β n R x - R y₀ := by
    rw [auxPatelOpIci_def, hshift_id]
    have hg_split : patelOpIci β n g x =
        g x * patelOpIci β n (fun _ : Set.Ici (0 : ℝ) ↦ (1 : ℝ)) x +
        g.derivIci x * patelOpIci β n (fun t : Set.Ici (0 : ℝ) ↦ (t : ℝ) - (x : ℝ)) x +
        patelOpIci β n R x := by
      rw [patelOpIci_eq_patelOpEval, patelOpIci_eq_patelOpEval,
        patelOpIci_eq_patelOpEval, patelOpIci_eq_patelOpEval]
      have hs_w := summable_patelWeight ((n : ℝ) * (x : ℝ)) hβ0 hβ1
      have hs_c : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * (x : ℝ)) k * (g x * 1) := by
        refine (Summable.mul_left (g x) hs_w).congr fun k ↦ ?_; ring
      have hs_lin0 : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * (x : ℝ)) k *
          (max ((k : ℝ) / (n : ℝ)) 0 - (x : ℝ)) := by
        refine (summable_patelOpEval_of_quadBounded (n := n) (f := fun t ↦ t - (x : ℝ)) hx0 hβ0 hβ1
          (M := 1 + |(x : ℝ)|) fun t _ ↦
            abs_sub_le_one_add_mul_one_add_sq t (x : ℝ)).congr fun k ↦ ?_
        rw [max_eq_left (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n))]
      have hs_d : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * (x : ℝ)) k *
          (g.derivIci x * (max ((k : ℝ) / (n : ℝ)) 0 - (x : ℝ))) := by
        refine (Summable.mul_left (g.derivIci x) hs_lin0).congr fun k ↦ ?_; ring
      have hs_cd : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * (x : ℝ)) k *
          (g x * 1 + g.derivIci x * (max ((k : ℝ) / (n : ℝ)) 0 - (x : ℝ))) := by
        refine (hs_c.add hs_d).congr fun k ↦ ?_; ring
      have hfun : (fun t : ℝ ↦ g ⟨max t 0, le_max_right t 0⟩) =
          (fun t : ℝ ↦ (g x * 1 + g.derivIci x * (max t 0 - (x : ℝ))) + extR t) := by
        ext t; dsimp [extR, R]; ring
      rw [hfun,
        patelOpEval_add (f := fun t : ℝ ↦ g x * 1 + g.derivIci x * (max t 0 - (x : ℝ)))
          (g := extR) hs_cd hs_R,
        patelOpEval_add (f := fun _ : ℝ ↦ g x * 1)
          (g := fun t : ℝ ↦ g.derivIci x * (max t 0 - (x : ℝ))) hs_c hs_d,
        patelOpEval_smul (f := fun _ : ℝ ↦ (1 : ℝ)),
        patelOpEval_smul (f := fun t : ℝ ↦ max t 0 - (x : ℝ))]
    rw [hg_split, hlin_one, hlin_id]
    dsimp [R]; ring
  have hOpR : |patelOpIci β n R x| ≤
      (M / 2) * patelOpEval β n (fun t ↦ (t - (x : ℝ)) ^ 2) (x : ℝ) := by
    rw [patelOpIci_eq_patelOpEval]
    calc
      |patelOpEval β n extR (x : ℝ)|
        ≤ patelOpEval β n (fun t ↦ |extR t|) (x : ℝ) :=
          abs_patelOpEval_le hx0 hβ0 hβ1.le hs_absR
      _ ≤ patelOpEval β n (fun t ↦ (M / 2) * (t - (x : ℝ)) ^ 2) (x : ℝ) :=
          patelOpEval_mono hx0 hβ0 hβ1.le hs_absR hs_sq hextR_bd
      _ = (M / 2) * patelOpEval β n (fun t ↦ (t - (x : ℝ)) ^ 2) (x : ℝ) :=
          patelOpEval_smul β n (M / 2) _ (x : ℝ)
  have hRy0 : |R y₀| ≤
      (M / 2) * (β * (1 + (n : ℝ) * (x : ℝ) * (1 - β)) / ((n : ℝ) * (1 - β) ^ 2)) ^ 2 := by
    have h1 := hR_bd y₀
    dsimp [y₀] at h1
    rwa [patelShiftPt_sub_eq hn hβ1] at h1
  have hmom2 := patelOpEval_central_two_le_sharp hn hx0 hβ0 hβ1
  have hhalf : M / 2 ≤ M := by linarith
  rw [hdecomp]
  calc
    |patelOpIci β n R x - R y₀| ≤ |patelOpIci β n R x| + |R y₀| := abs_sub _ _
    _ ≤ (M / 2) * patelOpEval β n (fun t ↦ (t - (x : ℝ)) ^ 2) (x : ℝ) +
          (M / 2) * (β * (1 + (n : ℝ) * (x : ℝ) * (1 - β)) / ((n : ℝ) * (1 - β) ^ 2)) ^ 2 :=
        add_le_add hOpR hRy0
    _ ≤ M * ((1 + (2 + (n : ℝ)) * β ^ 2) / ((n : ℝ) * (1 - β) ^ 4) *
          ((x : ℝ) * (1 + (x : ℝ)) + 1 / (n : ℝ))) +
        M * (β * (1 + (n : ℝ) * (x : ℝ) * (1 - β)) / ((n : ℝ) * (1 - β) ^ 2)) ^ 2 :=
        add_le_add
          (mul_le_mul hhalf hmom2 (patelOpEval_nonneg hx0 hβ0 hβ1.le fun _ _ ↦ sq_nonneg _) hM)
          (mul_le_mul_of_nonneg_right hhalf (sq_nonneg _))
    _ = M * ((1 + (2 + (n : ℝ)) * β ^ 2) / ((n : ℝ) * (1 - β) ^ 4) *
          ((x : ℝ) * (1 + (x : ℝ)) + 1 / (n : ℝ)) +
        (β * (1 + (n : ℝ) * (x : ℝ) * (1 - β)) / ((n : ℝ) * (1 - β) ^ 2)) ^ 2) := by ring

/-- **Theorem 2 (Section 4.1, lines 368–456)**: local approximation bound for `f ∈ C_B[0, ∞)` in
terms of the second-order modulus of smoothness `Metric.secondModulusIci` (with explicit
DeVore–Lorentz constant `C = 40`) and the first-order modulus of continuity
`Metric.modulusOfContinuity`. -/
theorem abs_patelOpIci_sub_le_local_modulus {β : ℝ} {n : ℕ} (hn : 1 ≤ n) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (f : Set.Ici (0 : ℝ) →ᵇ ℝ) (x : Set.Ici (0 : ℝ)) :
    |patelOpIci β n f x - f x| ≤
      40 * Metric.secondModulusIci f
        ((1 / 2) * Real.sqrt
          ((1 + (2 + (n : ℝ)) * β ^ 2) / ((n : ℝ) * (1 - β) ^ 4) *
              ((x : ℝ) * (1 + (x : ℝ)) + 1 / (n : ℝ)) +
            (β * (1 + (n : ℝ) * (x : ℝ) * (1 - β)) / ((n : ℝ) * (1 - β) ^ 2)) ^ 2)) +
      Metric.modulusOfContinuity f
        (β * (1 + (n : ℝ) * (x : ℝ) * (1 - β)) / ((n : ℝ) * (1 - β) ^ 2)) := by
  have hx0 : 0 ≤ (x : ℝ) := x.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hshift_nn := patelShiftPt_nonneg hn hx0 hβ0 hβ1
  let y₀ : Set.Ici (0 : ℝ) := ⟨patelShiftPt β n (x : ℝ), hshift_nn⟩
  let A : ℝ :=
    (1 + (2 + (n : ℝ)) * β ^ 2) / ((n : ℝ) * (1 - β) ^ 4) *
      ((x : ℝ) * (1 + (x : ℝ)) + 1 / (n : ℝ)) +
    (β * (1 + (n : ℝ) * (x : ℝ) * (1 - β)) / ((n : ℝ) * (1 - β) ^ 2)) ^ 2
  let δK : ℝ := A / 4
  have hA_pos : 0 < A := by
    have hnum_pos : 0 < 1 + (2 + (n : ℝ)) * β ^ 2 := by positivity
    have hfac_pos : 0 < (x : ℝ) * (1 + (x : ℝ)) + 1 / (n : ℝ) := by
      have hx_nn : 0 ≤ (x : ℝ) * (1 + (x : ℝ)) := mul_nonneg hx0 (by linarith)
      have hinv_pos : 0 < 1 / (n : ℝ) := one_div_pos.mpr hn_pos
      linarith
    have ht1_pos : 0 < (1 + (2 + (n : ℝ)) * β ^ 2) / ((n : ℝ) * (1 - β) ^ 4) *
        ((x : ℝ) * (1 + (x : ℝ)) + 1 / (n : ℝ)) := by positivity
    have ht2_nn : 0 ≤ (β * (1 + (n : ℝ) * (x : ℝ) * (1 - β)) / ((n : ℝ) * (1 - β) ^ 2)) ^ 2 :=
      sq_nonneg _
    dsimp [A]; linarith
  have hδK_pos : 0 < δK := div_pos hA_pos (by norm_num)
  let d : ℝ := β * (1 + (n : ℝ) * (x : ℝ) * (1 - β)) / ((n : ℝ) * (1 - β) ^ 2)
  have hd_nn : 0 ≤ d := by dsimp [d]; positivity
  have hmod1 : |f y₀ - f x| ≤ Metric.modulusOfContinuity f d := by
    have hf_bdd : Bornology.IsBounded (f '' Set.univ) := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨‖f‖, ?_⟩
      rintro _ ⟨z, -, rfl⟩
      exact mem_closedBall_zero_iff.mpr (f.norm_coe_le_norm z)
    have hdist : dist y₀ x ≤ d := by
      rw [Subtype.dist_eq, Real.dist_eq]
      dsimp [y₀]
      rw [patelShiftPt_sub_eq hn hβ1, abs_of_nonneg hd_nn]
    simpa [Real.norm_eq_abs, Metric.modulusOfContinuity_apply] using
      Metric.norm_sub_le_modulusOfContinuityOn hf_bdd (mem_univ y₀) (mem_univ x) hdist
  have hK_bound : |patelOpIci β n f x - f x| - |f y₀ - f x| ≤
      4 * BoundedContinuousFunction.peetreK2Ici f δK := by
    have hle_all : ∀ g : {g : Set.Ici (0 : ℝ) →ᵇ ℝ // g.IsTwiceBoundedDiffIci},
        (|patelOpIci β n f x - f x| - |f y₀ - f x|) / 4 ≤
          ‖f - g.1‖ + δK * g.1.secondDerivSupNormIci := by
      intro g
      have hshift_id : ⟨max (patelShiftPt β n (x : ℝ)) 0, le_max_right _ 0⟩ = y₀ :=
        Subtype.ext (max_eq_left hshift_nn)
      have hsplit : patelOpIci β n f x - f x =
          (auxPatelOpIci β n (fun t ↦ f t - g.1 t) x - (f - g.1) x) +
          (auxPatelOpIci β n g.1 x - g.1 x) + (f y₀ - f x) := by
        have hsub := auxPatelOpIci_sub (n := n) hβ0 hβ1 f g.1 x
        rw [hsub]
        simp only [auxPatelOpIci_def, hshift_id, sub_apply]
        ring
      have h1 : |auxPatelOpIci β n (fun t ↦ f t - g.1 t) x - (f - g.1) x| ≤ 4 * ‖f - g.1‖ := by
        have ha := abs_auxPatelOpIci_le (n := n) hβ0 hβ1 (f - g.1) x
        have hcoe : (⇑(f - g.1) : Set.Ici (0 : ℝ) → ℝ) = fun t ↦ f t - g.1 t :=
          funext fun t ↦ sub_apply f g.1 t
        rw [hcoe] at ha
        have hb : |(f - g.1) x| ≤ ‖f - g.1‖ := by
          simpa [Real.norm_eq_abs] using (f - g.1).norm_coe_le_norm x
        linarith [abs_sub (auxPatelOpIci β n (fun t ↦ f t - g.1 t) x) ((f - g.1) x)]
      have h2 : |auxPatelOpIci β n g.1 x - g.1 x| ≤
          4 * (δK * g.1.secondDerivSupNormIci) := by
        have hg2 := abs_auxPatelOpIci_sub_le_of_isTwiceBoundedDiffIci hn hβ0 hβ1 g.2 x
        have hA_eq : A = 4 * δK := by dsimp [δK]; ring
        rw [show ((1 + (2 + (n : ℝ)) * β ^ 2) / ((n : ℝ) * (1 - β) ^ 4) *
              ((x : ℝ) * (1 + (x : ℝ)) + 1 / (n : ℝ)) +
            (β * (1 + (n : ℝ) * (x : ℝ) * (1 - β)) / ((n : ℝ) * (1 - β) ^ 2)) ^ 2) = A from rfl,
          hA_eq] at hg2
        linarith
      have htri1 : |auxPatelOpIci β n (fun t ↦ f t - g.1 t) x - (f - g.1) x +
          (auxPatelOpIci β n g.1 x - g.1 x) + (f y₀ - f x)| ≤
          |auxPatelOpIci β n (fun t ↦ f t - g.1 t) x - (f - g.1) x +
            (auxPatelOpIci β n g.1 x - g.1 x)| + |f y₀ - f x| := abs_add_le _ _
      have htri2 : |auxPatelOpIci β n (fun t ↦ f t - g.1 t) x - (f - g.1) x +
          (auxPatelOpIci β n g.1 x - g.1 x)| ≤
          |auxPatelOpIci β n (fun t ↦ f t - g.1 t) x - (f - g.1) x| +
            |auxPatelOpIci β n g.1 x - g.1 x| := abs_add_le _ _
      have htri : |patelOpIci β n f x - f x| ≤
          4 * ‖f - g.1‖ + 4 * (δK * g.1.secondDerivSupNormIci) + |f y₀ - f x| := by
        rw [hsplit]
        linarith
      linarith
    have hinf : (|patelOpIci β n f x - f x| - |f y₀ - f x|) / 4 ≤
        BoundedContinuousFunction.peetreK2Ici f δK := by
      rw [BoundedContinuousFunction.peetreK2Ici_def]
      refine le_csInf ⟨_, ⟨⟨0, BoundedContinuousFunction.isTwiceBoundedDiffIci_zero⟩, rfl⟩⟩ ?_
      rintro _ ⟨g, rfl⟩
      exact hle_all g
    linarith
  have hDL := BoundedContinuousFunction.peetreK2Ici_le_ten_mul_secondModulusIci f hδK_pos
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt : Real.sqrt δK = (1 / 2) * Real.sqrt A := by
    dsimp [δK]
    rw [Real.sqrt_div hA_pos.le, hsqrt4]
    ring
  rw [hsqrt] at hDL
  linarith

/-! ### Local Lipschitz spaces and Theorem 3 -/

/-- A function `f : Set.Ici (0 : ℝ) → ℝ` is locally `Lip α` on `E ⊆ [0, ∞)` with constant `M`
(Eq. `(4.9)`) when `|f x - f y| ≤ M |x - y|^α` for all `x ∈ [0, ∞)` and `y ∈ E`. -/
def IsLocallyLipOnIci (f : Set.Ici (0 : ℝ) → ℝ) (E : Set (Set.Ici (0 : ℝ))) (α M : ℝ) : Prop :=
  ∀ x : Set.Ici (0 : ℝ), ∀ y ∈ E, |f x - f y| ≤ M * |(x : ℝ) - (y : ℝ)| ^ α

/-- Characterization of `IsLocallyLipOnIci`. -/
lemma isLocallyLipOnIci_iff (f : Set.Ici (0 : ℝ) → ℝ) (E : Set (Set.Ici (0 : ℝ))) (α M : ℝ) :
    IsLocallyLipOnIci f E α M ↔
      ∀ x : Set.Ici (0 : ℝ), ∀ y ∈ E, |f x - f y| ≤ M * |(x : ℝ) - (y : ℝ)| ^ α := Iff.rfl

/-- Extension of the local `Lip α` condition from `E` to `closure E` by continuity of `f`. -/
theorem IsLocallyLipOnIci.closure {f : Set.Ici (0 : ℝ) → ℝ} {E : Set (Set.Ici (0 : ℝ))} {α M : ℝ}
    (hf_cont : Continuous f) (hα : 0 < α) (hf : IsLocallyLipOnIci f E α M) :
    IsLocallyLipOnIci f (closure E) α M := by
  intro x y hy
  obtain ⟨u, huE, hu_lim⟩ := mem_closure_iff_seq_limit.mp hy
  have hu_val : Tendsto (fun m : ℕ ↦ (u m : ℝ)) atTop (𝓝 (y : ℝ)) :=
    (continuous_subtype_val.tendsto y).comp hu_lim
  have h_lhs : Tendsto (fun m : ℕ ↦ |f x - f (u m)|) atTop (𝓝 |f x - f y|) :=
    (continuous_abs.comp (continuous_const.sub hf_cont)).tendsto y |>.comp hu_lim
  have h_dist : Tendsto (fun m : ℕ ↦ |(x : ℝ) - (u m : ℝ)|) atTop (𝓝 |(x : ℝ) - (y : ℝ)|) :=
    (continuous_abs.comp (continuous_const.sub continuous_id)).tendsto (y : ℝ) |>.comp hu_val
  have h_rhs : Tendsto (fun m : ℕ ↦ M * |(x : ℝ) - (u m : ℝ)| ^ α) atTop
      (𝓝 (M * |(x : ℝ) - (y : ℝ)| ^ α)) :=
    tendsto_const_nhds.mul ((Real.continuous_rpow_const hα.le).tendsto _ |>.comp h_dist)
  exact le_of_tendsto_of_tendsto' h_lhs h_rhs fun m ↦ hf x (u m) (huE m)

/-- Nonnegativity of the local Lipschitz constant `M` whenever `E` is nonempty and `0 < α`. -/
theorem IsLocallyLipOnIci.nonneg_const {f : Set.Ici (0 : ℝ) → ℝ} {E : Set (Set.Ici (0 : ℝ))}
    {α M : ℝ} (hE : E.Nonempty) (hf : IsLocallyLipOnIci f E α M) : 0 ≤ M := by
  obtain ⟨y₀, hy₀⟩ := hE
  have hy₀0 : 0 ≤ (y₀ : ℝ) := y₀.2
  have hx₁_mem : (y₀ : ℝ) + 1 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
  let x₁ : Set.Ici (0 : ℝ) := ⟨(y₀ : ℝ) + 1, hx₁_mem⟩
  have h1 := hf x₁ y₀ hy₀
  have hdiff : |(x₁ : ℝ) - (y₀ : ℝ)| = 1 := by
    dsimp [x₁]; rw [show (y₀ : ℝ) + 1 - (y₀ : ℝ) = 1 by ring, abs_one]
  rw [hdiff, Real.one_rpow, mul_one] at h1
  exact (abs_nonneg _).trans h1

private lemma rpow_le_one_add_sq {r α : ℝ} (hr : 0 ≤ r) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    r ^ α ≤ 1 + r ^ 2 := by
  rcases le_total r 1 with hr1 | hr1
  · have h1 : r ^ α ≤ 1 := Real.rpow_le_one hr hr1 hα0.le
    linarith [sq_nonneg r]
  · have h1 : r ^ α ≤ r := by
      simpa using Real.rpow_le_rpow_of_exponent_le hr1 hα1
    have h2 : r ≤ r ^ 2 := by nlinarith [sq_nonneg (r - 1)]
    linarith

/-- Quadratic growth bound for any function locally `Lip α` (`0 < α ≤ 1`) on a nonempty set `E`. -/
theorem IsLocallyLipOnIci.quadBounded {f : Set.Ici (0 : ℝ) → ℝ} {E : Set (Set.Ici (0 : ℝ))}
    {α M : ℝ} (hE : E.Nonempty) (hα0 : 0 < α) (hα1 : α ≤ 1) (hf : IsLocallyLipOnIci f E α M) :
    ∃ C : ℝ, ∀ t : ℝ, ∀ ht : 0 ≤ t, |f ⟨t, ht⟩| ≤ C * (1 + t ^ 2) := by
  obtain ⟨y₀, hy₀⟩ := hE
  have hM := IsLocallyLipOnIci.nonneg_const ⟨y₀, hy₀⟩ hf
  refine ⟨M * (3 * (1 + (y₀ : ℝ) ^ 2)) + |f y₀|, fun t ht ↦ ?_⟩
  have h1 := hf ⟨t, ht⟩ y₀ hy₀
  have h2 : |f ⟨t, ht⟩| ≤ |f ⟨t, ht⟩ - f y₀| + |f y₀| := by
    have := abs_sub_abs_le_abs_sub (f ⟨t, ht⟩) (f y₀)
    linarith
  have hpow : |t - (y₀ : ℝ)| ^ α ≤ 1 + |t - (y₀ : ℝ)| ^ 2 :=
    rpow_le_one_add_sq (abs_nonneg _) hα0 hα1
  have hsq : |t - (y₀ : ℝ)| ^ 2 ≤ 2 * (1 + (y₀ : ℝ) ^ 2) * (1 + t ^ 2) := by
    rw [sq_abs]
    exact sub_sq_le_two_mul_one_add_sq t (y₀ : ℝ)
  have hone : (1 : ℝ) ≤ (1 + (y₀ : ℝ) ^ 2) * (1 + t ^ 2) := by
    have ha : 1 ≤ 1 + (y₀ : ℝ) ^ 2 := by linarith [sq_nonneg (y₀ : ℝ)]
    have hb : 1 ≤ 1 + t ^ 2 := by linarith [sq_nonneg t]
    nlinarith
  have h4 : |t - (y₀ : ℝ)| ^ α ≤ 3 * (1 + (y₀ : ℝ) ^ 2) * (1 + t ^ 2) := by
    have h3x : 3 * (1 + (y₀ : ℝ) ^ 2) * (1 + t ^ 2) =
        (1 + (y₀ : ℝ) ^ 2) * (1 + t ^ 2) + 2 * (1 + (y₀ : ℝ) ^ 2) * (1 + t ^ 2) := by ring
    linarith
  have h3 : M * |t - (y₀ : ℝ)| ^ α ≤ M * (3 * (1 + (y₀ : ℝ) ^ 2)) * (1 + t ^ 2) :=
    (mul_le_mul_of_nonneg_left h4 hM).trans_eq (by ring)
  have hfy0 : |f y₀| ≤ |f y₀| * (1 + t ^ 2) :=
    le_mul_of_one_le_right (abs_nonneg _) (by linarith [sq_nonneg t])
  calc
    |f ⟨t, ht⟩| ≤ M * |t - (y₀ : ℝ)| ^ α + |f y₀| := by linarith
    _ ≤ M * (3 * (1 + (y₀ : ℝ) ^ 2)) * (1 + t ^ 2) + |f y₀| * (1 + t ^ 2) :=
        add_le_add h3 hfy0
    _ = (M * (3 * (1 + (y₀ : ℝ) ^ 2)) + |f y₀|) * (1 + t ^ 2) := by ring

private lemma rpow_add_le_add_rpow_of_nonneg {A B α : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hα0 : 0 < α) (hα1 : α ≤ 1) : (A + B) ^ α ≤ A ^ α + B ^ α := by
  rcases eq_or_lt_of_le hA with rfl | hApos
  · simp [Real.zero_rpow hα0.ne']
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · simp [Real.zero_rpow hα0.ne']
  have hAB : 0 < A + B := add_pos hApos hBpos
  have h1 : A / (A + B) ≤ 1 := (div_le_one hAB).mpr (by linarith)
  have h2 : B / (A + B) ≤ 1 := (div_le_one hAB).mpr (by linarith)
  have hp1 : A / (A + B) ≤ (A / (A + B)) ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hApos hAB) h1 hα1
  have hp2 : B / (A + B) ≤ (B / (A + B)) ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hBpos hAB) h2 hα1
  have hsum1 : A / (A + B) + B / (A + B) = 1 := by
    rw [← add_div, div_self hAB.ne']
  have hmul := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ (A / (A + B)) ^ α + (B / (A + B)) ^ α)
    (Real.rpow_nonneg hAB.le α)
  rw [one_mul, add_mul, Real.div_rpow hA hAB.le, Real.div_rpow hB hAB.le,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hAB α).ne',
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hAB α).ne'] at hmul
  exact hmul

private lemma summable_patelOpEval_abs_sub_rpow {β x α : ℝ} (n : ℕ) (hx : 0 ≤ x)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * x) k * |((k : ℝ) / (n : ℝ)) - x| ^ α := by
  refine summable_patelOpEval_of_quadBounded (n := n)
    (f := fun t ↦ |t - x| ^ α) hx hβ0 hβ1 (M := 3 * (1 + x ^ 2)) fun t _ ↦ ?_
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have h1 := rpow_le_one_add_sq (abs_nonneg (t - x)) hα0 hα1
  rw [sq_abs] at h1
  have h2 := sub_sq_le_two_mul_one_add_sq t x
  have hone : (1 : ℝ) ≤ (1 + x ^ 2) * (1 + t ^ 2) := by
    have ha : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
    have hb : 1 ≤ 1 + t ^ 2 := by linarith [sq_nonneg t]
    nlinarith
  have h3x : 3 * (1 + x ^ 2) * (1 + t ^ 2) =
      (1 + x ^ 2) * (1 + t ^ 2) + 2 * (1 + x ^ 2) * (1 + t ^ 2) := by ring
  linarith

/-- Fractional central moment bound `P_n^{[β]}(|t - x|^α, x) ≤ (P_n^{[β]}((t - x)², x))^{α / 2}`
for `0 < α ≤ 1` via weighted AM-GM. -/
theorem patelOpEval_abs_sub_rpow_le {β x α : ℝ} {n : ℕ} (hx : 0 ≤ x) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    patelOpEval β n (fun t ↦ |t - x| ^ α) x ≤
      (patelOpEval β n (fun t ↦ (t - x) ^ 2) x) ^ (α / 2) := by
  have hw1 : 0 ≤ α / 2 := by linarith
  have hw2 : 0 ≤ 1 - α / 2 := by linarith
  have hw12 : α / 2 + (1 - α / 2) = 1 := by ring
  have hs_α := summable_patelOpEval_abs_sub_rpow n hx hβ0 hβ1 hα0 hα1
  have hs_2 : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * x) k *
      (((k : ℝ) / (n : ℝ)) - x) ^ 2 := by
    refine summable_patelOpEval_of_quadBounded (n := n)
      (f := fun t ↦ (t - x) ^ 2) hx hβ0 hβ1 (M := 2 * (1 + x ^ 2)) fun t _ ↦ ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sub_sq_le_two_mul_one_add_sq t x
  have hs_1 : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * x) k * (1 : ℝ) :=
    Summable.mul_right 1 (summable_patelWeight ((n : ℝ) * x) hβ0 hβ1)
  have hS_bound : ∀ S : ℝ, 0 < S →
      patelOpEval β n (fun t ↦ |t - x| ^ α) x ≤
        (α / 2) * S ^ (α / 2 - 1) * patelOpEval β n (fun t ↦ (t - x) ^ 2) x +
          (1 - α / 2) * S ^ (α / 2) := by
    intro S hS
    have hpt : ∀ t : ℝ, 0 ≤ t →
        |t - x| ^ α ≤ (α / 2) * S ^ (α / 2 - 1) * (t - x) ^ 2 + (1 - α / 2) * S ^ (α / 2) := by
      intro t _
      have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
        (div_nonneg (sq_nonneg (t - x)) hS.le) zero_le_one hw12
      rw [Real.one_rpow, mul_one, Real.div_rpow (sq_nonneg (t - x)) hS.le] at hamgm
      have hpow_eq : ((t - x) ^ 2) ^ (α / 2) = |t - x| ^ α := by
        rw [← sq_abs (t - x), ← Real.rpow_natCast |t - x| 2, ← Real.rpow_mul (abs_nonneg _)]
        congr 1; push_cast; ring
      rw [hpow_eq] at hamgm
      have hmul := mul_le_mul_of_nonneg_right hamgm (Real.rpow_nonneg hS.le (α / 2))
      rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hS (α / 2)).ne', add_mul] at hmul
      have hterm1 : (α / 2) * ((t - x) ^ 2 / S) * S ^ (α / 2) =
          (α / 2) * S ^ (α / 2 - 1) * (t - x) ^ 2 := by
        have hS_sub : S ^ (α / 2) * S⁻¹ = S ^ (α / 2 - 1) := by
          rw [sub_eq_add_neg, Real.rpow_add hS, Real.rpow_neg_one]
        calc
          (α / 2) * ((t - x) ^ 2 / S) * S ^ (α / 2)
            = (α / 2) * (S ^ (α / 2) * S⁻¹) * (t - x) ^ 2 := by ring
          _ = (α / 2) * S ^ (α / 2 - 1) * (t - x) ^ 2 := by rw [hS_sub]
      have hterm2 : (1 - α / 2) * 1 * S ^ (α / 2) = (1 - α / 2) * S ^ (α / 2) := by ring
      linarith
    have hs_rhs1 : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * x) k *
        ((α / 2) * S ^ (α / 2 - 1) * (((k : ℝ) / (n : ℝ)) - x) ^ 2) := by
      refine (Summable.mul_left ((α / 2) * S ^ (α / 2 - 1)) hs_2).congr fun k ↦ ?_; ring
    have hs_rhs2 : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * x) k *
        ((1 - α / 2) * S ^ (α / 2)) := by
      refine (Summable.mul_left ((1 - α / 2) * S ^ (α / 2)) hs_1).congr fun k ↦ ?_; ring
    have hs_rhs : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * x) k *
        ((α / 2) * S ^ (α / 2 - 1) * (((k : ℝ) / (n : ℝ)) - x) ^ 2 +
          (1 - α / 2) * S ^ (α / 2)) := by
      refine (hs_rhs1.add hs_rhs2).congr fun k ↦ ?_; ring
    calc
      patelOpEval β n (fun t ↦ |t - x| ^ α) x
        ≤ patelOpEval β n (fun t ↦
            (α / 2) * S ^ (α / 2 - 1) * (t - x) ^ 2 + (1 - α / 2) * S ^ (α / 2)) x :=
          patelOpEval_mono hx hβ0 hβ1.le hs_α hs_rhs hpt
      _ = (α / 2) * S ^ (α / 2 - 1) * patelOpEval β n (fun t ↦ (t - x) ^ 2) x +
            (1 - α / 2) * S ^ (α / 2) := by
          rw [patelOpEval_add
              (f := fun t : ℝ ↦ (α / 2) * S ^ (α / 2 - 1) * (t - x) ^ 2)
              (g := fun _ : ℝ ↦ (1 - α / 2) * S ^ (α / 2)) hs_rhs1 hs_rhs2,
            patelOpEval_smul (f := fun t : ℝ ↦ (t - x) ^ 2),
            show (fun _ : ℝ ↦ (1 - α / 2) * S ^ (α / 2)) =
              (fun _ : ℝ ↦ ((1 - α / 2) * S ^ (α / 2)) * 1) by ext; ring,
            patelOpEval_smul (f := fun _ : ℝ ↦ (1 : ℝ)),
            patelOpEval_one n hx hβ0 hβ1, mul_one]
  let B : ℝ := patelOpEval β n (fun t ↦ (t - x) ^ 2) x
  have hB : 0 ≤ B := patelOpEval_nonneg hx hβ0 hβ1.le fun _ _ ↦ sq_nonneg _
  change patelOpEval β n (fun t ↦ |t - x| ^ α) x ≤ B ^ (α / 2)
  rcases eq_or_lt_of_le hB with hB0 | hBpos
  · have hA : 0 ≤ patelOpEval β n (fun t ↦ |t - x| ^ α) x :=
      patelOpEval_nonneg hx hβ0 hβ1.le fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hB0' : B = 0 := hB0.symm
    rw [hB0', Real.zero_rpow (by positivity)]
    by_contra hlt
    push Not at hlt
    let A : ℝ := patelOpEval β n (fun t ↦ |t - x| ^ α) x
    have h1α : 0 < 1 - α / 2 := by linarith
    let r : ℝ := A / (2 * (1 - α / 2))
    have hr_pos : 0 < r := div_pos hlt (by linarith)
    let S : ℝ := r ^ (2 / α)
    have hS : 0 < S := Real.rpow_pos_of_pos hr_pos _
    have hbound := hS_bound S hS
    change A ≤ (α / 2) * S ^ (α / 2 - 1) * B + (1 - α / 2) * S ^ (α / 2) at hbound
    rw [hB0', mul_zero, zero_add] at hbound
    have hS_pow : S ^ (α / 2) = r := by
      dsimp [S]
      rw [← Real.rpow_mul hr_pos.le,
        show (2 / α) * (α / 2) = (1 : ℝ) by field_simp [hα0.ne'], Real.rpow_one]
    rw [hS_pow] at hbound
    have hcancel : (1 - α / 2) * r = A / 2 := by
      have h2α : 2 - α ≠ 0 := by linarith
      dsimp [r]
      rw [show 2 * (1 - α / 2) = 2 - α by ring, mul_div_assoc',
        show (1 - α / 2) * A = (A / 2) * (2 - α) by ring, mul_div_cancel_right₀ _ h2α]
    linarith
  · have hbound := hS_bound B hBpos
    change patelOpEval β n (fun t ↦ |t - x| ^ α) x ≤
      (α / 2) * B ^ (α / 2 - 1) * B + (1 - α / 2) * B ^ (α / 2) at hbound
    have hcombine : (α / 2) * B ^ (α / 2 - 1) * B = (α / 2) * B ^ (α / 2) := by
      have hB1 : B = B ^ (1 : ℝ) := (Real.rpow_one B).symm
      calc
        (α / 2) * B ^ (α / 2 - 1) * B
          = (α / 2) * (B ^ (α / 2 - 1) * B ^ (1 : ℝ)) := by nth_rw 2 [hB1]; ring
        _ = (α / 2) * B ^ (α / 2 - 1 + 1) := by rw [← Real.rpow_add hBpos]
        _ = (α / 2) * B ^ (α / 2) := by ring_nf
    linarith

private lemma exists_mem_closure_infDist_eq_abs {E : Set (Set.Ici (0 : ℝ))} (hE : E.Nonempty)
    (x : Set.Ici (0 : ℝ)) :
    ∃ x₀ ∈ closure E, Metric.infDist x E = |(x : ℝ) - (x₀ : ℝ)| := by
  let S : Set ℝ := Subtype.val '' E
  obtain ⟨y₀, hy₀_clos, hdist_S⟩ :=
    Metric.exists_mem_closure_infDist_eq_dist (hE.image Subtype.val) (x : ℝ)
  have hy₀_nn : 0 ≤ y₀ := by
    have hsub : S ⊆ Set.Ici (0 : ℝ) := by
      rintro _ ⟨z, -, rfl⟩; exact z.2
    exact isClosed_Ici.closure_subset_iff.mpr hsub hy₀_clos
  let x₀ : Set.Ici (0 : ℝ) := ⟨y₀, hy₀_nn⟩
  have hx₀ : x₀ ∈ closure E := by
    rw [mem_closure_iff] at hy₀_clos ⊢
    intro U hU hx₀U
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨v, hvV, v', hv'E, rfl⟩ := hy₀_clos V hV hx₀U
    exact ⟨v', hvV, hv'E⟩
  refine ⟨x₀, hx₀, ?_⟩
  have h_isom : Isometry (Subtype.val : Set.Ici (0 : ℝ) → ℝ) :=
    Isometry.of_dist_eq fun _ _ ↦ rfl
  have h_img : Metric.infDist (x : ℝ) S = Metric.infDist x E :=
    Metric.infDist_image h_isom
  rw [← h_img, hdist_S, Real.dist_eq]

/-- **Theorem 3 (Section 4.1, lines 457–501)**: local approximation bound for a continuous
function `f` that is locally `Lip α` (`0 < α ≤ 1`) on a nonempty subset `E ⊆ [0, ∞)`. -/
theorem abs_patelOpIci_sub_le_locallyLip {β α M : ℝ} {n : ℕ} (hn : 1 ≤ n) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) {E : Set (Set.Ici (0 : ℝ))} (hE : E.Nonempty)
    {f : Set.Ici (0 : ℝ) → ℝ} (hf_cont : Continuous f) (hf : IsLocallyLipOnIci f E α M)
    (x : Set.Ici (0 : ℝ)) :
    |patelOpIci β n f x - f x| ≤
      M * (((1 + (2 + (n : ℝ)) * β ^ 2) / ((n : ℝ) * (1 - β) ^ 4) *
          ((x : ℝ) * (1 + (x : ℝ)) + 1 / (n : ℝ))) ^ (α / 2) +
        2 * Metric.infDist x E ^ α) := by
  have hx0 : 0 ≤ (x : ℝ) := x.2
  have hM := IsLocallyLipOnIci.nonneg_const hE hf
  have hf_clos := IsLocallyLipOnIci.closure hf_cont hα0 hf
  obtain ⟨x₀, hx₀, hx₀_abs⟩ := exists_mem_closure_infDist_eq_abs hE x
  obtain ⟨C, hC⟩ := IsLocallyLipOnIci.quadBounded hE hα0 hα1 hf
  have hs_f := summable_patelOpIci_of_quadBounded n hβ0 hβ1 hC x
  have hs_c : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * (x : ℝ)) k * (f x * 1) := by
    refine (Summable.mul_left (f x)
      (summable_patelWeight ((n : ℝ) * (x : ℝ)) hβ0 hβ1)).congr fun k ↦ ?_; ring
  have hs_sub : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * (x : ℝ)) k *
      |f ⟨max ((k : ℝ) / (n : ℝ)) 0, le_max_right _ 0⟩ - f x| := by
    refine summable_patelOpEval_of_quadBounded (n := n)
      (f := fun t ↦ |f ⟨max t 0, le_max_right t 0⟩ - f x|) hx0 hβ0 hβ1
      (M := C + |f x|) fun t ht ↦ ?_
    rw [abs_abs]
    have hft : |f ⟨max t 0, le_max_right t 0⟩| ≤ C * (1 + t ^ 2) := by
      simpa [max_eq_left ht] using hC t ht
    have hfx : |f x| ≤ |f x| * (1 + t ^ 2) :=
      le_mul_of_one_le_right (abs_nonneg _) (by linarith [sq_nonneg t])
    have htri := abs_sub (f ⟨max t 0, le_max_right t 0⟩) (f x)
    calc
      |f ⟨max t 0, le_max_right t 0⟩ - f x| ≤ C * (1 + t ^ 2) + |f x| * (1 + t ^ 2) := by
        linarith
      _ = (C + |f x|) * (1 + t ^ 2) := by ring
  have hs_rhs : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * (x : ℝ)) k *
      (M * (|((k : ℝ) / (n : ℝ)) - (x : ℝ)| ^ α + 2 * |(x : ℝ) - (x₀ : ℝ)| ^ α)) := by
    refine summable_patelOpEval_of_quadBounded (n := n)
      (f := fun t ↦ M * (|t - (x : ℝ)| ^ α + 2 * |(x : ℝ) - (x₀ : ℝ)| ^ α)) hx0 hβ0 hβ1
      (M := M * (3 * (1 + (x : ℝ) ^ 2) + 2 * |(x : ℝ) - (x₀ : ℝ)| ^ α)) fun t _ ↦ ?_
    rw [abs_of_nonneg (by positivity)]
    have h1 := rpow_le_one_add_sq (abs_nonneg (t - (x : ℝ))) hα0 hα1
    rw [sq_abs] at h1
    have h2 := sub_sq_le_two_mul_one_add_sq t (x : ℝ)
    have hone : (1 : ℝ) ≤ (1 + (x : ℝ) ^ 2) * (1 + t ^ 2) := by
      have ha : 1 ≤ 1 + (x : ℝ) ^ 2 := by linarith [sq_nonneg (x : ℝ)]
      have hb : 1 ≤ 1 + t ^ 2 := by linarith [sq_nonneg t]
      nlinarith
    have h3x : 3 * (1 + (x : ℝ) ^ 2) * (1 + t ^ 2) =
        (1 + (x : ℝ) ^ 2) * (1 + t ^ 2) + 2 * (1 + (x : ℝ) ^ 2) * (1 + t ^ 2) := by ring
    have h4 : |t - (x : ℝ)| ^ α ≤ 3 * (1 + (x : ℝ) ^ 2) * (1 + t ^ 2) := by linarith
    have h3 : |(x : ℝ) - (x₀ : ℝ)| ^ α ≤ |(x : ℝ) - (x₀ : ℝ)| ^ α * (1 + t ^ 2) :=
      le_mul_of_one_le_right (Real.rpow_nonneg (abs_nonneg _) _) (by linarith [sq_nonneg t])
    calc
      M * (|t - (x : ℝ)| ^ α + 2 * |(x : ℝ) - (x₀ : ℝ)| ^ α)
        ≤ M * (3 * (1 + (x : ℝ) ^ 2) * (1 + t ^ 2) +
            2 * (|(x : ℝ) - (x₀ : ℝ)| ^ α * (1 + t ^ 2))) :=
          mul_le_mul_of_nonneg_left (by linarith) hM
      _ = M * (3 * (1 + (x : ℝ) ^ 2) + 2 * |(x : ℝ) - (x₀ : ℝ)| ^ α) * (1 + t ^ 2) := by ring
  have hsub_eq : patelOpIci β n f x - f x =
      patelOpEval β n (fun t ↦ f ⟨max t 0, le_max_right t 0⟩ - f x) (x : ℝ) := by
    have h1 : patelOpIci β n f x =
        patelOpEval β n (fun t ↦ f ⟨max t 0, le_max_right t 0⟩) (x : ℝ) :=
      patelOpIci_eq_patelOpEval β n f x
    have h2 : patelOpEval β n (fun _ : ℝ ↦ f x * 1) (x : ℝ) = f x := by
      rw [patelOpEval_smul (f := fun _ ↦ (1 : ℝ)), patelOpEval_one n hx0 hβ0 hβ1, mul_one]
    have h3 := patelOpEval_sub (f := fun t : ℝ ↦ f ⟨max t 0, le_max_right t 0⟩)
      (g := fun _ : ℝ ↦ f x * 1) hs_f hs_c
    have hfn : (fun t : ℝ ↦ f ⟨max t 0, le_max_right t 0⟩ - f x * 1) =
        (fun t : ℝ ↦ f ⟨max t 0, le_max_right t 0⟩ - f x) := by ext t; ring
    rw [hfn] at h3
    rw [h1, h3, h2]
  have hpt : ∀ t : ℝ, 0 ≤ t →
      |f ⟨max t 0, le_max_right t 0⟩ - f x| ≤
        M * (|t - (x : ℝ)| ^ α + 2 * |(x : ℝ) - (x₀ : ℝ)| ^ α) := by
    intro t ht
    let t' : Set.Ici (0 : ℝ) := ⟨max t 0, le_max_right t 0⟩
    have htri : |f t' - f x| ≤ |f t' - f x₀| + |f x₀ - f x| :=
      abs_sub_le (f t') (f x₀) (f x)
    have hlip1 : |f t' - f x₀| ≤ M * |t - (x₀ : ℝ)| ^ α := by
      have h := hf_clos t' x₀ hx₀
      simpa [t', max_eq_left ht] using h
    have hlip2 : |f x₀ - f x| ≤ M * |(x : ℝ) - (x₀ : ℝ)| ^ α := by
      rw [abs_sub_comm (f x₀) (f x)]
      exact hf_clos x x₀ hx₀
    have hdist_tri : |t - (x₀ : ℝ)| ≤ |t - (x : ℝ)| + |(x : ℝ) - (x₀ : ℝ)| := by
      simpa [sub_add_sub_cancel] using abs_add_le (t - (x : ℝ)) ((x : ℝ) - (x₀ : ℝ))
    have hpow_mono : |t - (x₀ : ℝ)| ^ α ≤ (|t - (x : ℝ)| + |(x : ℝ) - (x₀ : ℝ)|) ^ α :=
      Real.rpow_le_rpow (abs_nonneg _) hdist_tri hα0.le
    have hpow_sub := rpow_add_le_add_rpow_of_nonneg (abs_nonneg (t - (x : ℝ)))
      (abs_nonneg ((x : ℝ) - (x₀ : ℝ))) hα0 hα1
    calc
      |f t' - f x| ≤ M * |t - (x₀ : ℝ)| ^ α + M * |(x : ℝ) - (x₀ : ℝ)| ^ α := by linarith
      _ ≤ M * (|t - (x : ℝ)| ^ α + |(x : ℝ) - (x₀ : ℝ)| ^ α) +
            M * |(x : ℝ) - (x₀ : ℝ)| ^ α :=
          add_le_add (mul_le_mul_of_nonneg_left (hpow_mono.trans hpow_sub) hM) le_rfl
      _ = M * (|t - (x : ℝ)| ^ α + 2 * |(x : ℝ) - (x₀ : ℝ)| ^ α) := by ring
  have hs_α := summable_patelOpEval_abs_sub_rpow n hx0 hβ0 hβ1 hα0 hα1
  have hs_d : Summable fun k : ℕ ↦ patelWeight β ((n : ℝ) * (x : ℝ)) k *
      (2 * |(x : ℝ) - (x₀ : ℝ)| ^ α) :=
    Summable.mul_right _ (summable_patelWeight ((n : ℝ) * (x : ℝ)) hβ0 hβ1)
  have hmom := patelOpEval_abs_sub_rpow_le (n := n) hx0 hβ0 hβ1 hα0 hα1
  have hmom2 := patelOpEval_central_two_le_sharp hn hx0 hβ0 hβ1
  have hmom_pow : (patelOpEval β n (fun t ↦ (t - (x : ℝ)) ^ 2) (x : ℝ)) ^ (α / 2) ≤
      ((1 + (2 + (n : ℝ)) * β ^ 2) / ((n : ℝ) * (1 - β) ^ 4) *
        ((x : ℝ) * (1 + (x : ℝ)) + 1 / (n : ℝ))) ^ (α / 2) :=
    Real.rpow_le_rpow
      (patelOpEval_nonneg hx0 hβ0 hβ1.le fun _ _ ↦ sq_nonneg _)
      hmom2 (by linarith)
  rw [hsub_eq, hx₀_abs]
  calc
    |patelOpEval β n (fun t ↦ f ⟨max t 0, le_max_right t 0⟩ - f x) (x : ℝ)|
      ≤ patelOpEval β n (fun t ↦ |f ⟨max t 0, le_max_right t 0⟩ - f x|) (x : ℝ) :=
        abs_patelOpEval_le hx0 hβ0 hβ1.le hs_sub
    _ ≤ patelOpEval β n (fun t ↦
          M * (|t - (x : ℝ)| ^ α + 2 * |(x : ℝ) - (x₀ : ℝ)| ^ α)) (x : ℝ) :=
        patelOpEval_mono hx0 hβ0 hβ1.le hs_sub hs_rhs hpt
    _ = M * (patelOpEval β n (fun t ↦ |t - (x : ℝ)| ^ α) (x : ℝ) +
          2 * |(x : ℝ) - (x₀ : ℝ)| ^ α) := by
        rw [patelOpEval_smul (f := fun t : ℝ ↦ |t - (x : ℝ)| ^ α + 2 * |(x : ℝ) - (x₀ : ℝ)| ^ α),
          patelOpEval_add (f := fun t : ℝ ↦ |t - (x : ℝ)| ^ α)
            (g := fun _ : ℝ ↦ 2 * |(x : ℝ) - (x₀ : ℝ)| ^ α) hs_α hs_d,
          show (fun _ : ℝ ↦ 2 * |(x : ℝ) - (x₀ : ℝ)| ^ α) =
            (fun _ : ℝ ↦ (2 * |(x : ℝ) - (x₀ : ℝ)| ^ α) * 1) by ext; ring,
          patelOpEval_smul (f := fun _ : ℝ ↦ (1 : ℝ)),
          patelOpEval_one n hx0 hβ0 hβ1, mul_one]
    _ ≤ M * (((1 + (2 + (n : ℝ)) * β ^ 2) / ((n : ℝ) * (1 - β) ^ 4) *
            ((x : ℝ) * (1 + (x : ℝ)) + 1 / (n : ℝ))) ^ (α / 2) +
          2 * |(x : ℝ) - (x₀ : ℝ)| ^ α) :=
        mul_le_mul_of_nonneg_left (add_le_add (hmom.trans hmom_pow) le_rfl) hM

end Papers.arxiv_1904_08635

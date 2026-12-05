module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjali Jaiswal, D. Bahuguna, "Study of
   fractional evolution equations involving Hilfer fractional derivative of order $1<\gamma<2$
   and type $0 \leq \delta \leq 1$", arXiv:1907.11470, https://arxiv.org/abs/1907.11470.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Papers.arxiv_1907_11470.Defs

import PaperLib.Analysis.Convolution.Titchmarsh.InitialZero
import PaperLib.Analysis.FractionalCalculus.PrabhakarOperator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Scalar Linear Hilfer Fractional Differential Equations

Mittag-Leffler solution representation and regularity theory for $D_0^{\gamma, \delta} \omega(t) =
c \omega(t) + \eta(t)$ ($1 < \gamma < 2$, $0 \leq \delta \leq 1$) with initial conditions
$(g_{(1 - \delta)(2 - \gamma)} * \omega)(0) = x$ and $(g_{(1 - \delta)(2 - \gamma)} * \omega)'(0) =
y$, formalizing Section 3 of `arXiv:1907.11470` (Anjali Jaiswal and D. Bahuguna, *Study of
fractional evolution equations involving Hilfer fractional derivative of order $1 < \gamma < 2$ and
type $0 \leq \delta \leq 1$*) under standard Lean axioms.

## Main declarations and source correspondence

- `scalarHomogeneousSol`, `scalarInhomogeneousSol`, `scalarLinearSol`
  (Eqs. (3.1)–(3.2), lines 189–195 of `main.tex`).
- `riemannLiouvilleIntegral_mittagLeffler_kernel`, `hilferCompanionIntegral_scalarHomogeneousSol`,
  `hilferDerivTwo_scalarHomogeneousSol`, `hilferCompanionIntegral_scalarInhomogeneousSol`,
  `deriv_hilferCompanionIntegral_scalarInhomogeneousSol`, `mittagLeffler_duhamel_recurrence`,
  `isScalarHilferSolution_scalarLinearSol`, `hilferDerivTwo_scalarLinearSol_Ioc`,
  `hilferDerivTwo_scalarLinearSol_Ioc_of_pos_type` (Lemma 1, lines 197–242, Eq. (3.3);
  $f \in C^1([0, T], \mathbb{R})$ on line 198, $f'$ on lines 215–216, and
  $\eta(\omega)$ on lines 221–226 are typographical slips for $\eta \in C^1([0, T], \mathbb{R})$,
  $\eta'$, and $\eta(u)$).
- `isScalarHilferCaratheodorySolution_scalarLinearSol`,
  `isScalarHilferSolution_scalarLinearSol_of_continuousOn` (Lemma 2, lines 243–270, Eq. (3.4)).
-/

@[expose] public section

namespace Papers.arxiv_1907_11470

open Filter MeasureTheory Set
open scoped Topology

section SolutionFormulas

/-- Homogeneous Mittag-Leffler trajectory for $t > 0$ (extended by $0$ for $t \le 0$). -/
noncomputable def scalarHomogeneousSol (γ δ c x y t : ℝ) : ℝ := if 0 < t then
    t ^ (γ + δ * (2 - γ) - 2) * Real.mittagLeffler γ (γ + δ * (2 - γ) - 1) (c * t ^ γ) * x +
      t ^ (γ + δ * (2 - γ) - 1) * Real.mittagLeffler γ (γ + δ * (2 - γ)) (c * t ^ γ) * y else 0
/-- Inhomogeneous Duhamel Mittag-Leffler trajectory for $t > 0$ (extended by $0$ for $t \le 0$). -/
noncomputable def scalarInhomogeneousSol (γ c : ℝ) (η : ℝ → ℝ) (t : ℝ) : ℝ := if 0 < t then
    ∫ s in (0 : ℝ)..t, (t - s) ^ (γ - 1) * Real.mittagLeffler γ γ (c * (t - s) ^ γ) * η s else 0
/-- Full Mittag-Leffler trajectory $\omega(t) = \omega_1(t) + \omega_2(t)$. -/
noncomputable def scalarLinearSol (γ δ c x y : ℝ) (η : ℝ → ℝ) (t : ℝ) : ℝ :=
  scalarHomogeneousSol γ δ c x y t + scalarInhomogeneousSol γ c η t

lemma scalarHomogeneousSol_def (γ δ c x y t : ℝ) : scalarHomogeneousSol γ δ c x y t = if 0 < t then
    t ^ (γ + δ * (2 - γ) - 2) * Real.mittagLeffler γ (γ + δ * (2 - γ) - 1) (c * t ^ γ) * x +
      t ^ (γ + δ * (2 - γ) - 1) * Real.mittagLeffler γ (γ + δ * (2 - γ)) (c * t ^ γ) * y
    else 0 := rfl
lemma scalarInhomogeneousSol_def (γ c : ℝ) (η : ℝ → ℝ) (t : ℝ) : scalarInhomogeneousSol γ c η t =
    if 0 < t then ∫ s in (0 : ℝ)..t, (t - s) ^ (γ - 1) * Real.mittagLeffler γ γ (c * (t - s) ^ γ) *
      η s else 0 := rfl
lemma scalarLinearSol_def (γ δ c x y : ℝ) (η : ℝ → ℝ) (t : ℝ) : scalarLinearSol γ δ c x y η t =
    scalarHomogeneousSol γ δ c x y t + scalarInhomogeneousSol γ c η t := rfl

@[simp, grind =] theorem scalarHomogeneousSol_of_pos (γ δ c x y : ℝ) {t : ℝ} (ht : 0 < t) :
    scalarHomogeneousSol γ δ c x y t =
      t ^ (γ + δ * (2 - γ) - 2) * Real.mittagLeffler γ (γ + δ * (2 - γ) - 1) (c * t ^ γ) * x +
        t ^ (γ + δ * (2 - γ) - 1) * Real.mittagLeffler γ (γ + δ * (2 - γ)) (c * t ^ γ) * y := by
  rw [scalarHomogeneousSol_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)]
@[simp, grind =] theorem scalarHomogeneousSol_of_nonpos (γ δ c x y : ℝ) {t : ℝ} (ht : t ≤ 0) :
    scalarHomogeneousSol γ δ c x y t = 0 := by
  rw [scalarHomogeneousSol_def, ite_eq_right_iff.mpr fun h ↦ False.elim (ht.not_gt h)]
@[simp, grind =] theorem scalarInhomogeneousSol_of_pos (γ c : ℝ) (η : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    scalarInhomogeneousSol γ c η t =
      ∫ s in (0 : ℝ)..t, (t - s) ^ (γ - 1) * Real.mittagLeffler γ γ (c * (t - s) ^ γ) * η s := by
  rw [scalarInhomogeneousSol_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)]
@[simp, grind =] theorem scalarInhomogeneousSol_of_nonpos (γ c : ℝ) (η : ℝ → ℝ) {t : ℝ}
    (ht : t ≤ 0) : scalarInhomogeneousSol γ c η t = 0 := by
  rw [scalarInhomogeneousSol_def, ite_eq_right_iff.mpr fun h ↦ False.elim (ht.not_gt h)]
@[simp, grind =] theorem scalarLinearSol_of_pos (γ δ c x y : ℝ) (η : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    scalarLinearSol γ δ c x y η t =
      t ^ (γ + δ * (2 - γ) - 2) * Real.mittagLeffler γ (γ + δ * (2 - γ) - 1) (c * t ^ γ) * x +
        t ^ (γ + δ * (2 - γ) - 1) * Real.mittagLeffler γ (γ + δ * (2 - γ)) (c * t ^ γ) * y +
        ∫ s in (0 : ℝ)..t, (t - s) ^ (γ - 1) * Real.mittagLeffler γ γ (c * (t - s) ^ γ) * η s := by
  rw [scalarLinearSol_def, scalarHomogeneousSol_of_pos _ _ _ _ _ ht,
    scalarInhomogeneousSol_of_pos _ _ _ ht]
@[simp, grind =] theorem scalarLinearSol_of_nonpos (γ δ c x y : ℝ) (η : ℝ → ℝ) {t : ℝ}
    (ht : t ≤ 0) : scalarLinearSol γ δ c x y η t = 0 := by
  rw [scalarLinearSol_def, scalarHomogeneousSol_of_nonpos _ _ _ _ _ ht,
    scalarInhomogeneousSol_of_nonpos _ _ _ ht, add_zero]

end SolutionFormulas

section HomogeneousTheory

private noncomputable abbrev mlKernel (γ β c : ℝ) : ℝ → ℝ :=
  fun s ↦ if 0 < s then s ^ (β - 1) * Real.mittagLeffler γ β (c * s ^ γ) else 0
private noncomputable abbrev homComp (γ δ c x y : ℝ) : ℝ → ℝ :=
  hilferCompanionIntegral γ δ (scalarHomogeneousSol γ δ c x y)
private lemma prabhakarKernel_one (γ β c w : ℝ) :
    Real.prabhakarKernel γ β c 1 w = w ^ (β - 1) * Real.mittagLeffler γ β (c * w ^ γ) := by
  rw [Real.prabhakarKernel_def, Real.prabhakar_one_gamma]
private lemma memWeightedContinuousOn_mlKernel {γ c : ℝ} (hγ : 0 < γ) (β T : ℝ) :
    MemWeightedContinuousOn (1 - β) 0 T (mlKernel γ β c) :=
  ⟨fun s ↦ Real.mittagLeffler γ β (c * s ^ γ),
    (Real.contDiff_mittagLeffler hγ β).continuous.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hγ.le)), fun s hs ↦ by
      dsimp only [mlKernel]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hs.1), sub_zero,
        smul_eq_mul, ← mul_assoc, ← Real.rpow_add hs.1, show 1 - β + (β - 1) = 0 by ring,
        Real.rpow_zero, one_mul]⟩
/-- Power-weighted Mittag-Leffler kernels are Riemann–Liouville integrable. -/
theorem riemannLiouvilleIntegrable_mittagLeffler_kernel {α β γ c t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) : RiemannLiouvilleIntegrable α 0
      (fun s ↦ if 0 < s then s ^ (β - 1) * Real.mittagLeffler γ β (c * s ^ γ) else 0) t := by
  rcases le_or_gt t 0 with ht | ht
  · exact riemannLiouvilleIntegrable_of_le ht _
  · exact riemannLiouvilleIntegrable_of_memWeightedContinuousOn hα (by linarith)
      (memWeightedContinuousOn_mlKernel hγ β t) ⟨ht.le, le_rfl⟩
private lemma unitalRL_congr_Ioc {α t : ℝ} {f g : ℝ → ℝ} (ht : 0 < t) (hfg : EqOn f g (Ioc 0 t)) :
    unitalRiemannLiouvilleIntegral α 0 f t = unitalRiemannLiouvilleIntegral α 0 g t := by
  by_cases hα : α = 0
  · subst hα; simp [unitalRiemannLiouvilleIntegral_zero_order, hfg ⟨ht, le_rfl⟩]
  · rw [unitalRiemannLiouvilleIntegral_of_ne_zero hα, unitalRiemannLiouvilleIntegral_of_ne_zero hα]
    exact riemannLiouvilleIntegral_congr (hfg.mono Ioo_subset_Ioc_self)
private lemma unitalRL_add {α t : ℝ} {f g : ℝ → ℝ}
    (hf : α ≠ 0 → RiemannLiouvilleIntegrable α 0 f t)
    (hg : α ≠ 0 → RiemannLiouvilleIntegrable α 0 g t) : unitalRiemannLiouvilleIntegral α 0 (f + g) t
      = unitalRiemannLiouvilleIntegral α 0 f t + unitalRiemannLiouvilleIntegral α 0 g t := by
  by_cases hα : α = 0
  · subst hα; simp [unitalRiemannLiouvilleIntegral_zero_order]
  · rw [unitalRiemannLiouvilleIntegral_of_ne_zero hα, unitalRiemannLiouvilleIntegral_of_ne_zero hα,
      unitalRiemannLiouvilleIntegral_of_ne_zero hα]
    exact riemannLiouvilleIntegral_add (hf hα) (hg hα)
/-- Fractional integral identity for power-weighted Mittag-Leffler kernels on $(0, \infty)$. -/
theorem riemannLiouvilleIntegral_mittagLeffler_kernel {α β γ c t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (ht : 0 < t) : riemannLiouvilleIntegral α 0
      (fun s ↦ if 0 < s then s ^ (β - 1) * Real.mittagLeffler γ β (c * s ^ γ) else 0) t =
      t ^ (α + β - 1) * Real.mittagLeffler γ (α + β) (c * t ^ γ) := by
  have hp := prabhakarIntegral_prabhakarKernel_sub (ρ := γ) (μ := α) (ν := β) (ω := c)
    (γ := 0) (σ := 1) (a := 0) (x := t) hγ hα hβ ht
  rw [prabhakarIntegral_zero_gamma, zero_add, sub_zero, prabhakarKernel_one] at hp
  exact (riemannLiouvilleIntegral_congr fun s hs ↦ by
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hs.1), sub_zero, prabhakarKernel_one]).trans hp
/-- Unital fractional integral identity for power-weighted Mittag-Leffler kernels. -/
theorem unitalRiemannLiouvilleIntegral_mittagLeffler_kernel {α β γ c t : ℝ} (hα : 0 ≤ α)
    (hβ : 0 < β) (hγ : 0 < γ) (ht : 0 < t) : unitalRiemannLiouvilleIntegral α 0
      (fun s ↦ if 0 < s then s ^ (β - 1) * Real.mittagLeffler γ β (c * s ^ γ) else 0) t =
      t ^ (α + β - 1) * Real.mittagLeffler γ (α + β) (c * t ^ γ) := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · rw [unitalRiemannLiouvilleIntegral_zero_order, zero_add,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)]
  · rw [unitalRiemannLiouvilleIntegral_of_pos hα_pos]
    exact riemannLiouvilleIntegral_mittagLeffler_kernel hα_pos hβ hγ ht
private lemma unitalRL_mlKernel_comb {α β₁ β₂ γ c a b t : ℝ} (hα : 0 ≤ α) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hγ : 0 < γ) (ht : 0 < t) :
    unitalRiemannLiouvilleIntegral α 0 (a • mlKernel γ β₁ c + b • mlKernel γ β₂ c) t =
      a * (t ^ (α + β₁ - 1) * Real.mittagLeffler γ (α + β₁) (c * t ^ γ)) +
        b * (t ^ (α + β₂ - 1) * Real.mittagLeffler γ (α + β₂) (c * t ^ γ)) := by
  rw [unitalRL_add (fun hne ↦ (riemannLiouvilleIntegrable_mittagLeffler_kernel
      (hα.lt_of_ne' hne) hβ₁ hγ).smul a) (fun hne ↦
      (riemannLiouvilleIntegrable_mittagLeffler_kernel (hα.lt_of_ne' hne) hβ₂ hγ).smul b),
    unitalRiemannLiouvilleIntegral_const_smul, unitalRiemannLiouvilleIntegral_const_smul,
    unitalRiemannLiouvilleIntegral_mittagLeffler_kernel hα hβ₁ hγ ht,
    unitalRiemannLiouvilleIntegral_mittagLeffler_kernel hα hβ₂ hγ ht, smul_eq_mul, smul_eq_mul]
private lemma scalarHomogeneousSol_eq_mlKernel_comb (γ δ c x y : ℝ) :
    scalarHomogeneousSol γ δ c x y =
      x • mlKernel γ (γ + δ * (2 - γ) - 1) c + y • mlKernel γ (γ + δ * (2 - γ)) c := by
  ext s; by_cases hs : 0 < s
  · simp only [Pi.add_apply, Pi.smul_apply, scalarHomogeneousSol_of_pos _ _ _ _ _ hs, mlKernel,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hs), smul_eq_mul]
    rw [show γ + δ * (2 - γ) - 1 - 1 = γ + δ * (2 - γ) - 2 by ring]; ring
  · simp [scalarHomogeneousSol_of_nonpos _ _ _ _ _ (not_lt.mp hs), mlKernel, hs]
/-- Companion fractional integral of `scalarHomogeneousSol` on $(0, \infty)$. -/
theorem hilferCompanionIntegral_scalarHomogeneousSol {γ δ c x y t : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (ht : 0 < t) :
    hilferCompanionIntegral γ δ (scalarHomogeneousSol γ δ c x y) t =
      Real.mittagLeffler γ 1 (c * t ^ γ) * x + t * Real.mittagLeffler γ 2 (c * t ^ γ) * y := by
  have hα₀ : 0 ≤ (1 - δ) * (2 - γ) := hilferCompExp_nonneg hγ₂ hδ₁
  have hβ₁ : 0 < γ + δ * (2 - γ) - 1 := hilferSinExp_pos hγ₁ hγ₂ hδ₀
  have hβ₂ : 0 < γ + δ * (2 - γ) := zero_lt_one.trans (hilferParamTwo_gt_one hγ₁ hγ₂ hδ₀)
  rw [hilferCompanionIntegral_def, scalarHomogeneousSol_eq_mlKernel_comb,
    unitalRL_mlKernel_comb hα₀ hβ₁ hβ₂ (zero_lt_one.trans hγ₁) ht,
    show (1 - δ) * (2 - γ) + (γ + δ * (2 - γ) - 1) = 1 by ring,
    show (1 - δ) * (2 - γ) + (γ + δ * (2 - γ)) = 2 by ring, sub_self, Real.rpow_zero, one_mul,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]; ring
private lemma hasDerivAt_rpow_ml {γ : ℝ} (hγ : 0 < γ) (β c : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ s ^ (β - 1) * Real.mittagLeffler γ β (c * s ^ γ))
      (t ^ (β - 2) * Real.mittagLeffler γ (β - 1) (c * t ^ γ)) t := by
  refine ((Real.hasDerivAt_rpow_mul_prabhakar hγ β 1 c ht).congr_of_eventuallyEq ?_).congr_deriv
    (by rw [Real.prabhakar_one_gamma])
  filter_upwards [isOpen_Ioi.mem_nhds ht] with _ _; rw [Real.prabhakar_one_gamma]
private lemma hasDerivAt_mlOne {γ : ℝ} (hγ : 0 < γ) (c a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ Real.mittagLeffler γ 1 (c * s ^ γ) * a)
      (c * (t ^ (γ - 1) * Real.mittagLeffler γ γ (c * t ^ γ)) * a) t := by
  simpa [Real.mittagLefflerOne_def, mul_assoc] using
    (Real.hasDerivAt_mittagLefflerOne_mul_rpow hγ c ht).mul_const a
/-- Derivative of the homogeneous companion integral on $(0, \infty)$. -/
theorem hasDerivAt_hilferCompanionIntegral_scalarHomogeneousSol {γ δ c x y t : ℝ} (hγ₁ : 1 < γ)
    (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (ht : 0 < t) :
    HasDerivAt (hilferCompanionIntegral γ δ (scalarHomogeneousSol γ δ c x y))
      (c * t ^ (γ - 1) * Real.mittagLeffler γ γ (c * t ^ γ) * x +
        Real.mittagLeffler γ 1 (c * t ^ γ) * y) t := by
  have hγ₀ := zero_lt_one.trans hγ₁
  have hd₂ : HasDerivAt (fun s : ℝ ↦ s * Real.mittagLeffler γ 2 (c * s ^ γ) * y)
      (Real.mittagLeffler γ 1 (c * t ^ γ) * y) t :=
    (((hasDerivAt_rpow_ml hγ₀ 2 c ht).mul_const y).congr_of_eventuallyEq
      (eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun _ _ ↦ by
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one])).congr_deriv
      (by rw [sub_self, Real.rpow_zero, one_mul, show (2 : ℝ) - 1 = 1 by norm_num])
  exact (((hasDerivAt_mlOne hγ₀ c x ht).congr_deriv (by ring)).add hd₂).congr_of_eventuallyEq
    (eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun _ hs ↦
      hilferCompanionIntegral_scalarHomogeneousSol (c := c) (x := x) (y := y) hγ₁ hγ₂ hδ₀ hδ₁ hs)
/-- Pointwise derivative of `hilferCompanionIntegral γ δ (scalarHomogeneousSol γ δ c x y)`. -/
theorem deriv_hilferCompanionIntegral_scalarHomogeneousSol {γ δ c x y t : ℝ} (hγ₁ : 1 < γ)
    (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (ht : 0 < t) :
    deriv (hilferCompanionIntegral γ δ (scalarHomogeneousSol γ δ c x y)) t =
      c * t ^ (γ - 1) * Real.mittagLeffler γ γ (c * t ^ γ) * x +
        Real.mittagLeffler γ 1 (c * t ^ γ) * y :=
  (hasDerivAt_hilferCompanionIntegral_scalarHomogeneousSol hγ₁ hγ₂ hδ₀ hδ₁ ht).deriv
private lemma hasDerivAt_deriv_hom {γ δ c x y t : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1) (ht : 0 < t) : HasDerivAt (deriv (homComp γ δ c x y))
      (c * (t ^ (γ - 2) * Real.mittagLeffler γ (γ - 1) (c * t ^ γ)) * x +
        c * (t ^ (γ - 1) * Real.mittagLeffler γ γ (c * t ^ γ)) * y) t := by
  have hγ₀ := zero_lt_one.trans hγ₁
  have hd₁ : HasDerivAt (fun s : ℝ ↦ c * s ^ (γ - 1) * Real.mittagLeffler γ γ (c * s ^ γ) * x)
      (c * (t ^ (γ - 2) * Real.mittagLeffler γ (γ - 1) (c * t ^ γ)) * x) t := by
    simpa [mul_assoc] using ((hasDerivAt_rpow_ml hγ₀ γ c ht).const_mul c).mul_const x
  exact (hd₁.add (hasDerivAt_mlOne hγ₀ c y ht)).congr_of_eventuallyEq (eventuallyEq_of_mem
    (isOpen_Ioi.mem_nhds ht) fun _ hs ↦ deriv_hilferCompanionIntegral_scalarHomogeneousSol
      (c := c) (x := x) (y := y) hγ₁ hγ₂ hδ₀ hδ₁ hs)
/-- Smoothness $C^2((0, \infty))$ of the companion integral of `scalarHomogeneousSol`. -/
theorem contDiffOn_hilferCompanionIntegral_scalarHomogeneousSol {γ δ c x y : ℝ} (hγ₁ : 1 < γ)
    (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    ContDiffOn ℝ 2 (hilferCompanionIntegral γ δ (scalarHomogeneousSol γ δ c x y)) (Ioi 0) := by
  have hγ₀ := zero_lt_one.trans hγ₁
  have hrpow : ContDiffOn ℝ 2 (fun t : ℝ ↦ t ^ γ) (Ioi 0) := fun _ ht ↦
    (Real.contDiffAt_rpow_const_of_ne (mem_Ioi.mp ht).ne').contDiffWithinAt
  exact (((((Real.contDiff_mittagLeffler hγ₀ 1).of_le (by simp)).comp_contDiffOn
    (contDiffOn_const.mul hrpow)).mul contDiffOn_const).add ((contDiffOn_id.mul
      (((Real.contDiff_mittagLeffler hγ₀ 2).of_le (by simp)).comp_contDiffOn
        (contDiffOn_const.mul hrpow))).mul contDiffOn_const)).congr fun _ ht ↦
    hilferCompanionIntegral_scalarHomogeneousSol hγ₁ hγ₂ hδ₀ hδ₁ ht
private lemma eqOn_hom_d2_mlKernel {γ δ c x y : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1) : EqOn (iteratedDeriv 2 (homComp γ δ c x y))
      ((c * x) • mlKernel γ (γ - 1) c + (c * y) • mlKernel γ γ c) (Ioi 0) := fun s hs ↦ by
  rw [iteratedDeriv_succ, iteratedDeriv_one, (hasDerivAt_deriv_hom hγ₁ hγ₂ hδ₀ hδ₁ hs).deriv]
  simp only [Pi.add_apply, Pi.smul_apply, mlKernel, mem_Ioi.mp hs, ↓reduceIte, smul_eq_mul]
  rw [show γ - 1 - 1 = γ - 2 by ring]; ring
private lemma rlIntegrable_hom_d2 {γ δ c x y t : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1) (hα : 0 < δ * (2 - γ)) :
    RiemannLiouvilleIntegrable (δ * (2 - γ)) 0 (iteratedDeriv 2 (homComp γ δ c x y)) t := by
  have hγ₀ := zero_lt_one.trans hγ₁
  exact riemannLiouvilleIntegrable_iff.mpr (IntegrableOn.congr_fun
    (riemannLiouvilleIntegrable_iff.mp
      (((riemannLiouvilleIntegrable_mittagLeffler_kernel (c := c) hα (sub_pos.mpr hγ₁) hγ₀).smul
        (c * x)).add ((riemannLiouvilleIntegrable_mittagLeffler_kernel (c := c) hα hγ₀ hγ₀).smul
        (c * y)))) (fun _ hs ↦ by rw [← eqOn_hom_d2_mlKernel hγ₁ hγ₂ hδ₀ hδ₁ hs.1])
    measurableSet_Ioo)
/-- Homogeneous Hilfer fractional differential equation on $(0, \infty)$. -/
theorem hilferDerivTwo_scalarHomogeneousSol {γ δ c x y t : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (ht : 0 < t) :
    hilferDerivTwo γ δ (scalarHomogeneousSol γ δ c x y) t =
      c * scalarHomogeneousSol γ δ c x y t := by
  have hγ₀ := zero_lt_one.trans hγ₁; have hγm1 := sub_pos.mpr hγ₁
  have hα₀ : 0 ≤ δ * (2 - γ) := mul_nonneg hδ₀ (sub_pos.mpr hγ₂).le
  rw [hilferDerivTwo_apply, unitalRL_congr_Ioc ht ((eqOn_hom_d2_mlKernel hγ₁ hγ₂ hδ₀ hδ₁).mono
      Ioc_subset_Ioi_self), unitalRL_mlKernel_comb hα₀ hγm1 hγ₀ hγ₀ ht,
    scalarHomogeneousSol_of_pos _ _ _ _ _ ht, show δ * (2 - γ) + (γ - 1) - 1 = γ + δ * (2 - γ) - 2
      by ring, show δ * (2 - γ) + (γ - 1) = γ + δ * (2 - γ) - 1 by ring,
    show δ * (2 - γ) + γ - 1 = γ + δ * (2 - γ) - 1 by ring,
    show δ * (2 - γ) + γ = γ + δ * (2 - γ) by ring]; ring
private lemma continuousAt_ml_rpow {γ : ℝ} (hγ : 0 < γ) (β c : ℝ) :
    ContinuousAt (fun t : ℝ ↦ Real.mittagLeffler γ β (c * t ^ γ)) 0 :=
  (Real.contDiff_mittagLeffler hγ β).continuous.continuousAt.comp
    (continuousAt_const.mul (Real.continuousAt_rpow_const 0 γ (Or.inr hγ.le)))
/-- Right-hand initial limit of `hilferCompanionIntegral γ δ (scalarHomogeneousSol γ δ c x y)`. -/
theorem tendsto_hilferCompanionIntegral_scalarHomogeneousSol {γ δ c x y : ℝ} (hγ₁ : 1 < γ)
    (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    Tendsto (hilferCompanionIntegral γ δ (scalarHomogeneousSol γ δ c x y)) (𝓝[>] 0) (𝓝 x) := by
  have hγ₀ := zero_lt_one.trans hγ₁
  let f := fun t : ℝ ↦ Real.mittagLeffler γ 1 (c * t ^ γ) * x +
    t * Real.mittagLeffler γ 2 (c * t ^ γ) * y
  have hf : ContinuousAt f 0 := (((continuousAt_ml_rpow hγ₀ 1 c).mul continuousAt_const).add
    ((continuousAt_id.mul (continuousAt_ml_rpow hγ₀ 2 c)).mul continuousAt_const))
  have h0 : f 0 = x := by simp [f, Real.zero_rpow hγ₀.ne']
  exact (h0 ▸ hf.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (eventuallyEq_of_mem self_mem_nhdsWithin fun _ ht ↦
      (hilferCompanionIntegral_scalarHomogeneousSol hγ₁ hγ₂ hδ₀ hδ₁ ht).symm)
/-- Right-hand derivative initial limit of `scalarHomogeneousSol`. -/
theorem tendsto_deriv_hilferCompanionIntegral_scalarHomogeneousSol {γ δ c x y : ℝ} (hγ₁ : 1 < γ)
    (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    Tendsto (deriv (hilferCompanionIntegral γ δ (scalarHomogeneousSol γ δ c x y)))
      (𝓝[>] 0) (𝓝 y) := by
  have hγ₀ := zero_lt_one.trans hγ₁; have hγm1 := sub_pos.mpr hγ₁
  let f := fun t : ℝ ↦ c * t ^ (γ - 1) * Real.mittagLeffler γ γ (c * t ^ γ) * x +
    Real.mittagLeffler γ 1 (c * t ^ γ) * y
  have hf : ContinuousAt f 0 :=
    ((((continuousAt_const.mul (Real.continuousAt_rpow_const 0 (γ - 1) (Or.inr hγm1.le))).mul
      (continuousAt_ml_rpow hγ₀ γ c)).mul continuousAt_const).add
      ((continuousAt_ml_rpow hγ₀ 1 c).mul continuousAt_const))
  have h0 : f 0 = y := by simp [f, Real.zero_rpow hγm1.ne', Real.zero_rpow hγ₀.ne']
  exact (h0 ▸ hf.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (eventuallyEq_of_mem self_mem_nhdsWithin fun _ ht ↦
      (deriv_hilferCompanionIntegral_scalarHomogeneousSol hγ₁ hγ₂ hδ₀ hδ₁ ht).symm)
/-- `scalarHomogeneousSol` solves the homogeneous scalar linear Hilfer problem on $(0, T)$. -/
theorem isScalarHilferSolution_scalarHomogeneousSol {γ δ c T x y : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    IsScalarHilferSolution γ δ c T x y (fun _ ↦ 0) (scalarHomogeneousSol γ δ c x y) :=
  ⟨(contDiffOn_hilferCompanionIntegral_scalarHomogeneousSol hγ₁ hγ₂ hδ₀ hδ₁).mono
      Ioo_subset_Ioi_self,
    fun _ ht ↦ (hilferDerivTwo_scalarHomogeneousSol hγ₁ hγ₂ hδ₀ hδ₁ ht.1).trans (add_zero _).symm,
    tendsto_hilferCompanionIntegral_scalarHomogeneousSol hγ₁ hγ₂ hδ₀ hδ₁,
    tendsto_deriv_hilferCompanionIntegral_scalarHomogeneousSol hγ₁ hγ₂ hδ₀ hδ₁⟩

end HomogeneousTheory

section InhomogeneousCalculus

private noncomputable abbrev mlInt (γ β c : ℝ) (g : ℝ → ℝ) : ℝ → ℝ := prabhakarIntegral γ β c 1 0 g
private lemma mlInt_eq_intervalIntegral {γ β c t : ℝ} (ht : 0 ≤ t) (g : ℝ → ℝ) :
    mlInt γ β c g t = ∫ s in (0 : ℝ)..t,
      (t - s) ^ (β - 1) * Real.mittagLeffler γ β (c * (t - s) ^ γ) * g s :=
  (prabhakarIntegral_eq_intervalIntegral ht g).trans
    (intervalIntegral.integral_congr fun _ _ ↦ by rw [smul_eq_mul, prabhakarKernel_one])
private lemma scalarInhomogeneousSol_eq_mlInt (γ c : ℝ) (η : ℝ → ℝ) :
    scalarInhomogeneousSol γ c η = mlInt γ γ c η := by
  ext t; rcases le_or_gt t 0 with ht | ht
  · exact (scalarInhomogeneousSol_of_nonpos _ _ _ ht).trans (prabhakarIntegral_of_le ht η).symm
  · exact (scalarInhomogeneousSol_of_pos _ _ _ ht).trans (mlInt_eq_intervalIntegral ht.le η).symm
private lemma unitalRL_mlInt {α β γ t : ℝ} (c : ℝ) {g : ℝ → ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hγ : 0 < γ) (hαβ : 1 ≤ α + β) (ht : 0 ≤ t) (hg : IntegrableOn g (Ioc 0 t)) :
    unitalRiemannLiouvilleIntegral α 0 (mlInt γ β c g) t = mlInt γ (α + β) c g t := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · rw [unitalRiemannLiouvilleIntegral_zero_order, zero_add]
  · rw [unitalRiemannLiouvilleIntegral_of_pos hα_pos, ← prabhakarIntegral_zero_gamma γ α c 0,
      prabhakarIntegral_prabhakarIntegral_of_intervalIntegrable hγ hα_pos hβ hαβ
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hg) ⟨ht, le_rfl⟩, zero_add]
private lemma mlInt_unitalRL {α β γ t : ℝ} (c : ℝ) {g : ℝ → ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hγ : 0 < γ) (hαβ : 1 ≤ α + β) (ht : 0 ≤ t) (hg : IntegrableOn g (Ioc 0 t)) :
    mlInt γ β c (unitalRiemannLiouvilleIntegral α 0 g) t = mlInt γ (α + β) c g t := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · rw [unitalRiemannLiouvilleIntegral_zero_order_fun, zero_add]
  · refine (prabhakarIntegral_congr fun s _ ↦ (unitalRiemannLiouvilleIntegral_of_pos hα_pos 0 g
      s).trans (prabhakarIntegral_zero_gamma γ α c 0 g s).symm).trans ?_
    rw [mlInt, prabhakarIntegral_prabhakarIntegral_of_intervalIntegrable hγ hβ hα_pos (by linarith)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hg) ⟨ht, le_rfl⟩, add_zero,
      add_comm β α]
private lemma intervalIntegral_mlInt {β γ c t : ℝ} {g : ℝ → ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (ht : 0 ≤ t) (hg : IntegrableOn g (Ioc 0 t)) :
    (∫ τ in (0 : ℝ)..t, mlInt γ β c g τ) = mlInt γ (β + 1) c g t := by
  have hp := unitalRL_mlInt c zero_le_one hβ hγ (by linarith) ht hg
  rwa [unitalRiemannLiouvilleIntegral_of_pos zero_lt_one, riemannLiouvilleIntegral_one,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht, add_comm 1 β] at hp
private lemma continuousOn_mlInt_of_gt_one {β γ c T : ℝ} {g : ℝ → ℝ} (hβ : 1 < β) (hγ : 0 < γ)
    (hg : IntegrableOn g (Ioc 0 T)) : ContinuousOn (mlInt γ β c g) (Icc 0 T) := by
  rcases lt_trichotomy T 0 with hT | rfl | hT
  · simp [Icc_eq_empty hT.not_ge]
  · simp [continuousOn_singleton]
  · let k := Real.prabhakarKernel γ β c 1
    obtain ⟨hk_int, _, _, hk_bdd⟩ := integrable_and_bdd_indicator_Ioo_of_continuousOn
      ((Real.continuousOn_prabhakarKernel_Ici hγ hβ.le c 1).mono
        (Icc_subset_Ici_self : Icc 0 T ⊆ Ici 0))
    have hg_int := (integrable_indicator_iff measurableSet_Ioo).mpr
      (hg.mono_set Ioo_subset_Ioc_self)
    refine (continuous_convolution_mul_of_integrable_of_bdd hg_int hk_int.aestronglyMeasurable
      hk_bdd).continuousOn.congr fun t ht ↦ (prabhakarIntegral_eq_intervalIntegral ht.1 g).trans ?_
    rw [← posConvolution_mul_eq_convolution_indicator_Ioo g k ht.1 ht.2,
      posConvolution_mul_eq_intervalIntegral_of_nonneg g k ht.1]
    exact intervalIntegral.integral_congr fun _ _ ↦ by rw [smul_eq_mul, mul_comm]
private lemma integrableOn_and_ae_rlIntegrable_unitalRL {α T : ℝ} {φ : ℝ → ℝ} (hα : 0 ≤ α)
    (hT : 0 < T) (hφ : IntegrableOn φ (Ioc 0 T)) :
    IntegrableOn (unitalRiemannLiouvilleIntegral α 0 φ) (Ioc 0 T) ∧
    (α ≠ 0 → ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), RiemannLiouvilleIntegrable α 0 φ t) := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · exact ⟨by rwa [unitalRiemannLiouvilleIntegral_zero_order_fun], fun h ↦ False.elim (h rfl)⟩
  · have hrl_int := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
      (intervalIntegrable_prabhakarIntegral_of_intervalIntegrable (ρ := 1) (ω := 0) (γ := 0)
        zero_lt_one hα_pos hT.le ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
        hφ))).congr_fun (fun s _ ↦ (prabhakarIntegral_zero_gamma 1 α 0 0 φ s).trans
        (unitalRiemannLiouvilleIntegral_of_pos hα_pos 0 φ s).symm) measurableSet_Ioc
    have hk_int : Integrable ((Ioo 0 T).indicator fun w : ℝ ↦ w ^ (α - 1) / Real.Gamma α) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp
          ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T)
            (by linarith : -1 < α - 1)).div_const _))
    refine ⟨hrl_int, fun _ ↦ ?_⟩
    filter_upwards [ae_restrict_of_ae (s := Ioo 0 T) (((integrable_indicator_iff
      measurableSet_Ioo).mpr (hφ.mono_set Ioo_subset_Ioc_self)).ae_convolution_exists
      (ContinuousLinearMap.mul ℝ ℝ) hk_int), ae_restrict_mem measurableSet_Ioo] with t ht_c ht
    refine riemannLiouvilleIntegrable_iff.mpr (ht_c.integrableOn.congr_fun (fun s hs ↦ ?_)
      measurableSet_Ioo); dsimp only [ContinuousLinearMap.mul_apply']
    rw [indicator_of_mem (⟨hs.1, hs.2.trans ht.2⟩ : s ∈ Ioo 0 T),
      indicator_of_mem (⟨sub_pos.mpr hs.2, (sub_lt_self t hs.1).trans ht.2⟩ : t - s ∈ Ioo 0 T),
      smul_eq_mul, mul_comm]
/-- Parameter-shift decomposition of the first-derivative Mittag-Leffler Duhamel integral. -/
theorem mittagLeffler_duhamel_recurrence {γ δ c t : ℝ} {η : ℝ → ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
    (hδ₁ : δ ≤ 1) (ht : 0 < t) (hη : IntegrableOn η (Ioc 0 t))
    (hη_rl : RiemannLiouvilleIntegrable (1 - δ * (2 - γ)) 0 η t) :
    (∫ s in (0 : ℝ)..t, (t - s) ^ (-δ * (2 - γ)) *
        Real.mittagLeffler γ (1 - δ * (2 - γ)) (c * (t - s) ^ γ) * η s) =
      c * (∫ s in (0 : ℝ)..t, (t - s) ^ (γ - δ * (2 - γ)) *
        Real.mittagLeffler γ (γ - δ * (2 - γ) + 1) (c * (t - s) ^ γ) * η s) +
      riemannLiouvilleIntegral (1 - δ * (2 - γ)) 0 η t := by
  have hγ₀ := zero_lt_one.trans hγ₁; have h1δ := one_sub_mul_two_sub_pos hγ₁ hγ₂ hδ₁
  have hshift := IntegrableOn.congr_fun ((integrableOn_prabhakarKernel_smul (ρ := γ)
    (μ := γ - δ * (2 - γ) + 1) (ω := c) (γ := 1) hγ₀ (by linarith) ht.le
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr hη)).const_mul c)
    (fun _ _ ↦ by rw [smul_eq_mul, prabhakarKernel_one, add_sub_cancel_right]) measurableSet_Ioo
  rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul,
    riemannLiouvilleIntegral_def, ← integral_add hshift (riemannLiouvilleIntegrable_iff.mp hη_rl)]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hm := Real.mul_mittagLeffler_add_left hγ₀ (1 - δ * (2 - γ)) (c * (t - s) ^ γ)
  rw [show γ + (1 - δ * (2 - γ)) = γ - δ * (2 - γ) + 1 by ring] at hm
  rw [smul_eq_mul, show 1 - δ * (2 - γ) - 1 = -δ * (2 - γ) by ring, div_eq_mul_inv,
    show (Real.Gamma (1 - δ * (2 - γ)))⁻¹ = Real.mittagLeffler γ (1 - δ * (2 - γ)) (c * (t - s) ^ γ)
      - c * (t - s) ^ γ * Real.mittagLeffler γ (γ - δ * (2 - γ) + 1) (c * (t - s) ^ γ) by
      linarith [hm], show (t - s) ^ (γ - δ * (2 - γ)) = (t - s) ^ (-δ * (2 - γ)) * (t - s) ^ γ by
      rw [← Real.rpow_add (sub_pos.mpr hs.2)]; congr 1; ring]; ring
private lemma mlInt_one_sub_eq {γ δ c t : ℝ} {η : ℝ → ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₁ : δ ≤ 1)
    (ht : 0 < t) (hη : IntegrableOn η (Ioc 0 t))
    (hη_rl : RiemannLiouvilleIntegrable (1 - δ * (2 - γ)) 0 η t) :
    mlInt γ (1 - δ * (2 - γ)) c η t = c * mlInt γ (γ - δ * (2 - γ) + 1) c η t +
      riemannLiouvilleIntegral (1 - δ * (2 - γ)) 0 η t := by
  rw [mlInt_eq_intervalIntegral ht.le, mlInt_eq_intervalIntegral ht.le]
  refine (intervalIntegral.integral_congr fun _ _ ↦ ?_).trans
    ((mittagLeffler_duhamel_recurrence (c := c) hγ₁ hγ₂ hδ₁ ht hη hη_rl).trans ?_)
  · rw [show 1 - δ * (2 - γ) - 1 = -δ * (2 - γ) by ring]
  · congr 2; exact intervalIntegral.integral_congr fun _ _ ↦ by rw [add_sub_cancel_right]
private lemma hasDerivAt_prim_Icc {T t : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T))
    (ht : t ∈ Ioo 0 T) : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, g s) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((hg.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hg.continuousAt (Icc_mem_nhds ht.1 ht.2))
private lemma hilferCompanionIntegral_inhomogeneous_eq_primitive {γ δ c T t : ℝ} {η : ℝ → ℝ}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₁ : δ ≤ 1) (hη : IntegrableOn η (Ioc 0 T)) (ht : t ∈ Ioc 0 T) :
    hilferCompanionIntegral γ δ (scalarInhomogeneousSol γ c η) t =
      ∫ τ in (0 : ℝ)..t, mlInt γ (1 - δ * (2 - γ)) c η τ := by
  have hγ₀ := zero_lt_one.trans hγ₁; have hm := hη.mono_set (Ioc_subset_Ioc_right ht.2)
  have hα₀ : 0 ≤ (1 - δ) * (2 - γ) := hilferCompExp_nonneg hγ₂ hδ₁
  rw [hilferCompanionIntegral_def, scalarInhomogeneousSol_eq_mlInt,
    unitalRL_mlInt c hα₀ hγ₀ hγ₀ (by linarith) ht.1.le hm,
    intervalIntegral_mlInt (one_sub_mul_two_sub_pos hγ₁ hγ₂ hδ₁) hγ₀ ht.1.le hm,
    show (1 - δ) * (2 - γ) + γ = 1 - δ * (2 - γ) + 1 by ring]
/-- Companion fractional integral of `scalarInhomogeneousSol` via Fubini's theorem. -/
theorem hilferCompanionIntegral_scalarInhomogeneousSol {γ δ c T t : ℝ} {η : ℝ → ℝ} (hγ₁ : 1 < γ)
    (hγ₂ : γ < 2) (hδ₁ : δ ≤ 1) (hη : IntegrableOn η (Ioc 0 T)) (ht : t ∈ Ioc 0 T) :
    hilferCompanionIntegral γ δ (scalarInhomogeneousSol γ c η) t =
      ∫ s in (0 : ℝ)..t, (t - s) ^ (1 - δ * (2 - γ)) *
        Real.mittagLeffler γ (2 - δ * (2 - γ)) (c * (t - s) ^ γ) * η s := by
  have hα₀ : 0 ≤ (1 - δ) * (2 - γ) := hilferCompExp_nonneg hγ₂ hδ₁
  have hγ₀ := zero_lt_one.trans hγ₁
  rw [hilferCompanionIntegral_def, scalarInhomogeneousSol_eq_mlInt,
    unitalRL_mlInt c hα₀ hγ₀ hγ₀ (by linarith) ht.1.le (hη.mono_set (Ioc_subset_Ioc_right ht.2)),
    show (1 - δ) * (2 - γ) + γ = 2 - δ * (2 - γ) by ring, mlInt_eq_intervalIntegral ht.1.le]
  exact intervalIntegral.integral_congr fun _ _ ↦ by
    rw [show 2 - δ * (2 - γ) - 1 = 1 - δ * (2 - γ) by ring]
/-- First derivative of the inhomogeneous companion integral on $(0, T)$. -/
theorem deriv_hilferCompanionIntegral_scalarInhomogeneousSol {γ δ c T t : ℝ} {η : ℝ → ℝ}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₁ : δ ≤ 1) (hη : ContinuousOn η (Icc 0 T)) (ht : t ∈ Ioo 0 T) :
    deriv (hilferCompanionIntegral γ δ (scalarInhomogeneousSol γ c η)) t =
      ∫ s in (0 : ℝ)..t, (t - s) ^ (-δ * (2 - γ)) *
        Real.mittagLeffler γ (1 - δ * (2 - γ)) (c * (t - s) ^ γ) * η s := by
  have hT := ht.1.trans ht.2
  have hη_int : IntegrableOn η (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (hη.intervalIntegrable_of_Icc hT.le)
  have hI_cont : ContinuousOn (mlInt γ (1 - δ * (2 - γ)) c η) (Icc 0 T) :=
    continuousOn_prabhakarIntegral (zero_lt_one.trans hγ₁)
      (one_sub_mul_two_sub_pos hγ₁ hγ₂ hδ₁) hT.le hη
  rw [((hasDerivAt_prim_Icc hI_cont ht).congr_of_eventuallyEq
    (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun _ hu ↦
      hilferCompanionIntegral_inhomogeneous_eq_primitive hγ₁ hγ₂ hδ₁ hη_int
        (Ioo_subset_Ioc_self hu))).deriv, mlInt_eq_intervalIntegral ht.1.le]
  exact intervalIntegral.integral_congr fun _ _ ↦ by
    rw [show 1 - δ * (2 - γ) - 1 = -δ * (2 - γ) by ring]

end InhomogeneousCalculus

section CaratheodoryAndClassical

private noncomputable abbrev linComp (γ δ c x y : ℝ) (η : ℝ → ℝ) : ℝ → ℝ :=
  hilferCompanionIntegral γ δ (scalarLinearSol γ δ c x y η)
private lemma continuousOn_prim {T : ℝ} {g : ℝ → ℝ} (hT : 0 ≤ T) (hg : IntegrableOn g (Ioc 0 T)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, g s) (Icc 0 T) := by
  simpa [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval'
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hg)
    (by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩)
private lemma contDiffOn_Ioo_of_deriv {n : ℕ} {T : ℝ} {f f' : ℝ → ℝ}
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt f (f' t) t) (hf' : ContDiffOn ℝ n f' (Ioo 0 T)) :
    ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f (Ioo 0 T) := by
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h,
    hf'.congr fun t ht ↦ (hd t ht).deriv⟩
private lemma abel_companion_props {γ δ c T x y : ℝ} {φ η : ℝ → ℝ}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hT : 0 < T)
    (hφ : IntegrableOn φ (Ioc 0 T))
    (hη : EqOn η (unitalRiemannLiouvilleIntegral (δ * (2 - γ)) 0 φ) (Ioc 0 T)) :
    ContDiffOn ℝ 1 (linComp γ δ c x y η) (Ioo 0 T) ∧
    Tendsto (linComp γ δ c x y η) (𝓝[>] 0) (𝓝 x) ∧
    Tendsto (deriv (linComp γ δ c x y η)) (𝓝[>] 0) (𝓝 y) ∧
    (∀ s ∈ Ioo 0 T, HasDerivAt (fun u ↦ ∫ r in (0 : ℝ)..u, φ r) (φ s) s →
      HasDerivAt (deriv (linComp γ δ c x y η))
        (iteratedDeriv 2 (homComp γ δ c x y) s + (c * mlInt γ γ c φ s + φ s)) s) ∧
    (∀ t ∈ Ioc 0 T, (δ * (2 - γ) ≠ 0 → RiemannLiouvilleIntegrable (δ * (2 - γ)) 0 φ t) →
      (δ * (2 - γ) = 0 → iteratedDeriv 2 (linComp γ δ c x y η) t =
        iteratedDeriv 2 (homComp γ δ c x y) t + (c * mlInt γ γ c φ t + φ t)) →
      (0 < δ * (2 - γ) → ∀ᵐ s ∂(volume.restrict (Ioo 0 t)),
        iteratedDeriv 2 (linComp γ δ c x y η) s =
          iteratedDeriv 2 (homComp γ δ c x y) s + (c * mlInt γ γ c φ s + φ s)) →
      hilferDerivTwo γ δ (scalarLinearSol γ δ c x y η) t =
        c * scalarLinearSol γ δ c x y η t + η t) := by
  let H₂ := hilferCompanionIntegral γ δ (scalarInhomogeneousSol γ c η)
  have hγ₀ := zero_lt_one.trans hγ₁; have h1δ := one_sub_mul_two_sub_pos hγ₁ hγ₂ hδ₁
  have hα₀ : 0 ≤ δ * (2 - γ) := mul_nonneg hδ₀ (sub_pos.mpr hγ₂).le
  have hcomp₀ : 0 ≤ (1 - δ) * (2 - γ) := hilferCompExp_nonneg hγ₂ hδ₁
  have hη_int := IntegrableOn.congr_fun
    (integrableOn_and_ae_rlIntegrable_unitalRL hα₀ hT hφ).1 hη.symm measurableSet_Ioc
  have hml_eq {β t : ℝ} (ht : t ∈ Ioc 0 T) : mlInt γ β c η t =
      mlInt γ β c (unitalRiemannLiouvilleIntegral (δ * (2 - γ)) 0 φ) t :=
    prabhakarIntegral_congr fun _ hs ↦ hη ⟨hs.1, hs.2.le.trans ht.2⟩
  let I : ℝ → ℝ := fun t ↦ c * mlInt γ (γ + 1) c φ t + ∫ s in (0 : ℝ)..t, φ s
  have hc_γ1 := continuousOn_mlInt_of_gt_one (by linarith : 1 < γ + 1) hγ₀ (c := c) hφ
  have hc_γ := continuousOn_mlInt_of_gt_one hγ₁ hγ₀ (c := c) hφ
  have hc_η := continuousOn_mlInt_of_gt_one hγ₁ hγ₀ (c := c) hη_int
  have hI_cont : ContinuousOn I (Icc 0 T) := (hc_γ1.const_smul c).add (continuousOn_prim hT.le hφ)
  have hH₂_prim (t : ℝ) (ht : t ∈ Ioc 0 T) : H₂ t = ∫ τ in (0 : ℝ)..t, I τ := by
    dsimp only [H₂]; rw [hilferCompanionIntegral_inhomogeneous_eq_primitive hγ₁ hγ₂ hδ₁ hη_int ht,
      intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    have hτT : τ ∈ Ioc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
    have hφτ := hφ.mono_set (Ioc_subset_Ioc_right hτT.2)
    have hv := mlInt_unitalRL c hα₀ h1δ hγ₀ (by linarith) hτ.1.le hφτ
    have hrec := mlInt_one_sub_eq (δ := 0) (c := c) hγ₁ hγ₂ zero_le_one hτ.1 hφτ
      (riemannLiouvilleIntegrable_iff.mpr (by simpa using hφτ.mono_set Ioo_subset_Ioc_self))
    simp only [zero_mul, sub_zero, riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hτ.1.le] at hrec
    rw [show δ * (2 - γ) + (1 - δ * (2 - γ)) = 1 by ring] at hv
    exact (hml_eq hτT).trans (hv.trans hrec)
  have hH₂_deriv (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt H₂ (I t) t :=
    (hasDerivAt_prim_Icc hI_cont ht).congr_of_eventuallyEq
      (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun u hu ↦ hH₂_prim u (Ioo_subset_Ioc_self hu))
  have hsum_Ioc : EqOn (linComp γ δ c x y η) (fun t ↦ homComp γ δ c x y t + H₂ t) (Ioc 0 T) :=
    fun t ht ↦ by
      dsimp only [linComp, homComp, H₂]
      rw [hilferCompanionIntegral_def, hilferCompanionIntegral_def, hilferCompanionIntegral_def,
        show scalarLinearSol γ δ c x y η =
          scalarHomogeneousSol γ δ c x y + scalarInhomogeneousSol γ c η from rfl]
      refine unitalRL_add (fun hne ↦ ?_) (fun hne ↦ scalarInhomogeneousSol_eq_mlInt γ c η ▸
        (hc_η.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable (hcomp₀.lt_of_ne' hne))
      rw [scalarHomogeneousSol_eq_mlKernel_comb]
      exact ((riemannLiouvilleIntegrable_mittagLeffler_kernel (hcomp₀.lt_of_ne' hne)
        (hilferSinExp_pos hγ₁ hγ₂ hδ₀) hγ₀).smul x).add
        ((riemannLiouvilleIntegrable_mittagLeffler_kernel (hcomp₀.lt_of_ne' hne)
          (zero_lt_one.trans (hilferParamTwo_gt_one hγ₁ hγ₂ hδ₀)) hγ₀).smul y)
  have hderiv_H (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (linComp γ δ c x y η) (deriv (homComp γ δ c x y) t + I t) t :=
    (((hasDerivAt_hilferCompanionIntegral_scalarHomogeneousSol hγ₁ hγ₂ hδ₀ hδ₁ ht.1).congr_deriv
      (deriv_hilferCompanionIntegral_scalarHomogeneousSol hγ₁ hγ₂ hδ₀ hδ₁ ht.1).symm).add
      (hH₂_deriv t ht)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun _ hu ↦ hsum_Ioc (Ioo_subset_Ioc_self hu))
  have hle_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 T] 0 :=
    nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hT) Ioc_subset_Icc_self)
  have hlim0_H₂ : Tendsto H₂ (𝓝[>] 0) (𝓝 0) := by
    have hp := continuousOn_prim hT.le ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
      (hI_cont.intervalIntegrable_of_Icc hT.le))
    exact (by simpa using (hp 0 ⟨le_rfl, hT.le⟩).mono_left hle_nhds :
      Tendsto (fun t ↦ ∫ τ in (0 : ℝ)..t, I τ) (𝓝[>] 0) (𝓝 0)).congr'
      (eventuallyEq_of_mem (Ioc_mem_nhdsGT hT) fun t ht ↦ (hH₂_prim t ht).symm)
  refine ⟨contDiffOn_Ioo_of_deriv (n := 0) hderiv_H (contDiffOn_zero.mpr ((ContinuousOn.add
      (fun _ (ht : _ ∈ Ioo 0 T) ↦
        (hasDerivAt_deriv_hom hγ₁ hγ₂ hδ₀ hδ₁ ht.1).continuousAt.continuousWithinAt)
      (hI_cont.mono Ioo_subset_Icc_self)))),
    (add_zero x ▸ (tendsto_hilferCompanionIntegral_scalarHomogeneousSol hγ₁ hγ₂ hδ₀ hδ₁).add
      hlim0_H₂).congr' (eventuallyEq_of_mem (Ioc_mem_nhdsGT hT) fun _ ht ↦ (hsum_Ioc ht).symm),
    (add_zero y ▸ (tendsto_deriv_hilferCompanionIntegral_scalarHomogeneousSol hγ₁ hγ₂ hδ₀ hδ₁).add
      (by simpa [I] using (hI_cont 0 ⟨le_rfl, hT.le⟩).mono_left hle_nhds)).congr'
      (eventuallyEq_of_mem (Ioo_mem_nhdsGT hT) fun t ht ↦ (hderiv_H t ht).deriv.symm),
    fun s hs hs_φ ↦ by
      have hd_hom := hasDerivAt_deriv_hom (c := c) (x := x) (y := y) hγ₁ hγ₂ hδ₀ hδ₁ hs.1
      have hG₁ := ((hasDerivAt_prim_Icc hc_γ hs).const_mul c).congr_of_eventuallyEq
        (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu ↦ congrArg (c * ·)
          (intervalIntegral_mlInt hγ₀ hγ₀ hu.1.le
            (hφ.mono_set (Ioc_subset_Ioc_right hu.2.le))).symm)
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd_hom.deriv]
      exact (hd_hom.add (hG₁.add hs_φ)).congr_of_eventuallyEq
        (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu ↦ (hderiv_H u hu).deriv),
    fun t ht hφ_rl h0_d2 hpos_d2 ↦ ?_⟩
  have hφt := hφ.mono_set (Ioc_subset_Ioc_right ht.2)
  have hml_rl : δ * (2 - γ) ≠ 0 → RiemannLiouvilleIntegrable (δ * (2 - γ)) 0 (mlInt γ γ c φ) t :=
    fun hne ↦ (hc_γ.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable
      (hα₀.lt_of_ne' hne)
  have hRL_inh : unitalRiemannLiouvilleIntegral (δ * (2 - γ)) 0 (c • mlInt γ γ c φ + φ) t =
      c * scalarInhomogeneousSol γ c η t + η t := by
    rw [unitalRL_add (fun hne ↦ (hml_rl hne).smul c) hφ_rl,
      unitalRiemannLiouvilleIntegral_const_smul, smul_eq_mul,
      unitalRL_mlInt c hα₀ hγ₀ hγ₀ (by linarith) ht.1.le hφt,
      ← mlInt_unitalRL c hα₀ hγ₀ hγ₀ (by linarith) ht.1.le hφt, ← hml_eq ht,
      ← scalarInhomogeneousSol_eq_mlInt, ← hη ht]
  have hcongr : unitalRiemannLiouvilleIntegral (δ * (2 - γ)) 0
      (iteratedDeriv 2 (linComp γ δ c x y η)) t = unitalRiemannLiouvilleIntegral (δ * (2 - γ)) 0
        (iteratedDeriv 2 (homComp γ δ c x y) + (c • mlInt γ γ c φ + φ)) t := by
    rcases hα₀.eq_or_lt with h0 | hpos
    · simp [← h0, unitalRiemannLiouvilleIntegral_zero_order, h0_d2 h0.symm]
    · rw [unitalRiemannLiouvilleIntegral_of_pos hpos, unitalRiemannLiouvilleIntegral_of_pos hpos,
        riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
      exact integral_congr_ae ((hpos_d2 hpos).mono fun _ hs ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [hs])
  rw [hilferDerivTwo_apply, hcongr, unitalRL_add
    (fun hne ↦ rlIntegrable_hom_d2 hγ₁ hγ₂ hδ₀ hδ₁ (hα₀.lt_of_ne' hne))
    (fun hne ↦ ((hml_rl hne).smul c).add (hφ_rl hne)), ← hilferDerivTwo_apply,
    hilferDerivTwo_scalarHomogeneousSol hγ₁ hγ₂ hδ₀ hδ₁ ht.1, hRL_inh, scalarLinearSol_def]; ring

/-- **Carathéodory scalar linear Hilfer solution theorem**: for $1 < \gamma < 2$,
$0 \le \delta \le 1$, $T > 0$, $\varphi \in L^1(0, T)$, and
$\eta = \widetilde{I}_{0^+}^{\delta(2 - \gamma)} \varphi$, `scalarLinearSol γ δ c x y η` is a
Carathéodory strong solution on $(0, T)$ with right-hand initial limits $x$ and $y$. -/
theorem isScalarHilferCaratheodorySolution_scalarLinearSol {γ δ c T x y : ℝ} {φ η : ℝ → ℝ}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hT : 0 < T)
    (hφ : IntegrableOn φ (Ioc 0 T)) (hη : η = unitalRiemannLiouvilleIntegral (δ * (2 - γ)) 0 φ) :
    IsScalarHilferCaratheodorySolution γ δ c T x y η (scalarLinearSol γ δ c x y η) := by
  obtain ⟨hc1, hlim0, hlim1, hd2_mk, hdeq⟩ := abel_companion_props (c := c) (x := x) (y := y)
    hγ₁ hγ₂ hδ₀ hδ₁ hT hφ (fun _ _ ↦ congrFun hη _)
  have hα₀ : 0 ≤ δ * (2 - γ) := mul_nonneg hδ₀ (sub_pos.mpr hγ₂).le
  have hae_d2 : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), HasDerivAt (deriv (linComp γ δ c x y η))
      (iteratedDeriv 2 (homComp γ δ c x y) s + (c * mlInt γ γ c φ s + φ s)) s := by
    filter_upwards [ae_restrict_of_ae (s := Ioo 0 T)
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hφ).ae_hasDerivAt_integral),
      ae_restrict_mem measurableSet_Ioo] with s hs hs_oo
    exact hd2_mk s hs_oo (hs (uIcc_of_le hT.le ▸ Ioo_subset_Icc_self hs_oo) 0 left_mem_uIcc)
  have hae_rl_all : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      δ * (2 - γ) ≠ 0 → RiemannLiouvilleIntegrable (δ * (2 - γ)) 0 φ t := by
    by_cases hne : δ * (2 - γ) = 0
    · exact Eventually.of_forall fun _ h ↦ False.elim (h hne)
    · exact ((integrableOn_and_ae_rlIntegrable_unitalRL hα₀ hT hφ).2 hne).mono fun _ ht _ ↦ ht
  refine ⟨hc1, ?_, hlim0, hlim1⟩
  filter_upwards [hae_d2, hae_rl_all, ae_restrict_mem measurableSet_Ioo] with t ht_d2 ht_rl ht
  refine ⟨ht_d2.differentiableAt, hdeq t (Ioo_subset_Ioc_self ht) ht_rl
    (fun _ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one, ht_d2.deriv]) fun _ ↦ ?_⟩
  filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl) hae_d2]
    with s hs; rw [iteratedDeriv_succ, iteratedDeriv_one, hs.deriv]

private lemma rlIntegrable_of_integrableOn_of_continuousOn_Ioo {α T t : ℝ} {φ : ℝ → ℝ}
    (hα : 0 < α) (hφ : IntegrableOn φ (Ioc 0 T)) (hφ_cont : ContinuousOn φ (Ioo 0 T))
    (ht : t ∈ Ioo 0 T) : RiemannLiouvilleIntegrable α 0 φ t := by
  let m : ℝ := t / 2; have hm0 : 0 < m := half_pos ht.1; have hmt : m < t := half_lt_self ht.1
  have hleft := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hm0.le).mpr
    (hφ.mono_set (Ioc_subset_Ioc_right (hmt.trans ht.2).le))).continuousOn_mul
    (g := fun s ↦ (t - s) ^ (α - 1) / Real.Gamma α) (by
      rw [uIcc_of_le hm0.le]; exact (((continuousOn_const (s := Icc 0 m)).sub
        continuousOn_id).rpow_const fun _ hs ↦
          Or.inl (sub_ne_zero.mpr (by dsimp; linarith [hs.2]))).div_const _)
  have hrpow : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (α - 1) / Real.Gamma α) volume m t := by
    simpa [sub_self] using (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - m)
      (by linarith : -1 < α - 1)).div_const (Real.Gamma α)).comp_sub_left t).symm
  exact riemannLiouvilleIntegrable_iff.mpr (IntegrableOn.congr_fun
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mp (hleft.trans
      (hrpow.mul_continuousOn (by rw [uIcc_of_le hmt.le]; exact hφ_cont.mono fun _ hs ↦
        ⟨hm0.trans_le hs.1, hs.2.trans_lt ht.2⟩)))) (fun _ _ ↦ rfl) measurableSet_Ioo)
private lemma isScalarHilferSolution_of_eqOn_abel {γ δ c T x y : ℝ} {φ η : ℝ → ℝ}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hT : 0 < T)
    (hφ : IntegrableOn φ (Ioc 0 T)) (hφ_cont : ContinuousOn φ (Ioo 0 T))
    (hη : EqOn η (unitalRiemannLiouvilleIntegral (δ * (2 - γ)) 0 φ) (Ioc 0 T)) :
    IsScalarHilferSolution γ δ c T x y η (scalarLinearSol γ δ c x y η) ∧
    (0 < δ → (∀ t ∈ Ioc 0 T, RiemannLiouvilleIntegrable (δ * (2 - γ)) 0 φ t) →
      ∀ t ∈ Ioc 0 T, hilferDerivTwo γ δ (scalarLinearSol γ δ c x y η) t =
        c * scalarLinearSol γ δ c x y η t + η t) := by
  obtain ⟨hc1, hlim0, hlim1, hd2_mk, hdeq⟩ :=
    abel_companion_props (c := c) (x := x) (y := y) hγ₁ hγ₂ hδ₀ hδ₁ hT hφ hη
  have hγ₀ := zero_lt_one.trans hγ₁
  have hα₀ : 0 ≤ δ * (2 - γ) := mul_nonneg hδ₀ (sub_pos.mpr hγ₂).le
  have hd2_all (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt (deriv (linComp γ δ c x y η))
      (iteratedDeriv 2 (homComp γ δ c x y) t + (c * mlInt γ γ c φ t + φ t)) t :=
    hd2_mk t ht (intervalIntegral.integral_hasDerivAt_right
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr
        (hφ.mono_set (Ioc_subset_Ioc_right ht.2.le)))
      (hφ_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hφ_cont.continuousAt (isOpen_Ioo.mem_nhds ht)))
  have hc_hom2 : ContinuousOn (iteratedDeriv 2 (homComp γ δ c x y)) (Ioo 0 T) :=
    (((contDiffOn_hilferCompanionIntegral_scalarHomogeneousSol hγ₁ hγ₂ hδ₀ hδ₁).mono
      Ioo_subset_Ioi_self).continuousOn_iteratedDerivWithin le_rfl isOpen_Ioo.uniqueDiffOn).congr
      fun _ hs ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo hs).symm
  have hc2 : ContDiffOn ℝ 2 (linComp γ δ c x y η) (Ioo 0 T) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨hc1.differentiableOn one_ne_zero, fun h ↦ by simp at h,
      contDiffOn_Ioo_of_deriv (n := 0) hd2_all (contDiffOn_zero.mpr (hc_hom2.add
        ((((continuousOn_mlInt_of_gt_one hγ₁ hγ₀ (c := c) hφ).mono
          Ioo_subset_Icc_self).const_smul c).add hφ_cont)))⟩
  have hae_pos {t : ℝ} (htT : t ≤ T) : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)),
      iteratedDeriv 2 (linComp γ δ c x y η) s =
        iteratedDeriv 2 (homComp γ δ c x y) s + (c * mlInt γ γ c φ s + φ s) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one, (hd2_all s ⟨hs.1, hs.2.trans_le htT⟩).deriv]
  refine ⟨⟨hc2, fun t ht ↦ hdeq t (Ioo_subset_Ioc_self ht)
    (fun hne ↦ rlIntegrable_of_integrableOn_of_continuousOn_Ioo (hα₀.lt_of_ne' hne) hφ hφ_cont ht)
    (fun _ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one, (hd2_all t ht).deriv])
    (fun _ ↦ hae_pos ht.2.le), hlim0, hlim1⟩, fun hδ_pos hrl t ht ↦ hdeq t ht (fun _ ↦ hrl t ht)
      (fun h0 ↦ False.elim ((mul_pos hδ_pos (sub_pos.mpr hγ₂)).ne' h0)) fun _ ↦ hae_pos ht.2⟩
/-- Classical everywhere-$C^2$ specialization for fractional-$L^1$ forcing continuous on
$(0, T)$. -/
theorem isScalarHilferSolution_scalarLinearSol_of_continuousOn {γ δ c T x y : ℝ} {φ η : ℝ → ℝ}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hT : 0 < T)
    (hφ : IntegrableOn φ (Ioc 0 T)) (hφ_cont : ContinuousOn φ (Ioo 0 T))
    (hη : η = unitalRiemannLiouvilleIntegral (δ * (2 - γ)) 0 φ) :
    IsScalarHilferSolution γ δ c T x y η (scalarLinearSol γ δ c x y η) :=
  (isScalarHilferSolution_of_eqOn_abel hγ₁ hγ₂ hδ₀ hδ₁ hT hφ hφ_cont fun _ _ ↦ congrFun hη _).1
private lemma classical_sol_and_Ioc {γ δ c T x y : ℝ} {η : ℝ → ℝ}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hT : 0 < T)
    (hη : ContDiffOn ℝ 1 η (Icc 0 T)) :
    IsScalarHilferSolution γ δ c T x y η (scalarLinearSol γ δ c x y η) ∧
    (0 < δ → ∀ t ∈ Ioc 0 T, hilferDerivTwo γ δ (scalarLinearSol γ δ c x y η) t =
      c * scalarLinearSol γ δ c x y η t + η t) := by
  let α := δ * (2 - γ); have hα₀ : 0 ≤ α := mul_nonneg hδ₀ (sub_pos.mpr hγ₂).le
  have hα₁ : α < 1 := by dsimp [α]; linarith [one_sub_mul_two_sub_pos hγ₁ hγ₂ hδ₁]
  have ⟨φ, hφ_w, hη_eq⟩ : ∃ φ, MemWeightedContinuousOn α 0 T φ ∧
      EqOn η (unitalRiemannLiouvilleIntegral α 0 φ) (Ioc 0 T) := by
    rcases hα₀.eq_or_lt with h0 | hα_pos
    · exact ⟨η, MemWeightedContinuousOn.of_continuousOn (h0 ▸ le_rfl) hη.continuousOn,
        fun _ _ ↦ by rw [← h0, unitalRiemannLiouvilleIntegral_zero_order]⟩
    · have hη'_cont : ContinuousOn (derivWithin η (Icc 0 T)) (Icc 0 T) := contDiffOn_zero.mp
        ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hT)).mp
          (show ContDiffOn ℝ ((0 : ℕ) + 1) η (Icc 0 T) by simpa using hη)).2.2
      have h1α := sub_pos.mpr hα₁
      let φ₁ : ℝ → ℝ := fun t ↦ ((t - 0) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • η 0
      let φ₂ : ℝ → ℝ := riemannLiouvilleIntegral (1 - α) 0 (derivWithin η (Icc 0 T))
      have hφ₁_w : MemWeightedContinuousOn α 0 T φ₁ := by
        simpa [φ₁, sub_sub_cancel] using
          memWeightedContinuousOn_sub_rpow_div_gamma_smul (1 - α) 0 T (η 0)
      have hφ₂_cont := continuousOn_Icc_riemannLiouvilleIntegral_of_lt h1α zero_lt_one h1α
        (MemWeightedContinuousOn.of_continuousOn le_rfl hη'_cont)
      refine ⟨φ₁ + φ₂, hφ₁_w.add (MemWeightedContinuousOn.of_continuousOn hα_pos.le hφ₂_cont),
        fun s hs ↦ ?_⟩; have hs_cc := Ioc_subset_Icc_self hs
      rw [unitalRiemannLiouvilleIntegral_of_pos hα_pos, riemannLiouvilleIntegral_add
        (riemannLiouvilleIntegrable_of_memWeightedContinuousOn hα_pos hα₁ hφ₁_w hs_cc)
        (riemannLiouvilleIntegrable_of_memWeightedContinuousOn hα_pos zero_lt_one
          (MemWeightedContinuousOn.of_continuousOn le_rfl hφ₂_cont) hs_cc),
        show riemannLiouvilleIntegral α 0 φ₁ s = η 0 by
          simpa [φ₁, sub_sub_cancel] using riemannLiouvilleIntegral_sub_rpow_div_gamma_smul h1α
            (by linarith) hs.1 (η 0),
        show riemannLiouvilleIntegral α 0 φ₂ s = riemannLiouvilleIntegral α 0 (caputoDeriv α 0 η) s
          from riemannLiouvilleIntegral_congr fun t ht ↦ by
            rw [caputoDeriv_def]; exact riemannLiouvilleIntegral_congr fun r hr ↦
              derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 (hr.2.trans (ht.2.trans_le hs.2))),
        riemannLiouvilleIntegral_caputoDeriv hα_pos hα₁ hη hs_cc, add_sub_cancel]
  have hsol := isScalarHilferSolution_of_eqOn_abel (c := c) (x := x) (y := y) hγ₁ hγ₂ hδ₀ hδ₁ hT
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
      (hφ_w.intervalIntegrable hα₁ ⟨hT.le, le_rfl⟩))
    (hφ_w.continuousOn_Ioc.mono Ioo_subset_Ioc_self) hη_eq
  exact ⟨hsol.1, fun hδ_pos ↦ hsol.2 hδ_pos fun s hs ↦
    riemannLiouvilleIntegrable_of_memWeightedContinuousOn (mul_pos hδ_pos (sub_pos.mpr hγ₂)) hα₁
      hφ_w (Ioc_subset_Icc_self hs)⟩
/-- **Classical scalar linear Hilfer solution theorem**: for $1 < \gamma < 2$, $0 \le \delta \le 1$,
$T > 0$, and $\eta \in C^1([0, T], \mathbb{R})$, `scalarLinearSol γ δ c x y η` is a classical
solution of $D_0^{\gamma, \delta} \omega(t) = c \omega(t) + \eta(t)$ on $(0, T)$ with right-hand
initial limits $x$ and $y$. -/
theorem isScalarHilferSolution_scalarLinearSol {γ δ c T x y : ℝ} {η : ℝ → ℝ} (hγ₁ : 1 < γ)
    (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hT : 0 < T) (hη : ContDiffOn ℝ 1 η (Icc 0 T)) :
    IsScalarHilferSolution γ δ c T x y η (scalarLinearSol γ δ c x y η) :=
  (classical_sol_and_Ioc hγ₁ hγ₂ hδ₀ hδ₁ hT hη).1
/-- Pointwise Hilfer differential equation across $(0, T]$ when $\eta$ is $C^1$ on $[0, \infty)$. -/
theorem hilferDerivTwo_scalarLinearSol_Ioc {γ δ c T x y : ℝ} {η : ℝ → ℝ} (hγ₁ : 1 < γ)
    (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hη : ContDiffOn ℝ 1 η (Ici 0)) :
    ∀ t ∈ Ioc 0 T, hilferDerivTwo γ δ (scalarLinearSol γ δ c x y η) t =
      c * scalarLinearSol γ δ c x y η t + η t := fun t ht ↦
  (isScalarHilferSolution_scalarLinearSol hγ₁ hγ₂ hδ₀ hδ₁ (by linarith [ht.1.trans_le ht.2] :
    0 < T + 1) (hη.mono Icc_subset_Ici_self)).2.1 t ⟨ht.1, by linarith [ht.2]⟩
/-- Pointwise Hilfer differential equation across $(0, T]$ under $\eta \in C^1([0, T], \mathbb{R})$
whenever $\delta > 0$. -/
theorem hilferDerivTwo_scalarLinearSol_Ioc_of_pos_type {γ δ c T x y : ℝ} {η : ℝ → ℝ} (hγ₁ : 1 < γ)
    (hγ₂ : γ < 2) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hη : ContDiffOn ℝ 1 η (Icc 0 T)) :
    ∀ t ∈ Ioc 0 T, hilferDerivTwo γ δ (scalarLinearSol γ δ c x y η) t =
      c * scalarLinearSol γ δ c x y η t + η t := fun t ht ↦
  (classical_sol_and_Ioc hγ₁ hγ₂ hδ₀.le hδ₁ (ht.1.trans_le ht.2) hη).2 hδ₀ t ht

end CaratheodoryAndClassical

end Papers.arxiv_1907_11470

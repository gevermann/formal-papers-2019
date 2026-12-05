module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajay Sathya, Pantelis Sopasakis,
   Ruben Van Parys, Andreas Themelis, Goele Pipeleers, and Panagiotis Patrinos, "Embedded
   nonlinear model predictive control for obstacle avoidance using PANOC", arXiv:1904.10546 (v1),
   https://arxiv.org/abs/1904.10546 (DOI: https://doi.org/10.23919/ECC.2018.8550253). Original
   paper copyright (c) 2018-2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth Reformulation of Obstacle Avoidance Constraints

Formalizes the smooth equality-constraint reformulation of obstacle avoidance constraints from
Section 2.3 of Sathya et al. (arXiv:1904.10546v1), including the
positive-part squared building block `posPartSq`, exact Fréchet differentiability and $C^1$
regularity of $\psi_O$, $C^{1,1}$ regularity for bounded obstacles with a sharpness counterexample
when $O$ is unbounded, the vertical complementarity equivalence, and specializations to ellipsoidal
(quadratic) and polyhedral obstacles.

## Main declarations

* `Papers.arxiv_1904_10546.posPartSq`, `Papers.arxiv_1904_10546.posPartSq_def`,
  `Papers.arxiv_1904_10546.hasDerivAt_posPartSq`,
  `Papers.arxiv_1904_10546.contDiff_one_posPartSq`,
  `Papers.arxiv_1904_10546.hasLipschitzGrad_posPartSq`,
  `Papers.arxiv_1904_10546.not_differentiableAt_deriv_posPartSq_zero`:
  the $C^{1,1}$ (but not $C^2$ at $0$) positive-part squared building block $t \mapsto [t]_+^2$.
* `Papers.arxiv_1904_10546.obstacleSet`, `Papers.arxiv_1904_10546.isOpen_obstacleSet`,
  `Papers.arxiv_1904_10546.obstaclePsi`,
  `Papers.arxiv_1904_10546.obstaclePsiGrad`,
  `Papers.arxiv_1904_10546.obstaclePsi_eq_zero_iff_not_mem`,
  `Papers.arxiv_1904_10546.obstaclePsiGrad_eq_ite`,
  `Papers.arxiv_1904_10546.obstaclePsiGrad_frontier_eq_zero`:
  open obstacle sets $O = \{z \mid \forall i,\; h_i(z) > 0\}$, smooth penalty
  $\psi_O(z) = \frac{1}{2} \prod_i [h_i(z)]_+^2$, and its piecewise gradient vanishing on the
  complement and boundary of $O$.
* `Papers.arxiv_1904_10546.hasFDerivAt_obstaclePsi`,
  `Papers.arxiv_1904_10546.hasGradientAt_obstaclePsi`,
  `Papers.arxiv_1904_10546.continuous_obstaclePsiGrad`,
  `Papers.arxiv_1904_10546.contDiff_one_obstaclePsi`:
  exact Fréchet differentiability, gradient identity, and global $C^1$ regularity of $\psi_O$.
* `Papers.arxiv_1904_10546.exists_hasLipschitzGrad_obstaclePsi_of_isBounded`,
  `Papers.arxiv_1904_10546.not_exists_hasLipschitzGrad_obstaclePsi_unbounded`:
  global $C^{1,1}$ smoothness of $\psi_O$ when $O$ is bounded in finite dimensions, and sharpness
  failure of global gradient Lipschitzness for an unbounded obstacle.
* `Papers.arxiv_1904_10546.not_mem_obstacleSet_iff_exists_min_eq_zero`,
  `Papers.arxiv_1904_10546.obstaclePsi_eq_zero_iff_exists_min_eq_zero`:
  vertical complementarity reformulation via $\min_i t_i = 0$ and $h_i(z) \le t_i$.
* `Papers.arxiv_1904_10546.ellipsoidObstacleFun`,
  `Papers.arxiv_1904_10546.ellipsoidObstacleSet`,
  `Papers.arxiv_1904_10546.posPartSq_ellipsoidObstacleFun_eq_zero_iff`,
  `Papers.arxiv_1904_10546.hasLipschitzGrad_ellipsoidObstacleFun`,
  `Papers.arxiv_1904_10546.isBounded_ellipsoidObstacleSet_of_posDef`,
  `Papers.arxiv_1904_10546.exists_hasLipschitzGrad_obstaclePsi_ellipsoid_of_posDef`:
  quadratic/ellipsoidal obstacle specialization and boundedness for positive-definite matrices.
* `Papers.arxiv_1904_10546.polyhedralObstacleFun`,
  `Papers.arxiv_1904_10546.polyhedralObstacleSet`,
  `Papers.arxiv_1904_10546.prod_posPartSq_polyhedral_eq_zero_iff`,
  `Papers.arxiv_1904_10546.hasLipschitzGrad_polyhedralObstacleFun`,
  `Papers.arxiv_1904_10546.exists_hasLipschitzGrad_obstaclePsi_polyhedral_of_isBounded`:
  polyhedral obstacle specialization.

## Source correspondence

From `obstacle-avoidance.tex`, Section 2.3 (`arXiv:1904.10546v1`):

* Equation (7): `Papers.arxiv_1904_10546.obstacleSet`,
  `Papers.arxiv_1904_10546.isOpen_obstacleSet`.
* Equation (8): `Papers.arxiv_1904_10546.not_mem_obstacleSet_iff_exists_le_zero`.
* Equation (9): `Papers.arxiv_1904_10546.obstaclePsi`,
  `Papers.arxiv_1904_10546.obstaclePsi_eq_zero_iff_not_mem`,
  `Papers.arxiv_1904_10546.obstaclePsi_pos_iff_mem`.
* Equation (10): `Papers.arxiv_1904_10546.obstaclePsiGrad`,
  `Papers.arxiv_1904_10546.obstaclePsiGrad_of_mem`,
  `Papers.arxiv_1904_10546.obstaclePsiGrad_of_not_mem`,
  `Papers.arxiv_1904_10546.obstaclePsiGrad_eq_ite`,
  `Papers.arxiv_1904_10546.obstaclePsiGrad_frontier_eq_zero`,
  `Papers.arxiv_1904_10546.hasFDerivAt_obstaclePsi`,
  `Papers.arxiv_1904_10546.hasGradientAt_obstaclePsi`,
  `Papers.arxiv_1904_10546.continuous_obstaclePsiGrad`,
  `Papers.arxiv_1904_10546.contDiff_one_obstaclePsi`,
  `Papers.arxiv_1904_10546.exists_hasLipschitzGrad_obstaclePsi_of_isBounded`,
  `Papers.arxiv_1904_10546.not_exists_hasLipschitzGrad_obstaclePsi_unbounded`.
* Ellipsoidal and polyhedral obstacles (lines 104–123):
  `Papers.arxiv_1904_10546.ellipsoidObstacleFun`,
  `Papers.arxiv_1904_10546.ellipsoidObstacleSet`,
  `Papers.arxiv_1904_10546.posPartSq_ellipsoidObstacleFun_eq_zero_iff`,
  `Papers.arxiv_1904_10546.hasLipschitzGrad_ellipsoidObstacleFun`,
  `Papers.arxiv_1904_10546.isBounded_ellipsoidObstacleSet_of_posDef`,
  `Papers.arxiv_1904_10546.exists_hasLipschitzGrad_obstaclePsi_ellipsoid_of_posDef`,
  `Papers.arxiv_1904_10546.polyhedralObstacleFun`,
  `Papers.arxiv_1904_10546.polyhedralObstacleSet`,
  `Papers.arxiv_1904_10546.prod_posPartSq_polyhedral_eq_zero_iff`,
  `Papers.arxiv_1904_10546.hasLipschitzGrad_polyhedralObstacleFun`,
  `Papers.arxiv_1904_10546.exists_hasLipschitzGrad_obstaclePsi_polyhedral_of_isBounded`.
* Equations (11a)–(11b) (vertical complementarity equivalence):
  `Papers.arxiv_1904_10546.not_mem_obstacleSet_iff_exists_min_eq_zero`,
  `Papers.arxiv_1904_10546.obstaclePsi_eq_zero_iff_exists_min_eq_zero`.

## Formalization notes

In Equation (10) (`obstacle-avoidance.tex`, line 97, arXiv:1904.10546v1), the branch condition
is written `if x ∈ O` whereas the argument of `\nabla \psi_O(z)` and the summands use `z`.
We formalize the intended variable `z ∈ O`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_1904_10546

/-! ### Positive-part squared building block -/

section PosPartSq

/-- Squared positive part `[t]_+^2 = (max t 0) ^ 2`. -/
def posPartSq (t : ℝ) : ℝ :=
  (max t 0) ^ 2

/-- Defining formula for `Papers.arxiv_1904_10546.posPartSq`. -/
theorem posPartSq_def (t : ℝ) : posPartSq t = (max t 0) ^ 2 := rfl

/-- `posPartSq t` is always nonnegative. -/
theorem posPartSq_nonneg (t : ℝ) : 0 ≤ posPartSq t :=
  sq_nonneg (max t 0)

/-- For `t ≤ 0`, `posPartSq t = 0`. -/
@[simp, grind =]
theorem posPartSq_of_nonpos {t : ℝ} (ht : t ≤ 0) : posPartSq t = 0 := by
  rw [posPartSq_def, max_eq_right ht, zero_pow two_ne_zero]

/-- For `0 ≤ t`, `posPartSq t = t ^ 2`. -/
@[simp, grind =]
theorem posPartSq_of_nonneg {t : ℝ} (ht : 0 ≤ t) : posPartSq t = t ^ 2 := by
  rw [posPartSq_def, max_eq_left ht]

/-- `posPartSq t = 0` if and only if `t ≤ 0`. -/
@[simp, grind =]
theorem posPartSq_eq_zero_iff {t : ℝ} : posPartSq t = 0 ↔ t ≤ 0 := by
  rw [posPartSq_def, sq_eq_zero_iff, max_eq_right_iff]

/-- `0 < posPartSq t` if and only if `0 < t`. -/
@[simp, grind =]
theorem posPartSq_pos_iff {t : ℝ} : 0 < posPartSq t ↔ 0 < t := by
  rw [posPartSq_def]
  constructor
  · intro h
    by_contra ht
    rw [max_eq_right (not_lt.mp ht), zero_pow two_ne_zero] at h
    exact lt_irrefl 0 h
  · intro h
    rw [max_eq_left h.le]
    exact sq_pos_of_pos h

/-- Exact derivative of `posPartSq` at every real point `t`: `d/dt [t]_+^2 = 2 * [t]_+`. -/
theorem hasDerivAt_posPartSq (t : ℝ) : HasDerivAt posPartSq (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : posPartSq =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds ht] with s hs
      exact posPartSq_of_nonpos hs.le
    rw [max_eq_right ht.le, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    rw [zero_add, posPartSq_of_nonpos le_rfl, sub_zero, smul_zero, sub_zero,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have hsq : |posPartSq h| ≤ |h| ^ 2 := by
      rw [abs_of_nonneg (posPartSq_nonneg h), posPartSq_def]
      exact pow_le_pow_left₀ (le_max_right h 0) (max_le (le_abs_self h) (abs_nonneg h)) 2
    calc
      |posPartSq h| ≤ |h| ^ 2 := hsq
      _ = |h| * |h| := sq |h|
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  · have hev : posPartSq =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 2 := by
      filter_upwards [lt_mem_nhds ht] with s hs
      exact posPartSq_of_nonneg hs.le
    rw [max_eq_left ht.le]
    exact (by simpa using hasDerivAt_pow 2 t : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t)
      |>.congr_of_eventuallyEq hev

/-- `posPartSq` is globally continuously differentiable (`C^1`). -/
theorem contDiff_one_posPartSq : ContDiff ℝ 1 posPartSq := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_posPartSq t).differentiableAt, ?_⟩
  have hderiv : deriv posPartSq = fun t : ℝ ↦ 2 * max t 0 :=
    funext fun t ↦ (hasDerivAt_posPartSq t).deriv
  rw [hderiv]
  fun_prop

/-- `posPartSq` is globally `2`-smooth (`C^{1,1}_2`) with gradient `t ↦ 2 * max t 0`. -/
theorem hasLipschitzGrad_posPartSq :
    TauCeti.HasLipschitzGrad 2 posPartSq (fun t ↦ 2 * max t 0) := by
  refine ⟨by norm_num, fun t ↦ ?_, fun s t ↦ ?_⟩
  · refine (hasDerivAt_posPartSq t).hasFDerivAt.congr_fderiv ?_
    ext
    simp [mul_comm]
  · rw [Real.norm_eq_abs, Real.norm_eq_abs,
      show 2 * max s 0 - 2 * max t 0 = 2 * (max s 0 - max t 0) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs s t 0) (by norm_num)

/-- Sharpness of `C^{1,1}` regularity: the derivative `t ↦ 2 * max t 0` of `posPartSq` is not
differentiable at `0`, so `posPartSq` is not `C^2` at `0`. -/
theorem not_differentiableAt_deriv_posPartSq_zero :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ 2 * max t 0) 0 := by
  intro hdiff
  have hc : HasDerivAt (fun t : ℝ ↦ 2 * max t 0) (deriv (fun t : ℝ ↦ 2 * max t 0) 0) 0 :=
    hdiff.hasDerivAt
  have hpos : HasDerivWithinAt (fun t : ℝ ↦ 2 * max t 0) 2 (Set.Ici 0) 0 := by
    have hlin : HasDerivWithinAt (fun t : ℝ ↦ 2 * t) 2 (Set.Ici 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).hasDerivWithinAt
    exact hlin.congr (fun s hs ↦ by rw [max_eq_left hs]) (by simp)
  have hneg : HasDerivWithinAt (fun t : ℝ ↦ 2 * max t 0) 0 (Set.Iic 0) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      (fun s hs ↦ by rw [max_eq_right hs, mul_zero]) (by simp)
  have hc2 : deriv (fun t : ℝ ↦ 2 * max t 0) 0 = 2 :=
    ((hc.hasDerivWithinAt (s := Set.Ici 0)).derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hpos.derivWithin (uniqueDiffWithinAt_Ici 0))
  have hc0 : deriv (fun t : ℝ ↦ 2 * max t 0) 0 = 0 :=
    ((hc.hasDerivWithinAt (s := Set.Iic 0)).derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
      (hneg.derivWithin (uniqueDiffWithinAt_Iic 0))
  linarith

end PosPartSq

/-! ### Smooth obstacle reformulation on real inner product spaces -/

section ObstacleBasic

variable {E : Type*}

/-- Open obstacle region `O = {z | ∀ i, 0 < h i z}` defined by finitely many strict inequalities. -/
def obstacleSet {m : ℕ} (h : Fin m → E → ℝ) : Set E :=
  {z | ∀ i : Fin m, 0 < h i z}

/-- Defining formula for `Papers.arxiv_1904_10546.obstacleSet`. -/
theorem obstacleSet_def {m : ℕ} (h : Fin m → E → ℝ) :
    obstacleSet h = {z | ∀ i : Fin m, 0 < h i z} := rfl

/-- Membership characterization for `Papers.arxiv_1904_10546.obstacleSet`. -/
@[simp, grind =]
theorem mem_obstacleSet_iff {m : ℕ} {h : Fin m → E → ℝ} {z : E} :
    z ∈ obstacleSet h ↔ ∀ i : Fin m, 0 < h i z := Iff.rfl

/-- An obstacle defined by continuous functions `h i` is an open set. -/
theorem isOpen_obstacleSet [TopologicalSpace E] {m : ℕ} {h : Fin m → E → ℝ}
    (hcont : ∀ i : Fin m, Continuous (h i)) :
    IsOpen (obstacleSet h) := by
  have heq : obstacleSet h = ⋂ i : Fin m, {z : E | 0 < h i z} := by
    ext z
    simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (hcont i)

/-- Smooth obstacle avoidance penalty function `ψ_O(z) = (1 / 2) * ∏ i, [h_i(z)]_+^2`. -/
def obstaclePsi {m : ℕ} (h : Fin m → E → ℝ) (z : E) : ℝ :=
  (1 / 2 : ℝ) * ∏ i : Fin m, posPartSq (h i z)

/-- Defining formula for `Papers.arxiv_1904_10546.obstaclePsi`. -/
theorem obstaclePsi_def {m : ℕ} (h : Fin m → E → ℝ) (z : E) :
    obstaclePsi h z = (1 / 2 : ℝ) * ∏ i : Fin m, posPartSq (h i z) := rfl

/-- `obstaclePsi h z` is always nonnegative. -/
theorem obstaclePsi_nonneg {m : ℕ} (h : Fin m → E → ℝ) (z : E) : 0 ≤ obstaclePsi h z := by
  rw [obstaclePsi_def]
  exact mul_nonneg (by norm_num) (Finset.prod_nonneg fun i _ ↦ posPartSq_nonneg (h i z))

/-- A point `z` avoids the obstacle `obstacleSet h` if and only if some constraint satisfies
`h i z ≤ 0`. -/
theorem not_mem_obstacleSet_iff_exists_le_zero {m : ℕ} {h : Fin m → E → ℝ} {z : E} :
    z ∉ obstacleSet h ↔ ∃ i : Fin m, h i z ≤ 0 := by
  rw [mem_obstacleSet_iff]
  push Not
  rfl

/-- Exact equality-constraint reformulation: `obstaclePsi h z = 0` if and only if
`z ∉ obstacleSet h`. -/
@[simp, grind =]
theorem obstaclePsi_eq_zero_iff_not_mem {m : ℕ} {h : Fin m → E → ℝ} {z : E} :
    obstaclePsi h z = 0 ↔ z ∉ obstacleSet h := by
  rw [obstaclePsi_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Finset.prod_eq_zero_iff, not_mem_obstacleSet_iff_exists_le_zero]
  simp

/-- Strict positivity equivalence: `0 < obstaclePsi h z` if and only if `z ∈ obstacleSet h`. -/
@[simp, grind =]
theorem obstaclePsi_pos_iff_mem {m : ℕ} {h : Fin m → E → ℝ} {z : E} :
    0 < obstaclePsi h z ↔ z ∈ obstacleSet h := by
  constructor
  · intro hpos
    by_contra hnot
    rw [obstaclePsi_eq_zero_iff_not_mem.mpr hnot] at hpos
    exact lt_irrefl 0 hpos
  · intro hmem
    rw [obstaclePsi_def]
    exact mul_pos (by norm_num)
      (Finset.prod_pos fun i _ ↦ posPartSq_pos_iff.mpr (mem_obstacleSet_iff.mp hmem i))

/-- Vertical complementarity equivalence: for `m > 0`, `z ∉ obstacleSet h` if and only if
there exists `t : Fin m → ℝ` with `min_i t_i = 0` and `h i z ≤ t i` for all `i`. -/
theorem not_mem_obstacleSet_iff_exists_min_eq_zero {m : ℕ} (hm : 0 < m)
    {h : Fin m → E → ℝ} {z : E} :
    z ∉ obstacleSet h ↔
      ∃ t : Fin m → ℝ,
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) t = 0 ∧
          ∀ i : Fin m, h i z ≤ t i := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
  rw [not_mem_obstacleSet_iff_exists_le_zero]
  constructor
  · rintro ⟨i0, hi0⟩
    refine ⟨fun i ↦ max (h i z) 0, ?_, fun i ↦ le_max_left _ _⟩
    refine le_antisymm ?_ ((Finset.le_inf'_iff hne _).mpr fun i _ ↦ le_max_right _ _)
    have hle := Finset.inf'_le (fun i ↦ max (h i z) 0) (Finset.mem_univ i0)
    rwa [max_eq_right hi0] at hle
  · rintro ⟨t, hmin, hle⟩
    obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' hne t
    exact ⟨i0, (hle i0).trans (by linarith [hmin, hi0])⟩

/-- Vertical complementarity equivalence for `obstaclePsi`: for `m > 0`, `obstaclePsi h z = 0` if
and only if there exists `t : Fin m → ℝ` with `min_i t_i = 0` and `h i z ≤ t i` for all `i`. -/
theorem obstaclePsi_eq_zero_iff_exists_min_eq_zero {m : ℕ} (hm : 0 < m)
    {h : Fin m → E → ℝ} {z : E} :
    obstaclePsi h z = 0 ↔
      ∃ t : Fin m → ℝ,
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) t = 0 ∧
          ∀ i : Fin m, h i z ≤ t i :=
  obstaclePsi_eq_zero_iff_not_mem.trans (not_mem_obstacleSet_iff_exists_min_eq_zero hm)

end ObstacleBasic

section ObstacleCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Explicit gradient field `∇ψ_O(z)` for the smooth obstacle penalty `obstaclePsi`. -/
def obstaclePsiGrad {m : ℕ} (h : Fin m → E → ℝ) (gh : Fin m → E → E) (z : E) : E :=
  ∑ i : Fin m, (max (h i z) 0 * ∏ j ∈ Finset.univ.erase i, posPartSq (h j z)) • gh i z

/-- Defining formula for `Papers.arxiv_1904_10546.obstaclePsiGrad`. -/
theorem obstaclePsiGrad_def {m : ℕ} (h : Fin m → E → ℝ) (gh : Fin m → E → E) (z : E) :
    obstaclePsiGrad h gh z =
      ∑ i : Fin m, (max (h i z) 0 * ∏ j ∈ Finset.univ.erase i, posPartSq (h j z)) • gh i z := rfl

/-- Inside `obstacleSet h`, `obstaclePsiGrad` reduces to the smooth polynomial-weighted sum of
component gradients `∑ i, (h i z * ∏ j ≠ i, (h j z) ^ 2) • gh i z`. -/
theorem obstaclePsiGrad_of_mem {m : ℕ} {h : Fin m → E → ℝ} {gh : Fin m → E → E} {z : E}
    (hz : z ∈ obstacleSet h) :
    obstaclePsiGrad h gh z =
      ∑ i : Fin m, (h i z * ∏ j ∈ Finset.univ.erase i, (h j z) ^ 2) • gh i z := by
  rw [obstaclePsiGrad_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [max_eq_left (mem_obstacleSet_iff.mp hz i).le]
  congr 2
  exact Finset.prod_congr rfl fun j _ ↦ posPartSq_of_nonneg (mem_obstacleSet_iff.mp hz j).le

/-- Outside `obstacleSet h`, `obstaclePsiGrad` vanishes identically. -/
theorem obstaclePsiGrad_of_not_mem {m : ℕ} {h : Fin m → E → ℝ} {gh : Fin m → E → E} {z : E}
    (hz : z ∉ obstacleSet h) : obstaclePsiGrad h gh z = 0 := by
  obtain ⟨k, hk⟩ := not_mem_obstacleSet_iff_exists_le_zero.mp hz
  rw [obstaclePsiGrad_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hik : i = k
  · subst hik
    rw [max_eq_right hk, zero_mul, zero_smul]
  · have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩
    rw [Finset.prod_eq_zero hk_mem (posPartSq_of_nonpos hk), mul_zero, zero_smul]

/-- Piecewise formula for `obstaclePsiGrad`, matching the case split on membership in
`obstacleSet h`. -/
theorem obstaclePsiGrad_eq_ite {m : ℕ} (h : Fin m → E → ℝ) (gh : Fin m → E → E) (z : E)
    [Decidable (z ∈ obstacleSet h)] :
    obstaclePsiGrad h gh z =
      if z ∈ obstacleSet h then
        ∑ i : Fin m, (h i z * ∏ j ∈ Finset.univ.erase i, (h j z) ^ 2) • gh i z
      else 0 := by
  split_ifs with hz
  · exact obstaclePsiGrad_of_mem hz
  · exact obstaclePsiGrad_of_not_mem hz

/-- When each constraint function `h i` is continuous, `obstaclePsiGrad` vanishes everywhere on the
boundary `frontier (obstacleSet h)`. -/
theorem obstaclePsiGrad_frontier_eq_zero {m : ℕ} {h : Fin m → E → ℝ} {gh : Fin m → E → E}
    (hcont : ∀ i : Fin m, Continuous (h i)) {z : E} (hz : z ∈ frontier (obstacleSet h)) :
    obstaclePsiGrad h gh z = 0 := by
  refine obstaclePsiGrad_of_not_mem fun hmem ↦ hz.2 ?_
  rwa [(isOpen_obstacleSet hcont).interior_eq]

private lemma hasFDerivAt_finset_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → E → ℝ) (f' : ι → E →L[ℝ] ℝ) {z : E}
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) z) :
    HasFDerivAt (fun x ↦ ∏ i ∈ s, f i x)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j z) • f' i) z := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasFDerivAt_const (1 : ℝ) z
  | @insert a s ha ih =>
    have ha_f := hf a (Finset.mem_insert_self a s)
    have hs_f : ∀ i ∈ s, HasFDerivAt (f i) (f' i) z :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod_eq : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x :=
      funext fun x ↦ Finset.prod_insert ha
    rw [hprod_eq]
    refine (ha_f.mul (ih hs_f)).congr_fderiv ?_
    ext v
    simp only [Finset.sum_insert ha, Finset.erase_insert ha, add_apply, smul_apply, sum_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    have ha_erase : a ∉ s.erase i := fun h ↦ ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert ha_erase]
    ring

/-- Exact Fréchet derivative of `obstaclePsi h` at `z` whenever each `h i` has gradient `gh i z`. -/
theorem hasFDerivAt_obstaclePsi {m : ℕ} {h : Fin m → E → ℝ} {gh : Fin m → E → E} {z : E}
    (hh : ∀ i : Fin m, HasFDerivAt (h i) (innerSL ℝ (gh i z)) z) :
    HasFDerivAt (obstaclePsi h) (innerSL ℝ (obstaclePsiGrad h gh z)) z := by
  have hcomp : ∀ i : Fin m,
      HasFDerivAt (fun x ↦ posPartSq (h i x))
        ((2 * max (h i z) 0) • innerSL ℝ (gh i z)) z := fun i ↦ by
    refine ((hasDerivAt_posPartSq (h i z)).comp_hasFDerivAt z (hh i)).congr_fderiv ?_
    ext v
    simp [mul_comm]
  have hscaled := (hasFDerivAt_finset_prod_real Finset.univ
    (fun i x ↦ posPartSq (h i x))
    (fun i ↦ (2 * max (h i z) 0) • innerSL ℝ (gh i z))
    (fun i _ ↦ hcomp i)).const_mul (1 / 2 : ℝ)
  have hfun : (fun x ↦ (1 / 2 : ℝ) * ∏ i : Fin m, posPartSq (h i x)) = obstaclePsi h :=
    funext fun x ↦ (obstaclePsi_def h x).symm
  rw [hfun] at hscaled
  refine hscaled.congr_fderiv ?_
  ext v
  simp only [obstaclePsiGrad_def, innerSL_apply_apply, sum_inner, real_inner_smul_left,
    smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Gradient identity `HasGradientAt (obstaclePsi h) (obstaclePsiGrad h gh z) z` on a Hilbert
space. -/
theorem hasGradientAt_obstaclePsi [CompleteSpace E] {m : ℕ} {h : Fin m → E → ℝ}
    {gh : Fin m → E → E} {z : E}
    (hh : ∀ i : Fin m, HasFDerivAt (h i) (innerSL ℝ (gh i z)) z) :
    HasGradientAt (obstaclePsi h) (obstaclePsiGrad h gh z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hasFDerivAt_obstaclePsi hh

/-- Continuity of `obstaclePsiGrad h gh` when every `h i` and `gh i` is continuous. -/
theorem continuous_obstaclePsiGrad {m : ℕ} {h : Fin m → E → ℝ} {gh : Fin m → E → E}
    (hcont : ∀ i : Fin m, Continuous (h i)) (hgcont : ∀ i : Fin m, Continuous (gh i)) :
    Continuous (obstaclePsiGrad h gh) := by
  have heq : obstaclePsiGrad h gh = fun z ↦
      ∑ i : Fin m, (max (h i z) 0 * ∏ j ∈ Finset.univ.erase i, posPartSq (h j z)) • gh i z :=
    funext fun z ↦ obstaclePsiGrad_def h gh z
  rw [heq]
  have hpos : ∀ j : Fin m, Continuous fun z ↦ posPartSq (h j z) := fun j ↦ by
    have : (fun z ↦ posPartSq (h j z)) = fun z ↦ (max (h j z) 0) ^ 2 :=
      funext fun z ↦ posPartSq_def (h j z)
    rw [this]
    fun_prop
  fun_prop

/-- Global `C^1` regularity of `obstaclePsi h` when each `h i` is `C^1` with gradient `gh i`. -/
theorem contDiff_one_obstaclePsi {m : ℕ} {h : Fin m → E → ℝ} {gh : Fin m → E → E}
    (hC1 : ∀ i : Fin m, ContDiff ℝ 1 (h i))
    (hh : ∀ i : Fin m, ∀ z : E, HasFDerivAt (h i) (innerSL ℝ (gh i z)) z) :
    ContDiff ℝ 1 (obstaclePsi h) := by
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨fun z ↦ innerSL ℝ (obstaclePsiGrad h gh z), ?_,
    fun z ↦ hasFDerivAt_obstaclePsi (fun i ↦ hh i z)⟩
  have hcont : ∀ i : Fin m, Continuous (h i) := fun i ↦ (hC1 i).continuous
  have hgcont : ∀ i : Fin m, Continuous (gh i) := fun i ↦ by
    have hcont_fd : Continuous fun z ↦ innerSL ℝ (gh i z) := by
      have hfderiv_eq : fderiv ℝ (h i) = fun z ↦ innerSL ℝ (gh i z) :=
        funext fun z ↦ (hh i z).fderiv
      rw [← hfderiv_eq]
      exact (hC1 i).continuous_fderiv one_ne_zero
    rw [continuous_iff_continuousAt]
    intro z
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_fd.continuousAt ε hε
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    have hdist := hball hy
    rw [dist_eq_norm] at hdist ⊢
    rwa [← map_sub, innerSL_apply_norm] at hdist
  exact (innerSL ℝ : E →L[ℝ] StrongDual ℝ E).continuous.comp
    (continuous_obstaclePsiGrad hcont hgcont)

private lemma exists_lipschitzOn_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : TauCeti.HasLipschitzGrad L f g) {s : Set E} (hs : IsCompact s) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x ∈ s, |f x| ≤ M) ∧ (∀ x ∈ s, ‖g x‖ ≤ M) ∧
      ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ M * ‖x - y‖ := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, by simp, by simp, by simp⟩
  · obtain ⟨x₁, _, hx₁⟩ := hs.exists_isMaxOn hne (continuous_abs.comp hf.continuous).continuousOn
    obtain ⟨x₂, _, hx₂⟩ := hs.exists_isMaxOn hne
      (continuous_norm.comp hf.continuous_grad).continuousOn
    obtain ⟨C, hC⟩ := hs.isBounded.subset_closedBall (0 : E)
    set R : ℝ := max C 0
    have hsub : s ⊆ closedBall (0 : E) R :=
      hC.trans (closedBall_subset_closedBall (le_max_left C 0))
    have hM_ball : ∀ x ∈ closedBall (0 : E) R, ‖g x‖ ≤ ‖g 0‖ + L * R := fun x hx ↦ by
      have hxn : ‖x‖ ≤ R := by simpa [mem_closedBall_iff_norm] using hx
      calc
        ‖g x‖ = ‖(g x - g 0) + g 0‖ := by abel_nf
        _ ≤ ‖g x - g 0‖ + ‖g 0‖ := norm_add_le _ _
        _ ≤ L * ‖x - 0‖ + ‖g 0‖ := by linarith [hf.lipschitz x 0]
        _ = ‖g 0‖ + L * ‖x‖ := by rw [sub_zero]; ring
        _ ≤ ‖g 0‖ + L * R := by linarith [mul_le_mul_of_nonneg_left hxn hf.nonneg]
    set M : ℝ := max (max |f x₁| ‖g x₂‖) (‖g 0‖ + L * R)
    have hM0 : 0 ≤ M := le_trans (le_trans (abs_nonneg _) (le_max_left _ _)) (le_max_left _ _)
    refine ⟨M, hM0, fun x hx ↦ le_trans (hx₁ hx) (le_trans (le_max_left _ _) (le_max_left _ _)),
      fun x hx ↦ le_trans (hx₂ hx) (le_trans (le_max_right _ _) (le_max_left _ _)), ?_⟩
    intro x hx y hy
    have hlip := (convex_closedBall (0 : E) R).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun w _ ↦ (hf.hasFDerivAt w).hasFDerivWithinAt)
      (fun w hw ↦ by
        change ‖innerSL ℝ (g w)‖₊ ≤ Real.toNNReal M
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M hM0, innerSL_apply_norm]
        exact (hM_ball w hw).trans (le_max_right _ _))
    have hdist := hlip (hsub hx) (hsub hy)
    rw [edist_dist, edist_dist] at hdist
    have hnn : ENNReal.ofReal (dist (f x) (f y)) ≤ ENNReal.ofReal (M * dist x y) := by
      rw [ENNReal.ofReal_mul hM0, ← Real.coe_toNNReal M hM0]
      simpa [ENNReal.coe_nnreal_eq] using hdist
    have hle := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM0 dist_nonneg)).mp hnn
    simpa [Real.dist_eq, dist_eq_norm] using hle

private lemma prod_sub_prod_abs_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) {B D : ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (ha : ∀ i ∈ s, |a i| ≤ B) (hb : ∀ i ∈ s, |b i| ≤ B)
    (hdiff : ∀ i ∈ s, |a i - b i| ≤ D) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ (s.card : ℝ) * B ^ (s.card - 1) * D := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.card_insert_of_notMem hk]
    have ha_s : ∀ i ∈ s, |a i| ≤ B := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hb_s : ∀ i ∈ s, |b i| ≤ B := fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
    have hd_s : ∀ i ∈ s, |a i - b i| ≤ D := fun i hi ↦ hdiff i (Finset.mem_insert_of_mem hi)
    have hsplit : a k * ∏ i ∈ s, a i - b k * ∏ i ∈ s, b i =
        (a k - b k) * ∏ i ∈ s, a i + b k * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [hsplit]
    have hprod_a : |∏ i ∈ s, a i| ≤ B ^ s.card := by
      rw [Finset.abs_prod]
      calc
        ∏ i ∈ s, |a i| ≤ ∏ _i ∈ s, B := Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) ha_s
        _ = B ^ s.card := by simp
    have h1 : |(a k - b k) * ∏ i ∈ s, a i| ≤ D * B ^ s.card := by
      rw [abs_mul]
      exact mul_le_mul (hdiff k (Finset.mem_insert_self k s)) hprod_a (abs_nonneg _) hD
    have h2 : |b k * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| ≤
        B * ((s.card : ℝ) * B ^ (s.card - 1) * D) := by
      rw [abs_mul]
      exact mul_le_mul (hb k (Finset.mem_insert_self k s)) (ih ha_s hb_s hd_s) (abs_nonneg _) hB
    have hsum := (abs_add_le _ _).trans (add_le_add h1 h2)
    have hpow : B * ((s.card : ℝ) * B ^ (s.card - 1) * D) = (s.card : ℝ) * B ^ s.card * D := by
      rcases Nat.eq_zero_or_pos s.card with h0 | hpos
      · simp [h0]
      · have hpow' : B * B ^ (s.card - 1) = B ^ s.card := by
          rw [← pow_succ', Nat.sub_add_cancel hpos]
        calc
          B * ((s.card : ℝ) * B ^ (s.card - 1) * D) = (s.card : ℝ) * (B * B ^ (s.card - 1)) * D :=
            by ring
          _ = (s.card : ℝ) * B ^ s.card * D := by rw [hpow']
    rw [hpow] at hsum
    simpa [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using hsum.trans_eq (by ring)

private lemma exists_frontier_point_on_segment {U : Set E} (hU : IsOpen U) {x y : E}
    (hx : x ∈ closure U) (hy : y ∉ closure U) :
    ∃ w ∈ frontier U, ‖x - w‖ ≤ ‖x - y‖ := by
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hγ_cont : Continuous γ := by dsimp only [γ]; fun_prop
  let T : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∈ closure U}
  have hT_nonempty : T.Nonempty := ⟨0, ⟨⟨le_rfl, zero_le_one⟩, by simpa [γ] using hx⟩⟩
  have hT_closed : IsClosed T := isClosed_Icc.inter (isClosed_closure.preimage hγ_cont)
  have hT_bdd : BddAbove T := ⟨1, fun _ ht ↦ ht.1.2⟩
  set t0 : ℝ := sSup T
  have ht0_mem : t0 ∈ T := hT_closed.csSup_mem hT_nonempty hT_bdd
  have ht0_lt_one : t0 < 1 := lt_of_le_of_ne ht0_mem.1.2 fun heq ↦
    hy (by simpa [γ, heq] using ht0_mem.2)
  have ht0_not_int : γ t0 ∉ interior U := by
    rw [hU.interior_eq]
    intro hmem
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hγ_cont) t0 hmem
    set t1 : ℝ := min 1 (t0 + ε / 2)
    have ht0_lt_t1 : t0 < t1 := lt_min ht0_lt_one (by linarith)
    have ht1_ball : t1 ∈ Metric.ball t0 ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht0_lt_t1.le)]
      linarith [min_le_right (1 : ℝ) (t0 + ε / 2)]
    have ht1_in_T : t1 ∈ T :=
      ⟨⟨le_trans ht0_mem.1.1 ht0_lt_t1.le, min_le_left _ _⟩, subset_closure (hball ht1_ball)⟩
    exact not_le_of_gt ht0_lt_t1 (le_csSup hT_bdd ht1_in_T)
  refine ⟨γ t0, ⟨ht0_mem.2, ht0_not_int⟩, ?_⟩
  have hdiff : x - γ t0 = t0 • (x - y) := by
    dsimp only [γ]
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [hdiff, norm_smul, Real.norm_of_nonneg ht0_mem.1.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht0_mem.1.2

private lemma obstaclePsiGrad_lipschitz_on_set {m : ℕ} {h : Fin m → E → ℝ} {gh : Fin m → E → E}
    {s : Set E} {M : ℝ} (hM0 : 0 ≤ M)
    (hMh : ∀ i : Fin m, ∀ x ∈ s, |h i x| ≤ M)
    (hMg : ∀ i : Fin m, ∀ x ∈ s, ‖gh i x‖ ≤ M)
    (hMlip : ∀ i : Fin m, ∀ x ∈ s, ∀ y ∈ s, |h i x - h i y| ≤ M * ‖x - y‖)
    (hglip : ∀ i : Fin m, ∀ x y : E, ‖gh i x - gh i y‖ ≤ M * ‖x - y‖)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖obstaclePsiGrad h gh x - obstaclePsiGrad h gh y‖ ≤
      (m : ℝ) * (M ^ 2 * (M ^ 2) ^ (m - 1) +
        M ^ 2 * ((m - 1 : ℕ) : ℝ) * (M ^ 2) ^ ((m - 1) - 1) * (2 * M ^ 2) +
        M ^ 2 * (M ^ 2) ^ (m - 1)) * ‖x - y‖ := by
  set B : ℝ := M ^ 2
  have hB0 : 0 ≤ B := sq_nonneg M
  set K : ℝ := M ^ 2 * B ^ (m - 1) +
    M ^ 2 * ((m - 1 : ℕ) : ℝ) * B ^ ((m - 1) - 1) * (2 * M ^ 2) +
    M ^ 2 * B ^ (m - 1)
  rw [obstaclePsiGrad_def, obstaclePsiGrad_def, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i : Fin m,
      ‖(max (h i x) 0 * ∏ j ∈ Finset.univ.erase i, posPartSq (h j x)) • gh i x -
        (max (h i y) 0 * ∏ j ∈ Finset.univ.erase i, posPartSq (h j y)) • gh i y‖ ≤
      K * ‖x - y‖ := by
    intro i
    set ax : ℝ := max (h i x) 0
    set ay : ℝ := max (h i y) 0
    set px : ℝ := ∏ j ∈ Finset.univ.erase i, posPartSq (h j x)
    set py : ℝ := ∏ j ∈ Finset.univ.erase i, posPartSq (h j y)
    have hcard : (Finset.univ.erase i).card = m - 1 := by simp
    have hay : |ay| ≤ M := by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans (hMh i y hy)) hM0
    have hax_ay : |ax - ay| ≤ M * ‖x - y‖ :=
      (abs_max_sub_max_le_abs (h i x) (h i y) 0).trans (hMlip i x hx y hy)
    have hp_bound : ∀ j : Fin m, ∀ w ∈ s, |posPartSq (h j w)| ≤ B := fun j w hw ↦ by
      rw [abs_of_nonneg (posPartSq_nonneg _), posPartSq_def]
      exact pow_le_pow_left₀ (le_max_right _ _)
        (max_le ((le_abs_self _).trans (hMh j w hw)) hM0) 2
    have hp_diff : ∀ j : Fin m, |posPartSq (h j x) - posPartSq (h j y)| ≤
        2 * M ^ 2 * ‖x - y‖ := fun j ↦ by
      rw [posPartSq_def, posPartSq_def,
        show max (h j x) 0 ^ 2 - max (h j y) 0 ^ 2 =
          (max (h j x) 0 + max (h j y) 0) * (max (h j x) 0 - max (h j y) 0) by ring, abs_mul]
      have hsum_le : |max (h j x) 0 + max (h j y) 0| ≤ 2 * M := by
        rw [abs_of_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))]
        have h1 : max (h j x) 0 ≤ M := max_le ((le_abs_self _).trans (hMh j x hx)) hM0
        have h2 : max (h j y) 0 ≤ M := max_le ((le_abs_self _).trans (hMh j y hy)) hM0
        linarith
      have hd_le : |max (h j x) 0 - max (h j y) 0| ≤ M * ‖x - y‖ :=
        (abs_max_sub_max_le_abs (h j x) (h j y) 0).trans (hMlip j x hx y hy)
      exact (mul_le_mul hsum_le hd_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hpx : |px| ≤ B ^ (m - 1) := by
      rw [Finset.abs_prod]
      calc
        ∏ j ∈ Finset.univ.erase i, |posPartSq (h j x)|
            ≤ ∏ _j ∈ Finset.univ.erase i, B :=
          Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _) (fun j _ ↦ hp_bound j x hx)
        _ = B ^ (m - 1) := by simp [hcard]
    have hpy : |py| ≤ B ^ (m - 1) := by
      rw [Finset.abs_prod]
      calc
        ∏ j ∈ Finset.univ.erase i, |posPartSq (h j y)|
            ≤ ∏ _j ∈ Finset.univ.erase i, B :=
          Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _) (fun j _ ↦ hp_bound j y hy)
        _ = B ^ (m - 1) := by simp [hcard]
    have hpx_py : |px - py| ≤ ((m - 1 : ℕ) : ℝ) * B ^ ((m - 1) - 1) * (2 * M ^ 2 * ‖x - y‖) := by
      simpa [hcard] using prod_sub_prod_abs_le (Finset.univ.erase i)
        (fun j ↦ posPartSq (h j x)) (fun j ↦ posPartSq (h j y))
        hB0 (by positivity) (fun j _ ↦ hp_bound j x hx) (fun j _ ↦ hp_bound j y hy)
        (fun j _ ↦ hp_diff j)
    have hsplit : (ax * px) • gh i x - (ay * py) • gh i y =
        ((ax - ay) * px) • gh i x + (ay * (px - py)) • gh i x +
          (ay * py) • (gh i x - gh i y) := by
      rw [sub_mul, mul_sub, sub_smul, sub_smul, smul_sub]
      abel
    have h1 : ‖((ax - ay) * px) • gh i x‖ ≤ M ^ 2 * B ^ (m - 1) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (mul_le_mul hax_ay hpx (abs_nonneg _) (by positivity))
        (hMg i x hx) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have h2 : ‖(ay * (px - py)) • gh i x‖ ≤
        M ^ 2 * ((m - 1 : ℕ) : ℝ) * B ^ ((m - 1) - 1) * (2 * M ^ 2) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (mul_le_mul hay hpx_py (abs_nonneg _) hM0)
        (hMg i x hx) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have h3 : ‖(ay * py) • (gh i x - gh i y)‖ ≤ M ^ 2 * B ^ (m - 1) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (mul_le_mul hay hpy (abs_nonneg _) hM0)
        (hglip i x y) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    rw [hsplit]
    have htri : ‖((ax - ay) * px) • gh i x + (ay * (px - py)) • gh i x +
        (ay * py) • (gh i x - gh i y)‖ ≤
        ‖((ax - ay) * px) • gh i x‖ + ‖(ay * (px - py)) • gh i x‖ +
          ‖(ay * py) • (gh i x - gh i y)‖ := by
      linarith [norm_add_le (((ax - ay) * px) • gh i x + (ay * (px - py)) • gh i x)
          ((ay * py) • (gh i x - gh i y)),
        norm_add_le (((ax - ay) * px) • gh i x) ((ay * (px - py)) • gh i x)]
    linarith [htri, h1, h2, h3, show K * ‖x - y‖ = M ^ 2 * B ^ (m - 1) * ‖x - y‖ +
      M ^ 2 * ((m - 1 : ℕ) : ℝ) * B ^ ((m - 1) - 1) * (2 * M ^ 2) * ‖x - y‖ +
      M ^ 2 * B ^ (m - 1) * ‖x - y‖ by dsimp only [K]; ring]
  calc
    ∑ i : Fin m,
        ‖(max (h i x) 0 * ∏ j ∈ Finset.univ.erase i, posPartSq (h j x)) • gh i x -
          (max (h i y) 0 * ∏ j ∈ Finset.univ.erase i, posPartSq (h j y)) • gh i y‖
        ≤ ∑ _i : Fin m, (K * ‖x - y‖) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (m : ℝ) * K * ‖x - y‖ := by simp [mul_assoc]

/-- If the obstacle `obstacleSet h` is bounded in a finite-dimensional real inner product space and
each `h i` is `C^{1,1}` with gradient `gh i`, then `obstaclePsi h` is globally `C^{1,1}` with
gradient `obstaclePsiGrad h gh`. -/
theorem exists_hasLipschitzGrad_obstaclePsi_of_isBounded [FiniteDimensional ℝ E] {m : ℕ}
    {L : Fin m → ℝ} {h : Fin m → E → ℝ} {gh : Fin m → E → E}
    (hh : ∀ i : Fin m, TauCeti.HasLipschitzGrad (L i) (h i) (gh i))
    (hbdd : Bornology.IsBounded (obstacleSet h)) :
    ∃ Lψ : ℝ, TauCeti.HasLipschitzGrad Lψ (obstaclePsi h) (obstaclePsiGrad h gh) := by
  have hcont : ∀ i : Fin m, Continuous (h i) := fun i ↦ (hh i).continuous
  have hopen : IsOpen (obstacleSet h) := isOpen_obstacleSet hcont
  have hcl_compact : IsCompact (closure (obstacleSet h)) :=
    isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  choose Mi hMi0 hMh hMg hMlip using
    fun i ↦ exists_lipschitzOn_of_hasLipschitzGrad (hh i) hcl_compact
  set M : ℝ := 1 + ∑ i : Fin m, (Mi i + L i)
  have hM0 : 0 ≤ M := by
    have : 0 ≤ ∑ i : Fin m, (Mi i + L i) :=
      Finset.sum_nonneg fun i _ ↦ add_nonneg (hMi0 i) (hh i).nonneg
    linarith
  have hMi_le : ∀ i : Fin m, Mi i ≤ M := fun i ↦ by
    have h1 : Mi i ≤ Mi i + L i := le_add_of_nonneg_right (hh i).nonneg
    have h2 := Finset.single_le_sum (fun j _ ↦ add_nonneg (hMi0 j) (hh j).nonneg)
      (Finset.mem_univ i)
    linarith
  have hLi_le : ∀ i : Fin m, L i ≤ M := fun i ↦ by
    have h1 : L i ≤ Mi i + L i := le_add_of_nonneg_left (hMi0 i)
    have h2 := Finset.single_le_sum (fun j _ ↦ add_nonneg (hMi0 j) (hh j).nonneg)
      (Finset.mem_univ i)
    linarith
  set Lψ : ℝ := (m : ℝ) * (M ^ 2 * (M ^ 2) ^ (m - 1) +
    M ^ 2 * ((m - 1 : ℕ) : ℝ) * (M ^ 2) ^ ((m - 1) - 1) * (2 * M ^ 2) +
    M ^ 2 * (M ^ 2) ^ (m - 1))
  have hLψ0 : 0 ≤ Lψ := by positivity
  have h_on_cl : ∀ x ∈ closure (obstacleSet h), ∀ y ∈ closure (obstacleSet h),
      ‖obstaclePsiGrad h gh x - obstaclePsiGrad h gh y‖ ≤ Lψ * ‖x - y‖ := fun x hx y hy ↦
    obstaclePsiGrad_lipschitz_on_set hM0
      (fun i w hw ↦ (hMh i w hw).trans (hMi_le i))
      (fun i w hw ↦ (hMg i w hw).trans (hMi_le i))
      (fun i u hu v hv ↦ (hMlip i u hu v hv).trans
        (mul_le_mul_of_nonneg_right (hMi_le i) (norm_nonneg _)))
      (fun i u v ↦ ((hh i).lipschitz u v).trans
        (mul_le_mul_of_nonneg_right (hLi_le i) (norm_nonneg _)))
      hx hy
  refine ⟨Lψ, hLψ0, fun z ↦ hasFDerivAt_obstaclePsi (fun i ↦ (hh i).hasFDerivAt z), ?_⟩
  intro x y
  by_cases hx : x ∈ closure (obstacleSet h)
  · by_cases hy : y ∈ closure (obstacleSet h)
    · exact h_on_cl x hx y hy
    · obtain ⟨w, hw_fr, hxw⟩ := exists_frontier_point_on_segment hopen hx hy
      have hy' : y ∉ obstacleSet h := fun h' ↦ hy (subset_closure h')
      rw [obstaclePsiGrad_of_not_mem hy', ← obstaclePsiGrad_frontier_eq_zero hcont hw_fr]
      exact (h_on_cl x hx w hw_fr.1).trans (mul_le_mul_of_nonneg_left hxw hLψ0)
  · by_cases hy : y ∈ closure (obstacleSet h)
    · obtain ⟨w, hw_fr, hyw⟩ := exists_frontier_point_on_segment hopen hy hx
      have hx' : x ∉ obstacleSet h := fun h' ↦ hx (subset_closure h')
      rw [norm_sub_rev, norm_sub_rev x y, obstaclePsiGrad_of_not_mem hx',
        ← obstaclePsiGrad_frontier_eq_zero hcont hw_fr]
      exact (h_on_cl y hy w hw_fr.1).trans (mul_le_mul_of_nonneg_left hyw hLψ0)
    · have hx' : x ∉ obstacleSet h := fun h' ↦ hx (subset_closure h')
      have hy' : y ∉ obstacleSet h := fun h' ↦ hy (subset_closure h')
      rw [obstaclePsiGrad_of_not_mem hx', obstaclePsiGrad_of_not_mem hy', sub_self, norm_zero]
      exact mul_nonneg hLψ0 (norm_nonneg _)

/-- Sharpness counterexample for boundedness: for the unbounded obstacle
`O = (0, ∞) = {z : ℝ | ∀ i : Fin 2, 0 < z}` with linear `C^{1,1}` constraints `h _ z = z`,
`obstaclePsi h` has cubic gradient `2 * z ^ 3` on `(0, ∞)` and therefore is not globally
`C^{1,1}`. -/
theorem not_exists_hasLipschitzGrad_obstaclePsi_unbounded :
    ¬ ∃ L : ℝ, TauCeti.HasLipschitzGrad L
      (obstaclePsi (fun (_ : Fin 2) (z : ℝ) ↦ z))
      (obstaclePsiGrad (fun (_ : Fin 2) (z : ℝ) ↦ z) (fun (_ : Fin 2) (_ : ℝ) ↦ (1 : ℝ))) := by
  rintro ⟨L, hL⟩
  set z : ℝ := max L 1
  have hz0 : 0 < z := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  have hmem : z ∈ obstacleSet (fun (_ : Fin 2) (x : ℝ) ↦ x) := fun _ ↦ hz0
  have hnot0 : (0 : ℝ) ∉ obstacleSet (fun (_ : Fin 2) (x : ℝ) ↦ x) := by
    rw [mem_obstacleSet_iff]
    push Not
    exact ⟨0, le_rfl⟩
  have hgz : obstaclePsiGrad (fun (_ : Fin 2) (x : ℝ) ↦ x) (fun _ _ ↦ (1 : ℝ)) z = 2 * z ^ 3 := by
    rw [obstaclePsiGrad_of_mem hmem]
    simp
    ring
  have hg0 : obstaclePsiGrad (fun (_ : Fin 2) (x : ℝ) ↦ x) (fun _ _ ↦ (1 : ℝ)) 0 = 0 :=
    obstaclePsiGrad_of_not_mem hnot0
  have hlip := hL.lipschitz z 0
  rw [hgz, hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * z ^ 3), abs_of_pos hz0] at hlip
  have hz1 : 1 ≤ z := le_max_right L 1
  have hLz : L ≤ z := le_max_left L 1
  have hz2 : z ≤ z ^ 2 := by nlinarith
  nlinarith

end ObstacleCalculus

/-! ### Ellipsoidal and polyhedral obstacles on Euclidean space -/

section SpecialObstacles

/-- Quadratic constraint function `h(z) = 1 - (z - c)ᵀ Q (z - c)` for an ellipsoidal obstacle. -/
def ellipsoidObstacleFun {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    (Q : Matrix (Fin d) (Fin d) ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 - (z.ofLp - c.ofLp) ⬝ᵥ (Q *ᵥ (z.ofLp - c.ofLp))

/-- Defining formula for `Papers.arxiv_1904_10546.ellipsoidObstacleFun`. -/
theorem ellipsoidObstacleFun_def {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    (Q : Matrix (Fin d) (Fin d) ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ellipsoidObstacleFun c Q z = 1 - (z.ofLp - c.ofLp) ⬝ᵥ (Q *ᵥ (z.ofLp - c.ofLp)) := rfl

/-- Open ellipsoidal/quadratic obstacle `{z | 1 - (z - c)ᵀ Q (z - c) > 0}`. -/
def ellipsoidObstacleSet {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    (Q : Matrix (Fin d) (Fin d) ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  obstacleSet (fun _ : Fin 1 ↦ ellipsoidObstacleFun c Q)

/-- Defining formula for `Papers.arxiv_1904_10546.ellipsoidObstacleSet`. -/
theorem ellipsoidObstacleSet_def {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    (Q : Matrix (Fin d) (Fin d) ℝ) :
    ellipsoidObstacleSet c Q = obstacleSet (fun _ : Fin 1 ↦ ellipsoidObstacleFun c Q) := rfl

/-- Membership characterization for `Papers.arxiv_1904_10546.ellipsoidObstacleSet`. -/
@[simp, grind =]
theorem mem_ellipsoidObstacleSet_iff {d : ℕ} {c : EuclideanSpace ℝ (Fin d)}
    {Q : Matrix (Fin d) (Fin d) ℝ} {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ ellipsoidObstacleSet c Q ↔ 0 < ellipsoidObstacleFun c Q z := by
  simp [ellipsoidObstacleSet_def]

/-- Equality reformulation for a quadratic/ellipsoidal obstacle:
`[1 - (z - c)ᵀ Q (z - c)]_+^2 = 0` if and only if `z ∉ ellipsoidObstacleSet c Q`. -/
@[grind =]
theorem posPartSq_ellipsoidObstacleFun_eq_zero_iff {d : ℕ} {c : EuclideanSpace ℝ (Fin d)}
    {Q : Matrix (Fin d) (Fin d) ℝ} {z : EuclideanSpace ℝ (Fin d)} :
    posPartSq (ellipsoidObstacleFun c Q z) = 0 ↔ z ∉ ellipsoidObstacleSet c Q := by
  rw [posPartSq_eq_zero_iff, mem_ellipsoidObstacleSet_iff, not_lt]

private lemma euclideanSpace_inner_toEuclideanLin {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, Matrix.toEuclideanLin Q v⟫ = u.ofLp ⬝ᵥ (Q *ᵥ v.ofLp) := by
  rw [PiLp.inner_apply]
  simp only [dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply,
    conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact mul_comm _ _

/-- For any symmetric matrix `Q`, the quadratic obstacle function
`z ↦ 1 - (z - c)ᵀ Q (z - c)` is globally `C^{1,1}` with gradient
`z ↦ (-2 : ℝ) • Matrix.toEuclideanLin Q (z - c)` and Lipschitz constant
`2 * ‖(Matrix.toEuclideanLin Q).toContinuousLinearMap‖`. -/
theorem hasLipschitzGrad_ellipsoidObstacleFun {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) :
    TauCeti.HasLipschitzGrad (2 * ‖(Matrix.toEuclideanLin Q).toContinuousLinearMap‖)
      (ellipsoidObstacleFun c Q)
      (fun z ↦ (-2 : ℝ) • Matrix.toEuclideanLin Q (z - c)) := by
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Matrix.toEuclideanLin Q).toContinuousLinearMap
  have hT_apply : ∀ u : EuclideanSpace ℝ (Fin d), T u = Matrix.toEuclideanLin Q u := fun _ ↦ rfl
  have hT_symm : ∀ u v : EuclideanSpace ℝ (Fin d), ⟪T u, v⟫ = ⟪u, T v⟫ := fun u v ↦ by
    rw [real_inner_comm v (T u), hT_apply, hT_apply, euclideanSpace_inner_toEuclideanLin,
      euclideanSpace_inner_toEuclideanLin, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hQ.eq, dotProduct_comm]
  have hf_eq : ellipsoidObstacleFun c Q = fun z ↦ 1 - ⟪z - c, T (z - c)⟫ := by
    ext z
    rw [ellipsoidObstacleFun_def, hT_apply, euclideanSpace_inner_toEuclideanLin]
    rfl
  refine ⟨by positivity, fun z ↦ ?_, fun x y ↦ ?_⟩
  · rw [hf_eq]
    have hshift : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ w - c)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) z :=
      (hasFDerivAt_id z).sub_const c
    have hTshift : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ T (w - c)) T z := by
      have hcomp := T.hasFDerivAt.comp z hshift
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using hcomp
    have hsub := (hasFDerivAt_const (1 : ℝ) z).sub (hshift.inner ℝ hTshift)
    refine hsub.congr_fderiv ?_
    ext v
    have h1 : ((0 - fderivInnerCLM ℝ (z - c, T (z - c)) ∘SL
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod T) v : ℝ) =
        -(⟪z - c, T v⟫ + ⟪v, T (z - c)⟫) := by
      simp [fderivInnerCLM_apply]
    rw [h1, innerSL_apply_apply, real_inner_smul_left, ← hT_apply,
      real_inner_comm (T (z - c)) v, ← hT_symm (z - c) v, real_inner_comm v (T (z - c))]
    ring
  · have hsub : (-2 : ℝ) • T (x - c) - (-2 : ℝ) • T (y - c) = (-2 : ℝ) • T (x - y) := by
      rw [← smul_sub, ← map_sub, sub_sub_sub_cancel_right]
    change ‖(-2 : ℝ) • T (x - c) - (-2 : ℝ) • T (y - c)‖ ≤ 2 * ‖T‖ * ‖x - y‖
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (T.le_opNorm (x - y)) (by norm_num)

/-- When `Q` is positive definite, the open ellipsoid `ellipsoidObstacleSet c Q` is bounded. -/
theorem isBounded_ellipsoidObstacleSet_of_posDef {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    Bornology.IsBounded (ellipsoidObstacleSet c Q) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Metric.isBounded_iff_subset_closedBall c]
    refine ⟨0, fun z _ ↦ ?_⟩
    rw [mem_closedBall_iff_norm, Subsingleton.elim z c, sub_self, norm_zero]
  · have hne_sphere : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty := by
      let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
      refine ⟨e0, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right]
      simp [e0]
    let q : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ⟪u, Matrix.toEuclideanLin Q u⟫
    have hq_cont : Continuous q :=
      continuous_id.inner (Matrix.toEuclideanLin Q).toContinuousLinearMap.continuous
    obtain ⟨u0, hu0_mem, hu0_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn hne_sphere
        hq_cont.continuousOn
    have hu0_ne : u0.ofLp ≠ 0 := by
      intro h0
      have hnorm : ‖u0‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu0_mem
      have hu0_zero : u0 = 0 := by ext i; exact congr_fun h0 i
      rw [hu0_zero, norm_zero] at hnorm
      norm_num at hnorm
    have hlam_pos : 0 < q u0 := by
      dsimp only [q]
      rw [euclideanSpace_inner_toEuclideanLin]
      simpa using hQ.dotProduct_mulVec_pos hu0_ne
    set lam : ℝ := q u0
    rw [Metric.isBounded_iff_subset_closedBall c]
    refine ⟨Real.sqrt (1 / lam), fun z hz ↦ ?_⟩
    rw [mem_closedBall_iff_norm]
    have hpos : 0 < ellipsoidObstacleFun c Q z := mem_ellipsoidObstacleSet_iff.mp hz
    rw [ellipsoidObstacleFun_def] at hpos
    have hq_lt : q (z - c) < 1 := by
      dsimp only [q]
      rw [euclideanSpace_inner_toEuclideanLin]
      change (z.ofLp - c.ofLp) ⬝ᵥ (Q *ᵥ (z.ofLp - c.ofLp)) < 1
      linarith
    by_cases hzc : z - c = 0
    · rw [hzc, norm_zero]
      exact Real.sqrt_nonneg _
    · have hnorm_pos : 0 < ‖z - c‖ := norm_pos_iff.mpr hzc
      let u : EuclideanSpace ℝ (Fin d) := (‖z - c‖⁻¹) • (z - c)
      have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        dsimp only [u]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne']
      have hlam_le : lam ≤ q u := hu0_min hu_mem
      have hq_scale : q u = (‖z - c‖ ^ 2)⁻¹ * q (z - c) := by
        dsimp only [q, u]
        rw [map_smul, real_inner_smul_left, real_inner_smul_right]
        field_simp [hnorm_pos.ne']
      have hsq_le : lam * ‖z - c‖ ^ 2 ≤ q (z - c) := by
        rw [hq_scale] at hlam_le
        have hpos2 : 0 < ‖z - c‖ ^ 2 := sq_pos_of_pos hnorm_pos
        have hmul := mul_le_mul_of_nonneg_right hlam_le hpos2.le
        have hcancel : (‖z - c‖ ^ 2)⁻¹ * q (z - c) * ‖z - c‖ ^ 2 = q (z - c) := by
          field_simp [hpos2.ne']
        rwa [hcancel] at hmul
      have hnorm_sq_le : ‖z - c‖ ^ 2 ≤ 1 / lam := by
        rw [le_div_iff₀ hlam_pos]
        linarith
      exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hnorm_sq_le

/-- For any positive-definite matrix `Q`, the smooth obstacle penalty `obstaclePsi` associated with
the ellipsoidal obstacle `ellipsoidObstacleSet c Q` is globally `C^{1,1}`. -/
theorem exists_hasLipschitzGrad_obstaclePsi_ellipsoid_of_posDef {d : ℕ}
    (c : EuclideanSpace ℝ (Fin d)) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    ∃ Lψ : ℝ, TauCeti.HasLipschitzGrad Lψ
      (obstaclePsi (fun _ : Fin 1 ↦ ellipsoidObstacleFun c Q))
      (obstaclePsiGrad (fun _ : Fin 1 ↦ ellipsoidObstacleFun c Q)
        (fun _ z ↦ (-2 : ℝ) • Matrix.toEuclideanLin Q (z - c))) := by
  have hsymm : Q.IsSymm := hQ.isHermitian
  exact exists_hasLipschitzGrad_obstaclePsi_of_isBounded
    (fun _ ↦ hasLipschitzGrad_ellipsoidObstacleFun c hsymm)
    (isBounded_ellipsoidObstacleSet_of_posDef c hQ)

/-- Affine half-space constraint `h_i(z) = b_i - ⟪a_i, z⟫` for a polyhedral obstacle. -/
def polyhedralObstacleFun {d m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d))
    (b : Fin m → ℝ) (i : Fin m) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  b i - ⟪a i, z⟫

/-- Defining formula for `Papers.arxiv_1904_10546.polyhedralObstacleFun`. -/
theorem polyhedralObstacleFun_def {d m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d))
    (b : Fin m → ℝ) (i : Fin m) (z : EuclideanSpace ℝ (Fin d)) :
    polyhedralObstacleFun a b i z = b i - ⟪a i, z⟫ := rfl

/-- Open polyhedral obstacle `{z | ∀ i, b_i - ⟪a_i, z⟫ > 0}`. -/
def polyhedralObstacleSet {d m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d))
    (b : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  obstacleSet (polyhedralObstacleFun a b)

/-- Defining formula for `Papers.arxiv_1904_10546.polyhedralObstacleSet`. -/
theorem polyhedralObstacleSet_def {d m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d))
    (b : Fin m → ℝ) :
    polyhedralObstacleSet a b = obstacleSet (polyhedralObstacleFun a b) := rfl

/-- Membership characterization for `Papers.arxiv_1904_10546.polyhedralObstacleSet`. -/
@[simp, grind =]
theorem mem_polyhedralObstacleSet_iff {d m : ℕ} {a : Fin m → EuclideanSpace ℝ (Fin d)}
    {b : Fin m → ℝ} {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ polyhedralObstacleSet a b ↔ ∀ i : Fin m, 0 < b i - ⟪a i, z⟫ := Iff.rfl

/-- Equality reformulation for a polyhedral obstacle:
`∏ i, [b_i - ⟪a_i, z⟫]_+^2 = 0` if and only if `z ∉ polyhedralObstacleSet a b`. -/
@[simp]
theorem prod_posPartSq_polyhedral_eq_zero_iff {d m : ℕ} {a : Fin m → EuclideanSpace ℝ (Fin d)}
    {b : Fin m → ℝ} {z : EuclideanSpace ℝ (Fin d)} :
    ∏ i : Fin m, posPartSq (b i - ⟪a i, z⟫) = 0 ↔ z ∉ polyhedralObstacleSet a b := by
  have h := obstaclePsi_eq_zero_iff_not_mem (h := polyhedralObstacleFun a b) (z := z)
  rw [obstaclePsi_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0)] at h
  simpa only [polyhedralObstacleFun_def, polyhedralObstacleSet_def] using h

/-- Each affine constraint `z ↦ b_i - ⟪a_i, z⟫` is `0`-smooth (`C^{1,1}_0`) with constant
gradient `-a_i`. -/
theorem hasLipschitzGrad_polyhedralObstacleFun {d m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ) (i : Fin m) :
    TauCeti.HasLipschitzGrad 0 (polyhedralObstacleFun a b i) (fun _ ↦ -a i) := by
  refine ⟨le_rfl, fun z ↦ ?_, fun x y ↦ by simp⟩
  have hfun : polyhedralObstacleFun a b i = fun w ↦ b i - innerSL ℝ (a i) w :=
    funext fun w ↦ by rw [polyhedralObstacleFun_def, innerSL_apply_apply]
  rw [hfun]
  have hd := (hasFDerivAt_const (b i) z).sub (innerSL ℝ (a i)).hasFDerivAt
  refine hd.congr_fderiv ?_
  ext v
  simp

/-- For any bounded polyhedral obstacle `polyhedralObstacleSet a b`, the smooth obstacle penalty
`obstaclePsi` is globally `C^{1,1}` with gradient `obstaclePsiGrad`. -/
theorem exists_hasLipschitzGrad_obstaclePsi_polyhedral_of_isBounded {d m : ℕ}
    {a : Fin m → EuclideanSpace ℝ (Fin d)} {b : Fin m → ℝ}
    (hbdd : Bornology.IsBounded (polyhedralObstacleSet a b)) :
    ∃ Lψ : ℝ, TauCeti.HasLipschitzGrad Lψ
      (obstaclePsi (polyhedralObstacleFun a b))
      (obstaclePsiGrad (polyhedralObstacleFun a b) (fun i _ ↦ -a i)) :=
  exists_hasLipschitzGrad_obstaclePsi_of_isBounded
    (fun i ↦ hasLipschitzGrad_polyhedralObstacleFun a b i) hbdd

end SpecialObstacles

end Papers.arxiv_1904_10546

end

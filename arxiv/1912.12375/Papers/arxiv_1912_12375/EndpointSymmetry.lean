module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Dods and Corey Shanbrom,
   "Self-similarity in the Kepler-Heisenberg problem", arXiv:1912.12375v2
   (https://arxiv.org/abs/1912.12375v2), J. Nonlinear Sci. 31 (2021),
   DOI: 10.1007/s00332-021-09709-1. Original work copyright (c) 2019-2021 Victor Dods and
   Corey Shanbrom, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 at
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1912_12375.Coordinates

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Momentum Bounds and Endpoint Symmetry for Zero-Energy Orbits

Formalization of the pointwise and uniform dilational-momentum bounds, zero-energy quadratic
momentum constraints, alternation of inclination-angle velocities across consecutive equatorial
crossings, endpoint symmetry under Carnot dilations and $z$-axis rotations, and fundamental-pair
extraction for general $A$-orbits from Section 5.1 of Victor Dods and Corey Shanbrom,
*Self-similarity in the Kepler-Heisenberg problem* (`arXiv:1912.12375v2`), proved under standard
Lean axioms.

## Main declarations

- **Zero-energy quadratic constraints and discriminant**:
  `keplerHeisenbergH_eq_zero_iff_coordQuadraticForm`, `coordQuadraticForm_eq_of_zero_energy`,
  `cos_mul_coordQuadraticForm`, `zero_energy_sum_sq_eq`, `jBoundsDiscriminant`,
  `jBoundsDiscriminant_nonneg_of_zero_energy`, `coordPu_eq_of_zero_energy`,
  `jBoundsDiscriminant_eq_zero_iff`, `jBoundsDiscriminant_paper_root_ne_zero`,
  `jBoundsDiscriminant_paper_root_counterexample`.
- **Pointwise and uniform dilational-momentum bounds**:
  `coordPs_sharp_bounds_of_zero_energy`, `coordPs_bounds_of_zero_energy`,
  `coordPs_bounds_of_isAOrbit`, `abs_dilMom_le_of_zero_z`, `dilMom_sq_le_of_zero_z`,
  `abs_dilMom_le_of_isAOrbit`, `dilMom_sq_le_of_isAOrbit`.
- **Equatorial crossings and endpoint symmetry**:
  `two_mul_coordPu_add_coordPtheta_sq_of_zero_z`, `coordPu_eq_of_zero_z`,
  `coordPu_eq_of_dilMom_sq_eq`, `coordPu_eq_of_abs_dilMom_eq`,
  `coordPu_eq_of_isConsecutiveZeros`, `endpoint_eq_of_coordPu_eq`,
  `endpoint_eq_zAxisRotation_carnotDilation`.
- **Discrete-zero and fundamental-pair extraction on $A$-orbits**:
  `exists_isConsecutiveZeros_of_isAOrbit_of_lt`, `exists_fundamental_pair_of_isAOrbit`.

## Source correspondence

Read against `self_sim_jnls_revision.tex`:
- Section 5.1, Lemma 5.1 (lines 445–529):
  `keplerHeisenbergH_eq_zero_iff_coordQuadraticForm`, `zero_energy_sum_sq_eq`,
  `jBoundsDiscriminant`, `coordPu_eq_of_zero_energy`, `jBoundsDiscriminant_eq_zero_iff`,
  `coordPs_sharp_bounds_of_zero_energy`, `coordPs_bounds_of_zero_energy`,
  `coordPs_bounds_of_isAOrbit`.
- Section 5.1, Proposition 5.2 (lines 531–537):
  `abs_dilMom_le_of_zero_z`, `dilMom_sq_le_of_zero_z`, `abs_dilMom_le_of_isAOrbit`,
  `dilMom_sq_le_of_isAOrbit`.
- Section 5.1, Lemma 5.3 (lines 543–639):
  `two_mul_coordPu_add_coordPtheta_sq_of_zero_z`, `coordPu_eq_of_zero_z`,
  `coordPu_eq_of_dilMom_sq_eq`, `coordPu_eq_of_abs_dilMom_eq`,
  `coordPu_eq_of_isConsecutiveZeros`, `endpoint_eq_of_coordPu_eq`,
  `endpoint_eq_zAxisRotation_carnotDilation`, `exists_isConsecutiveZeros_of_isAOrbit_of_lt`,
  `exists_fundamental_pair_of_isAOrbit`.

## Implementation notes

In `self_sim_jnls_revision.tex` (proof of Lemma 5.1, lines 513–515), setting the discriminant
$\Delta(p_s) = \frac{1}{4\pi}\cos u - (\cos u\, p_s + \sin u\, p_\theta)^2$ equal to zero is
written as $p_s = -\tan u\, p_\theta \pm \sqrt{2\tan^2 u\, p_\theta^2 + \frac{1}{4\pi\cos u}}$.
Because $(\cos u\, p_s + \sin u\, p_\theta)^2 = \cos^2 u\,(p_s + \tan u\, p_\theta)^2$, the exact
roots of $\Delta(p_s) = 0$ are $p_s = -\tan u\, p_\theta \pm \sqrt{\frac{1}{4\pi\cos u}}$
(`jBoundsDiscriminant_eq_zero_iff`), whereas the displayed expression evaluates $\Delta(p_s)$ to
$-2\sin^2 u\, p_\theta^2 \neq 0$ whenever $\tan u \neq 0$ and $p_\theta \neq 0$
(`jBoundsDiscriminant_paper_root_ne_zero`, `jBoundsDiscriminant_paper_root_counterexample`). Since
$2\tan^2 u\, p_\theta^2 \geq 0$, the weaker inequality stated in Lemma 5.1 (lines 446–450) remains
true and follows from `coordPs_sharp_bounds_of_zero_energy`. See `README.md`
(`## Formalization Notes`).
-/

public section

noncomputable section

open Filter Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_1912_12375

/-! ### Zero-energy quadratic momentum identity and discriminant -/

/-- On `offZAxisDomain`, `keplerHeisenbergH z = 0` holds if and only if the adapted momentum
quadratic form equals $1 / (4\pi)$. -/
theorem keplerHeisenbergH_eq_zero_iff_coordQuadraticForm {z : PhaseSpace}
    (hz : z ∈ offZAxisDomain) :
    keplerHeisenbergH z = 0 ↔
      coordQuadraticForm (coordU z) (coordPs z) (coordPtheta z) (coordPu z) =
        1 / (4 * Real.pi) := by
  rw [keplerHeisenbergH_eq_coordForm hz,
    mul_eq_zero, or_iff_right (mul_ne_zero (by norm_num) (Real.exp_pos _).ne'), sub_eq_zero]

/-- On `offZAxisDomain`, zero energy implies `coordQuadraticForm = 1 / (4 * Real.pi)`. -/
theorem coordQuadraticForm_eq_of_zero_energy {z : PhaseSpace} (hz : z ∈ offZAxisDomain)
    (hH : keplerHeisenbergH z = 0) :
    coordQuadraticForm (coordU z) (coordPs z) (coordPtheta z) (coordPu z) = 1 / (4 * Real.pi) :=
  (keplerHeisenbergH_eq_zero_iff_coordQuadraticForm hz).1 hH

/-- Multiplying `coordQuadraticForm` by $\cos u$ completes the square in $(p_u, p_s, p_\theta)$
whenever $\cos u \neq 0$. -/
theorem cos_mul_coordQuadraticForm {u : ℝ} (hcos : Real.cos u ≠ 0) (p_s p_theta p_u : ℝ) :
    Real.cos u * coordQuadraticForm u p_s p_theta p_u =
      Real.cos u ^ 2 * (2 * p_u + p_theta) ^ 2 +
        (Real.cos u * p_s + Real.sin u * p_theta) ^ 2 := by
  rw [coordQuadraticForm_def]
  have hinv : Real.cos u * ((Real.cos u)⁻¹ * p_theta ^ 2) = p_theta ^ 2 := by
    rw [← mul_assoc, mul_inv_cancel₀ hcos, one_mul]
  linear_combination hinv - p_theta ^ 2 * Real.cos_sq_add_sin_sq u

/-- Sum-of-squares form of the zero-energy constraint in adapted coordinates on
`offZAxisDomain`. -/
theorem zero_energy_sum_sq_eq {z : PhaseSpace} (hz : z ∈ offZAxisDomain)
    (hH : keplerHeisenbergH z = 0) :
    Real.cos (coordU z) ^ 2 * (2 * coordPu z + coordPtheta z) ^ 2 +
        (Real.cos (coordU z) * coordPs z + Real.sin (coordU z) * coordPtheta z) ^ 2 =
      Real.cos (coordU z) / (4 * Real.pi) := by
  rw [← cos_mul_coordQuadraticForm (cos_coordU_pos z).ne',
    coordQuadraticForm_eq_of_zero_energy hz hH]; ring

/-- Discriminant $\Delta(p_s) = \frac{1}{4\pi}\cos u - (\cos u\, p_s + \sin u\, p_\theta)^2$ of
the zero-energy quadratic equation in $p_u$. -/
def jBoundsDiscriminant (u p_s p_theta : ℝ) : ℝ :=
  (1 / (4 * Real.pi)) * Real.cos u - (Real.cos u * p_s + Real.sin u * p_theta) ^ 2

/-- Unfolding `jBoundsDiscriminant`. -/
theorem jBoundsDiscriminant_def (u p_s p_theta : ℝ) :
    jBoundsDiscriminant u p_s p_theta =
      (1 / (4 * Real.pi)) * Real.cos u - (Real.cos u * p_s + Real.sin u * p_theta) ^ 2 := by rfl

private lemma cos_sq_mul_two_mul_coordPu_sq_eq_discriminant {z : PhaseSpace}
    (hz : z ∈ offZAxisDomain) (hH : keplerHeisenbergH z = 0) :
    (Real.cos (coordU z) * (2 * coordPu z + coordPtheta z)) ^ 2 =
      jBoundsDiscriminant (coordU z) (coordPs z) (coordPtheta z) := by
  rw [jBoundsDiscriminant_def]; linear_combination zero_energy_sum_sq_eq hz hH

/-- On `offZAxisDomain`, zero energy implies nonnegativity of `jBoundsDiscriminant`. -/
theorem jBoundsDiscriminant_nonneg_of_zero_energy {z : PhaseSpace}
    (hz : z ∈ offZAxisDomain) (hH : keplerHeisenbergH z = 0) :
    0 ≤ jBoundsDiscriminant (coordU z) (coordPs z) (coordPtheta z) := by
  rw [← cos_sq_mul_two_mul_coordPu_sq_eq_discriminant hz hH]; exact sq_nonneg _

/-- Quadratic-formula branches for `coordPu z` in terms of `jBoundsDiscriminant` on
`offZAxisDomain` at zero energy. -/
theorem coordPu_eq_of_zero_energy {z : PhaseSpace} (hz : z ∈ offZAxisDomain)
    (hH : keplerHeisenbergH z = 0) :
    coordPu z =
        (-Real.cos (coordU z) * coordPtheta z +
          Real.sqrt (jBoundsDiscriminant (coordU z) (coordPs z) (coordPtheta z))) /
          (2 * Real.cos (coordU z)) ∨
      coordPu z =
        (-Real.cos (coordU z) * coordPtheta z -
          Real.sqrt (jBoundsDiscriminant (coordU z) (coordPs z) (coordPtheta z))) /
          (2 * Real.cos (coordU z)) := by
  have h2cos : 2 * Real.cos (coordU z) ≠ 0 := mul_ne_zero two_ne_zero (cos_coordU_pos z).ne'
  have hsq : (Real.cos (coordU z) * (2 * coordPu z + coordPtheta z)) ^ 2 =
      Real.sqrt (jBoundsDiscriminant (coordU z) (coordPs z) (coordPtheta z)) ^ 2 := by
    rw [cos_sq_mul_two_mul_coordPu_sq_eq_discriminant hz hH,
      Real.sq_sqrt (jBoundsDiscriminant_nonneg_of_zero_energy hz hH)]
  exact (sq_eq_sq_iff_eq_or_eq_neg.1 hsq).imp
    (fun h ↦ (eq_div_iff h2cos).2 (by linarith)) (fun h ↦ (eq_div_iff h2cos).2 (by linarith))

/-- Exact root characterization of `jBoundsDiscriminant u p_s p_theta = 0` when $\cos u > 0$. -/
theorem jBoundsDiscriminant_eq_zero_iff {u : ℝ} (hcos : 0 < Real.cos u) (p_s p_theta : ℝ) :
    jBoundsDiscriminant u p_s p_theta = 0 ↔
      p_s = -Real.tan u * p_theta + Real.sqrt (1 / (4 * Real.pi * Real.cos u)) ∨
        p_s = -Real.tan u * p_theta - Real.sqrt (1 / (4 * Real.pi * Real.cos u)) := by
  have hcos_ne : Real.cos u ≠ 0 := hcos.ne'
  have hcos_sq_ne : Real.cos u ^ 2 ≠ 0 := (sq_pos_of_pos hcos).ne'
  have hrad : 0 ≤ 1 / (4 * Real.pi * Real.cos u) := by have := Real.pi_pos; positivity
  have hlin : Real.cos u * p_s + Real.sin u * p_theta =
      Real.cos u * (p_s + Real.tan u * p_theta) := by rw [Real.tan_eq_sin_div_cos]; field_simp
  rw [jBoundsDiscriminant_def, sub_eq_zero, eq_comm, hlin, mul_pow]
  have hdiv :
      Real.cos u ^ 2 * (p_s + Real.tan u * p_theta) ^ 2 = (1 / (4 * Real.pi)) * Real.cos u ↔
        (p_s + Real.tan u * p_theta) ^ 2 = Real.sqrt (1 / (4 * Real.pi * Real.cos u)) ^ 2 := by
    rw [Real.sq_sqrt hrad]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; field_simp⟩
    rw [(eq_div_iff hcos_sq_ne).2 (show (p_s + Real.tan u * p_theta) ^ 2 * Real.cos u ^ 2 =
      (1 / (4 * Real.pi)) * Real.cos u by linarith)]; field_simp
  rw [hdiv, sq_eq_sq_iff_eq_or_eq_neg]
  exact ⟨fun h ↦ h.imp (fun h1 ↦ by linarith) (fun h2 ↦ by linarith),
    fun h ↦ h.imp (fun h1 ↦ by linarith) (fun h2 ↦ by linarith)⟩

/-- Whenever $\cos u > 0$, $\tan u \neq 0$, and $p_\theta \neq 0$, the two expressions
$-\tan u\, p_\theta \pm \sqrt{2\tan^2 u\, p_\theta^2 + \frac{1}{4\pi\cos u}}$ evaluate
`jBoundsDiscriminant` to $-2\sin^2 u\, p_\theta^2 \neq 0$. -/
theorem jBoundsDiscriminant_paper_root_ne_zero {u p_theta : ℝ}
    (hcos : 0 < Real.cos u) (htan : Real.tan u ≠ 0) (hp : p_theta ≠ 0) :
    let r := Real.sqrt (2 * Real.tan u ^ 2 * p_theta ^ 2 + 1 / (4 * Real.pi * Real.cos u))
    jBoundsDiscriminant u (-Real.tan u * p_theta + r) p_theta =
        -2 * Real.sin u ^ 2 * p_theta ^ 2 ∧
      jBoundsDiscriminant u (-Real.tan u * p_theta - r) p_theta =
        -2 * Real.sin u ^ 2 * p_theta ^ 2 ∧
      jBoundsDiscriminant u (-Real.tan u * p_theta + r) p_theta ≠ 0 ∧
      jBoundsDiscriminant u (-Real.tan u * p_theta - r) p_theta ≠ 0 := by
  intro r
  have hcos_ne : Real.cos u ≠ 0 := hcos.ne'
  have hr_sq : r ^ 2 = 2 * Real.tan u ^ 2 * p_theta ^ 2 + 1 / (4 * Real.pi * Real.cos u) :=
    Real.sq_sqrt (by have := Real.pi_pos; positivity)
  have hval (s : ℝ) (hs : s ^ 2 = r ^ 2) :
      jBoundsDiscriminant u (-Real.tan u * p_theta + s) p_theta =
        -2 * Real.sin u ^ 2 * p_theta ^ 2 := by
    have h1 : Real.cos u * (-Real.tan u * p_theta + s) + Real.sin u * p_theta =
        Real.cos u * s := by rw [Real.tan_eq_sin_div_cos]; field_simp; ring
    rw [jBoundsDiscriminant_def, h1, mul_pow, hs, hr_sq, Real.tan_eq_sin_div_cos]
    field_simp; ring
  have hsin_ne : Real.sin u ≠ 0 := fun h0 ↦ htan (by rw [Real.tan_eq_sin_div_cos, h0, zero_div])
  have hne : -2 * Real.sin u ^ 2 * p_theta ^ 2 ≠ 0 := by
    linarith [mul_pos (mul_pos two_pos (sq_pos_of_ne_zero hsin_ne)) (sq_pos_of_ne_zero hp)]
  have hp_eq := hval r rfl
  have hm_eq : jBoundsDiscriminant u (-Real.tan u * p_theta - r) p_theta =
      -2 * Real.sin u ^ 2 * p_theta ^ 2 := by
    simpa [sub_eq_add_neg] using hval (-r) (neg_sq r)
  exact ⟨hp_eq, hm_eq, hp_eq.symm ▸ hne, hm_eq.symm ▸ hne⟩

/-- Concrete witness `(u, p_theta) = (π / 4, 1)` confirming that
$-\tan u\, p_\theta \pm \sqrt{2\tan^2 u\, p_\theta^2 + \frac{1}{4\pi\cos u}}$ is not a root of
`jBoundsDiscriminant u · p_theta = 0`. -/
theorem jBoundsDiscriminant_paper_root_counterexample :
    let u := Real.pi / 4
    let p_theta : ℝ := 1
    let p_s_plus :=
      -Real.tan u * p_theta +
        Real.sqrt (2 * Real.tan u ^ 2 * p_theta ^ 2 + 1 / (4 * Real.pi * Real.cos u))
    let p_s_minus :=
      -Real.tan u * p_theta -
        Real.sqrt (2 * Real.tan u ^ 2 * p_theta ^ 2 + 1 / (4 * Real.pi * Real.cos u))
    0 < Real.cos u ∧ Real.tan u ≠ 0 ∧ p_theta ≠ 0 ∧
      jBoundsDiscriminant u p_s_plus p_theta ≠ 0 ∧
      jBoundsDiscriminant u p_s_minus p_theta ≠ 0 := by
  intro u p_theta p_s_plus p_s_minus
  have hcos : 0 < Real.cos u := by
    rw [show u = Real.pi / 4 from rfl, Real.cos_pi_div_four]; positivity
  have htan : Real.tan u ≠ 0 := by
    rw [show u = Real.pi / 4 from rfl, Real.tan_pi_div_four]; norm_num
  obtain ⟨_, _, hp_ne, hm_ne⟩ := jBoundsDiscriminant_paper_root_ne_zero hcos htan one_ne_zero
  exact ⟨hcos, htan, one_ne_zero, hp_ne, hm_ne⟩

/-! ### Pointwise and uniform bounds on dilational momentum -/

/-- Sharp pointwise bounds on `coordPs` along the zero-energy hypersurface away from the
$z$-axis. -/
theorem coordPs_sharp_bounds_of_zero_energy {z : PhaseSpace} (hz : z ∈ offZAxisDomain)
    (hH : keplerHeisenbergH z = 0) :
    -Real.tan (coordU z) * coordPtheta z -
        Real.sqrt (1 / (4 * Real.pi * Real.cos (coordU z))) ≤ coordPs z ∧
      coordPs z ≤
        -Real.tan (coordU z) * coordPtheta z +
          Real.sqrt (1 / (4 * Real.pi * Real.cos (coordU z))) := by
  have hcos_pos : 0 < Real.cos (coordU z) := cos_coordU_pos z
  have hcos_ne : Real.cos (coordU z) ≠ 0 := hcos_pos.ne'
  have hdisc := jBoundsDiscriminant_nonneg_of_zero_energy hz hH
  have hlin : Real.cos (coordU z) * coordPs z + Real.sin (coordU z) * coordPtheta z =
      Real.cos (coordU z) * (coordPs z + Real.tan (coordU z) * coordPtheta z) := by
    rw [Real.tan_eq_sin_div_cos]; field_simp
  rw [jBoundsDiscriminant_def, sub_nonneg, hlin, mul_pow] at hdisc
  have hsq_le : (coordPs z + Real.tan (coordU z) * coordPtheta z) ^ 2 ≤
      1 / (4 * Real.pi * Real.cos (coordU z)) := by
    refine ((le_div_iff₀ (sq_pos_of_pos hcos_pos)).2
      (show (coordPs z + Real.tan (coordU z) * coordPtheta z) ^ 2 * Real.cos (coordU z) ^ 2 ≤
        1 / (4 * Real.pi) * Real.cos (coordU z) by linarith)).trans_eq ?_
    field_simp
  have habs := abs_le.1 ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hsq_le))
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

/-- Pointwise bounds on `coordPs` with the $2\tan^2 u\, p_\theta^2$ term on `offZAxisDomain` at
zero energy. -/
theorem coordPs_bounds_of_zero_energy {z : PhaseSpace} (hz : z ∈ offZAxisDomain)
    (hH : keplerHeisenbergH z = 0) :
    -Real.tan (coordU z) * coordPtheta z -
        Real.sqrt (2 * Real.tan (coordU z) ^ 2 * coordPtheta z ^ 2 +
          1 / (4 * Real.pi * Real.cos (coordU z))) ≤ coordPs z ∧
      coordPs z ≤
        -Real.tan (coordU z) * coordPtheta z +
          Real.sqrt (2 * Real.tan (coordU z) ^ 2 * coordPtheta z ^ 2 +
            1 / (4 * Real.pi * Real.cos (coordU z))) := by
  obtain ⟨hlo, hhi⟩ := coordPs_sharp_bounds_of_zero_energy hz hH
  have hle := Real.sqrt_le_sqrt
    (le_add_of_nonneg_left (sq_nonneg (Real.tan (coordU z) * coordPtheta z) |>
      mul_nonneg zero_le_two |>.trans_eq (by ring)) :
      1 / (4 * Real.pi * Real.cos (coordU z)) ≤
        2 * Real.tan (coordU z) ^ 2 * coordPtheta z ^ 2 +
          1 / (4 * Real.pi * Real.cos (coordU z)))
  exact ⟨by linarith, by linarith⟩

/-- Pointwise bounds on `coordPs` along any $A$-orbit. -/
theorem coordPs_bounds_of_isAOrbit {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsAOrbit c I) {t : ℝ} (ht : t ∈ I) :
    -Real.tan (coordU (c t)) * coordPtheta (c t) -
        Real.sqrt (2 * Real.tan (coordU (c t)) ^ 2 * coordPtheta (c t) ^ 2 +
          1 / (4 * Real.pi * Real.cos (coordU (c t)))) ≤ coordPs (c t) ∧
      coordPs (c t) ≤
        -Real.tan (coordU (c t)) * coordPtheta (c t) +
          Real.sqrt (2 * Real.tan (coordU (c t)) ^ 2 * coordPtheta (c t) ^ 2 +
            1 / (4 * Real.pi * Real.cos (coordU (c t)))) :=
  coordPs_bounds_of_zero_energy (hc.2.2.1 t ht) (hc.2.1 t ht)

private lemma sqrt_one_div_four_pi :
    Real.sqrt (1 / (4 * Real.pi)) = 1 / (2 * Real.sqrt Real.pi) := by
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one, show (4 : ℝ) * Real.pi = 2 ^ 2 * Real.pi by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]

private lemma sq_one_div_two_sqrt_pi :
    (1 / (2 * Real.sqrt Real.pi)) ^ 2 = 1 / (4 * Real.pi) := by
  rw [← sqrt_one_div_four_pi, Real.sq_sqrt (by positivity)]

/-- Uniform dilational-momentum bound $|J| \leq \frac{1}{2\sqrt{\pi}}$ along any zero-energy
off-$z$-axis orbit on an order-connected interval that crosses the plane $z = 0$. -/
theorem abs_dilMom_le_of_zero_z {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsKhOrbitOn c I) (hI : I.OrdConnected) (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0)
    (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) (hzero : ∃ t₀ ∈ I, (c t₀).1 2 = 0)
    {t : ℝ} (ht : t ∈ I) :
    |dilMom (c t)| ≤ 1 / (2 * Real.sqrt Real.pi) := by
  obtain ⟨t₀, ht₀, hz₀⟩ := hzero
  obtain ⟨hlo, hhi⟩ := coordPs_bounds_of_zero_energy (hoff t₀ ht₀) (hH t₀ ht₀)
  rw [(coordU_eq_zero_iff (hoff t₀ ht₀)).2 hz₀, Real.tan_zero, Real.cos_zero] at hlo hhi
  simp only [neg_zero, zero_mul, zero_sub, zero_add, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
    mul_one, sqrt_one_div_four_pi] at hlo hhi
  rw [dilMom_eq_of_zero_energy hc hI hH ht ht₀, ← coordPs_def]
  exact abs_le.2 ⟨hlo, hhi⟩

/-- Squared uniform dilational-momentum bound $J^2 \leq \frac{1}{4\pi}$ along any zero-energy
off-$z$-axis orbit on an order-connected interval that crosses the plane $z = 0$. -/
theorem dilMom_sq_le_of_zero_z {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsKhOrbitOn c I) (hI : I.OrdConnected) (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0)
    (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) (hzero : ∃ t₀ ∈ I, (c t₀).1 2 = 0)
    {t : ℝ} (ht : t ∈ I) :
    dilMom (c t) ^ 2 ≤ 1 / (4 * Real.pi) := by
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_dilMom_le_of_zero_z hc hI hH hoff hzero ht) 2
  rwa [sq_abs, sq_one_div_two_sqrt_pi] at hsq

/-- Uniform dilational-momentum bound $|J| \leq \frac{1}{2\sqrt{\pi}}$ along any $A$-orbit. -/
theorem abs_dilMom_le_of_isAOrbit {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsAOrbit c I) {t : ℝ} (ht : t ∈ I) :
    |dilMom (c t)| ≤ 1 / (2 * Real.sqrt Real.pi) := by
  obtain ⟨t₀, ht₀, _, _, _, _, _, _, hz₀, _, _⟩ := hc.2.2.2
  exact abs_dilMom_le_of_zero_z hc.1.2.2.2.1 hc.1.2.1 hc.2.1 hc.2.2.1 ⟨t₀, ht₀, hz₀⟩ ht

/-- Squared uniform dilational-momentum bound $J^2 \leq \frac{1}{4\pi}$ along any $A$-orbit. -/
theorem dilMom_sq_le_of_isAOrbit {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsAOrbit c I) {t : ℝ} (ht : t ∈ I) :
    dilMom (c t) ^ 2 ≤ 1 / (4 * Real.pi) := by
  obtain ⟨t₀, ht₀, _, _, _, _, _, _, hz₀, _, _⟩ := hc.2.2.2
  exact dilMom_sq_le_of_zero_z hc.1.2.2.2.1 hc.1.2.1 hc.2.1 hc.2.2.1 ⟨t₀, ht₀, hz₀⟩ ht

/-! ### Equatorial crossings, velocity sign alternation, and endpoint symmetry -/

/-- At any zero-energy point in `offZAxisDomain` lying in the equatorial plane $z = 0$,
$(2 p_u + p_\theta)^2 = \frac{1}{4\pi} - p_s^2$. -/
theorem two_mul_coordPu_add_coordPtheta_sq_of_zero_z {z : PhaseSpace}
    (hz : z ∈ offZAxisDomain) (hH : keplerHeisenbergH z = 0) (hz2 : z.1 2 = 0) :
    (2 * coordPu z + coordPtheta z) ^ 2 = 1 / (4 * Real.pi) - coordPs z ^ 2 := by
  have hsum := zero_energy_sum_sq_eq hz hH
  rw [(coordU_eq_zero_iff hz).2 hz2, Real.cos_zero, Real.sin_zero] at hsum
  linarith

/-- At any zero-energy point in `offZAxisDomain` with $z = 0$, the momentum `coordPu` takes one of
the two values $-\frac{1}{2} p_\theta \pm \frac{1}{2}\sqrt{\frac{1}{4\pi} - p_s^2}$. -/
theorem coordPu_eq_of_zero_z {z : PhaseSpace} (hz : z ∈ offZAxisDomain)
    (hH : keplerHeisenbergH z = 0) (hz2 : z.1 2 = 0) :
    coordPu z = -(1 / 2 : ℝ) * coordPtheta z +
        (1 / 2 : ℝ) * Real.sqrt (1 / (4 * Real.pi) - coordPs z ^ 2) ∨
      coordPu z = -(1 / 2 : ℝ) * coordPtheta z -
        (1 / 2 : ℝ) * Real.sqrt (1 / (4 * Real.pi) - coordPs z ^ 2) := by
  have hsq_id := two_mul_coordPu_add_coordPtheta_sq_of_zero_z hz hH hz2
  have hsq : (2 * coordPu z + coordPtheta z) ^ 2 =
      Real.sqrt (1 / (4 * Real.pi) - coordPs z ^ 2) ^ 2 := by
    rw [hsq_id, Real.sq_sqrt (by rw [← hsq_id]; exact sq_nonneg _)]
  exact (sq_eq_sq_iff_eq_or_eq_neg.1 hsq).imp (fun h ↦ by linarith) (fun h ↦ by linarith)

/-- When $J^2 = \frac{1}{4\pi}$ along a zero-energy off-$z$-axis orbit on an order-connected
interval, `coordPu` takes the same value $-\frac{1}{2} p_\theta$ at every equatorial crossing. -/
theorem coordPu_eq_of_dilMom_sq_eq {c : ℝ → PhaseSpace} {I : Set ℝ} {t₀ t₂ : ℝ}
    (hc : IsKhOrbitOn c I) (hI : I.OrdConnected) (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0)
    (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) (ht₀ : t₀ ∈ I) (ht₂ : t₂ ∈ I)
    (hz₀ : (c t₀).1 2 = 0) (hz₂ : (c t₂).1 2 = 0) (hJ : dilMom (c t₀) ^ 2 = 1 / (4 * Real.pi)) :
    coordPu (c t₀) = coordPu (c t₂) := by
  have hps₀ : coordPs (c t₀) ^ 2 = 1 / (4 * Real.pi) := by simpa [coordPs_def] using hJ
  have hps₂ : coordPs (c t₂) ^ 2 = 1 / (4 * Real.pi) := by
    rw [coordPs_def, dilMom_eq_of_zero_energy hc hI hH ht₂ ht₀, hJ]
  have hpθ : coordPtheta (c t₀) = coordPtheta (c t₂) := by
    simpa [coordPtheta_def] using angMom_eq_of_isKhOrbitOn hc hI ht₀ ht₂
  have h₀ := two_mul_coordPu_add_coordPtheta_sq_of_zero_z (hoff t₀ ht₀) (hH t₀ ht₀) hz₀
  have h₂ := two_mul_coordPu_add_coordPtheta_sq_of_zero_z (hoff t₂ ht₂) (hH t₂ ht₂) hz₂
  rw [hps₀, sub_self, sq_eq_zero_iff] at h₀
  rw [hps₂, sub_self, sq_eq_zero_iff] at h₂
  linarith

/-- When $|J| = \frac{1}{2\sqrt{\pi}}$ along a zero-energy off-$z$-axis orbit on an
order-connected interval, `coordPu` agrees at any two equatorial crossings. -/
theorem coordPu_eq_of_abs_dilMom_eq {c : ℝ → PhaseSpace} {I : Set ℝ} {t₀ t₂ : ℝ}
    (hc : IsKhOrbitOn c I) (hI : I.OrdConnected) (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0)
    (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) (ht₀ : t₀ ∈ I) (ht₂ : t₂ ∈ I)
    (hz₀ : (c t₀).1 2 = 0) (hz₂ : (c t₂).1 2 = 0)
    (hJ : |dilMom (c t₀)| = 1 / (2 * Real.sqrt Real.pi)) :
    coordPu (c t₀) = coordPu (c t₂) := by
  apply coordPu_eq_of_dilMom_sq_eq hc hI hH hoff ht₀ ht₂ hz₀ hz₂
  rw [← sq_abs, hJ, sq_one_div_two_sqrt_pi]

private lemma deriv_nonneg_nonpos_of_pos_on_Ioo {u : ℝ → ℝ} {a b ua' ub' : ℝ}
    (hab : a < b) (hua : u a = 0) (hub : u b = 0) (hda : HasDerivAt u ua' a)
    (hdb : HasDerivAt u ub' b) (hpos : ∀ t ∈ Set.Ioo a b, 0 < u t) :
    0 ≤ ua' ∧ ub' ≤ 0 := by
  have htend_a : Tendsto (slope u a) (𝓝[>] a) (𝓝 ua') :=
    (hasDerivAt_iff_tendsto_slope.1 hda).mono_left
      (nhdsWithin_mono a fun _ (hx : a < _) ↦ hx.ne')
  have htend_b : Tendsto (slope u b) (𝓝[<] b) (𝓝 ub') :=
    (hasDerivAt_iff_tendsto_slope.1 hdb).mono_left
      (nhdsWithin_mono b fun _ (hx : _ < b) ↦ hx.ne)
  refine ⟨ge_of_tendsto htend_a ?_, le_of_tendsto htend_b ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hab] with t ht
    rw [slope_def_field, hua, sub_zero]; exact div_nonneg (hpos t ht).le (sub_pos.2 ht.1).le
  · filter_upwards [Ioo_mem_nhdsLT hab] with t ht
    rw [slope_def_field, hub, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hpos t ht).le (sub_neg.2 ht.2).le

private lemma deriv_mul_neg_of_consecutive_zeros {u : ℝ → ℝ} {a b ua' ub' : ℝ}
    (hab : a < b) (hcont : ContinuousOn u (Set.Ioo a b)) (hua : u a = 0) (hub : u b = 0)
    (hda : HasDerivAt u ua' a) (hdb : HasDerivAt u ub' b) (hua' : ua' ≠ 0) (hub' : ub' ≠ 0)
    (hne : ∀ t ∈ Set.Ioo a b, u t ≠ 0) :
    ua' * ub' < 0 := by
  let m := (a + b) / 2
  have hm : m ∈ Set.Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hno_opp {x y : ℝ} (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b)
      (hux : u x < 0) (huy : 0 < u y) : False := by
    obtain ⟨z, hz, huz⟩ := isPreconnected_Ioo.intermediate_value₂ hx hy hcont
      (continuousOn_const (c := (0 : ℝ))) hux.le huy.le
    exact hne z hz huz
  rcases lt_or_gt_of_ne (hne m hm) with hum | hum
  · have hall : ∀ t ∈ Set.Ioo a b, 0 < -u t := fun t ht ↦
      (lt_or_gt_of_ne (hne t ht)).elim (fun h ↦ by linarith) (fun h ↦ (hno_opp hm ht hum h).elim)
    obtain ⟨ha_le, hb_ge⟩ := deriv_nonneg_nonpos_of_pos_on_Ioo hab
      (by simp [hua]) (by simp [hub]) hda.neg hdb.neg hall
    exact mul_neg_of_neg_of_pos (lt_of_le_of_ne (by linarith) hua')
      (lt_of_le_of_ne (by linarith) hub'.symm)
  · have hall : ∀ t ∈ Set.Ioo a b, 0 < u t := fun t ht ↦
      (lt_or_gt_of_ne (hne t ht)).elim (fun h ↦ (hno_opp ht hm h hum).elim) id
    obtain ⟨ha_ge, hb_le⟩ := deriv_nonneg_nonpos_of_pos_on_Ioo hab hua hub hda hdb hall
    exact mul_neg_of_pos_of_neg (lt_of_le_of_ne ha_ge hua'.symm) (lt_of_le_of_ne hb_le hub')

private lemma hasDerivAt_coordU_of_zero_z {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsKhOrbitOn c I) {t : ℝ} (ht : t ∈ I) (hoff : c t ∈ offZAxisDomain)
    (hz : (c t).1 2 = 0) :
    HasDerivAt (fun s ↦ coordU (c s))
      (2 * Real.exp (-2 * coordS (c t)) * (2 * coordPu (c t) + coordPtheta (c t))) t := by
  refine (hasDerivAt_coordU hc ht hoff).congr_deriv ?_
  rw [(coordU_eq_zero_iff hoff).2 hz, Real.cos_zero]; ring

private lemma two_mul_coordPu_add_eq_neg_of_adjacent_zeros {c : ℝ → PhaseSpace} {I : Set ℝ}
    {a b : ℝ} (hc : IsKhOrbitOn c I) (hI : I.OrdConnected)
    (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0) (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain)
    (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) (hza : (c a).1 2 = 0) (hzb : (c b).1 2 = 0)
    (hne : ∀ t ∈ Set.Ioo a b, (c t).1 2 ≠ 0) (hpos : 0 < 1 / (4 * Real.pi) - coordPs (c a) ^ 2) :
    2 * coordPu (c a) + coordPtheta (c a) = -(2 * coordPu (c b) + coordPtheta (c b)) := by
  have hps_eq : coordPs (c b) = coordPs (c a) := by
    simpa [coordPs_def] using dilMom_eq_of_zero_energy hc hI hH hb ha
  have hsq_a := two_mul_coordPu_add_coordPtheta_sq_of_zero_z (hoff a ha) (hH a ha) hza
  have hsq_b := two_mul_coordPu_add_coordPtheta_sq_of_zero_z (hoff b hb) (hH b hb) hzb
  rw [hps_eq] at hsq_b
  set va := 2 * coordPu (c a) + coordPtheta (c a)
  set vb := 2 * coordPu (c b) + coordPtheta (c b)
  have hva_ne : va ≠ 0 := fun h0 ↦ by rw [h0, sq, zero_mul] at hsq_a; linarith
  have hvb_ne : vb ≠ 0 := fun h0 ↦ by rw [h0, sq, zero_mul] at hsq_b; linarith
  have hIoo : Set.Ioo a b ⊆ I := fun t ht ↦ hI.out ha hb ⟨ht.1.le, ht.2.le⟩
  have hcont_u : ContinuousOn (fun s ↦ coordU (c s)) (Set.Ioo a b) := fun t ht ↦
    (hasDerivAt_coordU hc (hIoo ht) (hoff t (hIoo ht))).continuousAt.continuousWithinAt
  have hu_ne : ∀ t ∈ Set.Ioo a b, coordU (c t) ≠ 0 := fun t ht ↦
    mt (coordU_eq_zero_iff (hoff t (hIoo ht))).1 (hne t ht)
  have hexp_a : 0 < 2 * Real.exp (-2 * coordS (c a)) := mul_pos two_pos (Real.exp_pos _)
  have hexp_b : 0 < 2 * Real.exp (-2 * coordS (c b)) := mul_pos two_pos (Real.exp_pos _)
  have hmul_neg := deriv_mul_neg_of_consecutive_zeros hab hcont_u
    ((coordU_eq_zero_iff (hoff a ha)).2 hza) ((coordU_eq_zero_iff (hoff b hb)).2 hzb)
    (hasDerivAt_coordU_of_zero_z hc ha (hoff a ha) hza)
    (hasDerivAt_coordU_of_zero_z hc hb (hoff b hb) hzb)
    (mul_ne_zero hexp_a.ne' hva_ne) (mul_ne_zero hexp_b.ne' hvb_ne) hu_ne
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hsq_a.trans hsq_b.symm) with heq | hneg
  · exfalso
    change (2 * Real.exp (-2 * coordS (c a)) * va) *
      (2 * Real.exp (-2 * coordS (c b)) * vb) < 0 at hmul_neg
    rw [← heq] at hmul_neg
    nlinarith [mul_pos hexp_a hexp_b, sq_nonneg va]
  · exact hneg

/-- Across any three consecutive zeros `t₀ < t₁ < t₂` of $z(t)$ along a zero-energy off-$z$-axis
orbit on an order-connected interval, `coordPu (c t₀) = coordPu (c t₂)`. -/
theorem coordPu_eq_of_isConsecutiveZeros {c : ℝ → PhaseSpace} {I : Set ℝ} {t₀ t₁ t₂ : ℝ}
    (hc : IsKhOrbitOn c I) (hI : I.OrdConnected) (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0)
    (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) (hzeros : IsConsecutiveZeros c I t₀ t₁ t₂) :
    coordPu (c t₀) = coordPu (c t₂) := by
  obtain ⟨ht₀, ht₁, ht₂, ht₀₁, ht₁₂, hz₀, hz₁, hz₂, hne₀₁, hne₁₂⟩ := hzeros
  have hsq₀ := two_mul_coordPu_add_coordPtheta_sq_of_zero_z (hoff t₀ ht₀) (hH t₀ ht₀) hz₀
  rcases eq_or_lt_of_le (show 0 ≤ 1 / (4 * Real.pi) - coordPs (c t₀) ^ 2 by
      rw [← hsq₀]; exact sq_nonneg _) with heq | hpos
  · exact coordPu_eq_of_dilMom_sq_eq hc hI hH hoff ht₀ ht₂ hz₀ hz₂
      (by rw [← coordPs_def]; linarith)
  · have hps₁ : coordPs (c t₁) = coordPs (c t₀) := by
      simpa [coordPs_def] using dilMom_eq_of_zero_energy hc hI hH ht₁ ht₀
    have h01 := two_mul_coordPu_add_eq_neg_of_adjacent_zeros hc hI hH hoff
      ht₀ ht₁ ht₀₁ hz₀ hz₁ hne₀₁ hpos
    have h12 := two_mul_coordPu_add_eq_neg_of_adjacent_zeros hc hI hH hoff
      ht₁ ht₂ ht₁₂ hz₁ hz₂ hne₁₂ (hps₁ ▸ hpos)
    have hpθ : coordPtheta (c t₀) = coordPtheta (c t₂) := by
      simpa [coordPtheta_def] using angMom_eq_of_isKhOrbitOn hc hI ht₀ ht₂
    linarith

/-- Whenever two equatorial crossings `t₀, t₂ ∈ I` along a zero-energy off-$z$-axis orbit on an
order-connected interval satisfy `coordPu (c t₀) = coordPu (c t₂)`, `c t₂` is obtained from
`c t₀` by Carnot dilation by $\exp(s(t_2) - s(t_0))$ and $z$-axis rotation by
$\theta(t_2) - \theta(t_0)$. -/
theorem endpoint_eq_of_coordPu_eq {c : ℝ → PhaseSpace} {I : Set ℝ} {t₀ t₂ : ℝ}
    (hc : IsKhOrbitOn c I) (hI : I.OrdConnected) (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0)
    (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) (ht₀ : t₀ ∈ I) (ht₂ : t₂ ∈ I)
    (hz₀ : (c t₀).1 2 = 0) (hz₂ : (c t₂).1 2 = 0) (hpu : coordPu (c t₀) = coordPu (c t₂)) :
    c t₂ =
      zAxisRotation (angleLift c t₀ t₂ - angleLift c t₀ t₀)
        (carnotDilation (Real.exp (coordS (c t₂) - coordS (c t₀))) (c t₀)) := by
  let lam := Real.exp (coordS (c t₂) - coordS (c t₀))
  let phi := angleLift c t₀ t₂ - angleLift c t₀ t₀
  have hs : coordS (c t₀) + Real.log lam = coordS (c t₂) := by
    dsimp [lam]; rw [Real.log_exp]; ring
  have hθ : angleLift c t₀ t₀ + phi = angleLift c t₀ t₂ := by dsimp [phi]; ring
  have hu : coordU (c t₀) = coordU (c t₂) := by
    rw [(coordU_eq_zero_iff (hoff t₀ ht₀)).2 hz₀, (coordU_eq_zero_iff (hoff t₂ ht₂)).2 hz₂]
  have hps : coordPs (c t₀) = coordPs (c t₂) := by
    simpa [coordPs_def] using dilMom_eq_of_zero_energy hc hI hH ht₀ ht₂
  have hpθ : coordPtheta (c t₀) = coordPtheta (c t₂) := by
    simpa [coordPtheta_def] using angMom_eq_of_isKhOrbitOn hc hI ht₀ ht₂
  calc
    c t₂ = chartToPhaseSpace (coordS (c t₂)) (angleLift c t₀ t₂) (coordU (c t₂))
        (coordPs (c t₂)) (coordPtheta (c t₂)) (coordPu (c t₂)) :=
          (chartToPhaseSpace_angleLift hI hc hoff ht₀ ht₂).symm
    _ = chartToPhaseSpace (coordS (c t₀) + Real.log lam) (angleLift c t₀ t₀ + phi)
        (coordU (c t₀)) (coordPs (c t₀)) (coordPtheta (c t₀)) (coordPu (c t₀)) := by
          rw [hs, hθ, hu, hps, hpθ, hpu]
    _ = zAxisRotation phi (carnotDilation lam
        (chartToPhaseSpace (coordS (c t₀)) (angleLift c t₀ t₀) (coordU (c t₀))
          (coordPs (c t₀)) (coordPtheta (c t₀)) (coordPu (c t₀)))) := by
          rw [carnotDilation_chartToPhaseSpace (Real.exp_pos _), zAxisRotation_chartToPhaseSpace]
    _ = zAxisRotation phi (carnotDilation lam (c t₀)) := by
          rw [chartToPhaseSpace_angleLift hI hc hoff ht₀ ht₀]

/-- **Endpoint symmetry across three consecutive equatorial crossings**: for any zero-energy
off-$z$-axis orbit on an order-connected interval with three consecutive zeros `t₀ < t₁ < t₂` of
$z(t)$, $c(t_2) = \rho_\varphi(\delta_\lambda(c(t_0)))$ where $\lambda = \exp(s(t_2) - s(t_0))$
and $\varphi = \theta(t_2) - \theta(t_0)$. -/
theorem endpoint_eq_zAxisRotation_carnotDilation {c : ℝ → PhaseSpace} {I : Set ℝ}
    {t₀ t₁ t₂ : ℝ} (hc : IsKhOrbitOn c I) (hI : I.OrdConnected)
    (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0) (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain)
    (hzeros : IsConsecutiveZeros c I t₀ t₁ t₂) :
    c t₂ =
      zAxisRotation (angleLift c t₀ t₂ - angleLift c t₀ t₀)
        (carnotDilation (Real.exp (coordS (c t₂) - coordS (c t₀))) (c t₀)) :=
  endpoint_eq_of_coordPu_eq hc hI hH hoff hzeros.1 hzeros.2.2.1 hzeros.2.2.2.2.2.1
    hzeros.2.2.2.2.2.2.2.1 (coordPu_eq_of_isConsecutiveZeros hc hI hH hoff hzeros)

/-! ### Discrete equatorial crossings and fundamental pairs for general $A$-orbits -/

private lemma exists_next_zero_of_lt {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsKhOrbitOn c I) (hI : I.OrdConnected) (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0)
    (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b)
    (hza : (c a).1 2 = 0) (hzb : (c b).1 2 = 0)
    (hpos : 0 < 1 / (4 * Real.pi) - coordPs (c a) ^ 2) :
    ∃ a₁ ∈ Set.Ioc a b, (c a₁).1 2 = 0 ∧ ∀ s ∈ Set.Ioo a a₁, (c s).1 2 ≠ 0 := by
  have hsq_a := two_mul_coordPu_add_coordPtheta_sq_of_zero_z (hoff a ha) (hH a ha) hza
  have hva_ne : 2 * coordPu (c a) + coordPtheta (c a) ≠ 0 := fun h0 ↦ by
    rw [h0, sq, zero_mul] at hsq_a; linarith
  have hua'_ne : 2 * Real.exp (-2 * coordS (c a)) * (2 * coordPu (c a) + coordPtheta (c a)) ≠ 0 :=
    mul_ne_zero (mul_pos two_pos (Real.exp_pos _)).ne' hva_ne
  have htend := (hasDerivAt_iff_tendsto_slope.1
    (hasDerivAt_coordU_of_zero_z hc ha (hoff a ha) hza)).mono_left
      (nhdsWithin_mono a fun _ hx ↦ (Set.mem_Ioi.1 hx).ne')
  have hev_ne : ∀ᶠ s in 𝓝[>] a, coordU (c s) ≠ 0 := by
    filter_upwards [htend.eventually_ne hua'_ne] with s hsl h0
    exact hsl (by rw [slope_def_field, h0, (coordU_eq_zero_iff (hoff a ha)).2 hza, sub_zero,
      zero_div])
  obtain ⟨r, hr_gt, hr_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev_ne
  have ha_lt_r : a < r := hr_gt
  let δ := min ((r - a) / 2) ((b - a) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have haδ_lt_r : a + δ < r := by linarith [min_le_left ((r - a) / 2) ((b - a) / 2)]
  have haδ_lt_b : a + δ < b := by linarith [min_le_right ((r - a) / 2) ((b - a) / 2)]
  have hIcc : Set.Icc (a + δ) b ⊆ I := fun t ht ↦ hI.out ha hb ⟨by linarith [ht.1], ht.2⟩
  let Z : Set ℝ := Set.Icc (a + δ) b ∩ {t : ℝ | (c t).1 2 = 0}
  have hZ_bdd : BddBelow Z := ⟨a + δ, fun _ ht ↦ ht.1.1⟩
  have hcont_z : ContinuousOn (fun t ↦ (c t).1 2) (Set.Icc (a + δ) b) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp_continuousOn
      (continuous_fst.comp_continuousOn (hc.continuousOn.mono hIcc))
  have hZ_closed : IsClosed Z :=
    hcont_z.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have ha₁_mem : sInf Z ∈ Z := hZ_closed.csInf_mem ⟨b, ⟨haδ_lt_b.le, le_rfl⟩, hzb⟩ hZ_bdd
  refine ⟨sInf Z, ⟨by linarith [ha₁_mem.1.1], ha₁_mem.1.2⟩, ha₁_mem.2, fun s hs hzs ↦ ?_⟩
  rcases lt_or_ge s (a + δ) with hs_lt | hs_ge
  · have hs_I : s ∈ I := hI.out ha hb ⟨hs.1.le, hs.2.le.trans ha₁_mem.1.2⟩
    exact hr_sub ⟨hs.1, hs_lt.trans haδ_lt_r⟩ ((coordU_eq_zero_iff (hoff s hs_I)).2 hzs)
  · linarith [csInf_le hZ_bdd ⟨⟨hs_ge, hs.2.le.trans ha₁_mem.1.2⟩, hzs⟩, hs.2]

/-- Every $A$-orbit satisfying $|J| < \frac{1}{2\sqrt{\pi}}$ admits three consecutive zeros
`t₀ < t₁ < t₂` of $z(t)$ in `I`. -/
theorem exists_isConsecutiveZeros_of_isAOrbit_of_lt {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsAOrbit c I) {t : ℝ} (ht : t ∈ I)
    (hJ : |dilMom (c t)| < 1 / (2 * Real.sqrt Real.pi)) :
    ∃ t₀ t₁ t₂, IsConsecutiveZeros c I t₀ t₁ t₂ := by
  obtain ⟨⟨_, hI, _, horb, _⟩, hH, hoff, a₀, ha₀, b₁, hb₁, b₂, hb₂,
    hab₀₁, hab₁₂, hza₀, hzb₁, hzb₂⟩ := hc
  have hJ_pos : ∀ s ∈ I, 0 < 1 / (4 * Real.pi) - coordPs (c s) ^ 2 := fun s hs ↦ by
    have hlt_sq := pow_lt_pow_left₀ hJ (abs_nonneg _) (by norm_num : 2 ≠ 0)
    rw [sq_abs, sq_one_div_two_sqrt_pi, ← dilMom_eq_of_zero_energy horb hI hH hs ht,
      ← coordPs_def] at hlt_sq
    exact sub_pos.2 hlt_sq
  obtain ⟨a₁, ⟨ha₀₁, ha₁_le⟩, hza₁, hne₀₁⟩ :=
    exists_next_zero_of_lt horb hI hH hoff ha₀ hb₁ hab₀₁ hza₀ hzb₁ (hJ_pos a₀ ha₀)
  have ha₁_I : a₁ ∈ I := hI.out ha₀ hb₁ ⟨ha₀₁.le, ha₁_le⟩
  obtain ⟨a₂, ⟨ha₁₂, ha₂_le⟩, hza₂, hne₁₂⟩ := exists_next_zero_of_lt horb hI hH hoff
    ha₁_I hb₂ (ha₁_le.trans_lt hab₁₂) hza₁ hzb₂ (hJ_pos a₁ ha₁_I)
  exact ⟨a₀, a₁, a₂, ha₀, ha₁_I, hI.out ha₁_I hb₂ ⟨ha₁₂.le, ha₂_le⟩,
    ha₀₁, ha₁₂, hza₀, hza₁, hza₂, hne₀₁, hne₁₂⟩

/-- **Existence of a self-similar fundamental pair for every $A$-orbit**: for any $A$-orbit `c` on
`I`, there exist times `t₀ < t₂` in `I` with $z(t_0) = z(t_2) = 0$, $p_u(t_0) = p_u(t_2)$, and
$c(t_2) = \rho_\varphi(\delta_\lambda(c(t_0)))$ for $\lambda = \exp(s(t_2) - s(t_0))$ and
$\varphi = \theta(t_2) - \theta(t_0)$. -/
theorem exists_fundamental_pair_of_isAOrbit {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsAOrbit c I) :
    ∃ t₀ ∈ I, ∃ t₂ ∈ I, t₀ < t₂ ∧ (c t₀).1 2 = 0 ∧ (c t₂).1 2 = 0 ∧
      coordPu (c t₀) = coordPu (c t₂) ∧
      c t₂ =
        zAxisRotation (angleLift c t₀ t₂ - angleLift c t₀ t₀)
          (carnotDilation (Real.exp (coordS (c t₂) - coordS (c t₀))) (c t₀)) := by
  have horb := hc.1.2.2.2.1; have hI := hc.1.2.1; have hH := hc.2.1; have hoff := hc.2.2.1
  obtain ⟨a₀, ha₀, _, _, b₂, hb₂, hab₀₁, hab₁₂, hza₀, _, hzb₂⟩ := hc.2.2.2
  rcases lt_or_eq_of_le (abs_dilMom_le_of_isAOrbit hc ha₀) with hlt | heq
  · obtain ⟨t₀, _, t₂, hz⟩ := exists_isConsecutiveZeros_of_isAOrbit_of_lt hc ha₀ hlt
    exact ⟨t₀, hz.1, t₂, hz.2.2.1, hz.2.2.2.1.trans hz.2.2.2.2.1, hz.2.2.2.2.2.1,
      hz.2.2.2.2.2.2.2.1, coordPu_eq_of_isConsecutiveZeros horb hI hH hoff hz,
      endpoint_eq_zAxisRotation_carnotDilation horb hI hH hoff hz⟩
  · have hpu := coordPu_eq_of_abs_dilMom_eq horb hI hH hoff ha₀ hb₂ hza₀ hzb₂ heq
    exact ⟨a₀, ha₀, b₂, hb₂, hab₀₁.trans hab₁₂, hza₀, hzb₂, hpu,
      endpoint_eq_of_coordPu_eq horb hI hH hoff ha₀ hb₂ hza₀ hzb₂ hpu⟩

end Papers.arxiv_1912_12375

end

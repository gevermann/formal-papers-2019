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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Time-Reparametrization Maps and Maximal Domains for Self-Similar Orbits

Formalization of the logarithmic rescaling $\xi(t)$, the additive one-parameter
time-reparametrization family $\tau_\psi(t)$, the fundamental-domain return map
$\tau_{\mathrm{fund}}(t)$, the collision time $t_{\mathrm{col}}$, the maximal domain $I^*$,
the literal preprint expression `paperTauLiteral`, and the algebraic, domain, derivative,
and asymptotic properties establishing Lemma 5.4 from Sections 4 and 5.2 of
Victor Dods and Corey Shanbrom, *Self-similarity in the Kepler-Heisenberg problem*
(`arXiv:1912.12375v2`).

## Main declarations

* `collisionTime`: collision time
  $t_{\mathrm{col}} = t_0 + (t_2 - t_0)/(1 - \lambda^2)$.
* `xi`: rescaled time coordinate $\xi(t)$ normalizing consecutive fundamental
  domains to unit length.
* `tauPsi`: one-parameter family $\tau_\psi(t)$ shifting time by $\psi$
  fundamental domains.
* `tauFund`: fundamental-domain return map $\tau_{-\lfloor \xi(t) \rfloor}(t)$.
* `maximalDomain`: maximal domain $I^*$ determined by $\lambda$ and
  $t_{\mathrm{col}}$.
* `paperTauLiteral`: literal time-reparametrization formula from the main
  theorem statement of `arXiv:1912.12375v2`.
* `tauPsi_eq_collisionTime_form`, `tauPsi_zero`,
  `tauPsi_add`, `tauPsiEquiv`, `tauPsiHom`:
  group homomorphism $\psi \mapsto \tau_\psi$ from $(\mathbb{R}, +)$ into
  $\mathrm{Perm}(\mathbb{R})$.
* `tauPsi_fixed_point_iff`: uniqueness of the fixed point $t_{\mathrm{col}}$
  for $\psi \ne 0$ and $\lambda \ne 1$.
* `tauPsi_eq_log_formula`, `tauPsi_strictMono`,
  `tauPsi_image_Icc`, `tauPsi_image_Ico`,
  `tauPsi_int_t₀_eq_sum_pos`, `tauPsi_int_t₀_eq_sub_sum_neg`:
  logarithmic form, interval images, and geometric-series endpoint formulas.
* `isOpen_maximalDomain`, `ordConnected_maximalDomain`,
  `Icc_subset_maximalDomain`, `tauPsi_mem_maximalDomain_iff`,
  `xi_tauPsi_eq`, `mem_Ico_tauPsi_iff_floor_xi_eq`,
  `mem_Icc_tauPsi_of_mem`, `tauFund_mem_Ico`,
  `hasDerivAt_tauPsi`, `tendsto_tauPsi_collisionTime_lt`,
  `tendsto_tauPsi_collisionTime_gt`: domain invariance, floor-index partition,
  derivative, and collision-time asymptotics.

## Source correspondence

* `self_sim_jnls_revision.tex`:
  * Section 4 (lines 281–296, 326–330): `collisionTime`, `xi`, `paperTauLiteral`.
  * Section 5.2 (lines 643–696), Lemma 5.4 and Equations (6) and (7): `tauPsi`, `tauFund`,
    `maximalDomain`, `tauPsiHom`, `tauPsi_image_Icc`, `tauPsi_int_t₀_eq_sum_pos`,
    `tauPsi_int_t₀_eq_sub_sum_neg`, `tauPsi_fixed_point_iff`.

## Implementation notes

In `self_sim_jnls_revision.tex` (lines 285, 289, 669–696), the literal formula `paperTauLiteral`
places $+2\lfloor \xi(t) \rfloor$ in the exponent (and sets $\tau(t) = t$ at $\lambda = 1$)
instead of $-2\lfloor \xi(t) \rfloor$ (and $t - \lfloor \xi(t) \rfloor(t_2 - t_0)$ at
$\lambda = 1$), shifting points with $\lfloor \xi(t) \rfloor \ne 0$ out of $[t_0, t_2)$
(`paperTauLiteral_not_mem_Ico_of_floor_ne_zero`). See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1912_12375

/-! ### 1. Core Definitions and Basic Simplification API -/

/-- Collision time $t_{\mathrm{col}} = t_0 + \frac{t_2 - t_0}{1 - \lambda^2}$ of a zero-energy
Kepler-Heisenberg orbit with dilation factor $\lambda \ne \pm 1$. -/
noncomputable def collisionTime (t₀ t₂ lam : ℝ) : ℝ :=
  t₀ + (t₂ - t₀) / (1 - lam ^ 2)

/-- Definitional expansion of `collisionTime`. -/
theorem collisionTime_def (t₀ t₂ lam : ℝ) :
    collisionTime t₀ t₂ lam = t₀ + (t₂ - t₀) / (1 - lam ^ 2) :=
  rfl

@[simp]
theorem collisionTime_self (t₀ lam : ℝ) : collisionTime t₀ t₀ lam = t₀ := by
  simp [collisionTime_def]

/-- Displacement from $t_0$ to the collision time $t_{\mathrm{col}}$. -/
theorem collisionTime_sub_left (t₀ t₂ lam : ℝ) :
    collisionTime t₀ t₂ lam - t₀ = (t₂ - t₀) / (1 - lam ^ 2) := by
  rw [collisionTime_def, add_sub_cancel_left]

/-- For $0 < \lambda < 1$ and $t_0 < t_2$, the collision time lies strictly beyond $t_2$. -/
theorem lt_collisionTime_of_lt_one {t₀ t₂ lam : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (ht : t₀ < t₂) : t₂ < collisionTime t₀ t₂ lam := by
  rw [collisionTime_def, ← sub_pos]
  have hden : 0 < 1 - lam ^ 2 := by nlinarith
  have hdiff : t₀ + (t₂ - t₀) / (1 - lam ^ 2) - t₂ =
      (t₂ - t₀) * lam ^ 2 / (1 - lam ^ 2) := by
    field_simp [hden.ne']
    ring
  rw [hdiff]
  exact div_pos (mul_pos (sub_pos.mpr ht) (sq_pos_of_pos hlam₀)) hden

/-- For $1 < \lambda$ and $t_0 < t_2$, the collision time lies strictly before $t_0$. -/
theorem collisionTime_lt_of_one_lt {t₀ t₂ lam : ℝ} (hlam : 1 < lam) (ht : t₀ < t₂) :
    collisionTime t₀ t₂ lam < t₀ := by
  rw [collisionTime_def, ← sub_neg, add_sub_cancel_left]
  have hden : 1 - lam ^ 2 < 0 := by nlinarith
  exact div_neg_of_pos_of_neg (sub_pos.mpr ht) hden

/-- Rescaled logarithmic time coordinate $\xi(t)$ normalizing consecutive fundamental time domains
to unit length: $(t - t_0)/(t_2 - t_0)$ when $\lambda = 1$, and
$\frac{1}{2}\log_\lambda\bigl(1 - (t - t_0)\frac{1 - \lambda^2}{t_2 - t_0}\bigr)$ otherwise. -/
noncomputable def xi (t₀ t₂ lam t : ℝ) : ℝ :=
  if lam = 1 then (t - t₀) / (t₂ - t₀)
  else (1 / 2) * Real.logb lam (1 - (t - t₀) * (1 - lam ^ 2) / (t₂ - t₀))

/-- Definitional expansion of `xi`. -/
theorem xi_def (t₀ t₂ lam t : ℝ) :
    xi t₀ t₂ lam t =
      if lam = 1 then (t - t₀) / (t₂ - t₀)
      else (1 / 2) * Real.logb lam (1 - (t - t₀) * (1 - lam ^ 2) / (t₂ - t₀)) :=
  rfl

@[simp]
theorem xi_one (t₀ t₂ t : ℝ) : xi t₀ t₂ 1 t = (t - t₀) / (t₂ - t₀) := by
  simp [xi_def]

/-- Formula for `xi` when $\lambda \ne 1$. -/
theorem xi_of_ne_one {t₀ t₂ lam t : ℝ} (hlam : lam ≠ 1) :
    xi t₀ t₂ lam t = (1 / 2) * Real.logb lam (1 - (t - t₀) * (1 - lam ^ 2) / (t₂ - t₀)) := by
  simp [xi_def, hlam]

@[simp]
theorem xi_left (t₀ t₂ lam : ℝ) : xi t₀ t₂ lam t₀ = 0 := by
  rw [xi_def]
  split_ifs <;> simp

/-- At the right endpoint $t_2$ of a non-degenerate fundamental domain with $\lambda > 0$,
$\xi(t_2) = 1$. -/
theorem xi_right {t₀ t₂ lam : ℝ} (ht : t₀ ≠ t₂) (hlam : 0 < lam) : xi t₀ t₂ lam t₂ = 1 := by
  have hsub : t₂ - t₀ ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [xi_def]
  split_ifs with hlam₁
  · simp [div_self hsub]
  · have harg : 1 - (t₂ - t₀) * (1 - lam ^ 2) / (t₂ - t₀) = lam ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      field_simp [hsub]
      ring
    rw [harg, Real.logb_rpow hlam hlam₁]
    norm_num

/-- Additive one-parameter family of time-reparametrization maps $\tau_\psi(t)$, shifting time by
$\psi$ fundamental domains. When $\lambda = 1$ this is translation $t + \psi(t_2 - t_0)$;
otherwise $\tau_\psi(t) = t_0 + (1 - \lambda^{2\psi})\frac{t_2 - t_0}{1 - \lambda^2} +
(t - t_0)\lambda^{2\psi}$. -/
noncomputable def tauPsi (t₀ t₂ lam ψ t : ℝ) : ℝ :=
  if lam = 1 then t + ψ * (t₂ - t₀)
  else t₀ + (1 - lam ^ (2 * ψ)) * ((t₂ - t₀) / (1 - lam ^ 2)) + (t - t₀) * lam ^ (2 * ψ)

/-- Definitional expansion of `tauPsi`. -/
theorem tauPsi_def (t₀ t₂ lam ψ t : ℝ) :
    tauPsi t₀ t₂ lam ψ t =
      if lam = 1 then t + ψ * (t₂ - t₀)
      else t₀ + (1 - lam ^ (2 * ψ)) * ((t₂ - t₀) / (1 - lam ^ 2)) + (t - t₀) * lam ^ (2 * ψ) :=
  rfl

@[simp]
theorem tauPsi_one (t₀ t₂ ψ t : ℝ) : tauPsi t₀ t₂ 1 ψ t = t + ψ * (t₂ - t₀) := by
  simp [tauPsi_def]

/-- Formula for `tauPsi` when $\lambda \ne 1$. -/
theorem tauPsi_of_ne_one {t₀ t₂ lam ψ t : ℝ} (hlam : lam ≠ 1) :
    tauPsi t₀ t₂ lam ψ t =
      t₀ + (1 - lam ^ (2 * ψ)) * ((t₂ - t₀) / (1 - lam ^ 2)) + (t - t₀) * lam ^ (2 * ψ) := by
  simp [tauPsi_def, hlam]

/-- The zero-shift map $\tau_0$ is the identity on $\mathbb{R}$. -/
@[simp]
theorem tauPsi_zero (t₀ t₂ lam t : ℝ) : tauPsi t₀ t₂ lam 0 t = t := by
  rw [tauPsi_def]
  split_ifs <;> simp

/-- For $\lambda \ne -1$, the unit shift $\tau_1$ maps $t_0$ to $t_2$. -/
theorem tauPsi_one_left {t₀ t₂ lam : ℝ} (hlam : lam ≠ -1) :
    tauPsi t₀ t₂ lam 1 t₀ = t₂ := by
  rw [tauPsi_def]
  split_ifs with h1
  · ring
  · have hden : 1 - lam ^ 2 ≠ 0 := fun h ↦ by
      rcases sq_eq_one_iff.mp (sub_eq_zero.mp h).symm with rfl | rfl
      · exact h1 rfl
      · exact hlam rfl
    rw [mul_one, Real.rpow_two]
    field_simp [hden]
    ring

/-- The collision time $t_{\mathrm{col}}$ is invariant under $\tau_\psi$ when $\lambda \ne 1$. -/
theorem tauPsi_collisionTime {t₀ t₂ lam : ℝ} (hlam : lam ≠ 1) (ψ : ℝ) :
    tauPsi t₀ t₂ lam ψ (collisionTime t₀ t₂ lam) = collisionTime t₀ t₂ lam := by
  rw [tauPsi_of_ne_one hlam, collisionTime_def]
  ring

/-- Fundamental-domain return map $\tau_{\mathrm{fund}}(t) = \tau_{-\lfloor \xi(t) \rfloor}(t)$,
shifting $t$ back into $[t_0, t_2)$. -/
noncomputable def tauFund (t₀ t₂ lam t : ℝ) : ℝ :=
  tauPsi t₀ t₂ lam (-(⌊xi t₀ t₂ lam t⌋ : ℝ)) t

/-- Definitional expansion of `tauFund`. -/
theorem tauFund_def (t₀ t₂ lam t : ℝ) :
    tauFund t₀ t₂ lam t = tauPsi t₀ t₂ lam (-(⌊xi t₀ t₂ lam t⌋ : ℝ)) t :=
  rfl

@[simp]
theorem tauFund_left (t₀ t₂ lam : ℝ) : tauFund t₀ t₂ lam t₀ = t₀ := by
  simp [tauFund_def]

/-- Maximal time domain $I^*$ on which the rescaled coordinate $\xi(t)$ and self-similar
extension are defined: $(-\infty, t_{\mathrm{col}})$ for $\lambda < 1$,
$(t_{\mathrm{col}}, +\infty)$ for $\lambda > 1$, and $\mathbb{R}$ for $\lambda = 1$. -/
noncomputable def maximalDomain (t₀ t₂ lam : ℝ) : Set ℝ :=
  if lam < 1 then Set.Iio (collisionTime t₀ t₂ lam)
  else if 1 < lam then Set.Ioi (collisionTime t₀ t₂ lam)
  else Set.univ

/-- Definitional expansion of `maximalDomain`. -/
theorem maximalDomain_def (t₀ t₂ lam : ℝ) :
    maximalDomain t₀ t₂ lam =
      if lam < 1 then Set.Iio (collisionTime t₀ t₂ lam)
      else if 1 < lam then Set.Ioi (collisionTime t₀ t₂ lam)
      else Set.univ :=
  rfl

@[simp]
theorem maximalDomain_one (t₀ t₂ : ℝ) : maximalDomain t₀ t₂ 1 = Set.univ := by
  simp [maximalDomain_def]

/-- Maximal domain when $\lambda < 1$. -/
theorem maximalDomain_of_lt_one {t₀ t₂ lam : ℝ} (hlam : lam < 1) :
    maximalDomain t₀ t₂ lam = Set.Iio (collisionTime t₀ t₂ lam) := by
  simp [maximalDomain_def, hlam]

/-- Maximal domain when $1 < \lambda$. -/
theorem maximalDomain_of_one_lt {t₀ t₂ lam : ℝ} (hlam : 1 < lam) :
    maximalDomain t₀ t₂ lam = Set.Ioi (collisionTime t₀ t₂ lam) := by
  rw [maximalDomain_def]
  simp [not_lt.mpr hlam.le, hlam]

/-- Membership in `maximalDomain` at $\lambda = 1$ is universal. -/
theorem mem_maximalDomain_one (t₀ t₂ t : ℝ) : t ∈ maximalDomain t₀ t₂ 1 := by
  simp

/-- Membership in `maximalDomain` when $\lambda < 1$. -/
theorem mem_maximalDomain_of_lt_one {t₀ t₂ lam t : ℝ} (hlam : lam < 1) :
    t ∈ maximalDomain t₀ t₂ lam ↔ t < collisionTime t₀ t₂ lam := by
  rw [maximalDomain_of_lt_one hlam, Set.mem_Iio]

/-- Membership in `maximalDomain` when $1 < \lambda$. -/
theorem mem_maximalDomain_of_one_lt {t₀ t₂ lam t : ℝ} (hlam : 1 < lam) :
    t ∈ maximalDomain t₀ t₂ lam ↔ collisionTime t₀ t₂ lam < t := by
  rw [maximalDomain_of_one_lt hlam, Set.mem_Ioi]

/-- Literal time-reparametrization formula from the main theorem statement of the source
preprint, containing $+2\lfloor\xi(t)\rfloor$ in the exponent and $\tau(t) = t$ when
$\lambda = 1$; retained for formula-discrepancy witnesses. -/
noncomputable def paperTauLiteral (t₀ t₂ lam t : ℝ) : ℝ :=
  if lam = 1 then t
  else t₀ + (t₂ - t₀) *
    (1 - lam ^ (2 * xi t₀ t₂ lam t + 2 * (⌊xi t₀ t₂ lam t⌋ : ℝ))) / (1 - lam ^ 2)

/-- Definitional expansion of `paperTauLiteral`. -/
theorem paperTauLiteral_def (t₀ t₂ lam t : ℝ) :
    paperTauLiteral t₀ t₂ lam t =
      if lam = 1 then t
      else t₀ + (t₂ - t₀) *
        (1 - lam ^ (2 * xi t₀ t₂ lam t + 2 * (⌊xi t₀ t₂ lam t⌋ : ℝ))) / (1 - lam ^ 2) :=
  rfl

@[simp]
theorem paperTauLiteral_one (t₀ t₂ t : ℝ) : paperTauLiteral t₀ t₂ 1 t = t := by
  simp [paperTauLiteral_def]

/-- Formula for `paperTauLiteral` when $\lambda \ne 1$. -/
theorem paperTauLiteral_of_ne_one {t₀ t₂ lam t : ℝ} (hlam : lam ≠ 1) :
    paperTauLiteral t₀ t₂ lam t =
      t₀ + (t₂ - t₀) *
        (1 - lam ^ (2 * xi t₀ t₂ lam t + 2 * (⌊xi t₀ t₂ lam t⌋ : ℝ))) / (1 - lam ^ 2) := by
  simp [paperTauLiteral_def, hlam]

/-! ### 2. Group Homomorphism Structure and Fixed Points -/

/-- Collision-centered affine form of $\tau_\psi$ for $\lambda \ne 1$:
$\tau_\psi(t) = t_{\mathrm{col}} + \lambda^{2\psi}(t - t_{\mathrm{col}})$. -/
theorem tauPsi_eq_collisionTime_form {t₀ t₂ lam : ℝ} (hlam : lam ≠ 1) (ψ t : ℝ) :
    tauPsi t₀ t₂ lam ψ t =
      collisionTime t₀ t₂ lam + lam ^ (2 * ψ) * (t - collisionTime t₀ t₂ lam) := by
  rw [tauPsi_of_ne_one hlam, collisionTime_def]
  ring

/-- Additivity of the time-reparametrization family:
$\tau_\psi(\tau_\eta(t)) = \tau_{\psi + \eta}(t)$ for $\lambda > 0$. -/
theorem tauPsi_add {t₀ t₂ lam : ℝ} (hlam : 0 < lam) (ψ η t : ℝ) :
    tauPsi t₀ t₂ lam ψ (tauPsi t₀ t₂ lam η t) = tauPsi t₀ t₂ lam (ψ + η) t := by
  by_cases h1 : lam = 1
  · subst h1
    simp only [tauPsi_one]
    ring
  · rw [tauPsi_eq_collisionTime_form h1 ψ, tauPsi_eq_collisionTime_form h1 η,
      tauPsi_eq_collisionTime_form h1 (ψ + η)]
    have hexp : lam ^ (2 * (ψ + η)) = lam ^ (2 * ψ) * lam ^ (2 * η) := by
      rw [mul_add, Real.rpow_add hlam]
    rw [hexp]
    ring

/-- Left inverse cancellation: $\tau_{-\psi}(\tau_\psi(t)) = t$ for $\lambda > 0$. -/
@[simp]
theorem tauPsi_neg_cancel {t₀ t₂ lam : ℝ} (hlam : 0 < lam) (ψ t : ℝ) :
    tauPsi t₀ t₂ lam (-ψ) (tauPsi t₀ t₂ lam ψ t) = t := by
  rw [tauPsi_add hlam, neg_add_cancel, tauPsi_zero]

/-- Right inverse cancellation: $\tau_\psi(\tau_{-\psi}(t)) = t$ for $\lambda > 0$. -/
@[simp]
theorem tauPsi_cancel_neg {t₀ t₂ lam : ℝ} (hlam : 0 < lam) (ψ t : ℝ) :
    tauPsi t₀ t₂ lam ψ (tauPsi t₀ t₂ lam (-ψ) t) = t := by
  rw [tauPsi_add hlam, add_neg_cancel, tauPsi_zero]

/-- Each time reparametrization $\tau_\psi$ ($\lambda > 0$) as a permutation of $\mathbb{R}$
with inverse $\tau_{-\psi}$. -/
noncomputable def tauPsiEquiv (t₀ t₂ lam : ℝ) (hlam : 0 < lam) (ψ : ℝ) : Equiv.Perm ℝ where
  toFun := tauPsi t₀ t₂ lam ψ
  invFun := tauPsi t₀ t₂ lam (-ψ)
  left_inv := tauPsi_neg_cancel hlam ψ
  right_inv := tauPsi_cancel_neg hlam ψ

@[simp]
theorem tauPsiEquiv_apply (t₀ t₂ lam : ℝ) (hlam : 0 < lam) (ψ t : ℝ) :
    tauPsiEquiv t₀ t₂ lam hlam ψ t = tauPsi t₀ t₂ lam ψ t :=
  rfl

@[simp]
theorem tauPsiEquiv_symm (t₀ t₂ lam : ℝ) (hlam : 0 < lam) (ψ : ℝ) :
    (tauPsiEquiv t₀ t₂ lam hlam ψ).symm = tauPsiEquiv t₀ t₂ lam hlam (-ψ) := by
  ext t
  rfl

/-- Group homomorphism $\psi \mapsto \tau_\psi$ from $(\mathbb{R}, +)$ into the additive
type-tag of $\mathrm{Perm}(\mathbb{R})$ for $\lambda > 0$. -/
noncomputable def tauPsiHom (t₀ t₂ lam : ℝ) (hlam : 0 < lam) :
    ℝ →+ Additive (Equiv.Perm ℝ) where
  toFun ψ := Additive.ofMul (tauPsiEquiv t₀ t₂ lam hlam ψ)
  map_zero' := by
    apply Additive.toMul.injective
    ext t
    simp
  map_add' ψ η := by
    apply Additive.toMul.injective
    ext t
    simp [tauPsi_add hlam]

@[simp]
theorem tauPsiHom_apply (t₀ t₂ lam : ℝ) (hlam : 0 < lam) (ψ : ℝ) :
    tauPsiHom t₀ t₂ lam hlam ψ = Additive.ofMul (tauPsiEquiv t₀ t₂ lam hlam ψ) :=
  rfl

/-- For $\lambda > 0$, $\lambda \ne 1$, and $\psi \ne 0$, the unique fixed point of $\tau_\psi$
is the collision time $t_{\mathrm{col}}$. -/
theorem tauPsi_fixed_point_iff {t₀ t₂ lam : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam ≠ 1)
    {ψ : ℝ} (hψ : ψ ≠ 0) (t : ℝ) :
    tauPsi t₀ t₂ lam ψ t = t ↔ t = collisionTime t₀ t₂ lam := by
  rw [tauPsi_eq_collisionTime_form hlam₁]
  have hpow : lam ^ (2 * ψ) ≠ 1 := by
    intro h
    have hlog := (Real.logb_eq_iff_rpow_eq hlam₀ hlam₁ zero_lt_one).mpr h
    rw [Real.logb_one] at hlog
    exact hψ (by linarith)
  have hsub_ne : lam ^ (2 * ψ) - 1 ≠ 0 := sub_ne_zero.mpr hpow
  constructor
  · intro ht
    have hmul : (lam ^ (2 * ψ) - 1) * (t - collisionTime t₀ t₂ lam) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact absurd h0 hsub_ne
    · exact sub_eq_zero.mp h0
  · rintro rfl
    ring

/-! ### 3. Maximal Domain, Logarithmic Formula, Monotonicity, and Interval Images -/

/-- The maximal domain $I^*$ is an open subset of $\mathbb{R}$. -/
theorem isOpen_maximalDomain (t₀ t₂ lam : ℝ) : IsOpen (maximalDomain t₀ t₂ lam) := by
  rw [maximalDomain_def]
  split_ifs
  · exact isOpen_Iio
  · exact isOpen_Ioi
  · exact isOpen_univ

/-- The maximal domain $I^*$ is order-connected (an interval). -/
theorem ordConnected_maximalDomain (t₀ t₂ lam : ℝ) :
    (maximalDomain t₀ t₂ lam).OrdConnected := by
  rw [maximalDomain_def]
  split_ifs
  · exact Set.ordConnected_Iio
  · exact Set.ordConnected_Ioi
  · exact Set.ordConnected_univ

/-- For $\lambda > 0$ and $t_0 < t_2$, the fundamental interval $[t_0, t_2]$ is contained in
the maximal domain $I^*$. -/
theorem Icc_subset_maximalDomain {t₀ t₂ lam : ℝ} (hlam : 0 < lam) (ht : t₀ < t₂) :
    Set.Icc t₀ t₂ ⊆ maximalDomain t₀ t₂ lam := by
  intro t htIcc
  rcases lt_trichotomy lam 1 with hlt | rfl | hgt
  · exact (mem_maximalDomain_of_lt_one hlt).mpr
      (htIcc.2.trans_lt (lt_collisionTime_of_lt_one hlam hlt ht))
  · exact mem_maximalDomain_one t₀ t₂ t
  · exact (mem_maximalDomain_of_one_lt hgt).mpr
      ((collisionTime_lt_of_one_lt hgt ht).trans_le htIcc.1)

/-- Characterization of $t \in I^*$ as positivity of the logarithm argument
$1 - (t - t_0)\frac{1 - \lambda^2}{t_2 - t_0}$. -/
theorem mem_maximalDomain_iff_pos {t₀ t₂ lam : ℝ} (hlam : 0 < lam) (ht : t₀ < t₂) (t : ℝ) :
    t ∈ maximalDomain t₀ t₂ lam ↔ 0 < 1 - (t - t₀) * (1 - lam ^ 2) / (t₂ - t₀) := by
  have ht_pos : 0 < t₂ - t₀ := sub_pos.mpr ht
  rcases lt_trichotomy lam 1 with hlt | rfl | hgt
  · have hden : 0 < 1 - lam ^ 2 := by nlinarith
    have hid : 1 - (t - t₀) * (1 - lam ^ 2) / (t₂ - t₀) =
        ((1 - lam ^ 2) / (t₂ - t₀)) * (collisionTime t₀ t₂ lam - t) := by
      rw [collisionTime_def]
      field_simp [ht_pos.ne', hden.ne']
      ring
    rw [mem_maximalDomain_of_lt_one hlt, hid, mul_pos_iff_of_pos_left (div_pos hden ht_pos),
      sub_pos]
  · simp
  · have hden : 1 - lam ^ 2 < 0 := by nlinarith
    have hid : 1 - (t - t₀) * (1 - lam ^ 2) / (t₂ - t₀) =
        (-((1 - lam ^ 2) / (t₂ - t₀))) * (t - collisionTime t₀ t₂ lam) := by
      rw [collisionTime_def]
      field_simp [ht_pos.ne', hden.ne]
      ring
    have hc : 0 < -((1 - lam ^ 2) / (t₂ - t₀)) := neg_pos.mpr (div_neg_of_neg_of_pos hden ht_pos)
    rw [mem_maximalDomain_of_one_lt hgt, hid, mul_pos_iff_of_pos_left hc, sub_pos]

/-- Every $\tau_\psi$ ($\lambda > 0$) preserves the maximal domain $I^*$. -/
theorem tauPsi_mem_maximalDomain_iff {t₀ t₂ lam : ℝ} (hlam : 0 < lam) (ψ t : ℝ) :
    tauPsi t₀ t₂ lam ψ t ∈ maximalDomain t₀ t₂ lam ↔ t ∈ maximalDomain t₀ t₂ lam := by
  have hpow : 0 < lam ^ (2 * ψ) := Real.rpow_pos_of_pos hlam (2 * ψ)
  rcases lt_trichotomy lam 1 with hlt | rfl | hgt
  · rw [mem_maximalDomain_of_lt_one hlt, mem_maximalDomain_of_lt_one hlt,
      tauPsi_eq_collisionTime_form hlt.ne]
    constructor <;> intro h <;> nlinarith
  · simp
  · rw [mem_maximalDomain_of_one_lt hgt, mem_maximalDomain_of_one_lt hgt,
      tauPsi_eq_collisionTime_form hgt.ne']
    constructor <;> intro h <;> nlinarith

/-- Logarithmic representation of $\tau_\psi$ on $I^*$ for $\lambda > 0$, $\lambda \ne 1$,
and $t_0 < t_2$:
$\tau_\psi(t) = t_0 + (t_2 - t_0)\frac{1 - \lambda^{2\xi(t) + 2\psi}}{1 - \lambda^2}$. -/
theorem tauPsi_eq_log_formula {t₀ t₂ lam : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam ≠ 1)
    (ht : t₀ < t₂) {t : ℝ} (htI : t ∈ maximalDomain t₀ t₂ lam) (ψ : ℝ) :
    tauPsi t₀ t₂ lam ψ t =
      t₀ + (t₂ - t₀) * (1 - lam ^ (2 * xi t₀ t₂ lam t + 2 * ψ)) / (1 - lam ^ 2) := by
  have harg_pos : 0 < 1 - (t - t₀) * (1 - lam ^ 2) / (t₂ - t₀) :=
    (mem_maximalDomain_iff_pos hlam₀ ht t).mp htI
  have hxi_pow : lam ^ (2 * xi t₀ t₂ lam t) = 1 - (t - t₀) * (1 - lam ^ 2) / (t₂ - t₀) := by
    rw [xi_of_ne_one hlam₁]
    have htwo : 2 * ((1 / 2 : ℝ) * Real.logb lam (1 - (t - t₀) * (1 - lam ^ 2) / (t₂ - t₀))) =
        Real.logb lam (1 - (t - t₀) * (1 - lam ^ 2) / (t₂ - t₀)) := by
      ring
    rw [htwo, Real.rpow_logb hlam₀ hlam₁ harg_pos]
  have hden : 1 - lam ^ 2 ≠ 0 := by
    intro h
    rcases sq_eq_one_iff.mp (sub_eq_zero.mp h).symm with rfl | hneg
    · exact hlam₁ rfl
    · linarith
  have ht_ne : t₂ - t₀ ≠ 0 := (sub_pos.mpr ht).ne'
  rw [tauPsi_of_ne_one hlam₁, Real.rpow_add hlam₀, hxi_pow]
  field_simp [hden, ht_ne]
  ring

/-- On $I^*$ (for $\lambda > 0$, $\lambda \ne 1$, $t_0 < t_2$), the literal preprint formula
`paperTauLiteral` equals $\tau_{\lfloor \xi(t) \rfloor}(t)$ rather than
$\tau_{-\lfloor \xi(t) \rfloor}(t)$. -/
theorem paperTauLiteral_eq_tauPsi_floor {t₀ t₂ lam : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam ≠ 1)
    (ht : t₀ < t₂) {t : ℝ} (htI : t ∈ maximalDomain t₀ t₂ lam) :
    paperTauLiteral t₀ t₂ lam t = tauPsi t₀ t₂ lam (⌊xi t₀ t₂ lam t⌋ : ℝ) t := by
  rw [paperTauLiteral_of_ne_one hlam₁, tauPsi_eq_log_formula hlam₀ hlam₁ ht htI]

/-- Strict monotonicity of $\tau_\psi$ on $\mathbb{R}$ for $\lambda > 0$. -/
theorem tauPsi_strictMono {t₀ t₂ lam : ℝ} (hlam : 0 < lam) (ψ : ℝ) :
    StrictMono (tauPsi t₀ t₂ lam ψ) := by
  intro a b hab
  by_cases h1 : lam = 1
  · subst h1
    simp only [tauPsi_one]
    linarith
  · rw [tauPsi_of_ne_one h1, tauPsi_of_ne_one h1]
    have hpow : 0 < lam ^ (2 * ψ) := Real.rpow_pos_of_pos hlam (2 * ψ)
    have hmul : (a - t₀) * lam ^ (2 * ψ) < (b - t₀) * lam ^ (2 * ψ) :=
      mul_lt_mul_of_pos_right (sub_lt_sub_right hab t₀) hpow
    linarith

/-- Image of a point in $[a, b]$ under $\tau_\psi$ lies in $[\tau_\psi(a), \tau_\psi(b)]$. -/
theorem tauPsi_mem_Icc_of_mem {t₀ t₂ lam : ℝ} (hlam : 0 < lam) (ψ : ℝ) {a b x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    tauPsi t₀ t₂ lam ψ x ∈ Set.Icc (tauPsi t₀ t₂ lam ψ a) (tauPsi t₀ t₂ lam ψ b) := by
  have hmono := (tauPsi_strictMono (t₀ := t₀) (t₂ := t₂) hlam ψ).monotone
  exact ⟨hmono hx.1, hmono hx.2⟩

/-- Image of a closed interval $[a, b]$ under $\tau_\psi$ ($\lambda > 0$). -/
theorem tauPsi_image_Icc {t₀ t₂ lam : ℝ} (hlam : 0 < lam) (ψ a b : ℝ) :
    tauPsi t₀ t₂ lam ψ '' Set.Icc a b =
      Set.Icc (tauPsi t₀ t₂ lam ψ a) (tauPsi t₀ t₂ lam ψ b) := by
  have hmono := (tauPsi_strictMono (t₀ := t₀) (t₂ := t₂) hlam ψ).monotone
  have hmono_inv := (tauPsi_strictMono (t₀ := t₀) (t₂ := t₂) hlam (-ψ)).monotone
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hmono hx.1, hmono hx.2⟩
  · intro hy
    refine ⟨tauPsi t₀ t₂ lam (-ψ) y, ?_, tauPsi_cancel_neg hlam ψ y⟩
    exact ⟨by simpa [tauPsi_neg_cancel hlam] using hmono_inv hy.1,
      by simpa [tauPsi_neg_cancel hlam] using hmono_inv hy.2⟩

/-- Image of a half-open interval $[a, b)$ under $\tau_\psi$ ($\lambda > 0$). -/
theorem tauPsi_image_Ico {t₀ t₂ lam : ℝ} (hlam : 0 < lam) (ψ a b : ℝ) :
    tauPsi t₀ t₂ lam ψ '' Set.Ico a b =
      Set.Ico (tauPsi t₀ t₂ lam ψ a) (tauPsi t₀ t₂ lam ψ b) := by
  have hmono := tauPsi_strictMono (t₀ := t₀) (t₂ := t₂) hlam ψ
  have hmono_inv := tauPsi_strictMono (t₀ := t₀) (t₂ := t₂) hlam (-ψ)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hmono.monotone hx.1, hmono hx.2⟩
  · intro hy
    refine ⟨tauPsi t₀ t₂ lam (-ψ) y, ?_, tauPsi_cancel_neg hlam ψ y⟩
    exact ⟨by simpa [tauPsi_neg_cancel hlam] using hmono_inv.monotone hy.1,
      by simpa [tauPsi_neg_cancel hlam] using hmono_inv hy.2⟩

/-- Adjacency of shifted fundamental-domain endpoints: $\tau_\psi(t_2) = \tau_{\psi + 1}(t_0)$. -/
theorem tauPsi_right_eq_add_one_left {t₀ t₂ lam : ℝ} (hlam : 0 < lam) (ψ : ℝ) :
    tauPsi t₀ t₂ lam ψ t₂ = tauPsi t₀ t₂ lam (ψ + 1) t₀ := by
  rw [← tauPsi_add hlam ψ 1 t₀, tauPsi_one_left (by linarith)]

/-- Geometric-series formula for the left endpoint $\tau_k(t_0)$ when $k \in \mathbb{N}$:
$\tau_k(t_0) = t_0 + (t_2 - t_0)\sum_{i=0}^{k-1} \lambda^{2i}$. -/
theorem tauPsi_int_t₀_eq_sum_pos {t₀ t₂ lam : ℝ} (hlam₁ : lam ≠ 1) (hlam_neg : lam ≠ -1)
    (k : ℕ) :
    tauPsi t₀ t₂ lam (k : ℝ) t₀ =
      t₀ + (t₂ - t₀) * ∑ i ∈ Finset.range k, lam ^ (2 * i) := by
  have hsq : lam ^ 2 ≠ 1 := by
    intro h
    rcases sq_eq_one_iff.mp h with rfl | rfl
    · exact hlam₁ rfl
    · exact hlam_neg rfl
  have hsum : ∑ i ∈ Finset.range k, lam ^ (2 * i) = ((lam ^ 2) ^ k - 1) / (lam ^ 2 - 1) := by
    simpa [pow_mul] using geom_sum_eq hsq k
  have hrpow : lam ^ (2 * (k : ℝ)) = (lam ^ 2) ^ k := by
    have hnat : (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) := by push_cast; ring
    rw [hnat, Real.rpow_natCast, pow_mul]
  have hden1 : 1 - lam ^ 2 ≠ 0 := sub_ne_zero.mpr hsq.symm
  have hden2 : lam ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hsq
  rw [tauPsi_of_ne_one hlam₁, hsum, hrpow]
  field_simp [hden1, hden2]
  ring

/-- Geometric-series formula for the left endpoint $\tau_{-m}(t_0)$ when $m \in \mathbb{N}$:
$\tau_{-m}(t_0) = t_0 - (t_2 - t_0)\sum_{i=1}^{m} \lambda^{-2i}$. -/
theorem tauPsi_int_t₀_eq_sum_neg {t₀ t₂ lam : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam ≠ 1)
    (m : ℕ) :
    tauPsi t₀ t₂ lam (-(m : ℝ)) t₀ =
      t₀ - (t₂ - t₀) * ∑ i ∈ Finset.Ico 1 (m + 1), lam ^ (-2 * (i : ℤ)) := by
  have hden : 1 - lam ^ 2 ≠ 0 := by
    intro h
    rcases sq_eq_one_iff.mp (sub_eq_zero.mp h).symm with rfl | hneg
    · exact hlam₁ rfl
    · linarith
  rw [tauPsi_of_ne_one hlam₁]
  induction m with
  | zero => simp
  | succ m ih =>
    have hsum : ∑ i ∈ Finset.Ico 1 (m + 1 + 1), lam ^ (-2 * (i : ℤ)) =
        (∑ i ∈ Finset.Ico 1 (m + 1), lam ^ (-2 * (i : ℤ))) +
          lam ^ (-2 * ((m + 1 : ℕ) : ℤ)) :=
      Finset.sum_Ico_succ_top (by omega) _
    have hm_cast : lam ^ (2 * -(m : ℝ)) = lam ^ (-2 * (m : ℤ)) := by
      have hcast : (2 * -(m : ℝ)) = ((-2 * (m : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rw [hcast, Real.rpow_intCast]
    have hm1_cast : lam ^ (2 * -((m + 1 : ℕ) : ℝ)) = lam ^ (-2 * ((m + 1 : ℕ) : ℤ)) := by
      have hcast : (2 * -((m + 1 : ℕ) : ℝ)) = ((-2 * ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
        push_cast; ring
      rw [hcast, Real.rpow_intCast]
    have hstep : lam ^ (-2 * ((m + 1 : ℕ) : ℤ)) = lam ^ (-2 * (m : ℤ)) * (lam ^ 2)⁻¹ := by
      have hexp : (-2 * ((m + 1 : ℕ) : ℤ) : ℤ) = -2 * (m : ℤ) + -2 := by push_cast; ring
      rw [hexp, zpow_add₀ hlam₀.ne', zpow_neg, zpow_two, ← sq]
    simp only [sub_self, zero_mul, add_zero, hm_cast] at ih
    have ih' : (1 - lam ^ (-2 * (m : ℤ))) * ((t₂ - t₀) / (1 - lam ^ 2)) =
        -((t₂ - t₀) * ∑ i ∈ Finset.Ico 1 (m + 1), lam ^ (-2 * (i : ℤ))) := by
      linarith [ih]
    rw [hsum, hm1_cast, hstep, mul_add]
    have hterm : (1 - lam ^ (-2 * (m : ℤ)) * (lam ^ 2)⁻¹) * ((t₂ - t₀) / (1 - lam ^ 2)) =
        (1 - lam ^ (-2 * (m : ℤ))) * ((t₂ - t₀) / (1 - lam ^ 2)) -
          (t₂ - t₀) * (lam ^ (-2 * (m : ℤ)) * (lam ^ 2)⁻¹) := by
      field_simp [hden, hlam₀.ne']
      ring
    simp only [sub_self, zero_mul, add_zero]
    linarith [hterm, ih']

/-- Geometric-series formula for the right endpoint $\tau_k(t_2)$ when $k \in \mathbb{N}$:
$\tau_k(t_2) = t_0 + (t_2 - t_0)\sum_{i=0}^{k} \lambda^{2i}$. -/
theorem tauPsi_int_t₂_eq_sum_pos {t₀ t₂ lam : ℝ} (hlam₁ : lam ≠ 1) (hlam_neg : lam ≠ -1)
    (k : ℕ) :
    tauPsi t₀ t₂ lam (k : ℝ) t₂ =
      t₀ + (t₂ - t₀) * ∑ i ∈ Finset.range (k + 1), lam ^ (2 * i) := by
  have hsq : lam ^ 2 ≠ 1 := by
    intro h
    rcases sq_eq_one_iff.mp h with rfl | rfl
    · exact hlam₁ rfl
    · exact hlam_neg rfl
  have hden : 1 - lam ^ 2 ≠ 0 := sub_ne_zero.mpr hsq.symm
  have hrpow : lam ^ (2 * (k : ℝ)) = lam ^ (2 * k) := by
    have hnat : (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) := by push_cast; ring
    rw [hnat, Real.rpow_natCast]
  have hrpow1 : lam ^ (2 * ((k + 1 : ℕ) : ℝ)) = lam ^ (2 * k) * lam ^ 2 := by
    have hnat : (2 * ((k + 1 : ℕ) : ℝ)) = ((2 * k + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hnat, Real.rpow_natCast, pow_add]
  have hshift : tauPsi t₀ t₂ lam (k : ℝ) t₂ = tauPsi t₀ t₂ lam ((k + 1 : ℕ) : ℝ) t₀ := by
    rw [tauPsi_of_ne_one hlam₁, tauPsi_of_ne_one hlam₁, hrpow, hrpow1]
    field_simp [hden]
    ring
  rw [hshift]
  exact tauPsi_int_t₀_eq_sum_pos hlam₁ hlam_neg (k + 1)

/-- Alternate geometric-series formula for $\tau_{-m}(t_0)$ starting at $t_2$ ($m \in \mathbb{N}$):
$\tau_{-m}(t_0) = t_2 - (t_2 - t_0)\sum_{i=0}^{m} \lambda^{-2i}$. -/
theorem tauPsi_int_t₀_eq_sub_sum_neg {t₀ t₂ lam : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam ≠ 1)
    (m : ℕ) :
    tauPsi t₀ t₂ lam (-(m : ℝ)) t₀ =
      t₂ - (t₂ - t₀) * ∑ i ∈ Finset.range (m + 1), lam ^ (-2 * (i : ℤ)) := by
  rw [tauPsi_int_t₀_eq_sum_neg hlam₀ hlam₁ m, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m), Nat.cast_zero, mul_zero, zpow_zero,
    zero_add, Nat.succ_eq_add_one]
  ring

/-! ### 4. Coordinate Action, Floor-Index Partition, Derivatives, and Collision Limits -/

/-- Action of $\tau_\psi$ on the rescaled time coordinate $\xi$:
$\xi(\tau_\psi(t)) = \xi(t) + \psi$ for $t \in I^*$, $\lambda > 0$, and $t_0 < t_2$. -/
theorem xi_tauPsi_eq {t₀ t₂ lam : ℝ} (hlam : 0 < lam) (ht : t₀ < t₂)
    {t : ℝ} (htI : t ∈ maximalDomain t₀ t₂ lam) (ψ : ℝ) :
    xi t₀ t₂ lam (tauPsi t₀ t₂ lam ψ t) = xi t₀ t₂ lam t + ψ := by
  have ht_ne : t₂ - t₀ ≠ 0 := (sub_pos.mpr ht).ne'
  by_cases h1 : lam = 1
  · subst h1
    simp only [xi_one, tauPsi_one]
    field_simp [ht_ne]
    ring
  · have harg_pos : 0 < 1 - (t - t₀) * (1 - lam ^ 2) / (t₂ - t₀) :=
      (mem_maximalDomain_iff_pos hlam ht t).mp htI
    have hden : 1 - lam ^ 2 ≠ 0 := by
      intro h
      rcases sq_eq_one_iff.mp (sub_eq_zero.mp h).symm with rfl | hneg
      · exact h1 rfl
      · linarith
    have harg_eq : 1 - (tauPsi t₀ t₂ lam ψ t - t₀) * (1 - lam ^ 2) / (t₂ - t₀) =
        lam ^ (2 * ψ) * (1 - (t - t₀) * (1 - lam ^ 2) / (t₂ - t₀)) := by
      rw [tauPsi_of_ne_one h1]
      field_simp [ht_ne, hden]
      ring
    have hpow_pos : 0 < lam ^ (2 * ψ) := Real.rpow_pos_of_pos hlam (2 * ψ)
    rw [xi_of_ne_one h1, harg_eq, Real.logb_mul hpow_pos.ne' harg_pos.ne',
      Real.logb_rpow hlam h1, xi_of_ne_one h1]
    ring

/-- Strict monotonicity of $\xi$ on the maximal domain $I^*$ for $\lambda > 0$ and
$t_0 < t_2$. -/
theorem strictMonoOn_xi {t₀ t₂ lam : ℝ} (hlam : 0 < lam) (ht : t₀ < t₂) :
    StrictMonoOn (xi t₀ t₂ lam) (maximalDomain t₀ t₂ lam) := by
  have ht_pos : 0 < t₂ - t₀ := sub_pos.mpr ht
  intro a ha b hb hab
  rcases lt_trichotomy lam 1 with hlt | rfl | hgt
  · have ha_pos : 0 < 1 - (a - t₀) * (1 - lam ^ 2) / (t₂ - t₀) :=
      (mem_maximalDomain_iff_pos hlam ht a).mp ha
    have hb_pos : 0 < 1 - (b - t₀) * (1 - lam ^ 2) / (t₂ - t₀) :=
      (mem_maximalDomain_iff_pos hlam ht b).mp hb
    have hden : 0 < 1 - lam ^ 2 := by nlinarith
    have harg_lt : 1 - (b - t₀) * (1 - lam ^ 2) / (t₂ - t₀) <
        1 - (a - t₀) * (1 - lam ^ 2) / (t₂ - t₀) := by
      have hnum : (a - t₀) * (1 - lam ^ 2) < (b - t₀) * (1 - lam ^ 2) :=
        mul_lt_mul_of_pos_right (sub_lt_sub_right hab t₀) hden
      linarith [div_lt_div_of_pos_right hnum ht_pos]
    rw [xi_of_ne_one hlt.ne, xi_of_ne_one hlt.ne]
    exact mul_lt_mul_of_pos_left
      (Real.logb_lt_logb_of_base_lt_one hlam hlt hb_pos harg_lt) (by norm_num)
  · simp only [xi_one]
    exact div_lt_div_of_pos_right (sub_lt_sub_right hab t₀) ht_pos
  · have ha_pos : 0 < 1 - (a - t₀) * (1 - lam ^ 2) / (t₂ - t₀) :=
      (mem_maximalDomain_iff_pos hlam ht a).mp ha
    have hden : 1 - lam ^ 2 < 0 := by nlinarith
    have harg_lt : 1 - (a - t₀) * (1 - lam ^ 2) / (t₂ - t₀) <
        1 - (b - t₀) * (1 - lam ^ 2) / (t₂ - t₀) := by
      have hnum : (b - t₀) * (1 - lam ^ 2) < (a - t₀) * (1 - lam ^ 2) :=
        mul_lt_mul_of_neg_right (sub_lt_sub_right hab t₀) hden
      linarith [div_lt_div_of_pos_right hnum ht_pos]
    rw [xi_of_ne_one hgt.ne', xi_of_ne_one hgt.ne']
    exact mul_lt_mul_of_pos_left (Real.logb_lt_logb hgt ha_pos harg_lt) (by norm_num)

/-- Floor-index partition of $I^*$: for $t \in I^*$, $t \in [\tau_k(t_0), \tau_k(t_2))$ if and
only if $\lfloor \xi(t) \rfloor = k$. -/
theorem mem_Ico_tauPsi_iff_floor_xi_eq {t₀ t₂ lam : ℝ} (hlam : 0 < lam) (ht : t₀ < t₂)
    {t : ℝ} (htI : t ∈ maximalDomain t₀ t₂ lam) (k : ℤ) :
    t ∈ Set.Ico (tauPsi t₀ t₂ lam (k : ℝ) t₀) (tauPsi t₀ t₂ lam (k : ℝ) t₂) ↔
      ⌊xi t₀ t₂ lam t⌋ = k := by
  have ht0_dom : t₀ ∈ maximalDomain t₀ t₂ lam :=
    Icc_subset_maximalDomain hlam ht ⟨le_rfl, ht.le⟩
  have ht2_dom : t₂ ∈ maximalDomain t₀ t₂ lam :=
    Icc_subset_maximalDomain hlam ht ⟨ht.le, le_rfl⟩
  have hk0_dom : tauPsi t₀ t₂ lam (k : ℝ) t₀ ∈ maximalDomain t₀ t₂ lam :=
    (tauPsi_mem_maximalDomain_iff hlam (k : ℝ) t₀).mpr ht0_dom
  have hk2_dom : tauPsi t₀ t₂ lam (k : ℝ) t₂ ∈ maximalDomain t₀ t₂ lam :=
    (tauPsi_mem_maximalDomain_iff hlam (k : ℝ) t₂).mpr ht2_dom
  have hxi0 : xi t₀ t₂ lam (tauPsi t₀ t₂ lam (k : ℝ) t₀) = k := by
    rw [xi_tauPsi_eq hlam ht ht0_dom, xi_left, zero_add]
  have hxi2 : xi t₀ t₂ lam (tauPsi t₀ t₂ lam (k : ℝ) t₂) = (k : ℝ) + 1 := by
    rw [xi_tauPsi_eq hlam ht ht2_dom, xi_right ht.ne hlam, add_comm]
  have hmono := strictMonoOn_xi hlam ht
  rw [Int.floor_eq_iff]
  constructor
  · rintro ⟨hle, hlt⟩
    refine ⟨?_, ?_⟩
    · rw [← hxi0]
      exact (hmono.le_iff_le hk0_dom htI).mpr hle
    · rw [← hxi2]
      exact (hmono.lt_iff_lt htI hk2_dom).mpr hlt
  · rintro ⟨hle, hlt⟩
    rw [← hxi0] at hle
    rw [← hxi2] at hlt
    exact ⟨(hmono.le_iff_le hk0_dom htI).mp hle, (hmono.lt_iff_lt htI hk2_dom).mp hlt⟩

/-- Unconditional forward direction of `mem_Ico_tauPsi_iff_floor_xi_eq`: membership in
$[\tau_k(t_0), \tau_k(t_2))$ implies $t \in I^*$ and hence $\lfloor \xi(t) \rfloor = k$. -/
theorem floor_xi_eq_of_mem_Ico_tauPsi {t₀ t₂ lam : ℝ} (hlam : 0 < lam) (ht : t₀ < t₂)
    {k : ℤ} {t : ℝ}
    (htk : t ∈ Set.Ico (tauPsi t₀ t₂ lam (k : ℝ) t₀) (tauPsi t₀ t₂ lam (k : ℝ) t₂)) :
    ⌊xi t₀ t₂ lam t⌋ = k := by
  have hk0_dom : tauPsi t₀ t₂ lam (k : ℝ) t₀ ∈ maximalDomain t₀ t₂ lam :=
    (tauPsi_mem_maximalDomain_iff hlam (k : ℝ) t₀).mpr
      (Icc_subset_maximalDomain hlam ht ⟨le_rfl, ht.le⟩)
  have hk2_dom : tauPsi t₀ t₂ lam (k : ℝ) t₂ ∈ maximalDomain t₀ t₂ lam :=
    (tauPsi_mem_maximalDomain_iff hlam (k : ℝ) t₂).mpr
      (Icc_subset_maximalDomain hlam ht ⟨ht.le, le_rfl⟩)
  have htI : t ∈ maximalDomain t₀ t₂ lam :=
    (ordConnected_maximalDomain t₀ t₂ lam).out hk0_dom hk2_dom ⟨htk.1, htk.2.le⟩
  exact (mem_Ico_tauPsi_iff_floor_xi_eq hlam ht htI k).mp htk

/-- Every $t \in I^*$ lies in the closed shifted fundamental domain corresponding to
$k = \lfloor \xi(t) \rfloor$. -/
theorem mem_Icc_tauPsi_of_mem {t₀ t₂ lam : ℝ} (hlam : 0 < lam) (ht : t₀ < t₂)
    {t : ℝ} (htI : t ∈ maximalDomain t₀ t₂ lam) :
    t ∈ Set.Icc (tauPsi t₀ t₂ lam (⌊xi t₀ t₂ lam t⌋ : ℝ) t₀)
      (tauPsi t₀ t₂ lam (⌊xi t₀ t₂ lam t⌋ : ℝ) t₂) :=
  Set.Ico_subset_Icc_self ((mem_Ico_tauPsi_iff_floor_xi_eq hlam ht htI _).mpr rfl)

/-- For $t \in I^*$, $\lambda > 0$, and $t_0 < t_2$, the fundamental-domain return map
$\tau_{\mathrm{fund}}(t)$ lands in $[t_0, t_2)$. -/
theorem tauFund_mem_Ico {t₀ t₂ lam : ℝ} (hlam : 0 < lam) (ht : t₀ < t₂)
    {t : ℝ} (htI : t ∈ maximalDomain t₀ t₂ lam) :
    tauFund t₀ t₂ lam t ∈ Set.Ico t₀ t₂ := by
  have hmem := (mem_Ico_tauPsi_iff_floor_xi_eq hlam ht htI ⌊xi t₀ t₂ lam t⌋).mpr rfl
  have hmono := tauPsi_strictMono (t₀ := t₀) (t₂ := t₂) hlam (-(⌊xi t₀ t₂ lam t⌋ : ℝ))
  refine ⟨?_, ?_⟩
  · simpa [tauFund_def, tauPsi_neg_cancel hlam] using hmono.monotone hmem.1
  · simpa [tauFund_def, tauPsi_neg_cancel hlam] using hmono hmem.2

/-- On the fundamental interval $[t_0, t_2)$, $\tau_{\mathrm{fund}}(t) = t$. -/
theorem tauFund_eq_self_of_mem_Ico {t₀ t₂ lam : ℝ} (hlam : 0 < lam) (ht : t₀ < t₂)
    {t : ℝ} (ht0 : t ∈ Set.Ico t₀ t₂) : tauFund t₀ t₂ lam t = t := by
  have hfl : ⌊xi t₀ t₂ lam t⌋ = 0 :=
    floor_xi_eq_of_mem_Ico_tauPsi hlam ht (by simpa [tauPsi_zero] using ht0)
  rw [tauFund_def, hfl, Int.cast_zero, neg_zero, tauPsi_zero]

/-- Rescaled coordinate of the fundamental-domain return map:
$\xi(\tau_{\mathrm{fund}}(t)) = \mathrm{fract}(\xi(t))$ on $I^*$. -/
theorem xi_tauFund_eq {t₀ t₂ lam : ℝ} (hlam : 0 < lam) (ht : t₀ < t₂)
    {t : ℝ} (htI : t ∈ maximalDomain t₀ t₂ lam) :
    xi t₀ t₂ lam (tauFund t₀ t₂ lam t) = Int.fract (xi t₀ t₂ lam t) := by
  rw [tauFund_def, xi_tauPsi_eq hlam ht htI, Int.fract, sub_eq_add_neg]

/-- For any $t \in I^*$ with $\lfloor \xi(t) \rfloor \ne 0$, the literal preprint expression
`paperTauLiteral` fails to land in $[t_0, t_2)$. -/
theorem paperTauLiteral_not_mem_Ico_of_floor_ne_zero {t₀ t₂ lam : ℝ} (hlam : 0 < lam)
    (ht : t₀ < t₂) {t : ℝ} (htI : t ∈ maximalDomain t₀ t₂ lam)
    (hfl : ⌊xi t₀ t₂ lam t⌋ ≠ 0) :
    paperTauLiteral t₀ t₂ lam t ∉ Set.Ico t₀ t₂ := by
  intro hmem
  by_cases h1 : lam = 1
  · subst h1
    rw [paperTauLiteral_one] at hmem
    exact hfl (floor_xi_eq_of_mem_Ico_tauPsi hlam ht (by simpa [tauPsi_zero] using hmem))
  · have hlit : paperTauLiteral t₀ t₂ lam t = tauPsi t₀ t₂ lam (⌊xi t₀ t₂ lam t⌋ : ℝ) t :=
      paperTauLiteral_eq_tauPsi_floor hlam h1 ht htI
    rw [hlit] at hmem
    have hfl0 : ⌊xi t₀ t₂ lam (tauPsi t₀ t₂ lam (⌊xi t₀ t₂ lam t⌋ : ℝ) t)⌋ = 0 :=
      floor_xi_eq_of_mem_Ico_tauPsi hlam ht (by simpa [tauPsi_zero] using hmem)
    rw [xi_tauPsi_eq hlam ht htI, Int.floor_add_intCast] at hfl0
    exact hfl (by omega)

/-- Derivative of $\tau_\psi$: $\tau_\psi'(t) = \lambda^{2\psi}$ everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_tauPsi (t₀ t₂ lam ψ t : ℝ) :
    HasDerivAt (tauPsi t₀ t₂ lam ψ) (lam ^ (2 * ψ)) t := by
  by_cases h1 : lam = 1
  · subst h1
    have hfun : tauPsi t₀ t₂ 1 ψ = fun s ↦ s + ψ * (t₂ - t₀) := by
      funext s
      exact tauPsi_one t₀ t₂ ψ s
    rw [hfun, Real.one_rpow]
    exact (hasDerivAt_id' t).add_const (ψ * (t₂ - t₀))
  · have hfun : tauPsi t₀ t₂ lam ψ = fun s ↦
        t₀ + (1 - lam ^ (2 * ψ)) * ((t₂ - t₀) / (1 - lam ^ 2)) + (s - t₀) * lam ^ (2 * ψ) := by
      funext s
      exact tauPsi_of_ne_one h1
    rw [hfun]
    simpa only [one_mul] using
      (((hasDerivAt_id' t).sub_const t₀).mul_const (lam ^ (2 * ψ))).const_add
        (t₀ + (1 - lam ^ (2 * ψ)) * ((t₂ - t₀) / (1 - lam ^ 2)))

/-- For $0 < \lambda < 1$, $\lambda^{2k} \to 0$ and $\tau_k(t) \to t_{\mathrm{col}}$ as
$k \to +\infty$ in $\mathbb{Z}$. -/
theorem tendsto_tauPsi_collisionTime_lt {t₀ t₂ lam : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (t : ℝ) :
    Filter.Tendsto (fun k : ℤ ↦ tauPsi t₀ t₂ lam (k : ℝ) t) Filter.atTop
      (nhds (collisionTime t₀ t₂ lam)) := by
  have hrpow : Filter.Tendsto (fun k : ℤ ↦ lam ^ (2 * (k : ℝ))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_atTop_of_base_lt_one lam (by linarith) hlam₁).comp
      ((Filter.tendsto_const_mul_atTop_of_pos two_pos).mpr tendsto_intCast_atTop_atTop)
  have hlim : Filter.Tendsto
      (fun k : ℤ ↦ collisionTime t₀ t₂ lam + lam ^ (2 * (k : ℝ)) * (t - collisionTime t₀ t₂ lam))
      Filter.atTop (nhds (collisionTime t₀ t₂ lam + 0 * (t - collisionTime t₀ t₂ lam))) :=
    tendsto_const_nhds.add (hrpow.mul_const (t - collisionTime t₀ t₂ lam))
  rw [zero_mul, add_zero] at hlim
  refine hlim.congr (fun k ↦ ?_)
  exact (tauPsi_eq_collisionTime_form hlam₁.ne (k : ℝ) t).symm

/-- For $1 < \lambda$, $\lambda^{2k} \to 0$ and $\tau_k(t) \to t_{\mathrm{col}}$ as
$k \to -\infty$ in $\mathbb{Z}$. -/
theorem tendsto_tauPsi_collisionTime_gt {t₀ t₂ lam : ℝ} (hlam : 1 < lam) (t : ℝ) :
    Filter.Tendsto (fun k : ℤ ↦ tauPsi t₀ t₂ lam (k : ℝ) t) Filter.atBot
      (nhds (collisionTime t₀ t₂ lam)) := by
  have hk_bot : Filter.Tendsto ((↑) : ℤ → ℝ) Filter.atBot Filter.atBot :=
    tendsto_intCast_atBot_iff.mpr Filter.tendsto_id
  have hrpow : Filter.Tendsto (fun k : ℤ ↦ lam ^ (2 * (k : ℝ))) Filter.atBot (nhds 0) :=
    (tendsto_rpow_atBot_of_base_gt_one lam hlam).comp
      ((Filter.tendsto_const_mul_atBot_of_pos two_pos).mpr hk_bot)
  have hlim : Filter.Tendsto
      (fun k : ℤ ↦ collisionTime t₀ t₂ lam + lam ^ (2 * (k : ℝ)) * (t - collisionTime t₀ t₂ lam))
      Filter.atBot (nhds (collisionTime t₀ t₂ lam + 0 * (t - collisionTime t₀ t₂ lam))) :=
    tendsto_const_nhds.add (hrpow.mul_const (t - collisionTime t₀ t₂ lam))
  rw [zero_mul, add_zero] at hlim
  refine hlim.congr (fun k ↦ ?_)
  exact (tauPsi_eq_collisionTime_form hlam.ne' (k : ℝ) t).symm

end Papers.arxiv_1912_12375

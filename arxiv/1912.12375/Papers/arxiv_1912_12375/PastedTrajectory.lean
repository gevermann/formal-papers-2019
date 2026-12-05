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

public import Papers.arxiv_1912_12375.System
public import Papers.arxiv_1912_12375.TimeReparametrization

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Pasted Self-Similar Trajectories and Maximal-Domain Identification

Formalization of the piecewise-glued self-similar trajectory $C$, its continuity, smoothness,
Hamiltonian orbit property, collision and escape asymptotics, and the Picard-Lindelöf
identification $(I, c) = (I^*, C)$ from Subsections 5.2 and 5.3 of Victor Dods and Corey Shanbrom,
*Self-similarity in the Kepler-Heisenberg problem* (`arXiv:1912.12375v2`).

## Main declarations

* `pastedCurve`: self-similar trajectory $C(t) = \rho_{k\varphi}(\delta_{\lambda^k}(
  c(\tau_{\mathrm{fund}}(t))))$ with $k = \lfloor \xi(t) \rfloor$.
* `pastedCurve_eq_of_mem_Ico`, `pastedCurve_eq_on_shifted_Ico`, `pastedCurve_eq_on_shifted_Icc`,
  `pastedCurve_eq_of_mem_Icc`: agreement with $c$ on $[t_0, t_2)$ and $[t_0, t_2]$, and with the
  $k$-th transformed copy on shifted fundamental domains $[\tau_k(t_0), \tau_k(t_2)]$.
* `pastedCurve_tauPsi_int`, `pastedCurve_eq_one_step`: integer-shift equivariance and single-step
  self-similarity $C(t) = \rho_\varphi(\delta_\lambda(C(\tau_{-1}(t))))$ on $I^*$.
* `pastedCurve_mem_offZAxisDomain`, `pastedCurve_mem_puncturedDomain`,
  `keplerHeisenbergH_pastedCurve_eq_zero`: preservation of domain conditions and zero energy.
* `continuousOn_pastedCurve`: continuity of $C$ across all fundamental-domain seams on $I^*$.
* `isKhOrbitOn_pastedCurve`, `IsKhOrbitOn.contDiffOn`, `contDiffOn_pastedCurve`: Hamilton's
  equations and $C^\infty$ smoothness of $C$ on $I^*$.
* `tendsto_pastedCurve_fst_collisionTime_lt`, `tendsto_pastedCurve_fst_collisionTime_gt`,
  `tendsto_norm_pastedCurve_atBot_of_lt_one`, `tendsto_norm_pastedCurve_atTop_of_one_lt`,
  `exists_norm_pastedCurve_bounds_one`: collision limits, unbounded ends, and quasi-periodic norm
  bounds.
* `eq_pastedCurve_and_maximalDomain`, `apply_tauPsi_int_of_isMaximalKhOrbit`,
  `eq_one_step_of_isMaximalKhOrbit`: identification of any maximal Kepler-Heisenberg orbit
  satisfying endpoint self-similarity with $(I^*, C)$.

## Source correspondence

* `self_sim_jnls_revision.tex`:
  * Subsection 5.2 (lines 668–696): `pastedCurve`, `pastedCurve_eq_on_shifted_Icc`,
    `pastedCurve_tauPsi_int`, `pastedCurve_eq_one_step`.
  * Subsection 5.2, Proposition 5.5 (lines 699–705): `continuousOn_pastedCurve`.
  * Subsection 5.2, Proposition 5.6 (lines 707–719): `isKhOrbitOn_pastedCurve`,
    `contDiffOn_pastedCurve`.
  * Subsection 5.3 (lines 722–726): `eq_pastedCurve_and_maximalDomain`,
    `eq_one_step_of_isMaximalKhOrbit`, and asymptotic theorems.

## Implementation notes

In `self_sim_jnls_revision.tex` (Equations (6) and (7), lines 675–688), the $k$-th piece on
$[\tau_k(t_0), \tau_k(t_2)]$ is written with a single symmetry $\rho_\varphi \circ \delta_\lambda$
and $\tau_k$ (and positive-exponent summation for $k < 0$); the $k$-th iterated gluing requires
$\rho_{k\varphi} \circ \delta_{\lambda^k} \circ c \circ \tau_{-k}$, formalized in `pastedCurve`
and `pastedCurve_eq_on_shifted_Icc`. See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1912_12375

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Construction and Algebraic Properties of the Pasted Trajectory -/

/-- Self-similar extension $C(t) = \rho_{k\varphi}(\delta_{\lambda^k}(c(\tau_{\mathrm{fund}}(t))))$
with floor index $k = \lfloor \xi(t) \rfloor$, pasting rotated and Carnot-dilated copies of
$c|_{[t_0, t_2]}$ across all shifted fundamental domains in $I^*$. -/
noncomputable def pastedCurve (c : ℝ → PhaseSpace) (t₀ t₂ lam phi t : ℝ) : PhaseSpace :=
  let k : ℤ := ⌊xi t₀ t₂ lam t⌋
  zAxisRotation (k • phi) (carnotDilation (lam ^ k) (c (tauFund t₀ t₂ lam t)))

/-- Definitional expansion of `pastedCurve`. -/
theorem pastedCurve_def (c : ℝ → PhaseSpace) (t₀ t₂ lam phi t : ℝ) :
    pastedCurve c t₀ t₂ lam phi t =
      zAxisRotation (⌊xi t₀ t₂ lam t⌋ • phi)
        (carnotDilation (lam ^ ⌊xi t₀ t₂ lam t⌋) (c (tauFund t₀ t₂ lam t))) := by
  rfl

/-- At the left endpoint $t_0$, `pastedCurve` evaluates to $c(t_0)$. -/
@[simp]
theorem pastedCurve_left (c : ℝ → PhaseSpace) (t₀ t₂ lam phi : ℝ) :
    pastedCurve c t₀ t₂ lam phi t₀ = c t₀ := by
  simp [pastedCurve_def]

/-- On the half-open fundamental domain $[t_0, t_2)$, `pastedCurve` agrees with $c$. -/
theorem pastedCurve_eq_of_mem_Ico {c : ℝ → PhaseSpace} {t₀ t₂ lam phi : ℝ}
    (hlam : 0 < lam) (ht : t₀ < t₂) {t : ℝ} (ht0 : t ∈ Set.Ico t₀ t₂) :
    pastedCurve c t₀ t₂ lam phi t = c t := by
  have hfl : ⌊xi t₀ t₂ lam t⌋ = 0 :=
    floor_xi_eq_of_mem_Ico_tauPsi hlam ht (by simpa [tauPsi_zero] using ht0)
  rw [pastedCurve_def, hfl, tauFund_eq_self_of_mem_Ico hlam ht ht0]
  simp

/-- On the $k$-th half-open shifted fundamental domain $[\tau_k(t_0), \tau_k(t_2))$,
`pastedCurve` equals $\rho_{k\varphi}(\delta_{\lambda^k}(c(\tau_{-k}(t))))$. -/
theorem pastedCurve_eq_on_shifted_Ico {c : ℝ → PhaseSpace} {t₀ t₂ lam phi : ℝ}
    (hlam : 0 < lam) (ht : t₀ < t₂) {k : ℤ} {t : ℝ}
    (htk : t ∈ Set.Ico (tauPsi t₀ t₂ lam (k : ℝ) t₀) (tauPsi t₀ t₂ lam (k : ℝ) t₂)) :
    pastedCurve c t₀ t₂ lam phi t =
      zAxisRotation (k • phi) (carnotDilation (lam ^ k) (c (tauPsi t₀ t₂ lam (-(k : ℝ)) t))) := by
  rw [pastedCurve_def, tauFund_def, floor_xi_eq_of_mem_Ico_tauPsi hlam ht htk]

/-- Under the endpoint gluing condition $c(t_2) = \rho_\varphi(\delta_\lambda(c(t_0)))$,
`pastedCurve` agrees with $\rho_{k\varphi}(\delta_{\lambda^k}(c(\tau_{-k}(t))))$ on the entire
closed shifted fundamental domain $[\tau_k(t_0), \tau_k(t_2)]$. -/
theorem pastedCurve_eq_on_shifted_Icc {c : ℝ → PhaseSpace} {t₀ t₂ lam phi : ℝ}
    (hlam : 0 < lam) (ht : t₀ < t₂)
    (hend : c t₂ = zAxisRotation phi (carnotDilation lam (c t₀))) {k : ℤ} {t : ℝ}
    (htk : t ∈ Set.Icc (tauPsi t₀ t₂ lam (k : ℝ) t₀) (tauPsi t₀ t₂ lam (k : ℝ) t₂)) :
    pastedCurve c t₀ t₂ lam phi t =
      zAxisRotation (k • phi) (carnotDilation (lam ^ k) (c (tauPsi t₀ t₂ lam (-(k : ℝ)) t))) := by
  rcases lt_or_eq_of_le htk.2 with hlt | rfl
  · exact pastedCurve_eq_on_shifted_Ico hlam ht ⟨htk.1, hlt⟩
  · have hseam : tauPsi t₀ t₂ lam (k : ℝ) t₂ = tauPsi t₀ t₂ lam ((k + 1 : ℤ) : ℝ) t₀ := by
      rw [tauPsi_right_eq_add_one_left hlam (k : ℝ), Int.cast_add, Int.cast_one]
    have hmem_next : tauPsi t₀ t₂ lam (k : ℝ) t₂ ∈
        Set.Ico (tauPsi t₀ t₂ lam ((k + 1 : ℤ) : ℝ) t₀)
          (tauPsi t₀ t₂ lam ((k + 1 : ℤ) : ℝ) t₂) := by
      rw [hseam]
      exact ⟨le_rfl, tauPsi_strictMono hlam ((k + 1 : ℤ) : ℝ) ht⟩
    rw [pastedCurve_eq_on_shifted_Ico hlam ht hmem_next, hseam, tauPsi_neg_cancel hlam,
      ← hseam, tauPsi_neg_cancel hlam, hend, add_zsmul, one_zsmul, zAxisRotation_add,
      LinearMap.comp_apply, zpow_add_one₀ hlam.ne', carnotDilation_mul, LinearMap.comp_apply,
      zAxisRotation_carnotDilation_apply phi (lam ^ k)]

/-- Under the endpoint gluing condition $c(t_2) = \rho_\varphi(\delta_\lambda(c(t_0)))$,
`pastedCurve` agrees with $c$ on the entire closed fundamental domain $[t_0, t_2]$. -/
theorem pastedCurve_eq_of_mem_Icc {c : ℝ → PhaseSpace} {t₀ t₂ lam phi : ℝ}
    (hlam : 0 < lam) (ht : t₀ < t₂)
    (hend : c t₂ = zAxisRotation phi (carnotDilation lam (c t₀)))
    {t : ℝ} (ht0 : t ∈ Set.Icc t₀ t₂) :
    pastedCurve c t₀ t₂ lam phi t = c t := by
  simpa using pastedCurve_eq_on_shifted_Icc hlam ht hend (k := 0)
    (by simpa [tauPsi_zero] using ht0)

private lemma tauFund_tauPsi_int {t₀ t₂ lam : ℝ} (hlam : 0 < lam) (ht : t₀ < t₂)
    {t : ℝ} (htI : t ∈ maximalDomain t₀ t₂ lam) (m : ℤ) :
    tauFund t₀ t₂ lam (tauPsi t₀ t₂ lam (m : ℝ) t) = tauFund t₀ t₂ lam t := by
  rw [tauFund_def, xi_tauPsi_eq hlam ht htI, Int.floor_add_intCast, Int.cast_add,
    tauPsi_add hlam, show -((⌊xi t₀ t₂ lam t⌋ : ℝ) + (m : ℝ)) + (m : ℝ) =
      -(⌊xi t₀ t₂ lam t⌋ : ℝ) by ring, ← tauFund_def]

/-- Integer-shift equivariance of `pastedCurve` on $I^*$:
$C(\tau_m(t)) = \rho_{m\varphi}(\delta_{\lambda^m}(C(t)))$ for all $m \in \mathbb{Z}$. -/
theorem pastedCurve_tauPsi_int {c : ℝ → PhaseSpace} {t₀ t₂ lam phi : ℝ}
    (hlam : 0 < lam) (ht : t₀ < t₂) {t : ℝ} (htI : t ∈ maximalDomain t₀ t₂ lam) (m : ℤ) :
    pastedCurve c t₀ t₂ lam phi (tauPsi t₀ t₂ lam (m : ℝ) t) =
      zAxisRotation (m • phi) (carnotDilation (lam ^ m) (pastedCurve c t₀ t₂ lam phi t)) := by
  rw [pastedCurve_def, tauFund_tauPsi_int hlam ht htI m, xi_tauPsi_eq hlam ht htI,
    Int.floor_add_intCast, add_comm ⌊xi t₀ t₂ lam t⌋ m, add_zsmul, zAxisRotation_add,
    LinearMap.comp_apply, zpow_add₀ hlam.ne', carnotDilation_mul, LinearMap.comp_apply,
    zAxisRotation_carnotDilation_apply (⌊xi t₀ t₂ lam t⌋ • phi) (lam ^ m), ← pastedCurve_def]

/-- Single-step self-similarity of `pastedCurve` on $I^*$:
$C(t) = \rho_\varphi(\delta_\lambda(C(\tau_{-1}(t))))$. -/
theorem pastedCurve_eq_one_step {c : ℝ → PhaseSpace} {t₀ t₂ lam phi : ℝ}
    (hlam : 0 < lam) (ht : t₀ < t₂) {t : ℝ} (htI : t ∈ maximalDomain t₀ t₂ lam) :
    pastedCurve c t₀ t₂ lam phi t =
      zAxisRotation phi
        (carnotDilation lam (pastedCurve c t₀ t₂ lam phi (tauPsi t₀ t₂ lam (-1) t))) := by
  have hsI : tauPsi t₀ t₂ lam (-1) t ∈ maximalDomain t₀ t₂ lam :=
    (tauPsi_mem_maximalDomain_iff hlam (-1) t).mpr htI
  simpa [tauPsi_cancel_neg hlam] using pastedCurve_tauPsi_int (c := c) (phi := phi) hlam ht hsI 1

/-- If $c$ avoids the $z$-axis on $[t_0, t_2]$, then `pastedCurve` avoids the $z$-axis on $I^*$. -/
theorem pastedCurve_mem_offZAxisDomain {c : ℝ → PhaseSpace} {t₀ t₂ lam phi : ℝ}
    (hlam : 0 < lam) (ht : t₀ < t₂) (hoff : ∀ s ∈ Set.Icc t₀ t₂, c s ∈ offZAxisDomain)
    {t : ℝ} (htI : t ∈ maximalDomain t₀ t₂ lam) :
    pastedCurve c t₀ t₂ lam phi t ∈ offZAxisDomain := by
  rw [pastedCurve_def, zAxisRotation_mem_offZAxisDomain_iff,
    carnotDilation_mem_offZAxisDomain_iff (zpow_ne_zero _ hlam.ne')]
  exact hoff _ (Set.Ico_subset_Icc_self (tauFund_mem_Ico hlam ht htI))

/-- If $c$ stays in `puncturedDomain` on $[t_0, t_2]$, then `pastedCurve` stays in
`puncturedDomain` on $I^*$. -/
theorem pastedCurve_mem_puncturedDomain {c : ℝ → PhaseSpace} {t₀ t₂ lam phi : ℝ}
    (hlam : 0 < lam) (ht : t₀ < t₂) (hp : ∀ s ∈ Set.Icc t₀ t₂, c s ∈ puncturedDomain)
    {t : ℝ} (htI : t ∈ maximalDomain t₀ t₂ lam) :
    pastedCurve c t₀ t₂ lam phi t ∈ puncturedDomain := by
  rw [pastedCurve_def, zAxisRotation_mem_puncturedDomain_iff,
    carnotDilation_mem_puncturedDomain_iff (zpow_ne_zero _ hlam.ne')]
  exact hp _ (Set.Ico_subset_Icc_self (tauFund_mem_Ico hlam ht htI))

/-- If $H(c(s)) = 0$ on $[t_0, t_2]$, then $H(C(t)) = 0$ everywhere on $I^*$. -/
theorem keplerHeisenbergH_pastedCurve_eq_zero {c : ℝ → PhaseSpace} {t₀ t₂ lam phi : ℝ}
    (hlam : 0 < lam) (ht : t₀ < t₂) (hH : ∀ s ∈ Set.Icc t₀ t₂, keplerHeisenbergH (c s) = 0)
    {t : ℝ} (htI : t ∈ maximalDomain t₀ t₂ lam) :
    keplerHeisenbergH (pastedCurve c t₀ t₂ lam phi t) = 0 := by
  rw [pastedCurve_def, keplerHeisenbergH_zAxisRotation,
    keplerHeisenbergH_carnotDilation (zpow_pos hlam _),
    hH _ (Set.Ico_subset_Icc_self (tauFund_mem_Ico hlam ht htI)), mul_zero]

/-! ### 2. Continuity, Smoothness, and Hamilton's Equations for the Pasted Trajectory -/

private noncomputable def shiftedPiece (c : ℝ → PhaseSpace) (t₀ t₂ lam phi : ℝ) (k : ℤ)
    (s : ℝ) : PhaseSpace :=
  zAxisRotation (k • phi) (carnotDilation (lam ^ k) (c (tauPsi t₀ t₂ lam (-(k : ℝ)) s)))

private lemma continuous_tauPsi (t₀ t₂ lam ψ : ℝ) : Continuous (tauPsi t₀ t₂ lam ψ) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_tauPsi t₀ t₂ lam ψ t).continuousAt

private lemma continuousOn_shiftedPiece {c : ℝ → PhaseSpace} {t₀ t₂ lam phi : ℝ}
    (hlam : 0 < lam) (hc : ContinuousOn c (Set.Icc t₀ t₂)) (k : ℤ) :
    ContinuousOn (shiftedPiece c t₀ t₂ lam phi k)
      (Set.Icc (tauPsi t₀ t₂ lam (k : ℝ) t₀) (tauPsi t₀ t₂ lam (k : ℝ) t₂)) := by
  have hmaps : Set.MapsTo (tauPsi t₀ t₂ lam (-(k : ℝ)))
      (Set.Icc (tauPsi t₀ t₂ lam (k : ℝ) t₀) (tauPsi t₀ t₂ lam (k : ℝ) t₂)) (Set.Icc t₀ t₂) :=
    fun _ hs ↦ by
      simpa [tauPsi_neg_cancel hlam] using
        tauPsi_mem_Icc_of_mem (t₀ := t₀) (t₂ := t₂) hlam (-(k : ℝ)) hs
  exact ((zAxisRotation (k • phi)).comp (carnotDilation (lam ^ k))).toContinuousLinearMap.continuous
    |>.comp_continuousOn (hc.comp (continuous_tauPsi t₀ t₂ lam (-(k : ℝ))).continuousOn hmaps)

/-- Continuity of the pasted trajectory $C$ on the maximal domain $I^*$ whenever $c$ is continuous
on $[t_0, t_2]$ and satisfies the endpoint gluing condition
$c(t_2) = \rho_\varphi(\delta_\lambda(c(t_0)))$. -/
theorem continuousOn_pastedCurve {c : ℝ → PhaseSpace} {t₀ t₂ lam phi : ℝ}
    (hlam : 0 < lam) (ht : t₀ < t₂) (hc : ContinuousOn c (Set.Icc t₀ t₂))
    (hend : c t₂ = zAxisRotation phi (carnotDilation lam (c t₀))) :
    ContinuousOn (pastedCurve c t₀ t₂ lam phi) (maximalDomain t₀ t₂ lam) := by
  intro t htI
  let k : ℤ := ⌊xi t₀ t₂ lam t⌋
  have htk : t ∈ Set.Ico (tauPsi t₀ t₂ lam (k : ℝ) t₀) (tauPsi t₀ t₂ lam (k : ℝ) t₂) :=
    (mem_Ico_tauPsi_iff_floor_xi_eq hlam ht htI k).mpr rfl
  have hcont_k : ContinuousOn (pastedCurve c t₀ t₂ lam phi)
      (Set.Icc (tauPsi t₀ t₂ lam (k : ℝ) t₀) (tauPsi t₀ t₂ lam (k : ℝ) t₂)) :=
    (continuousOn_shiftedPiece hlam hc k).congr fun s hs ↦
      pastedCurve_eq_on_shifted_Icc hlam ht hend hs
  rcases lt_or_eq_of_le htk.1 with hlt | heq
  · exact ((hcont_k t ⟨hlt.le, htk.2.le⟩).continuousAt
      (Icc_mem_nhds hlt htk.2)).continuousWithinAt
  · have hseam : tauPsi t₀ t₂ lam ((k - 1 : ℤ) : ℝ) t₂ = t := by
      rw [tauPsi_right_eq_add_one_left hlam ((k - 1 : ℤ) : ℝ)]
      simpa [Int.cast_sub, Int.cast_one, sub_add_cancel] using heq
    have hlt_prev : tauPsi t₀ t₂ lam ((k - 1 : ℤ) : ℝ) t₀ < t :=
      hseam ▸ tauPsi_strictMono hlam ((k - 1 : ℤ) : ℝ) ht
    have hcont_prev : ContinuousOn (pastedCurve c t₀ t₂ lam phi)
        (Set.Icc (tauPsi t₀ t₂ lam ((k - 1 : ℤ) : ℝ) t₀) t) := by
      rw [← hseam]
      exact (continuousOn_shiftedPiece hlam hc (k - 1)).congr fun s hs ↦
        pastedCurve_eq_on_shifted_Icc hlam ht hend hs
    have hcont_k' : ContinuousOn (pastedCurve c t₀ t₂ lam phi)
        (Set.Icc t (tauPsi t₀ t₂ lam (k : ℝ) t₂)) := heq ▸ hcont_k
    have hleft : ContinuousWithinAt (pastedCurve c t₀ t₂ lam phi) (Set.Iic t) t :=
      (hcont_prev t ⟨hlt_prev.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hlt_prev)
    have hright : ContinuousWithinAt (pastedCurve c t₀ t₂ lam phi) (Set.Ici t) t :=
      (hcont_k' t ⟨le_rfl, htk.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE htk.2)
    have hat : ContinuousAt (pastedCurve c t₀ t₂ lam phi) t := by
      rw [← continuousWithinAt_univ, ← Set.Iic_union_Ici (a := t)]
      exact hleft.union hright
    exact hat.continuousWithinAt

private lemma hasDerivAt_shiftedPiece {c : ℝ → PhaseSpace} {I : Set ℝ} {t₀ t₂ lam phi : ℝ}
    (hc : IsKhOrbitOn c I) (hlam : 0 < lam) (k : ℤ) {s : ℝ}
    (hs : tauPsi t₀ t₂ lam (-(k : ℝ)) s ∈ I) :
    shiftedPiece c t₀ t₂ lam phi k s ∈ puncturedDomain ∧
      HasDerivAt (shiftedPiece c t₀ t₂ lam phi k)
        (hamiltonianField (shiftedPiece c t₀ t₂ lam phi k s)) s := by
  obtain ⟨hmem, hcd⟩ := hc (tauPsi t₀ t₂ lam (-(k : ℝ)) s) hs
  have hlam_k : 0 < lam ^ k := zpow_pos hlam k
  have hdil_mem : carnotDilation (lam ^ k) (c (tauPsi t₀ t₂ lam (-(k : ℝ)) s)) ∈ puncturedDomain :=
    (carnotDilation_mem_puncturedDomain_iff hlam_k.ne' _).2 hmem
  refine ⟨(zAxisRotation_mem_puncturedDomain_iff (k • phi) _).2 hdil_mem, ?_⟩
  let T : PhaseSpace →L[ℝ] PhaseSpace :=
    ((zAxisRotation (k • phi)).comp (carnotDilation (lam ^ k))).toContinuousLinearMap
  refine (T.hasFDerivAt.comp_hasDerivAt s
    (hcd.scomp s (hasDerivAt_tauPsi t₀ t₂ lam (-(k : ℝ)) s))).congr_deriv ?_
  have hexp : lam ^ (2 * -(k : ℝ)) = (lam ^ k) ^ (-2 : ℤ) := by
    rw [← zpow_mul lam k (-2), show (2 * -(k : ℝ)) = ((k * (-2 : ℤ) : ℤ) : ℝ) by push_cast; ring,
      Real.rpow_intCast]
  simp only [shiftedPiece, T, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    map_smul, hexp, hamiltonianField_zAxisRotation (k • phi) hdil_mem,
    hamiltonianField_carnotDilation hlam_k hmem]

/-- If $c$ solves Hamilton's equations on $I \supseteq [t_0, t_2]$ and satisfies the endpoint
gluing condition $c(t_2) = \rho_\varphi(\delta_\lambda(c(t_0)))$, then `pastedCurve` is a
Kepler-Heisenberg orbit on the entire maximal domain $I^*$. -/
theorem isKhOrbitOn_pastedCurve {c : ℝ → PhaseSpace} {I : Set ℝ} {t₀ t₂ lam phi : ℝ}
    (hc : IsKhOrbitOn c I) (hI : Set.Icc t₀ t₂ ⊆ I) (ht : t₀ < t₂) (hlam : 0 < lam)
    (hend : c t₂ = zAxisRotation phi (carnotDilation lam (c t₀))) :
    IsKhOrbitOn (pastedCurve c t₀ t₂ lam phi) (maximalDomain t₀ t₂ lam) := by
  have hmem_piece : ∀ (m : ℤ) {s : ℝ},
      s ∈ Set.Icc (tauPsi t₀ t₂ lam (m : ℝ) t₀) (tauPsi t₀ t₂ lam (m : ℝ) t₂) →
        tauPsi t₀ t₂ lam (-(m : ℝ)) s ∈ I := fun m {_} hs ↦
    hI (by simpa [tauPsi_neg_cancel hlam] using
      tauPsi_mem_Icc_of_mem (t₀ := t₀) (t₂ := t₂) hlam (-(m : ℝ)) hs)
  intro t htI
  let k : ℤ := ⌊xi t₀ t₂ lam t⌋
  have htk : t ∈ Set.Ico (tauPsi t₀ t₂ lam (k : ℝ) t₀) (tauPsi t₀ t₂ lam (k : ℝ) t₂) :=
    (mem_Ico_tauPsi_iff_floor_xi_eq hlam ht htI k).mpr rfl
  have heq_t : pastedCurve c t₀ t₂ lam phi t = shiftedPiece c t₀ t₂ lam phi k t :=
    pastedCurve_eq_on_shifted_Icc hlam ht hend ⟨htk.1, htk.2.le⟩
  obtain ⟨hpunc_k, hderiv_k⟩ := hasDerivAt_shiftedPiece (phi := phi) hc hlam k
    (hmem_piece k ⟨htk.1, htk.2.le⟩)
  refine ⟨heq_t.symm ▸ hpunc_k, ?_⟩
  rcases lt_or_eq_of_le htk.1 with hlt | heq
  · rw [heq_t]
    exact hderiv_k.congr_of_eventuallyEq (by
      filter_upwards [Icc_mem_nhds hlt htk.2] with s hs
      exact pastedCurve_eq_on_shifted_Icc hlam ht hend hs)
  · have hseam : tauPsi t₀ t₂ lam ((k - 1 : ℤ) : ℝ) t₂ = t := by
      rw [tauPsi_right_eq_add_one_left hlam ((k - 1 : ℤ) : ℝ)]
      simpa [Int.cast_sub, Int.cast_one, sub_add_cancel] using heq
    have hlt_prev : tauPsi t₀ t₂ lam ((k - 1 : ℤ) : ℝ) t₀ < t :=
      hseam ▸ tauPsi_strictMono hlam ((k - 1 : ℤ) : ℝ) ht
    have hmem_prev_t : t ∈ Set.Icc (tauPsi t₀ t₂ lam ((k - 1 : ℤ) : ℝ) t₀)
        (tauPsi t₀ t₂ lam ((k - 1 : ℤ) : ℝ) t₂) := ⟨hlt_prev.le, hseam.ge⟩
    have heq_prev_t : pastedCurve c t₀ t₂ lam phi t = shiftedPiece c t₀ t₂ lam phi (k - 1) t :=
      pastedCurve_eq_on_shifted_Icc hlam ht hend hmem_prev_t
    have hderiv_prev := (hasDerivAt_shiftedPiece (phi := phi) hc hlam (k - 1)
      (hmem_piece (k - 1) hmem_prev_t)).2
    have hleft : HasDerivWithinAt (pastedCurve c t₀ t₂ lam phi)
        (hamiltonianField (pastedCurve c t₀ t₂ lam phi t)) (Set.Iic t) t := by
      rw [heq_prev_t]
      exact hderiv_prev.hasDerivWithinAt.congr_of_eventuallyEq (by
        filter_upwards [Icc_mem_nhdsLE hlt_prev] with s hs
        exact pastedCurve_eq_on_shifted_Icc hlam ht hend ⟨hs.1, hs.2.trans hseam.ge⟩) heq_prev_t
    have hright : HasDerivWithinAt (pastedCurve c t₀ t₂ lam phi)
        (hamiltonianField (pastedCurve c t₀ t₂ lam phi t)) (Set.Ici t) t := by
      rw [heq_t]
      exact hderiv_k.hasDerivWithinAt.congr_of_eventuallyEq (by
        filter_upwards [Icc_mem_nhdsGE htk.2] with s hs
        exact pastedCurve_eq_on_shifted_Icc hlam ht hend ⟨heq.trans_le hs.1, hs.2⟩) heq_t
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := t)]
    exact hleft.union hright

/-- Every Kepler-Heisenberg orbit on an open subset of $\mathbb{R}$ is $C^\infty$. -/
theorem IsKhOrbitOn.contDiffOn {γ : ℝ → PhaseSpace} {U : Set ℝ}
    (hγ : IsKhOrbitOn γ U) (hU : IsOpen U) : ContDiffOn ℝ ∞ γ U := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr hγ.continuousOn
  | succ n ih =>
    intro t ht
    apply ContDiffAt.contDiffWithinAt
    push_cast
    rw [contDiffAt_succ_iff_hasFDerivAt]
    let L : PhaseSpace →L[ℝ] (ℝ →L[ℝ] PhaseSpace) :=
      ContinuousLinearMap.smulRightL ℝ ℝ PhaseSpace (1 : ℝ →L[ℝ] ℝ)
    refine ⟨fun s ↦ L (hamiltonianField (γ s)),
      ⟨U, hU.mem_nhds ht, fun s hs ↦
        (hγ s hs).2.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext_ring (by simp [L]))⟩, ?_⟩
    have hH : ContDiffAt ℝ n hamiltonianField (γ t) :=
      (contDiffOn_hamiltonianField.contDiffAt
        (isOpen_puncturedDomain.mem_nhds (hγ t ht).1)).of_le (by simp)
    exact L.contDiff.contDiffAt.comp t (hH.comp t (ih.contDiffAt (hU.mem_nhds ht)))

/-- Smoothness ($C^\infty$) of the pasted trajectory $C$ on the maximal domain $I^*$. -/
theorem contDiffOn_pastedCurve {c : ℝ → PhaseSpace} {I : Set ℝ} {t₀ t₂ lam phi : ℝ}
    (hc : IsKhOrbitOn c I) (hI : Set.Icc t₀ t₂ ⊆ I) (ht : t₀ < t₂) (hlam : 0 < lam)
    (hend : c t₂ = zAxisRotation phi (carnotDilation lam (c t₀))) :
    ContDiffOn ℝ ∞ (pastedCurve c t₀ t₂ lam phi) (maximalDomain t₀ t₂ lam) :=
  (isKhOrbitOn_pastedCurve hc hI ht hlam hend).contDiffOn (isOpen_maximalDomain t₀ t₂ lam)

/-! ### 3. Collision Limits, Unbounded Ends, and Quasi-Periodic Norm Bounds -/

private lemma configSpace_norm_sq (q : ConfigSpace) :
    ‖q‖ ^ 2 = planarRadiusSq q + q 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, planarRadiusSq_def]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_le_of_koranyiNormFourth (q : ConfigSpace) :
    ‖q‖ ^ 2 ≤ Real.sqrt (koranyiNormFourth q) + koranyiNormFourth q := by
  have hR_sq : planarRadiusSq q ^ 2 ≤ koranyiNormFourth q := by
    rw [koranyiNormFourth_def]; nlinarith [sq_nonneg (q 2)]
  have hR : planarRadiusSq q ≤ Real.sqrt (koranyiNormFourth q) :=
    Real.sqrt_sq (planarRadiusSq_nonneg q) ▸ Real.sqrt_le_sqrt hR_sq
  have hz : q 2 ^ 2 ≤ koranyiNormFourth q := by
    rw [koranyiNormFourth_def]; nlinarith [sq_nonneg (planarRadiusSq q), sq_nonneg (q 2)]
  rw [configSpace_norm_sq]; linarith

private lemma koranyiNormFourth_le_sq_norm_sq_add (q : ConfigSpace) :
    koranyiNormFourth q ≤ (‖q‖ ^ 2 + 8) ^ 2 := by
  rw [koranyiNormFourth_def, configSpace_norm_sq]
  nlinarith [planarRadiusSq_nonneg q, sq_nonneg (q 2)]

private lemma tendsto_zero_of_tendsto_koranyiNormFourth_zero {α : Type*} {l : Filter α}
    {f : α → ConfigSpace} (hf : Filter.Tendsto (fun x ↦ koranyiNormFourth (f x)) l (nhds 0)) :
    Filter.Tendsto f l (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : Filter.Tendsto
      (fun x ↦ Real.sqrt (koranyiNormFourth (f x)) + koranyiNormFourth (f x)) l (nhds 0) := by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hf).add hf
  have hsq : Filter.Tendsto (fun x ↦ ‖f x‖ ^ 2) l (nhds 0) :=
    squeeze_zero (fun x ↦ sq_nonneg ‖f x‖) (fun x ↦ norm_sq_le_of_koranyiNormFourth (f x)) hbound
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq

private lemma tendsto_norm_atTop_of_tendsto_koranyiNormFourth_atTop {α : Type*} {l : Filter α}
    {f : α → ConfigSpace} (hf : Filter.Tendsto (fun x ↦ koranyiNormFourth (f x)) l Filter.atTop) :
    Filter.Tendsto (fun x ↦ ‖f x‖) l Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  let B' : ℝ := max B 0
  filter_upwards [hf.eventually_gt_atTop ((B' ^ 2 + 8) ^ 2)] with x hx
  by_contra! hlt
  have hle : ‖f x‖ ≤ B' := hlt.le.trans (le_max_left B 0)
  have hsq : ‖f x‖ ^ 2 ≤ B' ^ 2 := sq_le_sq' (by linarith [norm_nonneg (f x), le_max_right B 0]) hle
  have hkor : koranyiNormFourth (f x) ≤ (B' ^ 2 + 8) ^ 2 :=
    (koranyiNormFourth_le_sq_norm_sq_add (f x)).trans
      (sq_le_sq' (by nlinarith [sq_nonneg ‖f x‖, sq_nonneg B']) (by linarith))
  linarith

private lemma koranyiNormFourth_pastedCurve (c : ℝ → PhaseSpace) (t₀ t₂ lam phi t : ℝ) :
    koranyiNormFourth (pastedCurve c t₀ t₂ lam phi t).1 =
      (lam ^ 4) ^ ⌊xi t₀ t₂ lam t⌋ * koranyiNormFourth (c (tauFund t₀ t₂ lam t)).1 := by
  rw [pastedCurve_def, koranyiNormFourth_zAxisRotation, koranyiNormFourth_carnotDilation,
    ← zpow_natCast (lam ^ ⌊xi t₀ t₂ lam t⌋) 4, ← zpow_mul, mul_comm ⌊xi t₀ t₂ lam t⌋,
    zpow_mul, zpow_natCast]

private lemma tendsto_floor_xi_atTop_of_eventually {l : Filter ℝ} {t₀ t₂ lam : ℝ}
    (hlam : 0 < lam) (ht : t₀ < t₂)
    (hl : ∀ k : ℤ, ∀ᶠ t in l, t ∈ maximalDomain t₀ t₂ lam ∧ tauPsi t₀ t₂ lam (k : ℝ) t₀ ≤ t) :
    Filter.Tendsto (fun t ↦ ⌊xi t₀ t₂ lam t⌋) l Filter.atTop := by
  have ht0_dom : t₀ ∈ maximalDomain t₀ t₂ lam := Icc_subset_maximalDomain hlam ht ⟨le_rfl, ht.le⟩
  rw [Filter.tendsto_atTop]; intro k
  have hk_dom : tauPsi t₀ t₂ lam (k : ℝ) t₀ ∈ maximalDomain t₀ t₂ lam :=
    (tauPsi_mem_maximalDomain_iff hlam (k : ℝ) t₀).mpr ht0_dom
  have hk_xi : xi t₀ t₂ lam (tauPsi t₀ t₂ lam (k : ℝ) t₀) = k := by
    rw [xi_tauPsi_eq hlam ht ht0_dom, xi_left, zero_add]
  filter_upwards [hl k] with t ⟨ht_dom, hle⟩
  exact Int.le_floor.mpr (hk_xi ▸ (strictMonoOn_xi hlam ht).monotoneOn hk_dom ht_dom hle)

private lemma tendsto_floor_xi_atBot_of_eventually {l : Filter ℝ} {t₀ t₂ lam : ℝ}
    (hlam : 0 < lam) (ht : t₀ < t₂)
    (hl : ∀ k : ℤ, ∀ᶠ t in l, t ∈ maximalDomain t₀ t₂ lam ∧ t < tauPsi t₀ t₂ lam (k : ℝ) t₂) :
    Filter.Tendsto (fun t ↦ ⌊xi t₀ t₂ lam t⌋) l Filter.atBot := by
  have ht2_dom : t₂ ∈ maximalDomain t₀ t₂ lam := Icc_subset_maximalDomain hlam ht ⟨ht.le, le_rfl⟩
  rw [Filter.tendsto_atBot]; intro k
  have hk_dom : tauPsi t₀ t₂ lam (k : ℝ) t₂ ∈ maximalDomain t₀ t₂ lam :=
    (tauPsi_mem_maximalDomain_iff hlam (k : ℝ) t₂).mpr ht2_dom
  have hk_xi : xi t₀ t₂ lam (tauPsi t₀ t₂ lam (k : ℝ) t₂) = ((k + 1 : ℤ) : ℝ) := by
    push_cast; rw [xi_tauPsi_eq hlam ht ht2_dom, xi_right ht.ne hlam, add_comm]
  filter_upwards [hl k] with t ⟨ht_dom, hlt⟩
  exact Int.lt_add_one_iff.mp (Int.floor_lt.mpr (hk_xi ▸ strictMonoOn_xi hlam ht ht_dom hk_dom hlt))

private lemma tendsto_zpow_atTop_zero_of_lt_one {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Filter.Tendsto (fun k : ℤ ↦ r ^ k) Filter.atTop (nhds 0) := by
  have hnat : Filter.Tendsto (fun n : ℕ ↦ r ^ (n : ℤ)) Filter.atTop (nhds 0) := by
    simpa only [zpow_natCast] using tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁
  rw [Metric.tendsto_atTop] at hnat ⊢; intro ε hε; obtain ⟨N, hN⟩ := hnat ε hε
  refine ⟨(N : ℤ), fun k hk ↦ ?_⟩
  lift k to ℕ using (Nat.cast_nonneg N).trans hk; exact hN k (Int.ofNat_le.mp hk)

private lemma tendsto_zpow_atBot_zero_of_one_lt {r : ℝ} (hr : 1 < r) :
    Filter.Tendsto (fun k : ℤ ↦ r ^ k) Filter.atBot (nhds 0) :=
  ((tendsto_zpow_atTop_zero_of_lt_one (inv_nonneg.mpr (zero_le_one.trans hr.le))
    (inv_lt_one_of_one_lt₀ hr)).comp Filter.tendsto_neg_atBot_atTop).congr fun _ ↦ by
    rw [Function.comp_apply, inv_zpow, zpow_neg, inv_inv]

private lemma tendsto_zpow_atTop_atTop_of_one_lt {r : ℝ} (hr : 1 < r) :
    Filter.Tendsto (fun k : ℤ ↦ r ^ k) Filter.atTop Filter.atTop := by
  have hnat : Filter.Tendsto (fun n : ℕ ↦ r ^ (n : ℤ)) Filter.atTop Filter.atTop := by
    simpa only [zpow_natCast] using tendsto_pow_atTop_atTop_of_one_lt hr
  rw [Filter.tendsto_atTop] at hnat ⊢; intro B
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hnat B)
  refine Filter.eventually_atTop.mpr ⟨(N : ℤ), fun k hk ↦ ?_⟩
  lift k to ℕ using (Nat.cast_nonneg N).trans hk; exact hN k (Int.ofNat_le.mp hk)

private lemma tendsto_zpow_atBot_atTop_of_lt_one {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    Filter.Tendsto (fun k : ℤ ↦ r ^ k) Filter.atBot Filter.atTop :=
  ((tendsto_zpow_atTop_atTop_of_one_lt (one_lt_inv₀ hr₀ |>.mpr hr₁)).comp
    Filter.tendsto_neg_atBot_atTop).congr fun _ ↦ by
    rw [Function.comp_apply, inv_zpow, zpow_neg, inv_inv]

private lemma continuous_koranyiNormFourth_fst :
    Continuous (fun z : PhaseSpace ↦ koranyiNormFourth z.1) := by
  have h (i : Fin 3) : Continuous (fun z : PhaseSpace ↦ z.1 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.comp continuous_fst
  rw [show (fun z : PhaseSpace ↦ koranyiNormFourth z.1) =
    fun z ↦ (z.1 0 ^ 2 + z.1 1 ^ 2) ^ 2 + 16 * z.1 2 ^ 2 from
      funext fun z ↦ by rw [koranyiNormFourth_def, planarRadiusSq_def]]
  exact ((((h 0).pow 2).add ((h 1).pow 2)).pow 2).add (continuous_const.mul ((h 2).pow 2))

private lemma tendsto_pastedCurve_fst_zero_of_tendsto_scale {l : Filter ℝ} {c : ℝ → PhaseSpace}
    {t₀ t₂ lam phi : ℝ} (hlam : 0 < lam) (ht : t₀ < t₂) (hc : ContinuousOn c (Set.Icc t₀ t₂))
    (hdom : ∀ᶠ t in l, t ∈ maximalDomain t₀ t₂ lam)
    (hscale : Filter.Tendsto (fun t ↦ (lam ^ 4) ^ ⌊xi t₀ t₂ lam t⌋) l (nhds 0)) :
    Filter.Tendsto (fun t ↦ (pastedCurve c t₀ t₂ lam phi t).1) l (nhds 0) := by
  apply tendsto_zero_of_tendsto_koranyiNormFourth_zero
  obtain ⟨sₘ, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht.le)
    (continuous_koranyiNormFourth_fst.comp_continuousOn hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hscale.mul_const (koranyiNormFourth (c sₘ).1))
    (Eventually.of_forall fun _ ↦ koranyiNormFourth_nonneg _) ?_
  filter_upwards [hdom] with t htI
  rw [koranyiNormFourth_pastedCurve]
  exact mul_le_mul_of_nonneg_left (hmax (Set.Ico_subset_Icc_self (tauFund_mem_Ico hlam ht htI)))
    (zpow_nonneg (by positivity) _)

private lemma tendsto_norm_pastedCurve_atTop_of_tendsto_scale {l : Filter ℝ} {c : ℝ → PhaseSpace}
    {t₀ t₂ lam phi : ℝ} (hlam : 0 < lam) (ht : t₀ < t₂) (hc : ContinuousOn c (Set.Icc t₀ t₂))
    (hp : ∀ s ∈ Set.Icc t₀ t₂, c s ∈ puncturedDomain)
    (hdom : ∀ᶠ t in l, t ∈ maximalDomain t₀ t₂ lam)
    (hscale : Filter.Tendsto (fun t ↦ (lam ^ 4) ^ ⌊xi t₀ t₂ lam t⌋) l Filter.atTop) :
    Filter.Tendsto (fun t ↦ ‖(pastedCurve c t₀ t₂ lam phi t).1‖) l Filter.atTop := by
  apply tendsto_norm_atTop_of_tendsto_koranyiNormFourth_atTop
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr ht.le)
    (continuous_koranyiNormFourth_fst.comp_continuousOn hc)
  refine Filter.tendsto_atTop_mono' l ?_
    (hscale.atTop_mul_const ((koranyiNormFourth_pos_iff _).2 (hp s₀ hs₀)))
  filter_upwards [hdom] with t htI
  rw [koranyiNormFourth_pastedCurve]
  exact mul_le_mul_of_nonneg_left (hmin (Set.Ico_subset_Icc_self (tauFund_mem_Ico hlam ht htI)))
    (zpow_nonneg (by positivity) _)

/-- **Future collision for $0 < \lambda < 1$**: as $t \to t_{\mathrm{col}}^-$, the configuration
component of `pastedCurve` converges to the origin $0 \in \mathcal{H}$. -/
theorem tendsto_pastedCurve_fst_collisionTime_lt {c : ℝ → PhaseSpace} {t₀ t₂ lam phi : ℝ}
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1) (ht : t₀ < t₂)
    (hc : ContinuousOn c (Set.Icc t₀ t₂)) :
    Filter.Tendsto (fun t ↦ (pastedCurve c t₀ t₂ lam phi t).1)
      (nhdsWithin (collisionTime t₀ t₂ lam) (Set.Iio (collisionTime t₀ t₂ lam))) (nhds 0) := by
  refine tendsto_pastedCurve_fst_zero_of_tendsto_scale hlam₀ ht hc
    (by filter_upwards [self_mem_nhdsWithin] with t ht_lt
        exact (mem_maximalDomain_of_lt_one hlam₁).mpr ht_lt)
    ((tendsto_zpow_atTop_zero_of_lt_one (by positivity)
      (pow_lt_one₀ hlam₀.le hlam₁ (by norm_num))).comp
      (tendsto_floor_xi_atTop_of_eventually hlam₀ ht fun k ↦ ?_))
  have hk : tauPsi t₀ t₂ lam (k : ℝ) t₀ < collisionTime t₀ t₂ lam :=
    (mem_maximalDomain_of_lt_one hlam₁).mp ((tauPsi_mem_maximalDomain_iff hlam₀ (k : ℝ) t₀).mpr
      (Icc_subset_maximalDomain hlam₀ ht ⟨le_rfl, ht.le⟩))
  filter_upwards [Ioo_mem_nhdsLT hk] with t ht_mem
  exact ⟨(mem_maximalDomain_of_lt_one hlam₁).mpr ht_mem.2, ht_mem.1.le⟩

/-- **Past collision for $\lambda > 1$**: as $t \to t_{\mathrm{col}}^+$, the configuration
component of `pastedCurve` converges to the origin $0 \in \mathcal{H}$. -/
theorem tendsto_pastedCurve_fst_collisionTime_gt {c : ℝ → PhaseSpace} {t₀ t₂ lam phi : ℝ}
    (hlam : 1 < lam) (ht : t₀ < t₂) (hc : ContinuousOn c (Set.Icc t₀ t₂)) :
    Filter.Tendsto (fun t ↦ (pastedCurve c t₀ t₂ lam phi t).1)
      (nhdsWithin (collisionTime t₀ t₂ lam) (Set.Ioi (collisionTime t₀ t₂ lam))) (nhds 0) := by
  have hlam₀ : 0 < lam := zero_lt_one.trans hlam
  refine tendsto_pastedCurve_fst_zero_of_tendsto_scale hlam₀ ht hc
    (by filter_upwards [self_mem_nhdsWithin] with t ht_gt
        exact (mem_maximalDomain_of_one_lt hlam).mpr ht_gt)
    ((tendsto_zpow_atBot_zero_of_one_lt (one_lt_pow₀ hlam (by norm_num))).comp
      (tendsto_floor_xi_atBot_of_eventually hlam₀ ht fun k ↦ ?_))
  have hk : collisionTime t₀ t₂ lam < tauPsi t₀ t₂ lam (k : ℝ) t₂ :=
    (mem_maximalDomain_of_one_lt hlam).mp ((tauPsi_mem_maximalDomain_iff hlam₀ (k : ℝ) t₂).mpr
      (Icc_subset_maximalDomain hlam₀ ht ⟨ht.le, le_rfl⟩))
  filter_upwards [Ioo_mem_nhdsGT hk] with t ht_mem
  exact ⟨(mem_maximalDomain_of_one_lt hlam).mpr ht_mem.1, ht_mem.2⟩

/-- **Unbounded past for $0 < \lambda < 1$**: if $c$ avoids collision on $[t_0, t_2]$, then
$\|C(t)_q\| \to +\infty$ as $t \to -\infty$. -/
theorem tendsto_norm_pastedCurve_atBot_of_lt_one {c : ℝ → PhaseSpace} {t₀ t₂ lam phi : ℝ}
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1) (ht : t₀ < t₂)
    (hc : ContinuousOn c (Set.Icc t₀ t₂))
    (hp : ∀ s ∈ Set.Icc t₀ t₂, c s ∈ puncturedDomain) :
    Filter.Tendsto (fun t ↦ ‖(pastedCurve c t₀ t₂ lam phi t).1‖) Filter.atBot Filter.atTop := by
  refine tendsto_norm_pastedCurve_atTop_of_tendsto_scale hlam₀ ht hc hp
    (by filter_upwards [eventually_lt_atBot (collisionTime t₀ t₂ lam)] with t ht_lt
        exact (mem_maximalDomain_of_lt_one hlam₁).mpr ht_lt)
    ((tendsto_zpow_atBot_atTop_of_lt_one (pow_pos hlam₀ 4)
      (pow_lt_one₀ hlam₀.le hlam₁ (by norm_num))).comp
      (tendsto_floor_xi_atBot_of_eventually hlam₀ ht fun k ↦ ?_))
  have hk : tauPsi t₀ t₂ lam (k : ℝ) t₂ < collisionTime t₀ t₂ lam :=
    (mem_maximalDomain_of_lt_one hlam₁).mp ((tauPsi_mem_maximalDomain_iff hlam₀ (k : ℝ) t₂).mpr
      (Icc_subset_maximalDomain hlam₀ ht ⟨ht.le, le_rfl⟩))
  filter_upwards [eventually_lt_atBot (tauPsi t₀ t₂ lam (k : ℝ) t₂)] with t ht_lt
  exact ⟨(mem_maximalDomain_of_lt_one hlam₁).mpr (ht_lt.trans hk), ht_lt⟩

/-- **Unbounded future for $\lambda > 1$**: if $c$ avoids collision on $[t_0, t_2]$, then
$\|C(t)_q\| \to +\infty$ as $t \to +\infty$. -/
theorem tendsto_norm_pastedCurve_atTop_of_one_lt {c : ℝ → PhaseSpace} {t₀ t₂ lam phi : ℝ}
    (hlam : 1 < lam) (ht : t₀ < t₂) (hc : ContinuousOn c (Set.Icc t₀ t₂))
    (hp : ∀ s ∈ Set.Icc t₀ t₂, c s ∈ puncturedDomain) :
    Filter.Tendsto (fun t ↦ ‖(pastedCurve c t₀ t₂ lam phi t).1‖) Filter.atTop Filter.atTop := by
  have hlam₀ : 0 < lam := zero_lt_one.trans hlam
  refine tendsto_norm_pastedCurve_atTop_of_tendsto_scale hlam₀ ht hc hp
    (by filter_upwards [eventually_gt_atTop (collisionTime t₀ t₂ lam)] with t ht_gt
        exact (mem_maximalDomain_of_one_lt hlam).mpr ht_gt)
    ((tendsto_zpow_atTop_atTop_of_one_lt (one_lt_pow₀ hlam (by norm_num))).comp
      (tendsto_floor_xi_atTop_of_eventually hlam₀ ht fun k ↦ ?_))
  have hk : collisionTime t₀ t₂ lam < tauPsi t₀ t₂ lam (k : ℝ) t₀ :=
    (mem_maximalDomain_of_one_lt hlam).mp ((tauPsi_mem_maximalDomain_iff hlam₀ (k : ℝ) t₀).mpr
      (Icc_subset_maximalDomain hlam₀ ht ⟨le_rfl, ht.le⟩))
  filter_upwards [eventually_gt_atTop (tauPsi t₀ t₂ lam (k : ℝ) t₀)] with t ht_gt
  exact ⟨(mem_maximalDomain_of_one_lt hlam).mpr (hk.trans ht_gt), ht_gt.le⟩

private lemma norm_zAxisRotation_fst (phi : ℝ) (z : PhaseSpace) :
    ‖(zAxisRotation phi z).1‖ = ‖z.1‖ := by
  have hsq : ‖(zAxisRotation phi z).1‖ ^ 2 = ‖z.1‖ ^ 2 := by
    rw [configSpace_norm_sq, configSpace_norm_sq, planarRadiusSq_zAxisRotation,
      zAxisRotation_fst_two]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Uniform configuration bounds at $\lambda = 1$**: if $c$ is continuous and avoids collision on
$[t_0, t_2]$, then $\|C(t)_q\|$ is uniformly bounded away from $0$ and $\infty$ on $\mathbb{R}$. -/
theorem exists_norm_pastedCurve_bounds_one {c : ℝ → PhaseSpace} {t₀ t₂ phi : ℝ}
    (ht : t₀ < t₂) (hc : ContinuousOn c (Set.Icc t₀ t₂))
    (hp : ∀ s ∈ Set.Icc t₀ t₂, c s ∈ puncturedDomain) :
    ∃ r R : ℝ, 0 < r ∧
      ∀ t : ℝ, r ≤ ‖(pastedCurve c t₀ t₂ 1 phi t).1‖ ∧ ‖(pastedCurve c t₀ t₂ 1 phi t).1‖ ≤ R := by
  have hcont_norm : ContinuousOn (fun s ↦ ‖(c s).1‖) (Set.Icc t₀ t₂) :=
    (continuous_norm.comp continuous_fst).comp_continuousOn hc
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr ht.le) hcont_norm
  obtain ⟨s₁, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht.le) hcont_norm
  refine ⟨‖(c s₀).1‖, ‖(c s₁).1‖, norm_pos_iff.mpr (hp s₀ hs₀), fun t ↦ ?_⟩
  have hmem : tauFund t₀ t₂ 1 t ∈ Set.Icc t₀ t₂ :=
    Set.Ico_subset_Icc_self (tauFund_mem_Ico zero_lt_one ht (mem_maximalDomain_one t₀ t₂ t))
  rw [show ‖(pastedCurve c t₀ t₂ 1 phi t).1‖ = ‖(c (tauFund t₀ t₂ 1 t)).1‖ by
    simp [pastedCurve_def, norm_zAxisRotation_fst]]
  exact ⟨hmin hmem, hmax hmem⟩

/-! ### 4. Maximal-Domain Identification via Picard-Lindelöf Uniqueness -/

/-- **Maximal-domain identification and global self-similar extension**: if $(c, I)$ is a maximal
Kepler-Heisenberg orbit with $t_0, t_2 \in I$, $t_0 < t_2$, $\lambda > 0$, and
$c(t_2) = \rho_\varphi(\delta_\lambda(c(t_0)))$, then $I = I^*$ and $c$ coincides with
`pastedCurve` throughout $I$. -/
theorem eq_pastedCurve_and_maximalDomain {c : ℝ → PhaseSpace} {I : Set ℝ} {t₀ t₂ lam phi : ℝ}
    (hmax : IsMaximalKhOrbit c I) (ht₀ : t₀ ∈ I) (ht₂ : t₂ ∈ I) (ht : t₀ < t₂)
    (hlam : 0 < lam) (hend : c t₂ = zAxisRotation phi (carnotDilation lam (c t₀))) :
    I = maximalDomain t₀ t₂ lam ∧ ∀ t ∈ I, c t = pastedCurve c t₀ t₂ lam phi t := by
  have hIord : I.OrdConnected := hmax.2.1
  have hc_orb : IsKhOrbitOn c I := hmax.2.2.2.1
  have hIcc : Set.Icc t₀ t₂ ⊆ I := hIord.out ht₀ ht₂
  have hC_orb : IsKhOrbitOn (pastedCurve c t₀ t₂ lam phi) (maximalDomain t₀ t₂ lam) :=
    isKhOrbitOn_pastedCurve hc_orb hIcc ht hlam hend
  have ht₀_max : t₀ ∈ maximalDomain t₀ t₂ lam := Icc_subset_maximalDomain hlam ht ⟨le_rfl, ht.le⟩
  have hsub₁ : maximalDomain t₀ t₂ lam ⊆ I :=
    hmax.2.2.2.2 (maximalDomain t₀ t₂ lam) (pastedCurve c t₀ t₂ lam phi)
      (isOpen_maximalDomain t₀ t₂ lam) (ordConnected_maximalDomain t₀ t₂ lam) hC_orb
      ⟨t₀, ⟨ht₀, ht₀_max⟩, pastedCurve_left c t₀ t₂ lam phi⟩
  have heq_max : Set.EqOn c (pastedCurve c t₀ t₂ lam phi) (maximalDomain t₀ t₂ lam) :=
    eqOn_of_isKhOrbitOn (ordConnected_maximalDomain t₀ t₂ lam) (hc_orb.mono hsub₁) hC_orb
      ht₀_max (pastedCurve_left c t₀ t₂ lam phi).symm
  have hsub₂ : I ⊆ maximalDomain t₀ t₂ lam := by
    intro s hsI
    rcases lt_trichotomy lam 1 with hlt | rfl | hgt
    · rw [mem_maximalDomain_of_lt_one hlt]
      by_contra! hcol_le
      have hcol_I : collisionTime t₀ t₂ lam ∈ I :=
        hIord.out ht₀ hsI ⟨(ht.trans (lt_collisionTime_of_lt_one hlam hlt ht)).le, hcol_le⟩
      have hc_cont : Filter.Tendsto (fun t ↦ (c t).1)
          (𝓝[<] (collisionTime t₀ t₂ lam)) (nhds (c (collisionTime t₀ t₂ lam)).1) :=
        ((continuous_fst.continuousAt.comp (hc_orb _ hcol_I).2.continuousAt).tendsto).mono_left
          nhdsWithin_le_nhds
      have hc_zero : Filter.Tendsto (fun t ↦ (c t).1)
          (𝓝[<] (collisionTime t₀ t₂ lam)) (nhds 0) :=
        (tendsto_pastedCurve_fst_collisionTime_lt (phi := phi) hlam hlt ht
          (hc_orb.continuousOn.mono hIcc)).congr' (by
            filter_upwards [self_mem_nhdsWithin] with t ht_lt
            exact congrArg Prod.fst (heq_max ((mem_maximalDomain_of_lt_one hlt).mpr ht_lt)).symm)
      exact (hc_orb _ hcol_I).1 (tendsto_nhds_unique hc_cont hc_zero)
    · exact mem_maximalDomain_one t₀ t₂ s
    · rw [mem_maximalDomain_of_one_lt hgt]
      by_contra! hle_col
      have hcol_I : collisionTime t₀ t₂ lam ∈ I :=
        hIord.out hsI ht₀ ⟨hle_col, (collisionTime_lt_of_one_lt hgt ht).le⟩
      have hc_cont : Filter.Tendsto (fun t ↦ (c t).1)
          (𝓝[>] (collisionTime t₀ t₂ lam)) (nhds (c (collisionTime t₀ t₂ lam)).1) :=
        ((continuous_fst.continuousAt.comp (hc_orb _ hcol_I).2.continuousAt).tendsto).mono_left
          nhdsWithin_le_nhds
      have hc_zero : Filter.Tendsto (fun t ↦ (c t).1)
          (𝓝[>] (collisionTime t₀ t₂ lam)) (nhds 0) :=
        (tendsto_pastedCurve_fst_collisionTime_gt (phi := phi) hgt ht
          (hc_orb.continuousOn.mono hIcc)).congr' (by
            filter_upwards [self_mem_nhdsWithin] with t ht_gt
            exact congrArg Prod.fst (heq_max ((mem_maximalDomain_of_one_lt hgt).mpr ht_gt)).symm)
      exact (hc_orb _ hcol_I).1 (tendsto_nhds_unique hc_cont hc_zero)
  have hI_eq : I = maximalDomain t₀ t₂ lam := Set.Subset.antisymm hsub₂ hsub₁
  exact ⟨hI_eq, fun t htI ↦ heq_max (hI_eq ▸ htI)⟩

/-- Integer-shift equivariance along a maximal Kepler-Heisenberg orbit satisfying endpoint
self-similarity: $c(\tau_m(t)) = \rho_{m\varphi}(\delta_{\lambda^m}(c(t)))$ for all $t \in I$ and
$m \in \mathbb{Z}$. -/
theorem apply_tauPsi_int_of_isMaximalKhOrbit {c : ℝ → PhaseSpace} {I : Set ℝ}
    {t₀ t₂ lam phi : ℝ} (hmax : IsMaximalKhOrbit c I) (ht₀ : t₀ ∈ I) (ht₂ : t₂ ∈ I)
    (ht : t₀ < t₂) (hlam : 0 < lam)
    (hend : c t₂ = zAxisRotation phi (carnotDilation lam (c t₀)))
    {t : ℝ} (htI : t ∈ I) (m : ℤ) :
    c (tauPsi t₀ t₂ lam (m : ℝ) t) =
      zAxisRotation (m • phi) (carnotDilation (lam ^ m) (c t)) := by
  obtain ⟨hI_eq, heq⟩ := eq_pastedCurve_and_maximalDomain hmax ht₀ ht₂ ht hlam hend
  have ht_max : t ∈ maximalDomain t₀ t₂ lam := hI_eq ▸ htI
  have hm_I : tauPsi t₀ t₂ lam (m : ℝ) t ∈ I := by
    rw [hI_eq, tauPsi_mem_maximalDomain_iff hlam]; exact ht_max
  rw [heq _ hm_I, pastedCurve_tauPsi_int hlam ht ht_max m, ← heq t htI]

/-- Single-step self-similarity along a maximal Kepler-Heisenberg orbit satisfying endpoint
self-similarity: $c(t) = \rho_\varphi(\delta_\lambda(c(\tau_{-1}(t))))$ for all $t \in I$. -/
theorem eq_one_step_of_isMaximalKhOrbit {c : ℝ → PhaseSpace} {I : Set ℝ}
    {t₀ t₂ lam phi : ℝ} (hmax : IsMaximalKhOrbit c I) (ht₀ : t₀ ∈ I) (ht₂ : t₂ ∈ I)
    (ht : t₀ < t₂) (hlam : 0 < lam)
    (hend : c t₂ = zAxisRotation phi (carnotDilation lam (c t₀)))
    {t : ℝ} (htI : t ∈ I) :
    c t = zAxisRotation phi (carnotDilation lam (c (tauPsi t₀ t₂ lam (-1) t))) := by
  obtain ⟨hI_eq, heq⟩ := eq_pastedCurve_and_maximalDomain hmax ht₀ ht₂ ht hlam hend
  have ht_max : t ∈ maximalDomain t₀ t₂ lam := hI_eq ▸ htI
  have hm_I : tauPsi t₀ t₂ lam (-1) t ∈ I := by
    rw [hI_eq, tauPsi_mem_maximalDomain_iff hlam]; exact ht_max
  rw [heq t htI, pastedCurve_eq_one_step hlam ht ht_max, ← heq _ hm_I]

end Papers.arxiv_1912_12375

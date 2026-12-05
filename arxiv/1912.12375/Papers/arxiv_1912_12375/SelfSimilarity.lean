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

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_1912_12375.DilationSign
public import Papers.arxiv_1912_12375.EndpointSymmetry
public import Papers.arxiv_1912_12375.PastedTrajectory

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Set.Finite.Basic

/-!
# Self-Similarity, Quasi-Periodicity, Collision Time, and Orbit Stratification

Formalization of the main self-similarity theorems, the quasi-periodic regime at zero dilational
momentum, the finite-time collision theorem and geometric collision-time series, the three-family
stratification by dilational momentum, and the conditional reduction of the general zero-energy
self-similarity problem from Sections 2 and 4 of Victor Dods and Corey Shanbrom, *Self-similarity
in the Kepler-Heisenberg problem* (`arXiv:1912.12375v2`), proved under standard Lean axioms.

## Main declarations

- **Self-similar orbits and main theorems**: `IsSelfSimilarOrbit`, `isSelfSimilarOrbit_iff`,
  `isSelfSimilarOrbit_iff_tauPsi_int`, `self_similar_of_consecutive_zeros`,
  `isSelfSimilarOrbit_of_isAOrbit`.
- **Quasi-periodicity at $J = 0$**: `IsQuasiPeriodicOrbit`, `isQuasiPeriodicOrbit_iff`,
  `quasi_periodic_coords_of_isAOrbit`, `isQuasiPeriodicOrbit_of_isAOrbit_of_dilMom_eq_zero`,
  `isQuasiPeriodicOrbit_of_isAOrbit`.
- **Collision predicates and finite-time collision**: `ApproachesOrigin`, `approachesOrigin_iff`,
  `HasFiniteFutureCollision`, `hasFiniteFutureCollision_iff`, `HasFinitePastCollision`,
  `hasFinitePastCollision_iff`, `hasSum_collisionTime_sub`, `finite_time_collision_of_isAOrbit`,
  `not_tendsto_fst_zero_atTop_of_isAOrbit`, `not_tendsto_fst_zero_atBot_of_isAOrbit`,
  `not_infinite_future_collision_of_isAOrbit`, `not_infinite_past_collision_of_isAOrbit`.
- **Three-family stratification**: `aOrbit_family_trichotomy`,
  `dilMom_neg_iff_hasFiniteFutureCollision`, `dilMom_pos_iff_hasFinitePastCollision`,
  `dilMom_eq_zero_iff_isQuasiPeriodicOrbit`, `approachesOrigin_iff_dilMom_ne_zero`,
  `aOrbit_stratification`.
- **Zero-energy open conjectures**: `ZAxisZeroEnergySelfSimilarConjecture`,
  `OffZAxisZeroEnergyOscillatoryConjecture`, `ZeroEnergySelfSimilarConjecture`,
  `zeroEnergySelfSimilar_of_conjectures`.

## Source correspondence

Read against `self_sim_jnls_revision.tex`:
- Section 2, Theorem 2.1 (lines 114–116): `isSelfSimilarOrbit_of_isAOrbit`.
- Section 2, Conjectures 2.2, 2.3, and 2.4 (lines 147–169):
  `ZAxisZeroEnergySelfSimilarConjecture`, `OffZAxisZeroEnergyOscillatoryConjecture`,
  `ZeroEnergySelfSimilarConjecture`, `zeroEnergySelfSimilar_of_conjectures`.
- Section 4, Theorem 4.1 (lines 278–292): `IsSelfSimilarOrbit`,
  `isSelfSimilarOrbit_iff_tauPsi_int`, `self_similar_of_consecutive_zeros`.
- Section 4, Corollary 4.2 (lines 313–319): `IsQuasiPeriodicOrbit`,
  `quasi_periodic_coords_of_isAOrbit`, `isQuasiPeriodicOrbit_of_isAOrbit_of_dilMom_eq_zero`,
  `isQuasiPeriodicOrbit_of_isAOrbit`.
- Section 4, Corollary 4.3 (lines 321–331): `ApproachesOrigin`,
  `HasFiniteFutureCollision`, `HasFinitePastCollision`, `hasSum_collisionTime_sub`,
  `finite_time_collision_of_isAOrbit`, `not_tendsto_fst_zero_atTop_of_isAOrbit`,
  `not_tendsto_fst_zero_atBot_of_isAOrbit`.
- Section 4, Corollary 4.4 and Table 1 (lines 335–355):
  `aOrbit_family_trichotomy`, `aOrbit_stratification`.
-/

public section

noncomputable section

open Filter Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_1912_12375

/-! ### 1. Self-Similar Orbits and Main Self-Similarity Theorems -/

/-- Predicate expressing that `(c, I)` is a self-similar Kepler-Heisenberg trajectory: there exist
fundamental-domain endpoints `t₀ < t₂` in `I`, a positive Carnot dilation factor `lam > 0`, and a
rotation angle `phi` such that `I = maximalDomain t₀ t₂ lam` and `c` is obtained throughout `I` by
rotating and Carnot-dilating its fundamental-domain restriction via `tauFund`. -/
def IsSelfSimilarOrbit (c : ℝ → PhaseSpace) (I : Set ℝ) : Prop :=
  ∃ t₀ ∈ I, ∃ t₂ ∈ I, t₀ < t₂ ∧
    ∃ lam : ℝ, 0 < lam ∧ ∃ phi : ℝ,
      I = maximalDomain t₀ t₂ lam ∧
      ∀ t ∈ I, c t = zAxisRotation (⌊xi t₀ t₂ lam t⌋ • phi)
        (carnotDilation (lam ^ ⌊xi t₀ t₂ lam t⌋) (c (tauFund t₀ t₂ lam t)))

/-- Unfolding `IsSelfSimilarOrbit`. -/
theorem isSelfSimilarOrbit_iff (c : ℝ → PhaseSpace) (I : Set ℝ) :
    IsSelfSimilarOrbit c I ↔
      ∃ t₀ ∈ I, ∃ t₂ ∈ I, t₀ < t₂ ∧
        ∃ lam : ℝ, 0 < lam ∧ ∃ phi : ℝ,
          I = maximalDomain t₀ t₂ lam ∧
          ∀ t ∈ I, c t = zAxisRotation (⌊xi t₀ t₂ lam t⌋ • phi)
            (carnotDilation (lam ^ ⌊xi t₀ t₂ lam t⌋) (c (tauFund t₀ t₂ lam t))) :=
  Iff.rfl

/-- Characterization of `IsSelfSimilarOrbit` via equivariance under all integer shifts `tauPsi`
along the maximal domain. -/
theorem isSelfSimilarOrbit_iff_tauPsi_int (c : ℝ → PhaseSpace) (I : Set ℝ) :
    IsSelfSimilarOrbit c I ↔
      ∃ t₀ ∈ I, ∃ t₂ ∈ I, t₀ < t₂ ∧
        ∃ lam : ℝ, 0 < lam ∧ ∃ phi : ℝ,
          I = maximalDomain t₀ t₂ lam ∧
          ∀ (m : ℤ) (t : ℝ), t ∈ I →
            c (tauPsi t₀ t₂ lam (m : ℝ) t) =
              zAxisRotation (m • phi) (carnotDilation (lam ^ m) (c t)) := by
  rw [isSelfSimilarOrbit_iff]
  constructor
  · rintro ⟨t₀, ht₀, t₂, ht₂, ht, lam, hlam, phi, hI, hc⟩
    refine ⟨t₀, ht₀, t₂, ht₂, ht, lam, hlam, phi, hI, fun m t htI ↦ ?_⟩
    have ht_max : t ∈ maximalDomain t₀ t₂ lam := hI ▸ htI
    have hm_I : tauPsi t₀ t₂ lam (m : ℝ) t ∈ I := by
      rw [hI, tauPsi_mem_maximalDomain_iff hlam]; exact ht_max
    have hpasted : ∀ s ∈ I, c s = pastedCurve c t₀ t₂ lam phi s := fun s hs ↦ by
      rw [pastedCurve_def]; exact hc s hs
    rw [hpasted _ hm_I, pastedCurve_tauPsi_int hlam ht ht_max m, ← hpasted t htI]
  · rintro ⟨t₀, ht₀, t₂, ht₂, ht, lam, hlam, phi, hI, hshift⟩
    refine ⟨t₀, ht₀, t₂, ht₂, ht, lam, hlam, phi, hI, fun t htI ↦ ?_⟩
    have ht_max : t ∈ maximalDomain t₀ t₂ lam := hI ▸ htI
    let k : ℤ := ⌊xi t₀ t₂ lam t⌋
    have hfund_I : tauFund t₀ t₂ lam t ∈ I := by
      rw [hI, tauFund_def, tauPsi_mem_maximalDomain_iff hlam]; exact ht_max
    have hstep := hshift k (tauFund t₀ t₂ lam t) hfund_I
    rw [tauFund_def, tauPsi_cancel_neg hlam (k : ℝ) t, ← tauFund_def] at hstep
    exact hstep

/-- **Self-similarity from consecutive equatorial zeros**: for any maximal zero-energy
Kepler-Heisenberg orbit `c` on `I` avoiding the $z$-axis with three consecutive zeros
`t₀ < t₁ < t₂` of $z(t)$, setting $\lambda = \exp(s(t_2) - s(t_0))$ and
$\varphi = \theta(t_2) - \theta(t_0)$ identifies $I$ with `maximalDomain t₀ t₂ lam` and yields
fundamental-domain, single-step, and all-integer-shift self-similarity across $I$. -/
theorem self_similar_of_consecutive_zeros {c : ℝ → PhaseSpace} {I : Set ℝ} {t₀ t₁ t₂ : ℝ}
    (hmax : IsMaximalKhOrbit c I) (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0)
    (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) (hzeros : IsConsecutiveZeros c I t₀ t₁ t₂) :
    let lam := Real.exp (coordS (c t₂) - coordS (c t₀))
    let phi := angleLift c t₀ t₂ - angleLift c t₀ t₀
    I = maximalDomain t₀ t₂ lam ∧
      (∀ t ∈ I, c t = zAxisRotation (⌊xi t₀ t₂ lam t⌋ • phi)
        (carnotDilation (lam ^ ⌊xi t₀ t₂ lam t⌋) (c (tauFund t₀ t₂ lam t)))) ∧
      (∀ t ∈ I, c t = zAxisRotation phi (carnotDilation lam (c (tauPsi t₀ t₂ lam (-1) t)))) ∧
      (∀ (m : ℤ), ∀ t ∈ I,
        c (tauPsi t₀ t₂ lam (m : ℝ) t) =
          zAxisRotation (m • phi) (carnotDilation (lam ^ m) (c t))) := by
  intro lam phi
  have horb : IsKhOrbitOn c I := hmax.2.2.2.1
  have hIord : I.OrdConnected := hmax.2.1
  have ht₀ : t₀ ∈ I := hzeros.1
  have ht₂ : t₂ ∈ I := hzeros.2.2.1
  have ht : t₀ < t₂ := hzeros.2.2.2.1.trans hzeros.2.2.2.2.1
  have hlam : 0 < lam := Real.exp_pos _
  have hend : c t₂ = zAxisRotation phi (carnotDilation lam (c t₀)) :=
    endpoint_eq_zAxisRotation_carnotDilation horb hIord hH hoff hzeros
  obtain ⟨hI_eq, hpasted⟩ := eq_pastedCurve_and_maximalDomain hmax ht₀ ht₂ ht hlam hend
  refine ⟨hI_eq, fun t htI ↦ ?_,
    fun t htI ↦ eq_one_step_of_isMaximalKhOrbit hmax ht₀ ht₂ ht hlam hend htI,
    fun m t htI ↦ apply_tauPsi_int_of_isMaximalKhOrbit hmax ht₀ ht₂ ht hlam hend htI m⟩
  rw [← pastedCurve_def]; exact hpasted t htI

private lemma exists_pasted_fundamental_pair_of_isAOrbit {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsAOrbit c I) :
    ∃ t₀ ∈ I, ∃ t₂ ∈ I, t₀ < t₂ ∧ (c t₀).1 2 = 0 ∧ (c t₂).1 2 = 0 ∧
      coordPu (c t₀) = coordPu (c t₂) ∧
      let lam := Real.exp (coordS (c t₂) - coordS (c t₀))
      let phi := angleLift c t₀ t₂ - angleLift c t₀ t₀
      c t₂ = zAxisRotation phi (carnotDilation lam (c t₀)) ∧
        I = maximalDomain t₀ t₂ lam ∧
        ∀ t ∈ I, c t = pastedCurve c t₀ t₂ lam phi t := by
  obtain ⟨t₀, ht₀, t₂, ht₂, ht, hz₀, hz₂, hpu, hend⟩ := exists_fundamental_pair_of_isAOrbit hc
  obtain ⟨hI_eq, hpasted⟩ :=
    eq_pastedCurve_and_maximalDomain hc.1 ht₀ ht₂ ht (Real.exp_pos _) hend
  exact ⟨t₀, ht₀, t₂, ht₂, ht, hz₀, hz₂, hpu, hend, hI_eq, hpasted⟩

/-- **Every Kepler-Heisenberg $A$-orbit is self-similar**: any maximal zero-energy orbit avoiding
the $z$-axis whose $z$-coordinate vanishes at least three times satisfies `IsSelfSimilarOrbit`. -/
theorem isSelfSimilarOrbit_of_isAOrbit {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsAOrbit c I) : IsSelfSimilarOrbit c I := by
  obtain ⟨t₀, ht₀, t₂, ht₂, ht, _, _, _, _, hI_eq, hpasted⟩ :=
    exists_pasted_fundamental_pair_of_isAOrbit hc
  refine ⟨t₀, ht₀, t₂, ht₂, ht, Real.exp (coordS (c t₂) - coordS (c t₀)), Real.exp_pos _,
    angleLift c t₀ t₂ - angleLift c t₀ t₀, hI_eq, fun t htI ↦ ?_⟩
  rw [← pastedCurve_def]; exact hpasted t htI

/-! ### 2. Quasi-Periodicity at Zero Dilational Momentum -/

/-- Predicate expressing that `(c, I)` is a globally defined quasi-periodic orbit modulo $z$-axis
rotations: `I = Set.univ` and there exist period `T > 0` and rotation angle `phi` such that
`c (t + T) = zAxisRotation phi (c t)` for all `t : ℝ`. -/
def IsQuasiPeriodicOrbit (c : ℝ → PhaseSpace) (I : Set ℝ) : Prop :=
  I = Set.univ ∧ ∃ T : ℝ, 0 < T ∧ ∃ phi : ℝ, ∀ t : ℝ, c (t + T) = zAxisRotation phi (c t)

/-- Unfolding `IsQuasiPeriodicOrbit`. -/
theorem isQuasiPeriodicOrbit_iff (c : ℝ → PhaseSpace) (I : Set ℝ) :
    IsQuasiPeriodicOrbit c I ↔
      I = Set.univ ∧ ∃ T : ℝ, 0 < T ∧ ∃ phi : ℝ, ∀ t : ℝ, c (t + T) = zAxisRotation phi (c t) :=
  Iff.rfl

private lemma eq_of_hasDerivAt_zero_univ {f : ℝ → ℝ} (hf : ∀ t : ℝ, HasDerivAt f 0 t)
    (t s : ℝ) : f t = f s := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := fun _ ↦ 0)
    (C := 0) (fun x _ ↦ (hf x).hasDerivWithinAt) (fun _ _ ↦ by simp) convex_univ
    (Set.mem_univ s) (Set.mem_univ t)
  simpa [sub_eq_zero] using h

/-- **Coordinate periodicity and angle quasi-periodicity at zero dilational momentum**: for any
$A$-orbit `(c, I)` with vanishing dilational momentum, there exist fundamental-domain endpoints
`t₀ < t₂` in `I` such that `T = t₂ - t₀ > 0` and `phi = angleLift c t₀ t₂ - angleLift c t₀ t₀`
satisfy `I = Set.univ`, `c (t + T) = zAxisRotation phi (c t)`, periodicity of `coordS`, `coordU`,
and `coordPu` with period `T`, and additive quasi-periodicity
`angleLift c t₀ (t + T) = angleLift c t₀ t + phi` for all `t : ℝ`. -/
theorem quasi_periodic_coords_of_isAOrbit {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsAOrbit c I) (hJ : ∃ tₛ ∈ I, dilMom (c tₛ) = 0) :
    ∃ t₀ ∈ I, ∃ t₂ ∈ I, t₀ < t₂ ∧
      let T := t₂ - t₀
      let phi := angleLift c t₀ t₂ - angleLift c t₀ t₀
      0 < T ∧ I = Set.univ ∧
        (∀ t : ℝ, c (t + T) = zAxisRotation phi (c t)) ∧
        Function.Periodic (fun t ↦ coordS (c t)) T ∧
        Function.Periodic (fun t ↦ coordU (c t)) T ∧
        Function.Periodic (fun t ↦ coordPu (c t)) T ∧
        (∀ t : ℝ, angleLift c t₀ (t + T) = angleLift c t₀ t + phi) := by
  obtain ⟨tₛ, htₛ, hJₛ⟩ := hJ
  obtain ⟨t₀, ht₀, t₂, ht₂, ht, hz₀, hz₂, hpu, hend, hI_eq, _⟩ :=
    exists_pasted_fundamental_pair_of_isAOrbit hc
  have horb := hc.1.2.2.2.1; have hIord := hc.1.2.1; have hH := hc.2.1; have hoff := hc.2.2.1
  have hJ₀ : dilMom (c t₀) = 0 :=
    (dilMom_eq_of_zero_energy horb hIord hH ht₀ htₛ).trans hJₛ
  have hlam1 : Real.exp (coordS (c t₂) - coordS (c t₀)) = 1 :=
    (dilMom_eq_zero_iff_exp_coordS_eq_one horb hIord hH hoff ht₀ ht₂ ht hz₀ hz₂ hpu).mp hJ₀
  have hI_univ : I = Set.univ := by simpa [hlam1] using hI_eq
  let T : ℝ := t₂ - t₀
  let phi : ℝ := angleLift c t₀ t₂ - angleLift c t₀ t₀
  have hT : 0 < T := sub_pos.mpr ht
  have hend1 : c t₂ = zAxisRotation phi (carnotDilation 1 (c t₀)) := by
    simpa [phi, hlam1] using hend
  have hrot : ∀ t : ℝ, c (t + T) = zAxisRotation phi (c t) := fun t ↦ by
    have htI : t ∈ I := hI_univ ▸ Set.mem_univ t
    have hstep := apply_tauPsi_int_of_isMaximalKhOrbit hc.1 ht₀ ht₂ ht zero_lt_one hend1 htI 1
    simpa [T, one_zsmul, zpow_one, carnotDilation_one] using hstep
  have hqp : ∀ t : ℝ, angleLift c t₀ (t + T) = angleLift c t₀ t + phi := by
    have horb_u : IsKhOrbitOn c Set.univ := hI_univ ▸ horb
    have hoff_u : ∀ s ∈ (Set.univ : Set ℝ), c s ∈ offZAxisDomain := hI_univ ▸ hoff
    have hderiv0 : ∀ s : ℝ, HasDerivAt (fun r ↦ angleLift c t₀ (r + T) - angleLift c t₀ r) 0 s :=
      fun s ↦ by
        have hd1 := hasDerivAt_angleLift isOpen_univ Set.ordConnected_univ horb_u hoff_u
          (Set.mem_univ t₀) (Set.mem_univ s)
        have hadd : HasDerivAt (fun r : ℝ ↦ r + T) 1 s := by
          simpa using (hasDerivAt_id s).add_const T
        have hd2 := ((hasDerivAt_angleLift isOpen_univ Set.ordConnected_univ horb_u hoff_u
          (Set.mem_univ t₀) (Set.mem_univ (s + T))).scomp s hadd).congr_deriv (one_smul ℝ _)
        exact (hd2.sub hd1).congr_deriv (by rw [hrot s, coordThetaDot_zAxisRotation, sub_self])
    intro t
    have heq := eq_of_hasDerivAt_zero_univ hderiv0 t t₀
    rw [show t₀ + T = t₂ by dsimp [T]; ring] at heq
    dsimp [phi]; linarith
  exact ⟨t₀, ht₀, t₂, ht₂, ht, hT, hI_univ, hrot,
    fun t ↦ by simp [show t₂ - t₀ = T from rfl, hrot t],
    fun t ↦ by simp [show t₂ - t₀ = T from rfl, hrot t],
    fun t ↦ by simp [show t₂ - t₀ = T from rfl, hrot t], hqp⟩

/-- Every $A$-orbit whose dilational momentum vanishes at some time in `I` is quasi-periodic. -/
theorem isQuasiPeriodicOrbit_of_isAOrbit_of_dilMom_eq_zero {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsAOrbit c I) (hJ : ∃ tₛ ∈ I, dilMom (c tₛ) = 0) :
    IsQuasiPeriodicOrbit c I := by
  obtain ⟨t₀, _, t₂, _, _, hT, hI_univ, hrot, _, _, _, _⟩ :=
    quasi_periodic_coords_of_isAOrbit hc hJ
  exact ⟨hI_univ, t₂ - t₀, hT, angleLift c t₀ t₂ - angleLift c t₀ t₀, hrot⟩

/-- Every $A$-orbit with identically zero dilational momentum on `I` is quasi-periodic. -/
theorem isQuasiPeriodicOrbit_of_isAOrbit {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsAOrbit c I) (hJ : ∀ t ∈ I, dilMom (c t) = 0) :
    IsQuasiPeriodicOrbit c I := by
  obtain ⟨tₛ, htₛ⟩ := hc.1.2.2.1
  exact isQuasiPeriodicOrbit_of_isAOrbit_of_dilMom_eq_zero hc ⟨tₛ, htₛ, hJ tₛ htₛ⟩

/-! ### 3. Collision Predicates, Geometric Collision Series, and Three-Family Trichotomy -/

/-- Predicate expressing that the configuration trajectory `t ↦ (c t).1` on `I` comes arbitrarily
close to the origin $0 \in \mathcal{H}$ (`0 ∈ closure ((fun t ↦ (c t).1) '' I)`). -/
def ApproachesOrigin (c : ℝ → PhaseSpace) (I : Set ℝ) : Prop :=
  (0 : ConfigSpace) ∈ closure ((fun t ↦ (c t).1) '' I)

/-- Unfolding `ApproachesOrigin`. -/
theorem approachesOrigin_iff (c : ℝ → PhaseSpace) (I : Set ℝ) :
    ApproachesOrigin c I ↔ (0 : ConfigSpace) ∈ closure ((fun t ↦ (c t).1) '' I) :=
  Iff.rfl

/-- Predicate expressing that `(c, I)` collides with the origin at a finite future time
`t_col : ℝ`, so `I = (-∞, t_col)` and `(c t).1 → 0` as `t → t_col⁻`. -/
def HasFiniteFutureCollision (c : ℝ → PhaseSpace) (I : Set ℝ) : Prop :=
  ∃ t_col : ℝ, I = Set.Iio t_col ∧
    Filter.Tendsto (fun t ↦ (c t).1) (nhdsWithin t_col (Set.Iio t_col)) (nhds 0)

/-- Unfolding `HasFiniteFutureCollision`. -/
theorem hasFiniteFutureCollision_iff (c : ℝ → PhaseSpace) (I : Set ℝ) :
    HasFiniteFutureCollision c I ↔
      ∃ t_col : ℝ, I = Set.Iio t_col ∧
        Filter.Tendsto (fun t ↦ (c t).1) (nhdsWithin t_col (Set.Iio t_col)) (nhds 0) :=
  Iff.rfl

/-- Predicate expressing that `(c, I)` collides with the origin at a finite past time
`t_col : ℝ`, so `I = (t_col, +∞)` and `(c t).1 → 0` as `t → t_col⁺`. -/
def HasFinitePastCollision (c : ℝ → PhaseSpace) (I : Set ℝ) : Prop :=
  ∃ t_col : ℝ, I = Set.Ioi t_col ∧
    Filter.Tendsto (fun t ↦ (c t).1) (nhdsWithin t_col (Set.Ioi t_col)) (nhds 0)

/-- Unfolding `HasFinitePastCollision`. -/
theorem hasFinitePastCollision_iff (c : ℝ → PhaseSpace) (I : Set ℝ) :
    HasFinitePastCollision c I ↔
      ∃ t_col : ℝ, I = Set.Ioi t_col ∧
        Filter.Tendsto (fun t ↦ (c t).1) (nhdsWithin t_col (Set.Ioi t_col)) (nhds 0) :=
  Iff.rfl

/-- Finite future collision implies that the configuration trajectory approaches the origin. -/
theorem HasFiniteFutureCollision.approachesOrigin {c : ℝ → PhaseSpace} {I : Set ℝ}
    (h : HasFiniteFutureCollision c I) : ApproachesOrigin c I := by
  obtain ⟨t_col, rfl, htend⟩ := h
  exact mem_closure_of_tendsto htend
    (by filter_upwards [self_mem_nhdsWithin] with t ht using Set.mem_image_of_mem _ ht)

/-- Finite past collision implies that the configuration trajectory approaches the origin. -/
theorem HasFinitePastCollision.approachesOrigin {c : ℝ → PhaseSpace} {I : Set ℝ}
    (h : HasFinitePastCollision c I) : ApproachesOrigin c I := by
  obtain ⟨t_col, rfl, htend⟩ := h
  exact mem_closure_of_tendsto htend
    (by filter_upwards [self_mem_nhdsWithin] with t ht using Set.mem_image_of_mem _ ht)

/-- **Geometric series for the time to collision**: for $0 < \lambda < 1$, the lengths
$(t_2 - t_0)\lambda^{2n}$ of successive fundamental domains sum to
$t_{\mathrm{col}} - t_0 = \frac{t_2 - t_0}{1 - \lambda^2}$. -/
theorem hasSum_collisionTime_sub (t₀ t₂ : ℝ) {lam : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam < 1) :
    HasSum (fun n : ℕ ↦ (t₂ - t₀) * lam ^ (2 * n)) (collisionTime t₀ t₂ lam - t₀) := by
  have hgeom : HasSum (fun n : ℕ ↦ (lam ^ 2) ^ n) (1 - lam ^ 2)⁻¹ :=
    hasSum_geometric_of_lt_one (sq_nonneg lam) (pow_lt_one₀ hlam₀.le hlam₁ (by norm_num))
  rw [collisionTime_sub_left, div_eq_mul_inv]
  simpa only [pow_mul] using hgeom.mul_left (t₂ - t₀)

private lemma aOrbit_regime_aux {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsAOrbit c I) {tₛ : ℝ} (htₛ : tₛ ∈ I) :
    ∃ t₀ ∈ I, ∃ t₂ ∈ I, t₀ < t₂ ∧ (c t₀).1 2 = 0 ∧ (c t₂).1 2 = 0 ∧
      let lam := Real.exp (coordS (c t₂) - coordS (c t₀))
      let phi := angleLift c t₀ t₂ - angleLift c t₀ t₀
      I = maximalDomain t₀ t₂ lam ∧
        (∀ t ∈ I, c t = pastedCurve c t₀ t₂ lam phi t) ∧
        ((dilMom (c tₛ) < 0 ∧ lam < 1 ∧ I = Set.Iio (collisionTime t₀ t₂ lam) ∧
            HasFiniteFutureCollision c I ∧ ¬ BddBelow I ∧
            Filter.Tendsto (fun t ↦ ‖(c t).1‖) Filter.atBot Filter.atTop) ∨
         (0 < dilMom (c tₛ) ∧ 1 < lam ∧ I = Set.Ioi (collisionTime t₀ t₂ lam) ∧
            HasFinitePastCollision c I ∧ ¬ BddAbove I ∧
            Filter.Tendsto (fun t ↦ ‖(c t).1‖) Filter.atTop Filter.atTop) ∨
         (dilMom (c tₛ) = 0 ∧ lam = 1 ∧ IsQuasiPeriodicOrbit c I ∧
            ¬ ApproachesOrigin c I ∧ I = Set.univ ∧
            ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, r ≤ ‖(c t).1‖)) := by
  obtain ⟨t₀, ht₀, t₂, ht₂, ht, hz₀, hz₂, hpu, _, hI_eq, hpasted⟩ :=
    exists_pasted_fundamental_pair_of_isAOrbit hc
  have horb := hc.1.2.2.2.1; have hIord := hc.1.2.1; have hH := hc.2.1; have hoff := hc.2.2.1
  have hIcc : Set.Icc t₀ t₂ ⊆ I := hIord.out ht₀ ht₂
  have hc_cont : ContinuousOn c (Set.Icc t₀ t₂) := horb.continuousOn.mono hIcc
  have hp_mem : ∀ s ∈ Set.Icc t₀ t₂, c s ∈ puncturedDomain := fun s hs ↦ (horb s (hIcc hs)).1
  have hJ_eq : dilMom (c tₛ) = dilMom (c t₀) :=
    dilMom_eq_of_zero_energy horb hIord hH htₛ ht₀
  set lam := Real.exp (coordS (c t₂) - coordS (c t₀))
  set phi := angleLift c t₀ t₂ - angleLift c t₀ t₀
  refine ⟨t₀, ht₀, t₂, ht₂, ht, hz₀, hz₂, hI_eq, hpasted, ?_⟩
  rcases lt_trichotomy (dilMom (c tₛ)) 0 with hneg | hzero | hpos
  · have hlt : lam < 1 := (dilMom_neg_iff_exp_coordS_lt_one horb hIord hH hoff ht₀ ht₂ ht
      hz₀ hz₂ hpu).mp (hJ_eq ▸ hneg)
    have hI_Iio : I = Set.Iio (collisionTime t₀ t₂ lam) :=
      hI_eq.trans (maximalDomain_of_lt_one hlt)
    have hfut : HasFiniteFutureCollision c I := ⟨collisionTime t₀ t₂ lam, hI_Iio,
      (tendsto_pastedCurve_fst_collisionTime_lt (phi := phi) (Real.exp_pos _) hlt ht
        hc_cont).congr' (by
          filter_upwards [self_mem_nhdsWithin] with t ht_lt
          exact congrArg Prod.fst (hpasted t (hI_Iio.symm ▸ ht_lt)).symm)⟩
    have hnbdd : ¬ BddBelow I := by
      rw [hI_Iio]; rintro ⟨a, ha⟩
      linarith [ha (Set.mem_Iio.mpr (show min a (collisionTime t₀ t₂ lam) - 1 <
        collisionTime t₀ t₂ lam by linarith [min_le_right a (collisionTime t₀ t₂ lam)])),
        min_le_left a (collisionTime t₀ t₂ lam)]
    have hesc : Filter.Tendsto (fun t ↦ ‖(c t).1‖) Filter.atBot Filter.atTop :=
      (tendsto_norm_pastedCurve_atBot_of_lt_one (phi := phi) (Real.exp_pos _) hlt ht hc_cont
        hp_mem).congr' (by
          filter_upwards [eventually_lt_atBot (collisionTime t₀ t₂ lam)] with t ht_lt
          rw [hpasted t (hI_Iio.symm ▸ ht_lt)])
    exact Or.inl ⟨hneg, hlt, hI_Iio, hfut, hnbdd, hesc⟩
  · have h1 : lam = 1 := (dilMom_eq_zero_iff_exp_coordS_eq_one horb hIord hH hoff ht₀ ht₂ ht
      hz₀ hz₂ hpu).mp (hJ_eq ▸ hzero)
    have hI_univ : I = Set.univ := by rw [hI_eq, h1, maximalDomain_one]
    obtain ⟨r, _, hr_pos, hbnds⟩ :=
      exists_norm_pastedCurve_bounds_one (phi := phi) ht hc_cont hp_mem
    have hbnds_c : ∀ t : ℝ, r ≤ ‖(c t).1‖ := fun t ↦ by
      rw [hpasted t (hI_univ ▸ Set.mem_univ t), h1]; exact (hbnds t).1
    have hncol : ¬ ApproachesOrigin c I := fun hcol ↦ by
      rw [approachesOrigin_iff, Metric.mem_closure_iff] at hcol
      obtain ⟨_, ⟨t, _, rfl⟩, hdist⟩ := hcol r hr_pos
      rw [dist_zero_left] at hdist; linarith [hbnds_c t]
    exact Or.inr (Or.inr ⟨hzero, h1,
      isQuasiPeriodicOrbit_of_isAOrbit_of_dilMom_eq_zero hc ⟨tₛ, htₛ, hzero⟩,
      hncol, hI_univ, r, hr_pos, hbnds_c⟩)
  · have hgt : 1 < lam := (dilMom_pos_iff_one_lt_exp_coordS horb hIord hH hoff ht₀ ht₂ ht
      hz₀ hz₂ hpu).mp (hJ_eq ▸ hpos)
    have hI_Ioi : I = Set.Ioi (collisionTime t₀ t₂ lam) :=
      hI_eq.trans (maximalDomain_of_one_lt hgt)
    have hpast : HasFinitePastCollision c I := ⟨collisionTime t₀ t₂ lam, hI_Ioi,
      (tendsto_pastedCurve_fst_collisionTime_gt (phi := phi) hgt ht hc_cont).congr' (by
        filter_upwards [self_mem_nhdsWithin] with t ht_gt
        exact congrArg Prod.fst (hpasted t (hI_Ioi.symm ▸ ht_gt)).symm)⟩
    have hnbdd : ¬ BddAbove I := by
      rw [hI_Ioi]; rintro ⟨b, hb⟩
      linarith [hb (Set.mem_Ioi.mpr (show collisionTime t₀ t₂ lam <
        max b (collisionTime t₀ t₂ lam) + 1 by
          linarith [le_max_right b (collisionTime t₀ t₂ lam)])),
        le_max_left b (collisionTime t₀ t₂ lam)]
    have hesc : Filter.Tendsto (fun t ↦ ‖(c t).1‖) Filter.atTop Filter.atTop :=
      (tendsto_norm_pastedCurve_atTop_of_one_lt (phi := phi) hgt ht hc_cont hp_mem).congr' (by
        filter_upwards [eventually_gt_atTop (collisionTime t₀ t₂ lam)] with t ht_gt
        rw [hpasted t (hI_Ioi.symm ▸ ht_gt)])
    exact Or.inr (Or.inl ⟨hpos, hgt, hI_Ioi, hpast, hnbdd, hesc⟩)

/-- **If an $A$-orbit collides, it does so in finite time**: any $A$-orbit whose configuration
trajectory approaches the origin experiences either a finite future collision or a finite past
collision. -/
theorem finite_time_collision_of_isAOrbit {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsAOrbit c I) (hcol : ApproachesOrigin c I) :
    HasFiniteFutureCollision c I ∨ HasFinitePastCollision c I := by
  obtain ⟨tₛ, htₛ⟩ := hc.1.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, htri⟩ := aOrbit_regime_aux hc htₛ
  rcases htri with ⟨_, _, _, hfut, _, _⟩ | ⟨_, _, _, hpast, _, _⟩ | ⟨_, _, _, hncol, _, _⟩
  · exact Or.inl hfut
  · exact Or.inr hpast
  · exact (hncol hcol).elim

/-- No $A$-orbit defined for arbitrarily large positive times can approach the origin as
$t \to +\infty$. -/
theorem not_tendsto_fst_zero_atTop_of_isAOrbit {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsAOrbit c I) (hI : ∀ᶠ t in Filter.atTop, t ∈ I) :
    ¬ Filter.Tendsto (fun t ↦ (c t).1) Filter.atTop (nhds 0) := by
  intro htend
  have hnorm0 : Filter.Tendsto (fun t ↦ ‖(c t).1‖) Filter.atTop (nhds 0) := by
    simpa using htend.norm
  obtain ⟨tₛ, htₛ⟩ := hc.1.2.2.1
  obtain ⟨t₀, _, t₂, _, _, _, _, _, _, htri⟩ := aOrbit_regime_aux hc htₛ
  rcases htri with ⟨_, _, hI_Iio, _, _, _⟩ | ⟨_, _, _, _, _, hesc⟩ | ⟨_, _, _, _, _, r, hr, hb⟩
  · let t_col := collisionTime t₀ t₂ (Real.exp (coordS (c t₂) - coordS (c t₀)))
    rw [hI_Iio] at hI
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hI
    linarith [Set.mem_Iio.mp (hM (max M t_col) (le_max_left M t_col)), le_max_right M t_col]
  · obtain ⟨t, ht_lt, ht_gt⟩ :=
      ((hnorm0.eventually (gt_mem_nhds zero_lt_one)).and (hesc.eventually_gt_atTop 1)).exists
    linarith
  · obtain ⟨t, ht_lt⟩ := (hnorm0.eventually (gt_mem_nhds hr)).exists
    linarith [hb t]

/-- No $A$-orbit defined for arbitrarily large negative times can approach the origin as
$t \to -\infty$. -/
theorem not_tendsto_fst_zero_atBot_of_isAOrbit {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsAOrbit c I) (hI : ∀ᶠ t in Filter.atBot, t ∈ I) :
    ¬ Filter.Tendsto (fun t ↦ (c t).1) Filter.atBot (nhds 0) := by
  intro htend
  have hnorm0 : Filter.Tendsto (fun t ↦ ‖(c t).1‖) Filter.atBot (nhds 0) := by
    simpa using htend.norm
  obtain ⟨tₛ, htₛ⟩ := hc.1.2.2.1
  obtain ⟨t₀, _, t₂, _, _, _, _, _, _, htri⟩ := aOrbit_regime_aux hc htₛ
  rcases htri with ⟨_, _, _, _, _, hesc⟩ | ⟨_, _, hI_Ioi, _, _, _⟩ | ⟨_, _, _, _, _, r, hr, hb⟩
  · obtain ⟨t, ht_lt, ht_gt⟩ :=
      ((hnorm0.eventually (gt_mem_nhds zero_lt_one)).and (hesc.eventually_gt_atTop 1)).exists
    linarith
  · let t_col := collisionTime t₀ t₂ (Real.exp (coordS (c t₂) - coordS (c t₀)))
    rw [hI_Ioi] at hI
    obtain ⟨M, hM⟩ := Filter.eventually_atBot.mp hI
    linarith [Set.mem_Ioi.mp (hM (min M t_col) (min_le_left M t_col)), min_le_right M t_col]
  · obtain ⟨t, ht_lt⟩ := (hnorm0.eventually (gt_mem_nhds hr)).exists
    linarith [hb t]

/-- No $A$-orbit experiences an infinite-future-time collision (`¬ BddAbove I` with
`(c t).1 → 0` as `t → +∞`). -/
theorem not_infinite_future_collision_of_isAOrbit {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsAOrbit c I) :
    ¬ (¬ BddAbove I ∧ Filter.Tendsto (fun t ↦ (c t).1) Filter.atTop (nhds 0)) := by
  rintro ⟨hnbdd, htend⟩
  obtain ⟨t₀, ht₀⟩ := hc.1.2.2.1
  refine not_tendsto_fst_zero_atTop_of_isAOrbit hc
    (Filter.eventually_atTop.mpr ⟨t₀, fun t ht ↦ ?_⟩) htend
  obtain ⟨s, hs, hts⟩ : ∃ s ∈ I, t < s := by by_contra! hall; exact hnbdd ⟨t, hall⟩
  exact hc.1.2.1.out ht₀ hs ⟨ht, hts.le⟩

/-- No $A$-orbit experiences an infinite-past-time collision (`¬ BddBelow I` with
`(c t).1 → 0` as `t → -∞`). -/
theorem not_infinite_past_collision_of_isAOrbit {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsAOrbit c I) :
    ¬ (¬ BddBelow I ∧ Filter.Tendsto (fun t ↦ (c t).1) Filter.atBot (nhds 0)) := by
  rintro ⟨hnbdd, htend⟩
  obtain ⟨t₀, ht₀⟩ := hc.1.2.2.1
  refine not_tendsto_fst_zero_atBot_of_isAOrbit hc
    (Filter.eventually_atBot.mpr ⟨t₀, fun t ht ↦ ?_⟩) htend
  obtain ⟨s, hs, hst⟩ : ∃ s ∈ I, s < t := by by_contra! hall; exact hnbdd ⟨t, hall⟩
  exact hc.1.2.1.out hs ht₀ ⟨hst.le, ht⟩

/-! ### 4. Three-Family Stratification by Dilational Momentum -/

private lemma not_hasFiniteFuture_and_hasFinitePast {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hf : HasFiniteFutureCollision c I) (hp : HasFinitePastCollision c I) : False := by
  obtain ⟨a, ha, _⟩ := hf; obtain ⟨b, hb, _⟩ := hp
  have hmem : max a b + 1 ∈ Set.Ioi b := Set.mem_Ioi.mpr (by linarith [le_max_right a b])
  linarith [Set.mem_Iio.mp (hb.symm.trans ha ▸ hmem), le_max_left a b]

private lemma not_hasFiniteFuture_and_isQuasiPeriodic {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hf : HasFiniteFutureCollision c I) (hq : IsQuasiPeriodicOrbit c I) : False := by
  obtain ⟨a, ha, _⟩ := hf
  exact (lt_irrefl a) (Set.mem_Iio.mp (ha.symm.trans hq.1 ▸ Set.mem_univ a))

private lemma not_hasFinitePast_and_isQuasiPeriodic {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hp : HasFinitePastCollision c I) (hq : IsQuasiPeriodicOrbit c I) : False := by
  obtain ⟨a, ha, _⟩ := hp
  exact (lt_irrefl a) (Set.mem_Ioi.mp (ha.symm.trans hq.1 ▸ Set.mem_univ a))

/-- **Complete three-family trichotomy for $A$-orbits**: every $A$-orbit admits a self-similar
fundamental pair `(t₀, t₂)` with Carnot dilation factor $\lambda = \exp(s(t_2) - s(t_0))$ and
belongs to one of three mutually exclusive dynamical families:
1. $J < 0$ and $\lambda < 1$: finite future collision and unbounded past;
2. $J > 0$ and $\lambda > 1$: finite past collision and unbounded future;
3. $J = 0$ and $\lambda = 1$: global quasi-periodic motion on $\mathbb{R}$ avoiding collision. -/
theorem aOrbit_family_trichotomy {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsAOrbit c I) {tₛ : ℝ} (htₛ : tₛ ∈ I) :
    ∃ t₀ ∈ I, ∃ t₂ ∈ I, t₀ < t₂ ∧ (c t₀).1 2 = 0 ∧ (c t₂).1 2 = 0 ∧
      let lam := Real.exp (coordS (c t₂) - coordS (c t₀))
      let phi := angleLift c t₀ t₂ - angleLift c t₀ t₀
      I = maximalDomain t₀ t₂ lam ∧
        (∀ t ∈ I, c t = pastedCurve c t₀ t₂ lam phi t) ∧
        ((dilMom (c tₛ) < 0 ∧ lam < 1 ∧ HasFiniteFutureCollision c I ∧ ¬ BddBelow I ∧
            Filter.Tendsto (fun t ↦ ‖(c t).1‖) Filter.atBot Filter.atTop) ∨
         (0 < dilMom (c tₛ) ∧ 1 < lam ∧ HasFinitePastCollision c I ∧ ¬ BddAbove I ∧
            Filter.Tendsto (fun t ↦ ‖(c t).1‖) Filter.atTop Filter.atTop) ∨
         (dilMom (c tₛ) = 0 ∧ lam = 1 ∧ IsQuasiPeriodicOrbit c I ∧
            ¬ ApproachesOrigin c I ∧ I = Set.univ)) := by
  obtain ⟨t₀, ht₀, t₂, ht₂, ht, hz₀, hz₂, hI_eq, hpasted, htri⟩ := aOrbit_regime_aux hc htₛ
  refine ⟨t₀, ht₀, t₂, ht₂, ht, hz₀, hz₂, hI_eq, hpasted, ?_⟩
  rcases htri with ⟨hJ, hl, _, hf, hb, he⟩ | ⟨hJ, hl, _, hp, hb, he⟩ | ⟨hJ, hl, hq, hn, hu, _⟩
  · exact Or.inl ⟨hJ, hl, hf, hb, he⟩
  · exact Or.inr (Or.inl ⟨hJ, hl, hp, hb, he⟩)
  · exact Or.inr (Or.inr ⟨hJ, hl, hq, hn, hu⟩)

/-- **Stratification of $A$-orbits by the sign of dilational momentum**: characterizes the three
qualitative dynamical regimes ($J < 0$, $J > 0$, $J = 0$) along with their unbounded-end and
non-collision properties. -/
theorem aOrbit_stratification {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsAOrbit c I) {tₛ : ℝ} (htₛ : tₛ ∈ I) :
    (dilMom (c tₛ) < 0 ↔ HasFiniteFutureCollision c I) ∧
      (0 < dilMom (c tₛ) ↔ HasFinitePastCollision c I) ∧
      (dilMom (c tₛ) = 0 ↔ IsQuasiPeriodicOrbit c I) ∧
      (dilMom (c tₛ) < 0 → ¬ BddBelow I ∧
        Filter.Tendsto (fun t ↦ ‖(c t).1‖) Filter.atBot Filter.atTop) ∧
      (0 < dilMom (c tₛ) → ¬ BddAbove I ∧
        Filter.Tendsto (fun t ↦ ‖(c t).1‖) Filter.atTop Filter.atTop) ∧
      (dilMom (c tₛ) = 0 → ¬ ApproachesOrigin c I ∧ I = Set.univ) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, htri⟩ := aOrbit_family_trichotomy hc htₛ
  rcases htri with ⟨hJ, _, hf, hb, he⟩ | ⟨hJ, _, hp, hb, he⟩ | ⟨hJ, _, hq, hn, hu⟩
  · refine ⟨⟨fun _ ↦ hf, fun _ ↦ hJ⟩,
      ⟨fun h ↦ (by linarith : False).elim,
       fun h ↦ (not_hasFiniteFuture_and_hasFinitePast hf h).elim⟩,
      ⟨fun h ↦ (by linarith : False).elim,
       fun h ↦ (not_hasFiniteFuture_and_isQuasiPeriodic hf h).elim⟩,
      fun _ ↦ ⟨hb, he⟩, fun h ↦ (by linarith : False).elim, fun h ↦ (by linarith : False).elim⟩
  · refine ⟨⟨fun h ↦ (by linarith : False).elim,
       fun h ↦ (not_hasFiniteFuture_and_hasFinitePast h hp).elim⟩,
      ⟨fun _ ↦ hp, fun _ ↦ hJ⟩,
      ⟨fun h ↦ (by linarith : False).elim,
       fun h ↦ (not_hasFinitePast_and_isQuasiPeriodic hp h).elim⟩,
      fun h ↦ (by linarith : False).elim, fun _ ↦ ⟨hb, he⟩, fun h ↦ (by linarith : False).elim⟩
  · refine ⟨⟨fun h ↦ (by linarith : False).elim,
       fun h ↦ (not_hasFiniteFuture_and_isQuasiPeriodic h hq).elim⟩,
      ⟨fun h ↦ (by linarith : False).elim,
       fun h ↦ (not_hasFinitePast_and_isQuasiPeriodic h hq).elim⟩,
      ⟨fun _ ↦ hq, fun _ ↦ hJ⟩,
      fun h ↦ (by linarith : False).elim, fun h ↦ (by linarith : False).elim, fun _ ↦ ⟨hn, hu⟩⟩

/-- Along any $A$-orbit, negative dilational momentum $J < 0$ is equivalent to finite future
collision. -/
theorem dilMom_neg_iff_hasFiniteFutureCollision {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsAOrbit c I) {tₛ : ℝ} (htₛ : tₛ ∈ I) :
    dilMom (c tₛ) < 0 ↔ HasFiniteFutureCollision c I :=
  (aOrbit_stratification hc htₛ).1

/-- Along any $A$-orbit, positive dilational momentum $J > 0$ is equivalent to finite past
collision. -/
theorem dilMom_pos_iff_hasFinitePastCollision {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsAOrbit c I) {tₛ : ℝ} (htₛ : tₛ ∈ I) :
    0 < dilMom (c tₛ) ↔ HasFinitePastCollision c I :=
  (aOrbit_stratification hc htₛ).2.1

/-- Along any $A$-orbit, zero dilational momentum $J = 0$ is equivalent to quasi-periodic motion
on `Set.univ`. -/
theorem dilMom_eq_zero_iff_isQuasiPeriodicOrbit {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsAOrbit c I) {tₛ : ℝ} (htₛ : tₛ ∈ I) :
    dilMom (c tₛ) = 0 ↔ IsQuasiPeriodicOrbit c I :=
  (aOrbit_stratification hc htₛ).2.2.1

/-- Along any $A$-orbit, the configuration trajectory approaches the origin if and only if the
dilational momentum is nonzero. -/
theorem approachesOrigin_iff_dilMom_ne_zero {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsAOrbit c I) {tₛ : ℝ} (htₛ : tₛ ∈ I) :
    ApproachesOrigin c I ↔ dilMom (c tₛ) ≠ 0 := by
  obtain ⟨hf_iff, hp_iff, _, _, _, hq_end⟩ := aOrbit_stratification hc htₛ
  refine ⟨fun hcol h0 ↦ (hq_end h0).1 hcol, fun hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exact (hf_iff.mp hneg).approachesOrigin
  · exact (hp_iff.mp hpos).approachesOrigin

/-! ### 5. Open Conjectures on General Zero-Energy Orbits -/

/-- Open conjecture stating that every maximal zero-energy Kepler-Heisenberg orbit meeting the
$z$-axis is self-similar. -/
def ZAxisZeroEnergySelfSimilarConjecture : Prop :=
  ∀ (c : ℝ → PhaseSpace) (I : Set ℝ),
    IsMaximalKhOrbit c I →
      (∀ t ∈ I, keplerHeisenbergH (c t) = 0) →
      (∃ t ∈ I, c t ∉ offZAxisDomain) →
      IsSelfSimilarOrbit c I

/-- Unfolding `ZAxisZeroEnergySelfSimilarConjecture`. -/
theorem zAxisZeroEnergySelfSimilarConjecture_iff :
    ZAxisZeroEnergySelfSimilarConjecture ↔
      ∀ (c : ℝ → PhaseSpace) (I : Set ℝ),
        IsMaximalKhOrbit c I →
          (∀ t ∈ I, keplerHeisenbergH (c t) = 0) →
          (∃ t ∈ I, c t ∉ offZAxisDomain) →
          IsSelfSimilarOrbit c I :=
  Iff.rfl

/-- Open conjecture stating that for every maximal zero-energy Kepler-Heisenberg orbit avoiding the
$z$-axis, the vertical coordinate $z(t)$ is oscillatory (has infinitely many zeros in `I`). -/
def OffZAxisZeroEnergyOscillatoryConjecture : Prop :=
  ∀ (c : ℝ → PhaseSpace) (I : Set ℝ),
    IsMaximalKhOrbit c I →
      (∀ t ∈ I, keplerHeisenbergH (c t) = 0) →
      (∀ t ∈ I, c t ∈ offZAxisDomain) →
      Set.Infinite {t ∈ I | (c t).1 2 = 0}

/-- Unfolding `OffZAxisZeroEnergyOscillatoryConjecture`. -/
theorem offZAxisZeroEnergyOscillatoryConjecture_iff :
    OffZAxisZeroEnergyOscillatoryConjecture ↔
      ∀ (c : ℝ → PhaseSpace) (I : Set ℝ),
        IsMaximalKhOrbit c I →
          (∀ t ∈ I, keplerHeisenbergH (c t) = 0) →
          (∀ t ∈ I, c t ∈ offZAxisDomain) →
          Set.Infinite {t ∈ I | (c t).1 2 = 0} :=
  Iff.rfl

/-- Open conjecture stating that every maximal zero-energy Kepler-Heisenberg orbit is
self-similar. -/
def ZeroEnergySelfSimilarConjecture : Prop :=
  ∀ (c : ℝ → PhaseSpace) (I : Set ℝ),
    IsMaximalKhOrbit c I →
      (∀ t ∈ I, keplerHeisenbergH (c t) = 0) →
      IsSelfSimilarOrbit c I

/-- Unfolding `ZeroEnergySelfSimilarConjecture`. -/
theorem zeroEnergySelfSimilarConjecture_iff :
    ZeroEnergySelfSimilarConjecture ↔
      ∀ (c : ℝ → PhaseSpace) (I : Set ℝ),
        IsMaximalKhOrbit c I →
          (∀ t ∈ I, keplerHeisenbergH (c t) = 0) →
          IsSelfSimilarOrbit c I :=
  Iff.rfl

private lemma exists_strict_triple_of_lt {Z : Set ℝ} {a b d : ℝ}
    (ha : a ∈ Z) (hb : b ∈ Z) (hd : d ∈ Z)
    (hab : a < b) (had : a ≠ d) (hbd : b ≠ d) :
    ∃ t₀ ∈ Z, ∃ t₁ ∈ Z, ∃ t₂ ∈ Z, t₀ < t₁ ∧ t₁ < t₂ := by
  rcases lt_or_gt_of_ne had.symm with hda | had'
  · exact ⟨d, hd, a, ha, b, hb, hda, hab⟩
  · rcases lt_or_gt_of_ne hbd.symm with hdb | hbd'
    · exact ⟨a, ha, d, hd, b, hb, had', hdb⟩
    · exact ⟨a, ha, b, hb, d, hd, hab, hbd'⟩

private lemma exists_strict_triple_of_infinite {Z : Set ℝ} (hZ : Z.Infinite) :
    ∃ t₀ ∈ Z, ∃ t₁ ∈ Z, ∃ t₂ ∈ Z, t₀ < t₁ ∧ t₁ < t₂ := by
  obtain ⟨a, ha⟩ := hZ.nonempty
  have hZ1 : (Z \ {a}).Infinite := hZ.sdiff (Set.finite_singleton a)
  obtain ⟨b, hbZ, hba⟩ := hZ1.nonempty
  have hZ2 : ((Z \ {a}) \ {b}).Infinite := hZ1.sdiff (Set.finite_singleton b)
  obtain ⟨d, ⟨hdZ, hda⟩, hdb⟩ := hZ2.nonempty
  have hab : a ≠ b := Ne.symm (Set.mem_singleton_iff.not.mp hba)
  have had : a ≠ d := Ne.symm (Set.mem_singleton_iff.not.mp hda)
  have hbd : b ≠ d := Ne.symm (Set.mem_singleton_iff.not.mp hdb)
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact exists_strict_triple_of_lt ha hbZ hdZ hlt had hbd
  · exact exists_strict_triple_of_lt hbZ ha hdZ hgt hbd had

/-- **Reduction of full zero-energy self-similarity to the two open conjectures**: combining the
$z$-axis zero-energy self-similarity conjecture, the off-$z$-axis oscillatory conjecture, and
`isSelfSimilarOrbit_of_isAOrbit` yields self-similarity of every maximal zero-energy
Kepler-Heisenberg orbit. -/
theorem zeroEnergySelfSimilar_of_conjectures
    (hz : ZAxisZeroEnergySelfSimilarConjecture)
    (hosc : OffZAxisZeroEnergyOscillatoryConjecture) :
    ZeroEnergySelfSimilarConjecture := by
  intro c I hmax hH
  by_cases hex : ∃ t ∈ I, c t ∉ offZAxisDomain
  · exact hz c I hmax hH hex
  · push Not at hex
    obtain ⟨t₀, ⟨ht₀, hz₀⟩, t₁, ⟨ht₁, hz₁⟩, t₂, ⟨ht₂, hz₂⟩, ht₀₁, ht₁₂⟩ :=
      exists_strict_triple_of_infinite (hosc c I hmax hH hex)
    exact isSelfSimilarOrbit_of_isAOrbit
      ⟨hmax, hH, hex, t₀, ht₀, t₁, ht₁, t₂, ht₂, ht₀₁, ht₁₂, hz₀, hz₁, hz₂⟩

end Papers.arxiv_1912_12375

end

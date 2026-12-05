module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "On the information content
   of the difference from hamiltonian evolution", arXiv:1902.04598 (v1),
   https://arxiv.org/abs/1902.04598. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1902_04598.BipotentialPrinciple

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Data.EReal.Operations

/-!
# Mechanical Applications: Viscosity, Elasto-Plasticity, Damage, and Unilateral Contact

This module formalizes all four mechanical applications in Section 2 (Eqs. (11)–(17),
lines 278–438) of Marius Buliga, *On the information content of the difference from hamiltonian
evolution* (`arXiv:1902.04598v1`):

1. **Viscosity and Rayleigh dissipation (Eq. (11), lines 283–301)**: for
   `Φ(q', p') = φ(q')`, computes `Φ*(q'', p'') = χ_{0}(q'') + φ*(p'')`, characterizes
   `∂Φ(q̇, ṗ) = {0} × ∂φ(q̇)`, and derives the Rayleigh viscous Hamiltonian equations.
2. **Elasto-plasticity (Eqs. (12)–(13), lines 306–350)**:
   on product state/momentum spaces `(X × X_I) × (Y × Y_I)` with `Φ(q', q'_I, p', p'_I) = φ(p'_I)`,
   computes `Φ*(q'', q''_I, p'', p''_I) = φ*(q''_I) + χ_{0}(p'') + χ_{0}(p''_I) + χ_{0}(q'')` and
   proves the general system (Eq. (12)) as well as the Hilbert-space reduction
   (`q̇ = ∂_p K(p)`, `ṗ = f(t) - σ`, `q̇_I ∈ ∂φ(σ)`, Eq. (13)).
3. **Damage (Eqs. (14)–(15), lines 357–400)**: on
   `(X × ℝ) × (Y × ℝ)` with state constraint `d ∈ [0, 1]` and rate potential
   `φ(ḋ) = χ_{[0, +∞)}(ḋ) + Y₀ ḋ`, computes `φ*(η_r) = χ_{(-∞, Y₀]}(η_r)`, characterizes
   zero information content via complementarity `0 ≤ ḋ`, `η_r ≤ Y₀`, `(η_r - Y₀) ḋ = 0`, and
   derives the damage evolution system.
4. **Unilateral contact (unnumbered display at line 409; Eqs. (16)–(17), lines 418–436)**:
   computes conjugates of cone indicators via polar cones, characterizes zero information
   content via `q ∈ M`, `q̇ ∈ T(q | M)`, `η_p ∈ N(q | M)`, `⟨q̇, η_p⟩ = 0`, and establishes
   polar duality between `frechetNormalCone` and `posTangentConeAt` for convex sets.
5. **Intended-domain damped harmonic oscillator witness**: instantiates the full framework on
   `ℝ × ℝ` with `H(q, p, t) = (p^2 + q^2)/2` and `φ(v) = (γ/2) v^2`.

## Main declarations

* `Papers.arxiv_1902_04598.rayleighPotential`,
  `Papers.arxiv_1902_04598.fenchelConjugate_rayleighPotential`,
  `Papers.arxiv_1902_04598.mem_subdifferential_rayleighPotential_iff`.
* `Papers.arxiv_1902_04598.prodDualPairing`,
  `Papers.arxiv_1902_04598.elastoplasticPotential`,
  `Papers.arxiv_1902_04598.fenchelConjugate_elastoplasticPotential`,
  `Papers.arxiv_1902_04598.elastoplastic_hilbert_reduction`.
* `Papers.arxiv_1902_04598.damageDissipationPotential`,
  `Papers.arxiv_1902_04598.fenchelConjugate_damageDissipationPotential`,
  `Papers.arxiv_1902_04598.damageInfoContent`,
  `Papers.arxiv_1902_04598.damageInfoContent_nonneg_and_eq_zero_iff`,
  `Papers.arxiv_1902_04598.damage_evolution_system`.
* `Papers.arxiv_1902_04598.polarCone`, `Papers.arxiv_1902_04598.polarConeFlip`,
  `Papers.arxiv_1902_04598.fenchelConjugate_indicatorEReal_cone`,
  `Papers.arxiv_1902_04598.unilateralContactInfoContent`,
  `Papers.arxiv_1902_04598.unilateralContactInfoContent_nonneg_and_eq_zero_iff`,
  `Papers.arxiv_1902_04598.polarConeFlip_frechetNormalCone_eq_posTangentConeAt_of_convex`,
  `Papers.arxiv_1902_04598.unilateralContact_evolution_system`,
  `Papers.arxiv_1902_04598.unilateralContact_evolution_system_convex`.
* `Papers.arxiv_1902_04598.dampedOscillator_witness`.

## Source correspondence

Read against `main.tex`, Section 2 (lines 278–438).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_1902_04598

/-! ### Example 2.1: Viscosity and Rayleigh Dissipation (`main.tex`, lines 283–301) -/

section RayleighDissipation

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

omit [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] in
/-- Dissipation potential `Φ(q', p') = φ(q')` depending only on the state velocity `q'`
(`main.tex`, line 284). -/
def rayleighPotential (φ : X → EReal) (z' : X × Y) : EReal :=
  φ z'.1

omit [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] in
/-- Evaluation of `rayleighPotential`. -/
@[simp, grind =]
theorem rayleighPotential_apply (φ : X → EReal) (q' : X) (p' : Y) :
    rayleighPotential φ (q', p') = φ q' :=
  rfl

/-- Conjugate formula `Φ*(q'', p'') = χ_{0}(q'') + φ*(p'')` (`main.tex`, line 288) when
`dom φ` is nonempty and `B` separates points of `X`. -/
theorem fenchelConjugate_rayleighPotential {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    (hsep : SeparatesPointsLeft B) {φ : X → EReal}
    (hbot : ∀ q, φ q ≠ ⊥) (hdom : (effectiveDomain φ).Nonempty)
    (q'' : X) (p'' : Y) :
    TauCeti.fenchelConjugate (phasePairing B) (rayleighPotential φ) (q'', p'') =
      indicatorEReal ({0} : Set X) q'' + TauCeti.fenchelConjugate B φ p'' := by
  obtain ⟨q₀, _, hq₀⟩ := hdom
  have hφstar_ne_bot : TauCeti.fenchelConjugate B φ p'' ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot B hq₀ p''
  by_cases hq : q'' = 0
  · subst hq
    simp only [indicatorEReal_of_mem (mem_singleton (0 : X)), zero_add]
    apply le_antisymm
    · refine TauCeti.fenchelConjugate_le (phasePairing B) fun ⟨q', p'⟩ ↦ ?_
      simp only [phasePairing_apply, map_zero, LinearMap.zero_apply, add_zero,
        rayleighPotential_apply]
      exact TauCeti.sub_le_fenchelConjugate B φ q' p''
    · refine TauCeti.fenchelConjugate_le B fun q' ↦ ?_
      have h := TauCeti.sub_le_fenchelConjugate (phasePairing B) (rayleighPotential φ)
        (q', (0 : Y)) (0, p'')
      simpa using h
  · simp only [indicatorEReal_of_notMem (mem_singleton_iff.not.mpr hq),
      EReal.top_add_of_ne_bot hφstar_ne_bot]
    rw [eq_top_iff]
    obtain ⟨p₁, hp₁⟩ := hsep q'' hq
    have hq0_fin : φ q₀ = ((φ q₀).toReal : EReal) :=
      (EReal.coe_toReal hq₀ (hbot q₀)).symm
    refine le_of_forall_lt fun c hc ↦ ?_
    induction c using EReal.rec with
    | bot =>
      exact bot_lt_iff_ne_bot.mpr (TauCeti.fenchelConjugate_ne_bot (phasePairing B)
        (x := (q₀, (0 : Y))) (by simp [rayleighPotential, hq₀]) _)
    | top => exact absurd hc (lt_irrefl ⊤)
    | coe r =>
      let t : ℝ := (|r - (B q₀ p'' - (φ q₀).toReal)| + 1) / B q'' p₁
      have ht : r < B q₀ p'' + B q'' (t • p₁) - (φ q₀).toReal := by
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hp₁]
        have habs := le_abs_self (r - (B q₀ p'' - (φ q₀).toReal))
        linarith
      have hsub := TauCeti.sub_le_fenchelConjugate (phasePairing B) (rayleighPotential φ)
        (q₀, t • p₁) (q'', p'')
      rw [phasePairing_apply, rayleighPotential_apply, hq0_fin, ← EReal.coe_sub] at hsub
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ht) hsub

/-- Information content `I(z, z', z'') = φ(q') + φ*(p'') + χ_{0}(q'') - B q' p''` for
Rayleigh dissipation (`main.tex`, line 290). -/
theorem rayleighInfoContent_eq {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    (hsep : SeparatesPointsLeft B) {φ : X → EReal}
    (hbot : ∀ q, φ q ≠ ⊥) (hdom : (effectiveDomain φ).Nonempty)
    (z : X × Y) (q' : X) (p' : Y) (q'' : X) (p'' : Y) :
    separableInfoContent B (rayleighPotential φ) z (q', p') (q'', p'') =
      φ q' + TauCeti.fenchelConjugate B φ p'' + indicatorEReal ({0} : Set X) q'' -
        (B q' p'' : EReal) := by
  rw [separableInfoContent_apply, fenchelConjugate_rayleighPotential hsep hbot hdom q'' p'']
  by_cases hq : q'' = 0
  · subst hq
    simp
  · obtain ⟨q₀, _, hq₀⟩ := hdom
    have hφstar_ne_bot : TauCeti.fenchelConjugate B φ p'' ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot B hq₀ p''
    rw [rayleighPotential_apply, indicatorEReal_of_notMem (mem_singleton_iff.not.mpr hq),
      EReal.top_add_of_ne_bot hφstar_ne_bot,
      EReal.add_top_of_ne_bot (hbot q'),
      EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr ⟨hbot q', hφstar_ne_bot⟩),
      EReal.top_sub_coe, EReal.top_sub_coe]

/-- Subdifferential equivalence `(η_q, η_p) ∈ ∂Φ(dq, dp) ↔ η_q = 0 ∧ η_p ∈ ∂φ(dq)`
(`main.tex`, lines 291–300). -/
theorem mem_subdifferential_rayleighPotential_iff {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    (hsep : SeparatesPointsLeft B) (φ : X → EReal) (dq : X) (dp : Y) (η_q : X) (η_p : Y) :
    (η_q, η_p) ∈ TauCeti.subdifferential (phasePairing B) (rayleighPotential φ) (dq, dp) ↔
      η_q = 0 ∧ η_p ∈ TauCeti.subdifferential B φ dq := by
  by_cases hηq : η_q = 0
  · subst hηq
    simp only [true_and, TauCeti.mem_subdifferential_iff, rayleighPotential_apply,
      phasePairing_apply, map_zero, LinearMap.zero_apply, add_zero]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun q' ↦ h3 (q', dp)⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun ⟨q', _⟩ ↦ h3 q'⟩⟩
  · refine ⟨fun h ↦ False.elim (hηq ?_), fun ⟨h, _⟩ ↦ False.elim (hηq h)⟩
    exfalso
    obtain ⟨p', hp'⟩ := hsep η_q hηq
    have hbot := TauCeti.ne_bot_of_mem_subdifferential (phasePairing B) h
    have htop := TauCeti.ne_top_of_mem_subdifferential (phasePairing B) h
    have h1 := TauCeti.add_le_of_mem_subdifferential (phasePairing B) h (dq, dp + p')
    have h2 := TauCeti.add_le_of_mem_subdifferential (phasePairing B) h (dq, dp - p')
    simp only [rayleighPotential_apply, Prod.mk_sub_mk, sub_self, add_sub_cancel_left,
      sub_sub_cancel_left, phasePairing_apply, map_zero, LinearMap.zero_apply, zero_add,
      map_neg] at h1 h2
    obtain ⟨r, hr⟩ : ∃ r : ℝ, φ dq = r :=
      ⟨(φ dq).toReal, (EReal.coe_toReal htop hbot).symm⟩
    rw [hr, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
    exact hp' (by linarith)

/-- Rayleigh dissipation evolution equations (`main.tex`, Eq. (11)):
`q̇ = ∂_p H`, `-ṗ = ∂_q H + η_p`, `η_p ∈ ∂φ(q̇)`. -/
theorem rayleigh_evolution_system {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    (hsep : SeparatesPointsLeft B) (φ : X → EReal)
    {dq dpH : X} {dp dqH η_p : Y} {η_qX : X}
    (heq_q : dq = dpH + η_qX) (heq_p : -dp = dqH + η_p)
    (hsub : (η_qX, η_p) ∈ TauCeti.subdifferential (phasePairing B) (rayleighPotential φ) (dq, dp)) :
    dq = dpH ∧ -dp = dqH + η_p ∧ η_p ∈ TauCeti.subdifferential B φ dq := by
  obtain ⟨rfl, hηp⟩ := (mem_subdifferential_rayleighPotential_iff hsep φ dq dp η_qX η_p).mp hsub
  exact ⟨by simpa using heq_q, heq_p, hηp⟩

end RayleighDissipation

/-! ### Example 2.2: Elasto-Plasticity (`main.tex`, lines 306–350) -/

section ElastoPlasticity

variable {X Y X_I Y_I : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup X_I] [Module ℝ X_I] [AddCommGroup Y_I] [Module ℝ Y_I]

/-- Direct-sum dual pairing `((q, q_I), (p, p_I)) ↦ B q p + B_I q_I p_I` on
`(X × X_I) × (Y × Y_I)` (`main.tex`, line 309). -/
def prodDualPairing (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (B_I : X_I →ₗ[ℝ] Y_I →ₗ[ℝ] ℝ) :
    (X × X_I) →ₗ[ℝ] (Y × Y_I) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun q p ↦ B q.1 p.1 + B_I q.2 p.2)
    (fun q₁ q₂ p ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun c q p ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun q p₁ p₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (fun c q p ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring)

/-- Evaluation of `prodDualPairing`. -/
@[simp, grind =]
theorem prodDualPairing_apply (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (B_I : X_I →ₗ[ℝ] Y_I →ₗ[ℝ] ℝ)
    (q : X × X_I) (p : Y × Y_I) :
    prodDualPairing B B_I q p = B q.1 p.1 + B_I q.2 p.2 :=
  rfl

/-- Expanded self-duality pairing on `(X × X_I) × (Y × Y_I)` (`main.tex`, line 311). -/
theorem phasePairing_prodDualPairing_apply (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (B_I : X_I →ₗ[ℝ] Y_I →ₗ[ℝ] ℝ)
    (z' z'' : (X × X_I) × (Y × Y_I)) :
    phasePairing (prodDualPairing B B_I) z' z'' =
      B z'.1.1 z''.2.1 + B z''.1.1 z'.2.1 + B_I z'.1.2 z''.2.2 + B_I z''.1.2 z'.2.2 := by
  simp only [phasePairing_apply, prodDualPairing_apply]
  ring

omit [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup X_I] [Module ℝ X_I] [AddCommGroup Y_I] [Module ℝ Y_I] in
/-- Elasto-plastic dissipation potential `Φ((q', q'_I), (p', p'_I)) = φ(p'_I)` (`main.tex`,
line 313). -/
def elastoplasticPotential (φ : Y_I → EReal) (z' : (X × X_I) × (Y × Y_I)) : EReal :=
  φ z'.2.2

omit [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup X_I] [Module ℝ X_I] [AddCommGroup Y_I] [Module ℝ Y_I] in
/-- Evaluation of `elastoplasticPotential`. -/
@[simp, grind =]
theorem elastoplasticPotential_apply (φ : Y_I → EReal)
    (q' : X) (q'_I : X_I) (p' : Y) (p'_I : Y_I) :
    elastoplasticPotential (X := X) (Y := Y) (X_I := X_I) φ ((q', q'_I), (p', p'_I)) = φ p'_I :=
  rfl

/-- Conjugate formula `Φ*((q'', q''_I), (p'', p''_I)) = φ*(q''_I) + χ_{0}(p'') + χ_{0}(p''_I) +
χ_{0}(q'')` (`main.tex`, lines 320–321). -/
theorem fenchelConjugate_elastoplasticPotential {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    {B_I : X_I →ₗ[ℝ] Y_I →ₗ[ℝ] ℝ}
    (hsepX : SeparatesPointsLeft B) (hsepY : SeparatesPointsRight B)
    (hsepYI : SeparatesPointsRight B_I)
    {φ : Y_I → EReal} (hbot : ∀ p, φ p ≠ ⊥) (hdom : (effectiveDomain φ).Nonempty)
    (q'' : X) (q''_I : X_I) (p'' : Y) (p''_I : Y_I) :
    TauCeti.fenchelConjugate (phasePairing (prodDualPairing B B_I))
      (elastoplasticPotential φ) ((q'', q''_I), (p'', p''_I)) =
      TauCeti.fenchelConjugate B_I.flip φ q''_I +
        indicatorEReal ({0} : Set Y) p'' +
        indicatorEReal ({0} : Set Y_I) p''_I +
        indicatorEReal ({0} : Set X) q'' := by
  obtain ⟨p₀, _, hp₀⟩ := hdom
  have hφstar_ne_bot : TauCeti.fenchelConjugate B_I.flip φ q''_I ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot B_I.flip hp₀ q''_I
  have hp0_fin : φ p₀ = ((φ p₀).toReal : EReal) :=
    (EReal.coe_toReal hp₀ (hbot p₀)).symm
  by_cases hp : p'' = 0
  · subst hp
    by_cases hpI : p''_I = 0
    · subst hpI
      by_cases hq : q'' = 0
      · subst hq
        simp only [indicatorEReal_of_mem (mem_singleton _), add_zero]
        apply le_antisymm
        · refine TauCeti.fenchelConjugate_le (phasePairing (prodDualPairing B B_I))
            fun ⟨⟨q', q'_I⟩, ⟨p', p'_I⟩⟩ ↦ ?_
          simp only [phasePairing_prodDualPairing_apply, map_zero, LinearMap.zero_apply,
            zero_add, add_zero, elastoplasticPotential_apply]
          have h := TauCeti.sub_le_fenchelConjugate B_I.flip φ p'_I q''_I
          simpa [LinearMap.flip_apply] using h
        · refine TauCeti.fenchelConjugate_le B_I.flip fun p'_I ↦ ?_
          have h := TauCeti.sub_le_fenchelConjugate (phasePairing (prodDualPairing B B_I))
            (elastoplasticPotential φ) ((0, 0), (0, p'_I)) ((0, q''_I), (0, 0))
          simpa [phasePairing_prodDualPairing_apply, LinearMap.flip_apply] using h
      · simp only [indicatorEReal_of_mem (mem_singleton _), add_zero,
          indicatorEReal_of_notMem (mem_singleton_iff.not.mpr hq),
          EReal.add_top_of_ne_bot hφstar_ne_bot]
        rw [eq_top_iff]
        obtain ⟨p₁, hp₁⟩ := hsepX q'' hq
        refine le_of_forall_lt fun c hc ↦ ?_
        induction c using EReal.rec with
        | bot =>
          exact bot_lt_iff_ne_bot.mpr (TauCeti.fenchelConjugate_ne_bot
            (phasePairing (prodDualPairing B B_I)) (x := ((0, 0), (0, p₀)))
            (by simp [elastoplasticPotential, hp₀]) _)
        | top => exact absurd hc (lt_irrefl ⊤)
        | coe r =>
          let t : ℝ := (|r - (B_I q''_I p₀ - (φ p₀).toReal)| + 1) / B q'' p₁
          have ht : r < B q'' (t • p₁) + B_I q''_I p₀ - (φ p₀).toReal := by
            rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hp₁]
            have habs := le_abs_self (r - (B_I q''_I p₀ - (φ p₀).toReal))
            linarith
          have hsub := TauCeti.sub_le_fenchelConjugate (phasePairing (prodDualPairing B B_I))
            (elastoplasticPotential φ) ((0, 0), (t • p₁, p₀)) ((q'', q''_I), (0, 0))
          rw [phasePairing_prodDualPairing_apply] at hsub
          simp only [map_zero, zero_add, add_zero, elastoplasticPotential_apply] at hsub
          rw [hp0_fin, ← EReal.coe_sub] at hsub
          exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ht) hsub
    · simp only [indicatorEReal_of_mem (mem_singleton _), add_zero,
        indicatorEReal_of_notMem (mem_singleton_iff.not.mpr hpI)]
      have htop_rhs : TauCeti.fenchelConjugate B_I.flip φ q''_I + ⊤ +
          indicatorEReal ({0} : Set X) q'' = ⊤ := by
        rw [EReal.add_top_of_ne_bot hφstar_ne_bot,
          EReal.top_add_of_ne_bot (indicatorEReal_ne_bot _ _)]
      rw [htop_rhs, eq_top_iff]
      obtain ⟨q₁, hq₁⟩ := hsepYI p''_I hpI
      refine le_of_forall_lt fun c hc ↦ ?_
      induction c using EReal.rec with
      | bot =>
        exact bot_lt_iff_ne_bot.mpr (TauCeti.fenchelConjugate_ne_bot
          (phasePairing (prodDualPairing B B_I)) (x := ((0, 0), (0, p₀)))
          (by simp [elastoplasticPotential, hp₀]) _)
      | top => exact absurd hc (lt_irrefl ⊤)
      | coe r =>
        let t : ℝ := (|r - (B_I q''_I p₀ - (φ p₀).toReal)| + 1) / B_I q₁ p''_I
        have ht : r < B_I (t • q₁) p''_I + B_I q''_I p₀ - (φ p₀).toReal := by
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hq₁]
          have habs := le_abs_self (r - (B_I q''_I p₀ - (φ p₀).toReal))
          linarith
        have hsub := TauCeti.sub_le_fenchelConjugate (phasePairing (prodDualPairing B B_I))
          (elastoplasticPotential φ) ((0, t • q₁), (0, p₀)) ((q'', q''_I), (0, p''_I))
        rw [phasePairing_prodDualPairing_apply] at hsub
        simp only [map_zero, zero_add, add_zero, elastoplasticPotential_apply] at hsub
        rw [hp0_fin, ← EReal.coe_sub] at hsub
        exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ht) hsub
  · simp only [indicatorEReal_of_notMem (mem_singleton_iff.not.mpr hp)]
    have htop_rhs : TauCeti.fenchelConjugate B_I.flip φ q''_I + ⊤ +
        indicatorEReal ({0} : Set Y_I) p''_I + indicatorEReal ({0} : Set X) q'' = ⊤ := by
      rw [EReal.add_top_of_ne_bot hφstar_ne_bot,
        EReal.top_add_of_ne_bot (indicatorEReal_ne_bot _ _),
        EReal.top_add_of_ne_bot (indicatorEReal_ne_bot _ _)]
    rw [htop_rhs, eq_top_iff]
    obtain ⟨q₁, hq₁⟩ := hsepY p'' hp
    refine le_of_forall_lt fun c hc ↦ ?_
    induction c using EReal.rec with
    | bot =>
      exact bot_lt_iff_ne_bot.mpr (TauCeti.fenchelConjugate_ne_bot
        (phasePairing (prodDualPairing B B_I)) (x := ((0, 0), (0, p₀)))
        (by simp [elastoplasticPotential, hp₀]) _)
    | top => exact absurd hc (lt_irrefl ⊤)
    | coe r =>
      let t : ℝ := (|r - (B_I q''_I p₀ - (φ p₀).toReal)| + 1) / B q₁ p''
      have ht : r < B (t • q₁) p'' + B_I q''_I p₀ - (φ p₀).toReal := by
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hq₁]
        have habs := le_abs_self (r - (B_I q''_I p₀ - (φ p₀).toReal))
        linarith
      have hsub := TauCeti.sub_le_fenchelConjugate (phasePairing (prodDualPairing B B_I))
        (elastoplasticPotential φ) ((t • q₁, 0), (0, p₀)) ((q'', q''_I), (p'', p''_I))
      rw [phasePairing_prodDualPairing_apply] at hsub
      simp only [map_zero, LinearMap.zero_apply, add_zero, elastoplasticPotential_apply] at hsub
      rw [hp0_fin, ← EReal.coe_sub] at hsub
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ht) hsub

/-- Subdifferential characterization for the elasto-plastic potential (`main.tex`, lines
323–332): `((η_q, η_qI), (η_p, η_pI)) ∈ ∂Φ((dq, dq_I), (dp, dp_I))` iff
`η_q = 0 ∧ η_p = 0 ∧ η_pI = 0 ∧ η_qI ∈ ∂φ(dp_I)`. -/
theorem mem_subdifferential_elastoplasticPotential_iff {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    {B_I : X_I →ₗ[ℝ] Y_I →ₗ[ℝ] ℝ}
    (hsepX : SeparatesPointsLeft B) (hsepY : SeparatesPointsRight B)
    (hsepYI : SeparatesPointsRight B_I)
    (φ : Y_I → EReal) (dq : X) (dq_I : X_I) (dp : Y) (dp_I : Y_I)
    (η_q : X) (η_qI : X_I) (η_p : Y) (η_pI : Y_I) :
    ((η_q, η_qI), (η_p, η_pI)) ∈
      TauCeti.subdifferential (phasePairing (prodDualPairing B B_I))
        (elastoplasticPotential φ) ((dq, dq_I), (dp, dp_I)) ↔
      η_q = 0 ∧ η_p = 0 ∧ η_pI = 0 ∧ η_qI ∈ TauCeti.subdifferential B_I.flip φ dp_I := by
  constructor
  · intro h
    have hbot := TauCeti.ne_bot_of_mem_subdifferential (phasePairing (prodDualPairing B B_I)) h
    have htop := TauCeti.ne_top_of_mem_subdifferential (phasePairing (prodDualPairing B B_I)) h
    obtain ⟨r, hr⟩ : ∃ r : ℝ, φ dp_I = r :=
      ⟨(φ dp_I).toReal, (EReal.coe_toReal htop hbot).symm⟩
    have hηq : η_q = 0 := by
      by_contra hne
      obtain ⟨p', hp'⟩ := hsepX η_q hne
      have h1 := TauCeti.add_le_of_mem_subdifferential (phasePairing (prodDualPairing B B_I)) h
        ((dq, dq_I), (dp + p', dp_I))
      have h2 := TauCeti.add_le_of_mem_subdifferential (phasePairing (prodDualPairing B B_I)) h
        ((dq, dq_I), (dp - p', dp_I))
      simp only [elastoplasticPotential_apply, Prod.mk_sub_mk, sub_self, Prod.fst_zero,
        Prod.snd_zero, add_sub_cancel_left, sub_sub_cancel_left, phasePairing_prodDualPairing_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero, map_neg, hr, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at h1 h2
      exact hp' (by linarith)
    have hηp : η_p = 0 := by
      by_contra hne
      obtain ⟨q', hq'⟩ := hsepY η_p hne
      have h1 := TauCeti.add_le_of_mem_subdifferential (phasePairing (prodDualPairing B B_I)) h
        ((dq + q', dq_I), (dp, dp_I))
      have h2 := TauCeti.add_le_of_mem_subdifferential (phasePairing (prodDualPairing B B_I)) h
        ((dq - q', dq_I), (dp, dp_I))
      simp only [elastoplasticPotential_apply, Prod.mk_sub_mk, sub_self, Prod.fst_zero,
        Prod.snd_zero, add_sub_cancel_left, sub_sub_cancel_left, phasePairing_prodDualPairing_apply,
        map_zero, LinearMap.zero_apply, add_zero, map_neg, LinearMap.neg_apply, hr,
        ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
      exact hq' (by linarith)
    have hηpI : η_pI = 0 := by
      by_contra hne
      obtain ⟨q'_I, hq'_I⟩ := hsepYI η_pI hne
      have h1 := TauCeti.add_le_of_mem_subdifferential (phasePairing (prodDualPairing B B_I)) h
        ((dq, dq_I + q'_I), (dp, dp_I))
      have h2 := TauCeti.add_le_of_mem_subdifferential (phasePairing (prodDualPairing B B_I)) h
        ((dq, dq_I - q'_I), (dp, dp_I))
      simp only [elastoplasticPotential_apply, Prod.mk_sub_mk, sub_self, Prod.fst_zero,
        Prod.snd_zero, add_sub_cancel_left, sub_sub_cancel_left, phasePairing_prodDualPairing_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero, map_neg, LinearMap.neg_apply, hr,
        ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
      exact hq'_I (by linarith)
    refine ⟨hηq, hηp, hηpI, ?_⟩
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hbot, htop, fun p'_I ↦ ?_⟩
    have h1 := TauCeti.add_le_of_mem_subdifferential (phasePairing (prodDualPairing B B_I)) h
      ((dq, dq_I), (dp, p'_I))
    simpa [elastoplasticPotential_apply, hηq, hηp, hηpI, phasePairing_prodDualPairing_apply,
      LinearMap.flip_apply] using h1
  · rintro ⟨rfl, rfl, rfl, hsub⟩
    rw [TauCeti.mem_subdifferential_iff] at hsub ⊢
    refine ⟨hsub.1, hsub.2.1, fun ⟨⟨q', q'_I⟩, ⟨p', p'_I⟩⟩ ↦ ?_⟩
    simpa [elastoplasticPotential_apply, phasePairing_prodDualPairing_apply,
      LinearMap.flip_apply] using hsub.2.2 p'_I

/-- Hilbert-space elasto-plastic reduction (`main.tex`, Eqs. (12)–(13)): for
`H(q, p, q_I, p_I, t) = K(p) + E(q - q_I) - ⟪q, f⟫` with `σ = ∂_q E(q - q_I)`, the system
reduces to `q̇ = ∂_p K(p)`, `ṗ = f - σ`, `q̇_I ∈ ∂φ(σ)`. -/
theorem elastoplastic_hilbert_reduction {H_sp : Type*} [NormedAddCommGroup H_sp]
    [InnerProductSpace ℝ H_sp]
    (φ : H_sp → EReal)
    {dq dpK f dq_I dp dp_I σ η_q η_qI η_p η_pI : H_sp}
    (heq_q : dq = dpK + η_q)
    (heq_qI : dq_I = 0 + η_qI)
    (heq_p : -dp = (σ - f) + η_p)
    (heq_pI : -dp_I = (-σ) + η_pI)
    (hsub : ((η_q, η_qI), (η_p, η_pI)) ∈
      TauCeti.subdifferential
        (phasePairing (prodDualPairing (innerₗ H_sp) (innerₗ H_sp)))
        (elastoplasticPotential φ) ((dq, dq_I), (dp, dp_I))) :
    dq = dpK ∧ dp = f - σ ∧ dq_I ∈ TauCeti.subdifferential (innerₗ H_sp).flip φ σ := by
  have hsep : SeparatesPointsLeft (innerₗ H_sp) := fun x hx ↦
    ⟨x, by simp [innerₗ_apply_apply, hx]⟩
  have hsepR : SeparatesPointsRight (innerₗ H_sp) := fun y hy ↦
    ⟨y, by simp [innerₗ_apply_apply, hy]⟩
  obtain ⟨rfl, rfl, rfl, hηqI⟩ :=
    (mem_subdifferential_elastoplasticPotential_iff hsep hsepR hsepR φ
      dq dq_I dp dp_I η_q η_qI η_p η_pI).mp hsub
  have hdqI : η_qI = dq_I := by simpa using heq_qI.symm
  have hdpI : dp_I = σ := by
    have : -dp_I = -σ := by simpa using heq_pI
    exact neg_injective this
  have hdp : dp = f - σ := by
    have : -dp = σ - f := by simpa using heq_p
    calc dp = -(-dp) := (neg_neg dp).symm
      _ = -(σ - f) := by rw [this]
      _ = f - σ := by abel
  rw [hdqI, hdpI] at hηqI
  exact ⟨by simpa using heq_q, hdp, hηqI⟩

end ElastoPlasticity

/-! ### Example 2.3: Damage (`main.tex`, lines 357–400) -/

section DamageModel

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Damage dissipation potential `φ(ḋ) = χ_{[0, +∞)}(ḋ) + Y₀ ḋ` with yield threshold `Y₀ : ℝ`
(`main.tex`, line 377). -/
def damageDissipationPotential (Y₀ : ℝ) (dd : ℝ) : EReal :=
  indicatorEReal (Ici (0 : ℝ)) dd + ((Y₀ * dd : ℝ) : EReal)

/-- Evaluation of `damageDissipationPotential` for `0 ≤ dd`. -/
theorem damageDissipationPotential_of_nonneg {Y₀ dd : ℝ} (hdd : 0 ≤ dd) :
    damageDissipationPotential Y₀ dd = ((Y₀ * dd : ℝ) : EReal) := by
  simp [damageDissipationPotential, indicatorEReal_of_mem (mem_Ici.mpr hdd)]

/-- Evaluation of `damageDissipationPotential` for `dd < 0`. -/
theorem damageDissipationPotential_of_neg {Y₀ dd : ℝ} (hdd : dd < 0) :
    damageDissipationPotential Y₀ dd = ⊤ := by
  have hnot : dd ∉ Ici (0 : ℝ) := not_le.mpr hdd
  rw [damageDissipationPotential, indicatorEReal_of_notMem hnot,
    EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]

/-- Conjugate formula `φ*(η_r) = χ_{(-∞, Y₀]}(η_r)` (`main.tex`, line 372). -/
theorem fenchelConjugate_damageDissipationPotential (Y₀ η_r : ℝ) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (damageDissipationPotential Y₀) η_r =
      indicatorEReal (Iic Y₀) η_r := by
  by_cases hη : η_r ≤ Y₀
  · simp only [indicatorEReal_of_mem (mem_Iic.mpr hη)]
    apply le_antisymm
    · refine TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ) fun dd ↦ ?_
      by_cases hdd : 0 ≤ dd
      · rw [damageDissipationPotential_of_nonneg hdd, LinearMap.mul_apply', ← EReal.coe_sub,
          ← EReal.coe_zero, EReal.coe_le_coe_iff]
        nlinarith
      · push Not at hdd
        rw [damageDissipationPotential_of_neg hdd, EReal.sub_top]
        exact bot_le
    · have h0 := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ)
        (damageDissipationPotential Y₀) 0 η_r
      simpa [damageDissipationPotential_of_nonneg le_rfl] using h0
  · push Not at hη
    have hnot : η_r ∉ Iic Y₀ := not_le.mpr hη
    simp only [indicatorEReal_of_notMem hnot]
    rw [eq_top_iff]
    refine le_of_forall_lt fun c hc ↦ ?_
    induction c using EReal.rec with
    | bot =>
      exact bot_lt_iff_ne_bot.mpr (TauCeti.fenchelConjugate_ne_bot (LinearMap.mul ℝ ℝ)
        (x := (0 : ℝ)) (by simp [damageDissipationPotential_of_nonneg le_rfl]) _)
    | top => exact absurd hc (lt_irrefl ⊤)
    | coe r =>
      let t : ℝ := max 0 ((r + 1) / (η_r - Y₀))
      have ht0 : 0 ≤ t := le_max_left _ _
      have ht1 : r < t * η_r - Y₀ * t := by
        have hpos : 0 < η_r - Y₀ := sub_pos.mpr hη
        have hge : (r + 1) / (η_r - Y₀) ≤ t := le_max_right _ _
        have hmul : r + 1 ≤ t * (η_r - Y₀) := (div_le_iff₀ hpos).mp hge
        linarith
      have hsub := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ)
        (damageDissipationPotential Y₀) t η_r
      rw [damageDissipationPotential_of_nonneg ht0, LinearMap.mul_apply', ← EReal.coe_sub] at hsub
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ht1) hsub

/-- Subdifferential complementarity for `damageDissipationPotential`:
`η_r ∈ ∂φ(ḋ) ↔ 0 ≤ ḋ ∧ η_r ≤ Y₀ ∧ (η_r - Y₀) * ḋ = 0` (`main.tex`, Eq. (15)). -/
theorem mem_subdifferential_damageDissipationPotential_iff (Y₀ dd η_r : ℝ) :
    η_r ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (damageDissipationPotential Y₀) dd ↔
      0 ≤ dd ∧ η_r ≤ Y₀ ∧ (η_r - Y₀) * dd = 0 := by
  by_cases hdd : 0 ≤ dd
  · simp only [hdd, true_and, TauCeti.mem_subdifferential_iff,
      damageDissipationPotential_of_nonneg hdd, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top,
      not_false_eq_true]
    constructor
    · intro h
      have h0 := h 0
      have h2 := h (dd + 1)
      rw [damageDissipationPotential_of_nonneg le_rfl, LinearMap.mul_apply',
        ← EReal.coe_add, EReal.coe_le_coe_iff] at h0
      rw [damageDissipationPotential_of_nonneg (by linarith), LinearMap.mul_apply',
        ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
      have hle1 : η_r ≤ Y₀ := by linarith
      have hle2 : 0 ≤ (η_r - Y₀) * dd := by linarith
      have hge2 : (η_r - Y₀) * dd ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle1) hdd
      exact ⟨hle1, le_antisymm hge2 hle2⟩
    · rintro ⟨hη, hcomp⟩ w
      by_cases hw : 0 ≤ w
      · rw [damageDissipationPotential_of_nonneg hw, LinearMap.mul_apply',
          ← EReal.coe_add, EReal.coe_le_coe_iff]
        have hmul : (η_r - Y₀) * w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hη) hw
        linarith
      · push Not at hw
        rw [damageDissipationPotential_of_neg hw]
        exact le_top
  · push Not at hdd
    refine ⟨fun h ↦ False.elim (hdd.not_ge ?_), fun ⟨h, _⟩ ↦ False.elim (hdd.not_ge h)⟩
    have htop := TauCeti.ne_top_of_mem_subdifferential (LinearMap.mul ℝ ℝ) h
    exact False.elim (htop (damageDissipationPotential_of_neg hdd))

/-- Constrained damage information content (`main.tex`, lines 370–373):
`I = χ_{[0,1]}(d) + χ_{[0,+∞)}(ḋ) + Y₀ ḋ + χ_{(-∞,Y₀]}(η_r) + χ_{0}(η_p) + χ_{0}(η_q) +`
`χ_{0}(η_d) - ⟪(q̇, ḋ, ṗ, ṙ), (η_q, η_d, η_p, η_r)⟫`. -/
def damageInfoContent (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (Y₀ : ℝ)
    (z dz η : (X × ℝ) × (Y × ℝ)) : EReal :=
  indicatorEReal (Icc (0 : ℝ) 1) z.1.2 +
    damageDissipationPotential Y₀ dz.1.2 +
    indicatorEReal (Iic Y₀) η.2.2 +
    indicatorEReal ({0} : Set Y) η.2.1 +
    indicatorEReal ({0} : Set X) η.1.1 +
    indicatorEReal ({0} : Set ℝ) η.1.2 -
    (phasePairing (prodDualPairing B (LinearMap.mul ℝ ℝ)) dz η : EReal)

/-- Nonnegativity and zero-level characterization of `damageInfoContent`
(`main.tex`, Eq. (15)). -/
theorem damageInfoContent_nonneg_and_eq_zero_iff (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (Y₀ : ℝ)
    (z dz η : (X × ℝ) × (Y × ℝ)) :
    0 ≤ damageInfoContent B Y₀ z dz η ∧
      (damageInfoContent B Y₀ z dz η = 0 ↔
        z.1.2 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ dz.1.2 ∧
          η.1.1 = 0 ∧ η.1.2 = 0 ∧ η.2.1 = 0 ∧
          η.2.2 ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ)
            (damageDissipationPotential Y₀) dz.1.2) := by
  by_cases hd : z.1.2 ∈ Icc (0 : ℝ) 1
  · by_cases hdd : 0 ≤ dz.1.2
    · by_cases hηr : η.2.2 ≤ Y₀
      · by_cases hηp : η.2.1 = 0
        · by_cases hηq : η.1.1 = 0
          · by_cases hηd : η.1.2 = 0
            · have hI : damageInfoContent B Y₀ z dz η =
                  (((Y₀ - η.2.2) * dz.1.2 : ℝ) : EReal) := by
                unfold damageInfoContent
                rw [indicatorEReal_of_mem hd, damageDissipationPotential_of_nonneg hdd,
                  indicatorEReal_of_mem hηr, indicatorEReal_of_mem (mem_singleton_iff.mpr hηp),
                  indicatorEReal_of_mem (mem_singleton_iff.mpr hηq),
                  indicatorEReal_of_mem (mem_singleton_iff.mpr hηd),
                  phasePairing_prodDualPairing_apply, hηp, hηq, hηd]
                simp only [zero_add, add_zero, map_zero, LinearMap.zero_apply,
                  LinearMap.mul_apply', ← EReal.coe_sub]
                congr 1; ring
              rw [hI]
              have hnonneg : 0 ≤ (Y₀ - η.2.2) * dz.1.2 :=
                mul_nonneg (sub_nonneg.mpr hηr) hdd
              refine ⟨EReal.coe_nonneg.mpr hnonneg, ?_⟩
              rw [EReal.coe_eq_zero,
                mem_subdifferential_damageDissipationPotential_iff Y₀ dz.1.2 η.2.2]
              simp only [hd, hdd, hηr, hηp, hηq, hηd, true_and]
              constructor
              · intro h0; linarith
              · intro h0; linarith
            · have hI : damageInfoContent B Y₀ z dz η = ⊤ := by
                unfold damageInfoContent
                rw [indicatorEReal_of_mem hd, damageDissipationPotential_of_nonneg hdd,
                  indicatorEReal_of_mem hηr, indicatorEReal_of_mem (mem_singleton_iff.mpr hηp),
                  indicatorEReal_of_mem (mem_singleton_iff.mpr hηq),
                  indicatorEReal_of_notMem hηd, zero_add, add_zero, add_zero, add_zero,
                  EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.top_sub_coe]
              rw [hI]
              exact ⟨le_top, by simp [hηd]⟩
          · have hI : damageInfoContent B Y₀ z dz η = ⊤ := by
              unfold damageInfoContent
              rw [indicatorEReal_of_mem hd, damageDissipationPotential_of_nonneg hdd,
                indicatorEReal_of_mem hηr, indicatorEReal_of_mem (mem_singleton_iff.mpr hηp),
                indicatorEReal_of_notMem hηq, zero_add, add_zero, add_zero,
                EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
                EReal.top_add_of_ne_bot (indicatorEReal_ne_bot _ _), EReal.top_sub_coe]
            rw [hI]
            exact ⟨le_top, by simp [hηq]⟩
        · have hI : damageInfoContent B Y₀ z dz η = ⊤ := by
            unfold damageInfoContent
            rw [indicatorEReal_of_mem hd, damageDissipationPotential_of_nonneg hdd,
              indicatorEReal_of_mem hηr, indicatorEReal_of_notMem hηp, zero_add, add_zero,
              EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
              EReal.top_add_of_ne_bot (indicatorEReal_ne_bot _ _),
              EReal.top_add_of_ne_bot (indicatorEReal_ne_bot _ _), EReal.top_sub_coe]
          rw [hI]
          exact ⟨le_top, by simp [hηp]⟩
      · have hnot : η.2.2 ∉ Iic Y₀ := hηr
        have hI : damageInfoContent B Y₀ z dz η = ⊤ := by
          unfold damageInfoContent
          rw [indicatorEReal_of_mem hd, damageDissipationPotential_of_nonneg hdd,
            indicatorEReal_of_notMem hnot, zero_add,
            EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
            EReal.top_add_of_ne_bot (indicatorEReal_ne_bot _ _),
            EReal.top_add_of_ne_bot (indicatorEReal_ne_bot _ _),
            EReal.top_add_of_ne_bot (indicatorEReal_ne_bot _ _), EReal.top_sub_coe]
        rw [hI]
        refine ⟨le_top, ?_⟩
        simp only [EReal.top_ne_zero, false_iff, not_and]
        intro _ _ _ _ _ hsub
        exact hηr ((mem_subdifferential_damageDissipationPotential_iff Y₀ dz.1.2 η.2.2).mp hsub).2.1
    · push Not at hdd
      have hI : damageInfoContent B Y₀ z dz η = ⊤ := by
        unfold damageInfoContent
        rw [indicatorEReal_of_mem hd, damageDissipationPotential_of_neg hdd, zero_add,
          EReal.top_add_of_ne_bot (indicatorEReal_ne_bot _ _),
          EReal.top_add_of_ne_bot (indicatorEReal_ne_bot _ _),
          EReal.top_add_of_ne_bot (indicatorEReal_ne_bot _ _),
          EReal.top_add_of_ne_bot (indicatorEReal_ne_bot _ _), EReal.top_sub_coe]
      rw [hI]
      exact ⟨le_top, by simp [hdd.not_ge]⟩
  · have hI : damageInfoContent B Y₀ z dz η = ⊤ := by
      unfold damageInfoContent
      rw [indicatorEReal_of_notMem hd]
      have hne1 : damageDissipationPotential Y₀ dz.1.2 ≠ ⊥ :=
        EReal.add_ne_bot_iff.mpr ⟨indicatorEReal_ne_bot _ _, EReal.coe_ne_bot _⟩
      rw [EReal.top_add_of_ne_bot hne1,
        EReal.top_add_of_ne_bot (indicatorEReal_ne_bot _ _),
        EReal.top_add_of_ne_bot (indicatorEReal_ne_bot _ _),
        EReal.top_add_of_ne_bot (indicatorEReal_ne_bot _ _),
        EReal.top_add_of_ne_bot (indicatorEReal_ne_bot _ _),
        EReal.top_sub_coe]
    rw [hI]
    exact ⟨le_top, by simp [hd]⟩

/-- Coupled damage evolution equations and complementarity inequations (`main.tex`, Eqs. (14)–(15)):
combining the gap equations for `H(q, p, d, r, t) = K(p) + k(r) + (1 - d) E(q) - ⟪q, f(t)⟫` with
`damageInfoContent = 0` yields `q̇ = ∂_p K`, `ḋ = ∂_r k`, `-ṗ = (1 - d) ∂_q E - f(t)`,
`-ṙ = -E(q) + η_r`, `d ∈ [0, 1]`, `ḋ ≥ 0`, and `η_r ∈ ∂φ(ḋ)`. -/
theorem damage_evolution_system (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (Y₀ : ℝ)
    {q dq dpK η_q : X} {d dd drk r dr Eq η_d η_r : ℝ} {p dp dqE f η_p : Y}
    (heq_q : dq = dpK + η_q)
    (heq_d : dd = drk + η_d)
    (heq_p : -dp = ((1 - d) • dqE - f) + η_p)
    (heq_r : -dr = (-Eq) + η_r)
    (hzero : damageInfoContent B Y₀ ((q, d), (p, r)) ((dq, dd), (dp, dr))
      ((η_q, η_d), (η_p, η_r)) = 0) :
    dq = dpK ∧ dd = drk ∧ -dp = (1 - d) • dqE - f ∧ -dr = -Eq + η_r ∧
      d ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ dd ∧
      η_r ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (damageDissipationPotential Y₀) dd := by
  obtain ⟨hd, hdd, rfl, rfl, rfl, hsub⟩ :=
    (damageInfoContent_nonneg_and_eq_zero_iff B Y₀ ((q, d), (p, r)) ((dq, dd), (dp, dr))
      ((η_q, η_d), (η_p, η_r))).2.mp hzero
  exact ⟨by simpa using heq_q, by simpa using heq_d, by simpa using heq_p, heq_r, hd, hdd, hsub⟩

end DamageModel

/-! ### Example 2.4: Unilateral Contact (`main.tex`, lines 406–437) -/

section UnilateralContact

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Polar cone `K^∘ = {u ∈ Y | ∀ v ∈ K, B v u ≤ 0}` of a subset `K ⊆ X`. -/
def polarCone (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (K : Set X) : Set Y :=
  {u : Y | ∀ v ∈ K, B v u ≤ 0}

/-- Transposed polar cone `N^∘ = {v ∈ X | ∀ u ∈ N, B v u ≤ 0}` of a subset `N ⊆ Y`. -/
def polarConeFlip (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (N : Set Y) : Set X :=
  {v : X | ∀ u ∈ N, B v u ≤ 0}

/-- Positive cone property (`0 ∈ K` and `t • v ∈ K` for `t > 0`, `v ∈ K`). -/
def IsConeSet {E : Type*} [AddCommMonoid E] [Module ℝ E] (K : Set E) : Prop :=
  (0 : E) ∈ K ∧ ∀ ⦃t : ℝ⦄, 0 < t → ∀ ⦃v : E⦄, v ∈ K → t • v ∈ K

/-- The conjugate of the indicator `χ_K` of a cone `K ⊆ X` is the indicator `χ_{K^∘}` of its
polar cone (`main.tex`, lines 409–412). -/
theorem fenchelConjugate_indicatorEReal_cone (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) {K : Set X}
    (hK : IsConeSet K) (u : Y) :
    TauCeti.fenchelConjugate B (indicatorEReal K) u = indicatorEReal (polarCone B K) u := by
  by_cases hu : u ∈ polarCone B K
  · simp only [indicatorEReal_of_mem hu]
    apply le_antisymm
    · refine TauCeti.fenchelConjugate_le B fun v ↦ ?_
      by_cases hv : v ∈ K
      · rw [indicatorEReal_of_mem hv, sub_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff]
        exact hu v hv
      · rw [indicatorEReal_of_notMem hv, EReal.sub_top]
        exact bot_le
    · have h0 := TauCeti.sub_le_fenchelConjugate B (indicatorEReal K) 0 u
      simpa [indicatorEReal_of_mem hK.1] using h0
  · simp only [indicatorEReal_of_notMem hu]
    rw [eq_top_iff]
    simp only [polarCone, mem_ofPred_eq, not_forall, not_le] at hu
    obtain ⟨v, hvK, hvu⟩ := hu
    refine le_of_forall_lt fun c hc ↦ ?_
    induction c using EReal.rec with
    | bot =>
      exact bot_lt_iff_ne_bot.mpr (TauCeti.fenchelConjugate_ne_bot B
        (x := (0 : X)) (by simp [indicatorEReal_of_mem hK.1]) _)
    | top => exact absurd hc (lt_irrefl ⊤)
    | coe r =>
      let t : ℝ := max 1 ((r + 1) / B v u)
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have ht_gt : r < B (t • v) u := by
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
        have hge : (r + 1) / B v u ≤ t := le_max_right _ _
        have hmul : r + 1 ≤ t * B v u := (div_le_iff₀ hvu).mp hge
        linarith
      have hsub := TauCeti.sub_le_fenchelConjugate B (indicatorEReal K) (t • v) u
      rw [indicatorEReal_of_mem (hK.2 ht_pos hvK), sub_zero] at hsub
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ht_gt) hsub

/-- Transposed version: `(χ_N)* = χ_{N^∘}` for any cone `N ⊆ Y`. -/
theorem fenchelConjugate_flip_indicatorEReal_cone (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) {N : Set Y}
    (hN : IsConeSet N) (v : X) :
    TauCeti.fenchelConjugate B.flip (indicatorEReal N) v = indicatorEReal (polarConeFlip B N) v :=
  fenchelConjugate_indicatorEReal_cone B.flip hN v

/-- Unilateral contact information content (`main.tex`, unnumbered display at line 409):
`I(z, ż, η) = χ_M(q) + χ_{N(q|M)}(η_p) + χ_{0}(η_q) + (χ_{N(q|M)})*(q̇) - ⟪ż, η⟫`, taking value
`⊤` when `q ∉ M`. -/
def unilateralContactInfoContent (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (M : Set X) (N : X → Set Y)
    (z dz η : X × Y) : EReal := by
  classical
  exact if z.1 ∈ M then
    indicatorEReal (N z.1) η.2 +
      indicatorEReal ({0} : Set X) η.1 +
      TauCeti.fenchelConjugate B.flip (indicatorEReal (N z.1)) dz.1 -
      (phasePairing B dz η : EReal)
  else ⊤

/-- Under the smoothness/regularity condition `N(q | M)^∘ = T(q | M)` (`main.tex`, line 411),
`unilateralContactInfoContent` is nonnegative and vanishes if and only if the unilateral
contact complementarity conditions hold (`main.tex`, Eq. (17)):
`q ∈ M`, `q̇ ∈ T(q | M)`, `η_p ∈ N(q | M)`, `η_q = 0`, and `⟨q̇, η_p⟩ = 0`. -/
theorem unilateralContactInfoContent_nonneg_and_eq_zero_iff (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (M : Set X) (N : X → Set Y) (T : X → Set X)
    (hcone : ∀ q ∈ M, IsConeSet (N q))
    (hreg : ∀ q ∈ M, polarConeFlip B (N q) = T q)
    (z dz η : X × Y) :
    0 ≤ unilateralContactInfoContent B M N z dz η ∧
      (unilateralContactInfoContent B M N z dz η = 0 ↔
        z.1 ∈ M ∧ dz.1 ∈ T z.1 ∧ η.2 ∈ N z.1 ∧ η.1 = 0 ∧ B dz.1 η.2 = 0) := by
  classical
  unfold unilateralContactInfoContent
  split_ifs with hq
  · have hconj : TauCeti.fenchelConjugate B.flip (indicatorEReal (N z.1)) dz.1 =
        indicatorEReal (T z.1) dz.1 := by
      rw [fenchelConjugate_flip_indicatorEReal_cone B (hcone z.1 hq), hreg z.1 hq]
    rw [hconj]
    by_cases hηp : η.2 ∈ N z.1
    · by_cases hηq : η.1 = 0
      · by_cases hdq : dz.1 ∈ T z.1
        · rw [indicatorEReal_of_mem hηp,
            indicatorEReal_of_mem (mem_singleton_iff.mpr hηq), indicatorEReal_of_mem hdq,
            phasePairing_apply, hηq]
          simp only [map_zero, LinearMap.zero_apply, add_zero, zero_sub]
          have hnonpos : B dz.1 η.2 ≤ 0 := by
            rw [← hreg z.1 hq] at hdq
            exact hdq η.2 hηp
          refine ⟨EReal.coe_nonneg.mpr (neg_nonneg.mpr hnonpos), ?_⟩
          rw [← EReal.coe_neg, EReal.coe_eq_zero, neg_eq_zero]
          simp [hq, hdq, hηp]
        · rw [indicatorEReal_of_mem hηp,
            indicatorEReal_of_mem (mem_singleton_iff.mpr hηq), indicatorEReal_of_notMem hdq]
          simp [hdq]
      · rw [indicatorEReal_of_mem hηp,
          indicatorEReal_of_notMem hηq, zero_add,
          EReal.top_add_of_ne_bot (indicatorEReal_ne_bot _ _), EReal.top_sub_coe]
        exact ⟨le_top, by simp [hηq]⟩
    · rw [indicatorEReal_of_notMem hηp,
        EReal.top_add_of_ne_bot (indicatorEReal_ne_bot _ _),
        EReal.top_add_of_ne_bot (indicatorEReal_ne_bot _ _), EReal.top_sub_coe]
      exact ⟨le_top, by simp [hηp]⟩
  · exact ⟨le_top, by simp [hq]⟩

/-- In any real normed space `E`, the Fréchet normal cone `N(q | M)` is always contained in the
polar of the positive Bouligand tangent cone `T(q | M)` (`main.tex`, line 413). -/
theorem frechetNormalCone_subset_polarCone_posTangentConeAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Set E) (q : E) :
    frechetNormalCone M q ⊆ polarCone (evalPairing E) (posTangentConeAt M q) := by
  intro ξ hξ v hv
  exact apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt hξ hv

/-- When `M` is convex in a real normed space `E` and `q ∈ M`, the polar of the normal cone
equals the tangent cone: `N(q | M)^∘ = T(q | M)` (`main.tex`, line 411). -/
theorem polarConeFlip_frechetNormalCone_eq_posTangentConeAt_of_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Set E}
    (hconv : Convex ℝ M) {q : E} (hq : q ∈ M) :
    polarConeFlip (evalPairing E) (frechetNormalCone M q) = posTangentConeAt M q := by
  apply le_antisymm
  · intro v hv
    rw [posTangentConeAt_eq_closure_cone_of_convex hconv hq]
    set K : Set E := {w | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ M, w = t • (y - q)}
    have hK_conv : Convex ℝ K := by
      rintro _ ⟨t₁, ht₁, y₁, hy₁, rfl⟩ _ ⟨t₂, ht₂, y₂, hy₂, rfl⟩ a b ha hb hab
      by_cases hs : a * t₁ + b * t₂ = 0
      · have h1 : a * t₁ = 0 := by nlinarith
        have h2 : b * t₂ = 0 := by nlinarith
        refine ⟨0, le_rfl, q, hq, ?_⟩
        rw [smul_smul, smul_smul, h1, h2]
        simp
      · set s := a * t₁ + b * t₂
        have hs_pos : 0 < s := lt_of_le_of_ne (by positivity) (Ne.symm hs)
        have hy_mem : ((a * t₁) / s) • y₁ + ((b * t₂) / s) • y₂ ∈ M := by
          refine hconv hy₁ hy₂ (by positivity) (by positivity) ?_
          rw [← add_div]
          exact div_self hs
        refine ⟨s, hs_pos.le, ((a * t₁) / s) • y₁ + ((b * t₂) / s) • y₂, hy_mem, ?_⟩
        have ha_eq : s * ((a * t₁) / s) = a * t₁ := mul_div_cancel₀ _ hs
        have hb_eq : s * ((b * t₂) / s) = b * t₂ := mul_div_cancel₀ _ hs
        have hsum : (a * t₁) / s + (b * t₂) / s = 1 := by
          rw [← add_div]; exact div_self hs
        calc
          a • (t₁ • (y₁ - q)) + b • (t₂ • (y₂ - q))
            = (a * t₁) • (y₁ - q) + (b * t₂) • (y₂ - q) := by rw [smul_smul, smul_smul]
          _ = (s * ((a * t₁) / s)) • (y₁ - q) + (s * ((b * t₂) / s)) • (y₂ - q) := by
            rw [ha_eq, hb_eq]
          _ = s • (((a * t₁) / s) • (y₁ - q) + ((b * t₂) / s) • (y₂ - q)) := by
            rw [smul_add, smul_smul, smul_smul]
          _ = s • (((a * t₁) / s) • y₁ + ((b * t₂) / s) • y₂ -
                (((a * t₁) / s + (b * t₂) / s) • q)) := by
            congr 1
            rw [smul_sub, smul_sub, add_smul]
            abel
          _ = s • (((a * t₁) / s) • y₁ + ((b * t₂) / s) • y₂ - q) := by
            rw [hsum, one_smul]
    by_contra hvnot
    obtain ⟨ξ, u, hcone, hξv⟩ :=
      geometric_hahn_banach_closed_point hK_conv.closure isClosed_closure hvnot
    have h0mem : (0 : E) ∈ closure K :=
      subset_closure ⟨0, le_rfl, q, hq, by simp⟩
    have hu_pos : 0 < u := by
      have := hcone 0 h0mem
      simpa using this
    have hξ_norm : ξ ∈ frechetNormalCone M q := by
      rw [mem_frechetNormalCone_iff_of_convex hconv hq]
      intro x hx
      by_contra hpos
      push Not at hpos
      let t : ℝ := (u + 1) / ξ (x - q)
      have ht_pos : 0 < t := div_pos (by linarith) hpos
      have ht_mem : t • (x - q) ∈ closure K :=
        subset_closure ⟨t, ht_pos.le, x, hx, rfl⟩
      have hgt := hcone (t • (x - q)) ht_mem
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hgt
      linarith
    have hle0 : ξ v ≤ 0 := hv ξ hξ_norm
    linarith
  · intro v hv ξ hξ
    exact apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt hξ hv

/-- Unilateral contact evolution equations and complementarity conditions
(`main.tex`, Eqs. (16)–(17)): combining `q̇ = ∂_p H + η_q`, `-ṗ = ∂_q H + η_p` with
`unilateralContactInfoContent = 0` under `N(q | M)^∘ = T(q | M)` yields `q̇ = ∂_p H`,
`-ṗ = ∂_q H + η_p`, `q ∈ M`, `q̇ ∈ T(q | M)`, `η_p ∈ N(q | M)`, and `⟨q̇, η_p⟩ = 0`. -/
theorem unilateralContact_evolution_system (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (M : Set X) (N : X → Set Y) (T : X → Set X)
    (hcone : ∀ q ∈ M, IsConeSet (N q))
    (hreg : ∀ q ∈ M, polarConeFlip B (N q) = T q)
    {q dq dpH η_q : X} {p dp dqH η_p : Y}
    (heq_q : dq = dpH + η_q)
    (heq_p : -dp = dqH + η_p)
    (hzero : unilateralContactInfoContent B M N (q, p) (dq, dp) (η_q, η_p) = 0) :
    dq = dpH ∧ -dp = dqH + η_p ∧
      q ∈ M ∧ dq ∈ T q ∧ η_p ∈ N q ∧ B dq η_p = 0 := by
  obtain ⟨hqM, hdqT, hηpN, rfl, horth⟩ :=
    (unilateralContactInfoContent_nonneg_and_eq_zero_iff B M N T hcone hreg
      (q, p) (dq, dp) (η_q, η_p)).2.mp hzero
  exact ⟨by simpa using heq_q, heq_p, hqM, hdqT, hηpN, horth⟩

/-- Convex normed-space specialization of `unilateralContact_evolution_system`: when `M` is
convex in a real normed space `E`, `N(q | M)^∘ = T(q | M)` holds automatically at every `q ∈ M`
and zero unilateral contact information content yields the coupled evolution and complementarity
system (`main.tex`, Eqs. (16)–(17)). -/
theorem unilateralContact_evolution_system_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Set E} (hconv : Convex ℝ M)
    {q dq dpH η_q : E} {p dp dqH η_p : E →L[ℝ] ℝ}
    (heq_q : dq = dpH + η_q)
    (heq_p : -dp = dqH + η_p)
    (hzero : unilateralContactInfoContent (evalPairing E) M
      (frechetNormalCone M) (q, p) (dq, dp) (η_q, η_p) = 0) :
    dq = dpH ∧ -dp = dqH + η_p ∧
      q ∈ M ∧ dq ∈ posTangentConeAt M q ∧
      η_p ∈ frechetNormalCone M q ∧ η_p dq = 0 := by
  have hcone : ∀ x ∈ M, IsConeSet (frechetNormalCone M x) := by
    intro x hxM
    refine ⟨?_, fun _ ht _ hξ ↦ smul_mem_frechetNormalCone ht.le hξ⟩
    rw [frechetNormalCone_def]
    refine ⟨hxM, fun ε hε ↦ Filter.Eventually.of_forall fun y ↦ ?_⟩
    simp only [zero_apply]
    positivity
  have hreg : ∀ x ∈ M,
      polarConeFlip (evalPairing E) (frechetNormalCone M x) = posTangentConeAt M x :=
    fun _ hxM ↦ polarConeFlip_frechetNormalCone_eq_posTangentConeAt_of_convex hconv hxM
  exact unilateralContact_evolution_system (evalPairing E) M
    (frechetNormalCone M) (posTangentConeAt M)
    hcone hreg heq_q heq_p hzero

end UnilateralContact

/-! ### Intended-Domain Non-Vacuity Witness: Linearly Damped Harmonic Oscillator -/

section OscillatorWitness

/-- Quadratic Rayleigh dissipation potential `φ(v) = (γ / 2) v^2` (`γ > 0`) on `ℝ`. -/
def quadraticRayleigh (γ : ℝ) (v : ℝ) : EReal :=
  (((γ / 2) * v ^ 2 : ℝ) : EReal)

/-- For `γ > 0`, `quadraticRayleigh γ` belongs to `Γ₀(ℝ)`. -/
theorem isGammaZero_quadraticRayleigh {γ : ℝ} (hγ : 0 < γ) :
    IsGammaZero (quadraticRayleigh γ) where
  ne_bot _ := EReal.coe_ne_bot _
  nonempty_dom := ⟨0, by simp [quadraticRayleigh]⟩
  convex_epigraph := by
    have hconv : ConvexOn ℝ univ (fun v : ℝ ↦ (γ / 2) * v ^ 2) :=
      (Even.convexOn_pow (by decide : Even 2)).smul (by positivity)
    rw [convexOn_iff_convex_epigraph] at hconv
    simpa only [quadraticRayleigh, EReal.coe_le_coe_iff, mem_univ, true_and] using hconv
  lowerSemicontinuous :=
    (continuous_coe_real_ereal.comp (continuous_const.mul (continuous_pow 2))).lowerSemicontinuous

/-- The subdifferential of `φ(v) = (γ / 2) v^2` at `v` is `{γ * v}`. -/
theorem subdifferential_quadraticRayleigh {γ : ℝ} (hγ : 0 < γ) (v : ℝ) :
    TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (quadraticRayleigh γ) v = {γ * v} := by
  ext η
  unfold quadraticRayleigh
  simp only [TauCeti.mem_subdifferential_coe_iff, LinearMap.mul_apply', mem_singleton_iff]
  constructor
  · intro h
    have h1 := h (v + (η - γ * v) / γ)
    have hsq : 0 ≤ ((η - γ * v) ^ 2) / (2 * γ) := by positivity
    have hid : (γ / 2) * (v + (η - γ * v) / γ) ^ 2 -
        ((γ / 2) * v ^ 2 + (v + (η - γ * v) / γ - v) * η) =
        -(((η - γ * v) ^ 2) / (2 * γ)) := by
      field_simp [hγ.ne']
      ring
    have hdiff : ((η - γ * v) ^ 2) / (2 * γ) ≤ 0 := by linarith
    have hsq0 : (η - γ * v) ^ 2 = 0 := by
      have hmul : (η - γ * v) ^ 2 ≤ 0 := by
        have := mul_nonpos_of_nonpos_of_nonneg hdiff (by positivity : 0 ≤ 2 * γ)
        field_simp [hγ.ne'] at this
        linarith
      exact le_antisymm hmul (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · rintro rfl w
    have hsq : 0 ≤ (γ / 2) * (w - v) ^ 2 := by positivity
    nlinarith

/-- Intended-domain witness: for the harmonic oscillator `H(q, p, t) = (p^2 + q^2) / 2` with
quadratic Rayleigh dissipation `φ(v) = (γ / 2) v^2` (`γ > 0`), maximizing the separable
Rayleigh likelihood yields the damped oscillator equations `q̇ = p` and `ṗ = -q - γ p`. -/
theorem dampedOscillator_witness {γ : ℝ} (hγ : 0 < γ) {q p : ℝ → ℝ} {dq dp t : ℝ}
    (hq : HasDerivAt q dq t) (hp : HasDerivAt p dp t)
    (hmax : MaximizesLikelihood
      (separableLikelihood (LinearMap.mul ℝ ℝ) (rayleighPotential (quadraticRayleigh γ)))
      (q t, p t) (dq, dp) (dq - p t, -dp - q t)) :
    IsDissipativeEvolution (LinearMap.mul ℝ ℝ) (fun z _ ↦ (z.2 ^ 2 + z.1 ^ 2) / 2)
      (separableLikelihood (LinearMap.mul ℝ ℝ) (rayleighPotential (quadraticRayleigh γ)))
      q p dq dp t (dq - p t, -dp - q t) ∧
      dq = p t ∧ dp = -q t - γ * p t := by
  have hsep : SeparatesPointsLeft (LinearMap.mul ℝ ℝ) := fun x hx ↦ ⟨1, by simp [hx]⟩
  have hbot : ∀ w : ℝ × ℝ, rayleighPotential (quadraticRayleigh γ) w ≠ ⊥ := fun _ ↦
    EReal.coe_ne_bot _
  have hdom : (effectiveDomain (rayleighPotential (quadraticRayleigh γ))).Nonempty :=
    ⟨((0 : ℝ), (0 : ℝ)), by simp [quadraticRayleigh]⟩
  have hsub_ne : (TauCeti.subdifferential (phasePairing (LinearMap.mul ℝ ℝ))
      (rayleighPotential (quadraticRayleigh γ)) (dq, dp)).Nonempty := by
    refine ⟨(0, γ * dq), ?_⟩
    rw [mem_subdifferential_rayleighPotential_iff hsep, subdifferential_quadraticRayleigh hγ]
    exact ⟨rfl, rfl⟩
  have hmem := (maximizesLikelihood_separable_iff (LinearMap.mul ℝ ℝ) hbot hdom hsub_ne).mp hmax
  rw [mem_subdifferential_rayleighPotential_iff hsep, subdifferential_quadraticRayleigh hγ,
    mem_singleton_iff] at hmem
  obtain ⟨hdq, hdp⟩ := hmem
  have hdq' : dq = p t := by linarith
  have hdp' : dp = -q t - γ * p t := by
    rw [hdq'] at hdp
    linarith
  have hH1 :=
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := (q t, p t))).mul
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (q t, p t)))).add
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := (q t, p t))).mul
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (q t, p t))))).mul_const (1 / 2 : ℝ)
  have hH : HasFDerivAt (fun z : ℝ × ℝ ↦ (z.2 ^ 2 + z.1 ^ 2) / 2)
      ((1 / 2 : ℝ) • ((p t) • ContinuousLinearMap.snd ℝ ℝ ℝ +
        (p t) • ContinuousLinearMap.snd ℝ ℝ ℝ +
        ((q t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (q t) • ContinuousLinearMap.fst ℝ ℝ ℝ)))
      (q t, p t) := by
    convert hH1 using 2 with z
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  refine ⟨isDissipativeEvolution_of_partial_hasFDerivAt (LinearMap.mul ℝ ℝ) hq hp hH
    (fun p' ↦ by simp; ring) (fun q' ↦ by simp; ring)
    (by linarith) (by linarith) hmax, hdq', hdp'⟩

end OscillatorWitness

end Papers.arxiv_1902_04598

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

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.Separation.InvFunOn

/-!
# Dilational Momentum and Dilation Factor Sign Trichotomy

Formalization of the discrete reflection and time-reversal symmetries of the Kepler-Heisenberg
phase space and the exact sign trichotomy relating the conserved dilational momentum $J$ at zero
energy to the logarithmic Korányi radial increment $s(t_2) - s(t_0)$ and Carnot dilation factor
$\lambda = \exp(s(t_2) - s(t_0))$ for Victor Dods and Corey Shanbrom, *Self-similarity in the
Kepler-Heisenberg problem* (`arXiv:1912.12375v2`), proved under standard Lean axioms.

## Main declarations

- **Discrete phase-space symmetries**: `yzReflection`, `timeReversalReflection`, coordinate and
  momentum transformation laws, `hamiltonianField_yzReflection`, `IsKhOrbitOn.yzReflection`,
  `hamiltonianField_timeReversalReflection`, and `IsKhOrbitOn.timeReversal`.
- **Logarithmic radial increment sign trichotomy**: `coordS_sub_pos_of_dilMom_pos`,
  `coordS_sub_eq_zero_of_dilMom_eq_zero`, `coordS_sub_neg_of_dilMom_neg`,
  `dilMom_neg_iff_coordS_gt`, `dilMom_pos_iff_coordS_lt`, and `dilMom_eq_zero_iff_coordS_eq`.
- **Dilation factor trichotomy**: `dilMom_neg_iff_exp_coordS_lt_one`,
  `dilMom_pos_iff_one_lt_exp_coordS`, and `dilMom_eq_zero_iff_exp_coordS_eq_one`.

## Source correspondence

Read against `self_sim_jnls_revision.tex`:
- Section 4, Corollaries 4.2, 4.3, and 4.4 / Table 1 (lines 313–355): sign correspondence between
  $J = p_s$ and $\lambda = \exp(s(t_2) - s(t_0))$ across fundamental domains bounded by $z = 0$
  crossings with matching $p_u$.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology

namespace Papers.arxiv_1912_12375

/-! ### Discrete $(y, z)$-reflection and anti-symplectic time-reversal symmetries -/

/-- Symplectic $(y, z)$-reflection
$(x, y, z, p_x, p_y, p_z) \mapsto (x, -y, -z, p_x, -p_y, -p_z)$ on `PhaseSpace`. -/
def yzReflection : PhaseSpace →ₗ[ℝ] PhaseSpace where
  toFun z :=
    (configEquivProd.symm (z.1 0, -z.1 1, -z.1 2),
     configEquivProd.symm (z.2 0, -z.2 1, -z.2 2))
  map_add' _ _ :=
    Prod.ext (by ext i; fin_cases i <;> simp [add_comm])
      (by ext i; fin_cases i <;> simp [add_comm])
  map_smul' _ _ := Prod.ext (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)

/-- Unfolding `yzReflection`. -/
theorem yzReflection_def (z : PhaseSpace) :
    yzReflection z =
      (configEquivProd.symm (z.1 0, -z.1 1, -z.1 2),
       configEquivProd.symm (z.2 0, -z.2 1, -z.2 2)) := by rfl

@[simp] private lemma yzReflection_fst_zero (z : PhaseSpace) : (yzReflection z).1 0 = z.1 0 := rfl
@[simp] private lemma yzReflection_fst_one (z : PhaseSpace) : (yzReflection z).1 1 = -z.1 1 := rfl
@[simp] private lemma yzReflection_fst_two (z : PhaseSpace) : (yzReflection z).1 2 = -z.1 2 := rfl
@[simp] private lemma yzReflection_snd_zero (z : PhaseSpace) : (yzReflection z).2 0 = z.2 0 := rfl
@[simp] private lemma yzReflection_snd_one (z : PhaseSpace) : (yzReflection z).2 1 = -z.2 1 := rfl
@[simp] private lemma yzReflection_snd_two (z : PhaseSpace) : (yzReflection z).2 2 = -z.2 2 := rfl

@[simp] private lemma planarRadiusSq_yzReflection (z : PhaseSpace) :
    planarRadiusSq (yzReflection z).1 = planarRadiusSq z.1 := by simp [planarRadiusSq_def]

@[simp] private lemma koranyiNormFourth_yzReflection (z : PhaseSpace) :
    koranyiNormFourth (yzReflection z).1 = koranyiNormFourth z.1 := by
  simp [koranyiNormFourth_def]

@[simp] private lemma yzReflection_mem_puncturedDomain_iff (z : PhaseSpace) :
    yzReflection z ∈ puncturedDomain ↔ z ∈ puncturedDomain := by
  simp only [mem_puncturedDomain_iff, ne_eq, ← koranyiNormFourth_eq_zero_iff,
    koranyiNormFourth_yzReflection]

@[simp] private lemma yzReflection_mem_offZAxisDomain_iff (z : PhaseSpace) :
    yzReflection z ∈ offZAxisDomain ↔ z ∈ offZAxisDomain := by simp [mem_offZAxisDomain_iff]

@[simp] private lemma coordS_yzReflection (z : PhaseSpace) :
    coordS (yzReflection z) = coordS z := by simp [coordS_def]

@[simp] private lemma dilMom_yzReflection (z : PhaseSpace) :
    dilMom (yzReflection z) = dilMom z := by simp [dilMom_def]

@[simp] private lemma angMom_yzReflection (z : PhaseSpace) :
    angMom (yzReflection z) = -angMom z := by simp [angMom_def]; ring

@[simp] private lemma coordPu_yzReflection (z : PhaseSpace) :
    coordPu (yzReflection z) = -coordPu z := by simp [coordPu_def]; ring

@[simp] private lemma keplerHeisenbergH_yzReflection (z : PhaseSpace) :
    keplerHeisenbergH (yzReflection z) = keplerHeisenbergH z := by
  simp only [keplerHeisenbergH_def, kineticEnergy_def, keplerPotential_def, momX_apply,
    momY_apply, yzReflection_fst_zero, yzReflection_fst_one, yzReflection_snd_zero,
    yzReflection_snd_one, yzReflection_snd_two, koranyiNormFourth_yzReflection]
  ring

/-- `hamiltonianField` commutes with `yzReflection` on `puncturedDomain`. -/
theorem hamiltonianField_yzReflection {z : PhaseSpace} (hz : z ∈ puncturedDomain) :
    hamiltonianField (yzReflection z) = yzReflection (hamiltonianField z) := by
  rw [hamiltonianField_apply ((yzReflection_mem_puncturedDomain_iff z).2 hz),
    hamiltonianField_apply hz]
  refine Prod.ext (by ext i; fin_cases i <;> simp [momX_apply, momY_apply] <;> ring)
    (by ext i; fin_cases i <;> simp [momX_apply, momY_apply] <;> ring)

/-- Applying `yzReflection` to a Kepler-Heisenberg orbit yields a Kepler-Heisenberg orbit. -/
theorem IsKhOrbitOn.yzReflection {c : ℝ → PhaseSpace} {I : Set ℝ} (hc : IsKhOrbitOn c I) :
    IsKhOrbitOn (fun t ↦ Papers.arxiv_1912_12375.yzReflection (c t)) I := by
  intro t ht
  obtain ⟨hmem, hderiv⟩ := hc t ht
  refine ⟨(yzReflection_mem_puncturedDomain_iff (c t)).2 hmem, ?_⟩
  rw [hamiltonianField_yzReflection hmem]
  exact (Papers.arxiv_1912_12375.yzReflection).toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt t hderiv

/-- Anti-symplectic time-reversal reflection
$(x, y, z, p_x, p_y, p_z) \mapsto (x, -y, -z, -p_x, p_y, p_z)$ on `PhaseSpace`. -/
def timeReversalReflection : PhaseSpace →ₗ[ℝ] PhaseSpace where
  toFun z :=
    (configEquivProd.symm (z.1 0, -z.1 1, -z.1 2),
     configEquivProd.symm (-z.2 0, z.2 1, z.2 2))
  map_add' _ _ :=
    Prod.ext (by ext i; fin_cases i <;> simp [add_comm])
      (by ext i; fin_cases i <;> simp [add_comm])
  map_smul' _ _ := Prod.ext (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)

/-- Unfolding `timeReversalReflection`. -/
theorem timeReversalReflection_def (z : PhaseSpace) :
    timeReversalReflection z =
      (configEquivProd.symm (z.1 0, -z.1 1, -z.1 2),
       configEquivProd.symm (-z.2 0, z.2 1, z.2 2)) := by rfl

@[simp] private lemma timeReversalReflection_fst_zero (z : PhaseSpace) :
    (timeReversalReflection z).1 0 = z.1 0 := rfl
@[simp] private lemma timeReversalReflection_fst_one (z : PhaseSpace) :
    (timeReversalReflection z).1 1 = -z.1 1 := rfl
@[simp] private lemma timeReversalReflection_fst_two (z : PhaseSpace) :
    (timeReversalReflection z).1 2 = -z.1 2 := rfl
@[simp] private lemma timeReversalReflection_snd_zero (z : PhaseSpace) :
    (timeReversalReflection z).2 0 = -z.2 0 := rfl
@[simp] private lemma timeReversalReflection_snd_one (z : PhaseSpace) :
    (timeReversalReflection z).2 1 = z.2 1 := rfl
@[simp] private lemma timeReversalReflection_snd_two (z : PhaseSpace) :
    (timeReversalReflection z).2 2 = z.2 2 := rfl

@[simp] private lemma planarRadiusSq_timeReversalReflection (z : PhaseSpace) :
    planarRadiusSq (timeReversalReflection z).1 = planarRadiusSq z.1 := by
  simp [planarRadiusSq_def]

@[simp] private lemma koranyiNormFourth_timeReversalReflection (z : PhaseSpace) :
    koranyiNormFourth (timeReversalReflection z).1 = koranyiNormFourth z.1 := by
  simp [koranyiNormFourth_def]

@[simp] private lemma timeReversalReflection_mem_puncturedDomain_iff (z : PhaseSpace) :
    timeReversalReflection z ∈ puncturedDomain ↔ z ∈ puncturedDomain := by
  simp only [mem_puncturedDomain_iff, ne_eq, ← koranyiNormFourth_eq_zero_iff,
    koranyiNormFourth_timeReversalReflection]

@[simp] private lemma timeReversalReflection_mem_offZAxisDomain_iff (z : PhaseSpace) :
    timeReversalReflection z ∈ offZAxisDomain ↔ z ∈ offZAxisDomain := by
  simp [mem_offZAxisDomain_iff]

@[simp] private lemma coordS_timeReversalReflection (z : PhaseSpace) :
    coordS (timeReversalReflection z) = coordS z := by simp [coordS_def]

@[simp] private lemma dilMom_timeReversalReflection (z : PhaseSpace) :
    dilMom (timeReversalReflection z) = -dilMom z := by simp [dilMom_def]; ring

@[simp] private lemma angMom_timeReversalReflection (z : PhaseSpace) :
    angMom (timeReversalReflection z) = angMom z := by simp [angMom_def]

@[simp] private lemma coordPu_timeReversalReflection (z : PhaseSpace) :
    coordPu (timeReversalReflection z) = coordPu z := by simp [coordPu_def]; ring

@[simp] private lemma keplerHeisenbergH_timeReversalReflection (z : PhaseSpace) :
    keplerHeisenbergH (timeReversalReflection z) = keplerHeisenbergH z := by
  simp only [keplerHeisenbergH_def, kineticEnergy_def, keplerPotential_def, momX_apply,
    momY_apply, timeReversalReflection_fst_zero, timeReversalReflection_fst_one,
    timeReversalReflection_snd_zero, timeReversalReflection_snd_one,
    timeReversalReflection_snd_two, koranyiNormFourth_timeReversalReflection]
  ring

/-- `hamiltonianField` anti-commutes with `timeReversalReflection` on `puncturedDomain`. -/
theorem hamiltonianField_timeReversalReflection {z : PhaseSpace} (hz : z ∈ puncturedDomain) :
    hamiltonianField (timeReversalReflection z) =
      -timeReversalReflection (hamiltonianField z) := by
  rw [hamiltonianField_apply ((timeReversalReflection_mem_puncturedDomain_iff z).2 hz),
    hamiltonianField_apply hz]
  refine Prod.ext
    (by ext i; fin_cases i <;> simp [momX_apply, momY_apply, PiLp.neg_apply] <;> ring)
    (by ext i; fin_cases i <;> simp [momX_apply, momY_apply, PiLp.neg_apply] <;> ring)

/-- Time-reversing a Kepler-Heisenberg orbit via `timeReversalReflection` and `t ↦ T - t` yields
a Kepler-Heisenberg orbit. -/
theorem IsKhOrbitOn.timeReversal (T : ℝ) {c : ℝ → PhaseSpace} {I J : Set ℝ}
    (hc : IsKhOrbitOn c I) (hmap : Set.MapsTo (fun t ↦ T - t) J I) :
    IsKhOrbitOn (fun t ↦ timeReversalReflection (c (T - t))) J := by
  intro t ht
  obtain ⟨hmem, hderiv⟩ := hc (T - t) (hmap ht)
  refine ⟨(timeReversalReflection_mem_puncturedDomain_iff _).2 hmem, ?_⟩
  have hsub : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t :=
    ((hasDerivAt_const t T).sub (hasDerivAt_id t)).congr_deriv (by ring)
  have hc' : HasDerivAt (fun s ↦ c (T - s)) (-hamiltonianField (c (T - t))) t :=
    (hderiv.scomp t hsub).congr_deriv (neg_one_smul ℝ _)
  rw [hamiltonianField_timeReversalReflection hmem, ← map_neg]
  exact timeReversalReflection.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hc'

/-! ### Mean-value monotonicity helpers and the `angMom = 0` case -/

private lemma strictMonoOn_of_hasDerivAt_pos {f f' : ℝ → ℝ} {s : Set ℝ}
    (hs : s.OrdConnected) (hf : ∀ x ∈ s, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ s, 0 < f' x) :
    StrictMonoOn f s := by
  intro a ha b hb hab
  have hsub : Set.Icc a b ⊆ s := hs.out ha hb
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun x hx ↦ (hf x (hsub hx)).continuousAt.continuousWithinAt)
    fun x hx ↦ hf x (hsub (Set.Ioo_subset_Icc_self hx))
  have hξ_pos : 0 < f' ξ := hpos ξ (hsub (Set.Ioo_subset_Icc_self hξ))
  rw [hslope, div_pos_iff_of_pos_right (sub_pos.2 hab)] at hξ_pos
  exact sub_pos.1 hξ_pos

private lemma monotoneOn_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {s : Set ℝ}
    (hs : s.OrdConnected) (hf : ∀ x ∈ s, HasDerivAt f (f' x) x) (hnn : ∀ x ∈ s, 0 ≤ f' x) :
    MonotoneOn f s := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hsub : Set.Icc a b ⊆ s := hs.out ha hb
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun x hx ↦ (hf x (hsub hx)).continuousAt.continuousWithinAt)
      fun x hx ↦ hf x (hsub (Set.Ioo_subset_Icc_self hx))
    have hξ_nn : 0 ≤ f' ξ := hnn ξ (hsub (Set.Ioo_subset_Icc_self hξ))
    rw [hslope, div_nonneg_iff] at hξ_nn
    rcases hξ_nn with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact sub_nonneg.1 h1
    · linarith

private lemma coordQuadraticForm_eq_of_zero_energy {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsKhOrbitOn c I) (hI : I.OrdConnected) (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0)
    (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    coordQuadraticForm (coordU (c t)) (dilMom (c t₀)) (angMom (c t₀)) (coordPu (c t)) =
      1 / (4 * Real.pi) := by
  have hHt := keplerHeisenbergH_eq_coordForm (hoff t ht)
  rw [hH t ht, coordPs_def, coordPtheta_def, dilMom_eq_of_zero_energy hc hI hH ht ht₀,
    angMom_eq_of_isKhOrbitOn hc hI ht ht₀] at hHt
  have hexp : (1 / 2 : ℝ) * Real.exp (-2 * coordS (c t)) ≠ 0 := by positivity
  exact sub_eq_zero.1 ((mul_eq_zero.1 hHt.symm).resolve_left hexp)

private lemma angMom_eq_zero_case {c : ℝ → PhaseSpace} {I : Set ℝ} {t₀ t₂ : ℝ}
    (hc : IsKhOrbitOn c I) (hI : I.OrdConnected) (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0)
    (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) (ht₀ : t₀ ∈ I) (ht₂ : t₂ ∈ I) (ht : t₀ < t₂)
    (hz₀ : (c t₀).1 2 = 0) (hz₂ : (c t₂).1 2 = 0) (hang : angMom (c t₀) = 0) :
    dilMom (c t₀) ^ 2 = 1 / (4 * Real.pi) ∧
      (0 < dilMom (c t₀) → coordS (c t₀) < coordS (c t₂)) := by
  set J := dilMom (c t₀)
  have hsub : Set.Icc t₀ t₂ ⊆ I := hI.out ht₀ ht₂
  have hquad : ∀ t ∈ I,
      Real.cos (coordU (c t)) * J ^ 2 + 4 * Real.cos (coordU (c t)) * coordPu (c t) ^ 2 =
        1 / (4 * Real.pi) := fun t htI ↦ by
    have hq := coordQuadraticForm_eq_of_zero_energy hc hI hH hoff ht₀ htI
    rw [hang, coordQuadraticForm_def] at hq; linarith
  have hu₀ : coordU (c t₀) = 0 := (coordU_eq_zero_iff (hoff t₀ ht₀)).2 hz₀
  have hu₂ : coordU (c t₂) = 0 := (coordU_eq_zero_iff (hoff t₂ ht₂)).2 hz₂
  have hJ_le : J ^ 2 + 4 * coordPu (c t₀) ^ 2 = 1 / (4 * Real.pi) := by
    have h0 := hquad t₀ ht₀; rw [hu₀, Real.cos_zero] at h0; linarith
  have hJ_sq : J ^ 2 = 1 / (4 * Real.pi) := by
    by_contra hne
    have hlt : J ^ 2 < 1 / (4 * Real.pi) := lt_of_le_of_ne (by nlinarith) hne
    have hpu_ne : ∀ t ∈ I, coordPu (c t) ≠ 0 := fun t htI hpu0 ↦ by
      have hqt := hquad t htI; rw [hpu0] at hqt
      have hle := mul_le_of_le_one_left (sq_nonneg J) (Real.cos_le_one (coordU (c t)))
      linarith
    have hderiv_U : ∀ t ∈ I, HasDerivAt (fun s ↦ coordU (c s))
        (4 * Real.exp (-2 * coordS (c t)) * Real.cos (coordU (c t)) * coordPu (c t)) t := by
      intro t htI
      have hd := hasDerivAt_coordU hc htI (hoff t htI)
      rw [coordPtheta_def, angMom_eq_of_isKhOrbitOn hc hI htI ht₀, hang] at hd
      exact hd.congr_deriv (by ring)
    obtain ⟨ξ, hξ, hξ0⟩ := exists_hasDerivAt_eq_zero ht
      (fun x hx ↦ (hderiv_U x (hsub hx)).continuousAt.continuousWithinAt) (hu₀.trans hu₂.symm)
      fun x hx ↦ hderiv_U x (hsub (Set.Ioo_subset_Icc_self hx))
    have hpos : 4 * Real.exp (-2 * coordS (c ξ)) * Real.cos (coordU (c ξ)) ≠ 0 :=
      (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (cos_coordU_pos _)).ne'
    exact hpu_ne ξ (hsub (Set.Ioo_subset_Icc_self hξ)) ((mul_eq_zero.1 hξ0).resolve_left hpos)
  refine ⟨hJ_sq, fun hJ_pos ↦ ?_⟩
  have hpu₀ : coordPu (c t₀) = 0 := by nlinarith
  have hpz₀ : (c t₀).2 2 = 0 := by
    have hp := coordPu_def (c t₀)
    rw [hpu₀, hz₀] at hp
    simp only [mul_zero, zero_mul, zero_div, sub_zero] at hp
    have hR : planarRadiusSq (c t₀).1 ≠ 0 := (mem_offZAxisDomain_iff (c t₀)).1 (hoff t₀ ht₀)
    have hmul : (c t₀).2 2 * planarRadiusSq (c t₀).1 = 0 := by linarith
    exact (mul_eq_zero.1 hmul).resolve_right hR
  let a : ℝ → ℝ := fun t ↦ planarRadiusSq (c t).1 / 4
  let b : ℝ → ℝ := fun t ↦
    -2 / (Real.pi * koranyiNormFourth (c t).1 * Real.sqrt (koranyiNormFourth (c t).1))
  have hcont_ab : ContinuousOn (fun t ↦ a t + b t) (Set.Icc t₀ t₂) := by
    let qC (i : Fin 3) : ContinuousOn (fun t ↦ (c t).1 i) (Set.Icc t₀ t₂) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.comp_continuousOn
        (continuous_fst.comp_continuousOn (hc.continuousOn.mono hsub))
    have hR_c : ContinuousOn (fun t ↦ planarRadiusSq (c t).1) (Set.Icc t₀ t₂) := by
      rw [show (fun t ↦ planarRadiusSq (c t).1) = fun t ↦ (c t).1 0 ^ 2 + (c t).1 1 ^ 2
        from funext fun t ↦ planarRadiusSq_def (c t).1]
      exact ((qC 0).pow 2).add ((qC 1).pow 2)
    have hμ_c : ContinuousOn (fun t ↦ koranyiNormFourth (c t).1) (Set.Icc t₀ t₂) := by
      rw [show (fun t ↦ koranyiNormFourth (c t).1) =
          fun t ↦ planarRadiusSq (c t).1 ^ 2 + 16 * (c t).1 2 ^ 2
        from funext fun t ↦ koranyiNormFourth_def (c t).1]
      exact (hR_c.pow 2).add (continuousOn_const.mul ((qC 2).pow 2))
    refine (hR_c.div_const 4).add (continuousOn_const.div
      ((continuousOn_const.mul hμ_c).mul hμ_c.sqrt) fun t ht_mem ↦ ?_)
    have hμ_pos : 0 < koranyiNormFourth (c t).1 :=
      (koranyiNormFourth_pos_iff (c t).1).2 ((hc t (hsub ht_mem)).1)
    have hsq_pos : 0 < Real.sqrt (koranyiNormFourth (c t).1) := Real.sqrt_pos.2 hμ_pos
    positivity
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_ab
  let K : ℝ := max M 0
  let E : ℝ → ℝ := fun t ↦ (c t).1 2 * (c t).1 2 + (c t).2 2 * (c t).2 2
  let neg_g : ℝ → ℝ := fun t ↦ -(Real.exp (-K * t) * E t)
  have hng_mono : MonotoneOn neg_g (Set.Icc t₀ t₂) := by
    refine monotoneOn_of_hasDerivAt_nonneg Set.ordConnected_Icc
      (f' := fun t ↦ -(Real.exp (-K * t) *
        (2 * (a t + b t) * (c t).1 2 * (c t).2 2 - K * E t)))
      (fun t ht_mem ↦ ?_) (fun t ht_mem ↦ ?_)
    · have htI : t ∈ I := hsub ht_mem
      have hpunc : c t ∈ puncturedDomain := (hc t htI).1
      have hz_d : HasDerivAt (fun s ↦ (c s).1 2) (a t * (c t).2 2) t := by
        have hd := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).comp
          (ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace)).hasFDerivAt.comp_hasDerivAt t
          (hc t htI).2
        refine hd.congr_deriv ?_
        change (hamiltonianField (c t)).1 2 = planarRadiusSq (c t).1 / 4 * (c t).2 2
        have hang_t : angMom (c t) = 0 := (angMom_eq_of_isKhOrbitOn hc hI htI ht₀).trans hang
        rw [hamiltonianField_fst_two hpunc, momX_apply, momY_apply, planarRadiusSq_def]
        rw [angMom_def] at hang_t; linarith
      have hpz_d : HasDerivAt (fun s ↦ (c s).2 2) (b t * (c t).1 2) t := by
        have hd := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).comp
          (ContinuousLinearMap.snd ℝ ConfigSpace ConfigSpace)).hasFDerivAt.comp_hasDerivAt t
          (hc t htI).2
        refine hd.congr_deriv ?_
        change (hamiltonianField (c t)).2 2 = b t * (c t).1 2
        rw [hamiltonianField_snd_two hpunc]; dsimp only [b]; ring
      have hE_d : HasDerivAt E (2 * (a t + b t) * (c t).1 2 * (c t).2 2) t :=
        ((hz_d.mul hz_d).add (hpz_d.mul hpz_d)).congr_deriv (by ring)
      have hexp_d : HasDerivAt (fun s ↦ Real.exp (-K * s)) (-K * Real.exp (-K * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-K)).exp
      exact ((hexp_d.mul hE_d).congr_deriv (by ring)).neg
    · obtain ⟨hK1, hK2⟩ := abs_le.1 ((hM t ht_mem).trans (le_max_left M 0))
      have hdiff : 2 * (a t + b t) * (c t).1 2 * (c t).2 2 - K * E t ≤ 0 := by
        dsimp only [E]
        nlinarith [sq_nonneg ((c t).1 2 + (c t).2 2), sq_nonneg ((c t).1 2 - (c t).2 2)]
      exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hdiff)
  have hu_zero : ∀ t ∈ Set.Icc t₀ t₂, coordU (c t) = 0 := by
    intro t ht_mem
    have h0 : 0 ≤ neg_g t := by
      have h := hng_mono ⟨le_rfl, ht.le⟩ ht_mem ht_mem.1
      simpa [neg_g, E, hz₀, hpz₀] using h
    have hEt_le : E t ≤ 0 := nonpos_of_mul_nonpos_right (neg_nonneg.1 h0) (Real.exp_pos _)
    have hzt0 : (c t).1 2 = 0 := by
      dsimp only [E] at hEt_le
      nlinarith [sq_nonneg ((c t).1 2), sq_nonneg ((c t).2 2)]
    exact (coordU_eq_zero_iff (hoff t (hsub ht_mem))).2 hzt0
  refine strictMonoOn_of_hasDerivAt_pos (f := fun s ↦ coordS (c s)) Set.ordConnected_Icc
    (f' := fun t ↦ Real.exp (-2 * coordS (c t)) * J) (fun t ht_mem ↦ ?_)
    (fun _ _ ↦ mul_pos (Real.exp_pos _) hJ_pos) ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht
  have htI : t ∈ I := hsub ht_mem
  have hd := hasDerivAt_coordS hc htI (hoff t htI)
  rw [hu_zero t ht_mem, Real.cos_zero, Real.sin_zero, coordPs_def,
    dilMom_eq_of_zero_energy hc hI hH htI ht₀] at hd
  exact hd.congr_deriv (by ring)

/-! ### Phase-portrait functions `zetaFun`, `zetaDeriv`, and the continuous left inverse branch -/

private def zetaFun (J p_theta u : ℝ) : ℝ :=
  2 * Real.sqrt Real.pi * (J * Real.cos u + p_theta * Real.sin u) / Real.sqrt (Real.cos u)

private def zetaDeriv (J p_theta u : ℝ) : ℝ :=
  Real.sqrt Real.pi *
    (p_theta * ((Real.cos u * Real.sqrt (Real.cos u))⁻¹ + Real.sqrt (Real.cos u)) -
      J * Real.sin u / Real.sqrt (Real.cos u))

private def zetaZero (J p_theta : ℝ) : ℝ := -Real.arctan (J / p_theta)

private lemma zetaDeriv_eq_div {J p_theta u : ℝ}
    (hu : u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    zetaDeriv J p_theta u =
      Real.sqrt Real.pi * (p_theta * (1 + Real.cos u ^ 2) - J * Real.sin u * Real.cos u) /
        (Real.cos u * Real.sqrt (Real.cos u)) := by
  have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo hu
  have hcos_ne : Real.cos u ≠ 0 := hcos.ne'
  have hsq_ne : Real.sqrt (Real.cos u) ≠ 0 := (Real.sqrt_pos.2 hcos).ne'
  have hsq : Real.sqrt (Real.cos u) ^ 2 = Real.cos u := Real.sq_sqrt hcos.le
  dsimp only [zetaDeriv]; field_simp; rw [hsq]; ring

private lemma hasDerivAt_zetaFun (J p_theta : ℝ) {u : ℝ}
    (hu : u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (zetaFun J p_theta) (zetaDeriv J p_theta u) u := by
  have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo hu
  have hcos_ne : Real.cos u ≠ 0 := hcos.ne'
  have hsq_ne : Real.sqrt (Real.cos u) ≠ 0 := (Real.sqrt_pos.2 hcos).ne'
  have hsq : Real.sqrt (Real.cos u) ^ 2 = Real.cos u := Real.sq_sqrt hcos.le
  have hcs : Real.sin u ^ 2 = 1 - Real.cos u ^ 2 := eq_sub_of_add_eq' (Real.cos_sq_add_sin_sq u)
  have hnum : HasDerivAt (fun x ↦ 2 * Real.sqrt Real.pi * (J * Real.cos x + p_theta * Real.sin x))
      (2 * Real.sqrt Real.pi * (-J * Real.sin u + p_theta * Real.cos u)) u :=
    ((((Real.hasDerivAt_cos u).const_mul J).add
      ((Real.hasDerivAt_sin u).const_mul p_theta)).const_mul
        (2 * Real.sqrt Real.pi)).congr_deriv (by ring)
  have hden : HasDerivAt (fun x ↦ Real.sqrt (Real.cos x))
      (-Real.sin u / (2 * Real.sqrt (Real.cos u))) u :=
    (HasDerivAt.sqrt (Real.hasDerivAt_cos u) hcos_ne).congr_deriv (by ring)
  refine (hnum.div hden hsq_ne).congr_deriv ?_
  rw [zetaDeriv_eq_div hu]
  field_simp
  ring_nf
  rw [hsq, hcs]
  ring

private lemma continuousOn_zetaFun (J p_theta : ℝ) :
    ContinuousOn (zetaFun J p_theta) (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
  fun _ hu ↦ (hasDerivAt_zetaFun J p_theta hu).continuousAt.continuousWithinAt

private lemma continuousOn_zetaDeriv (J p_theta : ℝ) :
    ContinuousOn (zetaDeriv J p_theta) (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  have hcc : ContinuousOn Real.cos (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    Real.continuous_cos.continuousOn
  have hcs : ContinuousOn Real.sin (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    Real.continuous_sin.continuousOn
  refine continuousOn_const.mul
    ((continuousOn_const.mul (((hcc.mul hcc.sqrt).inv₀ fun u hu ↦ ?_).add hcc.sqrt)).sub
      ((continuousOn_const.mul hcs).div hcc.sqrt fun u hu ↦ ?_))
  · have hc := Real.cos_pos_of_mem_Ioo hu; exact (mul_pos hc (Real.sqrt_pos.2 hc)).ne'
  · exact (Real.sqrt_pos.2 (Real.cos_pos_of_mem_Ioo hu)).ne'

private lemma zetaDeriv_pos_of_nonpos {J p_theta u : ℝ} (hJ : 0 ≤ J) (hp : 0 < p_theta)
    (hu : u ∈ Set.Ioc (-(Real.pi / 2)) 0) :
    0 < zetaDeriv J p_theta u := by
  have hu_Ioo : u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨hu.1, hu.2.trans_lt (by positivity)⟩
  rw [zetaDeriv_eq_div hu_Ioo]
  have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo hu_Ioo
  have hsin_le : Real.sin u ≤ 0 := by
    rw [← Real.sin_zero]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨hu.1.le, hu.2.trans (by positivity)⟩ ⟨by linarith [Real.pi_pos], by positivity⟩ hu.2
  have hjs : J * Real.sin u * Real.cos u ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hJ hsin_le) hcos.le
  have hp1 : 0 < p_theta * (1 + Real.cos u ^ 2) := by positivity
  exact div_pos (mul_pos (Real.sqrt_pos.2 Real.pi_pos) (by linarith))
    (mul_pos hcos (Real.sqrt_pos.2 hcos))

private lemma strictMonoOn_zetaFun_nonpos {J p_theta : ℝ} (hJ : 0 ≤ J) (hp : 0 < p_theta) :
    StrictMonoOn (zetaFun J p_theta) (Set.Ioc (-(Real.pi / 2)) 0) :=
  strictMonoOn_of_hasDerivAt_pos Set.ordConnected_Ioc
    (fun _ hu ↦ hasDerivAt_zetaFun J p_theta ⟨hu.1, hu.2.trans_lt (by positivity)⟩)
    (fun _ hu ↦ zetaDeriv_pos_of_nonpos hJ hp hu)

private lemma zetaZero_mem_Ioc {J p_theta : ℝ} (hJ : 0 ≤ J) (hp : 0 < p_theta) :
    zetaZero J p_theta ∈ Set.Ioc (-(Real.pi / 2)) 0 :=
  ⟨by dsimp only [zetaZero]; linarith [Real.arctan_lt_pi_div_two (J / p_theta)],
   by dsimp only [zetaZero]; linarith [Real.arctan_zero ▸ Real.arctan_mono (div_nonneg hJ hp.le)]⟩

private lemma zetaZero_lt_zero {J p_theta : ℝ} (hJ : 0 < J) (hp : 0 < p_theta) :
    zetaZero J p_theta < 0 := by
  dsimp only [zetaZero]
  have hap : 0 < Real.arctan (J / p_theta) := by
    rw [← Real.arctan_zero, Real.arctan_lt_arctan_iff]; exact div_pos hJ hp
  linarith

private lemma zetaFun_sign_iff {J p_theta u : ℝ} (hp : 0 < p_theta)
    (hu : u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    zetaFun J p_theta (zetaZero J p_theta) = 0 ∧
      (zetaFun J p_theta u ≤ 0 ↔ u ≤ zetaZero J p_theta) ∧
      (0 < zetaFun J p_theta u ↔ zetaZero J p_theta < u) := by
  have hu0_Ioo : zetaZero J p_theta ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by dsimp only [zetaZero]; linarith [Real.arctan_lt_pi_div_two (J / p_theta)],
     by dsimp only [zetaZero]; linarith [Real.neg_pi_div_two_lt_arctan (J / p_theta)]⟩
  have htan_u0 : Real.tan (zetaZero J p_theta) = -(J / p_theta) := by
    simp [zetaZero, Real.tan_neg, Real.tan_arctan]
  have hfac : ∀ x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      zetaFun J p_theta x = (2 * Real.sqrt Real.pi * p_theta * Real.sqrt (Real.cos x)) *
        (Real.tan x - Real.tan (zetaZero J p_theta)) := fun x hx ↦ by
    have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo hx
    have hcos_ne : Real.cos x ≠ 0 := hcos.ne'
    have hsq_ne : Real.sqrt (Real.cos x) ≠ 0 := (Real.sqrt_pos.2 hcos).ne'
    have hsq : Real.sqrt (Real.cos x) ^ 2 = Real.cos x := Real.sq_sqrt hcos.le
    have hp_ne : p_theta ≠ 0 := hp.ne'
    rw [zetaFun, htan_u0, Real.tan_eq_sin_div_cos]; field_simp; rw [hsq]; ring
  have h0 : zetaFun J p_theta (zetaZero J p_theta) = 0 := by
    rw [hfac _ hu0_Ioo, sub_self, mul_zero]
  have hpref : 0 < 2 * Real.sqrt Real.pi * p_theta * Real.sqrt (Real.cos u) :=
    mul_pos (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 Real.pi_pos)) hp)
      (Real.sqrt_pos.2 (Real.cos_pos_of_mem_Ioo hu))
  have hle : zetaFun J p_theta u ≤ 0 ↔ u ≤ zetaZero J p_theta := by
    rw [hfac u hu, mul_nonpos_iff, or_iff_left (fun h ↦ by linarith [h.1]),
      and_iff_right hpref.le, sub_nonpos, Real.strictMonoOn_tan.le_iff_le hu hu0_Ioo]
  exact ⟨h0, hle, by rw [← not_le, hle, not_le]⟩

private lemma exists_zetaFun_lt_neg_one {J p_theta : ℝ} (hJ : 0 ≤ J) (hp : 0 < p_theta) :
    ∃ a ∈ Set.Ioo (-(Real.pi / 2)) (zetaZero J p_theta), zetaFun J p_theta a < -1 := by
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  let K : ℝ := 1 / (p_theta * Real.sqrt Real.pi) + 1
  have hK_ge : 1 ≤ K := le_add_of_nonneg_left (by positivity)
  have hK_pos : 0 < K := by linarith
  let M : ℝ := max (2 * K ^ 2) (2 * (J / p_theta) + 1)
  have hM_ge_K : 2 * K ^ 2 ≤ M := le_max_left _ _
  have hM_ge_J : 2 * (J / p_theta) + 1 ≤ M := le_max_right _ _
  have hM_ge_two : 2 ≤ M := by nlinarith
  have hM_gt_ratio : J / p_theta < M := by linarith [div_nonneg hJ hp.le]
  let a : ℝ := -Real.arctan M
  have ha_mem : a ∈ Set.Ioo (-(Real.pi / 2)) (zetaZero J p_theta) := by
    dsimp only [a, zetaZero]
    exact ⟨by linarith [Real.arctan_lt_pi_div_two M],
      by linarith [(Real.arctan_lt_arctan_iff).2 hM_gt_ratio]⟩
  refine ⟨a, ha_mem, ?_⟩
  let r : ℝ := Real.sqrt (1 + M ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr_sq : r ^ 2 = 1 + M ^ 2 := Real.sq_sqrt (by positivity)
  let sr : ℝ := Real.sqrt r
  have hsr_pos : 0 < sr := Real.sqrt_pos.2 hr_pos
  have hsr_sq : sr ^ 2 = r := Real.sq_sqrt hr_pos.le
  have hcos_a : Real.cos a = 1 / r := by simp [a, r, Real.cos_arctan]
  have hsin_a : Real.sin a = -M / r := by simp [a, r, Real.sin_arctan, neg_div]
  have hsc_a : Real.sqrt (Real.cos a) = 1 / sr := by
    rw [hcos_a, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hza : zetaFun J p_theta a = 2 * Real.sqrt Real.pi * (J - p_theta * M) / sr := by
    rw [zetaFun, hsc_a, hcos_a, hsin_a]
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hsr_ne : sr ≠ 0 := hsr_pos.ne'
    field_simp; rw [hsr_sq]; ring
  have hsr4 : sr ^ 4 < (M / K) ^ 4 := by
    have hlhs : sr ^ 4 = 1 + M ^ 2 := by
      calc sr ^ 4 = (sr ^ 2) ^ 2 := by ring
        _ = 1 + M ^ 2 := by rw [hsr_sq, hr_sq]
    rw [hlhs, div_pow, lt_div_iff₀ (pow_pos hK_pos 4)]
    have hK4_le : 4 * K ^ 4 ≤ M ^ 2 := by nlinarith
    have hpos_km : 0 < K ^ 4 * M ^ 2 := by positivity
    calc (1 + M ^ 2) * K ^ 4
        ≤ (2 * M ^ 2) * K ^ 4 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ < 4 * K ^ 4 * M ^ 2 := by linarith
      _ ≤ M ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_right hK4_le (sq_nonneg M)
      _ = M ^ 4 := by ring
  have hsr_lt : sr < M / K := by
    by_contra hge
    have hMK_nn : 0 ≤ M / K := by positivity
    linarith [pow_le_pow_left₀ hMK_nn (not_lt.1 hge) 4]
  have hJM : J - p_theta * M ≤ -(p_theta * M / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hM_ge_J hp.le
    have hp_ne : p_theta ≠ 0 := hp.ne'
    have hsimp : p_theta * (2 * (J / p_theta) + 1) = 2 * J + p_theta := by field_simp
    linarith
  have hpK : 1 < p_theta * Real.sqrt Real.pi * K := by
    dsimp only [K]
    have hne : p_theta * Real.sqrt Real.pi ≠ 0 := (mul_pos hp hsp).ne'
    have hexp : p_theta * Real.sqrt Real.pi * (1 / (p_theta * Real.sqrt Real.pi) + 1) =
        1 + p_theta * Real.sqrt Real.pi := by field_simp
    linarith [mul_pos hp hsp]
  have hnum_lt : 2 * Real.sqrt Real.pi * (J - p_theta * M) < -sr := by
    have h1 : 2 * Real.sqrt Real.pi * (J - p_theta * M) ≤ -(p_theta * Real.sqrt Real.pi * M) := by
      nlinarith
    have h2 : M / K < p_theta * Real.sqrt Real.pi * M := by
      rw [div_lt_iff₀ hK_pos]; nlinarith
    linarith
  rw [hza, div_lt_iff₀ hsr_pos]; linarith

private lemma exists_continuous_left_branch {J p_theta : ℝ} (hJ : 0 ≤ J) (hp : 0 < p_theta) :
    ∃ nu : ℝ → ℝ,
      ContinuousOn nu (Set.Icc (-1) 0) ∧
      (∀ r ∈ Set.Icc (-1) 0,
        nu r ∈ Set.Ioc (-(Real.pi / 2)) (zetaZero J p_theta) ∧
          zetaFun J p_theta (nu r) = r) ∧
      (∀ u ∈ Set.Ioc (-(Real.pi / 2)) (zetaZero J p_theta),
        zetaFun J p_theta u ∈ Set.Icc (-1) 0 → nu (zetaFun J p_theta u) = u) := by
  obtain ⟨a, ha_mem, ha_lt⟩ := exists_zetaFun_lt_neg_one hJ hp
  have hu0_Ioc : zetaZero J p_theta ∈ Set.Ioc (-(Real.pi / 2)) 0 := zetaZero_mem_Ioc hJ hp
  let K_set : Set ℝ := Set.Icc a (zetaZero J p_theta)
  have hK_sub_Ioc : K_set ⊆ Set.Ioc (-(Real.pi / 2)) 0 :=
    fun x hx ↦ ⟨lt_of_lt_of_le ha_mem.1 hx.1, hx.2.trans hu0_Ioc.2⟩
  have hstrict : StrictMonoOn (zetaFun J p_theta) K_set :=
    (strictMonoOn_zetaFun_nonpos hJ hp).mono hK_sub_Ioc
  have hcont_K : ContinuousOn (zetaFun J p_theta) K_set :=
    (continuousOn_zetaFun J p_theta).mono fun x hx ↦
      ⟨(hK_sub_Ioc hx).1, (hK_sub_Ioc hx).2.trans_lt (by positivity)⟩
  have h0 : zetaFun J p_theta (zetaZero J p_theta) = 0 :=
    (zetaFun_sign_iff hp ⟨hu0_Ioc.1, hu0_Ioc.2.trans_lt (by positivity)⟩).1
  have himg : Set.Icc (-1) 0 ⊆ zetaFun J p_theta '' K_set := by
    refine Set.Subset.trans ?_ (intermediate_value_Icc ha_mem.2.le hcont_K)
    rw [h0]; exact fun r hr ↦ ⟨(lt_of_lt_of_le ha_lt hr.1).le, hr.2⟩
  let nu : ℝ → ℝ := Function.invFunOn (zetaFun J p_theta) K_set
  have hnu_cont_img : ContinuousOn nu (zetaFun J p_theta '' K_set) :=
    hcont_K.continuousOn_invFunOn_image_of_isCompact isCompact_Icc Subset.rfl hstrict.injOn
      (by simp)
  refine ⟨nu, hnu_cont_img.mono himg, fun r hr ↦ ?_, fun u hu hzu ↦ ?_⟩
  · have hex : ∃ x ∈ K_set, zetaFun J p_theta x = r := himg hr
    have hmem : nu r ∈ K_set := Function.invFunOn_mem hex
    exact ⟨⟨lt_of_lt_of_le ha_mem.1 hmem.1, hmem.2⟩, Function.invFunOn_eq hex⟩
  · have hau : a ≤ u := by
      by_contra hlt
      have hza := strictMonoOn_zetaFun_nonpos hJ hp ⟨hu.1, hu.2.trans hu0_Ioc.2⟩
        ⟨ha_mem.1, ha_mem.2.le.trans hu0_Ioc.2⟩ (not_le.1 hlt)
      linarith [hzu.1]
    have huK : u ∈ K_set := ⟨hau, hu.2⟩
    have hex : ∃ x ∈ K_set, zetaFun J p_theta x = zetaFun J p_theta u := ⟨u, huK, rfl⟩
    exact hstrict.injOn (Function.invFunOn_mem hex) huK (Function.invFunOn_eq hex)

/-! ### Key derivative comparison between positive and negative `zetaFun` branches -/

private lemma inv_cube_add_self_strictAnti {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hlt : s₁ < s₂)
    (hs₂ : s₂ ≤ 1) : (s₂ ^ 3)⁻¹ + s₂ < (s₁ ^ 3)⁻¹ + s₁ := by
  have hs₂_pos : 0 < s₂ := hs₁.trans hlt
  have hp1 : 0 < s₁ ^ 3 := pow_pos hs₁ 3
  have hp2 : 0 < s₂ ^ 3 := pow_pos hs₂_pos 3
  have hprod : s₁ ^ 3 * s₂ ^ 3 < s₂ ^ 2 + s₂ * s₁ + s₁ ^ 2 := by
    have hm : s₁ ^ 3 * s₂ ^ 3 ≤ s₁ ^ 2 * 1 :=
      mul_le_mul (by nlinarith [sq_nonneg s₁]) (by nlinarith [sq_nonneg s₂])
        (by positivity) (sq_nonneg s₁)
    nlinarith
  have hdiff : 0 < (s₂ - s₁) * (s₂ ^ 2 + s₂ * s₁ + s₁ ^ 2 - s₁ ^ 3 * s₂ ^ 3) :=
    mul_pos (sub_pos.2 hlt) (sub_pos.2 hprod)
  have halg : ((s₁ ^ 3)⁻¹ + s₁ - ((s₂ ^ 3)⁻¹ + s₂)) * (s₁ ^ 3 * s₂ ^ 3) =
      (s₂ - s₁) * (s₂ ^ 2 + s₂ * s₁ + s₁ ^ 2 - s₁ ^ 3 * s₂ ^ 3) := by
    have h1 : s₁ ^ 3 ≠ 0 := hp1.ne'
    have h2 : s₂ ^ 3 ≠ 0 := hp2.ne'
    field_simp; ring
  linarith [pos_of_mul_pos_left (halg ▸ hdiff) (mul_pos hp1 hp2).le]

private lemma zetaDeriv_eq_of_dilMom_zero {p_theta u u_neg : ℝ} (hp : 0 < p_theta)
    (hu : u ∈ Set.Ioo (zetaZero 0 p_theta) (Real.pi / 2))
    (hu_neg : u_neg ∈ Set.Ioc (-(Real.pi / 2)) (zetaZero 0 p_theta))
    (heq : zetaFun 0 p_theta u_neg = -zetaFun 0 p_theta u) :
    zetaDeriv 0 p_theta u = zetaDeriv 0 p_theta u_neg := by
  have hz0 : zetaZero 0 p_theta = 0 := by simp [zetaZero]
  rw [hz0] at hu hu_neg
  have hnu_mem : -u ∈ Set.Ioc (-(Real.pi / 2)) 0 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hnu_eq : zetaFun 0 p_theta (-u) = -zetaFun 0 p_theta u := by
    simp only [zetaFun, zero_mul, zero_add, Real.sin_neg, Real.cos_neg]; ring
  have huneg_eq : u_neg = -u :=
    (strictMonoOn_zetaFun_nonpos le_rfl hp).injOn hu_neg hnu_mem (heq.trans hnu_eq.symm)
  rw [huneg_eq]; simp [zetaDeriv, Real.cos_neg]

private lemma zetaDeriv_lt_of_dilMom_pos {J p_theta u u_neg : ℝ} (hJ : 0 < J) (hp : 0 < p_theta)
    (hu : u ∈ Set.Ioo (zetaZero J p_theta) (Real.pi / 2))
    (hu_neg : u_neg ∈ Set.Ioc (-(Real.pi / 2)) (zetaZero J p_theta))
    (heq : zetaFun J p_theta u_neg = -zetaFun J p_theta u) :
    zetaDeriv J p_theta u < zetaDeriv J p_theta u_neg := by
  have hu0_lt0 : zetaZero J p_theta < 0 := zetaZero_lt_zero hJ hp
  have hu_Ioo : u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨lt_trans (zetaZero_mem_Ioc hJ.le hp).1 hu.1, hu.2⟩
  have huneg_Ioc0 : u_neg ∈ Set.Ioc (-(Real.pi / 2)) 0 := ⟨hu_neg.1, hu_neg.2.trans hu0_lt0.le⟩
  have huneg_lt0 : u_neg < 0 := lt_of_le_of_lt hu_neg.2 hu0_lt0
  have huneg_lt_u : u_neg < u := lt_of_le_of_lt hu_neg.2 hu.1
  have hcos_lt : Real.cos u_neg < Real.cos u := by
    rcases le_or_gt u 0 with hu_le0 | hu_gt0
    · have h1 : -u ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith [hu_Ioo.1, Real.pi_pos]⟩
      have h2 : -u_neg ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith [hu_neg.1, Real.pi_pos]⟩
      simpa [Real.cos_neg] using Real.strictAntiOn_cos h1 h2 (by linarith)
    · have hmu_Ioc : -u ∈ Set.Ioc (-(Real.pi / 2)) 0 := ⟨by linarith [hu.2], by linarith⟩
      have hsum_pos : 0 < zetaFun J p_theta (-u) + zetaFun J p_theta u := by
        have hcos_u : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo hu_Ioo
        have hsc_u : 0 < Real.sqrt (Real.cos u) := Real.sqrt_pos.2 hcos_u
        have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
        rw [show zetaFun J p_theta (-u) + zetaFun J p_theta u =
          4 * Real.sqrt Real.pi * J * Real.cos u / Real.sqrt (Real.cos u) by
          simp only [zetaFun, Real.cos_neg, Real.sin_neg]; ring]
        positivity
      have huneg_lt_mu : u_neg < -u := ((strictMonoOn_zetaFun_nonpos hJ.le hp).lt_iff_lt
        huneg_Ioc0 hmu_Ioc).1 (by linarith)
      have h1 : u ∈ Set.Icc 0 Real.pi := ⟨hu_gt0.le, by linarith [hu.2, Real.pi_pos]⟩
      have h2 : -u_neg ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith [hu_neg.1, Real.pi_pos]⟩
      simpa [Real.cos_neg] using Real.strictAntiOn_cos h1 h2 (by linarith)
  have hc1_pos : 0 < Real.cos u_neg :=
    Real.cos_pos_of_mem_Ioo ⟨hu_neg.1, huneg_lt0.trans (by positivity)⟩
  have hc2_pos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo hu_Ioo
  let s₁ := Real.sqrt (Real.cos u_neg)
  let s₂ := Real.sqrt (Real.cos u)
  have hs₁_pos : 0 < s₁ := Real.sqrt_pos.2 hc1_pos
  have hs₂_pos : 0 < s₂ := Real.sqrt_pos.2 hc2_pos
  have hterm1 : (Real.cos u * s₂)⁻¹ + s₂ < (Real.cos u_neg * s₁)⁻¹ + s₁ := by
    have hc1 : Real.cos u_neg * s₁ = s₁ ^ 3 := by
      calc Real.cos u_neg * s₁ = s₁ ^ 2 * s₁ := by rw [Real.sq_sqrt hc1_pos.le]
        _ = s₁ ^ 3 := by ring
    have hc2 : Real.cos u * s₂ = s₂ ^ 3 := by
      calc Real.cos u * s₂ = s₂ ^ 2 * s₂ := by rw [Real.sq_sqrt hc2_pos.le]
        _ = s₂ ^ 3 := by ring
    rw [hc1, hc2]
    exact inv_cube_add_self_strictAnti hs₁_pos (Real.sqrt_lt_sqrt hc1_pos.le hcos_lt)
      (Real.sqrt_le_one.2 (Real.cos_le_one u))
  have hsin_neg : Real.sin u_neg < 0 := by
    simpa using Real.strictMonoOn_sin
      ⟨hu_neg.1.le, huneg_lt0.le.trans (by positivity)⟩
      ⟨by linarith [Real.pi_pos], by positivity⟩ huneg_lt0
  have hterm2 : Real.sin u_neg / s₁ < Real.sin u / s₂ := by
    rcases le_or_gt 0 u with hu_nn | hu_neg_case
    · have hsin_u_nn : 0 ≤ Real.sin u := by
        rw [← Real.sin_zero]
        exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by positivity⟩
          ⟨by linarith [Real.pi_pos, hu_nn], hu.2.le⟩ hu_nn
      exact lt_of_lt_of_le (div_neg_of_neg_of_pos hsin_neg hs₁_pos)
        (div_nonneg hsin_u_nn hs₂_pos.le)
    · have hsin_lt : Real.sin u_neg < Real.sin u :=
        Real.strictMonoOn_sin ⟨hu_neg.1.le, huneg_lt0.le.trans (by positivity)⟩
          ⟨hu_Ioo.1.le, hu.2.le⟩ huneg_lt_u
      rw [div_lt_div_iff₀ hs₁_pos hs₂_pos]
      have hs_lt : s₁ < s₂ := Real.sqrt_lt_sqrt hc1_pos.le hcos_lt
      nlinarith
  dsimp only [zetaDeriv]
  change Real.sqrt Real.pi * (p_theta * ((Real.cos u * s₂)⁻¹ + s₂) - J * Real.sin u / s₂) <
    Real.sqrt Real.pi * (p_theta * ((Real.cos u_neg * s₁)⁻¹ + s₁) - J * Real.sin u_neg / s₁)
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_lt_mul_of_pos_left
    (by linarith [mul_lt_mul_of_pos_left hterm2 hJ, mul_lt_mul_of_pos_left hterm1 hp])
    (Real.sqrt_pos.2 Real.pi_pos)

/-! ### Orbit phase-portrait identities and FTC Lyapunov monotonicity (`0 < angMom`) -/

private def etaOrb (c : ℝ → PhaseSpace) (p_theta t : ℝ) : ℝ :=
  2 * Real.sqrt Real.pi * Real.sqrt (Real.cos (coordU (c t))) * (2 * coordPu (c t) + p_theta)

private lemma etaOrb_sq_add_zetaFun_sq {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsKhOrbitOn c I) (hI : I.OrdConnected) (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0)
    (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    etaOrb c (angMom (c t₀)) t ^ 2 +
        zetaFun (dilMom (c t₀)) (angMom (c t₀)) (coordU (c t)) ^ 2 = 1 := by
  have hquad := coordQuadraticForm_eq_of_zero_energy hc hI hH hoff ht₀ ht
  set u := coordU (c t); set J := dilMom (c t₀)
  set p_theta := angMom (c t₀); set pu := coordPu (c t)
  have hcos : 0 < Real.cos u := cos_coordU_pos (c t)
  have hcos_ne : Real.cos u ≠ 0 := hcos.ne'
  have hsq_ne : Real.sqrt (Real.cos u) ≠ 0 := (Real.sqrt_pos.2 hcos).ne'
  have hsq_cos : Real.sqrt (Real.cos u) ^ 2 = Real.cos u := Real.sq_sqrt hcos.le
  have hsq4_cos : Real.sqrt (Real.cos u) ^ 4 = Real.cos u ^ 2 := by
    calc Real.sqrt (Real.cos u) ^ 4 = (Real.sqrt (Real.cos u) ^ 2) ^ 2 := by ring
      _ = Real.cos u ^ 2 := by rw [hsq_cos]
  have hsq_pi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hcs : Real.sin u ^ 2 = 1 - Real.cos u ^ 2 := eq_sub_of_add_eq' (Real.cos_sq_add_sin_sq u)
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  dsimp only [etaOrb, zetaFun]
  change (2 * Real.sqrt Real.pi * Real.sqrt (Real.cos u) * (2 * pu + p_theta)) ^ 2 +
    (2 * Real.sqrt Real.pi * (J * Real.cos u + p_theta * Real.sin u) /
      Real.sqrt (Real.cos u)) ^ 2 = 1
  have hsum : (2 * Real.sqrt Real.pi * Real.sqrt (Real.cos u) * (2 * pu + p_theta)) ^ 2 +
      (2 * Real.sqrt Real.pi * (J * Real.cos u + p_theta * Real.sin u) /
        Real.sqrt (Real.cos u)) ^ 2 = 4 * Real.pi * coordQuadraticForm u J p_theta pu := by
    rw [coordQuadraticForm_def]; field_simp; ring_nf
    simp only [hsq_cos, hsq4_cos, hsq_pi, hcs]; ring
  rw [hsum, hquad]; field_simp

private lemma hasDerivAt_coordS_and_etaOrb {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsKhOrbitOn c I) (hI : I.OrdConnected) (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0)
    (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    let J := dilMom (c t₀)
    let p_theta := angMom (c t₀)
    let u := coordU (c t)
    let sDot := Real.exp (-2 * coordS (c t)) * Real.sqrt (Real.cos u) /
      (2 * Real.sqrt Real.pi) * zetaFun J p_theta u
    HasDerivAt (fun s ↦ coordS (c s)) sDot t ∧
      HasDerivAt (etaOrb c p_theta) (-2 * zetaDeriv J p_theta u * sDot) t := by
  intro J p_theta u sDot
  have hps_eq : coordPs (c t) = J :=
    (coordPs_def (c t)).trans (dilMom_eq_of_zero_energy hc hI hH ht ht₀)
  have hpth_eq : coordPtheta (c t) = p_theta :=
    (coordPtheta_def (c t)).trans (angMom_eq_of_isKhOrbitOn hc hI ht ht₀)
  have hcos : 0 < Real.cos u := cos_coordU_pos (c t)
  have hcos_ne : Real.cos u ≠ 0 := hcos.ne'
  have hsq_ne : Real.sqrt (Real.cos u) ≠ 0 := (Real.sqrt_pos.2 hcos).ne'
  have hsq_cos : Real.sqrt (Real.cos u) ^ 2 = Real.cos u := Real.sq_sqrt hcos.le
  have hcs : Real.sin u ^ 2 = 1 - Real.cos u ^ 2 := eq_sub_of_add_eq' (Real.cos_sq_add_sin_sq u)
  have hsp_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hsDot_eq : sDot = Real.exp (-2 * coordS (c t)) * (Real.cos u * J + Real.sin u * p_theta) :=
    by dsimp only [sDot, zetaFun]; field_simp
  have hs_d : HasDerivAt (fun s ↦ coordS (c s)) sDot t := by
    have hd := hasDerivAt_coordS hc ht (hoff t ht)
    rw [hps_eq, hpth_eq] at hd; exact hd.congr_deriv hsDot_eq.symm
  refine ⟨hs_d, ?_⟩
  have hu_d := hasDerivAt_coordU hc ht (hoff t ht); rw [hpth_eq] at hu_d
  have hpu_d := hasDerivAt_coordPu hc ht (hoff t ht); rw [hps_eq, hpth_eq] at hpu_d
  have hsc_d : HasDerivAt (fun s ↦ Real.sqrt (Real.cos (coordU (c s))))
      ((-Real.sin u / (2 * Real.sqrt (Real.cos u))) *
        (Real.exp (-2 * coordS (c t)) *
          (2 * Real.cos u * p_theta + 4 * Real.cos u * coordPu (c t)))) t :=
    (HasDerivAt.sqrt hu_d.cos hcos_ne).congr_deriv (by dsimp only [u]; ring)
  have hlin_d : HasDerivAt (fun s ↦ 2 * coordPu (c s) + p_theta)
      (2 * (Real.exp (-2 * coordS (c t)) *
        ((1 / 2 : ℝ) * Real.sin u * J ^ 2 - Real.cos u * J * p_theta -
          (1 / 2 : ℝ) * (Real.sin u / Real.cos u ^ 2) * p_theta ^ 2 +
          2 * Real.sin u * p_theta * coordPu (c t) +
          2 * Real.sin u * coordPu (c t) ^ 2))) t := by
    simpa using (hpu_d.const_mul 2).add_const p_theta
  have heta_d := (hsc_d.const_mul (2 * Real.sqrt Real.pi)).mul hlin_d
  change HasDerivAt (etaOrb c p_theta) _ t at heta_d
  refine heta_d.congr_deriv ?_
  rw [hsDot_eq, zetaDeriv_eq_div (coordU_mem_Ioo (c t))]
  dsimp only [u] at hcos_ne hsq_ne hsq_cos hcs ⊢
  field_simp; ring_nf
  simp only [hsq_cos, hcs]; ring

private lemma pos_angMom_cases {c : ℝ → PhaseSpace} {I : Set ℝ} {t₀ t₂ : ℝ}
    (hc : IsKhOrbitOn c I) (hI : I.OrdConnected) (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0)
    (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) (ht₀ : t₀ ∈ I) (ht₂ : t₂ ∈ I) (ht : t₀ < t₂)
    (hz₀ : (c t₀).1 2 = 0) (hz₂ : (c t₂).1 2 = 0) (hpu : coordPu (c t₀) = coordPu (c t₂))
    (hJ : 0 ≤ dilMom (c t₀)) (hp : 0 < angMom (c t₀)) :
    (dilMom (c t₀) = 0 → coordS (c t₂) = coordS (c t₀)) ∧
      (0 < dilMom (c t₀) → coordS (c t₀) < coordS (c t₂)) := by
  set J := dilMom (c t₀); set p_theta := angMom (c t₀)
  obtain ⟨nu, hnu_cont, hnu_mem_eq, hnu_left⟩ := exists_continuous_left_branch hJ hp
  have hu0_Ioc : zetaZero J p_theta ∈ Set.Ioc (-(Real.pi / 2)) 0 := zetaZero_mem_Ioc hJ hp
  let clampNeg : ℝ → ℝ := fun r ↦ -min 1 (max 0 r)
  have hclamp_cont : Continuous clampNeg :=
    (continuous_const.min (continuous_const.max continuous_id)).neg
  have hclamp_mem : ∀ r : ℝ, clampNeg r ∈ Set.Icc (-1) 0 := fun r ↦
    ⟨neg_le_neg (min_le_left 1 (max 0 r)), neg_nonpos.2 (le_min zero_le_one (le_max_left 0 r))⟩
  let weightFun : ℝ → ℝ := fun r ↦ (2 * zetaDeriv J p_theta (nu (clampNeg r)))⁻¹
  have hnu_comp_cont : Continuous (fun r ↦ nu (clampNeg r)) :=
    hnu_cont.comp_continuous hclamp_cont hclamp_mem
  have hnu_comp_Ioc0 : ∀ r : ℝ, nu (clampNeg r) ∈ Set.Ioc (-(Real.pi / 2)) 0 := fun r ↦
    ⟨(hnu_mem_eq _ (hclamp_mem r)).1.1, (hnu_mem_eq _ (hclamp_mem r)).1.2.trans hu0_Ioc.2⟩
  have hzd_comp_cont : Continuous (fun r ↦ zetaDeriv J p_theta (nu (clampNeg r))) :=
    (continuousOn_zetaDeriv J p_theta).comp_continuous hnu_comp_cont fun r ↦
      ⟨(hnu_comp_Ioc0 r).1, (hnu_comp_Ioc0 r).2.trans_lt (by positivity)⟩
  have hweight_cont : Continuous weightFun :=
    (continuous_const.mul hzd_comp_cont).inv₀ fun r ↦
      (mul_pos (by norm_num) (zetaDeriv_pos_of_nonpos hJ hp (hnu_comp_Ioc0 r))).ne'
  let integrand : ℝ → ℝ := fun τ ↦ weightFun (Real.sqrt (max 0 (1 - τ ^ 2)))
  have hint_cont : Continuous integrand :=
    hweight_cont.comp ((continuous_const.max (continuous_const.sub (continuous_id.pow 2))).sqrt)
  let lyapAux : ℝ → ℝ := fun y ↦ ∫ τ in (0 : ℝ)..y, integrand τ
  have hlyap_deriv : ∀ y : ℝ, HasDerivAt lyapAux (integrand y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hint_cont.intervalIntegrable 0 y)
      (hint_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hint_cont.continuousAt
  let Phi : ℝ → ℝ := fun t ↦ coordS (c t) + lyapAux (etaOrb c p_theta t)
  let phiRate : ℝ → ℝ := fun t ↦
    let u := coordU (c t); let z := zetaFun J p_theta u
    (1 - zetaDeriv J p_theta u / zetaDeriv J p_theta (nu (-|z|))) *
      (Real.exp (-2 * coordS (c t)) * Real.sqrt (Real.cos u) / (2 * Real.sqrt Real.pi) * z)
  have hzabs_le : ∀ t ∈ I, |zetaFun J p_theta (coordU (c t))| ≤ 1 := fun t htI ↦ by
    have hunit := etaOrb_sq_add_zetaFun_sq hc hI hH hoff ht₀ htI
    rw [← Real.sqrt_one, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (etaOrb c p_theta t)])
  have hPhi_deriv : ∀ t ∈ I, HasDerivAt Phi (phiRate t) t := fun t htI ↦ by
    obtain ⟨hs_d, heta_d⟩ := hasDerivAt_coordS_and_etaOrb hc hI hH hoff ht₀ htI
    have hunit := etaOrb_sq_add_zetaFun_sq hc hI hH hoff ht₀ htI
    set z := zetaFun J p_theta (coordU (c t))
    have hclamp_abs : clampNeg |z| = -|z| := by
      dsimp only [clampNeg]; rw [max_eq_right (abs_nonneg z), min_eq_right (hzabs_le t htI)]
    have hint_eq : integrand (etaOrb c p_theta t) = (2 * zetaDeriv J p_theta (nu (-|z|)))⁻¹ := by
      dsimp only [integrand, weightFun]
      rw [show 1 - etaOrb c p_theta t ^ 2 = z ^ 2 by linarith, max_eq_right (sq_nonneg z),
        Real.sqrt_sq_eq_abs, hclamp_abs]
    refine (hs_d.add ((hlyap_deriv (etaOrb c p_theta t)).comp t heta_d)).congr_deriv ?_
    rw [hint_eq]
    have hzd_ne : zetaDeriv J p_theta (nu (-|z|)) ≠ 0 := by
      rw [← hclamp_abs]; exact (zetaDeriv_pos_of_nonpos hJ hp (hnu_comp_Ioc0 |z|)).ne'
    dsimp only [phiRate, z]; field_simp; ring
  have hrate_le : ∀ t ∈ I, coordU (c t) ≤ zetaZero J p_theta → phiRate t = 0 := by
    intro t htI hu_le
    set u := coordU (c t); set z := zetaFun J p_theta u
    have hu_Ioo := coordU_mem_Ioo (c t)
    have hz_le : z ≤ 0 := (zetaFun_sign_iff hp hu_Ioo).2.1.2 hu_le
    have hmz : -|z| = z := by rw [abs_of_nonpos hz_le, neg_neg]
    have hle1 := hzabs_le t htI
    have hz_Icc : z ∈ Set.Icc (-1) 0 := ⟨by rw [abs_of_nonpos hz_le] at hle1; linarith, hz_le⟩
    have hnu_u : nu (-|z|) = u := by rw [hmz]; exact hnu_left u ⟨hu_Ioo.1, hu_le⟩ hz_Icc
    have hzd_ne : zetaDeriv J p_theta u ≠ 0 :=
      (zetaDeriv_pos_of_nonpos hJ hp ⟨hu_Ioo.1, hu_le.trans hu0_Ioc.2⟩).ne'
    dsimp only [phiRate]
    change (1 - zetaDeriv J p_theta u / zetaDeriv J p_theta (nu (-|z|))) * _ = 0
    rw [hnu_u, div_self hzd_ne, sub_self, zero_mul]
  have hu₀ : coordU (c t₀) = 0 := (coordU_eq_zero_iff (hoff t₀ ht₀)).2 hz₀
  have hu₂ : coordU (c t₂) = 0 := (coordU_eq_zero_iff (hoff t₂ ht₂)).2 hz₂
  have heta_eq : etaOrb c p_theta t₀ = etaOrb c p_theta t₂ := by simp only [etaOrb, hu₀, hu₂, hpu]
  refine ⟨fun hJ0 ↦ ?_, fun hJ_pos ↦ ?_⟩
  · change J = 0 at hJ0
    have hrate0 : ∀ t ∈ I, phiRate t = 0 := fun t htI ↦ by
      rcases le_or_gt (coordU (c t)) (zetaZero J p_theta) with hu_le | hu_gt
      · exact hrate_le t htI hu_le
      · set u := coordU (c t); set z := zetaFun J p_theta u
        have hu_Ioo := coordU_mem_Ioo (c t)
        have hz_pos : 0 < z := (zetaFun_sign_iff hp hu_Ioo).2.2.2 hu_gt
        have hmz : -|z| = -z := by rw [abs_of_pos hz_pos]
        have hle1 := hzabs_le t htI
        have hnz_Icc : -z ∈ Set.Icc (-1) 0 :=
          ⟨by rw [abs_of_pos hz_pos] at hle1; linarith, by linarith⟩
        obtain ⟨huneg_mem, huneg_eq⟩ := hnu_mem_eq (-z) hnz_Icc
        have hzd_ne : zetaDeriv J p_theta (nu (-z)) ≠ 0 :=
          (zetaDeriv_pos_of_nonpos hJ hp ⟨huneg_mem.1, huneg_mem.2.trans hu0_Ioc.2⟩).ne'
        have hu_gt0 : zetaZero 0 p_theta < u := hJ0 ▸ hu_gt
        have huneg_mem0 : nu (-z) ∈ Set.Ioc (-(Real.pi / 2)) (zetaZero 0 p_theta) :=
          hJ0 ▸ huneg_mem
        have huneg_eq0 : zetaFun 0 p_theta (nu (-z)) = -zetaFun 0 p_theta u := by
          simpa [z, hJ0] using huneg_eq
        have hzd_eq : zetaDeriv J p_theta u = zetaDeriv J p_theta (nu (-z)) := by
          simpa [hJ0] using zetaDeriv_eq_of_dilMom_zero hp ⟨hu_gt0, hu_Ioo.2⟩ huneg_mem0 huneg_eq0
        dsimp only [phiRate]
        change (1 - zetaDeriv J p_theta u / zetaDeriv J p_theta (nu (-|z|))) * _ = 0
        rw [hmz, hzd_eq, div_self hzd_ne, sub_self, zero_mul]
    have h0_d : ∀ t ∈ I, HasDerivAt Phi 0 t := fun t htI ↦ hrate0 t htI ▸ hPhi_deriv t htI
    have hle1 := monotoneOn_of_hasDerivAt_nonneg hI h0_d (fun _ _ ↦ le_rfl) ht₀ ht₂ ht.le
    have hle2 : -Phi t₀ ≤ -Phi t₂ := monotoneOn_of_hasDerivAt_nonneg hI
      (fun t htI ↦ (h0_d t htI).neg.congr_deriv neg_zero) (fun _ _ ↦ le_rfl) ht₀ ht₂ ht.le
    have hPhi_eq : Phi t₂ = Phi t₀ := by linarith
    dsimp only [Phi] at hPhi_eq; rw [heta_eq] at hPhi_eq; linarith
  · have hrate_gt : ∀ t ∈ I, zetaZero J p_theta < coordU (c t) → 0 < phiRate t := by
      intro t htI hu_gt
      set u := coordU (c t); set z := zetaFun J p_theta u
      have hu_Ioo := coordU_mem_Ioo (c t)
      have hz_pos : 0 < z := (zetaFun_sign_iff hp hu_Ioo).2.2.2 hu_gt
      have hmz : -|z| = -z := by rw [abs_of_pos hz_pos]
      have hle1 := hzabs_le t htI
      have hnz_Icc : -z ∈ Set.Icc (-1) 0 :=
        ⟨by rw [abs_of_pos hz_pos] at hle1; linarith, by linarith⟩
      obtain ⟨huneg_mem, huneg_eq⟩ := hnu_mem_eq (-z) hnz_Icc
      have hzd_lt := zetaDeriv_lt_of_dilMom_pos hJ_pos hp ⟨hu_gt, hu_Ioo.2⟩ huneg_mem huneg_eq
      have hzd_pos : 0 < zetaDeriv J p_theta (nu (-z)) :=
        zetaDeriv_pos_of_nonpos hJ hp ⟨huneg_mem.1, huneg_mem.2.trans hu0_Ioc.2⟩
      have hfac1 : 0 < 1 - zetaDeriv J p_theta u / zetaDeriv J p_theta (nu (-z)) := by
        linarith [(div_lt_one hzd_pos).2 hzd_lt]
      have hcos_u : 0 < Real.cos u := cos_coordU_pos (c t)
      have hsc_u : 0 < Real.sqrt (Real.cos u) := Real.sqrt_pos.2 hcos_u
      have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
      have hfac2 : 0 < Real.exp (-2 * coordS (c t)) * Real.sqrt (Real.cos u) /
          (2 * Real.sqrt Real.pi) * z := by positivity
      dsimp only [phiRate]
      change 0 < (1 - zetaDeriv J p_theta u / zetaDeriv J p_theta (nu (-|z|))) * _
      rw [hmz]; exact mul_pos hfac1 hfac2
    have hPhi_mono : MonotoneOn Phi I := monotoneOn_of_hasDerivAt_nonneg hI hPhi_deriv fun t htI ↦
      (le_or_gt (coordU (c t)) (zetaZero J p_theta)).elim
        (fun h ↦ (hrate_le t htI h).ge) (fun h ↦ (hrate_gt t htI h).le)
    have hrate_t0_pos : 0 < phiRate t₀ := hrate_gt t₀ ht₀ (hu₀.symm ▸ zetaZero_lt_zero hJ_pos hp)
    have hev_pos := (hPhi_deriv t₀ ht₀).tendsto_slope_zero_right.eventually
      (Ioi_mem_nhds hrate_t0_pos)
    obtain ⟨h, h_pos_slope, h_Ioo⟩ := (hev_pos.and (Ioo_mem_nhdsGT (sub_pos.2 ht))).exists
    have hmul := mul_pos h_Ioo.1 (by simpa [smul_eq_mul] using h_pos_slope)
    rw [← mul_assoc, mul_inv_cancel₀ h_Ioo.1.ne', one_mul] at hmul
    have ht0h_I : t₀ + h ∈ I := hI.out ht₀ ht₂ ⟨by linarith [h_Ioo.1], by linarith [h_Ioo.2]⟩
    have hPhi_lt : Phi t₀ < Phi t₂ :=
      lt_of_lt_of_le (sub_pos.1 hmul) (hPhi_mono ht0h_I ht₂ (by linarith [h_Ioo.2]))
    dsimp only [Phi] at hPhi_lt; rw [heta_eq] at hPhi_lt; linarith

private lemma nonneg_dilMom_cases {c : ℝ → PhaseSpace} {I : Set ℝ} {t₀ t₂ : ℝ}
    (hc : IsKhOrbitOn c I) (hI : I.OrdConnected) (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0)
    (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) (ht₀ : t₀ ∈ I) (ht₂ : t₂ ∈ I) (ht : t₀ < t₂)
    (hz₀ : (c t₀).1 2 = 0) (hz₂ : (c t₂).1 2 = 0) (hpu : coordPu (c t₀) = coordPu (c t₂))
    (hJ : 0 ≤ dilMom (c t₀)) :
    (dilMom (c t₀) = 0 → coordS (c t₂) = coordS (c t₀)) ∧
      (0 < dilMom (c t₀) → coordS (c t₀) < coordS (c t₂)) := by
  rcases lt_trichotomy (angMom (c t₀)) 0 with hp_neg | hp_zero | hp_pos
  · have hres := pos_angMom_cases hc.yzReflection hI
      (fun t htI ↦ by simp [hH t htI]) (fun t htI ↦ by simp [hoff t htI])
      ht₀ ht₂ ht (by simp [hz₀]) (by simp [hz₂]) (by simp [hpu])
      (by simpa using hJ) (by simp; linarith)
    simpa using hres
  · obtain ⟨hsq, hpos_s⟩ := angMom_eq_zero_case hc hI hH hoff ht₀ ht₂ ht hz₀ hz₂ hp_zero
    refine ⟨fun hJ0 ↦ ?_, hpos_s⟩
    rw [hJ0] at hsq
    have hpos : (0 : ℝ) < 1 / (4 * Real.pi) := by positivity
    linarith
  · exact pos_angMom_cases hc hI hH hoff ht₀ ht₂ ht hz₀ hz₂ hpu hJ hp_pos

/-! ### Main sign trichotomy theorems for `coordS` and the dilation factor -/

/-- Positive dilational momentum $J > 0$ implies a strictly increasing logarithmic Korányi radius
$s(t_0) < s(t_2)$ across a zero-energy interval between $z = 0$ crossings with equal $p_u$. -/
theorem coordS_sub_pos_of_dilMom_pos {c : ℝ → PhaseSpace} {I : Set ℝ} {t₀ t₂ : ℝ}
    (hc : IsKhOrbitOn c I) (hI : I.OrdConnected) (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0)
    (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) (ht₀ : t₀ ∈ I) (ht₂ : t₂ ∈ I) (ht : t₀ < t₂)
    (hz₀ : (c t₀).1 2 = 0) (hz₂ : (c t₂).1 2 = 0) (hpu : coordPu (c t₀) = coordPu (c t₂))
    (hJ : 0 < dilMom (c t₀)) : coordS (c t₀) < coordS (c t₂) :=
  (nonneg_dilMom_cases hc hI hH hoff ht₀ ht₂ ht hz₀ hz₂ hpu hJ.le).2 hJ

/-- Zero dilational momentum $J = 0$ implies equal logarithmic Korányi radii $s(t_2) = s(t_0)$
across a zero-energy interval between $z = 0$ crossings with equal $p_u$. -/
theorem coordS_sub_eq_zero_of_dilMom_eq_zero {c : ℝ → PhaseSpace} {I : Set ℝ} {t₀ t₂ : ℝ}
    (hc : IsKhOrbitOn c I) (hI : I.OrdConnected) (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0)
    (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) (ht₀ : t₀ ∈ I) (ht₂ : t₂ ∈ I) (ht : t₀ < t₂)
    (hz₀ : (c t₀).1 2 = 0) (hz₂ : (c t₂).1 2 = 0) (hpu : coordPu (c t₀) = coordPu (c t₂))
    (hJ : dilMom (c t₀) = 0) : coordS (c t₂) = coordS (c t₀) :=
  (nonneg_dilMom_cases hc hI hH hoff ht₀ ht₂ ht hz₀ hz₂ hpu (le_of_eq hJ.symm)).1 hJ

/-- Negative dilational momentum $J < 0$ implies a strictly decreasing logarithmic Korányi radius
$s(t_2) < s(t_0)$ across a zero-energy interval between $z = 0$ crossings with equal $p_u$. -/
theorem coordS_sub_neg_of_dilMom_neg {c : ℝ → PhaseSpace} {I : Set ℝ} {t₀ t₂ : ℝ}
    (hc : IsKhOrbitOn c I) (hI : I.OrdConnected) (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0)
    (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) (ht₀ : t₀ ∈ I) (ht₂ : t₂ ∈ I) (ht : t₀ < t₂)
    (hz₀ : (c t₀).1 2 = 0) (hz₂ : (c t₂).1 2 = 0) (hpu : coordPu (c t₀) = coordPu (c t₂))
    (hJ : dilMom (c t₀) < 0) : coordS (c t₂) < coordS (c t₀) := by
  let I_rev : Set ℝ := {t | t₀ + t₂ - t ∈ I}
  let c_rev : ℝ → PhaseSpace := fun t ↦ timeReversalReflection (c (t₀ + t₂ - t))
  have hI_rev : I_rev.OrdConnected :=
    ⟨fun a ha b hb x hx ↦ hI.out hb ha ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩
  have hc_rev : IsKhOrbitOn c_rev I_rev := hc.timeReversal (t₀ + t₂) fun _ hmem ↦ hmem
  have ht₀_rev : t₀ ∈ I_rev := by change t₀ + t₂ - t₀ ∈ I; ring_nf; exact ht₂
  have ht₂_rev : t₂ ∈ I_rev := by change t₀ + t₂ - t₂ ∈ I; ring_nf; exact ht₀
  have hc_rev_t₀ : c_rev t₀ = timeReversalReflection (c t₂) := by
    dsimp only [c_rev]; congr 2; ring
  have hc_rev_t₂ : c_rev t₂ = timeReversalReflection (c t₀) := by
    dsimp only [c_rev]; congr 2; ring
  have hJ_rev : 0 < dilMom (c_rev t₀) := by
    rw [hc_rev_t₀, dilMom_timeReversalReflection, ← dilMom_eq_of_zero_energy hc hI hH ht₀ ht₂]
    linarith
  have hs := coordS_sub_pos_of_dilMom_pos hc_rev hI_rev (fun t htI ↦ by simp [c_rev, hH _ htI])
    (fun t htI ↦ by simp [c_rev, hoff _ htI]) ht₀_rev ht₂_rev ht
    (by rw [hc_rev_t₀]; simp [hz₂]) (by rw [hc_rev_t₂]; simp [hz₀])
    (by rw [hc_rev_t₀, hc_rev_t₂]; simp [hpu.symm]) hJ_rev
  simpa [hc_rev_t₀, hc_rev_t₂] using hs

/-- Equivalence between $J < 0$ and $s(t_2) < s(t_0)$. -/
theorem dilMom_neg_iff_coordS_gt {c : ℝ → PhaseSpace} {I : Set ℝ} {t₀ t₂ : ℝ}
    (hc : IsKhOrbitOn c I) (hI : I.OrdConnected) (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0)
    (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) (ht₀ : t₀ ∈ I) (ht₂ : t₂ ∈ I) (ht : t₀ < t₂)
    (hz₀ : (c t₀).1 2 = 0) (hz₂ : (c t₂).1 2 = 0) (hpu : coordPu (c t₀) = coordPu (c t₂)) :
    dilMom (c t₀) < 0 ↔ coordS (c t₂) < coordS (c t₀) := by
  refine ⟨coordS_sub_neg_of_dilMom_neg hc hI hH hoff ht₀ ht₂ ht hz₀ hz₂ hpu, fun hs ↦ ?_⟩
  rcases lt_trichotomy (dilMom (c t₀)) 0 with hneg | hzero | hpos
  · exact hneg
  · linarith [coordS_sub_eq_zero_of_dilMom_eq_zero hc hI hH hoff ht₀ ht₂ ht hz₀ hz₂ hpu hzero]
  · linarith [coordS_sub_pos_of_dilMom_pos hc hI hH hoff ht₀ ht₂ ht hz₀ hz₂ hpu hpos]

/-- Equivalence between $J > 0$ and $s(t_0) < s(t_2)$. -/
theorem dilMom_pos_iff_coordS_lt {c : ℝ → PhaseSpace} {I : Set ℝ} {t₀ t₂ : ℝ}
    (hc : IsKhOrbitOn c I) (hI : I.OrdConnected) (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0)
    (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) (ht₀ : t₀ ∈ I) (ht₂ : t₂ ∈ I) (ht : t₀ < t₂)
    (hz₀ : (c t₀).1 2 = 0) (hz₂ : (c t₂).1 2 = 0) (hpu : coordPu (c t₀) = coordPu (c t₂)) :
    0 < dilMom (c t₀) ↔ coordS (c t₀) < coordS (c t₂) := by
  refine ⟨coordS_sub_pos_of_dilMom_pos hc hI hH hoff ht₀ ht₂ ht hz₀ hz₂ hpu, fun hs ↦ ?_⟩
  rcases lt_trichotomy (dilMom (c t₀)) 0 with hneg | hzero | hpos
  · linarith [coordS_sub_neg_of_dilMom_neg hc hI hH hoff ht₀ ht₂ ht hz₀ hz₂ hpu hneg]
  · linarith [coordS_sub_eq_zero_of_dilMom_eq_zero hc hI hH hoff ht₀ ht₂ ht hz₀ hz₂ hpu hzero]
  · exact hpos

/-- Equivalence between $J = 0$ and $s(t_2) = s(t_0)$. -/
theorem dilMom_eq_zero_iff_coordS_eq {c : ℝ → PhaseSpace} {I : Set ℝ} {t₀ t₂ : ℝ}
    (hc : IsKhOrbitOn c I) (hI : I.OrdConnected) (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0)
    (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) (ht₀ : t₀ ∈ I) (ht₂ : t₂ ∈ I) (ht : t₀ < t₂)
    (hz₀ : (c t₀).1 2 = 0) (hz₂ : (c t₂).1 2 = 0) (hpu : coordPu (c t₀) = coordPu (c t₂)) :
    dilMom (c t₀) = 0 ↔ coordS (c t₂) = coordS (c t₀) := by
  refine ⟨coordS_sub_eq_zero_of_dilMom_eq_zero hc hI hH hoff ht₀ ht₂ ht hz₀ hz₂ hpu, fun hs ↦ ?_⟩
  rcases lt_trichotomy (dilMom (c t₀)) 0 with hneg | hzero | hpos
  · linarith [coordS_sub_neg_of_dilMom_neg hc hI hH hoff ht₀ ht₂ ht hz₀ hz₂ hpu hneg]
  · exact hzero
  · linarith [coordS_sub_pos_of_dilMom_pos hc hI hH hoff ht₀ ht₂ ht hz₀ hz₂ hpu hpos]

/-- **Dilation factor sign equivalence ($J < 0 \iff \lambda < 1$)**: negative dilational momentum
is equivalent to $\exp(s(t_2) - s(t_0)) < 1$. -/
theorem dilMom_neg_iff_exp_coordS_lt_one {c : ℝ → PhaseSpace} {I : Set ℝ} {t₀ t₂ : ℝ}
    (hc : IsKhOrbitOn c I) (hI : I.OrdConnected) (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0)
    (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) (ht₀ : t₀ ∈ I) (ht₂ : t₂ ∈ I) (ht : t₀ < t₂)
    (hz₀ : (c t₀).1 2 = 0) (hz₂ : (c t₂).1 2 = 0) (hpu : coordPu (c t₀) = coordPu (c t₂)) :
    dilMom (c t₀) < 0 ↔ Real.exp (coordS (c t₂) - coordS (c t₀)) < 1 := by
  rw [Real.exp_lt_one_iff, sub_neg, dilMom_neg_iff_coordS_gt hc hI hH hoff ht₀ ht₂ ht hz₀ hz₂ hpu]

/-- **Dilation factor sign equivalence ($J > 0 \iff \lambda > 1$)**: positive dilational momentum
is equivalent to $1 < \exp(s(t_2) - s(t_0))$. -/
theorem dilMom_pos_iff_one_lt_exp_coordS {c : ℝ → PhaseSpace} {I : Set ℝ} {t₀ t₂ : ℝ}
    (hc : IsKhOrbitOn c I) (hI : I.OrdConnected) (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0)
    (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) (ht₀ : t₀ ∈ I) (ht₂ : t₂ ∈ I) (ht : t₀ < t₂)
    (hz₀ : (c t₀).1 2 = 0) (hz₂ : (c t₂).1 2 = 0) (hpu : coordPu (c t₀) = coordPu (c t₂)) :
    0 < dilMom (c t₀) ↔ 1 < Real.exp (coordS (c t₂) - coordS (c t₀)) := by
  rw [Real.one_lt_exp_iff, sub_pos, dilMom_pos_iff_coordS_lt hc hI hH hoff ht₀ ht₂ ht hz₀ hz₂ hpu]

/-- **Dilation factor sign equivalence ($J = 0 \iff \lambda = 1$)**: zero dilational momentum is
equivalent to $\exp(s(t_2) - s(t_0)) = 1$. -/
theorem dilMom_eq_zero_iff_exp_coordS_eq_one {c : ℝ → PhaseSpace} {I : Set ℝ} {t₀ t₂ : ℝ}
    (hc : IsKhOrbitOn c I) (hI : I.OrdConnected) (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0)
    (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain) (ht₀ : t₀ ∈ I) (ht₂ : t₂ ∈ I) (ht : t₀ < t₂)
    (hz₀ : (c t₀).1 2 = 0) (hz₂ : (c t₂).1 2 = 0) (hpu : coordPu (c t₀) = coordPu (c t₂)) :
    dilMom (c t₀) = 0 ↔ Real.exp (coordS (c t₂) - coordS (c t₀)) = 1 := by
  rw [Real.exp_eq_one_iff, sub_eq_zero,
    dilMom_eq_zero_iff_coordS_eq hc hI hH hoff ht₀ ht₂ ht hz₀ hz₂ hpu]

end Papers.arxiv_1912_12375

end

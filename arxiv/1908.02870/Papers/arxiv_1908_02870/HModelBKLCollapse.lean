module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naghmeh Akhavan and James A. Yorke,
   "Population collapse in Elite-dominated societies: A differential equations model without
   differential equations", arXiv:1908.02870v1 (submitted 2019-08-07),
   https://arxiv.org/abs/1908.02870v1.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_1908_02870.LyapunovBKL
public import Papers.arxiv_1908_02870.Models

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_1908_02870.HStarCollapse
import TauCeti.Analysis.ODE.Gronwall

/-!
# Section 7 BKL Proof of H-Model Population Collapse

This module formalizes Section 7 of Naghmeh Akhavan and James A. Yorke,
*Population collapse in Elite-dominated societies: A differential equations model without
differential equations* (`arXiv:1908.02870v1`, `main.tex`),
proving population collapse for H-model trajectories (Theorem 2) via the generalized
Barbashin–Krasovskii–LaSalle theorem (`bkl_tendsto_infDist_compl`) on $\Omega_F = [0, \infty)^3$
and the flow-invariant Lyapunov domain $\Omega_{\mathbf{V}} = \{B \ge 0, C > 0, E > 0\}$
(repairing the source's choice $\Omega_{\mathbf{V}} = \{E > 0\}$; see `README.md`
`## Formalization Notes` and `ErrataAndDiscussion.lean`).

## Main declarations

* `Papers.arxiv_1908_02870.tendsto_zero_of_isHTrajectory_via_bkl`: Section 7 BKL proof of
  $C(t) \to 0$ and $E(t) \to 0$ for H trajectories under $R_C \le R_E$ on $\Omega$.

## Source correspondence

* Section 7, Theorem 2 (`lines 712–756`):
  `tendsto_zero_of_isHTrajectory_via_bkl`.

## Formalization Notes

See `README.md` (`## Formalization Notes`) and `ErrataAndDiscussion.lean` for a compiling
counterexample on $\Omega_{\mathbf{V}} = \{E > 0\}$ (`section7_bkl_domain_counterexample`).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_1908_02870

section HModelBKLCollapse

/-- **Section 7 BKL proof of population collapse for H models** (Section 7 / Theorem 2, repaired):
when $R_C \le R_E$ everywhere on $\Omega$ (`hR_le`), applying the generalized BKL theorem
(`bkl_tendsto_infDist_compl`) on $\Omega_F = [0, \infty)^3$ and the invariant subset
$\Omega_{\mathbf{V}} = \{B \ge 0, C > 0, E > 0\}$ (repairing the source's singular choice
$\Omega_{\mathbf{V}} = \{E > 0\}$) with Lyapunov function $\mathbf{V}(B, C, E) = C/E$ yields
$C(t) \to 0$ and $E(t) \to 0$ as $t \to \infty$. -/
theorem tendsto_zero_of_isHTrajectory_via_bkl {R_B R_C R_E : ℝ × ℝ × ℝ → ℝ} {B C E : ℝ → ℝ}
    (h : IsHTrajectory R_B R_C R_E B C E)
    (hR_le : ∀ p ∈ omega3, R_C p ≤ R_E p) :
    Tendsto C atTop (𝓝 0) ∧ Tendsto E atTop (𝓝 0) := by
  have h1 := h.isH1
  have h2 := h.isH2
  have h3 := h.isH3
  have hb := h.isHB
  have hz := h.isHZ
  have htraj := h1.isTrajectory
  have hsol := h1.solvesGModel
  let E3 := EuclideanSpace ℝ (Fin 3)
  let e0 : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let e1 : E3 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  let e2 : E3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let p0 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let p1 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let p2 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  let toProd : E3 → ℝ × ℝ × ℝ := fun x ↦ (p0 x, p1 x, p2 x)
  let Ω_F : Set E3 := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2}
  let Ω_V : Set E3 := {x | 0 ≤ x 0 ∧ 0 < x 1 ∧ 0 < x 2}
  let F : E3 → E3 := fun x ↦
    (p0 x * R_B (toProd x)) • e0 + (p1 x * R_C (toProd x)) • e1 +
      (p2 x * R_E (toProd x)) • e2
  let V : E3 → ℝ := fun x ↦ p1 x / p2 x
  let gradV : E3 → E3 := fun x ↦ (p2 x)⁻¹ • e1 + (-p1 x / (p2 x) ^ 2) • e2
  let X : ℝ → E3 := fun t ↦ B t • e0 + C t • e1 + E t • e2
  have htoProd_mem : ∀ {x : E3}, x ∈ Ω_F → toProd x ∈ omega3 := fun hx ↦
    mem_omega3_iff.mpr hx
  have htoProd_cont : Continuous toProd :=
    p0.continuous.prodMk (p1.continuous.prodMk p2.continuous)
  have hF0 : ∀ x : E3, F x 0 = x 0 * R_B (toProd x) := fun x ↦ by
    dsimp [F]
    rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, show p0 x = x 0 from rfl]
    simp [e0, e1, e2]
  have hF1 : ∀ x : E3, F x 1 = x 1 * R_C (toProd x) := fun x ↦ by
    dsimp [F]
    rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, show p1 x = x 1 from rfl]
    simp [e0, e1, e2]
  have hF2 : ∀ x : E3, F x 2 = x 2 * R_E (toProd x) := fun x ↦ by
    dsimp [F]
    rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, show p2 x = x 2 from rfl]
    simp [e0, e1, e2]
  have hX_coords : ∀ t : ℝ, X t 0 = B t ∧ X t 1 = C t ∧ X t 2 = E t := fun t ↦ by
    refine ⟨?_, ?_, ?_⟩ <;>
    · dsimp [X]
      rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
      simp [e0, e1, e2]
  have hΩF_closed : IsClosed Ω_F :=
    (isClosed_le continuous_const p0.continuous).inter
      ((isClosed_le continuous_const p1.continuous).inter
        (isClosed_le continuous_const p2.continuous))
  have hF : ContDiffOn ℝ 1 F Ω_F := by
    have htoProd_cd : ContDiff ℝ 1 toProd :=
      p0.contDiff.prodMk (p1.contDiff.prodMk p2.contDiff)
    have hRB_cd : ContDiffOn ℝ 1 (fun x ↦ R_B (toProd x)) Ω_F :=
      h1.contDiffOn_rB.comp htoProd_cd.contDiffOn (fun _ hx ↦ htoProd_mem hx)
    have hRC_cd : ContDiffOn ℝ 1 (fun x ↦ R_C (toProd x)) Ω_F :=
      h1.contDiffOn_rC.comp htoProd_cd.contDiffOn (fun _ hx ↦ htoProd_mem hx)
    have hRE_cd : ContDiffOn ℝ 1 (fun x ↦ R_E (toProd x)) Ω_F :=
      h1.contDiffOn_rE.comp htoProd_cd.contDiffOn (fun _ hx ↦ htoProd_mem hx)
    exact (((p0.contDiff.contDiffOn.mul hRB_cd).smul contDiffOn_const).add
      ((p1.contDiff.contDiffOn.mul hRC_cd).smul contDiffOn_const)).add
      ((p2.contDiff.contDiffOn.mul hRE_cd).smul contDiffOn_const)
  have hΩV_inv : IsFlowInvariant F Ω_F Ω_V := by
    rw [isFlowInvariant_def]
    refine ⟨fun _ hx ↦ ⟨hx.1, hx.2.1.le, hx.2.2.le⟩, fun Y hY hY0 t ↦ ?_⟩
    let a : ℝ := min 0 t
    let b : ℝ := max 0 t
    have ha0 : a ≤ 0 := min_le_left 0 t
    have h0b : 0 ≤ b := le_max_left 0 t
    have hat : a ≤ t := min_le_right 0 t
    have htb : t ≤ b := le_max_right 0 t
    have hY_cont : Continuous Y :=
      continuous_iff_continuousAt.mpr fun s ↦ (hY s).2.continuousAt
    have hC_deriv : ∀ s : ℝ, HasDerivAt (fun r ↦ Y r 1) (Y s 1 * R_C (toProd (Y s))) s :=
      fun s ↦ by
        have hcomp := p1.hasFDerivAt.comp_hasDerivAt s (hY s).2
        exact hcomp.congr_deriv (hF1 (Y s))
    have hE_deriv : ∀ s : ℝ, HasDerivAt (fun r ↦ Y r 2) (Y s 2 * R_E (toProd (Y s))) s :=
      fun s ↦ by
        have hcomp := p2.hasFDerivAt.comp_hasDerivAt s (hY s).2
        exact hcomp.congr_deriv (hF2 (Y s))
    have hRC_cont : Continuous (fun s ↦ R_C (toProd (Y s))) :=
      continuousOn_univ.mp (h1.contDiffOn_rC.continuousOn.comp
        (htoProd_cont.comp hY_cont).continuousOn fun r _ ↦ htoProd_mem (hY r).1)
    have hRE_cont : Continuous (fun s ↦ R_E (toProd (Y s))) :=
      continuousOn_univ.mp (h1.contDiffOn_rE.continuousOn.comp
        (htoProd_cont.comp hY_cont).continuousOn fun r _ ↦ htoProd_mem (hY r).1)
    obtain ⟨KC, hKC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hRC_cont.continuousOn (s := Icc a b))
    obtain ⟨KE, hKE⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hRE_cont.continuousOn (s := Icc a b))
    have hC_pos : 0 < Y t 1 := by
      rcases (hY t).1.2.1.eq_or_lt with h0 | hpos
      · have hbdC : ∀ x ∈ Icc a b,
            ‖Y x 1 * R_C (toProd (Y x))‖ ≤ max KC 0 * ‖Y x 1‖ := fun x hx ↦ by
          have hle : |R_C (toProd (Y x))| ≤ KC := by
            simpa only [Real.norm_eq_abs] using hKC x hx
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hle.trans (le_max_left _ _)) (abs_nonneg _)
        have hall := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
          (f := fun r ↦ Y r 1) (f' := fun r ↦ Y r 1 * R_C (toProd (Y r))) (K := max KC 0)
          (fun x _ ↦ (hC_deriv x).hasDerivWithinAt) hbdC ⟨hat, htb⟩ h0.symm
        linarith [hY0.2.1, hall 0 ⟨ha0, h0b⟩]
      · exact hpos
    have hE_pos : 0 < Y t 2 := by
      rcases (hY t).1.2.2.eq_or_lt with h0 | hpos
      · have hbdE : ∀ x ∈ Icc a b,
            ‖Y x 2 * R_E (toProd (Y x))‖ ≤ max KE 0 * ‖Y x 2‖ := fun x hx ↦ by
          have hle : |R_E (toProd (Y x))| ≤ KE := by
            simpa only [Real.norm_eq_abs] using hKE x hx
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hle.trans (le_max_left _ _)) (abs_nonneg _)
        have hall := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
          (f := fun r ↦ Y r 2) (f' := fun r ↦ Y r 2 * R_E (toProd (Y r))) (K := max KE 0)
          (fun x _ ↦ (hE_deriv x).hasDerivWithinAt) hbdE ⟨hat, htb⟩ h0.symm
        linarith [hY0.2.2, hall 0 ⟨ha0, h0b⟩]
      · exact hpos
    exact ⟨(hY t).1.1, hC_pos, hE_pos⟩
  have hV_cont : ContinuousOn V Ω_V :=
    p1.continuous.continuousOn.div p2.continuous.continuousOn (fun _ hx ↦ hx.2.2.ne')
  have hV_grad : ∀ x ∈ Ω_V, HasFDerivWithinAt V (innerSL ℝ (gradV x)) Ω_V x := fun x hx ↦ by
    have hp1_ev : p1 = fun z : E3 ↦ z 1 := rfl
    have hp2_ev : p2 = fun z : E3 ↦ z 2 := rfl
    have hinv : HasFDerivAt (fun z : E3 ↦ (p2 z)⁻¹) (-(x 2 ^ 2)⁻¹ • p2) x :=
      (hasDerivAt_inv hx.2.2.ne').comp_hasFDerivAt x p2.hasFDerivAt
    have hmul := p1.hasFDerivAt.mul hinv
    have hV_eq : V = ⇑p1 * fun z : E3 ↦ (p2 z)⁻¹ := funext fun z ↦ div_eq_mul_inv (p1 z) (p2 z)
    rw [← hV_eq] at hmul
    have heq : x 1 • (-(x 2 ^ 2)⁻¹ • p2) + (x 2)⁻¹ • p1 = innerSL ℝ (gradV x) := by
      ext y
      rw [add_apply, smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, innerSL_apply_apply]
      dsimp [gradV, e1, e2]
      rw [inner_add_left, inner_smul_left, inner_smul_left,
        EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
      simp only [RCLike.conj_to_real, hp1_ev, hp2_ev]
      field_simp [hx.2.2.ne']
      ring
    exact (hmul.congr_fderiv heq).hasFDerivWithinAt
  have hV_dot : ∀ x ∈ Ω_V, inner ℝ (gradV x) (F x) ≤ 0 := fun x hx ↦ by
    have heq : inner ℝ (gradV x) (F x) =
        (R_C (toProd x) - R_E (toProd x)) * (x 1 / x 2) := by
      dsimp [gradV, e1, e2]
      rw [inner_add_left, inner_smul_left, inner_smul_left,
        EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
        hF1 x, hF2 x]
      simp only [RCLike.conj_to_real]
      have hp1 : p1 x = x 1 := rfl
      have hp2 : p2 x = x 2 := rfl
      rw [hp1, hp2]
      field_simp [hx.2.2.ne']
      ring
    rw [heq]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hR_le (toProd x) (mem_omega3_iff.mpr ⟨hx.1, hx.2.1.le, hx.2.2.le⟩)))
      (div_pos hx.2.1 hx.2.2).le
  have hX_mem : ∀ t ≥ 0, X t ∈ Ω_V := fun t ht ↦ by
    have hc := hX_coords t
    have hp := htraj.pos ht
    exact ⟨hc.1 ▸ hp.1.le, hc.2.1 ▸ hp.2.1, hc.2.2 ▸ hp.2.2⟩
  have hX_deriv : ∀ t ≥ 0, HasDerivWithinAt X (F (X t)) (Ici 0) t := fun t ht ↦ by
    have hc := hX_coords t
    have hs := hsol t ht
    have hd := (((htraj.hasDerivWithinAt_B ht).smul_const e0).fun_add
      ((htraj.hasDerivWithinAt_C ht).smul_const e1)).fun_add
      ((htraj.hasDerivWithinAt_E ht).smul_const e2)
    have htoProd : toProd (X t) = (B t, C t, E t) := by
      dsimp only [toProd]
      rw [show p0 (X t) = X t 0 from rfl, show p1 (X t) = X t 1 from rfl,
        show p2 (X t) = X t 2 from rfl, hc.1, hc.2.1, hc.2.2]
    have hFX : F (X t) =
        derivWithin B (Ici 0) t • e0 + derivWithin C (Ici 0) t • e1 +
          derivWithin E (Ici 0) t • e2 := by
      apply PiLp.ext
      intro i
      fin_cases i
      · change F (X t) 0 = (derivWithin B (Ici 0) t • e0 + derivWithin C (Ici 0) t • e1 +
          derivWithin E (Ici 0) t • e2) 0
        rw [hF0 (X t), hc.1, htoProd, hs.1, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply,
          PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        simp [e0, e1, e2]
      · change F (X t) 1 = (derivWithin B (Ici 0) t • e0 + derivWithin C (Ici 0) t • e1 +
          derivWithin E (Ici 0) t • e2) 1
        rw [hF1 (X t), hc.2.1, htoProd, hs.2.1, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply,
          PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        simp [e0, e1, e2]
      · change F (X t) 2 = (derivWithin B (Ici 0) t • e0 + derivWithin C (Ici 0) t • e1 +
          derivWithin E (Ici 0) t • e2) 2
        rw [hF2 (X t), hc.2.2, htoProd, hs.2.2, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply,
          PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        simp [e0, e1, e2]
    exact hFX ▸ hd
  have hX_bdd : Bornology.IsBounded (X '' Ici 0) := by
    obtain ⟨M, hM⟩ := hb
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨3 * max M 0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hm := hM t ht
    have hnorm_single : ∀ i : Fin 3, ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := fun i ↦ by
      have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2]
        fin_cases i <;> simp [PiLp.single_apply]
      nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))]
    have he0 : ‖e0‖ = 1 := hnorm_single 0
    have he1 : ‖e1‖ = 1 := hnorm_single 1
    have he2 : ‖e2‖ = 1 := hnorm_single 2
    calc ‖X t‖ ≤ ‖B t • e0 + C t • e1‖ + ‖E t • e2‖ := norm_add_le _ _
      _ ≤ (‖B t • e0‖ + ‖C t • e1‖) + ‖E t • e2‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = |B t| + |C t| + |E t| := by
          simp only [norm_smul, Real.norm_eq_abs, he0, he1, he2, mul_one]
      _ ≤ M + M + M := by linarith
      _ ≤ 3 * max M 0 := by linarith [le_max_left M 0]
  have hno_D : ¬ ∃ Y : ℝ → E3, IsDoublyBounded Y ∧
      (∀ t : ℝ, Y t ∈ Ω_F ∧ HasDerivAt Y (F (Y t)) t) ∧
      ∀ t : ℝ, Y t ∈ lyapunovZeroSet Ω_V gradV F := by
    rintro ⟨Y, ⟨β, hβ, hYbdd⟩, hY_sol, hY_D⟩
    have hC_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ Y s 1) (Y t 1 * R_C (toProd (Y t))) t :=
      fun t ↦ by
        have hcomp := p1.hasFDerivAt.comp_hasDerivAt t (hY_sol t).2
        exact hcomp.congr_deriv (hF1 (Y t))
    have hRC_eq_RE : ∀ t : ℝ, R_C (toProd (Y t)) = R_E (toProd (Y t)) := fun t ↦ by
      have hD := mem_lyapunovZeroSet_iff.mp (hY_D t)
      have hinner : inner ℝ (gradV (Y t)) (F (Y t)) =
          (R_C (toProd (Y t)) - R_E (toProd (Y t))) * (Y t 1 / Y t 2) := by
        dsimp [gradV, e1, e2]
        rw [inner_add_left, inner_smul_left, inner_smul_left,
          EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
          hF1 (Y t), hF2 (Y t)]
        simp only [RCLike.conj_to_real]
        have hp1' : p1 (Y t) = Y t 1 := rfl
        have hp2' : p2 (Y t) = Y t 2 := rfl
        rw [hp1', hp2']
        field_simp [hD.1.2.2.ne']
        ring
      have h0 : (R_C (toProd (Y t)) - R_E (toProd (Y t))) * (Y t 1 / Y t 2) = 0 :=
        hinner ▸ hD.2
      have hpos_rat : 0 < Y t 1 / Y t 2 := div_pos hD.1.2.1 hD.1.2.2
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hpos_rat.ne')
    have hRC_ne : ∀ t : ℝ, R_C (toProd (Y t)) ≠ 0 := fun t h0 ↦ by
      have hre := h2 (toProd (Y t)) (htoProd_mem (hY_sol t).1) h0
      linarith [hRC_eq_RE t]
    have hY_cont : Continuous Y :=
      continuous_iff_continuousAt.mpr fun t ↦ (hY_sol t).2.continuousAt
    have hRC_cont : Continuous (fun t ↦ R_C (toProd (Y t))) :=
      continuousOn_univ.mp (h1.contDiffOn_rC.continuousOn.comp
        (htoProd_cont.comp hY_cont).continuousOn fun s _ ↦ htoProd_mem (hY_sol s).1)
    have hno_root : ∀ a b : ℝ, ¬ (R_C (toProd (Y a)) ≤ 0 ∧ 0 ≤ R_C (toProd (Y b))) := by
      intro a b ⟨ha, hb'⟩
      obtain ⟨c, -, hc⟩ := isPreconnected_univ.intermediate_value (mem_univ a) (mem_univ b)
        hRC_cont.continuousOn ⟨ha, hb'⟩
      exact hRC_ne c hc
    have hK_comp : IsCompact (closedBall (0 : E3) β) := isCompact_closedBall 0 β
    have hY_mem_ball : ∀ t : ℝ, Y t ∈ closedBall (0 : E3) β := fun t ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hYbdd t
    have hRC_limit_zero : ∀ s : ℕ → ℝ,
        (∀ k, Y (s k) 1 ≥ Y 0 1) →
        Tendsto (fun k ↦ Y (s k) 1 * R_C (toProd (Y (s k)))) atTop (𝓝 0) → False := by
      intro s hs_ge hs_lim
      obtain ⟨Z0, hZ0_ball, φ, hφ, hZ0_lim⟩ :=
        hK_comp.tendsto_subseq (fun k ↦ hY_mem_ball (s k))
      have hZ0_mem : Z0 ∈ Ω_F :=
        hΩF_closed.mem_of_tendsto hZ0_lim (Eventually.of_forall fun j ↦ (hY_sol (s (φ j))).1)
      have hRC_lim : Tendsto (fun j ↦ R_C (toProd (Y (s (φ j))))) atTop (𝓝 (R_C (toProd Z0))) :=
        ((h1.contDiffOn_rC.continuousOn.comp htoProd_cont.continuousOn
          fun _ hx ↦ htoProd_mem hx).continuousWithinAt hZ0_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hZ0_lim
            (Eventually.of_forall fun j ↦ (hY_sol (s (φ j))).1))
      have hRE_lim : Tendsto (fun j ↦ R_E (toProd (Y (s (φ j))))) atTop (𝓝 (R_E (toProd Z0))) :=
        ((h1.contDiffOn_rE.continuousOn.comp htoProd_cont.continuousOn
          fun _ hx ↦ htoProd_mem hx).continuousWithinAt hZ0_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hZ0_lim
            (Eventually.of_forall fun j ↦ (hY_sol (s (φ j))).1))
      have hY0D := mem_lyapunovZeroSet_iff.mp (hY_D 0)
      have hRC_ge0 : ∀ j, Y 0 1 * |R_C (toProd (Y (s (φ j))))| ≤
          |Y (s (φ j)) 1 * R_C (toProd (Y (s (φ j))))| := fun j ↦ by
        rw [abs_mul, abs_of_pos (hY0D.1.2.1.trans_le (hs_ge (φ j)))]
        exact mul_le_mul_of_nonneg_right (hs_ge (φ j)) (abs_nonneg _)
      have habs_lim : Tendsto (fun j ↦ |Y (s (φ j)) 1 * R_C (toProd (Y (s (φ j))))|)
          atTop (𝓝 0) := by
        simpa only [abs_zero, Function.comp_def] using (continuous_abs.continuousAt.tendsto.comp
          (hs_lim.comp hφ.tendsto_atTop))
      have hRC_abs_lim : Tendsto (fun j ↦ |R_C (toProd (Y (s (φ j))))|) atTop
          (𝓝 |R_C (toProd Z0)|) :=
        continuous_abs.continuousAt.tendsto.comp hRC_lim
      have hRC_zero : R_C (toProd Z0) = 0 := by
        have hY01_pos := hY0D.1.2.1
        have hle : Y 0 1 * |R_C (toProd Z0)| ≤ 0 :=
          le_of_tendsto_of_tendsto' (hRC_abs_lim.const_mul (Y 0 1)) habs_lim hRC_ge0
        have hnonpos : |R_C (toProd Z0)| ≤ 0 := by
          by_contra hgt
          linarith [mul_pos hY01_pos (not_le.mp hgt)]
        exact abs_nonpos_iff.mp hnonpos
      have hRE_zero : R_E (toProd Z0) = 0 := by
        have hdiff_lim :
            Tendsto (fun j ↦ R_E (toProd (Y (s (φ j)))) - R_C (toProd (Y (s (φ j))))) atTop
              (𝓝 (R_E (toProd Z0) - R_C (toProd Z0))) :=
          hRE_lim.sub hRC_lim
        have heq0 : (fun j ↦ R_E (toProd (Y (s (φ j)))) - R_C (toProd (Y (s (φ j))))) =
            fun _ ↦ 0 := funext fun j ↦ by rw [hRC_eq_RE (s (φ j)), sub_self]
        rw [heq0] at hdiff_lim
        have hz_diff := tendsto_nhds_unique hdiff_lim tendsto_const_nhds
        linarith
      linarith [h2 (toProd Z0) (htoProd_mem hZ0_mem) hRC_zero]
    rcases lt_or_gt_of_ne (hRC_ne 0) with hneg0 | hpos0
    · have hneg_all : ∀ t : ℝ, R_C (toProd (Y t)) < 0 := fun t ↦ by
        by_contra hnot
        exact hno_root 0 t ⟨hneg0.le, not_lt.mp hnot⟩
      have hantiY : Antitone (fun t : ℝ ↦ Y t 1) :=
        antitone_of_hasDerivAt_nonpos (fun t ↦ hC_deriv t) fun t ↦
          mul_nonpos_of_nonneg_of_nonpos
            (mem_lyapunovZeroSet_iff.mp (hY_D t)).1.2.1.le (hneg_all t).le
      have hmvt : ∀ k : ℕ, ∃ s ∈ Ioo (-(k + 1 : ℝ)) (-k : ℝ),
          Y s 1 * R_C (toProd (Y s)) = Y (-k : ℝ) 1 - Y (-(k + 1 : ℝ)) 1 := fun k ↦ by
        have hlt : -(k + 1 : ℝ) < (-k : ℝ) := by linarith
        obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope (fun r ↦ Y r 1)
          (fun r ↦ Y r 1 * R_C (toProd (Y r))) hlt
          (fun r _ ↦ (hC_deriv r).continuousAt.continuousWithinAt)
          (fun r _ ↦ hC_deriv r)
        have hden : (-k : ℝ) - -(k + 1 : ℝ) = 1 := by ring
        rw [hden, div_one] at hslope
        exact ⟨s, hs, hslope⟩
      choose s hs_mem hs_eq using hmvt
      have hseq_mono : Monotone (fun k : ℕ ↦ Y (-k : ℝ) 1) := fun a b hab ↦
        hantiY (by linarith [show (a : ℝ) ≤ b from Nat.cast_le.mpr hab])
      have hseq_bdd : BddAbove (range fun k : ℕ ↦ Y (-k : ℝ) 1) := by
        refine ⟨β, ?_⟩
        rintro _ ⟨k, rfl⟩
        exact (le_abs_self _).trans ((PiLp.norm_apply_le (Y (-k : ℝ)) 1).trans (hYbdd (-k : ℝ)))
      have hlim_seq := tendsto_atTop_ciSup hseq_mono hseq_bdd
      have hdiff_lim : Tendsto (fun k : ℕ ↦ Y (-k : ℝ) 1 - Y (-(k + 1 : ℝ)) 1) atTop (𝓝 0) := by
        have hsub := hlim_seq.sub (hlim_seq.comp (tendsto_add_atTop_nat 1))
        simpa only [sub_self, Function.comp_def, Nat.cast_add, Nat.cast_one, neg_add] using hsub
      exact hRC_limit_zero s (fun k ↦ hantiY (by linarith [(hs_mem k).2] : s k ≤ 0))
        (hdiff_lim.congr fun k ↦ (hs_eq k).symm)
    · have hpos_all : ∀ t : ℝ, 0 < R_C (toProd (Y t)) := fun t ↦ by
        by_contra hnot
        exact hno_root t 0 ⟨not_lt.mp hnot, hpos0.le⟩
      have hmonoY : Monotone (fun t : ℝ ↦ Y t 1) :=
        monotone_of_hasDerivAt_nonneg (fun t ↦ hC_deriv t) fun t ↦
          mul_nonneg (mem_lyapunovZeroSet_iff.mp (hY_D t)).1.2.1.le (hpos_all t).le
      have hmvt : ∀ k : ℕ, ∃ s ∈ Ioo (k : ℝ) (k + 1 : ℝ),
          Y s 1 * R_C (toProd (Y s)) = Y (k + 1 : ℝ) 1 - Y (k : ℝ) 1 := fun k ↦ by
        have hlt : (k : ℝ) < k + 1 := by linarith
        obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope (fun r ↦ Y r 1)
          (fun r ↦ Y r 1 * R_C (toProd (Y r))) hlt
          (fun r _ ↦ (hC_deriv r).continuousAt.continuousWithinAt)
          (fun r _ ↦ hC_deriv r)
        have hden : (k + 1 : ℝ) - (k : ℝ) = 1 := by ring
        rw [hden, div_one] at hslope
        exact ⟨s, hs, hslope⟩
      choose s hs_mem hs_eq using hmvt
      have hseq_mono : Monotone (fun k : ℕ ↦ Y (k : ℝ) 1) := fun a b hab ↦
        hmonoY (Nat.cast_le.mpr hab)
      have hseq_bdd : BddAbove (range fun k : ℕ ↦ Y (k : ℝ) 1) := by
        refine ⟨β, ?_⟩
        rintro _ ⟨k, rfl⟩
        exact (le_abs_self _).trans ((PiLp.norm_apply_le (Y (k : ℝ)) 1).trans (hYbdd (k : ℝ)))
      have hlim_seq := tendsto_atTop_ciSup hseq_mono hseq_bdd
      have hdiff_lim : Tendsto (fun k : ℕ ↦ Y (k + 1 : ℝ) 1 - Y (k : ℝ) 1) atTop (𝓝 0) := by
        have hsub := (hlim_seq.comp (tendsto_add_atTop_nat 1)).sub hlim_seq
        simpa only [sub_self, Function.comp_def, Nat.cast_add, Nat.cast_one] using hsub
      exact hRC_limit_zero s (fun k ↦ hmonoY (by linarith [(hs_mem k).1] : 0 ≤ s k))
        (hdiff_lim.congr fun k ↦ (hs_eq k).symm)
  obtain ⟨_, _, hdist_zero⟩ := bkl_tendsto_infDist_compl hΩF_closed hF hΩV_inv hV_cont hV_grad
    hV_dot hX_mem hX_deriv hX_bdd hno_D
  have hmin_le : ∀ t ≥ 0, min (C t) (E t) ≤ Metric.infDist (X t) (Ω_F \ Ω_V) := fun t ht ↦ by
    have hne : (Ω_F \ Ω_V).Nonempty :=
      ⟨0, ⟨le_rfl, le_rfl, le_rfl⟩, fun h0 ↦ lt_irrefl 0 h0.2.1⟩
    refine (Metric.le_infDist hne).mpr fun y hy ↦ ?_
    have hc := hX_coords t
    have hy_or : y 1 = 0 ∨ y 2 = 0 := by
      by_contra hnot
      push Not at hnot
      exact hy.2 ⟨hy.1.1, lt_of_le_of_ne hy.1.2.1 (Ne.symm hnot.1),
        lt_of_le_of_ne hy.1.2.2 (Ne.symm hnot.2)⟩
    rcases hy_or with hy1 | hy2
    · calc min (C t) (E t) ≤ C t := min_le_left _ _
        _ = |X t 1 - y 1| := by rw [hc.2.1, hy1, sub_zero, abs_of_pos (htraj.C_pos ht)]
        _ ≤ ‖X t - y‖ := by
            have hle := PiLp.norm_apply_le (X t - y) 1
            rwa [PiLp.sub_apply, Real.norm_eq_abs] at hle
        _ = dist (X t) y := (dist_eq_norm _ _).symm
    · calc min (C t) (E t) ≤ E t := min_le_right _ _
        _ = |X t 2 - y 2| := by rw [hc.2.2, hy2, sub_zero, abs_of_pos (htraj.E_pos ht)]
        _ ≤ ‖X t - y‖ := by
            have hle := PiLp.norm_apply_le (X t - y) 2
            rwa [PiLp.sub_apply, Real.norm_eq_abs] at hle
        _ = dist (X t) y := (dist_eq_norm _ _).symm
  have hmin_lim : Tendsto (fun t ↦ min (C t) (E t)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdist_zero
      (eventually_ge_atTop 0 |>.mono fun t ht ↦
        le_min (htraj.C_pos ht).le (htraj.E_pos ht).le)
      (eventually_ge_atTop 0 |>.mono hmin_le)
  have hC_lim : Tendsto C atTop (𝓝 0) := by
    let K : ℝ := max 1 (C 0 / E 0)
    have hC_le_K : ∀ t ≥ 0, C t ≤ K * min (C t) (E t) := fun t ht ↦ by
      rcases le_total (C t) (E t) with hle | hge
      · rw [min_eq_left hle]
        exact le_mul_of_one_le_left (htraj.C_pos ht).le (le_max_left _ _)
      · rw [min_eq_right hge]
        have hrat := antitoneOn_ratio_of_isH3 htraj h3 le_rfl ht ht
        have hEpos := htraj.E_pos ht
        calc C t = (C t / E t) * E t := by field_simp [hEpos.ne']
          _ ≤ (C 0 / E 0) * E t := mul_le_mul_of_nonneg_right hrat hEpos.le
          _ ≤ K * E t := mul_le_mul_of_nonneg_right (le_max_right _ _) hEpos.le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hmin_lim.const_mul K)
      (eventually_ge_atTop 0 |>.mono fun t ht ↦ (htraj.C_pos ht).le)
      (eventually_ge_atTop 0 |>.mono hC_le_K)
  exact ⟨hC_lim, hz hC_lim⟩

end HModelBKLCollapse

end Papers.arxiv_1908_02870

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

public import Papers.arxiv_1908_02870.DownwardMobility
public import Papers.arxiv_1908_02870.Handy
public import Papers.arxiv_1908_02870.Models

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_1908_02870.HandyBoxBounds
import Papers.arxiv_1908_02870.HandyCollapse
import Papers.arxiv_1908_02870.HandyField

/-!
# Global Existence of HANDY* and HANDY Trajectories and Table 1 Collapse

This module complements Section 5 (`lines 584–587`) and Figure 1 / Table 1
(`lines 123–125`, `171–179`, `913–984`) of Naghmeh Akhavan and James A. Yorke, *Population
collapse in Elite-dominated societies: A differential equations model without differential
equations* (`arXiv:1908.02870v1`, `main.tex`), proving global-in-time
$C^1$ trajectory existence for arbitrary valid initial states and HANDY*/HANDY parameters:

1. **Global $C^1$ existence for HANDY* (`exists_handyStarTrajectory_of_isHandyStarParams`)**:
   for any time-varying parameter tuple satisfying `IsHandyStarParams` and any initial state
   $(B_{Env,0}, B_{Stor,0}, C_0, E_0)$ with $B_{Env,0} \ge 0$, $B_{Stor,0} \ge 0$,
   $C_0 > 0$, $E_0 > 0$, clamping the state to $[0, M]^2 \times [\delta_n, M]^2$ yields
   Picard-Lindelöf solutions via `ODE.nonautFlow` on $[0, n + 1]$ whose barrier bounds keep
   them in the unclamped invariant box
   $\{0 \le B_{Env}, B_{Stor}, B_{Env} + B_{Stor} \le B_4, \delta_n \le C, E \le C_5\}$; gluing
   across $n \in \mathbb{N}$ gives a global $C^1$ HANDY* trajectory on $[0, \infty)$.
2. **Global $C^1$ existence for constant-parameter HANDY
   (`exists_handyTrajectory_of_isHandyParams`)**: immediate specialization via
   `IsHandyStarParams.of_isHandyParams`.
3. **Table 1 collapse witness (`table1HandyCollapse_witness`)**: instantiates the exact Table 1
   parameters and initial state $(B_{Env}(0), B_{Stor}(0), C(0), E(0)) = (300, 0, 1000, 1)$
   (Figure 1, right panels) to exhibit a global $C^1$ HANDY trajectory satisfying `H*` and
   collapsing ($C(t) \to 0, E(t) \to 0$).

## Main declarations

* `Papers.arxiv_1908_02870.exists_handyStarTrajectory_of_isHandyStarParams`.
* `Papers.arxiv_1908_02870.exists_handyTrajectory_of_isHandyParams`.
* `Papers.arxiv_1908_02870.table1HandyCollapse_witness`.

## Source correspondence

* Section 5, Theorem 6 (`lines 584–586`):
  `exists_handyStarTrajectory_of_isHandyStarParams`, `exists_handyTrajectory_of_isHandyParams`.
* Table 1 and Figure 1 (`lines 123–125`, `171–179`, `913–984`):
  `table1HandyCollapse_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_1908_02870

section GlobalExistence

/-- **Global $C^1$ existence for HANDY*** (Section 5, `line 585`): for any time-varying
parameter tuple satisfying `IsHandyStarParams` and any nonnegative initial state with $C_0 > 0$
and $E_0 > 0$, there exists a global $C^1$ HANDY* trajectory on $[0, \infty)$ starting at
$(B_{Env,0}, B_{Stor,0}, C_0, E_0)$. -/
theorem exists_handyStarTrajectory_of_isHandyStarParams
    {lam gam eps rho nu kap : ℝ → ℝ} {sigma xi1 xi2 BEnv₀ BStor₀ C₀ E₀ : ℝ}
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2)
    (hBEnv₀ : 0 ≤ BEnv₀) (hBStor₀ : 0 ≤ BStor₀) (hC₀ : 0 < C₀) (hE₀ : 0 < E₀) :
    ∃ BEnv BStor C E : ℝ → ℝ,
      BEnv 0 = BEnv₀ ∧ BStor 0 = BStor₀ ∧ C 0 = C₀ ∧ E 0 = E₀ ∧
      IsHandyStarTrajectory lam gam eps rho nu kap sigma xi1 xi2 BEnv BStor C E := by
  obtain ⟨M_p, hMp⟩ := hp.bounds
  have hMp0 : 0 ≤ M_p := (abs_nonneg (lam 0)).trans (hMp 0 le_rfl).1
  have hxi_diff : 0 < xi2 - xi1 := sub_pos.mpr (hp.xi1_neg.trans hp.xi2_pos)
  let zeta : ℝ := -xi1 / (xi2 - xi1)
  have hzeta_pos : 0 < zeta := div_pos (neg_pos.mpr hp.xi1_neg) hxi_diff
  let B₄₀ : ℝ := max (M_p * M_p / sInf (eps '' Ici 0)) (4 * M_p) + 1
  let B₄ : ℝ := max B₄₀ (BEnv₀ + BStor₀)
  let C₅₀ : ℝ := M_p * B₄ / (zeta * sInf (rho '' Ici 0)) + 1
  let C₅ : ℝ := max C₅₀ (max C₀ E₀)
  let M : ℝ := max B₄ C₅ + 1
  have hB₄_def : max (M_p * M_p / sInf (eps '' Ici 0)) (4 * M_p) + 1 ≤ B₄ := le_max_left _ _
  have hB₄_init : BEnv₀ + BStor₀ ≤ B₄ := le_max_right _ _
  have hC₅_def : M_p * B₄ / (zeta * sInf (rho '' Ici 0)) + 1 ≤ C₅ := le_max_left _ _
  have hC₅_init : max C₀ E₀ ≤ C₅ := le_max_right _ _
  have hM_B : B₄ < M := by dsimp [M]; linarith only [le_max_left B₄ C₅]
  have hM_C : C₅ < M := by dsimp [M]; linarith only [le_max_right B₄ C₅]
  have hM0 : 0 ≤ M := by linarith only [hBEnv₀, hBStor₀, hB₄_init, hM_B]
  let δ : ℕ → ℝ := fun n ↦ min C₀ E₀ * Real.exp (xi1 * ((n : ℝ) + 1))
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ mul_pos (lt_min hC₀ hE₀) (Real.exp_pos _)
  have hδ_le : ∀ n, δ n ≤ min C₀ E₀ := fun n ↦ by
    dsimp [δ]
    have hexp : Real.exp (xi1 * ((n : ℝ) + 1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hp.xi1_neg.le (by positivity))
    exact mul_le_of_le_one_right (lt_min hC₀ hE₀).le hexp
  have hδM : ∀ n, δ n ≤ M := fun n ↦
    ((hδ_le n).trans (min_le_left _ _)).trans ((le_max_left _ _).trans (hC₅_init.trans hM_C.le))
  let F : ℕ → ℝ → HandyE4 → HandyE4 :=
    fun n ↦ handyField lam gam eps rho nu kap sigma xi1 xi2 M (δ n)
  let x₀ : HandyE4 := handyMk4 BEnv₀ BStor₀ C₀ E₀
  let γ : ℕ → ℝ → HandyE4 := fun n ↦ ODE.nonautFlow (F n) 0 ((n : ℝ) + 1) 0 x₀
  have hTn_pos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n ↦ by positivity
  have hF_cont : ∀ n : ℕ, ContinuousOn (uncurry (F n)) (Icc 0 ((n : ℝ) + 1) ×ˢ univ) := fun n ↦
    handyField_continuousOn hp (hδ_pos n) (hδM n)
  have hF_lip : ∀ n : ℕ, ∃ K : ℝ, ∀ t ∈ Icc 0 ((n : ℝ) + 1), ∀ x y : HandyE4,
      ‖F n t x - F n t y‖ ≤ K * ‖x - y‖ := fun n ↦ handyField_lipschitz hp (hδ_pos n) (hδM n)
  have hbox : ∀ n : ℕ, ∀ t ∈ Icc 0 ((n : ℝ) + 1),
      0 ≤ γ n t 0 ∧ 0 ≤ γ n t 1 ∧ γ n t 0 + γ n t 1 ≤ B₄ ∧
      0 ≤ γ n t 2 ∧ γ n t 2 ≤ C₅ ∧ 0 ≤ γ n t 3 ∧ γ n t 3 ≤ C₅ := fun n ↦
    handyField_bounds_on_Icc hp hMp hB₄_def hB₄_init hC₅_def hC₅_init hM_B hM_C
      (hδ_pos n) (hδ_le n) hBEnv₀ hBStor₀ hC₀ hE₀ (hTn_pos n)
  have hlow : ∀ (n m : ℕ), m ≤ n → ∀ t ∈ Icc (0 : ℝ) ((m : ℝ) + 1),
      δ m ≤ γ n t 2 ∧ δ m ≤ γ n t 3 := by
    intro n m hmn t ht
    obtain ⟨Kn, hKn⟩ := hF_lip n
    have ht₀ : (0 : ℝ) ∈ Icc 0 ((n : ℝ) + 1) := ⟨le_rfl, (hTn_pos n).le⟩
    have hmn_le : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by gcongr
    have hsub : Icc (0 : ℝ) ((m : ℝ) + 1) ⊆ Icc 0 ((n : ℝ) + 1) := Icc_subset_Icc_right hmn_le
    have hγ_d : ∀ s ∈ Icc (0 : ℝ) ((n : ℝ) + 1),
        HasDerivWithinAt (γ n) (F n s (γ n s)) (Icc 0 ((n : ℝ) + 1)) s := fun s hs ↦
      ODE.hasDerivWithinAt_nonautFlow ht₀ (hF_cont n) hKn x₀ hs
    have hexp_lb : ∀ (f f' : ℝ → ℝ), 0 ≤ f 0 →
        (∀ s ∈ Icc 0 ((m : ℝ) + 1), HasDerivWithinAt f (f' s) (Icc 0 ((m : ℝ) + 1)) s) →
        (∀ s ∈ Icc 0 ((m : ℝ) + 1), xi1 * f s ≤ f' s) →
        f 0 * Real.exp (xi1 * ((m : ℝ) + 1)) ≤ f t := by
      intro f f' hf0 hfd hflb
      let g : ℝ → ℝ := fun s ↦ f s * Real.exp (-xi1 * s)
      have hg_cont : ContinuousOn g (Icc 0 ((m : ℝ) + 1)) :=
        ContinuousOn.mul (fun s hs ↦ (hfd s hs).continuousWithinAt)
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      have hg_mono : MonotoneOn g (Icc 0 ((m : ℝ) + 1)) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 ((m : ℝ) + 1)) hg_cont
          (f' := fun s ↦ f' s * Real.exp (-xi1 * s) + f s * (Real.exp (-xi1 * s) * (-xi1))) ?_ ?_
        · intro s hs
          rw [interior_Icc] at hs ⊢
          have h1 := (hfd s (Ioo_subset_Icc_self hs)).mono Ioo_subset_Icc_self
          have h2 : HasDerivWithinAt (fun r ↦ Real.exp (-xi1 * r))
              (Real.exp (-xi1 * s) * (-xi1)) (Ioo 0 ((m : ℝ) + 1)) s := by
            simpa using (((hasDerivAt_id s).const_mul (-xi1)).exp).hasDerivWithinAt
              (s := Ioo 0 ((m : ℝ) + 1))
          exact h1.fun_mul h2
        · intro s hs
          rw [interior_Icc] at hs
          have h1 := hflb s (Ioo_subset_Icc_self hs)
          have hcalc : f' s * Real.exp (-xi1 * s) + f s * (Real.exp (-xi1 * s) * (-xi1)) =
              (f' s - xi1 * f s) * Real.exp (-xi1 * s) := by ring
          rw [hcalc]
          exact mul_nonneg (by linarith only [h1]) (Real.exp_pos _).le
      have h0t := hg_mono ⟨le_rfl, (hTn_pos m).le⟩ ht ht.1
      dsimp [g] at h0t
      rw [mul_zero, Real.exp_zero, mul_one] at h0t
      have hmul : f 0 * Real.exp (xi1 * t) ≤ f t := by
        calc f 0 * Real.exp (xi1 * t)
            ≤ (f t * Real.exp (-xi1 * t)) * Real.exp (xi1 * t) :=
                mul_le_mul_of_nonneg_right h0t (Real.exp_pos _).le
          _ = f t := by
                rw [mul_assoc, ← Real.exp_add,
                  show -xi1 * t + xi1 * t = 0 by ring, Real.exp_zero, mul_one]
      have hexp_le : Real.exp (xi1 * ((m : ℝ) + 1)) ≤ Real.exp (xi1 * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.2 hp.xi1_neg.le)
      exact (mul_le_mul_of_nonneg_left hexp_le hf0).trans hmul
    have hG_ge : ∀ z : ℝ, 0 ≤ z → xi1 ≤ handyG xi1 xi2 z := fun z hz ↦ by
      rw [handyG_def]
      linarith only [mul_nonneg hxi_diff.le (le_min zero_le_one hz)]
    have hZ_nn : ∀ s ∈ Icc (0 : ℝ) ((m : ℝ) + 1),
        0 ≤ handyZ (rho s) (kap s) (handyClamp 0 M (γ n s 1)) (handyClamp (δ n) M (γ n s 2))
          (handyClamp (δ n) M (γ n s 3)) := fun s hs ↦ by
      rw [handyZ_def]
      have hc := (handyClamp_mem (hδM n) (γ n s 2)).1
      have he := (handyClamp_mem (hδM n) (γ n s 3)).1
      have hk := zero_lt_one.trans (hp.one_lt_kap hs.1)
      exact div_nonneg (div_nonneg (handyClamp_mem hM0 (γ n s 1)).1 (hp.rho_pos hs.1).le)
        (by nlinarith only [hδ_pos n, hc, he, hk])
    have hγ0_val : γ n 0 = x₀ := ODE.nonautFlow_init (F n) ht₀ x₀
    have hC0_val : γ n 0 2 = C₀ := by rw [hγ0_val, handyMk4_apply_two]
    have hE0_val : γ n 0 3 = E₀ := by rw [hγ0_val, handyMk4_apply_three]
    have hC_lb : C₀ * Real.exp (xi1 * ((m : ℝ) + 1)) ≤ γ n t 2 := by
      rw [← hC0_val]
      refine hexp_lb (fun s ↦ γ n s 2) (fun s ↦ F n s (γ n s) 2)
        (hC0_val ▸ hC₀.le)
        (fun s hs ↦ by
          have hd := ((EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt.comp_hasDerivWithinAt s
            (hγ_d s (hsub hs))).mono hsub
          change HasDerivWithinAt (fun s ↦ (γ n s).ofLp 2) ((F n s (γ n s)).ofLp 2)
            (Icc 0 ((m : ℝ) + 1)) s
          exact hd)
        (fun s hs ↦ ?_)
      have hb := hbox n s (hsub hs)
      dsimp only [F]
      rw [handyField_apply_two, handyClamp_eq_self hb.2.2.2.1 (hb.2.2.2.2.1.trans hM_C.le)]
      exact mul_le_mul_of_nonneg_right (hG_ge _ (hZ_nn s hs)) hb.2.2.2.1
    have hE_lb : E₀ * Real.exp (xi1 * ((m : ℝ) + 1)) ≤ γ n t 3 := by
      rw [← hE0_val]
      refine hexp_lb (fun s ↦ γ n s 3) (fun s ↦ F n s (γ n s) 3)
        (hE0_val ▸ hE₀.le)
        (fun s hs ↦ by
          have hd := ((EuclideanSpace.proj (𝕜 := ℝ) 3).hasFDerivAt.comp_hasDerivWithinAt s
            (hγ_d s (hsub hs))).mono hsub
          change HasDerivWithinAt (fun s ↦ (γ n s).ofLp 3) ((F n s (γ n s)).ofLp 3)
            (Icc 0 ((m : ℝ) + 1)) s
          exact hd)
        (fun s hs ↦ ?_)
      have hb := hbox n s (hsub hs)
      dsimp only [F]
      rw [handyField_apply_three, handyClamp_eq_self hb.2.2.2.2.2.1 (hb.2.2.2.2.2.2.trans hM_C.le)]
      exact mul_le_mul_of_nonneg_right (hG_ge _ (mul_nonneg
        (zero_lt_one.trans (hp.one_lt_kap hs.1)).le (hZ_nn s hs))) hb.2.2.2.2.2.1
    have hC_le' : min C₀ E₀ ≤ C₀ := min_le_left _ _
    have hE_le' : min C₀ E₀ ≤ E₀ := min_le_right _ _
    exact ⟨(mul_le_mul_of_nonneg_right hC_le' (Real.exp_pos _).le).trans hC_lb,
      (mul_le_mul_of_nonneg_right hE_le' (Real.exp_pos _).le).trans hE_lb⟩
  have hF_unclamp : ∀ (n m : ℕ), m ≤ n → ∀ t ∈ Icc (0 : ℝ) ((m : ℝ) + 1),
      F m t (γ n t) = F n t (γ n t) := by
    intro n m hmn t ht
    have hmn_le : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by gcongr
    have hb := hbox n t ⟨ht.1, ht.2.trans hmn_le⟩
    have hl := hlow n m hmn t ht
    have hl' := hlow n n le_rfl t ⟨ht.1, ht.2.trans hmn_le⟩
    have hc2m : handyClamp (δ m) M (γ n t 2) = γ n t 2 :=
      handyClamp_eq_self hl.1 (hb.2.2.2.2.1.trans hM_C.le)
    have hc3m : handyClamp (δ m) M (γ n t 3) = γ n t 3 :=
      handyClamp_eq_self hl.2 (hb.2.2.2.2.2.2.trans hM_C.le)
    have hc2n : handyClamp (δ n) M (γ n t 2) = γ n t 2 :=
      handyClamp_eq_self hl'.1 (hb.2.2.2.2.1.trans hM_C.le)
    have hc3n : handyClamp (δ n) M (γ n t 3) = γ n t 3 :=
      handyClamp_eq_self hl'.2 (hb.2.2.2.2.2.2.trans hM_C.le)
    dsimp only [F]
    rw [handyField_def, handyField_def, hc2m, hc3m, hc2n, hc3n]
  have hagree_le : ∀ {m n : ℕ}, m ≤ n → ∀ t ∈ Icc (0 : ℝ) ((m : ℝ) + 1), γ n t = γ m t := by
    intro m n hmn
    obtain ⟨Km, hKm⟩ := hF_lip m
    obtain ⟨Kn, hKn⟩ := hF_lip n
    have hmn_le : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by gcongr
    have hsub : Icc (0 : ℝ) ((m : ℝ) + 1) ⊆ Icc 0 ((n : ℝ) + 1) := Icc_subset_Icc_right hmn_le
    refine ODE.eq_nonautFlow_of_hasDerivAt ⟨le_rfl, (hTn_pos m).le⟩ (hF_cont m) hKm
      ((ODE.continuousOn_nonautFlow ⟨le_rfl, (hTn_pos n).le⟩ (hF_cont n) hKn x₀).mono hsub)
      (ODE.nonautFlow_init (F n) ⟨le_rfl, (hTn_pos n).le⟩ x₀) fun t ht ↦ ?_
    have htd := ODE.hasDerivWithinAt_nonautFlow ⟨le_rfl, (hTn_pos n).le⟩ (hF_cont n) hKn x₀
      (hsub (Ioo_subset_Icc_self ht))
    have hta : HasDerivAt (γ n) (F n t (γ n t)) t :=
      htd.hasDerivAt (Icc_mem_nhds ht.1 (ht.2.trans_le hmn_le))
    rwa [← hF_unclamp n m hmn t (Ioo_subset_Icc_self ht)] at hta
  have hagree : ∀ (n m : ℕ) (t : ℝ), 0 ≤ t → t ≤ (n : ℝ) + 1 → t ≤ (m : ℝ) + 1 →
      γ n t = γ m t := by
    intro n m t ht0 htn htm
    rcases le_total n m with hnm | hmn
    · exact (hagree_le hnm t ⟨ht0, htn⟩).symm
    · exact hagree_le hmn t ⟨ht0, htm⟩
  let Γ : ℝ → HandyE4 := fun t ↦ γ (Nat.floor t + 1) t
  let BEnv : ℝ → ℝ := fun t ↦ Γ t 0
  let BStor : ℝ → ℝ := fun t ↦ Γ t 1
  let C : ℝ → ℝ := fun t ↦ Γ t 2
  let E : ℝ → ℝ := fun t ↦ Γ t 3
  have hΓ_loc : ∀ t : ℝ, 0 ≤ t → ∀ s ∈ Ico (0 : ℝ) ((Nat.floor t + 1 : ℕ) : ℝ),
      Γ s = γ (Nat.floor t + 1) s := by
    intro t _ s hs
    have hfl : Nat.floor s + 1 ≤ Nat.floor t + 1 := by
      have hlt : Nat.floor s < Nat.floor t + 1 := (Nat.floor_lt hs.1).mpr hs.2
      omega
    have hsk : s ≤ ((Nat.floor s + 1 : ℕ) : ℝ) + 1 := by
      have hlt : s < ((Nat.floor s + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one s
      linarith
    have hsN : s ≤ ((Nat.floor t + 1 : ℕ) : ℝ) + 1 := by linarith only [hs.2]
    exact hagree (Nat.floor s + 1) (Nat.floor t + 1) s hs.1 hsk hsN
  have hΓ_unclamp : ∀ t ≥ 0,
      0 ≤ BEnv t ∧ 0 ≤ BStor t ∧ 0 < C t ∧ 0 < E t ∧
      BEnv t + BStor t ≤ B₄ ∧ C t ≤ C₅ ∧ E t ≤ C₅ := by
    intro t ht
    let N := Nat.floor t + 1
    have ht_lt : t < (N : ℝ) := by push_cast [N]; exact Nat.lt_floor_add_one t
    have ht_mem : t ∈ Icc (0 : ℝ) ((N : ℝ) + 1) := ⟨ht, by linarith only [ht_lt]⟩
    have hΓt : Γ t = γ N t := rfl
    have hb := hbox N t ht_mem
    have hl := hlow N N le_rfl t ht_mem
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [BEnv, BStor, C, E] <;> rw [hΓt]
    · exact hb.1
    · exact hb.2.1
    · exact lt_of_lt_of_le (hδ_pos N) hl.1
    · exact lt_of_lt_of_le (hδ_pos N) hl.2
    · exact hb.2.2.1
    · exact hb.2.2.2.2.1
    · exact hb.2.2.2.2.2.2
  have hΓ_deriv : ∀ t ≥ 0, HasDerivWithinAt Γ
      (handyMk4
        (handyQ (gam t) (lam t) (BEnv t) - nu t * BEnv t * C t)
        (nu t * BEnv t * C t - handyF sigma (rho t) (kap t) (BStor t) (C t) (E t) -
          eps t * BStor t)
        (handyG xi1 xi2 (handyZ (rho t) (kap t) (BStor t) (C t) (E t)) * C t)
        (handyG xi1 xi2 (kap t * handyZ (rho t) (kap t) (BStor t) (C t) (E t)) * E t))
      (Ici 0) t := by
    intro t ht
    let N := Nat.floor t + 1
    obtain ⟨KN, hKN⟩ := hF_lip N
    have ht_lt : t < (N : ℝ) := by push_cast [N]; exact Nat.lt_floor_add_one t
    have ht_mem : t ∈ Icc (0 : ℝ) ((N : ℝ) + 1) := ⟨ht, by linarith only [ht_lt]⟩
    have hγ_d := ODE.hasDerivWithinAt_nonautFlow ⟨le_rfl, (hTn_pos N).le⟩ (hF_cont N) hKN x₀
      ht_mem
    have hnhds : Ico (0 : ℝ) (N : ℝ) ∈ 𝓝[Ici (0 : ℝ)] t :=
      inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds ht_lt)
    have hsub_nhds : Icc (0 : ℝ) ((N : ℝ) + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
      mem_of_superset hnhds (fun s hs ↦ ⟨hs.1, by linarith only [hs.2]⟩)
    have hΓ_d' : HasDerivWithinAt Γ (F N t (γ N t)) (Ici 0) t := by
      have h1 := hγ_d.mono_of_mem_nhdsWithin hsub_nhds
      exact h1.congr_of_eventuallyEq (eventually_of_mem hnhds (hΓ_loc t ht)) rfl
    have hu := hΓ_unclamp t ht
    have hl := hlow N N le_rfl t ht_mem
    have hbE_eq : handyClamp 0 M (γ N t 0) = BEnv t := by
      change handyClamp 0 M (BEnv t) = BEnv t
      exact handyClamp_eq_self hu.1 (by linarith only [hu.2.1, hu.2.2.2.2.1, hM_B])
    have hbS_eq : handyClamp 0 M (γ N t 1) = BStor t := by
      change handyClamp 0 M (BStor t) = BStor t
      exact handyClamp_eq_self hu.2.1 (by linarith only [hu.1, hu.2.2.2.2.1, hM_B])
    have hc0_eq : handyClamp 0 M (γ N t 2) = C t := by
      change handyClamp 0 M (C t) = C t
      exact handyClamp_eq_self hu.2.2.1.le (hu.2.2.2.2.2.1.trans hM_C.le)
    have he0_eq : handyClamp 0 M (γ N t 3) = E t := by
      change handyClamp 0 M (E t) = E t
      exact handyClamp_eq_self hu.2.2.2.1.le (hu.2.2.2.2.2.2.trans hM_C.le)
    have hcP_eq : handyClamp (δ N) M (γ N t 2) = C t := by
      change handyClamp (δ N) M (C t) = C t
      exact handyClamp_eq_self hl.1 (hu.2.2.2.2.2.1.trans hM_C.le)
    have heP_eq : handyClamp (δ N) M (γ N t 3) = E t := by
      change handyClamp (δ N) M (E t) = E t
      exact handyClamp_eq_self hl.2 (hu.2.2.2.2.2.2.trans hM_C.le)
    have hFeq : F N t (γ N t) = handyMk4
        (handyQ (gam t) (lam t) (BEnv t) - nu t * BEnv t * C t)
        (nu t * BEnv t * C t - handyF sigma (rho t) (kap t) (BStor t) (C t) (E t) -
          eps t * BStor t)
        (handyG xi1 xi2 (handyZ (rho t) (kap t) (BStor t) (C t) (E t)) * C t)
        (handyG xi1 xi2 (kap t * handyZ (rho t) (kap t) (BStor t) (C t) (E t)) * E t) := by
      dsimp only [F]
      rw [handyField_def, hbE_eq, hbS_eq, hc0_eq, he0_eq, hcP_eq, heP_eq]
    exact hFeq ▸ hΓ_d'
  have hBE_deriv : ∀ t ≥ 0, HasDerivWithinAt BEnv
      (handyQ (gam t) (lam t) (BEnv t) - nu t * BEnv t * C t) (Ici 0) t := fun t ht ↦ by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.comp_hasDerivWithinAt t
      (hΓ_deriv t ht)
    change HasDerivWithinAt BEnv ((handyMk4 _ _ _ _) 0) (Ici 0) t at hd
    rwa [handyMk4_apply_zero] at hd
  have hBS_deriv : ∀ t ≥ 0, HasDerivWithinAt BStor
      (nu t * BEnv t * C t - handyF sigma (rho t) (kap t) (BStor t) (C t) (E t) - eps t * BStor t)
      (Ici 0) t := fun t ht ↦ by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt.comp_hasDerivWithinAt t
      (hΓ_deriv t ht)
    change HasDerivWithinAt BStor ((handyMk4 _ _ _ _) 1) (Ici 0) t at hd
    rwa [handyMk4_apply_one] at hd
  have hC_deriv : ∀ t ≥ 0, HasDerivWithinAt C
      (handyG xi1 xi2 (handyZ (rho t) (kap t) (BStor t) (C t) (E t)) * C t)
      (Ici 0) t := fun t ht ↦ by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt.comp_hasDerivWithinAt t
      (hΓ_deriv t ht)
    change HasDerivWithinAt C ((handyMk4 _ _ _ _) 2) (Ici 0) t at hd
    rwa [handyMk4_apply_two] at hd
  have hE_deriv : ∀ t ≥ 0, HasDerivWithinAt E
      (handyG xi1 xi2 (kap t * handyZ (rho t) (kap t) (BStor t) (C t) (E t)) * E t)
      (Ici 0) t := fun t ht ↦ by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) 3).hasFDerivAt.comp_hasDerivWithinAt t
      (hΓ_deriv t ht)
    change HasDerivWithinAt E ((handyMk4 _ _ _ _) 3) (Ici 0) t at hd
    rwa [handyMk4_apply_three] at hd
  have hBE_cont : ContinuousOn BEnv (Ici 0) := fun t ht ↦ (hBE_deriv t ht).continuousWithinAt
  have hBS_cont : ContinuousOn BStor (Ici 0) := fun t ht ↦ (hBS_deriv t ht).continuousWithinAt
  have hC_cont : ContinuousOn C (Ici 0) := fun t ht ↦ (hC_deriv t ht).continuousWithinAt
  have hE_cont : ContinuousOn E (Ici 0) := fun t ht ↦ (hE_deriv t ht).continuousWithinAt
  have hden_pos : ∀ t ∈ Ici (0 : ℝ), 0 < C t + kap t * E t := fun t ht ↦ by
    have hu := hΓ_unclamp t ht
    nlinarith only [hu.2.2.1, hu.2.2.2.1, zero_lt_one.trans (hp.one_lt_kap ht)]
  have hZ_cont : ContinuousOn (fun t ↦ handyZ (rho t) (kap t) (BStor t) (C t) (E t)) (Ici 0) := by
    have hnum := hBS_cont.div hp.contDiffOn_rho.continuousOn fun t ht ↦ (hp.rho_pos ht).ne'
    have hden := hC_cont.add (hp.contDiffOn_kap.continuousOn.mul hE_cont)
    exact (hnum.div hden fun t ht ↦ (hden_pos t ht).ne').congr fun t _ ↦
      (handyZ_def _ _ _ _ _).symm
  have hrhs0_cont : ContinuousOn
      (fun t ↦ handyQ (gam t) (lam t) (BEnv t) - nu t * BEnv t * C t) (Ici 0) := by
    have hq : ContinuousOn (fun t ↦ handyQ (gam t) (lam t) (BEnv t)) (Ici 0) :=
      ((hp.contDiffOn_gam.continuousOn.mul hBE_cont).mul (continuousOn_const.sub
        (hBE_cont.div hp.contDiffOn_lam.continuousOn fun t ht ↦ (hp.lam_pos ht).ne'))).congr
        fun t _ ↦ (handyQ_def _ _ _).symm
    exact hq.sub ((hp.contDiffOn_nu.continuousOn.mul hBE_cont).mul hC_cont)
  have hrhs1_cont : ContinuousOn
      (fun t ↦ nu t * BEnv t * C t - handyF sigma (rho t) (kap t) (BStor t) (C t) (E t) -
        eps t * BStor t) (Ici 0) := by
    have hf : ContinuousOn
        (fun t ↦ handyF sigma (rho t) (kap t) (BStor t) (C t) (E t)) (Ici 0) :=
      (continuousOn_const.mul (ContinuousOn.inf
        (hC_cont.add (hp.contDiffOn_kap.continuousOn.mul hE_cont))
        (hBS_cont.div hp.contDiffOn_rho.continuousOn fun t ht ↦ (hp.rho_pos ht).ne'))).congr
        fun t _ ↦ (handyF_def _ _ _ _ _ _).symm
    exact (((hp.contDiffOn_nu.continuousOn.mul hBE_cont).mul hC_cont).sub hf).sub
      (hp.contDiffOn_eps.continuousOn.mul hBS_cont)
  have hrhs2_cont : ContinuousOn
      (fun t ↦ handyG xi1 xi2 (handyZ (rho t) (kap t) (BStor t) (C t) (E t)) * C t) (Ici 0) :=
    ((continuousOn_const.add (continuousOn_const.mul
      (ContinuousOn.inf continuousOn_const hZ_cont))).congr
      fun t _ ↦ (handyG_def _ _ _).symm).mul hC_cont
  have hrhs3_cont : ContinuousOn
      (fun t ↦ handyG xi1 xi2 (kap t * handyZ (rho t) (kap t) (BStor t) (C t) (E t)) * E t)
      (Ici 0) :=
    ((continuousOn_const.add (continuousOn_const.mul
      (ContinuousOn.inf continuousOn_const (hp.contDiffOn_kap.continuousOn.mul hZ_cont)))).congr
      fun t _ ↦ (handyG_def _ _ _).symm).mul hE_cont
  have mkC1 : ∀ f f' : ℝ → ℝ,
      (∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici 0) t) → ContinuousOn f' (Ici 0) →
      ContDiffOn ℝ 1 f (Ici 0) ∧ ∀ t ≥ 0, derivWithin f (Ici 0) t = f' t := by
    intro f f' hfd hfc
    have hdrv : ∀ t ≥ 0, derivWithin f (Ici 0) t = f' t := fun t ht ↦
      (hfd t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
    refine ⟨?_, hdrv⟩
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
    exact ⟨fun t ht ↦ (hfd t ht).differentiableWithinAt, hfc.congr hdrv⟩
  have hBE_c1 := mkC1 BEnv _ hBE_deriv hrhs0_cont
  have hBS_c1 := mkC1 BStor _ hBS_deriv hrhs1_cont
  have hC_c1 := mkC1 C _ hC_deriv hrhs2_cont
  have hE_c1 := mkC1 E _ hE_deriv hrhs3_cont
  have hΓ0 : Γ 0 = x₀ := by
    change γ (Nat.floor (0 : ℝ) + 1) 0 = x₀
    exact ODE.nonautFlow_init (F (Nat.floor (0 : ℝ) + 1))
      ⟨le_rfl, (hTn_pos (Nat.floor (0 : ℝ) + 1)).le⟩ x₀
  refine ⟨BEnv, BStor, C, E, ?_, ?_, ?_, ?_, hBE_c1.1, hBS_c1.1, hC_c1.1, hE_c1.1,
    fun t ht ↦ ?_, fun t ht ↦ ⟨hBE_c1.2 t ht, hBS_c1.2 t ht, hC_c1.2 t ht, hE_c1.2 t ht⟩⟩
  · dsimp [BEnv]; rw [hΓ0, handyMk4_apply_zero]
  · dsimp [BStor]; rw [hΓ0, handyMk4_apply_one]
  · dsimp [C]; rw [hΓ0, handyMk4_apply_two]
  · dsimp [E]; rw [hΓ0, handyMk4_apply_three]
  · have hu := hΓ_unclamp t ht
    exact ⟨hu.1, hu.2.1, hu.2.2.1.le, hu.2.2.2.1.le⟩

/-- **Global $C^1$ existence for constant-parameter HANDY** (Section 5,
`Eq. (5.7)`): for any constant Elite-dominated HANDY parameter tuple satisfying
`IsHandyParams` and any valid nonnegative initial state with $B_{Env,0} + B_{Stor,0} > 0$,
$C_0 > 0$, $E_0 > 0$, there exists a global $C^1$ HANDY trajectory on $[0, \infty)$ starting at
$(B_{Env,0}, B_{Stor,0}, C_0, E_0)$ that satisfies `H*` and collapses. -/
theorem exists_handyTrajectory_of_isHandyParams
    {lam gam eps rho nu sigma kap xi1 xi2 BEnv₀ BStor₀ C₀ E₀ : ℝ}
    (hp : IsHandyParams lam gam eps rho nu sigma kap xi1 xi2)
    (hBEnv₀ : 0 ≤ BEnv₀) (hBStor₀ : 0 ≤ BStor₀)
    (hB₀ : 0 < BEnv₀ + BStor₀) (hC₀ : 0 < C₀) (hE₀ : 0 < E₀) :
    ∃ BEnv BStor C E : ℝ → ℝ,
      BEnv 0 = BEnv₀ ∧ BStor 0 = BStor₀ ∧ C 0 = C₀ ∧ E 0 = E₀ ∧
      IsHandyStarTrajectory (fun _ ↦ lam) (fun _ ↦ gam) (fun _ ↦ eps) (fun _ ↦ rho)
        (fun _ ↦ nu) (fun _ ↦ kap) sigma xi1 xi2 BEnv BStor C E ∧
      IsHStarTrajectory (fun t ↦ BEnv t + BStor t) C E ∧
      Tendsto C atTop (𝓝 0) ∧ Tendsto E atTop (𝓝 0) := by
  have hps := IsHandyStarParams.of_isHandyParams hp
  obtain ⟨BEnv, BStor, C, E, h0, h1, h2, h3, htraj⟩ :=
    exists_handyStarTrajectory_of_isHandyStarParams hps hBEnv₀ hBStor₀ hC₀ hE₀
  have hcoll := isHStarTrajectory_of_isHandyStarTrajectory hps htraj
    (by linarith only [h0, h1, hB₀]) (by linarith only [h2, hC₀]) (by linarith only [h3, hE₀])
  exact ⟨BEnv, BStor, C, E, h0, h1, h2, h3, htraj, hcoll⟩

/-- **Table 1 / Figure 1 population collapse witness** (`lines 123–125`, `171–179`, `919–955`):
for the exact Table 1 parameters ($\lambda = 100, \gamma = 10^{-2}, \varepsilon = 10^{-5},
\rho = 200, \nu = 1.67 \times 10^{-5}, \sigma = 5 \times 10^{-4}, \kappa = 1.5,
\xi_1 = -4 \times 10^{-2}, \xi_2 = 2 \times 10^{-2}$) and the Figure 1 (right panels) initial
values $(B_{Env}(0), B_{Stor}(0), C(0), E(0)) = (300, 0, 1000, 1)$, the HANDY ODE system admits a
global $C^1$ trajectory starting at $(300, 0, 1000, 1)$ that satisfies `H*` and undergoes
population collapse ($C(t) \to 0$ and $E(t) \to 0$ as $t \to \infty$). -/
theorem table1HandyCollapse_witness :
    ∃ BEnv BStor C E : ℝ → ℝ,
      BEnv 0 = 300 ∧ BStor 0 = 0 ∧ C 0 = 1000 ∧ E 0 = 1 ∧
      IsHandyStarTrajectory (fun _ ↦ 100) (fun _ ↦ 1 / 100) (fun _ ↦ 1 / 100000)
        (fun _ ↦ 200) (fun _ ↦ 167 / 10000000) (fun _ ↦ 3 / 2) (1 / 2000)
        (-4 / 100) (2 / 100) BEnv BStor C E ∧
      IsHStarTrajectory (fun t ↦ BEnv t + BStor t) C E ∧
      Tendsto C atTop (𝓝 0) ∧ Tendsto E atTop (𝓝 0) :=
  exists_handyTrajectory_of_isHandyParams
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)

end GlobalExistence

end Papers.arxiv_1908_02870

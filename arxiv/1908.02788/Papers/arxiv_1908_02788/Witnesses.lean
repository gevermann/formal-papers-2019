module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sogol Babaeinejadsarookolaee, Adam
   Birchfield, Richard D. Christie, Carleton Coffrin, Christopher DeMarco, Ruisheng Diao, Michael
   Ferris, Stéphane Fliscounakis, Scott Greene, Renke Huang, Cédric Josz, Roman Korab, Bernard
   Lesieutre, Jean Maeght, Terrence W. K. Mak, Daniel K. Molzahn, Thomas J. Overbye, Patrick
   Panciatici, Byungkwon Park, Jonathan Snodgrass, Ahmad Tbaileh, Pascal Van Hentenryck, Ray
   Zimmerman (Contributors to the IEEE PES PGLib-OPF Task Force), "The Power Grid Library for
   Benchmarking AC Optimal Power Flow Algorithms", arXiv:1908.02788v2 (2021-01-04; initially
   submitted 2019-08-07), https://arxiv.org/abs/1908.02788v2. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical models and properties translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1908_02788.ACOPF
public import Papers.arxiv_1908_02788.DataModels
public import Papers.arxiv_1908_02788.Extensions
public import Papers.arxiv_1908_02788.Network

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cross-Module Bridges and Intended-Domain Power Network Witnesses

Connects the baseline AC-OPF model (`ACOPF`), Section 5 completion models (`DataModels`), and
Appendix A extensions (`Extensions`), and constructs concrete non-degenerate power-grid witnesses
verifying joint intended-domain satisfiability, strict SOC relaxation separation, congested API
infeasibility, off-nominal transformer exceedance of `TL-UB`, and lossless thermal subsumption:

1. **Cross-module bridges (`Papers.arxiv_1908_02788.Network`)**:
   - Exact equality between Model 1 Pi-circuit flows (`branchFlowFrom`, `branchFlowTo`) and both
     Appendix A.1 current-injection power `V * I^*` (`branchCurrentFrom`, `branchCurrentTo`) and
     Appendix A.2 generalized charging flows at `piSymmetricCharge`.
   - Direct formulations of `TL-UB` `(5)`, `exactBranchFlowUpperBound`, and Section 5.3's `±30°`
     thermal-subsumption criterion in terms of `branchFlowFrom` / `branchFlowTo`, plus a zero-gap
     global optimality certificate directly using `socOptVal`.
2. **Non-flat meshed 3-bus, 2-generator, 3-branch witness (`meshedThreeBusNetwork`)**:
   simultaneously satisfies all eight standing physical assumptions, `IsACOPFFeasible`,
   `IsSOCRelaxationFeasible`, and `IsCurrentFlowBounded`, with strictly positive nodal demands at
   all three buses, nonzero bus shunts, nonzero line charging, an off-nominal transformer tap ratio
   `11 / 10`, non-flat complex bus voltages, nonzero branch flows, and nonzero branch angle
   differences within `±30°`.
3. **Strict relaxation, API congestion, and model boundary witnesses**:
   - `socStrictlyRelaxesACOPFWitness`: a passive 2-bus network satisfying `±30°` bounds where the
     SOC relaxation is feasible while Model 1 AC-OPF is infeasible.
   - `meshedThreeBusNetwork_api_infeasible`: active demand scaling above aggregate generation
     capacity triggers infeasibility under `withScaledActiveDemand`.
   - `losslessSubsumptionWitness` & `losslessSubsumptionVoltages`: non-flat lossless branch
     profile with nonzero phase angle difference satisfying every hypothesis of Section 5.3's
     `±30°` thermal-subsumption theorem.
   - `offNominalTapExceedanceWitness_tlUB_lt_norm`: off-nominal transformer (`t_l = 1 / 2`) whose
     `branchFlowFrom` magnitude strictly exceeds `tlUB`.

## Main declarations

- `Papers.arxiv_1908_02788.Network.branchFlowFrom_eq_mul_star_branchCurrentFrom`,
  `Papers.arxiv_1908_02788.Network.branchFlowTo_eq_mul_star_branchCurrentTo`,
  `Papers.arxiv_1908_02788.Network.generalizedFlowFrom_piSymmetricCharge_eq_branchFlowFrom`,
  `Papers.arxiv_1908_02788.Network.generalizedFlowTo_piSymmetricCharge_eq_branchFlowTo`,
  `Papers.arxiv_1908_02788.Network.isCurrentFlowBounded_sMax_iff_branchFlow_norm_le_of_norm_eq_one`
- `Papers.arxiv_1908_02788.Network.norm_branchFlowFrom_le_tlUB_of_nominal_upper_voltages`,
  `Papers.arxiv_1908_02788.Network.norm_branchFlowFrom_le_exactBranchFlowUpperBound`,
  `Papers.arxiv_1908_02788.Network.norm_branchFlowTo_le_exactBranchFlowToUpperBound`,
  `Papers.arxiv_1908_02788.Network.abs_arg_le_defaultAngleBoundRad_of_branchFlowFrom`,
  `Papers.arxiv_1908_02788.Network.genQuadCost_le_of_socOptVal_optimalityGap_eq_zero`
- `Papers.arxiv_1908_02788.Witnesses.meshedThreeBusNetwork`,
  `Papers.arxiv_1908_02788.Witnesses.meshedThreeBusNetwork_joint_consistent`
- `Papers.arxiv_1908_02788.Witnesses.socStrictlyRelaxesACOPFWitness_feasible_and_ac_infeasible`,
  `Papers.arxiv_1908_02788.Witnesses.meshedThreeBusNetwork_api_infeasible`,
  `Papers.arxiv_1908_02788.Witnesses.losslessSubsumptionWitness`,
  `Papers.arxiv_1908_02788.Witnesses.losslessSubsumptionVoltages`,
  `Papers.arxiv_1908_02788.Witnesses.losslessSubsumptionWitness_abs_arg_le`,
  `Papers.arxiv_1908_02788.Witnesses.offNominalTapExceedanceWitness_tlUB_lt_norm`

## Source correspondence

- Cross-references connecting Section 2 (`\label{sec:acopf}`, Eqs. `(2f)`--`(2g)`), Section 3
  (`\label{sec:motivation}`, Eq. `(3)`), Section 5.2.2 (`\label{eq:thermal:limit}`), Section 5.3,
  Section 6.2 (`\label{sec:congested}`), and Appendix A.1--A.2 (Eqs. `(6a)`--`(6c)`,
  `(7a)`--`(7b)`) of `arXiv:1908.02788v2` (`2021-01-04`, `main.tex`).
-/

@[expose] public section

namespace Papers.arxiv_1908_02788

namespace Network

section CrossModuleBridges

variable {Bus Gen Branch : Type*}

/-- Forward Pi-circuit power flow `G.branchFlowFrom v l` from Eq. `(2f)` equals
`V_i I^*_{lij}` using the forward branch current injection `G.branchCurrentFrom v l` of Eq. `(6a)`.
-/
theorem branchFlowFrom_eq_mul_star_branchCurrentFrom (G : Network Bus Gen Branch) (v : Bus → ℂ)
    (l : Branch) :
    G.branchFlowFrom v l = v (G.fromBus l) * star (G.branchCurrentFrom v l) := by
  rw [branchFlowFrom_apply, G.mul_star_branchCurrentFrom v l]

/-- Reverse Pi-circuit power flow `G.branchFlowTo v l` from Eq. `(2g)` equals `V_j I^*_{lji}`
using the reverse branch current injection `G.branchCurrentTo v l` of Eq. `(6b)`. -/
theorem branchFlowTo_eq_mul_star_branchCurrentTo (G : Network Bus Gen Branch) (v : Bus → ℂ)
    (l : Branch) :
    G.branchFlowTo v l = v (G.toBus l) * star (G.branchCurrentTo v l) := by
  rw [branchFlowTo_apply, G.mul_star_branchCurrentTo v l]

/-- Generalized asymmetric-charging forward flow `G.generalizedFlowFrom` (Eq. `(7a)`) specialized
to symmetric half-line charging `G.piSymmetricCharge` equals `G.branchFlowFrom v l` (Eq. `(2f)`).
-/
theorem generalizedFlowFrom_piSymmetricCharge_eq_branchFlowFrom (G : Network Bus Gen Branch)
    (v : Bus → ℂ) (l : Branch) :
    G.generalizedFlowFrom G.piSymmetricCharge v l = G.branchFlowFrom v l := by
  rw [G.generalizedFlowFrom_piSymmetricCharge v l, ← G.branchFlowFrom_eq_mul_star_branchCurrentFrom]

/-- Generalized asymmetric-charging reverse flow `G.generalizedFlowTo` (Eq. `(7b)`) specialized to
symmetric half-line charging `G.piSymmetricCharge` equals `G.branchFlowTo v l` (Eq. `(2g)`). -/
theorem generalizedFlowTo_piSymmetricCharge_eq_branchFlowTo (G : Network Bus Gen Branch)
    (v : Bus → ℂ) (l : Branch) :
    G.generalizedFlowTo G.piSymmetricCharge v l = G.branchFlowTo v l := by
  rw [G.generalizedFlowTo_piSymmetricCharge v l, ← G.branchFlowTo_eq_mul_star_branchCurrentTo]

/-- When all bus voltage magnitudes equal `1` per unit, network-wide current flow bounds `(6c)` with
`iMax = G.sMax` are equivalent to apparent power thermal limits `(2h)` on `G.branchFlow`. -/
theorem isCurrentFlowBounded_sMax_iff_branchFlow_norm_le_of_norm_eq_one
    (G : Network Bus Gen Branch) {v : Bus → ℂ} (hv : ∀ i : Bus, ‖v i‖ = 1) :
    G.IsCurrentFlowBounded G.sMax v ↔
      ∀ d : Branch × Bool, ‖G.branchFlow v d‖ ≤ G.sMax d.1 := by
  rw [G.isCurrentFlowBounded_sMax_iff_of_norm_eq_one hv]
  refine forall_congr' fun d ↦ ?_
  cases d with
  | mk l flag =>
    cases flag
    · rw [branchCurrent_false, srcBus_false, branchFlow_false,
        ← G.branchFlowFrom_eq_mul_star_branchCurrentFrom]
    · rw [branchCurrent_true, srcBus_true, branchFlow_true,
        ← G.branchFlowTo_eq_mul_star_branchCurrentTo]

/-- Upper-bound validity of `TL-UB` (Eq. `(5)`) stated directly on `G.branchFlowFrom v l` at
nominal unit-tap, zero-charging upper bus voltage profiles. -/
theorem norm_branchFlowFrom_le_tlUB_of_nominal_upper_voltages {G : Network Bus Gen Branch}
    {l : Branch} {v : Bus → ℂ} (hb : G.bCharge l = 0) (ht : G.tapRatio l = 1)
    (hθ : G.phaseShift l = 0) (hvi : ‖v (G.fromBus l)‖ = G.vMax (G.fromBus l))
    (hvj : ‖v (G.toBus l)‖ = G.vMax (G.toBus l))
    (hMin : G.angleMin l ≤ (v (G.fromBus l) * star (v (G.toBus l))).arg)
    (hMax : (v (G.fromBus l) * star (v (G.toBus l))).arg ≤ G.angleMax l)
    (hpi : G.angleDiffMax l ≤ Real.pi) :
    ‖G.branchFlowFrom v l‖ ≤ G.tlUB l := by
  rw [branchFlowFrom_apply]
  exact G.norm_le_tlUB_of_nominal_upper_voltages hb ht hθ hvi hvj hMin hMax hpi

/-- Universal transformer- and charging-aware bound on `‖G.branchFlowFrom v l‖` for nonzero tap
ratio `t_l ≠ 0` whenever `‖v_i‖ ≤ v^u_i` and `‖v_j‖ ≤ v^u_j`. -/
theorem norm_branchFlowFrom_le_exactBranchFlowUpperBound {G : Network Bus Gen Branch}
    {l : Branch} {v : Bus → ℂ} (ht : G.tapRatio l ≠ 0)
    (hvi : ‖v (G.fromBus l)‖ ≤ G.vMax (G.fromBus l))
    (hvj : ‖v (G.toBus l)‖ ≤ G.vMax (G.toBus l)) :
    ‖G.branchFlowFrom v l‖ ≤ G.exactBranchFlowUpperBound l := by
  rw [branchFlowFrom_apply]
  exact G.norm_le_exactBranchFlowUpperBound ht hvi hvj

/-- Universal transformer- and charging-aware bound on `‖G.branchFlowTo v l‖` for nonzero tap
ratio `t_l ≠ 0` whenever `‖v_i‖ ≤ v^u_i` and `‖v_j‖ ≤ v^u_j`. -/
theorem norm_branchFlowTo_le_exactBranchFlowToUpperBound {G : Network Bus Gen Branch}
    {l : Branch} {v : Bus → ℂ} (ht : G.tapRatio l ≠ 0)
    (hvi : ‖v (G.fromBus l)‖ ≤ G.vMax (G.fromBus l))
    (hvj : ‖v (G.toBus l)‖ ≤ G.vMax (G.toBus l)) :
    ‖G.branchFlowTo v l‖ ≤ G.exactBranchFlowToUpperBound l := by
  rw [branchFlowTo_apply]
  exact G.norm_le_exactBranchFlowToUpperBound ht hvi hvj

/-- Section 5.3 thermal-limit subsumption criterion stated directly in terms of `G.branchFlowFrom`:
on a lossless, non-phase-shifting branch satisfying `s^u_l ≤ (1 / 2) (‖Y_l‖ / |t_l|) v^l_i v^l_j`,
`‖G.branchFlowFrom v l‖ ≤ s^u_l` and steady-state angular stability imply
`|arg(V_i V_j^*)| ≤ π / 6`. -/
theorem abs_arg_le_defaultAngleBoundRad_of_branchFlowFrom {G : Network Bus Gen Branch}
    {l : Branch} {v : Bus → ℂ} (hr : G.r l = 0) (hx : G.x l ≠ 0) (ht : G.tapRatio l ≠ 0)
    (hθ : G.phaseShift l = 0) (hvi_pos : 0 < G.vMin (G.fromBus l))
    (hvj_pos : 0 < G.vMin (G.toBus l)) (hvi : G.vMin (G.fromBus l) ≤ ‖v (G.fromBus l)‖)
    (hvj : G.vMin (G.toBus l) ≤ ‖v (G.toBus l)‖)
    (hstab : |(v (G.fromBus l) * star (v (G.toBus l))).arg| ≤ Real.pi / 2)
    (hsMax :
      G.sMax l ≤
        (1 / 2) * (‖G.branchAdmittance l‖ / |G.tapRatio l|) *
          G.vMin (G.fromBus l) * G.vMin (G.toBus l))
    (htherm : ‖G.branchFlowFrom v l‖ ≤ G.sMax l) :
    |(v (G.fromBus l) * star (v (G.toBus l))).arg| ≤ defaultAngleBoundRad := by
  rw [branchFlowFrom_apply] at htherm
  exact G.abs_arg_le_defaultAngleBoundRad_of_thermal hr hx ht hθ hvi_pos hvj_pos hvi hvj hstab
    hsMax htherm

/-- **SOC Zero-Gap Global Optimality Certificate**: when the SOC relaxation is bounded below, Model
1 is nonempty, `G.HasNonnegVMin` and `(-π / 2, π / 2)` branch angle bounds hold, and an AC-OPF
feasible dispatch `(sGen, v, sFlow)` with nonzero objective achieves zero optimality gap against
`G.socOptVal`, that dispatch minimizes `G.genQuadCost` over all feasible AC-OPF solutions. -/
theorem genQuadCost_le_of_socOptVal_optimalityGap_eq_zero {G : Network Bus Gen Branch}
    [DecidableEq Bus] [Fintype Gen] [Fintype Branch] {sGen sGen' : Gen → ℂ} {v' : Bus → ℂ}
    {sFlow' : Branch × Bool → ℂ} (hvmin : G.HasNonnegVMin)
    (hang_pi : ∀ l : Branch, -(Real.pi / 2) < G.angleMin l ∧ G.angleMax l < Real.pi / 2)
    (hbdd : BddBelow G.socObjSet) (hne_set : G.acopfObjSet.Nonempty)
    (hne_cost : G.genQuadCost sGen ≠ 0)
    (hgap : optimalityGap (G.genQuadCost sGen) G.socOptVal = 0)
    (hfeas' : G.IsACOPFFeasible sGen' v' sFlow') :
    G.genQuadCost sGen ≤ G.genQuadCost sGen' := by
  have hlb_soc : ∀ c ∈ G.acopfObjSet, G.socOptVal ≤ c := by
    intro c hc
    exact (G.socOptVal_le_acopfOptVal hvmin hang_pi hbdd hne_set).trans
      (csInf_le (hbdd.mono (G.acopfObjSet_subset_socObjSet hvmin hang_pi)) hc)
  exact G.genQuadCost_le_of_optimalityGap_eq_zero hne_cost hlb_soc hgap hfeas'

end CrossModuleBridges

end Network

namespace Witnesses

/-! ### Helpers for principal-branch angle and norm bounds -/

private lemma arg_mem_Icc_pi_div_six_of_re_pos {z : ℂ} (hre : 0 < z.re)
    (him : |z.im| ≤ z.re / 2) :
    -(Real.pi / 6) ≤ Complex.arg z ∧ Complex.arg z ≤ Real.pi / 6 := by
  have hlt : |Complex.arg z| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have hnorm : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have hnorm_pos : 0 < ‖z‖ := hre.trans_le hnorm
  have hsin_le : |Real.sin (Complex.arg z)| ≤ 1 / 2 := by
    rw [Complex.sin_arg, abs_div, abs_of_pos hnorm_pos, div_le_iff₀ hnorm_pos]
    linarith
  have hsin_abs : Real.sin |Complex.arg z| = |Real.sin (Complex.arg z)| := by
    have hnn : 0 ≤ Real.sin |Complex.arg z| :=
      Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    rcases le_or_gt 0 (Complex.arg z) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (abs_of_nonneg h ▸ hnn)]
    · rw [abs_of_neg h, Real.sin_neg] at hnn ⊢
      linarith [abs_of_nonpos (neg_nonneg.mp hnn)]
  rw [← hsin_abs, ← Real.sin_pi_div_six] at hsin_le
  have habs : |Complex.arg z| ≤ Real.pi / 6 :=
    (Real.strictMonoOn_sin.le_iff_le
      ⟨by linarith [abs_nonneg (Complex.arg z), Real.pi_pos], hlt.le⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).mp hsin_le
  exact abs_le.mp habs

private lemma norm_le_of_normSq_le {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (hsq : Complex.normSq z ≤ r ^ 2) :
    ‖z‖ ≤ r := by
  rw [Complex.norm_def]
  exact Real.sqrt_le_iff.mpr ⟨hr, hsq⟩

/-! ### Non-flat meshed 3-bus, 2-generator, 3-branch intended-domain witness -/

/-- Non-flat meshed 3-bus (`Fin 3`), 2-generator (`Fin 2`), 3-branch (`Fin 3`) passive AC
transmission network forming a cycle `0 → 1 → 2 → 0`, with strictly positive active demands at all
three buses, nonzero bus shunts `0.01 + 0.02i`, nonzero line charging `b^c = 0.2`, off-nominal tap
ratio `11 / 10` on branch `2`, positive quadratic generation costs, and `±30°` branch angle bounds.
-/
noncomputable def meshedThreeBusNetwork : Network (Fin 3) (Fin 2) (Fin 3) where
  refBus := 0
  genBus k := if k = 0 then 0 else 1
  fromBus l := l
  toBus l := match l with
    | 0 => 1
    | 1 => 2
    | 2 => 0
  sDemand i := match i with
    | 0 => ⟨1 / 2, 0⟩
    | 1 => ⟨1 / 2, 0⟩
    | 2 => ⟨196679 / 1210000, 13917 / 302500⟩
  yShunt _ := ⟨1 / 100, 1 / 50⟩
  vMin _ := 9 / 10
  vMax _ := 11 / 10
  vNom _ := 1
  sGenMin _ := ⟨0, -1⟩
  sGenMax _ := ⟨2, 1⟩
  c2 _ := 1
  c1 _ := 1
  c0 _ := 0
  r _ := 1
  x _ := 1
  bCharge _ := 1 / 5
  tapRatio l := if l = 2 then 11 / 10 else 1
  phaseShift _ := 0
  sMax _ := 1
  angleMin _ := -(Real.pi / 6)
  angleMax _ := Real.pi / 6

/-- Non-flat complex bus voltage profile on `meshedThreeBusNetwork` with nonzero phase angle
differences across all three branches: `V₀ = 1`, `V₁ = 1 + i / 10`, `V₂ = 1 - i / 10`. -/
noncomputable def meshedThreeBusVoltages : Fin 3 → ℂ
  | 0 => ⟨1, 0⟩
  | 1 => ⟨1, 1 / 10⟩
  | 2 => ⟨1, -1 / 10⟩

/-- Explicit feasible generator complex injections on `meshedThreeBusNetwork` balancing
`meshedThreeBusVoltages` and all positive nodal active demands. -/
noncomputable def meshedThreeBusGen : Fin 2 → ℂ
  | 0 => ⟨303 / 550, -13 / 100⟩
  | 1 => ⟨6751 / 10000, -198 / 625⟩

private lemma meshedThreeBusNetwork_branchAdmittance (l : Fin 3) :
    meshedThreeBusNetwork.branchAdmittance l = ⟨1 / 2, -1 / 2⟩ := by
  rw [Network.branchAdmittance_def]
  apply Complex.ext <;> simp [meshedThreeBusNetwork] <;> norm_num

private lemma meshedThreeBusNetwork_branchTransformer (l : Fin 3) :
    meshedThreeBusNetwork.branchTransformer l =
      if l = 2 then (11 / 10 : ℂ) else (1 : ℂ) := by
  rw [Network.branchTransformer_def]
  fin_cases l <;> apply Complex.ext <;> simp [meshedThreeBusNetwork]

private lemma meshedThreeBusVoltages_norm_sq (i : Fin 3) :
    (‖meshedThreeBusVoltages i‖ : ℂ) ^ 2 =
      if i = 0 then (1 : ℂ) else ((101 / 100 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  fin_cases i <;> apply Complex.ext <;> simp [meshedThreeBusVoltages] <;> norm_num

private lemma meshedThreeBus_branchFlowFrom_vals :
    meshedThreeBusNetwork.branchFlowFrom meshedThreeBusVoltages 0 = ⟨-1 / 20, -1 / 20⟩ ∧
      meshedThreeBusNetwork.branchFlowFrom meshedThreeBusVoltages 1 = ⟨11 / 100, -191 / 1000⟩ ∧
      meshedThreeBusNetwork.branchFlowFrom meshedThreeBusVoltages 2 = ⟨-10 / 121, -91 / 1210⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [Network.branchFlowFrom_apply, meshedThreeBusNetwork_branchAdmittance,
        Network.norm_branchTransformer, meshedThreeBusNetwork_branchTransformer,
        meshedThreeBusVoltages_norm_sq]
      apply Complex.ext <;>
        simp [meshedThreeBusNetwork, meshedThreeBusVoltages, Complex.div_re, Complex.div_im] <;>
        norm_num

private lemma meshedThreeBus_branchFlowTo_vals :
    meshedThreeBusNetwork.branchFlowTo meshedThreeBusVoltages 0 = ⟨11 / 200, -73 / 500⟩ ∧
      meshedThreeBusNetwork.branchFlowTo meshedThreeBusVoltages 1 = ⟨-9 / 100, 9 / 1000⟩ ∧
      meshedThreeBusNetwork.branchFlowTo meshedThreeBusVoltages 2 = ⟨1 / 11, -1 / 10⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [Network.branchFlowTo_apply, meshedThreeBusNetwork_branchAdmittance,
        meshedThreeBusNetwork_branchTransformer, meshedThreeBusVoltages_norm_sq]
      apply Complex.ext <;>
        simp [meshedThreeBusNetwork, meshedThreeBusVoltages, Complex.div_re, Complex.div_im] <;>
        norm_num

private lemma meshedThreeBus_acopfFeasible :
    meshedThreeBusNetwork.IsACOPFFeasible meshedThreeBusGen meshedThreeBusVoltages
      (meshedThreeBusNetwork.branchFlow meshedThreeBusVoltages) := by
  rw [Network.isACOPFFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_⟩
  · have hv0 : meshedThreeBusVoltages 0 = 1 := Complex.ext rfl rfl
    change Complex.arg (meshedThreeBusVoltages 0) = 0
    rw [hv0, Complex.arg_one]
  · intro k
    rw [isComplexBoxBounded_iff]
    fin_cases k <;> simp [meshedThreeBusNetwork, meshedThreeBusGen] <;> norm_num
  · intro i
    have hnsq : (9 / 10 : ℝ) ^ 2 ≤ Complex.normSq (meshedThreeBusVoltages i) ∧
        Complex.normSq (meshedThreeBusVoltages i) ≤ (11 / 10 : ℝ) ^ 2 := by
      fin_cases i <;> simp [meshedThreeBusVoltages, Complex.normSq_apply] <;> norm_num
    change (9 / 10 : ℝ) ≤ ‖meshedThreeBusVoltages i‖ ∧ ‖meshedThreeBusVoltages i‖ ≤ 11 / 10
    rw [Complex.norm_def, Real.le_sqrt (by norm_num) (Complex.normSq_nonneg _),
      Real.sqrt_le_iff]
    exact ⟨hnsq.1, ⟨by norm_num, hnsq.2⟩⟩
  · intro i
    rcases meshedThreeBus_branchFlowFrom_vals with ⟨hf0, hf1, hf2⟩
    rcases meshedThreeBus_branchFlowTo_vals with ⟨ht0, ht1, ht2⟩
    simp only [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool,
      Fin.sum_univ_two, Fin.sum_univ_three, Network.srcBus_false, Network.srcBus_true,
      Network.branchFlow_false, Network.branchFlow_true, meshedThreeBusVoltages_norm_sq]
    rw [hf0, hf1, hf2, ht0, ht1, ht2]
    fin_cases i <;>
      · simp only [meshedThreeBusNetwork, meshedThreeBusGen]
        apply Complex.ext <;> norm_num
  · rintro ⟨l, flag⟩
    rcases meshedThreeBus_branchFlowFrom_vals with ⟨hf0, hf1, hf2⟩
    rcases meshedThreeBus_branchFlowTo_vals with ⟨ht0, ht1, ht2⟩
    change ‖meshedThreeBusNetwork.branchFlow meshedThreeBusVoltages (l, flag)‖ ≤
      meshedThreeBusNetwork.sMax l
    have hs : meshedThreeBusNetwork.sMax l = 1 := rfl
    rw [hs]
    refine norm_le_of_normSq_le zero_le_one ?_
    have hl : l = 0 ∨ l = 1 ∨ l = 2 := (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) l
    cases flag
    · rw [Network.branchFlow_false]
      rcases hl with rfl | rfl | rfl
      · rw [hf0, Complex.normSq_apply]; norm_num
      · rw [hf1, Complex.normSq_apply]; norm_num
      · rw [hf2, Complex.normSq_apply]; norm_num
    · rw [Network.branchFlow_true]
      rcases hl with rfl | rfl | rfl
      · rw [ht0, Complex.normSq_apply]; norm_num
      · rw [ht1, Complex.normSq_apply]; norm_num
      · rw [ht2, Complex.normSq_apply]; norm_num
  · intro l
    change -(Real.pi / 6) ≤
        Complex.arg (meshedThreeBusVoltages (meshedThreeBusNetwork.fromBus l) *
          star (meshedThreeBusVoltages (meshedThreeBusNetwork.toBus l))) ∧
      Complex.arg (meshedThreeBusVoltages (meshedThreeBusNetwork.fromBus l) *
          star (meshedThreeBusVoltages (meshedThreeBusNetwork.toBus l))) ≤ Real.pi / 6
    refine arg_mem_Icc_pi_div_six_of_re_pos ?_ ?_ <;>
      · fin_cases l <;> simp [meshedThreeBusNetwork, meshedThreeBusVoltages, Complex.mul_re,
          Complex.mul_im] <;> norm_num

private lemma meshedThreeBus_currentBounded :
    meshedThreeBusNetwork.IsCurrentFlowBounded meshedThreeBusNetwork.sMax
      meshedThreeBusVoltages := by
  rw [Network.isCurrentFlowBounded_iff]
  rintro ⟨l, flag⟩
  change ‖meshedThreeBusNetwork.branchCurrent meshedThreeBusVoltages (l, flag)‖ ≤ 1
  refine norm_le_of_normSq_le zero_le_one ?_
  cases flag
  · rw [Network.branchCurrent_false, Network.branchCurrentFrom_apply,
      meshedThreeBusNetwork_branchAdmittance, Network.norm_branchTransformer,
      meshedThreeBusNetwork_branchTransformer]
    fin_cases l <;>
      · simp [meshedThreeBusNetwork, meshedThreeBusVoltages, Complex.div_re, Complex.div_im,
          Complex.normSq_apply]; norm_num
  · rw [Network.branchCurrent_true, Network.branchCurrentTo_apply,
      meshedThreeBusNetwork_branchAdmittance, meshedThreeBusNetwork_branchTransformer]
    fin_cases l <;>
      · simp [meshedThreeBusNetwork, meshedThreeBusVoltages, Complex.div_re, Complex.div_im,
          Complex.normSq_apply]; norm_num

/-- **Intended-domain joint non-vacuity witness on a non-flat meshed 3-bus network**:
`meshedThreeBusNetwork` simultaneously satisfies all eight standing physical assumptions
(`HasNoSelfLoop`, `HasNonzeroImpedance`, `HasNonzeroTapRatio`, `HasPosVMin`, `HasOrderedVBounds`,
`HasNonnegThermalLimits`, `IsPassiveNetwork`, `HasNonnegQuadCost`), admits a non-flat feasible
Model 1 AC-OPF dispatch (`IsACOPFFeasible`) with nonzero branch flows, lifts to an
`IsSOCRelaxationFeasible` point, satisfies Appendix A.1 current magnitude bounds
(`IsCurrentFlowBounded`), and obeys the universal branch thermal upper bound
`exactBranchFlowUpperBound` on all branches. -/
theorem meshedThreeBusNetwork_joint_consistent :
    meshedThreeBusNetwork.HasNoSelfLoop ∧
      meshedThreeBusNetwork.HasNonzeroImpedance ∧
      meshedThreeBusNetwork.HasNonzeroTapRatio ∧
      meshedThreeBusNetwork.HasPosVMin ∧
      meshedThreeBusNetwork.HasOrderedVBounds ∧
      meshedThreeBusNetwork.HasNonnegThermalLimits ∧
      meshedThreeBusNetwork.IsPassiveNetwork ∧
      meshedThreeBusNetwork.HasNonnegQuadCost ∧
      meshedThreeBusNetwork.IsACOPFFeasible meshedThreeBusGen meshedThreeBusVoltages
        (meshedThreeBusNetwork.branchFlow meshedThreeBusVoltages) ∧
      meshedThreeBusNetwork.IsSOCRelaxationFeasible meshedThreeBusGen
        (fun i ↦ ‖meshedThreeBusVoltages i‖ ^ 2)
        (fun l ↦ meshedThreeBusVoltages (meshedThreeBusNetwork.fromBus l) *
          star (meshedThreeBusVoltages (meshedThreeBusNetwork.toBus l)))
        (meshedThreeBusNetwork.branchFlow meshedThreeBusVoltages) ∧
      meshedThreeBusNetwork.IsCurrentFlowBounded meshedThreeBusNetwork.sMax
        meshedThreeBusVoltages ∧
      (∀ l : Fin 3,
        ‖meshedThreeBusNetwork.branchFlowFrom meshedThreeBusVoltages l‖ ≤
          meshedThreeBusNetwork.exactBranchFlowUpperBound l) := by
  have hvpos : meshedThreeBusNetwork.HasPosVMin := fun _ ↦ by
    simp only [meshedThreeBusNetwork]; norm_num
  have hfeas := meshedThreeBus_acopfFeasible
  have hsoc := hfeas.isSOCRelaxationFeasible hvpos.hasNonnegVMin fun _ ↦ by
    simp only [meshedThreeBusNetwork]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have htap : meshedThreeBusNetwork.HasNonzeroTapRatio := by
    intro l; fin_cases l <;> simp only [meshedThreeBusNetwork] <;> norm_num
  have hbound : ∀ l : Fin 3,
      ‖meshedThreeBusNetwork.branchFlowFrom meshedThreeBusVoltages l‖ ≤
        meshedThreeBusNetwork.exactBranchFlowUpperBound l := fun l ↦
    meshedThreeBusNetwork.norm_branchFlowFrom_le_exactBranchFlowUpperBound (htap l)
      (hfeas.2.2.1 (meshedThreeBusNetwork.fromBus l)).2
      (hfeas.2.2.1 (meshedThreeBusNetwork.toBus l)).2
  refine ⟨?_, ?_, ?_, hvpos, ?_, ?_, ?_, ?_, hfeas, hsoc, meshedThreeBus_currentBounded, hbound⟩
  · intro l; fin_cases l <;> decide
  · intro l; simp only [meshedThreeBusNetwork]; norm_num
  · exact htap
  · intro _; simp only [meshedThreeBusNetwork]; norm_num
  · intro _; simp only [meshedThreeBusNetwork]; norm_num
  · refine ⟨fun _ ↦ by simp only [meshedThreeBusNetwork]; norm_num, fun _ ↦ ?_⟩
    rw [Network.gShunt_apply]
    simp only [meshedThreeBusNetwork]
    norm_num
  · intro _; simp only [meshedThreeBusNetwork]; norm_num

/-- All six directed branch flows on `meshedThreeBusNetwork` at `meshedThreeBusVoltages` are
strictly nonzero, witnessing that the joint feasibility solution is genuinely non-flat. -/
theorem meshedThreeBusNetwork_branchFlow_ne_zero (d : Fin 3 × Bool) :
    meshedThreeBusNetwork.branchFlow meshedThreeBusVoltages d ≠ 0 := by
  rcases meshedThreeBus_branchFlowFrom_vals with ⟨hf0, hf1, hf2⟩
  rcases meshedThreeBus_branchFlowTo_vals with ⟨ht0, ht1, ht2⟩
  rcases d with ⟨l, flag⟩
  have hl : l = 0 ∨ l = 1 ∨ l = 2 := (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) l
  cases flag
  · rw [Network.branchFlow_false]
    rcases hl with rfl | rfl | rfl
    · rw [hf0, ne_eq, Complex.ext_iff]; norm_num
    · rw [hf1, ne_eq, Complex.ext_iff]; norm_num
    · rw [hf2, ne_eq, Complex.ext_iff]; norm_num
  · rw [Network.branchFlow_true]
    rcases hl with rfl | rfl | rfl
    · rw [ht0, ne_eq, Complex.ext_iff]; norm_num
    · rw [ht1, ne_eq, Complex.ext_iff]; norm_num
    · rw [ht2, ne_eq, Complex.ext_iff]; norm_num

/-! ### Strict SOC relaxation separation, API infeasibility, and model boundary witnesses -/

/-- Passive 2-bus, 2-generator, 1-branch AC transmission network with `±30°` branch angle limits
and fixed unit voltage magnitudes `v^l = v^u = 1` where the SOC convex relaxation is feasible while
Model 1 AC-OPF has no feasible solution (must-run lower limit `p^{gl}_0 = 1 / 2` exceeds the
maximum active power `1 - cos(30°) = 1 - √3 / 2 < 1 / 2` transferable across `r = 1, x = 0`). -/
noncomputable def socStrictlyRelaxesACOPFWitness : Network Bool Bool Unit where
  refBus := false
  genBus k := k
  fromBus _ := false
  toBus _ := true
  sDemand i := if i then 1 else 0
  yShunt _ := 0
  vMin _ := 1
  vMax _ := 1
  vNom _ := 1
  sGenMin k := if k then 0 else (1 / 2 : ℝ)
  sGenMax _ := 2
  c2 _ := 1
  c1 _ := 1
  c0 _ := 0
  r _ := 1
  x _ := 0
  bCharge _ := 0
  tapRatio _ := 1
  phaseShift _ := 0
  sMax _ := 2
  angleMin _ := -(Real.pi / 6)
  angleMax _ := Real.pi / 6

/-- **Strict SOC relaxation separation**: `socStrictlyRelaxesACOPFWitness` admits a feasible SOC
relaxation point (`wBranch = 0`) yet admits no Model 1 AC-OPF feasible solution (`acopfOptValEReal
= ⊤` while `socOptValEReal ≠ ⊤`). -/
theorem socStrictlyRelaxesACOPFWitness_feasible_and_ac_infeasible :
    (∃ (sGen : Bool → ℂ) (wDiag : Bool → ℝ) (wBranch : Unit → ℂ) (sFlow : Unit × Bool → ℂ),
      socStrictlyRelaxesACOPFWitness.IsSOCRelaxationFeasible sGen wDiag wBranch sFlow) ∧
    (¬ ∃ (sGen : Bool → ℂ) (v : Bool → ℂ) (sFlow : Unit × Bool → ℂ),
      socStrictlyRelaxesACOPFWitness.IsACOPFFeasible sGen v sFlow) := by
  have hY : socStrictlyRelaxesACOPFWitness.branchAdmittance () = 1 := by
    rw [Network.branchAdmittance_def]
    apply Complex.ext <;> simp [socStrictlyRelaxesACOPFWitness]
  have hT : socStrictlyRelaxesACOPFWitness.branchTransformer () = 1 :=
    socStrictlyRelaxesACOPFWitness.branchTransformer_of_nominal rfl rfl
  constructor
  · refine ⟨fun k ↦ if k then 2 else 1, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 1, ?_⟩
    rw [Network.isSOCRelaxationFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      cases k
      · simp [socStrictlyRelaxesACOPFWitness]; norm_num
      · simp [socStrictlyRelaxesACOPFWitness]
    · intro i; simp [socStrictlyRelaxesACOPFWitness]
    · intro l
      rw [ProperCone.mem_rotatedSecondOrderCone_polarLiftVec_iff]
      simp
    · intro i
      have hGenSum :
          ∑ k ∈ Finset.univ.filter (fun k : Bool ↦ socStrictlyRelaxesACOPFWitness.genBus k = i),
            (if k then (2 : ℂ) else 1) = if i then 2 else 1 := by
        rw [Finset.sum_filter, Fintype.sum_bool]
        cases i <;> simp [socStrictlyRelaxesACOPFWitness]
      have hFlowSum :
          ∑ d ∈ Finset.univ.filter
              (fun d : Unit × Bool ↦ socStrictlyRelaxesACOPFWitness.srcBus d = i),
            (1 : ℂ) = 1 := by
        rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool,
          Network.srcBus_false, Network.srcBus_true]
        cases i <;> simp [socStrictlyRelaxesACOPFWitness]
      rw [hGenSum, hFlowSum]
      cases i
      · simp [socStrictlyRelaxesACOPFWitness]
      · simp [socStrictlyRelaxesACOPFWitness]; norm_num
    · rintro ⟨⟩
      rw [Network.socFlowFrom_apply, hY, hT]
      simp [socStrictlyRelaxesACOPFWitness]
    · rintro ⟨⟩
      rw [Network.socFlowTo_apply, hY, hT]
      simp [socStrictlyRelaxesACOPFWitness]
    · intro d
      rw [ProperCone.mem_secondOrderCone_diskVec_iff]
      simp [socStrictlyRelaxesACOPFWitness]
    · intro l
      simp [socStrictlyRelaxesACOPFWitness]
  · rintro ⟨sGen, v, sFlow, hfeas⟩
    rcases hfeas with ⟨_, hgen, hv, hbal, hff, _, _, hang⟩
    have hnorm0 : ‖v false‖ = 1 := le_antisymm (hv false).2 (hv false).1
    have hnorm1 : ‖v true‖ = 1 := le_antisymm (hv true).2 (hv true).1
    have hbal0_raw := hbal false
    have hGen0Sum :
        ∑ k ∈ Finset.univ.filter (fun k : Bool ↦ socStrictlyRelaxesACOPFWitness.genBus k = false),
          sGen k = sGen false := by
      rw [Finset.sum_filter, Fintype.sum_bool]
      simp [socStrictlyRelaxesACOPFWitness]
    have hFlow0Sum :
        ∑ d ∈ Finset.univ.filter
            (fun d : Unit × Bool ↦ socStrictlyRelaxesACOPFWitness.srcBus d = false),
          sFlow d = sFlow ((), false) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool,
        Network.srcBus_false, Network.srcBus_true]
      simp [socStrictlyRelaxesACOPFWitness]
    rw [hGen0Sum, hFlow0Sum] at hbal0_raw
    have hbal0 := congrArg Complex.re hbal0_raw
    simp only [socStrictlyRelaxesACOPFWitness, ite_eq_right Bool.false_ne_true, zero_mul,
      sub_zero] at hbal0
    have hsflow : (sFlow ((), false)).re =
        1 - (v false * star (v true)).re := by
      rw [hff (), Network.branchFlowFrom_apply, hY, hT]
      simp [socStrictlyRelaxesACOPFWitness, hnorm0]
    have hgen0 : (1 / 2 : ℝ) ≤ (sGen false).re := by
      have hk := (isComplexBoxBounded_iff _ _ _).mp (hgen false)
      simpa [socStrictlyRelaxesACOPFWitness] using hk.1
    have hre_prod : (v false * star (v true)).re =
        Real.cos (Complex.arg (v false * star (v true))) := by
      rw [← Complex.norm_mul_cos_arg, norm_mul, norm_star, hnorm0, hnorm1, one_mul, one_mul]
    have hang0 : -(Real.pi / 6) ≤ Complex.arg (v false * star (v true)) ∧
        Complex.arg (v false * star (v true)) ≤ Real.pi / 6 := by
      simpa [socStrictlyRelaxesACOPFWitness] using hang ()
    have hcos_ge : Real.sqrt 3 / 2 ≤ Real.cos (Complex.arg (v false * star (v true))) := by
      rw [← Real.cos_pi_div_six, ← Real.cos_abs (Complex.arg (v false * star (v true)))]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, (abs_le.mpr hang0).trans (by linarith [Real.pi_pos])⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (abs_le.mpr hang0)
    have hsqrt3 : (1 : ℝ) < Real.sqrt 3 :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith

/-- **API active-demand congestion infeasibility witness**: scaling active power demands on
`meshedThreeBusNetwork` by `α = 4` causes aggregate active demand (`4 * (1406679 / 1210000) > 4`)
to exceed total maximum active generation capacity (`2 + 2 = 4`), leaving the API-scaled network
infeasible for Model 1 AC-OPF. -/
theorem meshedThreeBusNetwork_api_infeasible :
    ¬ ∃ (sGen : Fin 2 → ℂ) (v : Fin 3 → ℂ) (sFlow : Fin 3 × Bool → ℂ),
      (meshedThreeBusNetwork.withScaledActiveDemand 4).IsACOPFFeasible sGen v sFlow := by
  refine Network.not_exists_isACOPFFeasible_withScaledActiveDemand
    meshedThreeBusNetwork_joint_consistent.2.2.2.2.2.2.1
    meshedThreeBusNetwork_joint_consistent.2.2.1 ?_
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, Network.pGenMax_apply, Network.pDemand_apply,
    meshedThreeBusNetwork]
  norm_num

/-- Concrete lossless (`r = 0, x = 1`), non-phase-shifting (`t = 1, θ^t = 0`) two-bus branch
satisfying every hypothesis of Section 5.3's thermal-subsumption theorem
(`abs_arg_le_defaultAngleBoundRad_of_branchFlowFrom`). -/
noncomputable def losslessSubsumptionWitness : Network Bool Bool Unit where
  refBus := false
  genBus k := k
  fromBus _ := false
  toBus _ := true
  sDemand _ := 0
  yShunt _ := 0
  vMin _ := 1
  vMax _ := 1
  vNom _ := 1
  sGenMin _ := -1
  sGenMax _ := 1
  c2 _ := 0
  c1 _ := 1
  c0 _ := 0
  r _ := 0
  x _ := 1
  bCharge _ := 0
  tapRatio _ := 1
  phaseShift _ := 0
  sMax _ := 1 / 2
  angleMin _ := -(Real.pi / 2)
  angleMax _ := Real.pi / 2

/-- Non-flat unit-modulus voltage profile on `losslessSubsumptionWitness` using the rational
Pythagorean phasor `V₁ = 24 / 25 - (7 / 25) i` (`‖V₁‖ = 1`), yielding a nonzero phase angle
difference `arg(V₀ V₁^*) = arctan(7 / 24) > 0` while keeping `‖S_{01}‖ = √(2 / 25) ≤ 1 / 2`. -/
noncomputable def losslessSubsumptionVoltages : Bool → ℂ
  | false => 1
  | true => ⟨24 / 25, -7 / 25⟩

/-- Non-vacuity verification of Section 5.3's thermal-limit subsumption theorem
`abs_arg_le_defaultAngleBoundRad_of_branchFlowFrom` on `losslessSubsumptionWitness` at the
non-flat unit-modulus voltage profile `losslessSubsumptionVoltages`: the thermal constraint holds,
the branch phase angle difference is strictly nonzero, and `|arg(V₀ V₁^*)| ≤ defaultAngleBoundRad`.
-/
theorem losslessSubsumptionWitness_abs_arg_le :
    ‖losslessSubsumptionWitness.branchFlowFrom losslessSubsumptionVoltages ()‖ ≤
        losslessSubsumptionWitness.sMax () ∧
      0 < |(losslessSubsumptionVoltages (losslessSubsumptionWitness.fromBus ()) *
        star (losslessSubsumptionVoltages (losslessSubsumptionWitness.toBus ()))).arg| ∧
      |(losslessSubsumptionVoltages (losslessSubsumptionWitness.fromBus ()) *
        star (losslessSubsumptionVoltages (losslessSubsumptionWitness.toBus ()))).arg| ≤
        defaultAngleBoundRad := by
  have hY : losslessSubsumptionWitness.branchAdmittance () = -Complex.I := by
    rw [Network.branchAdmittance_def]
    apply Complex.ext <;> simp [losslessSubsumptionWitness]
  have hT : losslessSubsumptionWitness.branchTransformer () = 1 :=
    losslessSubsumptionWitness.branchTransformer_of_nominal rfl rfl
  have hnorm0 : ‖losslessSubsumptionVoltages false‖ = 1 := by
    simp [losslessSubsumptionVoltages]
  have hnorm1 : ‖losslessSubsumptionVoltages true‖ = 1 := by
    rw [Complex.norm_def]
    have hsq : Complex.normSq (losslessSubsumptionVoltages true) = 1 := by
      simp [losslessSubsumptionVoltages, Complex.normSq_apply]; norm_num
    rw [hsq, Real.sqrt_one]
  have hflow_val :
      losslessSubsumptionWitness.branchFlowFrom losslessSubsumptionVoltages () =
        ⟨7 / 25, 1 / 25⟩ := by
    rw [Network.branchFlowFrom_apply, hY, hT]
    simp only [losslessSubsumptionWitness, losslessSubsumptionVoltages, norm_one]
    apply Complex.ext <;> simp <;> norm_num
  have htherm :
      ‖losslessSubsumptionWitness.branchFlowFrom losslessSubsumptionVoltages ()‖ ≤
        losslessSubsumptionWitness.sMax () := by
    rw [hflow_val]
    refine norm_le_of_normSq_le ?_ ?_
    · simp [losslessSubsumptionWitness]
    · simp [losslessSubsumptionWitness, Complex.normSq_apply]; norm_num
  have hprod_re :
      0 < (losslessSubsumptionVoltages (losslessSubsumptionWitness.fromBus ()) *
        star (losslessSubsumptionVoltages (losslessSubsumptionWitness.toBus ()))).re := by
    simp [losslessSubsumptionWitness, losslessSubsumptionVoltages]
  have hprod_im :
      (losslessSubsumptionVoltages (losslessSubsumptionWitness.fromBus ()) *
        star (losslessSubsumptionVoltages (losslessSubsumptionWitness.toBus ()))).im ≠ 0 := by
    simp [losslessSubsumptionWitness, losslessSubsumptionVoltages]
  have hstab :
      |(losslessSubsumptionVoltages (losslessSubsumptionWitness.fromBus ()) *
        star (losslessSubsumptionVoltages (losslessSubsumptionWitness.toBus ()))).arg| ≤
        Real.pi / 2 :=
    (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hprod_re)).le
  have harg_nz :
      (losslessSubsumptionVoltages (losslessSubsumptionWitness.fromBus ()) *
        star (losslessSubsumptionVoltages (losslessSubsumptionWitness.toBus ()))).arg ≠ 0 := by
    intro hzero
    exact hprod_im ((Complex.arg_eq_zero_iff.mp hzero).2)
  refine ⟨htherm, abs_pos.mpr harg_nz, ?_⟩
  refine losslessSubsumptionWitness.abs_arg_le_defaultAngleBoundRad_of_branchFlowFrom
    (l := ()) (v := losslessSubsumptionVoltages) rfl one_ne_zero one_ne_zero rfl
    (by simp [losslessSubsumptionWitness]) (by simp [losslessSubsumptionWitness])
    (by simp [losslessSubsumptionWitness, hnorm0])
    (by simp [losslessSubsumptionWitness, hnorm1]) hstab ?_ htherm
  rw [hY, norm_neg, Complex.norm_I]
  simp [losslessSubsumptionWitness]

/-- Off-nominal transformer network (`t_l = 1 / 2`, zero line charging, `±30°` angle bounds, equal
upper bus voltage limits `v^u = 1`) demonstrating that `TL-UB` strictly underestimates
`‖branchFlowFrom‖` under off-nominal tap ratios. -/
noncomputable def offNominalTapExceedanceWitness : Network Bool Bool Unit where
  refBus := false
  genBus k := k
  fromBus _ := false
  toBus _ := true
  sDemand _ := 0
  yShunt _ := 0
  vMin _ := 9 / 10
  vMax _ := 1
  vNom _ := 1
  sGenMin _ := -10
  sGenMax _ := 10
  c2 _ := 0
  c1 _ := 1
  c0 _ := 0
  r _ := 1
  x _ := 1
  bCharge _ := 0
  tapRatio _ := 1 / 2
  phaseShift _ := 0
  sMax := fun _ ↦ 10
  angleMin _ := -(Real.pi / 6)
  angleMax _ := Real.pi / 6

/-- Off-nominal tap-ratio exceedance witness (`t = 1 / 2`, `±30°` angle bounds, equal upper bus
voltages `v^u = 1`): `tlUB` strictly underestimates `‖branchFlowFrom‖` even on the flat voltage
profile `V₀ = V₁ = 1`. -/
theorem offNominalTapExceedanceWitness_tlUB_lt_norm :
    offNominalTapExceedanceWitness.tlUB () <
      ‖offNominalTapExceedanceWitness.branchFlowFrom (fun _ ↦ 1) ()‖ := by
  rw [Network.branchFlowFrom_apply]
  have hY : offNominalTapExceedanceWitness.branchAdmittance () ≠ 0 := by
    rw [offNominalTapExceedanceWitness.branchAdmittance_eq_inv ()]
    exact inv_ne_zero ((offNominalTapExceedanceWitness.branchImpedance_ne_zero_iff ()).mpr
      (by simp only [offNominalTapExceedanceWitness]; norm_num))
  refine offNominalTapExceedanceWitness.tlUB_lt_norm_of_offNominalTap (l := ()) (v := fun _ ↦ 1)
    (by simp only [offNominalTapExceedanceWitness])
    (by simp only [offNominalTapExceedanceWitness]; norm_num)
    (by simp only [offNominalTapExceedanceWitness])
    hY
    (by simp only [offNominalTapExceedanceWitness])
    (by simp only [offNominalTapExceedanceWitness]; norm_num)
    (by simp only [offNominalTapExceedanceWitness, Complex.ofReal_one])
    (by simp only [offNominalTapExceedanceWitness, Complex.ofReal_one]) ?_
  have hdiff : offNominalTapExceedanceWitness.angleDiffMax () = Real.pi / 6 := by
    rw [Network.angleDiffMax_apply]
    simp only [offNominalTapExceedanceWitness, abs_neg]
    rw [abs_of_pos (by positivity), max_self]
  rw [hdiff, Real.cos_pi_div_six]
  have hsqrt_le : Real.sqrt (2 - 2 * (Real.sqrt 3 / 2)) < 2 := by
    have hgt : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have htap : |(1 : ℝ) / (1 / 2 : ℝ) ^ 2 - 1 / (1 / 2 : ℝ)| = 2 := by norm_num
  have ht_val : offNominalTapExceedanceWitness.tapRatio () = 1 / 2 := rfl
  rw [ht_val, htap]
  exact hsqrt_le

end Witnesses

end Papers.arxiv_1908_02788

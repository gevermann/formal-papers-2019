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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_1908_02788.Network

/-!
# AC-OPF Model Extensions: Current Flow Limits, Asymmetric Branch Charging, and Capability Curves

Mathematical formalization of the AC Optimal Power Flow (AC-OPF) model extensions in Appendix A
(`\appendix[Extensions and Alternative Applications]`) of `arXiv:1908.02788v2` (`2021-01-04`,
`main.tex`, lines 1429--1483), together with their exact algebraic
and geometric relationships to the baseline AC-OPF specification of Section 2 (`\label{sec:acopf}`):

1. **Current flow limits (Appendix A.1, Eqs. `(6a)`--`(6c)`)**: defines complex branch current
   injections `branchCurrentFrom` (`I_{lij}`), `branchCurrentTo` (`I_{lji}`), unified directed
   current `branchCurrent`, and magnitude bounds `IsCurrentFlowBounded` (`|I_{lij}| ≤ I^u_l`).
   Proves the fundamental complex power--current identities `S_{lij} = V_i I^*_{lij}` and
   `S_{lji} = V_j I^*_{lji}` matching Eqs. `(2f)`--`(2g)` (`mul_star_branchCurrentFrom`,
   `mul_star_branchCurrentTo`), the norm factorization `|V_i I^*_{lij}| = |V_i| |I_{lij}|`
   (`norm_mul_star_branchCurrent`), and the per-unit comparison laws when `I^u_l = s^u_l` under
   unit, sub-unit, and super-unit bus voltage magnitudes.
2. **Asymmetric complex branch charging (Appendix A.2, Eqs. `(7a)`--`(7b)`)**: defines generalized
   from-side and to-side complex branch power flows `generalizedFlowFrom` and `generalizedFlowTo`
   incorporating complex charging admittances `Y^c_{lij}` and `Y^c_{lji}`. Proves that symmetric
   purely susceptive charging `piSymmetricCharge` (`i b^c_l / 2`) specializes Eqs. `(7a)`--`(7b)`
   back to the Pi-circuit flows of Eqs. `(2f)`--`(2g)`, and derives the exact active power loss
   decomposition across series conductance and asymmetric shunt charging conductances when
   `t_l ≠ 0` (`generalizedFlowFrom_add_generalizedFlowTo_re`).
3. **Piecewise-linear generator capability curves (Appendix A.3)**: defines planar linear
   halfspaces `Halfspace2D` and convex polyhedral capability sets `polyhedralCapabilitySet` in the
   complex `(p^g, q^g)` plane, proves convexity (`convex_polyhedralCapabilitySet`) and closedness
   (`isClosed_polyhedralCapabilitySet`), constructs the exact four-halfspace representation
   `boxCapabilityCuts` of independent rectangular generator bounds (`Eq. (2c)`), and proves that
   adding a diagonal thermal cut `p^g + q^g ≤ M` with `M < p^{gu} + q^{gu}` yields a nonempty
   strict subset coupling active and reactive generation.

## Main declarations

- `Papers.arxiv_1908_02788.Network.branchCurrentFrom`,
  `Papers.arxiv_1908_02788.Network.branchCurrentTo`,
  `Papers.arxiv_1908_02788.Network.branchCurrent`,
  `Papers.arxiv_1908_02788.Network.IsCurrentFlowBounded`
- `Papers.arxiv_1908_02788.Network.mul_star_branchCurrentFrom`,
  `Papers.arxiv_1908_02788.Network.mul_star_branchCurrentTo`,
  `Papers.arxiv_1908_02788.Network.norm_mul_star_branchCurrent`
- `Papers.arxiv_1908_02788.Network.apparentPower_le_iff_current_le_of_norm_eq_one`,
  `Papers.arxiv_1908_02788.Network.apparentPower_le_of_current_le_of_norm_le_one`,
  `Papers.arxiv_1908_02788.Network.current_le_of_apparentPower_le_of_one_le_norm`,
  `Papers.arxiv_1908_02788.Network.isCurrentFlowBounded_sMax_iff_of_norm_eq_one`
- `Papers.arxiv_1908_02788.Network.generalizedFlowFrom`,
  `Papers.arxiv_1908_02788.Network.generalizedFlowTo`,
  `Papers.arxiv_1908_02788.Network.piSymmetricCharge`
- `Papers.arxiv_1908_02788.Network.generalizedFlowFrom_piSymmetricCharge`,
  `Papers.arxiv_1908_02788.Network.generalizedFlowTo_piSymmetricCharge`,
  `Papers.arxiv_1908_02788.Network.generalizedFlowFrom_add_generalizedFlowTo`,
  `Papers.arxiv_1908_02788.Network.generalizedFlowFrom_add_generalizedFlowTo_re`
- `Papers.arxiv_1908_02788.Halfspace2D`,
  `Papers.arxiv_1908_02788.polyhedralCapabilitySet`,
  `Papers.arxiv_1908_02788.boxCapabilityCuts`
- `Papers.arxiv_1908_02788.convex_polyhedralCapabilitySet`,
  `Papers.arxiv_1908_02788.isClosed_polyhedralCapabilitySet`,
  `Papers.arxiv_1908_02788.mem_polyhedralCapabilitySet_boxCapabilityCuts_iff`,
  `Papers.arxiv_1908_02788.polyhedralCapabilitySet_insert_diag_ssubset_boxCapabilityCuts`,
  `Papers.arxiv_1908_02788.nonempty_polyhedralCapabilitySet_insert_diag`

## Source correspondence

- Appendix A.1, Current Flow Limits (`main.tex`, lines 1433--1446, Eqs. `(6a)`--`(6c)`), related
  to Model 1 (`\label{model:acopf}`, `\label{eq:acopf:5}`--`\label{eq:acopf:7}`, lines 285--287):
  `branchCurrentFrom`, `branchCurrentTo`, `branchCurrent`, `IsCurrentFlowBounded`,
  `mul_star_branchCurrentFrom`, `mul_star_branchCurrentTo`, `norm_mul_star_branchCurrent`,
  `apparentPower_le_iff_current_le_of_norm_eq_one`,
  `apparentPower_le_of_current_le_of_norm_le_one`,
  `current_le_of_apparentPower_le_of_one_le_norm`.
- Appendix A.2, Branch Charging Model (`main.tex`, lines 1459--1470, Eqs. `(7a)`--`(7b)`):
  `generalizedFlowFrom`, `generalizedFlowTo`, `piSymmetricCharge`,
  `generalizedFlowFrom_piSymmetricCharge`, `generalizedFlowTo_piSymmetricCharge`,
  `generalizedFlowFrom_add_generalizedFlowTo`, `generalizedFlowFrom_add_generalizedFlowTo_re`.
- Appendix A.3, Generator Capability Curves (`main.tex`, lines 1471--1473), related to Model 1
  (`\label{eq:acopf:2}`, line 282): `Halfspace2D`, `polyhedralCapabilitySet`,
  `convex_polyhedralCapabilitySet`, `isClosed_polyhedralCapabilitySet`, `boxCapabilityCuts`,
  `mem_polyhedralCapabilitySet_boxCapabilityCuts_iff`,
  `polyhedralCapabilitySet_insert_diag_ssubset_boxCapabilityCuts`,
  `nonempty_polyhedralCapabilitySet_insert_diag`.
-/

@[expose] public section

namespace Papers.arxiv_1908_02788

namespace Network

section CurrentFlowLimits

variable {Bus Gen Branch : Type*} (G : Network Bus Gen Branch)

/-- Complex current injection `I_{lij}` into the forward ("from") end `(l, i, j) ∈ E` of branch `l`
under bus voltages `v`, from Eq. `(6a)`. -/
noncomputable def branchCurrentFrom (v : Bus → ℂ) (l : Branch) : ℂ :=
  (G.branchAdmittance l + Complex.I * ((G.bCharge l : ℂ) / 2)) *
      (v (G.fromBus l) / (‖G.branchTransformer l‖ : ℂ) ^ 2) -
    G.branchAdmittance l * (v (G.toBus l) / star (G.branchTransformer l))

/-- Complex current injection `I_{lji}` into the reverse ("to") end `(l, j, i) ∈ E^R` of branch `l`
under bus voltages `v`, from Eq. `(6b)`. -/
noncomputable def branchCurrentTo (v : Bus → ℂ) (l : Branch) : ℂ :=
  (G.branchAdmittance l + Complex.I * ((G.bCharge l : ℂ) / 2)) * v (G.toBus l) -
    G.branchAdmittance l * (v (G.fromBus l) / G.branchTransformer l)

/-- Directed complex branch current `I_{lij}` on `(l, i, j) ∈ E ∪ E^R`, selecting
`branchCurrentFrom` for `false` (forward orientation) and `branchCurrentTo` for `true` (reverse
orientation). -/
noncomputable def branchCurrent (v : Bus → ℂ) (d : Branch × Bool) : ℂ :=
  if d.2 then G.branchCurrentTo v d.1 else G.branchCurrentFrom v d.1

/-- Current magnitude limit predicate `|I_{lij}| ≤ I^u_l` across all directed branch ends
`d ∈ E ∪ E^R`, from Eq. `(6c)`. -/
def IsCurrentFlowBounded (iMax : Branch → ℝ) (v : Bus → ℂ) : Prop :=
  ∀ d : Branch × Bool, ‖G.branchCurrent v d‖ ≤ iMax d.1

lemma branchCurrentFrom_def :
    G.branchCurrentFrom =
      fun v l ↦
        (G.branchAdmittance l + Complex.I * ((G.bCharge l : ℂ) / 2)) *
            (v (G.fromBus l) / (‖G.branchTransformer l‖ : ℂ) ^ 2) -
          G.branchAdmittance l * (v (G.toBus l) / star (G.branchTransformer l)) :=
  rfl

lemma branchCurrentFrom_apply (v : Bus → ℂ) (l : Branch) :
    G.branchCurrentFrom v l =
      (G.branchAdmittance l + Complex.I * ((G.bCharge l : ℂ) / 2)) *
          (v (G.fromBus l) / (‖G.branchTransformer l‖ : ℂ) ^ 2) -
        G.branchAdmittance l * (v (G.toBus l) / star (G.branchTransformer l)) :=
  rfl

lemma branchCurrentTo_def :
    G.branchCurrentTo =
      fun v l ↦
        (G.branchAdmittance l + Complex.I * ((G.bCharge l : ℂ) / 2)) * v (G.toBus l) -
          G.branchAdmittance l * (v (G.fromBus l) / G.branchTransformer l) :=
  rfl

lemma branchCurrentTo_apply (v : Bus → ℂ) (l : Branch) :
    G.branchCurrentTo v l =
      (G.branchAdmittance l + Complex.I * ((G.bCharge l : ℂ) / 2)) * v (G.toBus l) -
        G.branchAdmittance l * (v (G.fromBus l) / G.branchTransformer l) :=
  rfl

lemma branchCurrent_def :
    G.branchCurrent =
      fun v d ↦ if d.2 then G.branchCurrentTo v d.1 else G.branchCurrentFrom v d.1 :=
  rfl

@[simp, grind =] lemma branchCurrent_false (v : Bus → ℂ) (l : Branch) :
    G.branchCurrent v (l, false) = G.branchCurrentFrom v l :=
  rfl

@[simp, grind =] lemma branchCurrent_true (v : Bus → ℂ) (l : Branch) :
    G.branchCurrent v (l, true) = G.branchCurrentTo v l :=
  rfl

lemma isCurrentFlowBounded_def (iMax : Branch → ℝ) (v : Bus → ℂ) :
    G.IsCurrentFlowBounded iMax v ↔ ∀ d : Branch × Bool, ‖G.branchCurrent v d‖ ≤ iMax d.1 :=
  Iff.rfl

@[simp, grind =] lemma isCurrentFlowBounded_iff (iMax : Branch → ℝ) (v : Bus → ℂ) :
    G.IsCurrentFlowBounded iMax v ↔ ∀ d : Branch × Bool, ‖G.branchCurrent v d‖ ≤ iMax d.1 :=
  Iff.rfl

/-- Complex power `V_i I^*_{lij}` at the forward end of branch `l` equals the Pi-circuit power flow
expression of Eq. `(2f)`. -/
theorem mul_star_branchCurrentFrom (v : Bus → ℂ) (l : Branch) :
    v (G.fromBus l) * star (G.branchCurrentFrom v l) =
      (star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)) *
          ((‖v (G.fromBus l)‖ : ℂ) ^ 2 / (‖G.branchTransformer l‖ : ℂ) ^ 2) -
        star (G.branchAdmittance l) *
          (v (G.fromBus l) * star (v (G.toBus l)) / G.branchTransformer l) := by
  rw [branchCurrentFrom_apply, ← Complex.mul_conj' (v (G.fromBus l))]
  simp only [Complex.star_def, map_sub, map_mul, map_add, map_div₀, map_pow, Complex.conj_I,
    Complex.conj_ofReal, map_ofNat, Complex.conj_conj]
  ring

/-- Complex power `V_j I^*_{lji}` at the reverse end of branch `l` equals the Pi-circuit power flow
expression of Eq. `(2g)`. -/
theorem mul_star_branchCurrentTo (v : Bus → ℂ) (l : Branch) :
    v (G.toBus l) * star (G.branchCurrentTo v l) =
      (star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)) *
          (‖v (G.toBus l)‖ : ℂ) ^ 2 -
        star (G.branchAdmittance l) *
          (star (v (G.fromBus l)) * v (G.toBus l) / star (G.branchTransformer l)) := by
  rw [branchCurrentTo_apply, ← Complex.mul_conj' (v (G.toBus l))]
  simp only [Complex.star_def, map_sub, map_mul, map_add, map_div₀, Complex.conj_I,
    Complex.conj_ofReal, map_ofNat]
  ring

/-- Apparent power magnitude `|V_i I^*_{lij}|` at directed branch end `d` equals the product of
sending-bus voltage magnitude `|V_i|` and current magnitude `|I_{lij}|`. -/
theorem norm_mul_star_branchCurrent (v : Bus → ℂ) (d : Branch × Bool) :
    ‖v (G.srcBus d) * star (G.branchCurrent v d)‖ =
      ‖v (G.srcBus d)‖ * ‖G.branchCurrent v d‖ := by
  rw [norm_mul, norm_star]

/-- At unit sending-bus voltage magnitude (`‖v (G.srcBus d)‖ = 1`), the apparent power thermal
limit `‖v (G.srcBus d) * star (G.branchCurrent v d)‖ ≤ G.sMax d.1` is equivalent to the per-unit
current magnitude limit `‖G.branchCurrent v d‖ ≤ G.sMax d.1`. -/
theorem apparentPower_le_iff_current_le_of_norm_eq_one {v : Bus → ℂ} {d : Branch × Bool}
    (hv : ‖v (G.srcBus d)‖ = 1) :
    ‖v (G.srcBus d) * star (G.branchCurrent v d)‖ ≤ G.sMax d.1 ↔
      ‖G.branchCurrent v d‖ ≤ G.sMax d.1 := by
  rw [G.norm_mul_star_branchCurrent v d, hv, one_mul]

/-- Under sub-unit sending-bus voltage magnitude (`‖v (G.srcBus d)‖ ≤ 1`), a per-unit current
magnitude bound `‖G.branchCurrent v d‖ ≤ G.sMax d.1` implies the corresponding apparent power
bound `‖v (G.srcBus d) * star (G.branchCurrent v d)‖ ≤ G.sMax d.1`. -/
theorem apparentPower_le_of_current_le_of_norm_le_one {v : Bus → ℂ} {d : Branch × Bool}
    (hv : ‖v (G.srcBus d)‖ ≤ 1) (hi : ‖G.branchCurrent v d‖ ≤ G.sMax d.1) :
    ‖v (G.srcBus d) * star (G.branchCurrent v d)‖ ≤ G.sMax d.1 := by
  rw [G.norm_mul_star_branchCurrent v d]
  calc
    ‖v (G.srcBus d)‖ * ‖G.branchCurrent v d‖ ≤ 1 * ‖G.branchCurrent v d‖ :=
      mul_le_mul_of_nonneg_right hv (norm_nonneg _)
    _ = ‖G.branchCurrent v d‖ := one_mul _
    _ ≤ G.sMax d.1 := hi

/-- Under super-unit sending-bus voltage magnitude (`1 ≤ ‖v (G.srcBus d)‖`), an apparent power
bound `‖v (G.srcBus d) * star (G.branchCurrent v d)‖ ≤ G.sMax d.1` implies the per-unit current
magnitude bound `‖G.branchCurrent v d‖ ≤ G.sMax d.1`. -/
theorem current_le_of_apparentPower_le_of_one_le_norm {v : Bus → ℂ} {d : Branch × Bool}
    (hv : 1 ≤ ‖v (G.srcBus d)‖)
    (hs : ‖v (G.srcBus d) * star (G.branchCurrent v d)‖ ≤ G.sMax d.1) :
    ‖G.branchCurrent v d‖ ≤ G.sMax d.1 := by
  rw [G.norm_mul_star_branchCurrent v d] at hs
  calc
    ‖G.branchCurrent v d‖ = 1 * ‖G.branchCurrent v d‖ := (one_mul _).symm
    _ ≤ ‖v (G.srcBus d)‖ * ‖G.branchCurrent v d‖ :=
      mul_le_mul_of_nonneg_right hv (norm_nonneg _)
    _ ≤ G.sMax d.1 := hs

/-- When all bus voltage magnitudes equal `1` per unit, network-wide current flow bounds with
`iMax = G.sMax` are equivalent to apparent power bounds `|V_i I^*_{lij}| ≤ s^u_l` on every
directed branch end. -/
theorem isCurrentFlowBounded_sMax_iff_of_norm_eq_one {v : Bus → ℂ}
    (hv : ∀ i : Bus, ‖v i‖ = 1) :
    G.IsCurrentFlowBounded G.sMax v ↔
      ∀ d : Branch × Bool, ‖v (G.srcBus d) * star (G.branchCurrent v d)‖ ≤ G.sMax d.1 := by
  rw [isCurrentFlowBounded_iff]
  refine forall_congr' fun d ↦ ?_
  exact (G.apparentPower_le_iff_current_le_of_norm_eq_one (hv (G.srcBus d))).symm

end CurrentFlowLimits

section BranchChargingModel

variable {Bus Gen Branch : Type*} (G : Network Bus Gen Branch)

/-- Generalized complex branch power flow `S_{lij}` at the forward ("from") end `(l, i, j) ∈ E`
with from-side complex charging admittance `Y^c_{lij}`, from Eq. `(7a)`. -/
noncomputable def generalizedFlowFrom (yChargeFrom : Branch → ℂ) (v : Bus → ℂ)
    (l : Branch) : ℂ :=
  star (G.branchAdmittance l + yChargeFrom l) *
      ((‖v (G.fromBus l)‖ : ℂ) ^ 2 / (‖G.branchTransformer l‖ : ℂ) ^ 2) -
    star (G.branchAdmittance l) * (v (G.fromBus l) * star (v (G.toBus l)) / G.branchTransformer l)

/-- Generalized complex branch power flow `S_{lji}` at the reverse ("to") end `(l, j, i) ∈ E^R`
with to-side complex charging admittance `Y^c_{lji}`, from Eq. `(7b)`. -/
noncomputable def generalizedFlowTo (yChargeTo : Branch → ℂ) (v : Bus → ℂ)
    (l : Branch) : ℂ :=
  star (G.branchAdmittance l + yChargeTo l) * (‖v (G.toBus l)‖ : ℂ) ^ 2 -
    star (G.branchAdmittance l) *
      (star (v (G.fromBus l)) * v (G.toBus l) / star (G.branchTransformer l))

/-- Symmetric purely susceptive half-line charging admittance `i (b^c_l / 2)` of the baseline
Pi-circuit branch model in Section 2. -/
noncomputable def piSymmetricCharge (l : Branch) : ℂ :=
  Complex.I * ((G.bCharge l : ℂ) / 2)

lemma generalizedFlowFrom_def :
    G.generalizedFlowFrom =
      fun yChargeFrom v l ↦
        star (G.branchAdmittance l + yChargeFrom l) *
            ((‖v (G.fromBus l)‖ : ℂ) ^ 2 / (‖G.branchTransformer l‖ : ℂ) ^ 2) -
          star (G.branchAdmittance l) *
            (v (G.fromBus l) * star (v (G.toBus l)) / G.branchTransformer l) :=
  rfl

lemma generalizedFlowFrom_apply (yChargeFrom : Branch → ℂ) (v : Bus → ℂ) (l : Branch) :
    G.generalizedFlowFrom yChargeFrom v l =
      star (G.branchAdmittance l + yChargeFrom l) *
          ((‖v (G.fromBus l)‖ : ℂ) ^ 2 / (‖G.branchTransformer l‖ : ℂ) ^ 2) -
        star (G.branchAdmittance l) *
          (v (G.fromBus l) * star (v (G.toBus l)) / G.branchTransformer l) :=
  rfl

lemma generalizedFlowTo_def :
    G.generalizedFlowTo =
      fun yChargeTo v l ↦
        star (G.branchAdmittance l + yChargeTo l) * (‖v (G.toBus l)‖ : ℂ) ^ 2 -
          star (G.branchAdmittance l) *
            (star (v (G.fromBus l)) * v (G.toBus l) / star (G.branchTransformer l)) :=
  rfl

lemma generalizedFlowTo_apply (yChargeTo : Branch → ℂ) (v : Bus → ℂ) (l : Branch) :
    G.generalizedFlowTo yChargeTo v l =
      star (G.branchAdmittance l + yChargeTo l) * (‖v (G.toBus l)‖ : ℂ) ^ 2 -
        star (G.branchAdmittance l) *
          (star (v (G.fromBus l)) * v (G.toBus l) / star (G.branchTransformer l)) :=
  rfl

lemma piSymmetricCharge_def :
    G.piSymmetricCharge = fun l ↦ Complex.I * ((G.bCharge l : ℂ) / 2) :=
  rfl

@[simp, grind =] lemma piSymmetricCharge_apply (l : Branch) :
    G.piSymmetricCharge l = Complex.I * ((G.bCharge l : ℂ) / 2) :=
  rfl

/-- Evaluating `generalizedFlowFrom` at the symmetric Pi-circuit charging admittance
`piSymmetricCharge` recovers the baseline forward power flow `V_i I^*_{lij}` of Eq. `(2f)`. -/
theorem generalizedFlowFrom_piSymmetricCharge (v : Bus → ℂ) (l : Branch) :
    G.generalizedFlowFrom G.piSymmetricCharge v l =
      v (G.fromBus l) * star (G.branchCurrentFrom v l) := by
  rw [generalizedFlowFrom_apply, piSymmetricCharge_apply, mul_star_branchCurrentFrom]
  have hstar :
      star (G.branchAdmittance l + Complex.I * ((G.bCharge l : ℂ) / 2)) =
        star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2) := by
    simp only [star_add, star_mul', Complex.star_def, map_div₀, Complex.conj_I,
      Complex.conj_ofReal, map_ofNat]
    ring
  rw [hstar]

/-- Evaluating `generalizedFlowTo` at the symmetric Pi-circuit charging admittance
`piSymmetricCharge` recovers the baseline reverse power flow `V_j I^*_{lji}` of Eq. `(2g)`. -/
theorem generalizedFlowTo_piSymmetricCharge (v : Bus → ℂ) (l : Branch) :
    G.generalizedFlowTo G.piSymmetricCharge v l =
      v (G.toBus l) * star (G.branchCurrentTo v l) := by
  rw [generalizedFlowTo_apply, piSymmetricCharge_apply, mul_star_branchCurrentTo]
  have hstar :
      star (G.branchAdmittance l + Complex.I * ((G.bCharge l : ℂ) / 2)) =
        star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2) := by
    simp only [star_add, star_mul', Complex.star_def, map_div₀, Complex.conj_I,
      Complex.conj_ofReal, map_ofNat]
    ring
  rw [hstar]

/-- For nonzero transformer tap ratio `G.tapRatio l ≠ 0`, the total complex power injected into
both ends of branch `l` under asymmetric charging decomposes into from-side shunt charging,
to-side shunt charging, and series branch impedance power across `V_i / T_l - V_j`. -/
theorem generalizedFlowFrom_add_generalizedFlowTo (yChargeFrom yChargeTo : Branch → ℂ)
    (v : Bus → ℂ) {l : Branch} (ht : G.tapRatio l ≠ 0) :
    G.generalizedFlowFrom yChargeFrom v l + G.generalizedFlowTo yChargeTo v l =
      star (yChargeFrom l) * ((‖v (G.fromBus l)‖ : ℂ) ^ 2 / (G.tapRatio l : ℂ) ^ 2) +
        star (yChargeTo l) * (‖v (G.toBus l)‖ : ℂ) ^ 2 +
        star (G.branchAdmittance l) *
          (‖v (G.fromBus l) / G.branchTransformer l - v (G.toBus l)‖ : ℂ) ^ 2 := by
  have hT : G.branchTransformer l ≠ 0 := (G.branchTransformer_ne_zero_iff l).mpr ht
  have hNormT : (‖G.branchTransformer l‖ : ℂ) ^ 2 = (G.tapRatio l : ℂ) ^ 2 := by
    norm_cast
    rw [G.norm_branchTransformer l, sq_abs]
  have hConjT :
      (G.tapRatio l : ℂ) ^ 2 =
        G.branchTransformer l * (starRingEnd ℂ) (G.branchTransformer l) := by
    rw [← hNormT, ← Complex.mul_conj']
  rw [generalizedFlowFrom_apply, generalizedFlowTo_apply, hNormT, hConjT]
  rw [← Complex.mul_conj' (v (G.fromBus l)), ← Complex.mul_conj' (v (G.toBus l)),
    ← Complex.mul_conj' (v (G.fromBus l) / G.branchTransformer l - v (G.toBus l))]
  simp only [Complex.star_def, map_add, map_sub, map_div₀]
  have hStarT : (starRingEnd ℂ) (G.branchTransformer l) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).mpr hT
  field_simp [hT, hStarT]
  ring

/-- Active power loss decomposition with asymmetric complex branch charging: for nonzero tap ratio
`G.tapRatio l ≠ 0`, total active power `Re(S_{lij} + S_{lji})` equals from-side charging
conductance loss plus to-side charging conductance loss plus Ohmic series conductance loss
`g_l ‖V_i / T_l - V_j‖^2`. -/
theorem generalizedFlowFrom_add_generalizedFlowTo_re (yChargeFrom yChargeTo : Branch → ℂ)
    (v : Bus → ℂ) {l : Branch} (ht : G.tapRatio l ≠ 0) :
    (G.generalizedFlowFrom yChargeFrom v l + G.generalizedFlowTo yChargeTo v l).re =
      (yChargeFrom l).re * (‖v (G.fromBus l)‖ ^ 2 / G.tapRatio l ^ 2) +
        (yChargeTo l).re * ‖v (G.toBus l)‖ ^ 2 +
        G.gBranch l * ‖v (G.fromBus l) / G.branchTransformer l - v (G.toBus l)‖ ^ 2 := by
  rw [G.generalizedFlowFrom_add_generalizedFlowTo yChargeFrom yChargeTo v ht]
  have hCast1 :
      ((‖v (G.fromBus l)‖ : ℂ) ^ 2 / (G.tapRatio l : ℂ) ^ 2) =
        ((‖v (G.fromBus l)‖ ^ 2 / G.tapRatio l ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  have hCast2 : ((‖v (G.toBus l)‖ : ℂ) ^ 2) = ((‖v (G.toBus l)‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  have hCast3 :
      ((‖v (G.fromBus l) / G.branchTransformer l - v (G.toBus l)‖ : ℂ) ^ 2) =
        ((‖v (G.fromBus l) / G.branchTransformer l - v (G.toBus l)‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hCast1, hCast2, hCast3]
  simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [G.branchAdmittance_re, ← G.gBranch_apply]

end BranchChargingModel

end Network

section GeneratorCapabilityCurves

/-- Closed linear halfspace `{s : ℂ | aP * s.re + aQ * s.im ≤ rhs}` in the complex power plane
`(p^g, q^g)`, representing a linear segment of a piecewise-linear generator capability curve in
Appendix A.3. -/
@[ext]
structure Halfspace2D where
  /-- Active-power normal coefficient `a_P` multiplying `Re(s)`. -/
  aP : ℝ
  /-- Reactive-power normal coefficient `a_Q` multiplying `Im(s)`. -/
  aQ : ℝ
  /-- Right-hand side upper bound of the halfspace inequality. -/
  rhs : ℝ

/-- Classical decidable equality on `Halfspace2D` for finite capability-cut sets. -/
noncomputable instance instDecidableEqHalfspace2D : DecidableEq Halfspace2D :=
  Classical.decEq Halfspace2D

/-- Convex polyhedral generator capability region in `ℂ` cut out by a finite collection of linear
halfspaces `h.aP * s.re + h.aQ * s.im ≤ h.rhs`. -/
def polyhedralCapabilitySet (cuts : Finset Halfspace2D) : Set ℂ :=
  {s : ℂ | ∀ h ∈ cuts, h.aP * s.re + h.aQ * s.im ≤ h.rhs}

/-- Four-halfspace representation of the independent active and reactive generator box bounds
`sMin.re ≤ s.re ≤ sMax.re` and `sMin.im ≤ s.im ≤ sMax.im` from Eq. `(2c)`. -/
noncomputable def boxCapabilityCuts (sMin sMax : ℂ) : Finset Halfspace2D :=
  {⟨1, 0, sMax.re⟩, ⟨-1, 0, -sMin.re⟩, ⟨0, 1, sMax.im⟩, ⟨0, -1, -sMin.im⟩}

lemma polyhedralCapabilitySet_def :
    polyhedralCapabilitySet =
      fun cuts ↦ {s : ℂ | ∀ h ∈ cuts, h.aP * s.re + h.aQ * s.im ≤ h.rhs} :=
  rfl

@[simp, grind =] lemma mem_polyhedralCapabilitySet_iff {cuts : Finset Halfspace2D} {s : ℂ} :
    s ∈ polyhedralCapabilitySet cuts ↔ ∀ h ∈ cuts, h.aP * s.re + h.aQ * s.im ≤ h.rhs :=
  Iff.rfl

lemma boxCapabilityCuts_def (sMin sMax : ℂ) :
    boxCapabilityCuts sMin sMax =
      {⟨1, 0, sMax.re⟩, ⟨-1, 0, -sMin.re⟩, ⟨0, 1, sMax.im⟩, ⟨0, -1, -sMin.im⟩} :=
  rfl

/-- Every polyhedral generator capability set is convex over `ℝ`. -/
theorem convex_polyhedralCapabilitySet (cuts : Finset Halfspace2D) :
    Convex ℝ (polyhedralCapabilitySet cuts) := by
  intro x hx y hy a b ha hb hab
  rw [mem_polyhedralCapabilitySet_iff] at hx hy ⊢
  intro h hh
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  have h1 : h.aP * x.re + h.aQ * x.im ≤ h.rhs := hx h hh
  have h2 : h.aP * y.re + h.aQ * y.im ≤ h.rhs := hy h hh
  calc
    h.aP * (a * x.re + b * y.re) + h.aQ * (a * x.im + b * y.im)
      = a * (h.aP * x.re + h.aQ * x.im) + b * (h.aP * y.re + h.aQ * y.im) := by ring
    _ ≤ a * h.rhs + b * h.rhs :=
      add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = (a + b) * h.rhs := by ring
    _ = h.rhs := by rw [hab, one_mul]

/-- Every polyhedral generator capability set is closed in `ℂ`. -/
theorem isClosed_polyhedralCapabilitySet (cuts : Finset Halfspace2D) :
    IsClosed (polyhedralCapabilitySet cuts) := by
  have hEq :
      polyhedralCapabilitySet cuts =
        ⋂ h : {h // h ∈ cuts}, {s : ℂ | h.1.aP * s.re + h.1.aQ * s.im ≤ h.1.rhs} := by
    ext s
    simp only [mem_polyhedralCapabilitySet_iff, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall]
  rw [hEq]
  refine isClosed_iInter fun h ↦ isClosed_le ?_ continuous_const
  exact ((continuous_const.mul Complex.continuous_re).add
    (continuous_const.mul Complex.continuous_im))

/-- Membership in `polyhedralCapabilitySet (boxCapabilityCuts sMin sMax)` is equivalent to the
independent active and reactive generator box bounds of Eq. `(2c)`. -/
theorem mem_polyhedralCapabilitySet_boxCapabilityCuts_iff (sMin sMax s : ℂ) :
    s ∈ polyhedralCapabilitySet (boxCapabilityCuts sMin sMax) ↔
      sMin.re ≤ s.re ∧ s.re ≤ sMax.re ∧ sMin.im ≤ s.im ∧ s.im ≤ sMax.im := by
  rw [mem_polyhedralCapabilitySet_iff, boxCapabilityCuts_def]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    one_mul, zero_mul, neg_one_mul, add_zero, zero_add]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linarith, h1, by linarith, h3⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h2, by linarith, h4, by linarith⟩

/-- Adding a diagonal active-reactive thermal cut `s.re + s.im ≤ M` with `M < sMax.re + sMax.im`
to `boxCapabilityCuts sMin sMax` yields a strict subset whenever `sMin.re ≤ sMax.re` and
`sMin.im ≤ sMax.im`, witnessing genuine `(p^g, q^g)` capability coupling. -/
theorem polyhedralCapabilitySet_insert_diag_ssubset_boxCapabilityCuts {sMin sMax : ℂ} {M : ℝ}
    (hRe : sMin.re ≤ sMax.re) (hIm : sMin.im ≤ sMax.im) (hM : M < sMax.re + sMax.im) :
    polyhedralCapabilitySet (insert ⟨1, 1, M⟩ (boxCapabilityCuts sMin sMax)) ⊂
      polyhedralCapabilitySet (boxCapabilityCuts sMin sMax) := by
  rw [ssubset_iff_subset_not_subset]
  refine ⟨fun s hs ↦ ?_, fun hSub ↦ ?_⟩
  · rw [mem_polyhedralCapabilitySet_iff] at hs ⊢
    exact fun h hh ↦ hs h (Finset.mem_insert_of_mem hh)
  · have hsMax : sMax ∈ polyhedralCapabilitySet (boxCapabilityCuts sMin sMax) := by
      rw [mem_polyhedralCapabilitySet_boxCapabilityCuts_iff]
      exact ⟨hRe, le_rfl, hIm, le_rfl⟩
    have hMem := (mem_polyhedralCapabilitySet_iff.mp (hSub hsMax)) ⟨1, 1, M⟩
      (Finset.mem_insert_self _ _)
    linarith

/-- Whenever `sMin.re ≤ sMax.re`, `sMin.im ≤ sMax.im`, and `sMin.re + sMin.im ≤ M`, the diagonally
coupled polyhedral capability set `insert ⟨1, 1, M⟩ (boxCapabilityCuts sMin sMax)` is nonempty. -/
theorem nonempty_polyhedralCapabilitySet_insert_diag {sMin sMax : ℂ} {M : ℝ}
    (hRe : sMin.re ≤ sMax.re) (hIm : sMin.im ≤ sMax.im) (hMin : sMin.re + sMin.im ≤ M) :
    (polyhedralCapabilitySet (insert ⟨1, 1, M⟩ (boxCapabilityCuts sMin sMax))).Nonempty := by
  refine ⟨sMin, ?_⟩
  rw [mem_polyhedralCapabilitySet_iff]
  intro h hh
  rcases Finset.mem_insert.mp hh with rfl | hhBox
  · linarith
  · have hsMin : sMin ∈ polyhedralCapabilitySet (boxCapabilityCuts sMin sMax) := by
      rw [mem_polyhedralCapabilitySet_boxCapabilityCuts_iff]
      exact ⟨le_rfl, hRe, le_rfl, hIm⟩
    exact mem_polyhedralCapabilitySet_iff.mp hsMin h hhBox

end GeneratorCapabilityCurves

end Papers.arxiv_1908_02788

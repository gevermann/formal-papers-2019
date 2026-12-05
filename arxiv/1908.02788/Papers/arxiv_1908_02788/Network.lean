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

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# AC Power Network Carrier, Pi-Circuit Branch Parameters, and Standing Assumptions

Foundational network carrier, directed branch incidence, standing physical well-posedness
predicates, and derived complex branch parameters `(1a)`--`(1b)` for the AC Optimal Power Flow
(AC-OPF) benchmark specification in Section 2 (`\label{sec:acopf}`) of `arXiv:1908.02788`
(`main.tex`):

1. **Power network carrier (`Papers.arxiv_1908_02788.Network`)**: encodes buses `N`, generators `G`
   with bus assignments `G_i`, directed forward branches `E` and reverse branches `E^R` (via
   `Branch × Bool`), reference bus `ref`, nodal demands `S^d_i`, bus shunts `Y^s_i`, voltage
   magnitude limits `[v^l_i, v^u_i]`, nominal base voltages `v̇_i`, generator complex bounds
   `[S^{gl}_k, S^{gu}_k]` and quadratic cost coefficients `(c_{2k}, c_{1k}, c_{0k})`, and raw
   branch parameters `(r_l, x_l, b^c_l, t_l, θ^t_l, s^u_l, θ^{\Delta l}_l, θ^{\Delta u}_l)`.
2. **Derived branch parameters `(1a)`--`(1b)`**: series impedance `Z_l = r_l + i x_l`, series
   admittance `Y_l = Z_l^{-1} = r_l/(r_l^2 + x_l^2) - i x_l/(r_l^2 + x_l^2)`, and ideal
   transformer parameter `T_l = t_l cos(θ^t_l) + i t_l sin(θ^t_l) = t_l exp(i θ^t_l)`, with exact
   inverse and sign/norm laws.
3. **Standing physical well-posedness**: `HasNoSelfLoop`, `HasNonzeroImpedance`,
   `HasNonzeroTapRatio`, `HasPosVMin`, `HasNonnegVMin`, `HasOrderedVBounds`,
   `HasNonnegThermalLimits`, `IsPassiveNetwork`, and `HasNonnegQuadCost`.

## Main declarations

- `Papers.arxiv_1908_02788.Network`
- `Papers.arxiv_1908_02788.Network.srcBus`, `Papers.arxiv_1908_02788.Network.dstBus`,
  `Papers.arxiv_1908_02788.Network.rev`
- `Papers.arxiv_1908_02788.Network.HasNoSelfLoop`,
  `Papers.arxiv_1908_02788.Network.HasNonzeroImpedance`,
  `Papers.arxiv_1908_02788.Network.HasNonzeroTapRatio`,
  `Papers.arxiv_1908_02788.Network.HasPosVMin`,
  `Papers.arxiv_1908_02788.Network.HasNonnegVMin`,
  `Papers.arxiv_1908_02788.Network.HasOrderedVBounds`,
  `Papers.arxiv_1908_02788.Network.HasNonnegThermalLimits`,
  `Papers.arxiv_1908_02788.Network.IsPassiveNetwork`,
  `Papers.arxiv_1908_02788.Network.HasNonnegQuadCost`
- `Papers.arxiv_1908_02788.Network.branchImpedance`,
  `Papers.arxiv_1908_02788.Network.branchAdmittance`,
  `Papers.arxiv_1908_02788.Network.branchTransformer`
- `Papers.arxiv_1908_02788.Network.branchAdmittance_eq_inv`,
  `Papers.arxiv_1908_02788.Network.branchAdmittance_mul_branchImpedance`,
  `Papers.arxiv_1908_02788.Network.branchTransformer_eq_mul_exp`,
  `Papers.arxiv_1908_02788.Network.norm_branchTransformer`

## Source correspondence

- Nomenclature & Section 2 (`\label{sec:acopf}`, lines 167--260, Figure 1
  `\label{fig:linemodel}`): `Network`, `srcBus`, `dstBus`, `rev`.
- Equations `(1a)`--`(1b)` (lines 253--258): `branchImpedance`, `branchAdmittance`,
  `branchTransformer`, `branchAdmittance_eq_inv`, `branchAdmittance_mul_branchImpedance`,
  `branchTransformer_eq_mul_exp`.
-/

@[expose] public section

namespace Papers.arxiv_1908_02788

/-- Power transmission network parameters for the AC Optimal Power Flow specification of Section 2
(`arXiv:1908.02788`), including bus, generator, and Pi-circuit branch with ideal transformer data.
Directed branches `E ∪ E^R` are indexed by `Branch × Bool`, with `false` for forward orientation
`(l, fromBus l, toBus l) ∈ E` and `true` for reverse orientation `(l, toBus l, fromBus l) ∈ E^R`.
-/
@[ext]
structure Network (Bus Gen Branch : Type*) where
  /-- Voltage angle reference bus `ref ∈ N`. -/
  refBus : Bus
  /-- Bus to which each generator `k ∈ G` is connected. -/
  genBus : Gen → Bus
  /-- Forward "from" bus `i` of branch `(l, i, j) ∈ E`. -/
  fromBus : Branch → Bus
  /-- Forward "to" bus `j` of branch `(l, i, j) ∈ E`. -/
  toBus : Branch → Bus
  /-- Constant complex power demand `S^d_i = p^d_i + i q^d_i` at bus `i`. -/
  sDemand : Bus → ℂ
  /-- Bus shunt admittance `Y^s_i = g^s_i + i b^s_i` at bus `i`. -/
  yShunt : Bus → ℂ
  /-- Lower voltage magnitude bound `v^l_i` at bus `i`. -/
  vMin : Bus → ℝ
  /-- Upper voltage magnitude bound `v^u_i` at bus `i`. -/
  vMax : Bus → ℝ
  /-- Nominal base voltage `v̇_i` at bus `i`. -/
  vNom : Bus → ℝ
  /-- Lower complex power generation bound `S^{gl}_k = p^{gl}_k + i q^{gl}_k` of generator `k`. -/
  sGenMin : Gen → ℂ
  /-- Upper complex power generation bound `S^{gu}_k = p^{gu}_k + i q^{gu}_k` of generator `k`. -/
  sGenMax : Gen → ℂ
  /-- Quadratic active power generation cost coefficient `c_{2k}` of generator `k`. -/
  c2 : Gen → ℝ
  /-- Linear active power generation cost coefficient `c_{1k}` of generator `k`. -/
  c1 : Gen → ℝ
  /-- Constant active power generation cost coefficient `c_{0k}` of generator `k`. -/
  c0 : Gen → ℝ
  /-- Series resistance `r_l` of branch `l`. -/
  r : Branch → ℝ
  /-- Series reactance `x_l` of branch `l`. -/
  x : Branch → ℝ
  /-- Total line charging susceptance `b^c_l` of branch `l`. -/
  bCharge : Branch → ℝ
  /-- Transformer tap ratio magnitude parameter `t_l` of branch `l`. -/
  tapRatio : Branch → ℝ
  /-- Transformer phase shift angle `θ^t_l` of branch `l`. -/
  phaseShift : Branch → ℝ
  /-- Branch apparent power thermal limit `s^u_l` of branch `l`. -/
  sMax : Branch → ℝ
  /-- Lower voltage angle difference limit `θ^{\Delta l}_l` of branch `l`. -/
  angleMin : Branch → ℝ
  /-- Upper voltage angle difference limit `θ^{\Delta u}_l` of branch `l`. -/
  angleMax : Branch → ℝ

namespace Network

section DirectedBranches

variable {Bus Gen Branch : Type*} (G : Network Bus Gen Branch)

/-- Sending bus `i` of a directed branch `(l, i, j) ∈ E ∪ E^R`. -/
def srcBus (d : Branch × Bool) : Bus :=
  if d.2 then G.toBus d.1 else G.fromBus d.1

/-- Receiving bus `j` of a directed branch `(l, i, j) ∈ E ∪ E^R`. -/
def dstBus (d : Branch × Bool) : Bus :=
  if d.2 then G.fromBus d.1 else G.toBus d.1

/-- Reverse orientation of a directed branch end. -/
def rev (d : Branch × Bool) : Branch × Bool :=
  (d.1, !d.2)

lemma srcBus_def : G.srcBus = fun d ↦ if d.2 then G.toBus d.1 else G.fromBus d.1 := rfl
lemma dstBus_def : G.dstBus = fun d ↦ if d.2 then G.fromBus d.1 else G.toBus d.1 := rfl
lemma rev_def : (rev : Branch × Bool → Branch × Bool) = fun d ↦ (d.1, !d.2) := rfl

@[simp, grind =] lemma srcBus_false (l : Branch) : G.srcBus (l, false) = G.fromBus l := rfl
@[simp, grind =] lemma srcBus_true (l : Branch) : G.srcBus (l, true) = G.toBus l := rfl
@[simp, grind =] lemma dstBus_false (l : Branch) : G.dstBus (l, false) = G.toBus l := rfl
@[simp, grind =] lemma dstBus_true (l : Branch) : G.dstBus (l, true) = G.fromBus l := rfl

@[simp, grind =] lemma rev_fst (d : Branch × Bool) : (rev d).1 = d.1 := rfl
@[simp, grind =] lemma rev_snd (d : Branch × Bool) : (rev d).2 = !d.2 := rfl

@[simp, grind =] lemma rev_rev (d : Branch × Bool) : rev (rev d) = d := by
  cases d with
  | mk l flag => cases flag <;> rfl

@[simp, grind =] lemma srcBus_rev (d : Branch × Bool) : G.srcBus (rev d) = G.dstBus d := by
  cases d with
  | mk l flag => cases flag <;> rfl

@[simp, grind =] lemma dstBus_rev (d : Branch × Bool) : G.dstBus (rev d) = G.srcBus d := by
  cases d with
  | mk l flag => cases flag <;> rfl

end DirectedBranches

section ComponentAccessors

variable {Bus Gen Branch : Type*} (G : Network Bus Gen Branch)

/-- Active power demand `p^d_i = Re(S^d_i)` at bus `i`. -/
def pDemand (i : Bus) : ℝ := (G.sDemand i).re

/-- Reactive power demand `q^d_i = Im(S^d_i)` at bus `i`. -/
def qDemand (i : Bus) : ℝ := (G.sDemand i).im

/-- Bus shunt conductance `g^s_i = Re(Y^s_i)` at bus `i`. -/
def gShunt (i : Bus) : ℝ := (G.yShunt i).re

/-- Bus shunt susceptance `b^s_i = Im(Y^s_i)` at bus `i`. -/
def bShunt (i : Bus) : ℝ := (G.yShunt i).im

/-- Lower active power generation bound `p^{gl}_k = Re(S^{gl}_k)` of generator `k`. -/
def pGenMin (k : Gen) : ℝ := (G.sGenMin k).re

/-- Upper active power generation bound `p^{gu}_k = Re(S^{gu}_k)` of generator `k`. -/
def pGenMax (k : Gen) : ℝ := (G.sGenMax k).re

/-- Lower reactive power generation bound `q^{gl}_k = Im(S^{gl}_k)` of generator `k`. -/
def qGenMin (k : Gen) : ℝ := (G.sGenMin k).im

/-- Upper reactive power generation bound `q^{gu}_k = Im(S^{gu}_k)` of generator `k`. -/
def qGenMax (k : Gen) : ℝ := (G.sGenMax k).im

lemma pDemand_def : G.pDemand = fun i ↦ (G.sDemand i).re := rfl
lemma qDemand_def : G.qDemand = fun i ↦ (G.sDemand i).im := rfl
lemma gShunt_def : G.gShunt = fun i ↦ (G.yShunt i).re := rfl
lemma bShunt_def : G.bShunt = fun i ↦ (G.yShunt i).im := rfl
lemma pGenMin_def : G.pGenMin = fun k ↦ (G.sGenMin k).re := rfl
lemma pGenMax_def : G.pGenMax = fun k ↦ (G.sGenMax k).re := rfl
lemma qGenMin_def : G.qGenMin = fun k ↦ (G.sGenMin k).im := rfl
lemma qGenMax_def : G.qGenMax = fun k ↦ (G.sGenMax k).im := rfl

@[simp, grind =] lemma pDemand_apply (i : Bus) : G.pDemand i = (G.sDemand i).re := rfl
@[simp, grind =] lemma qDemand_apply (i : Bus) : G.qDemand i = (G.sDemand i).im := rfl
@[simp, grind =] lemma gShunt_apply (i : Bus) : G.gShunt i = (G.yShunt i).re := rfl
@[simp, grind =] lemma bShunt_apply (i : Bus) : G.bShunt i = (G.yShunt i).im := rfl
@[simp, grind =] lemma pGenMin_apply (k : Gen) : G.pGenMin k = (G.sGenMin k).re := rfl
@[simp, grind =] lemma pGenMax_apply (k : Gen) : G.pGenMax k = (G.sGenMax k).re := rfl
@[simp, grind =] lemma qGenMin_apply (k : Gen) : G.qGenMin k = (G.sGenMin k).im := rfl
@[simp, grind =] lemma qGenMax_apply (k : Gen) : G.qGenMax k = (G.sGenMax k).im := rfl

end ComponentAccessors

section StandingConditions

variable {Bus Gen Branch : Type*} (G : Network Bus Gen Branch)

/-- Condition that no transmission branch connects a bus to itself. -/
def HasNoSelfLoop : Prop :=
  ∀ l : Branch, G.fromBus l ≠ G.toBus l

/-- Condition that every branch has nonzero complex series impedance `r_l^2 + x_l^2 ≠ 0`. -/
def HasNonzeroImpedance : Prop :=
  ∀ l : Branch, G.r l ^ 2 + G.x l ^ 2 ≠ 0

/-- Condition that every branch has nonzero transformer tap ratio `t_l ≠ 0`. -/
def HasNonzeroTapRatio : Prop :=
  ∀ l : Branch, G.tapRatio l ≠ 0

/-- Condition that all lower bus voltage magnitude limits are strictly positive (`0 < v^l_i`). -/
def HasPosVMin : Prop :=
  ∀ i : Bus, 0 < G.vMin i

/-- Condition that all lower bus voltage magnitude limits are nonnegative (`0 ≤ v^l_i`). -/
def HasNonnegVMin : Prop :=
  ∀ i : Bus, 0 ≤ G.vMin i

/-- Condition that lower voltage bounds do not exceed upper bounds (`v^l_i ≤ v^u_i`). -/
def HasOrderedVBounds : Prop :=
  ∀ i : Bus, G.vMin i ≤ G.vMax i

/-- Condition that all branch thermal limits are nonnegative (`0 ≤ s^u_l`). -/
def HasNonnegThermalLimits : Prop :=
  ∀ l : Branch, 0 ≤ G.sMax l

/-- Condition that all branch resistances and bus shunt conductances are nonnegative. -/
def IsPassiveNetwork : Prop :=
  (∀ l : Branch, 0 ≤ G.r l) ∧ (∀ i : Bus, 0 ≤ G.gShunt i)

/-- Condition that all quadratic active generation cost coefficients are nonnegative (`0 ≤ c_{2k}`).
-/
def HasNonnegQuadCost : Prop :=
  ∀ k : Gen, 0 ≤ G.c2 k

lemma hasNoSelfLoop_def : G.HasNoSelfLoop ↔ ∀ l : Branch, G.fromBus l ≠ G.toBus l := Iff.rfl

@[simp, grind =] lemma hasNoSelfLoop_iff :
    G.HasNoSelfLoop ↔ ∀ l : Branch, G.fromBus l ≠ G.toBus l :=
  Iff.rfl

lemma hasNonzeroImpedance_def :
    G.HasNonzeroImpedance ↔ ∀ l : Branch, G.r l ^ 2 + G.x l ^ 2 ≠ 0 :=
  Iff.rfl

@[simp, grind =] lemma hasNonzeroImpedance_iff :
    G.HasNonzeroImpedance ↔ ∀ l : Branch, G.r l ^ 2 + G.x l ^ 2 ≠ 0 :=
  Iff.rfl

lemma hasNonzeroTapRatio_def : G.HasNonzeroTapRatio ↔ ∀ l : Branch, G.tapRatio l ≠ 0 := Iff.rfl

@[simp, grind =] lemma hasNonzeroTapRatio_iff :
    G.HasNonzeroTapRatio ↔ ∀ l : Branch, G.tapRatio l ≠ 0 :=
  Iff.rfl

lemma hasPosVMin_def : G.HasPosVMin ↔ ∀ i : Bus, 0 < G.vMin i := Iff.rfl

@[simp, grind =] lemma hasPosVMin_iff : G.HasPosVMin ↔ ∀ i : Bus, 0 < G.vMin i := Iff.rfl

lemma hasNonnegVMin_def : G.HasNonnegVMin ↔ ∀ i : Bus, 0 ≤ G.vMin i := Iff.rfl

@[simp, grind =] lemma hasNonnegVMin_iff : G.HasNonnegVMin ↔ ∀ i : Bus, 0 ≤ G.vMin i := Iff.rfl

lemma hasOrderedVBounds_def : G.HasOrderedVBounds ↔ ∀ i : Bus, G.vMin i ≤ G.vMax i := Iff.rfl

@[simp, grind =] lemma hasOrderedVBounds_iff :
    G.HasOrderedVBounds ↔ ∀ i : Bus, G.vMin i ≤ G.vMax i :=
  Iff.rfl

lemma hasNonnegThermalLimits_def : G.HasNonnegThermalLimits ↔ ∀ l : Branch, 0 ≤ G.sMax l := Iff.rfl

@[simp, grind =] lemma hasNonnegThermalLimits_iff :
    G.HasNonnegThermalLimits ↔ ∀ l : Branch, 0 ≤ G.sMax l :=
  Iff.rfl

lemma isPassiveNetwork_def :
    G.IsPassiveNetwork ↔ (∀ l : Branch, 0 ≤ G.r l) ∧ (∀ i : Bus, 0 ≤ G.gShunt i) :=
  Iff.rfl

@[simp, grind =] lemma isPassiveNetwork_iff :
    G.IsPassiveNetwork ↔ (∀ l : Branch, 0 ≤ G.r l) ∧ (∀ i : Bus, 0 ≤ G.gShunt i) :=
  Iff.rfl

lemma hasNonnegQuadCost_def : G.HasNonnegQuadCost ↔ ∀ k : Gen, 0 ≤ G.c2 k := Iff.rfl

@[simp, grind =] lemma hasNonnegQuadCost_iff :
    G.HasNonnegQuadCost ↔ ∀ k : Gen, 0 ≤ G.c2 k :=
  Iff.rfl

/-- Strictly positive lower voltage bounds imply nonnegative lower voltage bounds. -/
theorem HasPosVMin.hasNonnegVMin {G : Network Bus Gen Branch} (h : G.HasPosVMin) :
    G.HasNonnegVMin :=
  fun i ↦ (h i).le

/-- Under `HasNoSelfLoop`, sending and receiving buses of every directed branch end differ. -/
theorem HasNoSelfLoop.srcBus_ne_dstBus {G : Network Bus Gen Branch} (h : G.HasNoSelfLoop)
    (d : Branch × Bool) : G.srcBus d ≠ G.dstBus d := by
  cases d with
  | mk l flag =>
    cases flag
    · exact h l
    · exact (h l).symm

end StandingConditions

section DerivedBranchParameters

variable {Bus Gen Branch : Type*} (G : Network Bus Gen Branch)

/-- Series impedance `Z_l = r_l + i x_l` of branch `l`. -/
def branchImpedance (l : Branch) : ℂ :=
  ⟨G.r l, G.x l⟩

/-- Series admittance `Y_l = r_l / (r_l^2 + x_l^2) - i x_l / (r_l^2 + x_l^2)` of branch `l`
from Eq. `(1a)`. -/
noncomputable def branchAdmittance (l : Branch) : ℂ :=
  ⟨G.r l / (G.r l ^ 2 + G.x l ^ 2), -(G.x l / (G.r l ^ 2 + G.x l ^ 2))⟩

/-- Real series conductance `g_l = Re(Y_l)` of branch `l`. -/
noncomputable def gBranch (l : Branch) : ℝ :=
  (G.branchAdmittance l).re

/-- Imaginary series susceptance `b_l = Im(Y_l)` of branch `l`. -/
noncomputable def bBranch (l : Branch) : ℝ :=
  (G.branchAdmittance l).im

/-- Complex branch transformer parameter `T_l = t_l cos(θ^t_l) + i t_l sin(θ^t_l)` of branch `l`
from Eq. `(1b)`. -/
noncomputable def branchTransformer (l : Branch) : ℂ :=
  ⟨G.tapRatio l * Real.cos (G.phaseShift l), G.tapRatio l * Real.sin (G.phaseShift l)⟩

lemma branchImpedance_def : G.branchImpedance = fun l ↦ ⟨G.r l, G.x l⟩ := rfl

lemma branchAdmittance_def :
    G.branchAdmittance =
      fun l ↦ ⟨G.r l / (G.r l ^ 2 + G.x l ^ 2), -(G.x l / (G.r l ^ 2 + G.x l ^ 2))⟩ :=
  rfl

lemma gBranch_def : G.gBranch = fun l ↦ (G.branchAdmittance l).re := rfl
lemma bBranch_def : G.bBranch = fun l ↦ (G.branchAdmittance l).im := rfl

lemma branchTransformer_def :
    G.branchTransformer =
      fun l ↦
        ⟨G.tapRatio l * Real.cos (G.phaseShift l), G.tapRatio l * Real.sin (G.phaseShift l)⟩ :=
  rfl

@[simp, grind =] lemma branchImpedance_re (l : Branch) : (G.branchImpedance l).re = G.r l := rfl
@[simp, grind =] lemma branchImpedance_im (l : Branch) : (G.branchImpedance l).im = G.x l := rfl

@[simp, grind =] lemma branchAdmittance_re (l : Branch) :
    (G.branchAdmittance l).re = G.r l / (G.r l ^ 2 + G.x l ^ 2) :=
  rfl

@[simp, grind =] lemma branchAdmittance_im (l : Branch) :
    (G.branchAdmittance l).im = -(G.x l / (G.r l ^ 2 + G.x l ^ 2)) :=
  rfl

@[simp, grind =] lemma gBranch_apply (l : Branch) :
    G.gBranch l = G.r l / (G.r l ^ 2 + G.x l ^ 2) :=
  rfl

@[simp, grind =] lemma bBranch_apply (l : Branch) :
    G.bBranch l = -(G.x l / (G.r l ^ 2 + G.x l ^ 2)) :=
  rfl

@[simp, grind =] lemma branchTransformer_re (l : Branch) :
    (G.branchTransformer l).re = G.tapRatio l * Real.cos (G.phaseShift l) :=
  rfl

@[simp, grind =] lemma branchTransformer_im (l : Branch) :
    (G.branchTransformer l).im = G.tapRatio l * Real.sin (G.phaseShift l) :=
  rfl

/-- Series impedance `Z_l` is nonzero iff `r_l^2 + x_l^2 ≠ 0`. -/
theorem branchImpedance_ne_zero_iff (l : Branch) :
    G.branchImpedance l ≠ 0 ↔ G.r l ^ 2 + G.x l ^ 2 ≠ 0 := by
  rw [ne_eq, Complex.ext_iff, branchImpedance_re, branchImpedance_im, Complex.zero_re,
    Complex.zero_im]
  constructor
  · intro h hsum
    have hr : G.r l = 0 := by nlinarith [sq_nonneg (G.r l), sq_nonneg (G.x l)]
    have hx : G.x l = 0 := by nlinarith [sq_nonneg (G.r l), sq_nonneg (G.x l)]
    exact h ⟨hr, hx⟩
  · rintro hsum ⟨hr, hx⟩
    apply hsum
    rw [hr, hx]
    norm_num

/-- Equation `(1a)` computes the exact complex multiplicative inverse `Z_l⁻¹`, including at
`Z_l = 0` under totalized complex division. -/
theorem branchAdmittance_eq_inv (l : Branch) :
    G.branchAdmittance l = (G.branchImpedance l)⁻¹ := by
  apply Complex.ext
  · simp [Complex.inv_re, Complex.normSq_apply, sq]
  · simp [Complex.inv_im, Complex.normSq_apply, sq, neg_div]

/-- For nonzero branch impedance `r_l^2 + x_l^2 ≠ 0`, `Y_l * Z_l = 1`. -/
theorem branchAdmittance_mul_branchImpedance {l : Branch} (hl : G.r l ^ 2 + G.x l ^ 2 ≠ 0) :
    G.branchAdmittance l * G.branchImpedance l = 1 := by
  rw [branchAdmittance_eq_inv]
  exact inv_mul_cancel₀ ((G.branchImpedance_ne_zero_iff l).mpr hl)

/-- For nonzero branch impedance, series conductance `g_l = Re(Y_l)` is nonnegative iff `0 ≤ r_l`.
-/
theorem branchAdmittance_re_nonneg_iff {l : Branch} (hl : G.r l ^ 2 + G.x l ^ 2 ≠ 0) :
    0 ≤ (G.branchAdmittance l).re ↔ 0 ≤ G.r l := by
  have hpos : 0 < G.r l ^ 2 + G.x l ^ 2 :=
    lt_of_le_of_ne (by positivity) hl.symm
  rw [branchAdmittance_re, div_nonneg_iff]
  constructor
  · rintro (⟨hr, _⟩ | ⟨_, hle⟩)
    · exact hr
    · linarith
  · intro hr
    exact Or.inl ⟨hr, hpos.le⟩

/-- For nonzero branch impedance, series susceptance `b_l = Im(Y_l)` is nonpositive iff `0 ≤ x_l`.
-/
theorem branchAdmittance_im_nonpos_iff {l : Branch} (hl : G.r l ^ 2 + G.x l ^ 2 ≠ 0) :
    (G.branchAdmittance l).im ≤ 0 ↔ 0 ≤ G.x l := by
  have hpos : 0 < G.r l ^ 2 + G.x l ^ 2 :=
    lt_of_le_of_ne (by positivity) hl.symm
  rw [branchAdmittance_im, neg_nonpos, div_nonneg_iff]
  constructor
  · rintro (⟨hx, _⟩ | ⟨_, hle⟩)
    · exact hx
    · linarith
  · intro hx
    exact Or.inl ⟨hx, hpos.le⟩

/-- Equation `(1b)` equals `t_l * exp(i θ^t_l)` in polar form. -/
theorem branchTransformer_eq_mul_exp (l : Branch) :
    G.branchTransformer l =
      (G.tapRatio l : ℂ) * Complex.exp ((G.phaseShift l : ℂ) * Complex.I) := by
  apply Complex.ext
  · simp [Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  · simp [Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- Squared Euclidean norm of the transformer ratio `T_l` equals `t_l^2`. -/
@[simp, grind =] theorem normSq_branchTransformer (l : Branch) :
    Complex.normSq (G.branchTransformer l) = G.tapRatio l ^ 2 := by
  rw [Complex.normSq_apply, branchTransformer_re, branchTransformer_im]
  calc
    G.tapRatio l * Real.cos (G.phaseShift l) * (G.tapRatio l * Real.cos (G.phaseShift l)) +
        G.tapRatio l * Real.sin (G.phaseShift l) * (G.tapRatio l * Real.sin (G.phaseShift l))
      = G.tapRatio l ^ 2 * (Real.cos (G.phaseShift l) ^ 2 + Real.sin (G.phaseShift l) ^ 2) := by
        ring
    _ = G.tapRatio l ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Euclidean norm of the transformer ratio `T_l` equals `|t_l|`. -/
@[simp, grind =] theorem norm_branchTransformer (l : Branch) :
    ‖G.branchTransformer l‖ = |G.tapRatio l| := by
  rw [Complex.norm_def, normSq_branchTransformer, Real.sqrt_sq_eq_abs]

/-- Transformer parameter `T_l` is nonzero iff `t_l ≠ 0`. -/
theorem branchTransformer_ne_zero_iff (l : Branch) :
    G.branchTransformer l ≠ 0 ↔ G.tapRatio l ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_branchTransformer, abs_ne_zero]

/-- A nominal branch with unit tap ratio `t_l = 1` and zero phase shift `θ^t_l = 0` has `T_l = 1`.
-/
theorem branchTransformer_of_nominal {l : Branch} (ht : G.tapRatio l = 1)
    (hθ : G.phaseShift l = 0) : G.branchTransformer l = 1 := by
  apply Complex.ext
  · simp [ht, hθ]
  · simp [ht, hθ]

end DerivedBranchParameters

end Network

end Papers.arxiv_1908_02788

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Jafarzadeh, Cody Fleming, "Learning
   Model Predictive Control for Connected Autonomous Vehicles", arXiv:1908.02879v1,
   https://arxiv.org/abs/1908.02879. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Order.WithBot

/-!
# Problem Formulation: Model Predictive Control for Connected Autonomous Vehicles

Formalization under standard Lean axioms of the connected autonomous vehicle (CAV) platooning
and finite-horizon Model Predictive Control (MPC) problem formulation from Section III of
Hassan Jafarzadeh and Cody Fleming, *Learning Model Predictive Control for Connected Autonomous
Vehicles* (`arXiv:1908.02879v1`):

1. **Weighted quadratic norms (`weightedNormSq`)**: matrix-weighted quadratic forms
   $\|z\|_P^2 = z^\top P z$ on `EuclideanSpace ℝ (Fin k)` with zero, homogeneity,
   nonnegativity under positive semidefiniteness, and global convexity (`convexOn_weightedNormSq`).
2. **Coordinate hyperrectangle constraints (`InBox`)**: box constraints $\underline{z} \le z \le
   \overline{z}$ with convexity (`convex_inBox`), closedness (`isClosed_inBox`), and compactness
   (`isCompact_inBox`).
3. **Time-to-collision safety metric (`timeToCollision`)**: extended-real time-to-collision
   $\gamma_i(x_i, x_{i-1}) \in \mathrm{WithTop}\,\mathbb{R}$ with infinity characterization,
   nonnegativity, linear threshold equivalence (`timeToCollision_ge_coe_iff`), strict collision-free
   separation (`pos_ne_of_timeToCollision_ge`), and distance monotonicity.
4. **Platoon dynamics and finite-horizon CAV MPC (`PlatoonDynamics`, `CavMpcSpec`,
   `horizonStates`, `IsCavMpcFeasible`, `cavMpcCost`, `IsCavMpcOptimal`)**: discrete-time
   multi-vehicle platoon dynamics, finite-horizon trajectory rollout via `Dynamics.stateRollout`,
   constrained MPC feasibility, quadratic tracking/control objective with terminal cost, and
   receding-horizon optimality.
5. **Structural properties and 2-vehicle kinematic witness**: objective nonnegativity
   (`cavMpcCost_nonneg`), receding-horizon first-step admissibility
   (`cavMpc_first_step_admissible`), objective convexity under linear dynamics
   (`convexOn_cavMpcCost_linear`), and a concrete 2-vehicle kinematic bicycle witness
   (`platoonMpc_witness_feasible`).

## Main declarations

- `Papers.arxiv_1908_02879.weightedNormSq`, `weightedNormSq_nonneg`, `weightedNormSq_zero`,
  `weightedNormSq_smul`, `convexOn_weightedNormSq`.
- `Papers.arxiv_1908_02879.InBox`, `convex_inBox`, `isClosed_inBox`, `isCompact_inBox`.
- `Papers.arxiv_1908_02879.timeToCollision`, `timeToCollision_eq_top_iff`,
  `timeToCollision_of_lt`, `timeToCollision_nonneg`, `timeToCollision_ge_coe_iff`,
  `pos_ne_of_timeToCollision_ge`, `timeToCollision_mono_dist`.
- `Papers.arxiv_1908_02879.PlatoonDynamics`, `Papers.arxiv_1908_02879.CavMpcSpec`,
  `Papers.arxiv_1908_02879.horizonStates`, `Papers.arxiv_1908_02879.IsCavMpcFeasible`,
  `Papers.arxiv_1908_02879.cavMpcCost`, `Papers.arxiv_1908_02879.IsCavMpcOptimal`.
- `Papers.arxiv_1908_02879.cavMpcCost_nonneg`,
  `Papers.arxiv_1908_02879.cavMpc_first_step_admissible`,
  `Papers.arxiv_1908_02879.convexOn_cavMpcCost_linear`,
  `Papers.arxiv_1908_02879.platoonMpc_witness_feasible`.

## Source correspondence

Formalizes Section III (`problem_formulation.tex`, compiled lines 1–53; Eqs. (12)–(15)) of
`arXiv:1908.02879v1`:
- Platoon dynamical equations (Eq. (12)): `PlatoonDynamics`, `PlatoonDynamics.vehicleTrajectory`.
- Finite-horizon CAV MPC objective and constraints (Eqs. (13), (13a)–(13e)): `CavMpcSpec`,
  `horizonStates`, `IsCavMpcFeasible`, `cavMpcCost`, `IsCavMpcOptimal`.
- Time-to-collision safety factor (Eq. (14)): `timeToCollision` and its API lemmas.
- Receding-horizon first-step control and state transition (Eq. (15)): `appliedControl`,
  `nextHorizonState`, `predictedStateSeq`, `plannedControlSeq`, `cavMpc_first_step_admissible`.

## Formalization notes

Follows literal Eq. (13) horizon indexing `Fin (N + 1)` and makes explicit the standard positive
semidefiniteness of `P^1_i, P^2_i, P^3_i` and convexity of `Q_i`.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_1908_02879

/-! ### Weighted Quadratic Norms -/

section WeightedNorm

/-- Matrix-weighted squared Euclidean norm $\|z\|_P^2 = z^\top P z$ on
`EuclideanSpace ℝ (Fin k)`. -/
def weightedNormSq {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (z : EuclideanSpace ℝ (Fin k)) : ℝ :=
  dotProduct z.ofLp (P *ᵥ z.ofLp)

/-- Definitional unfolding of `weightedNormSq`. -/
theorem weightedNormSq_def {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (z : EuclideanSpace ℝ (Fin k)) :
    weightedNormSq P z = dotProduct z.ofLp (P *ᵥ z.ofLp) := rfl

/-- Pointwise evaluation identity for `weightedNormSq`. -/
lemma weightedNormSq_apply {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (z : EuclideanSpace ℝ (Fin k)) :
    weightedNormSq P z = dotProduct z.ofLp (P *ᵥ z.ofLp) := rfl

/-- Evaluating `weightedNormSq P` at `0` yields `0`. -/
@[simp, grind =]
lemma weightedNormSq_zero {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) :
    weightedNormSq P 0 = 0 := by simp [weightedNormSq]

/-- Quadratic scaling of `weightedNormSq P` under scalar multiplication. -/
@[simp, grind =]
lemma weightedNormSq_smul {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (c : ℝ)
    (z : EuclideanSpace ℝ (Fin k)) : weightedNormSq P (c • z) = c ^ 2 * weightedNormSq P z := by
  rw [weightedNormSq_apply, weightedNormSq_apply]
  have hsmul : (c • z).ofLp = c • z.ofLp := rfl
  rw [hsmul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

/-- Negation invariance of `weightedNormSq P`. -/
@[simp, grind =]
lemma weightedNormSq_neg {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (z : EuclideanSpace ℝ (Fin k)) :
    weightedNormSq P (-z) = weightedNormSq P z := by simpa using weightedNormSq_smul P (-1) z

/-- Nonnegativity of `weightedNormSq P` when `P` is positive semidefinite. -/
theorem weightedNormSq_nonneg {k : ℕ} {P : Matrix (Fin k) (Fin k) ℝ}
    (hP : P.PosSemidef) (z : EuclideanSpace ℝ (Fin k)) : 0 ≤ weightedNormSq P z := by
  simpa [weightedNormSq] using hP.dotProduct_mulVec_nonneg z.ofLp

private lemma dotProduct_mulVec_comm_of_posSemidef {k : ℕ} {P : Matrix (Fin k) (Fin k) ℝ}
    (hP : P.PosSemidef) (x y : Fin k → ℝ) :
    dotProduct x (P *ᵥ y) = dotProduct y (P *ᵥ x) := by
  have hsym : Pᵀ = P := by
    ext i j
    simpa [Matrix.transpose_apply] using (Matrix.ext_iff.mpr hP.isHermitian.eq) i j
  calc dotProduct x (P *ᵥ y) = dotProduct (x ᵥ* P) y := dotProduct_mulVec x P y
    _ = dotProduct (Pᵀ *ᵥ x) y := by rw [← mulVec_transpose]
    _ = dotProduct (P *ᵥ x) y := by rw [hsym]
    _ = dotProduct y (P *ᵥ x) := dotProduct_comm _ _

private lemma weightedNormSq_add_eq {k : ℕ} {P : Matrix (Fin k) (Fin k) ℝ}
    (hP : P.PosSemidef) (x y : EuclideanSpace ℝ (Fin k)) :
    weightedNormSq P (x + y) =
      weightedNormSq P x + 2 * dotProduct x.ofLp (P *ᵥ y.ofLp) + weightedNormSq P y := by
  have hadd : (x + y).ofLp = x.ofLp + y.ofLp := rfl
  have hcomm := dotProduct_mulVec_comm_of_posSemidef hP y.ofLp x.ofLp
  rw [weightedNormSq_apply, weightedNormSq_apply, weightedNormSq_apply, hadd,
    mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hcomm]; ring

private lemma weightedNormSq_sub_eq {k : ℕ} {P : Matrix (Fin k) (Fin k) ℝ}
    (hP : P.PosSemidef) (x y : EuclideanSpace ℝ (Fin k)) :
    weightedNormSq P (x - y) =
      weightedNormSq P x - 2 * dotProduct x.ofLp (P *ᵥ y.ofLp) + weightedNormSq P y := by
  have hsub : x - y = x + (-y) := sub_eq_add_neg x y
  have hneg : (-y).ofLp = -y.ofLp := rfl
  rw [hsub, weightedNormSq_add_eq hP x (-y), weightedNormSq_neg, hneg, mulVec_neg, dotProduct_neg]
  ring

/-- Exact affine-combination identity for `weightedNormSq P` when `P` is positive semidefinite. -/
theorem weightedNormSq_combo_eq {k : ℕ} {P : Matrix (Fin k) (Fin k) ℝ}
    (hP : P.PosSemidef) (z₁ z₂ : EuclideanSpace ℝ (Fin k)) {a b : ℝ} (hab : a + b = 1) :
    weightedNormSq P (a • z₁ + b • z₂) =
      a * weightedNormSq P z₁ + b * weightedNormSq P z₂ -
        a * b * weightedNormSq P (z₁ - z₂) := by
  have hb : b = 1 - a := by linarith
  subst hb
  rw [weightedNormSq_add_eq hP (a • z₁) ((1 - a) • z₂),
    weightedNormSq_smul, weightedNormSq_smul, weightedNormSq_sub_eq hP z₁ z₂]
  have hz1 : (a • z₁).ofLp = a • z₁.ofLp := rfl
  have hz2 : ((1 - a) • z₂).ofLp = (1 - a) • z₂.ofLp := rfl
  rw [hz1, hz2, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

/-- Global convexity of `weightedNormSq P` on `Set.univ` when `P` is positive semidefinite. -/
theorem convexOn_weightedNormSq {k : ℕ} {P : Matrix (Fin k) (Fin k) ℝ}
    (hP : P.PosSemidef) : ConvexOn ℝ Set.univ (weightedNormSq P) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  rw [weightedNormSq_combo_eq hP z₁ z₂ hab]
  have hnonneg : 0 ≤ weightedNormSq P (z₁ - z₂) := weightedNormSq_nonneg hP (z₁ - z₂)
  have hterm : 0 ≤ a * b * weightedNormSq P (z₁ - z₂) := by positivity
  simp only [smul_eq_mul]; linarith

end WeightedNorm

/-! ### Coordinate Box Constraints -/

section CoordinateBox

/-- Coordinate-wise hyperrectangle constraint `lo j ≤ x j ≤ hi j` for all `j : Fin k`. -/
def InBox {k : ℕ} (lo hi x : EuclideanSpace ℝ (Fin k)) : Prop :=
  ∀ j : Fin k, lo j ≤ x j ∧ x j ≤ hi j

/-- Definitional unfolding of `InBox`. -/
theorem inBox_def {k : ℕ} (lo hi x : EuclideanSpace ℝ (Fin k)) :
    InBox lo hi x = (∀ j : Fin k, lo j ≤ x j ∧ x j ≤ hi j) := rfl

/-- Pointwise equivalence for `InBox`. -/
@[simp, grind =]
lemma inBox_iff {k : ℕ} {lo hi x : EuclideanSpace ℝ (Fin k)} :
    InBox lo hi x ↔ ∀ j : Fin k, lo j ≤ x j ∧ x j ≤ hi j := Iff.rfl

/-- Lower corner membership in `InBox` when `lo ≤ hi` coordinate-wise. -/
lemma inBox_self_left {k : ℕ} {lo hi : EuclideanSpace ℝ (Fin k)}
    (hle : ∀ j : Fin k, lo j ≤ hi j) : InBox lo hi lo := fun j ↦ ⟨le_rfl, hle j⟩

/-- Upper corner membership in `InBox` when `lo ≤ hi` coordinate-wise. -/
lemma inBox_self_right {k : ℕ} {lo hi : EuclideanSpace ℝ (Fin k)}
    (hle : ∀ j : Fin k, lo j ≤ hi j) : InBox lo hi hi := fun j ↦ ⟨hle j, le_rfl⟩

/-- Convexity of the coordinate box `{x | InBox lo hi x}` in `EuclideanSpace ℝ (Fin k)`. -/
theorem convex_inBox {k : ℕ} (lo hi : EuclideanSpace ℝ (Fin k)) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin k) | InBox lo hi x} := by
  intro x hx y hy a b ha hb hab j
  have hx' := hx j; have hy' := hy j
  have happ : (a • x + b • y) j = a * x j + b * y j := rfl
  rw [happ]
  refine ⟨?_, ?_⟩
  · calc lo j = (a + b) * lo j := by rw [hab, one_mul]
      _ = a * lo j + b * lo j := add_mul a b (lo j)
      _ ≤ a * x j + b * y j :=
        add_le_add (mul_le_mul_of_nonneg_left hx'.1 ha) (mul_le_mul_of_nonneg_left hy'.1 hb)
  · calc a * x j + b * y j ≤ a * hi j + b * hi j :=
        add_le_add (mul_le_mul_of_nonneg_left hx'.2 ha) (mul_le_mul_of_nonneg_left hy'.2 hb)
      _ = (a + b) * hi j := (add_mul a b (hi j)).symm
      _ = hi j := by rw [hab, one_mul]

/-- Closedness of the coordinate box `{x | InBox lo hi x}` in `EuclideanSpace ℝ (Fin k)`. -/
theorem isClosed_inBox {k : ℕ} (lo hi : EuclideanSpace ℝ (Fin k)) :
    IsClosed {x : EuclideanSpace ℝ (Fin k) | InBox lo hi x} := by
  have heq : {x : EuclideanSpace ℝ (Fin k) | InBox lo hi x} =
      ⋂ j : Fin k, ({x : EuclideanSpace ℝ (Fin k) | lo j ≤ x j} ∩
        {x : EuclideanSpace ℝ (Fin k) | x j ≤ hi j}) := by ext x; simp [inBox_iff]
  rw [heq]
  refine isClosed_iInter fun j ↦ IsClosed.inter ?_ ?_
  · exact isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) j)
  · exact isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) j) continuous_const

/-- Compactness of the coordinate box `{x | InBox lo hi x}` in `EuclideanSpace ℝ (Fin k)`. -/
theorem isCompact_inBox {k : ℕ} (lo hi : EuclideanSpace ℝ (Fin k)) :
    IsCompact {x : EuclideanSpace ℝ (Fin k) | InBox lo hi x} := by
  let e : EuclideanSpace ℝ (Fin k) ≃ₜ (Fin k → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).toHomeomorph
  have hpre : {x : EuclideanSpace ℝ (Fin k) | InBox lo hi x} =
      e ⁻¹' (Set.univ.pi fun j : Fin k ↦ Set.Icc (lo j) (hi j)) := by
    ext x; rw [Set.mem_preimage, Set.mem_univ_pi]
    simp only [e, ContinuousLinearEquiv.coe_toHomeomorph, PiLp.continuousLinearEquiv_apply,
      Set.mem_Icc, Set.mem_ofPred_eq, inBox_iff]
  rw [hpre]
  exact e.isCompact_preimage.mpr (isCompact_univ_pi fun j ↦ isCompact_Icc)

end CoordinateBox

/-! ### Time-to-Collision Safety Metric -/

section TimeToCollision

/-- Extended-real time-to-collision $\gamma_i(x_{\mathrm{ego}}, x_{\mathrm{lead}})$:
$\top$ when $v_{\mathrm{lead}} \ge v_{\mathrm{ego}}$, and
$\|\mathrm{pos}(x_{\mathrm{ego}}) - \mathrm{pos}(x_{\mathrm{lead}})\| /
(v_{\mathrm{ego}} - v_{\mathrm{lead}})$ when $v_{\mathrm{lead}} < v_{\mathrm{ego}}$. -/
noncomputable def timeToCollision {n d : ℕ}
    (pos : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (vel : EuclideanSpace ℝ (Fin n) → ℝ) (xEgo xLead : EuclideanSpace ℝ (Fin n)) : WithTop ℝ :=
  if vel xLead ≥ vel xEgo then (⊤ : WithTop ℝ)
  else (‖pos xEgo - pos xLead‖ / (vel xEgo - vel xLead) : ℝ)

/-- Definitional unfolding of `timeToCollision`. -/
theorem timeToCollision_def {n d : ℕ}
    (pos : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (vel : EuclideanSpace ℝ (Fin n) → ℝ) (xEgo xLead : EuclideanSpace ℝ (Fin n)) :
    timeToCollision pos vel xEgo xLead = if vel xLead ≥ vel xEgo then (⊤ : WithTop ℝ)
      else (‖pos xEgo - pos xLead‖ / (vel xEgo - vel xLead) : ℝ) := rfl

/-- When `vel xEgo ≤ vel xLead`, `timeToCollision` equals `⊤`. -/
@[simp]
lemma timeToCollision_of_le {n d : ℕ}
    (pos : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (vel : EuclideanSpace ℝ (Fin n) → ℝ) {xEgo xLead : EuclideanSpace ℝ (Fin n)}
    (h : vel xEgo ≤ vel xLead) : timeToCollision pos vel xEgo xLead = ⊤ := by
  rw [timeToCollision_def, ite_eq_left_iff]; exact fun hnot ↦ absurd h hnot

/-- `timeToCollision pos vel xEgo xLead = ⊤` if and only if `vel xEgo ≤ vel xLead`. -/
@[simp, grind =]
theorem timeToCollision_eq_top_iff {n d : ℕ}
    (pos : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (vel : EuclideanSpace ℝ (Fin n) → ℝ) (xEgo xLead : EuclideanSpace ℝ (Fin n)) :
    timeToCollision pos vel xEgo xLead = ⊤ ↔ vel xEgo ≤ vel xLead := by
  rw [timeToCollision_def]; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false WithTop.coe_ne_top h

/-- When `vel xLead < vel xEgo`, `timeToCollision` evaluates to
`‖pos xEgo - pos xLead‖ / (vel xEgo - vel xLead)`. -/
@[simp]
lemma timeToCollision_of_lt {n d : ℕ}
    (pos : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (vel : EuclideanSpace ℝ (Fin n) → ℝ) {xEgo xLead : EuclideanSpace ℝ (Fin n)}
    (h : vel xLead < vel xEgo) :
    timeToCollision pos vel xEgo xLead = (‖pos xEgo - pos xLead‖ / (vel xEgo - vel xLead) : ℝ) := by
  rw [timeToCollision_def, ite_eq_right_iff]; exact fun hle ↦ absurd h (not_lt.mpr hle)

/-- Nonnegativity of `timeToCollision` in `WithTop ℝ`. -/
theorem timeToCollision_nonneg {n d : ℕ}
    (pos : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (vel : EuclideanSpace ℝ (Fin n) → ℝ) (xEgo xLead : EuclideanSpace ℝ (Fin n)) :
    0 ≤ timeToCollision pos vel xEgo xLead := by
  by_cases h : vel xEgo ≤ vel xLead
  · rw [timeToCollision_of_le pos vel h]; exact le_top
  · have hlt : vel xLead < vel xEgo := lt_of_not_ge h
    rw [timeToCollision_of_lt pos vel hlt]
    exact WithTop.coe_nonneg.mpr (div_nonneg (norm_nonneg _) (sub_pos.mpr hlt).le)

/-- Linear inequality characterization of `(Γ : WithTop ℝ) ≤ timeToCollision pos vel xEgo xLead`
for any nonnegative threshold `0 ≤ Γ`. -/
theorem timeToCollision_ge_coe_iff_of_nonneg {n d : ℕ}
    (pos : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (vel : EuclideanSpace ℝ (Fin n) → ℝ) (xEgo xLead : EuclideanSpace ℝ (Fin n))
    {Γ : ℝ} (hΓ : 0 ≤ Γ) : (Γ : WithTop ℝ) ≤ timeToCollision pos vel xEgo xLead ↔
      Γ * (vel xEgo - vel xLead) ≤ ‖pos xEgo - pos xLead‖ := by
  by_cases h : vel xEgo ≤ vel xLead
  · rw [timeToCollision_of_le pos vel h]
    exact iff_of_true le_top
      ((mul_nonpos_of_nonneg_of_nonpos hΓ (sub_nonpos.mpr h)).trans (norm_nonneg _))
  · have hlt : vel xLead < vel xEgo := lt_of_not_ge h
    rw [timeToCollision_of_lt pos vel hlt, WithTop.coe_le_coe, le_div_iff₀ (sub_pos.mpr hlt)]

/-- Linear inequality characterization of `(Γ : WithTop ℝ) ≤ timeToCollision pos vel xEgo xLead`
for any strictly positive threshold `0 < Γ`. -/
theorem timeToCollision_ge_coe_iff {n d : ℕ}
    (pos : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (vel : EuclideanSpace ℝ (Fin n) → ℝ) (xEgo xLead : EuclideanSpace ℝ (Fin n))
    {Γ : ℝ} (hΓ : 0 < Γ) : (Γ : WithTop ℝ) ≤ timeToCollision pos vel xEgo xLead ↔
      Γ * (vel xEgo - vel xLead) ≤ ‖pos xEgo - pos xLead‖ :=
  timeToCollision_ge_coe_iff_of_nonneg pos vel xEgo xLead hΓ.le

/-- Collision-free guarantee: a positive time-to-collision lower bound `0 < Γ ≤ γ_i` under
positive closing speed `vel xLead < vel xEgo` forces strictly distinct vehicle positions. -/
theorem pos_ne_of_timeToCollision_ge {n d : ℕ}
    (pos : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (vel : EuclideanSpace ℝ (Fin n) → ℝ) {xEgo xLead : EuclideanSpace ℝ (Fin n)}
    {Γ : ℝ} (hΓ : 0 < Γ) (httc : (Γ : WithTop ℝ) ≤ timeToCollision pos vel xEgo xLead)
    (hvel : vel xLead < vel xEgo) : pos xEgo ≠ pos xLead := by
  have hdist := (timeToCollision_ge_coe_iff pos vel xEgo xLead hΓ).mp httc
  have hpos : 0 < ‖pos xEgo - pos xLead‖ := lt_of_lt_of_le (mul_pos hΓ (sub_pos.mpr hvel)) hdist
  intro heq; rw [heq, sub_self, norm_zero] at hpos; exact lt_irrefl 0 hpos

/-- Joint monotonicity of `timeToCollision` in distance and closing speed. -/
theorem timeToCollision_mono {n d : ℕ}
    (pos : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (vel : EuclideanSpace ℝ (Fin n) → ℝ) {xEgo₁ xLead₁ xEgo₂ xLead₂ : EuclideanSpace ℝ (Fin n)}
    (hdist : ‖pos xEgo₁ - pos xLead₁‖ ≤ ‖pos xEgo₂ - pos xLead₂‖)
    (hclosing : vel xEgo₂ - vel xLead₂ ≤ vel xEgo₁ - vel xLead₁) :
    timeToCollision pos vel xEgo₁ xLead₁ ≤ timeToCollision pos vel xEgo₂ xLead₂ := by
  by_cases h2 : vel xEgo₂ ≤ vel xLead₂
  · rw [timeToCollision_of_le pos vel h2]; exact le_top
  · have hpos2 : 0 < vel xEgo₂ - vel xLead₂ := sub_pos.mpr (lt_of_not_ge h2)
    have hpos1 : 0 < vel xEgo₁ - vel xLead₁ := lt_of_lt_of_le hpos2 hclosing
    rw [timeToCollision_of_lt pos vel (sub_pos.mp hpos1),
      timeToCollision_of_lt pos vel (lt_of_not_ge h2), WithTop.coe_le_coe]
    exact div_le_div₀ (norm_nonneg _) hdist hpos2 hclosing

/-- Monotonicity of `timeToCollision` with respect to inter-vehicle Euclidean distance at equal
ego and leader speeds. -/
theorem timeToCollision_mono_dist {n d : ℕ}
    (pos : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (vel : EuclideanSpace ℝ (Fin n) → ℝ) {xEgo₁ xLead₁ xEgo₂ xLead₂ : EuclideanSpace ℝ (Fin n)}
    (hdist : ‖pos xEgo₁ - pos xLead₁‖ ≤ ‖pos xEgo₂ - pos xLead₂‖)
    (hvelEgo : vel xEgo₁ = vel xEgo₂) (hvelLead : vel xLead₁ = vel xLead₂) :
    timeToCollision pos vel xEgo₁ xLead₁ ≤ timeToCollision pos vel xEgo₂ xLead₂ :=
  timeToCollision_mono pos vel hdist (by rw [hvelEgo, hvelLead])

end TimeToCollision

/-! ### Platoon Dynamics and Finite-Horizon CAV MPC Formulation -/

section PlatoonAndMpc

/-- Discrete-time platoon kinematics for `c + 1` connected vehicles indexed by `Fin (c + 1)`
(where `0` denotes the lead vehicle and `1, ..., c` denote followers). -/
@[ext]
structure PlatoonDynamics (c n m d : ℕ) where
  /-- Discrete-time state transition map $f_i(x, u)$ for vehicle $i \in \{0, \dots, c\}$. -/
  step : Fin (c + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n)
  /-- Spatial position readout mapping $n$-dimensional vehicle state to $\mathbb{R}^d$. -/
  pos : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)
  /-- Scalar velocity readout mapping $n$-dimensional vehicle state to $\mathbb{R}$. -/
  vel : EuclideanSpace ℝ (Fin n) → ℝ

/-- Discrete-time state trajectory of vehicle `i` in `dyn` from `x₀` under control `u`. -/
def PlatoonDynamics.vehicleTrajectory {c n m d : ℕ} (dyn : PlatoonDynamics c n m d)
    (i : Fin (c + 1)) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin n) := Dynamics.stateRollout (fun _ ↦ dyn.step i) x₀ u

/-- Definitional unfolding of `PlatoonDynamics.vehicleTrajectory`. -/
theorem PlatoonDynamics.vehicleTrajectory_def {c n m d : ℕ} (dyn : PlatoonDynamics c n m d)
    (i : Fin (c + 1)) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    dyn.vehicleTrajectory i x₀ u = Dynamics.stateRollout (fun _ ↦ dyn.step i) x₀ u := rfl

/-- Pointwise evaluation of `PlatoonDynamics.vehicleTrajectory`. -/
lemma PlatoonDynamics.vehicleTrajectory_apply {c n m d : ℕ} (dyn : PlatoonDynamics c n m d)
    (i : Fin (c + 1)) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (t : ℕ) :
    dyn.vehicleTrajectory i x₀ u t = Dynamics.stateRollout (fun _ ↦ dyn.step i) x₀ u t := rfl

/-- Initial state of `PlatoonDynamics.vehicleTrajectory` at step `0`. -/
@[simp, grind =]
lemma PlatoonDynamics.vehicleTrajectory_zero {c n m d : ℕ} (dyn : PlatoonDynamics c n m d)
    (i : Fin (c + 1)) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    dyn.vehicleTrajectory i x₀ u 0 = x₀ := rfl

/-- One-step recurrence of `PlatoonDynamics.vehicleTrajectory`. -/
@[simp, grind =]
lemma PlatoonDynamics.vehicleTrajectory_succ {c n m d : ℕ} (dyn : PlatoonDynamics c n m d)
    (i : Fin (c + 1)) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (t : ℕ) :
    dyn.vehicleTrajectory i x₀ u (t + 1) =
      dyn.step i (dyn.vehicleTrajectory i x₀ u t) (u t) := rfl

/-- Time-to-collision between ego state `xEgo` and preceding vehicle state `xLead` in `dyn`. -/
noncomputable def PlatoonDynamics.ttc {c n m d : ℕ} (dyn : PlatoonDynamics c n m d)
    (xEgo xLead : EuclideanSpace ℝ (Fin n)) : WithTop ℝ :=
  timeToCollision dyn.pos dyn.vel xEgo xLead

/-- Definitional unfolding of `PlatoonDynamics.ttc`. -/
theorem PlatoonDynamics.ttc_def {c n m d : ℕ} (dyn : PlatoonDynamics c n m d)
    (xEgo xLead : EuclideanSpace ℝ (Fin n)) :
    dyn.ttc xEgo xLead = timeToCollision dyn.pos dyn.vel xEgo xLead := rfl

/-- Pointwise evaluation of `PlatoonDynamics.ttc`. -/
@[simp, grind =]
lemma PlatoonDynamics.ttc_apply {c n m d : ℕ} (dyn : PlatoonDynamics c n m d)
    (xEgo xLead : EuclideanSpace ℝ (Fin n)) :
    dyn.ttc xEgo xLead = timeToCollision dyn.pos dyn.vel xEgo xLead := rfl

/-- Finite-horizon Model Predictive Control specification for a follower vehicle over horizon `N`
(`k ∈ Fin (N + 1)`), with state dimension `n`, control dimension `m`, and spatial dimension `d`. -/
@[ext]
structure CavMpcSpec (n m d N : ℕ) where
  /-- Discrete-time vehicle transition map $f_i(x, u)$. -/
  step : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
  /-- Spatial position readout mapping vehicle state to $\mathbb{R}^d$. -/
  pos : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)
  /-- Scalar velocity readout mapping vehicle state to $\mathbb{R}$. -/
  vel : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Current initial state $x_i(t)$ at the start of the prediction horizon. -/
  xInit : EuclideanSpace ℝ (Fin n)
  /-- Predicted state trajectory $x_{i-1}(t + k \mid t)$ of the preceding vehicle. -/
  xLead : Fin (N + 1) → EuclideanSpace ℝ (Fin n)
  /-- Reference state trajectory $x^{\mathrm{ref}}(t + k)$ over the prediction horizon. -/
  xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin n)
  /-- Preceding-vehicle state tracking weight matrix $P^1_i$. -/
  P1 : Matrix (Fin n) (Fin n) ℝ
  /-- Reference trajectory tracking weight matrix $P^2_i$. -/
  P2 : Matrix (Fin n) (Fin n) ℝ
  /-- Control input effort weight matrix $P^3_i$. -/
  P3 : Matrix (Fin m) (Fin m) ℝ
  /-- Terminal state cost-to-go function $Q_i$. -/
  Q : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Minimum required time-to-collision safety threshold $\Gamma_i(t + k)$. -/
  ttcMin : Fin (N + 1) → ℝ
  /-- Lower box bound $\underline{x}_i$ on vehicle states. -/
  xMin : EuclideanSpace ℝ (Fin n)
  /-- Upper box bound $\overline{x}_i$ on vehicle states. -/
  xMax : EuclideanSpace ℝ (Fin n)
  /-- Lower box bound $\underline{u}_i$ on control inputs. -/
  uMin : EuclideanSpace ℝ (Fin m)
  /-- Upper box bound $\overline{u}_i$ on control inputs. -/
  uMax : EuclideanSpace ℝ (Fin m)

/-- Extract a `CavMpcSpec n m d N` for follower vehicle `i.succ` (`i : Fin c`) from `dyn`. -/
def PlatoonDynamics.toCavMpcSpec {c n m d : ℕ} (dyn : PlatoonDynamics c n m d)
    (i : Fin c) (N : ℕ) (xInit : EuclideanSpace ℝ (Fin n))
    (xLead xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (P1 P2 : Matrix (Fin n) (Fin n) ℝ) (P3 : Matrix (Fin m) (Fin m) ℝ)
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (ttcMin : Fin (N + 1) → ℝ)
    (xMin xMax : EuclideanSpace ℝ (Fin n)) (uMin uMax : EuclideanSpace ℝ (Fin m)) :
    CavMpcSpec n m d N where
  step := dyn.step i.succ; pos := dyn.pos; vel := dyn.vel; xInit := xInit; xLead := xLead
  xRef := xRef; P1 := P1; P2 := P2; P3 := P3; Q := Q; ttcMin := ttcMin
  xMin := xMin; xMax := xMax; uMin := uMin; uMax := uMax

/-- Definitional unfolding of `PlatoonDynamics.toCavMpcSpec`. -/
theorem PlatoonDynamics.toCavMpcSpec_def {c n m d : ℕ} (dyn : PlatoonDynamics c n m d)
    (i : Fin c) (N : ℕ) (xInit : EuclideanSpace ℝ (Fin n))
    (xLead xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (P1 P2 : Matrix (Fin n) (Fin n) ℝ) (P3 : Matrix (Fin m) (Fin m) ℝ)
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (ttcMin : Fin (N + 1) → ℝ)
    (xMin xMax : EuclideanSpace ℝ (Fin n)) (uMin uMax : EuclideanSpace ℝ (Fin m)) :
    dyn.toCavMpcSpec i N xInit xLead xRef P1 P2 P3 Q ttcMin xMin xMax uMin uMax =
      { step := dyn.step i.succ, pos := dyn.pos, vel := dyn.vel, xInit := xInit, xLead := xLead,
        xRef := xRef, P1 := P1, P2 := P2, P3 := P3, Q := Q, ttcMin := ttcMin,
        xMin := xMin, xMax := xMax, uMin := uMin, uMax := uMax } := rfl

/-- Transition-map projection of `PlatoonDynamics.toCavMpcSpec`. -/
@[simp, grind =]
lemma PlatoonDynamics.toCavMpcSpec_step {c n m d : ℕ} (dyn : PlatoonDynamics c n m d)
    (i : Fin c) (N : ℕ) (xInit : EuclideanSpace ℝ (Fin n))
    (xLead xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (P1 P2 : Matrix (Fin n) (Fin n) ℝ) (P3 : Matrix (Fin m) (Fin m) ℝ)
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (ttcMin : Fin (N + 1) → ℝ)
    (xMin xMax : EuclideanSpace ℝ (Fin n)) (uMin uMax : EuclideanSpace ℝ (Fin m)) :
    (dyn.toCavMpcSpec i N xInit xLead xRef P1 P2 P3 Q ttcMin xMin xMax uMin uMax).step =
      dyn.step i.succ := rfl

/-- Position-readout projection of `PlatoonDynamics.toCavMpcSpec`. -/
@[simp, grind =]
lemma PlatoonDynamics.toCavMpcSpec_pos {c n m d : ℕ} (dyn : PlatoonDynamics c n m d)
    (i : Fin c) (N : ℕ) (xInit : EuclideanSpace ℝ (Fin n))
    (xLead xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (P1 P2 : Matrix (Fin n) (Fin n) ℝ) (P3 : Matrix (Fin m) (Fin m) ℝ)
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (ttcMin : Fin (N + 1) → ℝ)
    (xMin xMax : EuclideanSpace ℝ (Fin n)) (uMin uMax : EuclideanSpace ℝ (Fin m)) :
    (dyn.toCavMpcSpec i N xInit xLead xRef P1 P2 P3 Q ttcMin xMin xMax uMin uMax).pos =
      dyn.pos := rfl

/-- Velocity-readout projection of `PlatoonDynamics.toCavMpcSpec`. -/
@[simp, grind =]
lemma PlatoonDynamics.toCavMpcSpec_vel {c n m d : ℕ} (dyn : PlatoonDynamics c n m d)
    (i : Fin c) (N : ℕ) (xInit : EuclideanSpace ℝ (Fin n))
    (xLead xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (P1 P2 : Matrix (Fin n) (Fin n) ℝ) (P3 : Matrix (Fin m) (Fin m) ℝ)
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (ttcMin : Fin (N + 1) → ℝ)
    (xMin xMax : EuclideanSpace ℝ (Fin n)) (uMin uMax : EuclideanSpace ℝ (Fin m)) :
    (dyn.toCavMpcSpec i N xInit xLead xRef P1 P2 P3 Q ttcMin xMin xMax uMin uMax).vel =
      dyn.vel := rfl

/-- Initial-state projection of `PlatoonDynamics.toCavMpcSpec`. -/
@[simp, grind =]
lemma PlatoonDynamics.toCavMpcSpec_xInit {c n m d : ℕ} (dyn : PlatoonDynamics c n m d)
    (i : Fin c) (N : ℕ) (xInit : EuclideanSpace ℝ (Fin n))
    (xLead xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (P1 P2 : Matrix (Fin n) (Fin n) ℝ) (P3 : Matrix (Fin m) (Fin m) ℝ)
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (ttcMin : Fin (N + 1) → ℝ)
    (xMin xMax : EuclideanSpace ℝ (Fin n)) (uMin uMax : EuclideanSpace ℝ (Fin m)) :
    (dyn.toCavMpcSpec i N xInit xLead xRef P1 P2 P3 Q ttcMin xMin xMax uMin uMax).xInit =
      xInit := rfl

/-- Preceding-vehicle trajectory projection of `PlatoonDynamics.toCavMpcSpec`. -/
@[simp, grind =]
lemma PlatoonDynamics.toCavMpcSpec_xLead {c n m d : ℕ} (dyn : PlatoonDynamics c n m d)
    (i : Fin c) (N : ℕ) (xInit : EuclideanSpace ℝ (Fin n))
    (xLead xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (P1 P2 : Matrix (Fin n) (Fin n) ℝ) (P3 : Matrix (Fin m) (Fin m) ℝ)
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (ttcMin : Fin (N + 1) → ℝ)
    (xMin xMax : EuclideanSpace ℝ (Fin n)) (uMin uMax : EuclideanSpace ℝ (Fin m)) :
    (dyn.toCavMpcSpec i N xInit xLead xRef P1 P2 P3 Q ttcMin xMin xMax uMin uMax).xLead =
      xLead := rfl

/-- Reference trajectory projection of `PlatoonDynamics.toCavMpcSpec`. -/
@[simp, grind =]
lemma PlatoonDynamics.toCavMpcSpec_xRef {c n m d : ℕ} (dyn : PlatoonDynamics c n m d)
    (i : Fin c) (N : ℕ) (xInit : EuclideanSpace ℝ (Fin n))
    (xLead xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (P1 P2 : Matrix (Fin n) (Fin n) ℝ) (P3 : Matrix (Fin m) (Fin m) ℝ)
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (ttcMin : Fin (N + 1) → ℝ)
    (xMin xMax : EuclideanSpace ℝ (Fin n)) (uMin uMax : EuclideanSpace ℝ (Fin m)) :
    (dyn.toCavMpcSpec i N xInit xLead xRef P1 P2 P3 Q ttcMin xMin xMax uMin uMax).xRef =
      xRef := rfl

/-- Preceding-vehicle tracking weight projection of `PlatoonDynamics.toCavMpcSpec`. -/
@[simp, grind =]
lemma PlatoonDynamics.toCavMpcSpec_P1 {c n m d : ℕ} (dyn : PlatoonDynamics c n m d)
    (i : Fin c) (N : ℕ) (xInit : EuclideanSpace ℝ (Fin n))
    (xLead xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (P1 P2 : Matrix (Fin n) (Fin n) ℝ) (P3 : Matrix (Fin m) (Fin m) ℝ)
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (ttcMin : Fin (N + 1) → ℝ)
    (xMin xMax : EuclideanSpace ℝ (Fin n)) (uMin uMax : EuclideanSpace ℝ (Fin m)) :
    (dyn.toCavMpcSpec i N xInit xLead xRef P1 P2 P3 Q ttcMin xMin xMax uMin uMax).P1 = P1 := rfl

/-- Reference tracking weight projection of `PlatoonDynamics.toCavMpcSpec`. -/
@[simp, grind =]
lemma PlatoonDynamics.toCavMpcSpec_P2 {c n m d : ℕ} (dyn : PlatoonDynamics c n m d)
    (i : Fin c) (N : ℕ) (xInit : EuclideanSpace ℝ (Fin n))
    (xLead xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (P1 P2 : Matrix (Fin n) (Fin n) ℝ) (P3 : Matrix (Fin m) (Fin m) ℝ)
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (ttcMin : Fin (N + 1) → ℝ)
    (xMin xMax : EuclideanSpace ℝ (Fin n)) (uMin uMax : EuclideanSpace ℝ (Fin m)) :
    (dyn.toCavMpcSpec i N xInit xLead xRef P1 P2 P3 Q ttcMin xMin xMax uMin uMax).P2 = P2 := rfl

/-- Control effort weight projection of `PlatoonDynamics.toCavMpcSpec`. -/
@[simp, grind =]
lemma PlatoonDynamics.toCavMpcSpec_P3 {c n m d : ℕ} (dyn : PlatoonDynamics c n m d)
    (i : Fin c) (N : ℕ) (xInit : EuclideanSpace ℝ (Fin n))
    (xLead xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (P1 P2 : Matrix (Fin n) (Fin n) ℝ) (P3 : Matrix (Fin m) (Fin m) ℝ)
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (ttcMin : Fin (N + 1) → ℝ)
    (xMin xMax : EuclideanSpace ℝ (Fin n)) (uMin uMax : EuclideanSpace ℝ (Fin m)) :
    (dyn.toCavMpcSpec i N xInit xLead xRef P1 P2 P3 Q ttcMin xMin xMax uMin uMax).P3 = P3 := rfl

/-- Terminal cost-to-go projection of `PlatoonDynamics.toCavMpcSpec`. -/
@[simp, grind =]
lemma PlatoonDynamics.toCavMpcSpec_Q {c n m d : ℕ} (dyn : PlatoonDynamics c n m d)
    (i : Fin c) (N : ℕ) (xInit : EuclideanSpace ℝ (Fin n))
    (xLead xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (P1 P2 : Matrix (Fin n) (Fin n) ℝ) (P3 : Matrix (Fin m) (Fin m) ℝ)
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (ttcMin : Fin (N + 1) → ℝ)
    (xMin xMax : EuclideanSpace ℝ (Fin n)) (uMin uMax : EuclideanSpace ℝ (Fin m)) :
    (dyn.toCavMpcSpec i N xInit xLead xRef P1 P2 P3 Q ttcMin xMin xMax uMin uMax).Q = Q := rfl

/-- Minimum TTC threshold projection of `PlatoonDynamics.toCavMpcSpec`. -/
@[simp, grind =]
lemma PlatoonDynamics.toCavMpcSpec_ttcMin {c n m d : ℕ} (dyn : PlatoonDynamics c n m d)
    (i : Fin c) (N : ℕ) (xInit : EuclideanSpace ℝ (Fin n))
    (xLead xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (P1 P2 : Matrix (Fin n) (Fin n) ℝ) (P3 : Matrix (Fin m) (Fin m) ℝ)
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (ttcMin : Fin (N + 1) → ℝ)
    (xMin xMax : EuclideanSpace ℝ (Fin n)) (uMin uMax : EuclideanSpace ℝ (Fin m)) :
    (dyn.toCavMpcSpec i N xInit xLead xRef P1 P2 P3 Q ttcMin xMin xMax uMin uMax).ttcMin =
      ttcMin := rfl

/-- Lower state box-bound projection of `PlatoonDynamics.toCavMpcSpec`. -/
@[simp, grind =]
lemma PlatoonDynamics.toCavMpcSpec_xMin {c n m d : ℕ} (dyn : PlatoonDynamics c n m d)
    (i : Fin c) (N : ℕ) (xInit : EuclideanSpace ℝ (Fin n))
    (xLead xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (P1 P2 : Matrix (Fin n) (Fin n) ℝ) (P3 : Matrix (Fin m) (Fin m) ℝ)
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (ttcMin : Fin (N + 1) → ℝ)
    (xMin xMax : EuclideanSpace ℝ (Fin n)) (uMin uMax : EuclideanSpace ℝ (Fin m)) :
    (dyn.toCavMpcSpec i N xInit xLead xRef P1 P2 P3 Q ttcMin xMin xMax uMin uMax).xMin =
      xMin := rfl

/-- Upper state box-bound projection of `PlatoonDynamics.toCavMpcSpec`. -/
@[simp, grind =]
lemma PlatoonDynamics.toCavMpcSpec_xMax {c n m d : ℕ} (dyn : PlatoonDynamics c n m d)
    (i : Fin c) (N : ℕ) (xInit : EuclideanSpace ℝ (Fin n))
    (xLead xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (P1 P2 : Matrix (Fin n) (Fin n) ℝ) (P3 : Matrix (Fin m) (Fin m) ℝ)
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (ttcMin : Fin (N + 1) → ℝ)
    (xMin xMax : EuclideanSpace ℝ (Fin n)) (uMin uMax : EuclideanSpace ℝ (Fin m)) :
    (dyn.toCavMpcSpec i N xInit xLead xRef P1 P2 P3 Q ttcMin xMin xMax uMin uMax).xMax =
      xMax := rfl

/-- Lower control box-bound projection of `PlatoonDynamics.toCavMpcSpec`. -/
@[simp, grind =]
lemma PlatoonDynamics.toCavMpcSpec_uMin {c n m d : ℕ} (dyn : PlatoonDynamics c n m d)
    (i : Fin c) (N : ℕ) (xInit : EuclideanSpace ℝ (Fin n))
    (xLead xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (P1 P2 : Matrix (Fin n) (Fin n) ℝ) (P3 : Matrix (Fin m) (Fin m) ℝ)
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (ttcMin : Fin (N + 1) → ℝ)
    (xMin xMax : EuclideanSpace ℝ (Fin n)) (uMin uMax : EuclideanSpace ℝ (Fin m)) :
    (dyn.toCavMpcSpec i N xInit xLead xRef P1 P2 P3 Q ttcMin xMin xMax uMin uMax).uMin =
      uMin := rfl

/-- Upper control box-bound projection of `PlatoonDynamics.toCavMpcSpec`. -/
@[simp, grind =]
lemma PlatoonDynamics.toCavMpcSpec_uMax {c n m d : ℕ} (dyn : PlatoonDynamics c n m d)
    (i : Fin c) (N : ℕ) (xInit : EuclideanSpace ℝ (Fin n))
    (xLead xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (P1 P2 : Matrix (Fin n) (Fin n) ℝ) (P3 : Matrix (Fin m) (Fin m) ℝ)
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (ttcMin : Fin (N + 1) → ℝ)
    (xMin xMax : EuclideanSpace ℝ (Fin n)) (uMin uMax : EuclideanSpace ℝ (Fin m)) :
    (dyn.toCavMpcSpec i N xInit xLead xRef P1 P2 P3 Q ttcMin xMin xMax uMin uMax).uMax =
      uMax := rfl

/-- Predicted state trajectory $k \mapsto x_i(t + k \mid t)$ over `k : Fin (N + 1)` rolled out
from `spec.xInit` under `spec.step` and control sequence `u`. -/
def horizonStates {n m d N : ℕ} (spec : CavMpcSpec n m d N)
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) (k : Fin (N + 1)) : EuclideanSpace ℝ (Fin n) :=
  Dynamics.stateRollout (fun _ ↦ spec.step) spec.xInit
    (fun j ↦ if h : j < N + 1 then u ⟨j, h⟩ else 0) k.val

/-- Definitional unfolding of `horizonStates`. -/
theorem horizonStates_def {n m d N : ℕ} (spec : CavMpcSpec n m d N)
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) (k : Fin (N + 1)) :
    horizonStates spec u k = Dynamics.stateRollout (fun _ ↦ spec.step) spec.xInit
      (fun j ↦ if h : j < N + 1 then u ⟨j, h⟩ else 0) k.val := rfl

/-- Initial horizon state $x_i(t \mid t) = x_i(t)$ at `k = 0`. -/
@[simp, grind =]
lemma horizonStates_zero {n m d N : ℕ} (spec : CavMpcSpec n m d N)
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) : horizonStates spec u 0 = spec.xInit := rfl

/-- One-step prediction recurrence
$x_i(t + k + 1 \mid t) = f_i(x_i(t + k \mid t), u_i(t + k \mid t))$ for `k : Fin N`. -/
@[simp, grind =]
lemma horizonStates_succ {n m d N : ℕ} (spec : CavMpcSpec n m d N)
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) (k : Fin N) :
    horizonStates spec u k.succ = spec.step (horizonStates spec u k.castSucc) (u k.castSucc) := by
  rw [horizonStates_def, Fin.val_succ, Dynamics.stateRollout_succ,
    dite_eq_left (Nat.lt_succ_of_lt k.isLt)]; rfl

/-- Uniqueness of finite-horizon state trajectories satisfying `x 0 = spec.xInit` and
`x k.succ = spec.step (x k.castSucc) (u k.castSucc)`. -/
theorem eq_horizonStates_iff {n m d N : ℕ} (spec : CavMpcSpec n m d N)
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) :
    (x 0 = spec.xInit ∧ ∀ k : Fin N, x k.succ = spec.step (x k.castSucc) (u k.castSucc)) ↔
      x = horizonStates spec u := by
  refine ⟨fun ⟨hx0, hstep⟩ ↦ funext fun k ↦ ?_, fun heq ↦ ?_⟩
  · induction k using Fin.induction with
    | zero => exact hx0
    | succ k ih => rw [hstep k, ih, horizonStates_succ]
  · subst heq; exact ⟨horizonStates_zero spec u, horizonStates_succ spec u⟩

/-- Predicted future state sequence $[x_i(t+1 \mid t), \dots, x_i(t+N \mid t)]$. -/
def predictedStateSeq {n m d N : ℕ} (spec : CavMpcSpec n m d N)
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) : Fin N → EuclideanSpace ℝ (Fin n) :=
  fun k ↦ horizonStates spec u k.succ

/-- Definitional unfolding of `predictedStateSeq`. -/
theorem predictedStateSeq_def {n m d N : ℕ} (spec : CavMpcSpec n m d N)
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) :
    predictedStateSeq spec u = fun k ↦ horizonStates spec u k.succ := rfl

/-- Pointwise evaluation of `predictedStateSeq`. -/
@[simp, grind =]
lemma predictedStateSeq_apply {n m d N : ℕ} (spec : CavMpcSpec n m d N)
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) (k : Fin N) :
    predictedStateSeq spec u k = horizonStates spec u k.succ := rfl

/-- Planned active control sequence $[u_i(t \mid t), \dots, u_i(t+N-1 \mid t)]$. -/
def plannedControlSeq {m N : ℕ} (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) :
    Fin N → EuclideanSpace ℝ (Fin m) := fun k ↦ u k.castSucc

/-- Definitional unfolding of `plannedControlSeq`. -/
theorem plannedControlSeq_def {m N : ℕ} (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) :
    plannedControlSeq u = fun k ↦ u k.castSucc := rfl

/-- Pointwise evaluation of `plannedControlSeq`. -/
@[simp, grind =]
lemma plannedControlSeq_apply {m N : ℕ} (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m))
    (k : Fin N) :
    plannedControlSeq u k = u k.castSucc := rfl

/-- First control input $u_i(t \mid t)$ applied by the receding-horizon control law. -/
def appliedControl {m N : ℕ} (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) := u 0

/-- Definitional unfolding of `appliedControl`. -/
theorem appliedControl_def {m N : ℕ} (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) :
    appliedControl u = u 0 := rfl

/-- Evaluation identity for `appliedControl`. -/
@[simp, grind =]
lemma appliedControl_eq {m N : ℕ} (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) :
    appliedControl u = u 0 := rfl

/-- Next closed-loop state $x_i(t + 1 \mid t) = f_i(x_i(t), u_i(t \mid t))$. -/
def nextHorizonState {n m d N : ℕ} (spec : CavMpcSpec n m d N)
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  spec.step spec.xInit (u 0)

/-- Definitional unfolding of `nextHorizonState`. -/
theorem nextHorizonState_def {n m d N : ℕ} (spec : CavMpcSpec n m d N)
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) :
    nextHorizonState spec u = spec.step spec.xInit (u 0) := rfl

/-- Closed-loop transition identity for `nextHorizonState` in terms of `appliedControl`. -/
lemma nextHorizonState_eq {n m d N : ℕ} (spec : CavMpcSpec n m d N)
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) :
    nextHorizonState spec u = spec.step spec.xInit (appliedControl u) := rfl

/-- When `0 < N`, `nextHorizonState spec u` equals `horizonStates spec u ⟨1, _⟩`. -/
lemma nextHorizonState_eq_horizonStates_one {n m d N : ℕ} (spec : CavMpcSpec n m d N)
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) (hN : 0 < N) :
    nextHorizonState spec u = horizonStates spec u ⟨1, Nat.succ_lt_succ hN⟩ := by
  have h1 : (⟨1, Nat.succ_lt_succ hN⟩ : Fin (N + 1)) = (⟨0, hN⟩ : Fin N).succ := rfl
  rw [h1, horizonStates_succ, nextHorizonState]; rfl

/-- Feasibility predicate `IsCavMpcFeasible spec u`: along `horizonStates spec u`, the TTC safety
bound, state box bounds, and control input box bounds hold at all steps `k : Fin (N + 1)`. -/
def IsCavMpcFeasible {n m d N : ℕ} (spec : CavMpcSpec n m d N)
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ k : Fin (N + 1), (spec.ttcMin k : WithTop ℝ) ≤
    timeToCollision spec.pos spec.vel (horizonStates spec u k) (spec.xLead k)) ∧
  (∀ k : Fin (N + 1), InBox spec.xMin spec.xMax (horizonStates spec u k)) ∧
  (∀ k : Fin (N + 1), InBox spec.uMin spec.uMax (u k))

/-- Definitional unfolding of `IsCavMpcFeasible`. -/
theorem isCavMpcFeasible_def {n m d N : ℕ} (spec : CavMpcSpec n m d N)
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) :
    IsCavMpcFeasible spec u = ((∀ k : Fin (N + 1), (spec.ttcMin k : WithTop ℝ) ≤
      timeToCollision spec.pos spec.vel (horizonStates spec u k) (spec.xLead k)) ∧
      (∀ k : Fin (N + 1), InBox spec.xMin spec.xMax (horizonStates spec u k)) ∧
      (∀ k : Fin (N + 1), InBox spec.uMin spec.uMax (u k))) := rfl

/-- Pointwise equivalence for `IsCavMpcFeasible`. -/
@[simp, grind =]
lemma isCavMpcFeasible_iff {n m d N : ℕ} {spec : CavMpcSpec n m d N}
    {u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)} :
    IsCavMpcFeasible spec u ↔ (∀ k : Fin (N + 1), (spec.ttcMin k : WithTop ℝ) ≤
      timeToCollision spec.pos spec.vel (horizonStates spec u k) (spec.xLead k)) ∧
      (∀ k : Fin (N + 1), InBox spec.xMin spec.xMax (horizonStates spec u k)) ∧
      (∀ k : Fin (N + 1), InBox spec.uMin spec.uMax (u k)) := Iff.rfl

/-- Equivalence between `IsCavMpcFeasible spec u` and existence of an explicit rolled-out state
trajectory satisfying the initial condition, one-step dynamics, TTC safety, and box bounds. -/
theorem isCavMpcFeasible_iff_exists_trajectory {n m d N : ℕ} (spec : CavMpcSpec n m d N)
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) :
    IsCavMpcFeasible spec u ↔ ∃ x : Fin (N + 1) → EuclideanSpace ℝ (Fin n),
      x 0 = spec.xInit ∧ (∀ k : Fin N, x k.succ = spec.step (x k.castSucc) (u k.castSucc)) ∧
      (∀ k : Fin (N + 1), (spec.ttcMin k : WithTop ℝ) ≤
        timeToCollision spec.pos spec.vel (x k) (spec.xLead k)) ∧
      (∀ k : Fin (N + 1), InBox spec.xMin spec.xMax (x k)) ∧
      (∀ k : Fin (N + 1), InBox spec.uMin spec.uMax (u k)) := by
  refine ⟨fun h ↦ ⟨horizonStates spec u, horizonStates_zero spec u,
    horizonStates_succ spec u, h.1, h.2.1, h.2.2⟩, ?_⟩
  rintro ⟨x, hx0, hstep, httc, hxbox, hubox⟩
  obtain rfl : x = horizonStates spec u := (eq_horizonStates_iff spec u x).mp ⟨hx0, hstep⟩
  exact ⟨httc, hxbox, hubox⟩

/-- Finite-horizon CAV MPC objective cost $J$ summing preceding-vehicle tracking error,
reference trajectory tracking error, and control effort over `k : Fin (N + 1)` plus the
terminal cost `spec.Q` at `Fin.last N`. -/
def cavMpcCost {n m d N : ℕ} (spec : CavMpcSpec n m d N)
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) : ℝ :=
  let x := horizonStates spec u
  (∑ k : Fin (N + 1), (weightedNormSq spec.P1 (x k - spec.xLead k) +
    weightedNormSq spec.P2 (x k - spec.xRef k) + weightedNormSq spec.P3 (u k))) +
  spec.Q (x (Fin.last N))

/-- Definitional unfolding of `cavMpcCost`. -/
theorem cavMpcCost_def {n m d N : ℕ} (spec : CavMpcSpec n m d N)
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) :
    cavMpcCost spec u = (∑ k : Fin (N + 1),
      (weightedNormSq spec.P1 (horizonStates spec u k - spec.xLead k) +
       weightedNormSq spec.P2 (horizonStates spec u k - spec.xRef k) +
       weightedNormSq spec.P3 (u k))) + spec.Q (horizonStates spec u (Fin.last N)) := rfl

/-- Global optimality predicate `IsCavMpcOptimal spec u` for the finite-horizon CAV MPC
problem. -/
def IsCavMpcOptimal {n m d N : ℕ} (spec : CavMpcSpec n m d N)
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsCavMpcFeasible spec u ∧ ∀ v : Fin (N + 1) → EuclideanSpace ℝ (Fin m),
    IsCavMpcFeasible spec v → cavMpcCost spec u ≤ cavMpcCost spec v

/-- Definitional unfolding of `IsCavMpcOptimal`. -/
theorem isCavMpcOptimal_def {n m d N : ℕ} (spec : CavMpcSpec n m d N)
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) :
    IsCavMpcOptimal spec u = (IsCavMpcFeasible spec u ∧
      ∀ v : Fin (N + 1) → EuclideanSpace ℝ (Fin m),
        IsCavMpcFeasible spec v → cavMpcCost spec u ≤ cavMpcCost spec v) := rfl

/-- Pointwise equivalence for `IsCavMpcOptimal`. -/
@[simp, grind =]
lemma isCavMpcOptimal_iff {n m d N : ℕ} {spec : CavMpcSpec n m d N}
    {u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)} :
    IsCavMpcOptimal spec u ↔ IsCavMpcFeasible spec u ∧
      ∀ v : Fin (N + 1) → EuclideanSpace ℝ (Fin m),
        IsCavMpcFeasible spec v → cavMpcCost spec u ≤ cavMpcCost spec v := Iff.rfl

/-- Feasibility projection from `IsCavMpcOptimal`. -/
theorem IsCavMpcOptimal.feasible {n m d N : ℕ} {spec : CavMpcSpec n m d N}
    {u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)} (h : IsCavMpcOptimal spec u) :
    IsCavMpcFeasible spec u := h.1

/-- Optimality comparison projection from `IsCavMpcOptimal`. -/
theorem IsCavMpcOptimal.le_of_feasible {n m d N : ℕ} {spec : CavMpcSpec n m d N}
    {u v : Fin (N + 1) → EuclideanSpace ℝ (Fin m)} (h : IsCavMpcOptimal spec u)
    (hv : IsCavMpcFeasible spec v) : cavMpcCost spec u ≤ cavMpcCost spec v := h.2 v hv

end PlatoonAndMpc

/-! ### Nonnegativity, Receding-Horizon Admissibility, and Linear-MPC Convexity -/

section MainTheorems

/-- Nonnegativity of `cavMpcCost spec u` when `P1, P2, P3` are positive semidefinite and `0 ≤ Q`. -/
theorem cavMpcCost_nonneg {n m d N : ℕ} (spec : CavMpcSpec n m d N)
    (hP1 : spec.P1.PosSemidef) (hP2 : spec.P2.PosSemidef) (hP3 : spec.P3.PosSemidef)
    (hQ : ∀ x, 0 ≤ spec.Q x) (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) :
    0 ≤ cavMpcCost spec u := by
  rw [cavMpcCost_def]
  refine add_nonneg (Finset.sum_nonneg fun k _ ↦ ?_) (hQ _)
  exact add_nonneg (add_nonneg (weightedNormSq_nonneg hP1 _) (weightedNormSq_nonneg hP2 _))
    (weightedNormSq_nonneg hP3 _)

/-- Receding-horizon first-step transition admissibility: for any feasible control sequence `u`
with `0 < N`, applying `appliedControl u` transfers `spec.xInit` to `nextHorizonState spec u`
while preserving state bounds, input bounds, TTC safety, and collision-free separation. -/
theorem cavMpc_first_step_admissible {n m d N : ℕ} (spec : CavMpcSpec n m d N)
    {u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)} (hN : 0 < N) (hfeas : IsCavMpcFeasible spec u) :
    InBox spec.xMin spec.xMax (nextHorizonState spec u) ∧
    InBox spec.uMin spec.uMax (appliedControl u) ∧
    (spec.ttcMin ⟨1, Nat.succ_lt_succ hN⟩ : WithTop ℝ) ≤
      timeToCollision spec.pos spec.vel (nextHorizonState spec u)
        (spec.xLead ⟨1, Nat.succ_lt_succ hN⟩) ∧
    (0 < spec.ttcMin ⟨1, Nat.succ_lt_succ hN⟩ →
      spec.vel (spec.xLead ⟨1, Nat.succ_lt_succ hN⟩) < spec.vel (nextHorizonState spec u) →
      spec.pos (nextHorizonState spec u) ≠ spec.pos (spec.xLead ⟨1, Nat.succ_lt_succ hN⟩)) := by
  let k1 : Fin (N + 1) := ⟨1, Nat.succ_lt_succ hN⟩
  have hnext : nextHorizonState spec u = horizonStates spec u k1 :=
    nextHorizonState_eq_horizonStates_one spec u hN
  have httc : (spec.ttcMin k1 : WithTop ℝ) ≤
      timeToCollision spec.pos spec.vel (nextHorizonState spec u) (spec.xLead k1) :=
    hnext ▸ hfeas.1 k1
  exact ⟨hnext ▸ hfeas.2.1 k1, hfeas.2.2 0, httc,
    fun hΓ hvel ↦ pos_ne_of_timeToCollision_ge spec.pos spec.vel hΓ httc hvel⟩

/-- Receding-horizon first-step transition admissibility for an optimal control sequence
`IsCavMpcOptimal spec u`. -/
theorem IsCavMpcOptimal.first_step_admissible {n m d N : ℕ} (spec : CavMpcSpec n m d N)
    {u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)} (hN : 0 < N) (hopt : IsCavMpcOptimal spec u) :
    InBox spec.xMin spec.xMax (nextHorizonState spec u) ∧
    InBox spec.uMin spec.uMax (appliedControl u) ∧
    (spec.ttcMin ⟨1, Nat.succ_lt_succ hN⟩ : WithTop ℝ) ≤
      timeToCollision spec.pos spec.vel (nextHorizonState spec u)
        (spec.xLead ⟨1, Nat.succ_lt_succ hN⟩) ∧
    (0 < spec.ttcMin ⟨1, Nat.succ_lt_succ hN⟩ →
      spec.vel (spec.xLead ⟨1, Nat.succ_lt_succ hN⟩) < spec.vel (nextHorizonState spec u) →
      spec.pos (nextHorizonState spec u) ≠ spec.pos (spec.xLead ⟨1, Nat.succ_lt_succ hN⟩)) :=
  cavMpc_first_step_admissible spec hN hopt.feasible

private lemma horizonStates_affine_of_linear {n m d N : ℕ} (spec : CavMpcSpec n m d N)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hstep : ∀ x u, spec.step x u = WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ u.ofLp))
    (u₁ u₂ : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) {a b : ℝ} (hab : a + b = 1)
    (k : Fin (N + 1)) :
    horizonStates spec (a • u₁ + b • u₂) k =
      a • horizonStates spec u₁ k + b • horizonStates spec u₂ k := by
  induction k using Fin.induction with
  | zero => simp [horizonStates_zero, ← add_smul, hab]
  | succ k ih =>
    rw [horizonStates_succ, horizonStates_succ, horizonStates_succ, ih]
    have hu : (a • u₁ + b • u₂) k.castSucc = a • u₁ k.castSucc + b • u₂ k.castSucc := rfl
    rw [hu, hstep, hstep, hstep]
    ext j
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, PiLp.add_apply, PiLp.smul_apply,
      mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma convexOn_weightedNormSq_affine_sub {U : Type*} [AddCommGroup U] [Module ℝ U]
    {k : ℕ} {P : Matrix (Fin k) (Fin k) ℝ} (hP : P.PosSemidef)
    (L : U → EuclideanSpace ℝ (Fin k))
    (hL : ∀ u₁ u₂ : U, ∀ {a b : ℝ}, a + b = 1 → L (a • u₁ + b • u₂) = a • L u₁ + b • L u₂)
    (c : EuclideanSpace ℝ (Fin k)) : ConvexOn ℝ Set.univ (fun u ↦ weightedNormSq P (L u - c)) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  have hsub : L (a • u₁ + b • u₂) - c = a • (L u₁ - c) + b • (L u₂ - c) := by
    rw [hL u₁ u₂ hab]
    calc (a • L u₁ + b • L u₂) - c = (a • L u₁ + b • L u₂) - (a + b) • c := by rw [hab, one_smul]
      _ = a • (L u₁ - c) + b • (L u₂ - c) := by rw [add_smul, smul_sub, smul_sub]; abel
  dsimp only; rw [hsub]
  exact (convexOn_weightedNormSq hP).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Convexity of `cavMpcCost spec` on `Set.univ` under linear vehicle dynamics `A x + B u`,
positive semidefinite quadratic weights `P1, P2, P3`, and convex terminal cost `Q`. -/
theorem convexOn_cavMpcCost_linear {n m d N : ℕ} (spec : CavMpcSpec n m d N)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hstep : ∀ x u, spec.step x u = WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ u.ofLp))
    (hP1 : spec.P1.PosSemidef) (hP2 : spec.P2.PosSemidef) (hP3 : spec.P3.PosSemidef)
    (hQ : ConvexOn ℝ Set.univ spec.Q) : ConvexOn ℝ Set.univ (cavMpcCost spec) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; rw [cavMpcCost_def, cavMpcCost_def, cavMpcCost_def]
  have haff := horizonStates_affine_of_linear spec A B hstep
  let stage : (Fin (N + 1) → EuclideanSpace ℝ (Fin m)) → Fin (N + 1) → ℝ := fun u k ↦
    weightedNormSq spec.P1 (horizonStates spec u k - spec.xLead k) +
    weightedNormSq spec.P2 (horizonStates spec u k - spec.xRef k) + weightedNormSq spec.P3 (u k)
  have hstage : ∀ k : Fin (N + 1),
      stage (a • u₁ + b • u₂) k ≤ a * stage u₁ k + b * stage u₂ k := fun k ↦ by
    have h1 := (convexOn_weightedNormSq_affine_sub hP1 (fun u ↦ horizonStates spec u k)
      (fun v₁ v₂ _ _ hab' ↦ haff v₁ v₂ hab' k) (spec.xLead k)).2
      (Set.mem_univ u₁) (Set.mem_univ u₂) ha hb hab
    have h2 := (convexOn_weightedNormSq_affine_sub hP2 (fun u ↦ horizonStates spec u k)
      (fun v₁ v₂ _ _ hab' ↦ haff v₁ v₂ hab' k) (spec.xRef k)).2
      (Set.mem_univ u₁) (Set.mem_univ u₂) ha hb hab
    have h3 := (convexOn_weightedNormSq_affine_sub hP3 (fun u ↦ u k)
      (fun _ _ _ _ _ ↦ rfl) 0).2 (Set.mem_univ u₁) (Set.mem_univ u₂) ha hb hab
    simp only [sub_zero, smul_eq_mul] at h1 h2 h3; dsimp only [stage]; linarith
  have hsum : (∑ k : Fin (N + 1), stage (a • u₁ + b • u₂) k) ≤
      a * (∑ k : Fin (N + 1), stage u₁ k) + b * (∑ k : Fin (N + 1), stage u₂ k) := by
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using Finset.sum_le_sum fun k _ ↦ hstage k
  have hterm : spec.Q (horizonStates spec (a • u₁ + b • u₂) (Fin.last N)) ≤
      a * spec.Q (horizonStates spec u₁ (Fin.last N)) +
      b * spec.Q (horizonStates spec u₂ (Fin.last N)) := by
    rw [haff u₁ u₂ hab (Fin.last N)]; exact hQ.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  change (∑ k : Fin (N + 1), stage (a • u₁ + b • u₂) k) +
      spec.Q (horizonStates spec (a • u₁ + b • u₂) (Fin.last N)) ≤
    a * ((∑ k : Fin (N + 1), stage u₁ k) + spec.Q (horizonStates spec u₁ (Fin.last N))) +
    b * ((∑ k : Fin (N + 1), stage u₂ k) + spec.Q (horizonStates spec u₂ (Fin.last N)))
  linarith

end MainTheorems

/-! ### Concrete 2-Vehicle Kinematic Bicycle Witness (`n = 4, m = 2, d = 2`) -/

section Witness

/-- Discretized kinematic bicycle transition map on 4-dimensional vehicle states
`(x, y, ψ, v)` and 2-dimensional control inputs `(a, δ)` with step size `0.2` s. -/
noncomputable def bicycleStep (x : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  let beta := Real.arctan ((1 / 2 : ℝ) * Real.tan (u 1))
  WithLp.toLp 2 ![x 0 + (1 / 5 : ℝ) * x 3 * Real.cos (x 2 + beta),
    x 1 + (1 / 5 : ℝ) * x 3 * Real.sin (x 2 + beta),
    x 2 + (1 / 5 : ℝ) * x 3 * Real.sin beta, x 3 + (1 / 5 : ℝ) * u 0]

/-- Planar position readout `(x, y)` from 4-dimensional vehicle state `(x, y, ψ, v)`. -/
def bicyclePos (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, x 1]

/-- Scalar velocity readout `v` from 4-dimensional vehicle state `(x, y, ψ, v)`. -/
def bicycleVel (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x 3

/-- Concrete 2-vehicle platoon dynamics (`c = 1`, `n = 4`, `m = 2`, `d = 2`). -/
noncomputable def witnessPlatoon : PlatoonDynamics 1 4 2 2 where
  step := fun _ ↦ bicycleStep; pos := bicyclePos; vel := bicycleVel

/-- Lead vehicle state trajectory at horizon steps `k = 0, 1, 2` cruising at `20` m/s. -/
def witnessLeadStates : Fin 3 → EuclideanSpace ℝ (Fin 4) :=
  ![WithLp.toLp 2 ![50, 0, 0, 20], WithLp.toLp 2 ![54, 0, 0, 20], WithLp.toLp 2 ![58, 0, 0, 20]]

/-- Concrete 2-vehicle finite-horizon CAV MPC instance (`n = 4, m = 2, d = 2, N = 2`) with
positive TTC safety threshold `Γ = 2` s and box bounds on `(x, y, ψ, v)` and `(a, δ)`. -/
noncomputable def witnessMpcSpec : CavMpcSpec 4 2 2 2 :=
  witnessPlatoon.toCavMpcSpec 0 2 (WithLp.toLp 2 ![10, 0, 0, 25]) witnessLeadStates
    witnessLeadStates 1 1 1 (fun x ↦ weightedNormSq 1 (x - witnessLeadStates 2)) (fun _ ↦ 2)
    (WithLp.toLp 2 ![0, -5, -1, 0]) (WithLp.toLp 2 ![100, 5, 1, 35])
    (WithLp.toLp 2 ![-6, -1]) (WithLp.toLp 2 ![6, 1])

/-- Constant braking control sequence `(a, δ) = (-5, 0)` over the 2-step horizon. -/
def witnessControl : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![-5, 0]

private lemma bicycleStep_straight {px py v a : ℝ} :
    bicycleStep (WithLp.toLp 2 ![px, py, 0, v]) (WithLp.toLp 2 ![a, 0]) =
      WithLp.toLp 2 ![px + (1 / 5 : ℝ) * v, py, 0, v + (1 / 5 : ℝ) * a] := by simp [bicycleStep]

private lemma witness_horizonStates_eq :
    horizonStates witnessMpcSpec witnessControl 0 = WithLp.toLp 2 ![10, 0, 0, 25] ∧
    horizonStates witnessMpcSpec witnessControl 1 = WithLp.toLp 2 ![15, 0, 0, 24] ∧
    horizonStates witnessMpcSpec witnessControl 2 = WithLp.toLp 2 ![19.8, 0, 0, 23] := by
  have h0 : horizonStates witnessMpcSpec witnessControl 0 = WithLp.toLp 2 ![10, 0, 0, 25] := rfl
  have hctrl : ∀ k : Fin 2, witnessControl k.castSucc = WithLp.toLp 2 ![-5, 0] := fun _ ↦ rfl
  have hstep : ∀ x u, witnessMpcSpec.step x u = bicycleStep x u := fun _ _ ↦ rfl
  have h1 : horizonStates witnessMpcSpec witnessControl 1 = WithLp.toLp 2 ![15, 0, 0, 24] := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, horizonStates_succ, hstep,
      show horizonStates witnessMpcSpec witnessControl (0 : Fin 2).castSucc = _ from h0,
      hctrl 0, bicycleStep_straight]; ext j; fin_cases j <;> norm_num
  have h2 : horizonStates witnessMpcSpec witnessControl 2 = WithLp.toLp 2 ![19.8, 0, 0, 23] := by
    rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, horizonStates_succ, hstep,
      show horizonStates witnessMpcSpec witnessControl (1 : Fin 2).castSucc = _ from h1,
      hctrl 1, bicycleStep_straight]; ext j; fin_cases j <;> norm_num
  exact ⟨h0, h1, h2⟩

private lemma fin3_forall_iff (P : Fin 3 → Prop) : (∀ k : Fin 3, P k) ↔ P 0 ∧ P 1 ∧ P 2 := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]; simp

private lemma witness_ttc_check {xEgo xLead : EuclideanSpace ℝ (Fin 4)}
    (h : 2 * (bicycleVel xEgo - bicycleVel xLead) ≤ |(bicyclePos xEgo - bicyclePos xLead) 0|) :
    ((2 : ℝ) : WithTop ℝ) ≤ timeToCollision bicyclePos bicycleVel xEgo xLead := by
  rw [timeToCollision_ge_coe_iff _ _ _ _ (by norm_num : (0 : ℝ) < 2)]
  exact h.trans (by simpa [Real.norm_eq_abs] using
    PiLp.norm_apply_le (bicyclePos xEgo - bicyclePos xLead) (0 : Fin 2))

/-- Joint satisfiability witness: `witnessControl` is feasible (`IsCavMpcFeasible`) for the
concrete 2-vehicle kinematic bicycle MPC specification `witnessMpcSpec`. -/
theorem platoonMpc_witness_feasible : IsCavMpcFeasible witnessMpcSpec witnessControl := by
  obtain ⟨h0, h1, h2⟩ := witness_horizonStates_eq
  refine ⟨?_, ?_, fun k j ↦ ?_⟩
  · change ∀ k : Fin 3, ((2 : ℝ) : WithTop ℝ) ≤ timeToCollision bicyclePos bicycleVel
      (horizonStates witnessMpcSpec witnessControl k) (witnessLeadStates k)
    rw [fin3_forall_iff, h0, h1, h2]
    refine ⟨witness_ttc_check ?_, witness_ttc_check ?_, witness_ttc_check ?_⟩ <;>
      (simp [bicyclePos, bicycleVel, witnessLeadStates]; norm_num)
  · change ∀ k : Fin 3, InBox witnessMpcSpec.xMin witnessMpcSpec.xMax
      (horizonStates witnessMpcSpec witnessControl k)
    rw [fin3_forall_iff, h0, h1, h2]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;>
      (fin_cases j <;> simp [witnessMpcSpec, PlatoonDynamics.toCavMpcSpec] <;> norm_num)
  · fin_cases j
    · simp [witnessMpcSpec, PlatoonDynamics.toCavMpcSpec, witnessControl]; norm_num
    · simp [witnessMpcSpec, PlatoonDynamics.toCavMpcSpec, witnessControl]

/-- First-step receding-horizon collision-free separation on the concrete 2-vehicle witness. -/
theorem platoonMpc_witness_first_step_collision_free :
    bicyclePos (nextHorizonState witnessMpcSpec witnessControl) ≠
      bicyclePos (witnessLeadStates 1) := by
  have hadm := cavMpc_first_step_admissible witnessMpcSpec (by omega : 0 < 2)
    platoonMpc_witness_feasible
  refine hadm.2.2.2 (by simp [witnessMpcSpec, PlatoonDynamics.toCavMpcSpec]) ?_
  have h1 : horizonStates witnessMpcSpec witnessControl ⟨1, Nat.succ_lt_succ (by omega : 0 < 2)⟩ =
      WithLp.toLp 2 ![15, 0, 0, 24] := witness_horizonStates_eq.2.1
  rw [nextHorizonState_eq_horizonStates_one witnessMpcSpec witnessControl (by omega), h1]
  simp [witnessMpcSpec, PlatoonDynamics.toCavMpcSpec, witnessPlatoon, bicycleVel, witnessLeadStates]
  norm_num

private lemma posSemidef_one {k : ℕ} : (1 : Matrix (Fin k) (Fin k) ℝ).PosSemidef :=
  ⟨Matrix.isHermitian_one, fun x ↦ Finsupp.sum_nonneg fun i _ ↦ Finsupp.sum_nonneg fun j _ ↦ by
    by_cases h : i = j
    · subst h; simp only [Matrix.one_apply_eq, mul_one]; exact mul_self_nonneg _
    · simp only [Matrix.one_apply_ne h, mul_zero, zero_mul, le_rfl]⟩

/-- Nonnegativity of the finite-horizon MPC cost on the concrete 2-vehicle witness. -/
theorem platoonMpc_witness_cost_nonneg : 0 ≤ cavMpcCost witnessMpcSpec witnessControl :=
  cavMpcCost_nonneg witnessMpcSpec posSemidef_one posSemidef_one posSemidef_one
    (fun _ ↦ weightedNormSq_nonneg posSemidef_one _) witnessControl

end Witness

end Papers.arxiv_1908_02879

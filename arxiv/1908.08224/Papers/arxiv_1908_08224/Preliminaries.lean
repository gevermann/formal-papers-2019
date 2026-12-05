module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pallavi U. Shikhare, Kishor D. Kucche, J.
   Vanterler da C. Sousa, "Analysis of Volterra Integrodifferential Equations with Nonlocal and
   Boundary Conditions via Picard Operator", arXiv:1908.08224v1, https://arxiv.org/abs/1908.08224.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Picard Operators and Weighted Bielecki Spaces (`arXiv:1908.08224v1`, Section 2)

Formalizes the Picard operator preliminaries from Section 2 and the weighted Bielecki
Banach space `(C^1([0, T], ℝ), ‖·‖₁)` used in Section 3 of Pallavi U. Shikhare,
Kishor D. Kucche, and J. Vanterler da C. Sousa, *Analysis of Volterra Integrodifferential
Equations with Nonlocal and Boundary Conditions via Picard Operator* (`arXiv:1908.08224v1`).

## Main declarations

- `Papers.arxiv_1908_08224.fixedPointSet`: Fixed-point set `{w | A w = w}` of a self-map.
- `Papers.arxiv_1908_08224.IsPicardOperator`: Picard operator predicate (`Definition 2.1`).
- `Papers.arxiv_1908_08224.isPicardOperator_of_contractingWith`: Every contraction on a
  nonempty complete metric space is a Picard operator.
- `Papers.arxiv_1908_08224.dist_fixedPoint_le_of_contractingWith`: Data-dependence inequality
  for fixed points (`Theorem 2.1`).
- `Papers.arxiv_1908_08224.BieleckiC1`: The space `C^1([0, T], ℝ)` endowed with the weighted
  Bielecki norm `‖w‖₁ = sup_{t ∈ [0, T]} (|w(t)| + |w'(t)|) / exp(γ t)` and its completeness.

## Source correspondence

- `main.tex` (`arXiv:1908.08224v1`):
  - Section 2, Definition 2.1 (`main.tex:96-104`): `fixedPointSet`, `IsPicardOperator`.
  - Section 2, Theorem 2.1 (`main.tex:105-115`):
    `dist_fixedPoint_le_of_contractingWith`.
  - Section 3, weighted norm `‖·‖₁` (`main.tex:269-271`): `BieleckiC1`.
-/

namespace Papers.arxiv_1908_08224

open Filter MeasureTheory Set Topology
open scoped NNReal

public section

/-! ### Picard Operators (Section 2) -/

/-- The fixed-point set `\mathbf{F}_{\mathcal{A}} = \{w \in X : \mathcal{A}(w) = w\}` of a
self-map `A : X → X`. -/
def fixedPointSet {X : Type*} (A : X → X) : Set X :=
  {w : X | A w = w}

@[simp]
theorem mem_fixedPointSet_iff {X : Type*} {A : X → X} {w : X} :
    w ∈ fixedPointSet A ↔ A w = w :=
  Iff.rfl

/-- An operator `A : X → X` on a metric space is a *Picard operator* if there exists `wStar : X`
such that `fixedPointSet A = {wStar}` and the iterates `A^[n] w₀` converge to `wStar` for all
`w₀ : X` (Definition 2.1). -/
def IsPicardOperator {X : Type*} [MetricSpace X] (A : X → X) : Prop :=
  ∃ wStar : X, fixedPointSet A = {wStar} ∧
    ∀ w₀ : X, Tendsto (fun n : ℕ ↦ A^[n] w₀) atTop (nhds wStar)

/-- Every contraction mapping on a nonempty complete metric space is a Picard operator. -/
theorem isPicardOperator_of_contractingWith {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {K : ℝ≥0} {A : X → X} (hA : ContractingWith K A) :
    IsPicardOperator A := by
  refine ⟨hA.fixedPoint A, ?_, fun w₀ ↦ hA.tendsto_iterate_fixedPoint w₀⟩
  ext w
  simp only [mem_fixedPointSet_iff, mem_singleton_iff]
  exact ⟨fun hw ↦ hA.fixedPoint_unique hw, fun hw ↦ hw ▸ hA.fixedPoint_isFixedPt⟩

/-- **Data-dependence inequality for fixed points** (Theorem 2.1):
if `A` is a contraction with constant `α` and fixed point `wA`, `wB` is a fixed point of `B`,
and `dist (A w) (B w) ≤ ρ` for all `w : Y`, then `dist wA wB ≤ ρ / (1 - α)`. -/
theorem dist_fixedPoint_le_of_contractingWith {Y : Type*} [MetricSpace Y] {α : ℝ≥0}
    {A B : Y → Y} (hA : ContractingWith α A) {wA wB : Y} (hwA : A wA = wA) (hwB : B wB = wB)
    {ρ : ℝ} (hAB : ∀ w : Y, dist (A w) (B w) ≤ ρ) :
    dist wA wB ≤ ρ / (1 - (α : ℝ)) := by
  have hLip : dist (A wA) (A wB) ≤ (α : ℝ) * dist wA wB := by
    have hed := hA.2 wA wB
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg α)] at hed
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg α) dist_nonneg)).mp hed
  have h1 : dist wA wB ≤ (α : ℝ) * dist wA wB + ρ := by
    calc
      dist wA wB = dist (A wA) (B wB) := by rw [hwA, hwB]
      _ ≤ dist (A wA) (A wB) + dist (A wB) (B wB) := dist_triangle _ _ _
      _ ≤ (α : ℝ) * dist wA wB + ρ := add_le_add hLip (hAB wB)
  have hα : 0 < 1 - (α : ℝ) := sub_pos.mpr hA.1
  rw [le_div_iff₀ hα]
  linarith

/-! ### Clamping and Weighted Bielecki Space `C^1([0, T], ℝ)` -/

/-- Clamps a real number `s` onto the closed interval `Icc 0 T` when `0 ≤ T`. -/
@[expose] def clampIcc {T : ℝ} (hT : 0 ≤ T) (s : ℝ) : Icc (0 : ℝ) T :=
  ⟨max 0 (min T s), le_max_left 0 _, max_le hT (min_le_left T s)⟩

@[simp]
theorem clampIcc_of_mem {T : ℝ} (hT : 0 ≤ T) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    clampIcc hT s = ⟨s, hs⟩ := by
  ext
  simp [clampIcc, min_eq_right hs.2, max_eq_right hs.1]

theorem continuous_clampIcc {T : ℝ} (hT : 0 ≤ T) : Continuous (clampIcc hT) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_const.max (continuous_const.min continuous_id)

/-- The left endpoint `0` viewed as an element of `Icc (0 : ℝ) T` when `0 ≤ T`. -/
@[expose] def zeroIcc {T : ℝ} (hT : 0 ≤ T) : Icc (0 : ℝ) T :=
  ⟨0, le_rfl, hT⟩

/-- The `ℝ`-linear subspace of `C(Icc 0 T, ℝ) × C(Icc 0 T, ℝ)` consisting of pairs
`(val, derivVal)` satisfying the fundamental theorem of calculus relation
`val t = val 0 + ∫ s in 0..t, derivVal s`. -/
@[expose] noncomputable def c1PairSubmodule (T : ℝ) :
    Submodule ℝ (C(Icc (0 : ℝ) T, ℝ) × C(Icc (0 : ℝ) T, ℝ)) where
  carrier := {p | ∀ (hT : 0 ≤ T) (t : Icc (0 : ℝ) T),
    p.1 t = p.1 (zeroIcc hT) + ∫ s in (0 : ℝ)..t.1, p.2 (clampIcc hT s)}
  zero_mem' _ _ := by simp
  add_mem' {p q} hp hq hT t := by
    have hint1 : IntervalIntegrable (fun s ↦ p.2 (clampIcc hT s)) volume 0 t.1 :=
      (p.2.continuous.comp (continuous_clampIcc hT)).intervalIntegrable 0 t.1
    have hint2 : IntervalIntegrable (fun s ↦ q.2 (clampIcc hT s)) volume 0 t.1 :=
      (q.2.continuous.comp (continuous_clampIcc hT)).intervalIntegrable 0 t.1
    simp only [Prod.fst_add, Prod.snd_add, ContinuousMap.add_apply]
    rw [hp hT t, hq hT t, intervalIntegral.integral_add hint1 hint2]
    ring
  smul_mem' c {p} hp hT t := by
    simp only [Prod.smul_fst, Prod.smul_snd, ContinuousMap.smul_apply, smul_eq_mul]
    rw [hp hT t, intervalIntegral.integral_const_mul]
    ring

/-- Elements of `C^1([0, T], ℝ)` represented as pairs `(val, derivVal)` in `c1PairSubmodule T`,
endowed with the weighted Bielecki norm
`‖u‖₁ = sup_{t ∈ [0, T]} (|u.val t| + |u.derivVal t|) / exp(γ t)`. -/
@[ext]
structure BieleckiC1 (T γ : ℝ) where
  /-- Underlying `C^1` pair `(val, derivVal)` on `Icc 0 T`. -/
  pair : c1PairSubmodule T

/-- Function values on `[0, T]`. -/
@[expose] def BieleckiC1.val {T γ : ℝ} (u : BieleckiC1 T γ) : C(Icc (0 : ℝ) T, ℝ) :=
  u.pair.1.1

/-- First derivative values on `[0, T]`. -/
@[expose] def BieleckiC1.derivVal {T γ : ℝ} (u : BieleckiC1 T γ) : C(Icc (0 : ℝ) T, ℝ) :=
  u.pair.1.2

theorem BieleckiC1.integral_eq {T γ : ℝ} (u : BieleckiC1 T γ) (hT : 0 ≤ T) (t : Icc (0 : ℝ) T) :
    u.val t = u.val (zeroIcc hT) + ∫ s in (0 : ℝ)..t.1, u.derivVal (clampIcc hT s) :=
  u.pair.2 hT t

/-- Constructor for `BieleckiC1 T γ` from `val`, `derivVal`, and their integral compatibility. -/
@[expose] def BieleckiC1.mkOfPair {T γ : ℝ} (val derivVal : C(Icc (0 : ℝ) T, ℝ))
    (h : ∀ (hT : 0 ≤ T) (t : Icc (0 : ℝ) T),
      val t = val (zeroIcc hT) + ∫ s in (0 : ℝ)..t.1, derivVal (clampIcc hT s)) :
    BieleckiC1 T γ :=
  ⟨⟨(val, derivVal), h⟩⟩

@[simp]
theorem BieleckiC1.mkOfPair_val {T γ : ℝ} (val derivVal : C(Icc (0 : ℝ) T, ℝ)) (h) :
    (BieleckiC1.mkOfPair (γ := γ) val derivVal h).val = val :=
  rfl

@[simp]
theorem BieleckiC1.mkOfPair_derivVal {T γ : ℝ} (val derivVal : C(Icc (0 : ℝ) T, ℝ)) (h) :
    (BieleckiC1.mkOfPair (γ := γ) val derivVal h).derivVal = derivVal :=
  rfl

/-- Continuous weighted profile `t ↦ (|u(t)| + |u'(t)|) * exp (-γ t)` on `Icc 0 T`. -/
noncomputable def bieleckiWeightProfile {T γ : ℝ} (u : BieleckiC1 T γ) :
    C(Icc (0 : ℝ) T, ℝ) where
  toFun t := (|u.val t| + |u.derivVal t|) / Real.exp (γ * t.1)
  continuous_toFun :=
    ((u.val.continuous.abs.add u.derivVal.continuous.abs)).div
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val))
      (fun _ ↦ Real.exp_ne_zero _)

/-- Zero element of `BieleckiC1 T γ`. -/
@[expose] noncomputable def BieleckiC1.zero {T γ : ℝ} : BieleckiC1 T γ :=
  ⟨0⟩

/-- Pointwise addition on `BieleckiC1 T γ`. -/
@[expose] noncomputable def BieleckiC1.add {T γ : ℝ} (u v : BieleckiC1 T γ) : BieleckiC1 T γ :=
  ⟨u.pair + v.pair⟩

/-- Pointwise negation on `BieleckiC1 T γ`. -/
@[expose] noncomputable def BieleckiC1.neg {T γ : ℝ} (u : BieleckiC1 T γ) : BieleckiC1 T γ :=
  ⟨-u.pair⟩

/-- Pointwise subtraction on `BieleckiC1 T γ`. -/
@[expose] noncomputable def BieleckiC1.sub {T γ : ℝ} (u v : BieleckiC1 T γ) : BieleckiC1 T γ :=
  ⟨u.pair - v.pair⟩

/-- Real scalar multiplication on `BieleckiC1 T γ`. -/
@[expose] noncomputable def BieleckiC1.smul {T γ : ℝ} (c : ℝ) (u : BieleckiC1 T γ) :
    BieleckiC1 T γ :=
  ⟨c • u.pair⟩

noncomputable instance {T γ : ℝ} : Zero (BieleckiC1 T γ) where
  zero := BieleckiC1.zero

noncomputable instance {T γ : ℝ} : Add (BieleckiC1 T γ) where
  add := BieleckiC1.add

noncomputable instance {T γ : ℝ} : Neg (BieleckiC1 T γ) where
  neg := BieleckiC1.neg

noncomputable instance {T γ : ℝ} : Sub (BieleckiC1 T γ) where
  sub := BieleckiC1.sub

noncomputable instance {T γ : ℝ} : SMul ℝ (BieleckiC1 T γ) where
  smul := BieleckiC1.smul

noncomputable instance {T γ : ℝ} : AddCommGroup (BieleckiC1 T γ) where
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_assoc a b c := congrArg BieleckiC1.mk (add_assoc a.pair b.pair c.pair)
  zero_add a := congrArg BieleckiC1.mk (zero_add a.pair)
  add_zero a := congrArg BieleckiC1.mk (add_zero a.pair)
  neg_add_cancel a := congrArg BieleckiC1.mk (neg_add_cancel a.pair)
  add_comm a b := congrArg BieleckiC1.mk (add_comm a.pair b.pair)
  sub_eq_add_neg a b := congrArg BieleckiC1.mk (sub_eq_add_neg a.pair b.pair)

noncomputable instance {T γ : ℝ} : Module ℝ (BieleckiC1 T γ) where
  one_smul a := congrArg BieleckiC1.mk (one_smul ℝ a.pair)
  mul_smul c d a := congrArg BieleckiC1.mk (mul_smul c d a.pair)
  smul_zero c := congrArg BieleckiC1.mk (smul_zero c)
  smul_add c a b := congrArg BieleckiC1.mk (smul_add c a.pair b.pair)
  add_smul c d a := congrArg BieleckiC1.mk (add_smul c d a.pair)
  zero_smul a := congrArg BieleckiC1.mk (zero_smul ℝ a.pair)

@[simp]
theorem BieleckiC1.zero_val {T γ : ℝ} : (0 : BieleckiC1 T γ).val = 0 := by
  change (BieleckiC1.zero : BieleckiC1 T γ).val = 0
  simp [BieleckiC1.val, BieleckiC1.zero]

@[simp]
theorem BieleckiC1.zero_derivVal {T γ : ℝ} : (0 : BieleckiC1 T γ).derivVal = 0 := by
  change (BieleckiC1.zero : BieleckiC1 T γ).derivVal = 0
  simp [BieleckiC1.derivVal, BieleckiC1.zero]

@[simp]
theorem BieleckiC1.add_val {T γ : ℝ} (u v : BieleckiC1 T γ) : (u + v).val = u.val + v.val := by
  change (BieleckiC1.add u v).val = u.val + v.val
  simp [BieleckiC1.val, BieleckiC1.add]

@[simp]
theorem BieleckiC1.add_derivVal {T γ : ℝ} (u v : BieleckiC1 T γ) :
    (u + v).derivVal = u.derivVal + v.derivVal := by
  change (BieleckiC1.add u v).derivVal = u.derivVal + v.derivVal
  simp [BieleckiC1.derivVal, BieleckiC1.add]

@[simp]
theorem BieleckiC1.neg_val {T γ : ℝ} (u : BieleckiC1 T γ) : (-u).val = -u.val := by
  change (BieleckiC1.neg u).val = -u.val
  simp [BieleckiC1.val, BieleckiC1.neg]

@[simp]
theorem BieleckiC1.neg_derivVal {T γ : ℝ} (u : BieleckiC1 T γ) : (-u).derivVal = -u.derivVal := by
  change (BieleckiC1.neg u).derivVal = -u.derivVal
  simp [BieleckiC1.derivVal, BieleckiC1.neg]

@[simp]
theorem BieleckiC1.sub_val {T γ : ℝ} (u v : BieleckiC1 T γ) : (u - v).val = u.val - v.val := by
  change (BieleckiC1.sub u v).val = u.val - v.val
  simp [BieleckiC1.val, BieleckiC1.sub]

@[simp]
theorem BieleckiC1.sub_derivVal {T γ : ℝ} (u v : BieleckiC1 T γ) :
    (u - v).derivVal = u.derivVal - v.derivVal := by
  change (BieleckiC1.sub u v).derivVal = u.derivVal - v.derivVal
  simp [BieleckiC1.derivVal, BieleckiC1.sub]

@[simp]
theorem BieleckiC1.smul_val {T γ : ℝ} (c : ℝ) (u : BieleckiC1 T γ) :
    (c • u).val = c • u.val := by
  change (BieleckiC1.smul c u).val = c • u.val
  simp [BieleckiC1.val, BieleckiC1.smul]

@[simp]
theorem BieleckiC1.smul_derivVal {T γ : ℝ} (c : ℝ) (u : BieleckiC1 T γ) :
    (c • u).derivVal = c • u.derivVal := by
  change (BieleckiC1.smul c u).derivVal = c • u.derivVal
  simp [BieleckiC1.derivVal, BieleckiC1.smul]

noncomputable instance {T γ : ℝ} : Norm (BieleckiC1 T γ) where
  norm u := ‖bieleckiWeightProfile u‖

theorem bieleckiNormedSpaceCore (T γ : ℝ) :
    NormedSpace.Core ℝ (BieleckiC1 T γ) where
  norm_nonneg u := norm_nonneg (bieleckiWeightProfile u)
  norm_eq_zero_iff u := by
    change ‖bieleckiWeightProfile u‖ = 0 ↔ u = 0
    rw [norm_eq_zero]
    constructor
    · intro h
      ext t
      · have ht := congrFun (congrArg DFunLike.coe h) t
        simp only [bieleckiWeightProfile, ContinuousMap.coe_mk, ContinuousMap.zero_apply,
          div_eq_zero_iff, Real.exp_ne_zero, or_false] at ht
        have hv : |u.val t| ≤ 0 := by linarith [abs_nonneg (u.derivVal t)]
        exact abs_eq_zero.mp (le_antisymm hv (abs_nonneg _))
      · have ht := congrFun (congrArg DFunLike.coe h) t
        simp only [bieleckiWeightProfile, ContinuousMap.coe_mk, ContinuousMap.zero_apply,
          div_eq_zero_iff, Real.exp_ne_zero, or_false] at ht
        have hd : |u.derivVal t| ≤ 0 := by linarith [abs_nonneg (u.val t)]
        exact abs_eq_zero.mp (le_antisymm hd (abs_nonneg _))
    · rintro rfl
      ext t
      simp [bieleckiWeightProfile]
  norm_smul c u := by
    change ‖bieleckiWeightProfile (c • u)‖ = ‖c‖ * ‖bieleckiWeightProfile u‖
    have hprof : bieleckiWeightProfile (c • u) = |c| • bieleckiWeightProfile u := by
      ext t
      simp only [bieleckiWeightProfile, ContinuousMap.coe_mk, BieleckiC1.smul_val,
        BieleckiC1.smul_derivVal, ContinuousMap.smul_apply, smul_eq_mul, abs_mul]
      ring
    rw [hprof, norm_smul, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]
  norm_triangle u v := by
    change ‖bieleckiWeightProfile (u + v)‖ ≤
      ‖bieleckiWeightProfile u‖ + ‖bieleckiWeightProfile v‖
    rw [ContinuousMap.norm_le _ (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    intro t
    have hpt : bieleckiWeightProfile (u + v) t ≤
        bieleckiWeightProfile u t + bieleckiWeightProfile v t := by
      simp only [bieleckiWeightProfile, ContinuousMap.coe_mk, BieleckiC1.add_val,
        BieleckiC1.add_derivVal, ContinuousMap.add_apply]
      have h1 : |u.val t + v.val t| ≤ |u.val t| + |v.val t| := abs_add_le _ _
      have h2 : |u.derivVal t + v.derivVal t| ≤ |u.derivVal t| + |v.derivVal t| :=
        abs_add_le _ _
      have hexp : 0 < Real.exp (γ * t.1) := Real.exp_pos _
      rw [← add_div, div_le_div_iff_of_pos_right hexp]
      linarith
    have hle1 : bieleckiWeightProfile u t ≤ ‖bieleckiWeightProfile u‖ :=
      le_trans (le_abs_self _) (ContinuousMap.norm_coe_le_norm (bieleckiWeightProfile u) t)
    have hle2 : bieleckiWeightProfile v t ≤ ‖bieleckiWeightProfile v‖ :=
      le_trans (le_abs_self _) (ContinuousMap.norm_coe_le_norm (bieleckiWeightProfile v) t)
    have hnonneg : 0 ≤ bieleckiWeightProfile (u + v) t :=
      div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact le_trans hpt (add_le_add hle1 hle2)

noncomputable instance {T γ : ℝ} : NormedAddCommGroup (BieleckiC1 T γ) :=
  NormedAddCommGroup.ofCore (bieleckiNormedSpaceCore T γ)

noncomputable instance {T γ : ℝ} : NormedSpace ℝ (BieleckiC1 T γ) :=
  NormedSpace.ofCore (bieleckiNormedSpaceCore T γ)

/-! ### Pointwise Bounds and Completeness of `BieleckiC1` -/

theorem BieleckiC1.weighted_eval_le_norm {T γ : ℝ} (u : BieleckiC1 T γ) (t : Icc (0 : ℝ) T) :
    (|u.val t| + |u.derivVal t|) / Real.exp (γ * t.1) ≤ ‖u‖ := by
  have h := ContinuousMap.norm_coe_le_norm (bieleckiWeightProfile u) t
  simp only [bieleckiWeightProfile, ContinuousMap.coe_mk, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (Real.exp_nonneg _))] at h
  exact h

theorem BieleckiC1.abs_val_add_abs_derivVal_le {T γ : ℝ} (u : BieleckiC1 T γ) (t : Icc (0 : ℝ) T) :
    |u.val t| + |u.derivVal t| ≤ Real.exp (γ * t.1) * ‖u‖ := by
  have h := u.weighted_eval_le_norm t
  rw [div_le_iff₀ (Real.exp_pos _)] at h
  linarith

theorem BieleckiC1.abs_val_sub_add_abs_derivVal_sub_le {T γ : ℝ} (u v : BieleckiC1 T γ)
    (t : Icc (0 : ℝ) T) :
    |u.val t - v.val t| + |u.derivVal t - v.derivVal t| ≤ Real.exp (γ * t.1) * ‖u - v‖ :=
  (u - v).abs_val_add_abs_derivVal_le t

theorem BieleckiC1.norm_le_of_forall {T γ C : ℝ} (hC : 0 ≤ C) (u : BieleckiC1 T γ)
    (h : ∀ t : Icc (0 : ℝ) T, (|u.val t| + |u.derivVal t|) / Real.exp (γ * t.1) ≤ C) :
    ‖u‖ ≤ C := by
  change ‖bieleckiWeightProfile u‖ ≤ C
  rw [ContinuousMap.norm_le _ hC]
  intro t
  simp only [bieleckiWeightProfile, ContinuousMap.coe_mk, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (Real.exp_nonneg _))]
  exact h t

theorem BieleckiC1.val_norm_le {T γ : ℝ} (hγ : 0 ≤ γ) (u : BieleckiC1 T γ) :
    ‖u.val‖ ≤ Real.exp (γ * T) * ‖u‖ := by
  rw [ContinuousMap.norm_le _ (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
  intro t
  rw [Real.norm_eq_abs]
  have h1 : |u.val t| ≤ Real.exp (γ * t.1) * ‖u‖ := by
    linarith [u.abs_val_add_abs_derivVal_le t, abs_nonneg (u.derivVal t)]
  have hexp : Real.exp (γ * t.1) ≤ Real.exp (γ * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 hγ)
  exact le_trans h1 (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))

theorem BieleckiC1.derivVal_norm_le {T γ : ℝ} (hγ : 0 ≤ γ) (u : BieleckiC1 T γ) :
    ‖u.derivVal‖ ≤ Real.exp (γ * T) * ‖u‖ := by
  rw [ContinuousMap.norm_le _ (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
  intro t
  rw [Real.norm_eq_abs]
  have h1 : |u.derivVal t| ≤ Real.exp (γ * t.1) * ‖u‖ := by
    linarith [u.abs_val_add_abs_derivVal_le t, abs_nonneg (u.val t)]
  have hexp : Real.exp (γ * t.1) ≤ Real.exp (γ * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 hγ)
  exact le_trans h1 (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))

theorem BieleckiC1.norm_le_two_mul_sup {T γ : ℝ} (hγ : 0 ≤ γ) (u : BieleckiC1 T γ) :
    ‖u‖ ≤ ‖u.val‖ + ‖u.derivVal‖ := by
  refine BieleckiC1.norm_le_of_forall (add_nonneg (norm_nonneg _) (norm_nonneg _)) u fun t ↦ ?_
  have hexp : 1 ≤ Real.exp (γ * t.1) :=
    Real.one_le_exp (mul_nonneg hγ t.2.1)
  have hnum : |u.val t| + |u.derivVal t| ≤ ‖u.val‖ + ‖u.derivVal‖ :=
    add_le_add (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm u.val t)
      (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm u.derivVal t)
  calc
    (|u.val t| + |u.derivVal t|) / Real.exp (γ * t.1)
        ≤ (|u.val t| + |u.derivVal t|) / 1 :=
          div_le_div_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _)) zero_lt_one hexp
    _ = |u.val t| + |u.derivVal t| := div_one _
    _ ≤ ‖u.val‖ + ‖u.derivVal‖ := hnum

/-- Completeness of `BieleckiC1 T γ` when `0 < γ`. -/
theorem completeSpace_bieleckiC1 {T γ : ℝ} (hγ : 0 < γ) :
    CompleteSpace (BieleckiC1 T γ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hCauchyVal : CauchySeq (fun n ↦ (u n).val) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε / Real.exp (γ * T)) (div_pos hε (Real.exp_pos _))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hmn : ‖u m - u n‖ < ε / Real.exp (γ * T) := by
      simpa [dist_eq_norm] using hN m hm n hn
    calc
      ‖(u m).val - (u n).val‖ = ‖(u m - u n).val‖ := rfl
      _ ≤ Real.exp (γ * T) * ‖u m - u n‖ := BieleckiC1.val_norm_le hγ.le _
      _ < Real.exp (γ * T) * (ε / Real.exp (γ * T)) :=
          mul_lt_mul_of_pos_left hmn (Real.exp_pos _)
      _ = ε := mul_div_cancel₀ _ (Real.exp_ne_zero _)
  have hCauchyDeriv : CauchySeq (fun n ↦ (u n).derivVal) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε / Real.exp (γ * T)) (div_pos hε (Real.exp_pos _))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hmn : ‖u m - u n‖ < ε / Real.exp (γ * T) := by
      simpa [dist_eq_norm] using hN m hm n hn
    calc
      ‖(u m).derivVal - (u n).derivVal‖ = ‖(u m - u n).derivVal‖ := rfl
      _ ≤ Real.exp (γ * T) * ‖u m - u n‖ := BieleckiC1.derivVal_norm_le hγ.le _
      _ < Real.exp (γ * T) * (ε / Real.exp (γ * T)) :=
          mul_lt_mul_of_pos_left hmn (Real.exp_pos _)
      _ = ε := mul_div_cancel₀ _ (Real.exp_ne_zero _)
  obtain ⟨vLim, hvLim⟩ := cauchySeq_tendsto_of_complete hCauchyVal
  obtain ⟨dLim, hdLim⟩ := cauchySeq_tendsto_of_complete hCauchyDeriv
  have hintLim : ∀ (hT0 : 0 ≤ T) (t : Icc (0 : ℝ) T),
      vLim t = vLim (zeroIcc hT0) + ∫ s in (0 : ℝ)..t.1, dLim (clampIcc hT0 s) := by
    intro hT0 t
    have hLHS : Tendsto (fun n ↦ (u n).val t) atTop (nhds (vLim t)) :=
      (continuous_eval_const t).continuousAt.tendsto.comp hvLim
    have h0 : Tendsto (fun n ↦ (u n).val (zeroIcc hT0)) atTop (nhds (vLim (zeroIcc hT0))) :=
      (continuous_eval_const (zeroIcc hT0)).continuousAt.tendsto.comp hvLim
    have hInt : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t.1, (u n).derivVal (clampIcc hT0 s)) atTop
        (nhds (∫ s in (0 : ℝ)..t.1, dLim (clampIcc hT0 s))) := by
      rw [Metric.tendsto_atTop] at hdLim ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hdLim (ε / (t.1 + 1)) (div_pos hε (by linarith [t.2.1]))
      refine ⟨N, fun n hn ↦ ?_⟩
      have hsub : (∫ s in (0 : ℝ)..t.1, (u n).derivVal (clampIcc hT0 s)) -
          (∫ s in (0 : ℝ)..t.1, dLim (clampIcc hT0 s)) =
          ∫ s in (0 : ℝ)..t.1, ((u n).derivVal (clampIcc hT0 s) - dLim (clampIcc hT0 s)) :=
        (intervalIntegral.integral_sub
          (((u n).derivVal.continuous.comp (continuous_clampIcc hT0)).intervalIntegrable 0 t.1)
          ((dLim.continuous.comp (continuous_clampIcc hT0)).intervalIntegrable 0 t.1)).symm
      rw [Real.dist_eq, hsub]
      have hbound : ‖∫ s in (0 : ℝ)..t.1,
          ((u n).derivVal (clampIcc hT0 s) - dLim (clampIcc hT0 s))‖ ≤
          ‖(u n).derivVal - dLim‖ * |t.1 - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ ?_
        rw [Real.norm_eq_abs]
        exact ContinuousMap.norm_coe_le_norm ((u n).derivVal - dLim) (clampIcc hT0 s)
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.2.1] at hbound
      have hdlt : ‖(u n).derivVal - dLim‖ < ε / (t.1 + 1) := by
        simpa [dist_eq_norm] using hN n hn
      calc
        |∫ s in (0 : ℝ)..t.1, ((u n).derivVal (clampIcc hT0 s) - dLim (clampIcc hT0 s))|
            ≤ ‖(u n).derivVal - dLim‖ * t.1 := hbound
        _ ≤ (ε / (t.1 + 1)) * t.1 :=
            mul_le_mul_of_nonneg_right hdlt.le t.2.1
        _ < (ε / (t.1 + 1)) * (t.1 + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by linarith [t.2.1]))
        _ = ε := div_mul_cancel₀ _ (by linarith [t.2.1])
    have hRHS := h0.add hInt
    have heq : (fun n ↦ (u n).val t) =
        (fun n ↦ (u n).val (zeroIcc hT0) +
          ∫ s in (0 : ℝ)..t.1, (u n).derivVal (clampIcc hT0 s)) := by
      ext n
      exact (u n).integral_eq hT0 t
    rw [heq] at hLHS
    exact tendsto_nhds_unique hLHS hRHS
  let uLim : BieleckiC1 T γ := BieleckiC1.mkOfPair vLim dLim hintLim
  refine ⟨uLim, ?_⟩
  rw [Metric.tendsto_atTop] at hvLim hdLim ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hvLim (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hdLim (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have h1 : ‖(u n).val - vLim‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₁ n (le_of_max_le_left hn)
  have h2 : ‖(u n).derivVal - dLim‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₂ n (le_of_max_le_right hn)
  calc
    ‖u n - uLim‖ ≤ ‖(u n - uLim).val‖ + ‖(u n - uLim).derivVal‖ :=
      BieleckiC1.norm_le_two_mul_sup hγ.le _
    _ = ‖(u n).val - vLim‖ + ‖(u n).derivVal - dLim‖ := rfl
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Canonical global `C^1` extension of `u : BieleckiC1 T γ` to `ℝ → ℝ`, agreeing with `u.val`
and `u.derivVal` on `Icc 0 T`. -/
@[expose] noncomputable def BieleckiC1.toFun {T γ : ℝ} (hT : 0 ≤ T) (u : BieleckiC1 T γ) (t : ℝ) :
    ℝ :=
  u.val (zeroIcc hT) + ∫ s in (0 : ℝ)..t, u.derivVal (clampIcc hT s)

theorem BieleckiC1.toFun_eq_val {T γ : ℝ} (hT : 0 ≤ T) (u : BieleckiC1 T γ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) :
    u.toFun hT t = u.val ⟨t, ht⟩ :=
  (u.integral_eq hT ⟨t, ht⟩).symm

theorem BieleckiC1.hasDerivAt_toFun {T γ : ℝ} (hT : 0 ≤ T) (u : BieleckiC1 T γ) (t : ℝ) :
    HasDerivAt (u.toFun hT) (u.derivVal (clampIcc hT t)) t := by
  have hcont : Continuous (fun s : ℝ ↦ u.derivVal (clampIcc hT s)) :=
    u.derivVal.continuous.comp (continuous_clampIcc hT)
  have h1 := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter volume (nhds t))
    hcont.continuousAt
  exact h1.const_add (u.val (zeroIcc hT))

theorem BieleckiC1.contDiff_toFun {T γ : ℝ} (hT : 0 ≤ T) (u : BieleckiC1 T γ) :
    ContDiff ℝ 1 (u.toFun hT) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (u.hasDerivAt_toFun hT t).differentiableAt, ?_⟩
  have hderiv : deriv (u.toFun hT) = fun t ↦ u.derivVal (clampIcc hT t) := by
    ext t
    exact (u.hasDerivAt_toFun hT t).deriv
  rw [hderiv]
  exact u.derivVal.continuous.comp (continuous_clampIcc hT)

theorem BieleckiC1.derivWithin_toFun {T γ : ℝ} (hT : 0 < T) (u : BieleckiC1 T γ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) :
    derivWithin (u.toFun hT.le) (Icc (0 : ℝ) T) t = u.derivVal ⟨t, ht⟩ := by
  rw [(u.hasDerivAt_toFun hT.le t).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hT t ht), clampIcc_of_mem hT.le ht]

end

end Papers.arxiv_1908_08224

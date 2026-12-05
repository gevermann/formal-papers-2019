module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Uniform Supremum Norms, Restricted-Zero Polynomial Classes, and Reverse Markov Foundations

Foundational definitions, structural APIs, mean-value lower bounds, and classical background
inequalities for Tamás Erdélyi, *Turán-type reverse Markov inequalities for polynomials with
restricted zeros* (`arXiv:1909.10118v1`), formalized under standard Lean axioms inside
`namespace Papers.arxiv_1909_10118`.

## Main declarations

* `esupNorm`, `supNorm`, `supNorm_nonneg`, `supNorm_image`, `norm_le_supNorm_of_continuousOn`,
  `supNorm_le_iff_of_continuousOn`, `exists_mem_norm_eq_supNorm`, `esupNorm_eq_ofReal_supNorm`,
  `supNorm_eq_toReal_esupNorm`, `supNorm_add_le`, `supNorm_mono`.
* `closedUpperHalfUnitDisk`, `isClosed_closedUpperHalfUnitDisk`,
  `isCompact_closedUpperHalfUnitDisk`, `convex_closedUpperHalfUnitDisk`,
  `ofReal_mem_closedUpperHalfUnitDisk_iff`.
* `mem_degreeLE_nat_iff_natDegree_le`, `supNorm_eval_map_ofReal`,
  `restrictedUpperHalfDiskComplex`, `mem_restrictedUpperHalfDiskComplex_iff_exists_mul`,
  `exists_mul_of_mem_restrictedUpperHalfDiskComplex`,
  `mem_restrictedUpperHalfDiskComplex_zero_iff_of_ne_zero`,
  `restrictedUpperHalfDiskComplex_subset_of_le_of_sub_le`, `restrictedUpperHalfDiskReal`,
  `incompleteRealPolys`, `mem_incompleteRealPolys_iff_exists_mul`,
  `derivative_mem_X_pow_mul_of_mem_incompleteRealPolys`.
* `intervalDerivVariation`, `intervalDerivVariation_eval_real`,
  `intervalDerivVariation_eval_real_pos`, `abs_eval_sub_le_intervalDerivVariation`,
  `abs_eval_one_le_intervalDerivVariation`.
* `half_supNorm_le_norm_of_derivWithin_le`, `half_supNorm_Icc_le_norm_eval`,
  `half_supNorm_Icc_le_supNorm_derivative_of_eval_eq_zero`,
  `supNorm_closedBall_eval_eq_supNorm_sphere`, `malik_closedBall_supNorm_le`,
  `turan_closedBall_supNorm_le`, `turan_Icc_supNorm_le_real`, `turan_Icc_supNorm_le`.

## Source correspondence

* Abstract & Section 1 (`\|f\|_A`, `D^+`, `\mathcal{P}_n`, `\mathcal{P}_n^c`, `\mathcal{F}_{n,k}^c`,
  `\mathcal{F}_{n,k}`, `\mathcal{P}_{m,k}`, `V_a^b(f)`): `esupNorm`, `supNorm`,
  `closedUpperHalfUnitDisk`, `restrictedUpperHalfDiskComplex`, `restrictedUpperHalfDiskReal`,
  `incompleteRealPolys`, `intervalDerivVariation`.
* Section 1 (`(1.1)`, `(1.2)`, Malik): `turan_Icc_supNorm_le`, `turan_closedBall_supNorm_le`,
  `malik_closedBall_supNorm_le`.
* Section 3 (Lemma 3.3 & `(3.1)`): `half_supNorm_le_norm_of_derivWithin_le`,
  `half_supNorm_Icc_le_norm_eval`.
* Section 4 (`(4.15)`): `half_supNorm_Icc_le_supNorm_derivative_of_eval_eq_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_1909_10118

open scoped ENNReal NNReal Polynomial Topology
open MeasureTheory

/-! ### Extended and Real Uniform Supremum Norms on Sets -/

section SupNorm

open Set

section Basic

variable {α β E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- The extended uniform supremum norm $\sup_{z \in A} \|f(z)\| \in [0, \infty]$ of `f : α → E` on
`A : Set α`. -/
@[expose]
def esupNorm (A : Set α) (f : α → E) : ℝ≥0∞ := ⨆ z ∈ A, (‖f z‖₊ : ℝ≥0∞)

/-- Unfolding equation for `Set.esupNorm`. -/
theorem esupNorm_def (A : Set α) (f : α → E) : esupNorm A f = ⨆ z ∈ A, (‖f z‖₊ : ℝ≥0∞) := rfl

/-- The real uniform supremum norm $\sup_{z \in A} \|f(z)\| \in \mathbb{R}$ of `f : α → E` on
`A : Set α`, defined as `sSup ((fun z ↦ ‖f z‖) '' A)`. -/
@[expose]
def supNorm (A : Set α) (f : α → E) : ℝ := sSup ((fun z ↦ ‖f z‖) '' A)

/-- Unfolding equation for `Set.supNorm`. -/
theorem supNorm_def (A : Set α) (f : α → E) : supNorm A f = sSup ((fun z ↦ ‖f z‖) '' A) := rfl

@[simp, grind =] theorem esupNorm_empty (f : α → E) : esupNorm (∅ : Set α) f = 0 := by
  simp [esupNorm_def]

@[simp, grind =] theorem supNorm_empty (f : α → E) : supNorm (∅ : Set α) f = 0 := by
  simp [supNorm_def]

@[simp, grind =] theorem esupNorm_singleton (a : α) (f : α → E) :
    esupNorm ({a} : Set α) f = (‖f a‖₊ : ℝ≥0∞) := by simp [esupNorm_def]

@[simp, grind =] theorem supNorm_singleton (a : α) (f : α → E) :
    supNorm ({a} : Set α) f = ‖f a‖ := by simp [supNorm_def]

@[simp, grind =] theorem esupNorm_zero (A : Set α) : esupNorm A (0 : α → E) = 0 := by
  simp [esupNorm_def]

@[simp, grind =] theorem supNorm_zero (A : Set α) : supNorm A (0 : α → E) = 0 := by
  rcases A.eq_empty_or_nonempty with rfl | hA <;> simp [supNorm_def, *]

@[simp] theorem esupNorm_const_zero (A : Set α) : esupNorm A (fun _ ↦ (0 : E)) = 0 :=
  esupNorm_zero A

@[simp] theorem supNorm_const_zero (A : Set α) : supNorm A (fun _ ↦ (0 : E)) = 0 :=
  supNorm_zero A

@[simp, grind =] theorem esupNorm_neg (A : Set α) (f : α → E) :
    esupNorm A (-f) = esupNorm A f := by simp [esupNorm_def]

@[simp, grind =] theorem supNorm_neg (A : Set α) (f : α → E) :
    supNorm A (-f) = supNorm A f := by simp [supNorm_def]

@[simp] theorem esupNorm_norm (A : Set α) (f : α → E) :
    esupNorm A (fun z ↦ ‖f z‖) = esupNorm A f := by simp [esupNorm_def]

@[simp] theorem supNorm_norm (A : Set α) (f : α → E) :
    supNorm A (fun z ↦ ‖f z‖) = supNorm A f := by simp [supNorm_def]

/-- On a nonempty set `A`, `A.esupNorm` of a constant map `fun _ ↦ c` equals `‖c‖₊`. -/
theorem esupNorm_const {A : Set α} (hA : A.Nonempty) (c : E) :
    esupNorm A (fun _ ↦ c) = (‖c‖₊ : ℝ≥0∞) := by
  rcases hA with ⟨z₀, hz₀⟩
  exact le_antisymm (iSup₂_le fun _ _ ↦ le_rfl) (le_iSup₂_of_le z₀ hz₀ le_rfl)

/-- On a nonempty set `A`, `A.supNorm` of a constant map `fun _ ↦ c` equals `‖c‖`. -/
theorem supNorm_const {A : Set α} (hA : A.Nonempty) (c : E) :
    supNorm A (fun _ ↦ c) = ‖c‖ := by simp [supNorm_def, hA]

/-- Pointwise bound `(‖f z‖₊ : ℝ≥0∞) ≤ A.esupNorm f` for `z ∈ A`. -/
theorem le_esupNorm {A : Set α} {f : α → E} {z : α} (hz : z ∈ A) :
    (‖f z‖₊ : ℝ≥0∞) ≤ esupNorm A f := le_iSup₂_of_le z hz le_rfl

@[simp, grind =] theorem esupNorm_le_iff {A : Set α} {f : α → E} {M : ℝ≥0∞} :
    esupNorm A f ≤ M ↔ ∀ z ∈ A, (‖f z‖₊ : ℝ≥0∞) ≤ M := iSup₂_le_iff

/-- Monotonicity of `Set.esupNorm` with respect to set inclusion. -/
theorem esupNorm_mono {A B : Set α} (hAB : A ⊆ B) (f : α → E) :
    esupNorm A f ≤ esupNorm B f := iSup₂_le fun _ hz ↦ le_esupNorm (hAB hz)

/-- Subadditivity of `Set.esupNorm` on any set `A`. -/
theorem esupNorm_add_le (A : Set α) (f g : α → E) :
    esupNorm A (f + g) ≤ esupNorm A f + esupNorm A g :=
  esupNorm_le_iff.mpr fun z hz ↦
    (ENNReal.coe_le_coe.mpr (nnNorm_add_le (f z) (g z))).trans
      (add_le_add (le_esupNorm hz) (le_esupNorm hz))

@[simp] theorem esupNorm_image (s : Set α) (g : α → β) (f : β → E) :
    esupNorm (g '' s) f = esupNorm s (fun x ↦ f (g x)) := by
  refine le_antisymm (esupNorm_le_iff.mpr ?_)
    (esupNorm_le_iff.mpr fun x hx ↦ le_esupNorm (f := f) ⟨x, hx, rfl⟩)
  rintro _ ⟨x, hx, rfl⟩
  exact le_esupNorm (f := fun x ↦ f (g x)) hx

@[simp] theorem supNorm_image (s : Set α) (g : α → β) (f : β → E) :
    supNorm (g '' s) f = supNorm s (fun x ↦ f (g x)) := by
  simp [supNorm_def, Set.image_image]

/-- Congruence of `Set.esupNorm` under pointwise norm equality on `A`. -/
theorem esupNorm_congr {A : Set α} {f : α → E} {g : α → F}
    (h : ∀ z ∈ A, ‖f z‖ = ‖g z‖) : esupNorm A f = esupNorm A g := by
  simp only [esupNorm_def]
  exact iSup_congr fun z ↦ iSup_congr fun hz ↦ congrArg ENNReal.ofNNReal (Subtype.ext (h z hz))

/-- Congruence of `Set.supNorm` under pointwise norm equality on `A`. -/
theorem supNorm_congr {A : Set α} {f : α → E} {g : α → F}
    (h : ∀ z ∈ A, ‖f z‖ = ‖g z‖) : supNorm A f = supNorm A g :=
  congrArg sSup (Set.image_congr h)

/-- Unconditional nonnegativity of `Set.supNorm`: `0 ≤ A.supNorm f` for every set `A` and every
map `f : α → E`. -/
theorem supNorm_nonneg (A : Set α) (f : α → E) : 0 ≤ supNorm A f :=
  Real.sSup_nonneg fun _ ⟨z, _, h⟩ ↦ h ▸ norm_nonneg (f z)

/-- Upper bound on `Set.supNorm` from a nonnegative pointwise norm bound on `A`. -/
theorem supNorm_le_of_forall_norm_le {A : Set α} {f : α → E} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z ∈ A, ‖f z‖ ≤ M) : supNorm A f ≤ M :=
  Real.sSup_le (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hM

/-- Upper bound on `Set.supNorm` on a nonempty set `A` from a pointwise norm bound. -/
theorem supNorm_le_of_forall_norm_le_of_nonempty {A : Set α} (hA : A.Nonempty) {f : α → E} {M : ℝ}
    (h : ∀ z ∈ A, ‖f z‖ ≤ M) : supNorm A f ≤ M :=
  csSup_le (hA.image _) (by rintro _ ⟨z, hz, rfl⟩; exact h z hz)

end Basic

section ScalarMul

variable {α 𝕜 E : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
  [NormSMulClass 𝕜 E]

@[simp, grind =] theorem esupNorm_smul (A : Set α) (c : 𝕜) (f : α → E) :
    esupNorm A (c • f) = (‖c‖₊ : ℝ≥0∞) * esupNorm A f := by
  simp only [esupNorm_def, Pi.smul_apply, nnNorm_smul, ENNReal.coe_mul, ENNReal.mul_iSup]

@[simp, grind =] theorem supNorm_smul (A : Set α) (c : 𝕜) (f : α → E) :
    supNorm A (c • f) = ‖c‖ * supNorm A f := by
  have h_img : (fun z ↦ ‖(c • f) z‖) '' A = (‖c‖ * ·) '' ((fun z ↦ ‖f z‖) '' A) := by
    ext y; simp [norm_smul]
  rw [supNorm_def, supNorm_def, h_img]
  exact Real.sSup_smul_of_nonneg (norm_nonneg c) _

end ScalarMul

section ConstMul

variable {α R : Type*} [SeminormedRing R] [NormMulClass R]

@[simp] theorem supNorm_const_mul (A : Set α) (c : R) (f : α → R) :
    supNorm A (fun z ↦ c * f z) = ‖c‖ * supNorm A f := by
  have h_img : (fun z ↦ ‖c * f z‖) '' A = (‖c‖ * ·) '' ((fun z ↦ ‖f z‖) '' A) := by
    ext y; simp [norm_mul]
  rw [supNorm_def, supNorm_def, h_img]
  exact Real.sSup_smul_of_nonneg (norm_nonneg c) _

end ConstMul

section Compact

variable {α E : Type*} [TopologicalSpace α] [SeminormedAddCommGroup E]

/-- On a compact set `A`, the norm image of a map continuous on `A` is bounded above. -/
theorem bddAbove_norm_image_of_continuousOn {A : Set α} (hK : IsCompact A) {f : α → E}
    (hf : ContinuousOn f A) : BddAbove ((fun z ↦ ‖f z‖) '' A) :=
  (hK.image_of_continuousOn hf.norm).bddAbove

/-- Pointwise bound `‖f z‖ ≤ A.supNorm f` for `z ∈ A` when `f` is continuous on compact `A`. -/
theorem norm_le_supNorm_of_continuousOn {A : Set α} {f : α → E} (hf : ContinuousOn f A)
    (hK : IsCompact A) {z : α} (hz : z ∈ A) : ‖f z‖ ≤ supNorm A f :=
  le_csSup (bddAbove_norm_image_of_continuousOn hK hf) ⟨z, hz, rfl⟩

/-- Characterization `A.supNorm f ≤ M ↔ ∀ z ∈ A, ‖f z‖ ≤ M` for `0 ≤ M` and `f` continuous on a
compact set `A`. -/
theorem supNorm_le_iff_of_continuousOn {A : Set α} (hK : IsCompact A) {f : α → E}
    (hf : ContinuousOn f A) {M : ℝ} (hM : 0 ≤ M) :
    supNorm A f ≤ M ↔ ∀ z ∈ A, ‖f z‖ ≤ M :=
  ⟨fun hle _ hz ↦ (norm_le_supNorm_of_continuousOn hf hK hz).trans hle,
    supNorm_le_of_forall_norm_le hM⟩

/-- Characterization `A.supNorm f ≤ M ↔ ∀ z ∈ A, ‖f z‖ ≤ M` on a nonempty compact set `A` for any
`M : ℝ`. -/
theorem supNorm_le_iff_of_continuousOn_of_nonempty {A : Set α} (hA : A.Nonempty) (hK : IsCompact A)
    {f : α → E} (hf : ContinuousOn f A) {M : ℝ} :
    supNorm A f ≤ M ↔ ∀ z ∈ A, ‖f z‖ ≤ M :=
  ⟨fun hle _ hz ↦ (norm_le_supNorm_of_continuousOn hf hK hz).trans hle,
    supNorm_le_of_forall_norm_le_of_nonempty hA⟩

/-- On a nonempty compact set `A`, a map `f` continuous on `A` attains `A.supNorm f` on `A`. -/
theorem exists_mem_norm_eq_supNorm {A : Set α} (hA : A.Nonempty) (hK : IsCompact A) {f : α → E}
    (hf : ContinuousOn f A) : ∃ z ∈ A, ‖f z‖ = supNorm A f := by
  obtain ⟨z, hz, hmax⟩ := (hK.image_of_continuousOn hf.norm).sSup_mem (hA.image _)
  exact ⟨z, hz, hmax⟩

/-- For `f` continuous on a compact set `A`, `A.esupNorm f = ENNReal.ofReal (A.supNorm f)`. -/
theorem esupNorm_eq_ofReal_supNorm {A : Set α} (hK : IsCompact A) {f : α → E}
    (hf : ContinuousOn f A) : esupNorm A f = ENNReal.ofReal (supNorm A f) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · refine le_antisymm (esupNorm_le_iff.mpr fun z hz ↦ ?_) ?_
    · rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      exact ENNReal.ofReal_le_ofReal (norm_le_supNorm_of_continuousOn hf hK hz)
    · obtain ⟨z₀, hz₀, heq⟩ := exists_mem_norm_eq_supNorm hA hK hf
      rw [← heq, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
      exact le_esupNorm hz₀

/-- For `f` continuous on a compact set `A`, `A.supNorm f = (A.esupNorm f).toReal`. -/
theorem supNorm_eq_toReal_esupNorm {A : Set α} (hK : IsCompact A) {f : α → E}
    (hf : ContinuousOn f A) : supNorm A f = (esupNorm A f).toReal := by
  rw [esupNorm_eq_ofReal_supNorm hK hf, ENNReal.toReal_ofReal (supNorm_nonneg A f)]

/-- Triangle inequality for `Set.supNorm` on a compact set `A`. -/
theorem supNorm_add_le {A : Set α} (hK : IsCompact A) {f g : α → E}
    (hf : ContinuousOn f A) (hg : ContinuousOn g A) :
    supNorm A (f + g) ≤ supNorm A f + supNorm A g :=
  supNorm_le_of_forall_norm_le (add_nonneg (supNorm_nonneg A f) (supNorm_nonneg A g))
    fun z hz ↦ (norm_add_le (f z) (g z)).trans
      (add_le_add (norm_le_supNorm_of_continuousOn hf hK hz)
        (norm_le_supNorm_of_continuousOn hg hK hz))

/-- Monotonicity of `Set.supNorm` under `A ⊆ B` when `B` is compact and `f` is continuous on `B`. -/
theorem supNorm_mono {A B : Set α} (hAB : A ⊆ B) (hB : IsCompact B) {f : α → E}
    (hf : ContinuousOn f B) : supNorm A f ≤ supNorm B f :=
  supNorm_le_of_forall_norm_le (supNorm_nonneg B f) fun _ hz ↦
    norm_le_supNorm_of_continuousOn hf hB (hAB hz)

end Compact

end SupNorm

/-! ### Closed Upper Unit Half-Disk in the Complex Plane -/

section ClosedUpperHalfUnitDisk

open Complex

/-- The closed upper unit half-disk $D^+ = \{z \in \mathbb{C} : \|z\| \le 1 \text{ and }
0 \le \mathrm{Im}(z)\}$. -/
@[expose]
def closedUpperHalfUnitDisk : Set ℂ := {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ z.im}

/-- Unfolding equation for `Complex.closedUpperHalfUnitDisk`. -/
theorem closedUpperHalfUnitDisk_def :
    closedUpperHalfUnitDisk = {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ z.im} := rfl

@[simp, grind =] theorem mem_closedUpperHalfUnitDisk {z : ℂ} :
    z ∈ closedUpperHalfUnitDisk ↔ ‖z‖ ≤ 1 ∧ 0 ≤ z.im := Iff.rfl

/-- Inclusion of `Complex.closedUpperHalfUnitDisk` into `Metric.closedBall (0 : ℂ) 1`. -/
theorem closedUpperHalfUnitDisk_subset_closedBall :
    closedUpperHalfUnitDisk ⊆ Metric.closedBall (0 : ℂ) 1 :=
  fun _ hz ↦ mem_closedBall_zero_iff.mpr hz.1

/-- The closed upper unit half-disk is a closed subset of `ℂ`. -/
theorem isClosed_closedUpperHalfUnitDisk : IsClosed closedUpperHalfUnitDisk :=
  (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le continuous_const continuous_im)

/-- The closed upper unit half-disk is a compact subset of `ℂ`. -/
theorem isCompact_closedUpperHalfUnitDisk : IsCompact closedUpperHalfUnitDisk :=
  (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closedUpperHalfUnitDisk
    closedUpperHalfUnitDisk_subset_closedBall

/-- The closed upper unit half-disk is convex over `ℝ`. -/
theorem convex_closedUpperHalfUnitDisk : Convex ℝ closedUpperHalfUnitDisk := by
  intro x hx y hy a b ha hb hab
  refine ⟨mem_closedBall_zero_iff.mp <|
    convex_closedBall (0 : ℂ) 1 (closedUpperHalfUnitDisk_subset_closedBall hx)
      (closedUpperHalfUnitDisk_subset_closedBall hy) ha hb hab, ?_⟩
  simp only [add_im, real_smul, ofReal_re, mul_im, ofReal_im, zero_mul, add_zero]
  exact add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)

/-- The origin `0 : ℂ` belongs to `Complex.closedUpperHalfUnitDisk`. -/
theorem zero_mem_closedUpperHalfUnitDisk : (0 : ℂ) ∈ closedUpperHalfUnitDisk := by simp

/-- The point `1 : ℂ` belongs to `Complex.closedUpperHalfUnitDisk`. -/
theorem one_mem_closedUpperHalfUnitDisk : (1 : ℂ) ∈ closedUpperHalfUnitDisk := by simp

/-- The point `-1 : ℂ` belongs to `Complex.closedUpperHalfUnitDisk`. -/
theorem neg_one_mem_closedUpperHalfUnitDisk : (-1 : ℂ) ∈ closedUpperHalfUnitDisk := by simp

/-- The imaginary unit `Complex.I` belongs to `Complex.closedUpperHalfUnitDisk`. -/
theorem I_mem_closedUpperHalfUnitDisk : Complex.I ∈ closedUpperHalfUnitDisk := by simp

/-- A real number `(x : ℂ)` lies in `Complex.closedUpperHalfUnitDisk` iff `x ∈ Set.Icc (-1) 1`. -/
@[grind =] theorem ofReal_mem_closedUpperHalfUnitDisk_iff {x : ℝ} :
    (x : ℂ) ∈ closedUpperHalfUnitDisk ↔ x ∈ Set.Icc (-1 : ℝ) 1 := by simp [abs_le]

end ClosedUpperHalfUnitDisk

/-! ### Polynomial Supremum Norms and Restricted-Zero / Incomplete Polynomial Classes -/

section PolySection1

open Polynomial

private lemma exists_multiset_le_card_eq {α : Type*} (s : Multiset α) :
    ∀ {m : ℕ}, m ≤ s.card → ∃ s' ≤ s, s'.card = m := by
  induction s using Multiset.induction_on with
  | empty =>
    intro m hm
    have hm0 : m = 0 := by simpa using hm
    exact ⟨0, le_rfl, hm0.symm⟩
  | cons a t ih =>
    intro m hm
    rcases m with _ | m
    · exact ⟨0, Multiset.zero_le _, Multiset.card_zero⟩
    · obtain ⟨t', ht', hcard⟩ := ih (by simpa using hm)
      exact ⟨a ::ₘ t', Multiset.cons_le_cons a ht', by simp [hcard]⟩

private lemma splits_multiset_prod_X_sub_C {K : Type*} [Field K] (s : Multiset K) :
    ((s.map fun a ↦ X - C a).prod).Splits := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact (Splits.X_sub_C a).mul ih

section IntervalSupNorm

/-- A polynomial belongs to `Polynomial.degreeLE R (n : ℕ)` if and only if its `natDegree` is at
most `n`. -/
theorem mem_degreeLE_nat_iff_natDegree_le {R : Type*} [Semiring R] {n : ℕ} {P : R[X]} :
    P ∈ degreeLE R n ↔ P.natDegree ≤ n := by
  rw [mem_degreeLE, natDegree_le_iff_degree_le]

/-- Complexifying a real polynomial leaves its extended supremum norm on any real subset
unchanged. -/
theorem esupNorm_eval_map_ofReal (s : Set ℝ) (P : ℝ[X]) :
    esupNorm s (fun x : ℝ ↦ (P.map (algebraMap ℝ ℂ)).eval (x : ℂ)) =
      esupNorm s (fun x : ℝ ↦ P.eval x) := by
  refine esupNorm_congr fun x _ ↦ ?_
  have hev : (P.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := by
    simpa [eval_map] using P.eval₂_at_apply (algebraMap ℝ ℂ) x
  rw [hev, Complex.norm_real]

/-- Complexifying a real polynomial leaves its real supremum norm on any real subset unchanged. -/
theorem supNorm_eval_map_ofReal (s : Set ℝ) (P : ℝ[X]) :
    supNorm s (fun x : ℝ ↦ (P.map (algebraMap ℝ ℂ)).eval (x : ℂ)) =
      supNorm s (fun x : ℝ ↦ P.eval x) := by
  refine supNorm_congr fun x _ ↦ ?_
  have hev : (P.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := by
    simpa [eval_map] using P.eval₂_at_apply (algebraMap ℝ ℂ) x
  rw [hev, Complex.norm_real]

private lemma continuous_eval_ofReal (P : ℂ[X]) :
    Continuous (fun x : ℝ ↦ P.eval (x : ℂ)) :=
  P.continuous.comp Complex.continuous_ofReal

private lemma hasDerivAt_eval_ofReal (P : ℂ[X]) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ P.eval (t : ℂ)) (P.derivative.eval (x : ℂ)) x :=
  (P.hasDerivAt (x : ℂ)).comp_ofReal

/-- Pointwise evaluation bound on `Set.Icc a b` for `P : ℂ[X]`. -/
theorem norm_eval_ofReal_le_supNorm_Icc (P : ℂ[X]) {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    ‖P.eval (x : ℂ)‖ ≤ supNorm (Set.Icc a b) (fun t : ℝ ↦ P.eval (t : ℂ)) :=
  norm_le_supNorm_of_continuousOn (continuous_eval_ofReal P).continuousOn isCompact_Icc hx

/-- Pointwise evaluation bound on `Set.Icc a b` for `P : ℝ[X]`. -/
theorem abs_eval_le_supNorm_Icc (P : ℝ[X]) {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    |P.eval x| ≤ supNorm (Set.Icc a b) (fun t : ℝ ↦ P.eval t) := by
  simpa only [Real.norm_eq_abs] using
    norm_le_supNorm_of_continuousOn P.continuous.continuousOn isCompact_Icc hx

/-- Attainment of `(Set.Icc a b).supNorm` for a complex polynomial `P : ℂ[X]` when `a ≤ b`. -/
theorem exists_mem_Icc_norm_eval_eq_supNorm (P : ℂ[X]) {a b : ℝ} (hab : a ≤ b) :
    ∃ x₀ ∈ Set.Icc a b,
      ‖P.eval (x₀ : ℂ)‖ = supNorm (Set.Icc a b) (fun x : ℝ ↦ P.eval (x : ℂ)) :=
  exists_mem_norm_eq_supNorm (Set.nonempty_Icc.mpr hab) isCompact_Icc
    (continuous_eval_ofReal P).continuousOn

/-- Attainment of `(Set.Icc a b).supNorm` for a real polynomial `P : ℝ[X]` when `a ≤ b`. -/
theorem exists_mem_Icc_abs_eval_eq_supNorm (P : ℝ[X]) {a b : ℝ} (hab : a ≤ b) :
    ∃ x₀ ∈ Set.Icc a b,
      |P.eval x₀| = supNorm (Set.Icc a b) (fun x : ℝ ↦ P.eval x) := by
  simpa only [Real.norm_eq_abs] using
    exists_mem_norm_eq_supNorm (Set.nonempty_Icc.mpr hab) isCompact_Icc
      P.continuous.continuousOn

/-- On `[a, b]` with `a < b`, `(Set.Icc a b).supNorm (x ↦ P.eval (x : ℂ)) = 0 ↔ P = 0`. -/
theorem supNorm_Icc_eval_ofReal_eq_zero_iff {a b : ℝ} (hab : a < b) {P : ℂ[X]} :
    supNorm (Set.Icc a b) (fun x : ℝ ↦ P.eval (x : ℂ)) = 0 ↔ P = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hP ↦ by simp [hP]⟩
  by_contra hP
  have hsub : Complex.ofReal '' Set.Icc a b ⊆ (P.roots.toFinset : Set ℂ) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP]
    exact norm_le_zero_iff.mp (h0 ▸ norm_eval_ofReal_le_supNorm_Icc P hx)
  exact ((Set.Icc_infinite hab).image Complex.ofReal_injective.injOn).not_finite
    ((Finset.finite_toSet _).subset hsub)

/-- On `[a, b]` with `a < b`, `0 < (Set.Icc a b).supNorm (x ↦ P.eval (x : ℂ)) ↔ P ≠ 0`. -/
theorem supNorm_Icc_eval_ofReal_pos_iff {a b : ℝ} (hab : a < b) {P : ℂ[X]} :
    0 < supNorm (Set.Icc a b) (fun x : ℝ ↦ P.eval (x : ℂ)) ↔ P ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, supNorm_Icc_eval_ofReal_eq_zero_iff hab]
  exact ⟨And.right, fun h ↦ ⟨supNorm_nonneg _ _, h⟩⟩

/-- On `[a, b]` with `a < b`, `(Set.Icc a b).supNorm (x ↦ P.eval x) = 0 ↔ P = 0` for `P : ℝ[X]`. -/
theorem supNorm_Icc_eval_eq_zero_iff {a b : ℝ} (hab : a < b) {P : ℝ[X]} :
    supNorm (Set.Icc a b) (fun x : ℝ ↦ P.eval x) = 0 ↔ P = 0 := by
  rw [← supNorm_eval_map_ofReal, supNorm_Icc_eval_ofReal_eq_zero_iff hab,
    Polynomial.map_eq_zero_iff (algebraMap ℝ ℂ).injective]

/-- On `[a, b]` with `a < b`, `0 < (Set.Icc a b).supNorm (x ↦ P.eval x) ↔ P ≠ 0` for `P : ℝ[X]`. -/
theorem supNorm_Icc_eval_pos_iff {a b : ℝ} (hab : a < b) {P : ℝ[X]} :
    0 < supNorm (Set.Icc a b) (fun x : ℝ ↦ P.eval x) ↔ P ≠ 0 := by
  rw [← supNorm_eval_map_ofReal, supNorm_Icc_eval_ofReal_pos_iff hab, Ne,
    Polynomial.map_eq_zero_iff (algebraMap ℝ ℂ).injective]

end IntervalSupNorm

section RestrictedUpperHalfDisk

/-- The class $\mathcal{F}_{n,k}^c$ of complex algebraic polynomials of degree at most `n` having
at least `n - k` zeros (counted with multiplicity) in `Complex.closedUpperHalfUnitDisk` (together
with `0`). -/
@[expose]
def restrictedUpperHalfDiskComplex (n k : ℕ) : Set ℂ[X] :=
  {P : ℂ[X] | P ∈ degreeLE ℂ n ∧
    (P = 0 ∨ ∃ s : Multiset ℂ, s ≤ P.roots ∧ s.card = n - k ∧
      ∀ z ∈ s, z ∈ closedUpperHalfUnitDisk)}

/-- Unfolding equation for `Polynomial.restrictedUpperHalfDiskComplex`. -/
theorem restrictedUpperHalfDiskComplex_def (n k : ℕ) :
    restrictedUpperHalfDiskComplex n k =
      {P : ℂ[X] | P ∈ degreeLE ℂ n ∧
        (P = 0 ∨ ∃ s : Multiset ℂ, s ≤ P.roots ∧ s.card = n - k ∧
          ∀ z ∈ s, z ∈ closedUpperHalfUnitDisk)} := rfl

@[simp, grind =] theorem mem_restrictedUpperHalfDiskComplex_iff {n k : ℕ} {P : ℂ[X]} :
    P ∈ restrictedUpperHalfDiskComplex n k ↔
      P ∈ degreeLE ℂ n ∧
        (P = 0 ∨ ∃ s : Multiset ℂ, s ≤ P.roots ∧ s.card = n - k ∧
          ∀ z ∈ s, z ∈ closedUpperHalfUnitDisk) := Iff.rfl

/-- The zero polynomial belongs to `restrictedUpperHalfDiskComplex n k` for all `n k : ℕ`. -/
theorem zero_mem_restrictedUpperHalfDiskComplex (n k : ℕ) :
    (0 : ℂ[X]) ∈ restrictedUpperHalfDiskComplex n k := ⟨Submodule.zero_mem _, Or.inl rfl⟩

/-- Every polynomial in `restrictedUpperHalfDiskComplex n k` belongs to `degreeLE ℂ n`. -/
theorem mem_degreeLE_of_mem_restrictedUpperHalfDiskComplex {n k : ℕ} {P : ℂ[X]}
    (hP : P ∈ restrictedUpperHalfDiskComplex n k) : P ∈ degreeLE ℂ n := hP.1

/-- Every polynomial in `restrictedUpperHalfDiskComplex n k` has `natDegree ≤ n`. -/
theorem natDegree_le_of_mem_restrictedUpperHalfDiskComplex {n k : ℕ} {P : ℂ[X]}
    (hP : P ∈ restrictedUpperHalfDiskComplex n k) : P.natDegree ≤ n :=
  mem_degreeLE_nat_iff_natDegree_le.mp hP.1

/-- Scalar multiplication preserves `restrictedUpperHalfDiskComplex n k`. -/
theorem smul_mem_restrictedUpperHalfDiskComplex {n k : ℕ} (c : ℂ) {P : ℂ[X]}
    (hP : P ∈ restrictedUpperHalfDiskComplex n k) :
    c • P ∈ restrictedUpperHalfDiskComplex n k := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · refine ⟨Submodule.smul_mem _ c hP.1, ?_⟩
    rcases hP.2 with rfl | ⟨s, hs, hcard, hmem⟩
    · simp
    · exact Or.inr ⟨s, by rwa [roots_smul_of_ne_zero P hc], hcard, hmem⟩

/-- Left multiplication by `C c` preserves `restrictedUpperHalfDiskComplex n k`. -/
theorem C_mul_mem_restrictedUpperHalfDiskComplex {n k : ℕ} (c : ℂ) {P : ℂ[X]}
    (hP : P ∈ restrictedUpperHalfDiskComplex n k) :
    C c * P ∈ restrictedUpperHalfDiskComplex n k := by
  rw [← smul_eq_C_mul]
  exact smul_mem_restrictedUpperHalfDiskComplex c hP

private lemma zero_of_mem_roots_X_pow {m : ℕ} {z : ℂ} (hz : z ∈ (X ^ m : ℂ[X]).roots) :
    z = 0 := by
  have hev : z ^ m = 0 := by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp at hz
    · simpa using (mem_roots (pow_ne_zero m X_ne_zero)).mp hz
  exact eq_zero_of_pow_eq_zero hev

/-- Exact factorization characterization of `restrictedUpperHalfDiskComplex n k` for `k ≤ n`:
`P ∈ restrictedUpperHalfDiskComplex n k` if and only if `P = Q * R` for a monic polynomial `Q`
of degree `n - k` with all roots in `Complex.closedUpperHalfUnitDisk` and `R ∈ degreeLE ℂ k`. -/
theorem mem_restrictedUpperHalfDiskComplex_iff_exists_mul {n k : ℕ} (hkn : k ≤ n) {P : ℂ[X]} :
    P ∈ restrictedUpperHalfDiskComplex n k ↔
      ∃ Q R : ℂ[X], P = Q * R ∧ Q.Monic ∧ Q.natDegree = n - k ∧
        (∀ z ∈ Q.roots, z ∈ closedUpperHalfUnitDisk) ∧ R ∈ degreeLE ℂ k := by
  constructor
  · intro hP
    rcases eq_or_ne P 0 with rfl | hP0
    · refine ⟨X ^ (n - k), 0, by simp, monic_X_pow _, natDegree_X_pow (n - k), ?_,
        Submodule.zero_mem _⟩
      intro z hz
      simp [zero_of_mem_roots_X_pow hz]
    · obtain ⟨s, hs_le, hs_card, hs_mem⟩ := hP.2.resolve_left hP0
      obtain ⟨t, hroots_eq⟩ := Multiset.le_iff_exists_add.mp hs_le
      let Q : ℂ[X] := (s.map fun a ↦ X - C a).prod
      let R : ℂ[X] := C P.leadingCoeff * (t.map fun a ↦ X - C a).prod
      have hP_split : P = C P.leadingCoeff * (P.roots.map fun a ↦ X - C a).prod :=
        (C_leadingCoeff_mul_prod_multiset_X_sub_C
          (IsAlgClosed.splits P).natDegree_eq_card_roots.symm).symm
      have hP_eq : P = Q * R := by
        rw [hP_split, hroots_eq, Multiset.map_add, Multiset.prod_add]; dsimp [Q, R]; ring
      have hQ_monic : Q.Monic := monic_multiset_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a
      have hQ_deg : Q.natDegree = n - k := by
        rw [natDegree_multiset_prod_X_sub_C_eq_card, hs_card]
      have hQ_roots : ∀ z ∈ Q.roots, z ∈ closedUpperHalfUnitDisk := by
        dsimp [Q]; rw [roots_multiset_prod_X_sub_C]; exact hs_mem
      have hP_deg : P.natDegree ≤ n := natDegree_le_of_mem_restrictedUpperHalfDiskComplex hP
      have hcard_P : P.natDegree = s.card + t.card := by
        rw [(IsAlgClosed.splits P).natDegree_eq_card_roots, hroots_eq, Multiset.card_add]
      have ht_card : t.card ≤ k := by omega
      have hR_deg : R ∈ degreeLE ℂ k := mem_degreeLE_nat_iff_natDegree_le.mpr <|
        (natDegree_C_mul_le _ _).trans
          ((natDegree_multiset_prod_X_sub_C_eq_card t).le.trans ht_card)
      exact ⟨Q, R, hP_eq, hQ_monic, hQ_deg, hQ_roots, hR_deg⟩
  · rintro ⟨Q, R, rfl, hQ_monic, hQ_deg, hQ_roots, hR_deg⟩
    rcases eq_or_ne R 0 with rfl | hR0
    · simp
    · have hQ0 : Q ≠ 0 := hQ_monic.ne_zero
      have hR_nat : R.natDegree ≤ k := mem_degreeLE_nat_iff_natDegree_le.mp hR_deg
      have hQR_deg : (Q * R).natDegree ≤ n := by rw [natDegree_mul hQ0 hR0, hQ_deg]; omega
      refine ⟨mem_degreeLE_nat_iff_natDegree_le.mpr hQR_deg, Or.inr ⟨Q.roots, ?_, ?_, hQ_roots⟩⟩
      · rw [roots_mul (mul_ne_zero hQ0 hR0)]; exact Multiset.le_add_right Q.roots R.roots
      · rw [← (IsAlgClosed.splits Q).natDegree_eq_card_roots, hQ_deg]

/-- Every polynomial `Q` of `natDegree = n` whose roots all lie in
`Complex.closedUpperHalfUnitDisk` belongs to `restrictedUpperHalfDiskComplex n 0`. -/
theorem mem_restrictedUpperHalfDiskComplex_zero_of_natDegree_eq {n : ℕ} {Q : ℂ[X]}
    (hdeg : Q.natDegree = n) (hroots : ∀ z ∈ Q.roots, z ∈ closedUpperHalfUnitDisk) :
    Q ∈ restrictedUpperHalfDiskComplex n 0 := by
  rcases eq_or_ne Q 0 with rfl | hQ0
  · simp
  · refine ⟨mem_degreeLE_nat_iff_natDegree_le.mpr hdeg.le, Or.inr ⟨Q.roots, le_rfl, ?_, hroots⟩⟩
    rw [Nat.sub_zero, ← (IsAlgClosed.splits Q).natDegree_eq_card_roots, hdeg]

/-- For `k ≤ n`, every nonzero `P ∈ restrictedUpperHalfDiskComplex n k` factors as `P = Q * R`
with `Q ∈ restrictedUpperHalfDiskComplex (n - k) 0`, `R ∈ degreeLE ℂ k`, `Q ≠ 0`, and `R ≠ 0`. -/
theorem exists_mul_of_mem_restrictedUpperHalfDiskComplex {n k : ℕ} (hkn : k ≤ n) {P : ℂ[X]}
    (hP : P ∈ restrictedUpperHalfDiskComplex n k) (hP0 : P ≠ 0) :
    ∃ Q ∈ restrictedUpperHalfDiskComplex (n - k) 0, ∃ R ∈ degreeLE ℂ k,
      Q ≠ 0 ∧ R ≠ 0 ∧ P = Q * R := by
  obtain ⟨Q, R, hP_eq, _, hQ_deg, hQ_roots, hR_deg⟩ :=
    (mem_restrictedUpperHalfDiskComplex_iff_exists_mul hkn).mp hP
  have hQR0 : Q * R ≠ 0 := hP_eq ▸ hP0
  exact ⟨Q, mem_restrictedUpperHalfDiskComplex_zero_of_natDegree_eq hQ_deg hQ_roots,
    R, hR_deg, left_ne_zero_of_mul hQR0, right_ne_zero_of_mul hQR0, hP_eq⟩

/-- Every nonzero `Q ∈ restrictedUpperHalfDiskComplex n 0` has exact `natDegree = n`. -/
theorem natDegree_eq_of_mem_restrictedUpperHalfDiskComplex_zero {n : ℕ} {Q : ℂ[X]}
    (hQ : Q ∈ restrictedUpperHalfDiskComplex n 0) (hQ0 : Q ≠ 0) : Q.natDegree = n := by
  obtain ⟨s, hs_le, hs_card, _⟩ := hQ.2.resolve_left hQ0
  refine le_antisymm (natDegree_le_of_mem_restrictedUpperHalfDiskComplex hQ) ?_
  rw [(IsAlgClosed.splits Q).natDegree_eq_card_roots, ← Nat.sub_zero n, ← hs_card]
  exact Multiset.card_le_card hs_le

/-- Every root of `Q ∈ restrictedUpperHalfDiskComplex n 0` belongs to
`Complex.closedUpperHalfUnitDisk`. -/
theorem mem_closedUpperHalfUnitDisk_of_mem_restrictedUpperHalfDiskComplex_zero {n : ℕ} {Q : ℂ[X]}
    (hQ : Q ∈ restrictedUpperHalfDiskComplex n 0) {z : ℂ} (hz : z ∈ Q.roots) :
    z ∈ closedUpperHalfUnitDisk := by
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hz
  obtain ⟨s, hs_le, hs_card, hs_mem⟩ := hQ.2.resolve_left hQ0
  have hdeg := natDegree_eq_of_mem_restrictedUpperHalfDiskComplex_zero hQ hQ0
  have hs_eq : s = Q.roots := Multiset.eq_of_le_of_card_le hs_le <| by
    rw [hs_card, Nat.sub_zero, ← (IsAlgClosed.splits Q).natDegree_eq_card_roots, hdeg]
  exact hs_mem z (hs_eq ▸ hz)

/-- The `rootSet ℂ` of any `Q ∈ restrictedUpperHalfDiskComplex n 0` is contained in
`Complex.closedUpperHalfUnitDisk`. -/
theorem rootSet_subset_of_mem_restrictedUpperHalfDiskComplex_zero {n : ℕ} {Q : ℂ[X]}
    (hQ : Q ∈ restrictedUpperHalfDiskComplex n 0) :
    Q.rootSet ℂ ⊆ closedUpperHalfUnitDisk := by
  intro z hz
  rcases eq_or_ne Q 0 with rfl | hQ0
  · simp at hz
  · rw [mem_rootSet_of_ne hQ0, coe_aeval_eq_eval] at hz
    exact mem_closedUpperHalfUnitDisk_of_mem_restrictedUpperHalfDiskComplex_zero hQ
      ((mem_roots hQ0).mpr hz)

/-- For nonzero `Q : ℂ[X]`, membership in `restrictedUpperHalfDiskComplex n 0` is equivalent to
`Q.natDegree = n` together with all roots lying in `Complex.closedUpperHalfUnitDisk`. -/
theorem mem_restrictedUpperHalfDiskComplex_zero_iff_of_ne_zero {n : ℕ} {Q : ℂ[X]} (hQ0 : Q ≠ 0) :
    Q ∈ restrictedUpperHalfDiskComplex n 0 ↔
      Q.natDegree = n ∧ ∀ z ∈ Q.roots, z ∈ closedUpperHalfUnitDisk :=
  ⟨fun hQ ↦ ⟨natDegree_eq_of_mem_restrictedUpperHalfDiskComplex_zero hQ hQ0,
    fun _ hz ↦ mem_closedUpperHalfUnitDisk_of_mem_restrictedUpperHalfDiskComplex_zero hQ hz⟩,
    fun ⟨hdeg, hroots⟩ ↦ mem_restrictedUpperHalfDiskComplex_zero_of_natDegree_eq hdeg hroots⟩

/-- Inclusion of `restrictedUpperHalfDiskComplex n₁ k₁` into `restrictedUpperHalfDiskComplex n₂ k₂`
whenever `n₁ ≤ n₂` and `n₂ - k₂ ≤ n₁ - k₁`. -/
theorem restrictedUpperHalfDiskComplex_subset_of_le_of_sub_le {n₁ k₁ n₂ k₂ : ℕ}
    (hn : n₁ ≤ n₂) (hsub : n₂ - k₂ ≤ n₁ - k₁) :
    restrictedUpperHalfDiskComplex n₁ k₁ ⊆ restrictedUpperHalfDiskComplex n₂ k₂ := by
  intro P hP
  have hdeg : P ∈ degreeLE ℂ n₂ := mem_degreeLE_nat_iff_natDegree_le.mpr
    ((natDegree_le_of_mem_restrictedUpperHalfDiskComplex hP).trans hn)
  rcases hP.2 with rfl | ⟨s, hs_le, hs_card, hs_mem⟩
  · exact ⟨hdeg, Or.inl rfl⟩
  · obtain ⟨s', hs'_sub, hs'_card⟩ := exists_multiset_le_card_eq s (hs_card.symm ▸ hsub)
    exact ⟨hdeg, Or.inr ⟨s', hs'_sub.trans hs_le, hs'_card,
      fun z hz ↦ hs_mem z (Multiset.mem_of_le hs'_sub hz)⟩⟩

/-- Monotonicity of `restrictedUpperHalfDiskComplex n k` in the defect parameter `k`. -/
theorem restrictedUpperHalfDiskComplex_mono_right {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    restrictedUpperHalfDiskComplex n k₁ ⊆ restrictedUpperHalfDiskComplex n k₂ :=
  restrictedUpperHalfDiskComplex_subset_of_le_of_sub_le le_rfl (Nat.sub_le_sub_left hk n)

/-- Monomial power membership `X ^ m ∈ restrictedUpperHalfDiskComplex n k` when `n - k ≤ m ≤ n`. -/
theorem X_pow_mem_restrictedUpperHalfDiskComplex {n k m : ℕ} (hlow : n - k ≤ m) (hhigh : m ≤ n) :
    (X ^ m : ℂ[X]) ∈ restrictedUpperHalfDiskComplex n k := by
  have hm : (X ^ m : ℂ[X]) ∈ restrictedUpperHalfDiskComplex m 0 :=
    mem_restrictedUpperHalfDiskComplex_zero_of_natDegree_eq (natDegree_X_pow m) fun z hz ↦ by
      simp [zero_of_mem_roots_X_pow hz]
  exact restrictedUpperHalfDiskComplex_subset_of_le_of_sub_le hhigh (by omega) hm

/-- Membership of `(X ^ 2 - 1) ^ m * R` in `restrictedUpperHalfDiskComplex n k` when
`R ∈ degreeLE ℂ d`, `2 * m + d ≤ n`, and `n - k ≤ 2 * m`. -/
theorem X_sq_sub_one_pow_mul_mem_restrictedUpperHalfDiskComplex {m d n k : ℕ} {R : ℂ[X]}
    (hR : R ∈ degreeLE ℂ d) (hdeg : 2 * m + d ≤ n) (hzeros : n - k ≤ 2 * m) :
    ((X ^ 2 - 1 : ℂ[X]) ^ m * R) ∈ restrictedUpperHalfDiskComplex n k := by
  have hfac : (X ^ 2 - 1 : ℂ[X]) = (X - C 1) * (X - C (-1)) := by simp; ring
  have hmon_base : (X ^ 2 - 1 : ℂ[X]).Monic := hfac ▸ (monic_X_sub_C 1).mul (monic_X_sub_C (-1))
  have hdeg_base : (X ^ 2 - 1 : ℂ[X]).natDegree = 2 := by
    rw [hfac, natDegree_mul (X_sub_C_ne_zero 1) (X_sub_C_ne_zero (-1)),
      natDegree_X_sub_C, natDegree_X_sub_C]
  have hQ_monic : ((X ^ 2 - 1 : ℂ[X]) ^ m).Monic := hmon_base.pow m
  have hQ_deg : ((X ^ 2 - 1 : ℂ[X]) ^ m).natDegree = (2 * m + d) - d := by
    rw [natDegree_pow, hdeg_base, mul_comm, Nat.add_sub_cancel]
  have hQ_roots : ∀ z ∈ ((X ^ 2 - 1 : ℂ[X]) ^ m).roots, z ∈ closedUpperHalfUnitDisk := by
    intro z hz
    have hev : (z ^ 2 - 1) ^ m = 0 := by simpa using (mem_roots hQ_monic.ne_zero).mp hz
    have hmul : (z - 1) * (z + 1) = 0 := by linear_combination eq_zero_of_pow_eq_zero hev
    rcases mul_eq_zero.mp hmul with h1 | hm1
    · exact (sub_eq_zero.mp h1) ▸ one_mem_closedUpperHalfUnitDisk
    · exact (add_eq_zero_iff_eq_neg.mp hm1) ▸ neg_one_mem_closedUpperHalfUnitDisk
  exact restrictedUpperHalfDiskComplex_subset_of_le_of_sub_le hdeg (by omega) <|
    (mem_restrictedUpperHalfDiskComplex_iff_exists_mul (Nat.le_add_left d (2 * m))).mpr
      ⟨(X ^ 2 - 1) ^ m, R, rfl, hQ_monic, hQ_deg, hQ_roots, hR⟩

/-- The class $\mathcal{F}_{n,k}$ of real algebraic polynomials `P : ℝ[X]` whose complexification
`P.map (algebraMap ℝ ℂ)` belongs to `restrictedUpperHalfDiskComplex n k`. -/
@[expose]
def restrictedUpperHalfDiskReal (n k : ℕ) : Set ℝ[X] :=
  {P : ℝ[X] | P.map (algebraMap ℝ ℂ) ∈ restrictedUpperHalfDiskComplex n k}

/-- Unfolding equation for `Polynomial.restrictedUpperHalfDiskReal`. -/
theorem restrictedUpperHalfDiskReal_def (n k : ℕ) :
    restrictedUpperHalfDiskReal n k =
      {P : ℝ[X] | P.map (algebraMap ℝ ℂ) ∈ restrictedUpperHalfDiskComplex n k} := rfl

@[simp, grind =] theorem mem_restrictedUpperHalfDiskReal_iff {n k : ℕ} {P : ℝ[X]} :
    P ∈ restrictedUpperHalfDiskReal n k ↔
      P.map (algebraMap ℝ ℂ) ∈ restrictedUpperHalfDiskComplex n k := Iff.rfl

/-- The zero polynomial belongs to `restrictedUpperHalfDiskReal n k` for all `n k : ℕ`. -/
theorem zero_mem_restrictedUpperHalfDiskReal (n k : ℕ) :
    (0 : ℝ[X]) ∈ restrictedUpperHalfDiskReal n k := by simp

/-- Every polynomial in `restrictedUpperHalfDiskReal n k` has `natDegree ≤ n`. -/
theorem natDegree_le_of_mem_restrictedUpperHalfDiskReal {n k : ℕ} {P : ℝ[X]}
    (hP : P ∈ restrictedUpperHalfDiskReal n k) : P.natDegree ≤ n := by
  have h := natDegree_le_of_mem_restrictedUpperHalfDiskComplex hP
  rwa [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective] at h

/-- Every polynomial in `restrictedUpperHalfDiskReal n k` belongs to `degreeLE ℝ n`. -/
theorem mem_degreeLE_of_mem_restrictedUpperHalfDiskReal {n k : ℕ} {P : ℝ[X]}
    (hP : P ∈ restrictedUpperHalfDiskReal n k) : P ∈ degreeLE ℝ n :=
  mem_degreeLE_nat_iff_natDegree_le.mpr (natDegree_le_of_mem_restrictedUpperHalfDiskReal hP)

/-- Real scalar multiplication preserves `restrictedUpperHalfDiskReal n k`. -/
theorem smul_mem_restrictedUpperHalfDiskReal {n k : ℕ} (c : ℝ) {P : ℝ[X]}
    (hP : P ∈ restrictedUpperHalfDiskReal n k) : c • P ∈ restrictedUpperHalfDiskReal n k := by
  rw [mem_restrictedUpperHalfDiskReal_iff, smul_eq_C_mul, Polynomial.map_mul, map_C]
  exact C_mul_mem_restrictedUpperHalfDiskComplex _ hP

/-- Left multiplication by `C c` preserves `restrictedUpperHalfDiskReal n k`. -/
theorem C_mul_mem_restrictedUpperHalfDiskReal {n k : ℕ} (c : ℝ) {P : ℝ[X]}
    (hP : P ∈ restrictedUpperHalfDiskReal n k) : C c * P ∈ restrictedUpperHalfDiskReal n k := by
  rw [← smul_eq_C_mul]; exact smul_mem_restrictedUpperHalfDiskReal c hP

/-- Monomial power membership `X ^ m ∈ restrictedUpperHalfDiskReal n k` when `n - k ≤ m ≤ n`. -/
theorem X_pow_mem_restrictedUpperHalfDiskReal {n k m : ℕ} (hlow : n - k ≤ m) (hhigh : m ≤ n) :
    (X ^ m : ℝ[X]) ∈ restrictedUpperHalfDiskReal n k := by
  simpa [mem_restrictedUpperHalfDiskReal_iff] using
    X_pow_mem_restrictedUpperHalfDiskComplex hlow hhigh

/-- Inclusion of `restrictedUpperHalfDiskReal n₁ k₁` into `restrictedUpperHalfDiskReal n₂ k₂`
whenever `n₁ ≤ n₂` and `n₂ - k₂ ≤ n₁ - k₁`. -/
theorem restrictedUpperHalfDiskReal_subset_of_le_of_sub_le {n₁ k₁ n₂ k₂ : ℕ}
    (hn : n₁ ≤ n₂) (hsub : n₂ - k₂ ≤ n₁ - k₁) :
    restrictedUpperHalfDiskReal n₁ k₁ ⊆ restrictedUpperHalfDiskReal n₂ k₂ :=
  fun _ hP ↦ restrictedUpperHalfDiskComplex_subset_of_le_of_sub_le hn hsub hP

/-- Monotonicity of `restrictedUpperHalfDiskReal n k` in `k`. -/
theorem restrictedUpperHalfDiskReal_mono_right {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    restrictedUpperHalfDiskReal n k₁ ⊆ restrictedUpperHalfDiskReal n k₂ :=
  restrictedUpperHalfDiskReal_subset_of_le_of_sub_le le_rfl (Nat.sub_le_sub_left hk n)

/-- Membership of `(X ^ 2 - 1) ^ m * R` in `restrictedUpperHalfDiskReal n k` when
`R ∈ degreeLE ℝ d`, `2 * m + d ≤ n`, and `n - k ≤ 2 * m`. -/
theorem X_sq_sub_one_pow_mul_mem_restrictedUpperHalfDiskReal {m d n k : ℕ} {R : ℝ[X]}
    (hR : R ∈ degreeLE ℝ d) (hdeg : 2 * m + d ≤ n) (hzeros : n - k ≤ 2 * m) :
    ((X ^ 2 - 1 : ℝ[X]) ^ m * R) ∈ restrictedUpperHalfDiskReal n k := by
  rw [mem_restrictedUpperHalfDiskReal_iff]
  have hmap : (((X ^ 2 - 1 : ℝ[X]) ^ m * R).map (algebraMap ℝ ℂ)) =
      (X ^ 2 - 1 : ℂ[X]) ^ m * R.map (algebraMap ℝ ℂ) := by simp [Polynomial.map_sub]
  rw [hmap]
  exact X_sq_sub_one_pow_mul_mem_restrictedUpperHalfDiskComplex
    (mem_degreeLE_nat_iff_natDegree_le.mpr
      (natDegree_map_le.trans (mem_degreeLE_nat_iff_natDegree_le.mp hR))) hdeg hzeros

end RestrictedUpperHalfDisk

section IncompleteRealPolys

/-- The class $\mathcal{P}_{m,k}$ of incomplete real algebraic polynomials of degree at most
`m + k` divisible by `X ^ (m + 1)`. -/
@[expose]
def incompleteRealPolys (m k : ℕ) : Set ℝ[X] :=
  {P : ℝ[X] | P ∈ degreeLE ℝ ((m + k : ℕ) : WithBot ℕ) ∧ X ^ (m + 1) ∣ P}

/-- Unfolding equation for `Polynomial.incompleteRealPolys`. -/
theorem incompleteRealPolys_def (m k : ℕ) :
    incompleteRealPolys m k =
      {P : ℝ[X] | P ∈ degreeLE ℝ ((m + k : ℕ) : WithBot ℕ) ∧ X ^ (m + 1) ∣ P} := rfl

@[simp, grind =] theorem mem_incompleteRealPolys_iff {m k : ℕ} {P : ℝ[X]} :
    P ∈ incompleteRealPolys m k ↔
      P ∈ degreeLE ℝ ((m + k : ℕ) : WithBot ℕ) ∧ X ^ (m + 1) ∣ P := Iff.rfl

/-- The zero polynomial belongs to `incompleteRealPolys m k` for all `m k : ℕ`. -/
theorem zero_mem_incompleteRealPolys (m k : ℕ) : (0 : ℝ[X]) ∈ incompleteRealPolys m k :=
  ⟨Submodule.zero_mem _, dvd_zero _⟩

/-- Every polynomial in `incompleteRealPolys m k` belongs to `degreeLE ℝ (m + k)`. -/
theorem mem_degreeLE_of_mem_incompleteRealPolys {m k : ℕ} {P : ℝ[X]}
    (hP : P ∈ incompleteRealPolys m k) : P ∈ degreeLE ℝ ((m + k : ℕ) : WithBot ℕ) := hP.1

/-- Every polynomial in `incompleteRealPolys m k` has `natDegree ≤ m + k`. -/
theorem natDegree_le_of_mem_incompleteRealPolys {m k : ℕ} {P : ℝ[X]}
    (hP : P ∈ incompleteRealPolys m k) : P.natDegree ≤ m + k :=
  mem_degreeLE_nat_iff_natDegree_le.mp hP.1

/-- Every polynomial in `incompleteRealPolys m k` vanishes at `0`. -/
theorem eval_zero_of_mem_incompleteRealPolys {m k : ℕ} {P : ℝ[X]}
    (hP : P ∈ incompleteRealPolys m k) : P.eval 0 = 0 := by
  rcases hP.2 with ⟨R, rfl⟩; simp

/-- Factorization characterization of `incompleteRealPolys m k` when `1 ≤ k`:
`P ∈ incompleteRealPolys m k` if and only if `P = X ^ (m + 1) * R` for some
`R ∈ degreeLE ℝ ((k - 1 : ℕ) : WithBot ℕ)`. -/
theorem mem_incompleteRealPolys_iff_exists_mul {m k : ℕ} (hk : 1 ≤ k) {P : ℝ[X]} :
    P ∈ incompleteRealPolys m k ↔
      ∃ R ∈ degreeLE ℝ ((k - 1 : ℕ) : WithBot ℕ), P = X ^ (m + 1) * R := by
  constructor
  · rintro ⟨hdeg, R, rfl⟩
    refine ⟨R, ?_, rfl⟩
    rcases eq_or_ne R 0 with rfl | hR0
    · exact Submodule.zero_mem _
    · rw [mem_degreeLE_nat_iff_natDegree_le]
      have hmul_deg := mem_degreeLE_nat_iff_natDegree_le.mp hdeg
      rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hR0, natDegree_X_pow] at hmul_deg
      omega
  · rintro ⟨R, hR, rfl⟩
    refine ⟨?_, ⟨R, rfl⟩⟩
    rcases eq_or_ne R 0 with rfl | hR0
    · simp
    · rw [mem_degreeLE_nat_iff_natDegree_le, natDegree_mul (pow_ne_zero _ X_ne_zero) hR0,
        natDegree_X_pow]
      have hR_deg := mem_degreeLE_nat_iff_natDegree_le.mp hR
      omega

/-- For `1 ≤ k` and `P ∈ incompleteRealPolys m k`, `P.derivative` has the form `X ^ m * R` for
some `R ∈ degreeLE ℝ ((k - 1 : ℕ) : WithBot ℕ)`. -/
theorem derivative_mem_X_pow_mul_of_mem_incompleteRealPolys {m k : ℕ} (hk : 1 ≤ k) {P : ℝ[X]}
    (hP : P ∈ incompleteRealPolys m k) :
    ∃ R ∈ degreeLE ℝ ((k - 1 : ℕ) : WithBot ℕ), P.derivative = X ^ m * R := by
  obtain ⟨Q, hQ, rfl⟩ := (mem_incompleteRealPolys_iff_exists_mul hk).mp hP
  have hQ_deg : Q.natDegree ≤ k - 1 := mem_degreeLE_nat_iff_natDegree_le.mp hQ
  refine ⟨C ((m + 1 : ℕ) : ℝ) * Q + X * Q.derivative, ?_, ?_⟩
  · rw [mem_degreeLE_nat_iff_natDegree_le]
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hQ_deg) ?_)
    rcases eq_or_ne Q.derivative 0 with hQd0 | hQd0
    · simp [hQd0]
    · have hQ_pos : Q.natDegree ≠ 0 := fun h0 ↦ by
        rcases natDegree_eq_zero.mp h0 with ⟨a, rfl⟩
        simp at hQd0
      have hlt : Q.derivative.natDegree < Q.natDegree := natDegree_derivative_lt hQ_pos
      rw [natDegree_mul X_ne_zero hQd0, natDegree_X]
      omega
  · rw [derivative_mul, derivative_X_pow, Nat.add_sub_cancel, pow_succ]
    simp only [C_eq_natCast]; ring

end IncompleteRealPolys

end PolySection1

/-! ### Interval Derivative Variation Functional -/

/-- The derivative total variation functional $V_a^b(f) = \int_{[a,b]} \|f'(x)\|\,dx$ of a map
`f : ℝ → E` on `Set.Icc a b`, expressed via `derivWithin f (Set.Icc a b)`. -/
@[expose]
def intervalDerivVariation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (f : ℝ → E) : ℝ :=
  ∫ x in Set.Icc a b, ‖derivWithin f (Set.Icc a b) x‖

/-- Unfolding equation for `intervalDerivVariation`. -/
theorem intervalDerivVariation_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (f : ℝ → E) :
    intervalDerivVariation a b f = ∫ x in Set.Icc a b, ‖derivWithin f (Set.Icc a b) x‖ := rfl

/-- Nonnegativity of `intervalDerivVariation`. -/
theorem intervalDerivVariation_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (f : ℝ → E) : 0 ≤ intervalDerivVariation a b f :=
  integral_nonneg fun _ ↦ norm_nonneg _

section PolySection2

open Polynomial

/-- For `P : ℝ[X]` and `a ≤ b`, `intervalDerivVariation a b (fun x ↦ P.eval x)` equals the
interval integral `∫ x in a..b, |P.derivative.eval x|`. -/
theorem intervalDerivVariation_eval_real (P : ℝ[X]) {a b : ℝ} (hab : a ≤ b) :
    intervalDerivVariation a b (fun x : ℝ ↦ P.eval x) = ∫ x in a..b, |P.derivative.eval x| := by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [intervalDerivVariation_def, Set.Icc_self, intervalIntegral.integral_same]; simp
  · rw [intervalDerivVariation_def, intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    rw [(P.hasDerivAt x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlt x hx),
      Real.norm_eq_abs]

/-- For a nonconstant real polynomial `P : ℝ[X]` (`0 < P.natDegree`) and `a < b`,
`0 < intervalDerivVariation a b (fun x ↦ P.eval x)`. -/
theorem intervalDerivVariation_eval_real_pos {P : ℝ[X]} (hdeg : 0 < P.natDegree) {a b : ℝ}
    (hab : a < b) : 0 < intervalDerivVariation a b (fun x : ℝ ↦ P.eval x) := by
  rw [intervalDerivVariation_eval_real P hab.le]
  have hpos_sup : 0 < supNorm (Set.Icc a b) (fun x : ℝ ↦ P.derivative.eval x) :=
    (supNorm_Icc_eval_pos_iff hab).mpr (derivative_ne_zero.mpr hdeg.ne')
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := exists_mem_Icc_abs_eval_eq_supNorm P.derivative hab.le
  exact intervalIntegral.integral_pos hab P.derivative.continuous.abs.continuousOn
    (fun _ _ ↦ abs_nonneg _) ⟨x₀, hx₀, hx₀_eq ▸ hpos_sup⟩

/-- Every nonzero incomplete polynomial `P ∈ incompleteRealPolys m k` has strictly positive
`intervalDerivVariation` on `[a, b]` when `a < b`. -/
theorem intervalDerivVariation_pos_of_mem_incompleteRealPolys {m k : ℕ} {P : ℝ[X]}
    (hP : P ∈ incompleteRealPolys m k) (hP0 : P ≠ 0) {a b : ℝ} (hab : a < b) :
    0 < intervalDerivVariation a b (fun x : ℝ ↦ P.eval x) := by
  rcases hP.2 with ⟨R, rfl⟩
  refine intervalDerivVariation_eval_real_pos ?_ hab
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (right_ne_zero_of_mul hP0), natDegree_X_pow]
  omega

/-- Fundamental Theorem of Calculus bound `|P.eval b - P.eval a| ≤ intervalDerivVariation a b P`
for `P : ℝ[X]` and `a ≤ b`. -/
theorem abs_eval_sub_le_intervalDerivVariation (P : ℝ[X]) {a b : ℝ} (hab : a ≤ b) :
    |P.eval b - P.eval a| ≤ intervalDerivVariation a b (fun x : ℝ ↦ P.eval x) := by
  have hftc : ∫ x in a..b, P.derivative.eval x = P.eval b - P.eval a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ P.hasDerivAt x)
      (P.derivative.continuous.intervalIntegrable a b)
  rw [← hftc, intervalDerivVariation_eval_real P hab]
  exact intervalIntegral.abs_integral_le_integral_abs hab

/-- For `P : ℝ[X]` with `P.eval 0 = 0`, `|P.eval 1| ≤ intervalDerivVariation 0 1 P`. -/
theorem abs_eval_one_le_intervalDerivVariation {P : ℝ[X]} (h0 : P.eval 0 = 0) :
    |P.eval 1| ≤ intervalDerivVariation 0 1 (fun x : ℝ ↦ P.eval x) := by
  simpa [h0] using abs_eval_sub_le_intervalDerivVariation P (zero_le_one' ℝ)

/-- Every `P ∈ incompleteRealPolys m k` satisfies `|P.eval 1| ≤ intervalDerivVariation 0 1 P`. -/
theorem abs_eval_one_le_intervalDerivVariation_of_mem_incompleteRealPolys {m k : ℕ} {P : ℝ[X]}
    (hP : P ∈ incompleteRealPolys m k) :
    |P.eval 1| ≤ intervalDerivVariation 0 1 (fun x : ℝ ↦ P.eval x) :=
  abs_eval_one_le_intervalDerivVariation (eval_zero_of_mem_incompleteRealPolys hP)

end PolySection2

/-! ### Mean-Value Persistence, Root-Anchored Bound, and Classical Inequalities -/

/-- **Mean-value persistence near a maximum on `[-1, 1]`**: if `P : ℝ → E` is differentiable on
`[-1, 1]`, its derivative satisfies `(Icc (-1) 1).esupNorm (derivWithin P (Icc (-1) 1)) ≤
ENNReal.ofReal M * (Icc (-1) 1).esupNorm P`, and `x₀ ∈ [-1, 1]` attains `(Icc (-1) 1).esupNorm P`,
then `1 / 2 * (Icc (-1) 1).supNorm P ≤ ‖P y‖` for every
`y ∈ [x₀ - (2 * M)⁻¹, x₀ + (2 * M)⁻¹] ∩ [-1, 1]`. -/
theorem half_supNorm_le_norm_of_derivWithin_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : ℝ → E} (hdiff : DifferentiableOn ℝ P (Set.Icc (-1 : ℝ) 1))
    {M : ℝ} (hderiv : esupNorm (Set.Icc (-1 : ℝ) 1) (derivWithin P (Set.Icc (-1 : ℝ) 1)) ≤
      ENNReal.ofReal M * esupNorm (Set.Icc (-1 : ℝ) 1) P)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hmax : (‖P x₀‖₊ : ℝ≥0∞) = esupNorm (Set.Icc (-1 : ℝ) 1) P)
    {y : ℝ} (hy : y ∈ Set.Icc (x₀ - (2 * M)⁻¹) (x₀ + (2 * M)⁻¹) ∩ Set.Icc (-1 : ℝ) 1) :
    1 / 2 * supNorm (Set.Icc (-1 : ℝ) 1) P ≤ ‖P y‖ := by
  have hsup_eq : supNorm (Set.Icc (-1 : ℝ) 1) P = ‖P x₀‖ := by
    rw [supNorm_eq_toReal_esupNorm isCompact_Icc hdiff.continuousOn, ← hmax,
      ENNReal.coe_toReal, coe_nnNorm]
  rw [hsup_eq]
  rcases le_or_gt M 0 with hM | hM
  · have hderiv0 : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        ‖derivWithin P (Set.Icc (-1 : ℝ) 1) x‖ ≤ 0 := fun x hx ↦ by
      have he : (‖derivWithin P (Set.Icc (-1 : ℝ) 1) x‖₊ : ℝ≥0∞) ≤ 0 :=
        (le_esupNorm hx).trans (hderiv.trans (by rw [ENNReal.ofReal_of_nonpos hM, zero_mul]))
      exact_mod_cast he
    have hsub0 := Convex.norm_image_sub_le_of_norm_derivWithin_le hdiff hderiv0
      (convex_Icc (-1) 1) hy.2 hx₀
    have heq : P x₀ = P y := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hsub0))
    rw [← heq]; linarith [norm_nonneg (P x₀)]
  · have hderivM : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        ‖derivWithin P (Set.Icc (-1 : ℝ) 1) x‖ ≤ M * ‖P x₀‖ := fun x hx ↦ by
      have he : (‖derivWithin P (Set.Icc (-1 : ℝ) 1) x‖₊ : ℝ≥0∞) ≤
          ENNReal.ofReal (M * ‖P x₀‖) := by
        calc
          (‖derivWithin P (Set.Icc (-1 : ℝ) 1) x‖₊ : ℝ≥0∞)
              ≤ esupNorm (Set.Icc (-1 : ℝ) 1) (derivWithin P (Set.Icc (-1 : ℝ) 1)) :=
                le_esupNorm hx
          _ ≤ ENNReal.ofReal M * esupNorm (Set.Icc (-1 : ℝ) 1) P := hderiv
          _ = ENNReal.ofReal M * ENNReal.ofReal ‖P x₀‖ := by
                rw [← hmax, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
          _ = ENNReal.ofReal (M * ‖P x₀‖) := (ENNReal.ofReal_mul hM.le).symm
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at he
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM.le (norm_nonneg _))).mp he
    have hsub := Convex.norm_image_sub_le_of_norm_derivWithin_le hdiff hderivM
      (convex_Icc (-1) 1) hy.2 hx₀
    have hdist : ‖x₀ - y‖ ≤ (2 * M)⁻¹ := by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hy.1.2], by linarith [hy.1.1]⟩
    have hbound : ‖P x₀ - P y‖ ≤ 1 / 2 * ‖P x₀‖ :=
      (hsub.trans (mul_le_mul_of_nonneg_left hdist (mul_nonneg hM.le (norm_nonneg _)))).trans_eq
        (by field_simp [hM.ne'])
    linarith [norm_sub_norm_le (P x₀) (P y)]

section PolySection3

open Polynomial

/-- Polynomial specialization of `half_supNorm_le_norm_of_derivWithin_le` for `P : ℂ[X]` on
`[-1, 1]`. -/
theorem half_supNorm_Icc_le_norm_eval {P : ℂ[X]} {M : ℝ}
    (hderiv : supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) ≤
      M * supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ)))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hmax : ‖P.eval (x₀ : ℂ)‖ = supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ)))
    {y : ℝ} (hy : y ∈ Set.Icc (x₀ - (2 * M)⁻¹) (x₀ + (2 * M)⁻¹) ∩ Set.Icc (-1 : ℝ) 1) :
    1 / 2 * supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ)) ≤ ‖P.eval (y : ℂ)‖ := by
  let f : ℝ → ℂ := fun x ↦ P.eval (x : ℂ)
  have hf_diff : DifferentiableOn ℝ f (Set.Icc (-1 : ℝ) 1) :=
    fun x _ ↦ (hasDerivAt_eval_ofReal P x).differentiableAt.differentiableWithinAt
  have hesup_deriv :
      esupNorm (Set.Icc (-1 : ℝ) 1) (derivWithin f (Set.Icc (-1 : ℝ) 1)) =
        ENNReal.ofReal (supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ))) := by
    rw [esupNorm_congr fun x hx ↦ by
      rw [(hasDerivAt_eval_ofReal P x).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) x hx)]]
    exact esupNorm_eq_ofReal_supNorm isCompact_Icc
      (continuous_eval_ofReal P.derivative).continuousOn
  have hesup_f : esupNorm (Set.Icc (-1 : ℝ) 1) f =
      ENNReal.ofReal (supNorm (Set.Icc (-1 : ℝ) 1) f) :=
    esupNorm_eq_ofReal_supNorm isCompact_Icc (continuous_eval_ofReal P).continuousOn
  rcases eq_or_lt_of_le (supNorm_nonneg (Set.Icc (-1 : ℝ) 1) f) with hsup0 | hsup_pos
  · change 1 / 2 * supNorm (Set.Icc (-1 : ℝ) 1) f ≤ ‖P.eval (y : ℂ)‖
    rw [← hsup0, mul_zero]; exact norm_nonneg _
  · have hM_nonneg : 0 ≤ M := nonneg_of_mul_nonneg_left
      ((supNorm_nonneg _ _).trans hderiv) hsup_pos
    refine half_supNorm_le_norm_of_derivWithin_le hf_diff ?_ hx₀ ?_ hy
    · rw [hesup_deriv, hesup_f, ← ENNReal.ofReal_mul hM_nonneg]
      exact ENNReal.ofReal_le_ofReal hderiv
    · rw [hesup_f, ← hmax, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]

/-- **Mean-value lower bound for polynomials with a root in `[-1, 1]`**: if `P : ℂ[X]` vanishes
at some `a ∈ [-1, 1]`, then `1 / 2 * ‖P‖_{[-1,1]} ≤ ‖P'‖_{[-1,1]}`. -/
theorem half_supNorm_Icc_le_supNorm_derivative_of_eval_eq_zero {P : ℂ[X]} {a : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hroot : P.eval (a : ℂ) = 0) :
    1 / 2 * supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ)) ≤
      supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) := by
  obtain ⟨b, hb, hb_max⟩ := exists_mem_Icc_norm_eval_eq_supNorm P (by norm_num : (-1 : ℝ) ≤ 1)
  have hf_diff : DifferentiableOn ℝ (fun x : ℝ ↦ P.eval (x : ℂ)) (Set.Icc (-1 : ℝ) 1) :=
    fun x _ ↦ (hasDerivAt_eval_ofReal P x).differentiableAt.differentiableWithinAt
  have hderiv_le : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖derivWithin (fun t : ℝ ↦ P.eval (t : ℂ)) (Set.Icc (-1 : ℝ) 1) x‖ ≤
        supNorm (Set.Icc (-1 : ℝ) 1) (fun t : ℝ ↦ P.derivative.eval (t : ℂ)) := fun x hx ↦ by
    rw [(hasDerivAt_eval_ofReal P x).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) x hx)]
    exact norm_eval_ofReal_le_supNorm_Icc P.derivative hx
  have hmvt := Convex.norm_image_sub_le_of_norm_derivWithin_le hf_diff hderiv_le
    (convex_Icc (-1) 1) ha hb
  have hba : ‖b - a‖ ≤ 2 := by
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hb.1, ha.2], by linarith [hb.2, ha.1]⟩
  have hsup_le : supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ)) ≤
      2 * supNorm (Set.Icc (-1 : ℝ) 1) (fun t : ℝ ↦ P.derivative.eval (t : ℂ)) := by
    calc
      supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ))
          = ‖P.eval (b : ℂ) - P.eval (a : ℂ)‖ := by simp [hroot, hb_max]
      _ ≤ supNorm (Set.Icc (-1 : ℝ) 1) (fun t : ℝ ↦ P.derivative.eval (t : ℂ)) * ‖b - a‖ := hmvt
      _ ≤ supNorm (Set.Icc (-1 : ℝ) 1) (fun t : ℝ ↦ P.derivative.eval (t : ℂ)) * 2 :=
          mul_le_mul_of_nonneg_left hba (supNorm_nonneg _ _)
      _ = 2 * supNorm (Set.Icc (-1 : ℝ) 1) (fun t : ℝ ↦ P.derivative.eval (t : ℂ)) := by ring
  linarith

/-- Maximum modulus identity on the closed unit disk: `(closedBall 0 1).supNorm P.eval` equals
`(sphere 0 1).supNorm P.eval`. -/
theorem supNorm_closedBall_eval_eq_supNorm_sphere (P : ℂ[X]) :
    supNorm (Metric.closedBall (0 : ℂ) 1) (fun z : ℂ ↦ P.eval z) =
      supNorm (Metric.sphere (0 : ℂ) 1) (fun z : ℂ ↦ P.eval z) := by
  refine le_antisymm ?_
    (supNorm_mono Metric.sphere_subset_closedBall (isCompact_closedBall (0 : ℂ) 1)
      P.continuous.continuousOn)
  refine supNorm_le_of_forall_norm_le (supNorm_nonneg _ _) fun z hz ↦ ?_
  have hcl : z ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]; exact hz
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    P.differentiable.diffContOnCl (fun w hw ↦ ?_) hcl
  rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
  exact norm_le_supNorm_of_continuousOn P.continuous.continuousOn
    (isCompact_sphere (0 : ℂ) 1) hw

private lemma inv_one_add_le_re_inv_one_sub {w : ℂ} {k : ℝ} (hw1 : w ≠ 1)
    (hwk : ‖w‖ ≤ k) (hk1 : k ≤ 1) : (1 + k)⁻¹ ≤ ((1 - w)⁻¹).re := by
  have hden : 0 < ‖1 - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw1.symm))
  have h1_re : ((1 - w)⁻¹).re = (1 - w.re) / ‖1 - w‖ ^ 2 := by
    rw [Complex.inv_re, Complex.normSq_eq_norm_sq, Complex.sub_re, Complex.one_re]
  have h1w_sq : ‖1 - w‖ ^ 2 = 1 - 2 * w.re + ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]; ring
  have hineq : ‖1 - w‖ ^ 2 ≤ (1 - w.re) * (1 + ‖w‖) := by
    have hre : -‖w‖ ≤ w.re := neg_le.mp ((neg_le_abs _).trans (Complex.abs_re_le_norm w))
    nlinarith [mul_nonneg (sub_nonneg.mpr (hwk.trans hk1)) (by linarith : 0 ≤ ‖w‖ + w.re)]
  have hstep : (1 + ‖w‖)⁻¹ ≤ ((1 - w)⁻¹).re := by
    rw [h1_re, inv_eq_one_div, div_le_div_iff₀ (by positivity) hden]; linarith
  exact (inv_anti₀ (by positivity) (by linarith)).trans hstep

/-- **Malik's inverse derivative inequality on the closed unit disk**: if `P : ℂ[X]` has
`P.natDegree = n` and all complex roots in `Metric.closedBall 0 R` with `0 ≤ R ≤ 1`, then
`(n : ℝ) / (1 + R) * ‖P‖_D ≤ ‖P'‖_D`. -/
theorem malik_closedBall_supNorm_le {P : ℂ[X]} {n : ℕ} (hn : P.natDegree = n) {R : ℝ}
    (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (hroots : ∀ r ∈ P.rootSet ℂ, r ∈ Metric.closedBall (0 : ℂ) R) :
    (n : ℝ) / (1 + R) * supNorm (Metric.closedBall (0 : ℂ) 1) (fun z : ℂ ↦ P.eval z) ≤
      supNorm (Metric.closedBall (0 : ℂ) 1) (fun z : ℂ ↦ P.derivative.eval z) := by
  rcases eq_or_ne P 0 with rfl | hP0
  · subst hn; simp
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [supNorm_nonneg]
  rw [supNorm_closedBall_eval_eq_supNorm_sphere P,
    supNorm_closedBall_eval_eq_supNorm_sphere P.derivative]
  have h1R : 0 < 1 + R := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  rw [← le_div_iff₀' (div_pos hn_pos h1R)]
  refine supNorm_le_of_forall_norm_le (div_nonneg (supNorm_nonneg _ _) (div_pos hn_pos h1R).le)
    fun z hz ↦ ?_
  rw [le_div_iff₀' (div_pos hn_pos h1R), div_mul_eq_mul_div, div_le_iff₀ h1R, mul_comm _ (1 + R)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (norm_le_supNorm_of_continuousOn P.derivative.continuous.continuousOn
      (isCompact_sphere (0 : ℂ) 1) hz) h1R.le)
  by_cases hPz : P.eval z = 0
  · simp only [hPz, norm_zero, mul_zero]; positivity
  have hzn : ‖z‖ = 1 := by simpa using hz
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hzn
  have hcz : starRingEnd ℂ z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hzn, one_pow, Complex.ofReal_one]
  have hsp : P.Splits := IsAlgClosed.splits P
  have hlog : z * (P.derivative.eval z / P.eval z) =
      (P.roots.map fun r ↦ (1 - starRingEnd ℂ z * r)⁻¹).sum := by
    rw [hsp.eval_derivative_div_eval_of_ne_zero hPz, ← Multiset.sum_map_mul_left]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun r hr ↦ ?_)
    have hzr : z - r ≠ 0 := sub_ne_zero.mpr fun h ↦ hPz (h ▸ (mem_roots hP0).mp hr)
    have hrel : z - r = z * (1 - starRingEnd ℂ z * r) := by linear_combination r * hcz
    have h1w : 1 - starRingEnd ℂ z * r ≠ 0 := fun h ↦ hzr (by rw [hrel, h, mul_zero])
    rw [hrel]; field_simp [hz0, h1w]
  have hre_sum : (n : ℝ) * (1 + R)⁻¹ ≤ (z * (P.derivative.eval z / P.eval z)).re := by
    have hre_eq : (z * (P.derivative.eval z / P.eval z)).re =
        (P.roots.map fun r ↦ ((1 - starRingEnd ℂ z * r)⁻¹).re).sum := by
      simpa [← Complex.reLm_coe, map_multiset_sum] using congrArg Complex.re hlog
    rw [hre_eq, ← hn, hsp.natDegree_eq_card_roots]
    have hbound : ∀ r ∈ P.roots, (1 + R)⁻¹ ≤ ((1 - starRingEnd ℂ z * r)⁻¹).re := fun r hr ↦ by
      have hrn : ‖starRingEnd ℂ z * r‖ ≤ R := by
        rw [norm_mul, Complex.norm_conj, hzn, one_mul]
        exact mem_closedBall_zero_iff.mp (hroots r ((mem_rootSet_of_ne hP0).mpr
          (by simpa using (mem_roots hP0).mp hr)))
      have hw1 : starRingEnd ℂ z * r ≠ 1 := fun h1 ↦ hPz <| by
        have : z = r := by calc z = z * (starRingEnd ℂ z * r) := by rw [h1, mul_one]
          _ = (starRingEnd ℂ z * z) * r := by ring
          _ = r := by rw [hcz, one_mul]
        exact this ▸ (mem_roots hP0).mp hr
      exact inv_one_add_le_re_inv_one_sub hw1 hrn hR1
    simpa [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] using
      Multiset.sum_map_le_sum_map (fun _ ↦ (1 + R)⁻¹)
        (fun r ↦ ((1 - starRingEnd ℂ z * r)⁻¹).re) hbound
  have hratio : (n : ℝ) * (1 + R)⁻¹ ≤ ‖P.derivative.eval z‖ / ‖P.eval z‖ :=
    hre_sum.trans ((Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_div, hzn, one_mul]))
  rw [le_div_iff₀ (norm_pos_iff.mpr hPz)] at hratio
  calc (n : ℝ) * ‖P.eval z‖ = (1 + R) * ((n : ℝ) * (1 + R)⁻¹ * ‖P.eval z‖) := by
        field_simp [h1R.ne']
    _ ≤ (1 + R) * ‖P.derivative.eval z‖ := mul_le_mul_of_nonneg_left hratio h1R.le

/-- **Turán's inverse derivative inequality on the closed unit disk**: if `P : ℂ[X]` has
`P.natDegree = n` and all complex roots in `Metric.closedBall 0 1`, then
`(n : ℝ) / 2 * ‖P‖_D ≤ ‖P'‖_D`. -/
theorem turan_closedBall_supNorm_le {P : ℂ[X]} {n : ℕ} (hn : P.natDegree = n)
    (hroots : ∀ r ∈ P.rootSet ℂ, r ∈ Metric.closedBall (0 : ℂ) 1) :
    (n : ℝ) / 2 * supNorm (Metric.closedBall (0 : ℂ) 1) (fun z : ℂ ↦ P.eval z) ≤
      supNorm (Metric.closedBall (0 : ℂ) 1) (fun z : ℂ ↦ P.derivative.eval z) := by
  simpa [one_add_one_eq_two] using malik_closedBall_supNorm_le hn zero_le_one le_rfl hroots

private lemma turan_Icc_supNorm_le_real_of_eq_neg_one {q : ℝ[X]} {n : ℕ} (hq0 : q ≠ 0)
    (hq_sp : q.Splits) (hn : q.natDegree = n) (hn4 : 4 ≤ n)
    (hroots : ∀ r ∈ q.roots, r ∈ Set.Icc (-1 : ℝ) 1) (hev0 : q.eval (-1) ≠ 0)
    (hmax : |q.eval (-1)| = supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.eval x)) :
    Real.sqrt n / 6 * supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.eval x) ≤
      supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.derivative.eval x) := by
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hlog := hq_sp.eval_derivative_div_eval_of_ne_zero hev0
  have hterm : ∀ r ∈ q.roots, (1 / 2 : ℝ) ≤ -(1 / ((-1 : ℝ) - r)) := fun r hr ↦ by
    have hrI := hroots r hr
    have hr_ne : (-1 : ℝ) - r ≠ 0 := sub_ne_zero.mpr fun h ↦ hev0 (h ▸ (mem_roots hq0).mp hr)
    have hr_gt : 0 < r + 1 := lt_of_le_of_ne (by linarith [hrI.1]) (fun h0 ↦ hr_ne (by linarith))
    rw [show -(1 / ((-1 : ℝ) - r)) = 1 / (r + 1) by field_simp [hr_ne]; ring]
    exact one_div_le_one_div_of_le hr_gt (by linarith [hrI.2])
  have hsum : (n : ℝ) * (1 / 2) ≤ -(q.derivative.eval (-1) / q.eval (-1)) := by
    rw [hlog, ← Multiset.sum_map_neg]
    have hcard : q.roots.card = n := hq_sp.natDegree_eq_card_roots.symm.trans hn
    simpa [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hcard] using
      Multiset.sum_map_le_sum_map (fun _ ↦ (1 / 2 : ℝ))
        (fun r ↦ -(1 / ((-1 : ℝ) - r))) hterm
  have hdiv : (n : ℝ) / 2 ≤ |q.derivative.eval (-1)| / |q.eval (-1)| :=
    (by ring : (n : ℝ) / 2 = (n : ℝ) * (1 / 2)).trans_le
      (hsum.trans ((neg_le_abs _).trans_eq (abs_div _ _)))
  have hsqrt_le_n : Real.sqrt n / 6 ≤ (n : ℝ) / 2 := by
    nlinarith [Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ n), Real.sqrt_nonneg n]
  have hpt : Real.sqrt n / 6 * |q.eval (-1)| ≤ |q.derivative.eval (-1)| :=
    (le_div_iff₀ (abs_pos.mpr hev0)).mp (hsqrt_le_n.trans hdiv)
  have hm1_I : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  rw [← hmax]
  exact hpt.trans (abs_eval_le_supNorm_Icc q.derivative hm1_I)

private lemma abs_eval_sub_le_supNorm_derivative_mul (q : ℝ[X]) {u v : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    |q.eval u - q.eval v| ≤
      supNorm (Set.Icc (-1 : ℝ) 1) (fun t : ℝ ↦ q.derivative.eval t) * |u - v| := by
  have hdiff_q : DifferentiableOn ℝ (fun t : ℝ ↦ q.eval t) (Set.Icc (-1 : ℝ) 1) :=
    fun t _ ↦ (q.hasDerivAt t).differentiableAt.differentiableWithinAt
  have hdb : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      ‖derivWithin (fun s : ℝ ↦ q.eval s) (Set.Icc (-1 : ℝ) 1) t‖ ≤
        supNorm (Set.Icc (-1 : ℝ) 1) (fun s : ℝ ↦ q.derivative.eval s) := fun t ht ↦ by
    rw [(q.hasDerivAt t).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) t ht), Real.norm_eq_abs]
    exact abs_eval_le_supNorm_Icc q.derivative ht
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_derivWithin_le hdiff_q hdb (convex_Icc (-1) 1) hv hu

private lemma eval_derivative_eq_zero_of_max_Ioo {q : ℝ[X]} {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo (-1 : ℝ) 1) (hev0 : q.eval x₀ ≠ 0)
    (hmax : |q.eval x₀| = supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.eval x)) :
    q.derivative.eval x₀ = 0 := by
  have hloc : IsLocalMax (fun x : ℝ ↦ q.eval x * q.eval x) x₀ := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds hx₀.1 hx₀.2) fun x hx_oo ↦ ?_
    simpa [sq] using sq_le_sq.mpr
      ((abs_eval_le_supNorm_Icc q ⟨hx_oo.1.le, hx_oo.2.le⟩).trans_eq hmax.symm)
  have h0 := hloc.hasDerivAt_eq_zero ((q.hasDerivAt x₀).mul (q.hasDerivAt x₀))
  have hqd : 2 * q.eval x₀ * q.derivative.eval x₀ = 0 := by linarith
  exact (mul_eq_zero.mp hqd).resolve_left (mul_ne_zero two_ne_zero hev0)

private lemma turan_Icc_supNorm_le_real_of_nonpos_max {q : ℝ[X]} {n : ℕ} (hq0 : q ≠ 0)
    (hq_sp : q.Splits) (hn : q.natDegree = n) (hn4 : 4 ≤ n)
    (hroots : ∀ r ∈ q.roots, r ∈ Set.Icc (-1 : ℝ) 1) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Icc (-1 : ℝ) 0)
    (hmax : |q.eval x₀| = supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.eval x)) :
    Real.sqrt n / 6 * supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.eval x) ≤
      supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.derivative.eval x) := by
  rcases eq_or_ne (q.eval x₀) 0 with hev0 | hev0
  · have hsup0 : supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.eval x) = 0 := by
      simpa [hev0] using hmax.symm
    rw [hsup0, mul_zero]; exact supNorm_nonneg _ _
  rcases hx₀.1.eq_or_lt with hx₀_eq | hx₀_gt
  · subst hx₀_eq
    exact turan_Icc_supNorm_le_real_of_eq_neg_one hq0 hq_sp hn hn4 hroots hev0 hmax
  · have hx₀_I : x₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨hx₀.1, hx₀.2.trans zero_le_one⟩
    have hn_pos : (0 : ℝ) < n := by positivity
    have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt n := by
      have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn4
      calc
        (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
    have hsqrt_pos : 0 < Real.sqrt n := by linarith
    have hcrit : q.derivative.eval x₀ = 0 :=
      eval_derivative_eq_zero_of_max_Ioo ⟨hx₀_gt, by linarith [hx₀.2]⟩ hev0 hmax
    let h : ℝ := 2 / Real.sqrt n
    have hh_pos : 0 < h := div_pos zero_lt_two hsqrt_pos
    have hh_le1 : h ≤ 1 := (div_le_one hsqrt_pos).mpr hsqrt_ge2
    have hy_I : x₀ + h ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx₀.1], by linarith [hx₀.2, hh_le1]⟩
    have hmvt_I := fun (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) (v : ℝ)
        (hv : v ∈ Set.Icc (-1 : ℝ) 1) ↦ abs_eval_sub_le_supNorm_derivative_mul q hu hv
    have h_inv : Real.sqrt n / 2 * h = 1 := by dsimp [h]; field_simp [hsqrt_pos.ne']
    by_cases hroot_sub : ∃ r ∈ Set.Icc x₀ (x₀ + h), q.eval r = 0
    · obtain ⟨r, hr_sub, hr_ev⟩ := hroot_sub
      have hr_I : r ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨by linarith [hx₀.1, hr_sub.1], by linarith [hr_sub.2, hy_I.2]⟩
      have hdist : |x₀ - r| ≤ h := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hr_sub.1])]; linarith [hr_sub.2]
      have h1 : supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.eval x) ≤
          supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.derivative.eval x) * h := by
        calc
          supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.eval x)
              = |q.eval x₀ - q.eval r| := by simp [hr_ev, hmax]
          _ ≤ supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.derivative.eval x) * |x₀ - r| :=
              hmvt_I x₀ hx₀_I r hr_I
          _ ≤ supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.derivative.eval x) * h :=
              mul_le_mul_of_nonneg_left hdist (supNorm_nonneg _ _)
      have h2 : Real.sqrt n / 2 * supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.eval x) ≤
          supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.derivative.eval x) := by
        calc
          Real.sqrt n / 2 * supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.eval x)
              ≤ Real.sqrt n / 2 *
                  (supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.derivative.eval x) * h) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.derivative.eval x) *
                (Real.sqrt n / 2 * h) := by ring
          _ = supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.derivative.eval x) := by
                rw [h_inv, mul_one]
      exact (mul_le_mul_of_nonneg_right (by linarith) (supNorm_nonneg _ _)).trans h2
    · push Not at hroot_sub
      by_cases hdrop : |q.eval (x₀ + h)| ≤ 1 / 2 * |q.eval x₀|
      · have hmvt := hmvt_I x₀ hx₀_I (x₀ + h) hy_I
        rw [show x₀ - (x₀ + h) = -h by ring, abs_neg, abs_of_pos hh_pos] at hmvt
        have h1 : 1 / 2 * supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.eval x) ≤
            supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.derivative.eval x) * h := by
          rw [← hmax]
          exact (by linarith [abs_sub_abs_le_abs_sub (q.eval x₀) (q.eval (x₀ + h))] :
            1 / 2 * |q.eval x₀| ≤ |q.eval x₀ - q.eval (x₀ + h)|).trans hmvt
        have h2 : Real.sqrt n / 4 * supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.eval x) ≤
            supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.derivative.eval x) := by
          calc
            Real.sqrt n / 4 * supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.eval x)
                = Real.sqrt n / 2 *
                    (1 / 2 * supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.eval x)) := by ring
            _ ≤ Real.sqrt n / 2 *
                  (supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.derivative.eval x) * h) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.derivative.eval x) *
                  (Real.sqrt n / 2 * h) := by ring
            _ = supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.derivative.eval x) := by
                  rw [h_inv, mul_one]
        exact (mul_le_mul_of_nonneg_right (by linarith) (supNorm_nonneg _ _)).trans h2
      · push Not at hdrop
        have hy_ne : q.eval (x₀ + h) ≠ 0 := hroot_sub (x₀ + h) ⟨by linarith, le_rfl⟩
        have hlog0 := hq_sp.eval_derivative_div_eval_of_ne_zero hev0
        rw [hcrit, zero_div] at hlog0
        have hlogy := hq_sp.eval_derivative_div_eval_of_ne_zero hy_ne
        have hdiff_log : -(q.derivative.eval (x₀ + h) / q.eval (x₀ + h)) =
            (q.roots.map fun r ↦ 1 / (x₀ - r) - 1 / (x₀ + h - r)).sum := by
          have heq_m : (q.roots.map fun r ↦ 1 / (x₀ - r) - 1 / (x₀ + h - r)).sum =
              (q.roots.map fun r ↦ 1 / (x₀ - r)).sum -
                (q.roots.map fun r ↦ 1 / (x₀ + h - r)).sum := by
            simp only [sub_eq_add_neg, Multiset.sum_map_add, Multiset.sum_map_neg]
          rw [heq_m, ← hlog0, hlogy, zero_sub]
        have hterm : ∀ r ∈ q.roots, h / 4 ≤ 1 / (x₀ - r) - 1 / (x₀ + h - r) := fun r hr ↦ by
          have hrI := hroots r hr
          have hr_ev : q.eval r = 0 := (mem_roots hq0).mp hr
          have hr_not_in : r < x₀ ∨ x₀ + h < r := by
            by_contra! hmem; exact hroot_sub r ⟨hmem.1, hmem.2⟩ hr_ev
          have hx0r : x₀ - r ≠ 0 := sub_ne_zero.mpr fun h ↦ hev0 (h ▸ hr_ev)
          have hyr : x₀ + h - r ≠ 0 := sub_ne_zero.mpr fun h ↦ hy_ne (h ▸ hr_ev)
          rw [show 1 / (x₀ - r) - 1 / (x₀ + h - r) = h / ((x₀ + h - r) * (x₀ - r)) by
            field_simp [hx0r, hyr]; ring]
          have hden : 0 < (x₀ + h - r) * (x₀ - r) ∧ (x₀ + h - r) * (x₀ - r) ≤ 4 := by
            rcases hr_not_in with hlt_r | hgt_r
            · exact ⟨mul_pos (by linarith) (by linarith),
                by nlinarith [hrI.1, hx₀.2, hy_I.2]⟩
            · rw [show (x₀ + h - r) * (x₀ - r) = (r - (x₀ + h)) * (r - x₀) by ring]
              exact ⟨mul_pos (by linarith) (by linarith),
                by nlinarith [hrI.2, hx₀.1, hy_I.1]⟩
          exact div_le_div_of_nonneg_left hh_pos.le hden.1 hden.2
        have hsum : (n : ℝ) * (h / 4) ≤ -(q.derivative.eval (x₀ + h) / q.eval (x₀ + h)) := by
          rw [hdiff_log]
          have hcard : q.roots.card = n := hq_sp.natDegree_eq_card_roots.symm.trans hn
          simpa [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hcard] using
            Multiset.sum_map_le_sum_map (fun _ ↦ h / 4)
              (fun r ↦ 1 / (x₀ - r) - 1 / (x₀ + h - r)) hterm
        have hnh : (n : ℝ) * (h / 4) = Real.sqrt n / 2 := by
          dsimp [h]; field_simp [hsqrt_pos.ne']; linarith [Real.mul_self_sqrt hn_pos.le]
        have hdiv : Real.sqrt n / 2 ≤ |q.derivative.eval (x₀ + h)| / |q.eval (x₀ + h)| :=
          hnh.symm.trans_le (hsum.trans ((neg_le_abs _).trans_eq (abs_div _ _)))
        have hpt : Real.sqrt n / 2 * |q.eval (x₀ + h)| ≤ |q.derivative.eval (x₀ + h)| :=
          (le_div_iff₀ (abs_pos.mpr hy_ne)).mp hdiv
        have hquarter : Real.sqrt n / 4 * supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.eval x) ≤
            supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.derivative.eval x) := by
          calc
            Real.sqrt n / 4 * supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.eval x)
                = Real.sqrt n / 2 * (1 / 2 * |q.eval x₀|) := by rw [← hmax]; ring
            _ ≤ Real.sqrt n / 2 * |q.eval (x₀ + h)| :=
                mul_le_mul_of_nonneg_left hdrop.le (by positivity)
            _ ≤ |q.derivative.eval (x₀ + h)| := hpt
            _ ≤ supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.derivative.eval x) :=
                abs_eval_le_supNorm_Icc q.derivative hy_I
        exact (mul_le_mul_of_nonneg_right (by linarith) (supNorm_nonneg _ _)).trans hquarter

/-- **Turán's inverse derivative inequality on `[-1, 1]` for split real polynomials**: if
`P : ℝ[X]` splits over `ℝ` with `P.natDegree = n` and all roots in `[-1, 1]`, then
`Real.sqrt n / 6 * ‖P‖_{[-1,1]} ≤ ‖P'‖_{[-1,1]}`. -/
theorem turan_Icc_supNorm_le_real {P : ℝ[X]} {n : ℕ} (hsp : P.Splits) (hn : P.natDegree = n)
    (hroots : ∀ r ∈ P.roots, r ∈ Set.Icc (-1 : ℝ) 1) :
    Real.sqrt n / 6 * supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval x) ≤
      supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x) := by
  rcases eq_or_ne P 0 with rfl | hP0
  · subst hn; simp
  by_cases hn0 : n = 0
  · subst hn0; simp [supNorm_nonneg]
  by_cases hn4 : n < 4
  · have hcard : 0 < P.roots.card := by
      rw [← hsp.natDegree_eq_card_roots, hn]; exact Nat.pos_of_ne_zero hn0
    obtain ⟨a, ha_mem⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
    have ha_ev : (P.map (algebraMap ℝ ℂ)).eval (a : ℂ) = 0 := by
      rw [eval_map, ← Complex.coe_algebraMap, P.eval₂_at_apply, (mem_roots hP0).mp ha_mem,
        map_zero]
    have hmvt := half_supNorm_Icc_le_supNorm_derivative_of_eval_eq_zero (hroots a ha_mem) ha_ev
    rw [derivative_map, supNorm_eval_map_ofReal, supNorm_eval_map_ofReal] at hmvt
    have hsqrt_le : Real.sqrt n / 6 ≤ 1 / 2 := by
      have hn9 : (n : ℝ) ≤ 3 ^ 2 := by exact_mod_cast (by omega : n ≤ 9)
      have hs3 : Real.sqrt n ≤ 3 :=
        (Real.sqrt_le_sqrt hn9).trans_eq (Real.sqrt_sq (by norm_num))
      linarith
    exact (mul_le_mul_of_nonneg_right hsqrt_le (supNorm_nonneg _ _)).trans hmvt
  · push Not at hn4
    obtain ⟨x₀, hx₀, hmax⟩ := exists_mem_Icc_abs_eval_eq_supNorm P (by norm_num : (-1 : ℝ) ≤ 1)
    rcases le_or_gt x₀ 0 with hx₀_le | hx₀_gt
    · exact turan_Icc_supNorm_le_real_of_nonpos_max hP0 hsp hn hn4 hroots ⟨hx₀.1, hx₀_le⟩ hmax
    · let Q : ℝ[X] := P.comp (-X)
      have hneg_img : (fun x : ℝ ↦ -x) '' Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := by
        ext y; simp only [Set.mem_image, Set.mem_Icc]
        exact ⟨fun ⟨_, hx, hxy⟩ ↦ ⟨by linarith, by linarith⟩,
          fun hy ↦ ⟨-y, ⟨by linarith, by linarith⟩, neg_neg y⟩⟩
      have hsup_Q : supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ Q.eval x) =
          supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval x) := by
        have himg := supNorm_image (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ -x) (fun x : ℝ ↦ P.eval x)
        rw [hneg_img] at himg
        exact (supNorm_congr fun x _ ↦ by simp [Q]).trans himg.symm
      have hQ_deriv : Q.derivative = -(P.derivative.comp (-X)) := by
        dsimp [Q]; rw [derivative_comp, derivative_neg, derivative_X]; ring
      have hsup_Qd : supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ Q.derivative.eval x) =
          supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x) := by
        have himg := supNorm_image (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ -x)
          (fun x : ℝ ↦ P.derivative.eval x)
        rw [hneg_img] at himg
        exact (supNorm_congr fun x _ ↦ by simp [hQ_deriv]).trans himg.symm
      have hQ_deg : Q.natDegree = n := by
        dsimp [Q]; rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one, hn]
      have hQ0 : Q ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hQ_deg; exact hn0 hQ_deg.symm
      have hP_fac : P = C P.leadingCoeff * (P.roots.map fun a ↦ X - C a).prod :=
        (C_leadingCoeff_mul_prod_multiset_X_sub_C hsp.natDegree_eq_card_roots.symm).symm
      have hQ_fac : Q = C (P.leadingCoeff * (-1 : ℝ) ^ n) *
          ((P.roots.map fun a ↦ -a).map fun b ↦ X - C b).prod := by
        have hstep : ∀ s : Multiset ℝ,
            ((s.map fun a ↦ X - C a).prod).comp (-X) =
              C ((-1 : ℝ) ^ s.card) * ((s.map fun a ↦ -a).map fun b ↦ X - C b).prod := by
          intro s
          induction s using Multiset.induction_on with
          | empty => simp
          | cons a t ih =>
            rw [Multiset.map_cons, Multiset.prod_cons, mul_comp, ih, sub_comp, X_comp, C_comp,
              Multiset.card_cons, pow_succ, C_mul, C_neg, C_1, Multiset.map_cons,
              Multiset.map_cons, Multiset.prod_cons, C_neg]; ring
        have hcard : P.roots.card = n := hsp.natDegree_eq_card_roots.symm.trans hn
        dsimp [Q]; conv_lhs => rw [hP_fac]
        rw [mul_comp, C_comp, hstep, hcard, C_mul]; ring
      have hQ_sp : Q.Splits := hQ_fac ▸ (Splits.C _).mul (splits_multiset_prod_X_sub_C _)
      have hQ_roots : ∀ r ∈ Q.roots, r ∈ Set.Icc (-1 : ℝ) 1 := fun r hr ↦ by
        have hev : Q.eval r = 0 := (mem_roots hQ0).mp hr
        simp only [Q, eval_comp, eval_neg, eval_X] at hev
        have hneg_r := hroots (-r) ((mem_roots hP0).mpr hev)
        exact ⟨by linarith [hneg_r.2], by linarith [hneg_r.1]⟩
      have hQ_max : |Q.eval (-x₀)| = supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ Q.eval x) := by
        rw [hsup_Q]; simpa [Q] using hmax
      rw [← hsup_Q, ← hsup_Qd]
      exact turan_Icc_supNorm_le_real_of_nonpos_max hQ0 hQ_sp hQ_deg hn4 hQ_roots
        ⟨by linarith [hx₀.2], by linarith⟩ hQ_max

/-- **Turán's inverse derivative inequality on `[-1, 1]`**: if `P : ℂ[X]` has `P.natDegree = n`
and all complex roots of `P` lie on the real segment `[-1, 1]`, then
`Real.sqrt n / 6 * ‖P‖_{[-1,1]} ≤ ‖P'‖_{[-1,1]}`. -/
theorem turan_Icc_supNorm_le {P : ℂ[X]} {n : ℕ} (hn : P.natDegree = n)
    (hroots : ∀ z ∈ P.rootSet ℂ, z ∈ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :
    Real.sqrt n / 6 * supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ)) ≤
      supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) := by
  rcases eq_or_ne P 0 with rfl | hP0
  · subst hn; simp
  · let s_real : Multiset ℝ := P.roots.map Complex.re
    let q : ℝ[X] := (s_real.map fun r ↦ X - C r).prod
    have hz_real : ∀ z ∈ P.roots, ((z.re : ℝ) : ℂ) = z ∧ z.re ∈ Set.Icc (-1 : ℝ) 1 := by
      intro z hz
      rcases hroots z ((mem_rootSet_of_ne hP0).mpr (by simpa using (mem_roots hP0).mp hz)) with
        ⟨x, hx, rfl⟩
      exact ⟨by simp, by simpa using hx⟩
    have hmap_q : q.map (algebraMap ℝ ℂ) = (P.roots.map fun z ↦ X - C z).prod := by
      dsimp [q, s_real]
      rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun z hz ↦ by simp [(hz_real z hz).1])
    have hP_eq : P = C P.leadingCoeff * q.map (algebraMap ℝ ℂ) := by
      rw [hmap_q]
      exact (C_leadingCoeff_mul_prod_multiset_X_sub_C
        (IsAlgClosed.splits P).natDegree_eq_card_roots.symm).symm
    have hPd_eq : P.derivative = C P.leadingCoeff * q.derivative.map (algebraMap ℝ ℂ) := by
      conv_lhs => rw [hP_eq]
      rw [derivative_C_mul, derivative_map]
    have hsup_P : supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ)) =
        ‖P.leadingCoeff‖ * supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.eval x) := by
      have hc : supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ)) =
          supNorm (Set.Icc (-1 : ℝ) 1)
            (fun x : ℝ ↦ P.leadingCoeff * (q.map (algebraMap ℝ ℂ)).eval (x : ℂ)) :=
        supNorm_congr fun x _ ↦ congrArg norm (by conv_lhs => rw [hP_eq]; rw [eval_mul, eval_C])
      rw [hc, supNorm_const_mul, supNorm_eval_map_ofReal]
    have hsup_Pd : supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) =
        ‖P.leadingCoeff‖ * supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.derivative.eval x) := by
      have hc : supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) =
          supNorm (Set.Icc (-1 : ℝ) 1)
            (fun x : ℝ ↦ P.leadingCoeff * (q.derivative.map (algebraMap ℝ ℂ)).eval (x : ℂ)) :=
        supNorm_congr fun x _ ↦
          congrArg norm (by conv_lhs => rw [hPd_eq]; rw [eval_mul, eval_C])
      rw [hc, supNorm_const_mul, supNorm_eval_map_ofReal]
    have hq_sp : q.Splits := splits_multiset_prod_X_sub_C s_real
    have hq_deg : q.natDegree = n := by
      dsimp [q, s_real]
      rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map,
        ← (IsAlgClosed.splits P).natDegree_eq_card_roots, hn]
    have hq_roots : ∀ r ∈ q.roots, r ∈ Set.Icc (-1 : ℝ) 1 := by
      dsimp [q, s_real]; rw [roots_multiset_prod_X_sub_C]
      intro r hr; rcases Multiset.mem_map.mp hr with ⟨z, hz, rfl⟩; exact (hz_real z hz).2
    have hreal := turan_Icc_supNorm_le_real hq_sp hq_deg hq_roots
    rw [hsup_P, hsup_Pd]
    calc
      Real.sqrt n / 6 * (‖P.leadingCoeff‖ * supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.eval x))
          = ‖P.leadingCoeff‖ *
              (Real.sqrt n / 6 * supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.eval x)) := by ring
      _ ≤ ‖P.leadingCoeff‖ * supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ q.derivative.eval x) :=
          mul_le_mul_of_nonneg_left hreal (norm_nonneg _)

end PolySection3

end Papers.arxiv_1909_10118

end

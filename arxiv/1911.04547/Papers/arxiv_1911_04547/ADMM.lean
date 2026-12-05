module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Baumann, Sara Grundel, Philipp
   Sauerteig, and Karl Worthmann, "Surrogate Models in Bidirectional Optimization of Coupled
   Microgrids", arXiv:1911.04547 (v1), https://arxiv.org/abs/1911.04547. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md. -/
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Papers.arxiv_1911_04547.LowerModel
import PaperLib.Optimization.Convex.FenchelRockafellar
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
/-!
# Distributed Lower-Level ADMM and Convergence (`arXiv:1911.04547`)

Formalization of Section 3.2 of Baumann, Grundel, Sauerteig, and Worthmann (`arXiv:1911.04547v1`):
consensus splitting (Eq. (9)), augmented Lagrangian `\mathcal{L}_\rho` and primal–dual saddle
points, three-step ADMM (Eq. (10)) via `TauCeti.proximalMap`, explicit `a`-update for `lowerCost`,
global convergence under convexity and strict convexity (Theorem 1), dual uniqueness under
differentiability, and instantiation on Eq. (6).

## Main declarations

`admmFeasibleSet`, `admmOptimalValue`, `IsAdmmPrimalOptimal`, `admmAugLagrangian`,
`IsAdmmSaddlePoint`, `IsAdmmDualOptimal`, `exists_isAdmmSaddlePoint`, `admmStepZ`, `admmStepA`,
`admmStepA_lowerCost_eq`, `admmStepLam`, `admmStep`, `admmIter`, `admmLyapunov`,
`admm_converges_of_convexOn`, `thm_ADMM`, `isAdmmSaddlePoint_lam_eq_inv_card_smul_gradient`,
`existsUnique_isAdmmDualOptimal_of_differentiable`, `lowerProblem_admm_converges`,
`paperBatteryMean_admm_converges`.

## Source correspondence

In `arxiv-version.tex` (`arXiv:1911.04547v1`, Section 3.2): Eq. (9) (lines 408–416), augmented
Lagrangian (line 420), Eq. (10) (lines 425–433), and Theorem 1 (lines 439–449).
-/

public section

noncomputable section

namespace Papers.arxiv_1911_04547

open Filter Set Topology BigOperators
open scoped InnerProductSpace ENNReal NNReal Gradient

/-! ### Grid inner product, squared Euclidean norm, and helper lemmas -/

section GridHelpers

/-- Sum of coordinatewise dot products `∑ i, dotProduct (u i) (v i)`. -/
@[expose] def gridDot {I N : ℕ} (u v : Fin I → Fin N → ℝ) : ℝ := ∑ i : Fin I, dotProduct (u i) (v i)
/-- Definitional identity for `Papers.arxiv_1911_04547.gridDot`. -/
theorem gridDot_def {I N : ℕ} (u v : Fin I → Fin N → ℝ) :
    gridDot u v = ∑ i : Fin I, dotProduct (u i) (v i) := rfl
/-- Pointwise evaluation of `Papers.arxiv_1911_04547.gridDot`. -/
@[simp, grind =] lemma gridDot_apply {I N : ℕ} (u v : Fin I → Fin N → ℝ) :
    gridDot u v = ∑ i : Fin I, ∑ n : Fin N, u i n * v i n := rfl
/-- Squared Euclidean norm `∑ i, ∑ n, (u i n) ^ 2` across `I` subsystems over horizon `N`. -/
@[expose]
def gridNormSq {I N : ℕ} (u : Fin I → Fin N → ℝ) : ℝ := ∑ i : Fin I, ∑ n : Fin N, (u i n) ^ 2
/-- Definitional identity for `Papers.arxiv_1911_04547.gridNormSq`. -/
theorem gridNormSq_def {I N : ℕ} (u : Fin I → Fin N → ℝ) :
    gridNormSq u = ∑ i : Fin I, ∑ n : Fin N, (u i n) ^ 2 := rfl
/-- Pointwise evaluation of `Papers.arxiv_1911_04547.gridNormSq`. -/
@[simp, grind =] lemma gridNormSq_apply {I N : ℕ} (u : Fin I → Fin N → ℝ) :
    gridNormSq u = ∑ i : Fin I, ∑ n : Fin N, (u i n) ^ 2 := rfl
/-- Nonnegativity of `Papers.arxiv_1911_04547.gridNormSq`. -/
theorem gridNormSq_nonneg {I N : ℕ} (u : Fin I → Fin N → ℝ) : 0 ≤ gridNormSq u :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- `gridNormSq u = 0` iff `u = 0`. -/
theorem gridNormSq_eq_zero_iff {I N : ℕ} (u : Fin I → Fin N → ℝ) : gridNormSq u = 0 ↔ u = 0 := by
  rw [gridNormSq_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h ↦ funext fun i ↦ funext fun n ↦ sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ sq_nonneg (u i m)).mp
      (h i (Finset.mem_univ i)) n (Finset.mem_univ n)), fun h i _ ↦ by subst h; simp⟩

private lemma two_mul_gridDot_polar {I N : ℕ} (u' u uStar : Fin I → Fin N → ℝ) :
    2 * gridDot (u' - uStar) (u' - u) =
      gridNormSq (u' - uStar) - gridNormSq (u - uStar) + gridNormSq (u' - u) := by
  simp only [gridDot_apply, gridNormSq_apply, Pi.sub_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma gridNormSq_smul {I N : ℕ} (c : ℝ) (u : Fin I → Fin N → ℝ) :
    gridNormSq (c • u) = c ^ 2 * gridNormSq u := by
  simp only [gridNormSq_apply, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
private lemma norm_le_sqrt_gridNormSq {I N : ℕ} (u : Fin I → Fin N → ℝ) :
    ‖u‖ ≤ √(gridNormSq u) := by
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]; intro i
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]; intro n
  rw [Real.norm_eq_abs]; refine Real.le_sqrt_of_sq_le ?_; rw [sq_abs]
  exact (Finset.single_le_sum (fun m _ ↦ sq_nonneg (u i m)) (Finset.mem_univ n)).trans
    (Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun m _ ↦ sq_nonneg (u j m))
      (Finset.mem_univ i))
private lemma tendsto_of_gridNormSq_tendsto_zero {I N : ℕ} {f : ℕ → Fin I → Fin N → ℝ}
    {x : Fin I → Fin N → ℝ} (h : Tendsto (fun l ↦ gridNormSq (f l - x)) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 x) := by
  rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro n
  have hsq : Tendsto (fun l ↦ (f l i n - x i n) ^ 2) atTop (𝓝 0) := squeeze_zero
    (fun _ ↦ sq_nonneg _) (fun l ↦ (Finset.single_le_sum (fun m _ ↦ sq_nonneg (f l i m - x i m))
      (Finset.mem_univ n)).trans (Finset.single_le_sum
      (fun j _ ↦ Finset.sum_nonneg fun m _ ↦ sq_nonneg (f l j m - x j m)) (Finset.mem_univ i))) h
  exact tendsto_iff_norm_sub_tendsto_zero.mpr <| by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
private lemma tendsto_sub_of_mul_gridNormSq_le {I N : ℕ} {c : ℝ} (hc : 0 < c)
    {u : ℕ → Fin I → Fin N → ℝ} {x : Fin I → Fin N → ℝ} {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) (hle : ∀ l, c * gridNormSq (u l - x) ≤ b l) :
    Tendsto u atTop (𝓝 x) :=
  tendsto_of_gridNormSq_tendsto_zero <| squeeze_zero (fun _ ↦ gridNormSq_nonneg _) (fun l ↦ by
    calc gridNormSq (u l - x) = c⁻¹ * (c * gridNormSq (u l - x)) :=
          (inv_mul_cancel_left₀ hc.ne' _).symm
      _ ≤ c⁻¹ * b l := mul_le_mul_of_nonneg_left (hle l) (inv_nonneg.mpr hc.le))
    (by simpa only [mul_zero] using hb.const_mul c⁻¹)

private lemma tendsto_gridNormSq_of_tendsto {I N : ℕ} {f : ℕ → Fin I → Fin N → ℝ}
    {x : Fin I → Fin N → ℝ} (h : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun l ↦ gridNormSq (f l - x)) atTop (𝓝 0) := by
  have hcont : Continuous (fun u : Fin I → Fin N → ℝ ↦ ∑ i : Fin I, ∑ n : Fin N, (u i n) ^ 2) :=
    by fun_prop
  simpa only [Function.comp_def, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, gridNormSq_apply] using
    (hcont.tendsto 0).comp (by simpa only [sub_self] using h.sub (tendsto_const_nhds (x := x)))

private lemma continuous_mgAvg_local {I N : ℕ} :
    Continuous (mgAvg : (Fin I → Fin N → ℝ) → Fin N → ℝ) :=
  continuous_pi fun _ ↦ by simp only [mgAvg_apply]; fun_prop
private lemma mgAvg_add_local {I N : ℕ} (u v : Fin I → Fin N → ℝ) :
    mgAvg (u + v) = mgAvg u + mgAvg v := by
  ext n; simp only [mgAvg_apply, Pi.add_apply, Finset.sum_add_distrib, mul_add]
private lemma mgAvg_smul_local {I N : ℕ} (c : ℝ) (u : Fin I → Fin N → ℝ) :
    mgAvg (c • u) = c • mgAvg u := by
  ext n; simp only [mgAvg_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring
private def mgAvgLinearLocal (I N : ℕ) : (Fin I → Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
  ⟨⟨mgAvg, mgAvg_add_local⟩, mgAvg_smul_local⟩
private lemma continuous_of_convexOn_univ {N : ℕ} {g : (Fin N → ℝ) → ℝ}
    (hg : ConvexOn ℝ Set.univ g) : Continuous g :=
  continuousOn_univ.mp (hg.continuousOn isOpen_univ)
private def gridToEucl {I N : ℕ} (z : Fin I → Fin N → ℝ) : EuclideanSpace ℝ (Fin I × Fin N) :=
  WithLp.toLp 2 fun p : Fin I × Fin N ↦ z p.1 p.2
private def euclToGrid {I N : ℕ} (x : EuclideanSpace ℝ (Fin I × Fin N)) : Fin I → Fin N → ℝ :=
  fun i n ↦ x (i, n)
private lemma euclToGrid_gridToEucl {I N : ℕ} (z : Fin I → Fin N → ℝ) :
    euclToGrid (gridToEucl z) = z := rfl
private lemma inner_gridToEucl {I N : ℕ} (u v : Fin I → Fin N → ℝ) :
    ⟪gridToEucl u, gridToEucl v⟫_ℝ = gridDot u v := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, gridDot_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma convex_epigraph_indicator {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) : Convex ℝ {p : E × ℝ |
      @ite EReal (p.1 ∈ S) (Classical.propDecidable _) ((0 : ℝ) : EReal) ⊤ ≤ p.2} := by
  classical intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp₁ hp₂ ⊢
  by_cases h1 : p₁.1 ∈ S <;> by_cases h2 : p₂.1 ∈ S
  · simp only [h1, h2, ↓reduceIte, EReal.coe_le_coe_iff] at hp₁ hp₂
    simp only [hS h1 h2 ha hb hab, ↓reduceIte, EReal.coe_le_coe_iff]; nlinarith
  · simp [h2] at hp₂
  · simp [h1] at hp₁
  · simp [h1] at hp₁

end GridHelpers

/-! ### Problem Eq. (9) and equivalence with Eq. (6) -/

section AdmmProblem

/-- Feasible set `{(z, a) | (∀ i, z i ∈ D i) ∧ z = a}` for Eq. (9). -/
@[expose] def admmFeasibleSet {I N : ℕ} (D : Fin I → Set (Fin N → ℝ)) :
    Set ((Fin I → Fin N → ℝ) × (Fin I → Fin N → ℝ)) := {p | (∀ i, p.1 i ∈ D i) ∧ p.1 = p.2}
/-- Definitional identity for `Papers.arxiv_1911_04547.admmFeasibleSet`. -/
theorem admmFeasibleSet_def {I N : ℕ} (D : Fin I → Set (Fin N → ℝ)) :
    admmFeasibleSet D = {p | (∀ i, p.1 i ∈ D i) ∧ p.1 = p.2} := rfl
/-- Membership characterization for `Papers.arxiv_1911_04547.admmFeasibleSet`. -/
@[simp, grind =] theorem mem_admmFeasibleSet_iff {I N : ℕ} (D : Fin I → Set (Fin N → ℝ))
    (p : (Fin I → Fin N → ℝ) × (Fin I → Fin N → ℝ)) :
    p ∈ admmFeasibleSet D ↔ (∀ i, p.1 i ∈ D i) ∧ p.1 = p.2 := Iff.rfl
/-- Optimal objective value `g⋆` of Eq. (9). -/
@[expose] def admmOptimalValue {I N : ℕ} (D : Fin I → Set (Fin N → ℝ)) (g : (Fin N → ℝ) → ℝ) : ℝ :=
  sInf ((fun p ↦ g (mgAvg p.2)) '' admmFeasibleSet D)
/-- Definitional identity for `Papers.arxiv_1911_04547.admmOptimalValue`. -/
theorem admmOptimalValue_def {I N : ℕ} (D : Fin I → Set (Fin N → ℝ)) (g : (Fin N → ℝ) → ℝ) :
    admmOptimalValue D g = sInf ((fun p ↦ g (mgAvg p.2)) '' admmFeasibleSet D) := rfl
/-- Optimality predicate for a primal pair `(z, a)` in Eq. (9). -/
@[expose] def IsAdmmPrimalOptimal {I N : ℕ} (D : Fin I → Set (Fin N → ℝ)) (g : (Fin N → ℝ) → ℝ)
    (z a : Fin I → Fin N → ℝ) : Prop :=
  (z, a) ∈ admmFeasibleSet D ∧ ∀ z' a', (z', a') ∈ admmFeasibleSet D → g (mgAvg a) ≤ g (mgAvg a')
/-- Definitional identity for `Papers.arxiv_1911_04547.IsAdmmPrimalOptimal`. -/
theorem isAdmmPrimalOptimal_def {I N : ℕ} (D : Fin I → Set (Fin N → ℝ)) (g : (Fin N → ℝ) → ℝ)
    (z a : Fin I → Fin N → ℝ) : IsAdmmPrimalOptimal D g z a = ((z, a) ∈ admmFeasibleSet D ∧
      ∀ z' a', (z', a') ∈ admmFeasibleSet D → g (mgAvg a) ≤ g (mgAvg a')) := rfl
/-- Characterization of `Papers.arxiv_1911_04547.IsAdmmPrimalOptimal`. -/
@[simp, grind =] theorem isAdmmPrimalOptimal_iff {I N : ℕ} (D : Fin I → Set (Fin N → ℝ))
    (g : (Fin N → ℝ) → ℝ) (z a : Fin I → Fin N → ℝ) : IsAdmmPrimalOptimal D g z a ↔
      (z, a) ∈ admmFeasibleSet D ∧
        ∀ z' a', (z', a') ∈ admmFeasibleSet D → g (mgAvg a) ≤ g (mgAvg a') := Iff.rfl
/-- Any primal optimal pair `(z, a)` attains `admmOptimalValue D g`. -/
theorem admmOptimalValue_eq_of_isAdmmPrimalOptimal {I N : ℕ} {D : Fin I → Set (Fin N → ℝ)}
    {g : (Fin N → ℝ) → ℝ} {z a : Fin I → Fin N → ℝ} (hopt : IsAdmmPrimalOptimal D g z a) :
    admmOptimalValue D g = g (mgAvg a) := by
  rw [admmOptimalValue_def]
  exact le_antisymm (csInf_le ⟨g (mgAvg a), by rintro _ ⟨⟨z', a'⟩, hp, rfl⟩; exact hopt.2 z' a' hp⟩
    ⟨(z, a), hopt.1, rfl⟩) (le_csInf ⟨g (mgAvg a), ⟨(z, a), hopt.1, rfl⟩⟩
    (by rintro _ ⟨⟨z', a'⟩, hp, rfl⟩; exact hopt.2 z' a' hp))
/-- Equivalence between primal optimality of Eq. (9) with `g = lowerCost zetaBar`
and Eq. (6). -/
theorem isAdmmPrimalOptimal_lowerCost_iff_isLowerOptimal {I N : ℕ}
    (params : Fin I → BatteryParams) (x0 : Fin I → ℝ) (w : Fin I → Fin N → ℝ)
    (zetaBar : Fin N → ℝ) (z a : Fin I → Fin N → ℝ) :
    IsAdmmPrimalOptimal (fun i ↦ feasibleOutputSet (params i) (x0 i) (w i))
        (lowerCost zetaBar) z a ↔ z = a ∧ IsLowerOptimal params x0 w zetaBar z := by
  simp only [isAdmmPrimalOptimal_iff, mem_admmFeasibleSet_iff, isLowerOptimal_iff,
    mem_mgFeasibleSet_iff]
  exact ⟨fun ⟨⟨hz, rfl⟩, hmin⟩ ↦ ⟨rfl, hz, fun y hy ↦ hmin y y ⟨hy, rfl⟩⟩,
    fun ⟨rfl, hz, hmin⟩ ↦ ⟨⟨hz, rfl⟩, by rintro z' a' ⟨hz', rfl⟩; exact hmin z' hz'⟩⟩

end AdmmProblem

/-! ### Augmented Lagrangian `\mathcal{L}_\rho`, saddle points, and dual existence -/

section AugLagrangianAndSaddle

/-- Augmented Lagrangian `\mathcal{L}_\rho(z, a, \lambda)` for Eq. (9). -/
@[expose] def admmAugLagrangian {I N : ℕ} (g : (Fin N → ℝ) → ℝ) (rho : ℝ)
    (z a lam : Fin I → Fin N → ℝ) : ℝ := g (mgAvg a) +
  ∑ i : Fin I, (dotProduct (lam i) (z i - a i) + (rho / 2) * ∑ n : Fin N, (z i n - a i n) ^ 2)
/-- Definitional identity for `Papers.arxiv_1911_04547.admmAugLagrangian`. -/
theorem admmAugLagrangian_def {I N : ℕ} (g : (Fin N → ℝ) → ℝ) (rho : ℝ)
    (z a lam : Fin I → Fin N → ℝ) : admmAugLagrangian g rho z a lam = g (mgAvg a) + ∑ i : Fin I,
      (dotProduct (lam i) (z i - a i) + (rho / 2) * ∑ n : Fin N, (z i n - a i n) ^ 2) := rfl
/-- Pointwise evaluation of `Papers.arxiv_1911_04547.admmAugLagrangian`. -/
@[simp, grind =] lemma admmAugLagrangian_apply {I N : ℕ} (g : (Fin N → ℝ) → ℝ) (rho : ℝ)
    (z a lam : Fin I → Fin N → ℝ) : admmAugLagrangian g rho z a lam = g (mgAvg a) + ∑ i : Fin I,
      (dotProduct (lam i) (z i - a i) + (rho / 2) * ∑ n : Fin N, (z i n - a i n) ^ 2) := rfl
/-- On consensus pairs `z = a`, the augmented Lagrangian reduces to `g (mgAvg z)`. -/
theorem admmAugLagrangian_self {I N : ℕ} (g : (Fin N → ℝ) → ℝ) (rho : ℝ)
    (z lam : Fin I → Fin N → ℝ) : admmAugLagrangian g rho z z lam = g (mgAvg z) := by simp
/-- At `rho = 0`, the augmented Lagrangian reduces to the ordinary Lagrangian. -/
theorem admmAugLagrangian_zero {I N : ℕ} (g : (Fin N → ℝ) → ℝ)
    (z a lam : Fin I → Fin N → ℝ) :
    admmAugLagrangian g 0 z a lam = g (mgAvg a) + ∑ i : Fin I, dotProduct (lam i) (z i - a i) := by
  simp

/-- Primal–dual saddle point predicate for Eq. (9). -/
@[expose] def IsAdmmSaddlePoint {I N : ℕ} (D : Fin I → Set (Fin N → ℝ)) (g : (Fin N → ℝ) → ℝ)
    (zStar aStar lamStar : Fin I → Fin N → ℝ) : Prop :=
  (∀ i, zStar i ∈ D i) ∧ zStar = aStar ∧
    (∀ i, ∀ w ∈ D i, 0 ≤ dotProduct (lamStar i) (w - zStar i)) ∧
    (∀ a, g (mgAvg aStar) + ∑ i, dotProduct (lamStar i) (a i - aStar i) ≤ g (mgAvg a))
/-- Definitional identity for `Papers.arxiv_1911_04547.IsAdmmSaddlePoint`. -/
theorem isAdmmSaddlePoint_def {I N : ℕ} (D : Fin I → Set (Fin N → ℝ)) (g : (Fin N → ℝ) → ℝ)
    (zStar aStar lamStar : Fin I → Fin N → ℝ) : IsAdmmSaddlePoint D g zStar aStar lamStar =
      ((∀ i, zStar i ∈ D i) ∧ zStar = aStar ∧
        (∀ i, ∀ w ∈ D i, 0 ≤ dotProduct (lamStar i) (w - zStar i)) ∧
        (∀ a, g (mgAvg aStar) + ∑ i, dotProduct (lamStar i) (a i - aStar i) ≤ g (mgAvg a))) := rfl
/-- Characterization of `Papers.arxiv_1911_04547.IsAdmmSaddlePoint`. -/
@[simp, grind =] theorem isAdmmSaddlePoint_iff {I N : ℕ} (D : Fin I → Set (Fin N → ℝ))
    (g : (Fin N → ℝ) → ℝ) (zStar aStar lamStar : Fin I → Fin N → ℝ) :
    IsAdmmSaddlePoint D g zStar aStar lamStar ↔ (∀ i, zStar i ∈ D i) ∧ zStar = aStar ∧
      (∀ i, ∀ w ∈ D i, 0 ≤ dotProduct (lamStar i) (w - zStar i)) ∧
      (∀ a, g (mgAvg aStar) + ∑ i, dotProduct (lamStar i) (a i - aStar i) ≤ g (mgAvg a)) :=
  Iff.rfl

private lemma isAdmmSaddlePoint_minMax_of_nonneg {I N : ℕ} {D : Fin I → Set (Fin N → ℝ)}
    {g : (Fin N → ℝ) → ℝ} {rho : ℝ} (hrho : 0 ≤ rho) {zStar aStar lamStar : Fin I → Fin N → ℝ}
    (hsad : IsAdmmSaddlePoint D g zStar aStar lamStar) : (∀ i, zStar i ∈ D i) ∧
      (∀ lam, admmAugLagrangian g rho zStar aStar lam ≤ admmAugLagrangian g rho zStar aStar lamStar)
      ∧ (∀ z a, (∀ i, z i ∈ D i) →
        admmAugLagrangian g rho zStar aStar lamStar ≤ admmAugLagrangian g rho z a lamStar) := by
  rcases hsad with ⟨hzD, rfl, hvarZ, hsubA⟩; refine ⟨hzD, fun _ ↦ by simp, fun z a hz ↦ ?_⟩
  rw [admmAugLagrangian_self, admmAugLagrangian_apply]
  have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hvarZ i (z i) (hz i)
  have h2 := hsubA a
  have hsplit : ∑ i : Fin I, dotProduct (lamStar i) (z i - a i) =
      ∑ i : Fin I, dotProduct (lamStar i) (z i - zStar i) -
        ∑ i : Fin I, dotProduct (lamStar i) (a i - zStar i) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← dotProduct_sub]; congr 1; ext n; simp only [Pi.sub_apply]; ring
  have hpen : 0 ≤ ∑ i : Fin I, (rho / 2) * ∑ n : Fin N, (z i n - a i n) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Finset.sum_add_distrib, hsplit]; linarith
private lemma zStar_eq_aStar_of_dual_max {I N : ℕ} {g : (Fin N → ℝ) → ℝ} {rho : ℝ}
    {zStar aStar lamStar : Fin I → Fin N → ℝ}
    (hmax : ∀ lam, admmAugLagrangian g rho zStar aStar lam ≤
      admmAugLagrangian g rho zStar aStar lamStar) : zStar = aStar := by
  have h0 := hmax (lamStar + (zStar - aStar))
  simp only [admmAugLagrangian_apply, Finset.sum_add_distrib] at h0
  have hdiff : ∑ i : Fin I, dotProduct ((lamStar + (zStar - aStar)) i) (zStar i - aStar i) -
      ∑ i : Fin I, dotProduct (lamStar i) (zStar i - aStar i) = gridNormSq (zStar - aStar) := by
    rw [← Finset.sum_sub_distrib, gridNormSq_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
      simp [Pi.add_apply, Pi.sub_apply, dotProduct, add_mul, Finset.sum_add_distrib, sq]
  exact sub_eq_zero.mp ((gridNormSq_eq_zero_iff _).mp
    (le_antisymm (by linarith) (gridNormSq_nonneg _)))
private lemma sum_update_aug_terms {I N : ℕ} [DecidableEq (Fin I)] (rho : ℝ)
    (lamStar zStar : Fin I → Fin N → ℝ) (i : Fin I) (wt : Fin N → ℝ) :
    ∑ j : Fin I, (dotProduct (lamStar j) (Function.update zStar i wt j - zStar j) +
        (rho / 2) * ∑ n : Fin N, (Function.update zStar i wt j n - zStar j n) ^ 2) =
      dotProduct (lamStar i) (wt - zStar i) + (rho / 2) * ∑ n : Fin N, (wt n - zStar i n) ^ 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, (dotProduct (lamStar j)
      (Function.update zStar i wt j - zStar j) + (rho / 2) *
      ∑ n : Fin N, (Function.update zStar i wt j n - zStar j n) ^ 2) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [Function.update, Finset.ne_of_mem_erase hj]
  rw [hrest, add_zero, Function.update_self]
private lemma nonneg_of_pos_linear_quad {a c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ a + t * c) : 0 ≤ a := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; let t : ℝ := min 1 (ε / (c + 1))
  have ht0 : 0 < t := lt_min zero_lt_one (div_pos hε (by linarith))
  have htc : t * c ≤ ε := (mul_le_mul_of_nonneg_left (by linarith : c ≤ c + 1) ht0.le).trans
    ((mul_le_mul_of_nonneg_right (min_le_right 1 (ε / (c + 1))) (by linarith : 0 ≤ c + 1)).trans_eq
      (div_mul_cancel₀ ε (by linarith : c + 1 ≠ 0)))
  linarith [h t ht0 (min_le_left 1 (ε / (c + 1)))]
/-- Primal part `(zStar, aStar)` of any saddle point is primal optimal for Eq. (9). -/
theorem IsAdmmSaddlePoint.isAdmmPrimalOptimal {I N : ℕ} {D : Fin I → Set (Fin N → ℝ)}
    {g : (Fin N → ℝ) → ℝ} {zStar aStar lamStar : Fin I → Fin N → ℝ}
    (hsad : IsAdmmSaddlePoint D g zStar aStar lamStar) : IsAdmmPrimalOptimal D g zStar aStar := by
  have hmin := (isAdmmSaddlePoint_minMax_of_nonneg le_rfl hsad).2.2
  refine ⟨⟨hsad.1, hsad.2.1⟩, fun z' a' hp ↦ ?_⟩
  have hle := hmin z' a' hp.1; have ha' : z' = a' := hp.2
  rwa [hsad.2.1, ha', admmAugLagrangian_self, admmAugLagrangian_self] at hle

/-- At `rho = 0`, `IsAdmmSaddlePoint` is unconditionally equivalent to being a primal–dual
saddle point of `admmAugLagrangian g 0`. -/
theorem isAdmmSaddlePoint_iff_minMax_zero {I N : ℕ} (D : Fin I → Set (Fin N → ℝ))
    (g : (Fin N → ℝ) → ℝ) (zStar aStar lamStar : Fin I → Fin N → ℝ) :
    IsAdmmSaddlePoint D g zStar aStar lamStar ↔ (∀ i, zStar i ∈ D i) ∧
      (∀ lam, admmAugLagrangian g 0 zStar aStar lam ≤ admmAugLagrangian g 0 zStar aStar lamStar) ∧
      (∀ z a, (∀ i, z i ∈ D i) →
        admmAugLagrangian g 0 zStar aStar lamStar ≤ admmAugLagrangian g 0 z a lamStar) := by
  classical refine ⟨isAdmmSaddlePoint_minMax_of_nonneg le_rfl, fun ⟨hzD, hmax, hmin⟩ ↦ ?_⟩
  have heq : zStar = aStar := zStar_eq_aStar_of_dual_max hmax
  refine ⟨hzD, heq, fun i w hw ↦ ?_, fun a ↦ ?_⟩
  · have h := hmin (Function.update zStar i w) aStar fun j ↦ by
      by_cases hij : j = i
      · subst hij; simpa using hw
      · simpa [hij] using hzD j
    rw [← heq, admmAugLagrangian_self, admmAugLagrangian_apply, sum_update_aug_terms] at h
    simp only [zero_div, zero_mul, add_zero] at h; linarith
  · have h := hmin zStar a hzD; rw [heq, admmAugLagrangian_self, admmAugLagrangian_zero] at h
    have hneg : ∑ i : Fin I, dotProduct (lamStar i) (aStar i - a i) =
        -∑ i : Fin I, dotProduct (lamStar i) (a i - aStar i) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← dotProduct_neg]; congr 1; ext n; simp only [Pi.neg_apply, Pi.sub_apply]; ring
    rw [hneg] at h; linarith

/-- Under convexity of `D i` and `g`, `IsAdmmSaddlePoint` is equivalent to being a primal–dual
saddle point of `admmAugLagrangian g rho` for every `0 ≤ rho`. -/
theorem isAdmmSaddlePoint_iff_minMax {I N : ℕ} {D : Fin I → Set (Fin N → ℝ)}
    {g : (Fin N → ℝ) → ℝ} (hD : ∀ i, Convex ℝ (D i)) (hg : ConvexOn ℝ Set.univ g)
    {rho : ℝ} (hrho : 0 ≤ rho) (zStar aStar lamStar : Fin I → Fin N → ℝ) :
    IsAdmmSaddlePoint D g zStar aStar lamStar ↔ (∀ i, zStar i ∈ D i) ∧
      (∀ lam, admmAugLagrangian g rho zStar aStar lam ≤
        admmAugLagrangian g rho zStar aStar lamStar) ∧
      (∀ z a, (∀ i, z i ∈ D i) →
        admmAugLagrangian g rho zStar aStar lamStar ≤ admmAugLagrangian g rho z a lamStar) := by
  classical refine ⟨isAdmmSaddlePoint_minMax_of_nonneg hrho, fun ⟨hzD, hmax, hmin⟩ ↦ ?_⟩
  have heq : zStar = aStar := zStar_eq_aStar_of_dual_max hmax
  refine ⟨hzD, heq, fun i w hw ↦ nonneg_of_pos_linear_quad
      (c := (rho / 2) * ∑ n : Fin N, (w n - zStar i n) ^ 2)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      fun t ht0 ht1 ↦ ?_, fun a ↦ ?_⟩
  · let wt : Fin N → ℝ := (1 - t) • zStar i + t • w
    have hwt : wt ∈ D i := (hD i) (hzD i) hw (sub_nonneg.mpr ht1) ht0.le (by ring)
    have h := hmin (Function.update zStar i wt) aStar fun j ↦ by
      by_cases hij : j = i
      · subst hij; simpa using hwt
      · simpa [hij] using hzD j
    rw [← heq, admmAugLagrangian_self, admmAugLagrangian_apply,
      sum_update_aug_terms rho lamStar zStar i wt] at h
    have hdiff : wt - zStar i = t • (w - zStar i) := by
      ext n; simp only [wt, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hsq : ∑ n : Fin N, (wt n - zStar i n) ^ 2 =
        t ^ 2 * ∑ n : Fin N, (w n - zStar i n) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by
        have hn := congr_fun hdiff n; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hn
        rw [hn]; ring
    rw [hdiff, dotProduct_smul, smul_eq_mul, hsq] at h
    exact nonneg_of_mul_nonneg_right (by linarith) ht0
  · have hlin : 0 ≤ g (mgAvg a) - g (mgAvg aStar) -
        ∑ i : Fin I, dotProduct (lamStar i) (a i - aStar i) := by
      refine nonneg_of_pos_linear_quad (c := (rho / 2) * gridNormSq (a - aStar))
        (mul_nonneg (by positivity) (gridNormSq_nonneg _)) fun t ht0 ht1 ↦ ?_
      let at_ : Fin I → Fin N → ℝ := (1 - t) • aStar + t • a
      have h := hmin zStar at_ hzD; rw [heq, admmAugLagrangian_self, admmAugLagrangian_apply] at h
      have hg_conv := hg.2 (mem_univ (mgAvg aStar)) (mem_univ (mgAvg a))
        (sub_nonneg.mpr ht1) ht0.le (by ring)
      simp only [smul_eq_mul] at hg_conv
      rw [← show mgAvg at_ = (1 - t) • mgAvg aStar + t • mgAvg a from by
        simp only [at_, mgAvg_add_local, mgAvg_smul_local]] at hg_conv
      have hdiff : ∀ i : Fin I, aStar i - at_ i = (-t) • (a i - aStar i) := fun i ↦ by
        ext n; simp only [at_, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [show ∑ i : Fin I, (dotProduct (lamStar i) (aStar i - at_ i) +
            (rho / 2) * ∑ n : Fin N, (aStar i n - at_ i n) ^ 2) =
          -t * ∑ i : Fin I, dotProduct (lamStar i) (a i - aStar i) +
            t ^ 2 * ((rho / 2) * gridNormSq (a - aStar)) from by
        rw [Finset.sum_add_distrib]; congr 1
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [hdiff i, dotProduct_smul, smul_eq_mul]
        · simp only [gridNormSq_apply, Pi.sub_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun n _ ↦ by
            have hn := congr_fun (hdiff i) n
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hn; rw [hn]; ring] at h
      exact nonneg_of_mul_nonneg_right (by linarith) ht0
    linarith

/-- Dual optimality predicate for Eq. (9). -/
@[expose] def IsAdmmDualOptimal {I N : ℕ} (D : Fin I → Set (Fin N → ℝ)) (g : (Fin N → ℝ) → ℝ)
    (lamStar : Fin I → Fin N → ℝ) : Prop := ∃ zStar aStar, IsAdmmSaddlePoint D g zStar aStar lamStar
/-- Definitional identity for `Papers.arxiv_1911_04547.IsAdmmDualOptimal`. -/
theorem isAdmmDualOptimal_def {I N : ℕ} (D : Fin I → Set (Fin N → ℝ)) (g : (Fin N → ℝ) → ℝ)
    (lamStar : Fin I → Fin N → ℝ) :
    IsAdmmDualOptimal D g lamStar = ∃ zStar aStar, IsAdmmSaddlePoint D g zStar aStar lamStar := rfl
/-- Characterization of `Papers.arxiv_1911_04547.IsAdmmDualOptimal`. -/
@[simp, grind =] theorem isAdmmDualOptimal_iff {I N : ℕ} (D : Fin I → Set (Fin N → ℝ))
    (g : (Fin N → ℝ) → ℝ) (lamStar : Fin I → Fin N → ℝ) :
    IsAdmmDualOptimal D g lamStar ↔ ∃ zStar aStar, IsAdmmSaddlePoint D g zStar aStar lamStar :=
  Iff.rfl

/-- Any dual optimal multiplier `lamStar` maximizes the Lagrangian dual functional
`q(lam) = inf_{z ∈ prod D, a} admmAugLagrangian g 0 z a lam` at value `admmOptimalValue D g`. -/
theorem dual_le_of_isAdmmDualOptimal {I N : ℕ} {D : Fin I → Set (Fin N → ℝ)}
    {g : (Fin N → ℝ) → ℝ} {lamStar : Fin I → Fin N → ℝ}
    (hdual : IsAdmmDualOptimal D g lamStar) (lam : Fin I → Fin N → ℝ) {q : ℝ}
    (hq : ∀ z a, (∀ i, z i ∈ D i) → q ≤ admmAugLagrangian g 0 z a lam) :
    q ≤ admmOptimalValue D g ∧
      ∀ z a, (∀ i, z i ∈ D i) → admmOptimalValue D g ≤ admmAugLagrangian g 0 z a lamStar := by
  obtain ⟨zStar, aStar, hsad⟩ := hdual
  have hval := admmOptimalValue_eq_of_isAdmmPrimalOptimal hsad.isAdmmPrimalOptimal
  have hmin := (isAdmmSaddlePoint_minMax_of_nonneg le_rfl hsad).2.2
  exact ⟨by have h1 := hq zStar aStar hsad.1; rwa [hsad.2.1, admmAugLagrangian_self, ← hval] at h1,
    fun z a hz ↦ by have h2 := hmin z a hz; rwa [hsad.2.1, admmAugLagrangian_self, ← hval] at h2⟩

private lemma convex_epigraph_admmCost {I N : ℕ} {g : (Fin N → ℝ) → ℝ}
    (hg : ConvexOn ℝ Set.univ g) : Convex ℝ {p : EuclideanSpace ℝ (Fin I × Fin N) × ℝ |
      (g (mgAvg (euclToGrid p.1)) : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at hp₁ hp₂ ⊢
  have havg : mgAvg (euclToGrid (a • p₁.1 + b • p₂.1)) =
      a • mgAvg (euclToGrid p₁.1) + b • mgAvg (euclToGrid p₂.1) := by
    have hlin : euclToGrid (a • p₁.1 + b • p₂.1) = a • euclToGrid p₁.1 + b • euclToGrid p₂.1 :=
      rfl
    rw [hlin, mgAvg_add_local, mgAvg_smul_local, mgAvg_smul_local]
  rw [havg]; have hgc := hg.2 (mem_univ (mgAvg (euclToGrid p₁.1)))
    (mem_univ (mgAvg (euclToGrid p₂.1))) ha hb hab
  simp only [smul_eq_mul] at hgc
  linarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]

private lemma continuous_euclToGrid {I N : ℕ} : Continuous (euclToGrid (I := I) (N := N)) :=
  continuous_pi fun i ↦ continuous_pi fun n ↦
    (continuous_apply (i, n)).comp (EuclideanSpace.equiv (Fin I × Fin N) ℝ).continuous
private lemma continuous_gridToEucl {I N : ℕ} : Continuous (gridToEucl (I := I) (N := N)) :=
  (EuclideanSpace.equiv (Fin I × Fin N) ℝ).symm.continuous.comp
    (continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1))

/-- Existence of a primal–dual saddle point `(zStar, aStar, lamStar)` for Eq. (9)
whenever each `D i` is nonempty, compact, and convex and `g` is globally convex. -/
theorem exists_isAdmmSaddlePoint {I N : ℕ} {D : Fin I → Set (Fin N → ℝ)} {g : (Fin N → ℝ) → ℝ}
    (hD : ∀ i, (D i).Nonempty ∧ IsCompact (D i) ∧ Convex ℝ (D i)) (hg : ConvexOn ℝ Set.univ g) :
    ∃ zStar aStar lamStar, IsAdmmSaddlePoint D g zStar aStar lamStar := by
  classical
  let E := EuclideanSpace ℝ (Fin I × Fin N); let Dprod : Set E := {x | ∀ i, euclToGrid x i ∈ D i}
  have hD_ne : Dprod.Nonempty := by choose z0 hz0 using fun i ↦ (hD i).1; exact ⟨gridToEucl z0, hz0⟩
  have hD_comp : IsCompact Dprod := by
    rw [show Dprod = gridToEucl '' (Set.univ.pi D) from by
      ext x; exact ⟨fun hx ↦ ⟨euclToGrid x, fun i _ ↦ hx i, WithLp.ofLp_injective 2 rfl⟩,
        fun ⟨z, hz, hzx⟩ i ↦ hzx ▸ hz i (mem_univ i)⟩]
    exact (isCompact_univ_pi fun i ↦ (hD i).2.1).image continuous_gridToEucl
  have hD_conv : Convex ℝ Dprod := fun _ hx _ hy _ _ ha hb hab i ↦
    (hD i).2.2 (hx i) (hy i) ha hb hab
  have hg_cont : Continuous (fun x : E ↦ g (mgAvg (euclToGrid x))) :=
    (continuous_of_convexOn_univ hg).comp (continuous_mgAvg_local.comp continuous_euclToGrid)
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ := hD_comp.exists_isMinOn hD_ne hg_cont.continuousOn
  let fInd : E → EReal := fun x ↦
    @ite EReal (x ∈ Dprod) (Classical.propDecidable _) ((0 : ℝ) : EReal) ⊤
  let gExt : E → EReal := fun x ↦ (g (mgAvg (euclToGrid x)) : EReal)
  have hf_bot : ∀ x, fInd x ≠ ⊥ := fun x ↦ by
    dsimp only [fInd]; by_cases hx : x ∈ Dprod <;> simp [hx]
  have hg_bot : ∀ x, gExt x ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  let M : ℝ := g (mgAvg (euclToGrid xStar)) + 1
  have hq : TauCeti.HasFenchelQualification fInd gExt (ContinuousLinearMap.id ℝ E) :=
    TauCeti.hasFenchelQualification_iff.mpr ⟨hf_bot, hg_bot, xStar, _, M,
      hg_cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _)),
      by simp [fInd, hxStar_mem], fun _ hy ↦ EReal.coe_le_coe_iff.mpr (le_of_lt hy)⟩
  have hzero_sub : (0 : StrongDual ℝ E) ∈
      TauCeti.subdifferential TauCeti.strongDualPairing (fun x ↦ fInd x + gExt x) xStar := by
    rw [TauCeti.zero_mem_subdifferential_iff_forall_le _ (TauCeti.isProper_iff.mpr
      ⟨fun x ↦ EReal.add_ne_bot_iff.mpr ⟨hf_bot x, hg_bot x⟩, xStar,
        by simp [fInd, gExt, hxStar_mem]⟩)]
    intro x; by_cases hx : x ∈ Dprod
    · simp only [fInd, gExt, hxStar_mem, hx, ↓reduceIte, EReal.coe_zero, zero_add,
        EReal.coe_le_coe_iff]; exact hxStar_min hx
    · simp only [fInd, hx, ↓reduceIte, EReal.top_add_of_ne_bot (hg_bot x), le_top]
  rw [hq.subdifferential_add_eq (convex_epigraph_indicator hD_conv)
    (convex_epigraph_admmCost hg) xStar] at hzero_sub
  rcases hzero_sub with ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hℓ_sum⟩
  let v : E := (InnerProductSpace.toDual ℝ E).symm ℓ₂
  have hv_apply (y : E) : ℓ₂ y = ⟪v, y⟫_ℝ := (InnerProductSpace.toDual_symm_apply).symm
  let zStar := euclToGrid xStar; let lamStar := euclToGrid v
  have hv_eq : v = gridToEucl lamStar := WithLp.ofLp_injective 2 rfl
  refine ⟨zStar, zStar, lamStar, hxStar_mem, rfl, fun i w hw ↦ ?_, fun a ↦ ?_⟩
  · let y : E := gridToEucl (Function.update zStar i w)
    have hy_mem : y ∈ Dprod := fun j ↦ by
      rw [show euclToGrid y = Function.update zStar i w from rfl]; by_cases hij : j = i
      · subst hij; simpa using hw
      · simpa [hij] using hxStar_mem j
    have hsub₁ := TauCeti.add_le_of_mem_subdifferential TauCeti.strongDualPairing hℓ₁ y
    simp only [fInd, hxStar_mem, hy_mem, ↓reduceIte, eq_neg_of_add_eq_zero_left hℓ_sum, neg_apply,
      TauCeti.strongDualPairing_apply, hv_apply, EReal.coe_zero, zero_add] at hsub₁
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff,
      show ⟪v, y - xStar⟫_ℝ = dotProduct (lamStar i) (w - zStar i) from by
        rw [hv_eq, show y - xStar = gridToEucl (Function.update zStar i w - zStar) from rfl,
          inner_gridToEucl, gridDot_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        rw [Finset.sum_eq_zero fun j hj ↦ by
          simp [Function.update, Finset.ne_of_mem_erase hj], add_zero, Pi.sub_apply,
          Function.update_self]] at hsub₁
    linarith
  · have hsub₂ :=
      TauCeti.add_le_of_mem_subdifferential TauCeti.strongDualPairing hℓ₂ (gridToEucl a)
    simp only [gExt, TauCeti.strongDualPairing_apply, ← EReal.coe_add, EReal.coe_le_coe_iff,
      hv_apply] at hsub₂
    rwa [show ⟪v, gridToEucl a - xStar⟫_ℝ = ∑ i : Fin I, dotProduct (lamStar i) (a i - zStar i)
      from by rw [hv_eq, show gridToEucl a - xStar = gridToEucl (a - zStar) from rfl,
        inner_gridToEucl, gridDot_def]; rfl] at hsub₂

end AugLagrangianAndSaddle

/-! ### Three-step ADMM scheme Eq. (10) and explicit `a`-update -/

section AdmmScheme

private lemma admmInd_eval_mem {N : ℕ} {S : Set (Fin N → ℝ)} {z : EuclideanSpace ℝ (Fin N)}
    (hz : z.ofLp ∈ S) :
    @ite EReal (z.ofLp ∈ S) (Classical.propDecidable _) ((0 : ℝ) : EReal) ⊤ =
      ((0 : ℝ) : EReal) := by
  classical exact ite_eq_left_iff.mpr fun h ↦ absurd hz h
private lemma admmInd_eval_notMem {N : ℕ} {S : Set (Fin N → ℝ)} {z : EuclideanSpace ℝ (Fin N)}
    (hz : z.ofLp ∉ S) :
    @ite EReal (z.ofLp ∈ S) (Classical.propDecidable _) ((0 : ℝ) : EReal) ⊤ = ⊤ := by
  classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hz

private lemma isProper_admmInd {N : ℕ} {S : Set (Fin N → ℝ)} (hS : S.Nonempty) :
    TauCeti.IsProper (fun q : EuclideanSpace ℝ (Fin N) ↦
      @ite EReal (q.ofLp ∈ S) (Classical.propDecidable _) ((0 : ℝ) : EReal) ⊤) := by
  obtain ⟨w0, hw0⟩ := hS; refine TauCeti.isProper_iff.mpr ⟨fun z ↦ ?_, WithLp.toLp 2 w0, ?_⟩
  · by_cases hz : z.ofLp ∈ S <;> simp [hz]
  · rw [admmInd_eval_mem (show (WithLp.toLp 2 w0).ofLp ∈ S from hw0)]; exact EReal.coe_ne_top _

private lemma convex_epigraph_admmInd {N : ℕ} {S : Set (Fin N → ℝ)} (hS : Convex ℝ S) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin N) × ℝ |
      @ite EReal (p.1.ofLp ∈ S) (Classical.propDecidable _) ((0 : ℝ) : EReal) ⊤ ≤ p.2} :=
  convex_epigraph_indicator (S := {z : EuclideanSpace ℝ (Fin N) | z.ofLp ∈ S})
    fun _ hx _ hy _ _ ha hb hab ↦ hS hx hy ha hb hab

private lemma lowerSemicontinuous_admmInd {N : ℕ} {S : Set (Fin N → ℝ)} (hS : IsClosed S) :
    LowerSemicontinuous (fun q : EuclideanSpace ℝ (Fin N) ↦
      @ite EReal (q.ofLp ∈ S) (Classical.propDecidable _) ((0 : ℝ) : EReal) ⊤) := by
  intro z a ha; dsimp only at ha ⊢; by_cases hz : z.ofLp ∈ S
  · rw [admmInd_eval_mem hz] at ha; refine Filter.Eventually.of_forall fun y ↦ ?_
    by_cases hy : y.ofLp ∈ S
    · rw [admmInd_eval_mem hy]; exact ha
    · rw [admmInd_eval_notMem hy]; exact lt_of_lt_of_le ha le_top
  · filter_upwards [((isOpen_compl_iff.mpr hS).preimage
      (EuclideanSpace.equiv (Fin N) ℝ).continuous).mem_nhds hz] with y hy
    have hy' : y.ofLp ∉ S := hy; rw [admmInd_eval_notMem hy']
    exact lt_top_iff_ne_top.mpr fun htop ↦ not_top_lt (htop ▸ ha)

private lemma admmStepZ_quad_id {N : ℕ} {rho : ℝ} (hrho : 0 < rho) (ai lami z : Fin N → ℝ) :
    (rho / 2) * ∑ n : Fin N, (z n - (ai n - rho⁻¹ * lami n)) ^ 2 =
      dotProduct z lami + (rho / 2) * ∑ n : Fin N, (z n - ai n) ^ 2 -
        (dotProduct ai lami - (2 * rho)⁻¹ * ∑ n : Fin N, (lami n) ^ 2) := by
  have h : ∀ n : Fin N, (rho / 2) * (z n - (ai n - rho⁻¹ * lami n)) ^ 2 =
      (z n * lami n + (rho / 2) * (z n - ai n) ^ 2) -
        (ai n * lami n - (2 * rho)⁻¹ * (lami n) ^ 2) := fun n ↦ by
    have hr : rho ≠ 0 := hrho.ne'; field_simp; ring
  simp only [dotProduct, Finset.mul_sum, h, Finset.sum_sub_distrib, Finset.sum_add_distrib]

private lemma mem_resolvent_admmInd_iff {N : ℕ} {S : Set (Fin N → ℝ)} (hS : S.Nonempty)
    {rho : ℝ} (hrho : 0 < rho) (ai lami : Fin N → ℝ) (p : EuclideanSpace ℝ (Fin N)) :
    p ∈ TauCeti.moreauYosidaResolvent (fun q : EuclideanSpace ℝ (Fin N) ↦
          @ite EReal (q.ofLp ∈ S) (Classical.propDecidable _) ((0 : ℝ) : EReal) ⊤)
        (Real.toNNReal rho⁻¹) (WithLp.toLp 2 fun n ↦ ai n - rho⁻¹ * lami n) ↔
      p.ofLp ∈ S ∧ IsMinOn (fun z : Fin N → ℝ ↦
        dotProduct z lami + (rho / 2) * ∑ n : Fin N, (z n - ai n) ^ 2) S p.ofLp := by
  let τ : ℝ≥0 := Real.toNNReal rho⁻¹; have hτ : 0 < τ := Real.toNNReal_pos.mpr (inv_pos.mpr hrho)
  have hpen (q : EuclideanSpace ℝ (Fin N)) :
      ((edist (WithLp.toLp 2 fun n ↦ ai n - rho⁻¹ * lami n) q ^ 2 / (2 * τ) : ℝ≥0∞) : EReal) =
        ((dotProduct q.ofLp lami + (rho / 2) * ∑ n : Fin N, (q.ofLp n - ai n) ^ 2 -
          (dotProduct ai lami - (2 * rho)⁻¹ * ∑ n : Fin N, (lami n) ^ 2) : ℝ) : EReal) := by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, div_eq_mul_inv]
    have hτ_coe : (2 * (τ : ℝ))⁻¹ = rho / 2 := by
      rw [Real.coe_toNNReal rho⁻¹ (inv_nonneg.mpr hrho.le)]; field_simp [hrho.ne']
    rw [hτ_coe, mul_comm, dist_comm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    exact congr_arg ((↑) : ℝ → EReal) (admmStepZ_quad_id hrho ai lami q.ofLp)
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]; constructor
  · intro hmin
    have hp_mem : p.ofLp ∈ S := by
      by_contra hnot; obtain ⟨w0, hw0⟩ := hS; have h0 := hmin (WithLp.toLp 2 w0)
      rw [hpen, hpen, admmInd_eval_notMem hnot,
        admmInd_eval_mem (show (WithLp.toLp 2 w0).ofLp ∈ S from hw0),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), ← EReal.coe_add] at h0
      exact not_top_lt (lt_of_le_of_lt h0 (EReal.coe_lt_top _))
    refine ⟨hp_mem, isMinOn_iff.mpr fun w hw ↦ ?_⟩; have h1 := hmin (WithLp.toLp 2 w)
    rw [hpen, hpen, admmInd_eval_mem hp_mem,
      admmInd_eval_mem (show (WithLp.toLp 2 w).ofLp ∈ S from hw),
      EReal.coe_zero, zero_add, zero_add, EReal.coe_le_coe_iff] at h1; linarith
  · rintro ⟨hp_mem, hp_min⟩ q; by_cases hq : q.ofLp ∈ S
    · rw [hpen, hpen, admmInd_eval_mem hp_mem, admmInd_eval_mem hq,
        EReal.coe_zero, zero_add, zero_add, EReal.coe_le_coe_iff]
      linarith [(isMinOn_iff.mp hp_min) q.ofLp hq]
    · rw [admmInd_eval_notMem hq, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
      exact le_top

/-- Local `z`-update Eq. (10a) of ADMM (`arxiv-version.tex:427`). -/
@[expose] def admmStepZ {I N : ℕ} (D : Fin I → Set (Fin N → ℝ)) (rho : ℝ)
    (a lam : Fin I → Fin N → ℝ) : Fin I → Fin N → ℝ :=
  fun i ↦ (TauCeti.proximalMap (fun z : EuclideanSpace ℝ (Fin N) ↦
      @ite EReal (z.ofLp ∈ D i) (Classical.propDecidable _) ((0 : ℝ) : EReal) ⊤)
    (Real.toNNReal rho⁻¹) (WithLp.toLp 2 fun n ↦ a i n - rho⁻¹ * lam i n)).ofLp
/-- Definitional identity for `Papers.arxiv_1911_04547.admmStepZ`. -/
theorem admmStepZ_def {I N : ℕ} (D : Fin I → Set (Fin N → ℝ)) (rho : ℝ)
    (a lam : Fin I → Fin N → ℝ) :
    admmStepZ D rho a lam = fun i ↦ (TauCeti.proximalMap (fun z : EuclideanSpace ℝ (Fin N) ↦
        @ite EReal (z.ofLp ∈ D i) (Classical.propDecidable _) ((0 : ℝ) : EReal) ⊤)
      (Real.toNNReal rho⁻¹) (WithLp.toLp 2 fun n ↦ a i n - rho⁻¹ * lam i n)).ofLp := rfl
private lemma admmStepZ_mem_resolvent {I N : ℕ} {D : Fin I → Set (Fin N → ℝ)} {i : Fin I}
    (hD_ne : (D i).Nonempty) (hD_cl : IsClosed (D i)) (hD_conv : Convex ℝ (D i))
    {rho : ℝ} (hrho : 0 < rho) (a lam : Fin I → Fin N → ℝ) :
    admmStepZ D rho a lam i ∈ D i ∧ IsMinOn (fun z : Fin N → ℝ ↦
      dotProduct z (lam i) + (rho / 2) * ∑ n : Fin N, (z n - a i n) ^ 2)
      (D i) (admmStepZ D rho a lam i) :=
  (mem_resolvent_admmInd_iff hD_ne hrho (a i) (lam i) _).mp
    (TauCeti.proximalMap_mem_moreauYosidaResolvent (isProper_admmInd hD_ne)
      (convex_epigraph_admmInd hD_conv) (lowerSemicontinuous_admmInd hD_cl)
      (Real.toNNReal_pos.mpr (inv_pos.mpr hrho)) _)
/-- Feasibility of each subsystem's local ADMM `z`-update `admmStepZ D rho a lam i ∈ D i`. -/
theorem admmStepZ_mem {I N : ℕ} {D : Fin I → Set (Fin N → ℝ)} {i : Fin I}
    (hD_ne : (D i).Nonempty) (hD_cl : IsClosed (D i)) (hD_conv : Convex ℝ (D i))
    {rho : ℝ} (hrho : 0 < rho) (a lam : Fin I → Fin N → ℝ) : admmStepZ D rho a lam i ∈ D i :=
  (admmStepZ_mem_resolvent hD_ne hD_cl hD_conv hrho a lam).1
/-- Optimality of the local ADMM `z`-update for Eq. (10a). -/
theorem isMinOn_admmStepZ {I N : ℕ} {D : Fin I → Set (Fin N → ℝ)} {i : Fin I}
    (hD_ne : (D i).Nonempty) (hD_cl : IsClosed (D i)) (hD_conv : Convex ℝ (D i))
    {rho : ℝ} (hrho : 0 < rho) (a lam : Fin I → Fin N → ℝ) :
    IsMinOn (fun z : Fin N → ℝ ↦ dotProduct z (lam i) + (rho / 2) * ∑ n : Fin N, (z n - a i n) ^ 2)
      (D i) (admmStepZ D rho a lam i) := (admmStepZ_mem_resolvent hD_ne hD_cl hD_conv hrho a lam).2
/-- Uniqueness of the local ADMM `z`-update Eq. (10a) whenever `0 < rho`. -/
theorem eq_admmStepZ_of_isMinOn {I N : ℕ} {D : Fin I → Set (Fin N → ℝ)} {i : Fin I}
    (hD_ne : (D i).Nonempty) (hD_cl : IsClosed (D i)) (hD_conv : Convex ℝ (D i))
    {rho : ℝ} (hrho : 0 < rho) {a lam : Fin I → Fin N → ℝ} {zi : Fin N → ℝ} (hz_mem : zi ∈ D i)
    (hz_min : IsMinOn
      (fun z : Fin N → ℝ ↦ dotProduct z (lam i) + (rho / 2) * ∑ n : Fin N, (z n - a i n) ^ 2)
      (D i) zi) : zi = admmStepZ D rho a lam i :=
  congrArg WithLp.ofLp ((TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
    (isProper_admmInd hD_ne) (convex_epigraph_admmInd hD_conv) (lowerSemicontinuous_admmInd hD_cl)
    (Real.toNNReal_pos.mpr (inv_pos.mpr hrho))).mpr
    ((mem_resolvent_admmInd_iff hD_ne hrho (a i) (lam i) (WithLp.toLp 2 zi)).mpr ⟨hz_mem, hz_min⟩))
/-- First-order variational inequality for the local ADMM `z`-update Eq. (10a). -/
theorem dot_admmStepZ_nonneg {I N : ℕ} {D : Fin I → Set (Fin N → ℝ)} {i : Fin I}
    (hD_ne : (D i).Nonempty) (hD_cl : IsClosed (D i)) (hD_conv : Convex ℝ (D i))
    {rho : ℝ} (hrho : 0 < rho) (a lam : Fin I → Fin N → ℝ) {w : Fin N → ℝ} (hw : w ∈ D i) :
    0 ≤ dotProduct (lam i + rho • (admmStepZ D rho a lam i - a i))
      (w - admmStepZ D rho a lam i) := by
  let x : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun n ↦ a i n - rho⁻¹ * lam i n
  set prox := TauCeti.proximalMap (fun q : EuclideanSpace ℝ (Fin N) ↦
    @ite EReal (q.ofLp ∈ D i) (Classical.propDecidable _) ((0 : ℝ) : EReal) ⊤)
    (Real.toNNReal rho⁻¹) x
  have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential (isProper_admmInd hD_ne)
    (convex_epigraph_admmInd hD_conv) (lowerSemicontinuous_admmInd hD_cl)
    (Real.toNNReal_pos.mpr (inv_pos.mpr hrho)) x
  have hle := TauCeti.add_le_of_mem_subdifferential _ hsub (WithLp.toLp 2 w)
  have hmem : prox.ofLp ∈ D i := admmStepZ_mem hD_ne hD_cl hD_conv hrho a lam
  have hcoe : ((Real.toNNReal rho⁻¹ : ℝ≥0) : ℝ)⁻¹ = rho := by
    rw [Real.coe_toNNReal rho⁻¹ (inv_nonneg.mpr hrho.le), inv_inv]
  rw [admmInd_eval_mem hmem, admmInd_eval_mem (show (WithLp.toLp 2 w).ofLp ∈ D i from hw),
    EReal.coe_zero, zero_add, innerₗ_apply_apply, hcoe, ← EReal.coe_zero,
    EReal.coe_le_coe_iff, PiLp.inner_apply] at hle
  rw [show ∑ n : Fin N, ⟪(WithLp.toLp 2 w - prox) n, (rho • (x - prox)) n⟫_ℝ =
      -(dotProduct (lam i + rho • (admmStepZ D rho a lam i - a i))
        (w - admmStepZ D rho a lam i)) from by
    simp only [dotProduct, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hx_n : x n = a i n - rho⁻¹ * lam i n := rfl
    have hp_n : prox n = admmStepZ D rho a lam i n := rfl
    simp only [Real.inner_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hx_n, hp_n,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
    have hr : rho ≠ 0 := hrho.ne'; field_simp; ring] at hle
  linarith
private lemma lowerSemicontinuous_admmCost {I N : ℕ} {g : (Fin N → ℝ) → ℝ}
    (hg : ConvexOn ℝ Set.univ g) : LowerSemicontinuous
      (fun a : EuclideanSpace ℝ (Fin I × Fin N) ↦ (g (mgAvg (euclToGrid a)) : EReal)) :=
  (EReal.continuous_coe_iff.mpr ((continuous_of_convexOn_univ hg).comp
    (continuous_mgAvg_local.comp continuous_euclToGrid))).lowerSemicontinuous
private lemma admmStepA_quad_id {I N : ℕ} {rho : ℝ} (hrho : 0 < rho)
    (z' lam a : Fin I → Fin N → ℝ) :
    (rho / 2) * ∑ p : Fin I × Fin N, (a p.1 p.2 - (z' p.1 p.2 + rho⁻¹ * lam p.1 p.2)) ^ 2 =
      (-∑ i : Fin I, dotProduct (a i) (lam i) +
          (rho / 2) * ∑ i : Fin I, ∑ n : Fin N, (z' i n - a i n) ^ 2) +
        (∑ i : Fin I, dotProduct (z' i) (lam i) +
          (2 * rho)⁻¹ * ∑ i : Fin I, ∑ n : Fin N, (lam i n) ^ 2) := by
  rw [Fintype.sum_prod_type]
  have h : ∀ i : Fin I, ∀ n : Fin N, (rho / 2) * (a i n - (z' i n + rho⁻¹ * lam i n)) ^ 2 =
      (-(a i n * lam i n) + (rho / 2) * (z' i n - a i n) ^ 2) +
        (z' i n * lam i n + (2 * rho)⁻¹ * (lam i n) ^ 2) := fun i n ↦ by
    have hr : rho ≠ 0 := hrho.ne'; field_simp; ring
  simp only [dotProduct, Finset.mul_sum, h, Finset.sum_add_distrib, Finset.sum_neg_distrib]
private lemma mem_resolvent_admmCost_iff {I N : ℕ} (g : (Fin N → ℝ) → ℝ)
    {rho : ℝ} (hrho : 0 < rho) (z' lam : Fin I → Fin N → ℝ)
    (p : EuclideanSpace ℝ (Fin I × Fin N)) :
    p ∈ TauCeti.moreauYosidaResolvent (fun a : EuclideanSpace ℝ (Fin I × Fin N) ↦
          (g (mgAvg (euclToGrid a)) : EReal)) (Real.toNNReal rho⁻¹)
        (gridToEucl fun i n ↦ z' i n + rho⁻¹ * lam i n) ↔
      IsMinOn (fun a : Fin I → Fin N → ℝ ↦
        g (mgAvg a) - ∑ i : Fin I, dotProduct (a i) (lam i) +
          (rho / 2) * ∑ i : Fin I, ∑ n : Fin N, (z' i n - a i n) ^ 2)
        Set.univ (euclToGrid p) := by
  let τ : ℝ≥0 := Real.toNNReal rho⁻¹; have hτ : 0 < τ := Real.toNNReal_pos.mpr (inv_pos.mpr hrho)
  have hpen (q : EuclideanSpace ℝ (Fin I × Fin N)) :
      ((edist (gridToEucl fun i n ↦ z' i n + rho⁻¹ * lam i n) q ^ 2 / (2 * τ) : ℝ≥0∞) : EReal) =
        ((-∑ i : Fin I, dotProduct (euclToGrid q i) (lam i) +
            (rho / 2) * ∑ i : Fin I, ∑ n : Fin N, (z' i n - euclToGrid q i n) ^ 2 +
          (∑ i : Fin I, dotProduct (z' i) (lam i) +
            (2 * rho)⁻¹ * ∑ i : Fin I, ∑ n : Fin N, (lam i n) ^ 2) : ℝ) : EReal) := by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, div_eq_mul_inv]
    have hτ_coe : (2 * (τ : ℝ))⁻¹ = rho / 2 := by
      rw [Real.coe_toNNReal rho⁻¹ (inv_nonneg.mpr hrho.le)]; field_simp [hrho.ne']
    rw [hτ_coe, mul_comm, dist_comm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    exact congr_arg ((↑) : ℝ → EReal) (admmStepA_quad_id hrho z' lam (euclToGrid q))
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
  constructor
  · intro hmin b; have h1 := hmin (gridToEucl b)
    rw [hpen, hpen, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
      euclToGrid_gridToEucl] at h1; linarith
  · intro hmin q; have h1 := hmin (euclToGrid q)
    rw [hpen, hpen, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
/-- Global `a`-update Eq. (10b) of ADMM (`arxiv-version.tex:429`). -/
@[expose] def admmStepA {I N : ℕ} (g : (Fin N → ℝ) → ℝ) (rho : ℝ)
    (z' lam : Fin I → Fin N → ℝ) : Fin I → Fin N → ℝ :=
  fun i n ↦ (TauCeti.proximalMap (fun a : EuclideanSpace ℝ (Fin I × Fin N) ↦
      (g (mgAvg (fun j m ↦ a (j, m))) : EReal)) (Real.toNNReal rho⁻¹)
    (WithLp.toLp 2 fun p : Fin I × Fin N ↦ z' p.1 p.2 + rho⁻¹ * lam p.1 p.2)) (i, n)
/-- Definitional identity for `Papers.arxiv_1911_04547.admmStepA`. -/
theorem admmStepA_def {I N : ℕ} (g : (Fin N → ℝ) → ℝ) (rho : ℝ) (z' lam : Fin I → Fin N → ℝ) :
    admmStepA g rho z' lam = fun i n ↦ (TauCeti.proximalMap
      (fun a : EuclideanSpace ℝ (Fin I × Fin N) ↦ (g (mgAvg (fun j m ↦ a (j, m))) : EReal))
      (Real.toNNReal rho⁻¹) (WithLp.toLp 2 fun p : Fin I × Fin N ↦
        z' p.1 p.2 + rho⁻¹ * lam p.1 p.2)) (i, n) := rfl
/-- Global minimality of the ADMM `a`-update Eq. (10b). -/
theorem isMin_admmStepA {I N : ℕ} {g : (Fin N → ℝ) → ℝ} (hg : ConvexOn ℝ Set.univ g)
    {rho : ℝ} (hrho : 0 < rho) (z' lam : Fin I → Fin N → ℝ) :
    IsMinOn (fun a : Fin I → Fin N → ℝ ↦
        g (mgAvg a) - ∑ i : Fin I, dotProduct (a i) (lam i) +
          (rho / 2) * ∑ i : Fin I, ∑ n : Fin N, (z' i n - a i n) ^ 2)
      Set.univ (admmStepA g rho z' lam) :=
  (mem_resolvent_admmCost_iff g hrho z' lam _).mp
    (TauCeti.proximalMap_mem_moreauYosidaResolvent (TauCeti.isProper_coe _)
      (convex_epigraph_admmCost hg) (lowerSemicontinuous_admmCost hg)
      (Real.toNNReal_pos.mpr (inv_pos.mpr hrho)) _)
/-- Uniqueness of the ADMM `a`-update Eq. (10b) whenever `0 < rho`. -/
theorem eq_admmStepA_of_isMin {I N : ℕ} {g : (Fin N → ℝ) → ℝ} (hg : ConvexOn ℝ Set.univ g)
    {rho : ℝ} (hrho : 0 < rho) {z' lam a : Fin I → Fin N → ℝ}
    (ha_min : IsMinOn (fun b : Fin I → Fin N → ℝ ↦
        g (mgAvg b) - ∑ i : Fin I, dotProduct (b i) (lam i) +
          (rho / 2) * ∑ i : Fin I, ∑ n : Fin N, (z' i n - b i n) ^ 2)
      Set.univ a) : a = admmStepA g rho z' lam :=
  congrArg euclToGrid ((TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
    (TauCeti.isProper_coe _) (convex_epigraph_admmCost hg) (lowerSemicontinuous_admmCost hg)
    (Real.toNNReal_pos.mpr (inv_pos.mpr hrho))).mpr
    ((mem_resolvent_admmCost_iff g hrho z' lam (gridToEucl a)).mpr ha_min))
/-- Dual multiplier update `lam' i n = lam i n + rho * (z' i n - a' i n)` of ADMM. -/
@[expose] def admmStepLam {I N : ℕ} (rho : ℝ) (z' a' lam : Fin I → Fin N → ℝ) : Fin I → Fin N → ℝ :=
  fun i n ↦ lam i n + rho * (z' i n - a' i n)
/-- Definitional identity for `Papers.arxiv_1911_04547.admmStepLam`. -/
theorem admmStepLam_def {I N : ℕ} (rho : ℝ) (z' a' lam : Fin I → Fin N → ℝ) :
    admmStepLam rho z' a' lam = fun i n ↦ lam i n + rho * (z' i n - a' i n) := rfl
/-- Pointwise evaluation of `Papers.arxiv_1911_04547.admmStepLam`. -/
@[simp, grind =] lemma admmStepLam_apply {I N : ℕ} (rho : ℝ) (z' a' lam : Fin I → Fin N → ℝ)
    (i : Fin I) (n : Fin N) :
    admmStepLam rho z' a' lam i n = lam i n + rho * (z' i n - a' i n) := rfl
/-- Subgradient property of `admmStepLam rho z' a' lam` at `a' = admmStepA g rho z' lam`. -/
theorem admmStepLam_subgrad {I N : ℕ} {g : (Fin N → ℝ) → ℝ} (hg : ConvexOn ℝ Set.univ g)
    {rho : ℝ} (hrho : 0 < rho) (z' lam a : Fin I → Fin N → ℝ) :
    let a' := admmStepA g rho z' lam
    g (mgAvg a') + ∑ i : Fin I, dotProduct (admmStepLam rho z' a' lam i) (a i - a' i) ≤
      g (mgAvg a) := by
  dsimp only
  let x : EuclideanSpace ℝ (Fin I × Fin N) := gridToEucl fun i n ↦ z' i n + rho⁻¹ * lam i n
  set prox := TauCeti.proximalMap (fun b : EuclideanSpace ℝ (Fin I × Fin N) ↦
    (g (mgAvg (euclToGrid b)) : EReal)) (Real.toNNReal rho⁻¹) x
  have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential (TauCeti.isProper_coe _)
    (convex_epigraph_admmCost hg) (lowerSemicontinuous_admmCost hg)
    (Real.toNNReal_pos.mpr (inv_pos.mpr hrho)) x
  have hle := TauCeti.add_le_of_mem_subdifferential _ hsub (gridToEucl a)
  have hcoe : ((Real.toNNReal rho⁻¹ : ℝ≥0) : ℝ)⁻¹ = rho := by
    rw [Real.coe_toNNReal rho⁻¹ (inv_nonneg.mpr hrho.le), inv_inv]
  rw [hcoe, innerₗ_apply_apply, real_inner_comm, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  have hsmul : rho • (x - prox) = gridToEucl (admmStepLam rho z' (euclToGrid prox) lam) :=
    WithLp.ofLp_injective 2 <| funext fun ⟨i, n⟩ ↦ by
      have hx_n : x (i, n) = z' i n + rho⁻¹ * lam i n := rfl
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hx_n, gridToEucl, euclToGrid,
        admmStepLam_apply]; have hr : rho ≠ 0 := hrho.ne'; field_simp; ring
  rw [hsmul, show gridToEucl a - prox = gridToEucl (a - euclToGrid prox) from rfl, inner_gridToEucl,
    gridDot_def, euclToGrid_gridToEucl] at hle; exact hle

/-- Explicit closed-form solution of Eq. (10b) for `g = lowerCost zetaBar`
(`arxiv-version.tex:433`). -/
theorem admmStepA_lowerCost_eq {I N : ℕ} (hI : 0 < I) (zetaBar : Fin N → ℝ)
    {rho : ℝ} (hrho : 0 < rho) (z' lam : Fin I → Fin N → ℝ) (i : Fin I) (n : Fin N) :
    let v : Fin I → Fin N → ℝ := fun j m ↦ z' j m + rho⁻¹ * lam j m
    let vBar := mgAvg v
    admmStepA (lowerCost zetaBar) rho z' lam i n =
      (2 * zetaBar n + rho * (I : ℝ) * vBar n) / (2 + rho * (I : ℝ)) + (v i n - vBar n) := by
  dsimp only; let v : Fin I → Fin N → ℝ := fun j m ↦ z' j m + rho⁻¹ * lam j m
  let vBar := mgAvg v
  let aOpt : Fin I → Fin N → ℝ := fun j m ↦
    (2 * zetaBar m + rho * (I : ℝ) * vBar m) / (2 + rho * (I : ℝ)) + (v j m - vBar m)
  have hI0 : (I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hI.ne'
  have hden : 2 + rho * (I : ℝ) ≠ 0 := by positivity
  have havg_aOpt : ∀ m : Fin N, mgAvg aOpt m =
      (2 * zetaBar m + rho * (I : ℝ) * vBar m) / (2 + rho * (I : ℝ)) := fun m ↦ by
    simp only [mgAvg_apply, aOpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show ∑ j : Fin I, v j m = (I : ℝ) * vBar m from by
      simp only [vBar, mgAvg_apply]; field_simp [hI0]]
    field_simp [hI0]; ring
  have ha_eq : aOpt = admmStepA (lowerCost zetaBar) rho z' lam := by
    refine eq_admmStepA_of_isMin ((strictConvexOn_lowerCost zetaBar).convexOn) hrho
      (isMinOn_univ_iff.mpr fun b ↦ ?_)
    have hqb := admmStepA_quad_id hrho z' lam b; have hqo := admmStepA_quad_id hrho z' lam aOpt
    rw [Fintype.sum_prod_type] at hqb hqo
    have hnn : 0 ≤ ∑ m : Fin N, (((zetaBar m - mgAvg b m) ^ 2 - (zetaBar m - mgAvg aOpt m) ^ 2) +
        (rho / 2) * ∑ j : Fin I, ((b j m - v j m) ^ 2 - (aOpt j m - v j m) ^ 2)) :=
      Finset.sum_nonneg fun m _ ↦ by
        let d := fun j ↦ b j m - aOpt j m; let dBar := mgAvg b m - mgAvg aOpt m
        have hd : ∑ j : Fin I, d j = (I : ℝ) * dBar := by
          simp only [d, dBar, mgAvg_apply, Finset.sum_sub_distrib]; field_simp [hI0]
        have hsum_d : ∑ j : Fin I, ((b j m - v j m) ^ 2 - (aOpt j m - v j m) ^ 2) =
            ∑ j : Fin I, (d j) ^ 2 + 2 * (mgAvg aOpt m - vBar m) * ((I : ℝ) * dBar) := by
          rw [← hd, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by
            have hbj : b j m - v j m = (aOpt j m - v j m) + d j := by simp [d]
            have hc : aOpt j m - v j m = mgAvg aOpt m - vBar m := by
              rw [havg_aOpt m]; dsimp only [aOpt]; ring
            rw [hbj, hc]; ring
        have hlin : 2 * (mgAvg aOpt m - zetaBar m) + rho * (I : ℝ) * (mgAvg aOpt m - vBar m) = 0 :=
          by rw [havg_aOpt m]; field_simp [hden]; ring
        rw [show ((zetaBar m - mgAvg b m) ^ 2 - (zetaBar m - mgAvg aOpt m) ^ 2) +
            (rho / 2) * ∑ j : Fin I, ((b j m - v j m) ^ 2 - (aOpt j m - v j m) ^ 2) =
            dBar ^ 2 + (rho / 2) * ∑ j : Fin I, (d j) ^ 2 from by
          rw [hsum_d, show mgAvg b m = mgAvg aOpt m + dBar from by simp [dBar]]
          linear_combination dBar * hlin]
        exact add_nonneg (sq_nonneg _)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hrew : ∑ m : Fin N, ((zetaBar m - mgAvg b m) ^ 2 - (zetaBar m - mgAvg aOpt m) ^ 2 +
          (rho / 2) * ∑ j : Fin I, ((b j m - v j m) ^ 2 - (aOpt j m - v j m) ^ 2)) =
        (lowerCost zetaBar (mgAvg b) - ∑ j, dotProduct (b j) (lam j) +
          (rho / 2) * ∑ j, ∑ m, (z' j m - b j m) ^ 2) -
        (lowerCost zetaBar (mgAvg aOpt) - ∑ j, dotProduct (aOpt j) (lam j) +
          (rho / 2) * ∑ j, ∑ m, (z' j m - aOpt j m) ^ 2) := by
      simp only [lowerCost_apply, v]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun m j ↦ rho / 2 * ((b j m - (z' j m + rho⁻¹ * lam j m)) ^ 2 -
          (aOpt j m - (z' j m + rho⁻¹ * lam j m)) ^ 2))]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]; linarith
    linarith
  exact (congrFun (congrFun ha_eq i) n).symm

/-- One full iteration of the three-step ADMM scheme Eq. (10) on `(z, a, lam)`. -/
@[expose] def admmStep {I N : ℕ} (D : Fin I → Set (Fin N → ℝ)) (g : (Fin N → ℝ) → ℝ) (rho : ℝ)
    (s : (Fin I → Fin N → ℝ) × (Fin I → Fin N → ℝ) × (Fin I → Fin N → ℝ)) :
    (Fin I → Fin N → ℝ) × (Fin I → Fin N → ℝ) × (Fin I → Fin N → ℝ) :=
  let z' := admmStepZ D rho s.2.1 s.2.2; let a' := admmStepA g rho z' s.2.2
  (z', a', admmStepLam rho z' a' s.2.2)
/-- Definitional identity for `Papers.arxiv_1911_04547.admmStep`. -/
theorem admmStep_def {I N : ℕ} (D : Fin I → Set (Fin N → ℝ)) (g : (Fin N → ℝ) → ℝ) (rho : ℝ)
    (s : (Fin I → Fin N → ℝ) × (Fin I → Fin N → ℝ) × (Fin I → Fin N → ℝ)) :
    admmStep D g rho s = let z' := admmStepZ D rho s.2.1 s.2.2
      let a' := admmStepA g rho z' s.2.2; (z', a', admmStepLam rho z' a' s.2.2) := rfl

/-- Sequence of ADMM iterates `(z^l, a^l, lam^l)` starting from `(z0, a0, lam0)`. -/
@[expose] def admmIter {I N : ℕ} (D : Fin I → Set (Fin N → ℝ)) (g : (Fin N → ℝ) → ℝ) (rho : ℝ)
    (z0 a0 lam0 : Fin I → Fin N → ℝ) (l : ℕ) :
    (Fin I → Fin N → ℝ) × (Fin I → Fin N → ℝ) × (Fin I → Fin N → ℝ) :=
  (admmStep D g rho)^[l] (z0, a0, lam0)
/-- Definitional identity for `Papers.arxiv_1911_04547.admmIter`. -/
theorem admmIter_def {I N : ℕ} (D : Fin I → Set (Fin N → ℝ)) (g : (Fin N → ℝ) → ℝ) (rho : ℝ)
    (z0 a0 lam0 : Fin I → Fin N → ℝ) (l : ℕ) :
    admmIter D g rho z0 a0 lam0 l = (admmStep D g rho)^[l] (z0, a0, lam0) := rfl
/-- Initial iterate `admmIter D g rho z0 a0 lam0 0 = (z0, a0, lam0)`. -/
@[simp, grind =] theorem admmIter_zero {I N : ℕ} (D : Fin I → Set (Fin N → ℝ))
    (g : (Fin N → ℝ) → ℝ) (rho : ℝ) (z0 a0 lam0 : Fin I → Fin N → ℝ) :
    admmIter D g rho z0 a0 lam0 0 = (z0, a0, lam0) := rfl
/-- Inductive step `admmIter ... (l + 1) = admmStep D g rho (admmIter ... l)`. -/
@[simp, grind =] theorem admmIter_succ {I N : ℕ} (D : Fin I → Set (Fin N → ℝ))
    (g : (Fin N → ℝ) → ℝ) (rho : ℝ) (z0 a0 lam0 : Fin I → Fin N → ℝ) (l : ℕ) :
    admmIter D g rho z0 a0 lam0 (l + 1) = admmStep D g rho (admmIter D g rho z0 a0 lam0 l) :=
  Function.iterate_succ_apply' _ l (z0, a0, lam0)

end AdmmScheme

/-! ### Lyapunov descent, global ADMM convergence (Theorem 1), and dual uniqueness -/

section AdmmConvergence

/-- ADMM Lyapunov energy `rho * gridNormSq (a - aStar) + rho⁻¹ * gridNormSq (lam - lamStar)`. -/
@[expose] def admmLyapunov {I N : ℕ} (rho : ℝ) (aStar lamStar a lam : Fin I → Fin N → ℝ) : ℝ :=
  rho * gridNormSq (a - aStar) + rho⁻¹ * gridNormSq (lam - lamStar)
/-- Definitional identity for `Papers.arxiv_1911_04547.admmLyapunov`. -/
theorem admmLyapunov_def {I N : ℕ} (rho : ℝ) (aStar lamStar a lam : Fin I → Fin N → ℝ) :
    admmLyapunov rho aStar lamStar a lam =
      rho * gridNormSq (a - aStar) + rho⁻¹ * gridNormSq (lam - lamStar) := rfl
/-- Nonnegativity of `Papers.arxiv_1911_04547.admmLyapunov` whenever `0 ≤ rho`. -/
theorem admmLyapunov_nonneg {I N : ℕ} {rho : ℝ} (hrho : 0 ≤ rho)
    (aStar lamStar a lam : Fin I → Fin N → ℝ) : 0 ≤ admmLyapunov rho aStar lamStar a lam :=
  add_nonneg (mul_nonneg hrho (gridNormSq_nonneg _))
    (mul_nonneg (inv_nonneg.mpr hrho) (gridNormSq_nonneg _))

private lemma admmLyapunov_le_bounds {I N : ℕ} {rho : ℝ} (hrho : 0 < rho)
    {aStar lamStar a lam : Fin I → Fin N → ℝ} {B : ℝ}
    (hV : admmLyapunov rho aStar lamStar a lam ≤ B) :
    gridNormSq (a - aStar) ≤ B / rho ∧ gridNormSq (lam - lamStar) ≤ rho * B := by
  rw [admmLyapunov_def] at hV
  have h1 := mul_nonneg hrho.le (gridNormSq_nonneg (a - aStar))
  have h2 := mul_nonneg (inv_nonneg.mpr hrho.le) (gridNormSq_nonneg (lam - lamStar))
  refine ⟨(le_div_iff₀ hrho).mpr (by linarith), ?_⟩
  have hmul := mul_le_mul_of_nonneg_left (show rho⁻¹ * gridNormSq (lam - lamStar) ≤ B by linarith)
    hrho.le
  rwa [← mul_assoc, mul_inv_cancel₀ hrho.ne', one_mul] at hmul

private lemma tendsto_diff_of_antitone_nonneg {V : ℕ → ℝ} (hanti : Antitone V)
    (hnn : ∀ l, 0 ≤ V l) : Tendsto (fun l ↦ V l - V (l + 1)) atTop (𝓝 0) := by
  have hlim : Tendsto V atTop (𝓝 (⨅ l, V l)) :=
    tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨l, rfl⟩; exact hnn l⟩
  simpa only [sub_self] using hlim.sub ((tendsto_add_atTop_iff_nat 1).mpr hlim)

private lemma tendsto_zero_of_antitone_subseq {V : ℕ → ℝ} (hanti : Antitone V)
    (hnn : ∀ l, 0 ≤ V l) {κ : ℕ → ℕ} (hκ : StrictMono κ)
    (hsub : Tendsto (fun j ↦ V (κ j)) atTop (𝓝 0)) : Tendsto V atTop (𝓝 0) := by
  have hlim : Tendsto V atTop (𝓝 (⨅ l, V l)) :=
    tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨l, rfl⟩; exact hnn l⟩
  rwa [tendsto_nhds_unique (hlim.comp hκ.tendsto_atTop) hsub] at hlim

/-- One-step Lyapunov contraction inequality for ADMM from any state `(z, a, lam)` whose
multiplier `lam` is a subgradient of `a ↦ g (mgAvg a)` at `a` (in particular, all `l ≥ 1`). -/
theorem admmLyapunov_step_ineq {I N : ℕ} {D : Fin I → Set (Fin N → ℝ)} {g : (Fin N → ℝ) → ℝ}
    (hD : ∀ i, (D i).Nonempty ∧ IsClosed (D i) ∧ Convex ℝ (D i))
    (hg : ConvexOn ℝ Set.univ g) {rho : ℝ} (hrho : 0 < rho)
    {zStar aStar lamStar : Fin I → Fin N → ℝ} (hsad : IsAdmmSaddlePoint D g zStar aStar lamStar)
    {z a lam : Fin I → Fin N → ℝ}
    (hsub_lam : ∀ a'', g (mgAvg a) + gridDot lam (a'' - a) ≤ g (mgAvg a'')) :
    let s' := admmStep D g rho (z, a, lam)
    admmLyapunov rho aStar lamStar s'.2.1 s'.2.2 +
        rho * gridNormSq (s'.1 - s'.2.1) + rho * gridNormSq (s'.2.1 - a) ≤
      admmLyapunov rho aStar lamStar a lam := by
  dsimp only; let z' := admmStepZ D rho a lam; let a' := admmStepA g rho z' lam
  let lam' := admmStepLam rho z' a' lam
  have hz' : ∀ i, z' i ∈ D i := fun i ↦ admmStepZ_mem (hD i).1 (hD i).2.1 (hD i).2.2 hrho a lam
  have hlam'_eq : lam' = lam + rho • (z' - a') := by ext i n; simp [lam', admmStepLam_apply]
  have hvarZ : gridDot lam' (z' - zStar) + rho * gridDot (a' - a) (z' - zStar) ≤ 0 := by
    have hsum : 0 ≤ ∑ i : Fin I, dotProduct (lam i + rho • (z' i - a i)) (zStar i - z' i) :=
      Finset.sum_nonneg fun i _ ↦
        dot_admmStepZ_nonneg (hD i).1 (hD i).2.1 (hD i).2.2 hrho a lam (hsad.1 i)
    rw [show ∑ i : Fin I, dotProduct (lam i + rho • (z' i - a i)) (zStar i - z' i) =
        -(gridDot lam' (z' - zStar) + rho * gridDot (a' - a) (z' - zStar)) from by
      simp only [gridDot_apply, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun n _ ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, lam', admmStepLam_apply]
        ring] at hsum
    linarith
  have hsadZ : 0 ≤ gridDot lamStar (z' - zStar) :=
    Finset.sum_nonneg fun i _ ↦ hsad.2.2.1 i (z' i) (hz' i)
  have hsubA' : g (mgAvg a') + gridDot lam' (aStar - a') ≤ g (mgAvg aStar) :=
    admmStepLam_subgrad hg hrho z' lam aStar
  have hsadA : g (mgAvg aStar) + gridDot lamStar (a' - aStar) ≤ g (mgAvg a') := hsad.2.2.2 a'
  have hmono_A : 0 ≤ gridDot (lam' - lam) (a' - a) := by
    have h1 := hsub_lam a'
    have h2 : g (mgAvg a') + gridDot lam' (a - a') ≤ g (mgAvg a) :=
      admmStepLam_subgrad hg hrho z' lam a
    rw [← neg_nonpos, ← show gridDot lam (a' - a) + gridDot lam' (a - a') =
        -gridDot (lam' - lam) (a' - a) from by
      simp only [gridDot_apply, Pi.sub_apply, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    linarith
  have hcomb : rho⁻¹ * gridDot (lam' - lamStar) (lam' - lam) +
      rho * gridDot (a' - aStar) (a' - a) + gridDot (lam' - lam) (a' - a) ≤ 0 := by
    rw [show rho⁻¹ * gridDot (lam' - lamStar) (lam' - lam) +
        rho * gridDot (a' - aStar) (a' - a) + gridDot (lam' - lam) (a' - a) =
        (gridDot lam' (z' - zStar) + rho * gridDot (a' - a) (z' - zStar)) -
        gridDot lamStar (z' - zStar) +
        (gridDot lam' (aStar - a') + gridDot lamStar (a' - aStar)) from by
      simp only [gridDot_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      have hz_eq : zStar i n = aStar i n := congrFun (congrFun hsad.2.1 i) n
      have hl_eq : lam' i n = lam i n + rho * (z' i n - a' i n) := admmStepLam_apply _ _ _ _ _ _
      have hr : rho ≠ 0 := hrho.ne'; rw [hz_eq, hl_eq]; field_simp; ring]
    linarith
  have hnorm_lam : rho⁻¹ * gridNormSq (lam' - lam) = rho * gridNormSq (z' - a') := by
    rw [hlam'_eq, add_sub_cancel_left, gridNormSq_smul]; have hr : rho ≠ 0 := hrho.ne'; field_simp
  have h2' : rho⁻¹ * (2 * gridDot (lam' - lamStar) (lam' - lam)) +
      rho * (2 * gridDot (a' - aStar) (a' - a)) + 2 * gridDot (lam' - lam) (a' - a) ≤ 0 := by
    linarith [mul_le_mul_of_nonneg_left hcomb (by norm_num : (0 : ℝ) ≤ 2)]
  rw [congrArg (rho⁻¹ * ·) (two_mul_gridDot_polar lam' lam lamStar),
    congrArg (rho * ·) (two_mul_gridDot_polar a' a aStar), mul_add, mul_sub, hnorm_lam,
    mul_add, mul_sub] at h2'
  change admmLyapunov rho aStar lamStar a' lam' + rho * gridNormSq (z' - a') +
    rho * gridNormSq (a' - a) ≤ admmLyapunov rho aStar lamStar a lam
  rw [admmLyapunov_def, admmLyapunov_def]; linarith

private lemma admmIter_succ_z {I N : ℕ} (D : Fin I → Set (Fin N → ℝ)) (g : (Fin N → ℝ) → ℝ)
    (rho : ℝ) (z0 a0 lam0 : Fin I → Fin N → ℝ) (l : ℕ) :
    (admmIter D g rho z0 a0 lam0 (l + 1)).1 = admmStepZ D rho
      (admmIter D g rho z0 a0 lam0 l).2.1 (admmIter D g rho z0 a0 lam0 l).2.2 := by
  rw [admmIter_succ, admmStep_def]

private lemma admmIter_succ_subgrad {I N : ℕ} (D : Fin I → Set (Fin N → ℝ)) {g : (Fin N → ℝ) → ℝ}
    (hg : ConvexOn ℝ Set.univ g) {rho : ℝ} (hrho : 0 < rho)
    (z0 a0 lam0 : Fin I → Fin N → ℝ) (l : ℕ) (a'' : Fin I → Fin N → ℝ) :
    g (mgAvg (admmIter D g rho z0 a0 lam0 (l + 1)).2.1) +
        gridDot (admmIter D g rho z0 a0 lam0 (l + 1)).2.2
          (a'' - (admmIter D g rho z0 a0 lam0 (l + 1)).2.1) ≤ g (mgAvg a'') := by
  rw [admmIter_succ, admmStep_def]; exact admmStepLam_subgrad hg hrho _ _ a''

/-- Fejér monotonicity of the shifted ADMM Lyapunov sequence `l ↦ V(a^{l+1}, lam^{l+1})`. -/
theorem antitone_admmLyapunov_iter_succ {I N : ℕ} {D : Fin I → Set (Fin N → ℝ)}
    {g : (Fin N → ℝ) → ℝ} (hD : ∀ i, (D i).Nonempty ∧ IsClosed (D i) ∧ Convex ℝ (D i))
    (hg : ConvexOn ℝ Set.univ g) {rho : ℝ} (hrho : 0 < rho)
    {zStar aStar lamStar : Fin I → Fin N → ℝ} (hsad : IsAdmmSaddlePoint D g zStar aStar lamStar)
    (z0 a0 lam0 : Fin I → Fin N → ℝ) : Antitone fun l ↦ admmLyapunov rho aStar lamStar
      (admmIter D g rho z0 a0 lam0 (l + 1)).2.1 (admmIter D g rho z0 a0 lam0 (l + 1)).2.2 := by
  refine antitone_nat_of_succ_le fun l ↦ ?_
  have hineq := admmLyapunov_step_ineq hD hg hrho hsad
    (z := (admmIter D g rho z0 a0 lam0 (l + 1)).1)
    (admmIter_succ_subgrad D hg hrho z0 a0 lam0 l)
  rw [← admmIter_succ] at hineq
  linarith [mul_nonneg hrho.le (gridNormSq_nonneg ((admmIter D g rho z0 a0 lam0 (l + 2)).1 -
    (admmIter D g rho z0 a0 lam0 (l + 2)).2.1)), mul_nonneg hrho.le (gridNormSq_nonneg
    ((admmIter D g rho z0 a0 lam0 (l + 2)).2.1 - (admmIter D g rho z0 a0 lam0 (l + 1)).2.1))]

private lemma admmIter_step_bounds {I N : ℕ} {D : Fin I → Set (Fin N → ℝ)} {g : (Fin N → ℝ) → ℝ}
    (hD : ∀ i, (D i).Nonempty ∧ IsClosed (D i) ∧ Convex ℝ (D i))
    (hg : ConvexOn ℝ Set.univ g) {rho : ℝ} (hrho : 0 < rho)
    {zStar aStar lamStar : Fin I → Fin N → ℝ} (hsad : IsAdmmSaddlePoint D g zStar aStar lamStar)
    (z0 a0 lam0 : Fin I → Fin N → ℝ) :
    let iter := admmIter D g rho z0 a0 lam0
    Tendsto (fun l ↦ (iter l).1 - (iter l).2.1) atTop (𝓝 0) ∧
      Tendsto (fun l ↦ (iter (l + 2)).2.1 - (iter (l + 1)).2.1) atTop (𝓝 0) ∧
      Tendsto (fun l ↦ (iter (l + 2)).2.2 - (iter (l + 1)).2.2) atTop (𝓝 0) ∧
      ∃ R : ℝ, ∀ l, iter (l + 2) ∈ Metric.closedBall (0 : (Fin I → Fin N → ℝ) ×
        (Fin I → Fin N → ℝ) × (Fin I → Fin N → ℝ)) R := by
  dsimp only; let iter := admmIter D g rho z0 a0 lam0
  let V0 : ℕ → ℝ := fun l ↦ admmLyapunov rho aStar lamStar (iter (l + 1)).2.1 (iter (l + 1)).2.2
  have hV0_anti := antitone_admmLyapunov_iter_succ hD hg hrho hsad z0 a0 lam0
  have hV0_diff := tendsto_diff_of_antitone_nonneg hV0_anti
    fun _ ↦ admmLyapunov_nonneg hrho.le _ _ _ _
  have hstep0 : ∀ l, rho * gridNormSq ((iter (l + 2)).1 - (iter (l + 2)).2.1) +
      rho * gridNormSq ((iter (l + 2)).2.1 - (iter (l + 1)).2.1) ≤ V0 l - V0 (l + 1) := fun l ↦ by
    have hineq := admmLyapunov_step_ineq hD hg hrho hsad (z := (iter (l + 1)).1)
      (admmIter_succ_subgrad D hg hrho z0 a0 lam0 l)
    rw [← admmIter_succ] at hineq
    change V0 (l + 1) + rho * gridNormSq ((iter (l + 2)).1 - (iter (l + 2)).2.1) +
        rho * gridNormSq ((iter (l + 2)).2.1 - (iter (l + 1)).2.1) ≤ V0 l at hineq
    linarith
  have hres_zero2 : Tendsto (fun l ↦ (iter (l + 2)).1 - (iter (l + 2)).2.1) atTop (𝓝 0) :=
    tendsto_sub_of_mul_gridNormSq_le hrho hV0_diff fun l ↦ by
      have h1 := mul_nonneg hrho.le (gridNormSq_nonneg ((iter (l + 2)).2.1 - (iter (l + 1)).2.1))
      simpa only [sub_zero] using (by linarith [hstep0 l] :
        rho * gridNormSq ((iter (l + 2)).1 - (iter (l + 2)).2.1) ≤ V0 l - V0 (l + 1))
  have hda_zero2 : Tendsto (fun l ↦ (iter (l + 2)).2.1 - (iter (l + 1)).2.1) atTop (𝓝 0) :=
    tendsto_sub_of_mul_gridNormSq_le hrho hV0_diff fun l ↦ by
      have h1 := mul_nonneg hrho.le (gridNormSq_nonneg ((iter (l + 2)).1 - (iter (l + 2)).2.1))
      simpa only [sub_zero] using (by linarith [hstep0 l] :
        rho * gridNormSq ((iter (l + 2)).2.1 - (iter (l + 1)).2.1) ≤ V0 l - V0 (l + 1))
  have hdlam_zero2 : Tendsto (fun l ↦ (iter (l + 2)).2.2 - (iter (l + 1)).2.2) atTop (𝓝 0) := by
    rw [show (fun l ↦ (iter (l + 2)).2.2 - (iter (l + 1)).2.2) =
        (fun l ↦ rho • ((iter (l + 2)).1 - (iter (l + 2)).2.1)) from funext fun l ↦ by
      ext i n; have hst := admmIter_succ D g rho z0 a0 lam0 (l + 1)
      simp only [iter, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hst, admmStep_def,
        admmStepLam_apply]; ring]
    simpa only [smul_zero] using hres_zero2.const_smul rho
  refine ⟨(tendsto_add_atTop_iff_nat 2).mp hres_zero2, hda_zero2, hdlam_zero2, ?_⟩
  let B := V0 0; let Ra := √(B / rho) + ‖aStar‖; let Rlam := √(rho * B) + ‖lamStar‖
  refine ⟨max (√(B / rho) + Ra) (max Ra Rlam), fun l ↦ ?_⟩
  obtain ⟨ha_sq, hlam_sq⟩ := admmLyapunov_le_bounds hrho (hV0_anti (Nat.zero_le (l + 1)))
  have hres_sq_le : gridNormSq ((iter (l + 2)).1 - (iter (l + 2)).2.1) ≤ B / rho :=
    (le_div_iff₀ hrho).mpr (by
      have hV0 := hV0_anti (Nat.zero_le l)
      have h2 := mul_nonneg hrho.le (gridNormSq_nonneg ((iter (l + 2)).2.1 - (iter (l + 1)).2.1))
      have h3 := admmLyapunov_nonneg hrho.le aStar lamStar (iter (l + 2)).2.1 (iter (l + 2)).2.2
      linarith [hstep0 l])
  have ha_norm : ‖(iter (l + 2)).2.1‖ ≤ Ra := (norm_le_norm_sub_add _ aStar).trans
    (add_le_add ((norm_le_sqrt_gridNormSq _).trans (Real.sqrt_le_sqrt ha_sq)) le_rfl)
  have hlam_norm : ‖(iter (l + 2)).2.2‖ ≤ Rlam := (norm_le_norm_sub_add _ lamStar).trans
    (add_le_add ((norm_le_sqrt_gridNormSq _).trans (Real.sqrt_le_sqrt hlam_sq)) le_rfl)
  have hz_norm : ‖(iter (l + 2)).1‖ ≤ √(B / rho) + Ra := (norm_le_norm_sub_add _
    (iter (l + 2)).2.1).trans (add_le_add ((norm_le_sqrt_gridNormSq _).trans
      (Real.sqrt_le_sqrt hres_sq_le)) ha_norm)
  rw [Metric.mem_closedBall, dist_zero_right]; simp only [Prod.norm_def, max_le_iff]
  exact ⟨hz_norm.trans (le_max_left _ _),
    ha_norm.trans ((le_max_left _ _).trans (le_max_right _ _)),
    hlam_norm.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

private lemma tendsto_shift_sub {I N : ℕ} (u : ℕ → Fin I → Fin N → ℝ) {κ : ℕ → ℕ}
    {x : Fin I → Fin N → ℝ} (hκ : StrictMono κ)
    (hu : Tendsto (fun j ↦ u (κ j + 2)) atTop (𝓝 x))
    (hd : Tendsto (fun l ↦ u (l + 2) - u (l + 1)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ u (κ j + 1)) atTop (𝓝 x) := by
  have hd' : Tendsto (fun j ↦ u (κ j + 2) - u (κ j + 1)) atTop (𝓝 0) :=
    hd.comp hκ.tendsto_atTop
  rw [show (fun j ↦ u (κ j + 1)) = (fun j ↦ u (κ j + 2) - (u (κ j + 2) - u (κ j + 1))) from
    funext fun _ ↦ by abel]
  simpa only [sub_zero] using hu.sub hd'
private lemma admmIter_cluster_isAdmmSaddlePoint {I N : ℕ} {D : Fin I → Set (Fin N → ℝ)}
    {g : (Fin N → ℝ) → ℝ} (hD : ∀ i, (D i).Nonempty ∧ IsClosed (D i) ∧ Convex ℝ (D i))
    (hg : ConvexOn ℝ Set.univ g) {rho : ℝ} (hrho : 0 < rho) (z0 a0 lam0 : Fin I → Fin N → ℝ)
    {κ : ℕ → ℕ} (hκ_mono : StrictMono κ)
    (hres : Tendsto (fun l ↦ (admmIter D g rho z0 a0 lam0 l).1 -
      (admmIter D g rho z0 a0 lam0 l).2.1) atTop (𝓝 0))
    (hda : Tendsto (fun l ↦ (admmIter D g rho z0 a0 lam0 (l + 2)).2.1 -
      (admmIter D g rho z0 a0 lam0 (l + 1)).2.1) atTop (𝓝 0))
    (hdlam : Tendsto (fun l ↦ (admmIter D g rho z0 a0 lam0 (l + 2)).2.2 -
      (admmIter D g rho z0 a0 lam0 (l + 1)).2.2) atTop (𝓝 0))
    {zHat aHat lamHat : Fin I → Fin N → ℝ}
    (hsub : Tendsto (fun j ↦ admmIter D g rho z0 a0 lam0 (κ j + 2)) atTop
      (𝓝 (zHat, aHat, lamHat))) : IsAdmmSaddlePoint D g zHat aHat lamHat := by
  let iter := admmIter D g rho z0 a0 lam0
  have hsub_z : Tendsto (fun j ↦ (iter (κ j + 2)).1) atTop (𝓝 zHat) :=
    continuous_fst.continuousAt.tendsto.comp hsub
  have hsub_a : Tendsto (fun j ↦ (iter (κ j + 2)).2.1) atTop (𝓝 aHat) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hsub
  have hsub_lam : Tendsto (fun j ↦ (iter (κ j + 2)).2.2) atTop (𝓝 lamHat) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hsub
  have hz_eq_a : zHat = aHat := sub_eq_zero.mp (tendsto_nhds_unique (hsub_z.sub hsub_a)
    (((tendsto_add_atTop_iff_nat 2).mpr hres).comp hκ_mono.tendsto_atTop))
  have hsub_a1 := tendsto_shift_sub (fun l ↦ (iter l).2.1) hκ_mono hsub_a hda
  have hsub_lam1 := tendsto_shift_sub (fun l ↦ (iter l).2.2) hκ_mono hsub_lam hdlam
  refine ⟨fun i ↦ ?_, hz_eq_a, fun i w hw ↦ ?_, fun a' ↦ ?_⟩
  · have hz_mem : ∀ j, (iter (κ j + 2)).1 i ∈ D i := fun j ↦ by
      rw [show (iter (κ j + 2)).1 = (admmIter D g rho z0 a0 lam0 (κ j + 2)).1 from rfl,
        admmIter_succ_z]
      exact admmStepZ_mem (hD i).1 (hD i).2.1 (hD i).2.2 hrho _ _
    exact (hD i).2.1.mem_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hsub_z)
      (Eventually.of_forall hz_mem)
  · have hge : ∀ j, 0 ≤ dotProduct ((iter (κ j + 1)).2.2 i +
        rho • ((iter (κ j + 2)).1 i - (iter (κ j + 1)).2.1 i)) (w - (iter (κ j + 2)).1 i) :=
      fun j ↦ by
        rw [show (iter (κ j + 2)).1 = (admmIter D g rho z0 a0 lam0 (κ j + 2)).1 from rfl,
          admmIter_succ_z]; exact dot_admmStepZ_nonneg (hD i).1 (hD i).2.1 (hD i).2.2 hrho _ _ hw
    have hdot_cont : Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ dotProduct p.1 p.2) := by
      simp only [dotProduct]; fun_prop
    have h1 := ((continuous_apply i).continuousAt.tendsto.comp hsub_lam1).add
      ((((continuous_apply i).continuousAt.tendsto.comp hsub_z).sub
        ((continuous_apply i).continuousAt.tendsto.comp hsub_a1)).const_smul rho)
    have hlim := hdot_cont.continuousAt.tendsto.comp (h1.prodMk_nhds
      ((tendsto_const_nhds (x := w)).sub ((continuous_apply i).continuousAt.tendsto.comp hsub_z)))
    rw [hz_eq_a, sub_self, smul_zero, add_zero, ← hz_eq_a] at hlim
    exact ge_of_tendsto hlim (Eventually.of_forall hge)
  · have hg_lim := ((continuous_of_convexOn_univ hg).comp
      continuous_mgAvg_local).continuousAt.tendsto.comp hsub_a
    have hdot_cont : Continuous (fun p : (Fin I → Fin N → ℝ) × (Fin I → Fin N → ℝ) ↦
        ∑ i : Fin I, dotProduct (p.1 i) (a' i - p.2 i)) := by simp only [dotProduct]; fun_prop
    exact le_of_tendsto (hg_lim.add (hdot_cont.continuousAt.tendsto.comp
      (hsub_lam.prodMk_nhds hsub_a))) (Eventually.of_forall fun j ↦
        admmIter_succ_subgrad D hg hrho z0 a0 lam0 (κ j + 1) a')

/-- General convex convergence of ADMM (Eq. (10)) for any nonempty compact convex
local sets `D i`, globally convex `g`, and penalty `0 < rho`. -/
theorem admm_converges_of_convexOn {I N : ℕ} {D : Fin I → Set (Fin N → ℝ)}
    {g : (Fin N → ℝ) → ℝ} (hD : ∀ i, (D i).Nonempty ∧ IsCompact (D i) ∧ Convex ℝ (D i))
    (hg : ConvexOn ℝ Set.univ g) {rho : ℝ} (hrho : 0 < rho) (z0 a0 lam0 : Fin I → Fin N → ℝ) :
    Tendsto (fun l ↦ (admmIter D g rho z0 a0 lam0 l).1 -
        (admmIter D g rho z0 a0 lam0 l).2.1) atTop (𝓝 0) ∧
      Tendsto (fun l ↦ g (mgAvg (admmIter D g rho z0 a0 lam0 l).2.1))
        atTop (𝓝 (admmOptimalValue D g)) ∧
      (∃ lamStar, IsAdmmDualOptimal D g lamStar ∧
        Tendsto (fun l ↦ (admmIter D g rho z0 a0 lam0 l).2.2) atTop (𝓝 lamStar)) ∧
      (∃ zStar, (∀ i, zStar i ∈ D i) ∧ IsAdmmPrimalOptimal D g zStar zStar ∧
        Tendsto (fun l ↦ (admmIter D g rho z0 a0 lam0 l).1) atTop (𝓝 zStar) ∧
        Tendsto (fun l ↦ (admmIter D g rho z0 a0 lam0 l).2.1) atTop (𝓝 zStar)) := by
  have hD_cl : ∀ i, (D i).Nonempty ∧ IsClosed (D i) ∧ Convex ℝ (D i) :=
    fun i ↦ ⟨(hD i).1, (hD i).2.1.isClosed, (hD i).2.2⟩
  let iter := admmIter D g rho z0 a0 lam0
  obtain ⟨_, _, _, hsad0⟩ := exists_isAdmmSaddlePoint hD hg
  obtain ⟨hres_zero, hda_zero2, hdlam_zero2, R, hbdd⟩ :=
    admmIter_step_bounds hD_cl hg hrho hsad0 z0 a0 lam0
  obtain ⟨⟨zHat, aHat, lamHat⟩, _, κ, hκ_mono, hsub⟩ :=
    (isCompact_closedBall (0 : (Fin I → Fin N → ℝ) × (Fin I → Fin N → ℝ) ×
      (Fin I → Fin N → ℝ)) R).tendsto_subseq hbdd
  have hsadHat := admmIter_cluster_isAdmmSaddlePoint hD_cl hg hrho z0 a0 lam0 hκ_mono
    hres_zero hda_zero2 hdlam_zero2 hsub
  let VHat : ℕ → ℝ := fun l ↦
    admmLyapunov rho aHat lamHat (iter (l + 1)).2.1 (iter (l + 1)).2.2
  have hVHat_zero : Tendsto VHat atTop (𝓝 0) := by
    refine tendsto_zero_of_antitone_subseq
      (antitone_admmLyapunov_iter_succ hD_cl hg hrho hsadHat z0 a0 lam0)
      (fun _ ↦ admmLyapunov_nonneg hrho.le _ _ _ _)
      ((strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_succ_self _).comp hκ_mono) ?_
    have ha_sq := tendsto_gridNormSq_of_tendsto
      ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hsub)
    have hlam_sq := tendsto_gridNormSq_of_tendsto
      ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hsub)
    change Tendsto (fun j ↦ rho * gridNormSq ((iter (κ j + 2)).2.1 - aHat) +
        rho⁻¹ * gridNormSq ((iter (κ j + 2)).2.2 - lamHat)) atTop (𝓝 0)
    simpa only [Function.comp_def, mul_zero, add_zero] using
      (ha_sq.const_mul rho).add (hlam_sq.const_mul rho⁻¹)
  have ha_full : Tendsto (fun l ↦ (iter l).2.1) atTop (𝓝 zHat) :=
    hsadHat.2.1 ▸ (tendsto_add_atTop_iff_nat 1).mp (tendsto_sub_of_mul_gridNormSq_le hrho
      hVHat_zero fun l ↦ by
        have h := (le_div_iff₀ hrho).mp (admmLyapunov_le_bounds hrho (le_refl (VHat l))).1
        rwa [mul_comm] at h)
  have hlam_full : Tendsto (fun l ↦ (iter l).2.2) atTop (𝓝 lamHat) :=
    (tendsto_add_atTop_iff_nat 1).mp (tendsto_sub_of_mul_gridNormSq_le (inv_pos.mpr hrho)
      hVHat_zero fun l ↦ by
        have hmul := mul_le_mul_of_nonneg_left
          (admmLyapunov_le_bounds hrho (le_refl (VHat l))).2 (inv_pos.mpr hrho).le
        rwa [← mul_assoc, inv_mul_cancel₀ hrho.ne', one_mul] at hmul)
  have hz_full : Tendsto (fun l ↦ (iter l).1) atTop (𝓝 zHat) := by
    rw [show (fun l ↦ (iter l).1) = (fun l ↦ ((iter l).1 - (iter l).2.1) + (iter l).2.1) from
      funext fun _ ↦ by abel]
    simpa only [zero_add] using hres_zero.add ha_full
  have hg_full : Tendsto (fun l ↦ g (mgAvg (iter l).2.1)) atTop (𝓝 (admmOptimalValue D g)) := by
    rw [show admmOptimalValue D g = g (mgAvg zHat) from hsadHat.2.1 ▸
      admmOptimalValue_eq_of_isAdmmPrimalOptimal hsadHat.isAdmmPrimalOptimal]
    exact ((continuous_of_convexOn_univ hg).comp continuous_mgAvg_local).continuousAt.tendsto.comp
      ha_full
  have hprimal : IsAdmmPrimalOptimal D g zHat zHat := by
    have hp := hsadHat.isAdmmPrimalOptimal; rwa [← hsadHat.2.1] at hp
  exact ⟨hres_zero, hg_full, ⟨lamHat, ⟨zHat, aHat, hsadHat⟩, hlam_full⟩,
    ⟨zHat, hsadHat.1, hprimal, hz_full, ha_full⟩⟩

/-- **ADMM convergence theorem** (Theorem 1, `arxiv-version.tex:439`). -/
theorem thm_ADMM {I N : ℕ} {D : Fin I → Set (Fin N → ℝ)} {g : (Fin N → ℝ) → ℝ}
    (hD : ∀ i, (D i).Nonempty ∧ IsCompact (D i) ∧ Convex ℝ (D i))
    (hg : StrictConvexOn ℝ Set.univ g) {rho : ℝ} (hrho : 0 < rho) (z0 a0 lam0 : Fin I → Fin N → ℝ) :
    Tendsto (fun l ↦ (admmIter D g rho z0 a0 lam0 l).1 -
        (admmIter D g rho z0 a0 lam0 l).2.1) atTop (𝓝 0) ∧
      Tendsto (fun l ↦ g (mgAvg (admmIter D g rho z0 a0 lam0 l).2.1))
        atTop (𝓝 (admmOptimalValue D g)) ∧
      (∃ lamStar, IsAdmmDualOptimal D g lamStar ∧
        Tendsto (fun l ↦ (admmIter D g rho z0 a0 lam0 l).2.2) atTop (𝓝 lamStar)) ∧
      (∃ zStar, IsAdmmPrimalOptimal D g zStar zStar ∧
        Tendsto (fun l ↦ (admmIter D g rho z0 a0 lam0 l).1) atTop (𝓝 zStar) ∧
        Tendsto (fun l ↦ (admmIter D g rho z0 a0 lam0 l).2.1) atTop (𝓝 zStar) ∧
        ∀ z' a', IsAdmmPrimalOptimal D g z' a' → mgAvg z' = mgAvg zStar) := by
  obtain ⟨h1, h2, h3, zStar, _, hzOpt, hz_lim, ha_lim⟩ :=
    admm_converges_of_convexOn hD hg.convexOn hrho z0 a0 lam0
  refine ⟨h1, h2, h3, zStar, hzOpt, hz_lim, ha_lim, fun z' a' hz' ↦ ?_⟩
  have hS_conv : Convex ℝ (mgAvg '' (Set.univ.pi D)) :=
    (convex_pi fun i _ ↦ (hD i).2.2).linear_image (mgAvgLinearLocal I N)
  refine (hg.subset (Set.subset_univ _) hS_conv).eq_of_isMinOn ?_ ?_
    ⟨z', fun i _ ↦ hz'.1.1 i, rfl⟩ ⟨zStar, fun i _ ↦ hzOpt.1.1 i, rfl⟩
  · refine isMinOn_iff.mpr ?_; rintro _ ⟨y, hy, rfl⟩
    have hza : z' = a' := hz'.1.2; have hmin := hz'.2 y y ⟨fun i ↦ hy i (mem_univ i), rfl⟩
    rwa [← hza] at hmin
  · refine isMinOn_iff.mpr ?_; rintro _ ⟨y, hy, rfl⟩
    exact hzOpt.2 y y ⟨fun i ↦ hy i (mem_univ i), rfl⟩

private lemma gLp_convex_diff {N : ℕ} {g : (Fin N → ℝ) → ℝ} (hg : ConvexOn ℝ Set.univ g)
    (hg_diff : Differentiable ℝ g) :
    ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin N) ↦ g y.ofLp) ∧
      Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin N) ↦ g y.ofLp) :=
  ⟨⟨convex_univ, fun x _ y _ _ _ ha hb hab ↦ hg.2 (mem_univ x.ofLp) (mem_univ y.ofLp) ha hb hab⟩,
    hg_diff.comp (EuclideanSpace.equiv (Fin N) ℝ).differentiable⟩

private lemma hasFDerivAt_innerSL_of_diff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {x : H} (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt f (innerSL ℝ (gradient f x)) x := by
  have heq : InnerProductSpace.toDual ℝ H (gradient f x) = innerSL ℝ (gradient f x) := by
    ext w; simp
  exact heq ▸ hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt

private lemma gradient_eq_of_isMinOn_sub_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {gLp : H → ℝ}
    (_hg_conv : ConvexOn ℝ Set.univ gLp) (hg_diff : Differentiable ℝ gLp)
    (u zStar : H) (hmin : IsMinOn (fun y ↦ gLp y - ⟪u, y⟫_ℝ) Set.univ zStar) :
    gradient gLp zStar = u := by
  have hfd : HasFDerivAt (fun y ↦ gLp y - ⟪u, y⟫_ℝ)
      (innerSL ℝ (gradient gLp zStar) - innerSL ℝ u) zStar :=
    (hasFDerivAt_innerSL_of_diff (hg_diff zStar)).sub (innerSL ℝ u).hasFDerivAt
  have h0 := sub_eq_zero.mp ((hmin.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero hfd)
  have hinner : ∀ w, ⟪gradient gLp zStar - u, w⟫_ℝ = 0 := fun w ↦ by
    have hw := congrArg (fun L : H →L[ℝ] ℝ ↦ L w) h0
    simp only [innerSL_apply_apply] at hw
    rw [inner_sub_left, hw, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hinner (gradient gLp zStar - u)))

private lemma tendsto_slope_line_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {x y : H} (hf : DifferentiableAt ℝ f x) :
    Tendsto (slope (fun t : ℝ ↦ f (x + t • (y - x))) 0) (𝓝[>] 0) (𝓝 ⟪gradient f x, y - x⟫_ℝ) := by
  have hγ : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hfd : HasFDerivAt f (innerSL ℝ (gradient f x)) (x + (0 : ℝ) • (y - x)) := by
    simpa only [zero_smul, add_zero] using hasFDerivAt_innerSL_of_diff hf
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x))) ⟪gradient f x, y - x⟫_ℝ 0 := by
    simpa [Function.comp_def, innerSL_apply_apply] using (hfd.comp 0 hγ.hasFDerivAt).hasDerivAt
  exact (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
    (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))

private lemma convex_tangent_le_of_diff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {gLp : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ gLp) (hg_diff : Differentiable ℝ gLp) (x y : H) :
    gLp x + ⟪gradient gLp x, y - x⟫_ℝ ≤ gLp y := by
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      slope (fun t : ℝ ↦ gLp (x + t • (y - x))) 0 t ≤ gLp y - gLp x := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    rw [slope_def_field, sub_zero, zero_smul, add_zero, div_le_iff₀ ht.1]
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by
      simp only [sub_smul, one_smul, smul_sub]; abel
    have hgc := hg_conv.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr ht.2) ht.1.le (by ring)
    rw [hcomb]; simp only [smul_eq_mul] at hgc; linarith
  linarith [le_of_tendsto (tendsto_slope_line_gradient (hg_diff x)) hle]

private lemma gradient_eq_of_isMinOn_convex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {gLp : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ gLp) (hg_diff : Differentiable ℝ gLp)
    {S : Set H} (hS_conv : Convex ℝ S) {z₁ z₂ : H} (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S)
    (hmin₁ : IsMinOn gLp S z₁) (hmin₂ : IsMinOn gLp S z₂) : gradient gLp z₁ = gradient gLp z₂ := by
  have heq_val : gLp z₁ = gLp z₂ := le_antisymm (hmin₁ hz₂) (hmin₂ hz₁)
  have hzero_dir : ⟪gradient gLp z₁, z₂ - z₁⟫_ℝ = 0 := by
    have hγ_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, gLp (z₁ + t • (z₂ - z₁)) = gLp z₁ := fun t ht ↦ by
      have hcomb : z₁ + t • (z₂ - z₁) = (1 - t) • z₁ + t • z₂ := by
        simp only [sub_smul, one_smul, smul_sub]; abel
      refine le_antisymm ?_ (hmin₁ (hcomb ▸ hS_conv hz₁ hz₂ (sub_nonneg.mpr ht.2) ht.1 (by ring)))
      rw [hcomb]
      have hgc := hg_conv.2 (mem_univ z₁) (mem_univ z₂) (sub_nonneg.mpr ht.2) ht.1 (by ring)
      simp only [smul_eq_mul, heq_val] at hgc; linarith
    have hslope0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope (fun t : ℝ ↦ gLp (z₁ + t • (z₂ - z₁))) 0 t = 0 := by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      rw [slope_def_field, zero_smul, add_zero, hγ_eq t ⟨ht.1.le, ht.2⟩, sub_self, zero_div]
    exact tendsto_nhds_unique (tendsto_slope_line_gradient (hg_diff z₁))
      ((tendsto_const_nhds (x := (0 : ℝ))).congr' (hslope0.mono fun _ h ↦ h.symm))
  have hmin_z1 : IsMinOn (fun y ↦ gLp y - ⟪gradient gLp z₁, y⟫_ℝ) Set.univ z₁ :=
    isMinOn_iff.mpr fun y _ ↦ by
      have htan := convex_tangent_le_of_diff hg_conv hg_diff z₁ y
      rw [inner_sub_right] at htan; linarith
  exact (gradient_eq_of_isMinOn_sub_inner hg_conv hg_diff _ z₂ (isMinOn_iff.mpr fun y hy ↦ by
    rw [show gLp z₂ - ⟪gradient gLp z₁, z₂⟫_ℝ = gLp z₁ - ⟪gradient gLp z₁, z₁⟫_ℝ from by
      rw [heq_val]; rw [inner_sub_right] at hzero_dir; linarith]
    exact hmin_z1 hy)).symm

/-- Every saddle-point multiplier of Eq. (9) with differentiable convex `g` and
`0 < I` satisfies `WithLp.toLp 2 (lamStar i) = (I : ℝ)⁻¹ • ∇g(mgAvg zStar)` for every `i`. -/
theorem isAdmmSaddlePoint_lam_eq_inv_card_smul_gradient {I N : ℕ} (hI : 0 < I)
    {D : Fin I → Set (Fin N → ℝ)} {g : (Fin N → ℝ) → ℝ} (hg : ConvexOn ℝ Set.univ g)
    (hg_diff : Differentiable ℝ g) {zStar aStar lamStar : Fin I → Fin N → ℝ}
    (hsad : IsAdmmSaddlePoint D g zStar aStar lamStar) (i : Fin I) :
    WithLp.toLp 2 (lamStar i) = (I : ℝ)⁻¹ • gradient
      (fun y : EuclideanSpace ℝ (Fin N) ↦ g y.ofLp) (WithLp.toLp 2 (mgAvg zStar)) := by
  classical
  have hle : ∀ j k : Fin I, ∀ n : Fin N, lamStar j n ≤ lamStar k n := fun j k n ↦ by
    let delta : Fin I → Fin N → ℝ :=
      fun r m ↦ if m = n then (if r = j then 1 else 0) - (if r = k then 1 else 0) else 0
    have havg : mgAvg (aStar + delta) = mgAvg aStar := by
      ext m; simp only [mgAvg_apply, Pi.add_apply, Finset.sum_add_distrib]
      rw [show ∑ r : Fin I, delta r m = 0 from by
        by_cases hm : m = n <;> simp [delta, hm, Finset.sum_sub_distrib], add_zero]
    have hsub := hsad.2.2.2 (aStar + delta); rw [havg] at hsub
    have hdot : ∑ r : Fin I, dotProduct (lamStar r) ((aStar + delta) r - aStar r) =
        lamStar j n - lamStar k n := by
      simp_rw [show ∀ r, (aStar + delta) r - aStar r = delta r from fun r ↦ by ext m; simp,
        dotProduct, delta]
      have h2 : ∀ r : Fin I, ∑ m : Fin N, lamStar r m * (if m = n then
          (if r = j then (1 : ℝ) else 0) - (if r = k then 1 else 0) else 0) =
          (if r = j then lamStar r n else 0) - (if r = k then lamStar r n else 0) :=
        fun r ↦ by simp [mul_ite, mul_sub]
      simp only [h2, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hdot] at hsub; linarith
  have hcons : ∀ j k : Fin I, lamStar j = lamStar k :=
    fun j k ↦ funext fun n ↦ le_antisymm (hle j k n) (hle k j n)
  obtain ⟨hgLp_conv, hgLp_diff⟩ := gLp_convex_diff hg hg_diff
  let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 ((I : ℝ) • lamStar i)
  have hI0 : (I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hI.ne'
  have hmin : IsMinOn (fun y : EuclideanSpace ℝ (Fin N) ↦ g y.ofLp - ⟪u, y⟫_ℝ) Set.univ
      (WithLp.toLp 2 (mgAvg zStar)) := isMinOn_iff.mpr fun y _ ↦ by
    have hsub := hsad.2.2.2 (fun _ ↦ y.ofLp)
    have havg_y : mgAvg (fun _ : Fin I ↦ y.ofLp) = y.ofLp := by
      ext n; simp only [mgAvg_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; field_simp [hI0]
    have hsum_dot : ∑ j : Fin I, dotProduct (lamStar j) (y.ofLp - aStar j) =
        ⟪u, y - WithLp.toLp 2 (mgAvg zStar)⟫_ℝ := by
      simp only [dotProduct, Pi.sub_apply]; rw [PiLp.inner_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [show ∑ j : Fin I, lamStar j n * (y.ofLp n - aStar j n) =
          (I : ℝ) * lamStar i n * (y.ofLp n - mgAvg zStar n) from by
        simp_rw [fun j ↦ congrFun (hcons j i) n, ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mgAvg_apply,
          hsad.2.1]; field_simp [hI0]]
      simp only [Real.inner_apply, PiLp.sub_apply, u, Pi.smul_apply, smul_eq_mul]
    rw [havg_y, hsum_dot, ← hsad.2.1, inner_sub_right] at hsub; linarith
  rw [gradient_eq_of_isMinOn_sub_inner hgLp_conv hgLp_diff u _ hmin]
  ext n; simp only [PiLp.smul_apply, smul_eq_mul, u, Pi.smul_apply]; field_simp [hI0]

/-- Uniqueness of the dual optimal multiplier (`∃! lamStar, IsAdmmDualOptimal D g lamStar`) when
`g` is globally convex and differentiable and `0 < I`. -/
theorem existsUnique_isAdmmDualOptimal_of_differentiable {I N : ℕ} (hI : 0 < I)
    {D : Fin I → Set (Fin N → ℝ)} {g : (Fin N → ℝ) → ℝ}
    (hD : ∀ i, (D i).Nonempty ∧ IsCompact (D i) ∧ Convex ℝ (D i))
    (hg : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g) :
    ∃! lamStar, IsAdmmDualOptimal D g lamStar := by
  obtain ⟨z0Star, a0Star, lam0Star, hsad0⟩ := exists_isAdmmSaddlePoint hD hg
  refine ⟨lam0Star, ⟨z0Star, a0Star, hsad0⟩, fun lam' ⟨z', a', hsad'⟩ ↦ ?_⟩
  obtain ⟨hgLp_conv, hgLp_diff⟩ := gLp_convex_diff hg hg_diff
  let S : Set (EuclideanSpace ℝ (Fin N)) := WithLp.toLp 2 '' (mgAvg '' (Set.univ.pi D))
  have hS_conv : Convex ℝ S :=
    ((convex_pi fun i _ ↦ (hD i).2.2).linear_image (mgAvgLinearLocal I N)).linear_image
      (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap
  have hgrad_eq : gradient (fun y : EuclideanSpace ℝ (Fin N) ↦ g y.ofLp)
        (WithLp.toLp 2 (mgAvg z')) =
      gradient (fun y : EuclideanSpace ℝ (Fin N) ↦ g y.ofLp)
        (WithLp.toLp 2 (mgAvg z0Star)) :=
    gradient_eq_of_isMinOn_convex hgLp_conv hgLp_diff hS_conv
      ⟨mgAvg z', ⟨z', fun i _ ↦ hsad'.1 i, rfl⟩, rfl⟩
      ⟨mgAvg z0Star, ⟨z0Star, fun i _ ↦ hsad0.1 i, rfl⟩, rfl⟩
      (by rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩; have h := hsad'.isAdmmPrimalOptimal
          rw [← hsad'.2.1] at h; exact h.2 y y ⟨fun i ↦ hy i (mem_univ i), rfl⟩)
      (by rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩; have h := hsad0.isAdmmPrimalOptimal
          rw [← hsad0.2.1] at h; exact h.2 y y ⟨fun i ↦ hy i (mem_univ i), rfl⟩)
  ext i n
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin N) ↦ p.ofLp n)
    (isAdmmSaddlePoint_lam_eq_inv_card_smul_gradient hI hg hg_diff hsad' i)
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin N) ↦ p.ofLp n)
    (isAdmmSaddlePoint_lam_eq_inv_card_smul_gradient hI hg hg_diff hsad0 i)
  change lam' i n = _ at h1; change lam0Star i n = _ at h0; rw [h1, h0, hgrad_eq]
/-- Convergence of ADMM on the lower-level microgrid problem Eq. (6). -/
theorem lowerProblem_admm_converges {I N : ℕ} (hI : 0 < I)
    (params : Fin I → BatteryParams) (x0 : Fin I → ℝ) (w : Fin I → Fin N → ℝ)
    (zetaBar : Fin N → ℝ) (hx0 : ∀ i : Fin I, x0 i ∈ stateSet (params i))
    {rho : ℝ} (hrho : 0 < rho) (z0 a0 lam0 : Fin I → Fin N → ℝ) :
    let D : Fin I → Set (Fin N → ℝ) := fun i ↦ feasibleOutputSet (params i) (x0 i) (w i)
    let iter := admmIter D (lowerCost zetaBar) rho z0 a0 lam0
    (∀ i, (D i).Nonempty ∧ IsCompact (D i) ∧ Convex ℝ (D i)) ∧
      StrictConvexOn ℝ Set.univ (lowerCost zetaBar) ∧ Differentiable ℝ (lowerCost zetaBar) ∧
      (∃ zBarStar lamStar,
        (∃! zBar, zBar ∈ mgAvgFeasibleSet params x0 (mgAvg w) ∧
          IsMinOn (lowerCost zetaBar) (mgAvgFeasibleSet params x0 (mgAvg w)) zBar) ∧
        (∃! lam, IsAdmmDualOptimal D (lowerCost zetaBar) lam) ∧
        IsAdmmDualOptimal D (lowerCost zetaBar) lamStar ∧
        Tendsto (fun l ↦ (iter l).1 - (iter l).2.1) atTop (𝓝 0) ∧
        Tendsto (fun l ↦ mgAvg (iter l).1) atTop (𝓝 zBarStar) ∧
        Tendsto (fun l ↦ mgAvg (iter l).2.1) atTop (𝓝 zBarStar) ∧
        Tendsto (fun l ↦ lowerCost zetaBar (mgAvg (iter l).2.1)) atTop
          (𝓝 (admmOptimalValue D (lowerCost zetaBar))) ∧
        Tendsto (fun l ↦ (iter l).2.2) atTop (𝓝 lamStar)) := by
  dsimp only; let D := fun i ↦ feasibleOutputSet (params i) (x0 i) (w i)
  have hD : ∀ i, (D i).Nonempty ∧ IsCompact (D i) ∧ Convex ℝ (D i) := fun i ↦
    ⟨feasibleOutputSet_nonempty (params i) (hx0 i) (w i),
      isCompact_feasibleOutputSet (params i) (x0 i) (w i),
      convex_feasibleOutputSet (params i) (x0 i) (w i)⟩
  have hsc := strictConvexOn_lowerCost zetaBar
  have hdiff : Differentiable ℝ (lowerCost zetaBar) := by
    rw [lowerCost_def zetaBar, show (fun zBar : Fin N → ℝ ↦ ∑ n : Fin N, (zetaBar n - zBar n) ^ 2) =
        fun zBar ↦ ∑ n : Fin N, (zetaBar n - zBar n) * (zetaBar n - zBar n) from
      funext fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ sq _]
    intro zBar; have hsub : ∀ n : Fin N, DifferentiableAt ℝ
        (fun y : Fin N → ℝ ↦ zetaBar n - y n) zBar := fun n ↦
      (differentiableAt_const (zetaBar n)).sub (differentiableAt_pi.mp differentiableAt_id n)
    exact DifferentiableAt.fun_sum fun n _ ↦ (hsub n).fun_mul (hsub n)
  obtain ⟨hres, hcost, ⟨lamStar, hlamOpt, hlamLim⟩, ⟨zStar, _, hzLim, haLim, _⟩⟩ :=
    thm_ADMM hD hsc hrho z0 a0 lam0
  obtain ⟨lamUniq, _, hlam_uniq⟩ :=
    existsUnique_isAdmmDualOptimal_of_differentiable hI hD hsc.convexOn hdiff
  refine ⟨hD, hsc, hdiff, mgAvg zStar, lamStar,
    existsUnique_isMinOn_lowerCost_mgAvgFeasibleSet params x0 (mgAvg w) zetaBar hx0,
    ⟨lamStar, hlamOpt, fun lam hl ↦ (hlam_uniq lam hl).trans (hlam_uniq lamStar hlamOpt).symm⟩,
    hlamOpt, hres, continuous_mgAvg_local.continuousAt.tendsto.comp hzLim,
    continuous_mgAvg_local.continuousAt.tendsto.comp haLim, hcost, hlamLim⟩
/-- Non-vacuity check on the Section 5.2 mean battery parameters (`I = 2`, `N = 6`, `rho = 1`). -/
theorem paperBatteryMean_admm_converges (w : Fin 2 → Fin 6 → ℝ) (zetaBar : Fin 6 → ℝ) :
    let D : Fin 2 → Set (Fin 6 → ℝ) :=
      fun i ↦ feasibleOutputSet paperBatteryMean paperInitialSoc (w i)
    let iter := admmIter D (lowerCost zetaBar) 1 0 0 0
    ∃ zBarStar lamStar,
      (∃! lam, IsAdmmDualOptimal D (lowerCost zetaBar) lam) ∧
      Tendsto (fun l ↦ (iter l).1 - (iter l).2.1) atTop (𝓝 0) ∧
      Tendsto (fun l ↦ mgAvg (iter l).1) atTop (𝓝 zBarStar) ∧
      Tendsto (fun l ↦ lowerCost zetaBar (mgAvg (iter l).2.1)) atTop
        (𝓝 (admmOptimalValue D (lowerCost zetaBar))) ∧
      Tendsto (fun l ↦ (iter l).2.2) atTop (𝓝 lamStar) := by
  obtain ⟨_, _, _, zBarStar, lamStar, _, huniq, _, hres, hzAvg, _, hcost, hlam⟩ :=
    lowerProblem_admm_converges (by norm_num : 0 < 2) (fun _ ↦ paperBatteryMean)
      (fun _ ↦ paperInitialSoc) w zetaBar (fun _ ↦ paperInitialSoc_mem_stateSet) one_pos 0 0 0
  exact ⟨zBarStar, lamStar, huniq, hres, hzAvg, hcost, hlam⟩
end AdmmConvergence
end Papers.arxiv_1911_04547
end

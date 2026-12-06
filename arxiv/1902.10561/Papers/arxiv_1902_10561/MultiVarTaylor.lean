module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Roy, Geetanjali Panda, "Expansion
   of Generalized Hukuhara Differentiable Interval Valued Function", arXiv:1902.10561,
   https://arxiv.org/abs/1902.10561. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1902_10561.Preliminaries
public import Papers.arxiv_1902_10561.MultivariateCalculus
public import Papers.arxiv_1902_10561.SecondOrderHessian
public import Papers.arxiv_1902_10561.SingleVarExpansion
public import PaperLib.Analysis.IntervalCalculus.Multivariate
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Taylor

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiff.FDerivApply

/-!
# Multivariate Interval Taylor Expansion (Theorem 4.5, Eq. (19))

This module formalizes Section 4.2 up to Theorem 4.5 (Eq. (19), `main.tex:763-774`) of Priyanka Roy
and Geetanjali Panda, *"Expansion of Generalized Hukuhara Differentiable Interval Valued
Function"*, `arXiv:1902.10561` (`main.tex`, lines 763–799). The counterexamples to the unamended
statement of Theorem 4.5 appear in `Papers.arxiv_1902_10561.MultiVarTaylorCounterexamples`.

## Main declarations

* `iteratedRealPartial`, `iteratedIntervalPartial`, `HasIteratedIntervalPartialOn`: higher-order
  scalar and partial gH-derivatives $\frac{\partial^k \hat{f}}{\partial x_{i_1}\cdots
  \partial x_{i_k}}$.
* `multiVarTaylorTerm`, `multiVarTaylorPoly`: homogeneous multivariate Taylor terms and the
  degree-$(s-1)$ interval Taylor polynomial.
* `contDiffOn_iteratedRealPartial`, `iteratedDeriv_comp_affine`,
  `iteratedIntervalPartial_endpoints_of_isCompMuIncreasingOn`, `multiVarTaylorPoly_fst_eq`,
  `multiVarTaylorPoly_snd_eq`: chain rule along line segments and endpoint identification under
  componentwise $\mu$-increasingness.
* `thm4_5_cauchy_repair_Ioo`, `thm4_5_cauchy_repair`, `thm4_5_lagrange_repair`: repaired
  multivariate Cauchy and Lagrange Taylor inclusion theorems under $C^s$ endpoints, componentwise
  $\mu$-increasingness up to order $s - 2$, and $a_i \le x_i$.

## Source correspondence

* `main.tex` (`arXiv:1902.10561`, lines 763–799):
  * Theorem 4.5 (`main.tex:764-774`) & Eq. (19) (`main.tex:767-772`) ->
    `thm4_5_cauchy_repair_Ioo`, `thm4_5_cauchy_repair`, `thm4_5_lagrange_repair`
    (counterexamples in `MultiVarTaylorCounterexamples`)

## Formalization Notes

* Theorem 4.5 (`main.tex`, lines 764–774) omits the factor $(1 - \theta)^{s-1}$ (or $1/s$ for
  the Lagrange form) in the remainder, assumes only componentwise $\mu$-monotonicity rather than
  componentwise $\mu$-increasingness, relies on Osuna-G\'omez gH-differentiability (which does not
  yield the directional chain rule), and omits $a_i \le x_i$; see the counterexamples and
  `README.md#formalization-notes`.
-/

public section

open Filter Set Topology NonemptyInterval
open scoped IntervalCalculus

namespace Papers.arxiv_1902_10561

/-! ### Higher-order partial derivatives and multivariate Taylor polynomials -/

/-- Higher-order real partial derivative along coordinate multi-index `α : Fin k → Fin n`. -/
@[expose] noncomputable def iteratedRealPartial {n : ℕ} :
    (k : ℕ) → (EuclideanSpace ℝ (Fin n) → ℝ) → (Fin k → Fin n) →
      EuclideanSpace ℝ (Fin n) → ℝ
  | 0, φ, _, x => φ x
  | k + 1, φ, α, x =>
      fderiv ℝ (iteratedRealPartial k φ (Fin.tail α)) x (EuclideanSpace.single (α 0) 1)

@[simp]
theorem iteratedRealPartial_zero {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (α : Fin 0 → Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    iteratedRealPartial 0 φ α x = φ x := rfl

@[simp]
theorem iteratedRealPartial_succ {n k : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (α : Fin (k + 1) → Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    iteratedRealPartial (k + 1) φ α x =
      fderiv ℝ (iteratedRealPartial k φ (Fin.tail α)) x (EuclideanSpace.single (α 0) 1) := rfl

/-- Higher-order partial gH-derivative $\frac{\partial^k \hat{f}}{\partial x_{\alpha_0} \cdots
\partial x_{\alpha_{k-1}}}$ along `α : Fin k → Fin n`. -/
@[expose] noncomputable def iteratedIntervalPartial {n : ℕ} :
    (k : ℕ) → (EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ) → (Fin k → Fin n) →
      EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ
  | 0, F, _, x => F x
  | k + 1, F, α, x =>
      intervalPartialDeriv (iteratedIntervalPartial k F (Fin.tail α)) (α 0) x

@[simp]
theorem iteratedIntervalPartial_zero {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (α : Fin 0 → Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    iteratedIntervalPartial 0 F α x = F x := rfl

@[simp]
theorem iteratedIntervalPartial_succ {n k : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (α : Fin (k + 1) → Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    iteratedIntervalPartial (k + 1) F α x =
      intervalPartialDeriv (iteratedIntervalPartial k F (Fin.tail α)) (α 0) x := rfl

theorem iteratedIntervalPartial_one {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (α : Fin 1 → Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    iteratedIntervalPartial 1 F α x = intervalPartialDeriv F (α 0) x := rfl

theorem iteratedIntervalPartial_two {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (α : Fin 2 → Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    iteratedIntervalPartial 2 F α x = intervalSecondPartial F (α 0) (α 1) x := rfl

/-- Predicate expressing that all iterated partial gH-derivatives of `F` up to order `s` exist on
`Ω ⊆ ℝⁿ`. -/
def HasIteratedIntervalPartialOn {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (s : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ k < s, ∀ (α : Fin (k + 1) → Fin n), ∀ y ∈ Ω,
    IntervalPartialDifferentiableAt (iteratedIntervalPartial k F (Fin.tail α)) (α 0) y

theorem hasIteratedIntervalPartialOn_iff {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ) (s : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    HasIteratedIntervalPartialOn F s Ω ↔
      ∀ k < s, ∀ (α : Fin (k + 1) → Fin n), ∀ y ∈ Ω,
        IntervalPartialDifferentiableAt (iteratedIntervalPartial k F (Fin.tail α)) (α 0) y :=
  Iff.rfl

/-- Homogeneous degree-`k` multivariate interval Taylor term:
$\frac{1}{k!} \sum_{i_1,\dots,i_k = 1}^n (x_{i_1} - a_{i_1}) \cdots (x_{i_k} - a_{i_k})
\frac{\partial^k \hat{f}(a)}{\partial x_{i_1}\cdots \partial x_{i_k}}$. -/
@[expose] noncomputable def multiVarTaylorTerm {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ) (k : ℕ)
    (a x : EuclideanSpace ℝ (Fin n)) : NonemptyInterval ℝ :=
  ((k.factorial : ℝ)⁻¹) •
    ∑ α : Fin k → Fin n,
      (∏ r : Fin k, (x (α r) - a (α r))) • iteratedIntervalPartial k F α a

theorem multiVarTaylorTerm_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (k : ℕ) (a x : EuclideanSpace ℝ (Fin n)) :
    multiVarTaylorTerm F k a x =
      ((k.factorial : ℝ)⁻¹) •
        ∑ α : Fin k → Fin n,
          (∏ r : Fin k, (x (α r) - a (α r))) • iteratedIntervalPartial k F α a := rfl

@[simp]
theorem multiVarTaylorTerm_zero {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (a x : EuclideanSpace ℝ (Fin n)) :
    multiVarTaylorTerm F 0 a x = F a := by
  simp [multiVarTaylorTerm_def]

/-- Degree-$(s-1)$ multivariate interval Taylor polynomial $\sum_{k=0}^{s-1} T_k(\hat{f}; a, x)$.
-/
@[expose] noncomputable def multiVarTaylorPoly {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ) (s : ℕ)
    (a x : EuclideanSpace ℝ (Fin n)) : NonemptyInterval ℝ :=
  ∑ k ∈ Finset.range s, multiVarTaylorTerm F k a x

theorem multiVarTaylorPoly_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (s : ℕ) (a x : EuclideanSpace ℝ (Fin n)) :
    multiVarTaylorPoly F s a x = ∑ k ∈ Finset.range s, multiVarTaylorTerm F k a x := rfl

@[simp]
theorem multiVarTaylorPoly_zero {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (a x : EuclideanSpace ℝ (Fin n)) :
    multiVarTaylorPoly F 0 a x = 0 := by
  simp [multiVarTaylorPoly_def]

theorem multiVarTaylorPoly_succ {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (s : ℕ) (a x : EuclideanSpace ℝ (Fin n)) :
    multiVarTaylorPoly F (s + 1) a x =
      multiVarTaylorPoly F s a x + multiVarTaylorTerm F s a x := by
  simp [multiVarTaylorPoly_def, Finset.sum_range_succ]

/-! ### Smoothness, affine chain rule, and $\mu$-increasing endpoint extraction -/

/-- If `φ` is $C^s$ on an open set `Ω`, then each iterated partial `iteratedRealPartial k φ α`
for `k ≤ s` is $C^{s-k}$ on `Ω`. -/
theorem contDiffOn_iteratedRealPartial {n s : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hφ : ContDiffOn ℝ s φ Ω) (k : ℕ) (hk : k ≤ s) (α : Fin k → Fin n) :
    ContDiffOn ℝ (s - k : ℕ) (iteratedRealPartial k φ α) Ω := by
  induction k with
  | zero =>
    rw [Nat.sub_zero]
    exact hφ.congr (fun _ _ ↦ rfl)
  | succ k ih =>
    have hks : k ≤ s := Nat.le_of_succ_le hk
    have hprev := ih hks (Fin.tail α)
    have hstep : ((s - (k + 1) : ℕ) : WithTop ℕ∞) + 1 ≤ ((s - k : ℕ) : WithTop ℕ∞) := by
      have hsub : (s - (k + 1)) + 1 = s - k := by omega
      exact_mod_cast hsub.le
    exact hprev.fderiv_apply_of_isOpen hΩ hstep (EuclideanSpace.single (α 0) 1)

private def finConsEquiv (n k : ℕ) : (Fin n × (Fin k → Fin n)) ≃ (Fin (k + 1) → Fin n) where
  toFun p := Fin.cons p.1 p.2
  invFun α := (α 0, Fin.tail α)
  left_inv p := by ext i <;> simp
  right_inv α := Fin.cons_self_tail α

private lemma finConsEquiv_apply {n k : ℕ} (j : Fin n) (α : Fin k → Fin n) :
    finConsEquiv n k (j, α) = Fin.cons j α := rfl

private lemma prod_finCons {n k : ℕ} (v : EuclideanSpace ℝ (Fin n)) (j : Fin n)
    (α : Fin k → Fin n) :
    (∏ r : Fin (k + 1), v ((Fin.cons j α : Fin (k + 1) → Fin n) r)) =
      v j * ∏ r : Fin k, v (α r) := by
  rw [Fin.prod_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

private lemma hasDerivAt_affine_line {n : ℕ} (a v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ a + r • v) v t := by
  have h1 : HasFDerivAt (fun r : ℝ ↦ a + r • v) (ContinuousLinearMap.toSpanSingleton ℝ v) t :=
    (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt.const_add a
  simpa using h1.hasDerivAt

/-- **Multivariate affine chain rule**: for `φ` $C^s$ on open `Ω` and `γ t = a + t • v ∈ Ω`,
the `k`-th derivative of `φ ∘ γ` at `t` (`k ≤ s`) equals the `k`-th directional polynomial in
iterated partial derivatives of `φ`. -/
theorem iteratedDeriv_comp_affine {n s : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hφ : ContDiffOn ℝ s φ Ω) (a v : EuclideanSpace ℝ (Fin n)) (k : ℕ) (hk : k ≤ s)
    {t : ℝ} (ht : a + t • v ∈ Ω) :
    iteratedDeriv k (fun r : ℝ ↦ φ (a + r • v)) t =
      ∑ α : Fin k → Fin n,
        (∏ r : Fin k, v (α r)) * iteratedRealPartial k φ α (a + t • v) := by
  induction k generalizing t with
  | zero =>
    simp
  | succ k ih =>
    have hcont : Continuous (fun r : ℝ ↦ a + r • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hU : {r : ℝ | a + r • v ∈ Ω} ∈ 𝓝 t := (hΩ.preimage hcont).mem_nhds ht
    have hev : iteratedDeriv k (fun r : ℝ ↦ φ (a + r • v)) =ᶠ[𝓝 t]
        fun r ↦ ∑ α : Fin k → Fin n,
          (∏ q : Fin k, v (α q)) * iteratedRealPartial k φ α (a + r • v) := by
      filter_upwards [hU] with r hr
      exact ih (Nat.le_of_succ_le hk) hr
    have hks : k ≤ s := Nat.le_of_succ_le hk
    have hdiff_each : ∀ α : Fin k → Fin n,
        HasDerivAt (fun r : ℝ ↦ (∏ q : Fin k, v (α q)) * iteratedRealPartial k φ α (a + r • v))
          ((∏ q : Fin k, v (α q)) *
            ∑ j : Fin n, v j * iteratedRealPartial (k + 1) φ (Fin.cons j α) (a + t • v)) t := by
      intro α
      let ψ := iteratedRealPartial k φ α
      have hψ_cd : ContDiffOn ℝ (s - k : ℕ) ψ Ω := contDiffOn_iteratedRealPartial hΩ hφ k hks α
      have hne : ((s - k : ℕ) : WithTop ℕ∞) ≠ 0 := by
        exact_mod_cast (show s - k ≠ 0 by omega)
      have hψ_diff : DifferentiableAt ℝ ψ (a + t • v) :=
        (hψ_cd.differentiableOn hne).differentiableAt (hΩ.mem_nhds ht)
      have hcomp := hψ_diff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_affine_line a v t)
      have hv_eq : v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
        have hrep := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
        simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using hrep.symm
      have hfderiv_eq : fderiv ℝ ψ (a + t • v) v =
          ∑ j : Fin n, v j * iteratedRealPartial (k + 1) φ (Fin.cons j α) (a + t • v) := by
        nth_rw 2 [hv_eq]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_eq_mul]
        rfl
      rw [hfderiv_eq] at hcomp
      exact hcomp.const_mul _
    have hsum_deriv : HasDerivAt (fun r : ℝ ↦ ∑ α : Fin k → Fin n,
          (∏ q : Fin k, v (α q)) * iteratedRealPartial k φ α (a + r • v))
        (∑ α : Fin k → Fin n, (∏ q : Fin k, v (α q)) *
          ∑ j : Fin n, v j * iteratedRealPartial (k + 1) φ (Fin.cons j α) (a + t • v)) t :=
      HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin k → Fin n))) fun α _ ↦ hdiff_each α
    have hderiv_eq := (hsum_deriv.congr_of_eventuallyEq hev).deriv
    rw [iteratedDeriv_succ, hderiv_eq]
    calc
      ∑ α : Fin k → Fin n, (∏ q : Fin k, v (α q)) *
          ∑ j : Fin n, v j * iteratedRealPartial (k + 1) φ (Fin.cons j α) (a + t • v)
        = ∑ α : Fin k → Fin n, ∑ j : Fin n,
            (∏ q : Fin (k + 1), v ((Fin.cons j α : Fin (k + 1) → Fin n) q)) *
              iteratedRealPartial (k + 1) φ (Fin.cons j α) (a + t • v) := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [prod_finCons v j α]
          ring
      _ = ∑ p : Fin n × (Fin k → Fin n),
            (∏ q : Fin (k + 1), v (finConsEquiv n k p q)) *
              iteratedRealPartial (k + 1) φ (finConsEquiv n k p) (a + t • v) := by
          rw [Fintype.sum_prod_type_right]
          rfl
      _ = ∑ β : Fin (k + 1) → Fin n,
            (∏ q : Fin (k + 1), v (β q)) * iteratedRealPartial (k + 1) φ β (a + t • v) := by
          exact Fintype.sum_equiv (finConsEquiv n k) _ _ (fun _ ↦ rfl)

private lemma coordShift_hasDerivAt_realPartial {n s : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hφ : ContDiffOn ℝ s φ Ω)
    {k : ℕ} (hk : k < s) (α : Fin k → Fin n) (i : Fin n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) :
    HasDerivAt (fun t : ℝ ↦ iteratedRealPartial k φ α (coordShift y i t))
      (iteratedRealPartial (k + 1) φ (Fin.cons i α) y) 0 := by
  let ψ := iteratedRealPartial k φ α
  have hψ_cd : ContDiffOn ℝ (s - k : ℕ) ψ Ω := contDiffOn_iteratedRealPartial hΩ hφ k hk.le α
  have hne : ((s - k : ℕ) : WithTop ℕ∞) ≠ 0 := by
    exact_mod_cast (show s - k ≠ 0 by omega)
  have hψ_diff : DifferentiableAt ℝ ψ y :=
    (hψ_cd.differentiableOn hne).differentiableAt (hΩ.mem_nhds hy)
  have hline : HasDerivAt (fun t : ℝ ↦ coordShift y i t) (EuclideanSpace.single i 1) 0 := by
    simpa [coordShift_def] using hasDerivAt_affine_line y (EuclideanSpace.single i 1) 0
  have hcomp : HasDerivAt (fun t : ℝ ↦ ψ (coordShift y i t))
      (fderiv ℝ ψ y (EuclideanSpace.single i 1)) 0 :=
    hψ_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp [coordShift_zero])
  rw [iteratedRealPartial_succ, Fin.cons_zero, Fin.tail_cons]
  exact hcomp

/-- Endpoint identification for iterated partial gH-derivatives up to order `s` when endpoints
are $C^s$ on an open set `Ω` and all iterated partials of order `< s - 1` are componentwise
$\mu$-increasing on `Ω`. -/
theorem iteratedIntervalPartial_endpoints_of_isCompMuIncreasingOn {n s : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hfst : ContDiffOn ℝ s (fun y ↦ (F y).fst) Ω)
    (hsnd : ContDiffOn ℝ s (fun y ↦ (F y).snd) Ω)
    (hinc : ∀ k < s - 1, ∀ (α : Fin k → Fin n) (i : Fin n),
      IsCompMuIncreasingOn (iteratedIntervalPartial k F α) i Ω) :
    ∀ k ≤ s, ∀ (α : Fin k → Fin n), ∀ y ∈ Ω,
      iteratedIntervalPartial k F α y =
        unordered (iteratedRealPartial k (fun z ↦ (F z).fst) α y)
          (iteratedRealPartial k (fun z ↦ (F z).snd) α y) ∧
      (k < s →
        (iteratedIntervalPartial k F α y).fst = iteratedRealPartial k (fun z ↦ (F z).fst) α y ∧
        (iteratedIntervalPartial k F α y).snd =
          iteratedRealPartial k (fun z ↦ (F z).snd) α y) := by
  intro k
  induction k with
  | zero =>
    intro _ α y _
    refine ⟨(unordered_of_le (F y).fst_le_snd).symm, ?_⟩
    intro _
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro hks α y hy
    have hk_lt : k < s := Nat.lt_of_succ_le hks
    let β := Fin.tail α
    let i := α 0
    have hα : Fin.cons i β = α := Fin.cons_self_tail α
    have hcont : Continuous (fun t : ℝ ↦ coordShift y i t) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnh : ∀ᶠ t : ℝ in 𝓝 0, coordShift y i t ∈ Ω :=
      (hcont.tendsto' 0 y (coordShift_zero y i)) (hΩ.mem_nhds hy)
    have hev_fst : (fun t : ℝ ↦ (iteratedIntervalPartial k F β (coordShift y i t)).fst) =ᶠ[𝓝 0]
        fun t : ℝ ↦ iteratedRealPartial k (fun z ↦ (F z).fst) β (coordShift y i t) := by
      filter_upwards [hnh] with t ht
      exact ((ih hk_lt.le β _ ht).2 hk_lt).1
    have hev_snd : (fun t : ℝ ↦ (iteratedIntervalPartial k F β (coordShift y i t)).snd) =ᶠ[𝓝 0]
        fun t : ℝ ↦ iteratedRealPartial k (fun z ↦ (F z).snd) β (coordShift y i t) := by
      filter_upwards [hnh] with t ht
      exact ((ih hk_lt.le β _ ht).2 hk_lt).2
    have hd1_real := coordShift_hasDerivAt_realPartial hΩ hfst hk_lt β i hy
    have hd2_real := coordShift_hasDerivAt_realPartial hΩ hsnd hk_lt β i hy
    rw [hα] at hd1_real hd2_real
    have hd1 : HasDerivAt (fun t : ℝ ↦ (iteratedIntervalPartial k F β (coordShift y i t)).fst)
        (iteratedRealPartial (k + 1) (fun z ↦ (F z).fst) α y) 0 :=
      hd1_real.congr_of_eventuallyEq hev_fst
    have hd2 : HasDerivAt (fun t : ℝ ↦ (iteratedIntervalPartial k F β (coordShift y i t)).snd)
        (iteratedRealPartial (k + 1) (fun z ↦ (F z).snd) α y) 0 :=
      hd2_real.congr_of_eventuallyEq hev_snd
    have hpart := thm3_1_part1 hd1 hd2
    have hEq : iteratedIntervalPartial (k + 1) F α y =
        unordered (iteratedRealPartial (k + 1) (fun z ↦ (F z).fst) α y)
          (iteratedRealPartial (k + 1) (fun z ↦ (F z).snd) α y) := by
      rw [iteratedIntervalPartial_succ]
      exact hpart.intervalPartialDeriv
    refine ⟨hEq, fun hk1_lt ↦ ?_⟩
    have hkm1 : k < s - 1 := by omega
    obtain ⟨he1, he2⟩ := thm3_1_part2b_increasing (hΩ.mem_nhds hy) hpart (hinc k hkm1 β i)
    have h1 := he1.unique hd1
    have h2 := he2.unique hd2
    rw [← hpart.intervalPartialDeriv] at h1 h2
    exact ⟨h1, h2⟩

private lemma fst_finset_sum_mv {ι : Type*} (s : Finset ι) (f : ι → NonemptyInterval ℝ) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma snd_finset_sum_mv {ι : Type*} (s : Finset ι) (f : ι → NonemptyInterval ℝ) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma contDiffOn_comp_affine {n s : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hφ : ContDiffOn ℝ s φ Ω)
    (a v : EuclideanSpace ℝ (Fin n)) :
    ContDiffOn ℝ s (fun t : ℝ ↦ φ (a + t • v)) {t : ℝ | a + t • v ∈ Ω} := by
  have hγ : ContDiff ℝ s (fun t : ℝ ↦ a + t • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  exact hφ.comp hγ.contDiffOn fun _ ht ↦ ht

private lemma affine_mem_segment_of_mem_Icc {n : ℕ} {a x : EuclideanSpace ℝ (Fin n)}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    a + t • (x - a) ∈ segment ℝ a x :=
  ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, by
    rw [sub_smul, one_smul, smul_sub]; abel⟩

private lemma iteratedDerivWithin_Icc_eq_of_contDiffOn {g : ℝ → ℝ} {s k : ℕ} {U : Set ℝ}
    (hU : IsOpen U) (hsub : Icc (0 : ℝ) 1 ⊆ U) (hg : ContDiffOn ℝ s g U) (hk : k ≤ s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin k g (Icc 0 1) t = iteratedDeriv k g t := by
  have hcd_at : ContDiffAt ℝ (k : ℕ) g t :=
    (hg.contDiffAt (hU.mem_nhds (hsub ht))).of_le (by exact_mod_cast hk)
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc zero_lt_one) hcd_at ht]

private lemma line_preimage_props {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a x : EuclideanSpace ℝ (Fin n)} (hΩ : IsOpen Ω) (hseg : segment ℝ a x ⊆ Ω) :
    Continuous (fun t : ℝ ↦ a + t • (x - a)) ∧
      IsOpen {t : ℝ | a + t • (x - a) ∈ Ω} ∧
      Icc (0 : ℝ) 1 ⊆ {t : ℝ | a + t • (x - a) ∈ Ω} ∧
      a ∈ Ω := by
  have hcont : Continuous (fun t : ℝ ↦ a + t • (x - a)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact ⟨hcont, hΩ.preimage hcont, fun t ht ↦ hseg (affine_mem_segment_of_mem_Icc ht),
    hseg (left_mem_segment ℝ a x)⟩

/-- Lower endpoint of `multiVarTaylorPoly` equals the degree-`(s-1)` 1D Taylor polynomial of
`t ↦ (F (a + t • (x - a))).fst` at `0` evaluated at `1`. -/
theorem multiVarTaylorPoly_fst_eq {n s : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {a x : EuclideanSpace ℝ (Fin n)}
    (hs : 1 ≤ s) (hΩ : IsOpen Ω) (hseg : segment ℝ a x ⊆ Ω)
    (hfst : ContDiffOn ℝ s (fun y ↦ (F y).fst) Ω)
    (hsnd : ContDiffOn ℝ s (fun y ↦ (F y).snd) Ω)
    (hinc : ∀ k < s - 1, ∀ (α : Fin k → Fin n) (i : Fin n),
      IsCompMuIncreasingOn (iteratedIntervalPartial k F α) i Ω)
    (hax : ∀ i : Fin n, a i ≤ x i) :
    (multiVarTaylorPoly F s a x).fst =
      taylorWithinEval (fun t : ℝ ↦ (F (a + t • (x - a))).fst) (s - 1) (Icc 0 1) 0 1 := by
  let v := x - a
  obtain ⟨_, hU, hsub, ha⟩ := line_preimage_props hΩ hseg
  have hg_cd := contDiffOn_comp_affine hfst a v
  have hend := iteratedIntervalPartial_endpoints_of_isCompMuIncreasingOn hΩ hfst hsnd hinc
  rw [multiVarTaylorPoly_def, fst_finset_sum_mv, taylor_within_apply, Nat.sub_add_cancel hs]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k < s := Finset.mem_range.mp hk
  have hid := iteratedDerivWithin_Icc_eq_of_contDiffOn hU hsub hg_cd hk'.le
    (left_mem_Icc.mpr zero_le_one)
  have hchain := iteratedDeriv_comp_affine hΩ hfst a v k hk'.le (t := 0) (by simpa using ha)
  rw [sub_zero, one_pow, mul_one, hid, hchain, smul_eq_mul, _root_.zero_smul, add_zero]
  rw [multiVarTaylorTerm_def, smul_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  dsimp only
  rw [fst_finset_sum_mv]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hprod : 0 ≤ ∏ r : Fin k, (x (α r) - a (α r)) :=
    Finset.prod_nonneg fun r _ ↦ sub_nonneg.mpr (hax _)
  rw [smul_of_nonneg hprod]
  dsimp only
  rw [((hend k hk'.le α a ha).2 hk').1]
  rfl

/-- Upper endpoint of `multiVarTaylorPoly` equals the degree-`(s-1)` 1D Taylor polynomial of
`t ↦ (F (a + t • (x - a))).snd` at `0` evaluated at `1`. -/
theorem multiVarTaylorPoly_snd_eq {n s : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {a x : EuclideanSpace ℝ (Fin n)}
    (hs : 1 ≤ s) (hΩ : IsOpen Ω) (hseg : segment ℝ a x ⊆ Ω)
    (hfst : ContDiffOn ℝ s (fun y ↦ (F y).fst) Ω)
    (hsnd : ContDiffOn ℝ s (fun y ↦ (F y).snd) Ω)
    (hinc : ∀ k < s - 1, ∀ (α : Fin k → Fin n) (i : Fin n),
      IsCompMuIncreasingOn (iteratedIntervalPartial k F α) i Ω)
    (hax : ∀ i : Fin n, a i ≤ x i) :
    (multiVarTaylorPoly F s a x).snd =
      taylorWithinEval (fun t : ℝ ↦ (F (a + t • (x - a))).snd) (s - 1) (Icc 0 1) 0 1 := by
  let v := x - a
  obtain ⟨_, hU, hsub, ha⟩ := line_preimage_props hΩ hseg
  have hg_cd := contDiffOn_comp_affine hsnd a v
  have hend := iteratedIntervalPartial_endpoints_of_isCompMuIncreasingOn hΩ hfst hsnd hinc
  rw [multiVarTaylorPoly_def, snd_finset_sum_mv, taylor_within_apply, Nat.sub_add_cancel hs]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k < s := Finset.mem_range.mp hk
  have hid := iteratedDerivWithin_Icc_eq_of_contDiffOn hU hsub hg_cd hk'.le
    (left_mem_Icc.mpr zero_le_one)
  have hchain := iteratedDeriv_comp_affine hΩ hsnd a v k hk'.le (t := 0) (by simpa using ha)
  rw [sub_zero, one_pow, mul_one, hid, hchain, smul_eq_mul, _root_.zero_smul, add_zero]
  rw [multiVarTaylorTerm_def, smul_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  dsimp only
  rw [snd_finset_sum_mv]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hprod : 0 ≤ ∏ r : Fin k, (x (α r) - a (α r)) :=
    Finset.prod_nonneg fun r _ ↦ sub_nonneg.mpr (hax _)
  rw [smul_of_nonneg hprod]
  dsimp only
  rw [((hend k hk'.le α a ha).2 hk').2]
  rfl

/-! ### Repaired Multivariate Taylor Theorems (Cauchy and Lagrange Forms) -/

private lemma sum_mem_sum_interval {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (A : ι → NonemptyInterval ℝ) (ha : ∀ i ∈ s, a i ∈ A i) :
    ∑ i ∈ s, a i ∈ ∑ i ∈ s, A i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨le_rfl, le_rfl⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hi_mem := ha i (Finset.mem_insert_self i s)
    have hs_mem := ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    exact ⟨add_le_add hi_mem.1 hs_mem.1, add_le_add hi_mem.2 hs_mem.2⟩

private lemma continuousOn_sum_interval {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → NonemptyInterval ℝ) (t : Set α)
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    exact (NonemptyInterval.continuous_add.comp_continuousOn (h1.prodMk h2))

private lemma ordConnected_iUnion_continuous_interval
    {S : Set ℝ} (hS : OrdConnected S) (Rfn : ℝ → NonemptyInterval ℝ)
    (hcont : ContinuousOn Rfn S) :
    OrdConnected (⋃ θ ∈ S, ((Rfn θ : NonemptyInterval ℝ) : Set ℝ)) := by
  rw [ordConnected_iff]
  intro y₁ hy₁ y₂ hy₂ _ z hz
  obtain ⟨t₁, ht₁, hzy₁⟩ := mem_iUnion₂.mp hy₁
  obtain ⟨t₂, ht₂, hzy₂⟩ := mem_iUnion₂.mp hy₂
  by_cases h1 : z ∈ Rfn t₁
  · exact mem_iUnion₂.mpr ⟨t₁, ht₁, h1⟩
  by_cases h2 : z ∈ Rfn t₂
  · exact mem_iUnion₂.mpr ⟨t₂, ht₂, h2⟩
  have hsub : uIcc t₁ t₂ ⊆ S := hS.uIcc_subset ht₁ ht₂
  have hcont_fst : ContinuousOn (fun θ ↦ (Rfn θ).fst) (uIcc t₁ t₂) :=
    (NonemptyInterval.continuous_fst.comp_continuousOn hcont).mono hsub
  have hz_fst1 : (Rfn t₁).fst ≤ z := hzy₁.1.trans hz.1
  have hz_snd2 : z ≤ (Rfn t₂).snd := hz.2.trans hzy₂.2
  have h_lower2 : z < (Rfn t₂).fst := by
    by_contra hle
    exact h2 ⟨not_lt.mp hle, hz_snd2⟩
  have h_iv : z ∈ uIcc (Rfn t₁).fst (Rfn t₂).fst := Icc_subset_uIcc ⟨hz_fst1, h_lower2.le⟩
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := intermediate_value_uIcc hcont_fst h_iv
  refine mem_iUnion₂.mpr ⟨ξ, hsub hξ_mem, ?_⟩
  rw [← hξ_eq]
  exact left_mem_Icc.mpr (Rfn ξ).fst_le_snd

/-- **Repaired Theorem 4.5 (Cauchy form on `(0, 1)`)**:
if $s \ge 1$, $\Omega \subseteq \mathbb{R}^n$ is open,
$\mathrm{segment}\,\mathbb{R}\,a\,x \subseteq \Omega$, $\underline{f}$ and $\overline{f}$
are $C^s$ on $\Omega$, all iterated partial gH-derivatives of order $< s - 1$ are componentwise
$\mu$-increasing on $\Omega$, and $a_i \le x_i$ for every $i$, then
$$\hat{f}(x) \ominus_{gH} \sum_{k=0}^{s-1} \frac{1}{k!} \sum_{i_1,\dots,i_k}
(x_{i_1} - a_{i_1})\cdots(x_{i_k} - a_{i_k})
\frac{\partial^k \hat{f}(a)}{\partial x_{i_1}\cdots \partial x_{i_k}}
\subseteq \bigcup_{\theta \in (0, 1)} \frac{(1 - \theta)^{s-1}}{(s - 1)!}
\sum_{i_1,\dots,i_s} (x_{i_1} - a_{i_1})\cdots(x_{i_s} - a_{i_s})
\frac{\partial^s \hat{f}(a + \theta(x - a))}{\partial x_{i_1}\cdots \partial x_{i_s}}.$$ -/
theorem thm4_5_cauchy_repair_Ioo {n s : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {a x : EuclideanSpace ℝ (Fin n)}
    (hs : 1 ≤ s) (hΩ : IsOpen Ω) (hseg : segment ℝ a x ⊆ Ω)
    (hfst : ContDiffOn ℝ s (fun y ↦ (F y).fst) Ω)
    (hsnd : ContDiffOn ℝ s (fun y ↦ (F y).snd) Ω)
    (hinc : ∀ k < s - 1, ∀ (α : Fin k → Fin n) (i : Fin n),
      IsCompMuIncreasingOn (iteratedIntervalPartial k F α) i Ω)
    (hax : ∀ i : Fin n, a i ≤ x i) :
    ((markovSub (F x) (multiVarTaylorPoly F s a x) : NonemptyInterval ℝ) : Set ℝ) ⊆
      ⋃ θ ∈ Ioo (0 : ℝ) 1,
        (((((1 - θ) ^ (s - 1) / ((s - 1).factorial : ℝ)) •
          ∑ α : Fin s → Fin n,
            (∏ r : Fin s, (x (α r) - a (α r))) •
              iteratedIntervalPartial s F α (a + θ • (x - a)) :
          NonemptyInterval ℝ) : Set ℝ)) := by
  let m := s - 1
  have hm1 : m + 1 = s := Nat.sub_add_cancel hs
  let v := x - a
  let U : Set ℝ := {t : ℝ | a + t • v ∈ Ω}
  obtain ⟨hcont_line, hU, hsub, _⟩ := line_preimage_props hΩ hseg
  let g₁ : ℝ → ℝ := fun t ↦ (F (a + t • v)).fst
  let g₂ : ℝ → ℝ := fun t ↦ (F (a + t • v)).snd
  have hg₁_U : ContDiffOn ℝ (m + 1 : ℕ) g₁ U := by
    simpa [hm1] using contDiffOn_comp_affine hfst a v
  have hg₂_U : ContDiffOn ℝ (m + 1 : ℕ) g₂ U := by
    simpa [hm1] using contDiffOn_comp_affine hsnd a v
  have hg₁_Icc : ContDiffOn ℝ (m + 1 : ℕ) g₁ (Icc 0 1) := hg₁_U.mono hsub
  have hg₂_Icc : ContDiffOn ℝ (m + 1 : ℕ) g₂ (Icc 0 1) := hg₂_U.mono hsub
  have hcauchy₁ : ∃ θ₁ ∈ Ioo (0 : ℝ) 1,
      (F x).fst - (multiVarTaylorPoly F s a x).fst =
        ((1 - θ₁) ^ m / (m.factorial : ℝ)) *
          ∑ α : Fin s → Fin n,
            (∏ r : Fin s, v (α r)) *
              iteratedRealPartial s (fun z ↦ (F z).fst) α (a + θ₁ • v) := by
    have hcd : ContDiffOn ℝ m g₁ (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact hg₁_Icc.of_le (by exact_mod_cast Nat.le_succ m)
    have hdiff : DifferentiableOn ℝ (iteratedDerivWithin m g₁ (uIcc 0 1)) (uIoo 0 1) := by
      rw [uIcc_of_le zero_le_one, uIoo_of_le zero_le_one]
      exact (hg₁_Icc.differentiableOn_iteratedDerivWithin
        (by exact_mod_cast Nat.lt_succ_self m) (uniqueDiffOn_Icc zero_lt_one)).mono
        Ioo_subset_Icc_self
    obtain ⟨θ₁, hθ₁, heq₁⟩ := taylor_mean_remainder_cauchy zero_ne_one hcd hdiff
    rw [uIoo_of_le zero_le_one] at hθ₁
    rw [uIcc_of_le zero_le_one] at heq₁
    have hpoly₁ := multiVarTaylorPoly_fst_eq hs hΩ hseg hfst hsnd hinc hax
    have hg1_at_1 : g₁ 1 = (F x).fst := by simp [g₁, v]
    have hid : iteratedDerivWithin (m + 1) g₁ (Icc 0 1) θ₁ = iteratedDeriv s g₁ θ₁ := by
      rw [hm1]
      exact iteratedDerivWithin_Icc_eq_of_contDiffOn hU hsub (hm1 ▸ hg₁_U) le_rfl
        (Ioo_subset_Icc_self hθ₁)
    have hchain := iteratedDeriv_comp_affine hΩ hfst a v s le_rfl
      (hsub (Ioo_subset_Icc_self hθ₁))
    refine ⟨θ₁, hθ₁, ?_⟩
    rw [← hg1_at_1, hpoly₁, heq₁, hid, hchain]
    ring
  have hcauchy₂ : ∃ θ₂ ∈ Ioo (0 : ℝ) 1,
      (F x).snd - (multiVarTaylorPoly F s a x).snd =
        ((1 - θ₂) ^ m / (m.factorial : ℝ)) *
          ∑ α : Fin s → Fin n,
            (∏ r : Fin s, v (α r)) *
              iteratedRealPartial s (fun z ↦ (F z).snd) α (a + θ₂ • v) := by
    have hcd : ContDiffOn ℝ m g₂ (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact hg₂_Icc.of_le (by exact_mod_cast Nat.le_succ m)
    have hdiff : DifferentiableOn ℝ (iteratedDerivWithin m g₂ (uIcc 0 1)) (uIoo 0 1) := by
      rw [uIcc_of_le zero_le_one, uIoo_of_le zero_le_one]
      exact (hg₂_Icc.differentiableOn_iteratedDerivWithin
        (by exact_mod_cast Nat.lt_succ_self m) (uniqueDiffOn_Icc zero_lt_one)).mono
        Ioo_subset_Icc_self
    obtain ⟨θ₂, hθ₂, heq₂⟩ := taylor_mean_remainder_cauchy zero_ne_one hcd hdiff
    rw [uIoo_of_le zero_le_one] at hθ₂
    rw [uIcc_of_le zero_le_one] at heq₂
    have hpoly₂ := multiVarTaylorPoly_snd_eq hs hΩ hseg hfst hsnd hinc hax
    have hg2_at_1 : g₂ 1 = (F x).snd := by simp [g₂, v]
    have hid : iteratedDerivWithin (m + 1) g₂ (Icc 0 1) θ₂ = iteratedDeriv s g₂ θ₂ := by
      rw [hm1]
      exact iteratedDerivWithin_Icc_eq_of_contDiffOn hU hsub (hm1 ▸ hg₂_U) le_rfl
        (Ioo_subset_Icc_self hθ₂)
    have hchain := iteratedDeriv_comp_affine hΩ hsnd a v s le_rfl
      (hsub (Ioo_subset_Icc_self hθ₂))
    refine ⟨θ₂, hθ₂, ?_⟩
    rw [← hg2_at_1, hpoly₂, heq₂, hid, hchain]
    ring
  have hend := iteratedIntervalPartial_endpoints_of_isCompMuIncreasingOn hΩ hfst hsnd hinc
  let R : ℝ → NonemptyInterval ℝ := fun θ ↦
    ((1 - θ) ^ m / (m.factorial : ℝ)) •
      ∑ α : Fin s → Fin n, (∏ r : Fin s, v (α r)) • iteratedIntervalPartial s F α (a + θ • v)
  obtain ⟨θ₁, hθ₁, heq₁⟩ := hcauchy₁
  obtain ⟨θ₂, hθ₂, heq₂⟩ := hcauchy₂
  have hmem₁ : (F x).fst - (multiVarTaylorPoly F s a x).fst ∈ R θ₁ := by
    rw [heq₁]
    refine smul_mem_smul (sum_mem_sum_interval Finset.univ _ _ fun α _ ↦ ?_)
    refine smul_mem_smul ?_
    rw [(hend s le_rfl α (a + θ₁ • v) (hsub (Ioo_subset_Icc_self hθ₁))).1]
    exact left_mem_unordered _ _
  have hmem₂ : (F x).snd - (multiVarTaylorPoly F s a x).snd ∈ R θ₂ := by
    rw [heq₂]
    refine smul_mem_smul (sum_mem_sum_interval Finset.univ _ _ fun α _ ↦ ?_)
    refine smul_mem_smul ?_
    rw [(hend s le_rfl α (a + θ₂ • v) (hsub (Ioo_subset_Icc_self hθ₂))).1]
    exact right_mem_unordered _ _
  have hcont_R : ContinuousOn R (Ioo 0 1) := by
    have hcont_coeff : ContinuousOn (fun θ : ℝ ↦ (1 - θ) ^ m / (m.factorial : ℝ)) (Ioo 0 1) :=
      (((continuous_const.sub continuous_id).pow m).div_const _).continuousOn
    have hcont_term : ∀ α ∈ (Finset.univ : Finset (Fin s → Fin n)),
        ContinuousOn (fun θ : ℝ ↦
          (∏ r : Fin s, v (α r)) • iteratedIntervalPartial s F α (a + θ • v)) (Ioo 0 1) := by
      intro α _
      have hcd1 : ContinuousOn (iteratedRealPartial s (fun z ↦ (F z).fst) α) Ω := by
        simpa [Nat.sub_self] using (contDiffOn_iteratedRealPartial hΩ hfst s le_rfl α).continuousOn
      have hcd2 : ContinuousOn (iteratedRealPartial s (fun z ↦ (F z).snd) α) Ω := by
        simpa [Nat.sub_self] using (contDiffOn_iteratedRealPartial hΩ hsnd s le_rfl α).continuousOn
      have hcont_ip : ContinuousOn (iteratedIntervalPartial s F α) Ω :=
        (continuous_unordered.comp_continuousOn (hcd1.prodMk hcd2)).congr fun y hy ↦
          (hend s le_rfl α y hy).1
      have hcomp_ip : ContinuousOn (fun θ : ℝ ↦ iteratedIntervalPartial s F α (a + θ • v))
          (Ioo 0 1) :=
        hcont_ip.comp hcont_line.continuousOn fun θ hθ ↦ hsub (Ioo_subset_Icc_self hθ)
      exact NonemptyInterval.continuous_smul.comp_continuousOn (continuousOn_const.prodMk hcomp_ip)
    exact NonemptyInterval.continuous_smul.comp_continuousOn
      (hcont_coeff.prodMk (continuousOn_sum_interval Finset.univ _ _ hcont_term))
  have hord := ordConnected_iUnion_continuous_interval ordConnected_Ioo R hcont_R
  intro z hz
  rw [markovSub_def, coe_unordered] at hz
  exact hord.uIcc_subset (mem_iUnion₂.mpr ⟨θ₁, hθ₁, hmem₁⟩)
    (mem_iUnion₂.mpr ⟨θ₂, hθ₂, hmem₂⟩) hz

/-- **Repaired Theorem 4.5 (Cauchy form on `[0, 1]`)**:
closed-interval version of `thm4_5_cauchy_repair_Ioo`. -/
theorem thm4_5_cauchy_repair {n s : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {a x : EuclideanSpace ℝ (Fin n)}
    (hs : 1 ≤ s) (hΩ : IsOpen Ω) (hseg : segment ℝ a x ⊆ Ω)
    (hfst : ContDiffOn ℝ s (fun y ↦ (F y).fst) Ω)
    (hsnd : ContDiffOn ℝ s (fun y ↦ (F y).snd) Ω)
    (hinc : ∀ k < s - 1, ∀ (α : Fin k → Fin n) (i : Fin n),
      IsCompMuIncreasingOn (iteratedIntervalPartial k F α) i Ω)
    (hax : ∀ i : Fin n, a i ≤ x i) :
    ((markovSub (F x) (multiVarTaylorPoly F s a x) : NonemptyInterval ℝ) : Set ℝ) ⊆
      ⋃ θ ∈ Icc (0 : ℝ) 1,
        (((((1 - θ) ^ (s - 1) / ((s - 1).factorial : ℝ)) •
          ∑ α : Fin s → Fin n,
            (∏ r : Fin s, (x (α r) - a (α r))) •
              iteratedIntervalPartial s F α (a + θ • (x - a)) :
          NonemptyInterval ℝ) : Set ℝ)) := by
  intro z hz
  obtain ⟨θ, hθ, hzθ⟩ := mem_iUnion₂.mp
    (thm4_5_cauchy_repair_Ioo hs hΩ hseg hfst hsnd hinc hax hz)
  exact mem_iUnion₂.mpr ⟨θ, Ioo_subset_Icc_self hθ, hzθ⟩

/-- **Repaired Theorem 4.5 (Lagrange remainder form)**:
if $s \ge 1$, $\Omega \subseteq \mathbb{R}^n$ is open,
$\mathrm{segment}\,\mathbb{R}\,a\,x \subseteq \Omega$, $\underline{f}$ and $\overline{f}$
are $C^s$ on $\Omega$, all iterated partial gH-derivatives of order $< s - 1$ are componentwise
$\mu$-increasing on $\Omega$, and $a_i \le x_i$ for every $i$, then
$$\hat{f}(x) \ominus_{gH} \sum_{k=0}^{s-1} T_k(\hat{f}; a, x)
\subseteq \bigcup_{c \in \mathrm{segment}\,\mathbb{R}\,a\,x} \frac{1}{s!}
\sum_{i_1,\dots,i_s} (x_{i_1} - a_{i_1})\cdots(x_{i_s} - a_{i_s})
\frac{\partial^s \hat{f}(c)}{\partial x_{i_1}\cdots \partial x_{i_s}}.$$ -/
theorem thm4_5_lagrange_repair {n s : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {a x : EuclideanSpace ℝ (Fin n)}
    (hs : 1 ≤ s) (hΩ : IsOpen Ω) (hseg : segment ℝ a x ⊆ Ω)
    (hfst : ContDiffOn ℝ s (fun y ↦ (F y).fst) Ω)
    (hsnd : ContDiffOn ℝ s (fun y ↦ (F y).snd) Ω)
    (hinc : ∀ k < s - 1, ∀ (α : Fin k → Fin n) (i : Fin n),
      IsCompMuIncreasingOn (iteratedIntervalPartial k F α) i Ω)
    (hax : ∀ i : Fin n, a i ≤ x i) :
    ((markovSub (F x) (multiVarTaylorPoly F s a x) : NonemptyInterval ℝ) : Set ℝ) ⊆
      ⋃ c ∈ segment ℝ a x,
        ((((s.factorial : ℝ)⁻¹ •
          ∑ α : Fin s → Fin n,
            (∏ r : Fin s, (x (α r) - a (α r))) • iteratedIntervalPartial s F α c :
          NonemptyInterval ℝ) : Set ℝ)) := by
  let m := s - 1
  have hm1 : m + 1 = s := Nat.sub_add_cancel hs
  let v := x - a
  let U : Set ℝ := {t : ℝ | a + t • v ∈ Ω}
  obtain ⟨hcont_line, _, hsub, _⟩ := line_preimage_props hΩ hseg
  let g₁ : ℝ → ℝ := fun t ↦ (F (a + t • v)).fst
  let g₂ : ℝ → ℝ := fun t ↦ (F (a + t • v)).snd
  have hg₁_U : ContDiffOn ℝ (m + 1 : ℕ) g₁ U := by
    simpa [hm1] using contDiffOn_comp_affine hfst a v
  have hg₂_U : ContDiffOn ℝ (m + 1 : ℕ) g₂ U := by
    simpa [hm1] using contDiffOn_comp_affine hsnd a v
  have hg₁_Icc : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) g₁ (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact_mod_cast hg₁_U.mono hsub
  have hg₂_Icc : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) g₂ (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact_mod_cast hg₂_U.mono hsub
  obtain ⟨θ₁, hθ₁, heq₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv zero_ne_one hg₁_Icc
  obtain ⟨θ₂, hθ₂, heq₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv zero_ne_one hg₂_Icc
  rw [uIoo_of_le zero_le_one] at hθ₁ hθ₂
  rw [uIcc_of_le zero_le_one] at heq₁ heq₂
  have hpoly₁ := multiVarTaylorPoly_fst_eq hs hΩ hseg hfst hsnd hinc hax
  have hpoly₂ := multiVarTaylorPoly_snd_eq hs hΩ hseg hfst hsnd hinc hax
  have hg1_1 : g₁ 1 = (F x).fst := by simp [g₁, v]
  have hg2_1 : g₂ 1 = (F x).snd := by simp [g₂, v]
  have hchain₁ := iteratedDeriv_comp_affine hΩ hfst a v s le_rfl
    (hsub (Ioo_subset_Icc_self hθ₁))
  have hchain₂ := iteratedDeriv_comp_affine hΩ hsnd a v s le_rfl
    (hsub (Ioo_subset_Icc_self hθ₂))
  have hend := iteratedIntervalPartial_endpoints_of_isCompMuIncreasingOn hΩ hfst hsnd hinc
  let R : ℝ → NonemptyInterval ℝ := fun θ ↦
    (s.factorial : ℝ)⁻¹ •
      ∑ α : Fin s → Fin n, (∏ r : Fin s, v (α r)) • iteratedIntervalPartial s F α (a + θ • v)
  have hmem₁ : (F x).fst - (multiVarTaylorPoly F s a x).fst ∈ R θ₁ := by
    have hrem₁ : (F x).fst - (multiVarTaylorPoly F s a x).fst =
        (s.factorial : ℝ)⁻¹ * ∑ α : Fin s → Fin n,
          (∏ r : Fin s, v (α r)) *
            iteratedRealPartial s (fun z ↦ (F z).fst) α (a + θ₁ • v) := by
      rw [← hg1_1, hpoly₁, heq₁, sub_zero, one_pow, mul_one, hm1, hchain₁]
      ring
    rw [hrem₁]
    refine smul_mem_smul (sum_mem_sum_interval Finset.univ _ _ fun α _ ↦ smul_mem_smul ?_)
    rw [(hend s le_rfl α (a + θ₁ • v) (hsub (Ioo_subset_Icc_self hθ₁))).1]
    exact left_mem_unordered _ _
  have hmem₂ : (F x).snd - (multiVarTaylorPoly F s a x).snd ∈ R θ₂ := by
    have hrem₂ : (F x).snd - (multiVarTaylorPoly F s a x).snd =
        (s.factorial : ℝ)⁻¹ * ∑ α : Fin s → Fin n,
          (∏ r : Fin s, v (α r)) *
            iteratedRealPartial s (fun z ↦ (F z).snd) α (a + θ₂ • v) := by
      rw [← hg2_1, hpoly₂, heq₂, sub_zero, one_pow, mul_one, hm1, hchain₂]
      ring
    rw [hrem₂]
    refine smul_mem_smul (sum_mem_sum_interval Finset.univ _ _ fun α _ ↦ smul_mem_smul ?_)
    rw [(hend s le_rfl α (a + θ₂ • v) (hsub (Ioo_subset_Icc_self hθ₂))).1]
    exact right_mem_unordered _ _
  have hcont_R : ContinuousOn R (Ioo 0 1) := by
    have hcont_term : ∀ α ∈ (Finset.univ : Finset (Fin s → Fin n)),
        ContinuousOn (fun θ : ℝ ↦
          (∏ r : Fin s, v (α r)) • iteratedIntervalPartial s F α (a + θ • v)) (Ioo 0 1) := by
      intro α _
      have hcd1 : ContinuousOn (iteratedRealPartial s (fun z ↦ (F z).fst) α) Ω := by
        simpa [Nat.sub_self] using (contDiffOn_iteratedRealPartial hΩ hfst s le_rfl α).continuousOn
      have hcd2 : ContinuousOn (iteratedRealPartial s (fun z ↦ (F z).snd) α) Ω := by
        simpa [Nat.sub_self] using (contDiffOn_iteratedRealPartial hΩ hsnd s le_rfl α).continuousOn
      have hcont_ip : ContinuousOn (iteratedIntervalPartial s F α) Ω :=
        (continuous_unordered.comp_continuousOn (hcd1.prodMk hcd2)).congr fun y hy ↦
          (hend s le_rfl α y hy).1
      have hcomp_ip : ContinuousOn (fun θ : ℝ ↦ iteratedIntervalPartial s F α (a + θ • v))
          (Ioo 0 1) :=
        hcont_ip.comp hcont_line.continuousOn fun θ hθ ↦ hsub (Ioo_subset_Icc_self hθ)
      exact NonemptyInterval.continuous_smul.comp_continuousOn (continuousOn_const.prodMk hcomp_ip)
    exact NonemptyInterval.continuous_smul.comp_continuousOn
      (continuousOn_const.prodMk (continuousOn_sum_interval Finset.univ _ _ hcont_term))
  have hord := ordConnected_iUnion_continuous_interval ordConnected_Ioo R hcont_R
  intro z hz
  rw [markovSub_def, coe_unordered] at hz
  obtain ⟨θ, hθ, hzθ⟩ := mem_iUnion₂.mp
    (hord.uIcc_subset (mem_iUnion₂.mpr ⟨θ₁, hθ₁, hmem₁⟩)
      (mem_iUnion₂.mpr ⟨θ₂, hθ₂, hmem₂⟩) hz)
  exact mem_iUnion₂.mpr ⟨a + θ • v, affine_mem_segment_of_mem_Icc (Ioo_subset_Icc_self hθ), hzθ⟩

end Papers.arxiv_1902_10561

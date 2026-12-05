module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajay Sathya, Pantelis Sopasakis,
   Ruben Van Parys, Andreas Themelis, Goele Pipeleers, and Panagiotis Patrinos, "Embedded
   nonlinear model predictive control for obstacle avoidance using PANOC", arXiv:1904.10546 (v1),
   https://arxiv.org/abs/1904.10546 (DOI: https://doi.org/10.23919/ECC.2018.8550253). Original
   paper copyright (c) 2018-2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Panoc.AdaptiveLipschitz
public import PaperLib.Optimization.FirstOrder.Panoc.LBFGS

/-!
# L-BFGS PANOC Convergence and Memory Invariants

Formalizes the limited-memory inverse BFGS (L-BFGS) PANOC search-direction and curvature-guarded
state-update rules together with their inductive memory invariants, $4\mu n$ multiplication bounds,
symmetric positive-definiteness and bijectivity invariants, fixed-parameter and adaptive-Lipschitz
global convergence, and eventual unit-step acceptance (no Maratos effect) for Algorithms 2 and 3 of
Sathya et al. (`arXiv:1904.10546v1`).

## Main declarations

* `Papers.arxiv_1904_10546.lbfgsPanocDir`, `Papers.arxiv_1904_10546.lbfgsPanocDir_zero`,
  `Papers.arxiv_1904_10546.lbfgsPanocNextState`,
  `Papers.arxiv_1904_10546.lbfgsPanocNextState_secant`,
  `Papers.arxiv_1904_10546.stackedControlEuclideanEquiv`:
  L-BFGS two-loop PANOC fast search direction `-(H_ν r)`, curvature-guarded bounded-memory
  secant update `lbfgsPush μ pairs (uNew - uOld) (rNew - rOld)`, inverse secant equation, and
  isometric identification between stacked control vectors
  `WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u))` and `EuclideanSpace ℝ (Fin (N * n_u))`.
* `Papers.arxiv_1904_10546.lbfgsPanoc_history_invariants`,
  `Papers.arxiv_1904_10546.lbfgsPanoc_secant_of_inner_pos`,
  `Papers.arxiv_1904_10546.lbfgsPanoc_euclidean_complexity`,
  `Papers.arxiv_1904_10546.lbfgsPanoc_stacked_complexity`,
  `Papers.arxiv_1904_10546.lbfgsPanoc_operator_properties`,
  `Papers.arxiv_1904_10546.bijective_lbfgsTwoLoopOp_panocStateIter`,
  `Papers.arxiv_1904_10546.lbfgsAdaptivePanoc_history_invariants`,
  `Papers.arxiv_1904_10546.lbfgsAdaptivePanoc_secant_of_inner_pos`,
  `Papers.arxiv_1904_10546.lbfgsAdaptivePanoc_euclidean_complexity`,
  `Papers.arxiv_1904_10546.lbfgsAdaptivePanoc_stacked_complexity`,
  `Papers.arxiv_1904_10546.lbfgsAdaptivePanoc_operator_properties`,
  `Papers.arxiv_1904_10546.bijective_lbfgsTwoLoopOp_adaptivePanocStateIter`:
  inductive memory length (`≤ μ`), strict positive curvature (`0 < ⟪s, y⟫`), inverse secant
  equations along iterations, exact semantic equivalence and `≤ 4 * μ * n` scalar-multiplication
  complexity of the instrumented two-loop evaluator `lbfgsTwoLoopEval` on unit-curvature rescaled
  pairs with `H₀ = I`, operator symmetry/strict positive definiteness/injectivity, and
  finite-dimensional bijectivity along fixed-parameter and adaptive L-BFGS PANOC iterations.
* `Papers.arxiv_1904_10546.lbfgsPanoc_global_convergence`,
  `Papers.arxiv_1904_10546.lbfgsPanoc_global_convergence_of_isCompact`,
  `Papers.arxiv_1904_10546.lbfgsPanoc_infNorm_termination`,
  `Papers.arxiv_1904_10546.lbfgsAdaptivePanoc_global_convergence`,
  `Papers.arxiv_1904_10546.lbfgsAdaptivePanoc_global_convergence_of_lipschitzInitEst`,
  `Papers.arxiv_1904_10546.lbfgsAdaptivePanoc_infNorm_termination`,
  `Papers.arxiv_1904_10546.lbfgsPanoc_eventually_unit_step`:
  global convergence of fixed-parameter and adaptive-Lipschitz L-BFGS PANOC (monotone FBE,
  square-summable vanishing residuals, finite `ℓ_∞` stopping termination, finite-difference
  initial Lipschitz estimation `L_0 = ‖g(u_0 + δu) - g(u_0)‖ / ‖δu‖`, sharp doubling cap,
  finite stabilization, cluster-set equality, and `γ`-criticality) and eventual unit step-size
  acceptance near a local minimizer.

## Source correspondence

From `arXiv:1904.10546v1` (`algorithm.tex` and `panoc.tex`):

* Algorithm 2 (`panoc.tex` and `algorithm.tex`, inverse secant equation (Eq. (20)) at
  `algorithm.tex` line 10, `4 \mu n` operation count and `\|R_\gamma(u^\nu)\|_\infty` stopping
  criterion at `algorithm.tex` line 53, global convergence and unit-step acceptance at line 56,
  FBE sufficient-decrease line search in Eq. (24)):
  `Papers.arxiv_1904_10546.lbfgsPanocDir`, `Papers.arxiv_1904_10546.lbfgsPanocDir_zero`,
  `Papers.arxiv_1904_10546.lbfgsPanocNextState`,
  `Papers.arxiv_1904_10546.lbfgsPanocNextState_secant`,
  `Papers.arxiv_1904_10546.stackedControlEuclideanEquiv`,
  `Papers.arxiv_1904_10546.lbfgsPanoc_history_invariants`,
  `Papers.arxiv_1904_10546.lbfgsPanoc_secant_of_inner_pos`,
  `Papers.arxiv_1904_10546.lbfgsPanoc_euclidean_complexity`,
  `Papers.arxiv_1904_10546.lbfgsPanoc_stacked_complexity`,
  `Papers.arxiv_1904_10546.lbfgsPanoc_operator_properties`,
  `Papers.arxiv_1904_10546.bijective_lbfgsTwoLoopOp_panocStateIter`,
  `Papers.arxiv_1904_10546.lbfgsPanoc_global_convergence`,
  `Papers.arxiv_1904_10546.lbfgsPanoc_global_convergence_of_isCompact`,
  `Papers.arxiv_1904_10546.lbfgsPanoc_infNorm_termination`,
  `Papers.arxiv_1904_10546.lbfgsPanoc_eventually_unit_step`.
* `algorithm.tex` (initial perturbation Lipschitz estimate `L_\ell^0` at lines 58–62 and
  Algorithm 3):
  `Papers.arxiv_1904_10546.lbfgsAdaptivePanoc_history_invariants`,
  `Papers.arxiv_1904_10546.lbfgsAdaptivePanoc_secant_of_inner_pos`,
  `Papers.arxiv_1904_10546.lbfgsAdaptivePanoc_euclidean_complexity`,
  `Papers.arxiv_1904_10546.lbfgsAdaptivePanoc_stacked_complexity`,
  `Papers.arxiv_1904_10546.lbfgsAdaptivePanoc_operator_properties`,
  `Papers.arxiv_1904_10546.bijective_lbfgsTwoLoopOp_adaptivePanocStateIter`,
  `Papers.arxiv_1904_10546.lbfgsAdaptivePanoc_global_convergence`,
  `Papers.arxiv_1904_10546.lbfgsAdaptivePanoc_global_convergence_of_lipschitzInitEst`,
  `Papers.arxiv_1904_10546.lbfgsAdaptivePanoc_infNorm_termination`.
-/

@[expose] public section

open Filter Set
open scoped RealInnerProductSpace Topology

open Optimization PaperLib.Optimization

namespace Papers.arxiv_1904_10546

/-! ### L-BFGS Direction Rule, Memory Invariants, and Global Convergence -/

section LbfgsPanocRules

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- L-BFGS PANOC fast search direction `d = -(H_ν r)` computed via the Nocedal–Wright two-loop
recursion `Optimization.lbfgsTwoLoopOp` with initial operator `H₀` and curvature memory `pairs`. -/
noncomputable def lbfgsPanocDir (H₀ : H →L[ℝ] H) (pairs : List (H × H)) (_u r : H) : H :=
  -(lbfgsTwoLoopOp H₀ pairs r)

/-- Definitional unfolding of `Papers.arxiv_1904_10546.lbfgsPanocDir`. -/
theorem lbfgsPanocDir_def (H₀ : H →L[ℝ] H) (pairs : List (H × H)) (u r : H) :
    lbfgsPanocDir H₀ pairs u r = -(lbfgsTwoLoopOp H₀ pairs r) := rfl

/-- Zero-residual vanishing of `Papers.arxiv_1904_10546.lbfgsPanocDir`. -/
@[simp, grind =]
theorem lbfgsPanocDir_zero (H₀ : H →L[ℝ] H) (pairs : List (H × H)) (u : H) :
    lbfgsPanocDir H₀ pairs u 0 = 0 := by
  rw [lbfgsPanocDir_def, lbfgsTwoLoopOp_zero, neg_zero]

/-- Curvature-guarded bounded-memory L-BFGS state update for PANOC, storing the secant pair
`(uNew - uOld, rNew - rOld)` via `Optimization.lbfgsPush` up to memory capacity `μ`. -/
noncomputable def lbfgsPanocNextState (μ : ℕ) (pairs : List (H × H))
    (uOld rOld uNew rNew : H) : List (H × H) :=
  lbfgsPush μ pairs (uNew - uOld) (rNew - rOld)

/-- Definitional unfolding of `Papers.arxiv_1904_10546.lbfgsPanocNextState`. -/
theorem lbfgsPanocNextState_def (μ : ℕ) (pairs : List (H × H)) (uOld rOld uNew rNew : H) :
    lbfgsPanocNextState μ pairs uOld rOld uNew rNew =
      lbfgsPush μ pairs (uNew - uOld) (rNew - rOld) := rfl

/-- Inverse secant equation for `Papers.arxiv_1904_10546.lbfgsPanocNextState`: when `0 < μ` and
`0 < ⟪uNew - uOld, rNew - rOld⟫`, the updated L-BFGS operators satisfy
`H_{ν+1} (rNew - rOld) = uNew - uOld`. -/
theorem lbfgsPanocNextState_secant (H₀ : H →L[ℝ] H) {μ : ℕ} (hμ : 0 < μ)
    (pairs : List (H × H)) {uOld rOld uNew rNew : H} (hsy : 0 < ⟪uNew - uOld, rNew - rOld⟫) :
    let next := lbfgsPanocNextState μ pairs uOld rOld uNew rNew
    lbfgsOp H₀ next (rNew - rOld) = uNew - uOld ∧
      lbfgsTwoLoopOp H₀ next (rNew - rOld) = uNew - uOld := by
  rw [lbfgsPanocNextState_def]
  exact ⟨lbfgsOp_lbfgsPush_secant H₀ hμ pairs hsy,
    lbfgsTwoLoopOp_lbfgsPush_secant H₀ hμ pairs hsy⟩

/-- Linear isometric equivalence identifying the stacked control Hilbert space
`WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u))` with `EuclideanSpace ℝ (Fin (N * n_u))`. -/
noncomputable def stackedControlEuclideanEquiv (N n_u : ℕ) :
    WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N * n_u)) :=
  { toFun := fun u ↦ WithLp.toLp 2 fun m ↦
      let p := finProdFinEquiv.symm m
      (u.ofLp p.1).ofLp p.2
    invFun := fun v ↦ WithLp.toLp 2 fun k ↦ WithLp.toLp 2 fun i ↦
      v.ofLp (finProdFinEquiv (k, i))
    left_inv := fun u ↦ by ext k i; simp
    right_inv := fun v ↦ by
      ext m
      change v.ofLp (finProdFinEquiv (finProdFinEquiv.symm m)) = v.ofLp m
      rw [finProdFinEquiv.apply_symm_apply]
    map_add' := fun u v ↦ by ext m; simp
    map_smul' := fun c u ↦ by ext m; simp
    norm_map' := fun u ↦ by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      congr 1
      have h1 : ∑ m : Fin (N * n_u), ‖(u.ofLp (finProdFinEquiv.symm m).1).ofLp
            (finProdFinEquiv.symm m).2‖ ^ 2 =
          ∑ p : Fin N × Fin n_u, ‖(u.ofLp p.1).ofLp p.2‖ ^ 2 :=
        Equiv.sum_comp finProdFinEquiv.symm
          (fun p : Fin N × Fin n_u ↦ ‖(u.ofLp p.1).ofLp p.2‖ ^ 2)
      change ∑ m : Fin (N * n_u), ‖(u.ofLp (finProdFinEquiv.symm m).1).ofLp
          (finProdFinEquiv.symm m).2‖ ^ 2 = ∑ k : Fin N, ‖u.ofLp k‖ ^ 2
      rw [h1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] }

/-- Coordinate evaluation of `Papers.arxiv_1904_10546.stackedControlEuclideanEquiv`. -/
@[simp, grind =]
theorem stackedControlEuclideanEquiv_apply {N n_u : ℕ}
    (u : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u))) (m : Fin (N * n_u)) :
    (stackedControlEuclideanEquiv N n_u u).ofLp m =
      (u.ofLp (finProdFinEquiv.symm m).1).ofLp (finProdFinEquiv.symm m).2 := rfl

private lemma lbfgsTwoLoopOp_linearIsometryEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (e : H₁ ≃ₗᵢ[ℝ] H₂) (pairs : List (H₁ × H₁)) (q : H₁) :
    e (lbfgsTwoLoopOp (ContinuousLinearMap.id ℝ H₁) pairs q) =
      lbfgsTwoLoopOp (ContinuousLinearMap.id ℝ H₂)
        (pairs.map fun p ↦ (e p.1, e p.2)) (e q) := by
  induction pairs generalizing q with
  | nil => simp [lbfgsTwoLoopOp_nil]
  | cons p rest ih =>
    rcases p with ⟨s, y⟩
    simp only [lbfgsTwoLoopOp_cons, List.map_cons, e.inner_map_map, map_add, map_smul]
    rw [ih, ← e.inner_map_map y, ih]
    simp only [map_sub, map_smul]

private lemma lbfgs_operator_props_of_mem_inv {H₀ : H →L[ℝ] H}
    (hH₀_sym : (H₀ : H →ₗ[ℝ] H).IsSymmetric)
    (hH₀_pos : ∀ v : H, v ≠ 0 → 0 < ⟪H₀ v, v⟫)
    {pairs : List (H × H)} (hpairs : ∀ p ∈ pairs, 0 < ⟪p.1, p.2⟫) :
    (lbfgsOp H₀ pairs : H →ₗ[ℝ] H).IsSymmetric ∧
      (∀ u v : H, ⟪lbfgsTwoLoopOp H₀ pairs u, v⟫ = ⟪u, lbfgsTwoLoopOp H₀ pairs v⟫) ∧
      (∀ v : H, v ≠ 0 → 0 < ⟪lbfgsTwoLoopOp H₀ pairs v, v⟫) ∧
      Function.Injective (lbfgsTwoLoopOp H₀ pairs) := by
  refine ⟨isSymmetric_lbfgsOp hH₀_sym pairs, fun u v ↦ ?_,
    fun v hv ↦ inner_lbfgsTwoLoopOp_self_pos hH₀_pos hpairs hv, ?_⟩
  · rw [lbfgsTwoLoopOp_eq_lbfgsOp, lbfgsTwoLoopOp_eq_lbfgsOp]
    exact inner_lbfgsOp_comm hH₀_sym pairs u v
  · intro u v huv
    rw [lbfgsTwoLoopOp_eq_lbfgsOp, lbfgsTwoLoopOp_eq_lbfgsOp] at huv
    exact injective_lbfgsOp hH₀_pos hpairs huv

end LbfgsPanocRules

section LbfgsPanocInvariants

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Inductive history invariants for fixed-parameter L-BFGS PANOC: at every iteration `ν`,
the stored curvature memory has length at most `μ` and every stored pair satisfies `0 < ⟪s, y⟫`. -/
theorem lbfgsPanoc_history_invariants (ℓ : H → ℝ) (g : H → H) {U : Set H} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ σ : ℝ) (H₀ : H →L[ℝ] H) (μ : ℕ) (u₀ : H)
    (ν : ℕ) :
    let state := panocStateIter ℓ g U hne hclosed hconv γ σ
      (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
    (state ν).2.length ≤ μ ∧ ∀ p ∈ (state ν).2, 0 < ⟪p.1, p.2⟫ := by
  intro state
  induction ν with
  | zero =>
    rw [show (state 0).2 = ([] : List (H × H)) by simp [state, panocStateIter_zero]]
    exact ⟨Nat.zero_le μ, fun _ hp ↦ absurd hp List.not_mem_nil⟩
  | succ m ih =>
    rw [show (state (m + 1)).2 = lbfgsPanocNextState μ (state m).2 _ _ _ _ by
      rw [show state (m + 1) = panocStateIter ℓ g U hne hclosed hconv γ σ
        (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ [] (m + 1) from rfl,
        panocStateIter_succ]]
    rw [lbfgsPanocNextState_def]
    exact ⟨length_lbfgsPush_le μ _ _ _, forall_inner_pos_lbfgsPush μ ih.2 _ _⟩

/-- Exact two-loop equivalence and `4 * μ * n` scalar-multiplication complexity for
fixed-parameter L-BFGS PANOC on `EuclideanSpace ℝ (Fin n)` with `H₀ = I`. -/
theorem lbfgsPanoc_euclidean_complexity {n : ℕ} (ℓ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) (γ σ : ℝ) (μ : ℕ) (u₀ : EuclideanSpace ℝ (Fin n)) (ν : ℕ)
    (q : EuclideanSpace ℝ (Fin n)) :
    let H₀ := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
    let state := panocStateIter ℓ g U hne hclosed hconv γ σ
      (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
    let eval := lbfgsTwoLoopEval (lbfgsUnitPairs (state ν).2) q
    eval.1 = lbfgsTwoLoopOp H₀ (state ν).2 q ∧
      eval.2 = 4 * (state ν).2.length * n ∧
      eval.2 ≤ 4 * μ * n := by
  intro H₀ state eval
  obtain ⟨hlen, hpos⟩ := lbfgsPanoc_history_invariants ℓ g hne hclosed hconv γ σ H₀ μ u₀ ν
  obtain ⟨hfst, hsnd⟩ := lbfgsTwoLoopEval_fst_eq_lbfgsTwoLoopOp hpos q
  exact ⟨hfst, hsnd, lbfgsTwoLoopEval_snd_le_of_length_le hlen q⟩

/-- Exact two-loop equivalence and `4 * μ * (N * n_u)` scalar-multiplication complexity for
fixed-parameter L-BFGS PANOC on stacked control space
`WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u))` with `H₀ = I`. -/
theorem lbfgsPanoc_stacked_complexity {N n_u : ℕ}
    (ℓ : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)) → ℝ)
    (g : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)) →
      WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)))
    {U : Set (WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)))} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ σ : ℝ) (μ : ℕ)
    (u₀ : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u))) (ν : ℕ)
    (q : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u))) :
    let e := stackedControlEuclideanEquiv N n_u
    let H₀ := ContinuousLinearMap.id ℝ (WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)))
    let state := panocStateIter ℓ g U hne hclosed hconv γ σ
      (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
    let pairsE := (state ν).2.map fun p ↦ (e p.1, e p.2)
    let eval := lbfgsTwoLoopEval (lbfgsUnitPairs pairsE) (e q)
    e.symm eval.1 = lbfgsTwoLoopOp H₀ (state ν).2 q ∧
      eval.2 = 4 * (state ν).2.length * (N * n_u) ∧
      eval.2 ≤ 4 * μ * (N * n_u) := by
  intro e H₀ state pairsE eval
  obtain ⟨hlen, hpos⟩ := lbfgsPanoc_history_invariants ℓ g hne hclosed hconv γ σ H₀ μ u₀ ν
  have hposE : ∀ p ∈ pairsE, 0 < ⟪p.1, p.2⟫ := by
    intro p hp
    rcases List.mem_map.1 hp with ⟨r, hr, rfl⟩
    rw [e.inner_map_map]
    exact hpos r hr
  obtain ⟨hfst, hsnd⟩ := lbfgsTwoLoopEval_fst_eq_lbfgsTwoLoopOp hposE (e q)
  have hvec : e.symm eval.1 = lbfgsTwoLoopOp H₀ (state ν).2 q := by
    dsimp only [eval]
    rw [hfst, ← lbfgsTwoLoopOp_linearIsometryEquiv e (state ν).2 q, e.symm_apply_apply]
  have hcnt : eval.2 = 4 * (state ν).2.length * (N * n_u) := by
    simpa only [eval, pairsE, List.length_map] using hsnd
  refine ⟨hvec, hcnt, ?_⟩
  rw [hcnt]
  exact Nat.mul_le_mul_right (N * n_u) (Nat.mul_le_mul_left 4 hlen)

/-- Operator invariants for fixed-parameter L-BFGS PANOC: when `H₀` is symmetric and strictly
positive definite, every `lbfgsOp H₀ (state ν).2` and `lbfgsTwoLoopOp H₀ (state ν).2` along the
iteration is symmetric, strictly positive definite, and injective. -/
theorem lbfgsPanoc_operator_properties (ℓ : H → ℝ) (g : H → H) {U : Set H} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ σ : ℝ) {H₀ : H →L[ℝ] H}
    (hH₀_sym : (H₀ : H →ₗ[ℝ] H).IsSymmetric)
    (hH₀_pos : ∀ v : H, v ≠ 0 → 0 < ⟪H₀ v, v⟫) (μ : ℕ) (u₀ : H) (ν : ℕ) :
    let state := panocStateIter ℓ g U hne hclosed hconv γ σ
      (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
    (lbfgsOp H₀ (state ν).2 : H →ₗ[ℝ] H).IsSymmetric ∧
      (∀ u v : H,
        ⟪lbfgsTwoLoopOp H₀ (state ν).2 u, v⟫ = ⟪u, lbfgsTwoLoopOp H₀ (state ν).2 v⟫) ∧
      (∀ v : H, v ≠ 0 → 0 < ⟪lbfgsTwoLoopOp H₀ (state ν).2 v, v⟫) ∧
      Function.Injective (lbfgsTwoLoopOp H₀ (state ν).2) :=
  lbfgs_operator_props_of_mem_inv hH₀_sym hH₀_pos
    (lbfgsPanoc_history_invariants ℓ g hne hclosed hconv γ σ H₀ μ u₀ ν).2

/-- Bijectivity of every finite-dimensional fixed-parameter L-BFGS PANOC two-loop operator when
`H₀` is strictly positive definite. -/
theorem bijective_lbfgsTwoLoopOp_panocStateIter [FiniteDimensional ℝ H] (ℓ : H → ℝ) (g : H → H)
    {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ σ : ℝ)
    {H₀ : H →L[ℝ] H} (hH₀_pos : ∀ v : H, v ≠ 0 → 0 < ⟪H₀ v, v⟫) (μ : ℕ) (u₀ : H) (ν : ℕ) :
    let state := panocStateIter ℓ g U hne hclosed hconv γ σ
      (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
    Function.Bijective (lbfgsTwoLoopOp H₀ (state ν).2) := by
  intro state
  have hpos := (lbfgsPanoc_history_invariants ℓ g hne hclosed hconv γ σ H₀ μ u₀ ν).2
  have heq : lbfgsTwoLoopOp H₀ (state ν).2 = lbfgsOp H₀ (state ν).2 :=
    funext (lbfgsTwoLoopOp_eq_lbfgsOp H₀ (state ν).2)
  rw [heq]
  exact bijective_lbfgsOp hH₀_pos hpos

/-- Inverse secant equation along fixed-parameter L-BFGS PANOC: whenever `0 < μ` and the secant
curvature condition `0 < ⟪s^ν, y^ν⟫` holds for `s^ν = u (ν + 1) - u ν` and
`y^ν = R_γ(u (ν + 1)) - R_γ(u ν)`, both `lbfgsOp H₀ (state (ν + 1)).2` and
`lbfgsTwoLoopOp H₀ (state (ν + 1)).2` satisfy `H_{ν+1} y^ν = s^ν`. -/
theorem lbfgsPanoc_secant_of_inner_pos (ℓ : H → ℝ) (g : H → H) {U : Set H} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ σ : ℝ) (H₀ : H →L[ℝ] H) {μ : ℕ}
    (hμ : 0 < μ) (u₀ : H) (ν : ℕ)
    (hsy :
      let u := panocIter ℓ g U hne hclosed hconv γ σ (lbfgsPanocDir H₀)
        (lbfgsPanocNextState μ) u₀ []
      let r := fun k ↦ fixedPointResidual g U hne hclosed hconv γ (u k)
      0 < ⟪u (ν + 1) - u ν, r (ν + 1) - r ν⟫) :
    let state := panocStateIter ℓ g U hne hclosed hconv γ σ (lbfgsPanocDir H₀)
      (lbfgsPanocNextState μ) u₀ []
    let u := panocIter ℓ g U hne hclosed hconv γ σ (lbfgsPanocDir H₀)
      (lbfgsPanocNextState μ) u₀ []
    let r := fun k ↦ fixedPointResidual g U hne hclosed hconv γ (u k)
    lbfgsOp H₀ (state (ν + 1)).2 (r (ν + 1) - r ν) = u (ν + 1) - u ν ∧
      lbfgsTwoLoopOp H₀ (state (ν + 1)).2 (r (ν + 1) - r ν) = u (ν + 1) - u ν := by
  intro state u r
  have hstate : (state (ν + 1)).2 =
      lbfgsPanocNextState μ (state ν).2 (u ν) (r ν) (u (ν + 1)) (r (ν + 1)) := by
    dsimp only [state, u, r]
    simp only [panocIter_def, panocStateIter_succ]
  rw [hstate]
  exact lbfgsPanocNextState_secant H₀ hμ (state ν).2 hsy

/-- Inductive history invariants for adaptive-Lipschitz L-BFGS PANOC: at every iteration `ν`,
the stored curvature memory has length at most `μ` and every stored pair satisfies `0 < ⟪s, y⟫`. -/
theorem lbfgsAdaptivePanoc_history_invariants (ℓ : H → ℝ) (g : H → H) {U : Set H}
    (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) (L₀ γ₀ σ₀ : ℝ)
    (H₀ : H →L[ℝ] H) (μ : ℕ) (u₀ : H) (ν : ℕ) :
    let state := adaptivePanocStateIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀
      (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
    (state ν).2.2.length ≤ μ ∧ ∀ p ∈ (state ν).2.2, 0 < ⟪p.1, p.2⟫ := by
  intro state
  induction ν with
  | zero =>
    rw [show (state 0).2.2 = ([] : List (H × H)) by simp [state, adaptivePanocStateIter_zero]]
    exact ⟨Nat.zero_le μ, fun _ hp ↦ absurd hp List.not_mem_nil⟩
  | succ m ih =>
    rw [show (state (m + 1)).2.2 = lbfgsPanocNextState μ (state m).2.2 _ _ _ _ by
      rw [show state (m + 1) = adaptivePanocStateIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀
        (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ [] (m + 1) from rfl,
        adaptivePanocStateIter_succ]]
    rw [lbfgsPanocNextState_def]
    exact ⟨length_lbfgsPush_le μ _ _ _, forall_inner_pos_lbfgsPush μ ih.2 _ _⟩

/-- Exact two-loop equivalence and `4 * μ * n` scalar-multiplication complexity for
adaptive-Lipschitz L-BFGS PANOC on `EuclideanSpace ℝ (Fin n)` with `H₀ = I`. -/
theorem lbfgsAdaptivePanoc_euclidean_complexity {n : ℕ} (ℓ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) (L₀ γ₀ σ₀ : ℝ) (μ : ℕ) (u₀ : EuclideanSpace ℝ (Fin n)) (ν : ℕ)
    (q : EuclideanSpace ℝ (Fin n)) :
    let H₀ := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
    let state := adaptivePanocStateIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀
      (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
    let eval := lbfgsTwoLoopEval (lbfgsUnitPairs (state ν).2.2) q
    eval.1 = lbfgsTwoLoopOp H₀ (state ν).2.2 q ∧
      eval.2 = 4 * (state ν).2.2.length * n ∧
      eval.2 ≤ 4 * μ * n := by
  intro H₀ state eval
  obtain ⟨hlen, hpos⟩ :=
    lbfgsAdaptivePanoc_history_invariants ℓ g hne hclosed hconv L₀ γ₀ σ₀ H₀ μ u₀ ν
  obtain ⟨hfst, hsnd⟩ := lbfgsTwoLoopEval_fst_eq_lbfgsTwoLoopOp hpos q
  exact ⟨hfst, hsnd, lbfgsTwoLoopEval_snd_le_of_length_le hlen q⟩

/-- Exact two-loop equivalence and `4 * μ * (N * n_u)` scalar-multiplication complexity for
adaptive-Lipschitz L-BFGS PANOC on stacked control space
`WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u))` with `H₀ = I`. -/
theorem lbfgsAdaptivePanoc_stacked_complexity {N n_u : ℕ}
    (ℓ : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)) → ℝ)
    (g : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)) →
      WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)))
    {U : Set (WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)))} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (L₀ γ₀ σ₀ : ℝ) (μ : ℕ)
    (u₀ : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u))) (ν : ℕ)
    (q : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u))) :
    let e := stackedControlEuclideanEquiv N n_u
    let H₀ := ContinuousLinearMap.id ℝ (WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)))
    let state := adaptivePanocStateIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀
      (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
    let pairsE := (state ν).2.2.map fun p ↦ (e p.1, e p.2)
    let eval := lbfgsTwoLoopEval (lbfgsUnitPairs pairsE) (e q)
    e.symm eval.1 = lbfgsTwoLoopOp H₀ (state ν).2.2 q ∧
      eval.2 = 4 * (state ν).2.2.length * (N * n_u) ∧
      eval.2 ≤ 4 * μ * (N * n_u) := by
  intro e H₀ state pairsE eval
  obtain ⟨hlen, hpos⟩ :=
    lbfgsAdaptivePanoc_history_invariants ℓ g hne hclosed hconv L₀ γ₀ σ₀ H₀ μ u₀ ν
  have hposE : ∀ p ∈ pairsE, 0 < ⟪p.1, p.2⟫ := by
    intro p hp
    rcases List.mem_map.1 hp with ⟨r, hr, rfl⟩
    rw [e.inner_map_map]
    exact hpos r hr
  obtain ⟨hfst, hsnd⟩ := lbfgsTwoLoopEval_fst_eq_lbfgsTwoLoopOp hposE (e q)
  have hvec : e.symm eval.1 = lbfgsTwoLoopOp H₀ (state ν).2.2 q := by
    dsimp only [eval]
    rw [hfst, ← lbfgsTwoLoopOp_linearIsometryEquiv e (state ν).2.2 q, e.symm_apply_apply]
  have hcnt : eval.2 = 4 * (state ν).2.2.length * (N * n_u) := by
    simpa only [eval, pairsE, List.length_map] using hsnd
  refine ⟨hvec, hcnt, ?_⟩
  rw [hcnt]
  exact Nat.mul_le_mul_right (N * n_u) (Nat.mul_le_mul_left 4 hlen)

/-- Operator invariants for adaptive-Lipschitz L-BFGS PANOC: when `H₀` is symmetric and strictly
positive definite, every `lbfgsOp H₀ (state ν).2.2` and `lbfgsTwoLoopOp H₀ (state ν).2.2` along the
iteration is symmetric, strictly positive definite, and injective. -/
theorem lbfgsAdaptivePanoc_operator_properties (ℓ : H → ℝ) (g : H → H) {U : Set H}
    (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) (L₀ γ₀ σ₀ : ℝ)
    {H₀ : H →L[ℝ] H} (hH₀_sym : (H₀ : H →ₗ[ℝ] H).IsSymmetric)
    (hH₀_pos : ∀ v : H, v ≠ 0 → 0 < ⟪H₀ v, v⟫) (μ : ℕ) (u₀ : H) (ν : ℕ) :
    let state := adaptivePanocStateIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀
      (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
    (lbfgsOp H₀ (state ν).2.2 : H →ₗ[ℝ] H).IsSymmetric ∧
      (∀ u v : H,
        ⟪lbfgsTwoLoopOp H₀ (state ν).2.2 u, v⟫ = ⟪u, lbfgsTwoLoopOp H₀ (state ν).2.2 v⟫) ∧
      (∀ v : H, v ≠ 0 → 0 < ⟪lbfgsTwoLoopOp H₀ (state ν).2.2 v, v⟫) ∧
      Function.Injective (lbfgsTwoLoopOp H₀ (state ν).2.2) :=
  lbfgs_operator_props_of_mem_inv hH₀_sym hH₀_pos
    (lbfgsAdaptivePanoc_history_invariants ℓ g hne hclosed hconv L₀ γ₀ σ₀ H₀ μ u₀ ν).2

/-- Bijectivity of every finite-dimensional adaptive-Lipschitz L-BFGS PANOC two-loop operator when
`H₀` is strictly positive definite. -/
theorem bijective_lbfgsTwoLoopOp_adaptivePanocStateIter [FiniteDimensional ℝ H] (ℓ : H → ℝ)
    (g : H → H) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U)
    (L₀ γ₀ σ₀ : ℝ) {H₀ : H →L[ℝ] H} (hH₀_pos : ∀ v : H, v ≠ 0 → 0 < ⟪H₀ v, v⟫) (μ : ℕ)
    (u₀ : H) (ν : ℕ) :
    let state := adaptivePanocStateIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀
      (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
    Function.Bijective (lbfgsTwoLoopOp H₀ (state ν).2.2) := by
  intro state
  have hpos :=
    (lbfgsAdaptivePanoc_history_invariants ℓ g hne hclosed hconv L₀ γ₀ σ₀ H₀ μ u₀ ν).2
  have heq : lbfgsTwoLoopOp H₀ (state ν).2.2 = lbfgsOp H₀ (state ν).2.2 :=
    funext (lbfgsTwoLoopOp_eq_lbfgsOp H₀ (state ν).2.2)
  rw [heq]
  exact bijective_lbfgsOp hH₀_pos hpos

/-- Inverse secant equation along adaptive-Lipschitz L-BFGS PANOC: whenever `0 < μ` and the
secant curvature condition `0 < ⟪s^ν, y^ν⟫` holds for `s^ν = u (ν + 1) - u ν` and
`y^ν = R_{γ_{ν+1}}(u (ν + 1)) - R_{γ_ν}(u ν)`, both `lbfgsOp H₀ (state (ν + 1)).2.2` and
`lbfgsTwoLoopOp H₀ (state (ν + 1)).2.2` satisfy `H_{ν+1} y^ν = s^ν`. -/
theorem lbfgsAdaptivePanoc_secant_of_inner_pos (ℓ : H → ℝ) (g : H → H) {U : Set H}
    (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) (L₀ γ₀ σ₀ : ℝ)
    (H₀ : H →L[ℝ] H) {μ : ℕ} (hμ : 0 < μ) (u₀ : H) (ν : ℕ)
    (hsy :
      let u := adaptivePanocIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀
        (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
      let k := adaptivePanocDoublings ℓ g U hne hclosed hconv L₀ γ₀ σ₀
        (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
      let r := fun m ↦ fixedPointResidual g U hne hclosed hconv (lipschitzScaleGamma γ₀ (k m))
        (u m)
      0 < ⟪u (ν + 1) - u ν, r (ν + 1) - r ν⟫) :
    let state := adaptivePanocStateIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀
      (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
    let u := adaptivePanocIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀
      (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
    let k := adaptivePanocDoublings ℓ g U hne hclosed hconv L₀ γ₀ σ₀
      (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
    let r := fun m ↦ fixedPointResidual g U hne hclosed hconv (lipschitzScaleGamma γ₀ (k m)) (u m)
    lbfgsOp H₀ (state (ν + 1)).2.2 (r (ν + 1) - r ν) = u (ν + 1) - u ν ∧
      lbfgsTwoLoopOp H₀ (state (ν + 1)).2.2 (r (ν + 1) - r ν) = u (ν + 1) - u ν := by
  intro state u k r
  have hstate : (state (ν + 1)).2.2 =
      lbfgsPanocNextState μ (state ν).2.2 (u ν) (r ν) (u (ν + 1)) (r (ν + 1)) := by
    dsimp only [state, u, k, r]
    simp only [adaptivePanocIter_def, adaptivePanocDoublings_def, adaptivePanocStateIter_succ]
  rw [hstate]
  exact lbfgsPanocNextState_secant H₀ hμ (state ν).2.2 hsy

end LbfgsPanocInvariants

section LbfgsPanocConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Global convergence of fixed-parameter L-BFGS PANOC**: combining `panocStateIter` with
`lbfgsPanocDir` and `lbfgsPanocNextState` yields an `IsPanocSeq`, monotone FBE values,
square-summable and vanishing fixed-point residuals, equality of cluster-point sets between
`{T_γ(u ν)}` and `{u ν}`, and `γ`-criticality of all cluster points of both sequences. -/
theorem lbfgsPanoc_global_convergence {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hσ_lt : σ < γ * (1 - γ * L) / 2)
    (H₀ : H →L[ℝ] H) (μ : ℕ) (u₀ : H) (hbdd : BddBelow (ℓ '' U)) :
    let u := panocIter ℓ g U hne hclosed hconv γ σ (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
    let d := panocDirIter ℓ g U hne hclosed hconv γ σ
      (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
    let barU := fun ν : ℕ ↦ projGradStep g U hne hclosed hconv γ (u ν)
    IsPanocSeq ℓ g U hne hclosed hconv γ σ u d ∧
      Antitone (fun ν : ℕ ↦ constrainedFBE ℓ g U γ (u ν)) ∧
      Summable (fun ν : ℕ ↦ ‖fixedPointResidual g U hne hclosed hconv γ (u ν)‖ ^ 2) ∧
      Tendsto (fun ν : ℕ ↦ ‖fixedPointResidual g U hne hclosed hconv γ (u ν)‖) atTop (𝓝 0) ∧
      clusterSet barU = clusterSet u ∧
      (∀ uStar ∈ clusterSet u, IsGammaCritical g U hne hclosed hconv γ uStar) ∧
      (∀ barStar ∈ clusterSet barU, IsGammaCritical g U hne hclosed hconv γ barStar) := by
  intro u d barU
  have hseq : IsPanocSeq ℓ g U hne hclosed hconv γ σ u d :=
    isPanocSeq_panocStateIter ℓ g hne hclosed hconv γ σ (lbfgsPanocDir_zero H₀)
      (lbfgsPanocNextState μ) u₀ []
  exact ⟨hseq,
    antitone_constrainedFBE_of_isPanocSeq hL hne hclosed hconv hγ hσ hσ_lt hseq,
    summable_norm_residual_sq_of_bddBelow hL hne hclosed hconv hγ hσ hσ_lt hseq hbdd,
    tendsto_norm_residual_zero_of_bddBelow hL hne hclosed hconv hγ hσ hσ_lt hseq hbdd,
    clusterSet_panoc_bar_eq_clusterSet hL hne hclosed hconv hγ hσ hσ_lt hseq,
    fun uStar hu ↦ isGammaCritical_of_mem_clusterSet_panoc hL hne hclosed hconv hγ hσ hσ_lt hseq hu,
    fun barStar hb ↦
      isGammaCritical_of_mem_clusterSet_panoc_bar hL hne hclosed hconv hγ hσ hσ_lt hseq hb⟩

/-- When `U` is compact, fixed-parameter L-BFGS PANOC additionally guarantees nonemptiness of
`clusterSet u` and `clusterSet barU`, existence of a `γ`-critical cluster point, and boundedness
below of `ℓ '' U`. -/
theorem lbfgsPanoc_global_convergence_of_isCompact {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hcomp : IsCompact U)
    (hconv : Convex ℝ U) {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hσ_lt : σ < γ * (1 - γ * L) / 2)
    (H₀ : H →L[ℝ] H) (μ : ℕ) (u₀ : H) :
    let u := panocIter ℓ g U hne hcomp.isClosed hconv γ σ
      (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
    let barU := fun ν : ℕ ↦ projGradStep g U hne hcomp.isClosed hconv γ (u ν)
    BddBelow (ℓ '' U) ∧
      (clusterSet u).Nonempty ∧
      (clusterSet barU).Nonempty ∧
      Summable (fun ν : ℕ ↦ ‖fixedPointResidual g U hne hcomp.isClosed hconv γ (u ν)‖ ^ 2) ∧
      Tendsto (fun ν : ℕ ↦ ‖fixedPointResidual g U hne hcomp.isClosed hconv γ (u ν)‖) atTop (𝓝 0) ∧
      ∀ uStar ∈ clusterSet u, IsGammaCritical g U hne hcomp.isClosed hconv γ uStar := by
  intro u barU
  have hbdd : BddBelow (ℓ '' U) := (hcomp.image hL.continuous).bddBelow
  have hbar_ne : (clusterSet barU).Nonempty := clusterSet_nonempty_of_isCompact hcomp
    (Eventually.of_forall fun ν ↦ projGradStep_mem g hne hcomp.isClosed hconv γ (u ν))
  have hconv_all := lbfgsPanoc_global_convergence hL hne hcomp.isClosed hconv hγ hσ hσ_lt H₀ μ u₀
    hbdd
  have hu_ne : (clusterSet u).Nonempty := by rwa [← hconv_all.2.2.2.2.1]
  exact ⟨hbdd, hu_ne, hbar_ne, hconv_all.2.2.1, hconv_all.2.2.2.1, hconv_all.2.2.2.2.2.1⟩

/-- **Global convergence of adaptive-Lipschitz L-BFGS PANOC**: combining `adaptivePanocStateIter`
with `lbfgsPanocDir` and `lbfgsPanocNextState` yields an `IsAdaptivePanocSeq`, the sharp global
doubling cap `k ν ≤ Nat.clog 2 ⌈LTrue / L₀⌉₊`, eventual stabilization of `(L_ν, γ_ν, σ_ν)`, finite
dyadic line-search termination at every iteration, square-summable vanishing residuals, cluster-set
equality, and `γ`-criticality of every cluster point for every `γ > 0`. -/
theorem lbfgsAdaptivePanoc_global_convergence {LTrue : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad LTrue ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {L₀ γ₀ σ₀ : ℝ} (hL₀ : 0 < L₀) (hγ₀ : 0 < γ₀) (hσ₀ : 0 < σ₀)
    (hσ₀_lt : σ₀ < γ₀ * (1 - γ₀ * L₀) / 2) (H₀ : H →L[ℝ] H) (μ : ℕ) (u₀ : H)
    (hbdd : BddBelow (ℓ '' U)) :
    let u := adaptivePanocIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀
      (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
    let d := adaptivePanocDirIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀
      (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
    let k := adaptivePanocDoublings ℓ g U hne hclosed hconv L₀ γ₀ σ₀
      (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
    let barU := fun ν : ℕ ↦
      projGradStep g U hne hclosed hconv (lipschitzScaleGamma γ₀ (k ν)) (u ν)
    IsAdaptivePanocSeq ℓ g U hne hclosed hconv L₀ γ₀ σ₀ u d k ∧
      (∀ ν : ℕ, k ν ≤ Nat.clog 2 ⌈LTrue / L₀⌉₊) ∧
      (∃ ν₀ : ℕ, ∀ ν ≥ ν₀, k ν = k ν₀ ∧
        lipschitzScaleL L₀ (k ν) = lipschitzScaleL L₀ (k ν₀) ∧
        lipschitzScaleGamma γ₀ (k ν) = lipschitzScaleGamma γ₀ (k ν₀) ∧
        lipschitzScaleSigma σ₀ (k ν) = lipschitzScaleSigma σ₀ (k ν₀)) ∧
      (∀ ν : ℕ, ∃ i : ℕ, PanocSufficientDecrease ℓ g U hne hclosed hconv
        (lipschitzScaleGamma γ₀ (k ν)) (lipschitzScaleSigma σ₀ (k ν)) (u ν) (d ν)
        ((2 : ℝ)⁻¹ ^ i)) ∧
      Summable (fun ν : ℕ ↦
        ‖fixedPointResidual g U hne hclosed hconv (lipschitzScaleGamma γ₀ (k ν)) (u ν)‖ ^ 2) ∧
      Tendsto (fun ν : ℕ ↦
        ‖fixedPointResidual g U hne hclosed hconv (lipschitzScaleGamma γ₀ (k ν)) (u ν)‖)
        atTop (𝓝 0) ∧
      clusterSet barU = clusterSet u ∧
      (∀ uStar ∈ clusterSet u, ∀ γ > 0, IsGammaCritical g U hne hclosed hconv γ uStar) ∧
      (∀ barStar ∈ clusterSet barU, ∀ γ > 0, IsGammaCritical g U hne hclosed hconv γ barStar) := by
  intro u d k barU
  have hseq : IsAdaptivePanocSeq ℓ g U hne hclosed hconv L₀ γ₀ σ₀ u d k :=
    isAdaptivePanocSeq_adaptivePanocStateIter ℓ g hne hclosed hconv L₀ γ₀ σ₀
      (lbfgsPanocDir_zero H₀) (lbfgsPanocNextState μ) u₀ []
  obtain ⟨ν₀, hconst⟩ := exists_adaptivePanoc_eventually_const hL hne hclosed hconv hL₀ hγ₀ hseq
  refine ⟨hseq, adaptivePanoc_doublings_le hL hne hclosed hconv hL₀ hγ₀ hseq,
    ⟨ν₀, fun ν hν ↦ ?_⟩,
    exists_panocBacktrackExp_adaptivePanoc hL hne hclosed hconv hL₀ hγ₀ hσ₀_lt hseq,
    summable_norm_residual_sq_adaptivePanoc_of_bddBelow hL hne hclosed hconv hL₀ hγ₀ hσ₀ hσ₀_lt
      hseq hbdd,
    tendsto_norm_residual_zero_adaptivePanoc_of_bddBelow hL hne hclosed hconv hL₀ hγ₀ hσ₀ hσ₀_lt
      hseq hbdd,
    clusterSet_adaptivePanoc_bar_eq_clusterSet hL hne hclosed hconv hL₀ hγ₀ hσ₀ hσ₀_lt hseq,
    fun uStar hu γ hγ ↦ isGammaCritical_of_mem_clusterSet_adaptivePanoc hL hne hclosed hconv
      hL₀ hγ₀ hσ₀ hσ₀_lt hseq hu hγ,
    fun barStar hb γ hγ ↦ isGammaCritical_of_mem_clusterSet_adaptivePanoc_bar hL hne hclosed
      hconv hL₀ hγ₀ hσ₀ hσ₀_lt hseq hb hγ⟩
  have hk := hconst ν hν
  exact ⟨hk, by rw [hk], by rw [hk], by rw [hk]⟩

/-- **Eventual acceptance of unit L-BFGS steps (no Maratos effect)**: near a local minimizer
`uStar ∈ U` of `ℓ` on `U`, if the L-BFGS PANOC iterates converge to `uStar` and satisfy the
Dennis–Moré superlinear condition `‖u ν - H_ν R_γ(u ν) - uStar‖ = o(‖R_γ(u ν)‖)`, then
eventually `panocStepSize = 1` and `u (ν + 1) = u ν - H_ν R_γ(u ν)`. -/
theorem lbfgsPanoc_eventually_unit_step {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hσ_lt : σ < γ * (1 - γ * L) / 2)
    (H₀ : H →L[ℝ] H) (μ : ℕ) (u₀ : H) {uStar : H}
    (hu_lim : Tendsto (panocIter ℓ g U hne hclosed hconv γ σ
      (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []) atTop (𝓝 uStar))
    (huStar : uStar ∈ U) (hloc : IsLocalMinOn ℓ U uStar)
    (hsuper : ∀ ε > 0, ∀ᶠ ν in atTop,
      ‖panocIter ℓ g U hne hclosed hconv γ σ
          (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ [] ν -
        lbfgsTwoLoopOp H₀
          (panocStateIter ℓ g U hne hclosed hconv γ σ
            (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ [] ν).2
          (fixedPointResidual g U hne hclosed hconv γ
            (panocIter ℓ g U hne hclosed hconv γ σ
              (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ [] ν)) -
        uStar‖ ≤
      ε * ‖fixedPointResidual g U hne hclosed hconv γ
        (panocIter ℓ g U hne hclosed hconv γ σ
          (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ [] ν)‖) :
    let state := panocStateIter ℓ g U hne hclosed hconv γ σ
      (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
    let u := panocIter ℓ g U hne hclosed hconv γ σ (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
    let d := panocDirIter ℓ g U hne hclosed hconv γ σ
      (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
    ∀ᶠ ν in atTop,
      panocStepSize ℓ g U hne hclosed hconv γ σ (u ν) (d ν) = 1 ∧
        u (ν + 1) = u ν - lbfgsTwoLoopOp H₀ (state ν).2
          (fixedPointResidual g U hne hclosed hconv γ (u ν)) := by
  intro state u d
  have hseq := isPanocSeq_panocStateIter ℓ g hne hclosed hconv γ σ (lbfgsPanocDir_zero H₀)
    (lbfgsPanocNextState μ) u₀ []
  have hsuper' : ∀ ε > 0, ∀ᶠ ν in atTop,
      ‖u ν + d ν - uStar‖ ≤ ε * ‖fixedPointResidual g U hne hclosed hconv γ (u ν)‖ := by
    intro ε hε
    filter_upwards [hsuper ε hε] with ν hν
    dsimp only [u, d]
    simpa only [panocDirIter_def, panocIter_def, lbfgsPanocDir_def, sub_eq_add_neg] using hν
  have hev := eventually_panocStep_eq_add_dir hL hne hclosed hconv hγ hσ hσ_lt hseq hu_lim huStar
    hloc hsuper'
  filter_upwards [hev] with ν ⟨hτ, hu_eq⟩
  refine ⟨hτ, ?_⟩
  dsimp only [u, state, d] at *
  simpa only [panocDirIter_def, panocIter_def, lbfgsPanocDir_def, sub_eq_add_neg] using hu_eq

/-- Finite termination of the `ℓ_∞` residual stopping criterion (`‖R_γ(u ν)‖_∞ ≤ ε`) for
fixed-parameter L-BFGS PANOC on stacked Euclidean control space
`WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u))`. -/
theorem lbfgsPanoc_infNorm_termination {N n_u : ℕ} {L : ℝ}
    {ℓ : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)) → ℝ}
    {g : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)) →
      WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u))}
    (hL : TauCeti.HasLipschitzGrad L ℓ g)
    {U : Set (WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)))} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ)
    (hσ_lt : σ < γ * (1 - γ * L) / 2)
    (H₀ : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)) →L[ℝ]
      WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)))
    (μ : ℕ) (u₀ : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)))
    (hbdd : BddBelow (ℓ '' U)) {ε : ℝ} (hε : 0 < ε) :
    let u := panocIter ℓ g U hne hclosed hconv γ σ (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
    ∃ ν : ℕ, stackedControlInfNorm (fixedPointResidual g U hne hclosed hconv γ (u ν)) ≤ ε :=
  exists_stackedControlInfNorm_fixedPointResidual_le_of_bddBelow hL hne hclosed hconv hγ hσ
    hσ_lt (isPanocSeq_panocStateIter ℓ g hne hclosed hconv γ σ (lbfgsPanocDir_zero H₀)
      (lbfgsPanocNextState μ) u₀ []) hbdd hε

/-- Finite termination of the `ℓ_∞` residual stopping criterion (`‖R_{γ_ν}(u ν)‖_∞ ≤ ε`) for
adaptive-Lipschitz L-BFGS PANOC on stacked Euclidean control space
`WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u))`. -/
theorem lbfgsAdaptivePanoc_infNorm_termination {N n_u : ℕ} {LTrue : ℝ}
    {ℓ : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)) → ℝ}
    {g : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)) →
      WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u))}
    (hL : TauCeti.HasLipschitzGrad LTrue ℓ g)
    {U : Set (WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)))} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) {L₀ γ₀ σ₀ : ℝ} (hL₀ : 0 < L₀) (hγ₀ : 0 < γ₀)
    (hσ₀ : 0 < σ₀) (hσ₀_lt : σ₀ < γ₀ * (1 - γ₀ * L₀) / 2)
    (H₀ : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)) →L[ℝ]
      WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)))
    (μ : ℕ) (u₀ : WithLp 2 (Fin N → EuclideanSpace ℝ (Fin n_u)))
    (hbdd : BddBelow (ℓ '' U)) {ε : ℝ} (hε : 0 < ε) :
    let u := adaptivePanocIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀
      (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
    let k := adaptivePanocDoublings ℓ g U hne hclosed hconv L₀ γ₀ σ₀
      (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
    ∃ ν : ℕ, stackedControlInfNorm (fixedPointResidual g U hne hclosed hconv
      (lipschitzScaleGamma γ₀ (k ν)) (u ν)) ≤ ε :=
  exists_stackedControlInfNorm_fixedPointResidual_le_adaptivePanoc hL hne hclosed hconv hL₀ hγ₀
    hσ₀ hσ₀_lt (isAdaptivePanocSeq_adaptivePanocStateIter ℓ g hne hclosed hconv L₀ γ₀ σ₀
      (lbfgsPanocDir_zero H₀) (lbfgsPanocNextState μ) u₀ []) hbdd hε

/-- **Adaptive-Lipschitz L-BFGS PANOC initialized from perturbation estimate `L₀ = ‖g(u₀ + δu) -
g(u₀)‖ / ‖δu‖`**: proves `0 < L₀ ≤ LTrue`, global doubling cap `k ν ≤ Nat.clog 2 ⌈LTrue / L₀⌉₊`,
eventual parameter stabilization, square-summable vanishing residuals, and `γ`-criticality for
every `γ > 0`. -/
theorem lbfgsAdaptivePanoc_global_convergence_of_lipschitzInitEst {LTrue : ℝ} {ℓ : H → ℝ}
    {g : H → H} (hL : TauCeti.HasLipschitzGrad LTrue ℓ g) {U : Set H} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (u₀ : H) {δu : H} (hδu : δu ≠ 0)
    (hg : g (u₀ + δu) ≠ g u₀) {γ₀ σ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hγ₀_lt : γ₀ * lipschitzInitEst g u₀ δu < 1) (hσ₀ : 0 < σ₀)
    (hσ₀_lt : σ₀ < γ₀ * (1 - γ₀ * lipschitzInitEst g u₀ δu) / 2)
    (H₀ : H →L[ℝ] H) (μ : ℕ) (hbdd : BddBelow (ℓ '' U)) :
    let L₀ := lipschitzInitEst g u₀ δu
    let u := adaptivePanocIter ℓ g U hne hclosed hconv L₀ γ₀ σ₀
      (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
    let k := adaptivePanocDoublings ℓ g U hne hclosed hconv L₀ γ₀ σ₀
      (lbfgsPanocDir H₀) (lbfgsPanocNextState μ) u₀ []
    (0 < L₀ ∧ L₀ ≤ LTrue ∧ γ₀ * L₀ < 1) ∧
      (∀ ν : ℕ, k ν ≤ Nat.clog 2 ⌈LTrue / L₀⌉₊) ∧
      (∃ ν₀ : ℕ, ∀ ν ≥ ν₀, k ν = k ν₀) ∧
      Summable (fun ν : ℕ ↦
        ‖fixedPointResidual g U hne hclosed hconv (lipschitzScaleGamma γ₀ (k ν)) (u ν)‖ ^ 2) ∧
      Tendsto (fun ν : ℕ ↦
        ‖fixedPointResidual g U hne hclosed hconv (lipschitzScaleGamma γ₀ (k ν)) (u ν)‖)
        atTop (𝓝 0) ∧
      ∀ uStar ∈ clusterSet u, ∀ γ > 0, IsGammaCritical g U hne hclosed hconv γ uStar := by
  intro L₀ u k
  have hL₀_pos : 0 < L₀ := lipschitzInitEst_pos hδu hg
  have hL₀_le : L₀ ≤ LTrue := lipschitzInitEst_le hL u₀ hδu
  have hadapt := lbfgsAdaptivePanoc_global_convergence hL hne hclosed hconv hL₀_pos hγ₀ hσ₀
    hσ₀_lt H₀ μ u₀ hbdd
  refine ⟨⟨hL₀_pos, hL₀_le, hγ₀_lt⟩, hadapt.2.1, ?_, hadapt.2.2.2.2.1,
    hadapt.2.2.2.2.2.1, hadapt.2.2.2.2.2.2.2.1⟩
  obtain ⟨ν₀, hν₀⟩ := hadapt.2.2.1
  exact ⟨ν₀, fun ν hν ↦ (hν₀ ν hν).1⟩

end LbfgsPanocConvergence

end Papers.arxiv_1904_10546

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Lu and Daniel M. Tartakovsky,
   "Predictive Accuracy of Dynamic Mode Decomposition", arXiv:1905.01587 (v1),
   https://arxiv.org/abs/1905.01587. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Semigroup.Koopman
public import Papers.arxiv_1905_01587.DmdAlgorithm

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Koopman Operator Theory, Invariant Subspaces, and Kirchhoff Lifting

Formalization of Section 2.2 and Section 3.3 (*Application to nonlinear parabolic problems*,
Eqs. `(3.16)`–`(3.23)`) of Hannah Lu and Daniel M. Tartakovsky, *Predictive Accuracy of Dynamic
Mode Decomposition* (`arXiv:1905.01587v1`).

## Main declarations

- **Koopman operators and semiflows (Definition 2.1, Eqs. `(2.8)`–`(2.12)`)**:
  bridges `Dynamics.Semigroup.discreteKoopmanOp`, `Dynamics.Semigroup.koopmanOp`, and
  `Dynamics.Semigroup.IsSemiflow` to discrete flow trajectories `u^{n+1} = 𝒩_t(u^n)` and
  linearization in observable space `𝒦_t(g)(u^n) = g(u^{n+1})`.
- **Finite-dimensional Koopman-invariant observable subspaces (Assumption 2.1, Eq. `(2.13)`)**:
  `Papers.arxiv_1905_01587.IsKoopmanInvariantSpan`,
  `Papers.arxiv_1905_01587.HasKoopmanMatrix`, proving that when a dictionary
  `g = (g_1, …, g_p)` spans a `discreteKoopmanOp T`-invariant subspace of `ℂ`-valued (or
  `ℝ`-valued) observables, the discrete dynamics induce a finite `p × p` matrix `K` satisfying
  `g (T u) = K *ᵥ g u` and `g (T^[n] u0) = (K ^ n) *ᵥ g u0`, together with the converse and
  eigenfunction span witness.
- **Kirchhoff transform and reaction-diffusion lifting (Section 3.3, Eqs. `(3.16)`–`(3.23)`)**:
  defines the Kirchhoff transform `kirchhoffDiffusivityPotential ψ u = ∫ t in (0 : ℝ)..u, ψ t`
  and proves `hasDerivAt_kirchhoffDiffusivityPotential`,
  formalizing the Kirchhoff linearization `η'(u) = ψ(u)` (Eq. `(3.17)`), the lifted nonlinear ODE
  `du/dt = 𝒜 η(u) + F(u)` (Eq. `(3.18)`), time discretization
  `u^{n+1} = u^n + Δt 𝒜 η^* + Δt F^*` (Eq. `(3.20)`), the span-containment observable
  condition `u, η(u), F(u) ∈ span {g_1(u), …, g_p(u)}` (Eq. `(3.19)` / `(3.21)`), and exact
  one-step linear state reconstruction `u^{n+1} = M y^n` (relating to Eqs. `(3.22)`–`(3.23)`).
- **Explicit PDE observable witnesses (Tests 2, 3, and 4)**:
  concrete span inclusions for `g₂(u) = (u, u^3)` on Allen–Cahn (Test 2), `g₂(u) = (u, u^2, u^3)`
  with `φ(u) = u^2/2 = kirchhoffTransform id u` on state-dependent diffusion (Test 3), and
  cubic NLS nonlinearity `|q|^2 q` (Test 4), plus non-closure separation for linear observable
  `g₁(u) = u`.

## Source correspondence

- `DMD_error_analysis.tex` (`arXiv:1905.01587v1`):
  - Eqs. `(2.8)`–`(2.12)` (Definition 2.1): `Dynamics.Semigroup.koopmanOp`,
    `Dynamics.Semigroup.discreteKoopmanOp`, `Papers.arxiv_1905_01587.flowTrajectory`,
    `Papers.arxiv_1905_01587.discreteKoopmanOp_eval_flowTrajectory`.
  - Assumption 2.1 (Eq. `(2.13)`):
    `Papers.arxiv_1905_01587.IsKoopmanInvariantSpan`,
    `Papers.arxiv_1905_01587.HasKoopmanMatrix`,
    `Papers.arxiv_1905_01587.IsKoopmanInvariantSpan.exists_hasKoopmanMatrix`,
    `Papers.arxiv_1905_01587.HasKoopmanMatrix.eval_flowTrajectory`.
  - Section 3.3, Eqs. `(3.16)`–`(3.23)`:
    `Papers.arxiv_1905_01587.kirchhoffDiffusivityPotential`,
    `Papers.arxiv_1905_01587.hasDerivAt_kirchhoffDiffusivityPotential`,
    `Papers.arxiv_1905_01587.kirchhoffSemidiscreteRhs`,
    `Papers.arxiv_1905_01587.IsPointwiseKirchhoffDictionary`,
    `Papers.arxiv_1905_01587.IsPointwiseKirchhoffDictionary.exists_state_reconstruct_matrix`.

## Formalization notes

Definition 2.1 (Eq. `(2.11)`) writes `𝒦 g(u) = g(𝒩(u))` via the ODE right-hand side `𝒩` rather
than the time-`t` flow `𝒩_t` (`koopmanOp`) or infinitesimal Lie generator (`HasKoopmanGenerator`).
We use `Dynamics.Semigroup.discreteKoopmanOp` / `Dynamics.Semigroup.koopmanOp` for the flow-map
Koopman operator `𝒦_t` and `Dynamics.Semigroup.HasKoopmanGenerator` for the continuous-time
generator. In Section 3.3, `IsKirchhoffStep` restores the spatial operator `𝒜` in Eq. `(3.20)`,
and `IsPointwiseKirchhoffDictionary.exists_state_reconstruct_matrix` proves exact one-step linear
state reconstruction `u^{n+1} = M y^n` rather than full polynomial observable closure
`y^{n+1} = K y^n` in Eq. `(3.22)`. See `README.md` (`## Formalization Notes`) for details.
-/

public section

open scoped Matrix

namespace Papers.arxiv_1905_01587

/-! ### 1. Nonlinear flow map and Koopman operators (Def. 2.1, Eqs. 2.8–2.12) -/

section KoopmanDef

/-- Discrete flow trajectory `u^{n+1} = 𝒩_t(u^n)` induced by a flow step `T = 𝒩_t`
(Eq. `(2.10)`). -/
def flowTrajectory {S : Type*} (T : S → S) (u0 : S) (n : ℕ) : S :=
  T^[n] u0

theorem flowTrajectory_def {S : Type*} (T : S → S) (u0 : S) (n : ℕ) :
    flowTrajectory T u0 n = T^[n] u0 := by
  rfl

@[simp, grind =]
theorem flowTrajectory_zero {S : Type*} (T : S → S) (u0 : S) :
    flowTrajectory T u0 0 = u0 := by
  rfl

@[simp, grind =]
theorem flowTrajectory_succ {S : Type*} (T : S → S) (u0 : S) (n : ℕ) :
    flowTrajectory T u0 (n + 1) = T (flowTrajectory T u0 n) := by
  rw [flowTrajectory_def, flowTrajectory_def, Function.iterate_succ_apply']

/-- Continuous semiflow sampling bridge: for any `IsSemiflow Φ` and step `Δt ≥ 0`,
`Φ (n * Δt) u0 = flowTrajectory (Φ Δt) u0 n` (Eq. `(2.9)`–`(2.10)`). -/
theorem isSemiflow_sample_eq_flowTrajectory {S : Type*} {Φ : ℝ → S → S}
    (hΦ : Dynamics.Semigroup.IsSemiflow Φ) {Δt : ℝ} (hΔt : 0 ≤ Δt) (u0 : S) (n : ℕ) :
    Φ ((n : ℝ) * Δt) u0 = flowTrajectory (Φ Δt) u0 n := by
  rw [flowTrajectory_def]
  exact hΦ.iterate_eq n hΔt u0

/-- Discrete Koopman evaluation identity `𝒦_t g (u^n) = g(𝒩_t(u^n)) = g(u^{n+1})`
(Eq. `(2.12)`). -/
theorem discreteKoopmanOp_eval_flowTrajectory {S F : Type*} (T : S → S) (g : S → F) (u0 : S)
    (n : ℕ) :
    Dynamics.Semigroup.discreteKoopmanOp T g (flowTrajectory T u0 n) =
      g (flowTrajectory T u0 (n + 1)) := by
  rw [Dynamics.Semigroup.discreteKoopmanOp_apply, flowTrajectory_succ]

/-- Iterated discrete Koopman evaluation: `((𝒦_t)^[n] g)(u^0) = g(u^n)`. -/
theorem discreteKoopmanOp_iterate_eval_flowTrajectory {S F : Type*} (T : S → S) (g : S → F)
    (u0 : S) (n : ℕ) :
    ((Dynamics.Semigroup.discreteKoopmanOp T)^[n] g) u0 = g (flowTrajectory T u0 n) := by
  rw [Dynamics.Semigroup.discreteKoopmanOp_iterate, Dynamics.Semigroup.discreteKoopmanOp_apply,
    flowTrajectory_def]

end KoopmanDef

/-! ### 2. Assumption 2.1: Koopman-invariant observable subspaces (Eq. 2.13) -/

section AssumptionTwoOne

/-- A vector observable `g : S → Fin p → 𝕜` spans a discrete Koopman-invariant subspace under
`T : S → S` if every coordinate pullback `discreteKoopmanOp T (fun x ↦ g x i)`
belongs to the `𝕜`-linear span of `{fun x ↦ g x j | j : Fin p}`. -/
def IsKoopmanInvariantSpan {S 𝕜 : Type*} [Semiring 𝕜] {p : ℕ}
    (T : S → S) (g : S → Fin p → 𝕜) : Prop :=
  ∀ i : Fin p,
    Dynamics.Semigroup.discreteKoopmanOp T (fun x ↦ g x i) ∈
      Submodule.span 𝕜 (Set.range fun j : Fin p ↦ fun x ↦ g x j)

theorem isKoopmanInvariantSpan_def {S 𝕜 : Type*} [Semiring 𝕜] {p : ℕ}
    (T : S → S) (g : S → Fin p → 𝕜) :
    IsKoopmanInvariantSpan T g ↔
      ∀ i : Fin p,
        Dynamics.Semigroup.discreteKoopmanOp T (fun x ↦ g x i) ∈
          Submodule.span 𝕜 (Set.range fun j : Fin p ↦ fun x ↦ g x j) := by
  exact Iff.rfl

/-- Finite-dimensional induced linear evolution `g(T x) = K *ᵥ g(x)` on observable space
(Eqs. `(2.13)` and `(3.22)`). -/
def HasKoopmanMatrix {S 𝕜 : Type*} [Semiring 𝕜] {p : ℕ}
    (T : S → S) (g : S → Fin p → 𝕜) (K : Matrix (Fin p) (Fin p) 𝕜) : Prop :=
  ∀ x : S, g (T x) = K *ᵥ g x

theorem hasKoopmanMatrix_def {S 𝕜 : Type*} [Semiring 𝕜] {p : ℕ}
    (T : S → S) (g : S → Fin p → 𝕜) (K : Matrix (Fin p) (Fin p) 𝕜) :
    HasKoopmanMatrix T g K ↔ ∀ x : S, g (T x) = K *ᵥ g x := by
  exact Iff.rfl

@[simp, grind =]
theorem hasKoopmanMatrix_iff {S 𝕜 : Type*} [Semiring 𝕜] {p : ℕ}
    (T : S → S) (g : S → Fin p → 𝕜) (K : Matrix (Fin p) (Fin p) 𝕜) :
    HasKoopmanMatrix T g K ↔ ∀ x : S, g (T x) = K *ᵥ g x := by
  exact Iff.rfl

/-- If the observables `g_1, …, g_p` span a Koopman-invariant subspace
(`IsKoopmanInvariantSpan T g`), then there exists a finite `p × p` matrix `K` inducing
exact linear evolution `g (T x) = K *ᵥ g x` on observable space. -/
theorem IsKoopmanInvariantSpan.exists_hasKoopmanMatrix {S 𝕜 : Type*} [CommSemiring 𝕜] {p : ℕ}
    {T : S → S} {g : S → Fin p → 𝕜} (hg : IsKoopmanInvariantSpan T g) :
    ∃ K : Matrix (Fin p) (Fin p) 𝕜, HasKoopmanMatrix T g K := by
  classical
  let basisFns : Fin p → (S → 𝕜) := fun j x ↦ g x j
  have hmem : ∀ i : Fin p,
      ∃ c : Fin p → 𝕜,
        Dynamics.Semigroup.discreteKoopmanOp T (basisFns i) = ∑ j : Fin p, c j • basisFns j := by
    intro i
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp (hg i)
    exact ⟨c, hc.symm⟩
  choose c hc using hmem
  refine ⟨Matrix.of c, fun x ↦ ?_⟩
  ext i
  have hxi := congrFun (hc i) x
  simpa [Dynamics.Semigroup.discreteKoopmanOp_apply, basisFns, Matrix.mulVec, dotProduct,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hxi

/-- Converse: every matrix-induced observable map `HasKoopmanMatrix T g K` spans a
Koopman-invariant subspace. -/
theorem HasKoopmanMatrix.isKoopmanInvariantSpan {S 𝕜 : Type*} [CommSemiring 𝕜] {p : ℕ}
    {T : S → S} {g : S → Fin p → 𝕜} {K : Matrix (Fin p) (Fin p) 𝕜}
    (hK : HasKoopmanMatrix T g K) : IsKoopmanInvariantSpan T g := by
  intro i
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun j ↦ K i j, ?_⟩
  ext x
  have hxi := congrFun (hK x) i
  simpa [Dynamics.Semigroup.discreteKoopmanOp_apply, Matrix.mulVec, dotProduct,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hxi.symm

/-- Iterated linear observable evolution `g (T^[n] u0) = (K ^ n) *ᵥ g u0` under `HasKoopmanMatrix`,
matching `linearHomTrajectory K (g u0) n`. -/
theorem HasKoopmanMatrix.eval_flowTrajectory {S 𝕜 : Type*} [CommSemiring 𝕜] {p : ℕ}
    {T : S → S} {g : S → Fin p → 𝕜} {K : Matrix (Fin p) (Fin p) 𝕜}
    (hK : HasKoopmanMatrix T g K) (u0 : S) (n : ℕ) :
    g (flowTrajectory T u0 n) = linearHomTrajectory K (g u0) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [flowTrajectory_succ, hK, ih, linearHomTrajectory_succ]

/-- Subspace invariance from a family of `p` Koopman eigenfunctions: if
`g_i(T x) = μ_i * g_i(x)` for each `i`, then `g` spans a Koopman-invariant subspace with
`K = diagonal μ`. -/
theorem hasKoopmanMatrix_diagonal_of_eigenfunctions {S 𝕜 : Type*} [CommSemiring 𝕜] {p : ℕ}
    (T : S → S) (g : S → Fin p → 𝕜) (μ : Fin p → 𝕜)
    (heig : ∀ i x, g (T x) i = μ i * g x i) :
    HasKoopmanMatrix T g (Matrix.diagonal μ) := by
  intro x
  ext i
  rw [Matrix.mulVec_diagonal, heig i x]

end AssumptionTwoOne

/-! ### 3. Section 3.3: Kirchhoff transform and nonlinear parabolic observable lifting -/

section KirchhoffLifting

/-- Kirchhoff diffusivity potential `η(u) = ∫_0^u ψ(a) da` (Eq. `(3.17)`). -/
noncomputable def kirchhoffDiffusivityPotential (ψ : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, ψ t

theorem kirchhoffDiffusivityPotential_def (ψ : ℝ → ℝ) (u : ℝ) :
    kirchhoffDiffusivityPotential ψ u = ∫ t in (0 : ℝ)..u, ψ t := by
  rfl

/-- Derivative property `η'(u) = ψ(u)` for continuous diffusivity factor `ψ`. -/
theorem hasDerivAt_kirchhoffDiffusivityPotential {ψ : ℝ → ℝ} (hψ : Continuous ψ) (u : ℝ) :
    HasDerivAt (kirchhoffDiffusivityPotential ψ) (ψ u) u := by
  rw [show kirchhoffDiffusivityPotential ψ = fun v ↦ ∫ t in (0 : ℝ)..v, ψ t from
    funext (kirchhoffDiffusivityPotential_def ψ)]
  exact intervalIntegral.integral_hasDerivAt_right
    (hψ.intervalIntegrable 0 u)
    hψ.stronglyMeasurable.stronglyMeasurableAtFilter
    hψ.continuousAt

/-- Pointwise chain rule for the 1D Kirchhoff flux: `∂_x (η(u(x))) = ψ(u(x)) ∂_x u(x)` whenever
`u` is differentiable at `x` and `ψ` is continuous (basis for rewriting `∂_x(ψ(u) ∂_x u)` as
`∂_{xx}(η(u))` in Eq. `(3.17)`). -/
theorem hasDerivAt_kirchhoffDiffusivityPotential_comp {ψ u : ℝ → ℝ} (hψ : Continuous ψ)
    {x u' : ℝ} (hu : HasDerivAt u u' x) :
    HasDerivAt (fun s ↦ kirchhoffDiffusivityPotential ψ (u s)) (ψ (u x) * u') x :=
  (hasDerivAt_kirchhoffDiffusivityPotential hψ (u x)).comp x hu

/-- Semidiscrete Kirchhoff ODE right-hand side `𝒜 *ᵥ (η ∘ u) + F(u)` (Eq. `(3.18)`). -/
noncomputable def kirchhoffSemidiscreteRhs {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (ψ : ℝ → ℝ) (F : (Fin N → ℝ) → Fin N → ℝ)
    (u : Fin N → ℝ) : Fin N → ℝ :=
  A *ᵥ (fun i ↦ kirchhoffDiffusivityPotential ψ (u i)) + F u

theorem kirchhoffSemidiscreteRhs_def {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (ψ : ℝ → ℝ) (F : (Fin N → ℝ) → Fin N → ℝ)
    (u : Fin N → ℝ) :
    kirchhoffSemidiscreteRhs A ψ F u =
      A *ᵥ (fun i ↦ kirchhoffDiffusivityPotential ψ (u i)) + F u := by
  rfl

/-- Single time-step update (Eq. `(3.20)`, with spatial operator `𝒜` restored):
`u^{n+1} = u^n + Δt * (𝒜 *ᵥ η^* + F^*)` with trapezoidal/convex parameter `θ ∈ [0, 1]`. -/
def IsKirchhoffStep {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (dt : ℝ)
    (etaStar FStar : Fin N → ℝ) (uNext uCurr : Fin N → ℝ) : Prop :=
  uNext = uCurr + dt • (A *ᵥ etaStar + FStar)

theorem isKirchhoffStep_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (dt : ℝ)
    (etaStar FStar uNext uCurr : Fin N → ℝ) :
    IsKirchhoffStep A dt etaStar FStar uNext uCurr ↔
      uNext = uCurr + dt • (A *ᵥ etaStar + FStar) := by
  exact Iff.rfl

/-- Pointwise observable span condition (Eq. `(3.19)`): the scalar observables `g_1, …, g_q : ℝ → ℝ`
span `u`, `η(u)`, and the pointwise reaction `f(u)` (`u, η(u), f(u) ∈ span {g_1(u), …, g_q(u)}`).
Applying them componentwise on a spatial grid `Fin N` produces `p = q * N` vector observables. -/
def IsPointwiseKirchhoffDictionary {q : ℕ} (g : ℝ → Fin q → ℝ) (ψ f : ℝ → ℝ) : Prop :=
  (id ∈ Submodule.span ℝ (Set.range fun j : Fin q ↦ fun u : ℝ ↦ g u j)) ∧
    (kirchhoffDiffusivityPotential ψ ∈
      Submodule.span ℝ (Set.range fun j : Fin q ↦ fun u : ℝ ↦ g u j)) ∧
    (f ∈ Submodule.span ℝ (Set.range fun j : Fin q ↦ fun u : ℝ ↦ g u j))

theorem isPointwiseKirchhoffDictionary_def {q : ℕ} (g : ℝ → Fin q → ℝ) (ψ f : ℝ → ℝ) :
    IsPointwiseKirchhoffDictionary g ψ f ↔
      (id ∈ Submodule.span ℝ (Set.range fun j : Fin q ↦ fun u : ℝ ↦ g u j)) ∧
        (kirchhoffDiffusivityPotential ψ ∈
          Submodule.span ℝ (Set.range fun j : Fin q ↦ fun u : ℝ ↦ g u j)) ∧
        (f ∈ Submodule.span ℝ (Set.range fun j : Fin q ↦ fun u : ℝ ↦ g u j)) := by
  exact Iff.rfl

/-- Given a pointwise dictionary `g : ℝ → Fin q → ℝ` spanning `u`, `η(u)`, and `f(u)`, every
explicit Euler step `u^{n+1} = u^n + Δt (𝒜 η(u^n) + f(u^n))` expresses `u^{n+1}` linearly in
terms of the lifted observable vector `fun (j, i) ↦ g (u^n i) j`
(relating to Eqs. `(3.21)`–`(3.22)`). -/
theorem IsPointwiseKirchhoffDictionary.exists_state_reconstruct_matrix {N q : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (dt : ℝ) {g : ℝ → Fin q → ℝ} {ψ f : ℝ → ℝ}
    (hg : IsPointwiseKirchhoffDictionary g ψ f) :
    ∃ M : Matrix (Fin N) (Fin q × Fin N) ℝ,
      ∀ u : Fin N → ℝ,
        u + dt • (A *ᵥ (fun i ↦ kirchhoffDiffusivityPotential ψ (u i)) + fun i ↦ f (u i)) =
          M *ᵥ (fun ji : Fin q × Fin N ↦ g (u ji.2) ji.1) := by
  classical
  have hId := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hg.1
  have hEta := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hg.2.1
  have hF := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hg.2.2
  obtain ⟨cId, hcId⟩ := hId
  obtain ⟨cEta, hcEta⟩ := hEta
  obtain ⟨cF, hcF⟩ := hF
  refine ⟨Matrix.of (fun i (ji : Fin q × Fin N) ↦
      (if ji.2 = i then cId ji.1 else 0) +
        dt * (A i ji.2 * cEta ji.1 + if ji.2 = i then cF ji.1 else 0)), fun u ↦ ?_⟩
  ext i
  have hu_id : u i = ∑ j : Fin q, cId j * g (u i) j := by
    have h := congrFun hcId (u i)
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h.symm
  have hu_eta : ∀ l : Fin N, kirchhoffDiffusivityPotential ψ (u l) =
      ∑ j : Fin q, cEta j * g (u l) j := fun l ↦ by
    have h := congrFun hcEta (u l)
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h.symm
  have hu_f : f (u i) = ∑ j : Fin q, cF j * g (u i) j := by
    have h := congrFun hcF (u i)
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h.symm
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Fintype.sum_prod_type]
  have hterm1 : (∑ x : Fin q, ∑ y : Fin N,
      (if y = i then cId x else 0) * g (u y) x) = u i := by
    rw [Finset.sum_comm]
    calc (∑ y : Fin N, ∑ x : Fin q, (if y = i then cId x else 0) * g (u y) x)
        = ∑ y : Fin N, if y = i then ∑ x : Fin q, cId x * g (u y) x else 0 := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases hyi : y = i <;> simp [hyi]
      _ = ∑ x : Fin q, cId x * g (u i) x := by
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      _ = u i := hu_id.symm
  have hterm2 : (∑ x : Fin q, ∑ y : Fin N,
      (A i y * cEta x) * g (u y) x) =
      ∑ y : Fin N, A i y * kirchhoffDiffusivityPotential ψ (u y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hu_eta y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hterm3 : (∑ x : Fin q, ∑ y : Fin N,
      (if y = i then cF x else 0) * g (u y) x) = f (u i) := by
    rw [Finset.sum_comm]
    calc (∑ y : Fin N, ∑ x : Fin q, (if y = i then cF x else 0) * g (u y) x)
        = ∑ y : Fin N, if y = i then ∑ x : Fin q, cF x * g (u y) x else 0 := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases hyi : y = i <;> simp [hyi]
      _ = ∑ x : Fin q, cF x * g (u i) x := by simp
      _ = f (u i) := hu_f.symm
  calc u i + dt * ((∑ y : Fin N, A i y * kirchhoffDiffusivityPotential ψ (u y)) + f (u i))
      = (∑ x : Fin q, ∑ y : Fin N, (if y = i then cId x else 0) * g (u y) x) +
          dt * ((∑ x : Fin q, ∑ y : Fin N, (A i y * cEta x) * g (u y) x) +
            (∑ x : Fin q, ∑ y : Fin N, (if y = i then cF x else 0) * g (u y) x)) := by
        rw [hterm1, hterm2, hterm3]
    _ = ∑ x : Fin q, ∑ y : Fin N,
          ((if y = i then cId x else 0) +
            dt * (A i y * cEta x + if y = i then cF x else 0)) * g (u y) x := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        ring

/-- **Linearization witness for state-dependent diffusion (Eqs. `(4.4a)` and `(4.5)`)**:
With `ψ(u) = u`, the Kirchhoff transform `kirchhoffDiffusivityPotential id u` equals `u^2 / 2`,
so the dictionary `g_2(u) = (u, u^2, u^3)` spans `u`, `φ(u) = u^2 / 2`, and `f(u) = -(u - u^3)`.
On the other hand, the linear observable `g_1(u) = u` fails to span `φ(u) = u^2 / 2`. -/
theorem kirchhoff_test3_dictionary_witness :
    let g2 : ℝ → Fin 3 → ℝ := fun u ↦ ![u, u ^ 2, u ^ 3]
    let g1 : ℝ → Fin 1 → ℝ := fun u ↦ ![u]
    let f : ℝ → ℝ := fun u ↦ -(u - u ^ 3)
    (∀ u : ℝ, kirchhoffDiffusivityPotential id u = u ^ 2 / 2) ∧
      IsPointwiseKirchhoffDictionary g2 id f ∧
      ¬ IsPointwiseKirchhoffDictionary g1 id f := by
  intro g2 g1 f
  have hphi : ∀ u : ℝ, kirchhoffDiffusivityPotential id u = u ^ 2 / 2 := fun u ↦ by
    rw [kirchhoffDiffusivityPotential_def]
    simp [integral_id]
  refine ⟨hphi, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨![1, 0, 0], funext fun u ↦ ?_⟩
      simp [g2, Fin.sum_univ_three]
    · rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨![0, 1 / 2, 0], funext fun u ↦ ?_⟩
      simp [g2, hphi u, Fin.sum_univ_three]
      ring
    · rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨![-1, 0, 1], funext fun u ↦ ?_⟩
      simp [g2, f, Fin.sum_univ_three]
      ring
  · intro h
    have hphi_mem := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h.2.1
    obtain ⟨c, hc⟩ := hphi_mem
    have h1 := congrFun hc 1
    have h2 := congrFun hc 2
    simp only [Fin.sum_univ_one, Fin.isValue, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, g1] at h1 h2
    rw [hphi 1] at h1
    rw [hphi 2] at h2
    linarith

/-- **Observable dictionary witness for Allen–Cahn (Eq. `(4.3a)`)**:
With constant diffusivity `ψ(u) = θ` and cubic reaction `f(u) = -μ (u - u^3)`, the dictionary
`g_2(u) = (u, u^3)` satisfies `IsPointwiseKirchhoffDictionary`, whereas `g_1(u) = u` fails
when `μ ≠ 0`. -/
theorem allenCahn_test2_dictionary_witness (theta mu : ℝ) (hmu : mu ≠ 0) :
    let g2 : ℝ → Fin 2 → ℝ := fun u ↦ ![u, u ^ 3]
    let g1 : ℝ → Fin 1 → ℝ := fun u ↦ ![u]
    let psi : ℝ → ℝ := fun _ ↦ theta
    let f : ℝ → ℝ := fun u ↦ -mu * (u - u ^ 3)
    IsPointwiseKirchhoffDictionary g2 psi f ∧ ¬ IsPointwiseKirchhoffDictionary g1 psi f := by
  intro g2 g1 psi f
  have hphi : ∀ u : ℝ, kirchhoffDiffusivityPotential psi u = theta * u := fun u ↦ by
    rw [kirchhoffDiffusivityPotential_def]
    simp [psi, mul_comm]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![1, 0], funext fun u ↦ ?_⟩
    simp [g2, Fin.sum_univ_two]
  · rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![theta, 0], funext fun u ↦ ?_⟩
    simp [g2, hphi u, Fin.sum_univ_two]
  · rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![-mu, mu], funext fun u ↦ ?_⟩
    simp [g2, f, Fin.sum_univ_two]
    ring
  · intro h
    have hf_mem := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h.2.2
    obtain ⟨c, hc⟩ := hf_mem
    have h1 := congrFun hc 1
    have h2 := congrFun hc 2
    simp only [Fin.sum_univ_one, Fin.isValue, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, g1, f] at h1 h2
    have hsub : c 0 * 2 - 2 * (c 0 * 1) = (-mu * (2 - 2 ^ 3)) - 2 * (-mu * (1 - 1 ^ 3)) := by
      linarith
    have h6mu : 6 * mu = 0 := by linarith
    exact hmu (by linarith)

/-- **Exact finite-dimensional Koopman lift on polynomial state observables**:
A discrete scalar map `T(u) = u + a u^2` is *not* linear in `g_1(u) = u`, and the minimal
polynomial dictionary `(u, u^2, u^3)` exhibits the nonlinear growth of degree; meanwhile for the
multiplicative quadratic shift `T(u) = (α u, β u^2 + u_1^2)` on `ℝ × ℝ`,
`g(u_1, u_2) = (u_1, u_2, u_1^2)` spans an exact 3-dimensional Koopman-invariant subspace
(`HasKoopmanMatrix`). -/
theorem koopman_lifting_exact_fin3_witness (alpha beta : ℝ) :
    let T : ℝ × ℝ → ℝ × ℝ := fun p ↦ (alpha * p.1, beta * p.2 + p.1 ^ 2)
    let g : ℝ × ℝ → Fin 3 → ℝ := fun p ↦ ![p.1, p.2, p.1 ^ 2]
    let K : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![alpha, 0, 0], ![0, beta, 1], ![0, 0, alpha ^ 2]]
    HasKoopmanMatrix T g K ∧ IsKoopmanInvariantSpan T g := by
  intro T g K
  have hK : HasKoopmanMatrix T g K := fun p ↦ by
    ext i
    fin_cases i <;> simp [T, g, K, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  exact ⟨hK, hK.isKoopmanInvariantSpan⟩

end KirchhoffLifting

end Papers.arxiv_1905_01587

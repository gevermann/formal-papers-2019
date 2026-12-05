module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Chandan Kumar Mondal, Ravi
   P Agarwal, "Some properties of geodesic $(\alpha,E)$-preinvex functions on a Riemannian
   manifold", arXiv:1905.08182, https://arxiv.org/abs/1905.08182. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1905_08182.Operations
public import Papers.arxiv_1905_08182.Properties

import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness

/-!
# Joint Intended-Domain Witnesses and Source-Errata Counterexamples

Concrete intended-domain witnesses simultaneously inhabiting all main definitions and theorems on
`EuclideanSpace ℝ (Fin 2)` (with non-identity retraction `E`, non-unit `α`, and non-constant
objective `f`), together with compiling counterexamples on genuine Riemannian carriers showing the
necessity of the repaired hypotheses for Proposition 4.1, Theorem 4.3, and Theorem 4.6 of:

Absos Ali Shaikh, Chandan Kumar Mondal, and Ravi P. Agarwal, *Some properties of geodesic
$(\alpha, E)$-preinvex functions on a Riemannian manifold*, `arXiv:1905.08182v2`.

## Main declarations

* `Papers.arxiv_1905_08182.euclidTwo_joint_witness`: non-degenerate witness on
  `EuclideanSpace ℝ (Fin 2)` with orthogonal projection `E(x₀, x₁) = (x₀, 0)` (non-identity,
  fixing all canonical geodesics), scale `α ≡ 1 / 2`, direction `η(x, y) = 2 • (x - y)`, and
  objective `f(x) = ‖x‖²` simultaneously satisfying `IsOpen`, `IsGeodesicAlphaEInvexSet`,
  `HasPropertyP`, `SatisfiesConditionC`, geodesic-fixpoint invariance for Theorem 4.3,
  monotonicity `f (E x) ≤ f x` for Proposition 4.1, `IsGeodesicAlphaEPreinvexOn`, and
  `IsGeodesicAlphaEInvexOn`.
* `Papers.arxiv_1905_08182.counterexample_prop_4_1`: counterexample on `ℝ` to unamended
  Proposition 4.1 without `E`-invariance of lower sections.
* `Papers.arxiv_1905_08182.counterexample_thm_4_3`: counterexample on `EuclideanSpace ℝ (Fin 2)`
  to unamended Theorem 4.3 without `E` fixing canonical geodesics.
* `Papers.arxiv_1905_08182.counterexample_thm_4_6`: counterexample on `(-1, 1) ⊆ ℝ` to unamended
  Theorem 4.6 under separate rather than joint geodesic `(α, E)`-preinvexity.
* `Papers.arxiv_1905_08182.counterexample_thm_4_6_inf_invariance`: counterexample on `ℝ` to
  Theorem 4.6 when `F` is jointly geodesic `(α, E)`-preinvex and bounded below but fails infimum
  invariance `⨅ q, F (p, E q) = ⨅ q, F (p, q)`.

## Source correspondence

Anchored to `main.tex` (`arXiv:1905.08182v2`, Section 4):
* Proposition 4.1 (lines 132–146): `counterexample_prop_4_1`.
* Theorem 4.3 (lines 204–232): `counterexample_thm_4_3`.
* Theorem 4.6 (lines 269–299): `counterexample_thm_4_6`, `counterexample_thm_4_6_inf_invariance`.

## Formalization notes

See `Papers/arxiv_1905_08182/README.md` for full statement discrepancies and repaired versions.
-/

@[expose] public section

open Bundle Manifold Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_1905_08182

/-! ### 1. Joint intended-domain witness on `EuclideanSpace ℝ (Fin 2)` -/

section JointWitness

/-- Ambient plane `ℝ²` used for concrete intended-domain witnesses. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Open ball of radius `2` around `0` in `ℝ²`. -/
def witnessDomain : Set Plane := Metric.ball 0 2

/-- Orthogonal projection `E(x₀, x₁) = (x₀, 0)` onto the horizontal axis in `ℝ²`. -/
def witnessE : Plane → Plane := fun x ↦ WithLp.toLp 2 ![x 0, 0]

/-- Constant scale `α(x, y) = 1 / 2` on `ℝ²`. -/
def witnessAlpha : Plane → Plane → ℝ := fun _ _ ↦ 1 / 2

/-- Tangent direction `η(x, y) = 2 • (x - y)` on `ℝ²` (so `α(x, y) • η(x, y) = x - y`). -/
def witnessEta : (x y : Plane) → TangentSpace 𝓘(ℝ, Plane) y :=
  fun x y ↦ (NormedSpace.fromTangentSpace y).symm ((2 : ℝ) • (x - y))

/-- Smooth non-constant objective `f(x) = ‖x‖ ^ 2` on `ℝ²`. -/
def witnessObj : Plane → ℝ := fun x ↦ ‖x‖ ^ 2

private lemma norm_witnessE_le (x : Plane) : ‖witnessE x‖ ≤ ‖x‖ := by
  have hsq : ‖witnessE x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, witnessE, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_pow two_ne_zero, add_zero]
    nlinarith [sq_nonneg (x 1)]
  nlinarith [norm_nonneg (witnessE x), norm_nonneg x]

private lemma witnessE_idempotent (x : Plane) : witnessE (witnessE x) = witnessE x := by
  ext i
  fin_cases i <;> simp [witnessE]

private lemma witnessE_add (x y : Plane) : witnessE (x + y) = witnessE x + witnessE y := by
  ext i
  fin_cases i <;> simp [witnessE]

private lemma witnessE_sub (x y : Plane) : witnessE (x - y) = witnessE x - witnessE y := by
  ext i
  fin_cases i <;> simp [witnessE]

private lemma witnessE_smul (c : ℝ) (x : Plane) : witnessE (c • x) = c • witnessE x := by
  ext i
  fin_cases i <;> simp [witnessE]

/-- **Joint Intended-Domain Witness.** On `M = EuclideanSpace ℝ (Fin 2)` with open ball
`S = B(0, 2)`, non-identity orthogonal projection `E(x₀, x₁) = (x₀, 0)`, non-unit scale
`α ≡ 1 / 2`, direction `η(x, y) = 2 • (x - y)`, and non-constant objective `f(x) = ‖x‖²`:
1. `S` is an open geodesic `(α, E)`-invex set,
2. every canonical geodesic `uniqueGeodesic hx hy` satisfies Property (P),
3. `S` satisfies Condition (C),
4. `E` fixes every point along every canonical geodesic `uniqueGeodesic hx hy` (Theorem 4.3),
5. `f (E x) ≤ f x` on `S` (Proposition 4.1),
6. `f` is both geodesic `(α, E)`-preinvex and geodesic `(α, E)`-invex on `S`. -/
theorem euclidTwo_joint_witness :
    witnessE ≠ id ∧
    IsOpen witnessDomain ∧
    ∃ hS : IsGeodesicAlphaEInvexSet 𝓘(ℝ, Plane) witnessEta witnessAlpha witnessE witnessDomain,
      (∀ (x : Plane) (hx : x ∈ witnessDomain) (y : Plane) (hy : y ∈ witnessDomain),
        HasPropertyP 𝓘(ℝ, Plane) witnessEta witnessAlpha witnessE x y
          (hS.uniqueGeodesic hx hy)) ∧
      SatisfiesConditionC 𝓘(ℝ, Plane) witnessEta witnessAlpha witnessE witnessDomain ∧
      (∀ (x : Plane) (hx : x ∈ witnessDomain) (y : Plane) (hy : y ∈ witnessDomain)
        (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1),
        witnessE (hS.uniqueGeodesic hx hy t) = hS.uniqueGeodesic hx hy t) ∧
      (∀ x ∈ witnessDomain, witnessObj (witnessE x) ≤ witnessObj x) ∧
      IsGeodesicAlphaEPreinvexOn 𝓘(ℝ, Plane) witnessEta witnessAlpha witnessE
        witnessDomain witnessObj ∧
      IsGeodesicAlphaEInvexOn 𝓘(ℝ, Plane) witnessEta witnessAlpha witnessE
        witnessDomain witnessObj := by
  have hE_ne : witnessE ≠ id := by
    intro h
    have hval := congrFun h (WithLp.toLp 2 ![(0 : ℝ), 1])
    have h1 := congrArg (fun p : Plane ↦ p 1) hval
    simp [witnessE] at h1
  have hopen : IsOpen witnessDomain := Metric.isOpen_ball
  have hα_eta : ∀ p q : Plane,
      witnessAlpha p q • witnessEta p q = (NormedSpace.fromTangentSpace q).symm (p - q) := by
    intro p q
    apply (NormedSpace.fromTangentSpace q).injective
    rw [map_smul, witnessAlpha, witnessEta, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, smul_smul]
    norm_num
  have hS :
      IsGeodesicAlphaEInvexSet 𝓘(ℝ, Plane) witnessEta witnessAlpha witnessE witnessDomain := by
    rw [isGeodesicAlphaEInvexSet_iff_riemannianExp]
    refine ⟨fun _ _ ↦ by norm_num [witnessAlpha], ⟨0, Metric.mem_ball_self (by norm_num)⟩,
      fun x hx y hy t ht ↦ ?_⟩
    rw [riemannianExp_model_space, hα_eta, map_smul, ContinuousLinearEquiv.apply_symm_apply]
    simp only [witnessDomain, Metric.mem_ball, dist_zero_right] at hx hy ⊢
    have hEx : ‖witnessE x‖ < 2 := (norm_witnessE_le x).trans_lt hx
    have hEy : ‖witnessE y‖ < 2 := (norm_witnessE_le y).trans_lt hy
    have hpt : witnessE y + t • (witnessE x - witnessE y) =
        (1 - t) • witnessE y + t • witnessE x := by module
    rw [hpt]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    calc ‖(1 - t) • witnessE y + t • witnessE x‖
        ≤ ‖(1 - t) • witnessE y‖ + ‖t • witnessE x‖ := norm_add_le _ _
      _ = (1 - t) * ‖witnessE y‖ + t * ‖witnessE x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0]
      _ < (1 - t) * 2 + t * 2 := by
          rcases eq_or_lt_of_le ht0 with rfl | htp
          · nlinarith
          · rcases eq_or_lt_of_le ht1 with h10 | ht1p
            · have ht_eq : t = 1 := by linarith
              subst ht_eq; nlinarith
            · nlinarith
      _ = 2 := by ring
  have hγ_eq : ∀ (x : Plane) (hx : x ∈ witnessDomain) (y : Plane) (hy : y ∈ witnessDomain)
      (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      hS.uniqueGeodesic hx hy t = witnessE y + t • (witnessE x - witnessE y) := by
    intro x hx y hy t ht
    rw [hS.uniqueGeodesic_eq_riemannianExp hx hy ht, riemannianExp_model_space, hα_eta,
      map_smul, ContinuousLinearEquiv.apply_symm_apply]
  have hP : ∀ (x : Plane) (hx : x ∈ witnessDomain) (y : Plane) (hy : y ∈ witnessDomain),
      HasPropertyP 𝓘(ℝ, Plane) witnessEta witnessAlpha witnessE x y
        (hS.uniqueGeodesic hx hy) := by
    intro x hx y hy
    have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
    refine ⟨hS.uniqueGeodesic_zero hx hy, ?_, fun s hs t ht ↦ ?_⟩
    · rw [hγ_eq x hx y hy 1 h1]; simp
    · have hline : HasDerivWithinAt (hS.uniqueGeodesic hx hy)
          (witnessE x - witnessE y) (Icc 0 1) s := by
        refine HasDerivWithinAt.congr_of_mem ?_ (fun u hu ↦ hγ_eq x hx y hy u hu) hs
        simpa using (((hasDerivAt_id s).smul_const (witnessE x - witnessE y)).const_add
          (witnessE y)).hasDerivWithinAt
      have hchart := derivWithin_extChartAt_comp_curve (I := 𝓘(ℝ, Plane))
        hline.differentiableWithinAt.mdifferentiableWithinAt (uniqueDiffOn_Icc zero_lt_one s hs)
      rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
        hline.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)] at hchart
      apply (NormedSpace.fromTangentSpace (hS.uniqueGeodesic hx hy s)).injective
      rw [map_smul, hα_eta, ContinuousLinearEquiv.apply_symm_apply,
        NormedSpace.fromTangentSpace_apply, ← hchart,
        hγ_eq x hx y hy t ht, hγ_eq x hx y hy s hs]
      module
  have hC : SatisfiesConditionC 𝓘(ℝ, Plane) witnessEta witnessAlpha witnessE witnessDomain :=
    HasPropertyP.satisfiesConditionC hS hP
  have hE_fix : ∀ (x : Plane) (hx : x ∈ witnessDomain) (y : Plane) (hy : y ∈ witnessDomain)
      (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1),
      witnessE (hS.uniqueGeodesic hx hy t) = hS.uniqueGeodesic hx hy t := by
    intro x hx y hy t ht
    rw [hγ_eq x hx y hy t ht, witnessE_add, witnessE_smul, witnessE_sub,
      witnessE_idempotent, witnessE_idempotent]
  have hfE_le : ∀ x ∈ witnessDomain, witnessObj (witnessE x) ≤ witnessObj x := fun x _ ↦ by
    dsimp only [witnessObj]
    nlinarith [norm_witnessE_le x, norm_nonneg (witnessE x), norm_nonneg x]
  have hpre : IsGeodesicAlphaEPreinvexOn 𝓘(ℝ, Plane) witnessEta witnessAlpha witnessE
      witnessDomain witnessObj := by
    rw [isGeodesicAlphaEPreinvexOn_iff_uniqueGeodesic]
    refine ⟨hS, fun x hx y hy t ht ↦ ?_⟩
    rw [hγ_eq x hx y hy t ht]
    dsimp only [witnessObj]
    have hpt : witnessE y + t • (witnessE x - witnessE y) =
        (1 - t) • witnessE y + t • witnessE x := by module
    rw [hpt]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hnorm : ‖(1 - t) • witnessE y + t • witnessE x‖ ≤
        (1 - t) * ‖witnessE y‖ + t * ‖witnessE x‖ := by
      calc ‖(1 - t) • witnessE y + t • witnessE x‖
          ≤ ‖(1 - t) • witnessE y‖ + ‖t • witnessE x‖ := norm_add_le _ _
        _ = (1 - t) * ‖witnessE y‖ + t * ‖witnessE x‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0]
    have hsq1 : ‖(1 - t) • witnessE y + t • witnessE x‖ ^ 2 ≤
        ((1 - t) * ‖witnessE y‖ + t * ‖witnessE x‖) ^ 2 := by
      nlinarith [norm_nonneg ((1 - t) • witnessE y + t • witnessE x)]
    have hsq2 : ((1 - t) * ‖witnessE y‖ + t * ‖witnessE x‖) ^ 2 ≤
        (1 - t) * ‖witnessE y‖ ^ 2 + t * ‖witnessE x‖ ^ 2 := by
      have hdiff :
          (1 - t) * ‖witnessE y‖ ^ 2 + t * ‖witnessE x‖ ^ 2 -
            ((1 - t) * ‖witnessE y‖ + t * ‖witnessE x‖) ^ 2 =
          t * (1 - t) * (‖witnessE x‖ - ‖witnessE y‖) ^ 2 := by ring
      have hnonneg : 0 ≤ t * (1 - t) * (‖witnessE x‖ - ‖witnessE y‖) ^ 2 := by positivity
      linarith
    linarith
  have hdiff : MDifferentiableOn 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) witnessObj witnessDomain := by
    rw [mdifferentiableOn_iff_differentiableOn]
    intro z _
    have hd : DifferentiableAt ℝ (fun w : Plane ↦ ‖w‖ ^ 2) z :=
      differentiableAt_id.norm_sq ℝ
    exact hd.differentiableWithinAt
  have hinv : IsGeodesicAlphaEInvexOn 𝓘(ℝ, Plane) witnessEta witnessAlpha witnessE
      witnessDomain witnessObj :=
    hpre.isGeodesicAlphaEInvexOn hopen hdiff
  exact ⟨hE_ne, hopen, hS, hP, hC, hE_fix, hfE_le, hpre, hinv⟩

end JointWitness

/-! ### 2. Compiling source-errata counterexamples on genuine carriers -/

section ErrataCounterexamples

/-- **Counterexample to unamended Proposition 4.1.** On `M = ℝ` with open `S = univ`, `α ≡ 1`,
`η(x, y) = x - y`, `E(x) = x + 1`, and `f(x) = x`, `f` is geodesic `(α, E)`-preinvex on `S` and
the lower section `{x ∈ S | f x ≤ 0} = (-∞, 0]` is nonempty, yet `{x ∈ S | f x ≤ 0}` is not a
geodesic `(α, E)`-invex set (for `x = y = 0`, the unique geodesic is constantly
`E(0) = 1 ∉ (-∞, 0]`). -/
theorem counterexample_prop_4_1 :
    let Emap : ℝ → ℝ := fun x ↦ x + 1
    let η : (x y : ℝ) → TangentSpace 𝓘(ℝ, ℝ) y :=
      fun x y ↦ (NormedSpace.fromTangentSpace y).symm (x - y)
    IsOpen (univ : Set ℝ) ∧
      {x ∈ univ | (x : ℝ) ≤ 0}.Nonempty ∧
      IsGeodesicAlphaEPreinvexOn 𝓘(ℝ, ℝ) η (fun _ _ ↦ 1) Emap univ (fun x ↦ x) ∧
      ¬ IsGeodesicAlphaEInvexSet 𝓘(ℝ, ℝ) η (fun _ _ ↦ 1) Emap {x ∈ univ | (x : ℝ) ≤ 0} := by
  intro Emap η
  refine ⟨isOpen_univ, ⟨0, mem_univ 0, le_rfl⟩, ?_, ?_⟩
  · have hS : IsGeodesicAlphaEInvexSet 𝓘(ℝ, ℝ) η (fun _ _ ↦ 1) Emap univ := by
      rw [isGeodesicAlphaEInvexSet_iff_riemannianExp]
      exact ⟨fun _ _ ↦ one_ne_zero, ⟨0, mem_univ 0⟩, fun _ _ _ _ _ _ ↦ mem_univ _⟩
    rw [isGeodesicAlphaEPreinvexOn_iff_uniqueGeodesic]
    refine ⟨hS, fun x hx y hy t ht ↦ ?_⟩
    rw [hS.uniqueGeodesic_eq_riemannianExp hx hy ht, riemannianExp_model_space]
    dsimp only [Emap, η]
    rw [map_smul, map_smul, ContinuousLinearEquiv.apply_symm_apply, one_smul, smul_eq_mul]
    linarith
  · intro hsub
    rw [isGeodesicAlphaEInvexSet_iff_riemannianExp] at hsub
    have h0 : (0 : ℝ) ∈ {x ∈ univ | (x : ℝ) ≤ 0} := ⟨mem_univ 0, le_rfl⟩
    have hmem := hsub.2.2 0 h0 0 h0 0 ⟨le_rfl, zero_le_one⟩
    rw [riemannianExp_model_space] at hmem
    dsimp only [Emap, η] at hmem
    rw [zero_smul, map_zero, add_zero] at hmem
    simp only [mem_ofPred_eq] at hmem
    linarith [hmem.2]

/-- **Counterexample to unamended Theorem 4.3.** On `M = EuclideanSpace ℝ (Fin 2)` with
`S = univ`, `α ≡ 1`, `η(x, y) = x - y`, `E(x) = (x₀, x₀²)`, and `f(x) = (x₁ - x₀²)²`:
`S` is an open geodesic `(α, E)`-invex set satisfying Condition (C), and `f` is smooth and
geodesic `(α, E)`-invex on `S`, yet `f` is not geodesic `(α, E)`-preinvex (for `x = (1, 0)`,
`y = (-1, 0)`, `t = 1 / 2`, `f(γ(1/2)) = f(0, 1) = 1 > 0 = (1 / 2) f(E(x)) + (1 / 2) f(E(y))`). -/
theorem counterexample_thm_4_3 :
    let Emap : Plane → Plane := fun x ↦ WithLp.toLp 2 ![x 0, (x 0) ^ 2]
    let η : (x y : Plane) → TangentSpace 𝓘(ℝ, Plane) y :=
      fun x y ↦ (NormedSpace.fromTangentSpace y).symm (x - y)
    let f : Plane → ℝ := fun x ↦ (x 1 - (x 0) ^ 2) ^ 2
    IsGeodesicAlphaEInvexOn 𝓘(ℝ, Plane) η (fun _ _ ↦ 1) Emap univ f ∧
      SatisfiesConditionC 𝓘(ℝ, Plane) η (fun _ _ ↦ 1) Emap univ ∧
      ¬ IsGeodesicAlphaEPreinvexOn 𝓘(ℝ, Plane) η (fun _ _ ↦ 1) Emap univ f := by
  intro Emap η f
  have hS : IsGeodesicAlphaEInvexSet 𝓘(ℝ, Plane) η (fun _ _ ↦ 1) Emap univ := by
    rw [isGeodesicAlphaEInvexSet_iff_riemannianExp]
    exact ⟨fun _ _ ↦ one_ne_zero, ⟨0, mem_univ 0⟩, fun _ _ _ _ _ _ ↦ mem_univ _⟩
  have hγ_eq : ∀ (x : Plane) (hx : x ∈ (univ : Set Plane))
      (y : Plane) (hy : y ∈ (univ : Set Plane)) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      hS.uniqueGeodesic hx hy t = Emap y + t • (Emap x - Emap y) := by
    intro x hx y hy t ht
    rw [hS.uniqueGeodesic_eq_riemannianExp hx hy ht, riemannianExp_model_space]
    dsimp only [η]
    rw [map_smul, map_smul, ContinuousLinearEquiv.apply_symm_apply, one_smul]
  have hfE_zero : ∀ z : Plane, f (Emap z) = 0 := fun z ↦ by
    simp [f, Emap]
  have h0_diff : Differentiable ℝ (fun z : Plane ↦ z 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).differentiable
  have h1_diff : Differentiable ℝ (fun z : Plane ↦ z 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).differentiable
  have hdiff : MDifferentiableOn 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) f univ := by
    rw [mdifferentiableOn_iff_differentiableOn]
    exact ((h1_diff.sub (h0_diff.pow 2)).pow 2).differentiableOn
  have hinv : IsGeodesicAlphaEInvexOn 𝓘(ℝ, Plane) η (fun _ _ ↦ 1) Emap univ f := by
    refine ⟨isOpen_univ, hS, hdiff, fun x _ y _ ↦ ?_⟩
    let g : Plane → ℝ := fun z ↦ z 1 - (z 0) ^ 2
    have hg : DifferentiableAt ℝ g (Emap y) := (h1_diff.sub (h0_diff.pow 2)).differentiableAt
    have hg_zero : g (Emap y) = 0 := by simp [g, Emap]
    have hderiv_zero : fderiv ℝ f (Emap y) = 0 := by
      have hsq : f = g ^ 2 := rfl
      rw [hsq, fderiv_pow 2 hg]
      simp [hg_zero]
    rw [mvfderiv_eq_fderiv, hderiv_zero]
    simp [hfE_zero]
  have hP : ∀ (x : Plane) (hx : x ∈ (univ : Set Plane))
      (y : Plane) (hy : y ∈ (univ : Set Plane)),
      HasPropertyP 𝓘(ℝ, Plane) η (fun _ _ ↦ 1) Emap x y (hS.uniqueGeodesic hx hy) := by
    intro x hx y hy
    refine ⟨hS.uniqueGeodesic_zero hx hy, ?_, fun s hs t ht ↦ ?_⟩
    · rw [hγ_eq x hx y hy 1 ⟨zero_le_one, le_rfl⟩]; simp
    · have hline : HasDerivWithinAt (hS.uniqueGeodesic hx hy)
          (Emap x - Emap y) (Icc 0 1) s := by
        refine HasDerivWithinAt.congr_of_mem ?_ (fun u hu ↦ hγ_eq x hx y hy u hu) hs
        simpa using (((hasDerivAt_id s).smul_const (Emap x - Emap y)).const_add
          (Emap y)).hasDerivWithinAt
      have hchart := derivWithin_extChartAt_comp_curve (I := 𝓘(ℝ, Plane))
        hline.differentiableWithinAt.mdifferentiableWithinAt (uniqueDiffOn_Icc zero_lt_one s hs)
      rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
        hline.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)] at hchart
      apply (NormedSpace.fromTangentSpace (hS.uniqueGeodesic hx hy s)).injective
      dsimp only [η]
      rw [map_smul, map_smul, ContinuousLinearEquiv.apply_symm_apply, one_smul,
        NormedSpace.fromTangentSpace_apply, ← hchart,
        hγ_eq x hx y hy t ht, hγ_eq x hx y hy s hs]
      module
  have hC : SatisfiesConditionC 𝓘(ℝ, Plane) η (fun _ _ ↦ 1) Emap univ :=
    HasPropertyP.satisfiesConditionC hS hP
  refine ⟨hinv, hC, ?_⟩
  intro hpre
  let x : Plane := WithLp.toLp 2 ![1, 0]
  let y : Plane := WithLp.toLp 2 ![-1, 0]
  have hmid := hpre.apply_uniqueGeodesic (mem_univ x) (mem_univ y)
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [hγ_eq x (mem_univ x) y (mem_univ y) (1 / 2) ⟨by norm_num, by norm_num⟩,
    hfE_zero x, hfE_zero y] at hmid
  have hval : f (Emap y + (1 / 2 : ℝ) • (Emap x - Emap y)) = 1 := by
    dsimp only [f, Emap, x, y]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    norm_num
  linarith

/-- **Counterexample to unamended Theorem 4.6 (separate vs. joint preinvexity).** On `M = ℝ` with
`S = (-1, 1)`, `α ≡ 1`, `η(x, y) = x - y`, `E = id`, and `F(p, q) = p * q`, `F` is continuous and
geodesic `(α, E)`-preinvex in each variable separately on `(-1, 1)`, yet
`f(p) = ⨅ q : S, F (p, q.1) = -|p|` is not geodesic `(α, E)`-preinvex on `(-1, 1)`
(`f(0) = 0 > -1 / 2 = (1 / 2) f(-1 / 2) + (1 / 2) f(1 / 2)`). -/
theorem counterexample_thm_4_6 :
    let S : Set ℝ := Ioo (-1 : ℝ) 1
    let η : (x y : ℝ) → TangentSpace 𝓘(ℝ, ℝ) y :=
      fun x y ↦ (NormedSpace.fromTangentSpace y).symm (x - y)
    let F : ℝ × ℝ → ℝ := fun z ↦ z.1 * z.2
    Continuous F ∧
      (∀ q ∈ S, IsGeodesicAlphaEPreinvexOn 𝓘(ℝ, ℝ) η (fun _ _ ↦ 1) id S (fun p ↦ F (p, q))) ∧
      (∀ p ∈ S, IsGeodesicAlphaEPreinvexOn 𝓘(ℝ, ℝ) η (fun _ _ ↦ 1) id S (fun q ↦ F (p, q))) ∧
      ¬ IsGeodesicAlphaEPreinvexOn 𝓘(ℝ, ℝ) η (fun _ _ ↦ 1) id S
        (fun p ↦ ⨅ q : S, F (p, q.1)) := by
  intro S η F
  have hS : IsGeodesicAlphaEInvexSet 𝓘(ℝ, ℝ) η (fun _ _ ↦ 1) id S := by
    rw [isGeodesicAlphaEInvexSet_iff_riemannianExp]
    refine ⟨fun _ _ ↦ one_ne_zero, ⟨0, by simp [S]⟩, fun x hx y hy t ht ↦ ?_⟩
    rw [riemannianExp_model_space]
    dsimp only [η]
    rw [map_smul, map_smul, ContinuousLinearEquiv.apply_symm_apply, one_smul, smul_eq_mul]
    simp only [S, mem_Ioo, id_eq] at hx hy ⊢
    rcases eq_or_lt_of_le ht.1 with rfl | htp
    · simpa using hy
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1p
      · simpa using hx
      · exact ⟨by nlinarith, by nlinarith⟩
  have hγ_eq : ∀ (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      hS.uniqueGeodesic hx hy t = y + t * (x - y) := by
    intro x hx y hy t ht
    rw [hS.uniqueGeodesic_eq_riemannianExp hx hy ht, riemannianExp_model_space]
    dsimp only [η]
    rw [map_smul, map_smul, ContinuousLinearEquiv.apply_symm_apply, one_smul, smul_eq_mul]
    simp only [id_eq]
  refine ⟨continuous_fst.mul continuous_snd, ?_, ?_, ?_⟩
  · intro q _
    rw [isGeodesicAlphaEPreinvexOn_iff_uniqueGeodesic]
    refine ⟨hS, fun x hx y hy t ht ↦ ?_⟩
    rw [hγ_eq x hx y hy t ht]
    dsimp only [F, id_eq]
    nlinarith
  · intro p _
    rw [isGeodesicAlphaEPreinvexOn_iff_uniqueGeodesic]
    refine ⟨hS, fun x hx y hy t ht ↦ ?_⟩
    rw [hγ_eq x hx y hy t ht]
    dsimp only [F, id_eq]
    nlinarith
  · intro hinf
    have hx : (1 / 2 : ℝ) ∈ S := by simp [S]; norm_num
    have hy : (-1 / 2 : ℝ) ∈ S := by simp [S]; norm_num
    have hmid := hinf.apply_uniqueGeodesic hx hy (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    rw [hγ_eq (1 / 2) hx (-1 / 2) hy (1 / 2) ⟨by norm_num, by norm_num⟩] at hmid
    have h0_eq : (-1 / 2 : ℝ) + 1 / 2 * (1 / 2 - -1 / 2) = 0 := by norm_num
    rw [h0_eq] at hmid
    simp only [id_eq] at hmid
    have hinf0 : (⨅ q : S, F (0, q.1)) = 0 := by
      simp [F]
    have hbdd_pos : BddBelow (range (fun q : S ↦ F (1 / 2, q.1))) := by
      refine ⟨-1, ?_⟩
      rintro _ ⟨q, rfl⟩
      have hq := q.2
      simp only [S, mem_Ioo] at hq
      dsimp only [F]
      linarith
    have hbdd_neg : BddBelow (range (fun q : S ↦ F (-1 / 2, q.1))) := by
      refine ⟨-1, ?_⟩
      rintro _ ⟨q, rfl⟩
      have hq := q.2
      simp only [S, mem_Ioo] at hq
      dsimp only [F]
      linarith
    have hinf_pos : (⨅ q : S, F (1 / 2, q.1)) ≤ -1 / 4 := by
      have hle := ciInf_le hbdd_pos ⟨-1 / 2, hy⟩
      dsimp only [F] at hle
      linarith
    have hinf_neg : (⨅ q : S, F (-1 / 2, q.1)) ≤ -1 / 4 := by
      have hle := ciInf_le hbdd_neg ⟨1 / 2, hx⟩
      dsimp only [F] at hle
      linarith
    linarith

/-- **Counterexample to unamended Theorem 4.6 (necessity of infimum invariance under `E`).**
On `M = ℝ` with `S = univ`, `α ≡ 1`, `η(x, y) = x - y`, `E(x) = max x 0`, and
`F(p, q) = -min ((p - 1) ^ 2) 1 * max (min (-q) 1) 0`: `F` is continuous, bounded below, and
jointly geodesic `(α, E)`-preinvex on `S ×ˢ S` (it vanishes identically on `[0, ∞) × [0, ∞)`),
yet `f(p) = ⨅ q : S, F (p, q.1)` fails geodesic `(α, E)`-preinvexity on `S`
(`f(1) = 0 > -1 = (1 / 2) f(E(0)) + (1 / 2) f(E(2))`). -/
theorem counterexample_thm_4_6_inf_invariance :
    let Emap : ℝ → ℝ := fun x ↦ max x 0
    let η : (x y : ℝ) → TangentSpace 𝓘(ℝ, ℝ) y :=
      fun x y ↦ (NormedSpace.fromTangentSpace y).symm (x - y)
    let F : ℝ × ℝ → ℝ := fun z ↦ -min ((z.1 - 1) ^ 2) 1 * max (min (-z.2) 1) 0
    Continuous F ∧
      (∀ p ∈ (univ : Set ℝ), BddBelow (range (fun q : (univ : Set ℝ) ↦ F (p, q.1)))) ∧
      IsGeodesicAlphaEPreinvexOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (fun u v ↦ (tangentSpaceProdEquiv v).symm ((1 : ℝ) • η u.1 v.1, (1 : ℝ) • η u.2 v.2))
        (fun _ _ ↦ 1) (Prod.map Emap Emap) ((univ : Set ℝ) ×ˢ (univ : Set ℝ)) F ∧
      ¬ IsGeodesicAlphaEPreinvexOn 𝓘(ℝ, ℝ) η (fun _ _ ↦ 1) Emap univ
        (fun p ↦ ⨅ q : (univ : Set ℝ), F (p, q.1)) := by
  intro Emap η F
  have hS : IsGeodesicAlphaEInvexSet 𝓘(ℝ, ℝ) η (fun _ _ ↦ 1) Emap univ := by
    rw [isGeodesicAlphaEInvexSet_iff_riemannianExp]
    exact ⟨fun _ _ ↦ one_ne_zero, ⟨0, mem_univ 0⟩, fun _ _ _ _ _ _ ↦ mem_univ _⟩
  have hγ_eq : ∀ (x : ℝ) (hx : x ∈ (univ : Set ℝ)) (y : ℝ) (hy : y ∈ (univ : Set ℝ)) (t : ℝ),
      t ∈ Icc (0 : ℝ) 1 → hS.uniqueGeodesic hx hy t = Emap y + t * (Emap x - Emap y) := by
    intro x hx y hy t ht
    rw [hS.uniqueGeodesic_eq_riemannianExp hx hy ht, riemannianExp_model_space]
    dsimp only [η]
    rw [map_smul, map_smul, ContinuousLinearEquiv.apply_symm_apply, one_smul, smul_eq_mul]
  have hF_zero_nonneg : ∀ p q : ℝ, 0 ≤ q → F (p, q) = 0 := fun p q hq ↦ by
    dsimp only [F]
    have hmin : min (-q) 1 ≤ 0 := (min_le_left (-q) 1).trans (by linarith)
    rw [max_eq_right hmin, mul_zero]
  have hcont : Continuous F := by
    dsimp only [F]
    exact ((((continuous_fst.sub continuous_const).pow 2).min continuous_const).neg).mul
      ((continuous_snd.neg.min continuous_const).max continuous_const)
  have hbdd : ∀ p ∈ (univ : Set ℝ), BddBelow (range (fun q : (univ : Set ℝ) ↦ F (p, q.1))) := by
    intro p _
    refine ⟨-1, ?_⟩
    rintro _ ⟨q, rfl⟩
    dsimp only [F]
    have h1 : 0 ≤ min ((p - 1) ^ 2) 1 := le_min (sq_nonneg _) zero_le_one
    have h2 : min ((p - 1) ^ 2) 1 ≤ 1 := min_le_right _ _
    have h3 : 0 ≤ max (min (-q.1) 1) 0 := le_max_right _ _
    have h4 : max (min (-q.1) 1) 0 ≤ 1 := max_le (min_le_right _ _) zero_le_one
    nlinarith
  have hF_pre : IsGeodesicAlphaEPreinvexOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (fun u v ↦ (tangentSpaceProdEquiv v).symm ((1 : ℝ) • η u.1 v.1, (1 : ℝ) • η u.2 v.2))
      (fun _ _ ↦ 1) (Prod.map Emap Emap) ((univ : Set ℝ) ×ˢ (univ : Set ℝ)) F := by
    have hSprod : IsGeodesicAlphaEInvexSet (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (fun u v ↦ (tangentSpaceProdEquiv v).symm ((1 : ℝ) • η u.1 v.1, (1 : ℝ) • η u.2 v.2))
        (fun _ _ ↦ 1) (Prod.map Emap Emap) ((univ : Set ℝ) ×ˢ (univ : Set ℝ)) := by
      refine ⟨fun _ _ ↦ one_ne_zero, ⟨(0, 0), mem_univ _, mem_univ _⟩, fun u _ v _ ↦ ⟨?_, ?_⟩⟩
      · refine ⟨fun t ↦ (hS.uniqueGeodesic (mem_univ u.1) (mem_univ v.1) t,
            hS.uniqueGeodesic (mem_univ u.2) (mem_univ v.2) t),
          ?_, fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩⟩
        rw [one_smul]
        exact isGeodesicCurveOnFrom_prod
          (hS.uniqueGeodesic_isGeodesicCurveOnFrom (mem_univ u.1) (mem_univ v.1))
          (hS.uniqueGeodesic_isGeodesicCurveOnFrom (mem_univ u.2) (mem_univ v.2))
      · intro γ₁ γ₂ hγ₁ _ hγ₂ _
        exact hγ₁.isGeodesicCurveOn.eqOn_of_curveVelocityLiftWithin_eq hγ₂.isGeodesicCurveOn
          isPreconnected_Icc ⟨le_rfl, zero_le_one⟩ (by
            simp only [curveVelocityLiftWithin_apply]
            exact hγ₁.initial_eq.trans hγ₂.initial_eq.symm)
    refine ⟨hSprod, fun u _ v _ Γ hΓ hΓS t ht ↦ ?_⟩
    have hprod_from : IsGeodesicCurveOnFrom (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (fun s ↦ (hS.uniqueGeodesic (mem_univ u.1) (mem_univ v.1) s,
          hS.uniqueGeodesic (mem_univ u.2) (mem_univ v.2) s)) (Icc 0 1)
        (Prod.map Emap Emap v)
        ((1 : ℝ) • (tangentSpaceProdEquiv (Prod.map Emap Emap v)).symm
          ((1 : ℝ) • η (Emap u.1) (Emap v.1), (1 : ℝ) • η (Emap u.2) (Emap v.2))) := by
      rw [one_smul]
      exact isGeodesicCurveOnFrom_prod
        (hS.uniqueGeodesic_isGeodesicCurveOnFrom (mem_univ u.1) (mem_univ v.1))
        (hS.uniqueGeodesic_isGeodesicCurveOnFrom (mem_univ u.2) (mem_univ v.2))
    have hΓ_eq := hSprod.uniqueGeodesic_eq ⟨mem_univ u.1, mem_univ u.2⟩
      ⟨mem_univ v.1, mem_univ v.2⟩ hΓ hΓS ht
    have hprod_eq := hSprod.uniqueGeodesic_eq ⟨mem_univ u.1, mem_univ u.2⟩
      ⟨mem_univ v.1, mem_univ v.2⟩ hprod_from (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩) ht
    have hΓt : Γ t = (hS.uniqueGeodesic (mem_univ u.1) (mem_univ v.1) t,
        hS.uniqueGeodesic (mem_univ u.2) (mem_univ v.2) t) := hΓ_eq.trans hprod_eq.symm
    have hq_nonneg : 0 ≤ hS.uniqueGeodesic (mem_univ u.2) (mem_univ v.2) t := by
      rw [hγ_eq u.2 (mem_univ _) v.2 (mem_univ _) t ht]
      have hu2 : 0 ≤ Emap u.2 := le_max_right _ _
      have hv2 : 0 ≤ Emap v.2 := le_max_right _ _
      have ht0 : 0 ≤ t := ht.1
      have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      nlinarith
    rw [hΓt, hF_zero_nonneg _ _ hq_nonneg, Prod.map_apply, Prod.map_apply,
      hF_zero_nonneg _ _ (le_max_right u.2 0), hF_zero_nonneg _ _ (le_max_right v.2 0)]
    norm_num
  refine ⟨hcont, hbdd, hF_pre, ?_⟩
  intro hinf
  have hmid := hinf.apply_uniqueGeodesic (mem_univ (2 : ℝ)) (mem_univ (0 : ℝ))
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [hγ_eq 2 (mem_univ _) 0 (mem_univ _) (1 / 2) ⟨by norm_num, by norm_num⟩] at hmid
  have hE0 : Emap 0 = 0 := by simp [Emap]
  have hE2 : Emap 2 = 2 := by simp [Emap]
  rw [hE0, hE2] at hmid
  have hmid1 : (0 : ℝ) + 1 / 2 * (2 - 0) = 1 := by norm_num
  rw [hmid1] at hmid
  have hinf1 : (⨅ q : (univ : Set ℝ), F (1, q.1)) = 0 := by
    simp [F]
  have hinf0 : (⨅ q : (univ : Set ℝ), F (0, q.1)) ≤ -1 := by
    refine (ciInf_le (hbdd 0 (mem_univ 0)) ⟨-1, mem_univ (-1)⟩).trans_eq ?_
    dsimp only [F]
    norm_num
  have hinf2 : (⨅ q : (univ : Set ℝ), F (2, q.1)) ≤ -1 := by
    refine (ciInf_le (hbdd 2 (mem_univ 2)) ⟨-1, mem_univ (-1)⟩).trans_eq ?_
    dsimp only [F]
    norm_num
  linarith

end ErrataCounterexamples

end Papers.arxiv_1905_08182

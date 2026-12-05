module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa El Halabi, Stefanie Jegelka, "Optimal
   approximation for unconstrained non-submodular minimization", arXiv:1905.12145 (v4),
   https://arxiv.org/abs/1905.12145. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BoundedRegularity
public import Papers.arxiv_1905_12145.ConvexClosure
public import Papers.arxiv_1905_12145.Decomposition

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projected Subgradient Method, Threshold Rounding, Tightness, and Constrained Extension

This module formalizes Section 3.2 (`algorithm.tex:98-177`), Appendix A (`appendix.tex:13-26`),
and Appendix B.2 & B.4 (`appendix.tex:93-129, 194-224`) of El Halabi and Jegelka
(`arXiv:1905.12145v4`), under standard Lean axioms.

## Main declarations

* `pgmStepWithOrder`, `pgmOrder`, `pgmStep`, `pgmIterate`, `superlevelSet`: projected subgradient
  updates and superlevel-set rounding on `[0, 1]^V`.
* `them_non_sub_min2`, `them_non_sub_min2_argmin`, `exists_chainPrefix_le_lovaszExtension`,
  `corr_thresholding`, `corr_thresholding_argmin`, `corr_thresholding_decomposition`: fractional
  and discrete approximation guarantees with `R = 2 * √|V|` and `L = F univ + G univ`, plus the
  general-function decomposition guarantee (`algorithm.tex:163-166`).
* `rmk_parameters_repaired`, `rmk_parameters_harmonic_form`, `rmk_parameters_counterexample`:
  harmonic-mean per-iteration parameter bound and a `Fin 3` periodic-trajectory counterexample to
  the arithmetic-mean formula (Remark 1).
* `tightnessF`, `tightnessG`, `ex_tightness_result`, `corr_nonincreasing`,
  `corr_nonincreasing_argmin`, `corr_nonincreasing_tightness`: tightness construction (Proposition
  7) and complement-duality extension to non-increasing functions (Corollary 2).
* `feasiblePolytope`, `constrainedPgmStep`, `constrainedPgmIterate`, `constrained_pgm_fractional`,
  `superlevelSet_le_inv_mul_lovaszExtension`, `constrained_threshold_rounding`,
  `constrained_threshold_rounding_sanity_fin3`,
  `constrained_threshold_rounding_eps_counterexample`: constrained weakly DR-submodular minimization
  guarantees (Appendix A, Equation (5)), a `Fin 3` joint-satisfiability check, and the `ε / θ`
  scaling counterexample.

## Source correspondence

* `algorithm.tex:98-118`, `appendix.tex:95-123` (Theorem 1, Corollary 1): `pgmStep`,
  `pgmIterate`, `them_non_sub_min2`, `them_non_sub_min2_argmin`,
  `exists_chainPrefix_le_lovaszExtension`, `corr_thresholding`, `corr_thresholding_argmin`.
* `algorithm.tex:163-166`: `corr_thresholding_decomposition`.
* `algorithm.tex:130-134` (Remark 1): `rmk_parameters_repaired`, `rmk_parameters_harmonic_form`,
  `rmk_parameters_counterexample`.
* `appendix.tex:194-224` (Proposition 7): `tightnessF`, `tightnessG`, `ex_tightness_result`.
* `algorithm.tex:154-159`, `appendix.tex:126-129` (Corollary 2): `corr_nonincreasing`,
  `corr_nonincreasing_argmin`, `corr_nonincreasing_tightness`.
* `appendix.tex:13-26` (Appendix A, Equation (5)): `feasiblePolytope`, `constrained_pgm_fractional`,
  `superlevelSet_le_inv_mul_lovaszExtension`, `constrained_threshold_rounding`,
  `constrained_threshold_rounding_sanity_fin3`,
  `constrained_threshold_rounding_eps_counterexample`.
-/

public section

namespace Papers.arxiv_1905_12145

open scoped InnerProductSpace

section PgmDefinitions

variable {V : Type*} [Fintype V]

/-- One step of the approximate projected subgradient method on `[0, 1]^V` using a specified
coordinate ordering `σ : Fin (Fintype.card V) ≃ V`. -/
noncomputable def pgmStepWithOrder [DecidableEq V] (H : Finset V → ℝ) (η : ℝ)
    (σ : Fin (Fintype.card V) ≃ V) (s : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  Metric.nearestPointProj (unitCube V) (s - η • WithLp.toLp 2 (greedyVec H σ))

theorem pgmStepWithOrder_def [DecidableEq V] (H : Finset V → ℝ) (η : ℝ)
    (σ : Fin (Fintype.card V) ≃ V) (s : EuclideanSpace ℝ V) :
    pgmStepWithOrder H η σ s =
      Metric.nearestPointProj (unitCube V) (s - η • WithLp.toLp 2 (greedyVec H σ)) := by rfl

/-- Canonical antitone coordinate ordering of `s ∈ EuclideanSpace ℝ V` used by `pgmStep`. -/
noncomputable def pgmOrder (s : EuclideanSpace ℝ V) : Fin (Fintype.card V) ≃ V :=
  (exists_equiv_antitone s.ofLp).choose

/-- The canonical ordering `pgmOrder s` sorts the coordinates of `s` nonincreasingly. -/
theorem pgmOrder_antitone (s : EuclideanSpace ℝ V) : Antitone (s.ofLp ∘ pgmOrder s) :=
  (exists_equiv_antitone s.ofLp).choose_spec

/-- One step of the approximate projected subgradient method on `[0, 1]^V` using a canonical
nonincreasing coordinate ordering of `s`. -/
noncomputable def pgmStep (H : Finset V → ℝ) (η : ℝ) (s : EuclideanSpace ℝ V) :
    EuclideanSpace ℝ V :=
  let _ := Classical.decEq V; pgmStepWithOrder H η (pgmOrder s) s

theorem pgmStep_def [DecidableEq V] (H : Finset V → ℝ) (η : ℝ) (s : EuclideanSpace ℝ V) :
    pgmStep H η s = pgmStepWithOrder H η (pgmOrder s) s := by
  dsimp only [pgmStep]
  obtain rfl : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _; rfl

/-- Projected subgradient iterates `s^t` (`t = 0, 1, ...`) starting from `s₁` with step size `η`. -/
noncomputable def pgmIterate (H : Finset V → ℝ) (η : ℝ) (s₁ : EuclideanSpace ℝ V) :
    ℕ → EuclideanSpace ℝ V
  | 0 => s₁
  | t + 1 => pgmStep H η (pgmIterate H η s₁ t)

@[simp] theorem pgmIterate_zero (H : Finset V → ℝ) (η : ℝ) (s₁ : EuclideanSpace ℝ V) :
    pgmIterate H η s₁ 0 = s₁ := by rfl

@[simp] theorem pgmIterate_succ (H : Finset V → ℝ) (η : ℝ) (s₁ : EuclideanSpace ℝ V) (t : ℕ) :
    pgmIterate H η s₁ (t + 1) = pgmStep H η (pgmIterate H η s₁ t) := by rfl

/-- Every `pgmStepWithOrder` output lies in `[0, 1]^V`. -/
theorem pgmStepWithOrder_mem_unitCube [DecidableEq V] (H : Finset V → ℝ) (η : ℝ)
    (σ : Fin (Fintype.card V) ≃ V) (s : EuclideanSpace ℝ V) :
    pgmStepWithOrder H η σ s ∈ unitCube V :=
  Metric.nearestPointProj_mem_of_isClosed_convex (nonempty_unitCube V) (isClosed_unitCube V)
    (convex_unitCube V) _

/-- Every `pgmStep` output lies in `[0, 1]^V`. -/
theorem pgmStep_mem_unitCube (H : Finset V → ℝ) (η : ℝ) (s : EuclideanSpace ℝ V) :
    pgmStep H η s ∈ unitCube V := by
  classical rw [pgmStep_def]; exact pgmStepWithOrder_mem_unitCube H η (pgmOrder s) s

/-- If `s₁ ∈ [0, 1]^V`, then every PGM iterate `pgmIterate H η s₁ t` stays in `[0, 1]^V`. -/
theorem pgmIterate_mem_unitCube (H : Finset V → ℝ) (η : ℝ) {s₁ : EuclideanSpace ℝ V}
    (hs₁ : s₁ ∈ unitCube V) (t : ℕ) : pgmIterate H η s₁ t ∈ unitCube V := by
  cases t with | zero => exact hs₁ | succ k => exact pgmStep_mem_unitCube H η _

/-- For any two points `s, s' ∈ [0, 1]^V`, their Euclidean distance is bounded by `2 * √|V|`. -/
theorem norm_sub_le_two_mul_sqrt_card {s s' : EuclideanSpace ℝ V} (hs : s ∈ unitCube V)
    (hs' : s' ∈ unitCube V) : ‖s - s'‖ ≤ 2 * Real.sqrt (Fintype.card V : ℝ) := by
  have hsq : ‖s - s'‖ ^ 2 ≤ (2 * Real.sqrt (Fintype.card V : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i : V, ‖(s - s') i‖ ^ 2
      _ ≤ ∑ _i : V, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
          nlinarith [(hs i).1, (hs i).2, (hs' i).1, (hs' i).2]
      _ = (Fintype.card V : ℝ) := by simp
      _ ≤ 2 ^ 2 * (Fintype.card V : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- The superlevel set `{i ∈ V | θ ≤ s i}` of `s ∈ EuclideanSpace ℝ V` at threshold `θ`. -/
noncomputable def superlevelSet (s : EuclideanSpace ℝ V) (θ : ℝ) : Finset V :=
  Finset.univ.filter (fun i ↦ θ ≤ s i)

theorem superlevelSet_def (s : EuclideanSpace ℝ V) (θ : ℝ) :
    superlevelSet s θ = Finset.univ.filter (fun i ↦ θ ≤ s i) := by rfl

@[simp] theorem mem_superlevelSet_iff {s : EuclideanSpace ℝ V} {θ : ℝ} {i : V} :
    i ∈ superlevelSet s θ ↔ θ ≤ s i := by simp [superlevelSet_def]

/-- Coordinatewise clamping formula for `Metric.nearestPointProj (unitCube V)`. -/
theorem nearestPointProj_unitCube_apply (x : EuclideanSpace ℝ V) (i : V) :
    Metric.nearestPointProj (unitCube V) x i = max 0 (min 1 (x i)) := by
  let p : EuclideanSpace ℝ V := WithLp.toLp 2 (fun j ↦ max 0 (min 1 (x j)))
  have hp_var : ∀ q ∈ unitCube V, ⟪x - p, q - p⟫_ℝ ≤ 0 := fun q hq ↦ by
    rw [PiLp.inner_apply]; refine Finset.sum_nonpos fun j _ ↦ ?_
    change (q j - max 0 (min 1 (x j))) * (x j - max 0 (min 1 (x j))) ≤ 0
    rcases lt_or_ge (x j) 0 with hneg | hnn
    · rw [min_eq_right (hneg.le.trans zero_le_one), max_eq_left hneg.le]; nlinarith [(hq j).1]
    · rcases lt_or_ge 1 (x j) with hgt | hle
      · rw [min_eq_left hgt.le, max_eq_right zero_le_one]; nlinarith [(hq j).2]
      · rw [min_eq_right hle, max_eq_right hnn]; simp
  have hunp : x ∈ Metric.unpSet (unitCube V) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex (nonempty_unitCube V) (isClosed_unitCube V)
      (convex_unitCube V)]; trivial
  rw [← Metric.eq_nearestPointProj_of_mem_unpSet hunp
    ((Metric.mem_metricProjSet_iff_inner_le_zero (convex_unitCube V)).mpr
      ⟨fun j ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, hp_var⟩)]

/-- If `s` has strictly decreasing coordinates along `σ`, then `pgmOrder s = σ`. -/
theorem pgmOrder_eq_of_strictAnti {s : EuclideanSpace ℝ V} {σ : Fin (Fintype.card V) ≃ V}
    (hσ : StrictAnti (s.ofLp ∘ σ)) : pgmOrder s = σ := by
  let π : Equiv.Perm (Fin (Fintype.card V)) := (pgmOrder s).trans σ.symm
  have hwt := Tuple.unique_antitone
    (show Antitone ((s.ofLp ∘ σ) ∘ ⇑(Equiv.refl (Fin (Fintype.card V)))) from hσ.antitone)
    (show Antitone ((s.ofLp ∘ σ) ∘ ⇑π) from fun _ _ hij ↦ by
      simpa [Function.comp_def, π] using pgmOrder_antitone s hij)
  ext i
  have hi : s.ofLp (σ i) = s.ofLp (pgmOrder s i) := by
    simpa [Function.comp_def, π] using congrFun hwt i
  have hpi : π i = i := hσ.injective (by simpa [Function.comp_def, π] using hi.symm)
  simpa [π] using congrArg σ hpi

/-- If `s` has strictly decreasing coordinates along `σ`, then `pgmStep H η s` coincides with
`pgmStepWithOrder H η σ s`. -/
theorem pgmStep_eq_pgmStepWithOrder_of_strictAnti [DecidableEq V] (H : Finset V → ℝ) (η : ℝ)
    {s : EuclideanSpace ℝ V} {σ : Fin (Fintype.card V) ≃ V} (hσ : StrictAnti (s.ofLp ∘ σ)) :
    pgmStep H η s = pgmStepWithOrder H η σ s := by rw [pgmStep_def, pgmOrder_eq_of_strictAnti hσ]

end PgmDefinitions

section SubgradientAnalysis

private lemma sum_ite_le_sub_succ_fin {m : ℕ} (f : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    (∑ j : Fin m, if i.val ≤ j.val then f j.castSucc - f j.succ else 0) + f (Fin.last m) = f i := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [Finset.sum_eq_zero fun j _ ↦ by rw [Fin.val_last]; simp [Nat.not_le.mpr j.isLt], zero_add]
  | cast k ih =>
    have hsp : ∀ j : Fin m, (if k.castSucc.val ≤ j.val then f j.castSucc - f j.succ else 0) =
        (if j = k then f k.castSucc - f k.succ else 0) +
          (if k.succ.val ≤ j.val then f j.castSucc - f j.succ else 0) := fun j ↦ by
      rw [Fin.val_castSucc, Fin.val_succ]; by_cases hjk : j = k
      · subst hjk; simp
      · by_cases hle : k.val ≤ j.val
        · simp [hjk, hle, Nat.lt_of_le_of_ne hle (fun h ↦ hjk (Fin.ext h.symm))]
        · simp [hjk, hle, show ¬ k.val + 1 ≤ j.val from fun h ↦ hle (Nat.le_of_succ_le h)]
    simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]; linarith

private lemma pgm_opt_avg_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {C : Set E} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {x g : ℕ → E} {z : E} (hz : z ∈ C) {R L : ℝ} {T : ℕ}
    (hR_pos : 0 < R) (hL_pos : 0 < L) (hT : 1 ≤ T)
    (hstep : ∀ t < T, x (t + 1) = Metric.nearestPointProj C
      (x t - (R / (L * Real.sqrt (T : ℝ))) • g t))
    (hR : ‖x 0 - z‖ ≤ R) (hL : ∀ t < T, ‖g t‖ ≤ L) :
    (∑ t ∈ Finset.range T, ⟪g t, x t - z⟫_ℝ) / (T : ℝ) ≤ R * L / Real.sqrt (T : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hsq_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  set η : ℝ := R / (L * Real.sqrt (T : ℝ))
  have hη : 0 < η := by positivity
  have h2η : 0 < 2 * η := by positivity
  have htel : ∀ n : ℕ, ∑ t ∈ Finset.range n, (‖x t - z‖ ^ 2 - ‖x (t + 1) - z‖ ^ 2) =
      ‖x 0 - z‖ ^ 2 - ‖x n - z‖ ^ 2 := fun n ↦ by
    induction n with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum : ∑ t ∈ Finset.range T, ⟪g t, x t - z⟫_ℝ ≤
      (‖x 0 - z‖ ^ 2 - ‖x T - z‖ ^ 2) / (2 * η) + (T : ℝ) * ((η / 2) * L ^ 2) := by
    calc ∑ t ∈ Finset.range T, ⟪g t, x t - z⟫_ℝ
      _ ≤ ∑ t ∈ Finset.range T,
            ((‖x t - z‖ ^ 2 - ‖x (t + 1) - z‖ ^ 2) / (2 * η) + (η / 2) * L ^ 2) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have htT := Finset.mem_range.mp ht
          have hpyth := Metric.norm_nearestPointProj_sub_sq_le hC_ne hC_closed hC_conv
            (x t - η • g t) hz
          rw [← hstep t htT] at hpyth
          have hexp : ‖(x t - η • g t) - z‖ ^ 2 =
              ‖x t - z‖ ^ 2 - 2 * η * ⟪g t, x t - z⟫_ℝ + η ^ 2 * ‖g t‖ ^ 2 := by
            rw [show (x t - η • g t) - z = (x t - z) - η • g t by abel, norm_sub_sq_real,
              norm_smul, Real.norm_of_nonneg hη.le, inner_smul_right, real_inner_comm]; ring
          rw [div_add' _ _ _ h2η.ne', le_div_iff₀ h2η]
          nlinarith [sq_nonneg ‖(x t - η • g t) - x (t + 1)‖,
            pow_le_pow_left₀ (norm_nonneg _) (hL t htT) 2]
      _ = (‖x 0 - z‖ ^ 2 - ‖x T - z‖ ^ 2) / (2 * η) + (T : ℝ) * ((η / 2) * L ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, htel T]
  have hR2 : ‖x 0 - z‖ ^ 2 - ‖x T - z‖ ^ 2 ≤ R ^ 2 := by
    linarith [pow_le_pow_left₀ (norm_nonneg _) hR 2, sq_nonneg ‖x T - z‖]
  refine ((div_le_div_of_nonneg_right
    (hsum.trans (add_le_add (div_le_div_of_nonneg_right hR2 h2η.le) le_rfl)) hT_pos.le).trans_eq
    (by rw [add_div, div_div, mul_div_cancel_left₀ _ hT_pos.ne'])).trans_eq ?_
  dsimp only [η]; field_simp [hR_pos.ne', hL_pos.ne', hT_pos.ne', hsq_pos.ne']
  nlinarith [Real.sq_sqrt hT_pos.le]

private lemma exists_le_avg_of_sum_div_le {T : ℕ} (hT : 1 ≤ T) (a : ℕ → ℝ) {B : ℝ}
    (havg : (∑ t ∈ Finset.range T, a t) / (T : ℝ) ≤ B) : ∃ t < T, a t ≤ B := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := Finset.exists_min_image (Finset.range T) a
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hsum_ge : (T : ℝ) * a t₀ ≤ ∑ t ∈ Finset.range T, a t := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      Finset.sum_le_sum fun t ht ↦ ht₀_min t ht
  exact ⟨t₀, Finset.mem_range.mp ht₀_mem, ((le_div_iff₀ hT_pos).mpr (by linarith)).trans havg⟩

variable {V : Type*} [Fintype V]

private lemma inner_greedyVec_sub_indicator [DecidableEq V] (H : Finset V → ℝ)
    (s : EuclideanSpace ℝ V) (S : Finset V) :
    ⟪WithLp.toLp 2 (greedyVec H (pgmOrder s)), s - setIndicator S⟫_ℝ =
      lovaszExtension H s.ofLp - ∑ i ∈ S, greedyVec H (pgmOrder s) i := by
  rw [PiLp.inner_apply, lovaszExtension_eq_sum_greedyVec H (pgmOrder_antitone s)]
  have hsplit : ∀ i : V, ⟪(WithLp.toLp 2 (greedyVec H (pgmOrder s))) i, (s - setIndicator S) i⟫_ℝ =
      s i * greedyVec H (pgmOrder s) i -
        (if i ∈ S then greedyVec H (pgmOrder s) i else 0) := fun i ↦ by
    change (s i - setIndicator S i) * greedyVec H (pgmOrder s) i = _
    rw [setIndicator_apply]; split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]

/-- Convergence and approximation guarantee of the projected subgradient method on `[0, 1]^V`:
for `H = F - G` with normalized monotone `α`-weakly DR-submodular `F` and `β`-weakly
DR-supermodular `G`, `s₁, s_star ∈ [0, 1]^V`, `R = 2 * √|V|`, `L = F univ + G univ > 0`, and
`T ≥ 1` iterations with step size `η = R / (L * √T)`, some iterate `s^t` (`t < T`) satisfies
`h⁻(s^t) ≤ h_L(s^t) ≤ α⁻¹ f⁻(s*) + β (-g)⁻(s*) + R L / √T`. -/
theorem them_non_sub_min2 [DecidableEq V] [Nonempty V] {H F G : Finset V → ℝ} {α β : ℝ} {T : ℕ}
    (hH : ∀ S : Finset V, H S = F S - G S) (hF0 : F ∅ = 0) (hG0 : G ∅ = 0)
    (hF : IsWeaklyDRSubmodular F α) (hG : IsWeaklyDRSupermodular G β)
    (hFmono : Monotone F) (hGmono : Monotone G)
    {s₁ s_star : EuclideanSpace ℝ V} (hs₁ : s₁ ∈ unitCube V) (hs_star : s_star ∈ unitCube V)
    (hL_pos : 0 < F Finset.univ + G Finset.univ) (hT : 1 ≤ T) :
    let R : ℝ := 2 * Real.sqrt (Fintype.card V : ℝ)
    let L : ℝ := F Finset.univ + G Finset.univ
    let η : ℝ := R / (L * Real.sqrt (T : ℝ))
    ∃ t < T,
      convexClosure H (pgmIterate H η s₁ t) ≤ lovaszExtension H (pgmIterate H η s₁ t).ofLp ∧
      lovaszExtension H (pgmIterate H η s₁ t).ofLp ≤
        α⁻¹ * convexClosure F s_star + β * convexClosure (fun S ↦ -G S) s_star +
          R * L / Real.sqrt (T : ℝ) := by
  intro R L η
  have hH0 : H ∅ = 0 := by rw [hH ∅, hF0, hG0, sub_zero]
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  let x : ℕ → EuclideanSpace ℝ V := pgmIterate H η s₁
  let g : ℕ → EuclideanSpace ℝ V := fun t ↦ WithLp.toLp 2 (greedyVec H (pgmOrder (x t)))
  have hstep : ∀ t < T, x (t + 1) = Metric.nearestPointProj (unitCube V) (x t - η • g t) := by
    intro t _; change pgmStep H η (x t) = _; rw [pgmStep_def, pgmStepWithOrder_def]
  have hg_norm : ∀ t < T, ‖g t‖ ≤ L := fun t _ ↦ by
    simpa only [hF0, hG0, sub_zero] using
      norm_toLp_greedyVec_sub_le hH hFmono hGmono (pgmOrder (x t))
  have havg := pgm_opt_avg_le (nonempty_unitCube V) (isClosed_unitCube V) (convex_unitCube V)
    hs_star (by positivity : 0 < R) hL_pos hT hstep
    (norm_sub_le_two_mul_sqrt_card hs₁ hs_star) hg_norm
  have hpair : ∀ t < T, lovaszExtension H (x t).ofLp -
      (α⁻¹ * convexClosure F s_star + β * convexClosure (fun S ↦ -G S) s_star) ≤
      ⟪g t, x t - s_star⟫_ℝ := fun t _ ↦ by
    have hma := lem_modular_approx hH hF0 hG0 hF hG (pgmIterate_mem_unitCube H η hs₁ t)
      (pgmOrder_antitone (x t))
    have hdot : ⟪g t, x t - s_star⟫_ℝ = (∑ i : V, greedyVec H (pgmOrder (x t)) i * (x t) i) -
        (∑ i : V, greedyVec H (pgmOrder (x t)) i * s_star i) := by
      rw [PiLp.inner_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change ((x t) i - s_star i) * greedyVec H (pgmOrder (x t)) i = _; ring
    linarith [hma.1.1, hma.2.2 s_star hs_star]
  have havg_lov := (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun t ht ↦ hpair t (Finset.mem_range.mp ht)) hT_pos.le).trans havg
  obtain ⟨t, htT, htle⟩ := exists_le_avg_of_sum_div_le hT _ havg_lov
  exact ⟨t, htT,
    convexClosure_le_lovaszExtension_of_map_empty hH0 (pgmIterate_mem_unitCube H η hs₁ t),
    by linarith⟩

/-- Lovász rounding lemma: for normalized `H` (`H ∅ = 0`), `s ∈ [0, 1]^V`, and any nonincreasing
enumeration `σ : Fin (Fintype.card V) ≃ V` of `s`, some chain prefix `chainPrefix σ k` has
`H (chainPrefix σ k) ≤ lovaszExtension H s.ofLp`. -/
theorem exists_chainPrefix_le_lovaszExtension {H : Finset V → ℝ} (hH0 : H ∅ = 0)
    {s : EuclideanSpace ℝ V} (hs : s ∈ unitCube V)
    {σ : Fin (Fintype.card V) ≃ V} (hσ : Antitone (s.ofLp ∘ σ)) :
    ∃ k : Fin (Fintype.card V + 1), H (chainPrefix σ k) ≤ lovaszExtension H s.ofLp := by
  classical
  by_cases hne : Nonempty V
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (@Fintype.card_pos V _ hne).ne'
    let σ' : Fin (m + 1) ≃ V := (finCongr hm.symm).trans σ
    have hσ' : Antitone (s.ofLp ∘ σ') := fun _ _ hij ↦ hσ (Fin.le_def.mpr hij)
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_min_image
      (Finset.univ : Finset (Fin (Fintype.card V + 1))) (fun k ↦ H (chainPrefix σ k))
      ⟨0, Finset.mem_univ _⟩
    refine ⟨k₀, ?_⟩; set M := H (chainPrefix σ k₀)
    have hM0 : M ≤ 0 := by simpa [chainPrefix_zero, hH0] using hk₀ 0 (Finset.mem_univ _)
    have hM_pref : ∀ j : Fin m, M ≤ H (chainPrefix σ' j.castSucc.succ) := fun j ↦ by
      rw [show chainPrefix σ' j.castSucc.succ = chainPrefix σ (finCongr hm.symm j.castSucc).succ
        by ext e; simp [σ', mem_chainPrefix_iff, Fin.val_castSucc]]
      exact hk₀ _ (Finset.mem_univ _)
    have hM_univ : M ≤ H Finset.univ := by
      simpa [chainPrefix_last] using hk₀ (Fin.last (Fintype.card V)) (Finset.mem_univ _)
    rw [lovaszExtension_eq_sum_chainPrefix hH0 hσ']
    have hsum_ge : (∑ j : Fin m, (s (σ' j.castSucc) - s (σ' j.succ)) * M) +
        s (σ' (Fin.last m)) * M ≤
        (∑ j : Fin m, (s (σ' j.castSucc) - s (σ' j.succ)) * H (chainPrefix σ' j.castSucc.succ)) +
        s (σ' (Fin.last m)) * H Finset.univ :=
      add_le_add (Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hM_pref j) (sub_nonneg.mpr (hσ' (Fin.castSucc_le_succ j))))
        (mul_le_mul_of_nonneg_left hM_univ (hs (σ' (Fin.last m))).1)
    have htel : (∑ j : Fin m, (s (σ' j.castSucc) - s (σ' j.succ))) +
        s (σ' (Fin.last m)) = s (σ' 0) := by
      simpa only [show ∀ j : Fin m, (0 : Fin (m + 1)).val ≤ j.val from fun _ ↦ Nat.zero_le _,
        ↓reduceIte] using sum_ite_le_sub_succ_fin (fun k ↦ s (σ' k)) 0
    rw [← Finset.sum_mul, ← add_mul, htel] at hsum_ge
    linarith [show M ≤ s (σ' 0) * M by nlinarith [(hs (σ' 0)).2, hM0]]
  · refine ⟨0, ?_⟩
    have hs0 : s.ofLp = 0 := by ext i; exact False.elim (hne ⟨i⟩)
    rw [chainPrefix_zero, hH0, hs0, lovaszExtension_zero]

/-- Discrete superlevel-set rounding guarantee: rounding the best PGM iterate `s^t` (`t < T`) along
its nonincreasing coordinate ordering produces a chain prefix
`S_hat = chainPrefix (pgmOrder (pgmIterate H η s₁ t)) k` satisfying
`H S_hat ≤ α⁻¹ * F S_star - β * G S_star + R * L / √T` with `R = 2 * √|V|` and
`L = F univ + G univ > 0` for any `S_star : Finset V`. -/
theorem corr_thresholding [DecidableEq V] [Nonempty V] {H F G : Finset V → ℝ} {α β : ℝ} {T : ℕ}
    (hH : ∀ S : Finset V, H S = F S - G S) (hF0 : F ∅ = 0) (hG0 : G ∅ = 0)
    (hF : IsWeaklyDRSubmodular F α) (hG : IsWeaklyDRSupermodular G β)
    (hFmono : Monotone F) (hGmono : Monotone G)
    {s₁ : EuclideanSpace ℝ V} (hs₁ : s₁ ∈ unitCube V) (S_star : Finset V)
    (hL_pos : 0 < F Finset.univ + G Finset.univ) (hT : 1 ≤ T) :
    let R : ℝ := 2 * Real.sqrt (Fintype.card V : ℝ)
    let L : ℝ := F Finset.univ + G Finset.univ
    let η : ℝ := R / (L * Real.sqrt (T : ℝ))
    ∃ t < T, ∃ k : Fin (Fintype.card V + 1),
      H (chainPrefix (pgmOrder (pgmIterate H η s₁ t)) k) ≤
        α⁻¹ * F S_star - β * G S_star + R * L / Real.sqrt (T : ℝ) := by
  intro R L η
  have hH0 : H ∅ = 0 := by rw [hH ∅, hF0, hG0, sub_zero]
  obtain ⟨t, htT, -, hlov⟩ := them_non_sub_min2 hH hF0 hG0 hF hG hFmono hGmono hs₁
    (setIndicator_mem_unitCube S_star) hL_pos hT
  obtain ⟨k, hk⟩ := exists_chainPrefix_le_lovaszExtension hH0 (pgmIterate_mem_unitCube H η hs₁ t)
    (pgmOrder_antitone (pgmIterate H η s₁ t))
  rw [convexClosure_indicator F S_star, convexClosure_indicator (fun S ↦ -G S) S_star] at hlov
  exact ⟨t, htT, k, by linarith⟩

/-- Arbitrary-argmin version of `them_non_sub_min2`: every minimizer `t_hat < T` of
`lovaszExtension H (pgmIterate H η s₁ t).ofLp` satisfies the fractional approximation bound. -/
theorem them_non_sub_min2_argmin [DecidableEq V] [Nonempty V] {H F G : Finset V → ℝ} {α β : ℝ}
    {T : ℕ} (hH : ∀ S : Finset V, H S = F S - G S) (hF0 : F ∅ = 0) (hG0 : G ∅ = 0)
    (hF : IsWeaklyDRSubmodular F α) (hG : IsWeaklyDRSupermodular G β)
    (hFmono : Monotone F) (hGmono : Monotone G)
    {s₁ s_star : EuclideanSpace ℝ V} (hs₁ : s₁ ∈ unitCube V) (hs_star : s_star ∈ unitCube V)
    (hL_pos : 0 < F Finset.univ + G Finset.univ) (hT : 1 ≤ T) :
    let R : ℝ := 2 * Real.sqrt (Fintype.card V : ℝ)
    let L : ℝ := F Finset.univ + G Finset.univ
    let η : ℝ := R / (L * Real.sqrt (T : ℝ))
    ∀ t_hat < T,
      (∀ t < T, lovaszExtension H (pgmIterate H η s₁ t_hat).ofLp ≤
        lovaszExtension H (pgmIterate H η s₁ t).ofLp) →
      convexClosure H (pgmIterate H η s₁ t_hat) ≤
          lovaszExtension H (pgmIterate H η s₁ t_hat).ofLp ∧
        lovaszExtension H (pgmIterate H η s₁ t_hat).ofLp ≤
          α⁻¹ * convexClosure F s_star + β * convexClosure (fun S ↦ -G S) s_star +
            R * L / Real.sqrt (T : ℝ) := by
  intro R L η t_hat ht_hat ht_min
  have hH0 : H ∅ = 0 := by rw [hH ∅, hF0, hG0, sub_zero]
  obtain ⟨t, htT, -, hlov⟩ :=
    them_non_sub_min2 hH hF0 hG0 hF hG hFmono hGmono hs₁ hs_star hL_pos hT
  exact ⟨convexClosure_le_lovaszExtension_of_map_empty hH0 (pgmIterate_mem_unitCube H η hs₁ t_hat),
    (ht_min t htT).trans hlov⟩

/-- Arbitrary-argmin version of `corr_thresholding`: for any `t_hat < T` minimizing the Lovász
extension, any nonincreasing coordinate ordering `σ` of `s^{t_hat}`, and any `k_hat` minimizing `H`
along the chain prefixes of `σ`, `H (chainPrefix σ k_hat)` satisfies the discrete guarantee. -/
theorem corr_thresholding_argmin [DecidableEq V] [Nonempty V] {H F G : Finset V → ℝ} {α β : ℝ}
    {T : ℕ} (hH : ∀ S : Finset V, H S = F S - G S) (hF0 : F ∅ = 0) (hG0 : G ∅ = 0)
    (hF : IsWeaklyDRSubmodular F α) (hG : IsWeaklyDRSupermodular G β)
    (hFmono : Monotone F) (hGmono : Monotone G)
    {s₁ : EuclideanSpace ℝ V} (hs₁ : s₁ ∈ unitCube V) (S_star : Finset V)
    (hL_pos : 0 < F Finset.univ + G Finset.univ) (hT : 1 ≤ T) :
    let R : ℝ := 2 * Real.sqrt (Fintype.card V : ℝ)
    let L : ℝ := F Finset.univ + G Finset.univ
    let η : ℝ := R / (L * Real.sqrt (T : ℝ))
    ∀ t_hat < T,
      (∀ t < T, lovaszExtension H (pgmIterate H η s₁ t_hat).ofLp ≤
        lovaszExtension H (pgmIterate H η s₁ t).ofLp) →
      ∀ {σ : Fin (Fintype.card V) ≃ V},
        Antitone ((pgmIterate H η s₁ t_hat).ofLp ∘ σ) →
        ∀ k_hat : Fin (Fintype.card V + 1),
          (∀ k : Fin (Fintype.card V + 1), H (chainPrefix σ k_hat) ≤ H (chainPrefix σ k)) →
          H (chainPrefix σ k_hat) ≤
            α⁻¹ * F S_star - β * G S_star + R * L / Real.sqrt (T : ℝ) := by
  intro R L η t_hat ht_hat ht_min σ hσ k_hat hk_min
  have hH0 : H ∅ = 0 := by rw [hH ∅, hF0, hG0, sub_zero]
  obtain ⟨-, hlov⟩ := them_non_sub_min2_argmin hH hF0 hG0 hF hG hFmono hGmono hs₁
    (setIndicator_mem_unitCube S_star) hL_pos hT t_hat ht_hat ht_min
  obtain ⟨k₀, hk₀⟩ :=
    exists_chainPrefix_le_lovaszExtension hH0 (pgmIterate_mem_unitCube H η hs₁ t_hat) hσ
  rw [convexClosure_indicator F S_star, convexClosure_indicator (fun S ↦ -G S) S_star] at hlov
  linarith [hk_min k₀]

/-- Decomposition-based approximation guarantee for a general normalized set function `H`
(`algorithm.tex:163-166`): for any `α, β ∈ (0, 1]` with `α * β < 1` and normalized non-identically
zero `H : Finset V → ℝ` (`H ∅ = 0`, `∃ S, H S ≠ 0`), `prop_decomposition_alpha_gen` produces a
normalized monotone decomposition `H = F - G` with `F` `α`-weakly DR-submodular, `G`
`(α, β)`-weakly DR-modular, and `L = F univ + G univ > 0` such that PGM satisfies
`H S_hat ≤ α⁻¹ * H S_star + (α⁻¹ - β) * G S_star + R * L / √T`. -/
theorem corr_thresholding_decomposition [DecidableEq V] [Nonempty V] {H : Finset V → ℝ}
    (hH0 : H ∅ = 0) (hHne : ∃ S : Finset V, H S ≠ 0) {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hαβ : α * β < 1) :
    ∃ F G : Finset V → ℝ,
      F ∅ = 0 ∧ G ∅ = 0 ∧ Monotone F ∧ IsWeaklyDRSubmodular F α ∧
      Monotone G ∧ IsWeaklyDRModular G α β ∧ (∀ S : Finset V, H S = F S - G S) ∧
      0 < F Finset.univ + G Finset.univ ∧
      ∀ {T : ℕ} {s₁ : EuclideanSpace ℝ V}, s₁ ∈ unitCube V → ∀ (S_star : Finset V), 1 ≤ T →
        let R : ℝ := 2 * Real.sqrt (Fintype.card V : ℝ)
        let L : ℝ := F Finset.univ + G Finset.univ
        let η : ℝ := R / (L * Real.sqrt (T : ℝ))
        ∃ t < T, ∃ k : Fin (Fintype.card V + 1),
          H (chainPrefix (pgmOrder (pgmIterate H η s₁ t)) k) ≤
            α⁻¹ * H S_star + (α⁻¹ - β) * G S_star + R * L / Real.sqrt (T : ℝ) := by
  obtain ⟨F, G, hF0', hG0, hFmono, hFsub, hGmono, hGmod, hFG⟩ :=
    prop_decomposition_alpha_gen H hα0 hα1 hβ0 hβ1 hαβ
  have hF0 : F ∅ = 0 := hF0'.trans hH0
  have hL_pos : 0 < F Finset.univ + G Finset.univ := by
    obtain ⟨S₀, hS₀⟩ := hHne
    have hFS₀ : 0 ≤ F S₀ := hF0 ▸ hFmono (Finset.empty_subset S₀)
    have hGS₀ : 0 ≤ G S₀ := hG0 ▸ hGmono (Finset.empty_subset S₀)
    have hpos : 0 < F S₀ + G S₀ := by
      have hne : F S₀ - G S₀ ≠ 0 := hFG S₀ ▸ hS₀
      rcases lt_or_gt_of_ne hne with h | h <;> linarith
    have hFu : F S₀ ≤ F Finset.univ := hFmono (Finset.subset_univ S₀)
    have hGu : G S₀ ≤ G Finset.univ := hGmono (Finset.subset_univ S₀)
    linarith
  refine ⟨F, G, hF0, hG0, hFmono, hFsub, hGmono, hGmod, hFG, hL_pos, ?_⟩
  intro T s₁ hs₁ S_star hT R L η
  obtain ⟨t, htT, k, hle⟩ := corr_thresholding hFG hF0 hG0 hFsub hGmod.supermodular hFmono hGmono
    hs₁ S_star hL_pos hT
  refine ⟨t, htT, k, ?_⟩
  have hFS : F S_star = H S_star + G S_star := by linarith [hFG S_star]
  rw [hFS] at hle
  linarith

end SubgradientAnalysis

section PerIterationParameters

variable {V : Type*} [Fintype V]

/-- Averaged per-iteration greedy-vector bound for PGM on `[0, 1]^V` with `R = 2 * √|V|` and
`L = F univ + G univ > 0`: some rounded chain prefix achieves
`H S_hat ≤ (1 / T) ∑_{t < T} κ^t_F(S*) - (1 / T) ∑_{t < T} κ^t_G(S*) + R L / √T`,
corresponding to the harmonic mean of `F(S*) / κ^t_F(S*)` rather than the arithmetic mean. -/
theorem rmk_parameters_repaired [DecidableEq V] [Nonempty V] {H F G : Finset V → ℝ} {T : ℕ}
    (hH : ∀ S : Finset V, H S = F S - G S) (hF0 : F ∅ = 0) (hG0 : G ∅ = 0)
    (hFmono : Monotone F) (hGmono : Monotone G)
    {s₁ : EuclideanSpace ℝ V} (hs₁ : s₁ ∈ unitCube V) (S_star : Finset V)
    (hL_pos : 0 < F Finset.univ + G Finset.univ) (hT : 1 ≤ T) :
    let R : ℝ := 2 * Real.sqrt (Fintype.card V : ℝ)
    let L : ℝ := F Finset.univ + G Finset.univ
    let η : ℝ := R / (L * Real.sqrt (T : ℝ))
    let avgKF : ℝ := (∑ t ∈ Finset.range T,
      ∑ i ∈ S_star, greedyVec F (pgmOrder (pgmIterate H η s₁ t)) i) / (T : ℝ)
    let avgKG : ℝ := (∑ t ∈ Finset.range T,
      ∑ i ∈ S_star, greedyVec G (pgmOrder (pgmIterate H η s₁ t)) i) / (T : ℝ)
    ∃ t < T, ∃ k : Fin (Fintype.card V + 1),
      H (chainPrefix (pgmOrder (pgmIterate H η s₁ t)) k) ≤
        avgKF - avgKG + R * L / Real.sqrt (T : ℝ) := by
  intro R L η avgKF avgKG
  have hH0 : H ∅ = 0 := by rw [hH ∅, hF0, hG0, sub_zero]
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  let x : ℕ → EuclideanSpace ℝ V := pgmIterate H η s₁
  let g : ℕ → EuclideanSpace ℝ V := fun t ↦ WithLp.toLp 2 (greedyVec H (pgmOrder (x t)))
  have hstep : ∀ t < T, x (t + 1) = Metric.nearestPointProj (unitCube V) (x t - η • g t) := by
    intro t _; change pgmStep H η (x t) = _; rw [pgmStep_def, pgmStepWithOrder_def]
  have hg_norm : ∀ t < T, ‖g t‖ ≤ L := fun t _ ↦ by
    simpa only [hF0, hG0, sub_zero] using
      norm_toLp_greedyVec_sub_le hH hFmono hGmono (pgmOrder (x t))
  have havg := pgm_opt_avg_le (nonempty_unitCube V) (isClosed_unitCube V) (convex_unitCube V)
    (setIndicator_mem_unitCube S_star) (by positivity : 0 < R) hL_pos hT hstep
    (norm_sub_le_two_mul_sqrt_card hs₁ (setIndicator_mem_unitCube S_star)) hg_norm
  have hHeq : H = fun S ↦ F S - G S := funext hH
  have hdot : ∀ t, ⟪g t, x t - setIndicator S_star⟫_ℝ = lovaszExtension H (x t).ofLp -
      ((∑ i ∈ S_star, greedyVec F (pgmOrder (x t)) i) -
        (∑ i ∈ S_star, greedyVec G (pgmOrder (x t)) i)) := fun t ↦ by
    rw [inner_greedyVec_sub_indicator H (x t) S_star, hHeq]
    simp_rw [greedyVec_sub, Finset.sum_sub_distrib]
  simp_rw [hdot, Finset.sum_sub_distrib, sub_div] at havg
  obtain ⟨t, htT, htle⟩ := exists_le_avg_of_sum_div_le hT (fun t ↦ lovaszExtension H (x t).ofLp)
    (show _ ≤ avgKF - avgKG + R * L / Real.sqrt (T : ℝ) by dsimp only [avgKF, avgKG]; linarith)
  obtain ⟨k, hk⟩ := exists_chainPrefix_le_lovaszExtension hH0 (pgmIterate_mem_unitCube H η hs₁ t)
    (pgmOrder_antitone (x t))
  exact ⟨t, htT, k, hk.trans htle⟩

/-- Harmonic-mean form of `rmk_parameters_repaired`: when `F S_star > 0` and `G S_star > 0`,
letting `α_harm` be the harmonic mean of `F(S*) / κ^t_F(S*)` and `β_T` the arithmetic mean of
`κ^t_G(S*) / G(S*)` gives `H S_hat ≤ α_harm⁻¹ * F S_star - β_T * G S_star + R * L / √T`. -/
theorem rmk_parameters_harmonic_form [DecidableEq V] [Nonempty V] {H F G : Finset V → ℝ} {T : ℕ}
    (hH : ∀ S : Finset V, H S = F S - G S) (hF0 : F ∅ = 0) (hG0 : G ∅ = 0)
    (hFmono : Monotone F) (hGmono : Monotone G)
    {s₁ : EuclideanSpace ℝ V} (hs₁ : s₁ ∈ unitCube V) (S_star : Finset V)
    (hFS_pos : 0 < F S_star) (hGS_pos : 0 < G S_star)
    (hL_pos : 0 < F Finset.univ + G Finset.univ) (hT : 1 ≤ T) :
    let R : ℝ := 2 * Real.sqrt (Fintype.card V : ℝ)
    let L : ℝ := F Finset.univ + G Finset.univ
    let η : ℝ := R / (L * Real.sqrt (T : ℝ))
    let α_harm : ℝ :=
      ((∑ t ∈ Finset.range T,
        (∑ i ∈ S_star, greedyVec F (pgmOrder (pgmIterate H η s₁ t)) i) / F S_star) / (T : ℝ))⁻¹
    let β_T : ℝ :=
      (∑ t ∈ Finset.range T,
        (∑ i ∈ S_star, greedyVec G (pgmOrder (pgmIterate H η s₁ t)) i) / G S_star) / (T : ℝ)
    ∃ t < T, ∃ k : Fin (Fintype.card V + 1),
      H (chainPrefix (pgmOrder (pgmIterate H η s₁ t)) k) ≤
        α_harm⁻¹ * F S_star - β_T * G S_star + R * L / Real.sqrt (T : ℝ) := by
  intro R L η α_harm β_T
  obtain ⟨t, htT, k, hle⟩ :=
    rmk_parameters_repaired hH hF0 hG0 hFmono hGmono hs₁ S_star hL_pos hT
  have h1 : α_harm⁻¹ * F S_star = (∑ t ∈ Finset.range T,
      ∑ i ∈ S_star, greedyVec F (pgmOrder (pgmIterate H η s₁ t)) i) / (T : ℝ) := by
    dsimp only [α_harm]
    rw [inv_inv, ← Finset.sum_div, div_right_comm, div_mul_cancel₀ _ hFS_pos.ne']
  have h2 : β_T * G S_star = (∑ t ∈ Finset.range T,
      ∑ i ∈ S_star, greedyVec G (pgmOrder (pgmIterate H η s₁ t)) i) / (T : ℝ) := by
    dsimp only [β_T]; rw [← Finset.sum_div, div_right_comm, div_mul_cancel₀ _ hGS_pos.ne']
  exact ⟨t, htT, k, by linarith⟩

private def rmkCexFInt (S : Finset (Fin 3)) : ℤ :=
  if 0 ∈ S then if 1 ∈ S then if 2 ∈ S then 10020 else 10002 else if 2 ∈ S then 10001 else 10000
  else if 1 ∈ S then if 2 ∈ S then 10001 else 1000 else if 2 ∈ S then 10000 else 0

private def rmkCexGInt (S : Finset (Fin 3)) : ℤ :=
  if 0 ∈ S then if 1 ∈ S then if 2 ∈ S then 10015 else 10004 else if 2 ∈ S then 10001 else 9800
  else if 1 ∈ S then if 2 ∈ S then 10000 else 1 else if 2 ∈ S then 9800 else 0

private def rmkCexF (S : Finset (Fin 3)) : ℝ := (rmkCexFInt S : ℝ)
private def rmkCexG (S : Finset (Fin 3)) : ℝ := (rmkCexGInt S : ℝ)
private def rmkCexH (S : Finset (Fin 3)) : ℝ := rmkCexF S - rmkCexG S

private def rmkCexOrdEven : Fin (Fintype.card (Fin 3)) ≃ Fin 3 :=
  (finCongr (Fintype.card_fin 3)).trans
    { toFun := ![0, 2, 1], invFun := ![0, 2, 1], left_inv := by decide, right_inv := by decide }

private def rmkCexOrdOdd : Fin (Fintype.card (Fin 3)) ≃ Fin 3 :=
  (finCongr (Fintype.card_fin 3)).trans
    { toFun := ![2, 0, 1], invFun := ![1, 2, 0], left_inv := by decide, right_inv := by decide }

private lemma rmkCex_basic :
    Monotone rmkCexF ∧ Monotone rmkCexG ∧
    IsWeaklyDRSubmodular rmkCexF (1 / 10000 : ℝ) ∧ IsWeaklyDRSupermodular rmkCexG (1 / 9800 : ℝ) ∧
    (∀ S : Finset (Fin 3), rmkCexH ({0, 1} : Finset (Fin 3)) ≤ rmkCexH S) ∧
    (∀ k : Fin (Fintype.card (Fin 3) + 1), 0 ≤ rmkCexH (chainPrefix rmkCexOrdEven k)) ∧
    (∀ k : Fin (Fintype.card (Fin 3) + 1), 0 ≤ rmkCexH (chainPrefix rmkCexOrdOdd k)) := by
  have hmF : ∀ A B : Finset (Fin 3), A ⊆ B → rmkCexFInt A ≤ rmkCexFInt B := by decide
  have hmG : ∀ A B : Finset (Fin 3), A ⊆ B → rmkCexGInt A ≤ rmkCexGInt B := by decide
  have hwF : ∀ A B : Finset (Fin 3), ∀ i : Fin 3, A ⊆ B → i ∉ B →
      rmkCexFInt (insert i B) - rmkCexFInt B ≤
        10000 * (rmkCexFInt (insert i A) - rmkCexFInt A) := by decide
  have hwG : ∀ A B : Finset (Fin 3), ∀ i : Fin 3, A ⊆ B → i ∉ B →
      rmkCexGInt (insert i A) - rmkCexGInt A ≤
        9800 * (rmkCexGInt (insert i B) - rmkCexGInt B) := by decide
  have hmin : ∀ S : Finset (Fin 3),
      rmkCexFInt {0, 1} - rmkCexGInt {0, 1} ≤ rmkCexFInt S - rmkCexGInt S := by decide
  have hpe : ∀ k : Fin (Fintype.card (Fin 3) + 1), 0 ≤
      rmkCexFInt (chainPrefix rmkCexOrdEven k) -
        rmkCexGInt (chainPrefix rmkCexOrdEven k) := by decide
  have hpo : ∀ k : Fin (Fintype.card (Fin 3) + 1), 0 ≤
      rmkCexFInt (chainPrefix rmkCexOrdOdd k) - rmkCexGInt (chainPrefix rmkCexOrdOdd k) := by decide
  refine ⟨fun A B hAB ↦ Int.cast_le.mpr (hmF A B hAB), fun A B hAB ↦ Int.cast_le.mpr (hmG A B hAB),
    isWeaklyDRSubmodular_iff.mpr ⟨by norm_num, fun A B i hAB hiB ↦ ?_⟩,
    isWeaklyDRSupermodular_iff.mpr ⟨by norm_num, fun A B i hAB hiB ↦ ?_⟩,
    fun S ↦ by dsimp only [rmkCexH, rmkCexF, rmkCexG]; exact_mod_cast hmin S,
    fun k ↦ by dsimp only [rmkCexH, rmkCexF, rmkCexG]; exact_mod_cast hpe k,
    fun k ↦ by dsimp only [rmkCexH, rmkCexF, rmkCexG]; exact_mod_cast hpo k⟩
  · have h1 : rmkCexF (insert i B) - rmkCexF B ≤ 10000 * (rmkCexF (insert i A) - rmkCexF A) := by
      dsimp only [rmkCexF]; exact_mod_cast hwF A B i hAB hiB
    rw [marginalReturn_def, marginalReturn_def]; linarith
  · have h1 : rmkCexG (insert i A) - rmkCexG A ≤ 9800 * (rmkCexG (insert i B) - rmkCexG B) := by
      dsimp only [rmkCexG]; exact_mod_cast hwG A B i hAB hiB
    rw [marginalReturn_def, marginalReturn_def]; linarith

private lemma rmkCex_greedy_vals :
    (greedyVec rmkCexH rmkCexOrdEven 0 = 200 ∧ greedyVec rmkCexH rmkCexOrdEven 1 = 5 ∧
      greedyVec rmkCexH rmkCexOrdEven 2 = -200) ∧
    (greedyVec rmkCexH rmkCexOrdOdd 0 = -200 ∧ greedyVec rmkCexH rmkCexOrdOdd 1 = 5 ∧
      greedyVec rmkCexH rmkCexOrdOdd 2 = 200) ∧
    (∑ i ∈ ({0, 1} : Finset (Fin 3)), greedyVec rmkCexF rmkCexOrdEven i = 10019) ∧
    (∑ i ∈ ({0, 1} : Finset (Fin 3)), greedyVec rmkCexF rmkCexOrdOdd i = 20) ∧
    (∑ i ∈ ({0, 1} : Finset (Fin 3)), greedyVec rmkCexG rmkCexOrdEven i = 9814) ∧
    (∑ i ∈ ({0, 1} : Finset (Fin 3)), greedyVec rmkCexG rmkCexOrdOdd i = 215) := by
  have hval : ∀ (f : Finset (Fin 3) → ℤ) (g : Finset (Fin 3) → ℝ), (∀ S, g S = (f S : ℝ)) →
      ∀ (σ : Fin (Fintype.card (Fin 3)) ≃ Fin 3) (e : Fin 3) (v : ℤ),
      marginalReturn f e (chainPrefix σ (σ.symm e).castSucc) = v →
      greedyVec g σ e = (v : ℝ) := fun f g hfg σ e v hv ↦ by
    rw [greedyVec_apply, marginalReturn_def, hfg, hfg, ← hv, marginalReturn_def]; push_cast; rfl
  have hF := hval rmkCexFInt rmkCexF fun _ ↦ rfl; have hG := hval rmkCexGInt rmkCexG fun _ ↦ rfl
  have hH := hval (fun S ↦ rmkCexFInt S - rmkCexGInt S) rmkCexH fun S ↦ by
    dsimp only [rmkCexH, rmkCexF, rmkCexG]; push_cast; rfl
  have hp : (0 : Fin 3) ≠ 1 := by decide
  refine ⟨⟨hH rmkCexOrdEven 0 200 (by decide), hH rmkCexOrdEven 1 5 (by decide),
      by simpa using hH rmkCexOrdEven 2 (-200) (by decide)⟩,
    ⟨by simpa using hH rmkCexOrdOdd 0 (-200) (by decide), hH rmkCexOrdOdd 1 5 (by decide),
      hH rmkCexOrdOdd 2 200 (by decide)⟩,
    by rw [Finset.sum_pair hp, hF rmkCexOrdEven 0 10000 (by decide),
        hF rmkCexOrdEven 1 19 (by decide)]; norm_num,
    by rw [Finset.sum_pair hp, hF rmkCexOrdOdd 0 1 (by decide),
        hF rmkCexOrdOdd 1 19 (by decide)]; norm_num,
    by rw [Finset.sum_pair hp, hG rmkCexOrdEven 0 9800 (by decide),
        hG rmkCexOrdEven 1 14 (by decide)]; norm_num,
    by rw [Finset.sum_pair hp, hG rmkCexOrdOdd 0 201 (by decide),
        hG rmkCexOrdOdd 1 14 (by decide)]; norm_num⟩

private lemma sum_alt_two_mul (a b : ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range (2 * n), (if t % 2 = 0 then a else b) = (n : ℝ) * (a + b) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    simp only [show (2 * m) % 2 = 0 by omega, ↓reduceIte, show (2 * m + 1) % 2 ≠ 0 by omega,
      Nat.cast_add, Nat.cast_one]; ring

/-- Counterexample to the arithmetic-mean per-iteration parameter bound: there exist normalized
monotone `F` (`(1/10000)`-weakly DR-submodular) and `G` (`(1/9800)`-weakly DR-supermodular) on
`Fin 3`, with `H = F - G`, minimizer `S_star = {0, 1}`, `T = 400`, `R = 2 √3`,
`L = F univ + G univ = 20035`, `η = R / (L √T)`, and `s₁ ∈ [0, 1]^3`, such that along the exact
PGM iterates every chain prefix satisfies `H (chainPrefix (pgmOrder (pgmIterate H η s₁ t)) k) ≥ 0`,
while the arithmetic-mean upper bound `F(S*)/α_T - β_T G(S*) + R L / √T` is strictly negative. -/
theorem rmk_parameters_counterexample :
    ∃ (F G H : Finset (Fin 3) → ℝ) (α β : ℝ) (S_star : Finset (Fin 3))
      (s₁ : EuclideanSpace ℝ (Fin 3)) (T : ℕ),
      (∀ S, H S = F S - G S) ∧ F ∅ = 0 ∧ G ∅ = 0 ∧ Monotone F ∧ Monotone G ∧
      IsWeaklyDRSubmodular F α ∧ IsWeaklyDRSupermodular G β ∧
      (∀ S, H S_star ≤ H S) ∧ s₁ ∈ unitCube (Fin 3) ∧ 1 ≤ T ∧
      let R : ℝ := 2 * Real.sqrt (Fintype.card (Fin 3) : ℝ)
      let L : ℝ := F Finset.univ + G Finset.univ
      let η : ℝ := R / (L * Real.sqrt (T : ℝ))
      ‖s₁ - setIndicator S_star‖ ≤ R ∧
      let α_T : ℝ := (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        F S_star / (∑ i ∈ S_star, greedyVec F (pgmOrder (pgmIterate H η s₁ t)) i)
      let β_T : ℝ := (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        (∑ i ∈ S_star, greedyVec G (pgmOrder (pgmIterate H η s₁ t)) i) / G S_star
      0 < α_T ∧ 0 < β_T ∧
      ∀ t < T, ∀ k : Fin (Fintype.card (Fin 3) + 1),
        F S_star / α_T - β_T * G S_star + R * L / Real.sqrt (T : ℝ) <
          H (chainPrefix (pgmOrder (pgmIterate H η s₁ t)) k) := by
  let T : ℕ := 400; let R : ℝ := 2 * Real.sqrt (Fintype.card (Fin 3) : ℝ)
  let L : ℝ := rmkCexF Finset.univ + rmkCexG Finset.univ; let η : ℝ := R / (L * Real.sqrt (T : ℝ))
  let sEven : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2 + 100 * η, 0, 1 / 2 - 100 * η]
  let sOdd : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2 - 100 * η, 0, 1 / 2 + 100 * η]
  have hL_eq : L = 20035 := by dsimp only [L]; norm_num [rmkCexF, rmkCexG, rmkCexFInt, rmkCexGInt]
  have hsqrt400 : Real.sqrt (T : ℝ) = 20 := by
    rw [show (T : ℝ) = 20 ^ 2 by norm_num [T], Real.sqrt_sq (by norm_num)]
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_lt : Real.sqrt 3 < 2 := by
    simpa [Real.sqrt_sq] using Real.sqrt_lt_sqrt (by norm_num) (show (3 : ℝ) < 2 ^ 2 by norm_num)
  have hR_eq : R = 2 * Real.sqrt 3 := by dsimp only [R]; norm_num
  have hη_pos : 0 < η := by dsimp only [η]; rw [hR_eq, hL_eq, hsqrt400]; positivity
  have hη_lt : 100 * η < 1 / 4 := by dsimp only [η]; rw [hR_eq, hL_eq, hsqrt400]; nlinarith
  have hsEven_cube : sEven ∈ unitCube (Fin 3) := fun i ↦ by
    fin_cases i <;> [change 0 ≤ 1 / 2 + 100 * η ∧ 1 / 2 + 100 * η ≤ 1;
      change 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1; change 0 ≤ 1 / 2 - 100 * η ∧ 1 / 2 - 100 * η ≤ 1] <;>
      constructor <;> linarith
  have hord : ∀ (s : EuclideanSpace ℝ (Fin 3)) (σ : Fin (Fintype.card (Fin 3)) ≃ Fin 3),
      s (σ 1) < s (σ 0) → s (σ 2) < s (σ 0) → s (σ 2) < s (σ 1) → pgmOrder s = σ :=
    fun s σ h01 h02 h12 ↦ pgmOrder_eq_of_strictAnti fun i j hij ↦ by
      have hij' : i.val < j.val := hij
      fin_cases i <;> fin_cases j <;> first | exact absurd hij' (by decide) | assumption
  have hordEven : pgmOrder sEven = rmkCexOrdEven := hord sEven rmkCexOrdEven
    (by change (1 / 2 - 100 * η : ℝ) < 1 / 2 + 100 * η; linarith)
    (by change (0 : ℝ) < 1 / 2 + 100 * η; linarith) (by change (0 : ℝ) < 1 / 2 - 100 * η; linarith)
  have hordOdd : pgmOrder sOdd = rmkCexOrdOdd := hord sOdd rmkCexOrdOdd
    (by change (1 / 2 - 100 * η : ℝ) < 1 / 2 + 100 * η; linarith)
    (by change (0 : ℝ) < 1 / 2 + 100 * η; linarith) (by change (0 : ℝ) < 1 / 2 - 100 * η; linarith)
  obtain ⟨⟨he0, he1, he2⟩, ⟨ho0, ho1, ho2⟩, hF_even, hF_odd, hG_even, hG_odd⟩ := rmkCex_greedy_vals
  have hclamp : ∀ x y : ℝ, (0 ≤ y ∧ y ≤ 1 ∧ x = y) ∨ (x ≤ 0 ∧ y = 0) → max 0 (min 1 x) = y := by
    rintro x y (⟨hy0, hy1, rfl⟩ | ⟨hx0, rfl⟩) <;>
      [rw [min_eq_right hy1, max_eq_right hy0]; rw [min_eq_right (by linarith), max_eq_left hx0]]
  have hstepEven : pgmStep rmkCexH η sEven = sOdd := by
    rw [pgmStep_def, hordEven, pgmStepWithOrder_def]; apply PiLp.ext; intro i
    rw [nearestPointProj_unitCube_apply]; fin_cases i
    · exact hclamp _ (1 / 2 - 100 * η) (Or.inl ⟨by linarith, by linarith,
        by change (1 / 2 + 100 * η) - η * greedyVec rmkCexH rmkCexOrdEven 0 = _; rw [he0]; ring⟩)
    · exact hclamp _ 0 (Or.inr ⟨by
        change 0 - η * greedyVec rmkCexH rmkCexOrdEven 1 ≤ 0; rw [he1]; linarith, rfl⟩)
    · exact hclamp _ (1 / 2 + 100 * η) (Or.inl ⟨by linarith, by linarith,
        by change (1 / 2 - 100 * η) - η * greedyVec rmkCexH rmkCexOrdEven 2 = _; rw [he2]; ring⟩)
  have hstepOdd : pgmStep rmkCexH η sOdd = sEven := by
    rw [pgmStep_def, hordOdd, pgmStepWithOrder_def]; apply PiLp.ext; intro i
    rw [nearestPointProj_unitCube_apply]; fin_cases i
    · exact hclamp _ (1 / 2 + 100 * η) (Or.inl ⟨by linarith, by linarith,
        by change (1 / 2 - 100 * η) - η * greedyVec rmkCexH rmkCexOrdOdd 0 = _; rw [ho0]; ring⟩)
    · exact hclamp _ 0 (Or.inr ⟨by
        change 0 - η * greedyVec rmkCexH rmkCexOrdOdd 1 ≤ 0; rw [ho1]; linarith, rfl⟩)
    · exact hclamp _ (1 / 2 - 100 * η) (Or.inl ⟨by linarith, by linarith,
        by change (1 / 2 + 100 * η) - η * greedyVec rmkCexH rmkCexOrdOdd 2 = _; rw [ho2]; ring⟩)
  have hiter : ∀ t : ℕ, pgmIterate rmkCexH η sEven t = if t % 2 = 0 then sEven else sOdd :=
    fun t ↦ by induction t with
    | zero => simp
    | succ k ih =>
      rw [pgmIterate_succ, ih]; by_cases hk : k % 2 = 0
      · simp [hk, show (k + 1) % 2 ≠ 0 by omega, hstepEven]
      · simp [hk, show (k + 1) % 2 = 0 by omega, hstepOdd]
  obtain ⟨hmF, hmG, hwF, hwG, hmin, hpe, hpo⟩ := rmkCex_basic
  refine ⟨rmkCexF, rmkCexG, rmkCexH, 1 / 10000, 1 / 9800, {0, 1}, sEven, T,
    fun _ ↦ rfl, by norm_num [rmkCexF, rmkCexFInt], by norm_num [rmkCexG, rmkCexGInt],
    hmF, hmG, hwF, hwG, hmin, hsEven_cube, by norm_num [T],
    norm_sub_le_two_mul_sqrt_card hsEven_cube (setIndicator_mem_unitCube {0, 1}), ?_⟩
  have hF01 : rmkCexF ({0, 1} : Finset (Fin 3)) = 10002 := by norm_num [rmkCexF, rmkCexFInt]
  have hG01 : rmkCexG ({0, 1} : Finset (Fin 3)) = 10004 := by norm_num [rmkCexG, rmkCexGInt]
  have hαT_eq : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, rmkCexF ({0, 1} : Finset (Fin 3)) /
        (∑ i ∈ ({0, 1} : Finset (Fin 3)),
          greedyVec rmkCexF (pgmOrder (pgmIterate rmkCexH η sEven t)) i) =
      (1 / 2 : ℝ) * (10002 / 10019 + 10002 / 20) := by
    rw [show ∑ t ∈ Finset.range T, _ = ∑ t ∈ Finset.range (2 * 200),
          if t % 2 = 0 then (10002 : ℝ) / 10019 else (10002 : ℝ) / 20 from
      Finset.sum_congr rfl fun t _ ↦ by
        rw [hiter t, hF01]; split_ifs <;> [rw [hordEven, hF_even]; rw [hordOdd, hF_odd]],
      sum_alt_two_mul]; dsimp only [T]; norm_num
  have hβT_eq : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      (∑ i ∈ ({0, 1} : Finset (Fin 3)),
        greedyVec rmkCexG (pgmOrder (pgmIterate rmkCexH η sEven t)) i) /
        rmkCexG ({0, 1} : Finset (Fin 3)) = (1 / 2 : ℝ) * (9814 / 10004 + 215 / 10004) := by
    rw [show ∑ t ∈ Finset.range T, _ = ∑ t ∈ Finset.range (2 * 200),
          if t % 2 = 0 then (9814 : ℝ) / 10004 else (215 : ℝ) / 10004 from
      Finset.sum_congr rfl fun t _ ↦ by
        rw [hiter t, hG01]; split_ifs <;> [rw [hordEven, hG_even]; rw [hordOdd, hG_odd]],
      sum_alt_two_mul]; dsimp only [T]; norm_num
  refine ⟨by rw [hαT_eq]; norm_num, by rw [hβT_eq]; norm_num, fun t _ k ↦ ?_⟩
  have hH_nn : 0 ≤ rmkCexH (chainPrefix (pgmOrder (pgmIterate rmkCexH η sEven t)) k) := by
    rw [hiter t]; split_ifs <;> [rw [hordEven]; rw [hordOdd]] <;> [exact hpe k; exact hpo k]
  refine lt_of_lt_of_le ?_ hH_nn
  change rmkCexF {0, 1} / _ - _ * rmkCexG {0, 1} + R * L / Real.sqrt (T : ℝ) < 0
  rw [hαT_eq, hβT_eq, hF01, hG01, hR_eq, hL_eq, hsqrt400]; nlinarith

end PerIterationParameters

section TightnessProposition

/-- The `(α, 1)`-weakly DR-modular function `F` in the tightness construction. -/
noncomputable def tightnessF (d : ℕ) (α β : ℝ) (S : Finset (Fin (d + 1))) : ℝ :=
  if (0 : Fin (d + 1)) ∈ S then (S.card : ℝ) + ((d + 1 : ℕ) : ℝ) / β - 1 else α * (S.card : ℝ)

theorem tightnessF_def (d : ℕ) (α β : ℝ) (S : Finset (Fin (d + 1))) :
    tightnessF d α β S = if (0 : Fin (d + 1)) ∈ S then (S.card : ℝ) + ((d + 1 : ℕ) : ℝ) / β - 1
      else α * (S.card : ℝ) := by rfl

/-- The `(1, β)`-weakly DR-modular function `G` in the tightness construction. -/
noncomputable def tightnessG (d : ℕ) (β : ℝ) (S : Finset (Fin (d + 1))) : ℝ :=
  if (0 : Fin (d + 1)) ∈ S then (S.card : ℝ) + ((d + 1 : ℕ) : ℝ) / β - 1 else β⁻¹ * (S.card : ℝ)

theorem tightnessG_def (d : ℕ) (β : ℝ) (S : Finset (Fin (d + 1))) :
    tightnessG d β S = if (0 : Fin (d + 1)) ∈ S then (S.card : ℝ) + ((d + 1 : ℕ) : ℝ) / β - 1
      else β⁻¹ * (S.card : ℝ) := by rfl

private lemma marginalReturn_tightness_gen {d : ℕ} {c β : ℝ} {i : Fin (d + 1)}
    {S : Finset (Fin (d + 1))} (hi : i ∉ S) :
    marginalReturn (fun T : Finset (Fin (d + 1)) ↦
        if (0 : Fin (d + 1)) ∈ T then (T.card : ℝ) + ((d + 1 : ℕ) : ℝ) / β - 1
        else c * (T.card : ℝ)) i S =
      if i = 0 then ((d + 1 : ℕ) : ℝ) / β + (1 - c) * (S.card : ℝ)
      else if (0 : Fin (d + 1)) ∈ S then 1 else c := by
  rw [marginalReturn_def, Finset.card_insert_of_notMem hi]; push_cast
  by_cases hi0 : i = 0
  · subst hi0; simp only [Finset.mem_insert_self, ↓reduceIte, hi]; ring
  · by_cases h0S : (0 : Fin (d + 1)) ∈ S
    · simp only [hi0, ↓reduceIte, h0S, Finset.mem_insert_of_mem h0S]; ring
    · have h0ins : (0 : Fin (d + 1)) ∉ insert i S := by simp [Finset.mem_insert, Ne.symm hi0, h0S]
      simp only [hi0, ↓reduceIte, h0S, h0ins]; ring

private lemma tightness_props_of_param {d : ℕ} {c β α_sub β_sup : ℝ} (hc0 : 0 < c)
    (hα_pos : 0 < α_sub) (hβ_pos : 0 < β_sup)
    (hm0 : ∀ s : ℝ, 0 ≤ s → s ≤ ((d + 1 : ℕ) : ℝ) → 0 ≤ ((d + 1 : ℕ) : ℝ) / β + (1 - c) * s)
    (hsub0 : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ ((d + 1 : ℕ) : ℝ) →
      α_sub * (((d + 1 : ℕ) : ℝ) / β + (1 - c) * b) ≤ ((d + 1 : ℕ) : ℝ) / β + (1 - c) * a)
    (hsub1 : α_sub ≤ 1) (hsubc : α_sub ≤ c)
    (hsup0 : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ ((d + 1 : ℕ) : ℝ) →
      ((d + 1 : ℕ) : ℝ) / β + (1 - c) * a ≤ β_sup⁻¹ * (((d + 1 : ℕ) : ℝ) / β + (1 - c) * b))
    (hsup1 : β_sup ≤ 1) (hsupc : c ≤ β_sup⁻¹) :
    let f : Finset (Fin (d + 1)) → ℝ := fun T ↦
      if (0 : Fin (d + 1)) ∈ T then (T.card : ℝ) + ((d + 1 : ℕ) : ℝ) / β - 1 else c * (T.card : ℝ)
    Monotone f ∧ IsWeaklyDRModular f α_sub β_sup := by
  intro f
  have hcardU : ∀ S : Finset (Fin (d + 1)), (S.card : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := fun S ↦ by
    exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin (d + 1))
  have hm_nn : ∀ ⦃i : Fin (d + 1)⦄ ⦃S : Finset (Fin (d + 1))⦄, i ∉ S → 0 ≤ marginalReturn f i S :=
    fun i S hi ↦ by
      rw [marginalReturn_tightness_gen hi]; split_ifs
      exacts [hm0 _ (Nat.cast_nonneg _) (hcardU S), zero_le_one, hc0.le]
  refine ⟨fun A B hAB ↦ ?_, isWeaklyDRModular_iff.mpr
    ⟨isWeaklyDRSubmodular_iff.mpr ⟨hα_pos, fun A B i hAB hiB ↦ ?_⟩,
      isWeaklyDRSupermodular_iff.mpr ⟨hβ_pos, fun A B i hAB hiB ↦ ?_⟩⟩⟩
  · have hdiff : ∀ C : Finset (Fin (d + 1)), Disjoint A C → f A ≤ f (A ∪ C) := fun C ↦ by
      induction C using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hdisj
        have hstep := hm_nn (show a ∉ A ∪ s by
          simp [Finset.disjoint_right.mp hdisj (Finset.mem_insert_self a s), ha])
        rw [marginalReturn_def, sub_nonneg] at hstep
        rw [show A ∪ insert a s = insert a (A ∪ s) by ext x; simp]
        exact (ih (hdisj.mono_right (Finset.subset_insert a s))).trans hstep
    rw [← Finset.union_sdiff_of_subset hAB]; exact hdiff (B \ A) Finset.disjoint_sdiff
  · rw [marginalReturn_tightness_gen hiB, marginalReturn_tightness_gen (fun h ↦ hiB (hAB h))]
    by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte]
      exact hsub0 _ _ (Nat.cast_nonneg _) (by exact_mod_cast Finset.card_le_card hAB) (hcardU B)
    · simp only [hi0, ↓reduceIte]
      by_cases h0A : (0 : Fin (d + 1)) ∈ A <;> by_cases h0B : (0 : Fin (d + 1)) ∈ B
      · simp [h0A, h0B, hsub1]
      · exact absurd (hAB h0A) h0B
      · simp [h0A, h0B, hsubc]
      · simp only [h0A, h0B, ↓reduceIte]; linarith [mul_le_mul_of_nonneg_right hsub1 hc0.le]
  · rw [marginalReturn_tightness_gen hiB, marginalReturn_tightness_gen (fun h ↦ hiB (hAB h))]
    by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte]
      have hcardAB : (A.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_le_card hAB
      exact (le_inv_mul_iff₀ hβ_pos).mp (hsup0 _ _ (Nat.cast_nonneg _) hcardAB (hcardU B))
    · simp only [hi0, ↓reduceIte]
      by_cases h0A : (0 : Fin (d + 1)) ∈ A <;> by_cases h0B : (0 : Fin (d + 1)) ∈ B
      · simp [h0A, h0B, hsup1]
      · exact absurd (hAB h0A) h0B
      · simp only [h0A, h0B, ↓reduceIte]
        exact (mul_le_mul_of_nonneg_left hsupc hβ_pos.le).trans_eq (mul_inv_cancel₀ hβ_pos.ne')
      · simp only [h0A, h0B, ↓reduceIte]; linarith [mul_le_mul_of_nonneg_right hsup1 hc0.le]

/-- Tightness of the PGM approximation guarantee:
`F = tightnessF d α β` is monotone `(α, 1)`-WDR-modular, `G = tightnessG d β` is monotone
`(1, β)`-WDR-modular, PGM started at `setIndicator {0}` stays fixed with
`H S_hat = α⁻¹ * F S_star - β * G S_star = 0`, and `H S_star < 0` when `α * β < 1`. -/
theorem ex_tightness_result {d : ℕ} (hd : 1 ≤ d) {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    let F := tightnessF d α β; let G := tightnessG d β
    let H : Finset (Fin (d + 1)) → ℝ := fun S ↦ F S - G S
    let S_star : Finset (Fin (d + 1)) := Finset.univ.erase 0
    let s₁ : EuclideanSpace ℝ (Fin (d + 1)) := setIndicator ({0} : Finset (Fin (d + 1)))
    F ∅ = 0 ∧ G ∅ = 0 ∧ Monotone F ∧ Monotone G ∧
    IsWeaklyDRModular F α 1 ∧ IsWeaklyDRModular G 1 β ∧
    (∀ S, H S_star ≤ H S) ∧ (∀ η t, pgmIterate H η s₁ t = s₁) ∧
    (∀ η t (k : Fin (Fintype.card (Fin (d + 1)) + 1)),
      H (chainPrefix (pgmOrder (pgmIterate H η s₁ t)) k) = 0 ∧
      H (chainPrefix (pgmOrder (pgmIterate H η s₁ t)) k) = α⁻¹ * F S_star - β * G S_star) ∧
    (α * β < 1 → H S_star < 0) := by
  intro F G H S_star s₁
  have hF0 : F ∅ = 0 := by simp [F, tightnessF_def]
  have hG0 : G ∅ = 0 := by simp [G, tightnessG_def]
  have hH_zero : ∀ S : Finset (Fin (d + 1)), (0 : Fin (d + 1)) ∈ S → H S = 0 := fun S h0 ↦ by
    simp [H, F, G, tightnessF_def, tightnessG_def, h0]
  have hH_out : ∀ S : Finset (Fin (d + 1)), (0 : Fin (d + 1)) ∉ S →
      H S = (α - β⁻¹) * (S.card : ℝ) := fun S h0 ↦ by
    simp only [H, F, G, tightnessF_def, tightnessG_def, h0, ↓reduceIte]; ring
  have hSstar_out : (0 : Fin (d + 1)) ∉ S_star := Finset.notMem_erase 0 Finset.univ
  have hSstar_card : S_star.card = d := by
    simp [S_star, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (d + 1)))]
  have hβinv_ge : 1 ≤ β⁻¹ := (one_le_inv₀ hβ0).mpr hβ1
  have hd_div : ((d + 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) / β :=
    (le_div_iff₀ hβ0).mpr (by
      simpa using mul_le_mul_of_nonneg_left hβ1 (Nat.cast_nonneg (α := ℝ) (d + 1)))
  have hopt : ∀ S : Finset (Fin (d + 1)), H S_star ≤ H S := fun S ↦ by
    rw [hH_out S_star hSstar_out, hSstar_card]
    by_cases h0S : (0 : Fin (d + 1)) ∈ S
    · rw [hH_zero S h0S]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hα1.trans hβinv_ge]) (Nat.cast_nonneg _)
    · rw [hH_out S h0S]
      have hsub : S ⊆ S_star := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun h ↦ h0S (h ▸ hx), Finset.mem_univ x⟩
      have hcard : (S.card : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans_eq hSstar_card
      exact mul_le_mul_of_nonpos_left hcard (by linarith [hα1.trans hβinv_ge])
  have hord0 : pgmOrder s₁ 0 = 0 := by
    by_contra hne; have hle := pgmOrder_antitone s₁ (Fin.zero_le ((pgmOrder s₁).symm 0))
    rw [Function.comp_apply, Function.comp_apply, (pgmOrder s₁).apply_symm_apply 0] at hle
    change setIndicator ({0} : Finset (Fin (d + 1))) 0 ≤
      setIndicator ({0} : Finset (Fin (d + 1))) (pgmOrder s₁ 0) at hle
    simp only [setIndicator_apply, Finset.mem_singleton, ↓reduceIte, hne] at hle; linarith
  have hpref_zero : ∀ k : Fin (Fintype.card (Fin (d + 1)) + 1),
      H (chainPrefix (pgmOrder s₁) k) = 0 := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simp [chainPrefix_zero, H, hF0, hG0]
    · apply hH_zero; rw [mem_chainPrefix_iff]
      have hsymm : (pgmOrder s₁).symm 0 = 0 := by rw [Equiv.symm_apply_eq]; exact hord0.symm
      simpa [hsymm] using Nat.pos_of_ne_zero (fun h ↦ hk (Fin.ext h))
  have hgreedy_zero : greedyVec H (pgmOrder s₁) = 0 := by
    ext e; obtain ⟨i, rfl⟩ := (pgmOrder s₁).surjective e
    rw [greedyVec_sigma, hpref_zero, hpref_zero, sub_self]; rfl
  have hiter_fix : ∀ η t, pgmIterate H η s₁ t = s₁ := fun η t ↦ by
    induction t with | zero => rfl | succ k ih =>
      rw [pgmIterate_succ, ih, pgmStep_def, pgmStepWithOrder_def, hgreedy_zero,
        show WithLp.toLp 2 (0 : Fin (d + 1) → ℝ) = (0 : EuclideanSpace ℝ (Fin (d + 1))) from rfl,
        smul_zero, sub_zero]
      exact Metric.nearestPointProj_of_mem (setIndicator_mem_unitCube ({0} : Finset (Fin (d + 1))))
  have hrhs_zero : α⁻¹ * F S_star - β * G S_star = 0 := by
    simp only [F, G, tightnessF_def, tightnessG_def, hSstar_out, ↓reduceIte]
    rw [← mul_assoc, inv_mul_cancel₀ hα0.ne', ← mul_assoc, mul_inv_cancel₀ hβ0.ne']; ring
  have hG_ge : ∀ s : ℝ, s ≤ ((d + 1 : ℕ) : ℝ) →
      ((d + 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) / β + (1 - β⁻¹) * s := fun s hs ↦ by
    rw [show ((d + 1 : ℕ) : ℝ) / β + (1 - β⁻¹) * s =
      ((d + 1 : ℕ) : ℝ) + (β⁻¹ - 1) * (((d + 1 : ℕ) : ℝ) - s) by rw [div_eq_mul_inv]; ring]
    exact le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr hβinv_ge) (sub_nonneg.mpr hs))
  obtain ⟨hFm, hFw⟩ := tightness_props_of_param (d := d) (β := β) hα0 hα0 one_pos
    (fun s hs _ ↦ add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hα1) hs))
    (fun a b ha _ hb ↦ by
      have hBM : (1 - α) * b ≤ (1 - α) * (((d + 1 : ℕ) : ℝ) / β) :=
        mul_le_mul_of_nonneg_left (hb.trans hd_div) (sub_nonneg.mpr hα1)
      have h1 : α * (((d + 1 : ℕ) : ℝ) / β + (1 - α) * b) ≤
          α * (((d + 1 : ℕ) : ℝ) / β + (1 - α) * (((d + 1 : ℕ) : ℝ) / β)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hBM _) hα0.le
      have h2 : α * (((d + 1 : ℕ) : ℝ) / β + (1 - α) * (((d + 1 : ℕ) : ℝ) / β)) ≤
          ((d + 1 : ℕ) : ℝ) / β := sub_nonneg.mp <| by
        rw [show ((d + 1 : ℕ) : ℝ) / β -
          α * (((d + 1 : ℕ) : ℝ) / β + (1 - α) * (((d + 1 : ℕ) : ℝ) / β)) =
          (1 - α) ^ 2 * (((d + 1 : ℕ) : ℝ) / β) by ring]
        exact mul_nonneg (sq_nonneg (1 - α)) (by positivity)
      exact (h1.trans h2).trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hα1) ha)))
    hα1 le_rfl (fun a b _ hab _ ↦ by
      rw [inv_one, one_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr hα1)) _)
    le_rfl (by simpa using hα1)
  obtain ⟨hGm, hGw⟩ := tightness_props_of_param (d := d) (inv_pos.mpr hβ0) one_pos hβ0
    (fun s _ hs ↦ (Nat.cast_nonneg _).trans (hG_ge s hs))
    (fun a b _ hab _ ↦ by
      rw [one_mul]
      exact add_le_add_right (mul_le_mul_of_nonpos_left hab (sub_nonpos.mpr hβinv_ge)) _)
    le_rfl hβinv_ge
    (fun a b ha _ hb ↦ by
      have h1 : ((d + 1 : ℕ) : ℝ) / β + (1 - β⁻¹) * a ≤ ((d + 1 : ℕ) : ℝ) / β :=
        add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hβinv_ge) ha)
      have h2 : ((d + 1 : ℕ) : ℝ) / β ≤ β⁻¹ * (((d + 1 : ℕ) : ℝ) / β + (1 - β⁻¹) * b) := by
        conv_lhs => rw [div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_left (hG_ge b hb) (inv_nonneg.mpr hβ0.le)
      exact h1.trans h2) hβ1 le_rfl
  refine ⟨hF0, hG0, hFm, hGm, hFw, hGw, hopt, hiter_fix,
    fun η t k ↦ by rw [hiter_fix η t, hpref_zero k]; exact ⟨rfl, hrhs_zero.symm⟩, fun hlt ↦ ?_⟩
  rw [hH_out S_star hSstar_out, hSstar_card]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have h1 : α * β < β⁻¹ * β := by rw [inv_mul_cancel₀ hβ0.ne']; exact hlt
  exact mul_neg_of_neg_of_pos (by linarith [lt_of_mul_lt_mul_right h1 hβ0.le]) hd_pos

end TightnessProposition

section NonincreasingCorollary

variable {V : Type*} [Fintype V]

/-- Complement-duality guarantee for non-increasing `F, G`. -/
theorem corr_nonincreasing [DecidableEq V] [Nonempty V] {H F G : Finset V → ℝ} {α β : ℝ} {T : ℕ}
    (hH : ∀ S : Finset V, H S = F S - G S) (hFu : F Finset.univ = 0) (hGu : G Finset.univ = 0)
    (hF : IsWeaklyDRSubmodular F α) (hG : IsWeaklyDRSupermodular G β)
    (hFanti : Antitone F) (hGanti : Antitone G)
    {s₁ : EuclideanSpace ℝ V} (hs₁ : s₁ ∈ unitCube V) (S_star : Finset V)
    (hL_pos : 0 < F ∅ + G ∅) (hT : 1 ≤ T) :
    let H_tilde : Finset V → ℝ := fun S ↦ H Sᶜ
    let R : ℝ := 2 * Real.sqrt (Fintype.card V : ℝ)
    let L : ℝ := F ∅ + G ∅
    let η : ℝ := R / (L * Real.sqrt (T : ℝ))
    ∃ t < T, ∃ k : Fin (Fintype.card V + 1),
      H (chainPrefix (pgmOrder (pgmIterate H_tilde η s₁ t)) k)ᶜ ≤
        α * F S_star - β⁻¹ * G S_star + R * L / Real.sqrt (T : ℝ) := by
  intro H_tilde R L η
  let F_tilde : Finset V → ℝ := fun S ↦ F Sᶜ
  let G_tilde : Finset V → ℝ := fun S ↦ G Sᶜ
  have hLt : 0 < F_tilde Finset.univ + G_tilde Finset.univ := by
    simpa [F_tilde, G_tilde] using hL_pos
  obtain ⟨t, htT, k, hle⟩ := corr_thresholding (fun S ↦ hH Sᶜ) (by simp [hFu]) (by simp [hGu])
    (isWeaklyDRSubmodular_comp_compl hF) (isWeaklyDRSupermodular_comp_compl hG)
    (monotone_comp_compl_of_antitone hFanti) (monotone_comp_compl_of_antitone hGanti)
    hs₁ S_starᶜ hLt hT
  exact ⟨t, htT, k, by
    simpa only [H_tilde, F_tilde, G_tilde, compl_compl, inv_inv, Finset.compl_univ] using hle⟩

/-- Arbitrary-argmin version of `corr_nonincreasing`. -/
theorem corr_nonincreasing_argmin [DecidableEq V] [Nonempty V] {H F G : Finset V → ℝ}
    {α β : ℝ} {T : ℕ} (hH : ∀ S : Finset V, H S = F S - G S)
    (hFu : F Finset.univ = 0) (hGu : G Finset.univ = 0)
    (hF : IsWeaklyDRSubmodular F α) (hG : IsWeaklyDRSupermodular G β)
    (hFanti : Antitone F) (hGanti : Antitone G)
    {s₁ : EuclideanSpace ℝ V} (hs₁ : s₁ ∈ unitCube V) (S_star : Finset V)
    (hL_pos : 0 < F ∅ + G ∅) (hT : 1 ≤ T) :
    let H_tilde : Finset V → ℝ := fun S ↦ H Sᶜ
    let R : ℝ := 2 * Real.sqrt (Fintype.card V : ℝ)
    let L : ℝ := F ∅ + G ∅
    let η : ℝ := R / (L * Real.sqrt (T : ℝ))
    ∀ t_hat < T,
      (∀ t < T, lovaszExtension H_tilde (pgmIterate H_tilde η s₁ t_hat).ofLp ≤
        lovaszExtension H_tilde (pgmIterate H_tilde η s₁ t).ofLp) →
      ∀ {σ : Fin (Fintype.card V) ≃ V},
        Antitone ((pgmIterate H_tilde η s₁ t_hat).ofLp ∘ σ) →
        ∀ k_hat : Fin (Fintype.card V + 1),
          (∀ k : Fin (Fintype.card V + 1), H (chainPrefix σ k_hat)ᶜ ≤ H (chainPrefix σ k)ᶜ) →
          H (chainPrefix σ k_hat)ᶜ ≤
            α * F S_star - β⁻¹ * G S_star + R * L / Real.sqrt (T : ℝ) := by
  intro H_tilde R L η t_hat ht_hat ht_min σ hσ k_hat hk_min
  let F_tilde : Finset V → ℝ := fun S ↦ F Sᶜ
  let G_tilde : Finset V → ℝ := fun S ↦ G Sᶜ
  have hLt : 0 < F_tilde Finset.univ + G_tilde Finset.univ := by
    simpa [F_tilde, G_tilde] using hL_pos
  have hle := corr_thresholding_argmin (fun S ↦ hH Sᶜ) (by simp [hFu]) (by simp [hGu])
    (isWeaklyDRSubmodular_comp_compl hF) (isWeaklyDRSupermodular_comp_compl hG)
    (monotone_comp_compl_of_antitone hFanti) (monotone_comp_compl_of_antitone hGanti)
    hs₁ S_starᶜ hLt hT t_hat ht_hat (by simpa only [Finset.compl_univ] using ht_min)
    (by simpa only [Finset.compl_univ] using hσ) k_hat hk_min
  simpa only [H_tilde, F_tilde, G_tilde, compl_compl, inv_inv, Finset.compl_univ] using hle

/-- Tightness of `corr_nonincreasing` for non-increasing weakly DR-modular functions:
for `d ≥ 1` and `α, β ≥ 1`, taking `F(S) = tightnessF d α⁻¹ β⁻¹ Sᶜ` (`(α, 1)`-WDR-modular,
non-increasing) and `G(S) = tightnessG d β⁻¹ Sᶜ` (`(1, β)`-WDR-modular, non-increasing), PGM on
`H_tilde(S) = H(Sᶜ)` started at `setIndicator {0}` stays fixed with
`H S_hat = α * F S_star - β⁻¹ * G S_star = 0`, and `H S_star < 0` when `1 < α * β`. -/
theorem corr_nonincreasing_tightness {d : ℕ} (hd : 1 ≤ d) {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) :
    let F : Finset (Fin (d + 1)) → ℝ := fun S ↦ tightnessF d α⁻¹ β⁻¹ Sᶜ
    let G : Finset (Fin (d + 1)) → ℝ := fun S ↦ tightnessG d β⁻¹ Sᶜ
    let H : Finset (Fin (d + 1)) → ℝ := fun S ↦ F S - G S
    let H_tilde : Finset (Fin (d + 1)) → ℝ := fun S ↦ H Sᶜ
    let S_star : Finset (Fin (d + 1)) := {0}
    let s₁ : EuclideanSpace ℝ (Fin (d + 1)) := setIndicator ({0} : Finset (Fin (d + 1)))
    F Finset.univ = 0 ∧ G Finset.univ = 0 ∧ Antitone F ∧ Antitone G ∧
    IsWeaklyDRModular F α 1 ∧ IsWeaklyDRModular G 1 β ∧
    (∀ S, H S_star ≤ H S) ∧ (∀ η t, pgmIterate H_tilde η s₁ t = s₁) ∧
    (∀ η t (k : Fin (Fintype.card (Fin (d + 1)) + 1)),
      H (chainPrefix (pgmOrder (pgmIterate H_tilde η s₁ t)) k)ᶜ = 0 ∧
      H (chainPrefix (pgmOrder (pgmIterate H_tilde η s₁ t)) k)ᶜ =
        α * F S_star - β⁻¹ * G S_star) ∧
    (1 < α * β → H S_star < 0) := by
  intro F G H H_tilde S_star s₁
  have hα0 : 0 < α⁻¹ := inv_pos.mpr (by linarith)
  have hα1 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα
  have hβ0 : 0 < β⁻¹ := inv_pos.mpr (by linarith)
  have hβ1 : β⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hβ
  obtain ⟨hF0, hG0, hFm, hGm, hFw, hGw, hopt, hiter, hpref, hlt⟩ :=
    ex_tightness_result hd hα0 hα1 hβ0 hβ1
  have hSstar_compl : S_starᶜ = Finset.univ.erase 0 := by ext i; simp [S_star]
  have hH_tilde : H_tilde = fun S ↦ tightnessF d α⁻¹ β⁻¹ S - tightnessG d β⁻¹ S := by
    ext S; simp [H_tilde, H, F, G]
  have hFu : F Finset.univ = 0 := by simpa [F] using hF0
  have hGu : G Finset.univ = 0 := by simpa [G] using hG0
  have hFa : Antitone F := fun _ _ hAB ↦ hFm (Finset.compl_subset_compl.mpr hAB)
  have hGa : Antitone G := fun _ _ hAB ↦ hGm (Finset.compl_subset_compl.mpr hAB)
  have hFmod : IsWeaklyDRModular F α 1 := by
    refine isWeaklyDRModular_iff.mpr ⟨?_, ?_⟩
    · simpa [F] using isWeaklyDRSubmodular_comp_compl hFw.submodular
    · simpa [F] using isWeaklyDRSupermodular_comp_compl hFw.supermodular
  have hGmod : IsWeaklyDRModular G 1 β := by
    refine isWeaklyDRModular_iff.mpr ⟨?_, ?_⟩
    · simpa [G] using isWeaklyDRSubmodular_comp_compl hGw.submodular
    · simpa [G] using isWeaklyDRSupermodular_comp_compl hGw.supermodular
  have hopt' : ∀ S, H S_star ≤ H S := fun S ↦ by
    have h1 := hopt Sᶜ
    simpa [H, F, G, hSstar_compl] using h1
  refine ⟨hFu, hGu, hFa, hGa, hFmod, hGmod, hopt', fun η t ↦ by rw [hH_tilde]; exact hiter η t,
    fun η t k ↦ ?_, fun h1lt ↦ ?_⟩
  · obtain ⟨hp0, hp1⟩ := hpref η t k
    rw [← hH_tilde] at hp0 hp1
    refine ⟨by simpa [H_tilde, compl_compl] using hp0, ?_⟩
    simpa [H_tilde, H, F, G, hSstar_compl, inv_inv] using hp1
  · have hαβ : α⁻¹ * β⁻¹ < 1 := by
      rw [← mul_inv]; exact inv_lt_one_of_one_lt₀ h1lt
    simpa [H, F, G, hSstar_compl] using hlt hαβ

end NonincreasingCorollary

section ConstrainedMinimization

/-- The indicator convex hull `conv(C) = convexHull ℝ (setIndicator '' C) ⊆ [0, 1]^V`. -/
noncomputable def feasiblePolytope {V : Type*} (C : Set (Finset V)) : Set (EuclideanSpace ℝ V) :=
  convexHull ℝ (setIndicator '' C)

theorem feasiblePolytope_def {V : Type*} (C : Set (Finset V)) :
    feasiblePolytope C = convexHull ℝ (setIndicator '' C) := by rfl

/-- `feasiblePolytope C` is contained in `[0, 1]^V`. -/
theorem feasiblePolytope_subset_unitCube {V : Type*} (C : Set (Finset V)) :
    feasiblePolytope C ⊆ unitCube V :=
  convexHull_min (by rintro x ⟨S, -, rfl⟩; exact setIndicator_mem_unitCube S) (convex_unitCube V)

/-- Every `S ∈ C` has its indicator `setIndicator S` in `feasiblePolytope C`. -/
theorem setIndicator_mem_feasiblePolytope {V : Type*} {C : Set (Finset V)} {S : Finset V}
    (hS : S ∈ C) : setIndicator S ∈ feasiblePolytope C :=
  subset_convexHull ℝ (setIndicator '' C) ⟨S, hS, rfl⟩

/-- `feasiblePolytope C` is convex over `ℝ`. -/
theorem convex_feasiblePolytope {V : Type*} (C : Set (Finset V)) :
    Convex ℝ (feasiblePolytope C) := convex_convexHull ℝ _

/-- On a finite ground set `V`, `feasiblePolytope C` is compact. -/
theorem isCompact_feasiblePolytope {V : Type*} [Finite V] (C : Set (Finset V)) :
    IsCompact (feasiblePolytope C) := by
  let _ := Fintype.ofFinite V; exact (Set.toFinite (setIndicator '' C)).isCompact_convexHull ℝ

/-- On a finite ground set `V`, `feasiblePolytope C` is closed. -/
theorem isClosed_feasiblePolytope {V : Type*} [Finite V] (C : Set (Finset V)) :
    IsClosed (feasiblePolytope C) := (isCompact_feasiblePolytope C).isClosed

/-- If `C` is nonempty, then `feasiblePolytope C` is nonempty. -/
theorem nonempty_feasiblePolytope {V : Type*} {C : Set (Finset V)} (hC : C.Nonempty) :
    (feasiblePolytope C).Nonempty :=
  let ⟨S, hS⟩ := hC; ⟨setIndicator S, setIndicator_mem_feasiblePolytope hS⟩

variable {V : Type*} [Fintype V]

/-- One step of constrained PGM projecting onto `feasiblePolytope C`. -/
noncomputable def constrainedPgmStep (C : Set (Finset V)) (F : Finset V → ℝ) (η : ℝ)
    (s : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  let _ := Classical.decEq V
  Metric.nearestPointProj (feasiblePolytope C) (s - η • WithLp.toLp 2 (greedyVec F (pgmOrder s)))

theorem constrainedPgmStep_def [DecidableEq V] (C : Set (Finset V)) (F : Finset V → ℝ) (η : ℝ)
    (s : EuclideanSpace ℝ V) :
    constrainedPgmStep C F η s = Metric.nearestPointProj (feasiblePolytope C)
      (s - η • WithLp.toLp 2 (greedyVec F (pgmOrder s))) := by
  dsimp only [constrainedPgmStep]
  obtain rfl : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _; rfl

/-- Iterates of constrained PGM on `feasiblePolytope C`. -/
noncomputable def constrainedPgmIterate (C : Set (Finset V)) (F : Finset V → ℝ) (η : ℝ)
    (s₁ : EuclideanSpace ℝ V) : ℕ → EuclideanSpace ℝ V
  | 0 => s₁
  | t + 1 => constrainedPgmStep C F η (constrainedPgmIterate C F η s₁ t)

@[simp] theorem constrainedPgmIterate_zero (C : Set (Finset V)) (F : Finset V → ℝ) (η : ℝ)
    (s₁ : EuclideanSpace ℝ V) : constrainedPgmIterate C F η s₁ 0 = s₁ := by rfl

@[simp] theorem constrainedPgmIterate_succ (C : Set (Finset V)) (F : Finset V → ℝ) (η : ℝ)
    (s₁ : EuclideanSpace ℝ V) (t : ℕ) :
    constrainedPgmIterate C F η s₁ (t + 1) =
      constrainedPgmStep C F η (constrainedPgmIterate C F η s₁ t) := by rfl

/-- If `s₁ ∈ feasiblePolytope C` (`C.Nonempty`), every iterate stays in `feasiblePolytope C`. -/
theorem constrainedPgmIterate_mem_feasiblePolytope {C : Set (Finset V)} (hC : C.Nonempty)
    (F : Finset V → ℝ) (η : ℝ) {s₁ : EuclideanSpace ℝ V} (hs₁ : s₁ ∈ feasiblePolytope C) (t : ℕ) :
    constrainedPgmIterate C F η s₁ t ∈ feasiblePolytope C := by
  cases t with
  | zero => exact hs₁
  | succ k =>
    classical rw [constrainedPgmIterate_succ, constrainedPgmStep_def]
    exact Metric.nearestPointProj_mem_of_isClosed_convex (nonempty_feasiblePolytope hC)
      (isClosed_feasiblePolytope C) (convex_feasiblePolytope C) _

/-- Fractional convergence guarantee for constrained PGM over `feasiblePolytope C`. -/
theorem constrained_pgm_fractional [DecidableEq V] [Nonempty V] {C : Set (Finset V)}
    {F : Finset V → ℝ} {α : ℝ} {T : ℕ} (hF0 : F ∅ = 0) (hF : IsWeaklyDRSubmodular F α)
    (hFmono : Monotone F) {s₁ : EuclideanSpace ℝ V} (hs₁ : s₁ ∈ feasiblePolytope C)
    {S_star : Finset V} (hS_star : S_star ∈ C) (hL_pos : 0 < F Finset.univ) (hT : 1 ≤ T) :
    let R : ℝ := 2 * Real.sqrt (Fintype.card V : ℝ)
    let L : ℝ := F Finset.univ
    let η : ℝ := R / (L * Real.sqrt (T : ℝ))
    ∃ t < T,
      constrainedPgmIterate C F η s₁ t ∈ feasiblePolytope C ∧
      lovaszExtension F (constrainedPgmIterate C F η s₁ t).ofLp ≤
        α⁻¹ * F S_star + R * L / Real.sqrt (T : ℝ) := by
  intro R L η
  have hC : C.Nonempty := ⟨S_star, hS_star⟩
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  let x : ℕ → EuclideanSpace ℝ V := constrainedPgmIterate C F η s₁
  let g : ℕ → EuclideanSpace ℝ V := fun t ↦ WithLp.toLp 2 (greedyVec F (pgmOrder (x t)))
  have hstep : ∀ t < T,
      x (t + 1) = Metric.nearestPointProj (feasiblePolytope C) (x t - η • g t) := fun t _ ↦ by
    change constrainedPgmStep C F η (x t) = _; rw [constrainedPgmStep_def]
  have hg_norm : ∀ t < T, ‖g t‖ ≤ L := fun t _ ↦ by
    simpa [hF0] using norm_toLp_greedyVec_sub_le (H := F) (F := F) (G := fun _ ↦ 0)
      (fun _ ↦ by simp) hFmono monotone_const (pgmOrder (x t))
  have havg := pgm_opt_avg_le (nonempty_feasiblePolytope hC) (isClosed_feasiblePolytope C)
    (convex_feasiblePolytope C) (setIndicator_mem_feasiblePolytope hS_star)
    (by positivity : 0 < R) hL_pos hT hstep
    (norm_sub_le_two_mul_sqrt_card (feasiblePolytope_subset_unitCube C hs₁)
      (setIndicator_mem_unitCube S_star)) hg_norm
  have hpair : ∀ t < T,
      lovaszExtension F (x t).ofLp - α⁻¹ * F S_star ≤ ⟪g t, x t - setIndicator S_star⟫_ℝ := by
    intro t _; rw [inner_greedyVec_sub_indicator F (x t) S_star]
    have hb : ∑ i ∈ S_star, greedyVec F (pgmOrder (x t)) i ≤ α⁻¹ * F S_star := by
      simpa [hF0] using sum_greedyVec_le_inv_mul_of_isWeaklyDRSubmodular hF (pgmOrder (x t)) S_star
    linarith
  have havg_lov := (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun t ht ↦ hpair t (Finset.mem_range.mp ht)) hT_pos.le).trans havg
  obtain ⟨t, htT, htle⟩ := exists_le_avg_of_sum_div_le hT _ havg_lov
  exact ⟨t, htT, constrainedPgmIterate_mem_feasiblePolytope hC F η hs₁ t, by linarith⟩

/-- Threshold rounding bound: `F (superlevelSet s θ) ≤ θ⁻¹ * lovaszExtension F s.ofLp`. -/
theorem superlevelSet_le_inv_mul_lovaszExtension {F : Finset V → ℝ} (hF0 : F ∅ = 0)
    (hFmono : Monotone F) {s : EuclideanSpace ℝ V} (hs : s ∈ unitCube V) {θ : ℝ} (hθ : 0 < θ) :
    F (superlevelSet s θ) ≤ θ⁻¹ * lovaszExtension F s.ofLp := by
  classical
  have hF_nn : ∀ S : Finset V, 0 ≤ F S := fun S ↦ hF0 ▸ hFmono (Finset.empty_subset S)
  rw [le_inv_mul_iff₀ hθ]
  by_cases hne : Nonempty V
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (@Fintype.card_pos V _ hne).ne'
    obtain ⟨σ', hσ'⟩ := exists_equiv_antitone s.ofLp
    let σ : Fin (m + 1) ≃ V := (finCongr hm.symm).trans σ'
    have hσ : Antitone (s.ofLp ∘ σ) := fun _ _ hij ↦ hσ' (Fin.le_def.mpr hij)
    rw [lovaszExtension_eq_sum_chainPrefix hF0 hσ]
    by_cases hemp : superlevelSet s θ = ∅
    · rw [hemp, hF0, mul_zero]
      exact add_nonneg (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (sub_nonneg.mpr (hσ (Fin.castSucc_le_succ j))) (hF_nn _))
        (mul_nonneg (hs (σ (Fin.last m))).1 (hF_nn _))
    · obtain ⟨hk, hpref⟩ := chainPrefix_eq_of_gt σ s.ofLp hσ (superlevelSet s θ) fun x hx y hy ↦
        lt_of_lt_of_le (not_le.mp (mem_superlevelSet_iff.not.mp hy)) (mem_superlevelSet_iff.mp hx)
      set k := (superlevelSet s θ).card
      have hk_pos : 1 ≤ k := Nat.succ_le_of_lt (Finset.card_pos.mpr
        (Finset.nonempty_iff_ne_empty.mpr hemp))
      let i0 : Fin (m + 1) := ⟨k - 1, by omega⟩
      have hi0_ge : θ ≤ s (σ i0) := mem_superlevelSet_iff.mp <| by
        rw [← hpref, mem_chainPrefix_iff, Equiv.symm_apply_apply]; change k - 1 < k; omega
      have hcond : ∀ j : Fin m, (k ≤ j.val + 1) ↔ (i0.val ≤ j.val) := fun _ ↦ by
        dsimp only [i0]; omega
      have hsum_le : (∑ j : Fin m, if i0.val ≤ j.val then s (σ j.castSucc) - s (σ j.succ) else 0) *
            F (superlevelSet s θ) + s (σ (Fin.last m)) * F (superlevelSet s θ) ≤
          (∑ j : Fin m, (s (σ j.castSucc) - s (σ j.succ)) * F (chainPrefix σ j.castSucc.succ)) +
            s (σ (Fin.last m)) * F Finset.univ := by
        rw [Finset.sum_mul]; refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_)
          (mul_le_mul_of_nonneg_left (hFmono (Finset.subset_univ _)) (hs (σ (Fin.last m))).1)
        have hd : 0 ≤ s (σ j.castSucc) - s (σ j.succ) :=
          sub_nonneg.mpr (hσ (Fin.castSucc_le_succ j))
        split_ifs with hj
        · exact mul_le_mul_of_nonneg_left
            (hFmono (hpref ▸ chainPrefix_mono σ (Fin.le_iff_val_le_val.mpr ((hcond j).mpr hj)))) hd
        · rw [zero_mul]; exact mul_nonneg hd (hF_nn _)
      rw [← add_mul, sum_ite_le_sub_succ_fin (fun p ↦ s (σ p)) i0] at hsum_le
      linarith [mul_le_mul_of_nonneg_right hi0_ge (hF_nn (superlevelSet s θ))]
  · have hemp : superlevelSet s θ = ∅ := by ext i; exact False.elim (hne ⟨i⟩)
    have hs0 : s.ofLp = 0 := by ext i; exact False.elim (hne ⟨i⟩)
    rw [hemp, hF0, mul_zero, hs0, lovaszExtension_zero]

/-- Constrained threshold rounding guarantee combining `constrained_pgm_fractional` and
`superlevelSet_le_inv_mul_lovaszExtension`. -/
theorem constrained_threshold_rounding [DecidableEq V] [Nonempty V] {C : Set (Finset V)}
    {F : Finset V → ℝ} {α : ℝ} {T : ℕ} (hF0 : F ∅ = 0) (hF : IsWeaklyDRSubmodular F α)
    (hFmono : Monotone F) {s₁ : EuclideanSpace ℝ V} (hs₁ : s₁ ∈ feasiblePolytope C)
    {S_star : Finset V} (hS_star : S_star ∈ C) (hL_pos : 0 < F Finset.univ) (hT : 1 ≤ T) :
    let R : ℝ := 2 * Real.sqrt (Fintype.card V : ℝ)
    let L : ℝ := F Finset.univ
    let η : ℝ := R / (L * Real.sqrt (T : ℝ))
    ∃ t < T,
      let s_hat := constrainedPgmIterate C F η s₁ t
      s_hat ∈ feasiblePolytope C ∧
      ∀ θ : ℝ, 0 < θ →
        F (superlevelSet s_hat θ) ≤ θ⁻¹ * lovaszExtension F s_hat.ofLp ∧
        F (superlevelSet s_hat θ) ≤
          (α * θ)⁻¹ * F S_star + θ⁻¹ * (R * L / Real.sqrt (T : ℝ)) := by
  intro R L η
  obtain ⟨t, htT, hmem, hlov⟩ := constrained_pgm_fractional hF0 hF hFmono hs₁ hS_star hL_pos hT
  refine ⟨t, htT, hmem, fun θ hθ ↦ ?_⟩
  have h1 := superlevelSet_le_inv_mul_lovaszExtension hF0 hFmono
    (feasiblePolytope_subset_unitCube C hmem) hθ
  have hmul := mul_le_mul_of_nonneg_left hlov (inv_nonneg.mpr hθ.le)
  rw [mul_add, ← mul_assoc, ← mul_inv_rev] at hmul; exact ⟨h1, h1.trans hmul⟩

/-- Counterexample on `Fin 3` showing that `f_L(s_hat) ≤ F(S*) / α + ε` and
`F(S_θ) ≤ f_L(s_hat) / θ` do not imply `F(S_θ) ≤ F(S*) / (α * θ) + ε` without scaling `ε` by
`1 / θ` (`appendix.tex:25`): taking `C = {S | 2 ≤ S.card}`, `F(S) = |S|`, `α = 1`,
`S* = {0, 1}`, `s_hat = (3/4, 3/4, 3/4) ∈ conv(C)`, and `ε = 1 / 4`, the largest threshold with
`S_θ ∈ C` is `θ = 3 / 4`, giving `F(S_θ) = 3 > 35 / 12 = F(S*) / (α * θ) + ε` (while
`3 ≤ 3 = F(S*) / (α * θ) + ε / θ`). -/
theorem constrained_threshold_rounding_eps_counterexample :
    ∃ (C : Set (Finset (Fin 3))) (F : Finset (Fin 3) → ℝ) (α ε θ : ℝ)
      (S_star : Finset (Fin 3)) (s_hat : EuclideanSpace ℝ (Fin 3)),
      F ∅ = 0 ∧ Monotone F ∧ IsWeaklyDRModular F α 1 ∧
      S_star ∈ C ∧ (∀ S ∈ C, F S_star ≤ F S) ∧
      s_hat ∈ feasiblePolytope C ∧ 0 < ε ∧
      lovaszExtension F s_hat.ofLp ≤ α⁻¹ * F S_star + ε ∧
      IsGreatest {τ ∈ Set.Icc (0 : ℝ) 1 | superlevelSet s_hat τ ∈ C} θ ∧
      0 < θ ∧ θ ≤ 1 ∧ superlevelSet s_hat θ ∈ C ∧
      (α * θ)⁻¹ * F S_star + ε < F (superlevelSet s_hat θ) ∧
      F (superlevelSet s_hat θ) ≤ (α * θ)⁻¹ * F S_star + ε / θ := by
  let C : Set (Finset (Fin 3)) := {S | 2 ≤ S.card}
  let F : Finset (Fin 3) → ℝ := fun S ↦ (S.card : ℝ)
  let s_hat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ ↦ (3 / 4 : ℝ))
  let S_star : Finset (Fin 3) := {0, 1}
  have hF_sum : F = fun S : Finset (Fin 3) ↦ ∑ _i ∈ S, (1 : ℝ) := by ext S; simp [F]
  have hF_mod : IsWeaklyDRModular F 1 1 := by
    rw [hF_sum]; exact isWeaklyDRModular_finsetSum (fun _ : Fin 3 ↦ (1 : ℝ))
  have hs_mem : s_hat ∈ feasiblePolytope C := by
    let S₁ : Finset (Fin 3) := {0, 1}
    let S₂ : Finset (Fin 3) := {0, 2}
    let S₃ : Finset (Fin 3) := {1, 2}
    let S₄ : Finset (Fin 3) := Finset.univ
    have hpt :
        s_hat = (1 / 4 : ℝ) • setIndicator S₁ + (1 / 4 : ℝ) • setIndicator S₂ +
          ((1 / 4 : ℝ) • setIndicator S₃ + (1 / 4 : ℝ) • setIndicator S₄) := by
      apply PiLp.ext; intro i
      fin_cases i <;> simp [s_hat, S₁, S₂, S₃, S₄, setIndicator_apply] <;> norm_num
    have h12 : (1 / 2 : ℝ) • setIndicator S₁ + (1 / 2 : ℝ) • setIndicator S₂ ∈
        feasiblePolytope C :=
      (convex_feasiblePolytope C) (setIndicator_mem_feasiblePolytope (by decide : S₁ ∈ C))
        (setIndicator_mem_feasiblePolytope (by decide : S₂ ∈ C))
        (by norm_num) (by norm_num) (by norm_num)
    have h34 : (1 / 2 : ℝ) • setIndicator S₃ + (1 / 2 : ℝ) • setIndicator S₄ ∈
        feasiblePolytope C :=
      (convex_feasiblePolytope C) (setIndicator_mem_feasiblePolytope (by decide : S₃ ∈ C))
        (setIndicator_mem_feasiblePolytope (by decide : S₄ ∈ C))
        (by norm_num) (by norm_num) (by norm_num)
    have hcomb := (convex_feasiblePolytope C) h12 h34
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have heq :
        (1 / 2 : ℝ) • ((1 / 2 : ℝ) • setIndicator S₁ + (1 / 2 : ℝ) • setIndicator S₂) +
          (1 / 2 : ℝ) • ((1 / 2 : ℝ) • setIndicator S₃ + (1 / 2 : ℝ) • setIndicator S₄) =
        s_hat := by
      rw [hpt, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]; norm_num
    rwa [heq] at hcomb
  have hlov : lovaszExtension F s_hat.ofLp = 9 / 4 := by
    obtain ⟨σ, hσ⟩ := exists_equiv_antitone s_hat.ofLp
    rw [lovaszExtension_eq_sum_greedyVec F hσ]
    have hg : ∀ i : Fin 3, greedyVec F σ i = 1 := fun i ↦ by
      have hnot : i ∉ chainPrefix σ (σ.symm i).castSucc := by simp
      have hcard : F (insert i (chainPrefix σ (σ.symm i).castSucc)) =
          ((chainPrefix σ (σ.symm i).castSucc).card : ℝ) + 1 := by
        dsimp only [F]
        rw [Finset.card_insert_of_notMem hnot]
        push_cast; simp
      rw [greedyVec_apply, marginalReturn_def, hcard]
      dsimp only [F]; ring
    simp_rw [hg, mul_one, Fin.sum_univ_three]
    change s_hat 0 + s_hat 1 + s_hat 2 = 9 / 4
    simp [s_hat]; norm_num
  have hsup_eq : ∀ τ : ℝ, superlevelSet s_hat τ = if τ ≤ 3 / 4 then Finset.univ else ∅ :=
    fun τ ↦ by
    ext i; rw [mem_superlevelSet_iff]
    change τ ≤ (3 / 4 : ℝ) ↔ i ∈ if τ ≤ 3 / 4 then Finset.univ else (∅ : Finset _)
    split_ifs with h <;> simp [h]
  have hsup_34 : superlevelSet s_hat (3 / 4) = Finset.univ := by
    ext i; simp [mem_superlevelSet_iff, s_hat]
  have hgreat : IsGreatest {τ ∈ Set.Icc (0 : ℝ) 1 | superlevelSet s_hat τ ∈ C} (3 / 4) := by
    refine ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, fun τ hτ ↦ ?_⟩
    · rw [hsup_34]; exact (by decide : 2 ≤ (Finset.univ : Finset (Fin 3)).card)
    · by_contra hgt; push Not at hgt
      have hem : (∅ : Finset (Fin 3)) ∈ C := by
        simpa [hsup_eq τ, not_le.mpr hgt] using hτ.2
      exact absurd hem (by decide : ¬ 2 ≤ (∅ : Finset (Fin 3)).card)
  refine ⟨C, F, 1, 1 / 4, 3 / 4, S_star, s_hat, by simp [F],
    fun _ _ h ↦ Nat.cast_le.mpr (Finset.card_le_card h), hF_mod,
    (by decide : S_star ∈ C), fun S (hS : 2 ≤ S.card) ↦ ?_,
    hs_mem, by norm_num, by rw [hlov]; norm_num [F, S_star], hgreat, by norm_num, by norm_num,
    hgreat.1.2, ?_, ?_⟩
  · dsimp only [F, S_star]
    rw [show ({0, 1} : Finset (Fin 3)).card = 2 by decide]
    exact_mod_cast hS
  · rw [hsup_34]; norm_num [F, S_star]
  · rw [hsup_34]; norm_num [F, S_star]

/-- Concrete joint-satisfiability check on `Fin 3` (`C = {S | 2 ≤ S.card}`, `F(S) = |S|`,
`α = 1`, `T = 100`, `S_star = {0, 1}`, `s₁ = 1_{0,1,2}`), verifying all hypotheses of
`constrained_threshold_rounding` jointly with explicit positive thresholds `θ > 0`. -/
theorem constrained_threshold_rounding_sanity_fin3 :
    let C : Set (Finset (Fin 3)) := {S | 2 ≤ S.card}
    let F : Finset (Fin 3) → ℝ := fun S ↦ (S.card : ℝ)
    let S_star : Finset (Fin 3) := {0, 1}
    let s₁ : EuclideanSpace ℝ (Fin 3) := setIndicator (Finset.univ : Finset (Fin 3))
    let T : ℕ := 100
    let R : ℝ := 2 * Real.sqrt (Fintype.card (Fin 3) : ℝ)
    let L : ℝ := F Finset.univ
    let η : ℝ := R / (L * Real.sqrt (T : ℝ))
    ∃ t < T,
      let s_hat := constrainedPgmIterate C F η s₁ t
      s_hat ∈ feasiblePolytope C ∧
      ∀ θ : ℝ, 0 < θ →
        F (superlevelSet s_hat θ) ≤ θ⁻¹ * lovaszExtension F s_hat.ofLp ∧
        F (superlevelSet s_hat θ) ≤
          ((1 : ℝ) * θ)⁻¹ * F S_star + θ⁻¹ * (R * L / Real.sqrt (T : ℝ)) := by
  intro C F S_star s₁ T R L η
  have hF_mod : IsWeaklyDRModular F 1 1 := by
    have hsum : F = fun S : Finset (Fin 3) ↦ ∑ _i ∈ S, (1 : ℝ) := by ext S; simp [F]
    rw [hsum]; exact isWeaklyDRModular_finsetSum (fun _ : Fin 3 ↦ (1 : ℝ))
  exact constrained_threshold_rounding (by simp [F]) hF_mod.submodular
    (fun _ _ h ↦ Nat.cast_le.mpr (Finset.card_le_card h))
    (setIndicator_mem_feasiblePolytope (by decide : Finset.univ ∈ C))
    (by decide : S_star ∈ C) (by norm_num [F]) (by norm_num [T])

end ConstrainedMinimization

end Papers.arxiv_1905_12145

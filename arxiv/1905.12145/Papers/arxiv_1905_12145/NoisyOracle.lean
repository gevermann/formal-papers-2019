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

public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_1905_12145.Algorithm

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.UniformOn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projected Subgradient Method with Noisy Value Oracles

Formalization of Section 3.3 (`algorithm.tex:180-230`) and Appendix B.3 (`appendix.tex:131-146`)
of El Halabi and Jegelka (`arXiv:1905.12145v4`), under standard Lean axioms.

## Main declarations

* `noisyPgmIterate`, `noisyPgmIterate_const`: iterates driven by `H_tilde : ℕ → Finset V → ℝ`.
* `abs_greedyVec_sub_le_of_chainPrefix`, `norm_toLp_greedyVec_sub_le_approx`,
  `abs_sum_greedyVec_sub_le`, `chainPrefix_min_le_lovaszExtension_approx`,
  `noisy_pgm_bound_of_approx`, `pgm_bound_of_approx`: deterministic error-propagation bounds.
* `prop_approximate_oracle_fresh`, `prop_approximate_oracle_of_iIndepFun_discrete`,
  `prop_approximate_oracle_stationary`, `prop_approximate_oracle_sanity`: repaired probabilistic
  guarantees (`L_eff = L + 2 √d ε`, `(d + 1) T` union bound, Proposition 3) and a non-degenerate
  joint-satisfiability check on `Fin 2`.
* `prop_approximate_oracle_counterexample`: `Fin 2` counterexample (`T = 5916800`, `δ = 1 / 1024`)
  refuting `δ = δ' ε'^2 / (32 d^2)`.
* `prop_inconsistent_noise_sub_repaired`, `prop_inconsistent_noise_sub_sanity`: repaired Hoeffding
  bound for multiplicative noise using `H_abs = max_S |H S|` and `ln(2 / δ) / 2` (Proposition 4)
  and a `Fin 2` joint-satisfiability check.
* `prop_inconsistent_noise_sub_counterexample_neg`,
  `prop_inconsistent_noise_sub_counterexample_factor2`: counterexamples refuting one-sided `H_max`
  scaling and the missing factor of `2` even when `H ≥ 0`.

## Source correspondence

* `algorithm.tex:194-204`, `appendix.tex:132-138` (Proposition 3): `noisyPgmIterate`,
  `noisy_pgm_bound_of_approx`, `pgm_bound_of_approx`, `prop_approximate_oracle_fresh`,
  `prop_approximate_oracle_of_iIndepFun_discrete`, `prop_approximate_oracle_stationary`,
  `prop_approximate_oracle_sanity`, `prop_approximate_oracle_counterexample`.
* `algorithm.tex:213-218`, `appendix.tex:140-146` (Proposition 4):
  `prop_inconsistent_noise_sub_repaired`, `prop_inconsistent_noise_sub_sanity`,
  `prop_inconsistent_noise_sub_counterexample_neg`,
  `prop_inconsistent_noise_sub_counterexample_factor2`.
-/

public section

namespace Papers.arxiv_1905_12145

open scoped InnerProductSpace

section ApproximateOraclePgm

private lemma sum_sub_succ_add_last {m : ℕ} (f : Fin (m + 1) → ℝ) :
    (∑ j : Fin m, (f j.castSucc - f j.succ)) + f (Fin.last m) = f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.succ_last]; have h := ih (f ∘ Fin.castSucc)
    simp only [Function.comp_apply, Fin.castSucc_succ, Fin.castSucc_zero] at h; linarith

private lemma noisy_pgm_opt_avg_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {C : Set E} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {x g : ℕ → E} {z : E} (hz : z ∈ C) {R L : ℝ} {T : ℕ}
    (hR_pos : 0 < R) (hL_pos : 0 < L) (hT : 1 ≤ T)
    (hstep : ∀ t < T, x (t + 1) = Metric.nearestPointProj C
      (x t - (R / (L * Real.sqrt (T : ℝ))) • g t))
    (hR : ‖x 0 - z‖ ≤ R) (hL : ∀ t < T, ‖g t‖ ≤ L) :
    (∑ t ∈ Finset.range T, ⟪g t, x t - z⟫_ℝ) / (T : ℝ) ≤ R * L / Real.sqrt (T : ℝ) := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  set η : ℝ := R / (L * Real.sqrt (T : ℝ)); have hη : 0 < η := by positivity
  have htel : ∀ n : ℕ, ∑ t ∈ Finset.range n, (‖x t - z‖ ^ 2 - ‖x (t + 1) - z‖ ^ 2) =
      ‖x 0 - z‖ ^ 2 - ‖x n - z‖ ^ 2 := fun n ↦
    Finset.sum_range_sub' (fun k ↦ ‖x k - z‖ ^ 2) n
  have hsum : ∑ t ∈ Finset.range T, ⟪g t, x t - z⟫_ℝ ≤
      R ^ 2 / (2 * η) + (T : ℝ) * ((η / 2) * L ^ 2) := by
    refine (Finset.sum_le_sum (g := fun t ↦
        (‖x t - z‖ ^ 2 - ‖x (t + 1) - z‖ ^ 2) / (2 * η) + (η / 2) * L ^ 2) fun t ht ↦ ?_).trans ?_
    · have htT := Finset.mem_range.mp ht
      have hpyth := Metric.norm_nearestPointProj_sub_sq_le hC_ne hC_closed hC_conv
        (x t - η • g t) hz
      rw [← hstep t htT] at hpyth
      have hexp : ‖(x t - η • g t) - z‖ ^ 2 =
          ‖x t - z‖ ^ 2 - 2 * η * ⟪g t, x t - z⟫_ℝ + η ^ 2 * ‖g t‖ ^ 2 := by
        rw [show (x t - η • g t) - z = (x t - z) - η • g t by abel, norm_sub_sq_real, norm_smul,
          Real.norm_of_nonneg hη.le, inner_smul_right, real_inner_comm]; ring
      rw [div_add' _ _ _ (by positivity : 2 * η ≠ 0), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ‖(x t - η • g t) - x (t + 1)‖,
        pow_le_pow_left₀ (norm_nonneg _) (hL t htT) 2]
    · rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, htel T]
      exact add_le_add (div_le_div_of_nonneg_right (by
        linarith [pow_le_pow_left₀ (norm_nonneg _) hR 2, sq_nonneg ‖x T - z‖])
        (by positivity)) le_rfl
  rw [div_le_iff₀ hT_pos]; refine hsum.trans_eq ?_
  dsimp only [η]; field_simp [hR_pos.ne', hL_pos.ne', hT_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne']
  nlinarith [Real.sq_sqrt hT_pos.le]

private lemma inner_greedyVec_sub_indicator_approx {V : Type*} [Fintype V] [DecidableEq V]
    (H : Finset V → ℝ) (s : EuclideanSpace ℝ V) (S : Finset V) :
    ⟪WithLp.toLp 2 (greedyVec H (pgmOrder s)), s - setIndicator S⟫_ℝ =
      lovaszExtension H s.ofLp - ∑ i ∈ S, greedyVec H (pgmOrder s) i := by
  rw [PiLp.inner_apply, lovaszExtension_eq_sum_greedyVec H (pgmOrder_antitone s)]
  have hsplit : ∀ i : V, ⟪(WithLp.toLp 2 (greedyVec H (pgmOrder s))) i, (s - setIndicator S) i⟫_ℝ =
      s i * greedyVec H (pgmOrder s) i - (if i ∈ S then greedyVec H (pgmOrder s) i else 0) :=
    fun i ↦ by
      change (s i - setIndicator S i) * greedyVec H (pgmOrder s) i = _
      rw [setIndicator_apply]; split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]

private lemma approx_eps_bound {V : Type*} [Fintype V] [Nonempty V] {L_eff ε' : ℝ} {T : ℕ}
    (hε' : 0 < ε') (hT : 1 ≤ T) (hL_eff_pos : 0 < L_eff)
    (hT_bound : (4 * Real.sqrt (Fintype.card V : ℝ) * L_eff / ε') ^ 2 ≤ (T : ℝ))
    (S_star : Finset V) :
    2 * (ε' / (8 * (Fintype.card V : ℝ))) * ((S_star.card : ℝ) + 1) +
      (2 * Real.sqrt (Fintype.card V : ℝ)) * L_eff / Real.sqrt (T : ℝ) ≤ ε' := by
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hS1 : (S_star.card : ℝ) + 1 ≤ 2 * (Fintype.card V : ℝ) := by
    exact_mod_cast (Nat.add_le_add (Finset.card_le_univ S_star) Fintype.card_pos).trans_eq
      (two_mul _).symm
  have h1 : 2 * (ε' / (8 * (Fintype.card V : ℝ))) * ((S_star.card : ℝ) + 1) ≤ ε' / 2 :=
    (mul_le_mul_of_nonneg_left hS1 (by positivity)).trans_eq (by field_simp [hcard_pos.ne']; ring)
  have hsqrt : 4 * Real.sqrt (Fintype.card V : ℝ) * L_eff / ε' ≤ Real.sqrt T := by
    simpa [Real.sqrt_sq (by positivity : 0 ≤ 4 * Real.sqrt (Fintype.card V : ℝ) * L_eff / ε')]
      using Real.sqrt_le_sqrt hT_bound
  have h2 : (2 * Real.sqrt (Fintype.card V : ℝ)) * L_eff / Real.sqrt T ≤ ε' / 2 :=
    (div_le_iff₀ (Real.sqrt_pos.mpr hT_pos)).mpr (by
      nlinarith [mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ ε' / 2),
        show (ε' / 2) * (4 * Real.sqrt (Fintype.card V : ℝ) * L_eff / ε') =
          2 * Real.sqrt (Fintype.card V : ℝ) * L_eff by field_simp [hε'.ne']; ring])
  linarith

private lemma measureReal_ge_one_sub_of_compl_subset {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ]
    {G B : Set Ω} {δ' : ℝ} (hsub : Bᶜ ⊆ G) (hB : ℙ.real B ≤ δ') : 1 - δ' ≤ ℙ.real G := by
  have huniv : G ∪ B = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun ω ↦ (em (ω ∈ B)).elim Or.inr fun h ↦ Or.inl (hsub h)
  linarith [MeasureTheory.measureReal_union_le (μ := ℙ) G B,
    show ℙ.real (G ∪ B) = 1 by
      rw [huniv, MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one]]

section IterateAndDeterministic

variable {V : Type*}

/-- Projected subgradient iterates using a time-varying (or per-step stochastic) set-function
oracle `H_tilde : ℕ → Finset V → ℝ`, starting from `s₁` with step size `η`. -/
noncomputable def noisyPgmIterate [Fintype V] (H_tilde : ℕ → Finset V → ℝ) (η : ℝ)
    (s₁ : EuclideanSpace ℝ V) : ℕ → EuclideanSpace ℝ V
  | 0 => s₁
  | t + 1 => pgmStep (H_tilde t) η (noisyPgmIterate H_tilde η s₁ t)

@[simp] theorem noisyPgmIterate_zero [Fintype V] (H_tilde : ℕ → Finset V → ℝ) (η : ℝ)
    (s₁ : EuclideanSpace ℝ V) : noisyPgmIterate H_tilde η s₁ 0 = s₁ := by
  unfold noisyPgmIterate; rfl

@[simp] theorem noisyPgmIterate_succ [Fintype V] (H_tilde : ℕ → Finset V → ℝ) (η : ℝ)
    (s₁ : EuclideanSpace ℝ V) (t : ℕ) :
    noisyPgmIterate H_tilde η s₁ (t + 1) =
      pgmStep (H_tilde t) η (noisyPgmIterate H_tilde η s₁ t) := by
  conv_lhs => unfold noisyPgmIterate

/-- When the oracle is stationary (`fun _ ↦ H'`), `noisyPgmIterate` coincides with
`pgmIterate`. -/
theorem noisyPgmIterate_const [Fintype V] (H' : Finset V → ℝ) (η : ℝ)
    (s₁ : EuclideanSpace ℝ V) : noisyPgmIterate (fun _ ↦ H') η s₁ = pgmIterate H' η s₁ := by
  funext t; induction t with
  | zero => rw [noisyPgmIterate_zero, pgmIterate_zero]
  | succ k ih => rw [noisyPgmIterate_succ, pgmIterate_succ, ih]

@[simp] theorem noisyPgmIterate_const_apply [Fintype V] (H' : Finset V → ℝ) (η : ℝ)
    (s₁ : EuclideanSpace ℝ V) (t : ℕ) :
    noisyPgmIterate (fun _ ↦ H') η s₁ t = pgmIterate H' η s₁ t :=
  congrFun (noisyPgmIterate_const H' η s₁) t

/-- If `s₁ ∈ [0, 1]^V`, every `noisyPgmIterate` point stays in `[0, 1]^V`. -/
theorem noisyPgmIterate_mem_unitCube [Fintype V] (H_tilde : ℕ → Finset V → ℝ) (η : ℝ)
    {s₁ : EuclideanSpace ℝ V} (hs₁ : s₁ ∈ unitCube V) (t : ℕ) :
    noisyPgmIterate H_tilde η s₁ t ∈ unitCube V := by
  cases t with | zero => exact hs₁ | succ k => exact pgmStep_mem_unitCube (H_tilde k) η _

/-- If `H_tilde` approximates `H` within `ε` on every chain prefix of `σ`, then each coordinate
of `greedyVec H_tilde σ - greedyVec H σ` has absolute value at most `2 * ε`. -/
theorem abs_greedyVec_sub_le_of_chainPrefix [DecidableEq V] {n : ℕ} {H_tilde H : Finset V → ℝ}
    {ε : ℝ} (σ : Fin n ≃ V)
    (hε : ∀ k : Fin (n + 1), |H_tilde (chainPrefix σ k) - H (chainPrefix σ k)| ≤ ε) (e : V) :
    |greedyVec H_tilde σ e - greedyVec H σ e| ≤ 2 * ε := by
  obtain ⟨i, rfl⟩ := σ.surjective e
  rw [greedyVec_sigma, greedyVec_sigma,
    show (H_tilde (chainPrefix σ i.succ) - H_tilde (chainPrefix σ i.castSucc)) -
        (H (chainPrefix σ i.succ) - H (chainPrefix σ i.castSucc)) =
      (H_tilde (chainPrefix σ i.succ) - H (chainPrefix σ i.succ)) -
        (H_tilde (chainPrefix σ i.castSucc) - H (chainPrefix σ i.castSucc)) by ring]
  exact (abs_sub _ _).trans (add_le_add (hε i.succ) (hε i.castSucc) |>.trans_eq (two_mul ε).symm)

/-- Euclidean `ℓ₂` norm bound for the greedy vector of an `ε`-approximate oracle along `σ`:
`‖greedyVec H_tilde σ‖₂ ≤ (F univ - F ∅) + (G univ - G ∅) + 2 * √|V| * ε`. -/
theorem norm_toLp_greedyVec_sub_le_approx [Fintype V] [DecidableEq V]
    {H_tilde H F G : Finset V → ℝ} {ε : ℝ}
    (hH : ∀ S : Finset V, H S = F S - G S) (hFmono : Monotone F) (hGmono : Monotone G)
    (σ : Fin (Fintype.card V) ≃ V)
    (hε : ∀ k : Fin (Fintype.card V + 1),
      |H_tilde (chainPrefix σ k) - H (chainPrefix σ k)| ≤ ε) :
    ‖WithLp.toLp 2 (greedyVec H_tilde σ)‖ ≤
      (F Finset.univ - F ∅) + (G Finset.univ - G ∅) +
        2 * Real.sqrt (Fintype.card V : ℝ) * ε := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0)
  have hdiff : ‖WithLp.toLp 2 (greedyVec H_tilde σ) - WithLp.toLp 2 (greedyVec H σ)‖ ≤
      2 * Real.sqrt (Fintype.card V : ℝ) * ε := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ e : V, ((WithLp.toLp 2 (greedyVec H_tilde σ) - WithLp.toLp 2 (greedyVec H σ)) e) ^ 2
        ≤ ∑ _e : V, (2 * ε) ^ 2 := Finset.sum_le_sum fun e _ ↦ by
          rw [PiLp.sub_apply, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_greedyVec_sub_le_of_chainPrefix σ hε e) 2
      _ = (2 * Real.sqrt (Fintype.card V : ℝ) * ε) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, mul_pow, mul_pow,
            Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  simpa only [add_sub_cancel] using (norm_add_le (WithLp.toLp 2 (greedyVec H σ))
    (WithLp.toLp 2 (greedyVec H_tilde σ) - WithLp.toLp 2 (greedyVec H σ))).trans
    (add_le_add (norm_toLp_greedyVec_sub_le hH hFmono hGmono σ) hdiff)

/-- Subset modular sum discrepancy for an `ε`-approximate oracle along `σ`:
`|∑ i ∈ S, greedyVec H_tilde σ i - ∑ i ∈ S, greedyVec H σ i| ≤ 2 * ε * S.card`. -/
theorem abs_sum_greedyVec_sub_le [DecidableEq V] {n : ℕ} {H_tilde H : Finset V → ℝ} {ε : ℝ}
    (σ : Fin n ≃ V)
    (hε : ∀ k : Fin (n + 1), |H_tilde (chainPrefix σ k) - H (chainPrefix σ k)| ≤ ε)
    (S : Finset V) :
    |∑ i ∈ S, greedyVec H_tilde σ i - ∑ i ∈ S, greedyVec H σ i| ≤ 2 * ε * (S.card : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
    abs_greedyVec_sub_le_of_chainPrefix σ hε i).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul]; ring))

/-- Approximate Lovász rounding lemma: for normalized `H` (`H ∅ = 0`), `s ∈ [0, 1]^V`, and any
nonincreasing enumeration `σ` of `s`, if `H_tilde` approximates `H` within `ε` along every chain
prefix of `σ`, then any minimizer `k_hat` of `H_tilde (chainPrefix σ k)` satisfies
`H (chainPrefix σ k_hat) ≤ lovaszExtension H_tilde s.ofLp + 2 * ε`. -/
theorem chainPrefix_min_le_lovaszExtension_approx [Fintype V] {H_tilde H : Finset V → ℝ} {ε : ℝ}
    (hH0 : H ∅ = 0) {s : EuclideanSpace ℝ V} (hs : s ∈ unitCube V)
    {σ : Fin (Fintype.card V) ≃ V} (hσ : Antitone (s.ofLp ∘ σ))
    (hε : ∀ k : Fin (Fintype.card V + 1),
      |H_tilde (chainPrefix σ k) - H (chainPrefix σ k)| ≤ ε)
    {k_hat : Fin (Fintype.card V + 1)}
    (hk_min : ∀ k : Fin (Fintype.card V + 1),
      H_tilde (chainPrefix σ k_hat) ≤ H_tilde (chainPrefix σ k)) :
    H (chainPrefix σ k_hat) ≤ lovaszExtension H_tilde s.ofLp + 2 * ε := by
  classical
  have hM0 : H_tilde (chainPrefix σ k_hat) ≤ H_tilde ∅ := by simpa [chainPrefix_zero] using hk_min 0
  have h0_le : H_tilde ∅ ≤ ε := by
    simpa [chainPrefix_zero, hH0] using (le_abs_self _).trans (hε 0)
  have hk_err : H (chainPrefix σ k_hat) ≤ H_tilde (chainPrefix σ k_hat) + ε := by
    have h := hε k_hat; rw [abs_sub_comm] at h; linarith [(le_abs_self _).trans h]
  have hM_le_lov :
      H_tilde (chainPrefix σ k_hat) - H_tilde ∅ ≤ lovaszExtension H_tilde s.ofLp := by
    by_cases hne : Nonempty V
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (@Fintype.card_pos V _ hne).ne'
      let σ' : Fin (m + 1) ≃ V := (finCongr hm.symm).trans σ
      have hσ' : Antitone (s.ofLp ∘ σ') := fun _ _ hij ↦ hσ (Fin.le_def.mpr hij)
      set M := H_tilde (chainPrefix σ k_hat)
      rw [lovaszExtension_eq_sum_greedyVec H_tilde hσ',
        sum_mul_eq_sum_sub_mul_chainPrefix σ' s.ofLp (greedyVec H_tilde σ')]
      simp_rw [sum_greedyVec_chainPrefix, sum_greedyVec_univ]
      have hM_pref : ∀ j : Fin m, M ≤ H_tilde (chainPrefix σ' j.castSucc.succ) := fun j ↦ by
        rw [show chainPrefix σ' j.castSucc.succ = chainPrefix σ (finCongr hm.symm j.castSucc).succ
          by ext e; simp [σ', mem_chainPrefix_iff, Fin.val_castSucc]]
        exact hk_min _
      have hM_univ : M ≤ H_tilde Finset.univ := by
        simpa [chainPrefix_last] using hk_min (Fin.last (Fintype.card V))
      have hsum_ge :
          (∑ j : Fin m, (s.ofLp (σ' j.castSucc) - s.ofLp (σ' j.succ)) * (M - H_tilde ∅)) +
            s.ofLp (σ' (Fin.last m)) * (M - H_tilde ∅) ≤
          ∑ j : Fin m, (s.ofLp (σ' j.castSucc) - s.ofLp (σ' j.succ)) *
              (H_tilde (chainPrefix σ' j.castSucc.succ) - H_tilde ∅) +
            s.ofLp (σ' (Fin.last m)) * (H_tilde Finset.univ - H_tilde ∅) :=
        add_le_add (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (sub_le_sub_right (hM_pref j) _) (sub_nonneg.mpr (hσ' (Fin.castSucc_le_succ j))))
          (mul_le_mul_of_nonneg_left (sub_le_sub_right hM_univ _) (hs (σ' (Fin.last m))).1)
      rw [← Finset.sum_mul, ← add_mul] at hsum_ge; dsimp only [Function.comp_def] at hsum_ge
      rw [sum_sub_succ_add_last (fun k ↦ s (σ' k))] at hsum_ge
      exact (by nlinarith [(hs (σ' 0)).2, sub_nonpos.mpr hM0] :
        M - H_tilde ∅ ≤ s (σ' 0) * (M - H_tilde ∅)).trans hsum_ge
    · have hcard0 : Fintype.card V = 0 := @Fintype.card_eq_zero V _ (not_nonempty_iff.mp hne)
      obtain rfl : k_hat = 0 := Fin.ext (by have := k_hat.isLt; omega)
      rw [chainPrefix_zero, sub_self, show s.ofLp = 0 by ext i; exact False.elim (hne ⟨i⟩),
        lovaszExtension_zero]
  linarith

/-- Deterministic error-propagation guarantee for PGM with an approximate per-step oracle
`H_tilde : ℕ → Finset V → ℝ`: if every chain-prefix evaluation along steps `t < T` is accurate
within `ε`, then any best iterate `t_hat < T` and best superlevel chain prefix `k_hat` satisfy
`H (chainPrefix (pgmOrder (s t_hat)) k_hat) ≤ α⁻¹ * F S_star - β * G S_star +
2 * ε * (S_star.card + 1) + R * L_eff / √T` where `L_eff = F univ + G univ + 2 * √|V| * ε`. -/
theorem noisy_pgm_bound_of_approx [Fintype V] [DecidableEq V] [Nonempty V]
    {H F G : Finset V → ℝ} {H_tilde : ℕ → Finset V → ℝ} {α β ε : ℝ} {T : ℕ}
    (hH : ∀ S : Finset V, H S = F S - G S) (hF0 : F ∅ = 0) (hG0 : G ∅ = 0)
    (hF : IsWeaklyDRSubmodular F α) (hG : IsWeaklyDRSupermodular G β)
    (hFmono : Monotone F) (hGmono : Monotone G)
    {s₁ : EuclideanSpace ℝ V} (hs₁ : s₁ ∈ unitCube V) (S_star : Finset V)
    (hL_eff_pos : 0 < F Finset.univ + G Finset.univ + 2 * Real.sqrt (Fintype.card V : ℝ) * ε)
    (hT : 1 ≤ T)
    (h_approx : ∀ t < T, ∀ k : Fin (Fintype.card V + 1),
      let s_t := noisyPgmIterate H_tilde
        (2 * Real.sqrt (Fintype.card V : ℝ) /
          ((F Finset.univ + G Finset.univ + 2 * Real.sqrt (Fintype.card V : ℝ) * ε) *
            Real.sqrt (T : ℝ))) s₁ t
      |H_tilde t (chainPrefix (pgmOrder s_t) k) - H (chainPrefix (pgmOrder s_t) k)| ≤ ε) :
    let R : ℝ := 2 * Real.sqrt (Fintype.card V : ℝ)
    let L_eff : ℝ := F Finset.univ + G Finset.univ + 2 * Real.sqrt (Fintype.card V : ℝ) * ε
    let η : ℝ := R / (L_eff * Real.sqrt (T : ℝ))
    let s := noisyPgmIterate H_tilde η s₁
    ∀ t_hat < T,
      (∀ t < T, lovaszExtension (H_tilde t_hat) (s t_hat).ofLp ≤
        lovaszExtension (H_tilde t) (s t).ofLp) →
      ∀ k_hat : Fin (Fintype.card V + 1),
        (∀ k : Fin (Fintype.card V + 1),
          H_tilde t_hat (chainPrefix (pgmOrder (s t_hat)) k_hat) ≤
            H_tilde t_hat (chainPrefix (pgmOrder (s t_hat)) k)) →
        H (chainPrefix (pgmOrder (s t_hat)) k_hat) ≤
          α⁻¹ * F S_star - β * G S_star + 2 * ε * ((S_star.card : ℝ) + 1) +
            R * L_eff / Real.sqrt (T : ℝ) := by
  intro R L_eff η s t_hat ht_hat ht_min k_hat hk_min
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  let g : ℕ → EuclideanSpace ℝ V := fun t ↦ WithLp.toLp 2 (greedyVec (H_tilde t) (pgmOrder (s t)))
  have hstep : ∀ t < T,
      s (t + 1) = Metric.nearestPointProj (unitCube V) (s t - η • g t) := fun t _ ↦ by
    change pgmStep (H_tilde t) η (s t) = _; rw [pgmStep_def, pgmStepWithOrder_def]
  have havg := noisy_pgm_opt_avg_le (nonempty_unitCube V) (isClosed_unitCube V)
    (convex_unitCube V) (setIndicator_mem_unitCube S_star) (by positivity : 0 < R) hL_eff_pos hT
    hstep (norm_sub_le_two_mul_sqrt_card hs₁ (setIndicator_mem_unitCube S_star))
    (fun t ht ↦ by simpa only [hF0, hG0, sub_zero] using
      norm_toLp_greedyVec_sub_le_approx hH hFmono hGmono (pgmOrder (s t)) (h_approx t ht))
  have hpair : ∀ t < T,
      lovaszExtension (H_tilde t) (s t).ofLp -
        (α⁻¹ * F S_star - β * G S_star + 2 * ε * (S_star.card : ℝ)) ≤
      ⟪g t, s t - setIndicator S_star⟫_ℝ := fun t ht ↦ by
    rw [inner_greedyVec_sub_indicator_approx (H_tilde t) (s t) S_star]
    have hma := lem_modular_approx hH hF0 hG0 hF hG (noisyPgmIterate_mem_unitCube H_tilde η hs₁ t)
      (pgmOrder_antitone (s t))
    linarith [hma.2.1 S_star,
      (le_abs_self _).trans (abs_sum_greedyVec_sub_le (pgmOrder (s t)) (h_approx t ht) S_star)]
  have hsum_div := div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun t ht ↦ hpair t (Finset.mem_range.mp ht)) hT_pos.le
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_div,
    mul_div_cancel_left₀ _ hT_pos.ne'] at hsum_div
  linarith [(le_div_iff₀ hT_pos).mpr (by
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (T : ℝ)] using
        Finset.sum_le_sum fun t ht ↦ ht_min t (Finset.mem_range.mp ht)),
    chainPrefix_min_le_lovaszExtension_approx (by rw [hH ∅, hF0, hG0, sub_zero])
      (noisyPgmIterate_mem_unitCube H_tilde η hs₁ t_hat) (pgmOrder_antitone (s t_hat))
      (h_approx t_hat ht_hat) hk_min]

/-- Stationary deterministic approximate-oracle PGM guarantee for `pgmIterate H_tilde η s₁`,
obtained by specializing `noisy_pgm_bound_of_approx` to a constant oracle `fun _ ↦ H_tilde`. -/
theorem pgm_bound_of_approx [Fintype V] [DecidableEq V] [Nonempty V]
    {H F G H_tilde : Finset V → ℝ} {α β ε : ℝ} {T : ℕ}
    (hH : ∀ S : Finset V, H S = F S - G S) (hF0 : F ∅ = 0) (hG0 : G ∅ = 0)
    (hF : IsWeaklyDRSubmodular F α) (hG : IsWeaklyDRSupermodular G β)
    (hFmono : Monotone F) (hGmono : Monotone G)
    {s₁ : EuclideanSpace ℝ V} (hs₁ : s₁ ∈ unitCube V) (S_star : Finset V)
    (hL_eff_pos : 0 < F Finset.univ + G Finset.univ + 2 * Real.sqrt (Fintype.card V : ℝ) * ε)
    (hT : 1 ≤ T) (h_approx : ∀ S : Finset V, |H_tilde S - H S| ≤ ε) :
    let R : ℝ := 2 * Real.sqrt (Fintype.card V : ℝ)
    let L_eff : ℝ := F Finset.univ + G Finset.univ + 2 * Real.sqrt (Fintype.card V : ℝ) * ε
    let η : ℝ := R / (L_eff * Real.sqrt (T : ℝ))
    let s := pgmIterate H_tilde η s₁
    ∀ t_hat < T,
      (∀ t < T, lovaszExtension H_tilde (s t_hat).ofLp ≤ lovaszExtension H_tilde (s t).ofLp) →
      ∀ k_hat : Fin (Fintype.card V + 1),
        (∀ k : Fin (Fintype.card V + 1),
          H_tilde (chainPrefix (pgmOrder (s t_hat)) k_hat) ≤
            H_tilde (chainPrefix (pgmOrder (s t_hat)) k)) →
        H (chainPrefix (pgmOrder (s t_hat)) k_hat) ≤
          α⁻¹ * F S_star - β * G S_star + 2 * ε * ((S_star.card : ℝ) + 1) +
            R * L_eff / Real.sqrt (T : ℝ) := by
  intro R L_eff η s t_hat ht_hat ht_min k_hat hk_min
  have hbound := noisy_pgm_bound_of_approx (H_tilde := fun _ ↦ H_tilde) hH hF0 hG0 hF hG hFmono
    hGmono hs₁ S_star hL_eff_pos hT (fun _ _ _ ↦ h_approx _)
  simp only [noisyPgmIterate_const_apply] at hbound
  exact hbound t_hat ht_hat ht_min k_hat hk_min

end IterateAndDeterministic

section StochasticApproximateOracle

/-- Repaired probabilistic guarantee for PGM with a per-step approximate oracle
`H_tilde : ℕ → Ω → Finset V → ℝ`: assuming at each step `t < T` that the adaptive chain-prefix
queries `S_{t,k}` are measurable and independent of the fresh oracle realization `H_tilde t`, and
that `ℙ(|H_tilde t A - H A| > ε) ≤ δ` for every fixed `A ⊆ V` with `ε = ε' / (8 d)`,
`L_eff = L + 2 √d ε`, `T ≥ (4 √d L_eff / ε')^2`, and `(d + 1) T δ ≤ δ'`, every minimizer
`(t_hat, k_hat)` satisfies `H S_hat ≤ α⁻¹ F(S*) - β G(S*) + ε'` with probability at least
`1 - δ'`. -/
theorem prop_approximate_oracle_fresh {V Ω : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ]
    {H F G : Finset V → ℝ} {H_tilde : ℕ → Ω → Finset V → ℝ} {α β ε' δ' δ : ℝ} {T : ℕ}
    (hH : ∀ S : Finset V, H S = F S - G S) (hF0 : F ∅ = 0) (hG0 : G ∅ = 0)
    (hF : IsWeaklyDRSubmodular F α) (hG : IsWeaklyDRSupermodular G β)
    (hFmono : Monotone F) (hGmono : Monotone G)
    {s₁ : EuclideanSpace ℝ V} (hs₁ : s₁ ∈ unitCube V) (S_star : Finset V)
    (hε' : 0 < ε') (hT : 1 ≤ T)
    (hT_bound :
      (4 * Real.sqrt (Fintype.card V : ℝ) *
        (F Finset.univ + G Finset.univ +
          2 * Real.sqrt (Fintype.card V : ℝ) * (ε' / (8 * (Fintype.card V : ℝ)))) / ε') ^ 2 ≤
        (T : ℝ))
    (hδ_bound : ((Fintype.card V + 1 : ℕ) : ℝ) * (T : ℝ) * δ ≤ δ')
    (h_meas : ∀ t < T, ∀ k : Fin (Fintype.card V + 1),
      Measurable (fun ω ↦ chainPrefix (pgmOrder (noisyPgmIterate (fun n ↦ H_tilde n ω)
        (2 * Real.sqrt (Fintype.card V : ℝ) /
          ((F Finset.univ + G Finset.univ +
            2 * Real.sqrt (Fintype.card V : ℝ) * (ε' / (8 * (Fintype.card V : ℝ)))) *
              Real.sqrt (T : ℝ))) s₁ t)) k))
    (h_indep : ∀ t < T, ∀ k : Fin (Fintype.card V + 1),
      ProbabilityTheory.IndepFun
        (fun ω ↦ chainPrefix (pgmOrder (noisyPgmIterate (fun n ↦ H_tilde n ω)
          (2 * Real.sqrt (Fintype.card V : ℝ) /
            ((F Finset.univ + G Finset.univ +
              2 * Real.sqrt (Fintype.card V : ℝ) * (ε' / (8 * (Fintype.card V : ℝ)))) *
                Real.sqrt (T : ℝ))) s₁ t)) k)
        (H_tilde t) ℙ)
    (h_oracle : ∀ t < T, ∀ A : Finset V,
      ℙ.real {ω | ε' / (8 * (Fintype.card V : ℝ)) < |H_tilde t ω A - H A|} ≤ δ) :
    let ε : ℝ := ε' / (8 * (Fintype.card V : ℝ))
    let L_eff : ℝ := F Finset.univ + G Finset.univ + 2 * Real.sqrt (Fintype.card V : ℝ) * ε
    let R : ℝ := 2 * Real.sqrt (Fintype.card V : ℝ)
    let η : ℝ := R / (L_eff * Real.sqrt (T : ℝ))
    1 - δ' ≤ ℙ.real {ω | ∀ t_hat < T,
      (∀ t < T,
        lovaszExtension (H_tilde t_hat ω)
          (noisyPgmIterate (fun n ↦ H_tilde n ω) η s₁ t_hat).ofLp ≤
        lovaszExtension (H_tilde t ω) (noisyPgmIterate (fun n ↦ H_tilde n ω) η s₁ t).ofLp) →
      ∀ k_hat : Fin (Fintype.card V + 1),
        (∀ k : Fin (Fintype.card V + 1),
          H_tilde t_hat ω (chainPrefix (pgmOrder
            (noisyPgmIterate (fun n ↦ H_tilde n ω) η s₁ t_hat)) k_hat) ≤
          H_tilde t_hat ω (chainPrefix (pgmOrder
            (noisyPgmIterate (fun n ↦ H_tilde n ω) η s₁ t_hat)) k)) →
        H (chainPrefix (pgmOrder (noisyPgmIterate (fun n ↦ H_tilde n ω) η s₁ t_hat)) k_hat) ≤
          α⁻¹ * F S_star - β * G S_star + ε'} := by
  intro ε L_eff R η
  have hL_eff_pos : 0 < L_eff := by
    have : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have := hF0 ▸ hFmono (Finset.empty_subset Finset.univ)
    have := hG0 ▸ hGmono (Finset.empty_subset Finset.univ); dsimp only [L_eff, ε]; positivity
  let Q : ℕ → Fin (Fintype.card V + 1) → Ω → Finset V := fun t k ω ↦
    chainPrefix (pgmOrder (noisyPgmIterate (fun n ↦ H_tilde n ω) η s₁ t)) k
  let badSlot : ℕ → Fin (Fintype.card V + 1) → Set Ω := fun t k ↦
    {ω | ε < |H_tilde t ω (Q t k ω) - H (Q t k ω)|}
  have hslot_le : ∀ t < T, ∀ k : Fin (Fintype.card V + 1), ℙ.real (badSlot t k) ≤ δ :=
    fun t ht k ↦ by
    have hsplit : badSlot t k =
        ⋃ A : Finset V, ((Q t k) ⁻¹' {A}) ∩ {ω | ε < |H_tilde t ω A - H A|} := by
      ext ω; simp only [badSlot, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨Q t k ω, rfl, h⟩, fun ⟨A, hA, h⟩ ↦ hA ▸ h⟩
    have h_part : ∑ A : Finset V, ℙ.real ((Q t k) ⁻¹' {A}) = 1 := by
      simpa [MeasureTheory.measureReal_def,
        show (⋃ A : Finset V, (Q t k) ⁻¹' {A}) = Set.univ from by ext ω; simp] using
        (MeasureTheory.measureReal_iUnion_fintype (μ := ℙ)
          (f := fun A : Finset V ↦ (Q t k) ⁻¹' {A})
          (fun _ _ hAB ↦ Set.disjoint_left.mpr fun _ hA hB ↦ hAB (hA.symm.trans hB))
          (fun A ↦ (h_meas t ht k) (measurableSet_singleton A))
          (fun _ ↦ MeasureTheory.measure_ne_top ℙ _)).symm
    have h_term : ∀ A : Finset V,
        ℙ.real (((Q t k) ⁻¹' {A}) ∩ {ω | ε < |H_tilde t ω A - H A|}) =
          ℙ.real ((Q t k) ⁻¹' {A}) * ℙ.real {ω | ε < |H_tilde t ω A - H A|} := fun A ↦ by
      let E_A : Set (Finset V → ℝ) := {f | ε < |f A - H A|}
      have h_eval : Measurable (fun f : Finset V → ℝ ↦ f A) := measurable_pi_apply A
      have hmul : ℙ (Q t k ⁻¹' {A} ∩ (H_tilde t) ⁻¹' E_A) =
          ℙ (Q t k ⁻¹' {A}) * ℙ ((H_tilde t) ⁻¹' E_A) :=
        (h_indep t ht k).measure_inter_preimage_eq_mul {A} E_A (measurableSet_singleton A)
          (measurableSet_lt measurable_const (continuous_abs.measurable.comp (h_eval.sub_const _)))
      simp only [MeasureTheory.measureReal_def,
        show {ω | ε < |H_tilde t ω A - H A|} = (H_tilde t) ⁻¹' E_A from rfl,
        hmul, ENNReal.toReal_mul]
    rw [hsplit]; refine (MeasureTheory.measureReal_iUnion_fintype_le _).trans ?_
    simp_rw [h_term]
    exact (Finset.sum_le_sum fun A _ ↦ mul_le_mul_of_nonneg_left (h_oracle t ht A)
      MeasureTheory.measureReal_nonneg).trans_eq (by rw [← Finset.sum_mul, h_part, one_mul])
  refine measureReal_ge_one_sub_of_compl_subset
    (fun ω hω t_hat ht_hat ht_min k_hat hk_min ↦ ?_)
    ((MeasureTheory.measureReal_biUnion_finset_le (Finset.range T) _).trans
      ((Finset.sum_le_sum fun _ _ ↦ MeasureTheory.measureReal_iUnion_fintype_le _).trans
        ((Finset.sum_le_sum fun t ht ↦
          Finset.sum_le_sum fun k _ ↦ hslot_le t (Finset.mem_range.mp ht) k).trans
          (le_of_eq_of_le (by simp only [Finset.sum_const, Finset.card_univ, Finset.card_range,
            Fintype.card_fin, nsmul_eq_mul]; ring) hδ_bound))))
  linarith [noisy_pgm_bound_of_approx hH hF0 hG0 hF hG hFmono hGmono hs₁ S_star hL_eff_pos hT
      (fun t ht k ↦ not_lt.mp fun hlt ↦
        hω (Set.mem_iUnion₂.mpr ⟨t, Finset.mem_range.mpr ht, Set.mem_iUnion.mpr ⟨k, hlt⟩⟩))
      t_hat ht_hat ht_min k_hat hk_min,
    approx_eps_bound hε' hT hL_eff_pos hT_bound S_star]

/-- Instantiation of `prop_approximate_oracle_fresh` for any mutually independent discrete
random seed family `X : Fin T → Ω → α` driving per-step oracle maps
`q : Fin T → α → Finset V → ℝ`, automatically establishing the required measurability and
step-wise independence hypotheses. -/
theorem prop_approximate_oracle_of_iIndepFun_discrete {V Ω α : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [MeasurableSpace Ω] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Countable α] {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ]
    {H F G : Finset V → ℝ} {αp β ε' δ' δ : ℝ} {T : ℕ}
    (hH : ∀ S : Finset V, H S = F S - G S) (hF0 : F ∅ = 0) (hG0 : G ∅ = 0)
    (hF : IsWeaklyDRSubmodular F αp) (hG : IsWeaklyDRSupermodular G β)
    (hFmono : Monotone F) (hGmono : Monotone G)
    {s₁ : EuclideanSpace ℝ V} (hs₁ : s₁ ∈ unitCube V) (S_star : Finset V)
    (hε' : 0 < ε') (hT : 1 ≤ T)
    (hT_bound :
      (4 * Real.sqrt (Fintype.card V : ℝ) *
        (F Finset.univ + G Finset.univ +
          2 * Real.sqrt (Fintype.card V : ℝ) * (ε' / (8 * (Fintype.card V : ℝ)))) / ε') ^ 2 ≤
        (T : ℝ))
    (hδ_bound : ((Fintype.card V + 1 : ℕ) : ℝ) * (T : ℝ) * δ ≤ δ')
    {X : Fin T → Ω → α} (hX_indep : ProbabilityTheory.iIndepFun X ℙ)
    (hX_meas : ∀ i : Fin T, Measurable (X i))
    (q : Fin T → α → Finset V → ℝ)
    (h_oracle : ∀ (t : Fin T) (A : Finset V),
      1 - δ ≤ ℙ.real {ω | |q t (X t ω) A - H A| ≤ ε' / (8 * (Fintype.card V : ℝ))}) :
    let H_tilde : ℕ → Ω → Finset V → ℝ := fun t ω ↦
      if ht : t < T then q ⟨t, ht⟩ (X ⟨t, ht⟩ ω) else H
    let ε : ℝ := ε' / (8 * (Fintype.card V : ℝ))
    let L_eff : ℝ := F Finset.univ + G Finset.univ + 2 * Real.sqrt (Fintype.card V : ℝ) * ε
    let R : ℝ := 2 * Real.sqrt (Fintype.card V : ℝ)
    let η : ℝ := R / (L_eff * Real.sqrt (T : ℝ))
    1 - δ' ≤ ℙ.real {ω | ∀ t_hat < T,
      (∀ t < T,
        lovaszExtension (H_tilde t_hat ω)
          (noisyPgmIterate (fun n ↦ H_tilde n ω) η s₁ t_hat).ofLp ≤
        lovaszExtension (H_tilde t ω) (noisyPgmIterate (fun n ↦ H_tilde n ω) η s₁ t).ofLp) →
      ∀ k_hat : Fin (Fintype.card V + 1),
        (∀ k : Fin (Fintype.card V + 1),
          H_tilde t_hat ω (chainPrefix (pgmOrder
            (noisyPgmIterate (fun n ↦ H_tilde n ω) η s₁ t_hat)) k_hat) ≤
          H_tilde t_hat ω (chainPrefix (pgmOrder
            (noisyPgmIterate (fun n ↦ H_tilde n ω) η s₁ t_hat)) k)) →
        H (chainPrefix (pgmOrder (noisyPgmIterate (fun n ↦ H_tilde n ω) η s₁ t_hat)) k_hat) ≤
          αp⁻¹ * F S_star - β * G S_star + ε'} := by
  intro H_tilde ε L_eff R η
  have h_traj : ∀ t < T, ∃ g : (↥(Finset.univ.filter (fun u : Fin T ↦ u.1 < t)) → α) →
      EuclideanSpace ℝ V,
      ∀ ω : Ω, noisyPgmIterate (fun n ↦ H_tilde n ω) η s₁ t = g (fun u ↦ X u.1 ω) := fun t ht ↦ by
    let S : Finset (Fin T) := Finset.univ.filter (fun u : Fin T ↦ u.1 < t)
    let iterAux : (S → α) → ℕ → EuclideanSpace ℝ V := fun h ↦ noisyPgmIterate (fun n ↦
      if hn : ∃ hnt : n < T, ⟨n, hnt⟩ ∈ S then q ⟨n, hn.1⟩ (h ⟨⟨n, hn.1⟩, hn.2⟩) else H) η s₁
    refine ⟨fun h ↦ iterAux h t, fun ω ↦ ?_⟩
    suffices ∀ n ≤ t, noisyPgmIterate (fun m ↦ H_tilde m ω) η s₁ n =
        iterAux (fun u ↦ X u.1 ω) n from this t le_rfl
    intro n; induction n with
    | zero => exact fun _ ↦ rfl
    | succ m ih =>
      intro hm
      have hmt : m < t := Nat.lt_of_succ_le hm
      have hmT : m < T := hmt.trans ht
      dsimp only [iterAux]; rw [noisyPgmIterate_succ, noisyPgmIterate_succ,
        ih hmt.le]; dsimp only [H_tilde]
      rw [dite_eq_left hmT, dite_eq_left ⟨hmT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmt⟩⟩]
  refine prop_approximate_oracle_fresh hH hF0 hG0 hF hG hFmono hGmono hs₁ S_star hε' hT
    hT_bound hδ_bound (fun t ht k ↦ ?_) (fun t ht k ↦ ?_) fun t ht A ↦ ?_
  · obtain ⟨g, hg⟩ := h_traj t ht
    rw [show (fun ω ↦ chainPrefix (pgmOrder (noisyPgmIterate (fun n ↦ H_tilde n ω) η s₁ t)) k) =
        (fun h ↦ chainPrefix (pgmOrder (g h)) k) ∘ (fun ω u ↦ X u.1 ω) from
      funext fun ω ↦ by simp [hg ω]]
    exact Measurable.of_discrete.comp (measurable_pi_iff.mpr fun u ↦ hX_meas u.1)
  · obtain ⟨g, hg⟩ := h_traj t ht
    let S : Finset (Fin T) := Finset.univ.filter (fun u : Fin T ↦ u.1 < t)
    have hSU : Disjoint S {⟨t, ht⟩} := Finset.disjoint_left.mpr fun u huS huU ↦ by
      rw [Finset.mem_singleton] at huU; rw [Finset.mem_filter] at huS
      exact Nat.lt_irrefl _ (huU ▸ huS.2)
    have h_ind := hX_indep.indepFun_finset S {⟨t, ht⟩} hSU hX_meas
    rw [show (fun ω ↦ chainPrefix (pgmOrder (noisyPgmIterate (fun n ↦ H_tilde n ω) η s₁ t)) k) =
          (fun h : S → α ↦ chainPrefix (pgmOrder (g h)) k) ∘ (fun ω (u : S) ↦ X u.1 ω) from
        funext fun ω ↦ by dsimp only [Function.comp_def, S]; rw [hg ω],
      show H_tilde t = (fun h : ({⟨t, ht⟩} : Finset (Fin T)) → α ↦
            q ⟨t, ht⟩ (h ⟨⟨t, ht⟩, Finset.mem_singleton_self _⟩)) ∘
          (fun ω (u : ({⟨t, ht⟩} : Finset (Fin T))) ↦ X u.1 ω) from
        funext fun ω ↦ by simp [H_tilde, ht]]
    exact h_ind.comp Measurable.of_discrete Measurable.of_discrete
  · have h_meas_set : MeasurableSet {ω | |q ⟨t, ht⟩ (X ⟨t, ht⟩ ω) A - H A| ≤ ε} :=
      measurableSet_le ((Measurable.of_discrete (f := fun a : α ↦ |q ⟨t, ht⟩ a A - H A|)).comp
        (hX_meas ⟨t, ht⟩)) measurable_const
    rw [show {ω | ε < |H_tilde t ω A - H A|} =
        ({ω | |q ⟨t, ht⟩ (X ⟨t, ht⟩ ω) A - H A| ≤ ε})ᶜ from by ext ω; simp [H_tilde, ht, not_le],
      MeasureTheory.measureReal_compl h_meas_set, MeasureTheory.measureReal_def,
      MeasureTheory.measure_univ, ENNReal.toReal_one]
    linarith [h_oracle ⟨t, ht⟩ A]

/-- Stationary stochastic approximate-oracle PGM guarantee for a single random oracle realization
`H_tilde : Ω → Finset V → ℝ`, union-bounded over all `2^|V|` subsets (`2^|V| * δ ≤ δ'`). -/
theorem prop_approximate_oracle_stationary {V Ω : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ]
    {H F G : Finset V → ℝ} {H_tilde : Ω → Finset V → ℝ} {α β ε' δ' δ : ℝ} {T : ℕ}
    (hH : ∀ S : Finset V, H S = F S - G S) (hF0 : F ∅ = 0) (hG0 : G ∅ = 0)
    (hF : IsWeaklyDRSubmodular F α) (hG : IsWeaklyDRSupermodular G β)
    (hFmono : Monotone F) (hGmono : Monotone G)
    {s₁ : EuclideanSpace ℝ V} (hs₁ : s₁ ∈ unitCube V) (S_star : Finset V)
    (hε' : 0 < ε') (hT : 1 ≤ T)
    (hT_bound :
      (4 * Real.sqrt (Fintype.card V : ℝ) *
        (F Finset.univ + G Finset.univ +
          2 * Real.sqrt (Fintype.card V : ℝ) * (ε' / (8 * (Fintype.card V : ℝ)))) / ε') ^ 2 ≤
        (T : ℝ))
    (hδ_bound : (2 ^ Fintype.card V : ℝ) * δ ≤ δ')
    (h_oracle : ∀ S : Finset V,
      ℙ.real {ω | ε' / (8 * (Fintype.card V : ℝ)) < |H_tilde ω S - H S|} ≤ δ) :
    let ε : ℝ := ε' / (8 * (Fintype.card V : ℝ))
    let L_eff : ℝ := F Finset.univ + G Finset.univ + 2 * Real.sqrt (Fintype.card V : ℝ) * ε
    let R : ℝ := 2 * Real.sqrt (Fintype.card V : ℝ)
    let η : ℝ := R / (L_eff * Real.sqrt (T : ℝ))
    1 - δ' ≤ ℙ.real {ω | ∀ t_hat < T,
      (∀ t < T,
        lovaszExtension (H_tilde ω) (pgmIterate (H_tilde ω) η s₁ t_hat).ofLp ≤
        lovaszExtension (H_tilde ω) (pgmIterate (H_tilde ω) η s₁ t).ofLp) →
      ∀ k_hat : Fin (Fintype.card V + 1),
        (∀ k : Fin (Fintype.card V + 1),
          H_tilde ω (chainPrefix (pgmOrder (pgmIterate (H_tilde ω) η s₁ t_hat)) k_hat) ≤
          H_tilde ω (chainPrefix (pgmOrder (pgmIterate (H_tilde ω) η s₁ t_hat)) k)) →
        H (chainPrefix (pgmOrder (pgmIterate (H_tilde ω) η s₁ t_hat)) k_hat) ≤
          α⁻¹ * F S_star - β * G S_star + ε'} := by
  intro ε L_eff R η
  have hL_eff_pos : 0 < L_eff := by
    have : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have := hF0 ▸ hFmono (Finset.empty_subset Finset.univ)
    have := hG0 ▸ hGmono (Finset.empty_subset Finset.univ); dsimp only [L_eff, ε]; positivity
  refine measureReal_ge_one_sub_of_compl_subset
    (fun ω hω t_hat ht_hat ht_min k_hat hk_min ↦ ?_)
    ((MeasureTheory.measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_sum fun S _ ↦ h_oracle S).trans
        (by simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_finset,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] using hδ_bound)))
  linarith [pgm_bound_of_approx hH hF0 hG0 hF hG hFmono hGmono hs₁ S_star hL_eff_pos hT
      (fun S ↦ not_lt.mp fun hlt ↦ hω (Set.mem_iUnion.mpr ⟨S, hlt⟩))
      t_hat ht_hat ht_min k_hat hk_min,
    approx_eps_bound hε' hT hL_eff_pos hT_bound S_star]

private def cexApproxF (S : Finset (Fin 2)) : ℝ := ∑ i ∈ S, if i = 0 then 100 else 10
private def cexApproxG (S : Finset (Fin 2)) : ℝ := ∑ i ∈ S, if i = 0 then 105 else 0
private def cexApproxH (S : Finset (Fin 2)) : ℝ := cexApproxF S - cexApproxG S
private def cexApproxOrd0 : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := finCongr (Fintype.card_fin 2)
private def cexApproxOrd1 : Fin (Fintype.card (Fin 2)) ≃ Fin 2 :=
  cexApproxOrd0.trans
    { toFun := ![1, 0], invFun := ![1, 0], left_inv := by decide, right_inv := by decide }

private lemma cexApproxH_vals : cexApproxH ∅ = 0 ∧ cexApproxH {0} = -5 ∧ cexApproxH {1} = 10 ∧
    cexApproxH {0, 1} = 5 := by norm_num [cexApproxH, cexApproxF, cexApproxG]

private lemma cexApprox_pgmOrder_ord1 {s : EuclideanSpace ℝ (Fin 2)} (hs : s 0 < s 1) :
    pgmOrder s = cexApproxOrd1 := pgmOrder_eq_of_strictAnti fun i j hij ↦ by
  have hab : cexApproxOrd0 i < cexApproxOrd0 j := hij
  change s (![1, 0] (cexApproxOrd0 j)) < s (![1, 0] (cexApproxOrd0 i))
  generalize cexApproxOrd0 i = a at hab; generalize cexApproxOrd0 j = b at hab
  fin_cases a <;> fin_cases b <;> simp_all

private lemma cexApprox_greedy_ord1 (H_step : Finset (Fin 2) → ℝ) :
    greedyVec H_step cexApproxOrd1 0 = H_step {0, 1} - H_step {1} ∧
    greedyVec H_step cexApproxOrd1 1 = H_step {1} - H_step ∅ := ⟨by
  conv_lhs => rw [show (0 : Fin 2) = cexApproxOrd1 1 by decide, greedyVec_sigma]
  rw [show chainPrefix cexApproxOrd1 (1 : Fin (Fintype.card (Fin 2))).succ = {0, 1} by decide,
    show chainPrefix cexApproxOrd1 (1 : Fin (Fintype.card (Fin 2))).castSucc = {1} by decide], by
  conv_lhs => rw [show (1 : Fin 2) = cexApproxOrd1 0 by decide, greedyVec_sigma]
  rw [show chainPrefix cexApproxOrd1 (0 : Fin (Fintype.card (Fin 2))).succ = {1} by decide,
    show chainPrefix cexApproxOrd1 (0 : Fin (Fintype.card (Fin 2))).castSucc = ∅ by decide]⟩

private lemma cexApprox_lov_ge {H_step : Finset (Fin 2) → ℝ} (h0 : H_step ∅ = 0)
    (h01 : H_step {0} = -5) (h012 : H_step {0, 1} = 5) {s : EuclideanSpace ℝ (Fin 2)}
    (hs : s ∈ unitCube (Fin 2)) (hle : s 1 ≤ s 0) : -5 ≤ lovaszExtension H_step s.ofLp := by
  have hanti : Antitone (s.ofLp ∘ cexApproxOrd0) := fun i j hij ↦ by
    have hab : cexApproxOrd0 i ≤ cexApproxOrd0 j := hij
    change s (cexApproxOrd0 j) ≤ s (cexApproxOrd0 i)
    generalize cexApproxOrd0 i = a at hab; generalize cexApproxOrd0 j = b at hab
    fin_cases a <;> fin_cases b <;> simp_all
  rw [lovaszExtension_eq_sum_greedyVec H_step hanti, Fin.sum_univ_two]
  change -5 ≤ s 0 * greedyVec H_step cexApproxOrd0 0 + s 1 * greedyVec H_step cexApproxOrd0 1
  rw [show greedyVec H_step cexApproxOrd0 0 = -5 by
      rw [show (0 : Fin 2) = cexApproxOrd0 0 by decide, greedyVec_sigma,
        show chainPrefix cexApproxOrd0 (0 : Fin (Fintype.card (Fin 2))).succ = {0} by decide,
        show chainPrefix cexApproxOrd0 (0 : Fin (Fintype.card (Fin 2))).castSucc = ∅ by decide,
        h01, h0, sub_zero],
    show greedyVec H_step cexApproxOrd0 1 = 10 by
      rw [show (1 : Fin 2) = cexApproxOrd0 1 by decide, greedyVec_sigma,
        show chainPrefix cexApproxOrd0 (1 : Fin (Fintype.card (Fin 2))).succ = {0, 1} by decide,
        show chainPrefix cexApproxOrd0 (1 : Fin (Fintype.card (Fin 2))).castSucc = {0} by decide,
        h012, h01]; norm_num]
  nlinarith [(hs 0).1, (hs 0).2, (hs 1).1, (hs 1).2]

private lemma cexApprox_traj (H_step : ℕ → Finset (Fin 2) → ℝ) {t_star : ℕ}
    (ht_star : t_star < 1024)
    (hclean : ∀ u < t_star, ∀ S : Finset (Fin 2), H_step u S = cexApproxH S)
    (u : ℕ) (hu : u ≤ t_star) :
    noisyPgmIterate H_step (1 / 184900) (setIndicator ({1} : Finset (Fin 2))) u 0 =
      5 * (u : ℝ) * (1 / 184900) ∧
    noisyPgmIterate H_step (1 / 184900) (setIndicator ({1} : Finset (Fin 2))) u 1 =
      1 - 10 * (u : ℝ) * (1 / 184900) := by
  induction u with
  | zero => simp [setIndicator_apply]
  | succ k ih =>
    obtain ⟨hk0, hk1⟩ := ih (Nat.le_of_succ_le hu)
    have hk_lt : k < t_star := Nat.lt_of_succ_le hu
    have hk_ord := cexApprox_pgmOrder_ord1 (by
      rw [hk0, hk1]
      linarith [show (k : ℝ) ≤ 1023 by exact_mod_cast Nat.le_pred_of_lt (hk_lt.trans ht_star)])
    obtain ⟨hg0, hg1⟩ := cexApprox_greedy_ord1 (H_step k)
    simp only [hclean k hk_lt, cexApproxH_vals.1, cexApproxH_vals.2.2.1,
      cexApproxH_vals.2.2.2] at hg0 hg1
    rw [noisyPgmIterate_succ, pgmStep_def, hk_ord, pgmStepWithOrder_def]
    have hkr1 : ((k + 1 : ℕ) : ℝ) ≤ 1024 := by
      exact_mod_cast Nat.succ_le_of_lt (hk_lt.trans ht_star)
    constructor <;> rw [nearestPointProj_unitCube_apply]
    · change max 0 (min 1 (noisyPgmIterate _ _ _ k 0 - (1 / 184900) * greedyVec _ _ 0)) = _
      rw [hk0, hg0, show 5 * (k : ℝ) * (1 / 184900) - (1 / 184900) * (5 - 10) =
          5 * ((k + 1 : ℕ) : ℝ) * (1 / 184900) by push_cast; ring,
        min_eq_right (by linarith), max_eq_right (by positivity)]
    · change max 0 (min 1 (noisyPgmIterate _ _ _ k 1 - (1 / 184900) * greedyVec _ _ 1)) = _
      rw [hk1, hg1, show 1 - 10 * (k : ℝ) * (1 / 184900) - (1 / 184900) * (10 - 0) =
          1 - 10 * ((k + 1 : ℕ) : ℝ) * (1 / 184900) by push_cast; ring,
        min_eq_right (by linarith), max_eq_right (by linarith)]

/-- Counterexample refuting the unscaled `δ = δ' ε'^2 / (32 d^2)` formula: on `Fin 2` with
normalized modular `F, G`, `L = 215`, `ε' = δ' = 1 / 2`, `ε = 1 / 32`, `δ = 1 / 1024`, and
`T = 5916800`, an i.i.d. per-step stochastic oracle satisfying
`ℙ(|H_tilde t S - H S| ≤ ε) ≥ 1 - δ` for every `t < T` and `S ⊆ Fin 2` fails to achieve the
target bound with probability strictly greater than `1 / 2`. -/
theorem prop_approximate_oracle_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ℙ : MeasureTheory.Measure Ω)
      (_ : MeasureTheory.IsProbabilityMeasure ℙ)
      (F G H : Finset (Fin 2) → ℝ) (H_tilde : ℕ → Ω → Finset (Fin 2) → ℝ)
      (α β ε' δ' ε δ : ℝ) (S_star : Finset (Fin 2))
      (s₁ : EuclideanSpace ℝ (Fin 2)) (T : ℕ),
      (∀ S, H S = F S - G S) ∧ F ∅ = 0 ∧ G ∅ = 0 ∧
      Monotone F ∧ Monotone G ∧
      IsWeaklyDRSubmodular F α ∧ IsWeaklyDRSupermodular G β ∧
      (∀ S, H S_star ≤ H S) ∧ s₁ ∈ unitCube (Fin 2) ∧
      0 < ε' ∧ ε' < 1 ∧ 0 < δ' ∧ δ' < 1 ∧
      ε = ε' / (8 * (Fintype.card (Fin 2) : ℝ)) ∧
      δ = δ' * ε' ^ 2 / (32 * (Fintype.card (Fin 2) : ℝ) ^ 2) ∧
      0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧
      1 ≤ T ∧
      (T : ℝ) = (4 * Real.sqrt (Fintype.card (Fin 2) : ℝ) *
        (F Finset.univ + G Finset.univ) / ε') ^ 2 ∧
      ProbabilityTheory.iIndepFun (fun t : Fin T ↦ H_tilde t.1) ℙ ∧
      (∀ t < T, ∀ S : Finset (Fin 2),
        1 - δ ≤ ℙ.real {ω | |H_tilde t ω S - H S| ≤ ε} ∧
        ℙ.real {ω | ε < |H_tilde t ω S - H S|} ≤ δ) ∧
      let L : ℝ := F Finset.univ + G Finset.univ
      let R : ℝ := 2 * Real.sqrt (Fintype.card (Fin 2) : ℝ)
      let η : ℝ := R / (L * Real.sqrt (T : ℝ))
      ℙ.real {ω | ∃ t_hat < T,
        (∀ t < T,
          lovaszExtension (H_tilde t_hat ω)
            (noisyPgmIterate (fun n ↦ H_tilde n ω) η s₁ t_hat).ofLp ≤
          lovaszExtension (H_tilde t ω) (noisyPgmIterate (fun n ↦ H_tilde n ω) η s₁ t).ofLp) ∧
        ∃ k_hat : Fin (Fintype.card (Fin 2) + 1),
          (∀ k : Fin (Fintype.card (Fin 2) + 1),
            H_tilde t_hat ω (chainPrefix (pgmOrder
              (noisyPgmIterate (fun n ↦ H_tilde n ω) η s₁ t_hat)) k_hat) ≤
            H_tilde t_hat ω (chainPrefix (pgmOrder
              (noisyPgmIterate (fun n ↦ H_tilde n ω) η s₁ t_hat)) k)) ∧
          H (chainPrefix (pgmOrder
            (noisyPgmIterate (fun n ↦ H_tilde n ω) η s₁ t_hat)) k_hat) ≤
            α⁻¹ * F S_star - β * G S_star + ε'} < 1 - δ' := by
  let T : ℕ := 5916800; let Ω := Fin T → Fin 1024
  let μ₀ : MeasureTheory.Measure (Fin 1024) := ProbabilityTheory.uniformOn Set.univ
  let ℙ : MeasureTheory.Measure Ω := MeasureTheory.Measure.pi (fun _ : Fin T ↦ μ₀)
  let H_tilde : ℕ → Ω → Finset (Fin 2) → ℝ := fun t ω S ↦ if ht : t < T then
    (if S = {1} ∧ ω ⟨t, ht⟩ = 0 then -10000000 else cexApproxH S) else cexApproxH S
  let ε' : ℝ := 1 / 2; let δ' : ℝ := 1 / 2; let ε : ℝ := 1 / 32; let δ : ℝ := 1 / 1024
  let S_star : Finset (Fin 2) := {0}; let s₁ := setIndicator ({1} : Finset (Fin 2))
  let L : ℝ := cexApproxF Finset.univ + cexApproxG Finset.univ
  let R : ℝ := 2 * Real.sqrt (Fintype.card (Fin 2) : ℝ); let η : ℝ := R / (L * Real.sqrt T)
  have hv := cexApproxH_vals; have hL_eq : L = 215 := by norm_num [L, cexApproxF, cexApproxG]
  have hmin : ∀ S : Finset (Fin 2), cexApproxH S_star ≤ cexApproxH S := fun S ↦ by
    rcases (by clear * - S; revert S; decide : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1}) with
      rfl | rfl | rfl | rfl <;> norm_num [S_star, hv]
  have hT2 : (T : ℝ) = (1720 * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num [T]
  have hT_eq : (T : ℝ) = (4 * Real.sqrt (Fintype.card (Fin 2) : ℝ) * L / ε') ^ 2 := by
    rw [hT2, Fintype.card_fin, hL_eq]; dsimp only [ε']; push_cast; ring
  have hη_eq : η = 1 / 184900 := by
    dsimp only [η, R]; rw [Fintype.card_fin, hL_eq, hT2, Real.sqrt_sq (by positivity)]; push_cast
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; norm_num
  have hμ₀_zero : μ₀ ({0} : Set (Fin 1024)) = 1 / 1024 := by
    simp [μ₀, ProbabilityTheory.uniformOn_univ]
  have hμ₀_compl : μ₀ (({0} : Set (Fin 1024))ᶜ) = 1023 / 1024 := by
    rw [MeasureTheory.measure_compl (measurableSet_singleton _) (MeasureTheory.measure_ne_top _ _),
      MeasureTheory.measure_univ, hμ₀_zero]; exact ENNReal.sub_eq_of_eq_add (by finiteness) (by
      rw [← ENNReal.add_div, show (1023 : ENNReal) + 1 = 1024 by norm_num,
        ENNReal.div_self (by norm_num) (by norm_num)])
  have h_iIndep : ProbabilityTheory.iIndepFun (fun t : Fin T ↦ H_tilde t.1) ℙ := by
    rw [show (fun t : Fin T ↦ H_tilde t.1) = fun t ↦ (fun x : Fin 1024 ↦ fun S : Finset (Fin 2) ↦
        if S = {1} ∧ x = 0 then -10000000 else cexApproxH S) ∘ (fun ω : Ω ↦ ω t) from by
      ext t ω S; simp [H_tilde, t.isLt]]
    exact (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin T ↦ μ₀) (X := fun _ x ↦ x)
      (fun _ ↦ aemeasurable_id)).comp _ fun _ ↦ Measurable.of_discrete
  have h_oracle : ∀ t < T, ∀ S : Finset (Fin 2),
      1 - δ ≤ ℙ.real {ω | |H_tilde t ω S - cexApproxH S| ≤ ε} ∧
      ℙ.real {ω | ε < |H_tilde t ω S - cexApproxH S|} ≤ δ := fun t ht S ↦ by
    by_cases hS1 : S = {1}
    · subst hS1
      have h_eq_bad : {ω : Ω | ε < |H_tilde t ω {1} - cexApproxH {1}|} = Set.univ.pi
          (fun j : Fin T ↦ if j = ⟨t, ht⟩ then ({0} : Set (Fin 1024)) else Set.univ) := by
        ext ω; simp only [Set.mem_ofPred_eq]; dsimp only [H_tilde]; rw [dite_eq_left ht]
        by_cases h0 : ω ⟨t, ht⟩ = 0
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, h0⟩ h]
          exact ⟨fun _ j _ ↦ by by_cases hj : j = ⟨t, ht⟩ <;> simp [hj, h0],
            fun _ ↦ by norm_num [ε, hv]⟩
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 h0]
          exact ⟨fun h ↦ absurd h (by norm_num [ε, hv]),
            fun hj ↦ absurd (by simpa using hj ⟨t, ht⟩ (Set.mem_univ _)) h0⟩
      have hmeas_bad : ℙ {ω : Ω | ε < |H_tilde t ω {1} - cexApproxH {1}|} = 1 / 1024 := by
        rw [h_eq_bad, MeasureTheory.Measure.pi_pi, Finset.prod_eq_single ⟨t, ht⟩
          (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [hμ₀_zero]
      rw [show {ω : Ω | |H_tilde t ω {1} - cexApproxH {1}| ≤ ε} =
          ({ω : Ω | ε < |H_tilde t ω {1} - cexApproxH {1}|})ᶜ from by ext ω; simp [not_lt],
        MeasureTheory.measureReal_compl (h_eq_bad ▸ MeasurableSet.univ_pi fun _ ↦ .of_discrete)]
      simp_rw [MeasureTheory.measureReal_def]
      rw [MeasureTheory.measure_univ, ENNReal.toReal_one, hmeas_bad]; dsimp only [δ]; norm_num
    · rw [show {ω : Ω | |H_tilde t ω S - cexApproxH S| ≤ ε} = Set.univ from by
          ext ω; simp [H_tilde, ht, hS1, show (0 : ℝ) ≤ ε by norm_num [ε]],
        show {ω : Ω | ε < |H_tilde t ω S - cexApproxH S|} = ∅ from by
          ext ω; simp [H_tilde, ht, hS1, show ¬ ε < 0 by norm_num [ε]],
        MeasureTheory.measureReal_def, MeasureTheory.measure_univ,
        MeasureTheory.measureReal_empty]; dsimp only [δ]; constructor <;> norm_num
  let goodNoGlitch : Set Ω := {ω : Ω | ∀ i : Fin 1024, ω ⟨i.1, by omega⟩ ≠ 0}
  have hprob_noGlitch : ℙ.real goodNoGlitch = (1023 / 1024 : ℝ) ^ 1024 := by
    let S_init : Finset (Fin T) := Finset.univ.filter (fun j : Fin T ↦ j.1 < 1024)
    have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin T ↦ ¬ j.1 < 1024),
        μ₀ (if j.1 < 1024 then ({0} : Set (Fin 1024))ᶜ else Set.univ) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
    have hmeas : ℙ goodNoGlitch = (1023 / 1024 : ENNReal) ^ 1024 := by
      rw [show goodNoGlitch = Set.univ.pi (fun j : Fin T ↦
          if j.1 < 1024 then ({0} : Set (Fin 1024))ᶜ else Set.univ) from by
          ext ω; simp only [goodNoGlitch, Set.mem_ofPred_eq]
          exact ⟨fun h j _ ↦ by dsimp only; split_ifs with hj <;> [exact h ⟨j.1, hj⟩; trivial],
            fun h i ↦ by simpa [i.isLt] using h ⟨i.1, by omega⟩ (Set.mem_univ _)⟩,
        MeasureTheory.Measure.pi_pi, ← Finset.prod_filter_mul_prod_filter_not
          (Finset.univ : Finset (Fin T)) (fun j : Fin T ↦ j.1 < 1024), h2, mul_one,
        Finset.prod_congr rfl fun j hj ↦ by
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hj).2 h, hμ₀_compl],
        Finset.prod_const, show S_init.card = 1024 by
          rw [show S_init = Finset.univ.image (fun i : Fin 1024 ↦ (⟨i.1, by omega⟩ : Fin T))
            from by ext j; simp only [S_init, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_image]; exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩,
            Finset.card_image_of_injective _ fun _ _ h ↦ Fin.ext (Fin.mk.inj h),
            Finset.card_univ, Fintype.card_fin]]
    rw [MeasureTheory.measureReal_def, hmeas, ENNReal.toReal_pow, ENNReal.toReal_div]; norm_num
  have hnoGlitch_lt : (1023 / 1024 : ℝ) ^ 1024 < 1 / 2 := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 1023 by norm_num) 1024; norm_num at h1
    have hinv : ((1024 / 1023 : ℝ) ^ 1024)⁻¹ < 1 / 2 := by
      rw [← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) (lt_of_lt_of_le (by norm_num) h1)
    simpa only [show (1023 / 1024 : ℝ) = (1024 / 1023 : ℝ)⁻¹ by norm_num, inv_pow] using hinv
  refine ⟨Ω, inferInstance, ℙ, inferInstance, cexApproxF, cexApproxG, cexApproxH, H_tilde,
    1, 1, ε', δ', ε, δ, S_star, s₁, T, fun _ ↦ rfl, by norm_num [cexApproxF],
    by norm_num [cexApproxG],
    fun _ _ h ↦ Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ by split_ifs <;> norm_num,
    fun _ _ h ↦ Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ by split_ifs <;> norm_num,
    (isWeaklyDRModular_iff.mp
      (isWeaklyDRModular_finsetSum (fun i : Fin 2 ↦ if i = 0 then (100 : ℝ) else 10))).1,
    (isWeaklyDRModular_iff.mp
      (isWeaklyDRModular_finsetSum (fun i : Fin 2 ↦ if i = 0 then (105 : ℝ) else 0))).2,
    hmin, setIndicator_mem_unitCube _, by norm_num [ε'], by norm_num [ε'], by norm_num [δ'],
    by norm_num [δ'], by norm_num [ε, ε'], by norm_num [δ, δ', ε'], by norm_num [ε],
    by norm_num [ε], by norm_num [δ], by norm_num [δ], by norm_num [T], hT_eq, h_iIndep,
    h_oracle, lt_of_le_of_lt (MeasureTheory.measureReal_mono ?_) (hprob_noGlitch.trans_lt
      (by rw [show 1 - δ' = 1 / 2 by dsimp only [δ']; norm_num]; exact hnoGlitch_lt))⟩
  intro ω hω_ex; by_contra hglitch
  simp only [goodNoGlitch, Set.mem_ofPred_eq, not_forall, Classical.not_not] at hglitch
  have hex_nat : ∃ t : ℕ, ∃ _ : t < 1024, ω ⟨t, by dsimp only [T]; omega⟩ = 0 :=
    let ⟨i, hi⟩ := hglitch; ⟨i.1, i.isLt, hi⟩
  let t_star := Nat.find hex_nat; have hts := Nat.find_spec hex_nat
  have ht_star_lt : t_star < 1024 := hts.1; have ht_star_T : t_star < T := by dsimp only [T]; omega
  have hclean : ∀ u < t_star, ∀ S : Finset (Fin 2), H_tilde u ω S = cexApproxH S := fun u hu S ↦
    by have huT : u < T := hu.trans ht_star_T
       have hne : ω ⟨u, huT⟩ ≠ 0 := fun h0 ↦ Nat.find_min hex_nat hu ⟨hu.trans ht_star_lt, h0⟩
       dsimp only [H_tilde]; rw [dite_eq_left huT, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hne]
  have htraj := cexApprox_traj (fun n ↦ H_tilde n ω) ht_star_lt hclean t_star le_rfl
  rw [← hη_eq] at htraj; obtain ⟨ht0, ht1⟩ := htraj
  have ht_ord := cexApprox_pgmOrder_ord1 (by
    rw [ht0, ht1, hη_eq]
    have hle : (t_star : ℝ) ≤ 1023 := by exact_mod_cast Nat.le_pred_of_lt ht_star_lt
    linarith)
  have hlov_t_star : lovaszExtension (H_tilde t_star ω)
      (noisyPgmIterate (fun n ↦ H_tilde n ω) η s₁ t_star).ofLp < -7000000 := by
    rw [lovaszExtension_eq_sum_greedyVec (H_tilde t_star ω) (ht_ord ▸ pgmOrder_antitone _),
      Fin.sum_univ_two]
    obtain ⟨hg0, hg1⟩ := cexApprox_greedy_ord1 (H_tilde t_star ω)
    have ht_v : H_tilde t_star ω ∅ = 0 ∧ H_tilde t_star ω {1} = -10000000 ∧
        H_tilde t_star ω {0, 1} = 5 := by
      refine ⟨?_, ?_, ?_⟩ <;> dsimp only [H_tilde] <;> rw [dite_eq_left ht_star_T]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by decide), hv.1]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, hts.2⟩ h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by decide), hv.2.2.2]
    change noisyPgmIterate _ _ _ t_star 0 * greedyVec _ _ 0 +
      noisyPgmIterate _ _ _ t_star 1 * greedyVec _ _ 1 < -7000000
    rw [ht0, ht1, hg0, hg1, ht_v.1, ht_v.2.1, ht_v.2.2, hη_eq]
    linarith [show (t_star : ℝ) ≤ 1024 by exact_mod_cast ht_star_lt.le]
  obtain ⟨t_hat, ht_hat, ht_min, k_hat, _, hbound⟩ := hω_ex
  have ht_hat_lov : lovaszExtension (H_tilde t_hat ω)
      (noisyPgmIterate (fun n ↦ H_tilde n ω) η s₁ t_hat).ofLp < -7000000 :=
    (ht_min t_star ht_star_T).trans_lt hlov_t_star
  have hs_strict : noisyPgmIterate (fun n ↦ H_tilde n ω) η s₁ t_hat 0 <
      noisyPgmIterate (fun n ↦ H_tilde n ω) η s₁ t_hat 1 := by
    refine not_le.mp fun hle ↦ ?_
    have hne : ∀ S : Finset (Fin 2), S ≠ {1} → H_tilde t_hat ω S = cexApproxH S := fun S hS ↦ by
      dsimp only [H_tilde]; rw [dite_eq_left ht_hat, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hS]
    linarith [cexApprox_lov_ge (hne ∅ (by decide) ▸ hv.1) (hne {0} (by decide) ▸ hv.2.1)
      (hne {0, 1} (by decide) ▸ hv.2.2.2) (noisyPgmIterate_mem_unitCube _ η
        (setIndicator_mem_unitCube ({1} : Finset (Fin 2))) t_hat) hle]
  have hH_nn : 0 ≤ cexApproxH (chainPrefix cexApproxOrd1 k_hat) := by
    rcases (by clear * - k_hat; revert k_hat; decide : chainPrefix cexApproxOrd1 k_hat = ∅ ∨
      chainPrefix cexApproxOrd1 k_hat = {1} ∨ chainPrefix cexApproxOrd1 k_hat = {0, 1}) with
      h | h | h <;> rw [h] <;> norm_num [hv]
  rw [cexApprox_pgmOrder_ord1 hs_strict] at hbound
  linarith [show (1 : ℝ)⁻¹ * cexApproxF S_star - 1 * cexApproxG S_star + ε' = -9 / 2 by
    norm_num [S_star, cexApproxF, cexApproxG, ε']]

end StochasticApproximateOracle

end ApproximateOraclePgm

section InconsistentNoise

/-- Repaired Hoeffding concentration bound for multiplicative bounded noise:
letting `H_abs := max_{S ⊆ V} |H S|`, if `ξ r` (`r : Fin m`) are mutually independent,
a.e. measurable, almost surely in `[0, ω_bound]` with mean `μ`, and
`(ω_bound * H_abs / ε)^2 * (Real.log (2 / δ) / 2) ≤ m`, then for every `S : Finset V` the
empirical mean `((∑ r, ξ r x * H S) / m)` lies within `ε` of `μ * H S` with probability at least
`1 - δ`. -/
theorem prop_inconsistent_noise_sub_repaired {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ]
    {H : Finset V → ℝ} {m : ℕ} {ω_bound ε δ μ : ℝ} {ξ : Fin m → Ω → ℝ}
    (hm : 1 ≤ m) (hω : 0 < ω_bound) (hε : 0 < ε) (hδ : 0 < δ)
    (h_indep : ProbabilityTheory.iIndepFun ξ ℙ)
    (h_meas : ∀ r : Fin m, AEMeasurable (ξ r) ℙ)
    (h_bound : ∀ r : Fin m, ∀ᵐ x ∂ℙ, 0 ≤ ξ r x ∧ ξ r x ≤ ω_bound)
    (h_mean : ∀ r : Fin m, ∫ x, ξ r x ∂ℙ = μ)
    (hm_bound :
      (ω_bound *
        ((Finset.univ : Finset (Finset V)).sup' ⟨∅, Finset.mem_univ _⟩ (fun S ↦ |H S|)) /
          ε) ^ 2 * (Real.log (2 / δ) / 2) ≤ (m : ℝ)) :
    ∀ S : Finset V,
      1 - δ ≤ ℙ.real {x | |((∑ r : Fin m, ξ r x * H S) / (m : ℝ)) - μ * H S| ≤ ε} := by
  intro S
  set H_abs : ℝ := (Finset.univ : Finset (Finset V)).sup' ⟨∅, Finset.mem_univ _⟩ (fun T ↦ |H T|)
  by_cases hHS : H S = 0
  · rw [show {x | |((∑ r : Fin m, ξ r x * H S) / (m : ℝ)) - μ * H S| ≤ ε} = Set.univ from by
        ext x; simp [hHS, hε.le], MeasureTheory.measureReal_def, MeasureTheory.measure_univ,
      ENNReal.toReal_one]; linarith
  · have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
    have hHS_pos : 0 < |H S| := abs_pos.mpr hHS
    have hHS_le : |H S| ≤ H_abs := Finset.le_sup' (fun T ↦ |H T|) (Finset.mem_univ S)
    have hH_abs_pos : 0 < H_abs := hHS_pos.trans_le hHS_le
    let c : NNReal := (⟨ω_bound, hω.le⟩ / 2) ^ 2
    have hsubG : ∀ r : Fin m, ProbabilityTheory.HasSubgaussianMGF (fun x ↦ ξ r x - μ) c ℙ :=
      fun r ↦ by
        have h0 := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (a := (0 : ℝ)) (b := ω_bound)
          (h_meas r) (h_bound r)
        rwa [h_mean r, show ‖ω_bound - 0‖₊ = (⟨ω_bound, hω.le⟩ : NNReal) from
          Subtype.ext (by simp [Real.norm_of_nonneg hω.le])] at h0
    have h_indep_sub : ProbabilityTheory.iIndepFun (fun r x ↦ ξ r x - μ) ℙ :=
      h_indep.comp (fun _ z ↦ z - μ) (fun _ ↦ measurable_id.sub_const μ)
    have h_indep_neg : ProbabilityTheory.iIndepFun (fun r x ↦ -(ξ r x - μ)) ℙ :=
      h_indep_sub.comp (fun _ z ↦ -z) (fun _ ↦ measurable_neg)
    let t : ℝ := (m : ℝ) * ε / |H S|
    have h_exp_le : Real.exp (-t ^ 2 / (2 * ∑ _r : Fin m, (c : ℝ))) ≤ δ / 2 := by
      have hsum_c : 2 * ∑ _r : Fin m, (c : ℝ) = (m : ℝ) * ω_bound ^ 2 / 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          show (c : ℝ) = ω_bound ^ 2 / 4 by
            dsimp only [c]; rw [NNReal.coe_pow]; change (ω_bound / 2) ^ 2 = _; ring]; ring
      have h1 : Real.log (2 / δ) ≤ t ^ 2 / (2 * ∑ _r : Fin m, (c : ℝ)) := by
        have hle1 : Real.log (2 / δ) ≤ 2 * (m : ℝ) * ε ^ 2 / (ω_bound ^ 2 * H_abs ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          rw [show (ω_bound * H_abs / ε) ^ 2 * (Real.log (2 / δ) / 2) =
            ((ω_bound ^ 2 * H_abs ^ 2) * Real.log (2 / δ)) / (2 * ε ^ 2) by
              field_simp [hε.ne'], div_le_iff₀ (by positivity)] at hm_bound; nlinarith
        refine hle1.trans ?_
        rw [hsum_c, show t ^ 2 / ((m : ℝ) * ω_bound ^ 2 / 2) = 2 * (m : ℝ) * ε ^ 2 /
            (ω_bound ^ 2 * |H S| ^ 2) by
          dsimp only [t]; field_simp [hm_pos.ne', hHS_pos.ne', hω.ne']]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hHS_pos.le hHS_le 2) (by positivity))
      rw [show -t ^ 2 / (2 * ∑ _r : Fin m, (c : ℝ)) =
        -(t ^ 2 / (2 * ∑ _r : Fin m, (c : ℝ))) by ring]
      exact (Real.exp_le_exp.mpr (neg_le_neg h1)).trans_eq
        (by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div])
    have h_right := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      (s := Finset.univ) h_indep_sub (fun r _ ↦ hsubG r) (by positivity : 0 ≤ t)
    have h_left := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      (s := Finset.univ) h_indep_neg (fun r _ ↦ (hsubG r).neg) (by positivity : 0 ≤ t)
    simp only [NNReal.coe_sum] at h_right h_left
    let badSet : Set Ω := {x | ε < |((∑ r : Fin m, ξ r x * H S) / (m : ℝ)) - μ * H S|}
    refine measureReal_ge_one_sub_of_compl_subset
      (fun x hx ↦ le_of_not_gt (by simpa only [badSet, Set.mem_compl_iff, Set.mem_ofPred_eq]
        using hx)) ((MeasureTheory.measureReal_mono (show badSet ⊆
          {x | t ≤ ∑ r : Fin m, (ξ r x - μ)} ∪ {x | t ≤ ∑ r : Fin m, -(ξ r x - μ)} from
        fun x hx ↦ ?_)).trans ((MeasureTheory.measureReal_union_le _ _).trans
          (by linarith [h_right.trans h_exp_le, h_left.trans h_exp_le])))
    have habs : t < |∑ r : Fin m, (ξ r x - μ)| := by
      change ε < _ at hx
      rw [show ((∑ r : Fin m, ξ r x * H S) / (m : ℝ)) - μ * H S =
          (H S / (m : ℝ)) * ∑ r : Fin m, (ξ r x - μ) by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; field_simp [hm_pos.ne'],
        abs_mul, abs_div, abs_of_pos hm_pos] at hx
      dsimp only [t]; rw [div_lt_iff₀ hHS_pos]
      have hmx := mul_lt_mul_of_pos_right hx hm_pos
      rwa [mul_right_comm (|H S| / (m : ℝ)), div_mul_cancel₀ _ hm_pos.ne',
        mul_comm |H S| _, mul_comm ε _] at hmx
    rcases le_or_gt 0 (∑ r : Fin m, (ξ r x - μ)) with hnn | hneg
    · exact Or.inl (abs_of_nonneg hnn ▸ habs).le
    · rw [abs_of_neg hneg, ← Finset.sum_neg_distrib] at habs; exact Or.inr habs.le

private lemma uniform_bool_pi_noise (m : ℕ) :
    let ℙ : MeasureTheory.Measure (Fin m → Bool) :=
      MeasureTheory.Measure.pi (fun _ : Fin m ↦ ProbabilityTheory.uniformOn Set.univ)
    let ξ : Fin m → (Fin m → Bool) → ℝ := fun r x ↦ if x r = true then 1 else 0
    ProbabilityTheory.iIndepFun ξ ℙ ∧ (∀ r : Fin m, Measurable (ξ r)) ∧
      (∀ r : Fin m, ∀ x : Fin m → Bool, 0 ≤ ξ r x ∧ ξ r x ≤ 1) ∧
      (∀ r : Fin m, ∫ x, ξ r x ∂ℙ = 1 / 2) := by
  intro ℙ ξ
  refine ⟨(ProbabilityTheory.iIndepFun_pi (X := fun _ b ↦ b) (fun _ ↦ aemeasurable_id)).comp
      (fun _ b ↦ if b = true then (1 : ℝ) else 0) fun _ ↦ Measurable.of_discrete,
    fun r ↦ (Measurable.of_discrete (f := fun b : Bool ↦ if b = true then (1 : ℝ) else 0)).comp
      (measurable_pi_apply r),
    fun r x ↦ by dsimp only [ξ]; split_ifs <;> norm_num, fun r ↦ ?_⟩
  let μb : MeasureTheory.Measure Bool := ProbabilityTheory.uniformOn Set.univ
  have hmp : MeasureTheory.MeasurePreserving (fun x : Fin m → Bool ↦ x r) ℙ μb :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ μb) r
  have hint : ∫ x, (if x r = true then (1 : ℝ) else 0) ∂ℙ =
      ∫ b : Bool, (if b = true then (1 : ℝ) else 0) ∂μb := by
    rw [← hmp.map_eq, MeasureTheory.integral_map (measurable_pi_apply r).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  change ∫ x, (if x r = true then (1 : ℝ) else 0) ∂ℙ = 1 / 2
  rw [hint, MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, smul_eq_mul, mul_one, mul_zero,
    add_zero, MeasureTheory.measureReal_def, show μb {true} = 1 / 2 by
      dsimp only [μb]; rw [ProbabilityTheory.uniformOn_univ, MeasureTheory.Measure.count_singleton,
        Fintype.card_bool]; norm_num]; norm_num

/-- Counterexample refuting `H_max = max_S H(S)` when `H` takes negative values: on `Fin 2`
with normalized monotone `(1, 1)`-WDR-modular `F, G`, `H_max = 1`, `H({0}) = -100`, `ω = 1`,
`μ = 1 / 2`, `ε = 1 / 2`, `δ = exp (-1)`, and `m = 4 = (ω H_max / ε)^2 ln(1 / δ)`, the
empirical mean of `4` i.i.d. uniform `{0, 1}` trials at `S = {0}` achieves
`|H_4({0}) - μ H({0})| ≤ ε` with probability `3 / 8 < 1 - exp (-1)`. -/
theorem prop_inconsistent_noise_sub_counterexample_neg :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ℙ : MeasureTheory.Measure Ω)
      (_ : MeasureTheory.IsProbabilityMeasure ℙ)
      (F G H : Finset (Fin 2) → ℝ) (H_max ω_bound μ ε δ : ℝ) (m : ℕ) (ξ : Fin m → Ω → ℝ),
      (∀ S, H S = F S - G S) ∧ F ∅ = 0 ∧ G ∅ = 0 ∧
      Monotone F ∧ Monotone G ∧
      IsWeaklyDRModular F 1 1 ∧ IsWeaklyDRModular G 1 1 ∧
      IsGreatest (Set.range H) H_max ∧ 0 < H_max ∧
      0 < ω_bound ∧ 0 < μ ∧ 0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧
      1 ≤ m ∧ (m : ℝ) = (ω_bound * H_max / ε) ^ 2 * Real.log (1 / δ) ∧
      ProbabilityTheory.iIndepFun ξ ℙ ∧
      (∀ r : Fin m, Measurable (ξ r)) ∧
      (∀ r : Fin m, ∀ x : Ω, 0 ≤ ξ r x ∧ ξ r x ≤ ω_bound) ∧
      (∀ r : Fin m, ∫ x, ξ r x ∂ℙ = μ) ∧
      ∃ S : Finset (Fin 2),
        ℙ.real {x | |((∑ r : Fin m, ξ r x * H S) / (m : ℝ)) - μ * H S| ≤ ε} < 1 - δ := by
  let m : ℕ := 4; let Ω := Fin m → Bool
  let ℙ : MeasureTheory.Measure Ω :=
    MeasureTheory.Measure.pi (fun _ : Fin m ↦ ProbabilityTheory.uniformOn Set.univ)
  let F : Finset (Fin 2) → ℝ := fun S ↦ ∑ i ∈ S, if i = 0 then 1 else 2
  let G : Finset (Fin 2) → ℝ := fun S ↦ ∑ i ∈ S, if i = 0 then 101 else 1
  let H : Finset (Fin 2) → ℝ := fun S ↦ F S - G S
  let ξ : Fin m → Ω → ℝ := fun r x ↦ if x r = true then 1 else 0
  have hH_vals : H ∅ = 0 ∧ H {0} = -100 ∧ H {1} = 1 ∧ H {0, 1} = -99 := by norm_num [H, F, G]
  have hH_max : IsGreatest (Set.range H) (1 : ℝ) := ⟨⟨{1}, hH_vals.2.2.1⟩, by
    rintro _ ⟨S, rfl⟩
    rcases (by clear * - S; revert S; decide : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1}) with
      rfl | rfl | rfl | rfl <;> norm_num [hH_vals]⟩
  let good : Finset Ω :=
    Finset.univ.filter fun x : Ω ↦ (Finset.univ.filter fun r : Fin m ↦ x r = true).card = 2
  have hgood_eq : {x : Ω | |((∑ r : Fin m, ξ r x * H {0}) / (m : ℝ)) - (1 / 2 : ℝ) * H {0}| ≤
      1 / 2} = (good : Set Ω) := by
    ext x; rw [Set.mem_ofPred_eq, Finset.mem_coe, ← Finset.sum_mul,
      show (∑ r : Fin m, ξ r x) = ((Finset.univ.filter fun r : Fin m ↦ x r = true).card : ℝ) by
        simp only [ξ, Finset.sum_boole], hH_vals.2.1]
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
    set k := (Finset.univ.filter fun r : Fin m ↦ x r = true).card
    have hk : k ≤ 4 := (Finset.card_filter_le _ _).trans (by simp [m])
    dsimp only [m]; interval_cases k <;> norm_num
  have h_prob : ℙ.real (good : Set Ω) = 3 / 8 := by
    rw [show ℙ = ProbabilityTheory.uniformOn (Set.univ : Set Ω) from by
        rw [show (Set.univ : Set Ω) = Set.univ.pi (fun _ : Fin m ↦ (Set.univ : Set Bool)) from by
          ext x; exact ⟨fun _ _ _ ↦ trivial, fun _ ↦ trivial⟩, ProbabilityTheory.uniformOn_pi],
      MeasureTheory.measureReal_def, ProbabilityTheory.uniformOn_univ, ENNReal.toReal_div,
      MeasureTheory.Measure.count_apply_finset, show good.card = 6 by decide, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]; norm_num [m]
  have hlt : (3 / 8 : ℝ) < 1 - Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]; linarith [one_div_lt_one_div_of_lt (by norm_num)
      (by linarith [Real.add_one_lt_exp one_ne_zero] : (2 : ℝ) < Real.exp 1)]
  have hξ := uniform_bool_pi_noise m
  refine ⟨Ω, inferInstance, ℙ, inferInstance, F, G, H, 1, 1, 1 / 2, 1 / 2, Real.exp (-1), m, ξ,
    fun _ ↦ rfl, by norm_num [F], by norm_num [G],
    fun _ _ h ↦ Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ by split_ifs <;> norm_num,
    fun _ _ h ↦ Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ by split_ifs <;> norm_num,
    isWeaklyDRModular_finsetSum _, isWeaklyDRModular_finsetSum _, hH_max, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, Real.exp_pos _, by rw [Real.exp_lt_one_iff]; norm_num,
    by norm_num [m], by rw [one_div (Real.exp (-1)), Real.log_inv, Real.log_exp]; norm_num [m],
    hξ.1, hξ.2.1, hξ.2.2.1, hξ.2.2.2, {0}, by rwa [hgood_eq, h_prob]⟩

/-- Counterexample refuting the `(ω H_max / ε)^2 ln(1 / δ)` sample bound even when `H ≥ 0`:
on `Fin 1` with `H({0}) = 1` (`H_max = H_abs = 1`), `ω = 1`, `μ = 1 / 2`, `ε = 2 / 5`,
`δ = exp (-4 / 25)`, and `m = 1 = (ω H_max / ε)^2 ln(1 / δ)`, a single uniform `{0, 1}` sample
has probability `0 < 1 - exp (-4 / 25)` of falling within `ε` of `μ H({0})`. -/
theorem prop_inconsistent_noise_sub_counterexample_factor2 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ℙ : MeasureTheory.Measure Ω)
      (_ : MeasureTheory.IsProbabilityMeasure ℙ)
      (F G H : Finset (Fin 1) → ℝ) (H_max ω_bound μ ε δ : ℝ) (m : ℕ) (ξ : Fin m → Ω → ℝ),
      (∀ S, H S = F S - G S) ∧ F ∅ = 0 ∧ G ∅ = 0 ∧ (∀ S, 0 ≤ H S) ∧
      Monotone F ∧ Monotone G ∧
      IsWeaklyDRModular F 1 1 ∧ IsWeaklyDRModular G 1 1 ∧
      IsGreatest (Set.range H) H_max ∧ 0 < H_max ∧
      0 < ω_bound ∧ 0 < μ ∧ 0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧
      1 ≤ m ∧ (m : ℝ) = (ω_bound * H_max / ε) ^ 2 * Real.log (1 / δ) ∧
      ProbabilityTheory.iIndepFun ξ ℙ ∧
      (∀ r : Fin m, Measurable (ξ r)) ∧
      (∀ r : Fin m, ∀ x : Ω, 0 ≤ ξ r x ∧ ξ r x ≤ ω_bound) ∧
      (∀ r : Fin m, ∫ x, ξ r x ∂ℙ = μ) ∧
      ∃ S : Finset (Fin 1),
        ℙ.real {x | |((∑ r : Fin m, ξ r x * H S) / (m : ℝ)) - μ * H S| ≤ ε} < 1 - δ := by
  let m : ℕ := 1; let Ω := Fin m → Bool
  let ℙ : MeasureTheory.Measure Ω :=
    MeasureTheory.Measure.pi (fun _ : Fin m ↦ ProbabilityTheory.uniformOn Set.univ)
  let F : Finset (Fin 1) → ℝ := fun S ↦ ∑ _i ∈ S, (1 : ℝ)
  let G : Finset (Fin 1) → ℝ := fun _ ↦ 0
  let H : Finset (Fin 1) → ℝ := fun S ↦ F S - G S
  let ξ : Fin m → Ω → ℝ := fun r x ↦ if x r = true then 1 else 0
  have hH_vals : H ∅ = 0 ∧ H {0} = 1 := by norm_num [H, F, G]
  have hH_max : IsGreatest (Set.range H) (1 : ℝ) := ⟨⟨{0}, hH_vals.2⟩, by
    rintro _ ⟨S, rfl⟩
    rcases (by clear * - S; revert S; decide : S = ∅ ∨ S = {0}) with rfl | rfl <;>
      norm_num [hH_vals]⟩
  have h_empty :
      {x : Ω | |((∑ r : Fin m, ξ r x * H {0}) / (m : ℝ)) - (1 / 2 : ℝ) * H {0}| ≤ 2 / 5} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    rw [Fin.sum_univ_one, hH_vals.2]; dsimp only [ξ, m]; cases x 0 <;> norm_num
  have hξ := uniform_bool_pi_noise m
  refine ⟨Ω, inferInstance, ℙ, inferInstance, F, G, H, 1, 1, 1 / 2, 2 / 5, Real.exp (-4 / 25),
    m, ξ, fun _ ↦ rfl, by norm_num [F], rfl,
    fun S ↦ by simp only [H, F, G, sub_zero, Finset.sum_const, nsmul_eq_mul, mul_one]; positivity,
    fun _ _ h ↦ Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ zero_le_one, monotone_const,
    isWeaklyDRModular_finsetSum _,
    by simpa [G] using isWeaklyDRModular_finsetSum (fun _ : Fin 1 ↦ 0), hH_max, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, Real.exp_pos _,
    by rw [Real.exp_lt_one_iff]; norm_num, by norm_num [m],
    by rw [one_div, Real.log_inv, Real.log_exp]; norm_num [m], hξ.1, hξ.2.1, hξ.2.2.1, hξ.2.2.2,
    {0}, by rw [h_empty, MeasureTheory.measureReal_empty, sub_pos, Real.exp_lt_one_iff]; norm_num⟩

/-- Concrete non-vacuity check on `Fin 2` (`H` taking both negative and positive values, `m = 24`,
`ω = 1`, `μ = 1 / 2`, `ε = 1 / 2`, `δ = 1 / 10`), showing `prop_inconsistent_noise_sub_repaired`
holds jointly on all hypotheses. -/
theorem prop_inconsistent_noise_sub_sanity :
    let m : ℕ := 24
    let ℙ : MeasureTheory.Measure (Fin m → Bool) :=
      MeasureTheory.Measure.pi (fun _ : Fin m ↦ ProbabilityTheory.uniformOn Set.univ)
    let H : Finset (Fin 2) → ℝ := fun S ↦ (S.card : ℝ) - if (0 : Fin 2) ∈ S then 2 else 0
    let ξ : Fin m → (Fin m → Bool) → ℝ := fun r x ↦ if x r = true then 1 else 0
    ∀ S : Finset (Fin 2),
      1 - (1 / 10 : ℝ) ≤
        ℙ.real {x | |((∑ r : Fin m, ξ r x * H S) / (m : ℝ)) - (1 / 2 : ℝ) * H S| ≤ 1 / 2} := by
  intro m ℙ H ξ S
  have hξ := uniform_bool_pi_noise m
  have hH_abs_le :
      (Finset.univ : Finset (Finset (Fin 2))).sup' ⟨∅, Finset.mem_univ _⟩ (fun T ↦ |H T|) ≤ 1 := by
    refine Finset.sup'_le _ _ fun T _ ↦ ?_
    rcases (by clear * - T; revert T; decide : T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = {0, 1}) with
      rfl | rfl | rfl | rfl <;> norm_num [H]
  have hlog20 : Real.log (2 / (1 / 10 : ℝ)) < 5 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num),
      show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    have h1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hpow := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : 5 ≠ 0)
    norm_num at hpow ⊢; linarith
  have hm_bound :
      (1 * ((Finset.univ : Finset (Finset (Fin 2))).sup' ⟨∅, Finset.mem_univ _⟩
          (fun T ↦ |H T|)) / (1 / 2 : ℝ)) ^ 2 * (Real.log (2 / (1 / 10 : ℝ)) / 2) ≤ (m : ℝ) := by
    have hsq :
        (1 * ((Finset.univ : Finset (Finset (Fin 2))).sup' ⟨∅, Finset.mem_univ _⟩
          (fun T ↦ |H T|)) / (1 / 2 : ℝ)) ^ 2 ≤ 4 := by
      have h0 : 0 ≤ (Finset.univ : Finset (Finset (Fin 2))).sup' ⟨∅, Finset.mem_univ _⟩
          (fun T ↦ |H T|) :=
        (abs_nonneg (H ∅)).trans (Finset.le_sup' (fun T ↦ |H T|) (Finset.mem_univ ∅))
      nlinarith
    have hlog_nn : 0 ≤ Real.log (2 / (1 / 10 : ℝ)) / 2 :=
      div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
    nlinarith [show (m : ℝ) = 24 by norm_num [m]]
  exact prop_inconsistent_noise_sub_repaired (hm := by norm_num [m]) (hω := by norm_num)
    (hε := by norm_num) (hδ := by norm_num) hξ.1 (fun r ↦ (hξ.2.1 r).aemeasurable)
    (fun r ↦ Filter.Eventually.of_forall fun x ↦ hξ.2.2.1 r x) hξ.2.2.2 hm_bound S

/-- Concrete non-degenerate joint-satisfiability check on `Fin 2` (`T = 10000`, `ε' = 1 / 2`,
`δ' = 1 / 2`, `δ = 1 / 100000`) instantiating `prop_approximate_oracle_of_iIndepFun_discrete`
with nonzero `F` (`F univ = 3`), nonzero `G` (`G univ = 3`), nonempty minimizer `S_star = {0}`
(`H {0} = -1 < 0`), `s₁ = setIndicator {1}`, and a genuine nonzero failure rate `δ > 0`. -/
theorem prop_approximate_oracle_sanity :
    let T : ℕ := 10000
    let Ω := Fin T → Fin 100000
    let μ₀ : MeasureTheory.Measure (Fin 100000) := ProbabilityTheory.uniformOn Set.univ
    let ℙ : MeasureTheory.Measure Ω := MeasureTheory.Measure.pi (fun _ : Fin T ↦ μ₀)
    let F : Finset (Fin 2) → ℝ := fun S ↦ ∑ i ∈ S, (![1, 2] : Fin 2 → ℝ) i
    let G : Finset (Fin 2) → ℝ := fun S ↦ ∑ i ∈ S, (![2, 1] : Fin 2 → ℝ) i
    let H : Finset (Fin 2) → ℝ := fun S ↦ F S - G S
    let q : Fin T → Fin 100000 → Finset (Fin 2) → ℝ :=
      fun _ a S ↦ H S + if a = 0 then 1 else 0
    let H_tilde : ℕ → Ω → Finset (Fin 2) → ℝ :=
      fun t ω ↦ if ht : t < T then q ⟨t, ht⟩ (ω ⟨t, ht⟩) else H
    let ε : ℝ := (1 / 2 : ℝ) / (8 * (Fintype.card (Fin 2) : ℝ))
    let L_eff : ℝ := F Finset.univ + G Finset.univ + 2 * Real.sqrt (Fintype.card (Fin 2) : ℝ) * ε
    let η : ℝ := 2 * Real.sqrt (Fintype.card (Fin 2) : ℝ) / (L_eff * Real.sqrt (T : ℝ))
    let s₁ : EuclideanSpace ℝ (Fin 2) := setIndicator ({1} : Finset (Fin 2))
    let S_star : Finset (Fin 2) := {0}
    let iter : Ω → ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun ω t ↦ noisyPgmIterate (fun n ↦ H_tilde n ω) η s₁ t
    H S_star = -1 ∧ H {1} = 1 ∧
      1 - (1 / 2 : ℝ) ≤ ℙ.real {ω | ∀ t_hat < T,
        (∀ t < T,
          lovaszExtension (H_tilde t_hat ω) (iter ω t_hat).ofLp ≤
          lovaszExtension (H_tilde t ω) (iter ω t).ofLp) →
        ∀ k_hat : Fin (Fintype.card (Fin 2) + 1),
          (∀ k : Fin (Fintype.card (Fin 2) + 1),
            H_tilde t_hat ω (chainPrefix (pgmOrder (iter ω t_hat)) k_hat) ≤
            H_tilde t_hat ω (chainPrefix (pgmOrder (iter ω t_hat)) k)) →
          H (chainPrefix (pgmOrder (iter ω t_hat)) k_hat) ≤
            (1 : ℝ)⁻¹ * F S_star - 1 * G S_star + 1 / 2} := by
  intro T Ω μ₀ ℙ F G H q H_tilde ε L_eff η s₁ S_star iter
  refine ⟨by simp [H, F, G, S_star]; norm_num, by simp [H, F, G]; norm_num, ?_⟩
  have hF_mod : IsWeaklyDRModular F 1 1 := isWeaklyDRModular_finsetSum _
  have hG_mod : IsWeaklyDRModular G 1 1 := isWeaklyDRModular_finsetSum _
  have hF_mono : Monotone F := fun _ _ h ↦
    Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ ↦ by fin_cases i <;> norm_num
  have hG_mono : Monotone G := fun _ _ h ↦
    Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ ↦ by fin_cases i <;> norm_num
  have hμ₀_zero : μ₀ ({0} : Set (Fin 100000)) = 1 / 100000 := by
    simp [μ₀, ProbabilityTheory.uniformOn_univ]
  have h_oracle : ∀ (t : Fin T) (A : Finset (Fin 2)),
      1 - (1 / 100000 : ℝ) ≤ ℙ.real {ω | |q t (ω t) A - H A| ≤
        (1 / 2 : ℝ) / (8 * (Fintype.card (Fin 2) : ℝ))} :=
    fun t A ↦ by
      have hset : {ω : Ω | |q t (ω t) A - H A| ≤
          (1 / 2 : ℝ) / (8 * (Fintype.card (Fin 2) : ℝ))} =
          (fun ω : Ω ↦ ω t) ⁻¹' ({0} : Set (Fin 100000))ᶜ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff,
          Set.mem_singleton_iff, q, add_sub_cancel_left]
        by_cases h0 : ω t = 0 <;> simp [h0] <;> norm_num
      have hmp : MeasureTheory.MeasurePreserving (fun ω : Ω ↦ ω t) ℙ μ₀ :=
        MeasureTheory.measurePreserving_eval (fun _ : Fin T ↦ μ₀) t
      rw [hset, MeasureTheory.measureReal_def,
        hmp.measure_preimage (MeasurableSet.of_discrete.nullMeasurableSet),
        MeasureTheory.measure_compl (measurableSet_singleton _) (MeasureTheory.measure_ne_top _ _),
        MeasureTheory.measure_univ, hμ₀_zero,
        ENNReal.toReal_sub_of_le (by norm_num) (by norm_num), ENNReal.toReal_one,
        ENNReal.toReal_div, ENNReal.toReal_one]; norm_num
  have hF_univ : F Finset.univ = 3 := by simp [F, Fin.sum_univ_two]; norm_num
  have hG_univ : G Finset.univ = 3 := by simp [G, Fin.sum_univ_two]; norm_num
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hT_bound : (4 * Real.sqrt (Fintype.card (Fin 2) : ℝ) * (F Finset.univ + G Finset.univ +
      2 * Real.sqrt (Fintype.card (Fin 2) : ℝ) *
        ((1 / 2 : ℝ) / (8 * (Fintype.card (Fin 2) : ℝ)))) / (1 / 2 : ℝ)) ^ 2 ≤ (T : ℝ) := by
    rw [Fintype.card_fin, hF_univ, hG_univ]
    have h0 : 0 ≤ 4 * Real.sqrt 2 * (3 + 3 + 2 * Real.sqrt 2 * (1 / 2 / (8 * 2))) / (1 / 2) := by
      positivity
    have hlt : 4 * Real.sqrt 2 * (3 + 3 + 2 * Real.sqrt 2 * (1 / 2 / (8 * 2))) / (1 / 2) < 100 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq := pow_le_pow_left₀ h0 hlt.le 2
    norm_num [T] at hsq ⊢; exact hsq
  exact prop_approximate_oracle_of_iIndepFun_discrete (H := H) (F := F) (G := G) (αp := 1)
    (β := 1) (ε' := 1 / 2) (δ' := 1 / 2) (δ := 1 / 100000) (T := T)
    (fun _ ↦ rfl) (by simp [F]) (by simp [G]) hF_mod.submodular hG_mod.supermodular
    hF_mono hG_mono (setIndicator_mem_unitCube _) S_star (by norm_num) (by norm_num [T])
    hT_bound (by rw [Fintype.card_fin]; norm_num [T])
    (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin T ↦ μ₀) (X := fun _ x ↦ x)
      (fun _ ↦ aemeasurable_id))
    (fun t ↦ measurable_pi_apply t) q h_oracle

end InconsistentNoise

end Papers.arxiv_1905_12145

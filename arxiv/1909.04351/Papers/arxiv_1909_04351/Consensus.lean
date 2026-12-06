module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Licio Romao, Kostas Margellos, Giuseppe
   Notarstefano, Antonis Papachristodoulou, "Subgradient averaging for multi-agent optimisation
   with different constraint sets", arXiv:1909.04351v2, https://arxiv.org/abs/1909.04351. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1909_04351.FeasibleProjection

/-!
# Geometric Consensus Bounds for Subgradient Averaging

This module builds on `Papers.arxiv_1909_04351.FeasibleProjection` (Sections 1–2: feasible
projection construction, diameter bounds, index-shift counterexample, and repaired same-index
comparison bounds) to formalize geometric consensus decay and weighted consensus bounds for
distributed subgradient averaging with distinct local constraint sets:
3. Geometric consensus decay (`lemma3Lambda`, `lemma3Q`, `transitionProd_block_entry_ge`,
   `osc_mulVec_le_of_mem_doublyStochastic`, `osc_mulVec_le_one_sub_of_entry_ge`,
   `abs_timeVaryingTransition_sub_inv_le`, `abs_timeVaryingTransition_sub_inv_le_lemma3`,
   `norm_sub_consensusAvg_le_geom`).
4. Cumulative stepsize-weighted consensus bound (`weighted_sum_norm_sub_feasibleAvg_lt`).

## Main declarations

* `lemma3Lambda`, `lemma3Q`, `lemma3Lambda_pos`, `inv_one_sub_le_lemma3Lambda`, `lemma3Q_pos`,
  `lemma3Q_lt_one`, `transitionProd_block_entry_ge`, `osc_mulVec_le_of_mem_doublyStochastic`,
  `osc_mulVec_le_one_sub_of_entry_ge`, `abs_timeVaryingTransition_sub_inv_le`,
  `abs_timeVaryingTransition_sub_inv_le_lemma3`, `norm_sub_consensusAvg_le_geom`.
* `weighted_sum_norm_sub_feasibleAvg_lt`.

## Source correspondence

Formalizes items (ii)–(iii) of Lemma 3 in Appendix 7.4 of Romao, Margellos, Notarstefano, and
Papachristodoulou (`arXiv:1909.04351v2`), building on item (i) in
`Papers.arxiv_1909_04351.FeasibleProjection`.

## Formalization notes

Items (ii)–(iii) of Lemma 3 are formalized directly (with the routine `2 ≤ m` guard in item (ii)
for `(m - 1) * T > 0`). See `Papers.arxiv_1909_04351.FeasibleProjection` for the item (i)
index-shift counterexample (`lemma3_i_literal_counterexample`) and repaired same-index bounds.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_1909_04351


/-! ### 3. Geometric Consensus Decay with Exact Parameters -/

section GeometricConsensus

/-- Geometric consensus prefactor `2 * (1 + η ^ (-((m - 1) * T))) / (1 - η ^ ((m - 1) * T))`. -/
@[expose] noncomputable def lemma3Lambda (m T : ℕ) (η : ℝ) : ℝ :=
  2 * (1 + η ^ (-(((m - 1) * T : ℕ) : ℝ))) / (1 - η ^ ((m - 1) * T))

/-- Definitional unfolding of `lemma3Lambda`. -/
theorem lemma3Lambda_def (m T : ℕ) (η : ℝ) :
    lemma3Lambda m T η =
      2 * (1 + η ^ (-(((m - 1) * T : ℕ) : ℝ))) / (1 - η ^ ((m - 1) * T)) := rfl

/-- Geometric consensus decay factor `(1 - η ^ ((m - 1) * T)) ^ (1 / ((m - 1) * T))`. -/
@[expose] noncomputable def lemma3Q (m T : ℕ) (η : ℝ) : ℝ :=
  (1 - η ^ ((m - 1) * T)) ^ ((1 : ℝ) / (((m - 1) * T : ℕ) : ℝ))

/-- Definitional unfolding of `lemma3Q`. -/
theorem lemma3Q_def (m T : ℕ) (η : ℝ) :
    lemma3Q m T η = (1 - η ^ ((m - 1) * T)) ^ ((1 : ℝ) / (((m - 1) * T : ℕ) : ℝ)) := rfl

private lemma one_sub_eta_pow_pos_lt_one {m T : ℕ} (hm : 2 ≤ m) (hT : 1 ≤ T)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    0 < 1 - η ^ ((m - 1) * T) ∧ 1 - η ^ ((m - 1) * T) < 1 := by
  have hB : 0 < (m - 1) * T := Nat.mul_pos (by omega) hT
  exact ⟨sub_pos.mpr (pow_lt_one₀ hη₀.le hη₁ hB.ne'), sub_lt_self 1 (pow_pos hη₀ _)⟩

/-- Positivity of `lemma3Lambda m T η` for `2 ≤ m`, `1 ≤ T`, and `η ∈ (0, 1)`. -/
theorem lemma3Lambda_pos {m T : ℕ} (hm : 2 ≤ m) (hT : 1 ≤ T)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) : 0 < lemma3Lambda m T η := by
  have hden := (one_sub_eta_pow_pos_lt_one hm hT hη₀ hη₁).1
  have hrpow : 0 < η ^ (-(((m - 1) * T : ℕ) : ℝ)) := Real.rpow_pos_of_pos hη₀ _
  rw [lemma3Lambda_def]; positivity

/-- The inverse block contraction margin `(1 - η ^ ((m - 1) * T))⁻¹` is bounded by
`lemma3Lambda m T η`. -/
theorem inv_one_sub_le_lemma3Lambda {m T : ℕ} (hm : 2 ≤ m) (hT : 1 ≤ T)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    (1 - η ^ ((m - 1) * T))⁻¹ ≤ lemma3Lambda m T η := by
  have hden := (one_sub_eta_pow_pos_lt_one hm hT hη₀ hη₁).1
  have hrpow : 0 < η ^ (-(((m - 1) * T : ℕ) : ℝ)) := Real.rpow_pos_of_pos hη₀ _
  rw [lemma3Lambda_def, inv_eq_one_div]; exact div_le_div_of_nonneg_right (by linarith) hden.le

/-- Positivity of `lemma3Q m T η` for `2 ≤ m`, `1 ≤ T`, and `η ∈ (0, 1)`. -/
theorem lemma3Q_pos {m T : ℕ} (hm : 2 ≤ m) (hT : 1 ≤ T)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) : 0 < lemma3Q m T η := by
  rw [lemma3Q_def]; exact Real.rpow_pos_of_pos (one_sub_eta_pow_pos_lt_one hm hT hη₀ hη₁).1 _

/-- Strict upper bound `lemma3Q m T η < 1` for `2 ≤ m`, `1 ≤ T`, and `η ∈ (0, 1)`. -/
theorem lemma3Q_lt_one {m T : ℕ} (hm : 2 ≤ m) (hT : 1 ≤ T)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) : lemma3Q m T η < 1 := by
  obtain ⟨hpos, hlt⟩ := one_sub_eta_pow_pos_lt_one hm hT hη₀ hη₁
  have hB : 0 < (((m - 1) * T : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) hT
  rw [lemma3Q_def]; exact Real.rpow_lt_one hpos.le hlt (one_div_pos.mpr hB)

/-- Uniform positive entry lower bound `η ^ ((m - 1) * T)` across every `(m - 1) * T`-step
transition block starting at time `k₀ + 1 ≥ 1`. -/
theorem transitionProd_block_entry_ge {m : ℕ} (hm : 2 ≤ m)
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {T : ℕ} {η : ℝ}
    (hA : NetworkWeightAssump A T η) (k₀ : ℕ) (i j : Fin m) :
    η ^ ((m - 1) * T) ≤ (Matrix.transitionProd A (k₀ + 1) ((m - 1) * T)) i j := by
  classical
  let S : ℕ → Finset (Fin m) := fun t ↦
    Finset.univ.filter fun a ↦ η ^ t ≤ (Matrix.transitionProd A (k₀ + 1) t) a j
  have hS_step : ∀ t, S t ⊆ S (t + 1) := fun t a ha ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [Matrix.transitionProd_succ, Matrix.mul_apply, pow_succ']
    have hdiag := mul_le_mul (hA.diag_ge (k₀ + 1 + t) a) ha (pow_nonneg hA.eta_pos.le t)
      (nonneg_of_mem_doublyStochastic (hA.mem_doublyStochastic _))
    refine hdiag.trans (Finset.single_le_sum (f := fun l ↦
        A (k₀ + 1 + t) a l * (Matrix.transitionProd A (k₀ + 1) t) l j)
      (fun l _ ↦ mul_nonneg (nonneg_of_mem_doublyStochastic (hA.mem_doublyStochastic _))
        (Matrix.transitionProd_nonneg hA.mem_doublyStochastic _ _ _ _)) (Finset.mem_univ a))
  have hS_mono : Monotone S := monotone_nat_of_le_succ hS_step
  have hj0 : j ∈ S 0 := by simp [S]
  have hcard_step : ∀ s : ℕ, S (s * T) ≠ Finset.univ →
      (S (s * T)).card < (S ((s + 1) * T)).card := fun s hnu ↦ by
    have hnu_set : (S (s * T) : Set (Fin m)) ≠ Set.univ := fun h ↦ hnu <| by
      ext a; simp only [Finset.mem_univ, iff_true]; exact Finset.mem_coe.mp (h ▸ Set.mem_univ a)
    obtain ⟨t, htT, l, hlS, a, haS, hpos⟩ :=
      hA.periodic.exists_pos_mem_notMem (k₀ + s * T) ⟨j, hS_mono (Nat.zero_le _) hj0⟩ hnu_set
    let τ := s * T + t
    have hlτ : η ^ τ ≤ (Matrix.transitionProd A (k₀ + 1) τ) l j := by
      simpa only [S, τ, Finset.mem_filter, Finset.mem_univ, true_and] using
        hS_mono (Nat.le_add_right (s * T) t) hlS
    have haτ : a ∈ S (τ + 1) := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Matrix.transitionProd_succ, Matrix.mul_apply, pow_succ']
      have hpos' : 0 < A (k₀ + 1 + τ) a l := by
        simpa only [τ, Nat.add_assoc, Nat.add_left_comm] using hpos
      have hmul := mul_le_mul (hA.pos_ge hpos') hlτ (pow_nonneg hA.eta_pos.le τ)
        (nonneg_of_mem_doublyStochastic (hA.mem_doublyStochastic _))
      refine hmul.trans (Finset.single_le_sum (f := fun r ↦
          A (k₀ + 1 + τ) a r * (Matrix.transitionProd A (k₀ + 1) τ) r j)
        (fun r _ ↦ mul_nonneg (nonneg_of_mem_doublyStochastic (hA.mem_doublyStochastic _))
          (Matrix.transitionProd_nonneg hA.mem_doublyStochastic _ _ _ _)) (Finset.mem_univ l))
    have ha_succ : a ∈ S ((s + 1) * T) :=
      hS_mono (by rw [Nat.succ_mul]; exact Nat.add_le_add_left htT (s * T)) haτ
    exact Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset (hS_mono (Nat.mul_le_mul_right T (Nat.le_succ s)))).mpr
        ⟨a, ha_succ, haS⟩)
  have hcard_ge : ∀ s : ℕ, min m (s + 1) ≤ (S (s * T)).card := fun s ↦ by
    induction s with
    | zero => rw [Nat.zero_mul]; exact (min_le_right m 1).trans (Finset.card_pos.mpr ⟨j, hj0⟩)
    | succ s ih =>
      by_cases hu : S (s * T) = Finset.univ
      · have hu' : S ((s + 1) * T) = Finset.univ := Finset.eq_univ_iff_forall.mpr fun a ↦
          hS_mono (Nat.mul_le_mul_right T (Nat.le_succ s)) (hu ▸ Finset.mem_univ a)
        rw [hu', Finset.card_univ, Fintype.card_fin]; exact min_le_left _ _
      · have hlt := hcard_step s hu
        have hlt_m : (S (s * T)).card < m := by
          by_contra! hge
          exact hu (Finset.eq_univ_of_card _ ((Finset.card_le_univ _).antisymm
            (by rw [Fintype.card_fin]; exact hge)))
        omega
  have hall : S ((m - 1) * T) = Finset.univ := Finset.eq_univ_of_card _
    ((Finset.card_le_univ _).antisymm (by
      rw [Fintype.card_fin]
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ m), min_self] using hcard_ge (m - 1)))
  have hi : i ∈ S ((m - 1) * T) := by rw [hall]; exact Finset.mem_univ i
  simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hi

private lemma inf_le_inf_mulVec {m : ℕ} [NeZero m] {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin m)) (y : Fin m → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty y ≤
      Finset.univ.inf' Finset.univ_nonempty (M *ᵥ y) :=
  Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ calc
    Finset.univ.inf' Finset.univ_nonempty y
        = ∑ j, M i j * Finset.univ.inf' Finset.univ_nonempty y := by
          rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hM i, one_mul]
    _ ≤ (M *ᵥ y) i := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (Finset.inf'_le y (Finset.mem_univ j)) (nonneg_of_mem_doublyStochastic hM)

/-- Oscillation of a doubly stochastic matrix-vector product never exceeds the input oscillation. -/
theorem osc_mulVec_le_of_mem_doublyStochastic {m : ℕ} [NeZero m]
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : P ∈ doublyStochastic ℝ (Fin m)) (y : Fin m → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (P *ᵥ y) -
        Finset.univ.inf' Finset.univ_nonempty (P *ᵥ y) ≤
      Finset.univ.sup' Finset.univ_nonempty y - Finset.univ.inf' Finset.univ_nonempty y := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty (P *ᵥ y) ≤
      Finset.univ.sup' Finset.univ_nonempty y :=
    Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ calc
      (P *ᵥ y) i = ∑ j, P i j * y j := rfl
      _ ≤ ∑ j, P i j * Finset.univ.sup' Finset.univ_nonempty y :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (Finset.le_sup' y (Finset.mem_univ j)) (nonneg_of_mem_doublyStochastic hP)
      _ = Finset.univ.sup' Finset.univ_nonempty y := by
          rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hP i, one_mul]
  linarith [inf_le_inf_mulVec hP y]

/-- Dobrushin oscillation contraction for a doubly stochastic matrix with uniform entrywise lower
bound `δ`: `osc (M *ᵥ y) ≤ (1 - δ) * osc y`. -/
theorem osc_mulVec_le_one_sub_of_entry_ge {m : ℕ} [NeZero m]
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M ∈ doublyStochastic ℝ (Fin m))
    {δ : ℝ} (hlow : ∀ i j, δ ≤ M i j) (y : Fin m → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (M *ᵥ y) -
        Finset.univ.inf' Finset.univ_nonempty (M *ᵥ y) ≤
      (1 - δ) *
        (Finset.univ.sup' Finset.univ_nonempty y - Finset.univ.inf' Finset.univ_nonempty y) := by
  set supY := Finset.univ.sup' Finset.univ_nonempty y
  set infY := Finset.univ.inf' Finset.univ_nonempty y
  have hosc_nn : 0 ≤ supY - infY := sub_nonneg.mpr
    ((Finset.inf'_le y (Finset.mem_univ 0)).trans (Finset.le_sup' y (Finset.mem_univ 0)))
  obtain ⟨l₀, _, hl₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty y
  have hsup : Finset.univ.sup' Finset.univ_nonempty (M *ᵥ y) ≤ supY - δ * (supY - infY) := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    have hsplit : (M *ᵥ y) i = M i l₀ * y l₀ + ∑ j ∈ Finset.univ.erase l₀, M i j * y j := by
      simpa only [Matrix.mulVec, dotProduct] using
        (Finset.add_sum_erase Finset.univ (fun j ↦ M i j * y j) (Finset.mem_univ l₀)).symm
    have hsum_er : ∑ j ∈ Finset.univ.erase l₀, M i j = 1 - M i l₀ := by
      have hrow := Finset.add_sum_erase Finset.univ (fun j ↦ M i j) (Finset.mem_univ l₀)
      rw [sum_row_of_mem_doublyStochastic hM i] at hrow; linarith
    calc (M *ᵥ y) i
        = M i l₀ * infY + ∑ j ∈ Finset.univ.erase l₀, M i j * y j := by rw [hsplit, ← hl₀]
      _ ≤ M i l₀ * infY + ∑ j ∈ Finset.univ.erase l₀, M i j * supY :=
          add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (Finset.le_sup' y (Finset.mem_univ j)) (nonneg_of_mem_doublyStochastic hM))
      _ = supY - M i l₀ * (supY - infY) := by rw [← Finset.sum_mul, hsum_er]; ring
      _ ≤ supY - δ * (supY - infY) :=
          sub_le_sub_left (mul_le_mul_of_nonneg_right (hlow i l₀) hosc_nn) supY
  linarith [inf_le_inf_mulVec hM y]

private lemma osc_transitionProd_blocks_le {m : ℕ} (hm : 2 ≤ m)
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {T : ℕ} {η : ℝ}
    (hA : NetworkWeightAssump A T η) (s Q : ℕ) (y : Fin m → ℝ) :
    let B₀ := (m - 1) * T; let _ : NeZero m := ⟨by omega⟩
    Finset.univ.sup' Finset.univ_nonempty (Matrix.transitionProd A (s + 1) (Q * B₀) *ᵥ y) -
      Finset.univ.inf' Finset.univ_nonempty (Matrix.transitionProd A (s + 1) (Q * B₀) *ᵥ y) ≤
      (1 - η ^ B₀) ^ Q *
        (Finset.univ.sup' Finset.univ_nonempty y - Finset.univ.inf' Finset.univ_nonempty y) := by
  intro B₀ _
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Nat.succ_mul, Nat.add_comm (Q * B₀) B₀, Matrix.transitionProd_add, ← Matrix.mulVec_mulVec]
    have hstep := osc_mulVec_le_one_sub_of_entry_ge
      (Matrix.transitionProd_mem_doublyStochastic hA.mem_doublyStochastic _ B₀)
      (transitionProd_block_entry_ge hm hA (s + Q * B₀))
      (Matrix.transitionProd A (s + 1) (Q * B₀) *ᵥ y)
    rw [show s + (Q * B₀) + 1 = s + 1 + Q * B₀ by omega] at hstep
    calc Finset.univ.sup' Finset.univ_nonempty _ - Finset.univ.inf' Finset.univ_nonempty _
        ≤ (1 - η ^ B₀) * _ := hstep
      _ ≤ (1 - η ^ B₀) * ((1 - η ^ B₀) ^ Q * _) := mul_le_mul_of_nonneg_left ih
          (one_sub_eta_pow_pos_lt_one hm hA.periodic.one_le hA.eta_pos hA.eta_lt_one).1.le
      _ = (1 - η ^ B₀) ^ (Q + 1) * _ := by ring

/-- Entrywise geometric convergence of `Matrix.timeVaryingTransition A k s` to `m⁻¹` with rate
`lemma3Q m T η` and prefactor `(1 - η ^ ((m - 1) * T))⁻¹`. -/
theorem abs_timeVaryingTransition_sub_inv_le {m : ℕ} (hm : 2 ≤ m)
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {T : ℕ} {η : ℝ}
    (hA : NetworkWeightAssump A T η) {k s : ℕ} (hsk : s ≤ k) (i j : Fin m) :
    |(Matrix.timeVaryingTransition A k s) i j - (m : ℝ)⁻¹| ≤
      (1 - η ^ ((m - 1) * T))⁻¹ * (lemma3Q m T η) ^ (k - s) := by
  have _ : NeZero m := ⟨by omega⟩
  let B₀ := (m - 1) * T; have hB₀_pos : 0 < B₀ := Nat.mul_pos (by omega) hA.periodic.one_le
  let Q := (k - s) / B₀; let rem := (k - s) % B₀
  let y : Fin m → ℝ := Pi.single j (1 : ℝ)
  let x : Fin m → ℝ := Matrix.timeVaryingTransition A k s *ᵥ y
  have hx_ij : x i = (Matrix.timeVaryingTransition A k s) i j := by
    simp [x, y, Matrix.mulVec_single]
  have hx_sum : ∑ a, x a = 1 := by
    dsimp only [x]
    simpa [y] using Matrix.sum_mulVec_timeVaryingTransition hA.mem_doublyStochastic k s y
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  set supX := Finset.univ.sup' Finset.univ_nonempty x
  set infX := Finset.univ.inf' Finset.univ_nonempty x
  have hmean_ge : infX ≤ (m : ℝ)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hm_pos]
    calc infX * (m : ℝ) = ∑ _a : Fin m, infX := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ a, x a := Finset.sum_le_sum fun a _ ↦ Finset.inf'_le x (Finset.mem_univ a)
      _ = 1 := hx_sum
  have hmean_le : (m : ℝ)⁻¹ ≤ supX := by
    rw [inv_eq_one_div, div_le_iff₀ hm_pos]
    calc 1 = ∑ a, x a := hx_sum.symm
      _ ≤ ∑ _a : Fin m, supX := Finset.sum_le_sum fun a _ ↦ Finset.le_sup' x (Finset.mem_univ a)
      _ = supX * (m : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have habs_osc : |x i - (m : ℝ)⁻¹| ≤ supX - infX := abs_sub_le_iff.mpr
    ⟨by linarith [Finset.le_sup' x (Finset.mem_univ i)],
     by linarith [Finset.inf'_le x (Finset.mem_univ i)]⟩
  have hy_osc : Finset.univ.sup' Finset.univ_nonempty y -
      Finset.univ.inf' Finset.univ_nonempty y ≤ 1 := by
    have hsupY : Finset.univ.sup' Finset.univ_nonempty y ≤ 1 :=
      Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ by by_cases ha : a = j <;> simp [y, ha]
    have hinfY : 0 ≤ Finset.univ.inf' Finset.univ_nonempty y :=
      Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ by by_cases ha : a = j <;> simp [y, ha]
    linarith
  have hsplit : k + 1 - s = rem + (Q * B₀ + 1) := by
    have hdm : Q * B₀ + rem = k - s := by
      simpa only [Q, rem, mul_comm] using Nat.div_add_mod (k - s) B₀
    omega
  have hx_eq : x = Matrix.transitionProd A (s + (Q * B₀ + 1)) rem *ᵥ
      (Matrix.transitionProd A (s + 1) (Q * B₀) *ᵥ (A s *ᵥ y)) := by
    dsimp only [x]
    rw [Matrix.timeVaryingTransition_of_le A hsk, hsplit, Matrix.transitionProd_add,
      Matrix.transitionProd_add, Matrix.transitionProd_one, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
  obtain ⟨hu_pos, hu_lt⟩ :=
    one_sub_eta_pow_pos_lt_one hm hA.periodic.one_le hA.eta_pos hA.eta_lt_one
  have hosc_bound : supX - infX ≤ (1 - η ^ B₀) ^ Q := by
    have h1 := osc_mulVec_le_of_mem_doublyStochastic
      (Matrix.transitionProd_mem_doublyStochastic hA.mem_doublyStochastic (s + (Q * B₀ + 1)) rem)
      (Matrix.transitionProd A (s + 1) (Q * B₀) *ᵥ (A s *ᵥ y))
    have hpow_nn : 0 ≤ (1 - η ^ B₀) ^ Q := pow_nonneg hu_pos.le Q
    calc supX - infX ≤ Finset.univ.sup' Finset.univ_nonempty _ -
          Finset.univ.inf' Finset.univ_nonempty _ := by simpa only [supX, infX, hx_eq] using h1
      _ ≤ (1 - η ^ B₀) ^ Q * _ := osc_transitionProd_blocks_le hm hA s Q (A s *ᵥ y)
      _ ≤ (1 - η ^ B₀) ^ Q * _ := mul_le_mul_of_nonneg_left
          (osc_mulVec_le_of_mem_doublyStochastic (hA.mem_doublyStochastic s) y) hpow_nn
      _ ≤ (1 - η ^ B₀) ^ Q * 1 := mul_le_mul_of_nonneg_left hy_osc hpow_nn
      _ = (1 - η ^ B₀) ^ Q := mul_one _
  have hexp : ((k - s : ℕ) : ℝ) / B₀ - 1 ≤ (Q : ℝ) := by
    have hB₀_real : (0 : ℝ) < B₀ := Nat.cast_pos.mpr hB₀_pos
    have hmod_lt : (rem : ℝ) < B₀ := by exact_mod_cast Nat.mod_lt (k - s) hB₀_pos
    have hdiv : ((k - s : ℕ) : ℝ) = (Q : ℝ) * B₀ + rem := by
      exact_mod_cast (Nat.div_add_mod (k - s) B₀).symm.trans (by rw [mul_comm])
    rw [sub_le_iff_le_add, div_le_iff₀ hB₀_real]; linarith
  have hpow_le : (1 - η ^ B₀) ^ Q ≤ (1 - η ^ B₀)⁻¹ * (lemma3Q m T η) ^ (k - s) := by
    calc (1 - η ^ B₀) ^ Q = (1 - η ^ B₀) ^ (Q : ℝ) := (Real.rpow_natCast _ Q).symm
      _ ≤ (1 - η ^ B₀) ^ (((k - s : ℕ) : ℝ) / B₀ - 1) :=
          Real.rpow_le_rpow_of_exponent_ge hu_pos hu_lt.le hexp
      _ = (1 - η ^ B₀)⁻¹ * (lemma3Q m T η) ^ (k - s) := by
          rw [Real.rpow_sub hu_pos, Real.rpow_one, div_eq_mul_inv, mul_comm, lemma3Q_def]
          change (1 - η ^ B₀)⁻¹ * (1 - η ^ B₀) ^ (((k - s : ℕ) : ℝ) / (B₀ : ℝ)) =
            (1 - η ^ B₀)⁻¹ * ((1 - η ^ B₀) ^ ((1 : ℝ) / (B₀ : ℝ))) ^ (k - s)
          rw [← Real.rpow_natCast ((1 - η ^ B₀) ^ ((1 : ℝ) / (B₀ : ℝ))) (k - s),
            ← Real.rpow_mul hu_pos.le, one_div_mul_eq_div]
  rw [← hx_ij]; exact habs_osc.trans (hosc_bound.trans hpow_le)

/-- Entrywise geometric convergence of `Matrix.timeVaryingTransition A k s` to `m⁻¹` with exact
constants `lemma3Lambda m T η` and `lemma3Q m T η`. -/
theorem abs_timeVaryingTransition_sub_inv_le_lemma3 {m : ℕ} (hm : 2 ≤ m)
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {T : ℕ} {η : ℝ}
    (hA : NetworkWeightAssump A T η) {k s : ℕ} (hsk : s ≤ k) (i j : Fin m) :
    |(Matrix.timeVaryingTransition A k s) i j - (m : ℝ)⁻¹| ≤
      lemma3Lambda m T η * (lemma3Q m T η) ^ (k - s) :=
  (abs_timeVaryingTransition_sub_inv_le hm hA hsk i j).trans (mul_le_mul_of_nonneg_right
    (inv_one_sub_le_lemma3Lambda hm hA.periodic.one_le hA.eta_pos hA.eta_lt_one)
    (pow_nonneg (lemma3Q_pos hm hA.periodic.one_le hA.eta_pos hA.eta_lt_one).le (k - s)))

private lemma consensusAvg_succ_expansion {m n : ℕ}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} (hA : ∀ k, A k ∈ doublyStochastic ℝ (Fin m))
    {x z : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hz : ∀ k i, z k i = ∑ j, A k i j • x k j) (k : ℕ) :
    consensusAvg x (k + 1) = consensusAvg x 0 +
      ∑ r ∈ Finset.range (k + 1), (m : ℝ)⁻¹ • ∑ j, alg1Error x z (r + 1) j := by
  induction k with
  | zero => rw [Finset.range_one, Finset.sum_singleton]; exact alg1_consensusAvg_succ (hA 0) (hz 0)
  | succ k ih =>
    rw [alg1_consensusAvg_succ (hA (k + 1)) (hz (k + 1)), ih, add_assoc, ← Finset.sum_range_succ]

private lemma norm_sum_sub_smul_le {m n : ℕ} {a : Fin m → ℝ} {c B : ℝ}
    (ha : ∀ j, |a j - c| ≤ B) (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    ‖∑ j, (a j - c) • v j‖ ≤ B * ∑ j, ‖v j‖ := by
  calc ‖∑ j, (a j - c) • v j‖ ≤ ∑ j, |a j - c| * ‖v j‖ :=
        (norm_sum_le _ _).trans_eq
          (Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs])
    _ ≤ ∑ j, B * ‖v j‖ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (ha j) (norm_nonneg _)
    _ = B * ∑ j, ‖v j‖ := (Finset.mul_sum _ _ _).symm

/-- Geometric consensus bound for `‖x (k + 1) i - consensusAvg x (k + 1)‖` in terms of initial
iterate norms and past projection perturbation errors `alg1Error x z`. -/
theorem norm_sub_consensusAvg_le_geom {m n : ℕ} (hm : 2 ≤ m)
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {T : ℕ} {η : ℝ}
    (hA : NetworkWeightAssump A T η)
    {x z : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hz : ∀ k i, z k i = ∑ j, A k i j • x k j) (i : Fin m) (k : ℕ) :
    ‖x (k + 1) i - consensusAvg x (k + 1)‖ ≤
      lemma3Lambda m T η * lemma3Q m T η ^ k * ∑ j, ‖x 0 j‖ +
        ‖alg1Error x z (k + 1) i‖ +
        ∑ r ∈ Finset.range k,
          lemma3Lambda m T η * lemma3Q m T η ^ (k - r - 1) *
            ∑ j, ‖alg1Error x z (r + 1) j‖ +
        (m : ℝ)⁻¹ * ∑ j, ‖alg1Error x z (k + 1) j‖ := by
  let y : ℕ → PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)) := fun t ↦ WithLp.toLp 2 (x t)
  let u : ℕ → PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)) :=
    fun t ↦ WithLp.toLp 2 (alg1Error x z (t + 1))
  have hy_rec : ∀ t, y (t + 1) = Matrix.kronIdMap (A t) (y t) + u t := fun t ↦
    PiLp.ext fun a ↦ alg1_state_recurrence (hz t a)
  have hduh :=
    Matrix.kronIdMap_recurrence_eq_timeVaryingTransition A y u hy_rec (Nat.zero_le (k + 1))
  have hsum_eval : ∀ (s : Finset ℕ) (f : ℕ → PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)),
      (∑ r ∈ s, f r) i = ∑ r ∈ s, (f r) i := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hxi : x (k + 1) i =
      (∑ j, (Matrix.timeVaryingTransition A k 0) i j • x 0 j) +
        (∑ r ∈ Finset.range k,
          ∑ j, (Matrix.timeVaryingTransition A k (r + 1)) i j • alg1Error x z (r + 1) j) +
        alg1Error x z (k + 1) i := by
    have hi := congrArg (fun v : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n) ↦ v i) hduh
    simp only [y, PiLp.add_apply, Matrix.kronIdMap_apply, Nat.Ico_zero_eq_range] at hi
    rw [hsum_eval, Finset.sum_range_succ, Matrix.timeVaryingTransition_succ_right,
      Matrix.kronIdMap_id, LinearMap.id_apply] at hi
    simp only [u, Matrix.kronIdMap_apply] at hi; rw [hi]; abel
  have hv_exp := consensusAvg_succ_expansion hA.mem_doublyStochastic hz k
  have hv0 : consensusAvg x 0 = ∑ j, (m : ℝ)⁻¹ • x 0 j := by
    rw [consensusAvg_apply, Finset.smul_sum]
  rw [hv0, Finset.sum_range_succ] at hv_exp
  have havg_sum : ∑ r ∈ Finset.range k, (m : ℝ)⁻¹ • ∑ j, alg1Error x z (r + 1) j =
      ∑ r ∈ Finset.range k, ∑ j, (m : ℝ)⁻¹ • alg1Error x z (r + 1) j :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.smul_sum
  have hdiff : x (k + 1) i - consensusAvg x (k + 1) =
      (∑ j, ((Matrix.timeVaryingTransition A k 0) i j - (m : ℝ)⁻¹) • x 0 j) +
        alg1Error x z (k + 1) i +
        (∑ r ∈ Finset.range k,
          ∑ j, ((Matrix.timeVaryingTransition A k (r + 1)) i j - (m : ℝ)⁻¹) •
            alg1Error x z (r + 1) j) -
        (m : ℝ)⁻¹ • ∑ j, alg1Error x z (k + 1) j := by
    rw [hxi, hv_exp, havg_sum]; simp_rw [sub_smul, Finset.sum_sub_distrib]; abel
  have h0_bound := norm_sum_sub_smul_le (fun j ↦ by
    simpa only [Nat.sub_zero] using
      abs_timeVaryingTransition_sub_inv_le_lemma3 hm hA (Nat.zero_le k) i j) (x 0)
  have hr_bound :
      ‖∑ r ∈ Finset.range k,
          ∑ j, ((Matrix.timeVaryingTransition A k (r + 1)) i j - (m : ℝ)⁻¹) •
            alg1Error x z (r + 1) j‖ ≤
        ∑ r ∈ Finset.range k,
          lemma3Lambda m T η * lemma3Q m T η ^ (k - r - 1) * ∑ j, ‖alg1Error x z (r + 1) j‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
    have hrk : r + 1 ≤ k := Finset.mem_range.mp hr
    exact norm_sum_sub_smul_le (fun j ↦ by
      simpa only [Nat.sub_add_eq] using abs_timeVaryingTransition_sub_inv_le_lemma3 hm hA hrk i j) _
  have hlast_bound : ‖(m : ℝ)⁻¹ • ∑ j, alg1Error x z (k + 1) j‖ ≤
      (m : ℝ)⁻¹ * ∑ j, ‖alg1Error x z (k + 1) j‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg m))
  rw [hdiff]
  linarith [norm_sub_le ((∑ j, ((Matrix.timeVaryingTransition A k 0) i j - (m : ℝ)⁻¹) • x 0 j) +
      alg1Error x z (k + 1) i + ∑ r ∈ Finset.range k,
        ∑ j, ((Matrix.timeVaryingTransition A k (r + 1)) i j - (m : ℝ)⁻¹) •
          alg1Error x z (r + 1) j) ((m : ℝ)⁻¹ • ∑ j, alg1Error x z (k + 1) j),
    norm_add_le ((∑ j, ((Matrix.timeVaryingTransition A k 0) i j - (m : ℝ)⁻¹) • x 0 j) +
      alg1Error x z (k + 1) i) (∑ r ∈ Finset.range k,
        ∑ j, ((Matrix.timeVaryingTransition A k (r + 1)) i j - (m : ℝ)⁻¹) •
          alg1Error x z (r + 1) j),
    norm_add_le (∑ j, ((Matrix.timeVaryingTransition A k 0) i j - (m : ℝ)⁻¹) • x 0 j)
      (alg1Error x z (k + 1) i)]

end GeometricConsensus

/-! ### 4. Cumulative Stepsize-Weighted Consensus Bound -/

section WeightedConsensusSum

private lemma sum_range_pow_le_inv_one_sub {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (M : ℕ) :
    ∑ t ∈ Finset.range M, q ^ t ≤ (1 - q)⁻¹ := by
  have hid : (1 - q) * ∑ t ∈ Finset.range M, q ^ t = 1 - q ^ M := by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; ring
  rw [inv_eq_one_div, le_div_iff₀ (sub_pos.mpr hq₁), mul_comm, hid]
  exact sub_le_self 1 (pow_nonneg hq₀ M)

private lemma two_mul_le_eps_sq_add_div {ε a b : ℝ} (hε : 0 < ε) :
    2 * a * b ≤ ε * b ^ 2 + a ^ 2 / ε := by
  have hsq : 0 ≤ (ε * b - a) ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
  have hid : (ε * b - a) ^ 2 / ε = ε * b ^ 2 + a ^ 2 / ε - 2 * a * b := by
    field_simp [hε.ne']; ring
  linarith

private lemma young_sum_err_bound {m n : ℕ} {coeff β₁ : ℝ} (hβ₀ : 0 < β₁) (c : ℕ → ℝ)
    (e : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    2 * coeff * ∑ k ∈ Finset.range (N + 1), c k * ∑ j, ‖e (k + 1) j‖ ≤
      (β₁ / 2) * ∑ k ∈ Finset.range (N + 1), ∑ j, ‖e (k + 1) j‖ ^ 2 +
        ((m : ℝ) * (2 * coeff ^ 2 / β₁)) * ∑ k ∈ Finset.range (N + 1), c k ^ 2 := by
  have hstep : ∀ k : ℕ, 2 * coeff * (c k * ∑ j, ‖e (k + 1) j‖) ≤
      (β₁ / 2) * ∑ j, ‖e (k + 1) j‖ ^ 2 + ((m : ℝ) * (2 * coeff ^ 2 / β₁)) * c k ^ 2 :=
    fun k ↦ by
      calc 2 * coeff * (c k * ∑ j, ‖e (k + 1) j‖)
          = ∑ j, 2 * (coeff * c k) * ‖e (k + 1) j‖ := by
            rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ ∑ j, ((β₁ / 2) * ‖e (k + 1) j‖ ^ 2 + (coeff * c k) ^ 2 / (β₁ / 2)) :=
            Finset.sum_le_sum fun j _ ↦ two_mul_le_eps_sq_add_div (half_pos hβ₀)
        _ = (β₁ / 2) * ∑ j, ‖e (k + 1) j‖ ^ 2 + ((m : ℝ) * (2 * coeff ^ 2 / β₁)) * c k ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]; field_simp [hβ₀.ne']
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ hstep k

private lemma weighted_geom_conv_bound {c E : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k)
    (hc_anti : Antitone c) (hE_nn : ∀ r, 0 ≤ E r) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), c k * ∑ r ∈ Finset.range k, q ^ (k - r - 1) * E r ≤
      (1 - q)⁻¹ * ∑ r ∈ Finset.range (N + 1), c r * E r := by
  have h1 : ∀ k ∈ Finset.range (N + 1), c k * ∑ r ∈ Finset.range k, q ^ (k - r - 1) * E r =
      ∑ r ∈ Finset.range (N + 1), if r < k then c k * q ^ (k - r - 1) * E r else 0 := fun k hk ↦ by
    rw [Finset.mul_sum, ← Finset.sum_filter, show (Finset.range (N + 1)).filter (· < k) =
      Finset.range k by
        ext r; simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h ↦ h.2, fun hr ↦ ⟨hr.trans (Finset.mem_range.mp hk), hr⟩⟩]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hswap :
      ∑ k ∈ Finset.range (N + 1), c k * ∑ r ∈ Finset.range k, q ^ (k - r - 1) * E r =
        ∑ r ∈ Finset.range (N + 1),
          ∑ k ∈ Finset.Ico (r + 1) (N + 1), c k * q ^ (k - r - 1) * E r := by
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_filter, show (Finset.range (N + 1)).filter (r < ·) =
      Finset.Ico (r + 1) (N + 1) by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  calc ∑ k ∈ Finset.Ico (r + 1) (N + 1), c k * q ^ (k - r - 1) * E r
      ≤ ∑ k ∈ Finset.Ico (r + 1) (N + 1), c r * q ^ (k - r - 1) * E r :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hc_anti (Nat.le_of_succ_le (Finset.mem_Ico.mp hk).1))
            (pow_nonneg hq₀ _)) (hE_nn r)
    _ = (c r * E r) * ∑ k ∈ Finset.Ico (r + 1) (N + 1), q ^ (k - (r + 1)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.sub_add_eq]; ring
    _ = (c r * E r) * ∑ t ∈ Finset.range (N + 1 - (r + 1)), q ^ t := by
        congr 1; rw [Finset.sum_Ico_eq_sum_range]; exact Finset.sum_congr rfl fun t _ ↦ by simp
    _ ≤ (1 - q)⁻¹ * (c r * E r) := by
        rw [mul_comm (1 - q)⁻¹]
        exact mul_le_mul_of_nonneg_left (sum_range_pow_le_inv_one_sub hq₀ hq₁ _)
          (mul_nonneg (hc_nn r) (hE_nn r))

private lemma sum_norm_sub_consensusAvg_le_geom {m n : ℕ} (hm : 2 ≤ m)
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {T : ℕ} {η : ℝ} (hA : NetworkWeightAssump A T η)
    {x z : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hz : ∀ k i, z k i = ∑ j, A k i j • x k j) (k : ℕ) :
    let E : ℕ → ℝ := fun r ↦ ∑ j, ‖alg1Error x z (r + 1) j‖
    ∑ i, ‖x (k + 1) i - consensusAvg x (k + 1)‖ ≤
      (m : ℝ) * lemma3Lambda m T η * (∑ j, ‖x 0 j‖) * lemma3Q m T η ^ k + 2 * E k +
        (m : ℝ) * lemma3Lambda m T η * ∑ r ∈ Finset.range k, lemma3Q m T η ^ (k - r - 1) * E r := by
  intro E
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc ∑ i, ‖x (k + 1) i - consensusAvg x (k + 1)‖
      ≤ ∑ _i : Fin m, (lemma3Lambda m T η * lemma3Q m T η ^ k * ∑ j, ‖x 0 j‖ +
          ‖alg1Error x z (k + 1) _i‖ +
          ∑ r ∈ Finset.range k, lemma3Lambda m T η * lemma3Q m T η ^ (k - r - 1) * E r +
          (m : ℝ)⁻¹ * E k) := Finset.sum_le_sum fun i _ ↦ norm_sub_consensusAvg_le_geom hm hA hz i k
    _ = (m : ℝ) * lemma3Lambda m T η * (∑ j, ‖x 0 j‖) * lemma3Q m T η ^ k + 2 * E k +
          (m : ℝ) * lemma3Lambda m T η *
            ∑ r ∈ Finset.range k, lemma3Q m T η ^ (k - r - 1) * E r := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, E]
        rw [← mul_assoc (m : ℝ) (m : ℝ)⁻¹ (E k), mul_inv_cancel₀ hm_ne, one_mul,
          Finset.mul_sum (s := Finset.range k), Finset.mul_sum (s := Finset.range k),
          Finset.sum_congr rfl fun r (_ : r ∈ Finset.range k) ↦
            show (m : ℝ) * (lemma3Lambda m T η * lemma3Q m T η ^ (k - r - 1) * E r) =
              (m : ℝ) * lemma3Lambda m T η * (lemma3Q m T η ^ (k - r - 1) * E r) by ring]
        ring

/-- Cumulative stepsize-weighted feasible consensus error is strictly controlled by a small
fraction `β₁ > 0` of the squared projection perturbations plus a multiple of `∑ c k ^ 2` and a
positive constant term. -/
theorem weighted_sum_norm_sub_feasibleAvg_lt
    {m n : ℕ} [NeZero m] {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {xbar : EuclideanSpace ℝ (Fin n)} {ρ D : ℝ} (hρ : 0 < ρ)
    (hball : Metric.closedBall xbar ρ ⊆ feasibleSet X)
    (hD : ∀ u ∈ ⋃ i, X i, ∀ w ∈ ⋃ i, X i, ‖u - w‖ ≤ D)
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {T : ℕ} {η : ℝ}
    (hA : NetworkWeightAssump A T η)
    {x z : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ k i, x k i ∈ X i) (hz : ∀ k i, z k i = ∑ j, A k i j • x k j)
    {c : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k) (hc_anti : Antitone c)
    {Lbar β₁ : ℝ} (hL : 0 < Lbar) (hβ₀ : 0 < β₁) :
    ∃ β₂ > 0, ∃ β₃ > 0, ∀ N : ℕ,
      2 * Lbar * ∑ k ∈ Finset.range (N + 1),
          c k * ∑ i, ‖x (k + 1) i - feasibleAvg X xbar ρ x (k + 1)‖ <
        β₁ * ∑ k ∈ Finset.range (N + 1), ∑ i, ‖alg1Error x z (k + 1) i‖ ^ 2 +
          β₂ * ∑ k ∈ Finset.range (N + 1), c k ^ 2 + β₃ := by
  by_cases hm : 2 ≤ m
  · have hT : 1 ≤ T := hA.periodic.one_le
    set lam := lemma3Lambda m T η; set q := lemma3Q m T η
    have hlam_pos := lemma3Lambda_pos hm hT hA.eta_pos hA.eta_lt_one
    have hq_pos := lemma3Q_pos hm hT hA.eta_pos hA.eta_lt_one
    have hq_lt := lemma3Q_lt_one hm hT hA.eta_pos hA.eta_lt_one
    have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
    have hxbar_u : xbar ∈ ⋃ i, X i :=
      Set.mem_iUnion.mpr ⟨0, feasibleSet_subset X 0 (hball (Metric.mem_closedBall_self hρ.le))⟩
    have hD_nn : 0 ≤ D := by simpa only [sub_self, norm_zero] using hD xbar hxbar_u xbar hxbar_u
    set μ := (2 / ρ) * (m : ℝ) * D + 1; have hμ_pos : 0 < μ := by positivity
    set M := 2 * Lbar * μ; have hM_pos : 0 < M := by positivity
    set K := M * (m : ℝ) * lam * (1 - q)⁻¹
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    set β₂ : ℝ := (m : ℝ) * (2 * M ^ 2 / β₁) + (m : ℝ) * (2 * (K / 2) ^ 2 / β₁)
    set β₃ : ℝ := M * (m : ℝ) * lam * (∑ j, ‖x 0 j‖) * c 0 * (1 - q)⁻¹ + 1
    have hβ₃_pos : 0 < β₃ := by
      have hnn : 0 ≤ M * (m : ℝ) * lam * (∑ j, ‖x 0 j‖) * c 0 * (1 - q)⁻¹ := by
        have hx0 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ norm_nonneg (x 0 j)
        have hc0 := hc_nn 0
        positivity
      linarith
    refine ⟨β₂, by positivity, β₃, hβ₃_pos, fun N ↦ ?_⟩
    let E : ℕ → ℝ := fun r ↦ ∑ j, ‖alg1Error x z (r + 1) j‖
    have hE_nn : ∀ r, 0 ≤ E r := fun r ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hsum_feas :
        2 * Lbar * ∑ k ∈ Finset.range (N + 1),
            c k * ∑ i, ‖x (k + 1) i - feasibleAvg X xbar ρ x (k + 1)‖ ≤
          (M * (m : ℝ) * lam * (∑ j, ‖x 0 j‖) * ∑ k ∈ Finset.range (N + 1), c k * q ^ k) +
            (2 * M * ∑ k ∈ Finset.range (N + 1), c k * E k) +
            (M * (m : ℝ) * lam * ∑ k ∈ Finset.range (N + 1),
              c k * ∑ r ∈ Finset.range k, q ^ (k - r - 1) * E r) := by
      have h1 : 2 * Lbar * ∑ k ∈ Finset.range (N + 1),
            c k * ∑ i, ‖x (k + 1) i - feasibleAvg X xbar ρ x (k + 1)‖ ≤
          M * ∑ k ∈ Finset.range (N + 1), c k * ((m : ℝ) * lam * (∑ j, ‖x 0 j‖) * q ^ k +
              2 * E k + (m : ℝ) * lam * ∑ r ∈ Finset.range k, q ^ (k - r - 1) * E r) := by
        calc _ ≤ 2 * Lbar * ∑ k ∈ Finset.range (N + 1),
                c k * (μ * ∑ i, ‖x (k + 1) i - consensusAvg x (k + 1)‖) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
                (sum_norm_sub_feasibleAvg_le hρ hball (hx (k + 1)) hD) (hc_nn k)) (by positivity)
          _ = M * ∑ k ∈ Finset.range (N + 1),
                c k * ∑ i, ‖x (k + 1) i - consensusAvg x (k + 1)‖ := by
              rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
              (sum_norm_sub_consensusAvg_le_geom hm hA hz k) (hc_nn k)) hM_pos.le
      refine h1.trans_eq ?_
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum (s := Finset.range (N + 1))]
      congr 1; · congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by ring
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hTermA : M * (m : ℝ) * lam * (∑ j, ‖x 0 j‖) * ∑ k ∈ Finset.range (N + 1), c k * q ^ k ≤
        M * (m : ℝ) * lam * (∑ j, ‖x 0 j‖) * c 0 * (1 - q)⁻¹ := by
      have hgeom : ∑ k ∈ Finset.range (N + 1), c k * q ^ k ≤ c 0 * (1 - q)⁻¹ := by
        calc ∑ k ∈ Finset.range (N + 1), c k * q ^ k
            ≤ ∑ k ∈ Finset.range (N + 1), c 0 * q ^ k := Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_right (hc_anti (Nat.zero_le k)) (pow_nonneg hq_pos.le k)
          _ = c 0 * ∑ k ∈ Finset.range (N + 1), q ^ k := (Finset.mul_sum _ _ _).symm
          _ ≤ c 0 * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left
              (sum_range_pow_le_inv_one_sub hq_pos.le hq_lt (N + 1)) (hc_nn 0)
      have hx0 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ norm_nonneg (x 0 j)
      have hcoef_nn : 0 ≤ M * (m : ℝ) * lam * ∑ j, ‖x 0 j‖ := by positivity
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hgeom hcoef_nn
    have hTermB := young_sum_err_bound hβ₀ c (alg1Error x z) N (coeff := M)
    have hTermC : M * (m : ℝ) * lam * ∑ k ∈ Finset.range (N + 1),
            c k * ∑ r ∈ Finset.range k, q ^ (k - r - 1) * E r ≤
          (β₁ / 2) * ∑ r ∈ Finset.range (N + 1), ∑ j, ‖alg1Error x z (r + 1) j‖ ^ 2 +
            ((m : ℝ) * (2 * (K / 2) ^ 2 / β₁)) * ∑ r ∈ Finset.range (N + 1), c r ^ 2 := by
      have hconv := (mul_le_mul_of_nonneg_left (weighted_geom_conv_bound hc_nn hc_anti hE_nn
        hq_pos.le hq_lt N) (by positivity : 0 ≤ M * (m : ℝ) * lam)).trans_eq
        (show M * (m : ℝ) * lam * ((1 - q)⁻¹ * ∑ r ∈ Finset.range (N + 1), c r * E r) =
          2 * (K / 2) * ∑ r ∈ Finset.range (N + 1), c r * E r by dsimp only [K]; ring)
      exact hconv.trans (young_sum_err_bound hβ₀ c (alg1Error x z) N (coeff := K / 2))
    linarith [hsum_feas.trans (add_le_add (add_le_add hTermA hTermB) hTermC)]
  · have hm1 : m = 1 := by have := NeZero.ne m; omega
    have hsub : Subsingleton (Fin m) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun N ↦ ?_⟩
    have hlhs0 : ∑ k ∈ Finset.range (N + 1),
        c k * ∑ i, ‖x (k + 1) i - feasibleAvg X xbar ρ x (k + 1)‖ = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have huniv : (Finset.univ : Finset (Fin m)) = {0} := by ext a; simp [Subsingleton.elim a 0]
        have havg : consensusAvg x (k + 1) = x (k + 1) 0 := by
          have hm1_r : (m : ℝ) = 1 := by exact_mod_cast hm1
          rw [consensusAvg_apply, huniv, Finset.sum_singleton, hm1_r]; simp
        have hinf : infDistSum X (consensusAvg x (k + 1)) = 0 := by
          rw [infDistSum_apply, huniv, Finset.sum_singleton, havg]
          exact Metric.infDist_zero_of_mem (hx (k + 1) 0)
        have hfeas : feasibleAvg X xbar ρ x (k + 1) = x (k + 1) 0 := by
          rw [feasibleAvg_apply, hinf, zero_add, div_self hρ.ne', zero_div, one_smul, zero_smul,
            add_zero, havg]
        rw [Finset.sum_eq_zero fun i _ ↦ by rw [Subsingleton.elim i 0, hfeas, sub_self, norm_zero],
          mul_zero]
    rw [hlhs0, mul_zero]
    nlinarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range (N + 1)) ↦
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖alg1Error x z (k + 1) i‖,
      Finset.sum_nonneg fun k (_ : k ∈ Finset.range (N + 1)) ↦ sq_nonneg (c k)]

end WeightedConsensusSum

end Papers.arxiv_1909_04351

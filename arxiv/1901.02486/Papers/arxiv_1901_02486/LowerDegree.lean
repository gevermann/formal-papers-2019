/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, Rémy Sanchis,
   "Agglomeration in a preferential attachment random graph with edge-steps",
   arXiv:1901.02486 (v1), https://arxiv.org/abs/1901.02486. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1901_02486.Transition

/-!
# Polynomial Lower Bounds on Maximum Degree and Distinct Neighbor Count

This module proves polynomial lower-bound tail estimates for the maximum vertex degree and maximum
distinct neighbor count in the preferential attachment random graph with edge-steps
`(paGraph p t)_{t ≥ 1}` (`clus_arxiv.tex`, Section 2.1).

## Main declarations

* `cor_lowerdeg`: for `0 ≤ p ≤ 1` and `ε > 0`, there exist `C₁, C₂, δ > 0` such that
  `ℙ(∃ j ∈ V(G_t), d_t(j) ≥ C₁ t^{c_p (1 - ε)}) ≥ 1 - C₂ t^{-δ}` for all `t ≥ 1`.
* `lemma_neigh`: for `0 < p ≤ 1` and `ε > 0`, there exist `C'₁, C'₂, δ' > 0` such that
  `ℙ(∃ j ∈ V(G_t), Γ_t(j) ≥ C'₁ t^{c_p (1 - ε)}) ≥ 1 - C'₂ t^{-δ'}` for all `t ≥ 1`.

## Source correspondence

Compiled source `clus_arxiv.tex`:
* Section 2.1 (`\label{cor:lowerdeg}`, lines 224–230): `cor_lowerdeg` (proved unconditionally
  via inverse-moment supermartingale recurrences for vertex `1`).
* Section 2.1 (`\label{lemma:neigh}`, lines 231–255): `lemma_neigh` (proved via `cor_lowerdeg`
  at `t / 2` and exponential supermartingale concentration for vertex-steps on `[t / 2, t)`).

## Formalization notes

See `Papers/arxiv-1901.02486/README.md` for boundary degeneracy of Lemma 1 at `p = 0`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph

namespace Papers.arxiv_1901_02486

/-! ### Elementary Real Inequalities for Inverse Moments and Exponential Tails -/

/-- Upper bound `(x + h) ^ (-θ) - x ^ (-θ) ≤ -x ^ (-θ) * (θ * h) / (x + h + θ * h)` for
`x > 0`, `h > 0`, and `θ > 0`. -/
private lemma rpow_neg_sub_le {x h θ : ℝ} (hx : 0 < x) (hh : 0 < h) (hθ : 0 < θ) :
    (x + h) ^ (-θ) - x ^ (-θ) ≤ -x ^ (-θ) * (θ * h) / (x + h + θ * h) := by
  have hxh : 0 < x + h := by linarith
  have hden : 0 < x + h + θ * h := by positivity
  have hr_pos : 0 < x / (x + h) := div_pos hx hxh
  have hlog : Real.log (x / (x + h)) ≤ -h / (x + h) := by
    have h1 := Real.log_le_sub_one_of_pos hr_pos
    have h2 : x / (x + h) - 1 = -h / (x + h) := by field_simp; ring
    linarith
  have hmul_log : θ * Real.log (x / (x + h)) ≤ -θ * h / (x + h) := by
    have h1 := mul_le_mul_of_nonneg_left hlog hθ.le
    have h2 : θ * (-h / (x + h)) = -θ * h / (x + h) := by ring
    linarith
  have hexp1 : (x / (x + h)) ^ θ ≤ Real.exp (-θ * h / (x + h)) := by
    rw [Real.rpow_def_of_pos hr_pos, mul_comm]; exact Real.exp_le_exp.mpr hmul_log
  have hexp2 : Real.exp (-θ * h / (x + h)) ≤ (x + h) / (x + h + θ * h) := by
    have h1 := Real.add_one_le_exp (θ * h / (x + h))
    have h1_eq : θ * h / (x + h) + 1 = (x + h + θ * h) / (x + h) := by field_simp; ring
    rw [h1_eq] at h1
    rw [show -θ * h / (x + h) = -(θ * h / (x + h)) by ring, Real.exp_neg]
    exact (inv_anti₀ (div_pos hden hxh) h1).trans_eq (inv_div _ _)
  have hrpow_id : (x + h) ^ (-θ) = x ^ (-θ) * (x / (x + h)) ^ θ := by
    rw [Real.div_rpow hx.le hxh.le, Real.rpow_neg hx.le, Real.rpow_neg hxh.le, div_eq_mul_inv,
      ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hx θ).ne', one_mul]
  have hxneg_pos : 0 < x ^ (-θ) := Real.rpow_pos_of_pos hx (-θ)
  calc (x + h) ^ (-θ) - x ^ (-θ)
      = x ^ (-θ) * ((x / (x + h)) ^ θ - 1) := by rw [hrpow_id]; ring
    _ ≤ x ^ (-θ) * ((x + h) / (x + h + θ * h) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hxneg_pos.le
    _ = -x ^ (-θ) * (θ * h) / (x + h + θ * h) := by field_simp; ring

/-- Bernoulli-type lower bound `1 - α * x ≤ (1 + x) ^ (-α)` for `0 ≤ x` and `0 ≤ α`. -/
private lemma one_sub_mul_le_one_add_rpow_neg {x α : ℝ} (hx : 0 ≤ x) (hα : 0 ≤ α) :
    1 - α * x ≤ (1 + x) ^ (-α) := by
  have h1x : 0 < 1 + x := by linarith
  have hlog : Real.log (1 + x) ≤ x := (Real.log_le_sub_one_of_pos h1x).trans_eq (by ring)
  calc 1 - α * x = -α * x + 1 := by ring
    _ ≤ Real.exp (-α * x) := Real.add_one_le_exp (-α * x)
    _ ≤ Real.exp (-α * Real.log (1 + x)) := Real.exp_le_exp.mpr (by nlinarith)
    _ = (1 + x) ^ (-α) := by rw [Real.rpow_def_of_pos h1x, mul_comm]

/-- Quadratic upper bound `(1 + x) ^ (-β) ≤ 1 - β * x + 2 * β * x ^ 2` for `0 ≤ x ≤ 1`
and `0 < β < 1`. -/
private lemma one_add_rpow_neg_le {x β : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    (1 + x) ^ (-β) ≤ 1 - β * x + 2 * β * x ^ 2 := by
  have h1x : 0 < 1 + x := by linarith
  have hlog : x - x ^ 2 ≤ Real.log (1 + x) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x); rw [Real.log_inv] at h
    have h1 : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
    have h2 : x - x ^ 2 ≤ x / (1 + x) := by rw [le_div_iff₀ h1x]; nlinarith [sq_nonneg x]
    linarith
  have hxsub : 0 ≤ x - x ^ 2 := by nlinarith
  set z : ℝ := β * (x - x ^ 2)
  have hz0 : 0 ≤ z := mul_nonneg hβ0.le hxsub
  have hexp1 : (1 + x) ^ (-β) ≤ Real.exp (-z) := by
    rw [Real.rpow_def_of_pos h1x, mul_comm]
    exact Real.exp_le_exp.mpr (by dsimp [z]; nlinarith)
  have hexp2 : Real.exp (-z) ≤ (1 + z)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by linarith) ((Real.add_one_le_exp z).trans_eq' (by ring))
  have hinv_le : (1 + z)⁻¹ ≤ 1 - β * x + 2 * β * x ^ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    have hprod : (1 - β * x + 2 * β * x ^ 2) * (1 + z) =
        1 + β * x ^ 2 * (1 - β * (1 - x) ^ 2) + β ^ 2 * x ^ 3 * (1 - x) := by dsimp [z]; ring
    have hsq1 : (1 - x) ^ 2 ≤ 1 := by nlinarith
    have hsub : 0 ≤ 1 - β * (1 - x) ^ 2 := by nlinarith
    have hrem1 : 0 ≤ β * x ^ 2 * (1 - β * (1 - x) ^ 2) := by positivity
    have hrem2 : 0 ≤ β ^ 2 * x ^ 3 * (1 - x) := by positivity
    linarith
  exact hexp1.trans (hexp2.trans hinv_le)

/-- Logarithmic lower bound `Real.log m ≤ ∑ s ∈ Finset.Ico 1 m, 1 / s` for `1 ≤ m`. -/
private lemma log_le_harmonic_ico {m : ℕ} (hm : 1 ≤ m) :
    Real.log (m : ℝ) ≤ ∑ s ∈ Finset.Ico 1 m, (1 : ℝ) / (s : ℝ) := by
  induction hm with
  | refl => simp
  | @step k hk ih =>
    rw [Finset.sum_Ico_succ_top hk]
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hlog_step : Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
      rw [← Real.log_div hk1.ne' hk0.ne',
        show ((k : ℝ) + 1) / (k : ℝ) = 1 + 1 / (k : ℝ) by field_simp]
      exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
    push_cast; linarith

/-- Stretched exponential decay bound `Real.exp (-κ * x ^ η) ≤ C * x ^ (-1)` for `1 ≤ x`
whenever `0 < κ` and `0 < η`. -/
private lemma exp_neg_rpow_le_mul_rpow_neg_one {κ η : ℝ} (hκ : 0 < κ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → Real.exp (-κ * x ^ η) ≤ C * x ^ (-1 : ℝ) := by
  let k : ℕ := Nat.ceil (1 / η)
  have hk_ge : 1 / η ≤ (k : ℝ) := Nat.le_ceil (1 / η)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hκk_pos : 0 < κ ^ k := pow_pos hκ k
  refine ⟨(k.factorial : ℝ) / κ ^ k, div_pos hfac_pos hκk_pos, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  set y : ℝ := x ^ η
  have hy_ge1 : 1 ≤ y := Real.one_le_rpow hx hη.le
  have hκy_nonneg : 0 ≤ κ * y := by positivity
  have htaylor : (κ * y) ^ k / (k.factorial : ℝ) ≤ Real.exp (κ * y) :=
    (Finset.single_le_sum (fun i _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
      (Real.sum_le_exp_of_nonneg (by positivity) _)
  have hyk_le : y ^ k ≤ ((k.factorial : ℝ) / κ ^ k) * Real.exp (κ * y) := by
    rw [mul_pow, div_le_iff₀ hfac_pos] at htaylor
    rw [div_mul_eq_mul_div, le_div_iff₀ hκk_pos]; linarith
  have hx_le_yk : x ≤ y ^ k := by
    have h1 : x = y ^ (1 / η) := by
      dsimp [y]; rw [← Real.rpow_mul hx_pos.le, mul_one_div_cancel hη.ne', Real.rpow_one]
    have h2 : y ^ (1 / η) ≤ y ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hy_ge1 hk_ge
    rwa [← h1, Real.rpow_natCast] at h2
  have hprod : x * Real.exp (-κ * y) ≤ (k.factorial : ℝ) / κ ^ k := by
    rw [show -κ * y = -(κ * y) by ring, Real.exp_neg]
    calc x * (Real.exp (κ * y))⁻¹
        ≤ y ^ k * (Real.exp (κ * y))⁻¹ :=
          mul_le_mul_of_nonneg_right hx_le_yk (inv_nonneg.mpr (Real.exp_pos _).le)
      _ ≤ (((k.factorial : ℝ) / κ ^ k) * Real.exp (κ * y)) * (Real.exp (κ * y))⁻¹ :=
          mul_le_mul_of_nonneg_right hyk_le (inv_nonneg.mpr (Real.exp_pos _).le)
      _ = (k.factorial : ℝ) / κ ^ k := by
          rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  rw [Real.rpow_neg_one, mul_comm ((k.factorial : ℝ) / κ ^ k) x⁻¹]
  exact (le_inv_mul_iff₀ hx_pos).mpr hprod

/-- Lower bound `1 / 2 < 1 - Real.exp (-1)`. -/
private lemma half_lt_one_sub_exp_neg_one : (1 : ℝ) / 2 < 1 - Real.exp (-1) := by
  have hsum := Real.sum_le_exp_of_nonneg zero_le_one 3
  have hval : ∑ i ∈ Finset.range 3, (1 : ℝ) ^ i / (i.factorial : ℝ) = 5 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  have hinv : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg]; exact (inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith)
  linarith

/-! ### Measure, Filtration, and Markov Helpers -/

private def IsFinAdapted {α : Type*} (ℱ : MeasurableSpace PAOmega) (X : PAOmega → α) : Prop :=
  ∃ S : Finset α, (∀ ω, X ω ∈ S) ∧ ∀ y, MeasurableSet[ℱ] {ω | X ω = y}

private noncomputable def paStateRange : ℕ → Finset (Graph ℕ ℕ × ℕ)
  | 0 => {(Graph.bouquet 1 {1}, 1)}
  | 1 => {(Graph.bouquet 1 {1}, 1)}
  | s + 2 => by
    classical
    exact (paStateRange (s + 1)).biUnion fun st ↦
      if h : V(st.1) = Set.Icc 1 st.2 ∧ E(st.1) = Set.Icc 1 (s + 1) ∧ 1 ≤ st.2 then
        have he : s + 1 + 1 ∉ E(st.1) := by rw [h.2.1]; simp
        (Finset.Icc 1 st.2).biUnion fun u ↦
          if hu : u ∈ Set.Icc 1 st.2 then
            {(addSingleEdge st.1 (Set.Icc 1 (st.2 + 1)) (s + 1 + 1) (st.2 + 1) u
                (h.1 ▸ Set.Icc_subset_Icc_right (Nat.le_succ st.2))
                (Set.right_mem_Icc.mpr (by omega))
                (Set.Icc_subset_Icc_right (Nat.le_succ st.2) hu) he, st.2 + 1)} ∪
            (Finset.Icc 1 st.2).biUnion fun w ↦
              if hw : w ∈ Set.Icc 1 st.2 then
                {(addSingleEdge st.1 (Set.Icc 1 st.2) (s + 1 + 1) u w
                    (h.1 ▸ Subset.rfl) hu hw he, st.2)}
              else ∅
          else ∅
      else {(st.1, st.2)}

private lemma paState_mem_range (p : ℝ) (s : ℕ) (ω : PAOmega) :
    paState p s ω ∈ paStateRange s := by
  classical
  induction s with
  | zero => simp [paStateRange]
  | succ s ih =>
    cases s with
    | zero => simp [paStateRange]
    | succ s =>
      have hinv := paState_invariants p (s + 1) (by omega) ω
      rw [paGraph_def, paNumVertices_def] at hinv
      have hcond : V((paState p (s + 1) ω).1) = Set.Icc 1 (paState p (s + 1) ω).2 ∧
          E((paState p (s + 1) ω).1) = Set.Icc 1 (s + 1) ∧ 1 ≤ (paState p (s + 1) ω).2 :=
        ⟨hinv.1, hinv.2.1, hinv.2.2.1⟩
      rw [paState_succ p (by omega) ω, paGraph_def, paNumVertices_def, stepGraph_def,
        dite_eq_left hcond]
      dsimp only [paStateRange]
      refine Finset.mem_biUnion.mpr ⟨paState p (s + 1) ω, ih, ?_⟩
      rw [dite_eq_left hcond]
      set u := pickByDegree (paState p (s + 1) ω).1 (paState p (s + 1) ω).2 (s + 1) (ω (s + 1, 1))
      set w := pickByDegree (paState p (s + 1) ω).1 (paState p (s + 1) ω).2 (s + 1) (ω (s + 1, 2))
      have hu : u ∈ Set.Icc 1 (paState p (s + 1) ω).2 := pickByDegree_mem hcond.2.2 _ _
      have hw : w ∈ Set.Icc 1 (paState p (s + 1) ω).2 := pickByDegree_mem hcond.2.2 _ _
      refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_Icc.mpr hu, ?_⟩
      rw [dite_eq_left hu, Finset.mem_union]
      by_cases hc : ω (s + 1, 0) ≤ p
      · rw [ite_eq_left hc]; exact Or.inl (Finset.mem_singleton_self _)
      · rw [ite_eq_right hc]; right
        refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_Icc.mpr hw, ?_⟩
        rw [dite_eq_left hw]; exact Finset.mem_singleton_self _

private lemma finAdapted_measurableSet_eq {α : Type*} {ℱ : MeasurableSpace PAOmega}
    {X : PAOmega → α} (hX : FinAdapted ℱ X) (y : α) :
    MeasurableSet[ℱ] {ω | X ω = y} := by
  classical
  have h1 := (FinAdapted.stronglyMeasurable
    (FinAdapted.comp hX (fun x ↦ if x = y then (1 : ℝ) else 0))).measurable
    (measurableSet_singleton (1 : ℝ))
  have heq : ((fun ω ↦ if X ω = y then (1 : ℝ) else 0) ⁻¹' {1}) = {ω | X ω = y} := by ext ω; simp
  rwa [heq] at h1

private lemma paState_isFinAdapted (p : ℝ) (s : ℕ) :
    IsFinAdapted (paFiltration s) (paState p s) :=
  ⟨paStateRange s, paState_mem_range p s, finAdapted_measurableSet_eq (paState_finAdapted p s)⟩

private lemma paState_comp_finAdapted {α : Type*} (p : ℝ) (t : ℕ) (f : Graph ℕ ℕ × ℕ → α) :
    FinAdapted (paFiltration t) (fun ω ↦ f (paState p t ω)) :=
  FinAdapted.comp (paState_finAdapted p t) f

private lemma IsFinAdapted.prod {α β : Type*} {ℱ : MeasurableSpace PAOmega}
    {X : PAOmega → α} {Y : PAOmega → β} (hX : IsFinAdapted ℱ X) (hY : IsFinAdapted ℱ Y) :
    IsFinAdapted ℱ (fun ω ↦ (X ω, Y ω)) := by
  classical
  obtain ⟨SX, hSX, hmX⟩ := hX; obtain ⟨SY, hSY, hmY⟩ := hY
  refine ⟨SX ×ˢ SY, fun ω ↦ Finset.mem_product.mpr ⟨hSX ω, hSY ω⟩, fun ⟨a, b⟩ ↦ ?_⟩
  have heq : {ω | (X ω, Y ω) = (a, b)} = {ω | X ω = a} ∩ {ω | Y ω = b} := by
    ext ω; simp [Prod.mk.injEq]
  rw [heq]; exact (hmX a).inter (hmY b)

private lemma IsFinAdapted.mono {α : Type*} {ℱ₁ ℱ₂ : MeasurableSpace PAOmega} (hle : ℱ₁ ≤ ℱ₂)
    {X : PAOmega → α} (hX : IsFinAdapted ℱ₁ X) : IsFinAdapted ℱ₂ X := by
  obtain ⟨S, hS, hmS⟩ := hX; exact ⟨S, hS, fun y ↦ hle _ (hmS y)⟩

private lemma IsFinAdapted.measurable_pi_real {ℱ : MeasurableSpace PAOmega}
    (hle : ℱ ≤ MeasurableSpace.pi) {X : PAOmega → ℝ} (hX : IsFinAdapted ℱ X) :
    @Measurable PAOmega ℝ MeasurableSpace.pi _ X := by
  obtain ⟨S, hS, hmS⟩ := hX
  have heq : X = fun ω ↦ ∑ y ∈ S, ({ω' | X ω' = y}.indicator (fun _ ↦ y)) ω := by
    ext ω; rw [Finset.sum_eq_single (X ω)]
    · simp
    · intro y _ hy; simp [Set.indicator_of_notMem, Ne.symm hy]
    · intro hnot; exact absurd (hS ω) hnot
  rw [heq]
  have hsum_sm : StronglyMeasurable[ℱ]
      (∑ y ∈ S, ({ω' | X ω' = y}.indicator (fun _ : PAOmega ↦ y))) :=
    Finset.stronglyMeasurable_sum S fun y _ ↦
      (stronglyMeasurable_const : StronglyMeasurable[ℱ] (fun _ : PAOmega ↦ y)).indicator (hmS y)
  have hfn_eq : (∑ y ∈ S, ({ω' | X ω' = y}.indicator (fun _ : PAOmega ↦ y))) =
      fun ω ↦ ∑ y ∈ S, ({ω' | X ω' = y}.indicator (fun _ ↦ y)) ω := by
    ext ω; exact Finset.sum_apply ω S _
  rw [← hfn_eq]; exact (hsum_sm.mono hle).measurable

private lemma IsFinAdapted.integrable_paMeasure {ℱ : MeasurableSpace PAOmega}
    (hle : ℱ ≤ MeasurableSpace.pi) {X : PAOmega → ℝ} (hX : IsFinAdapted ℱ X) :
    Integrable X paMeasure := by
  obtain ⟨S, hS, hmS⟩ := hX
  let ω₀ : PAOmega := fun _ ↦ (0 : ℝ)
  let C : ℝ := S.sup' ⟨X ω₀, hS ω₀⟩ (fun y : ℝ ↦ |y|)
  have hm := IsFinAdapted.measurable_pi_real hle ⟨S, hS, hmS⟩
  refine (MemLp.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun ω ↦ ?_)).integrable one_le_two
  rw [Real.norm_eq_abs]; exact Finset.le_sup' (fun y : ℝ ↦ |y|) (hS ω)

private lemma finAdapted_measurableSet_lt_nat {ℱ : MeasurableSpace PAOmega}
    {X : PAOmega → ℕ} (hX : FinAdapted ℱ X) (n : ℕ) :
    MeasurableSet[ℱ] {ω | X ω < n} := by
  have heq : {ω : PAOmega | X ω < n} = ⋃ k ∈ Finset.range n, {ω | X ω = k} := by ext ω; simp
  rw [heq]; exact Finset.measurableSet_biUnion _ fun k _ ↦ finAdapted_measurableSet_eq hX k

private lemma finAdapted_measurable_pi_real {ℱ : MeasurableSpace PAOmega}
    (hle : ℱ ≤ MeasurableSpace.pi) {X : PAOmega → ℝ} (hX : FinAdapted ℱ X) :
    @Measurable PAOmega ℝ MeasurableSpace.pi _ X :=
  ((FinAdapted.stronglyMeasurable hX).mono hle).measurable

private lemma IsFinAdapted.partition_setIntegral {α : Type*}
    {ℱ : MeasurableSpace PAOmega} (hle : ℱ ≤ MeasurableSpace.pi)
    {X : PAOmega → α} (hX : IsFinAdapted ℱ X) {A : Set PAOmega} (hA : MeasurableSet[ℱ] A)
    {f : PAOmega → ℝ} (hf : Integrable f paMeasure) :
    ∫ ω in A, f ω ∂paMeasure =
      ∑ x ∈ hX.choose, ∫ ω in A ∩ {ω' | X ω' = x}, f ω ∂paMeasure := by
  classical
  have hS := hX.choose_spec.1; have hmS := hX.choose_spec.2
  have hdisj : (hX.choose : Set α).PairwiseDisjoint (fun x ↦ A ∩ {ω' | X ω' = x}) := by
    intro x₁ _ x₂ _ hne; dsimp only [Function.onFun]; rw [Set.disjoint_left]
    rintro ω ⟨_, h1⟩ ⟨_, h2⟩; exact hne (h1.symm.trans h2)
  have hunion : A = ⋃ x ∈ hX.choose, A ∩ {ω' | X ω' = x} := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun h ↦ ⟨X ω, hS ω, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
  conv_lhs => rw [hunion]
  exact integral_biUnion_finset hX.choose
    (fun x _ ↦ (hle _ hA).inter (hle _ (hmS x))) hdisj (fun _ _ ↦ hf.integrableOn)

private lemma markov_real_le {E : Set PAOmega} (hE : MeasurableSet E)
    {f : PAOmega → ℝ} (hf : Integrable f paMeasure) (hf0 : ∀ ω, 0 ≤ f ω)
    {c : ℝ} (hc : 0 < c) (hlow : ∀ ω ∈ E, c ≤ f ω) :
    paMeasure.real E ≤ c⁻¹ * ∫ ω, f ω ∂paMeasure := by
  have h1 : c * paMeasure.real E ≤ ∫ ω, f ω ∂paMeasure := by
    calc c * paMeasure.real E
        = ∫ _ in E, c ∂paMeasure := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in E, f ω ∂paMeasure :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top paMeasure E))
            hf.integrableOn hE hlow
      _ ≤ ∫ ω, f ω ∂paMeasure := setIntegral_le_integral hf (ae_of_all _ hf0)
  exact (le_inv_mul_iff₀ hc).mpr h1

private noncomputable def stepInd (s : ℕ) (F₀ F₁ F₂ : Set ℝ) (ω : PAOmega) : ℝ :=
  ({ω' | ω' (s, 0) ∈ F₀}.indicator (fun _ ↦ (1 : ℝ)) ω) *
  ({ω' | ω' (s, 1) ∈ F₁}.indicator (fun _ ↦ (1 : ℝ)) ω) *
  ({ω' | ω' (s, 2) ∈ F₂}.indicator (fun _ ↦ (1 : ℝ)) ω)

private lemma stepInd_eq_indicator (s : ℕ) (F₀ F₁ F₂ : Set ℝ) :
    stepInd s F₀ F₁ F₂ =
      ({ω' | ω' (s, 0) ∈ F₀} ∩ {ω' | ω' (s, 1) ∈ F₁} ∩ {ω' | ω' (s, 2) ∈ F₂}).indicator
        (fun _ ↦ (1 : ℝ)) := by
  ext ω
  dsimp [stepInd]
  by_cases a0 : ω (s, 0) ∈ F₀ <;> by_cases a1 : ω (s, 1) ∈ F₁ <;>
    by_cases a2 : ω (s, 2) ∈ F₂ <;> simp [a0, a1, a2]

private lemma integrable_step_ind (s : ℕ) {F₀ F₁ F₂ : Set ℝ}
    (hF₀ : MeasurableSet F₀) (hF₁ : MeasurableSet F₁) (hF₂ : MeasurableSet F₂) :
    Integrable (stepInd s F₀ F₁ F₂) paMeasure := by
  rw [stepInd_eq_indicator]
  exact (integrable_const (1 : ℝ)).indicator
    ((((measurable_pi_apply (s, 0)) hF₀).inter ((measurable_pi_apply (s, 1)) hF₁)).inter
      ((measurable_pi_apply (s, 2)) hF₂))

private lemma setIntegral_step_ind (s : ℕ) {A : Set PAOmega}
    (hA : MeasurableSet[paFiltration s] A) {F₀ F₁ F₂ : Set ℝ}
    (hF₀ : MeasurableSet F₀) (hF₁ : MeasurableSet F₁) (hF₂ : MeasurableSet F₂) :
    ∫ ω in A, stepInd s F₀ F₁ F₂ ω ∂paMeasure =
      paMeasure.real A * unitUniform.real F₀ * unitUniform.real F₁ * unitUniform.real F₂ := by
  have hm : MeasurableSet
      ({ω' : PAOmega | ω' (s, 0) ∈ F₀} ∩ {ω' | ω' (s, 1) ∈ F₁} ∩ {ω' | ω' (s, 2) ∈ F₂}) :=
    (((measurable_pi_apply (s, 0)) hF₀).inter ((measurable_pi_apply (s, 1)) hF₁)).inter
      ((measurable_pi_apply (s, 2)) hF₂)
  rw [stepInd_eq_indicator, integral_indicator hm, Measure.restrict_restrict hm,
    setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm _ A, ← Set.inter_assoc,
    ← Set.inter_assoc]
  exact paMeasure_inter_step_events s hA hF₀ hF₁ hF₂

/-! ### Inverse-Moment One-Step Inequality for `d_s(1)` -/

/-- Shifted inverse-moment observable `(d + K) ^ (-θ)`. -/
private noncomputable def invMoment (K : ℕ) (θ : ℝ) (d : ℕ) : ℝ :=
  ((d : ℝ) + (K : ℝ)) ^ (-θ)

private lemma invMoment_pos {K : ℕ} (hK : 1 ≤ K) (θ : ℝ) (d : ℕ) :
    0 < invMoment K θ d := by
  have : 1 ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  exact Real.rpow_pos_of_pos (by positivity) (-θ)

private lemma invMoment_le_one {K : ℕ} (hK : 1 ≤ K) {θ : ℝ} (hθ : 0 ≤ θ) (d : ℕ) :
    invMoment K θ d ≤ 1 := by
  have : 1 ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) d])
    (by linarith)

private lemma invMoment_anti {K : ℕ} (hK : 1 ≤ K) {θ : ℝ} (hθ : 0 ≤ θ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    invMoment K θ d₂ ≤ invMoment K θ d₁ := by
  have : 1 ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)

private lemma invMoment_step_one {K : ℕ} (hK : 1 ≤ K) {θ : ℝ} (hθ : 0 < θ) (d : ℕ) :
    invMoment K θ (d + 1) - invMoment K θ d ≤
      -invMoment K θ d * θ / ((d : ℝ) + (K : ℝ) + 2 + 2 * θ) := by
  have hK1 : 1 ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  have h1 := rpow_neg_sub_le (by positivity : (0 : ℝ) < (d : ℝ) + (K : ℝ)) zero_lt_one hθ
  have hcast : ((d + 1 : ℕ) : ℝ) + (K : ℝ) = (d : ℝ) + (K : ℝ) + 1 := by push_cast; ring
  have hden1 : 0 < (d : ℝ) + (K : ℝ) + 1 + θ * 1 := by linarith
  have hden_le : (d : ℝ) + (K : ℝ) + 1 + θ * 1 ≤ (d : ℝ) + (K : ℝ) + 2 + 2 * θ := by linarith
  have hnum_pos : 0 < invMoment K θ d * θ := mul_pos (invMoment_pos hK θ d) hθ
  dsimp [invMoment] at hnum_pos ⊢
  rw [hcast]
  calc ((d : ℝ) + (K : ℝ) + 1) ^ (-θ) - ((d : ℝ) + (K : ℝ)) ^ (-θ)
      ≤ -((d : ℝ) + (K : ℝ)) ^ (-θ) * (θ * 1) / ((d : ℝ) + (K : ℝ) + 1 + θ * 1) := h1
    _ = -(((d : ℝ) + (K : ℝ)) ^ (-θ) * θ / ((d : ℝ) + (K : ℝ) + 1 + θ * 1)) := by ring
    _ ≤ -(((d : ℝ) + (K : ℝ)) ^ (-θ) * θ / ((d : ℝ) + (K : ℝ) + 2 + 2 * θ)) :=
        neg_le_neg (div_le_div_of_nonneg_left hnum_pos.le hden1 hden_le)
    _ = -((d : ℝ) + (K : ℝ)) ^ (-θ) * θ / ((d : ℝ) + (K : ℝ) + 2 + 2 * θ) := by ring

private lemma invMoment_step_two {K : ℕ} (hK : 1 ≤ K) {θ : ℝ} (hθ : 0 < θ) (d : ℕ) :
    invMoment K θ (d + 2) - invMoment K θ d ≤
      -invMoment K θ d * (2 * θ) / ((d : ℝ) + (K : ℝ) + 2 + 2 * θ) := by
  have hK1 : 1 ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  have h2 := rpow_neg_sub_le (by positivity : (0 : ℝ) < (d : ℝ) + (K : ℝ)) two_pos hθ
  have hcast : ((d + 2 : ℕ) : ℝ) + (K : ℝ) = (d : ℝ) + (K : ℝ) + 2 := by push_cast; ring
  dsimp [invMoment]; rw [hcast]
  have heq1 : (d : ℝ) + (K : ℝ) + 2 + θ * 2 = (d : ℝ) + (K : ℝ) + 2 + 2 * θ := by ring
  have heq2 : -((d : ℝ) + (K : ℝ)) ^ (-θ) * (θ * 2) = -((d : ℝ) + (K : ℝ)) ^ (-θ) * (2 * θ) := by
    ring
  rw [heq1, heq2] at h2; exact h2

/-- Master one-step expectation inequality for `invMoment K θ ((paGraph p s ω).degree 1)`. -/
private lemma invMoment_one_step {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {K : ℕ} (hK : 1 ≤ K) {θ : ℝ} (hθ : 0 < θ) {s : ℕ} (hs : 1 ≤ s) :
    ∫ ω, invMoment K θ ((paGraph p (s + 1) ω).degree 1) ∂paMeasure ≤
      ∫ ω, (1 - θ * cp p * (((paGraph p s ω).degree 1 : ℝ) /
        (((paGraph p s ω).degree 1 : ℝ) + (K : ℝ) + 2 + 2 * θ)) / (s : ℝ)) *
        invMoment K θ ((paGraph p s ω).degree 1) ∂paMeasure := by
  classical
  have hle_s : paFiltration s ≤ MeasurableSpace.pi := paFiltration.le s
  have hle_succ : paFiltration (s + 1) ≤ MeasurableSpace.pi := paFiltration.le (s + 1)
  have hst_fin := paState_isFinAdapted p s
  let lhs : PAOmega → ℝ := fun ω ↦ invMoment K θ ((paGraph p (s + 1) ω).degree 1)
  let rhs : PAOmega → ℝ := fun ω ↦
    (1 - θ * cp p * (((paGraph p s ω).degree 1 : ℝ) /
      (((paGraph p s ω).degree 1 : ℝ) + (K : ℝ) + 2 + 2 * θ)) / (s : ℝ)) *
      invMoment K θ ((paGraph p s ω).degree 1)
  have hlhs_fin : FinAdapted (paFiltration (s + 1)) lhs := by
    simpa only [lhs, paGraph_def] using
      paState_comp_finAdapted p (s + 1) (fun st ↦ invMoment K θ (st.1.degree 1))
  have hrhs_fin : FinAdapted (paFiltration s) rhs := by
    simpa only [rhs, paGraph_def] using
      paState_comp_finAdapted p s (fun st ↦
        (1 - θ * cp p * ((st.1.degree 1 : ℝ) /
          ((st.1.degree 1 : ℝ) + (K : ℝ) + 2 + 2 * θ)) / (s : ℝ)) *
          invMoment K θ (st.1.degree 1))
  rw [← setIntegral_univ (f := lhs), ← setIntegral_univ (f := rhs),
    hst_fin.partition_setIntegral hle_s (@MeasurableSet.univ PAOmega (paFiltration s))
      (FinAdapted.integrable_paMeasure hle_succ hlhs_fin),
    hst_fin.partition_setIntegral hle_s (@MeasurableSet.univ PAOmega (paFiltration s))
      (FinAdapted.integrable_paMeasure hle_s hrhs_fin)]
  refine Finset.sum_le_sum fun st _ ↦ ?_
  simp only [Set.univ_inter]
  let Ast := {ω' : PAOmega | paState p s ω' = st}
  have hAst_meas : MeasurableSet[paFiltration s] Ast :=
    finAdapted_measurableSet_eq (paState_finAdapted p s) st
  by_cases hne_Ast : Ast.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hne_Ast; simp [Ast, hne_Ast]
  obtain ⟨ω₀, hω₀⟩ := hne_Ast
  have hinv := paState_invariants p s hs ω₀
  rw [paGraph_def, paNumVertices_def, hω₀] at hinv
  have hsum_st : ∑ u ∈ Finset.Icc 1 st.2, st.1.degree u = 2 * s := by
    have := paGraph_sum_degree p hs ω₀
    rwa [paGraph_def, paNumVertices_def, hω₀, cumDeg_def] at this
  have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 st.2 := Finset.mem_Icc.mpr ⟨le_rfl, hinv.2.2.1⟩
  let d : ℕ := st.1.degree 1
  have hd_le2s : d ≤ 2 * s := by
    have := paGraph_degree_le_two_mul p hs 1 ω₀; rwa [paGraph_def, hω₀] at this
  have hrhs_int : ∫ ω in Ast, rhs ω ∂paMeasure =
      paMeasure.real Ast * ((1 - θ * cp p * ((d : ℝ) /
        ((d : ℝ) + (K : ℝ) + 2 + 2 * θ)) / (s : ℝ)) * invMoment K θ d) := by
    have hcongr : Set.EqOn rhs (fun _ ↦
        (1 - θ * cp p * ((d : ℝ) / ((d : ℝ) + (K : ℝ) + 2 + 2 * θ)) / (s : ℝ)) *
          invMoment K θ d) Ast := fun ω hω ↦ by dsimp only [rhs, d]; rw [paGraph_def, hω]
    rw [setIntegral_congr_fun (hle_s _ hAst_meas) hcongr, setIntegral_const, smul_eq_mul]
  let E₀ : Set ℝ := {x | x ≤ p}
  let E₁ : Set ℝ := {x | pickByDegree st.1 st.2 s x = 1}
  have hE₀m : MeasurableSet E₀ := measurableSet_Iic
  have hE₁m : MeasurableSet E₁ := measurableSet_pickByDegree_eq st.1 st.2 s 1
  let Δ₁ : ℝ := invMoment K θ (d + 1) - invMoment K θ d
  let Δ₂ : ℝ := invMoment K θ (d + 2) - invMoment K θ d
  have hlhs_decomp : ∀ ω ∈ Ast, lhs ω = invMoment K θ d +
      Δ₁ * (stepInd s E₀ E₁ Set.univ ω + stepInd s E₀ᶜ E₁ E₁ᶜ ω + stepInd s E₀ᶜ E₁ᶜ E₁ ω) +
      Δ₂ * stepInd s E₀ᶜ E₁ E₁ ω := by
    intro ω hω
    have hdeg := paGraph_degree_succ p hs 1 ω
    rw [paGraph_def, paNumVertices_def, hω] at hdeg
    have h1_ne_succ : (1 : ℕ) ≠ st.2 + 1 := by omega
    dsimp only [lhs, Δ₁, Δ₂, d, stepInd]
    rw [hdeg]
    by_cases hc : ω (s, 0) ≤ p <;>
      by_cases h1 : pickByDegree st.1 st.2 s (ω (s, 1)) = 1 <;>
      by_cases h2 : pickByDegree st.1 st.2 s (ω (s, 2)) = 1
    all_goals
      have h0m : (ω ∈ {ω' : PAOmega | ω' (s, 0) ∈ E₀}) ↔ ω (s, 0) ≤ p := Iff.rfl
      have h0cm : (ω ∈ {ω' : PAOmega | ω' (s, 0) ∈ E₀ᶜ}) ↔ ¬ ω (s, 0) ≤ p := Iff.rfl
      have h1m : (ω ∈ {ω' : PAOmega | ω' (s, 1) ∈ E₁}) ↔
          pickByDegree st.1 st.2 s (ω (s, 1)) = 1 := Iff.rfl
      have h1cm : (ω ∈ {ω' : PAOmega | ω' (s, 1) ∈ E₁ᶜ}) ↔
          pickByDegree st.1 st.2 s (ω (s, 1)) ≠ 1 := Iff.rfl
      have h2m : (ω ∈ {ω' : PAOmega | ω' (s, 2) ∈ E₁}) ↔
          pickByDegree st.1 st.2 s (ω (s, 2)) = 1 := Iff.rfl
      have h2cm : (ω ∈ {ω' : PAOmega | ω' (s, 2) ∈ E₁ᶜ}) ↔
          pickByDegree st.1 st.2 s (ω (s, 2)) ≠ 1 := Iff.rfl
      have h1_eq : (1 = pickByDegree st.1 st.2 s (ω (s, 1))) ↔
          pickByDegree st.1 st.2 s (ω (s, 1)) = 1 := eq_comm
      have h2_eq : (1 = pickByDegree st.1 st.2 s (ω (s, 2))) ↔
          pickByDegree st.1 st.2 s (ω (s, 2)) = 1 := eq_comm
      simp only [hc, h1, h2, h1_ne_succ, h1_eq, h2_eq, ↓reduceIte, zero_add,
        Set.indicator_of_mem, Set.indicator_of_notMem, Set.mem_univ, Set.ofPred_true,
        mul_one, h0m, h0cm, h1m, h1cm, h2m, h2cm,
        not_false_eq_true, not_true_eq_false, ne_eq]
      ring
  let q : ℝ := (d : ℝ) / (2 * (s : ℝ))
  have hE₀_val : unitUniform.real E₀ = p := unitUniform_le_p hp0 hp1
  have hE₀c_val : unitUniform.real E₀ᶜ = 1 - p := unitUniform_gt_p hp0 hp1
  have hE₁_val : unitUniform.real E₁ = q := unitUniform_pickByDegree hs hsum_st h1_mem
  have hE₁c_val : unitUniform.real E₁ᶜ = 1 - q := by
    have hsum := measureReal_add_measureReal_compl (μ := unitUniform) hE₁m
    rw [probReal_univ] at hsum; linarith
  have hi_01 := integrable_step_ind s hE₀m hE₁m MeasurableSet.univ
  have hi_c1c := integrable_step_ind s hE₀m.compl hE₁m hE₁m.compl
  have hi_cc1 := integrable_step_ind s hE₀m.compl hE₁m.compl hE₁m
  have hi_c11 := integrable_step_ind s hE₀m.compl hE₁m hE₁m
  have hv_01 : ∫ ω in Ast, stepInd s E₀ E₁ Set.univ ω ∂paMeasure = paMeasure.real Ast * p * q := by
    rw [setIntegral_step_ind s hAst_meas hE₀m hE₁m MeasurableSet.univ, probReal_univ, mul_one,
      hE₀_val, hE₁_val]
  have hv_c1c : ∫ ω in Ast, stepInd s E₀ᶜ E₁ E₁ᶜ ω ∂paMeasure =
      paMeasure.real Ast * (1 - p) * q * (1 - q) := by
    rw [setIntegral_step_ind s hAst_meas hE₀m.compl hE₁m hE₁m.compl, hE₀c_val, hE₁_val, hE₁c_val]
  have hv_cc1 : ∫ ω in Ast, stepInd s E₀ᶜ E₁ᶜ E₁ ω ∂paMeasure =
      paMeasure.real Ast * (1 - p) * (1 - q) * q := by
    rw [setIntegral_step_ind s hAst_meas hE₀m.compl hE₁m.compl hE₁m, hE₀c_val, hE₁c_val, hE₁_val]
  have hv_c11 : ∫ ω in Ast, stepInd s E₀ᶜ E₁ E₁ ω ∂paMeasure =
      paMeasure.real Ast * (1 - p) * q * q := by
    rw [setIntegral_step_ind s hAst_meas hE₀m.compl hE₁m hE₁m, hE₀c_val, hE₁_val]
  rw [setIntegral_congr_fun (hle_s _ hAst_meas) hlhs_decomp, hrhs_int]
  have hint_t1 : Integrable (fun _ : PAOmega ↦ invMoment K θ d) paMeasure := integrable_const _
  have hi_sum12 : Integrable (fun ω : PAOmega ↦
      stepInd s E₀ E₁ Set.univ ω + stepInd s E₀ᶜ E₁ E₁ᶜ ω) paMeasure := hi_01.add hi_c1c
  have hi_sum123 : Integrable (fun ω : PAOmega ↦
      stepInd s E₀ E₁ Set.univ ω + stepInd s E₀ᶜ E₁ E₁ᶜ ω + stepInd s E₀ᶜ E₁ᶜ E₁ ω) paMeasure :=
    hi_sum12.add hi_cc1
  have hint_t2 : Integrable (fun ω : PAOmega ↦
      Δ₁ * (stepInd s E₀ E₁ Set.univ ω + stepInd s E₀ᶜ E₁ E₁ᶜ ω + stepInd s E₀ᶜ E₁ᶜ E₁ ω))
      paMeasure := hi_sum123.const_mul Δ₁
  have hint_t3 : Integrable (fun ω : PAOmega ↦ Δ₂ * stepInd s E₀ᶜ E₁ E₁ ω) paMeasure :=
    hi_c11.const_mul Δ₂
  have hint_12 : Integrable (fun ω : PAOmega ↦
      invMoment K θ d +
        Δ₁ * (stepInd s E₀ E₁ Set.univ ω + stepInd s E₀ᶜ E₁ E₁ᶜ ω + stepInd s E₀ᶜ E₁ᶜ E₁ ω))
      paMeasure := hint_t1.add hint_t2
  rw [integral_add hint_12.integrableOn hint_t3.integrableOn,
    integral_add hint_t1.integrableOn hint_t2.integrableOn,
    setIntegral_const, smul_eq_mul, integral_const_mul, integral_const_mul,
    integral_add hi_sum12.integrableOn hi_cc1.integrableOn,
    integral_add hi_01.integrableOn hi_c1c.integrableOn,
    hv_01, hv_c1c, hv_cc1, hv_c11]
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := by dsimp [q]; rw [div_le_one (by positivity)]; exact_mod_cast hd_le2s
  have hp1_coeff : 0 ≤ p * q + 2 * (1 - p) * q * (1 - q) := by
    have : 0 ≤ 1 - p := by linarith
    have : 0 ≤ 1 - q := by linarith
    positivity
  have hp2_coeff : 0 ≤ (1 - p) * q ^ 2 := by nlinarith [sq_nonneg q]
  have hΔ₁ := invMoment_step_one hK hθ d
  have hΔ₂ := invMoment_step_two hK hθ d
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew : paMeasure.real Ast * invMoment K θ d +
      Δ₁ * (paMeasure.real Ast * p * q + paMeasure.real Ast * (1 - p) * q * (1 - q) +
        paMeasure.real Ast * (1 - p) * (1 - q) * q) +
      Δ₂ * (paMeasure.real Ast * (1 - p) * q * q) =
      paMeasure.real Ast * (invMoment K θ d +
        (p * q + 2 * (1 - p) * q * (1 - q)) * Δ₁ + ((1 - p) * q ^ 2) * Δ₂) := by ring
  rw [hrew]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  have hcomb : invMoment K θ d + (p * q + 2 * (1 - p) * q * (1 - q)) * Δ₁ +
      ((1 - p) * q ^ 2) * Δ₂ ≤
      invMoment K θ d +
        (p * q + 2 * (1 - p) * q * (1 - q)) *
          (-invMoment K θ d * θ / ((d : ℝ) + (K : ℝ) + 2 + 2 * θ)) +
        ((1 - p) * q ^ 2) *
          (-invMoment K θ d * (2 * θ) / ((d : ℝ) + (K : ℝ) + 2 + 2 * θ)) := by nlinarith
  refine hcomb.trans_eq ?_
  dsimp [q]; rw [cp_def]; field_simp [hs0]; ring

/-! ### Polynomial Tail for `d_s(1)` and Proof of `cor_lowerdeg` -/

/-- Crude polynomial upper bound on `𝔼[(d_s(1) + 1)⁻¹]` and `ℙ(d_s(1) < d₀)`. -/
private lemma degree_one_crude_tail {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ < 1 ∧ ∀ (d₀ s : ℕ), 1 ≤ s →
      paMeasure.real {ω | (paGraph p s ω).degree 1 < d₀} ≤
        ((d₀ : ℝ) + 1) * (s : ℝ) ^ (-δ₁) := by
  have hcp0 : 0 < cp p := cp_pos (by linarith)
  have hcp1 : cp p ≤ 1 := cp_le_one hp0
  let δ₁ : ℝ := (2 / 7) * cp p
  have hδ₁0 : 0 < δ₁ := by dsimp [δ₁]; positivity
  have hδ₁1 : δ₁ < 1 := by dsimp [δ₁]; linarith
  refine ⟨δ₁, hδ₁0, hδ₁1, fun d₀ s hs ↦ ?_⟩
  let u : ℕ → ℝ := fun r ↦ ∫ ω, invMoment 1 1 ((paGraph p r ω).degree 1) ∂paMeasure
  have hu_step : ∀ r : ℕ, 1 ≤ r → u (r + 1) ≤ (1 - δ₁ / (r : ℝ)) * u r := by
    intro r hr
    have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hle_s : paFiltration r ≤ MeasurableSpace.pi := paFiltration.le r
    have hfin1 : FinAdapted (paFiltration r) (fun ω ↦
        (1 - 1 * cp p * (((paGraph p r ω).degree 1 : ℝ) /
          (((paGraph p r ω).degree 1 : ℝ) + (1 : ℕ) + 2 + 2 * 1)) / (r : ℝ)) *
          invMoment 1 1 ((paGraph p r ω).degree 1)) := by
      simpa only [paGraph_def] using paState_comp_finAdapted p r (fun st ↦
        (1 - 1 * cp p * ((st.1.degree 1 : ℝ) /
          ((st.1.degree 1 : ℝ) + (1 : ℕ) + 2 + 2 * 1)) / (r : ℝ)) *
          invMoment 1 1 (st.1.degree 1))
    have hfin2 : FinAdapted (paFiltration r)
        (fun ω ↦ (1 - δ₁ / (r : ℝ)) * invMoment 1 1 ((paGraph p r ω).degree 1)) := by
      simpa only [paGraph_def] using paState_comp_finAdapted p r (fun st ↦
        (1 - δ₁ / (r : ℝ)) * invMoment 1 1 (st.1.degree 1))
    refine (invMoment_one_step hp0 hp1 le_rfl zero_lt_one hr).trans ?_
    rw [← integral_const_mul]
    refine integral_mono (FinAdapted.integrable_paMeasure hle_s hfin1)
      (FinAdapted.integrable_paMeasure hle_s hfin2) fun ω ↦ ?_
    have hd2 : (2 : ℝ) ≤ ((paGraph p r ω).degree 1 : ℝ) :=
      Nat.cast_le.mpr (paGraph_degree_one_ge_two p hr ω)
    have hfrac : (2 : ℝ) / 7 ≤ ((paGraph p r ω).degree 1 : ℝ) /
        (((paGraph p r ω).degree 1 : ℝ) + (1 : ℕ) + 2 + 2 * 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by push_cast; linarith)]; push_cast; linarith
    have hcoeff : 1 - 1 * cp p * (((paGraph p r ω).degree 1 : ℝ) /
        (((paGraph p r ω).degree 1 : ℝ) + (1 : ℕ) + 2 + 2 * 1)) / (r : ℝ) ≤
        1 - δ₁ / (r : ℝ) := by
      dsimp [δ₁]
      have h1 : (2 / 7) * cp p / (r : ℝ) ≤ 1 * cp p * (((paGraph p r ω).degree 1 : ℝ) /
          (((paGraph p r ω).degree 1 : ℝ) + (1 : ℕ) + 2 + 2 * 1)) / (r : ℝ) := by
        rw [div_le_div_iff_of_pos_right hr0]; nlinarith
      linarith
    exact mul_le_mul_of_nonneg_right hcoeff (invMoment_pos le_rfl 1 _).le
  have hu_le : ∀ r : ℕ, 1 ≤ r → u r ≤ (r : ℝ) ^ (-δ₁) := by
    intro r hr
    have hexp_bound : ∀ m : ℕ, 1 ≤ m →
        u m ≤ Real.exp (-δ₁ * ∑ i ∈ Finset.Ico 1 m, (1 : ℝ) / (i : ℝ)) := by
      intro m hm
      induction hm with
      | refl =>
        simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, Real.exp_zero]
        have hconst : (fun ω : PAOmega ↦ invMoment 1 1 ((paGraph p 1 ω).degree 1)) =
            fun _ ↦ invMoment 1 1 2 := by
          ext ω
          rw [paGraph_one, Graph.degree_bouquet 1 (Set.finite_singleton 1), Set.ncard_singleton]
        dsimp [u]
        rw [hconst, integral_const, probReal_univ, one_smul]
        exact invMoment_le_one le_rfl zero_le_one 2
      | @step k hk ih =>
        have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        have h1_le_exp : 1 - δ₁ / (k : ℝ) ≤ Real.exp (-δ₁ / (k : ℝ)) := by
          have h1 := Real.add_one_le_exp (-δ₁ / (k : ℝ)); rw [neg_div] at h1 ⊢; linarith
        have h1_nonneg : 0 ≤ 1 - δ₁ / (k : ℝ) := by
          have : δ₁ / (k : ℝ) ≤ 1 := by
            rw [div_le_one hk0]; have : 1 ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; linarith
          linarith
        rw [Finset.sum_Ico_succ_top hk, mul_add, Real.exp_add]
        calc u (k + 1) ≤ (1 - δ₁ / (k : ℝ)) * u k := hu_step k hk
          _ ≤ Real.exp (-δ₁ / (k : ℝ)) *
                Real.exp (-δ₁ * ∑ i ∈ Finset.Ico 1 k, (1 : ℝ) / (i : ℝ)) :=
              mul_le_mul h1_le_exp ih
                (integral_nonneg fun ω ↦ (invMoment_pos le_rfl 1 _).le) (Real.exp_pos _).le
          _ = Real.exp (-δ₁ * ∑ i ∈ Finset.Ico 1 k, (1 : ℝ) / (i : ℝ)) *
                Real.exp (-δ₁ * (1 / (k : ℝ))) := by rw [mul_comm]; ring_nf
    refine (hexp_bound r hr).trans ?_
    rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hr), mul_comm (Real.log (r : ℝ)) (-δ₁)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (log_le_harmonic_ico hr) (by linarith))
  have hdeg_fin : FinAdapted (paFiltration s) (fun ω ↦ (paGraph p s ω).degree 1) := by
    simpa only [paGraph_def] using paState_comp_finAdapted p s (fun st ↦ st.1.degree 1)
  have hobs_fin : FinAdapted (paFiltration s)
      (fun ω ↦ invMoment 1 1 ((paGraph p s ω).degree 1)) := by
    simpa only [paGraph_def] using
      paState_comp_finAdapted p s (fun st ↦ invMoment 1 1 (st.1.degree 1))
  have hmarkov := markov_real_le
    (paFiltration.le s _ (finAdapted_measurableSet_lt_nat hdeg_fin d₀))
    (FinAdapted.integrable_paMeasure (paFiltration.le s) hobs_fin)
    (fun ω ↦ (invMoment_pos le_rfl 1 _).le)
    (by positivity : (0 : ℝ) < ((d₀ : ℝ) + 1)⁻¹)
    (fun ω hω ↦ by
      have h1 := invMoment_anti (K := 1) le_rfl zero_le_one (Nat.le_of_lt hω)
      simp only [invMoment, Nat.cast_one] at h1 ⊢
      rwa [Real.rpow_neg_one] at h1)
  rw [inv_inv] at hmarkov
  exact hmarkov.trans (mul_le_mul_of_nonneg_left (hu_le s hs) (by positivity))

/-- Two-term polynomial comparison solving `v_{s+1} ≤ (1 - α / s) * v_s + B * s ^ (-1 - δ₁)`
when `0 ≤ v s ≤ 1` for all `s ≥ 1`. -/
private lemma rec_poly_two_term {α δ₁ B : ℝ} (hα0 : 0 < α) (hα_lt : α < δ₁) (hδ₁1 : δ₁ < 1)
    (hB0 : 0 < B) {v : ℕ → ℝ} (hv_le1 : ∀ s : ℕ, 1 ≤ s → v s ≤ 1)
    (hv_step : ∀ s : ℕ, 1 ≤ s → v (s + 1) ≤ (1 - α / (s : ℝ)) * v s + B * (s : ℝ) ^ (-1 - δ₁)) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℕ, 1 ≤ s → v s ≤ M * (s : ℝ) ^ (-α) := by
  let β : ℝ := (α + δ₁) / 2
  let γ : ℝ := (α + β) / 2
  have hα_lt_γ : α < γ := by dsimp [γ, β]; linarith
  have hγ_lt_β : γ < β := by dsimp [γ, β]; linarith
  have hβ_lt_δ₁ : β < δ₁ := by dsimp [β]; linarith
  have hγ0 : 0 < γ := by linarith
  have hβ0 : 0 < β := by linarith
  have hβ1 : β < 1 := by linarith
  let k₀ : ℕ := max 1 (Nat.ceil (2 * β / (β - γ)))
  have hk₀_pos : 1 ≤ k₀ := le_max_left _ _
  have hk₀_cast_pos : (0 : ℝ) < k₀ := Nat.cast_pos.mpr hk₀_pos
  have hk₀_ge1 : 1 ≤ (k₀ : ℝ) := Nat.one_le_cast.mpr hk₀_pos
  have hk₀_ceil : 2 * β / (β - γ) ≤ (k₀ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  let M₂ : ℝ := B / (γ - α)
  let M₁ : ℝ := M₂ + (k₀ : ℝ) ^ α
  have hM₂0 : 0 < M₂ := div_pos hB0 (by linarith)
  have hM₁0 : 0 < M₁ := by dsimp [M₁]; positivity
  refine ⟨M₁, hM₁0, fun s hs ↦ ?_⟩
  have htwo : ∀ r : ℕ, 1 ≤ r → v r ≤ M₁ * (r : ℝ) ^ (-α) - M₂ * (r : ℝ) ^ (-β) := by
    intro r hr
    induction hr with
    | refl =>
      simp only [Nat.cast_one, Real.one_rpow, mul_one]
      have hk₀_pow : 1 ≤ (k₀ : ℝ) ^ α := Real.one_le_rpow hk₀_ge1 hα0.le
      have hv1 := hv_le1 1 le_rfl; dsimp [M₁]; linarith
    | @step k hk ih =>
      have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hk_ge1 : 1 ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      have hk10 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      by_cases hk_small : k + 1 ≤ k₀
      · have hvk1 : v (k + 1) ≤ 1 := hv_le1 (k + 1) (by omega)
        have hk1_le_k₀ : ((k + 1 : ℕ) : ℝ) ≤ (k₀ : ℝ) := Nat.cast_le.mpr hk_small
        have hpow_α : (k₀ : ℝ) ^ (-α) ≤ ((k + 1 : ℕ) : ℝ) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hk1_le_k₀ (by linarith)
        have hpow_β : ((k + 1 : ℕ) : ℝ) ^ (-β) ≤ ((k + 1 : ℕ) : ℝ) ^ (-α) :=
          Real.rpow_le_rpow_of_exponent_le (by push_cast; linarith) (by linarith)
        have h1_le_diff : 1 ≤ (k₀ : ℝ) ^ α * ((k + 1 : ℕ) : ℝ) ^ (-α) := by
          calc (1 : ℝ) = (k₀ : ℝ) ^ α * (k₀ : ℝ) ^ (-α) := by
                rw [← Real.rpow_add hk₀_cast_pos, add_neg_cancel, Real.rpow_zero]
            _ ≤ _ := mul_le_mul_of_nonneg_left hpow_α (by positivity)
        have hm2_diff := mul_le_mul_of_nonneg_left hpow_β hM₂0.le
        dsimp [M₁]
        have hdist : (M₂ + (k₀ : ℝ) ^ α) * ((k + 1 : ℕ) : ℝ) ^ (-α) =
            M₂ * ((k + 1 : ℕ) : ℝ) ^ (-α) + (k₀ : ℝ) ^ α * ((k + 1 : ℕ) : ℝ) ^ (-α) := by ring
        linarith
      · have hk_ge_k₀' : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
        have h1α_nonneg : 0 ≤ 1 - α / (k : ℝ) := by
          have : α / (k : ℝ) ≤ 1 := by rw [div_le_one hk0]; linarith
          linarith
        have hstep1 := hv_step k hk
        have hih_mul := mul_le_mul_of_nonneg_left ih h1α_nonneg
        have hbern_α : (1 - α / (k : ℝ)) * (k : ℝ) ^ (-α) ≤ ((k : ℝ) + 1) ^ (-α) := by
          have hb := one_sub_mul_le_one_add_rpow_neg (div_nonneg zero_le_one hk0.le) hα0.le
          rw [show 1 + 1 / (k : ℝ) = ((k : ℝ) + 1) / (k : ℝ) by field_simp,
            Real.div_rpow hk10.le hk0.le, le_div_iff₀ (Real.rpow_pos_of_pos hk0 (-α))] at hb
          rwa [show α * (1 / (k : ℝ)) = α / (k : ℝ) by ring] at hb
        have hupper_β : ((k : ℝ) + 1) ^ (-β) ≤ (1 - γ / (k : ℝ)) * (k : ℝ) ^ (-β) := by
          have hinv_le1 : (1 : ℝ) / (k : ℝ) ≤ 1 := by rw [div_le_one hk0]; exact hk_ge1
          have hq := one_add_rpow_neg_le (div_nonneg zero_le_one hk0.le) hinv_le1 hβ0 hβ1
          rw [show 1 + 1 / (k : ℝ) = ((k : ℝ) + 1) / (k : ℝ) by field_simp,
            Real.div_rpow hk10.le hk0.le, div_le_iff₀ (Real.rpow_pos_of_pos hk0 (-β))] at hq
          have h2β : 2 * β ≤ (k : ℝ) * (β - γ) :=
            (div_le_iff₀ (by linarith : 0 < β - γ)).mp (hk₀_ceil.trans hk_ge_k₀')
          have hquad : 2 * β * ((1 : ℝ) / (k : ℝ)) ^ 2 ≤ (β - γ) / (k : ℝ) := by
            rw [show 2 * β * ((1 : ℝ) / (k : ℝ)) ^ 2 = (2 * β) / ((k : ℝ) ^ 2) by ring,
              div_le_div_iff₀ (by positivity) hk0]
            nlinarith
          have hcoeff_β : 1 - β * (1 / (k : ℝ)) + 2 * β * (1 / (k : ℝ)) ^ 2 ≤ 1 - γ / (k : ℝ) := by
            rw [mul_one_div]; rw [sub_div] at hquad; linarith
          exact hq.trans (mul_le_mul_of_nonneg_right hcoeff_β (Real.rpow_pos_of_pos hk0 (-β)).le)
        have hk_rpow : (k : ℝ) ^ (-1 - β) = (k : ℝ)⁻¹ * (k : ℝ) ^ (-β) := by
          rw [sub_eq_add_neg, Real.rpow_add hk0, Real.rpow_neg_one]
        have hlin : (1 - α / (k : ℝ)) * (M₁ * (k : ℝ) ^ (-α) - M₂ * (k : ℝ) ^ (-β)) =
            M₁ * ((1 - α / (k : ℝ)) * (k : ℝ) ^ (-α)) -
            M₂ * ((1 - γ / (k : ℝ)) * (k : ℝ) ^ (-β)) -
            M₂ * (γ - α) * (k : ℝ) ^ (-1 - β) := by rw [hk_rpow]; ring
        have hrpow_comp : (k : ℝ) ^ (-1 - δ₁) ≤ (k : ℝ) ^ (-1 - β) :=
          Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith)
        have hM2_eq : M₂ * (γ - α) = B := div_mul_cancel₀ B (by linarith)
        have hm1_step := mul_le_mul_of_nonneg_left hbern_α hM₁0.le
        have hm2_step := mul_le_mul_of_nonneg_left hupper_β hM₂0.le
        have hB_step := mul_le_mul_of_nonneg_left hrpow_comp hB0.le
        push_cast
        calc v (k + 1)
            ≤ (1 - α / (k : ℝ)) * (M₁ * (k : ℝ) ^ (-α) - M₂ * (k : ℝ) ^ (-β)) +
                B * (k : ℝ) ^ (-1 - δ₁) := by linarith
          _ = M₁ * ((1 - α / (k : ℝ)) * (k : ℝ) ^ (-α)) -
                M₂ * ((1 - γ / (k : ℝ)) * (k : ℝ) ^ (-β)) -
                B * (k : ℝ) ^ (-1 - β) + B * (k : ℝ) ^ (-1 - δ₁) := by rw [hlin, hM2_eq]
          _ ≤ M₁ * ((k : ℝ) + 1) ^ (-α) - M₂ * ((k : ℝ) + 1) ^ (-β) -
                B * (k : ℝ) ^ (-1 - β) + B * (k : ℝ) ^ (-1 - β) :=
              add_le_add (sub_le_sub (sub_le_sub hm1_step hm2_step) (le_refl _)) hB_step
          _ = M₁ * ((k : ℝ) + 1) ^ (-α) - M₂ * ((k : ℝ) + 1) ^ (-β) := by ring
  have hpos2 : 0 ≤ M₂ * (s : ℝ) ^ (-β) := by positivity
  linarith [htwo s hs]

/-- Fixed-vertex version of `cor_lowerdeg` for vertex `1`. -/
private lemma cor_lowerdeg_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ C₂ δ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < δ ∧
      ∀ t : ℕ, 1 ≤ t →
        1 - C₂ * (t : ℝ) ^ (-δ) ≤
          paMeasure.real {ω |
            C₁ * (t : ℝ) ^ (cp p * (1 - ε)) ≤ ((paGraph p t ω).degree 1 : ℝ)} := by
  have hcp0 : 0 < cp p := cp_pos (by linarith)
  let ε' : ℝ := min ε (1 / 2)
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ 1 / 2 := min_le_right ε (1 / 2)
  obtain ⟨δ₁, hδ₁0, hδ₁1, hcrude⟩ := degree_one_crude_tail hp0 hp1
  let θ : ℝ := min (ε' / 4) (δ₁ / (2 * cp p))
  have hθ0 : 0 < θ := lt_min (by positivity) (by positivity)
  have hθ1 : θ ≤ 1 := (min_le_left _ _).trans (by linarith)
  have hθcp : θ * cp p ≤ δ₁ / 2 := by
    calc θ * cp p ≤ (δ₁ / (2 * cp p)) * cp p :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hcp0.le
      _ = δ₁ / 2 := by field_simp [hcp0.ne']
  let d₀ : ℕ := Nat.ceil (20 / ε')
  have hd₀_ge : 20 / ε' ≤ (d₀ : ℝ) := Nat.le_ceil (20 / ε')
  have hd₀_ratio : 1 - ε' / 4 ≤ (d₀ : ℝ) / ((d₀ : ℝ) + 5) := by
    rw [le_div_iff₀ (by linarith)]
    have h1 : 20 ≤ (d₀ : ℝ) * ε' := (div_le_iff₀ hε'0).mp hd₀_ge
    nlinarith
  let α : ℝ := θ * cp p * (1 - ε' / 4)
  have hα0 : 0 < α := by dsimp [α]; exact mul_pos (mul_pos hθ0 hcp0) (by linarith)
  have hα_lt_δ₁ : α < δ₁ := by dsimp [α]; nlinarith [mul_pos hθ0 hcp0]
  let B : ℝ := α * ((d₀ : ℝ) + 1)
  have hB0 : 0 < B := by dsimp [B]; positivity
  let v : ℕ → ℝ := fun r ↦ ∫ ω, invMoment 1 θ ((paGraph p r ω).degree 1) ∂paMeasure
  have hv_le1 : ∀ r : ℕ, 1 ≤ r → v r ≤ 1 := by
    intro r _
    have hobs_r : FinAdapted (paFiltration r)
        (fun ω ↦ invMoment 1 θ ((paGraph p r ω).degree 1)) := by
      simpa only [paGraph_def] using
        paState_comp_finAdapted p r (fun st ↦ invMoment 1 θ (st.1.degree 1))
    calc v r ≤ ∫ _ : PAOmega, (1 : ℝ) ∂paMeasure :=
          integral_mono (FinAdapted.integrable_paMeasure (paFiltration.le r) hobs_r)
            (integrable_const _) (fun ω ↦ invMoment_le_one le_rfl hθ0.le _)
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  have hv_step : ∀ s : ℕ, 1 ≤ s →
      v (s + 1) ≤ (1 - α / (s : ℝ)) * v s + B * (s : ℝ) ^ (-1 - δ₁) := by
    intro s hs
    have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    have hle_s : paFiltration s ≤ MeasurableSpace.pi := paFiltration.le s
    let E_low : Set PAOmega := {ω | (paGraph p s ω).degree 1 < d₀}
    have hdeg_nat : FinAdapted (paFiltration s) (fun ω ↦ (paGraph p s ω).degree 1) := by
      simpa only [paGraph_def] using paState_comp_finAdapted p s (fun st ↦ st.1.degree 1)
    have hE_low_meas : MeasurableSet E_low :=
      hle_s _ (finAdapted_measurableSet_lt_nat hdeg_nat d₀)
    have hfin1 : FinAdapted (paFiltration s) (fun ω ↦
        (1 - θ * cp p * (((paGraph p s ω).degree 1 : ℝ) /
          (((paGraph p s ω).degree 1 : ℝ) + (1 : ℕ) + 2 + 2 * θ)) / (s : ℝ)) *
          invMoment 1 θ ((paGraph p s ω).degree 1)) := by
      simpa only [paGraph_def] using paState_comp_finAdapted p s (fun st ↦
        (1 - θ * cp p * ((st.1.degree 1 : ℝ) /
          ((st.1.degree 1 : ℝ) + (1 : ℕ) + 2 + 2 * θ)) / (s : ℝ)) *
          invMoment 1 θ (st.1.degree 1))
    have hfin2 : FinAdapted (paFiltration s)
        (fun ω ↦ invMoment 1 θ ((paGraph p s ω).degree 1)) := by
      simpa only [paGraph_def] using
        paState_comp_finAdapted p s (fun st ↦ invMoment 1 θ (st.1.degree 1))
    have hint1 := FinAdapted.integrable_paMeasure hle_s hfin1
    have hint2 := FinAdapted.integrable_paMeasure hle_s hfin2
    have hint_ind : Integrable (fun ω : PAOmega ↦
        (α / (s : ℝ)) * (E_low.indicator (fun _ ↦ (1 : ℝ)) ω)) paMeasure :=
      ((integrable_const (1 : ℝ)).indicator hE_low_meas).const_mul (α / (s : ℝ))
    have hpw : ∀ ω : PAOmega,
        (1 - θ * cp p * (((paGraph p s ω).degree 1 : ℝ) /
          (((paGraph p s ω).degree 1 : ℝ) + (1 : ℕ) + 2 + 2 * θ)) / (s : ℝ)) *
          invMoment 1 θ ((paGraph p s ω).degree 1) ≤
        (1 - α / (s : ℝ)) * invMoment 1 θ ((paGraph p s ω).degree 1) +
          (α / (s : ℝ)) * (E_low.indicator (fun _ ↦ (1 : ℝ)) ω) := by
      intro ω
      have hpos := invMoment_pos (K := 1) le_rfl θ ((paGraph p s ω).degree 1)
      have hle1 := invMoment_le_one (K := 1) le_rfl hθ0.le ((paGraph p s ω).degree 1)
      by_cases hlow : ω ∈ E_low
      · rw [Set.indicator_of_mem hlow, mul_one]
        have hsub : 0 ≤ (θ * cp p * (((paGraph p s ω).degree 1 : ℝ) /
            (((paGraph p s ω).degree 1 : ℝ) + (1 : ℕ) + 2 + 2 * θ)) / (s : ℝ)) *
            invMoment 1 θ ((paGraph p s ω).degree 1) :=
          mul_nonneg (by push_cast; positivity) hpos.le
        have hα_mul : (α / (s : ℝ)) * invMoment 1 θ ((paGraph p s ω).degree 1) ≤ α / (s : ℝ) :=
          mul_le_of_le_one_right (div_nonneg hα0.le hs0.le) hle1
        linarith
      · rw [Set.indicator_of_notMem hlow, mul_zero, add_zero]
        have hd_ge : (d₀ : ℝ) ≤ ((paGraph p s ω).degree 1 : ℝ) :=
          Nat.cast_le.mpr (Nat.not_lt.mp hlow)
        have hfrac : 1 - ε' / 4 ≤ ((paGraph p s ω).degree 1 : ℝ) /
            (((paGraph p s ω).degree 1 : ℝ) + (1 : ℕ) + 2 + 2 * θ) := by
          refine hd₀_ratio.trans ?_
          rw [div_le_div_iff₀ (by linarith) (by push_cast; linarith)]
          push_cast; nlinarith [hθ0.le, show (0 : ℝ) ≤ (d₀ : ℝ) by positivity]
        have hcoeff : 1 - θ * cp p * (((paGraph p s ω).degree 1 : ℝ) /
            (((paGraph p s ω).degree 1 : ℝ) + (1 : ℕ) + 2 + 2 * θ)) / (s : ℝ) ≤
            1 - α / (s : ℝ) := by
          dsimp [α]
          have h1 : θ * cp p * (1 - ε' / 4) / (s : ℝ) ≤
              θ * cp p * (((paGraph p s ω).degree 1 : ℝ) /
                (((paGraph p s ω).degree 1 : ℝ) + (1 : ℕ) + 2 + 2 * θ)) / (s : ℝ) := by
            rw [div_le_div_iff_of_pos_right hs0]; nlinarith [mul_pos hθ0 hcp0]
          linarith
        exact mul_le_mul_of_nonneg_right hcoeff hpos.le
    calc v (s + 1)
        ≤ ∫ ω, (1 - θ * cp p * (((paGraph p s ω).degree 1 : ℝ) /
            (((paGraph p s ω).degree 1 : ℝ) + (1 : ℕ) + 2 + 2 * θ)) / (s : ℝ)) *
            invMoment 1 θ ((paGraph p s ω).degree 1) ∂paMeasure :=
          invMoment_one_step hp0 hp1 le_rfl hθ0 hs
      _ ≤ ∫ ω, ((1 - α / (s : ℝ)) * invMoment 1 θ ((paGraph p s ω).degree 1) +
            (α / (s : ℝ)) * (E_low.indicator (fun _ ↦ (1 : ℝ)) ω)) ∂paMeasure :=
          integral_mono hint1 ((hint2.const_mul _).add hint_ind) hpw
      _ = (1 - α / (s : ℝ)) * v s + (α / (s : ℝ)) * paMeasure.real E_low := by
          rw [integral_add (hint2.const_mul _) hint_ind,
            integral_const_mul, integral_const_mul, integral_indicator hE_low_meas,
            setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ (1 - α / (s : ℝ)) * v s + B * (s : ℝ) ^ (-1 - δ₁) := by
          have hcr := hcrude d₀ s hs
          have hB_eq : (α / (s : ℝ)) * (((d₀ : ℝ) + 1) * (s : ℝ) ^ (-δ₁)) =
              B * (s : ℝ) ^ (-1 - δ₁) := by
            dsimp [B]
            have hspow : (s : ℝ) ^ (-1 - δ₁) = (s : ℝ)⁻¹ * (s : ℝ) ^ (-δ₁) := by
              rw [sub_eq_add_neg, Real.rpow_add hs0, Real.rpow_neg_one]
            rw [hspow, div_eq_mul_inv]; ring
          nlinarith [div_nonneg hα0.le hs0.le]
  obtain ⟨M, hM0, hv_le⟩ := rec_poly_two_term hα0 hα_lt_δ₁ hδ₁1 hB0 hv_le1 hv_step
  let δ : ℝ := θ * cp p * (3 * ε' / 4)
  let C₂ : ℝ := ((3 : ℝ) / 2) ^ θ * M
  refine ⟨1 / 2, C₂, δ, by norm_num, by dsimp [C₂]; positivity, by dsimp [δ]; positivity,
    fun t ht ↦ ?_⟩
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have ht_ge1 : 1 ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  let E_good : Set PAOmega := {ω | (1 / 2) * (t : ℝ) ^ (cp p * (1 - ε)) ≤
    ((paGraph p t ω).degree 1 : ℝ)}
  let E_bad : Set PAOmega := {ω | ((paGraph p t ω).degree 1 : ℝ) <
    (1 / 2) * (t : ℝ) ^ (cp p * (1 - ε'))}
  have hdeg_real : FinAdapted (paFiltration t) (fun ω ↦ ((paGraph p t ω).degree 1 : ℝ)) := by
    simpa only [paGraph_def] using paState_comp_finAdapted p t (fun st ↦ (st.1.degree 1 : ℝ))
  have hdeg_meas : Measurable (fun ω ↦ ((paGraph p t ω).degree 1 : ℝ)) :=
    finAdapted_measurable_pi_real (paFiltration.le t) hdeg_real
  have hobs_fin : FinAdapted (paFiltration t)
      (fun ω ↦ invMoment 1 θ ((paGraph p t ω).degree 1)) := by
    simpa only [paGraph_def] using
      paState_comp_finAdapted p t (fun st ↦ invMoment 1 θ (st.1.degree 1))
  let thresh : ℝ := ((3 / 2) * (t : ℝ) ^ (cp p * (1 - ε'))) ^ (-θ)
  have hthresh_pos : 0 < thresh := Real.rpow_pos_of_pos (by positivity) (-θ)
  have hmarkov := markov_real_le (hdeg_meas measurableSet_Iio)
    (FinAdapted.integrable_paMeasure (paFiltration.le t) hobs_fin)
    (fun ω ↦ (invMoment_pos le_rfl θ _).le) hthresh_pos
    (fun ω hω ↦ by
      have hlt : ((paGraph p t ω).degree 1 : ℝ) < (1 / 2) * (t : ℝ) ^ (cp p * (1 - ε')) := hω
      have hpow_ge1 : 1 ≤ (t : ℝ) ^ (cp p * (1 - ε')) :=
        Real.one_le_rpow ht_ge1 (by nlinarith)
      have hsum_le : ((paGraph p t ω).degree 1 : ℝ) + (1 : ℕ) ≤
          (3 / 2) * (t : ℝ) ^ (cp p * (1 - ε')) := by push_cast; linarith
      dsimp [thresh, invMoment]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hsum_le (by linarith))
  have hbad_le : paMeasure.real E_bad ≤ C₂ * (t : ℝ) ^ (-δ) := by
    have hthresh_inv : thresh⁻¹ = ((3 : ℝ) / 2) ^ θ * (t : ℝ) ^ (θ * cp p * (1 - ε')) := by
      dsimp [thresh]
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg ht0.le _), mul_inv,
        ← Real.rpow_neg (by norm_num), neg_neg,
        ← Real.rpow_neg (Real.rpow_nonneg ht0.le _), neg_neg, ← Real.rpow_mul ht0.le]
      ring_nf
    calc paMeasure.real E_bad
        ≤ thresh⁻¹ * v t := hmarkov
      _ ≤ thresh⁻¹ * (M * (t : ℝ) ^ (-α)) :=
          mul_le_mul_of_nonneg_left (hv_le t ht) (inv_nonneg.mpr hthresh_pos.le)
      _ = C₂ * ((t : ℝ) ^ (θ * cp p * (1 - ε')) * (t : ℝ) ^ (-α)) := by
          rw [hthresh_inv]; dsimp [C₂]; ring
      _ = C₂ * (t : ℝ) ^ (-δ) := by
          rw [← Real.rpow_add ht0]; congr 2; dsimp [α, δ]; ring
  have hcompl_sub : E_goodᶜ ⊆ E_bad := by
    intro ω hω
    simp only [E_good, E_bad, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    have hexp_le : cp p * (1 - ε) ≤ cp p * (1 - ε') := by nlinarith [min_le_left ε (1 / 2)]
    have hrpow_le := Real.rpow_le_rpow_of_exponent_le ht_ge1 hexp_le
    nlinarith
  have hsum_good := measureReal_add_measureReal_compl (μ := paMeasure)
    (hdeg_meas (measurableSet_Ici (a := (1 / 2) * (t : ℝ) ^ (cp p * (1 - ε)))))
  rw [probReal_univ] at hsum_good
  change paMeasure.real E_good + paMeasure.real E_goodᶜ = 1 at hsum_good
  have hcompl_le : paMeasure.real E_goodᶜ ≤ C₂ * (t : ℝ) ^ (-δ) :=
    (measureReal_mono hcompl_sub).trans hbad_le
  linarith

/-- Polynomial lower bound on the maximum vertex degree (`\label{cor:lowerdeg}`,
`clus_arxiv.tex:226`, following the 2017 degree lower bound of Alves–Ribeiro–Sanchis):
for `0 ≤ p ≤ 1` and `ε > 0`, with high probability at least `1 - C₂ t^{-δ}` there exists a
vertex `j ∈ V(G_t)` of degree at least `C₁ t^{c_p (1 - ε)}`. -/
theorem cor_lowerdeg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ C₂ δ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < δ ∧
      ∀ t : ℕ, 1 ≤ t →
        1 - C₂ * (t : ℝ) ^ (-δ) ≤
          paMeasure.real {ω | ∃ j ∈ V(paGraph p t ω),
            C₁ * (t : ℝ) ^ (cp p * (1 - ε)) ≤ ((paGraph p t ω).degree j : ℝ)} := by
  obtain ⟨C₁, C₂, δ, hC₁, hC₂, hδ, hbound⟩ := cor_lowerdeg_one hp0 hp1 hε
  refine ⟨C₁, C₂, δ, hC₁, hC₂, hδ, fun t ht ↦ (hbound t ht).trans (measureReal_mono fun ω hω ↦ ?_)⟩
  refine ⟨1, ?_, hω⟩
  rw [paGraph_vertexSet p ht ω]; exact Set.left_mem_Icc.mpr (paNumVertices_pos p ht ω)

/-! ### Distinct Neighbor Growth and Proof of `lemma_neigh` -/

/-- Adjacency in `paGraph p` is monotone in time for `1 ≤ s ≤ t`. -/
private lemma paGraph_adj_mono (p : ℝ) {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t)
    {u v : ℕ} {ω : PAOmega} (hadj : (paGraph p s ω).Adj u v) :
    (paGraph p t ω).Adj u v := by
  induction hst with
  | refl => exact hadj
  | @step m hm ih =>
    have hm1 : 1 ≤ m := hs.trans hm
    have hcond : V(paGraph p m ω) = Set.Icc 1 (paNumVertices p m ω) ∧
        E(paGraph p m ω) = Set.Icc 1 m ∧ 1 ≤ paNumVertices p m ω :=
      ⟨paGraph_vertexSet p hm1 ω, paGraph_edgeSet p hm1 ω, paNumVertices_pos p hm1 ω⟩
    obtain ⟨f, hf⟩ := ih
    refine ⟨f, ?_⟩
    rw [Nat.succ_eq_add_one, paGraph_def, paState_succ p hm1 ω, stepGraph_def, dite_eq_left hcond]
    dsimp only
    by_cases hc : ω (m, 0) ≤ p
    · simp only [hc, ↓reduceIte, addSingleEdge_isLink_iff]; exact Or.inr hf
    · simp only [hc, ↓reduceIte, addSingleEdge_isLink_iff]; exact Or.inr hf

/-- Distinct neighbor sets of vertex `1` are monotone in time for `1 ≤ s ≤ t`. -/
private lemma distinctNeighbors_paGraph_subset (p : ℝ) {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t)
    (ω : PAOmega) :
    distinctNeighbors (paGraph p s ω) 1 ⊆ distinctNeighbors (paGraph p t ω) 1 := fun _ hw ↦ by
  rw [mem_distinctNeighbors_iff] at hw ⊢; exact ⟨hw.1, paGraph_adj_mono p hs hst hw.2⟩

/-- `distinctNeighbors (paGraph p t ω) 1` is finite for `1 ≤ t`. -/
private lemma distinctNeighbors_paGraph_finite (p : ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : PAOmega) :
    (distinctNeighbors (paGraph p t ω) 1).Finite :=
  (paGraph_vertexSet_finite p ht ω).subset fun _ hw ↦
    (mem_distinctNeighbors_iff.mp hw).2.right_mem

/-- Indicator of a vertex-step at time `s` connecting the newly added vertex to vertex `1`. -/
private noncomputable def neighStepInd (p : ℝ) (s : ℕ) (ω : PAOmega) : ℝ :=
  if ω (s, 0) ≤ p ∧ pickByDegree (paGraph p s ω) (paNumVertices p s ω) s (ω (s, 1)) = 1 then
    1
  else 0

/-- At each step `s ≥ 1`, `numNeighbors (paGraph p (s + 1) ω) 1` increases by at least
`neighStepInd p s ω`. -/
private lemma numNeighbors_one_succ_ge (p : ℝ) {s : ℕ} (hs : 1 ≤ s) (ω : PAOmega) :
    (numNeighbors (paGraph p s ω) 1 : ℝ) + neighStepInd p s ω ≤
      (numNeighbors (paGraph p (s + 1) ω) 1 : ℝ) := by
  by_cases hstep : ω (s, 0) ≤ p ∧
      pickByDegree (paGraph p s ω) (paNumVertices p s ω) s (ω (s, 1)) = 1
  · dsimp only [neighStepInd]; rw [ite_eq_left hstep]
    suffices hnat : numNeighbors (paGraph p s ω) 1 + 1 ≤
        numNeighbors (paGraph p (s + 1) ω) 1 by exact_mod_cast hnat
    let n : ℕ := paNumVertices p s ω
    have hn_pos : 1 ≤ n := paNumVertices_pos p hs ω
    have hnotMem : n + 1 ∉ distinctNeighbors (paGraph p s ω) 1 := by
      intro hmem
      have hv := (mem_distinctNeighbors_iff.mp hmem).2.right_mem
      rw [paGraph_vertexSet p hs ω, Set.mem_Icc] at hv; dsimp [n] at hv; omega
    have hadj_new : (paGraph p (s + 1) ω).Adj 1 (n + 1) := by
      have hcond : V(paGraph p s ω) = Set.Icc 1 (paNumVertices p s ω) ∧
          E(paGraph p s ω) = Set.Icc 1 s ∧ 1 ≤ paNumVertices p s ω :=
        ⟨paGraph_vertexSet p hs ω, paGraph_edgeSet p hs ω, hn_pos⟩
      refine ⟨s + 1, ?_⟩
      rw [paGraph_def, paState_succ p hs ω, stepGraph_def, dite_eq_left hcond]
      dsimp only; rw [ite_eq_left hstep.1, addSingleEdge_isLink_iff]
      exact Or.inl ⟨rfl, Or.inr ⟨hstep.2.symm, rfl⟩⟩
    have hsub : insert (n + 1) (distinctNeighbors (paGraph p s ω) 1) ⊆
        distinctNeighbors (paGraph p (s + 1) ω) 1 := by
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw'
      · rw [mem_distinctNeighbors_iff]; exact ⟨by omega, hadj_new⟩
      · exact distinctNeighbors_paGraph_subset p hs (Nat.le_succ s) ω hw'
    rw [numNeighbors_def, numNeighbors_def,
      ← Set.ncard_insert_of_notMem hnotMem (distinctNeighbors_paGraph_finite p hs ω)]
    exact Set.ncard_le_ncard hsub (distinctNeighbors_paGraph_finite p (by omega : 1 ≤ s + 1) ω)
  · dsimp only [neighStepInd]; rw [ite_eq_right hstep, add_zero, numNeighbors_def, numNeighbors_def]
    exact_mod_cast Set.ncard_le_ncard (distinctNeighbors_paGraph_subset p hs (Nat.le_succ s) ω)
      (distinctNeighbors_paGraph_finite p (by omega : 1 ≤ s + 1) ω)

/-- Lower bound `∑ s ∈ Finset.Ico m t, neighStepInd p s ω ≤ numNeighbors (paGraph p t ω) 1`
for `1 ≤ m ≤ t`. -/
private lemma numNeighbors_one_ge_sum (p : ℝ) {m t : ℕ} (hm : 1 ≤ m) (hmt : m ≤ t) (ω : PAOmega) :
    ∑ s ∈ Finset.Ico m t, neighStepInd p s ω ≤ (numNeighbors (paGraph p t ω) 1 : ℝ) := by
  induction hmt with
  | refl => simp only [Finset.Ico_self, Finset.sum_empty]; exact Nat.cast_nonneg _
  | @step k hk ih =>
    rw [Finset.sum_Ico_succ_top hk]; linarith [numNeighbors_one_succ_ge p (hm.trans hk) ω]

/-- Exponential supermartingale `∏_{r=0}^{k-1} exp(-ζ_{m+r} + (1 - e^{-1}) q)` for vertex-step
arrivals to vertex `1`. -/
private noncomputable def expSupermart (p M : ℝ) (m t k : ℕ) (ω : PAOmega) : ℝ :=
  ∏ r ∈ Finset.range k,
    Real.exp (-neighStepInd p (m + r) ω + (1 - Real.exp (-1)) * (p * M / (2 * (t : ℝ))))

private lemma expSupermart_pos (p M : ℝ) (m t k : ℕ) (ω : PAOmega) :
    0 < expSupermart p M m t k ω :=
  Finset.prod_pos fun _ _ ↦ Real.exp_pos _

private lemma IsFinAdapted.comp {α β : Type*} {ℱ : MeasurableSpace PAOmega}
    {X : PAOmega → α} (hX : IsFinAdapted ℱ X) (f : α → β) :
    IsFinAdapted ℱ (fun ω ↦ f (X ω)) := by
  classical
  obtain ⟨S, hS, hmS⟩ := hX
  refine ⟨S.image f, fun ω ↦ Finset.mem_image_of_mem f (hS ω), fun y ↦ ?_⟩
  have heq : {ω | f (X ω) = y} = ⋃ a ∈ S.filter (fun a ↦ f a = y), {ω | X ω = a} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, exists_prop]
    exact ⟨fun h ↦ ⟨X ω, ⟨hS ω, h⟩, rfl⟩, fun ⟨_, ⟨_, h1⟩, h2⟩ ↦ h2 ▸ h1⟩
  rw [heq]; exact Finset.measurableSet_biUnion _ fun a _ ↦ hmS a

private lemma expSupermart_finAdapted (p M : ℝ) (m t k : ℕ) :
    IsFinAdapted (paFiltration (m + k)) (expSupermart p M m t k) := by
  classical
  induction k with
  | zero =>
    refine ⟨{1}, fun ω ↦ by simp [expSupermart], fun y ↦ ?_⟩
    by_cases hy : y = 1
    · subst hy
      have : {ω : PAOmega | expSupermart p M m t 0 ω = 1} = Set.univ := by ext; simp [expSupermart]
      rw [this]; exact @MeasurableSet.univ PAOmega (paFiltration (m + 0))
    · have : {ω : PAOmega | expSupermart p M m t 0 ω = y} = ∅ := by
        ext ω; simp [expSupermart, Ne.symm hy]
      rw [this]; exact @MeasurableSet.empty PAOmega (paFiltration (m + 0))
  | succ k ih =>
    let s : ℕ := m + k
    have hcoord0 := measurable_coord_paFiltration (by dsimp [s]; omega : s < m + (k + 1)) 0
    have hc_fin : IsFinAdapted (paFiltration (m + (k + 1)))
        (fun ω : PAOmega ↦ decide (ω (s, 0) ≤ p)) := by
      refine ⟨Finset.univ, fun _ ↦ Finset.mem_univ _, fun b ↦ ?_⟩
      cases b
      · have heq : {ω : PAOmega | decide (ω (s, 0) ≤ p) = false} =
            (fun ω : PAOmega ↦ ω (s, 0)) ⁻¹' Set.Ioi p := by ext ω; simp
        rw [heq]; exact hcoord0 measurableSet_Ioi
      · have heq : {ω : PAOmega | decide (ω (s, 0) ≤ p) = true} =
            (fun ω : PAOmega ↦ ω (s, 0)) ⁻¹' Set.Iic p := by ext ω; simp
        rw [heq]; exact hcoord0 measurableSet_Iic
    have hcoord1 := measurable_coord_paFiltration (by dsimp [s]; omega : s < m + (k + 1)) 1
    obtain ⟨S0, hS0, hmS0⟩ :=
      IsFinAdapted.mono (paFiltration.mono (by omega : m + k ≤ m + (k + 1)))
        (paState_isFinAdapted p s)
    let SU := S0.biUnion fun st ↦ Finset.Icc 1 (max 1 st.2)
    have hpick_fin : IsFinAdapted (paFiltration (m + (k + 1)))
        (fun ω : PAOmega ↦ pickByDegree (paGraph p s ω) (paNumVertices p s ω) s (ω (s, 1))) := by
      refine ⟨SU, fun ω ↦ ?_, fun u ↦ ?_⟩
      · refine Finset.mem_biUnion.mpr ⟨paState p s ω, hS0 ω, ?_⟩
        simp only [Finset.mem_Icc]; rw [paGraph_def, paNumVertices_def]
        rcases Nat.eq_zero_or_pos (paState p s ω).2 with hn0 | hn
        · simp [pickByDegree_def, hn0]
        · have hm := pickByDegree_mem (G := (paState p s ω).1) hn s (ω (s, 1))
          rw [Set.mem_Icc] at hm; exact ⟨hm.1, hm.2.trans (le_max_right _ _)⟩
      · have heq : {ω : PAOmega |
            pickByDegree (paGraph p s ω) (paNumVertices p s ω) s (ω (s, 1)) = u} =
            ⋃ st ∈ S0, {ω | paState p s ω = st} ∩
              {ω | pickByDegree st.1 st.2 s (ω (s, 1)) = u} := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
          exact ⟨fun h ↦ ⟨paState p s ω, hS0 ω, rfl, by rwa [← paGraph_def, ← paNumVertices_def]⟩,
            fun ⟨st, _, hst, h⟩ ↦ by rw [paGraph_def, paNumVertices_def, hst]; exact h⟩
        rw [heq]
        exact Finset.measurableSet_biUnion _ fun st _ ↦
          (hmS0 st).inter (hcoord1 (measurableSet_pickByDegree_eq st.1 st.2 s u))
    have ih_mono := IsFinAdapted.mono (paFiltration.mono (by omega : m + k ≤ m + (k + 1))) ih
    have hprod3 := IsFinAdapted.prod ih_mono (IsFinAdapted.prod hc_fin hpick_fin)
    let g : ℝ × Bool × ℕ → ℝ := fun ⟨y, b, u⟩ ↦
      y * Real.exp (-(if b = true ∧ u = 1 then (1 : ℝ) else 0) +
        (1 - Real.exp (-1)) * (p * M / (2 * (t : ℝ))))
    have heq_fn : expSupermart p M m t (k + 1) =
        fun ω ↦ g (expSupermart p M m t k ω, decide (ω (s, 0) ≤ p),
          pickByDegree (paGraph p s ω) (paNumVertices p s ω) s (ω (s, 1))) := by
      ext ω; dsimp only [expSupermart, g, neighStepInd, s]
      rw [Finset.prod_range_succ]; simp [decide_eq_true_eq]
    rw [heq_fn]
    exact IsFinAdapted.comp hprod3 g

/-- One-step supermartingale decay of `expSupermart` restricted to `{M ≤ d_m(1)}`. -/
private lemma expSupermart_one_step {p M : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {m t k : ℕ} (hm : 1 ≤ m) (hkt : m + k < t) :
    ∫ ω in {ω' : PAOmega | M ≤ ((paGraph p m ω').degree 1 : ℝ)},
        expSupermart p M m t (k + 1) ω ∂paMeasure ≤
      ∫ ω in {ω' : PAOmega | M ≤ ((paGraph p m ω').degree 1 : ℝ)},
        expSupermart p M m t k ω ∂paMeasure := by
  classical
  let s : ℕ := m + k
  have hs1 : 1 ≤ s := hm.trans (Nat.le_add_right m k)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hst_le : (s : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (by omega)
  have hle_s : paFiltration s ≤ MeasurableSpace.pi := paFiltration.le s
  have hle_succ : paFiltration (s + 1) ≤ MeasurableSpace.pi := paFiltration.le (s + 1)
  let A₀ : Set PAOmega := {ω' : PAOmega | M ≤ ((paGraph p m ω').degree 1 : ℝ)}
  have hdeg_m : FinAdapted (paFiltration m) (fun ω ↦ ((paGraph p m ω).degree 1 : ℝ)) := by
    simpa only [paGraph_def] using paState_comp_finAdapted p m (fun st ↦ (st.1.degree 1 : ℝ))
  have hA₀_s : MeasurableSet[paFiltration s] A₀ :=
    paFiltration.mono (Nat.le_add_right m k) _
      ((FinAdapted.stronglyMeasurable hdeg_m).measurable measurableSet_Ici)
  have hY_fin := expSupermart_finAdapted p M m t k
  have hY_succ_fin : IsFinAdapted (paFiltration (s + 1)) (expSupermart p M m t (k + 1)) := by
    have heq : m + (k + 1) = s + 1 := by dsimp [s]; omega
    rw [← heq]; exact expSupermart_finAdapted p M m t (k + 1)
  have hpair_fin := IsFinAdapted.prod (paState_isFinAdapted p s) hY_fin
  rw [hpair_fin.partition_setIntegral hle_s hA₀_s (hY_succ_fin.integrable_paMeasure hle_succ),
    hpair_fin.partition_setIntegral hle_s hA₀_s (hY_fin.integrable_paMeasure hle_s)]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  let Az := A₀ ∩ {ω' : PAOmega | (paState p s ω', expSupermart p M m t k ω') = z}
  have hAz_meas : MeasurableSet[paFiltration s] Az := hA₀_s.inter (hpair_fin.choose_spec.2 z)
  by_cases hne_Az : Az.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hne_Az; simp [Az, hne_Az]
  obtain ⟨ω₀, hω₀⟩ := hne_Az
  have hz1 : paState p s ω₀ = z.1 := congrArg Prod.fst hω₀.2
  have hz2 : expSupermart p M m t k ω₀ = z.2 := congrArg Prod.snd hω₀.2
  have hy_pos : 0 < z.2 := hz2 ▸ expSupermart_pos p M m t k ω₀
  have hM_le_d : M ≤ (z.1.1.degree 1 : ℝ) := by
    have h2 : ((paGraph p m ω₀).degree 1 : ℝ) ≤ ((paGraph p s ω₀).degree 1 : ℝ) :=
      Nat.cast_le.mpr (paGraph_degree_mono p hm (Nat.le_add_right m k) 1 ω₀)
    rw [paGraph_def (t := s), hz1] at h2
    linarith [show M ≤ ((paGraph p m ω₀).degree 1 : ℝ) from hω₀.1]
  have hinv := paState_invariants p s hs1 ω₀
  rw [paGraph_def, paNumVertices_def, hz1] at hinv
  have hsum_st : ∑ u ∈ Finset.Icc 1 z.1.2, z.1.1.degree u = 2 * s := by
    have := paGraph_sum_degree p hs1 ω₀
    rwa [paGraph_def, paNumVertices_def, hz1, cumDeg_def] at this
  have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 z.1.2 := Finset.mem_Icc.mpr ⟨le_rfl, hinv.2.2.1⟩
  let c : ℝ := 1 - Real.exp (-1)
  let q : ℝ := p * M / (2 * (t : ℝ))
  let ps : ℝ := p * ((z.1.1.degree 1 : ℝ) / (2 * (s : ℝ)))
  have hc0 : 0 < c := by linarith [half_lt_one_sub_exp_neg_one]
  have hq_le_ps : q ≤ ps := by
    dsimp [q, ps]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    gcongr
  let E₀ : Set ℝ := {x | x ≤ p}
  let E₁ : Set ℝ := {x | pickByDegree z.1.1 z.1.2 s x = 1}
  have hE₀m : MeasurableSet E₀ := measurableSet_Iic
  have hE₁m : MeasurableSet E₁ := measurableSet_pickByDegree_eq z.1.1 z.1.2 s 1
  have hlhs_decomp : ∀ ω ∈ Az, expSupermart p M m t (k + 1) ω =
      z.2 * Real.exp (c * q) - z.2 * Real.exp (c * q) * c * stepInd s E₀ E₁ Set.univ ω := by
    intro ω hω
    have hω1 : paState p s ω = z.1 := congrArg Prod.fst hω.2
    have hω2 : expSupermart p M m t k ω = z.2 := congrArg Prod.snd hω.2
    dsimp only [expSupermart]
    rw [Finset.prod_range_succ]
    change expSupermart p M m t k ω * Real.exp (-neighStepInd p s ω + c * q) = _
    rw [hω2]
    dsimp only [neighStepInd, stepInd]
    rw [paGraph_def, paNumVertices_def, hω1]
    have h2u : {ω' : PAOmega | ω' (s, 2) ∈ Set.univ}.indicator (fun _ ↦ (1 : ℝ)) ω = 1 := by
      simp
    rw [h2u, mul_one]
    by_cases hcond : ω (s, 0) ≤ p ∧ pickByDegree z.1.1 z.1.2 s (ω (s, 1)) = 1
    · rw [ite_eq_left hcond, Set.indicator_of_mem hcond.1, Set.indicator_of_mem hcond.2,
        Real.exp_add (-1) (c * q)]
      dsimp [c]; ring
    · rw [ite_eq_right hcond]
      by_cases hm0 : ω (s, 0) ≤ p
      · have hnm1 : ω ∉ {ω' : PAOmega | ω' (s, 1) ∈ E₁} := fun h1 ↦ hcond ⟨hm0, h1⟩
        rw [Set.indicator_of_notMem hnm1]; simp [zero_add]
      · rw [Set.indicator_of_notMem hm0]; simp [zero_add]
  have hrhs_int : ∫ ω in Az, expSupermart p M m t k ω ∂paMeasure = paMeasure.real Az * z.2 := by
    rw [setIntegral_congr_fun (hle_s _ hAz_meas) (fun ω hω ↦ congrArg Prod.snd hω.2),
      setIntegral_const, smul_eq_mul]
  have hint_ind := integrable_step_ind s hE₀m hE₁m MeasurableSet.univ
  have hv_ind : ∫ ω in Az, stepInd s E₀ E₁ Set.univ ω ∂paMeasure = paMeasure.real Az * ps := by
    rw [setIntegral_step_ind s hAz_meas hE₀m hE₁m MeasurableSet.univ, probReal_univ, mul_one,
      unitUniform_le_p hp0.le hp1, unitUniform_pickByDegree hs1 hsum_st h1_mem]
    dsimp [ps]; ring
  rw [setIntegral_congr_fun (hle_s _ hAz_meas) hlhs_decomp, hrhs_int,
    integral_sub (integrable_const _).integrableOn (hint_ind.const_mul _).integrableOn,
    setIntegral_const, smul_eq_mul, integral_const_mul, hv_ind]
  have hfactor_le : Real.exp (c * q) * (1 - c * ps) ≤ 1 := by
    have h1 : 1 - c * ps ≤ 1 - c * q := by nlinarith
    have h2 : 1 - c * q ≤ Real.exp (-c * q) := by
      have h := Real.add_one_le_exp (-c * q); linarith
    calc Real.exp (c * q) * (1 - c * ps)
        ≤ Real.exp (c * q) * Real.exp (-c * q) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hrew : paMeasure.real Az * (z.2 * Real.exp (c * q)) -
      z.2 * Real.exp (c * q) * c * (paMeasure.real Az * ps) =
      paMeasure.real Az * z.2 * (Real.exp (c * q) * (1 - c * ps)) := by ring
  rw [hrew]
  nlinarith [mul_nonneg (measureReal_nonneg (μ := paMeasure) (s := Az)) hy_pos.le]

/-- Polynomial lower bound on the maximum number of distinct neighbors (`\label{lemma:neigh}`,
`clus_arxiv.tex:232`): for `0 < p ≤ 1` and `ε > 0`, with high probability at least
`1 - C'₂ t^{-δ'}` there exists a vertex `j ∈ V(G_t)` having at least `C'₁ t^{c_p (1 - ε)}`
distinct neighbors. -/
theorem lemma_neigh {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C'₁ C'₂ δ' : ℝ, 0 < C'₁ ∧ 0 < C'₂ ∧ 0 < δ' ∧
      ∀ t : ℕ, 1 ≤ t →
        1 - C'₂ * (t : ℝ) ^ (-δ') ≤
          paMeasure.real {ω | ∃ j ∈ V(paGraph p t ω),
            C'₁ * (t : ℝ) ^ (cp p * (1 - ε)) ≤ (numNeighbors (paGraph p t ω) j : ℝ)} := by
  classical
  have hcp0 : 0 < cp p := cp_pos (by linarith)
  let ε' : ℝ := min ε (1 / 2)
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ 1 / 2 := min_le_right ε (1 / 2)
  obtain ⟨C₁, C₂, δ, hC₁, hC₂, hδ, hdeg⟩ := cor_lowerdeg_one hp0.le hp1 (half_pos hε'0)
  let η : ℝ := cp p * (1 - ε' / 2)
  have hη0 : 0 < η := by dsimp [η]; exact mul_pos hcp0 (by linarith)
  let C₃ : ℝ := C₁ * ((1 : ℝ) / 3) ^ η
  let C₄ : ℝ := p * C₃ / 4
  let γ₀ : ℝ := (1 - Real.exp (-1)) - 1 / 2
  have hC₃0 : 0 < C₃ := by dsimp [C₃]; positivity
  have hC₄0 : 0 < C₄ := by dsimp [C₄]; positivity
  have hγ₀0 : 0 < γ₀ := by dsimp [γ₀]; linarith [half_lt_one_sub_exp_neg_one]
  obtain ⟨C_exp, hC_exp0, hexp_poly⟩ := exp_neg_rpow_le_mul_rpow_neg_one (mul_pos hγ₀0 hC₄0) hη0
  let C'₁ : ℝ := min 1 (C₄ / 2)
  let δ' : ℝ := min δ 1
  let C'₂ : ℝ := max 2 (C₂ * (3 : ℝ) ^ δ + C_exp)
  refine ⟨C'₁, C'₂, δ', lt_min zero_lt_one (by positivity),
    lt_of_lt_of_le two_pos (le_max_left _ _), lt_min hδ zero_lt_one, fun t ht ↦ ?_⟩
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have ht_ge1 : 1 ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  by_cases ht2 : t ≤ 2
  · have ht_le2 : (t : ℝ) ≤ 2 := Nat.cast_le.mpr ht2
    have hpow := Real.rpow_le_rpow_of_exponent_le ht_ge1 (by linarith [min_le_right δ 1] : -1 ≤ -δ')
    have h1_le_tinv : (1 : ℝ) ≤ 2 * (t : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, one_le_div ht0]; exact ht_le2
    have h2_le : (2 : ℝ) ≤ C'₂ := le_max_left _ _
    have hnonpos : 1 - C'₂ * (t : ℝ) ^ (-δ') ≤ 0 := by
      nlinarith [Real.rpow_pos_of_pos ht0 (-δ')]
    exact hnonpos.trans measureReal_nonneg
  · have ht3 : 3 ≤ t := by omega
    let m : ℕ := t / 2
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have hmt : m < t := by dsimp [m]; omega
    have hm_ge_t3 : (t : ℝ) / 3 ≤ (m : ℝ) := by
      have : (t : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by dsimp [m]; omega : t ≤ 3 * m)
      linarith
    have htm_ge_t2 : (t : ℝ) / 2 ≤ ((t - m : ℕ) : ℝ) := by
      have h : (t : ℝ) ≤ 2 * ((t - m : ℕ) : ℝ) := by
        exact_mod_cast (by dsimp [m]; omega : t ≤ 2 * (t - m))
      linarith
    let M : ℝ := C₁ * (m : ℝ) ^ η
    have hM_ge : C₃ * (t : ℝ) ^ η ≤ M := by
      dsimp [M, C₃]
      have h1 : ((t : ℝ) / 3) ^ η ≤ (m : ℝ) ^ η := Real.rpow_le_rpow (by positivity) hm_ge_t3 hη0.le
      have h2 : ((t : ℝ) / 3) ^ η = ((1 : ℝ) / 3) ^ η * (t : ℝ) ^ η := by
        rw [div_eq_mul_inv, mul_comm, Real.mul_rpow (by positivity) ht0.le]; ring_nf
      rw [h2] at h1; nlinarith
    let A₀ : Set PAOmega := {ω | M ≤ ((paGraph p m ω).degree 1 : ℝ)}
    have hdeg_m : FinAdapted (paFiltration m) (fun ω ↦ ((paGraph p m ω).degree 1 : ℝ)) := by
      simpa only [paGraph_def] using paState_comp_finAdapted p m (fun st ↦ (st.1.degree 1 : ℝ))
    have hA₀_meas : MeasurableSet A₀ :=
      (finAdapted_measurable_pi_real (paFiltration.le m) hdeg_m) measurableSet_Ici
    have hA₀_compl : paMeasure.real A₀ᶜ ≤ C₂ * (3 : ℝ) ^ δ * (t : ℝ) ^ (-δ) := by
      have hsum := measureReal_add_measureReal_compl (μ := paMeasure) hA₀_meas
      rw [probReal_univ] at hsum
      have hdeg_m_bound := hdeg m hm1
      have h1 : paMeasure.real A₀ᶜ ≤ C₂ * (m : ℝ) ^ (-δ) := by dsimp [A₀, M, η] at hsum ⊢; linarith
      have h2 : (m : ℝ) ^ (-δ) ≤ ((t : ℝ) / 3) ^ (-δ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hm_ge_t3 (by linarith)
      have h3 : ((t : ℝ) / 3) ^ (-δ) = (3 : ℝ) ^ δ * (t : ℝ) ^ (-δ) := by
        rw [div_eq_mul_inv, Real.mul_rpow ht0.le (by positivity),
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_neg (by norm_num),
          neg_neg, mul_comm]
      rw [h3] at h2; nlinarith
    let q : ℝ := p * M / (2 * (t : ℝ))
    have htm_q_ge : C₄ * (t : ℝ) ^ η ≤ ((t - m : ℕ) : ℝ) * q := by
      dsimp [q, C₄]
      have h1 : p * (C₃ * (t : ℝ) ^ η) / (2 * (t : ℝ)) ≤ p * M / (2 * (t : ℝ)) := by
        rw [div_le_div_iff_of_pos_right (by positivity)]; nlinarith
      have h2 : ((t : ℝ) / 2) * (p * (C₃ * (t : ℝ) ^ η) / (2 * (t : ℝ))) =
          (p * C₃ / 4) * (t : ℝ) ^ η := by field_simp [ht0.ne']; ring
      exact h2.symm.le.trans (mul_le_mul htm_ge_t2 h1 (by positivity) (by positivity))
    let N : PAOmega → ℝ := fun ω ↦ ∑ r ∈ Finset.range (t - m), neighStepInd p (m + r) ω
    let E_fail : Set PAOmega := A₀ ∩ {ω | N ω ≤ ((t - m : ℕ) : ℝ) * q / 2}
    have hY_fin_tm := expSupermart_finAdapted p M m t (t - m)
    have hE_fail_meas : MeasurableSet E_fail := by
      have heq : E_fail = A₀ ∩ (expSupermart p M m t (t - m)) ⁻¹'
          Set.Ici (Real.exp (γ₀ * (((t - m : ℕ) : ℝ) * q))) := by
        ext ω
        simp only [E_fail, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici]
        refine and_congr_right fun _ ↦ ?_
        dsimp [expSupermart, N, γ₀, q]
        rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, Finset.sum_neg_distrib]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [heq]
      exact hA₀_meas.inter ((hY_fin_tm.measurable_pi_real (paFiltration.le _)) measurableSet_Ici)
    have hY_int_le_one : ∫ ω in A₀, expSupermart p M m t (t - m) ω ∂paMeasure ≤ 1 := by
      have hind_step : ∀ k : ℕ, k ≤ t - m →
          ∫ ω in A₀, expSupermart p M m t k ω ∂paMeasure ≤
            ∫ ω in A₀, expSupermart p M m t 0 ω ∂paMeasure := by
        intro k; induction k with
        | zero => intro _; exact le_rfl
        | succ r ih =>
          intro hr
          exact (expSupermart_one_step hp0 hp1 hm1 (by omega : m + r < t)).trans
            (ih (Nat.le_of_succ_le hr))
      have h0_eq : ∫ ω in A₀, expSupermart p M m t 0 ω ∂paMeasure = paMeasure.real A₀ := by
        rw [setIntegral_congr_fun hA₀_meas
            (show Set.EqOn (expSupermart p M m t 0) (fun _ ↦ (1 : ℝ)) A₀ from
              fun ω _ ↦ by simp [expSupermart]), setIntegral_const, smul_eq_mul, mul_one]
      exact (hind_step (t - m) le_rfl).trans
        (h0_eq.le.trans ((measureReal_mono (Set.subset_univ A₀)).trans_eq probReal_univ))
    let thresh : ℝ := Real.exp (γ₀ * (((t - m : ℕ) : ℝ) * q))
    have hthresh_pos : 0 < thresh := Real.exp_pos _
    have hint_Y := hY_fin_tm.integrable_paMeasure (paFiltration.le _)
    have hmarkov_fail : thresh * paMeasure.real E_fail ≤ 1 := by
      have h1 : thresh * paMeasure.real E_fail ≤
          ∫ ω in E_fail, expSupermart p M m t (t - m) ω ∂paMeasure := by
        rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
        refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top paMeasure E_fail))
          hint_Y.integrableOn hE_fail_meas (fun ω (hω : ω ∈ E_fail) ↦ ?_)
        dsimp only [E_fail] at hω
        have hN : N ω ≤ ((t - m : ℕ) : ℝ) * (p * M / (2 * (t : ℝ))) / 2 := hω.2
        dsimp [thresh, expSupermart, γ₀, q, N] at hN ⊢
        rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, Finset.sum_neg_distrib]
        linarith
      have h2 := setIntegral_mono_set hint_Y.integrableOn
        (ae_of_all _ fun ω ↦ (expSupermart_pos p M m t _ ω).le)
        (ae_of_all _ fun ω (hω : ω ∈ E_fail) ↦ hω.1)
      exact h1.trans (h2.trans hY_int_le_one)
    have hfail_le : paMeasure.real E_fail ≤ C_exp * (t : ℝ) ^ (-1 : ℝ) := by
      have h1 : paMeasure.real E_fail ≤ thresh⁻¹ := by
        have h := (le_inv_mul_iff₀ hthresh_pos).mpr hmarkov_fail; linarith
      have hthresh_inv : thresh⁻¹ = Real.exp (-γ₀ * (((t - m : ℕ) : ℝ) * q)) := by
        dsimp [thresh]; rw [← Real.exp_neg]; ring_nf
      have hexp_le : Real.exp (-γ₀ * (((t - m : ℕ) : ℝ) * q)) ≤
          Real.exp (-(γ₀ * C₄) * (t : ℝ) ^ η) := Real.exp_le_exp.mpr (by nlinarith)
      exact h1.trans ((hthresh_inv ▸ hexp_le).trans (hexp_poly (t : ℝ) ht_ge1))
    let E_good : Set PAOmega := {ω | ∃ j ∈ V(paGraph p t ω),
      C'₁ * (t : ℝ) ^ (cp p * (1 - ε)) ≤ (numNeighbors (paGraph p t ω) j : ℝ)}
    have hgood_meas : MeasurableSet E_good := by
      let pred : Graph ℕ ℕ × ℕ → Bool := fun st ↦ @decide (∃ j ∈ Finset.Icc 1 st.2,
        C'₁ * (t : ℝ) ^ (cp p * (1 - ε)) ≤ (numNeighbors st.1 j : ℝ)) (Classical.propDecidable _)
      have heq : E_good = {ω | pred (paState p t ω) = true} := by
        ext ω
        have hv : V((paState p t ω).1) = Set.Icc 1 (paState p t ω).2 := by
          simpa only [paGraph_def, paNumVertices_def] using paGraph_vertexSet p ht ω
        simp only [E_good, pred, paGraph_def, hv, Set.mem_ofPred_eq, decide_eq_true_eq,
          Set.mem_Icc, Finset.mem_Icc]
      rw [heq]
      exact paFiltration.le t _
        (finAdapted_measurableSet_eq (paState_comp_finAdapted p t pred) true)
    have hcompl_sub : E_goodᶜ ⊆ A₀ᶜ ∪ E_fail := by
      intro ω hω
      by_cases hA₀ : ω ∈ A₀
      · right; refine ⟨hA₀, ?_⟩
        by_contra hN_gt
        have hN_gt' : ((t - m : ℕ) : ℝ) * q / 2 < N ω := not_le.mp hN_gt
        apply hω; refine ⟨1, ?_, ?_⟩
        · rw [paGraph_vertexSet p ht ω]; exact Set.left_mem_Icc.mpr (paNumVertices_pos p ht ω)
        · have hN_eq : N ω = ∑ s ∈ Finset.Ico m t, neighStepInd p s ω := by
            dsimp [N]
            have hico : Finset.Ico m t = Finset.Ico m (m + (t - m)) := by congr 1; omega
            rw [hico, Finset.sum_Ico_eq_sum_range, show m + (t - m) - m = t - m by omega]
          have hrpow_le' : (t : ℝ) ^ (cp p * (1 - ε)) ≤ (t : ℝ) ^ η :=
            Real.rpow_le_rpow_of_exponent_le ht_ge1
              (by dsimp [η]; nlinarith [min_le_left ε (1 / 2)])
          calc C'₁ * (t : ℝ) ^ (cp p * (1 - ε))
              ≤ (C₄ / 2) * (t : ℝ) ^ η :=
                mul_le_mul (min_le_right _ _) hrpow_le' (Real.rpow_nonneg ht0.le _) (by positivity)
            _ ≤ ((t - m : ℕ) : ℝ) * q / 2 := by linarith
            _ ≤ N ω := hN_gt'.le
            _ ≤ (numNeighbors (paGraph p t ω) 1 : ℝ) := by
                rw [hN_eq]; exact numNeighbors_one_ge_sum p hm1 hmt.le ω
      · exact Or.inl hA₀
    have hcompl_le : paMeasure.real E_goodᶜ ≤ C'₂ * (t : ℝ) ^ (-δ') := by
      have h1 : paMeasure.real E_goodᶜ ≤ paMeasure.real (A₀ᶜ ∪ E_fail) :=
        measureReal_mono hcompl_sub
      have h2 : paMeasure.real (A₀ᶜ ∪ E_fail) ≤ paMeasure.real A₀ᶜ + paMeasure.real E_fail :=
        measureReal_union_le A₀ᶜ E_fail
      have hpow1 : (t : ℝ) ^ (-δ) ≤ (t : ℝ) ^ (-δ') :=
        Real.rpow_le_rpow_of_exponent_le ht_ge1 (by linarith [min_le_left δ 1])
      have hpow2 : (t : ℝ) ^ (-1 : ℝ) ≤ (t : ℝ) ^ (-δ') :=
        Real.rpow_le_rpow_of_exponent_le ht_ge1 (by linarith [min_le_right δ 1])
      have hpos_pow := (Real.rpow_pos_of_pos ht0 (-δ')).le
      have h1' := mul_le_mul_of_nonneg_left hpow1 (by positivity : (0 : ℝ) ≤ C₂ * (3 : ℝ) ^ δ)
      have h2' := mul_le_mul_of_nonneg_left hpow2 hC_exp0.le
      have h3' := mul_le_mul_of_nonneg_right (le_max_right 2 (C₂ * (3 : ℝ) ^ δ + C_exp)) hpos_pow
      dsimp [C'₂]; linarith
    have hsum_good := measureReal_add_measureReal_compl (μ := paMeasure) hgood_meas
    rw [probReal_univ] at hsum_good; linarith

end Papers.arxiv_1901_02486

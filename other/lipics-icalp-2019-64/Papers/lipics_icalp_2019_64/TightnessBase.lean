module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Gavinsky, Troy Lee, Miklos Santha, and
   Swagato Sanyal, "A Composition Theorem for Randomized Query Complexity via Max-Conflict
   Complexity", lipics-icalp-2019-64, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.64. Original
   paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2019_64.Composition
public import CslibFrontier.Foundations.Combinatorics.Hoeffding
public import CslibFrontier.Probability.Concentration
public import CslibFrontier.Probability.PMF.Coin
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tightness of the Composition Theorem (Section 6: Claim 13 and Theorem 2)

This module formalizes the tightness construction `(f₀, g₀)` of Gavinsky–Lee–Santha–Sanyal
(ICALP 2019, Section 6):
- `tightRel n` (`f₀ ⊆ {0,1}^n × {0,1}^n`): `(z, a) ∈ f₀ ↔ |a ⊕ z| ≤ n/2 - √n`.
- `tightFun n` (`g₀ : {0,1}^n → {0,1,*}`): `g₀(x) = 0` if `|x| ≤ n/2 - √n`,
  `g₀(x) = 1` if `|x| ≥ n/2 + √n`, undefined otherwise.
- **Claim 13(i)** (`claim13_i`): `(1 / 2) · √n ≤ R_{4/9}(f₀)` for all `n ≥ 4`.
- **Claim 13(ii)** (`claim13_ii`): `n / 1000 ≤ R_{1/3}(g₀)` for all `n ≥ 100`.
- **Repaired Claim 13(iii)** (`claim13_iii_repaired`):
  `R_ε(f₀ ∘ g₀^n) ≤ 652 · n · max(1, log(1 / ε))` for all `n ≥ 4` and `0 < ε < 1 / 2`.
  (The conference version states `O(n · √(log(1/ε)))`; the matching `Ω(n · log(1/ε))` disproof of
  the literal `√(log(1/ε))` dependence is proved in `TightnessLowerBound.lean`.)
- **Theorem 2** (`theorem2_tightness`): `R_{4/9}(f₀) ∈ Θ(√n)`, `R_{1/3}(g₀) ∈ Θ(n)`, and
  `R_{1/3}(f₀ ∘ g₀^n) ∈ Θ(n)`, showing that Theorem 1 is tight up to constant factors.
- Joint non-vacuity witnesses (`nonvacuity_composition`, `nonvacuity_maxConflict_sabotage`).
-/

public section

open scoped BigOperators NNReal ENNReal unitInterval
open Cslib Convexity Probability

namespace Papers.lipics_icalp_2019_64

/-! ### Section 6 definitions: `f₀` and `g₀` -/

/-- Hamming weight `|x| = |{i ∈ Fin n : x i = true}|`. -/
@[expose] def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = true).card

theorem hammingWeight_eq {n : ℕ} (x : Fin n → Bool) :
    hammingWeight x = (Finset.univ.filter fun i : Fin n => x i = true).card := rfl

/-- Hamming distance `|a ⊕ z| = |{i ∈ Fin n : a i ≠ z i}|`. -/
@[expose] def hammingDist {n : ℕ} (a z : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => a i ≠ z i).card

theorem hammingDist_eq {n : ℕ} (a z : Fin n → Bool) :
    hammingDist a z = (Finset.univ.filter fun i : Fin n => a i ≠ z i).card := rfl

/-- The relation `f₀ ⊆ {0,1}^n × {0,1}^n` from Section 6:
`(z, a) ∈ f₀ ↔ |a ⊕ z| ≤ n / 2 - √n`. -/
@[expose] noncomputable def tightRel (n : ℕ) : (Fin n → Bool) → (Fin n → Bool) → Prop :=
  fun z a => (hammingDist a z : ℝ) ≤ (n : ℝ) / 2 - Real.sqrt n

theorem tightRel_iff {n : ℕ} (z a : Fin n → Bool) :
    tightRel n z a ↔ (hammingDist a z : ℝ) ≤ (n : ℝ) / 2 - Real.sqrt n := Iff.rfl

/-- The promise Boolean function `g₀ : {0,1}^n → {0,1,*}` from Section 6:
- `g₀(x) = some false` if `|x| ≤ n / 2 - √n`,
- `g₀(x) = some true` if `|x| ≥ n / 2 + √n`,
- `g₀(x) = none` otherwise. -/
@[expose] noncomputable def tightFun (n : ℕ) : PartialBoolFun n := fun x =>
  if (hammingWeight x : ℝ) ≤ (n : ℝ) / 2 - Real.sqrt n then some false
  else if (n : ℝ) / 2 + Real.sqrt n ≤ (hammingWeight x : ℝ) then some true
  else none

theorem tightFun_eq {n : ℕ} (x : Fin n → Bool) :
    tightFun n x =
      if (hammingWeight x : ℝ) ≤ (n : ℝ) / 2 - Real.sqrt n then some false
      else if (n : ℝ) / 2 + Real.sqrt n ≤ (hammingWeight x : ℝ) then some true
      else none := rfl

theorem tightRel_total {n : ℕ} (hn : 4 ≤ n) : ∀ z, ∃ a, tightRel n z a := by
  intro z
  refine ⟨z, ?_⟩
  unfold tightRel hammingDist
  simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Nat.cast_zero]
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt : Real.sqrt n ≤ (n : ℝ) / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  linarith

/-! ### Helper: converting uniform/product PMFs on finite types into `StdSimplex` -/

/-- Push forward a `PMF α` on a `Fintype α` along `f : α → β` into `StdSimplex ℝ β`. -/
@[expose] noncomputable def pmfMapSimplex {α β : Type*} [Fintype α] (μ : PMF α) (f : α → β) :
    StdSimplex ℝ β :=
  (PMF.toStdSimplex μ).map f

theorem errorProb_pmfMapSimplex {α β : Type*} [Fintype α] (μ : PMF α) (f : α → β)
    (Acc : β → Prop) [DecidablePred Acc] :
    StdSimplex.errorProb Acc (pmfMapSimplex μ f) =
      ∑ a : α, if Acc (f a) then 0 else (μ a).toReal := by
  classical
  unfold pmfMapSimplex StdSimplex.errorProb
  rw [StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (fun _ => by split_ifs <;> simp)
      (fun _ _ _ => by split_ifs <;> ring)]
  rw [Finsupp.sum_fintype _ _ (fun _ => by split_ifs <;> simp)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [PMF.toStdSimplex]

theorem mem_support_pmfMapSimplex {α β : Type*} [Fintype α] {μ : PMF α} {f : α → β} {b : β}
    (hb : b ∈ (pmfMapSimplex μ f).weights.support) : ∃ a : α, f a = b := by
  obtain ⟨a, _, hab⟩ := StdSimplex.exists_of_mem_support_map hb
  exact ⟨a, hab⟩

/-! ### Helper: `exp` numerical bounds -/

theorem exp_neg_nine_eighths_lt : Real.exp (-(9 / 8 : ℝ)) < 5 / 9 := by
  have h1 : (17 / 8 : ℝ) ≤ Real.exp (9 / 8 : ℝ) := by
    have := Real.add_one_le_exp (9 / 8 : ℝ)
    linarith
  have h2 : Real.exp (-(9 / 8 : ℝ)) = (Real.exp (9 / 8 : ℝ))⁻¹ := Real.exp_neg _
  rw [h2]
  have hpos : (0 : ℝ) < 17 / 8 := by norm_num
  have hinv : (Real.exp (9 / 8 : ℝ))⁻¹ ≤ (17 / 8 : ℝ)⁻¹ := inv_anti₀ hpos h1
  linarith

theorem exp_neg_eight_le : Real.exp (-8 : ℝ) ≤ 1 / 256 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h8 : (256 : ℝ) ≤ Real.exp 8 := by
    have : (2 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 := by gcongr
    rw [← Real.exp_nat_mul] at this
    norm_num at this
    exact this
  rw [Real.exp_neg]
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 256) h8
  linarith

/-! ### Claim 13(i): `R_{4/9}(f₀) ∈ Ω(√n)` -/

/-- On a subcube fixing coordinates in `Q` to `ρ`, any deterministic decision tree `T` with
`#Q + T.depth < (1 / 2) * √n` satisfies `tightRel n z (T.eval z)` on at most a `exp(-9/8)`
fraction of inputs `z` in the subcube. -/
private theorem tightRel_subcube_success_le {n : ℕ} (hn : 4 ≤ n)
    [∀ z a, Decidable (tightRel n z a)]
    (T : DecisionTree (Fin n) (Fin n → Bool)) (Q : Finset (Fin n)) (ρ : Fin n → Bool)
    (hdepth : ((Q.card + T.depth : ℕ) : ℝ) < (1 / 2 : ℝ) * Real.sqrt n) :
    ((Finset.univ.filter fun z : Fin n → Bool =>
        (∀ i ∈ Q, z i = ρ i) ∧ tightRel n z (T.eval z)).card : ℝ) ≤
      (2 : ℝ) ^ (n - Q.card) * Real.exp (-(9 / 8 : ℝ)) := by
  induction T generalizing Q ρ with
  | leaf a =>
    simp only [DecisionTree.depth_leaf, add_zero] at hdepth
    simp only [DecisionTree.eval_leaf]
    set R : Finset (Fin n) := Finset.univ \ Q
    have hRcard : R.card = n - Q.card := by
      simp [R, Finset.card_sdiff]
    have hQle : Q.card ≤ n := by
      simpa using Finset.card_le_univ Q
    have hQlt : (Q.card : ℝ) < (1 / 2 : ℝ) * Real.sqrt n := hdepth
    have hRpos : 0 < R.card := by
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have hsqrt : Real.sqrt n ≤ (n : ℝ) / 2 := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      have hQlt_n : (Q.card : ℝ) < n := by linarith
      have : Q.card < n := by exact_mod_cast hQlt_n
      omega
    -- Bijection `φ z i = if i ∈ R then (z i != a i) else z i` maps `z i ≠ a i` on `R` to `true`
    -- and preserves `z` on `Q`. Thus `hammingDist a z ≤ n/2 - √n` implies
    -- `#{i ∈ R | (φ z) i = false} ≥ #R / 2 + (3/4)√n`.
    let φ : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun z i => if i ∈ R then (z i != a i) else z i
        invFun := fun z i => if i ∈ R then (z i != a i) else z i
        left_inv := fun z => by
          funext i; dsimp only; split_ifs <;> cases z i <;> cases a i <;> rfl
        right_inv := fun z => by
          funext i; dsimp only; split_ifs <;> cases z i <;> cases a i <;> rfl }
    -- Count of `z` in the subcube with `tightRel n z a` is at most count of `w` in the subcube
    -- with `(3/4)√n ≤ #{i ∈ R | w i = false} - #R / 2`
    set t : ℝ := (3 / 4 : ℝ) * Real.sqrt n
    have ht : 0 ≤ t := by positivity
    let subPred : (Fin n → Bool) → Prop :=
      fun w => t ≤ ((R.filter fun i => w i = false).card : ℝ) - (R.card : ℝ) / 2
    have hsub :
        (Finset.univ.filter fun z : Fin n → Bool =>
            (∀ i ∈ Q, z i = ρ i) ∧ tightRel n z a).card ≤
          (Finset.univ.filter fun w : Fin n → Bool =>
            (∀ i ∈ Q, w i = ρ i) ∧ subPred w).card := by
      have hcard_eq :
          (Finset.univ.filter fun z : Fin n → Bool =>
              (∀ i ∈ Q, z i = ρ i) ∧ tightRel n z a).card =
            ((Finset.univ.filter fun z : Fin n → Bool =>
                (∀ i ∈ Q, z i = ρ i) ∧ tightRel n z a).map φ.toEmbedding).card :=
        (Finset.card_map _).symm
      rw [hcard_eq]
      refine Finset.card_le_card fun w hw => ?_
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply] at hw ⊢
      obtain ⟨z, ⟨hzQ, hzt⟩, rfl⟩ := hw
      refine ⟨fun i hi => ?_, ?_⟩
      · have hiR : i ∉ R := by simp [R, hi]
        simp [φ, hiR, hzQ i hi]
      · -- `#{i ∈ R | φ z i = true} = #{i ∈ R | z i ≠ a i} ≤ hammingDist a z ≤ n/2 - √n`
        have htrue_le : (R.filter fun i => φ z i = true).card ≤ hammingDist a z := by
          unfold hammingDist
          refine Finset.card_le_card fun i hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rcases hi with ⟨hiR, hphi⟩
          simp only [φ, Equiv.coe_fn_mk, hiR, ↓reduceIte, bne_iff_ne] at hphi
          exact hphi.symm
        have hpart : (R.filter fun i => φ z i = false).card +
            (R.filter fun i => φ z i = true).card = R.card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1
            ext i
            simp only [Finset.mem_union, Finset.mem_filter]
            cases φ z i <;> simp
          · rw [Finset.disjoint_filter]
            intro i _ h1 h2; rw [h1] at h2; exact Bool.false_ne_true h2
        have hpart_r : ((R.filter fun i => φ z i = false).card : ℝ) +
            ((R.filter fun i => φ z i = true).card : ℝ) = (R.card : ℝ) := by
          exact_mod_cast hpart
        have htrue_r : ((R.filter fun i => φ z i = true).card : ℝ) ≤
            (n : ℝ) / 2 - Real.sqrt n :=
          (Nat.cast_le.mpr htrue_le).trans hzt
        have hRcard_r : (R.card : ℝ) = (n : ℝ) - (Q.card : ℝ) := by
          rw [hRcard, Nat.cast_sub hQle]
        dsimp only [subPred, t]
        linarith
    -- Since `subPred` depends only on coordinates in `R = univ \ Q`, the count on the subcube
    -- multiplied by `2 ^ #Q` equals the total count over all `w : Fin n → Bool`.
    have hprod :
        2 ^ Q.card * (Finset.univ.filter fun w : Fin n → Bool =>
            (∀ i ∈ Q, w i = ρ i) ∧ subPred w).card =
          (Finset.univ.filter fun w : Fin n → Bool => subPred w).card := by
      let e : {w : Fin n → Bool // (∀ i ∈ Q, w i = ρ i) ∧ subPred w} × (Q → Bool) ≃
          {w : Fin n → Bool // subPred w} :=
        { toFun := fun ⟨⟨w, _, hsub⟩, q⟩ =>
            ⟨fun i => if hi : i ∈ Q then q ⟨i, hi⟩ else w i, by
              have hfilt : (R.filter fun i => (if hi : i ∈ Q then q ⟨i, hi⟩ else w i) = false) =
                  R.filter fun i => w i = false := by
                refine Finset.filter_congr fun i hi => ?_
                have hiQ : i ∉ Q := (Finset.mem_sdiff.mp hi).2
                simp [hiQ]
              simpa only [subPred, hfilt] using hsub⟩
          invFun := fun ⟨w, hsub⟩ =>
            (⟨fun i => if i ∈ Q then ρ i else w i,
              ⟨fun i hi => by simp [hi], by
                have hfilt : (R.filter fun i => (if i ∈ Q then ρ i else w i) = false) =
                    R.filter fun i => w i = false := by
                  refine Finset.filter_congr fun i hi => ?_
                  have hiQ : i ∉ Q := (Finset.mem_sdiff.mp hi).2
                  simp [hiQ]
                simpa only [subPred, hfilt] using hsub⟩⟩,
              fun i => w i.1)
          left_inv := fun ⟨⟨w, hwQ, _⟩, q⟩ => by
            ext i
            · by_cases hi : i ∈ Q
              · simp [hi, hwQ i hi]
              · simp [hi]
            · simp [i.2]
          right_inv := fun ⟨w, _⟩ => by
            ext i
            by_cases hi : i ∈ Q <;> simp [hi] }
      have hcard := Fintype.card_congr e
      simp only [Fintype.card_prod, Fintype.card_subtype, Fintype.card_fun,
        Fintype.card_bool] at hcard
      have hQc : (Finset.univ.filter fun x : Fin n => x ∈ Q).card = Q.card := by simp
      rw [hQc] at hcard
      linarith
    have hhoeff := Cslib.BitString.card_filter_le_card_filter_sub_half_le R false ht
    simp only [Fintype.card_fin] at hhoeff
    have hRle_n : (R.card : ℝ) ≤ n := by
      have : R.card ≤ n := by rw [hRcard]; exact Nat.sub_le _ _
      exact_mod_cast this
    have hexp_le : Real.exp (-(2 * t ^ 2 / (R.card : ℝ))) ≤ Real.exp (-(9 / 8 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hRpos_r : (0 : ℝ) < R.card := by exact_mod_cast hRpos
      have hn_pos : (0 : ℝ) < n := by positivity
      have ht2 : 2 * t ^ 2 = (9 / 8 : ℝ) * n := by
        dsimp only [t]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      rw [ht2, neg_le_neg_iff, le_div_iff₀ hRpos_r]
      nlinarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ Q.card := by positivity
    have hmul : (2 : ℝ) ^ Q.card *
        ((Finset.univ.filter fun z : Fin n → Bool =>
            (∀ i ∈ Q, z i = ρ i) ∧ tightRel n z a).card : ℝ) ≤
        (2 : ℝ) ^ Q.card * ((2 : ℝ) ^ (n - Q.card) * Real.exp (-(9 / 8 : ℝ))) := by
      calc (2 : ℝ) ^ Q.card *
            ((Finset.univ.filter fun z : Fin n → Bool =>
                (∀ i ∈ Q, z i = ρ i) ∧ tightRel n z a).card : ℝ)
          ≤ (2 : ℝ) ^ Q.card *
              ((Finset.univ.filter fun w : Fin n → Bool =>
                  (∀ i ∈ Q, w i = ρ i) ∧ subPred w).card : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsub) h2pos.le
        _ = ((Finset.univ.filter fun w : Fin n → Bool => subPred w).card : ℝ) := by
            exact_mod_cast hprod
        _ ≤ (2 : ℝ) ^ n * Real.exp (-(2 * t ^ 2 / (R.card : ℝ))) := hhoeff
        _ ≤ (2 : ℝ) ^ n * Real.exp (-(9 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = (2 : ℝ) ^ Q.card * ((2 : ℝ) ^ (n - Q.card) * Real.exp (-(9 / 8 : ℝ))) := by
            rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hQle]
    exact le_of_mul_le_mul_left hmul h2pos
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.depth_node] at hdepth
    by_cases hiQ : i ∈ Q
    · cases hρi : ρ i
      · have hfilt :
            (Finset.univ.filter fun z : Fin n → Bool =>
              (∀ j ∈ Q, z j = ρ j) ∧ tightRel n z ((DecisionTree.node i t₀ t₁).eval z)) =
            (Finset.univ.filter fun z : Fin n → Bool =>
              (∀ j ∈ Q, z j = ρ j) ∧ tightRel n z (t₀.eval z)) := by
          refine Finset.filter_congr fun z _ => ?_
          constructor <;> rintro ⟨hzQ, hzt⟩
          · have hzi : z i = false := (hzQ i hiQ).trans hρi
            simpa [DecisionTree.eval_node, hzi] using And.intro hzQ hzt
          · have hzi : z i = false := (hzQ i hiQ).trans hρi
            simpa [DecisionTree.eval_node, hzi] using And.intro hzQ hzt
        rw [hfilt]
        refine ih₀ Q ρ (lt_of_le_of_lt ?_ hdepth)
        exact_mod_cast Nat.add_le_add_left (le_trans (le_max_left _ _) (Nat.le_succ _)) Q.card
      · have hfilt :
            (Finset.univ.filter fun z : Fin n → Bool =>
              (∀ j ∈ Q, z j = ρ j) ∧ tightRel n z ((DecisionTree.node i t₀ t₁).eval z)) =
            (Finset.univ.filter fun z : Fin n → Bool =>
              (∀ j ∈ Q, z j = ρ j) ∧ tightRel n z (t₁.eval z)) := by
          refine Finset.filter_congr fun z _ => ?_
          constructor <;> rintro ⟨hzQ, hzt⟩
          · have hzi : z i = true := (hzQ i hiQ).trans hρi
            simpa [DecisionTree.eval_node, hzi] using And.intro hzQ hzt
          · have hzi : z i = true := (hzQ i hiQ).trans hρi
            simpa [DecisionTree.eval_node, hzi] using And.intro hzQ hzt
        rw [hfilt]
        refine ih₁ Q ρ (lt_of_le_of_lt ?_ hdepth)
        exact_mod_cast Nat.add_le_add_left (le_trans (le_max_right _ _) (Nat.le_succ _)) Q.card
    · set Q' := insert i Q
      have hQ'card : Q'.card = Q.card + 1 := Finset.card_insert_of_notMem hiQ
      have hQ'le : Q'.card ≤ n := by simpa using Finset.card_le_univ Q'
      have h0_depth : ((Q'.card + t₀.depth : ℕ) : ℝ) < (1 / 2 : ℝ) * Real.sqrt n := by
        refine lt_of_le_of_lt ?_ hdepth
        have : Q'.card + t₀.depth ≤ Q.card + (max t₀.depth t₁.depth + 1) := by
          rw [hQ'card]; omega
        exact_mod_cast this
      have h1_depth : ((Q'.card + t₁.depth : ℕ) : ℝ) < (1 / 2 : ℝ) * Real.sqrt n := by
        refine lt_of_le_of_lt ?_ hdepth
        have : Q'.card + t₁.depth ≤ Q.card + (max t₀.depth t₁.depth + 1) := by
          rw [hQ'card]; omega
        exact_mod_cast this
      have hsplit :
          (Finset.univ.filter fun z : Fin n → Bool =>
              (∀ j ∈ Q, z j = ρ j) ∧ tightRel n z ((DecisionTree.node i t₀ t₁).eval z)).card =
          (Finset.univ.filter fun z : Fin n → Bool =>
              (∀ j ∈ Q', z j = Function.update ρ i false j) ∧ tightRel n z (t₀.eval z)).card +
          (Finset.univ.filter fun z : Fin n → Bool =>
              (∀ j ∈ Q', z j = Function.update ρ i true j) ∧ tightRel n z (t₁.eval z)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext z
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, Q',
            Finset.mem_insert]
          cases hzi : z i
          · constructor
            · rintro ⟨hzQ, hzt⟩
              left
              refine ⟨fun j hj => ?_, ?_⟩
              · rcases hj with rfl | hjQ
                · simp [hzi]
                · have hne : j ≠ i := fun h => hiQ (h ▸ hjQ)
                  simp [hne, hzQ j hjQ]
              · simpa [DecisionTree.eval_node, hzi] using hzt
            · rintro (⟨hzQ', hzt⟩ | ⟨hzQ', _⟩)
              · refine ⟨fun j hj => ?_, ?_⟩
                · have hne : j ≠ i := fun h => hiQ (h ▸ hj)
                  simpa [hne] using hzQ' j (Or.inr hj)
                · simpa [DecisionTree.eval_node, hzi] using hzt
              · have := hzQ' i (Or.inl rfl)
                simp [hzi] at this
          · constructor
            · rintro ⟨hzQ, hzt⟩
              right
              refine ⟨fun j hj => ?_, ?_⟩
              · rcases hj with rfl | hjQ
                · simp [hzi]
                · have hne : j ≠ i := fun h => hiQ (h ▸ hjQ)
                  simp [hne, hzQ j hjQ]
              · simpa [DecisionTree.eval_node, hzi] using hzt
            · rintro (⟨hzQ', _⟩ | ⟨hzQ', hzt⟩)
              · have := hzQ' i (Or.inl rfl)
                simp [hzi] at this
              · refine ⟨fun j hj => ?_, ?_⟩
                · have hne : j ≠ i := fun h => hiQ (h ▸ hj)
                  simpa [hne] using hzQ' j (Or.inr hj)
                · simpa [DecisionTree.eval_node, hzi] using hzt
        · rw [Finset.disjoint_filter]
          intro z _ h0 h1
          have h0i := h0.1 i (Finset.mem_insert_self i Q)
          have h1i := h1.1 i (Finset.mem_insert_self i Q)
          simp only [Function.update_self] at h0i h1i
          rw [h0i] at h1i
          exact Bool.false_ne_true h1i
      have h0 := ih₀ Q' (Function.update ρ i false) h0_depth
      have h1 := ih₁ Q' (Function.update ρ i true) h1_depth
      rw [hsplit, Nat.cast_add]
      have hpow : (2 : ℝ) ^ (n - Q'.card) + (2 : ℝ) ^ (n - Q'.card) = (2 : ℝ) ^ (n - Q.card) := by
        have hsub : n - Q.card = (n - Q'.card) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      calc ((Finset.univ.filter fun z : Fin n → Bool =>
              (∀ j ∈ Q', z j = Function.update ρ i false j) ∧
                tightRel n z (t₀.eval z)).card : ℝ) +
            ((Finset.univ.filter fun z : Fin n → Bool =>
              (∀ j ∈ Q', z j = Function.update ρ i true j) ∧
                tightRel n z (t₁.eval z)).card : ℝ)
          ≤ (2 : ℝ) ^ (n - Q'.card) * Real.exp (-(9 / 8 : ℝ)) +
            (2 : ℝ) ^ (n - Q'.card) * Real.exp (-(9 / 8 : ℝ)) := add_le_add h0 h1
        _ = ((2 : ℝ) ^ (n - Q'.card) + (2 : ℝ) ^ (n - Q'.card)) * Real.exp (-(9 / 8 : ℝ)) := by
            ring
        _ = (2 : ℝ) ^ (n - Q.card) * Real.exp (-(9 / 8 : ℝ)) := by rw [hpow]

/-- **Claim 13(i)**: for every `n ≥ 4`, `R_{4/9}(f₀) ≥ (1 / 2) · √n`. -/
theorem claim13_i {n : ℕ} (hn : 4 ≤ n) :
    (1 / 2 : ℝ) * Real.sqrt n ≤ (randQueryComplexity (4 / 9 : ℝ≥0) (tightRel n) : ℝ) := by
  classical
  let μ_unif : StdSimplex ℝ (Fin n → Bool) :=
    PMF.toStdSimplex (PMF.uniformOfFintype (Fin n → Bool))
  have htot := tightRel_total hn
  have hdist_le : (distQueryComplexity (4 / 9 : ℝ≥0) μ_unif (tightRel n) : ℝ) ≤
      (randQueryComplexity (4 / 9 : ℝ≥0) (tightRel n) : ℝ) :=
    Nat.cast_le.mpr (distQueryComplexity_le_randQueryComplexity (4 / 9 : ℝ≥0) μ_unif htot)
  refine le_trans ?_ hdist_le
  by_contra hlt
  push Not at hlt
  obtain ⟨T, hTerr, hTdepth⟩ := exists_distTree_eq_distQueryComplexity (ε := 4 / 9) μ_unif htot
  have hTd : (T.depth : ℝ) < (1 / 2 : ℝ) * Real.sqrt n := by
    rw [hTdepth]; exact hlt
  have hsucc := tightRel_subcube_success_le hn T ∅ (fun _ => false) (by simpa using hTd)
  simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and,
    Finset.card_empty, Nat.sub_zero] at hsucc
  -- Compute `relDistError T μ_unif (tightRel n)`
  have herr_eq :
      relDistError T μ_unif (tightRel n) =
        1 - ((Finset.univ.filter fun z : Fin n → Bool => tightRel n z (T.eval z)).card : ℝ) /
          (2 : ℝ) ^ n := by
    rw [relDistError_eq]
    unfold StdSimplex.errorProb
    rw [Finsupp.sum_fintype _ _ (fun _ => by split_ifs <;> ring)]
    have hwt (z : Fin n → Bool) : μ_unif.weights z = ((2 : ℝ) ^ n)⁻¹ := by
      simp [μ_unif, PMF.toStdSimplex, PMF.uniformOfFintype_apply,
        Fintype.card_bool, Fintype.card_fin]
    have hpt0 (z : Fin n → Bool) :
        μ_unif.weights z * (if tightRel n z (T.eval z) then (0 : ℝ) else 1) =
          if tightRel n z (T.eval z) then 0 else ((2 : ℝ) ^ n)⁻¹ := by
      rw [hwt]; split_ifs <;> ring
    simp_rw [hpt0]
    have hsum :
        (∑ z : Fin n → Bool, if tightRel n z (T.eval z) then (0 : ℝ) else ((2 : ℝ) ^ n)⁻¹) +
        (∑ z : Fin n → Bool, if tightRel n z (T.eval z) then ((2 : ℝ) ^ n)⁻¹ else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ z : Fin n → Bool,
          (if tightRel n z (T.eval z) then (0 : ℝ) else ((2 : ℝ) ^ n)⁻¹) +
          (if tightRel n z (T.eval z) then ((2 : ℝ) ^ n)⁻¹ else 0) = ((2 : ℝ) ^ n)⁻¹ := by
        intro z; split_ifs <;> ring
      simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact mul_inv_cancel₀ (by positivity)
    have hsucc_sum :
        (∑ z : Fin n → Bool, if tightRel n z (T.eval z) then ((2 : ℝ) ^ n)⁻¹ else 0) =
          ((Finset.univ.filter fun z : Fin n → Bool => tightRel n z (T.eval z)).card : ℝ) /
            (2 : ℝ) ^ n := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    linarith
  have hfrac : ((Finset.univ.filter fun z : Fin n → Bool => tightRel n z (T.eval z)).card : ℝ) /
      (2 : ℝ) ^ n ≤ Real.exp (-(9 / 8 : ℝ)) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hexp := exp_neg_nine_eighths_lt
  have h49 : ((4 / 9 : ℝ≥0) : ℝ) = 4 / 9 := by norm_num
  linarith

/-! ### Claim 13(ii): `R_{1/3}(g₀) ∈ Ω(n)` -/

/-- Exact Pythagorean identity for Hellinger affinity on `{false, true}`:
`1 - α - β ≤ √(1 - (√((1 - α)β) + √(α(1 - β)))²)`. -/
private theorem one_sub_add_le_sqrt_one_sub_sq {α β B : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hB0 : 0 ≤ B)
    (hB : B ≤ Real.sqrt ((1 - α) * β) + Real.sqrt (α * (1 - β))) :
    1 - (α + β) ≤ Real.sqrt (1 - B ^ 2) := by
  set X := Real.sqrt ((1 - α) * β) + Real.sqrt (α * (1 - β))
  set Y := Real.sqrt ((1 - α) * (1 - β)) - Real.sqrt (α * β)
  have hpyth : X ^ 2 + Y ^ 2 = 1 := by
    dsimp only [X, Y]
    have h1 : Real.sqrt ((1 - α) * β) ^ 2 = (1 - α) * β :=
      Real.sq_sqrt (mul_nonneg (by linarith) hβ0)
    have h2 : Real.sqrt (α * (1 - β)) ^ 2 = α * (1 - β) :=
      Real.sq_sqrt (mul_nonneg hα0 (by linarith))
    have h3 : Real.sqrt ((1 - α) * (1 - β)) ^ 2 = (1 - α) * (1 - β) :=
      Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
    have h4 : Real.sqrt (α * β) ^ 2 = α * β :=
      Real.sq_sqrt (mul_nonneg hα0 hβ0)
    have hcross : Real.sqrt ((1 - α) * β) * Real.sqrt (α * (1 - β)) =
        Real.sqrt ((1 - α) * (1 - β)) * Real.sqrt (α * β) := by
      rw [← Real.sqrt_mul (mul_nonneg (by linarith) hβ0),
        ← Real.sqrt_mul (mul_nonneg (by linarith) (by linarith))]
      congr 1; ring
    nlinarith
  have hB2 : B ^ 2 ≤ X ^ 2 := by nlinarith
  have hY2 : Y ^ 2 ≤ 1 - B ^ 2 := by linarith
  have hsum_le : Real.sqrt ((1 - α) * (1 - β)) + Real.sqrt (α * β) ≤ 1 := by
    have ha : Real.sqrt ((1 - α) * (1 - β)) ≤ ((1 - α) + (1 - β)) / 2 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith [sq_nonneg ((1 - α) - (1 - β))]
    have hb : Real.sqrt (α * β) ≤ (α + β) / 2 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith [sq_nonneg (α - β)]
    linarith
  have hfact : 1 - (α + β) = Y * (Real.sqrt ((1 - α) * (1 - β)) + Real.sqrt (α * β)) := by
    dsimp only [Y]
    have h3 : Real.sqrt ((1 - α) * (1 - β)) ^ 2 = (1 - α) * (1 - β) :=
      Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
    have h4 : Real.sqrt (α * β) ^ 2 = α * β :=
      Real.sq_sqrt (mul_nonneg hα0 hβ0)
    nlinarith
  have hSnonneg : 0 ≤ Real.sqrt ((1 - α) * (1 - β)) + Real.sqrt (α * β) := by positivity
  by_cases hY0 : 0 ≤ Y
  · have hleY : 1 - (α + β) ≤ Y := by
      rw [hfact]
      nlinarith
    have hYle : Y ≤ Real.sqrt (1 - B ^ 2) := by
      rw [← Real.sqrt_sq hY0]
      exact Real.sqrt_le_sqrt hY2
    linarith
  · push Not at hY0
    have hneg : 1 - (α + β) ≤ 0 := by
      rw [hfact]
      exact mul_nonpos_of_nonpos_of_nonneg hY0.le hSnonneg
    exact hneg.trans (Real.sqrt_nonneg _)

/-- Conditional probability on a subcube `(Q, ρ)` under an i.i.d. coin product `PMF.pi (coin p)`
of the event `T.eval x = b`, defined directly by averaging over `Fin n \ Q`. -/
private noncomputable def coinSubcubeProb {n : ℕ} (p : I)
    (T : DecisionTree (Fin n) Bool) (b : Bool) (Q : Finset (Fin n)) (ρ : Fin n → Bool) : ℝ :=
  ∑ x : Fin n → Bool,
    (if (∀ i ∈ Q, x i = ρ i) ∧ T.eval x = b then
      ∏ i ∈ Finset.univ \ Q, (PMF.coin p (x i)).toReal
    else 0)

private theorem coinSubcubeProb_nonneg {n : ℕ} (p : I) (T : DecisionTree (Fin n) Bool)
    (b : Bool) (Q : Finset (Fin n)) (ρ : Fin n → Bool) :
    0 ≤ coinSubcubeProb p T b Q ρ := by
  unfold coinSubcubeProb
  exact Finset.sum_nonneg fun x _ => by
    split_ifs
    · exact Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
    · exact le_rfl

private theorem coinSubcubeProb_leaf {n : ℕ} (p : I) (v b : Bool)
    (Q : Finset (Fin n)) (ρ : Fin n → Bool) :
    coinSubcubeProb p (.leaf v) b Q ρ = if v = b then 1 else 0 := by
  unfold coinSubcubeProb
  by_cases hvb : v = b
  · simp only [DecisionTree.eval_leaf, hvb, ↓reduceIte, and_true]
    -- Reindex `x` matching `ρ` on `Q` by its restriction to `R = univ \ Q`
    set R : Finset (Fin n) := Finset.univ \ Q
    let e : (R → Bool) ≃ {x : Fin n → Bool // ∀ i ∈ Q, x i = ρ i} :=
      { toFun := fun y =>
          ⟨fun i => if hi : i ∈ R then y ⟨i, hi⟩ else ρ i, fun i hi => by
            have : i ∉ R := by simp [R, hi]
            simp [this]⟩
        invFun := fun x i => x.1 i.1
        left_inv := fun y => by funext ⟨i, hi⟩; simp [hi]
        right_inv := fun ⟨x, hx⟩ => by
          ext i
          by_cases hi : i ∈ R
          · simp [hi]
          · have hiQ : i ∈ Q := by simpa [R] using hi
            simp [hi, hx i hiQ] }
    calc ∑ x : Fin n → Bool,
          (if ∀ i ∈ Q, x i = ρ i then ∏ i ∈ R, (PMF.coin p (x i)).toReal else 0)
        = ∑ x : {x : Fin n → Bool // ∀ i ∈ Q, x i = ρ i},
            ∏ i ∈ R, (PMF.coin p (x.1 i)).toReal := by
          rw [← Finset.sum_filter]
          exact Finset.sum_subtype
            (Finset.univ.filter fun x : Fin n → Bool => ∀ i ∈ Q, x i = ρ i)
            (p := fun x : Fin n → Bool => ∀ i ∈ Q, x i = ρ i)
            (fun _ => by simp) (fun x => ∏ i ∈ R, (PMF.coin p (x i)).toReal)
      _ = ∑ y : R → Bool, ∏ i : R, (PMF.coin p (y i)).toReal := by
          rw [← e.sum_comp]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.prod_coe_sort R]
          refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => by simp [e, hi]
      _ = ∏ _i : R, ∑ c : Bool, (PMF.coin p c).toReal :=
          (Fintype.prod_sum (fun (_ : R) (c : Bool) => (PMF.coin p c).toReal)).symm
      _ = 1 := by
          refine Finset.prod_eq_one fun _ _ => ?_
          rw [Fintype.sum_bool, PMF.coin_apply_toReal, PMF.coin_apply_toReal]
          simp
  · simp only [DecisionTree.eval_leaf, hvb, and_false, ↓reduceIte, Finset.sum_const_zero]

private theorem coinSubcubeProb_node_notMem {n : ℕ} (p : I) (i : Fin n)
    (t₀ t₁ : DecisionTree (Fin n) Bool) (b : Bool) (Q : Finset (Fin n)) (ρ : Fin n → Bool)
    (hiQ : i ∉ Q) :
    coinSubcubeProb p (.node i t₀ t₁) b Q ρ =
      (1 - (p : ℝ)) * coinSubcubeProb p t₀ b (insert i Q) (Function.update ρ i false) +
        (p : ℝ) * coinSubcubeProb p t₁ b (insert i Q) (Function.update ρ i true) := by
  unfold coinSubcubeProb
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hiR : i ∈ Finset.univ \ Q := by simp [hiQ]
  have hsdiff : (Finset.univ \ Q).erase i = Finset.univ \ insert i Q := by
    ext j; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      true_and, not_or]
  have hprod_eq : ∏ j ∈ Finset.univ \ Q, (PMF.coin p (x j)).toReal =
      (PMF.coin p (x i)).toReal *
        ∏ j ∈ Finset.univ \ insert i Q, (PMF.coin p (x j)).toReal := by
    rw [← Finset.mul_prod_erase _ _ hiR, hsdiff]
  cases hxi : x i
  · have hfalse : (PMF.coin p false).toReal = 1 - (p : ℝ) := by
      simp [PMF.coin_apply_toReal]
    have hcond1 : ¬(∀ j ∈ insert i Q, x j = Function.update ρ i true j) := by
      intro h; have := h i (Finset.mem_insert_self i Q); simp [hxi] at this
    have hcond0 : (∀ j ∈ insert i Q, x j = Function.update ρ i false j) ↔
        (∀ j ∈ Q, x j = ρ j) := by
      constructor
      · intro h j hj
        have hne : j ≠ i := fun heq => hiQ (heq ▸ hj)
        simpa [hne] using h j (Finset.mem_insert_of_mem hj)
      · intro h j hj
        rcases Finset.mem_insert.mp hj with rfl | hjQ
        · simp [hxi]
        · have hne : j ≠ i := fun heq => hiQ (heq ▸ hjQ)
          simp [hne, h j hjQ]
    simp only [DecisionTree.eval_node, hxi, Bool.cond_false, hcond1, false_and, ↓reduceIte,
      mul_zero, add_zero, hcond0, hprod_eq, hfalse]
    split_ifs <;> ring
  · have htrue : (PMF.coin p true).toReal = (p : ℝ) := by
      simp [PMF.coin_apply_toReal]
    have hcond0 : ¬(∀ j ∈ insert i Q, x j = Function.update ρ i false j) := by
      intro h; have := h i (Finset.mem_insert_self i Q); simp [hxi] at this
    have hcond1 : (∀ j ∈ insert i Q, x j = Function.update ρ i true j) ↔
        (∀ j ∈ Q, x j = ρ j) := by
      constructor
      · intro h j hj
        have hne : j ≠ i := fun heq => hiQ (heq ▸ hj)
        simpa [hne] using h j (Finset.mem_insert_of_mem hj)
      · intro h j hj
        rcases Finset.mem_insert.mp hj with rfl | hjQ
        · simp [hxi]
        · have hne : j ≠ i := fun heq => hiQ (heq ▸ hjQ)
          simp [hne, h j hjQ]
    simp only [DecisionTree.eval_node, hxi, Bool.cond_true, hcond0, false_and, ↓reduceIte,
      mul_zero, zero_add, hcond1, hprod_eq, htrue]
    split_ifs <;> ring

private theorem coinSubcubeProb_hellinger_ge {n : ℕ} (p₀ p₁ : I)
    (T : DecisionTree (Fin n) Bool) (Q : Finset (Fin n)) (ρ : Fin n → Bool) :
    (Real.sqrt ((1 - (p₀ : ℝ)) * (1 - (p₁ : ℝ))) + Real.sqrt ((p₀ : ℝ) * (p₁ : ℝ))) ^ T.depth ≤
      Real.sqrt (coinSubcubeProb p₀ T false Q ρ * coinSubcubeProb p₁ T false Q ρ) +
        Real.sqrt (coinSubcubeProb p₀ T true Q ρ * coinSubcubeProb p₁ T true Q ρ) := by
  set c := Real.sqrt ((1 - (p₀ : ℝ)) * (1 - (p₁ : ℝ))) + Real.sqrt ((p₀ : ℝ) * (p₁ : ℝ))
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by
    have h1 : Real.sqrt ((1 - (p₀ : ℝ)) * (1 - (p₁ : ℝ))) ≤
        ((1 - (p₀ : ℝ)) + (1 - (p₁ : ℝ))) / 2 := by
      rw [Real.sqrt_le_left (by linarith [p₀.2.2, p₁.2.2])]
      nlinarith [sq_nonneg ((1 - (p₀ : ℝ)) - (1 - (p₁ : ℝ)))]
    have h2 : Real.sqrt ((p₀ : ℝ) * (p₁ : ℝ)) ≤ ((p₀ : ℝ) + (p₁ : ℝ)) / 2 := by
      rw [Real.sqrt_le_left (by linarith [p₀.2.1, p₁.2.1])]
      nlinarith [sq_nonneg ((p₀ : ℝ) - (p₁ : ℝ))]
    linarith
  induction T generalizing Q ρ with
  | leaf v =>
    cases v <;> simp [coinSubcubeProb_leaf]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.depth_node]
    by_cases hiQ : i ∈ Q
    · have hpow0 : c ^ (max t₀.depth t₁.depth + 1) ≤ c ^ t₀.depth :=
        pow_le_pow_of_le_one hc0 hc1 (by omega)
      have hpow1 : c ^ (max t₀.depth t₁.depth + 1) ≤ c ^ t₁.depth :=
        pow_le_pow_of_le_one hc0 hc1 (by omega)
      cases hρi : ρ i
      · have heq (p : I) (b : Bool) :
            coinSubcubeProb p (.node i t₀ t₁) b Q ρ = coinSubcubeProb p t₀ b Q ρ := by
          unfold coinSubcubeProb
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hxQ : ∀ j ∈ Q, x j = ρ j
          · have hxi : x i = false := (hxQ i hiQ).trans hρi
            simp [DecisionTree.eval_node, hxi]
          · simp [hxQ]
        rw [heq p₀ false, heq p₁ false, heq p₀ true, heq p₁ true]
        exact hpow0.trans (ih₀ Q ρ)
      · have heq (p : I) (b : Bool) :
            coinSubcubeProb p (.node i t₀ t₁) b Q ρ = coinSubcubeProb p t₁ b Q ρ := by
          unfold coinSubcubeProb
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hxQ : ∀ j ∈ Q, x j = ρ j
          · have hxi : x i = true := (hxQ i hiQ).trans hρi
            simp [DecisionTree.eval_node, hxi]
          · simp [hxQ]
        rw [heq p₀ false, heq p₁ false, heq p₀ true, heq p₁ true]
        exact hpow1.trans (ih₁ Q ρ)
    · rw [coinSubcubeProb_node_notMem p₀ i t₀ t₁ false Q ρ hiQ,
        coinSubcubeProb_node_notMem p₁ i t₀ t₁ false Q ρ hiQ,
        coinSubcubeProb_node_notMem p₀ i t₀ t₁ true Q ρ hiQ,
        coinSubcubeProb_node_notMem p₁ i t₀ t₁ true Q ρ hiQ]
      -- Cauchy-Schwarz: `√((a₀ x₀ + b₀ y₀)(a₁ x₁ + b₁ y₁)) ≥ √(a₀ a₁) √(x₀ x₁) + √(b₀ b₁) √(y₀ y₁)`
      have hcs (a₀ a₁ b₀ b₁ x₀ x₁ y₀ y₁ : ℝ)
          (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁)
          (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) (hy₀ : 0 ≤ y₀) (hy₁ : 0 ≤ y₁) :
          Real.sqrt (a₀ * a₁) * Real.sqrt (x₀ * x₁) +
            Real.sqrt (b₀ * b₁) * Real.sqrt (y₀ * y₁) ≤
            Real.sqrt ((a₀ * x₀ + b₀ * y₀) * (a₁ * x₁ + b₁ * y₁)) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        have h1 : (Real.sqrt (a₀ * a₁) * Real.sqrt (x₀ * x₁)) ^ 2 = a₀ * a₁ * (x₀ * x₁) := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have h2 : (Real.sqrt (b₀ * b₁) * Real.sqrt (y₀ * y₁)) ^ 2 = b₀ * b₁ * (y₀ * y₁) := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have h3 : (Real.sqrt (a₀ * a₁) * Real.sqrt (x₀ * x₁)) *
            (Real.sqrt (b₀ * b₁) * Real.sqrt (y₀ * y₁)) ≤
            (a₀ * x₀ * (b₁ * y₁) + b₀ * y₀ * (a₁ * x₁)) / 2 := by
          have hsq : ((Real.sqrt (a₀ * a₁) * Real.sqrt (x₀ * x₁)) *
              (Real.sqrt (b₀ * b₁) * Real.sqrt (y₀ * y₁))) ^ 2 =
              (a₀ * x₀ * (b₁ * y₁)) * (b₀ * y₀ * (a₁ * x₁)) := by
            rw [mul_pow, h1, h2]; ring
          have hprod_le : (a₀ * x₀ * (b₁ * y₁)) * (b₀ * y₀ * (a₁ * x₁)) ≤
              ((a₀ * x₀ * (b₁ * y₁) + b₀ * y₀ * (a₁ * x₁)) / 2) ^ 2 := by
            nlinarith [sq_nonneg (a₀ * x₀ * (b₁ * y₁) - b₀ * y₀ * (a₁ * x₁))]
          nlinarith [show 0 ≤ (Real.sqrt (a₀ * a₁) * Real.sqrt (x₀ * x₁)) *
              (Real.sqrt (b₀ * b₁) * Real.sqrt (y₀ * y₁)) by positivity,
            show 0 ≤ (a₀ * x₀ * (b₁ * y₁) + b₀ * y₀ * (a₁ * x₁)) / 2 by positivity]
        nlinarith
      have hf := hcs (1 - p₀) (1 - p₁) p₀ p₁
        (coinSubcubeProb p₀ t₀ false (insert i Q) (Function.update ρ i false))
        (coinSubcubeProb p₁ t₀ false (insert i Q) (Function.update ρ i false))
        (coinSubcubeProb p₀ t₁ false (insert i Q) (Function.update ρ i true))
        (coinSubcubeProb p₁ t₁ false (insert i Q) (Function.update ρ i true))
        (sub_nonneg.mpr p₀.2.2) (sub_nonneg.mpr p₁.2.2) p₀.2.1 p₁.2.1
        (coinSubcubeProb_nonneg _ _ _ _ _) (coinSubcubeProb_nonneg _ _ _ _ _)
        (coinSubcubeProb_nonneg _ _ _ _ _) (coinSubcubeProb_nonneg _ _ _ _ _)
      have ht := hcs (1 - p₀) (1 - p₁) p₀ p₁
        (coinSubcubeProb p₀ t₀ true (insert i Q) (Function.update ρ i false))
        (coinSubcubeProb p₁ t₀ true (insert i Q) (Function.update ρ i false))
        (coinSubcubeProb p₀ t₁ true (insert i Q) (Function.update ρ i true))
        (coinSubcubeProb p₁ t₁ true (insert i Q) (Function.update ρ i true))
        (sub_nonneg.mpr p₀.2.2) (sub_nonneg.mpr p₁.2.2) p₀.2.1 p₁.2.1
        (coinSubcubeProb_nonneg _ _ _ _ _) (coinSubcubeProb_nonneg _ _ _ _ _)
        (coinSubcubeProb_nonneg _ _ _ _ _) (coinSubcubeProb_nonneg _ _ _ _ _)
      have h0 := ih₀ (insert i Q) (Function.update ρ i false)
      have h1 := ih₁ (insert i Q) (Function.update ρ i true)
      have hp0 : c ^ max t₀.depth t₁.depth ≤ c ^ t₀.depth :=
        pow_le_pow_of_le_one hc0 hc1 (le_max_left _ _)
      have hp1 : c ^ max t₀.depth t₁.depth ≤ c ^ t₁.depth :=
        pow_le_pow_of_le_one hc0 hc1 (le_max_right _ _)
      have hq_nonneg : 0 ≤ Real.sqrt ((1 - (p₀ : ℝ)) * (1 - (p₁ : ℝ))) := by positivity
      have hp_nonneg : 0 ≤ Real.sqrt ((p₀ : ℝ) * (p₁ : ℝ)) := by positivity
      calc c ^ (max t₀.depth t₁.depth + 1)
          = c * c ^ max t₀.depth t₁.depth := by rw [pow_succ, mul_comm]
        _ = Real.sqrt ((1 - (p₀ : ℝ)) * (1 - (p₁ : ℝ))) * c ^ max t₀.depth t₁.depth +
            Real.sqrt ((p₀ : ℝ) * (p₁ : ℝ)) * c ^ max t₀.depth t₁.depth := by ring
        _ ≤ Real.sqrt ((1 - (p₀ : ℝ)) * (1 - (p₁ : ℝ))) * c ^ t₀.depth +
            Real.sqrt ((p₀ : ℝ) * (p₁ : ℝ)) * c ^ t₁.depth :=
            add_le_add (mul_le_mul_of_nonneg_left hp0 hq_nonneg)
              (mul_le_mul_of_nonneg_left hp1 hp_nonneg)
        _ ≤ Real.sqrt ((1 - (p₀ : ℝ)) * (1 - (p₁ : ℝ))) *
              (Real.sqrt (coinSubcubeProb p₀ t₀ false (insert i Q) (Function.update ρ i false) *
                  coinSubcubeProb p₁ t₀ false (insert i Q) (Function.update ρ i false)) +
               Real.sqrt (coinSubcubeProb p₀ t₀ true (insert i Q) (Function.update ρ i false) *
                  coinSubcubeProb p₁ t₀ true (insert i Q) (Function.update ρ i false))) +
            Real.sqrt ((p₀ : ℝ) * (p₁ : ℝ)) *
              (Real.sqrt (coinSubcubeProb p₀ t₁ false (insert i Q) (Function.update ρ i true) *
                  coinSubcubeProb p₁ t₁ false (insert i Q) (Function.update ρ i true)) +
               Real.sqrt (coinSubcubeProb p₀ t₁ true (insert i Q) (Function.update ρ i true) *
                  coinSubcubeProb p₁ t₁ true (insert i Q) (Function.update ρ i true))) :=
            add_le_add (mul_le_mul_of_nonneg_left h0 hq_nonneg)
              (mul_le_mul_of_nonneg_left h1 hp_nonneg)
        _ ≤ _ := by linarith

/-- **Claim 13(ii)**: for every `n ≥ 100`, `R_{1/3}(g₀) ≥ n / 1000`. -/
theorem claim13_ii {n : ℕ} (hn : 100 ≤ n) :
    (n : ℝ) / 1000 ≤ (randQueryComplexity (1 / 3 : ℝ≥0) (tightFun n).toRel : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqrt10 : (10 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (100 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set δ : ℝ := 3 / Real.sqrt n
  have hδ0 : 0 < δ := by positivity
  have hδ_le : δ ≤ 3 / 10 := by
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let p₀ : I := ⟨1 / 2 - δ, by linarith, by linarith⟩
  let p₁ : I := ⟨1 / 2 + δ, by linarith, by linarith⟩
  let P₀ : PMF (Fin n → Bool) := PMF.pi fun _ => PMF.coin p₀
  let P₁ : PMF (Fin n → Bool) := PMF.pi fun _ => PMF.coin p₁
  let μ : StdSimplex ℝ (Fin n → Bool) :=
    simplexMix2 (1 / 2) (by norm_num) (by norm_num) (PMF.toStdSimplex P₀) (PMF.toStdSimplex P₁)
  -- Helper: mass outside `g₀⁻¹(0)` under `P₀` is `≤ exp(-8) ≤ 1/256`
  have hbad0 : (∑ x : Fin n → Bool,
      if tightFun n x = some false then (0 : ℝ) else (P₀ x).toReal) ≤ 1 / 256 := by
    have hsub : {x : Fin n → Bool | tightFun n x ≠ some false} ⊆
        {x : Fin n → Bool |
          (∑ _i : Fin n, ∑ a : Bool, (PMF.coin p₀ a).toReal * (if a then (1 : ℝ) else 0)) +
            (Fintype.card (Fin n) : ℝ) * (2 / Real.sqrt n) ≤
              ∑ i : Fin n, if x i then (1 : ℝ) else 0} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      have hgt : (n : ℝ) / 2 - Real.sqrt n < (hammingWeight x : ℝ) := by
        by_contra hle; push Not at hle
        exact hx (by unfold tightFun; rw [ite_eq_left hle])
      have hsum_x : (∑ i : Fin n, if x i then (1 : ℝ) else 0) = (hammingWeight x : ℝ) := by
        simp [hammingWeight, Finset.sum_boole]
      have hmean : (∑ _i : Fin n, ∑ a : Bool, (PMF.coin p₀ a).toReal *
          (if a then (1 : ℝ) else 0)) = (n : ℝ) * (1 / 2 - δ) := by
        simp [PMF.coin_apply_toReal, p₀]; ring
      rw [hsum_x, hmean, Fintype.card_fin]
      have hmul : (n : ℝ) * (2 / Real.sqrt n) = 2 * Real.sqrt n := by
        field_simp [show Real.sqrt n ≠ 0 by positivity]
        rw [Real.sq_sqrt (by positivity)]
      have hmul3 : (n : ℝ) * δ = 3 * Real.sqrt n := by
        dsimp only [δ]
        field_simp [show Real.sqrt n ≠ 0 by positivity]
        rw [Real.sq_sqrt (by positivity)]
      linarith
    have hhoeff := Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul
      (fun _ : Fin n => PMF.coin p₀) (fun _ a => if a then (1 : ℝ) else 0)
      (fun _ a _ => by split_ifs <;> norm_num) (γ := 2 / Real.sqrt n) (by positivity)
    have houter : (∑ x : Fin n → Bool,
        if tightFun n x = some false then (0 : ℝ) else (P₀ x).toReal) =
        (P₀.toOuterMeasure {x | tightFun n x ≠ some false}).toReal := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ => by
        simp only [Set.indicator]; split_ifs
        · exact PMF.apply_ne_top _ _
        · exact ENNReal.zero_ne_top]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : tightFun n x = some false <;> simp [Set.indicator, h]
    rw [houter]
    have hne_top0 (s : Set (Fin n → Bool)) : P₀.toOuterMeasure s ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      rw [PMF.toOuterMeasure_apply]
      exact (tsum_le_tsum (fun x => Set.indicator_le_self _ _ x)).trans_eq P₀.tsum_coe
    have hmono : (P₀.toOuterMeasure {x | tightFun n x ≠ some false}).toReal ≤
        (P₀.toOuterMeasure {x |
          (∑ _i : Fin n, ∑ a : Bool, (PMF.coin p₀ a).toReal * (if a then (1 : ℝ) else 0)) +
            (Fintype.card (Fin n) : ℝ) * (2 / Real.sqrt n) ≤
              ∑ i : Fin n, if x i then (1 : ℝ) else 0}).toReal :=
      ENNReal.toReal_mono (hne_top0 _) (P₀.toOuterMeasure.mono hsub)
    have hexp : -2 * (Fintype.card (Fin n) : ℝ) * (2 / Real.sqrt n) ^ 2 = -8 := by
      rw [Fintype.card_fin, div_pow, Real.sq_sqrt (by positivity)]
      field_simp [hn_pos.ne']
      ring
    rw [hexp] at hhoeff
    exact (hmono.trans hhoeff).trans exp_neg_eight_le
  -- Mass outside `g₀⁻¹(1)` under `P₁` is `≤ exp(-8) ≤ 1/256`
  have hbad1 : (∑ x : Fin n → Bool,
      if tightFun n x = some true then (0 : ℝ) else (P₁ x).toReal) ≤ 1 / 256 := by
    have hsub : {x : Fin n → Bool | tightFun n x ≠ some true} ⊆
        {x : Fin n → Bool |
          ∑ i : Fin n, (if x i then (1 : ℝ) else 0) ≤
            (∑ _i : Fin n, ∑ a : Bool, (PMF.coin p₁ a).toReal * (if a then (1 : ℝ) else 0)) -
              (Fintype.card (Fin n) : ℝ) * (2 / Real.sqrt n)} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      have hlt : (hammingWeight x : ℝ) < (n : ℝ) / 2 + Real.sqrt n := by
        by_contra hge; push Not at hge
        have hnot0 : ¬((hammingWeight x : ℝ) ≤ (n : ℝ) / 2 - Real.sqrt n) := by linarith
        exact hx (by unfold tightFun; rw [ite_eq_right hnot0, ite_eq_left hge])
      have hsum_x : (∑ i : Fin n, if x i then (1 : ℝ) else 0) = (hammingWeight x : ℝ) := by
        simp [hammingWeight, Finset.sum_boole]
      have hmean : (∑ _i : Fin n, ∑ a : Bool, (PMF.coin p₁ a).toReal *
          (if a then (1 : ℝ) else 0)) = (n : ℝ) * (1 / 2 + δ) := by
        simp [PMF.coin_apply_toReal, p₁]; ring
      rw [hsum_x, hmean, Fintype.card_fin]
      have hmul : (n : ℝ) * (2 / Real.sqrt n) = 2 * Real.sqrt n := by
        field_simp [show Real.sqrt n ≠ 0 by positivity]
        rw [Real.sq_sqrt (by positivity)]
      have hmul3 : (n : ℝ) * δ = 3 * Real.sqrt n := by
        dsimp only [δ]
        field_simp [show Real.sqrt n ≠ 0 by positivity]
        rw [Real.sq_sqrt (by positivity)]
      linarith
    have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul
      (fun _ : Fin n => PMF.coin p₁) (fun _ a => if a then (1 : ℝ) else 0)
      (fun _ a _ => by split_ifs <;> norm_num) (γ := 2 / Real.sqrt n) (by positivity)
    have houter : (∑ x : Fin n → Bool,
        if tightFun n x = some true then (0 : ℝ) else (P₁ x).toReal) =
        (P₁.toOuterMeasure {x | tightFun n x ≠ some true}).toReal := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ => by
        simp only [Set.indicator]; split_ifs
        · exact PMF.apply_ne_top _ _
        · exact ENNReal.zero_ne_top]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : tightFun n x = some true <;> simp [Set.indicator, h]
    rw [houter]
    have hne_top1 (s : Set (Fin n → Bool)) : P₁.toOuterMeasure s ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      rw [PMF.toOuterMeasure_apply]
      exact (tsum_le_tsum (fun x => Set.indicator_le_self _ _ x)).trans_eq P₁.tsum_coe
    have hmono : (P₁.toOuterMeasure {x | tightFun n x ≠ some true}).toReal ≤
        (P₁.toOuterMeasure {x |
          ∑ i : Fin n, (if x i then (1 : ℝ) else 0) ≤
            (∑ _i : Fin n, ∑ a : Bool, (PMF.coin p₁ a).toReal * (if a then (1 : ℝ) else 0)) -
              (Fintype.card (Fin n) : ℝ) * (2 / Real.sqrt n)}).toReal :=
      ENNReal.toReal_mono (hne_top1 _) (P₁.toOuterMeasure.mono hsub)
    have hexp : -2 * (Fintype.card (Fin n) : ℝ) * (2 / Real.sqrt n) ^ 2 = -8 := by
      rw [Fintype.card_fin, div_pow, Real.sq_sqrt (by positivity)]
      field_simp [hn_pos.ne']
      ring
    rw [hexp] at hhoeff
    exact (hmono.trans hhoeff).trans exp_neg_eight_le
  -- Now apply Yao's minimax on `μ`
  have hdist_le : (distQueryComplexity (1 / 3 : ℝ≥0) μ (tightFun n).toRel : ℝ) ≤
      (randQueryComplexity (1 / 3 : ℝ≥0) (tightFun n).toRel : ℝ) :=
    Nat.cast_le.mpr (distQueryComplexity_le_randQueryComplexity (1 / 3 : ℝ≥0) μ
      (PartialBoolFun.toRel_total (tightFun n)))
  refine le_trans ?_ hdist_le
  by_contra hlt
  push Not at hlt
  obtain ⟨T, hTerr, hTdepth⟩ := exists_distTree_eq_distQueryComplexity (ε := 1 / 3) μ
    (PartialBoolFun.toRel_total (tightFun n))
  have hTd : (T.depth : ℝ) < (n : ℝ) / 1000 := by rw [hTdepth]; exact hlt
  -- Connect `coinSubcubeProb p T b ∅ _` with `P_b(T = b)`
  have hprob_eq (p : I) (b : Bool) :
      coinSubcubeProb p T b ∅ (fun _ => false) =
        ∑ x : Fin n → Bool,
          if T.eval x = b then (PMF.pi (fun _ => PMF.coin p) x).toReal else 0 := by
    unfold coinSubcubeProb
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and, Finset.sdiff_empty,
      PMF.pi_apply, ENNReal.toReal_prod]
  set α := coinSubcubeProb p₀ T true ∅ (fun _ => false)
  set β := coinSubcubeProb p₁ T false ∅ (fun _ => false)
  have hsum_prob (p : I) :
      coinSubcubeProb p T false ∅ (fun _ => false) +
        coinSubcubeProb p T true ∅ (fun _ => false) = 1 := by
    rw [hprob_eq, hprob_eq, ← Finset.sum_add_distrib]
    have hpt (x : Fin n → Bool) :
        (if T.eval x = false then (PMF.pi (fun _ => PMF.coin p) x).toReal else 0) +
        (if T.eval x = true then (PMF.pi (fun _ => PMF.coin p) x).toReal else 0) =
          (PMF.pi (fun _ => PMF.coin p) x).toReal := by
      cases T.eval x <;> simp
    simp_rw [hpt]
    exact PMF.sum_toReal _
  have hα0 : 0 ≤ α := coinSubcubeProb_nonneg _ _ _ _ _
  have hβ0 : 0 ≤ β := coinSubcubeProb_nonneg _ _ _ _ _
  have hα1 : α ≤ 1 := by
    linarith [hsum_prob p₀, coinSubcubeProb_nonneg p₀ T false ∅ (fun _ => false)]
  have hβ1 : β ≤ 1 := by
    linarith [hsum_prob p₁, coinSubcubeProb_nonneg p₁ T true ∅ (fun _ => false)]
  have hcompl0 : coinSubcubeProb p₀ T false ∅ (fun _ => false) = 1 - α := by linarith [hsum_prob p₀]
  have hcompl1 : coinSubcubeProb p₁ T true ∅ (fun _ => false) = 1 - β := by linarith [hsum_prob p₁]
  -- Hellinger affinity lower bound
  have hhell := coinSubcubeProb_hellinger_ge p₀ p₁ T ∅ (fun _ => false)
  rw [hcompl0, hcompl1] at hhell
  -- Compute `c = √((1-p₀)(1-p₁)) + √(p₀ p₁) = √(1 - 4δ²) ≥ 1 - 36/n`
  have hc_ge : 1 - 36 / (n : ℝ) ≤
      Real.sqrt ((1 - (p₀ : ℝ)) * (1 - (p₁ : ℝ))) + Real.sqrt ((p₀ : ℝ) * (p₁ : ℝ)) := by
    have hprod : (1 - (p₀ : ℝ)) * (1 - (p₁ : ℝ)) = 1 / 4 - 9 / (n : ℝ) := by
      dsimp only [p₀, p₁, δ]
      have : (3 / Real.sqrt n) ^ 2 = 9 / (n : ℝ) := by
        rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
      nlinarith
    have hprod' : (p₀ : ℝ) * (p₁ : ℝ) = 1 / 4 - 9 / (n : ℝ) := by
      dsimp only [p₀, p₁, δ]
      have : (3 / Real.sqrt n) ^ 2 = 9 / (n : ℝ) := by
        rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
      nlinarith
    rw [hprod, hprod']
    have hn100 : (100 : ℝ) ≤ n := by exact_mod_cast hn
    have hle : (1 / 2 - 18 / (n : ℝ)) ^ 2 ≤ 1 / 4 - 9 / (n : ℝ) := by
      have hsq1 : (18 / (n : ℝ)) ^ 2 ≤ 9 / (n : ℝ) := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hexp : (1 / 2 - 18 / (n : ℝ)) ^ 2 =
          1 / 4 - 18 / (n : ℝ) + (18 / (n : ℝ)) ^ 2 := by ring
      have h2 : (18 : ℝ) / n = 2 * (9 / n) := by ring
      linarith
    have hsq : 1 / 2 - 18 / (n : ℝ) ≤ Real.sqrt (1 / 4 - 9 / (n : ℝ)) :=
      Real.le_sqrt_of_sq_le hle
    have h36 : (36 : ℝ) / n = 2 * (18 / n) := by ring
    linarith
  have hB_ge : (964 / 1000 : ℝ) ≤
      (Real.sqrt ((1 - (p₀ : ℝ)) * (1 - (p₁ : ℝ))) +
        Real.sqrt ((p₀ : ℝ) * (p₁ : ℝ))) ^ T.depth := by
    have hn100 : (100 : ℝ) ≤ n := by exact_mod_cast hn
    have hbase_nn : 0 ≤ 1 - 36 / (n : ℝ) := by
      rw [sub_nonneg, div_le_one hn_pos]; linarith
    have hpow := pow_le_pow_left₀ hbase_nn hc_ge T.depth
    have hbern := one_add_mul_le_pow (a := -(36 / (n : ℝ))) (by linarith) T.depth
    have hlin : (964 / 1000 : ℝ) ≤ 1 + (T.depth : ℝ) * -(36 / (n : ℝ)) := by
      have : (T.depth : ℝ) * (36 / (n : ℝ)) < 36 / 1000 := by
        rw [mul_div_assoc', div_lt_iff₀ hn_pos]; linarith
      linarith
    have heq : 1 + -(36 / (n : ℝ)) = 1 - 36 / (n : ℝ) := by ring
    rw [heq] at hbern
    linarith
  have hpyth := one_sub_add_le_sqrt_one_sub_sq hα0 hα1 hβ0 hβ1 (by norm_num) (hB_ge.trans hhell)
  have hsqrt_lt : Real.sqrt (1 - (964 / 1000 : ℝ) ^ 2) < 3 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hαβ_gt : (7 / 10 : ℝ) < α + β := by linarith
  -- Lower bound `relDistError T μ (tightFun n).toRel` by `(α + β) / 2 - 1 / 256`
  have herr_ge : (α + β) / 2 - 1 / 256 ≤ relDistError T μ (tightFun n).toRel := by
    classical
    have hsplit_err :
        relDistError T μ (tightFun n).toRel =
          (1 / 2 : ℝ) * (∑ x : Fin n → Bool,
            if (tightFun n).toRel x (T.eval x) then 0 else (P₀ x).toReal) +
          (1 / 2 : ℝ) * (∑ x : Fin n → Bool,
            if (tightFun n).toRel x (T.eval x) then 0 else (P₁ x).toReal) := by
      have heq_exp :
          relDistError T μ (tightFun n).toRel =
            simplexExpect μ fun x => if (tightFun n).toRel x (T.eval x) then 0 else 1 := rfl
      rw [heq_exp]
      dsimp only [μ]
      rw [simplexExpect_mix2]
      have hpmf (P : PMF (Fin n → Bool)) :
          simplexExpect (PMF.toStdSimplex P)
              (fun x => if (tightFun n).toRel x (T.eval x) then 0 else 1) =
            ∑ x : Fin n → Bool, if (tightFun n).toRel x (T.eval x) then 0 else (P x).toReal := by
        rw [simplexExpect_eq, Finsupp.sum_fintype _ _ fun _ => zero_mul _]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [PMF.toStdSimplex]
      rw [hpmf P₀, hpmf P₁]
      ring
    have h0_ge : α - 1 / 256 ≤
        ∑ x : Fin n → Bool, if (tightFun n).toRel x (T.eval x) then 0 else (P₀ x).toReal := by
      have hle : α ≤ (∑ x : Fin n → Bool,
            if (tightFun n).toRel x (T.eval x) then 0 else (P₀ x).toReal) +
          (∑ x : Fin n → Bool, if tightFun n x = some false then 0 else (P₀ x).toReal) := by
        dsimp only [α]
        rw [hprob_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        change (if T.eval x = true then (P₀ x).toReal else 0) ≤ _
        have hnn : 0 ≤ (P₀ x).toReal := ENNReal.toReal_nonneg
        cases hT : T.eval x
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have h1 : 0 ≤ if (tightFun n).toRel x false then (0 : ℝ) else (P₀ x).toReal := by
            by_cases h : (tightFun n).toRel x false <;> simp [h, hnn]
          have h2 : 0 ≤ if tightFun n x = some false then (0 : ℝ) else (P₀ x).toReal := by
            by_cases h : tightFun n x = some false <;> simp [h, hnn]
          linarith
        · by_cases hg : tightFun n x = some false
          · have hnr : ¬ (tightFun n).toRel x true := by
              simp [(tightFun n).toRel_of_some hg]
            simp [hg, hnr]
          · simp only [↓reduceIte, hg]
            have h1 : 0 ≤ if (tightFun n).toRel x true then (0 : ℝ) else (P₀ x).toReal := by
              by_cases h : (tightFun n).toRel x true <;> simp [h, hnn]
            linarith
      linarith
    have h1_ge : β - 1 / 256 ≤
        ∑ x : Fin n → Bool, if (tightFun n).toRel x (T.eval x) then 0 else (P₁ x).toReal := by
      have hle : β ≤ (∑ x : Fin n → Bool,
            if (tightFun n).toRel x (T.eval x) then 0 else (P₁ x).toReal) +
          (∑ x : Fin n → Bool, if tightFun n x = some true then 0 else (P₁ x).toReal) := by
        dsimp only [β]
        rw [hprob_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        change (if T.eval x = false then (P₁ x).toReal else 0) ≤ _
        have hnn : 0 ≤ (P₁ x).toReal := ENNReal.toReal_nonneg
        cases hT : T.eval x
        · by_cases hg : tightFun n x = some true
          · have hnr : ¬ (tightFun n).toRel x false := by
              simp [(tightFun n).toRel_of_some hg]
            simp [hg, hnr]
          · simp only [↓reduceIte, hg]
            have h1 : 0 ≤ if (tightFun n).toRel x false then (0 : ℝ) else (P₁ x).toReal := by
              by_cases h : (tightFun n).toRel x false <;> simp [h, hnn]
            linarith
        · simp only [Bool.true_eq_false, ↓reduceIte]
          have h1 : 0 ≤ if (tightFun n).toRel x true then (0 : ℝ) else (P₁ x).toReal := by
            by_cases h : (tightFun n).toRel x true <;> simp [h, hnn]
          have h2 : 0 ≤ if tightFun n x = some true then (0 : ℝ) else (P₁ x).toReal := by
            by_cases h : tightFun n x = some true <;> simp [h, hnn]
          linarith
      linarith
    rw [hsplit_err]
    linarith
  have h13 : ((1 / 3 : ℝ≥0) : ℝ) = 1 / 3 := by norm_num
  linarith

end Papers.lipics_icalp_2019_64

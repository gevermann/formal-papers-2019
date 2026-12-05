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

public import Papers.lipics_icalp_2019_64.TightnessDiscrepancy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Lower Bound on `R_ε(f₀ ∘ g₀^n)` (Disproof of Literal Claim 13(iii))

Building on the KL, binomial-ratio, and stopped-discrepancy bounds in `TightnessDiscrepancy.lean`,
this module proves:
- `tightComp_dist_err_ge`: for every `n ≥ 64`, there exists a fixed-weight distribution `μ` on
  `(g₀⁻¹(0) ∪ g₀⁻¹(1))^n` such that every deterministic decision tree `T` of depth
  `q ≤ n √n / 32` satisfies `relDistError T μ (f₀ ∘ g₀^n) ≥ (1 / 8) · exp(-2880 · q / n)`.
- `claim13_iii_disproof`: for every constant `C > 0`, there exist `ε ∈ (0, 1/3]` and `N` such that
  for all `n ≥ N`, `C · n · √(log(1 / ε)) < R_ε(f₀ ∘ g₀^n)`.
-/

public section

open scoped BigOperators NNReal ENNReal
open Cslib Convexity Probability

namespace Papers.lipics_icalp_2019_64

/-! ### Part 4: Uniform fixed-weight distribution `Ω` and leaf error lower bound -/

/-- Valid fixed-weight block inputs agreeing with `ρ` on `Q`. -/
private def omegaSubcube (n w₀ : ℕ) (Q : Finset (Fin n × Fin n)) (ρ : Fin n × Fin n → Bool) :
    Finset (Fin n × Fin n → Bool) :=
  Finset.univ.filter fun x =>
    (∀ i, hammingWeight (fun j => x (i, j)) = w₀ ∨ hammingWeight (fun j => x (i, j)) = n - w₀) ∧
    (∀ q ∈ Q, x q = ρ q)

/-- Outer bitstring `z(x) : Fin n → Bool` determined by each block's Hamming weight. -/
private def zOfX (n w₀ : ℕ) (x : Fin n × Fin n → Bool) : Fin n → Bool :=
  fun i => decide (hammingWeight (fun j => x (i, j)) = n - w₀)

private theorem card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x; by_cases hx : p x <;> simp [hx]
  · rw [Finset.disjoint_filter]; intro x _ h1 h2; exact h2 h1

/-- Leaf error lower bound on `omegaSubcube n w₀ Q ρ`: whenever `Q.card ≤ n √n / 32`,
at least `(1 / 4) · exp(-(144 / n) · totalPhi n Q ρ)` fraction of inputs in the leaf fail
`composeRel (tightRel n) (tightFun n) x s`. -/
private theorem leaf_error_lower_bound {n w₀ : ℕ} (hn : 64 ≤ n)
    (hw₀_le : (w₀ : ℝ) ≤ (n : ℝ) / 2 - Real.sqrt n)
    (hw₀_ge : (n : ℝ) / 2 - Real.sqrt n - 1 ≤ (w₀ : ℝ))
    (Q : Finset (Fin n × Fin n)) (ρ : Fin n × Fin n → Bool)
    (hQ : (Q.card : ℝ) ≤ (n : ℝ) * Real.sqrt n / 32) (s : Fin n → Bool)
    [∀ x s, Decidable (composeRel (tightRel n) (tightFun n) x s)] :
    ((omegaSubcube n w₀ Q ρ).card : ℝ) *
        ((1 / 4 : ℝ) * Real.exp (-(144 / (n : ℝ)) * totalPhi n Q ρ)) ≤
      ∑ x ∈ omegaSubcube n w₀ Q ρ,
        if composeRel (tightRel n) (tightFun n) x s then (0 : ℝ) else 1 := by
  classical
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqrt_ge8 : (8 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (64 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hw₀_le_n : w₀ ≤ n := by
    have : (w₀ : ℝ) ≤ n := by linarith [Real.sqrt_nonneg n]
    exact_mod_cast this
  have hw₀_lt_w₁ : w₀ < n - w₀ := by
    have hcast : ((n - w₀ : ℕ) : ℝ) = (n : ℝ) - (w₀ : ℝ) := Nat.cast_sub hw₀_le_n
    have : (w₀ : ℝ) < ((n - w₀ : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  -- Every `x ∈ omegaSubcube` maps cleanly under `tightFun n` to `zOfX n w₀ x`
  have htight_eq (x : Fin n × Fin n → Bool) (hx : x ∈ omegaSubcube n w₀ Q ρ) :
      composeRel (tightRel n) (tightFun n) x s ↔ tightRel n (zOfX n w₀ x) s := by
    have hgx (i : Fin n) : tightFun n (fun j => x (i, j)) = some (zOfX n w₀ x i) := by
      rw [tightFun_eq]
      dsimp only [zOfX]
      rcases (Finset.mem_filter.mp hx).2.1 i with h0 | h1
      · have hne : hammingWeight (fun j => x (i, j)) ≠ n - w₀ := by omega
        have hle : (hammingWeight (fun j => x (i, j)) : ℝ) ≤ (n : ℝ) / 2 - Real.sqrt n := by
          rw [h0]; exact hw₀_le
        simp [hle, hne]
      · have hcast : ((n - w₀ : ℕ) : ℝ) = (n : ℝ) - (w₀ : ℝ) := Nat.cast_sub hw₀_le_n
        have hge : (n : ℝ) / 2 + Real.sqrt n ≤ ((n - w₀ : ℕ) : ℝ) := by rw [hcast]; linarith
        have hnotle : ¬ ((n - w₀ : ℕ) : ℝ) ≤ (n : ℝ) / 2 - Real.sqrt n := by linarith
        simp [h1, hge, hnotle]
    constructor
    · intro hcomp; exact hcomp (zOfX n w₀ x) hgx
    · intro ht z' hz'
      have : z' = zOfX n w₀ x := funext fun i => Option.some.inj ((hz' i).symm.trans (hgx i))
      exact this ▸ ht
  -- Partition `omegaSubcube` by `z = zOfX n w₀ x`
  have hfiber (z : Fin n → Bool) :
      (omegaSubcube n w₀ Q ρ).filter (fun x => zOfX n w₀ x = z) = prodSubcube n w₀ z Q ρ := by
    ext x
    simp only [omegaSubcube, mem_prodSubcube, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hw, hq⟩, hz⟩
      refine ⟨fun i => ?_, hq⟩
      have hzi : decide (hammingWeight (fun j => x (i, j)) = n - w₀) = z i := congrFun hz i
      rcases hw i with h0 | h1
      · have hne : hammingWeight (fun j => x (i, j)) ≠ n - w₀ := by omega
        simp only [hne, decide_false] at hzi
        simp [← hzi, h0]
      · simp only [h1, decide_true] at hzi
        simp [← hzi, h1]
    · rintro ⟨hw, hq⟩
      refine ⟨⟨fun i => ?_, hq⟩, funext fun i => ?_⟩
      · cases hzi : z i <;> [left; right] <;> simpa [hzi] using hw i
      · cases hzi : z i
        · have h0 := hw i; simp only [hzi, Bool.false_eq_true, ↓reduceIte] at h0
          have hne : hammingWeight (fun j => x (i, j)) ≠ n - w₀ := by omega
          simp only [zOfX, decide_eq_false_iff_not]; exact hne
        · have h1 := hw i; simp only [hzi, ↓reduceIte] at h1
          simp only [zOfX, decide_eq_true_eq]; exact h1
  set c0 : Fin n → ℝ := fun i => (singleCount n w₀ (blockQ Q i) (fun j => ρ (i, j)) : ℝ)
  set c1 : Fin n → ℝ := fun i => (singleCount n (n - w₀) (blockQ Q i) (fun j => ρ (i, j)) : ℝ)
  have hcard_z (z : Fin n → Bool) :
      ((prodSubcube n w₀ z Q ρ).card : ℝ) = ∏ i : Fin n, if z i then c1 i else c0 i := by
    rw [card_prodSubcube, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ => by cases z i <;> simp [c0, c1]
  have hcard_tot :
      ((omegaSubcube n w₀ Q ρ).card : ℝ) = ∑ z : Fin n → Bool, ∏ i : Fin n,
        if z i then c1 i else c0 i := by
    have hsum_nat : (omegaSubcube n w₀ Q ρ).card =
        ∑ z : Fin n → Bool, ((omegaSubcube n w₀ Q ρ).filter fun x => zOfX n w₀ x = z).card :=
      Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
    rw [hsum_nat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun z _ => by rw [hfiber z, hcard_z z]
  have hsum_err :
      (∑ x ∈ omegaSubcube n w₀ Q ρ,
        if composeRel (tightRel n) (tightFun n) x s then (0 : ℝ) else 1) =
      ∑ z : Fin n → Bool, (∏ i : Fin n, if z i then c1 i else c0 i) *
        (if tightRel n z s then (0 : ℝ) else 1) := by
    have h1 : (∑ x ∈ omegaSubcube n w₀ Q ρ,
          if composeRel (tightRel n) (tightFun n) x s then (0 : ℝ) else 1) =
        ∑ x ∈ omegaSubcube n w₀ Q ρ, if tightRel n (zOfX n w₀ x) s then (0 : ℝ) else 1 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      by_cases hc : composeRel (tightRel n) (tightFun n) x s
      · simp [hc, (htight_eq x hx).mp hc]
      · simp [hc, mt (htight_eq x hx).mpr hc]
    rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := zOfX n w₀) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h2 : ∑ x ∈ (omegaSubcube n w₀ Q ρ).filter (fun x => zOfX n w₀ x = z),
          (if tightRel n (zOfX n w₀ x) s then (0 : ℝ) else 1) =
        ∑ _x ∈ prodSubcube n w₀ z Q ρ, (if tightRel n z s then (0 : ℝ) else 1) := by
      rw [← hfiber z]
      refine Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    rw [h2, Finset.sum_const, nsmul_eq_mul, hcard_z z]
  rw [hcard_tot, hsum_err]
  -- Partition `Fin n` into light blocks `G` (`|Q_i| ≤ n / 8`) and heavy blocks `H = Gᶜ`
  set G : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (blockQ Q i).card ≤ n / 8
  set H : Finset (Fin n) := Gᶜ
  -- Bound `#H ≤ √n / 4`
  have hGc_le : (H.card : ℝ) ≤ Real.sqrt n / 4 := by
    have hsum_blk : ∑ i : Fin n, (blockQ Q i).card = Q.card := by
      let emb (i : Fin n) : Fin n ↪ Fin n × Fin n :=
        ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩
      have h1 : Q = Finset.univ.biUnion fun i : Fin n => (blockQ Q i).map (emb i) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, mem_blockQ, emb]
        constructor
        · intro h; exact ⟨i, j, h, rfl⟩
        · rintro ⟨i', j', h, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n))
          (fun i => (blockQ Q i).map (emb i)) := by
        intro i₁ _ i₂ _ hne
        change Disjoint ((blockQ Q i₁).map (emb i₁)) ((blockQ Q i₂).map (emb i₂))
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        simp only [Finset.mem_map, emb] at hq1 hq2
        rcases hq1 with ⟨_, _, rfl⟩; rcases hq2 with ⟨_, _, h2⟩
        exact hne (Prod.mk.inj h2).1.symm
      conv_rhs => rw [h1, Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl fun i _ => (Finset.card_map _).symm
    have hlow : H.card * (n / 8 + 1) ≤ Q.card := by
      calc H.card * (n / 8 + 1)
          = ∑ _i ∈ H, (n / 8 + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ i ∈ H, (blockQ Q i).card := by
            refine Finset.sum_le_sum fun i hi => ?_
            simp only [H, G, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
              not_le] at hi
            omega
        _ ≤ ∑ i : Fin n, (blockQ Q i).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = Q.card := hsum_blk
    have hdiv8 : (n : ℝ) / 8 ≤ ((n / 8 + 1 : ℕ) : ℝ) := by
      have : n < 8 * (n / 8 + 1) := by omega
      have : (n : ℝ) < 8 * ((n / 8 + 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hlowR : (H.card : ℝ) * ((n : ℝ) / 8) ≤ (Q.card : ℝ) := by
      have h1 : (H.card : ℝ) * ((n / 8 + 1 : ℕ) : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hlow
      have h2 : (H.card : ℝ) * ((n : ℝ) / 8) ≤ (H.card : ℝ) * ((n / 8 + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hdiv8 (Nat.cast_nonneg _)
      exact h2.trans h1
    nlinarith [hQ]
  have hG_ge : (n : ℝ) - Real.sqrt n / 4 ≤ (G.card : ℝ) := by
    have hsum : (G.card : ℝ) + (H.card : ℝ) = (n : ℝ) := by
      have := Finset.card_add_card_compl G
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    linarith
  -- Light-block positivity and log-likelihood ratio bound via `choose_ratio_le_exp`
  have hlight (i : Fin n) (hi : i ∈ G) :
      0 < c0 i ∧ 0 < c1 i ∧
      |Real.log (c1 i / c0 i)| ≤
        (24 / Real.sqrt n) * |(blockK1 Q ρ i : ℝ) - (blockK0 Q ρ i : ℝ)| := by
    have hqi : (blockQ Q i).card ≤ n / 8 := (Finset.mem_filter.mp hi).2
    have hsumk := blockK0_add_blockK1 Q ρ i
    have hcr := choose_ratio_le_exp hn hw₀_le hw₀_ge
      (by omega : blockK0 Q ρ i + blockK1 Q ρ i ≤ n / 8)
    dsimp only at hcr
    have hw₀_ge4 : n / 4 ≤ w₀ := by
      have hsqrt_le : Real.sqrt n ≤ (n : ℝ) / 8 := by
        rw [Real.sqrt_le_left (by positivity)]
        have : (64 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      have h4 : (n / 4 : ℕ) ≤ (n : ℝ) / 4 := by
        have : 4 * (n / 4) ≤ n := Nat.mul_div_le n 4
        have : (4 : ℝ) * (n / 4 : ℕ) ≤ n := by exact_mod_cast this
        linarith
      exact_mod_cast (h4.trans (by linarith : (n : ℝ) / 4 ≤ (w₀ : ℝ)))
    have hc0_eq : c0 i =
        (Nat.choose (n - (blockK0 Q ρ i + blockK1 Q ρ i)) (w₀ - blockK1 Q ρ i) : ℝ) := by
      dsimp only [c0]
      rw [singleCount_eq]
      have hsub := card_fixedWeight_subcube n w₀ (blockQ Q i) (fun j => ρ (i, j))
      dsimp only at hsub
      rw [hsub, ← hsumk, ← blockK1_eq Q ρ i, ← blockK0_eq Q ρ i]
      have hval : blockK1 Q ρ i ≤ w₀ ∧ blockK0 Q ρ i ≤ n - w₀ := by omega
      simp [hval]
    have hc1_eq : c1 i = (Nat.choose (n - (blockK0 Q ρ i + blockK1 Q ρ i))
        (n - w₀ - blockK1 Q ρ i) : ℝ) := by
      dsimp only [c1]
      rw [singleCount_eq]
      have hsub := card_fixedWeight_subcube n (n - w₀) (blockQ Q i) (fun j => ρ (i, j))
      dsimp only at hsub
      rw [hsub, ← hsumk, ← blockK1_eq Q ρ i, ← blockK0_eq Q ρ i]
      have hval : blockK1 Q ρ i ≤ n - w₀ ∧ blockK0 Q ρ i ≤ n - (n - w₀) := by omega
      simp [hval]
    rw [hc0_eq, hc1_eq]
    exact hcr
  -- Split `z : Fin n → Bool` into `zG : G → Bool` and `zH : H → Bool`
  let splitEquiv : (Fin n → Bool) ≃ ((G → Bool) × (H → Bool)) :=
    { toFun := fun z => (fun i => z i.1, fun i => z i.1)
      invFun := fun ⟨zG, zH⟩ i =>
        if hi : i ∈ G then zG ⟨i, hi⟩ else zH ⟨i, Finset.mem_compl.mpr hi⟩
      left_inv := fun z => by ext i; by_cases hi : i ∈ G <;> simp [hi]
      right_inv := fun ⟨zG, zH⟩ => by
        ext ⟨i, hi⟩
        · simp [hi]
        · have hni : i ∉ G := Finset.mem_compl.mp hi
          simp [hni] }
  let comb (zG : G → Bool) (zH : H → Bool) : Fin n → Bool := splitEquiv.symm (zG, zH)
  have hprod_split (zG : G → Bool) (zH : H → Bool) :
      (∏ i : Fin n, if comb zG zH i then c1 i else c0 i) =
        (∏ i : H, if zH i then c1 i.1 else c0 i.1) *
          (∏ i : G, if zG i then c1 i.1 else c0 i.1) := by
    rw [← Finset.prod_compl_mul_prod G (fun i => if comb zG zH i then c1 i else c0 i)]
    congr 1
    · rw [← Finset.prod_coe_sort H]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hni : i.1 ∉ G := Finset.mem_compl.mp i.2
      simp [comb, splitEquiv, hni]
    · rw [← Finset.prod_coe_sort G]
      refine Finset.prod_congr rfl fun i _ => by simp [comb, splitEquiv, i.2]
  have hrew_sum (F : (Fin n → Bool) → ℝ) :
      (∑ z : Fin n → Bool, (∏ i : Fin n, if z i then c1 i else c0 i) * F z) =
        ∑ zH : H → Bool, (∏ i : H, if zH i then c1 i.1 else c0 i.1) *
          (∑ zG : G → Bool, (∏ i : G, if zG i then c1 i.1 else c0 i.1) * F (comb zG zH)) := by
    rw [← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun zH _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun zG _ => ?_
    change (∏ i : Fin n, if comb zG zH i then c1 i else c0 i) * F (comb zG zH) = _
    rw [hprod_split zG zH]; ring
  rw [hrew_sum (fun z => if tightRel n z s then (0 : ℝ) else 1)]
  have htot_split :
      (∑ z : Fin n → Bool, ∏ i : Fin n, if z i then c1 i else c0 i) =
        ∑ zH : H → Bool, (∏ i : H, if zH i then c1 i.1 else c0 i.1) *
          (∑ zG : G → Bool, ∏ i : G, if zG i then c1 i.1 else c0 i.1) := by
    simpa using hrew_sum (fun _ => 1)
  rw [htot_split, Finset.sum_mul]
  refine Finset.sum_le_sum fun zH _ => ?_
  have hWH_nn : 0 ≤ ∏ i : H, if zH i then c1 i.1 else c0 i.1 :=
    Finset.prod_nonneg fun i _ => by cases zH i <;> exact Nat.cast_nonneg _
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hWH_nn
  -- Normalized product-Bernoulli distribution `P_G` on `G → Bool`
  set ZG : ℝ := ∏ i : G, (c0 i.1 + c1 i.1)
  have hZG_pos : 0 < ZG :=
    Finset.prod_pos fun i _ => add_pos (hlight i.1 i.2).1 (hlight i.1 i.2).2.1
  have hsum_WG : (∑ zG : G → Bool, ∏ i : G, if zG i then c1 i.1 else c0 i.1) = ZG := by
    have hZG_comm : ZG = ∏ i : G, (c1 i.1 + c0 i.1) :=
      Finset.prod_congr rfl fun i _ => add_comm _ _
    rw [hZG_comm, Fintype.prod_add (fun i : G => c1 i.1) (fun i : G => c0 i.1)]
    let eBool : (G → Bool) ≃ Finset G :=
      { toFun := fun zG => Finset.univ.filter fun i => zG i = true
        invFun := fun S i => decide (i ∈ S)
        left_inv := fun zG => by ext i; cases h : zG i <;> simp [h]
        right_inv := fun S => by ext i; simp }
    rw [← Equiv.sum_comp eBool.symm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : G => i ∈ S)]
    congr 1
    · refine Finset.prod_congr (by ext i; simp) fun i hi => by simp [eBool, hi]
    · refine Finset.prod_congr (by ext i; simp) fun i hi => by
        simp [eBool, Finset.mem_compl.mp hi]
  rw [hsum_WG]
  let r : Fin n → ℝ := fun i => c1 i / c0 i
  let p : Fin n → ℝ := fun i => r i / (1 + r i)
  let P : (G → Bool) → ℝ := fun zG => ∏ i : G, if zG i then p i.1 else 1 - p i.1
  have hP_eq (zG : G → Bool) :
      (∏ i : G, if zG i then c1 i.1 else c0 i.1) = ZG * P zG := by
    dsimp only [ZG, P]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h0 := (hlight i.1 i.2).1
    have h1 := (hlight i.1 i.2).2.1
    have hsum_pos : 0 < c0 i.1 + c1 i.1 := add_pos h0 h1
    have hp_eq : p i.1 = c1 i.1 / (c0 i.1 + c1 i.1) := by
      dsimp only [p, r]; field_simp [h0.ne', hsum_pos.ne']
    have h1p_eq : 1 - p i.1 = c0 i.1 / (c0 i.1 + c1 i.1) := by
      rw [hp_eq]; field_simp [hsum_pos.ne']; ring
    cases zG i
    · simp only [Bool.false_eq_true, ↓reduceIte, h1p_eq]; field_simp [hsum_pos.ne']
    · simp only [↓reduceIte, hp_eq]; field_simp [hsum_pos.ne']
  have hP_pos (zG : G → Bool) : 0 < P zG := by
    refine Finset.prod_pos fun i _ => ?_
    have h0 := (hlight i.1 i.2).1
    have h1 := (hlight i.1 i.2).2.1
    have hr_pos : 0 < r i.1 := div_pos h1 h0
    cases zG i
    · simp only [Bool.false_eq_true, ↓reduceIte, p]
      have h1r : 1 - r i.1 / (1 + r i.1) = 1 / (1 + r i.1) := by
        field_simp [(by linarith : 0 < 1 + r i.1).ne']; ring
      rw [h1r]; positivity
    · simp only [↓reduceIte, p]; exact div_pos hr_pos (by linarith)
  have hP_sum : ∑ zG : G → Bool, P zG = 1 := by
    have h1 : ZG * ∑ zG : G → Bool, P zG = ZG * 1 := calc
      ZG * ∑ zG : G → Bool, P zG = ∑ zG : G → Bool, ZG * P zG := Finset.mul_sum _ _ _
      _ = ∑ zG : G → Bool, ∏ i : G, if zG i then c1 i.1 else c0 i.1 :=
          Finset.sum_congr rfl fun zG _ => (hP_eq zG).symm
      _ = ZG * 1 := by rw [hsum_WG, mul_one]
    exact mul_left_cancel₀ hZG_pos.ne' h1
  set A : Finset (G → Bool) := Finset.univ.filter fun zG => ¬ tightRel n (comb zG zH) s
  have hsum_A :
      (∑ zG : G → Bool, (∏ i : G, if zG i then c1 i.1 else c0 i.1) *
        (if tightRel n (comb zG zH) s then (0 : ℝ) else 1)) =
      ZG * ∑ zG ∈ A, P zG := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun zG _ => ?_
    rw [hP_eq zG]
    by_cases ht : tightRel n (comb zG zH) s <;> simp [ht]
  rw [hsum_A]
  refine mul_le_mul_of_nonneg_left ?_ hZG_pos.le
  -- Uniform mass `|A| / 2^|G| ≥ 1/2` by bit-flip involution `zG ↦ !zG`
  have hA_half : (1 / 2 : ℝ) ≤ (A.card : ℝ) / (Fintype.card (G → Bool) : ℝ) := by
    let flip : (G → Bool) → (G → Bool) := fun zG i => !(zG i)
    have hflip_inj : Function.Injective flip := fun a b h => funext fun i => by
      have := congrFun h i
      cases ha : a i <;> cases hb : b i <;> simp_all [flip]
    have hcov : ∀ zG : G → Bool, zG ∈ A ∨ flip zG ∈ A := by
      intro zG
      by_contra hboth
      push Not at hboth
      have h1 : tightRel n (comb zG zH) s := by simpa [A] using hboth.1
      have h2 : tightRel n (comb (flip zG) zH) s := by simpa [A] using hboth.2
      -- Every `i ∈ G` contributes `1` to `d(s, comb zG zH) + d(s, comb (flip zG) zH)`
      have hpair : G.card ≤ hammingDist s (comb zG zH) + hammingDist s (comb (flip zG) zH) := by
        rw [hammingDist_eq, hammingDist_eq]
        calc G.card
            = (G.filter fun i => s i ≠ comb zG zH i).card +
              (G.filter fun i => ¬ (s i ≠ comb zG zH i)).card :=
              (card_filter_add_not G _).symm
          _ ≤ (Finset.univ.filter fun i => s i ≠ comb zG zH i).card +
              (Finset.univ.filter fun i => s i ≠ comb (flip zG) zH i).card := by
              refine Nat.add_le_add
                (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))
                (Finset.card_le_card fun i hi => ?_)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi ⊢
              rcases hi with ⟨hiG, hseq⟩
              have hval1 : comb zG zH i = zG ⟨i, hiG⟩ := by simp [comb, splitEquiv, hiG]
              have hval2 : comb (flip zG) zH i = !(zG ⟨i, hiG⟩) := by
                simp [comb, splitEquiv, hiG, flip]
              rw [hseq, hval1, hval2]
              cases zG ⟨i, hiG⟩ <;> decide
      have hpairR : (G.card : ℝ) ≤ (hammingDist s (comb zG zH) : ℝ) +
          (hammingDist s (comb (flip zG) zH) : ℝ) := by exact_mod_cast hpair
      rw [tightRel_iff] at h1 h2
      linarith [hG_ge, hsqrt_ge8]
    have huniv_sub : (Finset.univ : Finset (G → Bool)) ⊆ A ∪ A.image flip := by
      intro zG _
      rcases hcov zG with h1 | h2
      · exact Finset.mem_union_left _ h1
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨flip zG, h2, ?_⟩)
        ext i; simp [flip]
    have hcard_le : Fintype.card (G → Bool) ≤ 2 * A.card := by
      calc Fintype.card (G → Bool)
          = (Finset.univ : Finset (G → Bool)).card := rfl
        _ ≤ (A ∪ A.image flip).card := Finset.card_le_card huniv_sub
        _ ≤ A.card + (A.image flip).card := Finset.card_union_le _ _
        _ = 2 * A.card := by rw [Finset.card_image_of_injective _ hflip_inj]; ring
    have hpos : (0 : ℝ) < (Fintype.card (G → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [le_div_iff₀ hpos]
    have : (Fintype.card (G → Bool) : ℝ) ≤ 2 * (A.card : ℝ) := by exact_mod_cast hcard_le
    linarith
  -- Apply `kl_event_lower_bound` and `kl_unif_prodBern_le`
  have hkl1 := kl_event_lower_bound P hP_pos hP_sum A hA_half
  have hkl2 := kl_unif_prodBern_le G r (fun i hi => div_pos (hlight i hi).2.1 (hlight i hi).1)
  dsimp only at hkl2
  -- Relate `(1/8) ∑ i ∈ G, (log (r i))^2` to `(72 / n) * totalPhi n Q ρ`
  have hkl_phi :
      (1 / 8 : ℝ) * ∑ i ∈ G, (Real.log (r i)) ^ 2 ≤ (72 / (n : ℝ)) * totalPhi n Q ρ := by
    have hsq_le (i : Fin n) (hi : i ∈ G) :
        (Real.log (r i)) ^ 2 ≤ (576 / (n : ℝ)) * blockPhi n Q ρ i := by
      have hlog := (hlight i hi).2.2
      have hqi : (blockQ Q i).card ≤ n / 8 := (Finset.mem_filter.mp hi).2
      have hphi_eq : blockPhi n Q ρ i = ((blockK1 Q ρ i : ℝ) - (blockK0 Q ρ i : ℝ)) ^ 2 :=
        blockPhi_of_le hqi
      rw [hphi_eq]
      have hnn : 0 ≤ (24 / Real.sqrt n) * |(blockK1 Q ρ i : ℝ) - (blockK0 Q ρ i : ℝ)| := by
        positivity
      have habs_le : |Real.log (r i)| ≤
          |((24 / Real.sqrt n) * |(blockK1 Q ρ i : ℝ) - (blockK0 Q ρ i : ℝ)|)| := by
        rw [abs_of_nonneg hnn]; exact hlog
      have hsq := sq_le_sq.mpr habs_le
      have hsimp : ((24 / Real.sqrt n) * |(blockK1 Q ρ i : ℝ) - (blockK0 Q ρ i : ℝ)|) ^ 2 =
          (576 / (n : ℝ)) * ((blockK1 Q ρ i : ℝ) - (blockK0 Q ρ i : ℝ)) ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), sq_abs]; norm_num
      linarith
    have hsum_G : ∑ i ∈ G, (Real.log (r i)) ^ 2 ≤
        (576 / (n : ℝ)) * ∑ i ∈ G, blockPhi n Q ρ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => hsq_le i hi
    have hphi_G : ∑ i ∈ G, blockPhi n Q ρ i = totalPhi n Q ρ := by
      rw [totalPhi_eq]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin n => (blockQ Q i).card ≤ n / 8)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (blockQ Q i).card ≤ n / 8),
          blockPhi n Q ρ i = 0 := by
        refine Finset.sum_eq_zero fun i hi => blockPhi_of_gt (Finset.mem_filter.mp hi).2
      linarith
    rw [hphi_G] at hsum_G
    have h576 : (1 / 8 : ℝ) * ((576 / (n : ℝ)) * totalPhi n Q ρ) =
        (72 / (n : ℝ)) * totalPhi n Q ρ := by ring
    linarith
  have hexp_le :
      Real.exp (-(144 / (n : ℝ)) * totalPhi n Q ρ) ≤
        Real.exp (-2 * ∑ zG : G → Bool,
          ((Fintype.card (G → Bool) : ℝ)⁻¹ *
            Real.log ((Fintype.card (G → Bool) : ℝ)⁻¹ / P zG))) := by
    apply Real.exp_le_exp.mpr
    have h144 : -(144 / (n : ℝ)) * totalPhi n Q ρ =
        -2 * ((72 / (n : ℝ)) * totalPhi n Q ρ) := by ring
    linarith
  exact (mul_le_mul_of_nonneg_left hexp_le (by norm_num)).trans hkl1

/-- Structural induction on `T`: error count on `omegaSubcube n w₀ Q ρ` is at least
`∑ x ∈ omegaSubcube n w₀ Q ρ, (1 / 4) · exp(-(144 / n) · leafPhi n T Q ρ x)`. -/
private theorem tree_error_lower_bound {n w₀ : ℕ} (hn : 64 ≤ n)
    (hw₀_le : (w₀ : ℝ) ≤ (n : ℝ) / 2 - Real.sqrt n)
    (hw₀_ge : (n : ℝ) / 2 - Real.sqrt n - 1 ≤ (w₀ : ℝ))
    (T : DecisionTree (Fin n × Fin n) (Fin n → Bool))
    (Q : Finset (Fin n × Fin n)) (ρ : Fin n × Fin n → Bool)
    (hQ : ((Q.card + T.depth : ℕ) : ℝ) ≤ (n : ℝ) * Real.sqrt n / 32)
    [∀ x s, Decidable (composeRel (tightRel n) (tightFun n) x s)] :
    ∑ x ∈ omegaSubcube n w₀ Q ρ,
        (1 / 4 : ℝ) * Real.exp (-(144 / (n : ℝ)) * leafPhi n T Q ρ x) ≤
      ∑ x ∈ omegaSubcube n w₀ Q ρ,
        if composeRel (tightRel n) (tightFun n) x (T.eval x) then (0 : ℝ) else 1 := by
  induction T generalizing Q ρ with
  | leaf s =>
    simp only [leafPhi_leaf, DecisionTree.eval_leaf, Finset.sum_const, nsmul_eq_mul]
    exact leaf_error_lower_bound hn hw₀_le hw₀_ge Q ρ (by simpa using hQ) s
  | node q t₀ t₁ ih₀ ih₁ =>
    set Sset := omegaSubcube n w₀ Q ρ
    set Q' := insert q Q
    set ρ₀ := Function.update ρ q false
    set ρ₁ := Function.update ρ q true
    by_cases hmem : q ∈ Q
    · have hQ'eq : insert q Q = Q := Finset.insert_eq_of_mem hmem
      have hupd_eq : Function.update ρ q (ρ q) = ρ := Function.update_eq_self _ _
      cases hval : ρ q
      · have hL : ∑ x ∈ Sset, (1 / 4 : ℝ) * Real.exp (-(144 / (n : ℝ)) *
              leafPhi n (.node q t₀ t₁) Q ρ x) =
            ∑ x ∈ Sset, (1 / 4 : ℝ) * Real.exp (-(144 / (n : ℝ)) * leafPhi n t₀ Q ρ x) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxv : x q = false := ((Finset.mem_filter.mp hx).2.2 q hmem).trans hval
          have hρ0 : Function.update ρ q false = ρ := by rw [← hval, hupd_eq]
          simp [leafPhi_node, hxv, hQ'eq, hρ0]
        have hR : ∑ x ∈ Sset,
              (if composeRel (tightRel n) (tightFun n) x ((DecisionTree.node q t₀ t₁).eval x)
                then (0 : ℝ) else 1) =
            ∑ x ∈ Sset,
              (if composeRel (tightRel n) (tightFun n) x (t₀.eval x) then (0 : ℝ) else 1) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxv : x q = false := ((Finset.mem_filter.mp hx).2.2 q hmem).trans hval
          simp [DecisionTree.eval_node, hxv]
        rw [hL, hR]
        refine ih₀ Q ρ (le_trans ?_ hQ)
        exact_mod_cast Nat.add_le_add_left (by
          simp only [DecisionTree.depth_node]; exact Nat.le_succ_of_le (le_max_left _ _)) Q.card
      · have hL : ∑ x ∈ Sset, (1 / 4 : ℝ) * Real.exp (-(144 / (n : ℝ)) *
              leafPhi n (.node q t₀ t₁) Q ρ x) =
            ∑ x ∈ Sset, (1 / 4 : ℝ) * Real.exp (-(144 / (n : ℝ)) * leafPhi n t₁ Q ρ x) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxv : x q = true := ((Finset.mem_filter.mp hx).2.2 q hmem).trans hval
          have hρ1 : Function.update ρ q true = ρ := by rw [← hval, hupd_eq]
          simp [leafPhi_node, hxv, hQ'eq, hρ1]
        have hR : ∑ x ∈ Sset,
              (if composeRel (tightRel n) (tightFun n) x ((DecisionTree.node q t₀ t₁).eval x)
                then (0 : ℝ) else 1) =
            ∑ x ∈ Sset,
              (if composeRel (tightRel n) (tightFun n) x (t₁.eval x) then (0 : ℝ) else 1) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxv : x q = true := ((Finset.mem_filter.mp hx).2.2 q hmem).trans hval
          simp [DecisionTree.eval_node, hxv]
        rw [hL, hR]
        refine ih₁ Q ρ (le_trans ?_ hQ)
        exact_mod_cast Nat.add_le_add_left (by
          simp only [DecisionTree.depth_node]; exact Nat.le_succ_of_le (le_max_right _ _)) Q.card
    · set S₀ := omegaSubcube n w₀ Q' ρ₀
      set S₁ := omegaSubcube n w₀ Q' ρ₁
      have hdisj : Disjoint S₀ S₁ := by
        dsimp only [S₀, S₁, omegaSubcube]
        rw [Finset.disjoint_filter]
        intro x _ ⟨_, h0⟩ ⟨_, h1⟩
        have ha := h0 q (Finset.mem_insert_self _ _)
        have hb := h1 q (Finset.mem_insert_self _ _)
        simp only [ρ₀, ρ₁, Function.update_self] at ha hb
        rw [ha] at hb; exact Bool.false_ne_true hb
      have hunion : S₀ ∪ S₁ = Sset := by
        ext x
        simp only [S₀, S₁, Sset, omegaSubcube, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, Q', ρ₀, ρ₁]
        constructor
        · rintro (⟨hw, h⟩ | ⟨hw, h⟩) <;>
          · refine ⟨hw, fun p hp => ?_⟩
            have hne : p ≠ q := fun heq => hmem (heq ▸ hp)
            simpa [hne] using h p (Finset.mem_insert_of_mem hp)
        · rintro ⟨hw, h⟩
          cases hx : x q
          · left; refine ⟨hw, fun p hp => ?_⟩
            rcases Finset.mem_insert.mp hp with rfl | hp'
            · simp [hx]
            · have hne : p ≠ q := fun heq => hmem (heq ▸ hp')
              simp [hne, h p hp']
          · right; refine ⟨hw, fun p hp => ?_⟩
            rcases Finset.mem_insert.mp hp with rfl | hp'
            · simp [hx]
            · have hne : p ≠ q := fun heq => hmem (heq ▸ hp')
              simp [hne, h p hp']
      have hQ'0 : ((Q'.card + t₀.depth : ℕ) : ℝ) ≤ (n : ℝ) * Real.sqrt n / 32 := by
        refine le_trans ?_ hQ
        have : Q'.card + t₀.depth ≤ Q.card + (DecisionTree.node q t₀ t₁).depth := by
          rw [Finset.card_insert_of_notMem hmem, DecisionTree.depth_node]
          have := le_max_left t₀.depth t₁.depth; omega
        exact_mod_cast this
      have hQ'1 : ((Q'.card + t₁.depth : ℕ) : ℝ) ≤ (n : ℝ) * Real.sqrt n / 32 := by
        refine le_trans ?_ hQ
        have : Q'.card + t₁.depth ≤ Q.card + (DecisionTree.node q t₀ t₁).depth := by
          rw [Finset.card_insert_of_notMem hmem, DecisionTree.depth_node]
          have := le_max_right t₀.depth t₁.depth; omega
        exact_mod_cast this
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_union hdisj]
      refine add_le_add ?_ ?_
      · have hL : ∑ x ∈ S₀, (1 / 4 : ℝ) * Real.exp (-(144 / (n : ℝ)) *
              leafPhi n (.node q t₀ t₁) Q ρ x) =
            ∑ x ∈ S₀, (1 / 4 : ℝ) * Real.exp (-(144 / (n : ℝ)) * leafPhi n t₀ Q' ρ₀ x) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx0 : x q = false := by
            simpa [ρ₀] using (Finset.mem_filter.mp hx).2.2 q (Finset.mem_insert_self _ _)
          simp [leafPhi_node, hx0, Q', ρ₀]
        have hR : ∑ x ∈ S₀,
              (if composeRel (tightRel n) (tightFun n) x ((DecisionTree.node q t₀ t₁).eval x)
                then (0 : ℝ) else 1) =
            ∑ x ∈ S₀,
              (if composeRel (tightRel n) (tightFun n) x (t₀.eval x) then (0 : ℝ) else 1) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx0 : x q = false := by
            simpa [ρ₀] using (Finset.mem_filter.mp hx).2.2 q (Finset.mem_insert_self _ _)
          simp [DecisionTree.eval_node, hx0]
        rw [hL, hR]; exact ih₀ Q' ρ₀ hQ'0
      · have hL : ∑ x ∈ S₁, (1 / 4 : ℝ) * Real.exp (-(144 / (n : ℝ)) *
              leafPhi n (.node q t₀ t₁) Q ρ x) =
            ∑ x ∈ S₁, (1 / 4 : ℝ) * Real.exp (-(144 / (n : ℝ)) * leafPhi n t₁ Q' ρ₁ x) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx1 : x q = true := by
            simpa [ρ₁] using (Finset.mem_filter.mp hx).2.2 q (Finset.mem_insert_self _ _)
          simp [leafPhi_node, hx1, Q', ρ₁]
        have hR : ∑ x ∈ S₁,
              (if composeRel (tightRel n) (tightFun n) x ((DecisionTree.node q t₀ t₁).eval x)
                then (0 : ℝ) else 1) =
            ∑ x ∈ S₁,
              (if composeRel (tightRel n) (tightFun n) x (t₁.eval x) then (0 : ℝ) else 1) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx1 : x q = true := by
            simpa [ρ₁] using (Finset.mem_filter.mp hx).2.2 q (Finset.mem_insert_self _ _)
          simp [DecisionTree.eval_node, hx1]
        rw [hL, hR]; exact ih₁ Q' ρ₁ hQ'1

/-! ### Part 5: Distributional lower bound and disproof of literal Claim 13(iii) -/

/-- Uniform distribution on `omegaSubcube n w₀ ∅ (fun _ => false)`. -/
private noncomputable def hardUnifSimplex (n w₀ : ℕ)
    (hne : (omegaSubcube n w₀ ∅ (fun _ => false)).Nonempty) :
    StdSimplex ℝ (Fin n × Fin n → Bool) :=
  PMF.toStdSimplex (PMF.uniformOfFinset (omegaSubcube n w₀ ∅ (fun _ => false)) hne)

/-- **Distributional lower bound on `f₀ ∘ g₀^n`**: for every `n ≥ 64`, there exists a single hard
distribution `μ` (uniform on fixed-weight promise inputs) such that every deterministic decision
tree `T` of depth `q ≤ n √n / 32` satisfies
`relDistError T μ (f₀ ∘ g₀^n) ≥ (1 / 8) · exp(-2880 · T.depth / n)`. -/
theorem tightComp_dist_err_ge {n : ℕ} (hn : 64 ≤ n) :
    ∃ μ : StdSimplex ℝ (Fin n × Fin n → Bool),
      ∀ (T : DecisionTree (Fin n × Fin n) (Fin n → Bool)),
        (T.depth : ℝ) ≤ (n : ℝ) * Real.sqrt n / 32 →
        (1 / 8 : ℝ) * Real.exp (-2880 * (T.depth : ℝ) / (n : ℝ)) ≤
          relDistError T μ (composeRel (tightRel n) (tightFun n)) := by
  classical
  set w₀ : ℕ := Nat.floor ((n : ℝ) / 2 - Real.sqrt n)
  have hn64 : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt_le : Real.sqrt n ≤ (n : ℝ) / 8 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hw₀_le : (w₀ : ℝ) ≤ (n : ℝ) / 2 - Real.sqrt n := Nat.floor_le (by linarith)
  have hw₀_ge : (n : ℝ) / 2 - Real.sqrt n - 1 ≤ (w₀ : ℝ) := by
    have := Nat.lt_floor_add_one ((n : ℝ) / 2 - Real.sqrt n); linarith
  have hw₀_le_n : w₀ ≤ n := by
    have : (w₀ : ℝ) ≤ n := by linarith [Real.sqrt_nonneg n]
    exact_mod_cast this
  set Ω := omegaSubcube n w₀ ∅ (fun _ => false)
  have hΩ_ne : Ω.Nonempty := by
    refine ⟨fun q => decide (q.2.val < w₀), ?_⟩
    simp only [Ω, omegaSubcube, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      IsEmpty.forall_iff, implies_true, and_true]
    intro i; left
    rw [hammingWeight_eq]
    have hcard : (Finset.univ.filter fun j : Fin n => j.val < w₀).card = w₀ := by
      let e : {j : Fin n // j.val < w₀} ≃ Fin w₀ :=
        { toFun := fun ⟨j, hj⟩ => ⟨j.val, hj⟩
          invFun := fun k => ⟨⟨k.val, lt_of_lt_of_le k.isLt hw₀_le_n⟩, k.isLt⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      simpa [Fintype.card_subtype] using Fintype.card_congr e
    simpa using hcard
  let μ := hardUnifSimplex n w₀ hΩ_ne
  refine ⟨μ, fun T hdepth => ?_⟩
  -- Rewrite `relDistError T μ` as average over `Ω`
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast hΩ_ne.card_pos
  have herr_eq : relDistError T μ (composeRel (tightRel n) (tightFun n)) =
      (Ω.card : ℝ)⁻¹ * ∑ x ∈ Ω,
        if composeRel (tightRel n) (tightFun n) x (T.eval x) then (0 : ℝ) else 1 := by
    rw [relDistError_eq]
    unfold StdSimplex.errorProb μ hardUnifSimplex
    rw [Finsupp.sum_fintype _ _ (fun _ => by split_ifs <;> ring)]
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ Ω)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hw : (PMF.toStdSimplex (PMF.uniformOfFinset Ω hΩ_ne)).weights x = (Ω.card : ℝ)⁻¹ := by
        simp [PMF.toStdSimplex, PMF.uniformOfFinset_apply, hx]
      rw [hw]
    · intro x _ hx
      have hw : (PMF.toStdSimplex (PMF.uniformOfFinset Ω hΩ_ne)).weights x = 0 := by
        simp [PMF.toStdSimplex, PMF.uniformOfFinset_apply, hx]
      rw [hw]; split_ifs <;> ring
  rw [herr_eq]
  -- Step 1: Total stopped discrepancy `∑ x ∈ Ω, leafPhi x ≤ Ω.card * (10 * T.depth)`
  have hsum_phi : ∑ x ∈ Ω, leafPhi n T ∅ (fun _ => false) x ≤
      (Ω.card : ℝ) * (10 * (T.depth : ℝ)) := by
    have hw₀_lt_w₁ : w₀ < n - w₀ := by
      have hcast : ((n - w₀ : ℕ) : ℝ) = (n : ℝ) - (w₀ : ℝ) := Nat.cast_sub hw₀_le_n
      have hsqrt_ge8 : (8 : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        linarith
      have : (w₀ : ℝ) < ((n - w₀ : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    have hfib (z : Fin n → Bool) :
        Ω.filter (fun x => zOfX n w₀ x = z) = prodSubcube n w₀ z ∅ (fun _ => false) := by
      ext x
      simp only [Ω, omegaSubcube, mem_prodSubcube, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
      constructor
      · rintro ⟨hw, hz⟩ i
        have hzi : decide (hammingWeight (fun j => x (i, j)) = n - w₀) = z i := congrFun hz i
        rcases hw i with h0 | h1
        · have hne : hammingWeight (fun j => x (i, j)) ≠ n - w₀ := by omega
          simp only [hne, decide_false] at hzi; simp [← hzi, h0]
        · simp only [h1, decide_true] at hzi; simp [← hzi, h1]
      · intro hw
        refine ⟨fun i => ?_, funext fun i => ?_⟩
        · cases hzi : z i <;> [left; right] <;> simpa [hzi] using hw i
        · cases hzi : z i
          · have h0 := hw i; simp only [hzi, Bool.false_eq_true, ↓reduceIte] at h0
            have hne : hammingWeight (fun j => x (i, j)) ≠ n - w₀ := by omega
            simp only [zOfX, decide_eq_false_iff_not]; exact hne
          · have h1 := hw i; simp only [hzi, ↓reduceIte] at h1
            simp only [zOfX, decide_eq_true_eq]; exact h1
    have htot0 : totalPhi n ∅ (fun _ => false) = 0 := totalPhi_empty n _
    calc ∑ x ∈ Ω, leafPhi n T ∅ (fun _ => false) x
        = ∑ z : Fin n → Bool, ∑ x ∈ prodSubcube n w₀ z ∅ (fun _ => false),
            leafPhi n T ∅ (fun _ => false) x := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := zOfX n w₀) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
          exact Finset.sum_congr rfl fun z _ => by rw [hfib z]
      _ ≤ ∑ z : Fin n → Bool, ((prodSubcube n w₀ z ∅ (fun _ => false)).card : ℝ) *
            (10 * (T.depth : ℝ)) := by
          refine Finset.sum_le_sum fun z _ => ?_
          simpa [htot0] using sum_leafPhi_le hn hw₀_le hw₀_ge z T ∅ (fun _ => false)
      _ = (Ω.card : ℝ) * (10 * (T.depth : ℝ)) := by
          rw [← Finset.sum_mul]
          congr 1
          have hcard := Finset.card_eq_sum_card_fiberwise (f := zOfX n w₀) (s := Ω)
            (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
          rw [hcard, Nat.cast_sum]
          exact Finset.sum_congr rfl fun z _ => by rw [hfib z]
  -- Step 2: Markov on `Ω`: at least `Ω.card / 2` inputs have `leafPhi ≤ 20 * T.depth`
  set Good := Ω.filter fun x => leafPhi n T ∅ (fun _ => false) x ≤ 20 * (T.depth : ℝ)
  have hGood_half : (Ω.card : ℝ) / 2 ≤ (Good.card : ℝ) := by
    by_cases hd0 : T.depth = 0
    · have hGood_eq : Good = Ω := by
        ext x
        simp only [Good, Finset.mem_filter, and_iff_left_iff_imp]
        intro _
        cases T with
        | leaf _ => simp [leafPhi_leaf, totalPhi_empty]
        | node _ _ _ => simp at hd0
      rw [hGood_eq]; linarith
    · have hd_pos : (0 : ℝ) < (T.depth : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
      set Bad := Ω.filter fun x => ¬ (leafPhi n T ∅ (fun _ => false) x ≤ 20 * (T.depth : ℝ))
      have hBad_card : (Bad.card : ℝ) * (20 * (T.depth : ℝ)) ≤
          (Ω.card : ℝ) * (10 * (T.depth : ℝ)) := by
        calc (Bad.card : ℝ) * (20 * (T.depth : ℝ))
            = ∑ _x ∈ Bad, (20 * (T.depth : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ Bad, leafPhi n T ∅ (fun _ => false) x := by
              refine Finset.sum_le_sum fun x hx => ?_
              have := (Finset.mem_filter.mp hx).2; linarith
          _ ≤ ∑ x ∈ Ω, leafPhi n T ∅ (fun _ => false) x :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun x _ _ => leafPhi_nonneg n T ∅ _ x)
          _ ≤ (Ω.card : ℝ) * (10 * (T.depth : ℝ)) := hsum_phi
      have hBad_le : (Bad.card : ℝ) ≤ (Ω.card : ℝ) / 2 := by nlinarith
      have hsum_card : (Good.card : ℝ) + (Bad.card : ℝ) = (Ω.card : ℝ) := by
        have hnat : Good.card + Bad.card = Ω.card :=
          card_filter_add_not Ω
            (fun x => leafPhi n T ∅ (fun _ => false) x ≤ 20 * (T.depth : ℝ))
        exact_mod_cast hnat
      linarith
  -- Step 3: Combine `tree_error_lower_bound` with `hGood_half`
  have htree := tree_error_lower_bound hn hw₀_le hw₀_ge T ∅ (fun _ => false)
    (by simpa using hdepth)
  have hgood_lb :
      (Good.card : ℝ) * ((1 / 4 : ℝ) * Real.exp (-2880 * (T.depth : ℝ) / (n : ℝ))) ≤
        ∑ x ∈ Ω, (1 / 4 : ℝ) * Real.exp (-(144 / (n : ℝ)) * leafPhi n T ∅ (fun _ => false) x) := by
    calc (Good.card : ℝ) * ((1 / 4 : ℝ) * Real.exp (-2880 * (T.depth : ℝ) / (n : ℝ)))
        = ∑ _x ∈ Good, ((1 / 4 : ℝ) * Real.exp (-2880 * (T.depth : ℝ) / (n : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Good, (1 / 4 : ℝ) *
            Real.exp (-(144 / (n : ℝ)) * leafPhi n T ∅ (fun _ => false) x) := by
          refine Finset.sum_le_sum fun x hx => ?_
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          have hle : leafPhi n T ∅ (fun _ => false) x ≤ 20 * (T.depth : ℝ) :=
            (Finset.mem_filter.mp hx).2
          have h144 : 0 ≤ (144 : ℝ) / (n : ℝ) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hle h144
          have halg : (144 / (n : ℝ)) * (20 * (T.depth : ℝ)) = 2880 * (T.depth : ℝ) / (n : ℝ) := by
            ring
          have hneg : -(144 / (n : ℝ)) * leafPhi n T ∅ (fun _ => false) x =
              -((144 / (n : ℝ)) * leafPhi n T ∅ (fun _ => false) x) := by ring
          have halg2 : -2880 * (T.depth : ℝ) / (n : ℝ) = -(2880 * (T.depth : ℝ) / (n : ℝ)) := by
            ring
          linarith
      _ ≤ ∑ x ∈ Ω, (1 / 4 : ℝ) *
            Real.exp (-(144 / (n : ℝ)) * leafPhi n T ∅ (fun _ => false) x) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
  have hsum_lb :
      (Ω.card : ℝ) * ((1 / 8 : ℝ) * Real.exp (-2880 * (T.depth : ℝ) / (n : ℝ))) ≤
        ∑ x ∈ Ω, if composeRel (tightRel n) (tightFun n) x (T.eval x) then (0 : ℝ) else 1 := by
    have hmul : (Ω.card : ℝ) / 2 * ((1 / 4 : ℝ) * Real.exp (-2880 * (T.depth : ℝ) / (n : ℝ))) ≤
        (Good.card : ℝ) * ((1 / 4 : ℝ) * Real.exp (-2880 * (T.depth : ℝ) / (n : ℝ))) :=
      mul_le_mul_of_nonneg_right hGood_half (by positivity)
    have hhalf :
        (Ω.card : ℝ) / 2 * ((1 / 4 : ℝ) * Real.exp (-2880 * (T.depth : ℝ) / (n : ℝ))) =
        (Ω.card : ℝ) * ((1 / 8 : ℝ) * Real.exp (-2880 * (T.depth : ℝ) / (n : ℝ))) := by ring
    linarith [hgood_lb.trans htree]
  have hdiv := mul_le_mul_of_nonneg_left hsum_lb (inv_nonneg.mpr hΩ_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hΩ_pos.ne', one_mul] at hdiv

/-- **Disproof of literal Claim 13(iii)**: no constant `C > 0` satisfies
`R_ε(f₀ ∘ g₀^n) ≤ C · n · √(log(1 / ε))` uniformly over `ε ∈ (0, 1/3]` and sufficiently large `n`.
The true asymptotic dependence on `ε` is `Θ(n · log(1 / ε))`, not `O(n · √(log(1 / ε)))`. -/
theorem claim13_iii_disproof :
    ∀ C : ℝ, 0 < C → ∃ ε : ℝ≥0, 0 < (ε : ℝ) ∧ (ε : ℝ) ≤ 1 / 3 ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        C * (n : ℝ) * Real.sqrt (Real.log (1 / (ε : ℝ))) <
          (randQueryComplexityOn ε (composeRel (tightRel n) (tightFun n)) : ℝ) := by
  intro C hC
  set K : ℝ := max 4 ((6000 * C + 10) ^ 2)
  have hK4 : 4 ≤ K := le_max_left _ _
  have hK_sq : (6000 * C + 10) ^ 2 ≤ K := le_max_right _ _
  have hK_pos : 0 < K := by linarith
  have hsqrtK_ge : 6000 * C + 10 ≤ Real.sqrt K := by
    rw [Real.le_sqrt (by positivity) hK_pos.le]; exact hK_sq
  have hsqrtK_ge2 : 2 ≤ Real.sqrt K := by linarith
  let ε : ℝ≥0 := ⟨Real.exp (-K), (Real.exp_pos _).le⟩
  have hε_pos : 0 < (ε : ℝ) := Real.exp_pos (-K)
  have hε_le : (ε : ℝ) ≤ 1 / 3 := by
    change Real.exp (-K) ≤ 1 / 3
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos K) (by norm_num)]
    have h1 : (1 + K) ≤ Real.exp K := by simpa [add_comm] using Real.add_one_le_exp K
    linarith
  have hlog_eq : Real.log (1 / (ε : ℝ)) = K := by
    change Real.log (1 / Real.exp (-K)) = K
    rw [one_div, Real.exp_neg, inv_inv, Real.log_exp]
  refine ⟨ε, hε_pos, hε_le, max 64 (Nat.ceil ((32 * C * Real.sqrt K) ^ 2) + 1), ?_⟩
  intro n hn
  have hn64 : 64 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_big : (32 * C * Real.sqrt K) ^ 2 < (n : ℝ) := by
    have h1 : Nat.ceil ((32 * C * Real.sqrt K) ^ 2) + 1 ≤ n := le_trans (le_max_right _ _) hn
    have h2 : (32 * C * Real.sqrt K) ^ 2 ≤ (Nat.ceil ((32 * C * Real.sqrt K) ^ 2) : ℝ) :=
      Nat.le_ceil _
    have h3 : (Nat.ceil ((32 * C * Real.sqrt K) ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast h1
    linarith
  have hCsqrt_lt : C * Real.sqrt K < Real.sqrt n / 32 := by
    have h1 : 32 * C * Real.sqrt K < Real.sqrt n := by
      rw [Real.lt_sqrt (by positivity)]; exact hn_big
    linarith
  by_contra hle
  push Not at hle
  rw [hlog_eq] at hle
  have htot : ∀ x, ∃ s, composeRel (tightRel n) (tightFun n) x s :=
    composeRel_total (tightRel_total (by omega)) (tightFun n)
  obtain ⟨μ, hμ⟩ := tightComp_dist_err_ge hn64
  obtain ⟨T, hTerr, hTdepth⟩ := exists_distTreeOn_eq ε μ htot
  have hTd_le_R : T.depth ≤ randQueryComplexityOn ε (composeRel (tightRel n) (tightFun n)) :=
    hTdepth.le.trans (distQueryComplexityOn_le_randQueryComplexityOn ε μ htot)
  have hTd_le_C : (T.depth : ℝ) ≤ C * (n : ℝ) * Real.sqrt K :=
    (Nat.cast_le.mpr hTd_le_R).trans hle
  have hTd_le_n32 : (T.depth : ℝ) ≤ (n : ℝ) * Real.sqrt n / 32 := by
    have hmul : C * (n : ℝ) * Real.sqrt K < (n : ℝ) * (Real.sqrt n / 32) := by
      nlinarith [hCsqrt_lt]
    linarith
  have hlb := hμ T hTd_le_n32
  have hexp_le : (1 / 8 : ℝ) * Real.exp (-2880 * (T.depth : ℝ) / (n : ℝ)) ≤ Real.exp (-K) :=
    lb_trans hlb hTerr
  have hTd_div : (T.depth : ℝ) / (n : ℝ) ≤ C * Real.sqrt K := by
    rw [div_le_iff₀ hn_pos]; linarith
  have hexp_le2 : (1 / 8 : ℝ) * Real.exp (-2880 * C * Real.sqrt K) ≤ Real.exp (-K) := by
    refine le_trans ?_ hexp_le
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have h1 : -2880 * (T.depth : ℝ) / (n : ℝ) = -2880 * ((T.depth : ℝ) / (n : ℝ)) := by ring
    linarith
  have hlog_ineq : Real.log ((1 / 8 : ℝ) * Real.exp (-2880 * C * Real.sqrt K)) ≤
      Real.log (Real.exp (-K)) :=
    Real.log_le_log (by positivity) hexp_le2
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_exp,
    one_div, Real.log_inv] at hlog_ineq
  have hlog8 : Real.log (8 : ℝ) ≤ 3 := by
    have h1 : (8 : ℝ) ≤ Real.exp 3 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      calc (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) h2 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have := Real.log_le_log (by norm_num) h1
    rwa [Real.log_exp] at this
  have hK_eq : K = Real.sqrt K * Real.sqrt K := (Real.mul_self_sqrt hK_pos.le).symm
  nlinarith [hlog_ineq, hlog8, hsqrtK_ge, hsqrtK_ge2, hK_eq]
where
  lb_trans {a b c : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := h1.trans h2

end Papers.lipics_icalp_2019_64

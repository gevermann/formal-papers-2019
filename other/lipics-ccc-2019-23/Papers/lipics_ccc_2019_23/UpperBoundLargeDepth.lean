module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Carboni Oliveira, Rahul Santhanam,
   Srikanth Srinivasan, "Parity Helps to Compute Majority", lipics-ccc-2019-23, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2019.23. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.lipics_ccc_2019_23.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.lipics_ccc_2019_23.CircuitCombinators
import Papers.lipics_ccc_2019_23.CoinProblemUpperBound
import Papers.lipics_ccc_2019_23.SymmPolyCircuits

/-!
# Large-Depth $\mathrm{AC}^0[\oplus]$ Upper Bounds for Symmetric Functions and Majority

Formalizes the combinatorial $D_{i,j}$ bound, Theorem 4, and Theorem 1 of
Oliveira–Santhanam–Srinivasan (CCC 2019) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* **Combinatorial construction** (`combinatorial_D_ij`): Depth-`d'` (`d' ≥ 3`) $\mathrm{AC}^0$
  circuits for $D_{i,j}$ of size
  $\exp(O(\log_2(n + 2) + (\log_2(n + 2) \cdot n / |i - j|)^{1/(d' - 2)}))$
  via `coinProblem_upperBound`.
* **Theorem 4** (`theorem4`): For every `d ≥ 5`, every symmetric Boolean function on `n ≥ 2` bits
  has a depth-`d` $\mathrm{AC}^0[\oplus]$ circuit of size
  $\exp(O((\log_2 n)^K \cdot n^{2 / (3 (d - 4))}))$.
* **Theorem 1** (`theorem1`): Specializing Theorem 4 to `Cslib.majority n`.
-/

public section

namespace Papers.lipics_ccc_2019_23

open Finset
open Cslib (BitString BooleanFunction)
open Cslib.BitString (weight)

/-! ### Combinatorial construction for $D_{i,j}$ -/

private lemma subst_dup_pad_weight {n m p₁ : ℕ} (hp₁ : p₁ + 2 * n ≤ m)
    (y : BitString n) :
    weight (fun k : Fin m ↦
      match (if h1 : k.val < p₁ then Sum.inr true
        else if h2 : k.val < p₁ + n then Sum.inl ⟨k.val - p₁, by omega⟩
        else if h3 : k.val < p₁ + 2 * n then Sum.inl ⟨k.val - (p₁ + n), by omega⟩
        else Sum.inr false : Fin n ⊕ Bool) with
      | .inl idx => y idx | .inr b => b) =
      p₁ + 2 * weight y := by
  set z : BitString m := fun k : Fin m ↦
    match (if h1 : k.val < p₁ then Sum.inr true
      else if h2 : k.val < p₁ + n then Sum.inl ⟨k.val - p₁, by omega⟩
      else if h3 : k.val < p₁ + 2 * n then Sum.inl ⟨k.val - (p₁ + n), by omega⟩
      else Sum.inr false : Fin n ⊕ Bool) with
    | .inl idx => y idx | .inr b => b
  rw [Cslib.BitString.weight]
  let S0 : Finset (Fin m) := univ.filter fun k : Fin m ↦ k.val < p₁
  let S1 : Finset (Fin m) := univ.filter fun k : Fin m ↦
    ∃ (_ : p₁ ≤ k.val) (_ : k.val < p₁ + n), y ⟨k.val - p₁, by omega⟩ = true
  let S2 : Finset (Fin m) := univ.filter fun k : Fin m ↦
    ∃ (_ : p₁ + n ≤ k.val) (_ : k.val < p₁ + 2 * n), y ⟨k.val - (p₁ + n), by omega⟩ = true
  have hpart : (univ.filter fun k : Fin m ↦ z k = true) = (S0 ∪ S1) ∪ S2 := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_union, S0, S1, S2, z]
    split_ifs with h1 h2 h3
    · simp [h1]
    · constructor
      · intro hy; exact Or.inl (Or.inr ⟨by omega, h2, hy⟩)
      · rintro ((h | ⟨_, _, hy⟩) | ⟨h, _, _⟩)
        · omega
        · exact hy
        · omega
    · constructor
      · intro hy; exact Or.inr ⟨by omega, h3, hy⟩
      · rintro ((h | ⟨_, h, _⟩) | ⟨_, _, hy⟩)
        · omega
        · omega
        · exact hy
    · constructor
      · intro h; simp at h
      · rintro ((h | ⟨_, h, _⟩) | ⟨_, h, _⟩) <;> omega
  have hd01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_filter]; intro k _ h1 ⟨h2, _, _⟩; omega
  have hd012 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]; intro k hk hk2
    simp only [mem_union, mem_filter, mem_univ, true_and, S0, S1, S2] at hk hk2
    rcases hk2 with ⟨hge, _, _⟩
    rcases hk with hlt | ⟨_, hlt, _⟩ <;> omega
  rw [hpart, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01]
  have hc0 : S0.card = p₁ := by
    conv_rhs => rw [← Fintype.card_fin p₁, ← Finset.card_univ]
    refine Eq.symm (Finset.card_bij (fun i _ ↦ (⟨i.val, by omega⟩ : Fin m))
      (fun i _ ↦ mem_filter.mpr ⟨mem_univ _, i.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
      (fun k hk ↦ ⟨⟨k.val, (mem_filter.mp hk).2⟩, mem_univ _, Fin.ext rfl⟩))
  have hc1 : S1.card = weight y := by
    rw [Cslib.BitString.weight]
    refine Finset.card_bij (fun k hk ↦ ⟨k.val - p₁, by
        obtain ⟨_, _, _⟩ := (mem_filter.mp hk).2; omega⟩) ?_ ?_ ?_
    · intro k hk; obtain ⟨_, _, hy⟩ := (mem_filter.mp hk).2
      exact mem_filter.mpr ⟨mem_univ _, hy⟩
    · intro k₁ hk₁ k₂ hk₂ h
      obtain ⟨_, _, _⟩ := (mem_filter.mp hk₁).2
      obtain ⟨_, _, _⟩ := (mem_filter.mp hk₂).2
      exact Fin.ext (by have := congrArg (Fin.val : Fin n → ℕ) h; dsimp only at this; omega)
    · intro i hi
      refine ⟨⟨p₁ + i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by dsimp; omega,
        ?_⟩, Fin.ext (by simp)⟩
      simpa using (mem_filter.mp hi).2
  have hc2 : S2.card = weight y := by
    rw [Cslib.BitString.weight]
    refine Finset.card_bij (fun k hk ↦ ⟨k.val - (p₁ + n), by
        obtain ⟨_, _, _⟩ := (mem_filter.mp hk).2; omega⟩) ?_ ?_ ?_
    · intro k hk; obtain ⟨_, _, hy⟩ := (mem_filter.mp hk).2
      exact mem_filter.mpr ⟨mem_univ _, hy⟩
    · intro k₁ hk₁ k₂ hk₂ h
      obtain ⟨_, _, _⟩ := (mem_filter.mp hk₁).2
      obtain ⟨_, _, _⟩ := (mem_filter.mp hk₂).2
      exact Fin.ext (by have := congrArg (Fin.val : Fin n → ℕ) h; dsimp only at this; omega)
    · intro i hi
      refine ⟨⟨p₁ + n + i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega,
        by dsimp; omega, ?_⟩, Fin.ext (by simp)⟩
      simpa using (mem_filter.mp hi).2
  rw [hc0, hc1, hc2]; ring

/-- **Combinatorial construction for $D_{i,j}$** (Section 2.1): for every `d' ≥ 3`, there exists a
constant `C_comb > 0` such that for all `n` and `0 ≤ i, j ≤ n` with `i ≠ j`, there is an
`AC⁰` circuit of depth at most `d'` separating weights `i` and `j` of size
`≤ Real.exp (C_comb * (Real.logb 2 (n + 2) + (Real.logb 2 (n +
  2) * n / |i - j|) ^ (1 / (d' - 2))))`. -/
theorem combinatorial_D_ij (d' : ℕ) (hd' : 3 ≤ d') :
    ∃ C_comb : ℝ, 0 < C_comb ∧ ∀ (n i j : ℕ),
      i ≤ n → j ≤ n → i ≠ j →
      ∃ circ : AC0ParityCircuit n,
        circ.altDepth ≤ d' ∧
        SeparatesWeights n i j circ.eval ∧
        (circ.size : ℝ) ≤ Real.exp (C_comb * (Real.logb 2 ((n : ℝ) + 2) +
          (Real.logb 2 ((n : ℝ) + 2) * (n : ℝ) / (Int.natAbs ((i : ℤ) - j) : ℝ)) ^
            ((1 : ℝ) / ((d' : ℝ) - 2)))) := by
  obtain ⟨C0, hC0_pos, hcoin⟩ := coinProblem_upperBound d' hd'
  refine ⟨150 * C0 + 1, by positivity, ?_⟩
  have hordered : ∀ (n i j : ℕ), i ≤ n → j ≤ n → j < i →
      ∃ circ : AC0ParityCircuit n,
        circ.altDepth ≤ d' ∧
        SeparatesWeights n i j circ.eval ∧
        (circ.size : ℝ) ≤ Real.exp ((150 * C0) * (Real.logb 2 ((n : ℝ) + 2) +
          (Real.logb 2 ((n : ℝ) + 2) * (n : ℝ) / ((i - j : ℕ) : ℝ)) ^
            ((1 : ℝ) / ((d' : ℝ) - 2)))) := by
    intro n i j hi hj hji
    have hn1 : 1 ≤ n := by omega
    set r : ℕ := i - j
    have hr1 : 1 ≤ r := by omega
    have hrn : r ≤ n := by omega
    set m : ℕ := 10 * n
    have _hm10 : 10 ≤ m := by omega
    set g : ℕ := (r + 4) / 5
    have hg1 : 1 ≤ g := Nat.div_pos (by omega) (by decide)
    have hgr : g ≤ r := by dsimp [g]; omega
    have hr5g : r ≤ 5 * g := by
      have := Nat.lt_mul_div_succ (r + 4) (by decide : 0 < 5)
      dsimp [g]; omega
    have hgn : g ≤ n := hgr.trans hrn
    set p₁ : ℕ := 5 * n - g - 2 * j
    have hp₁_le : p₁ + 2 * n ≤ m := by dsimp [p₁, m]; omega
    set a : ℕ := 5 * n - g
    set b : ℕ := 5 * n + g
    set δ : ℝ := (g : ℝ) / (m : ℝ)
    have hmpos : (0 : ℝ) < m := by positivity
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hmpos (by norm_num)]
      have : (g : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgn
      have : (m : ℝ) = 10 * (n : ℝ) := by dsimp [m]; push_cast; ring
      linarith
    have ha_le : (a : ℝ) ≤ (m : ℝ) / 2 - δ * (m : ℝ) := by
      have hm_eq : (m : ℝ) = 10 * (n : ℝ) := by dsimp [m]; push_cast; ring
      have ha_eq : (a : ℝ) = 5 * (n : ℝ) - (g : ℝ) := by
        dsimp [a]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hδm : δ * (m : ℝ) = (g : ℝ) := div_mul_cancel₀ _ hmpos.ne'
      linarith
    have hb_ge : (m : ℝ) / 2 + δ * (m : ℝ) ≤ (b : ℝ) := by
      have hm_eq : (m : ℝ) = 10 * (n : ℝ) := by dsimp [m]; push_cast; ring
      have hb_eq : (b : ℝ) = 5 * (n : ℝ) + (g : ℝ) := by dsimp [b]; push_cast; ring
      have hδm : δ * (m : ℝ) = (g : ℝ) := div_mul_cancel₀ _ hmpos.ne'
      linarith
    obtain ⟨circ0, hdepth0, hprom0, hsz0⟩ := hcoin m (by omega) a b δ hδ0 hδ1 ha_le hb_ge
    let σ : Fin m → Fin n ⊕ Bool := fun k ↦
      if h1 : k.val < p₁ then Sum.inr true
      else if h2 : k.val < p₁ + n then Sum.inl ⟨k.val - p₁, by omega⟩
      else if h3 : k.val < p₁ + 2 * n then Sum.inl ⟨k.val - (p₁ + n), by omega⟩
      else Sum.inr false
    refine ⟨substInputCircuit σ circ0, (substInputCircuit_altDepth_le σ circ0).trans hdepth0,
      ⟨?_, ?_⟩, ?_⟩
    · intro y hy
      rw [substInputCircuit_eval]
      refine hprom0.2 _ ?_
      calc b ≤ p₁ + 2 * weight y := by rw [hy]; dsimp [p₁, b]; omega
        _ = _ := (subst_dup_pad_weight hp₁_le y).symm
    · intro y hy
      rw [substInputCircuit_eval]
      refine hprom0.1 _ ?_
      calc _ = p₁ + 2 * weight y := subst_dup_pad_weight hp₁_le y
        _ ≤ a := by rw [hy]; dsimp [p₁, a]; omega
    · rw [substInputCircuit_size]
      refine hsz0.trans (Real.exp_le_exp.mpr ?_)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hn2_ge3 : (3 : ℝ) ≤ (n : ℝ) + 2 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        linarith
      have h10n2_le : (m : ℝ) + 2 ≤ ((n : ℝ) + 2) ^ (3 : ℕ) := by
        have _hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have hm_eq : (m : ℝ) = 10 * (n : ℝ) := by dsimp [m]; push_cast; ring
        have _hexp : ((n : ℝ) + 2) ^ (3 : ℕ) =
            (n : ℝ) ^ 3 + 6 * (n : ℝ) ^ 2 + 12 * (n : ℝ) + 8 := by ring
        have h2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
        have h3 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
        linarith
      have hlogb_le : Real.logb 2 ((m : ℝ) + 2) ≤ 3 * Real.logb 2 ((n : ℝ) + 2) := by
        rw [Real.logb, Real.logb]
        have h1 : Real.log ((m : ℝ) + 2) ≤ Real.log (((n : ℝ) + 2) ^ (3 : ℕ)) :=
          Real.log_le_log (by positivity) h10n2_le
        rw [Real.log_pow] at h1
        have := div_le_div_of_nonneg_right h1 hlog2_pos.le
        simpa [mul_div_assoc] using this
      have hlogb_nn : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
        Real.logb_nonneg (by norm_num) (by linarith)
      have hlogb_m_nn : 0 ≤ Real.logb 2 ((m : ℝ) + 2) :=
        Real.logb_nonneg (by norm_num) (by linarith)
      have hδ_inv : 1 / δ ≤ 50 * ((n : ℝ) / (r : ℝ)) := by
        have h1 : 1 / δ = (m : ℝ) / (g : ℝ) := by dsimp [δ]; rw [one_div_div]
        rw [h1, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        have hm_eq : (m : ℝ) = 10 * (n : ℝ) := by dsimp [m]; push_cast; ring
        have hr5gR : (r : ℝ) ≤ 5 * (g : ℝ) := by exact_mod_cast hr5g
        nlinarith
      have harg_le : Real.logb 2 ((m : ℝ) + 2) / δ ≤
          150 * (Real.logb 2 ((n : ℝ) + 2) * (n : ℝ) / (r : ℝ)) := by
        rw [div_eq_mul_one_div]
        have hmul := mul_le_mul hlogb_le hδ_inv (by positivity) (by positivity)
        calc Real.logb 2 ((m : ℝ) + 2) * (1 / δ)
            ≤ 3 * Real.logb 2 ((n : ℝ) + 2) * (50 * ((n : ℝ) / (r : ℝ))) := hmul
          _ = 150 * (Real.logb 2 ((n : ℝ) + 2) * (n : ℝ) / (r : ℝ)) := by ring
      have hd'2_pos : (0 : ℝ) < (d' : ℝ) - 2 := by
        have : (3 : ℝ) ≤ d' := by exact_mod_cast hd'
        linarith
      have hd'2_le1 : (1 : ℝ) / ((d' : ℝ) - 2) ≤ 1 := by
        have : (3 : ℝ) ≤ d' := by exact_mod_cast hd'
        rw [div_le_one hd'2_pos]; linarith
      have h150_le : (150 : ℝ) ^ ((1 : ℝ) / ((d' : ℝ) - 2)) ≤ 150 := by
        calc (150 : ℝ) ^ ((1 : ℝ) / ((d' : ℝ) - 2)) ≤ (150 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hd'2_le1
          _ = 150 := Real.rpow_one 150
      have hpow_le : (Real.logb 2 ((m : ℝ) + 2) / δ) ^ ((1 : ℝ) / ((d' : ℝ) - 2)) ≤
          150 * (Real.logb 2 ((n : ℝ) + 2) * (n : ℝ) / (r : ℝ)) ^
            ((1 : ℝ) / ((d' : ℝ) - 2)) := by
        have h1 := Real.rpow_le_rpow (by positivity) harg_le (by positivity : 0 ≤
          1 / ((d' : ℝ) - 2))
        rw [Real.mul_rpow (by norm_num) (by positivity)] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right h150_le (by positivity))
      have hr_cast : ((i - j : ℕ) : ℝ) = (r : ℝ) := rfl
      rw [hr_cast]
      nlinarith
  intro n i j hi hj hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · obtain ⟨circ, hdepth, hsep, hsz⟩ := hordered n j i hj hi hij
    refine ⟨complCircuit circ, by simpa [complCircuit_altDepth] using hdepth, ?_, ?_⟩
    · constructor
      · intro x hx; rw [complCircuit_eval, hsep.2 x hx]; rfl
      · intro x hx; rw [complCircuit_eval, hsep.1 x hx]; rfl
    · rw [complCircuit_size, Nat.cast_add, Nat.cast_one]
      have habs : Int.natAbs ((i : ℤ) - j) = j - i := by omega
      rw [habs]
      set E : ℝ := (150 * C0) * (Real.logb 2 ((n : ℝ) + 2) +
        (Real.logb 2 ((n : ℝ) + 2) * (n : ℝ) / ((j - i : ℕ) : ℝ)) ^
          ((1 : ℝ) / ((d' : ℝ) - 2)))
      have hE_nn : 0 ≤ E := by
        dsimp [E]
        have : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
          Real.logb_nonneg (by norm_num) (by linarith)
        positivity
      have hge1 : 1 ≤ Real.exp E := by rw [Real.one_le_exp_iff]; exact hE_nn
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hlogb_ge1 : 1 ≤ Real.logb 2 ((n : ℝ) + 2) := by
        rw [Real.logb, one_le_div (Real.log_pos (by norm_num))]
        exact Real.log_le_log (by norm_num) (by linarith)
      have hpow_nn : 0 ≤ (Real.logb 2 ((n : ℝ) + 2) * (n : ℝ) / ((j - i : ℕ) : ℝ)) ^
          ((1 : ℝ) / ((d' : ℝ) - 2)) := by positivity
      calc (circ.size : ℝ) + 1 ≤ Real.exp E + 1 := by linarith
        _ ≤ 2 * Real.exp E := by linarith
        _ ≤ Real.exp 1 * Real.exp E := mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos _).le
        _ = Real.exp (1 + E) := (Real.exp_add 1 E).symm
        _ ≤ Real.exp ((150 * C0 + 1) * (Real.logb 2 ((n : ℝ) + 2) +
              (Real.logb 2 ((n : ℝ) + 2) * (n : ℝ) / ((j - i : ℕ) : ℝ)) ^
                ((1 : ℝ) / ((d' : ℝ) - 2)))) := by
            apply Real.exp_le_exp.mpr
            dsimp [E]; nlinarith
  · obtain ⟨circ, hdepth, hsep, hsz⟩ := hordered n i j hi hj hji
    refine ⟨circ, hdepth, hsep, hsz.trans (Real.exp_le_exp.mpr ?_)⟩
    have habs : Int.natAbs ((i : ℤ) - j) = i - j := by omega
    rw [habs]
    have hlogb_nn : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    have hpow_nn : 0 ≤ (Real.logb 2 ((n : ℝ) + 2) * (n : ℝ) / ((i - j : ℕ) : ℝ)) ^
        ((1 : ℝ) / ((d' : ℝ) - 2)) := by positivity
    nlinarith

/-! ### Theorem 4 and Theorem 1 -/

private lemma weight_lt_rep {n : ℕ} (i : Fin (n + 1)) :
    weight (fun k : Fin n ↦ decide (k.val < i.val)) = i.val := by
  rw [Cslib.BitString.weight]
  conv_rhs => rw [← Fintype.card_fin i.val, ← Finset.card_univ]
  refine Eq.symm (Finset.card_bij (fun j _ ↦ (⟨j.val, by omega⟩ : Fin n))
    (fun j _ ↦ mem_filter.mpr ⟨mem_univ _, by simp [j.isLt]⟩)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
    (fun k hk ↦ ⟨⟨k.val, by simpa using (mem_filter.mp hk).2⟩, mem_univ _, Fin.ext rfl⟩))

/-- **Theorem 4** (Section 2.1): For every integer `d ≥ 5`, there exist `C > 0` and `K : ℕ` such
that any symmetric Boolean function `f` on `n ≥ 2` bits is computed by an `AC⁰[⊕]` circuit of
depth at most `d` and size `≤ Real.exp (C * (Real.logb 2 n) ^ K * n ^ (2 / (3 * (d - 4))))`. -/
theorem theorem4 (d : ℕ) (hd : 5 ≤ d) :
    ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ (f : BooleanFunction n),
      f.IsSymmetric → ∃ circ : AC0ParityCircuit n,
        circ.altDepth ≤ d ∧
        (circ.size : ℝ) ≤ Real.exp (C * (Real.logb 2 (n : ℝ)) ^ K *
          (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - 4)))) ∧
        ∀ x : BitString n, circ.eval x = f x := by
  set d' : ℕ := d - 2
  have hd' : 3 ≤ d' := by omega
  obtain ⟨C_alg, hC_alg, halg⟩ := algebraic_D_ij d' hd'
  obtain ⟨C_comb, hC_comb, hcomb⟩ := combinatorial_D_ij d' hd'
  refine ⟨max (4 * C_alg) (4 * C_comb) + 5, 1, by positivity, ?_⟩
  intro n hn f hf
  have hDij : ∀ (i j : Fin (n + 1)), i ≠ j → ∃ D : AC0ParityCircuit n,
      D.altDepth ≤ d' ∧ SeparatesWeights n i.val j.val D.eval ∧
      (D.size : ℝ) ≤ Real.exp (max (4 * C_alg) (4 * C_comb) * Real.logb 2 (n : ℝ) *
        (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - 4)))) := by
    intro i j hij
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hlogb_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.logb, one_le_div hlog2_pos]; exact Real.log_le_log (by norm_num) hnR
    have hn2_le_sq : (n : ℝ) + 2 ≤ (n : ℝ) ^ (2 : ℕ) := by nlinarith
    have hlog_n2 : Real.log ((n : ℝ) + 2) ≤ 2 * Real.logb 2 (n : ℝ) := by
      have h1 : Real.log ((n : ℝ) + 2) ≤ Real.log ((n : ℝ) ^ (2 : ℕ)) :=
        Real.log_le_log (by positivity) hn2_le_sq
      rw [Real.log_pow, show Real.log (n : ℝ) = Real.log 2 * Real.logb 2 (n : ℝ) by
        rw [Real.logb, mul_div_cancel₀ _ hlog2_pos.ne']] at h1
      push_cast at h1
      nlinarith
    have hlogb_n2 : Real.logb 2 ((n : ℝ) + 2) ≤ 2 * Real.logb 2 (n : ℝ) := by
      rw [Real.logb, Real.logb]
      have h1 : Real.log ((n : ℝ) + 2) ≤ Real.log ((n : ℝ) ^ (2 : ℕ)) :=
        Real.log_le_log (by positivity) hn2_le_sq
      rw [Real.log_pow] at h1
      have := div_le_div_of_nonneg_right h1 hlog2_pos.le
      simpa [mul_div_assoc] using this
    have hdR : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd4_pos : (0 : ℝ) < (d : ℝ) - 4 := by linarith
    have hnpow_ge1 : 1 ≤ (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - 4))) :=
      Real.one_le_rpow hn_ge1 (by positivity)
    set r : ℕ := Int.natAbs ((i.val : ℤ) - j.val)
    have hr1 : 1 ≤ r := by
      have : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      omega
    have _hrn : r ≤ n := by omega
    by_cases hsmall : (r : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3)
    · obtain ⟨D, hD_dep, hD_sep, hD_sz⟩ :=
        halg n i.val j.val (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
          (fun h ↦ hij (Fin.ext h))
      refine ⟨D, hD_dep, hD_sep, hD_sz.trans ?_⟩
      rw [Real.rpow_def_of_pos (by positivity)]
      apply Real.exp_le_exp.mpr
      have hd'1_eq : (d' : ℝ) - 1 = (d : ℝ) - 3 := by
        have : (d' : ℝ) + 2 = (d : ℝ) := by exact_mod_cast (by omega : d' + 2 = d)
        linarith
      have hd'1_pos : (0 : ℝ) < (d' : ℝ) - 1 := by linarith
      have hr_pow : (r : ℝ) ^ ((2 : ℝ) / ((d' : ℝ) - 1)) ≤
          (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - 4))) := by
        have h1 : (r : ℝ) ^ ((2 : ℝ) / ((d' : ℝ) - 1)) ≤
            ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ ((2 : ℝ) / ((d' : ℝ) - 1)) :=
          Real.rpow_le_rpow (by positivity) hsmall (by positivity)
        rw [← Real.rpow_mul (by positivity)] at h1
        have hexp_le : (1 : ℝ) / 3 * ((2 : ℝ) / ((d' : ℝ) - 1)) ≤
            (2 : ℝ) / (3 * ((d : ℝ) - 4)) := by
          rw [hd'1_eq, div_mul_div_comm, one_mul]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le)
      have hr_le2 : (r : ℝ) ^ ((2 : ℝ) / ((d' : ℝ) - 1)) + 1 ≤
          2 * (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - 4))) := by linarith
      have hmul := mul_le_mul hlog_n2
        (mul_le_mul_of_nonneg_left hr_le2 hC_alg.le) (by positivity) (by positivity)
      calc Real.log ((n : ℝ) + 2) *
            (C_alg * ((r : ℝ) ^ ((2 : ℝ) / ((d' : ℝ) - 1)) + 1))
          ≤ 2 * Real.logb 2 (n : ℝ) *
              (C_alg * (2 * (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - 4))))) :=
            hmul
        _ = (4 * C_alg) * Real.logb 2 (n : ℝ) * (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - 4))) := by
            ring
        _ ≤ max (4 * C_alg) (4 * C_comb) * Real.logb 2 (n : ℝ) *
              (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - 4))) := by
            gcongr; exact le_max_left _ _
    · push Not at hsmall
      obtain ⟨D, hD_dep, hD_sep, hD_sz⟩ :=
        hcomb n i.val j.val (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
          (fun h ↦ hij (Fin.ext h))
      refine ⟨D, hD_dep, hD_sep, hD_sz.trans (Real.exp_le_exp.mpr ?_)⟩
      have hd'2_eq : (d' : ℝ) - 2 = (d : ℝ) - 4 := by
        have : (d' : ℝ) + 2 = (d : ℝ) := by exact_mod_cast (by omega : d' + 2 = d)
        linarith
      rw [hd'2_eq]
      have hdiv_le : (n : ℝ) / (r : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
        have h1 : (n : ℝ) / (r : ℝ) ≤ (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsmall.le
        have h2 : (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
          conv_lhs => enter [1]; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_sub (by positivity)]
          norm_num
        exact h1.trans_eq h2
      have harg_le : Real.logb 2 ((n : ℝ) + 2) * (n : ℝ) / (r : ℝ) ≤
          (2 * Real.logb 2 (n : ℝ)) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [mul_div_assoc]
        exact mul_le_mul hlogb_n2 hdiv_le (by positivity) (by positivity)
      have hlogb_n2_nn : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
        Real.logb_nonneg (by norm_num) (by linarith)
      have hpow_le : (Real.logb 2 ((n : ℝ) + 2) * (n : ℝ) / (r : ℝ)) ^
            ((1 : ℝ) / ((d : ℝ) - 4)) ≤
          (2 * Real.logb 2 (n : ℝ)) * (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - 4))) := by
        have h1 := Real.rpow_le_rpow (by positivity) harg_le
          (by positivity : 0 ≤ 1 / ((d : ℝ) - 4))
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)] at h1
        have h2 : (2 * Real.logb 2 (n : ℝ)) ^ ((1 : ℝ) / ((d : ℝ) - 4)) ≤
            2 * Real.logb 2 (n : ℝ) := by
          have hexp1 : (1 : ℝ) / ((d : ℝ) - 4) ≤ 1 := by rw [div_le_one hd4_pos]; linarith
          calc (2 * Real.logb 2 (n : ℝ)) ^ ((1 : ℝ) / ((d : ℝ) - 4))
              ≤ (2 * Real.logb 2 (n : ℝ)) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) hexp1
            _ = 2 * Real.logb 2 (n : ℝ) := Real.rpow_one _
        have h3 : ((2 : ℝ) / 3) * (1 / ((d : ℝ) - 4)) = 2 / (3 * ((d : ℝ) - 4)) := by
          rw [div_mul_div_comm, mul_one]
        rw [h3] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
      have hsum_le : Real.logb 2 ((n : ℝ) + 2) +
            (Real.logb 2 ((n : ℝ) + 2) * (n : ℝ) / (r : ℝ)) ^ ((1 : ℝ) / ((d : ℝ) - 4)) ≤
          4 * Real.logb 2 (n : ℝ) * (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - 4))) := by
        have h1 : Real.logb 2 ((n : ℝ) + 2) ≤ 2 * Real.logb 2 (n : ℝ) *
            (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - 4))) := by
          have := le_mul_of_one_le_right (by positivity : 0 ≤ 2 * Real.logb 2 (n : ℝ)) hnpow_ge1
          linarith
        linarith
      calc C_comb * (Real.logb 2 ((n : ℝ) + 2) +
              (Real.logb 2 ((n : ℝ) + 2) * (n : ℝ) / (r : ℝ)) ^ ((1 : ℝ) / ((d : ℝ) - 4)))
          ≤ C_comb * (4 * Real.logb 2 (n : ℝ) * (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - 4)))) :=
            mul_le_mul_of_nonneg_left hsum_le hC_comb.le
        _ = (4 * C_comb) * Real.logb 2 (n : ℝ) * (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - 4))) := by
            ring
        _ ≤ max (4 * C_alg) (4 * C_comb) * Real.logb 2 (n : ℝ) *
              (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - 4))) := by
            gcongr; exact le_max_right _ _
  let rep : Fin (n + 1) → BitString n := fun i k ↦ decide (k.val < i.val)
  let S : Finset (Fin (n + 1)) := univ.filter fun i : Fin (n + 1) ↦ f (rep i) = true
  let E_circ : Fin (n + 1) → AC0ParityCircuit n := fun i ↦
    let others := univ.erase i
    bigAndCircuit fun idx : Fin others.card ↦
      (hDij i ((others.equivFin).symm idx).1 (by
        have hmem := ((others.equivFin).symm idx).2
        rw [mem_erase] at hmem
        exact hmem.1.symm)).choose
  let circ : AC0ParityCircuit n :=
    bigOrCircuit fun idx : Fin S.card ↦ E_circ ((S.equivFin).symm idx).1
  refine ⟨circ, ?_, ?_, ?_⟩
  · refine (bigOrCircuit_altDepth_le _).trans ?_
    refine (Nat.add_le_add_right (Finset.sup_le (a := d' + 1) fun idx _ ↦ ?_) 1).trans (by omega)
    refine (bigAndCircuit_altDepth_le _).trans ?_
    refine (Nat.add_le_add_right (Finset.sup_le (a := d') fun j _ ↦ ?_) 1).trans (by omega)
    exact (hDij _ _ (mem_erase.mp ((univ.erase _).equivFin.symm j).2).1.symm).choose_spec.1
  · set B_exp : ℝ := max (4 * C_alg) (4 * C_comb) * Real.logb 2 (n : ℝ) *
        (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - 4)))
    have hB_nn : 0 ≤ B_exp := by
      dsimp [B_exp]
      have : 0 ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
      positivity
    have hE_sz : ∀ i : Fin (n + 1), (E_circ i).size ≤ n * Nat.ceil (Real.exp B_exp) + 1 := by
      intro i
      dsimp only [E_circ]
      rw [bigAndCircuit_size]
      have hcard : (univ.erase i).card = n := by
        rw [Finset.card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; omega
      refine (Nat.add_le_add_right (Finset.sum_le_sum
        (g := fun _ : Fin (univ.erase i).card ↦ Nat.ceil (Real.exp B_exp))
        fun idx _ ↦ Nat.cast_le.mp ((hDij i _
          (mem_erase.mp ((univ.erase i).equivFin.symm idx).2).1.symm).choose_spec.2.2.trans
          (Nat.le_ceil _)))
        1).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hcard]
    have hcirc_sz : circ.size ≤ (n + 1) * (n * Nat.ceil (Real.exp B_exp) + 1) + 1 := by
      dsimp only [circ]
      rw [bigOrCircuit_size]
      have hScard : S.card ≤ n + 1 :=
        (Finset.card_filter_le _ _).trans_eq (by simp)
      have hsum : (∑ idx : Fin S.card, (E_circ ((S.equivFin).symm idx).1).size) ≤
          S.card * (n * Nat.ceil (Real.exp B_exp) + 1) :=
        (Finset.sum_le_sum fun idx _ ↦ hE_sz ((S.equivFin).symm idx).1).trans_eq (by simp)
      calc (∑ idx : Fin S.card, (E_circ ((S.equivFin).symm idx).1).size) + 1
          ≤ S.card * (n * Nat.ceil (Real.exp B_exp) + 1) + 1 := by omega
        _ ≤ (n + 1) * (n * Nat.ceil (Real.exp B_exp) + 1) + 1 := by gcongr
    have hcirc_szR : (circ.size : ℝ) ≤
        ((n : ℝ) + 1) * ((n : ℝ) * (Real.exp B_exp + 1) + 1) + 1 := by
      have h1 : (circ.size : ℝ) ≤
        ((n : ℝ) + 1) * ((n : ℝ) * (Nat.ceil (Real.exp B_exp) : ℝ) + 1) + 1 := by
        exact_mod_cast hcirc_sz
      have hceil : (Nat.ceil (Real.exp B_exp) : ℝ) ≤ Real.exp B_exp + 1 :=
        (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
      exact h1.trans (by gcongr)
    have hexp_ge1 : 1 ≤ Real.exp B_exp := by rw [Real.one_le_exp_iff]; exact hB_nn
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpoly : (circ.size : ℝ) ≤ (n : ℝ) ^ (5 : ℕ) * Real.exp B_exp := by
      have h1 : ((n : ℝ) + 1) * ((n : ℝ) * (Real.exp B_exp + 1) + 1) + 1 ≤
          8 * (n : ℝ) ^ (2 : ℕ) * Real.exp B_exp := by
        have hne : (n : ℝ) * Real.exp B_exp ≤ (n : ℝ) ^ (2 : ℕ) * Real.exp B_exp := by
          have : (n : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by nlinarith
          exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
        have hn2 : (n : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) ^ (2 : ℕ) * Real.exp B_exp :=
          le_mul_of_one_le_right (sq_nonneg _) hexp_ge1
        nlinarith
      have h2 : 8 * (n : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) ^ (5 : ℕ) := by
        have h8 : (8 : ℝ) ≤ (n : ℝ) ^ (3 : ℕ) := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hnR 3
          norm_num at this; exact this
        calc 8 * (n : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) ^ (3 : ℕ) * (n : ℝ) ^ (2 : ℕ) := by gcongr
          _ = (n : ℝ) ^ (5 : ℕ) := by ring
      exact hcirc_szR.trans (h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le))
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hlogb_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.logb, one_le_div hlog2_pos]; exact Real.log_le_log (by norm_num) hnR
    have hd4_pos : (0 : ℝ) < (d : ℝ) - 4 := by
      have : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hnpow_ge1 : 1 ≤ (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - 4))) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have hn5_exp : (n : ℝ) ^ (5 : ℕ) ≤ Real.exp (5 * Real.logb 2 (n : ℝ) *
        (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - 4)))) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
      apply Real.exp_le_exp.mpr
      have hleq : Real.log (n : ℝ) = Real.log 2 * Real.logb 2 (n : ℝ) := by
        rw [Real.logb, mul_div_cancel₀ _ hlog2_pos.ne']
      rw [hleq]
      have h1 : Real.log 2 * Real.logb 2 (n : ℝ) * 5 ≤ 5 * Real.logb 2 (n : ℝ) := by nlinarith
      have h2 : 5 * Real.logb 2 (n : ℝ) ≤ 5 * Real.logb 2 (n : ℝ) *
          (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - 4))) :=
        le_mul_of_one_le_right (by positivity) hnpow_ge1
      linarith
    refine hpoly.trans ((mul_le_mul_of_nonneg_right hn5_exp (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [B_exp]
    rw [pow_one]
    linarith
  · intro x
    rw [Bool.eq_iff_iff]
    dsimp only [circ]
    rw [bigOrCircuit_eval, decide_eq_true_eq]
    constructor
    · rintro ⟨idx, hidx⟩
      set i := ((S.equivFin).symm idx).1
      have hiS : i ∈ S := ((S.equivFin).symm idx).2
      have hfi : f (rep i) = true := (mem_filter.mp hiS).2
      dsimp only [E_circ] at hidx
      rw [bigAndCircuit_eval, decide_eq_true_eq] at hidx
      have hw_eq : weight x = i.val := by
        by_contra hne
        let j : Fin (n + 1) := ⟨weight x,
          Nat.lt_succ_of_le ((Cslib.BitString.weight_le x).trans_eq (Fintype.card_fin n))⟩
        have hji : j ≠ i := fun h ↦ hne (congrArg Fin.val h)
        let others := univ.erase i
        have hj_mem : j ∈ others := mem_erase.mpr ⟨hji, mem_univ j⟩
        have hj_eval := hidx (others.equivFin ⟨j, hj_mem⟩)
        have hfalse := (hDij i ((others.equivFin).symm (others.equivFin ⟨j, hj_mem⟩)).1 (by
          have hmem := ((others.equivFin).symm (others.equivFin ⟨j, hj_mem⟩)).2
          rw [mem_erase] at hmem
          exact hmem.1.symm)).choose_spec.2.1.2 x (by simp [j])
        rw [hfalse] at hj_eval
        exact Bool.false_ne_true hj_eval
      have hsymm := hf (rep i) x (by rw [weight_lt_rep, hw_eq])
      rwa [← hsymm]
    · intro hfx
      let i : Fin (n + 1) :=
        ⟨weight x, Nat.lt_succ_of_le ((Cslib.BitString.weight_le x).trans_eq (Fintype.card_fin n))⟩
      have hsymm := hf x (rep i) (by rw [weight_lt_rep])
      have hfi : f (rep i) = true := hsymm.symm.trans hfx
      have hiS : i ∈ S := mem_filter.mpr ⟨mem_univ i, hfi⟩
      refine ⟨S.equivFin ⟨i, hiS⟩, ?_⟩
      dsimp only [E_circ]
      rw [Equiv.symm_apply_apply, bigAndCircuit_eval, decide_eq_true_eq]
      intro idx
      exact (hDij i ((univ.erase i).equivFin.symm idx).1
        (mem_erase.mp ((univ.erase i).equivFin.symm idx).2).1.symm).choose_spec.2.1.1 x rfl

/-- **Theorem 1** (Section 1.1): For every integer `d ≥ 5`, there exist `C > 0` and `K : ℕ` such
that Majority on `n ≥ 2` bits is computed by an `AC⁰[⊕]` circuit of depth at most `d` and size
`≤ Real.exp (C * (Real.logb 2 n) ^ K * n ^ (2 / (3 * (d - 4))))`. -/
theorem theorem1 (d : ℕ) (hd : 5 ≤ d) :
    ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∃ circ : AC0ParityCircuit n,
        circ.altDepth ≤ d ∧
        (circ.size : ℝ) ≤ Real.exp (C * (Real.logb 2 (n : ℝ)) ^ K *
          (n : ℝ) ^ ((2 : ℝ) / (3 * ((d : ℝ) - 4)))) ∧
        ∀ x : BitString n, circ.eval x = Cslib.majority n x := by
  obtain ⟨C, K, hC, hthm4⟩ := theorem4 d hd
  refine ⟨C, K, hC, fun n hn ↦ hthm4 n hn (Cslib.majority n) ?_⟩
  intro x y hxy
  rw [Bool.eq_iff_iff, Cslib.majority_eq_true_iff, Cslib.majority_eq_true_iff, hxy]

end Papers.lipics_ccc_2019_23

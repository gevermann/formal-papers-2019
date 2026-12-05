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

public import Papers.lipics_ccc_2019_23.CircuitCombinators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.3 (Lemma 11): Modified Amano Depth-3 Formula Construction

Formalizes Lemma 11 of Oliveira–Santhanam–Srinivasan (CCC 2019), a modified version of
Amano's random depth-3 $\wedge\vee\wedge$ formula construction for threshold gaps
$(m(1/2 - \delta), m/2)$ with $0 < \delta \le 1 / (C_0 \log_2 m)$.

## Main results

* `Papers.«lipics-ccc-2019-23».lemma11`: Existence of a finite uniform random depth-3
  $\wedge\vee\wedge$ (`HasAndOutput`, `altDepth ≤ 3`) circuit distribution of size
  $\exp(O(\sqrt{(\log_2 m)/\delta}))$ rejecting every input of weight $\le m(1/2 - \delta)$
  with probability $1$ and accepting every input of weight $\ge m/2$ with probability $\ge 3/4$.
-/

public section

namespace Papers.lipics_ccc_2019_23

open Finset BooleanCircuit Computability.RazborovYaoKleene
open Cslib (BitString BooleanFunction)
open Cslib.BitString (weight)

/-! ### Elementary real inequalities -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    rw [le_inv_comm₀ (by norm_num) hpos] at h1
    norm_num at h1
    exact h1
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h2

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma one_sub_ge_exp_neg_div {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.exp (-x / (1 - x)) ≤ 1 - x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hexp : (1 - x)⁻¹ ≤ Real.exp (x / (1 - x)) := by
    have hadd := Real.add_one_le_exp (x / (1 - x))
    have heq : x / (1 - x) + 1 = (1 - x)⁻¹ := by
      field_simp [h1x.ne']
      ring
    linarith
  rw [show -x / (1 - x) = -(x / (1 - x)) by ring, Real.exp_neg, inv_eq_one_div,
    div_le_iff₀ (Real.exp_pos _)]
  have hmul : 1 ≤ (1 - x) * Real.exp (x / (1 - x)) := by
    calc (1 : ℝ) = (1 - x) * (1 - x)⁻¹ := by field_simp [h1x.ne']
      _ ≤ (1 - x) * Real.exp (x / (1 - x)) := mul_le_mul_of_nonneg_left hexp h1x.le
  linarith

private lemma exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  rw [show -2 * u = -(2 * u) by ring, Real.exp_neg, inv_eq_one_div,
    div_le_iff₀ (Real.exp_pos _)]
  have hexp2 : 1 + 2 * u + 2 * u ^ 2 ≤ Real.exp (2 * u) := by
    have h := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * u by linarith) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    push_cast at h
    linarith
  have hpoly : 1 ≤ (1 - u) * (1 + 2 * u + 2 * u ^ 2) := by
    have : (1 - u) * (1 + 2 * u + 2 * u ^ 2) - 1 = u * (1 - 2 * u ^ 2) := by ring
    nlinarith
  nlinarith

private lemma one_hundred_mul_add_two_le_two_pow {n : ℕ} (hn : 10 ≤ n) :
    100 * n + 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ']
    omega

private lemma two_hundred_mul_add_three_le_two_pow {ℓ : ℕ} (hℓ : 40 ≤ ℓ) :
    200 * (ℓ : ℝ) + 3 ≤ (2 : ℝ) ^ ℓ := by
  have hsub2 : 100 * (ℓ - 2) + 2 ≤ 2 ^ (ℓ - 2) :=
    one_hundred_mul_add_two_le_two_pow (by omega)
  have h4mul : 4 * (100 * (ℓ - 2) + 2) ≤ 2 ^ ℓ := by
    calc 4 * (100 * (ℓ - 2) + 2) ≤ 4 * 2 ^ (ℓ - 2) := Nat.mul_le_mul_left 4 hsub2
      _ = 2 ^ 2 * 2 ^ (ℓ - 2) := by norm_num
      _ = 2 ^ (2 + (ℓ - 2)) := (pow_add 2 2 (ℓ - 2)).symm
      _ = 2 ^ ℓ := by congr 1; omega
  have hfin : 200 * ℓ + 3 ≤ 4 * (100 * (ℓ - 2) + 2) := by omega
  exact_mod_cast hfin.trans h4mul

/-! ### Finite product counting helpers -/

private lemma card_filter_pi_all {α : Type*} [Fintype α] (P : α → Bool) (k : ℕ) :
    (univ.filter fun f : Fin k → α ↦ ∀ i : Fin k, P (f i) = true).card =
      (univ.filter fun x : α ↦ P x = true).card ^ k := by
  have heq : (univ.filter fun f : Fin k → α ↦ ∀ i : Fin k, P (f i) = true) =
      Fintype.piFinset (fun _ : Fin k ↦ univ.filter fun x : α ↦ P x = true) := by
    ext f
    simp [Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_pi_exists_false {α : Type*} [Fintype α]
    (g : α → Bool) {k : ℕ} :
    (univ.filter fun f : Fin k → α ↦ ∃ i : Fin k, g (f i) = false).card ≤
      k * (univ.filter fun x : α ↦ g x = false).card * (Fintype.card α) ^ (k - 1) := by
  classical
  have hunion : (univ.filter fun f : Fin k → α ↦ ∃ i : Fin k, g (f i) = false) =
      univ.biUnion (fun i : Fin k ↦ univ.filter fun f : Fin k → α ↦ g (f i) = false) := by
    ext f
    simp
  rw [hunion]
  refine (Finset.card_biUnion_le).trans ?_
  have hfiber : ∀ i : Fin k,
      (univ.filter fun f : Fin k → α ↦ g (f i) = false).card =
        (univ.filter fun x : α ↦ g x = false).card * (Fintype.card α) ^ (k - 1) := by
    intro i
    have hpi : (univ.filter fun f : Fin k → α ↦ g (f i) = false) =
        Fintype.piFinset (fun j : Fin k ↦
          if j = i then (univ.filter fun x : α ↦ g x = false) else univ) := by
      ext f
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro hi j
        split_ifs with hji
        · subst hji; exact mem_filter.mpr ⟨mem_univ _, hi⟩
        · exact mem_univ _
      · intro h
        have hi := h i
        simp only [↓reduceIte, mem_filter, mem_univ, true_and] at hi
        exact hi
    rw [hpi, Fintype.card_piFinset, ← Finset.mul_prod_erase univ _ (mem_univ i)]
    simp only [↓reduceIte]
    congr 1
    have hconst : ∀ j ∈ univ.erase i,
        (if j = i then (univ.filter fun x : α ↦ g x = false) else univ).card =
          Fintype.card α := by
      intro j hj
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (mem_erase.mp hj).1), card_univ]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_erase_of_mem (mem_univ i),
      card_univ, Fintype.card_fin]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring_nf
  exact le_rfl

/-! ### Explicit Amano depth-3 circuit family -/

private def amanoClause {m ℓ : ℕ} (ω : Fin ℓ → Fin m) : AC0ParityCircuit m where
  size := 1
  gates _ := .inf (Finset.univ.image fun k : Fin ℓ ↦ BooleanCircuit.Wire.input (ω k))
  output := .gate ⟨0, Nat.zero_lt_one⟩

private lemma amanoClause_size {m ℓ : ℕ} (ω : Fin ℓ → Fin m) : (amanoClause ω).size = 1 := rfl

private lemma amanoClause_altDepth {m ℓ : ℕ} (ω : Fin ℓ → Fin m) :
    (amanoClause ω).altDepth = 1 := by
  rw [ModPCircuit.altDepth_def]
  unfold amanoClause
  simp only [Wire.depthVal_gate]
  rw [ModPCircuit.gateAltDepth_eq]
  simp

private lemma amanoClause_eval {m ℓ : ℕ} (ω : Fin ℓ → Fin m) (a : BitString m) :
    (amanoClause ω).eval a = true ↔ ∀ k : Fin ℓ, a (ω k) = true := by
  rw [ModPCircuit.eval_def]
  unfold amanoClause
  simp only [Wire.evalVal_gate]
  rw [ModPCircuit.gateVal_eq]
  simp only [ModPGate.evalBool_inf, Finset.inf_image, Function.comp_def, Wire.evalVal_input]
  rw [← top_eq_true, Finset.inf_eq_top_iff]
  simp [top_eq_true]

private noncomputable def amanoF2 {m ℓ L : ℕ} (ω : Fin L → Fin ℓ → Fin m) :
    AC0ParityCircuit m :=
  bigOrCircuit (fun j : Fin L ↦ amanoClause (ω j))

private lemma amanoF2_size {m ℓ L : ℕ} (ω : Fin L → Fin ℓ → Fin m) :
    (amanoF2 ω).size = L + 1 := by
  rw [amanoF2, bigOrCircuit_size]
  simp [amanoClause_size]

private lemma amanoF2_altDepth_le {m ℓ L : ℕ} (ω : Fin L → Fin ℓ → Fin m) :
    (amanoF2 ω).altDepth ≤ 2 := by
  rw [amanoF2]
  refine (bigOrCircuit_altDepth_le _).trans ?_
  have hsup : (univ.sup fun j : Fin L ↦ (amanoClause (ω j)).altDepth) ≤ 1 :=
    Finset.sup_le fun j _ ↦ by rw [amanoClause_altDepth]
  omega

private lemma amanoF2_eval {m ℓ L : ℕ} (ω : Fin L → Fin ℓ → Fin m) (a : BitString m) :
    (amanoF2 ω).eval a = true ↔ ∃ j : Fin L, (amanoClause (ω j)).eval a = true := by
  rw [amanoF2, bigOrCircuit_eval, decide_eq_true_eq]

private noncomputable def amanoF3Raw {m ℓ L M : ℕ} (ω : Fin M → Fin L → Fin ℓ → Fin m) :
    AC0ParityCircuit m :=
  bigAndCircuit (fun i : Fin M ↦ amanoF2 (ω i))

private lemma amanoF3Raw_hasAndOutput {m ℓ L M : ℕ} (ω : Fin M → Fin L → Fin ℓ → Fin m) :
    HasAndOutput (amanoF3Raw ω) :=
  bigAndCircuit_hasAndOutput _

private lemma amanoF3Raw_size {m ℓ L M : ℕ} (ω : Fin M → Fin L → Fin ℓ → Fin m) :
    (amanoF3Raw ω).size = M * (L + 1) + 1 := by
  rw [amanoF3Raw, bigAndCircuit_size]
  simp [amanoF2_size]

private lemma amanoF3Raw_altDepth_le {m ℓ L M : ℕ} (ω : Fin M → Fin L → Fin ℓ → Fin m) :
    (amanoF3Raw ω).altDepth ≤ 3 := by
  rw [amanoF3Raw]
  refine (bigAndCircuit_altDepth_le _).trans ?_
  have hsup : (univ.sup fun i : Fin M ↦ (amanoF2 (ω i)).altDepth) ≤ 2 :=
    Finset.sup_le fun i _ ↦ amanoF2_altDepth_le (ω i)
  omega

private lemma amanoF3Raw_eval {m ℓ L M : ℕ} (ω : Fin M → Fin L → Fin ℓ → Fin m)
    (a : BitString m) :
    (amanoF3Raw ω).eval a = true ↔ ∀ i : Fin M, (amanoF2 (ω i)).eval a = true := by
  rw [amanoF3Raw, bigAndCircuit_eval, decide_eq_true_eq]

/-! ### Helper probability bounds for F₁, F₂, F₃' -/

private lemma amano_f1_prob {m ℓ : ℕ} (hm : 0 < m) (a : BitString m) :
    ((univ.filter fun ω₁ : Fin ℓ → Fin m ↦ (amanoClause ω₁).eval a = true).card : ℝ) /
      (Fintype.card (Fin ℓ → Fin m) : ℝ) = ((weight a : ℝ) / (m : ℝ)) ^ ℓ := by
  have _hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hfilt : (univ.filter fun ω₁ : Fin ℓ → Fin m ↦ (amanoClause ω₁).eval a = true) =
      univ.filter fun ω₁ : Fin ℓ → Fin m ↦ ∀ k : Fin ℓ, a (ω₁ k) = true := by
    ext ω₁; simp [amanoClause_eval]
  rw [hfilt, card_filter_pi_all, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, weight]
  push_cast
  rw [div_pow]

private lemma amano_f2_fail_prob {m ℓ L : ℕ} (hm : 0 < m) (a : BitString m) :
    ((univ.filter fun ω₂ : Fin L → Fin ℓ → Fin m ↦ (amanoF2 ω₂).eval a = false).card : ℝ) /
      (Fintype.card (Fin L → Fin ℓ → Fin m) : ℝ) =
      (1 - ((weight a : ℝ) / (m : ℝ)) ^ ℓ) ^ L := by
  let Ω₁ := Fin ℓ → Fin m
  have : Nonempty Ω₁ := ⟨fun _ ↦ ⟨0, hm⟩⟩
  have hfilt : (univ.filter fun ω₂ : Fin L → Ω₁ ↦ (amanoF2 ω₂).eval a = false) =
      univ.filter fun ω₂ : Fin L → Ω₁ ↦ ∀ j : Fin L, (!(amanoClause (ω₂ j)).eval a) = true := by
    ext ω₂
    simp only [mem_filter, mem_univ, true_and, Bool.not_eq_true']
    constructor
    · intro h j
      by_contra hne
      have h2 := (amanoF2_eval ω₂ a).mpr ⟨j, Bool.eq_true_of_not_eq_false hne⟩
      rw [h] at h2; cases h2
    · intro h
      by_contra hne
      obtain ⟨j, hj⟩ := (amanoF2_eval ω₂ a).mp (Bool.eq_true_of_not_eq_false hne)
      rw [h j] at hj; cases hj
  rw [hfilt, card_filter_pi_all (fun ω₁ : Ω₁ ↦ !(amanoClause ω₁).eval a) L,
    Fintype.card_fun, Fintype.card_fin]
  have hcompl : (univ.filter fun ω₁ : Ω₁ ↦ (!(amanoClause ω₁).eval a) = true).card =
      Fintype.card Ω₁ - (univ.filter fun ω₁ : Ω₁ ↦ (amanoClause ω₁).eval a = true).card := by
    have hdisj : Disjoint
        (univ.filter fun ω₁ : Ω₁ ↦ (!(amanoClause ω₁).eval a) = true)
        (univ.filter fun ω₁ : Ω₁ ↦ (amanoClause ω₁).eval a = true) := by
      rw [Finset.disjoint_filter]
      intro ω₁ _ h1 h2; simp [h2] at h1
    have hunion : (univ.filter fun ω₁ : Ω₁ ↦ (!(amanoClause ω₁).eval a) = true) ∪
        (univ.filter fun ω₁ : Ω₁ ↦ (amanoClause ω₁).eval a = true) = univ := by
      ext ω₁; simp
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, card_univ] at this
    omega
  have hle : (univ.filter fun ω₁ : Ω₁ ↦ (amanoClause ω₁).eval a = true).card ≤
      Fintype.card Ω₁ := (Finset.card_filter_le _ _).trans_eq card_univ
  rw [hcompl, Nat.cast_pow, Nat.cast_sub hle]
  push_cast
  rw [← div_pow, sub_div, div_self (by positivity), amano_f1_prob hm a]

private lemma amano_high_weight_fail_le {m ℓ L M : ℕ} (hm : 0 < m)
    (hL : (2 : ℝ) ^ ℓ * (100 * (ℓ : ℝ) * Real.log 2) ≤ (L : ℝ))
    (_hM1 : 1 ≤ M) (hM2 : (M : ℝ) * (2 : ℝ) ^ (-(100 * ℓ : ℤ)) = 1 / 8)
    {a : BitString m} (ha : (m : ℝ) / 2 ≤ (weight a : ℝ)) :
    ((univ.filter fun ω₃ : Fin M → Fin L → Fin ℓ → Fin m ↦
        (amanoF3Raw ω₃).eval a = false).card : ℝ) /
      (Fintype.card (Fin M → Fin L → Fin ℓ → Fin m) : ℝ) ≤ 1 / 8 := by
  let Ω₂ := Fin L → Fin ℓ → Fin m
  have : Nonempty Ω₂ := ⟨fun _ _ ↦ ⟨0, hm⟩⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let p₁ : ℝ := (2 : ℝ) ^ (-(ℓ : ℤ))
  let p₂ : ℝ := (2 : ℝ) ^ (-(100 * ℓ : ℤ))
  have hp₁_pos : 0 < p₁ := by positivity
  have hF1_ge : p₁ ≤ ((weight a : ℝ) / (m : ℝ)) ^ ℓ := by
    have hhalf : (1 / 2 : ℝ) ≤ (weight a : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]; linarith
    have hp1_eq : p₁ = (1 / 2 : ℝ) ^ ℓ := by
      dsimp [p₁]; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [hp1_eq]
    exact pow_le_pow_left₀ (by norm_num) hhalf ℓ
  have hF2_le : ((univ.filter fun ω₂ : Ω₂ ↦ (amanoF2 ω₂).eval a = false).card : ℝ) /
      (Fintype.card Ω₂ : ℝ) ≤ p₂ := by
    rw [amano_f2_fail_prob hm a]
    have hw : (weight a : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Finset.card_filter_le (univ : Finset (Fin m)) (fun i ↦ a i = true)).trans_eq
        (by simp)
    have hpow_le : ((weight a : ℝ) / (m : ℝ)) ^ ℓ ≤ 1 :=
      pow_le_one₀ (by positivity) ((div_le_one hm_pos).mpr hw)
    have h1 : (1 - ((weight a : ℝ) / (m : ℝ)) ^ ℓ) ^ L ≤ (1 - p₁) ^ L :=
      pow_le_pow_left₀ (by linarith) (by linarith) L
    have h2 : (1 - p₁) ^ L ≤ Real.exp (-p₁ * (L : ℝ)) := by
      have hle : 1 - p₁ ≤ Real.exp (-p₁) := by linarith [Real.add_one_le_exp (-p₁)]
      have _hp1_le : p₁ ≤ 1 := by
        dsimp [p₁]; rw [zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      calc (1 - p₁) ^ L ≤ (Real.exp (-p₁)) ^ L := pow_le_pow_left₀ (by linarith) hle L
        _ = Real.exp ((L : ℝ) * (-p₁)) := (Real.exp_nat_mul (-p₁) L).symm
        _ = Real.exp (-p₁ * (L : ℝ)) := by ring_nf
    have h3 : Real.exp (-p₁ * (L : ℝ)) ≤ p₂ := by
      have hcancel : p₁ * (2 : ℝ) ^ ℓ = 1 := by
        dsimp [p₁]; rw [zpow_neg, zpow_natCast]; field_simp
      have hLp1 : 100 * (ℓ : ℝ) * Real.log 2 ≤ p₁ * (L : ℝ) := by
        calc 100 * (ℓ : ℝ) * Real.log 2
            = (p₁ * (2 : ℝ) ^ ℓ) * (100 * (ℓ : ℝ) * Real.log 2) := by rw [hcancel, one_mul]
          _ = p₁ * ((2 : ℝ) ^ ℓ * (100 * (ℓ : ℝ) * Real.log 2)) := by ring
          _ ≤ p₁ * (L : ℝ) := mul_le_mul_of_nonneg_left hL hp₁_pos.le
      have hexp : Real.exp (-p₁ * (L : ℝ)) ≤ Real.exp (-(100 * (ℓ : ℝ) * Real.log 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hp2_eq : Real.exp (-(100 * (ℓ : ℝ) * Real.log 2)) = p₂ := by
        dsimp [p₂]
        rw [show -(100 * (ℓ : ℝ) * Real.log 2) = Real.log 2 * ((-(100 * ℓ : ℕ) : ℤ) : ℝ) by
          push_cast; ring]
        rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_intCast]
        congr 1
      linarith
    exact (h1.trans h2).trans h3
  have hfilt3 : (univ.filter fun ω₃ : Fin M → Ω₂ ↦ (amanoF3Raw ω₃).eval a = false) =
      univ.filter fun ω₃ : Fin M → Ω₂ ↦ ∃ i : Fin M, (amanoF2 (ω₃ i)).eval a = false := by
    ext ω₃
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h
      by_contra hnone; push Not at hnone
      have h3 := (amanoF3Raw_eval ω₃ a).mpr fun i ↦ Bool.eq_true_of_not_eq_false (hnone i)
      rw [h] at h3; cases h3
    · rintro ⟨i, hi⟩
      by_contra hne
      have h3 := (amanoF3Raw_eval ω₃ a).mp (Bool.eq_true_of_not_eq_false hne) i
      rw [hi] at h3; cases h3
  rw [hfilt3]
  have hcard_cast : ((univ.filter fun ω₃ : Fin M → Ω₂ ↦
      ∃ i : Fin M, (amanoF2 (ω₃ i)).eval a = false).card : ℝ) ≤
      (M : ℝ) * ((univ.filter fun ω₂ : Ω₂ ↦ (amanoF2 ω₂).eval a = false).card : ℝ) *
        (Fintype.card Ω₂ : ℝ) ^ (M - 1) := by
    exact_mod_cast card_filter_pi_exists_false (fun ω₂ : Ω₂ ↦ (amanoF2 ω₂).eval a)
  have hΩ₂_pos : (0 : ℝ) < (Fintype.card Ω₂ : ℝ) := by positivity
  have hΩ₃_eq : (Fintype.card (Fin M → Ω₂) : ℝ) =
      (Fintype.card Ω₂ : ℝ) * (Fintype.card Ω₂ : ℝ) ^ (M - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [← pow_succ']
    congr 1; omega
  calc ((univ.filter fun ω₃ : Fin M → Ω₂ ↦ ∃ i : Fin M, (amanoF2 (ω₃ i)).eval a = false).card :
          ℝ) / (Fintype.card (Fin M → Ω₂) : ℝ)
      ≤ ((M : ℝ) * ((univ.filter fun ω₂ : Ω₂ ↦ (amanoF2 ω₂).eval a = false).card : ℝ) *
          (Fintype.card Ω₂ : ℝ) ^ (M - 1)) /
          ((Fintype.card Ω₂ : ℝ) * (Fintype.card Ω₂ : ℝ) ^ (M - 1)) := by
        rw [hΩ₃_eq]
        exact div_le_div_of_nonneg_right hcard_cast (by positivity)
    _ = (M : ℝ) * (((univ.filter fun ω₂ : Ω₂ ↦ (amanoF2 ω₂).eval a = false).card : ℝ) /
          (Fintype.card Ω₂ : ℝ)) := by
        field_simp [(by positivity : (Fintype.card Ω₂ : ℝ) ^ (M - 1) ≠ 0), hΩ₂_pos.ne']
    _ ≤ (M : ℝ) * p₂ := mul_le_mul_of_nonneg_left hF2_le (by positivity)
    _ = 1 / 8 := hM2

private lemma amano_low_weight_f2_fail_ge {m ℓ L : ℕ} (hm : 16 ≤ m) (hℓ : 40 ≤ ℓ)
    {δ : ℝ} (hδ_pos : 0 < δ) (_hδ_half : δ ≤ 1 / 2) (hδℓ : δ * (ℓ : ℝ) ≤ 1 / 2)
    (hlog : Real.logb 2 (m : ℝ) ≤ δ * (ℓ : ℝ) ^ 2)
    (hL_lt : (L : ℝ) < (2 : ℝ) ^ ℓ * (100 * (ℓ : ℝ) * Real.log 2) + 1)
    {a' : BitString m} (ha' : (weight a' : ℝ) ≤ (m : ℝ) * (1 / 2 - δ)) :
    (2 : ℝ) ^ (-(100 * ℓ : ℤ)) * (m : ℝ) ^ 10 ≤
      ((univ.filter fun ω₂ : Fin L → Fin ℓ → Fin m ↦ (amanoF2 ω₂).eval a' = false).card : ℝ) /
        (Fintype.card (Fin L → Fin ℓ → Fin m) : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm16 : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let p₁ : ℝ := (2 : ℝ) ^ (-(ℓ : ℤ))
  let p₂ : ℝ := (2 : ℝ) ^ (-(100 * ℓ : ℤ))
  let q₁ : ℝ := p₁ * (1 - δ * (ℓ : ℝ))
  have hp₁_pos : 0 < p₁ := by positivity
  have hp₂_pos : 0 < p₂ := by positivity
  have hq₁_nn : 0 ≤ q₁ := mul_nonneg hp₁_pos.le (by linarith)
  have hp₁_le_half : p₁ ≤ 1 / 2 := by
    dsimp [p₁]
    rw [zpow_neg, zpow_natCast, one_div]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      norm_cast
      exact Nat.le_self_pow (by omega : ℓ ≠ 0) 2
    exact inv_anti₀ (by norm_num) h2
  have hq₁_le_p₁ : q₁ ≤ p₁ :=
    mul_le_of_le_one_right hp₁_pos.le (by linarith [mul_pos hδ_pos (by positivity : (0 : ℝ) < ℓ)])
  have _hq₁_half : q₁ ≤ 1 / 2 := hq₁_le_p₁.trans hp₁_le_half
  have hq₁_lt1 : q₁ < 1 := by linarith
  have hF1_le : ((weight a' : ℝ) / (m : ℝ)) ^ ℓ ≤ q₁ := by
    have hwm : (weight a' : ℝ) / (m : ℝ) ≤ 1 / 2 * (1 - 2 * δ) := by
      rw [div_le_iff₀ hm_pos]; linarith
    have hpow : ((weight a' : ℝ) / (m : ℝ)) ^ ℓ ≤ (1 / 2 : ℝ) ^ ℓ * (1 - 2 * δ) ^ ℓ := by
      calc ((weight a' : ℝ) / (m : ℝ)) ^ ℓ
          ≤ (1 / 2 * (1 - 2 * δ)) ^ ℓ := pow_le_pow_left₀ (by positivity) hwm ℓ
        _ = (1 / 2 : ℝ) ^ ℓ * (1 - 2 * δ) ^ ℓ := mul_pow _ _ ℓ
    have hexp1 : (1 - 2 * δ) ^ ℓ ≤ Real.exp (-2 * (δ * (ℓ : ℝ))) := by
      have hle : 1 - 2 * δ ≤ Real.exp (-2 * δ) := by linarith [Real.add_one_le_exp (-2 * δ)]
      calc (1 - 2 * δ) ^ ℓ ≤ (Real.exp (-2 * δ)) ^ ℓ := pow_le_pow_left₀ (by linarith) hle ℓ
        _ = Real.exp ((ℓ : ℝ) * (-2 * δ)) := (Real.exp_nat_mul (-2 * δ) ℓ).symm
        _ = Real.exp (-2 * (δ * (ℓ : ℝ))) := by ring_nf
    have hexp2 := exp_neg_two_mul_le_one_sub (mul_nonneg hδ_pos.le (by positivity)) hδℓ
    have hp1_eq : (1 / 2 : ℝ) ^ ℓ = p₁ := by
      dsimp [p₁]; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    calc ((weight a' : ℝ) / (m : ℝ)) ^ ℓ
        ≤ (1 / 2 : ℝ) ^ ℓ * (1 - 2 * δ) ^ ℓ := hpow
      _ ≤ p₁ * (1 - δ * (ℓ : ℝ)) := by
          rw [hp1_eq]; exact mul_le_mul_of_nonneg_left (hexp1.trans hexp2) hp₁_pos.le
  rw [amano_f2_fail_prob (by omega) a']
  have h1 : (1 - q₁) ^ L ≤ (1 - ((weight a' : ℝ) / (m : ℝ)) ^ ℓ) ^ L :=
    pow_le_pow_left₀ (by linarith) (by linarith) L
  have h2 : Real.exp (-(L : ℝ) * q₁ / (1 - q₁)) ≤ (1 - q₁) ^ L := by
    have hstep := one_sub_ge_exp_neg_div hq₁_nn hq₁_lt1
    calc Real.exp (-(L : ℝ) * q₁ / (1 - q₁))
        = Real.exp ((L : ℝ) * (-q₁ / (1 - q₁))) := by ring_nf
      _ = (Real.exp (-q₁ / (1 - q₁))) ^ L := Real.exp_nat_mul (-q₁ / (1 - q₁)) L
      _ ≤ (1 - q₁) ^ L := pow_le_pow_left₀ (Real.exp_pos _).le hstep L
  have hLq₁ : (L : ℝ) * q₁ ≤
      100 * (ℓ : ℝ) * Real.log 2 - 100 * δ * (ℓ : ℝ) ^ 2 * Real.log 2 + p₁ := by
    have hcancel : (2 : ℝ) ^ ℓ * p₁ = 1 := by
      dsimp [p₁]; rw [zpow_neg, zpow_natCast]; field_simp
    have hmul := mul_le_mul_of_nonneg_right hL_lt.le hq₁_nn
    calc (L : ℝ) * q₁
        ≤ ((2 : ℝ) ^ ℓ * (100 * (ℓ : ℝ) * Real.log 2) + 1) * (p₁ * (1 - δ * (ℓ : ℝ))) := hmul
      _ = ((2 : ℝ) ^ ℓ * p₁) * (100 * (ℓ : ℝ) * Real.log 2 * (1 - δ * (ℓ : ℝ))) +
            p₁ * (1 - δ * (ℓ : ℝ)) := by ring
      _ = 100 * (ℓ : ℝ) * Real.log 2 - 100 * δ * (ℓ : ℝ) ^ 2 * Real.log 2 +
            p₁ * (1 - δ * (ℓ : ℝ)) := by rw [hcancel, one_mul]; ring
      _ ≤ 100 * (ℓ : ℝ) * Real.log 2 - 100 * δ * (ℓ : ℝ) ^ 2 * Real.log 2 + p₁ := by
            nlinarith [mul_pos hδ_pos (by positivity : (0 : ℝ) < ℓ)]
  have hinv_le : (1 - q₁)⁻¹ ≤ 1 + 2 * p₁ := by
    have h1q : 0 < 1 - q₁ := sub_pos.mpr hq₁_lt1
    rw [inv_le_iff_one_le_mul₀' h1q]
    have h12 : 1 ≤ (1 - q₁) * (1 + 2 * q₁) := by nlinarith
    have h23 : (1 - q₁) * (1 + 2 * q₁) ≤ (1 - q₁) * (1 + 2 * p₁) :=
      mul_le_mul_of_nonneg_left (by linarith) h1q.le
    linarith
  have hsmall : p₁ + 200 * (ℓ : ℝ) * Real.log 2 * p₁ + 2 * (p₁ * p₁) ≤ 1 := by
    have h100_le := two_hundred_mul_add_three_le_two_pow hℓ
    have hp1_inv : p₁ = ((2 : ℝ) ^ ℓ)⁻¹ := by dsimp [p₁]; rw [zpow_neg, zpow_natCast]
    have hp1_le1 : p₁ ≤ 1 := by linarith
    have hlog2 := log_two_le_one
    have h200 : 200 * (ℓ : ℝ) * Real.log 2 * p₁ ≤ 200 * (ℓ : ℝ) * p₁ := by
      have : 0 ≤ 200 * (ℓ : ℝ) * p₁ := by positivity
      nlinarith
    calc p₁ + 200 * (ℓ : ℝ) * Real.log 2 * p₁ + 2 * (p₁ * p₁)
        ≤ p₁ + 200 * (ℓ : ℝ) * p₁ + 2 * p₁ := by
            nlinarith [mul_le_of_le_one_right hp₁_pos.le hp1_le1]
      _ = (200 * (ℓ : ℝ) + 3) * ((2 : ℝ) ^ ℓ)⁻¹ := by rw [hp1_inv]; ring
      _ ≤ (2 : ℝ) ^ ℓ * ((2 : ℝ) ^ ℓ)⁻¹ :=
            mul_le_mul_of_nonneg_right h100_le (by positivity)
      _ = 1 := by field_simp [(by positivity : (2 : ℝ) ^ ℓ ≠ 0)]
  have hdiv_le : (L : ℝ) * q₁ / (1 - q₁) ≤
      100 * (ℓ : ℝ) * Real.log 2 - 10 * δ * (ℓ : ℝ) ^ 2 * Real.log 2 := by
    have hlog_ge4 : (4 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
      have h16 : (4 : ℝ) = Real.logb 2 16 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow]
        simp [Real.logb_self_eq_one]
      rw [h16]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hm16
    have hbig : 1 ≤ 90 * δ * (ℓ : ℝ) ^ 2 * Real.log 2 := by
      have h2 := half_le_log_two
      have _h4 : 4 ≤ δ * (ℓ : ℝ) ^ 2 := hlog_ge4.trans hlog
      nlinarith
    have hnum_nn :
        0 ≤ 100 * (ℓ : ℝ) * Real.log 2 - 100 * δ * (ℓ : ℝ) ^ 2 * Real.log 2 + p₁ := by
      have _hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
      have _hsub : δ * (ℓ : ℝ) ^ 2 ≤ (ℓ : ℝ) := by
        calc δ * (ℓ : ℝ) ^ 2 = (δ * (ℓ : ℝ)) * (ℓ : ℝ) := by ring
          _ ≤ (1 / 2) * (ℓ : ℝ) := mul_le_mul_of_nonneg_right hδℓ (by positivity)
          _ ≤ (ℓ : ℝ) := by linarith
      nlinarith
    have hmul_prod : (L : ℝ) * q₁ / (1 - q₁) ≤
        (100 * (ℓ : ℝ) * Real.log 2 - 100 * δ * (ℓ : ℝ) ^ 2 * Real.log 2 + p₁) *
          (1 + 2 * p₁) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hLq₁ hinv_le (inv_nonneg.mpr (sub_pos.mpr hq₁_lt1).le) hnum_nn
    have hdrop : 0 ≤ 2 * p₁ * (100 * δ * (ℓ : ℝ) ^ 2 * Real.log 2) := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      positivity
    linarith
  have h3 : p₂ * Real.exp (10 * δ * (ℓ : ℝ) ^ 2 * Real.log 2) ≤
      Real.exp (-(L : ℝ) * q₁ / (1 - q₁)) := by
    have hneg_eq : -(L : ℝ) * q₁ / (1 - q₁) = -((L : ℝ) * q₁ / (1 - q₁)) := by ring
    have hexp : Real.exp (-(100 * (ℓ : ℝ) * Real.log 2) + 10 * δ * (ℓ : ℝ) ^ 2 * Real.log 2) ≤
        Real.exp (-(L : ℝ) * q₁ / (1 - q₁)) := by
      rw [hneg_eq]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_add] at hexp
    have hp2_eq : Real.exp (-(100 * (ℓ : ℝ) * Real.log 2)) = p₂ := by
      dsimp [p₂]
      rw [show -(100 * (ℓ : ℝ) * Real.log 2) = Real.log 2 * ((-(100 * ℓ : ℕ) : ℤ) : ℝ) by
        push_cast; ring]
      rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_intCast]
      congr 1
    rwa [hp2_eq] at hexp
  have h4 : (m : ℝ) ^ 10 ≤ Real.exp (10 * δ * (ℓ : ℝ) ^ 2 * Real.log 2) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogm : Real.log (m : ℝ) ≤ δ * (ℓ : ℝ) ^ 2 * Real.log 2 := by
      have h := mul_le_mul_of_nonneg_right hlog hlog2.le
      rwa [Real.logb, div_mul_cancel₀ _ hlog2.ne'] at h
    calc (m : ℝ) ^ 10 = Real.exp (10 * Real.log (m : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hm_pos]; congr 1; ring
      _ ≤ Real.exp (10 * δ * (ℓ : ℝ) ^ 2 * Real.log 2) := Real.exp_le_exp.mpr (by linarith)
  exact ((mul_le_mul_of_nonneg_left h4 hp₂_pos.le).trans h3).trans (h2.trans h1)

private lemma amano_low_weight_accept_le {m ℓ L M : ℕ} (hm : 16 ≤ m) (hℓ : 40 ≤ ℓ)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hδℓ : δ * (ℓ : ℝ) ≤ 1 / 2)
    (hlog : Real.logb 2 (m : ℝ) ≤ δ * (ℓ : ℝ) ^ 2)
    (hL_lt : (L : ℝ) < (2 : ℝ) ^ ℓ * (100 * (ℓ : ℝ) * Real.log 2) + 1)
    (hMp₂ : (M : ℝ) * (2 : ℝ) ^ (-(100 * ℓ : ℤ)) = 1 / 8)
    {a' : BitString m} (ha' : (weight a' : ℝ) ≤ (m : ℝ) * (1 / 2 - δ)) :
    ((univ.filter fun ω₃ : Fin M → Fin L → Fin ℓ → Fin m ↦
        (amanoF3Raw ω₃).eval a' = true).card : ℝ) /
      (Fintype.card (Fin M → Fin L → Fin ℓ → Fin m) : ℝ) ≤ Real.exp (-((m : ℝ) ^ 9)) := by
  let Ω₂ := Fin L → Fin ℓ → Fin m
  have : Nonempty Ω₂ := ⟨fun _ _ ↦ ⟨0, by omega⟩⟩
  let q₂ : ℝ := (2 : ℝ) ^ (-(100 * ℓ : ℤ)) * (m : ℝ) ^ 10
  have hF2_ge := amano_low_weight_f2_fail_ge hm hℓ hδ_pos hδ_half hδℓ hlog hL_lt ha'
  have hfilt3 : (univ.filter fun ω₃ : Fin M → Ω₂ ↦ (amanoF3Raw ω₃).eval a' = true) =
      univ.filter fun ω₃ : Fin M → Ω₂ ↦ ∀ i : Fin M, (amanoF2 (ω₃ i)).eval a' = true := by
    ext ω₃; simp [amanoF3Raw_eval]
  rw [hfilt3, card_filter_pi_all (fun ω₂ : Ω₂ ↦ (amanoF2 ω₂).eval a') M,
    Fintype.card_fun, Fintype.card_fin]
  have hcompl : (univ.filter fun ω₂ : Ω₂ ↦ (amanoF2 ω₂).eval a' = true).card =
      Fintype.card Ω₂ - (univ.filter fun ω₂ : Ω₂ ↦ (amanoF2 ω₂).eval a' = false).card := by
    have hdisj : Disjoint
        (univ.filter fun ω₂ : Ω₂ ↦ (amanoF2 ω₂).eval a' = true)
        (univ.filter fun ω₂ : Ω₂ ↦ (amanoF2 ω₂).eval a' = false) := by
      rw [Finset.disjoint_filter]; intro ω₂ _ h1 h2; rw [h1] at h2; cases h2
    have hunion : (univ.filter fun ω₂ : Ω₂ ↦ (amanoF2 ω₂).eval a' = true) ∪
        (univ.filter fun ω₂ : Ω₂ ↦ (amanoF2 ω₂).eval a' = false) = univ := by
      ext ω₂; simp
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, card_univ] at this
    omega
  have hle : (univ.filter fun ω₂ : Ω₂ ↦ (amanoF2 ω₂).eval a' = false).card ≤
      Fintype.card Ω₂ := (Finset.card_filter_le _ _).trans_eq card_univ
  rw [hcompl, Nat.cast_pow, Nat.cast_sub hle]
  push_cast
  rw [← div_pow, sub_div, div_self (by positivity)]
  have hnn : 0 ≤ 1 - ((univ.filter fun ω₂ : Ω₂ ↦ (amanoF2 ω₂).eval a' = false).card : ℝ) /
      (Fintype.card Ω₂ : ℝ) := by
    have : ((univ.filter fun ω₂ : Ω₂ ↦ (amanoF2 ω₂).eval a' = false).card : ℝ) ≤
        (Fintype.card Ω₂ : ℝ) := by exact_mod_cast hle
    rw [sub_nonneg, div_le_one (by positivity)]
    exact this
  have h1q₂ : 1 - ((univ.filter fun ω₂ : Ω₂ ↦ (amanoF2 ω₂).eval a' = false).card : ℝ) /
      (Fintype.card Ω₂ : ℝ) ≤ 1 - q₂ := by linarith
  have hexp_q₂ : (1 - q₂) ^ M ≤ Real.exp (-(M : ℝ) * q₂) := by
    have hle' : 1 - q₂ ≤ Real.exp (-q₂) := by linarith [Real.add_one_le_exp (-q₂)]
    have h1q₂_nn : 0 ≤ 1 - q₂ := by linarith
    calc (1 - q₂) ^ M ≤ (Real.exp (-q₂)) ^ M := pow_le_pow_left₀ h1q₂_nn hle' M
      _ = Real.exp ((M : ℝ) * (-q₂)) := (Real.exp_nat_mul (-q₂) M).symm
      _ = Real.exp (-(M : ℝ) * q₂) := by ring_nf
  have hMq₂ : (m : ℝ) ^ 9 ≤ (M : ℝ) * q₂ := by
    have hm16 : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have : (M : ℝ) * q₂ = ((M : ℝ) * (2 : ℝ) ^ (-(100 * ℓ : ℤ))) * (m : ℝ) ^ 10 := by
      dsimp [q₂]; ring
    rw [this, hMp₂]
    have : (m : ℝ) ^ 10 = (m : ℝ) * (m : ℝ) ^ 9 := by ring
    rw [this]
    nlinarith [show (0 : ℝ) ≤ (m : ℝ) ^ 9 by positivity]
  calc (1 - ((univ.filter fun ω₂ : Ω₂ ↦ (amanoF2 ω₂).eval a' = false).card : ℝ) /
          (Fintype.card Ω₂ : ℝ)) ^ M
      ≤ (1 - q₂) ^ M := pow_le_pow_left₀ hnn h1q₂ M
    _ ≤ Real.exp (-(M : ℝ) * q₂) := hexp_q₂
    _ ≤ Real.exp (-((m : ℝ) ^ 9)) := Real.exp_le_exp.mpr (by linarith)

/-- **Lemma 11** (Modified Amano [4] construction). For parameters $m \ge M_0$ and
$0 < \delta \le 1 / (C_0 \log_2 m)$, there is a finite uniform random depth-3 $\wedge\vee\wedge$
circuit distribution $\boldsymbol{F}_3$ of size $\le \exp(K \sqrt{(\log_2 m) / \delta})$
rejecting every input of weight $\le m(1/2 - \delta)$ with probability $1$ and accepting
every input of weight $\ge m/2$ with probability at least $3/4$. -/
theorem lemma11 :
    ∃ (M₀ : ℕ) (C₀ K : ℝ), 0 < C₀ ∧ 0 < K ∧
      ∀ (m : ℕ), M₀ ≤ m → ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / (C₀ * Real.logb 2 (m : ℝ)) →
        ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (F : Ω → AC0ParityCircuit m),
          (∀ ω : Ω, (F ω).altDepth ≤ 3 ∧ HasAndOutput (F ω) ∧
            ((F ω).size : ℝ) ≤ Real.exp (K * Real.sqrt (Real.logb 2 (m : ℝ) / δ))) ∧
          (∀ a : BitString m, (weight a : ℝ) ≤ (m : ℝ) * (1 / 2 - δ) →
            (∀ ω : Ω, (F ω).eval a = false) ∧
            ((Finset.univ.filter fun ω : Ω ↦ (F ω).eval a = true).card : ℝ) /
              (Fintype.card Ω : ℝ) = 0) ∧
          (∀ a : BitString m, (m : ℝ) / 2 ≤ (weight a : ℝ) →
            (3 / 4 : ℝ) ≤
              ((Finset.univ.filter fun ω : Ω ↦ (F ω).eval a = true).card : ℝ) /
                (Fintype.card Ω : ℝ)) := by
  refine ⟨16, 100, 150, by norm_num, by norm_num, ?_⟩
  intro m hm δ hδ_pos hδ_ub
  have _hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm16 : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog_ge : (4 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    have h16 : (4 : ℝ) = Real.logb 2 16 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow]
      simp [Real.logb_self_eq_one]
    rw [h16]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hm16
  have hlog_pos : 0 < Real.logb 2 (m : ℝ) := by linarith
  have hδ_le_inv400 : δ ≤ 1 / 400 :=
    hδ_ub.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hδ_half : δ ≤ 1 / 2 := by linarith
  set x0 : ℝ := Real.sqrt (Real.logb 2 (m : ℝ) / δ)
  have hx0_ge : 40 ≤ x0 := by
    have h1600 : (1600 : ℝ) ≤ Real.logb 2 (m : ℝ) / δ := by
      rw [le_div_iff₀ hδ_pos]; nlinarith
    have hsq : Real.sqrt 1600 ≤ x0 := Real.sqrt_le_sqrt h1600
    rwa [show (1600 : ℝ) = 40 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hsq
  let ℓ : ℕ := Nat.ceil x0
  have hℓ_ge_x0 : x0 ≤ (ℓ : ℝ) := Nat.le_ceil x0
  have hℓ_lt : (ℓ : ℝ) < x0 + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hℓ_ge40 : 40 ≤ ℓ := by
    have : (40 : ℝ) ≤ (ℓ : ℝ) := hx0_ge.trans hℓ_ge_x0
    exact_mod_cast this
  have hδℓ_le : δ * (ℓ : ℝ) ≤ 1 / 2 := by
    have h1 : δ * (ℓ : ℝ) ≤ δ * (x0 + 1) := mul_le_mul_of_nonneg_left hℓ_lt.le hδ_pos.le
    have h2 : δ * x0 = Real.sqrt (δ * Real.logb 2 (m : ℝ)) := by
      rw [show δ * x0 = Real.sqrt (δ ^ 2) * Real.sqrt (Real.logb 2 (m : ℝ) / δ) by
        rw [Real.sqrt_sq hδ_pos.le], ← Real.sqrt_mul (sq_nonneg δ)]
      congr 1; field_simp [hδ_pos.ne']
    have h3 : δ * Real.logb 2 (m : ℝ) ≤ 1 / 100 := by
      calc δ * Real.logb 2 (m : ℝ)
          ≤ (1 / (100 * Real.logb 2 (m : ℝ))) * Real.logb 2 (m : ℝ) :=
            mul_le_mul_of_nonneg_right hδ_ub hlog_pos.le
        _ = 1 / 100 := by field_simp [hlog_pos.ne']
    have h4 : Real.sqrt (δ * Real.logb 2 (m : ℝ)) ≤ 1 / 10 := by
      have hs := Real.sqrt_le_sqrt h3
      rwa [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hs
    linarith
  have hlog_le_δℓ2 : Real.logb 2 (m : ℝ) ≤ δ * (ℓ : ℝ) ^ 2 := by
    have hsq : Real.logb 2 (m : ℝ) / δ ≤ (ℓ : ℝ) ^ 2 := by
      calc Real.logb 2 (m : ℝ) / δ = x0 ^ 2 :=
            (Real.sq_sqrt (div_nonneg hlog_pos.le hδ_pos.le)).symm
        _ ≤ (ℓ : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hℓ_ge_x0 2
    have hmul := (div_le_iff₀ hδ_pos).mp hsq
    linarith
  let L : ℕ := Nat.ceil ((2 : ℝ) ^ ℓ * (100 * (ℓ : ℝ) * Real.log 2))
  have hL_ge : (2 : ℝ) ^ ℓ * (100 * (ℓ : ℝ) * Real.log 2) ≤ (L : ℝ) := Nat.le_ceil _
  have hL_lt : (L : ℝ) < (2 : ℝ) ^ ℓ * (100 * (ℓ : ℝ) * Real.log 2) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  let M : ℕ := 2 ^ (100 * ℓ - 3)
  have hM_pos : 1 ≤ M := Nat.one_le_pow _ _ (by norm_num)
  have hMp₂ : (M : ℝ) * (2 : ℝ) ^ (-(100 * ℓ : ℤ)) = 1 / 8 := by
    have hsub : 100 * ℓ - 3 + 3 = 100 * ℓ := by omega
    have hM_eq : (M : ℝ) = (2 : ℝ) ^ (100 * ℓ - 3) := by push_cast [M]; rfl
    rw [hM_eq]
    calc (2 : ℝ) ^ (100 * ℓ - 3) * (2 : ℝ) ^ (-(100 * ℓ : ℤ))
        = (2 : ℝ) ^ ((100 * ℓ - 3 : ℕ) : ℤ) * (2 : ℝ) ^ (-(100 * ℓ : ℤ)) := by rw [zpow_natCast]
      _ = (2 : ℝ) ^ (((100 * ℓ - 3 : ℕ) : ℤ) + -(100 * ℓ : ℤ)) := by
          rw [← zpow_add₀ (by norm_num)]
      _ = (2 : ℝ) ^ (-3 : ℤ) := by congr 1; omega
      _ = 1 / 8 := by norm_num
  let Ω₃ := Fin M → Fin L → Fin ℓ → Fin m
  have hΩ₃_ne : Nonempty Ω₃ := ⟨fun _ _ _ ↦ ⟨0, by omega⟩⟩
  let Good : Finset Ω₃ := by
    classical
    exact univ.filter fun ω₃ : Ω₃ ↦
      ∀ a' : BitString m, (weight a' : ℝ) ≤ (m : ℝ) * (1 / 2 - δ) →
        (amanoF3Raw ω₃).eval a' = false
  have hbad_prob : ((univ \ Good).card : ℝ) / (Fintype.card Ω₃ : ℝ) ≤ 1 / 8 := by
    classical
    have hunion : univ \ Good ⊆
        (univ.filter fun a' : BitString m ↦ (weight a' : ℝ) ≤ (m : ℝ) * (1 / 2 - δ)).biUnion
          (fun a' ↦ univ.filter fun ω₃ : Ω₃ ↦ (amanoF3Raw ω₃).eval a' = true) := by
      intro ω₃ hω₃
      simp only [mem_sdiff, mem_univ, true_and, mem_filter, Good] at hω₃
      push Not at hω₃
      obtain ⟨a', ha', htrue⟩ := hω₃
      exact mem_biUnion.mpr ⟨a', mem_filter.mpr ⟨mem_univ _, ha'⟩,
        mem_filter.mpr ⟨mem_univ _, Bool.eq_true_of_not_eq_false htrue⟩⟩
    have hcard_le : ((univ \ Good).card : ℝ) ≤
        ∑ a' ∈ univ.filter (fun a' : BitString m ↦ (weight a' : ℝ) ≤ (m : ℝ) * (1 / 2 - δ)),
          ((univ.filter fun ω₃ : Ω₃ ↦ (amanoF3Raw ω₃).eval a' = true).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hunion).trans Finset.card_biUnion_le
    have hsum_le :
        (∑ a' ∈ univ.filter (fun a' : BitString m ↦ (weight a' : ℝ) ≤ (m : ℝ) * (1 / 2 - δ)),
          ((univ.filter fun ω₃ : Ω₃ ↦ (amanoF3Raw ω₃).eval a' = true).card : ℝ)) /
          (Fintype.card Ω₃ : ℝ) ≤
          (2 : ℝ) ^ m * Real.exp (-((m : ℝ) ^ 9)) := by
      rw [Finset.sum_div]
      have hterm : ∀ a' ∈ univ.filter (fun a' : BitString m ↦
          (weight a' : ℝ) ≤ (m : ℝ) * (1 / 2 - δ)),
          ((univ.filter fun ω₃ : Ω₃ ↦ (amanoF3Raw ω₃).eval a' = true).card : ℝ) /
            (Fintype.card Ω₃ : ℝ) ≤ Real.exp (-((m : ℝ) ^ 9)) := fun a' ha' ↦
        amano_low_weight_accept_le hm hℓ_ge40 hδ_pos hδ_half hδℓ_le hlog_le_δℓ2 hL_lt hMp₂
          (mem_filter.mp ha').2
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hle_bits : (univ.filter fun a' : BitString m ↦
          (weight a' : ℝ) ≤ (m : ℝ) * (1 / 2 - δ)).card ≤ Fintype.card (BitString m) :=
        (Finset.card_filter_le _ _).trans_eq card_univ
      rw [show Fintype.card (BitString m) = 2 ^ m by simp [BitString]] at hle_bits
      exact_mod_cast hle_bits
    have h2m_exp : (2 : ℝ) ^ m * Real.exp (-((m : ℝ) ^ 9)) ≤ 1 / 8 := by
      have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2m_le : (2 : ℝ) ^ m ≤ Real.exp (m : ℝ) := by
        calc (2 : ℝ) ^ m ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) h2_le_e m
          _ = Real.exp ((m : ℝ) * 1) := (Real.exp_nat_mul 1 m).symm
          _ = Real.exp (m : ℝ) := by ring_nf
      have hm_sub : (m : ℝ) - (m : ℝ) ^ 9 ≤ -3 := by
        have hm8 : (16 : ℝ) ^ 8 ≤ (m : ℝ) ^ 8 := pow_le_pow_left₀ (by norm_num) hm16 8
        nlinarith [show (16 : ℝ) ^ 8 ≥ 100 by norm_num]
      have hexp3 : Real.exp (-3 : ℝ) ≤ 1 / 8 := by
        rw [show (-3 : ℝ) = -(3 : ℝ) by ring, Real.exp_neg, inv_eq_one_div,
          div_le_iff₀ (Real.exp_pos _)]
        have : (8 : ℝ) ≤ Real.exp 3 := by
          have : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2_le_e 3
          rw [← Real.exp_nat_mul] at this
          norm_num at this
          linarith
        linarith
      calc (2 : ℝ) ^ m * Real.exp (-((m : ℝ) ^ 9))
          ≤ Real.exp (m : ℝ) * Real.exp (-((m : ℝ) ^ 9)) :=
            mul_le_mul_of_nonneg_right h2m_le (Real.exp_pos _).le
        _ = Real.exp ((m : ℝ) - (m : ℝ) ^ 9) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-3 : ℝ) := Real.exp_le_exp.mpr hm_sub
        _ ≤ 1 / 8 := hexp3
    exact ((div_le_div_of_nonneg_right hcard_le (by positivity)).trans hsum_le).trans h2m_exp
  have hGood_nonempty : Good.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsdiff : univ \ Good = (univ : Finset Ω₃) := by rw [hempty, sdiff_empty]
    rw [hsdiff, card_univ, div_self (by positivity)] at hbad_prob
    linarith
  let Ω := {ω : Ω₃ // ω ∈ Good}
  have hΩ_ne : Nonempty Ω := ⟨⟨hGood_nonempty.choose, hGood_nonempty.choose_spec⟩⟩
  refine ⟨Ω, inferInstance, hΩ_ne, fun ω ↦ amanoF3Raw ω.1, ?_, ?_, ?_⟩
  · intro ω
    refine ⟨amanoF3Raw_altDepth_le ω.1, amanoF3Raw_hasAndOutput ω.1, ?_⟩
    rw [amanoF3Raw_size]
    have hL1_le : (L : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * ℓ) := by
      have h100 : (100 * (ℓ : ℝ) + 2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
        exact_mod_cast one_hundred_mul_add_two_le_two_pow (by omega)
      have hlog2_lt := log_two_le_one
      have _h2pow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
      calc (L : ℝ) + 1
          ≤ (2 : ℝ) ^ ℓ * (100 * (ℓ : ℝ) * Real.log 2) + 2 := by linarith
        _ ≤ (2 : ℝ) ^ ℓ * (100 * (ℓ : ℝ)) + 2 * (2 : ℝ) ^ ℓ := by
            have : 0 ≤ (2 : ℝ) ^ ℓ * (100 * (ℓ : ℝ)) := by positivity
            nlinarith
        _ = (2 : ℝ) ^ ℓ * (100 * (ℓ : ℝ) + 2) := by ring
        _ ≤ (2 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ := mul_le_mul_of_nonneg_left h100 (by positivity)
        _ = (2 : ℝ) ^ (2 * ℓ) := by rw [← pow_add, two_mul]
    have hM_le : (M : ℝ) ≤ (2 : ℝ) ^ (100 * ℓ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : 100 * ℓ - 3 ≤ 100 * ℓ)
    have hsize_le : ((M * (L + 1) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (103 * ℓ) := by
      push_cast
      have h1 : (M : ℝ) * ((L : ℝ) + 1) ≤ (2 : ℝ) ^ (100 * ℓ) * (2 : ℝ) ^ (2 * ℓ) :=
        mul_le_mul hM_le hL1_le (by positivity) (by positivity)
      have h2 : (2 : ℝ) ^ (100 * ℓ) * (2 : ℝ) ^ (2 * ℓ) = (2 : ℝ) ^ (102 * ℓ) := by
        rw [← pow_add]; congr 1; omega
      have h3 : (2 : ℝ) ^ (102 * ℓ) + 1 ≤ (2 : ℝ) ^ (103 * ℓ) := by
        have hle : (2 : ℝ) ^ (102 * ℓ) ≤ (2 : ℝ) ^ (103 * ℓ) / 2 := by
          have : (2 : ℝ) ^ (102 * ℓ) * 2 ≤ (2 : ℝ) ^ (103 * ℓ) := by
            rw [← pow_succ]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        have hge : (1 : ℝ) ≤ (2 : ℝ) ^ (102 * ℓ) := one_le_pow₀ (by norm_num)
        linarith
      linarith
    have h2pow_exp : (2 : ℝ) ^ (103 * ℓ) ≤ Real.exp (150 * x0) := by
      have h2e : (2 : ℝ) ^ (103 * ℓ) = Real.exp ((103 * (ℓ : ℝ)) * Real.log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1; push_cast; ring
      rw [h2e, Real.exp_le_exp]
      have hlog2 := log_two_le_one
      have _hℓ_le_2x0 : (ℓ : ℝ) ≤ 2 * x0 := by linarith
      have h1 : 103 * (ℓ : ℝ) * Real.log 2 ≤ 103 * (ℓ : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ 103 * (ℓ : ℝ) by positivity]
      linarith
    exact hsize_le.trans h2pow_exp
  · intro a ha
    have hfalse : ∀ ω : Ω, (amanoF3Raw ω.1).eval a = false := by
      intro ω
      have hmem := ω.2
      rw [mem_filter] at hmem
      exact hmem.2 a ha
    refine ⟨hfalse, ?_⟩
    have hempty : (univ.filter fun ω : Ω ↦ (amanoF3Raw ω.1).eval a = true) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ω hω
      have := (mem_filter.mp hω).2
      rw [hfalse ω] at this; cases this
    simp [hempty]
  · intro a ha
    let Accept : Finset Ω₃ := univ.filter fun ω₃ : Ω₃ ↦ (amanoF3Raw ω₃).eval a = true
    have hAcc_ge : (7 / 8 : ℝ) ≤ (Accept.card : ℝ) / (Fintype.card Ω₃ : ℝ) := by
      have hdisj : Disjoint Accept (univ.filter fun ω₃ : Ω₃ ↦ (amanoF3Raw ω₃).eval a = false) := by
        rw [Finset.disjoint_filter]
        intro ω₃ _ h1 h2; rw [h1] at h2; cases h2
      have hunion : Accept ∪ (univ.filter fun ω₃ : Ω₃ ↦ (amanoF3Raw ω₃).eval a = false) = univ := by
        ext ω₃; simp [Accept]
      have hsum : (Accept.card : ℝ) +
          ((univ.filter fun ω₃ : Ω₃ ↦ (amanoF3Raw ω₃).eval a = false).card : ℝ) =
          (Fintype.card Ω₃ : ℝ) := by
        have := Finset.card_union_of_disjoint hdisj
        rw [hunion, card_univ] at this
        exact_mod_cast this.symm
      have hfail := amano_high_weight_fail_le (by omega) hL_ge hM_pos hMp₂ ha
      have hpos : (0 : ℝ) < (Fintype.card Ω₃ : ℝ) := by positivity
      rw [le_div_iff₀ hpos]
      rw [div_le_iff₀ hpos] at hfail
      linarith
    have hcard_inter : ((Accept ∩ Good).card : ℝ) ≥
      (Accept.card : ℝ) - ((univ \ Good).card : ℝ) := by
      have hsub : Accept ⊆ (Accept ∩ Good) ∪ (univ \ Good) := by
        intro ω₃ hω₃
        by_cases hg : ω₃ ∈ Good
        · exact mem_union_left _ (mem_inter.mpr ⟨hω₃, hg⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, hg⟩)
      have hle : Accept.card ≤ (Accept ∩ Good).card + (univ \ Good).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have : (Accept.card : ℝ) ≤ ((Accept ∩ Good).card : ℝ) + ((univ \ Good).card : ℝ) := by
        exact_mod_cast hle
      linarith
    have hGood_le : (Fintype.card Ω : ℝ) ≤ (Fintype.card Ω₃ : ℝ) := by
      rw [Fintype.card_coe]
      exact_mod_cast Finset.card_le_univ Good
    have hbij : (univ.filter fun ω : Ω ↦ (amanoF3Raw ω.1).eval a = true).card =
        (Accept ∩ Good).card := by
      refine Finset.card_bij (fun ω _ ↦ ω.1) ?_ ?_ ?_
      · intro ω hω
        rw [mem_filter] at hω
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hω.2⟩, ω.2⟩
      · intro ω₁ _ ω₂ _ h; exact Subtype.ext h
      · intro ω₃ hω₃
        obtain ⟨hA, hG⟩ := mem_inter.mp hω₃
        exact ⟨⟨ω₃, hG⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hA).2⟩, rfl⟩
    rw [hbij]
    have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by positivity
    have hΩ₃_pos : (0 : ℝ) < (Fintype.card Ω₃ : ℝ) := by positivity
    calc (3 / 4 : ℝ) = 7 / 8 - 1 / 8 := by norm_num
      _ ≤ (Accept.card : ℝ) / (Fintype.card Ω₃ : ℝ) -
            ((univ \ Good).card : ℝ) / (Fintype.card Ω₃ : ℝ) := by linarith
      _ = ((Accept.card : ℝ) - ((univ \ Good).card : ℝ)) / (Fintype.card Ω₃ : ℝ) := by ring
      _ ≤ ((Accept ∩ Good).card : ℝ) / (Fintype.card Ω₃ : ℝ) :=
            div_le_div_of_nonneg_right hcard_inter hΩ₃_pos.le
      _ ≤ ((Accept ∩ Good).card : ℝ) / (Fintype.card Ω : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hΩ_pos hGood_le

end Papers.lipics_ccc_2019_23

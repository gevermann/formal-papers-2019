module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Capelli and Stefan Mengel, "Tractable
   QBF by Knowledge Compilation", lipics-stacs-2019-18, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.18. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.lipics_stacs_2019_18.SauerhoffFBDD

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Necessity of Structuredness (Lemma 14)

This module formalizes **Lemma 14** of `lipics-stacs-2019-18`: for every `n`, there exists a
Boolean function `f_n` in `n² + 1` variables computed by a read-once layered FBDD (`LayeredFBDD`
with `IsReadOnce`) of size `O(n²)` and constant width `≤ 12`, together with a single variable `x`,
such that every deterministic decomposable NNF (`Cslib.Circuits.NNF` with `IsDecomposable` and
`IsDeterministic`) computing `∃ x f_n` has size `2 ^ Ω(n)`.

Building on `SauerhoffFBDD`, this module proves an elementary `2 × 2` tensor spectral-norm
discrepancy bound showing that every balanced rectangle `R ⊆ {0, 1}^{n × n}` satisfies
`|∑_{X ∈ R} (-1)^{R_n(X) ⊕ C_n(X)}| ≤ 2^{n²} (9/10)^{⌊n/24⌋}`, and combines it with the exact
disjoint balanced-rectangle partition of `d-DNNF` to obtain **Lemma 14**
(`lemma14_layeredFBDD_detDNNF_lowerBound`).
-/

public section

namespace Papers.lipics_stacs_2019_18

open Set Cslib.Circuits Cslib.Circuits.NNF Cslib.Communication.MultiPartition

/-! ### Section 3: Elementary `2 × 2` Spectral-Norm Discrepancy Bound for `S_n` -/

section DiscrepancyBound

/-- Discrepancy character `ψ(X) = (-1)^{R_n(X) ⊕ C_n(X)}`. -/
private def psi {n : ℕ} (X : Fin n × Fin n → Bool) : ℝ :=
  if sauerhoffR X = sauerhoffC X then 1 else -1

private theorem psi_transpose {n : ℕ} (X : Fin n × Fin n → Bool) :
    psi (fun p => X (p.2, p.1)) = psi X := by
  simp only [psi]
  have hR : sauerhoffR (fun p => X (p.2, p.1)) = sauerhoffC X := rfl
  have hC : sauerhoffC (fun p => X (p.2, p.1)) = sauerhoffR X := rfl
  rw [hR, hC]
  exact if_congr eq_comm rfl rfl

/-- `2 × 2` kernel entry `K2 s a b = (-1)^{[a + b + s ≡ 0 (mod 3)]}` for `s ∈ Fin 3`. -/
private def K2 (s : Fin 3) (a b : Bool) : ℝ :=
  if ((if a then 1 else 0) + (if b then 1 else 0) + s.val) % 3 = 0 then -1 else 1

/-- Squared spectral norm `λ(s)²` of `K2 s`: `2` for `s ∈ {0, 1}`, `4` for `s = 2`. -/
private def lamSq (s : Fin 3) : ℝ :=
  if s.val = 2 then 4 else 2

/-- Spectral norm `λ(s)` of `K2 s`: `√2` for `s ∈ {0, 1}`, `2` for `s = 2`. -/
private noncomputable def lam (s : Fin 3) : ℝ :=
  if s.val = 2 then 2 else Real.sqrt 2

private theorem lam_sq (s : Fin 3) : lam s ^ 2 = lamSq s := by
  simp only [lam, lamSq]
  split_ifs
  · norm_num
  · exact Real.sq_sqrt (by norm_num)

private theorem lam_nonneg (s : Fin 3) : 0 ≤ lam s := by
  simp only [lam]
  split_ifs
  · norm_num
  · exact Real.sqrt_nonneg _

private theorem k2_op_norm_sq (s : Fin 3) (x₀ x₁ : ℝ) :
    (K2 s false false * x₀ + K2 s false true * x₁) ^ 2 +
      (K2 s true false * x₀ + K2 s true true * x₁) ^ 2 ≤ lamSq s * (x₀ ^ 2 + x₁ ^ 2) := by
  fin_cases s <;> simp only [K2, lamSq] <;> norm_num <;>
    nlinarith [sq_nonneg (x₀ + x₁), sq_nonneg (x₀ - x₁)]

/-- Tensor `L²` operator-norm bound for `∏_{i < k} K2 (s i)`. -/
private theorem tensor_k2_l2_le : ∀ (k : ℕ) (s : Fin k → Fin 3) (g : (Fin k → Bool) → ℝ),
    ∑ u : Fin k → Bool,
      (∑ v : Fin k → Bool, (∏ i : Fin k, K2 (s i) (u i) (v i)) * g v) ^ 2 ≤
      (∏ i : Fin k, lamSq (s i)) * ∑ v : Fin k → Bool, g v ^ 2
  | 0, s, g => by
    simp [Finset.univ_unique]
  | k + 1, s, g => by
    let e := Fin.consEquiv (fun _ : Fin (k + 1) => Bool)
    have hsum_split : ∀ (F : (Fin (k + 1) → Bool) → ℝ),
        ∑ x : Fin (k + 1) → Bool, F x =
          ∑ x' : Fin k → Bool, (F (Fin.cons false x') + F (Fin.cons true x')) := by
      intro F
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Fintype.sum_bool, add_comm]
      rfl
    let h (b : Bool) (u' : Fin k → Bool) : ℝ :=
      ∑ v' : Fin k → Bool, (∏ i : Fin k, K2 (s i.succ) (u' i) (v' i)) * g (Fin.cons b v')
    have hinner : ∀ (u₀ : Bool) (u' : Fin k → Bool),
        (∑ v : Fin (k + 1) → Bool,
          (∏ i : Fin (k + 1), K2 (s i) (Fin.cons (α := fun _ => Bool) u₀ u' i) (v i)) * g v) =
          K2 (s 0) u₀ false * h false u' + K2 (s 0) u₀ true * h true u' := by
      intro u₀ u'
      rw [hsum_split]
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      simp only [h, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v' _ => by ring
    rw [hsum_split]
    calc ∑ u' : Fin k → Bool,
          ((∑ v : Fin (k + 1) → Bool,
              (∏ i, K2 (s i) (Fin.cons (α := fun _ => Bool) false u' i) (v i)) * g v) ^ 2 +
            (∑ v : Fin (k + 1) → Bool,
              (∏ i, K2 (s i) (Fin.cons (α := fun _ => Bool) true u' i) (v i)) * g v) ^ 2)
        = ∑ u' : Fin k → Bool,
            ((K2 (s 0) false false * h false u' + K2 (s 0) false true * h true u') ^ 2 +
              (K2 (s 0) true false * h false u' + K2 (s 0) true true * h true u') ^ 2) := by
          refine Finset.sum_congr rfl fun u' _ => by rw [hinner false u', hinner true u']
      _ ≤ ∑ u' : Fin k → Bool, lamSq (s 0) * (h false u' ^ 2 + h true u' ^ 2) :=
          Finset.sum_le_sum fun u' _ => k2_op_norm_sq (s 0) (h false u') (h true u')
      _ = lamSq (s 0) * ((∑ u' : Fin k → Bool, h false u' ^ 2) +
            (∑ u' : Fin k → Bool, h true u' ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ lamSq (s 0) * ((∏ i : Fin k, lamSq (s i.succ)) *
            (∑ v' : Fin k → Bool, g (Fin.cons false v') ^ 2) +
            (∏ i : Fin k, lamSq (s i.succ)) *
            (∑ v' : Fin k → Bool, g (Fin.cons true v') ^ 2)) := by
          have h0 : 0 ≤ lamSq (s 0) := by simp only [lamSq]; split_ifs <;> norm_num
          exact mul_le_mul_of_nonneg_left
            (add_le_add (tensor_k2_l2_le k (fun i => s i.succ) (fun v' => g (Fin.cons false v')))
              (tensor_k2_l2_le k (fun i => s i.succ) (fun v' => g (Fin.cons true v')))) h0
      _ = (∏ i : Fin (k + 1), lamSq (s i)) * ∑ v : Fin (k + 1) → Bool, g v ^ 2 := by
          rw [Fin.prod_univ_succ, hsum_split, Finset.sum_add_distrib]; ring

/-- Bilinear spectral-norm bound for `|f|, |g| ≤ 1`:
`|∑_{u, v} f(u) g(v) ∏_i K2(s_i, u_i, v_i)| ≤ (∏_i λ(s_i)) * 2^k`. -/
private theorem abs_bilinear_tensor_k2_le {k : ℕ} (s : Fin k → Fin 3)
    (f g : (Fin k → Bool) → ℝ) (hf : ∀ u, |f u| ≤ 1) (hg : ∀ v, |g v| ≤ 1) :
    |∑ u : Fin k → Bool, ∑ v : Fin k → Bool,
        f u * g v * ∏ i : Fin k, K2 (s i) (u i) (v i)| ≤
      (∏ i : Fin k, lam (s i)) * (2 : ℝ) ^ k := by
  let Mg (u : Fin k → Bool) : ℝ := ∑ v : Fin k → Bool, (∏ i : Fin k, K2 (s i) (u i) (v i)) * g v
  have hrew : (∑ u : Fin k → Bool, ∑ v : Fin k → Bool,
        f u * g v * ∏ i : Fin k, K2 (s i) (u i) (v i)) =
      ∑ u : Fin k → Bool, f u * Mg u := by
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Mg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hrew]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k → Bool)) f Mg
  have hf_sq : ∑ u : Fin k → Bool, f u ^ 2 ≤ (2 : ℝ) ^ k := by
    calc ∑ u : Fin k → Bool, f u ^ 2
        ≤ ∑ _u : Fin k → Bool, (1 : ℝ) := Finset.sum_le_sum fun u _ => by
          nlinarith [abs_le.mp (hf u)]
      _ = (2 : ℝ) ^ k := by simp
  have hg_sq : ∑ v : Fin k → Bool, g v ^ 2 ≤ (2 : ℝ) ^ k := by
    calc ∑ v : Fin k → Bool, g v ^ 2
        ≤ ∑ _v : Fin k → Bool, (1 : ℝ) := Finset.sum_le_sum fun v _ => by
          nlinarith [abs_le.mp (hg v)]
      _ = (2 : ℝ) ^ k := by simp
  have hMg_sq : ∑ u : Fin k → Bool, Mg u ^ 2 ≤ (∏ i : Fin k, lamSq (s i)) * (2 : ℝ) ^ k :=
    (tensor_k2_l2_le k s g).trans
      (mul_le_mul_of_nonneg_left hg_sq
        (Finset.prod_nonneg fun i _ => by simp only [lamSq]; split_ifs <;> norm_num))
  have hprod_sq : (∏ i : Fin k, lam (s i)) ^ 2 = ∏ i : Fin k, lamSq (s i) := by
    rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ => lam_sq (s i)
  have hsq : (∑ u : Fin k → Bool, f u * Mg u) ^ 2 ≤
      ((∏ i : Fin k, lam (s i)) * (2 : ℝ) ^ k) ^ 2 := by
    have hnn1 : 0 ≤ ∑ u : Fin k → Bool, f u ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ ∑ u : Fin k → Bool, Mg u ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hmul : (∑ u : Fin k → Bool, f u ^ 2) * (∑ u : Fin k → Bool, Mg u ^ 2) ≤
        (2 : ℝ) ^ k * ((∏ i : Fin k, lamSq (s i)) * (2 : ℝ) ^ k) :=
      mul_le_mul hf_sq hMg_sq hnn2 (by positivity)
    calc (∑ u : Fin k → Bool, f u * Mg u) ^ 2
        ≤ (∑ u : Fin k → Bool, f u ^ 2) * (∑ u : Fin k → Bool, Mg u ^ 2) := hcs
      _ ≤ (2 : ℝ) ^ k * ((∏ i : Fin k, lamSq (s i)) * (2 : ℝ) ^ k) := hmul
      _ = ((∏ i : Fin k, lam (s i)) * (2 : ℝ) ^ k) ^ 2 := by rw [mul_pow, hprod_sq]; ring
  have hrhs_nn : 0 ≤ (∏ i : Fin k, lam (s i)) * (2 : ℝ) ^ k :=
    mul_nonneg (Finset.prod_nonneg fun i _ => lam_nonneg _) (by positivity)
  exact abs_le_of_sq_le_sq hsq hrhs_nn

/-- Count of `m`-bit strings whose Hamming weight is `r (mod 3)`. -/
private def countMod3 (m : ℕ) (r : Fin 3) : ℕ :=
  (Finset.univ.filter fun w : Fin m → Bool =>
    (Finset.univ.filter fun j : Fin m => w j = true).card % 3 = r.val).card

private theorem countMod3_balanced (m : ℕ) :
    countMod3 m 0 + countMod3 m 1 + countMod3 m 2 = 2 ^ m ∧
    ∀ r₁ r₂ : Fin 3, countMod3 m r₁ ≤ countMod3 m r₂ + 1 := by
  induction m with
  | zero =>
    constructor
    · decide
    · intro r₁ r₂; fin_cases r₁ <;> fin_cases r₂ <;> decide
  | succ m ih =>
    have hrec : ∀ r : Fin 3,
        countMod3 (m + 1) r =
          countMod3 m r + countMod3 m ⟨(r.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ := by
      intro r
      let S := Finset.univ.filter fun w : Fin (m + 1) → Bool =>
        (Finset.univ.filter fun j : Fin (m + 1) => w j = true).card % 3 = r.val
      let S₀ := S.filter fun w => w 0 = false
      let S₁ := S.filter fun w => w 0 = true
      have hsplit : S.card = S₀.card + S₁.card := by
        have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun w => w 0 = false)
        have h1 : S.filter (fun w => ¬ w 0 = false) = S₁ := by
          ext w; cases hw : w 0 <;> simp [S₁, hw]
        rw [h1] at h; exact h.symm
      have hcard_cons : ∀ (b : Bool) (w' : Fin m → Bool),
          (Finset.univ.filter fun j : Fin (m + 1) =>
              Fin.cons (α := fun _ => Bool) b w' j = true).card =
            (Finset.univ.filter fun j : Fin m => w' j = true).card + (if b then 1 else 0) := by
        intro b w'
        simp_rw [Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        cases b <;> simp [Nat.add_comm]
      have h0 : S₀.card = countMod3 m r := by
        refine Finset.card_bij (fun w _ => Fin.tail w) ?_ ?_ ?_
        · intro w hw
          obtain ⟨hwS, hw0⟩ := Finset.mem_filter.mp hw
          have hwr := (Finset.mem_filter.mp hwS).2
          have hcons : w = Fin.cons false (Fin.tail w) := by
            funext j; refine Fin.cases ?_ (fun _ => rfl) j; simpa using hw0
          rw [hcons, hcard_cons] at hwr
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hwr⟩
        · intro w₁ h1 w₂ h2 hEq
          have hw1 : w₁ 0 = false := (Finset.mem_filter.mp h1).2
          have hw2 : w₂ 0 = false := (Finset.mem_filter.mp h2).2
          funext j; refine Fin.cases (hw1.trans hw2.symm) (fun i => congrFun hEq i) j
        · intro w' hw'
          have hwr := (Finset.mem_filter.mp hw').2
          refine ⟨Fin.cons false w', ?_, by funext i; rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rw [hcard_cons]; simpa using hwr
      have h1 : S₁.card = countMod3 m ⟨(r.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ := by
        refine Finset.card_bij (fun w _ => Fin.tail w) ?_ ?_ ?_
        · intro w hw
          obtain ⟨hwS, hw0⟩ := Finset.mem_filter.mp hw
          have hwr := (Finset.mem_filter.mp hwS).2
          have hcons : w = Fin.cons true (Fin.tail w) := by
            funext j; refine Fin.cases ?_ (fun _ => rfl) j; simpa using hw0
          rw [hcons, hcard_cons] at hwr
          simp only [↓reduceIte] at hwr
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp only
          have hr3 : r.val < 3 := r.isLt
          omega
        · intro w₁ h1 w₂ h2 hEq
          have hw1 : w₁ 0 = true := (Finset.mem_filter.mp h1).2
          have hw2 : w₂ 0 = true := (Finset.mem_filter.mp h2).2
          funext j; refine Fin.cases (hw1.trans hw2.symm) (fun i => congrFun hEq i) j
        · intro w' hw'
          have hwr := (Finset.mem_filter.mp hw').2
          refine ⟨Fin.cons true w', ?_, by funext i; rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rw [hcard_cons]; simp only [↓reduceIte]
          dsimp only at hwr
          have hr3 : r.val < 3 := r.isLt
          omega
      change S.card = _; omega
    obtain ⟨hsum, hdiff⟩ := ih
    have h0 := hrec 0; have h1 := hrec 1; have h2 := hrec 2
    have h0' : countMod3 (m + 1) 0 = countMod3 m 0 + countMod3 m 2 := by simpa using h0
    have h1' : countMod3 (m + 1) 1 = countMod3 m 1 + countMod3 m 0 := by simpa using h1
    have h2' : countMod3 (m + 1) 2 = countMod3 m 2 + countMod3 m 1 := by simpa using h2
    have d01 := hdiff 0 1; have d10 := hdiff 1 0
    have d02 := hdiff 0 2; have d20 := hdiff 2 0
    have d12 := hdiff 1 2; have d21 := hdiff 2 1
    constructor
    · rw [pow_succ]; omega
    · intro r₁ r₂
      have hfin : ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2 := by decide
      rcases hfin r₁ with rfl | rfl | rfl <;> rcases hfin r₂ with rfl | rfl | rfl <;> omega

private theorem two_mul_countMod3_le {m : ℕ} (hm : 2 ≤ m) (r : Fin 3) :
    2 * countMod3 m r ≤ 2 ^ m := by
  obtain ⟨hsum, hdiff⟩ := countMod3_balanced m
  have h4 : 4 ≤ 2 ^ m := calc
    4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have d0 := hdiff r 0; have d1 := hdiff r 1; have d2 := hdiff r 2
  fin_cases r <;> omega

/-- Expected value of `lam (weight w % 3)` over `w : Fin m → Bool` (`m ≥ 2`) is at most `9 / 5`. -/
private theorem sum_lam_mod3_le {m : ℕ} (hm : 2 ≤ m) :
    ∑ w : Fin m → Bool,
      lam ⟨(Finset.univ.filter fun j : Fin m => w j = true).card % 3, Nat.mod_lt _ (by omega)⟩ ≤
      (9 / 5 : ℝ) * (2 : ℝ) ^ m := by
  let S₂ := Finset.univ.filter fun w : Fin m → Bool =>
    (Finset.univ.filter fun j : Fin m => w j = true).card % 3 = 2
  have hsum : (∑ w : Fin m → Bool,
      lam ⟨(Finset.univ.filter fun j : Fin m => w j = true).card % 3, Nat.mod_lt _ (by omega)⟩) =
      (S₂.card : ℝ) * 2 + ((2 ^ m - S₂.card : ℕ) : ℝ) * Real.sqrt 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun w : Fin m → Bool => (Finset.univ.filter fun j : Fin m => w j = true).card % 3 = 2)]
    have h1 : ∑ w ∈ S₂,
        lam ⟨(Finset.univ.filter fun j : Fin m => w j = true).card % 3, Nat.mod_lt _ (by omega)⟩ =
        (S₂.card : ℝ) * 2 := by
      calc ∑ w ∈ S₂, _
          = ∑ _w ∈ S₂, (2 : ℝ) := Finset.sum_congr rfl fun w hw => by
            simp only [lam, (Finset.mem_filter.mp hw).2, ↓reduceIte]
        _ = (S₂.card : ℝ) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ w ∈ Finset.univ.filter (fun w : Fin m → Bool =>
          ¬ (Finset.univ.filter fun j : Fin m => w j = true).card % 3 = 2),
        lam ⟨(Finset.univ.filter fun j : Fin m => w j = true).card % 3, Nat.mod_lt _ (by omega)⟩ =
        ((2 ^ m - S₂.card : ℕ) : ℝ) * Real.sqrt 2 := by
      have hcard_not : (Finset.univ.filter (fun w : Fin m → Bool =>
            ¬ (Finset.univ.filter fun j : Fin m => w j = true).card % 3 = 2)).card =
          2 ^ m - S₂.card := by
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin m → Bool)))
          (p := fun w => (Finset.univ.filter fun j : Fin m => w j = true).card % 3 = 2)
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
        change S₂.card + _ = 2 ^ m at htot
        omega
      calc ∑ w ∈ _, _
          = ∑ _w ∈ _, Real.sqrt 2 := Finset.sum_congr rfl fun w hw => by
            simp only [lam, (Finset.mem_filter.mp hw).2, ↓reduceIte]
        _ = ((2 ^ m - S₂.card : ℕ) : ℝ) * Real.sqrt 2 := by
            rw [Finset.sum_const, hcard_not, nsmul_eq_mul]
    change (∑ w ∈ S₂, _) + _ = _
    rw [h1, h2]
  rw [hsum]
  have hc2 : 2 * S₂.card ≤ 2 ^ m := two_mul_countMod3_le hm 2
  have hle_2m : S₂.card ≤ 2 ^ m := by omega
  rw [Nat.cast_sub hle_2m, Nat.cast_pow, Nat.cast_ofNat]
  have hsqrt : Real.sqrt 2 ≤ 8 / 5 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsqrt_le_2 : Real.sqrt 2 ≤ 2 := by linarith
  have hc2_r : 2 * (S₂.card : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hc2
  nlinarith

/-- For `n ≥ 2`, at least half of all `n × n` Boolean matrices satisfy `sauerhoffR X = false`
(and by transpose, at least half satisfy `sauerhoffC X = false`). -/
private theorem two_mul_card_sauerhoffR_false_ge {n : ℕ} (hn : 2 ≤ n) :
    2 ^ (n * n) ≤ 2 * (Finset.univ.filter fun X : Fin n × Fin n → Bool =>
      sauerhoffR X = false).card := by
  let e : (Fin n × Fin n → Bool) ≃ (Fin n → Fin n → Bool) := Equiv.curry _ _ _
  have hprod : ∑ X : Fin n × Fin n → Bool, (if sauerhoffR X then (-1 : ℝ) else 1) =
      (∑ row : Fin n → Bool, if gMod3 row then (-1 : ℝ) else 1) ^ n := by
    rw [← Equiv.sum_comp e.symm]
    have hfactor : ∀ M : Fin n → Fin n → Bool,
        (if sauerhoffR (e.symm M) then (-1 : ℝ) else 1) =
          ∏ i : Fin n, (if gMod3 (M i) then (-1 : ℝ) else 1) := by
      intro M
      have hprod_neg : ∏ i : Fin n, (if gMod3 (M i) then (-1 : ℝ) else 1) =
          (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin n => gMod3 (M i) = true).card := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      rw [hprod_neg]
      simp only [sauerhoffR_eq]
      change (if decide (Odd (Finset.univ.filter fun i : Fin n => gMod3 (M i) = true).card)
          then (-1 : ℝ) else 1) = _
      by_cases hodd : Odd (Finset.univ.filter fun i : Fin n => gMod3 (M i) = true).card
      · simp [hodd, hodd.neg_one_pow]
      · have hev : Even (Finset.univ.filter fun i : Fin n => gMod3 (M i) = true).card :=
          Nat.not_odd_iff_even.mp hodd
        simp [hodd, hev.neg_one_pow]
    simp_rw [hfactor]
    have hps : (∑ M : Fin n → Fin n → Bool,
          ∏ i : Fin n, (if gMod3 (M i) then (-1 : ℝ) else 1)) =
        ∏ _i : Fin n, ∑ row : Fin n → Bool, (if gMod3 row then (-1 : ℝ) else 1) :=
      (Fintype.prod_sum (fun (_ : Fin n) (row : Fin n → Bool) =>
        if gMod3 row then (-1 : ℝ) else 1)).symm
    rw [hps, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hrow_nn : 0 ≤ ∑ row : Fin n → Bool, if gMod3 row then (-1 : ℝ) else 1 := by
    let S₀ := Finset.univ.filter fun row : Fin n → Bool => gMod3 row = true
    have hcard_S0 : S₀.card = countMod3 n 0 := rfl
    have hc0 : 2 * S₀.card ≤ 2 ^ n := hcard_S0 ▸ two_mul_countMod3_le hn 0
    have hle : S₀.card ≤ 2 ^ n := by omega
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun row : Fin n → Bool => gMod3 row = true)]
    have h1 : ∑ row ∈ S₀, (if gMod3 row then (-1 : ℝ) else 1) = -(S₀.card : ℝ) := by
      calc ∑ row ∈ S₀, _ = ∑ _row ∈ S₀, (-1 : ℝ) :=
            Finset.sum_congr rfl fun r hr => by simp [(Finset.mem_filter.mp hr).2]
        _ = -(S₀.card : ℝ) := by simp
    have h2 : ∑ row ∈ Finset.univ.filter (fun row : Fin n → Bool => ¬ gMod3 row = true),
        (if gMod3 row then (-1 : ℝ) else 1) = ((2 ^ n - S₀.card : ℕ) : ℝ) := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n → Bool))) (p := fun row => gMod3 row = true)
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
      change S₀.card + _ = 2 ^ n at htot
      calc ∑ row ∈ _, _ = ∑ _row ∈ _, (1 : ℝ) :=
            Finset.sum_congr rfl fun r hr => by simp [(Finset.mem_filter.mp hr).2]
        _ = ((2 ^ n - S₀.card : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1; omega
    change (∑ row ∈ S₀, _) + _ ≥ 0
    rw [h1, h2, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat]
    have : 2 * (S₀.card : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hc0
    linarith
  have hsum_nn : 0 ≤ ∑ X : Fin n × Fin n → Bool, (if sauerhoffR X then (-1 : ℝ) else 1) := by
    rw [hprod]; exact pow_nonneg hrow_nn n
  let F := Finset.univ.filter fun X : Fin n × Fin n → Bool => sauerhoffR X = false
  let T := Finset.univ.filter fun X : Fin n × Fin n → Bool => sauerhoffR X = true
  have hFT : F.card + T.card = 2 ^ (n * n) := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n × Fin n → Bool))) (p := fun X => sauerhoffR X = false)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_prod,
      Fintype.card_fin] at htot
    have hT : Finset.univ.filter (fun X : Fin n × Fin n → Bool => ¬ sauerhoffR X = false) = T := by
      ext X; cases h : sauerhoffR X <;> simp [T, h]
    rw [hT] at htot; exact htot
  have hval : ∑ X : Fin n × Fin n → Bool, (if sauerhoffR X then (-1 : ℝ) else 1) =
      (F.card : ℝ) - (T.card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun X : Fin n × Fin n → Bool => sauerhoffR X = true)]
    have hTsum : ∑ X ∈ T, (if sauerhoffR X then (-1 : ℝ) else 1) = -(T.card : ℝ) := by
      calc ∑ X ∈ T, _ = ∑ _X ∈ T, (-1 : ℝ) :=
            Finset.sum_congr rfl fun X hX => by simp [(Finset.mem_filter.mp hX).2]
        _ = -(T.card : ℝ) := by simp
    have hFsum : ∑ X ∈ Finset.univ.filter (fun X : Fin n × Fin n → Bool => ¬ sauerhoffR X = true),
        (if sauerhoffR X then (-1 : ℝ) else 1) = (F.card : ℝ) := by
      have hFeq : Finset.univ.filter
          (fun X : Fin n × Fin n → Bool => ¬ sauerhoffR X = true) = F := by
        ext X; simp [F]
      rw [hFeq]
      calc ∑ X ∈ F, _ = ∑ _X ∈ F, (1 : ℝ) :=
            Finset.sum_congr rfl fun X hX => by simp [(Finset.mem_filter.mp hX).2]
        _ = (F.card : ℝ) := by simp
    change (∑ X ∈ T, _) + _ = _
    rw [hTsum, hFsum]; ring
  rw [hval] at hsum_nn
  have hle : (T.card : ℝ) ≤ (F.card : ℝ) := by linarith
  have hle_nat : T.card ≤ F.card := by exact_mod_cast hle
  change 2 ^ (n * n) ≤ 2 * F.card
  omega

/-- Balanced grid-split lemma: for `n ≥ 6` and any balanced subset `A ⊆ Fin n × Fin n`, either
`A` or its transpose `Aᵀ` has at least `n / 6` split rows, and hence admits a column subset `L`
and `I' ⊆ Fin n` with `24 * |I'| ≥ n` such that each `i ∈ I'` has `cA i ∈ L` with `(i, cA i) ∈ A`
and `cB i ∉ L` with `(i, cB i) ∉ A`. -/
private theorem exists_split_rows_or_cols {n : ℕ} (hn : 6 ≤ n) (A : Finset (Fin n × Fin n))
    (hA : IsBalanced A) :
    (∃ (I' : Finset (Fin n)) (L : Finset (Fin n)) (cA cB : Fin n → Fin n),
      n ≤ 24 * I'.card ∧
      ∀ i ∈ I', cA i ∈ L ∧ cB i ∉ L ∧ (i, cA i) ∈ A ∧ (i, cB i) ∉ A) ∨
    (∃ (I' : Finset (Fin n)) (L : Finset (Fin n)) (cA cB : Fin n → Fin n),
      n ≤ 24 * I'.card ∧
      ∀ i ∈ I', cA i ∈ L ∧ cB i ∉ L ∧ (cA i, i) ∈ A ∧ (cB i, i) ∉ A) := by
  classical
  let splitRow := Finset.univ.filter fun i : Fin n =>
    (∃ j, (i, j) ∈ A) ∧ (∃ j, (i, j) ∉ A)
  let splitCol := Finset.univ.filter fun j : Fin n =>
    (∃ i, (i, j) ∈ A) ∧ (∃ i, (i, j) ∉ A)
  have hor : n ≤ 6 * splitRow.card ∨ n ≤ 6 * splitCol.card := by
    by_contra hboth
    push Not at hboth
    obtain ⟨hr_lt, hc_lt⟩ := hboth
    let monoRow := Finset.univ \ splitRow
    let monoCol := Finset.univ \ splitCol
    have hmr_pos : 0 < monoRow.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hmc_pos : 0 < monoCol.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hmr_pos
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hmc_pos
    have hrow_mono : ∀ i ∈ monoRow, (∀ j, (i, j) ∈ A) ∨ (∀ j, (i, j) ∉ A) := by
      intro i hi
      have hns : i ∉ splitRow := (Finset.mem_sdiff.mp hi).2
      simp only [splitRow, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_exists,
        not_not] at hns
      exact hns.symm
    have hcol_mono : ∀ j ∈ monoCol, (∀ i, (i, j) ∈ A) ∨ (∀ i, (i, j) ∉ A) := by
      intro j hj
      have hns : j ∉ splitCol := (Finset.mem_sdiff.mp hj).2
      simp only [splitCol, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_exists,
        not_not] at hns
      exact hns.symm
    have hmr_big : 5 * n < 6 * monoRow.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hmc_big : 5 * n < 6 * monoCol.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hA1 : n * n ≤ 3 * A.card := by simpa [Fintype.card_prod, Fintype.card_fin] using hA.1
    have hA2 : n * n ≤ 3 * Aᶜ.card := by simpa [Fintype.card_prod, Fintype.card_fin] using hA.2
    have hA_sum : A.card + Aᶜ.card = n * n := by
      have := Finset.card_add_card_compl A
      rw [Fintype.card_prod, Fintype.card_fin] at this
      exact this
    by_cases h00 : (i₀, j₀) ∈ A
    · have hsub : monoRow ×ˢ monoCol ⊆ A := by
        intro ⟨i, j⟩ hp
        obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
        have hcj0 : ∀ i', (i', j₀) ∈ A := (hcol_mono j₀ hj₀).resolve_right (fun h => h i₀ h00)
        have hri : ∀ j', (i, j') ∈ A := (hrow_mono i hi).resolve_right (fun h => h j₀ (hcj0 i))
        exact hri j
      have hle := Finset.card_le_card hsub
      rw [Finset.card_product] at hle
      nlinarith
    · have hsub : monoRow ×ˢ monoCol ⊆ Aᶜ := by
        intro ⟨i, j⟩ hp
        obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
        rw [Finset.mem_compl]
        have hcj0 : ∀ i', (i', j₀) ∉ A := (hcol_mono j₀ hj₀).resolve_left (fun h => h00 (h i₀))
        have hri : ∀ j', (i, j') ∉ A := (hrow_mono i hi).resolve_left (fun h => hcj0 i (h j₀))
        exact hri j
      have hle := Finset.card_le_card hsub
      rw [Finset.card_product] at hle
      nlinarith
  -- Helper: given `I` with `n ≤ 6 * |I|` and two distinct column indices `cA i ≠ cB i` per `i ∈ I`,
  -- averaging over all `L ⊆ Fin n` yields `L` separating at least `|I| / 4` rows.
  have havg : ∀ (I : Finset (Fin n)) (cA cB : Fin n → Fin n),
      n ≤ 6 * I.card → (∀ i ∈ I, cA i ≠ cB i) →
      ∃ L : Finset (Fin n), n ≤ 24 * (I.filter fun i => cA i ∈ L ∧ cB i ∉ L).card := by
    intro I cA cB hI hne
    have hsum_L : ∑ L : Finset (Fin n), (I.filter fun i => cA i ∈ L ∧ cB i ∉ L).card =
        I.card * 2 ^ (n - 2) := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      calc ∑ i ∈ I, ∑ L : Finset (Fin n), (if cA i ∈ L ∧ cB i ∉ L then 1 else 0)
          = ∑ _i ∈ I, 2 ^ (n - 2) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.sum_boole, Nat.cast_id]
            let rest : Finset (Fin n) := (Finset.univ.erase (cA i)).erase (cB i)
            have hcard_rest : rest.card = n - 2 := by
              have hmem : cB i ∈ Finset.univ.erase (cA i) :=
                Finset.mem_erase.mpr ⟨(hne i hi).symm, Finset.mem_univ _⟩
              rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin]
              omega
            have hbij : (Finset.univ.filter fun L : Finset (Fin n) => cA i ∈ L ∧ cB i ∉ L).card =
                rest.powerset.card := by
              refine Finset.card_bij (fun L _ => L.erase (cA i)) ?_ ?_ ?_
              · intro L hL
                obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hL).2
                rw [Finset.mem_powerset]
                intro x hx
                obtain ⟨hneA, hxL⟩ := Finset.mem_erase.mp hx
                exact Finset.mem_erase.mpr ⟨fun h => h2 (h ▸ hxL),
                  Finset.mem_erase.mpr ⟨hneA, Finset.mem_univ _⟩⟩
              · intro L₁ h1 L₂ h2 hEq
                have hA1 : cA i ∈ L₁ := (Finset.mem_filter.mp h1).2.1
                have hA2 : cA i ∈ L₂ := (Finset.mem_filter.mp h2).2.1
                rw [← Finset.insert_erase hA1, ← Finset.insert_erase hA2, hEq]
              · intro S hS
                rw [Finset.mem_powerset] at hS
                have hA_not : cA i ∉ S := fun h => by
                  have := hS h; simp [rest] at this
                have hB_not : cB i ∉ S := fun h => by
                  have := hS h; simp [rest] at this
                refine ⟨insert (cA i) S, ?_, Finset.erase_insert hA_not⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _, ?_⟩
                rw [Finset.mem_insert]; push Not
                exact ⟨(hne i hi).symm, hB_not⟩
            rw [hbij, Finset.card_powerset, hcard_rest]
        _ = I.card * 2 ^ (n - 2) := by rw [Finset.sum_const, smul_eq_mul]
    by_contra hall
    push Not at hall
    have hlt_sum : ∑ L : Finset (Fin n), 24 * (I.filter fun i => cA i ∈ L ∧ cB i ∉ L).card <
        ∑ _L : Finset (Fin n), n := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun L _ => hall L
    rw [← Finset.mul_sum, hsum_L, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin, smul_eq_mul] at hlt_sum
    have h2n : 2 ^ n = 4 * 2 ^ (n - 2) := by
      have : n = (n - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    rw [h2n] at hlt_sum
    have hpos : 0 < 2 ^ (n - 2) := Nat.two_pow_pos _
    nlinarith
  rcases hor with hr | hc
  · left
    let cA : Fin n → Fin n := fun i =>
      if h : ∃ j, (i, j) ∈ A then h.choose else ⟨0, by omega⟩
    let cB : Fin n → Fin n := fun i =>
      if h : ∃ j, (i, j) ∉ A then h.choose else ⟨0, by omega⟩
    have hcA : ∀ i ∈ splitRow, (i, cA i) ∈ A := fun i hi => by
      have h : ∃ j, (i, j) ∈ A := (Finset.mem_filter.mp hi).2.1
      simp only [cA, dite_eq_left h]; exact h.choose_spec
    have hcB : ∀ i ∈ splitRow, (i, cB i) ∉ A := fun i hi => by
      have h : ∃ j, (i, j) ∉ A := (Finset.mem_filter.mp hi).2.2
      simp only [cB, dite_eq_left h]; exact h.choose_spec
    have hne : ∀ i ∈ splitRow, cA i ≠ cB i := fun i hi hEq =>
      hcB i hi (hEq ▸ hcA i hi)
    obtain ⟨L, hL⟩ := havg splitRow cA cB hr hne
    refine ⟨splitRow.filter fun i => cA i ∈ L ∧ cB i ∉ L, L, cA, cB, hL, fun i hi => ?_⟩
    obtain ⟨hsp, h1, h2⟩ := Finset.mem_filter.mp hi
    exact ⟨h1, h2, hcA i hsp, hcB i hsp⟩
  · right
    let cA : Fin n → Fin n := fun j =>
      if h : ∃ i, (i, j) ∈ A then h.choose else ⟨0, by omega⟩
    let cB : Fin n → Fin n := fun j =>
      if h : ∃ i, (i, j) ∉ A then h.choose else ⟨0, by omega⟩
    have hcA : ∀ j ∈ splitCol, (cA j, j) ∈ A := fun j hj => by
      have h : ∃ i, (i, j) ∈ A := (Finset.mem_filter.mp hj).2.1
      simp only [cA, dite_eq_left h]; exact h.choose_spec
    have hcB : ∀ j ∈ splitCol, (cB j, j) ∉ A := fun j hj => by
      have h : ∃ i, (i, j) ∉ A := (Finset.mem_filter.mp hj).2.2
      simp only [cB, dite_eq_left h]; exact h.choose_spec
    have hne : ∀ j ∈ splitCol, cA j ≠ cB j := fun j hj hEq =>
      hcB j hj (hEq ▸ hcA j hj)
    obtain ⟨L, hL⟩ := havg splitCol cA cB hc hne
    refine ⟨splitCol.filter fun j => cA j ∈ L ∧ cB j ∉ L, L, cA, cB, hL, fun j hj => ?_⟩
    obtain ⟨hsp, h1, h2⟩ := Finset.mem_filter.mp hj
    exact ⟨h1, h2, hcA j hsp, hcB j hsp⟩

/-- Row-split discrepancy bound: if `R` is a rectangle for partition `A ⊔ Aᶜ` admitting `k` split
rows with `(i, cA i) ∈ A ∩ (I' × L)` and `(i, cB i) ∈ Aᶜ ∩ (I' × Lᶜ)`, then
`|∑_{X ∈ R} ψ(X)| ≤ 2^{n²} * (9 / 10)^k`. -/
private theorem abs_sum_psi_le_of_row_split {n : ℕ} (hn : 4 ≤ n)
    {A : Finset (Fin n × Fin n)} {R : Set (Fin n × Fin n → Bool)} [DecidablePred (· ∈ R)]
    (hmix : ∀ x ∈ R, ∀ y ∈ R, A.piecewise x y ∈ R)
    {I' L : Finset (Fin n)} {cA cB : Fin n → Fin n}
    (hsplit : ∀ i ∈ I', cA i ∈ L ∧ cB i ∉ L ∧ (i, cA i) ∈ A ∧ (i, cB i) ∉ A) :
    |∑ X ∈ Finset.univ.filter (fun X => X ∈ R), psi X| ≤
      (2 : ℝ) ^ (n * n) * (9 / 10 : ℝ) ^ I'.card := by
  classical
  let k := I'.card
  let eI : Fin k ≃ I' := ((Fintype.equivFin I').trans (finCongr (Fintype.card_coe I'))).symm
  let pA (r : Fin k) : Fin n × Fin n := ((eI r).1, cA (eI r).1)
  let pB (r : Fin k) : Fin n × Fin n := ((eI r).1, cB (eI r).1)
  let U : Finset (Fin n × Fin n) := Finset.univ.image pA
  let V : Finset (Fin n × Fin n) := Finset.univ.image pB
  let W : Finset (Fin n × Fin n) := (U ∪ V)ᶜ
  have hpA_inj : Function.Injective pA := fun r₁ r₂ h =>
    eI.injective (Subtype.ext (Prod.mk.inj h).1)
  have hpB_inj : Function.Injective pB := fun r₁ r₂ h =>
    eI.injective (Subtype.ext (Prod.mk.inj h).1)
  have hpA_A : ∀ r, pA r ∈ A := fun r => (hsplit _ (eI r).2).2.2.1
  have hpB_notA : ∀ r, pB r ∉ A := fun r => (hsplit _ (eI r).2).2.2.2
  have hUV_disj : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro p hU hV
    obtain ⟨r₁, -, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨r₂, -, hEq⟩ := Finset.mem_image.mp hV
    exact hpB_notA r₂ (hEq ▸ hpA_A r₁)
  -- Reconstruct a full matrix from `(u, v, z) : (Fin k → Bool) × (Fin k → Bool) × (W → Bool)`.
  let mkMat (u v : Fin k → Bool) (z : W → Bool) : Fin n × Fin n → Bool := fun p =>
    if hU : p ∈ U then u (Finset.mem_image.mp hU).choose
    else if hV : p ∈ V then v (Finset.mem_image.mp hV).choose
    else z ⟨p, Finset.mem_compl.mpr (by simp [hU, hV])⟩
  have hmk_A : ∀ u v z r, mkMat u v z (pA r) = u r := by
    intro u v z r
    have hmem : pA r ∈ U := Finset.mem_image_of_mem _ (Finset.mem_univ r)
    simp only [mkMat, dite_eq_left hmem]
    congr 1; exact hpA_inj (Finset.mem_image.mp hmem).choose_spec.2
  have hmk_B : ∀ u v z r, mkMat u v z (pB r) = v r := by
    intro u v z r
    have hnotU : pB r ∉ U := fun h => Finset.disjoint_left.mp hUV_disj h
      (Finset.mem_image_of_mem _ (Finset.mem_univ r))
    have hmem : pB r ∈ V := Finset.mem_image_of_mem _ (Finset.mem_univ r)
    simp only [mkMat, dite_eq_right hnotU, dite_eq_left hmem]
    congr 1; exact hpB_inj (Finset.mem_image.mp hmem).choose_spec.2
  have hmk_W : ∀ u v z (p : W), mkMat u v z p.1 = z p := by
    intro u v z p
    have hnotUV : p.1 ∉ U ∪ V := Finset.mem_compl.mp p.2
    have hnotU : p.1 ∉ U := fun h => hnotUV (Finset.mem_union_left _ h)
    have hnotV : p.1 ∉ V := fun h => hnotUV (Finset.mem_union_right _ h)
    simp [mkMat, hnotU, hnotV]
  have hmk_bij : Function.Bijective (fun t : (Fin k → Bool) × (Fin k → Bool) × (W → Bool) =>
      mkMat t.1 t.2.1 t.2.2) := by
    constructor
    · rintro ⟨u₁, v₁, z₁⟩ ⟨u₂, v₂, z₂⟩ hEq
      refine Prod.ext (funext fun r => ?_) (Prod.ext (funext fun r => ?_) (funext fun p => ?_))
      · dsimp only; rw [← hmk_A u₁ v₁ z₁ r, ← hmk_A u₂ v₂ z₂ r]; exact congrFun hEq (pA r)
      · dsimp only; rw [← hmk_B u₁ v₁ z₁ r, ← hmk_B u₂ v₂ z₂ r]; exact congrFun hEq (pB r)
      · dsimp only; rw [← hmk_W u₁ v₁ z₁ p, ← hmk_W u₂ v₂ z₂ p]; exact congrFun hEq p.1
    · intro X
      refine ⟨(fun r => X (pA r), fun r => X (pB r), fun p => X p.1), funext fun p => ?_⟩
      by_cases hU : p ∈ U
      · obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hU; exact hmk_A _ _ _ r
      · by_cases hV : p ∈ V
        · obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hV; exact hmk_B _ _ _ r
        · exact hmk_W _ _ _ ⟨p, Finset.mem_compl.mpr (by simp [hU, hV])⟩
  -- For each frozen `z : W → Bool`, `R_z` is a combinatorial rectangle in
  -- `(Fin k → Bool) × (Fin k → Bool)`, and
  -- `ψ(mkMat u v z) = ± α(u) β(v) ∏_r K2(s_r(z), u_r, v_r)`.
  let rowSumFrozen (z : W → Bool) (r : Fin k) : Fin 3 :=
    ⟨(Finset.univ.filter fun j : Fin n =>
        j ≠ cA (eI r).1 ∧ j ≠ cB (eI r).1 ∧
        mkMat (fun _ => false) (fun _ => false) z ((eI r).1, j) = true).card % 3,
      Nat.mod_lt _ (by omega)⟩
  have hslice_bound : ∀ z : W → Bool,
      |∑ u : Fin k → Bool, ∑ v : Fin k → Bool,
          if mkMat u v z ∈ R then psi (mkMat u v z) else 0| ≤
        (∏ r : Fin k, lam (rowSumFrozen z r)) * (2 : ℝ) ^ k := by
    intro z
    let RA (u : Fin k → Bool) : Prop := ∃ v, mkMat u v z ∈ R
    let RB (v : Fin k → Bool) : Prop := ∃ u, mkMat u v z ∈ R
    have hrect_z : ∀ u v, mkMat u v z ∈ R ↔ RA u ∧ RB v := by
      intro u v
      refine ⟨fun h => ⟨⟨v, h⟩, ⟨u, h⟩⟩, ?_⟩
      rintro ⟨⟨v', hv'⟩, ⟨u', hu'⟩⟩
      have hEq : A.piecewise (mkMat u v' z) (mkMat u' v z) = mkMat u v z := by
        funext p
        by_cases hU : p ∈ U
        · obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hU
          rw [Finset.piecewise_eq_of_mem _ _ _ (hpA_A r)]
          exact (hmk_A _ _ _ r).trans (hmk_A _ _ _ r).symm
        · by_cases hV : p ∈ V
          · obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hV
            rw [Finset.piecewise_eq_of_notMem _ _ _ (hpB_notA r)]
            exact (hmk_B _ _ _ r).trans (hmk_B _ _ _ r).symm
          · have hpW : p ∈ W := Finset.mem_compl.mpr (by simp [hU, hV])
            by_cases hpA : p ∈ A
            · rw [Finset.piecewise_eq_of_mem _ _ _ hpA]
              exact (hmk_W _ _ _ ⟨p, hpW⟩).trans (hmk_W _ _ _ ⟨p, hpW⟩).symm
            · rw [Finset.piecewise_eq_of_notMem _ _ _ hpA]
              exact (hmk_W _ _ _ ⟨p, hpW⟩).trans (hmk_W _ _ _ ⟨p, hpW⟩).symm
      rw [← hEq]
      exact hmix _ hv' _ hu'
    let cL (u : Fin k → Bool) : ℝ :=
      ∏ j ∈ L, if gMod3 (fun i => mkMat u (fun _ => false) z (i, j)) then (-1 : ℝ) else 1
    let cR (v : Fin k → Bool) : ℝ :=
      ∏ j ∈ Finset.univ \ L,
        if gMod3 (fun i => mkMat (fun _ => false) v z (i, j)) then (-1 : ℝ) else 1
    have hC_factor : ∀ u v,
        (if sauerhoffC (mkMat u v z) then (-1 : ℝ) else 1) = cL u * cR v := by
      intro u v
      have hprod_all : (if sauerhoffC (mkMat u v z) then (-1 : ℝ) else 1) =
          ∏ j : Fin n, if gMod3 (fun i => mkMat u v z (i, j)) then (-1 : ℝ) else 1 := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        simp only [sauerhoffC_eq, sauerhoffR_eq]
        by_cases hodd : Odd (Finset.univ.filter fun j : Fin n =>
            gMod3 (fun i => mkMat u v z (i, j)) = true).card
        · simp [hodd, hodd.neg_one_pow]
        · have hev := Nat.not_odd_iff_even.mp hodd
          simp [hodd, hev.neg_one_pow]
      rw [hprod_all, ← Finset.union_sdiff_of_subset (Finset.subset_univ L),
        Finset.prod_union (Finset.disjoint_sdiff (s := L) (t := Finset.univ))]
      congr 1
      · refine Finset.prod_congr rfl fun j hjL => ?_
        have hcol : (fun i => mkMat u v z (i, j)) = fun i => mkMat u (fun _ => false) z (i, j) := by
          funext i
          have hnotV : (i, j) ∉ V := fun hV => by
            obtain ⟨r, -, hEq⟩ := Finset.mem_image.mp hV
            have hj_eq : cB (eI r).1 = j := (Prod.mk.inj hEq).2
            exact (hsplit _ (eI r).2).2.1 (hj_eq ▸ hjL)
          by_cases hU : (i, j) ∈ U
          · obtain ⟨r, -, hEq⟩ := Finset.mem_image.mp hU
            rw [← hEq]
            exact (hmk_A u v z r).trans (hmk_A u (fun _ => false) z r).symm
          · have hpW : (i, j) ∈ W := Finset.mem_compl.mpr (by simp [hU, hnotV])
            exact (hmk_W u v z ⟨(i, j), hpW⟩).trans
              (hmk_W u (fun _ => false) z ⟨(i, j), hpW⟩).symm
        rw [hcol]
      · refine Finset.prod_congr rfl fun j hjR => ?_
        have hj_notL : j ∉ L := (Finset.mem_sdiff.mp hjR).2
        have hcol : (fun i => mkMat u v z (i, j)) = fun i => mkMat (fun _ => false) v z (i, j) := by
          funext i
          have hnotU : (i, j) ∉ U := fun hU => by
            obtain ⟨r, -, hEq⟩ := Finset.mem_image.mp hU
            have hj_eq : cA (eI r).1 = j := (Prod.mk.inj hEq).2
            exact hj_notL (hj_eq ▸ (hsplit _ (eI r).2).1)
          by_cases hV : (i, j) ∈ V
          · obtain ⟨r, -, hEq⟩ := Finset.mem_image.mp hV
            rw [← hEq]
            exact (hmk_B u v z r).trans (hmk_B (fun _ => false) v z r).symm
          · have hpW : (i, j) ∈ W := Finset.mem_compl.mpr (by simp [hnotU, hV])
            exact (hmk_W u v z ⟨(i, j), hpW⟩).trans
              (hmk_W (fun _ => false) v z ⟨(i, j), hpW⟩).symm
        rw [hcol]
    let r₀ : ℝ :=
      ∏ i ∈ Finset.univ \ I',
        if gMod3 (fun j => mkMat (fun _ => false) (fun _ => false) z (i, j)) then (-1 : ℝ) else 1
    have hR_factor : ∀ u v,
        (if sauerhoffR (mkMat u v z) then (-1 : ℝ) else 1) =
          r₀ * ∏ r : Fin k, K2 (rowSumFrozen z r) (u r) (v r) := by
      intro u v
      have hprod_all : (if sauerhoffR (mkMat u v z) then (-1 : ℝ) else 1) =
          ∏ i : Fin n, if gMod3 (fun j => mkMat u v z (i, j)) then (-1 : ℝ) else 1 := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        simp only [sauerhoffR_eq]
        by_cases hodd : Odd (Finset.univ.filter fun i : Fin n =>
            gMod3 (fun j => mkMat u v z (i, j)) = true).card
        · simp [hodd, hodd.neg_one_pow]
        · have hev := Nat.not_odd_iff_even.mp hodd
          simp [hodd, hev.neg_one_pow]
      rw [hprod_all, ← Finset.union_sdiff_of_subset (Finset.subset_univ I'),
        Finset.prod_union (Finset.disjoint_sdiff (s := I') (t := Finset.univ)), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hi_notI : i ∉ I' := (Finset.mem_sdiff.mp hi).2
        have hrow : (fun j => mkMat u v z (i, j)) =
            fun j => mkMat (fun _ => false) (fun _ => false) z (i, j) := by
          funext j
          have hnotU : (i, j) ∉ U := fun hU => by
            obtain ⟨r, -, hEq⟩ := Finset.mem_image.mp hU
            exact hi_notI ((Prod.mk.inj hEq).1 ▸ (eI r).2)
          have hnotV : (i, j) ∉ V := fun hV => by
            obtain ⟨r, -, hEq⟩ := Finset.mem_image.mp hV
            exact hi_notI ((Prod.mk.inj hEq).1 ▸ (eI r).2)
          have hpW : (i, j) ∈ W := Finset.mem_compl.mpr (by simp [hnotU, hnotV])
          exact (hmk_W u v z ⟨(i, j), hpW⟩).trans
            (hmk_W (fun _ => false) (fun _ => false) z ⟨(i, j), hpW⟩).symm
        rw [hrow]
      · rw [← Finset.prod_coe_sort I', ← Equiv.prod_comp eI]
        refine Finset.prod_congr rfl fun r _ => ?_
        set i := (eI r).1
        have hne_AB : cA i ≠ cB i := fun hEq =>
          (hsplit i (eI r).2).2.1 (hEq ▸ (hsplit i (eI r).2).1)
        have hrow_card : (Finset.univ.filter fun j : Fin n => mkMat u v z (i, j) = true).card =
            (if u r then 1 else 0) + (if v r then 1 else 0) +
              (Finset.univ.filter fun j : Fin n =>
                j ≠ cA i ∧ j ≠ cB i ∧
                mkMat (fun _ => false) (fun _ => false) z (i, j) = true).card := by
          simp_rw [Finset.card_filter]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (cA i)),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_AB.symm, Finset.mem_univ (cB i)⟩)]
          have h1 : mkMat u v z (i, cA i) = u r := hmk_A u v z r
          have h2 : mkMat u v z (i, cB i) = v r := hmk_B u v z r
          rw [h1, h2]
          have hrest : (∑ j ∈ (Finset.univ.erase (cA i)).erase (cB i),
                if mkMat u v z (i, j) = true then 1 else 0) =
              ∑ j : Fin n, if j ≠ cA i ∧ j ≠ cB i ∧
                mkMat (fun _ => false) (fun _ => false) z (i, j) = true then 1 else 0 := by
            have hfeq : (Finset.univ.erase (cA i)).erase (cB i) =
                Finset.univ.filter fun j : Fin n => j ≠ cA i ∧ j ≠ cB i := by
              ext j
              simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
              tauto
            rw [hfeq, Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : j ≠ cA i ∧ j ≠ cB i
            · have hnotU : (i, j) ∉ U := fun hU => by
                obtain ⟨r', -, hEq⟩ := Finset.mem_image.mp hU
                have hr' : r' = r := eI.injective (Subtype.ext (Prod.mk.inj hEq).1)
                subst hr'; exact hj.1 (Prod.mk.inj hEq).2.symm
              have hnotV : (i, j) ∉ V := fun hV => by
                obtain ⟨r', -, hEq⟩ := Finset.mem_image.mp hV
                have hr' : r' = r := eI.injective (Subtype.ext (Prod.mk.inj hEq).1)
                subst hr'; exact hj.2 (Prod.mk.inj hEq).2.symm
              have hpW : (i, j) ∈ W := Finset.mem_compl.mpr (by simp [hnotU, hnotV])
              have hmk_eq : mkMat u v z (i, j) =
                  mkMat (fun _ => false) (fun _ => false) z (i, j) :=
                (hmk_W u v z ⟨(i, j), hpW⟩).trans
                  (hmk_W (fun _ => false) (fun _ => false) z ⟨(i, j), hpW⟩).symm
              rw [ite_eq_left hj, hmk_eq]
              simp only [hj.1, hj.2, ne_eq, not_false_eq_true, true_and]
            · rw [ite_eq_right hj]
              have hneg : ¬ (j ≠ cA i ∧ j ≠ cB i ∧
                  mkMat (fun _ => false) (fun _ => false) z (i, j) = true) :=
                fun h => hj ⟨h.1, h.2.1⟩
              rw [ite_eq_right hneg]
          rw [hrest]; omega
        simp only [gMod3_eq, K2, rowSumFrozen, decide_eq_true_eq]
        have hmod : (Finset.univ.filter fun j : Fin n => mkMat u v z (i, j) = true).card % 3 =
            ((if u r then 1 else 0) + (if v r then 1 else 0) +
              (Finset.univ.filter fun j : Fin n =>
                j ≠ cA i ∧ j ≠ cB i ∧
                mkMat (fun _ => false) (fun _ => false) z (i, j) = true).card % 3) % 3 := by
          rw [hrow_card]; omega
        rw [hmod]
    have hpsi_eq : ∀ u v,
        psi (mkMat u v z) = r₀ * cL u * cR v * ∏ r : Fin k, K2 (rowSumFrozen z r) (u r) (v r) := by
      intro u v
      have h1 : psi (mkMat u v z) =
          (if sauerhoffR (mkMat u v z) then (-1 : ℝ) else 1) *
          (if sauerhoffC (mkMat u v z) then (-1 : ℝ) else 1) := by
        simp only [psi]
        cases hR : sauerhoffR (mkMat u v z) <;> cases hC : sauerhoffC (mkMat u v z) <;> norm_num
      rw [h1, hR_factor u v, hC_factor u v]; ring
    have hr0_abs : |r₀| = 1 := by
      have h : r₀ = 1 ∨ r₀ = -1 := by
        have hpm : ∀ (S : Finset (Fin n)) (P : Fin n → Bool),
            (∏ i ∈ S, if P i then (-1 : ℝ) else 1) = 1 ∨
            (∏ i ∈ S, if P i then (-1 : ℝ) else 1) = -1 := by
          intro S P; induction S using Finset.induction with
          | empty => left; simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            rcases ih with h | h <;> rw [h] <;> cases P a <;> simp
        exact hpm _ _
      rcases h with h | h <;> simp [h]
    let f (u : Fin k → Bool) : ℝ := if RA u then cL u else 0
    let g (v : Fin k → Bool) : ℝ := if RB v then cR v else 0
    have hpm_le : ∀ (S : Finset (Fin n)) (P : Fin n → Bool),
        |∏ i ∈ S, if P i then (-1 : ℝ) else 1| ≤ 1 := fun S P => by
      rw [Finset.abs_prod]
      have h1 : (∏ i ∈ S, |if P i then (-1 : ℝ) else 1|) = ∏ _i ∈ S, (1 : ℝ) :=
        Finset.prod_congr rfl fun i _ => by cases P i <;> simp
      rw [h1, Finset.prod_const_one]
    have hf_le : ∀ u, |f u| ≤ 1 := fun u => by
      simp only [f]; split_ifs
      · exact hpm_le _ _
      · norm_num
    have hg_le : ∀ v, |g v| ≤ 1 := fun v => by
      simp only [g]; split_ifs
      · exact hpm_le _ _
      · norm_num
    have hsum_eq : (∑ u : Fin k → Bool, ∑ v : Fin k → Bool,
          if mkMat u v z ∈ R then psi (mkMat u v z) else 0) =
        r₀ * ∑ u : Fin k → Bool, ∑ v : Fin k → Bool,
          f u * g v * ∏ r : Fin k, K2 (rowSumFrozen z r) (u r) (v r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hA : RA u <;> by_cases hB : RB v
      · have hmem : mkMat u v z ∈ R := (hrect_z u v).mpr ⟨hA, hB⟩
        rw [ite_eq_left hmem, hpsi_eq u v]
        simp only [f, g, ite_eq_left hA, ite_eq_left hB]; ring
      · have hnot : mkMat u v z ∉ R := fun h => hB ((hrect_z u v).mp h).2
        simp [hnot, hA, hB, f, g]
      · have hnot : mkMat u v z ∉ R := fun h => hA ((hrect_z u v).mp h).1
        simp [hnot, hA, hB, f, g]
      · have hnot : mkMat u v z ∉ R := fun h => hA ((hrect_z u v).mp h).1
        simp [hnot, hA, hB, f, g]
    rw [hsum_eq, abs_mul, hr0_abs, one_mul]
    exact abs_bilinear_tensor_k2_le (rowSumFrozen z) f g hf_le hg_le
  -- Average `hslice_bound` over `z : W → Bool`.
  have hsum_all : (∑ X ∈ Finset.univ.filter (fun X => X ∈ R), psi X) =
      ∑ z : W → Bool, ∑ u : Fin k → Bool, ∑ v : Fin k → Bool,
        if mkMat u v z ∈ R then psi (mkMat u v z) else 0 := by
    rw [Finset.sum_filter]
    let eProd : ((Fin k → Bool) × (Fin k → Bool) × (W → Bool)) ≃ (Fin n × Fin n → Bool) :=
      Equiv.ofBijective _ hmk_bij
    rw [← Equiv.sum_comp eProd, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    simp only [eProd, Equiv.ofBijective_apply]
  have habs_le : |∑ X ∈ Finset.univ.filter (fun X => X ∈ R), psi X| ≤
      (∑ z : W → Bool, ∏ r : Fin k, lam (rowSumFrozen z r)) * (2 : ℝ) ^ k := by
    rw [hsum_all, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => hslice_bound z)
  -- Split `W` into the `k` frozen row slices `W_r` (each of size `n - 2 ≥ 2`) and the remaining
  -- `W_rem` cells (`#W_rem = n² - k * n`).
  let Wrow (r : Fin k) : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n =>
      p.1 = (eI r).1 ∧ p.2 ≠ cA (eI r).1 ∧ p.2 ≠ cB (eI r).1
  have hWrow_card : ∀ r : Fin k, (Wrow r).card = n - 2 := by
    intro r
    have hne : cA (eI r).1 ≠ cB (eI r).1 := fun h =>
      (hsplit _ (eI r).2).2.1 (h ▸ (hsplit _ (eI r).2).1)
    have hbij : (Wrow r).card = ((Finset.univ.erase (cA (eI r).1)).erase (cB (eI r).1)).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        obtain ⟨_, h1, h2⟩ := (Finset.mem_filter.mp hp).2
        exact Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩
      · intro p₁ h1 p₂ h2 hEq
        exact Prod.ext ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm) hEq
      · intro j hj
        obtain ⟨h2, hj'⟩ := Finset.mem_erase.mp hj
        obtain ⟨h1, _⟩ := Finset.mem_erase.mp hj'
        exact ⟨((eI r).1, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, h1, h2⟩, rfl⟩
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  let Wrows : Finset (Fin n × Fin n) := Finset.univ.biUnion Wrow
  have hWrows_sub : Wrows ⊆ W := by
    intro p hp
    obtain ⟨r, -, hpr⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hrow, h1, h2⟩ := (Finset.mem_filter.mp hpr).2
    rw [Finset.mem_compl, Finset.mem_union]; push Not
    refine ⟨fun hU => ?_, fun hV => ?_⟩
    · obtain ⟨r', -, hEq⟩ := Finset.mem_image.mp hU
      have hr' : r' = r := eI.injective (Subtype.ext ((Prod.mk.inj hEq).1.trans hrow))
      subst hr'; exact h1 (Prod.mk.inj hEq).2.symm
    · obtain ⟨r', -, hEq⟩ := Finset.mem_image.mp hV
      have hr' : r' = r := eI.injective (Subtype.ext ((Prod.mk.inj hEq).1.trans hrow))
      subst hr'; exact h2 (Prod.mk.inj hEq).2.symm
  let Wrem : Finset (Fin n × Fin n) := W \ Wrows
  have hW_card : W.card = n * n - 2 * k := by
    have hUV : (U ∪ V).card = 2 * k := by
      rw [Finset.card_union_of_disjoint hUV_disj, Finset.card_image_of_injective _ hpA_inj,
        Finset.card_image_of_injective _ hpB_inj, Finset.card_univ, Fintype.card_fin]
      omega
    rw [Finset.card_compl, hUV, Fintype.card_prod, Fintype.card_fin]
  have hWrows_card : Wrows.card = k * (n - 2) := by
    rw [Finset.card_biUnion]
    · simp only [hWrow_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro r₁ _ r₂ _ hne
      change Disjoint (Wrow r₁) (Wrow r₂)
      rw [Finset.disjoint_left]
      intro p h1 h2
      have := (Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1
      exact hne (eI.injective (Subtype.ext this))
  have hWrem_card : Wrem.card = W.card - k * (n - 2) := by
    rw [Finset.card_sdiff_of_subset hWrows_sub, hWrows_card]
  have hkn_le : 2 * k + k * (n - 2) = k * n := by
    have : 2 + (n - 2) = n := by omega
    calc 2 * k + k * (n - 2) = k * (2 + (n - 2)) := by ring
      _ = k * n := by rw [this]
  have hk_le_n : k ≤ n := (Finset.card_le_univ I').trans (by simp)
  have h2k_le : 2 * k ≤ n * n := by nlinarith
  have hWrem_eq : Wrem.card + k * (n - 2) + 2 * k = n * n := by
    have hle : k * (n - 2) ≤ W.card := hWrows_card ▸ Finset.card_le_card hWrows_sub
    omega
  -- Equivalence `W ≃ (Σ r : Fin k, Fin (n - 2)) ⊕ Wrem` so the sum over `z : W → Bool` factors!
  let eRow (r : Fin k) : Wrow r ≃ Fin (n - 2) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, hWrow_card r])
  let hW_equiv : (W → Bool) ≃ ((r : Fin k) → (Fin (n - 2) → Bool)) × (Wrem → Bool) :=
    { toFun := fun z =>
        (fun r a => z ⟨((eRow r).symm a).1, hWrows_sub (Finset.mem_biUnion.mpr
          ⟨r, Finset.mem_univ r, ((eRow r).symm a).2⟩)⟩,
         fun p => z ⟨p.1, (Finset.mem_sdiff.mp p.2).1⟩)
      invFun := fun ⟨f, g⟩ p =>
        if h : p.1 ∈ Wrows then
          let r := (Finset.mem_biUnion.mp h).choose
          have hr : p.1 ∈ Wrow r := (Finset.mem_biUnion.mp h).choose_spec.2
          f r (eRow r ⟨p.1, hr⟩)
        else
          g ⟨p.1, Finset.mem_sdiff.mpr ⟨p.2, h⟩⟩
      left_inv := fun z => by
        funext p
        by_cases h : p.1 ∈ Wrows
        · simp only [dite_eq_left h, Equiv.symm_apply_apply]
        · simp [h]
      right_inv := fun ⟨f, g⟩ => by
        refine Prod.ext (funext fun r => funext fun a => ?_) (funext fun p => ?_)
        · have hmem : ((eRow r).symm a).1 ∈ Wrows :=
            Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, ((eRow r).symm a).2⟩
          simp only [dite_eq_left hmem]
          let r' := (Finset.mem_biUnion.mp hmem).choose
          have hr' : ((eRow r).symm a).1 ∈ Wrow r' := (Finset.mem_biUnion.mp hmem).choose_spec.2
          have hrr : r = r' := (eI.injective (Subtype.ext
            ((Finset.mem_filter.mp hr').2.1.symm.trans
              (Finset.mem_filter.mp ((eRow r).symm a).2).2.1))).symm
          have h_eq : ∀ (r₁ : Fin k) (hr₁ : ((eRow r).symm a).1 ∈ Wrow r₁),
              r = r₁ → f r₁ (eRow r₁ ⟨((eRow r).symm a).1, hr₁⟩) = f r a := by
            rintro r₁ hr₁ rfl
            exact congrArg (f r) ((eRow r).apply_symm_apply a)
          exact h_eq r' hr' hrr
        · have hnot : p.1 ∉ Wrows := (Finset.mem_sdiff.mp p.2).2
          simp [hnot] }
  have hsum_z_le : (∑ z : W → Bool, ∏ r : Fin k, lam (rowSumFrozen z r)) ≤
      (2 : ℝ) ^ Wrem.card * ((9 / 5 : ℝ) * (2 : ℝ) ^ (n - 2)) ^ k := by
    rw [← Equiv.sum_comp hW_equiv.symm, Fintype.sum_prod_type_right]
    have hrow_eq : ∀ (f : (r : Fin k) → (Fin (n - 2) → Bool)) (g : Wrem → Bool) (r : Fin k),
        rowSumFrozen (hW_equiv.symm (f, g)) r =
          ⟨(Finset.univ.filter fun a : Fin (n - 2) => f r a = true).card % 3,
            Nat.mod_lt _ (by omega)⟩ := by
      intro f g r
      apply Fin.ext
      dsimp only [rowSumFrozen]
      congr 1
      refine Finset.card_bij
        (fun j hj => eRow r ⟨((eI r).1, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl,
          (Finset.mem_filter.mp hj).2.1, (Finset.mem_filter.mp hj).2.2.1⟩⟩) ?_ ?_ ?_
      · intro j hj
        obtain ⟨h1, h2, htrue⟩ := (Finset.mem_filter.mp hj).2
        have hp_row : ((eI r).1, j) ∈ Wrow r :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, h1, h2⟩
        have hp_W : ((eI r).1, j) ∈ W :=
          hWrows_sub (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hp_row⟩)
        have hW_eq := hmk_W (fun _ => false) (fun _ => false) (hW_equiv.symm (f, g)) ⟨_, hp_W⟩
        dsimp only at hW_eq
        rw [hW_eq] at htrue
        have hmem : ((eI r).1, j) ∈ Wrows :=
          Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hp_row⟩
        simp only [hW_equiv, Equiv.coe_fn_symm_mk, dite_eq_left hmem] at htrue
        have hrr : (Finset.mem_biUnion.mp hmem).choose = r := eI.injective (Subtype.ext
          ((Finset.mem_filter.mp (Finset.mem_biUnion.mp hmem).choose_spec.2).2.1.symm))
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h_eq : ∀ (r₁ : Fin k) (hr₁ : ((eI r).1, j) ∈ Wrow r₁),
            r₁ = r → f r₁ (eRow r₁ ⟨((eI r).1, j), hr₁⟩) =
              f r (eRow r ⟨((eI r).1, j), hp_row⟩) := by
          rintro r₁ hr₁ rfl; rfl
        rw [← h_eq _ _ hrr]; exact htrue
      · intro j₁ _ j₂ _ hEq
        exact congrArg (fun x => (x : Wrow r).1.2) ((eRow r).injective hEq)
      · intro a ha
        have hfa : f r a = true := (Finset.mem_filter.mp ha).2
        let p := (eRow r).symm a
        obtain ⟨hp_r, hp1, hp2⟩ := (Finset.mem_filter.mp p.2).2
        refine ⟨p.1.2, ?_, ?_⟩
        · have hp_eq : ((eI r).1, p.1.2) = p.1 := Prod.ext hp_r.symm rfl
          have hp_W : ((eI r).1, p.1.2) ∈ W := hWrows_sub (Finset.mem_biUnion.mpr
            ⟨r, Finset.mem_univ r, hp_eq ▸ p.2⟩)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1, hp2, ?_⟩
          have hW_eq := hmk_W (fun _ => false) (fun _ => false) (hW_equiv.symm (f, g)) ⟨_, hp_W⟩
          dsimp only at hW_eq
          rw [hW_eq]
          have hmem : ((eI r).1, p.1.2) ∈ Wrows :=
            Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hp_eq ▸ p.2⟩
          simp only [hW_equiv, Equiv.coe_fn_symm_mk, dite_eq_left hmem]
          have hrr : r = (Finset.mem_biUnion.mp hmem).choose := (eI.injective (Subtype.ext
            ((Finset.mem_filter.mp (Finset.mem_biUnion.mp hmem).choose_spec.2).2.1.symm))).symm
          have h_eq : ∀ (r₁ : Fin k) (hr₁ : ((eI r).1, p.1.2) ∈ Wrow r₁),
              r = r₁ → f r₁ (eRow r₁ ⟨((eI r).1, p.1.2), hr₁⟩) = f r a := by
            rintro r₁ hr₁ rfl
            have hsub' : (⟨((eI r).1, p.1.2), hr₁⟩ : Wrow r) = p := Subtype.ext hp_eq
            rw [hsub']; exact congrArg (f r) ((eRow r).apply_symm_apply a)
          rw [h_eq _ _ hrr]; exact hfa
        · have hp_eq : ((eI r).1, p.1.2) = p.1 := Prod.ext hp_r.symm rfl
          have hsub : (⟨((eI r).1, p.1.2), hp_eq ▸ p.2⟩ : Wrow r) = p := Subtype.ext hp_eq
          rw [hsub]; exact (eRow r).apply_symm_apply a
    calc ∑ g : Wrem → Bool, ∑ f : (r : Fin k) → (Fin (n - 2) → Bool),
            ∏ r : Fin k, lam (rowSumFrozen (hW_equiv.symm (f, g)) r)
        = ∑ _g : Wrem → Bool, ∑ f : (r : Fin k) → (Fin (n - 2) → Bool),
            ∏ r : Fin k, lam ⟨(Finset.univ.filter fun a : Fin (n - 2) => f r a = true).card % 3,
              Nat.mod_lt _ (by omega)⟩ :=
          Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun f _ =>
            Finset.prod_congr rfl fun r _ => by rw [hrow_eq f g r]
      _ = (2 : ℝ) ^ Wrem.card *
            (∑ w : Fin (n - 2) → Bool,
              lam ⟨(Finset.univ.filter fun a : Fin (n - 2) => w a = true).card % 3,
                Nat.mod_lt _ (by omega)⟩) ^ k := by
          have hps : (∑ f : (r : Fin k) → (Fin (n - 2) → Bool),
                ∏ r : Fin k, lam ⟨(Finset.univ.filter fun a : Fin (n - 2) => f r a = true).card % 3,
                  Nat.mod_lt _ (by omega)⟩) =
              ∏ _r : Fin k, ∑ w : Fin (n - 2) → Bool,
                lam ⟨(Finset.univ.filter fun a : Fin (n - 2) => w a = true).card % 3,
                  Nat.mod_lt _ (by omega)⟩ :=
            (Fintype.prod_sum (fun (_ : Fin k) (w : Fin (n - 2) → Bool) =>
              lam ⟨(Finset.univ.filter fun a : Fin (n - 2) => w a = true).card % 3,
                Nat.mod_lt _ (by omega)⟩)).symm
          rw [hps, Finset.prod_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
            Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (2 : ℝ) ^ Wrem.card * ((9 / 5 : ℝ) * (2 : ℝ) ^ (n - 2)) ^ k := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => lam_nonneg _)
            (sum_lam_mod3_le (by omega)) k
  calc |∑ X ∈ Finset.univ.filter (fun X => X ∈ R), psi X|
      ≤ (∑ z : W → Bool, ∏ r : Fin k, lam (rowSumFrozen z r)) * (2 : ℝ) ^ k := habs_le
    _ ≤ ((2 : ℝ) ^ Wrem.card * ((9 / 5 : ℝ) * (2 : ℝ) ^ (n - 2)) ^ k) * (2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hsum_z_le (by positivity)
    _ = (2 : ℝ) ^ (Wrem.card + k * (n - 2) + 2 * k) * (9 / 10 : ℝ) ^ k := by
        rw [mul_pow, ← pow_mul, pow_add, pow_add, show (9 / 5 : ℝ) = 2 * (9 / 10 : ℝ) by norm_num,
          mul_pow, show (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k by
            rw [← pow_add, two_mul]]
        ring
    _ = (2 : ℝ) ^ (n * n) * (9 / 10 : ℝ) ^ k := by rw [hWrem_eq]

/-- Every balanced rectangle `R` over `Fin n × Fin n → Bool` (`n ≥ 6`) has discrepancy at most
`2^{n²} * (9 / 10)^(n / 24)`. -/
private theorem abs_sum_psi_balancedRectangle_le {n : ℕ} (hn : 6 ≤ n)
    {R : Set (Fin n × Fin n → Bool)} [DecidablePred (· ∈ R)] (hR : IsBalancedRectangle R) :
    |∑ X ∈ Finset.univ.filter (fun X => X ∈ R), psi X| ≤
      (2 : ℝ) ^ (n * n) * (9 / 10 : ℝ) ^ (n / 24) := by
  classical
  obtain ⟨A, hAbal, Aset, Bset, hReq⟩ := hR
  have hmix : ∀ x ∈ R, ∀ y ∈ R, A.piecewise x y ∈ R := by
    intro x hx y hy
    rw [hReq] at hx hy ⊢
    refine ⟨?_, ?_⟩
    · convert hx.1 using 1; funext ⟨p, hp⟩; simp [Finset.piecewise_eq_of_mem _ _ _ hp]
    · convert hy.2 using 1; funext ⟨p, hp⟩
      have hnp : p ∉ A := hp; simp [Finset.piecewise_eq_of_notMem _ _ _ hnp]
  rcases exists_split_rows_or_cols hn A hAbal with
    ⟨I', L, cA, cB, hI', hsp⟩ | ⟨I', L, cA, cB, hI', hsp⟩
  · have h1 := abs_sum_psi_le_of_row_split (by omega) hmix hsp
    have hpow : (9 / 10 : ℝ) ^ I'.card ≤ (9 / 10 : ℝ) ^ (n / 24) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact h1.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  · -- Transpose `X ↦ Xᵀ` reduces column splits to row splits since `psi (Xᵀ) = psi X`.
    let tr : (Fin n × Fin n → Bool) ≃ (Fin n × Fin n → Bool) :=
      { toFun := fun X p => X (p.2, p.1)
        invFun := fun X p => X (p.2, p.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let At : Finset (Fin n × Fin n) := A.image Prod.swap
    let Rt : Set (Fin n × Fin n → Bool) := tr '' R
    have hmix_t : ∀ x ∈ Rt, ∀ y ∈ Rt, At.piecewise x y ∈ Rt := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      refine ⟨A.piecewise x y, hmix x hx y hy, funext fun ⟨i, j⟩ => ?_⟩
      by_cases h : (j, i) ∈ A
      · have ht : (i, j) ∈ At := Finset.mem_image.mpr ⟨(j, i), h, rfl⟩
        simp [tr, Finset.piecewise_eq_of_mem _ _ _ h, Finset.piecewise_eq_of_mem _ _ _ ht]
      · have ht : (i, j) ∉ At := fun hmem => by
          obtain ⟨⟨a, b⟩, hab, hEq⟩ := Finset.mem_image.mp hmem
          rcases Prod.mk.inj hEq with ⟨hbi, haj⟩
          dsimp only at hbi haj
          rw [hbi, haj] at hab; exact h hab
        simp [tr, Finset.piecewise_eq_of_notMem _ _ _ h, Finset.piecewise_eq_of_notMem _ _ _ ht]
    have hsp_t : ∀ i ∈ I', cA i ∈ L ∧ cB i ∉ L ∧ (i, cA i) ∈ At ∧ (i, cB i) ∉ At := by
      intro i hi
      obtain ⟨h1, h2, h3, h4⟩ := hsp i hi
      refine ⟨h1, h2, Finset.mem_image.mpr ⟨(cA i, i), h3, rfl⟩, fun hmem => ?_⟩
      obtain ⟨⟨a, b⟩, hab, hEq⟩ := Finset.mem_image.mp hmem
      rcases Prod.mk.inj hEq with ⟨hbi, hac⟩
      dsimp only at hbi hac
      rw [hbi, hac] at hab; exact h4 hab
    have hsum_eq : ∑ X ∈ Finset.univ.filter (fun X => X ∈ R), psi X =
        ∑ Y ∈ Finset.univ.filter (fun Y => Y ∈ Rt), psi Y := by
      refine Finset.sum_bij (fun X _ => tr X) ?_ ?_ ?_ ?_
      · intro X hX
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨X, (Finset.mem_filter.mp hX).2, rfl⟩⟩
      · intro X₁ _ X₂ _ h; exact tr.injective h
      · intro Y hY
        obtain ⟨X, hX, rfl⟩ := (Finset.mem_filter.mp hY).2
        exact ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX⟩, rfl⟩
      · intro X _; exact (psi_transpose X).symm
    rw [hsum_eq]
    have h1 := abs_sum_psi_le_of_row_split (by omega) hmix_t hsp_t
    have hpow : (9 / 10 : ℝ) ^ I'.card ≤ (9 / 10 : ℝ) ^ (n / 24) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact h1.trans (mul_le_mul_of_nonneg_left hpow (by positivity))

/-- Exponential `d-DNNF` size lower bound for Sauerhoff's function `sauerhoffS`: for `n ≥ 600`,
every deterministic decomposable NNF computing `sauerhoffS` has size at least
`(10 / 9) ^ (n / 24) / 12`. -/
theorem detDNNF_size_ge_sauerhoffS {n : ℕ} (hn : 600 ≤ n) {N : Type*} [Fintype N]
    (C : NNF (Fin n × Fin n) N) (hdec : C.IsDecomposable) (hdet : C.IsDeterministic)
    (hfun : ∀ X, C.toFun X = sauerhoffS X) :
    (1 / 12 : ℝ) * (10 / 9 : ℝ) ^ (n / 24) ≤ (C.size : ℝ) := by
  classical
  have h2_vars : 2 ≤ Fintype.card (Fin n × Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith
  obtain ⟨R, hRbal, hRdisj, hRunion⟩ := nnf_exists_disjoint_balanced_partition hdec hdet h2_vars
  -- Step 1: `Set.univ` is a balanced rectangle, giving `|∑ X, psi X| ≤ 2^{n²} (9/10)^{n/24}`.
  obtain ⟨A₀, -, -, hA₀⟩ := exists_isBalanced h2_vars (Finset.empty_subset Finset.univ)
    (by simp) (by simp; omega)
  have huniv_rect : IsBalancedRectangle (Set.univ : Set (Fin n × Fin n → Bool)) :=
    isBalancedRectangle_of_piecewise_mem hA₀ fun _ _ _ _ => Set.mem_univ _
  have htot_psi : |∑ X : Fin n × Fin n → Bool, psi X| ≤
      (2 : ℝ) ^ (n * n) * (9 / 10 : ℝ) ^ (n / 24) := by
    simpa using abs_sum_psi_balancedRectangle_le (by omega) huniv_rect
  -- Step 2: `4 * |S⁻¹(false)| ≥ 2^{n²} + ∑ X, psi X`.
  let S0 := Finset.univ.filter fun X : Fin n × Fin n → Bool => sauerhoffS X = false
  let S1 := Finset.univ.filter fun X : Fin n × Fin n → Bool => sauerhoffS X = true
  let R0 := Finset.univ.filter fun X : Fin n × Fin n → Bool => sauerhoffR X = false
  let C0 := Finset.univ.filter fun X : Fin n × Fin n → Bool => sauerhoffC X = false
  have hR0 : 2 ^ (n * n) ≤ 2 * R0.card := two_mul_card_sauerhoffR_false_ge (by omega)
  have hC0 : 2 ^ (n * n) ≤ 2 * C0.card := by
    have hEq : C0.card = R0.card := by
      refine Finset.card_bij (fun X _ p => X (p.2, p.1)) ?_ ?_ ?_
      · intro X hX; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hX).2⟩
      · intro X₁ _ X₂ _ h; funext ⟨i, j⟩; exact congrFun h (j, i)
      · intro Y hY
        refine ⟨fun p => Y (p.2, p.1), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hY).2⟩
    rw [hEq]; exact hR0
  have hpt : ∀ X : Fin n × Fin n → Bool,
      (if sauerhoffS X = false then (4 : ℝ) else 0) =
        psi X + (if sauerhoffR X = false then 2 else 0) +
          (if sauerhoffC X = false then 2 else 0) - 1 := by
    intro X
    by_cases hR : sauerhoffR X = true <;> by_cases hC : sauerhoffC X = true <;>
      simp [sauerhoffS_eq, psi, hR, hC] <;> norm_num
  have hS0_ge : (2 : ℝ) ^ (n * n) + (∑ X : Fin n × Fin n → Bool, psi X) ≤ 4 * (S0.card : ℝ) := by
    have hsum_pt := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n × Fin n → Bool))) rfl
      fun X _ => hpt X
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Nat.cast_pow, Nat.cast_ofNat] at hsum_pt
    have hS0_s : (∑ X : Fin n × Fin n → Bool, if sauerhoffS X = false then (4 : ℝ) else 0) =
        4 * (S0.card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
    have hR0_s : (∑ X : Fin n × Fin n → Bool, if sauerhoffR X = false then (2 : ℝ) else 0) =
        2 * (R0.card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
    have hC0_s : (∑ X : Fin n × Fin n → Bool, if sauerhoffC X = false then (2 : ℝ) else 0) =
        2 * (C0.card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hS0_s, hR0_s, hC0_s] at hsum_pt
    have hR0_r : (2 : ℝ) ^ (n * n) ≤ 2 * (R0.card : ℝ) := by exact_mod_cast hR0
    have hC0_r : (2 : ℝ) ^ (n * n) ≤ 2 * (C0.card : ℝ) := by exact_mod_cast hC0
    linarith
  -- Step 3: `psi = 1` on `S0`, and `S1` is the disjoint union of `R i` (`i : Fin C.size`).
  have hS0_psi : ∑ X ∈ S0, psi X = (S0.card : ℝ) := by
    calc ∑ X ∈ S0, psi X
        = ∑ _X ∈ S0, (1 : ℝ) := Finset.sum_congr rfl fun X hX => by
          have h := (Finset.mem_filter.mp hX).2
          simp only [sauerhoffS_eq, Bool.or_eq_false_iff] at h
          simp [psi, h.1, h.2]
      _ = (S0.card : ℝ) := by simp
  have hsplit_psi : (∑ X : Fin n × Fin n → Bool, psi X) =
      (S0.card : ℝ) + ∑ X ∈ S1, psi X := by
    rw [← hS0_psi, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun X : Fin n × Fin n → Bool => sauerhoffS X = false)]
    congr 1
    have hEq : Finset.univ.filter
        (fun X : Fin n × Fin n → Bool => ¬ sauerhoffS X = false) = S1 := by
      ext X; cases h : sauerhoffS X <;> simp [S1, h]
    rw [hEq]
  have hS1_sum : ∑ X ∈ S1, psi X =
      ∑ i : Fin C.size, ∑ X ∈ Finset.univ.filter (fun X => X ∈ R i), psi X := by
    have hbi : S1 = Finset.univ.biUnion fun i : Fin C.size =>
        Finset.univ.filter (fun X => X ∈ R i) := by
      ext X
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      have h1 : sauerhoffS X = true ↔ X ∈ C.toFun ⁻¹' {true} := by simp [hfun]
      rw [h1, ← hRunion, Set.mem_iUnion]
    rw [hbi, Finset.sum_biUnion]
    intro i _ j _ hij
    change Disjoint (Finset.univ.filter fun X => X ∈ R i) (Finset.univ.filter fun X => X ∈ R j)
    rw [Finset.disjoint_left]
    intro X h1 h2
    exact Set.disjoint_left.mp (hRdisj i j hij)
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hS1_abs : |∑ X ∈ S1, psi X| ≤
      (C.size : ℝ) * ((2 : ℝ) ^ (n * n) * (9 / 10 : ℝ) ^ (n / 24)) := by
    rw [hS1_sum]
    calc |∑ i : Fin C.size, ∑ X ∈ Finset.univ.filter (fun X => X ∈ R i), psi X|
        ≤ ∑ i : Fin C.size, |∑ X ∈ Finset.univ.filter (fun X => X ∈ R i), psi X| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin C.size, (2 : ℝ) ^ (n * n) * (9 / 10 : ℝ) ^ (n / 24) :=
          Finset.sum_le_sum fun i _ => abs_sum_psi_balancedRectangle_le (by omega) (hRbal i)
      _ = (C.size : ℝ) * ((2 : ℝ) ^ (n * n) * (9 / 10 : ℝ) ^ (n / 24)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Step 4: Combine inequalities!
  have h1 : (2 : ℝ) ^ (n * n) - 3 * ((2 : ℝ) ^ (n * n) * (9 / 10 : ℝ) ^ (n / 24)) ≤
      4 * ((C.size : ℝ) * ((2 : ℝ) ^ (n * n) * (9 / 10 : ℝ) ^ (n / 24))) := by
    have hpsi_upper : ∑ X : Fin n × Fin n → Bool, psi X ≤
        (2 : ℝ) ^ (n * n) * (9 / 10 : ℝ) ^ (n / 24) := (le_abs_self _).trans htot_psi
    have hS1_lower : -((C.size : ℝ) * ((2 : ℝ) ^ (n * n) * (9 / 10 : ℝ) ^ (n / 24))) ≤
        ∑ X ∈ S1, psi X := by linarith [(neg_le_abs _).trans hS1_abs]
    linarith
  have h25 : (9 / 10 : ℝ) ^ (n / 24) ≤ (9 / 10 : ℝ) ^ 25 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h9_25 : (9 / 10 : ℝ) ^ 25 ≤ 1 / 12 := by norm_num
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (n * n) := by positivity
  have h9_pos : (0 : ℝ) < (9 / 10 : ℝ) ^ (n / 24) := by positivity
  have hstep : (1 / 3 : ℝ) * (2 : ℝ) ^ (n * n) ≤
      4 * (C.size : ℝ) * ((2 : ℝ) ^ (n * n) * (9 / 10 : ℝ) ^ (n / 24)) := by
    have : 3 * ((2 : ℝ) ^ (n * n) * (9 / 10 : ℝ) ^ (n / 24)) ≤ (2 / 3 : ℝ) * (2 : ℝ) ^ (n * n) := by
      nlinarith
    linarith
  have hdiv : (1 / 12 : ℝ) ≤ (C.size : ℝ) * (9 / 10 : ℝ) ^ (n / 24) := by nlinarith
  have hinv : (9 / 10 : ℝ) ^ (n / 24) * (10 / 9 : ℝ) ^ (n / 24) = 1 := by
    rw [← mul_pow]; norm_num
  have hpos10 : (0 : ℝ) < (10 / 9 : ℝ) ^ (n / 24) := by positivity
  nlinarith

end DiscrepancyBound

/-! ### Section 4: Lemma 14 — Exponential d-DNNF Lower Bound for `∃ x f_n` of Constant-Width FBDD -/

section Lemma14

/-- **Lemma 14 (Structuredness Cannot Be Dropped)**:
there exist absolute constants `K ≥ 1`, `W ≥ 1`, and `c > 0` such that for every `n : ℕ`, there
exist a finite variable index `m` (`1 ≤ m`) with `m ^ 2 + 1 ≤ K * (n + 1) ^ 2` and a read-once
layered FBDD `B` over `Option (Fin m × Fin m)` (with distinguished variable `x = none`) of
`width ≤ W` and `size ≤ K * (n + 1) ^ 2`, such that every deterministic decomposable NNF (`d-DNNF`)
computing `X ↦ decide (∃ b : Bool, B.eval (Option.elim' b X) = true)` (i.e. `∃ x f_n`) has size at
least `2 ^ (c * n)`. -/
theorem lemma14_layeredFBDD_detDNNF_lowerBound :
    ∃ (K W : ℕ) (c : ℝ), 1 ≤ K ∧ 1 ≤ W ∧ 0 < c ∧
      ∀ n : ℕ, ∃ (m : ℕ) (B : LayeredFBDD (Option (Fin m × Fin m))),
        m * m + 1 ≤ K * (n + 1) ^ 2 ∧
        B.IsReadOnce ∧
        B.width ≤ W ∧
        B.size ≤ K * (n + 1) ^ 2 ∧
        ∀ {N : Type*} [Fintype N] (C : NNF (Fin m × Fin m) N),
          C.IsDecomposable →
          C.IsDeterministic →
          (∀ X : Fin m × Fin m → Bool,
            C.toFun X = decide (∃ b : Bool, B.eval (Option.elim' b X) = true)) →
          (2 : ℝ) ^ (c * (n : ℝ)) ≤ (C.size : ℝ) := by
  let c : ℝ := Real.log (10 / 9) / (24 * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog109 : 0 < Real.log (10 / 9) := Real.log_pos (by norm_num)
  have hc_pos : 0 < c := div_pos hlog109 (mul_pos (by norm_num) hlog2)
  refine ⟨13 * 601 * 601, 12, c, by norm_num, by norm_num, hc_pos, fun n => ?_⟩
  obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, m = n + 600 := ⟨n + 600, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hm600 : 600 ≤ m := by omega
  have hm_sq : m * m ≤ 601 * 601 * (n + 1) ^ 2 := by
    have h1 : m ≤ 601 * (n + 1) := by omega
    calc m * m ≤ (601 * (n + 1)) * (601 * (n + 1)) := Nat.mul_le_mul h1 h1
      _ = 601 * 601 * (n + 1) ^ 2 := by ring
  have h1_le : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
  have hm_bound : m * m + 1 ≤ 13 * 601 * 601 * (n + 1) ^ 2 := by
    calc m * m + 1 ≤ 601 * 601 * (n + 1) ^ 2 + 1 := Nat.add_le_add_right hm_sq 1
      _ ≤ 601 * 601 * (n + 1) ^ 2 + (n + 1) ^ 2 := Nat.add_le_add_left h1_le _
      _ = (601 * 601 + 1) * (n + 1) ^ 2 := by ring
      _ ≤ (13 * 601 * 601) * (n + 1) ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
  have hsize_bound : 1 + 12 * (m * m + 1) ≤ 13 * 601 * 601 * (n + 1) ^ 2 := by
    calc 1 + 12 * (m * m + 1)
        ≤ 1 + 12 * (601 * 601 * (n + 1) ^ 2 + (n + 1) ^ 2) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 12 (Nat.add_le_add hm_sq h1_le)) 1
      _ ≤ (n + 1) ^ 2 + 12 * (601 * 601 * (n + 1) ^ 2 + (n + 1) ^ 2) :=
          Nat.add_le_add_right h1_le _
      _ = (13 + 12 * 601 * 601) * (n + 1) ^ 2 := by ring
      _ ≤ (13 * 601 * 601) * (n + 1) ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
  have hbound : (2 : ℝ) ^ (c * (n : ℝ)) ≤ (1 / 12 : ℝ) * (10 / 9 : ℝ) ^ (m / 24) := by
    have h109_24 : (12 : ℝ) ≤ (10 / 9 : ℝ) ^ 24 := by norm_num
    have hexp_le : (n : ℝ) / 24 + 24 ≤ ((m / 24 : ℕ) : ℝ) := by
      have hnat : n + 24 * 24 ≤ 24 * (m / 24) := by omega
      have hreal : (n : ℝ) + 24 * 24 ≤ 24 * ((m / 24 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have h2_eq : (2 : ℝ) ^ (c * (n : ℝ)) = (10 / 9 : ℝ) ^ ((n : ℝ) / 24) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10 / 9)]
      congr 1
      simp only [c]
      field_simp [hlog2.ne']
    rw [h2_eq]
    have hmono : (10 / 9 : ℝ) ^ ((n : ℝ) / 24 + 24) ≤ (10 / 9 : ℝ) ^ ((m / 24 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast,
      show (24 : ℝ) = ((24 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hmono
    have hpos : (0 : ℝ) ≤ (10 / 9 : ℝ) ^ ((n : ℝ) / 24) := Real.rpow_nonneg (by norm_num) _
    nlinarith
  refine ⟨m, sauerhoffFBDD m hm1, hm_bound, isReadOnce_sauerhoffFBDD m hm1,
    width_sauerhoffFBDD_le m hm1, ?_, ?_⟩
  · rw [size_sauerhoffFBDD m hm1]; exact hsize_bound
  · intro N _ C hdec hdet hfun
    have hfun_S : ∀ X, C.toFun X = sauerhoffS X := by
      intro X
      rw [hfun X, Bool.eq_iff_iff, decide_eq_true_iff]
      simp only [eval_sauerhoffFBDD m hm1]
      exact exists_sauerhoffS'_iff X
    exact hbound.trans (detDNNF_size_ge_sauerhoffS hm600 C hdec hdet hfun_S)

end Lemma14

end Papers.lipics_stacs_2019_18

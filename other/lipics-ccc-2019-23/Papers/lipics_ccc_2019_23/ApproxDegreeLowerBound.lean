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

public import Papers.lipics_ccc_2019_23.CircuitApprox
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1: Refined Approximate-Degree Lower Bound for Majority

Formalizes the remainder of Section 3.1 of Oliveira–Santhanam–Srinivasan (CCC 2019) under standard
Lean axioms (re-exporting Lemma 14, gate/circuit composition, and Corollary 15 from
`CircuitApprox` and `OneSidedApprox`):

## Main results

* `fact18`: any certifying polynomial over $\mathbb{F}_2$ for $\mathrm{Maj}_n$ has total degree
  at least $\lceil n / 2 \rceil$ (Fact 18).
* `theorem19_nie_wang`: Nie–Wang degree-closure density inequality on $\{0, 1\}^n$ (Theorem 19).
* `lemma16`: refined Smolensky lower bound $\Omega(\sqrt{n \log_2(1/\varepsilon)})$ on
  $\min\{\mathrm{pdeg}_{1/10,\varepsilon}(\mathrm{Maj}_n),
  \mathrm{pdeg}_{\varepsilon,1/10}(\mathrm{Maj}_n)\}$ (Lemma 16).
* `theorem12`: every depth-$d$ ($d \ge 2$) $\mathsf{AC}^0[\oplus]$ circuit computing
  $\mathrm{Maj}_n$ has size at least $\exp(\Omega(n^{1/(2d-3)}))$ (Theorem 12).
-/

public section

namespace Papers.lipics_ccc_2019_23

open Finset Real MvPolynomial PaperLib.BooleanCube BooleanCircuit Computability.RazborovYaoKleene
open Cslib (BitString BooleanFunction)
open Cslib.BitString (bitVal weight)

/-! ### Fact 18 and Theorem 19 (Nie–Wang) -/

private lemma weight_not_bitString {n : ℕ} (x : BitString n) :
    weight (fun i ↦ !(x i)) + weight x = n := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i ↦ x i = true)
  rw [card_univ, Fintype.card_fin] at h
  have heq : univ.filter (fun i : Fin n ↦ !(x i) = true) =
      univ.filter (fun i : Fin n ↦ ¬ x i = true) := by
    ext i; simp only [mem_filter, mem_univ, true_and]; cases x i <;> decide
  simpa [weight, heq, add_comm] using h

/-- **Fact 18.** Any certifying polynomial `R` over `𝔽₂` for `Cslib.majority n` has total degree
at least `(n + 1) / 2` (i.e. `⌈n / 2⌉`). -/
theorem fact18 {n : ℕ} {R : MvPolynomial (Fin n) (ZMod 2)}
    (hR : IsCertifyingPoly R (Cslib.majority n)) :
    (n + 1) / 2 ≤ R.totalDegree := by
  rcases hR with ⟨hmlin, hne, b, hb⟩
  have heval_ne : evalBitString R ≠ 0 := fun h0 ↦
    hne (multilinear_eq_zero_of_evalBitString_eq_zero hmlin (congr_fun h0))
  have hlow := evalBitString_mem_lowDegree R le_rfl
  cases b with
  | true =>
    by_contra hlt
    push Not at hlt
    apply heval_ne
    refine eq_zero_of_mem_lowDegree_of_vanish_weight_le hlow fun x hx ↦ ?_
    by_contra hRx
    have hm := Cslib.majority_eq_true_iff.mp (hb x hRx)
    omega
  | false =>
    let g : BitString n → ZMod 2 := fun y ↦ evalBitString R (fun i ↦ xor (y i) true)
    have hg_low : g ∈ Cslib.BitString.lowDegree (ZMod 2) (Fin n) R.totalDegree :=
      comp_xor_mem_lowDegree hlow (fun _ ↦ true)
    have hg_ne : g ≠ 0 := by
      intro hg0; apply heval_ne; ext x
      have hx := congr_fun hg0 (fun i ↦ xor (x i) true)
      simpa [g, Bool.xor_assoc] using hx
    by_contra hlt
    push Not at hlt
    apply hg_ne
    refine eq_zero_of_mem_lowDegree_of_vanish_weight_le hg_low fun y hy ↦ ?_
    by_contra hgy
    have hm : Cslib.majority n (fun i ↦ xor (y i) true) = false := hb _ hgy
    have hlt_w : weight (fun i ↦ xor (y i) true) < (n + 1) / 2 := by
      by_contra hge; push Not at hge
      have ht := Cslib.majority_eq_true_iff.mpr hge
      rw [ht] at hm; exact Bool.false_ne_true hm.symm
    have hnot : (fun i ↦ xor (y i) true) = (fun i ↦ !(y i)) := by ext i; cases y i <;> rfl
    rw [hnot] at hlt_w
    have hw := weight_not_bitString y
    omega

/-- **Theorem 19 (Nie–Wang).** For every `n, D : ℕ` and `E ⊆ {0, 1}^n`,
`#(degreeClosure (ZMod 2) D E) / 2^n ≤ #E / ∑_{j=0}^D C(n, j)`. -/
theorem theorem19_nie_wang {n D : ℕ} (E : Finset (BitString n)) :
    (#(degreeClosure (ZMod 2) D E) : ℝ) / (2 : ℝ) ^ n ≤
      (#E : ℝ) / (∑ j ∈ Finset.range (D + 1), (n.choose j : ℝ)) :=
  card_degreeClosure_div_le (ZMod 2) D E

/-! ### Elementary central-binomial and lower-tail bounds -/

private lemma centralBinom_rec (k : ℕ) :
    (2 * (k + 1)).choose (k + 1) * (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
  have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
    have hs := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    rwa [show 2 * k + 1 - k = k + 1 by omega] at hs
  have h1 : (2 * k + 2).choose (k + 1) * (k + 1) = (2 * k + 1).choose k * (2 * k + 2) := by
    have hpas := Nat.choose_succ_succ (2 * k + 1) k
    rw [hpas, hsym]; ring
  have h2 : (2 * k + 1).choose k * (k + 1) = (2 * k).choose k * (2 * k + 1) := by
    have hpas := Nat.choose_succ_succ (2 * k) k
    have hr := Nat.choose_succ_right_eq (2 * k) k
    rw [show 2 * k - k = k by omega] at hr
    nlinarith [hsym]
  have hmul : (2 * (k + 1)).choose (k + 1) * (k + 1) * (k + 1) =
      2 * (2 * k + 1) * (2 * k).choose k * (k + 1) := by
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, h1]
    calc (2 * k + 1).choose k * (2 * k + 2) * (k + 1)
        = 2 * (k + 1) * ((2 * k + 1).choose k * (k + 1)) := by ring
      _ = 2 * (k + 1) * ((2 * k).choose k * (2 * k + 1)) := by rw [h2]
      _ = 2 * (2 * k + 1) * (2 * k).choose k * (k + 1) := by ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) hmul

private lemma choose_two_mul_sq_mul_le (k : ℕ) :
    (2 * k).choose k ^ 2 * (2 * k + 1) ≤ 16 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hrec := centralBinom_rec k
    have hsq : (k + 1) ^ 2 * ((2 * (k + 1)).choose (k + 1) ^ 2 * (2 * (k + 1) + 1)) ≤
        (k + 1) ^ 2 * 16 ^ (k + 1) := by
      calc (k + 1) ^ 2 * ((2 * (k + 1)).choose (k + 1) ^ 2 * (2 * (k + 1) + 1))
          = ((2 * (k + 1)).choose (k + 1) * (k + 1)) ^ 2 * (2 * k + 3) := by ring
        _ = (2 * (2 * k + 1) * (2 * k).choose k) ^ 2 * (2 * k + 3) := by rw [hrec]
        _ = 4 * ((2 * k + 1) * (2 * k + 3)) * ((2 * k).choose k ^ 2 * (2 * k + 1)) := by ring
        _ ≤ 4 * (4 * (k + 1) ^ 2) * 16 ^ k :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by nlinarith)) ih
        _ = (k + 1) ^ 2 * 16 ^ (k + 1) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hsq (by positivity)

private lemma choose_half_ge_two_pow_div_local {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ n / (2 * Real.sqrt n) ≤ (n.choose (n / 2) : ℝ) := by
  have heven : ∀ k ≥ 1, 16 ^ k ≤ (2 * k).choose k ^ 2 * (4 * k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hrec := centralBinom_rec k
      have hsq : (k + 1) ^ 2 * 16 ^ (k + 1) ≤
          (k + 1) ^ 2 * ((2 * (k + 1)).choose (k + 1) ^ 2 * (4 * (k + 1))) := by
        calc (k + 1) ^ 2 * 16 ^ (k + 1)
            = 16 * (k + 1) ^ 2 * 16 ^ k := by rw [pow_succ]; ring
          _ ≤ 16 * (k + 1) ^ 2 * ((2 * k).choose k ^ 2 * (4 * k)) := Nat.mul_le_mul_left _ ih
          _ = 16 * (4 * k * (k + 1)) * (k + 1) * (2 * k).choose k ^ 2 := by ring
          _ ≤ 16 * (2 * k + 1) ^ 2 * (k + 1) * (2 * k).choose k ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                (Nat.mul_le_mul_left 16 (by nlinarith)))
          _ = (2 * (2 * k + 1) * (2 * k).choose k) ^ 2 * (4 * (k + 1)) := by ring
          _ = ((2 * (k + 1)).choose (k + 1) * (k + 1)) ^ 2 * (4 * (k + 1)) := by rw [← hrec]
          _ = (k + 1) ^ 2 * ((2 * (k + 1)).choose (k + 1) ^ 2 * (4 * (k + 1))) := by ring
      exact Nat.le_of_mul_le_mul_left hsq (by positivity)
  have hsq_nat : (2 ^ n) ^ 2 ≤ n.choose (n / 2) ^ 2 * (4 * n) := by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hk : 1 ≤ k := by omega
      have h16 : (2 ^ (2 * k)) ^ 2 = 16 ^ k := by
        rw [← pow_mul, show 2 * k * 2 = 4 * k by ring, pow_mul]; norm_num
      rw [h16, show 2 * k / 2 = k by omega]
      exact (heven k hk).trans (Nat.mul_le_mul_left _ (by omega))
    · rw [show (2 * k + 1) / 2 = k by omega]
      have hdouble : (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1).choose k := by
        have hpas := Nat.choose_succ_succ (2 * k + 1) k
        have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
          have hs := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
          rwa [show 2 * k + 1 - k = k + 1 by omega] at hs
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, hpas, hsym, ← two_mul]
      have hk1 := heven (k + 1) (Nat.succ_pos k)
      rw [hdouble] at hk1
      have hpow : 4 * (2 ^ (2 * k + 1)) ^ 2 = 16 ^ (k + 1) := by
        calc 4 * (2 ^ (2 * k + 1)) ^ 2 = 2 ^ 2 * 2 ^ ((2 * k + 1) * 2) := by
              rw [← pow_mul]; norm_num
          _ = 2 ^ (4 * (k + 1)) := by rw [← pow_add]; congr 1; omega
          _ = (2 ^ 4) ^ (k + 1) := pow_mul 2 4 (k + 1)
          _ = 16 ^ (k + 1) := by norm_num
      have h4 : 4 * (2 ^ (2 * k + 1)) ^ 2 ≤ 4 * ((2 * k + 1).choose k ^ 2 * (4 * (k + 1))) := by
        rw [hpow]; linarith
      exact (Nat.le_of_mul_le_mul_left h4 (by norm_num)).trans (Nat.mul_le_mul_left _ (by omega))
  have hsqrt_pos : 0 < 2 * Real.sqrt n := by positivity
  rw [div_le_iff₀ hsqrt_pos]
  have hsq_real : ((2 : ℝ) ^ n) ^ 2 ≤ ((n.choose (n / 2) : ℝ) * (2 * Real.sqrt n)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; norm_num
    have hcast : ((2 : ℝ) ^ n) ^ 2 ≤ (n.choose (n / 2) : ℝ) ^ 2 * (4 * (n : ℝ)) := by
      exact_mod_cast hsq_nat
    linarith
  exact le_of_sq_le_sq hsq_real (by positivity)

private lemma choose_le_choose_of_le_half_local {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  revert hb
  induction k with
  | zero => intro _; exact le_rfl
  | succ k ih =>
    intro hb
    refine (ih (by omega)).trans ?_
    have hid := Nat.choose_succ_right_eq n (a + k)
    have hle : a + k + 1 ≤ n - (a + k) := by omega
    have hmul : n.choose (a + k) * (a + k + 1) ≤ n.choose (a + k + 1) * (a + k + 1) := by
      rw [hid]; exact Nat.mul_le_mul_left _ hle
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos _)

private lemma choose_half_sub_ge_exp_local {n s : ℕ} (hsn : 4 * s ≤ n) :
    Real.exp (-8 * (s : ℝ) ^ 2 / n) ≤ (n.choose (n / 2 - s) : ℝ) / (n.choose (n / 2) : ℝ) := by
  by_cases hn0 : n = 0
  · have hs0 : s = 0 := by omega
    simp [hn0, hs0]
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hone_sub_ge_exp : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → Real.exp (-2 * u) ≤ 1 - u := by
    intro u hu0 hu1
    rw [show -2 * u = -(2 * u) by ring, Real.exp_neg, inv_eq_one_div,
      div_le_iff₀ (Real.exp_pos _)]
    have hexp2 : 1 + 2 * u + 2 * u ^ 2 ≤ Real.exp (2 * u) := by
      have h := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * u by linarith) 3
      simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h
      push_cast at h; linarith
    have hpoly : 1 ≤ (1 - u) * (1 + 2 * u + 2 * u ^ 2) := by
      have : (1 - u) * (1 + 2 * u + 2 * u ^ 2) - 1 = u * (1 - 2 * u ^ 2) := by ring
      nlinarith
    nlinarith
  set m := n / 2
  have hstep_lb : ∀ j < s, Real.exp (-8 * (s : ℝ) / n) ≤
      (n.choose (m - (j + 1)) : ℝ) / (n.choose (m - j) : ℝ) := by
    intro j hjs
    have hid := Nat.choose_succ_right_eq n (m - (j + 1))
    rw [show m - (j + 1) + 1 = m - j by omega,
      show n - (m - (j + 1)) = n - m + j + 1 by omega] at hid
    have hch_pos : (0 : ℝ) < (n.choose (m - j) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hstep_eq : (n.choose (m - (j + 1)) : ℝ) / (n.choose (m - j) : ℝ) =
        ((m - j : ℕ) : ℝ) / ((n - m + j + 1 : ℕ) : ℝ) := by
      rw [div_eq_div_iff hch_pos.ne' (by positivity)]
      have hc : (n.choose (m - (j + 1)) : ℝ) * ((n - m + j + 1 : ℕ) : ℝ) =
          (n.choose (m - j) : ℝ) * ((m - j : ℕ) : ℝ) := by exact_mod_cast hid.symm
      linarith
    rw [hstep_eq]
    set c : ℕ := n - m
    have hc_ge : (n : ℝ) / 2 ≤ (c : ℝ) := by
      have hc2 : (n : ℝ) ≤ 2 * (c : ℝ) := by exact_mod_cast (show n ≤ 2 * c by omega)
      linarith
    have hfrac1 : ((c - s : ℕ) : ℝ) / ((c + s : ℕ) : ℝ) ≤
        ((m - j : ℕ) : ℝ) / ((n - m + j + 1 : ℕ) : ℝ) :=
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (Nat.cast_le.mpr (by omega))).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity))
    set u : ℝ := 2 * (s : ℝ) / n
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1 / 2 := by
      rw [show u = 2 * (s : ℝ) / n from rfl, div_le_iff₀ hn_pos_r]
      have hc4 : (4 : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsn
      linarith
    have hfrac2 : (1 - u) / (1 + u) ≤ ((c - s : ℕ) : ℝ) / ((c + s : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : s ≤ c), Nat.cast_add,
        div_le_div_iff₀ (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) s])]
      have hsu : (s : ℝ) = u * (n : ℝ) / 2 := by simp only [u]; field_simp
      rw [hsu]; nlinarith
    have hfrac3 : (1 - u) ^ 2 ≤ (1 - u) / (1 + u) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg u]
    have hfrac4 : Real.exp (-8 * (s : ℝ) / n) ≤ (1 - u) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.exp_pos _).le (hone_sub_ge_exp u hu0 hu1) 2
      rw [← Real.exp_nat_mul] at hsq
      exact (le_of_eq (by congr 1; simp only [u]; push_cast; ring)).trans hsq
    exact hfrac4.trans (hfrac3.trans (hfrac2.trans hfrac1))
  have htel : ∀ k ≤ s, Real.exp (-8 * (s : ℝ) * (k : ℝ) / n) ≤
      (n.choose (m - k) : ℝ) / (n.choose m : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hne : (n.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      simp [hne]
    | succ k ih =>
      intro hk
      have hne : (n.choose (m - k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hprod : (n.choose (m - (k + 1)) : ℝ) / (n.choose m : ℝ) =
          ((n.choose (m - k) : ℝ) / (n.choose m : ℝ)) *
          ((n.choose (m - (k + 1)) : ℝ) / (n.choose (m - k) : ℝ)) := by field_simp
      rw [hprod]
      calc Real.exp (-8 * (s : ℝ) * ((k + 1 : ℕ) : ℝ) / n)
          = Real.exp (-8 * (s : ℝ) * (k : ℝ) / n) * Real.exp (-8 * (s : ℝ) / n) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
        _ ≤ ((n.choose (m - k) : ℝ) / (n.choose m : ℝ)) *
            ((n.choose (m - (k + 1)) : ℝ) / (n.choose (m - k) : ℝ)) :=
            mul_le_mul (ih (by omega)) (hstep_lb k (by omega))
              (Real.exp_pos _).le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  simpa [sq, mul_assoc] using htel s le_rfl

private lemma three_mul_lt_lower_binomial_tail_local {n t : ℕ} {δ : ℝ}
    (hn : 400 ≤ n) (hδ_lo : (2 : ℝ) ^ (-(n : ℝ) / 25) ≤ δ) (hδ_hi : δ ≤ (1 / 3 : ℝ) ^ 8)
    (ht : (t : ℝ) ≤ (1 / 20 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (1 / δ))) :
    3 * δ * (2 : ℝ) ^ n < ∑ j ∈ range (n / 2 - t + 1), (n.choose j : ℝ) := by
  have hδ_pos : 0 < δ := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hδ_lo
  have hlogδ_le : Real.log (1 / δ) ≤ (n : ℝ) / 25 := by
    have h1 : 1 / δ ≤ (2 : ℝ) ^ ((n : ℝ) / 25) := by
      rw [div_le_iff₀ hδ_pos]
      have h2 := mul_le_mul_of_nonneg_right hδ_lo
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((n : ℝ) / 25))
      rwa [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show -(n : ℝ) / 25 + (n : ℝ) / 25 = 0 by ring, Real.rpow_zero, mul_comm] at h2
    calc Real.log (1 / δ) ≤ Real.log ((2 : ℝ) ^ ((n : ℝ) / 25)) :=
          Real.log_le_log (one_div_pos.mpr hδ_pos) h1
      _ = (n : ℝ) / 25 * Real.log 2 := Real.log_rpow (by norm_num) _
      _ ≤ (n : ℝ) / 25 * 1 := mul_le_mul_of_nonneg_left
          (by linarith [Real.log_two_lt_d9]) (by positivity)
      _ = (n : ℝ) / 25 := mul_one _
  have hlogδ_ge : 8 < Real.log (1 / δ) := by
    have h6561 : (6561 : ℝ) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ_pos]
      have : (1 / 3 : ℝ) ^ 8 = 1 / 6561 := by norm_num
      linarith
    have hexp8 : Real.exp 8 < 6561 := by
      have h8 : Real.exp 1 ^ 8 < (2.72 : ℝ) ^ 8 :=
        pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by norm_num)
      rw [← Real.exp_nat_mul] at h8; norm_num at h8; linarith
    exact (Real.lt_log_iff_exp_lt (one_div_pos.mpr hδ_pos)).mpr (hexp8.trans_le h6561)
  have ht_le_n : (t : ℝ) ≤ (n : ℝ) / 100 := by
    calc (t : ℝ) ≤ (1 / 20 : ℝ) * Real.sqrt ((n : ℝ) * ((n : ℝ) / 25)) :=
          ht.trans (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlogδ_le (Nat.cast_nonneg n)))
            (by norm_num))
      _ = (1 / 20 : ℝ) * ((n : ℝ) / 5) := by
          rw [show (n : ℝ) * ((n : ℝ) / 25) = ((n : ℝ) / 5) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
      _ = (n : ℝ) / 100 := by ring
  have hsqrtn_ge : 20 ≤ Real.sqrt n := by
    rw [show (20 : ℝ) = Real.sqrt 400 by rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  let r : ℕ := Nat.ceil (Real.sqrt n / 4)
  have hr_ge : Real.sqrt n / 4 ≤ (r : ℝ) := Nat.le_ceil _
  have hr_le : (r : ℝ) ≤ Real.sqrt n / 3 := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ Real.sqrt n / 4 by positivity); linarith
  have hr_le_n : (r : ℝ) ≤ (n : ℝ) / 60 := by
    have hsn : Real.sqrt n * 20 ≤ (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hsqrtn_ge (Real.sqrt_nonneg n)
      rwa [Real.mul_self_sqrt (Nat.cast_nonneg n)] at this
    linarith
  set s : ℕ := t + r
  have h4s : 4 * s ≤ n := by
    have hsr : 4 * ((s : ℝ)) ≤ (n : ℝ) := by simp only [s]; push_cast; linarith
    exact_mod_cast hsr
  have hblock : (r : ℝ) * (n.choose (n / 2 - s) : ℝ) ≤
      ∑ j ∈ range (n / 2 - t + 1), (n.choose j : ℝ) := by
    have hsub : Ico (n / 2 - s + 1) (n / 2 - t + 1) ⊆ range (n / 2 - t + 1) :=
      fun j hj ↦ mem_range.mpr (mem_Ico.mp hj).2
    have hcard_ico : #(Ico (n / 2 - s + 1) (n / 2 - t + 1)) = r := by rw [Nat.card_Ico]; omega
    calc (r : ℝ) * (n.choose (n / 2 - s) : ℝ)
        = ∑ _j ∈ Ico (n / 2 - s + 1) (n / 2 - t + 1), (n.choose (n / 2 - s) : ℝ) := by
          rw [sum_const, hcard_ico, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Ico (n / 2 - s + 1) (n / 2 - t + 1), (n.choose j : ℝ) :=
          sum_le_sum fun j hj ↦ Nat.cast_le.mpr
            (choose_le_choose_of_le_half_local (by have := (mem_Ico.mp hj).1; omega)
              (by have := (mem_Ico.mp hj).2; omega))
      _ ≤ ∑ j ∈ range (n / 2 - t + 1), (n.choose j : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
  have hratio := choose_half_sub_ge_exp_local h4s
  have hch_mid_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hch_s : Real.exp (-8 * (s : ℝ) ^ 2 / n) * (n.choose (n / 2) : ℝ) ≤
      (n.choose (n / 2 - s) : ℝ) := (le_div_iff₀ hch_mid_pos).mp hratio
  have hmid := choose_half_ge_two_pow_div_local (show 1 ≤ n by omega)
  have _hsqrtn_pos : 0 < Real.sqrt n := by linarith
  have htail_ge : (1 / 8 : ℝ) * Real.exp (-8 * (s : ℝ) ^ 2 / n) * (2 : ℝ) ^ n ≤
      ∑ j ∈ range (n / 2 - t + 1), (n.choose j : ℝ) := by
    refine le_trans ?_ hblock
    calc (1 / 8 : ℝ) * Real.exp (-8 * (s : ℝ) ^ 2 / n) * (2 : ℝ) ^ n
        = (Real.sqrt n / 4) *
            (Real.exp (-8 * (s : ℝ) ^ 2 / n) * ((2 : ℝ) ^ n / (2 * Real.sqrt n))) := by
          field_simp; ring
      _ ≤ (r : ℝ) * (n.choose (n / 2 - s) : ℝ) :=
          mul_le_mul hr_ge
            ((mul_le_mul_of_nonneg_left hmid (Real.exp_pos _).le).trans hch_s)
            (by positivity) (Nat.cast_nonneg r)
  have hexp_bound : 8 * (s : ℝ) ^ 2 / n ≤ (1 / 25 : ℝ) * Real.log (1 / δ) + 2 := by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hsq_s : (s : ℝ) ^ 2 ≤ 2 * (t : ℝ) ^ 2 + 2 * (r : ℝ) ^ 2 := by
      simp only [s]; push_cast; nlinarith [sq_nonneg ((t : ℝ) - r)]
    have ht2 : (t : ℝ) ^ 2 ≤ (1 / 400 : ℝ) * ((n : ℝ) * Real.log (1 / δ)) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg t) ht 2
      rwa [mul_pow, Real.sq_sqrt (by positivity),
        show (1 / 20 : ℝ) ^ 2 = 1 / 400 by norm_num] at h1
    have hr2 : (r : ℝ) ^ 2 ≤ (n : ℝ) / 9 := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le 2
      rwa [div_pow, Real.sq_sqrt (Nat.cast_nonneg n), show (3 : ℝ) ^ 2 = 9 by norm_num] at h1
    rw [div_le_iff₀ hn_pos]; nlinarith
  have h3δ_lt : 3 * δ < (1 / 8 : ℝ) * Real.exp (-((1 / 25 : ℝ) * Real.log (1 / δ) + 2)) := by
    have hδ_eq : δ = Real.exp (-Real.log (1 / δ)) := by
      rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ_pos), inv_div, div_one]
    conv_lhs => rw [hδ_eq]
    have h24 : (24 : ℝ) < Real.exp 4 := by
      have h4 : (2.7 : ℝ) ^ 4 < Real.exp 1 ^ 4 :=
        pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at h4; norm_num at h4; linarith
    have hmul : 24 * Real.exp (-Real.log (1 / δ)) <
        Real.exp (-((1 / 25 : ℝ) * Real.log (1 / δ) + 2)) := by
      calc 24 * Real.exp (-Real.log (1 / δ))
          < Real.exp 4 * Real.exp (-Real.log (1 / δ)) :=
            mul_lt_mul_of_pos_right h24 (Real.exp_pos _)
        _ = Real.exp (4 - Real.log (1 / δ)) := (Real.exp_add _ _).symm
        _ < Real.exp (-((1 / 25 : ℝ) * Real.log (1 / δ) + 2)) :=
            Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hexp_ge : Real.exp (-((1 / 25 : ℝ) * Real.log (1 / δ) + 2)) ≤
      Real.exp (-8 * (s : ℝ) ^ 2 / n) :=
    Real.exp_le_exp.mpr (by rw [neg_mul, neg_div]; linarith)
  exact (mul_lt_mul_of_pos_right
    (h3δ_lt.trans_le (mul_le_mul_of_nonneg_left hexp_ge (by norm_num))) (by positivity)).trans_le
    htail_ge

/-! ### Lemma 16: Refined Smolensky lower bound for Majority -/

private lemma card_majority_eq_ge {n : ℕ} (hn : 400 ≤ n) (b : Bool) :
    (9 / 20 : ℝ) * (2 : ℝ) ^ n ≤
      (#(univ.filter (fun x : BitString n ↦ Cslib.majority n x = b)) : ℝ) := by
  classical
  have htot : #(univ : Finset (BitString n)) = 2 ^ n := by simp [BitString, Fintype.card_pi]
  have hpart := card_filter_add_card_filter_not (s := (univ : Finset (BitString n)))
    (fun x ↦ Cslib.majority n x = true)
  rw [htot] at hpart
  have hcompl_eq : univ.filter (fun x : BitString n ↦ ¬ Cslib.majority n x = true) =
      univ.filter (fun x : BitString n ↦ Cslib.majority n x = false) := by
    ext x; simp only [mem_filter, mem_univ, true_and]; cases Cslib.majority n x <;> decide
  rw [hcompl_eq] at hpart
  cases b with
  | true =>
    have hinj : #(univ.filter (fun x : BitString n ↦ Cslib.majority n x = false)) ≤
        #(univ.filter (fun x : BitString n ↦ Cslib.majority n x = true)) := by
      refine Finset.card_le_card_of_injOn (fun x i ↦ !(x i)) ?_ ?_
      · intro x hx
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
        rw [Cslib.majority_eq_true_iff]
        have hlt : weight x < (n + 1) / 2 := by
          by_contra hge; push Not at hge
          have ht := Cslib.majority_eq_true_iff.mpr hge
          rw [ht] at hx; exact Bool.false_ne_true hx.symm
        have hw := weight_not_bitString x
        omega
      · intro x _ y _ hxy
        ext i
        have hi : (!x i) = (!y i) := congr_fun hxy i
        cases hx' : x i <;> cases hy' : y i <;> simp_all
    have hge : (2 : ℝ) ^ n ≤ 2 * (#(univ.filter (fun x : BitString n ↦
        Cslib.majority n x = true)) : ℝ) := by exact_mod_cast (show 2 ^ n ≤ _ by omega)
    linarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
  | false =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hmid_card : #(univ.filter (fun x : BitString (2 * k) ↦ weight x = k)) =
          (2 * k).choose k := by
        have hbij : #(univ.filter (fun x : BitString (2 * k) ↦ weight x = k)) =
            #((univ : Finset (Fin (2 * k))).powersetCard k) := by
          refine Finset.card_bij (fun x _ ↦ univ.filter (fun i ↦ x i = true)) ?_ ?_ ?_
          · intro x hx; rw [mem_powersetCard]; exact ⟨subset_univ _, (mem_filter.mp hx).2⟩
          · intro x _ y _ hxy
            ext i; have hi := Finset.ext_iff.mp hxy i
            simp only [mem_filter, mem_univ, true_and] at hi
            exact Bool.eq_iff_iff.mpr hi
          · intro S hS
            refine ⟨fun i ↦ decide (i ∈ S), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
            · have heq : univ.filter (fun i ↦ decide (i ∈ S) = true) = S := by ext i; simp
              simpa [weight, heq] using (mem_powersetCard.mp hS).2
            · ext i; simp
        rw [hbij, card_powersetCard, card_univ, Fintype.card_fin]
      have hgt_eq : #(univ.filter (fun x : BitString (2 * k) ↦ k < weight x)) =
          #(univ.filter (fun x : BitString (2 * k) ↦ Cslib.majority (2 * k) x = false)) := by
        refine Finset.card_bij (fun x _ i ↦ !(x i)) ?_ ?_ ?_
        · intro x hx
          simp only [mem_filter, mem_univ, true_and] at hx ⊢
          have hw := weight_not_bitString x
          cases hm : Cslib.majority (2 * k) (fun i ↦ !(x i))
          · rfl
          · have hge := Cslib.majority_eq_true_iff.mp hm; omega
        · intro x _ y _ hxy
          ext i
          have hi : (!x i) = (!y i) := congr_fun hxy i
          cases hx' : x i <;> cases hy' : y i <;> simp_all
        · intro y hy
          refine ⟨fun i ↦ !(y i), mem_filter.mpr ⟨mem_univ _, ?_⟩, by ext i; simp⟩
          simp only [mem_filter, mem_univ, true_and] at hy
          have hlt : weight y < (2 * k + 1) / 2 := by
            by_contra hge; push Not at hge
            have ht := Cslib.majority_eq_true_iff.mpr hge
            rw [ht] at hy; exact Bool.false_ne_true hy.symm
          have hw := weight_not_bitString y; omega
      have hsplit_t : #(univ.filter (fun x : BitString (2 * k) ↦ Cslib.majority (2 * k) x = true)) ≤
          #(univ.filter (fun x : BitString (2 * k) ↦ k < weight x)) +
            #(univ.filter (fun x : BitString (2 * k) ↦ weight x = k)) := by
        have hsub : univ.filter (fun x : BitString (2 * k) ↦ Cslib.majority (2 * k) x = true) ⊆
            univ.filter (fun x : BitString (2 * k) ↦ k < weight x) ∪
              univ.filter (fun x : BitString (2 * k) ↦ weight x = k) := by
          intro x hx
          simp only [mem_union, mem_filter, mem_univ, true_and] at hx ⊢
          have hge := Cslib.majority_eq_true_iff.mp hx
          omega
        exact (card_le_card hsub).trans (card_union_le _ _)
      have h2f : 2 ^ (2 * k) ≤
          2 * #(univ.filter (fun x : BitString (2 * k) ↦ Cslib.majority (2 * k) x = false)) +
            (2 * k).choose k := by omega
      have hmid_ub : ((2 * k).choose k : ℝ) ≤ (1 / 20 : ℝ) * (2 : ℝ) ^ (2 * k) := by
        have hsq := choose_two_mul_sq_mul_le k
        have hsq_r : ((2 * k).choose k : ℝ) ^ 2 * 400 ≤ ((2 : ℝ) ^ (2 * k)) ^ 2 := by
          have hc : ((2 * k).choose k : ℝ) ^ 2 * ((2 * k : ℝ) + 1) ≤ (16 : ℝ) ^ k := by
            exact_mod_cast hsq
          have h16 : (16 : ℝ) ^ k = ((2 : ℝ) ^ (2 * k)) ^ 2 := by
            rw [← pow_mul, show 2 * k * 2 = 4 * k by ring, pow_mul]; norm_num
          have hk400 : (400 : ℝ) ≤ (2 * k : ℝ) + 1 := by exact_mod_cast (by omega : 400 ≤ 2 * k + 1)
          nlinarith [sq_nonneg ((2 * k).choose k : ℝ)]
        have hsq2 : ((2 * k).choose k : ℝ) ^ 2 ≤ ((1 / 20 : ℝ) * (2 : ℝ) ^ (2 * k)) ^ 2 := by
          linarith [show ((1 / 20 : ℝ) * (2 : ℝ) ^ (2 * k)) ^ 2 * 400 =
            ((2 : ℝ) ^ (2 * k)) ^ 2 by ring]
        exact le_of_sq_le_sq hsq2 (by positivity)
      have h2f_r : (2 : ℝ) ^ (2 * k) ≤
          2 * (#(univ.filter (fun x : BitString (2 * k) ↦ Cslib.majority (2 * k) x = false)) : ℝ) +
            ((2 * k).choose k : ℝ) := by exact_mod_cast h2f
      linarith [show (0 : ℝ) < (2 : ℝ) ^ (2 * k) by positivity]
    · have hbij : #(univ.filter (fun x : BitString (2 * k + 1) ↦
            Cslib.majority (2 * k + 1) x = true)) =
          #(univ.filter (fun x : BitString (2 * k + 1) ↦
            Cslib.majority (2 * k + 1) x = false)) := by
        refine Finset.card_bij (fun x _ i ↦ !(x i)) ?_ ?_ ?_
        · intro x hx
          simp only [mem_filter, mem_univ, true_and] at hx ⊢
          have hge := Cslib.majority_eq_true_iff.mp hx
          have hw := weight_not_bitString x
          cases hm : Cslib.majority (2 * k + 1) (fun i ↦ !(x i))
          · rfl
          · have hge2 := Cslib.majority_eq_true_iff.mp hm; omega
        · intro x _ y _ hxy
          ext i
          have hi : (!x i) = (!y i) := congr_fun hxy i
          cases hx' : x i <;> cases hy' : y i <;> simp_all
        · intro y hy
          refine ⟨fun i ↦ !(y i), mem_filter.mpr ⟨mem_univ _, ?_⟩, by ext i; simp⟩
          simp only [mem_filter, mem_univ, true_and] at hy
          rw [Cslib.majority_eq_true_iff]
          have hlt : weight y < (2 * k + 1 + 1) / 2 := by
            by_contra hge; push Not at hge
            have ht := Cslib.majority_eq_true_iff.mpr hge
            rw [ht] at hy; exact Bool.false_ne_true hy.symm
          have hw := weight_not_bitString y; omega
      have hge : (2 : ℝ) ^ (2 * k + 1) ≤ 2 * (#(univ.filter (fun x : BitString (2 * k + 1) ↦
          Cslib.majority (2 * k + 1) x = false)) : ℝ) := by
            exact_mod_cast (show 2 ^ (2 * k + 1) ≤ _ by omega)
      linarith [show (0 : ℝ) < (2 : ℝ) ^ (2 * k + 1) by positivity]

private lemma lemma16_one_side (b : Bool) {n : ℕ} (hn : 400 ≤ n) {ε : ℝ}
    (hlo : 1 / (2 : ℝ) ^ ((1 / 30 : ℝ) * (n : ℝ)) < ε) (hhi : ε < (1 / 3 : ℝ) ^ 9) :
    (1 / 80 : ℝ) * Real.sqrt ((n : ℝ) * Real.logb 2 (1 / ε)) ≤
      (twoSidedProbDegree (if b then ε else 1 / 10) (if b then 1 / 10 else ε)
        (Cslib.majority n) : ℝ) := by
  classical
  have hε_pos : 0 < ε := lt_trans (by positivity) hlo
  set d : ℕ := twoSidedProbDegree (if b then ε else 1 / 10) (if b then 1 / 10 else ε)
    (Cslib.majority n)
  have hnn0 : 0 ≤ (if b then ε else (1 / 10 : ℝ)) := by cases b <;> simp [hε_pos.le]
  have hnn1 : 0 ≤ (if b then (1 / 10 : ℝ) else ε) := by cases b <;> simp [hε_pos.le]
  obtain ⟨P, hPd, hPapp⟩ := exists_probPoly_twoSidedProbDegree hnn0 hnn1 (Cslib.majority n)
  let A_err : Finset (BitString n) := univ.filter (fun x ↦ Cslib.majority n x = !b)
  let A_good : Finset (BitString n) := univ.filter (fun x ↦ Cslib.majority n x = b)
  have hAgood_ge : (9 / 20 : ℝ) * (2 : ℝ) ^ n ≤ (#A_good : ℝ) := card_majority_eq_ge hn b
  have hAgood_pos : (0 : ℝ) < (#A_good : ℝ) := lt_of_lt_of_le (by positivity) hAgood_ge
  let err0 : MvPolynomial (Fin n) (ZMod 2) → ℝ := fun Q ↦
    (#(A_err.filter (fun x ↦ evalBitString Q x ≠ bitVal (ZMod 2) (!b))) : ℝ)
  let err1 : MvPolynomial (Fin n) (ZMod 2) → ℝ := fun Q ↦
    (#(A_good.filter (fun x ↦ evalBitString Q x ≠ bitVal (ZMod 2) b)) : ℝ)
  have hexp0 : P.expect err0 ≤ ε * (2 : ℝ) ^ n := by
    have hswap : P.expect err0 = ∑ x ∈ A_err, P.errorProb (Cslib.majority n) x := by
      have hfn : err0 = fun Q ↦ ∑ x ∈ A_err,
          if evalBitString Q x ≠ bitVal (ZMod 2) (Cslib.majority n x) then (1 : ℝ) else 0 := by
        ext Q; dsimp only [err0]; rw [sum_boole]
        congr 2; ext x; simp only [mem_filter]
        refine and_congr_right fun hx ↦ ?_
        rw [(mem_filter.mp hx).2]
      rw [hfn, P.expect_sum]
      exact sum_congr rfl fun x _ ↦ (P.prob_eq_expect _).symm
    rw [hswap]
    calc ∑ x ∈ A_err, P.errorProb (Cslib.majority n) x
        ≤ ∑ _x ∈ A_err, ε := sum_le_sum fun x hx ↦ by
          have hmx := (mem_filter.mp hx).2
          cases b
          · simpa using hPapp.2.2 x hmx
          · simpa using hPapp.2.1 x hmx
      _ = (#A_err : ℝ) * ε := by simp
      _ ≤ (2 : ℝ) ^ n * ε := mul_le_mul_of_nonneg_right (by
          have hsub : #A_err ≤ 2 ^ n :=
            (card_le_univ _).trans (by simp [BitString, Fintype.card_pi])
          exact_mod_cast hsub) hε_pos.le
      _ = ε * (2 : ℝ) ^ n := mul_comm _ _
  have hexp1 : P.expect err1 ≤ (1 / 10 : ℝ) * (#A_good : ℝ) := by
    have hswap : P.expect err1 = ∑ x ∈ A_good, P.errorProb (Cslib.majority n) x := by
      have hfn : err1 = fun Q ↦ ∑ x ∈ A_good,
          if evalBitString Q x ≠ bitVal (ZMod 2) (Cslib.majority n x) then (1 : ℝ) else 0 := by
        ext Q; dsimp only [err1]; rw [sum_boole]
        congr 2; ext x; simp only [mem_filter]
        refine and_congr_right fun hx ↦ ?_
        rw [(mem_filter.mp hx).2]
      rw [hfn, P.expect_sum]
      exact sum_congr rfl fun x _ ↦ (P.prob_eq_expect _).symm
    rw [hswap]
    calc ∑ x ∈ A_good, P.errorProb (Cslib.majority n) x
        ≤ ∑ _x ∈ A_good, (1 / 10 : ℝ) := sum_le_sum fun x hx ↦ by
          have hmx := (mem_filter.mp hx).2
          cases b
          · simpa using hPapp.2.1 x hmx
          · simpa using hPapp.2.2 x hmx
      _ = (1 / 10 : ℝ) * (#A_good : ℝ) := by simp [mul_comm]
  have hp0 : P.prob (fun Q ↦ 3 * ε * (2 : ℝ) ^ n ≤ err0 Q) ≤ 1 / 3 := by
    have hm := P.markov_prob_ge_le (g := err0) (fun Q _ ↦ Nat.cast_nonneg _)
      (show (0 : ℝ) < 3 * ε * (2 : ℝ) ^ n by positivity)
    refine hm.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hp1 : P.prob (fun Q ↦ (1 / 5 : ℝ) * (#A_good : ℝ) ≤ err1 Q) ≤ 1 / 2 := by
    have ht_pos : (0 : ℝ) < (1 / 5 : ℝ) * (#A_good : ℝ) := mul_pos (by norm_num) hAgood_pos
    have hm := P.markov_prob_ge_le (g := err1) (fun Q _ ↦ Nat.cast_nonneg _) ht_pos
    refine hm.trans ?_
    rw [div_le_iff₀ ht_pos]
    linarith
  have hbad_lt : P.prob (fun Q ↦ 3 * ε * (2 : ℝ) ^ n ≤ err0 Q ∨
      (1 / 5 : ℝ) * (#A_good : ℝ) ≤ err1 Q) < 1 := by
    have hor := P.prob_or_le (fun Q ↦ 3 * ε * (2 : ℝ) ^ n ≤ err0 Q)
      (fun Q ↦ (1 / 5 : ℝ) * (#A_good : ℝ) ≤ err1 Q)
    linarith
  have hgood_pos : 0 < P.prob (fun Q ↦ ¬ (3 * ε * (2 : ℝ) ^ n ≤ err0 Q ∨
      (1 / 5 : ℝ) * (#A_good : ℝ) ≤ err1 Q)) := by
    rw [P.prob_not]; linarith
  have hexQ : ∃ Q ∈ P.dist.support, err0 Q < 3 * ε * (2 : ℝ) ^ n ∧
      err1 Q < (1 / 5 : ℝ) * (#A_good : ℝ) := by
    by_contra hall; push Not at hall
    have hle : P.prob (fun Q ↦ ¬ (3 * ε * (2 : ℝ) ^ n ≤ err0 Q ∨
        (1 / 5 : ℝ) * (#A_good : ℝ) ≤ err1 Q)) ≤ 0 := by
      have h0 := P.prob_mono (ev₁ := fun Q ↦ ¬ (3 * ε * (2 : ℝ) ^ n ≤ err0 Q ∨
          (1 / 5 : ℝ) * (#A_good : ℝ) ≤ err1 Q)) (ev₂ := fun _ ↦ False) fun Q hQ hnot ↦ by
        push Not at hnot
        exact not_lt.mpr (hall Q hQ hnot.1) hnot.2
      have hf : P.prob (fun _ ↦ False) = 0 := by
        rw [P.prob_eq_expect]; simp only [ite_false, ProbPoly.expect_const]
      exact h0.trans hf.le
    linarith
  obtain ⟨Q, hQsupp, hQ0, hQ1⟩ := hexQ
  have hQd : Q.totalDegree ≤ d := (P.totalDegree_le_degree hQsupp).trans hPd
  let E : Finset (BitString n) := A_err.filter (fun x ↦ evalBitString Q x ≠ bitVal (ZMod 2) (!b))
  let S : Finset (BitString n) := A_good.filter (fun x ↦ evalBitString Q x = bitVal (ZMod 2) b)
  have hE_lt : (#E : ℝ) < 3 * ε * (2 : ℝ) ^ n := hQ0
  have hS_gt : (1 / 3 : ℝ) * (2 : ℝ) ^ n < (#S : ℝ) := by
    have hsp := card_filter_add_card_filter_not (s := A_good)
      (fun x ↦ evalBitString Q x = bitVal (ZMod 2) b)
    have hsp_r : (#S : ℝ) + err1 Q = (#A_good : ℝ) := by dsimp only [S, err1]; exact_mod_cast hsp
    have _h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    linarith
  -- Apply Nie–Wang with `δ = 3 * ε` and `D = n / 2 - t`.
  set δ : ℝ := 3 * ε
  have hδ_pos : 0 < δ := by positivity
  have hδ_lo : (2 : ℝ) ^ (-(n : ℝ) / 25) ≤ δ := by
    have h25 : (2 : ℝ) ^ (-(n : ℝ) / 25) ≤ 1 / (2 : ℝ) ^ ((1 / 30 : ℝ) * (n : ℝ)) := by
      rw [one_div, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      have _hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hε_le : ε ≤ δ := by dsimp only [δ]; linarith
    exact h25.trans (hlo.le.trans hε_le)
  have hδ_hi : δ ≤ (1 / 3 : ℝ) ^ 8 := by
    have : (1 / 3 : ℝ) ^ 8 = 3 * (1 / 3 : ℝ) ^ 9 := by ring
    linarith
  set t : ℕ := Nat.floor ((1 / 20 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (1 / δ)))
  have ht_le : (t : ℝ) ≤ (1 / 20 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (1 / δ)) :=
    Nat.floor_le (by positivity)
  have htail := three_mul_lt_lower_binomial_tail_local hn hδ_lo hδ_hi ht_le
  set D : ℕ := n / 2 - t
  have hcl_lt : (#(degreeClosure (ZMod 2) D E) : ℝ) < (#S : ℝ) := by
    have hN_pos : (0 : ℝ) < ∑ j ∈ range (D + 1), (n.choose j : ℝ) :=
      lt_of_le_of_lt (by positivity) htail
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hfrac : (#E : ℝ) / (∑ j ∈ range (D + 1), (n.choose j : ℝ)) ≤ 1 / 3 := by
      rw [div_le_iff₀ hN_pos]
      have _h9 : 3 * δ * (2 : ℝ) ^ n = 3 * (3 * ε * (2 : ℝ) ^ n) := by simp only [δ]; ring
      linarith
    have hnw := theorem19_nie_wang (D := D) E
    have h1 : (#(degreeClosure (ZMod 2) D E) : ℝ) ≤ (1 / 3 : ℝ) * (2 : ℝ) ^ n :=
      (div_le_iff₀ h2pos).mp (hnw.trans hfrac)
    exact h1.trans_lt hS_gt
  have hnot_sub : ¬ S ⊆ degreeClosure (ZMod 2) D E := fun hsub ↦
    not_le.mpr hcl_lt (Nat.cast_le.mpr (card_le_card hsub))
  obtain ⟨a₀, ha₀S, ha₀_not⟩ := not_subset.mp hnot_sub
  obtain ⟨Q₂, _, hQ₂D, hQ₂E, hQ₂a⟩ := exists_poly_of_notMem_degreeClosure ha₀_not
  let Q_zero : MvPolynomial (Fin n) (ZMod 2) := if b then Q else 1 - Q
  let R : MvPolynomial (Fin n) (ZMod 2) := multilinearize (Q_zero * Q₂)
  have hQ_zero_deg : Q_zero.totalDegree ≤ d := by
    dsimp only [Q_zero]; split_ifs
    · exact hQd
    · exact (totalDegree_one_sub_le Q).trans hQd
  have hRa₀ : evalBitString R a₀ ≠ 0 := by
    rw [evalBitString_multilinearize, evalBitString_mul]
    have haQ : evalBitString Q a₀ = bitVal (ZMod 2) b := (mem_filter.mp ha₀S).2
    have hQz : evalBitString Q_zero a₀ = 1 := by
      dsimp only [Q_zero]; cases b <;> simp [haQ, bitVal]
    rw [hQz, one_mul]; exact hQ₂a
  have hcert : IsCertifyingPoly R (Cslib.majority n) := by
    refine ⟨multilinearize_mem_restrictDegree _, fun h0 ↦ hRa₀ (by simp [h0]), b, fun x hx ↦ ?_⟩
    by_contra hne_b
    have hmx : Cslib.majority n x = !b := by
      cases h1 : Cslib.majority n x <;> cases b <;> simp_all
    rw [evalBitString_multilinearize, evalBitString_mul] at hx
    by_cases hxE : x ∈ E
    · exact hx (by rw [hQ₂E x hxE, mul_zero])
    · have hxA : x ∈ A_err := mem_filter.mpr ⟨mem_univ _, hmx⟩
      have hQx : evalBitString Q x = bitVal (ZMod 2) (!b) := by
        by_contra hne; exact hxE (mem_filter.mpr ⟨hxA, hne⟩)
      have hQz0 : evalBitString Q_zero x = 0 := by
        dsimp only [Q_zero]; cases b <;> simp [hQx, bitVal]
      exact hx (by rw [hQz0, zero_mul])
  have hR_deg_lb : (n + 1) / 2 ≤ R.totalDegree := fact18 hcert
  have hR_deg_ub : R.totalDegree ≤ d + D :=
    (totalDegree_multilinearize_le _).trans ((totalDegree_mul _ _).trans
      (Nat.add_le_add hQ_zero_deg hQ₂D))
  -- Show `t ≤ n / 2`, hence `t ≤ d`.
  have ht_le_half : t ≤ n / 2 := by
    have hlogδ_le : Real.log (1 / δ) ≤ (n : ℝ) / 25 := by
      have h1 : 1 / δ ≤ (2 : ℝ) ^ ((n : ℝ) / 25) := by
        rw [div_le_iff₀ hδ_pos]
        have h2 := mul_le_mul_of_nonneg_right hδ_lo
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((n : ℝ) / 25))
        rwa [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          show -(n : ℝ) / 25 + (n : ℝ) / 25 = 0 by ring, Real.rpow_zero, mul_comm] at h2
      calc Real.log (1 / δ) ≤ Real.log ((2 : ℝ) ^ ((n : ℝ) / 25)) :=
            Real.log_le_log (one_div_pos.mpr hδ_pos) h1
        _ = (n : ℝ) / 25 * Real.log 2 := Real.log_rpow (by norm_num) _
        _ ≤ (n : ℝ) / 25 * 1 := mul_le_mul_of_nonneg_left
            (by linarith [Real.log_two_lt_d9]) (by positivity)
        _ = (n : ℝ) / 25 := mul_one _
    have ht_r : (t : ℝ) ≤ (n : ℝ) / 100 := by
      calc (t : ℝ) ≤ (1 / 20 : ℝ) * Real.sqrt ((n : ℝ) * ((n : ℝ) / 25)) :=
            ht_le.trans (mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlogδ_le (Nat.cast_nonneg n)))
              (by norm_num))
        _ = (n : ℝ) / 100 := by
            rw [show (n : ℝ) * ((n : ℝ) / 25) = ((n : ℝ) / 5) ^ 2 by ring,
              Real.sqrt_sq (by positivity)]; ring
    have ht_nat : 100 * t ≤ n := by exact_mod_cast (show 100 * (t : ℝ) ≤ (n : ℝ) by linarith)
    omega
  have ht_le_d : t ≤ d := by omega
  -- Convert `t` to `(1 / 80) * √(n * log₂(1 / ε))`.
  have hlogδ_ge8 : 8 < Real.log (1 / δ) := by
    have h6561 : (6561 : ℝ) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ_pos]
      have _h38 : (1 / 3 : ℝ) ^ 8 = 1 / 6561 := by norm_num
      linarith
    have hexp8 : Real.exp 8 < 6561 := by
      have h8 : Real.exp 1 ^ 8 < (2.72 : ℝ) ^ 8 :=
        pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by norm_num)
      rw [← Real.exp_nat_mul] at h8; norm_num at h8; linarith
    exact (Real.lt_log_iff_exp_lt (one_div_pos.mpr hδ_pos)).mpr (hexp8.trans_le h6561)
  have hsqrt_ge40 : 40 ≤ Real.sqrt ((n : ℝ) * Real.log (1 / δ)) := by
    rw [show (40 : ℝ) = Real.sqrt 1600 by rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num]
    refine Real.sqrt_le_sqrt ?_
    have hn400 : (400 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have ht_ge : (1 / 40 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (1 / δ)) ≤ (t : ℝ) := by
    have hfl := Nat.sub_one_lt_floor ((1 / 20 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (1 / δ)))
    linarith
  have hlog_cmp : (1 / 4 : ℝ) * Real.logb 2 (1 / ε) ≤ Real.log (1 / δ) := by
    have hlog_eq : Real.log (1 / δ) = Real.log (1 / ε) - Real.log 3 := by
      rw [show 1 / δ = (1 / ε) / 3 by simp only [δ]; ring,
        Real.log_div (one_div_pos.mpr hε_pos).ne' (by norm_num)]
    have hlogε_ge : 9 * Real.log 3 ≤ Real.log (1 / ε) := by
      have h39 : (3 : ℝ) ^ 9 ≤ 1 / ε := by
        rw [le_div_iff₀ hε_pos]
        have : (1 / 3 : ℝ) ^ 9 * (3 : ℝ) ^ 9 = 1 := by norm_num
        nlinarith [show (0 : ℝ) < (3 : ℝ) ^ 9 by positivity]
      calc 9 * Real.log 3 = Real.log ((3 : ℝ) ^ 9) := by rw [Real.log_pow]; push_cast; ring
        _ ≤ Real.log (1 / ε) := Real.log_le_log (by positivity) h39
    have hlog_b : Real.log (1 / ε) = Real.log 2 * Real.logb 2 (1 / ε) := by
      rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne']
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogb_nn : 0 ≤ Real.logb 2 (1 / ε) :=
      Real.logb_nonneg (by norm_num) (by
        rw [one_le_div hε_pos]; exact hhi.le.trans (by norm_num))
    nlinarith
  have hsqrt_cmp : (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * Real.logb 2 (1 / ε)) ≤
      Real.sqrt ((n : ℝ) * Real.log (1 / δ)) := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num,
      ← Real.sqrt_mul (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_left hlog_cmp (Nat.cast_nonneg (α := ℝ) n)
    exact Real.sqrt_le_sqrt (by linarith)
  have hd_ge : (t : ℝ) ≤ (d : ℝ) := by exact_mod_cast ht_le_d
  linarith

/-- **Lemma 16.** There exist absolute constants `α, β, c > 0` and `N₀ : ℕ` such that for all
`n ≥ N₀` and all `ε ∈ (2^(-α n), β)`,
`c * √(n * log₂(1 / ε)) ≤ min (pdeg_{1/10, ε}(Maj_n)) (pdeg_{ε, 1/10}(Maj_n))`. -/
theorem lemma16 : ∃ (α β c : ℝ) (N₀ : ℕ), 0 < α ∧ 0 < β ∧ 0 < c ∧
    ∀ {n : ℕ}, N₀ ≤ n → ∀ {ε : ℝ},
      1 / (2 : ℝ) ^ (α * (n : ℝ)) < ε → ε < β →
      c * Real.sqrt ((n : ℝ) * Real.logb 2 (1 / ε)) ≤
        (min (twoSidedProbDegree (1 / 10) ε (Cslib.majority n))
          (twoSidedProbDegree ε (1 / 10) (Cslib.majority n)) : ℝ) := by
  refine ⟨1 / 30, (1 / 3 : ℝ) ^ 9, 1 / 80, 400, by norm_num, by positivity, by norm_num, ?_⟩
  intro n hn ε hlo hhi
  have hfalse := lemma16_one_side false hn hlo hhi
  have htrue := lemma16_one_side true hn hlo hhi
  simp only [Bool.false_eq_true, ↓reduceIte] at hfalse htrue
  exact le_min hfalse htrue

/-! ### Theorem 12: Exponential lower bound for depth-`d` `AC⁰[⊕]` circuits computing Majority -/

private noncomputable def padCircuit {n : ℕ} (C : AC0ParityCircuit n) (m : ℕ) :
    AC0ParityCircuit n where
  size := C.size + m
  gates k :=
    if hk : k.val < C.size then C.gates ⟨k.val, hk⟩
    else .compl (.const false)
  output := C.output.castLE (Nat.le_add_right C.size m)

private lemma padCircuit_gateVal {n : ℕ} (C : AC0ParityCircuit n) (m : ℕ) (x : BitString n)
    (k : Fin C.size) :
    (padCircuit C m).gateVal x ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩ =
      C.gateVal x k := by
  have hrec : ∀ t : ℕ, ∀ hk : t < C.size,
      (padCircuit C m).gateVal x ⟨t, Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)⟩ =
        C.gateVal x ⟨t, hk⟩ := fun t ↦ by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro hk
      rw [ModPCircuit.gateVal_eq, ModPCircuit.gateVal_eq]
      simp only [padCircuit, hk, ↓reduceDIte]
      congr 1; funext j; exact ih j.val j.isLt (Nat.lt_trans j.isLt hk)
  exact hrec k.val k.isLt

private lemma padCircuit_eval {n : ℕ} (C : AC0ParityCircuit n) (m : ℕ) (x : BitString n) :
    (padCircuit C m).eval x = C.eval x := by
  rw [ModPCircuit.eval_def, ModPCircuit.eval_def]
  simp only [padCircuit, Wire.evalVal_castLE]
  congr 1; funext j; exact padCircuit_gateVal C m x j

private lemma padCircuit_gateAltDepth {n : ℕ} (C : AC0ParityCircuit n) (m : ℕ) (k : Fin C.size) :
    (padCircuit C m).gateAltDepth ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩ =
      C.gateAltDepth k := by
  have hrec : ∀ t : ℕ, ∀ hk : t < C.size,
      (padCircuit C m).gateAltDepth ⟨t, Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)⟩ =
        C.gateAltDepth ⟨t, hk⟩ := fun t ↦ by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro hk
      rw [ModPCircuit.gateAltDepth_eq, ModPCircuit.gateAltDepth_eq]
      simp only [padCircuit, hk, ↓reduceDIte]
      congr 1; funext j; exact ih j.val j.isLt (Nat.lt_trans j.isLt hk)
  exact hrec k.val k.isLt

private lemma padCircuit_altDepth {n : ℕ} (C : AC0ParityCircuit n) (m : ℕ) :
    (padCircuit C m).altDepth = C.altDepth := by
  rw [ModPCircuit.altDepth_def, ModPCircuit.altDepth_def]
  simp only [padCircuit, Wire.depthVal_castLE]
  congr 1; funext j; exact padCircuit_gateAltDepth C m j

/-- **Theorem 12.** For every integer `d ≥ 2`, there exist constants `c > 0` and `N₀ : ℕ` such
that every `AC⁰[⊕]` circuit `C` on `n ≥ N₀` inputs of alternating depth at most `d` computing
`Cslib.majority n` has size at least `exp (c * n ^ (1 / (2 * d - 3)))`. -/
theorem theorem12 (d : ℕ) (hd : 2 ≤ d) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
      ∀ {n : ℕ}, N₀ ≤ n → ∀ C : AC0ParityCircuit n,
        C.altDepth ≤ d →
        (∀ x : BitString n, C.eval x = Cslib.majority n x) →
        Real.exp (c * (n : ℝ) ^ (1 / (2 * (d : ℝ) - 3))) ≤ (C.size : ℝ) := by
  obtain ⟨C₀, K, hC₀, hK, hcor15⟩ := corollary15
  obtain ⟨α, β, c₁, N₁, hα, hβ, hc₁, hlem16⟩ := lemma16
  set M₀ : ℕ := max 2 (Nat.ceil (2 / β) + 1)
  have hM₀_ge2 : 2 ≤ M₀ := le_max_left _ _
  have hM₀_gt : 2 / β < (M₀ : ℝ) := by
    have h1 : (Nat.ceil (2 / β) : ℝ) < (M₀ : ℝ) := by
      have : Nat.ceil (2 / β) < M₀ := by omega
      exact_mod_cast this
    exact lt_of_le_of_lt (Nat.le_ceil _) h1
  set p : ℝ := 1 / (2 * (d : ℝ) - 3)
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2d3_ge1 : (1 : ℝ) ≤ 2 * (d : ℝ) - 3 := by linarith
  have h2d3_pos : (0 : ℝ) < 2 * (d : ℝ) - 3 := by linarith
  have hp_pos : 0 < p := one_div_pos.mpr h2d3_pos
  have hp_le1 : p ≤ 1 := div_le_one_of_le₀ h2d3_ge1 h2d3_pos.le
  set A : ℝ := c₁ ^ 2 / (C₀ ^ 2 * K ^ (2 * (d - 1)))
  have hA_pos : 0 < A := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := min (α * Real.log 2) (Real.log 2 * A ^ p)
  have hc_pos : 0 < c := lt_min (by positivity) (mul_pos hlog2_pos (Real.rpow_pos_of_pos hA_pos p))
  set B : ℝ := max 1 (Real.log (2 * (M₀ : ℝ)) / c)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set N₂ : ℕ := Nat.ceil (B ^ (2 * d - 3)) + 1
  refine ⟨c, max N₁ (max 1 N₂), hc_pos, ?_⟩
  intro n hn C hdepth heval
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hbound : ∀ C' : AC0ParityCircuit n, C'.altDepth ≤ d →
      (∀ x : BitString n, C'.eval x = Cslib.majority n x) → M₀ ≤ C'.size →
      Real.exp (c * (n : ℝ) ^ p) ≤ (C'.size : ℝ) := by
    intro C' hdep' hev' hsz'
    set s : ℝ := (C'.size : ℝ)
    have hs_geM : (M₀ : ℝ) ≤ s := by dsimp only [s]; exact_mod_cast hsz'
    have hs_ge2 : 2 ≤ C'.size := le_trans hM₀_ge2 hsz'
    have hs_pos : 0 < s := by
      have : (2 : ℝ) ≤ s := by dsimp only [s]; exact_mod_cast hs_ge2
      linarith
    have hinv_lt : 1 / s < β := by
      rw [div_lt_iff₀ hs_pos]
      have h1 : 2 < (M₀ : ℝ) * β := (div_lt_iff₀ hβ).mp hM₀_gt
      nlinarith
    by_cases hbig : 1 / s ≤ 1 / (2 : ℝ) ^ (α * (n : ℝ))
    · have hs_exp : (2 : ℝ) ^ (α * (n : ℝ)) ≤ s := by
        rwa [one_div_le_one_div hs_pos (Real.rpow_pos_of_pos (by norm_num) _)] at hbig
      have hnp_le : (n : ℝ) ^ p ≤ (n : ℝ) := by
        have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        calc (n : ℝ) ^ p ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_r hp_le1
          _ = (n : ℝ) := Real.rpow_one _
      have hexp_le : Real.exp (c * (n : ℝ) ^ p) ≤ (2 : ℝ) ^ (α * (n : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        refine Real.exp_le_exp.mpr ?_
        have hc1 : c ≤ α * Real.log 2 := min_le_left _ _
        nlinarith [mul_le_mul_of_nonneg_left hnp_le hc_pos.le,
          mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg (α := ℝ) n)]
      exact hexp_le.trans hs_exp
    · push Not at hbig
      have hlb := hlem16 hn1 hbig hinv_lt
      have hub := hcor15 (show 1 ≤ d by omega) C' hdep' hs_ge2 (c := 1) le_rfl
      have hev_eq : C'.eval = Cslib.majority n := funext hev'
      rw [hev_eq, Real.rpow_one, mul_one] at hub
      rw [one_div_one_div] at hlb
      have hcomb : c₁ * Real.sqrt ((n : ℝ) * Real.logb 2 s) ≤
          C₀ * (K * Real.logb 2 s) ^ (d - 1) := hlb.trans hub
      set L : ℝ := Real.logb 2 s
      have hL_ge1 : 1 ≤ L := by
        rw [show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one (by norm_num)).symm]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
          (by dsimp only [s]; exact_mod_cast hs_ge2)
      have hL_pos : 0 < L := by linarith
      have hsq := pow_le_pow_left₀ (by positivity) hcomb 2
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, ← pow_mul, mul_comm (d - 1) 2,
        mul_pow] at hsq
      have hexp_nat : 2 * (d - 1) = (2 * d - 3) + 1 := by omega
      have hL_pow : L ^ (2 * (d - 1)) = L ^ (2 * d - 3) * L := by rw [hexp_nat, pow_succ]
      rw [hL_pow] at hsq
      have hAn : A * (n : ℝ) ≤ L ^ (2 * d - 3) := by
        have hden_pos : 0 < C₀ ^ 2 * K ^ (2 * (d - 1)) := by positivity
        have hdiv : c₁ ^ 2 * (n : ℝ) ≤ C₀ ^ 2 * K ^ (2 * (d - 1)) * L ^ (2 * d - 3) := by
          have hmul : c₁ ^ 2 * (n : ℝ) * L ≤
              (C₀ ^ 2 * K ^ (2 * (d - 1)) * L ^ (2 * d - 3)) * L := by linarith
          exact le_of_mul_le_mul_right hmul hL_pos
        dsimp only [A]; rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]; linarith
      have hL_rpow : (A * (n : ℝ)) ^ p ≤ L := by
        have hcast_exp : ((2 * d - 3 : ℕ) : ℝ) = 2 * (d : ℝ) - 3 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have h1 : (A * (n : ℝ)) ^ p ≤ (L ^ (2 * d - 3)) ^ p :=
          Real.rpow_le_rpow (by positivity) hAn hp_pos.le
        rw [← Real.rpow_natCast L (2 * d - 3), ← Real.rpow_mul hL_pos.le, hcast_exp,
          mul_one_div_cancel h2d3_pos.ne', Real.rpow_one] at h1
        exact h1
      rw [Real.mul_rpow hA_pos.le (Nat.cast_nonneg n)] at hL_rpow
      have hlog_le : c * (n : ℝ) ^ p ≤ Real.log s := by
        have hc2 : c ≤ Real.log 2 * A ^ p := min_le_right _ _
        have hLs : Real.log 2 * L = Real.log s := by
          dsimp only [L]; rw [Real.logb, mul_div_cancel₀ _ hlog2_pos.ne']
        calc c * (n : ℝ) ^ p ≤ (Real.log 2 * A ^ p) * (n : ℝ) ^ p :=
              mul_le_mul_of_nonneg_right hc2 (Real.rpow_nonneg (Nat.cast_nonneg n) p)
          _ = Real.log 2 * (A ^ p * (n : ℝ) ^ p) := by ring
          _ ≤ Real.log 2 * L := mul_le_mul_of_nonneg_left hL_rpow hlog2_pos.le
          _ = Real.log s := hLs
      calc Real.exp (c * (n : ℝ) ^ p) ≤ Real.exp (Real.log s) := Real.exp_le_exp.mpr hlog_le
        _ = s := Real.exp_log hs_pos
  by_cases hsz : M₀ ≤ C.size
  · exact hbound C hdepth heval hsz
  · exfalso
    push Not at hsz
    let C' := padCircuit C M₀
    have hC'_bound := hbound C' (by rw [padCircuit_altDepth]; exact hdepth)
      (fun x ↦ by rw [padCircuit_eval]; exact heval x) (Nat.le_add_left M₀ C.size)
    have hC'_lt : (C'.size : ℝ) < 2 * (M₀ : ℝ) := by
      have hlt_nat : C'.size < 2 * M₀ := by dsimp only [C', padCircuit]; omega
      exact_mod_cast hlt_nat
    have hB_le : B ≤ (n : ℝ) ^ p := by
      have hcast_exp : ((2 * d - 3 : ℕ) : ℝ) = 2 * (d : ℝ) - 3 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hn_ge : B ^ (2 * d - 3) ≤ (n : ℝ) := by
        have h1 : (Nat.ceil (B ^ (2 * d - 3)) : ℝ) ≤ (n : ℝ) := by
          have : Nat.ceil (B ^ (2 * d - 3)) ≤ n := by omega
          exact_mod_cast this
        exact (Nat.le_ceil _).trans h1
      have hpow := Real.rpow_le_rpow (by positivity) hn_ge hp_pos.le
      rwa [← Real.rpow_natCast B (2 * d - 3), ← Real.rpow_mul hB_pos.le, hcast_exp,
        mul_one_div_cancel h2d3_pos.ne', Real.rpow_one] at hpow
    have hexp_ge : 2 * (M₀ : ℝ) ≤ Real.exp (c * (n : ℝ) ^ p) := by
      have hlog_le : Real.log (2 * (M₀ : ℝ)) ≤ c * (n : ℝ) ^ p := by
        have h1 : Real.log (2 * (M₀ : ℝ)) ≤ (n : ℝ) ^ p * c :=
          (div_le_iff₀ hc_pos).mp ((le_max_right _ _).trans hB_le)
        linarith
      calc 2 * (M₀ : ℝ) = Real.exp (Real.log (2 * (M₀ : ℝ))) :=
            (Real.exp_log (by
              have : (2 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_ge2
              linarith)).symm
        _ ≤ Real.exp (c * (n : ℝ) ^ p) := Real.exp_le_exp.mpr hlog_le
    linarith

end Papers.lipics_ccc_2019_23

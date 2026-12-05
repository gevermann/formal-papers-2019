module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shima Bab Hadiashar, Ashwin Nayak, "On the
   Entanglement Cost of One-Shot Compression", arXiv:1905.02110,
   https://arxiv.org/abs/1905.02110, DOI: https://doi.org/10.22331/q-2020-06-25-286. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_02110.Defs
public import Papers.arxiv_1905_02110.Preliminaries

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Entanglement-Assisted Compression Upper Bound (Proposition 3.4)

Proves Proposition 3.4 directly under standard Lean axioms by constructing an
explicit one-way entanglement-assisted compression protocol for any `JrsEnsemble k m n` via
rejection sampling on `N = ⌈k ln(2/ε)⌉ + 1` shared copies of the maximally entangled state `|Φ_m⟩`
together with Weyl–Heisenberg superdense coding of the successful copy index.

## Main results

* `prop_3_4_upper_bound`: Proposition 3.4, existence of an
  entanglement-assisted one-way protocol with average trace-distance error at most `ε` and
  communication cost at most `(1/2) log₂ k + (1/2) log₂(max 2 (ln(2/ε))) + 2`.
-/

public section

namespace Papers.arxiv_1905_02110

open Matrix Cslib.Quantum
open scoped ComplexOrder MatrixOrder

/-! ### Weyl–Heisenberg Superdense Coding Unitaries -/

/-- Weyl–Heisenberg generalized Pauli operator `W(a, b) = X^a Z^b` on `ℂ^d`. -/
private noncomputable def weylHeisenberg (d : ℕ) (_hd : 0 < d) (ab : Fin d × Fin d) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun c₁ c₂ ↦
    if c₁.val = (ab.1.val + c₂.val) % d then
      Complex.exp ((2 * Real.pi * Complex.I * ((ab.2.val * c₂.val : ℕ) : ℂ)) / (d : ℂ))
    else 0

private lemma weylHeisenberg_unitary {d : ℕ} (hd : 0 < d) (ab : Fin d × Fin d) :
    (weylHeisenberg d hd ab)ᴴ * weylHeisenberg d hd ab = 1 := by
  ext c₁ c₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, weylHeisenberg, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single ⟨(ab.1.val + c₁.val) % d, Nat.mod_lt _ hd⟩]
  · simp only [↓reduceIte]
    by_cases hc : c₁ = c₂
    · subst hc
      simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj]
      rw [← Complex.exp_add]
      have hzero : (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I * ↑(ab.2.val * c₁.val) / ↑d) +
          2 * ↑Real.pi * Complex.I * ↑(ab.2.val * c₁.val) / ↑d = 0 := by
        simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal]; ring
      rw [hzero, Complex.exp_zero]
    · have hne : (ab.1.val + c₁.val) % d ≠ (ab.1.val + c₂.val) % d := by
        intro heq
        apply hc
        apply Fin.ext
        have h1 : (ab.1.val + c₁.val) % d = (ab.1.val + c₂.val) % d := heq
        have h2 := congrArg (fun z ↦ (d - ab.1.val % d + z) % d) h1
        have hcalc : ∀ t : Fin d, (d - ab.1.val % d + (ab.1.val + t.val) % d) % d = t.val := by
          intro t
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_assoc,
            show d - ab.1.val % d + ab.1.val = d + (ab.1.val - ab.1.val % d) by
              have := Nat.mod_le ab.1.val d; omega]
          have hdvd : d ∣ ab.1.val - ab.1.val % d := by
            have := Nat.div_add_mod ab.1.val d
            refine ⟨ab.1.val / d, ?_⟩
            omega
          obtain ⟨q, hq⟩ := hdvd
          rw [hq, show d + d * q + t.val = t.val + d * (1 + q) by ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt]
        rw [hcalc c₁, hcalc c₂] at h2
        exact h2
      simp [hc, hne]
  · intro x _ hx
    have : x.val ≠ (ab.1.val + c₁.val) % d := fun h ↦ hx (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Orthogonality of the Weyl–Heisenberg basis:
`∑_{c₁, c₂} star (W(a,b) c₁ c₂) * W(a',b') c₁ c₂ = d * δ_{(a,b),(a',b')}`. -/
private lemma weylHeisenberg_orth {d : ℕ} (hd : 0 < d) (ab ab' : Fin d × Fin d) :
    (∑ c₁ : Fin d, ∑ c₂ : Fin d,
      star (weylHeisenberg d hd ab c₁ c₂) * weylHeisenberg d hd ab' c₁ c₂) =
      if ab = ab' then (d : ℂ) else 0 := by
  have h1 : ∀ c₂ : Fin d,
      (∑ c₁ : Fin d, star (weylHeisenberg d hd ab c₁ c₂) * weylHeisenberg d hd ab' c₁ c₂) =
      if ab.1 = ab'.1 then
        Complex.exp ((2 * Real.pi * Complex.I *
          (((ab'.2.val : ℤ) - (ab.2.val : ℤ)) * (c₂.val : ℤ) : ℤ)) / (d : ℂ))
      else 0 := by
    intro c₂
    simp only [weylHeisenberg, Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨(ab.1.val + c₂.val) % d, Nat.mod_lt _ hd⟩]
    · simp only [↓reduceIte]
      by_cases ha : ab.1 = ab'.1
      · rw [ha]
        simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        congr 1
        simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          Complex.conj_natCast, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Nat.cast_mul]
        ring
      · have hne : (ab.1.val + c₂.val) % d ≠ (ab'.1.val + c₂.val) % d := by
          intro heq
          apply ha
          apply Fin.ext
          have hcalc : ∀ a : Fin d, (d - c₂.val + (a.val + c₂.val) % d) % d = a.val := by
            intro a
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show d - c₂.val + (a.val + c₂.val) = a.val + d by have := c₂.isLt; omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
          have := congrArg (fun z ↦ (d - c₂.val + z) % d) heq
          rw [hcalc ab.1, hcalc ab'.1] at this
          exact this
        simp [ha, hne]
    · intro x _ hx
      have : x.val ≠ (ab.1.val + c₂.val) % d := fun h ↦ hx (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_comm]
  simp_rw [h1]
  by_cases ha : ab.1 = ab'.1
  · simp only [ha, ↓reduceIte]
    by_cases hb : ab.2 = ab'.2
    · have hab : ab = ab' := Prod.ext ha hb
      simp [hab]
    · have hab : ab ≠ ab' := fun h ↦ hb (congrArg Prod.snd h)
      simp only [hab, ↓reduceIte]
      -- Geometric sum of non-trivial `d`-th root of unity equals `0`.
      let ζ : ℂ := Complex.exp ((2 * Real.pi * Complex.I *
        ((ab'.2.val : ℤ) - (ab.2.val : ℤ) : ℤ)) / (d : ℂ))
      have hterm : ∀ c₂ : Fin d,
          Complex.exp ((2 * Real.pi * Complex.I *
            (((ab'.2.val : ℤ) - (ab.2.val : ℤ)) * (c₂.val : ℤ) : ℤ)) / (d : ℂ)) =
          ζ ^ c₂.val := by
        intro c₂
        simp only [ζ, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      simp_rw [hterm]
      have hζ_ne : ζ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
        have hmul : ((ab'.2.val : ℤ) - (ab.2.val : ℤ) : ℂ) = (k : ℂ) * (d : ℂ) := by
          have := congrArg (· * (d : ℂ)) hk
          simp only [div_mul_cancel₀ _ hd0] at this
          have hcancel : (2 * Real.pi * Complex.I) * ((ab'.2.val : ℤ) - (ab.2.val : ℤ) : ℂ) =
              (2 * Real.pi * Complex.I) * ((k : ℂ) * (d : ℂ)) := by
            push_cast at this ⊢; linear_combination this
          exact mul_left_cancel₀ hpi hcancel
        have hint : (ab'.2.val : ℤ) - (ab.2.val : ℤ) = k * (d : ℤ) := by
          exact_mod_cast hmul
        have hlt1 : -(d : ℤ) < (ab'.2.val : ℤ) - (ab.2.val : ℤ) := by
          have := ab'.2.isLt; have := ab.2.isLt; omega
        have hlt2 : (ab'.2.val : ℤ) - (ab.2.val : ℤ) < (d : ℤ) := by
          have := ab'.2.isLt; have := ab.2.isLt; omega
        have hk0 : k = 0 := by
          by_cases hkpos : 0 < k
          · have : (d : ℤ) ≤ k * (d : ℤ) := le_mul_of_one_le_left (by omega) hkpos; omega
          · by_cases hkneg : k < 0
            · have : k * (d : ℤ) ≤ -(d : ℤ) := by nlinarith
              omega
            · omega
        rw [hk0, zero_mul] at hint
        exact hb (Fin.ext (by omega))
      have hζ_pow : ζ ^ d = 1 := by
        simp only [ζ, ← Complex.exp_nat_mul]
        have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
        have harg : (d : ℂ) * (2 * Real.pi * Complex.I *
            ((ab'.2.val : ℤ) - (ab.2.val : ℤ) : ℤ) / (d : ℂ)) =
            (((ab'.2.val : ℤ) - (ab.2.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          field_simp [hd0]
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      have hsum_geom : (∑ c₂ : Fin d, ζ ^ c₂.val) * (ζ - 1) = 0 := by
        have hgeom := geom_sum_mul ζ d
        rw [Fin.sum_univ_eq_sum_range (fun n ↦ ζ ^ n), hgeom, hζ_pow, sub_self]
      exact (mul_eq_zero.mp hsum_geom).resolve_right (sub_ne_zero.mpr hζ_ne)
  · have hab : ab ≠ ab' := fun h ↦ ha (congrArg Prod.fst h)
    simp [ha, hab]

/-! ### Coherent Rejection-Sampling Projections on `N` Copies -/

/-- Orthogonal projection `R_t` for rejection sampling on `N = N' + 1` copies of `ℂ^m`:
for `t < N' + 1`, applies `Q = 1 - P` on copies `< t`, `P` on copy `t`, and `1` on copies `> t`;
for `t = N' + 1`, applies `Q` on all `N' + 1` copies. -/
private noncomputable def rejectionProj (m N' : ℕ) (P : Matrix (Fin m) (Fin m) ℂ)
    (t : Fin (N' + 2)) : Matrix (Fin (N' + 1) → Fin m) (Fin (N' + 1) → Fin m) ℂ :=
  Matrix.of fun x y ↦
    if t.val < N' + 1 then
      ∏ s : Fin (N' + 1),
        if s.val < t.val then ((1 : Matrix (Fin m) (Fin m) ℂ) - P) (x s) (y s)
        else if s.val = t.val then P (x s) (y s)
        else (1 : Matrix (Fin m) (Fin m) ℂ) (x s) (y s)
    else
      ∏ s : Fin (N' + 1), ((1 : Matrix (Fin m) (Fin m) ℂ) - P) (x s) (y s)

/-- Helper: matrix multiplication of entrywise tensor-product matrices `∏_s A_s` is
`∏_s (A_s * B_s)`. -/
private lemma prod_matrix_mul {m N : ℕ} (A B : Fin N → Matrix (Fin m) (Fin m) ℂ)
    (x z : Fin N → Fin m) :
    (∑ y : Fin N → Fin m, (∏ s : Fin N, A s (x s) (y s)) * (∏ s : Fin N, B s (y s) (z s))) =
      ∏ s : Fin N, (A s * B s) (x s) (z s) := by
  simp_rw [← Finset.prod_mul_distrib, Matrix.mul_apply]
  exact (Fintype.prod_sum (fun s y ↦ A s (x s) y * B s y (z s))).symm

private lemma rejectionProj_herm {m N' : ℕ} {P : Matrix (Fin m) (Fin m) ℂ} (hPh : Pᴴ = P)
    (t : Fin (N' + 2)) : (rejectionProj m N' P t)ᴴ = rejectionProj m N' P t := by
  have hQh : ((1 : Matrix (Fin m) (Fin m) ℂ) - P)ᴴ = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
  ext x y
  simp only [Matrix.conjTranspose_apply, rejectionProj, Matrix.of_apply]
  split_ifs
  · rw [star_prod]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    split_ifs
    · exact congrFun (congrFun hQh (x s)) (y s)
    · exact congrFun (congrFun hPh (x s)) (y s)
    · simp [Matrix.one_apply, eq_comm]
  · rw [star_prod]
    refine Finset.prod_congr rfl fun s _ ↦ congrFun (congrFun hQh (x s)) (y s)

private lemma rejectionProj_idem {m N' : ℕ} {P : Matrix (Fin m) (Fin m) ℂ} (hP : P * P = P)
    (t : Fin (N' + 2)) :
    rejectionProj m N' P t * rejectionProj m N' P t = rejectionProj m N' P t := by
  have hQ : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hP]; abel
  ext x z
  simp only [Matrix.mul_apply, rejectionProj, Matrix.of_apply]
  split_ifs with ht
  · let A : Fin (N' + 1) → Matrix (Fin m) (Fin m) ℂ := fun s ↦
      if s.val < t.val then 1 - P else if s.val = t.val then P else 1
    have hA_eq : ∀ u v : Fin (N' + 1) → Fin m,
        (∏ s : Fin (N' + 1),
          if s.val < t.val then ((1 : Matrix (Fin m) (Fin m) ℂ) - P) (u s) (v s)
          else if s.val = t.val then P (u s) (v s)
          else (1 : Matrix (Fin m) (Fin m) ℂ) (u s) (v s)) =
        ∏ s : Fin (N' + 1), A s (u s) (v s) := fun u v ↦
      Finset.prod_congr rfl fun s _ ↦ by simp only [A]; split_ifs <;> rfl
    simp_rw [hA_eq]
    rw [prod_matrix_mul]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    simp only [A]
    split_ifs
    · exact congrFun (congrFun hQ (x s)) (z s)
    · exact congrFun (congrFun hP (x s)) (z s)
    · simp
  · rw [prod_matrix_mul (fun _ ↦ 1 - P) (fun _ ↦ 1 - P)]
    refine Finset.prod_congr rfl fun s _ ↦ congrFun (congrFun hQ (x s)) (z s)

private lemma sum_rejectionProj {m N' : ℕ} (P : Matrix (Fin m) (Fin m) ℂ) :
    ∑ t : Fin (N' + 2), rejectionProj m N' P t = 1 := by
  ext x y
  simp only [Matrix.sum_apply, rejectionProj, Matrix.of_apply, Matrix.one_apply]
  have hgen : ∀ (n : ℕ) (p q d : Fin n → ℂ), (∀ s, p s + q s = d s) →
      (∑ t : Fin n, (∏ s : Fin n, if s.val < t.val then q s else if s.val =
        t.val then p s else d s)) +
      (∏ s : Fin n, q s) = ∏ s : Fin n, d s := by
    intro n
    induction n with
    | zero => intro p q d _; simp
    | succ n ih =>
      intro p q d hpd
      rw [Fin.sum_univ_succ]
      have ht0 : (∏ s : Fin (n + 1),
          if s.val < (0 : Fin (n + 1)).val then q s
          else if s.val = (0 : Fin (n + 1)).val then p s else d s) =
          p 0 * ∏ s : Fin n, d s.succ := by
        rw [Fin.prod_univ_succ]
        simp
      have htsucc : ∀ t : Fin n,
          (∏ s : Fin (n + 1),
            if s.val < t.succ.val then q s else if s.val = t.succ.val then p s else d s) =
          q 0 * ∏ s : Fin n,
            if s.val < t.val then q s.succ else if s.val = t.val then p s.succ else d s.succ := by
        intro t
        rw [Fin.prod_univ_succ]
        simp [Fin.val_succ]
      rw [ht0]
      simp_rw [htsucc]
      rw [← Finset.mul_sum, Fin.prod_univ_succ, Fin.prod_univ_succ]
      have hih := ih (fun s ↦ p s.succ) (fun s ↦ q s.succ) (fun s ↦ d s.succ) (fun s ↦ hpd s.succ)
      calc (p 0 * ∏ s : Fin n, d s.succ +
            q 0 * ∑ t : Fin n, ∏ s : Fin n,
              (if s.val < t.val then q s.succ else if s.val = t.val then p s.succ else d s.succ)) +
            q 0 * ∏ s : Fin n, q s.succ
          = p 0 * ∏ s : Fin n, d s.succ +
            q 0 * ((∑ t : Fin n, ∏ s : Fin n,
              (if s.val < t.val then q s.succ else if s.val = t.val then p s.succ else d s.succ)) +
              ∏ s : Fin n, q s.succ) := by ring
        _ = p 0 * ∏ s : Fin n, d s.succ + q 0 * ∏ s : Fin n, d s.succ := by rw [hih]
        _ = (p 0 + q 0) * ∏ s : Fin n, d s.succ := by ring
        _ = d 0 * ∏ s : Fin n, d s.succ := by rw [hpd 0]
  rw [Fin.sum_univ_castSucc]
  have h := hgen (N' + 1) (fun s ↦ P (x s) (y s))
    (fun s ↦ ((1 : Matrix (Fin m) (Fin m) ℂ) - P) (x s) (y s))
    (fun s ↦ (1 : Matrix (Fin m) (Fin m) ℂ) (x s) (y s))
    (fun s ↦ by simp)
  have hmatch : (∑ i : Fin (N' + 1), rejectionProj m N' P i.castSucc x y) +
      rejectionProj m N' P (Fin.last (N' + 1)) x y =
      ∏ s : Fin (N' + 1), (1 : Matrix (Fin m) (Fin m) ℂ) (x s) (y s) := by
    rw [← h]
    congr 1
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [rejectionProj, Matrix.of_apply, Fin.val_castSucc, t.isLt, ↓reduceIte]
    · simp only [rejectionProj, Matrix.of_apply, Fin.val_last, lt_self_iff_false, ↓reduceIte]
  simp only [rejectionProj, Matrix.of_apply, Matrix.one_apply] at hmatch
  rw [hmatch]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ s : Fin (N' + 1), x s ≠ y s := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨s₀, hs₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀])

/-! ### Helper Bounds for Proposition 3.4 -/

/-- Step C of Proposition 3.4: if a density matrix `out` satisfies the exact rejection-sampling
output formula, then `‖ρ - out‖_tr ≤ ε`. -/
private lemma upperBound_error_le {k m n N' : ℕ} (E : JrsEnsemble k m n)
    (i : Fin (n / k)) (j : Fin k) {ε : ℝ} (hε : 0 < ε)
    (hN' : (k : ℝ) * Real.log (2 / ε) ≤ (N' : ℝ))
    {out : Matrix (Fin m) (Fin m) ℂ}
    (hout_eq : out =
      ((1 - (1 - 1 / (k : ℝ)) ^ (N' + 1) : ℝ) : ℂ) • E.state i j +
      ((((1 - 1 / (k : ℝ)) ^ N' / (m : ℝ)) : ℝ) : ℂ) • (1 - E.supportProj i j)) :
    (E.state i j - out).traceNorm ≤ ε := by
  let N := N' + 1
  let M_p := E.supportProj i j
  let Q_p := (1 : Matrix (Fin m) (Fin m) ℂ) - M_p
  have hdiff : E.state i j - out =
      (((1 - 1 / (k : ℝ)) ^ N : ℝ) : ℂ) • E.state i j -
      ((((1 - 1 / (k : ℝ)) ^ N' / (m : ℝ)) : ℝ) : ℂ) • Q_p := by
    rw [hout_eq]
    ext a b
    simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Q_p, M_p, N]
    ring
  have htn_psd : ∀ {A : Matrix (Fin m) (Fin m) ℂ}, A.PosSemidef → A.traceNorm = A.trace.re := by
    intro A hA
    unfold Matrix.traceNorm
    have hsq : CFC.sqrt (Aᴴ * A) = A := by
      have hAA : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
      rw [hA.isHermitian.eq] at hAA ⊢
      exact (CFC.sqrt_eq_iff (A * A) A hAA.nonneg hA.nonneg).mpr rfl
    rw [hsq]
  have hQ_psd : Q_p.PosSemidef := (E.isMeasurementOp_supportProj i j).one_sub_posSemidef
  have h1k_nn : 0 ≤ 1 - 1 / (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast E.k_pos
    rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr E.k_pos)]
    exact hk1
  have htn_le : (E.state i j - out).traceNorm ≤ 2 * (1 - 1 / (k : ℝ)) ^ N := by
    rw [hdiff]
    have htri := Matrix.traceNorm_add_le
      ((((1 - 1 / (k : ℝ)) ^ N : ℝ) : ℂ) • E.state i j)
      (-((((1 - 1 / (k : ℝ)) ^ N' / (m : ℝ) : ℝ) : ℂ) • Q_p))
    rw [sub_eq_add_neg]
    refine htri.trans ?_
    rw [Matrix.traceNorm_neg, Matrix.traceNorm_smul, Matrix.traceNorm_smul,
      htn_psd (E.isDensityMatrix_state i j).posSemidef, htn_psd hQ_psd,
      (E.isDensityMatrix_state i j).trace_eq_one, Complex.one_re, mul_one]
    have htr_Q_re : Q_p.trace.re = (m : ℝ) * (1 - 1 / (k : ℝ)) := by
      have htr_M : M_p.trace = ((m / k : ℕ) : ℂ) := E.trace_supportProj i j
      have hkm : ((m / k : ℕ) : ℝ) = (m : ℝ) / (k : ℝ) := by
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr E.k_pos.ne'
        have h1 : ((m / k : ℕ) : ℝ) * (k : ℝ) = (m : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel E.k_dvd_m
        exact eq_div_of_mul_eq hk0 h1
      simp only [Q_p, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htr_M,
        Complex.sub_re, Complex.natCast_re, hkm]
      ring
    rw [htr_Q_re, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg h1k_nn N),
      Real.norm_of_nonneg (div_nonneg (pow_nonneg h1k_nn N') (Nat.cast_nonneg m))]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr E.m_pos.ne'
    have hcalc : (1 - 1 / (k : ℝ)) ^ N' / (m : ℝ) * ((m : ℝ) * (1 - 1 / (k : ℝ))) =
        (1 - 1 / (k : ℝ)) ^ N := by
      simp only [N, pow_succ]; field_simp [hm0]
    linarith
  refine htn_le.trans ?_
  by_cases hε2 : 2 ≤ ε
  · have hpow1 : (1 - 1 / (k : ℝ)) ^ N ≤ 1 := pow_le_one₀ h1k_nn (by
      have : 0 ≤ 1 / (k : ℝ) := by positivity
      linarith)
    linarith
  · push Not at hε2
    have h1e : 1 - 1 / (k : ℝ) ≤ Real.exp (-(1 / (k : ℝ))) := by
      have := Real.add_one_le_exp (-(1 / (k : ℝ)))
      linarith
    have hpow_exp : (1 - 1 / (k : ℝ)) ^ N ≤ Real.exp (-(N : ℝ) / (k : ℝ)) := by
      calc (1 - 1 / (k : ℝ)) ^ N
          ≤ (Real.exp (-(1 / (k : ℝ)))) ^ N := pow_le_pow_left₀ h1k_nn h1e N
        _ = Real.exp ((N : ℝ) * -(1 / (k : ℝ))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-(N : ℝ) / (k : ℝ)) := by congr 1; ring
    have hN_ge : (k : ℝ) * Real.log (2 / ε) ≤ (N : ℝ) := by
      have h2 : (N' : ℝ) ≤ (N : ℝ) := by simp only [N]; push_cast; linarith
      linarith
    have hexp_le : Real.exp (-(N : ℝ) / (k : ℝ)) ≤ ε / 2 := by
      have hdiv : Real.log (2 / ε) ≤ (N : ℝ) / (k : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr E.k_pos), mul_comm]; exact hN_ge
      calc Real.exp (-(N : ℝ) / (k : ℝ))
          ≤ Real.exp (-Real.log (2 / ε)) :=
            Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hdiv)
        _ = (Real.exp (Real.log (2 / ε)))⁻¹ := Real.exp_neg _
        _ = (2 / ε)⁻¹ := by rw [Real.exp_log (div_pos (by norm_num) hε)]
        _ = ε / 2 := inv_div 2 ε
    linarith

/-- Communication cost arithmetic bound for Proposition 3.4. -/
private lemma upperBound_commCost_le {k : ℕ} (hk : 0 < k) {ε : ℝ} :
    Real.logb 2 ((Nat.ceil (Real.sqrt ((Nat.ceil ((k : ℝ) * Real.log (2 / ε)) + 2 : ℕ) : ℝ)) :
      ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * Real.logb 2 (k : ℝ) +
        (1 / 2 : ℝ) * Real.logb 2 (max 2 (Real.log (2 / ε))) + 2 := by
  let N' := Nat.ceil ((k : ℝ) * Real.log (2 / ε))
  let N := N' + 1
  let dM := Nat.ceil (Real.sqrt ((N + 1 : ℕ) : ℝ))
  have hdM_pos : 0 < dM := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hN_le : ((N + 1 : ℕ) : ℝ) ≤ 3 * (k : ℝ) * max 2 (Real.log (2 / ε)) := by
    have hmax2 : (2 : ℝ) ≤ max 2 (Real.log (2 / ε)) := le_max_left _ _
    have hmax_log : Real.log (2 / ε) ≤ max 2 (Real.log (2 / ε)) := le_max_right _ _
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hN'_le : (N' : ℝ) ≤ (k : ℝ) * max 2 (Real.log (2 / ε)) + 1 := by
      by_cases h0 : (k : ℝ) * Real.log (2 / ε) ≤ 0
      · have : N' = 0 := Nat.ceil_eq_zero.mpr h0
        rw [this, Nat.cast_zero]
        have : 0 ≤ (k : ℝ) * max 2 (Real.log (2 / ε)) := by positivity
        linarith
      · push Not at h0
        have hcl := Nat.ceil_lt_add_one (le_of_lt h0)
        have hmul : (k : ℝ) * Real.log (2 / ε) ≤ (k : ℝ) * max 2 (Real.log (2 / ε)) :=
          mul_le_mul_of_nonneg_left hmax_log (Nat.cast_nonneg k)
        linarith
    have hcast : ((N + 1 : ℕ) : ℝ) = (N' : ℝ) + 2 := by simp only [N]; push_cast; ring
    rw [hcast]
    have hkm2 : (2 : ℝ) ≤ (k : ℝ) * max 2 (Real.log (2 / ε)) := by nlinarith
    nlinarith only [hN'_le, hkm2]
  have hdM_le : (dM : ℝ) ≤ 4 * Real.sqrt (k : ℝ) * Real.sqrt (max 2 (Real.log (2 / ε))) := by
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) := by
      have h2 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
        have : 1 ≤ N + 1 := by omega
        exact_mod_cast this
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt h2
    have hcl : (dM : ℝ) ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (Real.sqrt_nonneg _))
    have h2s : (dM : ℝ) ≤ 2 * Real.sqrt ((N + 1 : ℕ) : ℝ) := by linarith
    have hsqrt_le : Real.sqrt ((N + 1 : ℕ) : ℝ) ≤
        Real.sqrt 3 * Real.sqrt (k : ℝ) * Real.sqrt (max 2 (Real.log (2 / ε))) := by
      calc Real.sqrt ((N + 1 : ℕ) : ℝ)
          ≤ Real.sqrt (3 * (k : ℝ) * max 2 (Real.log (2 / ε))) := Real.sqrt_le_sqrt hN_le
        _ = Real.sqrt (3 * (k : ℝ)) * Real.sqrt (max 2 (Real.log (2 / ε))) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt 3 * Real.sqrt (k : ℝ) * Real.sqrt (max 2 (Real.log (2 / ε))) := by
            rw [Real.sqrt_mul (by norm_num)]
    have hsqrt3 : Real.sqrt 3 ≤ 2 := by
      have : (3 : ℝ) ≤ 4 := by norm_num
      calc Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt this
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hprod_nn : 0 ≤ Real.sqrt (k : ℝ) * Real.sqrt (max 2 (Real.log (2 / ε))) := by positivity
    calc (dM : ℝ) ≤ 2 * Real.sqrt ((N + 1 : ℕ) : ℝ) := h2s
      _ ≤ 2 * (Real.sqrt 3 * Real.sqrt (k : ℝ) * Real.sqrt (max 2 (Real.log (2 / ε)))) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
      _ = (2 * Real.sqrt 3) * (Real.sqrt (k : ℝ) * Real.sqrt (max 2 (Real.log (2 / ε)))) := by ring
      _ ≤ 4 * (Real.sqrt (k : ℝ) * Real.sqrt (max 2 (Real.log (2 / ε)))) :=
          mul_le_mul_of_nonneg_right (by linarith) hprod_nn
      _ = 4 * Real.sqrt (k : ℝ) * Real.sqrt (max 2 (Real.log (2 / ε))) := by ring
  have hlog_mono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (Nat.cast_pos.mpr hdM_pos) hdM_le
  have hmax_pos : 0 < max 2 (Real.log (2 / ε)) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hk_pos' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlog_rhs :
      Real.logb 2 (4 * Real.sqrt (k : ℝ) * Real.sqrt (max 2 (Real.log (2 / ε)))) =
      (1 / 2 : ℝ) * Real.logb 2 (k : ℝ) +
        (1 / 2 : ℝ) * Real.logb 2 (max 2 (Real.log (2 / ε))) + 2 := by
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by norm_num) (by positivity),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.logb_rpow_eq_mul_logb_of_pos hk_pos',
      Real.logb_rpow_eq_mul_logb_of_pos hmax_pos]
    ring
  linarith

/-- Dual orthogonality of the Weyl–Heisenberg operators: summing over all `ab : Fin d × Fin d`
yields the Kronecker delta on `(c₁, c₂)`. -/
private lemma weylHeisenberg_dual_orth {d : ℕ} (hd : 0 < d) (c₁ c₁' c₂ c₂' : Fin d) :
    (∑ ab : Fin d × Fin d,
      ((d : ℝ)⁻¹ : ℂ) * (weylHeisenberg d hd ab c₁ c₁' *
        star (weylHeisenberg d hd ab c₂ c₂'))) =
    if (c₂, c₂') = (c₁, c₁') then (1 : ℂ) else 0 := by
  let Uwh : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    Matrix.of fun ab cc ↦ ((Real.sqrt (d : ℝ))⁻¹ : ℂ) * weylHeisenberg d hd ab cc.1 cc.2
  have hUwh : Uwh * Uwhᴴ = 1 := by
    ext ab₁ ab₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Uwh, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply]
    have h1 : ∀ a b : Fin d,
        ((Real.sqrt (d : ℝ))⁻¹ : ℂ) * weylHeisenberg d hd ab₁ a b *
          star (((Real.sqrt (d : ℝ))⁻¹ : ℂ) * weylHeisenberg d hd ab₂ a b) =
        ((d : ℝ)⁻¹ : ℂ) *
          (star (weylHeisenberg d hd ab₂ a b) * weylHeisenberg d hd ab₁ a b) := by
      intro a b
      simp only [star_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (d : ℝ) : ℂ))⁻¹ * ((Real.sqrt (d : ℝ) : ℂ))⁻¹ = ((d : ℂ))⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d)]
        push_cast; rfl
      calc ((Real.sqrt (d : ℝ) : ℂ))⁻¹ * weylHeisenberg d hd ab₁ a b *
            ((starRingEnd ℂ) (weylHeisenberg d hd ab₂ a b) * ((Real.sqrt (d : ℝ) : ℂ))⁻¹)
          = (((Real.sqrt (d : ℝ) : ℂ))⁻¹ * ((Real.sqrt (d : ℝ) : ℂ))⁻¹) *
            ((starRingEnd ℂ) (weylHeisenberg d hd ab₂ a b) * weylHeisenberg d hd ab₁ a b) := by
              ring
        _ = _ := by rw [hsq]; push_cast; rfl
    simp_rw [h1, ← Finset.mul_sum]
    rw [weylHeisenberg_orth hd ab₂ ab₁]
    by_cases h : ab₁ = ab₂
    · subst h
      simp only [↓reduceIte]
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      push_cast; exact inv_mul_cancel₀ hd0
    · simp [h, Ne.symm h]
  have hUwh' : Uwhᴴ * Uwh = 1 := mul_eq_one_comm.mp hUwh
  have hent := congrFun (congrFun hUwh' (c₂, c₂')) (c₁, c₁')
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Uwh, Matrix.of_apply,
    Matrix.one_apply] at hent
  rw [← hent]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  simp only [star_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal]
  have hsq : ((Real.sqrt (d : ℝ) : ℂ))⁻¹ * ((Real.sqrt (d : ℝ) : ℂ))⁻¹ = ((d : ℂ))⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d)]
    push_cast; rfl
  have hsq' : ((d : ℝ)⁻¹ : ℂ) = ((Real.sqrt (d : ℝ) : ℂ))⁻¹ * ((Real.sqrt (d : ℝ) : ℂ))⁻¹ := by
    rw [hsq]; push_cast; rfl
  rw [hsq']; ring

/-- Partial trace evaluation of `rejectionProj` at an accepted step `t : Fin (N' + 1)`. -/
private lemma rejectionProj_sum_lt {k m N' : ℕ} (hk : 0 < k) (hm : 0 < m) (hkm : k ∣ m)
    (M_p : Matrix (Fin m) (Fin m) ℂ)
    (htr_M : M_p.trace = ((m / k : ℕ) : ℂ)) (b₁ b₂ : Fin m) (t : Fin (N' + 1)) :
    (((m ^ (N' + 1) : ℕ) : ℝ)⁻¹ : ℂ) *
      (∑ y : Fin N' → Fin m,
        rejectionProj m N' M_p.transpose t.castSucc (t.insertNth b₂ y) (t.insertNth b₁ y)) =
    (((1 / (k : ℝ)) * (1 - 1 / (k : ℝ)) ^ t.val : ℝ) : ℂ) * (((k : ℂ) / (m : ℂ)) * M_p b₁ b₂) := by
  let P_tr := M_p.transpose
  let Q_p := (1 : Matrix (Fin m) (Fin m) ℂ) - M_p
  have htr_Q : Q_p.trace = ((m : ℝ) * (1 - 1 / (k : ℝ)) : ℂ) := by
    simp only [Q_p, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htr_M]
    have hkm' : ((m / k : ℕ) : ℂ) = (m : ℂ) / (k : ℂ) := by
      have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have h1 : ((m / k : ℕ) : ℂ) * (k : ℂ) = (m : ℂ) := by
        exact_mod_cast Nat.div_mul_cancel hkm
      exact eq_div_of_mul_eq hk0 h1
    rw [hkm']; push_cast; ring
  have hprod : ∀ y : Fin N' → Fin m,
      rejectionProj m N' M_p.transpose t.castSucc (t.insertNth b₂ y) (t.insertNth b₁ y) =
      M_p b₁ b₂ * ∏ r : Fin N',
        (if (t.succAbove r).val < t.val then Q_p (y r) (y r)
         else (1 : Matrix (Fin m) (Fin m) ℂ) (y r) (y r)) := by
    intro y
    simp only [rejectionProj, Matrix.of_apply, Fin.val_castSucc, t.isLt, ↓reduceIte]
    rw [Fin.prod_univ_succAbove _ t]
    simp only [Fin.insertNth_apply_same, lt_self_iff_false, ↓reduceIte,
      Fin.insertNth_apply_succAbove]
    congr 1
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hne : (t.succAbove r).val ≠ t.val := fun h ↦ Fin.succAbove_ne t r (Fin.ext h)
      simp only [hne, ↓reduceIte]
      split_ifs
      · simp [Q_p]
      · simp [Matrix.one_apply]
  simp_rw [hprod]
  rw [← Finset.mul_sum]
  have hps : (∑ y : Fin N' → Fin m, ∏ r : Fin N',
      if (t.succAbove r).val < t.val then Q_p (y r) (y r)
      else (1 : Matrix (Fin m) (Fin m) ℂ) (y r) (y r)) =
    ∏ r : Fin N', ∑ y : Fin m,
      if (t.succAbove r).val < t.val then Q_p y y
      else (1 : Matrix (Fin m) (Fin m) ℂ) y y :=
    (Fintype.prod_sum (fun r y ↦
      if (t.succAbove r).val < t.val then Q_p y y
      else (1 : Matrix (Fin m) (Fin m) ℂ) y y)).symm
  rw [hps]
  have hcard_lt : (Finset.univ.filter fun r : Fin N' ↦ (t.succAbove r).val < t.val).card =
      t.val := by
    have hbij : (Finset.univ.filter fun r : Fin N' ↦ (t.succAbove r).val < t.val) =
        (Finset.range t.val).attach.map
          ⟨fun x ↦ ⟨x.1, by have := Finset.mem_range.mp x.2; have := t.isLt; omega⟩,
            fun a b h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hr
        have hlt : r.val < t.val := by
          by_contra hge
          push Not at hge
          have hsucc : (t.succAbove r).val = r.val + 1 := by
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr hge)]; rfl
          omega
        refine ⟨r.val, hlt, Fin.ext rfl⟩
      · rintro ⟨x, hx, hxr⟩
        have hr_lt : r.val < t.val := by rw [← hxr]; exact hx
        have hsucc : (t.succAbove r).val = r.val := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr hr_lt)]; rfl
        omega
    rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
  have hprod_eval : (∏ r : Fin N', ∑ y : Fin m,
      if (t.succAbove r).val < t.val then Q_p y y else (1 : Matrix (Fin m) (Fin m) ℂ) y y) =
      ((m : ℂ) * (1 - 1 / (k : ℂ))) ^ t.val * (m : ℂ) ^ (N' - t.val) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun r : Fin N' ↦ (t.succAbove r).val < t.val)]
    have h1 : (∏ r ∈ Finset.univ.filter (fun r : Fin N' ↦ (t.succAbove r).val < t.val),
        ∑ y : Fin m, if (t.succAbove r).val < t.val then Q_p y y else
          (1 : Matrix (Fin m) (Fin m) ℂ) y y) =
        ((m : ℂ) * (1 - 1 / (k : ℂ))) ^ t.val := by
      calc _ = ∏ _r ∈ Finset.univ.filter (fun r : Fin N' ↦ (t.succAbove r).val < t.val),
            Q_p.trace := Finset.prod_congr rfl fun r hr ↦ by
              simp [(Finset.mem_filter.mp hr).2, Matrix.trace, Matrix.diag_apply]
        _ = (Q_p.trace) ^ t.val := by rw [Finset.prod_const, hcard_lt]
        _ = ((m : ℂ) * (1 - 1 / (k : ℂ))) ^ t.val := by rw [htr_Q]; push_cast; rfl
    have h2 : (∏ r ∈ Finset.univ.filter (fun r : Fin N' ↦ ¬((t.succAbove r).val < t.val)),
        ∑ y : Fin m, if (t.succAbove r).val < t.val then Q_p y y else
          (1 : Matrix (Fin m) (Fin m) ℂ) y y) = (m : ℂ) ^ (N' - t.val) := by
      have hcard_ge : (Finset.univ.filter fun r : Fin N' ↦
          ¬((t.succAbove r).val < t.val)).card = N' - t.val := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N')))
          (p := fun r ↦ (t.succAbove r).val < t.val)
        rw [hcard_lt, Finset.card_univ, Fintype.card_fin] at this
        omega
      calc _ = ∏ _r ∈ Finset.univ.filter (fun r : Fin N' ↦ ¬((t.succAbove r).val < t.val)),
            (m : ℂ) := Finset.prod_congr rfl fun r hr ↦ by
              simp [(Finset.mem_filter.mp hr).2]
        _ = (m : ℂ) ^ (N' - t.val) := by rw [Finset.prod_const, hcard_ge]
    rw [h1, h2]
  rw [hprod_eval]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hpow_m : (m : ℂ) ^ t.val * (m : ℂ) ^ (N' - t.val) = (m : ℂ) ^ N' := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ t.isLt)]
  push_cast
  rw [pow_succ', mul_pow, mul_assoc ((m : ℂ) ^ t.val), mul_comm ((1 - 1 / (k : ℂ)) ^ t.val),
    ← mul_assoc ((m : ℂ) ^ t.val), hpow_m]
  field_simp [hm0, hk0]

/-- Partial trace evaluation of `rejectionProj` at the failure step `Fin.last (N' + 1)`. -/
private lemma rejectionProj_sum_last {k m N' : ℕ} (hk : 0 < k) (hm : 0 < m) (hkm : k ∣ m)
    (M_p : Matrix (Fin m) (Fin m) ℂ)
    (htr_M : M_p.trace = ((m / k : ℕ) : ℂ)) (b₁ b₂ : Fin m) (t₀ : Fin (N' + 1)) :
    (((m ^ (N' + 1) : ℕ) : ℝ)⁻¹ : ℂ) *
      (∑ y : Fin N' → Fin m,
        rejectionProj m N' M_p.transpose (Fin.last (N' + 1))
          (t₀.insertNth b₂ y) (t₀.insertNth b₁ y)) =
    ((((1 - 1 / (k : ℝ)) ^ N' / (m : ℝ)) : ℝ) : ℂ) *
      ((1 : Matrix (Fin m) (Fin m) ℂ) - M_p) b₁ b₂ := by
  let P_tr := M_p.transpose
  let Q_p := (1 : Matrix (Fin m) (Fin m) ℂ) - M_p
  have htr_Q : Q_p.trace = ((m : ℝ) * (1 - 1 / (k : ℝ)) : ℂ) := by
    simp only [Q_p, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htr_M]
    have hkm' : ((m / k : ℕ) : ℂ) = (m : ℂ) / (k : ℂ) := by
      have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have h1 : ((m / k : ℕ) : ℂ) * (k : ℂ) = (m : ℂ) := by
        exact_mod_cast Nat.div_mul_cancel hkm
      exact eq_div_of_mul_eq hk0 h1
    rw [hkm']; push_cast; ring
  have hprod : ∀ y : Fin N' → Fin m,
      rejectionProj m N' M_p.transpose (Fin.last (N' + 1)) (t₀.insertNth b₂ y) (t₀.insertNth b₁ y) =
      Q_p b₁ b₂ * ∏ r : Fin N', Q_p (y r) (y r) := by
    intro y
    have hlt : ¬((Fin.last (N' + 1)).val < N' + 1) := by simp
    simp only [rejectionProj, Matrix.of_apply, hlt, ↓reduceIte]
    rw [Fin.prod_univ_succAbove _ t₀]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    congr 1
    · simp [Q_p, Matrix.one_apply, eq_comm]
  simp_rw [hprod]
  rw [← Finset.mul_sum]
  have hps : (∑ y : Fin N' → Fin m, ∏ r : Fin N', Q_p (y r) (y r)) =
      ∏ _r : Fin N', ∑ y : Fin m, Q_p y y :=
    (Fintype.prod_sum (fun (_r : Fin N') y ↦ Q_p y y)).symm
  rw [hps]
  have hprod_eval : (∏ _r : Fin N', ∑ y : Fin m, Q_p y y) =
      ((m : ℂ) * (1 - 1 / (k : ℂ))) ^ N' := by
    have h1 : ∀ _r : Fin N', ∑ y : Fin m, Q_p y y = (m : ℂ) * (1 - 1 / (k : ℂ)) := by
      intro _; simpa [Matrix.trace, Matrix.diag_apply] using htr_Q
    refine (Finset.prod_congr rfl fun r _ ↦ h1 r).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod_eval]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  push_cast
  rw [pow_succ', mul_pow]
  field_simp [hm0]
  exact mul_comm _ _

/-! ### Proposition 3.4: Entanglement-Assisted Upper Bound -/

/-- **Proposition 3.4**:
For any positive integers `k, m, n` with `k ∣ m` and `k ∣ n`, any error parameter `ε > 0`, and any
ensemble `E : JrsEnsemble k m n`, there exists a one-way entanglement-assisted protocol `P`
compressing `E` with average trace-distance error at most `ε` and communication cost at most
`(1/2) * log₂ k + (1/2) * log₂(max 2 (ln(2 / ε))) + 2` qubits. -/
theorem prop_3_4_upper_bound {k m n : ℕ} (E : JrsEnsemble k m n) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : OneWayProtocol (Fin (n / k) × Fin k) m,
      P.avgError E.uniformPMF (fun p ↦ E.state p.1 p.2) ≤ ε ∧
      P.commCost ≤ (1 / 2 : ℝ) * Real.logb 2 (k : ℝ) +
        (1 / 2 : ℝ) * Real.logb 2 (max 2 (Real.log (2 / ε))) + 2 := by
  classical
  let N' : ℕ := Nat.ceil ((k : ℝ) * Real.log (2 / ε))
  let N : ℕ := N' + 1
  let dM : ℕ := Nat.ceil (Real.sqrt ((N + 1 : ℕ) : ℝ))
  have hdM_ge2 : 2 ≤ dM := by
    have h1 : (1 : ℝ) < Real.sqrt ((N + 1 : ℕ) : ℝ) := by
      have h2 : (1 : ℝ) < ((N + 1 : ℕ) : ℝ) := by
        have : 1 < N + 1 := by omega
        exact_mod_cast this
      simpa using Real.sqrt_lt_sqrt zero_le_one h2
    have hlt : (1 : ℝ) < (dM : ℝ) := h1.trans_le (Nat.le_ceil _)
    have : 1 < dM := by exact_mod_cast hlt
    omega
  have hdM_pos : 0 < dM := by omega
  have hN1_le_dM2 : N + 1 ≤ dM * dM := by
    have h1 : Real.sqrt ((N + 1 : ℕ) : ℝ) ≤ (dM : ℝ) := Nat.le_ceil _
    have h2 : ((N + 1 : ℕ) : ℝ) ≤ (dM : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at this
    rw [sq] at h2
    exact_mod_cast h2
  -- Index equivalences for `E_A = E_B = (Fin N → Fin m) × Fin dM`, `A_1 = Fin (N+1) × (Fin N → Fin
  -- m)`,
  -- and `B_1 = (Fin dM × Fin dM) × (Fin N' → Fin m)`.
  let dS : ℕ := m ^ N
  let dS' : ℕ := m ^ N'
  have hdS_pos : 0 < dS := pow_pos E.m_pos N
  let eS : (Fin N → Fin m) ≃ Fin dS :=
    (Fintype.equivFinOfCardEq (by simp [dS]))
  let eS' : (Fin N' → Fin m) ≃ Fin dS' :=
    (Fintype.equivFinOfCardEq (by simp [dS']))
  let dEA : ℕ := dS * dM
  let dEB : ℕ := dS * dM
  let dA1 : ℕ := (N + 1) * dS
  let dB1 : ℕ := (dM * dM) * dS'
  let eEA : (Fin N → Fin m) × Fin dM ≃ Fin dEA :=
    (Equiv.prodCongr eS (Equiv.refl _)).trans finProdFinEquiv
  let eA1 : Fin (N + 1) × (Fin N → Fin m) ≃ Fin dA1 :=
    (Equiv.prodCongr (Equiv.refl _) eS).trans finProdFinEquiv
  let eB1 : (Fin dM × Fin dM) × (Fin N' → Fin m) ≃ Fin dB1 :=
    (Equiv.prodCongr finProdFinEquiv eS').trans finProdFinEquiv
  -- Shared maximally entangled state `|Φ_{dEA}⟩` on `Fin dEA × Fin dEA`.
  have hdEA_pos : 0 < dEA := Nat.mul_pos hdS_pos hdM_pos
  let φ : EuclideanSpace ℂ (Fin dEA × Fin dEA) :=
    WithLp.toLp 2 fun p ↦ if p.1 = p.2 then ((Real.sqrt (dEA : ℝ))⁻¹ : ℂ) else 0
  have hφ_norm : ‖φ‖ = 1 := by
    have hsq : ‖φ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fintype.sum_prod_type]
      simp only [φ]
      have h1 : ∀ a : Fin dEA, ∑ b : Fin dEA,
          ‖if a = b then ((Real.sqrt (dEA : ℝ))⁻¹ : ℂ) else 0‖ ^ 2 = (dEA : ℝ)⁻¹ := by
        intro a
        rw [Finset.sum_eq_single a]
        · simp [Complex.norm_real, Real.sq_sqrt (Nat.cast_nonneg dEA)]
        · intro b _ hb; simp [Ne.symm hb]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hdEA_pos.ne')]
    nlinarith [norm_nonneg φ]
  -- Encoding of `t : Fin (N + 1)` into `Fin dM × Fin dM`.
  let encT : Fin (N + 1) → Fin dM × Fin dM := fun t ↦
    finProdFinEquiv.symm (Fin.castLE hN1_le_dM2 t)
  have hencT_inj : Function.Injective encT := by
    intro t₁ t₂ h
    have := congrArg finProdFinEquiv h
    simp only [encT, Equiv.apply_symm_apply] at this
    exact Fin.ext (by simpa using congrArg Fin.val this)
  -- Decoding `ab : Fin dM × Fin dM` to a copy index `Fin N` (copy `t` if `t < N`, else copy `0`).
  let decAB : Fin dM × Fin dM → Fin N := fun ab ↦
    if h : (finProdFinEquiv ab).val < N then ⟨(finProdFinEquiv ab).val, h⟩
    else ⟨0, Nat.succ_pos N'⟩
  -- Alice's isometry on input `p = (i, j)`.
  let aliceIso : (Fin (n / k) × Fin k) → Matrix (Fin dA1 × Fin dM) (Fin dEA) ℂ := fun p ↦
    let P_tr := (E.supportProj p.1 p.2).transpose
    Matrix.of fun out inp ↦
      let (t, x) := eA1.symm out.1
      let (x_in, c_in) := eEA.symm inp
      rejectionProj m N' P_tr t x x_in * weylHeisenberg dM hdM_pos (encT t) out.2 c_in
  have haliceIso : ∀ p, (aliceIso p)ᴴ * aliceIso p = 1 := by
    intro p
    let P_tr := (E.supportProj p.1 p.2).transpose
    have hPh : P_trᴴ = P_tr := by
      ext a b
      have h1 := (E.supportProj_posSemidef p.1 p.2).isHermitian.apply b a
      simpa [P_tr, Matrix.conjTranspose_apply, Matrix.transpose_apply] using h1
    have hPidem : P_tr * P_tr = P_tr := by
      rw [show P_tr * P_tr = (E.supportProj p.1 p.2 * E.supportProj p.1 p.2).transpose from
        (Matrix.transpose_mul _ _).symm, E.supportProj_mul_self p.1 p.2]
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, aliceIso, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply]
    rw [Equiv.sum_comp eA1.symm (fun z ↦ ∑ c : Fin dM,
      star (rejectionProj m N' P_tr z.1 z.2 (eEA.symm a).1 *
        weylHeisenberg dM hdM_pos (encT z.1) c (eEA.symm a).2) *
      (rejectionProj m N' P_tr z.1 z.2 (eEA.symm b).1 *
        weylHeisenberg dM hdM_pos (encT z.1) c (eEA.symm b).2))]
    simp only [Fintype.sum_prod_type]
    have hsum_t : ∀ t : Fin (N + 1),
        (∑ x : Fin N → Fin m, ∑ c : Fin dM,
          star (rejectionProj m N' P_tr t x (eEA.symm a).1 *
            weylHeisenberg dM hdM_pos (encT t) c (eEA.symm a).2) *
          (rejectionProj m N' P_tr t x (eEA.symm b).1 *
            weylHeisenberg dM hdM_pos (encT t) c (eEA.symm b).2)) =
        rejectionProj m N' P_tr t (eEA.symm a).1 (eEA.symm b).1 *
          (1 : Matrix (Fin dM) (Fin dM) ℂ) (eEA.symm a).2 (eEA.symm b).2 := by
      intro t
      have hfactor : ∀ x : Fin N → Fin m,
          (∑ c : Fin dM,
            star (rejectionProj m N' P_tr t x (eEA.symm a).1 *
              weylHeisenberg dM hdM_pos (encT t) c (eEA.symm a).2) *
            (rejectionProj m N' P_tr t x (eEA.symm b).1 *
              weylHeisenberg dM hdM_pos (encT t) c (eEA.symm b).2)) =
          (star (rejectionProj m N' P_tr t x (eEA.symm a).1) *
            rejectionProj m N' P_tr t x (eEA.symm b).1) *
          ((weylHeisenberg dM hdM_pos (encT t))ᴴ *
            weylHeisenberg dM hdM_pos (encT t)) (eEA.symm a).2 (eEA.symm b).2 := by
        intro x
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp only [Matrix.conjTranspose_apply, star_mul]
        ring
      simp_rw [hfactor, weylHeisenberg_unitary hdM_pos, ← Finset.sum_mul]
      congr 1
      have hprod := congrFun (congrFun (rejectionProj_idem hPidem t) (eEA.symm a).1) (eEA.symm b).1
      rw [← hprod, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hh := congrFun (congrFun (rejectionProj_herm hPh t) (eEA.symm a).1) x
      rw [← hh]; rfl
    simp_rw [hsum_t]
    rw [← Finset.sum_mul]
    have hsum1 := congrFun (congrFun (sum_rejectionProj (N' :=
      N') P_tr) (eEA.symm a).1) (eEA.symm b).1
    simp only [Matrix.sum_apply] at hsum1
    rw [hsum1, Matrix.one_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : eEA.symm a ≠ eEA.symm b := fun h ↦ hab (eEA.symm.injective h)
      by_cases h1 : (eEA.symm a).1 = (eEA.symm b).1
      · have h2 : (eEA.symm a).2 ≠ (eEA.symm b).2 := fun h2 ↦ hne (Prod.ext h1 h2)
        simp [hab, h2]
      · simp [hab, h1]
  -- Bob's isometry `V : M × E_B → B_1 × B_out`.
  let bobIso : Matrix (Fin dB1 × Fin m) (Fin dM × Fin dEB) ℂ :=
    Matrix.of fun out inp ↦
      let (ab, y) := eB1.symm out.1
      let (x, c_B) := eEA.symm inp.2
      let t := decAB ab
      if y = (fun s : Fin N' ↦ x (t.succAbove s)) ∧ out.2 = x t then
        ((Real.sqrt (dM : ℝ))⁻¹ : ℂ) * star (weylHeisenberg dM hdM_pos ab inp.1 c_B)
      else 0
  have hbobIso : bobIsoᴴ * bobIso = 1 := by
    ext inp₁ inp₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bobIso, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply]
    rw [Equiv.sum_comp eB1.symm (fun z ↦ ∑ b_out : Fin m,
      star (if z.2 = (fun s ↦ (eEA.symm inp₁.2).1 ((decAB z.1).succAbove s)) ∧
          b_out = (eEA.symm inp₁.2).1 (decAB z.1) then
        ((Real.sqrt (dM : ℝ))⁻¹ : ℂ) *
          star (weylHeisenberg dM hdM_pos z.1 inp₁.1 (eEA.symm inp₁.2).2)
        else 0) *
      (if z.2 = (fun s ↦ (eEA.symm inp₂.2).1 ((decAB z.1).succAbove s)) ∧
          b_out = (eEA.symm inp₂.2).1 (decAB z.1) then
        ((Real.sqrt (dM : ℝ))⁻¹ : ℂ) *
          star (weylHeisenberg dM hdM_pos z.1 inp₂.1 (eEA.symm inp₂.2).2)
        else 0))]
    rw [Fintype.sum_prod_type]
    -- For each `ab`, summing over `(y, b_out)` collapses to `if x₁ = x₂ then ... else 0`!
    have hinner : ∀ ab : Fin dM × Fin dM,
        (∑ y : Fin N' → Fin m, ∑ b_out : Fin m,
          star (if y = (fun s ↦ (eEA.symm inp₁.2).1 ((decAB ab).succAbove s)) ∧
              b_out = (eEA.symm inp₁.2).1 (decAB ab) then
            ((Real.sqrt (dM : ℝ))⁻¹ : ℂ) *
              star (weylHeisenberg dM hdM_pos ab inp₁.1 (eEA.symm inp₁.2).2)
            else 0) *
          (if y = (fun s ↦ (eEA.symm inp₂.2).1 ((decAB ab).succAbove s)) ∧
              b_out = (eEA.symm inp₂.2).1 (decAB ab) then
            ((Real.sqrt (dM : ℝ))⁻¹ : ℂ) *
              star (weylHeisenberg dM hdM_pos ab inp₂.1 (eEA.symm inp₂.2).2)
            else 0)) =
        if (eEA.symm inp₁.2).1 = (eEA.symm inp₂.2).1 then
          ((dM : ℝ)⁻¹ : ℂ) *
            (weylHeisenberg dM hdM_pos ab inp₁.1 (eEA.symm inp₁.2).2 *
              star (weylHeisenberg dM hdM_pos ab inp₂.1 (eEA.symm inp₂.2).2))
        else 0 := by
      intro ab
      let t := decAB ab
      let x₁ := (eEA.symm inp₁.2).1
      let x₂ := (eEA.symm inp₂.2).1
      rw [Finset.sum_eq_single (fun s : Fin N' ↦ x₁ (t.succAbove s))]
      · rw [Finset.sum_eq_single (x₁ t)]
        · simp only [t, x₁, true_and, ↓reduceIte]
          have hiff : ((fun s ↦ x₁ (t.succAbove s)) = (fun s ↦ x₂ (t.succAbove s)) ∧
              x₁ t = x₂ t) ↔ x₁ = x₂ := by
            constructor
            · rintro ⟨h1, h2⟩
              funext u
              by_cases hu : u = t
              · subst hu; exact h2
              · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hu
                exact congrFun h1 s
            · intro h; rw [h]; exact ⟨rfl, rfl⟩
          by_cases hx : x₁ = x₂
          · have hcond' : ((fun s ↦ (eEA.symm inp₁.2).1 ((decAB ab).succAbove s)) =
                (fun s ↦ (eEA.symm inp₂.2).1 ((decAB ab).succAbove s)) ∧
                (eEA.symm inp₁.2).1 (decAB ab) = (eEA.symm inp₂.2).1 (decAB ab)) := hiff.mpr hx
            have hx' : (eEA.symm inp₁.2).1 = (eEA.symm inp₂.2).1 := hx
            simp only [hcond', hx', ↓reduceIte, star_mul, Complex.star_def, map_inv₀,
              Complex.conj_ofReal, starRingEnd_self_apply]
            have hsq : ((Real.sqrt (dM : ℝ) : ℂ))⁻¹ * ((Real.sqrt (dM : ℝ) : ℂ))⁻¹ =
                ((dM : ℂ))⁻¹ := by
              rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg dM)]
              push_cast; rfl
            calc weylHeisenberg dM hdM_pos ab inp₁.1 (eEA.symm inp₁.2).2 *
                  ((Real.sqrt (dM : ℝ) : ℂ))⁻¹ *
                  (((Real.sqrt (dM : ℝ) : ℂ))⁻¹ *
                    (starRingEnd ℂ) (weylHeisenberg dM hdM_pos ab inp₂.1 (eEA.symm inp₂.2).2))
                = (((Real.sqrt (dM : ℝ) : ℂ))⁻¹ * ((Real.sqrt (dM : ℝ) : ℂ))⁻¹) *
                  (weylHeisenberg dM hdM_pos ab inp₁.1 (eEA.symm inp₁.2).2 *
                    (starRingEnd ℂ) (weylHeisenberg dM hdM_pos ab inp₂.1 (eEA.symm inp₂.2).2)) := by
                  ring
              _ = ((dM : ℝ)⁻¹ : ℂ) *
                  (weylHeisenberg dM hdM_pos ab inp₁.1 (eEA.symm inp₁.2).2 *
                    (starRingEnd ℂ) (weylHeisenberg dM hdM_pos ab inp₂.1 (eEA.symm inp₂.2).2)) := by
                  rw [hsq]; push_cast; rfl
          · have hnot : ¬((fun s ↦ x₁ (t.succAbove s)) = (fun s ↦ x₂ (t.succAbove s)) ∧
            x₁ t = x₂ t) :=
              fun h ↦ hx (hiff.mp h)
            simp [t, x₁, x₂, hx, hnot]
        · intro b_out _ hb
          have hne : b_out ≠ (eEA.symm inp₁.2).1 (decAB ab) := hb
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy
        refine Finset.sum_eq_zero fun b_out _ ↦ ?_
        have hne : y ≠ (fun s ↦ (eEA.symm inp₁.2).1 ((decAB ab).succAbove s)) := hy
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    by_cases hx : (eEA.symm inp₁.2).1 = (eEA.symm inp₂.2).1
    · simp only [hx, ↓reduceIte]
      rw [weylHeisenberg_dual_orth hdM_pos inp₁.1 (eEA.symm inp₁.2).2 inp₂.1 (eEA.symm inp₂.2).2]
      by_cases h12 : inp₁ = inp₂
      · subst h12; simp
      · have hne : (inp₂.1, (eEA.symm inp₂.2).2) ≠ (inp₁.1, (eEA.symm inp₁.2).2) := by
          intro he
          apply h12
          refine Prod.ext (congrArg Prod.fst he).symm ?_
          exact eEA.symm.injective (Prod.ext hx (congrArg Prod.snd he).symm)
        simp [h12, hne]
    · have h12 : inp₁ ≠ inp₂ := fun h ↦ hx (by rw [h])
      simp [hx, h12]
  let P : OneWayProtocol (Fin (n / k) × Fin k) m :=
    { dM := dM
      dEA := dEA
      dEB := dEB
      dA1 := dA1
      dB1 := dB1
      dM_pos := hdM_pos
      sharedState := φ
      sharedState_norm := hφ_norm
      aliceIso := aliceIso
      aliceIso_isometry := haliceIso
      bobIso := bobIso
      bobIso_isometry := hbobIso }
  refine ⟨P, ?_, ?_⟩
  · -- Compute `P.outputState p = (1 - (1 - 1/k)^N) • E.state p.1 p.2 + (1 - 1/k)^N • ω_p`
    -- and bound `‖E.state p.1 p.2 - P.outputState p‖_tr ≤ 2 * (1 - 1/k)^N ≤ ε`.
    have hper_input : ∀ p : Fin (n / k) × Fin k,
        (E.state p.1 p.2 - P.outputState p).traceNorm ≤ ε := by
      intro p
      let M_p := E.supportProj p.1 p.2
      let P_tr := M_p.transpose
      let Q_p := (1 : Matrix (Fin m) (Fin m) ℂ) - M_p
      let Q_tr := (1 : Matrix (Fin m) (Fin m) ℂ) - P_tr
      have hPh : P_trᴴ = P_tr := by
        ext a b
        have h1 := (E.supportProj_posSemidef p.1 p.2).isHermitian.apply b a
        simpa [P_tr, Matrix.conjTranspose_apply, Matrix.transpose_apply] using h1
      have hPidem : P_tr * P_tr = P_tr := by
        rw [show P_tr * P_tr = (M_p * M_p).transpose from (Matrix.transpose_mul _ _).symm,
          E.supportProj_mul_self p.1 p.2]
      -- Step A: Exact formula for `P.outputState p`.
      have hout_eq : P.outputState p =
          ((1 - (1 - 1 / (k : ℝ)) ^ N : ℝ) : ℂ) • E.state p.1 p.2 +
          ((((1 - 1 / (k : ℝ)) ^ N' / (m : ℝ)) : ℝ) : ℂ) • Q_p := by
        -- Compute `(P.outputState p) b₁ b₂` directly from the definition.
        have hstep1 : ∀ b₁ b₂ : Fin m, P.outputState p b₁ b₂ =
            ((dS : ℝ)⁻¹ : ℂ) * ∑ t : Fin (N + 1), ∑ y : Fin N' → Fin m,
              rejectionProj m N' P_tr t ((decAB (encT t)).insertNth b₂ y)
                ((decAB (encT t)).insertNth b₁ y) := by
          intro b₁ b₂
          -- Unfold `outputState`, `bobReceivedState`, `stateAfterAlice`, and collapse the Bell sum.
          rw [P.outputState_eq, P.bobReceivedState_eq, P.stateAfterAlice_eq]
          simp only [P, partialTraceLeft_apply, densityConj_apply,
            Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply,
            pureState_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
          -- Rewrite sum over `Fin dB1` via `eB1` without splitting `ab : Fin dM × Fin dM`.
          rw [← Equiv.sum_comp eB1, Fintype.sum_prod_type]
          -- Collapse the `aliceIso` / `φ` sum to a single `(t, x)` amplitude `ψ_{t,x}(c_M, x_B,
          -- c_B)`.
          have hamp : ∀ (a₁ : Fin dA1) (c_M : Fin dM) (e_B : Fin dEB),
              (∑ c_A : Fin dEA, ∑ e_A : Fin dEB,
                (aliceIso p (a₁, c_M) c_A * if e_B = e_A then (1 : ℂ) else 0) * φ.ofLp (c_A, e_A)) =
              ((Real.sqrt (dEA : ℝ))⁻¹ : ℂ) *
                rejectionProj m N' P_tr (eA1.symm a₁).1 (eA1.symm a₁).2 (eEA.symm e_B).1 *
                weylHeisenberg dM hdM_pos (encT (eA1.symm a₁).1) c_M (eEA.symm e_B).2 := by
            intro a₁ c_M e_B
            rw [Finset.sum_comm, Finset.sum_eq_single e_B]
            · simp only [↓reduceIte, mul_one, φ]
              rw [Finset.sum_eq_single e_B]
              · simp only [↓reduceIte, aliceIso, Matrix.of_apply]; ring
              · intro c_A _ hc; simp [hc]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro e_A _ he
              refine Finset.sum_eq_zero fun c_A _ ↦ ?_
              simp [Ne.symm he]
            · intro h; exact absurd (Finset.mem_univ _) h
          -- Compute Bob's output amplitude for fixed `a₁, ab, y, b`:
          have hbob_amp : ∀ (a₁ : Fin dA1) (ab : Fin dM × Fin dM) (y : Fin N' → Fin m) (b : Fin m),
              (∑ c_M : Fin dM, ∑ e_B : Fin dEB,
                bobIso (eB1 (ab, y), b) (c_M, e_B) *
                  (((Real.sqrt (dEA : ℝ))⁻¹ : ℂ) *
                    rejectionProj m N' P_tr (eA1.symm a₁).1 (eA1.symm a₁).2 (eEA.symm e_B).1 *
                    weylHeisenberg dM hdM_pos (encT (eA1.symm a₁).1) c_M (eEA.symm e_B).2)) =
              if ab = encT (eA1.symm a₁).1 then
                ((Real.sqrt (dS : ℝ))⁻¹ : ℂ) *
                  rejectionProj m N' P_tr (eA1.symm a₁).1 (eA1.symm a₁).2
                    ((decAB ab).insertNth b y)
              else 0 := by
            intro a₁ ab y b
            conv_lhs => arg 2; ext c_M; rw [← Equiv.sum_comp eEA]
            simp only [Fintype.sum_prod_type, Equiv.symm_apply_apply]
            conv_lhs => arg 2; ext c_M; rw [Finset.sum_comm]
            have hxb : ∀ c_M : Fin dM, ∀ c_B : Fin dM,
                (∑ x_B : Fin N → Fin m,
                  bobIso (eB1 (ab, y), b) (c_M, eEA (x_B, c_B)) *
                    (((Real.sqrt (dEA : ℝ))⁻¹ : ℂ) *
                      rejectionProj m N' P_tr (eA1.symm a₁).1 (eA1.symm a₁).2 x_B *
                      weylHeisenberg dM hdM_pos (encT (eA1.symm a₁).1) c_M c_B)) =
                ((Real.sqrt (dM : ℝ))⁻¹ : ℂ) * ((Real.sqrt (dEA : ℝ))⁻¹ : ℂ) *
                  rejectionProj m N' P_tr (eA1.symm a₁).1 (eA1.symm a₁).2
                    ((decAB ab).insertNth b y) *
                  (star (weylHeisenberg dM hdM_pos ab c_M c_B) *
                    weylHeisenberg dM hdM_pos (encT (eA1.symm a₁).1) c_M c_B) := by
              intro c_M c_B
              let x₀ : Fin N → Fin m := Fin.insertNth (α := fun _ ↦ Fin m) (decAB ab) b y
              rw [Finset.sum_eq_single x₀]
              · simp only [bobIso, Matrix.of_apply, Equiv.symm_apply_apply]
                have hcond : y = (fun s : Fin N' ↦ x₀ ((decAB ab).succAbove s)) ∧
                    b = x₀ (decAB ab) := by
                  exact ⟨by funext s; simp [x₀], by simp [x₀]⟩
                have hite : (if (y = fun s : Fin N' ↦ x₀ ((decAB ab).succAbove s)) ∧
                    b = x₀ (decAB ab) then
                    ((Real.sqrt (dM : ℝ))⁻¹ : ℂ) * star (weylHeisenberg dM hdM_pos ab c_M c_B)
                  else 0) =
                  ((Real.sqrt (dM : ℝ))⁻¹ : ℂ) * star (weylHeisenberg dM hdM_pos ab c_M c_B) := by
                  simp [hcond]
                rw [hite]
                change _ = ((Real.sqrt (dM : ℝ))⁻¹ : ℂ) * ((Real.sqrt (dEA : ℝ))⁻¹ : ℂ) *
                  rejectionProj m N' P_tr (eA1.symm a₁).1 (eA1.symm a₁).2 x₀ * _
                ring
              · intro x_B _ hx_B
                simp only [bobIso, Matrix.of_apply, Equiv.symm_apply_apply]
                have hnot : ¬(y = (fun s : Fin N' ↦ x_B ((decAB ab).succAbove s)) ∧
                    b = x_B (decAB ab)) := by
                  rintro ⟨h1, h2⟩
                  apply hx_B
                  funext u
                  by_cases hu : u = decAB ab
                  · subst hu; simp [x₀, h2]
                  · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hu
                    simp [x₀, h1]
                simp [hnot]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp_rw [hxb, ← Finset.mul_sum]
            rw [weylHeisenberg_orth hdM_pos ab (encT (eA1.symm a₁).1)]
            by_cases hab : ab = encT (eA1.symm a₁).1
            · simp only [hab, ↓reduceIte]
              have hsc : ((Real.sqrt (dM : ℝ))⁻¹ : ℂ) * ((Real.sqrt (dEA : ℝ))⁻¹ : ℂ) * (dM : ℂ) =
                  ((Real.sqrt (dS : ℝ))⁻¹ : ℂ) := by
                have h1 : Real.sqrt (dEA : ℝ) = Real.sqrt (dS : ℝ) * Real.sqrt (dM : ℝ) := by
                  simp only [dEA, Nat.cast_mul]; exact Real.sqrt_mul (Nat.cast_nonneg dS) _
                have hsq : Real.sqrt (dM : ℝ) * Real.sqrt (dM : ℝ) = (dM : ℝ) :=
                  Real.mul_self_sqrt (Nat.cast_nonneg dM)
                have hdM_ne : (Real.sqrt (dM : ℝ) : ℂ) ≠ 0 :=
                  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hdM_pos)).ne'
                have hdS_ne : (Real.sqrt (dS : ℝ) : ℂ) ≠ 0 :=
                  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hdS_pos)).ne'
                rw [h1]
                push_cast
                have hsqC : (Real.sqrt (dM : ℝ) : ℂ) * (Real.sqrt (dM : ℝ) : ℂ) = (dM : ℂ) := by
                  exact_mod_cast hsq
                rw [← hsqC]
                field_simp [hdM_ne, hdS_ne]
              calc ((Real.sqrt (dM : ℝ))⁻¹ : ℂ) * ((Real.sqrt (dEA : ℝ))⁻¹ : ℂ) *
                    rejectionProj m N' P_tr (eA1.symm a₁).1 (eA1.symm a₁).2
                      ((decAB (encT (eA1.symm a₁).1)).insertNth b y) * (dM : ℂ)
                  = (((Real.sqrt (dM : ℝ))⁻¹ : ℂ) * ((Real.sqrt (dEA : ℝ))⁻¹ : ℂ) * (dM : ℂ)) *
                    rejectionProj m N' P_tr (eA1.symm a₁).1 (eA1.symm a₁).2
                      ((decAB (encT (eA1.symm a₁).1)).insertNth b y) := by ring
                _ = ((Real.sqrt (dS : ℝ))⁻¹ : ℂ) *
                    rejectionProj m N' P_tr (eA1.symm a₁).1 (eA1.symm a₁).2
                      ((decAB (encT (eA1.symm a₁).1)).insertNth b y) := by rw [hsc]
            · simp [hab]
          -- Substitute `hamp` and `hbob_amp` into the expanded sum!
          have hclean : ∀ (ab : Fin dM × Fin dM) (y : Fin N' → Fin m),
              (∑ c_M' : Fin dM, ∑ e_B' : Fin dEB,
                (∑ c_M : Fin dM, ∑ e_B : Fin dEB,
                  bobIso (eB1 (ab, y), b₁) (c_M, e_B) *
                    (∑ a₁ : Fin dA1,
                      ∑ x_5 : Fin dEA, ∑ x_6 : Fin dEB,
                        (∑ x_7 : Fin dEA, ∑ x_8 : Fin dEB,
                          (aliceIso p (a₁, c_M) x_7 * if e_B = x_8 then (1 : ℂ) else 0) *
                            (φ.ofLp (x_7, x_8) * star (φ.ofLp (x_5, x_6)))) *
                        star (aliceIso p (a₁, c_M') x_5 * if e_B' = x_6 then (1 : ℂ) else 0))) *
                star (bobIso (eB1 (ab, y), b₂) (c_M', e_B'))) =
              ∑ a₁ : Fin dA1,
                (if ab = encT (eA1.symm a₁).1 then
                  ((Real.sqrt (dS : ℝ))⁻¹ : ℂ) *
                    rejectionProj m N' P_tr (eA1.symm a₁).1 (eA1.symm a₁).2
                      ((decAB ab).insertNth b₁ y)
                else 0) *
                star (if ab = encT (eA1.symm a₁).1 then
                  ((Real.sqrt (dS : ℝ))⁻¹ : ℂ) *
                    rejectionProj m N' P_tr (eA1.symm a₁).1 (eA1.symm a₁).2
                      ((decAB ab).insertNth b₂ y)
                else 0) := by
            intro ab y
            let A : Fin dA1 → Fin dM → Fin dEB → ℂ := fun a₁ c_M e_B ↦
              ((Real.sqrt (dEA : ℝ))⁻¹ : ℂ) *
                rejectionProj m N' P_tr (eA1.symm a₁).1 (eA1.symm a₁).2 (eEA.symm e_B).1 *
                weylHeisenberg dM hdM_pos (encT (eA1.symm a₁).1) c_M (eEA.symm e_B).2
            have hstepA : ∀ (c_M' : Fin dM) (e_B' : Fin dEB),
                (∑ c_M : Fin dM, ∑ e_B : Fin dEB,
                  bobIso (eB1 (ab, y), b₁) (c_M, e_B) *
                    (∑ a₁ : Fin dA1, A a₁ c_M e_B * star (A a₁ c_M' e_B'))) *
                  star (bobIso (eB1 (ab, y), b₂) (c_M', e_B')) =
                ∑ a₁ : Fin dA1,
                  (∑ c_M : Fin dM, ∑ e_B : Fin dEB, bobIso (eB1 (ab, y), b₁) (c_M,
                    e_B) * A a₁ c_M e_B) *
                    (star (A a₁ c_M' e_B') * star (bobIso (eB1 (ab, y), b₂) (c_M', e_B'))) := by
              intro c_M' e_B'
              have h1 : ∀ c_M : Fin dM,
                  (∑ e_B : Fin dEB, bobIso (eB1 (ab, y), b₁) (c_M, e_B) *
                    (∑ a₁ : Fin dA1, A a₁ c_M e_B * star (A a₁ c_M' e_B'))) =
                  ∑ a₁ : Fin dA1, ∑ e_B : Fin dEB,
                    bobIso (eB1 (ab, y), b₁) (c_M, e_B) * A a₁ c_M e_B * star (A a₁ c_M' e_B') := by
                intro c_M
                simp_rw [Finset.mul_sum, ← mul_assoc]
                exact Finset.sum_comm
              simp_rw [h1]
              rw [Finset.sum_comm, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
              simp_rw [← Finset.sum_mul]
              exact mul_assoc _ _ _
            have hfactor_pure : ∀ (c_M c_M' : Fin dM) (e_B e_B' : Fin dEB) (a₁ : Fin dA1),
                (∑ x_5 : Fin dEA, ∑ x_6 : Fin dEB,
                  (∑ x_7 : Fin dEA, ∑ x_8 : Fin dEB,
                    (aliceIso p (a₁, c_M) x_7 * if e_B = x_8 then (1 : ℂ) else 0) *
                      (φ.ofLp (x_7, x_8) * star (φ.ofLp (x_5, x_6)))) *
                    star (aliceIso p (a₁, c_M') x_5 * if e_B' = x_6 then (1 : ℂ) else 0)) =
                (∑ c_A : Fin dEA, ∑ e_A : Fin dEB,
                  (aliceIso p (a₁, c_M) c_A * if e_B =
                    e_A then (1 : ℂ) else 0) * φ.ofLp (c_A, e_A)) *
                star (∑ c_A : Fin dEA, ∑ e_A : Fin dEB,
                  (aliceIso p (a₁, c_M') c_A * if e_B' =
                    e_A then (1 : ℂ) else 0) * φ.ofLp (c_A, e_A)) := by
              intro c_M c_M' e_B e_B' a₁
              rw [star_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x_5 _ ↦ ?_
              rw [star_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x_6 _ ↦ ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x_7 _ ↦ ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x_8 _ ↦ ?_
              simp only [star_mul]; ring
            simp_rw [hfactor_pure, hamp]
            change ∑ c_M' : Fin dM, ∑ e_B' : Fin dEB,
                (∑ c_M : Fin dM, ∑ e_B : Fin dEB,
                  bobIso (eB1 (ab, y), b₁) (c_M, e_B) *
                    (∑ a₁ : Fin dA1, A a₁ c_M e_B * star (A a₁ c_M' e_B'))) *
                  star (bobIso (eB1 (ab, y), b₂) (c_M', e_B')) = _
            simp_rw [hstepA]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext c_M'; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
            simp_rw [← Finset.mul_sum]
            have hstar : (∑ c_M' : Fin dM, ∑ e_B' : Fin dEB,
                star (A a₁ c_M' e_B') * star (bobIso (eB1 (ab, y), b₂) (c_M', e_B'))) =
                star (∑ c_M' : Fin dM, ∑ e_B' : Fin dEB,
                  bobIso (eB1 (ab, y), b₂) (c_M', e_B') * A a₁ c_M' e_B') := by
              rw [star_sum]
              refine Finset.sum_congr rfl fun c_M' _ ↦ ?_
              rw [star_sum]
              refine Finset.sum_congr rfl fun e_B' _ ↦ (star_mul _ _).symm
            conv_lhs => arg 2; rw [Finset.sum_comm]
            rw [hstar, hbob_amp, hbob_amp]
          -- Rewrite the `hclean` LHS directly into the current goal using `hfactor_pure` inside
          -- `hclean`.
          refine (Finset.sum_congr rfl fun ab _ ↦
            Finset.sum_congr rfl fun y _ ↦ hclean ab y).trans ?_
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine (Equiv.sum_comp eA1.symm (fun tx : Fin (N + 1) × (Fin N → Fin m) ↦
            ∑ y : Fin N' → Fin m, ∑ ab : Fin dM × Fin dM,
              (if ab = encT tx.1 then
                ((Real.sqrt (dS : ℝ))⁻¹ : ℂ) *
                  rejectionProj m N' P_tr tx.1 tx.2 ((decAB ab).insertNth b₁ y)
              else 0) *
              star (if ab = encT tx.1 then
                ((Real.sqrt (dS : ℝ))⁻¹ : ℂ) *
                  rejectionProj m N' P_tr tx.1 tx.2 ((decAB ab).insertNth b₂ y)
              else 0))).trans ?_
          rw [Fintype.sum_prod_type]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_comm, Finset.sum_eq_single (encT t)]
          · simp only [↓reduceIte]
            have hsq : ((Real.sqrt (dS : ℝ))⁻¹ : ℂ) * star ((Real.sqrt (dS : ℝ))⁻¹ : ℂ) =
                ((dS : ℝ)⁻¹ : ℂ) := by
              simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal]
              rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg dS)]
            have hR : ∑ x : Fin N → Fin m,
                ((Real.sqrt (dS : ℝ))⁻¹ : ℂ) *
                  rejectionProj m N' P_tr t x ((decAB (encT t)).insertNth b₁ y) *
                star (((Real.sqrt (dS : ℝ))⁻¹ : ℂ) *
                  rejectionProj m N' P_tr t x ((decAB (encT t)).insertNth b₂ y)) =
                ((dS : ℝ)⁻¹ : ℂ) *
                  rejectionProj m N' P_tr t ((decAB (encT t)).insertNth b₂ y)
                    ((decAB (encT t)).insertNth b₁ y) := by
              have hterm : ∀ x : Fin N → Fin m,
                  ((Real.sqrt (dS : ℝ))⁻¹ : ℂ) *
                    rejectionProj m N' P_tr t x ((decAB (encT t)).insertNth b₁ y) *
                  star (((Real.sqrt (dS : ℝ))⁻¹ : ℂ) *
                    rejectionProj m N' P_tr t x ((decAB (encT t)).insertNth b₂ y)) =
                  ((dS : ℝ)⁻¹ : ℂ) *
                    (rejectionProj m N' P_tr t ((decAB (encT t)).insertNth b₂ y) x *
                      rejectionProj m N' P_tr t x ((decAB (encT t)).insertNth b₁ y)) := by
                intro x
                rw [star_mul, ← hsq]
                have hh := congrFun (congrFun (rejectionProj_herm hPh t)
                  ((decAB (encT t)).insertNth b₂ y)) x
                simp only [Matrix.conjTranspose_apply] at hh
                rw [← hh]; ring
              simp_rw [hterm, ← Finset.mul_sum]
              congr 1
              exact congrFun (congrFun (rejectionProj_idem hPidem t)
                ((decAB (encT t)).insertNth b₂ y)) ((decAB (encT t)).insertNth b₁ y)
            exact hR
          · intro ab _ hab; simp [hab]
          · intro h; exact absurd (Finset.mem_univ _) h
        -- Step B: Evaluate the `y`-sum for each `t : Fin (N + 1)` using extracted lemmas.
        have htr_M : M_p.trace = ((m / k : ℕ) : ℂ) := E.trace_supportProj p.1 p.2
        have hsum_y_lt : ∀ (b₁ b₂ : Fin m) (t : Fin N),
            ((dS : ℝ)⁻¹ : ℂ) *
              (∑ y : Fin N' → Fin m,
                rejectionProj m N' P_tr t.castSucc (t.insertNth b₂ y) (t.insertNth b₁ y)) =
            (((1 / (k : ℝ)) * (1 - 1 / (k : ℝ)) ^ t.val : ℝ) : ℂ) * E.state p.1 p.2 b₁ b₂ := by
          intro b₁ b₂ t
          have hstate : E.state p.1 p.2 b₁ b₂ = ((k : ℂ) / (m : ℂ)) * M_p b₁ b₂ := by
            rw [E.state_eq p.1 p.2]; simp [M_p]
          rw [hstate]
          exact rejectionProj_sum_lt E.k_pos E.m_pos E.k_dvd_m M_p htr_M b₁ b₂ t
        have hsum_y_last : ∀ b₁ b₂ : Fin m,
            ((dS : ℝ)⁻¹ : ℂ) *
              (∑ y : Fin N' → Fin m,
                rejectionProj m N' P_tr (Fin.last N)
                  ((decAB (encT (Fin.last N))).insertNth b₂ y)
                  ((decAB (encT (Fin.last N))).insertNth b₁ y)) =
            ((((1 - 1 / (k : ℝ)) ^ N' / (m : ℝ)) : ℝ) : ℂ) * Q_p b₁ b₂ := fun b₁ b₂ ↦
          rejectionProj_sum_last E.k_pos E.m_pos E.k_dvd_m M_p htr_M b₁ b₂
            (decAB (encT (Fin.last N)))
        ext b₁ b₂
        rw [hstep1 b₁ b₂, Fin.sum_univ_castSucc, Matrix.add_apply, Matrix.smul_apply,
          Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_add, hsum_y_last b₁ b₂]
        congr 1
        have hdec : ∀ t : Fin N, decAB (encT t.castSucc) = t := by
          intro t
          simp only [decAB, encT, Equiv.apply_symm_apply, Fin.val_castLE, Fin.val_castSucc, t.isLt,
            ↓reduceDIte, Fin.eta]
        have hsum_cast : ((dS : ℝ)⁻¹ : ℂ) *
            ∑ t : Fin N, ∑ y : Fin N' → Fin m,
              rejectionProj m N' P_tr t.castSucc
                ((decAB (encT t.castSucc)).insertNth b₂ y)
                ((decAB (encT t.castSucc)).insertNth b₁ y) =
            ∑ t : Fin N,
              (((1 / (k : ℝ)) * (1 - 1 / (k : ℝ)) ^ t.val : ℝ) : ℂ) * E.state p.1 p.2 b₁ b₂ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [hdec t, hsum_y_lt b₁ b₂ t]
        rw [hsum_cast, ← Finset.sum_mul]
        congr 1
        -- Geometric series `∑_{t=0}^{N-1} (1/k) (1 - 1/k)^t = 1 - (1 - 1/k)^N`.
        have hgeom : (∑ t : Fin N, (1 / (k : ℝ)) * (1 - 1 / (k : ℝ)) ^ t.val) =
            1 - (1 - 1 / (k : ℝ)) ^ N := by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun t ↦ (1 - 1 / (k : ℝ)) ^ t)]
          have hk0 : (1 / (k : ℝ)) ≠ 0 := div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr E.k_pos.ne')
          have hg := geom_sum_mul (1 - 1 / (k : ℝ)) N
          have hsub : 1 - 1 / (k : ℝ) - 1 = -(1 / (k : ℝ)) := by ring
          rw [hsub] at hg
          linarith
        rw [← Complex.ofReal_sum, hgeom]
      -- Step C: Bound `‖E.state p.1 p.2 - P.outputState p‖_tr ≤ ε`.
      exact upperBound_error_le E p.1 p.2 hε (Nat.le_ceil _) hout_eq
    rw [P.avgError_eq]
    calc ∑ p : Fin (n / k) × Fin k, (E.uniformPMF p).toReal *
            (E.state p.1 p.2 - P.outputState p).traceNorm
        ≤ ∑ p : Fin (n / k) × Fin k, (E.uniformPMF p).toReal * ε :=
          Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hper_input p) ENNReal.toReal_nonneg
      _ = (∑ p : Fin (n / k) × Fin k, (E.uniformPMF p).toReal) * ε := by rw [← Finset.sum_mul]
      _ = 1 * ε := by
          have hsum : (∑ p : Fin (n / k) × Fin k, (E.uniformPMF p).toReal) = 1 := by
            have h := E.uniformPMF.tsum_coe
            rw [tsum_fintype] at h
            rw [← ENNReal.toReal_sum (fun p _ ↦ PMF.apply_ne_top _ p), h, ENNReal.toReal_one]
          rw [hsum]
      _ = ε := one_mul ε
  · -- Communication cost bound: `log₂ dM ≤ (1/2) log₂ k + (1/2) log₂ (max 2 (ln(2/ε))) + 2`.
    rw [P.commCost_eq]
    exact upperBound_commCost_le E.k_pos

end Papers.arxiv_1905_02110

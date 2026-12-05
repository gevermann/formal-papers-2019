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

public import Papers.lipics_ccc_2019_23.Defs
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Sided Razborov Approximations (Lemma 14 & Gate Composition)

Formalizes Razborov's one-sided probabilistic polynomial approximations for `OR` and `AND`
(Lemma 14 of Oliveira–Santhanam–Srinivasan, CCC 2019) together with single-gate compositional
one-sided approximation laws under standard Lean axioms.

## Main results

* `razborovOrDist`, `razborovAndDist`: explicit `(0, (1/2)^ℓ)`-error and `((1/2)^ℓ, 0)`-error
  multilinear probabilistic polynomials of degree at most `ℓ` for `orFun m` and `andFun m`.
* `lemma14_or`, `lemma14_and`: $\mathrm{pdeg}_{0,\varepsilon}(\mathrm{OR}_m) \le
  \lceil \log_2(1/\varepsilon) \rceil$ and $\mathrm{pdeg}_{\varepsilon,0}(\mathrm{AND}_m) \le
  \lceil \log_2(1/\varepsilon) \rceil$ (Lemma 14).
* `approx_compl_gate`, `approx_parity_gate`, `approx_or_gate`, `approx_and_gate`: compositional
  one-sided approximation laws for individual gates.
-/

public section

namespace Papers.lipics_ccc_2019_23

open Finset MvPolynomial PaperLib.BooleanCube
open Cslib (BitString BooleanFunction)
open Cslib.BitString (bitPoint bitVal)

private lemma zmod2_eq_zero_or_one (u : ZMod 2) : u = 0 ∨ u = 1 := by
  match u with
  | ⟨0, _⟩ => left; rfl
  | ⟨1, _⟩ => right; rfl

theorem zmod2_natCast_eq_one_of_mod_ne_zero {k : ℕ} (hk : k % 2 ≠ 0) :
    (k : ZMod 2) = 1 := by
  rcases zmod2_eq_zero_or_one (k : ZMod 2) with h0 | h1
  · exfalso; exact hk (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff k 2).mp h0))
  · exact h1

theorem finset_sup_bool_eq_true {α : Type*} (s : Finset α) (f : α → Bool) :
    s.sup f = true ↔ ∃ a ∈ s, f a = true := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t _ ih =>
    rw [Finset.sup_insert]
    cases hfa : f a <;> cases hts : t.sup f <;> simp_all

theorem finset_inf_bool_eq_true {α : Type*} (s : Finset α) (f : α → Bool) :
    s.inf f = true ↔ ∀ a ∈ s, f a = true := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t _ ih =>
    rw [Finset.inf_insert]
    cases hfa : f a <;> cases hts : t.inf f <;> simp_all

theorem totalDegree_one_sub_le {ι R : Type*} [CommRing R] (P : MvPolynomial ι R) :
    (1 - P).totalDegree ≤ P.totalDegree :=
  (totalDegree_sub _ _).trans (by simp)

private lemma totalDegree_bind₁_le_local {ι κ R : Type*} [CommRing R]
    (g : ι → MvPolynomial κ R) (P : MvPolynomial ι R) {D : ℕ}
    (hg : ∀ i, (g i).totalDegree ≤ D) :
    (MvPolynomial.bind₁ g P).totalDegree ≤ P.totalDegree * D := by
  have heq : MvPolynomial.bind₁ g P =
      ∑ s ∈ P.support, MvPolynomial.C (P.coeff s) * ∏ i ∈ s.support, g i ^ s i := by
    conv_lhs => rw [P.as_sum, map_sum]
    exact sum_congr rfl fun s _ ↦ MvPolynomial.bind₁_monomial g s (P.coeff s)
  rw [heq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ s.support, (g i ^ s i).totalDegree
      ≤ ∑ i ∈ s.support, s i * (g i).totalDegree := sum_le_sum fun i _ ↦ totalDegree_pow _ _
    _ ≤ ∑ i ∈ s.support, s i * D := sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hg i)
    _ = (∑ i ∈ s.support, s i) * D := (Finset.sum_mul _ _ _).symm
    _ ≤ P.totalDegree * D := Nat.mul_le_mul_right D
        (Finset.le_sup (f := fun t : ι →₀ ℕ ↦ t.sum fun _ e ↦ e) hs)

/-! ### Razborov's one-sided probabilistic polynomials (Lemma 14) -/

/-- Razborov's `ℓ`-fold random-subset OR polynomial over `ZMod 2`:
`1 - ∏_{t : Fin ℓ} (1 - ∑_{a ∈ s, R t a} P a)`. -/
noncomputable def razborovOrSub {α : Type*} {n : ℕ} (ℓ : ℕ) (s : Finset α)
    (P : α → MvPolynomial (Fin n) (ZMod 2)) (R : Fin ℓ → s → Bool) :
    MvPolynomial (Fin n) (ZMod 2) :=
  1 - ∏ t : Fin ℓ, (1 - ∑ a : s, if R t a then P a.1 else 0)

theorem totalDegree_razborovOrSub_le {α : Type*} {n ℓ d : ℕ} (s : Finset α)
    (P : α → MvPolynomial (Fin n) (ZMod 2)) (R : Fin ℓ → s → Bool)
    (hP : ∀ a ∈ s, (P a).totalDegree ≤ d) :
    (razborovOrSub ℓ s P R).totalDegree ≤ ℓ * d := by
  rw [razborovOrSub]
  refine (totalDegree_one_sub_le _).trans ((totalDegree_finsetProd _ _).trans ?_)
  calc ∑ t : Fin ℓ, (1 - ∑ a : s, if R t a then P a.1 else 0).totalDegree
      ≤ ∑ _t : Fin ℓ, d := sum_le_sum fun t _ ↦ (totalDegree_one_sub_le _).trans
        ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ ↦ by
          split_ifs
          · exact hP a.1 a.2
          · simp))
    _ = ℓ * d := by simp

theorem evalBitString_razborovOrSub_false {α : Type*} {n ℓ : ℕ} (s : Finset α)
    (P : α → MvPolynomial (Fin n) (ZMod 2)) (R : Fin ℓ → s → Bool)
    (x : BitString n) (hx : ∀ a ∈ s, evalBitString (P a) x = 0) :
    evalBitString (razborovOrSub ℓ s P R) x = 0 := by
  rw [razborovOrSub, evalBitString_sub, evalBitString_one, evalBitString_prod]
  have hsum : ∀ t : Fin ℓ,
      evalBitString (1 - ∑ a : s, if R t a then P a.1 else 0) x = 1 := fun t ↦ by
    rw [evalBitString_sub, evalBitString_one, evalBitString_sum]
    have h0 : ∑ a : s, evalBitString (if R t a then P a.1 else 0) x = 0 :=
      sum_eq_zero fun a _ ↦ by
        split_ifs
        · exact hx a.1 a.2
        · exact evalBitString_zero x
    rw [h0, sub_zero]
  rw [Finset.prod_eq_one (fun t _ ↦ hsum t), sub_self]

private lemma card_subsum_zero_eq {α : Type*} [DecidableEq α] (s : Finset α) (v : s → Bool)
    (a₀ : s) (ha₀ : v a₀ = true) :
    2 * #(univ.filter (fun r : s → Bool ↦
      (∑ a : s, if r a then bitVal (ZMod 2) (v a) else 0) = 0)) =
      Fintype.card (s → Bool) := by
  classical
  let f : (s → Bool) → ZMod 2 := fun r ↦ ∑ a : s, if r a then bitVal (ZMod 2) (v a) else 0
  let flip : (s → Bool) → (s → Bool) := fun r a ↦ if a = a₀ then !(r a) else r a
  have hflip_inv : ∀ r, flip (flip r) = r := fun r ↦ by
    ext a; by_cases ha : a = a₀ <;> simp [flip, ha]
  have hf_flip : ∀ r, f (flip r) = f r + 1 := fun r ↦ by
    dsimp only [f]
    rw [← Finset.add_sum_erase univ _ (mem_univ a₀),
      ← Finset.add_sum_erase univ (fun a ↦ if r a then bitVal (ZMod 2) (v a) else 0)
        (mem_univ a₀)]
    have hrest : ∑ a ∈ univ.erase a₀, (if flip r a then bitVal (ZMod 2) (v a) else 0) =
        ∑ a ∈ univ.erase a₀, (if r a then bitVal (ZMod 2) (v a) else 0) :=
      sum_congr rfl fun a ha ↦ by simp [flip, (mem_erase.mp ha).1]
    rw [hrest]; simp only [flip, ↓reduceIte, ha₀, bitVal]
    cases hr : r a₀
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]; ring
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      calc 0 + ∑ a ∈ univ.erase a₀, (if r a then bitVal (ZMod 2) (v a) else 0)
          = (1 + 1) + ∑ a ∈ univ.erase a₀, (if r a then bitVal (ZMod 2) (v a) else 0) := by
            rw [h2]
        _ = 1 + ∑ a ∈ univ.erase a₀, (if r a then bitVal (ZMod 2) (v a) else 0) + 1 := by ring
  have hbij : #(univ.filter (fun r : s → Bool ↦ f r = 0)) =
      #(univ.filter (fun r : s → Bool ↦ ¬ f r = 0)) := by
    refine Finset.card_bij (fun r _ ↦ flip r) ?_ ?_ ?_
    · intro r hr; simp only [mem_filter, mem_univ, true_and] at hr ⊢
      rw [hf_flip, hr]; decide
    · intro r₁ _ r₂ _ h; have := congr_arg flip h; rwa [hflip_inv, hflip_inv] at this
    · intro r hr
      refine ⟨flip r, mem_filter.mpr ⟨mem_univ _, ?_⟩, hflip_inv r⟩
      simp only [mem_filter, mem_univ, true_and] at hr
      rw [hf_flip]
      rcases zmod2_eq_zero_or_one (f r) with h0 | h1
      · exact absurd h0 hr
      · rw [h1]; decide
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (s → Bool))) (fun r ↦ f r = 0)
  rw [card_univ, ← hbij] at hsplit
  have heq : #(univ.filter (fun r : s → Bool ↦ f r = 0)) =
      #(univ.filter (fun r : s → Bool ↦
        (∑ a : s, if r a then bitVal (ZMod 2) (v a) else 0) = 0)) := rfl
  rw [← heq]; omega

theorem card_razborovOrSub_err_true {α : Type*} [DecidableEq α] {n : ℕ} (ℓ : ℕ)
    (s : Finset α) (P : α → MvPolynomial (Fin n) (ZMod 2)) (x : BitString n)
    (v : s → Bool) (hP : ∀ a : s, evalBitString (P a.1) x = bitVal (ZMod 2) (v a))
    (hv : ∃ a₀ : s, v a₀ = true) :
    (#(univ.filter (fun R : Fin ℓ → s → Bool ↦
      evalBitString (razborovOrSub ℓ s P R) x ≠ 1)) : ℝ) /
      (Fintype.card (Fin ℓ → s → Bool) : ℝ) = (1 / 2 : ℝ) ^ ℓ := by
  classical
  rcases hv with ⟨a₀, ha₀⟩
  let good1 : (s → Bool) → Prop := fun r ↦
    (∑ a : s, if r a then bitVal (ZMod 2) (v a) else 0) = 0
  have hev : ∀ R : Fin ℓ → s → Bool,
      (evalBitString (razborovOrSub ℓ s P R) x ≠ 1) ↔ ∀ t : Fin ℓ, good1 (R t) := fun R ↦ by
    rw [razborovOrSub, evalBitString_sub, evalBitString_one, evalBitString_prod]
    have hprod_eval :
        (∏ t : Fin ℓ, evalBitString (1 - ∑ a : s, if R t a then P a.1 else 0) x) =
        ∏ t : Fin ℓ, (1 - ∑ a : s, if R t a then bitVal (ZMod 2) (v a) else 0) := by
      refine prod_congr rfl fun t _ ↦ ?_
      rw [evalBitString_sub, evalBitString_one, evalBitString_sum]
      congr 1; refine sum_congr rfl fun a _ ↦ ?_
      split_ifs
      · exact hP a
      · exact evalBitString_zero x
    rw [hprod_eval]
    have hz2 : ∀ u : ZMod 2, (1 - u ≠ 1) ↔ u = 1 := fun u ↦ by
      rcases zmod2_eq_zero_or_one u with h0 | h1 <;> subst_vars <;> decide
    rw [hz2]
    have hz2_prod : ∀ g : Fin ℓ → ZMod 2, (∏ t : Fin ℓ, g t = 1) ↔ ∀ t : Fin ℓ, g t = 1 := by
      intro g; constructor
      · intro h t
        rcases zmod2_eq_zero_or_one (g t) with h0 | h1
        · have hp : ∏ i : Fin ℓ, g i = 0 := prod_eq_zero (mem_univ t) h0
          rw [hp] at h; exact absurd h (by decide)
        · exact h1
      · intro h; exact prod_eq_one fun t _ ↦ h t
    rw [hz2_prod]
    refine forall_congr' fun t ↦ ?_
    dsimp only [good1]
    have hs : ∀ u : ZMod 2, (1 - u = 1) ↔ u = 0 := fun u ↦ by
      rcases zmod2_eq_zero_or_one u with h0 | h1 <;> subst_vars <;> decide
    exact hs _
  have hfilt : univ.filter (fun R : Fin ℓ → s → Bool ↦
      evalBitString (razborovOrSub ℓ s P R) x ≠ 1) =
      Fintype.piFinset (fun _ : Fin ℓ ↦ univ.filter good1) := by
    ext R; simp [hev, Fintype.mem_piFinset]
  rw [hfilt, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  have h2r : 2 * (#(univ.filter good1) : ℝ) = (Fintype.card (s → Bool) : ℝ) := by
    exact_mod_cast card_subsum_zero_eq s v a₀ ha₀
  have hcard_pos : (0 : ℝ) < (Fintype.card (s → Bool) : ℝ) := by positivity
  have hratio : (#(univ.filter good1) : ℝ) / (Fintype.card (s → Bool) : ℝ) = 1 / 2 := by
    linarith [show (#(univ.filter good1) : ℝ) / (Fintype.card (s → Bool) : ℝ) * 2 = 1 by
      rw [div_mul_eq_mul_div, mul_comm, h2r, div_self hcard_pos.ne']]
  rw [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow,
    ← div_pow, hratio]

theorem half_pow_ceil_logb_le {ε : ℝ} (hε : 0 < ε) :
    (1 / 2 : ℝ) ^ Nat.ceil (Real.logb 2 (1 / ε)) ≤ ε := by
  set ℓ : ℕ := Nat.ceil (Real.logb 2 (1 / ε))
  by_cases hε1 : 1 ≤ ε
  · have hle : Real.logb 2 (1 / ε) ≤ 0 := by
      rw [Real.logb, div_nonpos_iff]; right
      exact ⟨Real.log_nonpos (by positivity) (by rw [div_le_one hε]; exact hε1),
        (Real.log_pos (by norm_num)).le⟩
    have hℓ0 : ℓ = 0 := Nat.ceil_eq_zero.mpr hle
    rw [hℓ0, pow_zero]; exact hε1
  · push Not at hε1
    have hrpow : (2 : ℝ) ^ Real.logb 2 (1 / ε) ≤ (2 : ℝ) ^ (ℓ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    rw [Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr hε),
      Real.rpow_natCast] at hrpow
    rw [one_div_pow, one_div_le (by positivity) hε]
    exact hrpow

/-- Razborov's explicit one-sided `(0, (1/2)^ℓ)`-error probabilistic polynomial for `orFun m`
of degree at most `ℓ`. -/
noncomputable def razborovOrDist (m ℓ : ℕ) : ProbPoly (ZMod 2) m :=
  multilinearizeProbPoly
    (ProbPoly.ofUniform (fun R : Fin ℓ → Fin m → Bool ↦
      razborovOrSub ℓ (univ : Finset (Fin m)) (fun i ↦ X i) (fun t a ↦ R t a.1)))

theorem degree_razborovOrDist_le (m ℓ : ℕ) : (razborovOrDist m ℓ).degree ≤ ℓ := by
  refine (degree_multilinearizeProbPoly_le _).trans (ProbPoly.degree_ofUniform_le _ fun R ↦ ?_)
  have h := totalDegree_razborovOrSub_le (univ : Finset (Fin m))
    (fun i ↦ (X i : MvPolynomial (Fin m) (ZMod 2))) (fun t a ↦ R t a.1)
    (fun i _ ↦ totalDegree_X_le i)
  rwa [mul_one] at h

theorem approximates_razborovOrDist (m ℓ : ℕ) :
    ApproximatesTwoSided (razborovOrDist m ℓ) 0 ((1 / 2 : ℝ) ^ ℓ) (orFun m) := by
  classical
  refine ⟨fun Q hQ ↦ mem_restrictDegree_multilinearizeProbPoly _ hQ, ?_, ?_⟩
  · intro x hx
    rw [razborovOrDist, errorProb_multilinearizeProbPoly, errorProb_eq_prob,
      ProbPoly.prob_ofUniform]
    have hemp : univ.filter (fun R : Fin ℓ → Fin m → Bool ↦
        evalBitString (razborovOrSub ℓ univ (fun i ↦ X i) (fun t a ↦ R t a.1)) x ≠
          bitVal (ZMod 2) (orFun m x)) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro R hR
      apply (mem_filter.mp hR).2
      rw [hx, evalBitString_razborovOrSub_false]
      · simp [bitVal]
      · intro i _
        have hxi : x i = false := by
          by_contra hxt
          have htrue : orFun m x = true :=
            orFun_eq_true_iff.mpr ⟨i, Bool.eq_true_of_not_eq_false hxt⟩
          rw [hx] at htrue; exact Bool.false_ne_true htrue
        simp [evalBitString_X, hxi, bitVal]
    simp [hemp]
  · intro x hx
    rw [razborovOrDist, errorProb_multilinearizeProbPoly, errorProb_eq_prob,
      ProbPoly.prob_ofUniform, hx]
    rcases orFun_eq_true_iff.mp hx with ⟨i₀, hi₀⟩
    let U := {i : Fin m // i ∈ (univ : Finset (Fin m))}
    let eqvIdx : U ≃ Fin m := ⟨fun a ↦ a.1, fun i ↦ ⟨i, mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let eqv : (Fin ℓ → Fin m → Bool) ≃ (Fin ℓ → U → Bool) :=
      Equiv.piCongrRight fun _ ↦ Equiv.piCongrLeft (fun _ ↦ Bool) eqvIdx.symm
    have hcard := card_razborovOrSub_err_true ℓ (univ : Finset (Fin m))
      (fun i ↦ (X i : MvPolynomial (Fin m) (ZMod 2))) x (fun a ↦ x a.1)
      (fun a ↦ evalBitString_X a.1 x) ⟨⟨i₀, mem_univ i₀⟩, hi₀⟩
    have hbij : #(univ.filter (fun R : Fin ℓ → Fin m → Bool ↦
        evalBitString (razborovOrSub ℓ univ (fun i ↦ X i) (fun t a ↦ R t a.1)) x ≠
          bitVal (ZMod 2) true)) =
        #(univ.filter (fun R : Fin ℓ → U → Bool ↦
          evalBitString (razborovOrSub ℓ univ (fun i ↦ X i) R) x ≠ 1)) := by
      refine Finset.card_bij (fun R _ ↦ eqv R) ?_ (fun _ _ _ _ h ↦ eqv.injective h) ?_
      · intro R hR
        simp only [mem_filter, mem_univ, true_and, bitVal, ↓reduceIte] at hR ⊢
        exact hR
      · intro R hR
        refine ⟨eqv.symm R, mem_filter.mpr ⟨mem_univ _, ?_⟩, eqv.apply_symm_apply R⟩
        simp only [mem_filter, mem_univ, true_and] at hR
        simpa [eqv, eqvIdx, bitVal] using hR
    rw [hbij, show (Fintype.card (Fin ℓ → Fin m → Bool) : ℝ) =
      (Fintype.card (Fin ℓ → U → Bool) : ℝ) from by exact_mod_cast Fintype.card_congr eqv, hcard]

/-- Razborov's explicit one-sided `((1/2)^ℓ, 0)`-error probabilistic polynomial for `andFun m`
of degree at most `ℓ`. -/
noncomputable def razborovAndDist (m ℓ : ℕ) : ProbPoly (ZMod 2) m :=
  multilinearizeProbPoly
    ((razborovOrDist m ℓ).mapPoly (fun Q ↦ 1 - MvPolynomial.bind₁ (fun i ↦ 1 - X i) Q))

theorem degree_razborovAndDist_le (m ℓ : ℕ) : (razborovAndDist m ℓ).degree ≤ ℓ := by
  refine (degree_multilinearizeProbPoly_le _).trans (ProbPoly.degree_mapPoly_le _ _ fun Q hQ ↦ ?_)
  refine (totalDegree_one_sub_le _).trans ?_
  have h1 : ∀ i : Fin m, (1 - (X i : MvPolynomial (Fin m) (ZMod 2))).totalDegree ≤ 1 := fun i ↦
    (totalDegree_one_sub_le _).trans (totalDegree_X_le i)
  have hbind := totalDegree_bind₁_le_local (fun i ↦ 1 - (X i : MvPolynomial (Fin m) (ZMod 2))) Q h1
  rw [mul_one] at hbind
  exact hbind.trans
    (((razborovOrDist m ℓ).totalDegree_le_degree hQ).trans (degree_razborovOrDist_le m ℓ))

theorem approximates_razborovAndDist (m ℓ : ℕ) :
    ApproximatesTwoSided (razborovAndDist m ℓ) ((1 / 2 : ℝ) ^ ℓ) 0 (andFun m) := by
  have hdemorgan : ∀ x : BitString m, andFun m x = !(orFun m (fun i ↦ !(x i))) := fun x ↦ by
    cases h : andFun m x
    · symm; rw [Bool.not_eq_false', orFun_eq_true_iff]
      by_contra hall; push Not at hall
      have ht : andFun m x = true := andFun_eq_true_iff.mpr fun i ↦ by
        by_contra hfi; exact hall i (by simp [Bool.eq_false_of_not_eq_true hfi])
      rw [ht] at h; exact Bool.false_ne_true h.symm
    · symm; rw [Bool.not_eq_true']
      have hall := andFun_eq_true_iff.mp h
      by_contra hne
      rcases orFun_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hne) with ⟨i, hi⟩
      simp [hall i] at hi
  have herr : ∀ x : BitString m,
      (razborovAndDist m ℓ).errorProb (andFun m) x =
        (razborovOrDist m ℓ).errorProb (orFun m) (fun i ↦ !(x i)) := fun x ↦ by
    rw [razborovAndDist, errorProb_multilinearizeProbPoly, errorProb_eq_prob,
      ProbPoly.prob_mapPoly, errorProb_eq_prob]
    congr 1; ext Q
    rw [evalBitString_sub, evalBitString_one, evalBitString_bind₁, hdemorgan x]
    have hpt : (fun i ↦ evalBitString (1 - (X i : MvPolynomial (Fin m) (ZMod 2))) x) =
        bitPoint (fun i ↦ !(x i)) := by
      ext i; rw [evalBitString_sub, evalBitString_one, evalBitString_X]
      cases hxi : x i <;> simp [hxi, bitPoint, bitVal]
    change (1 - MvPolynomial.eval (fun i ↦ evalBitString (1 - X i) x) Q ≠
      bitVal (ZMod 2) (!(orFun m (fun i ↦ !(x i))))) ↔
      evalBitString Q (fun i ↦ !(x i)) ≠ bitVal (ZMod 2) (orFun m (fun i ↦ !(x i)))
    rw [hpt]
    cases orFun m (fun i ↦ !(x i))
    · change (1 - evalBitString Q (fun i ↦ !(x i)) ≠ 1) ↔ evalBitString Q (fun i ↦ !(x i)) ≠ 0
      rw [ne_eq, ne_eq, sub_eq_self]
    · change (1 - evalBitString Q (fun i ↦ !(x i)) ≠ 0) ↔ evalBitString Q (fun i ↦ !(x i)) ≠ 1
      rw [ne_eq, ne_eq, sub_eq_zero, eq_comm]
  refine ⟨fun Q hQ ↦ mem_restrictDegree_multilinearizeProbPoly _ hQ, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [herr x]
    have hnot : orFun m (fun i ↦ !(x i)) = true := by rw [hdemorgan x] at hx; simpa using hx
    exact (approximates_razborovOrDist m ℓ).2.2 _ hnot
  · rw [herr x]
    have hnot : orFun m (fun i ↦ !(x i)) = false := by rw [hdemorgan x] at hx; simpa using hx
    exact (approximates_razborovOrDist m ℓ).2.1 _ hnot

/-- **Lemma 14 (Razborov, OR).** For every `m : ℕ` and `ε > 0`,
`twoSidedProbDegree 0 ε (orFun m) ≤ ⌈log₂(1 / ε)⌉`. -/
theorem lemma14_or {m : ℕ} {ε : ℝ} (hε : 0 < ε) :
    twoSidedProbDegree 0 ε (orFun m) ≤ Nat.ceil (Real.logb 2 (1 / ε)) :=
  twoSidedProbDegree_le_of_approximates (degree_razborovOrDist_le m _)
    ((approximates_razborovOrDist m _).mono le_rfl (half_pow_ceil_logb_le hε))

/-- **Lemma 14 (Razborov, AND).** For every `m : ℕ` and `ε > 0`,
`twoSidedProbDegree ε 0 (andFun m) ≤ ⌈log₂(1 / ε)⌉`. -/
theorem lemma14_and {m : ℕ} {ε : ℝ} (hε : 0 < ε) :
    twoSidedProbDegree ε 0 (andFun m) ≤ Nat.ceil (Real.logb 2 (1 / ε)) :=
  twoSidedProbDegree_le_of_approximates (degree_razborovAndDist_le m _)
    ((approximates_razborovAndDist m _).mono (half_pow_ceil_logb_le hε) le_rfl)

/-! ### Compositional one-sided Razborov lemmas for single gates -/

/-- Composing a `(δ₀, δ₁)`-error probabilistic polynomial through negation swaps `(δ₀, δ₁)`. -/
theorem approx_compl_gate {n : ℕ} {f : BooleanFunction n} {P : ProbPoly (ZMod 2) n}
    {ε₀ ε₁ : ℝ} (hP : ApproximatesTwoSided P ε₀ ε₁ f) :
    ∃ Q : ProbPoly (ZMod 2) n,
      Q.degree ≤ P.degree ∧ ApproximatesTwoSided Q ε₁ ε₀ (fun x ↦ !(f x)) := by
  let Q : ProbPoly (ZMod 2) n := multilinearizeProbPoly (P.mapPoly (fun R ↦ 1 - R))
  have herr : ∀ x : BitString n, Q.errorProb (fun y ↦ !(f y)) x = P.errorProb f x := fun x ↦ by
    dsimp only [Q]
    rw [errorProb_multilinearizeProbPoly, errorProb_eq_prob, errorProb_eq_prob,
      ProbPoly.prob_mapPoly]
    congr 1; ext R; rw [evalBitString_sub, evalBitString_one]
    cases f x
    · simp only [Bool.not_false, bitVal, ↓reduceIte, Bool.false_eq_true, ne_eq, sub_eq_self]
    · simp only [Bool.not_true, bitVal, Bool.false_eq_true, ↓reduceIte]
      rw [ne_eq, ne_eq, sub_eq_zero, eq_comm]
  refine ⟨Q, (degree_multilinearizeProbPoly_le _).trans
    (ProbPoly.degree_mapPoly_le P _ fun R hR ↦
      (totalDegree_one_sub_le R).trans (P.totalDegree_le_degree hR)),
    fun R hR ↦ mem_restrictDegree_multilinearizeProbPoly _ hR,
    fun x hx ↦ by
      have hfx : f x = true := by cases h : f x <;> simp_all
      rw [herr x]; exact hP.2.2 x hfx,
    fun x hx ↦ by
      have hfx : f x = false := by cases h : f x <;> simp_all
      rw [herr x]; exact hP.2.1 x hfx⟩

private theorem approx_compose_twoSided {k n : ℕ} {f : BooleanFunction k}
    {g : Fin k → BooleanFunction n} {F : ProbPoly (ZMod 2) k}
    {Pg : Fin k → ProbPoly (ZMod 2) n} {ε₀ ε₁ δ : ℝ} {dF dG : ℕ}
    (hFd : F.degree ≤ dF) (hF : ApproximatesTwoSided F ε₀ ε₁ f)
    (hGd : ∀ i, (Pg i).degree ≤ dG) (hG : ∀ i, ApproximatesTwoSided (Pg i) δ δ (g i)) :
    ∃ Q : ProbPoly (ZMod 2) n,
      Q.degree ≤ dF * dG ∧
      ApproximatesTwoSided Q (ε₀ + k * δ) (ε₁ + k * δ) (fun x ↦ f (fun i ↦ g i x)) := by
  classical
  let Ω := F.dist.support × (∀ i : Fin k, (Pg i).dist.support)
  let wG (qG : ∀ i : Fin k, (Pg i).dist.support) : ℝ := ∏ i : Fin k, (Pg i).dist (qG i).1
  let w (ω : Ω) : ℝ := F.dist ω.1.1 * wG ω.2
  have hwG_nn : ∀ qG, 0 ≤ wG qG := fun qG ↦ prod_nonneg fun i _ ↦ (Pg i).weight_nonneg (qG i).1
  have hwG_sum : ∑ qG : (∀ i : Fin k, (Pg i).dist.support), wG qG = 1 := by
    dsimp only [wG]
    rw [← Fintype.prod_sum (fun i (q : (Pg i).dist.support) ↦ (Pg i).dist q.1)]
    exact prod_eq_one fun i _ ↦ (sum_attach (Pg i).dist.support (Pg i).dist).trans (Pg i).sum_eq_one
  have hwF_sum : ∑ qF : F.dist.support, F.dist qF.1 = 1 :=
    (sum_attach F.dist.support F.dist).trans F.sum_eq_one
  have hw_nn : ∀ ω : Ω, 0 ≤ w ω := fun ω ↦ mul_nonneg (F.weight_nonneg ω.1.1) (hwG_nn ω.2)
  have hw_sum : ∑ ω : Ω, w ω = 1 := by
    dsimp only [w]; rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hwG_sum, mul_one]; exact hwF_sum
  let combine (ω : Ω) : MvPolynomial (Fin n) (ZMod 2) :=
    MvPolynomial.bind₁ (fun i : Fin k ↦ (ω.2 i).1) ω.1.1
  let Ph : ProbPoly (ZMod 2) n := multilinearizeProbPoly (ProbPoly.ofFinDist w hw_nn hw_sum combine)
  have hPh_deg : Ph.degree ≤ dF * dG := by
    refine (degree_multilinearizeProbPoly_le _).trans (ProbPoly.degree_ofFinDist_le fun ω _ ↦ ?_)
    have h0 : ω.1.1.totalDegree ≤ dF := (F.totalDegree_le_degree ω.1.2).trans hFd
    have hi : ∀ i : Fin k, (ω.2 i).1.totalDegree ≤ dG := fun i ↦
      ((Pg i).totalDegree_le_degree (ω.2 i).2).trans (hGd i)
    exact (totalDegree_bind₁_le_local _ _ hi).trans (Nat.mul_le_mul_right dG h0)
  have hpt : ∀ x : BitString n,
      Ph.errorProb (fun x ↦ f (fun i ↦ g i x)) x ≤ F.errorProb f (fun i ↦ g i x) + k * δ := by
    intro x
    rw [errorProb_multilinearizeProbPoly, errorProb_eq_prob, ProbPoly.prob_ofFinDist]
    let y : BitString k := fun i ↦ g i x
    let badF : Finset Ω := univ.filter (fun ω : Ω ↦ evalBitString ω.1.1 y ≠ bitVal (ZMod 2) (f y))
    let badG : Finset Ω := univ.filter (fun ω : Ω ↦
      ∃ i : Fin k, evalBitString (ω.2 i).1 x ≠ bitVal (ZMod 2) (g i x))
    have hsub : univ.filter (fun ω : Ω ↦ evalBitString (combine ω) x ≠ bitVal (ZMod 2) (f y)) ⊆
        badF ∪ badG := by
      intro ω hω
      rw [mem_union]; by_contra hboth; push Not at hboth
      have h1 : evalBitString ω.1.1 y = bitVal (ZMod 2) (f y) := by
        have := hboth.1; simp only [badF, mem_filter, mem_univ, true_and,
          not_not] at this; exact this
      have h2 : ∀ i : Fin k, evalBitString (ω.2 i).1 x = bitVal (ZMod 2) (g i x) := by
        have := hboth.2; simp only [badG, mem_filter, mem_univ, true_and, not_exists,
          not_not] at this
        exact this
      apply (mem_filter.mp hω).2
      dsimp only [combine]; rw [evalBitString_bind₁]
      have hcoord : (fun i : Fin k ↦ evalBitString (ω.2 i).1 x) = bitPoint y := funext h2
      rw [hcoord]; exact h1
    have hsum_F : ∑ ω ∈ badF, w ω = F.errorProb f y := by
      dsimp only [badF, w]
      rw [sum_filter, Fintype.sum_prod_type]
      have hite : ∀ (qF : F.dist.support) (qG : ∀ i : Fin k, (Pg i).dist.support),
          (if evalBitString qF.1 y ≠ bitVal (ZMod 2) (f y) then F.dist qF.1 * wG qG else 0) =
          (if evalBitString qF.1 y ≠ bitVal (ZMod 2) (f y) then F.dist qF.1 else 0) * wG qG := by
        intro qF qG; split_ifs <;> ring
      simp_rw [hite, ← Finset.mul_sum, hwG_sum, mul_one, errorProb_eq_prob,
        ProbPoly.prob_eq_expect, expect_eq_sum, ← sum_attach F.dist.support]
      exact sum_congr rfl fun qF _ ↦ by split_ifs <;> ring
    have hsum_G : ∑ ω ∈ badG, w ω ≤ k * δ := by
      dsimp only [badG, w]
      rw [sum_filter, Fintype.sum_prod_type]
      have hite : ∀ (qF : F.dist.support) (qG : ∀ i : Fin k, (Pg i).dist.support),
          (if ∃ i : Fin k, evalBitString (qG i).1 x ≠ bitVal (ZMod 2) (g i x) then
            F.dist qF.1 * wG qG else 0) =
          F.dist qF.1 *
            (if ∃ i : Fin k, evalBitString (qG i).1 x ≠ bitVal (ZMod 2) (g i x) then
              wG qG else 0) := fun qF qG ↦ by split_ifs <;> ring
      simp_rw [hite, ← Finset.mul_sum, ← Finset.sum_mul, hwF_sum, one_mul, ← sum_filter]
      have hle_sum := ProbPoly.sum_exists_coord_event_le (m := fun _ : Fin k ↦ n) Pg
        (fun i Qi ↦ evalBitString Qi x ≠ bitVal (ZMod 2) (g i x))
      refine hle_sum.trans ?_
      calc ∑ i : Fin k, (Pg i).prob (fun Qi ↦ evalBitString Qi x ≠ bitVal (ZMod 2) (g i x))
          ≤ ∑ _i : Fin k, δ := sum_le_sum fun i _ ↦ by
            cases hgi : g i x
            · simpa [errorProb_eq_prob, hgi] using (hG i).2.1 x hgi
            · simpa [errorProb_eq_prob, hgi] using (hG i).2.2 x hgi
        _ = k * δ := by simp
    have hu := sum_union_inter (s₁ := badF) (s₂ := badG) (f := w)
    have hnn : 0 ≤ ∑ ω ∈ badF ∩ badG, w ω := sum_nonneg fun ω _ ↦ hw_nn ω
    calc ∑ ω ∈ univ.filter (fun ω : Ω ↦ evalBitString (combine ω) x ≠ bitVal (ZMod 2) (f y)), w ω
        ≤ ∑ ω ∈ badF ∪ badG, w ω := sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦ hw_nn ω
      _ ≤ (∑ ω ∈ badF, w ω) + (∑ ω ∈ badG, w ω) := by linarith
      _ ≤ F.errorProb f y + k * δ := add_le_add hsum_F.le hsum_G
  refine ⟨Ph, hPh_deg, fun R hR ↦ mem_restrictDegree_multilinearizeProbPoly _ hR,
    fun x hx ↦ (hpt x).trans (add_le_add (hF.2.1 _ hx) le_rfl),
    fun x hx ↦ (hpt x).trans (add_le_add (hF.2.2 _ hx) le_rfl)⟩

/-- Composing `k` `(δ, δ)`-error degree-`≤ D` probabilistic polynomials through a `PARITY` gate
gives a `(k * δ, k * δ)`-error probabilistic polynomial of degree `≤ D`. -/
theorem approx_parity_gate {k n : ℕ} {g : Fin k → BooleanFunction n}
    {Pg : Fin k → ProbPoly (ZMod 2) n} {δ : ℝ} {D : ℕ}
    (hdeg : ∀ i, (Pg i).degree ≤ D) (hP : ∀ i, ApproximatesTwoSided (Pg i) δ δ (g i)) :
    ∃ Q : ProbPoly (ZMod 2) n,
      Q.degree ≤ D ∧
      ApproximatesTwoSided Q (k * δ) (k * δ)
        (fun x ↦ decide ((univ.filter fun i ↦ g i x = true).card % 2 ≠ 0)) := by
  let parityFun : BooleanFunction k :=
    fun y ↦ decide ((univ.filter fun i ↦ y i = true).card % 2 ≠ 0)
  let Ppar : ProbPoly (ZMod 2) k :=
    multilinearizeProbPoly (ProbPoly.pure (∑ i : Fin k, (X i : MvPolynomial (Fin k) (ZMod 2))))
  have hPpar_deg : Ppar.degree ≤ 1 := by
    refine (degree_multilinearizeProbPoly_le _).trans ?_
    rw [ProbPoly.degree_pure]
    exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ totalDegree_X_le i)
  have hPpar_exact : ∀ y : BitString k,
      evalBitString (∑ i : Fin k, (X i : MvPolynomial (Fin k) (ZMod 2))) y =
        bitVal (ZMod 2) (parityFun y) := fun y ↦ by
    rw [evalBitString_sum]
    have hsum : (∑ i : Fin k, evalBitString (X i : MvPolynomial (Fin k) (ZMod 2)) y) =
        ((univ.filter (fun i : Fin k ↦ y i = true)).card : ZMod 2) := by
      rw [← Finset.sum_boole]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [evalBitString_X]; cases y i <;> simp [bitVal]
    rw [hsum]
    by_cases hmod : (univ.filter (fun i : Fin k ↦ y i = true)).card % 2 = 0
    · have h0 : ((univ.filter (fun i : Fin k ↦ y i = true)).card : ZMod 2) = 0 :=
        (ZMod.natCast_eq_zero_iff _ 2).mpr (Nat.dvd_of_mod_eq_zero hmod)
      simp [parityFun, hmod, h0, bitVal]
    · have h1 : ((univ.filter (fun i : Fin k ↦ y i = true)).card : ZMod 2) = 1 :=
        zmod2_natCast_eq_one_of_mod_ne_zero hmod
      simp [parityFun, hmod, h1, bitVal]
  have hPpar_app : ApproximatesTwoSided Ppar 0 0 parityFun :=
    ⟨fun Q hQ ↦ mem_restrictDegree_multilinearizeProbPoly _ hQ,
      fun y _ ↦ by
        rw [errorProb_multilinearizeProbPoly]
        exact ProbPoly.approximates_pure hPpar_exact le_rfl y,
      fun y _ ↦ by
        rw [errorProb_multilinearizeProbPoly]
        exact ProbPoly.approximates_pure hPpar_exact le_rfl y⟩
  obtain ⟨Q, hQdeg, hQapp⟩ := approx_compose_twoSided hPpar_deg hPpar_app hdeg hP
  exact ⟨Q, by simpa using hQdeg, by simpa [parityFun] using hQapp⟩

/-- Composing `k` `(δ, δ)`-error degree-`≤ D` probabilistic polynomials through an `OR` gate
gives a `(k * δ, k * δ + ε)`-error probabilistic polynomial of degree `≤ ⌈log₂(1/ε)⌉ * D`. -/
theorem approx_or_gate {k n : ℕ} {g : Fin k → BooleanFunction n}
    {Pg : Fin k → ProbPoly (ZMod 2) n} {δ ε : ℝ} (hε : 0 < ε) {D : ℕ}
    (hdeg : ∀ i, (Pg i).degree ≤ D) (hP : ∀ i, ApproximatesTwoSided (Pg i) δ δ (g i)) :
    ∃ Q : ProbPoly (ZMod 2) n,
      Q.degree ≤ Nat.ceil (Real.logb 2 (1 / ε)) * D ∧
      ApproximatesTwoSided Q (k * δ) (k * δ + ε) (fun x ↦ orFun k (fun i ↦ g i x)) := by
  set ℓ : ℕ := Nat.ceil (Real.logb 2 (1 / ε))
  obtain ⟨Q, hQdeg, hQapp⟩ := approx_compose_twoSided (degree_razborovOrDist_le k ℓ)
    ((approximates_razborovOrDist k ℓ).mono le_rfl (half_pow_ceil_logb_le hε)) hdeg hP
  exact ⟨Q, hQdeg, by simpa [add_comm] using hQapp⟩

/-- Composing `k` `(δ, δ)`-error degree-`≤ D` probabilistic polynomials through an `AND` gate
gives a `(k * δ + ε, k * δ)`-error probabilistic polynomial of degree `≤ ⌈log₂(1/ε)⌉ * D`. -/
theorem approx_and_gate {k n : ℕ} {g : Fin k → BooleanFunction n}
    {Pg : Fin k → ProbPoly (ZMod 2) n} {δ ε : ℝ} (hε : 0 < ε) {D : ℕ}
    (hdeg : ∀ i, (Pg i).degree ≤ D) (hP : ∀ i, ApproximatesTwoSided (Pg i) δ δ (g i)) :
    ∃ Q : ProbPoly (ZMod 2) n,
      Q.degree ≤ Nat.ceil (Real.logb 2 (1 / ε)) * D ∧
      ApproximatesTwoSided Q (k * δ + ε) (k * δ) (fun x ↦ andFun k (fun i ↦ g i x)) := by
  set ℓ : ℕ := Nat.ceil (Real.logb 2 (1 / ε))
  obtain ⟨Q, hQdeg, hQapp⟩ := approx_compose_twoSided (degree_razborovAndDist_le k ℓ)
    ((approximates_razborovAndDist k ℓ).mono (half_pow_ceil_logb_le hε) le_rfl) hdeg hP
  exact ⟨Q, hQdeg, by simpa [add_comm] using hQapp⟩

end Papers.lipics_ccc_2019_23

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
public import PaperLib.Computability.Circuit.UnboundedFanIn
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Muroga's Weight Bound, Lemma 6, CRT Prime Bound, and Carry-Save / Lookahead Adder

This module provides the arithmetic and bounded-fan-in circuit foundations for Section 2.2 of
Oliveira–Santhanam–Srinivasan (CCC 2019) under standard Lean axioms:

* `exists_int_weights_of_isLinearThresholdFun`, `exists_int_weights_of_isExactThresholdFun`:
  Muroga's integer-weight bound (`|w_i|, |t| ≤ (n + 1)!`).
* `lemma6_ltf_or_of_exactThreshold`: **Lemma 6** (Hansen–Podolskii [13, Theorem 7]), expressing
  every linear threshold function as an OR of `O((n + 1)^3)` exact threshold functions.
* `prime_prod_gt_mul_factorial`, `int_eq_iff_mod_primes_eq`: elementary Chinese Remainder
  Theorem prime-product bound for `p ≤ 16 (n + 5)^2`.
* `multiAddCircuit`, `multiAddCircuit_bounded`, `multiAddCircuit_eval`: logarithmic-depth
  fan-in-2 carry-save + carry-lookahead binary adder for summing `M` `B`-bit numbers.
-/

public section

namespace Papers.lipics_ccc_2019_23

open Finset BooleanCircuit
open Cslib (BitString BooleanFunction)

/-! ### Section 1: Muroga's Integer-Weight Bound via Vertex / Cramer Reduction -/

private noncomputable def snocFun {k : ℕ} {α : Type*} (A : Fin k → α) (a : α) :
    Fin (k + 1) → α :=
  Fin.snoc (α := fun _ ↦ α) A a

private lemma snocFun_castSucc {k : ℕ} {α : Type*} (A : Fin k → α) (a : α) (i : Fin k) :
    snocFun A a i.castSucc = A i := by
  simp [snocFun]

private lemma snocFun_last {k : ℕ} {α : Type*} (A : Fin k → α) (a : α) :
    snocFun A a (Fin.last k) = a := by
  simp [snocFun]

private lemma linearIndependent_snoc_of_dot_ne_zero {k m : ℕ}
    {A : Fin k → (Fin m → ℝ)} (hA : LinearIndependent ℝ A)
    {a : Fin m → ℝ} {d : Fin m → ℝ}
    (hAd : ∀ r : Fin k, ∑ j : Fin m, A r j * d j = 0)
    (had : ∑ j : Fin m, a j * d j ≠ 0) :
    LinearIndependent ℝ (snocFun A a) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hdot : ∑ r : Fin (k + 1), c r * (∑ j : Fin m, snocFun A a r j * d j) = 0 := by
    have h0 : ∑ j : Fin m, (∑ r : Fin (k + 1), c r • snocFun A a r) j * d j = 0 := by
      rw [hc]; simp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul] at h0
    rw [Finset.sum_comm] at h0
    convert h0 using 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Fin.sum_univ_castSucc] at hdot
  have hfirst : (∑ r : Fin k, c r.castSucc * ∑ j : Fin m, snocFun A a r.castSucc j * d j) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by simp [snocFun_castSucc, hAd r]
  rw [hfirst, zero_add, snocFun_last] at hdot
  have hlast : c (Fin.last k) = 0 := (mul_eq_zero.mp hdot).resolve_right had
  rw [Fin.sum_univ_castSucc, hlast, zero_smul, add_zero] at hc
  have hc' : ∀ r : Fin k, c r.castSucc = 0 := by
    rw [Fintype.linearIndependent_iff] at hA
    exact hA _ (by simpa [snocFun_castSucc] using hc)
  exact fun r ↦ Fin.lastCases hlast (fun i ↦ hc' i) r

private lemma exists_orth_vec_of_lt {k m : ℕ} (hkm : k < m) (A : Fin k → (Fin m → ℝ)) :
    ∃ d : Fin m → ℝ, d ≠ 0 ∧ ∀ r : Fin k, ∑ j : Fin m, A r j * d j = 0 := by
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun d r ↦ ∑ j : Fin m, A r j * d j
      map_add' := fun x y ↦ by ext r; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  have hfin : Module.finrank ℝ (Fin k → ℝ) < Module.finrank ℝ (Fin m → ℝ) := by simpa using hkm
  have hnotinj : ¬ Function.Injective L := fun hinj ↦ by
    have := LinearMap.finrank_le_finrank_of_injective hinj; omega
  rw [injective_iff_map_eq_zero] at hnotinj
  push Not at hnotinj
  obtain ⟨d, hdL, hd0⟩ := hnotinj
  exact ⟨d, hd0, fun r ↦ congr_fun hdL r⟩

private lemma snoc_step {k m : ℕ} {A : Fin k → (Fin m → ℤ)} {b : Fin k → ℤ}
    {a_new : Fin m → ℤ} {b_new : ℤ} {v d : Fin m → ℝ}
    (hA_bd : ∀ r j, |A r j| ≤ 1) (ha_bd : ∀ j, |a_new j| ≤ 1)
    (hb_rhs : ∀ r, b r = 0 ∨ b r = 1) (hb_new : b_new = 0 ∨ b_new = 1)
    (hA_ind : LinearIndependent ℝ (fun r : Fin k ↦ fun j : Fin m ↦ (A r j : ℝ)))
    (hAd : ∀ r : Fin k, ∑ j : Fin m, (A r j : ℝ) * d j = 0)
    (had : ∑ j : Fin m, (a_new j : ℝ) * d j ≠ 0)
    (hvA : ∀ r : Fin k, ∑ j : Fin m, (A r j : ℝ) * v j = (b r : ℝ))
    (hva : ∑ j : Fin m, (a_new j : ℝ) * v j = (b_new : ℝ)) :
    (∀ r j, |snocFun A a_new r j| ≤ 1) ∧
    (∀ r, snocFun b b_new r = 0 ∨ snocFun b b_new r = 1) ∧
    LinearIndependent ℝ (fun r : Fin (k + 1) ↦ fun j : Fin m ↦ (snocFun A a_new r j : ℝ)) ∧
    (∀ r, ∑ j : Fin m, (snocFun A a_new r j : ℝ) * v j = ((snocFun b b_new r : ℤ) : ℝ)) := by
  refine ⟨fun r j ↦ Fin.lastCases (by simpa [snocFun_last] using ha_bd j)
      (fun i ↦ by simpa [snocFun_castSucc] using hA_bd i j) r,
    fun r ↦ Fin.lastCases (by simpa [snocFun_last] using hb_new)
      (fun i ↦ by simpa [snocFun_castSucc] using hb_rhs i) r, ?_,
    fun r ↦ Fin.lastCases (by simpa [snocFun_last] using hva)
      (fun i ↦ by simpa [snocFun_castSucc] using hvA i) r⟩
  have hsnoc : (fun r : Fin (k + 1) ↦ fun j : Fin m ↦ (snocFun A a_new r j : ℝ)) =
      snocFun (fun r : Fin k ↦ fun j : Fin m ↦ (A r j : ℝ)) (fun j : Fin m ↦ (a_new j : ℝ)) := by
    ext r j; refine Fin.lastCases ?_ ?_ r <;> simp [snocFun_last, snocFun_castSucc]
  rw [hsnoc]
  exact linearIndependent_snoc_of_dot_ne_zero hA_ind hAd had

private lemma dot_add_smul {m : ℕ} (a : Fin m → ℤ) (v d : Fin m → ℝ) (t : ℝ) :
    ∑ j : Fin m, (a j : ℝ) * (v j + t * d j) =
      (∑ j : Fin m, (a j : ℝ) * v j) + t * ∑ j : Fin m, (a j : ℝ) * d j := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma lp_vertex_extension {m : ℕ} {ιE ιI : Type*} [Finite ιE] [Finite ιI]
    (E : ιE → (Fin m → ℤ)) (I : ιI → (Fin m → ℤ) × ℤ)
    (hE_bd : ∀ e j, |E e j| ≤ 1)
    (hI_bd : ∀ c j, |(I c).1 j| ≤ 1)
    (hI_rhs : ∀ c, (I c).2 = 0 ∨ (I c).2 = 1)
    (v₀ : Fin m → ℝ)
    (hv₀E : ∀ e, ∑ j : Fin m, (E e j : ℝ) * v₀ j = 0)
    (hv₀I : ∀ c, ((I c).2 : ℝ) ≤ ∑ j : Fin m, ((I c).1 j : ℝ) * v₀ j) :
    ∀ k ≤ m, ∃ (A : Fin k → (Fin m → ℤ)) (b : Fin k → ℤ) (v : Fin m → ℝ),
      (∀ r j, |A r j| ≤ 1) ∧
      (∀ r, b r = 0 ∨ b r = 1) ∧
      LinearIndependent ℝ (fun r : Fin k ↦ fun j : Fin m ↦ (A r j : ℝ)) ∧
      (∀ e, ∑ j : Fin m, (E e j : ℝ) * v j = 0) ∧
      (∀ c, ((I c).2 : ℝ) ≤ ∑ j : Fin m, ((I c).1 j : ℝ) * v j) ∧
      (∀ r, ∑ j : Fin m, (A r j : ℝ) * v j = (b r : ℝ)) := by
  let _instE : Fintype ιE := Fintype.ofFinite ιE
  let _instI : Fintype ιI := Fintype.ofFinite ιI
  intro k hk
  induction k with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, v₀, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r,
      linearIndependent_empty_type, hv₀E, hv₀I, fun r ↦ Fin.elim0 r⟩
  | succ k ih =>
    obtain ⟨A, b, v, hA_bd, hb_rhs, hA_ind, hvE, hvI, hvA⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨d, hd0, hAd⟩ := exists_orth_vec_of_lt hk (fun r j ↦ (A r j : ℝ))
    by_cases hE_hit : ∃ e : ιE, ∑ j : Fin m, (E e j : ℝ) * d j ≠ 0
    · obtain ⟨e, he⟩ := hE_hit
      have hs := snoc_step hA_bd (hE_bd e) hb_rhs (Or.inl rfl) hA_ind hAd he hvA
        (by simpa using hvE e)
      exact ⟨snocFun A (E e), snocFun b 0, v, hs.1, hs.2.1, hs.2.2.1, hvE, hvI, hs.2.2.2⟩
    · push Not at hE_hit
      by_cases hI_hit : ∃ c : ιI, ∑ j : Fin m, ((I c).1 j : ℝ) * d j ≠ 0
      · by_cases hI_tight : ∃ c : ιI, (∑ j : Fin m, ((I c).1 j : ℝ) * d j ≠ 0) ∧
            (∑ j : Fin m, ((I c).1 j : ℝ) * v j = ((I c).2 : ℝ))
        · obtain ⟨c, hc_d, hc_v⟩ := hI_tight
          have hs := snoc_step hA_bd (hI_bd c) hb_rhs (hI_rhs c) hA_ind hAd hc_d hvA hc_v
          exact ⟨snocFun A (I c).1, snocFun b (I c).2, v, hs.1, hs.2.1, hs.2.2.1, hvE, hvI,
            hs.2.2.2⟩
        · push Not at hI_tight
          obtain ⟨c₀, hc₀⟩ := hI_hit
          let d' : Fin m → ℝ := if ∑ j : Fin m, ((I c₀).1 j : ℝ) * d j < 0 then d else -d
          have hAd' : ∀ r : Fin k, ∑ j : Fin m, (A r j : ℝ) * d' j = 0 := fun r ↦ by
            dsimp only [d']; split_ifs <;> simp [mul_neg, hAd r]
          have hEd' : ∀ e : ιE, ∑ j : Fin m, (E e j : ℝ) * d' j = 0 := fun e ↦ by
            dsimp only [d']; split_ifs <;> simp [mul_neg, hE_hit e]
          have hc₀' : ∑ j : Fin m, ((I c₀).1 j : ℝ) * d' j < 0 := by
            dsimp only [d']; split_ifs with hneg
            · exact hneg
            · simpa [mul_neg] using lt_of_le_of_ne (not_lt.mp hneg) hc₀.symm
          let S : Finset ιI :=
            Finset.univ.filter (fun c ↦ ∑ j : Fin m, ((I c).1 j : ℝ) * d' j < 0)
          have hS : S.Nonempty := ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀'⟩⟩
          let ratio : ιI → ℝ := fun c ↦
            (∑ j : Fin m, ((I c).1 j : ℝ) * v j - ((I c).2 : ℝ)) /
              (-(∑ j : Fin m, ((I c).1 j : ℝ) * d' j))
          obtain ⟨c_star, hc_star_mem, hc_star_min⟩ := Finset.exists_min_image S ratio hS
          have hc_star_lt : ∑ j : Fin m, ((I c_star).1 j : ℝ) * d' j < 0 :=
            (Finset.mem_filter.mp hc_star_mem).2
          have hc_star_d_ne : ∑ j : Fin m, ((I c_star).1 j : ℝ) * d j ≠ 0 := by
            intro h0; dsimp only [d'] at hc_star_lt
            split_ifs at hc_star_lt <;> simp [mul_neg, h0] at hc_star_lt
          have ht_pos : 0 < ratio c_star := by
            have hne := hI_tight c_star hc_star_d_ne
            exact div_pos (sub_pos.mpr (lt_of_le_of_ne (hvI c_star) hne.symm))
              (neg_pos.mpr hc_star_lt)
          let t : ℝ := ratio c_star
          let v' : Fin m → ℝ := fun j ↦ v j + t * d' j
          have hv'E : ∀ e, ∑ j : Fin m, (E e j : ℝ) * v' j = 0 := fun e ↦ by
            rw [dot_add_smul, hvE e, hEd' e]; ring
          have hv'I : ∀ c, ((I c).2 : ℝ) ≤ ∑ j : Fin m, ((I c).1 j : ℝ) * v' j := by
            intro c; rw [dot_add_smul]
            by_cases hneg : ∑ j : Fin m, ((I c).1 j : ℝ) * d' j < 0
            · have hle : t ≤ ratio c :=
                hc_star_min c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg⟩)
              have hmul := (le_div_iff₀ (neg_pos.mpr hneg)).mp hle
              linarith
            · nlinarith [hvI c, not_lt.mp hneg]
          have hv'A : ∀ r : Fin k, ∑ j : Fin m, (A r j : ℝ) * v' j = (b r : ℝ) := fun r ↦ by
            rw [dot_add_smul, hvA r, hAd' r]; ring
          have hc_star_v' : ∑ j : Fin m, ((I c_star).1 j : ℝ) * v' j = ((I c_star).2 : ℝ) := by
            rw [dot_add_smul]
            have hne0 : ∑ j : Fin m, ((I c_star).1 j : ℝ) * d' j ≠ 0 := ne_of_lt hc_star_lt
            dsimp only [t, ratio]
            rw [div_neg, neg_mul, div_mul_cancel₀ _ hne0]; ring
          have hs := snoc_step hA_bd (hI_bd c_star) hb_rhs (hI_rhs c_star) hA_ind hAd
            hc_star_d_ne hv'A hc_star_v'
          exact ⟨snocFun A (I c_star).1, snocFun b (I c_star).2, v', hs.1, hs.2.1, hs.2.2.1,
            hv'E, hv'I, hs.2.2.2⟩
      · push Not at hI_hit
        have hj₀ : ∃ j₀ : Fin m, d j₀ ≠ 0 := by
          by_contra hnone; push Not at hnone; exact hd0 (funext hnone)
        obtain ⟨j₀, hj₀⟩ := hj₀
        let e_new : Fin m → ℤ := fun j ↦ if j = j₀ then 1 else 0
        let t : ℝ := -(v j₀) / d j₀
        let v' : Fin m → ℝ := fun j ↦ v j + t * d j
        have hv'E : ∀ e, ∑ j : Fin m, (E e j : ℝ) * v' j = 0 := fun e ↦ by
          rw [dot_add_smul, hvE e, hE_hit e]; ring
        have hv'I : ∀ c, ((I c).2 : ℝ) ≤ ∑ j : Fin m, ((I c).1 j : ℝ) * v' j := fun c ↦ by
          rw [dot_add_smul, hI_hit c, mul_zero, add_zero]; exact hvI c
        have hv'A : ∀ r : Fin k, ∑ j : Fin m, (A r j : ℝ) * v' j = (b r : ℝ) := fun r ↦ by
          rw [dot_add_smul, hvA r, hAd r]; ring
        have he_new_d : ∑ j : Fin m, (e_new j : ℝ) * d j ≠ 0 := by
          simpa [e_new] using hj₀
        have he_new_v' : ∑ j : Fin m, (e_new j : ℝ) * v' j = ((0 : ℤ) : ℝ) := by
          have hsum : ∑ j : Fin m, (e_new j : ℝ) * v' j = v' j₀ := by simp [e_new]
          rw [hsum, Int.cast_zero]; dsimp only [v', t]; field_simp [hj₀]; ring
        have hs := snoc_step hA_bd (fun j ↦ by dsimp only [e_new]; split_ifs <;> norm_num)
          hb_rhs (Or.inl rfl) hA_ind hAd he_new_d hv'A he_new_v'
        exact ⟨snocFun A e_new, snocFun b 0, v', hs.1, hs.2.1, hs.2.2.1, hv'E, hv'I, hs.2.2.2⟩

private lemma det_abs_le_factorial {m : ℕ} (N : Matrix (Fin m) (Fin m) ℤ)
    (hN : ∀ i j, |N i j| ≤ 1) :
    |N.det| ≤ (m.factorial : ℤ) := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, N (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin m), |Equiv.Perm.sign σ • ∏ i : Fin m, N (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, |N (σ i) i| := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Units.smul_def, zsmul_eq_mul, abs_mul, Finset.abs_prod]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), (1 : ℤ) := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have hprod : ∀ s : Finset (Fin m), ∏ i ∈ s, |N (σ i) i| ≤ 1 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            have h1 := hN (σ a) a
            have h2 := abs_nonneg (N (σ a) a)
            have _h3 : 0 ≤ ∏ i ∈ s, |N (σ i) i| := Finset.prod_nonneg fun i _ ↦ abs_nonneg _
            nlinarith
        exact hprod Finset.univ
    _ = (m.factorial : ℤ) := by simp [Fintype.card_perm]

private lemma muroga_linear_system {m : ℕ} {ιE ιI : Type*} [Finite ιE] [Finite ιI]
    (E : ιE → (Fin m → ℤ)) (I : ιI → (Fin m → ℤ) × ℤ)
    (hE_bd : ∀ e j, |E e j| ≤ 1) (hI_bd : ∀ c j, |(I c).1 j| ≤ 1)
    (hI_rhs : ∀ c, (I c).2 = 0 ∨ (I c).2 = 1) (v₀ : Fin m → ℝ)
    (hv₀E : ∀ e, ∑ j : Fin m, (E e j : ℝ) * v₀ j = 0)
    (hv₀I : ∀ c, ((I c).2 : ℝ) ≤ ∑ j : Fin m, ((I c).1 j : ℝ) * v₀ j) :
    ∃ u : Fin m → ℤ,
      (∀ j, |u j| ≤ (m.factorial : ℤ)) ∧
      (∀ e, ∑ j : Fin m, E e j * u j = 0) ∧
      (∀ c, (I c).2 ≤ ∑ j : Fin m, (I c).1 j * u j) := by
  obtain ⟨A, b, v, hA_bd, hb_rhs, hA_ind, hvE, hvI, hvA⟩ :=
    lp_vertex_extension E I hE_bd hI_bd hI_rhs v₀ hv₀E hv₀I m le_rfl
  let M : Matrix (Fin m) (Fin m) ℤ := Matrix.of A
  let M_R : Matrix (Fin m) (Fin m) ℝ := M.map Int.cast
  have hdet_ne : M_R.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    have hlin : ∑ r : Fin m, c r • (fun j : Fin m ↦ (A r j : ℝ)) = 0 := by
      ext j; simpa [Matrix.vecMul, dotProduct, M_R, M] using congr_fun hc j
    rw [Fintype.linearIndependent_iff] at hA_ind
    exact hc0 (funext (hA_ind c hlin))
  have hdet_cast : M_R.det = (M.det : ℝ) := ((Int.castRingHom ℝ).map_det M).symm
  have hMdet_ne : M.det ≠ 0 := fun h0 ↦ hdet_ne (by rw [hdet_cast, h0, Int.cast_zero])
  have hMdet_abs : (1 : ℤ) ≤ |M.det| := Int.one_le_abs hMdet_ne
  let b_R : Fin m → ℝ := fun r ↦ (b r : ℝ)
  have hMul : M_R.mulVec v = b_R := by
    ext r; simpa [M_R, M, Matrix.mulVec, dotProduct, b_R] using hvA r
  have hcramer_R : M_R.det • v = M_R.cramer b_R := by
    have h1 := congr_arg (fun w ↦ M_R.adjugate.mulVec w) hMul
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    rw [h1, Matrix.cramer_eq_adjugate_mulVec]
  have hcramer_cast : ∀ j, ((M.cramer b j : ℤ) : ℝ) = M_R.cramer b_R j := by
    intro j
    simp only [Matrix.cramer_apply, M_R, b_R]
    change (Int.castRingHom ℝ) (M.updateCol j b).det = _
    rw [(Int.castRingHom ℝ).map_det (M.updateCol j b)]
    congr 1; ext r c
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply]
    split_ifs <;> rfl
  let s : ℤ := if 0 < M.det then 1 else -1
  have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hs_mul : s * M.det = |M.det| := by
    dsimp only [s]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hMdet_ne)]
  let u : Fin m → ℤ := fun j ↦ s * M.cramer b j
  have hu_real : ∀ j, (u j : ℝ) = |(M.det : ℝ)| * v j := fun j ↦ by
    have hvj : (M.cramer b j : ℝ) = (M.det : ℝ) * v j := by
      rw [hcramer_cast j, ← hcramer_R, Pi.smul_apply, smul_eq_mul, hdet_cast]
    calc (u j : ℝ) = (s : ℝ) * (M.cramer b j : ℝ) := by simp [u]
      _ = (s : ℝ) * ((M.det : ℝ) * v j) := by rw [hvj]
      _ = ((s * M.det : ℤ) : ℝ) * v j := by push_cast; ring
      _ = |(M.det : ℝ)| * v j := by rw [hs_mul]; simp
  refine ⟨u, ?_, ?_, ?_⟩
  · intro j
    have habs : |u j| = |(M.updateCol j b).det| := by
      dsimp only [u]; rw [abs_mul, hs_abs, one_mul, Matrix.cramer_apply]
    rw [habs]
    refine det_abs_le_factorial (M.updateCol j b) fun r c ↦ ?_
    simp only [Matrix.updateCol_apply]; split_ifs
    · rcases hb_rhs r with h | h <;> simp [h]
    · exact hA_bd r c
  · intro e
    have hr : ((∑ j : Fin m, E e j * u j : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by
      rw [Int.cast_sum, Int.cast_zero]; simp only [Int.cast_mul]
      calc ∑ j : Fin m, (E e j : ℝ) * (u j : ℝ)
          = |(M.det : ℝ)| * ∑ j : Fin m, (E e j : ℝ) * v j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hu_real j]; ring
        _ = 0 := by rw [hvE e, mul_zero]
    exact Int.cast_injective hr
  · intro c
    have hr : ((I c).2 : ℝ) * |(M.det : ℝ)| ≤ ((∑ j : Fin m, (I c).1 j * u j : ℤ) : ℝ) := by
      rw [Int.cast_sum]; simp only [Int.cast_mul]
      calc ((I c).2 : ℝ) * |(M.det : ℝ)|
          ≤ (∑ j : Fin m, ((I c).1 j : ℝ) * v j) * |(M.det : ℝ)| :=
            mul_le_mul_of_nonneg_right (hvI c) (abs_nonneg _)
        _ = ∑ j : Fin m, ((I c).1 j : ℝ) * (u j : ℝ) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hu_real j]; ring
    have hz : (I c).2 * |M.det| ≤ ∑ j : Fin m, (I c).1 j * u j := by exact_mod_cast hr
    rcases hI_rhs c with h0 | h1
    · rw [h0, zero_mul] at hz; rw [h0]; exact hz
    · rw [h1, one_mul] at hz; rw [h1]; exact le_trans hMdet_abs hz

private def inputVecZ {n : ℕ} (x : BitString n) : Fin (n + 1) → ℤ :=
  Fin.snoc (α := fun _ ↦ ℤ) (fun i ↦ if x i then 1 else 0) 1

private lemma inputVecZ_abs_le_one {n : ℕ} (x : BitString n) (j : Fin (n + 1)) :
    |inputVecZ x j| ≤ 1 :=
  Fin.lastCases (by simp [inputVecZ])
    (fun i ↦ by simp only [inputVecZ, Fin.snoc_castSucc]; split_ifs <;> norm_num) j

private lemma inputVecZ_dot {n : ℕ} {R : Type*} [CommRing R] (x : BitString n)
    (u : Fin (n + 1) → R) (w : Fin n → R) (t : R)
    (hw : ∀ i : Fin n, u i.castSucc = w i) (ht : u (Fin.last n) = -t) :
    ∑ j : Fin (n + 1), (inputVecZ x j : R) * u j =
      (∑ i : Fin n, if x i then w i else 0) - t := by
  rw [Fin.sum_univ_castSucc]
  simp only [inputVecZ, Fin.snoc_castSucc, Fin.snoc_last, Int.cast_one, one_mul, ht]
  have h1 : ∑ i : Fin n, ((if x i then (1 : ℤ) else 0 : ℤ) : R) * u i.castSucc =
      ∑ i : Fin n, if x i then w i else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by cases x i <;> simp [hw i]
  rw [h1]; ring

/-- Muroga's integer-weight bound for linear threshold functions: any `n`-variable LTF can be
realized with integer weights and threshold bounded in absolute value by `(n + 1)!`. -/
theorem exists_int_weights_of_isLinearThresholdFun {n : ℕ} {f : BooleanFunction n}
    (hf : IsLinearThresholdFun n f) :
    ∃ (w : Fin n → ℤ) (t : ℤ),
      (∀ i, |w i| ≤ ((n + 1).factorial : ℤ)) ∧
      |t| ≤ ((n + 1).factorial : ℤ) ∧
      ∀ x : BitString n, f x = true ↔ t ≤ ∑ i : Fin n, if x i then w i else 0 := by
  obtain ⟨wR, tR, hfR⟩ := hf
  by_cases hneg : ∃ x : BitString n, f x = false
  · let S : Finset (BitString n) := Finset.univ.filter (fun x ↦ f x = false)
    have hS : S.Nonempty := by
      obtain ⟨x, hx⟩ := hneg; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    let gap : BitString n → ℝ := fun x ↦ tR - ∑ i : Fin n, if x i then wR i else 0
    have hgap_pos : ∀ x ∈ S, 0 < gap x := fun x hx ↦ by
      have hnot : ¬ tR ≤ ∑ i : Fin n, if x i then wR i else 0 := by
        rw [← hfR x, (Finset.mem_filter.mp hx).2]; exact Bool.false_ne_true
      exact sub_pos.mpr (lt_of_not_ge hnot)
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := Finset.exists_min_image S gap hS
    let δ : ℝ := gap x₀
    have hδ : 0 < δ := hgap_pos x₀ hx₀_mem
    let v₀ : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ wR i / δ) (-(tR / δ))
    let I : BitString n → (Fin (n + 1) → ℤ) × ℤ := fun x ↦
      if f x = true then (inputVecZ x, 0) else (-inputVecZ x, 1)
    have hv₀I : ∀ x, ((I x).2 : ℝ) ≤ ∑ j : Fin (n + 1), ((I x).1 j : ℝ) * v₀ j := by
      intro x
      have hdot : ∑ j : Fin (n + 1), (inputVecZ x j : ℝ) * v₀ j =
          ((∑ i : Fin n, if x i then wR i else 0) - tR) / δ := by
        rw [inputVecZ_dot x v₀ (fun i ↦ wR i / δ) (tR / δ)
          (fun i ↦ by simp [v₀]) (by simp [v₀])]
        have hsum : ∑ i : Fin n, (if x i then wR i / δ else 0) =
            (∑ i : Fin n, if x i then wR i else 0) / δ := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
        rw [hsum, sub_div]
      dsimp only [I]; split_ifs with hfx
      · simp only [Int.cast_zero]; rw [hdot, le_div_iff₀ hδ, zero_mul, sub_nonneg]
        exact (hfR x).mp hfx
      · have hle : δ ≤ gap x :=
          hx₀_min x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hfx⟩)
        simp only [Int.cast_one, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
        rw [hdot, le_neg, div_le_iff₀ hδ]; dsimp only [gap] at hle; linarith
    obtain ⟨u, hu_bd, _, hu_I⟩ := muroga_linear_system (ιE := Empty) (fun e ↦ Empty.elim e) I
      (fun e ↦ Empty.elim e)
      (fun x j ↦ by dsimp only [I]; split_ifs <;> simpa using inputVecZ_abs_le_one x j)
      (fun x ↦ by dsimp only [I]; split_ifs <;> simp) v₀ (fun e ↦ Empty.elim e) hv₀I
    refine ⟨fun i ↦ u i.castSucc, -u (Fin.last n), fun i ↦ hu_bd i.castSucc,
      by simpa using hu_bd (Fin.last n), fun x ↦ ?_⟩
    have hdotZ : ∑ j : Fin (n + 1), inputVecZ x j * u j =
        (∑ i : Fin n, if x i then u i.castSucc else 0) + u (Fin.last n) := by
      simpa [sub_neg_eq_add] using inputVecZ_dot x u (fun i ↦ u i.castSucc) (-u (Fin.last n))
        (fun _ ↦ rfl) (by simp)
    have hIx := hu_I x; dsimp only [I] at hIx
    cases hfx : f x <;> simp only [hfx, ↓reduceIte, Bool.false_eq_true, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib, hdotZ] at hIx
    · exact ⟨fun h ↦ absurd h Bool.false_ne_true, fun h ↦ by linarith⟩
    · exact ⟨fun _ ↦ by linarith, fun _ ↦ rfl⟩
  · push Not at hneg
    exact ⟨0, 0, fun _ ↦ by positivity, by positivity,
      fun x ↦ by simp [Bool.eq_true_of_not_eq_false (hneg x)]⟩

/-- Muroga's integer-weight bound for exact threshold functions: any `n`-variable exact threshold
function can be realized with integer weights and threshold bounded in absolute value by
`(n + 1)!`. -/
theorem exists_int_weights_of_isExactThresholdFun {n : ℕ} {f : BooleanFunction n}
    (hf : IsExactThresholdFun n f) :
    ∃ (w : Fin n → ℤ) (t : ℤ),
      (∀ i, |w i| ≤ ((n + 1).factorial : ℤ)) ∧
      |t| ≤ ((n + 1).factorial : ℤ) ∧
      ∀ x : BitString n, f x = true ↔ (∑ i : Fin n, if x i then w i else 0) = t := by
  obtain ⟨wR, tR, hfR⟩ := hf
  by_cases hneg : ∃ x : BitString n, f x = false
  · let S : Finset (BitString n) := Finset.univ.filter (fun x ↦ f x = false)
    have hS : S.Nonempty := by
      obtain ⟨x, hx⟩ := hneg; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    let diff : BitString n → ℝ := fun x ↦ (∑ i : Fin n, if x i then wR i else 0) - tR
    let absDiff : BitString n → ℝ := fun x ↦ |diff x|
    have habs_pos : ∀ x ∈ S, 0 < absDiff x := fun x hx ↦ by
      have hne : (∑ i : Fin n, if x i then wR i else 0) ≠ tR := fun heq ↦ by
        have ht := (hfR x).mpr heq; rw [(Finset.mem_filter.mp hx).2] at ht
        exact Bool.false_ne_true ht
      exact abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := Finset.exists_min_image S absDiff hS
    let δ : ℝ := absDiff x₀
    have hδ : 0 < δ := habs_pos x₀ hx₀_mem
    let v₀ : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ wR i / δ) (-(tR / δ))
    let ιE := {x : BitString n // f x = true}
    let ιI := {x : BitString n // f x = false}
    let E : ιE → (Fin (n + 1) → ℤ) := fun x ↦ inputVecZ x.1
    let I : ιI → (Fin (n + 1) → ℤ) × ℤ := fun x ↦
      (if 0 ≤ diff x.1 then inputVecZ x.1 else -inputVecZ x.1, 1)
    have hdot_v₀ : ∀ x : BitString n,
        ∑ j : Fin (n + 1), (inputVecZ x j : ℝ) * v₀ j = diff x / δ := fun x ↦ by
      rw [inputVecZ_dot x v₀ (fun i ↦ wR i / δ) (tR / δ)
        (fun i ↦ by simp [v₀]) (by simp [v₀])]
      have hsum : ∑ i : Fin n, (if x i then wR i / δ else 0) =
          (∑ i : Fin n, if x i then wR i else 0) / δ := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      rw [hsum, sub_div]
    obtain ⟨u, hu_bd, hu_E, hu_I⟩ := muroga_linear_system E I
      (fun x j ↦ inputVecZ_abs_le_one x.1 j)
      (fun x j ↦ by dsimp only [I]; split_ifs <;> simpa using inputVecZ_abs_le_one x.1 j)
      (fun _ ↦ Or.inr rfl) v₀
      (fun x ↦ by
        dsimp only [E]; rw [hdot_v₀ x.1]; dsimp only [diff]
        rw [sub_eq_zero.mpr ((hfR x.1).mp x.2), zero_div])
      (fun x ↦ by
        have hle : δ ≤ absDiff x.1 :=
          hx₀_min x.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
        dsimp only [I]; simp only [Int.cast_one]; split_ifs with hnn
        · rw [hdot_v₀ x.1, one_le_div hδ]; have : absDiff x.1 = diff x.1 := abs_of_nonneg hnn
          linarith
        · simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
          rw [hdot_v₀ x.1, le_neg, div_le_iff₀ hδ]
          have : absDiff x.1 = -diff x.1 := abs_of_neg (lt_of_not_ge hnn); linarith)
    refine ⟨fun i ↦ u i.castSucc, -u (Fin.last n), fun i ↦ hu_bd i.castSucc,
      by simpa using hu_bd (Fin.last n), fun x ↦ ?_⟩
    have hdotZ : ∑ j : Fin (n + 1), inputVecZ x j * u j =
        (∑ i : Fin n, if x i then u i.castSucc else 0) + u (Fin.last n) := by
      simpa [sub_neg_eq_add] using inputVecZ_dot x u (fun i ↦ u i.castSucc) (-u (Fin.last n))
        (fun _ ↦ rfl) (by simp)
    cases hfx : f x
    · have hIx := hu_I ⟨x, hfx⟩; dsimp only [I] at hIx; split_ifs at hIx
      · rw [hdotZ] at hIx; exact ⟨fun h ↦ absurd h Bool.false_ne_true, fun h ↦ by linarith⟩
      · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hdotZ] at hIx
        exact ⟨fun h ↦ absurd h Bool.false_ne_true, fun h ↦ by linarith⟩
    · have hEx := hu_E ⟨x, hfx⟩; dsimp only [E] at hEx; rw [hdotZ] at hEx
      exact ⟨fun _ ↦ by linarith, fun _ ↦ rfl⟩
  · push Not at hneg
    exact ⟨0, 0, fun _ ↦ by positivity, by positivity,
      fun x ↦ by simp [Bool.eq_true_of_not_eq_false (hneg x)]⟩

/-! ### Section 2: Lemma 6 (Hansen–Podolskii) -/

private lemma factorial_le_pow_self (m : ℕ) : m.factorial ≤ m ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left _ (le_trans ih (Nat.pow_le_pow_left (Nat.le_succ m) m))

private lemma isExactThresholdFun_of_flipped {n : ℕ} (w : Fin n → ℤ)
    (u : Fin n → ℕ) (r : ℕ) :
    IsExactThresholdFun n
      (fun x ↦ decide
        ((∑ i : Fin n, if (if 0 ≤ w i then x i else !(x i)) then u i else 0) = r)) := by
  refine ⟨fun i ↦ if 0 ≤ w i then (u i : ℝ) else -(u i : ℝ),
    (r : ℝ) - ∑ i : Fin n, if 0 ≤ w i then (0 : ℝ) else (u i : ℝ), fun x ↦ ?_⟩
  rw [decide_eq_true_eq]
  have hsum : ((∑ i : Fin n, if (if 0 ≤ w i then x i else !(x i)) then u i else 0 : ℕ) : ℝ) =
      (∑ i : Fin n, if x i then (if 0 ≤ w i then (u i : ℝ) else -(u i : ℝ)) else 0) +
        ∑ i : Fin n, if 0 ≤ w i then (0 : ℝ) else (u i : ℝ) := by
    push_cast; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hw : 0 ≤ w i <;> cases x i <;> simp [hw]
  constructor
  · intro h
    have hr : ((∑ i : Fin n, if (if 0 ≤ w i then x i else !(x i)) then u i else 0 : ℕ) : ℝ) =
        (r : ℝ) := by exact_mod_cast h
    rw [hsum] at hr; linarith
  · intro h
    have hr : ((∑ i : Fin n, if (if 0 ≤ w i then x i else !(x i)) then u i else 0 : ℕ) : ℝ) =
        (r : ℝ) := by rw [hsum]; linarith
    exact_mod_cast hr

/-- **Lemma 6** (Hansen–Podolskii [13, Theorem 7]). Every linear threshold function on `n`
variables is the disjunction of at most `O((n + 1)^3)` exact threshold functions on `n`
variables. -/
theorem lemma6_ltf_or_of_exactThreshold :
    ∃ (C K : ℕ), ∀ (n : ℕ) (f : BooleanFunction n),
      IsLinearThresholdFun n f →
      ∃ (m : ℕ) (g : Fin m → BooleanFunction n),
        m ≤ C * (n + 1) ^ K ∧
        (∀ j, IsExactThresholdFun n (g j)) ∧
        ∀ x : BitString n, f x = decide (∃ j : Fin m, g j x = true) := by
  refine ⟨5, 3, fun n f hf ↦ ?_⟩
  obtain ⟨w, t, hw_bd, _, hfw⟩ := exists_int_weights_of_isLinearThresholdFun hf
  let w' : Fin n → ℕ := fun i ↦ (w i).natAbs
  let y : BitString n → BitString n := fun x i ↦ if 0 ≤ w i then x i else !(x i)
  let negSum : ℤ := ∑ i : Fin n, if w i < 0 then w i else 0
  have hsum_eq : ∀ x : BitString n,
      (∑ i : Fin n, if x i then w i else 0) =
        negSum + ((∑ i : Fin n, if y x i then w' i else 0 : ℕ) : ℤ) := fun x ↦ by
    dsimp only [negSum]; push_cast; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hw : 0 ≤ w i
    · have hnot : ¬ w i < 0 := not_lt.mpr hw
      have habs : ((w i).natAbs : ℤ) = w i := Int.natAbs_of_nonneg hw
      cases hx : x i <;> simp [y, w', hw, hnot, habs, hx]
    · have hlt : w i < 0 := lt_of_not_ge hw
      have habs : ((w i).natAbs : ℤ) = -w i := Int.ofNat_natAbs_of_nonpos (le_of_lt hlt)
      cases hx : x i <;> simp [y, w', hw, hlt, habs, hx]
  let t_int : ℤ := t - negSum
  have hft_iff : ∀ x : BitString n,
      f x = true ↔ t_int ≤ ((∑ i : Fin n, if y x i then w' i else 0 : ℕ) : ℤ) := fun x ↦ by
    rw [hfw x, hsum_eq x]; dsimp only [t_int]; omega
  by_cases ht_le : t_int ≤ 0
  · refine ⟨1, fun _ _ ↦ true, by have : 1 ≤ (n + 1) ^ 3 := one_le_pow₀ (by omega); omega,
      fun _ ↦ ⟨0, 0, fun _ ↦ by simp⟩,
      fun x ↦ by simp [(hft_iff x).mpr (le_trans ht_le (Int.natCast_nonneg _))]⟩
  · have ht_pos : 0 < t_int := lt_of_not_ge ht_le
    let T : ℕ := t_int.toNat
    have hT_cast : (T : ℤ) = t_int := Int.toNat_of_nonneg (le_of_lt ht_pos)
    have hfT_iff : ∀ x : BitString n,
        f x = true ↔ T ≤ ∑ i : Fin n, if y x i then w' i else 0 := fun x ↦ by
      rw [hft_iff x, ← hT_cast]; exact_mod_cast Iff.rfl
    let S_max : ℕ := ∑ i : Fin n, w' i
    by_cases hS_lt : S_max < T
    · refine ⟨0, Fin.elim0, by simp, fun j ↦ Fin.elim0 j, fun x ↦ ?_⟩
      have hle : ∑ i : Fin n, (if y x i then w' i else 0) ≤ S_max :=
        Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
      have hx_false : f x = false :=
        Bool.eq_false_iff.mpr fun h ↦ by have := (hfT_iff x).mp h; omega
      simp [hx_false]
    · have hTS : T ≤ S_max := le_of_not_gt hS_lt
      have hn_pos : 1 ≤ n := by
        by_contra hn0; have hn : n = 0 := by omega
        subst hn; simp [S_max] at hTS; omega
      let B : ℕ := 2 * (n + 1) ^ 2
      have hS_lt_pow : S_max < 2 ^ B := by
        have hw'_le : ∀ i : Fin n, w' i ≤ (n + 1).factorial := fun i ↦
          Int.ofNat_le.mp (by simpa [w', Int.natCast_natAbs] using hw_bd i)
        calc S_max ≤ ∑ _i : Fin n, (n + 1).factorial := Finset.sum_le_sum fun i _ ↦ hw'_le i
          _ = n * (n + 1).factorial := by simp
          _ < (n + 1) * (n + 1).factorial :=
              Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self n) (Nat.factorial_pos _)
          _ ≤ (n + 1) * (n + 1) ^ (n + 1) :=
              Nat.mul_le_mul_left _ (factorial_le_pow_self (n + 1))
          _ = (n + 1) ^ (n + 2) := by rw [← pow_succ']
          _ ≤ (2 ^ (n + 1)) ^ (n + 2) :=
              Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) (n + 2)
          _ = 2 ^ ((n + 1) * (n + 2)) := by rw [← pow_mul]
          _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by dsimp only [B]; nlinarith)
      let m : ℕ := n + B * (2 * n)
      let g : Fin m → BooleanFunction n := fun j x ↦
        if j.val < n then
          decide ((∑ i : Fin n, if y x i then w' i else 0) = T + j.val)
        else
          let idx := j.val - n
          let k := idx / (2 * n)
          let c := idx % (2 * n)
          decide ((∑ i : Fin n, if y x i then w' i / 2 ^ k else 0) = T / 2 ^ k + (c + 1))
      refine ⟨m, g, by dsimp only [m, B]; nlinarith, fun j ↦ ?_, fun x ↦ ?_⟩
      · dsimp only [g]; split_ifs
        · exact isExactThresholdFun_of_flipped w w' (T + j.val)
        · exact isExactThresholdFun_of_flipped w (fun i ↦ w' i / 2 ^ ((j.val - n) / (2 * n)))
            (T / 2 ^ ((j.val - n) / (2 * n)) + ((j.val - n) % (2 * n) + 1))
      · rw [Bool.eq_iff_iff, hfT_iff x, decide_eq_true_eq]
        let S : ℕ := ∑ i : Fin n, if y x i then w' i else 0
        constructor
        · intro hST
          by_cases hdiff : S - T < n
          · refine ⟨⟨S - T, by omega⟩, ?_⟩
            simp only [g, hdiff, ↓reduceIte, decide_eq_true_eq]
            change S = T + (S - T); omega
          · have hdiff_ge : n ≤ S - T := le_of_not_gt hdiff
            have hq_pos : 1 ≤ (S - T) / n := Nat.div_pos hdiff_ge hn_pos
            let k : ℕ := Nat.log 2 ((S - T) / n)
            have hk_pow_le : 2 ^ k ≤ (S - T) / n := Nat.pow_log_le_self 2 (by omega)
            have hlt_pow_succ : (S - T) / n < 2 ^ (k + 1) :=
              Nat.lt_pow_succ_log_self (by norm_num) _
            have hk_lt_B : k < B := by
              have hS_le : S ≤ S_max := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
              exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp
                (lt_of_le_of_lt (le_trans hk_pow_le (Nat.div_le_self _ _))
                  (lt_of_le_of_lt (Nat.sub_le S T) (lt_of_le_of_lt hS_le hS_lt_pow)))
            have hlow : n * 2 ^ k ≤ S - T :=
              le_trans (Nat.mul_le_mul_left n hk_pow_le) (Nat.mul_div_le (S - T) n)
            have hhigh : S - T < 2 * n * 2 ^ k := by
              have hdm := Nat.div_add_mod (S - T) n
              have hml := Nat.mod_lt (S - T) hn_pos
              have hmul : S - T < n * 2 ^ (k + 1) := by nlinarith
              calc S - T < n * 2 ^ (k + 1) := hmul
                _ = 2 * n * 2 ^ k := by rw [pow_succ]; ring
            let Q : ℕ := ∑ i : Fin n, if y x i then w' i / 2 ^ k else 0
            have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
            have hQ_low : 2 ^ k * Q ≤ S := by
              rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun i _ ↦ by
                split_ifs <;> [exact Nat.mul_div_le _ _; exact Nat.zero_le _]
            have hQ_high : S < 2 ^ k * Q + n * 2 ^ k := by
              have heq : S = 2 ^ k * Q + ∑ i : Fin n, if y x i then w' i % 2 ^ k else 0 := by
                dsimp only [S, Q]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun i _ ↦ by
                  split_ifs <;> [exact (Nat.div_add_mod _ _).symm; simp]
              have hlt_each : ∀ i : Fin n, (if y x i then w' i % 2 ^ k else 0) < 2 ^ k := fun i ↦ by
                split_ifs <;> [exact Nat.mod_lt _ h2k_pos; exact h2k_pos]
              have hsum_lt : (∑ i : Fin n, if y x i then w' i % 2 ^ k else 0) <
                  ∑ _i : Fin n, 2 ^ k :=
                Finset.sum_lt_sum (fun i _ ↦ le_of_lt (hlt_each i))
                  ⟨⟨0, hn_pos⟩, Finset.mem_univ _, hlt_each ⟨0, hn_pos⟩⟩
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
                at hsum_lt
              omega
            have hQ_gt : T / 2 ^ k < Q := by
              by_contra hle
              have h1 := le_trans (Nat.mul_le_mul_left (2 ^ k) (not_lt.mp hle))
                (Nat.mul_div_le T (2 ^ k))
              omega
            have hQ_le : Q ≤ T / 2 ^ k + 2 * n := by
              have hT_lt : T < 2 ^ k * (T / 2 ^ k + 1) := by
                have := Nat.div_add_mod T (2 ^ k); have := Nat.mod_lt T h2k_pos; nlinarith
              have hmul_lt : 2 ^ k * Q < 2 ^ k * (T / 2 ^ k + 2 * n + 1) := by
                calc 2 ^ k * Q ≤ S := hQ_low
                  _ < T + 2 * n * 2 ^ k := by omega
                  _ < 2 ^ k * (T / 2 ^ k + 1) + 2 * n * 2 ^ k := by omega
                  _ = 2 ^ k * (T / 2 ^ k + 2 * n + 1) := by ring
              have := Nat.lt_of_mul_lt_mul_left hmul_lt; omega
            let c : ℕ := Q - T / 2 ^ k - 1
            have hc_lt : c < 2 * n := by omega
            let j_val : ℕ := n + (k * (2 * n) + c)
            have hj_lt : j_val < m := by
              dsimp only [j_val, m]; have : k + 1 ≤ B := hk_lt_B; nlinarith
            have hj_ge : ¬ j_val < n := by dsimp only [j_val]; omega
            have hj_k : (j_val - n) / (2 * n) = k := by
              dsimp only [j_val]
              rw [Nat.add_sub_cancel_left, Nat.mul_comm k (2 * n), Nat.mul_add_div (by omega),
                Nat.div_eq_of_lt hc_lt, Nat.add_zero]
            have hj_c : (j_val - n) % (2 * n) = c := by
              dsimp only [j_val]
              rw [Nat.add_sub_cancel_left, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc_lt]
            refine ⟨⟨j_val, hj_lt⟩, ?_⟩
            simp only [g, hj_ge, ↓reduceIte, hj_k, hj_c, decide_eq_true_eq]
            change Q = T / 2 ^ k + (c + 1); omega
        · rintro ⟨j, hj⟩
          dsimp only [g] at hj; split_ifs at hj with hjn
          · rw [decide_eq_true_eq] at hj; change S = T + j.val at hj; omega
          · rw [decide_eq_true_eq] at hj
            set k := (j.val - n) / (2 * n)
            set Q : ℕ := ∑ i : Fin n, if y x i then w' i / 2 ^ k else 0
            have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
            have hS_ge : 2 ^ k * Q ≤ S := by
              dsimp only [S, Q]; rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun i _ ↦ by
                split_ifs <;> [exact Nat.mul_div_le _ _; exact Nat.zero_le _]
            have hT_lt : T < 2 ^ k * (T / 2 ^ k + 1) := by
              have := Nat.div_add_mod T (2 ^ k); have := Nat.mod_lt T h2k_pos; nlinarith
            have hmul_le := Nat.mul_le_mul_left (2 ^ k) (show T / 2 ^ k + 1 ≤ Q by omega)
            omega

/-! ### Section 3: Elementary CRT Prime Product Bound -/

theorem sq_le_two_pow_of_four_le : ∀ m : ℕ, 4 ≤ m → m ^ 2 ≤ 2 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hm with h4 | hgt
    · have : m = 3 := by omega
      subst this; decide
    · have hih := ih (by omega)
      calc (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 hih
        _ = 2 ^ (m + 1) := by rw [pow_succ']

private lemma factorization_factorial_eq_sum {p : ℕ} (hp : p.Prime) :
    ∀ (n b : ℕ), n < p ^ b → n.factorial.factorization p = ∑ i ∈ Finset.Ico 1 b, n / p ^ i := by
  intro n
  induction n with
  | zero => intro b _; simp
  | succ n ih =>
    intro b hnb
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n),
      Finsupp.add_apply, ih b (lt_of_lt_of_le (Nat.lt_succ_self n) (le_of_lt hnb))]
    have hstep : ∑ i ∈ Finset.Ico 1 b, (n + 1) / p ^ i =
        (∑ i ∈ Finset.Ico 1 b, n / p ^ i) +
          ∑ i ∈ Finset.Ico 1 b, if p ^ i ∣ (n + 1) then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.succ_div
    rw [hstep, add_comm]
    congr 1
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hflt : (Finset.Ico 1 b).filter (fun i ↦ p ^ i ∣ n + 1) =
        Finset.Icc 1 ((n + 1).factorization p) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc,
        hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)]
      constructor
      · rintro ⟨⟨h1, _⟩, hle⟩; exact ⟨h1, hle⟩
      · rintro ⟨h1, hle⟩
        refine ⟨⟨h1, ?_⟩, hle⟩
        have hpow_le : p ^ i ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n)
          ((hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)).mpr hle)
        exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp (lt_of_le_of_lt hpow_le hnb)
    rw [hflt, Nat.card_Icc]
    change (n + 1).factorization p = (n + 1).factorization p + 1 - 1
    omega

private lemma factorization_centralBinom_le_log {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    ((2 * k).choose k).factorization p ≤ Nat.log p (2 * k) := by
  have hchoose : (2 * k).choose k * k.factorial * k.factorial = (2 * k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    simpa [show 2 * k - k = k by omega] using h
  have hc_ne : (2 * k).choose k ≠ 0 := by
    rw [← Nat.centralBinom_eq_two_mul_choose]; exact Nat.ne_of_gt (Nat.centralBinom_pos k)
  have hf_ne : k.factorial ≠ 0 := Nat.factorial_ne_zero k
  have hfac_eq : ((2 * k).choose k).factorization p +
      k.factorial.factorization p + k.factorial.factorization p =
      (2 * k).factorial.factorization p := by
    have h := congr_arg (fun m ↦ m.factorization p) hchoose
    rw [Nat.factorization_mul (Nat.mul_ne_zero hc_ne hf_ne) hf_ne,
      Nat.factorization_mul hc_ne hf_ne] at h
    simpa [Finsupp.add_apply] using h
  let b : ℕ := Nat.log p (2 * k) + 1
  have h2k_lt : 2 * k < p ^ b := Nat.lt_pow_succ_log_self hp.one_lt (2 * k)
  have hk_lt : k < p ^ b := lt_of_lt_of_le (by omega) (le_of_lt h2k_lt)
  rw [factorization_factorial_eq_sum hp (2 * k) b h2k_lt,
    factorization_factorial_eq_sum hp k b hk_lt] at hfac_eq
  have hterm : ∀ i ∈ Finset.Ico 1 b, (2 * k) / p ^ i ≤ 2 * (k / p ^ i) + 1 := fun i _ ↦ by
    have hpi : 0 < p ^ i := Nat.pow_pos hp.pos
    have hdm := Nat.div_add_mod k (p ^ i)
    have hml := Nat.mod_lt k hpi
    have hlt : 2 * k < p ^ i * (2 * (k / p ^ i) + 2) := by nlinarith
    have hdiv : (2 * k) / p ^ i < 2 * (k / p ^ i) + 2 := Nat.div_lt_of_lt_mul hlt
    omega
  have hsum_le : ∑ i ∈ Finset.Ico 1 b, (2 * k) / p ^ i ≤
      ∑ i ∈ Finset.Ico 1 b, (2 * (k / p ^ i) + 1) := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico, smul_eq_mul,
    mul_one] at hsum_le
  have : b - 1 = Nat.log p (2 * k) := by dsimp only [b]; omega
  omega

private lemma prod_primeFactors_pow_eq_self {c : ℕ} (hc : c ≠ 0) :
    ∏ p ∈ c.primeFactors, p ^ c.factorization p = c := by
  have hne : (∏ p ∈ c.primeFactors, p ^ c.factorization p) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  refine Nat.factorization_inj hne hc ?_
  have hsup : ∀ p ∈ c.factorization.support, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (Nat.support_factorization c ▸ hp)
  have h := Nat.factorization_prod_pow_eq_self hsup
  simpa [Finsupp.prod, Nat.support_factorization] using h

private lemma prime_le_of_dvd_factorial {p : ℕ} (hp : p.Prime) :
    ∀ m : ℕ, p ∣ m.factorial → p ≤ m
  | 0, h => absurd (Nat.le_of_dvd Nat.one_pos h) (not_le.mpr hp.one_lt)
  | m + 1, h => by
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact Nat.le_of_dvd (Nat.succ_pos m) h1
    · exact Nat.le_succ_of_le (prime_le_of_dvd_factorial hp m h2)

private lemma prime_prod_gt_of_five_le (m : ℕ) (hm5 : 5 ≤ m) :
    m * m.factorial < ∏ p ∈ (Finset.range (16 * m ^ 2 + 1)).filter Nat.Prime, p := by
  let k : ℕ := 8 * m ^ 2
  have hk1 : 1 ≤ k := by dsimp only [k]; nlinarith
  have h2k : 2 * k = 16 * m ^ 2 := by dsimp only [k]; ring
  let c : ℕ := (2 * k).choose k
  have hc_ne : c ≠ 0 := by
    dsimp only [c]; rw [← Nat.centralBinom_eq_two_mul_choose]
    exact Nat.ne_of_gt (Nat.centralBinom_pos k)
  let P : Finset ℕ := (Finset.range (2 * k + 1)).filter Nat.Prime
  have hpf_sub : c.primeFactors ⊆ P := by
    intro p hp
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hdvd_c : p ∣ c := Nat.dvd_of_mem_primeFactors hp
    have hchoose : c * k.factorial * k.factorial = (2 * k).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
      simpa [c, show 2 * k - k = k by omega] using h
    have hdvd_fac : p ∣ (2 * k).factorial :=
      dvd_trans hdvd_c ⟨k.factorial * k.factorial, by linarith⟩
    have hle : p ≤ 2 * k := prime_le_of_dvd_factorial hprime (2 * k) hdvd_fac
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩
  let S_small : Finset ℕ := c.primeFactors.filter (fun p ↦ p * p ≤ 2 * k)
  let S_large : Finset ℕ := c.primeFactors.filter (fun p ↦ ¬ p * p ≤ 2 * k)
  have hsplit : (∏ p ∈ S_small, p ^ c.factorization p) *
      (∏ p ∈ S_large, p ^ c.factorization p) = c := by
    rw [Finset.prod_filter_mul_prod_filter_not c.primeFactors (fun p ↦ p * p ≤ 2 * k)]
    exact prod_primeFactors_pow_eq_self hc_ne
  have hsmall_le : ∏ p ∈ S_small, p ^ c.factorization p ≤ (2 * k) ^ (4 * m) := by
    have hcard : S_small.card ≤ 4 * m := by
      have hsub : S_small ⊆ Finset.Icc 1 (4 * m) := fun p hp ↦ by
        obtain ⟨hp_pf, hsq⟩ := Finset.mem_filter.mp hp
        have hprime := Nat.prime_of_mem_primeFactors hp_pf
        exact Finset.mem_Icc.mpr ⟨le_of_lt hprime.one_lt, by nlinarith [h2k]⟩
      exact le_trans (Finset.card_le_card hsub) (by simp)
    calc ∏ p ∈ S_small, p ^ c.factorization p
        ≤ ∏ _p ∈ S_small, (2 * k) := by
          refine Finset.prod_le_prod fun p hp ↦ ?_
          have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          have hlog := factorization_centralBinom_le_log hk1 hprime
          calc p ^ c.factorization p ≤ p ^ Nat.log p (2 * k) :=
                Nat.pow_le_pow_right hprime.pos hlog
            _ ≤ 2 * k := Nat.pow_log_le_self p (by omega)
      _ = (2 * k) ^ S_small.card := by simp
      _ ≤ (2 * k) ^ (4 * m) := Nat.pow_le_pow_right (by omega) hcard
  have hlarge_le : ∏ p ∈ S_large, p ^ c.factorization p ≤ ∏ p ∈ P, p := by
    have hsub : S_large ⊆ P := fun p hp ↦ hpf_sub (Finset.mem_filter.mp hp).1
    calc ∏ p ∈ S_large, p ^ c.factorization p
        ≤ ∏ p ∈ S_large, p := by
          refine Finset.prod_le_prod fun p hp ↦ ?_
          obtain ⟨hp_pf, hgt⟩ := Finset.mem_filter.mp hp
          have hprime := Nat.prime_of_mem_primeFactors hp_pf
          have hlog := factorization_centralBinom_le_log hk1 hprime
          have h2k_lt_sq : 2 * k < p ^ 2 := by rw [sq]; omega
          have hlog_lt : Nat.log p (2 * k) < 2 := Nat.log_lt_of_lt_pow (by omega) h2k_lt_sq
          have hle1 : c.factorization p ≤ 1 := by dsimp only [c]; omega
          calc p ^ c.factorization p ≤ p ^ 1 := Nat.pow_le_pow_right hprime.pos hle1
            _ = p := pow_one p
      _ ≤ ∏ p ∈ P, p :=
          Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ ↦
            le_of_lt (Finset.mem_filter.mp hp).2.one_lt
  have h4k_le : 4 ^ k ≤ (2 * k + 1) * (2 * k) ^ (4 * m) * ∏ p ∈ P, p := by
    have hcb := Nat.four_pow_le_two_mul_add_one_mul_centralBinom k
    rw [Nat.centralBinom_eq_two_mul_choose] at hcb
    calc 4 ^ k ≤ (2 * k + 1) * c := hcb
      _ = (2 * k + 1) * ((∏ p ∈ S_small, p ^ c.factorization p) *
            (∏ p ∈ S_large, p ^ c.factorization p)) := by rw [hsplit]
      _ ≤ (2 * k + 1) * ((2 * k) ^ (4 * m) * ∏ p ∈ P, p) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hsmall_le hlarge_le)
      _ = (2 * k + 1) * (2 * k) ^ (4 * m) * ∏ p ∈ P, p := by ring
  have h2k_pow : 2 * k ≤ 2 ^ (m + 4) := by
    rw [h2k, pow_add]
    have hsq := sq_le_two_pow_of_four_le m (by omega)
    nlinarith [show (2 : ℕ) ^ 4 = 16 by decide]
  have h2k1_pow : 2 * k + 1 ≤ 2 ^ (m + 5) := by
    have : 2 ^ (m + 5) = 2 * 2 ^ (m + 4) := by rw [pow_succ']
    have hpos : 1 ≤ 2 ^ (m + 4) := Nat.one_le_two_pow
    omega
  have hfac_pow : m * m.factorial ≤ 2 ^ (m ^ 2 + m) := by
    calc m * m.factorial ≤ m * m ^ m := Nat.mul_le_mul_left m (factorial_le_pow_self m)
      _ = m ^ (m + 1) := by rw [← pow_succ']
      _ ≤ (2 ^ m) ^ (m + 1) := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) (m + 1)
      _ = 2 ^ (m * (m + 1)) := by rw [← pow_mul]
      _ = 2 ^ (m ^ 2 + m) := by congr 1; ring
  have h4k_eq : 4 ^ k = 2 ^ (16 * m ^ 2) := by
    calc 4 ^ k = (2 ^ 2) ^ k := by norm_num
      _ = 2 ^ (2 * k) := by rw [← pow_mul]
      _ = 2 ^ (16 * m ^ 2) := by rw [h2k]
  have hrhs_lt : (2 * k + 1) * (2 * k) ^ (4 * m) * (m * m.factorial) < 4 ^ k := by
    rw [h4k_eq]
    calc (2 * k + 1) * (2 * k) ^ (4 * m) * (m * m.factorial)
        ≤ 2 ^ (m + 5) * (2 ^ (m + 4)) ^ (4 * m) * 2 ^ (m ^ 2 + m) :=
          Nat.mul_le_mul (Nat.mul_le_mul h2k1_pow (Nat.pow_le_pow_left h2k_pow (4 * m))) hfac_pow
      _ = 2 ^ ((m + 5) + (m + 4) * (4 * m) + (m ^ 2 + m)) := by
          rw [← pow_mul, ← pow_add, ← pow_add]
      _ < 2 ^ (16 * m ^ 2) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
  have hlt := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hrhs_lt h4k_le)
  simpa [P, h2k] using hlt

/-- Elementary CRT prime-product lower bound: the product of primes `≤ 16 (n + 5)^2` exceeds
`(n + 1) (n + 1)!`. -/
theorem prime_prod_gt_mul_factorial (n : ℕ) :
    (n + 1) * (n + 1).factorial <
      ∏ p ∈ (Finset.range (16 * (n + 5) ^ 2 + 1)).filter Nat.Prime, p := by
  have hle : (n + 1) * (n + 1).factorial ≤ (n + 5) * (n + 5).factorial :=
    Nat.mul_le_mul (by omega) (Nat.factorial_le (by omega))
  exact lt_of_le_of_lt hle (prime_prod_gt_of_five_le (n + 5) (by omega))

private lemma prod_primes_dvd {d : ℕ} :
    ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → (∀ p ∈ s, p ∣ d) → (∏ p ∈ s, p) ∣ d := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _ _; simp
  | insert a s ha ih =>
    intro hpr hdvd
    rw [Finset.prod_insert ha]
    have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp ↦ ?_
      exact (Nat.coprime_primes ha_pr (hpr p (Finset.mem_insert_of_mem hp))).mpr
        (fun heq ↦ ha (heq ▸ hp))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun p hp ↦ hpr p (Finset.mem_insert_of_mem hp))
        (fun p hp ↦ hdvd p (Finset.mem_insert_of_mem hp)))

/-- Two integers differing by at most `(n + 1) (n + 1)!` are equal iff they agree modulo every
prime `p ≤ 16 (n + 5)^2`. -/
theorem int_eq_iff_mod_primes_eq (n : ℕ) (a b : ℤ)
    (hbd : |a - b| ≤ ((n + 1) * (n + 1).factorial : ℤ)) :
    a = b ↔ ∀ p ∈ (Finset.range (16 * (n + 5) ^ 2 + 1)).filter Nat.Prime,
      a % (p : ℤ) = b % (p : ℤ) := by
  let P : Finset ℕ := (Finset.range (16 * (n + 5) ^ 2 + 1)).filter Nat.Prime
  constructor
  · intro h p _; rw [h]
  · intro hmod
    let d : ℕ := (a - b).natAbs
    have hd_lt : d < ∏ p ∈ P, p := by
      have hd_le : d ≤ (n + 1) * (n + 1).factorial :=
        Int.ofNat_le.mp (by simpa [d, Int.natCast_natAbs] using hbd)
      exact lt_of_le_of_lt hd_le (prime_prod_gt_mul_factorial n)
    have hdvd_each : ∀ p ∈ P, p ∣ d := fun p hp ↦ by
      have hdvdZ : (p : ℤ) ∣ (a - b) :=
        Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (hmod p hp))
      exact Int.ofNat_dvd_left.mp hdvdZ
    have hdvd_prod : (∏ p ∈ P, p) ∣ d :=
      prod_primes_dvd P (fun p hp ↦ (Finset.mem_filter.mp hp).2) hdvd_each
    have hab0 : a - b = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hdvd_prod hd_lt)
    omega

/-! ### Section 4: Carry-Save and Carry-Lookahead Adder in Fan-In-2 `Circuit` -/

/-- A fan-in-2 `Circuit` with depth `≤ D` and `size + 1 ≤ 2 ^ D`. -/
@[expose] def BoundedCircuit {α : Type*} (D : ℕ) (C : Circuit α) : Prop :=
  C.depth ≤ D ∧ C.size + 1 ≤ 2 ^ D

theorem boundedCircuit_mono {α : Type*} {D₁ D₂ : ℕ} {C : Circuit α}
    (h : BoundedCircuit D₁ C) (hle : D₁ ≤ D₂) : BoundedCircuit D₂ C :=
  ⟨le_trans h.1 hle, le_trans h.2 (Nat.pow_le_pow_right (by norm_num) hle)⟩

theorem boundedCircuit_const {α : Type*} (b : Bool) :
    BoundedCircuit 0 (Circuit.const (α := α) b) := by
  simp [BoundedCircuit]

theorem boundedCircuit_var {α : Type*} (x : α) :
    BoundedCircuit 0 (Circuit.var x) := by
  simp [BoundedCircuit]

private lemma boundedCircuit_inf {α : Type*} {D : ℕ} {C₁ C₂ : Circuit α}
    (h₁ : BoundedCircuit D C₁) (h₂ : BoundedCircuit D C₂) :
    BoundedCircuit (D + 1) (C₁.inf C₂) := by
  refine ⟨by have := h₁.1; have := h₂.1; simp [Circuit.depth_inf]; omega, ?_⟩
  simp only [Circuit.size_inf]; rw [pow_succ']; have := h₁.2; have := h₂.2; omega

private lemma boundedCircuit_sup {α : Type*} {D : ℕ} {C₁ C₂ : Circuit α}
    (h₁ : BoundedCircuit D C₁) (h₂ : BoundedCircuit D C₂) :
    BoundedCircuit (D + 1) (C₁.sup C₂) := by
  refine ⟨by have := h₁.1; have := h₂.1; simp [Circuit.depth_sup]; omega, ?_⟩
  simp only [Circuit.size_sup]; rw [pow_succ']; have := h₁.2; have := h₂.2; omega

private lemma boundedCircuit_xor {α : Type*} {D : ℕ} {C₁ C₂ : Circuit α}
    (h₁ : BoundedCircuit D C₁) (h₂ : BoundedCircuit D C₂) :
    BoundedCircuit (D + 3) (C₁.xor C₂) := by
  refine ⟨?_, ?_⟩
  · have := Circuit.depth_xor_le C₁ C₂; have := h₁.1; have := h₂.1; omega
  · rw [Circuit.size_xor, pow_succ', pow_succ', pow_succ']
    have := h₁.2; have := h₂.2; omega

private def xor3Circuit {α : Type*} (C₁ C₂ C₃ : Circuit α) : Circuit α :=
  (C₁.xor C₂).xor C₃

private lemma eval_xor3Circuit {α : Type*} (C₁ C₂ C₃ : Circuit α) (v : α → Bool) :
    (xor3Circuit C₁ C₂ C₃).eval v = bne (bne (C₁.eval v) (C₂.eval v)) (C₃.eval v) := by
  simp [xor3Circuit]

private lemma boundedCircuit_xor3 {α : Type*} {D : ℕ} {C₁ C₂ C₃ : Circuit α}
    (h₁ : BoundedCircuit D C₁) (h₂ : BoundedCircuit D C₂) (h₃ : BoundedCircuit D C₃) :
    BoundedCircuit (D + 6) (xor3Circuit C₁ C₂ C₃) :=
  boundedCircuit_xor (boundedCircuit_xor h₁ h₂) (boundedCircuit_mono h₃ (by omega))

private def maj3Circuit {α : Type*} (C₁ C₂ C₃ : Circuit α) : Circuit α :=
  ((C₁.inf C₂).sup (C₁.inf C₃)).sup (C₂.inf C₃)

private lemma eval_maj3Circuit {α : Type*} (C₁ C₂ C₃ : Circuit α) (v : α → Bool) :
    (maj3Circuit C₁ C₂ C₃).eval v =
      (((C₁.eval v && C₂.eval v) || (C₁.eval v && C₃.eval v)) || (C₂.eval v && C₃.eval v)) := by
  simp [maj3Circuit]

private lemma boundedCircuit_maj3 {α : Type*} {D : ℕ} {C₁ C₂ C₃ : Circuit α}
    (h₁ : BoundedCircuit D C₁) (h₂ : BoundedCircuit D C₂) (h₃ : BoundedCircuit D C₃) :
    BoundedCircuit (D + 3) (maj3Circuit C₁ C₂ C₃) :=
  boundedCircuit_sup
    (boundedCircuit_sup (boundedCircuit_inf h₁ h₂) (boundedCircuit_inf h₁ h₃))
    (boundedCircuit_mono (boundedCircuit_inf h₂ h₃) (by omega))

/-- Natural number encoded in little-endian binary by a `B`-bit vector. -/
@[expose] def bitsVal {B : ℕ} (u : Fin B → Bool) : ℕ :=
  ∑ i : Fin B, if u i then 2 ^ i.val else 0

theorem bitsVal_eq_sum {B : ℕ} (u : Fin B → Bool) :
    bitsVal u = ∑ j : Fin B, if u j then 2 ^ j.val else 0 := rfl

theorem bitsVal_lt {B : ℕ} (u : Fin B → Bool) : bitsVal u < 2 ^ B := by
  induction B with
  | zero => simp [bitsVal]
  | succ B ih =>
    unfold bitsVal; rw [Fin.sum_univ_succ]
    have hrest : ∑ i : Fin B, (if u i.succ then 2 ^ i.succ.val else 0) =
        2 * bitsVal (fun i ↦ u i.succ) := by
      unfold bitsVal; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp [pow_succ']
    rw [hrest, pow_succ']
    have := ih (fun i ↦ u i.succ)
    cases u 0 <;> simp <;> omega

theorem bitsVal_testBit : ∀ (B x : ℕ), x < 2 ^ B →
    bitsVal (fun i : Fin B ↦ x.testBit i.val) = x
  | 0, x, hx => by simp [bitsVal]; omega
  | B + 1, x, hx => by
    unfold bitsVal; rw [Fin.sum_univ_succ]
    have hrest : ∑ i : Fin B, (if x.testBit i.succ.val then 2 ^ i.succ.val else 0) =
        2 * bitsVal (fun i : Fin B ↦ (x / 2).testBit i.val) := by
      unfold bitsVal; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_succ, Nat.testBit_succ]
      split_ifs <;> simp [pow_succ']
    rw [hrest, bitsVal_testBit B (x / 2) (by rw [pow_succ'] at hx; omega)]
    simp only [Fin.val_zero, pow_zero, Nat.testBit_zero]
    have _hdm := Nat.div_add_mod x 2
    have _hml := Nat.mod_lt x (by decide : 0 < 2)
    by_cases hodd : x % 2 = 1 <;> simp [hodd] <;> omega

theorem testBit_bitsVal : ∀ (B : ℕ) (u : Fin B → Bool) (j : Fin B),
    (bitsVal u).testBit j.val = u j
  | 0, _, j => Fin.elim0 j
  | B + 1, u, j => by
    have hsplit : bitsVal u = (if u 0 then 1 else 0) + 2 * bitsVal (fun i : Fin B ↦ u i.succ) := by
      unfold bitsVal; rw [Fin.sum_univ_succ]
      have hrest : ∑ i : Fin B, (if u i.succ then 2 ^ i.succ.val else 0) =
          2 * ∑ i : Fin B, (if u i.succ then 2 ^ i.val else 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp [pow_succ']
      rw [hrest]; simp
    refine Fin.cases ?_ ?_ j
    · rw [hsplit, Fin.val_zero, Nat.testBit_zero]; cases u 0 <;> simp
    · intro i
      rw [hsplit, Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((if u 0 then 1 else 0) + 2 * bitsVal (fun r : Fin B ↦ u r.succ)) / 2 =
          bitsVal (fun r : Fin B ↦ u r.succ) := by
        cases u 0
        · simp
        · simp; omega
      rw [hdiv]; exact testBit_bitsVal B (fun r : Fin B ↦ u r.succ) i

theorem eq_of_testBit_eq {B x y : ℕ} (hx : x < 2 ^ B) (hy : y < 2 ^ B)
    (h : ∀ j : Fin B, x.testBit j.val = y.testBit j.val) : x = y := by
  rw [← bitsVal_testBit B x hx, ← bitsVal_testBit B y hy]
  congr 1; funext j; exact h j

private def csa3to2 {α : Type*} {B : ℕ} (a b c : Fin B → Circuit α) :
    (Fin B → Circuit α) × (Fin B → Circuit α) :=
  (fun j ↦ xor3Circuit (a j) (b j) (c j),
   fun j ↦ if _h : j.val = 0 then Circuit.const false
     else maj3Circuit (a ⟨j.val - 1, by omega⟩) (b ⟨j.val - 1, by omega⟩)
       (c ⟨j.val - 1, by omega⟩))

private lemma csa3to2_bounded {α : Type*} {B D : ℕ} {a b c : Fin B → Circuit α}
    (ha : ∀ j, BoundedCircuit D (a j)) (hb : ∀ j, BoundedCircuit D (b j))
    (hc : ∀ j, BoundedCircuit D (c j)) :
    (∀ j, BoundedCircuit (D + 6) ((csa3to2 a b c).1 j)) ∧
    (∀ j, BoundedCircuit (D + 6) ((csa3to2 a b c).2 j)) := by
  refine ⟨fun j ↦ boundedCircuit_xor3 (ha j) (hb j) (hc j), fun j ↦ ?_⟩
  dsimp only [csa3to2]; split_ifs
  · exact boundedCircuit_mono (D₁ := 0) (boundedCircuit_const false) (by omega)
  · exact boundedCircuit_mono (D₁ := D + 3) (boundedCircuit_maj3 (ha _) (hb _) (hc _)) (by omega)

private lemma csa3to2_eval {α : Type*} {B : ℕ} (a b c : Fin B → Circuit α) (v : α → Bool) :
    (bitsVal (fun j ↦ ((csa3to2 a b c).1 j).eval v) +
      bitsVal (fun j ↦ ((csa3to2 a b c).2 j).eval v)) % 2 ^ B =
    (bitsVal (fun j ↦ (a j).eval v) + bitsVal (fun j ↦ (b j).eval v) +
      bitsVal (fun j ↦ (c j).eval v)) % 2 ^ B := by
  let maj : Fin B → Bool := fun j ↦
    ((((a j).eval v && (b j).eval v) || ((a j).eval v && (c j).eval v)) ||
      ((b j).eval v && (c j).eval v))
  have hbit : ∀ j : Fin B,
      (if (a j).eval v then 2 ^ j.val else 0) + (if (b j).eval v then 2 ^ j.val else 0) +
        (if (c j).eval v then 2 ^ j.val else 0) =
      (if ((csa3to2 a b c).1 j).eval v then 2 ^ j.val else 0) +
        (if maj j then 2 ^ (j.val + 1) else 0) := fun j ↦ by
    simp only [csa3to2, maj, eval_xor3Circuit, pow_succ']
    cases (a j).eval v <;> cases (b j).eval v <;> cases (c j).eval v <;> simp <;> ring
  have hsum : bitsVal (fun j ↦ (a j).eval v) + bitsVal (fun j ↦ (b j).eval v) +
      bitsVal (fun j ↦ (c j).eval v) =
      bitsVal (fun j ↦ ((csa3to2 a b c).1 j).eval v) +
        ∑ j : Fin B, if maj j then 2 ^ (j.val + 1) else 0 := by
    unfold bitsVal
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hbit j
  cases B with
  | zero => simp [bitsVal]
  | succ B' =>
    have hcarry : ∑ j : Fin (B' + 1), (if maj j then 2 ^ (j.val + 1) else 0) =
        bitsVal (fun j ↦ ((csa3to2 a b c).2 j).eval v) +
          if maj (Fin.last B') then 2 ^ (B' + 1) else 0 := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      unfold bitsVal; rw [Fin.sum_univ_succ]
      simp only [csa3to2, Fin.val_zero, ↓reduceDIte, Circuit.eval_const_bool, Bool.false_eq_true,
        ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne : j.val + 1 ≠ 0 := Nat.succ_ne_zero j.val
      simp only [Fin.val_succ, hne, ↓reduceDIte, Nat.add_sub_cancel, eval_maj3Circuit]
      rfl
    rw [hsum, hcarry, ← add_assoc]
    split_ifs <;> simp

private def csaReduceRange {α : Type*} {M B : ℕ} (xs : Fin M → Fin B → Circuit α) :
    (start len : ℕ) → start + len ≤ M → (Fin B → Circuit α) × (Fin B → Circuit α)
  | _, 0, _ => (fun _ ↦ Circuit.const false, fun _ ↦ Circuit.const false)
  | s, 1, h => (xs ⟨s, by omega⟩, fun _ ↦ Circuit.const false)
  | s, 2, h => (xs ⟨s, by omega⟩, xs ⟨s + 1, by omega⟩)
  | s, m + 3, h =>
    let half := (m + 3) / 2
    let p1 := csaReduceRange xs s half (by omega)
    let p2 := csaReduceRange xs (s + half) ((m + 3) - half) (by omega)
    let q1 := csa3to2 p1.1 p1.2 p2.1
    csa3to2 q1.1 q1.2 p2.2
termination_by _ len _ => len

private lemma csaReduceRange_bounded {α : Type*} {M B D : ℕ} (xs : Fin M → Fin B → Circuit α)
    (hxs : ∀ r j, BoundedCircuit D (xs r j)) :
    ∀ (s len : ℕ) (h : s + len ≤ M),
      (∀ j, BoundedCircuit (D + 12 * Nat.clog 2 (max len 1)) ((csaReduceRange xs s len h).1 j)) ∧
      (∀ j, BoundedCircuit (D + 12 * Nat.clog 2 (max len 1)) ((csaReduceRange xs s len h).2 j))
  | _, 0, _ => by
    rw [csaReduceRange]
    exact ⟨fun _ ↦ boundedCircuit_mono (D₁ := 0) (boundedCircuit_const false) (by omega),
      fun _ ↦ boundedCircuit_mono (D₁ := 0) (boundedCircuit_const false) (by omega)⟩
  | s, 1, h => by
    rw [csaReduceRange]
    exact ⟨fun j ↦ boundedCircuit_mono (D₁ := D) (hxs ⟨s, by omega⟩ j) (by omega),
      fun _ ↦ boundedCircuit_mono (D₁ := 0) (boundedCircuit_const false) (by omega)⟩
  | s, 2, h => by
    rw [csaReduceRange]
    exact ⟨fun j ↦ boundedCircuit_mono (D₁ := D) (hxs ⟨s, by omega⟩ j) (by omega),
      fun j ↦ boundedCircuit_mono (D₁ := D) (hxs ⟨s + 1, by omega⟩ j) (by omega)⟩
  | s, m + 3, h => by
    have hhalf_lt : (m + 3) / 2 < m + 3 := by omega
    have _hrem_lt : (m + 3) - (m + 3) / 2 < m + 3 := by omega
    rw [csaReduceRange]
    have ih1 := csaReduceRange_bounded xs hxs s ((m + 3) / 2) (by omega)
    have ih2 := csaReduceRange_bounded xs hxs (s + (m + 3) / 2) ((m + 3) - (m + 3) / 2) (by omega)
    have hclog_mono := Nat.clog_mono_right 2 (show max ((m + 3) / 2) 1 ≤
      max ((m + 3) - (m + 3) / 2) 1 by omega)
    have hmax_rem : max ((m + 3) - (m + 3) / 2) 1 = (m + 3 + 2 - 1) / 2 := by omega
    have hclog_step : Nat.clog 2 (m + 3) = Nat.clog 2 ((m + 3 + 2 - 1) / 2) + 1 :=
      Nat.clog_of_two_le (by omega) (by omega)
    set D' := D + 12 * Nat.clog 2 (max ((m + 3) - (m + 3) / 2) 1)
    have hD'_eq : D' + 12 = D + 12 * Nat.clog 2 (max (m + 3) 1) := by
      rw [show max (m + 3) 1 = m + 3 by omega, hclog_step, ← hmax_rem]; dsimp only [D']; omega
    have hp1a := fun j ↦ boundedCircuit_mono (ih1.1 j) (by omega : _ ≤ D')
    have hp1b := fun j ↦ boundedCircuit_mono (ih1.2 j) (by omega : _ ≤ D')
    have hq1 := csa3to2_bounded hp1a hp1b ih2.1
    have hq2 := csa3to2_bounded hq1.1 hq1.2
      (fun j ↦ boundedCircuit_mono (ih2.2 j) (by omega : D' ≤ D' + 6))
    rw [show D' + 6 + 6 = D + 12 * Nat.clog 2 (max (m + 3) 1) by omega] at hq2
    exact hq2
termination_by _ len _ => len

private lemma csaReduceRange_eval {α : Type*} {M B : ℕ} (xs : Fin M → Fin B → Circuit α)
    (v : α → Bool) :
    ∀ (s len : ℕ) (h : s + len ≤ M),
      (bitsVal (fun j ↦ ((csaReduceRange xs s len h).1 j).eval v) +
        bitsVal (fun j ↦ ((csaReduceRange xs s len h).2 j).eval v)) % 2 ^ B =
      (∑ i : Fin len, bitsVal (fun j ↦ (xs ⟨s + i.val, by omega⟩ j).eval v)) % 2 ^ B
  | _, 0, _ => by simp [csaReduceRange, bitsVal]
  | s, 1, h => by simp [csaReduceRange, bitsVal]
  | s, 2, h => by simp [csaReduceRange, Fin.sum_univ_two]
  | s, m + 3, h => by
    have hhalf_lt : (m + 3) / 2 < m + 3 := by omega
    have _hrem_lt : (m + 3) - (m + 3) / 2 < m + 3 := by omega
    rw [csaReduceRange]
    have ih1 := csaReduceRange_eval xs v s ((m + 3) / 2) (by omega)
    have ih2 := csaReduceRange_eval xs v (s + (m + 3) / 2) ((m + 3) - (m + 3) / 2) (by omega)
    set p1 := csaReduceRange xs s ((m + 3) / 2) (by omega)
    set p2 := csaReduceRange xs (s + (m + 3) / 2) ((m + 3) - (m + 3) / 2) (by omega)
    set q1 := csa3to2 p1.1 p1.2 p2.1
    rw [csa3to2_eval q1.1 q1.2 p2.2 v]
    have hq1_eval := csa3to2_eval p1.1 p1.2 p2.1 v
    have hmod_step :
        (bitsVal (fun j ↦ (q1.1 j).eval v) + bitsVal (fun j ↦ (q1.2 j).eval v) +
          bitsVal (fun j ↦ (p2.2 j).eval v)) % 2 ^ B =
        ((bitsVal (fun j ↦ (p1.1 j).eval v) + bitsVal (fun j ↦ (p1.2 j).eval v)) +
          (bitsVal (fun j ↦ (p2.1 j).eval v) + bitsVal (fun j ↦ (p2.2 j).eval v))) % 2 ^ B := by
      rw [Nat.add_mod, hq1_eval, ← Nat.add_mod]; congr 1; ring
    rw [hmod_step, Nat.add_mod, ih1, ih2, ← Nat.add_mod]
    congr 1
    have hsplit : m + 3 = (m + 3) / 2 + ((m + 3) - (m + 3) / 2) := by omega
    have hsum : ∀ (a b : ℕ) (hab : s + (a + b) ≤ M),
        (∑ i : Fin (a + b), bitsVal (fun j ↦ (xs ⟨s + i.val, by omega⟩ j).eval v)) =
        (∑ i : Fin a, bitsVal (fun j ↦ (xs ⟨s + i.val, by omega⟩ j).eval v)) +
        (∑ i : Fin b, bitsVal (fun j ↦ (xs ⟨s + a + i.val, by omega⟩ j).eval v)) := fun a b _ ↦ by
      rw [Fin.sum_univ_add]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; funext j; congr 2; ext; simp [Nat.add_assoc]
    have hcast : ∑ i : Fin (m + 3), bitsVal (fun j ↦ (xs ⟨s + i.val, by omega⟩ j).eval v) =
        ∑ i : Fin ((m + 3) / 2 + ((m + 3) - (m + 3) / 2)),
          bitsVal (fun j ↦ (xs ⟨s + i.val, by omega⟩ j).eval v) := by
      refine Finset.sum_bij (fun i _ ↦ i.cast hsplit) (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ _ i₂ _ hi ↦ Fin.ext (by simpa using congr_arg Fin.val hi))
        (fun i _ ↦ ⟨i.cast hsplit.symm, Finset.mem_univ _, by ext; simp⟩) (fun _ _ ↦ rfl)
    rw [hcast, hsum ((m + 3) / 2) ((m + 3) - (m + 3) / 2) (by omega)]
termination_by _ len _ => len

private def claGroup {α : Type*} {B : ℕ} (a b : Fin B → Circuit α) :
    (l len : ℕ) → l + len ≤ B → Circuit α × Circuit α
  | _, 0, _ => (Circuit.const false, Circuit.const true)
  | l, 1, h => ((a ⟨l, by omega⟩).inf (b ⟨l, by omega⟩), (a ⟨l, by omega⟩).sup (b ⟨l, by omega⟩))
  | l, m + 2, h =>
    let half := (m + 2) / 2
    let gpL := claGroup a b l half (by omega)
    let gpR := claGroup a b (l + half) ((m + 2) - half) (by omega)
    (gpR.1.sup (gpR.2.inf gpL.1), gpR.2.inf gpL.2)
termination_by _ len _ => len

private lemma claGroup_bounded {α : Type*} {B D : ℕ} {a b : Fin B → Circuit α}
    (ha : ∀ j, BoundedCircuit D (a j)) (hb : ∀ j, BoundedCircuit D (b j)) :
    ∀ (l len : ℕ) (h : l + len ≤ B),
      BoundedCircuit (D + 1 + 2 * Nat.clog 2 (max len 1)) (claGroup a b l len h).1 ∧
      BoundedCircuit (D + 1 + 2 * Nat.clog 2 (max len 1)) (claGroup a b l len h).2
  | _, 0, _ => by
    rw [claGroup]
    exact ⟨boundedCircuit_mono (D₁ := 0) (boundedCircuit_const false) (by omega),
      boundedCircuit_mono (D₁ := 0) (boundedCircuit_const true) (by omega)⟩
  | l, 1, h => by
    rw [claGroup]
    exact ⟨boundedCircuit_mono (D₁ := D + 1)
        (boundedCircuit_inf (ha ⟨l, by omega⟩) (hb ⟨l, by omega⟩)) (by omega),
      boundedCircuit_mono (D₁ := D + 1)
        (boundedCircuit_sup (ha ⟨l, by omega⟩) (hb ⟨l, by omega⟩)) (by omega)⟩
  | l, m + 2, h => by
    have hhalf_lt : (m + 2) / 2 < m + 2 := by omega
    have _hrem_lt : (m + 2) - (m + 2) / 2 < m + 2 := by omega
    rw [claGroup]
    have ihL := claGroup_bounded ha hb l ((m + 2) / 2) (by omega)
    have ihR := claGroup_bounded ha hb (l + (m + 2) / 2) ((m + 2) - (m + 2) / 2) (by omega)
    have hclog_mono := Nat.clog_mono_right 2 (show max ((m + 2) / 2) 1 ≤
      max ((m + 2) - (m + 2) / 2) 1 by omega)
    have hmax_rem : max ((m + 2) - (m + 2) / 2) 1 = (m + 2 + 2 - 1) / 2 := by omega
    have hclog_step : Nat.clog 2 (m + 2) = Nat.clog 2 ((m + 2 + 2 - 1) / 2) + 1 :=
      Nat.clog_of_two_le (by omega) (by omega)
    set D' := D + 1 + 2 * Nat.clog 2 (max ((m + 2) - (m + 2) / 2) 1)
    have hD'_eq : D' + 2 = D + 1 + 2 * Nat.clog 2 (max (m + 2) 1) := by
      rw [show max (m + 2) 1 = m + 2 by omega, hclog_step, ← hmax_rem]; dsimp only [D']; omega
    have hL1 := boundedCircuit_mono ihL.1 (by omega : _ ≤ D')
    have hL2 := boundedCircuit_mono ihL.2 (by omega : _ ≤ D')
    have hG := boundedCircuit_sup (boundedCircuit_mono ihR.1 (by omega : D' ≤ D' + 1))
      (boundedCircuit_inf ihR.2 hL1)
    have hP : BoundedCircuit (D' + 2) _ :=
      boundedCircuit_mono (D₁ := D' + 1) (boundedCircuit_inf ihR.2 hL2) (by omega)
    rw [hD'_eq] at hG hP
    exact ⟨hG, hP⟩
termination_by _ len _ => len

private def rippleCarry {B : ℕ} (a b : Fin B → Bool) (cin : Bool) :
    (l len : ℕ) → l + len ≤ B → Bool
  | _, 0, _ => cin
  | l, len + 1, h =>
    let c := rippleCarry a b cin l len (by omega)
    let ai := a ⟨l + len, by omega⟩
    let bi := b ⟨l + len, by omega⟩
    (ai && bi) || ((ai || bi) && c)

private lemma rippleCarry_add {B : ℕ} (a b : Fin B → Bool) (cin : Bool)
    (l len₁ len₂ : ℕ) (h : l + (len₁ + len₂) ≤ B) :
    rippleCarry a b cin l (len₁ + len₂) h =
      rippleCarry a b (rippleCarry a b cin l len₁ (by omega)) (l + len₁) len₂ (by omega) := by
  induction len₂ with
  | zero => simp [rippleCarry]
  | succ len₂ ih =>
    have _hstep : l + (len₁ + (len₂ + 1)) = l + ((len₁ + len₂) + 1) := by omega
    change rippleCarry a b cin l ((len₁ + len₂) + 1) h = _
    simp only [rippleCarry]
    rw [ih (by omega)]
    have hidx : (⟨l + (len₁ + len₂), by omega⟩ : Fin B) = ⟨l + len₁ + len₂, by omega⟩ := by
      ext; dsimp; omega
    rw [hidx]

private lemma claGroup_eval {α : Type*} {B : ℕ} (a b : Fin B → Circuit α) (v : α → Bool) :
    ∀ (l len : ℕ) (h : l + len ≤ B) (cin : Bool),
      ((claGroup a b l len h).1.eval v || ((claGroup a b l len h).2.eval v && cin)) =
        rippleCarry (fun j ↦ (a j).eval v) (fun j ↦ (b j).eval v) cin l len h
  | _, 0, _, cin => by simp [claGroup, rippleCarry]
  | l, 1, h, cin => by simp [claGroup, rippleCarry]
  | l, m + 2, h, cin => by
    have hhalf_lt : (m + 2) / 2 < m + 2 := by omega
    have hrem_lt : (m + 2) - (m + 2) / 2 < m + 2 := by omega
    rw [claGroup]
    set half := (m + 2) / 2
    set rem := (m + 2) - half
    have hsplit : m + 2 = half + rem := by omega
    have ihL := claGroup_eval a b v l half (by omega) cin
    have ihR := claGroup_eval a b v (l + half) rem (by omega)
      (rippleCarry (fun j ↦ (a j).eval v) (fun j ↦ (b j).eval v) cin l half (by omega))
    simp only [Circuit.eval_sup, Circuit.eval_inf, Bool.sup_eq_bor, Bool.inf_eq_band]
    have hbool : ∀ gR pR gL pL c : Bool,
        ((gR || (pR && gL)) || ((pR && pL) && c)) = (gR || (pR && (gL || (pL && c)))) := by
      intro gR pR gL pL c; cases gR <;> cases pR <;> cases gL <;> cases pL <;> cases c <;> rfl
    rw [hbool, ihL, ihR, ← rippleCarry_add (fun j ↦ (a j).eval v) (fun j ↦ (b j).eval v)
      cin l half rem (by omega)]
    have heq : ∀ (k₁ k₂ : ℕ) (_hk : k₁ = k₂) (h₁ : l + k₁ ≤ B) (h₂ : l + k₂ ≤ B),
        rippleCarry (fun j ↦ (a j).eval v) (fun j ↦ (b j).eval v) cin l k₁ h₁ =
        rippleCarry (fun j ↦ (a j).eval v) (fun j ↦ (b j).eval v) cin l k₂ h₂ := by
      rintro k _ rfl _ _; rfl
    exact heq (half + rem) (m + 2) hsplit.symm (by omega) h
termination_by _ len _ _ => len

private def claAdd {α : Type*} {B : ℕ} (a b : Fin B → Circuit α) : Fin B → Circuit α :=
  fun j ↦ xor3Circuit (a j) (b j) (claGroup a b 0 j.val (by omega)).1

private lemma claAdd_bounded {α : Type*} {B D : ℕ} {a b : Fin B → Circuit α}
    (ha : ∀ j, BoundedCircuit D (a j)) (hb : ∀ j, BoundedCircuit D (b j)) (j : Fin B) :
    BoundedCircuit (D + 2 * Nat.clog 2 (max B 1) + 7) (claAdd a b j) := by
  dsimp only [claAdd]
  have hgp := (claGroup_bounded ha hb 0 j.val (by omega)).1
  have hclog := Nat.clog_mono_right 2 (show max j.val 1 ≤ max B 1 by omega)
  set D' := D + 1 + 2 * Nat.clog 2 (max B 1)
  have h1 := boundedCircuit_mono (D₁ := D) (ha j) (by omega : D ≤ D')
  have h2 := boundedCircuit_mono (D₁ := D) (hb j) (by omega : D ≤ D')
  have h3 := boundedCircuit_mono hgp (by omega : _ ≤ D')
  exact boundedCircuit_mono (D₁ := D' + 6) (boundedCircuit_xor3 h1 h2 h3) (by omega)

private lemma claAdd_eval {α : Type*} {B : ℕ} (a b : Fin B → Circuit α) (v : α → Bool) :
    bitsVal (fun j ↦ (claAdd a b j).eval v) =
      (bitsVal (fun j ↦ (a j).eval v) + bitsVal (fun j ↦ (b j).eval v)) % 2 ^ B := by
  let av : Fin B → Bool := fun j ↦ (a j).eval v
  let bv : Fin B → Bool := fun j ↦ (b j).eval v
  have hcarry : ∀ (j : Fin B),
      (claGroup a b 0 j.val (by omega)).1.eval v = rippleCarry av bv false 0 j.val (by omega) :=
    fun j ↦ by simpa [av, bv] using claGroup_eval a b v 0 j.val (by omega) false
  have hind : ∀ k (hk : k ≤ B),
      (∑ i : Fin B with i.val < k, if (claAdd a b i).eval v then 2 ^ i.val else 0) +
        (if rippleCarry av bv false 0 k (by omega) then 2 ^ k else 0) =
      (∑ i : Fin B with i.val < k, if av i then 2 ^ i.val else 0) +
        (∑ i : Fin B with i.val < k, if bv i then 2 ^ i.val else 0) := by
    intro k hk
    induction k with
    | zero => simp [rippleCarry]
    | succ k ih =>
      have hkB : k < B := hk
      have hfilt : ∀ f : Fin B → ℕ,
          (∑ i : Fin B with i.val < k + 1, f i) =
            (∑ i : Fin B with i.val < k, f i) + f ⟨k, hkB⟩ := fun f ↦ by
        have hset : (Finset.univ.filter fun i : Fin B ↦ i.val < k + 1) =
            insert ⟨k, hkB⟩ (Finset.univ.filter fun i : Fin B ↦ i.val < k) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hset, Finset.sum_insert (by simp)]; ring
      rw [hfilt, hfilt, hfilt]
      have hih := ih (Nat.le_of_succ_le hk)
      have hstep_c : (if (claAdd a b ⟨k, hkB⟩).eval v then 2 ^ k else 0) +
          (if rippleCarry av bv false 0 (k + 1) (by omega) then 2 ^ (k + 1) else 0) =
          (if av ⟨k, hkB⟩ then 2 ^ k else 0) + (if bv ⟨k, hkB⟩ then 2 ^ k else 0) +
            (if rippleCarry av bv false 0 k (by omega) then 2 ^ k else 0) := by
        simp only [claAdd, eval_xor3Circuit, hcarry ⟨k, hkB⟩, rippleCarry, Nat.zero_add, pow_succ']
        change (if bne (bne (av ⟨k, hkB⟩) (bv ⟨k, hkB⟩))
            (rippleCarry av bv false 0 k (by omega)) then 2 ^ k else 0) +
          (if (av ⟨k, hkB⟩ && bv ⟨k, hkB⟩) || ((av ⟨k, hkB⟩ || bv ⟨k, hkB⟩) &&
            rippleCarry av bv false 0 k (by omega)) then 2 * 2 ^ k else 0) = _
        cases av ⟨k, hkB⟩ <;> cases bv ⟨k, hkB⟩ <;>
          cases rippleCarry av bv false 0 k (by omega) <;> simp <;> ring
      linarith
  have hfull := hind B le_rfl
  have hall : ∀ f : Fin B → ℕ, (∑ i : Fin B with i.val < B, f i) = ∑ i : Fin B, f i :=
    fun f ↦ by congr 1; ext i; simp
  rw [hall, hall, hall] at hfull
  change bitsVal (fun j ↦ (claAdd a b j).eval v) +
      (if rippleCarry av bv false 0 B (by omega) then 2 ^ B else 0) =
      bitsVal av + bitsVal bv at hfull
  have hlt := bitsVal_lt (fun j ↦ (claAdd a b j).eval v)
  rw [← hfull]
  split_ifs
  · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  · rw [Nat.add_zero, Nat.mod_eq_of_lt hlt]

/-- Logarithmic-depth fan-in-2 circuit summing `M` `B`-bit circuit vectors modulo `2 ^ B`. -/
def multiAddCircuit {α : Type*} {M B : ℕ} (xs : Fin M → Fin B → Circuit α) :
    Fin B → Circuit α :=
  let p := csaReduceRange xs 0 M (by omega)
  claAdd p.1 p.2

/-- Depth and size bound for `multiAddCircuit`. -/
theorem multiAddCircuit_bounded {α : Type*} {M B D : ℕ} (xs : Fin M → Fin B → Circuit α)
    (hxs : ∀ r j, BoundedCircuit D (xs r j)) (j : Fin B) :
    BoundedCircuit (D + 12 * Nat.clog 2 (max M 1) + 2 * Nat.clog 2 (max B 1) + 7)
      (multiAddCircuit xs j) := by
  dsimp only [multiAddCircuit]
  have hp := csaReduceRange_bounded xs hxs 0 M (by omega)
  exact boundedCircuit_mono (claAdd_bounded hp.1 hp.2 j) (by omega)

/-- Evaluation identity for `multiAddCircuit`: computes the exact sum modulo `2 ^ B`. -/
theorem multiAddCircuit_eval {α : Type*} {M B : ℕ} (xs : Fin M → Fin B → Circuit α)
    (v : α → Bool) :
    bitsVal (fun j ↦ (multiAddCircuit xs j).eval v) =
      (∑ r : Fin M, bitsVal (fun j ↦ (xs r j).eval v)) % 2 ^ B := by
  dsimp only [multiAddCircuit]
  rw [claAdd_eval, csaReduceRange_eval]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1; funext j; congr 2; ext; simp

end Papers.lipics_ccc_2019_23

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Watson, "Amplification with One NP
   Oracle Query", lipics-icalp-2019-96, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.96.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2019_96.ZeroSidedSep2DT
public import Papers.lipics_icalp_2019_96.PrefixWeightOracle
public import Papers.lipics_icalp_2019_96.OracleLifting

import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Function
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic

/-!
# Zero-Sided Separation for `k = 2` (Theorem 2(iii))

Decision-tree lower bound and relativized oracle separation showing
`ZPP_{1/2}^{NP[1]} ⊈ ZPP_{>1/2}^{NP[1]}` (the `k = 2` case of Theorem 2(iii) in Watson,
ICALP 2019).

## Main results

* `Papers.«lipics-icalp-2019-96».zpp2_lb`:
  `ZPP_{1/2 + δ}^{NP[1]dt}(zpp2Fn N) ≥ δ * 2^(⌊log₂ N⌋/4 - 1)`.
* `Papers.«lipics-icalp-2019-96».theorem2_iii_k2_dt`: decision-tree separation for `k = 2`.
* `Papers.«lipics-icalp-2019-96».unarySliceLang_zpp2_mem_ZPPNP`: relativized `ZPP_{1/2}^{NP[1], A}`
  upper bound.
* `Papers.«lipics-icalp-2019-96».theorem2_iii_k2_relativized`: relativized oracle separation
  `∃ A, ZPP_{1/2}^{NP[1], A} ⊈ ZPP_{>1/2}^{NP[1], A}`.
-/

namespace Papers.lipics_icalp_2019_96

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open scoped BigOperators

public section

/-! ### Coupled Distribution and Decision-Tree Lower Bound for `zpp2Fn` -/

private def z2Pair0 (N : ℕ) (hℓ : 8 ≤ Nat.log 2 N)
    (σ : Equiv.Perm (Fin (z2M (Nat.log 2 N))))
    (p : Fin (z2M (Nat.log 2 N)) → Fin (z2S (Nat.log 2 N))) : Fin N → Bool :=
  let ℓ := Nat.log 2 N
  let m := z2M ℓ
  let s := z2S ℓ
  let r := z2R ℓ
  fun idx =>
    if h0 : idx.val % 2 = 0 ∧ idx.val / 2 < m then
      decide (m / 2 - r ≤ (σ ⟨idx.val / 2, h0.2⟩).val)
    else if h1 : idx.val % 2 = 1 ∧ idx.val < 2 ^ ℓ then
      let i : Fin m := ⟨(idx.val / 2) % m, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      let j : Fin s := ⟨(idx.val / 2) / m, by
      have ⟨_, hprod, _, _, _, _, _⟩ :
          1 + z2B ℓ + z2A ℓ = ℓ ∧ 2 * m * s = 2 ^ ℓ ∧ 2 ≤ z2R ℓ ∧
          4 * z2R ℓ * z2R ℓ ≤ m ∧ z2R ℓ ≤ s ∧ 2 * (m / 2) = m ∧ 4 * z2R ℓ ≤ m / 2 :=
        z2_param_facts hℓ
      have hlt : idx.val / 2 < m * s := by
        have := h1.2; have h2ms : 2 * (m * s) = 2 ^ ℓ := by rw [← mul_assoc]; exact hprod
        omega
      exact Nat.div_lt_of_lt_mul hlt⟩
      decide (((σ i).val < m / 2 - r ∨ m - r ≤ (σ i).val) ∧ j = p i)
    else false

private def z2Pair1 (N : ℕ) (hℓ : 8 ≤ Nat.log 2 N)
    (σ : Equiv.Perm (Fin (z2M (Nat.log 2 N))))
    (p : Fin (z2M (Nat.log 2 N)) → Fin (z2S (Nat.log 2 N))) : Fin N → Bool :=
  let ℓ := Nat.log 2 N
  let m := z2M ℓ
  let s := z2S ℓ
  let r := z2R ℓ
  fun idx =>
    if h0 : idx.val % 2 = 0 ∧ idx.val / 2 < m then
      let k := (σ ⟨idx.val / 2, h0.2⟩).val
      decide (m / 2 - r ≤ k ∧ k < m - 2 * r)
    else if h1 : idx.val % 2 = 1 ∧ idx.val < 2 ^ ℓ then
      let i : Fin m := ⟨(idx.val / 2) % m, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      let j : Fin s := ⟨(idx.val / 2) / m, by
      have ⟨_, hprod, _, _, _, _, _⟩ :
          1 + z2B ℓ + z2A ℓ = ℓ ∧ 2 * m * s = 2 ^ ℓ ∧ 2 ≤ z2R ℓ ∧
          4 * z2R ℓ * z2R ℓ ≤ m ∧ z2R ℓ ≤ s ∧ 2 * (m / 2) = m ∧ 4 * z2R ℓ ≤ m / 2 :=
        z2_param_facts hℓ
      have hlt : idx.val / 2 < m * s := by
        have := h1.2; have h2ms : 2 * (m * s) = 2 ^ ℓ := by rw [← mul_assoc]; exact hprod
        omega
      exact Nat.div_lt_of_lt_mul hlt⟩
      decide (((m / 2 - r ≤ (σ i).val ∧ (σ i).val < m - 2 * r) ∨ m - r ≤ (σ i).val) ∧ j = p i)
    else false

private def z2Ref (N : ℕ) (_hℓ : 8 ≤ Nat.log 2 N)
    (v : Fin (z2M (Nat.log 2 N)) → Bool) : Fin N → Bool :=
  let m := z2M (Nat.log 2 N)
  fun idx =>
    if h0 : idx.val % 2 = 0 ∧ idx.val / 2 < m then v ⟨idx.val / 2, h0.2⟩
    else false

private theorem z2Pair_isType {N : ℕ} (hℓ : 8 ≤ Nat.log 2 N)
    (σ : Equiv.Perm (Fin (z2M (Nat.log 2 N))))
    (p : Fin (z2M (Nat.log 2 N)) → Fin (z2S (Nat.log 2 N))) :
    z2IsType N hℓ false (z2Pair0 N hℓ σ p) ∧ z2IsType N hℓ true (z2Pair1 N hℓ σ p) := by
  let ℓ := Nat.log 2 N
  let m := z2M ℓ
  let s := z2S ℓ
  let r := z2R ℓ
  have ⟨_, hprod, hr2, _, _, heven, h4r⟩ :
      1 + z2B ℓ + z2A ℓ = ℓ ∧ 2 * m * s = 2 ^ ℓ ∧ 2 ≤ r ∧
      4 * r * r ≤ m ∧ r ≤ s ∧ 2 * (m / 2) = m ∧ 4 * r ≤ m / 2 := z2_param_facts hℓ
  have hm_pos : 0 < m := Nat.two_pow_pos _
  have hcard_range : ∀ a b : ℕ, a ≤ b → b ≤ m →
      (Finset.univ.filter fun i : Fin m => a ≤ (σ i).val ∧ (σ i).val < b).card = b - a := by
    intro a b hab hbm
    have hbij : (Finset.univ.filter fun i : Fin m => a ≤ (σ i).val ∧ (σ i).val < b).card =
        (Finset.univ : Finset (Fin (b - a))).card :=
      Finset.card_bij (fun i hi => ⟨(σ i).val - a, by
          have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ h => by
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          have hv := congrArg Fin.val h; dsimp only at hv
          exact σ.injective (Fin.ext (by omega)))
        (fun k _ => ⟨σ.symm ⟨a + k.val, by change a + k.val < m; omega⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
          omega, Fin.ext (by simp)⟩)
    simpa using hbij
  have hpay_wt : ∀ (Q : Fin m → Prop) [DecidablePred Q] (α : Fin N → Bool),
      (∀ i j, α (z2PayIdx N hℓ i j) = decide (Q i ∧ j = p i)) →
      ∀ i, z2PayWt N hℓ α i = if Q i then 1 else 0 := by
    intro Q _ α hα i
    simp only [z2PayWt_eq_card, hα]
    by_cases hq : Q i
    · have : (Finset.univ.filter fun j : Fin s => decide (Q i ∧ j = p i) = true) = {p i} := by
        ext j; simp [hq]
      rw [this, Finset.card_singleton, ite_eq_left_iff.mpr fun h => absurd hq h]
    · have : (Finset.univ.filter fun j : Fin s => decide (Q i ∧ j = p i) = true) = ∅ := by
        ext j; simp [hq]
      rw [this, Finset.card_empty, ite_eq_right_iff.mpr fun h => absurd h hq]
  have hp0 : ∀ i j, z2Pair0 N hℓ σ p (z2PayIdx N hℓ i j) =
      decide (((σ i).val < m / 2 - r ∨ m - r ≤ (σ i).val) ∧ j = p i) := by
    intro i j
    have hmod : (1 + 2 * (i.val + m * j.val)) % 2 = 1 := by omega
    have hlt : 1 + 2 * (i.val + m * j.val) < 2 ^ ℓ := by
      have hi := i.isLt; have hj := j.isLt
      have : m * (j.val + 1) ≤ m * s := Nat.mul_le_mul_left m hj
      nlinarith
    have hdiv : (1 + 2 * (i.val + m * j.val)) / 2 = i.val + m * j.val := by omega
    have hmodm : (i.val + m * j.val) % m = i.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    have hdivm : (i.val + m * j.val) / m = j.val := by
      rw [Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt i.isLt, zero_add]
    dsimp only [z2Pair0, m, s, r, ℓ] at hmod hlt hdiv hmodm hdivm ⊢
    simp only [z2PayIdx_val, hmod, show (1 : ℕ) ≠ 0 by decide, false_and, ↓reduceDIte, hlt,
      and_self, hdiv, hmodm, hdivm]
  have hp1 : ∀ i j, z2Pair1 N hℓ σ p (z2PayIdx N hℓ i j) =
      decide (((m / 2 - r ≤ (σ i).val ∧ (σ i).val < m - 2 * r) ∨ m - r ≤ (σ i).val) ∧
        j = p i) := by
    intro i j
    have hmod : (1 + 2 * (i.val + m * j.val)) % 2 = 1 := by omega
    have hlt : 1 + 2 * (i.val + m * j.val) < 2 ^ ℓ := by
      have hi := i.isLt; have hj := j.isLt
      have : m * (j.val + 1) ≤ m * s := Nat.mul_le_mul_left m hj
      nlinarith
    have hdiv : (1 + 2 * (i.val + m * j.val)) / 2 = i.val + m * j.val := by omega
    have hmodm : (i.val + m * j.val) % m = i.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    have hdivm : (i.val + m * j.val) / m = j.val := by
      rw [Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt i.isLt, zero_add]
    dsimp only [z2Pair1, m, s, r, ℓ] at hmod hlt hdiv hmodm hdivm ⊢
    simp only [z2PayIdx_val, hmod, show (1 : ℕ) ≠ 0 by decide, false_and, ↓reduceDIte, hlt,
      and_self, hdiv, hmodm, hdivm]
  have hwt0 := hpay_wt (fun i => (σ i).val < m / 2 - r ∨ m - r ≤ (σ i).val) (z2Pair0 N hℓ σ p) hp0
  have hwt1 := hpay_wt (fun i =>
    (m / 2 - r ≤ (σ i).val ∧ (σ i).val < m - 2 * r) ∨ m - r ≤ (σ i).val) (z2Pair1 N hℓ σ p) hp1
  have ht0 : ∀ i : Fin m, z2Tag N hℓ (z2Pair0 N hℓ σ p) i = decide (m / 2 - r ≤ (σ i).val) := by
    intro i
    rw [z2Tag_eq]; dsimp only [z2Pair0, m, r, ℓ]
    have hilt : i.val < z2M (Nat.log 2 N) := i.isLt
    simp only [z2TagIdx_val, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      hilt, and_self, ↓reduceDIte, Fin.eta]
  have ht1 : ∀ i : Fin m, z2Tag N hℓ (z2Pair1 N hℓ σ p) i =
      decide (m / 2 - r ≤ (σ i).val ∧ (σ i).val < m - 2 * r) := by
    intro i
    rw [z2Tag_eq]; dsimp only [z2Pair1, m, r, ℓ]
    have hilt : i.val < z2M (Nat.log 2 N) := i.isLt
    simp only [z2TagIdx_val, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      hilt, and_self, ↓reduceDIte, Fin.eta]
  constructor
  · refine ⟨fun i => by rw [hwt0]; split_ifs <;> omega, ?_, ?_, ?_⟩
    · simp only [Bool.not_false, ht0, decide_eq_true_eq]
      have hfilt : (Finset.univ.filter fun i : Fin m => m / 2 - r ≤ (σ i).val) =
          Finset.univ.filter fun i : Fin m => m / 2 - r ≤ (σ i).val ∧ (σ i).val < m := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨h, (σ i).isLt⟩, fun h => h.1⟩
      rw [hfilt, hcard_range (m / 2 - r) m (by omega) le_rfl]
      change m - (m / 2 - r) = m / 2 + r; omega
    · simp only [Bool.not_false, ht0, decide_eq_true_eq, hwt0]
      have hfilt : (Finset.univ.filter fun i : Fin m =>
          m / 2 - r ≤ (σ i).val ∧
            (if (σ i).val < m / 2 - r ∨ m - r ≤ (σ i).val then 1 else 0) = 0) =
          Finset.univ.filter fun i : Fin m => m / 2 - r ≤ (σ i).val ∧ (σ i).val < m - r := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hi : (σ i).val < m := (σ i).isLt
        dsimp only [m, r, ℓ] at hi h4r heven hr2 ⊢
        split_ifs with h
        · simp only [and_false, false_iff]; omega
        · simp only [and_true]; constructor <;> intro <;> omega
      rw [hfilt, hcard_range (m / 2 - r) (m - r) (by omega) (by omega)]
      change m - r - (m / 2 - r) = m / 2; omega
    · intro i hi
      rw [ht0, decide_eq_false_iff_not] at hi
      rw [hwt0]; split_ifs <;> omega
  · refine ⟨fun i => by rw [hwt1]; split_ifs <;> omega, ?_, ?_, ?_⟩
    · simp only [Bool.not_true, ht1, decide_eq_false_iff_not]
      have hcomp : (Finset.univ.filter fun i : Fin m =>
          ¬ (m / 2 - r ≤ (σ i).val ∧ (σ i).val < m - 2 * r)) =
          Finset.univ \ (Finset.univ.filter fun i : Fin m =>
            m / 2 - r ≤ (σ i).val ∧ (σ i).val < m - 2 * r) := by
        ext i; simp
      rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hcard_range (m / 2 - r) (m - 2 * r) (by omega) (by omega)]
      change m - (m - 2 * r - (m / 2 - r)) = m / 2 + r; omega
    · simp only [Bool.not_true, ht1, decide_eq_false_iff_not, hwt1]
      have hfilt : (Finset.univ.filter fun i : Fin m =>
          ¬ (m / 2 - r ≤ (σ i).val ∧ (σ i).val < m - 2 * r) ∧
          (if (m / 2 - r ≤ (σ i).val ∧ (σ i).val < m - 2 * r) ∨ m - r ≤ (σ i).val
            then 1 else 0) = 0) =
          (Finset.univ.filter fun i : Fin m => 0 ≤ (σ i).val ∧ (σ i).val < m / 2 - r) ∪
          (Finset.univ.filter fun i : Fin m => m - 2 * r ≤ (σ i).val ∧ (σ i).val < m - r) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        have hi : (σ i).val < m := (σ i).isLt
        dsimp only [m, r, ℓ] at hi h4r heven hr2 ⊢
        split_ifs with h
        · simp only [and_false, false_iff]; omega
        · simp only [and_true]; constructor <;> intro <;> omega
      have hdisj : Disjoint
          (Finset.univ.filter fun i : Fin m => 0 ≤ (σ i).val ∧ (σ i).val < m / 2 - r)
          (Finset.univ.filter fun i : Fin m => m - 2 * r ≤ (σ i).val ∧ (σ i).val < m - r) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      rw [hfilt, Finset.card_union_of_disjoint hdisj,
        hcard_range 0 (m / 2 - r) (Nat.zero_le _) (by omega),
        hcard_range (m - 2 * r) (m - r) (by omega) (by omega)]
      change m / 2 - r - 0 + (m - r - (m - 2 * r)) = m / 2; omega
    · intro i hi
      rw [ht1, decide_eq_true_eq] at hi
      rw [hwt1]; split_ifs <;> omega

/-- **Decision-Tree Lower Bound for `zpp2Fn`**: every `ZPP_{1/2 + δ}^{NP[1]dt}` randomized
decision tree computing `zpp2Fn N` (`8 ≤ Nat.log 2 N`, `0 < δ`) has cost at least
`δ * 2 ^ (Nat.log 2 N / 4 - 1)`. -/
theorem zpp2_lb {N : ℕ} (hℓ : 8 ≤ Nat.log 2 N) {δ : ℝ} (hδ : 0 < δ)
    (T : RandNPOracleDTree (Fin N) 1 (Option Bool))
    (hT : T.ComputesZPP (1 / 2 + δ) (zpp2Fn N)) :
    δ * (2 : ℝ) ^ (Nat.log 2 N / 4 - 1) ≤ (T.cost : ℝ) := by
  classical
  let ℓ := Nat.log 2 N
  let m := z2M ℓ
  let s := z2S ℓ
  let r := z2R ℓ
  have ⟨_, hprod, hr2, h4rr, hrs, heven, h4r⟩ :
      1 + z2B ℓ + z2A ℓ = ℓ ∧ 2 * m * s = 2 ^ ℓ ∧ 2 ≤ r ∧
      4 * r * r ≤ m ∧ r ≤ s ∧ 2 * (m / 2) = m ∧ 4 * r ≤ m / 2 := z2_param_facts hℓ
  have hm_pos : 0 < m := Nat.two_pow_pos _
  have hs_pos : 0 < s := Nat.two_pow_pos _
  have hdepth_le : ∀ idx : Fin T.size, (T.tree idx).depth ≤ T.cost := fun idx =>
    (RandNPOracleDTree.height_le_iff.mp le_rfl idx).trans (Nat.le_add_right _ _)
  have hδ_le : δ ≤ 1 / 2 := by
    have hdef := (hT (z2Default N) (z2Default_mem_dom N)).2
    have hle : ((Finset.univ.filter fun idx : Fin T.size =>
        (npOracleDTreeEval (T.tree idx) (z2Default N)).isSome = true).card : ℝ) ≤
        (T.size : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    have hsz_pos : (0 : ℝ) < (T.size : ℝ) := Nat.cast_pos.mpr T.size_pos
    nlinarith
  by_cases hbig : r ≤ 2 * T.cost
  · have hbigR : (r : ℝ) ≤ 2 * (T.cost : ℝ) := by exact_mod_cast hbig
    have hr_eq : (r : ℝ) = (2 : ℝ) ^ (ℓ / 4 - 1) := by
      rw [show r = z2R ℓ from rfl, z2R_eq_pow]; push_cast; rfl
    nlinarith
  · push Not at hbig
    let vOf (σ : Equiv.Perm (Fin m)) : Fin m → Bool :=
      fun i => decide (m / 2 - r ≤ (σ i).val)
    -- Bound bad `(σ, p)` count per tree `t`.
    have hper_tree : ∀ (idx : Fin T.size),
        (∑ σ : Equiv.Perm (Fin m), ∑ p : Fin m → Fin s,
          (((if (npOracleDTreeEval (T.tree idx) (z2Pair0 N hℓ σ p)).isSome then (1 : ℕ) else 0) +
           (if (npOracleDTreeEval (T.tree idx) (z2Pair1 N hℓ σ p)).isSome then 1 else 0) : ℕ) :
           ℝ)) ≤
          (1 + 4 * (T.cost : ℝ) * (r : ℝ) / (m : ℝ) + (T.cost : ℝ) / (s : ℝ)) *
            ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ((s : ℝ) ^ m)) := by
      intro idx
      let t := T.tree idx
      have hsmall : t.depth + npOracleDTreeMaxWidth t < r := by
        have hc : npOracleDTreeCost t ≤ T.cost := T.tree_cost_le idx
        rw [npOracleDTreeCost_eq] at hc
        omega
      have hzero : ∀ α ∈ (zpp2Fn N).dom, ∀ b : Bool,
          npOracleDTreeEval t α = some b → b = (zpp2Fn N).val α :=
        fun α hα b hb => (hT α hα).1 idx b hb
      let badTag (σ : Equiv.Perm (Fin m)) : Prop :=
        ∃ i : Fin m, z2TagIdx N hℓ i ∈ treePath t (z2Ref N hℓ (vOf σ)) ∧ m - 2 * r ≤ (σ i).val
      let badPay (σ : Equiv.Perm (Fin m)) (p : Fin m → Fin s) : Prop :=
        ∃ i : Fin m, z2PayIdx N hℓ i (p i) ∈ treePath t (z2Ref N hℓ (vOf σ))
      have hgood_same : ∀ (σ : Equiv.Perm (Fin m)) (p : Fin m → Fin s),
          ¬ badTag σ → ¬ badPay σ p →
          t.eval (z2Pair0 N hℓ σ p) = t.eval (z2Pair1 N hℓ σ p) := by
        intro σ p hbt hbp
        have h0 : t.eval (z2Pair0 N hℓ σ p) = t.eval (z2Ref N hℓ (vOf σ)) := by
          refine eval_eq_of_eq_on_treePath t fun coord hcoord => ?_
          dsimp only [z2Pair0, z2Ref, vOf, m, s, r, ℓ]
          by_cases hc0 : coord.val % 2 = 0 ∧ coord.val / 2 < z2M (Nat.log 2 N)
          · rw [dite_eq_left_of_eq_true (eq_true hc0), dite_eq_left_of_eq_true (eq_true hc0)]
          · rw [dite_eq_right_of_eq_false (eq_false hc0), dite_eq_right_of_eq_false (eq_false hc0)]
            by_cases hc1 : coord.val % 2 = 1 ∧ coord.val < 2 ^ Nat.log 2 N
            · rw [dite_eq_left_of_eq_true (eq_true hc1)]
              let i : Fin m := ⟨(coord.val / 2) % m, Nat.mod_lt _ hm_pos⟩
              let j : Fin s := ⟨(coord.val / 2) / m, by
                have hlt : coord.val / 2 < m * s := by
                  have := hc1.2
                  have h2ms : 2 * (m * s) = 2 ^ ℓ := by rw [← mul_assoc]; exact hprod
                  dsimp only [m, s, ℓ] at h2ms ⊢; omega
                exact Nat.div_lt_of_lt_mul hlt⟩
              have hceq : coord = z2PayIdx N hℓ i j := by
                apply Fin.ext; rw [z2PayIdx_val]; dsimp only [i, j, m, ℓ]
                have := Nat.mod_add_div (coord.val / 2) (z2M (Nat.log 2 N)); omega
              have hne : j ≠ p i := fun heq => hbp ⟨i, by rw [← heq, ← hceq]; exact hcoord⟩
              rw [decide_eq_false_iff_not]; rintro ⟨_, hj⟩
              exact hne (Fin.ext (by simpa [j, i] using congrArg Fin.val hj))
            · rw [dite_eq_right_of_eq_false (eq_false hc1)]
        have h1 : t.eval (z2Pair1 N hℓ σ p) = t.eval (z2Ref N hℓ (vOf σ)) := by
          refine eval_eq_of_eq_on_treePath t fun coord hcoord => ?_
          dsimp only [z2Pair1, z2Ref, vOf, m, s, r, ℓ]
          by_cases hc0 : coord.val % 2 = 0 ∧ coord.val / 2 < z2M (Nat.log 2 N)
          · rw [dite_eq_left_of_eq_true (eq_true hc0), dite_eq_left_of_eq_true (eq_true hc0)]
            let i : Fin m := ⟨coord.val / 2, hc0.2⟩
            have hceq : coord = z2TagIdx N hℓ i := by
              apply Fin.ext; rw [z2TagIdx_val]; dsimp only [i]; omega
            have hlt : (σ i).val < z2M (Nat.log 2 N) - 2 * z2R (Nat.log 2 N) := by
              by_contra hge; exact hbt ⟨i, hceq ▸ hcoord, by dsimp only [m, r, ℓ]; omega⟩
            dsimp only [i] at hlt
            rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, hlt, and_true]
          · rw [dite_eq_right_of_eq_false (eq_false hc0), dite_eq_right_of_eq_false (eq_false hc0)]
            by_cases hc1 : coord.val % 2 = 1 ∧ coord.val < 2 ^ Nat.log 2 N
            · rw [dite_eq_left_of_eq_true (eq_true hc1)]
              let i : Fin m := ⟨(coord.val / 2) % m, Nat.mod_lt _ hm_pos⟩
              let j : Fin s := ⟨(coord.val / 2) / m, by
                have hlt : coord.val / 2 < m * s := by
                  have := hc1.2
                  have h2ms : 2 * (m * s) = 2 ^ ℓ := by rw [← mul_assoc]; exact hprod
                  dsimp only [m, s, ℓ] at h2ms ⊢; omega
                exact Nat.div_lt_of_lt_mul hlt⟩
              have hceq : coord = z2PayIdx N hℓ i j := by
                apply Fin.ext; rw [z2PayIdx_val]; dsimp only [i, j, m, ℓ]
                have := Nat.mod_add_div (coord.val / 2) (z2M (Nat.log 2 N)); omega
              have hne : j ≠ p i := fun heq => hbp ⟨i, by rw [← heq, ← hceq]; exact hcoord⟩
              rw [decide_eq_false_iff_not]; rintro ⟨_, hj⟩
              exact hne (Fin.ext (by simpa [j, i] using congrArg Fin.val hj))
            · rw [dite_eq_right_of_eq_false (eq_false hc1)]
        rw [h0, h1]
      -- Bound `badTag` count via fiber uniformity over `v = vOf σ`.
      have hbadTag_card :
          (m / 2 + r) * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => badTag σ).card ≤
            t.depth * (2 * r) * Fintype.card (Equiv.Perm (Fin m)) := by
        let A : Finset (Fin m) := Finset.univ.filter fun k : Fin m => m / 2 - r ≤ k.val
        let B : Finset (Fin m) := Finset.univ.filter fun k : Fin m => m - 2 * r ≤ k.val
        have hBA : B ⊆ A := by
          intro k hk; simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega
        have hA_card : A.card = m / 2 + r := by
          have hbij : A.card = (Finset.univ : Finset (Fin (m / 2 + r))).card :=
            Finset.card_bij (fun k hk => ⟨k.val - (m / 2 - r), by
                have := (Finset.mem_filter.mp hk).2; have := k.isLt; omega⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun k₁ hk₁ k₂ hk₂ h => by
                have h1 := (Finset.mem_filter.mp hk₁).2
                have h2 := (Finset.mem_filter.mp hk₂).2
                have hv := congrArg Fin.val h; dsimp only at hv
                exact Fin.ext (by omega))
              (fun j _ => ⟨⟨m / 2 - r + j.val, by omega⟩, by
                simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
                Fin.ext (by simp)⟩)
          simpa using hbij
        have hB_card : B.card = 2 * r := by
          have hbij : B.card = (Finset.univ : Finset (Fin (2 * r))).card :=
            Finset.card_bij (fun k hk => ⟨k.val - (m - 2 * r), by
                have := (Finset.mem_filter.mp hk).2; have := k.isLt; omega⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun k₁ hk₁ k₂ hk₂ h => by
                have h1 := (Finset.mem_filter.mp hk₁).2
                have h2 := (Finset.mem_filter.mp hk₂).2
                have hv := congrArg Fin.val h; dsimp only at hv
                exact Fin.ext (by omega))
              (fun j _ => ⟨⟨m - 2 * r + j.val, by omega⟩, by
                simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
                Fin.ext (by simp)⟩)
          simpa using hbij
        have hfiber : ∀ v : Fin m → Bool,
            (m / 2 + r) * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
              vOf σ = v ∧ badTag σ).card ≤
              t.depth * (2 * r) *
                (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => vOf σ = v).card := by
          intro v
          let Qv : Finset (Fin m) :=
            Finset.univ.filter fun i : Fin m => z2TagIdx N hℓ i ∈ treePath t (z2Ref N hℓ v) ∧
              v i = true
          have hQv_card : Qv.card ≤ t.depth := by
            have hsub : Qv.image (z2TagIdx N hℓ) ⊆ treePath t (z2Ref N hℓ v) := by
              intro c hc; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
              exact (Finset.mem_filter.mp hi).2.1
            rw [← Finset.card_image_of_injective Qv (z2TagIdx_injective hℓ)]
            exact (Finset.card_le_card hsub).trans (card_treePath_le t _)
          have hsub_bad : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
              vOf σ = v ∧ badTag σ) ⊆
              Qv.biUnion fun i => Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
                vOf σ = v ∧ σ i ∈ B := by
            intro σ hσ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Qv, B]
              at hσ ⊢
            obtain ⟨hv, i, hmem, hge⟩ := hσ
            have hvi : v i = true := by
              rw [← hv]; simp only [vOf, decide_eq_true_eq]; omega
            exact ⟨i, ⟨hv ▸ hmem, hvi⟩, hv, hge⟩
          have hinv_v : ∀ (σ : Equiv.Perm (Fin m)) (a₁ : Fin m), a₁ ∈ A → ∀ a₂ ∈ A,
              vOf (Equiv.swap a₁ a₂ * σ) = v ↔ vOf σ = v := by
            intro σ a₁ ha₁ a₂ ha₂
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
            have heq : vOf (Equiv.swap a₁ a₂ * σ) = vOf σ := by
              funext j
              dsimp only [vOf]
              rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
              simp only [Equiv.Perm.mul_apply]
              by_cases h1 : σ j = a₁
              · rw [h1, Equiv.swap_apply_left]; exact ⟨fun _ => ha₁, fun _ => ha₂⟩
              · by_cases h2 : σ j = a₂
                · rw [h2, Equiv.swap_apply_right]; exact ⟨fun _ => ha₂, fun _ => ha₁⟩
                · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
            rw [heq]
          calc (m / 2 + r) * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
                  vOf σ = v ∧ badTag σ).card
              ≤ (m / 2 + r) * (Qv.biUnion fun i =>
                  Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
                    vOf σ = v ∧ σ i ∈ B).card :=
                Nat.mul_le_mul_left _ (Finset.card_le_card hsub_bad)
            _ ≤ (m / 2 + r) * ∑ i ∈ Qv, (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
                  vOf σ = v ∧ σ i ∈ B).card :=
                Nat.mul_le_mul_left _ Finset.card_biUnion_le
            _ = ∑ i ∈ Qv, A.card * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
                  vOf σ = v ∧ σ i ∈ B).card := by
                rw [Finset.mul_sum, hA_card]
            _ = ∑ _i ∈ Qv, B.card * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
                  vOf σ = v).card := by
                refine Finset.sum_congr rfl fun i hi => perm_fiber_uniform
                  (fun σ => vOf σ = v) i hBA (fun σ hσ => ?_) hinv_v
                have hvi := (Finset.mem_filter.mp hi).2.2
                rw [← hσ] at hvi
                simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
                simpa [vOf] using hvi
            _ = Qv.card * (2 * r) * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
                  vOf σ = v).card := by
                rw [Finset.sum_const, smul_eq_mul, hB_card]; ring
            _ ≤ t.depth * (2 * r) * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
                  vOf σ = v).card :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hQv_card)
        have hpart1 : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => badTag σ).card =
            ∑ v : Fin m → Bool, (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
              vOf σ = v ∧ badTag σ).card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := vOf) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun v _ => by
            congr 1; ext σ; simp [and_comm]
        have hpart2 : Fintype.card (Equiv.Perm (Fin m)) =
            ∑ v : Fin m → Bool, (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
              vOf σ = v).card := by
          rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := vOf)
            (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        rw [hpart1, Finset.mul_sum, hpart2, Finset.mul_sum]
        exact Finset.sum_le_sum fun v _ => hfiber v
      -- Bound `badPay` count per `σ` via `coord_fiber_hits_le`.
      have hbadPay_card : ∀ σ : Equiv.Perm (Fin m),
          s * (Finset.univ.filter fun p : Fin m → Fin s => badPay σ p).card ≤
            t.depth * s ^ m := by
        intro σ
        let Qp : Finset (Fin m × Fin s) :=
          Finset.univ.filter fun q : Fin m × Fin s =>
            z2PayIdx N hℓ q.1 q.2 ∈ treePath t (z2Ref N hℓ (vOf σ))
        have hQp_card : Qp.card ≤ t.depth := by
          have hsub : Qp.image (fun q : Fin m × Fin s => z2PayIdx N hℓ q.1 q.2) ⊆
              treePath t (z2Ref N hℓ (vOf σ)) := by
            intro c hc; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hc
            exact (Finset.mem_filter.mp hq).2
          rw [← Finset.card_image_of_injective Qp (z2PayIdx_injective hℓ)]
          exact (Finset.card_le_card hsub).trans (card_treePath_le t _)
        have hfilt : (Finset.univ.filter fun p : Fin m → Fin s => badPay σ p) =
            Finset.univ.filter fun p : Fin m → Fin s => True ∧ ∃ q ∈ Qp, p q.1 = q.2 := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, badPay, Qp, Prod.exists]
          exact ⟨fun ⟨i, hi⟩ => ⟨i, p i, hi, rfl⟩, fun ⟨i, j, hi, hj⟩ => ⟨i, hj ▸ hi⟩⟩
        rw [hfilt]
        have hle := coord_fiber_hits_le (fun _ : Fin m → Fin s => True) Finset.univ Qp
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ => Iff.rfl)
        have hall : (Finset.univ.filter fun _ : Fin m → Fin s => True).card = s ^ m := by
          simp [Fintype.card_fin]
        rw [hall] at hle
        exact hle.trans (Nat.mul_le_mul_right _ hQp_card)
      -- Combine good + bad bounds in ℕ, then cast to ℝ.
      have hnat_sum :
          (∑ σ : Equiv.Perm (Fin m), ∑ p : Fin m → Fin s,
            ((if (npOracleDTreeEval t (z2Pair0 N hℓ σ p)).isSome then (1 : ℕ) else 0) +
             (if (npOracleDTreeEval t (z2Pair1 N hℓ σ p)).isSome then 1 else 0))) ≤
            Fintype.card (Equiv.Perm (Fin m)) * s ^ m +
            (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => badTag σ).card * s ^ m +
            ∑ σ : Equiv.Perm (Fin m),
              (Finset.univ.filter fun p : Fin m → Fin s => badPay σ p).card := by
        have hpt : ∀ (σ : Equiv.Perm (Fin m)) (p : Fin m → Fin s),
            ((if (npOracleDTreeEval t (z2Pair0 N hℓ σ p)).isSome then (1 : ℕ) else 0) +
             (if (npOracleDTreeEval t (z2Pair1 N hℓ σ p)).isSome then 1 else 0)) ≤
              1 + (if badTag σ then 1 else 0) + (if badPay σ p then 1 else 0) := by
          intro σ p
          by_cases hbt : badTag σ
          · simp only [hbt, ↓reduceIte]; split_ifs <;> omega
          · by_cases hbp : badPay σ p
            · simp only [hbt, hbp, ↓reduceIte]; split_ifs <;> omega
            · simp only [hbt, hbp, ↓reduceIte, add_zero]
              obtain ⟨h0, h1⟩ := z2Pair_isType hℓ σ p
              exact z2_same_leaf_score_le_one hℓ t hzero hsmall h0 h1 (hgood_same σ p hbt hbp)
        calc ∑ σ, ∑ p, _
            ≤ ∑ σ : Equiv.Perm (Fin m), ∑ p : Fin m → Fin s,
                (1 + (if badTag σ then 1 else 0) + (if badPay σ p then 1 else 0)) :=
              Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun p _ => hpt σ p
          _ = _ := by
              simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fun, Fintype.card_fin, smul_eq_mul, mul_one,
                ← Finset.card_filter]
              have hmid : (∑ σ : Equiv.Perm (Fin m), s ^ m * if badTag σ then 1 else 0) =
                  (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => badTag σ).card * s ^ m := by
                rw [Finset.card_filter, Finset.sum_mul]
                refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> ring
              rw [hmid]
      have hbadTag_R :
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) => badTag σ).card : ℝ) ≤
            4 * (T.cost : ℝ) * (r : ℝ) / (m : ℝ) * (Fintype.card (Equiv.Perm (Fin m)) : ℝ) := by
        have h1 : m * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => badTag σ).card ≤
            4 * T.cost * r * Fintype.card (Equiv.Perm (Fin m)) := by
          have hd : t.depth ≤ T.cost := hdepth_le idx
          have h2 : m ≤ 2 * (m / 2 + r) := by omega
          calc m * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => badTag σ).card
              ≤ 2 * ((m / 2 + r) * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
                  badTag σ).card) := by nlinarith
            _ ≤ 2 * (t.depth * (2 * r) * Fintype.card (Equiv.Perm (Fin m))) :=
                Nat.mul_le_mul_left 2 hbadTag_card
            _ ≤ 2 * (T.cost * (2 * r) * Fintype.card (Equiv.Perm (Fin m))) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd))
            _ = 4 * T.cost * r * Fintype.card (Equiv.Perm (Fin m)) := by ring
        have h1R : (m : ℝ) *
            ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) => badTag σ).card : ℝ) ≤
            4 * (T.cost : ℝ) * (r : ℝ) * (Fintype.card (Equiv.Perm (Fin m)) : ℝ) := by
          exact_mod_cast h1
        have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
        rw [div_mul_eq_mul_div, le_div_iff₀ hmR]; linarith
      have hbadPay_R :
          ((∑ σ : Equiv.Perm (Fin m),
            (Finset.univ.filter fun p : Fin m → Fin s => badPay σ p).card : ℕ) : ℝ) ≤
            (T.cost : ℝ) / (s : ℝ) *
              ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ((s : ℝ) ^ m)) := by
        have h1 : s * (∑ σ : Equiv.Perm (Fin m),
            (Finset.univ.filter fun p : Fin m → Fin s => badPay σ p).card) ≤
            T.cost * (Fintype.card (Equiv.Perm (Fin m)) * s ^ m) := by
          have hd : t.depth ≤ T.cost := hdepth_le idx
          calc s * ∑ σ, _ = ∑ σ, s * (Finset.univ.filter fun p => badPay σ p).card :=
                Finset.mul_sum _ _ _
            _ ≤ ∑ _σ : Equiv.Perm (Fin m), t.depth * s ^ m :=
                Finset.sum_le_sum fun σ _ => hbadPay_card σ
            _ = Fintype.card (Equiv.Perm (Fin m)) * (t.depth * s ^ m) := by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
            _ ≤ Fintype.card (Equiv.Perm (Fin m)) * (T.cost * s ^ m) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd)
            _ = T.cost * (Fintype.card (Equiv.Perm (Fin m)) * s ^ m) := by ring
        have h1R : (s : ℝ) * ((∑ σ : Equiv.Perm (Fin m),
            (Finset.univ.filter fun p : Fin m → Fin s => badPay σ p).card : ℕ) : ℝ) ≤
            (T.cost : ℝ) * ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ((s : ℝ) ^ m)) := by
          exact_mod_cast h1
        have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
        rw [div_mul_eq_mul_div, le_div_iff₀ hsR]; linarith
      have hnatR :
          (∑ σ : Equiv.Perm (Fin m), ∑ p : Fin m → Fin s,
            (((if (npOracleDTreeEval t (z2Pair0 N hℓ σ p)).isSome then (1 : ℕ) else 0) +
             (if (npOracleDTreeEval t (z2Pair1 N hℓ σ p)).isSome then 1 else 0) : ℕ) : ℝ)) ≤
          (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ((s : ℝ) ^ m) +
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) => badTag σ).card : ℝ) * ((s : ℝ) ^ m) +
          ((∑ σ : Equiv.Perm (Fin m),
            (Finset.univ.filter fun p : Fin m → Fin s => badPay σ p).card : ℕ) : ℝ) := by
        exact_mod_cast hnat_sum
      have hsm_nonneg : (0 : ℝ) ≤ (s : ℝ) ^ m := by positivity
      have hmul := mul_le_mul_of_nonneg_right hbadTag_R hsm_nonneg
      nlinarith
    -- Lower bound on total score summed over all `(σ, p)` and `idx`.
    let Total : ℝ := ∑ σ : Equiv.Perm (Fin m), ∑ p : Fin m → Fin s, ∑ idx : Fin T.size,
      (((if (npOracleDTreeEval (T.tree idx) (z2Pair0 N hℓ σ p)).isSome then (1 : ℕ) else 0) +
        (if (npOracleDTreeEval (T.tree idx) (z2Pair1 N hℓ σ p)).isSome then 1 else 0) : ℕ) : ℝ)
    have hTotal_lb :
        (1 + 2 * δ) * (T.size : ℝ) *
          ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ((s : ℝ) ^ m)) ≤ Total := by
      have hpt : ∀ (σ : Equiv.Perm (Fin m)) (p : Fin m → Fin s),
          (1 + 2 * δ) * (T.size : ℝ) ≤
            ∑ idx : Fin T.size,
              (((if (npOracleDTreeEval (T.tree idx) (z2Pair0 N hℓ σ p)).isSome
                  then (1 : ℕ) else 0) +
                (if (npOracleDTreeEval (T.tree idx) (z2Pair1 N hℓ σ p)).isSome
                  then 1 else 0) : ℕ) : ℝ) := by
        intro σ p
        obtain ⟨h0, h1⟩ := z2Pair_isType hℓ σ p
        have hc0 := (hT (z2Pair0 N hℓ σ p) ((mem_zpp2Fn_dom_iff hℓ _).mpr (Or.inl h0))).2
        have hc1 := (hT (z2Pair1 N hℓ σ p) ((mem_zpp2Fn_dom_iff hℓ _).mpr (Or.inr h1))).2
        have hsum_eq :
            (∑ idx : Fin T.size,
              (((if (npOracleDTreeEval (T.tree idx) (z2Pair0 N hℓ σ p)).isSome
                  then (1 : ℕ) else 0) +
                (if (npOracleDTreeEval (T.tree idx) (z2Pair1 N hℓ σ p)).isSome
                  then 1 else 0) : ℕ) : ℝ)) =
            ((Finset.univ.filter fun idx : Fin T.size =>
              (npOracleDTreeEval (T.tree idx) (z2Pair0 N hℓ σ p)).isSome = true).card : ℝ) +
            ((Finset.univ.filter fun idx : Fin T.size =>
              (npOracleDTreeEval (T.tree idx) (z2Pair1 N hℓ σ p)).isSome = true).card : ℝ) := by
          simp only [Nat.cast_add, Finset.sum_add_distrib, Finset.card_filter]
          push_cast; rfl
        rw [hsum_eq]; linarith
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin m)))) fun σ _ =>
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m → Fin s))) fun p _ => hpt σ p
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow] at hsum
      dsimp only [Total]; linarith
    have hTotal_ub :
        Total ≤ (1 + 4 * (T.cost : ℝ) * (r : ℝ) / (m : ℝ) + (T.cost : ℝ) / (s : ℝ)) *
          (T.size : ℝ) * ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ((s : ℝ) ^ m)) := by
      have hcomm : Total = ∑ idx : Fin T.size, ∑ σ : Equiv.Perm (Fin m), ∑ p : Fin m → Fin s,
          (((if (npOracleDTreeEval (T.tree idx) (z2Pair0 N hℓ σ p)).isSome then (1 : ℕ) else 0) +
            (if (npOracleDTreeEval (T.tree idx) (z2Pair1 N hℓ σ p)).isSome
              then 1 else 0) : ℕ) : ℝ) := by
        dsimp only [Total]
        calc ∑ σ, ∑ p, ∑ idx, _
            = ∑ σ, ∑ idx, ∑ p, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ idx, ∑ σ, ∑ p, _ := Finset.sum_comm
      rw [hcomm]
      have hsum := Finset.sum_le_sum fun idx (_ : idx ∈ Finset.univ) => hper_tree idx
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      linarith
    have hden_pos : (0 : ℝ) <
        (T.size : ℝ) * ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ((s : ℝ) ^ m)) := by
      have h1 : (0 : ℝ) < (T.size : ℝ) := Nat.cast_pos.mpr T.size_pos
      have h2 : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin m)) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have h3 : (0 : ℝ) < (s : ℝ) ^ m := by positivity
      positivity
    have hineq : 2 * δ ≤ 4 * (T.cost : ℝ) * (r : ℝ) / (m : ℝ) + (T.cost : ℝ) / (s : ℝ) := by
      nlinarith
    have h4rrR : 4 * (r : ℝ) * (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast h4rr
    have hrsR : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast hrs
    have hr_posR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hs_posR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
    have hterm1 : 4 * (T.cost : ℝ) * (r : ℝ) / (m : ℝ) ≤ (T.cost : ℝ) / (r : ℝ) := by
      rw [div_le_div_iff₀ hm_posR hr_posR]
      have : 0 ≤ (T.cost : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hterm2 : (T.cost : ℝ) / (s : ℝ) ≤ (T.cost : ℝ) / (r : ℝ) := by
      rw [div_le_div_iff₀ hs_posR hr_posR]
      have : 0 ≤ (T.cost : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hmul : 2 * δ * (r : ℝ) ≤ 2 * (T.cost : ℝ) := by
      have hsum2 : 2 * δ ≤ 2 * ((T.cost : ℝ) / (r : ℝ)) := by linarith
      have h1 := mul_le_mul_of_nonneg_right hsum2 (le_of_lt hr_posR)
      have h2 : 2 * ((T.cost : ℝ) / (r : ℝ)) * (r : ℝ) = 2 * (T.cost : ℝ) := by
        rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hr_posR)]
      linarith
    have hr_eq : (r : ℝ) = (2 : ℝ) ^ (ℓ / 4 - 1) := by
      rw [show r = z2R ℓ from rfl, z2R_eq_pow]; push_cast; rfl
    rw [← hr_eq]; linarith

/-- **Theorem 2(iii) (`k = 2`, Decision-Tree Separation)**: `zpp2Fn N` has
`ZPP_{1/2}^{NP[1]dt}` cost at most `2`, while every `ZPP_{1/2 + δ}^{NP[1]dt}` tree requires
cost at least `δ * 2 ^ (Nat.log 2 N / 4 - 1)`. -/
theorem theorem2_iii_k2_dt :
    ∀ (N : ℕ), 8 ≤ Nat.log 2 N →
      (∃ T : RandNPOracleDTree (Fin N) 1 (Option Bool),
        T.cost ≤ 2 ∧ T.ComputesZPP (1 / 2) (zpp2Fn N)) ∧
      (∀ (δ : ℝ), 0 < δ → ∀ T : RandNPOracleDTree (Fin N) 1 (Option Bool),
        T.ComputesZPP (1 / 2 + δ) (zpp2Fn N) →
          δ * (2 : ℝ) ^ (Nat.log 2 N / 4 - 1) ≤ (T.cost : ℝ)) :=
  fun N hℓ => ⟨zpp2_ub N, fun _ hδ T hT => zpp2_lb hℓ hδ T hT⟩

/-! ### Relativized `ZPP_{1/2}^{NP[1], A}` Upper Bound and Separation (`k = 2`) -/

private theorem lsbToNat_append (a b : List Bool) :
    lsbToNat (a ++ b) = lsbToNat a + 2 ^ a.length * lsbToNat b := by
  induction a with
  | nil => simp [lsbToNat_nil]
  | cons hd tl ih =>
    simp only [List.cons_append, lsbToNat_cons, ih, List.length_cons, pow_succ]
    ring

private theorem z2_tag_word_eq {ℓ : ℕ} (hℓ : 8 ≤ ℓ) (s : BitString (z2B ℓ)) :
    natToBits ℓ (z2TagIdx (2 ^ ℓ) (by rw [Nat.log_pow (by decide)]; exact hℓ)
      ⟨lsbToNat (List.ofFn s), by
        have := lsbToNat_lt (List.ofFn s)
        rw [List.length_ofFn] at this
        simpa [Nat.log_pow (by decide : 1 < 2) ℓ, z2M_eq_pow] using this⟩).val =
      false :: List.ofFn s ++ List.replicate (z2A ℓ) false := by
  have ⟨hsum, _, _, _, _, _, _⟩ := z2_param_facts hℓ
  have hlog : Nat.log 2 (2 ^ ℓ) = ℓ := Nat.log_pow (by decide) ℓ
  let i : Fin (z2M ℓ) := ⟨lsbToNat (List.ofFn s), by
    have := lsbToNat_lt (List.ofFn s); rwa [List.length_ofFn] at this⟩
  have hval : (z2TagIdx (2 ^ ℓ) (by rw [hlog]; exact hℓ)
      (Fin.cast (by rw [hlog]) i)).val = 2 * lsbToNat (List.ofFn s) := by
    simp [z2TagIdx_val, i]
  have hcast : (⟨lsbToNat (List.ofFn s), by
      have := lsbToNat_lt (List.ofFn s)
      rw [List.length_ofFn] at this
      simpa [hlog, z2M_eq_pow] using this⟩ :
      Fin (z2M (Nat.log 2 (2 ^ ℓ)))) = Fin.cast (by rw [hlog]) i := by
    apply Fin.ext; simp [i]
  rw [hcast, hval]
  have hrep0 : ∀ n : ℕ, lsbToNat (List.replicate n false) = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, lsbToNat_cons, ih]
  have hlen : (false :: List.ofFn s ++ List.replicate (z2A ℓ) false).length = ℓ := by
    simp only [List.length_cons, List.length_append, List.length_ofFn, List.length_replicate]
    omega
  have hlsb : lsbToNat (false :: List.ofFn s ++ List.replicate (z2A ℓ) false) =
      2 * lsbToNat (List.ofFn s) := by
    change lsbToNat (false :: (List.ofFn s ++ List.replicate (z2A ℓ) false)) = _
    rw [lsbToNat_cons, lsbToNat_append, hrep0]
    simp
  have hnb := natToBits_lsbToNat (false :: List.ofFn s ++ List.replicate (z2A ℓ) false)
  rw [hlen, hlsb] at hnb
  exact hnb

private theorem z2_prefixCountGe_iff (A : Set (List Bool)) {ℓ : ℕ} (hℓ : 8 ≤ ℓ)
    (s : BitString (z2B ℓ)) :
    prefixCountGe A ℓ (true :: List.ofFn s) 1 ↔
      1 ≤ z2PayWt (2 ^ ℓ) (by rw [Nat.log_pow (by decide)]; exact hℓ) (sliceOfOracle A ℓ)
        ⟨lsbToNat (List.ofFn s), by
          have := lsbToNat_lt (List.ofFn s)
          rw [List.length_ofFn] at this
          simpa [Nat.log_pow (by decide : 1 < 2) ℓ, z2M_eq_pow] using this⟩ := by
  classical
  have hlog : Nat.log 2 (2 ^ ℓ) = ℓ := Nat.log_pow (by decide) ℓ
  have hℓ' : 8 ≤ Nat.log 2 (2 ^ ℓ) := by rw [hlog]; exact hℓ
  have ⟨hsum, hprod, _, _, _, _, _⟩ := z2_param_facts hℓ
  let i : Fin (z2M (Nat.log 2 (2 ^ ℓ))) := ⟨lsbToNat (List.ofFn s), by
    have := lsbToNat_lt (List.ofFn s)
    rw [List.length_ofFn] at this
    simpa [hlog, z2M_eq_pow] using this⟩
  rw [prefixCountGe_iff, z2PayWt_eq_card]
  suffices hcard :
      (Finset.univ.filter fun j : Fin (2 ^ ℓ) =>
        (true :: List.ofFn s) <+: natToBits ℓ j.val ∧ natToBits ℓ j.val ∈ A).card =
      (Finset.univ.filter fun k : Fin (z2S (Nat.log 2 (2 ^ ℓ))) =>
        sliceOfOracle A ℓ (z2PayIdx (2 ^ ℓ) hℓ' i k) = true).card by
    rw [hcard]
  have hm_eq : z2M (Nat.log 2 (2 ^ ℓ)) = z2M ℓ := by rw [hlog]
  have hs_eq : z2S (Nat.log 2 (2 ^ ℓ)) = z2S ℓ := by rw [hlog]
  have hnat_pay : ∀ k : Fin (z2S (Nat.log 2 (2 ^ ℓ))),
      natToBits ℓ (z2PayIdx (2 ^ ℓ) hℓ' i k).val =
        true :: List.ofFn s ++ natToBits (z2A ℓ) k.val := by
    intro k
    have hklt : k.val < 2 ^ z2A ℓ := lt_of_lt_of_eq k.isLt hs_eq
    have hlen : (true :: List.ofFn s ++ natToBits (z2A ℓ) k.val).length = ℓ := by
      simp only [List.length_cons, List.length_append, List.length_ofFn, length_natToBits]
      omega
    have hlsb : lsbToNat (true :: List.ofFn s ++ natToBits (z2A ℓ) k.val) =
        (z2PayIdx (2 ^ ℓ) hℓ' i k).val := by
      change lsbToNat (true :: (List.ofFn s ++ natToBits (z2A ℓ) k.val)) = _
      rw [lsbToNat_cons, lsbToNat_append, List.length_ofFn, lsbToNat_natToBits hklt, z2PayIdx_val]
      simp only [i, z2M_eq_pow, hlog, ↓reduceIte]
    have hnb := natToBits_lsbToNat (true :: List.ofFn s ++ natToBits (z2A ℓ) k.val)
    rw [hlen, hlsb] at hnb
    exact hnb
  have h2ms : 2 * (z2M ℓ * z2S ℓ) = 2 ^ ℓ := by rw [← mul_assoc]; exact hprod
  refine Finset.card_bij
    (fun j _ => ⟨(j.val / 2) / z2M (Nat.log 2 (2 ^ ℓ)), by
      rw [hm_eq, hs_eq]
      have hlt : j.val / 2 < z2M ℓ * z2S ℓ := by have := j.isLt; omega
      exact Nat.div_lt_of_lt_mul hlt⟩)
    (fun j hj => ?_) (fun j₁ hj₁ j₂ hj₂ h => ?_) (fun k hk => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    obtain ⟨hpref, hA⟩ := hj
    have hnat_j : natToBits ℓ j.val =
        (true :: List.ofFn s) ++ (natToBits ℓ j.val).drop (1 + z2B ℓ) := by
      obtain ⟨rest, hrest⟩ := hpref
      have hlen_p : (true :: List.ofFn s).length = 1 + z2B ℓ := by simp; omega
      rw [← hrest, List.drop_left' hlen_p]
    have hlen_drop : ((natToBits ℓ j.val).drop (1 + z2B ℓ)).length = z2A ℓ := by
      rw [List.length_drop, length_natToBits]; omega
    have hj_val : j.val =
        1 + 2 * (lsbToNat (List.ofFn s) +
          z2M ℓ * lsbToNat ((natToBits ℓ j.val).drop (1 + z2B ℓ))) := by
      have h1 := lsbToNat_natToBits j.isLt
      rw [hnat_j] at h1
      change lsbToNat (true :: (List.ofFn s ++ (natToBits ℓ j.val).drop (1 + z2B ℓ))) = j.val
        at h1
      rw [lsbToNat_cons, lsbToNat_append, List.length_ofFn] at h1
      simp only [↓reduceIte] at h1
      change j.val = 1 + 2 * (lsbToNat (List.ofFn s) +
        2 ^ z2B ℓ * lsbToNat ((natToBits ℓ j.val).drop (1 + z2B ℓ)))
      omega
    have hdiv_eq : (j.val / 2) / z2M (Nat.log 2 (2 ^ ℓ)) =
        lsbToNat ((natToBits ℓ j.val).drop (1 + z2B ℓ)) := by
      rw [hm_eq]; conv_lhs => rw [hj_val]
      have h2 : (1 + 2 * (lsbToNat (List.ofFn s) +
          z2M ℓ * lsbToNat ((natToBits ℓ j.val).drop (1 + z2B ℓ)))) / 2 =
          lsbToNat (List.ofFn s) + z2M ℓ * lsbToNat ((natToBits ℓ j.val).drop (1 + z2B ℓ)) := by
        omega
      rw [h2, Nat.add_mul_div_left _ _ (show 0 < z2M ℓ from Nat.two_pow_pos _),
        Nat.div_eq_of_lt (by have := lsbToNat_lt (List.ofFn s); rwa [List.length_ofFn] at this),
        zero_add]
    have hidx_eq : z2PayIdx (2 ^ ℓ) hℓ' i
        ⟨(j.val / 2) / z2M (Nat.log 2 (2 ^ ℓ)), by
          rw [hm_eq, hs_eq]
          have hlt : j.val / 2 < z2M ℓ * z2S ℓ := by have := j.isLt; omega
          exact Nat.div_lt_of_lt_mul hlt⟩ = j := by
      apply Fin.ext; rw [z2PayIdx_val]; dsimp only [i]
      rw [hdiv_eq, hm_eq, ← hj_val]
    rw [hidx_eq, sliceOfOracle_eq_true_iff]; exact hA
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    have hj_mod : ∀ j : Fin (2 ^ ℓ), (true :: List.ofFn s) <+: natToBits ℓ j.val →
        j.val % 2 = 1 ∧ (j.val / 2) % z2M (Nat.log 2 (2 ^ ℓ)) = lsbToNat (List.ofFn s) := by
      intro j hpref
      obtain ⟨rest, hrest⟩ := hpref
      have h1 := lsbToNat_natToBits j.isLt
      rw [← hrest] at h1
      change lsbToNat (true :: (List.ofFn s ++ rest)) = j.val at h1
      rw [lsbToNat_cons, lsbToNat_append, List.length_ofFn] at h1
      simp only [↓reduceIte] at h1
      refine ⟨by omega, ?_⟩
      rw [hm_eq]
      have h2 : j.val / 2 = lsbToNat (List.ofFn s) + z2M ℓ * lsbToNat rest := by
        change j.val / 2 = lsbToNat (List.ofFn s) + 2 ^ z2B ℓ * lsbToNat rest; omega
      rw [h2, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by have := lsbToNat_lt (List.ofFn s); rwa [List.length_ofFn] at this)]
    have ⟨hm1, hr1⟩ := hj_mod j₁ hj₁.1
    have ⟨hm2, hr2⟩ := hj_mod j₂ hj₂.1
    have hq := congrArg Fin.val h; dsimp only at hq
    have hdm1 := Nat.mod_add_div (j₁.val / 2) (z2M (Nat.log 2 (2 ^ ℓ)))
    have hdm2 := Nat.mod_add_div (j₂.val / 2) (z2M (Nat.log 2 (2 ^ ℓ)))
    rw [hq, hr1] at hdm1; rw [hr2] at hdm2
    exact Fin.ext (by omega)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, sliceOfOracle_eq_true_iff] at hk
    refine ⟨z2PayIdx (2 ^ ℓ) hℓ' i k, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨natToBits (z2A ℓ) k.val, (hnat_pay k).symm⟩, hk⟩
    · apply Fin.ext; dsimp only; rw [z2PayIdx_val]; dsimp only [i]
      have hdiv2 : (1 + 2 * (lsbToNat (List.ofFn s) + z2M (Nat.log 2 (2 ^ ℓ)) * k.val)) / 2 =
          lsbToNat (List.ofFn s) + z2M (Nat.log 2 (2 ^ ℓ)) * k.val := by omega
      rw [hdiv2, Nat.add_mul_div_left _ _ (by rw [hm_eq]; exact Nat.two_pow_pos _),
        Nat.div_eq_of_lt i.isLt, zero_add]

/-- Relativized `ZPP_{1/2}^{NP[1], A}` upper bound for `unarySliceLang A zpp2Fn`. -/
theorem unarySliceLang_zpp2_mem_ZPPNP (A : Set (List Bool))
    (hA : ∀ ℓ : ℕ, sliceOfOracle A ℓ ∈ (zpp2Fn (2 ^ ℓ)).dom) :
    unarySliceLang A zpp2Fn ∈ ZPPNPWithOracle A 1 (fun _ => 1 / 2) := by
  classical
  rw [mem_ZPPNPWithOracle_iff]
  let r : Polynomial ℕ := Polynomial.X
  let L' : Set (List Bool) := prefixWeightNP A 1
  have hL' : L' ∈ NPWithOracle A encBits := prefixWeightNP_mem_NPWithOracle A 1
  let iBits (p : List Bool × List Bool) : List Bool := List.take (p.1.length / 2) p.2
  let wTag (p : List Bool × List Bool) : List Bool :=
    false :: iBits p ++ List.replicate (p.1.length - 1 - p.1.length / 2) false
  let post (inp : (List Bool × List Bool) × Bool) : QueryPlan 1 (Option Bool) :=
    let x := inp.1.1
    let tBit := inp.2
    if x != List.replicate x.length true then (fun _ => [], fun _ => some false)
    else if x.length - 7 == 0 then (fun _ => [], fun _ => some false)
    else
      let c : PrefixClause := ((true :: iBits inp.1, 1), ([], 0))
      (fun _ => encPrefixWeightQuery (x, c, c),
       fun ans => if ans 0 then none else some (!tBit))
  let M : List Bool × List Bool → QueryPlan 1 (Option Bool) := fun p =>
    post (p, decide (wTag p ∈ A))
  have hM : ComputableInPolyTimeWithOracle A M
      (encPair encBits encBits) (encQueryPlan 1 (encOption encBool)) := by
    have hp1 : ComputableInPolyTime Prod.fst (encPair encBits encBits) encBits :=
      ComputableInPolyTime.fst _ _
    have hp2 : ComputableInPolyTime Prod.snd (encPair encBits encBits) encBits :=
      ComputableInPolyTime.snd _ _
    have hxlen : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length)
        (encPair encBits encBits) encUnary := ComputableInPolyTime.length_bits.comp hp1
    have hb : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length / 2)
        (encPair encBits encBits) encUnary :=
      (ComputableInPolyTime.unary_div_const 2).comp hxlen
    have ha : ComputableInPolyTime
        (fun p : List Bool × List Bool => p.1.length - 1 - p.1.length / 2)
        (encPair encBits encBits) encUnary :=
      ComputableInPolyTime.unary_sub'
        (ComputableInPolyTime.unary_sub' hxlen (ComputableInPolyTime.const 1)) hb
    have hiB : ComputableInPolyTime iBits (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput hp2 hb
    have hwTag : ComputableInPolyTime wTag (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [false]) hiB)
        ((ComputableInPolyTime.bitsReplicate false).comp ha)
    have hbit : ComputableInPolyTimeWithOracle A
        (fun p : List Bool × List Bool => decide (wTag p ∈ A))
        (encPair encBits encBits) encBool :=
      (computableInPolyTimeWithOracle_mem A).preprocess hwTag
    let encIn := encPair (encPair encBits encBits) encBool
    have hpost : ComputableInPolyTime post encIn (encQueryPlan 1 (encOption encBool)) := by
      have hfst : ComputableInPolyTime (fun inp : (List Bool × List Bool) × Bool => inp.1)
          encIn (encPair encBits encBits) := ComputableInPolyTime.fst _ _
      have hsnd : ComputableInPolyTime (fun inp : (List Bool × List Bool) × Bool => inp.2)
          encIn encBool := ComputableInPolyTime.snd _ _
      have hx : ComputableInPolyTime (fun inp : (List Bool × List Bool) × Bool => inp.1.1)
          encIn encBits := hp1.comp hfst
      have hxl : ComputableInPolyTime
          (fun inp : (List Bool × List Bool) × Bool => inp.1.1.length)
          encIn encUnary := hxlen.comp hfst
      have hiBin : ComputableInPolyTime
          (fun inp : (List Bool × List Bool) × Bool => iBits inp.1)
          encIn encBits := hiB.comp hfst
      have hne_rep : ComputableInPolyTime
          (fun inp : (List Bool × List Bool) × Bool =>
            inp.1.1 != List.replicate inp.1.1.length true) encIn encBool :=
        ComputableInPolyTime.bne hx ((ComputableInPolyTime.bitsReplicate true).comp hxl)
      have hlt8 : ComputableInPolyTime
          (fun inp : (List Bool × List Bool) × Bool => inp.1.1.length - 7 == 0)
          encIn encBool :=
        ComputableInPolyTime.unary_beq
          (ComputableInPolyTime.unary_sub' hxl (ComputableInPolyTime.const 7))
          (ComputableInPolyTime.const 0)
      have hclause : ComputableInPolyTime
          (fun inp : (List Bool × List Bool) × Bool =>
            (((true :: iBits inp.1, (1 : ℕ)), (([] : List Bool), (0 : ℕ))) : PrefixClause))
          encIn encPrefixClause :=
        ((ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true]) hiBin).prod
          (ComputableInPolyTime.const 1)).prod
          ((ComputableInPolyTime.const ([] : List Bool)).prod (ComputableInPolyTime.const 0))
      have hq : ComputableInPolyTime
          (fun inp : (List Bool × List Bool) × Bool =>
            let c : PrefixClause := ((true :: iBits inp.1, 1), ([], 0))
            encPrefixWeightQuery (inp.1.1, c, c)) encIn encBits :=
        ComputableInPolyTime.encoding_comp (hx.prod (hclause.prod hclause))
      have hmain : ComputableInPolyTime
          (fun inp : (List Bool × List Bool) × Bool =>
            let c : PrefixClause := ((true :: iBits inp.1, 1), ([], 0))
            ((fun _ : Fin 1 => encPrefixWeightQuery (inp.1.1, c, c),
              fun ans : Fin 1 → Bool => if ans 0 then none else some (!inp.2)) :
              QueryPlan 1 (Option Bool))) encIn (encQueryPlan 1 (encOption encBool)) := by
        refine (ComputableInPolyTime.pi fun _ => hq).prod ?_
        have heq : (fun inp : (List Bool × List Bool) × Bool =>
            if inp.2 then (fun ans : Fin 1 → Bool => if ans 0 then none else some false)
            else (fun ans : Fin 1 → Bool => if ans 0 then none else some true)) =
            (fun inp : (List Bool × List Bool) × Bool =>
              fun ans : Fin 1 → Bool => if ans 0 then none else some (!inp.2)) := by
          funext inp ans; cases inp.2 <;> rfl
        exact heq ▸ ComputableInPolyTime.ite' hsnd
          (ComputableInPolyTime.const (fun ans : Fin 1 → Bool =>
            if ans 0 then none else some false))
          (ComputableInPolyTime.const (fun ans : Fin 1 → Bool =>
            if ans 0 then none else some true))
      exact ComputableInPolyTime.ite' hne_rep
        (ComputableInPolyTime.const (fun _ => [], fun _ => some false))
        (ComputableInPolyTime.ite' hlt8
          (ComputableInPolyTime.const (fun _ => [], fun _ => some false)) hmain)
    exact (hpost.computableInPolyTimeWithOracle A).comp_with hbit
  refine ⟨r, M, L', hM, hL', fun x => ?_⟩
  by_cases hrep : x = List.replicate x.length true
  · by_cases h8 : 8 ≤ x.length
    · set ℓ := x.length
      have hx_eq : x = List.replicate ℓ true := hrep
      have hlog : Nat.log 2 (2 ^ ℓ) = ℓ := Nat.log_pow (by decide) ℓ
      have hℓ' : 8 ≤ Nat.log 2 (2 ^ ℓ) := by rw [hlog]; exact h8
      let α := sliceOfOracle A ℓ
      have hdom : α ∈ (zpp2Fn (2 ^ ℓ)).dom := hA ℓ
      rw [mem_zpp2Fn_dom_iff hℓ'] at hdom
      obtain ⟨b, hb⟩ : ∃ b : Bool, z2IsType (2 ^ ℓ) hℓ' b α := by
        rcases hdom with h0 | h1 <;> [exact ⟨false, h0⟩; exact ⟨true, h1⟩]
      have hval : (zpp2Fn (2 ^ ℓ)).val α = b := zpp2Fn_val_eq_of_isType hℓ' hb
      have hmemL : x ∈ unarySliceLang A zpp2Fn ↔ b = true := by
        conv_lhs => rw [hx_eq]
        rw [replicate_mem_unarySliceLang_iff, hval]
      have hne_rep : (x != List.replicate x.length true) = false := bne_eq_false_iff_eq.mpr hx_eq
      have hlt8 : (x.length - 7 == 0) = false := beq_false_of_ne (by omega)
      have hr_eq : r.eval ℓ = ℓ := by simp [r]
      have hsplit_eq : z2B ℓ + (ℓ - z2B ℓ) = ℓ := by rw [z2B_eq]; omega
      let split : BitString (r.eval ℓ) ≃ BitString (z2B ℓ) × BitString (ℓ - z2B ℓ) :=
        { toFun := fun s =>
            (fun j => s ⟨j.val, by rw [hr_eq]; have := j.isLt; omega⟩,
             fun j => s ⟨z2B ℓ + j.val, by rw [hr_eq]; have := j.isLt; omega⟩)
          invFun := fun ⟨s₁, s₂⟩ j =>
            if hj : j.val < z2B ℓ then s₁ ⟨j.val, hj⟩
            else s₂ ⟨j.val - z2B ℓ, by have hjl : j.val < ℓ := lt_of_lt_of_eq j.isLt hr_eq; omega⟩
          left_inv := fun s => by
            funext j; dsimp only; split_ifs with hj
            · rfl
            · congr 1; apply Fin.ext; dsimp only; omega
          right_inv := fun ⟨s₁, s₂⟩ => by
            refine Prod.ext (by funext j; simp [j.isLt]) (by
              funext j; dsimp only
              have hnot : ¬ (z2B ℓ + j.val < z2B ℓ) := by omega
              simp [hnot]) }
      have hiBits_eq : ∀ s : BitString (r.eval ℓ),
          iBits (x, List.ofFn s) = List.ofFn (split s).1 := by
        intro s
        refine List.ext_getElem ?_ fun k hk _ => by dsimp only [iBits, split]; simp
        simp only [iBits, List.length_take, List.length_ofFn, ℓ, hr_eq, z2B_eq]; omega
      let idxOf (s₁ : BitString (z2B ℓ)) : Fin (z2M (Nat.log 2 (2 ^ ℓ))) :=
        ⟨lsbToNat (List.ofFn s₁), by
          have := lsbToNat_lt (List.ofFn s₁)
          rw [List.length_ofFn] at this
          simpa [hlog, z2M_eq_pow] using this⟩
      have hev_s : ∀ s : BitString (r.eval ℓ),
          evalQueryPlan L' (M (x, List.ofFn s)) =
            if 1 ≤ z2PayWt (2 ^ ℓ) hℓ' α (idxOf (split s).1) then none
            else some (!(z2Tag (2 ^ ℓ) hℓ' α (idxOf (split s).1))) := by
        intro s
        have htag_iff : wTag (x, List.ofFn s) ∈ A ↔
            z2Tag (2 ^ ℓ) hℓ' α (idxOf (split s).1) = true := by
          have hw : wTag (x, List.ofFn s) =
              natToBits ℓ (z2TagIdx (2 ^ ℓ) hℓ' (idxOf (split s).1)).val := by
            dsimp only [wTag]
            rw [hiBits_eq s]
            exact (z2_tag_word_eq h8 (split s).1).symm
          rw [hw, ← sliceOfOracle_eq_true_iff A ℓ]; rfl
        have hq_iff :
            encPrefixWeightQuery (x, ((true :: List.ofFn (split s).1, 1), ([], 0)),
              ((true :: List.ofFn (split s).1, 1), ([], 0))) ∈ L' ↔
              1 ≤ z2PayWt (2 ^ ℓ) hℓ' α (idxOf (split s).1) := by
          rw [encPrefixWeightQuery_mem_prefixWeightNP_iff, prefixWeightHolds_iff, or_self,
            prefixClauseHolds_iff]
          change (1 ≤ 1 ∧ 0 ≤ 1 ∧ prefixCountGe A ℓ (true :: List.ofFn (split s).1) 1 ∧
            prefixCountGe A ℓ [] 0) ↔ _
          rw [z2_prefixCountGe_iff A h8 (split s).1]
          exact ⟨fun h => h.2.2.1, fun h => ⟨le_rfl, Nat.zero_le 1, h, prefixCountGe_zero A ℓ []⟩⟩
        simp only [M, post, hne_rep, hlt8, Bool.false_eq_true, ↓reduceIte, hiBits_eq s,
          evalQueryPlan_eq L']
        have hdec_q : decide (encPrefixWeightQuery (x,
            ((true :: List.ofFn (split s).1, 1), ([], 0)),
            ((true :: List.ofFn (split s).1, 1), ([], 0))) ∈ L') =
            decide (1 ≤ z2PayWt (2 ^ ℓ) hℓ' α (idxOf (split s).1)) :=
          Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, decide_eq_true_eq, hq_iff])
        have hdec_t : decide (wTag (x, List.ofFn s) ∈ A) =
            z2Tag (2 ^ ℓ) hℓ' α (idxOf (split s).1) :=
          Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, htag_iff])
        simp only [hdec_q, hdec_t, decide_eq_true_eq]
      constructor
      · intro s out hout
        rw [hev_s s] at hout
        by_cases h1 : 1 ≤ z2PayWt (2 ^ ℓ) hℓ' α (idxOf (split s).1)
        · simp [h1] at hout
        · simp only [h1, ↓reduceIte, Option.some.injEq] at hout
          subst hout
          have hwt0 : z2PayWt (2 ^ ℓ) hℓ' α (idxOf (split s).1) = 0 := by omega
          have htag_ne : z2Tag (2 ^ ℓ) hℓ' α (idxOf (split s).1) ≠ b := by
            intro htb; have := hb.2.2.2 _ htb; omega
          rw [hmemL]
          cases b <;> cases ht : z2Tag (2 ^ ℓ) hℓ' α (idxOf (split s).1) <;> simp_all
      · have hacc : acceptCount (fun p => (evalQueryPlan L' (M p)).isSome) x (r.eval ℓ) =
            2 ^ (ℓ - z2B ℓ) * (z2M (Nat.log 2 (2 ^ ℓ)) / 2) := by
          rw [acceptCount]
          have hbij :
              (Finset.univ.filter fun s : BitString (r.eval ℓ) =>
                (evalQueryPlan L' (M (x, List.ofFn s))).isSome = true).card =
              ((Finset.univ.filter fun i : Fin (z2M (Nat.log 2 (2 ^ ℓ))) =>
                z2Tag (2 ^ ℓ) hℓ' α i = !b ∧ z2PayWt (2 ^ ℓ) hℓ' α i = 0) ×ˢ
                (Finset.univ : Finset (BitString (ℓ - z2B ℓ)))).card := by
            refine Finset.card_bij (fun s _ => (idxOf (split s).1, (split s).2))
              (fun s hs => ?_) (fun s₁ _ s₂ _ h => ?_) (fun ⟨i, s₂⟩ hi => ?_)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hev_s s,
                Finset.mem_product, and_true] at hs ⊢
              by_cases h1 : 1 ≤ z2PayWt (2 ^ ℓ) hℓ' α (idxOf (split s).1)
              · simp [h1] at hs
              · have hwt0 : z2PayWt (2 ^ ℓ) hℓ' α (idxOf (split s).1) = 0 := by omega
                have htag : z2Tag (2 ^ ℓ) hℓ' α (idxOf (split s).1) = !b := by
                  cases b <;> cases ht : z2Tag (2 ^ ℓ) hℓ' α (idxOf (split s).1)
                  · exfalso; have := hb.2.2.2 _ ht; omega
                  · rfl
                  · rfl
                  · exfalso; have := hb.2.2.2 _ ht; omega
                exact ⟨htag, hwt0⟩
            · simp only [Prod.mk.injEq] at h
              have hval1 : lsbToNat (List.ofFn (split s₁).1) =
                  lsbToNat (List.ofFn (split s₂).1) := congrArg Fin.val h.1
              have hs1 : (split s₁).1 = (split s₂).1 := by
                have hlist : List.ofFn (split s₁).1 = List.ofFn (split s₂).1 := by
                  have h1 := natToBits_lsbToNat (List.ofFn (split s₁).1)
                  have h2 := natToBits_lsbToNat (List.ofFn (split s₂).1)
                  rw [List.length_ofFn] at h1 h2
                  rw [← h1, ← h2, hval1]
                exact List.ofFn_injective hlist
              exact split.injective (Prod.ext hs1 h.2)
            · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
                and_true] at hi
              let s₁ : BitString (z2B ℓ) := fun k =>
                (natToBits (z2B ℓ) i.val).getD k.val false
              have hof : List.ofFn s₁ = natToBits (z2B ℓ) i.val := by
                refine List.ext_getElem (by simp) fun k hk _ => ?_
                have hlt : k < (natToBits (z2B ℓ) i.val).length := by simpa using hk
                simp only [List.getElem_ofFn, s₁, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem hlt, Option.getD_some]
              have hidx_eq : idxOf s₁ = i := by
                apply Fin.ext; dsimp only [idxOf]
                rw [hof, lsbToNat_natToBits (by simpa [hlog, z2M_eq_pow] using i.isLt)]
              refine ⟨split.symm (s₁, s₂), ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hev_s,
                  Equiv.apply_symm_apply, hidx_eq, hi.2]
                simp
              · simp [hidx_eq]
          rw [hbij, Finset.card_product, hb.2.2.1, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, mul_comm]
        have ⟨_, _, _, _, _, heven, _⟩ := z2_param_facts h8
        have hpow_eq : 2 ^ ℓ = 2 ^ (ℓ - z2B ℓ) * (2 * (z2M (Nat.log 2 (2 ^ ℓ)) / 2)) := by
          rw [hlog, heven, z2M_eq_pow]
          rw [← pow_add, show ℓ - z2B ℓ + z2B ℓ = ℓ by omega]
        change (1 / 2 : ℝ) * (2 : ℝ) ^ (r.eval ℓ) ≤ _
        rw [hacc, hr_eq]
        have hpowR : (2 : ℝ) ^ ℓ =
            (2 : ℝ) ^ (ℓ - z2B ℓ) * (2 * ((z2M (Nat.log 2 (2 ^ ℓ)) / 2 : ℕ) : ℝ)) := by
          exact_mod_cast hpow_eq
        rw [hpowR, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        linarith
    · -- `x = List.replicate ℓ true` with `ℓ < 8`: `sliceOfOracle A ℓ = all-false`, `x ∉ L`.
      have hne_rep : (x != List.replicate x.length true) = false := bne_eq_false_iff_eq.mpr hrep
      have hlt8 : (x.length - 7 == 0) = true := beq_iff_eq.mpr (by omega)
      have hnotmem : x ∉ unarySliceLang A zpp2Fn := by
        rw [hrep, replicate_mem_unarySliceLang_iff]
        have hlog : ¬ (8 ≤ Nat.log 2 (2 ^ x.length)) := by
          rw [Nat.log_pow (by decide)]; exact h8
        rw [zpp2Fn_val_eq_false_of_lt hlog]; decide
      constructor
      · intro s b hb
        simp only [M, post, hne_rep, hlt8, Bool.false_eq_true, ↓reduceIte, evalQueryPlan_const,
          Option.some.injEq] at hb
        subst hb; simp [hnotmem]
      · have hall : acceptCount (fun p => (evalQueryPlan L' (M p)).isSome) x (r.eval x.length) =
            2 ^ (r.eval x.length) := by
          rw [acceptCount]
          have hfilt : (Finset.univ.filter fun s : BitString (r.eval x.length) =>
              (evalQueryPlan L' (M (x, List.ofFn s))).isSome = true) = Finset.univ := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, M, post, hne_rep,
              hlt8, Bool.false_eq_true, ↓reduceIte, evalQueryPlan_const, Option.isSome_some]
          rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        change (1 / 2 : ℝ) * (2 : ℝ) ^ (r.eval x.length) ≤ _
        rw [hall, Nat.cast_pow, Nat.cast_ofNat]
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (r.eval x.length) by positivity]
  · -- Non-unary `x`: `x ∉ unarySliceLang A zpp2Fn`, `M` outputs `some false`.
    have hne_rep : (x != List.replicate x.length true) = true := bne_iff_ne.mpr hrep
    have hnotmem : x ∉ unarySliceLang A zpp2Fn := by
      intro hm; exact hrep ((mem_unarySliceLang_iff A zpp2Fn x).mp hm).1
    constructor
    · intro s b hb
      simp only [M, post, hne_rep, ↓reduceIte, evalQueryPlan_const, Option.some.injEq] at hb
      subst hb; simp [hnotmem]
    · have hall : acceptCount (fun p => (evalQueryPlan L' (M p)).isSome) x (r.eval x.length) =
          2 ^ (r.eval x.length) := by
        rw [acceptCount]
        have hfilt : (Finset.univ.filter fun s : BitString (r.eval x.length) =>
            (evalQueryPlan L' (M (x, List.ofFn s))).isSome = true) = Finset.univ := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, M, post, hne_rep,
            ↓reduceIte, evalQueryPlan_const, Option.isSome_some]
        rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      change (1 / 2 : ℝ) * (2 : ℝ) ^ (r.eval x.length) ≤ _
      rw [hall, Nat.cast_pow, Nat.cast_ofNat]
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (r.eval x.length) by positivity]

/-- **Theorem 2(iii) (`k = 2`, Relativized Oracle Separation)** (Watson, ICALP 2019):
there exists an oracle `A` such that `ZPP_{1/2}^{NP[1], A} ⊈ ZPP_{>1/2}^{NP[1], A}`. -/
theorem theorem2_iii_k2_relativized :
    ∃ A : Set (List Bool),
      ¬ (ZPPNPWithOracle A 1 (fun _ => 1 / 2) ⊆ ZPPNPAboveWithOracle A 1 (1 / 2)) := by
  obtain ⟨A, hAdom, hnotAbove⟩ := exists_oracle_not_mem_ZPPNPAbove (q := 1) (ε := 1 / 2)
    zpp2Fn (fun ℓ => z2Default (2 ^ ℓ)) (fun ℓ => z2Default_mem_dom (2 ^ ℓ))
    fun P cAdv N₀ => by
      let P4 : Polynomial ℕ := P.comp (Polynomial.C 4 * Polynomial.X + Polynomial.C 4)
      obtain ⟨k, hk_ge, hk_gt⟩ := exists_large_two_pow_gt_poly P4 (8 ^ cAdv) cAdv (max N₀ 2)
      let ℓ : ℕ := 4 * (k + 1)
      have hk2 : 2 ≤ k := le_trans (le_max_right N₀ 2) hk_ge
      have hℓ8 : 8 ≤ ℓ := by omega
      have hℓN₀ : N₀ ≤ ℓ := by have := le_trans (le_max_left N₀ 2) hk_ge; omega
      have hlog : Nat.log 2 (2 ^ ℓ) = ℓ := Nat.log_pow (by decide) ℓ
      refine ⟨ℓ, hℓN₀, fun T hTcost hTcomp => ?_⟩
      have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hδpos : (0 : ℝ) < ((ℓ : ℝ) ^ cAdv)⁻¹ := by positivity
      have hlb := zpp2_lb (N := 2 ^ ℓ) (by rw [hlog]; exact hℓ8) hδpos T hTcomp
      rw [hlog, show ℓ / 4 - 1 = k by omega] at hlb
      have hpos : (0 : ℝ) < (ℓ : ℝ) ^ cAdv := by positivity
      have hmul := mul_le_mul_of_nonneg_right hlb (le_of_lt hpos)
      rw [mul_comm (((ℓ : ℝ) ^ cAdv)⁻¹), mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos),
        mul_one] at hmul
      have hle_nat : 2 ^ k ≤ T.cost * ℓ ^ cAdv := by exact_mod_cast hmul
      have hP4_eq : P4.eval k = P.eval ℓ := by
        simp only [P4, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, ℓ]; ring_nf
      have hℓc : ℓ ^ cAdv ≤ 8 ^ cAdv * (k ^ cAdv + 1) := by
        have h1 : ℓ ≤ 8 * k := by omega
        calc ℓ ^ cAdv ≤ (8 * k) ^ cAdv := Nat.pow_le_pow_left h1 cAdv
          _ = 8 ^ cAdv * k ^ cAdv := Nat.mul_pow 8 k cAdv
          _ ≤ 8 ^ cAdv * (k ^ cAdv + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      have hle_big : T.cost * ℓ ^ cAdv ≤ 8 ^ cAdv * (P4.eval k + 1) * (k ^ cAdv + 1) := by
        calc T.cost * ℓ ^ cAdv
            ≤ (P.eval ℓ + 1) * (8 ^ cAdv * (k ^ cAdv + 1)) :=
              Nat.mul_le_mul (hTcost.trans (Nat.le_succ _)) hℓc
          _ = 8 ^ cAdv * (P4.eval k + 1) * (k ^ cAdv + 1) := by rw [hP4_eq]; ring
      omega
  exact ⟨A, fun hsub => hnotAbove (hsub (unarySliceLang_zpp2_mem_ZPPNP A hAdom))⟩

end

end Papers.lipics_icalp_2019_96

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Hrubeš, Sivaramakrishnan Natarajan
   Ramamoorthy, Anup Rao, and Amir Yehudayoff, "Lower Bounds on Balancing Sets and Depth-2
   Threshold Circuits", lipics-icalp-2019-72, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.72.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Papers.lipics_icalp_2019_72.BalancingSets

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Depth-2 Threshold and Majority Circuit Lower Bounds

This module formalizes Sections 1.2, 6, and 7 of Hrubeš, Natarajan Ramamoorthy, Rao, and
Yehudayoff (ICALP 2019), using canonical `Cslib.BitString`, `Cslib.BooleanFunction`, and
`Cslib.majority` from `Cslib` / `CslibFrontier`:

- **Section 1.2 construction** (`exists_depth2MajorityCircuit_of_balancingFamily`): a balancing set
  family of size `k` on even `n` yields a depth-2 majority circuit computing `Cslib.majority n`
  with top fan-in `2 * k + 2`.
- **Theorem 9** (`theorem9_depth2_threshold_majority_prime`): for prime `p`, any depth-2 circuit
  with unweighted threshold bottom gates reading no constants computing `Cslib.majority (2 * p)`
  has either top fan-in at least `p` or a bottom gate with threshold `p`.
- **Corollary 10** (`corollary10_depth2_threshold_fanIn_prime`): for prime `p`, any depth-2
  circuit with unweighted threshold bottom gates computing `Cslib.majority (2 * p)` has fan-in at
  least `p`.
- **Corollary 11** (`corollary11_depth2_majority_prime`): for prime `p`, any depth-2 majority
  circuit computing `Cslib.majority (2 * p)` has either bottom fan-in greater than `2 * p - 2` or
  top fan-in at least `p`.
- **Theorem 20** (`theorem20_depth2_threshold_majority`): for arbitrary `n ≥ 4`, any depth-2
  circuit with unweighted threshold bottom gates computing `Cslib.majority n` has either top
  fan-in at least `μ(n / 2)` or a bottom gate with threshold at least `μ(n / 2)`.
- **Corollary 21** (`corollary21_depth2_threshold_fanIn_exact`,
  `corollary21_depth2_threshold_fanIn_asymptotic`): fan-in at least `μ(n / 2)` and hence at least
  `n / 2 - o(n)` for all depth-2 threshold circuits computing `Cslib.majority n`.
- **Theorem 12** (`theorem12_weighted_threshold_topFanIn`): for any odd prime `p` and
  `n = (3 * p - 1) / 2`, any depth-2 circuit with unweighted threshold bottom gates computing the
  `{1, 2}`-weighted threshold function `weightedThresholdFunc p` has top fan-in at least
  `(p - 1) / 2 = (n - 1) / 3`.
-/

public section

namespace Papers.lipics_icalp_2019_72

open MvPolynomial Finset Cslib

section CircuitModel

/-- An unweighted threshold gate on `n` Boolean inputs, possibly reading constant `0` and `1`
inputs: it reads the input variables indexed by `vars`, together with `constZeros` constant `0`s
and `constOnes` constant `1`s, and outputs `true` iff at least `threshold` of its inputs are
`true`. -/
structure ThresholdGate (n : ℕ) where
  /-- Input variables read by the gate. -/
  vars : Finset (Fin n)
  /-- Number of constant `0` inputs read by the gate. -/
  constZeros : ℕ := 0
  /-- Number of constant `1` inputs read by the gate. -/
  constOnes : ℕ := 0
  /-- Threshold cutoff `t`. -/
  threshold : ℕ

/-- Evaluation of an unweighted threshold gate on `x : BitString n`. -/
@[expose] def ThresholdGate.eval {n : ℕ} (g : ThresholdGate n) (x : BitString n) : Bool :=
  decide (g.threshold ≤ (g.vars.filter (fun j => x j = true)).card + g.constOnes)

/-- Fan-in of a threshold gate: number of input variables plus constant inputs read. -/
@[expose] def ThresholdGate.fanIn {n : ℕ} (g : ThresholdGate n) : ℕ :=
  g.vars.card + g.constZeros + g.constOnes

/-- A threshold gate reads no constants when `constZeros = 0` and `constOnes = 0`. -/
@[expose] def ThresholdGate.ReadsNoConstants {n : ℕ} (g : ThresholdGate n) : Prop :=
  g.constZeros = 0 ∧ g.constOnes = 0

/-- A threshold gate is a majority gate when its threshold is `⌈fanIn / 2⌉ = (fanIn + 1) / 2`. -/
@[expose] def ThresholdGate.IsMajority {n : ℕ} (g : ThresholdGate n) : Prop :=
  g.threshold = (g.fanIn + 1) / 2

/-- Absorbing constant inputs into the threshold cutoff produces an equivalent gate reading no
constants with threshold `g.threshold - g.constOnes ≤ g.threshold`. -/
@[expose] def ThresholdGate.absorbConstants {n : ℕ} (g : ThresholdGate n) : ThresholdGate n where
  vars := g.vars
  constZeros := 0
  constOnes := 0
  threshold := g.threshold - g.constOnes

lemma ThresholdGate.eval_absorbConstants {n : ℕ} (g : ThresholdGate n) (x : BitString n) :
    g.absorbConstants.eval x = g.eval x := by
  simp only [ThresholdGate.eval, ThresholdGate.absorbConstants, add_zero, decide_eq_decide]
  omega

/-- A depth-2 circuit with `k` unweighted threshold bottom gates and an arbitrary Boolean top gate
`top : BooleanFunction k`. -/
structure Depth2ThresholdCircuit (n k : ℕ) where
  /-- The top gate (an arbitrary Boolean function on `k` bits). -/
  top : BooleanFunction k
  /-- The `k` unweighted threshold bottom gates. -/
  bottom : Fin k → ThresholdGate n

/-- Evaluation of a depth-2 threshold circuit on `x : BitString n`. -/
@[expose] def Depth2ThresholdCircuit.eval {n k : ℕ} (C : Depth2ThresholdCircuit n k)
    (x : BitString n) : Bool :=
  C.top (fun i => (C.bottom i).eval x)

/-- Top fan-in of a depth-2 threshold circuit. -/
@[expose] def Depth2ThresholdCircuit.topFanIn {n k : ℕ} (_ : Depth2ThresholdCircuit n k) : ℕ := k

/-- Maximum fan-in of the bottom gates of a depth-2 threshold circuit. -/
@[expose] def Depth2ThresholdCircuit.bottomFanIn {n k : ℕ} (C : Depth2ThresholdCircuit n k) : ℕ :=
  Finset.univ.sup (fun i => (C.bottom i).fanIn)

/-- Overall fan-in of a depth-2 threshold circuit: `max topFanIn bottomFanIn`. -/
@[expose] def Depth2ThresholdCircuit.fanIn {n k : ℕ} (C : Depth2ThresholdCircuit n k) : ℕ :=
  max k C.bottomFanIn

/-- A depth-2 threshold circuit computes `f : BooleanFunction n` if they agree on all inputs. -/
@[expose] def Depth2ThresholdCircuit.Computes {n k : ℕ} (C : Depth2ThresholdCircuit n k)
    (f : BooleanFunction n) : Prop :=
  ∀ x : BitString n, C.eval x = f x

/-- All bottom gates of `C` read no constant inputs. -/
@[expose] def Depth2ThresholdCircuit.ReadsNoConstants {n k : ℕ}
    (C : Depth2ThresholdCircuit n k) : Prop :=
  ∀ i : Fin k, (C.bottom i).ReadsNoConstants

/-- `C` is a depth-2 majority circuit if its top gate is `Cslib.majority k` and every bottom gate
computes majority. -/
@[expose] def Depth2ThresholdCircuit.IsMajorityCircuit {n k : ℕ}
    (C : Depth2ThresholdCircuit n k) : Prop :=
  C.top = Cslib.majority k ∧ ∀ i : Fin k, (C.bottom i).IsMajority

/-- Convert a subset `X : Finset (Fin n)` to its Boolean string `BitString n`. -/
private def setToBits {n : ℕ} (X : Finset (Fin n)) : BitString n :=
  fun j => decide (j ∈ X)

private lemma weight_setToBits {n : ℕ} (X : Finset (Fin n)) :
    BitString.weight (setToBits X) = X.card := by
  simp only [BitString.weight, setToBits, decide_eq_true_eq, Finset.filter_mem_eq_inter,
    Finset.univ_inter]

private lemma filter_setToBits {n : ℕ} (S X : Finset (Fin n)) :
    (S.filter (fun j => setToBits X j = true)).card = (S ∩ X).card := by
  have heq : S.filter (fun j => setToBits X j = true) = S ∩ X := by
    ext j; simp [setToBits]
  rw [heq]

end CircuitModel

section BalancingToMajorityCircuit

/-- **Section 1.2 construction** (`paper.md:118`):
Given a balancing set family `S : Fin k → Finset (Fin n)` on even `n`, there exists a depth-2
majority circuit computing `Cslib.majority n` with top fan-in `2 * k + 2`. -/
theorem exists_depth2MajorityCircuit_of_balancingFamily {n k : ℕ} (heven : Even n)
    (S : Fin k → Finset (Fin n)) (hS : IsBalancingFamily n S) :
    ∃ C : Depth2ThresholdCircuit n (2 * k + 2),
      C.IsMajorityCircuit ∧ C.Computes (Cslib.majority n) := by
  -- Use `k` majority gates on `S i`, `k` on `univ \ S i`, and `2` constant-0 majority gates.
  let bot : Fin (2 * k + 2) → ThresholdGate n := fun idx =>
    if h1 : idx.val < k then
      let s := S ⟨idx.val, h1⟩
      { vars := s, constZeros := 0, constOnes := 0, threshold := (s.card + 1) / 2 }
    else if h2 : idx.val < 2 * k then
      let s := Finset.univ \ S ⟨idx.val - k, by omega⟩
      { vars := s, constZeros := 0, constOnes := 0, threshold := (s.card + 1) / 2 }
    else
      { vars := ∅, constZeros := 1, constOnes := 0, threshold := 1 }
  let C : Depth2ThresholdCircuit n (2 * k + 2) :=
    { top := Cslib.majority (2 * k + 2), bottom := bot }
  refine ⟨C, ⟨rfl, fun idx => ?_⟩, fun x => ?_⟩
  · dsimp only [C, bot, ThresholdGate.IsMajority, ThresholdGate.fanIn]
    split_ifs <;> simp
  · -- Evaluate `C` on `x : BitString n`
    let X : Finset (Fin n) := Finset.univ.filter (fun j => x j = true)
    have hX_weight : BitString.weight x = X.card := rfl
    have hfilt_eq : ∀ s : Finset (Fin n),
        (s.filter (fun j => x j = true)).card = (s ∩ X).card := fun s => by
      congr 1; ext j; simp [X]
    -- Count how many bottom gates evaluate to `true`:
    let countTrue : ℕ :=
      ∑ i : Fin k,
        ((if (S i).card + 1 ≤ 2 * (S i ∩ X).card + 1 then 1 else 0) +
         (if (Finset.univ \ S i).card + 1 ≤ 2 * ((Finset.univ \ S i) ∩ X).card + 1 then 1 else 0))
    have hbot_weight : BitString.weight (fun idx => (C.bottom idx).eval x) =
        ∑ i : Fin k,
          ((if ((S i).card + 1) / 2 ≤ (S i ∩ X).card then 1 else 0) +
           (if ((Finset.univ \ S i).card + 1) / 2 ≤
              ((Finset.univ \ S i) ∩ X).card then 1 else 0)) := by
      have hcard_split :
          BitString.weight (fun idx => (C.bottom idx).eval x) =
            ∑ idx : Fin (2 * k + 2), if (bot idx).eval x = true then 1 else 0 := by
        simp [BitString.weight, C, Finset.sum_boole]
      rw [hcard_split]
      -- Split `Fin (2 * k + 2)` into `[0, k)`, `[k, 2k)`, `[2k, 2k + 2)`:
      have hpart : (Finset.univ : Finset (Fin (2 * k + 2))) =
          (Finset.univ.image (fun i : Fin k => (⟨i.val, by omega⟩ : Fin (2 * k + 2)))) ∪
          (Finset.univ.image (fun i : Fin k => (⟨i.val + k, by omega⟩ : Fin (2 * k + 2)))) ∪
          {⟨2 * k, by omega⟩, ⟨2 * k + 1, by omega⟩} := by
        ext idx
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and,
          Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, true_iff]
        by_cases h1 : idx.val < k
        · left; left; exact ⟨⟨idx.val, h1⟩, rfl⟩
        · by_cases h2 : idx.val < 2 * k
          · left; right; exact ⟨⟨idx.val - k, by omega⟩, by dsimp; omega⟩
          · right; omega
      have hd12 : Disjoint
          (Finset.univ.image (fun i : Fin k => (⟨i.val, by omega⟩ : Fin (2 * k + 2))))
          (Finset.univ.image (fun i : Fin k => (⟨i.val + k, by omega⟩ : Fin (2 * k + 2)))) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        rcases Finset.mem_image.mp ha1 with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp ha2 with ⟨j, _, heq⟩
        have := congrArg Fin.val heq; dsimp at this; omega
      have hd12_3 : Disjoint
          ((Finset.univ.image (fun i : Fin k => (⟨i.val, by omega⟩ : Fin (2 * k + 2)))) ∪
           (Finset.univ.image (fun i : Fin k => (⟨i.val + k, by omega⟩ : Fin (2 * k + 2)))))
          ({⟨2 * k, by omega⟩, ⟨2 * k + 1, by omega⟩} : Finset (Fin (2 * k + 2))) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha2
        rcases Finset.mem_union.mp ha1 with h | h <;>
          rcases Finset.mem_image.mp h with ⟨i, _, rfl⟩ <;>
          rcases ha2 with heq | heq <;> (have := congrArg Fin.val heq; dsimp at this; omega)
      rw [hpart, Finset.sum_union hd12_3, Finset.sum_union hd12]
      have hlast0 : ∑ idx ∈ ({⟨2 * k, by omega⟩, ⟨2 * k + 1, by omega⟩} : Finset (Fin (2 * k + 2))),
          (if (bot idx).eval x = true then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun idx hidx => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
        have h1 : ¬ (2 * k < k) := by omega
        have h3 : ¬ (2 * k + 1 < k) := by omega
        have h4 : ¬ (2 * k + 1 < 2 * k) := by omega
        rcases hidx with rfl | rfl
        · simp [bot, ThresholdGate.eval, h1]
        · simp [bot, ThresholdGate.eval, h3, h4]
      rw [hlast0, add_zero, Finset.sum_image, Finset.sum_image, ← Finset.sum_add_distrib]
      · refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : (bot ⟨i.val, by omega⟩).eval x = true ↔
            ((S i).card + 1) / 2 ≤ (S i ∩ X).card := by
          simp [bot, ThresholdGate.eval, i.isLt, hfilt_eq]
        have h2 : (bot ⟨i.val + k, by omega⟩).eval x = true ↔
            ((Finset.univ \ S i).card + 1) / 2 ≤ ((Finset.univ \ S i) ∩ X).card := by
          have hn1 : ¬ (i.val + k < k) := by omega
          have hlt2 : i.val + k < 2 * k := by omega
          have hsub : (⟨i.val + k - k, by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
          simp only [bot, ThresholdGate.eval, hn1, ↓reduceDIte, hlt2, hsub, add_zero,
            decide_eq_true_eq, hfilt_eq]
        simp only [h1, h2]
      · intro i _ j _ heq; ext; have := congrArg Fin.val heq; dsimp at this; omega
      · intro i _ j _ heq; ext; have := congrArg Fin.val heq; dsimp at this; omega
    -- Compare `C.eval x` and `Cslib.majority n x`:
    rw [Bool.eq_iff_iff]
    simp only [Depth2ThresholdCircuit.eval, C, Cslib.majority_eq_true_iff]
    rw [hbot_weight, hX_weight]
    rcases heven with ⟨m, rfl⟩
    have hhalf_n : (m + m + 1) / 2 = m := by omega
    have hhalf_top : (2 * k + 2 + 1) / 2 = k + 1 := by omega
    rw [hhalf_n, hhalf_top]
    have hsplit_i : ∀ i : Fin k,
        (S i ∩ X).card + ((Finset.univ \ S i) ∩ X).card = X.card ∧
        (S i).card + (Finset.univ \ S i).card = m + m := fun i => by
      have hdisj : Disjoint (S i ∩ X) ((Finset.univ \ S i) ∩ X) := by
        rw [Finset.disjoint_left]; intro a h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
      have hunion : (S i ∩ X) ∪ ((Finset.univ \ S i) ∩ X) = X := by
        ext a; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
          true_and]; tauto
      have hcard_sdiff : (Finset.univ \ S i).card = (m + m) - (S i).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have hSle : (S i).card ≤ m + m := by simpa using Finset.card_le_univ (S i)
      refine ⟨?_, by omega⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    constructor
    · -- If sum ≥ k + 1, then `X.card ≥ m`:
      intro hge
      by_contra hlt
      have hle_each : ∀ i : Fin k,
          ((if ((S i).card + 1) / 2 ≤ (S i ∩ X).card then 1 else 0) +
           (if ((Finset.univ \ S i).card + 1) / 2 ≤
              ((Finset.univ \ S i) ∩ X).card then 1 else 0)) ≤ 1 := by
        intro i
        obtain ⟨hXsp, hSsp⟩ := hsplit_i i
        split_ifs <;> omega
      have hsum_le :
          ∑ i : Fin k,
            ((if ((S i).card + 1) / 2 ≤ (S i ∩ X).card then 1 else 0) +
             (if ((Finset.univ \ S i).card + 1) / 2 ≤
                ((Finset.univ \ S i) ∩ X).card then 1 else 0)) ≤ k := by
        calc _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ => hle_each i
          _ = k := by simp
      omega
    · -- If `X.card ≥ m`, pick `Y ⊆ X` of size `m`: some `i₀` balances `Y` (giving `2`),
      -- and every other pair contributes at least `1`.
      intro hge
      obtain ⟨Y, hYX, hYcard⟩ := Finset.exists_subset_card_eq hge
      obtain ⟨i₀, hi₀⟩ := hS.2 Y (by omega)
      have hge1_each : ∀ i : Fin k,
          1 ≤ (if ((S i).card + 1) / 2 ≤ (S i ∩ X).card then 1 else 0) +
              (if ((Finset.univ \ S i).card + 1) / 2 ≤
                ((Finset.univ \ S i) ∩ X).card then 1 else 0) := by
        intro i
        obtain ⟨hXsp, hSsp⟩ := hsplit_i i
        split_ifs <;> omega
      have hge2_i₀ :
          2 ≤ (if ((S i₀).card + 1) / 2 ≤ (S i₀ ∩ X).card then 1 else 0) +
              (if ((Finset.univ \ S i₀).card + 1) / 2 ≤
                ((Finset.univ \ S i₀) ∩ X).card then 1 else 0) := by
        have h1 : (S i₀ ∩ Y).card ≤ (S i₀ ∩ X).card :=
          Finset.card_le_card (Finset.inter_subset_inter_left hYX)
        have h2 : ((Finset.univ \ S i₀) ∩ Y).card ≤ ((Finset.univ \ S i₀) ∩ X).card :=
          Finset.card_le_card (Finset.inter_subset_inter_left hYX)
        have hYsp : (S i₀ ∩ Y).card + ((Finset.univ \ S i₀) ∩ Y).card = Y.card := by
          have hdisj : Disjoint (S i₀ ∩ Y) ((Finset.univ \ S i₀) ∩ Y) := by
            rw [Finset.disjoint_left]; intro a ha1 ha2
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp ha2).1).2 (Finset.mem_inter.mp ha1).1
          have hunion : (S i₀ ∩ Y) ∪ ((Finset.univ \ S i₀) ∩ Y) = Y := by
            ext a; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
              Finset.mem_univ, true_and]; tauto
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        obtain ⟨_, hSsp⟩ := hsplit_i i₀
        split_ifs <;> omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hrest : k - 1 ≤ ∑ i ∈ Finset.univ.erase i₀,
          ((if ((S i).card + 1) / 2 ≤ (S i ∩ X).card then 1 else 0) +
           (if ((Finset.univ \ S i).card + 1) / 2 ≤
              ((Finset.univ \ S i) ∩ X).card then 1 else 0)) := by
        calc k - 1 = (Finset.univ.erase i₀).card := by simp
          _ = ∑ _i ∈ Finset.univ.erase i₀, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun i _ => hge1_each i
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero (fun hk0 => Fin.elim0 (hk0 ▸ i₀))
      omega

end BalancingToMajorityCircuit

section MajorityCircuitLowerBounds

/-- Core polynomial-method lower bound underlying Theorem 9, Corollary 10, Corollary 11, and
Theorem 20: for prime `p` and any depth-2 circuit `C` with unweighted threshold bottom gates
(even allowing constants) computing `Cslib.majority (2 * p)`, either `p ≤ k` or some bottom gate
`i` has effective threshold `t' = (C.bottom i).threshold - (C.bottom i).constOnes = p` AND
`p ≤ (C.bottom i).vars.card`. -/
theorem depth2_threshold_majority_prime_core {p k : ℕ} (hp : p.Prime)
    (C : Depth2ThresholdCircuit (2 * p) k) (hcomp : C.Computes (Cslib.majority (2 * p))) :
    p ≤ k ∨ ∃ i : Fin k,
      (C.bottom i).threshold - (C.bottom i).constOnes = p ∧ p ≤ (C.bottom i).vars.card := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hk_lt, hno_p⟩
  let t' : Fin k → ℕ := fun i => (C.bottom i).threshold - (C.bottom i).constOnes
  let I : Finset (Fin k) := Finset.univ.filter (fun i => 0 < t' i ∧ t' i < p)
  let f : MvPolynomial (Fin (2 * p)) (ZMod p) :=
    ∏ i ∈ I, ((∑ j ∈ (C.bottom i).vars, X j) - MvPolynomial.C ((t' i : ℕ) : ZMod p))
  have hdeg_f : f.totalDegree ≤ k := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i ∈ I,
          ((∑ j ∈ (C.bottom i).vars, X j) - MvPolynomial.C ((t' i : ℕ) : ZMod p)).totalDegree
        ≤ ∑ _i ∈ I, 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
          · refine (totalDegree_finsetSum _ _).trans ?_
            exact Finset.sup_le fun j _ => (totalDegree_X (R := ZMod p) j).le
          · rw [totalDegree_C]; exact Nat.zero_le 1
      _ = I.card := by simp
      _ ≤ k := by simpa using Finset.card_le_univ I
  have hf0 : eval 0 f ≠ 0 := by
    simp only [f, map_prod, map_sub, map_sum, eval_X, Pi.zero_apply, Finset.sum_const_zero,
      eval_C, zero_sub]
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    have hti := (Finset.mem_filter.mp hi).2
    rw [neg_ne_zero]
    intro hz
    have hdvd : p ∣ t' i := (ZMod.natCast_eq_zero_iff _ p).mp hz
    exact absurd (Nat.le_of_dvd hti.1 hdvd) (by omega)
  have hf_van : ∀ X : Finset (Fin (2 * p)), X.card = p →
      eval (indicatorVec (R := ZMod p) X) f = 0 := by
    intro X hX
    have hX_ne : X.Nonempty := Finset.card_pos.mp (by have := hp.pos; omega)
    rcases hX_ne with ⟨a, haX⟩
    let X' := X.erase a
    have hX'_card : X'.card = p - 1 := by rw [Finset.card_erase_of_mem haX, hX]
    have hmaj_X : Cslib.majority (2 * p) (setToBits X) = true := by
      rw [Cslib.majority_eq_true_iff, weight_setToBits, hX]; omega
    have hmaj_X' : Cslib.majority (2 * p) (setToBits X') = false := by
      rw [← Bool.not_eq_true, Cslib.majority_eq_true_iff, weight_setToBits, hX'_card]
      have := hp.pos; omega
    have hC_ne : C.eval (setToBits X) ≠ C.eval (setToBits X') := by
      rw [hcomp, hcomp, hmaj_X, hmaj_X']; decide
    -- Some bottom gate `i` must differ on `setToBits X` and `setToBits X'`!
    have hex_i :
        ∃ i : Fin k, (C.bottom i).eval (setToBits X) ≠ (C.bottom i).eval (setToBits X') := by
      by_contra hsame
      push Not at hsame
      apply hC_ne
      simp only [Depth2ThresholdCircuit.eval]
      exact congrArg C.top (funext hsame)
    rcases hex_i with ⟨i, hi_ne⟩
    have hcard_X : ((C.bottom i).vars.filter (fun j => setToBits X j = true)).card =
        ((C.bottom i).vars ∩ X).card := filter_setToBits _ _
    have hcard_X' : ((C.bottom i).vars.filter (fun j => setToBits X' j = true)).card =
        ((C.bottom i).vars ∩ X').card := filter_setToBits _ _
    have hdiff : ((C.bottom i).vars ∩ X').card ≤ ((C.bottom i).vars ∩ X).card ∧
        ((C.bottom i).vars ∩ X).card ≤ ((C.bottom i).vars ∩ X').card + 1 := by
      have hsub : (C.bottom i).vars ∩ X' ⊆ (C.bottom i).vars ∩ X :=
        Finset.inter_subset_inter_left (Finset.erase_subset a X)
      have hsub2 : (C.bottom i).vars ∩ X ⊆ insert a ((C.bottom i).vars ∩ X') := by
        intro u hu
        simp only [Finset.mem_inter, Finset.mem_insert, X', Finset.mem_erase] at hu ⊢
        by_cases hua : u = a
        · exact Or.inl hua
        · exact Or.inr ⟨hu.1, hua, hu.2⟩
      refine ⟨Finset.card_le_card hsub,
        (Finset.card_le_card hsub2).trans (Finset.card_insert_le _ _)⟩
    -- Since `eval` changed, `t' i = |(C.bottom i).vars ∩ X|` and `1 ≤ t' i ≤ p`!
    have hevX : (C.bottom i).eval (setToBits X) = decide (t' i ≤ ((C.bottom i).vars ∩ X).card) := by
      rw [← ThresholdGate.eval_absorbConstants]
      simp only [ThresholdGate.eval, ThresholdGate.absorbConstants, add_zero, hcard_X, t']
    have hevX' :
        (C.bottom i).eval (setToBits X') = decide (t' i ≤ ((C.bottom i).vars ∩ X').card) := by
      rw [← ThresholdGate.eval_absorbConstants]
      simp only [ThresholdGate.eval, ThresholdGate.absorbConstants, add_zero, hcard_X', t']
    rw [hevX, hevX'] at hi_ne
    have hteq : ((C.bottom i).vars ∩ X).card = t' i := by
      by_cases h1 : t' i ≤ ((C.bottom i).vars ∩ X).card
      · have h2 : ¬ (t' i ≤ ((C.bottom i).vars ∩ X').card) := by
          intro h2; apply hi_ne; simp [h1, h2]
        omega
      · have h2 : ¬ (t' i ≤ ((C.bottom i).vars ∩ X').card) := by omega
        exfalso; apply hi_ne; simp [h1, h2]
    have ht_pos : 0 < t' i := by
      by_contra h0
      have : t' i = 0 := by omega
      apply hi_ne; simp [this]
    have ht_le_p : t' i ≤ p := by
      have hle : ((C.bottom i).vars ∩ X).card ≤ X.card :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    have ht_le_vars : t' i ≤ (C.bottom i).vars.card := by
      have hle : ((C.bottom i).vars ∩ X).card ≤ (C.bottom i).vars.card :=
        Finset.card_le_card Finset.inter_subset_left
      omega
    have ht_lt_p : t' i < p := by
      have hne_p : t' i ≠ p := fun hp_eq => by
        have := hno_p i hp_eq; omega
      omega
    have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht_pos, ht_lt_p⟩
    simp only [f, map_prod]
    refine Finset.prod_eq_zero hiI ?_
    simp only [map_sub, map_sum, eval_X, eval_C, indicatorVec_apply, Finset.sum_boole]
    have hfilt : (C.bottom i).vars.filter (fun j => j ∈ X) = (C.bottom i).vars ∩ X := by
      ext j; simp
    rw [hfilt, hteq, sub_self]
  have hlb := lemma1_degree_lower_bound hp f hf0 hf_van
  omega

/-- **Theorem 9** (`paper.md:124, 341-350`):
Suppose `n = 2 * p` for a prime `p`. In any depth-2 circuit computing `Cslib.majority (2 * p)`
whose bottom gates compute unweighted thresholds and read no constants, either the top fan-in is
at least `p`, or some bottom gate computes a threshold `T_t` with `t = p`. -/
theorem theorem9_depth2_threshold_majority_prime {p k : ℕ} (hp : p.Prime)
    (C : Depth2ThresholdCircuit (2 * p) k) (hcomp : C.Computes (Cslib.majority (2 * p)))
    (hnc : C.ReadsNoConstants) :
    p ≤ k ∨ ∃ i : Fin k, (C.bottom i).threshold = p := by
  rcases depth2_threshold_majority_prime_core hp C hcomp with hk | ⟨i, hti, _⟩
  · exact Or.inl hk
  · refine Or.inr ⟨i, ?_⟩
    have hc1 : (C.bottom i).constOnes = 0 := (hnc i).2
    rw [hc1, Nat.sub_zero] at hti
    exact hti

/-- **Corollary 10** (`paper.md:130`):
Suppose `n = 2 * p` for a prime `p`. In any depth-2 circuit computing `Cslib.majority (2 * p)`
whose bottom gates compute unweighted thresholds (possibly reading constants), the fan-in of the
circuit is at least `p`. -/
theorem corollary10_depth2_threshold_fanIn_prime {p k : ℕ} (hp : p.Prime)
    (C : Depth2ThresholdCircuit (2 * p) k) (hcomp : C.Computes (Cslib.majority (2 * p))) :
    p ≤ C.fanIn := by
  rcases depth2_threshold_majority_prime_core hp C hcomp with hk | ⟨i, _, hvars⟩
  · exact le_trans hk (le_max_left _ _)
  · refine le_trans ?_ (le_max_right k C.bottomFanIn)
    have hgate : p ≤ (C.bottom i).fanIn := by
      dsimp only [ThresholdGate.fanIn]; omega
    exact hgate.trans (Finset.le_sup (f := fun j => (C.bottom j).fanIn) (Finset.mem_univ i))

/-- **Corollary 11** (`paper.md:134`):
Suppose `n = 2 * p` for a prime `p`. In any depth-2 majority circuit (or any depth-2 circuit with
majority bottom gates) computing `Cslib.majority (2 * p)`, either the bottom fan-in is strictly
greater than `2 * p - 2` or the top fan-in is at least `p`. -/
theorem corollary11_depth2_majority_prime {p k : ℕ} (hp : p.Prime)
    (C : Depth2ThresholdCircuit (2 * p) k) (hcomp : C.Computes (Cslib.majority (2 * p)))
    (hmaj : ∀ i : Fin k, (C.bottom i).IsMajority) :
    2 * p - 2 < C.bottomFanIn ∨ p ≤ k := by
  rcases depth2_threshold_majority_prime_core hp C hcomp with hk | ⟨i, hti, _⟩
  · exact Or.inr hk
  · left
    have hmi := hmaj i
    dsimp only [ThresholdGate.IsMajority] at hmi
    have hfi : 2 * p - 2 < (C.bottom i).fanIn := by
      have := hp.two_le; dsimp only [ThresholdGate.fanIn] at hmi ⊢; omega
    exact lt_of_lt_of_le hfi
      (Finset.le_sup (f := fun j => (C.bottom j).fanIn) (Finset.mem_univ i))

/-- Restriction of a depth-2 threshold circuit on `n ≥ 2 * p` bits to `2 * p` bits by fixing
`ones` of the extra `n - 2 * p` bits to `true` and the remaining extra bits to `false`. -/
private def restrictCircuit {n p k : ℕ} (h2p : 2 * p ≤ n) (ones : ℕ)
    (C : Depth2ThresholdCircuit n k) : Depth2ThresholdCircuit (2 * p) k where
  top := C.top
  bottom := fun i =>
    let g := C.bottom i
    let fixedOnes := (g.vars.filter (fun j : Fin n => 2 * p ≤ j.val ∧ j.val < 2 * p + ones)).card
    let keptVars := Finset.univ.filter (fun j : Fin (2 * p) => (⟨j.val, by omega⟩ : Fin n) ∈ g.vars)
    { vars := keptVars
      constZeros := 0
      constOnes := 0
      threshold := g.threshold - (g.constOnes + fixedOnes) }

private lemma restrictCircuit_computes_majority {n p k : ℕ} (h2p : 2 * p ≤ n)
    (C : Depth2ThresholdCircuit n k) (hcomp : C.Computes (Cslib.majority n)) :
    (restrictCircuit h2p ((n + 1) / 2 - p) C).Computes (Cslib.majority (2 * p)) := by
  let ones := (n + 1) / 2 - p
  have hones_le : ones ≤ n - 2 * p := by dsimp [ones]; omega
  intro y
  have hones_le : 2 * p + ones ≤ n := by dsimp [ones]; omega
  let x : BitString n := fun j =>
    if h : j.val < 2 * p then y ⟨j.val, h⟩ else decide (j.val < 2 * p + ones)
  have heval_bot : ∀ i : Fin k,
      ((restrictCircuit h2p ones C).bottom i).eval y = (C.bottom i).eval x := by
    intro i
    simp only [restrictCircuit, ThresholdGate.eval, add_zero, decide_eq_decide]
    have hsplit : ((C.bottom i).vars.filter (fun j : Fin n => x j = true)).card =
        ((Finset.univ.filter (fun j : Fin (2 * p) =>
            (⟨j.val, by omega⟩ : Fin n) ∈ (C.bottom i).vars)).filter
          (fun j => y j = true)).card +
        ((C.bottom i).vars.filter
          (fun j : Fin n => 2 * p ≤ j.val ∧ j.val < 2 * p + ones)).card := by
      let A := (C.bottom i).vars.filter (fun j : Fin n => j.val < 2 * p ∧ x j = true)
      let B := (C.bottom i).vars.filter (fun j : Fin n => 2 * p ≤ j.val ∧ x j = true)
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]; intro j hjA hjB
        have h1 := (Finset.mem_filter.mp hjA).2.1
        have h2 := (Finset.mem_filter.mp hjB).2.1
        omega
      have hunion : A ∪ B = (C.bottom i).vars.filter (fun j : Fin n => x j = true) := by
        ext j
        simp only [A, B, Finset.mem_union, Finset.mem_filter]
        by_cases hlt : j.val < 2 * p
        · have hnot : ¬ (2 * p ≤ j.val) := by omega
          simp [hlt, hnot]
        · have hge : 2 * p ≤ j.val := by omega
          simp [hlt, hge]
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
      congr 1
      · refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2.1⟩) ?_ ?_ ?_
        · intro j hj
          have h := Finset.mem_filter.mp hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨h.1, ?_⟩
          simpa [x, h.2.1] using h.2.2
        · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          refine ⟨⟨b.val, by omega⟩, ?_, Fin.ext rfl⟩
          simp [A, x, b.isLt, hb.1, hb.2]
      · congr 1; ext j
        simp only [B, Finset.mem_filter, x]
        by_cases hlt : j.val < 2 * p
        · constructor <;> rintro ⟨_, h1, _⟩ <;> omega
        · simp [hlt]
    omega
  have hCeq : (restrictCircuit h2p ones C).eval y = C.eval x := by
    simp only [Depth2ThresholdCircuit.eval, restrictCircuit]
    exact congrArg C.top (funext heval_bot)
  rw [hCeq, hcomp x, Bool.eq_iff_iff, Cslib.majority_eq_true_iff, Cslib.majority_eq_true_iff]
  -- Compute `BitString.weight x = BitString.weight y + ones`:
  have hweight : BitString.weight x = BitString.weight y + ones := by
    let W1 := (Finset.univ : Finset (Fin n)).filter (fun j => j.val < 2 * p ∧ x j = true)
    let W2 := (Finset.univ : Finset (Fin n)).filter (fun j => 2 * p ≤ j.val ∧ x j = true)
    have hdisj : Disjoint W1 W2 := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have := (Finset.mem_filter.mp h1).2.1
      have := (Finset.mem_filter.mp h2).2.1
      omega
    have hunion : W1 ∪ W2 = (Finset.univ : Finset (Fin n)).filter (fun j => x j = true) := by
      ext j
      simp only [W1, W2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hlt : j.val < 2 * p
      · have hnot : ¬ (2 * p ≤ j.val) := by omega
        simp [hlt, hnot]
      · have hge : 2 * p ≤ j.val := by omega
        simp [hlt, hge]
    change ((Finset.univ : Finset (Fin n)).filter (fun j => x j = true)).card = _
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
    congr 1
    · refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2.1⟩) ?_ ?_ ?_
      · intro j hj
        have h := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [x, h.1] using h.2
      · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine ⟨⟨b.val, by omega⟩, ?_, Fin.ext rfl⟩
        simp [W1, x, b.isLt, hb]
    · have hbij : W2.image Fin.val = Finset.Ico (2 * p) (2 * p + ones) := by
        ext a
        simp only [W2, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico]
        constructor
        · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
          have hn : ¬ (j.val < 2 * p) := by omega
          simp only [x, hn, ↓reduceDIte, decide_eq_true_eq] at h2
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨⟨a, by omega⟩, ⟨h1, ?_⟩, rfl⟩
          have hn : ¬ (a < 2 * p) := by omega
          simp [x, hn, h2]
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Nat.card_Ico]; omega
  rw [hweight]
  have h2p_half : (2 * p + 1) / 2 = p := by omega
  rw [h2p_half]
  dsimp [ones]
  omega

/-- **Theorem 20** (`paper.md:353`):
For any `n ≥ 4` and any depth-2 circuit `C` computing `Cslib.majority n` whose bottom gates
compute unweighted thresholds, either the top fan-in is at least `μ(n / 2)`, or some bottom gate
computes a threshold `T_t` with `t ≥ μ(n / 2)`. -/
theorem theorem20_depth2_threshold_majority {n k : ℕ} (hn4 : 4 ≤ n)
    (C : Depth2ThresholdCircuit n k) (hcomp : C.Computes (Cslib.majority n)) :
    largestPrimeLe (n / 2) ≤ k ∨ ∃ i : Fin k, largestPrimeLe (n / 2) ≤ (C.bottom i).threshold := by
  let p := largestPrimeLe (n / 2)
  have hp : p.Prime := largestPrimeLe_prime (by omega)
  have h2p : 2 * p ≤ n := by have := largestPrimeLe_le (n / 2); omega
  let C' := restrictCircuit h2p ((n + 1) / 2 - p) C
  have hcomp' : C'.Computes (Cslib.majority (2 * p)) :=
    restrictCircuit_computes_majority h2p C hcomp
  rcases depth2_threshold_majority_prime_core hp C' hcomp' with hk | ⟨i, hti, _⟩
  · exact Or.inl hk
  · refine Or.inr ⟨i, ?_⟩
    dsimp only [C', restrictCircuit] at hti
    omega

/-- **Corollary 21 (exact $\mu(n / 2)$ form)** (`paper.md:358`):
For any `n ≥ 4`, any depth-2 circuit computing `Cslib.majority n` whose bottom gates compute
unweighted thresholds has fan-in at least `μ(n / 2)`. -/
theorem corollary21_depth2_threshold_fanIn_exact {n k : ℕ} (hn4 : 4 ≤ n)
    (C : Depth2ThresholdCircuit n k) (hcomp : C.Computes (Cslib.majority n)) :
    largestPrimeLe (n / 2) ≤ C.fanIn := by
  let p := largestPrimeLe (n / 2)
  have hp : p.Prime := largestPrimeLe_prime (by omega)
  have h2p : 2 * p ≤ n := by have := largestPrimeLe_le (n / 2); omega
  let C' := restrictCircuit h2p ((n + 1) / 2 - p) C
  have hcomp' : C'.Computes (Cslib.majority (2 * p)) :=
    restrictCircuit_computes_majority h2p C hcomp
  rcases depth2_threshold_majority_prime_core hp C' hcomp' with hk | ⟨i, _, hvars⟩
  · exact le_trans hk (le_max_left _ _)
  · refine le_trans ?_ (le_max_right k C.bottomFanIn)
    have hvars_le : (C'.bottom i).vars.card ≤ (C.bottom i).vars.card := by
      dsimp only [C', restrictCircuit]
      have hsub : (Finset.univ.filter (fun j : Fin (2 * p) =>
          (⟨j.val, by omega⟩ : Fin n) ∈ (C.bottom i).vars)).image
          (fun j => (⟨j.val, by omega⟩ : Fin n)) ⊆
          (C.bottom i).vars := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
        exact (Finset.mem_filter.mp hj).2
      calc _ = ((Finset.univ.filter (fun j : Fin (2 * p) =>
              (⟨j.val, by omega⟩ : Fin n) ∈ (C.bottom i).vars)).image
              (fun j => (⟨j.val, by omega⟩ : Fin n))).card := by
            rw [Finset.card_image_of_injective]
            intro j₁ j₂ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        _ ≤ (C.bottom i).vars.card := Finset.card_le_card hsub
    have hgate : p ≤ (C.bottom i).fanIn := by
      dsimp only [ThresholdGate.fanIn]; omega
    exact hgate.trans (Finset.le_sup (f := fun j => (C.bottom j).fanIn) (Finset.mem_univ i))

/-- **Corollary 21 (asymptotic $n / 2 - o(n)$ form)**
(`paper.md:25, 184, 358`):
For every `ε > 0`, eventually for all `n`, any depth-2 circuit computing `Cslib.majority n` whose
bottom gates compute unweighted thresholds has fan-in at least `(1 / 2 - ε) * n`. -/
theorem corollary21_depth2_threshold_fanIn_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, ∀ C : Depth2ThresholdCircuit n k,
      C.Computes (Cslib.majority n) → (1 / 2 - ε) * (n : ℝ) ≤ (C.fanIn : ℝ) := by
  obtain ⟨M, hM⟩ := eventually_largestPrimeLe_ge (ε := ε) hε
  refine ⟨max 4 (max (2 * M) (Nat.ceil (1 / ε) + 2)), fun n hn k C hcomp => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hM_half : M ≤ n / 2 := by
    have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    omega
  have hp_ge := hM (n / 2) hM_half
  have hlb : (largestPrimeLe (n / 2) : ℝ) ≤ (C.fanIn : ℝ) := by
    exact_mod_cast corollary21_depth2_threshold_fanIn_exact hn4 C hcomp
  have hhalf_ge : (n : ℝ) / 2 - 1 / 2 ≤ ((n / 2 : ℕ) : ℝ) := by
    have h1 : n ≤ 2 * (n / 2) + 1 := by omega
    have h1R : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have h1_le : (1 : ℝ) ≤ ε * (n : ℝ) := by
    have hceil : (1 / ε : ℝ) ≤ (n : ℝ) := by
      have h2 : Nat.ceil (1 / ε) ≤ n := by
        have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
        omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h2)
    have := (div_le_iff₀ hε).mp hceil
    linarith
  nlinarith

end MajorityCircuitLowerBounds

section WeightedThresholdTheorem12

/-- The `{1, 2}`-weighted linear sum `L(x) = ∑_{i < p - 1} x_i + 2 * ∑_{i ≥ p - 1} x_i` on
`n = (3 * p - 1) / 2` Boolean bits. -/
@[expose] def weightedThresholdSum (p : ℕ) (x : BitString ((3 * p - 1) / 2)) : ℕ :=
  ∑ i : Fin ((3 * p - 1) / 2), if x i = true then (if i.val < p - 1 then 1 else 2) else 0

/-- The `{1, 2}`-weighted threshold function `T(x) = [L(x) ≥ p]` on `(3 * p - 1) / 2` bits
(`paper.md:153`). -/
@[expose] def weightedThresholdFunc (p : ℕ) : BooleanFunction ((3 * p - 1) / 2) :=
  fun x => decide (p ≤ weightedThresholdSum p x)

/-- **Theorem 12** (`paper.md:158, 360-387`):
Let `p` be an odd prime and `n = (3 * p - 1) / 2`. Any depth-2 circuit computing
`weightedThresholdFunc p` whose bottom gates compute unweighted thresholds (with arbitrary bottom
fan-in, with or without constants, and arbitrary top gate) has top fan-in at least
`(p - 1) / 2` (which equals `(n - 1) / 3`). -/
theorem theorem12_weighted_threshold_topFanIn {p k : ℕ} (hp : p.Prime) (hodd : Odd p)
    (C : Depth2ThresholdCircuit ((3 * p - 1) / 2) k)
    (hcomp : C.Computes (weightedThresholdFunc p)) :
    (p - 1) / 2 ≤ k := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    rcases hodd with ⟨m, rfl⟩
    omega
  let n := (3 * p - 1) / 2
  have hn_eq : 2 * n = 3 * p - 1 := by rcases hodd with ⟨m, rfl⟩; dsimp [n]; omega
  have hp_le_n : p ≤ n := by omega
  let t' : Fin k → ℕ := fun i => (C.bottom i).threshold - (C.bottom i).constOnes
  let I : Finset (Fin k) := Finset.univ.filter (fun i => 0 < t' i ∧ t' i < p)
  let f : MvPolynomial (Fin n) (ZMod p) :=
    ∏ i ∈ I, ((∑ j ∈ (C.bottom i).vars, X j) - MvPolynomial.C ((t' i : ℕ) : ZMod p))
  let Lpoly : MvPolynomial (Fin n) (ZMod p) :=
    ∑ j : Fin n, if j.val < p - 1 then X j else (2 : MvPolynomial (Fin n) (ZMod p)) * X j
  let x0 : Fin n := ⟨0, by omega⟩
  let g : MvPolynomial (Fin n) (ZMod p) :=
    (1 - X x0) * ∏ r ∈ Finset.Ico 1 p, (MvPolynomial.C (r : ZMod p) - Lpoly)
  have hdeg_f : f.totalDegree ≤ k := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i ∈ I,
          ((∑ j ∈ (C.bottom i).vars, X j) - MvPolynomial.C ((t' i : ℕ) : ZMod p)).totalDegree
        ≤ ∑ _i ∈ I, 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
          · refine (totalDegree_finsetSum _ _).trans ?_
            exact Finset.sup_le fun j _ => (totalDegree_X (R := ZMod p) j).le
          · rw [totalDegree_C]; exact Nat.zero_le 1
      _ = I.card := by simp
      _ ≤ k := by simpa using Finset.card_le_univ I
  have hdeg_L : Lpoly.totalDegree ≤ 1 := by
    refine (totalDegree_finsetSum _ _).trans ?_
    refine Finset.sup_le fun j _ => ?_
    split_ifs
    · exact (totalDegree_X (R := ZMod p) j).le
    · rw [show (2 : MvPolynomial (Fin n) (ZMod p)) = MvPolynomial.C 2 from rfl]
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  have hdeg_g : g.totalDegree ≤ p := by
    have h1 : (1 - X x0 : MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ 1 := by
      refine (totalDegree_sub _ _).trans (max_le ?_ (totalDegree_X (R := ZMod p) x0).le)
      rw [show (1 : MvPolynomial (Fin n) (ZMod p)) = MvPolynomial.C 1 from rfl, totalDegree_C]
      exact Nat.zero_le 1
    have h2 : (∏ r ∈ Finset.Ico 1 p, (MvPolynomial.C (r : ZMod p) - Lpoly)).totalDegree ≤
        p - 1 := by
      refine (totalDegree_finsetProd _ _).trans ?_
      calc ∑ r ∈ Finset.Ico 1 p, (MvPolynomial.C (r : ZMod p) - Lpoly).totalDegree
          ≤ ∑ _r ∈ Finset.Ico 1 p, 1 := by
            refine Finset.sum_le_sum fun r _ => ?_
            refine (totalDegree_sub _ _).trans (max_le ?_ hdeg_L)
            rw [totalDegree_C]; exact Nat.zero_le 1
        _ = p - 1 := by simp [Nat.card_Ico]
    calc g.totalDegree
        ≤ (1 - X x0 : MvPolynomial (Fin n) (ZMod p)).totalDegree +
            (∏ r ∈ Finset.Ico 1 p, (MvPolynomial.C (r : ZMod p) - Lpoly)).totalDegree :=
          totalDegree_mul _ _
      _ ≤ 1 + (p - 1) := Nat.add_le_add h1 h2
      _ = p := by omega
  have hf0 : eval 0 f ≠ 0 := by
    simp only [f, map_prod, map_sub, map_sum, eval_X, Pi.zero_apply, Finset.sum_const_zero,
      eval_C, zero_sub]
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    have hti := (Finset.mem_filter.mp hi).2
    rw [neg_ne_zero]
    intro hz
    have hdvd : p ∣ t' i := (ZMod.natCast_eq_zero_iff _ p).mp hz
    exact absurd (Nat.le_of_dvd hti.1 hdvd) (by omega)
  have hL0 : eval 0 Lpoly = 0 := by
    simp only [Lpoly, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs <;> simp
  have hg0 : eval 0 g ≠ 0 := by
    simp only [g, map_mul, map_sub, map_one, eval_X, Pi.zero_apply, sub_zero, one_mul,
      map_prod, eval_C, hL0]
    rw [Finset.prod_ne_zero_iff]
    intro r hr
    rw [Finset.mem_Ico] at hr
    intro hz
    have hdvd : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp hz
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have hfg0 : eval 0 (f * g) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hf0 hg0
  -- Compute `eval (indicatorVec X) Lpoly = (weightedThresholdSum p (setToBits X) : ZMod p)`:
  have hLeval : ∀ X : Finset (Fin n),
      eval (indicatorVec (R := ZMod p) X) Lpoly =
        (weightedThresholdSum p (setToBits X) : ZMod p) := by
    intro X
    simp only [Lpoly, weightedThresholdSum, setToBits, map_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hjX : j ∈ X <;> by_cases hlt : j.val < p - 1 <;>
      simp [indicatorVec_apply, hjX, hlt]
  -- Maximum possible value of `weightedThresholdSum` is `2 * p`, achieved ONLY when `X = univ`:
  have hLmax : ∀ X : Finset (Fin n),
      weightedThresholdSum p (setToBits X) ≤ 2 * p ∧
      (weightedThresholdSum p (setToBits X) = 2 * p → X = Finset.univ) := by
    intro X
    have hsum_univ :
        ∑ j : Fin n, (if j.val < p - 1 then 1 else 2) = 2 * p := by
      let S1 := (Finset.univ : Finset (Fin n)).filter (fun j => j.val < p - 1)
      let S2 := (Finset.univ : Finset (Fin n)).filter (fun j => p - 1 ≤ j.val)
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro j h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hunion : S1 ∪ S2 = Finset.univ := by
        ext j
        simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        omega
      have hS1_card : S1.card = p - 1 := by
        have hbij : S1.image Fin.val = Finset.range (p - 1) := by
          ext a
          simp only [S1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          exact ⟨fun ⟨j, hj, hja⟩ => hja ▸ hj, fun ha => ⟨⟨a, by omega⟩, ha, rfl⟩⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
      have hS2_card : S2.card = n - (p - 1) := by
        have := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin, hS1_card] at this
        omega
      rw [← hunion, Finset.sum_union hdisj]
      have hs1 : ∑ j ∈ S1, (if j.val < p - 1 then 1 else 2) = S1.card := by
        calc _ = ∑ _j ∈ S1, 1 :=
              Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
          _ = S1.card := by simp
      have hs2 : ∑ j ∈ S2, (if j.val < p - 1 then 1 else 2) = 2 * S2.card := by
        calc _ = ∑ _j ∈ S2, 2 := Finset.sum_congr rfl fun j hj => by
              have hge := (Finset.mem_filter.mp hj).2; split_ifs <;> omega
          _ = 2 * S2.card := by simp [mul_comm]
      rw [hs1, hs2, hS1_card, hS2_card]
      omega
    have hle : weightedThresholdSum p (setToBits X) ≤
        ∑ j : Fin n, (if j.val < p - 1 then 1 else 2) := by
      dsimp only [weightedThresholdSum]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs <;> omega
    refine ⟨hsum_univ ▸ hle, fun heq => ?_⟩
    by_contra hne
    have hex_not : ∃ j : Fin n, j ∉ X := by
      by_contra hall; push Not at hall
      exact hne (Finset.eq_univ_iff_forall.mpr hall)
    rcases hex_not with ⟨j₀, hj₀⟩
    have hstrict : weightedThresholdSum p (setToBits X) <
        ∑ j : Fin n, (if j.val < p - 1 then 1 else 2) := by
      dsimp only [weightedThresholdSum]
      refine Finset.sum_lt_sum (fun j _ => by split_ifs <;> omega)
        ⟨j₀, Finset.mem_univ j₀, ?_⟩
      simp only [setToBits, decide_eq_true_eq, hj₀, ↓reduceIte]
      split_ifs <;> omega
    omega
  -- Show `f * g` vanishes on every nonempty `X : Finset (Fin n)`:
  have hfg_van : ∀ X : Finset (Fin n), X.Nonempty →
      eval (indicatorVec (R := ZMod p) X) (f * g) = 0 := by
    intro X hX
    rw [map_mul]
    set Lval := weightedThresholdSum p (setToBits X)
    have hL_pos : 0 < Lval := by
      rcases hX with ⟨a, haX⟩
      have hterm : 1 ≤ if setToBits X a = true then (if a.val < p - 1 then 1 else 2) else 0 := by
        simp only [setToBits, decide_eq_true_eq, haX, ↓reduceIte]; split_ifs <;> omega
      exact lt_of_lt_of_le (by omega)
        (Finset.single_le_sum
          (f := fun j => if setToBits X j = true then (if j.val < p - 1 then 1 else 2) else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
    by_cases hLp : Lval = p
    · -- Show `eval (indicatorVec X) f = 0`!
      have hX_le : X.card ≤ p - 1 := by
        by_contra hgt
        push Not at hgt
        -- At most `p - 1` elements have `j.val < p - 1`, so some `j ∈ X` has `j.val ≥ p - 1`.
        let X1 := X.filter (fun j : Fin n => j.val < p - 1)
        let X2 := X.filter (fun j : Fin n => p - 1 ≤ j.val)
        have hdisj : Disjoint X1 X2 := by
          rw [Finset.disjoint_left]; intro j h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        have hunion : X1 ∪ X2 = X := by
          ext j; simp only [X1, X2, Finset.mem_union, Finset.mem_filter]
          by_cases hlt : j.val < p - 1
          · have hnot : ¬ (p - 1 ≤ j.val) := by omega
            simp [hlt, hnot]
          · have hge : p - 1 ≤ j.val := by omega
            simp [hlt, hge]
        have hX1_le : X1.card ≤ p - 1 := by
          have hsub : X1.image Fin.val ⊆ Finset.range (p - 1) := by
            intro a ha; rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          calc X1.card = (X1.image Fin.val).card :=
                (Finset.card_image_of_injective _ Fin.val_injective).symm
            _ ≤ (Finset.range (p - 1)).card := Finset.card_le_card hsub
            _ = p - 1 := Finset.card_range _
        have hXcard : X1.card + X2.card = X.card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hL_eq : Lval = X1.card + 2 * X2.card := by
          dsimp only [Lval, weightedThresholdSum]
          rw [← Finset.sum_filter (p := fun j => setToBits X j = true)]
          have hfx : Finset.univ.filter (fun j : Fin n => setToBits X j = true) = X := by
            ext j; simp [setToBits]
          rw [hfx, ← hunion, Finset.sum_union hdisj]
          have hs1 : ∑ j ∈ X1, (if j.val < p - 1 then 1 else 2) = X1.card := by
            calc _ = ∑ _j ∈ X1, 1 :=
                  Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
              _ = X1.card := by simp
          have hs2 : ∑ j ∈ X2, (if j.val < p - 1 then 1 else 2) = 2 * X2.card := by
            calc _ = ∑ _j ∈ X2, 2 := Finset.sum_congr rfl fun j hj => by
                  have hge := (Finset.mem_filter.mp hj).2; split_ifs <;> omega
              _ = 2 * X2.card := by simp [mul_comm]
          rw [hs1, hs2]
        omega
      rcases hX with ⟨a, haX⟩
      let X' := X.erase a
      have hL_X' : weightedThresholdSum p (setToBits X') < p := by
        have hdiff : weightedThresholdSum p (setToBits X) =
            weightedThresholdSum p (setToBits X') + (if a.val < p - 1 then 1 else 2) := by
          dsimp only [weightedThresholdSum]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
              ← Finset.add_sum_erase
                (f := fun j =>
                  if setToBits X' j = true then (if j.val < p - 1 then 1 else 2) else 0)
                _ (Finset.mem_univ a)]
          have hrest : ∑ j ∈ Finset.univ.erase a,
                (if setToBits X j = true then (if j.val < p - 1 then 1 else 2) else 0) =
              ∑ j ∈ Finset.univ.erase a,
                (if setToBits X' j = true then (if j.val < p - 1 then 1 else 2) else 0) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hja : j ≠ a := (Finset.mem_erase.mp hj).1
            simp [setToBits, X', hja]
          rw [hrest]
          have ha_not : a ∉ X' := Finset.notMem_erase a X
          simp only [setToBits, decide_eq_true_eq, haX, ha_not, ↓reduceIte, zero_add]
          omega
        change Lval = _ at hdiff
        split_ifs at hdiff <;> omega
      have hT_X : weightedThresholdFunc p (setToBits X) = true := by
        simp only [weightedThresholdFunc, decide_eq_true_eq]; change p ≤ Lval; omega
      have hT_X' : weightedThresholdFunc p (setToBits X') = false := by
        simp only [weightedThresholdFunc, decide_eq_false_iff_not, not_le]; exact hL_X'
      have hC_ne : C.eval (setToBits X) ≠ C.eval (setToBits X') := by
        rw [hcomp, hcomp, hT_X, hT_X']; decide
      have hex_i :
        ∃ i : Fin k, (C.bottom i).eval (setToBits X) ≠ (C.bottom i).eval (setToBits X') := by
        by_contra hsame; push Not at hsame
        exact hC_ne (congrArg C.top (funext hsame))
      rcases hex_i with ⟨i, hi_ne⟩
      have hcard_X := filter_setToBits (C.bottom i).vars X
      have hcard_X' := filter_setToBits (C.bottom i).vars X'
      have hdiff : ((C.bottom i).vars ∩ X').card ≤ ((C.bottom i).vars ∩ X).card ∧
          ((C.bottom i).vars ∩ X).card ≤ ((C.bottom i).vars ∩ X').card + 1 := by
        have hsub : (C.bottom i).vars ∩ X' ⊆ (C.bottom i).vars ∩ X :=
          Finset.inter_subset_inter_left (Finset.erase_subset a X)
        have hsub2 : (C.bottom i).vars ∩ X ⊆ insert a ((C.bottom i).vars ∩ X') := by
          intro u hu
          simp only [Finset.mem_inter, Finset.mem_insert, X', Finset.mem_erase] at hu ⊢
          by_cases hua : u = a
          · exact Or.inl hua
          · exact Or.inr ⟨hu.1, hua, hu.2⟩
        refine ⟨Finset.card_le_card hsub,
        (Finset.card_le_card hsub2).trans (Finset.card_insert_le _ _)⟩
      have hevX :
          (C.bottom i).eval (setToBits X) = decide (t' i ≤ ((C.bottom i).vars ∩ X).card) := by
        rw [← ThresholdGate.eval_absorbConstants]
        simp only [ThresholdGate.eval, ThresholdGate.absorbConstants, add_zero, hcard_X, t']
      have hevX' :
        (C.bottom i).eval (setToBits X') = decide (t' i ≤ ((C.bottom i).vars ∩ X').card) := by
        rw [← ThresholdGate.eval_absorbConstants]
        simp only [ThresholdGate.eval, ThresholdGate.absorbConstants, add_zero, hcard_X', t']
      rw [hevX, hevX'] at hi_ne
      have hteq : ((C.bottom i).vars ∩ X).card = t' i := by
        by_cases h1 : t' i ≤ ((C.bottom i).vars ∩ X).card
        · have h2 : ¬ (t' i ≤ ((C.bottom i).vars ∩ X').card) := fun h2 => hi_ne (by simp [h1, h2])
          omega
        · have h2 : ¬ (t' i ≤ ((C.bottom i).vars ∩ X').card) := by omega
          exact (hi_ne (by simp [h1, h2])).elim
      have ht_pos : 0 < t' i := by
        by_contra h0
        have hzero : t' i = 0 := by omega
        exact hi_ne (by simp [hzero])
      have ht_lt_p : t' i < p := by
        have hle : ((C.bottom i).vars ∩ X).card ≤ X.card :=
        Finset.card_le_card Finset.inter_subset_right
        omega
      have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht_pos, ht_lt_p⟩
      have hfX : eval (indicatorVec (R := ZMod p) X) f = 0 := by
        simp only [f, map_prod]
        refine Finset.prod_eq_zero hiI ?_
        simp only [map_sub, map_sum, eval_X, eval_C, indicatorVec_apply, Finset.sum_boole]
        have hfilt : (C.bottom i).vars.filter (fun j => j ∈ X) = (C.bottom i).vars ∩ X := by
          ext j; simp
        rw [hfilt, hteq, sub_self]
      rw [hfX, zero_mul]
    · -- Show `eval (indicatorVec X) g = 0`!
      by_cases hL2p : Lval = 2 * p
      · have hXuniv : X = Finset.univ := (hLmax X).2 hL2p
        have hgX : eval (indicatorVec (R := ZMod p) X) g = 0 := by
          simp only [g, map_mul, map_sub, map_one, eval_X, indicatorVec_apply, hXuniv,
            Finset.mem_univ, ↓reduceIte, sub_self, zero_mul]
        rw [hgX, mul_zero]
      · have hL_le : Lval ≤ 2 * p := (hLmax X).1
        have hmod_ne : Lval % p ≠ 0 := by
          intro h0
          obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
          have hq_ne0 : q ≠ 0 := fun h => by subst h; omega
          have hq_ne1 : q ≠ 1 := fun h => by subst h; omega
          have hq_lt3 : q < 3 := by
            by_contra hq3
            have : 3 * p ≤ p * q := by
              rw [Nat.mul_comm p q]; exact Nat.mul_le_mul_right p (by omega)
            omega
          have hq2 : q = 2 := by omega
          subst hq2; omega
        have hmod_mem : Lval % p ∈ Finset.Ico 1 p := by
          rw [Finset.mem_Ico]
          exact ⟨Nat.pos_of_ne_zero hmod_ne, Nat.mod_lt _ hp.pos⟩
        have hgX : eval (indicatorVec (R := ZMod p) X) g = 0 := by
          simp only [g, map_mul, map_prod]
          rw [Finset.prod_eq_zero hmod_mem, mul_zero]
          rw [map_sub, eval_C, hLeval X]
          change ((Lval % p : ℕ) : ZMod p) - (Lval : ZMod p) = 0
          rw [ZMod.natCast_mod, sub_self]
        rw [hgX, mul_zero]
  have hdeg_fg : n ≤ (f * g).totalDegree := by
    simpa using card_le_totalDegree_of_eval_indicator_zero hfg0 hfg_van
  have hmul_deg : (f * g).totalDegree ≤ f.totalDegree + g.totalDegree := totalDegree_mul f g
  omega

end WeightedThresholdTheorem12

end Papers.lipics_icalp_2019_72

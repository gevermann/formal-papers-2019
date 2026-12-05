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

public import CslibFrontier.Computability.DecisionTree.Switching
public import PaperLib.Computability.Circuit.SmolenskyLowerBound
public import Papers.lipics_ccc_2019_23.Defs
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2 (Part 1): Sharp Håstad Switching Lemma and Balanced Restrictions

Formalizes the sharp `(7 p k)^t` Håstad Switching Lemma for $k$-DNFs and $k$-CNFs (Lemma 22),
its extension to balanced random restrictions (Corollary 23), the two-step balanced restriction
composition identity, and the decision-tree-to-multilinear-polynomial degree lemma for
Oliveira–Santhanam–Srinivasan (CCC 2019) under standard Lean axioms.

## Main results

* `decisionTreeToPoly`, `exists_multilinear_poly_of_complexity_le`: any Boolean function of
  decision tree complexity `≤ t` is computed by a multilinear polynomial over `𝔽₂` of degree `≤ t`.
* `lemma22_dnf`, `lemma22_cnf`: sharp `(7 p k)^t` Håstad Switching Lemma for $k$-DNF and $k$-CNF.
* `card_balancedWithFree`, `corollary23_dnf`, `corollary23_cnf`: balanced restriction counting
  formula and Balanced Switching Lemma with `2 √n * (7 p k)^t` bound.
* `balancedWithFreeProb_compose`: exact two-step balanced restriction composition identity.
-/

public section

namespace Papers.lipics_ccc_2019_23

open Finset PaperLib.BooleanCube
open Cslib (BitString BooleanFunction DecisionTree)
open Cslib.BitString (PartialAssignment bitVal)
open Cslib.Logic.PL

/-! ### Decision trees to multilinear polynomials over `𝔽₂` -/

/-- Convert a Boolean decision tree over `Fin n` into a polynomial over `ZMod 2`. -/
noncomputable def decisionTreeToPoly {n : ℕ} :
    DecisionTree (Fin n) Bool → MvPolynomial (Fin n) (ZMod 2)
  | .leaf b => MvPolynomial.C (bitVal (ZMod 2) b)
  | .node i t₀ t₁ =>
    (1 - MvPolynomial.X i) * decisionTreeToPoly t₀ +
      MvPolynomial.X i * decisionTreeToPoly t₁

theorem totalDegree_decisionTreeToPoly_le {n : ℕ} (t : DecisionTree (Fin n) Bool) :
    (decisionTreeToPoly t).totalDegree ≤ t.depth := by
  induction t with
  | leaf b => simp [decisionTreeToPoly]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [decisionTreeToPoly, DecisionTree.depth_node]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 : (1 - (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_sub _ _).trans
          (max_le (by simp) (MvPolynomial.totalDegree_X_le i))
      omega
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hX : (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)).totalDegree ≤ 1 :=
        MvPolynomial.totalDegree_X_le i
      omega

theorem evalBitString_decisionTreeToPoly {n : ℕ} (t : DecisionTree (Fin n) Bool)
    (x : BitString n) :
    evalBitString (decisionTreeToPoly t) x = bitVal (ZMod 2) (t.eval x) := by
  induction t with
  | leaf b => simp [decisionTreeToPoly]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [decisionTreeToPoly, DecisionTree.eval_node, evalBitString_add, evalBitString_mul,
      evalBitString_sub, evalBitString_one, evalBitString_X, ih₀, ih₁]
    cases x i <;> simp [bitVal]

/-- Any Boolean function of decision tree complexity at most `t` is computed everywhere by a
multilinear polynomial over `𝔽₂` of total degree at most `t`. -/
theorem exists_multilinear_poly_of_complexity_le {n t : ℕ} {f : BooleanFunction n}
    (hf : DecisionTree.complexity f ≤ t) :
    ∃ Q : MvPolynomial (Fin n) (ZMod 2),
      Q ∈ MvPolynomial.restrictDegree (Fin n) (ZMod 2) 1 ∧
      Q.totalDegree ≤ t ∧
      ∀ x : BitString n, evalBitString Q x = bitVal (ZMod 2) (f x) := by
  obtain ⟨tr, hcomp, hdep⟩ := DecisionTree.complexity_le_iff.mp hf
  refine ⟨multilinearize (decisionTreeToPoly tr), multilinearize_mem_restrictDegree _,
    (totalDegree_multilinearize_le _).trans ((totalDegree_decisionTreeToPoly_le tr).trans hdep),
    fun x ↦ ?_⟩
  rw [evalBitString_multilinearize, evalBitString_decisionTreeToPoly, hcomp x]

theorem twoSidedProbDegree_le_of_complexity_le {n t : ℕ} {ε₀ ε₁ : ℝ} (h₀ : 0 ≤ ε₀) (h₁ : 0 ≤ ε₁)
    {f : BooleanFunction n} (hf : DecisionTree.complexity f ≤ t) :
    twoSidedProbDegree ε₀ ε₁ f ≤ t := by
  obtain ⟨Q, hmlin, hdeg, heval⟩ := exists_multilinear_poly_of_complexity_le hf
  let P : ProbPoly (ZMod 2) n := ProbPoly.ofUniform (fun _ : Unit ↦ Q)
  refine twoSidedProbDegree_le_of_approximates (P := P) ?_ ?_
  · exact ProbPoly.degree_ofUniform_le _ fun _ ↦ hdeg
  · have herr : ∀ {ε : ℝ}, 0 ≤ ε → ∀ x : BitString n, P.errorProb f x ≤ ε := by
      intro ε hε x
      change P.prob (fun Q' ↦ evalBitString Q' x ≠ bitVal (ZMod 2) (f x)) ≤ ε
      rw [ProbPoly.prob_ofUniform]
      have hemp : univ.filter (fun _ : Unit ↦ evalBitString Q x ≠ bitVal (ZMod 2) (f x)) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro _ hu; exact (mem_filter.mp hu).2 (heval x)
      simp [hemp, hε]
    refine ⟨fun R hR ↦ ?_, fun x _ ↦ herr h₀ x, fun x _ ↦ herr h₁ x⟩
    obtain ⟨_, rfl⟩ := ProbPoly.mem_support_ofUniform hR
    exact hmlin

theorem complexity_not {ι : Type*} [Finite ι] (f : (ι → Bool) → Bool) :
    DecisionTree.complexity (fun x ↦ !(f x)) = DecisionTree.complexity f := by
  have hle : ∀ g : (ι → Bool) → Bool,
      DecisionTree.complexity (fun x ↦ !(g x)) ≤ DecisionTree.complexity g := by
    intro g
    obtain ⟨tr, hcomp, hdep⟩ := DecisionTree.exists_computes_depth_eq_complexity g
    refine DecisionTree.complexity_le_iff.mpr ⟨tr.map (!·), fun x ↦ ?_, ?_⟩
    · simp [hcomp x]
    · simp [hdep]
  refine le_antisymm (hle f) ?_
  simpa [Bool.not_not] using hle (fun x ↦ !(f x))

/-! ### Sharp `(3k)^s` block-subset code counting for `DNF.encode` -/

private def mkBlock {k : ℕ} (S T : Finset (Fin k)) : List (ℕ × Bool × Bool) :=
  let L := S.sort (· ≤ ·)
  L.mapIdx fun idx i ↦ (i.val, decide (i ∈ T), decide (idx + 1 = L.length))

private noncomputable def validBlock (k m : ℕ) : Finset (List (ℕ × Bool × Bool)) :=
  ((univ : Finset (Fin k)).powersetCard m).biUnion fun S ↦ S.powerset.image (mkBlock S)

private noncomputable def validCodes (k : ℕ) : ℕ → Finset (List (ℕ × Bool × Bool))
  | 0 => {[]}
  | s + 1 =>
    (Finset.Icc 1 (min k (s + 1))).attach.biUnion fun ⟨m, hm⟩ ↦
      have _hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      ((validBlock k m) ×ˢ validCodes k (s + 1 - m)).image fun p ↦ p.1 ++ p.2
termination_by s => s

private lemma validCodes_zero (k : ℕ) : validCodes k 0 = {[]} := by
  rw [validCodes]

private lemma validCodes_succ (k s : ℕ) :
    validCodes k (s + 1) =
      (Finset.Icc 1 (min k (s + 1))).biUnion fun m ↦
        ((validBlock k m) ×ˢ validCodes k (s + 1 - m)).image fun p ↦ p.1 ++ p.2 := by
  rw [validCodes]
  ext c
  simp only [mem_biUnion, mem_attach, true_and, Subtype.exists, exists_prop]

private lemma card_validBlock_le (k m : ℕ) : #(validBlock k m) ≤ k.choose m * 2 ^ m := by
  classical
  refine card_biUnion_le.trans ?_
  calc ∑ S ∈ (univ : Finset (Fin k)).powersetCard m, #(S.powerset.image (mkBlock S))
      ≤ ∑ S ∈ (univ : Finset (Fin k)).powersetCard m, #S.powerset :=
        sum_le_sum fun _ _ ↦ card_image_le
    _ = ∑ _S ∈ (univ : Finset (Fin k)).powersetCard m, 2 ^ m :=
        sum_congr rfl fun S hS ↦ by rw [card_powerset, (mem_powersetCard.mp hS).2]
    _ = k.choose m * 2 ^ m := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

private lemma exp_two_thirds_lt_two : Real.exp (2 / 3 : ℝ) < 2 := by
  have hpow : Real.exp (2 / 3 : ℝ) ^ 3 < (2 : ℝ) ^ 3 := by
    rw [← Real.exp_nat_mul]
    have hexp2 : Real.exp ((3 : ℕ) * (2 / 3 : ℝ)) = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have hsq : Real.exp 1 ^ 2 < (2.72 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    rw [hexp2]
    linarith [show (2.72 : ℝ) ^ 2 = 7.3984 by norm_num, show (2 : ℝ) ^ 3 = 8 by norm_num]
  by_contra hge
  push Not at hge
  exact absurd (pow_le_pow_left₀ (by norm_num) hge 3) hpow.not_ge

private lemma sum_choose_two_div_three_k_lt_one {k : ℕ} (hk : 1 ≤ k) :
    ∑ m ∈ Finset.Icc 1 k, (k.choose m : ℝ) * (2 / (3 * (k : ℝ))) ^ m < 1 := by
  set z : ℝ := 2 / (3 * (k : ℝ))
  have _hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hz_nn : 0 ≤ z := by positivity
  have hbin : ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * z ^ m = (1 + z) ^ k := by
    have h := (add_pow z 1 k).symm
    simp only [one_pow, mul_one, add_comm] at h
    convert h using 2 with m
    ring
  have hsplit : ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * z ^ m =
      1 + ∑ m ∈ Finset.Icc 1 k, (k.choose m : ℝ) * z ^ m := by
    rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, add_comm]
    congr 1
    refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_range] at hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a _ b _ hab; omega
    · intro b hb; rw [Finset.mem_Icc] at hb
      exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m _; rfl
  have hexp_le : (1 + z) ^ k ≤ Real.exp (2 / 3 : ℝ) := by
    have h1z : 1 + z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
    calc (1 + z) ^ k ≤ Real.exp z ^ k := pow_le_pow_left₀ (by linarith) h1z k
      _ = Real.exp ((k : ℝ) * z) := (Real.exp_nat_mul z k).symm
      _ = Real.exp (2 / 3 : ℝ) := by congr 1; dsimp only [z]; field_simp
  linarith [exp_two_thirds_lt_two]

private lemma card_validCodes_le {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    #(validCodes k s) ≤ (3 * k) ^ s := by
  refine Nat.strongRecOn (motive := fun s ↦ #(validCodes k s) ≤ (3 * k) ^ s) s fun s ih ↦ ?_
  cases s with
  | zero => rw [validCodes_zero]; simp
  | succ s =>
    rw [validCodes_succ]
    have hcard : #((Finset.Icc 1 (min k (s + 1))).biUnion fun m ↦
        ((validBlock k m) ×ˢ validCodes k (s + 1 - m)).image fun p ↦ p.1 ++ p.2) ≤
        ∑ m ∈ Finset.Icc 1 (min k (s + 1)), k.choose m * 2 ^ m * (3 * k) ^ (s + 1 - m) := by
      refine card_biUnion_le.trans (sum_le_sum fun m hm ↦ ?_)
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      refine card_image_le.trans ?_
      rw [card_product]
      exact Nat.mul_le_mul (card_validBlock_le k m) (ih (s + 1 - m) (by omega))
    have hreal : (∑ m ∈ Finset.Icc 1 (min k (s + 1)),
        (k.choose m : ℝ) * 2 ^ m * (3 * (k : ℝ)) ^ (s + 1 - m)) ≤
        (3 * (k : ℝ)) ^ (s + 1) := by
      have _hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hterm : ∀ m ∈ Finset.Icc 1 (min k (s + 1)),
          (k.choose m : ℝ) * 2 ^ m * (3 * (k : ℝ)) ^ (s + 1 - m) =
          (3 * (k : ℝ)) ^ (s + 1) * ((k.choose m : ℝ) * (2 / (3 * (k : ℝ))) ^ m) := by
        intro m hm
        have hms : m ≤ s + 1 := (Finset.mem_Icc.mp hm).2.trans (min_le_right _ _)
        have hpow : (3 * (k : ℝ)) ^ (s + 1) =
            (3 * (k : ℝ)) ^ m * (3 * (k : ℝ)) ^ (s + 1 - m) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, div_pow]
        have hne : (3 * (k : ℝ)) ^ m ≠ 0 := by positivity
        field_simp
      rw [sum_congr rfl hterm, ← mul_sum]
      have hsub : Finset.Icc 1 (min k (s + 1)) ⊆ Finset.Icc 1 k :=
        Finset.Icc_subset_Icc_right (min_le_left _ _)
      have hsum_le : ∑ m ∈ Finset.Icc 1 (min k (s + 1)),
          (k.choose m : ℝ) * (2 / (3 * (k : ℝ))) ^ m ≤ 1 :=
        (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
          (sum_choose_two_div_three_k_lt_one hk).le
      exact mul_le_of_le_one_right (by positivity) hsum_le
    have hnat : ∑ m ∈ Finset.Icc 1 (min k (s + 1)),
        k.choose m * 2 ^ m * (3 * k) ^ (s + 1 - m) ≤ (3 * k) ^ (s + 1) := by
      exact_mod_cast hreal
    exact hcard.trans hnat

/-! ### Connecting `DNF.encode` to `validCodes` -/

private lemma pairwise_lt_map_idxOf_of_sublist {α : Type*} [DecidableEq α]
    {L W : List α} (hnd : L.Nodup) (hsub : List.Sublist W L) :
    (W.map L.idxOf).Pairwise (· < ·) := by
  induction L generalizing W with
  | nil =>
    cases List.sublist_nil.mp hsub
    simp
  | cons a L ih =>
    rw [List.nodup_cons] at hnd
    cases hsub with
    | cons _ hsub' =>
      have hmem : ∀ w ∈ W, w ∈ L := fun w hw ↦ hsub'.subset hw
      have hne : ∀ w ∈ W, w ≠ a := fun w hw hwa ↦ hnd.1 (hwa ▸ hmem w hw)
      have hmap : W.map (a :: L).idxOf = (W.map L.idxOf).map (· + 1) := by
        rw [List.map_map]
        refine List.map_congr_left fun w hw ↦ ?_
        simp [List.idxOf_cons_ne _ (hne w hw).symm]
      rw [hmap, List.pairwise_map]
      exact (ih hnd.2 hsub').imp (fun h ↦ by omega)
    | cons_cons _ hsub' =>
      rename_i W'
      have hmem : ∀ w ∈ W', w ∈ L := fun w hw ↦ hsub'.subset hw
      have hne : ∀ w ∈ W', w ≠ a := fun w hw hwa ↦ hnd.1 (hwa ▸ hmem w hw)
      have hmap : W'.map (a :: L).idxOf = (W'.map L.idxOf).map (· + 1) := by
        rw [List.map_map]
        refine List.map_congr_left fun w hw ↦ ?_
        simp [List.idxOf_cons_ne _ (hne w hw).symm]
      rw [List.map_cons, List.idxOf_cons_self, List.pairwise_cons, hmap, List.pairwise_map]
      refine ⟨fun m hm ↦ ?_, (ih hnd.2 hsub').imp (fun h ↦ by omega)⟩
      rcases List.mem_map.mp hm with ⟨m', _, rfl⟩
      omega

private lemma stageCode_mem_validBlock {ι : Type*} [DecidableEq ι] {k : ℕ}
    (t : Term ι) (htk : t.length ≤ k) (hnd : (t.map Prod.fst).Nodup)
    (x : ι → Bool) {W : List ι} (hsub : List.Sublist W (t.map Prod.fst)) (_hne : W ≠ []) :
    t.stageCode x W ∈ validBlock k W.length := by
  classical
  let L := t.map Prod.fst
  have hmemL : ∀ v ∈ W, v ∈ L := fun v hv ↦ hsub.subset hv
  have hlt : ∀ v ∈ W, L.idxOf v < k := fun v hv ↦
    (List.idxOf_lt_length_iff.mpr (hmemL v hv)).trans_le (by simpa [L] using htk)
  let M : List (Fin k) := W.attach.map fun ⟨v, hv⟩ ↦ ⟨L.idxOf v, hlt v hv⟩
  have hM_val : M.map Fin.val = W.map L.idxOf := by
    simp [M, List.map_map, Function.comp_def]
  have hM_pw : M.Pairwise (· < ·) := by
    have hpw := pairwise_lt_map_idxOf_of_sublist hnd hsub
    rw [← hM_val, List.pairwise_map] at hpw
    exact hpw.imp fun h ↦ h
  let S : Finset (Fin k) := M.toFinset
  have hS_sort : S.sort (· ≤ ·) = M := by
    refine List.Perm.eq_of_pairwise ?_ (S.pairwise_sort (· ≤ ·)) (hM_pw.imp fun h ↦ h.le) ?_
    · intro a b _ _ hab hba; exact le_antisymm hab hba
    · exact (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hM_pw.nodup).mpr fun a ↦ by
        simp [S]
  have hS_card : #S = W.length := by
    rw [← S.length_sort (· ≤ ·), hS_sort]
    simp [M]
  let T : Finset (Fin k) := S.filter fun i ↦ ∃ v ∈ W, L.idxOf v = i.val ∧ x v = true
  have hmk : mkBlock S T = t.stageCode x W := by
    rw [mkBlock, hS_sort]
    have hlen : M.length = W.length := by simp [M]
    have hlen_stage : (t.stageCode x W).length = W.length := Term.length_stageCode x W
    refine List.ext_get (by simp [hlen, hlen_stage]) fun idx h1 h2 ↦ ?_
    simp only [List.get_eq_getElem, List.getElem_mapIdx, M, List.getElem_map,
      List.getElem_attach]
    have hidxW : idx < W.length := by simpa [hlen] using h1
    have hsc : (t.stageCode x W)[idx] =
        (L.idxOf W[idx], x W[idx], decide (idx + 1 = W.length)) := by
      have hgen : ∀ (W₀ : List ι) (idx₀ : ℕ) (h₀ : idx₀ < W₀.length),
          (t.stageCode x W₀)[idx₀]'(by simp [h₀]) =
            (L.idxOf W₀[idx₀], x W₀[idx₀], decide (idx₀ + 1 = W₀.length)) := by
        intro W₀
        induction W₀ with
        | nil => intro _ h₀; simp at h₀
        | cons v W' ih =>
          intro idx₀ h₀
          cases idx₀ with
          | zero =>
            simp only [Term.stageCode, List.getElem_cons_zero, List.length_cons]
            cases W' <;> simp [L]
          | succ idx' =>
            simp only [Term.stageCode, List.getElem_cons_succ, List.length_cons]
            rw [ih idx' (by simp at h₀; omega)]
            simp [Nat.add_right_cancel_iff]
      exact hgen W idx hidxW
    rw [hsc]
    have hmemW : W[idx] ∈ W := List.getElem_mem hidxW
    have hmemS : (⟨L.idxOf W[idx], hlt W[idx] hmemW⟩ : Fin k) ∈ S := by
      simp only [S, M, List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      exact ⟨W[idx], hmemW, rfl⟩
    have hdec : decide ((⟨L.idxOf W[idx], hlt W[idx] hmemW⟩ : Fin k) ∈ T) = x W[idx] := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      simp only [T, Finset.mem_filter, hmemS, true_and]
      constructor
      · rintro ⟨w, hw, hidx_eq, hxw⟩
        have hinj : L.idxOf w = L.idxOf W[idx] → w = W[idx] := by
          intro heq
          have hwL := List.idxOf_lt_length_iff.mpr (hmemL w hw)
          have hWL := List.idxOf_lt_length_iff.mpr (hmemL W[idx] hmemW)
          rw [← List.getElem_idxOf hwL, ← List.getElem_idxOf hWL]
          congr 1
        rwa [← hinj hidx_eq]
      · intro hx; exact ⟨W[idx], hmemW, rfl, hx⟩
    have hdec2 : decide (idx + 1 = M.length) = decide (idx + 1 = W.length) := by rw [hlen]
    simp only [hdec]
    exact congrArg (fun b ↦ (L.idxOf W[idx], x W[idx], b)) hdec2
  rw [validBlock]
  refine Finset.mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hS_card⟩,
    mem_image.mpr ⟨T, mem_powerset.mpr (filter_subset _ _), hmk⟩⟩

private lemma queried_sublist_firstTerm {ι : Type*} (F : DNF ι) (ρ : PartialAssignment ι)
    {t : Term ι} (ht : F.firstTerm ρ = some t) :
    List.Sublist (F.queried ρ) (t.map Prod.fst) := by
  rw [DNF.queried, ht, Option.map_some, Option.getD_some, Term.freeVars]
  exact List.filter_sublist.map Prod.fst

private lemma encode_mem_validCodes {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {F : DNF ι} (hk : ∀ t ∈ F, t.length ≤ k) (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup)
    (s : ℕ) (ρ : PartialAssignment ι) (x : ι → Bool) (hs : s ≤ F.pathLength ρ x) :
    (F.encode s ρ x).2 ∈ validCodes k s := by
  by_cases hs0 : s = 0
  · subst hs0
    have hlen : (F.encode 0 ρ x).2.length = 0 := by
      by_cases hq : F.queried ρ = []
      · simp [DNF.encode, hq]
      · simp [DNF.encode, hq]
    rw [List.length_eq_zero_iff.mp hlen, validCodes_zero]
    exact mem_singleton_self _
  · obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0
    by_cases hq : F.queried ρ = []
    · rw [DNF.pathLength] at hs
      simp only [hq, ↓reduceDIte] at hs
      omega
    · have hfirst : ∃ t, F.firstTerm ρ = some t := by
        cases hf : F.firstTerm ρ with
        | none => simp [DNF.queried, hf] at hq
        | some t => exact ⟨t, rfl⟩
      obtain ⟨t, ht⟩ := hfirst
      have htF : t ∈ F := List.mem_of_find?_eq_some ht
      have hsub := queried_sublist_firstTerm F ρ ht
      have hlen_le : (F.queried ρ).length ≤ k :=
        (hsub.length_le.trans (by simp)).trans (hk t htF)
      by_cases hsV : s' + 1 ≤ (F.queried ρ).length
      · rw [DNF.encode]
        simp only [hq, ↓reduceDIte, hsV, ↓reduceIte, ht, Option.getD_some]
        have hWsub : List.Sublist ((F.queried ρ).take (s' + 1)) (t.map Prod.fst) :=
          (List.take_sublist _ _).trans hsub
        have hWlen : ((F.queried ρ).take (s' + 1)).length = s' + 1 := by simp [hsV]
        have hWne : (F.queried ρ).take (s' + 1) ≠ [] := by
          intro he; have := congrArg List.length he; simp [hWlen] at this
        have hblk := stageCode_mem_validBlock t (hk t htF) (hnd t htF) x hWsub hWne
        rw [hWlen] at hblk
        rw [validCodes_succ]
        refine Finset.mem_biUnion.mpr ⟨s' + 1,
          Finset.mem_Icc.mpr ⟨by omega, le_min (hsV.trans hlen_le) le_rfl⟩,
          mem_image.mpr ⟨(t.stageCode x ((F.queried ρ).take (s' + 1)), []),
            mem_product.mpr ⟨hblk, ?_⟩, List.append_nil _⟩⟩
        rw [Nat.sub_self, validCodes_zero]; exact mem_singleton_self _
      · push Not at hsV
        rw [DNF.encode]
        simp only [hq, ↓reduceDIte, show ¬(s' + 1 ≤ (F.queried ρ).length) by omega, ↓reduceIte,
          ht, Option.getD_some]
        have hqlen_pos : 0 < (F.queried ρ).length := List.length_pos_of_ne_nil hq
        have hpath : s' + 1 - (F.queried ρ).length ≤
            F.pathLength (ρ.assign (F.queried ρ).toFinset x) x := by
          rw [DNF.pathLength] at hs
          simp only [hq, ↓reduceDIte] at hs
          omega
        have hrec := encode_mem_validCodes hk hnd (s' + 1 - (F.queried ρ).length)
          (ρ.assign (F.queried ρ).toFinset x) x hpath
        have hblk := stageCode_mem_validBlock t (hk t htF) (hnd t htF) x hsub hq
        rw [validCodes_succ]
        refine Finset.mem_biUnion.mpr ⟨(F.queried ρ).length,
          Finset.mem_Icc.mpr ⟨hqlen_pos, le_min hlen_le (by omega)⟩,
          mem_image.mpr ⟨(_, _), mem_product.mpr ⟨hblk, hrec⟩, rfl⟩⟩
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq x

private lemma pathLength_le_card_free {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : DNF ι} (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup)
    (ρ : PartialAssignment ι) (x : ι → Bool) :
    F.pathLength ρ x ≤ #ρ.free := by
  by_cases hq : F.queried ρ = []
  · rw [DNF.pathLength]; simp only [hq, ↓reduceDIte]; exact Nat.zero_le _
  · have hfirst : ∃ t, F.firstTerm ρ = some t := by
      cases hf : F.firstTerm ρ with
      | none => simp [DNF.queried, hf] at hq
      | some t => exact ⟨t, rfl⟩
    obtain ⟨t, ht⟩ := hfirst
    have hndq : (F.queried ρ).Nodup :=
      (queried_sublist_firstTerm F ρ ht).nodup (hnd t (List.mem_of_find?_eq_some ht))
    have hlen : (F.queried ρ).length ≤ #ρ.free := by
      rw [← List.toFinset_card_of_nodup hndq]
      exact Finset.card_le_card DNF.toFinset_queried_subset_free
    have hrec := pathLength_le_card_free hnd (ρ.assign (F.queried ρ).toFinset x) x
    rw [PartialAssignment.free_assign, card_sdiff_of_subset DNF.toFinset_queried_subset_free,
      List.toFinset_card_of_nodup hndq] at hrec
    rw [DNF.pathLength]; simp only [hq, ↓reduceDIte]
    have : F.pathLength (ρ.assign (F.queried ρ).toFinset x) x ≤ #ρ.free - (F.queried ρ).length :=
      hrec
    omega
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq x

private lemma card_free_encode_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : DNF ι} (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup)
    (ρ : PartialAssignment ι) (s : ℕ) (x : ι → Bool) (hs : s ≤ F.pathLength ρ x) :
    #(F.encode s ρ x).1.free = #ρ.free - s := by
  by_cases hq : F.queried ρ = []
  · rw [DNF.pathLength] at hs
    simp only [hq, ↓reduceDIte] at hs
    have hs0 : s = 0 := Nat.le_zero.mp hs
    subst hs0
    rw [DNF.encode]; simp [hq]
  · have hfirst : ∃ t, F.firstTerm ρ = some t := by
      cases hf : F.firstTerm ρ with
      | none => simp [DNF.queried, hf] at hq
      | some t => exact ⟨t, rfl⟩
    obtain ⟨t, ht⟩ := hfirst
    have hndq : (F.queried ρ).Nodup :=
      (queried_sublist_firstTerm F ρ ht).nodup (hnd t (List.mem_of_find?_eq_some ht))
    have hsub_free : (F.queried ρ).toFinset ⊆ ρ.free := DNF.toFinset_queried_subset_free
    by_cases hsV : s ≤ (F.queried ρ).length
    · rw [DNF.encode]
      simp only [hq, ↓reduceDIte, hsV, ↓reduceIte, PartialAssignment.free_assign]
      have htake_sub : ((F.queried ρ).take s).toFinset ⊆ ρ.free :=
        fun v hv ↦ hsub_free (List.mem_toFinset.mpr
          (List.mem_of_mem_take (List.mem_toFinset.mp hv)))
      rw [card_sdiff_of_subset htake_sub,
        List.toFinset_card_of_nodup ((List.take_sublist _ _).nodup hndq),
        List.length_take, min_eq_left hsV]
    · push Not at hsV
      rw [DNF.encode]
      simp only [hq, ↓reduceDIte, show ¬(s ≤ (F.queried ρ).length) by omega, ↓reduceIte,
        PartialAssignment.free_assign]
      have hpath : s - (F.queried ρ).length ≤
          F.pathLength (ρ.assign (F.queried ρ).toFinset x) x := by
        rw [DNF.pathLength] at hs
        simp only [hq, ↓reduceDIte] at hs
        omega
      have hrec := card_free_encode_local hnd (ρ.assign (F.queried ρ).toFinset x)
        (s - (F.queried ρ).length) x hpath
      have hdisj : Disjoint
          (F.encode (s - (F.queried ρ).length) (ρ.assign (F.queried ρ).toFinset x) x).1.free
          (F.queried ρ).toFinset := by
        rw [Finset.disjoint_left]
        intro i hi hiq
        have hnone := PartialAssignment.mem_free.mp hi
        have hex : (F.encode (s - (F.queried ρ).length)
            (ρ.assign (F.queried ρ).toFinset x) x).1.Extends
            (ρ.assign (F.queried ρ).toFinset x) := by
          have hall : ∀ m (s₀ : ℕ) (ρ₀ : PartialAssignment ι), #ρ₀.free = m →
              (F.encode s₀ ρ₀ x).1.Extends ρ₀ := by
            intro m
            refine Nat.strongRecOn m fun m ih s₀ ρ₀ hm ↦ ?_
            by_cases hq0 : F.queried ρ₀ = []
            · rw [DNF.encode]; simp only [hq0, ↓reduceDIte]; exact PartialAssignment.Extends.refl ρ₀
            · by_cases hs0 : s₀ ≤ (F.queried ρ₀).length
              · rw [DNF.encode]; simp only [hq0, ↓reduceDIte, hs0, ↓reduceIte]
                exact PartialAssignment.extends_assign (fun v hv ↦
                  DNF.toFinset_queried_subset_free
                    (List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hv)))) _
              · rw [DNF.encode]; simp only [hq0, ↓reduceDIte, hs0, ↓reduceIte]
                have hlt := DNF.card_free_assign_lt hq0 x
                have h1 := ih _ (hm ▸ hlt) (s₀ - (F.queried ρ₀).length) _ rfl
                intro i b hi0
                have hiq0 : i ∉ (F.queried ρ₀).toFinset := fun him ↦ by
                  have hfr := DNF.free_of_mem_queried (List.mem_toFinset.mp him)
                  rw [hfr] at hi0; cases hi0
                rw [PartialAssignment.assign_of_notMem hiq0]
                exact h1 i b (by simp [hiq0, hi0])
          exact hall _ _ _ rfl
        have hsome := hex i (x i) (PartialAssignment.assign_of_mem hiq x)
        rw [hnone] at hsome; cases hsome
      rw [sdiff_eq_self_of_disjoint hdisj, hrec, PartialAssignment.free_assign,
        card_sdiff_of_subset hsub_free, List.toFinset_card_of_nodup hndq]
      have _hle : (F.queried ρ).length ≤ #ρ.free := by
        rw [← List.toFinset_card_of_nodup hndq]; exact card_le_card hsub_free
      omega
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq x

private lemma card_switching_sharp_le {n k : ℕ} (hk : 1 ≤ k) {F : DNF (Fin n)}
    (hlen : ∀ t ∈ F, t.length ≤ k) (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup) (ℓ s : ℕ) :
    #((PartialAssignment.withFree (Fin n) ℓ).filter fun ρ ↦
        s ≤ DecisionTree.complexity fun x ↦ DNF.eval (ρ.fill x) F) ≤
      #(PartialAssignment.withFree (Fin n) (ℓ - s)) * (3 * k) ^ s := by
  have hsub_path :
      (PartialAssignment.withFree (Fin n) ℓ).filter (fun ρ ↦
        s ≤ DecisionTree.complexity fun x ↦ DNF.eval (ρ.fill x) F) ⊆
      (PartialAssignment.withFree (Fin n) ℓ).filter (fun ρ ↦ ∃ x, s ≤ F.pathLength ρ x) := by
    intro ρ hρ
    rw [mem_filter] at hρ ⊢
    refine ⟨hρ.1, ?_⟩
    by_contra! hlt
    exact hρ.2.not_gt (DNF.complexity_lt_of_forall_pathLength_lt hlt)
  refine (card_le_card hsub_path).trans ?_
  by_cases hsl : ℓ < s
  · have hemp : (PartialAssignment.withFree (Fin n) ℓ).filter
        (fun ρ ↦ ∃ x, s ≤ F.pathLength ρ x) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro ρ hρ
      rw [mem_filter, PartialAssignment.mem_withFree] at hρ
      obtain ⟨x, hx⟩ := hρ.2
      have hle := pathLength_le_card_free hnd ρ x
      omega
    rw [hemp, card_empty]; exact Nat.zero_le _
  · have hcov : (PartialAssignment.withFree (Fin n) ℓ).filter
        (fun ρ ↦ ∃ x, s ≤ F.pathLength ρ x) ⊆
        ((PartialAssignment.withFree (Fin n) (ℓ - s) ×ˢ validCodes k s).image
          fun p ↦ F.decode p.1 p.2) := by
      intro ρ hρ
      obtain ⟨hρw, x, hx⟩ := mem_filter.mp hρ
      obtain ⟨_, hcard⟩ := PartialAssignment.mem_extensions.mp hρw
      refine mem_image.mpr ⟨F.encode s ρ x, mem_product.mpr ⟨?_, ?_⟩, DNF.decode_encode hnd hx⟩
      · refine PartialAssignment.mem_extensions.mpr ⟨PartialAssignment.extends_empty _, ?_⟩
        rw [card_free_encode_local hnd ρ s x hx, hcard]
      · exact encode_mem_validCodes hlen hnd s ρ x hx
    exact (card_le_card hcov).trans (card_image_le.trans
      (by rw [card_product]; exact Nat.mul_le_mul_left _ (card_validCodes_le hk s)))

/-! ### Lemma 22: Sharp `(7 p k)^t` Håstad Switching Lemma -/

private lemma choose_sub_div_choose_le {n ℓ s : ℕ} (hsℓ : s ≤ ℓ) (hℓn : ℓ < n) :
    (n.choose (ℓ - s) : ℝ) / (n.choose ℓ : ℝ) ≤ ((ℓ : ℝ) / ((n - ℓ : ℕ) : ℝ)) ^ s := by
  induction s with
  | zero =>
    rw [Nat.sub_zero, pow_zero,
      div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hℓn.le).ne')]
  | succ s ih =>
    have hs_le : s ≤ ℓ := by omega
    have hih := ih hs_le
    have hch_pos : (0 : ℝ) < (n.choose (ℓ - s) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hch_l_pos : (0 : ℝ) < (n.choose ℓ : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hid := Nat.choose_succ_right_eq n (ℓ - (s + 1))
    rw [show ℓ - (s + 1) + 1 = ℓ - s by omega,
      show n - (ℓ - (s + 1)) = n - ℓ + s + 1 by omega] at hid
    have hstep_eq : (n.choose (ℓ - (s + 1)) : ℝ) / (n.choose (ℓ - s) : ℝ) =
        ((ℓ - s : ℕ) : ℝ) / ((n - ℓ + s + 1 : ℕ) : ℝ) := by
      rw [div_eq_div_iff hch_pos.ne' (by positivity)]
      have hc : (n.choose (ℓ - (s + 1)) : ℝ) * ((n - ℓ + s + 1 : ℕ) : ℝ) =
          (n.choose (ℓ - s) : ℝ) * ((ℓ - s : ℕ) : ℝ) := by exact_mod_cast hid.symm
      linarith
    have hstep_le : ((ℓ - s : ℕ) : ℝ) / ((n - ℓ + s + 1 : ℕ) : ℝ) ≤
        (ℓ : ℝ) / ((n - ℓ : ℕ) : ℝ) := by
      have hnℓ_pos : (0 : ℝ) < ((n - ℓ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      refine (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hnℓ_pos
        (Nat.cast_le.mpr (by omega))).trans ?_
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hnℓ_pos.le
    have hprod : (n.choose (ℓ - (s + 1)) : ℝ) / (n.choose ℓ : ℝ) =
        ((n.choose (ℓ - s) : ℝ) / (n.choose ℓ : ℝ)) *
        ((n.choose (ℓ - (s + 1)) : ℝ) / (n.choose (ℓ - s) : ℝ)) := by
      field_simp [hch_pos.ne', hch_l_pos.ne']
    rw [hprod, pow_succ]
    exact mul_le_mul hih (hstep_eq.symm ▸ hstep_le) (by positivity) (by positivity)

/-- **Lemma 22 (Håstad's Switching Lemma, DNF).** For any $k$-DNF `F` on `n` variables
(`k ≥ 1`, distinct variables per term) and `p ≤ 1 / (10 k)`,
`Pr_{ρ ~ R_p^n}[complexity(F|_ρ) ≥ t] ≤ (7 p k)^t`. -/
theorem lemma22_dnf {n k t : ℕ} (hk : 1 ≤ k) {F : DNF (Fin n)}
    (hlen : ∀ term ∈ F, term.length ≤ k)
    (hnd : ∀ term ∈ F, (term.map Prod.fst).Nodup)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / (10 * (k : ℝ))) :
    uniformWithFreeProb n (Nat.floor (p * (n : ℝ)))
        (fun ρ ↦ t ≤ DecisionTree.complexity fun x ↦ DNF.eval (ρ.fill x) F) ≤
      (7 * p * (k : ℝ)) ^ t := by
  classical
  set ℓ : ℕ := Nat.floor (p * (n : ℝ))
  have _hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hp_le_tenth : p ≤ 1 / 10 := by
    refine hp.trans ?_
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]
  by_cases hn0 : n = 0
  · subst hn0
    have hℓ0 : ℓ = 0 := by simp [ℓ]
    rw [hℓ0]
    cases t with
    | zero =>
      rw [pow_zero, uniformWithFreeProb_eq_card_div]
      have hpos : (0 : ℝ) < #(PartialAssignment.withFree (Fin 0) 0) := by
        rw [PartialAssignment.card_withFree]; norm_num
      exact (div_le_one hpos).mpr (Nat.cast_le.mpr (card_filter_le _ _))
    | succ t =>
      have hemp : (PartialAssignment.withFree (Fin 0) 0).filter
          (fun ρ ↦ t + 1 ≤ DecisionTree.complexity fun x ↦ DNF.eval (ρ.fill x) F) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro ρ hρ
        have hc := DecisionTree.complexity_le_card (fun x ↦ DNF.eval (ρ.fill x) F)
        rw [Fintype.card_fin] at hc
        have := (mem_filter.mp hρ).2
        omega
      rw [uniformWithFreeProb_eq_card_div, hemp, card_empty, Nat.cast_zero, zero_div]
      positivity
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hℓ_le_pn : (ℓ : ℝ) ≤ p * (n : ℝ) := Nat.floor_le (by positivity)
  have hℓ_lt_n : ℓ < n := by
    have h1 : (ℓ : ℝ) < (n : ℝ) := by nlinarith
    exact_mod_cast h1
  by_cases htℓ : ℓ < t
  · have hemp : (PartialAssignment.withFree (Fin n) ℓ).filter
        (fun ρ ↦ t ≤ DecisionTree.complexity fun x ↦ DNF.eval (ρ.fill x) F) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro ρ hρ
      have hpath : ∃ x, t ≤ F.pathLength ρ x := by
        by_contra! hlt
        exact (mem_filter.mp hρ).2.not_gt (DNF.complexity_lt_of_forall_pathLength_lt hlt)
      obtain ⟨x, hx⟩ := hpath
      have hle := pathLength_le_card_free hnd ρ x
      have hcard := PartialAssignment.mem_withFree.mp (mem_filter.mp hρ).1
      omega
    rw [uniformWithFreeProb_eq_card_div, hemp, card_empty, Nat.cast_zero, zero_div]
    positivity
  have ht_le_ℓ : t ≤ ℓ := not_lt.mp htℓ
  have hcard_sharp : (#((PartialAssignment.withFree (Fin n) ℓ).filter fun ρ ↦
      t ≤ DecisionTree.complexity fun x ↦ DNF.eval (ρ.fill x) F) : ℝ) ≤
      (#(PartialAssignment.withFree (Fin n) (ℓ - t)) : ℝ) * (3 * (k : ℝ)) ^ t := by
    exact_mod_cast card_switching_sharp_le hk hlen hnd ℓ t
  have hwf_pos : (0 : ℝ) < #(PartialAssignment.withFree (Fin n) ℓ) := by
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hℓ_lt_n.le) (pow_pos (by norm_num) _)
  have hratio_wf : (#(PartialAssignment.withFree (Fin n) (ℓ - t)) : ℝ) /
      (#(PartialAssignment.withFree (Fin n) ℓ) : ℝ) ≤ (2 * p / (1 - p)) ^ t := by
    rw [PartialAssignment.card_withFree, PartialAssignment.card_withFree, Fintype.card_fin]
    have hpow_eq : (2 ^ (n - (ℓ - t)) : ℝ) = (2 : ℝ) ^ (n - ℓ) * (2 : ℝ) ^ t := by
      rw [← pow_add]; congr 1; omega
    push_cast
    rw [hpow_eq]
    have hch_pos : (0 : ℝ) < (n.choose ℓ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hℓ_lt_n.le)
    have _h2_pos : (0 : ℝ) < (2 : ℝ) ^ (n - ℓ) := by positivity
    have hdiv_eq : ((n.choose (ℓ - t) : ℝ) * ((2 : ℝ) ^ (n - ℓ) * (2 : ℝ) ^ t)) /
        ((n.choose ℓ : ℝ) * (2 : ℝ) ^ (n - ℓ)) =
        (2 : ℝ) ^ t * ((n.choose (ℓ - t) : ℝ) / (n.choose ℓ : ℝ)) := by
      field_simp
    rw [hdiv_eq]
    have hch := choose_sub_div_choose_le ht_le_ℓ hℓ_lt_n
    have hnℓ_ge : (1 - p) * (n : ℝ) ≤ ((n - ℓ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hℓ_lt_n.le]; linarith
    have h1mp_pos : 0 < 1 - p := by linarith
    have hℓ_frac : (ℓ : ℝ) / ((n - ℓ : ℕ) : ℝ) ≤ p / (1 - p) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) h1mp_pos]
      calc (ℓ : ℝ) * (1 - p) ≤ (p * (n : ℝ)) * (1 - p) :=
            mul_le_mul_of_nonneg_right hℓ_le_pn h1mp_pos.le
        _ = p * ((1 - p) * (n : ℝ)) := by ring
        _ ≤ p * ((n - ℓ : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hnℓ_ge hp0
    have hch2 := hch.trans (pow_le_pow_left₀ (by positivity) hℓ_frac t)
    calc (2 : ℝ) ^ t * ((n.choose (ℓ - t) : ℝ) / (n.choose ℓ : ℝ))
        ≤ (2 : ℝ) ^ t * (p / (1 - p)) ^ t := mul_le_mul_of_nonneg_left hch2 (by positivity)
      _ = (2 * p / (1 - p)) ^ t := by rw [← mul_pow, mul_div_assoc']
  have h1mp_ge : (9 / 10 : ℝ) ≤ 1 - p := by linarith
  have hbase_le : (2 * p / (1 - p)) * (3 * (k : ℝ)) ≤ 7 * p * (k : ℝ) := by
    have h6 : 6 / (1 - p) ≤ 7 := by rw [div_le_iff₀ (by linarith)]; linarith
    calc (2 * p / (1 - p)) * (3 * (k : ℝ))
        = (6 / (1 - p)) * (p * (k : ℝ)) := by ring
      _ ≤ 7 * (p * (k : ℝ)) := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = 7 * p * (k : ℝ) := by ring
  calc uniformWithFreeProb n ℓ
        (fun ρ ↦ t ≤ DecisionTree.complexity fun x ↦ DNF.eval (ρ.fill x) F)
      ≤ ((#(PartialAssignment.withFree (Fin n) (ℓ - t)) : ℝ) * (3 * (k : ℝ)) ^ t) /
          (#(PartialAssignment.withFree (Fin n) ℓ) : ℝ) := by
        rw [uniformWithFreeProb_eq_card_div]
        exact div_le_div_of_nonneg_right hcard_sharp hwf_pos.le
    _ = ((#(PartialAssignment.withFree (Fin n) (ℓ - t)) : ℝ) /
          (#(PartialAssignment.withFree (Fin n) ℓ) : ℝ)) * (3 * (k : ℝ)) ^ t := by ring
    _ ≤ (2 * p / (1 - p)) ^ t * (3 * (k : ℝ)) ^ t :=
        mul_le_mul_of_nonneg_right hratio_wf (by positivity)
    _ = ((2 * p / (1 - p)) * (3 * (k : ℝ))) ^ t := (mul_pow _ _ _).symm
    _ ≤ (7 * p * (k : ℝ)) ^ t := pow_le_pow_left₀ (by positivity) hbase_le t

/-- **Lemma 22 (Håstad's Switching Lemma, CNF).** For any $k$-CNF `Φ` on `n` variables
(`k ≥ 1`, distinct variables per clause) and `p ≤ 1 / (10 k)`,
`Pr_{ρ ~ R_p^n}[complexity(Φ|_ρ) ≥ t] ≤ (7 p k)^t`. -/
theorem lemma22_cnf {n k t : ℕ} (hk : 1 ≤ k) {Φ : CNF (Fin n)}
    (hlen : ∀ clause ∈ Φ, clause.length ≤ k)
    (hnd : ∀ clause ∈ Φ, (clause.map Prod.fst).Nodup)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / (10 * (k : ℝ))) :
    uniformWithFreeProb n (Nat.floor (p * (n : ℝ)))
        (fun ρ ↦ t ≤ DecisionTree.complexity fun x ↦ CNF.eval (ρ.fill x) Φ) ≤
      (7 * p * (k : ℝ)) ^ t := by
  have hlen' : ∀ term ∈ Φ.negate, term.length ≤ k := by
    intro term hterm
    rcases List.mem_map.mp hterm with ⟨c, hc, rfl⟩
    simpa [Clause.length_negate] using hlen c hc
  have hnd' : ∀ term ∈ Φ.negate, (term.map Prod.fst).Nodup := by
    intro term hterm
    rcases List.mem_map.mp hterm with ⟨c, hc, rfl⟩
    rw [Clause.map_fst_negate]
    exact hnd c hc
  have hcomp : ∀ ρ : PartialAssignment (Fin n),
      DecisionTree.complexity (fun x ↦ CNF.eval (ρ.fill x) Φ) =
        DecisionTree.complexity (fun x ↦ DNF.eval (ρ.fill x) Φ.negate) := fun ρ ↦ by
    have hfun : (fun x ↦ DNF.eval (ρ.fill x) Φ.negate) =
        (fun x ↦ !(CNF.eval (ρ.fill x) Φ)) := by
      ext x; simp
    rw [hfun, complexity_not]
  simpa [hcomp] using lemma22_dnf hk hlen' hnd' hp0 hp

/-! ### Corollary 23: Balanced Switching Lemma -/

private lemma card_true_add_false_add_free {n : ℕ} (ρ : PartialAssignment (Fin n)) :
    #{i : Fin n | ρ i = some true} + #{i : Fin n | ρ i = some false} + #ρ.free = n := by
  have hdisj1 : Disjoint (univ.filter fun i : Fin n ↦ ρ i = some true)
      (univ.filter fun i : Fin n ↦ ρ i = some false) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; simp [h1] at h2
  have hdisj2 : Disjoint ((univ.filter fun i : Fin n ↦ ρ i = some true) ∪
        (univ.filter fun i : Fin n ↦ ρ i = some false)) ρ.free := by
    rw [Finset.disjoint_left]; intro i hi hfr
    rw [PartialAssignment.mem_free] at hfr
    simp only [mem_union, mem_filter, mem_univ, true_and] at hi
    rcases hi with h1 | h1 <;> simp [hfr] at h1
  rw [← card_union_of_disjoint hdisj1, ← card_union_of_disjoint hdisj2]
  have huniv : ((univ.filter fun i : Fin n ↦ ρ i = some true) ∪
      (univ.filter fun i : Fin n ↦ ρ i = some false)) ∪ ρ.free = univ := by
    ext i; simp only [mem_union, mem_filter, mem_univ, true_and, PartialAssignment.mem_free,
      iff_true]
    rcases ρ i with _ | (_ | _) <;> simp
  rw [huniv, card_univ, Fintype.card_fin]

private lemma isBalanced_iff_card {ι : Type*} [Fintype ι] {ρ : PartialAssignment ι} :
    IsBalanced ρ ↔
      #{i : ι | ρ i = some true} = #{i : ι | ρ i = some false} :=
  Iff.rfl

private lemma card_true_false_of_isBalanced {n ℓ h : ℕ} {ρ : PartialAssignment (Fin n)}
    (hfr : #ρ.free = ℓ) (hbal : IsBalanced ρ) (hh : 2 * h = n - ℓ) :
    #{i : Fin n | ρ i = some true} = h ∧ #{i : Fin n | ρ i = some false} = h := by
  have htot := card_true_add_false_add_free ρ
  have hbal' : #{i : Fin n | ρ i = some true} = #{i : Fin n | ρ i = some false} := hbal
  omega

private def mkBalPartial {n : ℕ} (q₁ q₂ : Finset (Fin n)) : PartialAssignment (Fin n) :=
  fun i ↦ if i ∈ q₁ then some true else if i ∈ q₂ then some false else none

private lemma mkBalPartial_free {n : ℕ} (q₁ q₂ : Finset (Fin n)) :
    (mkBalPartial q₁ q₂).free = (q₁ ∪ q₂)ᶜ := by
  ext i; simp only [mkBalPartial, PartialAssignment.mem_free, mem_compl, mem_union]
  by_cases h1 : i ∈ q₁ <;> by_cases h2 : i ∈ q₂ <;> simp [h1, h2]

private lemma mkBalPartial_true {n : ℕ} (q₁ q₂ : Finset (Fin n)) :
    univ.filter (fun i : Fin n ↦ mkBalPartial q₁ q₂ i = some true) = q₁ := by
  ext i
  rw [mem_filter]
  simp only [mkBalPartial, mem_univ, true_and]
  by_cases h1 : i ∈ q₁
  · simp [h1]
  · by_cases h2 : i ∈ q₂ <;> simp [h1, h2]

private lemma mkBalPartial_false {n : ℕ} (q₁ q₂ : Finset (Fin n)) (hd : Disjoint q₁ q₂) :
    univ.filter (fun i : Fin n ↦ mkBalPartial q₁ q₂ i = some false) = q₂ := by
  ext i
  rw [mem_filter]
  simp only [mkBalPartial, mem_univ, true_and]
  by_cases h1 : i ∈ q₁
  · have h2 : i ∉ q₂ := Finset.disjoint_left.mp hd h1
    simp [h1, h2]
  · by_cases h2 : i ∈ q₂ <;> simp [h1, h2]

/-- Exact count of balanced restrictions on `n` bits leaving `ℓ` coordinates free when `ℓ ≤ n` and
`Even (n - ℓ)`. -/
theorem card_balancedWithFree {n ℓ : ℕ} (hℓn : ℓ ≤ n) (heven : Even (n - ℓ)) :
    #(balancedWithFree n ℓ) = n.choose ℓ * (n - ℓ).choose ((n - ℓ) / 2) := by
  classical
  rcases heven with ⟨h, hh⟩
  have hh_eq : (n - ℓ) / 2 = h := by omega
  let P := ((univ : Finset (Fin n)).powersetCard ℓ).sigma fun S ↦ Sᶜ.powersetCard h
  have hP_card : #P = n.choose ℓ * (n - ℓ).choose h := by
    rw [card_sigma]
    have hterm : ∀ S ∈ (univ : Finset (Fin n)).powersetCard ℓ,
        #(Sᶜ.powersetCard h) = (n - ℓ).choose h := fun S hS ↦ by
      rw [card_powersetCard, card_compl, Fintype.card_fin, (mem_powersetCard.mp hS).2]
    rw [sum_congr rfl hterm, sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hh_eq, ← hP_card]
  refine Finset.card_bij'
    (fun ρ _ ↦ ⟨ρ.free, univ.filter fun i ↦ ρ i = some true⟩)
    (fun p _ ↦ mkBalPartial p.2 (p.1ᶜ \ p.2))
    ?_ ?_ ?_ ?_
  · intro ρ hρ
    rw [mem_balancedWithFree, PartialAssignment.mem_withFree] at hρ
    have hT := (card_true_false_of_isBalanced hρ.1 hρ.2 (by rw [hh]; ring)).1
    refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hρ.1⟩,
      mem_powersetCard.mpr ⟨fun i hi ↦ ?_, hT⟩⟩
    simp only [mem_filter, mem_univ, true_and] at hi
    simp [PartialAssignment.mem_free, hi]
  · intro ⟨S, T⟩ hp
    rcases mem_sigma.mp hp with ⟨hS, hT⟩
    rcases mem_powersetCard.mp hS with ⟨_, hScard⟩
    rcases mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
    have hd : Disjoint T (Sᶜ \ T) := disjoint_sdiff_self_right
    have hU : T ∪ (Sᶜ \ T) = Sᶜ := union_sdiff_of_subset hTsub
    have hfr : (mkBalPartial T (Sᶜ \ T)).free = S := by
      rw [mkBalPartial_free, hU, compl_compl]
    rw [mem_balancedWithFree, PartialAssignment.mem_withFree, hfr]
    refine ⟨hScard, ?_⟩
    rw [isBalanced_iff_card, mkBalPartial_true, mkBalPartial_false _ _ hd,
      card_sdiff_of_subset hTsub, card_compl, Fintype.card_fin, hScard, hTcard]
    omega
  · intro ρ _
    ext i
    rcases hρi : ρ i with _ | (_ | _) <;>
      simp [mkBalPartial, PartialAssignment.mem_free, hρi]
  · intro ⟨S, T⟩ hp
    rcases mem_sigma.mp hp with ⟨_, hT⟩
    rcases mem_powersetCard.mp hT with ⟨hTsub, _⟩
    have hU : T ∪ (Sᶜ \ T) = Sᶜ := union_sdiff_of_subset hTsub
    ext1
    · rw [mkBalPartial_free, hU, compl_compl]
    · rw [heq_iff_eq, mkBalPartial_true]

private lemma balancedWithFreeProb_le_two_sqrt_mul_uniform {n ℓ : ℕ} (hn : 1 ≤ n) (hℓn : ℓ ≤ n)
    (heven : Even (n - ℓ)) (ev : PartialAssignment (Fin n) → Prop) :
    balancedWithFreeProb n ℓ ev ≤ 2 * Real.sqrt (n : ℝ) * uniformWithFreeProb n ℓ ev := by
  classical
  have hbal_pos : (0 : ℝ) < #(balancedWithFree n ℓ) := by
    rw [card_balancedWithFree hℓn heven]
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hℓn) (Nat.choose_pos (Nat.div_le_self _ _))
  have hwf_le : (#(PartialAssignment.withFree (Fin n) ℓ) : ℝ) ≤
      2 * Real.sqrt (n : ℝ) * (#(balancedWithFree n ℓ) : ℝ) := by
    rw [card_balancedWithFree hℓn heven, PartialAssignment.card_withFree, Fintype.card_fin]
    push_cast
    by_cases hnl : n - ℓ = 0
    · have hne : n = ℓ := by omega
      subst hne
      simp only [Nat.sub_self, Nat.zero_div, Nat.choose_zero_right, Nat.cast_one, mul_one,
        pow_zero]
      have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
      nlinarith [show (0 : ℝ) ≤ (n.choose n : ℝ) from Nat.cast_nonneg _]
    · have hnl1 : 1 ≤ n - ℓ := Nat.pos_of_ne_zero hnl
      have hch := choose_half_ge_two_pow_div hnl1
      have hsqrt_le : Real.sqrt ((n - ℓ : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
        Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le _ _))
      have h1 : (2 : ℝ) ^ (n - ℓ) ≤
          2 * Real.sqrt (n : ℝ) * ((n - ℓ).choose ((n - ℓ) / 2) : ℝ) :=
        ((div_le_iff₀ (by positivity)).mp hch).trans
          (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
      calc (n.choose ℓ : ℝ) * (2 : ℝ) ^ (n - ℓ)
          ≤ (n.choose ℓ : ℝ) * (2 * Real.sqrt (n : ℝ) * ((n - ℓ).choose ((n - ℓ) / 2) : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ = 2 * Real.sqrt (n : ℝ) * ((n.choose ℓ : ℝ) * ((n - ℓ).choose ((n - ℓ) / 2) : ℝ)) := by
            ring
  have hfilt_le : (#((balancedWithFree n ℓ).filter ev) : ℝ) ≤
      (#((PartialAssignment.withFree (Fin n) ℓ).filter ev) : ℝ) :=
    Nat.cast_le.mpr (card_le_card (filter_subset_filter ev (balancedWithFree_subset_withFree n ℓ)))
  rw [balancedWithFreeProb_eq_card_div, uniformWithFreeProb_eq_card_div, mul_div_assoc',
    div_le_div_iff₀ hbal_pos (by
      rw [PartialAssignment.card_withFree, Fintype.card_fin]
      exact_mod_cast Nat.mul_pos (Nat.choose_pos hℓn) (pow_pos (by norm_num) _))]
  nlinarith [mul_le_mul hfilt_le hwf_le (by positivity) (by positivity)]

private lemma floor_mul_le_of_le_div {n k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / (10 * (k : ℝ))) : Nat.floor (p * (n : ℝ)) ≤ n := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hp_le1 : p ≤ 1 := hp.trans (by
    rw [div_le_one (by positivity)]; nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast hk])
  have h1 : (Nat.floor (p * (n : ℝ)) : ℝ) ≤ (n : ℝ) :=
    (Nat.floor_le (by positivity)).trans (by nlinarith)
  exact_mod_cast h1

/-- **Corollary 23 (Balanced Switching Lemma, DNF).** For `n ≥ 1`, `k ≥ 1`, a $k$-DNF `F` with
distinct variables per term, `p ≤ 1 / (10 k)`, and `Even (n - ⌊p n⌋)`,
`Pr_{ρ ~ R_{p,bal}^n}[complexity(F|_ρ) ≥ t] ≤ 2 √n * (7 p k)^t`. -/
theorem corollary23_dnf {n k t : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {F : DNF (Fin n)}
    (hlen : ∀ term ∈ F, term.length ≤ k)
    (hnd : ∀ term ∈ F, (term.map Prod.fst).Nodup)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / (10 * (k : ℝ)))
    (heven : Even (n - Nat.floor (p * (n : ℝ)))) :
    balancedWithFreeProb n (Nat.floor (p * (n : ℝ)))
        (fun ρ ↦ t ≤ DecisionTree.complexity fun x ↦ DNF.eval (ρ.fill x) F) ≤
      2 * Real.sqrt (n : ℝ) * (7 * p * (k : ℝ)) ^ t :=
  (balancedWithFreeProb_le_two_sqrt_mul_uniform hn
    (floor_mul_le_of_le_div hk hp0 hp) heven _).trans
    (mul_le_mul_of_nonneg_left (lemma22_dnf hk hlen hnd hp0 hp) (by positivity))

/-- **Corollary 23 (Balanced Switching Lemma, CNF).** For `n ≥ 1`, `k ≥ 1`, a $k$-CNF `Φ` with
distinct variables per clause, `p ≤ 1 / (10 k)`, and `Even (n - ⌊p n⌋)`,
`Pr_{ρ ~ R_{p,bal}^n}[complexity(Φ|_ρ) ≥ t] ≤ 2 √n * (7 p k)^t`. -/
theorem corollary23_cnf {n k t : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {Φ : CNF (Fin n)}
    (hlen : ∀ clause ∈ Φ, clause.length ≤ k)
    (hnd : ∀ clause ∈ Φ, (clause.map Prod.fst).Nodup)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / (10 * (k : ℝ)))
    (heven : Even (n - Nat.floor (p * (n : ℝ)))) :
    balancedWithFreeProb n (Nat.floor (p * (n : ℝ)))
        (fun ρ ↦ t ≤ DecisionTree.complexity fun x ↦ CNF.eval (ρ.fill x) Φ) ≤
      2 * Real.sqrt (n : ℝ) * (7 * p * (k : ℝ)) ^ t :=
  (balancedWithFreeProb_le_two_sqrt_mul_uniform hn
    (floor_mul_le_of_le_div hk hp0 hp) heven _).trans
    (mul_le_mul_of_nonneg_left (lemma22_cnf hk hlen hnd hp0 hp) (by positivity))

/-! ### Two-step balanced restriction composition identity -/

/-- Canonical order equivalence `Fin ℓ₁ ≃ ρ₁.free` when `#ρ₁.free = ℓ₁`. -/
noncomputable def freeEquiv {n ℓ₁ : ℕ} (ρ₁ : PartialAssignment (Fin n)) (hρ₁ : #ρ₁.free = ℓ₁) :
    Fin ℓ₁ ≃ ρ₁.free :=
  (ρ₁.free.orderIsoOfFin hρ₁).toEquiv

/-- Compose a balanced restriction `ρ₁` (leaving `ℓ₁` coordinates free) with a restriction `ρ₂` on
`Fin ℓ₁`. -/
noncomputable def composeBal {n ℓ₁ : ℕ} (ρ₁ : PartialAssignment (Fin n)) (hρ₁ : #ρ₁.free = ℓ₁)
    (ρ₂ : PartialAssignment (Fin ℓ₁)) : PartialAssignment (Fin n) :=
  fun i ↦ if hi : i ∈ ρ₁.free then ρ₂ ((freeEquiv ρ₁ hρ₁).symm ⟨i, hi⟩) else ρ₁ i

/-- Extend a bitstring on `Fin ℓ₁` to the free coordinates of `ρ₁` (padding fixed coordinates with
`false`). -/
noncomputable def extendFree {n ℓ₁ : ℕ} (ρ₁ : PartialAssignment (Fin n)) (hρ₁ : #ρ₁.free = ℓ₁)
    (y : BitString ℓ₁) : BitString n :=
  fun i ↦ if hi : i ∈ ρ₁.free then y ((freeEquiv ρ₁ hρ₁).symm ⟨i, hi⟩) else false

theorem composeBal_fill {n ℓ₁ : ℕ} (ρ₁ : PartialAssignment (Fin n)) (hρ₁ : #ρ₁.free = ℓ₁)
    (ρ₂ : PartialAssignment (Fin ℓ₁)) (x : BitString n) :
    (composeBal ρ₁ hρ₁ ρ₂).fill x =
      ρ₁.fill (extendFree ρ₁ hρ₁ (ρ₂.fill fun j ↦ x (freeEquiv ρ₁ hρ₁ j).1)) := by
  ext i
  by_cases hi : i ∈ ρ₁.free
  · have hnone : ρ₁ i = none := PartialAssignment.mem_free.mp hi
    simp only [PartialAssignment.fill, composeBal, hi, ↓reduceDIte, extendFree, hnone,
      Option.getD_none]
    cases h2 : ρ₂ ((freeEquiv ρ₁ hρ₁).symm ⟨i, hi⟩) with
    | none => simp
    | some b => simp
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp fun h ↦ hi (PartialAssignment.mem_free.mpr h)
    simp [PartialAssignment.fill, composeBal, hb]

theorem composeBal_mem_balancedWithFree {n ℓ₁ ℓ : ℕ} (_hℓ : ℓ ≤ ℓ₁)
    {ρ₁ : PartialAssignment (Fin n)} (hρ₁ : ρ₁ ∈ balancedWithFree n ℓ₁)
    {ρ₂ : PartialAssignment (Fin ℓ₁)} (hρ₂ : ρ₂ ∈ balancedWithFree ℓ₁ ℓ) :
    composeBal ρ₁ (PartialAssignment.mem_withFree.mp (mem_balancedWithFree.mp hρ₁).1) ρ₂ ∈
      balancedWithFree n ℓ := by
  classical
  have hρ₁_w := PartialAssignment.mem_withFree.mp (mem_balancedWithFree.mp hρ₁).1
  have hρ₁_bal : IsBalanced ρ₁ := (mem_balancedWithFree.mp hρ₁).2
  have hρ₂_w := PartialAssignment.mem_withFree.mp (mem_balancedWithFree.mp hρ₂).1
  have hρ₂_bal : IsBalanced ρ₂ := (mem_balancedWithFree.mp hρ₂).2
  set e := freeEquiv ρ₁ hρ₁_w
  let ρ := composeBal ρ₁ hρ₁_w ρ₂
  have hfree_eq : ρ.free = ρ₂.free.image (fun j ↦ (e j).1) := by
    ext i
    rw [mem_image, PartialAssignment.mem_free]
    dsimp only [ρ, composeBal]
    constructor
    · intro hi
      by_cases hif : i ∈ ρ₁.free
      · simp only [hif, ↓reduceDIte] at hi
        exact ⟨e.symm ⟨i, hif⟩, PartialAssignment.mem_free.mpr hi, by simp⟩
      · simp only [hif, ↓reduceDIte] at hi
        exact absurd (PartialAssignment.mem_free.mpr hi) hif
    · rintro ⟨j, hj, rfl⟩
      simp only [(e j).2, ↓reduceDIte]
      have hsym : (freeEquiv ρ₁ hρ₁_w).symm ⟨(e j).1, (e j).2⟩ = j := by
        change e.symm ⟨(e j).1, (e j).2⟩ = j; simp
      rw [hsym]
      exact PartialAssignment.mem_free.mp hj
  have hfree_card : #ρ.free = ℓ := by
    rw [hfree_eq, card_image_of_injective _ (fun j₁ j₂ h ↦ e.injective (Subtype.ext h)), hρ₂_w]
  have hval_card : ∀ b : Bool,
      #(univ.filter fun i : Fin n ↦ ρ i = some b) =
        #(univ.filter fun i : Fin n ↦ ρ₁ i = some b) +
          #(univ.filter fun j : Fin ℓ₁ ↦ ρ₂ j = some b) := by
    intro b
    have hpart : univ.filter (fun i : Fin n ↦ ρ i = some b) =
        univ.filter (fun i : Fin n ↦ ρ₁ i = some b) ∪
          (univ.filter fun j : Fin ℓ₁ ↦ ρ₂ j = some b).image (fun j ↦ (e j).1) := by
      ext i
      simp only [ρ, composeBal, mem_filter, mem_univ, true_and, mem_union, mem_image]
      constructor
      · intro hi
        by_cases hif : i ∈ ρ₁.free
        · simp only [hif, ↓reduceDIte] at hi
          exact Or.inr ⟨e.symm ⟨i, hif⟩, hi, by simp⟩
        · simp only [hif, ↓reduceDIte] at hi
          exact Or.inl hi
      · rintro (hi | ⟨j, hj, rfl⟩)
        · have hif : i ∉ ρ₁.free := fun hm ↦ by
            have := PartialAssignment.mem_free.mp hm; rw [this] at hi; cases hi
          simp only [hif, ↓reduceDIte]; exact hi
        · simp only [(e j).2, ↓reduceDIte, e]; simpa using hj
    have hdisj : Disjoint (univ.filter fun i : Fin n ↦ ρ₁ i = some b)
        ((univ.filter fun j : Fin ℓ₁ ↦ ρ₂ j = some b).image (fun j ↦ (e j).1)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [mem_image] at hi2
      rcases hi2 with ⟨j, _, rfl⟩
      have hif : (e j).1 ∈ ρ₁.free := (e j).2
      rw [PartialAssignment.mem_free] at hif
      rw [mem_filter] at hi1
      rw [hif] at hi1; cases hi1.2
    rw [hpart, card_union_of_disjoint hdisj,
      card_image_of_injective _ (fun j₁ j₂ h ↦ e.injective (Subtype.ext h))]
  rw [mem_balancedWithFree, PartialAssignment.mem_withFree]
  exact ⟨hfree_card, by rw [isBalanced_iff_card, hval_card true, hval_card false, hρ₁_bal, hρ₂_bal]⟩

private lemma freeEquiv_val_congr {n ℓ₁ : ℕ} {ρ₁ ρ₁' : PartialAssignment (Fin n)}
    (h : ρ₁' = ρ₁) (hfr' : #ρ₁'.free = ℓ₁) (hfr : #ρ₁.free = ℓ₁) (j : Fin ℓ₁) :
    (freeEquiv ρ₁' hfr' j).1 = (freeEquiv ρ₁ hfr j).1 := by
  subst h; rfl

private lemma balancedWithFree_sigma_card {n ℓ₁ ℓ : ℕ} (hℓ : ℓ ≤ ℓ₁) (hℓ₁n : ℓ₁ ≤ n)
    (heven₁ : Even (n - ℓ₁)) (heven : Even (n - ℓ))
    (ev : PartialAssignment (Fin n) → Prop) [DecidablePred ev] :
    (∑ ρ₁ ∈ balancedWithFree n ℓ₁,
      if h : #ρ₁.free = ℓ₁ then
        #((balancedWithFree ℓ₁ ℓ).filter fun ρ₂ ↦ ev (composeBal ρ₁ h ρ₂))
      else 0) =
      #((balancedWithFree n ℓ).filter ev) *
        (((n - ℓ) / 2).choose ((n - ℓ₁) / 2)) ^ 2 := by
  classical
  set h₁ := (n - ℓ₁) / 2
  set h := (n - ℓ) / 2
  have hh₁ : 2 * h₁ = n - ℓ₁ := by rcases heven₁ with ⟨k, hk⟩; omega
  have hh : 2 * h = n - ℓ := by rcases heven with ⟨k, hk⟩; omega
  let S : Finset ((_ρ₁ : PartialAssignment (Fin n)) × PartialAssignment (Fin ℓ₁)) :=
    (balancedWithFree n ℓ₁).sigma fun ρ₁ ↦
      if hρ : #ρ₁.free = ℓ₁ then
        (balancedWithFree ℓ₁ ℓ).filter fun ρ₂ ↦ ev (composeBal ρ₁ hρ ρ₂)
      else ∅
  have hS_card : #S = ∑ ρ₁ ∈ balancedWithFree n ℓ₁,
      if hρ : #ρ₁.free = ℓ₁ then
        #((balancedWithFree ℓ₁ ℓ).filter fun ρ₂ ↦ ev (composeBal ρ₁ hρ ρ₂))
      else 0 := by
    rw [card_sigma]
    refine sum_congr rfl fun ρ₁ _ ↦ ?_
    split_ifs <;> simp
  rw [← hS_card]
  let f : ((_ρ₁ : PartialAssignment (Fin n)) × PartialAssignment (Fin ℓ₁)) →
      PartialAssignment (Fin n) := fun p ↦
    if hρ : #p.1.free = ℓ₁ then composeBal p.1 hρ p.2 else p.1
  have hf_maps : ∀ p ∈ S, f p ∈ (balancedWithFree n ℓ).filter ev := by
    intro ⟨ρ₁, ρ₂⟩ hp
    rcases mem_sigma.mp hp with ⟨hρ₁, hρ₂⟩
    have hfr : #ρ₁.free = ℓ₁ := PartialAssignment.mem_withFree.mp (mem_balancedWithFree.mp hρ₁).1
    simp only [hfr, ↓reduceDIte] at hρ₂
    rcases mem_filter.mp hρ₂ with ⟨hρ₂_bal, hev⟩
    dsimp only [f]
    simp only [hfr, ↓reduceDIte]
    exact mem_filter.mpr ⟨composeBal_mem_balancedWithFree hℓ hρ₁ hρ₂_bal, hev⟩
  rw [card_eq_sum_card_fiberwise hf_maps]
  have hfib : ∀ ρ ∈ (balancedWithFree n ℓ).filter ev,
      #{p ∈ S | f p = ρ} = (h.choose h₁) ^ 2 := by
    intro ρ hρ
    rcases mem_filter.mp hρ with ⟨hρ_bal, hev⟩
    have hρ_free := PartialAssignment.mem_withFree.mp (mem_balancedWithFree.mp hρ_bal).1
    have hρ_isbal : IsBalanced ρ := (mem_balancedWithFree.mp hρ_bal).2
    let T := univ.filter fun i : Fin n ↦ ρ i = some true
    let F := univ.filter fun i : Fin n ↦ ρ i = some false
    have hTF_disj : Disjoint T F := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; simp [h1] at h2
    obtain ⟨hT_card, hF_card⟩ := card_true_false_of_isBalanced hρ_free hρ_isbal hh
    have hpair_card : #(T.powersetCard h₁ ×ˢ F.powersetCard h₁) = (h.choose h₁) ^ 2 := by
      rw [card_product, card_powersetCard, card_powersetCard, hT_card, hF_card, sq]
    rw [← hpair_card]
    refine Finset.card_bij'
      (fun p _ ↦ (univ.filter (fun i : Fin n ↦ p.1 i = some true),
        univ.filter (fun i : Fin n ↦ p.1 i = some false)))
      (fun q _ ↦
        let ρ₁ := mkBalPartial q.1 q.2
        ⟨ρ₁, if hρ₁ : #ρ₁.free = ℓ₁ then fun j ↦ ρ (freeEquiv ρ₁ hρ₁ j).1 else fun _ ↦ none⟩)
      ?_ ?_ ?_ ?_
    · intro ⟨ρ₁, ρ₂⟩ hp
      rw [mem_filter] at hp
      rcases hp with ⟨hpS, hfp⟩
      rcases mem_sigma.mp hpS with ⟨hρ₁, _⟩
      have hρ₁_free : #ρ₁.free = ℓ₁ :=
        PartialAssignment.mem_withFree.mp (mem_balancedWithFree.mp hρ₁).1
      have hρ₁_bal : IsBalanced ρ₁ := (mem_balancedWithFree.mp hρ₁).2
      dsimp only [f] at hfp
      simp only [hρ₁_free, ↓reduceDIte] at hfp
      obtain ⟨hc1, hc2⟩ := card_true_false_of_isBalanced hρ₁_free hρ₁_bal hh₁
      refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨fun i hi ↦ ?_, hc1⟩,
        mem_powersetCard.mpr ⟨fun i hi ↦ ?_, hc2⟩⟩
      · simp only [mem_filter, mem_univ, true_and] at hi
        simp only [T, mem_filter, mem_univ, true_and, ← hfp, composeBal]
        have hif : i ∉ ρ₁.free := fun hm ↦ by
          have := PartialAssignment.mem_free.mp hm; rw [this] at hi; cases hi
        simp only [hif, ↓reduceDIte]; exact hi
      · simp only [mem_filter, mem_univ, true_and] at hi
        simp only [F, mem_filter, mem_univ, true_and, ← hfp, composeBal]
        have hif : i ∉ ρ₁.free := fun hm ↦ by
          have := PartialAssignment.mem_free.mp hm; rw [this] at hi; cases hi
        simp only [hif, ↓reduceDIte]; exact hi
    · intro ⟨q₁, q₂⟩ hq
      rcases mem_product.mp hq with ⟨hq₁, hq₂⟩
      rcases mem_powersetCard.mp hq₁ with ⟨hq₁_sub, hq₁_card⟩
      rcases mem_powersetCard.mp hq₂ with ⟨hq₂_sub, hq₂_card⟩
      have hdisj_q : Disjoint q₁ q₂ := Finset.disjoint_of_subset_left hq₁_sub
        (Finset.disjoint_of_subset_right hq₂_sub hTF_disj)
      let ρ₁ := mkBalPartial q₁ q₂
      have hρ₁_free_eq : ρ₁.free = (q₁ ∪ q₂)ᶜ := mkBalPartial_free q₁ q₂
      have hρ₁_free : #ρ₁.free = ℓ₁ := by
        rw [hρ₁_free_eq, card_compl, Fintype.card_fin, card_union_of_disjoint hdisj_q,
          hq₁_card, hq₂_card]
        omega
      have hρ₁_true := mkBalPartial_true q₁ q₂
      have hρ₁_false := mkBalPartial_false q₁ q₂ hdisj_q
      have hρ₁_mem : ρ₁ ∈ balancedWithFree n ℓ₁ := by
        rw [mem_balancedWithFree, PartialAssignment.mem_withFree]
        exact ⟨hρ₁_free, by rw [isBalanced_iff_card, hρ₁_true, hρ₁_false, hq₁_card, hq₂_card]⟩
      let ρ₂ : PartialAssignment (Fin ℓ₁) := fun j ↦ ρ (freeEquiv ρ₁ hρ₁_free j).1
      have hcomp_eq : composeBal ρ₁ hρ₁_free ρ₂ = ρ := by
        ext i
        by_cases hi : i ∈ ρ₁.free
        · simp only [composeBal, hi, ↓reduceDIte, ρ₂]
          have : (freeEquiv ρ₁ hρ₁_free ((freeEquiv ρ₁ hρ₁_free).symm ⟨i, hi⟩)).1 = i := by simp
          rw [this]
        · rw [composeBal]; simp only [hi, ↓reduceDIte]
          have hmem : i ∈ q₁ ∪ q₂ := by
            rw [hρ₁_free_eq, mem_compl] at hi; exact not_not.mp hi
          rcases mem_union.mp hmem with h1 | h2
          · have hT1 := (mem_filter.mp (hq₁_sub h1)).2
            simp [ρ₁, mkBalPartial, h1, hT1]
          · have hF2 := (mem_filter.mp (hq₂_sub h2)).2
            have h1 : i ∉ q₁ := Finset.disjoint_right.mp hdisj_q h2
            simp [ρ₁, mkBalPartial, h1, h2, hF2]
      have hρ₂_mem : ρ₂ ∈ balancedWithFree ℓ₁ ℓ := by
        set e := freeEquiv ρ₁ hρ₁_free
        have hsub_fr : ρ.free ⊆ ρ₁.free := by
          intro i hi
          rw [PartialAssignment.mem_free] at hi
          rw [hρ₁_free_eq, mem_compl, mem_union]
          rintro (h1 | h2)
          · have := (mem_filter.mp (hq₁_sub h1)).2; rw [hi] at this; cases this
          · have := (mem_filter.mp (hq₂_sub h2)).2; rw [hi] at this; cases this
        have himg_fr : ρ₂.free.image (fun j ↦ (e j).1) = ρ.free := by
          ext i
          rw [mem_image]
          constructor
          · rintro ⟨j, hj, rfl⟩
            refine PartialAssignment.mem_free.mpr ?_
            simpa [ρ₂, e] using PartialAssignment.mem_free.mp hj
          · intro hi
            have hif : i ∈ ρ₁.free := hsub_fr hi
            refine ⟨e.symm ⟨i, hif⟩, PartialAssignment.mem_free.mpr ?_, by simp⟩
            dsimp only [ρ₂]
            have happ : (freeEquiv ρ₁ hρ₁_free (e.symm ⟨i, hif⟩)).1 = i := by
              change (e (e.symm ⟨i, hif⟩)).1 = i; simp
            rw [happ]
            exact PartialAssignment.mem_free.mp hi
        have hfr2_card : #ρ₂.free = ℓ := by
          rw [← card_image_of_injective ρ₂.free (fun j₁ j₂ he ↦ e.injective (Subtype.ext he)),
            himg_fr, hρ_free]
        have hval2 : ∀ b : Bool,
            #(univ.filter fun j : Fin ℓ₁ ↦ ρ₂ j = some b) = h - h₁ := by
          intro b
          have himg_b : (univ.filter fun j : Fin ℓ₁ ↦ ρ₂ j = some b).image (fun j ↦ (e j).1) =
              (univ.filter fun i : Fin n ↦ ρ i = some b) \
                (univ.filter fun i : Fin n ↦ ρ₁ i = some b) := by
            ext i
            simp only [mem_image, mem_filter, mem_univ, true_and, mem_sdiff]
            constructor
            · rintro ⟨j, hj, rfl⟩
              have hif : (e j).1 ∈ ρ₁.free := (e j).2
              rw [PartialAssignment.mem_free] at hif
              exact ⟨hj, fun hc ↦ by rw [hif] at hc; cases hc⟩
            · rintro ⟨hρb, hρ₁ne⟩
              have hif : i ∈ ρ₁.free := by
                rw [PartialAssignment.mem_free]
                by_contra hne
                obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hne
                cases b <;> cases c
                · exact hρ₁ne hc
                · have hT1 := (mem_filter.mp (hq₁_sub (by
                    rw [← hρ₁_true]; exact mem_filter.mpr ⟨mem_univ _, hc⟩))).2
                  rw [hT1] at hρb; cases hρb
                · have hF2 := (mem_filter.mp (hq₂_sub (by
                    rw [← hρ₁_false]; exact mem_filter.mpr ⟨mem_univ _, hc⟩))).2
                  rw [hF2] at hρb; cases hρb
                · exact hρ₁ne hc
              refine ⟨e.symm ⟨i, hif⟩, ?_, by simp⟩
              dsimp only [ρ₂]
              have happ : (freeEquiv ρ₁ hρ₁_free (e.symm ⟨i, hif⟩)).1 = i := by
                change (e (e.symm ⟨i, hif⟩)).1 = i; simp
              rwa [happ]
          have hsub_b : (univ.filter fun i : Fin n ↦ ρ₁ i = some b) ⊆
              (univ.filter fun i : Fin n ↦ ρ i = some b) := by
            intro i hi
            simp only [mem_filter, mem_univ, true_and] at hi ⊢
            rw [← hcomp_eq, composeBal]
            have hif : i ∉ ρ₁.free := fun hm ↦ by
              have := PartialAssignment.mem_free.mp hm; rw [this] at hi; cases hi
            simp only [hif, ↓reduceDIte]; exact hi
          rw [← card_image_of_injective _ (fun j₁ j₂ he ↦ e.injective (Subtype.ext he)),
            himg_b, card_sdiff_of_subset hsub_b]
          cases b
          · rw [hρ₁_false, hq₂_card]; exact Nat.sub_eq_of_eq_add (by omega)
          · rw [hρ₁_true, hq₁_card]; exact Nat.sub_eq_of_eq_add (by omega)
        rw [mem_balancedWithFree, PartialAssignment.mem_withFree]
        exact ⟨hfr2_card, by rw [isBalanced_iff_card, hval2 true, hval2 false]⟩
      refine mem_filter.mpr ⟨mem_sigma.mpr ⟨hρ₁_mem, ?_⟩, ?_⟩
      · change (if hρ₁' : #ρ₁.free = ℓ₁ then fun j ↦ ρ (freeEquiv ρ₁ hρ₁' j).1 else fun _ ↦ none) ∈
            if hρ : #ρ₁.free = ℓ₁ then
              (balancedWithFree ℓ₁ ℓ).filter fun ρ₂ ↦ ev (composeBal ρ₁ hρ ρ₂)
            else ∅
        simp only [hρ₁_free, ↓reduceDIte]
        refine mem_filter.mpr ⟨hρ₂_mem, ?_⟩
        change ev (composeBal ρ₁ hρ₁_free ρ₂)
        rw [hcomp_eq]; exact hev
      · change f ⟨ρ₁, if hρ₁' : #ρ₁.free = ℓ₁ then
            fun j ↦ ρ (freeEquiv ρ₁ hρ₁' j).1 else fun _ ↦ none⟩ = ρ
        dsimp only [f]
        simp only [hρ₁_free, ↓reduceDIte]
        exact hcomp_eq
    · intro ⟨ρ₁, ρ₂⟩ hp
      rw [mem_filter] at hp
      rcases hp with ⟨hpS, hfp⟩
      rcases mem_sigma.mp hpS with ⟨hρ₁, _⟩
      have hρ₁_free : #ρ₁.free = ℓ₁ :=
        PartialAssignment.mem_withFree.mp (mem_balancedWithFree.mp hρ₁).1
      dsimp only [f] at hfp
      simp only [hρ₁_free, ↓reduceDIte] at hfp
      let ρ₁' := mkBalPartial (univ.filter fun i ↦ ρ₁ i = some true)
        (univ.filter fun i ↦ ρ₁ i = some false)
      have hρ₁_eq : ρ₁' = ρ₁ := by
        ext i; simp only [ρ₁', mkBalPartial, mem_filter, mem_univ, true_and]
        rcases ρ₁ i with _ | (_ | _) <;> simp
      ext1
      · exact hρ₁_eq
      · rw [heq_iff_eq]
        have hfr' : #ρ₁'.free = ℓ₁ := by rw [hρ₁_eq]; exact hρ₁_free
        change (if hρ₁' : #ρ₁'.free = ℓ₁ then
            fun j ↦ ρ (freeEquiv ρ₁' hρ₁' j).1 else fun _ ↦ none) = ρ₂
        simp only [hfr', ↓reduceDIte]
        ext j
        have heq_e := freeEquiv_val_congr hρ₁_eq hfr' hρ₁_free j
        rw [heq_e, ← hfp, composeBal]
        simp only [(freeEquiv ρ₁ hρ₁_free j).2, ↓reduceDIte]
        simp
    · intro ⟨q₁, q₂⟩ hq
      rcases mem_product.mp hq with ⟨hq₁, hq₂⟩
      rcases mem_powersetCard.mp hq₁ with ⟨hq₁_sub, _⟩
      rcases mem_powersetCard.mp hq₂ with ⟨hq₂_sub, _⟩
      have hdisj_q : Disjoint q₁ q₂ := Finset.disjoint_of_subset_left hq₁_sub
        (Finset.disjoint_of_subset_right hq₂_sub hTF_disj)
      ext1 <;> dsimp only
      · exact mkBalPartial_true q₁ q₂
      · exact mkBalPartial_false q₁ q₂ hdisj_q
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul]

/-- Exact two-step balanced restriction composition identity: sampling `ρ₁ ∈ balancedWithFree n ℓ₁`
and then `ρ₂ ∈ balancedWithFree ℓ₁ ℓ` on `ρ₁.free` yields the uniform distribution on
`balancedWithFree n ℓ`. -/
theorem balancedWithFreeProb_compose {n ℓ₁ ℓ : ℕ} (hℓ : ℓ ≤ ℓ₁) (hℓ₁n : ℓ₁ ≤ n)
    (heven₁ : Even (n - ℓ₁)) (heven : Even (n - ℓ))
    (ev : PartialAssignment (Fin n) → Prop) :
    balancedWithFreeProb n ℓ ev =
      (∑ ρ₁ ∈ balancedWithFree n ℓ₁,
        if h : #ρ₁.free = ℓ₁ then
          balancedWithFreeProb ℓ₁ ℓ (fun ρ₂ ↦ ev (composeBal ρ₁ h ρ₂))
        else 0) / (#(balancedWithFree n ℓ₁) : ℝ) := by
  classical
  have h1 := balancedWithFree_sigma_card hℓ hℓ₁n heven₁ heven ev
  have htot := balancedWithFree_sigma_card hℓ hℓ₁n heven₁ heven (fun _ ↦ True)
  have h1_r : (∑ ρ₁ ∈ balancedWithFree n ℓ₁,
      if h : #ρ₁.free = ℓ₁ then
        (#((balancedWithFree ℓ₁ ℓ).filter fun ρ₂ ↦ ev (composeBal ρ₁ h ρ₂)) : ℝ)
      else 0) =
      (#((balancedWithFree n ℓ).filter ev) : ℝ) *
        ((((n - ℓ) / 2).choose ((n - ℓ₁) / 2) : ℕ) : ℝ) ^ 2 := by
    have h1c := congrArg (Nat.cast (R := ℝ)) h1
    simp only [Nat.cast_sum, apply_dite (Nat.cast (R := ℝ)), Nat.cast_zero,
      Nat.cast_mul, Nat.cast_pow] at h1c
    exact h1c
  have htot_r : (#(balancedWithFree n ℓ₁) : ℝ) * (#(balancedWithFree ℓ₁ ℓ) : ℝ) =
      (#(balancedWithFree n ℓ) : ℝ) *
        ((((n - ℓ) / 2).choose ((n - ℓ₁) / 2) : ℕ) : ℝ) ^ 2 := by
    have hsum_all : (∑ ρ₁ ∈ balancedWithFree n ℓ₁,
        if _h : #ρ₁.free = ℓ₁ then #(balancedWithFree ℓ₁ ℓ) else 0) =
        #(balancedWithFree n ℓ₁) * #(balancedWithFree ℓ₁ ℓ) := by
      have hterm : ∀ ρ₁ ∈ balancedWithFree n ℓ₁,
          (if _h : #ρ₁.free = ℓ₁ then #(balancedWithFree ℓ₁ ℓ) else 0) =
            #(balancedWithFree ℓ₁ ℓ) := fun ρ₁ hρ₁ ↦ by
        have hfr := PartialAssignment.mem_withFree.mp (mem_balancedWithFree.mp hρ₁).1
        simp [hfr]
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul]
    simp only [filter_true] at htot
    rw [hsum_all] at htot
    exact_mod_cast htot
  have hch_pos : (0 : ℝ) < ((((n - ℓ) / 2).choose ((n - ℓ₁) / 2) : ℕ) : ℝ) ^ 2 := by
    have hle : (n - ℓ₁) / 2 ≤ (n - ℓ) / 2 := Nat.div_le_div_right (by omega)
    exact_mod_cast pow_pos (Nat.choose_pos hle) 2
  rw [balancedWithFreeProb_eq_card_div]
  have hterm : (∑ ρ₁ ∈ balancedWithFree n ℓ₁,
      if h : #ρ₁.free = ℓ₁ then
        balancedWithFreeProb ℓ₁ ℓ (fun ρ₂ ↦ ev (composeBal ρ₁ h ρ₂))
      else 0) =
      (∑ ρ₁ ∈ balancedWithFree n ℓ₁,
        if h : #ρ₁.free = ℓ₁ then
          (#((balancedWithFree ℓ₁ ℓ).filter fun ρ₂ ↦ ev (composeBal ρ₁ h ρ₂)) : ℝ)
        else 0) / (#(balancedWithFree ℓ₁ ℓ) : ℝ) := by
    rw [sum_div]
    refine sum_congr rfl fun ρ₁ _ ↦ ?_
    split_ifs
    · exact balancedWithFreeProb_eq_card_div _ _ _
    · simp
  rw [hterm, h1_r, div_div, mul_comm (#(balancedWithFree ℓ₁ ℓ) : ℝ), htot_r,
    mul_div_mul_right _ _ hch_pos.ne']

end Papers.lipics_ccc_2019_23



module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Rosenthal, "Beating Treewidth for
   Average-Case Subgraph Isomorphism", lipics-ipec-2019-24, DOI:
   https://doi.org/10.4230/LIPIcs.IPEC.2019.24. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.lipics_ipec_2019_24.HammingKappa

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hamming Graph Lower Bounds, Blow-up Embedding, and Theorem 1.4

This module formalizes the remaining Section 5.2 results (even-`q` blow-up embedding and hypercube
prefix cut bound) and Section 5.3 / Theorem 1.4 of Rosenthal (IPEC 2019) unconditionally under
standard Lean axioms:

* `uniformHammingGraph_isMinor_blowup_hypercubeGraph`: `K_{2p}^d` is a minor of `Q_d^{(p^d)}`.
* `hypercube_prefix_cut_le`: lexicographic prefix cut `e(G(a), Q_d \ G(a)) ≤ 2^d`.
* `uniformHammingGraph_cut_mul_ge` and `edgeExpansion_uniformHammingGraph_ge`: canonical
  bit-fixing paths give `|S| · |Sᶜ| ≤ q^{d - 1} · e(S, Sᶜ)` and `h(K_q^d) ≥ q / 2`.
* `kappa_uniformHammingGraph_ge`, `kappa_uniformHammingGraph_theta`, `kappa_hypercubeGraph_theta`:
  Theorem 1.4, `(1 / 6) · q^d / d ≤ κ(K_q^d) ≤ 4 · q^d / d` for `d ≥ 1, q ≥ 2, q^d ≥ 3`.
-/

open SimpleGraph

namespace Papers.lipics_ipec_2019_24

public section

/-! ### Section 5.2 (continued): Blow-up Embedding and Lexicographic Prefix Cut -/

section BlowupAndPrefixCut

/-- **Section 5.2 (even-`q` blow-up embedding)**: for every `d ≥ 0` and `p ≥ 1`, `K_{2p}^d` is a
subgraph (hence minor) of `Q_d^{(p^d)}`. -/
theorem uniformHammingGraph_isMinor_blowup_hypercubeGraph (d p : ℕ) (hp : 1 ≤ p) :
    SimpleGraph.IsMinor (uniformHammingGraph d (2 * p)) (blowup (hypercubeGraph d) (p ^ d)) := by
  let eFin : (Fin d → Fin p) ≃ Fin (p ^ d) :=
    (Fintype.equivFin (Fin d → Fin p)).trans (finCongr (by simp))
  let splitBit (a : Fin (2 * p)) : Bool := decide (p ≤ a.val)
  let splitRem (a : Fin (2 * p)) : Fin p := ⟨a.val % p, Nat.mod_lt a.val (by omega)⟩
  let f : (Fin d → Fin (2 * p)) → (Fin d → Bool) × Fin (p ^ d) :=
    fun x => (fun i => splitBit (x i), eFin (fun i => splitRem (x i)))
  have hf_inj : Function.Injective f := by
    intro x y hEq
    simp only [f, Prod.mk.injEq] at hEq
    have hbit := congrFun hEq.1
    have hrem := congrFun (eFin.injective hEq.2)
    funext i
    have hb := hbit i
    have hr := congrArg Fin.val (hrem i)
    dsimp only [splitBit, splitRem] at hb hr
    apply Fin.ext
    have hxlt : (x i).val < 2 * p := (x i).isLt
    have hylt : (y i).val < 2 * p := (y i).isLt
    by_cases hxp : p ≤ (x i).val
    · have hyp : p ≤ (y i).val := by simpa [hxp] using hb.symm
      have hxm : (x i).val % p = (x i).val - p := by
        rw [Nat.mod_eq_sub_mod hxp, Nat.mod_eq_of_lt (by omega)]
      have hym : (y i).val % p = (y i).val - p := by
        rw [Nat.mod_eq_sub_mod hyp, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hyp : ¬ p ≤ (y i).val := by simpa [hxp] using hb.symm
      have hxm : (x i).val % p = (x i).val := Nat.mod_eq_of_lt (by omega)
      have hym : (y i).val % p = (y i).val := Nat.mod_eq_of_lt (by omega)
      omega
  refine SimpleGraph.IsMinor.of_injective_of_adj (f := f) hf_inj ?_
  intro x y hadj
  rw [blowup_adj]
  refine ⟨fun h => hadj.ne (hf_inj h), ?_⟩
  obtain ⟨i, hne, hrest⟩ := hadj
  by_cases hbi : splitBit (x i) = splitBit (y i)
  · left
    dsimp only [f]
    funext j
    by_cases hji : j = i
    · subst hji; exact hbi
    · rw [hrest j hji]
  · right
    dsimp only [f]
    exact ⟨i, hbi, fun j hji => by dsimp only; rw [hrest j hji]⟩

/-- Binary value of a Boolean vector `x : Fin d → Bool` (`∑_i (if x i then 2^i else 0)`), giving
the standard lexicographic ordering on `Q_d`. -/
def bitVecVal : {d : ℕ} → (Fin d → Bool) → ℕ
  | 0, _ => 0
  | d + 1, x => (if x (Fin.last d) then 2 ^ d else 0) + bitVecVal (fun i : Fin d => x i.castSucc)

theorem bitVecVal_lt {d : ℕ} (x : Fin d → Bool) : bitVecVal x < 2 ^ d := by
  induction d with
  | zero => simp [bitVecVal]
  | succ d ih =>
    simp only [bitVecVal]
    have h := ih (fun i : Fin d => x i.castSucc)
    cases x (Fin.last d)
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      calc bitVecVal (fun i : Fin d => x i.castSucc) < 2 ^ d := h
        _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ d)
    · simp only [↓reduceIte, pow_succ]
      omega

/-- **Section 5.2 (hypercube lexicographic prefix cut)**: for every `d : ℕ` and `a : ℕ`, the
prefix `G(a) = {x ∈ Q_d | bitVecVal x < a}` has cut size `e(G(a), Q_d \ G(a)) ≤ 2^d`. -/
theorem hypercube_prefix_cut_le (d a : ℕ) :
    ((hypercubeGraph d).interedges
      (Finset.univ.filter fun x : Fin d → Bool => bitVecVal x < a)
      (Finset.univ.filter fun x : Fin d → Bool => bitVecVal x < a)ᶜ).card ≤ 2 ^ d := by
  classical
  induction d generalizing a with
  | zero =>
    have hsub : (hypercubeGraph 0).interedges
        (Finset.univ.filter fun x : Fin 0 → Bool => bitVecVal x < a)
        (Finset.univ.filter fun x : Fin 0 → Bool => bitVecVal x < a)ᶜ = ∅ := by
      ext ⟨x, y⟩
      simp only [SimpleGraph.mem_interedges_iff, Finset.notMem_empty, iff_false]
      rintro ⟨_, _, ⟨i, _, _⟩⟩
      exact i.elim0
    rw [hsub, Finset.card_empty]; exact Nat.zero_le _
  | succ d ih =>
    let S := Finset.univ.filter fun x : Fin (d + 1) → Bool => bitVecVal x < a
    let topCut := ((hypercubeGraph (d + 1)).interedges S Sᶜ).filter
      (fun p => p.1 (Fin.last d) ≠ p.2 (Fin.last d))
    let botCut := ((hypercubeGraph (d + 1)).interedges S Sᶜ).filter
      (fun p => p.1 (Fin.last d) = p.2 (Fin.last d))
    have hsplit : ((hypercubeGraph (d + 1)).interedges S Sᶜ).card = topCut.card + botCut.card := by
      have hu : (hypercubeGraph (d + 1)).interedges S Sᶜ = topCut ∪ botCut := by
        ext p; simp only [topCut, botCut, Finset.mem_union, Finset.mem_filter]; tauto
      have hd : Disjoint topCut botCut := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [hu, Finset.card_union_of_disjoint hd]
    have htop_le : topCut.card ≤ 2 ^ d := by
      have hcard_fin : (Finset.univ : Finset (Fin d → Bool)).card = 2 ^ d := by
        simp
      rw [← hcard_fin]
      refine Finset.card_le_card_of_injOn (fun p => fun i : Fin d => p.1 i.castSucc)
        (fun _ _ => Finset.mem_univ _) ?_
      intro p₁ hp₁ p₂ hp₂ hEq
      rw [Finset.mem_coe] at hp₁ hp₂
      obtain ⟨hinter1, hne1⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨hinter2, hne2⟩ := Finset.mem_filter.mp hp₂
      obtain ⟨hS1, hSc1, hadj1⟩ := (SimpleGraph.mem_interedges_iff _).mp hinter1
      obtain ⟨hS2, hSc2, hadj2⟩ := (SimpleGraph.mem_interedges_iff _).mp hinter2
      have hbits : ∀ p : (Fin (d + 1) → Bool) × (Fin (d + 1) → Bool),
          p.1 ∈ S → p.2 ∈ Sᶜ → (hypercubeGraph (d + 1)).Adj p.1 p.2 →
          p.1 (Fin.last d) ≠ p.2 (Fin.last d) →
          p.1 (Fin.last d) = false ∧ p.2 (Fin.last d) = true ∧
          ∀ i : Fin d, p.1 i.castSucc = p.2 i.castSucc := by
        intro p h1 h2 hadj hne
        obtain ⟨j, hjne, hrest⟩ := hadj
        have hj : j = Fin.last d := by
          by_contra h; exact hne (hrest (Fin.last d) (Ne.symm h))
        subst hj
        have hagree : ∀ i : Fin d, p.1 i.castSucc = p.2 i.castSucc :=
          fun i => hrest i.castSucc (Fin.castSucc_lt_last i).ne
        have hlt1 : bitVecVal p.1 < a := (Finset.mem_filter.mp h1).2
        have hge2 : a ≤ bitVecVal p.2 := by
          have := Finset.mem_compl.mp h2
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
          exact this
        have hval_eq : bitVecVal (fun i : Fin d => p.1 i.castSucc) =
            bitVecVal (fun i : Fin d => p.2 i.castSucc) := by
          congr 1; funext i; exact hagree i
        simp only [bitVecVal] at hlt1 hge2
        cases h1b : p.1 (Fin.last d) <;> cases h2b : p.2 (Fin.last d)
        · exact (hne (h1b.trans h2b.symm)).elim
        · exact ⟨rfl, rfl, hagree⟩
        · simp [h1b, h2b, hval_eq] at hlt1 hge2; omega
        · exact (hne (h1b.trans h2b.symm)).elim
      obtain ⟨hb1_1, hb1_2, hag1⟩ := hbits p₁ hS1 hSc1 hadj1 hne1
      obtain ⟨hb2_1, hb2_2, hag2⟩ := hbits p₂ hS2 hSc2 hadj2 hne2
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
      · refine Fin.lastCases ?_ (fun i => congrFun hEq i) j
        exact hb1_1.trans hb2_1.symm
      · refine Fin.lastCases ?_ (fun i => ?_) j
        · exact hb1_2.trans hb2_2.symm
        · exact (hag1 i).symm.trans ((congrFun hEq i).trans (hag2 i))
    have hbot_le : botCut.card ≤ 2 ^ d := by
      by_cases ha : a ≤ 2 ^ d
      · refine le_trans ?_ (ih a)
        refine Finset.card_le_card_of_injOn
          (fun p => (fun i : Fin d => p.1 i.castSucc, fun i : Fin d => p.2 i.castSucc)) ?_ ?_
        · intro p hp
          rw [Finset.mem_coe] at hp ⊢
          obtain ⟨hinter, heq⟩ := Finset.mem_filter.mp hp
          obtain ⟨hS1, hSc2, hadj⟩ := (SimpleGraph.mem_interedges_iff _).mp hinter
          have hlt1 : bitVecVal p.1 < a := (Finset.mem_filter.mp hS1).2
          have hge2 : a ≤ bitVecVal p.2 := by
            have := Finset.mem_compl.mp hSc2
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this; exact this
          have h1f : p.1 (Fin.last d) = false := by
            cases hb : p.1 (Fin.last d)
            · rfl
            · simp only [bitVecVal, hb, ↓reduceIte] at hlt1; omega
          have h2f : p.2 (Fin.last d) = false := heq.symm.trans h1f
          refine (SimpleGraph.mem_interedges_iff _).mpr ⟨?_, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simpa [bitVecVal, h1f] using hlt1
          · rw [Finset.mem_compl]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
            simpa [bitVecVal, h2f] using hge2
          · obtain ⟨j, hjne, hrest⟩ := hadj
            revert hjne hrest
            refine Fin.lastCases ?_ (fun i hjne hrest => ⟨i, hjne, fun k hk => ?_⟩) j
            · intro hjne _; exact (hjne heq).elim
            · exact hrest k.castSucc (fun h => hk (Fin.castSucc_inj.mp h))
        · intro p₁ hp₁ p₂ hp₂ hEq
          rw [Finset.mem_coe] at hp₁ hp₂
          obtain ⟨hinter1, heq1⟩ := Finset.mem_filter.mp hp₁
          obtain ⟨hinter2, heq2⟩ := Finset.mem_filter.mp hp₂
          have h1f : p₁.1 (Fin.last d) = false := by
            have hlt := (Finset.mem_filter.mp ((SimpleGraph.mem_interedges_iff _).mp hinter1).1).2
            cases hb : p₁.1 (Fin.last d)
            · rfl
            · simp only [bitVecVal, hb, ↓reduceIte] at hlt; omega
          have h2f : p₂.1 (Fin.last d) = false := by
            have hlt := (Finset.mem_filter.mp ((SimpleGraph.mem_interedges_iff _).mp hinter2).1).2
            cases hb : p₂.1 (Fin.last d)
            · rfl
            · simp only [bitVecVal, hb, ↓reduceIte] at hlt; omega
          obtain ⟨hEq1, hEq2⟩ := Prod.mk.inj hEq
          refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
          · exact Fin.lastCases (h1f.trans h2f.symm) (fun i => congrFun hEq1 i) j
          · exact Fin.lastCases ((heq1.symm.trans h1f).trans (heq2.symm.trans h2f).symm)
              (fun i => congrFun hEq2 i) j
      · refine le_trans ?_ (ih (a - 2 ^ d))
        refine Finset.card_le_card_of_injOn
          (fun p => (fun i : Fin d => p.1 i.castSucc, fun i : Fin d => p.2 i.castSucc)) ?_ ?_
        · intro p hp
          rw [Finset.mem_coe] at hp ⊢
          obtain ⟨hinter, heq⟩ := Finset.mem_filter.mp hp
          obtain ⟨hS1, hSc2, hadj⟩ := (SimpleGraph.mem_interedges_iff _).mp hinter
          have hlt1 : bitVecVal p.1 < a := (Finset.mem_filter.mp hS1).2
          have hge2 : a ≤ bitVecVal p.2 := by
            have := Finset.mem_compl.mp hSc2
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this; exact this
          have h2t : p.2 (Fin.last d) = true := by
            cases hb : p.2 (Fin.last d)
            · simp only [bitVecVal, hb, Bool.false_eq_true, ↓reduceIte, zero_add] at hge2
              have := bitVecVal_lt (fun i : Fin d => p.2 i.castSucc); omega
            · rfl
          have h1t : p.1 (Fin.last d) = true := heq.trans h2t
          refine (SimpleGraph.mem_interedges_iff _).mpr ⟨?_, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have ha' : 2 ^ d < a := Nat.lt_of_not_le ha
            dsimp only
            simp only [bitVecVal, h1t, ↓reduceIte] at hlt1; omega
          · rw [Finset.mem_compl]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
            simp only [bitVecVal, h2t, ↓reduceIte] at hge2; omega
          · obtain ⟨j, hjne, hrest⟩ := hadj
            revert hjne hrest
            refine Fin.lastCases ?_ (fun i hjne hrest => ⟨i, hjne, fun k hk => ?_⟩) j
            · intro hjne _; exact (hjne heq).elim
            · exact hrest k.castSucc (fun h => hk (Fin.castSucc_inj.mp h))
        · intro p₁ hp₁ p₂ hp₂ hEq
          rw [Finset.mem_coe] at hp₁ hp₂
          obtain ⟨hinter1, heq1⟩ := Finset.mem_filter.mp hp₁
          obtain ⟨hinter2, heq2⟩ := Finset.mem_filter.mp hp₂
          have h1t : p₁.2 (Fin.last d) = true := by
            have hge : a ≤ bitVecVal p₁.2 := by
              have := Finset.mem_compl.mp ((SimpleGraph.mem_interedges_iff _).mp hinter1).2.1
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
              exact this
            cases hb : p₁.2 (Fin.last d)
            · simp only [bitVecVal, hb, Bool.false_eq_true, ↓reduceIte, zero_add] at hge
              have := bitVecVal_lt (fun i : Fin d => p₁.2 i.castSucc); omega
            · rfl
          have h2t : p₂.2 (Fin.last d) = true := by
            have hge : a ≤ bitVecVal p₂.2 := by
              have := Finset.mem_compl.mp ((SimpleGraph.mem_interedges_iff _).mp hinter2).2.1
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
              exact this
            cases hb : p₂.2 (Fin.last d)
            · simp only [bitVecVal, hb, Bool.false_eq_true, ↓reduceIte, zero_add] at hge
              have := bitVecVal_lt (fun i : Fin d => p₂.2 i.castSucc); omega
            · rfl
          obtain ⟨hEq1, hEq2⟩ := Prod.mk.inj hEq
          refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
          · exact Fin.lastCases ((heq1.trans h1t).trans (heq2.trans h2t).symm)
              (fun i => congrFun hEq1 i) j
          · exact Fin.lastCases (h1t.trans h2t.symm) (fun i => congrFun hEq2 i) j
    rw [hsplit, pow_succ]
    omega

end BlowupAndPrefixCut

/-! ### Section 5.3 & Theorem 1.4: Edge Expansion and Lower Bound for $K_q^d$ -/

section HammingLowerBound

/-- **Canonical bit-fixing paths on `K_q^d`**: for every `S ⊆ (Fin d → Fin q)`,
`|S| · |Sᶜ| ≤ q^{d - 1} · e(S, Sᶜ)`. -/
theorem uniformHammingGraph_cut_mul_ge (d q : ℕ) (S : Finset (Fin d → Fin q)) :
    S.card * (Sᶜ).card ≤ q ^ (d - 1) * ((uniformHammingGraph d q).interedges S Sᶜ).card := by
  classical
  let hybrid (x y : Fin d → Fin q) (t : ℕ) : Fin d → Fin q :=
    fun j => if j.val < t then y j else x j
  have hcross : ∀ x ∈ S, ∀ y ∈ Sᶜ,
      ∃ i : Fin d, hybrid x y i.val ∈ S ∧ hybrid x y (i.val + 1) ∈ Sᶜ ∧
        (uniformHammingGraph d q).Adj (hybrid x y i.val) (hybrid x y (i.val + 1)) := by
    intro x hx y hy
    have hex : ∃ t : ℕ, t ≤ d ∧ hybrid x y t ∈ Sᶜ := by
      refine ⟨d, le_rfl, ?_⟩
      have : hybrid x y d = y := by funext j; simp [hybrid, j.isLt]
      rwa [this]
    let t0 := Nat.find hex
    have ht0 := Nat.find_spec hex
    have ht0_pos : 0 < t0 := by
      by_contra h0
      have h0' : t0 = 0 := by omega
      have : hybrid x y t0 = x := by funext j; simp [hybrid, h0']
      have hxc : x ∈ Sᶜ := this ▸ ht0.2
      exact Finset.mem_compl.mp hxc hx
    let i : Fin d := ⟨t0 - 1, by omega⟩
    have hi_in : hybrid x y i.val ∈ S := by
      by_contra hnot
      have hcompl : hybrid x y i.val ∈ Sᶜ := Finset.mem_compl.mpr hnot
      have hmin := Nat.find_min' hex ⟨by omega, hcompl⟩
      dsimp only [i] at hmin
      omega
    have hi1_out : hybrid x y (i.val + 1) ∈ Sᶜ := by
      have : i.val + 1 = t0 := by dsimp [i]; omega
      rw [this]; exact ht0.2
    have hne : hybrid x y i.val ≠ hybrid x y (i.val + 1) := by
      intro hEq; rw [hEq] at hi_in; exact Finset.mem_compl.mp hi1_out hi_in
    have hxi_ne : x i ≠ y i := by
      intro hEq; apply hne; funext j
      dsimp only [hybrid]
      by_cases hlt : j.val < i.val
      · have hlt2 : j.val < i.val + 1 := by omega
        simp [hlt, hlt2]
      · by_cases heq : j.val = i.val
        · have hj : j = i := Fin.ext heq
          subst hj
          simp [hEq]
        · have hnot2 : ¬ j.val < i.val + 1 := by omega
          simp [hlt, hnot2]
    refine ⟨i, hi_in, hi1_out, i, ?_, fun j hji => ?_⟩
    · simp [hybrid, hxi_ne]
    · dsimp only [hybrid]
      have hval_ne : j.val ≠ i.val := fun h => hji (Fin.ext h)
      by_cases hlt : j.val < i.val
      · have hlt2 : j.val < i.val + 1 := by omega
        simp [hlt, hlt2]
      · have hnot2 : ¬ j.val < i.val + 1 := by omega
        simp [hlt, hnot2]
  let crossEdge (p : (Fin d → Fin q) × (Fin d → Fin q)) :
      (Fin d → Fin q) × (Fin d → Fin q) :=
    if h : p.1 ∈ S ∧ p.2 ∈ Sᶜ then
      let i := (hcross p.1 h.1 p.2 h.2).choose
      (hybrid p.1 p.2 i.val, hybrid p.1 p.2 (i.val + 1))
    else p
  have hmaps : ∀ p ∈ S ×ˢ Sᶜ, crossEdge p ∈ (uniformHammingGraph d q).interedges S Sᶜ := by
    intro p hp
    have h12 : p.1 ∈ S ∧ p.2 ∈ Sᶜ := Finset.mem_product.mp hp
    dsimp only [crossEdge]
    simp only [h12]
    have hspec := (hcross p.1 h12.1 p.2 h12.2).choose_spec
    exact (SimpleGraph.mem_interedges_iff _).mpr ⟨hspec.1, hspec.2.1, hspec.2.2⟩
  have hfiber : ∀ e ∈ (uniformHammingGraph d q).interedges S Sᶜ,
      ((S ×ˢ Sᶜ).filter fun p => crossEdge p = e).card ≤ q ^ (d - 1) := by
    rintro ⟨u, v⟩ he
    obtain ⟨_, _, hadj⟩ := (SimpleGraph.mem_interedges_iff _).mp he
    obtain ⟨i₀, hi₀_ne, hi₀_rest⟩ := hadj
    have hcard_free :
        (Finset.univ : Finset ({j : Fin d // j ≠ i₀} → Fin q)).card = q ^ (d - 1) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      congr 1
      have h1 : Fintype.card {j : Fin d // j ≠ i₀} = (Finset.univ.erase i₀).card := by
        rw [Fintype.card_subtype, Finset.filter_ne']
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    rw [← hcard_free]
    refine Finset.card_le_card_of_injOn
      (fun p => fun j : {j : Fin d // j ≠ i₀} => if j.1.val < i₀.val then p.1 j.1 else p.2 j.1)
      (fun _ _ => Finset.mem_univ _) ?_
    intro p₁ hp₁ p₂ hp₂ hEq
    rw [Finset.mem_coe] at hp₁ hp₂
    obtain ⟨hp₁_mem, hp₁_eq⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hp₂_mem, hp₂_eq⟩ := Finset.mem_filter.mp hp₂
    have hrec : ∀ p : (Fin d → Fin q) × (Fin d → Fin q),
        p ∈ S ×ˢ Sᶜ → crossEdge p = (u, v) →
        (∀ j : Fin d, i₀.val ≤ j.val → p.1 j = u j) ∧
        (∀ j : Fin d, j.val < i₀.val → p.2 j = u j) ∧
        p.2 i₀ = v i₀ := by
      intro p hp hce
      have h12 : p.1 ∈ S ∧ p.2 ∈ Sᶜ := Finset.mem_product.mp hp
      have hce' : (hybrid p.1 p.2 ((hcross p.1 h12.1 p.2 h12.2).choose).val,
          hybrid p.1 p.2 (((hcross p.1 h12.1 p.2 h12.2).choose).val + 1)) = (u, v) := by
        dsimp only [crossEdge] at hce
        split_ifs at hce
        exact hce
      rw [Prod.mk.injEq] at hce'
      set i := (hcross p.1 h12.1 p.2 h12.2).choose
      have hi_eq : i = i₀ := by
        by_contra hne
        have h1 := congrFun hce'.1 i₀
        have h2 := congrFun hce'.2 i₀
        have hval_ne : i₀.val ≠ i.val := fun h => hne (Fin.ext h.symm)
        dsimp only [hybrid] at h1 h2
        by_cases hlt : i₀.val < i.val
        · have hlt2 : i₀.val < i.val + 1 := by omega
          simp only [hlt, hlt2, ↓reduceIte] at h1 h2
          exact hi₀_ne (h1.symm.trans h2)
        · have hnot2 : ¬ i₀.val < i.val + 1 := by omega
          simp only [hlt, hnot2, ↓reduceIte] at h1 h2
          exact hi₀_ne (h1.symm.trans h2)
      rw [hi_eq] at hce'
      refine ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩
      · have h := congrFun hce'.1 j
        have hnot : ¬ j.val < i₀.val := by omega
        simpa [hybrid, hnot] using h
      · have h := congrFun hce'.1 j
        simpa [hybrid, hj] using h
      · have h := congrFun hce'.2 i₀
        simpa [hybrid] using h
    obtain ⟨h1x, h1y, h1i⟩ := hrec p₁ hp₁_mem hp₁_eq
    obtain ⟨h2x, h2y, h2i⟩ := hrec p₂ hp₂_mem hp₂_eq
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · by_cases hj : j.val < i₀.val
      · have hne : j ≠ i₀ := fun h => (h ▸ hj).false
        have h := congrFun hEq ⟨j, hne⟩
        simpa [hj] using h
      · exact (h1x j (by omega)).trans (h2x j (by omega)).symm
    · by_cases hj : j.val < i₀.val
      · exact (h1y j hj).trans (h2y j hj).symm
      · by_cases hji : j = i₀
        · subst hji; exact h1i.trans h2i.symm
        · have h := congrFun hEq ⟨j, hji⟩
          simpa [hj] using h
  calc S.card * (Sᶜ).card
      = (S ×ˢ Sᶜ).card := (Finset.card_product S Sᶜ).symm
    _ = ∑ e ∈ (uniformHammingGraph d q).interedges S Sᶜ,
          ((S ×ˢ Sᶜ).filter fun p => crossEdge p = e).card := by
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
    _ ≤ ∑ _e ∈ (uniformHammingGraph d q).interedges S Sᶜ, q ^ (d - 1) :=
        Finset.sum_le_sum hfiber
    _ = q ^ (d - 1) * ((uniformHammingGraph d q).interedges S Sᶜ).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Section 5.3**: the edge expansion of `K_q^d` satisfies `h(K_q^d) ≥ q / 2` for `d ≥ 1, q ≥ 2`.
-/
theorem edgeExpansion_uniformHammingGraph_ge (d q : ℕ) (hd : 1 ≤ d) (hq : 2 ≤ q) :
    (q : ℝ) / 2 ≤ edgeExpansion (uniformHammingGraph d q) := by
  have hcard : 2 ≤ Fintype.card (Fin d → Fin q) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have h1 : 2 ^ 1 ≤ q ^ d :=
      Nat.pow_le_pow_left hq 1 |>.trans (Nat.pow_le_pow_right (by omega) hd)
    omega
  apply le_edgeExpansion_of_forall (uniformHammingGraph d q) hcard
  intro S hS1 hS2
  have hcut := uniformHammingGraph_cut_mul_ge d q S
  have htot : Fintype.card (Fin d → Fin q) = q ^ d := by
    simp
  have hcompl : S.card + (Sᶜ).card = q ^ d := by
    rw [← htot]; exact Finset.card_add_card_compl S
  have hSc_ge : q ^ d ≤ 2 * (Sᶜ).card := by rw [htot] at hS2; omega
  have hqpow : q ^ d = q ^ (d - 1) * q := by
    have : d - 1 + 1 = d := by omega
    conv_lhs => rw [← this, pow_succ]
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ (by norm_num) hSpos]
  have hcutR : (S.card : ℝ) * ((Sᶜ).card : ℝ) ≤
      (q : ℝ) ^ (d - 1) * (((uniformHammingGraph d q).interedges S Sᶜ).card : ℝ) := by
    exact_mod_cast hcut
  have hScR : (q : ℝ) ^ d ≤ 2 * ((Sᶜ).card : ℝ) := by exact_mod_cast hSc_ge
  have hqpowR : (q : ℝ) ^ d = (q : ℝ) ^ (d - 1) * (q : ℝ) := by exact_mod_cast hqpow
  have hqpos : (0 : ℝ) < (q : ℝ) ^ (d - 1) := by positivity
  nlinarith

/-- **Theorem 1.4 (lower bound)**: for every `d ≥ 1, q ≥ 2` with `q^d ≥ 3`,
`(1 / 6) · q^d / d ≤ κ(K_q^d)`. -/
theorem kappa_uniformHammingGraph_ge (d q : ℕ) (hd : 1 ≤ d) (hq : 2 ≤ q) (h3 : 3 ≤ q ^ d) :
    (1 / 6 : ℝ) * (q : ℝ) ^ d / (d : ℝ) ≤ kappa (uniformHammingGraph d q) := by
  have hcard : 3 ≤ Fintype.card (Fin d → Fin q) := by
    simpa [Fintype.card_fun, Fintype.card_fin] using h3
  have hnoiso : ∀ v : Fin d → Fin q, 0 < (uniformHammingGraph d q).degree v := fun v => by
    rw [SimpleGraph.degree_uniformHammingGraph]
    exact Nat.mul_pos (by omega) hd
  have hth := kappa_ge_edgeExpansion_div (uniformHammingGraph d q) hcard hnoiso
  have hexp := edgeExpansion_uniformHammingGraph_ge d q hd hq
  have hmaxdeg : (uniformHammingGraph d q).maxDegree = (q - 1) * d :=
    SimpleGraph.maxDegree_uniformHammingGraph d (by omega)
  have hcard_eq : (Fintype.card (Fin d → Fin q) : ℝ) = (q : ℝ) ^ d := by
    simp
  rw [hcard_eq, hmaxdeg] at hth
  refine le_trans ?_ hth
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqm1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqm1_le : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by
    have : q - 1 ≤ q := Nat.sub_le q 1
    exact_mod_cast this
  have h1 : (q : ℝ) ^ d * ((q : ℝ) / 2) / (3 * (((q - 1) * d : ℕ) : ℝ)) ≤
      (q : ℝ) ^ d * edgeExpansion (uniformHammingGraph d q) / (3 * (((q - 1) * d : ℕ) : ℝ)) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity)
  refine le_trans ?_ h1
  rw [Nat.cast_mul, div_le_div_iff₀ hd_pos (by positivity)]
  have hqpow_nn : (0 : ℝ) ≤ (q : ℝ) ^ d := by positivity
  have hprod_le : ((q - 1 : ℕ) : ℝ) * (d : ℝ) ≤ (q : ℝ) * (d : ℝ) :=
    mul_le_mul_of_nonneg_right hqm1_le hd_pos.le
  nlinarith

/-- **Theorem 1.4 ($\kappa(K_q^d) = \Theta(q^d / d)$)**: for every `d ≥ 1, q ≥ 2` with `q^d ≥ 3`,
`(1 / 6) · q^d / d ≤ κ(K_q^d) ≤ 4 · q^d / d`. -/
theorem kappa_uniformHammingGraph_theta (d q : ℕ) (hd : 1 ≤ d) (hq : 2 ≤ q) (h3 : 3 ≤ q ^ d) :
    (1 / 6 : ℝ) * (q : ℝ) ^ d / (d : ℝ) ≤ kappa (uniformHammingGraph d q) ∧
      kappa (uniformHammingGraph d q) ≤ 4 * (q : ℝ) ^ d / (d : ℝ) :=
  ⟨kappa_uniformHammingGraph_ge d q hd hq h3, kappa_uniformHammingGraph_le d q hd hq⟩

/-- **Hypercube corollary of Theorem 1.4 ($\kappa(Q_d) = \Theta(2^d / d)$)**: for every `d ≥ 2`,
`(1 / 6) · 2^d / d ≤ κ(Q_d) ≤ 4 · 2^d / d`. -/
theorem kappa_hypercubeGraph_theta (d : ℕ) (hd : 2 ≤ d) :
    (1 / 6 : ℝ) * (2 : ℝ) ^ d / (d : ℝ) ≤ kappa (hypercubeGraph d) ∧
      kappa (hypercubeGraph d) ≤ 4 * (2 : ℝ) ^ d / (d : ℝ) := by
  have hiso := SimpleGraph.uniformHammingGraphTwoIsoHypercubeGraph d
  have hminor1 : SimpleGraph.IsMinor (uniformHammingGraph d 2) (hypercubeGraph d) :=
    SimpleGraph.IsMinor.of_injective_of_adj hiso.injective (fun _ _ h => hiso.map_rel_iff.mpr h)
  have hminor2 : SimpleGraph.IsMinor (hypercubeGraph d) (uniformHammingGraph d 2) :=
    SimpleGraph.IsMinor.of_injective_of_adj hiso.symm.injective
      (fun _ _ h => hiso.symm.map_rel_iff.mpr h)
  have hno1 : ∀ v, 0 < (uniformHammingGraph d 2).degree v := fun v => by
    rw [SimpleGraph.degree_uniformHammingGraph]; omega
  have hno2 : ∀ v, 0 < (hypercubeGraph d).degree v := fun v => by
    rw [SimpleGraph.degree_hypercubeGraph]; omega
  have hkeq : kappa (hypercubeGraph d) = kappa (uniformHammingGraph d 2) :=
    le_antisymm (kappa_le_of_isMinor hno2 hno1 hminor2) (kappa_le_of_isMinor hno1 hno2 hminor1)
  rw [hkeq]
  have h3 : 3 ≤ 2 ^ d := by
    have : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
    omega
  simpa using kappa_uniformHammingGraph_theta d 2 (by omega) le_rfl h3

end HammingLowerBound

end

end Papers.lipics_ipec_2019_24

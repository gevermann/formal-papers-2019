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

public import Papers.lipics_icalp_2019_72.OctahedralTucker
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith

/-!
# Lovász's Kneser Graph Chromatic Number Theorem (Theorem 22)

Formalizes the Kneser graph $K_{n, \alpha}$ (`kneserGraph`) and Lovász's theorem
(`kneserGraph_not_colorable`, `kneserGraph_colorable`, `theorem22_kneser_chromaticNumber`) via
Matoušek's reduction to Octahedral Tucker's lemma (`octahedral_tucker`).
-/

public section

namespace Papers.lipics_icalp_2019_72

open Finset

section KneserAndTheorem22

/-- The Kneser graph $K_{n, \alpha}$ whose vertices are `α`-element subsets of `Fin n`, with
an edge between two subsets iff they are disjoint. -/
@[expose] def kneserGraph (n α : ℕ) : SimpleGraph {s : Finset (Fin n) // s.card = α} where
  Adj s t := s ≠ t ∧ Disjoint s.1 t.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Theorem 22 (Lovász 1978, Matoušek's combinatorial proof)**
(`paper.md:392`):
For `1 ≤ α` and `2 * α ≤ n`, the Kneser graph `kneserGraph n α` is not `(n - 2 * α + 1)`-colorable,
and its chromatic number equals `n - 2 * α + 2`. -/
theorem kneserGraph_not_colorable {n α : ℕ} (hα : 1 ≤ α) (hn : 2 * α ≤ n) :
    ¬ (kneserGraph n α).Colorable (n - 2 * α + 1) := by
  intro ⟨col⟩
  let d := n - 2 * α + 1
  -- Fix a linear order on `Finset (Fin n)` via `Finset.equivFin` (canonical finite enumeration)
  let rankSet : Finset (Fin n) ≃ Fin (Fintype.card (Finset (Fin n))) :=
    Fintype.equivFin (Finset (Fin n))
  let posSet : SignVec n → Finset (Fin n) := fun v => Finset.univ.filter (fun i => v i = .pos)
  let negSet : SignVec n → Finset (Fin n) := fun v => Finset.univ.filter (fun i => v i = .neg)
  have hsupp_eq : ∀ v : SignVec n, v.supp = posSet v ∪ negSet v := by
    intro v; ext i; simp only [SignVec.mem_supp, posSet, negSet, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_union]
    cases v i <;> decide
  have hdisj_pn : ∀ v : SignVec n, Disjoint (posSet v) (negSet v) := by
    intro v; rw [Finset.disjoint_left]; intro i h1 h2
    simp only [posSet, negSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2; cases h2
  have hneg_pos : ∀ v : SignVec n, posSet v.neg = negSet v := by
    intro v; ext i
    dsimp only [posSet, negSet]
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, SignVec.neg_apply]
    have hbool : ∀ s : Sign, (s.negOp = Sign.pos ↔ s = Sign.neg) := fun s => by cases s <;> decide
    exact hbool (v i)
  have hneg_neg : ∀ v : SignVec n, negSet v.neg = posSet v := by
    intro v; ext i
    dsimp only [posSet, negSet]
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, SignVec.neg_apply]
    have hbool : ∀ s : Sign, (s.negOp = Sign.neg ↔ s = Sign.pos) := fun s => by cases s <;> decide
    exact hbool (v i)
  -- For any `v`, the set of `α`-subsets contained in `posSet v` or `negSet v`:
  let cands : SignVec n → Finset (Finset (Fin n)) := fun v =>
    (posSet v).powersetCard α ∪ (negSet v).powersetCard α
  have hcands_neg : ∀ v : SignVec n, cands v.neg = cands v := by
    intro v
    simp only [cands, hneg_pos, hneg_neg, Finset.union_comm]
  have hcands_ne : ∀ v : SignVec n, ¬ v.supp.card ≤ 2 * α - 2 → (cands v).Nonempty := by
    intro v hbig0
    have hcard : v.supp.card = (posSet v).card + (negSet v).card := by
      rw [hsupp_eq, Finset.card_union_of_disjoint (hdisj_pn v)]
    have hbig : 2 * α - 1 ≤ (posSet v).card + (negSet v).card := by omega
    by_cases hp : α ≤ (posSet v).card
    · obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hp
      exact ⟨A, Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨hAsub, hAcard⟩)⟩
    · have hq : α ≤ (negSet v).card := by omega
      obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hq
      exact ⟨A, Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨hAsub, hAcard⟩)⟩
  let pickCand : ∀ v : SignVec n, ¬ v.supp.card ≤ 2 * α - 2 → Finset (Fin n) := fun v hbig =>
    rankSet.symm (((cands v).image rankSet).min' ((hcands_ne v hbig).image rankSet))
  have hpick_mem : ∀ v hbig, pickCand v hbig ∈ cands v := by
    intro v hbig
    have hm := Finset.min'_mem ((cands v).image rankSet) ((hcands_ne v hbig).image rankSet)
    rcases Finset.mem_image.mp hm with ⟨B, hB, hBeq⟩
    have : pickCand v hbig = B := by dsimp [pickCand]; rw [← hBeq, Equiv.symm_apply_apply]
    rwa [this]
  have hpick_card : ∀ v hbig, (pickCand v hbig).card = α := by
    intro v hbig
    rcases Finset.mem_union.mp (hpick_mem v hbig) with h1 | h2
    · exact (Finset.mem_powersetCard.mp h1).2
    · exact (Finset.mem_powersetCard.mp h2).2
  have hmin_congr : ∀ {β : Type} [LinearOrder β] {s t : Finset β} (h : s = t)
      (hs : s.Nonempty) (ht : t.Nonempty), s.min' hs = t.min' ht := fun h _ _ => by
    subst h; rfl
  have hpick_neg : ∀ v hbig1 hbig2, pickCand v.neg hbig1 = pickCand v hbig2 := by
    intro v hbig1 hbig2
    dsimp only [pickCand]
    congr 1
    exact hmin_congr
      (show (cands v.neg).image rankSet = (cands v).image rankSet by rw [hcands_neg]) _ _
  -- Define Matoušek's antipodal Tucker labeling `lam : SignVec n → ℤ`:
  let lam : SignVec n → ℤ := fun v =>
    if hv : v.supp.Nonempty then
      if hsmall : v.supp.card ≤ 2 * α - 2 then
        let m := v.supp.min' hv
        if v m = .pos then (v.supp.card : ℤ) else -(v.supp.card : ℤ)
      else
        let A₀ := pickCand v hsmall
        let c : ℕ := (col ⟨A₀, hpick_card v hsmall⟩).val
        if A₀ ⊆ posSet v then ((2 * α - 2 + c + 1 : ℕ) : ℤ)
        else -((2 * α - 2 + c + 1 : ℕ) : ℤ)
    else 0
  -- Check Tucker hypotheses:
  have hlam0 : ∀ v, v.supp.Nonempty → lam v ≠ 0 := by
    intro v hv
    dsimp only [lam]
    simp only [hv, ↓reduceDIte]
    split_ifs with hsmall hpos <;> try omega
    · have := hv.card_pos; omega
    · have := hv.card_pos; omega
  have hlam_bd : ∀ v, v.supp.Nonempty → (lam v).natAbs ≤ n - 1 := by
    intro v hv
    dsimp only [lam]
    simp only [hv, ↓reduceDIte]
    split_ifs with hsmall hpos
    · simp only [Int.natAbs_natCast]; omega
    · simp only [Int.natAbs_neg, Int.natAbs_natCast]; omega
    · rw [Int.natAbs_natCast]
      have hlt := (col ⟨pickCand v hsmall, hpick_card v hsmall⟩).isLt
      omega
    · rw [Int.natAbs_neg, Int.natAbs_natCast]
      have hlt := (col ⟨pickCand v hsmall, hpick_card v hsmall⟩).isLt
      omega
  have hlam_ant : ∀ v, v.supp.Nonempty → lam v.neg = -lam v := by
    intro v hv
    have hsupp_neg : v.neg.supp = v.supp := by
      rw [hsupp_eq, hsupp_eq, hneg_pos, hneg_neg, Finset.union_comm]
    have hv_neg : v.neg.supp.Nonempty := hsupp_neg ▸ hv
    dsimp only [lam]
    simp only [hv_neg, hv, ↓reduceDIte]
    by_cases hsmall : v.supp.card ≤ 2 * α - 2
    · have hsmall_neg : v.neg.supp.card ≤ 2 * α - 2 := by rw [hsupp_neg]; exact hsmall
      simp only [hsmall, hsmall_neg, ↓reduceDIte]
      have hmin_eq : v.neg.supp.min' hv_neg = v.supp.min' hv := hmin_congr hsupp_neg hv_neg hv
      have hmin_mem : v.supp.min' hv ∈ v.supp := Finset.min'_mem _ hv
      have hmin_nz : v (v.supp.min' hv) ≠ .zero := SignVec.mem_supp.mp hmin_mem
      rw [hmin_eq, hsupp_neg, SignVec.neg_apply]
      have hsign_neg : ∀ s : Sign, s ≠ .zero → ∀ z : ℤ,
          (if s.negOp = .pos then z else -z) = -(if s = .pos then z else -z) := by
        intro s hs z
        cases s <;> simp_all [Sign.negOp_pos, Sign.negOp_neg]
      exact hsign_neg (v (v.supp.min' hv)) hmin_nz (v.supp.card : ℤ)
    · have hsmall_neg : ¬ v.neg.supp.card ≤ 2 * α - 2 := by rw [hsupp_neg]; exact hsmall
      simp only [hsmall, hsmall_neg, ↓reduceDIte]
      have hA_eq : pickCand v.neg hsmall_neg = pickCand v hsmall :=
        hpick_neg v hsmall_neg hsmall
      set A₀ := pickCand v hsmall
      have hA₀_mem : A₀ ∈ cands v := hpick_mem v hsmall
      have hA₀_ne : A₀.Nonempty := by
        rw [← Finset.card_pos, hpick_card v hsmall]; omega
      have hiff : A₀ ⊆ posSet v.neg ↔ ¬ (A₀ ⊆ posSet v) := by
        rw [hneg_pos]
        constructor
        · intro hneg hpos
          rcases hA₀_ne with ⟨x, hx⟩
          exact Finset.disjoint_left.mp (hdisj_pn v) (hpos hx) (hneg hx)
        · intro hnot
          rcases Finset.mem_union.mp hA₀_mem with h1 | h2
          · exact (hnot (Finset.mem_powersetCard.mp h1).1).elim
          · exact (Finset.mem_powersetCard.mp h2).1
      have hcol_eq : col ⟨pickCand v.neg hsmall_neg, hpick_card v.neg hsmall_neg⟩ =
          col ⟨A₀, hpick_card v hsmall⟩ := congrArg col (Subtype.ext hA_eq)
      change (if pickCand v.neg hsmall_neg ⊆ posSet v.neg then
          ((2 * α - 2 + (col ⟨pickCand v.neg hsmall_neg, hpick_card v.neg hsmall_neg⟩).val + 1 :
            ℕ) : ℤ)
        else
          -((2 * α - 2 + (col ⟨pickCand v.neg hsmall_neg, hpick_card v.neg hsmall_neg⟩).val + 1 :
            ℕ) : ℤ)) =
        -(if A₀ ⊆ posSet v then
            ((2 * α - 2 + (col ⟨A₀, hpick_card v hsmall⟩).val + 1 : ℕ) : ℤ)
          else
            -((2 * α - 2 + (col ⟨A₀, hpick_card v hsmall⟩).val + 1 : ℕ) : ℤ))
      rw [hcol_eq, hA_eq]
      by_cases hpA : A₀ ⊆ posSet v
      · have hnpA : ¬ A₀ ⊆ posSet v.neg := by rw [hiff]; exact not_not.mpr hpA
        simp only [hpA, hnpA, ↓reduceIte]
      · have hpAn : A₀ ⊆ posSet v.neg := hiff.mpr hpA
        simp only [hpA, hpAn, ↓reduceIte, neg_neg]
  -- Apply Octahedral Tucker's Lemma!
  obtain ⟨u, v, hu, hv, huv, hlam_opp⟩ :=
    octahedral_tucker (by omega : 1 ≤ n) lam hlam0 hlam_bd hlam_ant
  have hsupp_sub : u.supp ⊆ v.supp := by
    intro i hi
    rw [SignVec.mem_supp] at hi ⊢
    rw [huv i hi]; exact hi
  have hpos_sub : posSet u ⊆ posSet v := by
    intro i hi
    simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [huv i (by rw [hi]; decide)]; exact hi
  have hneg_sub : negSet u ⊆ negSet v := by
    intro i hi
    simp only [negSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [huv i (by rw [hi]; decide)]; exact hi
  have habs_eq : (lam u).natAbs = (lam v).natAbs := by rw [hlam_opp, Int.natAbs_neg]
  -- Case split on `u.supp.card ≤ 2 * α - 2` vs `> 2 * α - 2`:
  by_cases hu_small : u.supp.card ≤ 2 * α - 2
  · have hlam_u_abs : (lam u).natAbs = u.supp.card := by
      dsimp only [lam]; simp only [hu, hu_small, ↓reduceDIte]
      split_ifs <;> simp
    by_cases hv_small : v.supp.card ≤ 2 * α - 2
    · have hlam_v_abs : (lam v).natAbs = v.supp.card := by
        dsimp only [lam]; simp only [hv, hv_small, ↓reduceDIte]
        split_ifs <;> simp
      have hcard_eq : u.supp.card = v.supp.card := by omega
      have hsupp_eq_uv : u.supp = v.supp := Finset.eq_of_subset_of_card_le hsupp_sub hcard_eq.ge
      have huv_eq : u = v := by
        ext i
        by_cases hi : u i = .zero
        · have hi_not : i ∉ v.supp := hsupp_eq_uv ▸ by simp [SignVec.mem_supp, hi]
          rw [SignVec.mem_supp, not_not] at hi_not
          rw [hi, hi_not]
        · exact (huv i hi).symm
      rw [huv_eq] at hlam_opp
      have := hlam0 v hv
      omega
    · have hlam_v_abs : 2 * α - 1 ≤ (lam v).natAbs := by
        dsimp only [lam]; simp only [hv, hv_small, ↓reduceDIte]
        split_ifs <;> simp <;> omega
      omega
  · have hv_not_small : ¬ v.supp.card ≤ 2 * α - 2 := by
      have := Finset.card_le_card hsupp_sub; omega
    -- Both `u` and `v` are in the large-support branch!
    dsimp only [lam] at hlam_opp
    simp only [hu, hu_small, hv, hv_not_small, ↓reduceDIte] at hlam_opp
    set A := pickCand u hu_small
    set B := pickCand v hv_not_small
    have hA_card : A.card = α := hpick_card u hu_small
    have hB_card : B.card = α := hpick_card v hv_not_small
    have hA_cands : A ∈ cands u := hpick_mem u hu_small
    have hB_cands : B ∈ cands v := hpick_mem v hv_not_small
    change (if A ⊆ posSet u then ((2 * α - 2 + (col ⟨A, hA_card⟩).val + 1 : ℕ) : ℤ)
      else -((2 * α - 2 + (col ⟨A, hA_card⟩).val + 1 : ℕ) : ℤ)) =
      -(if B ⊆ posSet v then ((2 * α - 2 + (col ⟨B, hB_card⟩).val + 1 : ℕ) : ℤ)
        else -((2 * α - 2 + (col ⟨B, hB_card⟩).val + 1 : ℕ) : ℤ)) at hlam_opp
    -- Since `lam u = -lam v`, one is in `posSet` and the other in `negSet`, with equal color.
    by_cases hAp : A ⊆ posSet u <;> by_cases hBp : B ⊆ posSet v
    · simp only [hAp, hBp, ↓reduceIte] at hlam_opp; omega
    · simp only [hAp, hBp, ↓reduceIte] at hlam_opp
      have hcol_eq : col ⟨A, hA_card⟩ = col ⟨B, hB_card⟩ := Fin.ext (by omega)
      have hBn : B ⊆ negSet v := by
        rcases Finset.mem_union.mp hB_cands with h1 | h2
        · exact (hBp (Finset.mem_powersetCard.mp h1).1).elim
        · exact (Finset.mem_powersetCard.mp h2).1
      have hdisj_AB : Disjoint A B :=
        (hdisj_pn v).mono (hAp.trans hpos_sub) hBn
      have hne_AB : (⟨A, hA_card⟩ : {s : Finset (Fin n) // s.card = α}) ≠ ⟨B, hB_card⟩ := by
        intro heq
        have hAB : A = B := congrArg Subtype.val heq
        rw [hAB] at hdisj_AB
        have hBemp := disjoint_self.mp hdisj_AB
        rw [hBemp, Finset.bot_eq_empty, Finset.card_empty] at hB_card
        omega
      exact col.valid ⟨hne_AB, hdisj_AB⟩ hcol_eq
    · simp only [hAp, hBp, ↓reduceIte] at hlam_opp
      have hcol_eq : col ⟨A, hA_card⟩ = col ⟨B, hB_card⟩ := Fin.ext (by omega)
      have hAn : A ⊆ negSet u := by
        rcases Finset.mem_union.mp hA_cands with h1 | h2
        · exact (hAp (Finset.mem_powersetCard.mp h1).1).elim
        · exact (Finset.mem_powersetCard.mp h2).1
      have hdisj_AB : Disjoint A B :=
        (hdisj_pn v).symm.mono (hAn.trans hneg_sub) hBp
      have hne_AB : (⟨A, hA_card⟩ : {s : Finset (Fin n) // s.card = α}) ≠ ⟨B, hB_card⟩ := by
        intro heq
        have hAB : A = B := congrArg Subtype.val heq
        rw [hAB] at hdisj_AB
        have hBemp := disjoint_self.mp hdisj_AB
        rw [hBemp, Finset.bot_eq_empty, Finset.card_empty] at hB_card
        omega
      exact col.valid ⟨hne_AB, hdisj_AB⟩ hcol_eq
    · simp only [hAp, hBp, ↓reduceIte] at hlam_opp; omega

/-- Upper bound coloring of `kneserGraph n α` with `n - 2 * α + 2` colors
(for `1 ≤ α` and `2 * α ≤ n`). -/
theorem kneserGraph_colorable {n α : ℕ} (hα : 1 ≤ α) (hn : 2 * α ≤ n) :
    (kneserGraph n α).Colorable (n - 2 * α + 2) := by
  let c : {s : Finset (Fin n) // s.card = α} → Fin (n - 2 * α + 2) := fun s =>
    let m := s.1.min' (Finset.card_pos.mp (by rw [s.2]; omega))
    if h : m.val < n - 2 * α + 1 then ⟨m.val, by omega⟩ else ⟨n - 2 * α + 1, by omega⟩
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro s t hadj heq
  have hdisj : Disjoint s.1 t.1 := hadj.2
  dsimp only [c] at heq
  set ms := s.1.min' (Finset.card_pos.mp (by rw [s.2]; omega))
  set mt := t.1.min' (Finset.card_pos.mp (by rw [t.2]; omega))
  have hms_mem : ms ∈ s.1 := Finset.min'_mem _ _
  have hmt_mem : mt ∈ t.1 := Finset.min'_mem _ _
  split_ifs at heq with hs ht ht
  · have hmeq : ms = mt := Fin.ext (by have := congrArg Fin.val heq; dsimp at this; exact this)
    exact Finset.disjoint_left.mp hdisj hms_mem (hmeq ▸ hmt_mem)
  · have := congrArg Fin.val heq; dsimp at this; omega
  · have := congrArg Fin.val heq; dsimp at this; omega
  · -- Both `s.1` and `t.1` lie inside `{i : Fin n | n - 2 * α + 1 ≤ i.val}` (size `2 * α - 1`).
    let top : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => n - 2 * α + 1 ≤ i.val)
    have hsub_s : s.1 ⊆ top := fun i hi => by
      simp only [top, Finset.mem_filter, Finset.mem_univ, true_and]
      have : ms ≤ i := Finset.min'_le _ i hi
      have : ms.val ≤ i.val := this
      omega
    have hsub_t : t.1 ⊆ top := fun i hi => by
      simp only [top, Finset.mem_filter, Finset.mem_univ, true_and]
      have : mt ≤ i := Finset.min'_le _ i hi
      have : mt.val ≤ i.val := this
      omega
    have htop_card : top.card = 2 * α - 1 := by
      have hbij : top.image Fin.val = Finset.Ico (n - 2 * α + 1) n := by
        ext a
        simp only [top, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i.isLt⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨a, h2⟩, h1, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Nat.card_Ico]; omega
    have hle : (s.1 ∪ t.1).card ≤ top.card :=
      Finset.card_le_card (Finset.union_subset hsub_s hsub_t)
    rw [Finset.card_union_of_disjoint hdisj, s.2, t.2, htop_card] at hle
    omega

/-- **Theorem 22** (`paper.md:392`):
For `1 ≤ α ≤ n`, the chromatic number of the Kneser graph `kneserGraph n α` is
`max 1 (n - 2 * α + 2)` (evaluated over `ℤ` to avoid natural-number truncation when `2 * α > n`). -/
theorem theorem22_kneser_chromaticNumber {n α : ℕ} (hα : 1 ≤ α) (hαn : α ≤ n) :
    (kneserGraph n α).chromaticNumber =
      ((max (1 : ℤ) ((n : ℤ) - 2 * (α : ℤ) + 2)).toNat : ℕ) := by
  by_cases hn : 2 * α ≤ n
  · have hmax : (max (1 : ℤ) ((n : ℤ) - 2 * (α : ℤ) + 2)).toNat = n - 2 * α + 2 := by omega
    rw [hmax]
    have hcast : ((n - 2 * α + 2 : ℕ) : ℕ∞) = ((n - 2 * α + 1 : ℕ) : ℕ∞) + 1 := by norm_cast
    rw [hcast, SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
    exact ⟨kneserGraph_colorable hα hn, kneserGraph_not_colorable hα hn⟩
  · have hmax : (max (1 : ℤ) ((n : ℤ) - 2 * (α : ℤ) + 2)).toNat = 1 := by omega
    rw [hmax]
    have hcast : ((1 : ℕ) : ℕ∞) = ((0 : ℕ) : ℕ∞) + 1 := by norm_cast
    rw [hcast, SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
    refine ⟨⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 1)) ?_⟩, ?_⟩
    · intro s t hadj _
      have hle : (s.1 ∪ t.1).card ≤ n := by simpa using Finset.card_le_univ (s.1 ∪ t.1)
      rw [Finset.card_union_of_disjoint hadj.2, s.2, t.2] at hle
      omega
    · intro ⟨col⟩
      obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
        (show α ≤ (Finset.univ : Finset (Fin n)).card by simpa using hαn)
      exact Fin.elim0 (col ⟨s, hs⟩)

end KneserAndTheorem22

end Papers.lipics_icalp_2019_72

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasamin Nazari, "Sparse Hopsets in
   Congested Clique", arXiv:1911.07154, https://arxiv.org/abs/1911.07154. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_07154.MSSPSkeleton

import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `(1 + ε)`-Approximate Multi-Source Shortest Paths (`lem:MSSP`) in Congested Clique

This module completes the Congested Clique `(1 + ε)`-approximate multi-source shortest path
(`MSSP`) algorithm (`lem:MSSP`, `main.tex:179-181`, Censor-Hillel et al. 2019) used in
Yasamin Nazari, *Sparse Hopsets in Congested Clique* (`arXiv:1911.07154`):

* `broadcastSubsetMatrixProto`: all-to-all broadcast of the `|A'| × |A'|` skeleton distance matrix
  in `2 * C * C` (`= O(log² n)`) deterministic Congested Clique rounds.
* `msspCliqueProto`: end-to-end `msspRounds n C h = O((log n) * (log (n * Wmax)) / ε)`-round
  Congested Clique protocol taking only local inputs `(adjWeight G w u, o u, decide (u ∈ S))`.
* `congested_clique_mssp`: Lemma `lem:MSSP` (`main.tex:179-181`) — w.h.p. (`≥ 1 - n^{-c}`) every
  node outputs `(1 + ε)`-approximate distances to every source `s ∈ S` (`|S| ≤ C_S * ⌊√n⌋`).

## Main definitions

* `MatrixBcastState`, `broadcastSubsetMatrixProto`: `2 * C²`-round skeleton matrix broadcast.
* `msspSubsetIdx`, `msspRounds`, `msspCliqueProto`: full Congested Clique MSSP protocol.

## Main results

* `broadcastSubsetMatrixProto_correct`: exact semantics of `broadcastSubsetMatrixProto`.
* `congested_clique_mssp`: Lemma `lem:MSSP` (`main.tex:179-181`).
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_1911_07154

universe u

/-! ### Grid Leader Indexing and All-to-All `|A'| × |A'|` Matrix Broadcast (`2 * C²` Rounds) -/

private noncomputable def bcastLeaderOf {V : Type u} [Fintype V] (hn : 1 ≤ Fintype.card V)
    (p : Fin (Nat.sqrt (Fintype.card V)) × Fin (Nat.sqrt (Fintype.card V))) : V :=
  let m := Nat.sqrt (Fintype.card V)
  have hm2 : m * m ≤ Fintype.card V := Nat.sqrt_le (Fintype.card V)
  have hlt : p.1.val * m + p.2.val < m * m := by
    calc p.1.val * m + p.2.val < p.1.val * m + m := Nat.add_lt_add_left p.2.isLt _
      _ = (p.1.val + 1) * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right m p.1.isLt
  have _ := hn
  (Fintype.equivFin V).symm ⟨p.1.val * m + p.2.val, lt_of_lt_of_le hlt hm2⟩

private noncomputable def bcastLeaderInv {V : Type u} [Fintype V] (hn : 1 ≤ Fintype.card V)
    (u : V) : Option (Fin (Nat.sqrt (Fintype.card V)) × Fin (Nat.sqrt (Fintype.card V))) :=
  let m := Nat.sqrt (Fintype.card V)
  have hm : 0 < m := Nat.sqrt_pos.mpr hn
  let k := ((Fintype.equivFin V) u).val
  if h : k < m * m then
    some (⟨k / m, Nat.div_lt_of_lt_mul h⟩, ⟨k % m, Nat.mod_lt _ hm⟩)
  else none

private theorem bcastLeaderInv_of {V : Type u} [Fintype V] (hn : 1 ≤ Fintype.card V)
    (p : Fin (Nat.sqrt (Fintype.card V)) × Fin (Nat.sqrt (Fintype.card V))) :
    bcastLeaderInv hn (bcastLeaderOf hn p) = some p := by
  let m := Nat.sqrt (Fintype.card V)
  have hm : 0 < m := Nat.sqrt_pos.mpr hn
  have hlt : p.1.val * m + p.2.val < m * m := by
    calc p.1.val * m + p.2.val < p.1.val * m + m := Nat.add_lt_add_left p.2.isLt _
      _ = (p.1.val + 1) * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right m p.1.isLt
  unfold bcastLeaderInv bcastLeaderOf
  simp only [Equiv.apply_symm_apply]
  dsimp only [m] at hlt
  rw [dite_eq_left_of_eq_true (eq_true hlt)]
  congr 1
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · dsimp only; rw [mul_comm p.1.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt p.2.isLt]; omega
  · dsimp only; rw [mul_comm p.1.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]

/-- Local state of `broadcastSubsetMatrixProto`. -/
structure MatrixBcastState (V : Type u) [Fintype V] (C : ℕ) where
  /-- Node's own source index (if in `A'`). -/
  myIdx : Option (Fin C × Fin (Nat.sqrt (Fintype.card V)))
  /-- Node's own `h`-hop distance vector to all `(b, i) : Fin C × Fin m`. -/
  dist : Fin C → Fin (Nat.sqrt (Fintype.card V)) → ℝ≥0∞
  /-- Leader buffer storing `M (b₁, i₁) (b₂, i₂)` for leader `(i₁, i₂)`. -/
  buf : Fin C → Fin C → ℝ≥0∞
  /-- Reconstructed full `(C × m) × (C × m)` skeleton matrix. -/
  mat : (Fin C × Fin (Nat.sqrt (Fintype.card V))) →
        (Fin C × Fin (Nat.sqrt (Fintype.card V))) → ℝ≥0∞

private noncomputable def bcastSend {V : Type u} [Fintype V]
    (hn : 1 ≤ Fintype.card V) (C : ℕ) (hC : 1 ≤ C)
    (r : ℕ) (u : V) (st : MatrixBcastState V C) (dst : V) : ℝ≥0∞ :=
  let b₁ : Fin C := ⟨(r % (C * C)) / C, Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hC hC))⟩
  let b₂ : Fin C := ⟨(r % (C * C)) % C, Nat.mod_lt _ hC⟩
  if r < C * C then
    match st.myIdx, bcastLeaderInv hn dst with
    | some (ub, ui), some (di₁, di₂) =>
      if ub = b₁ ∧ ui = di₁ then st.dist b₂ di₂ else ⊤
    | _, _ => ⊤
  else if r < 2 * (C * C) then
    match bcastLeaderInv hn u with
    | some _ => st.buf b₁ b₂
    | none => ⊤
  else ⊤

private noncomputable def bcastUpd {V : Type u} [Fintype V]
    (hn : 1 ≤ Fintype.card V) (C : ℕ) (hC : 1 ≤ C)
    (r : ℕ) (u : V) (st : MatrixBcastState V C) (inbox : V → ℝ≥0∞) : MatrixBcastState V C :=
  let b₁ : Fin C := ⟨(r % (C * C)) / C, Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hC hC))⟩
  let b₂ : Fin C := ⟨(r % (C * C)) % C, Nat.mod_lt _ hC⟩
  if r < C * C then
    match bcastLeaderInv hn u with
    | some _ =>
      { st with buf := fun x y ↦ if x = b₁ ∧ y = b₂ then ⨅ w : V, inbox w else st.buf x y }
    | none => st
  else if r < 2 * (C * C) then
    { st with mat := fun p₁ p₂ ↦
        if p₁.1 = b₁ ∧ p₂.1 = b₂ then inbox (bcastLeaderOf hn (p₁.2, p₂.2)) else st.mat p₁ p₂ }
  else st

/-- **All-to-All `|A'| × |A'|` Skeleton Matrix Broadcast Protocol (`2 * C * C` rounds)**:
Each node `u` inputs `(srcIdx u, dist u)`; in `2 * C * C` rounds (`C²` gather + `C²` broadcast),
every node learns `M (b₁, i₁) (b₂, i₂) = ⨅ (w : V) (_ : srcIdx w = some (b₁, i₁)), dist w b₂ i₂`.
-/
noncomputable def broadcastSubsetMatrixProto (V : Type u) [Fintype V] [DecidableEq V]
    (hn : 1 ≤ Fintype.card V) (C : ℕ) (hC : 1 ≤ C) :=
  wrapIterClique
    (fun (_ : V) (inp : Option (Fin C × Fin (Nat.sqrt (Fintype.card V))) ×
        (Fin C → Fin (Nat.sqrt (Fintype.card V)) → ℝ≥0∞)) ↦
      ({ myIdx := inp.1, dist := inp.2, buf := fun _ _ ↦ ⊤,
         mat := fun _ _ ↦ ⊤ } : MatrixBcastState V C))
    (bcastSend hn C hC)
    (bcastUpd hn C hC)
    (fun _ st ↦ (st.dist, st.mat))

/-- Exact correctness of `broadcastSubsetMatrixProto` in `2 * C * C` Congested Clique rounds. -/
theorem broadcastSubsetMatrixProto_correct {V : Type u} [Fintype V] [DecidableEq V]
    (hn : 1 ≤ Fintype.card V) {C : ℕ} (hC : 1 ≤ C)
    (srcIdx : V → Option (Fin C × Fin (Nat.sqrt (Fintype.card V))))
    (dist : V → Fin C → Fin (Nat.sqrt (Fintype.card V)) → ℝ≥0∞)
    (u : V) :
    let res := (broadcastSubsetMatrixProto V hn C hC).runClique (fun w ↦ (srcIdx w, dist w))
      (2 * (C * C)) u
    res.1 = dist u ∧
    ∀ (b₁ b₂ : Fin C) (i₁ i₂ : Fin (Nat.sqrt (Fintype.card V))),
      res.2 (b₁, i₁) (b₂, i₂) =
        ⨅ (w : V) (_ : srcIdx w = some (b₁, i₁)), dist w b₂ i₂ := by
  classical
  let m := Nat.sqrt (Fintype.card V)
  let inp := fun w : V ↦ (srcIdx w, dist w)
  let stAt := (broadcastSubsetMatrixProto V hn C hC).state ⊤ inp
  have hst0 : ∀ w, stAt 0 w =
      { myIdx := srcIdx w, dist := dist w, buf := fun _ _ ↦ ⊤, mat := fun _ _ ↦ ⊤ } := fun w ↦
    wrapIterClique_state_zero _ _ _ _ inp w
  have hsts : ∀ r w, stAt (r + 1) w =
      bcastUpd hn C hC r w (stAt r w) (fun z ↦ bcastSend hn C hC r z (stAt r z) w) := fun r w ↦
    wrapIterClique_state_succ _ _ _ _ inp r w
  have hphase1 : ∀ k ≤ C * C,
      (∀ w, (stAt k w).myIdx = srcIdx w ∧ (stAt k w).dist = dist w) ∧
      (∀ (i₁ i₂ : Fin m) (b₁ b₂ : Fin C), b₁.val * C + b₂.val < k →
        (stAt k (bcastLeaderOf hn (i₁, i₂))).buf b₁ b₂ =
          ⨅ (w : V) (_ : srcIdx w = some (b₁, i₁)), dist w b₂ i₂) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun w ↦ ?_, fun _ _ _ _ h ↦ (Nat.not_lt_zero _ h).elim⟩
      rw [hst0 w]; exact ⟨rfl, rfl⟩
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hlt : k < C * C := by omega
      have hmod : k % (C * C) = k := Nat.mod_eq_of_lt hlt
      let b₁₀ : Fin C := ⟨k / C, Nat.div_lt_of_lt_mul hlt⟩
      let b₂₀ : Fin C := ⟨k % C, Nat.mod_lt _ hC⟩
      refine ⟨fun w ↦ ?_, fun i₁ i₂ b₁ b₂ hlt_succ ↦ ?_⟩
      · rw [hsts k w]
        unfold bcastUpd
        simp only [hlt, ↓reduceIte]
        cases bcastLeaderInv hn w <;> exact hprev.1 w
      · rw [hsts k (bcastLeaderOf hn (i₁, i₂))]
        unfold bcastUpd bcastSend
        simp only [hlt, ↓reduceIte, hmod, bcastLeaderInv_of hn (i₁, i₂)]
        by_cases hbb : b₁ = b₁₀ ∧ b₂ = b₂₀
        · rcases hbb with ⟨rfl, rfl⟩
          dsimp only [b₁₀, b₂₀]
          simp only [and_self, ↓reduceIte]
          refine iInf_congr fun w ↦ ?_
          rw [(hprev.1 w).1, (hprev.1 w).2]
          cases hw : srcIdx w with
          | none => simp
          | some p =>
            rcases p with ⟨ub, ui⟩
            by_cases heq : ub = ⟨k / C, Nat.div_lt_of_lt_mul hlt⟩ ∧ ui = i₁
            · rcases heq with ⟨rfl, rfl⟩; simp
            · simp [heq]
        · have hbb' : ¬ (b₁ = ⟨k / C, Nat.div_lt_of_lt_mul hlt⟩ ∧
              b₂ = ⟨k % C, Nat.mod_lt _ hC⟩) := hbb
          simp only [hbb', ↓reduceIte]
          have hlt_k : b₁.val * C + b₂.val < k := by
            have hne : b₁.val * C + b₂.val ≠ k := by
              intro heq
              have h1 : b₁.val = k / C := by
                have := b₂.isLt
                rw [← heq, mul_comm b₁.val C, Nat.mul_add_div hC, Nat.div_eq_of_lt this]; omega
              have h2 : b₂.val = k % C := by
                have := b₂.isLt
                rw [← heq, mul_comm b₁.val C, Nat.mul_add_mod, Nat.mod_eq_of_lt this]
              exact hbb ⟨Fin.ext h1, Fin.ext h2⟩
            omega
          exact hprev.2 i₁ i₂ b₁ b₂ hlt_k
  have hphase2 : ∀ k ≤ C * C,
      (∀ w, (stAt (C * C + k) w).dist = dist w ∧
        (stAt (C * C + k) w).buf = (stAt (C * C) w).buf) ∧
      (∀ (w : V) (b₁ b₂ : Fin C) (i₁ i₂ : Fin m), b₁.val * C + b₂.val < k →
        (stAt (C * C + k) w).mat (b₁, i₁) (b₂, i₂) =
          ⨅ (z : V) (_ : srcIdx z = some (b₁, i₁)), dist z b₂ i₂) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun w ↦ ?_, fun _ _ _ _ _ h ↦ (Nat.not_lt_zero _ h).elim⟩
      rw [Nat.add_zero]
      exact ⟨((hphase1 (C * C) le_rfl).1 w).2, rfl⟩
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hnot1 : ¬ (C * C + k < C * C) := by omega
      have hlt2 : C * C + k < 2 * (C * C) := by omega
      have hmod : (C * C + k) % (C * C) = k := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      let b₁₀ : Fin C := ⟨k / C, Nat.div_lt_of_lt_mul (by omega)⟩
      let b₂₀ : Fin C := ⟨k % C, Nat.mod_lt _ hC⟩
      have hpair_val : b₁₀.val * C + b₂₀.val = k := by
        have := Nat.div_add_mod k C
        dsimp only [b₁₀, b₂₀]; rw [mul_comm]; exact this
      rw [show C * C + (k + 1) = (C * C + k) + 1 by omega]
      refine ⟨fun w ↦ ?_, fun w b₁ b₂ i₁ i₂ hlt_succ ↦ ?_⟩
      · rw [hsts (C * C + k) w]
        unfold bcastUpd
        simp only [hnot1, hlt2, ↓reduceIte]
        exact hprev.1 w
      · rw [hsts (C * C + k) w]
        unfold bcastUpd bcastSend
        simp only [hnot1, hlt2, ↓reduceIte, hmod, bcastLeaderInv_of hn (i₁, i₂)]
        by_cases hbb : b₁ = b₁₀ ∧ b₂ = b₂₀
        · rcases hbb with ⟨rfl, rfl⟩
          dsimp only [b₁₀, b₂₀]
          simp only [and_self, ↓reduceIte]
          rw [(hprev.1 (bcastLeaderOf hn (i₁, i₂))).2]
          exact (hphase1 (C * C) le_rfl).2 i₁ i₂ b₁₀ b₂₀ (by omega)
        · have hbb' : ¬ (b₁ = ⟨k / C, Nat.div_lt_of_lt_mul (by omega)⟩ ∧
              b₂ = ⟨k % C, Nat.mod_lt _ hC⟩) := hbb
          simp only [hbb', ↓reduceIte]
          have hlt_k : b₁.val * C + b₂.val < k := by
            have hne : b₁.val * C + b₂.val ≠ k := by
              intro heq
              have h1 : b₁.val = k / C := by
                have := b₂.isLt
                rw [← heq, mul_comm b₁.val C, Nat.mul_add_div hC, Nat.div_eq_of_lt this]; omega
              have h2 : b₂.val = k % C := by
                have := b₂.isLt
                rw [← heq, mul_comm b₁.val C, Nat.mul_add_mod, Nat.mod_eq_of_lt this]
              exact hbb ⟨Fin.ext h1, Fin.ext h2⟩
            omega
          exact hprev.2 w b₁ b₂ i₁ i₂ hlt_k
  have hrun : (broadcastSubsetMatrixProto V hn C hC).runClique inp (2 * (C * C)) u =
      ((stAt (2 * (C * C)) u).dist, (stAt (2 * (C * C)) u).mat) :=
    wrapIterClique_run _ _ _ _ inp (2 * (C * C)) u
  have h2cc : 2 * (C * C) = C * C + C * C := by ring
  rw [hrun, h2cc]
  refine ⟨((hphase2 (C * C) le_rfl).1 u).1, fun b₁ b₂ i₁ i₂ ↦ ?_⟩
  have hlt : b₁.val * C + b₂.val < C * C := by
    calc b₁.val * C + b₂.val < b₁.val * C + C := Nat.add_lt_add_left b₂.isLt _
      _ = (b₁.val + 1) * C := by ring
      _ ≤ C * C := Nat.mul_le_mul_right C b₁.isLt
  exact (hphase2 (C * C) le_rfl).2 u b₁ b₂ i₁ i₂ hlt

/-! ### Complete Congested Clique `(1 + ε)`-MSSP Protocol (`lem:MSSP`, `main.tex:179-181`) -/

/-- Canonical indexing of a subset `A' : Finset V` into `Fin C × Fin ⌊√n⌋` (returning `none` for
vertices outside `A'` or beyond `C * ⌊√n⌋`). -/
noncomputable def msspSubsetIdx {V : Type u} [Fintype V] (C : ℕ) (A' : Finset V) (u : V) :
    Option (Fin C × Fin (Nat.sqrt (Fintype.card V))) := by
  classical
  let m := Nat.sqrt (Fintype.card V)
  let eV := Fintype.equivFin V
  let rk := (A'.filter fun v ↦ (eV v).val < (eV u).val).card
  exact if h : u ∈ A' ∧ rk < C * m then some (finProdFinEquiv.symm ⟨rk, h.2⟩) else none

private theorem msspSubsetIdx_inj {V : Type u} [Fintype V] (C : ℕ) (A' : Finset V)
    {u₁ u₂ : V} {p : Fin C × Fin (Nat.sqrt (Fintype.card V))}
    (h1 : msspSubsetIdx C A' u₁ = some p) (h2 : msspSubsetIdx C A' u₂ = some p) : u₁ = u₂ := by
  classical
  unfold msspSubsetIdx at h1 h2
  dsimp only at h1 h2
  split_ifs at h1 with hc1
  split_ifs at h2 with hc2
  have heq := finProdFinEquiv.symm.injective ((Option.some.inj h1).trans (Option.some.inj h2).symm)
  let eV := Fintype.equivFin V
  have hrk : (A'.filter fun v ↦ (eV v).val < (eV u₁).val).card =
      (A'.filter fun v ↦ (eV v).val < (eV u₂).val).card :=
    congrArg Fin.val heq
  rcases lt_trichotomy (eV u₁).val (eV u₂).val with hlt | hv | hgt
  · have hltc : (A'.filter fun v ↦ (eV v).val < (eV u₁).val).card <
        (A'.filter fun v ↦ (eV v).val < (eV u₂).val).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv ↦ ?_, fun hEq ↦ ?_⟩)
      · rw [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, lt_trans hv.2 hlt⟩
      · have hm : u₁ ∈ A'.filter fun v ↦ (eV v).val < (eV u₂).val :=
          Finset.mem_filter.mpr ⟨hc1.1, hlt⟩
        rw [← hEq, Finset.mem_filter] at hm
        exact lt_irrefl _ hm.2
    omega
  · exact eV.injective (Fin.ext hv)
  · have hltc : (A'.filter fun v ↦ (eV v).val < (eV u₂).val).card <
        (A'.filter fun v ↦ (eV v).val < (eV u₁).val).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv ↦ ?_, fun hEq ↦ ?_⟩)
      · rw [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, lt_trans hv.2 hgt⟩
      · have hm : u₂ ∈ A'.filter fun v ↦ (eV v).val < (eV u₁).val :=
          Finset.mem_filter.mpr ⟨hc2.1, hgt⟩
        rw [← hEq, Finset.mem_filter] at hm
        exact lt_irrefl _ hm.2
    omega

private theorem msspSubsetIdx_some_of_card_le {V : Type u} [Fintype V] (C : ℕ) (A' : Finset V)
    (hcard : A'.card ≤ C * Nat.sqrt (Fintype.card V)) {u : V} (hu : u ∈ A') :
    ∃ p, msspSubsetIdx C A' u = some p := by
  classical
  have hlt : (A'.filter fun v ↦ ((Fintype.equivFin V) v).val < ((Fintype.equivFin V) u).val).card <
      A'.card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
    intro hEq
    have : u ∈ A'.filter fun v ↦ ((Fintype.equivFin V) v).val < ((Fintype.equivFin V) u).val :=
      hEq.symm ▸ hu
    exact lt_irrefl _ (Finset.mem_filter.mp this).2
  unfold msspSubsetIdx
  dsimp only
  have hlt2 : (A'.filter fun v ↦ ((Fintype.equivFin V) v).val < ((Fintype.equivFin V) u).val).card <
      C * Nat.sqrt (Fintype.card V) := lt_of_lt_of_le hlt hcard
  have hc : u ∈ A' ∧
      (A'.filter fun v ↦ ((Fintype.equivFin V) v).val < ((Fintype.equivFin V) u).val).card <
        C * Nat.sqrt (Fintype.card V) := ⟨hu, hlt2⟩
  exact ⟨finProdFinEquiv.symm ⟨_, hc.2⟩, by rw [dite_eq_left_of_eq_true (eq_true hc)]⟩

private theorem mem_of_msspSubsetIdx_some {V : Type u} [Fintype V] {C : ℕ} {A' : Finset V}
    {u : V} {p : Fin C × Fin (Nat.sqrt (Fintype.card V))}
    (h : msspSubsetIdx C A' u = some p) : u ∈ A' := by
  classical
  unfold msspSubsetIdx at h; dsimp only at h
  split_ifs at h with hc
  exact hc.1

/-- Total round complexity of `msspCliqueProto`:
`1 + (Nat.clog 2 n * 1481 + 1) + C * (32 + 13 * h) + 2 * (C * C)`. -/
def msspRounds (n C h : ℕ) : ℕ :=
  1 + (Nat.clog 2 n * 1481 + 1) + C * (32 + 13 * h) + 2 * (C * C)

/-- **Congested Clique `(1 + ε)`-MSSP Protocol**:
Each node `u` inputs ONLY its local adjacency row `adjWeight G w u`, its local random bit `o u`,
and its source-membership bit `decide (u ∈ S)`. In `msspRounds n C h` deterministic rounds,
every node outputs a distance-estimate map `V → ℝ≥0∞`. -/
noncomputable def msspCliqueProto (V : Type u) [Fintype V] [DecidableEq V]
    (hn : 1 ≤ Fintype.card V) (C : ℕ) (hC : 1 ≤ C) (h : ℕ) :=
  let stage0 := oneRoundClique
    (fun (_ : V) (inp : (V → ℝ≥0∞) × Bool × Bool) (_ : V) ↦ inp.2)
    (fun (_ : V) (inp : (V → ℝ≥0∞) × Bool × Bool) (inbox : V → Bool × Bool) ↦
      (inp.1, Finset.univ.filter fun w : V ↦ (inbox w).1 = true ∨ (inbox w).2 = true))
  let stage1 := carryClique (fun _ (st : (V → ℝ≥0∞) × Finset V) ↦ st.1)
    (nearestSquaringSymmProto V hn) (fun _ st row1 ↦ (row1, st.2))
  let stage2 := carryClique
    (fun (u : V) (st : (V → ℝ≥0∞) × Finset V) ↦
      (st.1, fun b i ↦ if msspSubsetIdx C st.2 u = some (b, i) then (0 : ℝ≥0∞) else ⊤))
    (multiBatchMinPlus V hn MinPlusAlg.ennreal C h)
    (fun _ st distH ↦ (st.2, distH))
  let stage3 := carryClique
    (fun (u : V) (st : Finset V × (Fin C → Fin (Nat.sqrt (Fintype.card V)) → ℝ≥0∞)) ↦
      (msspSubsetIdx C st.1 u, st.2))
    (broadcastSubsetMatrixProto V hn C hC)
    (fun _ st res s ↦
      match msspSubsetIdx C st.1 s with
      | none => ⊤
      | some isrc =>
        min (res.1 isrc.1 isrc.2)
          (⨅ p : Fin C × Fin (Nat.sqrt (Fintype.card V)),
            res.1 p.1 p.2 + skelDist res.2 p isrc))
  seqClique stage0 1 <|
    seqClique stage1 (Nat.clog 2 (Fintype.card V) * 1481 + 1) <|
      seqClique stage2 (C * (32 + 13 * h)) <|
        stage3

/-- **Lemma `lem:MSSP` (`main.tex:179-181`, Censor-Hillel et al. 2019)**:
On any weighted undirected graph `G = (V, E, w)` (`n = |V| ≥ 2`) with edge weights in `[1, Wmax]`
(`1 ≤ Wmax`), any `0 < ε ≤ 1`, any failure exponent `c ≥ 1`, any batch constant `C_S ≥ 1`, and
any source set `S : Finset V` with `|S| ≤ C_S * ⌊√n⌋`, running `msspCliqueProto` with local
random bits drawn from `msspHittingPMF V hn2 c hc` terminates in
`R = 1 + (Nat.clog 2 n * 1481 + 1) + C * (32 + 13 * h) + 2 * C²` rounds
(`C = ⌈8 * μ₀⌉ + C_S = O(c * log n + C_S)`, `h = O(log (n * Wmax) / ε)`, hence
`R = O((log n) * (log (n * Wmax)) / ε)` = `O(log² n / ε)` for polynomial weights) and with
probability at least `1 - n^{-c}` every vertex `u : V` outputs `(1 + ε)`-approximate distances to
every source `s ∈ S`. -/
theorem congested_clique_mssp {V : Type u} [Fintype V] [DecidableEq V]
    (hn2 : 2 ≤ Fintype.card V) (G : SimpleGraph V) (w : Sym2 V → ℝ) {Wmax : ℝ}
    (hu : IsUnitLowerBounded G w) (hW : 1 ≤ Wmax)
    (hWmax : ∀ ⦃a b : V⦄, G.Adj a b → w s(a, b) ≤ Wmax)
    {ε c : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc : 1 ≤ c)
    {C_S : ℕ} (hCS : 1 ≤ C_S) (S : Finset V) (hS : S.card ≤ C_S * Nat.sqrt (Fintype.card V)) :
    let n := Fintype.card V
    let hn1 : 1 ≤ n := by omega
    let C := msspBatchFactor n c + C_S
    let hC : 1 ≤ C := by omega
    let h := msspHopBound n Wmax ε
    let P := msspCliqueProto V hn1 C hC h
    ((msspHittingPMF V hn2 c hc).toOuterMeasure
      {o : V → Bool | ¬ ∀ u : V, ∀ s ∈ S,
        let est := P.runClique (fun v ↦ (adjWeight G w v, o v, decide (v ∈ S)))
          (msspRounds n C h) u s
        graphDist G w u s ≤ est ∧ est ≤ ENNReal.ofReal (1 + ε) * graphDist G w u s}).toReal ≤
      (n : ℝ) ^ (-c) := by
  classical
  intro n hn1 C hC h P
  have hpos : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b) := fun a b hab ↦ by linarith [hu hab]
  refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ ?_).trans
    (msspHittingPMF_good hn2 G w hc)
  intro o hnot hgood
  apply hnot
  let m := Nat.sqrt n
  let A' : Finset V := hitSet o ∪ S
  have hA'_card : A'.card ≤ C * m := by
    calc (hitSet o ∪ S).card ≤ (hitSet o).card + S.card := Finset.card_union_le _ _
      _ ≤ msspBatchFactor n c * m + C_S * m := Nat.add_le_add hgood.card_le hS
      _ = C * m := by rw [← Nat.add_mul]
  have hA'_hit : ∀ v : V, m ≤ (Finset.univ.filter fun y : V ↦ graphDist G w v y < ⊤).card →
      (A' ∩ topM (graphDist G w v) m).Nonempty := by
    intro v hv
    obtain ⟨x, hx⟩ := hgood.hits_topM hv
    rw [Finset.mem_inter] at hx
    exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx.1, hx.2⟩⟩
  obtain ⟨hsq_run, hG₁_ge_G, hw₁0, hw₁le, hG₁_dist, htop2⟩ :=
    nearest_squaring_two_hop_hit hn1 G w hpos
  let D := (sqStep m)^[Nat.clog 2 n] (adjWeight G w)
  let G₁ := sqAugGraph G m D
  let w₁ := sqAugWeight G w m D
  let inp0 : V → (V → ℝ≥0∞) × Bool × Bool := fun v ↦ (adjWeight G w v, o v, decide (v ∈ S))
  have hrounds : msspRounds n C h =
      1 + ((Nat.clog 2 n * 1481 + 1) + (C * (32 + 13 * h) + 2 * (C * C))) := by
    unfold msspRounds; omega
  have hP_eval : ∀ u s, P.runClique inp0 (msspRounds n C h) u s =
      match msspSubsetIdx C A' s with
      | none => ⊤
      | some isrc =>
        min (⨅ (z : V) (_ : msspSubsetIdx C A' z = some isrc), hopDist G₁ w₁ h u z)
          (⨅ p : Fin C × Fin m,
            (⨅ (z : V) (_ : msspSubsetIdx C A' z = some p), hopDist G₁ w₁ h u z) +
              skelDist (fun p₁ p₂ ↦
                ⨅ (x : V) (_ : msspSubsetIdx C A' x = some p₁),
                  ⨅ (y : V) (_ : msspSubsetIdx C A' y = some p₂), hopDist G₁ w₁ h x y)
                p isrc) := by
    intro u s
    dsimp only [P, msspCliqueProto]
    rw [hrounds, seqClique_run, seqClique_run, seqClique_run]
    have hst0_fn : (oneRoundClique
        (fun (_ : V) (inp : (V → ℝ≥0∞) × Bool × Bool) (_ : V) ↦ inp.2)
        (fun (_ : V) (inp : (V → ℝ≥0∞) × Bool × Bool) (inbox : V → Bool × Bool) ↦
          (inp.1, Finset.univ.filter fun w : V ↦ (inbox w).1 = true ∨
            (inbox w).2 = true))).runClique
        inp0 1 = fun x ↦ (adjWeight G w x, A') := by
      funext x
      rw [oneRoundClique_run]
      congr 1; ext y; simp [A', mem_hitSet_iff, inp0]
    rw [hst0_fn]
    have hst1_fn : (carryClique (fun _ (st : (V → ℝ≥0∞) × Finset V) ↦ st.1)
        (nearestSquaringSymmProto V hn1) (fun _ st row1 ↦ (row1, st.2))).runClique
          (fun x ↦ (adjWeight G w x, A')) (Nat.clog 2 n * 1481 + 1) =
        fun x ↦ (adjWeight G₁ w₁ x, A') := by
      funext x
      rw [carryClique_run]
      exact Prod.ext (hsq_run x) rfl
    rw [hst1_fn]
    let distH : V → Fin C → Fin m → ℝ≥0∞ := fun x b i ↦
      ⨅ (z : V) (_ : msspSubsetIdx C A' z = some (b, i)), hopDist G₁ w₁ h x z
    have hst2_fn : (carryClique
        (fun (u : V) (st : (V → ℝ≥0∞) × Finset V) ↦
          (st.1, fun b i ↦ if msspSubsetIdx C st.2 u = some (b, i) then (0 : ℝ≥0∞) else ⊤))
        (multiBatchMinPlus V hn1 MinPlusAlg.ennreal C h)
        (fun _ st d ↦ (st.2, d))).runClique
          (fun x ↦ (adjWeight G₁ w₁ x, A')) (C * (32 + 13 * h)) =
        fun x ↦ (A', distH x) := by
      funext x
      rw [carryClique_run]
      refine Prod.ext rfl ?_
      funext b i
      dsimp only
      rw [multiBatchMinPlus_correct hn1 MinPlusAlg.ennreal C h]
      by_cases hex : ∃ z : V, msspSubsetIdx C A' z = some (b, i)
      · rcases hex with ⟨z, hz⟩
        have hiter : ∀ t y,
            ((minPlusStep MinPlusAlg.ennreal (adjWeight G₁ w₁))^[t]
              (fun v' ↦ if msspSubsetIdx C A' v' = some (b, i) then (0 : ℝ≥0∞) else ⊤)) y =
            hopDist G₁ w₁ t y z := by
          intro t
          induction t with
          | zero =>
            intro y
            rw [Function.iterate_zero_apply, hopDist_zero G₁ w₁]
            by_cases hyz : y = z
            · subst hyz; simp [hz]
            · have hne : msspSubsetIdx C A' y ≠ some (b, i) :=
                fun hy ↦ hyz (msspSubsetIdx_inj C A' hy hz)
              simp [hyz, hne]
          | succ t ih =>
            intro y
            rw [Function.iterate_succ_apply', minPlusStep_ennreal hn1, hopDist_succ hw₁0]
            exact iInf_congr fun x' ↦ by rw [ih x']
        rw [hiter h x]
        dsimp only [distH]
        refine le_antisymm ?_ (iInf₂_le z hz)
        refine le_iInf₂ fun z' hz' ↦ ?_
        rw [msspSubsetIdx_inj C A' hz' hz]
      · push Not at hex
        have hzero_top : ∀ t y,
            ((minPlusStep MinPlusAlg.ennreal (adjWeight G₁ w₁))^[t]
              (fun v' ↦ if msspSubsetIdx C A' v' = some (b, i) then (0 : ℝ≥0∞) else ⊤)) y = ⊤ := by
          intro t
          induction t with
          | zero => intro y; rw [Function.iterate_zero_apply]; simp [hex y]
          | succ t ih =>
            intro y
            rw [Function.iterate_succ_apply', minPlusStep_ennreal hn1]
            simp_rw [ih, add_top, iInf_top]
        rw [hzero_top h x]
        dsimp only [distH]
        exact (top_unique (le_iInf₂ fun z hz ↦ (hex z hz).elim)).symm
    rw [hst2_fn, carryClique_run]
    have hbcast := broadcastSubsetMatrixProto_correct hn1 hC (msspSubsetIdx C A') distH u
    have hmat_eq : ((broadcastSubsetMatrixProto V hn1 C hC).runClique
        (fun w ↦ (msspSubsetIdx C A' w, distH w)) (2 * (C * C)) u).2 =
        fun p₁ p₂ ↦ ⨅ (x : V) (_ : msspSubsetIdx C A' x = some p₁), distH x p₂.1 p₂.2 := by
      funext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
      exact hbcast.2 b₁ b₂ i₁ i₂
    rw [hbcast.1, hmat_eq]
  intro u s hs
  dsimp only
  rw [hP_eval u s]
  obtain ⟨isrc_val, hisrc_eq⟩ :=
    msspSubsetIdx_some_of_card_le C A' hA'_card (Finset.mem_union_right _ hs)
  rw [hisrc_eq]
  dsimp only
  let Occ := {p : Fin C × Fin m // ∃ z : V, msspSubsetIdx C A' z = some p}
  let f : Occ → V := fun p ↦ p.2.choose
  have hf_idx : ∀ p : Occ, msspSubsetIdx C A' (f p) = some p.1 := fun p ↦ p.2.choose_spec
  have hf_mem : ∀ p : Occ, f p ∈ A' := fun p ↦ mem_of_msspSubsetIdx_some (hf_idx p)
  have hf_surj : ∀ a ∈ A', ∃ p : Occ, f p = a := by
    intro a ha
    obtain ⟨p, hp⟩ := msspSubsetIdx_some_of_card_le C A' hA'_card ha
    refine ⟨⟨p, a, hp⟩, msspSubsetIdx_inj C A' (hf_idx ⟨p, a, hp⟩) hp⟩
  let Mfull : (Fin C × Fin m) → (Fin C × Fin m) → ℝ≥0∞ := fun p₁ p₂ ↦
    ⨅ (x : V) (_ : msspSubsetIdx C A' x = some p₁),
      ⨅ (y : V) (_ : msspSubsetIdx C A' y = some p₂), hopDist G₁ w₁ h x y
  let Mocc : Occ → Occ → ℝ≥0∞ := fun p₁ p₂ ↦ hopDist G₁ w₁ h (f p₁) (f p₂)
  have hMfull_occ : ∀ p₁ p₂ : Occ, Mfull p₁.1 p₂.1 = Mocc p₁ p₂ := by
    intro p₁ p₂
    dsimp only [Mfull, Mocc]
    refine le_antisymm (iInf₂_le_of_le (f p₁) (hf_idx p₁) (iInf₂_le (f p₂) (hf_idx p₂))) ?_
    refine le_iInf₂ fun x hx ↦ le_iInf₂ fun y hy ↦ ?_
    rw [msspSubsetIdx_inj C A' hx (hf_idx p₁), msspSubsetIdx_inj C A' hy (hf_idx p₂)]
  have hMfull_top : ∀ p₁ p₂ : Fin C × Fin m,
      (¬ ∃ x, msspSubsetIdx C A' x = some p₁) ∨ (¬ ∃ y, msspSubsetIdx C A' y = some p₂) →
      Mfull p₁ p₂ = ⊤ := by
    rintro p₁ p₂ (h1 | h2)
    · exact top_unique (le_iInf₂ fun x hx ↦ (h1 ⟨x, hx⟩).elim)
    · exact top_unique (le_iInf₂ fun x _ ↦ le_iInf₂ fun y hy ↦ (h2 ⟨y, hy⟩).elim)
  have hskel_eq : ∀ p₁ p₂ : Occ, skelDist Mfull p₁.1 p₂.1 = skelDist Mocc p₁ p₂ := by
    intro p₁ p₂
    refine le_antisymm ?_ ?_
    · have hmap : ∀ {a b : Occ} (q : (skelGraph Mocc).Walk a b),
          graphDist (skelGraph Mfull) (skelWeight Mfull) a.1 b.1 ≤
            ENNReal.ofReal (SimpleGraph.walkLength (skelWeight Mocc) q) := by
        intro a b q
        induction q with
        | nil => simp
        | cons hadj q' ih =>
          rename_i x y z
          have hadj' : (skelGraph Mfull).Adj x.1 y.1 := by
            rw [skelGraph_adj_iff]
            have h' := skelGraph_adj_iff.mp hadj
            refine ⟨fun h ↦ h'.1 (Subtype.ext h), ?_, ?_⟩
            · rw [hMfull_occ x y]; exact h'.2.1
            · rw [hMfull_occ y x]; exact h'.2.2
          have hw_eq : skelWeight Mfull s(x.1, y.1) = skelWeight Mocc s(x, y) := by
            rw [skelWeight_mk, skelWeight_mk, hMfull_occ x y, hMfull_occ y x]
          rw [SimpleGraph.walkLength_cons,
            ENNReal.ofReal_add (skelWeight_nonneg Mocc hadj)
              (SimpleGraph.walkLength_nonneg _ (skelWeight_nonneg Mocc) q')]
          exact (graphDist_triangle (skelWeight_nonneg Mfull) x.1 y.1 z.1).trans
            (add_le_add (hw_eq ▸ graphDist_adj_le hadj') ih)
      rw [skelDist_eq_graphDist, skelDist_eq_graphDist]
      by_cases hr : (skelGraph Mocc).Reachable p₁ p₂
      · obtain ⟨q, -, hq⟩ := exists_isPath_eq_graphDist (skelWeight_nonneg Mocc) hr
        rw [← hq]; exact hmap q
      · rw [graphDist_eq_top_of_not_reachable hr]; exact le_top
    · have hmap : ∀ {a b : Fin C × Fin m} (ha : ∃ x, msspSubsetIdx C A' x = some a)
          (hb : ∃ y, msspSubsetIdx C A' y = some b) (q : (skelGraph Mfull).Walk a b),
          graphDist (skelGraph Mocc) (skelWeight Mocc) ⟨a, ha⟩ ⟨b, hb⟩ ≤
            ENNReal.ofReal (SimpleGraph.walkLength (skelWeight Mfull) q) := by
        intro a b ha hb q
        induction q with
        | nil => simp
        | cons hadj q' ih =>
          rename_i x y z
          have h' := skelGraph_adj_iff.mp hadj
          have hy : ∃ w, msspSubsetIdx C A' w = some y := by
            by_contra hny
            exact h'.2.1.ne (hMfull_top x y (Or.inr hny))
          have hadj' : (skelGraph Mocc).Adj ⟨x, ha⟩ ⟨y, hy⟩ := by
            rw [skelGraph_adj_iff]
            refine ⟨fun h ↦ h'.1 (congrArg Subtype.val h), ?_, ?_⟩
            · rw [← hMfull_occ ⟨x, ha⟩ ⟨y, hy⟩]; exact h'.2.1
            · rw [← hMfull_occ ⟨y, hy⟩ ⟨x, ha⟩]; exact h'.2.2
          have hw_eq : skelWeight Mocc s(⟨x, ha⟩, ⟨y, hy⟩) = skelWeight Mfull s(x, y) := by
            rw [skelWeight_mk, skelWeight_mk, hMfull_occ ⟨x, ha⟩ ⟨y, hy⟩,
              hMfull_occ ⟨y, hy⟩ ⟨x, ha⟩]
          rw [SimpleGraph.walkLength_cons,
            ENNReal.ofReal_add (skelWeight_nonneg Mfull hadj)
              (SimpleGraph.walkLength_nonneg _ (skelWeight_nonneg Mfull) q')]
          exact (graphDist_triangle (skelWeight_nonneg Mocc) ⟨x, ha⟩ ⟨y, hy⟩ ⟨z, hb⟩).trans
            (add_le_add (hw_eq ▸ graphDist_adj_le hadj') (ih hy hb))
      rw [skelDist_eq_graphDist, skelDist_eq_graphDist]
      by_cases hr : (skelGraph Mfull).Reachable p₁.1 p₂.1
      · obtain ⟨q, -, hq⟩ := exists_isPath_eq_graphDist (skelWeight_nonneg Mfull) hr
        rw [← hq]; exact hmap p₁.2 p₂.2 q
      · rw [graphDist_eq_top_of_not_reachable hr]; exact le_top
  let isrcOcc : Occ := ⟨isrc_val, s, hisrc_eq⟩
  have hf_isrc : f isrcOcc = s := msspSubsetIdx_inj C A' (hf_idx isrcOcc) hisrc_eq
  have hdist_occ : ∀ p : Occ,
      (⨅ (z : V) (_ : msspSubsetIdx C A' z = some p.1), hopDist G₁ w₁ h u z) =
      hopDist G₁ w₁ h u (f p) := fun p ↦
    le_antisymm (iInf₂_le (f p) (hf_idx p))
      (le_iInf₂ fun z hz ↦ by rw [msspSubsetIdx_inj C A' hz (hf_idx p)])
  have hest_eq :
      min (⨅ (z : V) (_ : msspSubsetIdx C A' z = some isrc_val), hopDist G₁ w₁ h u z)
        (⨅ p : Fin C × Fin m,
          (⨅ (z : V) (_ : msspSubsetIdx C A' z = some p), hopDist G₁ w₁ h u z) +
            skelDist Mfull p isrc_val) =
      min (hopDist G₁ w₁ h u (f isrcOcc))
        (⨅ p : Occ, hopDist G₁ w₁ h u (f p) + skelDist Mocc p isrcOcc) := by
    congr 1
    · exact hdist_occ isrcOcc
    · refine le_antisymm ?_ ?_
      · refine le_iInf fun p ↦ ?_
        refine iInf_le_of_le p.1 ?_
        rw [hdist_occ p, hskel_eq p isrcOcc]
      · refine le_iInf fun p ↦ ?_
        by_cases hp : ∃ z, msspSubsetIdx C A' z = some p
        · refine iInf_le_of_le ⟨p, hp⟩ ?_
          rw [hdist_occ ⟨p, hp⟩, hskel_eq ⟨p, hp⟩ isrcOcc]
        · have htop : (⨅ (z : V) (_ : msspSubsetIdx C A' z = some p), hopDist G₁ w₁ h u z) = ⊤ :=
            top_unique (le_iInf₂ fun z hz ↦ (hp ⟨z, hz⟩).elim)
          rw [htop, top_add]; exact le_top
  change graphDist G w u s ≤
      min (⨅ (z : V) (_ : msspSubsetIdx C A' z = some isrc_val), hopDist G₁ w₁ h u z)
        (⨅ p : Fin C × Fin m,
          (⨅ (z : V) (_ : msspSubsetIdx C A' z = some p), hopDist G₁ w₁ h u z) +
            skelDist Mfull p isrc_val) ∧
    min (⨅ (z : V) (_ : msspSubsetIdx C A' z = some isrc_val), hopDist G₁ w₁ h u z)
        (⨅ p : Fin C × Fin m,
          (⨅ (z : V) (_ : msspSubsetIdx C A' z = some p), hopDist G₁ w₁ h u z) +
            skelDist Mfull p isrc_val) ≤
      ENNReal.ofReal (1 + ε) * graphDist G w u s
  rw [hest_eq]
  simpa only [hf_isrc] using mssp_estimate_stretch hu hW hWmax hG₁_ge_G hw₁0 hw₁le hG₁_dist
    htop2 A' hA'_hit hε0 hε1 f hf_mem hf_surj (fun _ _ ↦ rfl) u isrcOcc

end Papers.arxiv_1911_07154

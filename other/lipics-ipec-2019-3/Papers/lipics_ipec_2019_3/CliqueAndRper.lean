module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser and Christian Engels,
   "Parameterized Valiant's Classes", lipics-ipec-2019-3, DOI:
   https://doi.org/10.4230/LIPIcs.IPEC.2019.3. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ipec_2019_3.VFPTExamples
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Clique in `VW[1]` and Rectangular Permanent in `VFPT`

Formalizes:
- **Example 4.4 & Section 4**: The parameterized clique family `(Clique_{n, k})`, its degree
  parameterization `Clique_{n, k} = H_{\binom{k}{2} + k}(Clique_n)`, and membership
  `Clique ∈ VW[1]` (`Clique ∈ VW_deg[1]`).
- **Example 4.6 & Theorem 5.5**: The rectangular permanent family `rper = (rper_{n, k})` and its
  membership `rper ∈ VFPT` via column-prefix subset dynamic programming.
-/

public section

namespace Papers.lipics_ipec_2019_3

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

universe u

/-! ### Example 4.4: Parameterized Clique Family (`Clique ∈ VW_deg[1]`) -/

section CliqueExample

/-- Full (unparameterized) clique polynomial `Clique_n` (Example 4.4 (1)). -/
@[expose] noncomputable def cliqueFullPoly (K : Type u) [CommRing K] (n : ℕ) :
    MvPolynomial (Fin (n + n * n)) K :=
  ∑ C : Finset (Fin n),
    (∏ p ∈ (upperPairs n).filter (fun p => p.1 ∈ C ∧ p.2 ∈ C),
      edgeVar (K := K) n p.1 p.2) *
    (∏ i ∈ C, vertVar (K := K) n i)

/-- Parameterized clique polynomial `Clique_{n, k}` (Example 4.4 (2)). -/
@[expose] noncomputable def cliquePoly (K : Type u) [CommRing K] (n k : ℕ) :
    MvPolynomial (Fin (n + n * n)) K :=
  ∑ C ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    (∏ p ∈ (upperPairs n).filter (fun p => p.1 ∈ C ∧ p.2 ∈ C),
      edgeVar (K := K) n p.1 p.2) *
    (∏ i ∈ C, vertVar (K := K) n i)

/-- The parameterized clique family `(Clique_{n, k})` (Example 4.4). -/
@[expose] noncomputable def cliqueFamily (K : Type u) [CommRing K] : ParamPolynomialFamily K where
  vars n := n + n * n
  poly n k := cliquePoly K n k

variable {K : Type u} [CommRing K]

theorem cliquePoly_eq_sum (n k : ℕ) :
    cliquePoly K n k =
      ∑ C ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (∏ p ∈ (upperPairs n).filter (fun p => p.1 ∈ C ∧ p.2 ∈ C),
          edgeVar (K := K) n p.1 p.2) *
        (∏ i ∈ C, vertVar (K := K) n i) := rfl

/-- Number of strictly ordered pairs `(i, j)` with `i < j` inside a finset `C` of size `k` is
`k.choose 2`. -/
private theorem card_upperPairs_filter_mem {n : ℕ} (C : Finset (Fin n)) :
    ((upperPairs n).filter (fun p => p.1 ∈ C ∧ p.2 ∈ C)).card = C.card.choose 2 := by
  classical
  have h1 : 2 * ((upperPairs n).filter (fun p => p.1 ∈ C ∧ p.2 ∈ C)).card =
      (C.offDiag).card := by
    let S := (upperPairs n).filter (fun p => p.1 ∈ C ∧ p.2 ∈ C)
    let T := S.image Prod.swap
    have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun p hp1 hp2 => by
      rcases Finset.mem_image.mp hp2 with ⟨q, hq, rfl⟩
      have h1lt : q.swap.1 < q.swap.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
      have h2lt : q.1 < q.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      dsimp only [Prod.swap] at h1lt
      exact lt_asymm h1lt h2lt
    have hunion : S ∪ T = C.offDiag := by
      ext ⟨a, b⟩
      simp only [S, T, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        mem_upperPairs_iff, Finset.mem_offDiag, Prod.exists, Prod.swap_prod_mk,
        Prod.mk.injEq]
      constructor
      · rintro (⟨hab, ha, hb⟩ | ⟨x, y, ⟨hxy, hx, hy⟩, rfl, rfl⟩)
        · exact ⟨ha, hb, ne_of_lt hab⟩
        · exact ⟨hy, hx, ne_of_gt hxy⟩
      · rintro ⟨ha, hb, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hlt, ha, hb⟩
        · exact Or.inr ⟨b, a, ⟨hgt, hb, ha⟩, rfl, rfl⟩
    have hTcard : T.card = S.card :=
      Finset.card_image_of_injective S Prod.swap_injective
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hTcard, two_mul]
  rw [Finset.offDiag_card] at h1
  have hchoose : 2 * C.card.choose 2 = C.card * (C.card - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self C.card).two_dvd
  have hsq : C.card * C.card - C.card = C.card * (C.card - 1) := by
    cases h : C.card with
    | zero => simp
    | succ m =>
      rw [Nat.succ_sub_one, Nat.mul_succ, Nat.add_sub_cancel]
  omega

/-- Each clique term for `C` is homogeneous of degree `C.card.choose 2 + C.card`. -/
private theorem isHomogeneous_clique_term {n : ℕ} (C : Finset (Fin n)) :
    ((∏ p ∈ (upperPairs n).filter (fun p => p.1 ∈ C ∧ p.2 ∈ C),
        edgeVar (K := K) n p.1 p.2) *
      (∏ i ∈ C, vertVar (K := K) n i)).IsHomogeneous (C.card.choose 2 + C.card) := by
  have hE : (∏ p ∈ (upperPairs n).filter (fun p => p.1 ∈ C ∧ p.2 ∈ C),
      edgeVar (K := K) n p.1 p.2).IsHomogeneous (C.card.choose 2) := by
    rw [← card_upperPairs_filter_mem C]
    exact isHomogeneous_prod_deg_one _ (fun p : Fin n × Fin n => edgeVar (K := K) n p.1 p.2)
      (fun _ _ => isHomogeneous_X K _)
  have hV : (∏ i ∈ C, vertVar (K := K) n i).IsHomogeneous C.card :=
    isHomogeneous_prod_deg_one C (fun i => vertVar (K := K) n i) (fun _ _ => isHomogeneous_X K _)
  exact hE.mul hV

/-- `Clique` is parameterized by the degree: `Clique_{n, k} = H_{k.choose 2 + k}(Clique_n)`. -/
theorem cliqueFamily_isDegreeParameterized : (cliqueFamily K).IsDegreeParameterized := by
  classical
  refine ⟨fun n => cliqueFullPoly K n, fun k => k.choose 2 + k,
    ⟨PolynomiallyBounded.id.add (PolynomiallyBounded.id.mul PolynomiallyBounded.id), ?_⟩,
    fun n k => ?_⟩
  · refine ((PolynomiallyBounded.id.mul PolynomiallyBounded.id).add
      PolynomiallyBounded.id).mono_of_le fun n => ?_
    change (cliqueFullPoly K n).totalDegree ≤ n * n + n
    refine totalDegree_finsetSum_le fun C _ => (totalDegree_mul _ _).trans ?_
    have h1 : (∏ p ∈ (upperPairs n).filter (fun p => p.1 ∈ C ∧ p.2 ∈ C),
        edgeVar (K := K) n p.1 p.2).totalDegree ≤ n * n := by
      refine (totalDegree_finsetProd _ _).trans ?_
      calc ∑ p ∈ (upperPairs n).filter (fun p => p.1 ∈ C ∧ p.2 ∈ C),
              (edgeVar (K := K) n p.1 p.2).totalDegree
          ≤ ∑ _p ∈ (upperPairs n).filter (fun p => p.1 ∈ C ∧ p.2 ∈ C), 1 :=
            Finset.sum_le_sum fun _ _ => totalDegree_X_le _
        _ = ((upperPairs n).filter (fun p => p.1 ∈ C ∧ p.2 ∈ C)).card := by simp
        _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_univ _
        _ = n * n := by simp
    have h2 : (∏ i ∈ C, vertVar (K := K) n i).totalDegree ≤ n := by
      refine (totalDegree_finsetProd _ _).trans ?_
      calc ∑ i ∈ C, (vertVar (K := K) n i).totalDegree
          ≤ ∑ _i ∈ C, 1 := Finset.sum_le_sum fun _ _ => totalDegree_X_le _
        _ = C.card := by simp
        _ ≤ n := by simpa using C.card_le_univ
    omega
  · change cliquePoly K n k = (cliqueFullPoly K n).homogeneousComponent (k.choose 2 + k)
    unfold cliqueFullPoly cliquePoly
    rw [map_sum]
    have hinj : ∀ a b : ℕ, a.choose 2 + a = b.choose 2 + b → a = b := by
      intro a b h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hc : a.choose 2 ≤ b.choose 2 := Nat.choose_le_choose 2 (le_of_lt hlt)
        omega
      · have hc : b.choose 2 ≤ a.choose 2 := Nat.choose_le_choose 2 (le_of_lt hgt)
        omega
    have hcomp : ∀ C : Finset (Fin n),
        ((∏ p ∈ (upperPairs n).filter (fun p => p.1 ∈ C ∧ p.2 ∈ C),
            edgeVar (K := K) n p.1 p.2) *
          (∏ i ∈ C, vertVar (K := K) n i)).homogeneousComponent (k.choose 2 + k) =
          if C.card = k then
            (∏ p ∈ (upperPairs n).filter (fun p => p.1 ∈ C ∧ p.2 ∈ C),
              edgeVar (K := K) n p.1 p.2) *
            (∏ i ∈ C, vertVar (K := K) n i)
          else 0 := fun C => by
      rw [homogeneousComponent_of_isHomogeneous (isHomogeneous_clique_term C)]
      by_cases hC : C.card = k
      · subst hC; simp
      · have hne : C.card.choose 2 + C.card ≠ k.choose 2 + k := fun h => hC (hinj _ _ h)
        simp [hC, hne]
    simp_rw [hcomp, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext C
    simp [Finset.mem_powersetCard]

private lemma line_depthWith_le_of {σ : Signature} {m g : ℕ} (cost : σ.Op → ℕ)
    (l : Line σ m g) (d : Wire m g → ℕ) {B : ℕ}
    (h1 : cost l.op ≤ B) (h2 : ∀ a, cost l.op + d (l.wires a) ≤ B) :
    l.depthWith cost d ≤ B := by
  rw [Line.depthWith_eq_sup]
  have hsup : Finset.univ.sup (fun a => d (l.wires a)) ≤ B - cost l.op :=
    Finset.sup_le fun a _ => by have := h2 a; omega
  omega

private lemma foldl_max_le : ∀ (k : ℕ) (f : Fin k → ℕ) (init M : ℕ),
    init ≤ M → (∀ i, f i ≤ M) → Fin.foldl k (fun acc i => max acc (f i)) init ≤ M
  | 0, _, _, _, h0, _ => h0
  | k + 1, f, init, M, h0, hf => by
    rw [Fin.foldl_succ]
    exact foldl_max_le k (fun i => f i.succ) (max init (f 0)) M (max_le h0 (hf 0))
      fun i => hf i.succ

private lemma wireDepths_gate_last_le {σ : Signature} {m g : ℕ}
    (p : Program σ m g) (l : Line σ m g) {B : ℕ}
    (h1 : 1 ≤ B) (h2 : ∀ a, 1 + p.wireDepths (l.wires a) ≤ B) :
    (p.gate l).wireDepths (Wire.gate (Fin.last g)) ≤ B := by
  simp only [Program.wireDepths, Wire.elim_gate, Program.depths_gate_last, Line.depth]
  have hfold := foldl_max_le (σ.Arity l.op)
    (fun k => Wire.elim (fun _ => 0) p.depths (l.wires k)) 0 (B - 1) (by omega) fun a => by
      have ha : 1 + Wire.elim (fun _ => 0) p.depths (l.wires a) ≤ B := h2 a
      omega
  omega

private lemma wireDepthsWith_gate_last {σ : Signature} {m g : ℕ} (cost : σ.Op → ℕ)
    (p : Program σ m g) (l : Line σ m g) :
    (p.gate l).wireDepthsWith cost (Wire.gate (Fin.last g)) =
      l.depthWith cost (p.wireDepthsWith cost) := by
  simp [Program.wireDepthsWith, Program.depthsWith_gate_last]

/-- Helper: build an unbounded-fan-in weft-1 circuit of depth `≤ 6` computing
`∏_{i < j} (E_{i, j} v_i v_j + 1 - v_i v_j) * ∏_i (X_i v_i + 1 - v_i)` on
`(n + n * n) + n` variables. -/
private theorem exists_weft1_clique_circuit (n : ℕ) :
    ∃ c : Circuit (unboundedArithSignature K) ((n + n * n) + n) 1,
      unboundedPolynomial c 0 =
        (∏ p ∈ upperPairs n,
          (X (Fin.castAdd n (Fin.natAdd n (finProdFinEquiv p))) *
              X (Fin.natAdd (n + n * n) p.1) * X (Fin.natAdd (n + n * n) p.2) +
            1 - X (Fin.natAdd (n + n * n) p.1) * X (Fin.natAdd (n + n * n) p.2))) *
        (∏ i : Fin n,
          (X (Fin.castAdd n (Fin.castAdd (n * n) i)) * X (Fin.natAdd (n + n * n) i) +
            1 - X (Fin.natAdd (n + n * n) i))) ∧
      unboundedSize c ≤ 20 * (n * n + n) + 10 ∧
      c.depth ≤ 6 ∧ c.weft ≤ 1 := by
  classical
  let m := (n + n * n) + n
  let pairsList : List (Fin n × Fin n) := (upperPairs n).toList
  let vertsList : List (Fin n) := List.finRange n
  let p0 : Program (unboundedArithSignature K) m 0 := .empty
  let p1 : Program (unboundedArithSignature K) m 1 := p0.gate ⟨.const 1, Fin.elim0⟩
  let p2 : Program (unboundedArithSignature K) m 2 := p1.gate ⟨.const (-1), Fin.elim0⟩
  have hp2_one : p2.trace (unboundedArithInterpWith (K := K) C) X (Wire.gate 0) = 1 := by
    change p2.trace (unboundedArithInterpWith (K := K) C) X (Wire.gate (Fin.last 0)).castSucc = 1
    rw [Program.trace_gate_castSucc, Program.trace_gate_last]
    simp
  have hp2_neg : p2.trace (unboundedArithInterpWith (K := K) C) X (Wire.gate 1) = -1 := by
    change p2.trace (unboundedArithInterpWith (K := K) C) X (Wire.gate (Fin.last 1)) = -1
    rw [Program.trace_gate_last]
    simp
  have hp2_dep : ∀ w : Wire m 2, p2.wireDepths w ≤ 1 := fun w => by
    cases w with
    | input _ => simp
    | gate j =>
      fin_cases j
      · change p2.wireDepths (Wire.gate (Fin.last 0)).castSucc ≤ 1
        rw [Program.wireDepths_gate_castSucc]
        exact wireDepths_gate_last_le _ _ (by omega) fun a => a.elim0
      · change p2.wireDepths (Wire.gate (Fin.last 1)) ≤ 1
        exact wireDepths_gate_last_le _ _ (by omega) fun a => a.elim0
  have hp2_weft : ∀ w : Wire m 2, p2.wireDepthsWith (largeGateCost _) w = 0 := fun w => by
    cases w with
    | input _ => simp
    | gate j =>
      fin_cases j
      · change p2.wireDepthsWith (largeGateCost _) (Wire.gate (Fin.last 0)).castSucc = 0
        rw [Program.wireDepthsWith_gate_castSucc, wireDepthsWith_gate_last]
        refine Nat.eq_zero_of_le_zero
          (line_depthWith_le_of _ _ _
            (by simp [largeGateCost])
            fun a => a.elim0)
      · change p2.wireDepthsWith (largeGateCost _) (Wire.gate (Fin.last 1)) = 0
        rw [wireDepthsWith_gate_last]
        refine Nat.eq_zero_of_le_zero
          (line_depthWith_le_of _ _ _
            (by simp [largeGateCost])
            fun a => a.elim0)
  have hp2_size : ∑ idx : Fin 2, ((p2.lines idx).op.arity + 1) = 2 := by
    rw [Fin.sum_univ_two]
    have h0 : (p2.lines 0).op.arity = 0 := by
      change (p2.lines (Fin.last 0).castSucc).op.arity = 0
      rw [Program.lines_gate_castSucc, Line.mapWires_op, Program.lines_gate_last]
      rfl
    have h1 : (p2.lines 1).op.arity = 0 := by
      change (p2.lines (Fin.last 1)).op.arity = 0
      rw [Program.lines_gate_last]
      rfl
    omega
  -- Append 4 binary gates computing `A * B + 1 - B` for wires `wA`, `wB` of depth ≤ 1, weft 0
  have hAddGadget : ∀ {g : ℕ} (p : Program (unboundedArithSignature K) m g)
      (w1 wNeg wA wB : Wire m g),
      p.trace (unboundedArithInterpWith C) X w1 = 1 →
      p.trace (unboundedArithInterpWith C) X wNeg = -1 →
      p.wireDepths w1 ≤ 1 → p.wireDepths wNeg ≤ 1 →
      p.wireDepths wA ≤ 1 → p.wireDepths wB ≤ 1 →
      p.wireDepthsWith (largeGateCost _) w1 = 0 →
      p.wireDepthsWith (largeGateCost _) wNeg = 0 →
      p.wireDepthsWith (largeGateCost _) wA = 0 →
      p.wireDepthsWith (largeGateCost _) wB = 0 →
      ∃ (p' : Program (unboundedArithSignature K) m (g + 4))
        (lift : Wire m g → Wire m (g + 4)) (wOut : Wire m (g + 4)),
        (∀ w, p'.trace (unboundedArithInterpWith C) X (lift w) =
          p.trace (unboundedArithInterpWith C) X w) ∧
        (∀ w, p'.wireDepths (lift w) = p.wireDepths w) ∧
        (∀ w, p'.wireDepthsWith (largeGateCost _) (lift w) =
          p.wireDepthsWith (largeGateCost _) w) ∧
        p'.trace (unboundedArithInterpWith C) X wOut =
          p.trace (unboundedArithInterpWith C) X wA * p.trace (unboundedArithInterpWith C) X wB +
            1 - p.trace (unboundedArithInterpWith C) X wB ∧
        p'.wireDepths wOut ≤ 4 ∧
        p'.wireDepthsWith (largeGateCost _) wOut = 0 ∧
        (∑ idx : Fin (g + 4), ((p'.lines idx).op.arity + 1)) =
          (∑ idx : Fin g, ((p.lines idx).op.arity + 1)) + 12 := by
    intro g p w1 wNeg wA wB h1 hNeg hd1 hdNeg hdA hdB hw1 hwNeg hwA hwB
    let l0 : Line (unboundedArithSignature K) m g := ⟨.mul 2, ![wA, wB]⟩
    let q1 := p.gate l0
    let l1 : Line (unboundedArithSignature K) m (g + 1) :=
      ⟨.mul 2, ![wNeg.castSucc, wB.castSucc]⟩
    let q2 := q1.gate l1
    let l2 : Line (unboundedArithSignature K) m (g + 2) :=
      ⟨.add 2, ![(Wire.gate (Fin.last g)).castSucc, w1.castSucc.castSucc]⟩
    let q3 := q2.gate l2
    let l3 : Line (unboundedArithSignature K) m (g + 3) :=
      ⟨.add 2, ![Wire.gate (Fin.last (g + 2)), (Wire.gate (Fin.last (g + 1))).castSucc]⟩
    let q4 := q3.gate l3
    let lift : Wire m g → Wire m (g + 4) := fun w => w.castSucc.castSucc.castSucc.castSucc
    refine ⟨q4, lift, Wire.gate (Fin.last (g + 3)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w
      simp [q4, q3, q2, q1, lift, Program.trace_gate_castSucc]
    · intro w
      simp [q4, q3, q2, q1, lift, Program.wireDepths_gate_castSucc]
    · intro w
      simp [q4, q3, q2, q1, lift, Program.wireDepthsWith_gate_castSucc]
    · have hq1 : q1.trace (unboundedArithInterpWith C) X (Wire.gate (Fin.last g)) =
          p.trace (unboundedArithInterpWith C) X wA *
            p.trace (unboundedArithInterpWith C) X wB := by
        rw [Program.trace_gate_last]
        simp only [l0, unboundedArithInterpWith_mul, Fin.prod_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
      have hq2 : q2.trace (unboundedArithInterpWith C) X (Wire.gate (Fin.last (g + 1))) =
          -(p.trace (unboundedArithInterpWith C) X wB) := by
        rw [Program.trace_gate_last]
        simp only [l1, unboundedArithInterpWith_mul, Fin.prod_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc, hNeg]
        ring
      have hq3 : q3.trace (unboundedArithInterpWith C) X (Wire.gate (Fin.last (g + 2))) =
          p.trace (unboundedArithInterpWith C) X wA *
            p.trace (unboundedArithInterpWith C) X wB + 1 := by
        rw [Program.trace_gate_last]
        simp only [l2, unboundedArithInterpWith_add, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc,
          Program.trace_gate_castSucc, hq1, h1]
      rw [Program.trace_gate_last]
      simp only [l3, unboundedArithInterpWith_add, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_eq_add_neg]
      rw [Program.trace_gate_castSucc, hq3, hq2]
    · have hdep_q1 : q1.wireDepths (Wire.gate (Fin.last g)) ≤ 2 := by
        refine wireDepths_gate_last_le _ _ (by omega) fun a => ?_
        fin_cases a <;> simp [l0] <;> omega
      have hdep_q2 : q2.wireDepths (Wire.gate (Fin.last (g + 1))) ≤ 2 := by
        refine wireDepths_gate_last_le _ _ (by omega) fun a => ?_
        fin_cases a <;> simp [q1, l1, Program.wireDepths_gate_castSucc] <;> omega
      have hdep_q3 : q3.wireDepths (Wire.gate (Fin.last (g + 2))) ≤ 3 := by
        refine wireDepths_gate_last_le _ _ (by omega) fun a => ?_
        fin_cases a
        · change 1 + q2.wireDepths (Wire.gate (Fin.last g)).castSucc ≤ 3
          rw [Program.wireDepths_gate_castSucc]; omega
        · simp [q2, q1, l2, Program.wireDepths_gate_castSucc]; omega
      refine wireDepths_gate_last_le _ _ (by omega) fun a => ?_
      fin_cases a
      · change 1 + q3.wireDepths (Wire.gate (Fin.last (g + 2))) ≤ 4; omega
      · change 1 + q3.wireDepths (Wire.gate (Fin.last (g + 1))).castSucc ≤ 4
        rw [Program.wireDepths_gate_castSucc]; omega
    · have hweft_q1 : q1.wireDepthsWith (largeGateCost _) (Wire.gate (Fin.last g)) = 0 := by
        refine Nat.eq_zero_of_le_zero ?_
        rw [wireDepthsWith_gate_last]
        refine line_depthWith_le_of _ _ _
          (by simp [l0, largeGateCost])
          fun a => ?_
        fin_cases a <;> simp [l0, largeGateCost, hwA, hwB]
      have hweft_q2 : q2.wireDepthsWith (largeGateCost _) (Wire.gate (Fin.last (g + 1))) = 0 := by
        refine Nat.eq_zero_of_le_zero ?_
        rw [wireDepthsWith_gate_last]
        refine line_depthWith_le_of _ _ _
          (by simp [l1, largeGateCost])
          fun a => ?_
        fin_cases a <;> simp [q1, l1, largeGateCost, Program.wireDepthsWith_gate_castSucc,
          hwNeg, hwB]
      have hweft_q3 : q3.wireDepthsWith (largeGateCost _) (Wire.gate (Fin.last (g + 2))) = 0 := by
        refine Nat.eq_zero_of_le_zero ?_
        rw [wireDepthsWith_gate_last]
        refine line_depthWith_le_of _ _ _
          (by simp [l2, largeGateCost])
          fun a => ?_
        fin_cases a
        · change largeGateCost _ l2.op +
            q2.wireDepthsWith (largeGateCost _) (Wire.gate (Fin.last g)).castSucc ≤ 0
          rw [Program.wireDepthsWith_gate_castSucc, hweft_q1]
          simp [l2, largeGateCost]
        · simp [q2, q1, l2, largeGateCost, Program.wireDepthsWith_gate_castSucc, hw1]
      refine Nat.eq_zero_of_le_zero ?_
      rw [wireDepthsWith_gate_last]
      refine line_depthWith_le_of _ _ _
        (by simp [l3, largeGateCost])
        fun a => ?_
      fin_cases a
      · change largeGateCost _ l3.op +
          q3.wireDepthsWith (largeGateCost _) (Wire.gate (Fin.last (g + 2))) ≤ 0
        rw [hweft_q3]
        simp [l3, largeGateCost]
      · change largeGateCost _ l3.op +
          q3.wireDepthsWith (largeGateCost _) (Wire.gate (Fin.last (g + 1))).castSucc ≤ 0
        rw [Program.wireDepthsWith_gate_castSucc, hweft_q2]
        simp [l3, largeGateCost]
    · simp only [q4, q3, q2, q1]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc]
      simp only [Program.lines_gate_castSucc, Program.lines_gate_last, Line.mapWires_op,
        l3, l2, l1, l0]
      change (∑ idx : Fin g, ((p.lines idx).op.arity + 1)) + (2 + 1) + (2 + 1) + (2 + 1) +
          (2 + 1) = (∑ idx : Fin g, ((p.lines idx).op.arity + 1)) + 12
      omega
  -- Build all pair factors by induction on `pairsList`
  have hBuildPairs : ∀ (L : List (Fin n × Fin n)),
      ∃ (g : ℕ) (p : Program (unboundedArithSignature K) m g)
        (w1 wNeg : Wire m g) (outs : Fin L.length → Wire m g),
        p.trace (unboundedArithInterpWith C) X w1 = 1 ∧
        p.trace (unboundedArithInterpWith C) X wNeg = -1 ∧
        p.wireDepths w1 ≤ 1 ∧ p.wireDepths wNeg ≤ 1 ∧
        p.wireDepthsWith (largeGateCost _) w1 = 0 ∧
        p.wireDepthsWith (largeGateCost _) wNeg = 0 ∧
        (∀ idx : Fin L.length,
          let pr := L.get idx
          p.trace (unboundedArithInterpWith C) X (outs idx) =
            X (Fin.castAdd n (Fin.natAdd n (finProdFinEquiv pr))) *
                X (Fin.natAdd (n + n * n) pr.1) * X (Fin.natAdd (n + n * n) pr.2) +
              1 - X (Fin.natAdd (n + n * n) pr.1) * X (Fin.natAdd (n + n * n) pr.2)) ∧
        (∀ idx, p.wireDepths (outs idx) ≤ 4) ∧
        (∀ idx, p.wireDepthsWith (largeGateCost _) (outs idx) = 0) ∧
        (∑ idx : Fin g, ((p.lines idx).op.arity + 1)) ≤ 15 * L.length + 2 := by
    intro L
    induction L with
    | nil =>
      refine ⟨2, p2, Wire.gate 0, Wire.gate 1, Fin.elim0, hp2_one, hp2_neg,
        hp2_dep _, hp2_dep _, hp2_weft _, hp2_weft _,
        fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by omega⟩
    | cons pr tl ih =>
      obtain ⟨g, p, w1, wNeg, outs, h1, hNeg, hd1, hdNeg, hw1, hwNeg,
        houts, hdouts, hwouts, hsz⟩ := ih
      let lvv : Line (unboundedArithSignature K) m g :=
        ⟨.mul 2, ![.input (Fin.natAdd (n + n * n) pr.1), .input (Fin.natAdd (n + n * n) pr.2)]⟩
      let p' := p.gate lvv
      have hvv_tr : p'.trace (unboundedArithInterpWith C) X (Wire.gate (Fin.last g)) =
          X (Fin.natAdd (n + n * n) pr.1) * X (Fin.natAdd (n + n * n) pr.2) := by
        rw [Program.trace_gate_last]
        simp [lvv, Fin.prod_univ_two]
      have hvv_dep : p'.wireDepths (Wire.gate (Fin.last g)) ≤ 1 := by
        refine wireDepths_gate_last_le _ _ (by omega) fun a => ?_
        fin_cases a <;> simp [lvv]
      have hvv_weft : p'.wireDepthsWith (largeGateCost _) (Wire.gate (Fin.last g)) = 0 := by
        refine Nat.eq_zero_of_le_zero ?_
        rw [wireDepthsWith_gate_last]
        refine line_depthWith_le_of _ _ _
          (by simp [lvv, largeGateCost])
          fun a => ?_
        fin_cases a <;> simp [lvv, largeGateCost]
      obtain ⟨p'', lift, wOut, htr, hdep, hweft, hwOut, hdwOut, hwwOut, hsz''⟩ :=
        hAddGadget p' w1.castSucc wNeg.castSucc
          (.input (Fin.castAdd n (Fin.natAdd n (finProdFinEquiv pr))))
          (Wire.gate (Fin.last g))
          (by simpa [p'] using h1) (by simpa [p'] using hNeg)
          (by simpa [p'] using hd1) (by simpa [p'] using hdNeg)
          (by simp) hvv_dep
          (by simpa [p'] using hw1) (by simpa [p'] using hwNeg)
          (by simp) hvv_weft
      refine ⟨g + 1 + 4, p'', lift w1.castSucc, lift wNeg.castSucc,
        Fin.cons wOut (fun i => lift (outs i).castSucc),
        by rw [htr]; simpa [p'] using h1,
        by rw [htr]; simpa [p'] using hNeg,
        by rw [hdep]; simpa [p'] using hd1,
        by rw [hdep]; simpa [p'] using hdNeg,
        by rw [hweft]; simpa [p'] using hw1,
        by rw [hweft]; simpa [p'] using hwNeg,
        fun idx => ?_, fun idx => ?_, fun idx => ?_, ?_⟩
      · induction idx using Fin.cases with
        | zero =>
          change p''.trace (unboundedArithInterpWith C) X wOut = _
          rw [hwOut, Program.trace_input, hvv_tr]
          simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero]
          ring
        | succ j =>
          change p''.trace (unboundedArithInterpWith C) X (lift (outs j).castSucc) = _
          rw [htr, Program.trace_gate_castSucc]
          exact houts j
      · induction idx using Fin.cases with
        | zero => exact hdwOut
        | succ j =>
          change p''.wireDepths (lift (outs j).castSucc) ≤ 4
          rw [hdep, Program.wireDepths_gate_castSucc]
          exact hdouts j
      · induction idx using Fin.cases with
        | zero => exact hwwOut
        | succ j =>
          change p''.wireDepthsWith (largeGateCost _) (lift (outs j).castSucc) = 0
          rw [hweft, Program.wireDepthsWith_gate_castSucc]
          exact hwouts j
      · rw [hsz'']
        have hsz' : (∑ idx : Fin (g + 1), ((p'.lines idx).op.arity + 1)) =
            (∑ idx : Fin g, ((p.lines idx).op.arity + 1)) + 3 := by
          rw [Fin.sum_univ_castSucc]
          simp only [p', lvv, Program.lines_gate_castSucc, Program.lines_gate_last,
            Line.mapWires_op]
        rw [hsz']
        simp only [List.length_cons]
        omega
  obtain ⟨gP, pP, w1P, wNegP, outsP, h1P, hNegP, hd1P, hdNegP, hw1P, hwNegP,
    houtsP, hdoutsP, hwoutsP, hszP⟩ := hBuildPairs pairsList
  -- Append all `n` vertex factors by induction on `vertsList`
  have hBuildVerts : ∀ (L : List (Fin n)),
      ∃ (g : ℕ) (p : Program (unboundedArithSignature K) m g)
        (lift : Wire m gP → Wire m g) (outsV : Fin L.length → Wire m g),
        (∀ w, p.trace (unboundedArithInterpWith C) X (lift w) =
          pP.trace (unboundedArithInterpWith C) X w) ∧
        (∀ w, p.wireDepths (lift w) = pP.wireDepths w) ∧
        (∀ w, p.wireDepthsWith (largeGateCost _) (lift w) =
          pP.wireDepthsWith (largeGateCost _) w) ∧
        (∀ idx : Fin L.length,
          let v := L.get idx
          p.trace (unboundedArithInterpWith C) X (outsV idx) =
            X (Fin.castAdd n (Fin.castAdd (n * n) v)) * X (Fin.natAdd (n + n * n) v) +
              1 - X (Fin.natAdd (n + n * n) v)) ∧
        (∀ idx, p.wireDepths (outsV idx) ≤ 4) ∧
        (∀ idx, p.wireDepthsWith (largeGateCost _) (outsV idx) = 0) ∧
        (∑ idx : Fin g, ((p.lines idx).op.arity + 1)) ≤
          (∑ idx : Fin gP, ((pP.lines idx).op.arity + 1)) + 12 * L.length := by
    intro L
    induction L with
    | nil =>
      refine ⟨gP, pP, id, Fin.elim0, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
    | cons v tl ih =>
      obtain ⟨g, p, lift, outsV, htr, hdep, hweft, houtsV, hdoutsV, hwoutsV, hsz⟩ := ih
      obtain ⟨p', lift', wOut, htr', hdep', hweft', hwOut, hdwOut, hwwOut, hsz'⟩ :=
        hAddGadget p (lift w1P) (lift wNegP)
          (.input (Fin.castAdd n (Fin.castAdd (n * n) v)))
          (.input (Fin.natAdd (n + n * n) v))
          (by rw [htr]; exact h1P) (by rw [htr]; exact hNegP)
          (by rw [hdep]; exact hd1P) (by rw [hdep]; exact hdNegP)
          (by simp) (by simp)
          (by rw [hweft]; exact hw1P) (by rw [hweft]; exact hwNegP)
          (by simp) (by simp)
      refine ⟨g + 4, p', lift' ∘ lift, Fin.cons wOut (fun i => lift' (outsV i)),
        fun w => by simp [htr', htr],
        fun w => by simp [hdep', hdep],
        fun w => by simp [hweft', hweft],
        fun idx => ?_, fun idx => ?_, fun idx => ?_, ?_⟩
      · induction idx using Fin.cases with
        | zero =>
          change p'.trace (unboundedArithInterpWith C) X wOut = _
          rw [hwOut, Program.trace_input, Program.trace_input]
          rfl
        | succ j =>
          change p'.trace (unboundedArithInterpWith C) X (lift' (outsV j)) = _
          rw [htr']
          exact houtsV j
      · induction idx using Fin.cases with
        | zero => exact hdwOut
        | succ j =>
          change p'.wireDepths (lift' (outsV j)) ≤ 4
          rw [hdep']
          exact hdoutsV j
      · induction idx using Fin.cases with
        | zero => exact hwwOut
        | succ j =>
          change p'.wireDepthsWith (largeGateCost _) (lift' (outsV j)) = 0
          rw [hweft']
          exact hwoutsV j
      · rw [hsz']; simp only [List.length_cons]; omega
  obtain ⟨gAll, pAll, liftAll, outsV, htrAll, hdepAll, hweftAll,
    houtsV, hdoutsV, hwoutsV, hszAll⟩ := hBuildVerts vertsList
  let allWires : Fin (pairsList.length + vertsList.length) → Wire m gAll :=
    Fin.append (fun i => liftAll (outsP i)) outsV
  let lFinal : Line (unboundedArithSignature K) m gAll :=
    ⟨.mul (pairsList.length + vertsList.length), allWires⟩
  let c : Circuit (unboundedArithSignature K) m 1 :=
    ⟨pAll.gate lFinal, fun _ => Wire.gate (Fin.last gAll)⟩
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · have hListProd : ∀ {α : Type} (L : List α) (f : α → MvPolynomial (Fin m) K),
        (∏ i : Fin L.length, f (L.get i)) = (L.map f).prod := by
      intro α L f
      induction L with
      | nil => simp
      | cons a tl ih =>
        change (∏ i : Fin (tl.length + 1), f ((a :: tl).get i)) = (List.map f (a :: tl)).prod
        rw [Fin.prod_univ_succ, List.map_cons, List.prod_cons]
        exact congrArg (f a * ·) ih
    have hFinsetProd : ∀ {α : Type} (S : Finset α) (f : α → MvPolynomial (Fin m) K),
        (S.toList.map f).prod = ∏ x ∈ S, f x := by
      intro α S f
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    change (pAll.gate lFinal).trace (unboundedArithInterpWith C) X (Wire.gate (Fin.last gAll)) = _
    rw [Program.trace_gate_last]
    simp only [lFinal, unboundedArithInterpWith_mul, Fin.prod_univ_add, allWires, Fin.append_left,
      Fin.append_right]
    congr 1
    · let fP : Fin n × Fin n → MvPolynomial (Fin m) K := fun pr =>
        X (Fin.castAdd n (Fin.natAdd n (finProdFinEquiv pr))) *
            X (Fin.natAdd (n + n * n) pr.1) * X (Fin.natAdd (n + n * n) pr.2) +
          1 - X (Fin.natAdd (n + n * n) pr.1) * X (Fin.natAdd (n + n * n) pr.2)
      calc (∏ i : Fin pairsList.length,
              pAll.trace (unboundedArithInterpWith C) X (liftAll (outsP i)))
          = ∏ i : Fin pairsList.length, fP (pairsList.get i) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [htrAll]
            exact houtsP i
        _ = (pairsList.map fP).prod := hListProd pairsList fP
        _ = ∏ p ∈ upperPairs n, fP p := hFinsetProd (upperPairs n) fP
    · let fV : Fin n → MvPolynomial (Fin m) K := fun v =>
        X (Fin.castAdd n (Fin.castAdd (n * n) v)) * X (Fin.natAdd (n + n * n) v) +
          1 - X (Fin.natAdd (n + n * n) v)
      calc (∏ i : Fin vertsList.length, pAll.trace (unboundedArithInterpWith C) X (outsV i))
          = ∏ i : Fin vertsList.length, fV (vertsList.get i) :=
            Finset.prod_congr rfl fun i _ => houtsV i
        _ = (vertsList.map fV).prod := hListProd vertsList fV
        _ = ∏ i : Fin n, fV i := by
            rw [← Fin.prod_ofFn]
            simp [vertsList, List.ofFn_eq_map]
  · rw [unboundedSize_eq_sum]
    change (∑ idx : Fin (gAll + 1), (((pAll.gate lFinal).lines idx).op.arity + 1)) ≤ _
    rw [Fin.sum_univ_castSucc]
    simp only [Program.lines_gate_castSucc, Program.lines_gate_last, Line.mapWires_op, lFinal]
    change (∑ idx : Fin gAll, ((pAll.lines idx).op.arity + 1)) +
        (pairsList.length + vertsList.length + 1) ≤ _
    have hPcard : pairsList.length ≤ n * n := by
      simp only [pairsList, Finset.length_toList]
      exact (Finset.card_le_univ _).trans (by simp)
    have hVcard : vertsList.length = n := List.length_finRange
    omega
  · rw [Circuit.depth_le_iff]
    intro _
    change (pAll.gate lFinal).wireDepths (Wire.gate (Fin.last gAll)) ≤ 6
    refine wireDepths_gate_last_le _ _ (by omega) fun a => ?_
    simp only [lFinal]
    induction a using Fin.addCases with
    | left i =>
      simp only [allWires, Fin.append_left, hdepAll]
      have := hdoutsP i
      omega
    | right j =>
      simp only [allWires, Fin.append_right]
      have := hdoutsV j
      omega
  · rw [Circuit.weft_le_iff]
    intro _
    change (pAll.gate lFinal).wireDepthsWith (largeGateCost _) (Wire.gate (Fin.last gAll)) ≤ 1
    rw [wireDepthsWith_gate_last]
    have hcost : largeGateCost (unboundedArithSignature K) lFinal.op ≤ 1 := by
      unfold largeGateCost
      split_ifs <;> omega
    refine line_depthWith_le_of _ _ _ hcost fun a => ?_
    simp only [lFinal]
    induction a using Fin.addCases with
    | left i =>
      simp only [allWires, Fin.append_left, hweftAll, hwoutsP i]
      omega
    | right j =>
      simp only [allWires, Fin.append_right, hwoutsV j]
      omega

/-- **Section 4**: The parameterized clique family `Clique` belongs to `VW[1]` (and `VW_deg[1]`). -/
theorem cliqueFamily_mem_VW_one : cliqueFamily K ∈ VW K 1 := by
  classical
  have hDeg := cliqueFamily_isDegreeParameterized (K := K)
  choose c hcPoly hcSize hcDepth hcWeft using exists_weft1_clique_circuit (K := K)
  have hp : PolynomiallyBounded (fun n => n + n * n) :=
    PolynomiallyBounded.id.add (PolynomiallyBounded.id.mul PolynomiallyBounded.id)
  have hq : PolynomiallyBounded (fun n => n) := PolynomiallyBounded.id
  have hcSz : PolynomiallyBounded (fun n => unboundedSize (c n)) := by
    have hpoly : PolynomiallyBounded (fun n => 20 * (n * n + n) + 10) := by fun_prop
    exact hpoly.mono_of_le hcSize
  have hcDeg : PolynomiallyBounded (fun n => (unboundedPolynomial (c n) 0).totalDegree) := by
    have hpoly : PolynomiallyBounded (fun n => 3 * (n * n) + 2 * n) := by fun_prop
    refine hpoly.mono_of_le fun n => ?_
    dsimp only
    rw [hcPoly n]
    refine (totalDegree_mul _ _).trans ?_
    have h1 : (∏ p ∈ upperPairs n,
        (X (Fin.castAdd n (Fin.natAdd n (finProdFinEquiv p))) *
            X (Fin.natAdd (n + n * n) p.1) * X (Fin.natAdd (n + n * n) p.2) +
          1 - X (Fin.natAdd (n + n * n) p.1) * X (Fin.natAdd (n + n * n) p.2) :
            MvPolynomial (Fin ((n + n * n) + n)) K)).totalDegree ≤ 3 * (n * n) := by
      refine (totalDegree_finsetProd _ _).trans ?_
      calc ∑ p ∈ upperPairs n, _
          ≤ ∑ _p ∈ upperPairs n, 3 := Finset.sum_le_sum fun p _ => by
            rw [sub_eq_add_neg]
            refine (totalDegree_add _ _).trans (max_le ?_ ?_)
            · refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
              refine (totalDegree_mul _ _).trans ?_
              have hle1 := totalDegree_mul
                (X (Fin.castAdd n (Fin.natAdd n (finProdFinEquiv p))) :
                  MvPolynomial (Fin ((n + n * n) + n)) K)
                (X (Fin.natAdd (n + n * n) p.1))
              have hx1 := totalDegree_X_le (R := K)
                (Fin.castAdd n (Fin.natAdd n (finProdFinEquiv p)))
              have hx2 := totalDegree_X_le (R := K) (Fin.natAdd (n + n * n) p.1)
              have hx3 := totalDegree_X_le (R := K) (Fin.natAdd (n + n * n) p.2)
              omega
            · rw [show (-(X (Fin.natAdd (n + n * n) p.1) * X (Fin.natAdd (n + n * n) p.2) :
                  MvPolynomial (Fin ((n + n * n) + n)) K)) =
                  C (-1 : K) * (X (Fin.natAdd (n + n * n) p.1) * X (Fin.natAdd (n + n * n) p.2))
                  by simp]
              refine (totalDegree_mul _ _).trans ?_
              rw [totalDegree_C]
              have hmul := totalDegree_mul
                (X (Fin.natAdd (n + n * n) p.1) : MvPolynomial (Fin ((n + n * n) + n)) K)
                (X (Fin.natAdd (n + n * n) p.2))
              have hx1 := totalDegree_X_le (R := K) (Fin.natAdd (n + n * n) p.1)
              have hx2 := totalDegree_X_le (R := K) (Fin.natAdd (n + n * n) p.2)
              omega
        _ = (upperPairs n).card * 3 := by simp
        _ ≤ (n * n) * 3 := Nat.mul_le_mul_right 3 ((Finset.card_le_univ _).trans (by simp))
        _ = 3 * (n * n) := mul_comm _ _
    have h2 : (∏ i : Fin n,
        (X (Fin.castAdd n (Fin.castAdd (n * n) i)) * X (Fin.natAdd (n + n * n) i) +
          1 - X (Fin.natAdd (n + n * n) i) :
            MvPolynomial (Fin ((n + n * n) + n)) K)).totalDegree ≤ 2 * n := by
      refine (totalDegree_finsetProd _ _).trans ?_
      calc ∑ i : Fin n, _
          ≤ ∑ _i : Fin n, 2 := Finset.sum_le_sum fun i _ => by
            rw [sub_eq_add_neg]
            refine (totalDegree_add _ _).trans (max_le ?_ ?_)
            · refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
              refine (totalDegree_mul _ _).trans ?_
              have hx1 := totalDegree_X_le (R := K) (Fin.castAdd n (Fin.castAdd (n * n) i))
              have hx2 := totalDegree_X_le (R := K) (Fin.natAdd (n + n * n) i)
              omega
            · rw [show (-X (Fin.natAdd (n + n * n) i) :
                  MvPolynomial (Fin ((n + n * n) + n)) K) =
                  C (-1 : K) * X (Fin.natAdd (n + n * n) i) by simp]
              refine (totalDegree_mul _ _).trans ?_
              rw [totalDegree_C]
              have hx := totalDegree_X_le (R := K) (Fin.natAdd (n + n * n) i)
              omega
        _ = n * 2 := by simp
        _ = 2 * n := mul_comm _ _
    omega
  have heq : cliqueFamily K =
      weightKSumFamily (fun n => n + n * n) (fun n => n)
        (fun n => unboundedPolynomial (c n) 0) := by
    change ParamPolynomialFamily.mk (fun n => n + n * n) (fun n k => cliquePoly K n k) =
      ParamPolynomialFamily.mk (fun n => n + n * n)
        (fun n k => weightKBooleanSum n k (unboundedPolynomial (c n) 0))
    congr 1
    funext n k
    rw [hcPoly n, cliquePoly, weightKBooleanSum_eq_sum]
    refine Finset.sum_bij (fun C _ i => decide (i ∈ C)) ?_ ?_ ?_ ?_
    · intro C hC
      rw [Finset.mem_powersetCard] at hC
      rw [mem_weightKVectors_iff]
      have hf : Finset.univ.filter (fun i : Fin n => decide (i ∈ C) = true) = C := by
        ext i; simp
      rw [hf, hC.2]
    · intro C₁ _ C₂ _ h
      ext i
      have hi := congrFun h i
      simpa using hi
    · intro e he
      rw [mem_weightKVectors_iff] at he
      refine ⟨Finset.univ.filter (fun i => e i = true), ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, he⟩
      · funext i; simp
    · intro C _
      rw [map_mul, map_prod, map_prod]
      congr 1
      · have hterm : ∀ pr ∈ upperPairs n,
            projection (K := K) (booleanAssignment (fun i => decide (i ∈ C)))
              (X (Fin.castAdd n (Fin.natAdd n (finProdFinEquiv pr))) *
                  X (Fin.natAdd (n + n * n) pr.1) * X (Fin.natAdd (n + n * n) pr.2) +
                1 - X (Fin.natAdd (n + n * n) pr.1) * X (Fin.natAdd (n + n * n) pr.2)) =
            if pr.1 ∈ C ∧ pr.2 ∈ C then edgeVar (K := K) n pr.1 pr.2 else 1 := by
          intro pr _
          rw [map_sub, map_add, map_mul, map_mul, map_mul, map_one,
            projection_X, projection_X, projection_X]
          simp only [booleanAssignment, Fin.append_left, Fin.append_right,
            Sum.elim_inl, Sum.elim_inr, edgeVar_eq]
          by_cases h1 : pr.1 ∈ C <;> by_cases h2 : pr.2 ∈ C <;> simp [h1, h2]
        rw [Finset.prod_congr rfl hterm, Finset.prod_ite, Finset.prod_const_one, mul_one]
      · have hterm : ∀ i : Fin n,
            projection (K := K) (booleanAssignment (fun j => decide (j ∈ C)))
              (X (Fin.castAdd n (Fin.castAdd (n * n) i)) * X (Fin.natAdd (n + n * n) i) +
                1 - X (Fin.natAdd (n + n * n) i)) =
            if i ∈ C then vertVar (K := K) n i else 1 := by
          intro i
          rw [map_sub, map_add, map_mul, map_one, projection_X, projection_X]
          simp only [booleanAssignment, Fin.append_left, Fin.append_right,
            Sum.elim_inl, Sum.elim_inr, vertVar_eq]
          by_cases hi : i ∈ C <;> simp [hi]
        rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_ite, Finset.prod_const_one,
          mul_one]
        refine Finset.prod_congr ?_ fun _ _ => rfl
        ext i; simp
  refine ⟨hDeg.isParamPFamily, fun n => n + n * n, fun n => n, 6, c, hp, hq, hcSz, hcDeg,
    hcDepth, hcWeft, ?_⟩
  rw [← heq]
  exact IsFptSubstitution.refl (cliqueFamily K)

/-- `Clique` belongs to `VW_deg[1]`. -/
theorem cliqueFamily_mem_VWDeg_one : cliqueFamily K ∈ VWDeg K 1 :=
  ⟨cliqueFamily_mem_VW_one, cliqueFamily_isDegreeParameterized⟩

end CliqueExample

/-! ### Example 4.6 & Theorem 5.5: Rectangular Permanent (`rper ∈ VFPT`) -/

section RectangularPermanent

/-- Example 4.6: rectangular permanent `rper_{n, k}(X)` on an `n × n` matrix of variables
(using the first `k` rows when `k ≤ n`, and `0` when `k > n`, matching the empty sum over
injections `Fin k ↪ Fin n`). -/
@[expose] noncomputable def rperPoly (K : Type u) [CommSemiring K] (n k : ℕ) :
    MvPolynomial (Fin (n * n)) K :=
  if hk : k ≤ n then
    ∑ f : Fin k ↪ Fin n,
      ∏ i : Fin k, X (finProdFinEquiv (⟨i.val, lt_of_lt_of_le i.isLt hk⟩, f i))
  else 0

/-- The rectangular permanent family `rper = (rper_{n, k})` (Example 4.6). -/
@[expose] noncomputable def rperFamily (K : Type u) [CommSemiring K] :
    ParamPolynomialFamily K where
  vars n := n * n
  poly n k := rperPoly K n k

variable {K : Type u} [CommSemiring K]

/-- Column-prefix subset DP polynomial: sum over injections `S ↪ Fin m` of `∏ i ∈ S, X_{i, f i}`. -/
private noncomputable def rperDP {n k : ℕ} (hk : k ≤ n) :
    ∀ (m : ℕ), m ≤ n → Finset (Fin k) → MvPolynomial (Fin (n * n)) K
  | 0, _, S => if S = ∅ then 1 else 0
  | m + 1, hm, S =>
      rperDP hk m (Nat.le_of_succ_le hm) S +
        ∑ i ∈ S,
          X (finProdFinEquiv (⟨i.val, lt_of_lt_of_le i.isLt hk⟩, ⟨m, hm⟩)) *
            rperDP hk m (Nat.le_of_succ_le hm) (S.erase i)

/-- Combinatorial identity: `rperDP hk m hm S` equals the sum over injections `f : S ↪ Fin m` of
`∏ i : S, X_{i, f i}`. -/
private theorem rperDP_eq_sum_embedding {n k : ℕ} (hk : k ≤ n) :
    ∀ (m : ℕ) (hm : m ≤ n) (S : Finset (Fin k)),
      rperDP (K := K) hk m hm S =
        ∑ f : S ↪ Fin m,
          ∏ i : S, X (finProdFinEquiv
            (⟨i.1.val, lt_of_lt_of_le i.1.isLt hk⟩,
              ⟨(f i).val, lt_of_lt_of_le (f i).isLt hm⟩)) := by
  classical
  intro m
  induction m with
  | zero =>
    intro hm S
    simp only [rperDP]
    by_cases hS : S = ∅
    · subst hS
      simp only [↓reduceIte]
      have : Unique ((∅ : Finset (Fin k)) ↪ Fin 0) :=
        ⟨⟨⟨fun x => (Finset.notMem_empty x.1 x.2).elim,
          fun x => (Finset.notMem_empty x.1 x.2).elim⟩⟩,
          fun f => by ext x; exact (Finset.notMem_empty x.1 x.2).elim⟩
      rw [Fintype.sum_unique]
      simp
    · simp only [hS, ↓reduceIte]
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have : IsEmpty (S ↪ Fin 0) := ⟨fun f => (f ⟨x, hx⟩).elim0⟩
      simp
  | succ m ih =>
    intro hm S
    rw [rperDP, ih (Nat.le_of_succ_le hm) S]
    let hitLast (f : S ↪ Fin (m + 1)) : Prop := ∃ i : S, f i = Fin.last m
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (S ↪ Fin (m + 1)))
      (fun f => ¬ hitLast f)]
    congr 1
    · refine Finset.sum_bij (fun (f : S ↪ Fin m) _ => f.trans Fin.castSuccEmb) ?_ ?_ ?_ ?_
      · intro f _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rintro ⟨i, hi⟩
        exact Fin.castSucc_ne_last (f i) hi
      · intro f₁ _ f₂ _ h
        ext i
        exact congrArg Fin.val
          (Fin.castSucc_injective m (congrArg (fun g : S ↪ Fin (m + 1) => g i) h))
      · intro g hg
        rw [Finset.mem_filter] at hg
        have hlt : ∀ i : S, (g i).val < m := fun i => by
          have hne : g i ≠ Fin.last m := fun h => hg.2 ⟨i, h⟩
          have := (g i).isLt
          have hval : (g i).val ≠ m := fun hv => hne (Fin.ext hv)
          omega
        let f : S ↪ Fin m :=
          ⟨fun i => ⟨(g i).val, hlt i⟩,
            fun i j h => g.injective (Fin.ext (congrArg (Fin.val (n := m)) h))⟩
        refine ⟨f, Finset.mem_univ _, ?_⟩
        ext i; rfl
      · intro f _
        rfl
    · rw [← Finset.sum_attach S]
      have hterm : ∀ i : S,
          X (finProdFinEquiv (⟨i.1.val, lt_of_lt_of_le i.1.isLt hk⟩, ⟨m, hm⟩)) *
            rperDP (K := K) hk m (Nat.le_of_succ_le hm) (S.erase i.1) =
          ∑ f ∈ (Finset.univ : Finset (S ↪ Fin (m + 1))).filter
              (fun f => f i = Fin.last m),
            ∏ j : S, X (finProdFinEquiv
              (⟨j.1.val, lt_of_lt_of_le j.1.isLt hk⟩,
                ⟨(f j).val, lt_of_lt_of_le (f j).isLt hm⟩)) := by
        intro i
        rw [ih (Nat.le_of_succ_le hm) (S.erase i.1), Finset.mul_sum]
        let extEmb (f : (S.erase i.1) ↪ Fin m) : S ↪ Fin (m + 1) :=
          ⟨fun j : S => if hji : j.1 = i.1 then Fin.last m
            else (f ⟨j.1, Finset.mem_erase.mpr ⟨hji, j.2⟩⟩).castSucc,
            fun j₁ j₂ h => by
              dsimp only at h
              split_ifs at h with h1 h2 h2
              · exact Subtype.ext (h1.trans h2.symm)
              · exact absurd h.symm (Fin.castSucc_ne_last _)
              · exact absurd h (Fin.castSucc_ne_last _)
              · have hfeq := f.injective (Fin.castSucc_injective m h)
                exact Subtype.ext (congrArg (Subtype.val (p := (· ∈ S.erase i.1))) hfeq)⟩
        refine Finset.sum_bij (fun f _ => extEmb f) ?_ ?_ ?_ ?_
        · intro f _
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          change (if hji : i.1 = i.1 then Fin.last m else _) = Fin.last m
          simp
        · intro f₁ _ f₂ _ h
          ext ⟨j, hj⟩
          have hjne : j ≠ i.1 := (Finset.mem_erase.mp hj).1
          have hjS : j ∈ S := (Finset.mem_erase.mp hj).2
          have hval : extEmb f₁ ⟨j, hjS⟩ = extEmb f₂ ⟨j, hjS⟩ :=
            congrArg (fun g : S ↪ Fin (m + 1) => g ⟨j, hjS⟩) h
          change (if hji : j = i.1 then Fin.last m else (f₁ ⟨j, _⟩).castSucc) =
            (if hji : j = i.1 then Fin.last m else (f₂ ⟨j, _⟩).castSucc) at hval
          simp only [hjne, ↓reduceDIte] at hval
          exact congrArg Fin.val (Fin.castSucc_injective m hval)
        · intro g hg
          rw [Finset.mem_filter] at hg
          have hlt : ∀ j : S.erase i.1,
              (g ⟨j.1, Finset.mem_of_mem_erase j.2⟩).val < m := fun j => by
            have hne : g ⟨j.1, Finset.mem_of_mem_erase j.2⟩ ≠ Fin.last m := fun h => by
              have heq := g.injective (h.trans hg.2.symm)
              exact (Finset.mem_erase.mp j.2).1 (congrArg Subtype.val heq)
            have := (g ⟨j.1, Finset.mem_of_mem_erase j.2⟩).isLt
            have hval : (g ⟨j.1, Finset.mem_of_mem_erase j.2⟩).val ≠ m :=
              fun hv => hne (Fin.ext hv)
            omega
          let f : S.erase i.1 ↪ Fin m :=
            ⟨fun j => ⟨(g ⟨j.1, Finset.mem_of_mem_erase j.2⟩).val, hlt j⟩,
              fun j₁ j₂ h => Subtype.ext (congrArg (Subtype.val (p := (· ∈ S)))
                (g.injective (Fin.ext (congrArg (Fin.val (n := m)) h))))⟩
          refine ⟨f, Finset.mem_univ _, ?_⟩
          ext ⟨j, hjS⟩
          apply congrArg Fin.val
          change (if hji : j = i.1 then Fin.last m else (f ⟨j, _⟩).castSucc) = g ⟨j, hjS⟩
          by_cases hji : j = i.1
          · subst hji
            have hsub : (⟨i.1, hjS⟩ : S) = i := Subtype.ext rfl
            rw [dite_eq_left_of_eq_true (eq_true rfl), hsub, hg.2]
          · rw [dite_eq_right_of_eq_false (eq_false hji)]
            rfl
        · intro f _
          rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
          rw [mul_comm (∏ x ∈ Finset.univ.erase i, _)]
          congr 1
          · simp [extEmb]
          · refine Finset.prod_bij
              (fun (j : S.erase i.1) _ => (⟨j.1, Finset.mem_of_mem_erase j.2⟩ : S))
              ?_ ?_ ?_ ?_
            · intro j _
              exact Finset.mem_erase.mpr
                ⟨fun h => (Finset.mem_erase.mp j.2).1 (congrArg Subtype.val h),
                  Finset.mem_univ _⟩
            · intro j₁ _ j₂ _ h
              exact Subtype.ext (congrArg (Subtype.val (p := (· ∈ S))) h)
            · intro j hj
              have hjne : j.1 ≠ i.1 := fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)
              exact ⟨⟨j.1, Finset.mem_erase.mpr ⟨hjne, j.2⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩
            · intro j _
              have hjne : j.1 ≠ i.1 := (Finset.mem_erase.mp j.2).1
              have hval : extEmb f ⟨j.1, Finset.mem_of_mem_erase j.2⟩ = (f j).castSucc := by
                change (if hji : j.1 = i.1 then Fin.last m else (f _).castSucc) = (f j).castSucc
                rw [dite_eq_right_of_eq_false (eq_false hjne)]
              rw [hval]
              rfl
      rw [Finset.sum_congr rfl (fun i _ => hterm i)]
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext f
        simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_filter,
          Finset.mem_univ, not_not, hitLast]
      · intro i₁ _ i₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro f hf1 hf2
        have h1 := (Finset.mem_filter.mp hf1).2
        have h2 := (Finset.mem_filter.mp hf2).2
        exact hne (f.injective (h1.trans h2.symm))

/-- **Theorem 5.5**: The rectangular permanent family `rper` belongs to `VFPT`. -/
theorem rperFamily_mem_VFPT : rperFamily K ∈ VFPT K := by
  classical
  rw [mem_VFPT_iff_computedWithin]
  have hParam : (rperFamily K).IsParamPFamily := by
    refine ⟨PolynomiallyBounded.id.mul PolynomiallyBounded.id, id, PolynomiallyBounded.id,
      fun n k => ?_⟩
    change (rperPoly K n k).totalDegree ≤ n + k
    unfold rperPoly
    split_ifs with hk
    · refine (totalDegree_finsetSum_le (d := k) fun f _ =>
        (totalDegree_finsetProd _ _).trans ?_).trans (by omega)
      calc ∑ i : Fin k, (X (finProdFinEquiv _) : MvPolynomial (Fin (n * n)) K).totalDegree
          ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun _ _ => totalDegree_X_le _
        _ = k := by simp
    · simp
  refine ⟨hParam, fun n k => n * n + n * (2 ^ k * (2 * k + 1)) + 3, ?_, fun n k => ?_⟩
  · refine ⟨fun k => 2 ^ k * (2 * k + 1) + 4, fun n => n * n + n + 1,
      ((PolynomiallyBounded.id.mul PolynomiallyBounded.id).add PolynomiallyBounded.id).add
        (PolynomiallyBounded.const 1),
      fun n k => ?_⟩
    dsimp only
    set A := 2 ^ k * (2 * k + 1)
    nlinarith
  · change ComputedWithin (rperPoly K n k) (n * n + n * (2 ^ k * (2 * k + 1)) + 3)
    unfold rperPoly
    split_ifs with hk
    · have heq : (∑ f : Fin k ↪ Fin n,
          ∏ i : Fin k, X (finProdFinEquiv (⟨i.val, lt_of_lt_of_le i.isLt hk⟩, f i))) =
          rperDP (K := K) hk n le_rfl Finset.univ := by
        rw [rperDP_eq_sum_embedding hk n le_rfl Finset.univ]
        refine Finset.sum_bij
          (fun (f : Fin k ↪ Fin n) _ =>
            ⟨fun i : (Finset.univ : Finset (Fin k)) => f i.1,
              fun i j h => Subtype.ext (f.injective h)⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun f₁ _ f₂ _ h => by
            ext i
            exact congrArg Fin.val (congrArg (fun g : (Finset.univ : Finset (Fin k)) ↪ Fin n =>
              g ⟨i, Finset.mem_univ i⟩) h))
          (fun g _ => ⟨⟨fun i => g ⟨i, Finset.mem_univ i⟩,
              fun i j h => congrArg Subtype.val (g.injective h)⟩,
            Finset.mem_univ _, by ext ⟨i, _⟩; rfl⟩)
          (fun f _ => by
            rw [← Finset.prod_attach (Finset.univ : Finset (Fin k))]
            rfl)
      rw [heq]
      let interp := arithInterpretationWith K (C : K → MvPolynomial (Fin (n * n)) K)
      have hconst : Synthesis interp (inputs (n * n))
          ({fun _ => (0 : MvPolynomial (Fin (n * n)) K)} ∪
            {fun _ => (1 : MvPolynomial (Fin (n * n)) K)}) 2 := by
        have h0 : Synthesis interp (inputs (n * n))
            {fun _ => (0 : MvPolynomial (Fin (n * n)) K)} 1 := by
          simpa only [map_zero] using Synthesis.arith_const
            (R := MvPolynomial (Fin (n * n)) K) (constant := C) (0 : K)
        have h1 : Synthesis interp (inputs (n * n))
            {fun _ => (1 : MvPolynomial (Fin (n * n)) K)} 1 := by
          simpa only [map_one] using Synthesis.arith_const
            (R := MvPolynomial (Fin (n * n)) K) (constant := C) (1 : K)
        exact h0.union h1
      have htable : ∀ (m : ℕ) (hm : m ≤ n),
          Synthesis interp
            (inputs (n * n) ∪ ({fun _ => (0 : MvPolynomial (Fin (n * n)) K)} ∪
              {fun _ => (1 : MvPolynomial (Fin (n * n)) K)}))
            (Set.range fun S : Finset (Fin k) =>
              (fun x : Fin (n * n) → MvPolynomial (Fin (n * n)) K =>
                aeval x (rperDP (K := K) hk m hm S)))
            (m * (2 ^ k * (2 * k + 1))) := by
        intro m
        induction m with
        | zero =>
          intro hm
          simp only [zero_mul]
          refine Synthesis.of_subset ?_
          rintro _ ⟨S, rfl⟩
          by_cases hS : S = ∅
          · subst hS; simp [rperDP]
          · simp [rperDP, hS]
        | succ m ih =>
          intro hm
          have hprev := ih (Nat.le_of_succ_le hm)
          let baseSet : Set ((Fin (n * n) → MvPolynomial (Fin (n * n)) K) →
              MvPolynomial (Fin (n * n)) K) :=
            inputs (n * n) ∪ ({fun _ => 0} ∪ {fun _ => 1}) ∪
              Set.range fun S : Finset (Fin k) =>
                fun x => aeval x (rperDP (K := K) hk m (Nat.le_of_succ_le hm) S)
          have hstep : Synthesis interp baseSet
              (Set.range fun S : Finset (Fin k) =>
                fun x => aeval x (rperDP (K := K) hk (m + 1) hm S))
              (2 ^ k * (2 * k + 1)) := by
            have hfam : Synthesis interp baseSet
                (Set.range fun S : Finset (Fin k) =>
                  fun x => aeval x (rperDP (K := K) hk (m + 1) hm S))
                (∑ _S : Finset (Fin k), (2 * k + 1)) := by
              refine Synthesis.family _ (fun _ => 2 * k + 1) fun S => ?_
              have hsumSyn : ∀ (T : Finset (Fin k)),
                  Synthesis interp baseSet
                    {fun x => aeval x (rperDP (K := K) hk m (Nat.le_of_succ_le hm) S) +
                      ∑ i ∈ T,
                        x (finProdFinEquiv (⟨i.val, lt_of_lt_of_le i.isLt hk⟩, ⟨m, hm⟩)) *
                          aeval x (rperDP (K := K) hk m (Nat.le_of_succ_le hm) (S.erase i))}
                    (2 * T.card) := by
                intro T
                induction T using Finset.induction_on with
                | empty =>
                  simp only [Finset.sum_empty, add_zero, Finset.card_empty, mul_zero]
                  exact Synthesis.of_mem (Set.mem_union_right _ ⟨S, rfl⟩)
                | @insert i T hi ihT =>
                  have hXmem : (fun x : Fin (n * n) → MvPolynomial (Fin (n * n)) K =>
                      x (finProdFinEquiv (⟨i.val, lt_of_lt_of_le i.isLt hk⟩, ⟨m, hm⟩))) ∈
                      baseSet :=
                    Set.mem_union_left _ (Set.mem_union_left _ ⟨_, rfl⟩)
                  have hDPmem : (fun x : Fin (n * n) → MvPolynomial (Fin (n * n)) K =>
                      aeval x (rperDP (K := K) hk m (Nat.le_of_succ_le hm) (S.erase i))) ∈
                      baseSet :=
                    Set.mem_union_right _ ⟨S.erase i, rfl⟩
                  have hprod : Synthesis interp baseSet
                      {fun x => x (finProdFinEquiv (⟨i.val, lt_of_lt_of_le i.isLt hk⟩, ⟨m, hm⟩)) *
                        aeval x (rperDP (K := K) hk m (Nat.le_of_succ_le hm) (S.erase i))} 1 :=
                    Synthesis.arith_mul hXmem hDPmem
                  have hcomb := ihT.combine hprod
                    (Synthesis.arith_add (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
                  refine hcomb.mono Set.Subset.rfl ?_ ?_
                  · rintro _ rfl
                    funext x
                    rw [Finset.sum_insert hi]
                    ring
                  · rw [Finset.card_insert_of_notMem hi]; omega
              refine (hsumSyn S).mono Set.Subset.rfl ?_ ?_
              · rintro _ rfl
                funext x
                simp [rperDP, map_add, map_sum, map_mul, aeval_X]
              · have hSle : S.card ≤ k := by simpa using S.card_le_univ
                omega
            refine hfam.mono Set.Subset.rfl Set.Subset.rfl ?_
            simp [Fintype.card_finset, Fintype.card_fin]
          refine (hprev.trans hstep).mono Set.Subset.rfl Set.Subset.rfl ?_
          exact le_of_eq (by ring)
      have hfull := hconst.trans (htable n le_rfl)
      have hsingle : Synthesis interp (inputs (n * n))
          {fun x : Fin (n * n) → MvPolynomial (Fin (n * n)) K =>
            aeval x (rperDP (K := K) hk n le_rfl Finset.univ)}
          (n * (2 ^ k * (2 * k + 1)) + 2) :=
        hfull.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ⟨Finset.univ, rfl⟩) (by omega)
      obtain ⟨c, hc, hcs⟩ := hsingle.exists_circuit_polynomial
      refine ⟨n * n, id, c, by omega, ?_⟩
      rw [rename_id, AlgHom.id_apply, hc, aeval_X_left_apply]
    · rw [← map_zero (C : K →+* MvPolynomial (Fin (n * n)) K)]
      exact (computedWithin_C 0).mono (by omega)

end RectangularPermanent

end Papers.lipics_ipec_2019_3

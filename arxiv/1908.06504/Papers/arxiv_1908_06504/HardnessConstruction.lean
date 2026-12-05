module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswin Aichholzer, Matias Korman, Yoshio
   Okamoto, Irene Parada, Daniel Perz, André van Renssen, Birgit Vogtenhuber, "Graphs with large
   total angular resolution", arXiv:1908.06504, https://arxiv.org/abs/1908.06504. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.EUThreeSAT
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import Papers.arxiv_1908_06504.Defs

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-!
# Polynomial-Time Reduction from `EUThreeSAT` to `TAR(G) ≥ 60°`

Constructs the computable reduction `euThreeSATToTARGraph : CNF ℕ → Cslib.Complexity.Graph`
from Section 3 and Appendix E (`thm:hard`) of `arXiv:1908.06504` and proves that it runs in
polynomial time (`ComputableInPolyTime euThreeSATToTARGraph encCNF encGraph`).

## Main definitions

- `HasTARGeSixty`: the decision language `{ G : Cslib.Complexity.Graph | HasTARGe G.induced (π/3) }`
  of finite graphs admitting a straight-line drawing with total angular resolution at least `60°`.
- `euThreeSATToTARGraph`: computable reduction mapping valid nonempty `EUThreeSAT` formulas to the
  3-sided equilateral-triangle frame, variable/connector gadgets, and 3-edge clause-literal paths
  (and mapping malformed formulas to `K_{1,7}` and empty formulas to `K_1`).

## Main results

- `computableInPolyTime_euThreeSATToTARGraph`: `euThreeSATToTARGraph` is computable in polynomial
  time with respect to `encCNF` and `encGraph`.
- Vertex-membership and adjacency characterization lemmas for `tarGraphCore`.
-/

public section

namespace Papers.arxiv_1908_06504

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

section HardnessDecisionProblem

/-- The decision problem of Theorem 2 (`thm:hard` of `arXiv:1908.06504`): finite graphs `G`
admitting a straight-line drawing with total angular resolution at least `60° = π / 3`. -/
@[expose] def HasTARGeSixty : Set Cslib.Complexity.Graph :=
  { G | HasTARGe G.induced (Real.pi / 3) }

/-- The star graph `K_{1,7}` (a fixed NO-instance for `HasTARGeSixty`, since every `TAR ≥ 60°`
graph has maximum degree at most `6`). -/
@[expose] def starSevenGraph : Cslib.Complexity.Graph :=
  ⟨[0, 1, 2, 3, 4, 5, 6, 7], [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7)]⟩

/-- The single-vertex graph `K_1` (a fixed YES-instance for `HasTARGeSixty`). -/
@[expose] def singleVertexGraph : Cslib.Complexity.Graph :=
  ⟨[0], []⟩

/-! ### Vertex encoding for the 3-sided frame, gadgets, and clause-literal paths -/

/-- Lower row vertex `r` (`0 ≤ r ≤ K`) of the bottom triangle strip. -/
@[expose] def botLo (r : ℕ) : ℕ := Nat.pair 0 r

/-- Upper row vertex `r` (`0 ≤ r ≤ K`) of the bottom triangle strip. -/
@[expose] def botHi (r : ℕ) : ℕ := Nat.pair 1 r

/-- Left vertex of horizontal rung `j` (`0 ≤ j ≤ m`) along the stacked clause column. -/
@[expose] def clRungL (K m j : ℕ) : ℕ :=
  if j = 0 then botHi (K - 1)
  else if j = m then Nat.pair 4 (K - 1)
  else Nat.pair 2 (Nat.pair j 0)

/-- Right vertex of horizontal rung `j` (`0 ≤ j ≤ m`) along the stacked clause column. -/
@[expose] def clRungR (K m j : ℕ) : ℕ :=
  if j = 0 then botHi K
  else if j = m then Nat.pair 4 K
  else Nat.pair 2 (Nat.pair j 1)

/-- Center vertex of the `j`-th clause 4-triangle fan (`0 ≤ j < m`). -/
@[expose] def clCenter (j : ℕ) : ℕ := Nat.pair 3 (Nat.pair j 0)

/-- Clause vertex `C_j` of degree `3` inside the `j`-th clause gadget (`0 ≤ j < m`). -/
@[expose] def clVert (j : ℕ) : ℕ := Nat.pair 3 (Nat.pair j 1)

/-- Lower row vertex `r` (`0 ≤ r ≤ K`) of the top triangle strip. -/
@[expose] def topLo (r : ℕ) : ℕ := Nat.pair 4 r

/-- Upper row vertex `r` (`0 ≤ r ≤ K`) of the top triangle strip. -/
@[expose] def topHi (r : ℕ) : ℕ := Nat.pair 5 r

/-- Left vertex of horizontal rung `h` (`0 ≤ h ≤ m + 2`) in the `i`-th variable gadget. -/
@[expose] def varL (i h : ℕ) : ℕ := Nat.pair 6 (Nat.pair i (Nat.pair h 0))

/-- Right vertex of horizontal rung `h` (`0 ≤ h ≤ m + 2`) in the `i`-th variable gadget. -/
@[expose] def varR (i h : ℕ) : ℕ := Nat.pair 6 (Nat.pair i (Nat.pair h 1))

/-- Center vertex of hexagon `h` (`0 ≤ h < m + 2`) in the `i`-th variable gadget. -/
@[expose] def varMid (i h : ℕ) : ℕ := Nat.pair 6 (Nat.pair i (Nat.pair h 2))

/-- Positive-side literal vertex of hexagon `h` in the `i`-th variable gadget. -/
@[expose] def varPos (i h : ℕ) : ℕ := Nat.pair 6 (Nat.pair i (Nat.pair h 3))

/-- Negative-side literal vertex of hexagon `h` in the `i`-th variable gadget. -/
@[expose] def varNeg (i h : ℕ) : ℕ := Nat.pair 6 (Nat.pair i (Nat.pair h 4))

/-- Top apex `A_{i,2} = A_{i,3}` of the `i`-th variable gadget, meeting its connector gadget. -/
@[expose] def varApex (i : ℕ) : ℕ := Nat.pair 6 (Nat.pair i (Nat.pair 0 5))

/-- Left middle vertex of the `i`-th 2-triangle connector gadget. -/
@[expose] def connL (i : ℕ) : ℕ := Nat.pair 7 (Nat.pair i 0)

/-- Right middle vertex of the `i`-th 2-triangle connector gadget. -/
@[expose] def connR (i : ℕ) : ℕ := Nat.pair 7 (Nat.pair i 1)

/-- First intermediate vertex `M_1` on the 3-edge path for literal `k` of clause `j`. -/
@[expose] def pathM1 (j k : ℕ) : ℕ := Nat.pair 8 (Nat.pair j (Nat.pair k 0))

/-- Second intermediate vertex `M_2` on the 3-edge path for literal `k` of clause `j`. -/
@[expose] def pathM2 (j k : ℕ) : ℕ := Nat.pair 8 (Nat.pair j (Nat.pair k 1))

/-- Literal vertex of variable `i` dedicated to clause `j` (using hexagon `j + 1` of `m + 2`). -/
@[expose] def litVert (i j : ℕ) (pol : Bool) : ℕ :=
  if pol then varPos i (j + 1) else varNeg i (j + 1)

/-! ### Frame, variable/connector, and clause-literal path lists -/

/-- Horizontal span parameter `K = n + m + 2` for the 3-sided frame. -/
@[expose] def frameSpan (n m : ℕ) : ℕ := n + m + 2

/-- Vertices of the 3-sided equilateral-triangle frame for `n` variables and `m` clauses. -/
@[expose] def tarFrameVerts (n m : ℕ) : List ℕ :=
  (List.range (frameSpan n m + 1)).flatMap (fun r ↦ [botLo r, botHi r, topLo r, topHi r]) ++
  (List.range m).flatMap (fun j ↦ [clCenter j, clVert j]) ++
  (List.range m).flatMap (fun j ↦ [clRungL (frameSpan n m) m j, clRungR (frameSpan n m) m j])

/-- Edges of the 3-sided equilateral-triangle frame for `n` variables and `m` clauses. -/
@[expose] def tarFrameEdges (n m : ℕ) : List (ℕ × ℕ) :=
  (List.range (frameSpan n m)).flatMap (fun r ↦
    [(botLo r, botLo (r + 1)), (botHi r, botHi (r + 1)),
     (botLo r, botHi r), (botHi r, botLo (r + 1)),
     (topLo r, topLo (r + 1)), (topHi r, topHi (r + 1)),
     (topLo r, topHi (r + 1)), (topHi (r + 1), topLo (r + 1)),
     (topHi r, topLo r)]) ++
  [(botLo (frameSpan n m), botHi (frameSpan n m))] ++
  (List.range m).flatMap (fun j ↦
    [(clCenter j, clRungL (frameSpan n m) m j), (clCenter j, clRungR (frameSpan n m) m j),
     (clCenter j, clVert j), (clCenter j, clRungR (frameSpan n m) m (j + 1)),
     (clCenter j, clRungL (frameSpan n m) m (j + 1)),
     (clRungL (frameSpan n m) m j, clRungR (frameSpan n m) m j),
     (clRungR (frameSpan n m) m j, clVert j),
     (clVert j, clRungR (frameSpan n m) m (j + 1)),
     (clRungR (frameSpan n m) m (j + 1), clRungL (frameSpan n m) m (j + 1))])

/-- Vertices of the `n` variable gadgets (`m + 2` hexagons each) and `n` connector gadgets. -/
@[expose] def tarVarVerts (n m : ℕ) : List ℕ :=
  let H := m + 2
  (List.range n).flatMap fun i ↦
    [varApex i, connL i, connR i] ++
    (List.range (H + 1)).flatMap (fun h ↦ [varL i h, varR i h]) ++
    (List.range H).flatMap (fun h ↦ [varMid i h, varPos i h, varNeg i h])

/-- Edges of the `n` variable gadgets and `n` connector gadgets anchored at `botHi (i + 1)` and
`topLo (i + 1)`. -/
@[expose] def tarVarEdges (n m : ℕ) : List (ℕ × ℕ) :=
  let H := m + 2
  (List.range n).flatMap fun i ↦
    [(botHi (i + 1), varL i 0), (botHi (i + 1), varR i 0), (varL i 0, varR i 0),
     (varApex i, varL i H), (varApex i, varR i H),
     (topLo (i + 1), connL i), (topLo (i + 1), connR i), (connL i, connR i),
     (varApex i, connL i), (varApex i, connR i)] ++
    (List.range H).flatMap fun h ↦
      [(varMid i h, varL i h), (varMid i h, varR i h),
       (varMid i h, varPos i h), (varMid i h, varR i (h + 1)),
       (varMid i h, varL i (h + 1)), (varMid i h, varNeg i h),
       (varL i h, varR i h), (varR i h, varPos i h),
       (varPos i h, varR i (h + 1)), (varR i (h + 1), varL i (h + 1)),
       (varL i (h + 1), varNeg i h), (varNeg i h, varL i h)]

/-- Flat list of `((j, k), (i, pol))` clause-literal links for clause `j`, position `k`, variable
occurrence index `i = φ.vars.idxOf x`, and polarity `pol`. -/
@[expose] def clauseLitLinks (φ : CNF ℕ) : List ((ℕ × ℕ) × (ℕ × Bool)) :=
  φ.zipIdx.flatMap fun p ↦ p.1.zipIdx.map fun q ↦ ((p.2, q.2), (φ.vars.idxOf q.1.1, q.1.2))

/-- Intermediate vertices of all clause-literal 3-edge paths. -/
@[expose] def tarPathVerts (links : List ((ℕ × ℕ) × (ℕ × Bool))) : List ℕ :=
  links.flatMap fun d ↦ [pathM1 d.1.1 d.1.2, pathM2 d.1.1 d.1.2]

/-- Edges of all clause-literal 3-edge paths `C_j — M_1 — M_2 — litVert i j pol`. -/
@[expose] def tarPathEdges (links : List ((ℕ × ℕ) × (ℕ × Bool))) : List (ℕ × ℕ) :=
  links.flatMap fun d ↦
    [(clVert d.1.1, pathM1 d.1.1 d.1.2),
     (pathM1 d.1.1 d.1.2, pathM2 d.1.1 d.1.2),
     (pathM2 d.1.1 d.1.2, litVert d.2.1 d.1.1 d.2.2)]

/-- Core reduced graph for a valid nonempty `EUThreeSAT` formula `φ`. -/
@[expose] def tarGraphCore (φ : CNF ℕ) : Cslib.Complexity.Graph :=
  ⟨tarFrameVerts φ.vars.length φ.length ++ tarVarVerts φ.vars.length φ.length ++
      tarPathVerts (clauseLitLinks φ),
   tarFrameEdges φ.vars.length φ.length ++ tarVarEdges φ.vars.length φ.length ++
      tarPathEdges (clauseLitLinks φ)⟩

/-- Computable polynomial-time reduction from `EUThreeSAT` to `HasTARGeSixty` (`thm:hard` of
`arXiv:1908.06504`). Invalid formulas map to `K_{1,7}` (NO); empty formulas map to `K_1` (YES);
valid nonempty formulas map to `tarGraphCore φ`. -/
@[expose] def euThreeSATToTARGraph (φ : CNF ℕ) : Cslib.Complexity.Graph :=
  if EUThreeSAT.syntaxCheck φ then
    if decide (φ.length = 0) then singleVertexGraph else tarGraphCore φ
  else starSevenGraph

/-! ### Decoding and structural API for vertex labels and `tarGraphCore` -/

/-- Decoding projection of `botLo`. -/
@[simp] theorem unpair_botLo (r : ℕ) : (botLo r).unpair = (0, r) := Nat.unpair_pair _ _

/-- Decoding projection of `botHi`. -/
@[simp] theorem unpair_botHi (r : ℕ) : (botHi r).unpair = (1, r) := Nat.unpair_pair _ _

/-- Decoding projection of `clCenter`. -/
@[simp] theorem unpair_clCenter (j : ℕ) : (clCenter j).unpair = (3, Nat.pair j 0) :=
  Nat.unpair_pair _ _

/-- Decoding projection of `clVert`. -/
@[simp] theorem unpair_clVert (j : ℕ) : (clVert j).unpair = (3, Nat.pair j 1) :=
  Nat.unpair_pair _ _

/-- Decoding projection of `topLo`. -/
@[simp] theorem unpair_topLo (r : ℕ) : (topLo r).unpair = (4, r) := Nat.unpair_pair _ _

/-- Decoding projection of `topHi`. -/
@[simp] theorem unpair_topHi (r : ℕ) : (topHi r).unpair = (5, r) := Nat.unpair_pair _ _

/-- Decoding projection of `varL`. -/
@[simp] theorem unpair_varL (i h : ℕ) : (varL i h).unpair = (6, Nat.pair i (Nat.pair h 0)) :=
  Nat.unpair_pair _ _

/-- Decoding projection of `varR`. -/
@[simp] theorem unpair_varR (i h : ℕ) : (varR i h).unpair = (6, Nat.pair i (Nat.pair h 1)) :=
  Nat.unpair_pair _ _

/-- Decoding projection of `varMid`. -/
@[simp] theorem unpair_varMid (i h : ℕ) : (varMid i h).unpair = (6, Nat.pair i (Nat.pair h 2)) :=
  Nat.unpair_pair _ _

/-- Decoding projection of `varPos`. -/
@[simp] theorem unpair_varPos (i h : ℕ) : (varPos i h).unpair = (6, Nat.pair i (Nat.pair h 3)) :=
  Nat.unpair_pair _ _

/-- Decoding projection of `varNeg`. -/
@[simp] theorem unpair_varNeg (i h : ℕ) : (varNeg i h).unpair = (6, Nat.pair i (Nat.pair h 4)) :=
  Nat.unpair_pair _ _

/-- Decoding projection of `varApex`. -/
@[simp] theorem unpair_varApex (i : ℕ) : (varApex i).unpair = (6, Nat.pair i (Nat.pair 0 5)) :=
  Nat.unpair_pair _ _

/-- Decoding projection of `connL`. -/
@[simp] theorem unpair_connL (i : ℕ) : (connL i).unpair = (7, Nat.pair i 0) :=
  Nat.unpair_pair _ _

/-- Decoding projection of `connR`. -/
@[simp] theorem unpair_connR (i : ℕ) : (connR i).unpair = (7, Nat.pair i 1) :=
  Nat.unpair_pair _ _

/-- Decoding projection of `pathM1`. -/
@[simp] theorem unpair_pathM1 (j k : ℕ) : (pathM1 j k).unpair = (8, Nat.pair j (Nat.pair k 0)) :=
  Nat.unpair_pair _ _

/-- Decoding projection of `pathM2`. -/
@[simp] theorem unpair_pathM2 (j k : ℕ) : (pathM2 j k).unpair = (8, Nat.pair j (Nat.pair k 1)) :=
  Nat.unpair_pair _ _

/-- Two encoded vertex labels with distinct `Nat.unpair` images are distinct. -/
theorem ne_of_unpair_ne {a b : ℕ} (h : a.unpair ≠ b.unpair) : a ≠ b :=
  fun hab ↦ h (congrArg Nat.unpair hab)

/-- `clRungL` at `j = 0` equals `botHi (K - 1)`. -/
@[simp] theorem clRungL_zero (K m : ℕ) : clRungL K m 0 = botHi (K - 1) := rfl

/-- `clRungR` at `j = 0` equals `botHi K`. -/
@[simp] theorem clRungR_zero (K m : ℕ) : clRungR K m 0 = botHi K := rfl

/-- `clRungL` at `j = m` (for `m ≠ 0`) equals `topLo (K - 1)`. -/
theorem clRungL_top {K m : ℕ} (hm : m ≠ 0) : clRungL K m m = topLo (K - 1) := by
  simp [clRungL, topLo, hm]

/-- `clRungR` at `j = m` (for `m ≠ 0`) equals `topLo K`. -/
theorem clRungR_top {K m : ℕ} (hm : m ≠ 0) : clRungR K m m = topLo K := by
  simp [clRungR, topLo, hm]

/-- Branch characterization of `clRungL`. -/
theorem clRungL_eq_ite (K m j : ℕ) :
    clRungL K m j = if j = 0 then botHi (K - 1) else if j = m then topLo (K - 1) else
      Nat.pair 2 (Nat.pair j 0) := rfl

/-- Branch characterization of `clRungR`. -/
theorem clRungR_eq_ite (K m j : ℕ) :
    clRungR K m j = if j = 0 then botHi K else if j = m then topLo K else
      Nat.pair 2 (Nat.pair j 1) := rfl

/-- Decoding projection of `clRungL` at interior indices `0 < j < m`. -/
theorem unpair_clRungL_of_mid {K m j : ℕ} (h0 : j ≠ 0) (hm : j ≠ m) :
    (clRungL K m j).unpair = (2, Nat.pair j 0) := by
  simp [clRungL, h0, hm]

/-- Decoding projection of `clRungR` at interior indices `0 < j < m`. -/
theorem unpair_clRungR_of_mid {K m j : ℕ} (h0 : j ≠ 0) (hm : j ≠ m) :
    (clRungR K m j).unpair = (2, Nat.pair j 1) := by
  simp [clRungR, h0, hm]

/-- Positive literal vertex evaluation. -/
@[simp] theorem litVert_true (i j : ℕ) : litVert i j true = varPos i (j + 1) := rfl

/-- Negative literal vertex evaluation. -/
@[simp] theorem litVert_false (i j : ℕ) : litVert i j false = varNeg i (j + 1) := rfl

/-- Branch form of `litVert`. -/
theorem litVert_eq_ite (i j : ℕ) (pol : Bool) :
    litVert i j pol = if pol then varPos i (j + 1) else varNeg i (j + 1) := rfl

/-- Exact arithmetic value of `frameSpan`. -/
theorem frameSpan_eq_add (n m : ℕ) : frameSpan n m = n + m + 2 := rfl

/-- Vertex-list decomposition of `tarGraphCore`. -/
theorem tarGraphCore_vertices_eq (φ : CNF ℕ) :
    (tarGraphCore φ).vertices =
      tarFrameVerts φ.vars.length φ.length ++ tarVarVerts φ.vars.length φ.length ++
        tarPathVerts (clauseLitLinks φ) := rfl

/-- Edge-list decomposition of `tarGraphCore`. -/
theorem tarGraphCore_edges_eq (φ : CNF ℕ) :
    (tarGraphCore φ).edges =
      tarFrameEdges φ.vars.length φ.length ++ tarVarEdges φ.vars.length φ.length ++
        tarPathEdges (clauseLitLinks φ) := rfl

/-- Membership characterization for `tarFrameVerts`. -/
theorem mem_tarFrameVerts_iff {n m v : ℕ} :
    v ∈ tarFrameVerts n m ↔
      (∃ r < frameSpan n m + 1, v = botLo r ∨ v = botHi r ∨ v = topLo r ∨ v = topHi r) ∨
      (∃ j < m, v = clCenter j ∨ v = clVert j) ∨
      (∃ j < m, v = clRungL (frameSpan n m) m j ∨ v = clRungR (frameSpan n m) m j) := by
  simp only [tarFrameVerts, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false, or_assoc]

/-- Membership characterization for `tarVarVerts`. -/
theorem mem_tarVarVerts_iff {n m v : ℕ} :
    v ∈ tarVarVerts n m ↔
      ∃ i < n,
        (v = varApex i ∨ v = connL i ∨ v = connR i) ∨
        (∃ h < m + 3, v = varL i h ∨ v = varR i h) ∨
        (∃ h < m + 2, v = varMid i h ∨ v = varPos i h ∨ v = varNeg i h) := by
  simp only [tarVarVerts, List.mem_flatMap, List.mem_range, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_assoc]

/-- Membership characterization for `tarPathVerts`. -/
theorem mem_tarPathVerts_iff {links : List ((ℕ × ℕ) × (ℕ × Bool))} {v : ℕ} :
    v ∈ tarPathVerts links ↔ ∃ d ∈ links, v = pathM1 d.1.1 d.1.2 ∨ v = pathM2 d.1.1 d.1.2 := by
  simp only [tarPathVerts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

/-- Membership characterization for `tarFrameEdges`. -/
theorem mem_tarFrameEdges_iff {n m : ℕ} {e : ℕ × ℕ} :
    e ∈ tarFrameEdges n m ↔
      (∃ r < frameSpan n m,
        e = (botLo r, botLo (r + 1)) ∨ e = (botHi r, botHi (r + 1)) ∨
        e = (botLo r, botHi r) ∨ e = (botHi r, botLo (r + 1)) ∨
        e = (topLo r, topLo (r + 1)) ∨ e = (topHi r, topHi (r + 1)) ∨
        e = (topLo r, topHi (r + 1)) ∨ e = (topHi (r + 1), topLo (r + 1)) ∨
        e = (topHi r, topLo r)) ∨
      e = (botLo (frameSpan n m), botHi (frameSpan n m)) ∨
      (∃ j < m,
        e = (clCenter j, clRungL (frameSpan n m) m j) ∨
        e = (clCenter j, clRungR (frameSpan n m) m j) ∨
        e = (clCenter j, clVert j) ∨
        e = (clCenter j, clRungR (frameSpan n m) m (j + 1)) ∨
        e = (clCenter j, clRungL (frameSpan n m) m (j + 1)) ∨
        e = (clRungL (frameSpan n m) m j, clRungR (frameSpan n m) m j) ∨
        e = (clRungR (frameSpan n m) m j, clVert j) ∨
        e = (clVert j, clRungR (frameSpan n m) m (j + 1)) ∨
        e = (clRungR (frameSpan n m) m (j + 1), clRungL (frameSpan n m) m (j + 1))) := by
  simp only [tarFrameEdges, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false, or_assoc]

/-- Membership characterization for `tarVarEdges`. -/
theorem mem_tarVarEdges_iff {n m : ℕ} {e : ℕ × ℕ} :
    e ∈ tarVarEdges n m ↔
      ∃ i < n,
        (e = (botHi (i + 1), varL i 0) ∨ e = (botHi (i + 1), varR i 0) ∨
         e = (varL i 0, varR i 0) ∨ e = (varApex i, varL i (m + 2)) ∨
         e = (varApex i, varR i (m + 2)) ∨ e = (topLo (i + 1), connL i) ∨
         e = (topLo (i + 1), connR i) ∨ e = (connL i, connR i) ∨
         e = (varApex i, connL i) ∨ e = (varApex i, connR i)) ∨
        (∃ h < m + 2,
          e = (varMid i h, varL i h) ∨ e = (varMid i h, varR i h) ∨
          e = (varMid i h, varPos i h) ∨ e = (varMid i h, varR i (h + 1)) ∨
          e = (varMid i h, varL i (h + 1)) ∨ e = (varMid i h, varNeg i h) ∨
          e = (varL i h, varR i h) ∨ e = (varR i h, varPos i h) ∨
          e = (varPos i h, varR i (h + 1)) ∨ e = (varR i (h + 1), varL i (h + 1)) ∨
          e = (varL i (h + 1), varNeg i h) ∨ e = (varNeg i h, varL i h)) := by
  simp only [tarVarEdges, List.mem_flatMap, List.mem_range, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_assoc]

/-- Membership characterization for `tarPathEdges`. -/
theorem mem_tarPathEdges_iff {links : List ((ℕ × ℕ) × (ℕ × Bool))} {e : ℕ × ℕ} :
    e ∈ tarPathEdges links ↔
      ∃ d ∈ links,
        e = (clVert d.1.1, pathM1 d.1.1 d.1.2) ∨
        e = (pathM1 d.1.1 d.1.2, pathM2 d.1.1 d.1.2) ∨
        e = (pathM2 d.1.1 d.1.2, litVert d.2.1 d.1.1 d.2.2) := by
  simp only [tarPathEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

/-- Value of `euThreeSATToTARGraph` on syntactically invalid formulas. -/
theorem euThreeSATToTARGraph_of_syntaxCheck_false {φ : CNF ℕ}
    (h : EUThreeSAT.syntaxCheck φ = false) :
    euThreeSATToTARGraph φ = starSevenGraph := by
  simp [euThreeSATToTARGraph, h]

/-- Value of `euThreeSATToTARGraph` on the empty formula. -/
theorem euThreeSATToTARGraph_nil : euThreeSATToTARGraph [] = singleVertexGraph := by
  decide

/-- Value of `euThreeSATToTARGraph` on valid nonempty formulas. -/
theorem euThreeSATToTARGraph_of_valid_ne_nil {φ : CNF ℕ}
    (h : EUThreeSAT.syntaxCheck φ = true) (hne : φ ≠ []) :
    euThreeSATToTARGraph φ = tarGraphCore φ := by
  simp [euThreeSATToTARGraph, h, List.length_eq_zero_iff, hne]

/-! ### Polynomial-time computability -/

section PolyTime

private theorem poly_botLo : ComputableInPolyTime botLo encUnary encNat :=
  unary_to_binary.comp (show ComputableInPolyTime (fun r ↦ Nat.pair 0 r) _ _ by fun_prop)

private theorem poly_botHi : ComputableInPolyTime botHi encUnary encNat :=
  unary_to_binary.comp (show ComputableInPolyTime (fun r ↦ Nat.pair 1 r) _ _ by fun_prop)

private theorem poly_topLo : ComputableInPolyTime topLo encUnary encNat :=
  unary_to_binary.comp (show ComputableInPolyTime (fun r ↦ Nat.pair 4 r) _ _ by fun_prop)

private theorem poly_topHi : ComputableInPolyTime topHi encUnary encNat :=
  unary_to_binary.comp (show ComputableInPolyTime (fun r ↦ Nat.pair 5 r) _ _ by fun_prop)

private theorem poly_clCenter : ComputableInPolyTime clCenter encUnary encNat :=
  unary_to_binary.comp
    (show ComputableInPolyTime (fun j ↦ Nat.pair 3 (Nat.pair j 0)) _ _ by fun_prop)

private theorem poly_clVert : ComputableInPolyTime clVert encUnary encNat :=
  unary_to_binary.comp
    (show ComputableInPolyTime (fun j ↦ Nat.pair 3 (Nat.pair j 1)) _ _ by fun_prop)

private theorem poly_clRungL :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ clRungL p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encNat :=
  unary_to_binary.comp (show ComputableInPolyTime
    (fun p : (ℕ × ℕ) × ℕ ↦
      if p.2 = 0 then Nat.pair 1 (p.1.1 - 1)
      else if p.2 = p.1.2 then Nat.pair 4 (p.1.1 - 1)
      else Nat.pair 2 (Nat.pair p.2 0)) _ _ by fun_prop)

private theorem poly_clRungR :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ clRungR p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encNat :=
  unary_to_binary.comp (show ComputableInPolyTime
    (fun p : (ℕ × ℕ) × ℕ ↦
      if p.2 = 0 then Nat.pair 1 p.1.1
      else if p.2 = p.1.2 then Nat.pair 4 p.1.1
      else Nat.pair 2 (Nat.pair p.2 1)) _ _ by fun_prop)

private theorem poly_varL :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ varL p.1 p.2) (encPair encUnary encUnary) encNat :=
  unary_to_binary.comp (show ComputableInPolyTime
    (fun p : ℕ × ℕ ↦ Nat.pair 6 (Nat.pair p.1 (Nat.pair p.2 0))) _ _ by fun_prop)

private theorem poly_varR :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ varR p.1 p.2) (encPair encUnary encUnary) encNat :=
  unary_to_binary.comp (show ComputableInPolyTime
    (fun p : ℕ × ℕ ↦ Nat.pair 6 (Nat.pair p.1 (Nat.pair p.2 1))) _ _ by fun_prop)

private theorem poly_varMid :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ varMid p.1 p.2) (encPair encUnary encUnary) encNat :=
  unary_to_binary.comp (show ComputableInPolyTime
    (fun p : ℕ × ℕ ↦ Nat.pair 6 (Nat.pair p.1 (Nat.pair p.2 2))) _ _ by fun_prop)

private theorem poly_varPos :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ varPos p.1 p.2) (encPair encUnary encUnary) encNat :=
  unary_to_binary.comp (show ComputableInPolyTime
    (fun p : ℕ × ℕ ↦ Nat.pair 6 (Nat.pair p.1 (Nat.pair p.2 3))) _ _ by fun_prop)

private theorem poly_varNeg :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ varNeg p.1 p.2) (encPair encUnary encUnary) encNat :=
  unary_to_binary.comp (show ComputableInPolyTime
    (fun p : ℕ × ℕ ↦ Nat.pair 6 (Nat.pair p.1 (Nat.pair p.2 4))) _ _ by fun_prop)

private theorem poly_varApex : ComputableInPolyTime varApex encUnary encNat :=
  unary_to_binary.comp
    (show ComputableInPolyTime (fun i ↦ Nat.pair 6 (Nat.pair i (Nat.pair 0 5))) _ _ by fun_prop)

private theorem poly_connL : ComputableInPolyTime connL encUnary encNat :=
  unary_to_binary.comp
    (show ComputableInPolyTime (fun i ↦ Nat.pair 7 (Nat.pair i 0)) _ _ by fun_prop)

private theorem poly_connR : ComputableInPolyTime connR encUnary encNat :=
  unary_to_binary.comp
    (show ComputableInPolyTime (fun i ↦ Nat.pair 7 (Nat.pair i 1)) _ _ by fun_prop)

private theorem poly_pathM1 :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ pathM1 p.1 p.2) (encPair encUnary encUnary) encNat :=
  unary_to_binary.comp (show ComputableInPolyTime
    (fun p : ℕ × ℕ ↦ Nat.pair 8 (Nat.pair p.1 (Nat.pair p.2 0))) _ _ by fun_prop)

private theorem poly_pathM2 :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ pathM2 p.1 p.2) (encPair encUnary encUnary) encNat :=
  unary_to_binary.comp (show ComputableInPolyTime
    (fun p : ℕ × ℕ ↦ Nat.pair 8 (Nat.pair p.1 (Nat.pair p.2 1))) _ _ by fun_prop)

private theorem poly_litVert :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool ↦ litVert p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBool) encNat := by
  have hraw : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × Bool ↦
        Nat.pair 6 (Nat.pair p.1.1 (Nat.pair (p.1.2 + 1) (if p.2 then 3 else 4))))
      (encPair (encPair encUnary encUnary) encBool) encUnary := by
    fun_prop
  have heq : (fun p : (ℕ × ℕ) × Bool ↦ litVert p.1.1 p.1.2 p.2) =
      (fun p : (ℕ × ℕ) × Bool ↦
        Nat.pair 6 (Nat.pair p.1.1 (Nat.pair (p.1.2 + 1) (if p.2 then 3 else 4)))) := by
    funext ⟨⟨i, j⟩, pol⟩; cases pol <;> rfl
  rw [heq]
  exact unary_to_binary.comp hraw

attribute [local fun_prop] poly_botLo poly_botHi poly_topLo poly_topHi poly_clCenter poly_clVert
  poly_clRungL poly_clRungR poly_varL poly_varR poly_varMid poly_varPos poly_varNeg poly_varApex
  poly_connL poly_connR poly_pathM1 poly_pathM2 poly_litVert

private theorem poly_clauseLitLinks :
    ComputableInPolyTime clauseLitLinks encCNF
      (encList (encPair (encPair encUnary encUnary) (encPair encUnary encBool))) := by
  fun_prop [clauseLitLinks]

private theorem poly_clRung_arg :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ ((frameSpan p.1.1 p.1.2, p.1.2), p.2))
      (encPair (encPair encUnary encUnary) encUnary)
      (encPair (encPair encUnary encUnary) encUnary) := by
  fun_prop [frameSpan]

private theorem poly_clRung_arg_succ :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ ((frameSpan p.1.1 p.1.2, p.1.2), p.2 + 1))
      (encPair (encPair encUnary encUnary) encUnary)
      (encPair (encPair encUnary encUnary) encUnary) := by
  fun_prop [frameSpan]

private theorem poly_clRungL_of :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ clRungL (frameSpan p.1.1 p.1.2) p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encNat :=
  poly_clRungL.comp poly_clRung_arg

private theorem poly_clRungR_of :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ clRungR (frameSpan p.1.1 p.1.2) p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encNat :=
  poly_clRungR.comp poly_clRung_arg

private theorem poly_clRungL_succ_of :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ clRungL (frameSpan p.1.1 p.1.2) p.1.2 (p.2 + 1))
      (encPair (encPair encUnary encUnary) encUnary) encNat :=
  poly_clRungL.comp poly_clRung_arg_succ

private theorem poly_clRungR_succ_of :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ clRungR (frameSpan p.1.1 p.1.2) p.1.2 (p.2 + 1))
      (encPair (encPair encUnary encUnary) encUnary) encNat :=
  poly_clRungR.comp poly_clRung_arg_succ

private theorem poly_tarFrameVerts :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ tarFrameVerts p.1 p.2)
      (encPair encUnary encUnary) (encList encNat) := by
  have h1 : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦
        (List.range (frameSpan p.1 p.2 + 1)).flatMap fun r ↦
          [botLo r, botHi r, topLo r, topHi r])
      (encPair encUnary encUnary) (encList encNat) := by
    fun_prop [frameSpan]
  have h2 : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (List.range p.2).flatMap fun j ↦ [clCenter j, clVert j])
      (encPair encUnary encUnary) (encList encNat) := by
    fun_prop
  have h3 : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (List.range p.2).flatMap fun j ↦
        [clRungL (frameSpan p.1 p.2) p.2 j, clRungR (frameSpan p.1 p.2) p.2 j])
      (encPair encUnary encUnary) (encList encNat) :=
    flatMapWithInput (by fun_prop)
      (cons' poly_clRungL_of (cons' poly_clRungR_of (const [])))
  exact listAppend' (listAppend' h1 h2) h3

private theorem poly_tarFrameEdges :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ tarFrameEdges p.1 p.2)
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) := by
  have h1 : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (List.range (frameSpan p.1 p.2)).flatMap fun r ↦
        [(botLo r, botLo (r + 1)), (botHi r, botHi (r + 1)),
         (botLo r, botHi r), (botHi r, botLo (r + 1)),
         (topLo r, topLo (r + 1)), (topHi r, topHi (r + 1)),
         (topLo r, topHi (r + 1)), (topHi (r + 1), topLo (r + 1)),
         (topHi r, topLo r)])
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) := by
    fun_prop [frameSpan]
  have h2 : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ [(botLo (frameSpan p.1 p.2), botHi (frameSpan p.1 p.2))])
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) := by
    fun_prop [frameSpan]
  have hc : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ clCenter p.2)
      (encPair (encPair encUnary encUnary) encUnary) encNat :=
    poly_clCenter.comp (snd _ _)
  have hv : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ clVert p.2)
      (encPair (encPair encUnary encUnary) encUnary) encNat :=
    poly_clVert.comp (snd _ _)
  have h3_body : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ ↦
        [(clCenter p.2, clRungL (frameSpan p.1.1 p.1.2) p.1.2 p.2),
         (clCenter p.2, clRungR (frameSpan p.1.1 p.1.2) p.1.2 p.2),
         (clCenter p.2, clVert p.2),
         (clCenter p.2, clRungR (frameSpan p.1.1 p.1.2) p.1.2 (p.2 + 1)),
         (clCenter p.2, clRungL (frameSpan p.1.1 p.1.2) p.1.2 (p.2 + 1)),
         (clRungL (frameSpan p.1.1 p.1.2) p.1.2 p.2, clRungR (frameSpan p.1.1 p.1.2) p.1.2 p.2),
         (clRungR (frameSpan p.1.1 p.1.2) p.1.2 p.2, clVert p.2),
         (clVert p.2, clRungR (frameSpan p.1.1 p.1.2) p.1.2 (p.2 + 1)),
         (clRungR (frameSpan p.1.1 p.1.2) p.1.2 (p.2 + 1),
          clRungL (frameSpan p.1.1 p.1.2) p.1.2 (p.2 + 1))])
      (encPair (encPair encUnary encUnary) encUnary) (encList (encPair encNat encNat)) :=
    cons' (hc.prod poly_clRungL_of) <|
    cons' (hc.prod poly_clRungR_of) <|
    cons' (hc.prod hv) <|
    cons' (hc.prod poly_clRungR_succ_of) <|
    cons' (hc.prod poly_clRungL_succ_of) <|
    cons' (poly_clRungL_of.prod poly_clRungR_of) <|
    cons' (poly_clRungR_of.prod hv) <|
    cons' (hv.prod poly_clRungR_succ_of) <|
    cons' (poly_clRungR_succ_of.prod poly_clRungL_succ_of) (const [])
  have h3 : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (List.range p.2).flatMap fun j ↦
        [(clCenter j, clRungL (frameSpan p.1 p.2) p.2 j),
         (clCenter j, clRungR (frameSpan p.1 p.2) p.2 j),
         (clCenter j, clVert j),
         (clCenter j, clRungR (frameSpan p.1 p.2) p.2 (j + 1)),
         (clCenter j, clRungL (frameSpan p.1 p.2) p.2 (j + 1)),
         (clRungL (frameSpan p.1 p.2) p.2 j, clRungR (frameSpan p.1 p.2) p.2 j),
         (clRungR (frameSpan p.1 p.2) p.2 j, clVert j),
         (clVert j, clRungR (frameSpan p.1 p.2) p.2 (j + 1)),
         (clRungR (frameSpan p.1 p.2) p.2 (j + 1), clRungL (frameSpan p.1 p.2) p.2 (j + 1))])
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) :=
    flatMapWithInput (by fun_prop) h3_body
  exact listAppend' (listAppend' h1 h2) h3

private theorem poly_tarVarVerts :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ tarVarVerts p.1 p.2)
      (encPair encUnary encUnary) (encList encNat) := by
  fun_prop [tarVarVerts]

private theorem poly_tarVarEdges :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ tarVarEdges p.1 p.2)
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) := by
  fun_prop [tarVarEdges]

private theorem poly_tarPathVerts :
    ComputableInPolyTime tarPathVerts
      (encList (encPair (encPair encUnary encUnary) (encPair encUnary encBool)))
      (encList encNat) := by
  fun_prop [tarPathVerts]

private theorem poly_pathLinkEdges :
    ComputableInPolyTime
      (fun d : (ℕ × ℕ) × (ℕ × Bool) ↦
        [(clVert d.1.1, pathM1 d.1.1 d.1.2),
         (pathM1 d.1.1 d.1.2, pathM2 d.1.1 d.1.2),
         (pathM2 d.1.1 d.1.2, litVert d.2.1 d.1.1 d.2.2)])
      (encPair (encPair encUnary encUnary) (encPair encUnary encBool))
      (encList (encPair encNat encNat)) := by
  have he1 : ComputableInPolyTime
      (fun d : (ℕ × ℕ) × (ℕ × Bool) ↦ (clVert d.1.1, pathM1 d.1.1 d.1.2))
      (encPair (encPair encUnary encUnary) (encPair encUnary encBool))
      (encPair encNat encNat) :=
    (poly_clVert.comp (fst encUnary encUnary |>.comp (fst _ _))).prod
      (poly_pathM1.comp (fst _ _))
  have he2 : ComputableInPolyTime
      (fun d : (ℕ × ℕ) × (ℕ × Bool) ↦ (pathM1 d.1.1 d.1.2, pathM2 d.1.1 d.1.2))
      (encPair (encPair encUnary encUnary) (encPair encUnary encBool))
      (encPair encNat encNat) :=
    (poly_pathM1.comp (fst _ _)).prod (poly_pathM2.comp (fst _ _))
  have hlit_arg : ComputableInPolyTime
      (fun d : (ℕ × ℕ) × (ℕ × Bool) ↦ ((d.2.1, d.1.1), d.2.2))
      (encPair (encPair encUnary encUnary) (encPair encUnary encBool))
      (encPair (encPair encUnary encUnary) encBool) :=
    ((fst encUnary encBool |>.comp (snd _ _)).prod
      (fst encUnary encUnary |>.comp (fst _ _))).prod
      (snd encUnary encBool |>.comp (snd _ _))
  have he3 : ComputableInPolyTime
      (fun d : (ℕ × ℕ) × (ℕ × Bool) ↦ (pathM2 d.1.1 d.1.2, litVert d.2.1 d.1.1 d.2.2))
      (encPair (encPair encUnary encUnary) (encPair encUnary encBool))
      (encPair encNat encNat) :=
    (poly_pathM2.comp (fst _ _)).prod (poly_litVert.comp hlit_arg)
  exact cons' he1 (cons' he2 (cons' he3 (const [])))

private theorem poly_tarPathEdges :
    ComputableInPolyTime tarPathEdges
      (encList (encPair (encPair encUnary encUnary) (encPair encUnary encBool)))
      (encList (encPair encNat encNat)) :=
  flatMapWithInput
    (id' (encIn := encList (encPair (encPair encUnary encUnary) (encPair encUnary encBool))))
    (poly_pathLinkEdges.comp (snd _ _))

private theorem poly_tarGraphCore_nm :
    ComputableInPolyTime (fun φ : CNF ℕ ↦ (φ.vars.length, φ.length))
      encCNF (encPair encUnary encUnary) :=
  ComputableInPolyTime.prod
    (SAT.computableInPolyTime_vars_length (id' (encIn := encCNF)))
    (SAT.computableInPolyTime_length (id' (encIn := encCNF)))

private theorem poly_tarGraphCore_verts :
    ComputableInPolyTime
      (fun φ : CNF ℕ ↦ tarFrameVerts φ.vars.length φ.length ++
        tarVarVerts φ.vars.length φ.length ++ tarPathVerts (clauseLitLinks φ))
      encCNF (encList encNat) := by
  have hFV : ComputableInPolyTime (fun φ : CNF ℕ ↦ tarFrameVerts φ.vars.length φ.length)
      encCNF (encList encNat) := by
    simpa only [Function.comp_def] using
      ComputableInPolyTime.comp poly_tarFrameVerts poly_tarGraphCore_nm
  have hVV : ComputableInPolyTime (fun φ : CNF ℕ ↦ tarVarVerts φ.vars.length φ.length)
      encCNF (encList encNat) := by
    simpa only [Function.comp_def] using
      ComputableInPolyTime.comp poly_tarVarVerts poly_tarGraphCore_nm
  have hPV : ComputableInPolyTime (fun φ : CNF ℕ ↦ tarPathVerts (clauseLitLinks φ))
      encCNF (encList encNat) := by
    simpa only [Function.comp_def] using
      ComputableInPolyTime.comp poly_tarPathVerts poly_clauseLitLinks
  exact listAppend' (listAppend' hFV hVV) hPV

private theorem poly_tarGraphCore_edges :
    ComputableInPolyTime
      (fun φ : CNF ℕ ↦ tarFrameEdges φ.vars.length φ.length ++
        tarVarEdges φ.vars.length φ.length ++ tarPathEdges (clauseLitLinks φ))
      encCNF (encList (encPair encNat encNat)) := by
  have hFE : ComputableInPolyTime (fun φ : CNF ℕ ↦ tarFrameEdges φ.vars.length φ.length)
      encCNF (encList (encPair encNat encNat)) := by
    simpa only [Function.comp_def] using
      ComputableInPolyTime.comp poly_tarFrameEdges poly_tarGraphCore_nm
  have hVE : ComputableInPolyTime (fun φ : CNF ℕ ↦ tarVarEdges φ.vars.length φ.length)
      encCNF (encList (encPair encNat encNat)) := by
    simpa only [Function.comp_def] using
      ComputableInPolyTime.comp poly_tarVarEdges poly_tarGraphCore_nm
  have hPE : ComputableInPolyTime (fun φ : CNF ℕ ↦ tarPathEdges (clauseLitLinks φ))
      encCNF (encList (encPair encNat encNat)) := by
    simpa only [Function.comp_def] using
      ComputableInPolyTime.comp poly_tarPathEdges poly_clauseLitLinks
  exact listAppend' (listAppend' hFE hVE) hPE

private theorem poly_tarGraphCore :
    ComputableInPolyTime tarGraphCore encCNF encGraph :=
  encGraph_mk_polyTime poly_tarGraphCore_verts poly_tarGraphCore_edges

/-- The reduction `euThreeSATToTARGraph` is computable in polynomial time. -/
theorem computableInPolyTime_euThreeSATToTARGraph :
    ComputableInPolyTime euThreeSATToTARGraph encCNF encGraph := by
  have hlen : ComputableInPolyTime (fun φ : CNF ℕ ↦ decide (φ.length = 0)) encCNF encBool := by
    have hl : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary :=
      SAT.computableInPolyTime_length (id' (encIn := encCNF))
    fun_prop
  exact ComputableInPolyTime.ite EUThreeSAT.computableInPolyTime_syntaxCheck
    (ComputableInPolyTime.ite hlen (const singleVertexGraph) poly_tarGraphCore)
    (const starSevenGraph)

end PolyTime

/-! ### Vertex-membership and distinctness lemmas for `tarGraphCore` -/

section CoreStructure

/-- Vertex membership for `botLo r` (`r ≤ frameSpan n m`). -/
theorem mem_botLo {φ : CNF ℕ} {r : ℕ} (hr : r ≤ frameSpan φ.vars.length φ.length) :
    botLo r ∈ (tarGraphCore φ).vertices := by
  simp only [tarGraphCore, tarFrameVerts, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨r, by omega, Or.inl rfl⟩)))

/-- Vertex membership for `botHi r` (`r ≤ frameSpan n m`). -/
theorem mem_botHi {φ : CNF ℕ} {r : ℕ} (hr : r ≤ frameSpan φ.vars.length φ.length) :
    botHi r ∈ (tarGraphCore φ).vertices := by
  simp only [tarGraphCore, tarFrameVerts, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨r, by omega, Or.inr (Or.inl rfl)⟩)))

/-- Vertex membership for `topLo r` (`r ≤ frameSpan n m`). -/
theorem mem_topLo {φ : CNF ℕ} {r : ℕ} (hr : r ≤ frameSpan φ.vars.length φ.length) :
    topLo r ∈ (tarGraphCore φ).vertices := by
  simp only [tarGraphCore, tarFrameVerts, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨r, by omega, Or.inr (Or.inr (Or.inl rfl))⟩)))

/-- Vertex membership for `topHi r` (`r ≤ frameSpan n m`). -/
theorem mem_topHi {φ : CNF ℕ} {r : ℕ} (hr : r ≤ frameSpan φ.vars.length φ.length) :
    topHi r ∈ (tarGraphCore φ).vertices := by
  simp only [tarGraphCore, tarFrameVerts, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨r, by omega, Or.inr (Or.inr (Or.inr rfl))⟩)))

/-- Vertex membership for `clCenter j` (`j < φ.length`). -/
theorem mem_clCenter {φ : CNF ℕ} {j : ℕ} (hj : j < φ.length) :
    clCenter j ∈ (tarGraphCore φ).vertices := by
  simp only [tarGraphCore, tarFrameVerts, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨j, hj, Or.inl rfl⟩)))

/-- Vertex membership for `clVert j` (`j < φ.length`). -/
theorem mem_clVert {φ : CNF ℕ} {j : ℕ} (hj : j < φ.length) :
    clVert j ∈ (tarGraphCore φ).vertices := by
  simp only [tarGraphCore, tarFrameVerts, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨j, hj, Or.inr rfl⟩)))

/-- Vertex membership for `clRungL (frameSpan n m) m j` (`j ≤ φ.length`). -/
theorem mem_clRungL {φ : CNF ℕ} {j : ℕ} (hj : j ≤ φ.length) :
    clRungL (frameSpan φ.vars.length φ.length) φ.length j ∈ (tarGraphCore φ).vertices := by
  by_cases hjm : j = φ.length
  · subst hjm
    by_cases h0 : φ.length = 0
    · simp only [clRungL, h0, ↓reduceIte]; exact mem_botHi (by simp [frameSpan]; omega)
    · simp only [clRungL, h0, ↓reduceIte]
      exact mem_topLo (by simp [frameSpan])
  · simp only [tarGraphCore, tarFrameVerts, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl (Or.inl (Or.inr ⟨j, by omega, Or.inl rfl⟩))

/-- Vertex membership for `clRungR (frameSpan n m) m j` (`j ≤ φ.length`). -/
theorem mem_clRungR {φ : CNF ℕ} {j : ℕ} (hj : j ≤ φ.length) :
    clRungR (frameSpan φ.vars.length φ.length) φ.length j ∈ (tarGraphCore φ).vertices := by
  by_cases hjm : j = φ.length
  · subst hjm
    by_cases h0 : φ.length = 0
    · simp only [clRungR, h0, ↓reduceIte]; exact mem_botHi (by simp [frameSpan])
    · simp only [clRungR, h0, ↓reduceIte]; exact mem_topLo le_rfl
  · simp only [tarGraphCore, tarFrameVerts, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl (Or.inl (Or.inr ⟨j, by omega, Or.inr rfl⟩))

/-- Vertex membership for `varL i h` (`i < n`, `h ≤ m + 2`). -/
theorem mem_varL {φ : CNF ℕ} {i h : ℕ} (hi : i < φ.vars.length) (hh : h ≤ φ.length + 2) :
    varL i h ∈ (tarGraphCore φ).vertices := by
  simp only [tarGraphCore, tarVarVerts, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false]
  exact Or.inl (Or.inr ⟨i, hi, Or.inl (Or.inr ⟨h, by omega, Or.inl rfl⟩)⟩)

/-- Vertex membership for `varR i h` (`i < n`, `h ≤ m + 2`). -/
theorem mem_varR {φ : CNF ℕ} {i h : ℕ} (hi : i < φ.vars.length) (hh : h ≤ φ.length + 2) :
    varR i h ∈ (tarGraphCore φ).vertices := by
  simp only [tarGraphCore, tarVarVerts, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false]
  exact Or.inl (Or.inr ⟨i, hi, Or.inl (Or.inr ⟨h, by omega, Or.inr rfl⟩)⟩)

/-- Vertex membership for `varMid i h` (`i < n`, `h < m + 2`). -/
theorem mem_varMid {φ : CNF ℕ} {i h : ℕ} (hi : i < φ.vars.length) (hh : h < φ.length + 2) :
    varMid i h ∈ (tarGraphCore φ).vertices := by
  simp only [tarGraphCore, tarVarVerts, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false]
  exact Or.inl (Or.inr ⟨i, hi, Or.inr ⟨h, hh, Or.inl rfl⟩⟩)

/-- Vertex membership for `varPos i h` (`i < n`, `h < m + 2`). -/
theorem mem_varPos {φ : CNF ℕ} {i h : ℕ} (hi : i < φ.vars.length) (hh : h < φ.length + 2) :
    varPos i h ∈ (tarGraphCore φ).vertices := by
  simp only [tarGraphCore, tarVarVerts, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false]
  exact Or.inl (Or.inr ⟨i, hi, Or.inr ⟨h, hh, Or.inr (Or.inl rfl)⟩⟩)

/-- Vertex membership for `varNeg i h` (`i < n`, `h < m + 2`). -/
theorem mem_varNeg {φ : CNF ℕ} {i h : ℕ} (hi : i < φ.vars.length) (hh : h < φ.length + 2) :
    varNeg i h ∈ (tarGraphCore φ).vertices := by
  simp only [tarGraphCore, tarVarVerts, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false]
  exact Or.inl (Or.inr ⟨i, hi, Or.inr ⟨h, hh, Or.inr (Or.inr rfl)⟩⟩)

/-- Vertex membership for `varApex i` (`i < n`). -/
theorem mem_varApex {φ : CNF ℕ} {i : ℕ} (hi : i < φ.vars.length) :
    varApex i ∈ (tarGraphCore φ).vertices := by
  simp only [tarGraphCore, tarVarVerts, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false]
  exact Or.inl (Or.inr ⟨i, hi, Or.inl (Or.inl (Or.inl rfl))⟩)

/-- Vertex membership for `connL i` (`i < n`). -/
theorem mem_connL {φ : CNF ℕ} {i : ℕ} (hi : i < φ.vars.length) :
    connL i ∈ (tarGraphCore φ).vertices := by
  simp only [tarGraphCore, tarVarVerts, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false]
  exact Or.inl (Or.inr ⟨i, hi, Or.inl (Or.inl (Or.inr (Or.inl rfl)))⟩)

/-- Vertex membership for `connR i` (`i < n`). -/
theorem mem_connR {φ : CNF ℕ} {i : ℕ} (hi : i < φ.vars.length) :
    connR i ∈ (tarGraphCore φ).vertices := by
  simp only [tarGraphCore, tarVarVerts, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false]
  exact Or.inl (Or.inr ⟨i, hi, Or.inl (Or.inl (Or.inr (Or.inr rfl)))⟩)

/-- Membership characterization for `clauseLitLinks φ`. -/
theorem mem_clauseLitLinks {φ : CNF ℕ} {j k i : ℕ} {pol : Bool} :
    ((j, k), (i, pol)) ∈ clauseLitLinks φ ↔
      ∃ (hj : j < φ.length) (hk : k < φ[j].length),
        i = φ.vars.idxOf φ[j][k].1 ∧ pol = φ[j][k].2 := by
  simp only [clauseLitLinks, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨c, j'⟩, hc, ⟨l, k'⟩, hl, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨hj, hcj⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hc)
    obtain ⟨hk, hlk⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hl)
    have hk' : k' < φ[j'].length := by rwa [hcj]
    have hlk' : φ[j'][k'] = l := by simp [hcj, hlk]
    exact ⟨hj, hk', by rw [hlk'], by rw [hlk']⟩
  · rintro ⟨hj, hk, rfl, rfl⟩
    refine ⟨(φ[j], j), List.mem_zipIdx_iff_getElem?.mpr (by simp [hj]),
      (φ[j][k], k), List.mem_zipIdx_iff_getElem?.mpr (by simp [hk]), rfl⟩

/-- Vertex membership for `pathM1 j k` when `j < φ.length` and `k < φ[j].length`. -/
theorem mem_pathM1 {φ : CNF ℕ} {j k : ℕ} (hj : j < φ.length) (hk : k < φ[j].length) :
    pathM1 j k ∈ (tarGraphCore φ).vertices := by
  simp only [tarGraphCore, tarPathVerts, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false]
  exact Or.inr ⟨((j, k), (φ.vars.idxOf φ[j][k].1, φ[j][k].2)),
    mem_clauseLitLinks.mpr ⟨hj, hk, rfl, rfl⟩, Or.inl rfl⟩

/-- Vertex membership for `pathM2 j k` when `j < φ.length` and `k < φ[j].length`. -/
theorem mem_pathM2 {φ : CNF ℕ} {j k : ℕ} (hj : j < φ.length) (hk : k < φ[j].length) :
    pathM2 j k ∈ (tarGraphCore φ).vertices := by
  simp only [tarGraphCore, tarPathVerts, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false]
  exact Or.inr ⟨((j, k), (φ.vars.idxOf φ[j][k].1, φ[j][k].2)),
    mem_clauseLitLinks.mpr ⟨hj, hk, rfl, rfl⟩, Or.inr rfl⟩

/-- `K_{1,7}` is NOT in `HasTARGeSixty`, since its center `0` has degree `7 > 6`. -/
theorem starSevenGraph_notMem_hasTARGeSixty : starSevenGraph ∉ HasTARGeSixty := by
  rintro ⟨ν, hD, ht⟩
  have hdeg := degree_le_six_of_pi_div_three_le_tar hD ht ⟨0, by decide⟩
  have h7 : 7 ≤ (starSevenGraph.induced.neighborSet ⟨0, by decide⟩).ncard := by
    let f : Fin 7 → {v // v ∈ starSevenGraph.vertices} :=
      fun k ↦ ⟨k.1 + 1, by fin_cases k <;> decide⟩
    have hfinj : Function.Injective f := fun a b h ↦ by
      have := congrArg Subtype.val h; dsimp only [f] at this; exact Fin.ext (by omega)
    have hsub : Set.range f ⊆ starSevenGraph.induced.neighborSet ⟨0, by decide⟩ := by
      rintro _ ⟨k, rfl⟩
      simp only [SimpleGraph.mem_neighborSet, Cslib.Complexity.Graph.induced_adj,
        Cslib.Complexity.Graph.toSimpleGraph_adj]
      fin_cases k <;> decide
    have hcard : (Set.range f).ncard = 7 := by
      rw [Set.ncard_range_of_injective hfinj, Nat.card_fin]
    exact hcard ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
  have hdeg_eq : (starSevenGraph.induced.neighborSet ⟨0, by decide⟩).ncard =
      starSevenGraph.induced.degree ⟨0, by decide⟩ := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
    simp
  omega

/-- `K_1` IS in `HasTARGeSixty`. -/
theorem singleVertexGraph_mem_hasTARGeSixty : singleVertexGraph ∈ HasTARGeSixty := by
  refine ⟨fun _ ↦ 0, ⟨fun a b _ ↦ Subtype.ext ?_, fun {u v} huv ↦ ?_⟩, ?_⟩
  · have ha := a.2; have hb := b.2
    simp only [singleVertexGraph, List.mem_singleton] at ha hb; omega
  · exfalso
    rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj] at huv
    exact huv.1 (by
      have ha := u.2; have hb := v.2
      simp only [singleVertexGraph, List.mem_singleton] at ha hb; omega)
  · rw [le_totalAngularResolution_iff (by linarith [Real.pi_pos])]
    refine ⟨fun u v _ h1 _ _ ↦ ?_, fun u₁ v₁ _ _ h1 _ _ _ ↦ ?_⟩
    · exfalso
      rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj] at h1
      exact h1.1 (by
        have ha := u.2; have hb := v.2
        simp only [singleVertexGraph, List.mem_singleton] at ha hb; omega)
    · exfalso
      rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj] at h1
      exact h1.1 (by
        have ha := u₁.2; have hb := v₁.2
        simp only [singleVertexGraph, List.mem_singleton] at ha hb; omega)

end CoreStructure

end HardnessDecisionProblem

end Papers.arxiv_1908_06504

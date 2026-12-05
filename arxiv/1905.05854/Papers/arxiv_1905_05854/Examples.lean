module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Jokić, Ivica Nakić, "On Structured
   Lyapunov Functions and Dissipativity in Interconnected LTI Systems", arXiv:1905.05854 (v1),
   https://arxiv.org/abs/1905.05854v1, DOI: https://doi.org/10.1109/TAC.2019.2915751. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_05854.Defs
public import Papers.arxiv_1905_05854.NetworkDefs
public import Papers.arxiv_1905_05854.NetworkPartitions
public import Papers.arxiv_1905_05854.NetworkRobustness

import Papers.arxiv_1905_05854.Networks
import Papers.arxiv_1905_05854.RobustnessTwoSys
import Papers.arxiv_1905_05854.TwoSystems
import Papers.arxiv_1905_05854.TwoSystemsRank

/-!
# Worked Examples, Numerical DC-Grid Verification, and Intended-Domain Witnesses

This module formalizes the worked examples and concrete intended-domain witnesses for Andrej
Jokić and Ivica Nakić, *On Structured Lyapunov Functions and Dissipativity in Interconnected LTI
Systems* (`arXiv:1905.05854v1`), under standard Lean axioms:

1. **Four-node star network**: Acyclicity of the 4-node star centered at node `1`
   (`example1Graph`), existence of interconnection-neutral edge supplies for any full-row-rank
   well-posed network on that topology (`example1_star_neutral_supplies`), and a concrete
   nonzero-feedthrough (`¬ HasZeroFeedthrough`) full-row-rank star witness (`example1Net`).
2. **Numerical three-node DC-grid**: Exact rational state-space realization (`dcGridNet`),
   positive-definite storage matrices (`dcGridP`), interconnection-neutral output-nonpositive
   edge supply rates (`dcGridSupply`), rank-deficiency of the stacked battery output matrix `C₂`,
   strict quadratic dissipativity of all three subsystems verified by exact Schur-complement
   algebra, additive Lyapunov stability, Hurwitz stability, and edge-removal robustness.
3. **Additional intended-domain witnesses**:
   - Concrete two-port open systems (`twoSysWitness₁`, `twoSysWitness₂`) with nonzero algebraic
     loop `D₁ = D₂ = [[1/2]]` and nontrivial exogenous ports exercising `open_separation_theorem`.
   - Concrete cyclic triangle network (`triangleNet` on `K₃`) exercising `¬ IsAcyclic`,
     single-node separation, and node-removal robustness (`cyclic_network_robust_node_removal`).

## Source correspondence

- `arxiv.tex` (`arXiv:1905.05854v1`):
  -  (Figure `\ref{ProofNetwork}`): `example1Edge`, `example1Graph`,
    `example1Graph_isAcyclic`, `example1_star_neutral_supplies`, `example1Net`.
  -  (Figures `\ref{FigExample1}`, `\ref{FigExample2}`): `dcGridNet`,
    `dcGridP`, `dcGridSupply`, `dcGridNet_nodeLTI_strictlyDissipative`,
    `dcGridNet_admitsAdditiveLyapunov`, `dcGridNet_removeEdge_01_stable`,
    `dcGridNet_removeEdge_12_stable`.
  - Non-vacuity witnesses for , ,
    , and : `twoSysWitness₁`, `twoSysWitness₂`,
    `twoSysWitness_open_separation`, `triangleNet`, `triangleNet_node_removal_stable`.

## Formalization Notes

None.
-/

public section

open Matrix SimpleGraph

namespace Papers.arxiv_1905_05854

/-! ### Private Algebraic and Graph Helpers -/

private lemma isAcyclic_of_star {Ω : Type*} (center : Ω) (G : SimpleGraph Ω)
    (hstar : ∀ a b, G.Adj a b → (a = center ∧ b ≠ center) ∨ (b = center ∧ a ≠ center)) :
    G.IsAcyclic := by
  intro v c hc
  match c with
  | .nil => exact hc.ne_nil rfl
  | .cons h₁ .nil => exact G.ne_of_adj h₁ rfl
  | .cons h₁ (.cons h₂ .nil) =>
    have hlen := hc.three_le_length
    simp at hlen
  | @Walk.cons _ _ _ a _ h₁ (@Walk.cons _ _ _ b _ h₂ (@Walk.cons _ _ _ d _ h₃ c₃)) =>
    have hnodup : (a :: b :: d :: c₃.support.tail).Nodup := by
      simpa [Walk.support_cons] using hc.support_nodup
    rcases List.nodup_cons.1 hnodup with ⟨ha_not, hnodup₁⟩
    rcases List.nodup_cons.1 hnodup₁ with ⟨hb_not, _⟩
    have hv_mem : v ∈ d :: c₃.support.tail := by
      cases c₃ with
      | nil => simp
      | cons h p =>
        rw [Walk.support_cons, List.tail_cons]
        exact List.mem_cons_of_mem d (Walk.end_mem_support p)
    rcases hstar v a h₁ with ⟨rfl, ha⟩ | ⟨rfl, _⟩
    · rcases hstar a b h₂ with ⟨h1, _⟩ | ⟨rfl, _⟩
      · exact ha h1
      · exact hb_not hv_mem
    · rcases hstar a b h₂ with ⟨_, hb⟩ | ⟨h1, _⟩
      · rcases hstar b d h₃ with ⟨h2, _⟩ | ⟨rfl, _⟩
        · exact hb h2
        · exact ha_not (by simp)
      · exact G.ne_of_adj h₂ h1.symm

private lemma fin1Zero_eq {n : ℕ} (hn : n = 1) (k : Fin n) : k = ⟨0, by omega⟩ := by
  ext; have := k.2; omega

private lemma posDef_oneByOne_iff (c : ℝ) :
    (!![c] : Matrix (Fin 1) (Fin 1) ℝ).PosDef ↔ 0 < c := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  constructor
  · intro ⟨_, hpos⟩
    have hne : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 :=
      fun h0 ↦ one_ne_zero (α := ℝ) (by simpa using congrFun h0 (0 : Fin 1))
    simpa [dotProduct, Matrix.mulVec] using hpos hne
  · intro hc
    refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    have hval : star x ⬝ᵥ (!![c] *ᵥ x) = c * (x 0 * x 0) := by
      simp [dotProduct, Matrix.mulVec]; ring
    rw [hval]
    exact mul_pos hc (mul_self_pos.2 hx0)

private lemma quad2_pos {a b c x y : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (hne : x ≠ 0 ∨ y ≠ 0) : 0 < a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  have hmul : a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) =
      (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by ring
  have hpos : 0 < a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) := by
    rw [hmul]
    by_cases hy : y = 0
    · subst hy
      have hx : x ≠ 0 := hne.elim id fun h ↦ absurd rfl h
      nlinarith [sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx)]
    · nlinarith [sq_nonneg (a * x + b * y), sq_pos_of_ne_zero hy]
  nlinarith

private lemma quad4_schur_pos {q₁ q₃ α₀ α₁ β₀ β₁ n₀₀ n₀₁ n₁₁ x₀ x₁ u₁ u₃ : ℝ}
    (hq₁ : 0 < q₁) (hq₃ : 0 < q₃)
    (hs₀₀ : 0 < n₀₀ - α₀ ^ 2 / q₁ - β₀ ^ 2 / q₃)
    (hdet : 0 < (n₀₀ - α₀ ^ 2 / q₁ - β₀ ^ 2 / q₃) * (n₁₁ - α₁ ^ 2 / q₁ - β₁ ^ 2 / q₃) -
      (n₀₁ - α₀ * α₁ / q₁ - β₀ * β₁ / q₃) ^ 2)
    (hne : x₀ ≠ 0 ∨ x₁ ≠ 0 ∨ u₁ ≠ 0 ∨ u₃ ≠ 0) :
    0 < q₁ * u₁ ^ 2 + q₃ * u₃ ^ 2 + 2 * (α₀ * x₀ + α₁ * x₁) * u₁ +
      2 * (β₀ * x₀ + β₁ * x₁) * u₃ + n₀₀ * x₀ ^ 2 + 2 * n₀₁ * x₀ * x₁ + n₁₁ * x₁ ^ 2 := by
  have hq₁0 : q₁ ≠ 0 := hq₁.ne'
  have hq₃0 : q₃ ≠ 0 := hq₃.ne'
  have hid :
      q₁ * u₁ ^ 2 + q₃ * u₃ ^ 2 + 2 * (α₀ * x₀ + α₁ * x₁) * u₁ +
        2 * (β₀ * x₀ + β₁ * x₁) * u₃ + n₀₀ * x₀ ^ 2 + 2 * n₀₁ * x₀ * x₁ + n₁₁ * x₁ ^ 2 =
      q₁ * (u₁ + (α₀ * x₀ + α₁ * x₁) / q₁) ^ 2 + q₃ * (u₃ + (β₀ * x₀ + β₁ * x₁) / q₃) ^ 2 +
        ((n₀₀ - α₀ ^ 2 / q₁ - β₀ ^ 2 / q₃) * x₀ ^ 2 +
          2 * (n₀₁ - α₀ * α₁ / q₁ - β₀ * β₁ / q₃) * x₀ * x₁ +
          (n₁₁ - α₁ ^ 2 / q₁ - β₁ ^ 2 / q₃) * x₁ ^ 2) := by
    field_simp; ring
  rw [hid]
  by_cases hx : x₀ = 0 ∧ x₁ = 0
  · rcases hx with ⟨rfl, rfl⟩
    have hu : u₁ ≠ 0 ∨ u₃ ≠ 0 := by tauto
    rcases hu with hu₁ | hu₃
    · nlinarith [sq_pos_of_ne_zero hu₁, sq_nonneg u₃]
    · nlinarith [sq_nonneg u₁, sq_pos_of_ne_zero hu₃]
  · have hschur := quad2_pos hs₀₀ hdet (not_and_or.1 hx)
    nlinarith [sq_nonneg (u₁ + (α₀ * x₀ + α₁ * x₁) / q₁),
      sq_nonneg (u₃ + (β₀ * x₀ + β₁ * x₁) / q₃)]

private lemma posDef_twoByTwo_symm {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; exact hx (by ext i; fin_cases i <;> simp [h])
  have hval : star x ⬝ᵥ (!![a, b; b, c] *ᵥ x) =
      a * (x 0) ^ 2 + 2 * b * (x 0) * (x 1) + c * (x 1) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  rw [hval]
  exact quad2_pos ha hdet hne

private lemma isUnit_oneByOne_of_ne_zero {M : Matrix (Fin 1) (Fin 1) ℝ} (h : M 0 0 ≠ 0) :
    IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det]
  simpa [Matrix.det_fin_one] using isUnit_iff_ne_zero.2 h

private lemma sos5_pos {u v p q : ℝ} (hne : u - p ≠ 0 ∨ p ≠ 0 ∨ v ≠ 0 ∨ q ≠ 0) :
    0 < (u - p) ^ 2 + (7 / 8 : ℝ) * p ^ 2 + (2 * v - q / 3) ^ 2 +
      (1 / 9 : ℝ) * v ^ 2 + (127 / 72 : ℝ) * q ^ 2 := by
  rcases hne with h1 | h2 | h3 | h4
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg p, sq_nonneg (2 * v - q / 3),
      sq_nonneg v, sq_nonneg q]
  · nlinarith [sq_nonneg (u - p), sq_pos_of_ne_zero h2, sq_nonneg (2 * v - q / 3),
      sq_nonneg v, sq_nonneg q]
  · nlinarith [sq_nonneg (u - p), sq_nonneg p, sq_nonneg (2 * v - q / 3),
      sq_pos_of_ne_zero h3, sq_nonneg q]
  · nlinarith [sq_nonneg (u - p), sq_nonneg p, sq_nonneg (2 * v - q / 3),
      sq_nonneg v, sq_pos_of_ne_zero h4]

/-! ### 1. Four-Node Star Network Example and Nonzero-Feedthrough Witness -/

section StarExample

/-- Undirected edge relation for the four-node star network centered at vertex `1` with edges
`{0, 1}`, `{1, 2}`, and `{1, 3}`. -/
abbrev example1Edge (i j : Fin 4) : Prop :=
  (i = 1 ∧ j ≠ 1) ∨ (j = 1 ∧ i ≠ 1)

/-- Simple graph on `Fin 4` formed by the star centered at vertex `1`. -/
def example1Graph : SimpleGraph (Fin 4) where
  Adj := example1Edge
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

/-- Adjacency characterization of `example1Graph`. -/
@[simp] theorem example1Graph_adj (i j : Fin 4) :
    example1Graph.Adj i j ↔ example1Edge i j := Iff.rfl

/-- Decidable adjacency for `example1Graph`. -/
instance instDecidableRelExample1GraphAdj : DecidableRel example1Graph.Adj :=
  fun i j ↦ decidable_of_iff (example1Edge i j) (example1Graph_adj i j).symm

/-- The four-node star graph `example1Graph` is acyclic. -/
theorem example1Graph_isAcyclic : example1Graph.IsAcyclic :=
  isAcyclic_of_star 1 example1Graph fun _ _ h ↦ h

/-- Existence of interconnection-neutral quadratic supply rates on all three edges `{0, 1}`,
`{1, 2}`, `{1, 3}` of any well-posed full-row-rank dynamical network over `example1Graph`
admitting an additive quadratic Lyapunov function `P`. -/
theorem example1_star_neutral_supplies
    {X : Fin 4 → Type*} {W : Fin 4 → Fin 4 → Type*}
    [∀ i, Fintype (X i)] [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    (net : DynamicalNetwork (Fin 4) X W)
    [DecidableRel net.undirectedGraph.Adj]
    (hgraph : net.undirectedGraph = example1Graph)
    (hC : net.HasFullRowRankC) (hwp : net.IsWellPosed)
    {P : ∀ i, Matrix (X i) (X i) ℝ} (hlyap : net.AdmitsAdditiveLyapunovWith P) :
    ∃ s : ∀ a b : Fin 4, QuadraticSupply (W b a) (W a b),
      (s 0 1).IsNeutral (s 1 0) ∧
      (s 1 2).IsNeutral (s 2 1) ∧
      (s 1 3).IsNeutral (s 3 1) ∧
      (∀ i, (net.nodeLTI i).IsStrictlyDissipative (net.sumEdgeSupply i s) (P i)) := by
  have hacyc : net.undirectedGraph.IsAcyclic := hgraph ▸ example1Graph_isAcyclic
  have hP : ∀ i, (P i).PosDef :=
    ((DynamicalNetwork.admitsAdditiveLyapunovWith_iff net P).1 hlyap).1
  obtain ⟨s, hdiss, hneut⟩ :=
    (acyclic_network_additive_lyapunov_fixedP_iff net hacyc (Or.inl hC) hwp hP).1 hlyap
  exact ⟨s, hneut 0 1 (by rw [hgraph, example1Graph_adj]; decide),
    hneut 1 2 (by rw [hgraph, example1Graph_adj]; decide),
    hneut 1 3 (by rw [hgraph, example1Graph_adj]; decide), hdiss⟩

/-- Signal dimension for each ordered vertex pair of the four-node star network. -/
abbrev example1Dim (i j : Fin 4) : ℕ :=
  match i.val, j.val with
  | 0, 1 => 1
  | 1, 0 => 1
  | 1, 2 => 1
  | 2, 1 => 1
  | 1, 3 => 1
  | 3, 1 => 1
  | _, _ => 0

/-- Signal index type for the concrete four-node star network: `Fin 1` on star edges and `Fin 0`
on non-adjacent pairs. -/
abbrev example1W (i j : Fin 4) : Type := Fin (example1Dim i j)

/-- Concrete four-node star dynamical network with full-row-rank output matrices `C_{ij} = [[1]]`
and genuinely nonzero direct feed-through `D_{ij} = [[1/4]]` on every star edge. -/
noncomputable def example1Net : DynamicalNetwork (Fin 4) (fun _ ↦ Fin 1) example1W where
  E := example1Edge
  loopless i h := by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1
  empty_of_not_adj i j h := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
      first | (exfalso; apply h; left; decide) | exact Fin.isEmpty
  A _ := !![(-4 : ℝ)]
  B _ _ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  C _ _ := Matrix.of fun _ _ ↦ (1 : ℝ)
  D _ _ := Matrix.of fun _ _ ↦ (1 / 4 : ℝ)

/-- Undirected graph equality for `example1Net`. -/
theorem example1Net_undirectedGraph : example1Net.undirectedGraph = example1Graph := by
  ext i j
  simp only [DynamicalNetwork.undirectedGraph_adj, example1Graph_adj, example1Net]
  exact ⟨fun h ↦ h.elim id fun h' ↦ h'.symm, Or.inl⟩

/-- Decidable adjacency for `example1Net.undirectedGraph`. -/
instance instDecidableRelExample1NetAdj : DecidableRel example1Net.undirectedGraph.Adj :=
  fun i j ↦ decidable_of_iff (example1Graph.Adj i j) (by rw [example1Net_undirectedGraph])

/-- The undirected graph of `example1Net` is acyclic. -/
theorem example1Net_isAcyclic : example1Net.undirectedGraph.IsAcyclic :=
  example1Net_undirectedGraph ▸ example1Graph_isAcyclic

/-- Every edge output matrix of `example1Net` has full row rank. -/
theorem example1Net_hasFullRowRankC : example1Net.HasFullRowRankC := by
  rw [DynamicalNetwork.hasFullRowRankC_iff]
  intro i j hadj
  rw [example1Net_undirectedGraph, example1Graph_adj] at hadj
  fin_cases i <;> fin_cases j <;> dsimp only <;> try (exfalso; revert hadj; decide)
  all_goals
    intro y
    refine ⟨y, ?_⟩
    ext r; fin_cases r
    simp [example1Net, Matrix.mulVec, dotProduct]

/-- The concrete star network `example1Net` has genuinely nonzero direct feed-through. -/
theorem example1Net_not_hasZeroFeedthrough : ¬ example1Net.HasZeroFeedthrough := by
  intro hD
  have h01 : example1Net.undirectedGraph.Adj 0 1 := by
    rw [example1Net_undirectedGraph, example1Graph_adj]; decide
  have hzero := (DynamicalNetwork.hasZeroFeedthrough_iff example1Net).1 hD 0 1 h01
  have hval := congrFun (congrFun hzero (0 : Fin 1)) (0 : Fin 1)
  simp [example1Net] at hval

/-- All pairwise algebraic loops `I - D_{ij} D_{ji}` in `example1Net` are invertible. -/
theorem example1Net_isWellPosed : example1Net.IsWellPosed := by
  rw [DynamicalNetwork.isWellPosed_iff]
  intro i j hadj
  rw [example1Net_undirectedGraph, example1Graph_adj] at hadj
  fin_cases i <;> fin_cases j <;> dsimp only <;> try (exfalso; revert hadj; decide)
  all_goals
    apply isUnit_oneByOne_of_ne_zero
    simp [example1Net, Matrix.mul_apply, example1Dim]
    norm_num

/-- The concrete nonzero-feedthrough star network `example1Net` admits the additive quadratic
Lyapunov function with unit local storage matrices `P_i = [[1]]`. -/
theorem example1Net_admitsAdditiveLyapunov :
    example1Net.AdmitsAdditiveLyapunovWith (fun _ ↦ !![(1 : ℝ)]) := by
  rw [DynamicalNetwork.admitsAdditiveLyapunovWith_iff_quadratic,
    admitsQuadraticLyapunov_iff_forall_dot_lt_zero, posDef_blockDiagonal'_iff]
  refine ⟨fun _ ↦ (posDef_oneByOne_iff 1).2 one_pos, fun x hx ↦ ?_⟩
  have hcl := example1Net.closedLoopMatrix_mulVec example1Net_isWellPosed x
  dsimp only at hcl
  rcases hcl with ⟨hloop, hdyn⟩
  have hBstep (i j : Fin 4) (hadj : example1Net.undirectedGraph.Adj i j)
      (hji : example1Dim j i = 1) (hij : example1Dim i j = 1) :
      (example1Net.B i j *ᵥ
        ((1 - example1Net.D j i * example1Net.D i j)⁻¹ *ᵥ
          (example1Net.C j i *ᵥ (fun r ↦ x ⟨j, r⟩) +
            example1Net.D j i *ᵥ (example1Net.C i j *ᵥ (fun r ↦ x ⟨i, r⟩))))) 0 =
      (8 / 15 : ℝ) * x ⟨j, 0⟩ + (2 / 15 : ℝ) * x ⟨i, 0⟩ := by
    let v : ∀ a b, example1W b a → ℝ := fun a b ↦
      (1 - example1Net.D b a * example1Net.D a b)⁻¹ *ᵥ
        (example1Net.C b a *ᵥ (fun r ↦ x ⟨b, r⟩) +
          example1Net.D b a *ᵥ (example1Net.C a b *ᵥ (fun r ↦ x ⟨a, r⟩)))
    have hstep (a b : Fin 4) (hba : example1Dim b a = 1) (hab : example1Dim a b = 1) :
        (example1Net.C b a *ᵥ (fun r ↦ x ⟨b, r⟩) + example1Net.D b a *ᵥ v b a)
          ⟨0, by omega⟩ = x ⟨b, 0⟩ + (1 / 4 : ℝ) * v b a ⟨0, by omega⟩ := by
      rw [Pi.add_apply]
      congr 1
      · simp [example1Net, Matrix.mulVec, dotProduct]
      · simp only [example1Net, Matrix.mulVec, dotProduct, Matrix.of_apply]
        rw [Finset.sum_eq_single_of_mem ⟨0, by omega⟩ (Finset.mem_univ _)]
        intro k _ hk; exact absurd (fin1Zero_eq hab k) hk
    have h1 : v i j ⟨0, by omega⟩ = x ⟨j, 0⟩ + (1 / 4 : ℝ) * v j i ⟨0, by omega⟩ := by
      simpa only [v, hstep i j hji hij] using congrFun (hloop i j hadj) ⟨0, by omega⟩
    have h2 : v j i ⟨0, by omega⟩ = x ⟨i, 0⟩ + (1 / 4 : ℝ) * v i j ⟨0, by omega⟩ := by
      simpa only [v, hstep j i hij hji] using congrFun (hloop j i hadj.symm) ⟨0, by omega⟩
    have hsum : (example1Net.B i j *ᵥ v i j) 0 = (1 / 2 : ℝ) * v i j ⟨0, by omega⟩ := by
      simp only [example1Net, Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [Finset.sum_eq_single_of_mem ⟨0, by omega⟩ (Finset.mem_univ _)]
      intro k _ hk; exact absurd (fin1Zero_eq hji k) hk
    change (example1Net.B i j *ᵥ v i j) 0 = _
    linarith
  have hflt0 : Finset.univ.filter (example1Net.undirectedGraph.Adj 0) = {1} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      example1Net_undirectedGraph, example1Graph_adj]; fin_cases j <;> decide
  have hflt2 : Finset.univ.filter (example1Net.undirectedGraph.Adj 2) = {1} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      example1Net_undirectedGraph, example1Graph_adj]; fin_cases j <;> decide
  have hflt3 : Finset.univ.filter (example1Net.undirectedGraph.Adj 3) = {1} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      example1Net_undirectedGraph, example1Graph_adj]; fin_cases j <;> decide
  have hflt1 : Finset.univ.filter (example1Net.undirectedGraph.Adj 1) = {0, 2, 3} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, example1Net_undirectedGraph, example1Graph_adj]
    fin_cases j <;> decide
  have h01 : example1Net.undirectedGraph.Adj 0 1 := by
    rw [example1Net_undirectedGraph, example1Graph_adj]; decide
  have h12 : example1Net.undirectedGraph.Adj 1 2 := by
    rw [example1Net_undirectedGraph, example1Graph_adj]; decide
  have h13 : example1Net.undirectedGraph.Adj 1 3 := by
    rw [example1Net_undirectedGraph, example1Graph_adj]; decide
  have hd0 : (example1Net.closedLoopMatrix *ᵥ x) ⟨0, 0⟩ =
      -(58 / 15 : ℝ) * x ⟨0, 0⟩ + (8 / 15 : ℝ) * x ⟨1, 0⟩ := by
    rw [hdyn 0 0, Pi.add_apply, Finset.sum_apply, hflt0, Finset.sum_singleton,
      hBstep 0 1 h01 rfl rfl]
    simp only [example1Net, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one]; ring
  have hd2 : (example1Net.closedLoopMatrix *ᵥ x) ⟨2, 0⟩ =
      -(58 / 15 : ℝ) * x ⟨2, 0⟩ + (8 / 15 : ℝ) * x ⟨1, 0⟩ := by
    rw [hdyn 2 0, Pi.add_apply, Finset.sum_apply, hflt2, Finset.sum_singleton,
      hBstep 2 1 h12.symm rfl rfl]
    simp only [example1Net, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one]; ring
  have hd3 : (example1Net.closedLoopMatrix *ᵥ x) ⟨3, 0⟩ =
      -(58 / 15 : ℝ) * x ⟨3, 0⟩ + (8 / 15 : ℝ) * x ⟨1, 0⟩ := by
    rw [hdyn 3 0, Pi.add_apply, Finset.sum_apply, hflt3, Finset.sum_singleton,
      hBstep 3 1 h13.symm rfl rfl]
    simp only [example1Net, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one]; ring
  have hd1 : (example1Net.closedLoopMatrix *ᵥ x) ⟨1, 0⟩ =
      -(54 / 15 : ℝ) * x ⟨1, 0⟩ + (8 / 15 : ℝ) * (x ⟨0, 0⟩ + x ⟨2, 0⟩ + x ⟨3, 0⟩) := by
    rw [hdyn 1 0, Pi.add_apply, Finset.sum_apply, hflt1]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.sum_singleton]
    rw [hBstep 1 0 h01.symm rfl rfl, hBstep 1 2 h12 rfl rfl, hBstep 1 3 h13 rfl rfl]
    simp only [example1Net, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one]; ring
  have hP1 : Matrix.blockDiagonal' (fun _ : Fin 4 ↦ !![(1 : ℝ)]) = 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩; fin_cases a; fin_cases b
    by_cases hij : i = j
    · subst hij; simp [Matrix.blockDiagonal'_apply]
    · simp [Matrix.blockDiagonal'_apply, hij]
  rw [hP1, Matrix.one_mulVec]
  have hdot : x ⬝ᵥ (example1Net.closedLoopMatrix *ᵥ x) =
      x ⟨0, 0⟩ * (example1Net.closedLoopMatrix *ᵥ x) ⟨0, 0⟩ +
      x ⟨1, 0⟩ * (example1Net.closedLoopMatrix *ᵥ x) ⟨1, 0⟩ +
      x ⟨2, 0⟩ * (example1Net.closedLoopMatrix *ᵥ x) ⟨2, 0⟩ +
      x ⟨3, 0⟩ * (example1Net.closedLoopMatrix *ᵥ x) ⟨3, 0⟩ := by
    simp only [dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.sum_univ_one,
      Fin.sum_univ_four]
  rw [hdot, hd0, hd1, hd2, hd3]
  have hne : x ⟨0, 0⟩ ≠ 0 ∨ x ⟨1, 0⟩ ≠ 0 ∨ x ⟨2, 0⟩ ≠ 0 ∨ x ⟨3, 0⟩ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hx (by ext ⟨i, a⟩; fin_cases i <;> fin_cases a <;> simp [hall])
  clear hloop hdyn hBstep hflt0 hflt1 hflt2 hflt3 hd0 hd1 hd2 hd3 hP1 hdot
  have hsq0 : 0 ≤ (x ⟨0, 0⟩ - x ⟨1, 0⟩) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (x ⟨2, 0⟩ - x ⟨1, 0⟩) ^ 2 := sq_nonneg _
  have hsq3 : 0 ≤ (x ⟨3, 0⟩ - x ⟨1, 0⟩) ^ 2 := sq_nonneg _
  rcases hne with h0 | h1 | h2 | h3
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x ⟨1, 0⟩), sq_nonneg (x ⟨2, 0⟩),
      sq_nonneg (x ⟨3, 0⟩)]
  · nlinarith [sq_nonneg (x ⟨0, 0⟩), sq_pos_of_ne_zero h1, sq_nonneg (x ⟨2, 0⟩),
      sq_nonneg (x ⟨3, 0⟩)]
  · nlinarith [sq_nonneg (x ⟨0, 0⟩), sq_nonneg (x ⟨1, 0⟩), sq_pos_of_ne_zero h2,
      sq_nonneg (x ⟨3, 0⟩)]
  · nlinarith [sq_nonneg (x ⟨0, 0⟩), sq_nonneg (x ⟨1, 0⟩), sq_nonneg (x ⟨2, 0⟩),
      sq_pos_of_ne_zero h3]

/-- Existence of interconnection-neutral edge supplies for the concrete nonzero-feedthrough star
network `example1Net`, certified by `acyclic_network_additive_lyapunov_fixedP_iff`. -/
theorem example1Net_exists_neutral_supplies :
    ∃ s : ∀ a b : Fin 4, QuadraticSupply (example1W b a) (example1W a b),
      (∀ i, (example1Net.nodeLTI i).IsStrictlyDissipative
        (example1Net.sumEdgeSupply i s) !![(1 : ℝ)]) ∧
      (∀ i j, example1Net.undirectedGraph.Adj i j → (s i j).IsNeutral (s j i)) :=
  (acyclic_network_additive_lyapunov_fixedP_iff example1Net example1Net_isAcyclic
    (Or.inl example1Net_hasFullRowRankC) example1Net_isWellPosed
    (fun _ ↦ (posDef_oneByOne_iff 1).2 one_pos)).1 example1Net_admitsAdditiveLyapunov

end StarExample

/-! ### 2. Numerical Three-Node DC-Grid Example -/

section DCGridExample

/-- Undirected edge relation for the three-node DC-grid path `0 - 1 - 2` (load 1, battery,
load 3). -/
abbrev dcGridEdge (i j : Fin 3) : Prop :=
  (i = 1 ∧ j ≠ 1) ∨ (j = 1 ∧ i ≠ 1)

/-- State dimension of each DC-grid node: `1` for loads `0, 2` and `2` for battery `1`. -/
abbrev dcGridXDim (i : Fin 3) : ℕ :=
  match i.val with
  | 1 => 2
  | _ => 1

/-- State index type of the DC-grid nodes: `Fin 1` for loads `0, 2` and `Fin 2` for battery `1`.
-/
abbrev dcGridX (i : Fin 3) : Type := Fin (dcGridXDim i)

/-- Interconnection signal dimension for each ordered pair of DC-grid nodes. -/
abbrev dcGridWDim (i j : Fin 3) : ℕ :=
  match i.val, j.val with
  | 0, 1 => 1
  | 1, 0 => 1
  | 1, 2 => 1
  | 2, 1 => 1
  | _, _ => 0

/-- Interconnection signal index type of the DC-grid: `Fin 1` on adjacent links, `Fin 0`
otherwise. -/
abbrev dcGridW (i j : Fin 3) : Type := Fin (dcGridWDim i j)

/-- Line resistance `R = 1 Ω` of the DC-grid. -/
noncomputable def dcR : ℝ := 1
/-- Line inductance `L = 10⁻³ H` of the DC-grid. -/
noncomputable def dcL : ℝ := 1 / 1000
/-- Battery capacitance constant `K = 10 F` of the DC-grid. -/
noncomputable def dcK : ℝ := 10
/-- Load 1 resistance `R_{L1} = 20 Ω` of the DC-grid. -/
noncomputable def dcRL1 : ℝ := 20
/-- Load 3 resistance `R_{L3} = 20 Ω` of the DC-grid. -/
noncomputable def dcRL3 : ℝ := 20
/-- Converter gain `d₁ = 0.3953` of load 1. -/
noncomputable def dcD1 : ℝ := 3953 / 10000
/-- Converter gain `d₂ = 0.1634` of the battery. -/
noncomputable def dcD2 : ℝ := 1634 / 10000
/-- Converter gain `d₃ = 0.7785` of load 3. -/
noncomputable def dcD3 : ℝ := 7785 / 10000

/-- Exact state-space dynamical network for the three-node DC-grid (`G₁`, `G₂`, `G₃`). -/
noncomputable def dcGridNet : DynamicalNetwork (Fin 3) dcGridX dcGridW where
  E := dcGridEdge
  loopless i h := by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1
  empty_of_not_adj i j h := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      first | (exfalso; apply h; left; decide) | exact Fin.isEmpty
  A i := match i with
    | ⟨0, _⟩ => !![-(dcR + dcD1⁻¹ ^ 2 * dcRL1) / dcL]
    | ⟨1, _⟩ => !![0, 1; -2 * dcD2⁻¹ ^ 2 / (dcK * dcL), -dcR / dcL]
    | ⟨2, _⟩ => !![-(dcR + 2 * dcD3⁻¹ ^ 2 * dcRL3) / dcL]
  B i j := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => !![(dcD1⁻¹ * dcD2⁻¹) / dcL]
    | ⟨1, _⟩, ⟨0, _⟩ => !![0; (dcD1⁻¹ * dcD2⁻¹) / dcL]
    | ⟨1, _⟩, ⟨2, _⟩ => !![0; (dcD2⁻¹ * dcD3⁻¹) / dcL]
    | ⟨2, _⟩, ⟨1, _⟩ => !![(dcD2⁻¹ * dcD3⁻¹) / dcL]
    | _, _ => 0
  C i j := match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => !![dcRL1]
    | ⟨1, _⟩, ⟨0, _⟩ => !![1 / dcK, 0]
    | ⟨1, _⟩, ⟨2, _⟩ => !![1 / dcK, 0]
    | ⟨2, _⟩, ⟨1, _⟩ => !![dcRL3]
    | _, _ => 0
  D _ _ := 0

/-- Adjacency characterization of `dcGridNet.undirectedGraph`. -/
theorem dcGridNet_undirectedGraph_adj (i j : Fin 3) :
    dcGridNet.undirectedGraph.Adj i j ↔ dcGridEdge i j := by
  simp only [DynamicalNetwork.undirectedGraph_adj, dcGridNet]
  exact ⟨fun h ↦ h.elim id fun h' ↦ h'.symm, Or.inl⟩

/-- Decidable adjacency for `dcGridNet.undirectedGraph`. -/
instance instDecidableRelDcGridNetAdj : DecidableRel dcGridNet.undirectedGraph.Adj :=
  fun i j ↦ decidable_of_iff (dcGridEdge i j) (dcGridNet_undirectedGraph_adj i j).symm

/-- Exact additive quadratic Lyapunov storage matrices `P₁, P₂, P₃` for the DC-grid. -/
noncomputable def dcGridP (i : Fin 3) : Matrix (dcGridX i) (dcGridX i) ℝ :=
  match i with
  | ⟨0, _⟩ => !![(33282 / 10000 : ℝ)]
  | ⟨1, _⟩ => !![(143127 / 10000 : ℝ), 261 / 10000; 261 / 10000, 69 / 10000]
  | ⟨2, _⟩ => !![(23523 / 10000 : ℝ)]

/-- Every local storage matrix `dcGridP i` of the DC-grid is symmetric positive definite. -/
theorem dcGridP_posDef : ∀ i : Fin 3, (dcGridP i).PosDef := by
  intro i
  fin_cases i
  · exact (posDef_oneByOne_iff (33282 / 10000)).2 (by norm_num)
  · exact posDef_twoByTwo_symm (by norm_num) (by norm_num)
  · exact (posDef_oneByOne_iff (23523 / 10000)).2 (by norm_num)

/-- Exact interconnection-neutral quadratic edge supply functions `s₁₂, s₂₁, s₂₃, s₃₂` for the
DC-grid. -/
noncomputable def dcGridSupply (i j : Fin 3) : QuadraticSupply (dcGridW j i) (dcGridW i j) :=
  match i, j with
  | ⟨0, _⟩, ⟨1, _⟩ =>
    ⟨!![47546 / 10], !![15435 / 10], !![-16376 / 10],
      by ext a b; fin_cases a; fin_cases b; rfl, by ext a b; fin_cases a; fin_cases b; rfl⟩
  | ⟨1, _⟩, ⟨0, _⟩ =>
    ⟨!![16376 / 10], !![-15435 / 10], !![-47546 / 10],
      by ext a b; fin_cases a; fin_cases b; rfl, by ext a b; fin_cases a; fin_cases b; rfl⟩
  | ⟨1, _⟩, ⟨2, _⟩ =>
    ⟨!![608], !![-5068 / 10], !![-22986 / 10],
      by ext a b; fin_cases a; fin_cases b; rfl, by ext a b; fin_cases a; fin_cases b; rfl⟩
  | ⟨2, _⟩, ⟨1, _⟩ =>
    ⟨!![22986 / 10], !![5068 / 10], !![-608],
      by ext a b; fin_cases a; fin_cases b; rfl, by ext a b; fin_cases a; fin_cases b; rfl⟩
  | _, _ => QuadraticSupply.zero

private lemma dcGridNet_A_0 : dcGridNet.A 0 = !![-(dcR + dcD1⁻¹ ^ 2 * dcRL1) / dcL] := rfl
private lemma dcGridNet_A_1 :
    dcGridNet.A 1 = !![0, 1; -2 * dcD2⁻¹ ^ 2 / (dcK * dcL), -dcR / dcL] := rfl
private lemma dcGridNet_A_2 : dcGridNet.A 2 = !![-(dcR + 2 * dcD3⁻¹ ^ 2 * dcRL3) / dcL] := rfl
private lemma dcGridNet_B_01 : dcGridNet.B 0 1 = !![(dcD1⁻¹ * dcD2⁻¹) / dcL] := rfl
private lemma dcGridNet_B_10 : dcGridNet.B 1 0 = !![0; (dcD1⁻¹ * dcD2⁻¹) / dcL] := rfl
private lemma dcGridNet_B_12 : dcGridNet.B 1 2 = !![0; (dcD2⁻¹ * dcD3⁻¹) / dcL] := rfl
private lemma dcGridNet_B_21 : dcGridNet.B 2 1 = !![(dcD2⁻¹ * dcD3⁻¹) / dcL] := rfl
private lemma dcGridNet_C_01 : dcGridNet.C 0 1 = !![dcRL1] := rfl
private lemma dcGridNet_C_10 : dcGridNet.C 1 0 = !![1 / dcK, 0] := rfl
private lemma dcGridNet_C_12 : dcGridNet.C 1 2 = !![1 / dcK, 0] := rfl
private lemma dcGridNet_C_21 : dcGridNet.C 2 1 = !![dcRL3] := rfl
private lemma dcGridP_0 : dcGridP 0 = !![(33282 / 10000 : ℝ)] := rfl
private lemma dcGridP_1 :
    dcGridP 1 = !![(143127 / 10000 : ℝ), 261 / 10000; 261 / 10000, 69 / 10000] := rfl
private lemma dcGridP_2 : dcGridP 2 = !![(23523 / 10000 : ℝ)] := rfl
private lemma dcGridSupply_01_Q : (dcGridSupply 0 1).Q = !![(47546 / 10 : ℝ)] := rfl
private lemma dcGridSupply_01_S : (dcGridSupply 0 1).S = !![(15435 / 10 : ℝ)] := rfl
private lemma dcGridSupply_01_R : (dcGridSupply 0 1).R = !![(-16376 / 10 : ℝ)] := rfl
private lemma dcGridSupply_10_Q : (dcGridSupply 1 0).Q = !![(16376 / 10 : ℝ)] := rfl
private lemma dcGridSupply_10_S : (dcGridSupply 1 0).S = !![(-15435 / 10 : ℝ)] := rfl
private lemma dcGridSupply_10_R : (dcGridSupply 1 0).R = !![(-47546 / 10 : ℝ)] := rfl
private lemma dcGridSupply_12_Q : (dcGridSupply 1 2).Q = !![(608 : ℝ)] := rfl
private lemma dcGridSupply_12_S : (dcGridSupply 1 2).S = !![(-5068 / 10 : ℝ)] := rfl
private lemma dcGridSupply_12_R : (dcGridSupply 1 2).R = !![(-22986 / 10 : ℝ)] := rfl
private lemma dcGridSupply_21_Q : (dcGridSupply 2 1).Q = !![(22986 / 10 : ℝ)] := rfl
private lemma dcGridSupply_21_S : (dcGridSupply 2 1).S = !![(5068 / 10 : ℝ)] := rfl
private lemma dcGridSupply_21_R : (dcGridSupply 2 1).R = !![(-608 : ℝ)] := rfl

/-- The undirected graph of `dcGridNet` is acyclic. -/
theorem dcGridNet_isAcyclic : dcGridNet.undirectedGraph.IsAcyclic :=
  isAcyclic_of_star 1 dcGridNet.undirectedGraph fun _ _ h ↦
    (dcGridNet_undirectedGraph_adj _ _).1 h

/-- The DC-grid has zero direct feed-through on every interconnection link. -/
theorem dcGridNet_hasZeroFeedthrough : dcGridNet.HasZeroFeedthrough := by
  rw [DynamicalNetwork.hasZeroFeedthrough_iff]
  intro _ _ _; rfl

/-- The stacked battery output matrix `C₂ = [1/K, 0; 1/K, 0]` of node `1` is rank-deficient
(non-surjective), so `dcGridNet` genuinely belongs to the zero-feedthrough case. -/
theorem dcGridNet_not_fullRowRankC : ¬ Function.Surjective (dcGridNet.nodeLTI 1).C.mulVec := by
  intro hsurj
  have h10 : dcGridNet.undirectedGraph.Adj 1 0 := by rw [dcGridNet_undirectedGraph_adj]; decide
  have h12 : dcGridNet.undirectedGraph.Adj 1 2 := by rw [dcGridNet_undirectedGraph_adj]; decide
  let y : (Σ j : {j // dcGridNet.undirectedGraph.Adj 1 j}, dcGridW 1 j.1) → ℝ :=
    fun p ↦ if p.1.1 = 0 then 1 else 0
  obtain ⟨x, hx⟩ := hsurj y
  have h0 := congrFun hx ⟨⟨0, h10⟩, (0 : Fin 1)⟩
  have h2 := congrFun hx ⟨⟨2, h12⟩, (0 : Fin 1)⟩
  have hc0 : ((dcGridNet.nodeLTI 1).C *ᵥ x) ⟨⟨0, h10⟩, (0 : Fin 1)⟩ = (1 / dcK) * x 0 := by
    simp only [Matrix.mulVec, dotProduct, DynamicalNetwork.nodeLTI_C_apply, dcGridNet_C_10]
    change ∑ k : Fin 2, !![1 / dcK, 0] 0 k * x k = _
    rw [Fin.sum_univ_two]; simp
  have hc2 : ((dcGridNet.nodeLTI 1).C *ᵥ x) ⟨⟨2, h12⟩, (0 : Fin 1)⟩ = (1 / dcK) * x 0 := by
    simp only [Matrix.mulVec, dotProduct, DynamicalNetwork.nodeLTI_C_apply, dcGridNet_C_12]
    change ∑ k : Fin 2, !![1 / dcK, 0] 0 k * x k = _
    rw [Fin.sum_univ_two]; simp
  rw [hc0] at h0; rw [hc2] at h2
  simp only [y, ↓reduceIte, Fin.reduceEq] at h0 h2
  linarith

/-- The DC-grid edge supply functions are pairwise interconnection neutral on all active links. -/
theorem dcGridSupply_neutral :
    ∀ i j : Fin 3, dcGridNet.undirectedGraph.Adj i j →
      (dcGridSupply i j).IsNeutral (dcGridSupply j i) := by
  intro i j hadj
  rw [QuadraticSupply.isNeutral_iff_blocks]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    simp only [dcGridNet_undirectedGraph_adj] at hadj <;>
    try (exfalso; revert hadj; decide)
  · refine ⟨?_, ?_, ?_⟩ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [dcGridSupply_01_Q, dcGridSupply_01_S, dcGridSupply_01_R,
        dcGridSupply_10_Q, dcGridSupply_10_S, dcGridSupply_10_R] <;> norm_num
  · refine ⟨?_, ?_, ?_⟩ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [dcGridSupply_01_Q, dcGridSupply_01_S, dcGridSupply_01_R,
        dcGridSupply_10_Q, dcGridSupply_10_S, dcGridSupply_10_R] <;> norm_num
  · refine ⟨?_, ?_, ?_⟩ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [dcGridSupply_12_Q, dcGridSupply_12_S, dcGridSupply_12_R,
        dcGridSupply_21_Q, dcGridSupply_21_S, dcGridSupply_21_R] <;> norm_num
  · refine ⟨?_, ?_, ?_⟩ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [dcGridSupply_12_Q, dcGridSupply_12_S, dcGridSupply_12_R,
        dcGridSupply_21_Q, dcGridSupply_21_S, dcGridSupply_21_R] <;> norm_num

/-- Every DC-grid edge supply function is output-nonpositive (`s_{ij}(0, w) ≤ 0`). -/
theorem dcGridSupply_outputNonpos : ∀ i j : Fin 3, (dcGridSupply i j).IsOutputNonpos := by
  intro i j
  rw [QuadraticSupply.isOutputNonpos_iff_forall]
  intro w
  rw [QuadraticSupply.eval_zero_left]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · simp [dotProduct, dcGridW, dcGridWDim]
  · rw [dcGridSupply_01_R]
    change ∑ k : Fin 1, w k * (∑ m : Fin 1, !![(-16376 / 10 : ℝ)] k m * w m) ≤ 0
    simp only [Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (w 0)]
  · simp [dotProduct, dcGridW, dcGridWDim]
  · rw [dcGridSupply_10_R]
    change ∑ k : Fin 1, w k * (∑ m : Fin 1, !![(-47546 / 10 : ℝ)] k m * w m) ≤ 0
    simp only [Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (w 0)]
  · simp [dotProduct, dcGridW, dcGridWDim]
  · rw [dcGridSupply_12_R]
    change ∑ k : Fin 1, w k * (∑ m : Fin 1, !![(-22986 / 10 : ℝ)] k m * w m) ≤ 0
    simp only [Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (w 0)]
  · simp [dotProduct, dcGridW, dcGridWDim]
  · rw [dcGridSupply_21_R]
    change ∑ k : Fin 1, w k * (∑ m : Fin 1, !![(-608 : ℝ)] k m * w m) ≤ 0
    simp only [Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (w 0)]
  · simp [dotProduct, dcGridW, dcGridWDim]

/-- Strict output negativity of the DC-grid node supplies at zero input: `s₁₂(0, u₁) < 0`,
`s₂₁(0, u₂) + s₂₃(0, u₂) < 0`, and `s₃₂(0, u₃) < 0` for all nonzero outputs. -/
theorem dcGridSupply_outputStrictNeg :
    (∀ u₁ : dcGridW 0 1 → ℝ, u₁ ≠ 0 → (dcGridSupply 0 1).eval 0 u₁ < 0) ∧
    (∀ u₂ : Fin 1 → ℝ, u₂ ≠ 0 →
      (dcGridSupply 1 0).eval 0 u₂ + (dcGridSupply 1 2).eval 0 u₂ < 0) ∧
    (∀ u₃ : dcGridW 2 1 → ℝ, u₃ ≠ 0 → (dcGridSupply 2 1).eval 0 u₃ < 0) := by
  refine ⟨fun u₁ hu₁ ↦ ?_, fun u₂ hu₂ ↦ ?_, fun u₃ hu₃ ↦ ?_⟩
  · have h0 : u₁ 0 ≠ 0 := fun h ↦ hu₁ (by ext i; fin_cases i; exact h)
    rw [QuadraticSupply.eval_zero_left, dcGridSupply_01_R]
    change ∑ k : Fin 1, u₁ k * (∑ m : Fin 1, !![(-16376 / 10 : ℝ)] k m * u₁ m) < 0
    simp only [Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
    nlinarith [sq_pos_of_ne_zero h0]
  · have h0 : u₂ 0 ≠ 0 := fun h ↦ hu₂ (by ext i; fin_cases i; exact h)
    rw [QuadraticSupply.eval_zero_left, QuadraticSupply.eval_zero_left, dcGridSupply_10_R,
      dcGridSupply_12_R]
    change (∑ k : Fin 1, u₂ k * (∑ m : Fin 1, !![(-47546 / 10 : ℝ)] k m * u₂ m)) +
      (∑ k : Fin 1, u₂ k * (∑ m : Fin 1, !![(-22986 / 10 : ℝ)] k m * u₂ m)) < 0
    simp only [Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
    nlinarith [sq_pos_of_ne_zero h0]
  · have h0 : u₃ 0 ≠ 0 := fun h ↦ hu₃ (by ext i; fin_cases i; exact h)
    rw [QuadraticSupply.eval_zero_left, dcGridSupply_21_R]
    change ∑ k : Fin 1, u₃ k * (∑ m : Fin 1, !![(-608 : ℝ)] k m * u₃ m) < 0
    simp only [Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
    nlinarith [sq_pos_of_ne_zero h0]

/-- All three DC-grid subsystems `G₁`, `G₂`, and `G₃` are strictly quadratically dissipative with
respect to their incident edge supplies `dcGridSupply` and storage matrices `dcGridP`. -/
theorem dcGridNet_nodeLTI_strictlyDissipative :
    ∀ i : Fin 3, (dcGridNet.nodeLTI i).IsStrictlyDissipative
      (dcGridNet.sumEdgeSupply i dcGridSupply) (dcGridP i) := by
  intro i
  rw [dcGridNet.isStrictlyDissipative_nodeLTI_iff i dcGridSupply (dcGridP i)]
  refine ⟨Matrix.isHermitian_iff_isSymm.1 (dcGridP_posDef i).1, ?_⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · intro x v hne
    have h01 : dcGridNet.undirectedGraph.Adj 0 1 := by rw [dcGridNet_undirectedGraph_adj]; decide
    have huniv : (Finset.univ : Finset {j : Fin 3 // dcGridNet.undirectedGraph.Adj 0 j}) =
        {⟨1, h01⟩} := by
      ext ⟨j, hj⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      rw [dcGridNet_undirectedGraph_adj] at hj
      fin_cases j <;> first | rfl | (exfalso; revert hj; decide)
    rw [huniv, Finset.sum_singleton, Finset.sum_singleton]
    dsimp only
    let v1 : dcGridW 1 0 → ℝ := v ⟨1, h01⟩
    set x0 : ℝ := x 0
    set u2 : ℝ := v1 0
    have hne' : x0 ≠ 0 ∨ u2 ≠ 0 := by
      rcases hne with hx | ⟨⟨j, hj⟩, hv⟩
      · left; intro h0; apply hx; ext a; fin_cases a; exact h0
      · have hj1 : j = 1 := by
          rw [dcGridNet_undirectedGraph_adj] at hj
          fin_cases j <;> first | rfl | (exfalso; revert hj; decide)
        subst hj1
        right; intro h0; apply hv; ext a
        change v1 a = 0
        fin_cases a; exact h0
    have hD01 : dcGridNet.D 0 1 = 0 := rfl
    have hdiff :
        (dcGridSupply 0 1).eval v1 (dcGridNet.C 0 1 *ᵥ x + dcGridNet.D 0 1 *ᵥ v1) -
          2 * (x ⬝ᵥ (dcGridP 0 *ᵥ (dcGridNet.A 0 *ᵥ x + dcGridNet.B 0 1 *ᵥ v1))) =
        ((-(16376 / 10 : ℝ)) * dcRL1 ^ 2 -
            2 * (33282 / 10000 : ℝ) * (-(dcR + dcD1⁻¹ ^ 2 * dcRL1) / dcL)) * x0 ^ 2 +
          2 * ((15435 / 10 : ℝ) * dcRL1 -
            (33282 / 10000 : ℝ) * ((dcD1⁻¹ * dcD2⁻¹) / dcL)) * x0 * u2 +
          (47546 / 10 : ℝ) * u2 ^ 2 := by
      rw [QuadraticSupply.eval_eq_quadratic, hD01, Matrix.zero_mulVec, add_zero, dcGridNet_A_0,
        dcGridNet_B_01, dcGridNet_C_01, dcGridP_0, dcGridSupply_01_Q, dcGridSupply_01_S,
        dcGridSupply_01_R]
      let x' : Fin 1 → ℝ := x
      let v1' : Fin 1 → ℝ := v1
      change v1' ⬝ᵥ (!![(47546 / 10 : ℝ)] *ᵥ v1') +
          2 * (v1' ⬝ᵥ (!![(15435 / 10 : ℝ)] *ᵥ (!![dcRL1] *ᵥ x'))) +
          (!![dcRL1] *ᵥ x') ⬝ᵥ (!![(-16376 / 10 : ℝ)] *ᵥ (!![dcRL1] *ᵥ x')) -
        2 * (x' ⬝ᵥ (!![(33282 / 10000 : ℝ)] *ᵥ
          (!![-(dcR + dcD1⁻¹ ^ 2 * dcRL1) / dcL] *ᵥ x' +
            !![(dcD1⁻¹ * dcD2⁻¹) / dcL] *ᵥ v1'))) = _
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.add_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, x', v1', x0, u2]
      ring
    have hpos :
        0 < ((-(16376 / 10 : ℝ)) * dcRL1 ^ 2 -
              2 * (33282 / 10000 : ℝ) * (-(dcR + dcD1⁻¹ ^ 2 * dcRL1) / dcL)) * x0 ^ 2 +
            2 * ((15435 / 10 : ℝ) * dcRL1 -
              (33282 / 10000 : ℝ) * ((dcD1⁻¹ * dcD2⁻¹) / dcL)) * x0 * u2 +
            (47546 / 10 : ℝ) * u2 ^ 2 :=
      quad2_pos (by norm_num [dcR, dcL, dcRL1, dcD1])
        (by norm_num [dcR, dcL, dcRL1, dcD1, dcD2]) hne'
    change 2 * (x ⬝ᵥ (dcGridP 0 *ᵥ (dcGridNet.A 0 *ᵥ x + dcGridNet.B 0 1 *ᵥ v1))) <
      (dcGridSupply 0 1).eval v1 (dcGridNet.C 0 1 *ᵥ x + dcGridNet.D 0 1 *ᵥ v1)
    linarith
  · intro x v hne
    have h10 : dcGridNet.undirectedGraph.Adj 1 0 := by rw [dcGridNet_undirectedGraph_adj]; decide
    have h12 : dcGridNet.undirectedGraph.Adj 1 2 := by rw [dcGridNet_undirectedGraph_adj]; decide
    have hne02 : (⟨0, h10⟩ : {j : Fin 3 // dcGridNet.undirectedGraph.Adj 1 j}) ≠ ⟨2, h12⟩ := by
      intro h; cases h
    have huniv : (Finset.univ : Finset {j : Fin 3 // dcGridNet.undirectedGraph.Adj 1 j}) =
        {⟨0, h10⟩, ⟨2, h12⟩} := by
      ext ⟨j, hj⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff]
      rw [dcGridNet_undirectedGraph_adj] at hj
      fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; revert hj; decide)
    rw [huniv, Finset.sum_pair hne02, Finset.sum_pair hne02]
    dsimp only
    let v0 : dcGridW 0 1 → ℝ := v ⟨0, h10⟩
    let v2 : dcGridW 2 1 → ℝ := v ⟨2, h12⟩
    set x0 : ℝ := x 0
    set x1 : ℝ := x 1
    set u1 : ℝ := v0 0
    set u3 : ℝ := v2 0
    have hne' : x0 ≠ 0 ∨ x1 ≠ 0 ∨ u1 ≠ 0 ∨ u3 ≠ 0 := by
      rcases hne with hx | ⟨⟨j, hj⟩, hv⟩
      · by_contra h; push Not at h
        exact hx (by ext a; fin_cases a <;> simp [x0, x1, h])
      · have hj' : j = 0 ∨ j = 2 := by
          rw [dcGridNet_undirectedGraph_adj] at hj
          fin_cases j <;>
            first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; revert hj; decide)
        rcases hj' with rfl | rfl
        · right; right; left; intro h0; apply hv; ext a
          change v0 a = 0; fin_cases a; exact h0
        · right; right; right; intro h0; apply hv; ext a
          change v2 a = 0; fin_cases a; exact h0
    set p00 : ℝ := 143127 / 10000
    set p01 : ℝ := 261 / 10000
    set p11 : ℝ := 69 / 10000
    set a21 : ℝ := -2 * dcD2⁻¹ ^ 2 / (dcK * dcL)
    set a22 : ℝ := -dcR / dcL
    set b1 : ℝ := (dcD1⁻¹ * dcD2⁻¹) / dcL
    set b3 : ℝ := (dcD2⁻¹ * dcD3⁻¹) / dcL
    set q1 : ℝ := 16376 / 10
    set q3 : ℝ := 608
    set α0 : ℝ := (-15435 / 10 : ℝ) / dcK - p01 * b1
    set α1 : ℝ := -(p11 * b1)
    set β0 : ℝ := (-5068 / 10 : ℝ) / dcK - p01 * b3
    set β1 : ℝ := -(p11 * b3)
    set n00 : ℝ := ((-47546 / 10 : ℝ) + (-22986 / 10 : ℝ)) / dcK ^ 2 - 2 * p01 * a21
    set n01 : ℝ := -(p00 + p11 * a21 + p01 * a22)
    set n11 : ℝ := -(2 * (p01 + p11 * a22))
    have hD10 : dcGridNet.D 1 0 = 0 := rfl
    have hD12 : dcGridNet.D 1 2 = 0 := rfl
    have hdiff :
        ((dcGridSupply 1 0).eval v0 (dcGridNet.C 1 0 *ᵥ x + dcGridNet.D 1 0 *ᵥ v0) +
          (dcGridSupply 1 2).eval v2 (dcGridNet.C 1 2 *ᵥ x + dcGridNet.D 1 2 *ᵥ v2)) -
          2 * (x ⬝ᵥ (dcGridP 1 *ᵥ (dcGridNet.A 1 *ᵥ x +
            (dcGridNet.B 1 0 *ᵥ v0 + dcGridNet.B 1 2 *ᵥ v2)))) =
        q1 * u1 ^ 2 + q3 * u3 ^ 2 + 2 * (α0 * x0 + α1 * x1) * u1 +
          2 * (β0 * x0 + β1 * x1) * u3 + n00 * x0 ^ 2 + 2 * n01 * x0 * x1 + n11 * x1 ^ 2 := by
      rw [QuadraticSupply.eval_eq_quadratic, QuadraticSupply.eval_eq_quadratic, hD10, hD12,
        Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, add_zero, dcGridNet_A_1,
        dcGridNet_B_10, dcGridNet_B_12, dcGridNet_C_10, dcGridNet_C_12, dcGridP_1,
        dcGridSupply_10_Q, dcGridSupply_10_S, dcGridSupply_10_R,
        dcGridSupply_12_Q, dcGridSupply_12_S, dcGridSupply_12_R]
      let x' : Fin 2 → ℝ := x
      let v0' : Fin 1 → ℝ := v0
      let v2' : Fin 1 → ℝ := v2
      change (v0' ⬝ᵥ (!![(16376 / 10 : ℝ)] *ᵥ v0') +
            2 * (v0' ⬝ᵥ (!![(-15435 / 10 : ℝ)] *ᵥ (!![1 / dcK, 0] *ᵥ x'))) +
            (!![1 / dcK, 0] *ᵥ x') ⬝ᵥ (!![(-47546 / 10 : ℝ)] *ᵥ (!![1 / dcK, 0] *ᵥ x')) +
          (v2' ⬝ᵥ (!![(608 : ℝ)] *ᵥ v2') +
            2 * (v2' ⬝ᵥ (!![(-5068 / 10 : ℝ)] *ᵥ (!![1 / dcK, 0] *ᵥ x'))) +
            (!![1 / dcK, 0] *ᵥ x') ⬝ᵥ (!![(-22986 / 10 : ℝ)] *ᵥ (!![1 / dcK, 0] *ᵥ x')))) -
        2 * (x' ⬝ᵥ (!![(143127 / 10000 : ℝ), 261 / 10000; 261 / 10000, 69 / 10000] *ᵥ
          (!![0, 1; -2 * dcD2⁻¹ ^ 2 / (dcK * dcL), -dcR / dcL] *ᵥ x' +
            (!![0; (dcD1⁻¹ * dcD2⁻¹) / dcL] *ᵥ v0' +
              !![0; (dcD2⁻¹ * dcD3⁻¹) / dcL] *ᵥ v2')))) = _
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.sum_univ_two, Pi.add_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, x', v0', v2', x0, x1, u1, u3, p00, p01, p11, a21, a22, b1, b3,
        q1, q3, α0, α1, β0, β1, n00, n01, n11]
      ring
    have hpos :
        0 < q1 * u1 ^ 2 + q3 * u3 ^ 2 + 2 * (α0 * x0 + α1 * x1) * u1 +
          2 * (β0 * x0 + β1 * x1) * u3 + n00 * x0 ^ 2 + 2 * n01 * x0 * x1 + n11 * x1 ^ 2 :=
      quad4_schur_pos (by norm_num [q1]) (by norm_num [q3])
        (by norm_num [n00, α0, β0, q1, q3, p01, a21, b1, b3, dcK, dcL, dcD1, dcD2, dcD3])
        (by norm_num [n00, n01, n11, α0, α1, β0, β1, q1, q3, p00, p01, p11, a21, a22, b1, b3,
          dcR, dcK, dcL, dcD1, dcD2, dcD3])
        hne'
    change 2 * (x ⬝ᵥ (dcGridP 1 *ᵥ (dcGridNet.A 1 *ᵥ x +
        (dcGridNet.B 1 0 *ᵥ v0 + dcGridNet.B 1 2 *ᵥ v2)))) <
      (dcGridSupply 1 0).eval v0 (dcGridNet.C 1 0 *ᵥ x + dcGridNet.D 1 0 *ᵥ v0) +
        (dcGridSupply 1 2).eval v2 (dcGridNet.C 1 2 *ᵥ x + dcGridNet.D 1 2 *ᵥ v2)
    linarith
  · intro x v hne
    have h21 : dcGridNet.undirectedGraph.Adj 2 1 := by rw [dcGridNet_undirectedGraph_adj]; decide
    have huniv : (Finset.univ : Finset {j : Fin 3 // dcGridNet.undirectedGraph.Adj 2 j}) =
        {⟨1, h21⟩} := by
      ext ⟨j, hj⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      rw [dcGridNet_undirectedGraph_adj] at hj
      fin_cases j <;> first | rfl | (exfalso; revert hj; decide)
    rw [huniv, Finset.sum_singleton, Finset.sum_singleton]
    dsimp only
    let v1 : dcGridW 1 2 → ℝ := v ⟨1, h21⟩
    set x0 : ℝ := x 0
    set u2 : ℝ := v1 0
    have hne' : x0 ≠ 0 ∨ u2 ≠ 0 := by
      rcases hne with hx | ⟨⟨j, hj⟩, hv⟩
      · left; intro h0; apply hx; ext a; fin_cases a; exact h0
      · have hj1 : j = 1 := by
          rw [dcGridNet_undirectedGraph_adj] at hj
          fin_cases j <;> first | rfl | (exfalso; revert hj; decide)
        subst hj1
        right; intro h0; apply hv; ext a
        change v1 a = 0
        fin_cases a; exact h0
    have hD21 : dcGridNet.D 2 1 = 0 := rfl
    have hdiff :
        (dcGridSupply 2 1).eval v1 (dcGridNet.C 2 1 *ᵥ x + dcGridNet.D 2 1 *ᵥ v1) -
          2 * (x ⬝ᵥ (dcGridP 2 *ᵥ (dcGridNet.A 2 *ᵥ x + dcGridNet.B 2 1 *ᵥ v1))) =
        ((-608 : ℝ) * dcRL3 ^ 2 -
            2 * (23523 / 10000 : ℝ) * (-(dcR + 2 * dcD3⁻¹ ^ 2 * dcRL3) / dcL)) * x0 ^ 2 +
          2 * ((5068 / 10 : ℝ) * dcRL3 -
            (23523 / 10000 : ℝ) * ((dcD2⁻¹ * dcD3⁻¹) / dcL)) * x0 * u2 +
          (22986 / 10 : ℝ) * u2 ^ 2 := by
      rw [QuadraticSupply.eval_eq_quadratic, hD21, Matrix.zero_mulVec, add_zero, dcGridNet_A_2,
        dcGridNet_B_21, dcGridNet_C_21, dcGridP_2, dcGridSupply_21_Q, dcGridSupply_21_S,
        dcGridSupply_21_R]
      let x' : Fin 1 → ℝ := x
      let v1' : Fin 1 → ℝ := v1
      change v1' ⬝ᵥ (!![(22986 / 10 : ℝ)] *ᵥ v1') +
          2 * (v1' ⬝ᵥ (!![(5068 / 10 : ℝ)] *ᵥ (!![dcRL3] *ᵥ x'))) +
          (!![dcRL3] *ᵥ x') ⬝ᵥ (!![(-608 : ℝ)] *ᵥ (!![dcRL3] *ᵥ x')) -
        2 * (x' ⬝ᵥ (!![(23523 / 10000 : ℝ)] *ᵥ
          (!![-(dcR + 2 * dcD3⁻¹ ^ 2 * dcRL3) / dcL] *ᵥ x' +
            !![(dcD2⁻¹ * dcD3⁻¹) / dcL] *ᵥ v1'))) = _
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.add_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, x', v1', x0, u2]
      ring
    have hpos :
        0 < ((-608 : ℝ) * dcRL3 ^ 2 -
              2 * (23523 / 10000 : ℝ) * (-(dcR + 2 * dcD3⁻¹ ^ 2 * dcRL3) / dcL)) * x0 ^ 2 +
            2 * ((5068 / 10 : ℝ) * dcRL3 -
              (23523 / 10000 : ℝ) * ((dcD2⁻¹ * dcD3⁻¹) / dcL)) * x0 * u2 +
            (22986 / 10 : ℝ) * u2 ^ 2 :=
      quad2_pos (by norm_num [dcR, dcL, dcRL3, dcD3])
        (by norm_num [dcR, dcL, dcRL3, dcD2, dcD3]) hne'
    change 2 * (x ⬝ᵥ (dcGridP 2 *ᵥ (dcGridNet.A 2 *ᵥ x + dcGridNet.B 2 1 *ᵥ v1))) <
      (dcGridSupply 2 1).eval v1 (dcGridNet.C 2 1 *ᵥ x + dcGridNet.D 2 1 *ᵥ v1)
    linarith

/-- The three-node DC-grid admits the additive quadratic Lyapunov function `dcGridP`. -/
theorem dcGridNet_admitsAdditiveLyapunov : dcGridNet.AdmitsAdditiveLyapunovWith dcGridP :=
  OpenDynamicalNetwork.DynamicalNetwork.admitsAdditiveLyapunovWith_of_neutral_supplies
    dcGridNet (DynamicalNetwork.IsWellPosed.of_hasZeroFeedthrough dcGridNet
      dcGridNet_hasZeroFeedthrough)
    dcGridP_posDef dcGridNet_nodeLTI_strictlyDissipative dcGridSupply_neutral

/-- The closed-loop state matrix of the three-node DC-grid is Hurwitz stable. -/
theorem dcGridNet_isHurwitzStable : dcGridNet.closedLoopMatrix.IsHurwitzStable :=
  dcGridNet_admitsAdditiveLyapunov.admitsQuadraticLyapunov.isHurwitzStable

/-- Removing link `{0, 1}` (between load 1 and the battery) preserves the additive quadratic
Lyapunov function `dcGridP` and Hurwitz stability of the DC-grid. -/
theorem dcGridNet_removeEdge_01_stable :
    (dcGridNet.removeEdge 0 1).AdmitsAdditiveLyapunovWith dcGridP ∧
    (dcGridNet.removeEdge 0 1).closedLoopMatrix.IsHurwitzStable :=
  (acyclic_network_robust_edge_removal dcGridNet dcGridNet_isAcyclic
    dcGridNet_hasZeroFeedthrough dcGridNet_admitsAdditiveLyapunov
    (by rw [dcGridNet_undirectedGraph_adj]; decide)).1

/-- Removing link `{1, 2}` (between the battery and load 3) preserves the additive quadratic
Lyapunov function `dcGridP` and Hurwitz stability of the DC-grid. -/
theorem dcGridNet_removeEdge_12_stable :
    (dcGridNet.removeEdge 1 2).AdmitsAdditiveLyapunovWith dcGridP ∧
    (dcGridNet.removeEdge 1 2).closedLoopMatrix.IsHurwitzStable :=
  (acyclic_network_robust_edge_removal dcGridNet dcGridNet_isAcyclic
    dcGridNet_hasZeroFeedthrough dcGridNet_admitsAdditiveLyapunov
    (by rw [dcGridNet_undirectedGraph_adj]; decide)).1

end DCGridExample

/-! ### 3. Additional Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete first open two-port LTI subsystem with nonzero interconnection feed-through
`D₁ = [[1/2]]`, full-row-rank `C₁ = [[1]]`, and nontrivial exogenous matrices `E, F, K, L`. -/
noncomputable def twoSysWitness₁ : TwoPortLTI (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) where
  A := !![(-4 : ℝ)]
  B := !![(1 / 2 : ℝ)]
  E := !![(1 : ℝ)]
  C := !![(1 : ℝ)]
  D := !![(1 / 2 : ℝ)]
  F := !![(1 : ℝ)]
  K := !![(1 / 2 : ℝ)]
  L := !![(1 / 2 : ℝ)]

/-- Concrete second open two-port LTI subsystem with nonzero interconnection feed-through
`D₂ = [[1/2]]`, full-row-rank `C₂ = [[1]]`, and nontrivial exogenous matrices `E, F, K, L`. -/
noncomputable def twoSysWitness₂ : TwoPortLTI (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) where
  A := !![(-4 : ℝ)]
  B := !![(1 / 2 : ℝ)]
  E := !![(1 : ℝ)]
  C := !![(1 : ℝ)]
  D := !![(1 / 2 : ℝ)]
  F := !![(1 : ℝ)]
  K := !![(1 / 2 : ℝ)]
  L := !![(1 / 2 : ℝ)]

/-- Concrete `L₂`-gain external quadratic supply `s_ext(d, z) = 4 d² - z²`. -/
def twoSysExtSupply : QuadraticSupply (Fin 1) (Fin 1) where
  Q := !![(4 : ℝ)]
  S := !![(0 : ℝ)]
  R := !![(-1 : ℝ)]
  hQ := by ext a b; fin_cases a; fin_cases b; rfl
  hR := by ext a b; fin_cases a; fin_cases b; rfl

/-- The two-port witness pair has a well-posed nonzero algebraic loop
(`1 - (1/2)*(1/2) = 3/4`). -/
theorem twoSysWitness_isWellPosed : IsWellPosedPair twoSysWitness₁ twoSysWitness₂ := by
  rw [isWellPosedPair_iff]
  apply isUnit_oneByOne_of_ne_zero
  simp [twoSysWitness₁, twoSysWitness₂]
  norm_num

/-- Both witness subsystems have nonzero interconnection feed-through matrices. -/
theorem twoSysWitness_D_ne_zero : twoSysWitness₁.D ≠ 0 ∧ twoSysWitness₂.D ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrFun (congrFun h 0) 0; simp [twoSysWitness₁] at h0
  · have h0 := congrFun (congrFun h 0) 0; simp [twoSysWitness₂] at h0

/-- Both witness subsystems have surjective interconnection output maps `Cᵢ.mulVec`. -/
theorem twoSysWitness_C_surjective :
    Function.Surjective twoSysWitness₁.C.mulVec ∧
      Function.Surjective twoSysWitness₂.C.mulVec := by
  refine ⟨fun y ↦ ⟨y, ?_⟩, fun y ↦ ⟨y, ?_⟩⟩ <;>
    (ext i; fin_cases i; simp [twoSysWitness₁, twoSysWitness₂, Matrix.mulVec, dotProduct])

/-- The interconnected open witness `interconnectTwo twoSysWitness₁ twoSysWitness₂` is strictly
dissipative with respect to the additive external supply
`twoSysExtSupply.directSum twoSysExtSupply` and unit block-diagonal storage `diag(1, 1)`. -/
theorem twoSysWitness_interconnect_strictlyDissipative :
    (interconnectTwo twoSysWitness₁ twoSysWitness₂).IsStrictlyDissipative
      (twoSysExtSupply.directSum twoSysExtSupply)
      (Matrix.fromBlocks !![(1 : ℝ)] 0 0 !![(1 : ℝ)]) := by
  rw [LTISystem.isStrictlyDissipative_iff]
  have hP : (Matrix.fromBlocks (!![(1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) 0 0 !![(1 : ℝ)]) = 1 := by
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp
  refine ⟨by rw [hP]; exact Matrix.isSymm_one, fun x d hxd ↦ ?_⟩
  let x₁ : Fin 1 → ℝ := x ∘ Sum.inl
  let x₂ : Fin 1 → ℝ := x ∘ Sum.inr
  let d₁ : Fin 1 → ℝ := d ∘ Sum.inl
  let d₂ : Fin 1 → ℝ := d ∘ Sum.inr
  have hx_eq : Sum.elim x₁ x₂ = x := by ext (i | i) <;> rfl
  have hd_eq : Sum.elim d₁ d₂ = d := by ext (i | i) <;> rfl
  let w₁ : Fin 1 → ℝ := fun _ ↦ (4 / 3 : ℝ) * x₁ 0 + (2 / 3 : ℝ) * x₂ 0
  let w₂ : Fin 1 → ℝ := fun _ ↦ (4 / 3 : ℝ) * x₂ 0 + (2 / 3 : ℝ) * x₁ 0
  have hw₁ : w₁ = twoSysWitness₁.C *ᵥ x₁ + twoSysWitness₁.D *ᵥ w₂ := by
    ext i; fin_cases i
    simp only [w₁, w₂, twoSysWitness₁, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]; ring
  have hw₂ : w₂ = twoSysWitness₂.C *ᵥ x₂ + twoSysWitness₂.D *ᵥ w₁ := by
    ext i; fin_cases i
    simp only [w₁, w₂, twoSysWitness₂, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]; ring
  obtain ⟨hAB, hCD⟩ :=
    (interconnectTwo_signals_unique twoSysWitness_isWellPosed x₁ x₂).2 w₂ w₁ w₁ w₂ hw₁ hw₂ rfl rfl
      d₁ d₂
  rw [← hx_eq, ← hd_eq, hP, Matrix.one_mulVec, hAB, hCD, QuadraticSupply.directSum_eval,
    QuadraticSupply.eval_eq_quadratic, QuadraticSupply.eval_eq_quadratic]
  set a₁ : ℝ := x₁ 0; set a₂ : ℝ := x₂ 0; set b₁ : ℝ := d₁ 0; set b₂ : ℝ := d₂ 0
  have hne : a₁ ≠ 0 ∨ a₂ ≠ 0 ∨ b₁ ≠ 0 ∨ b₂ ≠ 0 := by
    by_contra hall; push Not at hall; rcases hall with ⟨ha₁, ha₂, hb₁, hb₂⟩
    rcases hxd with hx0 | hd0
    · apply hx0; ext (i | i) <;> fin_cases i
      · exact ha₁
      · exact ha₂
    · apply hd0; ext (i | i) <;> fin_cases i
      · exact hb₁
      · exact hb₂
  set u : ℝ := a₁ + a₂; set v : ℝ := a₁ - a₂; set p : ℝ := b₁ + b₂; set q : ℝ := b₁ - b₂
  have hlhs :
      2 * (Sum.elim x₁ x₂ ⬝ᵥ Sum.elim
        (twoSysWitness₁.A *ᵥ x₁ + twoSysWitness₁.B *ᵥ w₂ + twoSysWitness₁.E *ᵥ d₁)
        (twoSysWitness₂.A *ᵥ x₂ + twoSysWitness₂.B *ᵥ w₁ + twoSysWitness₂.E *ᵥ d₂)) =
      2 * (a₁ * (-4 * a₁ + (1 / 2) * ((4 / 3) * a₂ + (2 / 3) * a₁) + b₁) +
        a₂ * (-4 * a₂ + (1 / 2) * ((4 / 3) * a₁ + (2 / 3) * a₂) + b₂)) := by
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_one,
      Pi.add_apply, Matrix.mulVec, twoSysWitness₁, twoSysWitness₂, w₁, w₂, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, a₁, a₂, b₁, b₂]; ring
  have hrhs :
      (d₁ ⬝ᵥ (twoSysExtSupply.Q *ᵥ d₁) +
        2 * (d₁ ⬝ᵥ (twoSysExtSupply.S *ᵥ
          (twoSysWitness₁.F *ᵥ x₁ + twoSysWitness₁.K *ᵥ w₂ + twoSysWitness₁.L *ᵥ d₁))) +
        (twoSysWitness₁.F *ᵥ x₁ + twoSysWitness₁.K *ᵥ w₂ + twoSysWitness₁.L *ᵥ d₁) ⬝ᵥ
          (twoSysExtSupply.R *ᵥ
            (twoSysWitness₁.F *ᵥ x₁ + twoSysWitness₁.K *ᵥ w₂ + twoSysWitness₁.L *ᵥ d₁))) +
      (d₂ ⬝ᵥ (twoSysExtSupply.Q *ᵥ d₂) +
        2 * (d₂ ⬝ᵥ (twoSysExtSupply.S *ᵥ
          (twoSysWitness₂.F *ᵥ x₂ + twoSysWitness₂.K *ᵥ w₁ + twoSysWitness₂.L *ᵥ d₂))) +
        (twoSysWitness₂.F *ᵥ x₂ + twoSysWitness₂.K *ᵥ w₁ + twoSysWitness₂.L *ᵥ d₂) ⬝ᵥ
          (twoSysExtSupply.R *ᵥ
            (twoSysWitness₂.F *ᵥ x₂ + twoSysWitness₂.K *ᵥ w₁ + twoSysWitness₂.L *ᵥ d₂))) =
      4 * b₁ ^ 2 - ((4 / 3) * a₁ + (2 / 3) * a₂ + (1 / 2) * b₁) ^ 2 +
        (4 * b₂ ^ 2 - ((4 / 3) * a₂ + (2 / 3) * a₁ + (1 / 2) * b₂) ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.add_apply, twoSysWitness₁,
      twoSysWitness₂, twoSysExtSupply, w₁, w₂, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, a₁, a₂, b₁, b₂]; ring
  rw [hlhs, hrhs]
  have hsos :
      (4 * b₁ ^ 2 - ((4 / 3) * a₁ + (2 / 3) * a₂ + (1 / 2) * b₁) ^ 2 +
        (4 * b₂ ^ 2 - ((4 / 3) * a₂ + (2 / 3) * a₁ + (1 / 2) * b₂) ^ 2)) -
      2 * (a₁ * (-4 * a₁ + (1 / 2) * ((4 / 3) * a₂ + (2 / 3) * a₁) + b₁) +
        a₂ * (-4 * a₂ + (1 / 2) * ((4 / 3) * a₁ + (2 / 3) * a₂) + b₂)) =
      (u - p) ^ 2 + (7 / 8 : ℝ) * p ^ 2 + (2 * v - q / 3) ^ 2 +
        (1 / 9 : ℝ) * v ^ 2 + (127 / 72 : ℝ) * q ^ 2 := by
    dsimp only [u, v, p, q]; ring
  have hne_uvpq : u - p ≠ 0 ∨ p ≠ 0 ∨ v ≠ 0 ∨ q ≠ 0 := by
    by_contra hall; push Not at hall; rcases hall with ⟨h1, h2, h3, h4⟩
    dsimp only [u, v, p, q] at h1 h2 h3 h4
    rcases hne with ha₁ | ha₂ | hb₁ | hb₂
    · exact ha₁ (by linarith)
    · exact ha₂ (by linarith)
    · exact hb₁ (by linarith)
    · exact hb₂ (by linarith)
  have hpos := sos5_pos hne_uvpq
  linarith

/-- Open two-system separation witness with genuinely nonzero algebraic loops, applying
`open_separation_theorem` to `twoSysWitness₁` and `twoSysWitness₂`. -/
theorem twoSysWitness_open_separation :
    ∃ (s₁_int s₂_int : QuadraticSupply (Fin 1) (Fin 1)),
      s₁_int.IsNeutral s₂_int ∧
      twoSysWitness₁.toLTISystem.IsStrictlyDissipative
        (s₁_int.directSum twoSysExtSupply) !![(1 : ℝ)] ∧
      twoSysWitness₂.toLTISystem.IsStrictlyDissipative
        (s₂_int.directSum twoSysExtSupply) !![(1 : ℝ)] :=
  open_separation_theorem twoSysWitness₁ twoSysWitness₂ twoSysWitness_C_surjective.1
    twoSysWitness_C_surjective.2 twoSysWitness_isWellPosed twoSysExtSupply twoSysExtSupply
    !![(1 : ℝ)] !![(1 : ℝ)] twoSysWitness_interconnect_strictlyDissipative

/-- Signal dimension for each ordered pair of vertices in the complete triangle network `K₃`. -/
abbrev triangleDim (i j : Fin 3) : ℕ :=
  match i.val, j.val with
  | 0, 0 => 0
  | 1, 1 => 0
  | 2, 2 => 0
  | _, _ => 1

/-- Signal index type for the complete three-node triangle network: `Fin 1` on distinct pairs and
`Fin 0` on the diagonal. -/
abbrev triangleW (i j : Fin 3) : Type := Fin (triangleDim i j)

/-- Concrete cyclic three-node complete-graph (`K₃`) dynamical network with zero feed-through and
symmetric coupling. -/
noncomputable def triangleNet : DynamicalNetwork (Fin 3) (fun _ ↦ Fin 1) triangleW where
  E i j := i ≠ j
  loopless _ h := h rfl
  empty_of_not_adj i j h := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      first | (exfalso; apply h; left; decide) | exact Fin.isEmpty
  A _ := !![(-4 : ℝ)]
  B _ _ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  C _ _ := Matrix.of fun _ _ ↦ (1 : ℝ)
  D _ _ := 0

/-- Adjacency characterization of `triangleNet.undirectedGraph`. -/
theorem triangleNet_undirectedGraph_adj (i j : Fin 3) :
    triangleNet.undirectedGraph.Adj i j ↔ i ≠ j := by
  simp only [DynamicalNetwork.undirectedGraph_adj, triangleNet]
  exact ⟨fun h ↦ h.elim id Ne.symm, Or.inl⟩

/-- Decidable adjacency for `triangleNet.undirectedGraph`. -/
instance instDecidableRelTriangleNetAdj : DecidableRel triangleNet.undirectedGraph.Adj :=
  fun i j ↦ decidable_of_iff (i ≠ j) (triangleNet_undirectedGraph_adj i j).symm

/-- The complete triangle network `triangleNet` is cyclic (contains the 3-cycle
`0 - 1 - 2 - 0`). -/
theorem triangleNet_not_isAcyclic : ¬ triangleNet.undirectedGraph.IsAcyclic := by
  intro hacyc
  have h01 : triangleNet.undirectedGraph.Adj 0 1 := by
    rw [triangleNet_undirectedGraph_adj]; decide
  have h12 : triangleNet.undirectedGraph.Adj 1 2 := by
    rw [triangleNet_undirectedGraph_adj]; decide
  have h20 : triangleNet.undirectedGraph.Adj 2 0 := by
    rw [triangleNet_undirectedGraph_adj]; decide
  let c : triangleNet.undirectedGraph.Walk 0 0 :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil))
  have hc : c.IsCycle :=
    { edges_nodup := by simp [c]
      ne_nil := by simp [c]
      support_nodup := by simp [c] }
  exact hacyc c hc

/-- The triangle network `triangleNet` has zero direct feed-through. -/
theorem triangleNet_hasZeroFeedthrough : triangleNet.HasZeroFeedthrough := by
  rw [DynamicalNetwork.hasZeroFeedthrough_iff]
  intro _ _ _; rfl

/-- The cyclic triangle network `triangleNet` admits the additive quadratic Lyapunov function with
unit local storage matrices `P_i = [[1]]`. -/
theorem triangleNet_admitsAdditiveLyapunov :
    triangleNet.AdmitsAdditiveLyapunovWith (fun _ ↦ !![(1 : ℝ)]) := by
  rw [DynamicalNetwork.admitsAdditiveLyapunovWith_iff_quadratic,
    admitsQuadraticLyapunov_iff_forall_dot_lt_zero, posDef_blockDiagonal'_iff]
  refine ⟨fun _ ↦ (posDef_oneByOne_iff 1).2 one_pos, fun x hx ↦ ?_⟩
  rw [triangleNet.closedLoopMatrix_of_zero_D triangleNet_hasZeroFeedthrough]
  have hP1 : Matrix.blockDiagonal' (fun _ : Fin 3 ↦ !![(1 : ℝ)]) = 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩; fin_cases a; fin_cases b
    by_cases hij : i = j
    · subst hij; simp [Matrix.blockDiagonal'_apply]
    · simp [Matrix.blockDiagonal'_apply, hij]
  rw [hP1, Matrix.one_mulVec]
  have hBC (i k : Fin 3) : (triangleNet.B i k * triangleNet.C k i) 0 0 =
      if i = k then 0 else (1 / 2 : ℝ) := by
    fin_cases i <;> fin_cases k <;> simp [triangleNet, Matrix.mul_apply, triangleDim]
  have hrow (i : Fin 3) :
      ((Matrix.blockDiagonal' triangleNet.A +
        Matrix.of fun (p q : Σ r : Fin 3, Fin 1) ↦
          (triangleNet.B p.1 q.1 * triangleNet.C q.1 p.1) p.2 q.2) *ᵥ x) ⟨i, 0⟩ =
      -4 * x ⟨i, 0⟩ + ∑ k : Fin 3, (if i = k then 0 else (1 / 2 : ℝ)) * x ⟨k, 0⟩ := by
    rw [Matrix.add_mulVec, Pi.add_apply]
    congr 1
    · simp only [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma,
        Fin.sum_univ_one, Matrix.blockDiagonal'_apply]
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · simp [triangleNet, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
      · intro j _ hji
        rw [dite_eq_right_iff.mpr fun h ↦ absurd h.symm hji, zero_mul]
    · simp only [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma,
        Fin.sum_univ_one, Matrix.of_apply, hBC]
  have hdot :
      x ⬝ᵥ ((Matrix.blockDiagonal' triangleNet.A +
        Matrix.of fun (p q : Σ r : Fin 3, Fin 1) ↦
          (triangleNet.B p.1 q.1 * triangleNet.C q.1 p.1) p.2 q.2) *ᵥ x) =
      -4 * (x ⟨0, 0⟩ ^ 2 + x ⟨1, 0⟩ ^ 2 + x ⟨2, 0⟩ ^ 2) +
        (x ⟨0, 0⟩ * x ⟨1, 0⟩ + x ⟨1, 0⟩ * x ⟨2, 0⟩ + x ⟨2, 0⟩ * x ⟨0, 0⟩) := by
    simp only [dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.sum_univ_one,
      Fin.sum_univ_three, hrow]
    simp only [Fin.reduceEq, ↓reduceIte, zero_mul, zero_add, add_zero]
    ring
  rw [hdot]
  have hne : x ⟨0, 0⟩ ≠ 0 ∨ x ⟨1, 0⟩ ≠ 0 ∨ x ⟨2, 0⟩ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hx (by ext ⟨i, a⟩; fin_cases i <;> fin_cases a <;> simp [hall])
  clear hP1 hBC hrow hdot
  have hsq01 : 0 ≤ (x ⟨0, 0⟩ - x ⟨1, 0⟩) ^ 2 := sq_nonneg _
  have hsq12 : 0 ≤ (x ⟨1, 0⟩ - x ⟨2, 0⟩) ^ 2 := sq_nonneg _
  have hsq20 : 0 ≤ (x ⟨2, 0⟩ - x ⟨0, 0⟩) ^ 2 := sq_nonneg _
  rcases hne with h0 | h1 | h2
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x ⟨1, 0⟩), sq_nonneg (x ⟨2, 0⟩)]
  · nlinarith [sq_nonneg (x ⟨0, 0⟩), sq_pos_of_ne_zero h1, sq_nonneg (x ⟨2, 0⟩)]
  · nlinarith [sq_nonneg (x ⟨0, 0⟩), sq_nonneg (x ⟨1, 0⟩), sq_pos_of_ne_zero h2]

/-- Single-node separation across the bundled cut `{i}` versus `Fin 3 \ {i}` in the cyclic
triangle network `triangleNet`. -/
theorem triangleNet_single_node_separation (i : Fin 3) :
    ∃ (s₁ : QuadraticSupply (CutPort₂₁ triangleNet {i}) (CutPort₁₂ triangleNet {i}))
      (s₂ : QuadraticSupply (CutPort₁₂ triangleNet {i}) (CutPort₂₁ triangleNet {i})),
      s₁.IsNeutral s₂ ∧
      (triangleNet.groupAutoSide₁ {i}).IsStrictlyDissipative s₁
        (Matrix.blockDiagonal' fun _ : {k : Fin 3 // k ∈ ({i} : Set (Fin 3))} ↦ !![(1 : ℝ)]) ∧
      (triangleNet.groupAutoSide₂ {i}).IsStrictlyDissipative s₂
        (Matrix.blockDiagonal' fun _ : {k : Fin 3 // k ∉ ({i} : Set (Fin 3))} ↦ !![(1 : ℝ)]) :=
  network_single_node_separation_zeroD triangleNet i triangleNet_hasZeroFeedthrough
    triangleNet_admitsAdditiveLyapunov

/-- Removing any node `i` from the cyclic triangle network `triangleNet` preserves the additive
quadratic Lyapunov function and Hurwitz stability of the remaining two-node subnetwork. -/
theorem triangleNet_node_removal_stable (i : Fin 3) :
    (triangleNet.removeNode i).AdmitsAdditiveLyapunovWith (fun _ ↦ !![(1 : ℝ)]) ∧
    (triangleNet.removeNode i).closedLoopMatrix.IsHurwitzStable :=
  (cyclic_network_robust_node_removal triangleNet triangleNet_hasZeroFeedthrough
    triangleNet_admitsAdditiveLyapunov i).1

end NonVacuityWitnesses

end Papers.arxiv_1905_05854

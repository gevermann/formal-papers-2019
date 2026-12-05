module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sixie Yu, Kai Zhou, P. Jeffrey Brantingham,
   Yevgeniy Vorobeychik, "Computing Equilibria in Binary Networked Public Goods Games",
   arXiv:1911.05788, https://arxiv.org/abs/1911.05788. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.Graphical.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Binary Networked Public Goods Games: Core Model and Equilibria

Core mathematical definitions and basic API for Binary Networked Public Goods (BNPG) games from
Section 2, Section 3.1, Section 3.3, and Appendix A.1 of *Computing Equilibria in Binary Networked
Public Goods Games* (`arXiv:1911.05788`).

## Main definitions

* `Papers.arxiv_1911_05788.BNPG`: a binary networked public goods game on a simple undirected
  loop-free graph `G.graph : SimpleGraph V` with non-decreasing externality functions
  `G.externality : V → ℕ → ℝ` and investment costs `G.cost : V → ℝ`.
* `Papers.arxiv_1911_05788.BNPG.investingNeighbors`: the number `n_i^(x)` of investing neighbors
  of player `i` under action profile `x : V → Bool`.
* `Papers.arxiv_1911_05788.BNPG.localUtility`, `Papers.arxiv_1911_05788.BNPG.utility`: player
  utility `U_i(x) = g_i(x_i + n_i^(x)) - c_i x_i` (Eq. `\eqref{eqn-cost}`).
* `Papers.arxiv_1911_05788.BNPG.deltaExternality`: finite difference
  `Δg_i(m) = g_i(m + 1) - g_i(m)` (Eq. `\eqref{eqn-condition-2}`).
* `Papers.arxiv_1911_05788.BNPG.toGraphicalGame`, `Papers.arxiv_1911_05788.BNPG.toCostGame`:
  bridges to `Cslib.GameTheory.GraphicalGame` and `Cslib.GameTheory.CostGame`.
* `Papers.arxiv_1911_05788.BNPG.IsHomogeneous`,
  `Papers.arxiv_1911_05788.BNPG.IsFullyHomogeneous`: homogeneous and fully homogeneous BNPGs.
* `Papers.arxiv_1911_05788.BNPG.IsPSNE`: pure-strategy Nash equilibrium (Definition 2.1).
* `Papers.arxiv_1911_05788.IsTrivialProfile`, `Papers.arxiv_1911_05788.BNPG.IsTrivialPSNE`,
  `Papers.arxiv_1911_05788.BNPG.IsNonTrivialPSNE`: trivial and non-trivial PSNE (Definition 3.1).
* `Papers.arxiv_1911_05788.BNPG.IsApproxPSNE`, `Papers.arxiv_1911_05788.BNPG.maxEpsilon`:
  approximate `ε`-PSNE (Definition 3.2) and maximum unilateral deviation gain (Appendix A.1).

## Main results

* `Papers.arxiv_1911_05788.BNPG.invest_ge_notInvest_iff`: Eq. `\eqref{eqn-condition-2}`
  characterizing investment best response via `Δg_i(n_i) ≥ c_i`.
* `Papers.arxiv_1911_05788.BNPG.isPSNE_iff_toCostGame_isPureNash`: equivalence between BNPG
  PSNE and `Cslib.GameTheory.CostGame.IsPureNash`.
* `Papers.arxiv_1911_05788.BNPG.isPSNE_iff_delta`: finite-difference characterization of PSNE.
* `Papers.arxiv_1911_05788.BNPG.isNonTrivialPSNE_iff_card`: cardinality characterization of
  non-trivial PSNE (`0 < k < n`).
* `Papers.arxiv_1911_05788.BNPG.isApproxPSNE_iff_maxEpsilon_le`: `ε`-PSNE holds iff
  `maxEpsilon x ≤ ε`.
-/

public section

namespace Papers.arxiv_1911_05788

open Finset

/-- A Binary Networked Public Goods (BNPG) game on a player set `V` (Section 2, `main.tex:191-206`).
The interaction network `graph` is simple, undirected, and loop-free; each player `i : V` has a
non-decreasing externality function `externality i : ℕ → ℝ` and an investment cost `cost i : ℝ`. -/
@[ext]
structure BNPG (V : Type*) where
  /-- The underlying simple, undirected, loop-free interaction graph. -/
  graph : SimpleGraph V
  /-- Player `i`'s positive externality function `g_i : ℕ → ℝ`. -/
  externality : V → ℕ → ℝ
  /-- Each externality function `g_i` is non-decreasing. -/
  externality_mono : ∀ i, Monotone (externality i)
  /-- Player `i`'s investment cost `c_i : ℝ`. -/
  cost : V → ℝ

namespace BNPG

variable {V : Type*} (G : BNPG V)

/-- Local utility `U_i(a, n) = g_i(a + n) - c_i * a` of player `i` playing action `a : Bool`
when `n` neighbors invest (Eq. `\eqref{eqn-cost}`, `main.tex:203`). -/
def localUtility (i : V) (a : Bool) (n : ℕ) : ℝ :=
  G.externality i (a.toNat + n) - G.cost i * (a.toNat : ℝ)

@[simp]
theorem localUtility_false (i : V) (n : ℕ) :
    G.localUtility i false n = G.externality i n := by
  simp [localUtility]

@[simp]
theorem localUtility_true (i : V) (n : ℕ) :
    G.localUtility i true n = G.externality i (n + 1) - G.cost i := by
  simp [localUtility, Nat.add_comm]

/-- Finite difference `Δg_i(m) = g_i(m + 1) - g_i(m)` of player `i`'s externality function
(Eq. `\eqref{eqn-condition-2}`, `main.tex:214`). -/
def deltaExternality (i : V) (m : ℕ) : ℝ :=
  G.externality i (m + 1) - G.externality i m

/-- Equation for `deltaExternality`. -/
theorem deltaExternality_eq (i : V) (m : ℕ) :
    G.deltaExternality i m = G.externality i (m + 1) - G.externality i m := by
  rfl

/-- Because `g_i` is non-decreasing, its finite difference `Δg_i(m)` is nonnegative. -/
theorem deltaExternality_nonneg (i : V) (m : ℕ) : 0 ≤ G.deltaExternality i m :=
  sub_nonneg.mpr (G.externality_mono i (Nat.le_succ m))

/-- Utility difference between investing and not investing when `n` neighbors invest. -/
theorem localUtility_true_sub_false (i : V) (n : ℕ) :
    G.localUtility i true n - G.localUtility i false n = G.deltaExternality i n - G.cost i := by
  simp only [localUtility_true, localUtility_false, deltaExternality]
  ring

/-- Player `i` weakly prefers investing to not investing iff `Δg_i(n) ≥ c_i`
(Eq. `\eqref{eqn-condition-2}`, `main.tex:211-215`). -/
theorem invest_ge_notInvest_iff (i : V) (n : ℕ) :
    G.localUtility i false n ≤ G.localUtility i true n ↔ G.cost i ≤ G.deltaExternality i n := by
  have h := G.localUtility_true_sub_false i n
  constructor <;> intro hle <;> linarith

/-- Player `i` weakly prefers not investing to investing iff `Δg_i(n) ≤ c_i`. -/
theorem notInvest_ge_invest_iff (i : V) (n : ℕ) :
    G.localUtility i true n ≤ G.localUtility i false n ↔ G.deltaExternality i n ≤ G.cost i := by
  have h := G.localUtility_true_sub_false i n
  constructor <;> intro hle <;> linarith

/-- Best-response condition for player `i` choosing action `a` given `n` investing neighbors. -/
def IsLocalBestResponse (i : V) (a : Bool) (n : ℕ) : Prop :=
  G.localUtility i (!a) n ≤ G.localUtility i a n

/-- Characterization of `IsLocalBestResponse` via the finite difference `Δg_i(n)` and cost `c_i`. -/
theorem isLocalBestResponse_iff_delta (i : V) (a : Bool) (n : ℕ) :
    G.IsLocalBestResponse i a n ↔
      (a = true → G.cost i ≤ G.deltaExternality i n) ∧
      (a = false → G.deltaExternality i n ≤ G.cost i) := by
  cases a with
  | false =>
    simp only [IsLocalBestResponse, Bool.not_false, Bool.false_eq_true, false_implies, true_implies,
      true_and, G.notInvest_ge_invest_iff]
  | true =>
    simp only [IsLocalBestResponse, Bool.not_true, Bool.true_eq_false, true_implies, false_implies,
      and_true, G.invest_ge_notInvest_iff]

/-- A BNPG is **homogeneous** when all players share the same externality function
(`main.tex:221`). -/
def IsHomogeneous : Prop :=
  ∀ i j : V, G.externality i = G.externality j

/-- Characterization of `IsHomogeneous`. -/
theorem isHomogeneous_iff : G.IsHomogeneous ↔ ∀ i j : V, G.externality i = G.externality j := by
  rfl

/-- A BNPG is **fully homogeneous** when all players share both the same externality function
and the same investment cost (`main.tex:222`). -/
def IsFullyHomogeneous : Prop :=
  G.IsHomogeneous ∧ ∀ i j : V, G.cost i = G.cost j

/-- Characterization of `IsFullyHomogeneous`. -/
theorem isFullyHomogeneous_iff :
    G.IsFullyHomogeneous ↔ G.IsHomogeneous ∧ ∀ i j : V, G.cost i = G.cost j := by
  rfl

/-- On a nonempty player set, a BNPG is homogeneous iff all players share a single externality
function `g : ℕ → ℝ`. -/
theorem isHomogeneous_iff_exists [Nonempty V] :
    G.IsHomogeneous ↔ ∃ g : ℕ → ℝ, ∀ i : V, G.externality i = g := by
  constructor
  · intro h
    obtain ⟨i₀⟩ := ‹Nonempty V›
    exact ⟨G.externality i₀, fun i ↦ h i i₀⟩
  · rintro ⟨g, hg⟩ i j
    rw [hg i, hg j]

section FiniteGame

variable [Fintype V] [DecidableRel G.graph.Adj]

/-- Number `n_i^(x) = ∑_{j ∈ N_i} x_j` of player `i`'s neighbors who invest under profile `x`
(`main.tex:197`). -/
def investingNeighbors (x : V → Bool) (i : V) : ℕ :=
  ((G.graph.neighborFinset i).filter fun j ↦ x j = true).card

/-- Cardinality equation for `investingNeighbors`. -/
theorem investingNeighbors_eq_card (x : V → Bool) (i : V) :
    G.investingNeighbors x i = ((G.graph.neighborFinset i).filter fun j ↦ x j = true).card := by
  rfl

/-- `investingNeighbors` equals the sum of `{0, 1}` actions over neighbors `N_i`. -/
theorem investingNeighbors_eq_sum (x : V → Bool) (i : V) :
    G.investingNeighbors x i = ∑ j ∈ G.graph.neighborFinset i, (x j).toNat := by
  rw [investingNeighbors, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases x j <;> rfl

/-- `investingNeighbors` depends only on the actions of neighbors of `i`. -/
theorem investingNeighbors_congr {x y : V → Bool} {i : V}
    (h : ∀ j, G.graph.Adj i j → x j = y j) :
    G.investingNeighbors x i = G.investingNeighbors y i := by
  simp only [investingNeighbors]
  congr 1
  ext j
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  exact and_congr_right fun hadj ↦ by rw [h j hadj]

/-- Updating player `i`'s own action does not change `investingNeighbors x i` because `G.graph` is
loop-free. -/
@[simp]
theorem investingNeighbors_update_self [DecidableEq V] (x : V → Bool) (i : V) (a : Bool) :
    G.investingNeighbors (Function.update x i a) i = G.investingNeighbors x i := by
  apply G.investingNeighbors_congr
  intro j hadj
  have hne : j ≠ i := hadj.ne.symm
  simp [Function.update, hne]

/-- The number of investing neighbors of `i` is at most the degree of `i`. -/
theorem investingNeighbors_le_degree (x : V → Bool) (i : V) :
    G.investingNeighbors x i ≤ G.graph.degree i := by
  rw [investingNeighbors, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_filter_le _ _

/-- Utility `U_i(x) = g_i(x_i + n_i^(x)) - c_i * x_i` of player `i` under action profile `x`
(Eq. `\eqref{eqn-cost}`, `main.tex:203`). -/
def utility (i : V) (x : V → Bool) : ℝ :=
  G.localUtility i (x i) (G.investingNeighbors x i)

/-- Equation relating `utility` to `localUtility`. -/
theorem utility_eq_localUtility (i : V) (x : V → Bool) :
    G.utility i x = G.localUtility i (x i) (G.investingNeighbors x i) := by
  rfl

/-- Social welfare `∑ i, U_i(x)` of an action profile `x`. -/
def socialWelfare (x : V → Bool) : ℝ :=
  ∑ i : V, G.utility i x

/-- Summation equation for `socialWelfare`. -/
theorem socialWelfare_eq_sum (x : V → Bool) :
    G.socialWelfare x = ∑ i : V, G.utility i x := by
  rfl

/-- Utility after unilateral deviation of player `i` to action `a`. -/
theorem utility_update_self [DecidableEq V] (i : V) (x : V → Bool) (a : Bool) :
    G.utility i (Function.update x i a) = G.localUtility i a (G.investingNeighbors x i) := by
  simp [utility]

/-- View a BNPG as a `Cslib.GameTheory.GraphicalGame` on `G.graph` with binary strategy sets
`fun _ ↦ Bool`. -/
def toGraphicalGame : Cslib.GameTheory.GraphicalGame V (fun _ ↦ Bool) where
  graph := G.graph
  localPayoff i s :=
    let n : ℕ :=
      ((G.graph.neighborFinset i).attach.filter fun j ↦
        s ⟨j.1, Or.inr ((SimpleGraph.mem_neighborFinset G.graph i j.1).mp j.2)⟩ = true).card
    G.localUtility i (s ⟨i, Or.inl rfl⟩) n

/-- View a BNPG as a `Cslib.GameTheory.CostGame` with cost `-U_i(x)`. -/
def toCostGame : Cslib.GameTheory.CostGame V (fun _ ↦ Bool) where
  cost i x := -G.utility i x

/-- `toGraphicalGame.payoff` agrees with `BNPG.utility`. -/
theorem toGraphicalGame_payoff (i : V) (x : V → Bool) :
    G.toGraphicalGame.payoff i x = G.utility i x := by
  rw [Cslib.GameTheory.GraphicalGame.payoff_eq_localPayoff]
  simp only [toGraphicalGame, utility, investingNeighbors]
  congr 1
  have hbij :
      ((G.graph.neighborFinset i).attach.filter fun j ↦ x j.1 = true).card =
        ((G.graph.neighborFinset i).filter fun j ↦ x j = true).card := by
    refine Finset.card_bij (fun a _ ↦ a.1) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_attach, true_and] at ha
      exact Finset.mem_filter.mpr ⟨a.2, ha⟩
    · intro a₁ _ a₂ _ h
      exact Subtype.ext h
    · intro b hb
      obtain ⟨hbN, hbx⟩ := Finset.mem_filter.mp hb
      exact ⟨⟨b, hbN⟩, by simp [hbx], rfl⟩
  exact hbij

/-- `toGraphicalGame.toCostGame` agrees with `BNPG.toCostGame`. -/
theorem toGraphicalGame_toCostGame : G.toGraphicalGame.toCostGame = G.toCostGame := by
  cases h : G.toGraphicalGame.toCostGame with
  | mk c =>
    cases h' : G.toCostGame with
    | mk c' =>
      congr 1
      funext i x
      have h1 : c i x = -G.toGraphicalGame.payoff i x := by
        simpa [h] using G.toGraphicalGame.toCostGame_cost i x
      have h2 : c' i x = -G.utility i x :=
        congrFun (congrFun (congrArg Cslib.GameTheory.CostGame.cost h'.symm) i) x
      rw [h1, h2, G.toGraphicalGame_payoff]

/-- Pure-strategy Nash equilibrium (PSNE) of a BNPG (Definition 2.1, `main.tex:229-232`):
every player `i` satisfies `U_i(x_i, n_i^(x)) ≥ U_i(1 - x_i, n_i^(x))`. -/
def IsPSNE (x : V → Bool) : Prop :=
  ∀ i : V, G.IsLocalBestResponse i (x i) (G.investingNeighbors x i)

/-- Characterization of `IsPSNE` as local best responses at every player. -/
theorem isPSNE_iff_localBestResponse (x : V → Bool) :
    G.IsPSNE x ↔ ∀ i : V, G.IsLocalBestResponse i (x i) (G.investingNeighbors x i) := by
  rfl

/-- BNPG pure-strategy Nash equilibrium coincides with `Cslib.GameTheory.CostGame.IsPureNash` on
`G.toCostGame`. -/
theorem isPSNE_iff_toCostGame_isPureNash [DecidableEq V] (x : V → Bool) :
    G.IsPSNE x ↔ G.toCostGame.IsPureNash x := by
  constructor
  · intro h i a
    change -G.utility i x ≤ -G.utility i (Function.update x i a)
    rw [neg_le_neg_iff, G.utility_update_self, utility]
    cases hxa : x i <;> cases a
    · exact le_rfl
    · simpa [hxa, IsLocalBestResponse] using h i
    · simpa [hxa, IsLocalBestResponse] using h i
    · exact le_rfl
  · intro h i
    have hi : -G.utility i x ≤ -G.utility i (Function.update x i (!x i)) := h i (!x i)
    rw [neg_le_neg_iff, G.utility_update_self, utility] at hi
    exact hi

/-- Finite-difference characterization of a PSNE: investing players satisfy `c_i ≤ Δg_i(n_i)`
and non-investing players satisfy `Δg_i(n_i) ≤ c_i`. -/
theorem isPSNE_iff_delta (x : V → Bool) :
    G.IsPSNE x ↔
      ∀ i : V,
        (x i = true → G.cost i ≤ G.deltaExternality i (G.investingNeighbors x i)) ∧
        (x i = false → G.deltaExternality i (G.investingNeighbors x i) ≤ G.cost i) := by
  simp only [IsPSNE, isLocalBestResponse_iff_delta]

end FiniteGame

/-- Every player plays a local best response in a PSNE. -/
theorem IsPSNE.localBestResponse {V : Type*} {G : BNPG V} [Fintype V] [DecidableRel G.graph.Adj]
    {x : V → Bool} (h : G.IsPSNE x) (i : V) :
    G.IsLocalBestResponse i (x i) (G.investingNeighbors x i) := by
  exact h i

end BNPG

/-- Number of investing players under profile `x`. -/
def investingCount {V : Type*} [Fintype V] (x : V → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ x i = true).card

/-- Cardinality equation for `investingCount`. -/
theorem investingCount_eq_card {V : Type*} [Fintype V] (x : V → Bool) :
    investingCount x = (Finset.univ.filter fun i ↦ x i = true).card := by
  rfl

/-- Zero players invest in the all-`false` profile. -/
@[simp]
theorem investingCount_const_false {V : Type*} [Fintype V] :
    investingCount (fun _ : V ↦ false) = 0 := by
  simp [investingCount]

/-- All `|V|` players invest in the all-`true` profile. -/
@[simp]
theorem investingCount_const_true {V : Type*} [Fintype V] :
    investingCount (fun _ : V ↦ true) = Fintype.card V := by
  simp [investingCount]

/-- An action profile `x` is **trivial** if either no player invests or every player invests
(Definition 3.1, `main.tex:321-324`). -/
def IsTrivialProfile {V : Type*} (x : V → Bool) : Prop :=
  (∀ i : V, x i = false) ∨ (∀ i : V, x i = true)

/-- Unfolding characterization of `IsTrivialProfile`. -/
theorem isTrivialProfile_iff {V : Type*} (x : V → Bool) :
    IsTrivialProfile x ↔ (∀ i : V, x i = false) ∨ (∀ i : V, x i = true) := by
  rfl

/-- A profile is non-trivial iff the number `k` of investing players satisfies `0 < k < |V|`. -/
theorem not_isTrivialProfile_iff_card {V : Type*} [Fintype V] (x : V → Bool) :
    ¬ IsTrivialProfile x ↔ 0 < investingCount x ∧ investingCount x < Fintype.card V := by
  simp only [IsTrivialProfile, investingCount, not_or, not_forall, Bool.not_eq_false,
    Bool.not_eq_true]
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    refine ⟨Finset.card_pos.mpr ⟨i, by simp [hi]⟩, ?_⟩
    exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨j, by simp [hj]⟩)
  · rintro ⟨hpos, hlt⟩
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    have hss : (Finset.univ.filter fun v ↦ x v = true) ⊂ Finset.univ :=
      (Finset.subset_univ _).ssubset_of_ne fun heq ↦ by
        rw [heq, Finset.card_univ] at hlt
        exact lt_irrefl _ hlt
    obtain ⟨j, -, hj⟩ := Finset.exists_of_ssubset hss
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hi hj
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩

namespace BNPG

section TrivialAndApprox

variable {V : Type*} (G : BNPG V) [Fintype V] [DecidableRel G.graph.Adj]

/-- A **trivial PSNE** is a PSNE where either no player invests or all players invest
(Definition 3.1, `main.tex:321-324`). -/
def IsTrivialPSNE (x : V → Bool) : Prop :=
  G.IsPSNE x ∧ IsTrivialProfile x

/-- A **non-trivial PSNE** is a PSNE where at least one player invests and at least one does not
(Definition 3.1, `main.tex:321-324`). -/
def IsNonTrivialPSNE (x : V → Bool) : Prop :=
  G.IsPSNE x ∧ ¬ IsTrivialProfile x

/-- Characterization of `IsNonTrivialPSNE`. -/
theorem isNonTrivialPSNE_iff (x : V → Bool) :
    G.IsNonTrivialPSNE x ↔ G.IsPSNE x ∧ ¬ IsTrivialProfile x := by
  rfl

/-- Non-trivial PSNE characterization via investing-player count `0 < k < |V|`
(`main.tex:327, 650`). -/
theorem isNonTrivialPSNE_iff_card (x : V → Bool) :
    G.IsNonTrivialPSNE x ↔
      G.IsPSNE x ∧ 0 < investingCount x ∧ investingCount x < Fintype.card V := by
  rw [IsNonTrivialPSNE, not_isTrivialProfile_iff_card]

/-- An **approximate PSNE (`ε`-PSNE)** is an action profile where no player can gain more than `ε`
by unilaterally deviating (Definition 3.2, `main.tex:509-515`). -/
def IsApproxPSNE (ε : ℝ) (x : V → Bool) : Prop :=
  ∀ i : V,
    G.localUtility i (!x i) (G.investingNeighbors x i) ≤
      G.localUtility i (x i) (G.investingNeighbors x i) + ε

/-- A `0`-PSNE is exactly a PSNE. -/
theorem isApproxPSNE_zero_iff (x : V → Bool) : G.IsApproxPSNE 0 x ↔ G.IsPSNE x := by
  simp [IsApproxPSNE, IsPSNE, IsLocalBestResponse]

/-- Increasing the approximation tolerance `ε` preserves `IsApproxPSNE`. -/
theorem isApproxPSNE_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {x : V → Bool}
    (hx : G.IsApproxPSNE ε₁ x) : G.IsApproxPSNE ε₂ x :=
  fun i ↦ (hx i).trans (add_le_add le_rfl hε)

/-- Player `i`'s unilateral deviation gain `U_i(1 - x_i, n_i) - U_i(x_i, n_i)`
(Appendix A.1, `main.tex:857`). -/
def deviationGain (x : V → Bool) (i : V) : ℝ :=
  G.localUtility i (!x i) (G.investingNeighbors x i) -
    G.localUtility i (x i) (G.investingNeighbors x i)

/-- Maximum unilateral deviation gain `maxEpsilon(x)` over all players
(Appendix A.1, `main.tex:857`). -/
def maxEpsilon [Nonempty V] (x : V → Bool) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (G.deviationGain x)

/-- An action profile `x` is an `ε`-PSNE iff `maxEpsilon(x) ≤ ε`. -/
theorem isApproxPSNE_iff_maxEpsilon_le [Nonempty V] (ε : ℝ) (x : V → Bool) :
    G.IsApproxPSNE ε x ↔ G.maxEpsilon x ≤ ε := by
  simp only [IsApproxPSNE, maxEpsilon, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left,
    deviationGain, sub_le_iff_le_add']

/-- An action profile `x` is an exact PSNE iff `maxEpsilon(x) ≤ 0`. -/
theorem isPSNE_iff_maxEpsilon_nonpos [Nonempty V] (x : V → Bool) :
    G.IsPSNE x ↔ G.maxEpsilon x ≤ 0 := by
  rw [← G.isApproxPSNE_zero_iff, G.isApproxPSNE_iff_maxEpsilon_le]

end TrivialAndApprox

/-- A non-trivial PSNE is in particular a PSNE. -/
theorem IsNonTrivialPSNE.isPSNE {V : Type*} {G : BNPG V} [Fintype V] [DecidableRel G.graph.Adj]
    {x : V → Bool} (h : G.IsNonTrivialPSNE x) : G.IsPSNE x := by
  exact h.1

/-- A non-trivial PSNE is not a trivial profile. -/
theorem IsNonTrivialPSNE.not_trivial {V : Type*} {G : BNPG V} [Fintype V]
    [DecidableRel G.graph.Adj] {x : V → Bool} (h : G.IsNonTrivialPSNE x) :
    ¬ IsTrivialProfile x := by
  exact h.2

end BNPG

end Papers.arxiv_1911_05788

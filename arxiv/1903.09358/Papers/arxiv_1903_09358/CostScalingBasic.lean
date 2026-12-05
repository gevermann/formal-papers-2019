module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pankaj K. Agarwal, Hsien-Chih Chang, Allen
   Xiao, "Efficient Algorithms for Geometric Partial Matching", arXiv:1903.09358,
   https://arxiv.org/abs/1903.09358. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1903_09358.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cost-Scaling Flow Network and θ-Optimality (Section 3.1–3.2)

Unit-capacity flow network reduction of partial matching, residual network, and θ-optimality
from Section 3.1–3.2 of Agarwal, Chang, and Xiao (*Efficient Algorithms for Geometric Partial
Matching*, `arXiv:1903.09358`):

## Main definitions
* `NetVertex`, `NetArc`, `IntPseudoflow`, `supp`, `imbalance`, `totalExcess`, `IsCirculation`,
  `flowCost`, `matchingOfFlow`, `flowOfMatching`: partial matching flow network (`main.tex` §3.1).
* `ResArc`, `ResArc.inResidual`, `NetArc.reducedCost`, `ResArc.reducedCost`, `IsThetaOptimal`,
  `IsAdmissibleResFlow`, `augmentFlow`: residual network and θ-optimality (§3.2).

## Main results
* `lemma_supp_size_circulation`, `lemma_supp_size_pseudoflow`: **Lemma 3.1** (`lemma:supp_size`).
* `lemma_eps_opt_preserve`: **Lemma 3.2** (`lemma:eps_opt_preserve`).
* `lemma_goldberg_cost_add`: **Lemma 3.3** (`lemma:goldberg_cost_add`).
-/

namespace Papers.arxiv_1903_09358

open Cslib.Algorithms.Lean.MaxFlow

public section

variable {r n : ℕ}

/-! ### Section 3.1: Unit-capacity flow network for partial matching -/

/-- Vertices of the unit-capacity flow network `N = (V, E)` (`main.tex` §3.1). -/
inductive NetVertex (r n : ℕ) where
  | source
  | left (a : Fin r)
  | right (b : Fin n)
  | sink
  deriving DecidableEq

/-- Canonical equivalence `NetVertex r n ≃ Unit ⊕ Fin r ⊕ Fin n ⊕ Unit`. -/
def netVertexEquiv (r n : ℕ) :
    NetVertex r n ≃ Unit ⊕ Fin r ⊕ Fin n ⊕ Unit where
  toFun
    | .source => .inl ()
    | .left a => .inr (.inl a)
    | .right b => .inr (.inr (.inl b))
    | .sink => .inr (.inr (.inr ()))
  invFun
    | .inl () => .source
    | .inr (.inl a) => .left a
    | .inr (.inr (.inl b)) => .right b
    | .inr (.inr (.inr ())) => .sink
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with ⟨⟩ | a | b | ⟨⟩ <;> rfl

instance instFintypeNetVertex (r n : ℕ) : Fintype (NetVertex r n) :=
  Fintype.ofEquiv _ (netVertexEquiv r n).symm

/-- Directed arcs of the unit-capacity flow network `N` (`main.tex` §3.1). -/
inductive NetArc (r n : ℕ) where
  | srcToLeft (a : Fin r)
  | bip (a : Fin r) (b : Fin n)
  | rightToSink (b : Fin n)
  deriving DecidableEq

/-- Canonical equivalence `NetArc r n ≃ Fin r ⊕ (Fin r × Fin n) ⊕ Fin n`. -/
def netArcEquiv (r n : ℕ) :
    NetArc r n ≃ Fin r ⊕ (Fin r × Fin n) ⊕ Fin n where
  toFun
    | .srcToLeft a => .inl a
    | .bip a b => .inr (.inl (a, b))
    | .rightToSink b => .inr (.inr b)
  invFun
    | .inl a => .srcToLeft a
    | .inr (.inl p) => .bip p.1 p.2
    | .inr (.inr b) => .rightToSink b
  left_inv e := by cases e <;> rfl
  right_inv x := by rcases x with a | ⟨a, b⟩ | b <;> rfl

instance instFintypeNetArc (r n : ℕ) : Fintype (NetArc r n) :=
  Fintype.ofEquiv _ (netArcEquiv r n).symm

/-- Tail vertex of an arc in `N`. -/
@[expose] def NetArc.src : NetArc r n → NetVertex r n
  | .srcToLeft _ => .source
  | .bip a _ => .left a
  | .rightToSink b => .right b

@[simp] theorem NetArc.src_srcToLeft (a : Fin r) : (NetArc.srcToLeft (n := n) a).src = .source :=
  rfl
@[simp] theorem NetArc.src_bip (a : Fin r) (b : Fin n) : (NetArc.bip a b).src = .left a := rfl
@[simp] theorem NetArc.src_rightToSink (b : Fin n) :
    (NetArc.rightToSink (r := r) b).src = .right b := rfl

/-- Head vertex of an arc in `N`. -/
@[expose] def NetArc.dst : NetArc r n → NetVertex r n
  | .srcToLeft a => .left a
  | .bip _ b => .right b
  | .rightToSink _ => .sink

@[simp] theorem NetArc.dst_srcToLeft (a : Fin r) : (NetArc.srcToLeft (n := n) a).dst = .left a :=
  rfl
@[simp] theorem NetArc.dst_bip (a : Fin r) (b : Fin n) : (NetArc.bip a b).dst = .right b := rfl
@[simp] theorem NetArc.dst_rightToSink (b : Fin n) :
    (NetArc.rightToSink (r := r) b).dst = .sink := rfl

/-- Cost of an arc in `N`: `c (a, b)` on bipartite arcs and `0` on dummy arcs. -/
@[expose] def NetArc.cost (c : Fin r × Fin n → ℝ) : NetArc r n → ℝ
  | .srcToLeft _ => 0
  | .bip a b => c (a, b)
  | .rightToSink _ => 0

@[simp] theorem NetArc.cost_srcToLeft (c : Fin r × Fin n → ℝ) (a : Fin r) :
    (NetArc.srcToLeft a).cost c = 0 := rfl
@[simp] theorem NetArc.cost_bip (c : Fin r × Fin n → ℝ) (a : Fin r) (b : Fin n) :
    (NetArc.bip a b).cost c = c (a, b) := rfl
@[simp] theorem NetArc.cost_rightToSink (c : Fin r × Fin n → ℝ) (b : Fin n) :
    (NetArc.rightToSink b).cost c = 0 := rfl

/-- An integral unit-capacity pseudoflow `f : E → {0, 1}` on `N`, represented as a `Bool`-valued
function (`true` = saturated / flow `1`, `false` = idle / flow `0`). -/
abbrev IntPseudoflow (r n : ℕ) := NetArc r n → Bool

/-- Integer flow value (`0` or `1`) of a boolean arc indicator. -/
@[expose] def flowVal (b : Bool) : ℤ := if b then 1 else 0

@[simp] theorem flowVal_true : flowVal true = 1 := rfl
@[simp] theorem flowVal_false : flowVal false = 0 := rfl
theorem flowVal_eq_ite (b : Bool) : flowVal b = if b then 1 else 0 := rfl

/-- Support `supp(f)` of an integral pseudoflow: the set of saturated arcs. -/
@[expose] def supp (f : IntPseudoflow r n) : Finset (NetArc r n) :=
  Finset.univ.filter fun e => f e = true

theorem supp_eq_filter (f : IntPseudoflow r n) :
    supp f = Finset.univ.filter fun e => f e = true := rfl

theorem mem_supp {f : IntPseudoflow r n} {e : NetArc r n} :
    e ∈ supp f ↔ f e = true := by
  simp [supp]

/-- Supply-demand function `φ` on `N`: `φ(s) = k`, `φ(t) = -k`, and `φ(v) = 0` on `A ∪ B`
(`main.tex` §3.1, matching L813). -/
@[expose] def supply (k : ℕ) : NetVertex r n → ℤ
  | .source => k
  | .left _ => 0
  | .right _ => 0
  | .sink => -(k : ℤ)

@[simp] theorem supply_source (k : ℕ) : supply (r := r) (n := n) k .source = k := rfl
@[simp] theorem supply_left (k : ℕ) (a : Fin r) : supply (n := n) k (.left a) = 0 := rfl
@[simp] theorem supply_right (k : ℕ) (b : Fin n) : supply (r := r) k (.right b) = 0 := rfl
@[simp] theorem supply_sink (k : ℕ) : supply (r := r) (n := n) k .sink = -(k : ℤ) := rfl

/-- Imbalance `φ_f(v) = φ(v) + ∑_{w→v} f(w→v) - ∑_{v→w} f(v→w)` (`main.tex` §3.1). -/
@[expose] def imbalance (k : ℕ) (f : IntPseudoflow r n) (v : NetVertex r n) : ℤ :=
  supply k v +
    (∑ e ∈ Finset.univ.filter (fun e : NetArc r n => e.dst = v), flowVal (f e)) -
    (∑ e ∈ Finset.univ.filter (fun e : NetArc r n => e.src = v), flowVal (f e))

theorem imbalance_eq_sub (k : ℕ) (f : IntPseudoflow r n) (v : NetVertex r n) :
    imbalance k f v =
      supply k v +
        (∑ e ∈ Finset.univ.filter (fun e : NetArc r n => e.dst = v), flowVal (f e)) -
        (∑ e ∈ Finset.univ.filter (fun e : NetArc r n => e.src = v), flowVal (f e)) := rfl

/-- Total excess `∑_v max(0, φ_f(v))` of an integral pseudoflow. -/
@[expose] def totalExcess (k : ℕ) (f : IntPseudoflow r n) : ℕ :=
  ∑ v : NetVertex r n, (imbalance k f v).toNat

theorem totalExcess_eq_sum (k : ℕ) (f : IntPseudoflow r n) :
    totalExcess k f = ∑ v : NetVertex r n, (imbalance k f v).toNat := rfl

/-- Total deficit `∑_v max(0, -φ_f(v))` of an integral pseudoflow. -/
@[expose] def totalDeficit (k : ℕ) (f : IntPseudoflow r n) : ℕ :=
  ∑ v : NetVertex r n, (-imbalance k f v).toNat

theorem totalDeficit_eq_sum (k : ℕ) (f : IntPseudoflow r n) :
    totalDeficit k f = ∑ v : NetVertex r n, (-imbalance k f v).toNat := rfl

/-- An integral pseudoflow `f` is a circulation if every vertex is balanced. -/
@[expose] def IsCirculation (k : ℕ) (f : IntPseudoflow r n) : Prop :=
  ∀ v : NetVertex r n, imbalance k f v = 0

/-- Cost `cost(f) = ∑_{e ∈ supp(f)} c(e)` of an integral pseudoflow. -/
def flowCost (c : Fin r × Fin n → ℝ) (f : IntPseudoflow r n) : ℝ :=
  ∑ e ∈ supp f, e.cost c

private theorem sum_netVertex {M : Type*} [AddCommMonoid M] (g : NetVertex r n → M) :
    ∑ v : NetVertex r n, g v =
      g .source + (∑ a : Fin r, g (.left a)) + (∑ b : Fin n, g (.right b)) + g .sink := by
  rw [Fintype.sum_equiv (netVertexEquiv r n) g (fun x => g ((netVertexEquiv r n).symm x))
    (fun v => by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, netVertexEquiv, Equiv.coe_fn_symm_mk]
  ac_rfl

private theorem sum_netArc {M : Type*} [AddCommMonoid M] (g : NetArc r n → M) :
    ∑ e : NetArc r n, g e =
      (∑ a : Fin r, g (.srcToLeft a)) +
      (∑ p : Fin r × Fin n, g (.bip p.1 p.2)) +
      (∑ b : Fin n, g (.rightToSink b)) := by
  rw [Fintype.sum_equiv (netArcEquiv r n) g (fun x => g ((netArcEquiv r n).symm x))
    (fun e => by simp)]
  simp only [Fintype.sum_sum_type, netArcEquiv, Equiv.coe_fn_symm_mk]
  ac_rfl

private theorem sum_flowVal_eq_card {α : Type*} [Fintype α] (p : α → Bool) :
    (∑ x : α, flowVal (p x)) = ((Finset.univ.filter fun x => p x = true).card : ℤ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases p x <;> simp [flowVal]

theorem imbalance_source (k : ℕ) (f : IntPseudoflow r n) :
    imbalance k f .source =
      (k : ℤ) - ((Finset.univ.filter fun a : Fin r => f (.srcToLeft a) = true).card : ℤ) := by
  unfold imbalance
  rw [Finset.sum_filter, Finset.sum_filter, sum_netArc, sum_netArc]
  simp only [supply, NetArc.dst, NetArc.src, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero,
    add_zero]
  rw [sum_flowVal_eq_card]

theorem imbalance_left (k : ℕ) (f : IntPseudoflow r n) (a : Fin r) :
    imbalance k f (.left a) =
      flowVal (f (.srcToLeft a)) -
        ((Finset.univ.filter fun b : Fin n => f (.bip a b) = true).card : ℤ) := by
  unfold imbalance
  rw [Finset.sum_filter, Finset.sum_filter, sum_netArc, sum_netArc]
  simp only [supply, NetArc.dst, NetArc.src, reduceCtorEq, NetVertex.left.injEq, ↓reduceIte,
    Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero, add_zero, zero_add]
  rw [Fintype.sum_prod_type]
  have hsum :
      (∑ x : Fin r, ∑ y : Fin n, if x = a then flowVal (f (.bip x y)) else 0) =
        ∑ y : Fin n, flowVal (f (.bip a y)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp
  rw [hsum, sum_flowVal_eq_card]

theorem imbalance_right (k : ℕ) (f : IntPseudoflow r n) (b : Fin n) :
    imbalance k f (.right b) =
      ((Finset.univ.filter fun a : Fin r => f (.bip a b) = true).card : ℤ) -
        flowVal (f (.rightToSink b)) := by
  unfold imbalance
  rw [Finset.sum_filter, Finset.sum_filter, sum_netArc, sum_netArc]
  simp only [supply, NetArc.dst, NetArc.src, reduceCtorEq, NetVertex.right.injEq, ↓reduceIte,
    Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero, add_zero, zero_add]
  rw [Fintype.sum_prod_type]
  have hsum :
      (∑ x : Fin r, ∑ y : Fin n, if y = b then flowVal (f (.bip x y)) else 0) =
        ∑ x : Fin r, flowVal (f (.bip x b)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp
  rw [hsum, sum_flowVal_eq_card]

theorem imbalance_sink (k : ℕ) (f : IntPseudoflow r n) :
    imbalance k f .sink =
      ((Finset.univ.filter fun b : Fin n => f (.rightToSink b) = true).card : ℤ) - (k : ℤ) := by
  unfold imbalance
  rw [Finset.sum_filter, Finset.sum_filter, sum_netArc, sum_netArc]
  simp only [supply, NetArc.dst, NetArc.src, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero,
    add_zero, zero_add]
  rw [sum_flowVal_eq_card]
  ring

theorem sum_imbalance (k : ℕ) (f : IntPseudoflow r n) :
    ∑ v : NetVertex r n, imbalance k f v = 0 := by
  rw [sum_netVertex]
  simp only [imbalance_source, imbalance_left, imbalance_right, imbalance_sink,
    Finset.sum_sub_distrib, sum_flowVal_eq_card]
  have hL :
      (∑ a : Fin r, ((Finset.univ.filter fun b : Fin n => f (.bip a b) = true).card : ℤ)) =
        ∑ a : Fin r, ∑ b : Fin n, flowVal (f (.bip a b)) :=
    Finset.sum_congr rfl fun a _ => (sum_flowVal_eq_card _).symm
  have hR :
      (∑ b : Fin n, ((Finset.univ.filter fun a : Fin r => f (.bip a b) = true).card : ℤ)) =
        ∑ b : Fin n, ∑ a : Fin r, flowVal (f (.bip a b)) :=
    Finset.sum_congr rfl fun b _ => (sum_flowVal_eq_card _).symm
  rw [hL, hR, Finset.sum_comm]
  ring

theorem totalExcess_eq_totalDeficit (k : ℕ) (f : IntPseudoflow r n) :
    totalExcess k f = totalDeficit k f := by
  have hcast : (totalExcess k f : ℤ) - (totalDeficit k f : ℤ) =
      ∑ v : NetVertex r n, imbalance k f v := by
    unfold totalExcess totalDeficit
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    omega
  rw [sum_imbalance] at hcast
  omega

theorem totalExcess_eq_zero_iff (k : ℕ) (f : IntPseudoflow r n) :
    totalExcess k f = 0 ↔ IsCirculation k f := by
  constructor
  · intro h v
    have hdef : totalDeficit k f = 0 := by rw [← totalExcess_eq_totalDeficit, h]
    have h1 : (imbalance k f v).toNat = 0 :=
      Finset.sum_eq_zero_iff.mp h v (Finset.mem_univ v)
    have h2 : (-imbalance k f v).toNat = 0 :=
      Finset.sum_eq_zero_iff.mp hdef v (Finset.mem_univ v)
    omega
  · intro h
    unfold totalExcess
    refine Finset.sum_eq_zero fun v _ => by simp [h v]

/-- Extract the bipartite edge set of an integral pseudoflow. -/
def matchingOfFlow (f : IntPseudoflow r n) : Finset (Fin r × Fin n) :=
  Finset.univ.filter fun p => f (.bip p.1 p.2) = true

/-- Convert a bipartite edge set `M` into its canonical unit-capacity pseudoflow in `N`. -/
def flowOfMatching (M : Finset (Fin r × Fin n)) : IntPseudoflow r n
  | .srcToLeft a => decide (a ∈ matchedLeft M)
  | .bip a b => decide ((a, b) ∈ M)
  | .rightToSink b => decide (b ∈ matchedRight M)

theorem mem_matchingOfFlow {f : IntPseudoflow r n} {e : Fin r × Fin n} :
    e ∈ matchingOfFlow f ↔ f (.bip e.1 e.2) = true := by
  simp [matchingOfFlow]

theorem matchingOfFlow_flowOfMatching (M : Finset (Fin r × Fin n)) :
    matchingOfFlow (flowOfMatching M) = M := by
  ext ⟨a, b⟩
  simp [matchingOfFlow, flowOfMatching]

theorem flowCost_eq_matchingCost (c : Fin r × Fin n → ℝ) (f : IntPseudoflow r n) :
    flowCost c f = matchingCost c (matchingOfFlow f) := by
  unfold flowCost matchingCost supp matchingOfFlow
  rw [Finset.sum_filter, Finset.sum_filter, sum_netArc]
  simp [NetArc.cost]

theorem flowCost_flowOfMatching (c : Fin r × Fin n → ℝ) (M : Finset (Fin r × Fin n)) :
    flowCost c (flowOfMatching M) = matchingCost c M := by
  rw [flowCost_eq_matchingCost, matchingOfFlow_flowOfMatching]

theorem isCirculation_flowOfMatching {k : ℕ} {M : Finset (Fin r × Fin n)}
    (hM : IsPartialMatching k M) :
    IsCirculation k (flowOfMatching M) := by
  intro v
  cases v with
  | source =>
    rw [imbalance_source]
    have hfilt : (Finset.univ.filter fun a : Fin r => flowOfMatching M (.srcToLeft a) = true) =
        matchedLeft M := by
      ext a; simp [flowOfMatching]
    rw [hfilt, card_matchedLeft hM.1, hM.2]
    ring
  | left a =>
    rw [imbalance_left]
    by_cases ha : a ∈ matchedLeft M
    · obtain ⟨b, hab⟩ := mem_matchedLeft.mp ha
      have hfilt : (Finset.univ.filter fun y : Fin n => flowOfMatching M (.bip a y) = true) =
          {b} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, flowOfMatching,
          decide_eq_true_eq, Finset.mem_singleton]
        exact ⟨fun hay => hM.1.2.1 a y b hay hab, fun hy => hy ▸ hab⟩
      rw [hfilt]; simp [flowOfMatching, ha, flowVal]
    · have hfilt : (Finset.univ.filter fun y : Fin n => flowOfMatching M (.bip a y) = true) =
          ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, flowOfMatching,
          decide_eq_true_eq, Finset.notMem_empty, iff_false]
        intro hay
        exact ha (mem_matchedLeft.mpr ⟨y, hay⟩)
      rw [hfilt]; simp [flowOfMatching, ha, flowVal]
  | right b =>
    rw [imbalance_right]
    by_cases hb : b ∈ matchedRight M
    · obtain ⟨a, hab⟩ := mem_matchedRight.mp hb
      have hfilt : (Finset.univ.filter fun x : Fin r => flowOfMatching M (.bip x b) = true) =
          {a} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, flowOfMatching,
          decide_eq_true_eq, Finset.mem_singleton]
        exact ⟨fun hxb => hM.1.2.2 x a b hxb hab, fun hx => hx ▸ hab⟩
      rw [hfilt]; simp [flowOfMatching, hb, flowVal]
    · have hfilt : (Finset.univ.filter fun x : Fin r => flowOfMatching M (.bip x b) = true) =
          ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, flowOfMatching,
          decide_eq_true_eq, Finset.notMem_empty, iff_false]
        intro hxb
        exact hb (mem_matchedRight.mpr ⟨x, hxb⟩)
      rw [hfilt]; simp [flowOfMatching, hb, flowVal]
  | sink =>
    rw [imbalance_sink]
    have hfilt : (Finset.univ.filter fun b : Fin n => flowOfMatching M (.rightToSink b) = true) =
        matchedRight M := by
      ext b; simp [flowOfMatching]
    rw [hfilt, card_matchedRight hM.1, hM.2]
    ring

theorem isPartialMatching_matchingOfFlow {k : ℕ} {f : IntPseudoflow r n}
    (hf : IsCirculation k f) :
    IsPartialMatching k (matchingOfFlow f) := by
  have hM : IsMatching (fun _ : Fin r × Fin n => true) (matchingOfFlow f) := by
    refine ⟨fun _ _ => rfl, ?_, ?_⟩
    · intro a b₁ b₂ h1 h2
      have hbal := hf (.left a)
      rw [imbalance_left, flowVal] at hbal
      have hle : (Finset.univ.filter fun b : Fin n => f (.bip a b) = true).card ≤ 1 := by
        split_ifs at hbal <;> omega
      exact Finset.card_le_one.mp hle b₁
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_matchingOfFlow.mp h1⟩) b₂
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_matchingOfFlow.mp h2⟩)
    · intro a₁ a₂ b h1 h2
      have hbal := hf (.right b)
      rw [imbalance_right, flowVal] at hbal
      have hle : (Finset.univ.filter fun a : Fin r => f (.bip a b) = true).card ≤ 1 := by
        split_ifs at hbal <;> omega
      exact Finset.card_le_one.mp hle a₁
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_matchingOfFlow.mp h1⟩) a₂
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_matchingOfFlow.mp h2⟩)
  refine ⟨hM, ?_⟩
  have hml : matchedLeft (matchingOfFlow f) =
      Finset.univ.filter fun a : Fin r => f (.srcToLeft a) = true := by
    ext a
    simp only [mem_matchedLeft, mem_matchingOfFlow, Finset.mem_filter, Finset.mem_univ, true_and]
    have hbal := hf (.left a)
    rw [imbalance_left, flowVal] at hbal
    constructor
    · rintro ⟨b, hab⟩
      have hpos : 0 < (Finset.univ.filter fun y : Fin n => f (.bip a y) = true).card :=
        Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
      split_ifs at hbal with hfa
      · exact hfa
      · omega
    · intro hfa
      simp only [hfa, ↓reduceIte] at hbal
      have hpos : 0 < (Finset.univ.filter fun y : Fin n => f (.bip a y) = true).card := by omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
      exact ⟨b, (Finset.mem_filter.mp hb).2⟩
  have hsrc := hf .source
  rw [imbalance_source, ← hml, card_matchedLeft hM] at hsrc
  omega

theorem flowOfMatching_matchingOfFlow {k : ℕ} {f : IntPseudoflow r n}
    (hf : IsCirculation k f) :
    flowOfMatching (matchingOfFlow f) = f := by
  funext e
  cases e with
  | srcToLeft a =>
    have hbal := hf (.left a)
    rw [imbalance_left, flowVal] at hbal
    rw [flowOfMatching, Bool.eq_iff_iff, decide_eq_true_eq, mem_matchedLeft]
    simp only [mem_matchingOfFlow]
    constructor
    · rintro ⟨b, hab⟩
      have hpos : 0 < (Finset.univ.filter fun y : Fin n => f (.bip a y) = true).card :=
        Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
      split_ifs at hbal with hfa
      · exact hfa
      · omega
    · intro hfa
      simp only [hfa, ↓reduceIte] at hbal
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega :
        0 < (Finset.univ.filter fun y : Fin n => f (.bip a y) = true).card)
      exact ⟨b, (Finset.mem_filter.mp hb).2⟩
  | bip a b =>
    simp [flowOfMatching, mem_matchingOfFlow]
  | rightToSink b =>
    have hbal := hf (.right b)
    rw [imbalance_right, flowVal] at hbal
    rw [flowOfMatching, Bool.eq_iff_iff, decide_eq_true_eq, mem_matchedRight]
    simp only [mem_matchingOfFlow]
    constructor
    · rintro ⟨a, hab⟩
      have hpos : 0 < (Finset.univ.filter fun x : Fin r => f (.bip x b) = true).card :=
        Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
      split_ifs at hbal with hfb
      · exact hfb
      · omega
    · intro hfb
      simp only [hfb, ↓reduceIte] at hbal
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega :
        0 < (Finset.univ.filter fun x : Fin r => f (.bip x b) = true).card)
      exact ⟨a, (Finset.mem_filter.mp ha).2⟩

private theorem card_supp_eq (f : IntPseudoflow r n) :
    (supp f).card =
      (Finset.univ.filter fun a : Fin r => f (.srcToLeft a) = true).card +
      (Finset.univ.filter fun p : Fin r × Fin n => f (.bip p.1 p.2) = true).card +
      (Finset.univ.filter fun b : Fin n => f (.rightToSink b) = true).card := by
  have hcast : ((supp f).card : ℤ) = ∑ e : NetArc r n, flowVal (f e) := by
    rw [supp, sum_flowVal_eq_card]
  rw [sum_netArc] at hcast
  simp only [sum_flowVal_eq_card] at hcast
  omega

/-- **Lemma 3.1(i)** (`lemma:supp_size`, `main.tex:658-665`): for any integral circulation `g` in
the unit-capacity network `N`, `|supp(g)| = 3k` (in particular, `|supp(g)| ≤ 3k`). -/
theorem lemma_supp_size_circulation {k : ℕ} {g : IntPseudoflow r n} (hg : IsCirculation k g) :
    (supp g).card = 3 * k := by
  rw [card_supp_eq]
  have h1 : (Finset.univ.filter fun a : Fin r => g (.srcToLeft a) = true).card = k := by
    have hs := hg .source; rw [imbalance_source] at hs; omega
  have h2 : (Finset.univ.filter fun p : Fin r × Fin n => g (.bip p.1 p.2) = true).card = k :=
    (isPartialMatching_matchingOfFlow hg).2
  have h3 : (Finset.univ.filter fun b : Fin n => g (.rightToSink b) = true).card = k := by
    have ht := hg .sink; rw [imbalance_sink] at ht; omega
  omega

/-- **Lemma 3.1(ii)** (`lemma:supp_size`, `main.tex:658-665`): for any integral pseudoflow `f` in
`N`, `|supp(f)| ≤ 3k + 3 · totalExcess(f)` (hence `O(k)` whenever `totalExcess(f) = O(k)`). -/
theorem lemma_supp_size_pseudoflow (k : ℕ) (f : IntPseudoflow r n) :
    (supp f).card ≤ 3 * k + 3 * totalExcess k f := by
  rw [card_supp_eq]
  set sL := (Finset.univ.filter fun a : Fin r => f (.srcToLeft a) = true).card
  set sB := (Finset.univ.filter fun p : Fin r × Fin n => f (.bip p.1 p.2) = true).card
  set sR := (Finset.univ.filter fun b : Fin n => f (.rightToSink b) = true).card
  have hdef_src : (-imbalance k f .source).toNat ≤ totalDeficit k f :=
    Finset.single_le_sum (f := fun v => (-imbalance k f v).toNat)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (NetVertex.source : NetVertex r n))
  have hdef_left :
      (-imbalance k f .source).toNat + (∑ a : Fin r, (-imbalance k f (.left a)).toNat) ≤
        totalDeficit k f := by
    unfold totalDeficit
    rw [sum_netVertex]
    omega
  have hexc_sink : (imbalance k f .sink).toNat ≤ totalExcess k f :=
    Finset.single_le_sum (f := fun v => (imbalance k f v).toNat)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (NetVertex.sink : NetVertex r n))
  have hsL : sL ≤ k + (-imbalance k f .source).toNat := by
    have hs := imbalance_source k f
    change imbalance k f .source = (k : ℤ) - (sL : ℤ) at hs
    omega
  have hsB_eq : (sL : ℤ) - (sB : ℤ) = ∑ a : Fin r, imbalance k f (.left a) := by
    have hsum :
        (∑ a : Fin r, imbalance k f (.left a)) =
          (∑ a : Fin r, flowVal (f (.srcToLeft a))) -
            (∑ a : Fin r,
              ((Finset.univ.filter fun b : Fin n => f (.bip a b) = true).card : ℤ)) := by
      simp only [imbalance_left, Finset.sum_sub_distrib]
    rw [hsum, sum_flowVal_eq_card]
    have hbip :
        (∑ a : Fin r, ((Finset.univ.filter fun b : Fin n => f (.bip a b) = true).card : ℤ)) =
          (sB : ℤ) := by
      have h1 :
          (∑ a : Fin r, ((Finset.univ.filter fun b : Fin n => f (.bip a b) = true).card : ℤ)) =
            ∑ a : Fin r, ∑ b : Fin n, flowVal (f (.bip a b)) :=
        Finset.sum_congr rfl fun a _ => (sum_flowVal_eq_card _).symm
      rw [h1, ← Fintype.sum_prod_type', sum_flowVal_eq_card]
    rw [hbip]
  have hsB_neg : -(∑ a : Fin r, imbalance k f (.left a)) ≤
      ((∑ a : Fin r, (-imbalance k f (.left a)).toNat : ℕ) : ℤ) := by
    rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    omega
  have hsB : sB ≤ sL + ∑ a : Fin r, (-imbalance k f (.left a)).toNat := by omega
  have hsR : sR ≤ k + (imbalance k f .sink).toNat := by
    have ht := imbalance_sink k f
    change imbalance k f .sink = (sR : ℤ) - (k : ℤ) at ht
    omega
  have hte := totalExcess_eq_totalDeficit k f
  omega

/-! ### Section 3.2: Residual network, θ-optimality, Lemmas 3.2 and 3.3 -/

/-- Oriented residual arc: either a forward copy (`forward = true`) or backward copy
(`forward = false`) of an underlying network arc. -/
@[ext]
structure ResArc (r n : ℕ) where
  /-- Underlying directed arc in the network `N`. -/
  arc : NetArc r n
  /-- Direction flag (`true` for forward residual arc, `false` for backward residual arc). -/
  forward : Bool
  deriving DecidableEq

/-- Canonical equivalence `ResArc r n ≃ NetArc r n × Bool`. -/
def resArcEquiv (r n : ℕ) : ResArc r n ≃ NetArc r n × Bool where
  toFun e := (e.arc, e.forward)
  invFun p := ⟨p.1, p.2⟩
  left_inv e := by cases e; rfl
  right_inv p := by cases p; rfl

instance instFintypeResArc (r n : ℕ) : Fintype (ResArc r n) :=
  Fintype.ofEquiv _ (resArcEquiv r n).symm

/-- Tail of a residual arc. -/
@[expose] def ResArc.src (e : ResArc r n) : NetVertex r n :=
  if e.forward then e.arc.src else e.arc.dst

@[simp] theorem ResArc.src_mk_true (a : NetArc r n) : (⟨a, true⟩ : ResArc r n).src = a.src := rfl
@[simp] theorem ResArc.src_mk_false (a : NetArc r n) : (⟨a, false⟩ : ResArc r n).src = a.dst := rfl
theorem ResArc.src_eq_ite (e : ResArc r n) : e.src = if e.forward then e.arc.src else e.arc.dst :=
  rfl

/-- Head of a residual arc. -/
@[expose] def ResArc.dst (e : ResArc r n) : NetVertex r n :=
  if e.forward then e.arc.dst else e.arc.src

@[simp] theorem ResArc.dst_mk_true (a : NetArc r n) : (⟨a, true⟩ : ResArc r n).dst = a.dst := rfl
@[simp] theorem ResArc.dst_mk_false (a : NetArc r n) : (⟨a, false⟩ : ResArc r n).dst = a.src := rfl
theorem ResArc.dst_eq_ite (e : ResArc r n) : e.dst = if e.forward then e.arc.dst else e.arc.src :=
  rfl

/-- Reverse of a residual arc. -/
@[expose] def ResArc.rev (e : ResArc r n) : ResArc r n :=
  ⟨e.arc, !e.forward⟩

@[simp] theorem ResArc.rev_arc (e : ResArc r n) : e.rev.arc = e.arc := rfl
@[simp] theorem ResArc.rev_forward (e : ResArc r n) : e.rev.forward = !e.forward := rfl
theorem ResArc.rev_eq (e : ResArc r n) : e.rev = ⟨e.arc, !e.forward⟩ := rfl

/-- Membership of a residual arc in the residual network `N_f` (`main.tex` §3.2). -/
@[expose] def ResArc.inResidual (f : IntPseudoflow r n) (e : ResArc r n) : Prop :=
  if e.forward then f e.arc = false else f e.arc = true

@[simp] theorem ResArc.inResidual_mk_true (f : IntPseudoflow r n) (a : NetArc r n) :
    (⟨a, true⟩ : ResArc r n).inResidual f ↔ f a = false := Iff.rfl
@[simp] theorem ResArc.inResidual_mk_false (f : IntPseudoflow r n) (a : NetArc r n) :
    (⟨a, false⟩ : ResArc r n).inResidual f ↔ f a = true := Iff.rfl
theorem ResArc.inResidual_eq_ite (f : IntPseudoflow r n) (e : ResArc r n) :
    e.inResidual f = if e.forward then f e.arc = false else f e.arc = true := rfl

/-- Reduced cost `c_π(v → w) = c(v → w) - π(v) + π(w)` on an arc of `N`. -/
@[expose] def NetArc.reducedCost (c : Fin r × Fin n → ℝ) (π : NetVertex r n → ℝ)
    (e : NetArc r n) : ℝ :=
  e.cost c - π e.src + π e.dst

theorem NetArc.reducedCost_eq (c : Fin r × Fin n → ℝ) (π : NetVertex r n → ℝ) (e : NetArc r n) :
    e.reducedCost c π = e.cost c - π e.src + π e.dst := rfl
@[simp] theorem NetArc.reducedCost_srcToLeft (c : Fin r × Fin n → ℝ) (π : NetVertex r n → ℝ)
    (a : Fin r) : (NetArc.srcToLeft a).reducedCost c π = -π .source + π (.left a) := by
  simp [NetArc.reducedCost]
@[simp] theorem NetArc.reducedCost_bip (c : Fin r × Fin n → ℝ) (π : NetVertex r n → ℝ)
    (a : Fin r) (b : Fin n) :
    (NetArc.bip a b).reducedCost c π = c (a, b) - π (.left a) + π (.right b) := rfl
@[simp] theorem NetArc.reducedCost_rightToSink (c : Fin r × Fin n → ℝ) (π : NetVertex r n → ℝ)
    (b : Fin n) : (NetArc.rightToSink b).reducedCost c π = -π (.right b) + π .sink := by
  simp [NetArc.reducedCost]

/-- Reduced cost on a residual arc: `c_π(e)` if forward, `-c_π(e)` if backward. -/
@[expose] def ResArc.reducedCost (c : Fin r × Fin n → ℝ) (π : NetVertex r n → ℝ)
    (e : ResArc r n) : ℝ :=
  if e.forward then e.arc.reducedCost c π else -e.arc.reducedCost c π

@[simp] theorem ResArc.reducedCost_mk_true (c : Fin r × Fin n → ℝ) (π : NetVertex r n → ℝ)
    (a : NetArc r n) : (⟨a, true⟩ : ResArc r n).reducedCost c π = a.reducedCost c π := rfl
@[simp] theorem ResArc.reducedCost_mk_false (c : Fin r × Fin n → ℝ) (π : NetVertex r n → ℝ)
    (a : NetArc r n) : (⟨a, false⟩ : ResArc r n).reducedCost c π = -a.reducedCost c π := rfl
theorem ResArc.reducedCost_eq_ite (c : Fin r × Fin n → ℝ) (π : NetVertex r n → ℝ)
    (e : ResArc r n) :
    e.reducedCost c π = if e.forward then e.arc.reducedCost c π else -e.arc.reducedCost c π := rfl

theorem ResArc.reducedCost_rev (c : Fin r × Fin n → ℝ) (π : NetVertex r n → ℝ) (e : ResArc r n) :
    e.rev.reducedCost c π = -e.reducedCost c π := by
  cases hf : e.forward <;> simp [ResArc.rev, ResArc.reducedCost, hf]

/-- `(f, π)` is `θ`-optimal if every residual arc in `N_f` has reduced cost `≥ -θ`. -/
@[expose] def IsThetaOptimal (c : Fin r × Fin n → ℝ) (θ : ℝ) (f : IntPseudoflow r n)
    (π : NetVertex r n → ℝ) : Prop :=
  ∀ e : ResArc r n, e.inResidual f → -θ ≤ e.reducedCost c π

/-- An integral residual pseudoflow `g` on `N_f`. -/
abbrev ResPseudoflow (r n : ℕ) := ResArc r n → Bool

/-- A residual pseudoflow `g` is admissible for `(f, π)` if every active arc of `g` lies in `N_f`
and has nonpositive reduced cost `c_π(e) ≤ 0`. -/
@[expose] def IsAdmissibleResFlow (c : Fin r × Fin n → ℝ) (f : IntPseudoflow r n)
    (π : NetVertex r n → ℝ) (g : ResPseudoflow r n) : Prop :=
  ∀ e : ResArc r n, g e = true → e.inResidual f ∧ e.reducedCost c π ≤ 0

/-- Augment `f` by an integral residual pseudoflow `g` (`main.tex` §3.2). -/
@[expose] def augmentFlow (f : IntPseudoflow r n) (g : ResPseudoflow r n) : IntPseudoflow r n :=
  fun e =>
    if g ⟨e, true⟩ && !f e then true
    else if g ⟨e, false⟩ && f e then false
    else f e

theorem augmentFlow_eq_ite (f : IntPseudoflow r n) (g : ResPseudoflow r n) (e : NetArc r n) :
    augmentFlow f g e =
      if g ⟨e, true⟩ && !f e then true
      else if g ⟨e, false⟩ && f e then false
      else f e := rfl

/-- **Lemma 3.2** (`lemma:eps_opt_preserve`, `main.tex:743-748`): augmenting a `θ`-optimal
pseudoflow `f` by any admissible residual pseudoflow `g` preserves `θ`-optimality with respect
to the same potential `π`. -/
theorem lemma_eps_opt_preserve {c : Fin r × Fin n → ℝ} {θ : ℝ} (hθ : 0 ≤ θ)
    {f : IntPseudoflow r n} {π : NetVertex r n → ℝ} {g : ResPseudoflow r n}
    (hopt : IsThetaOptimal c θ f π) (hg : IsAdmissibleResFlow c f π g) :
    IsThetaOptimal c θ (augmentFlow f g) π := by
  intro e he
  rcases e with ⟨a, fwd⟩
  cases fwd
  · simp only [ResArc.inResidual, Bool.false_eq_true, ↓reduceIte, augmentFlow] at he
    by_cases hfa : f a = true
    · exact hopt ⟨a, false⟩ (by simp [ResArc.inResidual, hfa])
    · have hfa' : f a = false := Bool.eq_false_iff.mpr hfa
      simp only [hfa', Bool.not_false, Bool.and_true, Bool.and_false] at he
      have hgf : g ⟨a, true⟩ = true := by
        cases h : g ⟨a, true⟩ <;> simp [h] at he ⊢
      have hadm := (hg ⟨a, true⟩ hgf).2
      simp only [ResArc.reducedCost, ↓reduceIte, Bool.false_eq_true] at hadm ⊢
      linarith
  · simp only [ResArc.inResidual, ↓reduceIte, augmentFlow] at he
    by_cases hfa : f a = false
    · exact hopt ⟨a, true⟩ (by simp [ResArc.inResidual, hfa])
    · have hfa' : f a = true := Bool.eq_true_of_not_eq_false hfa
      simp only [hfa', Bool.not_true, Bool.and_false, Bool.and_true] at he
      have hgb : g ⟨a, false⟩ = true := by
        cases h : g ⟨a, false⟩ <;> simp [h] at he ⊢
      have hadm := (hg ⟨a, false⟩ hgb).2
      simp only [ResArc.reducedCost, ↓reduceIte, Bool.false_eq_true] at hadm ⊢
      linarith

private theorem sum_flow_potential_diff {k : ℕ} {f : IntPseudoflow r n} (hf : IsCirculation k f)
    (π : NetVertex r n → ℝ) :
    (∑ e : NetArc r n, (flowVal (f e) : ℝ) * (π e.dst - π e.src)) =
      (k : ℝ) * (π .sink - π .source) := by
  have h1 :
      (∑ e : NetArc r n, (flowVal (f e) : ℝ) * (π e.dst - π e.src)) =
        ∑ v : NetVertex r n,
          π v * ((∑ e ∈ Finset.univ.filter (fun e : NetArc r n => e.dst = v),
              (flowVal (f e) : ℝ)) -
            (∑ e ∈ Finset.univ.filter (fun e : NetArc r n => e.src = v),
              (flowVal (f e) : ℝ))) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp [mul_comm]
    · simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp [mul_comm]
  rw [h1]
  have h2 :
      ∀ v : NetVertex r n,
        (∑ e ∈ Finset.univ.filter (fun e : NetArc r n => e.dst = v), (flowVal (f e) : ℝ)) -
          (∑ e ∈ Finset.univ.filter (fun e : NetArc r n => e.src = v), (flowVal (f e) : ℝ)) =
          -(supply k v : ℝ) := by
    intro v
    have hbal : (imbalance k f v : ℝ) = 0 := by exact_mod_cast hf v
    unfold imbalance at hbal
    push_cast at hbal
    linarith
  simp_rw [h2]
  rw [sum_netVertex]
  simp [supply]
  ring

private theorem flowCost_eq_sum_flowVal (c : Fin r × Fin n → ℝ) (f : IntPseudoflow r n) :
    flowCost c f = ∑ e : NetArc r n, (flowVal (f e) : ℝ) * e.cost c := by
  unfold flowCost supp
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  cases f e <;> simp [flowVal]

/-- **Lemma 3.3** (`lemma:goldberg_cost_add`, `main.tex:753-758`): if `f` is a `θ`-optimal
integral circulation (`0 ≤ θ`) and `fStar` is any integral circulation of the same size `k`,
then `cost(f) ≤ cost(fStar) + 6kθ`. -/
theorem lemma_goldberg_cost_add {c : Fin r × Fin n → ℝ} {θ : ℝ} (hθ : 0 ≤ θ) {k : ℕ}
    {f fStar : IntPseudoflow r n} {π : NetVertex r n → ℝ}
    (hf : IsCirculation k f) (hopt : IsThetaOptimal c θ f π) (hfStar : IsCirculation k fStar) :
    flowCost c f ≤ flowCost c fStar + 6 * (k : ℝ) * θ := by
  have hdiff :
      flowCost c fStar - flowCost c f =
        ∑ e : NetArc r n, ((flowVal (fStar e) : ℝ) - (flowVal (f e) : ℝ)) * e.reducedCost c π := by
    rw [flowCost_eq_sum_flowVal, flowCost_eq_sum_flowVal]
    have hpot :
        (∑ e : NetArc r n,
            ((flowVal (fStar e) : ℝ) - (flowVal (f e) : ℝ)) * (π e.dst - π e.src)) = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [sum_flow_potential_diff hfStar π, sum_flow_potential_diff hf π, sub_self]
    have hexpand :
        (∑ e : NetArc r n,
            ((flowVal (fStar e) : ℝ) - (flowVal (f e) : ℝ)) * e.reducedCost c π) =
          (∑ e : NetArc r n, ((flowVal (fStar e) : ℝ) - (flowVal (f e) : ℝ)) * e.cost c) +
          (∑ e : NetArc r n,
            ((flowVal (fStar e) : ℝ) - (flowVal (f e) : ℝ)) * (π e.dst - π e.src)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [NetArc.reducedCost]
      ring
    rw [hexpand, hpot, add_zero, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => by ring
  have hlb :
      -(∑ e : NetArc r n, ((flowVal (fStar e) : ℝ) + (flowVal (f e) : ℝ)) * θ) ≤
        ∑ e : NetArc r n, ((flowVal (fStar e) : ℝ) - (flowVal (f e) : ℝ)) * e.reducedCost c π := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    cases hfs : fStar e <;> cases hfe : f e
    · simp [flowVal]
    · have hback := hopt ⟨e, false⟩ (by simp [ResArc.inResidual, hfe])
      simp only [ResArc.reducedCost, Bool.false_eq_true, ↓reduceIte] at hback
      simp only [flowVal, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, Int.cast_one]
      linarith
    · have hfwd := hopt ⟨e, true⟩ (by simp [ResArc.inResidual, hfe])
      simp only [ResArc.reducedCost, ↓reduceIte] at hfwd
      simp only [flowVal, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, Int.cast_one]
      linarith
    · simp only [flowVal, ↓reduceIte, Int.cast_one, sub_self, zero_mul]
      linarith
  have hsum_supp :
      (∑ e : NetArc r n, ((flowVal (fStar e) : ℝ) + (flowVal (f e) : ℝ)) * θ) =
        6 * (k : ℝ) * θ := by
    rw [← Finset.sum_mul, Finset.sum_add_distrib]
    have hcard : ∀ h : IntPseudoflow r n, IsCirculation k h →
        (∑ e : NetArc r n, (flowVal (h e) : ℝ)) = 3 * (k : ℝ) := by
      intro h hh
      have h1 : (∑ e : NetArc r n, flowVal (h e)) = ((supp h).card : ℤ) := by
        rw [supp, sum_flowVal_eq_card]
      have h2 : (∑ e : NetArc r n, (flowVal (h e) : ℝ)) = ((supp h).card : ℝ) := by
        exact_mod_cast h1
      rw [h2, lemma_supp_size_circulation hh]
      push_cast
      ring
    rw [hcard fStar hfStar, hcard f hf]
    ring
  linarith

end

end Papers.arxiv_1903_09358

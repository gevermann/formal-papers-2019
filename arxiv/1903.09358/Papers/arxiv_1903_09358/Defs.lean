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

public import CslibFrontier.Algorithms.Lean.MaxFlow.WeightedMatching
public import CslibFrontier.DataStructure.StateTransition.CostHoare
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
import CslibFrontier.DataStructure.StateTransition.TotalCost
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Geometric Partial Matching and Planar Transportation

Shared definitions and foundational lemmas for `arXiv:1903.09358` (*Efficient Algorithms for
Geometric Partial Matching*, by Pankaj K. Agarwal, Hsien-Chih Chang, and Allen Xiao,
`main.tex` §1–§4).

## Main definitions

* `lpDist`, `lpDistPow`: planar $L_p$-distance $\|x - y\|_p$ and its $q$-th power
  $c(x, y) = \|x - y\|_p^q$ on `EuclideanSpace ℝ (Fin 2)` for positive integers `p q : ℕ+`.
* `IsPartialMatching`, `IsMinCostPartialMatching`, `IsApproxMinCostPartialMatching`:
  size-`k` partial matchings and exact / `(1 + ε)`-approximate optimality, built directly on
  `Cslib.Algorithms.Lean.MaxFlow.IsMatching` and `matchingCost`.
* `SupplyDemand`, `TransportMap`, `TransportMap.cost`, `IsOptimalTransportMap`:
  planar transportation problem with integral supply-demand $\phi : A \cup B \to \mathbb{Z}$
  and real-valued transportation maps $\tau : A \times B \to \mathbb{R}_{\ge 0}$.
* `BcpState`, `BcpOp`, `bcpSpec`, `MultiBcpOp`, `multiBcpSpec`, `multiBcpCharge`:
  abstract `StateTransitionSpec` interfaces for dynamic additively weighted bichromatic
  closest pair (BCP) data structures and indexed families of BCP structures.

## Main results

* `lpDist_triangle`, `lpDistPow_le_of_chain`: Minkowski triangle inequality and path-power bound.
* `isOptimalTransportMap_of_compSlackness`: LP weak duality / complementary slackness optimality
  for real-valued transportation maps.
* `bcpQuery_eq_none_iff`, `bcpQuery_some_mem`, `bcpQuery_some_min`: exactness of the BCP
  transition function.
* `totalCost_multiBcp_le`: bounding `StateTransitionSpec.totalCost` by operation counts.
-/

public section

namespace Papers.arxiv_1903_09358

open Cslib.Algorithms.Lean.MaxFlow Cslib.DataStructure

/-! ### Planar $L_p$-norm powers -/

section PlanarCost

/-- The $L_p$-distance $\|x - y\|_p$ between two planar points `x y : EuclideanSpace ℝ (Fin 2)`
for a positive integer `p : ℕ+`. -/
noncomputable def lpDist (p : ℕ+) (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  have : Fact (1 ≤ ((p : ℕ) : ENNReal)) := ⟨by exact_mod_cast p.pos⟩
  dist (WithLp.toLp ((p : ℕ) : ENNReal) x.ofLp) (WithLp.toLp ((p : ℕ) : ENNReal) y.ofLp)

/-- The edge cost $c(x, y) = \|x - y\|_p^q$ on `EuclideanSpace ℝ (Fin 2)` for positive integers
`p q : ℕ+` (`main.tex` L225, L243). -/
@[expose] noncomputable def lpDistPow (p q : ℕ+) (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (lpDist p x y) ^ (q : ℕ)

/-- Formula for `lpDistPow` in terms of `lpDist`. -/
theorem lpDistPow_eq_pow (p q : ℕ+) (x y : EuclideanSpace ℝ (Fin 2)) :
    lpDistPow p q x y = (lpDist p x y) ^ (q : ℕ) := rfl

/-- Nonnegativity of `lpDist`. -/
theorem lpDist_nonneg (p : ℕ+) (x y : EuclideanSpace ℝ (Fin 2)) : 0 ≤ lpDist p x y := by
  have : Fact (1 ≤ ((p : ℕ) : ENNReal)) := ⟨by exact_mod_cast p.pos⟩
  exact dist_nonneg

/-- Zero self-distance for `lpDist`. -/
@[simp]
theorem lpDist_self (p : ℕ+) (x : EuclideanSpace ℝ (Fin 2)) : lpDist p x x = 0 := by
  have : Fact (1 ≤ ((p : ℕ) : ENNReal)) := ⟨by exact_mod_cast p.pos⟩
  exact dist_self _

/-- Symmetry of `lpDist`. -/
theorem lpDist_comm (p : ℕ+) (x y : EuclideanSpace ℝ (Fin 2)) :
    lpDist p x y = lpDist p y x := by
  have : Fact (1 ≤ ((p : ℕ) : ENNReal)) := ⟨by exact_mod_cast p.pos⟩
  exact dist_comm _ _

/-- Triangle inequality for `lpDist` (Minkowski inequality). -/
theorem lpDist_triangle (p : ℕ+) (x y z : EuclideanSpace ℝ (Fin 2)) :
    lpDist p x z ≤ lpDist p x y + lpDist p y z := by
  have : Fact (1 ≤ ((p : ℕ) : ENNReal)) := ⟨by exact_mod_cast p.pos⟩
  exact dist_triangle _ _ _

/-- For two points on the same horizontal line (`x 1 = y 1`), `lpDist p x y = |x 0 - y 0|`
for every positive integer `p : ℕ+`. -/
theorem lpDist_eq_abs_of_snd_eq (p : ℕ+) {x y : EuclideanSpace ℝ (Fin 2)} (h : x 1 = y 1) :
    lpDist p x y = |x 0 - y 0| := by
  have hp_pos : (0 : ℝ) < (((p : ℕ) : ENNReal)).toReal := by
    rw [ENNReal.toReal_natCast]
    exact_mod_cast p.pos
  have : Fact (1 ≤ ((p : ℕ) : ENNReal)) := ⟨by exact_mod_cast p.pos⟩
  dsimp only [lpDist]
  rw [PiLp.dist_eq_sum hp_pos]
  simp only [Fin.sum_univ_two, Real.dist_eq, h, sub_self, abs_zero]
  rw [Real.zero_rpow (ne_of_gt hp_pos), add_zero, ← Real.rpow_mul (abs_nonneg _),
    mul_one_div_cancel (ne_of_gt hp_pos), Real.rpow_one]

/-- Nonnegativity of `lpDistPow`. -/
theorem lpDistPow_nonneg (p q : ℕ+) (x y : EuclideanSpace ℝ (Fin 2)) : 0 ≤ lpDistPow p q x y :=
  pow_nonneg (lpDist_nonneg p x y) _

/-- Zero self-cost for `lpDistPow`. -/
@[simp]
theorem lpDistPow_self (p q : ℕ+) (x : EuclideanSpace ℝ (Fin 2)) : lpDistPow p q x x = 0 := by
  simp only [lpDistPow, lpDist_self, zero_pow q.ne_zero]

/-- Symmetry of `lpDistPow`. -/
theorem lpDistPow_comm (p q : ℕ+) (x y : EuclideanSpace ℝ (Fin 2)) :
    lpDistPow p q x y = lpDistPow p q y x := by
  simp only [lpDistPow, lpDist_comm]

/-- For `q = 1`, `lpDistPow p 1 x y = lpDist p x y`. -/
@[simp]
theorem lpDistPow_one (p : ℕ+) (x y : EuclideanSpace ℝ (Fin 2)) :
    lpDistPow p 1 x y = lpDist p x y := by
  simp [lpDistPow]

/-- Inductively summing `lpDist` along a finite vertex chain. -/
theorem lpDist_le_sum_chain (p : ℕ+) :
    ∀ {L : ℕ} (v : Fin (L + 1) → EuclideanSpace ℝ (Fin 2)),
      lpDist p (v 0) (v (Fin.last L)) ≤ ∑ i : Fin L, lpDist p (v i.castSucc) (v i.succ)
  | 0, v => by simp
  | L + 1, v => by
    have ih := lpDist_le_sum_chain p (fun i : Fin (L + 1) => v i.castSucc)
    have htri := lpDist_triangle p (v 0) (v (Fin.last L).castSucc) (v (Fin.last (L + 1)))
    have h0 : (0 : Fin (L + 1)).castSucc = (0 : Fin (L + 2)) := Fin.castSucc_zero
    have hstep : ∀ i : Fin L, (i.succ).castSucc = (i.castSucc).succ := fun i => by
      ext; simp
    rw [h0] at ih
    simp_rw [hstep] at ih
    rw [Fin.sum_univ_castSucc]
    have hlast : (Fin.last L).succ = Fin.last (L + 1) := rfl
    rw [hlast]
    linarith

/-- Path-power inequality: if every step of a chain of length `L` has `lpDistPow p q ≤ M`,
then the endpoints satisfy `lpDistPow p q (v 0) (v (Fin.last L)) ≤ L^q * M`. -/
theorem lpDistPow_le_of_chain (p q : ℕ+) {L : ℕ} (v : Fin (L + 1) → EuclideanSpace ℝ (Fin 2))
    {M : ℝ} (hstep : ∀ i : Fin L, lpDistPow p q (v i.castSucc) (v i.succ) ≤ M) :
    lpDistPow p q (v 0) (v (Fin.last L)) ≤ (L : ℝ) ^ (q : ℕ) * M := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [lpDistPow_self]
  · have hne : (Finset.univ : Finset (Fin L)).Nonempty :=
      ⟨⟨0, hL⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin L => lpDist p (v i.castSucc) (v i.succ)) hne
    set d := lpDist p (v i₀.castSucc) (v i₀.succ) with hd_def
    have hsum : ∑ i : Fin L, lpDist p (v i.castSucc) (v i.succ) ≤ (L : ℝ) * d := by
      calc ∑ i : Fin L, lpDist p (v i.castSucc) (v i.succ)
          ≤ ∑ _i : Fin L, d := Finset.sum_le_sum fun i _ => hi₀ i (Finset.mem_univ i)
        _ = (L : ℝ) * d := by simp
    have hdist : lpDist p (v 0) (v (Fin.last L)) ≤ (L : ℝ) * d :=
      (lpDist_le_sum_chain p v).trans hsum
    have hpow : (lpDist p (v 0) (v (Fin.last L))) ^ (q : ℕ) ≤ ((L : ℝ) * d) ^ (q : ℕ) :=
      pow_le_pow_left₀ (lpDist_nonneg p _ _) hdist (q : ℕ)
    calc lpDistPow p q (v 0) (v (Fin.last L))
        ≤ (L : ℝ) ^ (q : ℕ) * d ^ (q : ℕ) := by simpa [lpDistPow, mul_pow] using hpow
      _ ≤ (L : ℝ) ^ (q : ℕ) * M := by
          gcongr
          exact hstep i₀

end PlanarCost

/-! ### Bipartite partial matchings -/

section PartialMatching

variable {ιA ιB : Type*}

/-- A partial matching of size `k` in the complete bipartite graph `ιA × ιB`
(`main.tex` L224, L245–L249). -/
@[expose] def IsPartialMatching (k : ℕ) (M : Finset (ιA × ιB)) : Prop :=
  IsMatching (fun _ : ιA × ιB => true) M ∧ M.card = k

/-- A minimum-cost partial matching of size `k` under cost function `c : ιA × ιB → ℝ`. -/
@[expose] def IsMinCostPartialMatching (c : ιA × ιB → ℝ) (k : ℕ) (M : Finset (ιA × ιB)) : Prop :=
  IsPartialMatching k M ∧
    ∀ M', IsPartialMatching k M' → matchingCost c M ≤ matchingCost c M'

/-- A `(1 + ε)`-approximate minimum-cost partial matching of size `k` under cost `c`. -/
@[expose] def IsApproxMinCostPartialMatching (c : ιA × ιB → ℝ) (k : ℕ) (ε : ℝ)
    (M : Finset (ιA × ιB)) : Prop :=
  IsPartialMatching k M ∧
    ∀ M', IsPartialMatching k M' → matchingCost c M ≤ (1 + ε) * matchingCost c M'

/-- Image of a matching under a pair of equivalences on the two sides of the bipartition. -/
def mapMatching {ιA' ιB' : Type*} (eA : ιA ≃ ιA') (eB : ιB ≃ ιB')
    (M : Finset (ιA × ιB)) : Finset (ιA' × ιB') :=
  M.map (Equiv.prodCongr eA eB).toEmbedding

/-- `mapMatching` preserves cardinality. -/
@[simp]
theorem card_mapMatching {ιA' ιB' : Type*} (eA : ιA ≃ ιA') (eB : ιB ≃ ιB')
    (M : Finset (ιA × ιB)) : (mapMatching eA eB M).card = M.card :=
  Finset.card_map _

/-- `mapMatching` preserves `IsPartialMatching`. -/
theorem isPartialMatching_mapMatching_iff {ιA' ιB' : Type*} (eA : ιA ≃ ιA') (eB : ιB ≃ ιB')
    {k : ℕ} {M : Finset (ιA × ιB)} :
    IsPartialMatching k (mapMatching eA eB M) ↔ IsPartialMatching k M := by
  constructor
  · rintro ⟨⟨_, hinjL, hinjR⟩, hcard⟩
    refine ⟨⟨fun _ _ => rfl, ?_, ?_⟩, by simpa using hcard⟩
    · intro u v₁ v₂ h₁ h₂
      have h₁' : (eA u, eB v₁) ∈ mapMatching eA eB M := by simpa [mapMatching] using h₁
      have h₂' : (eA u, eB v₂) ∈ mapMatching eA eB M := by simpa [mapMatching] using h₂
      exact eB.injective (hinjL (eA u) (eB v₁) (eB v₂) h₁' h₂')
    · intro u₁ u₂ v h₁ h₂
      have h₁' : (eA u₁, eB v) ∈ mapMatching eA eB M := by simpa [mapMatching] using h₁
      have h₂' : (eA u₂, eB v) ∈ mapMatching eA eB M := by simpa [mapMatching] using h₂
      exact eA.injective (hinjR (eA u₁) (eA u₂) (eB v) h₁' h₂')
  · rintro ⟨⟨_, hinjL, hinjR⟩, hcard⟩
    refine ⟨⟨fun _ _ => rfl, ?_, ?_⟩, by simpa using hcard⟩
    · intro u v₁ v₂ h₁ h₂
      rcases Finset.mem_map.mp h₁ with ⟨⟨u₁, w₁⟩, hm₁, heq₁⟩
      rcases Finset.mem_map.mp h₂ with ⟨⟨u₂, w₂⟩, hm₂, heq₂⟩
      simp only [Equiv.toEmbedding_apply, Equiv.prodCongr_apply, Prod.map_apply, Prod.mk.injEq]
        at heq₁ heq₂
      have hu : u₁ = u₂ := eA.injective (heq₁.1.trans heq₂.1.symm)
      subst hu
      have hw : w₁ = w₂ := hinjL u₁ w₁ w₂ hm₁ hm₂
      rw [← heq₁.2, ← heq₂.2, hw]
    · intro u₁ u₂ v h₁ h₂
      rcases Finset.mem_map.mp h₁ with ⟨⟨a₁, w₁⟩, hm₁, heq₁⟩
      rcases Finset.mem_map.mp h₂ with ⟨⟨a₂, w₂⟩, hm₂, heq₂⟩
      simp only [Equiv.toEmbedding_apply, Equiv.prodCongr_apply, Prod.map_apply, Prod.mk.injEq]
        at heq₁ heq₂
      have hw : w₁ = w₂ := eB.injective (heq₁.2.trans heq₂.2.symm)
      subst hw
      have ha : a₁ = a₂ := hinjR a₁ a₂ w₁ hm₁ hm₂
      rw [← heq₁.1, ← heq₂.1, ha]

/-- `mapMatching` preserves `matchingCost` under transported costs. -/
theorem matchingCost_mapMatching {ιA' ιB' : Type*} (eA : ιA ≃ ιA') (eB : ιB ≃ ιB')
    (c' : ιA' × ιB' → ℝ) (M : Finset (ιA × ιB)) :
    matchingCost c' (mapMatching eA eB M) =
      matchingCost (fun p => c' (eA p.1, eB p.2)) M := by
  simp only [matchingCost, mapMatching, Finset.sum_map, Equiv.toEmbedding_apply,
    Equiv.prodCongr_apply]
  rfl

/-- Transporting `IsMinCostPartialMatching` across side equivalences. -/
theorem isMinCostPartialMatching_mapMatching {ιA' ιB' : Type*} (eA : ιA ≃ ιA') (eB : ιB ≃ ιB')
    {c' : ιA' × ιB' → ℝ} {k : ℕ} {M : Finset (ιA × ιB)}
    (hM : IsMinCostPartialMatching (fun p => c' (eA p.1, eB p.2)) k M) :
    IsMinCostPartialMatching c' k (mapMatching eA eB M) := by
  refine ⟨(isPartialMatching_mapMatching_iff eA eB).mpr hM.1, fun M' hM' => ?_⟩
  let M₀ := mapMatching eA.symm eB.symm M'
  have hM₀ : IsPartialMatching k M₀ :=
    (isPartialMatching_mapMatching_iff eA.symm eB.symm).mpr hM'
  have hle := hM.2 M₀ hM₀
  have hmap : mapMatching eA eB M₀ = M' := by
    ext ⟨a, b⟩
    simp [M₀, mapMatching]
  rw [matchingCost_mapMatching, ← hmap, matchingCost_mapMatching]
  exact hle

/-- Transporting `IsApproxMinCostPartialMatching` across side equivalences. -/
theorem isApproxMinCostPartialMatching_mapMatching {ιA' ιB' : Type*} (eA : ιA ≃ ιA')
    (eB : ιB ≃ ιB') {c' : ιA' × ιB' → ℝ} {k : ℕ} {ε : ℝ} {M : Finset (ιA × ιB)}
    (hM : IsApproxMinCostPartialMatching (fun p => c' (eA p.1, eB p.2)) k ε M) :
    IsApproxMinCostPartialMatching c' k ε (mapMatching eA eB M) := by
  refine ⟨(isPartialMatching_mapMatching_iff eA eB).mpr hM.1, fun M' hM' => ?_⟩
  let M₀ := mapMatching eA.symm eB.symm M'
  have hM₀ : IsPartialMatching k M₀ :=
    (isPartialMatching_mapMatching_iff eA.symm eB.symm).mpr hM'
  have hle := hM.2 M₀ hM₀
  have hmap : mapMatching eA eB M₀ = M' := by
    ext ⟨a, b⟩
    simp [M₀, mapMatching]
  rw [matchingCost_mapMatching, ← hmap, matchingCost_mapMatching]
  exact hle

/-- Matching cost for planar point sets `A B : Finset (EuclideanSpace ℝ (Fin 2))`. -/
@[expose] noncomputable def planarCost (p q : ℕ+) (A B : Finset (EuclideanSpace ℝ (Fin 2))) :
    ↥A × ↥B → ℝ :=
  fun e => lpDistPow p q e.1.1 e.2.1

end PartialMatching

/-! ### Transportation problem -/

section Transportation

/-- Integral supply-demand function $\phi : A \cup B \to \mathbb{Z}$ with positive supplies
on `ιA`, negative demands on `ιB`, and total supply equal to total demand (`main.tex` L255–L257). -/
@[ext]
structure SupplyDemand (ιA ιB : Type*) [Fintype ιA] [Fintype ιB] where
  /-- Positive integral supplies on `ιA`. -/
  supplyA : ιA → ℤ
  /-- Negative integral demands on `ιB`. -/
  demandB : ιB → ℤ
  /-- Every point in `ιA` has positive supply. -/
  supplyA_pos : ∀ a, 0 < supplyA a
  /-- Every point in `ιB` has negative demand. -/
  demandB_neg : ∀ b, demandB b < 0
  /-- Total supply equals minus total demand. -/
  balanced : ∑ a, supplyA a = - ∑ b, demandB b

/-- A real-valued transportation map $\tau : \iota_A \times \iota_B \to \mathbb{R}_{\ge 0}$
satisfying the supply-demand constraints (`main.tex` L259–L261). -/
@[ext]
structure TransportMap {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] (sd : SupplyDemand ιA ιB) where
  /-- Nonnegative flow sent from `a` to `b`. -/
  val : ιA → ιB → ℝ
  /-- Every flow entry is nonnegative. -/
  nonneg : ∀ a b, 0 ≤ val a b
  /-- Outflow from each `a ∈ ιA` equals `sd.supplyA a`. -/
  row_sum : ∀ a, ∑ b, val a b = (sd.supplyA a : ℝ)
  /-- Inflow to each `b ∈ ιB` equals `-sd.demandB b`. -/
  col_sum : ∀ b, ∑ a, val a b = -(sd.demandB b : ℝ)

/-- Total cost $\sum_{(a, b)} c(a, b) \cdot \tau(a, b)$ of a transportation map
(`main.tex` L264). -/
@[expose] def TransportMap.cost {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {sd : SupplyDemand ιA ιB} (c : ιA × ιB → ℝ) (τ : TransportMap sd) : ℝ :=
  ∑ a, ∑ b, c (a, b) * τ.val a b

/-- Sum formula for `TransportMap.cost`. -/
theorem TransportMap.cost_eq_sum {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {sd : SupplyDemand ιA ιB} (c : ιA × ιB → ℝ) (τ : TransportMap sd) :
    τ.cost c = ∑ a, ∑ b, c (a, b) * τ.val a b := rfl

/-- A transportation map of minimum cost among all real-valued transportation maps. -/
@[expose] def IsOptimalTransportMap {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {sd : SupplyDemand ιA ιB} (c : ιA × ιB → ℝ) (τ : TransportMap sd) : Prop :=
  ∀ τ' : TransportMap sd, τ.cost c ≤ τ'.cost c

/-- Complementary slackness / LP weak duality: if a transportation map `τ` and node potentials
`πA`, `πB` satisfy `c (a, b) - πA a + πB b ≥ 0` everywhere and `= 0` on the support of `τ`,
then `τ` is an optimal real-valued transportation map. -/
theorem isOptimalTransportMap_of_compSlackness {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {sd : SupplyDemand ιA ιB} {c : ιA × ιB → ℝ} (τ : TransportMap sd)
    (πA : ιA → ℝ) (πB : ιB → ℝ)
    (hfeas : ∀ a b, 0 ≤ c (a, b) - πA a + πB b)
    (hslack : ∀ a b, 0 < τ.val a b → c (a, b) - πA a + πB b = 0) :
    IsOptimalTransportMap c τ := by
  intro τ'
  have hpot : ∀ t : TransportMap sd,
      ∑ a, ∑ b, (πA a - πB b) * t.val a b =
        ∑ a, πA a * (sd.supplyA a : ℝ) + ∑ b, πB b * (sd.demandB b : ℝ) := by
    intro t
    have h1 : ∑ a, ∑ b, (πA a - πB b) * t.val a b =
        (∑ a, ∑ b, πA a * t.val a b) - ∑ a, ∑ b, πB b * t.val a b := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    rw [h1]
    have hA : ∑ a, ∑ b, πA a * t.val a b = ∑ a, πA a * (sd.supplyA a : ℝ) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.mul_sum, t.row_sum a]
    have hB : ∑ a, ∑ b, πB b * t.val a b = - ∑ b, πB b * (sd.demandB b : ℝ) := by
      rw [Finset.sum_comm]
      have : ∑ b, ∑ a, πB b * t.val a b = ∑ b, -(πB b * (sd.demandB b : ℝ)) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.mul_sum, t.col_sum b, mul_neg]
      rw [this, Finset.sum_neg_distrib]
    rw [hA, hB, sub_neg_eq_add]
  have hτ_eq : τ.cost c = ∑ a, ∑ b, (πA a - πB b) * τ.val a b := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rcases eq_or_lt_of_le (τ.nonneg a b) with h0 | hpos
    · simp [← h0]
    · have hs := hslack a b hpos
      have hc : c (a, b) = πA a - πB b := by linarith
      rw [hc]
  have hτ'_ge : ∑ a, ∑ b, (πA a - πB b) * τ'.val a b ≤ τ'.cost c := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have hc : πA a - πB b ≤ c (a, b) := by linarith [hfeas a b]
    exact mul_le_mul_of_nonneg_right hc (τ'.nonneg a b)
  rw [hτ_eq, hpot τ, ← hpot τ']
  exact hτ'_ge

/-- Transport `SupplyDemand` across side equivalences. -/
def SupplyDemand.map {ιA ιB ιA' ιB' : Type*} [Fintype ιA] [Fintype ιB]
    [Fintype ιA'] [Fintype ιB'] (eA : ιA ≃ ιA') (eB : ιB ≃ ιB')
    (sd : SupplyDemand ιA ιB) : SupplyDemand ιA' ιB' where
  supplyA a' := sd.supplyA (eA.symm a')
  demandB b' := sd.demandB (eB.symm b')
  supplyA_pos a' := sd.supplyA_pos (eA.symm a')
  demandB_neg b' := sd.demandB_neg (eB.symm b')
  balanced := by
    rw [Equiv.sum_comp eA.symm sd.supplyA, Equiv.sum_comp eB.symm sd.demandB]
    exact sd.balanced

/-- Transport `TransportMap` across side equivalences. -/
def TransportMap.map {ιA ιB ιA' ιB' : Type*} [Fintype ιA] [Fintype ιB]
    [Fintype ιA'] [Fintype ιB'] (eA : ιA ≃ ιA') (eB : ιB ≃ ιB')
    {sd : SupplyDemand ιA ιB} (τ : TransportMap sd) : TransportMap (sd.map eA eB) where
  val a' b' := τ.val (eA.symm a') (eB.symm b')
  nonneg a' b' := τ.nonneg _ _
  row_sum a' := by
    rw [Equiv.sum_comp eB.symm (fun b => τ.val (eA.symm a') b)]
    exact τ.row_sum _
  col_sum b' := by
    rw [Equiv.sum_comp eA.symm (fun a => τ.val a (eB.symm b'))]
    exact τ.col_sum _

/-- `TransportMap.map` preserves total cost. -/
theorem TransportMap.cost_map {ιA ιB ιA' ιB' : Type*} [Fintype ιA] [Fintype ιB]
    [Fintype ιA'] [Fintype ιB'] (eA : ιA ≃ ιA') (eB : ιB ≃ ιB')
    {sd : SupplyDemand ιA ιB} (c' : ιA' × ιB' → ℝ) (τ : TransportMap sd) :
    (τ.map eA eB).cost c' = τ.cost (fun p => c' (eA p.1, eB p.2)) := by
  simp only [TransportMap.cost, TransportMap.map]
  rw [← Equiv.sum_comp eA]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp eB]
  simp only [Equiv.symm_apply_apply]

/-- Transporting `IsOptimalTransportMap` across side equivalences. -/
theorem isOptimalTransportMap_map {ιA ιB ιA' ιB' : Type*} [Fintype ιA] [Fintype ιB]
    [Fintype ιA'] [Fintype ιB'] (eA : ιA ≃ ιA') (eB : ιB ≃ ιB')
    {sd : SupplyDemand ιA ιB} {c' : ιA' × ιB' → ℝ} {τ : TransportMap sd}
    (hτ : IsOptimalTransportMap (fun p => c' (eA p.1, eB p.2)) τ) :
    IsOptimalTransportMap c' (τ.map eA eB) := by
  intro τ'
  let τ₀ : TransportMap sd :=
    { val := fun a b => τ'.val (eA a) (eB b)
      nonneg := fun a b => τ'.nonneg _ _
      row_sum := fun a => by
        rw [Equiv.sum_comp eB (fun b' => τ'.val (eA a) b')]
        simpa [SupplyDemand.map] using τ'.row_sum (eA a)
      col_sum := fun b => by
        rw [Equiv.sum_comp eA (fun a' => τ'.val a' (eB b))]
        simpa [SupplyDemand.map] using τ'.col_sum (eB b) }
  have hle := hτ τ₀
  rw [TransportMap.cost_map]
  have hτ' : τ'.cost c' = τ₀.cost (fun p => c' (eA p.1, eB p.2)) := by
    unfold TransportMap.cost
    rw [← Equiv.sum_comp eA]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp eB]
  rw [hτ']
  exact hle

end Transportation

/-! ### Dynamic additively-weighted Bichromatic Closest Pair (BCP) specification -/

section BcpSpec

/-- State of a dynamic additively weighted bichromatic closest pair (BCP) data structure
between point sets indexed by `Fin r` and `Fin n` (`main.tex` L514–L521). -/
@[ext]
structure BcpState (r n : ℕ) where
  /-- Active left-side indices `P ⊆ Fin r`. -/
  activeA : Finset (Fin r)
  /-- Active right-side indices `Q ⊆ Fin n`. -/
  activeB : Finset (Fin n)
  /-- Additive weights on `Fin r` (subtracted in `c(a, b) - wA a + wB b`). -/
  weightA : Fin r → ℝ
  /-- Additive weights on `Fin n` (added in `c(a, b) - wA a + wB b`). -/
  weightB : Fin n → ℝ

/-- Empty initial BCP state with zero weights. -/
def BcpState.empty (r n : ℕ) : BcpState r n where
  activeA := ∅
  activeB := ∅
  weightA := fun _ => 0
  weightB := fun _ => 0

/-- Active left set of `BcpState.empty`. -/
@[simp]
theorem BcpState.empty_activeA (r n : ℕ) : (BcpState.empty r n).activeA = ∅ := by rfl

/-- Active right set of `BcpState.empty`. -/
@[simp]
theorem BcpState.empty_activeB (r n : ℕ) : (BcpState.empty r n).activeB = ∅ := by rfl

/-- Left weight of `BcpState.empty`. -/
@[simp]
theorem BcpState.empty_weightA (r n : ℕ) (a : Fin r) : (BcpState.empty r n).weightA a = 0 := by rfl

/-- Right weight of `BcpState.empty`. -/
@[simp]
theorem BcpState.empty_weightB (r n : ℕ) (b : Fin n) : (BcpState.empty r n).weightB b = 0 := by rfl

/-- Operations supported by a dynamic additively weighted BCP data structure. -/
inductive BcpOp (r n : ℕ) : Type
  /-- Insert left point `a` with additive weight `w`. -/
  | insertA (a : Fin r) (w : ℝ)
  /-- Delete left point `a`. -/
  | deleteA (a : Fin r)
  /-- Insert right point `b` with additive weight `w`. -/
  | insertB (b : Fin n) (w : ℝ)
  /-- Delete right point `b`. -/
  | deleteB (b : Fin n)
  /-- Query a pair `(a, b) ∈ activeA × activeB` minimizing `c(a, b) - weightA a + weightB b`. -/
  | query

/-- Result type of a `BcpOp`. -/
@[expose] def BcpOp.Result {r n : ℕ} : BcpOp r n → Type
  | .query => Option (Fin r × Fin n)
  | _ => Unit

/-- Additively weighted distance `c(a, b) - wA a + wB b` (`main.tex` L518). -/
@[expose] def bcpPairCost {r n : ℕ} (c : Fin r × Fin n → ℝ) (wA : Fin r → ℝ) (wB : Fin n → ℝ)
    (a : Fin r) (b : Fin n) : ℝ :=
  c (a, b) - wA a + wB b

/-- Formula for `bcpPairCost`. -/
theorem bcpPairCost_eq {r n : ℕ} (c : Fin r × Fin n → ℝ) (wA : Fin r → ℝ) (wB : Fin n → ℝ)
    (a : Fin r) (b : Fin n) :
    bcpPairCost c wA wB a b = c (a, b) - wA a + wB b := rfl

/-- Helper picking a minimum-cost pair from a finite list of candidate pairs. -/
private noncomputable def argminPair {r n : ℕ} (f : Fin r × Fin n → ℝ) :
    List (Fin r × Fin n) → Option (Fin r × Fin n)
  | [] => none
  | p :: ps =>
    match argminPair f ps with
    | none => some p
    | some q =>
      have := Classical.dec (f p ≤ f q)
      if f p ≤ f q then some p else some q

private theorem argminPair_eq_none_iff {r n : ℕ} (f : Fin r × Fin n → ℝ) :
    ∀ l : List (Fin r × Fin n), argminPair f l = none ↔ l = []
  | [] => by simp [argminPair]
  | p :: ps => by
    simp only [argminPair, List.cons_ne_nil, iff_false]
    cases argminPair f ps with
    | none => simp
    | some q =>
      dsimp only
      split_ifs <;> simp

private theorem argminPair_some_spec {r n : ℕ} (f : Fin r × Fin n → ℝ) :
    ∀ {l : List (Fin r × Fin n)} {p : Fin r × Fin n},
      argminPair f l = some p → p ∈ l ∧ ∀ q ∈ l, f p ≤ f q
  | [], p, h => by simp [argminPair] at h
  | x :: xs, p, h => by
    simp only [argminPair] at h
    cases hxs : argminPair f xs with
    | none =>
      rw [hxs] at h
      have hx : x = p := Option.some.inj h
      subst hx
      have hnil := (argminPair_eq_none_iff f xs).mp hxs
      subst hnil
      exact ⟨by simp, fun q hq => by
        simp only [List.mem_singleton] at hq
        subst hq
        exact le_rfl⟩
    | some q =>
      rw [hxs] at h
      obtain ⟨hq_mem, hq_min⟩ := argminPair_some_spec f hxs
      dsimp only at h
      split_ifs at h with hle
      · have hx : x = p := Option.some.inj h
        subst hx
        refine ⟨by simp, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact le_rfl
        · exact hle.trans (hq_min y hy)
      · have hq : q = p := Option.some.inj h
        subst hq
        refine ⟨List.mem_cons_of_mem x hq_mem, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact le_of_not_ge hle
        · exact hq_min y hy

/-- Deterministic minimum-cost pair query on `BcpState r n`. -/
noncomputable def bcpQuery {r n : ℕ} (c : Fin r × Fin n → ℝ) (s : BcpState r n) :
    Option (Fin r × Fin n) :=
  let pairs := ((List.finRange r).filter (· ∈ s.activeA)).flatMap fun a =>
    ((List.finRange n).filter (· ∈ s.activeB)).map fun b => (a, b)
  argminPair (fun p => bcpPairCost c s.weightA s.weightB p.1 p.2) pairs

private theorem mem_bcpPairs_iff {r n : ℕ} (s : BcpState r n) (p : Fin r × Fin n) :
    p ∈ (((List.finRange r).filter (· ∈ s.activeA)).flatMap fun a =>
      ((List.finRange n).filter (· ∈ s.activeB)).map fun b => (a, b)) ↔
      p.1 ∈ s.activeA ∧ p.2 ∈ s.activeB := by
  simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    cases hab
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨p.1, ha, p.2, hb, rfl⟩

/-- `bcpQuery` returns `none` iff either active set is empty. -/
theorem bcpQuery_eq_none_iff {r n : ℕ} (c : Fin r × Fin n → ℝ) (s : BcpState r n) :
    bcpQuery c s = none ↔ s.activeA = ∅ ∨ s.activeB = ∅ := by
  unfold bcpQuery
  rw [argminPair_eq_none_iff, List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h
    by_contra hne
    push Not at hne
    obtain ⟨a, ha⟩ := hne.1
    obtain ⟨b, hb⟩ := hne.2
    exact h (a, b) ((mem_bcpPairs_iff s (a, b)).mpr ⟨ha, hb⟩)
  · intro h p hp
    have ⟨ha, hb⟩ := (mem_bcpPairs_iff s p).mp hp
    rcases h with hA | hB
    · simp [hA] at ha
    · simp [hB] at hb

/-- Any pair returned by `bcpQuery` lies in `activeA × activeB`. -/
theorem bcpQuery_some_mem {r n : ℕ} {c : Fin r × Fin n → ℝ} {s : BcpState r n}
    {a : Fin r} {b : Fin n} (h : bcpQuery c s = some (a, b)) :
    a ∈ s.activeA ∧ b ∈ s.activeB :=
  (mem_bcpPairs_iff s (a, b)).mp (argminPair_some_spec _ h).1

/-- Any pair returned by `bcpQuery` minimizes `bcpPairCost` over `activeA × activeB`. -/
theorem bcpQuery_some_min {r n : ℕ} {c : Fin r × Fin n → ℝ} {s : BcpState r n}
    {a : Fin r} {b : Fin n} (h : bcpQuery c s = some (a, b))
    {a' : Fin r} (ha' : a' ∈ s.activeA) {b' : Fin n} (hb' : b' ∈ s.activeB) :
    bcpPairCost c s.weightA s.weightB a b ≤ bcpPairCost c s.weightA s.weightB a' b' :=
  (argminPair_some_spec _ h).2 (a', b') ((mem_bcpPairs_iff s (a', b')).mpr ⟨ha', hb'⟩)

/-- Deterministic step function for a single dynamic BCP structure. -/
noncomputable def bcpStep {r n : ℕ} (c : Fin r × Fin n → ℝ) (s : BcpState r n) :
    (o : BcpOp r n) → BcpState r n × o.Result
  | .insertA a w =>
    ({ s with activeA := insert a s.activeA, weightA := Function.update s.weightA a w }, ())
  | .deleteA a =>
    ({ s with activeA := s.activeA.erase a }, ())
  | .insertB b w =>
    ({ s with activeB := insert b s.activeB, weightB := Function.update s.weightB b w }, ())
  | .deleteB b =>
    ({ s with activeB := s.activeB.erase b }, ())
  | .query => (s, bcpQuery c s)

/-- `StateTransitionSpec` of a single dynamic additively weighted BCP data structure. -/
noncomputable abbrev bcpSpec {r n : ℕ} (c : Fin r × Fin n → ℝ) : StateTransitionSpec :=
  StateTransitionSpec.ofFn (State := BcpState r n) (Op := BcpOp r n) (Result := BcpOp.Result)
    (bcpStep c) (fun _ _ => True)

/-- Operations of an indexed family of dynamic BCP data structures plus unit-cost RAM steps. -/
inductive MultiBcpOp (ι : Type) (r n : ℕ) : Type
  /-- Execute a BCP operation on the `idx`-th dynamic BCP instance. -/
  | bcp (idx : ι) (op : BcpOp r n)
  /-- Execute a constant-time elementary RAM step (e.g., potential update, pointer step). -/
  | unitStep

/-- Result type of a `MultiBcpOp`. -/
@[expose] def MultiBcpOp.Result {ι : Type} {r n : ℕ} : MultiBcpOp ι r n → Type
  | .bcp _ op => op.Result
  | .unitStep => Unit

/-- Deterministic step function for an indexed family of dynamic BCP structures. -/
noncomputable def multiBcpStep {ι : Type} [DecidableEq ι] {r n : ℕ} (c : Fin r × Fin n → ℝ)
    (s : ι → BcpState r n) : (o : MultiBcpOp ι r n) → (ι → BcpState r n) × o.Result
  | .bcp idx op =>
    let res := bcpStep c (s idx) op
    (Function.update s idx res.1, res.2)
  | .unitStep => (s, ())

/-- `StateTransitionSpec` for an indexed family of dynamic BCP structures plus unit-time steps. -/
noncomputable abbrev multiBcpSpec (ι : Type) [DecidableEq ι] {r n : ℕ}
    (c : Fin r × Fin n → ℝ) : StateTransitionSpec :=
  StateTransitionSpec.ofFn (State := ι → BcpState r n) (Op := MultiBcpOp ι r n)
    (Result := MultiBcpOp.Result) (multiBcpStep c) (fun _ _ => True)

/-- Step equation for `bcpStep` on `insertA`. -/
@[simp]
theorem bcpStep_insertA {r n : ℕ} (c : Fin r × Fin n → ℝ) (s : BcpState r n)
    (a : Fin r) (w : ℝ) :
    bcpStep c s (.insertA a w) =
      ({ s with activeA := insert a s.activeA, weightA := Function.update s.weightA a w }, ()) := by
  rfl

/-- Step equation for `bcpStep` on `deleteA`. -/
@[simp]
theorem bcpStep_deleteA {r n : ℕ} (c : Fin r × Fin n → ℝ) (s : BcpState r n) (a : Fin r) :
    bcpStep c s (.deleteA a) = ({ s with activeA := s.activeA.erase a }, ()) := by
  rfl

/-- Step equation for `bcpStep` on `insertB`. -/
@[simp]
theorem bcpStep_insertB {r n : ℕ} (c : Fin r × Fin n → ℝ) (s : BcpState r n)
    (b : Fin n) (w : ℝ) :
    bcpStep c s (.insertB b w) =
      ({ s with activeB := insert b s.activeB, weightB := Function.update s.weightB b w }, ()) := by
  rfl

/-- Step equation for `bcpStep` on `deleteB`. -/
@[simp]
theorem bcpStep_deleteB {r n : ℕ} (c : Fin r × Fin n → ℝ) (s : BcpState r n) (b : Fin n) :
    bcpStep c s (.deleteB b) = ({ s with activeB := s.activeB.erase b }, ()) := by
  rfl

/-- Step equation for `bcpStep` on `query`. -/
@[simp]
theorem bcpStep_query {r n : ℕ} (c : Fin r × Fin n → ℝ) (s : BcpState r n) :
    bcpStep c s .query = (s, bcpQuery c s) := by
  rfl

/-- Step equation for `multiBcpStep` on `bcp`. -/
@[simp]
theorem multiBcpStep_bcp {ι : Type} [DecidableEq ι] {r n : ℕ} (c : Fin r × Fin n → ℝ)
    (s : ι → BcpState r n) (idx : ι) (op : BcpOp r n) :
    multiBcpStep c s (.bcp idx op) =
      (Function.update s idx (bcpStep c (s idx) op).1, (bcpStep c (s idx) op).2) := by
  rfl

/-- Step equation for `multiBcpStep` on `unitStep`. -/
@[simp]
theorem multiBcpStep_unitStep {ι : Type} [DecidableEq ι] {r n : ℕ} (c : Fin r × Fin n → ℝ)
    (s : ι → BcpState r n) :
    multiBcpStep c s .unitStep = (s, ()) := by
  rfl

/-- Charge function for `multiBcpSpec`: charges `bcpCharge idx (s idx) op` for a BCP operation
on instance `idx`, and `1` for each elementary RAM step. -/
def multiBcpCharge {ι : Type} {r n : ℕ}
    (bcpCharge : ι → BcpState r n → BcpOp r n → ℕ) :
    (ι → BcpState r n) → MultiBcpOp ι r n → ℕ
  | s, .bcp idx op => bcpCharge idx (s idx) op
  | _, .unitStep => 1

/-- Charge of a BCP operation under `multiBcpCharge`. -/
@[simp]
theorem multiBcpCharge_bcp {ι : Type} {r n : ℕ}
    (bcpCharge : ι → BcpState r n → BcpOp r n → ℕ)
    (s : ι → BcpState r n) (idx : ι) (op : BcpOp r n) :
    multiBcpCharge bcpCharge s (.bcp idx op) = bcpCharge idx (s idx) op := by rfl

/-- Charge of a unit RAM step under `multiBcpCharge`. -/
@[simp]
theorem multiBcpCharge_unitStep {ι : Type} {r n : ℕ}
    (bcpCharge : ι → BcpState r n → BcpOp r n → ℕ)
    (s : ι → BcpState r n) :
    multiBcpCharge bcpCharge s .unitStep = 1 := by rfl

/-- Boolean predicate identifying BCP operations in a `MultiBcpOp` history. -/
def MultiBcpOp.isBcp {ι : Type} {r n : ℕ} : MultiBcpOp ι r n → Bool
  | .bcp _ _ => true
  | .unitStep => false

/-- If every BCP operation is charged at most `B`, then the total cost of a history `os`
is at most `B * (# BCP ops) + (# unit steps)`. -/
theorem totalCost_multiBcp_le {ι : Type} [DecidableEq ι] {r n : ℕ}
    (c : Fin r × Fin n → ℝ)
    (bcpCharge : ι → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B)
    (s : ι → BcpState r n) (os : List (MultiBcpOp ι r n)) :
    (multiBcpSpec ι c).totalCost (multiBcpCharge bcpCharge) s os ≤
      B * os.countP MultiBcpOp.isBcp + os.countP (fun o => !o.isBcp) := by
  let w : MultiBcpOp ι r n → ℕ
    | .bcp _ _ => B
    | .unitStep => 1
  have hsum : (os.map w).sum =
      B * os.countP MultiBcpOp.isBcp + os.countP (fun o => !o.isBcp) := by
    induction os with
    | nil => simp
    | cons o os ih =>
      cases o with
      | bcp idx op =>
        rw [List.map_cons, List.sum_cons, List.countP_cons, List.countP_cons]
        have h1 : (MultiBcpOp.bcp idx op).isBcp = true := rfl
        have h3 : w (.bcp idx op) = B := rfl
        rw [h1, h3, ih]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_zero]
        ring
      | unitStep =>
        rw [List.map_cons, List.sum_cons, List.countP_cons, List.countP_cons]
        have h1 : (MultiBcpOp.unitStep : MultiBcpOp ι r n).isBcp = false := rfl
        have h3 : w .unitStep = 1 := rfl
        rw [h1, h3, ih]
        simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, add_zero]
        ring
  have hle := (multiBcpSpec ι c).totalCost_le_sum_map (multiBcpCharge bcpCharge) w
    (s := s) (os := os) fun s' o _ => by
      cases o with
      | bcp idx op => exact hB idx (s' idx) op
      | unitStep => exact le_rfl
  exact hle.trans (le_of_eq hsum)

/-- Convenience lift of a BCP operation into a `(multiBcpSpec ι c).Client`. -/
noncomputable abbrev bcpCall {ι : Type} [DecidableEq ι] {r n : ℕ} {c : Fin r × Fin n → ℝ}
    (idx : ι) (op : BcpOp r n) : (multiBcpSpec ι c).Client op.Result :=
  PFunctor.FreeM.lift (P := (multiBcpSpec ι c).signature) (.bcp idx op)

/-- Convenience lift of a unit-time elementary RAM step into a `(multiBcpSpec ι c).Client`. -/
noncomputable abbrev unitCall {ι : Type} [DecidableEq ι] {r n : ℕ} {c : Fin r × Fin n → ℝ} :
    (multiBcpSpec ι c).Client Unit :=
  PFunctor.FreeM.lift (P := (multiBcpSpec ι c).signature) .unitStep

/-- Execute a `List` of BCP operations on instance `idx` (e.g., for rewinding or bulk updates). -/
noncomputable def runBcpOps {ι : Type} [DecidableEq ι] {r n : ℕ} {c : Fin r × Fin n → ℝ}
    (idx : ι) : List (BcpOp r n) → (multiBcpSpec ι c).Client Unit
  | [] => pure ()
  | op :: ops => do
    let _ ← bcpCall idx op
    runBcpOps idx ops

/-- Execute `m` elementary RAM steps (charging `m` units of time). -/
noncomputable def tickSteps {ι : Type} [DecidableEq ι] {r n : ℕ} {c : Fin r × Fin n → ℝ} :
    ℕ → (multiBcpSpec ι c).Client Unit
  | 0 => pure ()
  | m + 1 => do
    unitCall
    tickSteps m

/-- `CostHoare` rule for `tickSteps m`: preserves state and costs exactly `m`. -/
theorem costHoare_tickSteps {ι : Type} [DecidableEq ι] {r n : ℕ} {c : Fin r × Fin n → ℝ}
    (bcpCharge : ι → BcpState r n → BcpOp r n → ℕ)
    (P : (ι → BcpState r n) → Prop) :
    ∀ m : ℕ,
      (multiBcpSpec ι c).CostHoare (multiBcpCharge bcpCharge) P (tickSteps m)
        (fun _ s => P s) (fun _ => m)
  | 0 => StateTransitionSpec.CostHoare.pure () fun _ h => h
  | m + 1 => by
    unfold tickSteps
    have h1 : (multiBcpSpec ι c).CostHoare (multiBcpCharge bcpCharge) P unitCall
        (fun _ s => P s) (fun _ => 1) :=
      StateTransitionSpec.CostHoare.call_ofFn (D := multiBcpSpec ι c)
        (MultiBcpOp.unitStep : MultiBcpOp ι r n) fun s hs => ⟨trivial, hs⟩
    have h2 := costHoare_tickSteps (c := c) bcpCharge P m
    exact h1.bind (fun _ => h2) fun _ _ _ _ _ => by omega

/-- `CostHoare` rule for `runBcpOps`: if every BCP op costs at most `B`, executing `ops` costs
at most `B * ops.length` and updates state by folding `bcpStep`. -/
theorem costHoare_runBcpOps {ι : Type} [DecidableEq ι] {r n : ℕ} {c : Fin r × Fin n → ℝ}
    (bcpCharge : ι → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) (idx : ι) :
    ∀ (ops : List (BcpOp r n)) (s₀ : ι → BcpState r n),
      (multiBcpSpec ι c).CostHoare (multiBcpCharge bcpCharge) (· = s₀) (runBcpOps idx ops)
        (fun _ s => s = ops.foldl (fun st op => (multiBcpStep c st (.bcp idx op)).1) s₀)
        (fun _ => B * ops.length)
  | [], s₀ => StateTransitionSpec.CostHoare.pure () fun _ h => h
  | op :: ops, s₀ => by
    unfold runBcpOps
    let s₁ := (multiBcpStep c s₀ (.bcp idx op)).1
    have h1 : (multiBcpSpec ι c).CostHoare (multiBcpCharge bcpCharge) (· = s₀)
        (bcpCall idx op) (fun _ s => s = s₁) (fun _ => B) :=
      (StateTransitionSpec.CostHoare.call_ofFn (D := multiBcpSpec ι c)
        (MultiBcpOp.bcp idx op) fun s hs => by
        subst hs; exact ⟨trivial, rfl⟩).consequence (fun _ h => h) (fun _ _ h => h)
        fun s hs => by subst hs; exact hB idx (s idx) op
    have h2 := costHoare_runBcpOps (c := c) bcpCharge hB idx ops s₁
    exact h1.bind (fun _ => h2) fun _ _ _ _ _ => by
      simp only [List.length_cons]
      ring_nf
      omega

/-- Extract a pure proposition `Q` from a `CostHoare` precondition into the proof context. -/
theorem costHoare_and_left {D : StateTransitionSpec} {f} [D.HasStepFn f]
    {charge : D.State → D.Op → ℕ} {Q : Prop} {pre : D.State → Prop} {α : Type*}
    {p : D.Client α} {post : α → D.State → Prop} {budget : D.State → ℕ}
    (h : Q → D.CostHoare charge pre p post budget) :
    D.CostHoare charge (fun s => Q ∧ pre s) p (fun a s => Q ∧ post a s) budget := by
  rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
  refine ⟨fun s ⟨hQ, hs⟩ => ?_, fun s ⟨hQ, hs⟩ => ?_⟩
  · have hh := (StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (h hQ)
    have hr := (StateTransitionSpec.hoare_iff_ofFn _ _ _).mp hh.1 s hs
    exact ⟨hr.1, hQ, hr.2⟩
  · exact ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (h hQ)).2 s hs

/-- `CostHoare` rule for a single BCP call on instance `idx` under charge bound `B`. -/
theorem costHoare_bcpCall {ι : Type} [DecidableEq ι] {r n : ℕ} {c : Fin r × Fin n → ℝ}
    (bcpCharge : ι → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B)
    (idx : ι) (op : BcpOp r n) {pre : (ι → BcpState r n) → Prop}
    {post : op.Result → (ι → BcpState r n) → Prop}
    (hstep : ∀ s, pre s →
      post (bcpStep c (s idx) op).2 (Function.update s idx (bcpStep c (s idx) op).1)) :
    (multiBcpSpec ι c).CostHoare (multiBcpCharge bcpCharge) pre (bcpCall idx op)
      post (fun _ => B) := by
  refine (StateTransitionSpec.CostHoare.call_ofFn (D := multiBcpSpec ι c)
    (MultiBcpOp.bcp idx op) fun s hs => ⟨trivial, by
      simpa only [StateTransitionSpec.stepFn, multiBcpStep_bcp] using hstep s hs⟩
    ).consequence (fun _ h => h) (fun _ _ h => h) fun s _ => by
      simpa only [multiBcpCharge_bcp] using hB idx (s idx) op

/-- `CostHoare` rule for a single unit RAM step. -/
theorem costHoare_unitCall {ι : Type} [DecidableEq ι] {r n : ℕ} {c : Fin r × Fin n → ℝ}
    (bcpCharge : ι → BcpState r n → BcpOp r n → ℕ)
    {pre : (ι → BcpState r n) → Prop} {post : Unit → (ι → BcpState r n) → Prop}
    (hstep : ∀ s, pre s → post () s) :
    (multiBcpSpec ι c).CostHoare (multiBcpCharge bcpCharge) pre unitCall post (fun _ => 1) := by
  refine (StateTransitionSpec.CostHoare.call_ofFn (D := multiBcpSpec ι c)
    (MultiBcpOp.unitStep : MultiBcpOp ι r n) fun s hs => ⟨trivial, by
      simpa only [StateTransitionSpec.stepFn, multiBcpStep_unitStep] using hstep s hs⟩
    ).consequence (fun _ h => h) (fun _ _ h => h) fun _ _ => by
      simp only [multiBcpCharge_unitStep, le_rfl]

end BcpSpec

end Papers.arxiv_1903_09358

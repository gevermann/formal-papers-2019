module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Kumar Acharyya, Rakesh Bharati, and
   A. Deb Ray, "Rings and subrings of continuous functions with countable range",
   arXiv:1912.01826 (v1), https://arxiv.org/abs/1912.01826v1. Original paper copyright (c) 2019
   Sudip Kumar Acharyya, Rakesh Bharati, and A. Deb Ray, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1912_01826.Defs
public import Papers.arxiv_1912_01826.McTopology

import Mathlib.Analysis.Normed.Ring.Units

/-!
# Pseudocompactness via the $U_c$-Topology and Relative $m_c$-Topology on $C_c(X)$

Formalization of Section 5 (together with the pseudocompactness characterization of Section 1,
line 88) of Acharyya, Bharati, and Deb Ray (*Rings and subrings of continuous functions with
countable range*, `arXiv:1912.01826v1`, lines 88 and 405–450) under standard Lean axioms:

1. **Pseudocompactness characterization in $C_c(X)$**: for a zero-dimensional topological space $X$,
   `TopologicalSpace.IsPseudocompact X` holds if and only if $C_c(X) = C_c^*(X)$, and fails if and
   only if there exists $f \in C_c(X)$ with $f(x) \ge 1$ everywhere and $\sup_{x \in X} f(x) =
   +\infty$.
2. **The $U_c$-topology on $C_c(X)$**: basic uniform neighborhoods `ucBall f ε`, the topological
   basis `ucBasis X` generating `ucTopology X`, and the additive topological group structure
   `isTopologicalAddGroup_ucTopology`.
3. **Characterization of pseudocompactness via $(C_c(X), U_c)$**: for a zero-dimensional Hausdorff
   space $X$, four-way equivalence `isPseudocompact_ucTopology_tfae` between pseudocompactness of
   $X$, $(C_c(X), U_c)$ being a topological ring, $(C_c(X), U_c)$ being an $\mathbb{R}$-topological
   vector space, and openness of the unit group of $C_c(X)$ in `ucTopology X`.
4. **Relative $m_c$-topology vs. uniform norm topology on $C_c^*(X)$**: proof that
   `relativeMcTopology X` is always finer than `uniformNormTopology X`
   (`relativeMcTopology_le_uniformNormTopology`) and coincides with `uniformNormTopology X` on a
   zero-dimensional Hausdorff space $X$ if and only if $X$ is pseudocompact
   (`isPseudocompact_iff_relativeMcTopology_eq_uniformNormTopology`), plus concrete witnesses on
   `Fin 2` and $\mathbb{N}$.

## Main declarations

- `Papers.arxiv_1912_01826.not_isPseudocompact_iff_exists_unbounded_countableRangeSubring`,
  `Papers.arxiv_1912_01826.isPseudocompact_iff_countableRangeSubring_eq_countableBoundedSubring`.
- `Papers.arxiv_1912_01826.ucBall`, `Papers.arxiv_1912_01826.ucBasis`,
  `Papers.arxiv_1912_01826.ucTopology`, `Papers.arxiv_1912_01826.isTopologicalBasis_ucBasis`,
  `Papers.arxiv_1912_01826.isTopologicalAddGroup_ucTopology`.
- `Papers.arxiv_1912_01826.isPseudocompact_ucTopology_tfae`.
- `Papers.arxiv_1912_01826.countableBoundedToRange`,
  `Papers.arxiv_1912_01826.relativeMcTopology`, `Papers.arxiv_1912_01826.uniformNormTopology`,
  `Papers.arxiv_1912_01826.relativeMcTopology_le_uniformNormTopology`,
  `Papers.arxiv_1912_01826.isPseudocompact_iff_relativeMcTopology_eq_uniformNormTopology`.

## Source correspondence

Source paper: `arXiv:1912.01826v1` (*Rings and subrings of continuous functions with countable
range*, by S. K. Acharyya, R. Bharati, and A. Deb Ray):

- Section 1, line 88 & Section 5, line 424 (citing Ghadermazi--Karamzadeh--Namdari, Theorem 6.3):
  `not_isPseudocompact_iff_exists_unbounded_countableRangeSubring`,
  `isPseudocompact_iff_countableRangeSubring_eq_countableBoundedSubring`.
- Section 5, Notation (line 410): `ucBall`, `ucBasis`, `ucTopology`,
  `isTopologicalBasis_ucBasis`, `isTopologicalAddGroup_ucTopology`.
- Theorem 5.2 (`\label{t-5.2}`, line 413): `isPseudocompact_ucTopology_tfae`.
- Section 5, line 437: `countableBoundedToRange`, `relativeMcTopology`, `uniformNormTopology`,
  `relativeMcTopology_le_uniformNormTopology`.
- Theorem 5.3 (`\label{t-5.3}`, line 438):
  `isPseudocompact_iff_relativeMcTopology_eq_uniformNormTopology`.
-/

@[expose] public section

namespace Papers.arxiv_1912_01826

open Filter Function Set Topology
open scoped BoundedContinuousFunction

/-! ### 1. Pseudocompactness characterization in $C_c(X)$ -/

section PseudocompactCharacterization

variable {X : Type*} [TopologicalSpace X]

private lemma exists_unbounded_countableRangeSubring_of_not_isPseudocompact
    [ZeroDimensionalSpace X] (hnp : ¬ TopologicalSpace.IsPseudocompact X) :
    ∃ f ∈ countableRangeSubring X, (∀ x : X, 1 ≤ f x) ∧ (∀ C : ℝ, ∃ x : X, C < f x) := by
  classical
  rw [TopologicalSpace.isPseudocompact_iff, not_forall] at hnp
  obtain ⟨h, hh_unbdd⟩ := hnp
  have hh_not_mem : h ∉ ContinuousMap.boundedSubring X := by
    rwa [ContinuousMap.mem_boundedSubring_iff_isBounded_range]
  rw [ContinuousMap.mem_boundedSubring_iff, not_exists] at hh_not_mem
  let g : C(X, ℝ) := |h| + 1
  have hg_ge : ∀ x : X, 1 ≤ g x := fun x ↦ by
    change 1 ≤ |h x| + 1; linarith [abs_nonneg (h x)]
  let U : ℕ → Set X := fun n ↦ g ⁻¹' Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 1)
  have hU_open : ∀ n : ℕ, IsOpen (U n) := fun _ ↦ isOpen_Ioo.preimage g.continuous
  have hU_mem_floor : ∀ x : X, x ∈ U (Nat.floor (g x)) := fun x ↦ by
    have hgx_nonneg : 0 ≤ g x := zero_le_one.trans (hg_ge x)
    refine ⟨?_, Nat.lt_floor_add_one (g x)⟩
    linarith [Nat.floor_le hgx_nonneg]
  have hW_ex : ∀ n : ℕ, ∃ W : Set X, IsClopen W ∧ W ⊆ U n ∧ ((U n).Nonempty → W.Nonempty) := by
    intro n
    by_cases hne : (U n).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      obtain ⟨W, hWc, hx₀W, hWU⟩ := exists_isClopen_mem_of_isOpen (hU_open n) hx₀
      exact ⟨W, hWc, hWU, fun _ ↦ ⟨x₀, hx₀W⟩⟩
    · exact ⟨∅, isClopen_empty, Set.empty_subset _, fun h ↦ False.elim (hne h)⟩
  choose W hWc hWU hW_ne using hW_ex
  let fFun : X → ℝ := fun x ↦
    1 + ∑ n ∈ Finset.range (Nat.floor (g x) + 3), if x ∈ W n then ((n + 1 : ℕ) : ℝ) else 0
  have hfFun_eq_local : ∀ x₀ : X, ∀ y ∈ g ⁻¹' Set.Iio ((Nat.floor (g x₀) : ℝ) + 1),
      fFun y = 1 + ∑ n ∈ Finset.range (Nat.floor (g x₀) + 3),
        if y ∈ W n then ((n + 1 : ℕ) : ℝ) else 0 := by
    intro x₀ y hy
    have hgy_lt : g y < (Nat.floor (g x₀) : ℝ) + 1 := hy
    have hfloor_lt : Nat.floor (g y) < Nat.floor (g x₀) + 1 := by
      rw [Nat.floor_lt (zero_le_one.trans (hg_ge y))]
      push_cast; linarith
    have hfloor_le : Nat.floor (g y) + 3 ≤ Nat.floor (g x₀) + 3 :=
      Nat.add_le_add_right (Nat.le_of_lt_succ hfloor_lt) 3
    dsimp only [fFun]
    congr 1
    refine Finset.sum_subset (Finset.range_mono hfloor_le) fun n _ hn_notMem ↦ ?_
    have hn_ge : Nat.floor (g y) + 3 ≤ n := by
      simpa [Finset.mem_range] using hn_notMem
    have hy_not_W : y ∉ W n := by
      intro hyW
      have hyU : (n : ℝ) - 1 < g y := (hWU n hyW).1
      have hcast : (Nat.floor (g y) : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast hn_ge
      linarith [Nat.lt_floor_add_one (g y)]
    simp [hy_not_W]
  have hfFun_cont : Continuous fFun := by
    rw [continuous_iff_continuousAt]
    intro x₀
    let V : Set X := g ⁻¹' Set.Iio ((Nat.floor (g x₀) : ℝ) + 1)
    have hV_open : IsOpen V := isOpen_Iio.preimage g.continuous
    have hx₀V : x₀ ∈ V := Nat.lt_floor_add_one (g x₀)
    have hterm_cont : ∀ n : ℕ, Continuous (fun y : X ↦
        if y ∈ W n then ((n + 1 : ℕ) : ℝ) else 0) := by
      intro n
      refine continuous_of_cover_nhds (s := fun b : Bool ↦ if b then W n else (W n)ᶜ)
        (fun x ↦ if hx : x ∈ W n then ⟨true, (hWc n).2.mem_nhds hx⟩
          else ⟨false, (hWc n).1.isOpen_compl.mem_nhds hx⟩) ?_
      rintro (_ | _)
      · exact continuousOn_const.congr fun x hx ↦
          ite_eq_right_iff.mpr fun h ↦ False.elim (hx h)
      · exact continuousOn_const.congr fun x hx ↦
          ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)
    have hsum_cont : ∀ N : ℕ, Continuous (fun y : X ↦
        ∑ n ∈ Finset.range N, if y ∈ W n then ((n + 1 : ℕ) : ℝ) else 0) := by
      intro N
      induction N with
      | zero => simpa using continuous_const
      | succ N ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (hterm_cont N)
    let φ : X → ℝ := fun y ↦
      1 + ∑ n ∈ Finset.range (Nat.floor (g x₀) + 3), if y ∈ W n then ((n + 1 : ℕ) : ℝ) else 0
    have hφ_cont : Continuous φ := continuous_const.add (hsum_cont _)
    refine (hφ_cont.continuousAt (x := x₀)).congr ?_
    filter_upwards [hV_open.mem_nhds hx₀V] with y hy
    exact (hfFun_eq_local x₀ y hy).symm
  let f : C(X, ℝ) := ⟨fFun, hfFun_cont⟩
  have hf_cnt : f ∈ countableRangeSubring X := by
    refine (Set.countable_range (Nat.cast : ℕ → ℝ)).mono ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨1 + ∑ n ∈ Finset.range (Nat.floor (g x) + 3), if x ∈ W n then n + 1 else 0, ?_⟩
    change ((1 + ∑ n ∈ Finset.range (Nat.floor (g x) + 3),
      if x ∈ W n then n + 1 else 0 : ℕ) : ℝ) = fFun x
    push_cast
    simp only [fFun, Nat.cast_add, Nat.cast_one]
  refine ⟨f, hf_cnt, fun x ↦ ?_, fun C ↦ ?_⟩
  · change 1 ≤ fFun x
    have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.range (Nat.floor (g x) + 3),
        if x ∈ W n then ((n + 1 : ℕ) : ℝ) else 0 :=
      Finset.sum_nonneg fun n _ ↦ by split_ifs <;> positivity
    dsimp only [fFun]; linarith
  · obtain ⟨M, hM⟩ := exists_nat_gt C
    have hnot_le := hh_not_mem ((M : ℝ) + 2)
    push Not at hnot_le
    obtain ⟨x, hx⟩ := hnot_le
    have hgx_gt : (M : ℝ) + 3 < g x := by
      change (M : ℝ) + 3 < |h x| + 1; linarith
    let n : ℕ := Nat.floor (g x)
    have hn_ge : M + 3 ≤ n := by
      dsimp only [n]
      rw [Nat.le_floor_iff (zero_le_one.trans (hg_ge x))]
      push_cast; linarith
    obtain ⟨y, hyW⟩ := hW_ne n ⟨x, hU_mem_floor x⟩
    have hyU_low : (n : ℝ) - 1 < g y := (hWU n hyW).1
    have hn_lt_floor : n < Nat.floor (g y) + 2 := by
      rw [← Nat.cast_lt (α := ℝ)]
      push_cast
      linarith [Nat.lt_floor_add_one (g y)]
    have hn_mem_range : n ∈ Finset.range (Nat.floor (g y) + 3) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_lt hn_lt_floor)
    have hterm_le : ((n + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.range (Nat.floor (g y) + 3),
        if y ∈ W k then ((k + 1 : ℕ) : ℝ) else 0 := by
      have hsingle := Finset.single_le_sum
        (f := fun k ↦ if y ∈ W k then ((k + 1 : ℕ) : ℝ) else 0)
        (fun k _ ↦ by split_ifs <;> positivity) hn_mem_range
      simpa [hyW] using hsingle
    refine ⟨y, ?_⟩
    change C < fFun y
    have hMn : (M : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast hn_ge
    dsimp only [fFun] at hterm_le ⊢; push_cast at hterm_le ⊢; linarith

/-- On a zero-dimensional space $X$, $X$ fails to be pseudocompact if and only if $C_c(X)$ contains
an unbounded function $f$ satisfying $f(x) \ge 1$ for all $x \in X$. -/
theorem not_isPseudocompact_iff_exists_unbounded_countableRangeSubring [ZeroDimensionalSpace X] :
    ¬ TopologicalSpace.IsPseudocompact X ↔
      ∃ f ∈ countableRangeSubring X, (∀ x : X, 1 ≤ f x) ∧ (∀ C : ℝ, ∃ x : X, C < f x) := by
  refine ⟨exists_unbounded_countableRangeSubring_of_not_isPseudocompact, ?_⟩
  rintro ⟨f, _, _, hunbdd⟩ hp
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
    (TopologicalSpace.IsPseudocompact.isBounded_range f)
  obtain ⟨x, hx⟩ := hunbdd (max R 0)
  have hle : dist (f x) 0 ≤ R := Metric.mem_closedBall.mp (hR ⟨x, rfl⟩)
  rw [dist_zero_right, Real.norm_eq_abs] at hle
  linarith [le_abs_self (f x), le_max_left R 0]

/-- On a zero-dimensional space $X$, $X$ is pseudocompact if and only if $C_c(X) = C_c^*(X)$. -/
theorem isPseudocompact_iff_countableRangeSubring_eq_countableBoundedSubring
    [ZeroDimensionalSpace X] :
    TopologicalSpace.IsPseudocompact X ↔ countableRangeSubring X = countableBoundedSubring X := by
  refine ⟨fun hp ↦ le_antisymm ?_ (countableBoundedSubring_le_countableRangeSubring X),
    fun heq ↦ ?_⟩
  · intro f hf
    exact ⟨hf, ContinuousMap.mem_boundedSubring_iff_isBounded_range.mpr
      (TopologicalSpace.IsPseudocompact.isBounded_range f)⟩
  · by_contra hnp
    obtain ⟨f, hf_cnt, _, hunbdd⟩ :=
      not_isPseudocompact_iff_exists_unbounded_countableRangeSubring.mp hnp
    have hf_bdd : f ∈ ContinuousMap.boundedSubring X := (heq ▸ hf_cnt).2
    obtain ⟨C, hC⟩ := ContinuousMap.mem_boundedSubring_iff.mp hf_bdd
    obtain ⟨x, hx⟩ := hunbdd C
    linarith [le_abs_self (f x), hC x]

end PseudocompactCharacterization

/-! ### 2. The $U_c$-topology on $C_c(X)$ -/

section UcTopologyDef

variable {X : Type*} [TopologicalSpace X]

/-- The basic $U_c$-neighborhood $U_c(f, \varepsilon) := \{g \in C_c(X) \mid \exists r <
\varepsilon,\, \forall x \in X,\, |f(x) - g(x)| \le r\}$ centered at $f \in C_c(X)$ of radius
$\varepsilon \in \mathbb{R}$. -/
def ucBall (f : countableRangeSubring X) (ε : ℝ) : Set (countableRangeSubring X) :=
  {g : countableRangeSubring X | ∃ r < ε, ∀ x : X, |f.1 x - g.1 x| ≤ r}

lemma ucBall_def (f : countableRangeSubring X) (ε : ℝ) :
    ucBall f ε = {g : countableRangeSubring X | ∃ r < ε, ∀ x : X, |f.1 x - g.1 x| ≤ r} :=
  rfl

@[simp, grind =]
theorem mem_ucBall_iff {f g : countableRangeSubring X} {ε : ℝ} :
    g ∈ ucBall f ε ↔ ∃ r < ε, ∀ x : X, |f.1 x - g.1 x| ≤ r :=
  Iff.rfl

/-- On a nonempty space $X$, `g ∈ ucBall f ε` holds if and only if $x \mapsto |f(x) - g(x)|$ is
bounded above and $\sup_{x \in X} |f(x) - g(x)| < \varepsilon$. -/
theorem mem_ucBall_iff_bddAbove_iSup_lt [Nonempty X] {f g : countableRangeSubring X} {ε : ℝ} :
    g ∈ ucBall f ε ↔
      BddAbove (Set.range fun x : X ↦ |f.1 x - g.1 x|) ∧ (⨆ x : X, |f.1 x - g.1 x|) < ε := by
  refine ⟨fun ⟨r, hrε, hle⟩ ↦ ?_,
    fun ⟨hbdd, hsup⟩ ↦ ⟨⨆ x : X, |f.1 x - g.1 x|, hsup, fun x ↦ le_ciSup hbdd x⟩⟩
  have hbdd : BddAbove (Set.range fun x : X ↦ |f.1 x - g.1 x|) :=
    ⟨r, by rintro _ ⟨x, rfl⟩; exact hle x⟩
  exact ⟨hbdd, (ciSup_le hle).trans_lt hrε⟩

theorem self_mem_ucBall {f : countableRangeSubring X} {ε : ℝ} (hε : 0 < ε) :
    f ∈ ucBall f ε :=
  ⟨0, hε, fun x ↦ by simp⟩

variable (X) in
/-- The family $\mathcal{B}_U = \{U_c(f, \varepsilon) \mid f \in C_c(X),\, \varepsilon > 0\}$
forming a topological basis for the $U_c$-topology on $C_c(X)$. -/
def ucBasis : Set (Set (countableRangeSubring X)) :=
  {B : Set (countableRangeSubring X) |
    ∃ (f : countableRangeSubring X) (ε : ℝ), 0 < ε ∧ B = ucBall f ε}

variable (X) in
/-- The $U_c$-topology (topology of uniform convergence) on $C_c(X)$, generated by the basic
neighborhoods $U_c(f, \varepsilon)$ as $f$ ranges over $C_c(X)$ and $\varepsilon > 0$. -/
@[instance_reducible]
def ucTopology : TopologicalSpace (countableRangeSubring X) :=
  TopologicalSpace.generateFrom (ucBasis X)

end UcTopologyDef

/-- Auxiliary wrapper around `countableRangeSubring X` carrying the $U_c$-topology without
colliding with the subspace topology inherited from `C(X, ℝ)`. -/
structure UcCarrier (X : Type*) [TopologicalSpace X] where
  /-- The underlying element of $C_c(X)$. -/
  val : countableRangeSubring X

section UcTopologyCarrier

variable {X : Type*} [TopologicalSpace X]

/-- Induced $U_c$-topology on `UcCarrier X`. -/
local instance instTopUcCarrier : TopologicalSpace (UcCarrier X) :=
  TopologicalSpace.induced UcCarrier.val (ucTopology X)

/-- Additive commutative group structure on `UcCarrier X` transported from
`countableRangeSubring X`. -/
local instance instAddCommGroupUcCarrier : AddCommGroup (UcCarrier X) where
  add a b := ⟨a.val + b.val⟩
  add_assoc a b c := congrArg UcCarrier.mk (add_assoc a.val b.val c.val)
  zero := ⟨0⟩
  zero_add a := congrArg UcCarrier.mk (zero_add a.val)
  add_zero a := congrArg UcCarrier.mk (add_zero a.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := congrArg UcCarrier.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg UcCarrier.mk (succ_nsmul a.val n)
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  sub_eq_add_neg a b := congrArg UcCarrier.mk (sub_eq_add_neg a.val b.val)
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := congrArg UcCarrier.mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg UcCarrier.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg UcCarrier.mk (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := congrArg UcCarrier.mk (neg_add_cancel a.val)
  add_comm a b := congrArg UcCarrier.mk (add_comm a.val b.val)

private lemma isOpen_preimage_ucVal_iff {s : Set (countableRangeSubring X)} :
    IsOpen (UcCarrier.val ⁻¹' s) ↔ @IsOpen (countableRangeSubring X) (ucTopology X) s := by
  refine ⟨fun h ↦ ?_, fun h ↦ @isOpen_induced _ _ (ucTopology X) UcCarrier.val s h⟩
  obtain ⟨t, ht, hteq⟩ := (isOpen_induced_iff (t := ucTopology X)).mp h
  have hst : s = t := Set.ext fun f ↦ iff_of_eq (congrArg (UcCarrier.mk f ∈ ·) hteq.symm)
  exact hst ▸ ht

private lemma isOpen_image_ucVal_iff {U : Set (UcCarrier X)} :
    @IsOpen (countableRangeSubring X) (ucTopology X) (UcCarrier.val '' U) ↔ IsOpen U := by
  have hpre : UcCarrier.val ⁻¹' (UcCarrier.val '' U) = U :=
    Set.preimage_image_eq U fun ⟨_⟩ ⟨_⟩ h ↦ congrArg UcCarrier.mk h
  rw [← isOpen_preimage_ucVal_iff, hpre]

private lemma exists_ucBall_subset_of_mem {f g : countableRangeSubring X} {ε : ℝ}
    (hg : g ∈ ucBall f ε) :
    ∃ δ > 0, ucBall g δ ⊆ ucBall f ε := by
  obtain ⟨r, hrε, hle⟩ := hg
  refine ⟨(ε - r) / 2, half_pos (sub_pos.mpr hrε), fun h ⟨s, hsδ, hgh⟩ ↦ ?_⟩
  refine ⟨r + s, by linarith, fun x ↦ ?_⟩
  have htri : |f.1 x - h.1 x| ≤ |f.1 x - g.1 x| + |g.1 x - h.1 x| := by
    simpa [sub_add_sub_cancel] using abs_add_le (f.1 x - g.1 x) (g.1 x - h.1 x)
  linarith [hle x, hgh x]

private lemma exists_ucBall_subset_inter {h f₁ f₂ : countableRangeSubring X} {ε₁ ε₂ : ℝ}
    (hh₁ : h ∈ ucBall f₁ ε₁) (hh₂ : h ∈ ucBall f₂ ε₂) :
    ∃ δ > 0, ucBall h δ ⊆ ucBall f₁ ε₁ ∩ ucBall f₂ ε₂ := by
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := exists_ucBall_subset_of_mem hh₁
  obtain ⟨δ₂, hδ₂, hsub₂⟩ := exists_ucBall_subset_of_mem hh₂
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun g ⟨s, hs, hhg⟩ ↦ ⟨hsub₁ ?_, hsub₂ ?_⟩⟩
  · exact ⟨s, lt_of_lt_of_le hs (min_le_left _ _), hhg⟩
  · exact ⟨s, lt_of_lt_of_le hs (min_le_right _ _), hhg⟩

/-- Every $U_c$-ball `ucBall f ε` with `0 < ε` is open in `ucTopology X`. -/
theorem isOpen_ucBall {f : countableRangeSubring X} {ε : ℝ} (hε : 0 < ε) :
    @IsOpen (countableRangeSubring X) (ucTopology X) (ucBall f ε) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨f, ε, hε, rfl⟩

private lemma ucBall_preimage_mem_nhds {x : UcCarrier X} {ε : ℝ} (hε : 0 < ε) :
    UcCarrier.val ⁻¹' ucBall x.val ε ∈ 𝓝 x :=
  (isOpen_preimage_ucVal_iff.mpr (isOpen_ucBall hε)).mem_nhds (self_mem_ucBall hε)

/-- Neighborhood characterization in `ucTopology X`: $s \in \mathcal{N}_{U_c}(f)$ if and only if
$U_c(f, \varepsilon) \subseteq s$ for some $\varepsilon > 0$. -/
theorem mem_nhds_ucTopology_iff {f : countableRangeSubring X}
    {s : Set (countableRangeSubring X)} :
    s ∈ @nhds (countableRangeSubring X) (ucTopology X) f ↔
      ∃ ε > 0, ucBall f ε ⊆ s := by
  have hind : @Topology.IsInducing (UcCarrier X) (countableRangeSubring X)
      instTopUcCarrier (ucTopology X) UcCarrier.val :=
    @Topology.IsInducing.mk (UcCarrier X) (countableRangeSubring X)
      instTopUcCarrier (ucTopology X) UcCarrier.val rfl
  have hnhds : s ∈ @nhds (countableRangeSubring X) (ucTopology X) f ↔
      UcCarrier.val ⁻¹' s ∈ 𝓝 (UcCarrier.mk f) := by
    rw [@Topology.IsInducing.nhds_eq_comap _ _ UcCarrier.val (ucTopology X) instTopUcCarrier
      hind (UcCarrier.mk f), Filter.mem_comap]
    exact ⟨fun hs ↦ ⟨s, hs, subset_rfl⟩, fun ⟨t, ht, hts⟩ ↦
      Filter.mem_of_superset ht fun g hg ↦ hts (show UcCarrier.mk g ∈ UcCarrier.val ⁻¹' t from hg)⟩
  rw [hnhds, mem_nhds_iff]
  refine ⟨?_, fun ⟨ε, hε, hsub⟩ ↦
    ⟨UcCarrier.val ⁻¹' ucBall f ε, fun _ hx ↦ hsub hx,
      isOpen_preimage_ucVal_iff.mpr (isOpen_ucBall hε), self_mem_ucBall hε⟩⟩
  rintro ⟨U, hUs, hUo, hfU⟩
  have hUo₀ : TopologicalSpace.GenerateOpen (ucBasis X) (UcCarrier.val '' U) :=
    isOpen_image_ucVal_iff.mpr hUo
  suffices ∀ V, TopologicalSpace.GenerateOpen (ucBasis X) V →
      ∀ f' ∈ V, ∃ ε > 0, ucBall f' ε ⊆ V by
    obtain ⟨ε, hε, hsub⟩ := this (UcCarrier.val '' U) hUo₀ f ⟨UcCarrier.mk f, hfU, rfl⟩
    exact ⟨ε, hε, fun g hg ↦ hUs (by
      have hmem : UcCarrier.mk g ∈ UcCarrier.val ⁻¹' (UcCarrier.val '' U) := hsub hg
      rwa [Set.preimage_image_eq U fun ⟨_⟩ ⟨_⟩ h ↦ congrArg UcCarrier.mk h] at hmem)⟩
  intro V hV
  induction hV with
  | basic _ hB =>
    rcases hB with ⟨f₀, ε₀, _, rfl⟩
    intro f' hf'
    exact exists_ucBall_subset_of_mem hf'
  | univ => exact fun _ _ ↦ ⟨1, zero_lt_one, Set.subset_univ _⟩
  | inter _ _ _ _ ih₁ ih₂ =>
    intro f' ⟨hf₁, hg₂⟩
    obtain ⟨ε₁, hε₁, hsub₁⟩ := ih₁ f' hf₁
    obtain ⟨ε₂, hε₂, hsub₂⟩ := ih₂ f' hg₂
    obtain ⟨ε, hε, hsub⟩ := exists_ucBall_subset_inter
      (self_mem_ucBall (f := f') hε₁) (self_mem_ucBall (f := f') hε₂)
    exact ⟨ε, hε, fun g hg ↦ ⟨hsub₁ (hsub hg).1, hsub₂ (hsub hg).2⟩⟩
  | sUnion _ _ ih =>
    rintro f' ⟨W, hWS, hfW⟩
    obtain ⟨ε, hε, hsub⟩ := ih W hWS f' hfW
    exact ⟨ε, hε, hsub.trans (Set.subset_sUnion_of_mem hWS)⟩

private lemma mem_nhds_ucCarrier_iff {x : UcCarrier X} {s : Set (UcCarrier X)} :
    s ∈ 𝓝 x ↔ ∃ ε > 0, UcCarrier.val ⁻¹' ucBall x.val ε ⊆ s := by
  refine ⟨fun hs ↦ ?_, fun ⟨ε, hε, hsub⟩ ↦
    Filter.mem_of_superset (ucBall_preimage_mem_nhds hε) hsub⟩
  obtain ⟨U, hUs, hUo, hxU⟩ := mem_nhds_iff.mp hs
  obtain ⟨ε, hε, hεU⟩ := mem_nhds_ucTopology_iff.mp
    (@IsOpen.mem_nhds _ (ucTopology X) _ _ (isOpen_image_ucVal_iff.mpr hUo) ⟨x, hxU, rfl⟩)
  exact ⟨ε, hε, fun ⟨f⟩ hf ↦ hUs (by
    have hmem : UcCarrier.mk f ∈ UcCarrier.val ⁻¹' (UcCarrier.val '' U) := hεU hf
    rwa [Set.preimage_image_eq U fun ⟨_⟩ ⟨_⟩ h ↦ congrArg UcCarrier.mk h] at hmem)⟩

/-- The family `ucBasis X` is a topological basis for `ucTopology X`. -/
theorem isTopologicalBasis_ucBasis :
    @TopologicalSpace.IsTopologicalBasis (countableRangeSubring X) (ucTopology X) (ucBasis X) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (t := ucTopology X)
    (fun _ hB ↦ TopologicalSpace.isOpen_generateFrom_of_mem hB) fun f U hfU hUo ↦ ?_
  obtain ⟨ε, hε, hsub⟩ :=
    mem_nhds_ucTopology_iff.mp (@IsOpen.mem_nhds _ (ucTopology X) _ _ hUo hfU)
  exact ⟨ucBall f ε, ⟨f, ε, hε, rfl⟩, self_mem_ucBall hε, hsub⟩

private lemma isTopologicalAddGroup_ucCarrier : IsTopologicalAddGroup (UcCarrier X) where
  continuous_add := by
    rw [@continuous_iff_continuousAt _ _
      (@instTopologicalSpaceProd _ _ instTopUcCarrier instTopUcCarrier) instTopUcCarrier]
    rintro ⟨⟨f₀⟩, ⟨g₀⟩⟩
    change Filter.Tendsto (fun p : UcCarrier X × UcCarrier X ↦ p.1 + p.2)
      (@nhds _ (@instTopologicalSpaceProd _ _ instTopUcCarrier instTopUcCarrier) (⟨f₀⟩, ⟨g₀⟩))
      (@nhds _ instTopUcCarrier (⟨f₀⟩ + ⟨g₀⟩))
    rw [Filter.tendsto_iff_forall_eventually_mem]
    intro s hs
    obtain ⟨ε, hε, hε_sub⟩ := mem_nhds_ucCarrier_iff.mp hs
    rw [@nhds_prod_eq _ _ instTopUcCarrier instTopUcCarrier ⟨f₀⟩ ⟨g₀⟩]
    refine Filter.eventually_of_mem
      (Filter.prod_mem_prod (ucBall_preimage_mem_nhds (x := ⟨f₀⟩) (half_pos hε))
        (ucBall_preimage_mem_nhds (x := ⟨g₀⟩) (half_pos hε))) ?_
    rintro ⟨⟨f⟩, ⟨g⟩⟩ ⟨⟨r₁, hr₁, hf⟩, ⟨r₂, hr₂, hg⟩⟩
    refine hε_sub ⟨r₁ + r₂, by linarith, fun x ↦ ?_⟩
    change |(f₀ + g₀).1 x - (f + g).1 x| ≤ r₁ + r₂
    have htri : |(f₀ + g₀).1 x - (f + g).1 x| ≤ |f₀.1 x - f.1 x| + |g₀.1 x - g.1 x| := by
      simpa [sub_add_sub_comm] using abs_add_le (f₀.1 x - f.1 x) (g₀.1 x - g.1 x)
    linarith [hf x, hg x]
  continuous_neg := by
    rw [@continuous_iff_continuousAt _ _ instTopUcCarrier instTopUcCarrier]
    rintro ⟨f₀⟩
    change Filter.Tendsto (fun a : UcCarrier X ↦ -a)
      (@nhds _ instTopUcCarrier ⟨f₀⟩) (@nhds _ instTopUcCarrier (-⟨f₀⟩))
    rw [Filter.tendsto_iff_forall_eventually_mem]
    intro s hs
    obtain ⟨ε, hε, hε_sub⟩ := mem_nhds_ucCarrier_iff.mp hs
    refine Filter.eventually_of_mem (ucBall_preimage_mem_nhds hε)
      fun ⟨f⟩ ⟨r, hrε, hf⟩ ↦ hε_sub ⟨r, hrε, fun x ↦ ?_⟩
    change |-f₀.1 x - -f.1 x| ≤ r
    rw [neg_sub_neg, abs_sub_comm]
    exact hf x

/-- Under `ucTopology X`, $C_c(X)$ is an additive topological group for every topological space
$X$. -/
theorem isTopologicalAddGroup_ucTopology :
    @IsTopologicalAddGroup (countableRangeSubring X) (ucTopology X) _ := by
  have _ : IsTopologicalAddGroup (UcCarrier X) := isTopologicalAddGroup_ucCarrier
  refine @IsTopologicalAddGroup.mk (countableRangeSubring X) (ucTopology X) _
    (@ContinuousAdd.mk (countableRangeSubring X) (ucTopology X) _ ?_)
    (@ContinuousNeg.mk (countableRangeSubring X) (ucTopology X) _ ?_)
  · rw [continuous_def]
    intro U hUo
    have hpre : IsOpen ((fun p : UcCarrier X × UcCarrier X ↦ p.1 + p.2) ⁻¹'
        (UcCarrier.val ⁻¹' U)) :=
      (isOpen_preimage_ucVal_iff.mpr hUo).preimage continuous_add
    rw [@isOpen_prod_iff _ _ instTopUcCarrier instTopUcCarrier] at hpre
    rw [@isOpen_prod_iff _ _ (ucTopology X) (ucTopology X)]
    intro f g hfg
    obtain ⟨u, v, huo, hvo, hfu, hgv, huv⟩ := hpre ⟨f⟩ ⟨g⟩ hfg
    refine ⟨UcCarrier.val '' u, UcCarrier.val '' v, isOpen_image_ucVal_iff.mpr huo,
      isOpen_image_ucVal_iff.mpr hvo, ⟨⟨f⟩, hfu, rfl⟩, ⟨⟨g⟩, hgv, rfl⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨⟨⟨a'⟩, ha', rfl⟩, ⟨⟨b'⟩, hb', rfl⟩⟩
    exact huv (Set.mk_mem_prod ha' hb')
  · rw [continuous_def]
    intro U hUo
    exact isOpen_preimage_ucVal_iff.mp
      ((isOpen_preimage_ucVal_iff.mpr hUo).preimage continuous_neg)

end UcTopologyCarrier

/-! ### 3. Pseudocompactness via $(C_c(X), U_c)$ -/

section Theorem52

variable {X : Type*} [TopologicalSpace X]

private noncomputable def pseudoToBounded [hp : TopologicalSpace.IsPseudocompact X] :
    countableRangeSubring X →+* (X →ᵇ ℝ) :=
  (ContinuousMap.boundedSubringRingEquiv X).toRingHom.comp
    (Subring.inclusion fun _ _ ↦
      (ContinuousMap.boundedSubring_eq_top_iff_isPseudocompact.mpr hp).symm ▸ Subring.mem_top _)

private lemma pseudoToBounded_apply [TopologicalSpace.IsPseudocompact X]
    (f : countableRangeSubring X) (x : X) :
    pseudoToBounded f x = f.1 x :=
  rfl

private lemma pseudoToBounded_smul [TopologicalSpace.IsPseudocompact X]
    (r : ℝ) (f : countableRangeSubring X) :
    pseudoToBounded (r • f) = r • pseudoToBounded f := by
  ext x; rfl

private lemma mem_ucBall_iff_dist_pseudoToBounded_lt [TopologicalSpace.IsPseudocompact X]
    {f g : countableRangeSubring X} {ε : ℝ} (hε : 0 < ε) :
    g ∈ ucBall f ε ↔ dist (pseudoToBounded g) (pseudoToBounded f) < ε := by
  refine ⟨fun ⟨r, hrε, hle⟩ ↦ ?_, fun hdist ↦ ?_⟩
  · have hmax_nonneg : 0 ≤ max r 0 := le_max_right r 0
    have hdist_le : dist (pseudoToBounded g) (pseudoToBounded f) ≤ max r 0 :=
      (BoundedContinuousFunction.dist_le hmax_nonneg).mpr fun x ↦ by
        simp only [Real.dist_eq, abs_sub_comm, pseudoToBounded_apply]
        exact (hle x).trans (le_max_left r 0)
    exact hdist_le.trans_lt (max_lt hrε hε)
  · refine ⟨dist (pseudoToBounded g) (pseudoToBounded f), hdist, fun x ↦ ?_⟩
    simpa only [Real.dist_eq, abs_sub_comm, pseudoToBounded_apply] using
      BoundedContinuousFunction.dist_coe_le_dist (x := x)
        (f := pseudoToBounded g) (g := pseudoToBounded f)

private lemma ucTopology_eq_induced_pseudoToBounded [TopologicalSpace.IsPseudocompact X] :
    ucTopology X = TopologicalSpace.induced (pseudoToBounded (X := X)) inferInstance := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨V, hVo, rfl⟩
    rw [@isOpen_iff_mem_nhds _ (ucTopology X)]
    intro f hf
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVo (pseudoToBounded f) hf
    rw [mem_nhds_ucTopology_iff]
    refine ⟨ε, hε, fun g hg ↦ hball ?_⟩
    rwa [Metric.mem_ball, ← mem_ucBall_iff_dist_pseudoToBounded_lt hε]
  · refine le_generateFrom ?_
    rintro _ ⟨f, ε, hε, rfl⟩
    rw [isOpen_induced_iff]
    refine ⟨Metric.ball (pseudoToBounded f) ε, Metric.isOpen_ball, Set.ext fun g ↦ ?_⟩
    simp [Metric.mem_ball, mem_ucBall_iff_dist_pseudoToBounded_lt hε]

private lemma isTopologicalRing_ucTopology_of_isPseudocompact
    [TopologicalSpace.IsPseudocompact X] :
    @IsTopologicalRing (countableRangeSubring X) (ucTopology X) _ := by
  have hind : @Topology.IsInducing (countableRangeSubring X) (X →ᵇ ℝ)
      (ucTopology X) inferInstance pseudoToBounded :=
    @Topology.IsInducing.mk (countableRangeSubring X) (X →ᵇ ℝ)
      (ucTopology X) inferInstance pseudoToBounded ucTopology_eq_induced_pseudoToBounded
  have hcont_mul : @Continuous (countableRangeSubring X × countableRangeSubring X)
      (countableRangeSubring X)
      (@instTopologicalSpaceProd _ _ (ucTopology X) (ucTopology X)) (ucTopology X)
      (fun p ↦ p.1 * p.2) := by
    refine (@Topology.IsInducing.continuous_iff _ _ _
      (fun p : countableRangeSubring X × countableRangeSubring X ↦ p.1 * p.2) pseudoToBounded
      (ucTopology X) (@instTopologicalSpaceProd _ _ (ucTopology X) (ucTopology X))
      inferInstance hind).mpr ?_
    have h1 : @Continuous (countableRangeSubring X) (X →ᵇ ℝ) (ucTopology X) inferInstance
        pseudoToBounded :=
      (ucTopology_eq_induced_pseudoToBounded (X := X)).symm ▸ continuous_induced_dom
    have hcomp : (pseudoToBounded ∘ fun p : countableRangeSubring X × countableRangeSubring X ↦
        p.1 * p.2) = fun p ↦ pseudoToBounded p.1 * pseudoToBounded p.2 :=
      funext fun ⟨a, b⟩ ↦ map_mul pseudoToBounded a b
    exact hcomp.symm ▸ @Continuous.mul (X →ᵇ ℝ) _ _ inferInstance _
      (@instTopologicalSpaceProd _ _ (ucTopology X) (ucTopology X))
      (fun p ↦ pseudoToBounded p.1) (fun p ↦ pseudoToBounded p.2)
      (@Continuous.comp _ (countableRangeSubring X) (X →ᵇ ℝ)
        (@instTopologicalSpaceProd _ _ (ucTopology X) (ucTopology X)) (ucTopology X) inferInstance
        _ _ h1 (@continuous_fst _ _ (ucTopology X) (ucTopology X)))
      (@Continuous.comp _ (countableRangeSubring X) (X →ᵇ ℝ)
        (@instTopologicalSpaceProd _ _ (ucTopology X) (ucTopology X)) (ucTopology X) inferInstance
        _ _ h1 (@continuous_snd _ _ (ucTopology X) (ucTopology X)))
  have hadd := isTopologicalAddGroup_ucTopology (X := X)
  exact @IsTopologicalRing.mk (countableRangeSubring X) (ucTopology X) _
    (@IsTopologicalSemiring.mk (countableRangeSubring X) (ucTopology X) _
      (@IsTopologicalAddGroup.toContinuousAdd _ (ucTopology X) _ hadd)
      (@ContinuousMul.mk (countableRangeSubring X) (ucTopology X) _ hcont_mul))
    (@IsTopologicalAddGroup.toContinuousNeg _ (ucTopology X) _ hadd)

private lemma continuousSMul_ucTopology_of_isPseudocompact
    [TopologicalSpace.IsPseudocompact X] :
    @ContinuousSMul ℝ (countableRangeSubring X) _ _ (ucTopology X) := by
  have hind : @Topology.IsInducing (countableRangeSubring X) (X →ᵇ ℝ)
      (ucTopology X) inferInstance pseudoToBounded :=
    @Topology.IsInducing.mk (countableRangeSubring X) (X →ᵇ ℝ)
      (ucTopology X) inferInstance pseudoToBounded ucTopology_eq_induced_pseudoToBounded
  refine @ContinuousSMul.mk ℝ (countableRangeSubring X) _ _ (ucTopology X) ?_
  refine (@Topology.IsInducing.continuous_iff _ _ _
    (fun p : ℝ × countableRangeSubring X ↦ p.1 • p.2) pseudoToBounded
    (ucTopology X) (@instTopologicalSpaceProd ℝ (countableRangeSubring X) _ (ucTopology X))
    inferInstance hind).mpr ?_
  have h1 : @Continuous (countableRangeSubring X) (X →ᵇ ℝ) (ucTopology X) inferInstance
      pseudoToBounded :=
    (ucTopology_eq_induced_pseudoToBounded (X := X)).symm ▸ continuous_induced_dom
  have hcomp : (pseudoToBounded ∘ fun p : ℝ × countableRangeSubring X ↦ p.1 • p.2) =
      fun p ↦ p.1 • pseudoToBounded p.2 :=
    funext fun ⟨r, f⟩ ↦ pseudoToBounded_smul r f
  have hpair : @Continuous (ℝ × countableRangeSubring X) (ℝ × (X →ᵇ ℝ))
      (@instTopologicalSpaceProd ℝ (countableRangeSubring X) _ (ucTopology X)) inferInstance
      (fun p ↦ (p.1, pseudoToBounded p.2)) :=
    @Continuous.prodMk ℝ (X →ᵇ ℝ) (ℝ × countableRangeSubring X) _ _
      (@instTopologicalSpaceProd ℝ (countableRangeSubring X) _ (ucTopology X))
      (fun p ↦ p.1) (fun p ↦ pseudoToBounded p.2)
      (@continuous_fst ℝ (countableRangeSubring X) _ (ucTopology X))
      (@Continuous.comp _ (countableRangeSubring X) (X →ᵇ ℝ)
        (@instTopologicalSpaceProd ℝ (countableRangeSubring X) _ (ucTopology X))
        (ucTopology X) inferInstance _ _ h1
        (@continuous_snd ℝ (countableRangeSubring X) _ (ucTopology X)))
  exact hcomp.symm ▸ @Continuous.comp (ℝ × countableRangeSubring X) (ℝ × (X →ᵇ ℝ)) (X →ᵇ ℝ)
    (@instTopologicalSpaceProd ℝ (countableRangeSubring X) _ (ucTopology X))
    inferInstance inferInstance _ _
    (@continuous_smul ℝ (X →ᵇ ℝ) _ _ _ inferInstance) hpair

private lemma isOpen_setOf_isUnit_ucTopology_of_isPseudocompact
    [TopologicalSpace.IsPseudocompact X] :
    @IsOpen (countableRangeSubring X) (ucTopology X)
      {u : countableRangeSubring X | IsUnit u} := by
  have heq : {u : countableRangeSubring X | IsUnit u} =
      pseudoToBounded ⁻¹' {v : X →ᵇ ℝ | IsUnit v} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    refine ⟨fun hu ↦ hu.map pseudoToBounded, fun ⟨w, hw⟩ ↦ ?_⟩
    rw [isUnit_countableRangeSubring_iff_forall_ne_zero]
    intro x hux
    have h1 : (w.inv * w.val) x = (1 : X →ᵇ ℝ) x := congrArg (· x) w.inv_mul
    rw [hw] at h1
    simp [pseudoToBounded_apply, hux] at h1
  rw [heq, ucTopology_eq_induced_pseudoToBounded]
  exact isOpen_induced Units.isOpen

/-- Four-way characterization of pseudocompactness on a zero-dimensional space $X$ via the
$U_c$-topology on $C_c(X)$: $X$ is pseudocompact if and only if $(C_c(X), U_c)$ is a topological
ring, if and only if $(C_c(X), U_c)$ is an $\mathbb{R}$-topological vector space, and if and only
if the unit group of $C_c(X)$ is open in `ucTopology X`. -/
theorem isPseudocompact_ucTopology_tfae [ZeroDimensionalSpace X] :
    List.TFAE [
      TopologicalSpace.IsPseudocompact X,
      @IsTopologicalRing (countableRangeSubring X) (ucTopology X) _,
      @IsTopologicalAddGroup (countableRangeSubring X) (ucTopology X) _ ∧
        @ContinuousSMul ℝ (countableRangeSubring X) _ _ (ucTopology X),
      @IsOpen (countableRangeSubring X) (ucTopology X) {u : countableRangeSubring X | IsUnit u}
    ] := by
  tfae_have 1 → 2 := fun hp ↦
    @isTopologicalRing_ucTopology_of_isPseudocompact X _ hp
  tfae_have 1 → 3 := fun hp ↦
    ⟨isTopologicalAddGroup_ucTopology, @continuousSMul_ucTopology_of_isPseudocompact X _ hp⟩
  tfae_have 1 → 4 := fun hp ↦
    @isOpen_setOf_isUnit_ucTopology_of_isPseudocompact X _ hp
  tfae_have 2 → 1 := by
    intro hring
    by_contra hnp
    obtain ⟨f, hf_cnt, hf_ge, hunbdd⟩ :=
      not_isPseudocompact_iff_exists_unbounded_countableRangeSubring.mp hnp
    let f₀ : countableRangeSubring X := ⟨f, hf_cnt⟩
    have hmul_cont := @IsTopologicalSemiring.toContinuousMul (countableRangeSubring X)
      (ucTopology X) _ (@IsTopologicalRing.toIsTopologicalSemiring _ (ucTopology X) _ hring)
    have hmul_fun : @Continuous (countableRangeSubring X × countableRangeSubring X)
        (countableRangeSubring X)
        (@instTopologicalSpaceProd _ _ (ucTopology X) (ucTopology X)) (ucTopology X)
        (fun p ↦ p.1 * p.2) :=
      @ContinuousMul.continuous_mul _ (ucTopology X) _ hmul_cont
    have hnhds : {p : countableRangeSubring X × countableRangeSubring X |
        p.1 * p.2 ∈ ucBall (0 : countableRangeSubring X) 1} ∈
        @nhds (countableRangeSubring X × countableRangeSubring X)
          (@instTopologicalSpaceProd _ _ (ucTopology X) (ucTopology X)) (0, f₀) := by
      have h0 : (0 : countableRangeSubring X) * f₀ = 0 := zero_mul f₀
      have hopen0 : @IsOpen (countableRangeSubring X) (ucTopology X)
          (ucBall (0 : countableRangeSubring X) 1) := isOpen_ucBall zero_lt_one
      have hmem0 : (0 : countableRangeSubring X) * f₀ ∈
          ucBall (0 : countableRangeSubring X) 1 := by
        rw [h0]; exact self_mem_ucBall zero_lt_one
      exact @ContinuousAt.preimage_mem_nhds _ _
        (@instTopologicalSpaceProd _ _ (ucTopology X) (ucTopology X)) (ucTopology X)
        (fun p : countableRangeSubring X × countableRangeSubring X ↦ p.1 * p.2) (0, f₀)
        (ucBall 0 1) (@Continuous.continuousAt _ _
          (@instTopologicalSpaceProd _ _ (ucTopology X) (ucTopology X)) (ucTopology X)
          _ (0, f₀) hmul_fun)
        (@IsOpen.mem_nhds _ (ucTopology X) _ _ hopen0 hmem0)
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp
      ((@nhds_prod_eq _ _ (ucTopology X) (ucTopology X) 0 f₀) ▸ hnhds)
    obtain ⟨ε, hε, hεU⟩ := mem_nhds_ucTopology_iff.mp hU
    obtain ⟨δ, hδ, hδV⟩ := mem_nhds_ucTopology_iff.mp hV
    let c₀ : countableRangeSubring X :=
      ⟨ContinuousMap.const X (ε / 2), const_mem_countableRangeSubring (ε / 2)⟩
    have hc₀_mem : c₀ ∈ ucBall (0 : countableRangeSubring X) ε := by
      refine ⟨ε / 2, half_lt_self hε, fun x ↦ ?_⟩
      change |0 - ε / 2| ≤ ε / 2
      rw [zero_sub, abs_neg, abs_of_pos (half_pos hε)]
    have hprod_mem : c₀ * f₀ ∈ ucBall (0 : countableRangeSubring X) 1 :=
      hUV (Set.mk_mem_prod (hεU hc₀_mem) (hδV (self_mem_ucBall hδ)))
    obtain ⟨r, hr1, hr_le⟩ := hprod_mem
    obtain ⟨x, hx⟩ := hunbdd (2 / ε)
    have hval := hr_le x
    change |0 - (ε / 2) * f x| ≤ r at hval
    have hpos_prod : 0 < (ε / 2) * f x :=
      mul_pos (half_pos hε) (lt_of_lt_of_le zero_lt_one (hf_ge x))
    rw [zero_sub, abs_neg, abs_of_pos hpos_prod] at hval
    have hgt : 1 < (ε / 2) * f x := by
      have hmul := (div_lt_iff₀' hε).mp hx
      linarith
    linarith
  tfae_have 3 → 1 := by
    rintro ⟨_, hsmul⟩
    by_contra hnp
    obtain ⟨f, hf_cnt, hf_ge, hunbdd⟩ :=
      not_isPseudocompact_iff_exists_unbounded_countableRangeSubring.mp hnp
    let f₀ : countableRangeSubring X := ⟨f, hf_cnt⟩
    have hsmul_cont : @Continuous (ℝ × countableRangeSubring X) (countableRangeSubring X)
        (@instTopologicalSpaceProd ℝ (countableRangeSubring X) _ (ucTopology X))
        (ucTopology X) (fun p ↦ p.1 • p.2) :=
      @ContinuousSMul.continuous_smul ℝ (countableRangeSubring X) _ _ (ucTopology X) hsmul
    have hnhds : {p : ℝ × countableRangeSubring X |
        p.1 • p.2 ∈ ucBall (0 : countableRangeSubring X) 1} ∈
        @nhds (ℝ × countableRangeSubring X)
          (@instTopologicalSpaceProd ℝ (countableRangeSubring X) _ (ucTopology X)) (0, f₀) := by
      have h0 : (0 : ℝ) • f₀ = 0 := zero_smul ℝ f₀
      have hopen0 : @IsOpen (countableRangeSubring X) (ucTopology X)
          (ucBall (0 : countableRangeSubring X) 1) := isOpen_ucBall zero_lt_one
      have hmem0 : (0 : ℝ) • f₀ ∈ ucBall (0 : countableRangeSubring X) 1 := by
        rw [h0]; exact self_mem_ucBall zero_lt_one
      exact @ContinuousAt.preimage_mem_nhds _ _
        (@instTopologicalSpaceProd ℝ (countableRangeSubring X) _ (ucTopology X)) (ucTopology X)
        (fun p : ℝ × countableRangeSubring X ↦ p.1 • p.2) (0, f₀)
        (ucBall 0 1) (@Continuous.continuousAt _ _
          (@instTopologicalSpaceProd ℝ (countableRangeSubring X) _ (ucTopology X)) (ucTopology X)
          _ (0, f₀) hsmul_cont)
        (@IsOpen.mem_nhds _ (ucTopology X) _ _ hopen0 hmem0)
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp
      ((@nhds_prod_eq ℝ (countableRangeSubring X) _ (ucTopology X) 0 f₀) ▸ hnhds)
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨δ, hδ, hδV⟩ := mem_nhds_ucTopology_iff.mp hV
    have hhalf_mem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    have hsmul_mem : (ε / 2) • f₀ ∈ ucBall (0 : countableRangeSubring X) 1 :=
      hUV (Set.mk_mem_prod (hεU hhalf_mem) (hδV (self_mem_ucBall hδ)))
    obtain ⟨r, hr1, hr_le⟩ := hsmul_mem
    obtain ⟨x, hx⟩ := hunbdd (2 / ε)
    have hval := hr_le x
    change |0 - (ε / 2) * f x| ≤ r at hval
    have hpos_prod : 0 < (ε / 2) * f x :=
      mul_pos (half_pos hε) (lt_of_lt_of_le zero_lt_one (hf_ge x))
    rw [zero_sub, abs_neg, abs_of_pos hpos_prod] at hval
    have hgt : 1 < (ε / 2) * f x := by
      have hmul := (div_lt_iff₀' hε).mp hx
      linarith
    linarith
  tfae_have 4 → 1 := by
    intro hopen
    by_contra hnp
    obtain ⟨f, hf_cnt, hf_ge, hunbdd⟩ :=
      not_isPseudocompact_iff_exists_unbounded_countableRangeSubring.mp hnp
    let f₀ : countableRangeSubring X := ⟨f, hf_cnt⟩
    have hf₀_unit : IsUnit f₀ :=
      isUnit_countableRangeSubring_iff_forall_ne_zero.mpr fun x ↦
        (lt_of_lt_of_le zero_lt_one (hf_ge x)).ne'
    obtain ⟨u, hu⟩ := hf₀_unit
    let g₀ : countableRangeSubring X := (u⁻¹ : (countableRangeSubring X)ˣ)
    have hg₀_unit : IsUnit g₀ := (u⁻¹).isUnit
    obtain ⟨ε, hε, hball⟩ := mem_nhds_ucTopology_iff.mp
      (@IsOpen.mem_nhds _ (ucTopology X) _ _ hopen hg₀_unit)
    obtain ⟨a, ha⟩ := hunbdd (2 / ε)
    have hfa_pos : 0 < f a := lt_of_lt_of_le zero_lt_one (hf_ge a)
    have hg₀a_eq : g₀.1 a = (f a)⁻¹ := by
      have hmul : g₀.1 a * f a = 1 := by
        have h1 : (u⁻¹ * u : countableRangeSubring X).1 a = 1 :=
          congrArg (fun k : countableRangeSubring X ↦ k.1 a) u.inv_mul
        rwa [hu] at h1
      exact eq_inv_of_mul_eq_one_left hmul
    have hg₀a_pos : 0 < g₀.1 a := hg₀a_eq ▸ inv_pos.mpr hfa_pos
    have hg₀a_lt : g₀.1 a < ε / 2 := by
      rw [hg₀a_eq, inv_lt_comm₀ hfa_pos (half_pos hε)]
      have hinv : (ε / 2)⁻¹ = 2 / ε := by field_simp
      rwa [hinv]
    let cₐ : countableRangeSubring X :=
      ⟨ContinuousMap.const X (g₀.1 a), const_mem_countableRangeSubring (g₀.1 a)⟩
    let h₀ : countableRangeSubring X := g₀ - cₐ
    have hh₀_mem : h₀ ∈ ucBall g₀ ε := by
      refine ⟨ε / 2, half_lt_self hε, fun x ↦ ?_⟩
      change |g₀.1 x - (g₀.1 x - g₀.1 a)| ≤ ε / 2
      rw [sub_sub_cancel, abs_of_pos hg₀a_pos]
      exact hg₀a_lt.le
    have hh₀_ne : h₀.1 a ≠ 0 :=
      isUnit_countableRangeSubring_iff_forall_ne_zero.mp (hball hh₀_mem) a
    exact hh₀_ne (sub_self (g₀.1 a))
  tfae_finish

end Theorem52

/-! ### 4. Relative $m_c$-topology vs. uniform norm topology on $C_c^*(X)$ -/

section Theorem53

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- Canonical inclusion $C_c^*(X) \to C_c(X)$ of bounded countable-range continuous functions into
all countable-range continuous functions. -/
def countableBoundedToRange : countableBoundedSubring X → countableRangeSubring X :=
  fun f ↦ ⟨f.1, countableBoundedSubring_le_countableRangeSubring X f.2⟩

variable (X) in
/-- The relative $m_c$-topology on $C_c^*(X)$ induced by the inclusion $C_c^*(X) \hookrightarrow
C_c(X)$ into $(C_c(X), m_c)$. -/
@[instance_reducible]
def relativeMcTopology : TopologicalSpace (countableBoundedSubring X) :=
  TopologicalSpace.induced (countableBoundedToRange X) (mcTopology X)

variable (X) in
/-- The uniform norm topology on $C_c^*(X)$ induced by the canonical isomorphism
$C^*(X) \simeq+* (X \to^{\mathrm{b}} \mathbb{R})$ restricted to $C_c^*(X)$. -/
@[instance_reducible]
noncomputable def uniformNormTopology : TopologicalSpace (countableBoundedSubring X) :=
  TopologicalSpace.induced
    (ContinuousMap.boundedSubringRingEquiv X ∘
      Subring.inclusion (countableBoundedSubring_le_boundedSubring X))
    inferInstance

variable (X) in
private noncomputable def boundedToBoundedFun :
    countableBoundedSubring X →+* (X →ᵇ ℝ) :=
  (ContinuousMap.boundedSubringRingEquiv X).toRingHom.comp
    (Subring.inclusion (countableBoundedSubring_le_boundedSubring X))

private lemma boundedToBoundedFun_apply (f : countableBoundedSubring X) (x : X) :
    boundedToBoundedFun X f x = f.1 x :=
  rfl

/-- $\mathbb{R}$-module structure on $C_c^*(X)$ induced by pointwise scalar multiplication. -/
local instance instModuleCountableBoundedSubring : Module ℝ (countableBoundedSubring X) where
  smul c f := ⟨c • f.1,
    ⟨(f.2.1.image (c * ·)).mono <| by rintro _ ⟨x, rfl⟩; exact ⟨f.1 x, ⟨x, rfl⟩, rfl⟩,
     let ⟨C, hC⟩ := f.2.2
     ⟨|c| * C, fun x ↦ by
       change |c * f.1 x| ≤ |c| * C
       rw [abs_mul]
       exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)⟩⟩⟩
  one_smul f := Subtype.ext (one_smul ℝ f.1)
  mul_smul a b f := Subtype.ext (mul_smul a b f.1)
  smul_zero a := Subtype.ext (smul_zero a)
  smul_add a f g := Subtype.ext (smul_add a f.1 g.1)
  add_smul a b f := Subtype.ext (add_smul a b f.1)
  zero_smul f := Subtype.ext (zero_smul ℝ f.1)

private lemma boundedToBoundedFun_smul (c : ℝ) (f : countableBoundedSubring X) :
    boundedToBoundedFun X (c • f) = c • boundedToBoundedFun X f := by
  ext x; rfl

/-- For every topological space $X$, the relative $m_c$-topology on $C_c^*(X)$ is finer than the
uniform norm topology (`relativeMcTopology X ≤ uniformNormTopology X`). -/
theorem relativeMcTopology_le_uniformNormTopology :
    relativeMcTopology X ≤ uniformNormTopology X := by
  rintro _ ⟨V, hVo, rfl⟩
  rw [@isOpen_iff_mem_nhds _ (relativeMcTopology X)]
  intro f hf
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVo (boundedToBoundedFun X f) hf
  let u : countableRangeSubring X :=
    ⟨ContinuousMap.const X (ε / 2), const_mem_countableRangeSubring (ε / 2)⟩
  have hu : IsPositiveUnit u :=
    isPositiveUnit_iff_forall_pos.mpr fun _ ↦ half_pos hε
  have hmc_open : @IsOpen (countableBoundedSubring X) (relativeMcTopology X)
      ((countableBoundedToRange X) ⁻¹' mcBall (countableBoundedToRange X f) u) :=
    @isOpen_induced _ _ (mcTopology X) (countableBoundedToRange X) _ (isOpen_mcBall hu)
  refine Filter.mem_of_superset
    (@IsOpen.mem_nhds _ (relativeMcTopology X) _ _ hmc_open (self_mem_mcBall hu)) ?_
  intro g hg
  refine hball ?_
  rw [Metric.mem_ball]
  have hle : dist (boundedToBoundedFun X g) (boundedToBoundedFun X f) ≤ ε / 2 := by
    refine (BoundedContinuousFunction.dist_le (half_pos hε).le).mpr fun x ↦ ?_
    have hgx : |g.1 x - f.1 x| < ε / 2 := hg x
    rw [Real.dist_eq, boundedToBoundedFun_apply, boundedToBoundedFun_apply]
    exact le_of_lt hgx
  exact hle.trans_lt (half_lt_self hε)

/-- On a zero-dimensional space $X$, $X$ is pseudocompact if and only if the relative
$m_c$-topology on $C_c^*(X)$ coincides with the uniform norm topology. -/
theorem isPseudocompact_iff_relativeMcTopology_eq_uniformNormTopology
    [ZeroDimensionalSpace X] :
    TopologicalSpace.IsPseudocompact X ↔ relativeMcTopology X = uniformNormTopology X := by
  refine ⟨fun hp ↦ le_antisymm relativeMcTopology_le_uniformNormTopology ?_, fun heq ↦ ?_⟩
  · rintro _ ⟨V, hVo, rfl⟩
    rw [@isOpen_iff_mem_nhds _ (uniformNormTopology X)]
    intro f hf
    obtain ⟨u, hu, huball⟩ := mem_nhds_mcTopology_iff.mp
      (@IsOpen.mem_nhds _ (mcTopology X) _ _ hVo hf)
    obtain ⟨v, hv⟩ := hu.2
    obtain ⟨Bv, hBv⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
      (TopologicalSpace.IsPseudocompact.isBounded_range (v.inv : countableRangeSubring X).1)
    let B : ℝ := max Bv 1
    have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right Bv 1)
    have hlam_le : ∀ x : X, 1 / B ≤ u.1 x := fun x ↦ by
      have hvx : |(v.inv : countableRangeSubring X).1 x| ≤ B := by
        have hx := Metric.mem_closedBall.mp (hBv ⟨x, rfl⟩)
        rw [dist_zero_right, Real.norm_eq_abs] at hx
        exact hx.trans (le_max_left Bv 1)
      have hmul : (v.inv : countableRangeSubring X).1 x * u.1 x = 1 := by
        have h1 : (v.inv * v.val).1 x = 1 :=
          congrArg (fun k : countableRangeSubring X ↦ k.1 x) v.inv_mul
        rwa [hv] at h1
      rw [div_le_iff₀ hB]
      have hle : |(v.inv : countableRangeSubring X).1 x| * u.1 x ≤ B * u.1 x :=
        mul_le_mul_of_nonneg_right hvx (hu.1 x).le
      have habs : (v.inv : countableRangeSubring X).1 x * u.1 x ≤
          |(v.inv : countableRangeSubring X).1 x| * u.1 x :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (hu.1 x).le
      linarith
    have hopen : @IsOpen (countableBoundedSubring X) (uniformNormTopology X)
        ((boundedToBoundedFun X) ⁻¹' Metric.ball (boundedToBoundedFun X f) (1 / B)) :=
      @isOpen_induced _ _ inferInstance (boundedToBoundedFun X) _ Metric.isOpen_ball
    refine Filter.mem_of_superset
      (@IsOpen.mem_nhds _ (uniformNormTopology X) _ _ hopen (Metric.mem_ball_self (by positivity)))
      ?_
    intro g hg
    refine huball fun x ↦ ?_
    have hdist : dist (boundedToBoundedFun X g x) (boundedToBoundedFun X f x) < 1 / B :=
      (BoundedContinuousFunction.dist_coe_le_dist (x := x)).trans_lt hg
    rw [Real.dist_eq, boundedToBoundedFun_apply, boundedToBoundedFun_apply] at hdist
    exact hdist.trans_le (hlam_le x)
  · by_contra hnp
    have hind : @Topology.IsInducing (countableBoundedSubring X) (X →ᵇ ℝ)
        (uniformNormTopology X) inferInstance (boundedToBoundedFun X) :=
      @Topology.IsInducing.mk (countableBoundedSubring X) (X →ᵇ ℝ)
        (uniformNormTopology X) inferInstance (boundedToBoundedFun X) rfl
    have hsmul_unif : @Continuous (ℝ × countableBoundedSubring X) (countableBoundedSubring X)
        (@instTopologicalSpaceProd ℝ (countableBoundedSubring X) _ (uniformNormTopology X))
        (uniformNormTopology X) (fun p ↦ p.1 • p.2) := by
      refine (@Topology.IsInducing.continuous_iff _ _ _
        (fun p : ℝ × countableBoundedSubring X ↦ p.1 • p.2) (boundedToBoundedFun X)
        (uniformNormTopology X)
        (@instTopologicalSpaceProd ℝ (countableBoundedSubring X) _ (uniformNormTopology X))
        inferInstance hind).mpr ?_
      have h1 : @Continuous (countableBoundedSubring X) (X →ᵇ ℝ) (uniformNormTopology X)
          inferInstance (boundedToBoundedFun X) := continuous_induced_dom
      have hcomp : (boundedToBoundedFun X ∘ fun p : ℝ × countableBoundedSubring X ↦ p.1 • p.2) =
          fun p ↦ p.1 • boundedToBoundedFun X p.2 :=
        funext fun ⟨r, f⟩ ↦ boundedToBoundedFun_smul r f
      have hpair : @Continuous (ℝ × countableBoundedSubring X) (ℝ × (X →ᵇ ℝ))
          (@instTopologicalSpaceProd ℝ (countableBoundedSubring X) _ (uniformNormTopology X))
          inferInstance (fun p ↦ (p.1, boundedToBoundedFun X p.2)) :=
        @Continuous.prodMk ℝ (X →ᵇ ℝ) (ℝ × countableBoundedSubring X) _ _
          (@instTopologicalSpaceProd ℝ (countableBoundedSubring X) _ (uniformNormTopology X))
          (fun p ↦ p.1) (fun p ↦ boundedToBoundedFun X p.2)
          (@continuous_fst ℝ (countableBoundedSubring X) _ (uniformNormTopology X))
          (@Continuous.comp _ (countableBoundedSubring X) (X →ᵇ ℝ)
            (@instTopologicalSpaceProd ℝ (countableBoundedSubring X) _ (uniformNormTopology X))
            (uniformNormTopology X) inferInstance _ _ h1
            (@continuous_snd ℝ (countableBoundedSubring X) _ (uniformNormTopology X)))
      exact hcomp.symm ▸ @Continuous.comp (ℝ × countableBoundedSubring X) (ℝ × (X →ᵇ ℝ)) (X →ᵇ ℝ)
        (@instTopologicalSpaceProd ℝ (countableBoundedSubring X) _ (uniformNormTopology X))
        inferInstance inferInstance _ _
        (@continuous_smul ℝ (X →ᵇ ℝ) _ _ _ inferInstance) hpair
    have hsmul_mc : @Continuous (ℝ × countableBoundedSubring X) (countableBoundedSubring X)
        (@instTopologicalSpaceProd ℝ (countableBoundedSubring X) _ (relativeMcTopology X))
        (relativeMcTopology X) (fun p ↦ p.1 • p.2) :=
      heq ▸ hsmul_unif
    obtain ⟨f, hf_cnt, hf_ge, hunbdd⟩ :=
      not_isPseudocompact_iff_exists_unbounded_countableRangeSubring.mp hnp
    let kC : C(X, ℝ) := ⟨fun x ↦ (f x)⁻¹,
      f.continuous.inv₀ fun x ↦ (lt_of_lt_of_le zero_lt_one (hf_ge x)).ne'⟩
    have hk_mem : kC ∈ countableBoundedSubring X := by
      refine ⟨(hf_cnt.image Inv.inv).mono <| by rintro _ ⟨x, rfl⟩; exact ⟨f x, ⟨x, rfl⟩, rfl⟩,
        ContinuousMap.mem_boundedSubring_iff.mpr ⟨1, fun x ↦ ?_⟩⟩
      change |(f x)⁻¹| ≤ 1
      have hpos : 0 < f x := lt_of_lt_of_le zero_lt_one (hf_ge x)
      rw [abs_of_pos (inv_pos.mpr hpos)]
      exact inv_le_one_of_one_le₀ (hf_ge x)
    let k : countableBoundedSubring X := ⟨kC, hk_mem⟩
    have hk_pos : IsPositiveUnit (countableBoundedToRange X k) :=
      isPositiveUnit_iff_forall_pos.mpr fun x ↦
        inv_pos.mpr (lt_of_lt_of_le zero_lt_one (hf_ge x))
    let W : Set (countableBoundedSubring X) :=
      (countableBoundedToRange X) ⁻¹' mcBall 0 (countableBoundedToRange X k)
    have hW_open : @IsOpen (countableBoundedSubring X) (relativeMcTopology X) W :=
      @isOpen_induced _ _ (mcTopology X) (countableBoundedToRange X) _ (isOpen_mcBall hk_pos)
    have hline_cont : @Continuous ℝ (countableBoundedSubring X) _ (relativeMcTopology X)
        (fun r : ℝ ↦ r • (1 : countableBoundedSubring X)) := by
      have hpair : @Continuous ℝ (ℝ × countableBoundedSubring X) _
          (@instTopologicalSpaceProd ℝ (countableBoundedSubring X) _ (relativeMcTopology X))
          (fun r : ℝ ↦ (r, (1 : countableBoundedSubring X))) := by
        rw [@continuous_prodMk ℝ ℝ (countableBoundedSubring X) _ _ (relativeMcTopology X)]
        exact ⟨continuous_id,
          @continuous_const ℝ (countableBoundedSubring X) _ (relativeMcTopology X) 1⟩
      exact @Continuous.comp ℝ (ℝ × countableBoundedSubring X) (countableBoundedSubring X) _
        (@instTopologicalSpaceProd ℝ (countableBoundedSubring X) _ (relativeMcTopology X))
        (relativeMcTopology X) _ _ hsmul_mc hpair
    have hpre_eq : (fun r : ℝ ↦ r • (1 : countableBoundedSubring X)) ⁻¹' W = {(0 : ℝ)} := by
      ext r
      simp only [Set.mem_preimage, Set.mem_singleton_iff, W, mem_mcBall_iff,
        countableBoundedToRange]
      refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
      · by_contra hr0
        have hr_pos : 0 < |r| := abs_pos.mpr hr0
        obtain ⟨x, hx⟩ := hunbdd (1 / |r|)
        have hlt : |r * 1 - 0| < (f x)⁻¹ := hr x
        rw [mul_one, sub_zero] at hlt
        have hfx_pos : 0 < f x := lt_of_lt_of_le zero_lt_one (hf_ge x)
        rw [lt_inv_comm₀ hr_pos hfx_pos, ← one_div] at hlt
        linarith
      · subst hr
        intro x
        change |(0 : ℝ) * 1 - 0| < (f x)⁻¹
        rw [mul_one, sub_self, abs_zero]
        exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one (hf_ge x))
    have hzero_open : IsOpen ({(0 : ℝ)} : Set ℝ) := by
      rw [← hpre_eq]
      exact @Continuous.isOpen_preimage ℝ (countableBoundedSubring X) _
        (relativeMcTopology X) _ hline_cont W hW_open
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hzero_open 0 (Set.mem_singleton 0)
    have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    linarith [Set.mem_singleton_iff.mp (hδ_sub hmem)]

end Theorem53

/-! ### 5. Concrete witnesses on `Fin 2` and $\mathbb{N}$ -/

section ConcreteWitnesses

/-- The finite discrete space `Fin 2` is pseudocompact. -/
private lemma isPseudocompact_fin_two : TopologicalSpace.IsPseudocompact (Fin 2) :=
  TopologicalSpace.IsPseudocompact.of_compactSpace

/-- On `Fin 2`, $C_c(\mathrm{Fin}\,2) = C_c^*(\mathrm{Fin}\,2)$. -/
theorem countableRangeSubring_fin_two_eq_countableBoundedSubring :
    countableRangeSubring (Fin 2) = countableBoundedSubring (Fin 2) :=
  isPseudocompact_iff_countableRangeSubring_eq_countableBoundedSubring.mp isPseudocompact_fin_two

/-- On `Fin 2`, $(C_c(\mathrm{Fin}\,2), U_c)$ is a topological ring. -/
theorem isTopologicalRing_ucTopology_fin_two :
    @IsTopologicalRing (countableRangeSubring (Fin 2)) (ucTopology (Fin 2)) _ :=
  (isPseudocompact_ucTopology_tfae (X := Fin 2)).out 1 2 |>.mp isPseudocompact_fin_two

/-- On `Fin 2`, $(C_c(\mathrm{Fin}\,2), U_c)$ is an $\mathbb{R}$-topological vector space. -/
theorem continuousSMul_ucTopology_fin_two :
    @ContinuousSMul ℝ (countableRangeSubring (Fin 2)) _ _ (ucTopology (Fin 2)) :=
  And.right ((isPseudocompact_ucTopology_tfae (X := Fin 2)).out 1 3 |>.mp isPseudocompact_fin_two)

/-- On `Fin 2`, the unit group of $C_c(\mathrm{Fin}\,2)$ is open in `ucTopology (Fin 2)`. -/
theorem isOpen_setOf_isUnit_ucTopology_fin_two :
    @IsOpen (countableRangeSubring (Fin 2)) (ucTopology (Fin 2))
      {u : countableRangeSubring (Fin 2) | IsUnit u} :=
  (isPseudocompact_ucTopology_tfae (X := Fin 2)).out 1 4 |>.mp isPseudocompact_fin_two

/-- On `Fin 2`, the relative $m_c$-topology on $C_c^*(\mathrm{Fin}\,2)$ coincides with the
uniform norm topology. -/
theorem relativeMcTopology_fin_two_eq_uniformNormTopology :
    relativeMcTopology (Fin 2) = uniformNormTopology (Fin 2) :=
  isPseudocompact_iff_relativeMcTopology_eq_uniformNormTopology.mp isPseudocompact_fin_two

/-- The discrete space $\mathbb{N}$ is not pseudocompact. -/
theorem not_isPseudocompact_nat : ¬ TopologicalSpace.IsPseudocompact ℕ := by
  rw [isPseudocompact_iff_countableRangeSubring_eq_countableBoundedSubring]
  exact countableBoundedSubring_nat_lt_countableRangeSubring_nat.ne'

/-- On $\mathbb{N}$, $(C_c(\mathbb{N}), U_c)$ is not a topological ring. -/
theorem not_isTopologicalRing_ucTopology_nat :
    ¬ @IsTopologicalRing (countableRangeSubring ℕ) (ucTopology ℕ) _ :=
  mt ((isPseudocompact_ucTopology_tfae (X := ℕ)).out 2 1).mp not_isPseudocompact_nat

/-- On $\mathbb{N}$, $(C_c(\mathbb{N}), U_c)$ is not an $\mathbb{R}$-topological vector space. -/
theorem not_continuousSMul_ucTopology_nat :
    ¬ @ContinuousSMul ℝ (countableRangeSubring ℕ) _ _ (ucTopology ℕ) := by
  intro hsmul
  have hpair : @IsTopologicalAddGroup (countableRangeSubring ℕ) (ucTopology ℕ) _ ∧
      @ContinuousSMul ℝ (countableRangeSubring ℕ) _ _ (ucTopology ℕ) :=
    ⟨isTopologicalAddGroup_ucTopology, hsmul⟩
  exact not_isPseudocompact_nat (((isPseudocompact_ucTopology_tfae (X := ℕ)).out 3 1).mp hpair)

/-- On $\mathbb{N}$, the unit group of $C_c(\mathbb{N})$ is not open in `ucTopology ℕ`. -/
theorem not_isOpen_setOf_isUnit_ucTopology_nat :
    ¬ @IsOpen (countableRangeSubring ℕ) (ucTopology ℕ)
      {u : countableRangeSubring ℕ | IsUnit u} :=
  mt ((isPseudocompact_ucTopology_tfae (X := ℕ)).out 4 1).mp not_isPseudocompact_nat

/-- On $\mathbb{N}$, the relative $m_c$-topology on $C_c^*(\mathbb{N})$ is strictly finer than
the uniform norm topology. -/
theorem relativeMcTopology_nat_ne_uniformNormTopology :
    relativeMcTopology ℕ ≠ uniformNormTopology ℕ :=
  mt isPseudocompact_iff_relativeMcTopology_eq_uniformNormTopology.mpr not_isPseudocompact_nat

end ConcreteWitnesses

end Papers.arxiv_1912_01826

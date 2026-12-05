module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Layth M. Alabdulsada,
   "On the class of weakly almost contra-T*-continuous functions",
   arXiv:1901.09204 (v1), https://arxiv.org/abs/1901.09204. Original paper
   copyright (c) 2019 Layth M. Alabdulsada, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Mathlib.Topology.ExtremallyDisconnected
public import Papers.arxiv_1901_09204.Defs

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Examples, Non-Reversibility Witnesses, and Monotonicity Sharpness

Concrete operator topological spaces, all four non-reversibility counterexamples from Section 3 of
Layth M. Alabdulsada, *On the class of weakly almost contra-$T^*$-continuous functions*
(`arXiv:1901.09204v1`), together with explicit witnesses documenting statement discrepancies on the
closure-interior operator and on non-monotone topology operators.

## Main declarations

- Identity-operator $T^*$-calculus and singleton-open topology (`Papers.arxiv_1901_09204`):
  `isTStarOpen_id`, `isTStarClosed_id`, `tStarClosure_id`, `singletonOpenTopology`,
  `isOpen_singletonOpenTopology_iff`.
- Non-reversibility counterexample 1 on $\mathbb{R}$ with $\tau = \{\mathbb{R}, \emptyset, \{0\}\}$
  (`Papers.arxiv_1901_09204`):
  `ZeroSingletonReal`, `zeroSingletonOfReal`, `zeroSingletonToReal`,
  `isTStarClosed_preimage_zeroSingletonToReal_of_isClopen`,
  `isSlightlyContraTStarContinuous_zeroSingletonToReal`,
  `not_isWeaklyAlmostContraTStarContinuous_zeroSingletonToReal`.
- Non-reversibility counterexample 2 on $\mathrm{Fin}\,3$ (`Papers.arxiv_1901_09204`):
  `ExampleTwoDom2`, `ExampleTwoCod2`, `exampleTwoId2`, `isRegularOpen_exampleTwoCod2_iff`,
  `isWeaklyAlmostContraTStarContinuous_exampleTwoId2`,
  `not_isWeaklyContraTStarContinuous_exampleTwoId2`.
- Non-reversibility counterexample 3 on $\mathrm{Fin}\,3$ (`Papers.arxiv_1901_09204`):
  `ExampleTwoSpace3`, `exampleTwoId3`, `isAlmostTStarContinuous_exampleTwoId3`,
  `not_isAlmostContraTStarContinuous_exampleTwoId3`.
- Non-reversibility counterexample 4 on $\mathrm{Fin}\,3$ (`Papers.arxiv_1901_09204`):
  `ExampleTwoDom4`, `exampleTwoId4`, `isAlmostContraTStarContinuous_exampleTwoId4`,
  `not_isAlmostTStarContinuous_exampleTwoId4`.
- Closure-interior $T^*$-closure vs. semi-interior witness on Euclidean $\mathbb{R}$
  (`Papers.arxiv_1901_09204`):
  `tStarClosure_closureInterior_singleton_zero_real`, `semiinterior_singleton_zero_real`,
  `tStarClosure_closureInterior_ne_semiinterior_real`.
- Non-monotone topology operator sharpness witnesses (`Papers.arxiv_1901_09204`):
  `nonmonoSingletonOperator`, `not_monotone_nonmonoSingletonOperator`,
  `isTStarClosed_nonmonoSingletonOperator_iff`, `tStarClosure_nonmonoSingletonOperator`,
  `isContraTStarCompact_nonmonoSingletonOperator`,
  `extremallyDisconnected_bool`, `t25Space_bool`, `nonmonoStepToBool`,
  `isWeaklyContraTStarContinuous_nonmonoStepToBool`,
  `isWeaklyAlmostContraTStarContinuous_nonmonoStepToBool`,
  `not_isAlmostTStarContinuous_nonmonoStepToBool`,
  `not_forall_isClopen_isTStarClosed_preimage_nonmonoStepToBool`,
  `not_isSlightlyContraTStarContinuous_nonmonoStepToBool`,
  `not_hasTStarRegularGraph_nonmonoStepToBool`,
  `not_hasContraTStarRegularGraph_nonmonoStepToBool`,
  `DiscreteReal`, `discreteOfReal`, `discreteToReal`, `nonmonoToDiscreteReal`,
  `surjective_nonmonoToDiscreteReal`, `isSigmaSpace_discreteReal`,
  `isWeaklyAlmostContraTStarContinuous_nonmonoToDiscreteReal`,
  `not_isRCompactSpace_discreteReal`.

## Source correspondence

- Section 2, Example 1 (`main.tex` lines 123–132): `TopologyOperator.id`,
  `TopologyOperator.interiorClosure`, `isTopologyOperator_interior_closure` (in `Defs.lean`), and
  `isTStarOpen_id`, `isTStarClosed_id`, `tStarClosure_id`.
- Section 3, Example 2, bullets 1–4 (`main.tex` lines 250–262):
  `isSlightlyContraTStarContinuous_zeroSingletonToReal`,
  `not_isWeaklyAlmostContraTStarContinuous_zeroSingletonToReal`,
  `isRegularOpen_exampleTwoCod2_iff`, `isWeaklyAlmostContraTStarContinuous_exampleTwoId2`,
  `not_isWeaklyContraTStarContinuous_exampleTwoId2`,
  `isAlmostTStarContinuous_exampleTwoId3`, `not_isAlmostContraTStarContinuous_exampleTwoId3`,
  `isAlmostContraTStarContinuous_exampleTwoId4`, `not_isAlmostTStarContinuous_exampleTwoId4`.

## Formalization notes

- Remark 1, bullet 3 (`main.tex` line 144) writes $T^*\mathrm{Cl}(S) \equiv \mathrm{sInt}(S)$ for
  $T(S) = \mathrm{Cl}(\mathrm{Int}(S))$; on Euclidean $\mathbb{R}$ with $S = \{0\}$,
  $T^*\mathrm{Cl}(\{0\}) = \{0\}$ whereas $\mathrm{sInt}(\{0\}) = \emptyset$
  (`tStarClosure_closureInterior_ne_semiinterior_real`).
- Definition 6 (`main.tex` lines 119–121) requires only $U \subseteq T(U)$ on open sets $U$,
  without monotonicity of $T$. Without `Monotone T`, intersections of $T^*$-closed sets need not be
  $T^*$-closed: on `ZeroSingletonReal` ($\mathbb{R}$ with topology
  $\tau = \{\mathbb{R}, \emptyset, \{0\}\}$), `nonmonoSingletonOperator` satisfies
  $T^*\mathrm{Cl}(S) = S$ for all $S$ and is contra-$T^*$-compact, yet `nonmonoStepToBool` and
  `nonmonoToDiscreteReal` show that the unguarded implications to almost-$T^*$-continuity, slight
  contra-$T^*$-continuity, $R$-compactness, and $T^*$-regular/contra-$T^*$-regular graphs require
  `Monotone T`.
-/

public section

open Filter Set Topology TopologicalSpace

namespace Papers.arxiv_1901_09204

/-! ### Identity topology operator and singleton-open topology -/

section IdentityOperator
variable {X : Type*} [TopologicalSpace X]

/-- Under the identity topology operator $T(S) = S$, every subset is $T^*$-open. -/
theorem isTStarOpen_id (S : Set X) : IsTStarOpen TopologyOperator.id S := by simp

/-- Under the identity topology operator $T(S) = S$, every subset is $T^*$-closed. -/
theorem isTStarClosed_id (S : Set X) : IsTStarClosed TopologyOperator.id S := by simp

/-- Under the identity topology operator $T(S) = S$, $T^*\mathrm{Cl}(S) = S$ for every $S$. -/
@[simp, grind =]
theorem tStarClosure_id (S : Set X) : tStarClosure TopologyOperator.id S = S :=
  (isTStarClosed_id S).tStarClosure_eq

end IdentityOperator

/-- Topology $\tau = \{X, \emptyset, \{x_0\}\}$ on $X$ with $\{x_0\}$ as its sole proper nonempty
open set. -/
@[expose, instance_reducible]
def singletonOpenTopology {X : Type*} (x₀ : X) : TopologicalSpace X where
  IsOpen U := U = Set.univ ∨ U = ∅ ∨ U = {x₀}
  isOpen_univ := Or.inl rfl
  isOpen_inter U V hU hV := by
    rcases hU with rfl | rfl | rfl
    · simpa using hV
    · exact Or.inr (Or.inl (empty_inter V))
    · rcases hV with rfl | rfl | rfl
      · exact Or.inr (Or.inr (inter_univ _))
      · exact Or.inr (Or.inl (inter_empty _))
      · exact Or.inr (Or.inr (inter_self _))
  isOpen_sUnion 𝒮 h𝒮 := by
    by_cases huniv : Set.univ ∈ 𝒮
    · exact Or.inl (sUnion_eq_univ_iff.mpr fun x ↦ ⟨Set.univ, huniv, mem_univ x⟩)
    · have hsub : ⋃₀ 𝒮 ⊆ ({x₀} : Set X) := sUnion_subset fun U hU ↦ by
        rcases h𝒮 U hU with rfl | rfl | rfl
        · exact False.elim (huniv hU)
        · exact empty_subset _
        · exact Subset.rfl
      rcases subset_singleton_iff_eq.mp hsub with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

/-- Open subsets in `singletonOpenTopology x₀` are `Set.univ`, `∅`, and `{x₀}`. -/
theorem isOpen_singletonOpenTopology_iff {X : Type*} {x₀ : X} {U : Set X} :
    @IsOpen X (singletonOpenTopology x₀) U ↔ U = Set.univ ∨ U = ∅ ∨ U = {x₀} :=
  Iff.rfl

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> decide

/-! ### Part A: Non-reversibility counterexamples -/

section ExampleTwoBulletOne

/-- Copy of $\mathbb{R}$ equipped with the topology $\tau = \{\mathbb{R}, \emptyset, \{0\}\}$. -/
@[expose] def ZeroSingletonReal : Type := ℝ

/-- Zero element of `ZeroSingletonReal`, corresponding to $0 \in \mathbb{R}$. -/
instance instZeroZeroSingletonReal : Zero ZeroSingletonReal := inferInstanceAs (Zero ℝ)
/-- `ZeroSingletonReal` is inhabited by $0$. -/
instance instInhabitedZeroSingletonReal : Inhabited ZeroSingletonReal := ⟨0⟩
/-- `ZeroSingletonReal` is infinite because its underlying carrier is $\mathbb{R}$. -/
instance instInfiniteZeroSingletonReal : Infinite ZeroSingletonReal := inferInstanceAs (Infinite ℝ)
/-- The topology $\tau = \{\mathbb{R}, \emptyset, \{0\}\}$ on `ZeroSingletonReal`. -/
instance instTopologicalSpaceZeroSingletonReal : TopologicalSpace ZeroSingletonReal :=
  singletonOpenTopology 0

/-- Underlying identity map from $\mathbb{R}$ to `ZeroSingletonReal`. -/
def zeroSingletonOfReal (r : ℝ) : ZeroSingletonReal := r
/-- Underlying identity map from `ZeroSingletonReal` into Euclidean $\mathbb{R}$. -/
def zeroSingletonToReal (x : ZeroSingletonReal) : ℝ := x

lemma zeroSingletonOfReal_def (r : ℝ) :
    zeroSingletonOfReal r = show ZeroSingletonReal from r := by rfl
lemma zeroSingletonToReal_def (x : ZeroSingletonReal) :
    zeroSingletonToReal x = show ℝ from x := by rfl
@[simp, grind =]
lemma zeroSingletonToReal_ofReal (r : ℝ) :
    zeroSingletonToReal (zeroSingletonOfReal r) = r := by rfl
@[simp, grind =]
lemma zeroSingletonOfReal_toReal (x : ZeroSingletonReal) :
    zeroSingletonOfReal (zeroSingletonToReal x) = x := by rfl
@[simp, grind =] lemma zeroSingletonOfReal_zero : zeroSingletonOfReal 0 = 0 := by rfl
@[simp, grind =] lemma zeroSingletonToReal_zero : zeroSingletonToReal 0 = 0 := by rfl

/-- `zeroSingletonOfReal` is injective. -/
theorem zeroSingletonOfReal_injective : Function.Injective zeroSingletonOfReal :=
  Function.LeftInverse.injective zeroSingletonToReal_ofReal

/-- `zeroSingletonToReal` is injective. -/
theorem zeroSingletonToReal_injective : Function.Injective zeroSingletonToReal :=
  Function.LeftInverse.injective zeroSingletonOfReal_toReal

/-- Open subsets of `ZeroSingletonReal` are precisely `Set.univ`, `∅`, and `{0}`. -/
@[grind =]
theorem isOpen_zeroSingletonReal_iff {U : Set ZeroSingletonReal} :
    IsOpen U ↔ U = Set.univ ∨ U = ∅ ∨ U = {0} := Iff.rfl

private lemma isOpen_singleton_zero_zeroSingletonReal :
    IsOpen ({0} : Set ZeroSingletonReal) := Or.inr (Or.inr rfl)

private lemma closure_singleton_zero_zeroSingletonReal :
    closure ({0} : Set ZeroSingletonReal) = Set.univ := by
  refine eq_univ_iff_forall.mpr fun x ↦ mem_closure_iff.mpr fun U hU hxU ↦ ?_
  rcases isOpen_zeroSingletonReal_iff.mp hU with rfl | rfl | rfl
  · exact ⟨0, mem_univ 0, mem_singleton 0⟩
  · cases hxU
  · exact ⟨0, mem_singleton 0, mem_singleton 0⟩

/-- Every clopen subset of Euclidean $\mathbb{R}$ pulls back under `zeroSingletonToReal` to a
$T^*$-closed subset of `ZeroSingletonReal` for $T = \mathrm{int} \circ \mathrm{cl}$. -/
theorem isTStarClosed_preimage_zeroSingletonToReal_of_isClopen (V : Set ℝ) (hV : IsClopen V) :
    IsTStarClosed (TopologyOperator.interiorClosure (X := ZeroSingletonReal))
      (zeroSingletonToReal ⁻¹' V) := by
  rcases isClopen_iff.mp hV with rfl | rfl <;> simp

/-- The identity map from $(\mathbb{R}, \{\mathbb{R}, \emptyset, \{0\}\}, \mathrm{int} \circ
\mathrm{cl})$ to Euclidean $\mathbb{R}$ is slightly contra-$T^*$-continuous. -/
theorem isSlightlyContraTStarContinuous_zeroSingletonToReal :
    IsSlightlyContraTStarContinuous
      (TopologyOperator.interiorClosure (X := ZeroSingletonReal)) zeroSingletonToReal :=
  isSlightlyContraTStarContinuous_of_forall_isClopen_preimage
    isTStarClosed_preimage_zeroSingletonToReal_of_isClopen

/-- The identity map from $(\mathbb{R}, \{\mathbb{R}, \emptyset, \{0\}\}, \mathrm{int} \circ
\mathrm{cl})$ to Euclidean $\mathbb{R}$ is not weakly almost contra-$T^*$-continuous, witnessed by
$S = [0, 1]$ and $V = (-2, 2)$. -/
theorem not_isWeaklyAlmostContraTStarContinuous_zeroSingletonToReal :
    ¬ IsWeaklyAlmostContraTStarContinuous
      (TopologyOperator.interiorClosure (X := ZeroSingletonReal)) zeroSingletonToReal := by
  intro hf
  have hS : IsRegularClosed (Set.Icc (0 : ℝ) 1) := isRegularClosed_Icc_zero_one
  have hV : IsRegularOpen (Set.Ioo (-2 : ℝ) 2) := isRegularOpen_Ioo (by norm_num)
  have hSV : Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo (-2 : ℝ) 2 := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsub := isWeaklyAlmostContraTStarContinuous_iff.mp hf _ _ hS hV hSV
  have h0_sub : ({0} : Set ZeroSingletonReal) ⊆
      interior (zeroSingletonToReal ⁻¹' Set.Icc (0 : ℝ) 1) := by
    refine interior_maximal ?_ isOpen_singleton_zero_zeroSingletonReal
    rintro _ rfl
    exact ⟨le_rfl, by norm_num⟩
  have hcl : tStarClosure (TopologyOperator.interiorClosure (X := ZeroSingletonReal))
      (zeroSingletonToReal ⁻¹' Set.Icc (0 : ℝ) 1) = Set.univ := by
    rw [tStarClosure_interiorClosure_eq_union_closure_interior]
    refine Subset.antisymm (subset_univ _) ?_
    calc
      (Set.univ : Set ZeroSingletonReal) = closure ({0} : Set ZeroSingletonReal) :=
        closure_singleton_zero_zeroSingletonReal.symm
      _ ⊆ closure (interior (zeroSingletonToReal ⁻¹' Set.Icc (0 : ℝ) 1)) := closure_mono h0_sub
      _ ⊆ zeroSingletonToReal ⁻¹' Set.Icc (0 : ℝ) 1 ∪
            closure (interior (zeroSingletonToReal ⁻¹' Set.Icc (0 : ℝ) 1)) := subset_union_right
  have hmem : zeroSingletonOfReal 3 ∈ zeroSingletonToReal ⁻¹' Set.Ioo (-2 : ℝ) 2 :=
    hsub (hcl.symm ▸ mem_univ (zeroSingletonOfReal 3))
  have hlt : (3 : ℝ) < 2 := hmem.2
  norm_num at hlt

end ExampleTwoBulletOne

section ExampleTwoBulletTwo

/-- Domain carrier of the second three-point counterexample: $\mathrm{Fin}\,3$ equipped with
$\tau = \{\mathrm{univ}, \emptyset, \{0\}\}$. -/
@[expose] def ExampleTwoDom2 : Type := Fin 3

/-- `ExampleTwoDom2` inherits `Fintype` from $\mathrm{Fin}\,3$. -/
instance instFintypeExampleTwoDom2 : Fintype ExampleTwoDom2 := inferInstanceAs (Fintype (Fin 3))
/-- `ExampleTwoDom2` inherits `DecidableEq` from $\mathrm{Fin}\,3$. -/
instance instDecidableEqExampleTwoDom2 : DecidableEq ExampleTwoDom2 :=
  inferInstanceAs (DecidableEq (Fin 3))
/-- Numeral literals `0`, `1`, `2` on `ExampleTwoDom2`. -/
instance instOfNatExampleTwoDom2 (n : ℕ) : OfNat ExampleTwoDom2 n :=
  inferInstanceAs (OfNat (Fin 3) n)
/-- The topology $\tau = \{\mathrm{univ}, \emptyset, \{0\}\}$ on `ExampleTwoDom2`. -/
instance instTopologicalSpaceExampleTwoDom2 : TopologicalSpace ExampleTwoDom2 :=
  singletonOpenTopology 0

/-- Codomain carrier of the second three-point counterexample: $\mathrm{Fin}\,3$ equipped with
$\delta = \{\mathrm{univ}, \emptyset, \{2\}, \{0, 2\}, \{1, 2\}\}$. -/
@[expose] def ExampleTwoCod2 : Type := Fin 3

/-- `ExampleTwoCod2` inherits `Fintype` from $\mathrm{Fin}\,3$. -/
instance instFintypeExampleTwoCod2 : Fintype ExampleTwoCod2 := inferInstanceAs (Fintype (Fin 3))
/-- `ExampleTwoCod2` inherits `DecidableEq` from $\mathrm{Fin}\,3$. -/
instance instDecidableEqExampleTwoCod2 : DecidableEq ExampleTwoCod2 :=
  inferInstanceAs (DecidableEq (Fin 3))
/-- Numeral literals `0`, `1`, `2` on `ExampleTwoCod2`. -/
instance instOfNatExampleTwoCod2 (n : ℕ) : OfNat ExampleTwoCod2 n :=
  inferInstanceAs (OfNat (Fin 3) n)

private lemma exampleTwoCod2_open_list_iff (U : Set ExampleTwoCod2) :
    (U = Set.univ ∨ U = ∅ ∨ U = {2} ∨ U = {0, 2} ∨ U = {1, 2}) ↔
      (U = ∅ ∨ (2 : ExampleTwoCod2) ∈ U) := by
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact Or.inr (mem_univ _)
    · exact Or.inl rfl
    · exact Or.inr (mem_singleton 2)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | h2)
    · exact Or.inr (Or.inl rfl)
    · by_cases h0 : (0 : ExampleTwoCod2) ∈ U <;> by_cases h1 : (1 : ExampleTwoCod2) ∈ U
      · exact Or.inl (eq_univ_iff_forall.mpr fun x ↦ by
          rcases fin3_cases x with rfl | rfl | rfl <;> assumption)
      · refine Or.inr (Or.inr (Or.inr (Or.inl (Subset.antisymm (fun x hx ↦ ?_)
            (by rintro x (rfl | rfl) <;> assumption)))))
        rcases fin3_cases x with rfl | rfl | rfl <;>
          [exact Or.inl rfl; exact False.elim (h1 hx); exact Or.inr rfl]
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Subset.antisymm (fun x hx ↦ ?_)
            (by rintro x (rfl | rfl) <;> assumption)))))
        rcases fin3_cases x with rfl | rfl | rfl <;>
          [exact False.elim (h0 hx); exact Or.inl rfl; exact Or.inr rfl]
      · refine Or.inr (Or.inr (Or.inl (Subset.antisymm (fun x hx ↦ ?_)
            (singleton_subset_iff.mpr h2))))
        rcases fin3_cases x with rfl | rfl | rfl <;>
          [exact False.elim (h0 hx); exact False.elim (h1 hx); rfl]

/-- The topology $\delta = \{\mathrm{univ}, \emptyset, \{2\}, \{0, 2\}, \{1, 2\}\}$ on
`ExampleTwoCod2`. -/
instance instTopologicalSpaceExampleTwoCod2 : TopologicalSpace ExampleTwoCod2 where
  IsOpen U := U = Set.univ ∨ U = ∅ ∨ U = {2} ∨ U = {0, 2} ∨ U = {1, 2}
  isOpen_univ := Or.inl rfl
  isOpen_inter U V hU hV := by
    rw [exampleTwoCod2_open_list_iff] at hU hV ⊢
    rcases hU with rfl | h2U
    · exact Or.inl (empty_inter V)
    · rcases hV with rfl | h2V
      · exact Or.inl (inter_empty U)
      · exact Or.inr ⟨h2U, h2V⟩
  isOpen_sUnion 𝒮 h𝒮 := by
    rw [exampleTwoCod2_open_list_iff]
    by_cases hemp : ⋃₀ 𝒮 = ∅
    · exact Or.inl hemp
    · obtain ⟨_, U, hU𝒮, hxU⟩ := nonempty_iff_ne_empty.mpr hemp
      rcases (exampleTwoCod2_open_list_iff U).mp (h𝒮 U hU𝒮) with rfl | h2U
      · cases hxU
      · exact Or.inr (mem_sUnion_of_mem h2U hU𝒮)

private lemma isOpen_exampleTwoCod2_iff {U : Set ExampleTwoCod2} :
    IsOpen U ↔ U = ∅ ∨ (2 : ExampleTwoCod2) ∈ U := exampleTwoCod2_open_list_iff U

/-- Identity map between the two topologies `ExampleTwoDom2` and `ExampleTwoCod2` on
$\mathrm{Fin}\,3$. -/
def exampleTwoId2 (x : ExampleTwoDom2) : ExampleTwoCod2 := x

lemma exampleTwoId2_def (x : ExampleTwoDom2) :
    exampleTwoId2 x = show ExampleTwoCod2 from x := by rfl
@[simp, grind =] lemma exampleTwoId2_zero : exampleTwoId2 0 = 0 := by rfl
@[simp, grind =] lemma exampleTwoId2_one : exampleTwoId2 1 = 1 := by rfl
@[simp, grind =] lemma exampleTwoId2_two : exampleTwoId2 2 = 2 := by rfl

/-- In `ExampleTwoCod2`, the only regular open subsets are `∅` and `Set.univ`. -/
@[grind =]
theorem isRegularOpen_exampleTwoCod2_iff {U : Set ExampleTwoCod2} :
    IsRegularOpen U ↔ U = ∅ ∨ U = Set.univ := by
  refine ⟨fun hU ↦ ?_, ?_⟩
  · rcases isOpen_exampleTwoCod2_iff.mp hU.isOpen with rfl | h2U
    · exact Or.inl rfl
    · refine Or.inr ?_
      have hcl : closure U = Set.univ := by
        refine eq_univ_iff_forall.mpr fun x ↦ mem_closure_iff.mpr fun G hG hxG ↦ ?_
        rcases isOpen_exampleTwoCod2_iff.mp hG with rfl | h2G
        · cases hxG
        · exact ⟨2, h2G, h2U⟩
      rw [← hU.interior_closure, hcl, interior_univ]
  · rintro (rfl | rfl)
    · exact isRegularOpen_empty
    · exact isRegularOpen_univ

/-- The identity map `exampleTwoId2` is weakly almost contra-$T^*$-continuous for
$T = \mathrm{int} \circ \mathrm{cl}$. -/
theorem isWeaklyAlmostContraTStarContinuous_exampleTwoId2 :
    IsWeaklyAlmostContraTStarContinuous TopologyOperator.interiorClosure exampleTwoId2 := by
  rw [isWeaklyAlmostContraTStarContinuous_iff]
  intro S V _ hV hSV
  rcases isRegularOpen_exampleTwoCod2_iff.mp hV with rfl | rfl
  · rw [subset_empty_iff.mp hSV, preimage_empty, tStarClosure_empty]
  · exact subset_univ _

/-- The identity map `exampleTwoId2` is not weakly contra-$T^*$-continuous for
$T = \mathrm{int} \circ \mathrm{cl}$, witnessed by $S = \{0\}$ and $V = \{0, 2\}$. -/
theorem not_isWeaklyContraTStarContinuous_exampleTwoId2 :
    ¬ IsWeaklyContraTStarContinuous TopologyOperator.interiorClosure exampleTwoId2 := by
  intro hf
  have hS_closed : IsClosed ({0} : Set ExampleTwoCod2) :=
    isOpen_compl_iff.mp (isOpen_exampleTwoCod2_iff.mpr (Or.inr (by decide)))
  have hV_open : IsOpen ({0, 2} : Set ExampleTwoCod2) :=
    isOpen_exampleTwoCod2_iff.mpr (Or.inr (Or.inr rfl))
  have hSV : ({0} : Set ExampleTwoCod2) ⊆ {0, 2} := singleton_subset_iff.mpr (Or.inl rfl)
  have hsub := isWeaklyContraTStarContinuous_iff.mp hf _ _ hS_closed hV_open hSV
  have hpre : exampleTwoId2 ⁻¹' ({0} : Set ExampleTwoCod2) = ({0} : Set ExampleTwoDom2) := rfl
  have h0_open : IsOpen ({0} : Set ExampleTwoDom2) := Or.inr (Or.inr rfl)
  have h1_cl : (1 : ExampleTwoDom2) ∈ closure ({0} : Set ExampleTwoDom2) := by
    rw [mem_closure_iff]
    intro G hG h1G
    rcases hG with rfl | rfl | rfl
    · exact ⟨0, mem_univ 0, mem_singleton 0⟩
    · cases h1G
    · exact False.elim ((by decide : (1 : ExampleTwoDom2) ≠ 0) h1G)
  have h1_mem : (1 : ExampleTwoDom2) ∈
      tStarClosure TopologyOperator.interiorClosure
        (exampleTwoId2 ⁻¹' ({0} : Set ExampleTwoCod2)) := by
    rw [hpre, tStarClosure_interiorClosure_eq_union_closure_interior, h0_open.interior_eq]
    exact Or.inr h1_cl
  have h1_in_V : exampleTwoId2 1 ∈ ({0, 2} : Set ExampleTwoCod2) := hsub h1_mem
  rw [exampleTwoId2_one] at h1_in_V
  rcases h1_in_V with h10 | h12
  · exact (by decide : (1 : ExampleTwoCod2) ≠ 0) h10
  · exact (by decide : (1 : ExampleTwoCod2) ≠ 2) h12

end ExampleTwoBulletTwo

section ExampleTwoBulletsThreeAndFour

/-- Carrier of the third three-point counterexample (and codomain of the fourth): $\mathrm{Fin}\,3$
equipped with $\tau = \{\mathrm{univ}, \emptyset, \{0\}, \{1\}, \{0, 1\}\}$. -/
@[expose] def ExampleTwoSpace3 : Type := Fin 3

/-- `ExampleTwoSpace3` inherits `Fintype` from $\mathrm{Fin}\,3$. -/
instance instFintypeExampleTwoSpace3 : Fintype ExampleTwoSpace3 := inferInstanceAs (Fintype (Fin 3))
/-- `ExampleTwoSpace3` inherits `DecidableEq` from $\mathrm{Fin}\,3$. -/
instance instDecidableEqExampleTwoSpace3 : DecidableEq ExampleTwoSpace3 :=
  inferInstanceAs (DecidableEq (Fin 3))
/-- Numeral literals `0`, `1`, `2` on `ExampleTwoSpace3`. -/
instance instOfNatExampleTwoSpace3 (n : ℕ) : OfNat ExampleTwoSpace3 n :=
  inferInstanceAs (OfNat (Fin 3) n)

private lemma exampleTwoSpace3_open_list_iff (U : Set ExampleTwoSpace3) :
    (U = Set.univ ∨ U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1}) ↔
      (U = Set.univ ∨ (2 : ExampleTwoSpace3) ∉ U) := by
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (notMem_empty 2)
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · exact Or.inr (by rintro (h | h) <;>
        [exact (by decide : (2 : ExampleTwoSpace3) ≠ 0) h;
         exact (by decide : (2 : ExampleTwoSpace3) ≠ 1) h])
  · rintro (rfl | h2)
    · exact Or.inl rfl
    · by_cases h0 : (0 : ExampleTwoSpace3) ∈ U <;> by_cases h1 : (1 : ExampleTwoSpace3) ∈ U
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Subset.antisymm (fun x hx ↦ ?_)
            (by rintro x (rfl | rfl) <;> assumption)))))
        rcases fin3_cases x with rfl | rfl | rfl <;>
          [exact Or.inl rfl; exact Or.inr rfl; exact False.elim (h2 hx)]
      · refine Or.inr (Or.inr (Or.inl (Subset.antisymm (fun x hx ↦ ?_)
            (singleton_subset_iff.mpr h0))))
        rcases fin3_cases x with rfl | rfl | rfl <;>
          [rfl; exact False.elim (h1 hx); exact False.elim (h2 hx)]
      · refine Or.inr (Or.inr (Or.inr (Or.inl (Subset.antisymm (fun x hx ↦ ?_)
            (singleton_subset_iff.mpr h1)))))
        rcases fin3_cases x with rfl | rfl | rfl <;>
          [exact False.elim (h0 hx); rfl; exact False.elim (h2 hx)]
      · refine Or.inr (Or.inl (eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_))
        rcases fin3_cases x with rfl | rfl | rfl <;>
          [exact h0 hx; exact h1 hx; exact h2 hx]

/-- The topology $\tau = \{\mathrm{univ}, \emptyset, \{0\}, \{1\}, \{0, 1\}\}$ on
`ExampleTwoSpace3`. -/
instance instTopologicalSpaceExampleTwoSpace3 : TopologicalSpace ExampleTwoSpace3 where
  IsOpen U := U = Set.univ ∨ U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1}
  isOpen_univ := Or.inl rfl
  isOpen_inter U V hU hV := by
    rw [exampleTwoSpace3_open_list_iff] at hU hV ⊢
    rcases hU with rfl | h2U
    · simpa using hV
    · exact Or.inr fun h ↦ h2U h.1
  isOpen_sUnion 𝒮 h𝒮 := by
    rw [exampleTwoSpace3_open_list_iff]
    by_cases huniv : Set.univ ∈ 𝒮
    · exact Or.inl (sUnion_eq_univ_iff.mpr fun x ↦ ⟨Set.univ, huniv, mem_univ x⟩)
    · refine Or.inr fun ⟨U, hU𝒮, h2U⟩ ↦ ?_
      rcases (exampleTwoSpace3_open_list_iff U).mp (h𝒮 U hU𝒮) with rfl | hnot
      · exact huniv hU𝒮
      · exact hnot h2U

private lemma isOpen_exampleTwoSpace3_iff {U : Set ExampleTwoSpace3} :
    IsOpen U ↔ U = Set.univ ∨ (2 : ExampleTwoSpace3) ∉ U := exampleTwoSpace3_open_list_iff U

private lemma isRegularOpen_singleton_zero_exampleTwoSpace3 :
    IsRegularOpen ({0} : Set ExampleTwoSpace3) := by
  rw [isRegularOpen_iff]
  have h0_open : IsOpen ({0} : Set ExampleTwoSpace3) :=
    isOpen_exampleTwoSpace3_iff.mpr (Or.inr (by decide))
  refine Subset.antisymm (fun x hx ↦ ?_) h0_open.subset_interior_closure
  have h02_closed : IsClosed ({0, 2} : Set ExampleTwoSpace3) :=
    isOpen_compl_iff.mp (isOpen_exampleTwoSpace3_iff.mpr (Or.inr fun h ↦ h (Or.inr rfl)))
  have hsub : interior (closure ({0} : Set ExampleTwoSpace3)) ⊆ {0, 2} :=
    interior_subset.trans (closure_minimal (singleton_subset_iff.mpr (Or.inl rfl)) h02_closed)
  have hne_univ : interior (closure ({0} : Set ExampleTwoSpace3)) ≠ Set.univ := fun huniv ↦ by
    rcases hsub (huniv ▸ mem_univ 1) with h10 | h12
    · exact (by decide : (1 : ExampleTwoSpace3) ≠ 0) h10
    · exact (by decide : (1 : ExampleTwoSpace3) ≠ 2) h12
  have h2_not : (2 : ExampleTwoSpace3) ∉ interior (closure ({0} : Set ExampleTwoSpace3)) :=
    (isOpen_exampleTwoSpace3_iff.mp isOpen_interior).resolve_left hne_univ
  rcases hsub hx with rfl | rfl
  · exact mem_singleton 0
  · exact False.elim (h2_not hx)

/-- Identity map on `ExampleTwoSpace3`. -/
def exampleTwoId3 (x : ExampleTwoSpace3) : ExampleTwoSpace3 := x

lemma exampleTwoId3_def : exampleTwoId3 = fun x : ExampleTwoSpace3 ↦ x := by rfl
@[simp, grind =] lemma exampleTwoId3_apply (x : ExampleTwoSpace3) : exampleTwoId3 x = x := by rfl

/-- The identity map on `ExampleTwoSpace3` is almost $T^*$-continuous for
$T = \mathrm{int} \circ \mathrm{cl}$. -/
theorem isAlmostTStarContinuous_exampleTwoId3 :
    IsAlmostTStarContinuous TopologyOperator.interiorClosure exampleTwoId3 :=
  isAlmostTStarContinuous_iff.mpr fun _ hV ↦ isTStarOpen_of_isOpen hV.isOpen _

/-- The identity map on `ExampleTwoSpace3` is not almost contra-$T^*$-continuous for
$T = \mathrm{int} \circ \mathrm{cl}$, witnessed by the regular open singleton $\{0\}$. -/
theorem not_isAlmostContraTStarContinuous_exampleTwoId3 :
    ¬ IsAlmostContraTStarContinuous TopologyOperator.interiorClosure exampleTwoId3 := by
  intro hf
  have hclosed :=
    isAlmostContraTStarContinuous_iff.mp hf _ isRegularOpen_singleton_zero_exampleTwoSpace3
  rw [isTStarClosed_interiorClosure_iff_isPreclosed, isPreclosed_iff_closure_interior_subset]
    at hclosed
  have h0_open : IsOpen ({0} : Set ExampleTwoSpace3) :=
    isOpen_exampleTwoSpace3_iff.mpr (Or.inr (by decide))
  have h2_cl : (2 : ExampleTwoSpace3) ∈ closure ({0} : Set ExampleTwoSpace3) := by
    rw [mem_closure_iff]
    intro G hG h2G
    rcases isOpen_exampleTwoSpace3_iff.mp hG with rfl | hnot
    · exact ⟨0, mem_univ 0, mem_singleton 0⟩
    · exact False.elim (hnot h2G)
  have hpre : exampleTwoId3 ⁻¹' ({0} : Set ExampleTwoSpace3) = {0} := rfl
  rw [hpre, h0_open.interior_eq] at hclosed
  exact (by decide : (2 : ExampleTwoSpace3) ≠ 0) (hclosed h2_cl)

/-- Domain carrier of the fourth three-point counterexample: $\mathrm{Fin}\,3$ equipped with
$\tau = \{\mathrm{univ}, \emptyset, \{2\}\}$. -/
@[expose] def ExampleTwoDom4 : Type := Fin 3

/-- `ExampleTwoDom4` inherits `Fintype` from $\mathrm{Fin}\,3$. -/
instance instFintypeExampleTwoDom4 : Fintype ExampleTwoDom4 := inferInstanceAs (Fintype (Fin 3))
/-- `ExampleTwoDom4` inherits `DecidableEq` from $\mathrm{Fin}\,3$. -/
instance instDecidableEqExampleTwoDom4 : DecidableEq ExampleTwoDom4 :=
  inferInstanceAs (DecidableEq (Fin 3))
/-- Numeral literals `0`, `1`, `2` on `ExampleTwoDom4`. -/
instance instOfNatExampleTwoDom4 (n : ℕ) : OfNat ExampleTwoDom4 n :=
  inferInstanceAs (OfNat (Fin 3) n)
/-- The topology $\tau = \{\mathrm{univ}, \emptyset, \{2\}\}$ on `ExampleTwoDom4`. -/
instance instTopologicalSpaceExampleTwoDom4 : TopologicalSpace ExampleTwoDom4 :=
  singletonOpenTopology 2

private lemma interior_eq_empty_of_two_notMem_exampleTwoDom4 {S : Set ExampleTwoDom4}
    (h2 : (2 : ExampleTwoDom4) ∉ S) : interior S = ∅ := by
  have ho : IsOpen (interior S) := isOpen_interior
  rcases ho with huniv | hemp | hsing
  · exact False.elim (h2 (interior_subset (huniv ▸ mem_univ 2)))
  · exact hemp
  · exact False.elim (h2 (interior_subset (hsing ▸ mem_singleton 2)))

/-- Identity map from `ExampleTwoDom4` into `ExampleTwoSpace3`. -/
def exampleTwoId4 (x : ExampleTwoDom4) : ExampleTwoSpace3 := x

lemma exampleTwoId4_def (x : ExampleTwoDom4) :
    exampleTwoId4 x = show ExampleTwoSpace3 from x := by rfl
@[simp, grind =] lemma exampleTwoId4_zero : exampleTwoId4 0 = 0 := by rfl
@[simp, grind =] lemma exampleTwoId4_one : exampleTwoId4 1 = 1 := by rfl
@[simp, grind =] lemma exampleTwoId4_two : exampleTwoId4 2 = 2 := by rfl

/-- The identity map `exampleTwoId4` is almost contra-$T^*$-continuous for
$T = \mathrm{int} \circ \mathrm{cl}$. -/
theorem isAlmostContraTStarContinuous_exampleTwoId4 :
    IsAlmostContraTStarContinuous TopologyOperator.interiorClosure exampleTwoId4 := by
  rw [isAlmostContraTStarContinuous_iff]
  intro V hV
  rcases isOpen_exampleTwoSpace3_iff.mp hV.isOpen with rfl | h2V
  · exact isTStarClosed_univ _
  · rw [isTStarClosed_interiorClosure_iff_isPreclosed, isPreclosed_iff_closure_interior_subset]
    have h2_not : (2 : ExampleTwoDom4) ∉ exampleTwoId4 ⁻¹' V := h2V
    rw [interior_eq_empty_of_two_notMem_exampleTwoDom4 h2_not, closure_empty]
    exact empty_subset _

/-- The identity map `exampleTwoId4` is not almost $T^*$-continuous for
$T = \mathrm{int} \circ \mathrm{cl}$, witnessed by the regular open singleton $\{0\}$. -/
theorem not_isAlmostTStarContinuous_exampleTwoId4 :
    ¬ IsAlmostTStarContinuous TopologyOperator.interiorClosure exampleTwoId4 := by
  intro hf
  have hopen :=
    isAlmostTStarContinuous_iff.mp hf _ isRegularOpen_singleton_zero_exampleTwoSpace3
  rw [isTStarOpen_iff, TopologyOperator.interiorClosure_apply] at hopen
  have hcl_sub :
      closure (exampleTwoId4 ⁻¹' ({0} : Set ExampleTwoSpace3)) ⊆ ({2}ᶜ : Set ExampleTwoDom4) := by
    have h2_open : IsOpen ({2} : Set ExampleTwoDom4) := Or.inr (Or.inr rfl)
    refine closure_minimal ?_ (isClosed_compl_iff.mpr h2_open)
    intro x hx h2
    have hx0 : exampleTwoId4 x = 0 := hx
    rw [mem_singleton_iff.mp h2, exampleTwoId4_two] at hx0
    exact (by decide : (2 : ExampleTwoSpace3) ≠ 0) hx0
  have hint_empty :
      interior (closure (exampleTwoId4 ⁻¹' ({0} : Set ExampleTwoSpace3))) = ∅ := by
    refine subset_empty_iff.mp ?_
    calc
      interior (closure (exampleTwoId4 ⁻¹' ({0} : Set ExampleTwoSpace3))) ⊆
          interior ({2}ᶜ : Set ExampleTwoDom4) := interior_mono hcl_sub
      _ = ∅ := interior_eq_empty_of_two_notMem_exampleTwoDom4 fun h ↦ h (mem_singleton 2)
  have h0_mem : (0 : ExampleTwoDom4) ∈
      interior (closure (exampleTwoId4 ⁻¹' ({0} : Set ExampleTwoSpace3))) :=
    hopen (by simp [exampleTwoId4_zero])
  rw [hint_empty] at h0_mem
  exact h0_mem

end ExampleTwoBulletsThreeAndFour

/-! ### Part B: Witnesses for statement discrepancies and `Monotone T` sharpness -/

section ClosureInteriorWitness

private lemma interior_singleton_zero_real : interior ({0} : Set ℝ) = ∅ := by
  rw [← Set.Icc_self (0 : ℝ), interior_Icc, Set.Ioo_self]

/-- On Euclidean $\mathbb{R}$ with $T = \mathrm{cl} \circ \mathrm{int}$,
$T^*\mathrm{Cl}(\{0\}) = \{0\}$. -/
theorem tStarClosure_closureInterior_singleton_zero_real :
    tStarClosure (TopologyOperator.closureInterior (X := ℝ)) ({0} : Set ℝ) = {0} := by
  rw [tStarClosure_closureInterior_eq_semiclosure, semiclosure_eq_union_interior_closure,
    isClosed_singleton.closure_eq, interior_singleton_zero_real, union_empty]

/-- On Euclidean $\mathbb{R}$, $\mathrm{sInt}(\{0\}) = \emptyset$. -/
theorem semiinterior_singleton_zero_real : semiinterior ({0} : Set ℝ) = ∅ := by
  rw [semiinterior_eq_inter_closure_interior, interior_singleton_zero_real, closure_empty,
    inter_empty]

/-- On Euclidean $\mathbb{R}$ with $T = \mathrm{cl} \circ \mathrm{int}$,
$T^*\mathrm{Cl}(\{0\}) \neq \mathrm{sInt}(\{0\})$. -/
theorem tStarClosure_closureInterior_ne_semiinterior_real :
    tStarClosure (TopologyOperator.closureInterior (X := ℝ)) ({0} : Set ℝ) ≠
      semiinterior ({0} : Set ℝ) := by
  rw [tStarClosure_closureInterior_singleton_zero_real, semiinterior_singleton_zero_real]
  exact singleton_ne_empty (0 : ℝ)

end ClosureInteriorWitness

section NonMonotoneOperatorWitnesses

/-- Non-monotone topology operator on `ZeroSingletonReal` fixing `Set.univ` and singletons while
sending every other subset to `∅`. -/
noncomputable def nonmonoSingletonOperator : TopologyOperator ZeroSingletonReal where
  toFun S :=
    @ite _ (S = Set.univ ∨ ∃ x : ZeroSingletonReal, S = {x}) (Classical.propDecidable _) S ∅
  subset_apply_of_isOpen' U hU := by
    rcases isOpen_zeroSingletonReal_iff.mp hU with rfl | rfl | rfl
    · split_ifs with h
      · exact Subset.rfl
      · exact False.elim (h (Or.inl rfl))
    · exact empty_subset _
    · split_ifs with h
      · exact Subset.rfl
      · exact False.elim (h (Or.inr ⟨0, rfl⟩))

lemma nonmonoSingletonOperator_def (S : Set ZeroSingletonReal) :
    nonmonoSingletonOperator S =
      @ite _ (S = Set.univ ∨ ∃ x : ZeroSingletonReal, S = {x}) (Classical.propDecidable _) S ∅ := by
  rfl

@[simp, grind =]
lemma nonmonoSingletonOperator_univ : nonmonoSingletonOperator Set.univ = Set.univ := by
  rw [nonmonoSingletonOperator_def]; split_ifs with h
  · rfl
  · exact False.elim (h (Or.inl rfl))

@[simp, grind =]
lemma nonmonoSingletonOperator_singleton (x : ZeroSingletonReal) :
    nonmonoSingletonOperator {x} = {x} := by
  rw [nonmonoSingletonOperator_def]; split_ifs with h
  · rfl
  · exact False.elim (h (Or.inr ⟨x, rfl⟩))

@[simp, grind =]
lemma nonmonoSingletonOperator_empty : nonmonoSingletonOperator ∅ = ∅ := by
  rw [nonmonoSingletonOperator_def]; split_ifs <;> rfl

lemma nonmonoSingletonOperator_eq_empty_of_ne {S : Set ZeroSingletonReal}
    (hu : S ≠ Set.univ) (hs : ∀ x : ZeroSingletonReal, S ≠ {x}) :
    nonmonoSingletonOperator S = ∅ := by
  rw [nonmonoSingletonOperator_def]; split_ifs with h
  · exact False.elim (h.elim hu fun ⟨x, hx⟩ ↦ hs x hx)
  · rfl

/-- `nonmonoSingletonOperator` is not monotone with respect to subset inclusion. -/
theorem not_monotone_nonmonoSingletonOperator : ¬ Monotone nonmonoSingletonOperator := by
  intro hmono
  let S : Set ZeroSingletonReal := {0, zeroSingletonOfReal 1}
  have himg := hmono (singleton_subset_iff.mpr (Or.inl rfl) : ({0} : Set ZeroSingletonReal) ⊆ S)
  have hS_ne_univ : S ≠ Set.univ := fun hu ↦ by
    rcases (hu ▸ mem_univ _ : zeroSingletonOfReal 2 ∈ S) with h20 | h21 <;>
      [have h := congrArg zeroSingletonToReal h20; have h := congrArg zeroSingletonToReal h21] <;>
      norm_num at h
  have hS_ne_sing : ∀ x : ZeroSingletonReal, S ≠ {x} := fun x hx ↦ by
    have h0x : (0 : ZeroSingletonReal) = x := mem_singleton_iff.mp (hx ▸ Or.inl rfl)
    have h1x : zeroSingletonOfReal 1 = x := mem_singleton_iff.mp (hx ▸ Or.inr rfl)
    have h01 := congrArg zeroSingletonToReal (h0x.trans h1x.symm)
    norm_num at h01
  rw [nonmonoSingletonOperator_singleton,
    nonmonoSingletonOperator_eq_empty_of_ne hS_ne_univ hS_ne_sing] at himg
  exact himg (mem_singleton 0)

/-- The $T^*$-closed subsets for `nonmonoSingletonOperator` are precisely `Set.univ`, `∅`, and
co-singletons `{x}ᶜ`. -/
theorem isTStarClosed_nonmonoSingletonOperator_iff {U : Set ZeroSingletonReal} :
    IsTStarClosed nonmonoSingletonOperator U ↔
      U = Set.univ ∨ U = ∅ ∨ ∃ x : ZeroSingletonReal, U = {x}ᶜ := by
  rw [isTStarClosed_iff]
  refine ⟨fun hU ↦ ?_, ?_⟩
  · by_cases hemp : Uᶜ = ∅
    · exact Or.inl (compl_empty_iff.mp hemp)
    · by_cases huniv : Uᶜ = Set.univ
      · exact Or.inr (Or.inl (compl_univ_iff.mp huniv))
      · by_cases hsing : ∃ x : ZeroSingletonReal, Uᶜ = {x}
        · rcases hsing with ⟨x, hx⟩
          exact Or.inr (Or.inr ⟨x, compl_inj_iff.mp (hx.trans (compl_compl {x}).symm)⟩)
        · push Not at hsing
          rw [nonmonoSingletonOperator_eq_empty_of_ne huniv hsing, subset_empty_iff] at hU
          exact False.elim (hemp hU)
  · rintro (rfl | rfl | ⟨x, rfl⟩) <;> simp

/-- Under `nonmonoSingletonOperator`, $T^*\mathrm{Cl}(S) = S$ for every subset
$S \subseteq \text{`ZeroSingletonReal`}$. -/
theorem tStarClosure_nonmonoSingletonOperator (S : Set ZeroSingletonReal) :
    tStarClosure nonmonoSingletonOperator S = S := by
  refine Subset.antisymm (fun x hx ↦ ?_) (subset_tStarClosure nonmonoSingletonOperator S)
  by_contra hxS
  have hcl : IsTStarClosed nonmonoSingletonOperator ({x}ᶜ : Set ZeroSingletonReal) :=
    isTStarClosed_nonmonoSingletonOperator_iff.mpr (Or.inr (Or.inr ⟨x, rfl⟩))
  have hsub : S ⊆ ({x}ᶜ : Set ZeroSingletonReal) := fun y hy hxy ↦
    hxS (mem_singleton_iff.mp hxy ▸ hy)
  exact tStarClosure_subset_of_isTStarClosed hcl hsub hx (mem_singleton x)

/-- `(ZeroSingletonReal, nonmonoSingletonOperator)` is contra-$T^*$-compact. -/
theorem isContraTStarCompact_nonmonoSingletonOperator :
    IsContraTStarCompact nonmonoSingletonOperator := by
  rw [isContraTStarCompact_iff]
  intro 𝒞 h𝒞 hcov
  classical
  rcases mem_sUnion.mp (hcov ▸ mem_univ (0 : ZeroSingletonReal)) with ⟨U₀, hU₀_mem, h0U₀⟩
  rcases isTStarClosed_nonmonoSingletonOperator_iff.mp (h𝒞 U₀ hU₀_mem) with
    rfl | rfl | ⟨x₀, rfl⟩
  · exact ⟨{Set.univ}, Finset.coe_singleton _ ▸ singleton_subset_iff.mpr hU₀_mem, by simp⟩
  · cases h0U₀
  · rcases mem_sUnion.mp (hcov ▸ mem_univ x₀) with ⟨U₁, hU₁_mem, hx₀U₁⟩
    refine ⟨{({x₀}ᶜ : Set ZeroSingletonReal), U₁}, fun W hW ↦ ?_, eq_univ_iff_forall.mpr fun y ↦ ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hW
      rcases hW with rfl | rfl <;> assumption
    · simp only [Finset.mem_insert, Finset.mem_singleton, mem_iUnion, exists_prop]
      by_cases hy : y = x₀
      · exact ⟨U₁, Or.inr rfl, hy ▸ hx₀U₁⟩
      · exact ⟨{x₀}ᶜ, Or.inl rfl, hy⟩

/-- Discrete two-point space `Bool` is extremally disconnected. -/
local instance instExtremallyDisconnectedBool : ExtremallyDisconnected Bool where
  open_closure _ _ := isOpen_discrete _

/-- Explicit theorem witness that `Bool` is extremally disconnected. -/
theorem extremallyDisconnected_bool : ExtremallyDisconnected Bool := inferInstance

/-- Explicit theorem witness that `Bool` is Urysohn (`T25Space`). -/
theorem t25Space_bool : T25Space Bool := inferInstance

/-- Step map `ZeroSingletonReal → Bool` sending $x \mapsto \mathrm{decide}(0 \le x)$. -/
noncomputable def nonmonoStepToBool (x : ZeroSingletonReal) : Bool :=
  @decide (0 ≤ zeroSingletonToReal x) (Classical.propDecidable _)

lemma nonmonoStepToBool_def (x : ZeroSingletonReal) :
    nonmonoStepToBool x =
      @decide (0 ≤ zeroSingletonToReal x) (Classical.propDecidable _) := by rfl
@[simp, grind =]
lemma nonmonoStepToBool_eq_true_iff {x : ZeroSingletonReal} :
    nonmonoStepToBool x = true ↔ 0 ≤ zeroSingletonToReal x := decide_eq_true_iff
@[simp, grind =]
lemma nonmonoStepToBool_eq_false_iff {x : ZeroSingletonReal} :
    nonmonoStepToBool x = false ↔ zeroSingletonToReal x < 0 := by
  rw [nonmonoStepToBool_def, decide_eq_false_iff_not, not_le]

private lemma exists_mem_false_of_isTStarClosed_nonmonoSingletonOperator
    {U : Set ZeroSingletonReal} (hU : IsTStarClosed nonmonoSingletonOperator U)
    (hne : U.Nonempty) : ∃ z ∈ U, nonmonoStepToBool z = false := by
  rcases isTStarClosed_nonmonoSingletonOperator_iff.mp hU with rfl | rfl | ⟨x₀, rfl⟩
  · exact ⟨zeroSingletonOfReal (-1), mem_univ _,
      nonmonoStepToBool_eq_false_iff.mpr (by simp)⟩
  · rcases hne with ⟨_, hx⟩
    cases hx
  · by_cases hx : zeroSingletonOfReal (-1) = x₀
    · refine ⟨zeroSingletonOfReal (-2), fun h2 ↦ ?_,
        nonmonoStepToBool_eq_false_iff.mpr (by simp)⟩
      have heq := congrArg zeroSingletonToReal ((mem_singleton_iff.mp h2).trans hx.symm)
      norm_num at heq
    · exact ⟨zeroSingletonOfReal (-1), hx, nonmonoStepToBool_eq_false_iff.mpr (by simp)⟩

/-- `nonmonoStepToBool` is weakly contra-$T^*$-continuous under `nonmonoSingletonOperator`. -/
theorem isWeaklyContraTStarContinuous_nonmonoStepToBool :
    IsWeaklyContraTStarContinuous nonmonoSingletonOperator nonmonoStepToBool := by
  rw [isWeaklyContraTStarContinuous_iff]
  intro S V _ _ hSV
  rw [tStarClosure_nonmonoSingletonOperator]
  exact preimage_mono hSV

/-- `nonmonoStepToBool` is weakly almost contra-$T^*$-continuous under
`nonmonoSingletonOperator`. -/
theorem isWeaklyAlmostContraTStarContinuous_nonmonoStepToBool :
    IsWeaklyAlmostContraTStarContinuous nonmonoSingletonOperator nonmonoStepToBool := by
  rw [isWeaklyAlmostContraTStarContinuous_iff]
  intro S V _ _ hSV
  rw [tStarClosure_nonmonoSingletonOperator]
  exact preimage_mono hSV

/-- Despite mapping into extremally disconnected `Bool` and being weakly almost
contra-$T^*$-continuous, `nonmonoStepToBool` is not almost $T^*$-continuous without `Monotone T`. -/
theorem not_isAlmostTStarContinuous_nonmonoStepToBool :
    ¬ IsAlmostTStarContinuous nonmonoSingletonOperator nonmonoStepToBool := by
  intro hf
  have hcl : IsTStarClosed nonmonoSingletonOperator (nonmonoStepToBool ⁻¹' {true}) :=
    isAlmostTStarContinuous_iff_isRegularClosed.mp hf {true} (isRegularClosed_bool {true})
  have h0 : (0 : ZeroSingletonReal) ∈ nonmonoStepToBool ⁻¹' {true} := by simp
  obtain ⟨z, hzU, hzf⟩ :=
    exists_mem_false_of_isTStarClosed_nonmonoSingletonOperator hcl ⟨0, h0⟩
  exact Bool.false_ne_true (hzf.symm.trans hzU)

/-- Under `nonmonoSingletonOperator`, the clopen singleton `{true}` in `Bool` does not pull back to
a $T^*$-closed subset under `nonmonoStepToBool`. -/
theorem not_forall_isClopen_isTStarClosed_preimage_nonmonoStepToBool :
    ¬ ∀ V : Set Bool, IsClopen V →
      IsTStarClosed nonmonoSingletonOperator (nonmonoStepToBool ⁻¹' V) := by
  intro h
  have hcl := h {true} (isClopen_discrete {true})
  have h0 : (0 : ZeroSingletonReal) ∈ nonmonoStepToBool ⁻¹' {true} := by simp
  obtain ⟨z, hzU, hzf⟩ :=
    exists_mem_false_of_isTStarClosed_nonmonoSingletonOperator hcl ⟨0, h0⟩
  exact Bool.false_ne_true (hzf.symm.trans hzU)

/-- Despite being both weakly contra-$T^*$-continuous and weakly almost contra-$T^*$-continuous,
`nonmonoStepToBool` is not slightly contra-$T^*$-continuous without `Monotone T`. -/
theorem not_isSlightlyContraTStarContinuous_nonmonoStepToBool :
    ¬ IsSlightlyContraTStarContinuous nonmonoSingletonOperator nonmonoStepToBool := by
  intro hf
  have h0 : nonmonoStepToBool 0 ∈ ({true} : Set Bool) := by simp
  obtain ⟨U, hU, h0U, hsub⟩ :=
    isSlightlyContraTStarContinuous_iff.mp hf 0 {true} (isClopen_discrete {true}) h0
  obtain ⟨z, hzU, hzf⟩ :=
    exists_mem_false_of_isTStarClosed_nonmonoSingletonOperator hU ⟨0, h0U⟩
  exact Bool.false_ne_true (hsub ⟨z, hzU, hzf⟩)

/-- Despite mapping into Urysohn `Bool` and being weakly almost contra-$T^*$-continuous,
`nonmonoStepToBool` does not have a $T^*$-regular graph without `Monotone T`. -/
theorem not_hasTStarRegularGraph_nonmonoStepToBool :
    ¬ HasTStarRegularGraph nonmonoSingletonOperator nonmonoStepToBool := by
  intro hf
  have hnot_graph : ((0 : ZeroSingletonReal), false) ∉ Set.univ.graphOn nonmonoStepToBool := by
    simp
  obtain ⟨U, V, hU, _, h0U, hfV, hdisj⟩ :=
    hasTStarRegularGraph_iff_image.mp hf (0, false) hnot_graph
  obtain ⟨z, hzU, hzf⟩ :=
    exists_mem_false_of_isTStarClosed_nonmonoSingletonOperator hU ⟨0, h0U⟩
  have hmem : false ∈ nonmonoStepToBool '' U ∩ V := ⟨⟨z, hzU, hzf⟩, hfV⟩
  rw [hdisj] at hmem
  exact hmem

/-- Despite mapping into Urysohn `Bool` and being weakly almost contra-$T^*$-continuous,
`nonmonoStepToBool` does not have a contra-$T^*$-regular graph without `Monotone T`. -/
theorem not_hasContraTStarRegularGraph_nonmonoStepToBool :
    ¬ HasContraTStarRegularGraph nonmonoSingletonOperator nonmonoStepToBool := by
  intro hf
  have hnot_graph : ((0 : ZeroSingletonReal), false) ∉ Set.univ.graphOn nonmonoStepToBool := by
    simp
  obtain ⟨U, V, hU, _, h0U, hfV, hdisj⟩ :=
    hasContraTStarRegularGraph_iff_image.mp hf (0, false) hnot_graph
  obtain ⟨z, hzU, hzf⟩ :=
    exists_mem_false_of_isTStarClosed_nonmonoSingletonOperator hU ⟨0, h0U⟩
  have hmem : false ∈ nonmonoStepToBool '' U ∩ V := ⟨⟨z, hzU, hzf⟩, hfV⟩
  rw [hdisj] at hmem
  exact hmem

/-- Copy of $\mathbb{R}$ equipped with the discrete topology `⊥`. -/
@[expose] def DiscreteReal : Type := ℝ

/-- Discrete topology `⊥` on `DiscreteReal`. -/
instance instTopologicalSpaceDiscreteReal : TopologicalSpace DiscreteReal := ⊥
/-- `DiscreteReal` is a discrete topological space. -/
instance instDiscreteTopologyDiscreteReal : DiscreteTopology DiscreteReal := ⟨rfl⟩
/-- `DiscreteReal` is inhabited. -/
instance instInhabitedDiscreteReal : Inhabited DiscreteReal := inferInstanceAs (Inhabited ℝ)
/-- `DiscreteReal` is infinite because its underlying carrier is $\mathbb{R}$. -/
instance instInfiniteDiscreteReal : Infinite DiscreteReal := inferInstanceAs (Infinite ℝ)

/-- Underlying identity map from $\mathbb{R}$ to `DiscreteReal`. -/
def discreteOfReal (r : ℝ) : DiscreteReal := r
/-- Underlying identity map from `DiscreteReal` to $\mathbb{R}$. -/
def discreteToReal (y : DiscreteReal) : ℝ := y

lemma discreteOfReal_def (r : ℝ) : discreteOfReal r = show DiscreteReal from r := by rfl
lemma discreteToReal_def (y : DiscreteReal) : discreteToReal y = show ℝ from y := by rfl
@[simp, grind =]
lemma discreteToReal_ofReal (r : ℝ) : discreteToReal (discreteOfReal r) = r := by rfl
@[simp, grind =]
lemma discreteOfReal_toReal (y : DiscreteReal) : discreteOfReal (discreteToReal y) = y := by rfl

/-- Underlying identity map from `ZeroSingletonReal` onto `DiscreteReal`. -/
def nonmonoToDiscreteReal (x : ZeroSingletonReal) : DiscreteReal :=
  discreteOfReal (zeroSingletonToReal x)

lemma nonmonoToDiscreteReal_def (x : ZeroSingletonReal) :
    nonmonoToDiscreteReal x = discreteOfReal (zeroSingletonToReal x) := by rfl
@[simp, grind =]
lemma discreteToReal_nonmonoToDiscreteReal (x : ZeroSingletonReal) :
    discreteToReal (nonmonoToDiscreteReal x) = zeroSingletonToReal x := by rfl

/-- `nonmonoToDiscreteReal` is surjective. -/
theorem surjective_nonmonoToDiscreteReal : Function.Surjective nonmonoToDiscreteReal :=
  fun y ↦ ⟨zeroSingletonOfReal (discreteToReal y), by simp [nonmonoToDiscreteReal_def]⟩

/-- Discrete $\mathbb{R}$ (`DiscreteReal`) is a $\Sigma$-space. -/
theorem isSigmaSpace_discreteReal : IsSigmaSpace DiscreteReal := by
  rw [isSigmaSpace_iff_forall_mem_isOpen]
  intro U _ x hxU
  exact ⟨{x}, isRegularClosed_of_discreteTopology {x}, mem_singleton x,
    singleton_subset_iff.mpr hxU⟩

/-- `nonmonoToDiscreteReal` is weakly almost contra-$T^*$-continuous under
`nonmonoSingletonOperator`. -/
theorem isWeaklyAlmostContraTStarContinuous_nonmonoToDiscreteReal :
    IsWeaklyAlmostContraTStarContinuous nonmonoSingletonOperator nonmonoToDiscreteReal := by
  rw [isWeaklyAlmostContraTStarContinuous_iff]; intro S V _ _ hSV
  rw [tStarClosure_nonmonoSingletonOperator]; exact preimage_mono hSV

/-- `DiscreteReal` is not $R$-compact, witnessed by the infinite singleton regular open cover
$\{\{x\} \mid x \in \text{`DiscreteReal`}\}$. -/
theorem not_isRCompactSpace_discreteReal : ¬ IsRCompactSpace DiscreteReal := by
  intro hR
  have hreg : ∀ x : DiscreteReal, IsRegularOpen ({x} : Set DiscreteReal) :=
    fun x ↦ (isClopen_discrete {x}).isRegularOpen
  obtain ⟨s, hs⟩ := hR.elim_finite_subcover (fun x : DiscreteReal ↦ ({x} : Set DiscreteReal))
    hreg (by ext y; simp)
  exact Set.infinite_univ (s.finite_toSet.subset fun y hy ↦ by rw [← hs] at hy; simpa using hy)

end NonMonotoneOperatorWitnesses
end Papers.arxiv_1901_09204

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa El Halabi, Stefanie Jegelka, "Optimal
   approximation for unconstrained non-submodular minimization", arXiv:1905.12145 (v4),
   https://arxiv.org/abs/1905.12145. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.NonconvexEnvelope
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1905_12145.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convex Closure of Set Functions and Approximate Subgradients

This module formalizes Section 3.1 (`algorithm.tex:49-96`) and Appendix B.1
(`appendix.tex:63-91`) of El Halabi and Jegelka (`arXiv:1905.12145v4`), defining the convex
closure `h⁻` on the unit hypercube `[0, 1]^V ⊂ EuclideanSpace ℝ V` via
`Convex.convexEnvelopeOf` (`PaperLib.Analysis.Convex.NonconvexEnvelope`), together with:

* Identification `convexHull ℝ (hypercubeVertices V) = unitCube V`.
* Exactness of `convexClosure` on `{0, 1}`-indicators (`convexClosure_indicator`).
* Equivalence between discrete and continuous minimization (`convexClosure_isLeast_min`,
  `sInf_convexClosure_eq_sInf_range`, Equation (2)).
* Dual affine-minorant maximization representation (`convexClosure_isGreatest_affine`,
  `algorithm.tex:83-85`).
* Approximate subgradient lemma (`lem_modular_approx`, Lemma 1) and the resulting
  Lovász–convex-closure sandwich (`convexClosure_approx_subgradient`,
  `convexClosure_le_lovaszExtension_le`), plus the greedy vector Euclidean norm bound
  `norm_toLp_greedyVec_sub_le`.

## Source correspondence

* `algorithm.tex:53-60` (Equation (2)): `convexClosure`, `convexClosure_indicator`,
  `convexClosure_isLeast_min`, `sInf_convexClosure_eq_sInf_range`.
* `algorithm.tex:83-85` (max-affine form): `convexClosure_isGreatest_affine`.
* `algorithm.tex:69-80, 87-95`, `appendix.tex:64-91` (Lemma 1): `lem_modular_approx`,
  `convexClosure_approx_subgradient`, `convexClosure_le_lovaszExtension_le`.
-/

public section

namespace Papers.arxiv_1905_12145

open scoped InnerProductSpace

section UnitCubeAndVertices

/-- Characteristic `{0, 1}`-vector `1_S ∈ EuclideanSpace ℝ V` of a finite set `S : Finset V`. -/
@[expose] noncomputable def setIndicator {V : Type*} (S : Finset V) : EuclideanSpace ℝ V :=
  let _ := Classical.decEq V
  WithLp.toLp 2 (fun i ↦ if i ∈ S then (1 : ℝ) else 0)

@[simp]
theorem setIndicator_apply {V : Type*} [DecidableEq V] (S : Finset V) (i : V) :
    setIndicator S i = if i ∈ S then (1 : ℝ) else 0 := by
  classical
  dsimp only [setIndicator]
  split_ifs <;> rfl

theorem setIndicator_injective {V : Type*} :
    Function.Injective (setIndicator : Finset V → EuclideanSpace ℝ V) := by
  classical
  intro S T hST
  ext i
  have h := congrFun (congrArg WithLp.ofLp hST) i
  change setIndicator S i = setIndicator T i at h
  simp only [setIndicator_apply] at h
  by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> simp_all

/-- The set of `{0, 1}`-hypercube vertices `{1_S : S : Finset V}` in `EuclideanSpace ℝ V`. -/
@[expose] noncomputable def hypercubeVertices (V : Type*) : Set (EuclideanSpace ℝ V) :=
  Set.range (setIndicator : Finset V → EuclideanSpace ℝ V)

theorem hypercubeVertices_def (V : Type*) :
    hypercubeVertices V = Set.range (setIndicator : Finset V → EuclideanSpace ℝ V) := rfl

@[simp]
theorem mem_hypercubeVertices_iff {V : Type*} {x : EuclideanSpace ℝ V} :
    x ∈ hypercubeVertices V ↔ ∃ S : Finset V, setIndicator S = x := Iff.rfl

theorem setIndicator_mem_hypercubeVertices {V : Type*} (S : Finset V) :
    setIndicator S ∈ hypercubeVertices V := ⟨S, rfl⟩

/-- The unit hypercube `[0, 1]^V` in `EuclideanSpace ℝ V`. -/
@[expose] def unitCube (V : Type*) : Set (EuclideanSpace ℝ V) :=
  {s | ∀ i : V, s i ∈ Set.Icc (0 : ℝ) 1}

theorem unitCube_def (V : Type*) :
    unitCube V = {s : EuclideanSpace ℝ V | ∀ i : V, s i ∈ Set.Icc (0 : ℝ) 1} := rfl

@[simp]
theorem mem_unitCube_iff {V : Type*} {s : EuclideanSpace ℝ V} :
    s ∈ unitCube V ↔ ∀ i : V, 0 ≤ s i ∧ s i ≤ 1 := Iff.rfl

theorem setIndicator_mem_unitCube {V : Type*} (S : Finset V) :
    setIndicator S ∈ unitCube V := fun i ↦ by
  classical
  rw [setIndicator_apply]
  split_ifs <;> simp

theorem convex_unitCube (V : Type*) : Convex ℝ (unitCube V) := by
  intro x hx y hy a b ha hb hab i
  have hx' := hx i
  have hy' := hy i
  simp only [Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx' hy' ⊢
  exact ⟨by nlinarith, by nlinarith⟩

theorem nonempty_unitCube (V : Type*) : (unitCube V).Nonempty :=
  ⟨setIndicator ∅, setIndicator_mem_unitCube ∅⟩

theorem isClosed_unitCube (V : Type*) : IsClosed (unitCube V) := by
  have heq : unitCube V = ⋂ i : V, {s : EuclideanSpace ℝ V | 0 ≤ s i ∧ s i ≤ 1} := by
    ext s; simp [mem_unitCube_iff]
  rw [heq]
  refine isClosed_iInter fun i ↦ ?_
  have hcont : Continuous (fun s : EuclideanSpace ℝ V ↦ s i) :=
    PiLp.continuous_apply 2 (fun _ : V ↦ ℝ) i
  exact (isClosed_Icc (a := (0 : ℝ)) (b := 1)).preimage hcont

private lemma sum_ite_le_sub_succ {m : ℕ} (f : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    (∑ j : Fin m, if i.val ≤ j.val then f j.castSucc - f j.succ else 0) + f (Fin.last m) =
      f i := by
  induction i using Fin.reverseInduction with
  | last =>
    have hzero : (∑ j : Fin m, if (Fin.last m).val ≤ j.val then f j.castSucc - f j.succ else 0) =
        0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Fin.val_last]
      simp [Nat.not_le.mpr j.isLt]
    rw [hzero, zero_add]
  | cast k ih =>
    have hsplit : ∀ j : Fin m,
        (if (k.castSucc).val ≤ j.val then f j.castSucc - f j.succ else 0) =
          (if j = k then f k.castSucc - f k.succ else 0) +
            (if (k.succ).val ≤ j.val then f j.castSucc - f j.succ else 0) := by
      intro j
      rw [Fin.val_castSucc, Fin.val_succ]
      by_cases hjk : j = k
      · subst hjk
        simp
      · have hne : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
        by_cases hle : k.val ≤ j.val
        · have hlt : k.val + 1 ≤ j.val := Nat.lt_of_le_of_ne hle hne.symm
          simp [hjk, hle, hlt]
        · have hnot : ¬ (k.val + 1 ≤ j.val) := fun h ↦ hle (Nat.le_of_succ_le h)
          simp [hjk, hle, hnot]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte]
    linarith

private lemma convex_combination_chainPrefix {V : Type*} [Fintype V] {m : ℕ}
    (σ : Fin (m + 1) ≃ V) (s : EuclideanSpace ℝ V) :
    ((1 - s (σ 0)) • setIndicator (∅ : Finset V) +
      (∑ j : Fin m, (s (σ j.castSucc) - s (σ j.succ)) •
        setIndicator (chainPrefix σ j.castSucc.succ)) +
      s (σ (Fin.last m)) • setIndicator (Finset.univ : Finset V)) = s ∧
    (1 - s (σ 0)) + (∑ j : Fin m, (s (σ j.castSucc) - s (σ j.succ))) +
      s (σ (Fin.last m)) = 1 := by
  classical
  refine ⟨?_, ?_⟩
  · apply PiLp.ext
    intro e
    obtain ⟨i, rfl⟩ := σ.surjective e
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
      setIndicator_apply, Finset.notMem_empty, ↓reduceIte, mul_zero, zero_add, Finset.mem_univ,
      mul_one, mem_chainPrefix_iff, Equiv.symm_apply_apply, Fin.val_succ, Fin.val_castSucc,
      Nat.lt_succ_iff, mul_ite]
    exact sum_ite_le_sub_succ (fun k ↦ s (σ k)) i
  · have htel : ∑ j : Fin m, (s (σ j.castSucc) - s (σ j.succ)) =
        s (σ 0) - s (σ (Fin.last m)) := by
      have h0 := sum_ite_le_sub_succ (fun k ↦ s (σ k)) 0
      have hall : ∀ j : Fin m, (0 : Fin (m + 1)).val ≤ j.val := fun _ ↦ Nat.zero_le _
      simp only [hall, ↓reduceIte] at h0
      linarith
    linarith

/-- On a finite ground set `V`, the convex hull of `{1_S : S ⊆ V}` is the unit hypercube
`[0, 1]^V`. -/
theorem convexHull_hypercubeVertices_eq_unitCube (V : Type*) [Finite V] :
    convexHull ℝ (hypercubeVertices V) = unitCube V := by
  let _ := Fintype.ofFinite V
  classical
  refine Set.Subset.antisymm (convexHull_min ?_ (convex_unitCube V)) fun s hs ↦ ?_
  · rintro x ⟨S, rfl⟩
    exact setIndicator_mem_unitCube S
  · by_cases hne : Nonempty V
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (@Fintype.card_pos V _ hne).ne'
      obtain ⟨σ', hσ'⟩ := exists_equiv_antitone s.ofLp
      let σ : Fin (m + 1) ≃ V := (finCongr hm.symm).trans σ'
      have hσ : Antitone (s.ofLp ∘ σ) := fun i j hij ↦ hσ' (Fin.le_def.mpr hij)
      obtain ⟨hcomb, hsum⟩ := convex_combination_chainPrefix σ s
      let w : Unit ⊕ Fin m ⊕ Unit → ℝ :=
        Sum.elim (fun _ ↦ 1 - s (σ 0))
          (Sum.elim (fun j ↦ s (σ j.castSucc) - s (σ j.succ)) (fun _ ↦ s (σ (Fin.last m))))
      let p : Unit ⊕ Fin m ⊕ Unit → EuclideanSpace ℝ V :=
        Sum.elim (fun _ ↦ setIndicator (∅ : Finset V))
          (Sum.elim (fun j ↦ setIndicator (chainPrefix σ j.castSucc.succ))
            (fun _ ↦ setIndicator (Finset.univ : Finset V)))
      have hw_nn : ∀ k ∈ (Finset.univ : Finset (Unit ⊕ Fin m ⊕ Unit)), 0 ≤ w k := by
        rintro (u | (j | u)) _
        · exact sub_nonneg.mpr (hs (σ 0)).2
        · exact sub_nonneg.mpr (hσ (Fin.castSucc_le_succ j))
        · exact (hs (σ (Fin.last m))).1
      have hw_sum : ∑ k : Unit ⊕ Fin m ⊕ Unit, w k = 1 := by
        simpa [w, Fintype.sum_sum_type, add_assoc] using hsum
      have hp_mem : ∀ k ∈ (Finset.univ : Finset (Unit ⊕ Fin m ⊕ Unit)),
          p k ∈ hypercubeVertices V := by
        rintro (u | (j | u)) _
        · exact setIndicator_mem_hypercubeVertices ∅
        · exact setIndicator_mem_hypercubeVertices _
        · exact setIndicator_mem_hypercubeVertices Finset.univ
      have hpt : ∑ k : Unit ⊕ Fin m ⊕ Unit, w k • p k = s := by
        simpa [w, p, Fintype.sum_sum_type, add_assoc] using hcomb
      rw [← hpt]
      exact (convex_convexHull ℝ (hypercubeVertices V)).sum_mem hw_nn hw_sum
        fun k hk ↦ subset_convexHull ℝ (hypercubeVertices V) (hp_mem k hk)
    · have hS : s = setIndicator (∅ : Finset V) := by
        apply PiLp.ext; intro i; exact False.elim (hne ⟨i⟩)
      exact hS ▸ subset_convexHull ℝ _ (setIndicator_mem_hypercubeVertices ∅)

end UnitCubeAndVertices

section ConvexClosure

private noncomputable def vertexLift {V : Type*} (H : Finset V → ℝ)
    (x : EuclideanSpace ℝ V) : ℝ :=
  let _ := Classical.propDecidable
  if h : ∃ S : Finset V, setIndicator S = x then H h.choose else 0

private lemma vertexLift_setIndicator {V : Type*} (H : Finset V → ℝ) (S : Finset V) :
    vertexLift H (setIndicator S) = H S := by
  dsimp only [vertexLift]
  split_ifs with h
  · exact congrArg H (setIndicator_injective h.choose_spec)
  · exact False.elim (h ⟨S, rfl⟩)

/-- The **convex closure** `h⁻` of a set function `H : Finset V → ℝ` on `EuclideanSpace ℝ V`,
defined as the convex envelope of `H` over the `{0, 1}`-hypercube vertices `{1_S : S ⊆ V}`. -/
@[expose] noncomputable def convexClosure {V : Type*} (H : Finset V → ℝ)
    (s : EuclideanSpace ℝ V) : ℝ :=
  let _ := Classical.propDecidable
  Convex.convexEnvelopeOf (hypercubeVertices V)
    (fun x ↦ if h : ∃ S : Finset V, setIndicator S = x then H h.choose else 0) s

private lemma convexClosure_eq_vertexLift {V : Type*} (H : Finset V → ℝ)
    (s : EuclideanSpace ℝ V) :
    convexClosure H s = Convex.convexEnvelopeOf (hypercubeVertices V) (vertexLift H) s :=
  rfl

section FiniteGround

private lemma bddBelow_vertexLift {V : Type*} [Finite V] (H : Finset V → ℝ) :
    BddBelow (vertexLift H '' hypercubeVertices V) := by
  let _ := Fintype.ofFinite V
  have hfin : (hypercubeVertices V).Finite := Set.finite_range _
  exact (hfin.image (vertexLift H)).bddBelow

/-- `convexClosure H` is convex on `[0, 1]^V`. -/
theorem convexOn_convexClosure {V : Type*} [Finite V] (H : Finset V → ℝ) :
    ConvexOn ℝ (unitCube V) (convexClosure H) := by
  have heq : convexClosure H = Convex.convexEnvelopeOf (hypercubeVertices V) (vertexLift H) :=
    funext (convexClosure_eq_vertexLift H)
  rw [heq, ← convexHull_hypercubeVertices_eq_unitCube V]
  exact Convex.convexOn_convexEnvelopeOf (bddBelow_vertexLift H)

/-- At every indicator vertex `1_S`, `convexClosure H (1_S) ≤ H S`. -/
theorem convexClosure_le_of_mem {V : Type*} [Finite V] (H : Finset V → ℝ) (S : Finset V) :
    convexClosure H (setIndicator S) ≤ H S := by
  rw [convexClosure_eq_vertexLift]
  calc Convex.convexEnvelopeOf (hypercubeVertices V) (vertexLift H) (setIndicator S)
    _ ≤ vertexLift H (setIndicator S) :=
      Convex.convexEnvelopeOf_le_of_mem (bddBelow_vertexLift H)
        (setIndicator_mem_hypercubeVertices S)
    _ = H S := vertexLift_setIndicator H S

/-- Every feasible modular-plus-constant affine minorant `∑ i ∈ A, κ i + ρ ≤ H A` lower-bounds
`convexClosure H s` on `[0, 1]^V`. -/
theorem le_convexClosure_of_affine {V : Type*} [Fintype V] (H : Finset V → ℝ) {κ : V → ℝ} {ρ : ℝ}
    (hle : ∀ A : Finset V, (∑ i ∈ A, κ i) + ρ ≤ H A)
    {s : EuclideanSpace ℝ V} (hs : s ∈ unitCube V) :
    (∑ i : V, κ i * s i) + ρ ≤ convexClosure H s := by
  classical
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ V) :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ V) (WithLp.toLp 2 κ)
  have hℓ : ∀ x : EuclideanSpace ℝ V, ℓ x = ∑ i : V, κ i * x i := fun x ↦ by
    change ⟪WithLp.toLp 2 κ, x⟫_ℝ = ∑ i : V, κ i * x i
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change x i * κ i = κ i * x i
    ring
  have hmin : Convex.IsConvexMinorantOf (hypercubeVertices V) (vertexLift H)
      (fun y ↦ ℓ y + ρ) := by
    refine Convex.isConvexMinorantOf_affine fun y hy ↦ ?_
    obtain ⟨A, rfl⟩ := hy
    rw [vertexLift_setIndicator, hℓ]
    have hsum : ∑ i : V, κ i * setIndicator A i = ∑ i ∈ A, κ i := by
      have h1 : ∀ i : V, κ i * setIndicator A i = if i ∈ A then κ i else 0 := fun i ↦ by
        rw [setIndicator_apply]; split_ifs <;> ring
      simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsum]
    exact hle A
  have hs_hull : s ∈ convexHull ℝ (hypercubeVertices V) :=
    (convexHull_hypercubeVertices_eq_unitCube V).symm ▸ hs
  calc (∑ i : V, κ i * s i) + ρ
    _ = ℓ s + ρ := by rw [hℓ]
    _ ≤ convexClosure H s := by
      rw [convexClosure_eq_vertexLift]
      exact Convex.le_convexEnvelopeOf_of_mem hmin hs_hull

/-- **Exact extension on vertices**: `convexClosure H (1_S) = H S` for every `S : Finset V`. -/
@[simp]
theorem convexClosure_indicator {V : Type*} [Finite V] (H : Finset V → ℝ) (S : Finset V) :
    convexClosure H (setIndicator S) = H S := by
  let _ := Fintype.ofFinite V
  classical
  refine le_antisymm (convexClosure_le_of_mem H S) ?_
  let M : ℝ := (Finset.univ : Finset (Finset V)).sup' ⟨∅, Finset.mem_univ _⟩
    (fun T ↦ |H S - H T|)
  have hM_nn : 0 ≤ M :=
    (abs_nonneg _).trans (Finset.le_sup' (fun T ↦ |H S - H T|) (Finset.mem_univ ∅))
  have hM_bound : ∀ A : Finset V, H S - H A ≤ M := fun A ↦
    (le_abs_self _).trans (Finset.le_sup' (fun T ↦ |H S - H T|) (Finset.mem_univ A))
  let κ : V → ℝ := fun i ↦ if i ∈ S then M else -M
  let ρ : ℝ := H S - M * (S.card : ℝ)
  have hsum_eq : ∀ A : Finset V,
      (∑ i ∈ A, κ i) + ρ = H S - M * (((S \ A).card : ℝ) + ((A \ S).card : ℝ)) := by
    intro A
    have hA_split : ∑ i ∈ A, κ i =
        (∑ i ∈ A ∩ S, M) + (∑ i ∈ A \ S, (-M)) := by
      have hdisj : Disjoint (A ∩ S) (A \ S) :=
        Finset.disjoint_left.mpr fun i hi1 hi2 ↦
          (Finset.mem_sdiff.mp hi2).2 (Finset.mem_inter.mp hi1).2
      have hunion : (A ∩ S) ∪ (A \ S) = A := by
        ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      conv_lhs => rw [← hunion, Finset.sum_union hdisj]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [κ, (Finset.mem_inter.mp hi).2]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [κ, (Finset.mem_sdiff.mp hi).2]
    have hS_card : (S.card : ℝ) = ((A ∩ S).card : ℝ) + ((S \ A).card : ℝ) := by
      have h1 : S.card = (S ∩ A).card + (S \ A).card := (Finset.card_inter_add_card_sdiff S A).symm
      rw [Finset.inter_comm] at h1
      exact_mod_cast h1
    rw [hA_split, Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
    simp only [ρ]
    rw [hS_card]
    ring
  have hle : ∀ A : Finset V, (∑ i ∈ A, κ i) + ρ ≤ H A := by
    intro A
    rw [hsum_eq A]
    by_cases hAS : A = S
    · subst hAS; simp
    · have hne : 1 ≤ (S \ A).card + (A \ S).card := by
        by_contra hlt
        have h0 : (S \ A).card = 0 ∧ (A \ S).card = 0 := by omega
        simp only [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
        exact hAS (Finset.Subset.antisymm h0.2 h0.1)
      have h1 : (1 : ℝ) ≤ ((S \ A).card : ℝ) + ((A \ S).card : ℝ) := by exact_mod_cast hne
      have hmul : M ≤ M * (((S \ A).card : ℝ) + ((A \ S).card : ℝ)) := by nlinarith
      linarith [hM_bound A]
  have hval := le_convexClosure_of_affine H hle (setIndicator_mem_unitCube S)
  have hset : ∑ i : V, κ i * setIndicator S i = ∑ i ∈ S, κ i := by
    have h1 : ∀ i : V, κ i * setIndicator S i = if i ∈ S then κ i else 0 := fun i ↦ by
      rw [setIndicator_apply]; split_ifs <;> ring
    simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hset] at hval
  have hS0 : (∑ i ∈ S, κ i) + ρ = H S := by
    rw [hsum_eq S]; simp
  linarith

/-- **Pointwise-largest convex minorant property** (`algorithm.tex:53`): `convexClosure H`
dominates every convex function `g` on `[0, 1]^V` that lower-bounds `H` on `{0, 1}`-indicator
vertices. -/
theorem convexClosure_isGreatest_convex {V : Type*} [Finite V] (H : Finset V → ℝ)
    {g : EuclideanSpace ℝ V → ℝ} (hg_conv : ConvexOn ℝ (unitCube V) g)
    (hg_le : ∀ S : Finset V, g (setIndicator S) ≤ H S)
    {s : EuclideanSpace ℝ V} (hs : s ∈ unitCube V) :
    g s ≤ convexClosure H s := by
  rw [convexClosure_eq_vertexLift]
  refine Convex.le_convexEnvelopeOf_of_mem ⟨?_, ?_⟩
    ((convexHull_hypercubeVertices_eq_unitCube V).symm ▸ hs)
  · rwa [convexHull_hypercubeVertices_eq_unitCube V]
  · rintro x ⟨S, rfl⟩
    rw [vertexLift_setIndicator]
    exact hg_le S

/-- **Dual maximization formulation of the convex closure**:
for every `s ∈ [0, 1]^V`, `convexClosure H s` is the maximum of `∑ i, κ i * s i + ρ` over all
`(κ, ρ)` satisfying `∑ i ∈ A, κ i + ρ ≤ H A` for all `A : Finset V`. -/
theorem convexClosure_isGreatest_affine {V : Type*} [Fintype V] (H : Finset V → ℝ)
    {s : EuclideanSpace ℝ V} (hs : s ∈ unitCube V) :
    IsGreatest
      {r : ℝ | ∃ (κ : V → ℝ) (ρ : ℝ),
        (∀ A : Finset V, (∑ i ∈ A, κ i) + ρ ≤ H A) ∧ (∑ i : V, κ i * s i) + ρ = r}
      (convexClosure H s) := by
  classical
  let Ts : Finset (Set (EuclideanSpace ℝ V)) :=
    Finset.univ.image (fun A : Finset V ↦ ({setIndicator A} : Set (EuclideanSpace ℝ V)))
  have hTs : ∀ T ∈ Ts, T.Nonempty ∧ Convex.IsPolytope T := by
    intro T hT
    obtain ⟨A, -, rfl⟩ := Finset.mem_image.mp hT
    refine ⟨Set.singleton_nonempty _, ⟨{setIndicator A}, by simp⟩⟩
  have hU : (⋃ T ∈ Ts, T) = hypercubeVertices V := by
    ext x
    simp only [Set.mem_iUnion, exists_prop, Ts, Finset.mem_image, Finset.mem_univ, true_and,
      mem_hypercubeVertices_iff]
    constructor
    · rintro ⟨T, ⟨A, rfl⟩, hx⟩
      exact ⟨A, (Set.mem_singleton_iff.mp hx).symm⟩
    · rintro ⟨A, rfl⟩
      exact ⟨{setIndicator A}, ⟨A, rfl⟩, Set.mem_singleton _⟩
  let M : ℝ := (Finset.univ : Finset (Finset V)).sup' ⟨∅, Finset.mem_univ _⟩ (fun A ↦ |H A|)
  have hM_nn : 0 ≤ M :=
    (abs_nonneg _).trans (Finset.le_sup' (fun A ↦ |H A|) (Finset.mem_univ ∅))
  let K : NNReal := ⟨2 * M, by positivity⟩
  have hlip : LipschitzOnWith K (vertexLift H) (⋃ T ∈ Ts, T) := by
    rw [hU]
    intro x hx y hy
    obtain ⟨A, rfl⟩ := hx
    obtain ⟨B, rfl⟩ := hy
    rw [vertexLift_setIndicator, vertexLift_setIndicator, edist_dist, edist_dist]
    by_cases hAB : A = B
    · subst hAB; simp
    · have hsep : 1 ≤ dist (setIndicator A) (setIndicator B) := by
        have hex : ∃ i : V, (i ∈ A ∧ i ∉ B) ∨ (i ∉ A ∧ i ∈ B) := by
          by_contra hno
          push Not at hno
          exact hAB (Finset.ext fun i ↦
            ⟨(hno i).1, fun hiB ↦ by_contra fun hiA ↦ (hno i).2 hiA hiB⟩)
        obtain ⟨i, hi⟩ := hex
        have hcoord : ‖setIndicator A i - setIndicator B i‖ = 1 := by
          rw [setIndicator_apply, setIndicator_apply, Real.norm_eq_abs]
          rcases hi with ⟨hiA, hiB⟩ | ⟨hiA, hiB⟩ <;> simp [hiA, hiB]
        have hle_norm : ‖setIndicator A i - setIndicator B i‖ ≤
            ‖setIndicator A - setIndicator B‖ := by
          have hsq : ‖setIndicator A i - setIndicator B i‖ ^ 2 ≤
              ‖setIndicator A - setIndicator B‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            exact Finset.single_le_sum (f := fun j ↦ ‖(setIndicator A - setIndicator B) j‖ ^ 2)
              (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
          exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
        rw [dist_eq_norm]
        linarith
      have hdist_H : dist (H A) (H B) ≤ 2 * M := by
        rw [Real.dist_eq]
        have hA := Finset.le_sup' (fun T ↦ |H T|) (Finset.mem_univ A)
        have hB := Finset.le_sup' (fun T ↦ |H T|) (Finset.mem_univ B)
        exact (abs_sub _ _).trans (by linarith)
      have hprod : dist (H A) (H B) ≤ (K : ℝ) * dist (setIndicator A) (setIndicator B) := by
        calc dist (H A) (H B) ≤ 2 * M := hdist_H
          _ = (K : ℝ) * 1 := by rw [mul_one]; rfl
          _ ≤ (K : ℝ) * dist (setIndicator A) (setIndicator B) :=
            mul_le_mul_of_nonneg_left hsep K.coe_nonneg
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal hprod
  have hs_hull : s ∈ convexHull ℝ (⋃ T ∈ Ts, T) := by
    rw [hU, convexHull_hypercubeVertices_eq_unitCube]
    exact hs
  obtain ⟨ℓ, ρ, hmin, heq⟩ :=
    Convex.exists_affine_minorant_eq_convexEnvelopeOf_of_biUnion_isPolytope hTs hlip hs_hull
  rw [hU] at hmin heq
  let κ : V → ℝ := fun i ↦ ℓ (WithLp.toLp 2 (Pi.single i 1))
  have hℓ : ∀ y : EuclideanSpace ℝ V, ℓ y = ∑ i : V, κ i * y i := fun y ↦ by
    have hy_sum : y = ∑ i : V, y i • WithLp.toLp 2 (Pi.single i (1 : ℝ)) := by
      apply PiLp.ext
      intro j
      simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨⟨κ, ρ, fun A ↦ ?_, ?_⟩, fun r ⟨κ', ρ', hle', hr'⟩ ↦ ?_⟩
  · have hA := hmin (setIndicator A) (setIndicator_mem_hypercubeVertices A)
    rw [vertexLift_setIndicator, hℓ] at hA
    have hset : ∑ i : V, κ i * setIndicator A i = ∑ i ∈ A, κ i := by
      have h1 : ∀ i : V, κ i * setIndicator A i = if i ∈ A then κ i else 0 := fun i ↦ by
        rw [setIndicator_apply]; split_ifs <;> ring
      simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
    rwa [hset] at hA
  · rw [← hℓ, heq, convexClosure_eq_vertexLift]
  · subst hr'
    exact le_convexClosure_of_affine H hle' hs

/-- **Discrete–continuous minimization equivalence**: any discrete
minimizer `S*` of `H` gives a global minimum `H S*` of `convexClosure H` on `[0, 1]^V`. -/
theorem convexClosure_isLeast_min {V : Type*} [Finite V] (H : Finset V → ℝ) {S_opt : Finset V}
    (hopt : ∀ S : Finset V, H S_opt ≤ H S) :
    IsLeast (convexClosure H '' unitCube V) (H S_opt) := by
  let _ := Fintype.ofFinite V
  refine ⟨⟨setIndicator S_opt, setIndicator_mem_unitCube S_opt, convexClosure_indicator H S_opt⟩,
    ?_⟩
  rintro r ⟨s, hs, rfl⟩
  have h0 := le_convexClosure_of_affine H (κ := 0) (ρ := H S_opt) (fun A ↦ by simp [hopt A]) hs
  simpa using h0

/-- Infimum equivalence `inf_{s ∈ [0, 1]^V} h⁻(s) = inf_{S ⊆ V} H(S)`. -/
theorem sInf_convexClosure_eq_sInf_range {V : Type*} [Finite V] (H : Finset V → ℝ) :
    sInf (convexClosure H '' unitCube V) = sInf (Set.range H) := by
  let _ := Fintype.ofFinite V
  classical
  obtain ⟨S_opt, -, hmin⟩ :=
    (Finset.univ : Finset (Finset V)).exists_min_image H ⟨∅, Finset.mem_univ _⟩
  have h1 : IsLeast (convexClosure H '' unitCube V) (H S_opt) :=
    convexClosure_isLeast_min H fun S ↦ hmin S (Finset.mem_univ S)
  have h2 : IsLeast (Set.range H) (H S_opt) :=
    ⟨⟨S_opt, rfl⟩, fun _ ⟨S, hS⟩ ↦ hS ▸ hmin S (Finset.mem_univ S)⟩
  rw [h1.csInf_eq, h2.csInf_eq]

end FiniteGround

section ModularApprox

variable {V : Type*} [Fintype V]

/-- For any normalized set function `H` (`H ∅ = 0`) and `s ∈ [0, 1]^V`, the convex closure is
upper-bounded by the Lovász extension: `h⁻(s) ≤ h_L(s)`. -/
theorem convexClosure_le_lovaszExtension_of_map_empty {H : Finset V → ℝ} (h0 : H ∅ = 0)
    {s : EuclideanSpace ℝ V} (hs : s ∈ unitCube V) :
    convexClosure H s ≤ lovaszExtension H s.ofLp := by
  classical
  obtain ⟨⟨κ', ρ', hle', heq'⟩, _⟩ := convexClosure_isGreatest_affine H hs
  rw [← heq']
  have hρ : ρ' ≤ 0 := by
    have h := hle' ∅
    simpa [h0] using h
  by_cases hne : Nonempty V
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (@Fintype.card_pos V _ hne).ne'
    obtain ⟨σ', hσ'⟩ := exists_equiv_antitone s.ofLp
    let σ : Fin (m + 1) ≃ V := (finCongr hm.symm).trans σ'
    have hσ : Antitone (s.ofLp ∘ σ) := fun i j hij ↦ hσ' (Fin.le_def.mpr hij)
    rw [lovaszExtension_eq_sum_chainPrefix h0 hσ,
      show ∑ i : V, κ' i * s i = ∑ i : V, s i * κ' i from
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
      sum_mul_eq_sum_sub_mul_chainPrefix σ s.ofLp κ']
    have hmid :
        ∑ j : Fin m, (s (σ j.castSucc) - s (σ j.succ)) * ∑ e ∈ chainPrefix σ j.castSucc.succ, κ' e ≤
          ∑ j : Fin m, (s (σ j.castSucc) - s (σ j.succ)) *
            (H (chainPrefix σ j.castSucc.succ) - ρ') := by
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
        (sub_nonneg.mpr (hσ (Fin.castSucc_le_succ j)))
      linarith [hle' (chainPrefix σ j.castSucc.succ)]
    have hlast : s (σ (Fin.last m)) * ∑ e : V, κ' e ≤
        s (σ (Fin.last m)) * (H Finset.univ - ρ') := by
      refine mul_le_mul_of_nonneg_left ?_ (hs (σ (Fin.last m))).1
      have hu := hle' Finset.univ
      linarith
    have htel : ∑ j : Fin m, (s (σ j.castSucc) - s (σ j.succ)) * ρ' +
        s (σ (Fin.last m)) * ρ' = s (σ 0) * ρ' := by
      rw [← Finset.sum_mul, ← add_mul]
      congr 1
      have h0' := sum_ite_le_sub_succ (fun k ↦ s (σ k)) 0
      have hall : ∀ j : Fin m, (0 : Fin (m + 1)).val ≤ j.val := fun _ ↦ Nat.zero_le _
      simp only [hall, ↓reduceIte] at h0'
      linarith
    have hdiff_s : 0 ≤ (s (σ 0) - 1) * ρ' :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hs (σ 0)).2) hρ
    simp only [mul_sub, Finset.sum_sub_distrib] at hmid hlast
    have hmid' :
        ∑ j : Fin m, (s (σ j.castSucc) - s (σ j.succ)) * H (chainPrefix σ j.castSucc.succ) -
          ∑ j : Fin m, (s (σ j.castSucc) - s (σ j.succ)) * ρ' ≥
        ∑ j : Fin m, (s (σ j.castSucc) - s (σ j.succ)) *
          ∑ e ∈ chainPrefix σ j.castSucc.succ, κ' e := hmid
    linarith
  · have hs0 : ∀ i : V, s i = 0 := fun i ↦ False.elim (hne ⟨i⟩)
    have hs_zero : s.ofLp = 0 := by ext i; exact hs0 i
    simp [hs_zero, lovaszExtension_zero, hρ]

/-- **Approximate subgradient and modular bound**:
given `H = F - G` with normalized `α`-weakly DR-submodular `F` and `β`-weakly DR-supermodular `G`,
and `σ : Fin (Fintype.card V) ≃ V` sorting `s ∈ [0, 1]^V` nonincreasingly, the greedy vector
`κ = greedyVec H σ` satisfies:
1. `h_L(s) = ∑ i, κ i * s i ≥ h⁻(s)`,
2. `∑ i ∈ A, κ i ≤ α⁻¹ * F A - β * G A` for all `A ⊆ V`, and
3. `∑ i, κ i * s' i ≤ α⁻¹ * f⁻(s') + β * (-g)⁻(s')` for all `s' ∈ [0, 1]^V`. -/
theorem lem_modular_approx [DecidableEq V] {H F G : Finset V → ℝ} {α β : ℝ}
    (hH : ∀ S : Finset V, H S = F S - G S) (hF0 : F ∅ = 0) (hG0 : G ∅ = 0)
    (hF : IsWeaklyDRSubmodular F α) (hG : IsWeaklyDRSupermodular G β)
    {s : EuclideanSpace ℝ V} (hs : s ∈ unitCube V)
    {σ : Fin (Fintype.card V) ≃ V} (hσ : Antitone (s.ofLp ∘ σ)) :
    let κ : V → ℝ := greedyVec H σ
    (lovaszExtension H s.ofLp = ∑ i : V, κ i * s i ∧
      convexClosure H s ≤ lovaszExtension H s.ofLp) ∧
    (∀ A : Finset V, ∑ i ∈ A, κ i ≤ α⁻¹ * F A - β * G A) ∧
    (∀ s' ∈ unitCube V, ∑ i : V, κ i * s' i ≤
      α⁻¹ * convexClosure F s' + β * convexClosure (fun S ↦ -G S) s') := by
  intro κ
  have hH0 : H ∅ = 0 := by rw [hH ∅, hF0, hG0, sub_zero]
  have hHeq : H = fun S ↦ F S - G S := funext hH
  have hκ_split : ∀ i : V, κ i = greedyVec F σ i - greedyVec G σ i := fun i ↦ by
    dsimp only [κ]
    rw [hHeq, greedyVec_sub]
  refine ⟨⟨?_, convexClosure_le_lovaszExtension_of_map_empty hH0 hs⟩, fun A ↦ ?_, fun s' hs' ↦ ?_⟩
  · rw [lovaszExtension_eq_sum_greedyVec H hσ]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · have hFbound : ∑ i ∈ A, greedyVec F σ i ≤ α⁻¹ * F A := by
      simpa only [hF0, sub_zero] using sum_greedyVec_le_inv_mul_of_isWeaklyDRSubmodular hF σ A
    have hGbound : β * G A ≤ ∑ i ∈ A, greedyVec G σ i := by
      simpa only [hG0, sub_zero] using
        mul_sub_le_sum_greedyVec_of_isWeaklyDRSupermodular hG σ A
    have hsum : ∑ i ∈ A, κ i = (∑ i ∈ A, greedyVec F σ i) - (∑ i ∈ A, greedyVec G σ i) := by
      simp_rw [hκ_split, Finset.sum_sub_distrib]
    linarith
  · have hFmin : ∀ A : Finset V, (∑ i ∈ A, α * greedyVec F σ i) + 0 ≤ F A := fun A ↦ by
      rw [add_zero, ← Finset.mul_sum]
      simpa only [hF0, sub_zero] using mul_sum_greedyVec_le_of_isWeaklyDRSubmodular hF σ A
    have hGmin : ∀ A : Finset V, (∑ i ∈ A, -(β⁻¹ * greedyVec G σ i)) + 0 ≤ -G A := fun A ↦ by
      rw [add_zero, Finset.sum_neg_distrib, ← Finset.mul_sum, neg_le_neg_iff]
      have hGb : β * G A ≤ ∑ i ∈ A, greedyVec G σ i := by
        simpa only [hG0, sub_zero] using
          mul_sub_le_sum_greedyVec_of_isWeaklyDRSupermodular hG σ A
      exact (le_inv_mul_iff₀ hG.pos).mpr hGb
    have hFs' := le_convexClosure_of_affine F hFmin hs'
    have hGs' := le_convexClosure_of_affine (fun S ↦ -G S) hGmin hs'
    rw [add_zero] at hFs' hGs'
    have hF_le : ∑ i : V, greedyVec F σ i * s' i ≤ α⁻¹ * convexClosure F s' := by
      have hmul : α * ∑ i : V, greedyVec F σ i * s' i ≤ convexClosure F s' := by
        rw [Finset.mul_sum]
        simpa only [mul_assoc] using hFs'
      exact (le_inv_mul_iff₀ hF.pos).mpr hmul
    have hG_le : -(∑ i : V, greedyVec G σ i * s' i) ≤
        β * convexClosure (fun S ↦ -G S) s' := by
      have hmul : β⁻¹ * ∑ i : V, greedyVec G σ i * s' i ≥ -convexClosure (fun S ↦ -G S) s' := by
        have hGs'' : -(β⁻¹ * ∑ i : V, greedyVec G σ i * s' i) ≤
            convexClosure (fun S ↦ -G S) s' := by
          simpa only [neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, mul_assoc] using hGs'
        linarith
      have hmul2 : ∑ i : V, greedyVec G σ i * s' i ≥
          -(β * convexClosure (fun S ↦ -G S) s') := by
        have hpos : 0 < β := hG.pos
        have := mul_le_mul_of_nonneg_left hmul hpos.le
        rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this
        linarith
      linarith
    have hκ_dot : ∑ i : V, κ i * s' i =
        (∑ i : V, greedyVec F σ i * s' i) - (∑ i : V, greedyVec G σ i * s' i) := by
      simp_rw [hκ_split, sub_mul, Finset.sum_sub_distrib]
    linarith

/-- Approximate subgradient inequality:
`α⁻¹ f⁻(s') + β (-g)⁻(s') ≥ h⁻(s) + ⟨κ, s' - s⟩` for all `s, s' ∈ [0, 1]^V`. -/
theorem convexClosure_approx_subgradient [DecidableEq V] {H F G : Finset V → ℝ} {α β : ℝ}
    (hH : ∀ S : Finset V, H S = F S - G S) (hF0 : F ∅ = 0) (hG0 : G ∅ = 0)
    (hF : IsWeaklyDRSubmodular F α) (hG : IsWeaklyDRSupermodular G β)
    {s s' : EuclideanSpace ℝ V} (hs : s ∈ unitCube V) (hs' : s' ∈ unitCube V)
    {σ : Fin (Fintype.card V) ≃ V} (hσ : Antitone (s.ofLp ∘ σ)) :
    convexClosure H s + ⟪WithLp.toLp 2 (greedyVec H σ), s' - s⟫_ℝ ≤
      α⁻¹ * convexClosure F s' + β * convexClosure (fun S ↦ -G S) s' := by
  have hma := lem_modular_approx hH hF0 hG0 hF hG hs hσ
  have hdot : ⟪WithLp.toLp 2 (greedyVec H σ), s' - s⟫_ℝ =
      (∑ i : V, greedyVec H σ i * s' i) - (∑ i : V, greedyVec H σ i * s i) := by
    rw [PiLp.inner_apply]
    have hsplit : ∀ i : V, (s' i - s i) * greedyVec H σ i =
        greedyVec H σ i * s' i - greedyVec H σ i * s i := fun i ↦ by ring
    simp_rw [show ∀ i : V, ⟪greedyVec H σ i, (s' - s) i⟫_ℝ = (s' i - s i) * greedyVec H σ i
      from fun _ ↦ rfl]
    simp_rw [hsplit, Finset.sum_sub_distrib]
  rw [hdot]
  linarith [hma.1.1, hma.1.2, hma.2.2 s' hs']

/-- Lovász–convex-closure sandwich:
`h⁻(s) ≤ h_L(s) ≤ α⁻¹ f⁻(s) + β (-g)⁻(s)` for all `s ∈ [0, 1]^V`. -/
theorem convexClosure_le_lovaszExtension_le [DecidableEq V] {H F G : Finset V → ℝ} {α β : ℝ}
    (hH : ∀ S : Finset V, H S = F S - G S) (hF0 : F ∅ = 0) (hG0 : G ∅ = 0)
    (hF : IsWeaklyDRSubmodular F α) (hG : IsWeaklyDRSupermodular G β)
    {s : EuclideanSpace ℝ V} (hs : s ∈ unitCube V) :
    convexClosure H s ≤ lovaszExtension H s.ofLp ∧
      lovaszExtension H s.ofLp ≤
        α⁻¹ * convexClosure F s + β * convexClosure (fun S ↦ -G S) s := by
  classical
  obtain ⟨σ, hσ⟩ := exists_equiv_antitone s.ofLp
  have hma := lem_modular_approx hH hF0 hG0 hF hG hs hσ
  exact ⟨hma.1.2, by linarith [hma.1.1, hma.2.2 s hs]⟩

/-- Euclidean `ℓ₂` bound on the greedy vector of `H = F - G` for monotone `F, G`:
`‖greedyVec H σ‖₂ ≤ (F univ - F ∅) + (G univ - G ∅)`. -/
theorem norm_toLp_greedyVec_sub_le [DecidableEq V] {H F G : Finset V → ℝ}
    (hH : ∀ S : Finset V, H S = F S - G S) (hFmono : Monotone F) (hGmono : Monotone G)
    {n : ℕ} (σ : Fin n ≃ V) :
    ‖WithLp.toLp 2 (greedyVec H σ)‖ ≤
      (F Finset.univ - F ∅) + (G Finset.univ - G ∅) := by
  have hHeq : H = fun S ↦ F S - G S := funext hH
  subst hHeq
  have hbound : ∑ e : V, |greedyVec (fun S ↦ F S - G S) σ e| ≤
      (F Finset.univ - F ∅) + (G Finset.univ - G ∅) := by
    calc ∑ e : V, |greedyVec (fun S ↦ F S - G S) σ e|
      _ = ∑ e : V, |greedyVec F σ e - greedyVec G σ e| := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [greedyVec_sub]
      _ ≤ ∑ e : V, (greedyVec F σ e + greedyVec G σ e) := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        have hFe := greedyVec_nonneg_of_monotone hFmono σ e
        have hGe := greedyVec_nonneg_of_monotone hGmono σ e
        exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hFe, abs_of_nonneg hGe])
      _ = (F Finset.univ - F ∅) + (G Finset.univ - G ∅) := by
        rw [Finset.sum_add_distrib, sum_greedyVec_univ, sum_greedyVec_univ]
  have hnonneg : 0 ≤ (F Finset.univ - F ∅) + (G Finset.univ - G ∅) :=
    add_nonneg (sub_nonneg.mpr (hFmono (Finset.empty_subset _)))
      (sub_nonneg.mpr (hGmono (Finset.empty_subset _)))
  have hsq : ‖WithLp.toLp 2 (greedyVec (fun S ↦ F S - G S) σ)‖ ^ 2 ≤
      ((F Finset.univ - F ∅) + (G Finset.univ - G ∅)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ e : V, ‖greedyVec (fun S ↦ F S - G S) σ e‖ ^ 2
      _ = ∑ e : V, |greedyVec (fun S ↦ F S - G S) σ e| ^ 2 := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Real.norm_eq_abs]
      _ ≤ (∑ e : V, |greedyVec (fun S ↦ F S - G S) σ e|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg (fun e _ ↦ abs_nonneg _)
      _ ≤ ((F Finset.univ - F ∅) + (G Finset.univ - G ∅)) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun e _ ↦ abs_nonneg _) hbound 2
  exact le_of_pow_le_pow_left₀ two_ne_zero hnonneg hsq

end ModularApprox

end ConvexClosure

end Papers.arxiv_1905_12145

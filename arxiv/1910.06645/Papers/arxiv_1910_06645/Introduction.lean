module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio M. Oller-Marcén, "Further
   generalizations of the parallelogram law", arXiv:1910.06645,
   https://arxiv.org/abs/1910.06645. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Further generalizations of the parallelogram law: Introduction

This module formalizes the introductory parallelogram identities and exterior-power helpers
from Section 1 of Antonio M. Oller-Marcén, *Further generalizations of the parallelogram law*
(`arXiv:1910.06645`).

## Main declarations

- `Papers.arxiv_1910_06645.subsetWedge`: Ordered exterior product of a subcollection
  `S : Finset (Fin N)` of vectors in `a : Fin N → E`.
- `Papers.arxiv_1910_06645.consSubsetWedge`: Exterior product of a vector `v : E` with the
  ordered exterior product over `S : Finset (Fin N)`.
- `Papers.arxiv_1910_06645.parallelogram_law_eq`: The classical parallelogram law in a real
  inner product space.
- `Papers.arxiv_1910_06645.parallelogram_law_ratio_form`: The quadratic-mean ratio form of the
  parallelogram law.
- `Papers.arxiv_1910_06645.parallelogram_law_three`: The three-vector parallelogram identity.
- `Papers.arxiv_1910_06645.parallelogram_law_sign_sum`: The inductive `N`-vector sign-sum
  parallelogram identity.
- `Papers.arxiv_1910_06645.fonda_identity_general`: Unconditional exterior-power identity of
  Fonda's theorem for any family `a : Fin N → E`.
- `Papers.arxiv_1910_06645.fonda_identity`: Fonda's exterior-power parallelogram identity for
  linearly independent vectors `a : Fin N → E`.
- `Papers.arxiv_1910_06645.fonda_identity_euclideanSpace`: Specialization of Fonda's identity to
  `EuclideanSpace ℝ (Fin n)`.

## Source correspondence

- The parallelogram identity and its ratio form correspond to the introductory equations for two
  vectors.
- The three-vector identity and its inductive `N`-vector sign-sum extension formalize the higher-
  dimensional generalizations in the introduction.
- Fonda's identity formalizes the codimension-one exterior-power theorem from the introduction.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1910_06645

/-! ### Exterior-power helpers for vector subsets -/

/-- Ordered `S.card`-fold exterior product `⋀_{i ∈ S} a i` in `⋀[ℝ]^S.card E`. -/
@[expose] noncomputable def subsetWedge {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : Fin N → E) (S : Finset (Fin N)) : ⋀[ℝ]^S.card E :=
  exteriorPower.ιMulti ℝ S.card (fun i ↦ a (S.orderEmbOfFin rfl i))

/-- Definitional unfolding of `subsetWedge`. -/
theorem subsetWedge_def {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : Fin N → E) (S : Finset (Fin N)) :
    subsetWedge a S =
      exteriorPower.ιMulti ℝ S.card (fun i ↦ a (S.orderEmbOfFin rfl i)) :=
  rfl

/-- Exterior product `v ∧ ⋀_{i ∈ S} a i` in `⋀[ℝ]^(S.card + 1) E`. -/
@[expose] noncomputable def consSubsetWedge {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : E) (a : Fin N → E) (S : Finset (Fin N)) : ⋀[ℝ]^(S.card + 1) E :=
  exteriorPower.ιMulti ℝ (S.card + 1) (Fin.cons v (fun i ↦ a (S.orderEmbOfFin rfl i)))

/-- Definitional unfolding of `consSubsetWedge`. -/
theorem consSubsetWedge_def {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : E) (a : Fin N → E) (S : Finset (Fin N)) :
    consSubsetWedge v a S =
      exteriorPower.ιMulti ℝ (S.card + 1)
        (Fin.cons v (fun i ↦ a (S.orderEmbOfFin rfl i))) :=
  rfl

private noncomputable def consSubsetWedgeLM {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : Fin N → E) (S : Finset (Fin N)) : E →ₗ[ℝ] ⋀[ℝ]^(S.card + 1) E :=
  (exteriorPower.ιMulti ℝ (S.card + 1)).toMultilinearMap.toLinearMap
    (Fin.cons 0 (fun i ↦ a (S.orderEmbOfFin rfl i))) 0

private lemma consSubsetWedgeLM_apply {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : Fin N → E) (S : Finset (Fin N)) (v : E) :
    consSubsetWedgeLM a S v = consSubsetWedge v a S := by
  simp [consSubsetWedgeLM, consSubsetWedge, Fin.update_cons_zero]

/-- Additivity of `consSubsetWedge` in its leading vector `v`. -/
theorem consSubsetWedge_add {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v w : E) (a : Fin N → E) (S : Finset (Fin N)) :
    consSubsetWedge (v + w) a S = consSubsetWedge v a S + consSubsetWedge w a S := by
  simp only [← consSubsetWedgeLM_apply, map_add]

/-- Compatibility of `consSubsetWedge` with subtraction in its leading vector `v`. -/
theorem consSubsetWedge_sub {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v w : E) (a : Fin N → E) (S : Finset (Fin N)) :
    consSubsetWedge (v - w) a S = consSubsetWedge v a S - consSubsetWedge w a S := by
  simp only [← consSubsetWedgeLM_apply, map_sub]

/-- Compatibility of `consSubsetWedge` with negation in its leading vector `v`. -/
theorem consSubsetWedge_neg {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : E) (a : Fin N → E) (S : Finset (Fin N)) :
    consSubsetWedge (-v) a S = -consSubsetWedge v a S := by
  simp only [← consSubsetWedgeLM_apply, map_neg]

/-- Compatibility of `consSubsetWedge` with scalar multiplication in its leading vector `v`. -/
theorem consSubsetWedge_smul {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℝ) (v : E) (a : Fin N → E) (S : Finset (Fin N)) :
    consSubsetWedge (c • v) a S = c • consSubsetWedge v a S := by
  simp only [← consSubsetWedgeLM_apply, map_smul]

/-- Compatibility of `consSubsetWedge` with finite sums in its leading vector. -/
theorem consSubsetWedge_sum {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → E) (a : Fin N → E) (S : Finset (Fin N)) :
    consSubsetWedge (∑ i ∈ s, f i) a S = ∑ i ∈ s, consSubsetWedge (f i) a S := by
  simp only [← consSubsetWedgeLM_apply, map_sum]

private lemma norm_ιMulti_cast {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n m : ℕ} (hnm : m = n) (x : Fin m → E) :
    ‖exteriorPower.ιMulti ℝ m x‖ = ‖exteriorPower.ιMulti ℝ n (x ∘ Fin.cast hnm.symm)‖ := by
  subst hnm
  rfl

private lemma norm_units_zsmul {M : Type*} [NormedAddCommGroup M] (ε : ℤˣ) (x : M) :
    ‖ε • x‖ = ‖x‖ := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · rw [Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul, norm_neg]

/-- Inserting `a v` for `v ∉ S` at the front of `consSubsetWedge` preserves the exterior-power
norm of `subsetWedge a (insert v S)`. -/
theorem norm_consSubsetWedge_mem {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (a : Fin N → E) {v : Fin N}
    {S : Finset (Fin N)} (hv : v ∉ S) :
    ‖consSubsetWedge (a v) a S‖ = ‖subsetWedge a (insert v S)‖ := by
  have hcard : (insert v S).card = S.card + 1 := Finset.card_insert_of_notMem hv
  let f₁ : Fin (S.card + 1) → Fin N := Fin.cons v (fun i ↦ S.orderEmbOfFin rfl i)
  let f₂ : Fin (S.card + 1) → Fin N := fun i ↦ (insert v S).orderEmbOfFin hcard i
  have hf₁_inj : Function.Injective f₁ := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        exfalso
        have hmem : v = S.orderEmbOfFin rfl j' := hij
        exact hv (hmem ▸ S.orderEmbOfFin_mem rfl j')
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        exfalso
        have hmem : S.orderEmbOfFin rfl i' = v := hij
        exact hv (hmem.symm ▸ S.orderEmbOfFin_mem rfl i')
      | succ j' =>
        exact congrArg Fin.succ ((S.orderEmbOfFin rfl).injective hij)
  have hf₂_inj : Function.Injective f₂ := ((insert v S).orderEmbOfFin hcard).injective
  have hf₁_range : Set.range f₁ = (↑(insert v S) : Set (Fin N)) := by
    ext x
    rw [Set.mem_range, Finset.mem_coe, Finset.mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ j => exact Or.inr (S.orderEmbOfFin_mem rfl j)
    · rintro (rfl | hx)
      · exact ⟨0, rfl⟩
      · have hx' : x ∈ Set.range (S.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact hx
        obtain ⟨j, rfl⟩ := hx'
        exact ⟨j.succ, rfl⟩
  have hf₂_range : Set.range f₂ = (↑(insert v S) : Set (Fin N)) :=
    Finset.range_orderEmbOfFin (insert v S) hcard
  let e₁ : Fin (S.card + 1) ≃ (↑(insert v S) : Set (Fin N)) :=
    (Equiv.ofInjective f₁ hf₁_inj).trans (Set.equivOfEq hf₁_range)
  let e₂ : Fin (S.card + 1) ≃ (↑(insert v S) : Set (Fin N)) :=
    (Equiv.ofInjective f₂ hf₂_inj).trans (Set.equivOfEq hf₂_range)
  let σ : Equiv.Perm (Fin (S.card + 1)) := e₁.trans e₂.symm
  have hcomp : a ∘ f₁ = (a ∘ f₂) ∘ σ := by
    ext i
    have hval : (e₂ (σ i)).1 = (e₁ i).1 :=
      congrArg Subtype.val (e₂.apply_symm_apply (e₁ i))
    have h1 : (e₁ i).1 = f₁ i := rfl
    have h2 : (e₂ (σ i)).1 = f₂ (σ i) := rfl
    change a (f₁ i) = a (f₂ (σ i))
    rw [← h1, ← h2, hval]
  have hcons :
      consSubsetWedge (a v) a S = exteriorPower.ιMulti ℝ (S.card + 1) (a ∘ f₁) := by
    rw [consSubsetWedge_def]
    congr 1
    ext i
    cases i using Fin.cases <;> rfl
  have hsub :
      ‖subsetWedge a (insert v S)‖ = ‖exteriorPower.ιMulti ℝ (S.card + 1) (a ∘ f₂)‖ := by
    rw [subsetWedge_def, norm_ιMulti_cast hcard]
    congr 2
  rw [hcons, hsub, hcomp, AlternatingMap.map_perm, norm_units_zsmul]

/-- Negating the leading vector `v` in `consSubsetWedge v a S` preserves its norm. -/
@[simp]
theorem norm_consSubsetWedge_neg {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (v : E) (a : Fin N → E)
    (S : Finset (Fin N)) :
    ‖consSubsetWedge (-v) a S‖ = ‖consSubsetWedge v a S‖ := by
  rw [consSubsetWedge_neg, norm_neg]

/-! ### Introductory parallelogram identities -/

/-- The classical parallelogram law in a real inner product space `E`. -/
theorem parallelogram_law_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) :=
  parallelogram_law_with_norm ℝ a b

/-- The quadratic-mean ratio form of the parallelogram law for `a b : E`. -/
theorem parallelogram_law_ratio_form {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) :
    (‖a + b‖ ^ 2 + ‖a - b‖ ^ 2) / 2 =
      2 * ((‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖a‖ ^ 2 + ‖b‖ ^ 2) / 4) := by
  rw [parallelogram_law_eq]
  ring

/-- The three-vector parallelogram identity in a real inner product space `E`. -/
theorem parallelogram_law_three {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) :
    ‖a + b + c‖ ^ 2 + ‖a + b - c‖ ^ 2 + ‖a - b + c‖ ^ 2 + ‖a - b - c‖ ^ 2 =
      4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  calc
    ‖a + b + c‖ ^ 2 + ‖a + b - c‖ ^ 2 + ‖a - b + c‖ ^ 2 + ‖a - b - c‖ ^ 2
        = (‖(a + b) + c‖ ^ 2 + ‖(a + b) - c‖ ^ 2) +
            (‖(a - b) + c‖ ^ 2 + ‖(a - b) - c‖ ^ 2) := by ring
    _ = 2 * (‖a + b‖ ^ 2 + ‖c‖ ^ 2) + 2 * (‖a - b‖ ^ 2 + ‖c‖ ^ 2) := by
          rw [parallelogram_law_eq (a + b) c, parallelogram_law_eq (a - b) c]
    _ = 2 * (‖a + b‖ ^ 2 + ‖a - b‖ ^ 2) + 4 * ‖c‖ ^ 2 := by ring
    _ = 2 * (2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) + 4 * ‖c‖ ^ 2 := by rw [parallelogram_law_eq a b]
    _ = 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by ring

/-- Inductive `N`-vector sign-sum generalization of the parallelogram law in a real inner product
space `E`. -/
theorem parallelogram_law_sign_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (a : Fin N → E) :
    ∑ ε : Fin N → Bool, ‖∑ i : Fin N, (if ε i then (1 : ℝ) else -1) • a i‖ ^ 2 =
      (2 : ℝ) ^ N * ∑ i : Fin N, ‖a i‖ ^ 2 := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    let e : Bool × (Fin N → Bool) ≃ (Fin (N + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun ε ↦ (ε 0, fun i ↦ ε i.succ)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ε ↦ by
          ext i
          cases i using Fin.cases <;> rfl }
    have hsplit :
        ∑ ε : Fin (N + 1) → Bool,
            ‖∑ i : Fin (N + 1), (if ε i then (1 : ℝ) else -1) • a i‖ ^ 2 =
          ∑ ε : Fin N → Bool,
            (‖a 0 + ∑ i : Fin N, (if ε i then (1 : ℝ) else -1) • a i.succ‖ ^ 2 +
              ‖-a 0 + ∑ i : Fin N, (if ε i then (1 : ℝ) else -1) • a i.succ‖ ^ 2) := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [Fintype.sum_bool]
      simp [e, Fin.sum_univ_succ]
    have hpair (ε : Fin N → Bool) :
        ‖a 0 + ∑ i : Fin N, (if ε i then (1 : ℝ) else -1) • a i.succ‖ ^ 2 +
            ‖-a 0 + ∑ i : Fin N, (if ε i then (1 : ℝ) else -1) • a i.succ‖ ^ 2 =
          2 * (‖∑ i : Fin N, (if ε i then (1 : ℝ) else -1) • a i.succ‖ ^ 2 + ‖a 0‖ ^ 2) := by
      set s := ∑ i : Fin N, (if ε i then (1 : ℝ) else -1) • a i.succ
      have h1 : a 0 + s = s + a 0 := add_comm (a 0) s
      have h2 : -a 0 + s = s - a 0 := by rw [add_comm, sub_eq_add_neg]
      rw [h1, h2, parallelogram_law_eq s (a 0)]
    rw [hsplit]
    simp_rw [hpair, ← Finset.mul_sum, Finset.sum_add_distrib, ih (fun i ↦ a i.succ),
      Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [Fin.sum_univ_succ]
    ring

/-! ### Fonda's exterior-power parallelogram identity -/

private lemma insert_sdiff_pair_left {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    insert i (Finset.univ \ {i, j}) = Finset.univ \ {j} := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
    true_and, not_or]
  by_cases hxi : x = i <;> by_cases hxj : x = j <;> simp_all

private lemma insert_sdiff_pair_right {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    insert j (Finset.univ \ {i, j}) = Finset.univ \ {i} := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
    true_and, not_or]
  by_cases hxi : x = i <;> by_cases hxj : x = j <;> simp_all

/-- Unconditional algebraic version of Fonda's exterior-power parallelogram identity for any
family `a : Fin N → E` in a finite-dimensional real inner product space `E`. -/
theorem fonda_identity_general {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (a : Fin N → E) :
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        (‖consSubsetWedge (a i + a j) a (Finset.univ \ {i, j})‖ ^ 2 +
          ‖consSubsetWedge (a i - a j) a (Finset.univ \ {i, j})‖ ^ 2) =
      ((N : ℝ) - 1) * ∑ k : Fin N, 2 * ‖subsetWedge a (Finset.univ \ {k})‖ ^ 2 := by
  let f : Fin N → ℝ := fun k ↦ 2 * ‖subsetWedge a (Finset.univ \ {k})‖ ^ 2
  have hterm (i j : Fin N) (hij : i < j) :
      ‖consSubsetWedge (a i + a j) a (Finset.univ \ {i, j})‖ ^ 2 +
          ‖consSubsetWedge (a i - a j) a (Finset.univ \ {i, j})‖ ^ 2 =
        f j + f i := by
    have hne : i ≠ j := ne_of_lt hij
    have hi_not : i ∉ Finset.univ \ ({i, j} : Finset (Fin N)) := by simp
    have hj_not : j ∉ Finset.univ \ ({i, j} : Finset (Fin N)) := by simp
    rw [consSubsetWedge_add, consSubsetWedge_sub,
      parallelogram_law_eq (consSubsetWedge (a i) a (Finset.univ \ {i, j}))
        (consSubsetWedge (a j) a (Finset.univ \ {i, j})),
      norm_consSubsetWedge_mem a hi_not, norm_consSubsetWedge_mem a hj_not,
      insert_sdiff_pair_left hne, insert_sdiff_pair_right hne]
    dsimp [f]
    ring
  have hsum_eq :
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          (‖consSubsetWedge (a i + a j) a (Finset.univ \ {i, j})‖ ^ 2 +
            ‖consSubsetWedge (a i - a j) a (Finset.univ \ {i, j})‖ ^ 2) =
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), (f j + f i) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦
      hterm i j (Finset.mem_filter.mp hj).2
  rw [hsum_eq]
  simp_rw [Finset.sum_add_distrib, Finset.sum_filter]
  have hswap :
      (∑ i : Fin N, ∑ j : Fin N, if i < j then f j else 0) =
        ∑ k : Fin N, ∑ i : Fin N, if i < k then f k else 0 :=
    Finset.sum_comm
  rw [hswap, ← Finset.sum_add_distrib]
  have hcombine (k : Fin N) :
      (∑ i : Fin N, if i < k then f k else 0) + (∑ j : Fin N, if k < j then f k else 0) =
        ((N : ℝ) - 1) * f k := by
    rw [← Finset.sum_add_distrib]
    have htrich (j : Fin N) :
        (if j < k then f k else 0) + (if k < j then f k else 0) =
          if j ≠ k then f k else 0 := by
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · simp [hlt, ne_of_lt hlt, lt_asymm hlt]
      · simp
      · simp [hgt, ne_of_gt hgt, lt_asymm hgt]
    simp_rw [htrich, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun j : Fin N ↦ j ≠ k) = Finset.univ.erase k := by
      ext j
      simp [ne_comm]
    rw [hfilt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : 1 ≤ N := Nat.one_le_of_lt k.isLt
    rw [Nat.cast_sub hpos, Nat.cast_one]
  simp_rw [hcombine]
  rw [← Finset.mul_sum]

/-- Fonda's exterior-power parallelogram identity for linearly independent vectors `a : Fin N → E`
in a finite-dimensional real inner product space `E`. -/
theorem fonda_identity {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (a : Fin N → E) (ha : LinearIndependent ℝ a) :
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        (‖consSubsetWedge (a i + a j) a (Finset.univ \ {i, j})‖ ^ 2 +
          ‖consSubsetWedge (a i - a j) a (Finset.univ \ {i, j})‖ ^ 2) =
      ((N : ℝ) - 1) * ∑ k : Fin N, 2 * ‖subsetWedge a (Finset.univ \ {k})‖ ^ 2 := by
  have ha_eq : (fun i ↦ (Module.Basis.span ha i : E)) = a :=
    funext (Module.Basis.coe_span_apply ha)
  rw [← ha_eq]
  exact fonda_identity_general (fun i ↦ (Module.Basis.span ha i : E))

/-- Specialization of Fonda's exterior-power parallelogram identity to
`EuclideanSpace ℝ (Fin n)`. -/
theorem fonda_identity_euclideanSpace {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (ha : LinearIndependent ℝ a) :
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        (‖consSubsetWedge (a i + a j) a (Finset.univ \ {i, j})‖ ^ 2 +
          ‖consSubsetWedge (a i - a j) a (Finset.univ \ {i, j})‖ ^ 2) =
      ((N : ℝ) - 1) * ∑ k : Fin N, 2 * ‖subsetWedge a (Finset.univ \ {k})‖ ^ 2 :=
  fonda_identity a ha

end Papers.arxiv_1910_06645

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
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Set.Card

/-!
# Dynamical Networks and Open Dynamical Networks

This module builds the network-level definitions and foundational structural lemmas for the
formalization of Andrej Jokić and Ivica Nakić, *On Structured Lyapunov Functions and Dissipativity
in Interconnected LTI Systems* (`arXiv:1905.05854v1`), under standard Lean axioms:

1. **Reindexing & block-diagonal equivalences**: type-equivalence transport for `QuadraticSupply`,
   `LTISystem`, `TwoPortLTI`, and `AdmitsQuadraticLyapunov`, plus dependent sigma-type partitions
   `sigmaPartitionEquiv` and `sigmaSumEquiv`.
2. **Dynamical networks (`DynamicalNetwork`)**: directed interconnection graphs, induced
   undirected graphs, well-posedness, closed-loop dynamics (`closedLoopMatrix`), additive
   quadratic Lyapunov functions (`AdmitsAdditiveLyapunovWith`, `AdmitsAdditiveLyapunov`), and node
   subsystems (`nodeLTI`).
3. **Graph separation lemmas**: non-separating cycle edges (`cycle_edge_not_separating`) and
   single-edge bridge partitions in acyclic graphs (`acyclic_bridge_partition`).
4. **Open dynamical networks (`OpenDynamicalNetwork`)**: closed-loop exogenous dynamics
   (`closedLoopLTI`), local open subsystems (`nodeOpenTwoPort`, `nodeOpenLTI`), and sufficiency of
   interconnection-neutral node dissipativity for global dissipativity and additive Lyapunov
   functions.
-/

public section

open Matrix SimpleGraph

namespace Papers.arxiv_1905_05854

/-! ### 0. Reindexing & Block-Diagonal Equivalence Infrastructure -/

section ReindexAndBlocks

/-- Partition `Σ i : Ω, X i` into `(Σ i : {i // i ∈ S}, X i.1)` and
`(Σ i : {i // i ∉ S}, X i.1)`. -/
def sigmaPartitionEquiv {Ω : Type*} (S : Set Ω) [DecidablePred (· ∈ S)] (X : Ω → Type*) :
    (Σ i : Ω, X i) ≃ (Σ i : {i // i ∈ S}, X i.1) ⊕ (Σ i : {i // i ∉ S}, X i.1) where
  toFun p := if h : p.1 ∈ S then Sum.inl ⟨⟨p.1, h⟩, p.2⟩ else Sum.inr ⟨⟨p.1, h⟩, p.2⟩
  invFun | Sum.inl ⟨i, x⟩ => ⟨i.1, x⟩ | Sum.inr ⟨i, x⟩ => ⟨i.1, x⟩
  left_inv p := by dsimp only; split_ifs <;> rfl
  right_inv q := by rcases q with ⟨⟨i, hi⟩, x⟩ | ⟨⟨i, hi⟩, x⟩ <;> simp [hi]

theorem sigmaPartitionEquiv_apply {Ω : Type*} (S : Set Ω) [DecidablePred (· ∈ S)]
    (X : Ω → Type*) (p : Σ i : Ω, X i) :
    sigmaPartitionEquiv S X p =
      if h : p.1 ∈ S then Sum.inl ⟨⟨p.1, h⟩, p.2⟩ else Sum.inr ⟨⟨p.1, h⟩, p.2⟩ := by rfl

@[simp] theorem sigmaPartitionEquiv_apply_of_mem {Ω : Type*} (S : Set Ω)
    [DecidablePred (· ∈ S)] (X : Ω → Type*) {i : Ω} (hi : i ∈ S) (x : X i) :
    sigmaPartitionEquiv S X ⟨i, x⟩ = Sum.inl ⟨⟨i, hi⟩, x⟩ := by
  simp [sigmaPartitionEquiv, hi]

@[simp] theorem sigmaPartitionEquiv_apply_of_notMem {Ω : Type*} (S : Set Ω)
    [DecidablePred (· ∈ S)] (X : Ω → Type*) {i : Ω} (hi : i ∉ S) (x : X i) :
    sigmaPartitionEquiv S X ⟨i, x⟩ = Sum.inr ⟨⟨i, hi⟩, x⟩ := by
  simp [sigmaPartitionEquiv, hi]

@[simp] theorem sigmaPartitionEquiv_symm_inl {Ω : Type*} (S : Set Ω) [DecidablePred (· ∈ S)]
    (X : Ω → Type*) (i : {i // i ∈ S}) (x : X i.1) :
    (sigmaPartitionEquiv S X).symm (Sum.inl ⟨i, x⟩) = ⟨i.1, x⟩ := by rfl

@[simp] theorem sigmaPartitionEquiv_symm_inr {Ω : Type*} (S : Set Ω) [DecidablePred (· ∈ S)]
    (X : Ω → Type*) (i : {i // i ∉ S}) (x : X i.1) :
    (sigmaPartitionEquiv S X).symm (Sum.inr ⟨i, x⟩) = ⟨i.1, x⟩ := by rfl

/-- Reassociate `Σ i : ι, A i ⊕ B i` into `(Σ i : ι, A i) ⊕ (Σ i : ι, B i)`. -/
def sigmaSumEquiv {ι : Type*} (A B : ι → Type*) :
    (Σ i, A i ⊕ B i) ≃ (Σ i, A i) ⊕ (Σ i, B i) where
  toFun | ⟨i, Sum.inl a⟩ => Sum.inl ⟨i, a⟩ | ⟨i, Sum.inr b⟩ => Sum.inr ⟨i, b⟩
  invFun | Sum.inl ⟨i, a⟩ => ⟨i, Sum.inl a⟩ | Sum.inr ⟨i, b⟩ => ⟨i, Sum.inr b⟩
  left_inv p := by rcases p with ⟨i, a | b⟩ <;> rfl
  right_inv q := by rcases q with ⟨i, a⟩ | ⟨i, b⟩ <;> rfl

@[simp] theorem sigmaSumEquiv_apply_inl {ι : Type*} (A B : ι → Type*) (i : ι) (a : A i) :
    sigmaSumEquiv A B ⟨i, Sum.inl a⟩ = Sum.inl ⟨i, a⟩ := by rfl

@[simp] theorem sigmaSumEquiv_apply_inr {ι : Type*} (A B : ι → Type*) (i : ι) (b : B i) :
    sigmaSumEquiv A B ⟨i, Sum.inr b⟩ = Sum.inr ⟨i, b⟩ := by rfl

@[simp] theorem sigmaSumEquiv_symm_inl {ι : Type*} (A B : ι → Type*) (i : ι) (a : A i) :
    (sigmaSumEquiv A B).symm (Sum.inl ⟨i, a⟩) = ⟨i, Sum.inl a⟩ := by rfl

@[simp] theorem sigmaSumEquiv_symm_inr {ι : Type*} (A B : ι → Type*) (i : ι) (b : B i) :
    (sigmaSumEquiv A B).symm (Sum.inr ⟨i, b⟩) = ⟨i, Sum.inr b⟩ := by rfl

private lemma blockDiagonal'_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m n : ι → Type*} [∀ i, Fintype (n i)] (M : ∀ i, Matrix (m i) (n i) ℝ)
    (v : (Σ i, n i) → ℝ) (i : ι) (a : m i) :
    (Matrix.blockDiagonal' M *ᵥ v) ⟨i, a⟩ = (M i *ᵥ (fun b ↦ v ⟨i, b⟩)) a := by
  simp only [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma,
    Matrix.blockDiagonal'_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · exact fun j _ hji ↦ Finset.sum_eq_zero fun b _ ↦ by
      rw [dite_eq_right_iff.mpr fun h ↦ absurd h.symm hji, zero_mul]

private lemma dotProduct_blockDiagonal'_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m n : ι → Type*} [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
    (M : ∀ i, Matrix (m i) (n i) ℝ) (u : (Σ i, m i) → ℝ) (v : (Σ i, n i) → ℝ) :
    u ⬝ᵥ (Matrix.blockDiagonal' M *ᵥ v) =
      ∑ i : ι, (fun a ↦ u ⟨i, a⟩) ⬝ᵥ (M i *ᵥ (fun b ↦ v ⟨i, b⟩)) := by
  simp only [dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma, blockDiagonal'_mulVec_apply]

private lemma isSymm_blockDiagonal' {ι : Type*} [DecidableEq ι] {m : ι → Type*}
    {P : ∀ i, Matrix (m i) (m i) ℝ} (hP : ∀ i, (P i).IsSymm) :
    (Matrix.blockDiagonal' P).IsSymm := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.transpose_apply, Matrix.blockDiagonal'_apply]
  split_ifs with h1 h2 h2
  · subst h1; exact congrFun (congrFun (hP j).eq a) b
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

theorem posDef_blockDiagonal'_iff {ι : Type*} [Finite ι] [DecidableEq ι] {m : ι → Type*}
    [∀ i, Finite (m i)] {P : ∀ i, Matrix (m i) (m i) ℝ} :
    (Matrix.blockDiagonal' P).PosDef ↔ ∀ i, (P i).PosDef := by
  have : Fintype ι := Fintype.ofFinite ι
  have : ∀ i, Fintype (m i) := fun i ↦ Fintype.ofFinite (m i)
  simp only [Matrix.posDef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  refine ⟨fun ⟨hSymm, hpos⟩ i ↦ ⟨?_, fun xi hxi ↦ ?_⟩,
    fun hP ↦ ⟨isSymm_blockDiagonal' fun i ↦ (hP i).1, fun x hx ↦ ?_⟩⟩
  · ext a b; simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm ⟨i, a⟩) ⟨i, b⟩
  · let x : (Σ k, m k) → ℝ := fun p ↦ if h : p.1 = i then xi (h ▸ p.2) else 0
    have hlt := hpos (fun hx0 ↦ hxi (by ext a; simpa [x] using congrFun hx0 ⟨i, a⟩) : x ≠ 0)
    simp only [star_trivial, dotProduct_blockDiagonal'_mulVec] at hlt
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at hlt
    · simpa [x, star_trivial] using hlt
    · intro j _ hji; simp [x, hji]
  · simp only [star_trivial, dotProduct_blockDiagonal'_mulVec]
    have hex : ∃ i, (fun a ↦ x ⟨i, a⟩) ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (by ext ⟨i, a⟩; exact congrFun (hall i) a)
    rcases hex with ⟨i₀, hi₀⟩
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀,
      by simpa [star_trivial] using (hP i₀).2 hi₀⟩
    exact if hi : (fun a ↦ x ⟨i, a⟩) = 0 then by simp [hi]
      else by simpa [star_trivial] using ((hP i).2 hi).le

theorem posDef_fromBlocks_zero_iff {m n : Type*} [Finite m] [Finite n]
    {P₁ : Matrix m m ℝ} {P₂ : Matrix n n ℝ} :
    (Matrix.fromBlocks P₁ 0 0 P₂).PosDef ↔ P₁.PosDef ∧ P₂.PosDef := by
  have : Fintype m := Fintype.ofFinite m
  have : Fintype n := Fintype.ofFinite n
  simp only [Matrix.posDef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  refine ⟨fun ⟨hSymm, hpos⟩ ↦ ⟨⟨?_, fun x hx ↦ ?_⟩, ⟨?_, fun y hy ↦ ?_⟩⟩,
    fun ⟨⟨h1, hp1⟩, ⟨h2, hp2⟩⟩ ↦ ⟨?_, fun u hu ↦ ?_⟩⟩
  · ext a b; simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm (.inl a)) (.inl b)
  · simpa [star_trivial, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type] using
      hpos (fun h0 ↦ hx (by ext a; simpa using congrFun h0 (.inl a)) :
        Sum.elim x (0 : n → ℝ) ≠ 0)
  · ext a b; simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm (.inr a)) (.inr b)
  · simpa [star_trivial, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type] using
      hpos (fun h0 ↦ hy (by ext a; simpa using congrFun h0 (.inr a)) :
        Sum.elim (0 : m → ℝ) y ≠ 0)
  · ext (a | a) (b | b)
    · exact congrFun (congrFun h1.eq a) b
    · rfl
    · rfl
    · exact congrFun (congrFun h2.eq a) b
  · have hu_eq : Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) = u := by ext (z | z) <;> rfl
    rw [← hu_eq] at hu ⊢
    simp only [star_trivial, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
      dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl,
      Sum.elim_comp_inr, Function.comp_apply]
    have hne : (u ∘ Sum.inl) ≠ 0 ∨ (u ∘ Sum.inr) ≠ 0 := by
      by_contra h; push Not at h; exact hu (by ext (z | z) <;> simp [h])
    rcases hne with h | h
    · have hle : 0 ≤ (u ∘ Sum.inr) ⬝ᵥ (P₂ *ᵥ (u ∘ Sum.inr)) :=
        if h0 : (u ∘ Sum.inr) = 0 then by simp [h0]
        else by simpa [star_trivial] using (hp2 h0).le
      have hlt := hp1 h
      simp only [star_trivial, dotProduct, Function.comp_apply] at hlt hle; linarith
    · have hle : 0 ≤ (u ∘ Sum.inl) ⬝ᵥ (P₁ *ᵥ (u ∘ Sum.inl)) :=
        if h0 : (u ∘ Sum.inl) = 0 then by simp [h0]
        else by simpa [star_trivial] using (hp1 h0).le
      have hlt := hp2 h
      simp only [star_trivial, dotProduct, Function.comp_apply] at hlt hle; linarith

theorem admitsQuadraticLyapunov_fromBlocks_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    {A₁ P₁ : Matrix m m ℝ} {A₂ P₂ : Matrix n n ℝ} :
    AdmitsQuadraticLyapunov (Matrix.fromBlocks A₁ 0 0 A₂) (Matrix.fromBlocks P₁ 0 0 P₂) ↔
      AdmitsQuadraticLyapunov A₁ P₁ ∧ AdmitsQuadraticLyapunov A₂ P₂ := by
  have hlyap : -((Matrix.fromBlocks A₁ 0 0 A₂)ᵀ * Matrix.fromBlocks P₁ 0 0 P₂ +
      Matrix.fromBlocks P₁ 0 0 P₂ * Matrix.fromBlocks A₁ 0 0 A₂) =
      Matrix.fromBlocks (-(A₁ᵀ * P₁ + P₁ * A₁)) 0 0 (-(A₂ᵀ * P₂ + P₂ * A₂)) := by
    ext (a | a) (b | b) <;>
      simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  rw [admitsQuadraticLyapunov_iff, admitsQuadraticLyapunov_iff, admitsQuadraticLyapunov_iff,
    hlyap, posDef_fromBlocks_zero_iff, posDef_fromBlocks_zero_iff]; tauto

theorem reindex_blockDiagonal'_sigmaPartitionEquiv {Ω : Type*} [DecidableEq Ω] (S : Set Ω)
    [DecidablePred (· ∈ S)] {X Y : Ω → Type*} (P : ∀ i, Matrix (X i) (Y i) ℝ) :
    Matrix.reindex (sigmaPartitionEquiv S X) (sigmaPartitionEquiv S Y) (Matrix.blockDiagonal' P) =
      Matrix.fromBlocks (Matrix.blockDiagonal' fun i : {i // i ∈ S} ↦ P i.1) 0
        0 (Matrix.blockDiagonal' fun i : {i // i ∉ S} ↦ P i.1) := by
  ext (⟨⟨i, hi⟩, xi⟩ | ⟨⟨i, hi⟩, xi⟩) (⟨⟨j, hj⟩, yj⟩ | ⟨⟨j, hj⟩, yj⟩) <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, sigmaPartitionEquiv_symm_inl,
      sigmaPartitionEquiv_symm_inr, Matrix.blockDiagonal'_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply]
  · split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Subtype.ext h1) h2
    · exact absurd (congrArg Subtype.val h2) h1
    · rfl
  · exact dite_eq_right_iff.mpr fun h1 ↦ absurd (h1 ▸ hi) hj
  · exact dite_eq_right_iff.mpr fun h1 ↦ absurd (h1 ▸ hj) hi
  · split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Subtype.ext h1) h2
    · exact absurd (congrArg Subtype.val h2) h1
    · rfl

private lemma reindex_mulVec_apply {m n l o : Type*} [Fintype n] [Fintype o]
    (e_m : m ≃ l) (e_n : n ≃ o) (M : Matrix m n ℝ) (v : o → ℝ) (i : l) :
    (Matrix.reindex e_m e_n M *ᵥ v) i = (M *ᵥ (v ∘ e_n)) (e_m.symm i) := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mulVec, dotProduct]
  simpa using Equiv.sum_comp e_n.symm (fun k ↦ M (e_m.symm i) k * v (e_n k))

private lemma reindex_dotProduct_mulVec {m n l o : Type*} [Fintype m] [Fintype n]
    [Fintype l] [Fintype o] (e_m : m ≃ l) (e_n : n ≃ o) (M : Matrix m n ℝ)
    (u : l → ℝ) (v : o → ℝ) :
    u ⬝ᵥ (Matrix.reindex e_m e_n M *ᵥ v) = (u ∘ e_m) ⬝ᵥ (M *ᵥ (v ∘ e_n)) := by
  simp only [dotProduct, reindex_mulVec_apply]
  simpa using Equiv.sum_comp e_m.symm (fun a ↦ u (e_m a) * (M *ᵥ (v ∘ e_n)) a)

private lemma isSymm_reindex_iff {m n : Type*} (e : m ≃ n) (M : Matrix m m ℝ) :
    (Matrix.reindex e e M).IsSymm ↔ M.IsSymm :=
  ⟨fun h ↦ Matrix.ext fun a b ↦ by
      simpa [Matrix.transpose_apply, Matrix.reindex_apply] using
        congrFun (congrFun h (e a)) (e b),
    fun h ↦ Matrix.ext fun a b ↦ by
      simpa [Matrix.transpose_apply, Matrix.reindex_apply] using
        congrFun (congrFun h (e.symm a)) (e.symm b)⟩

theorem posDef_reindex_iff {m n : Type*} [Finite m] [Finite n] (e : m ≃ n) (P : Matrix m m ℝ) :
    (Matrix.reindex e e P).PosDef ↔ P.PosDef := by
  have : Fintype m := Fintype.ofFinite m
  have : Fintype n := Fintype.ofFinite n
  simp only [Matrix.posDef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm,
    isSymm_reindex_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · have hlt := h (fun h0 ↦ hx (by ext a; simpa using congrFun h0 (e a)) : x ∘ e.symm ≠ 0)
    have hcomp : (x ∘ e.symm) ∘ e = x := by ext a; simp
    rw [reindex_dotProduct_mulVec] at hlt; simp only [star_trivial] at hlt ⊢; rwa [hcomp] at hlt
  · rw [reindex_dotProduct_mulVec]
    simpa [star_trivial] using h (fun h0 ↦ hy (by ext a; simpa using congrFun h0 (e.symm a)))

private lemma reindex_mul_reindex {m n p m' n' p' : Type*} [Fintype n] [Fintype n']
    (e_m : m ≃ m') (e_n : n ≃ n') (e_p : p ≃ p') (M : Matrix m n ℝ) (N : Matrix n p ℝ) :
    Matrix.reindex e_m e_n M * Matrix.reindex e_n e_p N = Matrix.reindex e_m e_p (M * N) :=
  Matrix.ext fun a c ↦ Equiv.sum_comp e_n.symm (fun k ↦ M (e_m.symm a) k * N k (e_p.symm c))

private lemma reindex_one {m m' : Type*} [DecidableEq m] [DecidableEq m'] (e : m ≃ m') :
    Matrix.reindex e e (1 : Matrix m m ℝ) = 1 := by
  ext a b; simp [Matrix.reindex_apply, Matrix.one_apply, e.symm.injective.eq_iff]

private lemma isUnit_reindex_of {m m' : Type*} [Fintype m] [Fintype m']
    [DecidableEq m] [DecidableEq m'] (e : m ≃ m') {M : Matrix m m ℝ} (hM : IsUnit M) :
    IsUnit (Matrix.reindex e e M) := by
  rcases hM with ⟨u, hu⟩
  exact ⟨⟨Matrix.reindex e e M, Matrix.reindex e e (↑u⁻¹ : Matrix m m ℝ),
    by rw [reindex_mul_reindex, ← hu, u.mul_inv, reindex_one],
    by rw [reindex_mul_reindex, ← hu, u.inv_mul, reindex_one]⟩, rfl⟩

private lemma isUnit_reindex_iff {m m' : Type*} [Fintype m] [Fintype m']
    [DecidableEq m] [DecidableEq m'] (e : m ≃ m') (M : Matrix m m ℝ) :
    IsUnit (Matrix.reindex e e M) ↔ IsUnit M :=
  ⟨fun h ↦ by
    have h1 : Matrix.reindex e.symm e.symm (Matrix.reindex e e M) = M := by
      ext a b; simp [Matrix.reindex_apply]
    exact h1 ▸ isUnit_reindex_of e.symm h, isUnit_reindex_of e⟩

private lemma reindex_inv {m m' : Type*} [Fintype m] [Fintype m']
    [DecidableEq m] [DecidableEq m'] (e : m ≃ m') (M : Matrix m m ℝ) :
    (Matrix.reindex e e M)⁻¹ = Matrix.reindex e e M⁻¹ := by
  by_cases hM : IsUnit M
  · exact Matrix.inv_eq_right_inv (by
      rw [reindex_mul_reindex, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hM),
        reindex_one])
  · have hM' : ¬ IsUnit (Matrix.reindex e e M) := fun h ↦ hM ((isUnit_reindex_iff e M).1 h)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ (fun h ↦ hM ((Matrix.isUnit_iff_isUnit_det _).2 h)),
      Matrix.nonsing_inv_apply_not_isUnit _ (fun h ↦ hM' ((Matrix.isUnit_iff_isUnit_det _).2 h))]
    ext a b; simp [Matrix.reindex_apply]

private lemma reindex_one_sub_inv {p p' : Type*} [Fintype p] [Fintype p']
    [DecidableEq p] [DecidableEq p'] (ep : p ≃ p') (M : Matrix p p ℝ) :
    (1 - Matrix.reindex ep ep M)⁻¹ = Matrix.reindex ep ep (1 - M)⁻¹ := by
  rw [← reindex_inv]; congr 1
  ext a b; simp [Matrix.reindex_apply, Matrix.one_apply, ep.symm.injective.eq_iff]

theorem admitsQuadraticLyapunov_reindex_iff {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (A P : Matrix m m ℝ) :
    AdmitsQuadraticLyapunov (Matrix.reindex e e A) (Matrix.reindex e e P) ↔
      AdmitsQuadraticLyapunov A P := by
  have hT : (Matrix.reindex e e A)ᵀ = Matrix.reindex e e Aᵀ := by
    ext a b; simp [Matrix.reindex_apply]
  have hlyap : -((Matrix.reindex e e A)ᵀ * Matrix.reindex e e P +
      Matrix.reindex e e P * Matrix.reindex e e A) = Matrix.reindex e e (-(Aᵀ * P + P * A)) := by
    rw [hT, reindex_mul_reindex, reindex_mul_reindex]; ext a b; simp [Matrix.reindex_apply]
  rw [admitsQuadraticLyapunov_iff, admitsQuadraticLyapunov_iff, hlyap,
    posDef_reindex_iff, posDef_reindex_iff]

/-- Block-diagonal direct sum of an indexed family of quadratic supply functions. -/
def QuadraticSupply.sigmaDirectSum {Ω : Type*} [DecidableEq Ω] {V W : Ω → Type*}
    (s : ∀ i, QuadraticSupply (V i) (W i)) : QuadraticSupply (Σ i, V i) (Σ i, W i) where
  Q := Matrix.blockDiagonal' fun i ↦ (s i).Q
  S := Matrix.blockDiagonal' fun i ↦ (s i).S
  R := Matrix.blockDiagonal' fun i ↦ (s i).R
  hQ := isSymm_blockDiagonal' fun i ↦ (s i).hQ
  hR := isSymm_blockDiagonal' fun i ↦ (s i).hR

@[simp]
theorem QuadraticSupply.sigmaDirectSum_eval {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {V W : Ω → Type*} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)]
    (s : ∀ i, QuadraticSupply (V i) (W i)) (v : (Σ i, V i) → ℝ) (w : (Σ i, W i) → ℝ) :
    (QuadraticSupply.sigmaDirectSum s).eval v w =
      ∑ i : Ω, (s i).eval (fun a ↦ v ⟨i, a⟩) (fun a ↦ w ⟨i, a⟩) := by
  simp only [QuadraticSupply.eval_eq_quadratic, QuadraticSupply.sigmaDirectSum]
  rw [dotProduct_blockDiagonal'_mulVec, dotProduct_blockDiagonal'_mulVec,
    dotProduct_blockDiagonal'_mulVec, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]

/-- Reindex the input and output spaces of a `QuadraticSupply` along type equivalences. -/
def QuadraticSupply.reindex {ι_d ι_z ι_d' ι_z' : Type*} (e_d : ι_d ≃ ι_d') (e_z : ι_z ≃ ι_z')
    (s : QuadraticSupply ι_d ι_z) : QuadraticSupply ι_d' ι_z' where
  Q := Matrix.reindex e_d e_d s.Q
  S := Matrix.reindex e_d e_z s.S
  R := Matrix.reindex e_z e_z s.R
  hQ := (isSymm_reindex_iff e_d s.Q).2 s.hQ
  hR := (isSymm_reindex_iff e_z s.R).2 s.hR

@[simp]
theorem QuadraticSupply.reindex_eval {ι_d ι_z ι_d' ι_z' : Type*} [Fintype ι_d] [Fintype ι_z]
    [Fintype ι_d'] [Fintype ι_z'] (e_d : ι_d ≃ ι_d') (e_z : ι_z ≃ ι_z')
    (s : QuadraticSupply ι_d ι_z) (d' : ι_d' → ℝ) (z' : ι_z' → ℝ) :
    (s.reindex e_d e_z).eval d' z' = s.eval (d' ∘ e_d) (z' ∘ e_z) := by
  rw [QuadraticSupply.eval_eq_quadratic, QuadraticSupply.eval_eq_quadratic]
  dsimp only [QuadraticSupply.reindex]
  rw [reindex_dotProduct_mulVec, reindex_dotProduct_mulVec, reindex_dotProduct_mulVec]

theorem QuadraticSupply.ext_of_eval {ι_d ι_z : Type*} [Fintype ι_d] [Fintype ι_z]
    {s₁ s₂ : QuadraticSupply ι_d ι_z}
    (h : ∀ (d : ι_d → ℝ) (z : ι_z → ℝ), s₁.eval d z = s₂.eval d z) : s₁ = s₂ := by
  classical
  have hQ : s₁.Q = s₂.Q := by
    ext i j
    have h1 := h (Pi.single i 1 + Pi.single j 1) 0
    have h2 := h (Pi.single i 1) 0; have h3 := h (Pi.single j 1) 0
    simp only [QuadraticSupply.eval_zero_right, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
      Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply] at h1 h2 h3
    have hji₁ := congrFun (congrFun s₁.hQ.eq i) j
    have hji₂ := congrFun (congrFun s₂.hQ.eq i) j
    simp only [Matrix.transpose_apply] at hji₁ hji₂; linarith
  have hR : s₁.R = s₂.R := by
    ext i j
    have h1 := h 0 (Pi.single i 1 + Pi.single j 1)
    have h2 := h 0 (Pi.single i 1); have h3 := h 0 (Pi.single j 1)
    simp only [QuadraticSupply.eval_zero_left, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
      Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply] at h1 h2 h3
    have hji₁ := congrFun (congrFun s₁.hR.eq i) j
    have hji₂ := congrFun (congrFun s₂.hR.eq i) j
    simp only [Matrix.transpose_apply] at hji₁ hji₂; linarith
  have hS : s₁.S = s₂.S := by
    ext i j; have h1 := h (Pi.single i 1) (Pi.single j 1)
    simp only [QuadraticSupply.eval_eq_quadratic, hQ, hR, Matrix.mulVec_single_one,
      single_dotProduct, one_mul, Matrix.col_apply] at h1; linarith
  exact QuadraticSupply.ext hQ hS hR

theorem QuadraticSupply.isNeutral_reindex_iff {ι_v ι_w ι_v' ι_w' : Type*}
    [Fintype ι_v] [Fintype ι_w] [Fintype ι_v'] [Fintype ι_w']
    (e_v : ι_v ≃ ι_v') (e_w : ι_w ≃ ι_w')
    (s₁ : QuadraticSupply ι_v ι_w) (s₂ : QuadraticSupply ι_w ι_v) :
    (s₁.reindex e_v e_w).IsNeutral (s₂.reindex e_w e_v) ↔ s₁.IsNeutral s₂ := by
  simp only [QuadraticSupply.isNeutral_iff, QuadraticSupply.reindex_eval]
  refine ⟨fun h v w ↦ ?_, fun h v' w' ↦ h _ _⟩
  have h1 := h (v ∘ e_v.symm) (w ∘ e_w.symm)
  have hv : (v ∘ e_v.symm) ∘ e_v = v := by ext a; simp
  have hw : (w ∘ e_w.symm) ∘ e_w = w := by ext a; simp
  rwa [hv, hw] at h1

theorem QuadraticSupply.isOutputNonpos_reindex_iff {ι_v ι_w ι_v' ι_w' : Type*}
    [Fintype ι_v] [Fintype ι_w] [Fintype ι_v'] [Fintype ι_w']
    (e_v : ι_v ≃ ι_v') (e_w : ι_w ≃ ι_w') (s : QuadraticSupply ι_v ι_w) :
    (s.reindex e_v e_w).IsOutputNonpos ↔ s.IsOutputNonpos := by
  simp only [QuadraticSupply.isOutputNonpos_iff_forall, QuadraticSupply.reindex_eval]
  refine ⟨fun h w ↦ ?_, fun h w' ↦ h (w' ∘ e_w)⟩
  have hw : (w ∘ e_w.symm) ∘ e_w = w := by ext a; simp
  simpa [hw] using h (w ∘ e_w.symm)

theorem QuadraticSupply.reindex_sigmaDirectSum_sigmaPartitionEquiv {Ω : Type*} [DecidableEq Ω]
    (S : Set Ω) [DecidablePred (· ∈ S)] {V W : Ω → Type*}
    (s : ∀ i, QuadraticSupply (V i) (W i)) :
    (QuadraticSupply.sigmaDirectSum s).reindex
        (sigmaPartitionEquiv S V) (sigmaPartitionEquiv S W) =
      (QuadraticSupply.sigmaDirectSum fun i : {i // i ∈ S} ↦ s i.1).directSum
        (QuadraticSupply.sigmaDirectSum fun i : {i // i ∉ S} ↦ s i.1) := by
  refine QuadraticSupply.ext ?_ ?_ ?_ <;>
    simpa [QuadraticSupply.reindex, QuadraticSupply.sigmaDirectSum] using
      reindex_blockDiagonal'_sigmaPartitionEquiv S _

/-- Reindex the state, input, and output spaces of an `LTISystem`. -/
def LTISystem.reindex {ι_x ι_d ι_z ι_x' ι_d' ι_z' : Type*}
    (e_x : ι_x ≃ ι_x') (e_d : ι_d ≃ ι_d') (e_z : ι_z ≃ ι_z')
    (G : LTISystem ι_x ι_d ι_z) : LTISystem ι_x' ι_d' ι_z' :=
  ⟨Matrix.reindex e_x e_x G.A, Matrix.reindex e_x e_d G.B,
   Matrix.reindex e_z e_x G.C, Matrix.reindex e_z e_d G.D⟩

@[simp] theorem LTISystem.reindex_A {ι_x ι_d ι_z ι_x' ι_d' ι_z' : Type*}
    (e_x : ι_x ≃ ι_x') (e_d : ι_d ≃ ι_d') (e_z : ι_z ≃ ι_z') (G : LTISystem ι_x ι_d ι_z) :
    (G.reindex e_x e_d e_z).A = Matrix.reindex e_x e_x G.A := by rfl

@[simp] theorem LTISystem.reindex_B {ι_x ι_d ι_z ι_x' ι_d' ι_z' : Type*}
    (e_x : ι_x ≃ ι_x') (e_d : ι_d ≃ ι_d') (e_z : ι_z ≃ ι_z') (G : LTISystem ι_x ι_d ι_z) :
    (G.reindex e_x e_d e_z).B = Matrix.reindex e_x e_d G.B := by rfl

@[simp] theorem LTISystem.reindex_C {ι_x ι_d ι_z ι_x' ι_d' ι_z' : Type*}
    (e_x : ι_x ≃ ι_x') (e_d : ι_d ≃ ι_d') (e_z : ι_z ≃ ι_z') (G : LTISystem ι_x ι_d ι_z) :
    (G.reindex e_x e_d e_z).C = Matrix.reindex e_z e_x G.C := by rfl

@[simp] theorem LTISystem.reindex_D {ι_x ι_d ι_z ι_x' ι_d' ι_z' : Type*}
    (e_x : ι_x ≃ ι_x') (e_d : ι_d ≃ ι_d') (e_z : ι_z ≃ ι_z') (G : LTISystem ι_x ι_d ι_z) :
    (G.reindex e_x e_d e_z).D = Matrix.reindex e_z e_d G.D := by rfl

theorem LTISystem.isStrictlyDissipative_reindex_iff {ι_x ι_d ι_z ι_x' ι_d' ι_z' : Type*}
    [Fintype ι_x] [Fintype ι_d] [Fintype ι_z] [Fintype ι_x'] [Fintype ι_d'] [Fintype ι_z']
    (e_x : ι_x ≃ ι_x') (e_d : ι_d ≃ ι_d') (e_z : ι_z ≃ ι_z')
    (G : LTISystem ι_x ι_d ι_z) (s : QuadraticSupply ι_d ι_z) (P : Matrix ι_x ι_x ℝ) :
    (G.reindex e_x e_d e_z).IsStrictlyDissipative
        (s.reindex e_d e_z) (Matrix.reindex e_x e_x P) ↔
      G.IsStrictlyDissipative s P := by
  simp only [LTISystem.isStrictlyDissipative_iff, isSymm_reindex_iff,
    QuadraticSupply.reindex_eval]
  refine and_congr_right fun _ ↦ ?_
  have h1 (x' : ι_x' → ℝ) (d' : ι_d' → ℝ) :
      (x' ∘ e_x) ⬝ᵥ (P *ᵥ (G.A *ᵥ (x' ∘ e_x) + G.B *ᵥ (d' ∘ e_d))) =
        x' ⬝ᵥ (Matrix.reindex e_x e_x P *ᵥ
          ((G.reindex e_x e_d e_z).A *ᵥ x' + (G.reindex e_x e_d e_z).B *ᵥ d')) := by
    rw [reindex_dotProduct_mulVec]; congr 2; ext a
    dsimp only [LTISystem.reindex, Pi.add_apply, Function.comp_apply]
    rw [reindex_mulVec_apply, reindex_mulVec_apply, Equiv.symm_apply_apply]
  have h2 (x' : ι_x' → ℝ) (d' : ι_d' → ℝ) :
      ((G.reindex e_x e_d e_z).C *ᵥ x' + (G.reindex e_x e_d e_z).D *ᵥ d') ∘ e_z =
        G.C *ᵥ (x' ∘ e_x) + G.D *ᵥ (d' ∘ e_d) := by
    ext a; dsimp only [LTISystem.reindex, Function.comp_apply, Pi.add_apply]
    rw [reindex_mulVec_apply, reindex_mulVec_apply, Equiv.symm_apply_apply]
  refine ⟨fun h x d hxd ↦ ?_, fun h x' d' hxd' ↦ ?_⟩
  · have hlt := h (x ∘ e_x.symm) (d ∘ e_d.symm)
      (hxd.elim (fun hx ↦ Or.inl fun h0 ↦ hx (by ext a; simpa using congrFun h0 (e_x a)))
        (fun hd ↦ Or.inr fun h0 ↦ hd (by ext a; simpa using congrFun h0 (e_d a))))
    rw [← h1, h2] at hlt
    have hx : (x ∘ e_x.symm) ∘ e_x = x := by ext a; simp
    have hd : (d ∘ e_d.symm) ∘ e_d = d := by ext a; simp
    rwa [hx, hd] at hlt
  · rw [← h1, h2]
    exact h (x' ∘ e_x) (d' ∘ e_d)
      (hxd'.elim (fun hx ↦ Or.inl fun h0 ↦ hx (by ext a; simpa using congrFun h0 (e_x.symm a)))
        (fun hd ↦ Or.inr fun h0 ↦ hd (by ext a; simpa using congrFun h0 (e_d.symm a))))

/-- Reindex the interconnection ports `(v, w)` of a `TwoPortLTI` system. -/
def TwoPortLTI.reindexPort {ι_x ι_v ι_w ι_v' ι_w' ι_d ι_z : Type*}
    (e_v : ι_v ≃ ι_v') (e_w : ι_w ≃ ι_w')
    (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z) : TwoPortLTI ι_x ι_v' ι_w' ι_d ι_z :=
  ⟨G.A, Matrix.reindex (Equiv.refl _) e_v G.B, G.E, Matrix.reindex e_w (Equiv.refl _) G.C,
   Matrix.reindex e_w e_v G.D, G.F, Matrix.reindex (Equiv.refl _) e_v G.K, G.L⟩

@[simp] theorem TwoPortLTI.reindexPort_A {ι_x ι_v ι_w ι_v' ι_w' ι_d ι_z : Type*}
    (e_v : ι_v ≃ ι_v') (e_w : ι_w ≃ ι_w') (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z) :
    (G.reindexPort e_v e_w).A = G.A := by rfl

@[simp] theorem TwoPortLTI.reindexPort_B {ι_x ι_v ι_w ι_v' ι_w' ι_d ι_z : Type*}
    (e_v : ι_v ≃ ι_v') (e_w : ι_w ≃ ι_w') (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z) :
    (G.reindexPort e_v e_w).B = Matrix.reindex (Equiv.refl _) e_v G.B := by rfl

@[simp] theorem TwoPortLTI.reindexPort_E {ι_x ι_v ι_w ι_v' ι_w' ι_d ι_z : Type*}
    (e_v : ι_v ≃ ι_v') (e_w : ι_w ≃ ι_w') (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z) :
    (G.reindexPort e_v e_w).E = G.E := by rfl

@[simp] theorem TwoPortLTI.reindexPort_C {ι_x ι_v ι_w ι_v' ι_w' ι_d ι_z : Type*}
    (e_v : ι_v ≃ ι_v') (e_w : ι_w ≃ ι_w') (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z) :
    (G.reindexPort e_v e_w).C = Matrix.reindex e_w (Equiv.refl _) G.C := by rfl

@[simp] theorem TwoPortLTI.reindexPort_D {ι_x ι_v ι_w ι_v' ι_w' ι_d ι_z : Type*}
    (e_v : ι_v ≃ ι_v') (e_w : ι_w ≃ ι_w') (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z) :
    (G.reindexPort e_v e_w).D = Matrix.reindex e_w e_v G.D := by rfl

@[simp] theorem TwoPortLTI.reindexPort_F {ι_x ι_v ι_w ι_v' ι_w' ι_d ι_z : Type*}
    (e_v : ι_v ≃ ι_v') (e_w : ι_w ≃ ι_w') (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z) :
    (G.reindexPort e_v e_w).F = G.F := by rfl

@[simp] theorem TwoPortLTI.reindexPort_K {ι_x ι_v ι_w ι_v' ι_w' ι_d ι_z : Type*}
    (e_v : ι_v ≃ ι_v') (e_w : ι_w ≃ ι_w') (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z) :
    (G.reindexPort e_v e_w).K = Matrix.reindex (Equiv.refl _) e_v G.K := by rfl

@[simp] theorem TwoPortLTI.reindexPort_L {ι_x ι_v ι_w ι_v' ι_w' ι_d ι_z : Type*}
    (e_v : ι_v ≃ ι_v') (e_w : ι_w ≃ ι_w') (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z) :
    (G.reindexPort e_v e_w).L = G.L := by rfl

theorem isWellPosedPair_reindexPort_iff
    {ι_x1 ι_x2 ι_w1 ι_w2 ι_w1' ι_w2' ι_d1 ι_d2 ι_z1 ι_z2 : Type*}
    [Fintype ι_w1] [Fintype ι_w2] [Fintype ι_w1'] [Fintype ι_w2']
    [DecidableEq ι_w1] [DecidableEq ι_w1']
    (e₁ : ι_w1 ≃ ι_w1') (e₂ : ι_w2 ≃ ι_w2')
    (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1) (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2) :
    IsWellPosedPair (G₁.reindexPort e₂ e₁) (G₂.reindexPort e₁ e₂) ↔ IsWellPosedPair G₁ G₂ := by
  rw [isWellPosedPair_iff, isWellPosedPair_iff]
  have h : (1 : Matrix ι_w1' ι_w1' ℝ) - (G₁.reindexPort e₂ e₁).D * (G₂.reindexPort e₁ e₂).D =
      Matrix.reindex e₁ e₁ (1 - G₁.D * G₂.D) := by
    dsimp only [TwoPortLTI.reindexPort]; rw [reindex_mul_reindex]
    ext a b; simp [Matrix.reindex_apply, Matrix.one_apply, e₁.symm.injective.eq_iff]
  rw [h, isUnit_reindex_iff]

theorem interconnectTwo_reindexPort
    {ι_x1 ι_x2 ι_w1 ι_w2 ι_w1' ι_w2' ι_d1 ι_d2 ι_z1 ι_z2 : Type*}
    [Fintype ι_w1] [Fintype ι_w2] [Fintype ι_w1'] [Fintype ι_w2']
    [DecidableEq ι_w1] [DecidableEq ι_w2] [DecidableEq ι_w1'] [DecidableEq ι_w2']
    (e₁ : ι_w1 ≃ ι_w1') (e₂ : ι_w2 ≃ ι_w2')
    (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1) (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2) :
    interconnectTwo (G₁.reindexPort e₂ e₁) (G₂.reindexPort e₁ e₂) = interconnectTwo G₁ G₂ := by
  refine LTISystem.ext ?_ ?_ ?_ ?_
  · rw [interconnectTwo_A, interconnectTwo_A]
    simp only [TwoPortLTI.reindexPort_A, TwoPortLTI.reindexPort_B, TwoPortLTI.reindexPort_C,
      TwoPortLTI.reindexPort_D, reindex_mul_reindex, reindex_one_sub_inv]
    ext (a | a) (b | b) <;> simp [Matrix.reindex_apply]
  · ext a b; simp [interconnectTwo_B, TwoPortLTI.reindexPort_E]
  · rw [interconnectTwo_C, interconnectTwo_C]
    simp only [TwoPortLTI.reindexPort_F, TwoPortLTI.reindexPort_K, TwoPortLTI.reindexPort_C,
      TwoPortLTI.reindexPort_D, reindex_mul_reindex, reindex_one_sub_inv]
    ext (a | a) (b | b) <;> simp [Matrix.reindex_apply]
  · ext a b; simp [interconnectTwo_D, TwoPortLTI.reindexPort_L]

theorem isStrictlyDissipative_reindexPort_toLTISystem_iff
    {ι_x ι_v ι_w ι_v' ι_w' ι_d ι_z : Type*}
    [Fintype ι_x] [Fintype ι_v] [Fintype ι_w] [Fintype ι_v'] [Fintype ι_w']
    [Fintype ι_d] [Fintype ι_z]
    (e_v : ι_v ≃ ι_v') (e_w : ι_w ≃ ι_w') (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z)
    (s_int : QuadraticSupply ι_v ι_w) (s_ext : QuadraticSupply ι_d ι_z) (P : Matrix ι_x ι_x ℝ) :
    (G.reindexPort e_v e_w).toLTISystem.IsStrictlyDissipative
        ((s_int.reindex e_v e_w).directSum s_ext) P ↔
      G.toLTISystem.IsStrictlyDissipative (s_int.directSum s_ext) P := by
  have heq : (G.reindexPort e_v e_w).toLTISystem =
      G.toLTISystem.reindex (Equiv.refl _) (e_v.sumCongr (Equiv.refl _))
        (e_w.sumCongr (Equiv.refl _)) := by
    ext a b
    · simp [TwoPortLTI.reindexPort, LTISystem.reindex, Matrix.reindex_apply]
    · rcases b with b | b <;>
        simp [TwoPortLTI.reindexPort, LTISystem.reindex, Matrix.reindex_apply]
    · rcases a with a | a <;>
        simp [TwoPortLTI.reindexPort, LTISystem.reindex, Matrix.reindex_apply]
    · rcases a with a | a <;> rcases b with b | b <;>
        simp [TwoPortLTI.reindexPort, LTISystem.reindex, Matrix.reindex_apply]
  have hsup : (s_int.reindex e_v e_w).directSum s_ext =
      (s_int.directSum s_ext).reindex (e_v.sumCongr (Equiv.refl _))
        (e_w.sumCongr (Equiv.refl _)) :=
    QuadraticSupply.ext_of_eval fun d z ↦ by
      simp [QuadraticSupply.directSum_eval_general, QuadraticSupply.reindex_eval,
        Function.comp_def]
  have hP : Matrix.reindex (Equiv.refl ι_x) (Equiv.refl ι_x) P = P := by
    ext a b; simp [Matrix.reindex_apply]
  rw [heq, hsup, ← hP]; exact G.toLTISystem.isStrictlyDissipative_reindex_iff _ _ _ _ _

theorem fullRowRank_reindexPort_C_iff {ι_x ι_v ι_w ι_v' ι_w' ι_d ι_z : Type*} [Fintype ι_x]
    (e_v : ι_v ≃ ι_v') (e_w : ι_w ≃ ι_w') (G : TwoPortLTI ι_x ι_v ι_w ι_d ι_z) :
    Function.Surjective (G.reindexPort e_v e_w).C.mulVec ↔ Function.Surjective G.C.mulVec :=
  ⟨fun h y ↦ let ⟨x, hx⟩ := h (y ∘ e_w.symm)
    ⟨x, by ext a; simpa [TwoPortLTI.reindexPort, Matrix.reindex_apply, Matrix.mulVec, dotProduct]
      using congrFun hx (e_w a)⟩,
   fun h y' ↦ let ⟨x, hx⟩ := h (y' ∘ e_w)
    ⟨x, by ext a'; simpa [TwoPortLTI.reindexPort, Matrix.reindex_apply, Matrix.mulVec, dotProduct]
      using congrFun hx (e_w.symm a')⟩⟩

end ReindexAndBlocks

/-! ### 1. Dynamical Networks & Additive Lyapunov Functions -/

/-- A continuous-time LTI dynamical network over directed graph `(Ω, E)` where each vertex
`i : Ω` has state space `X i`, directed edge `(i, j)` carries output signal `w_{ij} : W i j → ℝ`
and input `v_{ji} = w_{ij}`, and no direct feed-through exists between distinct ports of `i`. -/
structure DynamicalNetwork (Ω : Type*) (X : Ω → Type*) (W : Ω → Ω → Type*) where
  /-- Directed edge relation `E` on vertex set `Ω`. -/
  E : Ω → Ω → Prop
  /-- Directed graph `E` has no self-loops. -/
  loopless : ∀ i, ¬ E i i
  /-- Non-adjacent vertex pairs carry empty interconnection signal spaces. -/
  empty_of_not_adj : ∀ i j, ¬ (E i j ∨ E j i) → IsEmpty (W i j)
  /-- Local state matrix `A_i` of node `i`. -/
  A : ∀ i, Matrix (X i) (X i) ℝ
  /-- Interconnection input matrix `B_{ij}` mapping `v_{ij} = w_{ji}` into node `i`'s state. -/
  B : ∀ i j, Matrix (X i) (W j i) ℝ
  /-- Interconnection output matrix `C_{ij}` mapping node `i`'s state into `w_{ij}`. -/
  C : ∀ i j, Matrix (W i j) (X i) ℝ
  /-- Direct feed-through matrix `D_{ij}` from `v_{ij}` to `w_{ij}` on edge `(i, j)`. -/
  D : ∀ i j, Matrix (W i j) (W j i) ℝ

namespace DynamicalNetwork

variable {Ω : Type*} {X : Ω → Type*} {W : Ω → Ω → Type*}

/-- The undirected graph `Γ̂ = (Ω, Ê)` induced by symmetrizing the directed edge set `E`. -/
def undirectedGraph (net : DynamicalNetwork Ω X W) : SimpleGraph Ω where
  Adj i j := net.E i j ∨ net.E j i
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ h.elim (net.loopless i) (net.loopless i)⟩

@[simp] theorem undirectedGraph_adj (net : DynamicalNetwork Ω X W) (i j : Ω) :
    net.undirectedGraph.Adj i j ↔ net.E i j ∨ net.E j i := Iff.rfl

theorem isEmpty_of_not_adj (net : DynamicalNetwork Ω X W) {i j : Ω}
    (h : ¬ net.undirectedGraph.Adj i j) : IsEmpty (W i j) :=
  net.empty_of_not_adj i j h

/-- Well-posedness of all pairwise algebraic loops `I - D_{ij} D_{ji}` in the network. -/
def IsWellPosed (net : DynamicalNetwork Ω X W)
    [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)] : Prop :=
  ∀ i j, net.undirectedGraph.Adj i j → IsUnit (1 - net.D i j * net.D j i)

@[grind =] theorem isWellPosed_iff (net : DynamicalNetwork Ω X W)
    [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)] :
    net.IsWellPosed ↔ ∀ i j, net.undirectedGraph.Adj i j → IsUnit (1 - net.D i j * net.D j i) :=
  Iff.rfl

/-- Full row rank condition on every interconnection output matrix `C_{ij}`. -/
def HasFullRowRankC (net : DynamicalNetwork Ω X W) [∀ i, Fintype (X i)] : Prop :=
  ∀ i j, net.undirectedGraph.Adj i j → Function.Surjective (net.C i j).mulVec

@[grind =] theorem hasFullRowRankC_iff (net : DynamicalNetwork Ω X W) [∀ i, Fintype (X i)] :
    net.HasFullRowRankC ↔
      ∀ i j, net.undirectedGraph.Adj i j → Function.Surjective (net.C i j).mulVec := Iff.rfl

/-- Zero direct feed-through condition `D_{ij} = 0` on every edge. -/
def HasZeroFeedthrough (net : DynamicalNetwork Ω X W) : Prop :=
  ∀ i j, net.undirectedGraph.Adj i j → net.D i j = 0

@[grind =] theorem hasZeroFeedthrough_iff (net : DynamicalNetwork Ω X W) :
    net.HasZeroFeedthrough ↔ ∀ i j, net.undirectedGraph.Adj i j → net.D i j = 0 := Iff.rfl

theorem hasZeroFeedthrough_iff_forall_eq_zero (net : DynamicalNetwork Ω X W) :
    net.HasZeroFeedthrough ↔ ∀ i j, net.D i j = 0 := by
  classical
  exact ⟨fun h i j ↦ if hadj : net.undirectedGraph.Adj i j then h i j hadj
    else by have := net.isEmpty_of_not_adj hadj; ext r; exact IsEmpty.elim inferInstance r,
   fun h i j _ ↦ h i j⟩

theorem hasZeroFeedthrough_of_forall_edge (net : DynamicalNetwork Ω X W)
    (h : ∀ i j, net.E i j → net.D i j = 0 ∧ net.D j i = 0) : net.HasZeroFeedthrough :=
  fun i j hadj ↦ hadj.elim (fun hij ↦ (h i j hij).1) (fun hji ↦ (h j i hji).2)

theorem IsWellPosed.of_hasZeroFeedthrough (net : DynamicalNetwork Ω X W)
    [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    (hD : net.HasZeroFeedthrough) : net.IsWellPosed :=
  fun i j hadj ↦ by rw [hD i j hadj, Matrix.zero_mul, sub_zero]; exact isUnit_one

/-- Global closed-loop state matrix `𝒜` of the interconnected dynamical network. -/
noncomputable def closedLoopMatrix (net : DynamicalNetwork Ω X W)
    [Fintype Ω] [DecidableEq Ω] [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)] :
    Matrix (Σ i, X i) (Σ i, X i) ℝ :=
  Matrix.blockDiagonal' (fun i ↦
    net.A i + ∑ j : Ω, net.B i j * (1 - net.D j i * net.D i j)⁻¹ * net.D j i * net.C i j) +
  Matrix.of fun ⟨i, a⟩ ⟨k, b⟩ ↦
    ((net.B i k * (1 - net.D k i * net.D i k)⁻¹ * net.C k i : Matrix (X i) (X k) ℝ) a b)

theorem closedLoopMatrix_def (net : DynamicalNetwork Ω X W)
    [Fintype Ω] [DecidableEq Ω] [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)] :
    net.closedLoopMatrix =
      Matrix.blockDiagonal' (fun i ↦
        net.A i + ∑ j : Ω, net.B i j * (1 - net.D j i * net.D i j)⁻¹ * net.D j i * net.C i j) +
      Matrix.of fun ⟨i, a⟩ ⟨k, b⟩ ↦
        ((net.B i k * (1 - net.D k i * net.D i k)⁻¹ * net.C k i : Matrix (X i) (X k) ℝ) a b) := by
  rfl

theorem closedLoopMatrix_of_zero_D (net : DynamicalNetwork Ω X W)
    [Fintype Ω] [DecidableEq Ω] [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    (hD : net.HasZeroFeedthrough) :
    net.closedLoopMatrix =
      Matrix.blockDiagonal' net.A +
        Matrix.of fun ⟨i, a⟩ ⟨k, b⟩ ↦ (net.B i k * net.C k i) a b := by
  ext ⟨i, a⟩ ⟨k, b⟩; simp [closedLoopMatrix, (net.hasZeroFeedthrough_iff_forall_eq_zero).1 hD]

private lemma sum_eq_sum_adj_of_empty (net : DynamicalNetwork Ω X W) [Fintype Ω]
    [DecidableRel net.undirectedGraph.Adj] (i : Ω) (f : Ω → ℝ)
    (hf : ∀ j, ¬ net.undirectedGraph.Adj i j → f j = 0) :
    ∑ j : Ω, f j = ∑ j ∈ Finset.univ.filter (net.undirectedGraph.Adj i), f j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (net.undirectedGraph.Adj i),
    Finset.sum_eq_zero fun j hj ↦ hf j (Finset.mem_filter.1 hj).2, add_zero]

private lemma net_algebraic_loop_solve {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {D₁ : Matrix m n ℝ} {D₂ : Matrix n m ℝ}
    (h : IsUnit (1 - D₁ * D₂)) (c₁ : m → ℝ) (c₂ : n → ℝ) :
    (1 - D₁ * D₂)⁻¹ *ᵥ (c₁ + D₁ *ᵥ c₂) = c₁ + D₁ *ᵥ ((1 - D₂ * D₁)⁻¹ *ᵥ (c₂ + D₂ *ᵥ c₁)) := by
  have hd1 := (Matrix.isUnit_iff_isUnit_det _).1 h
  have h2 : IsUnit (1 - D₂ * D₁) := by
    let U : Matrix m m ℝ := ↑h.unit⁻¹
    have hmul : (1 - D₁ * D₂) * U = 1 := h.unit_spec ▸ h.unit.mul_inv
    have hmul' : U * (1 - D₁ * D₂) = 1 := h.unit_spec ▸ h.unit.inv_mul
    refine ⟨⟨1 - D₂ * D₁, 1 + D₂ * U * D₁, ?_, ?_⟩, rfl⟩
    · have h1 : (1 - D₂ * D₁) * (D₂ * U * D₁) = D₂ * ((1 - D₁ * D₂) * U) * D₁ := by
        simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc]
      rw [Matrix.mul_add, Matrix.mul_one, h1, hmul, Matrix.mul_one, sub_add_cancel]
    · have h1 : (D₂ * U * D₁) * (1 - D₂ * D₁) = D₂ * (U * (1 - D₁ * D₂)) * D₁ := by
        simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc]
      rw [Matrix.add_mul, Matrix.one_mul, h1, hmul', Matrix.mul_one, sub_add_cancel]
  have hd2 := (Matrix.isUnit_iff_isUnit_det _).1 h2
  have hswap : (1 - D₁ * D₂)⁻¹ * D₁ = D₁ * (1 - D₂ * D₁)⁻¹ := by
    have hs : D₁ * (1 - D₂ * D₁) = (1 - D₁ * D₂) * D₁ := by
      simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    calc (1 - D₁ * D₂)⁻¹ * D₁
        = (1 - D₁ * D₂)⁻¹ * (D₁ * ((1 - D₂ * D₁) * (1 - D₂ * D₁)⁻¹)) := by
          rw [Matrix.mul_nonsing_inv _ hd2, Matrix.mul_one]
      _ = ((1 - D₁ * D₂)⁻¹ * (1 - D₁ * D₂)) * D₁ * (1 - D₂ * D₁)⁻¹ := by
          rw [← Matrix.mul_assoc D₁, hs]; simp only [Matrix.mul_assoc]
      _ = D₁ * (1 - D₂ * D₁)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hd1, Matrix.one_mul]
  have hadd : (1 - D₁ * D₂)⁻¹ = 1 + D₁ * (1 - D₂ * D₁)⁻¹ * D₂ := by
    have hid : (1 - D₁ * D₂) * (1 + D₁ * (1 - D₂ * D₁)⁻¹ * D₂) = 1 := by
      have h1 : (1 - D₁ * D₂) * (D₁ * (1 - D₂ * D₁)⁻¹ * D₂) =
          D₁ * ((1 - D₂ * D₁) * (1 - D₂ * D₁)⁻¹) * D₂ := by
        simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc]
      rw [Matrix.mul_add, Matrix.mul_one, h1, Matrix.mul_nonsing_inv _ hd2,
        Matrix.mul_one, sub_add_cancel]
    calc (1 - D₁ * D₂)⁻¹
        = ((1 - D₁ * D₂)⁻¹ * (1 - D₁ * D₂)) * (1 + D₁ * (1 - D₂ * D₁)⁻¹ * D₂) := by
          rw [Matrix.mul_assoc, hid, Matrix.mul_one]
      _ = 1 + D₁ * (1 - D₂ * D₁)⁻¹ * D₂ := by rw [Matrix.nonsing_inv_mul _ hd1, Matrix.one_mul]
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hswap, hadd, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]; abel

/-- Behavioral characterization of `closedLoopMatrix`: under well-posedness, the pairwise
algebraic loops resolve uniquely and `closedLoopMatrix *ᵥ x` matches
`A_i x_i + ∑ B_{ij} v_{ij}`. -/
theorem closedLoopMatrix_mulVec (net : DynamicalNetwork Ω X W)
    [Fintype Ω] [DecidableEq Ω] [DecidableRel net.undirectedGraph.Adj]
    [∀ i, Fintype (X i)] [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    (hwp : net.IsWellPosed) (x : (Σ i, X i) → ℝ) :
    let v : ∀ i j, W j i → ℝ := fun i j ↦ (1 - net.D j i * net.D i j)⁻¹ *ᵥ
      (net.C j i *ᵥ (fun a ↦ x ⟨j, a⟩) + net.D j i *ᵥ (net.C i j *ᵥ (fun a ↦ x ⟨i, a⟩)))
    let w : ∀ i j, W i j → ℝ := fun i j ↦ net.C i j *ᵥ (fun a ↦ x ⟨i, a⟩) + net.D i j *ᵥ v i j
    (∀ i j, net.undirectedGraph.Adj i j → v i j = w j i) ∧
    ∀ (i : Ω) (a : X i), (net.closedLoopMatrix *ᵥ x) ⟨i, a⟩ =
      (net.A i *ᵥ (fun b ↦ x ⟨i, b⟩) +
        ∑ j ∈ Finset.univ.filter (net.undirectedGraph.Adj i), net.B i j *ᵥ v i j) a := by
  intro v w
  refine ⟨fun i j hadj ↦ net_algebraic_loop_solve (hwp j i hadj.symm) _ _, fun i a ↦ ?_⟩
  rw [closedLoopMatrix, Matrix.add_mulVec, Pi.add_apply, blockDiagonal'_mulVec_apply]
  have hdiag : ((net.A i +
        ∑ j : Ω, net.B i j * (1 - net.D j i * net.D i j)⁻¹ * net.D j i * net.C i j) *ᵥ
        (fun b ↦ x ⟨i, b⟩)) a = (net.A i *ᵥ (fun b ↦ x ⟨i, b⟩)) a +
        ∑ j : Ω, ((net.B i j * (1 - net.D j i * net.D i j)⁻¹ * net.D j i * net.C i j :
          Matrix (X i) (X i) ℝ) *ᵥ (fun b ↦ x ⟨i, b⟩)) a := by
    simp [Matrix.add_mulVec, Matrix.sum_mulVec]
  have hoff : (Matrix.of (fun (p : Σ r, X r) (q : Σ k, X k) ↦
        ((net.B p.1 q.1 * (1 - net.D q.1 p.1 * net.D p.1 q.1)⁻¹ * net.C q.1 p.1 :
          Matrix (X p.1) (X q.1) ℝ) p.2 q.2)) *ᵥ x) ⟨i, a⟩ =
        ∑ j : Ω, ((net.B i j * (1 - net.D j i * net.D i j)⁻¹ * net.C j i :
          Matrix (X i) (X j) ℝ) *ᵥ (fun b ↦ x ⟨j, b⟩)) a := by
    simp only [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma,
      Matrix.of_apply]
  rw [hdiag, hoff, add_assoc, ← Finset.sum_add_distrib]; congr 1
  rw [sum_eq_sum_adj_of_empty net i]
  · rw [Finset.sum_apply]; congr 1; funext j; dsimp only [v]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      add_comm]
  · intro j hnot
    have : IsEmpty (W j i) := net.isEmpty_of_not_adj fun h ↦ hnot h.symm
    have hB : net.B i j = 0 := by ext r c; exact IsEmpty.elim inferInstance c
    simp [hB]

/-- Admissibility of an additive quadratic Lyapunov function `V(x) = ∑_i x_iᵀ P_i x_i`
with symmetric positive-definite blocks `P_i`. -/
def AdmitsAdditiveLyapunovWith (net : DynamicalNetwork Ω X W)
    [Fintype Ω] [DecidableEq Ω] [∀ i, Fintype (X i)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] (P : ∀ i, Matrix (X i) (X i) ℝ) : Prop :=
  (∀ i, (P i).PosDef) ∧
    (-(net.closedLoopMatrixᵀ * Matrix.blockDiagonal' P +
        Matrix.blockDiagonal' P * net.closedLoopMatrix)).PosDef

@[grind =] theorem admitsAdditiveLyapunovWith_iff (net : DynamicalNetwork Ω X W)
    [Fintype Ω] [DecidableEq Ω] [∀ i, Fintype (X i)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] (P : ∀ i, Matrix (X i) (X i) ℝ) :
    net.AdmitsAdditiveLyapunovWith P ↔ (∀ i, (P i).PosDef) ∧
      (-(net.closedLoopMatrixᵀ * Matrix.blockDiagonal' P +
          Matrix.blockDiagonal' P * net.closedLoopMatrix)).PosDef := Iff.rfl

theorem admitsAdditiveLyapunovWith_iff_quadratic (net : DynamicalNetwork Ω X W)
    [Fintype Ω] [DecidableEq Ω] [∀ i, Fintype (X i)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] (P : ∀ i, Matrix (X i) (X i) ℝ) :
    net.AdmitsAdditiveLyapunovWith P ↔
      AdmitsQuadraticLyapunov net.closedLoopMatrix (Matrix.blockDiagonal' P) := by
  rw [admitsAdditiveLyapunovWith_iff, admitsQuadraticLyapunov_iff, posDef_blockDiagonal'_iff]

theorem AdmitsAdditiveLyapunovWith.admitsQuadraticLyapunov (net : DynamicalNetwork Ω X W)
    [Fintype Ω] [DecidableEq Ω] [∀ i, Fintype (X i)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] {P : ∀ i, Matrix (X i) (X i) ℝ}
    (h : net.AdmitsAdditiveLyapunovWith P) :
    AdmitsQuadraticLyapunov net.closedLoopMatrix (Matrix.blockDiagonal' P) :=
  (net.admitsAdditiveLyapunovWith_iff_quadratic P).1 h

/-- Existence of an additive quadratic Lyapunov function for the dynamical network. -/
def AdmitsAdditiveLyapunov (net : DynamicalNetwork Ω X W)
    [Fintype Ω] [DecidableEq Ω] [∀ i, Fintype (X i)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] : Prop :=
  ∃ P, net.AdmitsAdditiveLyapunovWith P

@[grind =] theorem admitsAdditiveLyapunov_iff (net : DynamicalNetwork Ω X W)
    [Fintype Ω] [DecidableEq Ω] [∀ i, Fintype (X i)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] :
    net.AdmitsAdditiveLyapunov ↔ ∃ P, net.AdmitsAdditiveLyapunovWith P := Iff.rfl

/-- Local node LTI subsystem `G_i` with block-diagonal feed-through `diag(D_{ij})_{j ∈ 𝒩_i}`. -/
def nodeLTI (net : DynamicalNetwork Ω X W) [DecidableEq Ω] (i : Ω) :
    LTISystem (X i) (Σ j : {j // net.undirectedGraph.Adj i j}, W j.1 i)
      (Σ j : {j // net.undirectedGraph.Adj i j}, W i j.1) where
  A := net.A i
  B a p := net.B i p.1.1 a p.2
  C p a := net.C i p.1.1 p.2 a
  D := Matrix.blockDiagonal' fun j : {j // net.undirectedGraph.Adj i j} ↦ net.D i j.1

@[simp] theorem nodeLTI_A (net : DynamicalNetwork Ω X W) [DecidableEq Ω] (i : Ω) :
    (net.nodeLTI i).A = net.A i := by rfl

@[simp] theorem nodeLTI_B_apply (net : DynamicalNetwork Ω X W) [DecidableEq Ω] (i : Ω)
    (a : X i) (p : Σ j : {j // net.undirectedGraph.Adj i j}, W j.1 i) :
    (net.nodeLTI i).B a p = net.B i p.1.1 a p.2 := by rfl

@[simp] theorem nodeLTI_C_apply (net : DynamicalNetwork Ω X W) [DecidableEq Ω] (i : Ω)
    (p : Σ j : {j // net.undirectedGraph.Adj i j}, W i j.1) (a : X i) :
    (net.nodeLTI i).C p a = net.C i p.1.1 p.2 a := by rfl

theorem nodeLTI_D_def (net : DynamicalNetwork Ω X W) [DecidableEq Ω] (i : Ω) :
    (net.nodeLTI i).D =
      Matrix.blockDiagonal' fun j : {j // net.undirectedGraph.Adj i j} ↦ net.D i j.1 := by rfl

/-- Sum of edge quadratic supplies `∑_{j ∈ 𝒩_i} s_{ij}(v_{ij}, w_{ij})` incident to node `i`. -/
def sumEdgeSupply (net : DynamicalNetwork Ω X W) [DecidableEq Ω] (i : Ω)
    (s : ∀ a b, QuadraticSupply (W b a) (W a b)) :
    QuadraticSupply (Σ j : {j // net.undirectedGraph.Adj i j}, W j.1 i)
      (Σ j : {j // net.undirectedGraph.Adj i j}, W i j.1) :=
  QuadraticSupply.sigmaDirectSum fun j : {j // net.undirectedGraph.Adj i j} ↦ s i j.1

@[simp] theorem sumEdgeSupply_eval (net : DynamicalNetwork Ω X W) [Fintype Ω] [DecidableEq Ω]
    [DecidableRel net.undirectedGraph.Adj] [∀ a b, Fintype (W a b)]
    (i : Ω) (s : ∀ a b, QuadraticSupply (W b a) (W a b))
    (v : (Σ j : {j // net.undirectedGraph.Adj i j}, W j.1 i) → ℝ)
    (w : (Σ j : {j // net.undirectedGraph.Adj i j}, W i j.1) → ℝ) :
    (net.sumEdgeSupply i s).eval v w =
      ∑ j : {j // net.undirectedGraph.Adj i j},
        (s i j.1).eval (fun a ↦ v ⟨j, a⟩) (fun a ↦ w ⟨j, a⟩) :=
  QuadraticSupply.sigmaDirectSum_eval _ v w

private lemma nodeLTI_mulVec_helpers (net : DynamicalNetwork Ω X W) [Fintype Ω]
    [DecidableEq Ω] [DecidableRel net.undirectedGraph.Adj] [∀ i, Fintype (X i)]
    [∀ a b, Fintype (W a b)] (i : Ω) :
    (∀ v : (Σ j : {j // net.undirectedGraph.Adj i j}, W j.1 i) → ℝ,
      (net.nodeLTI i).B *ᵥ v = ∑ j, net.B i j.1 *ᵥ (fun a ↦ v ⟨j, a⟩)) ∧
    (∀ (x : X i → ℝ) (v : (Σ j : {j // net.undirectedGraph.Adj i j}, W j.1 i) → ℝ)
      (j : {j // net.undirectedGraph.Adj i j}),
      (fun a ↦ ((net.nodeLTI i).C *ᵥ x + (net.nodeLTI i).D *ᵥ v) ⟨j, a⟩) =
        net.C i j.1 *ᵥ x + net.D i j.1 *ᵥ (fun a ↦ v ⟨j, a⟩)) := by
  refine ⟨fun _ ↦ by
      ext a; simp [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma],
    fun _ _ _ ↦ by
      ext a
      rw [Pi.add_apply, nodeLTI_D_def, blockDiagonal'_mulVec_apply]
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, nodeLTI_C_apply]⟩

theorem isStrictlyDissipative_nodeLTI_iff (net : DynamicalNetwork Ω X W) [Fintype Ω]
    [DecidableEq Ω] [DecidableRel net.undirectedGraph.Adj] [∀ i, Fintype (X i)]
    [∀ a b, Fintype (W a b)]
    (i : Ω) (s : ∀ a b, QuadraticSupply (W b a) (W a b)) (P : Matrix (X i) (X i) ℝ) :
    (net.nodeLTI i).IsStrictlyDissipative (net.sumEdgeSupply i s) P ↔ P.IsSymm ∧
      ∀ (x : X i → ℝ) (v : ∀ j : {j // net.undirectedGraph.Adj i j}, W j.1 i → ℝ),
        (x ≠ 0 ∨ ∃ j, v j ≠ 0) →
        2 * (x ⬝ᵥ (P *ᵥ (net.A i *ᵥ x + ∑ j, net.B i j.1 *ᵥ v j))) <
          ∑ j, (s i j.1).eval (v j) (net.C i j.1 *ᵥ x + net.D i j.1 *ᵥ v j) := by
  rw [LTISystem.isStrictlyDissipative_iff]
  obtain ⟨hBv, hCD⟩ := nodeLTI_mulVec_helpers net i
  refine and_congr_right fun _ ↦ ⟨fun h x v hxv ↦ ?_, fun h x v' hxv' ↦ ?_⟩
  · let v' : (Σ j : {j // net.undirectedGraph.Adj i j}, W j.1 i) → ℝ := fun p ↦ v p.1 p.2
    have hlt := h x v' (hxv.elim Or.inl fun ⟨j, hj⟩ ↦
      Or.inr fun hv0 ↦ hj (by ext a; exact congrFun hv0 ⟨j, a⟩))
    rw [nodeLTI_A, hBv v', sumEdgeSupply_eval] at hlt; simpa only [hCD x v'] using hlt
  · have hne : x ≠ 0 ∨ ∃ j, (fun a ↦ v' ⟨j, a⟩) ≠ 0 :=
      hxv'.elim Or.inl fun hv ↦ Or.inr (by
        by_contra hall; push Not at hall; exact hv (by ext ⟨j, a⟩; exact congrFun (hall j) a))
    rw [nodeLTI_A, hBv v', sumEdgeSupply_eval]
    simpa only [hCD x v'] using h x (fun j a ↦ v' ⟨j, a⟩) hne

end DynamicalNetwork

/-! ### 2. Graph Separation Lemmas -/

section GraphLemmas

/-- If `{u, v}` belongs to a cycle `c` in a simple graph `G`, then deleting `{u, v}` does not
disconnect `u` from `v`. -/
theorem cycle_edge_not_separating {Ω : Type*} {G : SimpleGraph Ω} {u v : Ω}
    {c : G.Walk u u} (hc : c.IsCycle) (he : s(u, v) ∈ c.edges) :
    (G.deleteEdges {s(u, v)}).Reachable u v := by
  have hnb : ¬ G.IsBridge s(u, v) := by
    rw [SimpleGraph.isBridge_iff_forall_cycle_notMem (c.edges_subset_edgeSet he)]
    push Not; exact ⟨u, c, hc, he⟩
  rwa [SimpleGraph.isBridge_iff, not_not] at hnb

/-- Acyclic bridge-partition lemma: deleting an edge `{u, v}` of an acyclic finite simple graph
`G` splits `Ω` into `S₁` and `S₁ᶜ` with `{u, v}` as the unique crossing edge and strictly fewer
edges on both sides. -/
theorem acyclic_bridge_partition {Ω : Type*} [Finite Ω] {G : SimpleGraph Ω}
    (hacyc : G.IsAcyclic) {u v : Ω} (hadj : G.Adj u v) :
    let S₁ : Set Ω := {k | (G.deleteEdges {s(u, v)}).Reachable u k}
    u ∈ S₁ ∧ v ∉ S₁ ∧
      (∀ a b, G.Adj a b → a ∈ S₁ → b ∉ S₁ → a = u ∧ b = v) ∧
      (∀ a b, G.Adj a b → a ∉ S₁ → b ∈ S₁ → a = v ∧ b = u) ∧
      (G.induce S₁).IsAcyclic ∧ (G.induce S₁ᶜ).IsAcyclic ∧
      (G.induce S₁).edgeSet.ncard < G.edgeSet.ncard ∧
      (G.induce S₁ᶜ).edgeSet.ncard < G.edgeSet.ncard := by
  classical
  intro S₁
  have hu : u ∈ S₁ := SimpleGraph.Reachable.refl u
  have hv : v ∉ S₁ :=
    SimpleGraph.isBridge_iff.1 ((SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hacyc) hadj)
  have hcross : ∀ a b, G.Adj a b → a ∈ S₁ → b ∉ S₁ → a = u ∧ b = v := fun a b hab ha hb ↦
    if he : s(a, b) = s(u, v) then
      (Sym2.eq_iff.1 he).elim id fun ⟨rfl, rfl⟩ ↦ absurd ha hv
    else absurd (ha.trans ((SimpleGraph.deleteEdges_adj).2 ⟨hab, he⟩).reachable) hb
  have hcard_lt (T : Set Ω) (hT : ¬ (u ∈ T ∧ v ∈ T)) :
      (G.induce T).edgeSet.ncard < G.edgeSet.ncard := by
    let f : Sym2 T → Sym2 Ω := Sym2.map Subtype.val
    have hsub : f '' (G.induce T).edgeSet ⊂ G.edgeSet := ⟨?_, fun heq ↦ ?_⟩
    · rw [← Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
      exact Set.ncard_lt_ncard hsub (Set.toFinite _)
    · rintro _ ⟨e, he, rfl⟩; induction e using Sym2.ind with | _ a b => exact he
    · rcases heq (G.mem_edgeSet.2 hadj) with ⟨e, _, hfe⟩
      induction e using Sym2.ind with | _ a b =>
        rcases Sym2.eq_iff.1 hfe with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact hT ⟨ha ▸ a.2, hb ▸ b.2⟩
        · exact hT ⟨hb ▸ b.2, ha ▸ a.2⟩
  exact ⟨hu, hv, hcross, fun a b hab ha hb ↦ ⟨(hcross b a hab.symm hb ha).2,
    (hcross b a hab.symm hb ha).1⟩, hacyc.induce S₁, hacyc.induce S₁ᶜ,
    hcard_lt S₁ (fun h ↦ hv h.2), hcard_lt S₁ᶜ (fun h ↦ h.1 hu)⟩

end GraphLemmas

/-! ### 3. Open Dynamical Networks (`OpenDynamicalNetwork`) -/

/-- A dynamical network equipped at each node `i` with exogenous input `d_i : D_ext i → ℝ` and
exogenous output `z_i : Z_ext i → ℝ` (with zero feed-through between `d_i`/`z_i` and `v`/`w`). -/
structure OpenDynamicalNetwork (Ω : Type*) (X : Ω → Type*) (W : Ω → Ω → Type*)
    (D_ext : Ω → Type*) (Z_ext : Ω → Type*) extends DynamicalNetwork Ω X W where
  /-- Exogenous input matrix `E_i` mapping `d_i` into node `i`'s state derivative. -/
  E_ext : ∀ i, Matrix (X i) (D_ext i) ℝ
  /-- Exogenous output matrix `F_i` mapping node `i`'s state into `z_i`. -/
  F_ext : ∀ i, Matrix (Z_ext i) (X i) ℝ
  /-- Exogenous direct feed-through matrix `L_i` from `d_i` to `z_i`. -/
  L_ext : ∀ i, Matrix (Z_ext i) (D_ext i) ℝ

/-- Embed an autonomous `DynamicalNetwork` as an `OpenDynamicalNetwork` with trivial exogenous
ports `Fin 0`. -/
abbrev DynamicalNetwork.toOpen {Ω : Type*} {X : Ω → Type*} {W : Ω → Ω → Type*}
    (net : DynamicalNetwork Ω X W) : OpenDynamicalNetwork Ω X W (fun _ ↦ Fin 0) (fun _ ↦ Fin 0) :=
  { net with E_ext := fun _ ↦ 0, F_ext := fun _ ↦ 0, L_ext := fun _ ↦ 0 }

namespace OpenDynamicalNetwork

variable {Ω : Type*} {X : Ω → Type*} {W : Ω → Ω → Type*}
variable {D_ext : Ω → Type*} {Z_ext : Ω → Type*}

/-- Closed-loop `LTISystem` mapping global exogenous inputs `(d_i)` to outputs `(z_i)`. -/
noncomputable def closedLoopLTI (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    [Fintype Ω] [DecidableEq Ω] [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)] :
    LTISystem (Σ i, X i) (Σ i, D_ext i) (Σ i, Z_ext i) :=
  ⟨net.closedLoopMatrix, Matrix.blockDiagonal' net.E_ext,
   Matrix.blockDiagonal' net.F_ext, Matrix.blockDiagonal' net.L_ext⟩

@[simp] theorem closedLoopLTI_A (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    [Fintype Ω] [DecidableEq Ω] [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)] :
    net.closedLoopLTI.A = net.closedLoopMatrix := by rfl

@[simp] theorem closedLoopLTI_B (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    [Fintype Ω] [DecidableEq Ω] [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)] :
    net.closedLoopLTI.B = Matrix.blockDiagonal' net.E_ext := by rfl

@[simp] theorem closedLoopLTI_C (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    [Fintype Ω] [DecidableEq Ω] [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)] :
    net.closedLoopLTI.C = Matrix.blockDiagonal' net.F_ext := by rfl

@[simp] theorem closedLoopLTI_D (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    [Fintype Ω] [DecidableEq Ω] [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)] :
    net.closedLoopLTI.D = Matrix.blockDiagonal' net.L_ext := by rfl

/-- Additive exogenous quadratic supply `∑_i s_{ext,i}(d_i, z_i)`. -/
def totalExtSupply (_net : OpenDynamicalNetwork Ω X W D_ext Z_ext) [DecidableEq Ω]
    (s_ext : ∀ i, QuadraticSupply (D_ext i) (Z_ext i)) :
    QuadraticSupply (Σ i, D_ext i) (Σ i, Z_ext i) :=
  QuadraticSupply.sigmaDirectSum s_ext

theorem totalExtSupply_def (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) [DecidableEq Ω]
    (s_ext : ∀ i, QuadraticSupply (D_ext i) (Z_ext i)) :
    net.totalExtSupply s_ext = QuadraticSupply.sigmaDirectSum s_ext := by rfl

@[simp] theorem totalExtSupply_eval (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) [Fintype Ω]
    [DecidableEq Ω] [∀ i, Fintype (D_ext i)] [∀ i, Fintype (Z_ext i)]
    (s_ext : ∀ i, QuadraticSupply (D_ext i) (Z_ext i))
    (d : (Σ i, D_ext i) → ℝ) (z : (Σ i, Z_ext i) → ℝ) :
    (net.totalExtSupply s_ext).eval d z =
      ∑ i : Ω, (s_ext i).eval (fun a ↦ d ⟨i, a⟩) (fun a ↦ z ⟨i, a⟩) :=
  QuadraticSupply.sigmaDirectSum_eval s_ext d z

/-- Local open two-port subsystem at node `i`. -/
def nodeOpenTwoPort (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) [DecidableEq Ω] (i : Ω) :
    TwoPortLTI (X i) (Σ j : {j // net.undirectedGraph.Adj i j}, W j.1 i)
      (Σ j : {j // net.undirectedGraph.Adj i j}, W i j.1) (D_ext i) (Z_ext i) :=
  ⟨(net.nodeLTI i).A, (net.nodeLTI i).B, net.E_ext i, (net.nodeLTI i).C, (net.nodeLTI i).D,
   net.F_ext i, 0, net.L_ext i⟩

@[simp] theorem nodeOpenTwoPort_A (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    [DecidableEq Ω] (i : Ω) : (net.nodeOpenTwoPort i).A = net.A i := by rfl

@[simp] theorem nodeOpenTwoPort_B (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    [DecidableEq Ω] (i : Ω) : (net.nodeOpenTwoPort i).B = (net.nodeLTI i).B := by rfl

@[simp] theorem nodeOpenTwoPort_E (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    [DecidableEq Ω] (i : Ω) : (net.nodeOpenTwoPort i).E = net.E_ext i := by rfl

@[simp] theorem nodeOpenTwoPort_C (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    [DecidableEq Ω] (i : Ω) : (net.nodeOpenTwoPort i).C = (net.nodeLTI i).C := by rfl

@[simp] theorem nodeOpenTwoPort_D (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    [DecidableEq Ω] (i : Ω) : (net.nodeOpenTwoPort i).D = (net.nodeLTI i).D := by rfl

@[simp] theorem nodeOpenTwoPort_F (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    [DecidableEq Ω] (i : Ω) : (net.nodeOpenTwoPort i).F = net.F_ext i := by rfl

@[simp] theorem nodeOpenTwoPort_K (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    [DecidableEq Ω] (i : Ω) : (net.nodeOpenTwoPort i).K = 0 := by rfl

@[simp] theorem nodeOpenTwoPort_L (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    [DecidableEq Ω] (i : Ω) : (net.nodeOpenTwoPort i).L = net.L_ext i := by rfl

/-- Single-port `LTISystem` representation of the open subsystem at node `i`. -/
def nodeOpenLTI (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) [DecidableEq Ω] (i : Ω) :
    LTISystem (X i) ((Σ j : {j // net.undirectedGraph.Adj i j}, W j.1 i) ⊕ D_ext i)
      ((Σ j : {j // net.undirectedGraph.Adj i j}, W i j.1) ⊕ Z_ext i) :=
  (net.nodeOpenTwoPort i).toLTISystem

theorem nodeOpenLTI_def (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) [DecidableEq Ω] (i : Ω) :
    net.nodeOpenLTI i = (net.nodeOpenTwoPort i).toLTISystem := by rfl

@[simp] theorem nodeOpenLTI_A (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    [DecidableEq Ω] (i : Ω) : (net.nodeOpenLTI i).A = net.A i := by
  simp [nodeOpenLTI]

@[simp] theorem nodeOpenLTI_B (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    [DecidableEq Ω] (i : Ω) :
    (net.nodeOpenLTI i).B = Matrix.fromCols (net.nodeLTI i).B (net.E_ext i) := by
  simp [nodeOpenLTI]

@[simp] theorem nodeOpenLTI_C (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    [DecidableEq Ω] (i : Ω) :
    (net.nodeOpenLTI i).C = Matrix.fromRows (net.nodeLTI i).C (net.F_ext i) := by
  simp [nodeOpenLTI]

@[simp] theorem nodeOpenLTI_D (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    [DecidableEq Ω] (i : Ω) :
    (net.nodeOpenLTI i).D = Matrix.fromBlocks (net.nodeLTI i).D 0 0 (net.L_ext i) := by
  simp [nodeOpenLTI]

/-- Combined internal-plus-exogenous quadratic supply at node `i`. -/
def nodeOpenSupply (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) [DecidableEq Ω] (i : Ω)
    (s : ∀ a b, QuadraticSupply (W b a) (W a b))
    (s_ext : ∀ k, QuadraticSupply (D_ext k) (Z_ext k)) :
    QuadraticSupply ((Σ j : {j // net.undirectedGraph.Adj i j}, W j.1 i) ⊕ D_ext i)
      ((Σ j : {j // net.undirectedGraph.Adj i j}, W i j.1) ⊕ Z_ext i) :=
  (net.sumEdgeSupply i s).directSum (s_ext i)

theorem nodeOpenSupply_def (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) [DecidableEq Ω] (i : Ω)
    (s : ∀ a b, QuadraticSupply (W b a) (W a b))
    (s_ext : ∀ k, QuadraticSupply (D_ext k) (Z_ext k)) :
    net.nodeOpenSupply i s s_ext = (net.sumEdgeSupply i s).directSum (s_ext i) := by rfl

theorem isStrictlyDissipative_nodeOpenLTI_iff
    (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) [Fintype Ω] [DecidableEq Ω]
    [DecidableRel net.undirectedGraph.Adj] [∀ i, Fintype (X i)] [∀ a b, Fintype (W a b)]
    [∀ i, Fintype (D_ext i)] [∀ i, Fintype (Z_ext i)]
    (i : Ω) (s : ∀ a b, QuadraticSupply (W b a) (W a b))
    (s_ext : ∀ k, QuadraticSupply (D_ext k) (Z_ext k)) (P : Matrix (X i) (X i) ℝ) :
    (net.nodeOpenLTI i).IsStrictlyDissipative (net.nodeOpenSupply i s s_ext) P ↔ P.IsSymm ∧
      ∀ (x : X i → ℝ) (v : ∀ j : {j // net.undirectedGraph.Adj i j}, W j.1 i → ℝ)
        (d : D_ext i → ℝ),
        (x ≠ 0 ∨ (∃ j, v j ≠ 0) ∨ d ≠ 0) →
        2 * (x ⬝ᵥ (P *ᵥ (net.A i *ᵥ x + ∑ j, net.B i j.1 *ᵥ v j + net.E_ext i *ᵥ d))) <
          (∑ j, (s i j.1).eval (v j) (net.C i j.1 *ᵥ x + net.D i j.1 *ᵥ v j)) +
            (s_ext i).eval d (net.F_ext i *ᵥ x + net.L_ext i *ᵥ d) := by
  rw [nodeOpenLTI, nodeOpenSupply, TwoPortLTI.isStrictlyDissipative_toLTISystem_iff]
  obtain ⟨hBv, hCD⟩ := DynamicalNetwork.nodeLTI_mulVec_helpers net.toDynamicalNetwork i
  refine and_congr_right fun _ ↦ ⟨fun h x v d hne ↦ ?_, fun h x v' d hne' ↦ ?_⟩
  · let v' : (Σ j : {j // net.undirectedGraph.Adj i j}, W j.1 i) → ℝ := fun p ↦ v p.1 p.2
    have hlt := h x v' d (hne.elim Or.inl fun hvd ↦ hvd.elim
      (fun ⟨j, hj⟩ ↦ Or.inr (Or.inl fun hv0 ↦ hj (by ext a; exact congrFun hv0 ⟨j, a⟩)))
      (Or.inr ∘ Or.inr))
    simpa only [nodeOpenTwoPort, DynamicalNetwork.nodeLTI_A, hBv v',
      DynamicalNetwork.sumEdgeSupply_eval, hCD x v', Matrix.zero_mulVec, add_zero] using hlt
  · have hne : x ≠ 0 ∨ (∃ j, (fun a ↦ v' ⟨j, a⟩) ≠ 0) ∨ d ≠ 0 :=
      hne'.elim Or.inl fun hvd ↦ hvd.elim
        (fun hv ↦ Or.inr (Or.inl (by
          by_contra hall; push Not at hall; exact hv (by ext ⟨j, a⟩; exact congrFun (hall j) a))))
        (Or.inr ∘ Or.inr)
    simpa only [nodeOpenTwoPort, DynamicalNetwork.nodeLTI_A, hBv v',
      DynamicalNetwork.sumEdgeSupply_eval, hCD x v', Matrix.zero_mulVec, add_zero] using
      h x (fun j a ↦ v' ⟨j, a⟩) d hne

private lemma sum_subtype_filter {ι α : Type*} [Fintype ι] [AddCommMonoid α]
    (p : ι → Prop) [DecidablePred p] (f : ι → α) :
    (∑ j : {j // p j}, f j.1) = ∑ j ∈ Finset.univ.filter p, f j :=
  Finset.sum_bij (fun j _ ↦ j.1) (fun j _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.1 hj).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- Open-network sufficiency: interconnection-neutral node supplies imply global closed-loop
strict dissipativity with block-diagonal storage `blockDiagonal' P`. -/
theorem closedLoopLTI_strictlyDissipative_of_neutral_supplies
    (net : OpenDynamicalNetwork Ω X W D_ext Z_ext) [Fintype Ω] [DecidableEq Ω]
    [DecidableRel net.undirectedGraph.Adj] [∀ i, Fintype (X i)] [∀ a b, Fintype (W a b)]
    [∀ a b, DecidableEq (W a b)] [∀ i, Fintype (D_ext i)] [∀ i, Fintype (Z_ext i)]
    (hwp : net.IsWellPosed) {P : ∀ i, Matrix (X i) (X i) ℝ}
    {s : ∀ a b, QuadraticSupply (W b a) (W a b)}
    {s_ext : ∀ i, QuadraticSupply (D_ext i) (Z_ext i)}
    (hP : ∀ i, (P i).PosDef)
    (hdiss : ∀ i, (net.nodeOpenLTI i).IsStrictlyDissipative (net.nodeOpenSupply i s s_ext) (P i))
    (hneut : ∀ i j, net.undirectedGraph.Adj i j → (s i j).IsNeutral (s j i)) :
    net.closedLoopLTI.IsStrictlyDissipative (net.totalExtSupply s_ext)
      (Matrix.blockDiagonal' P) := by
  rw [LTISystem.isStrictlyDissipative_iff]
  refine ⟨Matrix.isHermitian_iff_isSymm.1 (posDef_blockDiagonal'_iff.2 hP).1, fun x d hxd ↦ ?_⟩
  have hcl := net.toDynamicalNetwork.closedLoopMatrix_mulVec hwp x
  let v : ∀ i j, W j i → ℝ := fun i j ↦ (1 - net.D j i * net.D i j)⁻¹ *ᵥ
    (net.C j i *ᵥ (fun a ↦ x ⟨j, a⟩) + net.D j i *ᵥ (net.C i j *ᵥ (fun a ↦ x ⟨i, a⟩)))
  let w : ∀ i j, W i j → ℝ := fun i j ↦ net.C i j *ᵥ (fun a ↦ x ⟨i, a⟩) + net.D i j *ᵥ v i j
  have hv_eq : ∀ i j, net.undirectedGraph.Adj i j → v i j = w j i := hcl.1
  have hxd_i : ∃ i₀, (fun a ↦ x ⟨i₀, a⟩) ≠ 0 ∨ (fun a ↦ d ⟨i₀, a⟩) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hxd.elim (fun hx ↦ hx (by ext ⟨i, a⟩; exact congrFun (hall i).1 a))
      (fun hd ↦ hd (by ext ⟨i, a⟩; exact congrFun (hall i).2 a))
  have hnode_lt (i : Ω) (hne : (fun a ↦ x ⟨i, a⟩) ≠ 0 ∨ (fun a ↦ d ⟨i, a⟩) ≠ 0) :
      2 * ((fun a ↦ x ⟨i, a⟩) ⬝ᵥ
        (P i *ᵥ (fun a ↦ (net.closedLoopLTI.A *ᵥ x + net.closedLoopLTI.B *ᵥ d) ⟨i, a⟩))) <
        (∑ j : {j // net.undirectedGraph.Adj i j}, (s i j.1).eval (v i j.1) (w i j.1)) +
          (s_ext i).eval (fun a ↦ d ⟨i, a⟩)
            (fun a ↦ (net.closedLoopLTI.C *ᵥ x + net.closedLoopLTI.D *ᵥ d) ⟨i, a⟩) := by
    have hdyn : (fun a ↦ (net.closedLoopLTI.A *ᵥ x + net.closedLoopLTI.B *ᵥ d) ⟨i, a⟩) =
        net.A i *ᵥ (fun b ↦ x ⟨i, b⟩) +
          (∑ j : {j // net.undirectedGraph.Adj i j}, net.B i j.1 *ᵥ v i j.1) +
          net.E_ext i *ᵥ (fun a ↦ d ⟨i, a⟩) := by
      ext a
      simp only [closedLoopLTI_A, closedLoopLTI_B, Pi.add_apply, blockDiagonal'_mulVec_apply,
        hcl.2 i a, add_assoc]
      congr 2
      have hsum := sum_subtype_filter (net.undirectedGraph.Adj i) (fun j ↦ (net.B i j *ᵥ v i j) a)
      simp only [Finset.sum_apply] at hsum ⊢; exact hsum.symm
    have hout : (fun a ↦ (net.closedLoopLTI.C *ᵥ x + net.closedLoopLTI.D *ᵥ d) ⟨i, a⟩) =
        net.F_ext i *ᵥ (fun a ↦ x ⟨i, a⟩) + net.L_ext i *ᵥ (fun a ↦ d ⟨i, a⟩) := by
      ext a; simp [blockDiagonal'_mulVec_apply]
    rw [hdyn, hout]
    exact ((net.isStrictlyDissipative_nodeOpenLTI_iff i s s_ext (P i)).1 (hdiss i)).2
      (fun a ↦ x ⟨i, a⟩) (fun j ↦ v i j.1) (fun a ↦ d ⟨i, a⟩)
      (hne.elim Or.inl (Or.inr ∘ Or.inr))
  have hnode_le (i : Ω) :
      2 * ((fun a ↦ x ⟨i, a⟩) ⬝ᵥ
        (P i *ᵥ (fun a ↦ (net.closedLoopLTI.A *ᵥ x + net.closedLoopLTI.B *ᵥ d) ⟨i, a⟩))) ≤
        (∑ j : {j // net.undirectedGraph.Adj i j}, (s i j.1).eval (v i j.1) (w i j.1)) +
          (s_ext i).eval (fun a ↦ d ⟨i, a⟩)
            (fun a ↦ (net.closedLoopLTI.C *ᵥ x + net.closedLoopLTI.D *ᵥ d) ⟨i, a⟩) := by
    by_cases hne : (fun a ↦ x ⟨i, a⟩) ≠ 0 ∨ (fun a ↦ d ⟨i, a⟩) ≠ 0
    · exact (hnode_lt i hne).le
    · push Not at hne; rcases hne with ⟨hxi, hdi⟩
      have hlhs : 2 * ((fun a ↦ x ⟨i, a⟩) ⬝ᵥ
          (P i *ᵥ
            (fun a ↦ (net.closedLoopLTI.A *ᵥ x + net.closedLoopLTI.B *ᵥ d) ⟨i, a⟩))) = 0 := by
        simp [hxi]
      have hext0 : (s_ext i).eval (fun a ↦ d ⟨i, a⟩)
          (fun a ↦ (net.closedLoopLTI.C *ᵥ x + net.closedLoopLTI.D *ᵥ d) ⟨i, a⟩) = 0 := by
        simp [hdi, blockDiagonal'_mulVec_apply, hxi]
      rw [hlhs, hext0, add_zero]
      by_cases hex : ∃ j : {j // net.undirectedGraph.Adj i j}, v i j.1 ≠ 0
      · have hle := (((net.isStrictlyDissipative_nodeOpenLTI_iff i s s_ext (P i)).1 (hdiss i)).2
          (fun a ↦ x ⟨i, a⟩) (fun j ↦ v i j.1) (fun a ↦ d ⟨i, a⟩) (Or.inr (Or.inl hex))).le
        have hw : ∀ j, w i j = net.D i j *ᵥ v i j := fun j ↦ by simp [w, hxi]
        simp only [hxi, hdi, Matrix.mulVec_zero, zero_add, add_zero, dotProduct_zero,
          QuadraticSupply.eval_zero_left] at hle
        simpa [hw] using hle
      · push Not at hex
        exact le_of_eq (Finset.sum_eq_zero fun j _ ↦ by simp [w, hxi, hex j]).symm
  rcases hxd_i with ⟨i₀, hi₀⟩
  have hsum_lt :=
    Finset.sum_lt_sum (fun i _ ↦ hnode_le i) ⟨i₀, Finset.mem_univ i₀, hnode_lt i₀ hi₀⟩
  have hsum_zero :
      ∑ i : Ω, ∑ j : {j // net.undirectedGraph.Adj i j},
        (s i j.1).eval (v i j.1) (w i j.1) = 0 := by
    let f : Ω → Ω → ℝ := fun i j ↦
      if net.undirectedGraph.Adj i j then (s i j).eval (v i j) (w i j) else 0
    have hrew : ∑ i : Ω, ∑ j : {j // net.undirectedGraph.Adj i j},
        (s i j.1).eval (v i j.1) (w i j.1) = ∑ i : Ω, ∑ j : Ω, f i j :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [sum_subtype_filter (net.undirectedGraph.Adj i) (fun j ↦ (s i j).eval (v i j) (w i j))]
        simp [f, Finset.sum_ite]
    have hpair : ∀ i j, f i j + f j i = 0 := fun i j ↦
      if hadj : net.undirectedGraph.Adj i j then by
        simp only [f, hadj, hadj.symm, ↓reduceIte, hv_eq j i hadj.symm, hv_eq i j hadj]
        exact (QuadraticSupply.isNeutral_iff.1 (hneut i j hadj)) (w j i) (w i j)
      else by
        have hadj' : ¬ net.undirectedGraph.Adj j i := fun h ↦ hadj h.symm
        simp only [f, hadj, hadj', ↓reduceIte, add_zero]
    have hdbl : (∑ i : Ω, ∑ j : Ω, f i j) + (∑ i : Ω, ∑ j : Ω, f i j) = 0 := by
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun j _ ↦ hpair i j
    rw [hrew]; linarith
  rw [← Finset.mul_sum, ← dotProduct_blockDiagonal'_mulVec, Finset.sum_add_distrib,
    hsum_zero, zero_add, ← totalExtSupply_eval] at hsum_lt
  exact hsum_lt

theorem isStrictlyDissipative_toOpen_closedLoopLTI_iff (net : DynamicalNetwork Ω X W)
    [Fintype Ω] [DecidableEq Ω] [∀ i, Fintype (X i)] [∀ i j, Fintype (W i j)]
    [∀ i j, DecidableEq (W i j)] {P : ∀ i, Matrix (X i) (X i) ℝ} (hP : ∀ i, (P i).PosDef) :
    net.toOpen.closedLoopLTI.IsStrictlyDissipative
        (net.toOpen.totalExtSupply fun _ ↦ QuadraticSupply.zero) (Matrix.blockDiagonal' P) ↔
      net.AdmitsAdditiveLyapunovWith P := by
  rw [LTISystem.isStrictlyDissipative_iff,
    DynamicalNetwork.admitsAdditiveLyapunovWith_iff_quadratic,
    admitsQuadraticLyapunov_iff_forall_dot_lt_zero, posDef_blockDiagonal'_iff]
  refine ⟨fun ⟨_, hlt⟩ ↦ ⟨hP, fun x hx ↦ by simpa using hlt x 0 (Or.inl hx)⟩,
    fun ⟨_, hdot⟩ ↦ ⟨Matrix.isHermitian_iff_isSymm.1 (posDef_blockDiagonal'_iff.2 hP).1,
      fun x d hxd ↦ ?_⟩⟩
  have hd0 : d = 0 := by ext ⟨i, a⟩; exact Fin.elim0 a
  subst hd0; exact hxd.elim (fun hx ↦ by simpa using hdot x hx) (fun h0 ↦ absurd rfl h0)

theorem isStrictlyDissipative_toOpen_nodeOpenLTI_iff (net : DynamicalNetwork Ω X W)
    [Fintype Ω] [DecidableEq Ω] [DecidableRel net.undirectedGraph.Adj] [∀ i, Fintype (X i)]
    [∀ a b, Fintype (W a b)]
    (i : Ω) (s : ∀ a b, QuadraticSupply (W b a) (W a b)) (P : Matrix (X i) (X i) ℝ) :
    (net.toOpen.nodeOpenLTI i).IsStrictlyDissipative
        (net.toOpen.nodeOpenSupply i s fun _ ↦ QuadraticSupply.zero) P ↔
      (net.nodeLTI i).IsStrictlyDissipative (net.sumEdgeSupply i s) P := by
  rw [isStrictlyDissipative_nodeOpenLTI_iff, DynamicalNetwork.isStrictlyDissipative_nodeLTI_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x v hxv ↦ ?_, fun h x v d hne ↦ ?_⟩
  · simpa [DynamicalNetwork.toOpen] using
      h x v 0 (hxv.elim Or.inl fun hv ↦ Or.inr (Or.inl hv))
  · have hd0 : d = 0 := by ext a; exact Fin.elim0 a
    subst hd0; rcases hne with hx | hv | h0
    · simpa [DynamicalNetwork.toOpen] using h x v (Or.inl hx)
    · simpa [DynamicalNetwork.toOpen] using h x v (Or.inr hv)
    · exact absurd rfl h0

/-- Sufficiency direction for additive Lyapunov functions: interconnection-neutral edge supplies
and local strict dissipativity yield an additive quadratic Lyapunov function
`V(x) = ∑_i x_iᵀ P_i x_i`. -/
theorem DynamicalNetwork.admitsAdditiveLyapunovWith_of_neutral_supplies
    (net : DynamicalNetwork Ω X W) [Fintype Ω] [DecidableEq Ω]
    [DecidableRel net.undirectedGraph.Adj] [∀ i, Fintype (X i)] [∀ a b, Fintype (W a b)]
    [∀ a b, DecidableEq (W a b)] (hwp : net.IsWellPosed) {P : ∀ i, Matrix (X i) (X i) ℝ}
    {s : ∀ a b, QuadraticSupply (W b a) (W a b)}
    (hP : ∀ i, (P i).PosDef)
    (hdiss : ∀ i, (net.nodeLTI i).IsStrictlyDissipative (net.sumEdgeSupply i s) (P i))
    (hneut : ∀ i j, net.undirectedGraph.Adj i j → (s i j).IsNeutral (s j i)) :
    net.AdmitsAdditiveLyapunovWith P :=
  (isStrictlyDissipative_toOpen_closedLoopLTI_iff net hP).1 <|
    closedLoopLTI_strictlyDissipative_of_neutral_supplies net.toOpen hwp hP
      (fun i ↦ (isStrictlyDissipative_toOpen_nodeOpenLTI_iff net i s (P i)).2 (hdiss i)) hneut

end OpenDynamicalNetwork

end Papers.arxiv_1905_05854

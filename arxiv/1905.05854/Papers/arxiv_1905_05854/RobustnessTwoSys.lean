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
public import Papers.arxiv_1905_05854.PrelimsAndAppendix
public import Papers.arxiv_1905_05854.TwoSystems
import Papers.arxiv_1905_05854.TwoSystemsRank
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Link-Disconnection Stability Robustness and Sign-Definite Two-System Separation

This module formalizes the isolated-link stability robustness result and the sign-definite
(output-nonpositive) two-system dissipativity separation theorems for algebraic-loop-free
interconnections from Andrej Jokić and Ivica Nakić, *On Structured Lyapunov Functions and
Dissipativity in Interconnected LTI Systems* (`arXiv:1905.05854v1`), under standard Lean axioms:

1. **Link-scaling feedback family and isolated-link stability robustness**:
   - `linkFeedback`, `linkFeedbackSet`, `linkFeedbackSet_nonempty`, `isCompact_linkFeedbackSet`:
     the compact family `H(α) = [[0, α I], [α I, 0]]` for `α ∈ [0, 1]` interpolating between
     link disconnection (`α = 0`) and full interconnection (`α = 1`).
   - `linkFeedback_neutral_multiplier_eq`, `linkFeedback_multiplierNonnegOn`, `lemma_robust_link`:
     if an arbitrary LTI system `G` is strictly dissipative with respect to an additive pair of
     interconnection-neutral, output-nonpositive quadratic supply functions `s_A`, `s_B` and a
     positive definite storage matrix `P`, then `G` is robustly exponentially stable across the
     entire link-scaling interval `α ∈ [0, 1]` with common Lyapunov matrix `P` (in particular,
     both the open-link matrix `G.A` and every scaled feedback matrix are Hurwitz stable).
2. **Sign-definite two-system separation without algebraic loops**:
   - `twoSysPlant_feedbackLTI_linkFeedback`, `exists_posSemidef_R_multiplier_of_zeroDKL`:
     combines coupling-gain scaling with the full-block performance S-procedure on
     `linkFeedbackSet` to produce a full-block multiplier with positive semidefinite output
     block `R`.
   - `proposition_robust_open_fullRank`, `proposition_robust_open`: for two open two-port LTI
     systems with `Dᵢ = 0`, `Kᵢ = 0`, `Lᵢ = 0` (and arbitrary output matrices `C₁`, `C₂`),
     strict dissipativity of `interconnectTwo G₁ G₂` with additive supply and additive storage
     yields interconnection-neutral, output-nonpositive local supply functions `s₁_int`, `s₂_int`
     making each subsystem strictly dissipative.
   - `neg_sub_schur_proj_posSemidef`, `proposition_robust_auto`: the direct Schur-projection
     negative semidefiniteness inequality and the corresponding autonomous two-system separation
     theorem with `D₁ = 0`, `D₂ = 0` and arbitrary `C₁`, `C₂`.
-/

public section

open Matrix

namespace Papers.arxiv_1905_05854

/-! ### 1. Private Matrix and Quadratic-Form Helpers -/

private lemma sum_elim_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (a c : α → ℝ) (b d : β → ℝ) :
    Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma fromBlocks_mulVec_elim {m₁ m₂ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₁ n₂ ℝ) (C : Matrix m₂ n₁ ℝ) (D : Matrix m₂ n₂ ℝ)
    (x : n₁ → ℝ) (y : n₂ → ℝ) :
    Matrix.fromBlocks A B C D *ᵥ Sum.elim x y =
      Sum.elim (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) := by
  simp [Matrix.fromBlocks_mulVec]

private lemma fromBlocks_posSemidef_diag {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  let _ : Fintype m := Fintype.ofFinite m
  let _ : Fintype n := Fintype.ofFinite n
  have hAsym : A.IsSymm := Matrix.isHermitian_iff_isSymm.1 hA.1
  have hBsym : B.IsSymm := Matrix.isHermitian_iff_isSymm.1 hB.1
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · simp [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.fromBlocks_transpose,
      hAsym.eq, hBsym.eq]
  · have hv : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by
      ext i; cases i <;> rfl
    rw [← hv]
    simp only [star_trivial, fromBlocks_mulVec_elim, Matrix.zero_mulVec, add_zero, zero_add,
      sum_elim_dotProduct]
    have h1 : 0 ≤ (v ∘ Sum.inl) ⬝ᵥ (A *ᵥ (v ∘ Sum.inl)) := by
      simpa [star_trivial] using hA.dotProduct_mulVec_nonneg (v ∘ Sum.inl)
    have h2 : 0 ≤ (v ∘ Sum.inr) ⬝ᵥ (B *ᵥ (v ∘ Sum.inr)) := by
      simpa [star_trivial] using hB.dotProduct_mulVec_nonneg (v ∘ Sum.inr)
    exact add_nonneg h1 h2

private lemma isSymm_fromBlocks_diag_left {m n : Type*} {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (h : (Matrix.fromBlocks A 0 0 B).IsSymm) : A.IsSymm := by
  ext i j
  simpa [Matrix.transpose_apply] using congrFun (congrFun h.eq (Sum.inl i)) (Sum.inl j)

private lemma isSymm_fromBlocks_diag_right {m n : Type*} {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (h : (Matrix.fromBlocks A 0 0 B).IsSymm) : B.IsSymm := by
  ext i j
  simpa [Matrix.transpose_apply] using congrFun (congrFun h.eq (Sum.inr i)) (Sum.inr j)

private lemma fromRows_zero_one_conj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Q : Matrix m m ℝ) (S : Matrix m n ℝ) (R : Matrix n n ℝ) :
    (Matrix.fromRows (0 : Matrix m n ℝ) 1)ᵀ * Matrix.fromBlocks Q S Sᵀ R *
      Matrix.fromRows (0 : Matrix m n ℝ) 1 = R := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
    Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.one_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_add,
    ite_mul, one_mul, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma feedbackMatrix_zero {ι_x ι_v ι_w : Type*} [Fintype ι_v] [Fintype ι_w]
    [DecidableEq ι_w] (G : LTISystem ι_x ι_v ι_w) :
    G.feedbackMatrix 0 = G.A := by
  rw [LTISystem.feedbackMatrix_def]
  simp

private lemma stabLMIb_neg_supply {ι_x ι_v ι_w : Type*} [Fintype ι_x] [Fintype ι_v] [Fintype ι_w]
    [DecidableEq ι_x] [DecidableEq ι_v]
    (G : LTISystem ι_x ι_v ι_w) (s : QuadraticSupply ι_v ι_w) (P : Matrix ι_x ι_x ℝ) :
    G.stabLMIb P (-s.Q) (-s.S) (-s.R) = G.dissipativityLMI s P := by
  rw [G.stabLMIb_def, G.dissipativityLMI_def, s.toBlockMatrix_def]
  have hneg : Matrix.fromBlocks (-s.Q) (-s.S) (-s.S)ᵀ (-s.R) =
      -Matrix.fromBlocks s.Q s.S s.Sᵀ s.R := by
    rw [Matrix.transpose_neg, Matrix.fromBlocks_neg]
  rw [hneg, Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]

/-! ### 2. Link-Scaling Feedback Family and Isolated-Link Robustness -/

section LinkFeedback

variable {ι_p ι_q : Type*} [DecidableEq ι_p] [DecidableEq ι_q]

/-- Link-scaling feedback matrix `H(α) = [[0, α I], [α I, 0]]` enforcing the scaled
interconnection `v_A = α w_B` and `v_B = α w_A`. -/
def linkFeedback (α : ℝ) : Matrix (ι_p ⊕ ι_q) (ι_q ⊕ ι_p) ℝ :=
  Matrix.fromBlocks 0 (α • (1 : Matrix ι_p ι_p ℝ)) (α • (1 : Matrix ι_q ι_q ℝ)) 0

theorem linkFeedback_def (α : ℝ) :
    linkFeedback (ι_p := ι_p) (ι_q := ι_q) α =
      Matrix.fromBlocks 0 (α • (1 : Matrix ι_p ι_p ℝ)) (α • (1 : Matrix ι_q ι_q ℝ)) 0 := by
  rfl

@[simp]
theorem linkFeedback_mulVec_elim [Fintype ι_p] [Fintype ι_q]
    (α : ℝ) (w_A : ι_q → ℝ) (w_B : ι_p → ℝ) :
    linkFeedback α *ᵥ Sum.elim w_A w_B = Sum.elim (α • w_B) (α • w_A) := by
  simp [linkFeedback_def, fromBlocks_mulVec_elim, Matrix.smul_mulVec]

@[simp]
theorem linkFeedback_zero : linkFeedback (ι_p := ι_p) (ι_q := ι_q) 0 = 0 := by
  simp [linkFeedback_def, Matrix.fromBlocks_zero]

@[simp]
theorem linkFeedback_one :
    linkFeedback (ι_p := ι_p) (ι_q := ι_q) 1 = swapFeedback ι_q ι_p := by
  simp [linkFeedback_def, swapFeedback_def]

theorem linkFeedback_transpose (α : ℝ) :
    (linkFeedback (ι_p := ι_p) (ι_q := ι_q) α)ᵀ = linkFeedback (ι_p := ι_q) (ι_q := ι_p) α := by
  simp [linkFeedback_def, Matrix.fromBlocks_transpose]

/-- Compact uncertainty set `{H(α) : α ∈ [0, 1]}` interpolating continuously between a
disconnected interconnection link (`α = 0`) and a fully connected link (`α = 1`). -/
def linkFeedbackSet : Set (Matrix (ι_p ⊕ ι_q) (ι_q ⊕ ι_p) ℝ) :=
  (fun α : ℝ ↦ linkFeedback (ι_p := ι_p) (ι_q := ι_q) α) '' Set.Icc (0 : ℝ) 1

theorem linkFeedbackSet_def :
    linkFeedbackSet (ι_p := ι_p) (ι_q := ι_q) =
      (fun α : ℝ ↦ linkFeedback (ι_p := ι_p) (ι_q := ι_q) α) '' Set.Icc (0 : ℝ) 1 := by
  rfl

@[simp, grind =]
theorem mem_linkFeedbackSet_iff {H : Matrix (ι_p ⊕ ι_q) (ι_q ⊕ ι_p) ℝ} :
    H ∈ linkFeedbackSet (ι_p := ι_p) (ι_q := ι_q) ↔
      ∃ α ∈ Set.Icc (0 : ℝ) 1, linkFeedback α = H := by
  rfl

theorem linkFeedback_mem_linkFeedbackSet {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    linkFeedback (ι_p := ι_p) (ι_q := ι_q) α ∈ linkFeedbackSet (ι_p := ι_p) (ι_q := ι_q) :=
  ⟨α, hα, rfl⟩

theorem linkFeedbackSet_nonempty :
    (linkFeedbackSet (ι_p := ι_p) (ι_q := ι_q)).Nonempty :=
  ⟨linkFeedback 0, linkFeedback_mem_linkFeedbackSet ⟨le_rfl, zero_le_one⟩⟩

theorem continuous_linkFeedback :
    Continuous (fun α : ℝ ↦ linkFeedback (ι_p := ι_p) (ι_q := ι_q) α) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simpa [linkFeedback_def] using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
    | inr j =>
      by_cases hij : i = j
      · subst hij
        simpa [linkFeedback_def] using (continuous_id' : Continuous fun α : ℝ ↦ α)
      · simpa [linkFeedback_def, hij] using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
  | inr i =>
    cases j with
    | inl j =>
      by_cases hij : i = j
      · subst hij
        simpa [linkFeedback_def] using (continuous_id' : Continuous fun α : ℝ ↦ α)
      · simpa [linkFeedback_def, hij] using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
    | inr j =>
      simpa [linkFeedback_def] using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))

theorem isCompact_linkFeedbackSet :
    IsCompact (linkFeedbackSet (ι_p := ι_p) (ι_q := ι_q)) :=
  isCompact_Icc.image continuous_linkFeedback

/-- Algebraic block congruence identity for the negated direct-sum multiplier of an
interconnection-neutral supply pair evaluated on the graph of `linkFeedback α`. -/
theorem linkFeedback_neutral_multiplier_eq [Fintype ι_p] [Fintype ι_q]
    (s_A : QuadraticSupply ι_p ι_q) (s_B : QuadraticSupply ι_q ι_p)
    (hneut : s_A.IsNeutral s_B) (α : ℝ) :
    (Matrix.fromRows (linkFeedback α) 1)ᵀ *
        Matrix.fromBlocks (-(s_A.directSum s_B).Q) (-(s_A.directSum s_B).S)
          (-(s_A.directSum s_B).S)ᵀ (-(s_A.directSum s_B).R) *
        Matrix.fromRows (linkFeedback α) 1 =
      Matrix.fromBlocks ((1 - α ^ 2) • (-s_A.R)) 0 0 ((1 - α ^ 2) • s_A.Q) := by
  rcases QuadraticSupply.isNeutral_iff_blocks.1 hneut with ⟨hsBQ, hsBS, hsBR⟩
  have hQ : -(s_A.directSum s_B).Q = Matrix.fromBlocks (-s_A.Q) 0 0 s_A.R := by
    simp [hsBQ, Matrix.fromBlocks_neg]
  have hS : -(s_A.directSum s_B).S = Matrix.fromBlocks (-s_A.S) 0 0 s_A.Sᵀ := by
    simp [hsBS, Matrix.fromBlocks_neg]
  have hR : -(s_A.directSum s_B).R = Matrix.fromBlocks (-s_A.R) 0 0 s_A.Q := by
    simp [hsBR, Matrix.fromBlocks_neg]
  have hSt : (-(s_A.directSum s_B).S)ᵀ = Matrix.fromBlocks (-s_A.Sᵀ) 0 0 s_A.S := by
    rw [hS]; simp [Matrix.fromBlocks_transpose]
  have hexpand :
      (Matrix.fromRows (linkFeedback α) (1 : Matrix (ι_q ⊕ ι_p) (ι_q ⊕ ι_p) ℝ))ᵀ *
          Matrix.fromBlocks (-(s_A.directSum s_B).Q) (-(s_A.directSum s_B).S)
            (-(s_A.directSum s_B).S)ᵀ (-(s_A.directSum s_B).R) *
          Matrix.fromRows (linkFeedback α) 1 =
        (linkFeedback α)ᵀ * (-(s_A.directSum s_B).Q) * linkFeedback α +
        (linkFeedback α)ᵀ * (-(s_A.directSum s_B).S) +
        (-(s_A.directSum s_B).S)ᵀ * linkFeedback α +
        (-(s_A.directSum s_B).R) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.add_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_add_distrib, add_mul]
    ring
  rw [hexpand, hSt, hQ, hS, hR, linkFeedback_transpose, linkFeedback_def, linkFeedback_def]
  simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, smul_zero,
    Matrix.fromBlocks_add, smul_neg]
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
        smul_eq_mul]
      ring
    | inr j =>
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
        Matrix.zero_apply, smul_eq_mul]
      ring
  | inr i =>
    cases j with
    | inl j =>
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
        Matrix.zero_apply, smul_eq_mul]
      ring
    | inr j =>
      simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
        smul_eq_mul]
      ring

/-- The negated direct-sum supply of an interconnection-neutral, output-nonpositive supply pair
defines a valid nonnegative multiplier across the entire link-scaling interval `[0, 1]`. -/
theorem linkFeedback_multiplierNonnegOn [Fintype ι_p] [Fintype ι_q]
    (s_A : QuadraticSupply ι_p ι_q) (s_B : QuadraticSupply ι_q ι_p)
    (hneut : s_A.IsNeutral s_B) (hA_nonpos : s_A.IsOutputNonpos)
    (hB_nonpos : s_B.IsOutputNonpos) :
    MultiplierNonnegOn (linkFeedbackSet (ι_p := ι_p) (ι_q := ι_q))
      (-(s_A.directSum s_B).Q) (-(s_A.directSum s_B).S) (-(s_A.directSum s_B).R) := by
  rw [multiplierNonnegOn_iff]
  rintro H ⟨α, hα, rfl⟩
  rw [linkFeedback_neutral_multiplier_eq s_A s_B hneut α]
  have hnegRA : (-s_A.R).PosSemidef :=
    QuadraticSupply.isOutputNonpos_iff_neg_R_posSemidef.1 hA_nonpos
  have hQA : s_A.Q.PosSemidef := by
    have hnegRB : (-s_B.R).PosSemidef :=
      QuadraticSupply.isOutputNonpos_iff_neg_R_posSemidef.1 hB_nonpos
    have hsBR : s_B.R = -s_A.Q := (QuadraticSupply.isNeutral_iff_blocks.1 hneut).2.2
    simpa [hsBR] using hnegRB
  have hcoeff : 0 ≤ 1 - α ^ 2 := by
    nlinarith [hα.1, hα.2]
  exact fromBlocks_posSemidef_diag (hnegRA.smul hcoeff) (hQA.smul hcoeff)

end LinkFeedback

/-- Stability robustness of an arbitrary LTI system with an isolated interconnection link:
if `G` is strictly dissipative with respect to an additive pair of interconnection-neutral,
output-nonpositive quadratic supply functions `s_A`, `s_B` and a positive definite storage
matrix `P`, then `G` is robustly exponentially stable across the entire link-scaling family
`linkFeedbackSet` with common Lyapunov matrix `P`. In particular, `G.A` (disconnected link) and
every scaled feedback interconnection `G.feedbackMatrix (linkFeedback α)` for `α ∈ [0, 1]`
admit `P` as a quadratic Lyapunov matrix and are Hurwitz stable. -/
theorem lemma_robust_link
    {ι_x ι_p ι_q : Type*} [Fintype ι_x] [Fintype ι_p] [Fintype ι_q]
    [DecidableEq ι_x] [DecidableEq ι_p] [DecidableEq ι_q]
    (G : LTISystem ι_x (ι_p ⊕ ι_q) (ι_q ⊕ ι_p))
    (s_A : QuadraticSupply ι_p ι_q) (s_B : QuadraticSupply ι_q ι_p)
    (P : Matrix ι_x ι_x ℝ)
    (hdiss : G.IsStrictlyDissipative (s_A.directSum s_B) P)
    (hneut : s_A.IsNeutral s_B)
    (hA_nonpos : s_A.IsOutputNonpos)
    (hB_nonpos : s_B.IsOutputNonpos)
    (hP : P.PosDef) :
    G.IsRobustlyExpStableWith (linkFeedbackSet (ι_p := ι_p) (ι_q := ι_q)) P ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
      AdmitsQuadraticLyapunov (G.feedbackMatrix (linkFeedback α)) P ∧
      (G.feedbackMatrix (linkFeedback α)).IsHurwitzStable) ∧
    (AdmitsQuadraticLyapunov G.A P ∧ G.A.IsHurwitzStable) := by
  have hQ : (-(s_A.directSum s_B).Q).IsSymm := (s_A.directSum s_B).hQ.neg
  have hR : (-(s_A.directSum s_B).R).IsSymm := (s_A.directSum s_B).hR.neg
  have hmult := linkFeedback_multiplierNonnegOn s_A s_B hneut hA_nonpos hB_nonpos
  have hLMI : (-(G.stabLMIb P (-(s_A.directSum s_B).Q) (-(s_A.directSum s_B).S)
      (-(s_A.directSum s_B).R))).PosDef := by
    rw [stabLMIb_neg_supply]
    exact ((G.isStrictlyDissipative_iff_lmi (s_A.directSum s_B) P).1 hdiss).2
  have hrob : G.IsRobustlyExpStableWith (linkFeedbackSet (ι_p := ι_p) (ι_q := ι_q)) P :=
    (robStability_fixedP_iff G linkFeedbackSet_nonempty isCompact_linkFeedbackSet hP).2
      ⟨-(s_A.directSum s_B).Q, -(s_A.directSum s_B).S, -(s_A.directSum s_B).R,
        hQ, hR, hmult, hLMI⟩
  have hstab : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      AdmitsQuadraticLyapunov (G.feedbackMatrix (linkFeedback α)) P ∧
      (G.feedbackMatrix (linkFeedback α)).IsHurwitzStable := by
    intro α hα
    have hneg := (LTISystem.isRobustlyExpStableWith_iff.1 hrob).2.2 (linkFeedback α)
      (linkFeedback_mem_linkFeedbackSet hα)
    have hlyap : AdmitsQuadraticLyapunov (G.feedbackMatrix (linkFeedback α)) P :=
      admitsQuadraticLyapunov_iff.2 ⟨hP, hneg⟩
    exact ⟨hlyap, hlyap.isHurwitzStable⟩
  have hzero : AdmitsQuadraticLyapunov G.A P ∧ G.A.IsHurwitzStable := by
    have h0 := hstab 0 ⟨le_rfl, zero_le_one⟩
    rwa [linkFeedback_zero, feedbackMatrix_zero] at h0
  exact ⟨hrob, hstab, hzero⟩

/-! ### 3. Sign-Definite Two-System Separation Without Algebraic Loops -/

section RobustTwoSystems

variable {ι_x1 ι_x2 ι_w1 ι_w2 ι_d1 ι_d2 ι_z1 ι_z2 : Type*}

/-- When both subsystems have zero interconnection feed-through (`D₁ = 0`, `D₂ = 0`), the
block-diagonal plant `twoSysPlant G₁ G₂` is well-posed on every feedback uncertainty set. -/
theorem twoSysPlant_isWellPosedOn_of_zero_D
    [Fintype ι_w1] [Fintype ι_w2] [DecidableEq ι_w1] [DecidableEq ι_w2]
    (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1) (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2)
    (hD₁ : G₁.D = 0) (hD₂ : G₂.D = 0)
    (Hset : Set (Matrix (ι_w2 ⊕ ι_w1) (ι_w1 ⊕ ι_w2) ℝ)) :
    (twoSysPlant G₁ G₂).IsWellPosedOn Hset := by
  rw [UncertainOpenLTI.isWellPosedOn_iff]
  intro H _
  have hD : (twoSysPlant G₁ G₂).D = 0 := by
    simp [hD₁, hD₂, Matrix.fromBlocks_zero]
  rw [hD, Matrix.zero_mul, sub_zero]
  exact isUnit_one

/-- When `Dᵢ = 0`, `Kᵢ = 0`, and `Lᵢ = 0`, closing `twoSysPlant G₁ G₂` with the link-scaling
feedback matrix `linkFeedback α` reproduces `scaledInterconnectTwo α G₁ G₂`. -/
theorem twoSysPlant_feedbackLTI_linkFeedback
    [Fintype ι_w1] [Fintype ι_w2] [DecidableEq ι_w1] [DecidableEq ι_w2]
    (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1) (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2)
    (hD₁ : G₁.D = 0) (hD₂ : G₂.D = 0)
    (hK₁ : G₁.K = 0) (hK₂ : G₂.K = 0)
    (hL₁ : G₁.L = 0) (hL₂ : G₂.L = 0) (α : ℝ) :
    (twoSysPlant G₁ G₂).feedbackLTI (linkFeedback α) = scaledInterconnectTwo α G₁ G₂ := by
  have hD : (twoSysPlant G₁ G₂).D = 0 := by simp [hD₁, hD₂, Matrix.fromBlocks_zero]
  have hF : (twoSysPlant G₁ G₂).F = 0 := by simp [hK₁, hK₂, Matrix.fromBlocks_zero]
  have hL : (twoSysPlant G₁ G₂).L = 0 := by simp [hL₁, hL₂, Matrix.fromBlocks_zero]
  have hU : linkFeedback (ι_p := ι_w2) (ι_q := ι_w1) α *
      (1 - (twoSysPlant G₁ G₂).D * linkFeedback (ι_p := ι_w2) (ι_q := ι_w1) α)⁻¹ =
      linkFeedback (ι_p := ι_w2) (ι_q := ι_w1) α := by
    rw [hD, Matrix.zero_mul, sub_zero, inv_one, Matrix.mul_one]
  ext i j
  · rw [UncertainOpenLTI.feedbackLTI_A, hU, twoSysPlant_A, twoSysPlant_B, twoSysPlant_C,
      linkFeedback_def, scaledInterconnectTwo_A]
    simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_zero, Matrix.fromBlocks_add]
  · rw [UncertainOpenLTI.feedbackLTI_B, twoSysPlant_E, twoSysPlant_M, Matrix.mul_zero, add_zero,
      scaledInterconnectTwo_B]
  · rw [UncertainOpenLTI.feedbackLTI_C, hF, Matrix.zero_mul, Matrix.zero_mul, add_zero,
      twoSysPlant_K, scaledInterconnectTwo_C]
  · rw [UncertainOpenLTI.feedbackLTI_D, hF, hL, Matrix.zero_mul, Matrix.zero_mul, add_zero,
      scaledInterconnectTwo_D]

/-- Existence of a full-block performance multiplier `(Q, S, R)` with positive semidefinite output
block `R` for an algebraic-loop-free interconnection with `Dᵢ = 0`, `Kᵢ = 0`, `Lᵢ = 0`. -/
theorem exists_posSemidef_R_multiplier_of_zeroDKL
    [Fintype ι_x1] [Fintype ι_x2] [Fintype ι_w1] [Fintype ι_w2]
    [Fintype ι_d1] [Fintype ι_d2] [Fintype ι_z1] [Fintype ι_z2]
    [DecidableEq ι_x1] [DecidableEq ι_x2] [DecidableEq ι_w1] [DecidableEq ι_w2]
    [DecidableEq ι_d1] [DecidableEq ι_d2]
    (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1) (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2)
    (hD₁ : G₁.D = 0) (hD₂ : G₂.D = 0)
    (hK₁ : G₁.K = 0) (hK₂ : G₂.K = 0)
    (hL₁ : G₁.L = 0) (hL₂ : G₂.L = 0)
    (s₁_ext : QuadraticSupply ι_d1 ι_z1) (s₂_ext : QuadraticSupply ι_d2 ι_z2)
    (P₁ : Matrix ι_x1 ι_x1 ℝ) (P₂ : Matrix ι_x2 ι_x2 ℝ)
    (hdiss : (interconnectTwo G₁ G₂).IsStrictlyDissipative
      (s₁_ext.directSum s₂_ext) (Matrix.fromBlocks P₁ 0 0 P₂)) :
    ∃ (Q : Matrix (ι_w2 ⊕ ι_w1) (ι_w2 ⊕ ι_w1) ℝ) (S : Matrix (ι_w2 ⊕ ι_w1) (ι_w1 ⊕ ι_w2) ℝ)
      (R : Matrix (ι_w1 ⊕ ι_w2) (ι_w1 ⊕ ι_w2) ℝ),
      Q.IsSymm ∧ R.IsSymm ∧ R.PosSemidef ∧
      ((Matrix.fromRows (swapFeedback ι_w1 ι_w2) 1)ᵀ *
        Matrix.fromBlocks Q S Sᵀ R * Matrix.fromRows (swapFeedback ι_w1 ι_w2) 1).PosSemidef ∧
      (-((twoSysPlant G₁ G₂).perfLMI2b (s₁_ext.directSum s₂_ext)
        (Matrix.fromBlocks P₁ 0 0 P₂) Q S R)).PosDef := by
  let G₀ := twoSysPlant G₁ G₂
  let Hset : Set (Matrix (ι_w2 ⊕ ι_w1) (ι_w1 ⊕ ι_w2) ℝ) :=
    linkFeedbackSet (ι_p := ι_w2) (ι_q := ι_w1)
  have hwp : G₀.IsWellPosedOn Hset := twoSysPlant_isWellPosedOn_of_zero_D G₁ G₂ hD₁ hD₂ Hset
  have hrob : G₀.IsRobustlyStrictlyDissipativeWith Hset (s₁_ext.directSum s₂_ext)
      (Matrix.fromBlocks P₁ 0 0 P₂) := by
    rw [UncertainOpenLTI.isRobustlyStrictlyDissipativeWith_iff]
    refine ⟨hwp, ?_⟩
    rintro H ⟨α, hα, rfl⟩
    rw [twoSysPlant_feedbackLTI_linkFeedback G₁ G₂ hD₁ hD₂ hK₁ hK₂ hL₁ hL₂ α]
    exact lemma1_scaled_dissipative hD₁ hD₂ hK₁ hK₂ hL₁ hL₂ hdiss hα
  obtain ⟨Q, S, R, hQ, hR, hmult, hLMI⟩ :=
    (performanceSProcedure_partB_fixedP_iff G₀ (s₁_ext.directSum s₂_ext)
      linkFeedbackSet_nonempty isCompact_linkFeedbackSet hwp hdiss.isSymm).1 hrob
  have hR_psd : R.PosSemidef := by
    have h0 := multiplierNonnegOn_iff.1 hmult (linkFeedback 0)
      (linkFeedback_mem_linkFeedbackSet ⟨le_rfl, zero_le_one⟩)
    rwa [linkFeedback_zero, fromRows_zero_one_conj] at h0
  have hNN1 :
      ((Matrix.fromRows (swapFeedback ι_w1 ι_w2) 1)ᵀ *
        Matrix.fromBlocks Q S Sᵀ R * Matrix.fromRows (swapFeedback ι_w1 ι_w2) 1).PosSemidef := by
    have h1 := multiplierNonnegOn_iff.1 hmult (linkFeedback 1)
      (linkFeedback_mem_linkFeedbackSet ⟨zero_le_one, le_rfl⟩)
    rwa [linkFeedback_one] at h1
  exact ⟨Q, S, R, hQ, hR, hR_psd, hNN1, hLMI⟩

/-- Full-row-rank case of sign-definite open two-system dissipativity separation without
algebraic loops (`Dᵢ = 0`, `Kᵢ = 0`, `Lᵢ = 0`). -/
theorem proposition_robust_open_fullRank
    [Fintype ι_x1] [Fintype ι_x2] [Fintype ι_w1] [Fintype ι_w2]
    [Fintype ι_d1] [Fintype ι_d2] [Fintype ι_z1] [Fintype ι_z2]
    [DecidableEq ι_w1] [DecidableEq ι_w2]
    (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2)
    (hD₁ : G₁.D = 0) (hD₂ : G₂.D = 0)
    (hK₁ : G₁.K = 0) (hK₂ : G₂.K = 0)
    (hL₁ : G₁.L = 0) (hL₂ : G₂.L = 0)
    (hC₁ : Function.Surjective G₁.C.mulVec)
    (hC₂ : Function.Surjective G₂.C.mulVec)
    (s₁_ext : QuadraticSupply ι_d1 ι_z1) (s₂_ext : QuadraticSupply ι_d2 ι_z2)
    (P₁ : Matrix ι_x1 ι_x1 ℝ) (P₂ : Matrix ι_x2 ι_x2 ℝ)
    (hdiss : (interconnectTwo G₁ G₂).IsStrictlyDissipative
      (s₁_ext.directSum s₂_ext) (Matrix.fromBlocks P₁ 0 0 P₂)) :
    ∃ (s₁_int : QuadraticSupply ι_w2 ι_w1) (s₂_int : QuadraticSupply ι_w1 ι_w2),
      s₁_int.IsNeutral s₂_int ∧
      s₁_int.IsOutputNonpos ∧
      s₂_int.IsOutputNonpos ∧
      G₁.toLTISystem.IsStrictlyDissipative (s₁_int.directSum s₁_ext) P₁ ∧
      G₂.toLTISystem.IsStrictlyDissipative (s₂_int.directSum s₂_ext) P₂ := by
  classical
  have hP₁ : P₁.IsSymm := isSymm_fromBlocks_diag_left hdiss.isSymm
  have hP₂ : P₂.IsSymm := isSymm_fromBlocks_diag_right hdiss.isSymm
  obtain ⟨Q, S, R, hQ, hR, hR_psd, hNN1, hLMI⟩ :=
    exists_posSemidef_R_multiplier_of_zeroDKL G₁ G₂ hD₁ hD₂ hK₁ hK₂ hL₁ hL₂
      s₁_ext s₂_ext P₁ P₂ hdiss
  have hNN2 :=
    ((twoSysPlant G₁ G₂).neg_perfLMI2b_posDef_iff (s₁_ext.directSum s₂_ext) S
      hdiss.isSymm hQ hR).1 hLMI
  exact open_separation_zeroDKL_of_posSemidef_R G₁ G₂ hD₁ hD₂ hK₁ hK₂ hC₁ hC₂
    s₁_ext s₂_ext hP₁ hP₂ hQ hR hR_psd hNN1 hNN2

/-- Sign-definite open two-system dissipativity separation without algebraic loops or rank
assumptions.

Given two open two-port LTI systems `G₁` and `G₂` with `Dᵢ = 0`, `Kᵢ = 0`, and `Lᵢ = 0` (and
arbitrary interconnection output matrices `C₁`, `C₂`), if `interconnectTwo G₁ G₂` is strictly
dissipative with respect to an additive external supply `s₁_ext.directSum s₂_ext` and an
additive storage matrix `diag(P₁, P₂)`, then there exist interconnection-neutral,
output-nonpositive quadratic supply functions `s₁_int` and `s₂_int` such that each subsystem
`Gᵢ` is strictly dissipative with respect to `sᵢ_int.directSum sᵢ_ext` and `Pᵢ`. -/
theorem proposition_robust_open
    {ι_x1 ι_x2 ι_w1 ι_w2 ι_d1 ι_d2 ι_z1 ι_z2 : Type*}
    [Fintype ι_x1] [Fintype ι_x2] [Fintype ι_w1] [Fintype ι_w2]
    [Fintype ι_d1] [Fintype ι_d2] [Fintype ι_z1] [Fintype ι_z2]
    [DecidableEq ι_w1] [DecidableEq ι_w2]
    (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2)
    (hD₁ : G₁.D = 0) (hD₂ : G₂.D = 0)
    (hK₁ : G₁.K = 0) (hK₂ : G₂.K = 0)
    (hL₁ : G₁.L = 0) (hL₂ : G₂.L = 0)
    (s₁_ext : QuadraticSupply ι_d1 ι_z1) (s₂_ext : QuadraticSupply ι_d2 ι_z2)
    (P₁ : Matrix ι_x1 ι_x1 ℝ) (P₂ : Matrix ι_x2 ι_x2 ℝ)
    (hdiss : (interconnectTwo G₁ G₂).IsStrictlyDissipative
      (s₁_ext.directSum s₂_ext) (Matrix.fromBlocks P₁ 0 0 P₂)) :
    ∃ (s₁_int : QuadraticSupply ι_w2 ι_w1) (s₂_int : QuadraticSupply ι_w1 ι_w2),
      s₁_int.IsNeutral s₂_int ∧
      s₁_int.IsOutputNonpos ∧
      s₂_int.IsOutputNonpos ∧
      G₁.toLTISystem.IsStrictlyDissipative (s₁_int.directSum s₁_ext) P₁ ∧
      G₂.toLTISystem.IsStrictlyDissipative (s₂_int.directSum s₂_ext) P₂ := by
  obtain ⟨r₁, k₁, U₁, U₁_perp, C₁_tilde, hU₁, _, hU₁o, hU₁c, hC₁, hC₁_surj⟩ :=
    exists_orthogonal_rank_factorization G₁.C
  obtain ⟨r₂, k₂, U₂, U₂_perp, C₂_tilde, hU₂, _, hU₂o, hU₂c, hC₂, hC₂_surj⟩ :=
    exists_orthogonal_rank_factorization G₂.C
  let G₁_t := reduceTwoPortLTI G₁ U₂ C₁_tilde
  let G₂_t := reduceTwoPortLTI G₂ U₁ C₂_tilde
  have hinter_eq : interconnectTwo G₁_t G₂_t = interconnectTwo G₁ G₂ :=
    interconnectTwo_reduceTwoPortLTI G₁ G₂ hD₁ hD₂ U₁ U₂ C₁_tilde C₂_tilde hC₁ hC₂
  have hdiss_t : (interconnectTwo G₁_t G₂_t).IsStrictlyDissipative
      (s₁_ext.directSum s₂_ext) (Matrix.fromBlocks P₁ 0 0 P₂) := by
    rwa [hinter_eq]
  have hD₁_t : G₁_t.D = 0 := reduceTwoPortLTI_D G₁ U₂ C₁_tilde
  have hD₂_t : G₂_t.D = 0 := reduceTwoPortLTI_D G₂ U₁ C₂_tilde
  have hK₁_t : G₁_t.K = 0 := by simp [G₁_t, hK₁]
  have hK₂_t : G₂_t.K = 0 := by simp [G₂_t, hK₂]
  have hL₁_t : G₁_t.L = 0 := by simp [G₁_t, hL₁]
  have hL₂_t : G₂_t.L = 0 := by simp [G₂_t, hL₂]
  have hC₁_t : Function.Surjective G₁_t.C.mulVec := by simpa [G₁_t] using hC₁_surj
  have hC₂_t : Function.Surjective G₂_t.C.mulVec := by simpa [G₂_t] using hC₂_surj
  obtain ⟨s₁_t, s₂_t, hneut_t, hnp₁_t, hnp₂_t, hdiss₁_t, hdiss₂_t⟩ :=
    proposition_robust_open_fullRank G₁_t G₂_t hD₁_t hD₂_t hK₁_t hK₂_t hL₁_t hL₂_t
      hC₁_t hC₂_t s₁_ext s₂_ext P₁ P₂ hdiss_t
  obtain ⟨s₁_int, s₂_int, hneut, hdiss₁, hdiss₂, hnp₁, hnp₂⟩ :=
    extend_neutral_supplies_of_rank_factorization G₁ G₂ hD₁ hD₂
      U₁ U₁_perp hU₁ hU₁o hU₁c U₂ U₂_perp hU₂ hU₂o hU₂c
      C₁_tilde C₂_tilde hC₁ hC₂ s₁_ext s₂_ext P₁ P₂ s₁_t s₂_t hneut_t hdiss₁_t hdiss₂_t
  exact ⟨s₁_int, s₂_int, hneut, hnp₁ hnp₁_t, hnp₂ hnp₂_t, hdiss₁, hdiss₂⟩

/-- Direct Schur-projection negative semidefiniteness inequality: if `M` is symmetric negative
definite (`(-M).PosDef`) and `V` has full column rank (`Function.Injective V.mulVec`), then
`M - M V (Vᵀ M V)⁻¹ Vᵀ M` is negative semidefinite. -/
theorem neg_sub_schur_proj_posSemidef {ι_x ι_v : Type*} [Fintype ι_x] [Fintype ι_v]
    [DecidableEq ι_v] {M : Matrix ι_x ι_x ℝ} {V : Matrix ι_x ι_v ℝ}
    (hM : (-M).PosDef) (hV : Function.Injective V.mulVec) :
    (-(M - M * V * (Vᵀ * M * V)⁻¹ * Vᵀ * M)).PosSemidef := by
  have hMsym : M.IsSymm := by
    have h := Matrix.isHermitian_iff_isSymm.1 hM.1
    rw [Matrix.IsSymm, Matrix.transpose_neg] at h
    exact neg_inj.1 h
  have hVMV_sym : (Vᵀ * M * V).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hMsym.eq, Matrix.mul_assoc]
  have hquad_V : ∀ z : ι_v → ℝ,
      (V *ᵥ z) ⬝ᵥ (M *ᵥ (V *ᵥ z)) = z ⬝ᵥ ((Vᵀ * M * V) *ᵥ z) := by
    intro z
    symm
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hVMV_unit : IsUnit (Vᵀ * M * V) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    by_contra hdet
    have hdet0 : (Vᵀ * M * V).det = 0 := by
      simpa [isUnit_iff_ne_zero] using hdet
    obtain ⟨y, hy0, hVMVy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
    have hVy0 : V *ᵥ y ≠ 0 := by
      intro hVy
      exact hy0 (hV (by simpa [Matrix.mulVec_zero] using hVy))
    have hpos : 0 < (V *ᵥ y) ⬝ᵥ ((-M) *ᵥ (V *ᵥ y)) := by
      simpa [star_trivial] using hM.dotProduct_mulVec_pos hVy0
    have hzero : (V *ᵥ y) ⬝ᵥ ((-M) *ᵥ (V *ᵥ y)) = 0 := by
      calc
        (V *ᵥ y) ⬝ᵥ ((-M) *ᵥ (V *ᵥ y)) = -((V *ᵥ y) ⬝ᵥ (M *ᵥ (V *ᵥ y))) := by
          simp [Matrix.neg_mulVec]
        _ = -(y ⬝ᵥ ((Vᵀ * M * V) *ᵥ y)) := by rw [hquad_V y]
        _ = 0 := by simp [hVMVy]
    linarith
  have hdet_unit : IsUnit (Vᵀ * M * V).det := (Matrix.isUnit_iff_isUnit_det _).1 hVMV_unit
  have hinv_sym : (Vᵀ * M * V)⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hVMV_sym.eq]
  have hsym_res : (-(M - M * V * (Vᵀ * M * V)⁻¹ * Vᵀ * M)).IsSymm := by
    refine (hMsym.sub ?_).neg
    have hinv_sym' : (Vᵀ * (M * V))⁻¹ᵀ = (Vᵀ * (M * V))⁻¹ := by
      simpa [Matrix.mul_assoc] using hinv_sym.eq
    rw [Matrix.IsSymm]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hMsym.eq, Matrix.mul_assoc,
      hinv_sym']
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.2 hsym_res)
    fun x ↦ ?_
  let g : ι_v → ℝ := Vᵀ *ᵥ (M *ᵥ x)
  let y : ι_v → ℝ := -((Vᵀ * M * V)⁻¹ *ᵥ g)
  have hVMVy : (Vᵀ * M * V) *ᵥ y = -g := by
    dsimp only [y]
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_unit,
      Matrix.one_mulVec]
  have hquad_nonneg : 0 ≤ (x + V *ᵥ y) ⬝ᵥ ((-M) *ᵥ (x + V *ᵥ y)) := by
    simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg (x + V *ᵥ y)
  have hcross₂ : (V *ᵥ y) ⬝ᵥ (M *ᵥ x) = g ⬝ᵥ y := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hcross₁ : x ⬝ᵥ (M *ᵥ (V *ᵥ y)) = g ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMsym.eq, dotProduct_comm, hcross₂]
  have hquad_y : (V *ᵥ y) ⬝ᵥ (M *ᵥ (V *ᵥ y)) = -(g ⬝ᵥ y) := by
    rw [hquad_V y, hVMVy, dotProduct_neg, dotProduct_comm]
  have hproj : x ⬝ᵥ ((M * V * (Vᵀ * M * V)⁻¹ * Vᵀ * M) *ᵥ x) = -(g ⬝ᵥ y) := by
    have hmul : (M * V * (Vᵀ * M * V)⁻¹ * Vᵀ * M) *ᵥ x = M *ᵥ (V *ᵥ (-y)) := by
      dsimp only [y, g]
      simp only [neg_neg, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [hmul, Matrix.mulVec_neg, Matrix.mulVec_neg, dotProduct_neg, hcross₁]
  have hid :
      (x + V *ᵥ y) ⬝ᵥ ((-M) *ᵥ (x + V *ᵥ y)) =
        x ⬝ᵥ ((-(M - M * V * (Vᵀ * M * V)⁻¹ * Vᵀ * M)) *ᵥ x) := by
    simp only [Matrix.neg_mulVec, Matrix.sub_mulVec, Matrix.mulVec_add, dotProduct_neg,
      dotProduct_sub, dotProduct_add, add_dotProduct, hcross₁, hcross₂, hquad_y, hproj]
    ring
  simpa [star_trivial, hid] using hquad_nonneg

/-- Sign-definite autonomous two-system dissipativity separation without algebraic loops or rank
assumptions.

Given two autonomous LTI systems `G₁` and `G₂` with `D₁ = 0` and `D₂ = 0` (and arbitrary output
matrices `C₁`, `C₂`), if their closed-loop interconnection `interconnectAutoMatrix G₁ G₂` admits
an additive quadratic Lyapunov function with block-diagonal matrix `diag(P₁, P₂)`, then there
exist interconnection-neutral, output-nonpositive quadratic supply functions `s₁_int` and
`s₂_int` rendering `G₁` and `G₂` strictly dissipative with storage matrices `P₁` and `P₂`. -/
theorem proposition_robust_auto
    {ι_x1 ι_x2 ι_w1 ι_w2 : Type*}
    [Fintype ι_x1] [Fintype ι_x2] [Fintype ι_w1] [Fintype ι_w2]
    [DecidableEq ι_w1] [DecidableEq ι_w2]
    (G₁ : LTISystem ι_x1 ι_w2 ι_w1) (G₂ : LTISystem ι_x2 ι_w1 ι_w2)
    (hD₁ : G₁.D = 0) (hD₂ : G₂.D = 0)
    (P₁ : Matrix ι_x1 ι_x1 ℝ) (P₂ : Matrix ι_x2 ι_x2 ℝ)
    (hlyap : AdmitsQuadraticLyapunov (interconnectAutoMatrix G₁ G₂)
      (Matrix.fromBlocks P₁ 0 0 P₂)) :
    ∃ (s₁_int : QuadraticSupply ι_w2 ι_w1) (s₂_int : QuadraticSupply ι_w1 ι_w2),
      s₁_int.IsNeutral s₂_int ∧
      s₁_int.IsOutputNonpos ∧
      s₂_int.IsOutputNonpos ∧
      G₁.IsStrictlyDissipative s₁_int P₁ ∧
      G₂.IsStrictlyDissipative s₂_int P₂ := by
  let s₀ : QuadraticSupply (Fin 0) (Fin 0) := QuadraticSupply.zero
  have hdiss : (interconnectTwo G₁.toTwoPort G₂.toTwoPort).IsStrictlyDissipative
      (s₀.directSum s₀) (Matrix.fromBlocks P₁ 0 0 P₂) := by
    rw [LTISystem.isStrictlyDissipative_iff]
    refine ⟨Matrix.isHermitian_iff_isSymm.1 hlyap.posDef.1, fun x d hxd ↦ ?_⟩
    have hd0 : d = 0 := by ext z; cases z with | inl i | inr i => exact Fin.elim0 i
    have hx0 : x ≠ 0 := hxd.elim id fun hd ↦ False.elim (hd hd0)
    rw [hd0, Matrix.mulVec_zero, add_zero, (interconnectAutoMatrix_def G₁ G₂).symm,
      QuadraticSupply.directSum_eval_general, QuadraticSupply.zero_eval,
      QuadraticSupply.zero_eval, add_zero]
    exact hlyap.dot_lt_zero hx0
  have hD₁' : G₁.toTwoPort.D = 0 := by rwa [LTISystem.toTwoPort_D]
  have hD₂' : G₂.toTwoPort.D = 0 := by rwa [LTISystem.toTwoPort_D]
  obtain ⟨s₁_int, s₂_int, hneut, hnp₁, hnp₂, hdiss₁, hdiss₂⟩ :=
    proposition_robust_open G₁.toTwoPort G₂.toTwoPort hD₁' hD₂'
      G₁.toTwoPort_K G₂.toTwoPort_K G₁.toTwoPort_L G₂.toTwoPort_L s₀ s₀ P₁ P₂ hdiss
  refine ⟨s₁_int, s₂_int, hneut, hnp₁, hnp₂, ?_, ?_⟩
  · rw [LTISystem.isStrictlyDissipative_iff]
    have h1 :=
      (TwoPortLTI.isStrictlyDissipative_toLTISystem_iff G₁.toTwoPort s₁_int s₀ P₁).1 hdiss₁
    exact ⟨h1.1, fun x v hxv ↦ by simpa [s₀] using h1.2 x v 0 (by tauto)⟩
  · rw [LTISystem.isStrictlyDissipative_iff]
    have h2 :=
      (TwoPortLTI.isStrictlyDissipative_toLTISystem_iff G₂.toTwoPort s₂_int s₀ P₂).1 hdiss₂
    exact ⟨h2.1, fun x v hxv ↦ by simpa [s₀] using h2.2 x v 0 (by tauto)⟩

end RobustTwoSystems

end Papers.arxiv_1905_05854

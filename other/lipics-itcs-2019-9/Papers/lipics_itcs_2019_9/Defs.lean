module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boaz Barak, Pravesh K. Kothari, and David
   Steurer, "Small-Set Expansion in Shortcode Graph and the 2-to-2 Conjecture",
   lipics-itcs-2019-9, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2019.9. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases

/-!
# Definitions for Small-Set Expansion in Shortcode and Grassmann Graphs

Core mathematical definitions from Barak, Kothari, and Steurer, *Small-Set Expansion in Shortcode
Graph and the 2-to-2 Conjecture* (LIPIcs ITCS 2019, DOI: `10.4230/LIPIcs.ITCS.2019.9`):

- **Grassmann graph & consistency test (§1.2)**: `GrassmannVertex`, `grassmannGraph`,
  `GrassmannLabeling`, `grassmannLinearLabeling`, `grassmannAgree`, `grassmannTestProb`,
  and `DKKMSSoundnessConjecture` (Hypothesis 2).
- **Degree-2 Shortcode graph & consistency tests (§1.3, §1.6, §2)**: `shortcodeGraph`,
  `shortcode2to2TestProb` (Test 2), `shortcodeUniqueTestProb` (Test 3),
  `ShortcodeSoundnessConjecture` (Hypothesis 4), and `ShortcodeUniqueSoundnessConjecture`
  (Hypothesis 13).
- **Small-set expansion & nice sets (§1.4)**: `graphStayProb`, `graphExpansion`,
  `grassmannNiceSet`, `IsGrassmannNiceSet` (Definition 5), `GrassmannExpansionConjecture`
  (Hypothesis 6), `shortcodeConstraintSet`, `IsShortcodeNiceSet` (Definition 7), and
  `ShortcodeExpansionConjecture` (Hypothesis 8).
- **Degree-3 Shortcode tensors & test (§1.6)**: `Tensor3`, `rankOneTensor3`,
  `degree3LinearLabeling`, `degree3UniqueTestProb`, and `degree3UniqueTestProbNonzeroA` (Test 4).
- **Subspace projections & Grassmann-to-Shortcode homomorphism (§3.1)**: `subspaceProj`
  (Definition 16), `BasisEquiv`, `fullProjSet`, `shortcodeToGrassmann`, and `grassmannToShortcode`
  (Definition 17).
-/

public section

namespace Papers.lipics_itcs_2019_9

open scoped Matrix

/-! ### 1. Grassmann Graph and DKKMS Consistency Test (§1.2) -/

/-- A vertex of the Grassmann graph `𝒢(ℓ, n)`: an `ℓ`-dimensional subspace of `𝔽₂ⁿ`. -/
abbrev GrassmannVertex (ℓ n : ℕ) : Type :=
  {V : Submodule (ZMod 2) (Fin n → ZMod 2) // Module.finrank (ZMod 2) V = ℓ}

/-- The Grassmann graph `𝒢(ℓ, n)` on `ℓ`-dimensional subspaces of `𝔽₂ⁿ`, where two subspaces
`V, V'` are adjacent iff `dim (V ∩ V') = ℓ - 1` (written `dim (V ∩ V') + 1 = ℓ`). -/
def grassmannGraph (ℓ n : ℕ) : SimpleGraph (GrassmannVertex ℓ n) where
  Adj V V' := Module.finrank (ZMod 2) ↥(V.1 ⊓ V'.1) + 1 = ℓ
  symm := ⟨fun _ _ h ↦ by rwa [inf_comm]⟩
  loopless := ⟨fun V h ↦ by rw [inf_idem, V.2] at h; omega⟩

/-- Adjacency characterization in `grassmannGraph ℓ n`. -/
@[simp]
theorem grassmannGraph_adj {ℓ n : ℕ} (V V' : GrassmannVertex ℓ n) :
    (grassmannGraph ℓ n).Adj V V' ↔ Module.finrank (ZMod 2) ↥(V.1 ⊓ V'.1) + 1 = ℓ := by
  rfl

/-- A labeling strategy `F` for the Grassmann consistency test assigns to every `ℓ`-dimensional
subspace `V` of `𝔽₂ⁿ` a linear functional `F V : V →ₗ[𝔽₂] 𝔽₂`. -/
abbrev GrassmannLabeling (ℓ n : ℕ) : Type :=
  (V : GrassmannVertex ℓ n) → (V.1 →ₗ[ZMod 2] ZMod 2)

/-- The global linear labeling `F_f` restricting a global linear functional `f : 𝔽₂ⁿ →ₗ[𝔽₂] 𝔽₂`
to each `ℓ`-dimensional subspace `V`. -/
def grassmannLinearLabeling (ℓ : ℕ) {n : ℕ}
    (f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) : GrassmannLabeling ℓ n :=
  fun V ↦ f.comp V.1.subtype

/-- Evaluation of `grassmannLinearLabeling`. -/
@[simp]
theorem grassmannLinearLabeling_apply (ℓ : ℕ) {n : ℕ}
    (f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) (V : GrassmannVertex ℓ n) (x : V.1) :
    grassmannLinearLabeling ℓ f V x = f x.1 := by
  rfl

/-- The Grassmann consistency test acceptance condition on an edge `(V, V')`:
`F(V)|_{V ∩ V'} = F(V')|_{V ∩ V'}`. -/
def grassmannAgree {ℓ n : ℕ} (F : GrassmannLabeling ℓ n)
    (V V' : GrassmannVertex ℓ n) : Prop :=
  ∀ (x : Fin n → ZMod 2) (hx : x ∈ V.1) (hx' : x ∈ V'.1), F V ⟨x, hx⟩ = F V' ⟨x, hx'⟩

/-- Pointwise characterization of `grassmannAgree`. -/
theorem grassmannAgree_iff {ℓ n : ℕ} (F : GrassmannLabeling ℓ n)
    (V V' : GrassmannVertex ℓ n) :
    grassmannAgree F V V' ↔
      ∀ (x : Fin n → ZMod 2) (hx : x ∈ V.1) (hx' : x ∈ V'.1), F V ⟨x, hx⟩ = F V' ⟨x, hx'⟩ := by
  rfl

/-- The set of directed edges of a simple graph `G`. -/
abbrev DirectedEdge {V : Type*} (G : SimpleGraph V) : Type _ :=
  {p : V × V // G.Adj p.1 p.2}

/-- Acceptance probability of a labeling `F` in the Grassmann consistency test on `𝒢(ℓ, n)`. -/
noncomputable def grassmannTestProb {ℓ n : ℕ} (F : GrassmannLabeling ℓ n) : ℝ :=
  (Nat.card {e : DirectedEdge (grassmannGraph ℓ n) // grassmannAgree F e.1.1 e.1.2} : ℝ) /
    (Nat.card (DirectedEdge (grassmannGraph ℓ n)) : ℝ)

/-- Ratio formula for `grassmannTestProb`. -/
theorem grassmannTestProb_eq {ℓ n : ℕ} (F : GrassmannLabeling ℓ n) :
    grassmannTestProb F =
      (Nat.card {e : DirectedEdge (grassmannGraph ℓ n) // grassmannAgree F e.1.1 e.1.2} : ℝ) /
        (Nat.card (DirectedEdge (grassmannGraph ℓ n)) : ℝ) := by
  rfl

/-- The canonical zoom-in / zoom-out set `{V ∈ 𝒱_ℓ | Q ⊆ V ⊆ W}` in `𝒢(ℓ, n)`. -/
def grassmannNiceSet (ℓ n : ℕ) (Q W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Set (GrassmannVertex ℓ n) :=
  {V | Q ≤ V.1 ∧ V.1 ≤ W}

/-- Membership characterization for `grassmannNiceSet`. -/
@[simp]
theorem mem_grassmannNiceSet {ℓ n : ℕ} {Q W : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {V : GrassmannVertex ℓ n} :
    V ∈ grassmannNiceSet ℓ n Q W ↔ Q ≤ V.1 ∧ V.1 ≤ W := by
  rfl

/-- Agreement probability of `F` with a global linear function `f` conditioned on
`V ∈ grassmannNiceSet ℓ n Q W`. -/
noncomputable def grassmannAgreeOnNiceSet {ℓ n : ℕ} (F : GrassmannLabeling ℓ n)
    (f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (Q W : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℝ :=
  (Nat.card {V : GrassmannVertex ℓ n //
      V ∈ grassmannNiceSet ℓ n Q W ∧ F V = grassmannLinearLabeling ℓ f V} : ℝ) /
    (Nat.card {V : GrassmannVertex ℓ n // V ∈ grassmannNiceSet ℓ n Q W} : ℝ)

/-- Ratio formula for `grassmannAgreeOnNiceSet`. -/
theorem grassmannAgreeOnNiceSet_eq {ℓ n : ℕ} (F : GrassmannLabeling ℓ n)
    (f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (Q W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    grassmannAgreeOnNiceSet F f Q W =
      (Nat.card {V : GrassmannVertex ℓ n //
          V ∈ grassmannNiceSet ℓ n Q W ∧ F V = grassmannLinearLabeling ℓ f V} : ℝ) /
        (Nat.card {V : GrassmannVertex ℓ n // V ∈ grassmannNiceSet ℓ n Q W} : ℝ) := by
  rfl

/-- **Hypothesis 2 (DKKMS Soundness Hypothesis)**: for every `δ > 0`, there exist `ε > 0` and
`r > 0` such that for sufficiently large `n ≫ ℓ`, any Grassmann labeling passing the Grassmann
consistency test with probability at least `δ` agrees with some global linear function `f` on at
least an `ε` fraction of `{V ∈ 𝒱_ℓ | Q ⊆ V ⊆ W}` for subspaces `Q ⊆ W` of dimensions `r` and
`n - r`. -/
def DKKMSSoundnessConjecture : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ ε : ℝ, 0 < ε ∧ ∃ r : ℕ, 0 < r ∧
    ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ F : GrassmannLabeling ℓ n,
        grassmannTestProb F ≥ δ →
        ∃ (Q W : Submodule (ZMod 2) (Fin n → ZMod 2)),
          Q ≤ W ∧ Module.finrank (ZMod 2) Q = r ∧ Module.finrank (ZMod 2) W = n - r ∧
          ∃ f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2,
            grassmannAgreeOnNiceSet F f Q W ≥ ε

/-- Unfolding characterization of `DKKMSSoundnessConjecture`. -/
theorem dkkmsSoundnessConjecture_iff :
    DKKMSSoundnessConjecture ↔
      ∀ δ : ℝ, 0 < δ →
        ∃ ε : ℝ, 0 < ε ∧ ∃ r : ℕ, 0 < r ∧
        ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
          ∀ F : GrassmannLabeling ℓ n,
            grassmannTestProb F ≥ δ →
            ∃ (Q W : Submodule (ZMod 2) (Fin n → ZMod 2)),
              Q ≤ W ∧ Module.finrank (ZMod 2) Q = r ∧ Module.finrank (ZMod 2) W = n - r ∧
              ∃ f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2,
                grassmannAgreeOnNiceSet F f Q W ≥ ε := by
  rfl

/-! ### 2. Degree-2 Shortcode Graph and Consistency Tests (§1.3, §1.6, §2) -/

/-- The degree-2 Shortcode graph `𝒮_{ℓ, n}` on `Mat_{ℓ, n}(𝔽₂)`, where two matrices `M₁, M₂` are
adjacent iff `M₁ - M₂` has rank `1`. -/
def shortcodeGraph (ℓ n : ℕ) : SimpleGraph (Matrix (Fin ℓ) (Fin n) (ZMod 2)) where
  Adj M₁ M₂ := (M₁ - M₂).rank = 1
  symm := ⟨fun M₁ M₂ h ↦ by
    have hneg : M₂ - M₁ = -(M₁ - M₂) := by abel
    rw [hneg, ← neg_one_smul (ZMod 2) (M₁ - M₂)]
    simpa [Matrix.rank_smul_of_mem_nonZeroDivisors _ isUnit_one.neg.mem_nonZeroDivisors] using h⟩
  loopless := ⟨fun M h ↦ by simp at h⟩

/-- Adjacency characterization in `shortcodeGraph ℓ n`. -/
@[simp]
theorem shortcodeGraph_adj {ℓ n : ℕ} (M₁ M₂ : Matrix (Fin ℓ) (Fin n) (ZMod 2)) :
    (shortcodeGraph ℓ n).Adj M₁ M₂ ↔ (M₁ - M₂).rank = 1 := by
  rfl

/-- An affine linear labeling `M ↦ M *ᵥ z + u` on `Mat_{ℓ, n}(𝔽₂)`. -/
def shortcodeAffineLabeling {ℓ n : ℕ} (z : Fin n → ZMod 2) (u : Fin ℓ → ZMod 2) :
    Matrix (Fin ℓ) (Fin n) (ZMod 2) → (Fin ℓ → ZMod 2) :=
  fun M ↦ M *ᵥ z + u

/-- Evaluation of `shortcodeAffineLabeling`. -/
@[simp]
theorem shortcodeAffineLabeling_apply {ℓ n : ℕ} (z : Fin n → ZMod 2) (u : Fin ℓ → ZMod 2)
    (M : Matrix (Fin ℓ) (Fin n) (ZMod 2)) :
    shortcodeAffineLabeling z u M = M *ᵥ z + u := by
  rfl

/-- The row-wise evaluation labeling `F_f(M)_i = f(M_i)` for an affine linear function
`f(x) = x ⬝ᵥ z + c` on `𝔽₂ⁿ`. -/
def shortcodeRowEval (ℓ : ℕ) {n : ℕ} (z : Fin n → ZMod 2) (c : ZMod 2) :
    Matrix (Fin ℓ) (Fin n) (ZMod 2) → (Fin ℓ → ZMod 2) :=
  fun M i ↦ M i ⬝ᵥ z + c

/-- Evaluation of `shortcodeRowEval`. -/
@[simp]
theorem shortcodeRowEval_apply (ℓ : ℕ) {n : ℕ} (z : Fin n → ZMod 2) (c : ZMod 2)
    (M : Matrix (Fin ℓ) (Fin n) (ZMod 2)) (i : Fin ℓ) :
    shortcodeRowEval ℓ z c M i = M i ⬝ᵥ z + c := by
  rfl

/-- Acceptance predicate of Test 2 (2-to-2 Degree-2 Shortcode Consistency Test) on `(M, a, b)`. -/
def shortcode2to2Accepts {ℓ n : ℕ} (F : Matrix (Fin ℓ) (Fin n) (ZMod 2) → (Fin ℓ → ZMod 2))
    (M : Matrix (Fin ℓ) (Fin n) (ZMod 2)) (a : Fin ℓ → ZMod 2) (b : Fin n → ZMod 2) : Prop :=
  F (M + Matrix.vecMulVec a b) = F M ∨ F (M + Matrix.vecMulVec a b) = F M + a

/-- Characterization of `shortcode2to2Accepts`. -/
theorem shortcode2to2Accepts_iff {ℓ n : ℕ}
    (F : Matrix (Fin ℓ) (Fin n) (ZMod 2) → (Fin ℓ → ZMod 2))
    (M : Matrix (Fin ℓ) (Fin n) (ZMod 2)) (a : Fin ℓ → ZMod 2) (b : Fin n → ZMod 2) :
    shortcode2to2Accepts F M a b ↔
      F (M + Matrix.vecMulVec a b) = F M ∨ F (M + Matrix.vecMulVec a b) = F M + a := by
  rfl

/-- Acceptance probability of Test 2 (Degree-2 Shortcode Consistency Test) under uniform
`M ~ Mat_{ℓ, n}`, `a ~ 𝔽₂^ℓ`, `b ~ 𝔽₂^n`. -/
noncomputable def shortcode2to2TestProb {ℓ n : ℕ}
    (F : Matrix (Fin ℓ) (Fin n) (ZMod 2) → (Fin ℓ → ZMod 2)) : ℝ :=
  (Nat.card {t : Matrix (Fin ℓ) (Fin n) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin n → ZMod 2) //
      shortcode2to2Accepts F t.1 t.2.1 t.2.2} : ℝ) /
    (Nat.card (Matrix (Fin ℓ) (Fin n) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin n → ZMod 2)) : ℝ)

/-- Ratio formula for `shortcode2to2TestProb`. -/
theorem shortcode2to2TestProb_eq {ℓ n : ℕ}
    (F : Matrix (Fin ℓ) (Fin n) (ZMod 2) → (Fin ℓ → ZMod 2)) :
    shortcode2to2TestProb F =
      (Nat.card {t : Matrix (Fin ℓ) (Fin n) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin n → ZMod 2) //
          shortcode2to2Accepts F t.1 t.2.1 t.2.2} : ℝ) /
        (Nat.card (Matrix (Fin ℓ) (Fin n) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin n → ZMod 2)) : ℝ) := by
  rfl

/-- Acceptance probability of Test 3 (Unique Degree-2 Shortcode Consistency Test) under uniform
`M ~ Mat_{ℓ, n}`, `a ~ 𝔽₂^ℓ`, `b ~ 𝔽₂^n`. -/
noncomputable def shortcodeUniqueTestProb {ℓ n : ℕ}
    (F : Matrix (Fin ℓ) (Fin n) (ZMod 2) → (Fin ℓ → ZMod 2)) : ℝ :=
  (Nat.card {t : Matrix (Fin ℓ) (Fin n) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin n → ZMod 2) //
      F (t.1 + Matrix.vecMulVec t.2.1 t.2.2) = F t.1} : ℝ) /
    (Nat.card (Matrix (Fin ℓ) (Fin n) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin n → ZMod 2)) : ℝ)

/-- Ratio formula for `shortcodeUniqueTestProb`. -/
theorem shortcodeUniqueTestProb_eq {ℓ n : ℕ}
    (F : Matrix (Fin ℓ) (Fin n) (ZMod 2) → (Fin ℓ → ZMod 2)) :
    shortcodeUniqueTestProb F =
      (Nat.card {t : Matrix (Fin ℓ) (Fin n) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin n → ZMod 2) //
          F (t.1 + Matrix.vecMulVec t.2.1 t.2.2) = F t.1} : ℝ) /
        (Nat.card (Matrix (Fin ℓ) (Fin n) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin n → ZMod 2)) : ℝ) := by
  rfl

/-- The affine constraint set `{M ∈ Mat_{ℓ, n} | ∀ i, M *ᵥ q i = t i ∧ ∀ j, rL j ᵥ* M = sL j}`. -/
def shortcodeConstraintSet {ℓ n r₁ r₂ : ℕ}
    (q : Fin r₂ → Fin n → ZMod 2) (t : Fin r₂ → Fin ℓ → ZMod 2)
    (rL : Fin r₁ → Fin ℓ → ZMod 2) (sL : Fin r₁ → Fin n → ZMod 2) :
    Set (Matrix (Fin ℓ) (Fin n) (ZMod 2)) :=
  {M | (∀ i : Fin r₂, M *ᵥ q i = t i) ∧ (∀ j : Fin r₁, rL j ᵥ* M = sL j)}

/-- Membership characterization for `shortcodeConstraintSet`. -/
@[simp]
theorem mem_shortcodeConstraintSet {ℓ n r₁ r₂ : ℕ}
    {q : Fin r₂ → Fin n → ZMod 2} {t : Fin r₂ → Fin ℓ → ZMod 2}
    {rL : Fin r₁ → Fin ℓ → ZMod 2} {sL : Fin r₁ → Fin n → ZMod 2}
    {M : Matrix (Fin ℓ) (Fin n) (ZMod 2)} :
    M ∈ shortcodeConstraintSet q t rL sL ↔
      (∀ i : Fin r₂, M *ᵥ q i = t i) ∧ (∀ j : Fin r₁, rL j ᵥ* M = sL j) := by
  rfl

/-- Conditional agreement probability of `F` with `M ↦ M *ᵥ z + u` on a matrix subset `T`. -/
noncomputable def shortcodeAgreeOn {ℓ n : ℕ}
    (F : Matrix (Fin ℓ) (Fin n) (ZMod 2) → (Fin ℓ → ZMod 2))
    (z : Fin n → ZMod 2) (u : Fin ℓ → ZMod 2)
    (T : Set (Matrix (Fin ℓ) (Fin n) (ZMod 2))) : ℝ :=
  (Nat.card {M : Matrix (Fin ℓ) (Fin n) (ZMod 2) // M ∈ T ∧ F M = M *ᵥ z + u} : ℝ) /
    (Nat.card {M : Matrix (Fin ℓ) (Fin n) (ZMod 2) // M ∈ T} : ℝ)

/-- Ratio formula for `shortcodeAgreeOn`. -/
theorem shortcodeAgreeOn_eq {ℓ n : ℕ}
    (F : Matrix (Fin ℓ) (Fin n) (ZMod 2) → (Fin ℓ → ZMod 2))
    (z : Fin n → ZMod 2) (u : Fin ℓ → ZMod 2)
    (T : Set (Matrix (Fin ℓ) (Fin n) (ZMod 2))) :
    shortcodeAgreeOn F z u T =
      (Nat.card {M : Matrix (Fin ℓ) (Fin n) (ZMod 2) // M ∈ T ∧ F M = M *ᵥ z + u} : ℝ) /
        (Nat.card {M : Matrix (Fin ℓ) (Fin n) (ZMod 2) // M ∈ T} : ℝ) := by
  rfl

/-- **Hypothesis 4 (Degree-2 Shortcode Soundness Hypothesis, stated as an open conjecture in the
source paper)**: for every `δ > 0`, there exist `ε > 0` and `r > 0` such that for sufficiently
large `n ≫ ℓ`, any labeling passing the 2-to-2 Shortcode consistency test with probability at least
`δ` agrees with some affine function `M ↦ M *ᵥ z + u` on an `ε`-fraction of a matrix affine
subspace cut out by `r` right and `r` left linear constraints. -/
def ShortcodeSoundnessConjecture : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ ε : ℝ, 0 < ε ∧ ∃ r : ℕ, 0 < r ∧
    ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ F : Matrix (Fin ℓ) (Fin n) (ZMod 2) → (Fin ℓ → ZMod 2),
        shortcode2to2TestProb F ≥ δ →
        ∃ (q : Fin r → Fin n → ZMod 2) (t : Fin r → Fin ℓ → ZMod 2)
          (rL : Fin r → Fin ℓ → ZMod 2) (sL : Fin r → Fin n → ZMod 2)
          (z : Fin n → ZMod 2) (u : Fin ℓ → ZMod 2),
          shortcodeAgreeOn F z u (shortcodeConstraintSet q t rL sL) ≥ ε

/-- Unfolding characterization of `ShortcodeSoundnessConjecture`. -/
theorem shortcodeSoundnessConjecture_iff :
    ShortcodeSoundnessConjecture ↔
      ∀ δ : ℝ, 0 < δ →
        ∃ ε : ℝ, 0 < ε ∧ ∃ r : ℕ, 0 < r ∧
        ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
          ∀ F : Matrix (Fin ℓ) (Fin n) (ZMod 2) → (Fin ℓ → ZMod 2),
            shortcode2to2TestProb F ≥ δ →
            ∃ (q : Fin r → Fin n → ZMod 2) (t : Fin r → Fin ℓ → ZMod 2)
              (rL : Fin r → Fin ℓ → ZMod 2) (sL : Fin r → Fin n → ZMod 2)
              (z : Fin n → ZMod 2) (u : Fin ℓ → ZMod 2),
              shortcodeAgreeOn F z u (shortcodeConstraintSet q t rL sL) ≥ ε := by
  rfl

/-- **Hypothesis 13 (Soundness of Unique Degree-2 Shortcode Test, stated as an open conjecture in
the source paper)**: identical to Hypothesis 4 with Test 3 (`shortcodeUniqueTestProb`) in place of
Test 2 (`shortcode2to2TestProb`). -/
def ShortcodeUniqueSoundnessConjecture : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ δ : ℝ, 0 < δ ∧ ∃ r : ℕ, 0 < r ∧
    ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ F : Matrix (Fin ℓ) (Fin n) (ZMod 2) → (Fin ℓ → ZMod 2),
        shortcodeUniqueTestProb F ≥ η →
        ∃ (q : Fin r → Fin n → ZMod 2) (t : Fin r → Fin ℓ → ZMod 2)
          (rL : Fin r → Fin ℓ → ZMod 2) (sL : Fin r → Fin n → ZMod 2)
          (z : Fin n → ZMod 2) (u : Fin ℓ → ZMod 2),
          shortcodeAgreeOn F z u (shortcodeConstraintSet q t rL sL) ≥ δ

/-- Unfolding characterization of `ShortcodeUniqueSoundnessConjecture`. -/
theorem shortcodeUniqueSoundnessConjecture_iff :
    ShortcodeUniqueSoundnessConjecture ↔
      ∀ η : ℝ, 0 < η →
        ∃ δ : ℝ, 0 < δ ∧ ∃ r : ℕ, 0 < r ∧
        ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
          ∀ F : Matrix (Fin ℓ) (Fin n) (ZMod 2) → (Fin ℓ → ZMod 2),
            shortcodeUniqueTestProb F ≥ η →
            ∃ (q : Fin r → Fin n → ZMod 2) (t : Fin r → Fin ℓ → ZMod 2)
              (rL : Fin r → Fin ℓ → ZMod 2) (sL : Fin r → Fin n → ZMod 2)
              (z : Fin n → ZMod 2) (u : Fin ℓ → ZMod 2),
              shortcodeAgreeOn F z u (shortcodeConstraintSet q t rL sL) ≥ δ := by
  rfl

/-! ### 3. Small-Set Expansion and Nice Sets (§1.4) -/

/-- The random-walk staying probability `Pr_{v ~ S, v' ~ v}[v' ∈ S]` in a finite regular graph
`G` (evaluated as `|{(v, v') | v ∈ S, v' ∈ S, G.Adj v v'}| / |{(v, v') | v ∈ S, G.Adj v v'}|`). -/
noncomputable def graphStayProb {V : Type*} (G : SimpleGraph V) (S : Set V) : ℝ :=
  (Nat.card {p : V × V // p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2} : ℝ) /
    (Nat.card {p : V × V // p.1 ∈ S ∧ G.Adj p.1 p.2} : ℝ)

/-- Ratio formula for `graphStayProb`. -/
theorem graphStayProb_eq {V : Type*} (G : SimpleGraph V) (S : Set V) :
    graphStayProb G S =
      (Nat.card {p : V × V // p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2} : ℝ) /
        (Nat.card {p : V × V // p.1 ∈ S ∧ G.Adj p.1 p.2} : ℝ) := by
  rfl

/-- The edge expansion `Φ_G(S) = Pr_{v ~ S, v' ~ v}[v' ∉ S]` of a vertex subset `S` in a finite
regular graph `G`. -/
noncomputable def graphExpansion {V : Type*} (G : SimpleGraph V) (S : Set V) : ℝ :=
  (Nat.card {p : V × V // p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2} : ℝ) /
    (Nat.card {p : V × V // p.1 ∈ S ∧ G.Adj p.1 p.2} : ℝ)

/-- Ratio formula for `graphExpansion`. -/
theorem graphExpansion_eq {V : Type*} (G : SimpleGraph V) (S : Set V) :
    graphExpansion G S =
      (Nat.card {p : V × V // p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2} : ℝ) /
        (Nat.card {p : V × V // p.1 ∈ S ∧ G.Adj p.1 p.2} : ℝ) := by
  rfl

/-- For a finite graph `G` where every vertex in `S` has positive degree (so the edge denominator
is positive), `graphExpansion G S + graphStayProb G S = 1`. -/
theorem graphExpansion_add_graphStayProb {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V)
    (hne : Nonempty {p : V × V // p.1 ∈ S ∧ G.Adj p.1 p.2}) :
    graphExpansion G S + graphStayProb G S = 1 := by
  classical
  have hpart :
      Nat.card {p : V × V // p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2} +
      Nat.card {p : V × V // p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2} =
      Nat.card {p : V × V // p.1 ∈ S ∧ G.Adj p.1 p.2} := by
    let e : {p : V × V // p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2} ⊕
        {p : V × V // p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2} ≃
        {p : V × V // p.1 ∈ S ∧ G.Adj p.1 p.2} :=
      { toFun := Sum.elim (fun x ↦ ⟨x.1, x.2.1, x.2.2.2⟩) (fun x ↦ ⟨x.1, x.2.1, x.2.2.2⟩)
        invFun := fun x ↦ if h : x.1.2 ∈ S then Sum.inr ⟨x.1, x.2.1, h, x.2.2⟩
          else Sum.inl ⟨x.1, x.2.1, h, x.2.2⟩
        left_inv := fun x ↦ by
          rcases x with ⟨p, h1, h2, h3⟩ | ⟨p, h1, h2, h3⟩
          · simp [h2]
          · simp [h2]
        right_inv := fun ⟨p, h1, h2⟩ ↦ by
          by_cases h : p.2 ∈ S <;> simp [h] }
    rw [← Nat.card_sum, Nat.card_congr e]
  have hpos : (0 : ℝ) < (Nat.card {p : V × V // p.1 ∈ S ∧ G.Adj p.1 p.2} : ℝ) := by
    exact_mod_cast Nat.card_pos_iff.mpr ⟨hne, Subtype.finite⟩
  rw [graphExpansion, graphStayProb, ← add_div]
  have hcast :
      (Nat.card {p : V × V // p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2} : ℝ) +
      (Nat.card {p : V × V // p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2} : ℝ) =
      (Nat.card {p : V × V // p.1 ∈ S ∧ G.Adj p.1 p.2} : ℝ) := by
    exact_mod_cast hpart
  rw [hcast, div_self (ne_of_gt hpos)]

/-- Density `|S ∩ T| / |T|` of a subset `S` inside a subset `T`. -/
noncomputable def subsetDensity {α : Type*} (S T : Set α) : ℝ :=
  (Nat.card {x : α // x ∈ S ∧ x ∈ T} : ℝ) / (Nat.card {x : α // x ∈ T} : ℝ)

/-- Ratio formula for `subsetDensity`. -/
theorem subsetDensity_eq {α : Type*} (S T : Set α) :
    subsetDensity S T =
      (Nat.card {x : α // x ∈ S ∧ x ∈ T} : ℝ) / (Nat.card {x : α // x ∈ T} : ℝ) := by
  rfl

/-- **Definition 5 (Nice Sets in Grassmann Graph)**: a subset `S ⊆ 𝒱_ℓ` is `r`-nice if
`S = {V ∈ 𝒱_ℓ | Q ⊆ V ⊆ W}` for subspaces `Q, W ⊆ 𝔽₂ⁿ` with `dim Q + codim W = r`
(written `dim Q + (n - dim W) = r`). -/
def IsGrassmannNiceSet {ℓ n : ℕ} (r : ℕ) (S : Set (GrassmannVertex ℓ n)) : Prop :=
  ∃ (Q W : Submodule (ZMod 2) (Fin n → ZMod 2)),
    Module.finrank (ZMod 2) Q + (n - Module.finrank (ZMod 2) W) = r ∧
    S = grassmannNiceSet ℓ n Q W

/-- Characterization of `IsGrassmannNiceSet`. -/
theorem isGrassmannNiceSet_iff {ℓ n : ℕ} (r : ℕ) (S : Set (GrassmannVertex ℓ n)) :
    IsGrassmannNiceSet r S ↔
      ∃ (Q W : Submodule (ZMod 2) (Fin n → ZMod 2)),
        Module.finrank (ZMod 2) Q + (n - Module.finrank (ZMod 2) W) = r ∧
        S = grassmannNiceSet ℓ n Q W := by
  rfl

/-- **Hypothesis 6 (Grassmann Expansion Hypothesis, stated as an open conjecture in the source
paper)**: for every `η ∈ (0, 1)`, there exist `δ > 0` and `r : ℕ` such that for every `1 ≤ ℓ < n`
and nonempty `S ⊆ 𝒱_ℓ` with `Φ_{𝒢(ℓ, n)}(S) < η`, there exist subspaces `Q, W ⊆ 𝔽₂ⁿ` with
`dim Q + codim W ≤ r` and density `Pr_{V : Q ⊆ V ⊆ W}[V ∈ S] ≥ δ`. -/
def GrassmannExpansionConjecture : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 →
    ∃ δ : ℝ, 0 < δ ∧ ∃ r : ℕ,
      ∀ ℓ n : ℕ, 1 ≤ ℓ → ℓ < n →
        ∀ S : Set (GrassmannVertex ℓ n), S.Nonempty →
          graphExpansion (grassmannGraph ℓ n) S < η →
          ∃ (Q W : Submodule (ZMod 2) (Fin n → ZMod 2)),
            Module.finrank (ZMod 2) Q + (n - Module.finrank (ZMod 2) W) ≤ r ∧
            subsetDensity S (grassmannNiceSet ℓ n Q W) ≥ δ

/-- Unfolding characterization of `GrassmannExpansionConjecture`. -/
theorem grassmannExpansionConjecture_iff :
    GrassmannExpansionConjecture ↔
      ∀ η : ℝ, 0 < η → η < 1 →
        ∃ δ : ℝ, 0 < δ ∧ ∃ r : ℕ,
          ∀ ℓ n : ℕ, 1 ≤ ℓ → ℓ < n →
            ∀ S : Set (GrassmannVertex ℓ n), S.Nonempty →
              graphExpansion (grassmannGraph ℓ n) S < η →
              ∃ (Q W : Submodule (ZMod 2) (Fin n → ZMod 2)),
                Module.finrank (ZMod 2) Q + (n - Module.finrank (ZMod 2) W) ≤ r ∧
                subsetDensity S (grassmannNiceSet ℓ n Q W) ≥ δ := by
  rfl

/-- **Definition 7 (Nice Sets in Degree-2 Shortcode Graph)**: a subset `T ⊆ Mat_{ℓ, n}(𝔽₂)` is
`r`-nice if it is the intersection of a left affine subspace of codimension `r₁` (defined by `r₁`
linearly independent left constraints) and a right affine subspace of codimension `r₂` (defined by
`r₂` linearly independent right constraints) with `r₁ + r₂ = r`. -/
def IsShortcodeNiceSet {ℓ n : ℕ} (r : ℕ) (T : Set (Matrix (Fin ℓ) (Fin n) (ZMod 2))) : Prop :=
  ∃ (r₁ r₂ : ℕ), r₁ + r₂ = r ∧
    ∃ (q : Fin r₂ → Fin n → ZMod 2) (t : Fin r₂ → Fin ℓ → ZMod 2)
      (rL : Fin r₁ → Fin ℓ → ZMod 2) (sL : Fin r₁ → Fin n → ZMod 2),
      LinearIndependent (ZMod 2) q ∧ LinearIndependent (ZMod 2) rL ∧
      T = shortcodeConstraintSet q t rL sL

/-- Characterization of `IsShortcodeNiceSet`. -/
theorem isShortcodeNiceSet_iff {ℓ n : ℕ} (r : ℕ) (T : Set (Matrix (Fin ℓ) (Fin n) (ZMod 2))) :
    IsShortcodeNiceSet r T ↔
      ∃ (r₁ r₂ : ℕ), r₁ + r₂ = r ∧
        ∃ (q : Fin r₂ → Fin n → ZMod 2) (t : Fin r₂ → Fin ℓ → ZMod 2)
          (rL : Fin r₁ → Fin ℓ → ZMod 2) (sL : Fin r₁ → Fin n → ZMod 2),
          LinearIndependent (ZMod 2) q ∧ LinearIndependent (ZMod 2) rL ∧
          T = shortcodeConstraintSet q t rL sL := by
  rfl

/-- Staying probability `Pr_{M ~ S, a ~ 𝔽₂^ℓ, b ~ 𝔽₂^n}[M + a bᵀ ∈ S]` in `Mat_{ℓ, n}(𝔽₂)`. -/
noncomputable def shortcodeStayProb {ℓ n : ℕ}
    (S : Set (Matrix (Fin ℓ) (Fin n) (ZMod 2))) : ℝ :=
  (Nat.card {t : Matrix (Fin ℓ) (Fin n) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin n → ZMod 2) //
      t.1 ∈ S ∧ t.1 + Matrix.vecMulVec t.2.1 t.2.2 ∈ S} : ℝ) /
    (Nat.card {t : Matrix (Fin ℓ) (Fin n) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin n → ZMod 2) //
      t.1 ∈ S} : ℝ)

/-- Ratio formula for `shortcodeStayProb`. -/
theorem shortcodeStayProb_eq {ℓ n : ℕ}
    (S : Set (Matrix (Fin ℓ) (Fin n) (ZMod 2))) :
    shortcodeStayProb S =
      (Nat.card {t : Matrix (Fin ℓ) (Fin n) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin n → ZMod 2) //
          t.1 ∈ S ∧ t.1 + Matrix.vecMulVec t.2.1 t.2.2 ∈ S} : ℝ) /
        (Nat.card {t : Matrix (Fin ℓ) (Fin n) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin n → ZMod 2) //
          t.1 ∈ S} : ℝ) := by
  rfl

/-- **Hypothesis 8 (Shortcode Expansion Hypothesis, stated as an open conjecture in the source
paper)**: for every `η > 0`, there exist `δ > 0` and `r : ℕ` such that for every `1 ≤ ℓ, 1 ≤ n`
and nonempty `S ⊆ Mat_{ℓ, n}(𝔽₂)` with `Pr_{M ~ S, a, b}[M + a bᵀ ∈ S] ≥ η`, there exists a
nonempty `r'`-nice set `T` with `r' ≤ r` such that `|S ∩ T| ≥ δ |T|`. -/
def ShortcodeExpansionConjecture : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ δ : ℝ, 0 < δ ∧ ∃ r : ℕ,
      ∀ ℓ n : ℕ, 1 ≤ ℓ → 1 ≤ n →
        ∀ S : Set (Matrix (Fin ℓ) (Fin n) (ZMod 2)), S.Nonempty →
          shortcodeStayProb S ≥ η →
          ∃ r' ≤ r, ∃ T : Set (Matrix (Fin ℓ) (Fin n) (ZMod 2)),
            IsShortcodeNiceSet r' T ∧ T.Nonempty ∧ subsetDensity S T ≥ δ

/-- Unfolding characterization of `ShortcodeExpansionConjecture`. -/
theorem shortcodeExpansionConjecture_iff :
    ShortcodeExpansionConjecture ↔
      ∀ η : ℝ, 0 < η →
        ∃ δ : ℝ, 0 < δ ∧ ∃ r : ℕ,
          ∀ ℓ n : ℕ, 1 ≤ ℓ → 1 ≤ n →
            ∀ S : Set (Matrix (Fin ℓ) (Fin n) (ZMod 2)), S.Nonempty →
              shortcodeStayProb S ≥ η →
              ∃ r' ≤ r, ∃ T : Set (Matrix (Fin ℓ) (Fin n) (ZMod 2)),
                IsShortcodeNiceSet r' T ∧ T.Nonempty ∧ subsetDensity S T ≥ δ := by
  rfl

/-! ### 4. Degree-3 Shortcode Tensors and Test 4 (§1.6) -/

/-- The space `Ten_{ℓ, m, n}` of `ℓ × m × n` tensors over `𝔽₂`. -/
abbrev Tensor3 (ℓ m n : ℕ) : Type :=
  Fin ℓ → Fin m → Fin n → ZMod 2

/-- The rank-1 tensor `(a ⊗ b ⊗ c)(i, j, k) = a i * b j * c k`. -/
def rankOneTensor3 {ℓ m n : ℕ} (a : Fin ℓ → ZMod 2) (b : Fin m → ZMod 2)
    (c : Fin n → ZMod 2) : Tensor3 ℓ m n :=
  fun i j k ↦ a i * b j * c k

/-- Evaluation of `rankOneTensor3`. -/
@[simp]
theorem rankOneTensor3_apply {ℓ m n : ℕ} (a : Fin ℓ → ZMod 2) (b : Fin m → ZMod 2)
    (c : Fin n → ZMod 2) (i : Fin ℓ) (j : Fin m) (k : Fin n) :
    rankOneTensor3 a b c i j k = a i * b j * c k := by
  rfl

/-- The linear labeling `F_{y, z}(T)_i = ∑_{j, k} T(i, j, k) y_j z_k` for Test 4 (Lemma 12). -/
def degree3LinearLabeling (ℓ : ℕ) {m n : ℕ} (y : Fin m → ZMod 2) (z : Fin n → ZMod 2) :
    Tensor3 ℓ m n → (Fin ℓ → ZMod 2) :=
  fun T i ↦ ∑ j : Fin m, ∑ k : Fin n, T i j k * y j * z k

/-- Evaluation of `degree3LinearLabeling`. -/
@[simp]
theorem degree3LinearLabeling_apply (ℓ : ℕ) {m n : ℕ} (y : Fin m → ZMod 2) (z : Fin n → ZMod 2)
    (T : Tensor3 ℓ m n) (i : Fin ℓ) :
    degree3LinearLabeling ℓ y z T i = ∑ j : Fin m, ∑ k : Fin n, T i j k * y j * z k := by
  rfl

/-- Acceptance probability of Test 4 (Unique Degree-3 Shortcode Consistency Test) under uniform
`T ~ Ten_{ℓ, m, n}`, `a ~ 𝔽₂^ℓ`, `b ~ 𝔽₂^m`, `c ~ 𝔽₂^n`. -/
noncomputable def degree3UniqueTestProb {ℓ m n : ℕ}
    (F : Tensor3 ℓ m n → (Fin ℓ → ZMod 2)) : ℝ :=
  (Nat.card {t : Tensor3 ℓ m n × (Fin ℓ → ZMod 2) × (Fin m → ZMod 2) × (Fin n → ZMod 2) //
      F (t.1 + rankOneTensor3 t.2.1 t.2.2.1 t.2.2.2) = F t.1} : ℝ) /
    (Nat.card (Tensor3 ℓ m n × (Fin ℓ → ZMod 2) × (Fin m → ZMod 2) × (Fin n → ZMod 2)) : ℝ)

/-- Ratio formula for `degree3UniqueTestProb`. -/
theorem degree3UniqueTestProb_eq {ℓ m n : ℕ}
    (F : Tensor3 ℓ m n → (Fin ℓ → ZMod 2)) :
    degree3UniqueTestProb F =
      (Nat.card {t : Tensor3 ℓ m n × (Fin ℓ → ZMod 2) × (Fin m → ZMod 2) × (Fin n → ZMod 2) //
          F (t.1 + rankOneTensor3 t.2.1 t.2.2.1 t.2.2.2) = F t.1} : ℝ) /
        (Nat.card (Tensor3 ℓ m n × (Fin ℓ → ZMod 2) ×
          (Fin m → ZMod 2) × (Fin n → ZMod 2)) : ℝ) := by
  rfl

/-- Acceptance probability of Test 4 when `a` is drawn uniformly from nonzero vectors `𝔽₂^ℓ \ {0}`
and `b ~ 𝔽₂^m`, `c ~ 𝔽₂^n`. -/
noncomputable def degree3UniqueTestProbNonzeroA {ℓ m n : ℕ}
    (F : Tensor3 ℓ m n → (Fin ℓ → ZMod 2)) : ℝ :=
  (Nat.card {t : Tensor3 ℓ m n × {a : Fin ℓ → ZMod 2 // a ≠ 0} ×
        (Fin m → ZMod 2) × (Fin n → ZMod 2) //
      F (t.1 + rankOneTensor3 t.2.1.1 t.2.2.1 t.2.2.2) = F t.1} : ℝ) /
    (Nat.card (Tensor3 ℓ m n × {a : Fin ℓ → ZMod 2 // a ≠ 0} ×
        (Fin m → ZMod 2) × (Fin n → ZMod 2)) : ℝ)

/-- Ratio formula for `degree3UniqueTestProbNonzeroA`. -/
theorem degree3UniqueTestProbNonzeroA_eq {ℓ m n : ℕ}
    (F : Tensor3 ℓ m n → (Fin ℓ → ZMod 2)) :
    degree3UniqueTestProbNonzeroA F =
      (Nat.card {t : Tensor3 ℓ m n × {a : Fin ℓ → ZMod 2 // a ≠ 0} ×
            (Fin m → ZMod 2) × (Fin n → ZMod 2) //
          F (t.1 + rankOneTensor3 t.2.1.1 t.2.2.1 t.2.2.2) = F t.1} : ℝ) /
        (Nat.card (Tensor3 ℓ m n × {a : Fin ℓ → ZMod 2 // a ≠ 0} ×
            (Fin m → ZMod 2) × (Fin n → ZMod 2)) : ℝ) := by
  rfl

/-! ### 5. Subspace Projections and Grassmann-to-Shortcode Homomorphism (§3.1) -/

/-- Coordinate projection `𝔽₂ⁿ →ₗ[𝔽₂] (S → 𝔽₂)` restricting a vector to the coordinates in `S`. -/
def coordProj {n : ℕ} (S : Finset (Fin n)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2) where
  toFun v i := v i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `coordProj`. -/
@[simp]
theorem coordProj_apply {n : ℕ} (S : Finset (Fin n)) (v : Fin n → ZMod 2) (i : S) :
    coordProj S v i = v i.1 := by
  rfl

/-- **Definition 16 (Projection of a Subspace)**: `Proj_S(V)` is the subspace of `𝔽₂^{|S|}`
obtained by restricting every vector in `V` to the coordinate subset `S`. -/
def subspaceProj {n : ℕ} (S : Finset (Fin n)) (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (S → ZMod 2) :=
  V.map (coordProj S)

/-- Characterization of `subspaceProj`. -/
theorem subspaceProj_eq {n : ℕ} (S : Finset (Fin n)) (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    subspaceProj S V = V.map (coordProj S) := by
  rfl

/-- Projection of `𝔽₂ⁿ` onto its first `ℓ` coordinates (`ℓ ≤ n`). -/
def firstProj {ℓ n : ℕ} (hℓn : ℓ ≤ n) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) where
  toFun v i := v (Fin.castLE hℓn i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `firstProj`. -/
@[simp]
theorem firstProj_apply {ℓ n : ℕ} (hℓn : ℓ ≤ n) (v : Fin n → ZMod 2) (i : Fin ℓ) :
    firstProj hℓn v i = v (Fin.castLE hℓn i) := by
  rfl

/-- Projection of `𝔽₂ⁿ` onto its last `n - ℓ` coordinates (`ℓ ≤ n`). -/
def lastProj {ℓ n : ℕ} (hℓn : ℓ ≤ n) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n - ℓ) → ZMod 2) where
  toFun v j := v ⟨ℓ + j.1, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `lastProj`. -/
@[simp]
theorem lastProj_apply {ℓ n : ℕ} (hℓn : ℓ ≤ n) (v : Fin n → ZMod 2) (j : Fin (n - ℓ)) :
    lastProj hℓn v j = v ⟨ℓ + j.1, by omega⟩ := by
  rfl

/-- Concatenation of `x : 𝔽₂^ℓ` and `y : 𝔽₂^{n - ℓ}` into a vector in `𝔽₂ⁿ` (`ℓ ≤ n`). -/
def concatVec {ℓ n : ℕ} (hℓn : ℓ ≤ n) (x : Fin ℓ → ZMod 2) (y : Fin (n - ℓ) → ZMod 2) :
    Fin n → ZMod 2 :=
  fun k ↦ if h : k.1 < ℓ then x ⟨k.1, h⟩ else y ⟨k.1 - ℓ, by omega⟩

/-- First-`ℓ` projection of `concatVec` recovers `x`. -/
@[simp]
theorem firstProj_concatVec {ℓ n : ℕ} (hℓn : ℓ ≤ n)
    (x : Fin ℓ → ZMod 2) (y : Fin (n - ℓ) → ZMod 2) :
    firstProj hℓn (concatVec hℓn x y) = x := by
  ext i
  simp [concatVec, i.2]

/-- Last-`(n - ℓ)` projection of `concatVec` recovers `y`. -/
@[simp]
theorem lastProj_concatVec {ℓ n : ℕ} (hℓn : ℓ ≤ n)
    (x : Fin ℓ → ZMod 2) (y : Fin (n - ℓ) → ZMod 2) :
    lastProj hℓn (concatVec hℓn x y) = y := by
  ext j
  have hlt : ¬(ℓ + j.1 < ℓ) := by omega
  simp [concatVec, hlt]

/-- Reconstructing a vector from its first-`ℓ` and last-`(n - ℓ)` projections. -/
@[simp]
theorem concatVec_firstProj_lastProj {ℓ n : ℕ} (hℓn : ℓ ≤ n) (v : Fin n → ZMod 2) :
    concatVec hℓn (firstProj hℓn v) (lastProj hℓn v) = v := by
  ext k
  by_cases h : k.1 < ℓ
  · simp [concatVec, h]
  · simp only [concatVec, h, ↓reduceDIte, lastProj_apply]
    congr 1
    ext
    dsimp only
    omega

/-- `concatVec` is additive in both arguments. -/
theorem concatVec_add {ℓ n : ℕ} (hℓn : ℓ ≤ n)
    (x₁ x₂ : Fin ℓ → ZMod 2) (y₁ y₂ : Fin (n - ℓ) → ZMod 2) :
    concatVec hℓn (x₁ + x₂) (y₁ + y₂) = concatVec hℓn x₁ y₁ + concatVec hℓn x₂ y₂ := by
  ext k
  by_cases h : k.1 < ℓ <;> simp [concatVec, h]

/-- `concatVec` is scalar-linear in both arguments. -/
theorem concatVec_smul {ℓ n : ℕ} (hℓn : ℓ ≤ n) (c : ZMod 2)
    (x : Fin ℓ → ZMod 2) (y : Fin (n - ℓ) → ZMod 2) :
    concatVec hℓn (c • x) (c • y) = c • concatVec hℓn x y := by
  ext k
  by_cases h : k.1 < ℓ <;> simp [concatVec, h]

/-- Inner product of two concatenated vectors splits as the sum of inner products. -/
theorem dotProduct_concatVec {ℓ n : ℕ} (hℓn : ℓ ≤ n)
    (x₁ x₂ : Fin ℓ → ZMod 2) (y₁ y₂ : Fin (n - ℓ) → ZMod 2) :
    concatVec hℓn x₁ y₁ ⬝ᵥ concatVec hℓn x₂ y₂ = x₁ ⬝ᵥ x₂ + y₁ ⬝ᵥ y₂ := by
  classical
  let e : Fin ℓ ⊕ Fin (n - ℓ) ≃ Fin n :=
    { toFun := Sum.elim (Fin.castLE hℓn) (fun j ↦ ⟨ℓ + j.1, by omega⟩)
      invFun := fun k ↦ if h : k.1 < ℓ then Sum.inl ⟨k.1, h⟩
        else Sum.inr ⟨k.1 - ℓ, by omega⟩
      left_inv := fun s ↦ by
        rcases s with i | j
        · simp [i.2]
        · have h : ¬(ℓ + j.1 < ℓ) := by omega
          simp [h]
      right_inv := fun k ↦ by
        by_cases h : k.1 < ℓ
        · simp [h]
        · simp only [h, ↓reduceDIte, Sum.elim_inr]
          ext
          dsimp only
          omega }
  rw [dotProduct, dotProduct, dotProduct, ← Equiv.sum_comp e, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [e, concatVec, i.2]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h : ¬(ℓ + j.1 < ℓ) := by omega
    simp [e, concatVec, h]

/-- An ordered basis `B ∈ ℬ` of `𝔽₂ⁿ`, represented as the linear equivalence sending `B`-coordinates
to standard coordinates (so `B.symm` writes vectors in the `B`-basis). -/
abbrev BasisEquiv (n : ℕ) : Type :=
  (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)

/-- The set `𝒱_ℓ(B) ⊆ 𝒱_ℓ` of `ℓ`-dimensional subspaces whose projection onto the first `ℓ`
coordinates in basis `B` is full-dimensional. -/
def fullProjSet {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n) : Set (GrassmannVertex ℓ n) :=
  {V | (V.1.map B.symm.toLinearMap).map (firstProj hℓn) = ⊤}

/-- Membership characterization for `fullProjSet`. -/
@[simp]
theorem mem_fullProjSet {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n) (V : GrassmannVertex ℓ n) :
    V ∈ fullProjSet hℓn B ↔ (V.1.map B.symm.toLinearMap).map (firstProj hℓn) = ⊤ := by
  rfl

/-- The linear map `x ↦ (x, x ᵥ* M)` embedding `𝔽₂^ℓ` as the graph of `M` in `𝔽₂ⁿ`. -/
def graphEmbed {ℓ n : ℕ} (hℓn : ℓ ≤ n) (M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)) :
    (Fin ℓ → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun x := concatVec hℓn x (x ᵥ* M)
  map_add' x y := by rw [Matrix.add_vecMul, concatVec_add]
  map_smul' c x := by
    simp only [RingHom.id_apply, Matrix.smul_vecMul, concatVec_smul]

/-- Evaluation of `graphEmbed`. -/
@[simp]
theorem graphEmbed_apply {ℓ n : ℕ} (hℓn : ℓ ≤ n) (M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2))
    (x : Fin ℓ → ZMod 2) :
    graphEmbed hℓn M x = concatVec hℓn x (x ᵥ* M) := by
  rfl

/-- `graphEmbed hℓn M` is injective. -/
theorem graphEmbed_injective {ℓ n : ℕ} (hℓn : ℓ ≤ n)
    (M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)) :
    Function.Injective (graphEmbed hℓn M) := by
  intro x y h
  have := congrArg (firstProj hℓn) h
  simpa using this

/-- The inverse map `φ_B⁻¹ : Mat_{ℓ, n - ℓ}(𝔽₂) → 𝒱_ℓ` mapping a matrix `M` to the image under
`B` of the graph subspace `{(x, x ᵥ* M) | x ∈ 𝔽₂^ℓ}`. -/
def shortcodeToGrassmann {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)) : GrassmannVertex ℓ n :=
  ⟨(LinearMap.range (graphEmbed hℓn M)).map B.toLinearMap, by
    rw [LinearEquiv.finrank_map_eq,
      LinearMap.finrank_range_of_inj (graphEmbed_injective hℓn M),
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]⟩

/-- Underlying submodule of `shortcodeToGrassmann`. -/
@[simp]
theorem shortcodeToGrassmann_val {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)) :
    (shortcodeToGrassmann hℓn B M).1 = (LinearMap.range (graphEmbed hℓn M)).map B.toLinearMap := by
  rfl

/-- For any `V ∈ 𝒱_ℓ(B)`, the linear equivalence `V ≃ₗ[𝔽₂] 𝔽₂^ℓ` given by projecting `B⁻¹(V)`
onto the first `ℓ` coordinates. -/
noncomputable def fullProjEquiv {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (V : GrassmannVertex ℓ n) (hV : V ∈ fullProjSet hℓn B) :
    V.1 ≃ₗ[ZMod 2] (Fin ℓ → ZMod 2) := by
  let L : V.1 →ₗ[ZMod 2] (Fin ℓ → ZMod 2) :=
    (firstProj hℓn).comp (B.symm.toLinearMap.comp V.1.subtype)
  have hsurj : Function.Surjective L := by
    intro y
    have hy : y ∈ (V.1.map B.symm.toLinearMap).map (firstProj hℓn) := by
      have htop : (V.1.map B.symm.toLinearMap).map (firstProj hℓn) = ⊤ := hV
      rw [htop]
      trivial
    rcases Submodule.mem_map.mp hy with ⟨w, hw, hwy⟩
    rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, hwy⟩
  have hfin : Module.finrank (ZMod 2) V.1 = Module.finrank (ZMod 2) (Fin ℓ → ZMod 2) := by
    rw [V.2, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hinj : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj
  exact LinearEquiv.ofBijective L ⟨hinj, hsurj⟩

/-- Forward application of `fullProjEquiv`. -/
@[simp]
theorem fullProjEquiv_apply {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (V : GrassmannVertex ℓ n) (hV : V ∈ fullProjSet hℓn B) (v : V.1) :
    fullProjEquiv hℓn B V hV v = firstProj hℓn (B.symm v.1) := by
  rfl

/-- The `i`-th canonical basis vector `v_i ∈ V` for `V ∈ 𝒱_ℓ(B)`, uniquely characterized by
`firstProj (B⁻¹ v_i) = e_i`. -/
noncomputable def canonicalBasisVec {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (V : GrassmannVertex ℓ n) (hV : V ∈ fullProjSet hℓn B) (i : Fin ℓ) : V.1 :=
  (fullProjEquiv hℓn B V hV).symm (Pi.single i 1)

/-- The canonical basis vector projects to `e_i` on the first `ℓ` coordinates in basis `B`. -/
@[simp]
theorem firstProj_canonicalBasisVec {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (V : GrassmannVertex ℓ n) (hV : V ∈ fullProjSet hℓn B) (i : Fin ℓ) :
    firstProj hℓn (B.symm (canonicalBasisVec hℓn B V hV i).1) = Pi.single i 1 := by
  exact (fullProjEquiv hℓn B V hV).apply_symm_apply (Pi.single i 1)

/-- **Definition 17 (Homomorphism from `𝒢(ℓ, n)` into `𝒮_{ℓ, n - ℓ}`)**:
for `V ∈ 𝒱_ℓ(B)`, `φ_B(V)` is the `ℓ × (n - ℓ)` matrix whose `i`-th row is the projection of
`B⁻¹(v_i)` onto the last `n - ℓ` coordinates. -/
noncomputable def grassmannToShortcode {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (V : GrassmannVertex ℓ n) (hV : V ∈ fullProjSet hℓn B) :
    Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) :=
  Matrix.of fun i j ↦ lastProj hℓn (B.symm (canonicalBasisVec hℓn B V hV i).1) j

/-- Entry formula for `grassmannToShortcode`. -/
@[simp]
theorem grassmannToShortcode_apply {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (V : GrassmannVertex ℓ n) (hV : V ∈ fullProjSet hℓn B) (i : Fin ℓ) (j : Fin (n - ℓ)) :
    grassmannToShortcode hℓn B V hV i j =
      lastProj hℓn (B.symm (canonicalBasisVec hℓn B V hV i).1) j := by
  rfl

end Papers.lipics_itcs_2019_9

end

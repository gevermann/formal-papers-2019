module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Jafarzadeh, Cody Fleming, "Learning
   Model Predictive Control for Connected Autonomous Vehicles", arXiv:1908.02879v1,
   https://arxiv.org/abs/1908.02879. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_02879.ShortRangeLMPC
public import Papers.arxiv_1908_02879.UncertainChannel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonlinear Programming Reformulation and SR-LMPC Algorithm

Formalization under standard Lean axioms of Section IV-C (`lmpc_cavs.tex`, lines 248–285;
Eqs. (34), (34a)–(34g)) and Algorithm 1 (`Figures/sr-lmpc-algorithm.tex`, lines 1–21) of Hassan
Jafarzadeh and Cody Fleming, *Learning Model Predictive Control for Connected Autonomous Vehicles*
(`arXiv:1908.02879v1`):

1. **Complementarity reformulation of binary selectors (`IsDiagCompSelector`,
   `IsUpperTriCompSelector`)**:
   - Scalar equivalence `x ∈ {0, 1} ↔ 0 ≤ x ∧ x ≤ 1 ∧ x * (1 - x) = 0`
     (`binary_iff_unitInterval_and_diagComp`), selector equivalence
     `IsDiagCompSelector zeta ↔ IsBinarySimplexSelector zeta`
     (`isDiagCompSelector_iff_isBinarySimplexSelector`), and unique unit-entry characterization
     (`isDiagCompSelector_iff_existsUnique_one`).
   - Analysis of the literal upper-triangular complementarity condition
     `IsUpperTriCompSelector`: binarity (`isUpperTriCompSelector_implies_binary`), monotonicity
     in $\eta$ (`isUpperTriCompSelector_monotone_in_eta`), vanishing on all strict prefix
     indices $\eta < H$ (`isUpperTriCompSelector_forces_zero_of_lt`), and inclusion into
     `IsDiagCompSelector` (`isUpperTriCompSelector_implies_diag`).
2. **Uncertain-channel SR-LMPC MINLP vs NLP equivalence (`IsUncertainMinlpFeasible`,
   `IsUncertainDiagNlpFeasible`, `IsUncertainLiteralNlpFeasible`, `IsUncertainMinlpOptimal`,
   `IsUncertainDiagNlpOptimal`)**:
   - Exact feasibility and global optimality equivalences between the uncertain-channel MINLP and
     the repaired diagonal-complementarity NLP (`uncertainDiagNlp_feasible_iff_minlp`,
     `uncertainDiagNlp_optimal_iff_minlp`), plus discrete terminal-pair reduction
     (`uncertainDiagNlp_iff_discrete_terminal`).
   - Soundness of the literal printed NLP (`uncertainLiteralNlp_feasible_implies_minlp`) and its
     terminal-index restriction (`uncertainLiteralNlp_forces_last_terminal`).
3. **Iterative SR-LMPC outer/inner loop (`SrLmpcAlgoState`, `srLmpcAlgoInit`,
   `srLmpcAlgoInnerStep`, `srLmpcAlgoMarkConverged`)**:
   - State-transition formalization of Algorithm 1 with monotonicity
     $\mathcal{DS}^{L-1} \subseteq \mathcal{DS}^L$ (`srLmpcAlgoInnerStep_safeSet_subset`),
     iteration-counter increment (`srLmpcAlgoInnerStep_iterCount`), and preservation of
     safe-state and trajectory-feasibility invariants
     (`srLmpcAlgoInnerStep_preserves_safeSet_invariant`,
     `srLmpcAlgoInnerStep_safeSet_eq_dynamicSafeSet`).
4. **Concrete two-state longitudinal vehicle witness (`nlpWitness_diag_not_literal`,
   `nlpWitness_literal_and_algo_step`)**:
   - Jointly inhabited 2-state vehicle instance demonstrating the separation between diagonal and
     upper-triangular complementarity and strict dynamic safe-set expansion across Algorithm 1.

## Main declarations

- `Papers.arxiv_1908_02879.IsDiagCompSelector`,
  `Papers.arxiv_1908_02879.IsUpperTriCompSelector`.
- `Papers.arxiv_1908_02879.binary_iff_unitInterval_and_diagComp`,
  `Papers.arxiv_1908_02879.isDiagCompSelector_iff_isBinarySimplexSelector`,
  `Papers.arxiv_1908_02879.isDiagCompSelector_iff_existsUnique_one`,
  `Papers.arxiv_1908_02879.isUpperTriCompSelector_implies_binary`,
  `Papers.arxiv_1908_02879.isUpperTriCompSelector_monotone_in_eta`,
  `Papers.arxiv_1908_02879.isUpperTriCompSelector_forces_zero_of_lt`,
  `Papers.arxiv_1908_02879.isUpperTriCompSelector_implies_diag`.
- `Papers.arxiv_1908_02879.SrLmpcSpec.withEffectiveHorizon`,
  `Papers.arxiv_1908_02879.IsUncertainMinlpFeasible`,
  `Papers.arxiv_1908_02879.IsUncertainDiagNlpFeasible`,
  `Papers.arxiv_1908_02879.IsUncertainLiteralNlpFeasible`,
  `Papers.arxiv_1908_02879.IsUncertainMinlpOptimal`,
  `Papers.arxiv_1908_02879.IsUncertainDiagNlpOptimal`.
- `Papers.arxiv_1908_02879.uncertainDiagNlp_feasible_iff_minlp`,
  `Papers.arxiv_1908_02879.uncertainDiagNlp_optimal_iff_minlp`,
  `Papers.arxiv_1908_02879.uncertainLiteralNlp_feasible_implies_minlp`,
  `Papers.arxiv_1908_02879.uncertainLiteralNlp_forces_last_terminal`,
  `Papers.arxiv_1908_02879.uncertainDiagNlp_terminal_selection_eq`,
  `Papers.arxiv_1908_02879.uncertainDiagNlp_iff_discrete_terminal`.
- `Papers.arxiv_1908_02879.SrLmpcAlgoState`,
  `Papers.arxiv_1908_02879.srLmpcAlgoInit`,
  `Papers.arxiv_1908_02879.srLmpcAlgoInnerStep`,
  `Papers.arxiv_1908_02879.srLmpcAlgoMarkConverged`,
  `Papers.arxiv_1908_02879.srLmpcAlgoAppliedControl`,
  `Papers.arxiv_1908_02879.srLmpcAlgoInnerStep_safeSet_subset`,
  `Papers.arxiv_1908_02879.srLmpcAlgoInnerStep_iterCount`,
  `Papers.arxiv_1908_02879.srLmpcAlgoInnerStep_preserves_safeSet_invariant`.

## Source correspondence

In `lmpc_cavs.tex` (Section IV-C, lines 248–285) and `Figures/sr-lmpc-algorithm.tex` (lines 1–21):
- **Diagonal complementarity reformulation (Eqs. (34e), (34g), and diagonal restriction of
  Eq. (34f))**: `IsDiagCompSelector`, `binary_iff_unitInterval_and_diagComp`,
  `isDiagCompSelector_iff_isBinarySimplexSelector`, `isDiagCompSelector_iff_existsUnique_one`.
- **Literal printed upper-triangular complementarity (Eq. (34f))**: `IsUpperTriCompSelector`,
  `isUpperTriCompSelector_implies_binary`, `isUpperTriCompSelector_monotone_in_eta`,
  `isUpperTriCompSelector_forces_zero_of_lt`, `isUpperTriCompSelector_implies_diag`.
- **Uncertain-channel NLP problem (Eqs. (34), (34a)–(34g))**: `IsUncertainMinlpFeasible`,
  `IsUncertainDiagNlpFeasible`, `IsUncertainLiteralNlpFeasible`, `IsUncertainMinlpOptimal`,
  `IsUncertainDiagNlpOptimal`, `uncertainDiagNlp_feasible_iff_minlp`,
  `uncertainDiagNlp_optimal_iff_minlp`, `uncertainLiteralNlp_feasible_implies_minlp`,
  `uncertainLiteralNlp_forces_last_terminal`.
- **SR-LMPC algorithm (Algorithm 1, `Figures/sr-lmpc-algorithm.tex`, lines 1–21)**:
  `SrLmpcAlgoState`, `srLmpcAlgoInit`, `srLmpcAlgoInnerStep`, `srLmpcAlgoMarkConverged`,
  `srLmpcAlgoAppliedControl`, `srLmpcAlgoInnerStep_safeSet_subset`,
  `srLmpcAlgoInnerStep_iterCount`, `srLmpcAlgoInnerStep_preserves_safeSet_invariant`.

## Formalization notes

- **Upper-triangular complementarity over-constraint (Section IV-C, Eq. (34f), `lmpc_cavs.tex`,
  line 265)**: In Eq. (34f), the binary constraint $\zeta_i^\ell(\eta) \in \{0, 1\}$ is replaced by
  $\zeta_i^\ell(\eta)(1 - \zeta_i^\ell(\eta')) = 0$ for all $\eta' \ge \eta$, alongside
  $0 \le \zeta_i^\ell(\eta) \le 1$ (Eq. (34g)) and
  $\sum_{\ell=0}^{L-1} \sum_{\eta=0}^{N_i(t)} \zeta_i^\ell(\eta) = 1$ (Eq. (34e)). Whenever
  $H = N_i(t) \ge 1$ and $\zeta_i^\ell(\eta) > 0$ for some $\eta < H$, upper-triangular
  complementarity with $\eta' = H$ forces $\zeta_i^\ell(\eta) = \zeta_i^\ell(H) = 1$, giving total
  sum $\ge 2 > 1$ (`isUpperTriCompSelector_forces_zero_of_lt`). Consequently,
  `IsUncertainLiteralNlpFeasible` forces the terminal state to match only the final horizon step
  $\eta = H$ (`uncertainLiteralNlp_forces_last_terminal`), excluding all intermediate safe-set
  states $\eta < H$ (`nlpWitness_diag_not_literal`). Restricting complementarity to the diagonal
  $\eta' = \eta$ (`IsDiagCompSelector`) restores exact feasibility and global optimality
  equivalence with the uncertain-channel MINLP (`uncertainDiagNlp_feasible_iff_minlp`,
  `uncertainDiagNlp_optimal_iff_minlp`).
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_1908_02879

/-! ### Complementarity Reformulation of Binary Selectors -/

section ComplementaritySelectors

/-- Diagonal complementarity simplex selector predicate: unit-interval bounds, diagonal
complementarity `zeta ℓ η * (1 - zeta ℓ η) = 0`, and unit simplex sum. -/
def IsDiagCompSelector {L H : ℕ} (zeta : Fin L → Fin (H + 1) → ℝ) : Prop :=
  (∀ ℓ : Fin L, ∀ η : Fin (H + 1), 0 ≤ zeta ℓ η ∧ zeta ℓ η ≤ 1) ∧
  (∀ ℓ : Fin L, ∀ η : Fin (H + 1), zeta ℓ η * (1 - zeta ℓ η) = 0) ∧
  (∑ ℓ : Fin L, ∑ η : Fin (H + 1), zeta ℓ η = 1)

/-- Pointwise equivalence for `IsDiagCompSelector`. -/
@[simp, grind =]
lemma isDiagCompSelector_iff {L H : ℕ} {zeta : Fin L → Fin (H + 1) → ℝ} :
    IsDiagCompSelector zeta ↔
      (∀ ℓ : Fin L, ∀ η : Fin (H + 1), 0 ≤ zeta ℓ η ∧ zeta ℓ η ≤ 1) ∧
      (∀ ℓ : Fin L, ∀ η : Fin (H + 1), zeta ℓ η * (1 - zeta ℓ η) = 0) ∧
      (∑ ℓ : Fin L, ∑ η : Fin (H + 1), zeta ℓ η = 1) := Iff.rfl

/-- Upper-triangular complementarity simplex selector predicate: unit-interval bounds,
upper-triangular complementarity `zeta ℓ η * (1 - zeta ℓ η') = 0` for `η ≤ η'`, and unit
simplex sum. -/
def IsUpperTriCompSelector {L H : ℕ} (zeta : Fin L → Fin (H + 1) → ℝ) : Prop :=
  (∀ ℓ : Fin L, ∀ η : Fin (H + 1), 0 ≤ zeta ℓ η ∧ zeta ℓ η ≤ 1) ∧
  (∀ ℓ : Fin L, ∀ η η' : Fin (H + 1), η ≤ η' → zeta ℓ η * (1 - zeta ℓ η') = 0) ∧
  (∑ ℓ : Fin L, ∑ η : Fin (H + 1), zeta ℓ η = 1)

/-- Pointwise equivalence for `IsUpperTriCompSelector`. -/
@[simp, grind =]
lemma isUpperTriCompSelector_iff {L H : ℕ} {zeta : Fin L → Fin (H + 1) → ℝ} :
    IsUpperTriCompSelector zeta ↔
      (∀ ℓ : Fin L, ∀ η : Fin (H + 1), 0 ≤ zeta ℓ η ∧ zeta ℓ η ≤ 1) ∧
      (∀ ℓ : Fin L, ∀ η η' : Fin (H + 1), η ≤ η' → zeta ℓ η * (1 - zeta ℓ η') = 0) ∧
      (∑ ℓ : Fin L, ∑ η : Fin (H + 1), zeta ℓ η = 1) := Iff.rfl

/-- Scalar binarity `x ∈ {0, 1}` is equivalent to unit-interval bounds together with diagonal
complementarity `x * (1 - x) = 0`. -/
theorem binary_iff_unitInterval_and_diagComp (x : ℝ) :
    (x = 0 ∨ x = 1) ↔ (0 ≤ x ∧ x ≤ 1 ∧ x * (1 - x) = 0) := by
  constructor
  · rintro (rfl | rfl) <;> norm_num
  · rintro ⟨_, _, hmul⟩
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1).symm

/-- Exact equivalence between diagonal complementarity selectors `IsDiagCompSelector` and binary
simplex selectors `IsBinarySimplexSelector`. -/
theorem isDiagCompSelector_iff_isBinarySimplexSelector {L H : ℕ}
    (zeta : Fin L → Fin (H + 1) → ℝ) :
    IsDiagCompSelector zeta ↔ IsBinarySimplexSelector zeta := by
  rw [isDiagCompSelector_iff, isBinarySimplexSelector_iff]
  constructor
  · rintro ⟨hbox, hcomp, hsum⟩
    exact ⟨fun ℓ η ↦ (binary_iff_unitInterval_and_diagComp (zeta ℓ η)).mpr
      ⟨(hbox ℓ η).1, (hbox ℓ η).2, hcomp ℓ η⟩, hsum⟩
  · rintro ⟨hbin, hsum⟩
    refine ⟨fun ℓ η ↦ ?_, fun ℓ η ↦ ?_, hsum⟩
    · have h := (binary_iff_unitInterval_and_diagComp (zeta ℓ η)).mp (hbin ℓ η)
      exact ⟨h.1, h.2.1⟩
    · exact ((binary_iff_unitInterval_and_diagComp (zeta ℓ η)).mp (hbin ℓ η)).2.2

/-- A selector satisfies `IsDiagCompSelector` iff it equals `1` at a unique index pair
`p : Fin L × Fin (H + 1)` and vanishes at all other index pairs. -/
theorem isDiagCompSelector_iff_existsUnique_one {L H : ℕ}
    (zeta : Fin L → Fin (H + 1) → ℝ) :
    IsDiagCompSelector zeta ↔
      ∃! p : Fin L × Fin (H + 1), zeta p.1 p.2 = 1 ∧ ∀ q ≠ p, zeta q.1 q.2 = 0 := by
  rw [isDiagCompSelector_iff_isBinarySimplexSelector, isBinarySimplexSelector_iff]
  constructor
  · rintro ⟨hbin, hsum⟩
    have hsum' : (∑ p : Fin L × Fin (H + 1), zeta p.1 p.2) = 1 := by
      rw [Fintype.sum_prod_type]; exact hsum
    exact existsUnique_one_of_binary_simplex (fun p : Fin L × Fin (H + 1) ↦ zeta p.1 p.2)
      (fun p ↦ hbin p.1 p.2) hsum'
  · rintro ⟨pStar, ⟨hp1, hp0⟩, _⟩
    refine ⟨fun ℓ η ↦ ?_, ?_⟩
    · by_cases h : (ℓ, η) = pStar
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact Or.inr hp1
      · exact Or.inl (hp0 (ℓ, η) h)
    · have hsum_prod : (∑ p : Fin L × Fin (H + 1), zeta p.1 p.2) = 1 := by
        rw [← Finset.add_sum_erase Finset.univ (fun p : Fin L × Fin (H + 1) ↦ zeta p.1 p.2)
          (Finset.mem_univ pStar)]
        have hrest : (∑ q ∈ Finset.univ.erase pStar, zeta q.1 q.2) = 0 :=
          Finset.sum_eq_zero fun q hq ↦ hp0 q (Finset.ne_of_mem_erase hq)
        rw [hrest, add_zero, hp1]
      have hswap : (∑ ℓ : Fin L, ∑ η : Fin (H + 1), zeta ℓ η) =
          ∑ p : Fin L × Fin (H + 1), zeta p.1 p.2 :=
        (Fintype.sum_prod_type (fun p : Fin L × Fin (H + 1) ↦ zeta p.1 p.2)).symm
      rw [hswap]; exact hsum_prod

/-- Every upper-triangular complementarity selector takes only binary values `0` or `1`. -/
theorem isUpperTriCompSelector_implies_binary {L H : ℕ}
    {zeta : Fin L → Fin (H + 1) → ℝ} (h : IsUpperTriCompSelector zeta) :
    ∀ (ℓ : Fin L) (η : Fin (H + 1)), zeta ℓ η = 0 ∨ zeta ℓ η = 1 := fun ℓ η ↦
  (binary_iff_unitInterval_and_diagComp (zeta ℓ η)).mpr
    ⟨(h.1 ℓ η).1, (h.1 ℓ η).2, h.2.1 ℓ η η le_rfl⟩

/-- Every upper-triangular complementarity selector is monotone nondecreasing in `η`. -/
theorem isUpperTriCompSelector_monotone_in_eta {L H : ℕ}
    {zeta : Fin L → Fin (H + 1) → ℝ} (h : IsUpperTriCompSelector zeta) :
    ∀ (ℓ : Fin L) {η η' : Fin (H + 1)}, η ≤ η' → zeta ℓ η ≤ zeta ℓ η' := by
  intro ℓ η η' hle
  calc zeta ℓ η = zeta ℓ η * zeta ℓ η' := by linarith [h.2.1 ℓ η η' hle]
    _ ≤ 1 * zeta ℓ η' := mul_le_mul_of_nonneg_right (h.1 ℓ η).2 (h.1 ℓ η').1
    _ = zeta ℓ η' := one_mul (zeta ℓ η')

/-- Upper-triangular complementarity with the unit simplex sum forces every entry with
`η.val < H` to vanish. -/
theorem isUpperTriCompSelector_forces_zero_of_lt {L H : ℕ}
    {zeta : Fin L → Fin (H + 1) → ℝ} (h : IsUpperTriCompSelector zeta)
    (ℓ : Fin L) (η : Fin (H + 1)) (hη : η.val < H) : zeta ℓ η = 0 := by
  by_contra hne
  have h1 : zeta ℓ η = 1 := (isUpperTriCompSelector_implies_binary h ℓ η).resolve_left hne
  have hmono : zeta ℓ η ≤ zeta ℓ (Fin.last H) :=
    isUpperTriCompSelector_monotone_in_eta h ℓ (Fin.le_last η)
  have hlast1 : zeta ℓ (Fin.last H) = 1 :=
    le_antisymm (h.1 ℓ (Fin.last H)).2 (by linarith)
  have hpair_ne : (ℓ, η) ≠ (ℓ, Fin.last H) := by
    intro heq
    have hval : η.val = (Fin.last H).val := congrArg (fun p ↦ p.2.val) heq
    rw [Fin.val_last] at hval; omega
  have hsum_le :
      (∑ p ∈ ({(ℓ, η), (ℓ, Fin.last H)} : Finset (Fin L × Fin (H + 1))), zeta p.1 p.2) ≤
        ∑ p : Fin L × Fin (H + 1), zeta p.1 p.2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ ↦ (h.1 p.1 p.2).1
  rw [Finset.sum_pair hpair_ne, h1, hlast1, Fintype.sum_prod_type, h.2.2] at hsum_le
  linarith

/-- Every upper-triangular complementarity selector satisfies diagonal complementarity. -/
theorem isUpperTriCompSelector_implies_diag {L H : ℕ}
    {zeta : Fin L → Fin (H + 1) → ℝ} (h : IsUpperTriCompSelector zeta) :
    IsDiagCompSelector zeta :=
  ⟨h.1, fun ℓ η ↦ h.2.1 ℓ η η le_rfl, h.2.2⟩

/-- Every `indicatorSelector ℓStar ηStar` satisfies `IsDiagCompSelector`. -/
theorem isDiagCompSelector_indicatorSelector {L H : ℕ}
    (ℓStar : Fin L) (ηStar : Fin (H + 1)) :
    IsDiagCompSelector (indicatorSelector ℓStar ηStar) :=
  (isDiagCompSelector_iff_isBinarySimplexSelector _).mpr
    (isBinarySimplexSelector_indicatorSelector ℓStar ηStar)

/-- Selecting `Fin.last H` via `indicatorSelector ℓStar (Fin.last H)` satisfies
`IsUpperTriCompSelector`. -/
theorem isUpperTriCompSelector_indicatorSelector_last {L H : ℕ} (ℓStar : Fin L) :
    IsUpperTriCompSelector (indicatorSelector ℓStar (Fin.last H)) := by
  have hdiag := isDiagCompSelector_indicatorSelector ℓStar (Fin.last H)
  refine ⟨hdiag.1, fun ℓ η η' hle ↦ ?_, hdiag.2.2⟩
  by_cases h : ℓ = ℓStar ∧ η = Fin.last H
  · rcases h with ⟨rfl, rfl⟩
    have hlast : η' = Fin.last H := le_antisymm (Fin.le_last η') hle
    subst hlast; simp [indicatorSelector_apply_self]
  · have hne : (ℓ, η) ≠ (ℓStar, Fin.last H) := fun heq ↦
      h ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    rw [indicatorSelector_apply_ne hne, zero_mul]

/-- Characterization of `IsUpperTriCompSelector` as unique selection at `Fin.last H`. -/
theorem isUpperTriCompSelector_iff_existsUnique_last {L H : ℕ}
    (zeta : Fin L → Fin (H + 1) → ℝ) :
    IsUpperTriCompSelector zeta ↔
      ∃! ℓStar : Fin L, zeta ℓStar (Fin.last H) = 1 ∧
        ∀ ℓ η, (ℓ, η) ≠ (ℓStar, Fin.last H) → zeta ℓ η = 0 := by
  constructor
  · intro h
    obtain ⟨⟨ℓStar, ηStar⟩, ⟨hp1, hp0⟩, huniq⟩ :=
      (isDiagCompSelector_iff_existsUnique_one zeta).mp (isUpperTriCompSelector_implies_diag h)
    have hnotlt : ¬ (ηStar.val < H) := fun hlt ↦ by
      have h0 := isUpperTriCompSelector_forces_zero_of_lt h ℓStar ηStar hlt; linarith
    have hlt_succ : ηStar.val < H + 1 := ηStar.isLt
    have hη_eq : ηStar = Fin.last H := Fin.ext (by rw [Fin.val_last]; omega)
    subst hη_eq
    refine ⟨ℓStar, ⟨hp1, fun ℓ η hne ↦ hp0 (ℓ, η) hne⟩, fun ℓ' ⟨hℓ'1, hℓ'0⟩ ↦ ?_⟩
    exact congrArg Prod.fst (huniq (ℓ', Fin.last H) ⟨hℓ'1, fun q hq ↦ hℓ'0 q.1 q.2 hq⟩)
  · rintro ⟨ℓStar, ⟨h1, h0⟩, _⟩
    have heq : zeta = indicatorSelector ℓStar (Fin.last H) := by
      funext ℓ η
      by_cases h : (ℓ, η) = (ℓStar, Fin.last H)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rw [h1, indicatorSelector_apply_self]
      · rw [h0 ℓ η h, indicatorSelector_apply_ne h]
    rw [heq]; exact isUpperTriCompSelector_indicatorSelector_last ℓStar

end ComplementaritySelectors

/-! ### Uncertain-Channel SR-LMPC MINLP vs NLP Equivalence -/

section UncertainNlpEquivalence

/-- Restrict a nominal horizon-`N` specification `spec` to an effective horizon `H ≤ N` paired
with communication-aware backward cost-to-go values `commHistCost`. -/
def SrLmpcSpec.withEffectiveHorizon {n m d N nu L : ℕ} (spec : SrLmpcSpec n m d N nu L)
    (H : ℕ) (hH : H ≤ N) (commHistCost : Fin L → Fin (H + 1) → ℝ) :
    SrLmpcSpec n m d H nu L where
  step := spec.step; pos := spec.pos; vel := spec.vel; xInit := spec.xInit
  xLead := spec.xLead; P1 := spec.P1; P2 := spec.P2; ttcMin := spec.ttcMin
  xMin := spec.xMin; xMax := spec.xMax; uMin := spec.uMin; uMax := spec.uMax
  histStates := fun ℓ η ↦
    spec.histStates ℓ ⟨η.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ η.isLt) hH)⟩
  histCostToGo := commHistCost

section WithEffectiveHorizonAPI

variable {n m d N nu L : ℕ} (spec : SrLmpcSpec n m d N nu L)
  (H : ℕ) (hH : H ≤ N) (commHistCost : Fin L → Fin (H + 1) → ℝ)

/-- Definitional unfolding of `SrLmpcSpec.withEffectiveHorizon`. -/
theorem SrLmpcSpec.withEffectiveHorizon_def :
    spec.withEffectiveHorizon H hH commHistCost =
      { step := spec.step, pos := spec.pos, vel := spec.vel, xInit := spec.xInit,
        xLead := spec.xLead, P1 := spec.P1, P2 := spec.P2, ttcMin := spec.ttcMin,
        xMin := spec.xMin, xMax := spec.xMax, uMin := spec.uMin, uMax := spec.uMax,
        histStates := fun ℓ η ↦
          spec.histStates ℓ
            ⟨η.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ η.isLt) hH)⟩,
        histCostToGo := commHistCost } := rfl

/-- Transition-map projection of `SrLmpcSpec.withEffectiveHorizon`. -/
@[simp, grind =] lemma SrLmpcSpec.withEffectiveHorizon_step :
    (spec.withEffectiveHorizon H hH commHistCost).step = spec.step := rfl

/-- Position-readout projection of `SrLmpcSpec.withEffectiveHorizon`. -/
@[simp, grind =] lemma SrLmpcSpec.withEffectiveHorizon_pos :
    (spec.withEffectiveHorizon H hH commHistCost).pos = spec.pos := rfl

/-- Velocity-readout projection of `SrLmpcSpec.withEffectiveHorizon`. -/
@[simp, grind =] lemma SrLmpcSpec.withEffectiveHorizon_vel :
    (spec.withEffectiveHorizon H hH commHistCost).vel = spec.vel := rfl

/-- Initial-state projection of `SrLmpcSpec.withEffectiveHorizon`. -/
@[simp, grind =] lemma SrLmpcSpec.withEffectiveHorizon_xInit :
    (spec.withEffectiveHorizon H hH commHistCost).xInit = spec.xInit := rfl

/-- Preceding-vehicle trajectory projection of `SrLmpcSpec.withEffectiveHorizon`. -/
@[simp, grind =] lemma SrLmpcSpec.withEffectiveHorizon_xLead :
    (spec.withEffectiveHorizon H hH commHistCost).xLead = spec.xLead := rfl

/-- Preceding-vehicle tracking weight projection of `SrLmpcSpec.withEffectiveHorizon`. -/
@[simp, grind =] lemma SrLmpcSpec.withEffectiveHorizon_P1 :
    (spec.withEffectiveHorizon H hH commHistCost).P1 = spec.P1 := rfl

/-- Control effort weight projection of `SrLmpcSpec.withEffectiveHorizon`. -/
@[simp, grind =] lemma SrLmpcSpec.withEffectiveHorizon_P2 :
    (spec.withEffectiveHorizon H hH commHistCost).P2 = spec.P2 := rfl

/-- Minimum TTC threshold projection of `SrLmpcSpec.withEffectiveHorizon`. -/
@[simp, grind =] lemma SrLmpcSpec.withEffectiveHorizon_ttcMin :
    (spec.withEffectiveHorizon H hH commHistCost).ttcMin = spec.ttcMin := rfl

/-- Lower state box-bound projection of `SrLmpcSpec.withEffectiveHorizon`. -/
@[simp, grind =] lemma SrLmpcSpec.withEffectiveHorizon_xMin :
    (spec.withEffectiveHorizon H hH commHistCost).xMin = spec.xMin := rfl

/-- Upper state box-bound projection of `SrLmpcSpec.withEffectiveHorizon`. -/
@[simp, grind =] lemma SrLmpcSpec.withEffectiveHorizon_xMax :
    (spec.withEffectiveHorizon H hH commHistCost).xMax = spec.xMax := rfl

/-- Lower control box-bound projection of `SrLmpcSpec.withEffectiveHorizon`. -/
@[simp, grind =] lemma SrLmpcSpec.withEffectiveHorizon_uMin :
    (spec.withEffectiveHorizon H hH commHistCost).uMin = spec.uMin := rfl

/-- Upper control box-bound projection of `SrLmpcSpec.withEffectiveHorizon`. -/
@[simp, grind =] lemma SrLmpcSpec.withEffectiveHorizon_uMax :
    (spec.withEffectiveHorizon H hH commHistCost).uMax = spec.uMax := rfl

/-- Stored historical state trajectories projection of `SrLmpcSpec.withEffectiveHorizon`. -/
@[simp, grind =] lemma SrLmpcSpec.withEffectiveHorizon_histStates :
    (spec.withEffectiveHorizon H hH commHistCost).histStates =
      fun ℓ η ↦
        spec.histStates ℓ
          ⟨η.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ η.isLt) hH)⟩ := rfl

/-- Stored historical cost-to-go projection of `SrLmpcSpec.withEffectiveHorizon`. -/
@[simp, grind =] lemma SrLmpcSpec.withEffectiveHorizon_histCostToGo :
    (spec.withEffectiveHorizon H hH commHistCost).histCostToGo = commHistCost := rfl

end WithEffectiveHorizonAPI

/-- Feasibility predicate `IsUncertainMinlpFeasible spec deadZone u zeta` for the
uncertain-channel SR-LMPC mixed-integer nonlinear program. -/
def IsUncertainMinlpFeasible {n m d H nu L : ℕ} (spec : SrLmpcSpec n m d H nu L)
    (deadZone : Fin (nu + 1) → Set (EuclideanSpace ℝ (Fin n)))
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) (zeta : Fin L → Fin (H + 1) → ℝ) : Prop :=
  IsSrLmpcMinlpFeasible spec u zeta ∧ IsDeadZoneFree deadZone (srHorizonStates spec u)

/-- Pointwise equivalence for `IsUncertainMinlpFeasible`. -/
@[simp, grind =]
lemma isUncertainMinlpFeasible_iff {n m d H nu L : ℕ} {spec : SrLmpcSpec n m d H nu L}
    {deadZone : Fin (nu + 1) → Set (EuclideanSpace ℝ (Fin n))}
    {u : Fin nu → EuclideanSpace ℝ (Fin m)} {zeta : Fin L → Fin (H + 1) → ℝ} :
    IsUncertainMinlpFeasible spec deadZone u zeta ↔
      IsSrLmpcMinlpFeasible spec u zeta ∧ IsDeadZoneFree deadZone (srHorizonStates spec u) :=
  Iff.rfl

/-- Feasibility predicate `IsUncertainDiagNlpFeasible spec deadZone u zeta` for the repaired
continuous NLP reformulation using diagonal complementarity `IsDiagCompSelector zeta`. -/
def IsUncertainDiagNlpFeasible {n m d H nu L : ℕ} (spec : SrLmpcSpec n m d H nu L)
    (deadZone : Fin (nu + 1) → Set (EuclideanSpace ℝ (Fin n)))
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) (zeta : Fin L → Fin (H + 1) → ℝ) : Prop :=
  (∀ k : Fin (nu + 1), (spec.ttcMin k : WithTop ℝ) ≤
    timeToCollision spec.pos spec.vel (srHorizonStates spec u k) (spec.xLead k)) ∧
  (∀ k : Fin (nu + 1), InBox spec.xMin spec.xMax (srHorizonStates spec u k)) ∧
  (∀ k : Fin nu, InBox spec.uMin spec.uMax (u k)) ∧
  IsDeadZoneFree deadZone (srHorizonStates spec u) ∧
  (srHorizonStates spec u (Fin.last nu) =
    ∑ ℓ : Fin L, ∑ η : Fin (H + 1), zeta ℓ η • spec.histStates ℓ η) ∧
  IsDiagCompSelector zeta

/-- Pointwise equivalence for `IsUncertainDiagNlpFeasible`. -/
@[simp, grind =]
lemma isUncertainDiagNlpFeasible_iff {n m d H nu L : ℕ} {spec : SrLmpcSpec n m d H nu L}
    {deadZone : Fin (nu + 1) → Set (EuclideanSpace ℝ (Fin n))}
    {u : Fin nu → EuclideanSpace ℝ (Fin m)} {zeta : Fin L → Fin (H + 1) → ℝ} :
    IsUncertainDiagNlpFeasible spec deadZone u zeta ↔
      (∀ k : Fin (nu + 1), (spec.ttcMin k : WithTop ℝ) ≤
        timeToCollision spec.pos spec.vel (srHorizonStates spec u k) (spec.xLead k)) ∧
      (∀ k : Fin (nu + 1), InBox spec.xMin spec.xMax (srHorizonStates spec u k)) ∧
      (∀ k : Fin nu, InBox spec.uMin spec.uMax (u k)) ∧
      IsDeadZoneFree deadZone (srHorizonStates spec u) ∧
      (srHorizonStates spec u (Fin.last nu) =
        ∑ ℓ : Fin L, ∑ η : Fin (H + 1), zeta ℓ η • spec.histStates ℓ η) ∧
      IsDiagCompSelector zeta := Iff.rfl

/-- Feasibility predicate `IsUncertainLiteralNlpFeasible spec deadZone u zeta` for the literal
printed NLP reformulation using upper-triangular complementarity `IsUpperTriCompSelector zeta`. -/
def IsUncertainLiteralNlpFeasible {n m d H nu L : ℕ} (spec : SrLmpcSpec n m d H nu L)
    (deadZone : Fin (nu + 1) → Set (EuclideanSpace ℝ (Fin n)))
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) (zeta : Fin L → Fin (H + 1) → ℝ) : Prop :=
  (∀ k : Fin (nu + 1), (spec.ttcMin k : WithTop ℝ) ≤
    timeToCollision spec.pos spec.vel (srHorizonStates spec u k) (spec.xLead k)) ∧
  (∀ k : Fin (nu + 1), InBox spec.xMin spec.xMax (srHorizonStates spec u k)) ∧
  (∀ k : Fin nu, InBox spec.uMin spec.uMax (u k)) ∧
  IsDeadZoneFree deadZone (srHorizonStates spec u) ∧
  (srHorizonStates spec u (Fin.last nu) =
    ∑ ℓ : Fin L, ∑ η : Fin (H + 1), zeta ℓ η • spec.histStates ℓ η) ∧
  IsUpperTriCompSelector zeta

/-- Pointwise equivalence for `IsUncertainLiteralNlpFeasible`. -/
@[simp, grind =]
lemma isUncertainLiteralNlpFeasible_iff {n m d H nu L : ℕ} {spec : SrLmpcSpec n m d H nu L}
    {deadZone : Fin (nu + 1) → Set (EuclideanSpace ℝ (Fin n))}
    {u : Fin nu → EuclideanSpace ℝ (Fin m)} {zeta : Fin L → Fin (H + 1) → ℝ} :
    IsUncertainLiteralNlpFeasible spec deadZone u zeta ↔
      (∀ k : Fin (nu + 1), (spec.ttcMin k : WithTop ℝ) ≤
        timeToCollision spec.pos spec.vel (srHorizonStates spec u k) (spec.xLead k)) ∧
      (∀ k : Fin (nu + 1), InBox spec.xMin spec.xMax (srHorizonStates spec u k)) ∧
      (∀ k : Fin nu, InBox spec.uMin spec.uMax (u k)) ∧
      IsDeadZoneFree deadZone (srHorizonStates spec u) ∧
      (srHorizonStates spec u (Fin.last nu) =
        ∑ ℓ : Fin L, ∑ η : Fin (H + 1), zeta ℓ η • spec.histStates ℓ η) ∧
      IsUpperTriCompSelector zeta := Iff.rfl

/-- Global optimality predicate `IsUncertainMinlpOptimal spec deadZone u zeta` for the
uncertain-channel SR-LMPC mixed-integer nonlinear program. -/
def IsUncertainMinlpOptimal {n m d H nu L : ℕ} (spec : SrLmpcSpec n m d H nu L)
    (deadZone : Fin (nu + 1) → Set (EuclideanSpace ℝ (Fin n)))
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) (zeta : Fin L → Fin (H + 1) → ℝ) : Prop :=
  IsUncertainMinlpFeasible spec deadZone u zeta ∧
  ∀ (v : Fin nu → EuclideanSpace ℝ (Fin m)) (xi : Fin L → Fin (H + 1) → ℝ),
    IsUncertainMinlpFeasible spec deadZone v xi →
      srLmpcMinlpCost spec u zeta ≤ srLmpcMinlpCost spec v xi

/-- Pointwise equivalence for `IsUncertainMinlpOptimal`. -/
@[simp, grind =]
lemma isUncertainMinlpOptimal_iff {n m d H nu L : ℕ} {spec : SrLmpcSpec n m d H nu L}
    {deadZone : Fin (nu + 1) → Set (EuclideanSpace ℝ (Fin n))}
    {u : Fin nu → EuclideanSpace ℝ (Fin m)} {zeta : Fin L → Fin (H + 1) → ℝ} :
    IsUncertainMinlpOptimal spec deadZone u zeta ↔
      IsUncertainMinlpFeasible spec deadZone u zeta ∧
      ∀ (v : Fin nu → EuclideanSpace ℝ (Fin m)) (xi : Fin L → Fin (H + 1) → ℝ),
        IsUncertainMinlpFeasible spec deadZone v xi →
          srLmpcMinlpCost spec u zeta ≤ srLmpcMinlpCost spec v xi := Iff.rfl

/-- Global optimality predicate `IsUncertainDiagNlpOptimal spec deadZone u zeta` for the
repaired diagonal-complementarity NLP formulation. -/
def IsUncertainDiagNlpOptimal {n m d H nu L : ℕ} (spec : SrLmpcSpec n m d H nu L)
    (deadZone : Fin (nu + 1) → Set (EuclideanSpace ℝ (Fin n)))
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) (zeta : Fin L → Fin (H + 1) → ℝ) : Prop :=
  IsUncertainDiagNlpFeasible spec deadZone u zeta ∧
  ∀ (v : Fin nu → EuclideanSpace ℝ (Fin m)) (xi : Fin L → Fin (H + 1) → ℝ),
    IsUncertainDiagNlpFeasible spec deadZone v xi →
      srLmpcMinlpCost spec u zeta ≤ srLmpcMinlpCost spec v xi

/-- Pointwise equivalence for `IsUncertainDiagNlpOptimal`. -/
@[simp, grind =]
lemma isUncertainDiagNlpOptimal_iff {n m d H nu L : ℕ} {spec : SrLmpcSpec n m d H nu L}
    {deadZone : Fin (nu + 1) → Set (EuclideanSpace ℝ (Fin n))}
    {u : Fin nu → EuclideanSpace ℝ (Fin m)} {zeta : Fin L → Fin (H + 1) → ℝ} :
    IsUncertainDiagNlpOptimal spec deadZone u zeta ↔
      IsUncertainDiagNlpFeasible spec deadZone u zeta ∧
      ∀ (v : Fin nu → EuclideanSpace ℝ (Fin m)) (xi : Fin L → Fin (H + 1) → ℝ),
        IsUncertainDiagNlpFeasible spec deadZone v xi →
          srLmpcMinlpCost spec u zeta ≤ srLmpcMinlpCost spec v xi := Iff.rfl

/-- Exact feasibility equivalence between the repaired diagonal-complementarity NLP
`IsUncertainDiagNlpFeasible` and the uncertain-channel MINLP `IsUncertainMinlpFeasible`. -/
theorem uncertainDiagNlp_feasible_iff_minlp {n m d H nu L : ℕ}
    (spec : SrLmpcSpec n m d H nu L)
    (deadZone : Fin (nu + 1) → Set (EuclideanSpace ℝ (Fin n)))
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) (zeta : Fin L → Fin (H + 1) → ℝ) :
    IsUncertainDiagNlpFeasible spec deadZone u zeta ↔
      IsUncertainMinlpFeasible spec deadZone u zeta := by
  rw [isUncertainDiagNlpFeasible_iff, isUncertainMinlpFeasible_iff, isSrLmpcMinlpFeasible_iff,
    isDiagCompSelector_iff_isBinarySimplexSelector]
  constructor
  · rintro ⟨httc, hxbox, hubox, hdz, hterm, hbin⟩
    exact ⟨⟨httc, hxbox, hubox, hterm, hbin⟩, hdz⟩
  · rintro ⟨⟨httc, hxbox, hubox, hterm, hbin⟩, hdz⟩
    exact ⟨httc, hxbox, hubox, hdz, hterm, hbin⟩

/-- Exact global optimality equivalence between the repaired diagonal-complementarity NLP
`IsUncertainDiagNlpOptimal` and the uncertain-channel MINLP `IsUncertainMinlpOptimal`. -/
theorem uncertainDiagNlp_optimal_iff_minlp {n m d H nu L : ℕ}
    (spec : SrLmpcSpec n m d H nu L)
    (deadZone : Fin (nu + 1) → Set (EuclideanSpace ℝ (Fin n)))
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) (zeta : Fin L → Fin (H + 1) → ℝ) :
    IsUncertainDiagNlpOptimal spec deadZone u zeta ↔
      IsUncertainMinlpOptimal spec deadZone u zeta := by
  rw [isUncertainDiagNlpOptimal_iff, isUncertainMinlpOptimal_iff,
    uncertainDiagNlp_feasible_iff_minlp]
  refine and_congr_right fun _ ↦ forall₂_congr fun v xi ↦ ?_
  rw [uncertainDiagNlp_feasible_iff_minlp]

/-- Every feasible point of the literal printed NLP `IsUncertainLiteralNlpFeasible` is also
feasible for the uncertain-channel MINLP `IsUncertainMinlpFeasible`. -/
theorem uncertainLiteralNlp_feasible_implies_minlp {n m d H nu L : ℕ}
    (spec : SrLmpcSpec n m d H nu L)
    (deadZone : Fin (nu + 1) → Set (EuclideanSpace ℝ (Fin n)))
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) (zeta : Fin L → Fin (H + 1) → ℝ)
    (h : IsUncertainLiteralNlpFeasible spec deadZone u zeta) :
    IsUncertainMinlpFeasible spec deadZone u zeta := by
  rw [isUncertainLiteralNlpFeasible_iff] at h
  rw [← uncertainDiagNlp_feasible_iff_minlp, isUncertainDiagNlpFeasible_iff]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    isUpperTriCompSelector_implies_diag h.2.2.2.2.2⟩

/-- Under literal printed NLP feasibility `IsUncertainLiteralNlpFeasible spec deadZone u zeta`,
upper-triangular complementarity forces the terminal state `srHorizonStates spec u (Fin.last nu)`
to equal `spec.histStates ℓStar (Fin.last H)` for some stored trajectory `ℓStar : Fin L`. -/
theorem uncertainLiteralNlp_forces_last_terminal {n m d H nu L : ℕ}
    (spec : SrLmpcSpec n m d H nu L)
    (deadZone : Fin (nu + 1) → Set (EuclideanSpace ℝ (Fin n)))
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) (zeta : Fin L → Fin (H + 1) → ℝ)
    (h : IsUncertainLiteralNlpFeasible spec deadZone u zeta) :
    ∃ ℓStar : Fin L,
      srHorizonStates spec u (Fin.last nu) = spec.histStates ℓStar (Fin.last H) := by
  have hminlp := uncertainLiteralNlp_feasible_implies_minlp spec deadZone u zeta h
  obtain ⟨⟨ℓStar, ηStar⟩, ⟨hz1, _, hstate, _⟩, _⟩ :=
    srLmpc_terminal_selection_eq spec hminlp.1
  have hnotlt : ¬ (ηStar.val < H) := fun hlt ↦ by
    have hz0 := isUpperTriCompSelector_forces_zero_of_lt h.2.2.2.2.2 ℓStar ηStar hlt
    linarith
  have hlt_succ : ηStar.val < H + 1 := ηStar.isLt
  have hlast : ηStar = Fin.last H := Fin.ext (by rw [Fin.val_last]; omega)
  rw [hlast] at hstate
  exact ⟨ℓStar, hstate⟩

/-- Unique terminal index selection and objective collapse for `IsUncertainDiagNlpFeasible`. -/
theorem uncertainDiagNlp_terminal_selection_eq {n m d H nu L : ℕ}
    (spec : SrLmpcSpec n m d H nu L)
    (deadZone : Fin (nu + 1) → Set (EuclideanSpace ℝ (Fin n)))
    {u : Fin nu → EuclideanSpace ℝ (Fin m)} {zeta : Fin L → Fin (H + 1) → ℝ}
    (hfeas : IsUncertainDiagNlpFeasible spec deadZone u zeta) :
    ∃! p : Fin L × Fin (H + 1),
      zeta p.1 p.2 = 1 ∧
      (∀ ℓ : Fin L, ∀ η : Fin (H + 1), (ℓ, η) ≠ p → zeta ℓ η = 0) ∧
      srHorizonStates spec u (Fin.last nu) = spec.histStates p.1 p.2 ∧
      (∑ ℓ : Fin L, ∑ η : Fin (H + 1), zeta ℓ η * spec.histCostToGo ℓ η) =
        spec.histCostToGo p.1 p.2 :=
  srLmpc_terminal_selection_eq spec
    ((uncertainDiagNlp_feasible_iff_minlp spec deadZone u zeta).mp hfeas).1

/-- Exact equivalence between diagonal-complementarity NLP feasibility/objective value and
discrete terminal-pair selection `(ℓStar, ηStar)` with communication dead-zone avoidance. -/
theorem uncertainDiagNlp_iff_discrete_terminal {n m d H nu L : ℕ}
    (spec : SrLmpcSpec n m d H nu L)
    (deadZone : Fin (nu + 1) → Set (EuclideanSpace ℝ (Fin n)))
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) (c : ℝ) :
    (∃ zeta : Fin L → Fin (H + 1) → ℝ,
      IsUncertainDiagNlpFeasible spec deadZone u zeta ∧ srLmpcMinlpCost spec u zeta = c) ↔
    (IsDeadZoneFree deadZone (srHorizonStates spec u) ∧
      ∃ (ℓStar : Fin L) (ηStar : Fin (H + 1)),
        IsSrLmpcDiscreteFeasible spec u ℓStar ηStar ∧
          srLmpcDiscreteCost spec u ℓStar ηStar = c) := by
  simp only [uncertainDiagNlp_feasible_iff_minlp, isUncertainMinlpFeasible_iff]
  constructor
  · rintro ⟨zeta, ⟨hminlp, hdz⟩, hcost⟩
    exact ⟨hdz, (srLmpc_minlp_iff_discrete_terminal spec u c).mp ⟨zeta, hminlp, hcost⟩⟩
  · rintro ⟨hdz, hdisc⟩
    obtain ⟨zeta, hminlp, hcost⟩ := (srLmpc_minlp_iff_discrete_terminal spec u c).mpr hdisc
    exact ⟨zeta, ⟨hminlp, hdz⟩, hcost⟩

/-- Whenever a trajectory's terminal state differs from every final historical state
`spec.histStates ℓ (Fin.last H)`, no selector makes `(u, zeta)` feasible for
`IsUncertainLiteralNlpFeasible`. -/
theorem uncertainMinlp_not_literalNlp_of_ne_last {n m d H nu L : ℕ}
    (spec : SrLmpcSpec n m d H nu L)
    (deadZone : Fin (nu + 1) → Set (EuclideanSpace ℝ (Fin n)))
    (u : Fin nu → EuclideanSpace ℝ (Fin m))
    (hne : ∀ ℓ : Fin L,
      srHorizonStates spec u (Fin.last nu) ≠ spec.histStates ℓ (Fin.last H)) :
    ∀ zeta : Fin L → Fin (H + 1) → ℝ,
      ¬ IsUncertainLiteralNlpFeasible spec deadZone u zeta := by
  intro zeta hlit
  obtain ⟨ℓStar, hlast⟩ := uncertainLiteralNlp_forces_last_terminal spec deadZone u zeta hlit
  exact hne ℓStar hlast

end UncertainNlpEquivalence

/-! ### Iterative SR-LMPC Algorithm State and Invariants -/

section SrLmpcAlgorithm

/-- Data state of the iterative SR-LMPC outer/inner loop over state dimension `n`, control
dimension `m`, spatial dimension `d`, and planning horizon `N`. -/
@[ext]
structure SrLmpcAlgoState (n m d N : ℕ) where
  /-- Current outer iteration index $L \in \mathbb{N}$ (initialized to `0`). -/
  iterCount : ℕ
  /-- Convergence flag (`false` for `convergence = 0`, `true` for `convergence = 1`). -/
  converged : Bool
  /-- Stored state trajectories $\mathbf{X}_i^\ell(t)$ indexed by outer iteration $\ell$. -/
  xTraj : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin n)
  /-- Stored control input sequences $\mathbf{U}_i^\ell(t)$ indexed by outer iteration $\ell$. -/
  uTraj : ℕ → Fin N → EuclideanSpace ℝ (Fin m)
  /-- Predicted packet delivery time vectors $\Omega_{i-1,i}^\ell(t)$ indexed by $\ell$. -/
  omegaPred : ℕ → Fin (N + 1) → ℝ
  /-- Cost-to-go vectors $q_i^\ell$ indexed by outer iteration $\ell$. -/
  costToGo : ℕ → Fin (N + 1) → ℝ
  /-- Current dynamic safe set $\mathcal{DS}^L \subseteq \mathbb{R}^n$. -/
  safeSet : Set (EuclideanSpace ℝ (Fin n))

/-- Initialize the SR-LMPC algorithm state before the outer loop with `L = 0`,
`converged = false`, initial trajectory `(x0, u0)`, delay prediction `omega0`, cost-to-go `q0`,
and `DS^0 = {x | ∃ k : Fin N, x0 k.succ = x}`. -/
def srLmpcAlgoInit {n m d N : ℕ}
    (x0 : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (u0 : Fin N → EuclideanSpace ℝ (Fin m))
    (omega0 q0 : Fin (N + 1) → ℝ) : SrLmpcAlgoState n m d N where
  iterCount := 0; converged := false; xTraj := fun _ ↦ x0; uTraj := fun _ ↦ u0
  omegaPred := fun _ ↦ omega0; costToGo := fun _ ↦ q0
  safeSet := {x | ∃ k : Fin N, x0 k.succ = x}

/-- Definitional unfolding of `srLmpcAlgoInit`. -/
theorem srLmpcAlgoInit_def {n m d N : ℕ}
    (x0 : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (u0 : Fin N → EuclideanSpace ℝ (Fin m))
    (omega0 q0 : Fin (N + 1) → ℝ) :
    srLmpcAlgoInit (d := d) x0 u0 omega0 q0 =
      { iterCount := 0, converged := false, xTraj := fun _ ↦ x0, uTraj := fun _ ↦ u0,
        omegaPred := fun _ ↦ omega0, costToGo := fun _ ↦ q0,
        safeSet := {x | ∃ k : Fin N, x0 k.succ = x} } := rfl

/-- Initial iteration-counter projection of `srLmpcAlgoInit`. -/
@[simp, grind =] lemma srLmpcAlgoInit_iterCount {n m d N : ℕ}
    (x0 : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (u0 : Fin N → EuclideanSpace ℝ (Fin m))
    (omega0 q0 : Fin (N + 1) → ℝ) :
    (srLmpcAlgoInit (d := d) x0 u0 omega0 q0).iterCount = 0 := rfl

/-- Initial convergence-flag projection of `srLmpcAlgoInit`. -/
@[simp, grind =] lemma srLmpcAlgoInit_converged {n m d N : ℕ}
    (x0 : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (u0 : Fin N → EuclideanSpace ℝ (Fin m))
    (omega0 q0 : Fin (N + 1) → ℝ) :
    (srLmpcAlgoInit (d := d) x0 u0 omega0 q0).converged = false := rfl

/-- Initial state-trajectory projection of `srLmpcAlgoInit`. -/
@[simp, grind =] lemma srLmpcAlgoInit_xTraj {n m d N : ℕ}
    (x0 : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (u0 : Fin N → EuclideanSpace ℝ (Fin m))
    (omega0 q0 : Fin (N + 1) → ℝ) :
    (srLmpcAlgoInit (d := d) x0 u0 omega0 q0).xTraj = fun _ ↦ x0 := rfl

/-- Initial control-trajectory projection of `srLmpcAlgoInit`. -/
@[simp, grind =] lemma srLmpcAlgoInit_uTraj {n m d N : ℕ}
    (x0 : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (u0 : Fin N → EuclideanSpace ℝ (Fin m))
    (omega0 q0 : Fin (N + 1) → ℝ) :
    (srLmpcAlgoInit (d := d) x0 u0 omega0 q0).uTraj = fun _ ↦ u0 := rfl

/-- Initial packet delivery time projection of `srLmpcAlgoInit`. -/
@[simp, grind =] lemma srLmpcAlgoInit_omegaPred {n m d N : ℕ}
    (x0 : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (u0 : Fin N → EuclideanSpace ℝ (Fin m))
    (omega0 q0 : Fin (N + 1) → ℝ) :
    (srLmpcAlgoInit (d := d) x0 u0 omega0 q0).omegaPred = fun _ ↦ omega0 := rfl

/-- Initial cost-to-go projection of `srLmpcAlgoInit`. -/
@[simp, grind =] lemma srLmpcAlgoInit_costToGo {n m d N : ℕ}
    (x0 : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (u0 : Fin N → EuclideanSpace ℝ (Fin m))
    (omega0 q0 : Fin (N + 1) → ℝ) :
    (srLmpcAlgoInit (d := d) x0 u0 omega0 q0).costToGo = fun _ ↦ q0 := rfl

/-- Initial dynamic safe-set projection of `srLmpcAlgoInit`. -/
@[simp, grind =] lemma srLmpcAlgoInit_safeSet {n m d N : ℕ}
    (x0 : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (u0 : Fin N → EuclideanSpace ℝ (Fin m))
    (omega0 q0 : Fin (N + 1) → ℝ) :
    (srLmpcAlgoInit (d := d) x0 u0 omega0 q0).safeSet = {x | ∃ k : Fin N, x0 k.succ = x} := rfl

/-- Execute one outer/inner iteration of the SR-LMPC algorithm: record predicted delays
`omegaNew` and cost-to-go `qNew`, increment `L ↦ L + 1`, store `(xNew, uNew)`, and update
`DS^L = X_i^L(t) ∪ DS^{L-1}`. -/
def srLmpcAlgoInnerStep {n m d N : ℕ} (st : SrLmpcAlgoState n m d N)
    (omegaNew qNew : Fin (N + 1) → ℝ) (xNew : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (uNew : Fin N → EuclideanSpace ℝ (Fin m)) : SrLmpcAlgoState n m d N where
  iterCount := st.iterCount + 1
  converged := st.converged
  xTraj := fun ℓ ↦ if ℓ = st.iterCount + 1 then xNew else st.xTraj ℓ
  uTraj := fun ℓ ↦ if ℓ = st.iterCount + 1 then uNew else st.uTraj ℓ
  omegaPred := fun ℓ ↦ if ℓ = st.iterCount + 1 then omegaNew else st.omegaPred ℓ
  costToGo := fun ℓ ↦ if ℓ = st.iterCount + 1 then qNew else st.costToGo ℓ
  safeSet := {x | ∃ k : Fin N, xNew k.succ = x} ∪ st.safeSet

/-- Definitional unfolding of `srLmpcAlgoInnerStep`. -/
theorem srLmpcAlgoInnerStep_def {n m d N : ℕ} (st : SrLmpcAlgoState n m d N)
    (omegaNew qNew : Fin (N + 1) → ℝ) (xNew : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (uNew : Fin N → EuclideanSpace ℝ (Fin m)) :
    srLmpcAlgoInnerStep st omegaNew qNew xNew uNew =
      { iterCount := st.iterCount + 1
        converged := st.converged
        xTraj := fun ℓ ↦ if ℓ = st.iterCount + 1 then xNew else st.xTraj ℓ
        uTraj := fun ℓ ↦ if ℓ = st.iterCount + 1 then uNew else st.uTraj ℓ
        omegaPred := fun ℓ ↦ if ℓ = st.iterCount + 1 then omegaNew else st.omegaPred ℓ
        costToGo := fun ℓ ↦ if ℓ = st.iterCount + 1 then qNew else st.costToGo ℓ
        safeSet := {x | ∃ k : Fin N, xNew k.succ = x} ∪ st.safeSet } := rfl

/-- Exact iteration-counter increment under `srLmpcAlgoInnerStep`: `L ↦ L + 1`. -/
@[simp, grind =] theorem srLmpcAlgoInnerStep_iterCount {n m d N : ℕ}
    (st : SrLmpcAlgoState n m d N) (omegaNew qNew : Fin (N + 1) → ℝ)
    (xNew : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (uNew : Fin N → EuclideanSpace ℝ (Fin m)) :
    (srLmpcAlgoInnerStep st omegaNew qNew xNew uNew).iterCount = st.iterCount + 1 := rfl

/-- Convergence-flag projection of `srLmpcAlgoInnerStep`. -/
@[simp, grind =] lemma srLmpcAlgoInnerStep_converged {n m d N : ℕ}
    (st : SrLmpcAlgoState n m d N) (omegaNew qNew : Fin (N + 1) → ℝ)
    (xNew : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (uNew : Fin N → EuclideanSpace ℝ (Fin m)) :
    (srLmpcAlgoInnerStep st omegaNew qNew xNew uNew).converged = st.converged := rfl

/-- Predicted packet delivery time projection of `srLmpcAlgoInnerStep`. -/
@[simp, grind =] lemma srLmpcAlgoInnerStep_omegaPred {n m d N : ℕ}
    (st : SrLmpcAlgoState n m d N) (omegaNew qNew : Fin (N + 1) → ℝ)
    (xNew : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (uNew : Fin N → EuclideanSpace ℝ (Fin m)) :
    (srLmpcAlgoInnerStep st omegaNew qNew xNew uNew).omegaPred =
      fun ℓ ↦ if ℓ = st.iterCount + 1 then omegaNew else st.omegaPred ℓ := rfl

/-- Cost-to-go projection of `srLmpcAlgoInnerStep`. -/
@[simp, grind =] lemma srLmpcAlgoInnerStep_costToGo {n m d N : ℕ}
    (st : SrLmpcAlgoState n m d N) (omegaNew qNew : Fin (N + 1) → ℝ)
    (xNew : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (uNew : Fin N → EuclideanSpace ℝ (Fin m)) :
    (srLmpcAlgoInnerStep st omegaNew qNew xNew uNew).costToGo =
      fun ℓ ↦ if ℓ = st.iterCount + 1 then qNew else st.costToGo ℓ := rfl

/-- Dynamic safe-set projection of `srLmpcAlgoInnerStep`. -/
@[simp, grind =] lemma srLmpcAlgoInnerStep_safeSet {n m d N : ℕ}
    (st : SrLmpcAlgoState n m d N) (omegaNew qNew : Fin (N + 1) → ℝ)
    (xNew : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (uNew : Fin N → EuclideanSpace ℝ (Fin m)) :
    (srLmpcAlgoInnerStep st omegaNew qNew xNew uNew).safeSet =
      {x | ∃ k : Fin N, xNew k.succ = x} ∪ st.safeSet := rfl

/-- New state-trajectory entry at `st.iterCount + 1` under `srLmpcAlgoInnerStep`. -/
@[simp, grind =] lemma srLmpcAlgoInnerStep_xTraj_self {n m d N : ℕ}
    (st : SrLmpcAlgoState n m d N) (omegaNew qNew : Fin (N + 1) → ℝ)
    (xNew : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (uNew : Fin N → EuclideanSpace ℝ (Fin m)) :
    (srLmpcAlgoInnerStep st omegaNew qNew xNew uNew).xTraj (st.iterCount + 1) = xNew := by
  simp [srLmpcAlgoInnerStep]

/-- New control-trajectory entry at `st.iterCount + 1` under `srLmpcAlgoInnerStep`. -/
@[simp, grind =] lemma srLmpcAlgoInnerStep_uTraj_self {n m d N : ℕ}
    (st : SrLmpcAlgoState n m d N) (omegaNew qNew : Fin (N + 1) → ℝ)
    (xNew : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (uNew : Fin N → EuclideanSpace ℝ (Fin m)) :
    (srLmpcAlgoInnerStep st omegaNew qNew xNew uNew).uTraj (st.iterCount + 1) = uNew := by
  simp [srLmpcAlgoInnerStep]

/-- Preservation of stored state trajectories `st.xTraj ℓ` for earlier iterations
`ℓ ≤ st.iterCount` under `srLmpcAlgoInnerStep`. -/
lemma srLmpcAlgoInnerStep_xTraj_of_le {n m d N : ℕ} (st : SrLmpcAlgoState n m d N)
    (omegaNew qNew : Fin (N + 1) → ℝ) (xNew : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (uNew : Fin N → EuclideanSpace ℝ (Fin m)) {ℓ : ℕ} (hℓ : ℓ ≤ st.iterCount) :
    (srLmpcAlgoInnerStep st omegaNew qNew xNew uNew).xTraj ℓ = st.xTraj ℓ :=
  ite_eq_right_iff.mpr fun heq ↦ absurd heq (by omega)

/-- Preservation of stored control trajectories `st.uTraj ℓ` for earlier iterations
`ℓ ≤ st.iterCount` under `srLmpcAlgoInnerStep`. -/
lemma srLmpcAlgoInnerStep_uTraj_of_le {n m d N : ℕ} (st : SrLmpcAlgoState n m d N)
    (omegaNew qNew : Fin (N + 1) → ℝ) (xNew : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (uNew : Fin N → EuclideanSpace ℝ (Fin m)) {ℓ : ℕ} (hℓ : ℓ ≤ st.iterCount) :
    (srLmpcAlgoInnerStep st omegaNew qNew xNew uNew).uTraj ℓ = st.uTraj ℓ :=
  ite_eq_right_iff.mpr fun heq ↦ absurd heq (by omega)

/-- Mark the SR-LMPC outer loop as converged (`convergence := 1`). -/
def srLmpcAlgoMarkConverged {n m d N : ℕ} (st : SrLmpcAlgoState n m d N) :
    SrLmpcAlgoState n m d N := { st with converged := true }

/-- Convergence-flag projection of `srLmpcAlgoMarkConverged`. -/
@[simp, grind =] lemma srLmpcAlgoMarkConverged_converged {n m d N : ℕ}
    (st : SrLmpcAlgoState n m d N) : (srLmpcAlgoMarkConverged st).converged = true := rfl

/-- Iteration-counter projection of `srLmpcAlgoMarkConverged`. -/
@[simp, grind =] lemma srLmpcAlgoMarkConverged_iterCount {n m d N : ℕ}
    (st : SrLmpcAlgoState n m d N) : (srLmpcAlgoMarkConverged st).iterCount = st.iterCount := rfl

/-- Dynamic safe-set projection of `srLmpcAlgoMarkConverged`. -/
@[simp, grind =] lemma srLmpcAlgoMarkConverged_safeSet {n m d N : ℕ}
    (st : SrLmpcAlgoState n m d N) : (srLmpcAlgoMarkConverged st).safeSet = st.safeSet := rfl

/-- First closed-loop control input `u_i^L(t | t)` applied upon termination when `0 < N`. -/
def srLmpcAlgoAppliedControl {n m d N : ℕ} (st : SrLmpcAlgoState n m d N) (hN : 0 < N) :
    EuclideanSpace ℝ (Fin m) := st.uTraj st.iterCount ⟨0, hN⟩

/-- Definitional unfolding of `srLmpcAlgoAppliedControl`. -/
theorem srLmpcAlgoAppliedControl_def {n m d N : ℕ} (st : SrLmpcAlgoState n m d N) (hN : 0 < N) :
    srLmpcAlgoAppliedControl st hN = st.uTraj st.iterCount ⟨0, hN⟩ := rfl

/-- Evaluation identity for `srLmpcAlgoAppliedControl`. -/
@[simp, grind =]
lemma srLmpcAlgoAppliedControl_eq {n m d N : ℕ} (st : SrLmpcAlgoState n m d N) (hN : 0 < N) :
    srLmpcAlgoAppliedControl st hN = st.uTraj st.iterCount ⟨0, hN⟩ := rfl

/-- Monotonicity of the dynamic safe set across an outer SR-LMPC iteration:
$\mathcal{DS}^{L-1} \subseteq \mathcal{DS}^L$. -/
theorem srLmpcAlgoInnerStep_safeSet_subset {n m d N : ℕ}
    (st : SrLmpcAlgoState n m d N) (omegaNew qNew : Fin (N + 1) → ℝ)
    (xNew : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (uNew : Fin N → EuclideanSpace ℝ (Fin m)) :
    st.safeSet ⊆ (srLmpcAlgoInnerStep st omegaNew qNew xNew uNew).safeSet :=
  Set.subset_union_right

/-- Preservation of a safe-state invariant `safeSet ⊆ safeState` across `srLmpcAlgoInnerStep`
whenever all predicted states `xNew k.succ` belong to `safeState`. -/
theorem srLmpcAlgoInnerStep_preserves_safeSet_invariant {n m d N : ℕ}
    (st : SrLmpcAlgoState n m d N) (omegaNew qNew : Fin (N + 1) → ℝ)
    (xNew : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (uNew : Fin N → EuclideanSpace ℝ (Fin m))
    (safeState : Set (EuclideanSpace ℝ (Fin n))) (hinv : st.safeSet ⊆ safeState)
    (hxNew : ∀ k : Fin N, xNew k.succ ∈ safeState) :
    (srLmpcAlgoInnerStep st omegaNew qNew xNew uNew).safeSet ⊆ safeState := by
  rw [srLmpcAlgoInnerStep_safeSet]
  refine Set.union_subset ?_ hinv
  rintro x ⟨k, rfl⟩; exact hxNew k

/-- Initial safe-state inclusion for `srLmpcAlgoInit`. -/
theorem srLmpcAlgoInit_safeSet_subset {n m d N : ℕ}
    (x0 : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (u0 : Fin N → EuclideanSpace ℝ (Fin m))
    (omega0 q0 : Fin (N + 1) → ℝ) (safeState : Set (EuclideanSpace ℝ (Fin n)))
    (hx0 : ∀ k : Fin N, x0 k.succ ∈ safeState) :
    (srLmpcAlgoInit (d := d) x0 u0 omega0 q0).safeSet ⊆ safeState := by
  rw [srLmpcAlgoInit_safeSet]; rintro x ⟨k, rfl⟩; exact hx0 k

/-- Agreement of the initial algorithm safe set with `dynamicSafeSet ... 0`. -/
theorem srLmpcAlgoInit_safeSet_eq_dynamicSafeSet {n m d N : ℕ}
    (x0 : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (u0 : Fin N → EuclideanSpace ℝ (Fin m))
    (omega0 q0 : Fin (N + 1) → ℝ) :
    (srLmpcAlgoInit (d := d) x0 u0 omega0 q0).safeSet =
      dynamicSafeSet (srLmpcAlgoInit (d := d) x0 u0 omega0 q0).xTraj (fun _ ↦ True) 0 := by
  ext x; rw [srLmpcAlgoInit_safeSet, mem_dynamicSafeSet_iff]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨0, le_rfl, trivial, k, rfl⟩
  · rintro ⟨ℓ, hℓ, _, k, rfl⟩; obtain rfl : ℓ = 0 := Nat.le_zero.mp hℓ; exact ⟨k, rfl⟩

/-- Inductive agreement of `st.safeSet` with `dynamicSafeSet st.xTraj (fun _ ↦ True) st.iterCount`
is preserved by `srLmpcAlgoInnerStep`. -/
theorem srLmpcAlgoInnerStep_safeSet_eq_dynamicSafeSet {n m d N : ℕ}
    (st : SrLmpcAlgoState n m d N) (omegaNew qNew : Fin (N + 1) → ℝ)
    (xNew : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (uNew : Fin N → EuclideanSpace ℝ (Fin m))
    (hinv : st.safeSet = dynamicSafeSet st.xTraj (fun _ ↦ True) st.iterCount) :
    let st' := srLmpcAlgoInnerStep st omegaNew qNew xNew uNew
    st'.safeSet = dynamicSafeSet st'.xTraj (fun _ ↦ True) st'.iterCount := by
  intro st'; ext x
  rw [srLmpcAlgoInnerStep_safeSet, Set.mem_union, hinv, mem_dynamicSafeSet_iff,
    mem_dynamicSafeSet_iff]
  have hiter : st'.iterCount = st.iterCount + 1 := rfl
  constructor
  · rintro (⟨k, rfl⟩ | ⟨ℓ, hℓ, _, k, rfl⟩)
    · exact ⟨st.iterCount + 1, le_rfl, trivial, k, congrArg (fun f ↦ f k.succ)
        (srLmpcAlgoInnerStep_xTraj_self st omegaNew qNew xNew uNew)⟩
    · exact ⟨ℓ, Nat.le_succ_of_le hℓ, trivial, k, congrArg (fun f ↦ f k.succ)
        (srLmpcAlgoInnerStep_xTraj_of_le st omegaNew qNew xNew uNew hℓ)⟩
  · rintro ⟨ℓ, hℓ, _, k, rfl⟩
    rw [hiter] at hℓ
    rcases Nat.eq_or_lt_of_le hℓ with rfl | hlt
    · exact Or.inl ⟨k, congrArg (fun f ↦ f k.succ)
        (srLmpcAlgoInnerStep_xTraj_self st omegaNew qNew xNew uNew).symm⟩
    · have hle : ℓ ≤ st.iterCount := Nat.lt_succ_iff.mp hlt
      exact Or.inr ⟨ℓ, hle, trivial, k, congrArg (fun f ↦ f k.succ)
        (srLmpcAlgoInnerStep_xTraj_of_le st omegaNew qNew xNew uNew hle).symm⟩

/-- Preservation of stored-trajectory feasibility `IsStoredTrajFeasible` across all recorded
iterations `ℓ ≤ st.iterCount` under `srLmpcAlgoInnerStep`. -/
theorem srLmpcAlgoInnerStep_preserves_storedTrajFeasible {n m d N : ℕ}
    (step : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (pos : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (vel : EuclideanSpace ℝ (Fin n) → ℝ)
    (xLead : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (ttcMin : Fin (N + 1) → ℝ)
    (xMin xMax : EuclideanSpace ℝ (Fin n)) (uMin uMax : EuclideanSpace ℝ (Fin m))
    (st : SrLmpcAlgoState n m d N) (omegaNew qNew : Fin (N + 1) → ℝ)
    (xNew : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (uNew : Fin N → EuclideanSpace ℝ (Fin m))
    (hprev : ∀ ℓ ≤ st.iterCount, IsStoredTrajFeasible step pos vel xLead ttcMin
      xMin xMax uMin uMax (st.xTraj ℓ) (st.uTraj ℓ))
    (hnew : IsStoredTrajFeasible step pos vel xLead ttcMin xMin xMax uMin uMax xNew uNew) :
    let st' := srLmpcAlgoInnerStep st omegaNew qNew xNew uNew
    ∀ ℓ ≤ st'.iterCount, IsStoredTrajFeasible step pos vel xLead ttcMin
      xMin xMax uMin uMax (st'.xTraj ℓ) (st'.uTraj ℓ) := by
  intro st' ℓ hℓ
  have hiter : st'.iterCount = st.iterCount + 1 := rfl
  rw [hiter] at hℓ
  rcases Nat.eq_or_lt_of_le hℓ with rfl | hlt
  · rw [srLmpcAlgoInnerStep_xTraj_self, srLmpcAlgoInnerStep_uTraj_self]; exact hnew
  · have hle : ℓ ≤ st.iterCount := Nat.lt_succ_iff.mp hlt
    rw [srLmpcAlgoInnerStep_xTraj_of_le st omegaNew qNew xNew uNew hle,
      srLmpcAlgoInnerStep_uTraj_of_le st omegaNew qNew xNew uNew hle]
    exact hprev ℓ hle

end SrLmpcAlgorithm

/-! ### Concrete Non-Degenerate Two-State Vehicle Witness -/

section Witness

/-- Discrete double-integrator vehicle dynamics on 2-dimensional state `(p, v)` and
1-dimensional acceleration input `a`. -/
def witnessNlpStep (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0 + x 1, x 1 + u 0]

/-- Scalar longitudinal position readout `p` for the two-state witness. -/
def witnessNlpPos (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![x 0]

/-- Scalar longitudinal velocity readout `v` for the two-state witness. -/
def witnessNlpVel (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 1

/-- Predicted lead-vehicle trajectory over `nu = 1` for the two-state witness. -/
def witnessNlpLead : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![30, 10], WithLp.toLp 2 ![40, 10]]

/-- Stored historical state trajectories (`L = 2`, effective horizon `H = 2`). -/
def witnessNlpHistStates : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => ![WithLp.toLp 2 ![0, 10], WithLp.toLp 2 ![10, 10], WithLp.toLp 2 ![20, 10]]
  | ⟨1, _⟩ => ![WithLp.toLp 2 ![0, 10], WithLp.toLp 2 ![10, 11], WithLp.toLp 2 ![21, 11]]

/-- Stored historical cost-to-go values (`L = 2`, effective horizon `H = 2`). -/
def witnessNlpHistCost : Fin 2 → Fin 3 → ℝ
  | ⟨0, _⟩ => ![3, 2, 1]
  | ⟨1, _⟩ => ![1, 0, 2]

/-- Concrete 2-state short-range LMPC specification `SrLmpcSpec 2 1 1 2 1 2`. -/
def witnessNlpSpec : SrLmpcSpec 2 1 1 2 1 2 where
  step := witnessNlpStep; pos := witnessNlpPos; vel := witnessNlpVel
  xInit := WithLp.toLp 2 ![0, 10]; xLead := witnessNlpLead; P1 := 1; P2 := 1
  ttcMin := fun _ ↦ 2; xMin := WithLp.toLp 2 ![-10, 0]; xMax := WithLp.toLp 2 ![100, 20]
  uMin := WithLp.toLp 2 ![-5]; uMax := WithLp.toLp 2 ![5]
  histStates := witnessNlpHistStates; histCostToGo := witnessNlpHistCost

/-- Communication dead-zone obstacle `{x | x 0 < 0}` over the short-range window. -/
def witnessNlpDeadZone : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
  fun _ ↦ {x : EuclideanSpace ℝ (Fin 2) | x 0 < 0}

private lemma witnessNlpStep_apply (p v a : ℝ) :
    witnessNlpStep (WithLp.toLp 2 ![p, v]) (WithLp.toLp 2 ![a]) =
      WithLp.toLp 2 ![p + v, v + a] := by
  refine PiLp.ext fun j ↦ ?_; fin_cases j <;> simp [witnessNlpStep]

private lemma witnessNlp_ttc_check {xEgo xLead : EuclideanSpace ℝ (Fin 2)}
    (h : 2 * (witnessNlpVel xEgo - witnessNlpVel xLead) ≤
      |(witnessNlpPos xEgo - witnessNlpPos xLead) 0|) :
    ((2 : ℝ) : WithTop ℝ) ≤ timeToCollision witnessNlpPos witnessNlpVel xEgo xLead := by
  rw [timeToCollision_ge_coe_iff _ _ _ _ (by norm_num : (0 : ℝ) < 2)]
  exact h.trans (by simpa [Real.norm_eq_abs] using
    PiLp.norm_apply_le (witnessNlpPos xEgo - witnessNlpPos xLead) (0 : Fin 1))

private lemma witnessNlp_sum_indicator_smul {L H n : ℕ}
    (f : Fin L → Fin (H + 1) → EuclideanSpace ℝ (Fin n))
    (ℓStar : Fin L) (ηStar : Fin (H + 1)) :
    (∑ ℓ : Fin L, ∑ η : Fin (H + 1), indicatorSelector ℓStar ηStar ℓ η • f ℓ η) =
      f ℓStar ηStar := by
  rw [← Fintype.sum_prod_type (fun p : Fin L × Fin (H + 1) ↦
    indicatorSelector ℓStar ηStar p.1 p.2 • f p.1 p.2),
    ← Finset.add_sum_erase Finset.univ
      (fun p : Fin L × Fin (H + 1) ↦ indicatorSelector ℓStar ηStar p.1 p.2 • f p.1 p.2)
      (Finset.mem_univ (ℓStar, ηStar))]
  have hrest : (∑ p ∈ Finset.univ.erase (ℓStar, ηStar),
      indicatorSelector ℓStar ηStar p.1 p.2 • f p.1 p.2) = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by
      rw [indicatorSelector_apply_ne (Finset.ne_of_mem_erase hp), zero_smul]
  rw [hrest, add_zero, indicatorSelector_apply_self, one_smul]

/-- Non-degenerate 2-state vehicle witness demonstrating that an intermediate safe-set state
(`η = 1 < 2`) is feasible for both `IsUncertainMinlpFeasible` and `IsUncertainDiagNlpFeasible`,
yet fails `IsUncertainLiteralNlpFeasible` due to the upper-triangular complementarity constraint.
-/
theorem nlpWitness_diag_not_literal :
    let u : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1]]
    let zeta : Fin 2 → Fin 3 → ℝ := indicatorSelector 1 1
    IsUncertainDiagNlpFeasible witnessNlpSpec witnessNlpDeadZone u zeta ∧
    IsUncertainMinlpFeasible witnessNlpSpec witnessNlpDeadZone u zeta ∧
    ¬ IsUncertainLiteralNlpFeasible witnessNlpSpec witnessNlpDeadZone u zeta := by
  intro u zeta
  have hx0 : srHorizonStates witnessNlpSpec u 0 = WithLp.toLp 2 ![0, 10] := rfl
  have hx1 : srHorizonStates witnessNlpSpec u 1 = WithLp.toLp 2 ![10, 11] := by
    have hs : (1 : Fin 2) = (0 : Fin 1).succ := Fin.ext (by simp)
    rw [hs, srHorizonStates_succ]
    change witnessNlpStep (srHorizonStates witnessNlpSpec u 0) (u 0) = _
    rw [hx0]
    change witnessNlpStep (WithLp.toLp 2 ![0, 10]) (WithLp.toLp 2 ![1]) = _
    rw [witnessNlpStep_apply]; norm_num
  have hminlp : IsSrLmpcMinlpFeasible witnessNlpSpec u zeta := by
    rw [isSrLmpcMinlpFeasible_indicatorSelector_iff, isSrLmpcDiscreteFeasible_iff]
    refine ⟨?_, ?_, fun k j ↦ ?_, ?_⟩
    · rw [Fin.forall_fin_two, hx0, hx1]
      refine ⟨witnessNlp_ttc_check ?_, witnessNlp_ttc_check ?_⟩
      · simp [witnessNlpPos, witnessNlpVel, witnessNlpSpec, witnessNlpLead]
      · simp [witnessNlpPos, witnessNlpVel, witnessNlpSpec, witnessNlpLead]; norm_num
    · rw [Fin.forall_fin_two, hx0, hx1]
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;>
        (fin_cases j <;> simp [witnessNlpSpec]; all_goals norm_num)
    · fin_cases k; fin_cases j; simp [witnessNlpSpec, u]; norm_num
    · have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
      rw [hlast, hx1]; rfl
  have hdz : IsDeadZoneFree witnessNlpDeadZone (srHorizonStates witnessNlpSpec u) := by
    rw [isDeadZoneFree_iff, Fin.forall_fin_two, hx0, hx1]
    refine ⟨?_, ?_⟩
    · change ¬ ((WithLp.toLp 2 ![0, 10] : EuclideanSpace ℝ (Fin 2)) 0 < 0); norm_num
    · change ¬ ((WithLp.toLp 2 ![10, 11] : EuclideanSpace ℝ (Fin 2)) 0 < 0); norm_num
  have huncMinlp : IsUncertainMinlpFeasible witnessNlpSpec witnessNlpDeadZone u zeta :=
    ⟨hminlp, hdz⟩
  have huncDiag : IsUncertainDiagNlpFeasible witnessNlpSpec witnessNlpDeadZone u zeta :=
    (uncertainDiagNlp_feasible_iff_minlp witnessNlpSpec witnessNlpDeadZone u zeta).mpr huncMinlp
  have hnotLit : ¬ IsUncertainLiteralNlpFeasible witnessNlpSpec witnessNlpDeadZone u zeta := by
    intro hlit
    have hz0 := isUpperTriCompSelector_forces_zero_of_lt
      hlit.2.2.2.2.2 1 1 (by omega : (1 : Fin 3).val < 2)
    have hz1 : zeta 1 1 = 1 := indicatorSelector_apply_self 1 1
    linarith
  exact ⟨huncDiag, huncMinlp, hnotLit⟩

/-- Non-degenerate 2-state vehicle witness showing that reaching the final historical state
`Fin.last 2` satisfies `IsUncertainLiteralNlpFeasible` and selects `ℓStar = 0`, together with
strict safe-set growth and invariant preservation under Algorithm 1. -/
theorem nlpWitness_literal_and_algo_step :
    let specLast : SrLmpcSpec 2 1 1 2 1 2 :=
      { witnessNlpSpec with
        xInit := WithLp.toLp 2 ![10, 10]
        xLead := ![WithLp.toLp 2 ![40, 10], WithLp.toLp 2 ![50, 10]] }
    let uLast : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![0]]
    let zetaLast : Fin 2 → Fin 3 → ℝ := indicatorSelector 0 (Fin.last 2)
    let st0 : SrLmpcAlgoState 2 1 1 2 :=
      srLmpcAlgoInit (witnessNlpHistStates 0) ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![0]]
        (fun _ ↦ 1) (witnessNlpHistCost 0)
    let st1 : SrLmpcAlgoState 2 1 1 2 :=
      srLmpcAlgoInnerStep st0 (fun _ ↦ 1) (witnessNlpHistCost 1)
        (witnessNlpHistStates 1) ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![0]]
    IsUncertainLiteralNlpFeasible specLast witnessNlpDeadZone uLast zetaLast ∧
    st1.iterCount = 1 ∧
    st0.safeSet ⊂ st1.safeSet ∧
    st1.safeSet ⊆
      {x : EuclideanSpace ℝ (Fin 2) | InBox witnessNlpSpec.xMin witnessNlpSpec.xMax x} := by
  intro specLast uLast zetaLast st0 st1
  have hx0 : srHorizonStates specLast uLast 0 = WithLp.toLp 2 ![10, 10] := rfl
  have hx1 : srHorizonStates specLast uLast 1 = WithLp.toLp 2 ![20, 10] := by
    have hs : (1 : Fin 2) = (0 : Fin 1).succ := Fin.ext (by simp)
    rw [hs, srHorizonStates_succ]
    change witnessNlpStep (srHorizonStates specLast uLast 0) (uLast 0) = _
    rw [hx0]
    change witnessNlpStep (WithLp.toLp 2 ![10, 10]) (WithLp.toLp 2 ![0]) = _
    rw [witnessNlpStep_apply]; norm_num
  have hlit : IsUncertainLiteralNlpFeasible specLast witnessNlpDeadZone uLast zetaLast := by
    rw [isUncertainLiteralNlpFeasible_iff]
    refine ⟨?_, ?_, fun k j ↦ ?_, ?_, ?_, isUpperTriCompSelector_indicatorSelector_last 0⟩
    · rw [Fin.forall_fin_two, hx0, hx1]
      refine ⟨witnessNlp_ttc_check ?_, witnessNlp_ttc_check ?_⟩ <;>
        simp [witnessNlpPos, witnessNlpVel, specLast]
    · rw [Fin.forall_fin_two, hx0, hx1]
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;>
        (fin_cases j <;> simp [specLast, witnessNlpSpec]; all_goals norm_num)
    · fin_cases k; fin_cases j; simp [specLast, witnessNlpSpec, uLast]
    · rw [isDeadZoneFree_iff, Fin.forall_fin_two, hx0, hx1]
      refine ⟨?_, ?_⟩
      · change ¬ ((WithLp.toLp 2 ![10, 10] : EuclideanSpace ℝ (Fin 2)) 0 < 0); norm_num
      · change ¬ ((WithLp.toLp 2 ![20, 10] : EuclideanSpace ℝ (Fin 2)) 0 < 0); norm_num
    · rw [witnessNlp_sum_indicator_smul specLast.histStates 0 (Fin.last 2)]
      have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
      rw [hlast, hx1]; rfl
  have hsub : st0.safeSet ⊆ st1.safeSet := srLmpcAlgoInnerStep_safeSet_subset st0 _ _ _ _
  have hnot_sub : ¬ (st1.safeSet ⊆ st0.safeSet) := by
    intro hsup
    have hmem0 := hsup (Or.inl ⟨0, rfl⟩ : WithLp.toLp 2 ![10, 11] ∈ st1.safeSet)
    rw [srLmpcAlgoInit_safeSet] at hmem0
    obtain ⟨k, hk⟩ := hmem0
    fin_cases k <;>
      · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hk
        simp [witnessNlpHistStates] at h1
  have hbox : ∀ ℓ : Fin 2, ∀ k : Fin 2,
      InBox witnessNlpSpec.xMin witnessNlpSpec.xMax (witnessNlpHistStates ℓ k.succ) := by
    intro ℓ k j
    fin_cases ℓ <;> fin_cases k <;> fin_cases j <;>
      simp [witnessNlpSpec, witnessNlpHistStates] <;> norm_num
  have hinv : st1.safeSet ⊆
      {x : EuclideanSpace ℝ (Fin 2) | InBox witnessNlpSpec.xMin witnessNlpSpec.xMax x} :=
    srLmpcAlgoInnerStep_preserves_safeSet_invariant st0 _ _ _ _
      {x : EuclideanSpace ℝ (Fin 2) | InBox witnessNlpSpec.xMin witnessNlpSpec.xMax x}
      (srLmpcAlgoInit_safeSet_subset _ _ _ _ _ (hbox 0)) (hbox 1)
  exact ⟨hlit, rfl, ⟨hsub, hnot_sub⟩, hinv⟩

end Witness

end Papers.arxiv_1908_02879

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesus E. Contreras-Ocaña, Yize Chen, Uzma
   Siddiqi, Baosen Zhang, "Non-Wire Alternatives: an Additional Value Stream for Distributed
   Energy Resources", arXiv:1906.01867v1, https://arxiv.org/abs/1906.01867. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1906_01867.Planning
public import Papers.arxiv_1906_01867.Robust

import Mathlib.Tactic.FinCases

/-!
# Formalization Notes: Counterexamples and Amended Formulations

Compiling Lean 4 counterexamples (on genuine carriers satisfying every standing assumption of the
paper) together with the sharp amended formulations for the compiled-source discrepancies in
Contreras-Ocaña, Chen, Siddiqi, and Zhang (`arXiv:1906.01867v1`):

1. **1-based year indexing and strict inequality in the capacity expansion reformulation**:
   with 1-based planning years `a ∈ {1, ..., A}`, the strict constraint `a < δ` permits delaying
   expansion to `δ' = δ* + 1` at strictly lower cost (`100 < 110`). Even changing `<` to `≤`
   while retaining continuous real `δ ∈ [0, A]` allows `δ = 1.5` and leaves the infimum `100`
   unattained. The repaired discrete 1-based (`a + 1 ≤ δ`, `δ : ℕ`) and 0-based (`a < δ`)
   formulations uniquely attain the minimum at `capExYear`.
2. **Omission of `j = 0` in the Appendix D fixed-year sweep**: sweeping `P(j)` only over
   `j ∈ {1, ..., A}` misses immediate expansion `j = 0`, which can be the unique feasible and
   optimal expansion step when year-0 base load exceeds `peakLimit` even at maximum NWA capacity.
3. **Non-unimodality of the fixed-year subproblem value `j ↦ P(j)`**: even for convex linear-cost
   PV planning (`IsConvexNwaTech`), `j ↦ fixedCapExProblemValue P j` can rise (`121 < 125`) and
   then fall (`115 < 121`), causing sequential early stopping at `j = 1` to return `121` instead
   of the true optimal value `115`. Exhaustive minimization over all feasible `j ∈ {0, ..., A}`
   recovers `sInf (origObjSet P hT)`.
4. **Unsummed `p_{i,j}` and realized `a_{i,j}` in the Appendix C robust counterpart**: dropping the
   sum over `j ∈ J_i` in the first constraint weakens the robust counterpart, admitting witnesses
   that satisfy all printed constraints while violating `IsRobustLinearFeasible`. Replacing the
   realized entries with nominal entries `abar` and summing `p_{i,j}` over `J_i` yields
   `IsBertsimasSimWitness`, which is equivalent to `IsRobustLinearFeasible`.

## Main declarations

- `IsOneBasedCapExRule`, `IsOneBasedStrictLtFeasible`, `IsOneBasedLeRealFeasible`,
  `IsOneBasedNatFeasible`, `exists_oneBased_strictLt_refutes_lemma1`,
  `exists_oneBased_strictLt_epigraph_below_origObj`, `exists_oneBased_le_real_unattained`,
  `repaired_oneBasedNat_capEx_min`, `repaired_oneBasedNat_presentCapEx_eq_sInf`,
  `repaired_zeroBasedReal_capEx_min`.
- `exists_omitting_zero_misses_feasible_expansion`,
  `sInf_origObjSet_eq_sInf_feasible_fixedCapExProblemValue`,
  `exists_min_fixedCapExProblemValue_eq_sInf_origObjSet`.
- `exists_alg1_early_stop_suboptimal`.
- `IsPrintedAppendixCConstraint`, `exists_bertsimasSimWitness_implies_exists_printedAppendixC`,
  `exists_printed_appendixC_witness_not_robustFeasible`,
  `exists_printed_appendixC_realizedA_not_robustFeasible`, `repaired_bertsimasSim_equivalence`.

## Source correspondence

- `Cap_Ex_Problem.tex`, Section II (Eq. (1), Lemma 1, Eq. (3) / Eq. (3c)) and `Appendices.tex`,
  Appendix A.
- `NWAs_planning.tex`, Section IV.A (Eq. (7) / Eq. (7e)), and `Appendices.tex`, Appendix D
  (Eq. (13) / Eq. (13c), final paragraph).
- `Solution_technique.tex`, Section V.B (Algorithm 1).
- `Appendices.tex`, Appendix C (Eq. (12) / Eq. (12b)).

## Formalization Notes

Each section below formalizes a genuine-carrier counterexample satisfying all standing assumptions
of `arXiv:1906.01867v1`, paired with the corresponding sharp amended theorem. See `README.md`
(`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1906_01867

open scoped BigOperators Matrix

/-! ### 1. 1-Based Year Indexing, Strict Inequality, and Continuous Real Expansion Time -/

section CapExErrata

/-- 1-based capacity expansion decision rule predicate on `Fin A`: 1-based year `a.1 + 1` satisfies
`lp a ≤ lbar` for all `a.1 + 1 ≤ δ`, and if `δ < A` then 1-based year `δ + 1` satisfies
`lbar < lp ⟨δ, h⟩`. -/
def IsOneBasedCapExRule {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) (δ : ℕ) : Prop :=
  δ ≤ A ∧ (∀ a : Fin A, a.1 + 1 ≤ δ → lp a ≤ lbar) ∧ (∀ h : δ < A, lbar < lp ⟨δ, h⟩)

lemma isOneBasedCapExRule_def {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) (δ : ℕ) :
    IsOneBasedCapExRule lbar lp δ =
      (δ ≤ A ∧ (∀ a : Fin A, a.1 + 1 ≤ δ → lp a ≤ lbar) ∧ (∀ h : δ < A, lbar < lp ⟨δ, h⟩)) :=
  rfl

@[simp, grind =] lemma isOneBasedCapExRule_iff {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) (δ : ℕ) :
    IsOneBasedCapExRule lbar lp δ ↔
      δ ≤ A ∧ (∀ a : Fin A, a.1 + 1 ≤ δ → lp a ≤ lbar) ∧ (∀ h : δ < A, lbar < lp ⟨δ, h⟩) :=
  Iff.rfl

/-- Equivalence between the 1-based rule predicate `IsOneBasedCapExRule` and the 0-based rule
predicate `IsCapExRule`. -/
theorem isOneBasedCapExRule_iff_isCapExRule {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) (δ : ℕ) :
    IsOneBasedCapExRule lbar lp δ ↔ IsCapExRule lbar lp δ := by
  simp only [isOneBasedCapExRule_iff, isCapExRule_iff, Nat.succ_le_iff]

/-- 1-based strict less-than constraint for real expansion variable `δ ∈ [0, A]`: requires
`lp a ≤ lbar` whenever the 1-based year `(a.1 + 1 : ℝ)` is strictly less than `δ`. -/
def IsOneBasedStrictLtFeasible {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ δ ≤ A ∧ ∀ a : Fin A, (a.1 + 1 : ℝ) < δ → lp a ≤ lbar

lemma isOneBasedStrictLtFeasible_def {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) (δ : ℝ) :
    IsOneBasedStrictLtFeasible lbar lp δ =
      (0 ≤ δ ∧ δ ≤ A ∧ ∀ a : Fin A, (a.1 + 1 : ℝ) < δ → lp a ≤ lbar) := rfl

@[simp, grind =] lemma isOneBasedStrictLtFeasible_iff {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ)
    (δ : ℝ) :
    IsOneBasedStrictLtFeasible lbar lp δ ↔
      0 ≤ δ ∧ δ ≤ A ∧ ∀ a : Fin A, (a.1 + 1 : ℝ) < δ → lp a ≤ lbar := Iff.rfl

/-- 1-based non-strict inequality constraint for real expansion variable `δ ∈ [0, A]`: requires
`lp a ≤ lbar` whenever the 1-based year `(a.1 + 1 : ℝ) ≤ δ`. -/
def IsOneBasedLeRealFeasible {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ δ ≤ A ∧ ∀ a : Fin A, (a.1 + 1 : ℝ) ≤ δ → lp a ≤ lbar

lemma isOneBasedLeRealFeasible_def {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) (δ : ℝ) :
    IsOneBasedLeRealFeasible lbar lp δ =
      (0 ≤ δ ∧ δ ≤ A ∧ ∀ a : Fin A, (a.1 + 1 : ℝ) ≤ δ → lp a ≤ lbar) := rfl

@[simp, grind =] lemma isOneBasedLeRealFeasible_iff {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ)
    (δ : ℝ) :
    IsOneBasedLeRealFeasible lbar lp δ ↔
      0 ≤ δ ∧ δ ≤ A ∧ ∀ a : Fin A, (a.1 + 1 : ℝ) ≤ δ → lp a ≤ lbar := Iff.rfl

/-- Repaired 1-based integer constraint for `δ : ℕ` (`δ ≤ A` and `a.1 + 1 ≤ δ → lp a ≤ lbar`). -/
def IsOneBasedNatFeasible {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) (δ : ℕ) : Prop :=
  δ ≤ A ∧ ∀ a : Fin A, a.1 + 1 ≤ δ → lp a ≤ lbar

lemma isOneBasedNatFeasible_def {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) (δ : ℕ) :
    IsOneBasedNatFeasible lbar lp δ = (δ ≤ A ∧ ∀ a : Fin A, a.1 + 1 ≤ δ → lp a ≤ lbar) := rfl

@[simp, grind =] lemma isOneBasedNatFeasible_iff {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) (δ : ℕ) :
    IsOneBasedNatFeasible lbar lp δ ↔ δ ≤ A ∧ ∀ a : Fin A, a.1 + 1 ≤ δ → lp a ≤ lbar := Iff.rfl

/-- Counterexample refuting the 1-based strict less-than capacity expansion reformulation:
with `A = 2`, `lbar = 60`, `lp = ![50, 70]`, `I = 121`, and `ρ = 0.1`, the decision rule selects
`δ = 1` with present cost `110`, whereas `δ' = 2` satisfies the strict constraint `a + 1 < δ'`
and achieves strictly smaller cost `100 < 110`. -/
theorem exists_oneBased_strictLt_refutes_lemma1 :
    ∃ (A : ℕ) (lbar : ℝ) (lp : Fin A → ℝ) (I ρ : ℝ) (δ : ℕ) (δ' : ℝ),
      0 < A ∧ 0 < I ∧ 0 < ρ ∧
      IsOneBasedCapExRule lbar lp δ ∧
      capExPresentCost I ρ δ = 110 ∧
      IsOneBasedStrictLtFeasible lbar lp δ' ∧
      capExPresentCostReal I ρ δ' = 100 ∧
      capExPresentCostReal I ρ δ' < capExPresentCost I ρ δ := by
  refine ⟨2, 60, ![50, 70], 121, 0.1, 1, 2, by decide, by norm_num, by norm_num, ?_, ?_, ?_, ?_,
    ?_⟩
  · refine ⟨by decide, fun a ha ↦ ?_, fun _ ↦ ?_⟩
    · have ha0 : a = 0 := Fin.ext (by omega)
      subst ha0; norm_num
    · norm_num
  · rw [capExPresentCost_apply]; norm_num
  · refine ⟨by norm_num, by norm_num, fun a ha ↦ ?_⟩
    fin_cases a
    · norm_num
    · exfalso; norm_num at ha
  · have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := rfl
    rw [capExPresentCostReal_apply, h2, Real.rpow_natCast]
    norm_num
  · have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := rfl
    rw [capExPresentCostReal_apply, capExPresentCost_apply, h2, Real.rpow_natCast]
    norm_num

private noncomputable def twoYearPvProblem (capMax : ℝ) :
    NwaPlanningProblem 2 1 Unit (fun _ ↦ ℝ) (fun _ ↦ Fin 2 → Fin 1 → ℝ) where
  tech := fun _ ↦ pvNwaTech ⟨capMax, fun _ _ ↦ 1, 3⟩
  baseLoad := fun a _ ↦ if a = 0 then 65 else 50
  opCost := fun _ _ ↦ 0
  peakCost := fun _ ↦ 0
  capExCost := 121
  discountRate := 0.1
  peakLimit := 60

/-- Counterexample showing that the 1-based strict less-than epigraph formulation admits a feasible
solution whose objective `100` is strictly below the true original optimal cost `110`. -/
theorem exists_oneBased_strictLt_epigraph_below_origObj :
    ∃ (P : NwaPlanningProblem 2 1 Unit (fun _ ↦ ℝ) (fun _ ↦ Fin 2 → Fin 1 → ℝ))
      (φ : Unit → ℝ) (x : Unit → Fin 2 → Fin 1 → ℝ) (lp : Fin 2 → ℝ) (δ' : ℝ),
      (∀ k, IsConvexNwaTech (P.tech k)) ∧
      0 < P.capExCost ∧ 0 < P.discountRate ∧
      IsOrigFeasible P φ x ∧
      (∀ a t, P.totalLoad x a t ≤ lp a) ∧
      IsOneBasedStrictLtFeasible P.peakLimit lp δ' ∧
      (∑ i : Unit, (P.opCost i (x i) + (P.tech i).invCost (φ i))) +
          P.peakCost lp + capExPresentCostReal P.capExCost P.discountRate δ' = 100 ∧
      sInf (origObjSet P (by decide)) = 110 := by
  let P : NwaPlanningProblem 2 1 Unit (fun _ ↦ ℝ) (fun _ ↦ Fin 2 → Fin 1 → ℝ) :=
    { twoYearPvProblem 0 with baseLoad := fun a _ ↦ if a = 0 then 50 else 70 }
  let φ : Unit → ℝ := fun _ ↦ 0
  let x : Unit → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 0
  let lp : Fin 2 → ℝ := fun a ↦ if a = 0 then 50 else 70
  have hOrig : IsOrigFeasible P φ x := fun _ ↦
    ⟨⟨le_rfl, le_rfl⟩, fun _ _ ↦ by simp [x, φ]⟩
  have hVal : ∀ φ' x', IsOrigFeasible P φ' x' → origObj P (by decide) φ' x' = 110 := by
    intro φ' x' h'
    have h0 := (h' ()).1
    simp only [P, twoYearPvProblem, pvNwaTech_invSet, mem_pvInvSet_iff] at h0
    have hφ0 : φ' () = 0 := le_antisymm h0.2 h0.1
    have hx0 : ∀ a t, x' () a t = 0 := fun a t ↦ by
      have hx := (h' ()).2 a t
      simpa [hφ0] using hx
    have hpeak0 : P.yearlyPeakLoad (by decide) x' 0 = 50 := by
      have htot : ∀ t : Fin 1, P.totalLoad x' 0 t = 50 := fun t ↦ by
        simp [P, twoYearPvProblem, hx0]
      have hle := P.le_yearlyPeakLoad (by decide) x' 0 0
      rw [htot 0] at hle
      exact le_antisymm ((P.yearlyPeakLoad_le_iff (by decide) x' 0).mpr fun t ↦ (htot t).le) hle
    have hpeak1 : P.yearlyPeakLoad (by decide) x' 1 = 70 := by
      have htot : ∀ t : Fin 1, P.totalLoad x' 1 t = 70 := fun t ↦ by
        simp [P, twoYearPvProblem, hx0]
      have hle := P.le_yearlyPeakLoad (by decide) x' 1 0
      rw [htot 0] at hle
      exact le_antisymm ((P.yearlyPeakLoad_le_iff (by decide) x' 1).mpr fun t ↦ (htot t).le) hle
    have hrule : capExYear P.peakLimit (P.yearlyPeakLoad (by decide) x') = 1 := by
      refine (eq_capExYear_of_isCapExRule ⟨by decide, fun a ha ↦ ?_, fun _ ↦ ?_⟩).symm
      · have ha0 : a = 0 := Fin.ext (by omega)
        subst ha0; rw [hpeak0]; norm_num [P, twoYearPvProblem]
      · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hpeak1]; norm_num [P, twoYearPvProblem]
    rw [origObj_apply, presentCapEx_apply, hrule]
    simp [P, twoYearPvProblem, hφ0]
    norm_num
  have hInf : sInf (origObjSet P (by decide)) = 110 := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨110, fun _ ⟨φ', x', h', hv⟩ ↦ hv ▸ (hVal φ' x' h').ge⟩
        ⟨φ, x, hOrig, hVal φ x hOrig⟩
    · refine le_csInf ⟨110, φ, x, hOrig, hVal φ x hOrig⟩ ?_
      rintro _ ⟨φ', x', h', rfl⟩
      exact (hVal φ' x' h').ge
  refine ⟨P, φ, x, lp, 2, fun _ ↦ isConvexNwaTech_pvNwaTech _,
    by norm_num [P, twoYearPvProblem], by norm_num [P, twoYearPvProblem], hOrig,
    fun a t ↦ ?_, ⟨by norm_num, by norm_num, fun a ha ↦ ?_⟩, ?_, hInf⟩
  · fin_cases a <;> fin_cases t <;> simp [P, twoYearPvProblem, x, lp]
  · fin_cases a
    · simp [lp, P, twoYearPvProblem]; norm_num
    · exfalso; norm_num at ha
  · have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := rfl
    simp only [Fintype.sum_unique, P, twoYearPvProblem, pvNwaTech_invCost, pvInvCost_apply, φ,
      mul_zero, add_zero, zero_add, capExPresentCostReal_apply, h2, Real.rpow_natCast]
    norm_num

private lemma bernoulli_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hmul : 0 ≤ (k : ℝ) * x * x := mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hx) hx
    calc 1 + ((k + 1 : ℕ) : ℝ) * x
        = (1 + (k : ℝ) * x) * (1 + x) - (k : ℝ) * x * x := by push_cast; ring
      _ ≤ (1 + (k : ℝ) * x) * (1 + x) := by linarith
      _ ≤ (1 + x) ^ k * (1 + x) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 + x) ^ (k + 1) := by rw [pow_succ]

/-- Counterexample showing that replacing `<` by `≤` while keeping real `δ ∈ [0, A]` admits
fractional `δ = 1.5` below `capExPresentCost I ρ 1` and leaves the infimum `100` unattained. -/
theorem exists_oneBased_le_real_unattained :
    ∃ (A : ℕ) (lbar : ℝ) (lp : Fin A → ℝ) (I ρ : ℝ) (δRule : ℕ) (δReal : ℝ),
      0 < A ∧ 0 < I ∧ 0 < ρ ∧
      IsOneBasedCapExRule lbar lp δRule ∧
      IsOneBasedLeRealFeasible lbar lp δReal ∧
      capExPresentCostReal I ρ δReal < capExPresentCost I ρ δRule ∧
      sInf ((capExPresentCostReal I ρ) '' {δ : ℝ | IsOneBasedLeRealFeasible lbar lp δ}) = 100 ∧
      ∀ δ : ℝ, IsOneBasedLeRealFeasible lbar lp δ →
        100 < capExPresentCostReal I ρ δ := by
  let lp : Fin 2 → ℝ := ![50, 70]
  have hStrict : ∀ δ : ℝ, IsOneBasedLeRealFeasible 60 lp δ →
      100 < capExPresentCostReal 121 0.1 δ := by
    intro δ ⟨_, _, hδ⟩
    have hlt2 : δ < 2 := by
      by_contra! hge
      have hbad := hδ 1 (by norm_num; exact hge)
      norm_num [lp] at hbad
    have hlt := strictAnti_capExPresentCostReal (by norm_num : (0 : ℝ) < 121)
      (by norm_num : (0 : ℝ) < 0.1) hlt2
    have h100 : capExPresentCostReal 121 0.1 2 = 100 := by
      have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := rfl
      rw [capExPresentCostReal_apply, h2, Real.rpow_natCast]
      norm_num
    linarith
  have hFeasIco : ∀ δ : ℝ, 0 ≤ δ → δ < 2 → IsOneBasedLeRealFeasible 60 lp δ := by
    intro δ h0 h2
    refine ⟨h0, h2.le, fun a ha ↦ ?_⟩
    fin_cases a
    · norm_num [lp]
    · exfalso; norm_num at ha; linarith
  have hInf : sInf
      ((capExPresentCostReal 121 0.1) '' {δ : ℝ | IsOneBasedLeRealFeasible 60 lp δ}) = 100 := by
    let S := (capExPresentCostReal 121 0.1) '' {δ : ℝ | IsOneBasedLeRealFeasible 60 lp δ}
    have hNe : S.Nonempty :=
      ⟨capExPresentCostReal 121 0.1 0, 0, hFeasIco 0 le_rfl (by norm_num), rfl⟩
    have hBdd : BddBelow S := ⟨100, fun _ ⟨δ, hδ, hv⟩ ↦ hv ▸ (hStrict δ hδ).le⟩
    refine le_antisymm ?_ (le_csInf hNe fun _ ⟨δ, hδ, hv⟩ ↦ hv ▸ (hStrict δ hδ).le)
    by_contra! hgt
    let ε : ℝ := sInf S - 100
    have hε : 0 < ε := sub_pos.mpr hgt
    obtain ⟨n, hn⟩ := exists_nat_gt (10 / ε + 1)
    have hn_pos : (0 : ℝ) < n := lt_trans (by positivity) hn
    have hn_gt1 : (1 : ℝ) < n :=
      lt_of_le_of_lt (by linarith [div_pos (by norm_num : (0 : ℝ) < 10) hε]) hn
    let δ : ℝ := 2 - ((n : ℝ))⁻¹
    have hinv_pos : 0 < ((n : ℝ))⁻¹ := inv_pos.mpr hn_pos
    have hinv_lt1 : ((n : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hn_gt1
    have hδ_feas : IsOneBasedLeRealFeasible 60 lp δ := hFeasIco δ (by linarith) (by linarith)
    have hbern : (1.1 : ℝ) ≤ (1 + 0.1 / (n : ℝ)) ^ n := by
      have hb := bernoulli_nonneg n (by positivity : 0 ≤ 0.1 / (n : ℝ))
      have hmul : (n : ℝ) * (0.1 / (n : ℝ)) = 0.1 := mul_div_cancel₀ 0.1 hn_pos.ne'
      linarith
    have hrpow : (1.1 : ℝ) ^ ((n : ℝ))⁻¹ ≤ 1 + 0.1 / (n : ℝ) := by
      have hr := Real.rpow_le_rpow (by norm_num) hbern hinv_pos.le
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hn_pos.ne',
        Real.rpow_one] at hr
      exact hr
    have hcost : capExPresentCostReal 121 0.1 δ = 100 * (1.1 : ℝ) ^ ((n : ℝ))⁻¹ := by
      rw [capExPresentCostReal_apply, show (1 + (0.1 : ℝ)) = 1.1 by norm_num,
        Real.rpow_sub (by norm_num),
        show (1.1 : ℝ) ^ (2 : ℝ) = (1.1 : ℝ) ^ ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
      have hne : (1.1 : ℝ) ^ ((n : ℝ))⁻¹ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      field_simp [hne]
      norm_num
    have hbound : capExPresentCostReal 121 0.1 δ ≤ 100 + 10 / (n : ℝ) := by
      rw [hcost]
      have h100 : 100 * (1 + 0.1 / (n : ℝ)) = 100 + 10 / (n : ℝ) := by ring
      linarith [mul_le_mul_of_nonneg_left hrpow (by norm_num : (0 : ℝ) ≤ 100)]
    have h10n : 10 / (n : ℝ) < ε := by
      have h10 : 10 / ε < (n : ℝ) := by linarith
      exact (div_lt_comm₀ hε hn_pos).mp h10
    have hcsInf : sInf S ≤ capExPresentCostReal 121 0.1 δ := csInf_le hBdd ⟨δ, hδ_feas, rfl⟩
    linarith
  refine ⟨2, 60, lp, 121, 0.1, 1, 1.5, by decide, by norm_num, by norm_num, ?_,
    hFeasIco 1.5 (by norm_num) (by norm_num), ?_, hInf, hStrict⟩
  · refine ⟨by decide, fun a ha ↦ ?_, fun _ ↦ ?_⟩
    · have ha0 : a = 0 := Fin.ext (by omega)
      subst ha0; norm_num [lp]
    · norm_num [lp]
  · rw [← capExPresentCostReal_natCast]
    exact strictAnti_capExPresentCostReal (by norm_num) (by norm_num) (by norm_num)

/-- The canonical expansion year `capExYear lbar lp` satisfies `IsOneBasedNatFeasible`. -/
theorem isOneBasedNatFeasible_capExYear {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) :
    IsOneBasedNatFeasible lbar lp (capExYear lbar lp) :=
  ⟨capExYear_le lbar lp, fun a ha ↦ (isCapExRule_capExYear lbar lp).2.1 a (Nat.succ_le_iff.mp ha)⟩

/-- Any integer step satisfying `IsOneBasedNatFeasible lbar lp δ` is bounded above by the unique
`IsOneBasedCapExRule` expansion step `δ*`. -/
theorem le_of_isOneBasedNatFeasible_of_isOneBasedCapExRule {A : ℕ} {lbar : ℝ} {lp : Fin A → ℝ}
    {δ δStar : ℕ} (hRule : IsOneBasedCapExRule lbar lp δStar)
    (hFeas : IsOneBasedNatFeasible lbar lp δ) : δ ≤ δStar := by
  by_contra! hgt
  have hltA : δStar < A := lt_of_lt_of_le hgt hFeas.1
  linarith [hRule.2.2 hltA, hFeas.2 ⟨δStar, hltA⟩ hgt]

/-- **Repaired 1-based discrete equivalence**: for positive `I` and `ρ`, `δ*` satisfies
`IsOneBasedCapExRule lbar lp δ*` if and only if `δ*` is feasible for `IsOneBasedNatFeasible` and
uniquely minimizes `capExPresentCost I ρ` over `IsOneBasedNatFeasible lbar lp`. -/
theorem repaired_oneBasedNat_capEx_min {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) {I ρ : ℝ}
    (hI : 0 < I) (hρ : 0 < ρ) (δStar : ℕ) :
    IsOneBasedCapExRule lbar lp δStar ↔
      IsOneBasedNatFeasible lbar lp δStar ∧
        ∀ δ : ℕ, IsOneBasedNatFeasible lbar lp δ →
          capExPresentCost I ρ δStar ≤ capExPresentCost I ρ δ ∧
            (capExPresentCost I ρ δ = capExPresentCost I ρ δStar → δ = δStar) := by
  constructor
  · intro hRule
    refine ⟨⟨hRule.1, hRule.2.1⟩, fun δ hFeas ↦ ?_⟩
    have hle := le_of_isOneBasedNatFeasible_of_isOneBasedCapExRule hRule hFeas
    refine ⟨(antitone_capExPresentCost hI.le hρ.le) hle, fun heq ↦ ?_⟩
    exact (strictAnti_capExPresentCost hI hρ).injective heq
  · rintro ⟨hFeas, hMin⟩
    refine ⟨hFeas.1, hFeas.2, fun hlt ↦ ?_⟩
    by_contra! hle
    have hSucc : IsOneBasedNatFeasible lbar lp (δStar + 1) := by
      refine ⟨hlt, fun a ha ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with hlt' | heq
      · exact hFeas.2 a hlt'
      · have ha' : a = ⟨δStar, hlt⟩ := Fin.ext heq
        subst ha'; exact hle
    have h1 := (hMin (δStar + 1) hSucc).1
    have h2 := strictAnti_capExPresentCost hI hρ (Nat.lt_succ_self δStar)
    linarith

/-- Under the repaired 1-based discrete formulation, `presentCapEx I ρ lbar lp` equals the infimum
of `capExPresentCost I ρ δ` over `IsOneBasedNatFeasible lbar lp δ`. -/
theorem repaired_oneBasedNat_presentCapEx_eq_sInf {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) {I ρ : ℝ}
    (hI : 0 < I) (hρ : 0 < ρ) :
    presentCapEx I ρ lbar lp =
      sInf ((capExPresentCost I ρ) '' {δ : ℕ | IsOneBasedNatFeasible lbar lp δ}) := by
  have hRule : IsOneBasedCapExRule lbar lp (capExYear lbar lp) :=
    (isOneBasedCapExRule_iff_isCapExRule lbar lp _).mpr (isCapExRule_capExYear lbar lp)
  have hMin := (repaired_oneBasedNat_capEx_min lbar lp hI hρ (capExYear lbar lp)).mp hRule
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨capExPresentCost I ρ (capExYear lbar lp), capExYear lbar lp, hMin.1, rfl⟩ ?_
    rintro _ ⟨δ, hδ, rfl⟩
    exact (hMin.2 δ hδ).1
  · exact csInf_le
      ⟨capExPresentCost I ρ (capExYear lbar lp), fun _ ⟨δ, hδ, hv⟩ ↦ hv ▸ (hMin.2 δ hδ).1⟩
      ⟨capExYear lbar lp, hMin.1, rfl⟩

/-- **Repaired 0-based real-exponent minimization**: on `{δ : ℝ | 0 ≤ δ ∧ δ ≤ A ∧
∀ a : Fin A, (a.1 : ℝ) < δ → lp a ≤ lbar}`, `capExPresentCostReal I ρ` attains its unique minimum
at `(capExYear lbar lp : ℝ)`. -/
theorem repaired_zeroBasedReal_capEx_min {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) {I ρ : ℝ}
    (hI : 0 < I) (hρ : 0 < ρ) :
    let S : Set ℝ := {δ : ℝ | 0 ≤ δ ∧ δ ≤ A ∧ ∀ a : Fin A, (a.1 : ℝ) < δ → lp a ≤ lbar}
    (capExYear lbar lp : ℝ) ∈ S ∧
      ∀ δ ∈ S, capExPresentCostReal I ρ (capExYear lbar lp : ℝ) ≤ capExPresentCostReal I ρ δ ∧
        (capExPresentCostReal I ρ δ = capExPresentCostReal I ρ (capExYear lbar lp : ℝ) →
          δ = (capExYear lbar lp : ℝ)) := by
  intro S
  have hmem : (capExYear lbar lp : ℝ) ∈ S := by
    refine ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (capExYear_le lbar lp), fun a ha ↦ ?_⟩
    exact (isCapExRule_capExYear lbar lp).2.1 a (Nat.cast_lt.mp ha)
  refine ⟨hmem, fun δ ⟨_, hδA, hδ⟩ ↦ ?_⟩
  have hle : δ ≤ (capExYear lbar lp : ℝ) := by
    by_contra! hgt
    have hltA : capExYear lbar lp < A :=
      lt_of_lt_of_le (Nat.cast_lt.mp (lt_of_lt_of_le hgt hδA)) le_rfl
    linarith [(isCapExRule_capExYear lbar lp).2.2 hltA, hδ ⟨capExYear lbar lp, hltA⟩ hgt]
  exact ⟨(antitone_capExPresentCostReal hI.le hρ.le) hle,
    fun heq ↦ (strictAnti_capExPresentCostReal hI hρ).injective heq⟩

end CapExErrata

/-! ### 2 & 3. Omission of `j = 0` and Non-Unimodality of `j ↦ P(j)` -/

section SubproblemSweepErrata

private lemma twoYearPvProblem_convex (capMax : ℝ) :
    ∀ k : Unit, IsConvexNwaTech ((twoYearPvProblem capMax).tech k) :=
  fun _ ↦ isConvexNwaTech_pvNwaTech _

private lemma twoYearPvProblem_totalLoad (capMax : ℝ) (x : Unit → Fin 2 → Fin 1 → ℝ) (a : Fin 2) :
    (twoYearPvProblem capMax).totalLoad x a 0 = (if a = 0 then 65 else 50) - x () a 0 := by
  simp [twoYearPvProblem, NwaPlanningProblem.totalLoad_apply, sub_eq_add_neg]

private lemma twoYearPvProblem_feasible_cap {capMax : ℝ}
    {φ : Unit → ℝ} {x : Unit → Fin 2 → Fin 1 → ℝ}
    (hOrig : IsOrigFeasible (twoYearPvProblem capMax) φ x) :
    0 ≤ φ () ∧ φ () ≤ capMax ∧ ∀ a : Fin 2, x () a 0 = φ () := by
  have h0 := hOrig ()
  simp only [twoYearPvProblem, pvNwaTech_invSet, mem_pvInvSet_iff, pvNwaTech_opSet,
    mem_pvOpSet_iff] at h0
  exact ⟨h0.1.1, h0.1.2, fun a ↦ by simpa using h0.2 a 0⟩

private lemma twoYearPvProblem_epigraphObj_eq (capMax : ℝ) (φ : Unit → ℝ)
    (x : Unit → Fin 2 → Fin 1 → ℝ) (lp : Fin 2 → ℝ) (j : ℕ) :
    epigraphObj (twoYearPvProblem capMax) φ x lp j = 3 * φ () + 121 / (1 + 0.1) ^ j := by
  simp [twoYearPvProblem, epigraphObj_apply, capExPresentCost_apply]

/-- Counterexample showing that sweeping `P(j)` only over `j ∈ {1, ..., A}` omits `j = 0`, which
can be the unique feasible and optimal expansion step on a valid convex NWA planning problem. -/
theorem exists_omitting_zero_misses_feasible_expansion :
    ∃ (P : NwaPlanningProblem 2 1 Unit (fun _ ↦ ℝ) (fun _ ↦ Fin 2 → Fin 1 → ℝ)),
      (∀ k, IsConvexNwaTech (P.tech k)) ∧
      0 < P.capExCost ∧ 0 < P.discountRate ∧
      (∀ j : ℕ, 0 < j → fixedCapExFeasibleSet P j = ∅) ∧
      ∃ (φ : Unit → ℝ) (x : Unit → Fin 2 → Fin 1 → ℝ) (lp : Fin 2 → ℝ),
        IsFixedCapExFeasible P 0 φ x lp ∧
        epigraphObj P φ x lp 0 = fixedCapExProblemValue P 0 ∧
        fixedCapExProblemValue P 0 = 121 ∧
        fixedCapExProblemValue P 0 = sInf (origObjSet P (by decide)) ∧
        (∀ j : ℕ, ∀ φ' x' lp', IsFixedCapExFeasible P j φ' x' lp' →
          j = 0 ∧ fixedCapExProblemValue P 0 ≤ epigraphObj P φ' x' lp' j) := by
  let P := twoYearPvProblem 2
  let φ₀ : Unit → ℝ := fun _ ↦ 0
  let x₀ : Unit → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 0
  let lp₀ : Fin 2 → ℝ := fun a ↦ if a = 0 then 65 else 50
  have hEmpty : ∀ j : ℕ, 0 < j → fixedCapExFeasibleSet P j = ∅ := by
    intro j hj
    rw [Set.eq_empty_iff_forall_notMem]
    rintro ⟨φ, x, lp⟩ hmem
    change IsFixedCapExFeasible P j φ x lp at hmem
    rcases hmem with ⟨horig, hload, hlim, _⟩
    rcases twoYearPvProblem_feasible_cap horig with ⟨_, hcap, hx⟩
    have hL0 := hload 0 0
    rw [twoYearPvProblem_totalLoad, hx 0] at hL0
    have hP0 := hlim 0 hj
    norm_num [P, twoYearPvProblem] at hL0 hP0
    linarith
  have hFeas0 : IsFixedCapExFeasible P 0 φ₀ x₀ lp₀ := by
    refine ⟨fun _ ↦ ⟨⟨le_rfl, by norm_num⟩, fun _ _ ↦ by simp [x₀, φ₀]⟩,
      fun a t ↦ ?_, fun _ ha ↦ by omega, by omega⟩
    fin_cases a <;> fin_cases t <;> simp [P, twoYearPvProblem, x₀, lp₀]
  have hLb0 : ∀ φ' x' lp', IsFixedCapExFeasible P 0 φ' x' lp' →
      121 ≤ epigraphObj P φ' x' lp' 0 := by
    intro φ' x' lp' h'
    rcases twoYearPvProblem_feasible_cap h'.1 with ⟨h0, _, _⟩
    rw [twoYearPvProblem_epigraphObj_eq]
    norm_num
    linarith
  have hVal0_eq : epigraphObj P φ₀ x₀ lp₀ 0 = 121 := by
    rw [twoYearPvProblem_epigraphObj_eq]; norm_num [φ₀]
  have hProb0 : fixedCapExProblemValue P 0 = 121 := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨121, fun _ ⟨φ', x', lp', h', hv⟩ ↦ hv ▸ hLb0 φ' x' lp' h'⟩
        ⟨φ₀, x₀, lp₀, hFeas0, hVal0_eq⟩
    · refine le_csInf ⟨121, φ₀, x₀, lp₀, hFeas0, hVal0_eq⟩ ?_
      rintro _ ⟨φ', x', lp', h', rfl⟩
      exact hLb0 φ' x' lp' h'
  have hOrig0 : origObj P (by decide) φ₀ x₀ = 121 := by
    have hpeak0 : P.yearlyPeakLoad (by decide) x₀ 0 = 65 := by
      have htot : ∀ t : Fin 1, P.totalLoad x₀ 0 t = 65 := fun t ↦ by
        simp [P, twoYearPvProblem, x₀]
      have hle := P.le_yearlyPeakLoad (by decide) x₀ 0 0
      rw [htot 0] at hle
      exact le_antisymm ((P.yearlyPeakLoad_le_iff (by decide) x₀ 0).mpr fun t ↦ (htot t).le) hle
    have hrule0 : capExYear P.peakLimit (P.yearlyPeakLoad (by decide) x₀) = 0 := by
      refine (eq_capExYear_of_isCapExRule ⟨by omega, fun a ha ↦ by omega, fun _ ↦ ?_⟩).symm
      rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hpeak0]; norm_num [P, twoYearPvProblem]
    rw [origObj_apply, presentCapEx_apply, hrule0]
    simp [P, twoYearPvProblem, φ₀]
  have hOrigLb : ∀ φ' x', IsOrigFeasible P φ' x' → 121 ≤ origObj P (by decide) φ' x' := by
    intro φ' x' h'
    rcases twoYearPvProblem_feasible_cap h' with ⟨h0, hcap, hx⟩
    have hpeak0 : 60 < P.yearlyPeakLoad (by decide) x' 0 := by
      refine lt_of_lt_of_le ?_ (P.le_yearlyPeakLoad (by decide) x' 0 0)
      rw [twoYearPvProblem_totalLoad, hx 0]
      simp only [↓reduceIte]; linarith
    have hrule0 : capExYear P.peakLimit (P.yearlyPeakLoad (by decide) x') = 0 := by
      refine (eq_capExYear_of_isCapExRule ⟨by omega, fun _ ha ↦ by omega, fun _ ↦ ?_⟩).symm
      simpa [P, twoYearPvProblem] using hpeak0
    rw [origObj_apply, presentCapEx_apply, hrule0]
    simp [P, twoYearPvProblem]
    linarith
  have hInfOrig : sInf (origObjSet P (by decide)) = 121 := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨121, fun _ ⟨φ', x', h', hv⟩ ↦ hv ▸ hOrigLb φ' x' h'⟩
        ⟨φ₀, x₀, hFeas0.1, hOrig0⟩
    · refine le_csInf ⟨121, φ₀, x₀, hFeas0.1, hOrig0⟩ ?_
      rintro _ ⟨φ', x', h', rfl⟩
      exact hOrigLb φ' x' h'
  refine ⟨P, twoYearPvProblem_convex 2, by norm_num [P, twoYearPvProblem],
    by norm_num [P, twoYearPvProblem], hEmpty, φ₀, x₀, lp₀, hFeas0, hVal0_eq.trans hProb0.symm,
    hProb0, hProb0.trans hInfOrig.symm, fun j φ' x' lp' h' ↦ ?_⟩
  have hj0 : j = 0 := by
    by_contra hjpos
    have hempty := hEmpty j (Nat.pos_of_ne_zero hjpos)
    have hmem : (φ', x', lp') ∈ fixedCapExFeasibleSet P j := h'
    rw [hempty] at hmem
    exact hmem
  subst hj0
  exact ⟨rfl, hProb0.le.trans (hLb0 φ' x' lp' h')⟩

/-- **Repaired exhaustive subproblem sweep**: under nonnegative `capExCost` and `discountRate` and
monotone `peakCost`, the original planning problem infimum `sInf (origObjSet P hT)` equals the
infimum of `fixedCapExProblemValue P j.1` over all feasible expansion steps `j : Fin (A + 1)`. -/
theorem sInf_origObjSet_eq_sInf_feasible_fixedCapExProblemValue
    {A T : ℕ} {ι : Type*} [Fintype ι] {Inv Op : ι → Type*}
    {P : NwaPlanningProblem A T ι Inv Op} (hT : 0 < T)
    (hI : 0 ≤ P.capExCost) (hρ : 0 ≤ P.discountRate)
    (hPeakMono : Monotone P.peakCost)
    (hNonempty : (origObjSet P hT).Nonempty)
    (hBdd : BddBelow (origObjSet P hT)) :
    sInf (origObjSet P hT) =
      sInf ((fun j : Fin (A + 1) ↦ fixedCapExProblemValue P j.1) ''
        {j : Fin (A + 1) | (fixedCapExObjSet P j.1).Nonempty}) := by
  let S : Set (Fin (A + 1)) := {j : Fin (A + 1) | (fixedCapExObjSet P j.1).Nonempty}
  have hle_orig : ∀ (j : ℕ) (φ : ∀ i, Inv i) (x : ∀ i, Op i) (lp : Fin A → ℝ),
      IsFixedCapExFeasible P j φ x lp →
      origObj P hT φ x ≤ epigraphObj P φ x lp j := by
    intro j φ x lp ⟨_, hload, hlim, hjA⟩
    have hpeak_le : ∀ a : Fin A, P.yearlyPeakLoad hT x a ≤ lp a :=
      fun a ↦ (P.yearlyPeakLoad_le_iff hT x a).mpr (hload a)
    have hcost_le : P.peakCost (P.yearlyPeakLoad hT x) ≤ P.peakCost lp := hPeakMono hpeak_le
    have hj_le : j ≤ capExYear P.peakLimit (P.yearlyPeakLoad hT x) := by
      by_contra! hgt
      have hltA : capExYear P.peakLimit (P.yearlyPeakLoad hT x) < A := lt_of_lt_of_le hgt hjA
      linarith [(isCapExRule_capExYear P.peakLimit (P.yearlyPeakLoad hT x)).2.2 hltA,
        hlim ⟨capExYear P.peakLimit (P.yearlyPeakLoad hT x), hltA⟩ hgt,
        hpeak_le ⟨capExYear P.peakLimit (P.yearlyPeakLoad hT x), hltA⟩]
    have hcap_le :
        presentCapEx P.capExCost P.discountRate P.peakLimit (P.yearlyPeakLoad hT x) ≤
          capExPresentCost P.capExCost P.discountRate j :=
      antitone_capExPresentCost hI hρ hj_le
    simp only [origObj_apply, epigraphObj_apply]
    linarith
  have hBddSub : ∀ j : ℕ, BddBelow (fixedCapExObjSet P j) := by
    intro j
    obtain ⟨L, hL⟩ := hBdd
    refine ⟨L, ?_⟩
    rintro _ ⟨φ, x, lp, hfeas, rfl⟩
    exact (hL ⟨φ, x, hfeas.1, rfl⟩).trans (hle_orig j φ x lp hfeas)
  have hS_ne : S.Nonempty := by
    obtain ⟨_, φ, x, hOrig, rfl⟩ := hNonempty
    let j0 : Fin (A + 1) :=
      ⟨capExYear P.peakLimit (P.yearlyPeakLoad hT x), Nat.lt_succ_of_le (capExYear_le _ _)⟩
    exact ⟨j0, ⟨origObj P hT φ x, φ, x, P.yearlyPeakLoad hT x,
      isEpigraphFeasible_yearlyPeakLoad P hT hOrig, epigraphObj_yearlyPeakLoad P hT φ x⟩⟩
  have hImg_ne : ((fun j : Fin (A + 1) ↦ fixedCapExProblemValue P j.1) '' S).Nonempty :=
    hS_ne.image _
  have hInf_le_sub : ∀ j ∈ S, sInf (origObjSet P hT) ≤ fixedCapExProblemValue P j.1 := by
    intro j hj
    refine le_csInf hj ?_
    rintro _ ⟨φ, x, lp, hfeas, rfl⟩
    exact (csInf_le hBdd ⟨φ, x, hfeas.1, rfl⟩).trans (hle_orig j.1 φ x lp hfeas)
  have hBddImg : BddBelow ((fun j : Fin (A + 1) ↦ fixedCapExProblemValue P j.1) '' S) :=
    ⟨sInf (origObjSet P hT), fun _ ⟨j, hj, hv⟩ ↦ hv ▸ hInf_le_sub j hj⟩
  refine le_antisymm (le_csInf hImg_ne fun _ ⟨j, hj, hv⟩ ↦ hv ▸ hInf_le_sub j hj) ?_
  refine le_csInf hNonempty ?_
  rintro _ ⟨φ, x, hOrig, rfl⟩
  let j0 : Fin (A + 1) :=
    ⟨capExYear P.peakLimit (P.yearlyPeakLoad hT x), Nat.lt_succ_of_le (capExYear_le _ _)⟩
  have hj0 : j0 ∈ S := ⟨origObj P hT φ x, φ, x, P.yearlyPeakLoad hT x,
    isEpigraphFeasible_yearlyPeakLoad P hT hOrig, epigraphObj_yearlyPeakLoad P hT φ x⟩
  have h1 := csInf_le hBddImg ⟨j0, hj0, rfl⟩
  have h2 : fixedCapExProblemValue P j0.1 ≤ origObj P hT φ x := by
    rw [← epigraphObj_yearlyPeakLoad P hT φ x]
    exact fixedCapExProblemValue_le_of_feasible (hBddSub j0.1)
      (isEpigraphFeasible_yearlyPeakLoad P hT hOrig)
  exact h1.trans h2

/-- Attainment corollary for the repaired exhaustive subproblem sweep: some feasible expansion step
`j* : Fin (A + 1)` attains `sInf (origObjSet P hT)`. -/
theorem exists_min_fixedCapExProblemValue_eq_sInf_origObjSet
    {A T : ℕ} {ι : Type*} [Fintype ι] {Inv Op : ι → Type*}
    {P : NwaPlanningProblem A T ι Inv Op} (hT : 0 < T)
    (hI : 0 ≤ P.capExCost) (hρ : 0 ≤ P.discountRate)
    (hPeakMono : Monotone P.peakCost)
    (hNonempty : (origObjSet P hT).Nonempty)
    (hBdd : BddBelow (origObjSet P hT)) :
    ∃ jStar : Fin (A + 1), (fixedCapExObjSet P jStar.1).Nonempty ∧
      fixedCapExProblemValue P jStar.1 = sInf (origObjSet P hT) ∧
      ∀ j : Fin (A + 1), (fixedCapExObjSet P j.1).Nonempty →
        fixedCapExProblemValue P jStar.1 ≤ fixedCapExProblemValue P j.1 := by
  classical
  let F : Finset (Fin (A + 1)) :=
    Finset.univ.filter fun j : Fin (A + 1) ↦ (fixedCapExObjSet P j.1).Nonempty
  have hF_ne : F.Nonempty := by
    obtain ⟨_, φ, x, hOrig, rfl⟩ := hNonempty
    refine ⟨⟨capExYear P.peakLimit (P.yearlyPeakLoad hT x),
      Nat.lt_succ_of_le (capExYear_le _ _)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨origObj P hT φ x, φ, x, P.yearlyPeakLoad hT x,
      isEpigraphFeasible_yearlyPeakLoad P hT hOrig, epigraphObj_yearlyPeakLoad P hT φ x⟩
  obtain ⟨jStar, hjStar, hmin⟩ :=
    Finset.exists_min_image F (fun j : Fin (A + 1) ↦ fixedCapExProblemValue P j.1) hF_ne
  have hjStar_ne : (fixedCapExObjSet P jStar.1).Nonempty := (Finset.mem_filter.mp hjStar).2
  have hmin' : ∀ j : Fin (A + 1), (fixedCapExObjSet P j.1).Nonempty →
      fixedCapExProblemValue P jStar.1 ≤ fixedCapExProblemValue P j.1 :=
    fun j hj ↦ hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  have heq : fixedCapExProblemValue P jStar.1 = sInf (origObjSet P hT) := by
    rw [sInf_origObjSet_eq_sInf_feasible_fixedCapExProblemValue hT hI hρ hPeakMono hNonempty hBdd]
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨fixedCapExProblemValue P jStar.1, jStar, hjStar_ne, rfl⟩ ?_
      rintro _ ⟨j, hj, rfl⟩
      exact hmin' j hj
    · exact csInf_le ⟨fixedCapExProblemValue P jStar.1, fun _ ⟨j, hj, hv⟩ ↦ hv ▸ hmin' j hj⟩
        ⟨jStar, hjStar_ne, rfl⟩
  exact ⟨jStar, hjStar_ne, heq, hmin'⟩

/-- Counterexample refuting unimodality and sequential early stopping: on a valid 2-year PV NWA
planning problem with positive `I` and `ρ`, `P(0) = 121 < 125 = P(1)` triggers early stopping at
`j = 1`, missing the strictly lower global optimum `P(2) = 115 = sInf (origObjSet P _)`. -/
theorem exists_alg1_early_stop_suboptimal :
    ∃ (P : NwaPlanningProblem 2 1 Unit (fun _ ↦ ℝ) (fun _ ↦ Fin 2 → Fin 1 → ℝ)),
      (∀ k, IsConvexNwaTech (P.tech k)) ∧
      0 < P.capExCost ∧ 0 < P.discountRate ∧
      (fixedCapExFeasibleSet P 0).Nonempty ∧
      (fixedCapExFeasibleSet P 1).Nonempty ∧
      (fixedCapExFeasibleSet P 2).Nonempty ∧
      fixedCapExProblemValue P 0 = 121 ∧
      fixedCapExProblemValue P 1 = 125 ∧
      fixedCapExProblemValue P 2 = 115 ∧
      fixedCapExProblemValue P 0 < fixedCapExProblemValue P 1 ∧
      fixedCapExProblemValue P 2 < fixedCapExProblemValue P 0 ∧
      sInf (origObjSet P (by decide)) = 115 := by
  let P := twoYearPvProblem 10
  let φ0 : Unit → ℝ := fun _ ↦ 0
  let x0 : Unit → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 0
  let lp0 : Fin 2 → ℝ := fun a ↦ if a = 0 then 65 else 50
  let φ5 : Unit → ℝ := fun _ ↦ 5
  let x5 : Unit → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 5
  let lp5 : Fin 2 → ℝ := fun a ↦ if a = 0 then 60 else 45
  have hFeas0 : IsFixedCapExFeasible P 0 φ0 x0 lp0 := by
    refine ⟨fun _ ↦ ⟨⟨le_rfl, by norm_num⟩, fun _ _ ↦ by simp [x0, φ0]⟩,
      fun a t ↦ ?_, fun _ ha ↦ by omega, by omega⟩
    fin_cases a <;> fin_cases t <;> simp [P, twoYearPvProblem, x0, lp0]
  have hFeas2 : IsFixedCapExFeasible P 2 φ5 x5 lp5 := by
    refine ⟨fun _ ↦ ⟨⟨by norm_num, by norm_num⟩, fun _ _ ↦ by simp [x5, φ5]⟩,
      fun a t ↦ ?_, fun a _ ↦ ?_, le_rfl⟩
    · fin_cases a <;> fin_cases t <;> simp [P, twoYearPvProblem, x5, lp5] <;> norm_num
    · fin_cases a
      · simp [lp5, P, twoYearPvProblem]
      · simp [lp5, P, twoYearPvProblem]; norm_num
  have hFeas1 : IsFixedCapExFeasible P 1 φ5 x5 lp5 :=
    isFixedCapExFeasible_anti P (by decide : 1 ≤ 2) hFeas2
  have hLb0 : ∀ φ x lp, IsFixedCapExFeasible P 0 φ x lp → 121 ≤ epigraphObj P φ x lp 0 := by
    intro φ x lp h
    rcases twoYearPvProblem_feasible_cap h.1 with ⟨hpos, _, _⟩
    rw [twoYearPvProblem_epigraphObj_eq]
    norm_num
    linarith
  have hLb1 : ∀ φ x lp, IsFixedCapExFeasible P 1 φ x lp → 125 ≤ epigraphObj P φ x lp 1 := by
    intro φ x lp h
    rcases twoYearPvProblem_feasible_cap h.1 with ⟨_, _, hx⟩
    have hL0 := h.2.1 0 0
    rw [twoYearPvProblem_totalLoad, hx 0] at hL0
    have hP0 := h.2.2.1 0 (by decide)
    norm_num [P, twoYearPvProblem] at hL0 hP0
    rw [twoYearPvProblem_epigraphObj_eq]
    norm_num
    linarith
  have hLb2 : ∀ φ x lp, IsFixedCapExFeasible P 2 φ x lp → 115 ≤ epigraphObj P φ x lp 2 := by
    intro φ x lp h
    rcases twoYearPvProblem_feasible_cap h.1 with ⟨_, _, hx⟩
    have hL0 := h.2.1 0 0
    rw [twoYearPvProblem_totalLoad, hx 0] at hL0
    have hP0 := h.2.2.1 0 (by decide)
    norm_num [P, twoYearPvProblem] at hL0 hP0
    rw [twoYearPvProblem_epigraphObj_eq]
    norm_num
    linarith
  have hEq0 : epigraphObj P φ0 x0 lp0 0 = 121 := by
    rw [twoYearPvProblem_epigraphObj_eq]; norm_num [φ0]
  have hEq1 : epigraphObj P φ5 x5 lp5 1 = 125 := by
    rw [twoYearPvProblem_epigraphObj_eq]; norm_num [φ5]
  have hEq2 : epigraphObj P φ5 x5 lp5 2 = 115 := by
    rw [twoYearPvProblem_epigraphObj_eq]; norm_num [φ5]
  have hVal0 : fixedCapExProblemValue P 0 = 121 := le_antisymm
    (csInf_le ⟨121, fun _ ⟨φ, x, lp, h, hv⟩ ↦ hv ▸ hLb0 φ x lp h⟩ ⟨φ0, x0, lp0, hFeas0, hEq0⟩)
    (le_csInf ⟨121, φ0, x0, lp0, hFeas0, hEq0⟩ fun _ ⟨φ, x, lp, h, hv⟩ ↦ hv ▸ hLb0 φ x lp h)
  have hVal1 : fixedCapExProblemValue P 1 = 125 := le_antisymm
    (csInf_le ⟨125, fun _ ⟨φ, x, lp, h, hv⟩ ↦ hv ▸ hLb1 φ x lp h⟩ ⟨φ5, x5, lp5, hFeas1, hEq1⟩)
    (le_csInf ⟨125, φ5, x5, lp5, hFeas1, hEq1⟩ fun _ ⟨φ, x, lp, h, hv⟩ ↦ hv ▸ hLb1 φ x lp h)
  have hVal2 : fixedCapExProblemValue P 2 = 115 := le_antisymm
    (csInf_le ⟨115, fun _ ⟨φ, x, lp, h, hv⟩ ↦ hv ▸ hLb2 φ x lp h⟩ ⟨φ5, x5, lp5, hFeas2, hEq2⟩)
    (le_csInf ⟨115, φ5, x5, lp5, hFeas2, hEq2⟩ fun _ ⟨φ, x, lp, h, hv⟩ ↦ hv ▸ hLb2 φ x lp h)
  have hInfOrig : sInf (origObjSet P (by decide)) = 115 := by
    have hOrigLb : ∀ φ x, IsOrigFeasible P φ x → 115 ≤ origObj P (by decide) φ x := by
      intro φ x h
      have hfeas : IsFixedCapExFeasible P (capExYear P.peakLimit (P.yearlyPeakLoad (by decide) x))
          φ x (P.yearlyPeakLoad (by decide) x) :=
        (isFixedCapExFeasible_iff P _ _ _ _).mpr
          (isEpigraphFeasible_yearlyPeakLoad P (by decide) h)
      have hle2 := capExYear_le P.peakLimit (P.yearlyPeakLoad (by decide) x)
      rw [← epigraphObj_yearlyPeakLoad P (by decide) φ x]
      have hcases : capExYear P.peakLimit (P.yearlyPeakLoad (by decide) x) = 0 ∨
          capExYear P.peakLimit (P.yearlyPeakLoad (by decide) x) = 1 ∨
          capExYear P.peakLimit (P.yearlyPeakLoad (by decide) x) = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · rw [h0]
        exact (by norm_num : (115 : ℝ) ≤ 121).trans (hLb0 φ x _ (by rw [h0] at hfeas; exact hfeas))
      · rw [h1]
        exact (by norm_num : (115 : ℝ) ≤ 125).trans (hLb1 φ x _ (by rw [h1] at hfeas; exact hfeas))
      · rw [h2]
        exact hLb2 φ x _ (by rw [h2] at hfeas; exact hfeas)
    have hpeak5 : capExYear P.peakLimit (P.yearlyPeakLoad (by decide) x5) = 2 := by
      rw [capExYear_eq_self_iff]
      intro a
      rw [NwaPlanningProblem.yearlyPeakLoad_le_iff]
      intro t
      fin_cases a <;> fin_cases t <;> simp [x5, P, twoYearPvProblem] <;> norm_num
    have hOrig5 : origObj P (by decide) φ5 x5 = 115 := by
      rw [← epigraphObj_yearlyPeakLoad P (by decide) φ5 x5, hpeak5,
        twoYearPvProblem_epigraphObj_eq]
      norm_num [φ5]
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨115, fun _ ⟨φ, x, h, hv⟩ ↦ hv ▸ hOrigLb φ x h⟩ ⟨φ5, x5, hFeas2.1, hOrig5⟩
    · refine le_csInf ⟨115, φ5, x5, hFeas2.1, hOrig5⟩ ?_
      rintro _ ⟨φ, x, h, rfl⟩
      exact hOrigLb φ x h
  refine ⟨P, twoYearPvProblem_convex 10, by norm_num [P, twoYearPvProblem],
    by norm_num [P, twoYearPvProblem], ⟨(φ0, x0, lp0), hFeas0⟩, ⟨(φ5, x5, lp5), hFeas1⟩,
    ⟨(φ5, x5, lp5), hFeas2⟩, hVal0, hVal1, hVal2, by linarith, by linarith, hInfOrig⟩

end SubproblemSweepErrata

/-! ### 4. Unsummed Dual Variable and Realized Matrix Entry in Robust Counterpart -/

section RobustCounterpartErrata

variable {m n : Type*} [Fintype n]

/-- Printed unsummed deterministic robust counterpart predicate where the first constraint omits
the sum over `j ∈ activeDeviationSet ahat i` and instead includes the single term `p i j`. -/
def IsPrintedAppendixCConstraint (abar ahat : Matrix m n ℝ) (b Γ : m → ℝ)
    (x y : n → ℝ) (z : m → ℝ) (p : m → n → ℝ) : Prop :=
  (∀ i j, (∑ k, abar i k * x k) + z i * Γ i + p i j ≤ b i) ∧
  (∀ i, ∀ j ∈ activeDeviationSet ahat i, ahat i j * y j ≤ z i + p i j) ∧
  (∀ j, -y j ≤ x j ∧ x j ≤ y j) ∧
  (∀ i, ∀ j ∈ activeDeviationSet ahat i, 0 ≤ p i j) ∧
  (∀ j, 0 ≤ y j) ∧
  (∀ i, 0 ≤ z i)

lemma isPrintedAppendixCConstraint_def (abar ahat : Matrix m n ℝ) (b Γ : m → ℝ)
    (x y : n → ℝ) (z : m → ℝ) (p : m → n → ℝ) :
    IsPrintedAppendixCConstraint abar ahat b Γ x y z p =
      ((∀ i j, (∑ k, abar i k * x k) + z i * Γ i + p i j ≤ b i) ∧
        (∀ i, ∀ j ∈ activeDeviationSet ahat i, ahat i j * y j ≤ z i + p i j) ∧
        (∀ j, -y j ≤ x j ∧ x j ≤ y j) ∧
        (∀ i, ∀ j ∈ activeDeviationSet ahat i, 0 ≤ p i j) ∧
        (∀ j, 0 ≤ y j) ∧
        (∀ i, 0 ≤ z i)) := rfl

@[simp, grind =] lemma isPrintedAppendixCConstraint_iff {abar ahat : Matrix m n ℝ}
    {b Γ : m → ℝ} {x y : n → ℝ} {z : m → ℝ} {p : m → n → ℝ} :
    IsPrintedAppendixCConstraint abar ahat b Γ x y z p ↔
      (∀ i j, (∑ k, abar i k * x k) + z i * Γ i + p i j ≤ b i) ∧
        (∀ i, ∀ j ∈ activeDeviationSet ahat i, ahat i j * y j ≤ z i + p i j) ∧
        (∀ j, -y j ≤ x j ∧ x j ≤ y j) ∧
        (∀ i, ∀ j ∈ activeDeviationSet ahat i, 0 ≤ p i j) ∧
        (∀ j, 0 ≤ y j) ∧
        (∀ i, 0 ≤ z i) := Iff.rfl

/-- Every Bertsimas–Sim witness yields a witness satisfying `IsPrintedAppendixCConstraint` (after
zeroing `p` outside `activeDeviationSet`), whereas the converse fails. -/
theorem exists_bertsimasSimWitness_implies_exists_printedAppendixC [DecidableEq n]
    {abar ahat : Matrix m n ℝ} {b Γ : m → ℝ} {x y : n → ℝ} {z : m → ℝ} {p : m → n → ℝ}
    (hw : IsBertsimasSimWitness abar ahat b Γ x y z p) :
    IsPrintedAppendixCConstraint abar ahat b Γ x y z
      (fun i j ↦ if j ∈ activeDeviationSet ahat i then p i j else 0) := by
  refine ⟨fun i j ↦ ?_, fun i j hj ↦ ?_, hw.2.2.1, fun i j hj ↦ ?_, hw.y_nonneg, hw.z_nonneg⟩
  · have hle : (if j ∈ activeDeviationSet ahat i then p i j else 0) ≤
        ∑ k ∈ activeDeviationSet ahat i, p i k := by
      split_ifs with hj
      · exact Finset.single_le_sum (fun k hk ↦ hw.p_nonneg i hk) hj
      · exact Finset.sum_nonneg fun k hk ↦ hw.p_nonneg i hk
    dsimp only
    linarith [hw.constraint_le i]
  · simpa only [hj, ↓reduceIte] using hw.dual_le i hj
  · simpa only [hj, ↓reduceIte] using hw.p_nonneg i hj

/-- Counterexample showing that the printed unsummed constraint `IsPrintedAppendixCConstraint`
strictly weakens robust feasibility: on a `1 × 2` system with `0 ≤ ahat` and `0 ≤ Γ ≤ |J_i|`,
the witness `(x, y, z, p)` satisfies all printed constraints yet violates
`IsRobustLinearFeasible abar ahat b Γ x` at `η = ![1, 1]`. -/
theorem exists_printed_appendixC_witness_not_robustFeasible :
    let abar : Matrix (Fin 1) (Fin 2) ℝ := 0
    let ahat : Matrix (Fin 1) (Fin 2) ℝ := ![![1, 1]]
    let b : Fin 1 → ℝ := ![1]
    let Γ : Fin 1 → ℝ := ![2]
    let x : Fin 2 → ℝ := ![1, 1]
    let y : Fin 2 → ℝ := ![1, 1]
    let z : Fin 1 → ℝ := ![0]
    let p : Fin 1 → Fin 2 → ℝ := ![![1, 1]]
    let η : Fin 2 → ℝ := ![1, 1]
    (∀ i j, 0 ≤ ahat i j) ∧
      (∀ i, 0 ≤ Γ i ∧ Γ i ≤ ((activeDeviationSet ahat i).card : ℝ)) ∧
      IsPrintedAppendixCConstraint abar ahat b Γ x y z p ∧
      η ∈ SymmBudgetedPerturbations ahat Γ 0 ∧
      b 0 < ∑ j, (abar 0 j + ahat 0 j * η j) * x j ∧
      ¬ IsRobustLinearFeasible abar ahat b Γ x ∧
      (¬ ∃ y' z' p', IsBertsimasSimWitness abar ahat b Γ x y' z' p') := by
  intro abar ahat b Γ x y z p η
  have hahat : ∀ i j, 0 ≤ ahat i j := fun i j ↦ by fin_cases i; fin_cases j <;> norm_num [ahat]
  have hact0 : activeDeviationSet ahat 0 = Finset.univ := by
    ext j
    rw [mem_activeDeviationSet_iff]
    fin_cases j <;> simp [ahat]
  have hΓ : ∀ i, 0 ≤ Γ i ∧ Γ i ≤ ((activeDeviationSet ahat i).card : ℝ) := fun i ↦ by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi; rw [hact0]; norm_num [Γ]
  have hPrinted : IsPrintedAppendixCConstraint abar ahat b Γ x y z p := by
    refine ⟨fun i j ↦ ?_, fun i j _ ↦ ?_, fun j ↦ ?_, fun i j _ ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i; fin_cases j <;> norm_num [abar, b, Γ, x, z, p]
    · fin_cases i; fin_cases j <;> norm_num [ahat, y, z, p]
    · fin_cases j <;> norm_num [x, y]
    · fin_cases i; fin_cases j <;> norm_num [p]
    · fin_cases j <;> norm_num [y]
    · fin_cases i; norm_num [z]
  have hη : η ∈ SymmBudgetedPerturbations ahat Γ 0 := by
    refine ⟨fun j ↦ by fin_cases j <;> norm_num [η], ?_⟩
    rw [hact0, Fin.sum_univ_two]; norm_num [η, Γ]
  have hViol : b 0 < ∑ j, (abar 0 j + ahat 0 j * η j) * x j := by
    rw [Fin.sum_univ_two]; norm_num [abar, ahat, b, x, η]
  have hNotRob : ¬ IsRobustLinearFeasible abar ahat b Γ x := fun h ↦
    not_lt_of_ge (h.le_of_mem 0 hη) hViol
  refine ⟨hahat, hΓ, hPrinted, hη, hViol, hNotRob, ?_⟩
  rintro ⟨y', z', p', hw'⟩
  exact hNotRob ((isRobustLinearFeasible_iff_exists_bertsimasSimWitness hahat fun i ↦ (hΓ i).1).mpr
    ⟨y', z', p', hw'⟩)

/-- Counterexample illustrating the realized-entry discrepancy: even with `∑_{j ∈ J_i} p_{i,j}`
present, substituting a favorable realized matrix `A ∈ symmBudgetedMatrixSet abar ahat Γ` in place
of the nominal matrix `abar` admits witnesses that violate `IsRobustLinearFeasible`. -/
theorem exists_printed_appendixC_realizedA_not_robustFeasible :
    let abar : Matrix (Fin 1) (Fin 2) ℝ := ![![1, 1]]
    let ahat : Matrix (Fin 1) (Fin 2) ℝ := ![![1, 1]]
    let A : Matrix (Fin 1) (Fin 2) ℝ := 0
    let b : Fin 1 → ℝ := ![2]
    let Γ : Fin 1 → ℝ := ![2]
    let x : Fin 2 → ℝ := ![1, 1]
    let y : Fin 2 → ℝ := ![1, 1]
    let z : Fin 1 → ℝ := ![1]
    let p : Fin 1 → Fin 2 → ℝ := 0
    (∀ i j, 0 ≤ ahat i j) ∧
      (∀ i, 0 ≤ Γ i ∧ Γ i ≤ ((activeDeviationSet ahat i).card : ℝ)) ∧
      A ∈ symmBudgetedMatrixSet abar ahat Γ ∧
      IsBertsimasSimWitness A ahat b Γ x y z p ∧
      ¬ IsRobustLinearFeasible abar ahat b Γ x := by
  intro abar ahat A b Γ x y z p
  have hahat : ∀ i j, 0 ≤ ahat i j := fun i j ↦ by fin_cases i; fin_cases j <;> norm_num [ahat]
  have hact0 : activeDeviationSet ahat 0 = Finset.univ := by
    ext j
    rw [mem_activeDeviationSet_iff]
    fin_cases j <;> simp [ahat]
  have hΓ : ∀ i, 0 ≤ Γ i ∧ Γ i ≤ ((activeDeviationSet ahat i).card : ℝ) := fun i ↦ by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi; rw [hact0]; norm_num [Γ]
  have hA : A ∈ symmBudgetedMatrixSet abar ahat Γ := by
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    refine ⟨![-1, -1], ⟨fun j ↦ by fin_cases j <;> norm_num, ?_⟩, fun j ↦ ?_⟩
    · rw [hact0, Fin.sum_univ_two]; norm_num [Γ]
    · fin_cases j <;> norm_num [A, abar, ahat]
  have hwA : IsBertsimasSimWitness A ahat b Γ x y z p := by
    refine ⟨fun i ↦ ?_, fun i j _ ↦ ?_, fun j ↦ ?_, fun i j _ ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i; simp [A, b, Γ, z, p]
    · fin_cases i; fin_cases j <;> norm_num [ahat, y, z, p]
    · fin_cases j <;> norm_num [x, y]
    · fin_cases i; fin_cases j <;> norm_num [p]
    · fin_cases j <;> norm_num [y]
    · fin_cases i; norm_num [z]
  have hη : (![1, 1] : Fin 2 → ℝ) ∈ SymmBudgetedPerturbations ahat Γ 0 := by
    refine ⟨fun j ↦ by fin_cases j <;> norm_num, ?_⟩
    rw [hact0, Fin.sum_univ_two]; norm_num [Γ]
  have hNotRob : ¬ IsRobustLinearFeasible abar ahat b Γ x := by
    intro h
    have h0 := h.le_of_mem 0 hη
    rw [Fin.sum_univ_two] at h0
    norm_num [abar, ahat, b, x] at h0
  exact ⟨hahat, hΓ, hA, hwA, hNotRob⟩

/-- **Repaired Bertsimas–Sim counterpart equivalence**: using the nominal matrix `abar` and summing
`p i j` over `activeDeviationSet ahat i`, `IsBertsimasSimWitness` is equivalent to
`IsRobustLinearFeasible` whenever `0 ≤ ahat` and `0 ≤ Γ`. -/
theorem repaired_bertsimasSim_equivalence {abar ahat : Matrix m n ℝ} {b Γ : m → ℝ} {x : n → ℝ}
    (h_ahat : ∀ i j, 0 ≤ ahat i j) (hΓ : ∀ i, 0 ≤ Γ i) :
    IsRobustLinearFeasible abar ahat b Γ x ↔
      ∃ y z p, IsBertsimasSimWitness abar ahat b Γ x y z p :=
  isRobustLinearFeasible_iff_exists_bertsimasSimWitness h_ahat hΓ

end RobustCounterpartErrata

end Papers.arxiv_1906_01867

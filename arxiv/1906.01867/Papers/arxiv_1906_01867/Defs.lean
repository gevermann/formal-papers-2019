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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Core Definitions for Non-Wire Alternatives Planning

Core mathematical definitions and foundational convexity properties for the non-wire alternatives
(NWAs) capacity expansion and distributed energy resource (DER) planning model of Contreras-Ocaña,
Chen, Siddiqi, and Zhang (`arXiv:1906.01867`):

1. **Capacity expansion decision rule and present cost**: the earliest-exceedance expansion step
   `capExYear` characterized uniquely by `IsCapExRule`, discrete present cost `capExPresentCost`,
   overall present cost `presentCapEx`, and the continuous real-exponent present cost
   `capExPresentCostReal` with global convexity and strict antitonicity.
2. **Generic NWA technology specification**: the six-element vector-space NWA interface `NwaTech`,
   its joint feasible graph `NwaTech.jointSet`, and the convexity/linearity predicate
   `IsConvexNwaTech`.
3. **Specific DER technologies**: Energy Efficiency (`EeParams`, `eeNwaTech`), Solar PV
   (`PvParams`, `pvNwaTech`), Demand Response (`DrParams`, `drNwaTech`), and Lithium-ion Energy
   Storage (`EsParams`, `EsOp`, `esOpSet`, `esNwaTech`, plus `esNwaTechInitialCap` and
   `esNwaTechWithInit`), all proved to satisfy `IsConvexNwaTech`.

The deterministic planning problem `NwaPlanningProblem`, epigraph formulations, fixed-year
subproblems `P(j)`, and the four-technology portfolio `fourTech` are defined in
`Papers.arxiv_1906_01867.Planning`.

## Main declarations

- `IsCapExRule`, `capExYear`, `capExPresentCost`, `presentCapEx`, `capExPresentCostReal`,
  `convexOn_capExPresentCostReal`, `strictAntiOn_capExPresentCostReal`.
- `NwaTech`, `NwaTech.jointSet`, `IsConvexNwaTech`, `convex_opSet_of_isConvexNwaTech`.
- `EeParams`, `eeNwaTech`, `isConvexNwaTech_eeNwaTech`.
- `PvParams`, `pvNwaTech`, `isConvexNwaTech_pvNwaTech`.
- `DrParams`, `drNwaTech`, `isConvexNwaTech_drNwaTech`.
- `EsParams`, `EsOp`, `esOpSet`, `esNwaTech`, `isConvexNwaTech_esNwaTech`,
  `esNwaTechInitialCap`, `isConvexNwaTech_esNwaTechInitialCap`, `esNwaTechWithInit`,
  `isConvexNwaTech_esNwaTechWithInit`.

## Source correspondence

Corresponds to Section II (`Cap_Ex_Problem.tex`, Eq. (1)–(2)) and Section III (`NWAs.tex`,
Eq. (4)–(5), generic NWA model and EE/PV/DR/ES models).

## Formalization Notes

See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1906_01867

open scoped BigOperators

/-! ### Helper Lemmas for Convexity and Linear Maps -/

private lemma convex_setOf_linear_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ) (c : ℝ) : Convex ℝ {x : E | L x = c} := by
  intro x hx y hy a b _ _ hab
  change L (a • x + b • y) = c
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx, hy]
  linear_combination c * hab

private lemma convex_setOf_linear_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ) : Convex ℝ {x : E | 0 ≤ L x} := by
  intro x hx y hy a b ha hb _
  change 0 ≤ L (a • x + b • y)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

private lemma convex_setOf_linear_bounds {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ) (lo hi : ℝ) : Convex ℝ {x : E | lo ≤ L x ∧ L x ≤ hi} := by
  intro x hx y hy a b ha hb hab
  change lo ≤ L (a • x + b • y) ∧ L (a • x + b • y) ≤ hi
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · have h1 : a * lo ≤ a * L x := mul_le_mul_of_nonneg_left hx.1 ha
    have h2 : b * lo ≤ b * L y := mul_le_mul_of_nonneg_left hy.1 hb
    linarith [show a * lo + b * lo = lo by linear_combination lo * hab]
  · have h1 : a * L x ≤ a * hi := mul_le_mul_of_nonneg_left hx.2 ha
    have h2 : b * L y ≤ b * hi := mul_le_mul_of_nonneg_left hy.2 hb
    linarith [show a * hi + b * hi = hi by linear_combination hi * hab]

private lemma convex_setOf_linear_pair_box {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L0 L1 : E →ₗ[ℝ] ℝ) : Convex ℝ {x : E | 0 ≤ L0 x ∧ L0 x ≤ L1 x} := by
  have hEq : {x : E | 0 ≤ L0 x ∧ L0 x ≤ L1 x} = {x | 0 ≤ L0 x} ∩ {x | 0 ≤ (L1 - L0) x} := by
    ext x; simp [sub_nonneg]
  rw [hEq]
  exact (convex_setOf_linear_nonneg L0).inter (convex_setOf_linear_nonneg (L1 - L0))

/-! ### 1. Capacity Expansion Decision Rule and Present Cost -/

section CapEx

/-- Capacity expansion rule predicate: `δ ≤ A` is the expansion step for peak load `lp` and limit
`lbar`, meaning `lp a ≤ lbar` for all years `a.1 < δ`, and if `δ < A` then `lbar < lp ⟨δ, h⟩`. -/
def IsCapExRule {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) (δ : ℕ) : Prop :=
  δ ≤ A ∧ (∀ a : Fin A, a.1 < δ → lp a ≤ lbar) ∧ (∀ h : δ < A, lbar < lp ⟨δ, h⟩)

lemma isCapExRule_def {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) (δ : ℕ) :
    IsCapExRule lbar lp δ ↔
      δ ≤ A ∧ (∀ a : Fin A, a.1 < δ → lp a ≤ lbar) ∧ (∀ h : δ < A, lbar < lp ⟨δ, h⟩) := Iff.rfl

@[simp, grind =] lemma isCapExRule_iff {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) (δ : ℕ) :
    IsCapExRule lbar lp δ ↔
      δ ≤ A ∧ (∀ a : Fin A, a.1 < δ → lp a ≤ lbar) ∧ (∀ h : δ < A, lbar < lp ⟨δ, h⟩) := Iff.rfl

/-- Uniqueness of the expansion step satisfying `IsCapExRule`. -/
theorem eq_of_isCapExRule {A : ℕ} {lbar : ℝ} {lp : Fin A → ℝ} {δ₁ δ₂ : ℕ}
    (h₁ : IsCapExRule lbar lp δ₁) (h₂ : IsCapExRule lbar lp δ₂) : δ₁ = δ₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hltA : δ₁ < A := lt_of_lt_of_le hlt h₂.1
    linarith [h₁.2.2 hltA, h₂.2.1 ⟨δ₁, hltA⟩ hlt]
  · have hltA : δ₂ < A := lt_of_lt_of_le hlt h₁.1
    linarith [h₂.2.2 hltA, h₁.2.1 ⟨δ₂, hltA⟩ hlt]

/-- Canonical capacity expansion year `δ ≤ A`: earliest year `a : Fin A` with `lbar < lp a`, or
`A` when `lp a ≤ lbar` for every year `a : Fin A`. -/
noncomputable def capExYear {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) : ℕ :=
  sInf {n : ℕ | n = A ∨ ∃ h : n < A, lbar < lp ⟨n, h⟩}

lemma capExYear_def {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) :
    capExYear lbar lp = sInf {n : ℕ | n = A ∨ ∃ h : n < A, lbar < lp ⟨n, h⟩} := rfl

/-- The canonical expansion step `capExYear lbar lp` never exceeds the horizon length `A`. -/
theorem capExYear_le {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) : capExYear lbar lp ≤ A :=
  Nat.sInf_le (Or.inl rfl)

/-- The canonical expansion step `capExYear lbar lp` satisfies `IsCapExRule lbar lp`. -/
theorem isCapExRule_capExYear {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) :
    IsCapExRule lbar lp (capExYear lbar lp) := by
  refine ⟨capExYear_le lbar lp, fun a ha ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hgt
    have hle : capExYear lbar lp ≤ a.1 := Nat.sInf_le (Or.inr ⟨a.2, hgt⟩)
    omega
  · have hmem : capExYear lbar lp ∈ {n : ℕ | n = A ∨ ∃ hn : n < A, lbar < lp ⟨n, hn⟩} :=
      Nat.sInf_mem ⟨A, Or.inl rfl⟩
    rcases hmem with heq | ⟨_, hgt⟩
    · omega
    · exact hgt

/-- Any expansion step satisfying `IsCapExRule lbar lp` equals `capExYear lbar lp`. -/
theorem eq_capExYear_of_isCapExRule {A : ℕ} {lbar : ℝ} {lp : Fin A → ℝ} {δ : ℕ}
    (h : IsCapExRule lbar lp δ) : δ = capExYear lbar lp :=
  eq_of_isCapExRule h (isCapExRule_capExYear lbar lp)

/-- Characterization of `capExYear lbar lp = δ` via `IsCapExRule`. -/
theorem capExYear_eq_iff {A : ℕ} {lbar : ℝ} {lp : Fin A → ℝ} {δ : ℕ} :
    capExYear lbar lp = δ ↔ IsCapExRule lbar lp δ :=
  ⟨fun h ↦ h ▸ isCapExRule_capExYear lbar lp, fun h ↦ (eq_capExYear_of_isCapExRule h).symm⟩

/-- `capExYear` equals the horizon `A` if and only if peak load never exceeds `lbar`. -/
theorem capExYear_eq_self_iff {A : ℕ} {lbar : ℝ} {lp : Fin A → ℝ} :
    capExYear lbar lp = A ↔ ∀ a : Fin A, lp a ≤ lbar := by
  rw [capExYear_eq_iff, isCapExRule_iff]
  exact ⟨fun ⟨_, hle, _⟩ a ↦ hle a a.2, fun h ↦ ⟨le_rfl, fun a _ ↦ h a, fun hlt ↦ by omega⟩⟩

/-- `capExYear` is strictly less than `A` if and only if some year strictly exceeds `lbar`. -/
theorem capExYear_lt_iff {A : ℕ} {lbar : ℝ} {lp : Fin A → ℝ} :
    capExYear lbar lp < A ↔ ∃ a : Fin A, lbar < lp a := by
  rw [lt_iff_le_and_ne, and_iff_right (capExYear_le lbar lp), ne_eq, capExYear_eq_self_iff]
  push Not
  rfl

/-- Equivalent `Finset.min'` formula for `capExYear lbar lp`. -/
theorem capExYear_eq_ite_min' {A : ℕ} (lbar : ℝ) (lp : Fin A → ℝ) :
    capExYear lbar lp = by
      classical
      exact
        let S : Finset (Fin A) := Finset.univ.filter fun a : Fin A ↦ lbar < lp a
        if h : S.Nonempty then (S.min' h).1 else A := by
  classical
  dsimp only
  split_ifs with hS
  · refine (eq_capExYear_of_isCapExRule ⟨(Finset.min' _ hS).2.le, fun a ha ↦ ?_, fun _ ↦ ?_⟩).symm
    · by_contra! hgt
      have hmem : a ∈ Finset.univ.filter (fun x : Fin A ↦ lbar < lp x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, hgt⟩
      exact absurd (Finset.min'_le _ a hmem) (not_le_of_gt (Fin.mk_lt_mk.mpr ha))
    · exact (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hS
    exact capExYear_eq_self_iff.mpr fun a ↦ le_of_not_gt (hS (Finset.mem_univ a))

/-- `capExYear` is monotone in the capacity limit `lbar`. -/
theorem capExYear_mono_lbar {A : ℕ} {lbar₁ lbar₂ : ℝ} (hle : lbar₁ ≤ lbar₂) (lp : Fin A → ℝ) :
    capExYear lbar₁ lp ≤ capExYear lbar₂ lp := by
  by_contra! hlt
  have hltA : capExYear lbar₂ lp < A := lt_of_lt_of_le hlt (capExYear_le lbar₁ lp)
  linarith [(isCapExRule_capExYear lbar₁ lp).2.1 ⟨capExYear lbar₂ lp, hltA⟩ hlt,
    (isCapExRule_capExYear lbar₂ lp).2.2 hltA]

/-- `capExYear` is antitone in the peak load vector `lp`. -/
theorem capExYear_anti_lp {A : ℕ} (lbar : ℝ) {lp₁ lp₂ : Fin A → ℝ} (hle : ∀ a, lp₁ a ≤ lp₂ a) :
    capExYear lbar lp₂ ≤ capExYear lbar lp₁ := by
  by_contra! hlt
  have hltA : capExYear lbar lp₁ < A := lt_of_lt_of_le hlt (capExYear_le lbar lp₂)
  linarith [(isCapExRule_capExYear lbar lp₁).2.2 hltA,
    (isCapExRule_capExYear lbar lp₂).2.1 ⟨capExYear lbar lp₁, hltA⟩ hlt,
    hle ⟨capExYear lbar lp₁, hltA⟩]

/-- Present cost `I / (1 + ρ) ^ δ` of a capacity expansion occurring at discrete step `δ : ℕ`. -/
noncomputable def capExPresentCost (I ρ : ℝ) (δ : ℕ) : ℝ :=
  I / (1 + ρ) ^ δ

lemma capExPresentCost_def (I ρ : ℝ) (δ : ℕ) :
    capExPresentCost I ρ δ = I / (1 + ρ) ^ δ := rfl

@[simp, grind =] lemma capExPresentCost_apply (I ρ : ℝ) (δ : ℕ) :
    capExPresentCost I ρ δ = I / (1 + ρ) ^ δ := rfl

lemma capExPresentCost_zero (I ρ : ℝ) : capExPresentCost I ρ 0 = I := by simp

theorem capExPresentCost_pos {I ρ : ℝ} (hI : 0 < I) (hρ : -1 < ρ) (δ : ℕ) :
    0 < capExPresentCost I ρ δ :=
  div_pos hI (pow_pos (by linarith) δ)

theorem capExPresentCost_nonneg {I ρ : ℝ} (hI : 0 ≤ I) (hρ : -1 ≤ ρ) (δ : ℕ) :
    0 ≤ capExPresentCost I ρ δ :=
  div_nonneg hI (pow_nonneg (by linarith) δ)

/-- For `0 < I` and `0 < ρ`, `capExPresentCost I ρ` is strictly antitone in `δ : ℕ`. -/
theorem strictAnti_capExPresentCost {I ρ : ℝ} (hI : 0 < I) (hρ : 0 < ρ) :
    StrictAnti (capExPresentCost I ρ) := fun _ _ hlt ↦
  div_lt_div_of_pos_left hI (pow_pos (by linarith) _) (pow_lt_pow_right₀ (by linarith) hlt)

/-- For `0 ≤ I` and `0 ≤ ρ`, `capExPresentCost I ρ` is antitone in `δ : ℕ`. -/
theorem antitone_capExPresentCost {I ρ : ℝ} (hI : 0 ≤ I) (hρ : 0 ≤ ρ) :
    Antitone (capExPresentCost I ρ) := fun _ _ hle ↦
  div_le_div_of_nonneg_left hI (pow_pos (by linarith) _) (pow_le_pow_right₀ (by linarith) hle)

/-- Present cost `I / (1 + ρ) ^ capExYear lbar lp` induced by yearly peaks `lp` and limit `lbar`. -/
noncomputable def presentCapEx {A : ℕ} (I ρ lbar : ℝ) (lp : Fin A → ℝ) : ℝ :=
  capExPresentCost I ρ (capExYear lbar lp)

lemma presentCapEx_def {A : ℕ} (I ρ lbar : ℝ) (lp : Fin A → ℝ) :
    presentCapEx I ρ lbar lp = capExPresentCost I ρ (capExYear lbar lp) := rfl

@[simp, grind =] lemma presentCapEx_apply {A : ℕ} (I ρ lbar : ℝ) (lp : Fin A → ℝ) :
    presentCapEx I ρ lbar lp = I / (1 + ρ) ^ (capExYear lbar lp) := rfl

theorem presentCapEx_eq_of_isCapExRule {A : ℕ} (I ρ : ℝ) {lbar : ℝ} {lp : Fin A → ℝ} {δ : ℕ}
    (h : IsCapExRule lbar lp δ) : presentCapEx I ρ lbar lp = capExPresentCost I ρ δ := by
  rw [presentCapEx_def, eq_capExYear_of_isCapExRule h]

theorem presentCapEx_mono_lp {A : ℕ} {I ρ : ℝ} (hI : 0 ≤ I) (hρ : 0 ≤ ρ) (lbar : ℝ)
    {lp₁ lp₂ : Fin A → ℝ} (hle : ∀ a, lp₁ a ≤ lp₂ a) :
    presentCapEx I ρ lbar lp₁ ≤ presentCapEx I ρ lbar lp₂ :=
  antitone_capExPresentCost hI hρ (capExYear_anti_lp lbar hle)

theorem presentCapEx_anti_lbar {A : ℕ} {I ρ : ℝ} {lbar₁ lbar₂ : ℝ} (hI : 0 ≤ I) (hρ : 0 ≤ ρ)
    (hle : lbar₁ ≤ lbar₂) (lp : Fin A → ℝ) :
    presentCapEx I ρ lbar₂ lp ≤ presentCapEx I ρ lbar₁ lp :=
  antitone_capExPresentCost hI hρ (capExYear_mono_lbar hle lp)

/-- Continuous real-exponent present cost `I / (1 + ρ) ^ δ` for `δ : ℝ`. -/
noncomputable def capExPresentCostReal (I ρ δ : ℝ) : ℝ :=
  I / (1 + ρ) ^ δ

lemma capExPresentCostReal_def (I ρ δ : ℝ) :
    capExPresentCostReal I ρ δ = I / (1 + ρ) ^ δ := rfl

@[simp, grind =] lemma capExPresentCostReal_apply (I ρ δ : ℝ) :
    capExPresentCostReal I ρ δ = I / (1 + ρ) ^ δ := rfl

lemma capExPresentCostReal_natCast (I ρ : ℝ) (δ : ℕ) :
    capExPresentCostReal I ρ (δ : ℝ) = capExPresentCost I ρ δ := by
  simp [capExPresentCostReal, capExPresentCost, Real.rpow_natCast]

theorem capExPresentCostReal_pos {I ρ : ℝ} (hI : 0 < I) (hρ : -1 < ρ) (δ : ℝ) :
    0 < capExPresentCostReal I ρ δ :=
  div_pos hI (Real.rpow_pos_of_pos (by linarith) δ)

/-- The real-exponent present cost `δ ↦ I / (1 + ρ) ^ δ` is convex on `ℝ` whenever `0 ≤ I` and
`-1 < ρ`. -/
theorem convexOn_capExPresentCostReal {I ρ : ℝ} (hI : 0 ≤ I) (hρ : -1 < ρ) :
    ConvexOn ℝ Set.univ (capExPresentCostReal I ρ) := by
  have h1ρ : 0 < 1 + ρ := by linarith
  have hsmul : ConvexOn ℝ Set.univ (fun δ : ℝ ↦ I * ((1 + ρ)⁻¹) ^ δ) :=
    (convexOn_rpow_left (inv_pos.mpr h1ρ)).smul hI
  refine hsmul.congr fun δ _ ↦ ?_
  dsimp only
  rw [capExPresentCostReal_apply, div_eq_mul_inv, Real.inv_rpow h1ρ.le]

/-- For positive `I` and `ρ`, `δ ↦ I / (1 + ρ) ^ δ` is strictly antitone on `ℝ`. -/
theorem strictAnti_capExPresentCostReal {I ρ : ℝ} (hI : 0 < I) (hρ : 0 < ρ) :
    StrictAnti (capExPresentCostReal I ρ) := fun δ₁ _ hlt ↦
  div_lt_div_of_pos_left hI (Real.rpow_pos_of_pos (by linarith) δ₁)
    (Real.rpow_lt_rpow_of_exponent_lt (by linarith) hlt)

/-- For positive `I` and `ρ`, `capExPresentCostReal I ρ` is strictly antitone on `Set.univ`. -/
theorem strictAntiOn_capExPresentCostReal {I ρ : ℝ} (hI : 0 < I) (hρ : 0 < ρ) :
    StrictAntiOn (capExPresentCostReal I ρ) Set.univ :=
  (strictAnti_capExPresentCostReal hI hρ).strictAntiOn Set.univ

/-- For nonnegative `I` and `ρ`, `capExPresentCostReal I ρ` is antitone on `ℝ`. -/
theorem antitone_capExPresentCostReal {I ρ : ℝ} (hI : 0 ≤ I) (hρ : 0 ≤ ρ) :
    Antitone (capExPresentCostReal I ρ) := fun δ₁ _ hle ↦
  div_le_div_of_nonneg_left hI (Real.rpow_pos_of_pos (by linarith) δ₁)
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hle)

end CapEx

/-! ### 2. Generic Non-Wire Alternative Technology -/

section GenericNwa

/-- Six-element specification of a generic NWA technology over `A` planning years and `T`
operating intervals per year, with investment carrier `Inv` and operating carrier `Op`. -/
@[ext]
structure NwaTech (A T : ℕ) (Inv Op : Type*) where
  /-- Feasible investment decision set `Φ`. -/
  invSet : Set Inv
  /-- Feasible operating regime set `X(φ)` for investment decision `φ`. -/
  opSet : Inv → Set Op
  /-- Net load contribution `l_{a,t}(x)` at year `a` and interval `t`. -/
  load : Op → Fin A → Fin T → ℝ
  /-- Investment cost `I^NW(φ)`. -/
  invCost : Inv → ℝ

/-- Joint feasible set `{(φ, x) | φ ∈ N.invSet ∧ x ∈ N.opSet φ}` of technology `N`. -/
def NwaTech.jointSet {A T : ℕ} {Inv Op : Type*} (N : NwaTech A T Inv Op) : Set (Inv × Op) :=
  {p | p.1 ∈ N.invSet ∧ p.2 ∈ N.opSet p.1}

lemma NwaTech.jointSet_def {A T : ℕ} {Inv Op : Type*} (N : NwaTech A T Inv Op) :
    N.jointSet = {p | p.1 ∈ N.invSet ∧ p.2 ∈ N.opSet p.1} := rfl

@[simp, grind =] lemma NwaTech.mem_jointSet_iff {A T : ℕ} {Inv Op : Type*}
    (N : NwaTech A T Inv Op) (p : Inv × Op) :
    p ∈ N.jointSet ↔ p.1 ∈ N.invSet ∧ p.2 ∈ N.opSet p.1 := Iff.rfl

/-- Convexity and linearity assumptions for a generic NWA technology: `invSet` and `jointSet` are
convex sets, `invCost` is convex on `invSet`, and `load` is linear in operating decisions. -/
def IsConvexNwaTech {A T : ℕ} {Inv Op : Type*}
    [AddCommGroup Inv] [Module ℝ Inv] [AddCommGroup Op] [Module ℝ Op]
    (N : NwaTech A T Inv Op) : Prop :=
  Convex ℝ N.invSet ∧ Convex ℝ N.jointSet ∧ ConvexOn ℝ N.invSet N.invCost ∧
    ∀ a t, IsLinearMap ℝ (fun x : Op ↦ N.load x a t)

lemma isConvexNwaTech_def {A T : ℕ} {Inv Op : Type*}
    [AddCommGroup Inv] [Module ℝ Inv] [AddCommGroup Op] [Module ℝ Op]
    (N : NwaTech A T Inv Op) :
    IsConvexNwaTech N ↔ Convex ℝ N.invSet ∧ Convex ℝ N.jointSet ∧
      ConvexOn ℝ N.invSet N.invCost ∧ ∀ a t, IsLinearMap ℝ (fun x : Op ↦ N.load x a t) := Iff.rfl

lemma isConvexNwaTech_iff {A T : ℕ} {Inv Op : Type*}
    [AddCommGroup Inv] [Module ℝ Inv] [AddCommGroup Op] [Module ℝ Op]
    (N : NwaTech A T Inv Op) :
    IsConvexNwaTech N ↔ Convex ℝ N.invSet ∧ Convex ℝ N.jointSet ∧
      ConvexOn ℝ N.invSet N.invCost ∧ ∀ a t, IsLinearMap ℝ (fun x : Op ↦ N.load x a t) := Iff.rfl

/-- Joint convexity of `N.jointSet` implies convexity of each fiber `N.opSet φ` for
`φ ∈ N.invSet`. -/
theorem convex_opSet_of_isConvexNwaTech {A T : ℕ} {Inv Op : Type*}
    [AddCommGroup Inv] [Module ℝ Inv] [AddCommGroup Op] [Module ℝ Op]
    {N : NwaTech A T Inv Op} (hN : IsConvexNwaTech N) {φ : Inv} (hφ : φ ∈ N.invSet) :
    Convex ℝ (N.opSet φ) := by
  intro x hx y hy a b ha hb hab
  have hp := hN.2.1 (⟨hφ, hx⟩ : (φ, x) ∈ N.jointSet) (⟨hφ, hy⟩ : (φ, y) ∈ N.jointSet) ha hb hab
  have h1 : (a • (φ, x) + b • (φ, y)).1 = φ := by
    change a • φ + b • φ = φ; rw [← add_smul, hab, one_smul]
  rw [NwaTech.mem_jointSet_iff, h1] at hp
  exact hp.2

end GenericNwa

/-! ### 3. Specific NWA Technologies: EE, PV, DR, and ES -/

section EnergyEfficiency

/-- Parameters defining the Energy Efficiency (EE) NWA technology with `B` piecewise-linear cost
segments over `A` years and `T` operating intervals per year. -/
@[ext]
structure EeParams (B A T : ℕ) where
  /-- Maximum fractional reduction in segment `b`. -/
  epsMax : Fin B → ℝ
  /-- Marginal cost of EE segment `b`. -/
  cost : Fin B → ℝ
  /-- Accuracy multiplier `α^EE_{a,t}` at year `a` and interval `t`. -/
  acc : Fin A → Fin T → ℝ
  /-- Reference pre-EE base load `l^b_{0,t}` at interval `t`. -/
  baseLoad0 : Fin T → ℝ

/-- Feasible EE percentage-reduction vector set `∏ b, [0, epsMax b]`. -/
def eeInvSet {B A T : ℕ} (P : EeParams B A T) : Set (Fin B → ℝ) :=
  {eps | ∀ b : Fin B, 0 ≤ eps b ∧ eps b ≤ P.epsMax b}

lemma eeInvSet_def {B A T : ℕ} (P : EeParams B A T) :
    eeInvSet P = {eps | ∀ b : Fin B, 0 ≤ eps b ∧ eps b ≤ P.epsMax b} := rfl

@[simp, grind =] lemma mem_eeInvSet_iff {B A T : ℕ} (P : EeParams B A T) (eps : Fin B → ℝ) :
    eps ∈ eeInvSet P ↔ ∀ b : Fin B, 0 ≤ eps b ∧ eps b ≤ P.epsMax b := Iff.rfl

theorem eeInvSet_nonempty_iff {B A T : ℕ} (P : EeParams B A T) :
    (eeInvSet P).Nonempty ↔ ∀ b : Fin B, 0 ≤ P.epsMax b :=
  ⟨fun ⟨_, heps⟩ b ↦ (heps b).1.trans (heps b).2, fun h ↦ ⟨0, fun b ↦ ⟨le_rfl, h b⟩⟩⟩

/-- Feasible EE schedules `r_{a,t} = acc_{a,t} * baseLoad0_t * ∑ b, eps_b`. -/
def eeOpSet {B A T : ℕ} (P : EeParams B A T) (eps : Fin B → ℝ) : Set (Fin A → Fin T → ℝ) :=
  {r | ∀ a t, r a t = P.acc a t * P.baseLoad0 t * ∑ b : Fin B, eps b}

lemma eeOpSet_def {B A T : ℕ} (P : EeParams B A T) (eps : Fin B → ℝ) :
    eeOpSet P eps = {r | ∀ a t, r a t = P.acc a t * P.baseLoad0 t * ∑ b : Fin B, eps b} := rfl

@[simp, grind =] lemma mem_eeOpSet_iff {B A T : ℕ} (P : EeParams B A T) (eps : Fin B → ℝ)
    (r : Fin A → Fin T → ℝ) :
    r ∈ eeOpSet P eps ↔ ∀ a t, r a t = P.acc a t * P.baseLoad0 t * ∑ b : Fin B, eps b := Iff.rfl

/-- Net load contribution of EE at `(a, t)`: `-r_{a,t}`. -/
def eeLoad {A T : ℕ} (r : Fin A → Fin T → ℝ) (a : Fin A) (t : Fin T) : ℝ := -r a t

lemma eeLoad_def {A T : ℕ} (r : Fin A → Fin T → ℝ) (a : Fin A) (t : Fin T) :
    eeLoad r a t = -r a t := rfl

@[simp, grind =] lemma eeLoad_apply {A T : ℕ} (r : Fin A → Fin T → ℝ) (a : Fin A) (t : Fin T) :
    eeLoad r a t = -r a t := rfl

/-- EE investment cost `∑ b, cost b * eps b`. -/
def eeInvCost {B A T : ℕ} (P : EeParams B A T) (eps : Fin B → ℝ) : ℝ :=
  ∑ b : Fin B, P.cost b * eps b

lemma eeInvCost_def {B A T : ℕ} (P : EeParams B A T) (eps : Fin B → ℝ) :
    eeInvCost P eps = ∑ b : Fin B, P.cost b * eps b := rfl

@[simp, grind =] lemma eeInvCost_apply {B A T : ℕ} (P : EeParams B A T) (eps : Fin B → ℝ) :
    eeInvCost P eps = ∑ b : Fin B, P.cost b * eps b := rfl

/-- Generic NWA technology instance for Energy Efficiency. -/
def eeNwaTech {B A T : ℕ} (P : EeParams B A T) :
    NwaTech A T (Fin B → ℝ) (Fin A → Fin T → ℝ) :=
  ⟨eeInvSet P, eeOpSet P, eeLoad, eeInvCost P⟩

lemma eeNwaTech_def {B A T : ℕ} (P : EeParams B A T) :
    eeNwaTech P = ⟨eeInvSet P, eeOpSet P, eeLoad, eeInvCost P⟩ := rfl

@[simp, grind =] lemma eeNwaTech_invSet {B A T : ℕ} (P : EeParams B A T) :
    (eeNwaTech P).invSet = eeInvSet P := rfl
@[simp, grind =] lemma eeNwaTech_opSet {B A T : ℕ} (P : EeParams B A T) :
    (eeNwaTech P).opSet = eeOpSet P := rfl
@[simp, grind =] lemma eeNwaTech_load {B A T : ℕ} (P : EeParams B A T) :
    (eeNwaTech P).load = eeLoad := rfl
@[simp, grind =] lemma eeNwaTech_invCost {B A T : ℕ} (P : EeParams B A T) :
    (eeNwaTech P).invCost = eeInvCost P := rfl

private noncomputable def eeJointLinear {B A T : ℕ} (P : EeParams B A T)
    (a : Fin A) (t : Fin T) : ((Fin B → ℝ) × (Fin A → Fin T → ℝ)) →ₗ[ℝ] ℝ where
  toFun p := p.2 a t - P.acc a t * P.baseLoad0 t * ∑ b : Fin B, p.1 b
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]; ring
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      RingHom.id_apply]; ring

/-- The Energy Efficiency NWA technology satisfies `IsConvexNwaTech`. -/
theorem isConvexNwaTech_eeNwaTech {B A T : ℕ} (P : EeParams B A T) :
    IsConvexNwaTech (eeNwaTech P) := by
  have hinv : Convex ℝ (eeInvSet P) := by
    rw [eeInvSet_def, show {eps : Fin B → ℝ | ∀ b, 0 ≤ eps b ∧ eps b ≤ P.epsMax b} =
        ⋂ b : Fin B, {eps : Fin B → ℝ | 0 ≤ eps b ∧ eps b ≤ P.epsMax b} by ext; simp]
    exact convex_iInter fun b ↦
      convex_setOf_linear_bounds (LinearMap.proj b : (Fin B → ℝ) →ₗ[ℝ] ℝ) 0 (P.epsMax b)
  refine ⟨hinv, ?_, ?_, ?_⟩
  · have hEq : (eeNwaTech P).jointSet =
        ((eeInvSet P) ×ˢ (Set.univ : Set (Fin A → Fin T → ℝ))) ∩
          ⋂ (a : Fin A) (t : Fin T), {p | eeJointLinear P a t p = 0} := by
      ext ⟨eps, r⟩; simp [eeJointLinear, sub_eq_zero]
    rw [hEq]
    exact (hinv.prod convex_univ).inter
      (convex_iInter fun a ↦ convex_iInter fun t ↦ convex_setOf_linear_eq (eeJointLinear P a t) 0)
  · refine ⟨hinv, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [eeNwaTech_invCost, eeInvCost_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ k : Fin B, P.cost k * (a * x k + b * y k)
        = a * ∑ k : Fin B, P.cost k * x k + b * ∑ k : Fin B, P.cost k * y k := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          refine congrArg₂ (· + ·) ?_ ?_ <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ _ := le_rfl
  · intro a t
    refine ⟨fun _ _ ↦ by simp only [eeNwaTech_load, eeLoad_apply, Pi.add_apply]; ring,
      fun _ _ ↦ by simp only [eeNwaTech_load, eeLoad_apply, Pi.smul_apply, smul_eq_mul]; ring⟩

end EnergyEfficiency

section SolarPv

/-- Parameters defining the Solar Photovoltaic (PV) NWA technology over `A` years and `T`
operating intervals per year. -/
@[ext]
structure PvParams (A T : ℕ) where
  /-- Maximum installable PV capacity. -/
  capMax : ℝ
  /-- Per-unit solar PV generation factor `α^PV_{a,t}`. -/
  perUnitGen : Fin A → Fin T → ℝ
  /-- Per-unit PV capacity investment cost. -/
  unitCost : ℝ

/-- Feasible PV installed capacity set `[0, capMax]`. -/
def pvInvSet {A T : ℕ} (P : PvParams A T) : Set ℝ := {cap | 0 ≤ cap ∧ cap ≤ P.capMax}

lemma pvInvSet_def {A T : ℕ} (P : PvParams A T) :
    pvInvSet P = {cap | 0 ≤ cap ∧ cap ≤ P.capMax} := rfl

@[simp, grind =] lemma mem_pvInvSet_iff {A T : ℕ} (P : PvParams A T) (cap : ℝ) :
    cap ∈ pvInvSet P ↔ 0 ≤ cap ∧ cap ≤ P.capMax := Iff.rfl

theorem pvInvSet_nonempty_iff {A T : ℕ} (P : PvParams A T) :
    (pvInvSet P).Nonempty ↔ 0 ≤ P.capMax :=
  ⟨fun ⟨_, hc⟩ ↦ hc.1.trans hc.2, fun h ↦ ⟨0, le_rfl, h⟩⟩

/-- Feasible PV generation schedules `g_{a,t} = perUnitGen_{a,t} * cap`. -/
def pvOpSet {A T : ℕ} (P : PvParams A T) (cap : ℝ) : Set (Fin A → Fin T → ℝ) :=
  {g | ∀ a t, g a t = P.perUnitGen a t * cap}

lemma pvOpSet_def {A T : ℕ} (P : PvParams A T) (cap : ℝ) :
    pvOpSet P cap = {g | ∀ a t, g a t = P.perUnitGen a t * cap} := rfl

@[simp, grind =] lemma mem_pvOpSet_iff {A T : ℕ} (P : PvParams A T) (cap : ℝ)
    (g : Fin A → Fin T → ℝ) :
    g ∈ pvOpSet P cap ↔ ∀ a t, g a t = P.perUnitGen a t * cap := Iff.rfl

/-- Net load contribution of PV at `(a, t)`: `-g_{a,t}`. -/
def pvLoad {A T : ℕ} (g : Fin A → Fin T → ℝ) (a : Fin A) (t : Fin T) : ℝ := -g a t

lemma pvLoad_def {A T : ℕ} (g : Fin A → Fin T → ℝ) (a : Fin A) (t : Fin T) :
    pvLoad g a t = -g a t := rfl

@[simp, grind =] lemma pvLoad_apply {A T : ℕ} (g : Fin A → Fin T → ℝ) (a : Fin A) (t : Fin T) :
    pvLoad g a t = -g a t := rfl

/-- PV investment cost `unitCost * cap`. -/
def pvInvCost {A T : ℕ} (P : PvParams A T) (cap : ℝ) : ℝ := P.unitCost * cap

lemma pvInvCost_def {A T : ℕ} (P : PvParams A T) (cap : ℝ) :
    pvInvCost P cap = P.unitCost * cap := rfl

@[simp, grind =] lemma pvInvCost_apply {A T : ℕ} (P : PvParams A T) (cap : ℝ) :
    pvInvCost P cap = P.unitCost * cap := rfl

/-- Generic NWA technology instance for Solar PV. -/
def pvNwaTech {A T : ℕ} (P : PvParams A T) : NwaTech A T ℝ (Fin A → Fin T → ℝ) :=
  ⟨pvInvSet P, pvOpSet P, pvLoad, pvInvCost P⟩

lemma pvNwaTech_def {A T : ℕ} (P : PvParams A T) :
    pvNwaTech P = ⟨pvInvSet P, pvOpSet P, pvLoad, pvInvCost P⟩ := rfl

@[simp, grind =] lemma pvNwaTech_invSet {A T : ℕ} (P : PvParams A T) :
    (pvNwaTech P).invSet = pvInvSet P := rfl
@[simp, grind =] lemma pvNwaTech_opSet {A T : ℕ} (P : PvParams A T) :
    (pvNwaTech P).opSet = pvOpSet P := rfl
@[simp, grind =] lemma pvNwaTech_load {A T : ℕ} (P : PvParams A T) :
    (pvNwaTech P).load = pvLoad := rfl
@[simp, grind =] lemma pvNwaTech_invCost {A T : ℕ} (P : PvParams A T) :
    (pvNwaTech P).invCost = pvInvCost P := rfl

private noncomputable def pvJointLinear {A T : ℕ} (P : PvParams A T)
    (a : Fin A) (t : Fin T) : (ℝ × (Fin A → Fin T → ℝ)) →ₗ[ℝ] ℝ where
  toFun p := p.2 a t - P.perUnitGen a t * p.1
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  map_smul' _ _ := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The Solar PV NWA technology satisfies `IsConvexNwaTech`. -/
theorem isConvexNwaTech_pvNwaTech {A T : ℕ} (P : PvParams A T) :
    IsConvexNwaTech (pvNwaTech P) := by
  have hinv : Convex ℝ (pvInvSet P) := convex_setOf_linear_bounds LinearMap.id 0 P.capMax
  refine ⟨hinv, ?_, ?_, ?_⟩
  · have hEq : (pvNwaTech P).jointSet =
        ((pvInvSet P) ×ˢ (Set.univ : Set (Fin A → Fin T → ℝ))) ∩
          ⋂ (a : Fin A) (t : Fin T), {p | pvJointLinear P a t p = 0} := by
      ext ⟨cap, g⟩; simp [pvJointLinear, sub_eq_zero]
    rw [hEq]
    exact (hinv.prod convex_univ).inter
      (convex_iInter fun a ↦ convex_iInter fun t ↦ convex_setOf_linear_eq (pvJointLinear P a t) 0)
  · refine ⟨hinv, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [pvNwaTech_invCost, pvInvCost_apply, smul_eq_mul]; nlinarith
  · intro a t
    refine ⟨fun _ _ ↦ by simp only [pvNwaTech_load, pvLoad_apply, Pi.add_apply]; ring,
      fun _ _ ↦ by simp only [pvNwaTech_load, pvLoad_apply, Pi.smul_apply, smul_eq_mul]; ring⟩

end SolarPv

section DemandResponse

/-- Parameters defining the Demand Response (DR) NWA technology. -/
@[ext]
structure DrParams where
  /-- Maximum DR-enabled capacity. -/
  capMax : ℝ
  /-- Rebound multiplier `α^DR` applied in the following interval. -/
  rebound : ℝ
  /-- Per-unit DR capacity investment cost. -/
  unitCost : ℝ

/-- Feasible DR-enabled load capacity set `[0, capMax]`. -/
def drInvSet (P : DrParams) : Set ℝ := {cap | 0 ≤ cap ∧ cap ≤ P.capMax}

lemma drInvSet_def (P : DrParams) : drInvSet P = {cap | 0 ≤ cap ∧ cap ≤ P.capMax} := rfl

@[simp, grind =] lemma mem_drInvSet_iff (P : DrParams) (cap : ℝ) :
    cap ∈ drInvSet P ↔ 0 ≤ cap ∧ cap ≤ P.capMax := Iff.rfl

theorem drInvSet_nonempty_iff (P : DrParams) :
    (drInvSet P).Nonempty ↔ 0 ≤ P.capMax :=
  ⟨fun ⟨_, hc⟩ ↦ hc.1.trans hc.2, fun h ↦ ⟨0, le_rfl, h⟩⟩

/-- Feasible DR load reduction schedules `r_{a,t} ∈ [0, cap]` for all `(a, t)`. -/
def drOpSet (A T : ℕ) (cap : ℝ) : Set (Fin A → Fin T → ℝ) :=
  {r | ∀ a t, 0 ≤ r a t ∧ r a t ≤ cap}

lemma drOpSet_def (A T : ℕ) (cap : ℝ) :
    drOpSet A T cap = {r | ∀ a t, 0 ≤ r a t ∧ r a t ≤ cap} := rfl

@[simp, grind =] lemma mem_drOpSet_iff (A T : ℕ) (cap : ℝ) (r : Fin A → Fin T → ℝ) :
    r ∈ drOpSet A T cap ↔ ∀ a t, 0 ≤ r a t ∧ r a t ≤ cap := Iff.rfl

/-- Net load contribution of DR at `(a, t)`: `rebound * r_{a, t-1} - r_{a, t}`, with `r_{a,-1} = 0`
at `t = 0`. -/
def drLoad {A T : ℕ} (P : DrParams) (r : Fin A → Fin T → ℝ) (a : Fin A) (t : Fin T) : ℝ :=
  if t.1 = 0 then -r a t else P.rebound * r a ⟨t.1 - 1, by omega⟩ - r a t

lemma drLoad_def {A T : ℕ} (P : DrParams) (r : Fin A → Fin T → ℝ) (a : Fin A) (t : Fin T) :
    drLoad P r a t =
      if t.1 = 0 then -r a t else P.rebound * r a ⟨t.1 - 1, by omega⟩ - r a t := rfl

@[simp, grind =] lemma drLoad_apply {A T : ℕ} (P : DrParams) (r : Fin A → Fin T → ℝ)
    (a : Fin A) (t : Fin T) :
    drLoad P r a t =
      if t.1 = 0 then -r a t else P.rebound * r a ⟨t.1 - 1, by omega⟩ - r a t := rfl

/-- DR investment cost `unitCost * cap`. -/
def drInvCost (P : DrParams) (cap : ℝ) : ℝ := P.unitCost * cap

lemma drInvCost_def (P : DrParams) (cap : ℝ) : drInvCost P cap = P.unitCost * cap := rfl
@[simp, grind =] lemma drInvCost_apply (P : DrParams) (cap : ℝ) :
    drInvCost P cap = P.unitCost * cap := rfl

/-- Generic NWA technology instance for Demand Response. -/
def drNwaTech (A T : ℕ) (P : DrParams) : NwaTech A T ℝ (Fin A → Fin T → ℝ) :=
  ⟨drInvSet P, drOpSet A T, drLoad P, drInvCost P⟩

lemma drNwaTech_def (A T : ℕ) (P : DrParams) :
    drNwaTech A T P = ⟨drInvSet P, drOpSet A T, drLoad P, drInvCost P⟩ := rfl

@[simp, grind =] lemma drNwaTech_invSet (A T : ℕ) (P : DrParams) :
    (drNwaTech A T P).invSet = drInvSet P := rfl
@[simp, grind =] lemma drNwaTech_opSet (A T : ℕ) (P : DrParams) :
    (drNwaTech A T P).opSet = drOpSet A T := rfl
@[simp, grind =] lemma drNwaTech_load (A T : ℕ) (P : DrParams) :
    (drNwaTech A T P).load = drLoad P := rfl
@[simp, grind =] lemma drNwaTech_invCost (A T : ℕ) (P : DrParams) :
    (drNwaTech A T P).invCost = drInvCost P := rfl

private def drJointVal {A T : ℕ} (a : Fin A) (t : Fin T) :
    (ℝ × (Fin A → Fin T → ℝ)) →ₗ[ℝ] ℝ where
  toFun p := p.2 a t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The Demand Response NWA technology satisfies `IsConvexNwaTech`. -/
theorem isConvexNwaTech_drNwaTech (A T : ℕ) (P : DrParams) :
    IsConvexNwaTech (drNwaTech A T P) := by
  have hinv : Convex ℝ (drInvSet P) := convex_setOf_linear_bounds LinearMap.id 0 P.capMax
  refine ⟨hinv, ?_, ?_, ?_⟩
  · have hEq : (drNwaTech A T P).jointSet =
        ((drInvSet P) ×ˢ (Set.univ : Set (Fin A → Fin T → ℝ))) ∩
          ⋂ (a : Fin A) (t : Fin T),
            {p | 0 ≤ drJointVal a t p ∧ drJointVal a t p ≤ LinearMap.fst ℝ ℝ _ p} := by
      ext ⟨cap, r⟩
      simp only [NwaTech.mem_jointSet_iff, drNwaTech_invSet, mem_drInvSet_iff, drNwaTech_opSet,
        mem_drOpSet_iff, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
        Set.mem_iInter, Set.mem_ofPred_eq, drJointVal, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.fst_apply]
    rw [hEq]
    exact (hinv.prod convex_univ).inter
      (convex_iInter fun a ↦ convex_iInter fun t ↦
        convex_setOf_linear_pair_box (drJointVal a t) (LinearMap.fst ℝ ℝ _))
  · refine ⟨hinv, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [drNwaTech_invCost, drInvCost_apply, smul_eq_mul]; nlinarith
  · intro a t
    refine ⟨fun _ _ ↦ by simp only [drNwaTech_load, drLoad_apply, Pi.add_apply]; split_ifs <;> ring,
      fun _ _ ↦ by
        simp only [drNwaTech_load, drLoad_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring⟩

end DemandResponse

section EnergyStorage

/-- Parameters defining the Lithium-ion Energy Storage (ES) NWA technology over `A` years and `T`
operating intervals per year. -/
@[ext]
structure EsParams (A T : ℕ) where
  /-- Maximum initial ES energy capacity. -/
  capMax0 : ℝ
  /-- Operating interval duration `Δt`. -/
  dt : ℝ
  /-- Charging efficiency `η_c`. -/
  etaC : ℝ
  /-- Discharging efficiency `η_d`. -/
  etaD : ℝ
  /-- Capacity degradation coefficient `β^ESD` per unit charge/discharge throughput. -/
  betaEsd : ℝ
  /-- Energy-to-power ratio `α^EPR`. -/
  alphaEpr : ℝ
  /-- Per-unit ES capacity investment cost. -/
  unitCost : ℝ

/-- Operating decision variable for Energy Storage: hourly charge `charge`, discharge `discharge`,
state-of-charge `soc`, and degraded yearly energy capacity `capYear`. -/
@[ext]
structure EsOp (A T : ℕ) where
  /-- Charging power `c_{a,t}`. -/
  charge : Fin A → Fin T → ℝ
  /-- Discharging power `d_{a,t}`. -/
  discharge : Fin A → Fin T → ℝ
  /-- State of charge `s_{a,t}`. -/
  soc : Fin A → Fin T → ℝ
  /-- Degraded available energy capacity `s^{max}_a` in year `a`. -/
  capYear : Fin A → ℝ

instance (A T : ℕ) : Zero (EsOp A T) := ⟨⟨0, 0, 0, 0⟩⟩

instance (A T : ℕ) : Add (EsOp A T) :=
  ⟨fun x y ↦ ⟨x.charge + y.charge, x.discharge + y.discharge, x.soc + y.soc, x.capYear + y.capYear⟩⟩

instance (A T : ℕ) : Neg (EsOp A T) := ⟨fun x ↦ ⟨-x.charge, -x.discharge, -x.soc, -x.capYear⟩⟩

instance (A T : ℕ) : Sub (EsOp A T) :=
  ⟨fun x y ↦ ⟨x.charge - y.charge, x.discharge - y.discharge, x.soc - y.soc, x.capYear - y.capYear⟩⟩

@[simp, grind =] lemma esOp_charge_zero (A T : ℕ) : (0 : EsOp A T).charge = 0 := rfl
@[simp, grind =] lemma esOp_discharge_zero (A T : ℕ) : (0 : EsOp A T).discharge = 0 := rfl
@[simp, grind =] lemma esOp_soc_zero (A T : ℕ) : (0 : EsOp A T).soc = 0 := rfl
@[simp, grind =] lemma esOp_capYear_zero (A T : ℕ) : (0 : EsOp A T).capYear = 0 := rfl
@[simp, grind =] lemma esOp_charge_add {A T : ℕ} (x y : EsOp A T) :
    (x + y).charge = x.charge + y.charge := rfl
@[simp, grind =] lemma esOp_discharge_add {A T : ℕ} (x y : EsOp A T) :
    (x + y).discharge = x.discharge + y.discharge := rfl
@[simp, grind =] lemma esOp_soc_add {A T : ℕ} (x y : EsOp A T) : (x + y).soc = x.soc + y.soc := rfl
@[simp, grind =] lemma esOp_capYear_add {A T : ℕ} (x y : EsOp A T) :
    (x + y).capYear = x.capYear + y.capYear := rfl
@[simp, grind =] lemma esOp_charge_neg {A T : ℕ} (x : EsOp A T) : (-x).charge = -x.charge := rfl
@[simp, grind =] lemma esOp_discharge_neg {A T : ℕ} (x : EsOp A T) :
    (-x).discharge = -x.discharge := rfl
@[simp, grind =] lemma esOp_soc_neg {A T : ℕ} (x : EsOp A T) : (-x).soc = -x.soc := rfl
@[simp, grind =] lemma esOp_capYear_neg {A T : ℕ} (x : EsOp A T) : (-x).capYear = -x.capYear := rfl
@[simp, grind =] lemma esOp_charge_sub {A T : ℕ} (x y : EsOp A T) :
    (x - y).charge = x.charge - y.charge := rfl
@[simp, grind =] lemma esOp_discharge_sub {A T : ℕ} (x y : EsOp A T) :
    (x - y).discharge = x.discharge - y.discharge := rfl
@[simp, grind =] lemma esOp_soc_sub {A T : ℕ} (x y : EsOp A T) : (x - y).soc = x.soc - y.soc := rfl
@[simp, grind =] lemma esOp_capYear_sub {A T : ℕ} (x y : EsOp A T) :
    (x - y).capYear = x.capYear - y.capYear := rfl

instance (A T : ℕ) : SMul ℝ (EsOp A T) :=
  ⟨fun c x ↦ ⟨c • x.charge, c • x.discharge, c • x.soc, c • x.capYear⟩⟩

@[simp, grind =] lemma esOp_charge_smul {A T : ℕ} (c : ℝ) (x : EsOp A T) :
    (c • x).charge = c • x.charge := rfl
@[simp, grind =] lemma esOp_discharge_smul {A T : ℕ} (c : ℝ) (x : EsOp A T) :
    (c • x).discharge = c • x.discharge := rfl
@[simp, grind =] lemma esOp_soc_smul {A T : ℕ} (c : ℝ) (x : EsOp A T) :
    (c • x).soc = c • x.soc := rfl
@[simp, grind =] lemma esOp_capYear_smul {A T : ℕ} (c : ℝ) (x : EsOp A T) :
    (c • x).capYear = c • x.capYear := rfl

instance (A T : ℕ) : AddCommGroup (EsOp A T) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

instance (A T : ℕ) : Module ℝ (EsOp A T) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

/-- Feasible ES initial energy capacity set `[0, capMax0]`. -/
def esInvSet {A T : ℕ} (P : EsParams A T) : Set ℝ :=
  {s0Max | 0 ≤ s0Max ∧ s0Max ≤ P.capMax0}

lemma esInvSet_def {A T : ℕ} (P : EsParams A T) :
    esInvSet P = {s0Max | 0 ≤ s0Max ∧ s0Max ≤ P.capMax0} := rfl

@[simp, grind =] lemma mem_esInvSet_iff {A T : ℕ} (P : EsParams A T) (s0Max : ℝ) :
    s0Max ∈ esInvSet P ↔ 0 ≤ s0Max ∧ s0Max ≤ P.capMax0 := Iff.rfl

theorem esInvSet_nonempty_iff {A T : ℕ} (P : EsParams A T) :
    (esInvSet P).Nonempty ↔ 0 ≤ P.capMax0 :=
  ⟨fun ⟨_, hs⟩ ↦ hs.1.trans hs.2, fun h ↦ ⟨0, le_rfl, h⟩⟩

/-- Feasible ES operating schedules using `x.capYear a / P.alphaEpr` for power bounds, guarded by
`0 < P.etaD ∧ 0 < P.alphaEpr`. -/
def esOpSet {A T : ℕ} (P : EsParams A T) (s0Max : ℝ) : Set (EsOp A T) :=
  {x | (0 < P.etaD ∧ 0 < P.alphaEpr) ∧
    (∀ a (t : Fin T) (ht : t.1 + 1 < T), x.soc a ⟨t.1 + 1, ht⟩ =
      x.soc a t + P.dt * (P.etaC * x.charge a t - x.discharge a t / P.etaD)) ∧
    (∀ a : Fin A, x.capYear a = s0Max - P.betaEsd *
      ∑ k ∈ Finset.univ.filter (fun k : Fin A ↦ k.1 < a.1),
        ∑ t : Fin T, (x.charge k t + x.discharge k t)) ∧
    (∀ a t, (0 ≤ x.soc a t ∧ x.soc a t ≤ x.capYear a) ∧
      (0 ≤ x.charge a t ∧ x.charge a t ≤ x.capYear a / P.alphaEpr) ∧
      (0 ≤ x.discharge a t ∧ x.discharge a t ≤ x.capYear a / P.alphaEpr))}

lemma esOpSet_def {A T : ℕ} (P : EsParams A T) (s0Max : ℝ) :
    esOpSet P s0Max =
      {x | (0 < P.etaD ∧ 0 < P.alphaEpr) ∧
        (∀ a (t : Fin T) (ht : t.1 + 1 < T), x.soc a ⟨t.1 + 1, ht⟩ =
          x.soc a t + P.dt * (P.etaC * x.charge a t - x.discharge a t / P.etaD)) ∧
        (∀ a : Fin A, x.capYear a = s0Max - P.betaEsd *
          ∑ k ∈ Finset.univ.filter (fun k : Fin A ↦ k.1 < a.1),
            ∑ t : Fin T, (x.charge k t + x.discharge k t)) ∧
        (∀ a t, (0 ≤ x.soc a t ∧ x.soc a t ≤ x.capYear a) ∧
          (0 ≤ x.charge a t ∧ x.charge a t ≤ x.capYear a / P.alphaEpr) ∧
          (0 ≤ x.discharge a t ∧ x.discharge a t ≤ x.capYear a / P.alphaEpr))} := rfl

@[simp, grind =] lemma mem_esOpSet_iff {A T : ℕ} (P : EsParams A T) (s0Max : ℝ) (x : EsOp A T) :
    x ∈ esOpSet P s0Max ↔ (0 < P.etaD ∧ 0 < P.alphaEpr) ∧
      (∀ a (t : Fin T) (ht : t.1 + 1 < T), x.soc a ⟨t.1 + 1, ht⟩ =
        x.soc a t + P.dt * (P.etaC * x.charge a t - x.discharge a t / P.etaD)) ∧
      (∀ a : Fin A, x.capYear a = s0Max - P.betaEsd *
        ∑ k ∈ Finset.univ.filter (fun k : Fin A ↦ k.1 < a.1),
          ∑ t : Fin T, (x.charge k t + x.discharge k t)) ∧
      (∀ a t, (0 ≤ x.soc a t ∧ x.soc a t ≤ x.capYear a) ∧
        (0 ≤ x.charge a t ∧ x.charge a t ≤ x.capYear a / P.alphaEpr) ∧
        (0 ≤ x.discharge a t ∧ x.discharge a t ≤ x.capYear a / P.alphaEpr)) := Iff.rfl

theorem mem_esOpSet_iff_of_pos {A T : ℕ} {P : EsParams A T} (hD : 0 < P.etaD)
    (hEPR : 0 < P.alphaEpr) (s0Max : ℝ) (x : EsOp A T) :
    x ∈ esOpSet P s0Max ↔
      (∀ a (t : Fin T) (ht : t.1 + 1 < T), x.soc a ⟨t.1 + 1, ht⟩ =
        x.soc a t + P.dt * (P.etaC * x.charge a t - x.discharge a t / P.etaD)) ∧
      (∀ a : Fin A, x.capYear a = s0Max - P.betaEsd *
        ∑ k ∈ Finset.univ.filter (fun k : Fin A ↦ k.1 < a.1),
          ∑ t : Fin T, (x.charge k t + x.discharge k t)) ∧
      (∀ a t, (0 ≤ x.soc a t ∧ x.soc a t ≤ x.capYear a) ∧
        (0 ≤ x.charge a t ∧ x.charge a t ≤ x.capYear a / P.alphaEpr) ∧
        (0 ≤ x.discharge a t ∧ x.discharge a t ≤ x.capYear a / P.alphaEpr)) := by
  simp [hD, hEPR]

/-- Variant of `esOpSet` using initial capacity `s0Max / P.alphaEpr` as the power bound. -/
def esOpSetInitialCap {A T : ℕ} (P : EsParams A T) (s0Max : ℝ) : Set (EsOp A T) :=
  {x | (0 < P.etaD ∧ 0 < P.alphaEpr) ∧
    (∀ a (t : Fin T) (ht : t.1 + 1 < T), x.soc a ⟨t.1 + 1, ht⟩ =
      x.soc a t + P.dt * (P.etaC * x.charge a t - x.discharge a t / P.etaD)) ∧
    (∀ a : Fin A, x.capYear a = s0Max - P.betaEsd *
      ∑ k ∈ Finset.univ.filter (fun k : Fin A ↦ k.1 < a.1),
        ∑ t : Fin T, (x.charge k t + x.discharge k t)) ∧
    (∀ a t, (0 ≤ x.soc a t ∧ x.soc a t ≤ x.capYear a) ∧
      (0 ≤ x.charge a t ∧ x.charge a t ≤ s0Max / P.alphaEpr) ∧
      (0 ≤ x.discharge a t ∧ x.discharge a t ≤ s0Max / P.alphaEpr))}

/-- Variant of `esOpSet` additionally pinning the initial state of charge `soc a 0 = initSoc a`. -/
def esOpSetWithInit {A T : ℕ} (P : EsParams A T) (initSoc : Fin A → ℝ) (s0Max : ℝ) :
    Set (EsOp A T) :=
  {x | x ∈ esOpSet P s0Max ∧ ∀ a (h0 : 0 < T), x.soc a ⟨0, h0⟩ = initSoc a}

/-- Net load contribution of ES at `(a, t)`: `charge a t - discharge a t`. -/
def esLoad {A T : ℕ} (x : EsOp A T) (a : Fin A) (t : Fin T) : ℝ :=
  x.charge a t - x.discharge a t

lemma esLoad_def {A T : ℕ} (x : EsOp A T) (a : Fin A) (t : Fin T) :
    esLoad x a t = x.charge a t - x.discharge a t := rfl

@[simp, grind =] lemma esLoad_apply {A T : ℕ} (x : EsOp A T) (a : Fin A) (t : Fin T) :
    esLoad x a t = x.charge a t - x.discharge a t := rfl

/-- ES investment cost `unitCost * s0Max`. -/
def esInvCost {A T : ℕ} (P : EsParams A T) (s0Max : ℝ) : ℝ := P.unitCost * s0Max

lemma esInvCost_def {A T : ℕ} (P : EsParams A T) (s0Max : ℝ) :
    esInvCost P s0Max = P.unitCost * s0Max := rfl

@[simp, grind =] lemma esInvCost_apply {A T : ℕ} (P : EsParams A T) (s0Max : ℝ) :
    esInvCost P s0Max = P.unitCost * s0Max := rfl

/-- Generic NWA technology instance for Lithium-ion Energy Storage. -/
def esNwaTech {A T : ℕ} (P : EsParams A T) : NwaTech A T ℝ (EsOp A T) :=
  ⟨esInvSet P, esOpSet P, esLoad, esInvCost P⟩

lemma esNwaTech_def {A T : ℕ} (P : EsParams A T) :
    esNwaTech P = ⟨esInvSet P, esOpSet P, esLoad, esInvCost P⟩ := rfl

@[simp, grind =] lemma esNwaTech_invSet {A T : ℕ} (P : EsParams A T) :
    (esNwaTech P).invSet = esInvSet P := rfl
@[simp, grind =] lemma esNwaTech_opSet {A T : ℕ} (P : EsParams A T) :
    (esNwaTech P).opSet = esOpSet P := rfl
@[simp, grind =] lemma esNwaTech_load {A T : ℕ} (P : EsParams A T) :
    (esNwaTech P).load = esLoad := rfl
@[simp, grind =] lemma esNwaTech_invCost {A T : ℕ} (P : EsParams A T) :
    (esNwaTech P).invCost = esInvCost P := rfl

/-- Variant ES technology instance using `s0Max / alphaEpr` for charge/discharge bounds. -/
def esNwaTechInitialCap {A T : ℕ} (P : EsParams A T) : NwaTech A T ℝ (EsOp A T) :=
  ⟨esInvSet P, esOpSetInitialCap P, esLoad, esInvCost P⟩

/-- Variant ES technology instance pinning initial state of charge `initSoc`. -/
def esNwaTechWithInit {A T : ℕ} (P : EsParams A T) (initSoc : Fin A → ℝ) :
    NwaTech A T ℝ (EsOp A T) :=
  ⟨esInvSet P, esOpSetWithInit P initSoc, esLoad, esInvCost P⟩

private noncomputable def esSocDynLinear {A T : ℕ} (P : EsParams A T) (a : Fin A)
    (t : Fin T) (ht : t.1 + 1 < T) : (ℝ × EsOp A T) →ₗ[ℝ] ℝ where
  toFun p := p.2.soc a ⟨t.1 + 1, ht⟩ -
    (p.2.soc a t + P.dt * (P.etaC * p.2.charge a t - p.2.discharge a t / P.etaD))
  map_add' p q := by
    simp only [Prod.snd_add, esOp_soc_add, esOp_charge_add, esOp_discharge_add, Pi.add_apply]; ring
  map_smul' c p := by
    simp only [Prod.smul_snd, esOp_soc_smul, esOp_charge_smul, esOp_discharge_smul, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]; ring

private noncomputable def esCapDegLinear {A T : ℕ} (P : EsParams A T) (a : Fin A) :
    (ℝ × EsOp A T) →ₗ[ℝ] ℝ where
  toFun p := p.2.capYear a - (p.1 - P.betaEsd *
    ∑ k ∈ Finset.univ.filter (fun k : Fin A ↦ k.1 < a.1),
      ∑ t : Fin T, (p.2.charge k t + p.2.discharge k t))
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, esOp_capYear_add, esOp_charge_add, esOp_discharge_add,
      Pi.add_apply, Finset.sum_add_distrib]; ring
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, esOp_capYear_smul, esOp_charge_smul,
      esOp_discharge_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsum : ∑ k ∈ Finset.univ.filter (fun k : Fin A ↦ k.1 < a.1),
        ∑ t : Fin T, (c * p.2.charge k t + c * p.2.discharge k t) =
        c * ∑ k ∈ Finset.univ.filter (fun k : Fin A ↦ k.1 < a.1),
          ∑ t : Fin T, (p.2.charge k t + p.2.discharge k t) := by
      simp only [← mul_add, ← Finset.mul_sum]
    rw [hsum]; ring

private def esSocProj {A T : ℕ} (a : Fin A) (t : Fin T) : (ℝ × EsOp A T) →ₗ[ℝ] ℝ where
  toFun p := p.2.soc a t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def esChargeProj {A T : ℕ} (a : Fin A) (t : Fin T) : (ℝ × EsOp A T) →ₗ[ℝ] ℝ where
  toFun p := p.2.charge a t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def esDischargeProj {A T : ℕ} (a : Fin A) (t : Fin T) : (ℝ × EsOp A T) →ₗ[ℝ] ℝ where
  toFun p := p.2.discharge a t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def esCapYearProj {A T : ℕ} (a : Fin A) : (ℝ × EsOp A T) →ₗ[ℝ] ℝ where
  toFun p := p.2.capYear a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def esJointWithPowBound {A T : ℕ} (P : EsParams A T)
    (Lpow : Fin A → (ℝ × EsOp A T) →ₗ[ℝ] ℝ) : Set (ℝ × EsOp A T) :=
  ((esInvSet P) ×ˢ (Set.univ : Set (EsOp A T))) ∩
    (⋂ (a : Fin A) (t : Fin T) (ht : t.1 + 1 < T), {p | esSocDynLinear P a t ht p = 0}) ∩
    (⋂ (a : Fin A), {p | esCapDegLinear P a p = 0}) ∩
    (⋂ (a : Fin A) (t : Fin T), {p | 0 ≤ esSocProj a t p ∧ esSocProj a t p ≤ esCapYearProj a p}) ∩
    (⋂ (a : Fin A) (t : Fin T), {p | 0 ≤ esChargeProj a t p ∧ esChargeProj a t p ≤ Lpow a p}) ∩
    (⋂ (a : Fin A) (t : Fin T),
      {p | 0 ≤ esDischargeProj a t p ∧ esDischargeProj a t p ≤ Lpow a p})

private lemma convex_esJointWithPowBound {A T : ℕ} (P : EsParams A T)
    (Lpow : Fin A → (ℝ × EsOp A T) →ₗ[ℝ] ℝ) :
    Convex ℝ (esJointWithPowBound P Lpow) := by
  have hinv : Convex ℝ (esInvSet P) := convex_setOf_linear_bounds LinearMap.id 0 P.capMax0
  refine (((((hinv.prod convex_univ).inter ?_).inter ?_).inter ?_).inter ?_).inter ?_
  · exact convex_iInter fun a ↦ convex_iInter fun t ↦ convex_iInter fun ht ↦
      convex_setOf_linear_eq (esSocDynLinear P a t ht) 0
  · exact convex_iInter fun a ↦ convex_setOf_linear_eq (esCapDegLinear P a) 0
  · exact convex_iInter fun a ↦ convex_iInter fun t ↦
      convex_setOf_linear_pair_box (esSocProj a t) (esCapYearProj a)
  · exact convex_iInter fun a ↦ convex_iInter fun t ↦
      convex_setOf_linear_pair_box (esChargeProj a t) (Lpow a)
  · exact convex_iInter fun a ↦ convex_iInter fun t ↦
      convex_setOf_linear_pair_box (esDischargeProj a t) (Lpow a)

private lemma esInvCost_convexOn {A T : ℕ} (P : EsParams A T) :
    ConvexOn ℝ (esInvSet P) (esInvCost P) := by
  refine ⟨convex_setOf_linear_bounds LinearMap.id 0 P.capMax0, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [esInvCost_apply, smul_eq_mul]; nlinarith

private lemma esLoad_isLinearMap {A T : ℕ} (a : Fin A) (t : Fin T) :
    IsLinearMap ℝ (fun x : EsOp A T ↦ esLoad x a t) := by
  refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩
  · simp only [esLoad_apply, esOp_charge_add, esOp_discharge_add, Pi.add_apply]; ring
  · simp only [esLoad_apply, esOp_charge_smul, esOp_discharge_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- The Lithium-ion Energy Storage NWA technology satisfies `IsConvexNwaTech`. -/
theorem isConvexNwaTech_esNwaTech {A T : ℕ} (P : EsParams A T) :
    IsConvexNwaTech (esNwaTech P) := by
  refine ⟨convex_setOf_linear_bounds LinearMap.id 0 P.capMax0, ?_, esInvCost_convexOn P,
    esLoad_isLinearMap⟩
  by_cases hpos : 0 < P.etaD ∧ 0 < P.alphaEpr
  · let Lpow : Fin A → (ℝ × EsOp A T) →ₗ[ℝ] ℝ := fun a ↦ (P.alphaEpr)⁻¹ • esCapYearProj a
    have hEq : (esNwaTech P).jointSet = esJointWithPowBound P Lpow := by
      ext ⟨s0, x⟩
      simp only [NwaTech.mem_jointSet_iff, esNwaTech_invSet, mem_esInvSet_iff, esNwaTech_opSet,
        mem_esOpSet_iff_of_pos hpos.1 hpos.2, esJointWithPowBound, Set.mem_inter_iff,
        Set.mem_prod, Set.mem_univ, and_true, Set.mem_iInter, Set.mem_ofPred_eq, esSocDynLinear,
        esCapDegLinear, esSocProj, esChargeProj, esDischargeProj, esCapYearProj, Lpow,
        LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, sub_eq_zero,
        inv_mul_eq_div]
      aesop
    rw [hEq]
    exact convex_esJointWithPowBound P Lpow
  · have hEmpty : (esNwaTech P).jointSet = ∅ := by ext ⟨s0, x⟩; simp [hpos]
    rw [hEmpty]; exact convex_empty

/-- The initial-capacity-bound ES variant `esNwaTechInitialCap` satisfies `IsConvexNwaTech`. -/
theorem isConvexNwaTech_esNwaTechInitialCap {A T : ℕ} (P : EsParams A T) :
    IsConvexNwaTech (esNwaTechInitialCap P) := by
  refine ⟨convex_setOf_linear_bounds LinearMap.id 0 P.capMax0, ?_, esInvCost_convexOn P,
    esLoad_isLinearMap⟩
  by_cases hpos : 0 < P.etaD ∧ 0 < P.alphaEpr
  · let Lpow : Fin A → (ℝ × EsOp A T) →ₗ[ℝ] ℝ :=
      fun _ ↦ (P.alphaEpr)⁻¹ • LinearMap.fst ℝ ℝ (EsOp A T)
    have hEq : (esNwaTechInitialCap P).jointSet = esJointWithPowBound P Lpow := by
      ext ⟨s0, x⟩
      simp only [NwaTech.mem_jointSet_iff, esNwaTechInitialCap, esOpSetInitialCap, hpos, true_and,
        esJointWithPowBound, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
        Set.mem_iInter, Set.mem_ofPred_eq, esSocDynLinear, esCapDegLinear, esSocProj, esChargeProj,
        esDischargeProj, esCapYearProj, Lpow, LinearMap.smul_apply, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.fst_apply, smul_eq_mul, sub_eq_zero, inv_mul_eq_div]
      aesop
    rw [hEq]
    exact convex_esJointWithPowBound P Lpow
  · have hEmpty : (esNwaTechInitialCap P).jointSet = ∅ := by
      ext ⟨s0, x⟩; simp [esNwaTechInitialCap, esOpSetInitialCap, hpos]
    rw [hEmpty]; exact convex_empty

/-- The pinned-initial-SoC ES variant `esNwaTechWithInit` satisfies `IsConvexNwaTech`. -/
theorem isConvexNwaTech_esNwaTechWithInit {A T : ℕ} (P : EsParams A T) (initSoc : Fin A → ℝ) :
    IsConvexNwaTech (esNwaTechWithInit P initSoc) := by
  have hBase := isConvexNwaTech_esNwaTech P
  refine ⟨hBase.1, ?_, hBase.2.2.1, hBase.2.2.2⟩
  have hEq : (esNwaTechWithInit P initSoc).jointSet =
      (esNwaTech P).jointSet ∩
        ⋂ (a : Fin A) (h0 : 0 < T), {p | esSocProj a ⟨0, h0⟩ p = initSoc a} := by
    ext ⟨s0, x⟩
    simp only [NwaTech.mem_jointSet_iff, esNwaTechWithInit, esOpSetWithInit, mem_esInvSet_iff,
      esNwaTech_invSet, esNwaTech_opSet, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
      esSocProj, LinearMap.coe_mk, AddHom.coe_mk]
    tauto
  rw [hEq]
  exact hBase.2.1.inter
    (convex_iInter fun a ↦ convex_iInter fun h0 ↦ convex_setOf_linear_eq (esSocProj a ⟨0, h0⟩) _)

end EnergyStorage

end Papers.arxiv_1906_01867

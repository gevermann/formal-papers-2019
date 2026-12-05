module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Wei, Karthikeyan Natesan Ramamurthy,
   Flavio du Pin Calmon, "Optimized Score Transformation for Consistent Fair Classification",
   Journal of Machine Learning Research 22 (2021) 1-78 / arXiv:1906.00066 (v3),
   https://arxiv.org/abs/1906.00066. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1906_00066.PrimalDual

/-!
# Fairness Criteria and Reductions to General Linear Conditional-Mean Constraints

This module formalizes the fairness criteria of `arXiv:1906.00066v3` Section 2.2 — mean score
parity (`eqn:MSP`), generalized equalized odds (`eqn:MEO`), disparate impact, and conditional
statistical parity — together with their exact reductions to `LinearFairnessFeasible` and the
nonnegative multiplier splitting `splitPosNeg` used in Section `sec:proof:dualspecialize`.

## Main declarations

- `Papers.arxiv_1906_00066.MSPFairnessFeasible`, `Papers.arxiv_1906_00066.mspCoeffs`,
  `Papers.arxiv_1906_00066.mspEvents`,
  `Papers.arxiv_1906_00066.mspFairnessFeasible_iff_linearFairnessFeasible`: mean score parity
  (`eqn:MSP`).
- `Papers.arxiv_1906_00066.GEOFairnessFeasible`, `Papers.arxiv_1906_00066.geoCoeffs`,
  `Papers.arxiv_1906_00066.geoEvents`,
  `Papers.arxiv_1906_00066.geoFairnessFeasible_iff_linearFairnessFeasible`: generalized
  equalized odds (`eqn:MEO`).
- `Papers.arxiv_1906_00066.DisparateImpactFeasible`,
  `Papers.arxiv_1906_00066.disparateImpactFeasible_iff_linearFairnessFeasible`,
  `Papers.arxiv_1906_00066.CondStatParityFeasible`,
  `Papers.arxiv_1906_00066.condStatParityFeasible_iff_linearFairnessFeasible`: disparate impact
  and conditional statistical parity reductions.
- `Papers.arxiv_1906_00066.splitPosNeg`, `Papers.arxiv_1906_00066.splitPosNeg_nonneg`,
  `Papers.arxiv_1906_00066.splitPosNeg_sub`, `Papers.arxiv_1906_00066.splitPosNeg_add`:
  nonnegative splitting of dual variables.

## Source correspondence

Corresponds to `arXiv:1906.00066v3` (`20-1143.tex` Section 2.2 Eqs. `(eqn:MSP)`–`(eqn:MEO)` and
Appendix Section `sec:proof:dualspecialize`, `20-1143.tex:1532`).

## Formalization notes

None in this module; see `Papers/arxiv-1906.00066/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1906_00066

open MeasureTheory Set

section FairnessPredicates

variable {Ω 𝒳 𝒜 𝒮 : Type*}

/-- Mean score parity (MSP) constraint (`eqn:MSP`, `20-1143.tex:191`):
$-\varepsilon \le \mathbb{E}[r'(X) \mid A = a] - \mathbb{E}[r'(X)] \le \varepsilon$ for all
$a \in \mathcal{A}$. -/
def MSPFairnessFeasible [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → 𝒳) (A : Ω → 𝒜) (ε : ℝ)
    (r' : 𝒳 → ℝ) : Prop :=
  ∀ a : 𝒜,
    -ε ≤ condMean P {ω | A ω = a} (fun ω ↦ r' (X ω)) -
      condMean P Set.univ (fun ω ↦ r' (X ω)) ∧
    condMean P {ω | A ω = a} (fun ω ↦ r' (X ω)) -
      condMean P Set.univ (fun ω ↦ r' (X ω)) ≤ ε

/-- Definitional expansion of `MSPFairnessFeasible`. -/
lemma mspFairnessFeasible_iff [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → 𝒳) (A : Ω → 𝒜)
    (ε : ℝ) (r' : 𝒳 → ℝ) :
    MSPFairnessFeasible P X A ε r' ↔
      ∀ a : 𝒜,
        -ε ≤ condMean P {ω | A ω = a} (fun ω ↦ r' (X ω)) -
          condMean P Set.univ (fun ω ↦ r' (X ω)) ∧
        condMean P {ω | A ω = a} (fun ω ↦ r' (X ω)) -
          condMean P Set.univ (fun ω ↦ r' (X ω)) ≤ ε := by
  unfold MSPFairnessFeasible; rfl

/-- Absolute-value formulation of `MSPFairnessFeasible` on probability spaces. -/
theorem mspFairnessFeasible_iff_abs [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → 𝒳) (A : Ω → 𝒜) (ε : ℝ) (r' : 𝒳 → ℝ) :
    MSPFairnessFeasible P X A ε r' ↔
      ∀ a : 𝒜, |condMean P {ω | A ω = a} (fun ω ↦ r' (X ω)) - ∫ ω, r' (X ω) ∂P| ≤ ε := by
  simp only [mspFairnessFeasible_iff, condMean_univ, abs_le]

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

/-- Coefficients $b_{(a,\pm), j} = \mp (-1)^j$ indexing the two-sided MSP or GEO constraints
(`20-1143.tex:206-207`), using `true` for the upper `+` constraint and `false` for `-`. -/
def signPairCoeffs (s : Bool) (j : Fin 2) : ℝ :=
  if s then (if j = 0 then 1 else -1) else (if j = 0 then -1 else 1)

@[simp] theorem signPairCoeffs_true_zero : signPairCoeffs true 0 = 1 := by
  unfold signPairCoeffs; simp

@[simp] theorem signPairCoeffs_true_one : signPairCoeffs true 1 = -1 := by
  unfold signPairCoeffs; simp

@[simp] theorem signPairCoeffs_false_zero : signPairCoeffs false 0 = -1 := by
  unfold signPairCoeffs; simp

@[simp] theorem signPairCoeffs_false_one : signPairCoeffs false 1 = 1 := by
  unfold signPairCoeffs; simp

/-- Coefficients for reducing MSP to `LinearFairnessFeasible`. -/
def mspCoeffs (l : 𝒜 × Bool) (j : Fin 2) : ℝ := signPairCoeffs l.2 j

/-- Definitional expansion of `mspCoeffs`. -/
lemma mspCoeffs_def : mspCoeffs = fun (l : 𝒜 × Bool) (j : Fin 2) ↦ signPairCoeffs l.2 j := by
  unfold mspCoeffs; rfl

/-- Evaluation of `mspCoeffs`. -/
@[simp] theorem mspCoeffs_apply (l : 𝒜 × Bool) (j : Fin 2) :
    mspCoeffs l j = signPairCoeffs l.2 j := by
  unfold mspCoeffs; rfl

/-- Conditioning events for reducing MSP to `LinearFairnessFeasible`. -/
def mspEvents (A : Ω → 𝒜) (l : 𝒜 × Bool) (j : Fin 2) : Set Ω :=
  if j = 0 then {ω | A ω = l.1} else Set.univ

/-- Definitional expansion of `mspEvents`. -/
lemma mspEvents_def (A : Ω → 𝒜) :
    mspEvents A = fun (l : 𝒜 × Bool) (j : Fin 2) ↦ if j = 0 then {ω | A ω = l.1} else Set.univ := by
  unfold mspEvents; rfl

/-- Evaluation of `mspEvents`. -/
lemma mspEvents_apply (A : Ω → 𝒜) (l : 𝒜 × Bool) (j : Fin 2) :
    mspEvents A l j = if j = 0 then {ω | A ω = l.1} else Set.univ := by
  unfold mspEvents; rfl

@[simp] theorem mspEvents_zero (A : Ω → 𝒜) (l : 𝒜 × Bool) :
    mspEvents A l 0 = {ω | A ω = l.1} := by
  unfold mspEvents; simp

@[simp] theorem mspEvents_one (A : Ω → 𝒜) (l : 𝒜 × Bool) :
    mspEvents A l 1 = Set.univ := by
  unfold mspEvents; simp

/-- Equivalence between `MSPFairnessFeasible` and `LinearFairnessFeasible` (`20-1143.tex:206`). -/
theorem mspFairnessFeasible_iff_linearFairnessFeasible [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → 𝒳) (A : Ω → 𝒜) (ε : ℝ) (r' : 𝒳 → ℝ) :
    MSPFairnessFeasible P X A ε r' ↔
      LinearFairnessFeasible P X mspCoeffs (fun _ : 𝒜 × Bool ↦ ε) (mspEvents A) r' := by
  simp only [mspFairnessFeasible_iff, linearFairnessFeasible_iff, Prod.forall, Fin.sum_univ_two,
    mspCoeffs_apply, mspEvents_zero, mspEvents_one]
  constructor
  · intro h a s
    cases s <;> simp only [signPairCoeffs_true_zero, signPairCoeffs_true_one,
      signPairCoeffs_false_zero, signPairCoeffs_false_one] <;>
      linarith [(h a).1, (h a).2]
  · intro h a
    have hp := h a true
    have hm := h a false
    simp only [signPairCoeffs_true_zero, signPairCoeffs_true_one,
      signPairCoeffs_false_zero, signPairCoeffs_false_one] at hp hm
    exact ⟨by linarith, by linarith⟩

/-- Generalized equalized odds (GEO) constraint (`eqn:MEO`, `20-1143.tex:202`):
$-\varepsilon \le \mathbb{E}[r'(X) \mid A = a, Y = y] - \mathbb{E}[r'(X) \mid Y = y]$ and
$\mathbb{E}[r'(X) \mid A = a, Y = y] - \mathbb{E}[r'(X) \mid Y = y] \le \varepsilon$ for all
$a \in \mathcal{A}$ and $y \in \{0, 1\}$. -/
def GEOFairnessFeasible [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2)
    (A : Ω → 𝒜) (ε : ℝ) (r' : 𝒳 → ℝ) : Prop :=
  ∀ (a : 𝒜) (y : Fin 2),
    -ε ≤ condMean P {ω | A ω = a ∧ Y ω = y} (fun ω ↦ r' (X ω)) -
      condMean P {ω | Y ω = y} (fun ω ↦ r' (X ω)) ∧
    condMean P {ω | A ω = a ∧ Y ω = y} (fun ω ↦ r' (X ω)) -
      condMean P {ω | Y ω = y} (fun ω ↦ r' (X ω)) ≤ ε

/-- Definitional expansion of `GEOFairnessFeasible`. -/
lemma geoFairnessFeasible_iff [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2)
    (A : Ω → 𝒜) (ε : ℝ) (r' : 𝒳 → ℝ) :
    GEOFairnessFeasible P X Y A ε r' ↔
      ∀ (a : 𝒜) (y : Fin 2),
        -ε ≤ condMean P {ω | A ω = a ∧ Y ω = y} (fun ω ↦ r' (X ω)) -
          condMean P {ω | Y ω = y} (fun ω ↦ r' (X ω)) ∧
        condMean P {ω | A ω = a ∧ Y ω = y} (fun ω ↦ r' (X ω)) -
          condMean P {ω | Y ω = y} (fun ω ↦ r' (X ω)) ≤ ε := by
  unfold GEOFairnessFeasible; rfl

/-- Coefficients for reducing GEO to `LinearFairnessFeasible`. -/
def geoCoeffs (l : 𝒜 × Fin 2 × Bool) (j : Fin 2) : ℝ := signPairCoeffs l.2.2 j

/-- Definitional expansion of `geoCoeffs`. -/
lemma geoCoeffs_def :
    geoCoeffs = fun (l : 𝒜 × Fin 2 × Bool) (j : Fin 2) ↦ signPairCoeffs l.2.2 j := by
  unfold geoCoeffs; rfl

/-- Evaluation of `geoCoeffs`. -/
@[simp] theorem geoCoeffs_apply (l : 𝒜 × Fin 2 × Bool) (j : Fin 2) :
    geoCoeffs l j = signPairCoeffs l.2.2 j := by
  unfold geoCoeffs; rfl

/-- Conditioning events for reducing GEO to `LinearFairnessFeasible`. -/
def geoEvents (Y : Ω → Fin 2) (A : Ω → 𝒜) (l : 𝒜 × Fin 2 × Bool) (j : Fin 2) : Set Ω :=
  if j = 0 then {ω | A ω = l.1 ∧ Y ω = l.2.1} else {ω | Y ω = l.2.1}

/-- Definitional expansion of `geoEvents`. -/
lemma geoEvents_def (Y : Ω → Fin 2) (A : Ω → 𝒜) :
    geoEvents Y A = fun (l : 𝒜 × Fin 2 × Bool) (j : Fin 2) ↦
      if j = 0 then {ω | A ω = l.1 ∧ Y ω = l.2.1} else {ω | Y ω = l.2.1} := by
  unfold geoEvents; rfl

/-- Evaluation of `geoEvents`. -/
lemma geoEvents_apply (Y : Ω → Fin 2) (A : Ω → 𝒜) (l : 𝒜 × Fin 2 × Bool) (j : Fin 2) :
    geoEvents Y A l j = if j = 0 then {ω | A ω = l.1 ∧ Y ω = l.2.1} else {ω | Y ω = l.2.1} := by
  unfold geoEvents; rfl

@[simp] theorem geoEvents_zero (Y : Ω → Fin 2) (A : Ω → 𝒜) (l : 𝒜 × Fin 2 × Bool) :
    geoEvents Y A l 0 = {ω | A ω = l.1 ∧ Y ω = l.2.1} := by
  unfold geoEvents; simp

@[simp] theorem geoEvents_one (Y : Ω → Fin 2) (A : Ω → 𝒜) (l : 𝒜 × Fin 2 × Bool) :
    geoEvents Y A l 1 = {ω | Y ω = l.2.1} := by
  unfold geoEvents; simp

/-- Equivalence between `GEOFairnessFeasible` and `LinearFairnessFeasible` (`20-1143.tex:207`). -/
theorem geoFairnessFeasible_iff_linearFairnessFeasible [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → 𝒳) (Y : Ω → Fin 2) (A : Ω → 𝒜) (ε : ℝ) (r' : 𝒳 → ℝ) :
    GEOFairnessFeasible P X Y A ε r' ↔
      LinearFairnessFeasible P X geoCoeffs (fun _ : 𝒜 × Fin 2 × Bool ↦ ε) (geoEvents Y A) r' := by
  simp only [geoFairnessFeasible_iff, linearFairnessFeasible_iff, Prod.forall, Fin.sum_univ_two,
    geoCoeffs_apply, geoEvents_zero, geoEvents_one]
  constructor
  · intro h a y s
    cases s <;> simp only [signPairCoeffs_true_zero, signPairCoeffs_true_one,
      signPairCoeffs_false_zero, signPairCoeffs_false_one] <;>
      linarith [(h a y).1, (h a y).2]
  · intro h a y
    have hp := h a y true
    have hm := h a y false
    simp only [signPairCoeffs_true_zero, signPairCoeffs_true_one,
      signPairCoeffs_false_zero, signPairCoeffs_false_one] at hp hm
    exact ⟨by linarith, by linarith⟩

/-- Disparate impact ratio constraint (`20-1143.tex:197`):
$1 - \varepsilon \le \mathbb{E}[r'(X) \mid A = a] / \mathbb{E}[r'(X)] \le 1 + \varepsilon$. -/
def DisparateImpactFeasible [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → 𝒳) (A : Ω → 𝒜) (ε : ℝ)
    (r' : 𝒳 → ℝ) : Prop :=
  ∀ a : 𝒜,
    1 - ε ≤ condMean P {ω | A ω = a} (fun ω ↦ r' (X ω)) /
      condMean P Set.univ (fun ω ↦ r' (X ω)) ∧
    condMean P {ω | A ω = a} (fun ω ↦ r' (X ω)) /
      condMean P Set.univ (fun ω ↦ r' (X ω)) ≤ 1 + ε

/-- Coefficients reducing disparate impact (`20-1143.tex:195-198`) to `LinearFairnessFeasible`. -/
def disparateImpactCoeffs (ε : ℝ) (l : 𝒜 × Bool) (j : Fin 2) : ℝ :=
  if l.2 then (if j = 0 then 1 else -(1 + ε)) else (if j = 0 then -1 else 1 - ε)

@[simp] theorem disparateImpactCoeffs_true_zero (ε : ℝ) (a : 𝒜) :
    disparateImpactCoeffs ε (a, true) 0 = 1 := by
  unfold disparateImpactCoeffs; simp

@[simp] theorem disparateImpactCoeffs_true_one (ε : ℝ) (a : 𝒜) :
    disparateImpactCoeffs ε (a, true) 1 = -(1 + ε) := by
  unfold disparateImpactCoeffs; simp

@[simp] theorem disparateImpactCoeffs_false_zero (ε : ℝ) (a : 𝒜) :
    disparateImpactCoeffs ε (a, false) 0 = -1 := by
  unfold disparateImpactCoeffs; simp

@[simp] theorem disparateImpactCoeffs_false_one (ε : ℝ) (a : 𝒜) :
    disparateImpactCoeffs ε (a, false) 1 = 1 - ε := by
  unfold disparateImpactCoeffs; simp

/-- When $\mathbb{E}[r'(X)] > 0$, disparate impact is equivalent to `LinearFairnessFeasible` with
right-hand side $0$. -/
theorem disparateImpactFeasible_iff_linearFairnessFeasible [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → 𝒳) (A : Ω → 𝒜) (ε : ℝ) {r' : 𝒳 → ℝ}
    (hpos : 0 < condMean P Set.univ (fun ω ↦ r' (X ω))) :
    DisparateImpactFeasible P X A ε r' ↔
      LinearFairnessFeasible P X (disparateImpactCoeffs ε)
        (fun _ : 𝒜 × Bool ↦ 0) (mspEvents A) r' := by
  simp only [DisparateImpactFeasible, linearFairnessFeasible_iff, Prod.forall, Fin.sum_univ_two,
    mspEvents_zero, mspEvents_one]
  constructor
  · intro h a s
    have h1 := (le_div_iff₀ hpos).1 (h a).1
    have h2 := (div_le_iff₀ hpos).1 (h a).2
    cases s <;> simp only [disparateImpactCoeffs_true_zero, disparateImpactCoeffs_true_one,
      disparateImpactCoeffs_false_zero, disparateImpactCoeffs_false_one] <;> linarith
  · intro h a
    have hp := h a true
    have hm := h a false
    simp only [disparateImpactCoeffs_true_zero, disparateImpactCoeffs_true_one,
      disparateImpactCoeffs_false_zero, disparateImpactCoeffs_false_one] at hp hm
    exact ⟨(le_div_iff₀ hpos).2 (by linarith), (div_le_iff₀ hpos).2 (by linarith)⟩

/-- Conditional statistical parity constraint (`20-1143.tex:199`) given stratum $S$. -/
def CondStatParityFeasible [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → 𝒳) (S : Ω → 𝒮)
    (A : Ω → 𝒜) (ε : ℝ) (r' : 𝒳 → ℝ) : Prop :=
  ∀ (a : 𝒜) (s : 𝒮),
    -ε ≤ condMean P {ω | A ω = a ∧ S ω = s} (fun ω ↦ r' (X ω)) -
      condMean P {ω | S ω = s} (fun ω ↦ r' (X ω)) ∧
    condMean P {ω | A ω = a ∧ S ω = s} (fun ω ↦ r' (X ω)) -
      condMean P {ω | S ω = s} (fun ω ↦ r' (X ω)) ≤ ε

/-- Equivalence between `CondStatParityFeasible` and `LinearFairnessFeasible`
(`20-1143.tex:199`). -/
theorem condStatParityFeasible_iff_linearFairnessFeasible [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → 𝒳) (S : Ω → 𝒮) (A : Ω → 𝒜) (ε : ℝ) (r' : 𝒳 → ℝ) :
    CondStatParityFeasible P X S A ε r' ↔
      LinearFairnessFeasible P X (fun (l : 𝒜 × 𝒮 × Bool) j ↦ signPairCoeffs l.2.2 j)
        (fun _ : 𝒜 × 𝒮 × Bool ↦ ε)
        (fun (l : 𝒜 × 𝒮 × Bool) j ↦ if j = 0 then {ω | A ω = l.1 ∧ S ω = l.2.1}
          else {ω | S ω = l.2.1}) r' := by
  simp only [CondStatParityFeasible, linearFairnessFeasible_iff, Prod.forall, Fin.sum_univ_two]
  constructor
  · intro h a s b
    cases b <;> simp only [signPairCoeffs_true_zero, signPairCoeffs_true_one,
      signPairCoeffs_false_zero, signPairCoeffs_false_one, ↓reduceIte, fin2_one_ne_zero] <;>
      linarith [(h a s).1, (h a s).2]
  · intro h a s
    have hp := h a s true
    have hm := h a s false
    simp only [signPairCoeffs_true_zero, signPairCoeffs_true_one,
      signPairCoeffs_false_zero, signPairCoeffs_false_one, ↓reduceIte, fin2_one_ne_zero] at hp hm
    exact ⟨by linarith, by linarith⟩

end FairnessPredicates

section PosNegSplitting

/-- Nonnegative splitting $\lambda^+_a = \max(\lambda_a, 0)$, $\lambda^-_a = \max(-\lambda_a, 0)$
used in `20-1143.tex:1532` (Section `sec:proof:dualspecialize`). -/
def splitPosNeg {ι : Type*} (lam : ι → ℝ) : ι × Bool → ℝ :=
  fun (a, s) ↦ if s then max (lam a) 0 else max (-lam a) 0

theorem splitPosNeg_nonneg {ι : Type*} (lam : ι → ℝ) (l : ι × Bool) : 0 ≤ splitPosNeg lam l := by
  rcases l with ⟨a, s⟩
  cases s <;> simp [splitPosNeg]

@[simp] theorem splitPosNeg_sub {ι : Type*} (lam : ι → ℝ) (a : ι) :
    splitPosNeg lam (a, true) - splitPosNeg lam (a, false) = lam a := by
  simp only [splitPosNeg, ↓reduceIte]
  rcases le_total (lam a) 0 with h | h <;>
    simp [h, neg_nonneg.mpr, neg_nonpos.mpr]

@[simp] theorem splitPosNeg_add {ι : Type*} (lam : ι → ℝ) (a : ι) :
    splitPosNeg lam (a, true) + splitPosNeg lam (a, false) = |lam a| := by
  simp only [splitPosNeg, ↓reduceIte]
  rcases le_total (lam a) 0 with h | h <;>
    simp [abs_of_nonpos, abs_of_nonneg, h, neg_nonneg.mpr, neg_nonpos.mpr]

end PosNegSplitting

end Papers.arxiv_1906_00066

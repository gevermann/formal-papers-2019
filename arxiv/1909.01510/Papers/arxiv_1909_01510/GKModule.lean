module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuohui Zhang, "Intertwining Operator for
   $Sp(4,\mathbb{R})$ and Orthogonal Polynomials", arXiv:1909.01510 (arXiv:1909.01510v1),
   https://arxiv.org/abs/1909.01510v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1909_01510.ClebschGordan
public import Papers.arxiv_1909_01510.GKRightAction

/-!
# Left $(\mathfrak{g}, K)$-Module Action on Minimal Principal Series of $Sp(4,\mathbb{R})$

This module formalizes the left $(\mathfrak{g}, K)$-action of noncompact root vectors
$u_\beta \in \mathfrak{p}_\mathbb{C}^\pm$ (, `Sp4.tex` lines 944–1019)
from Zhuohui Zhang, *Intertwining Operator for $Sp(4,\mathbb{R})$ and Orthogonal Polynomials*
(`arXiv:1909.01510v1`):

1. **Structural coefficients**: `gkCoeffC` ($C_{j+j_0}$), `gkCoeffQ` ($q_{j_0,\varepsilon}$),
   and repaired `gkKappa` ($\kappa_{\pm, j_0, \varepsilon}(j, n, m_2; \lambda)$).
2. **Global left $(\mathfrak{g}, K)$-action formula**: `dlSp4_sp4NoncompactU_eq` proving that
   $\mathrm{d}l(u_\beta) W^{(j,n)}_{m_1, m_2}$ equals the linear combination of
   `principalWignerBasis δ lam (j + j₀) (n + s) (m₁ + mβ) (m₂ + ε)` across $j_0 \in \{-1, 0, 1\}$
   and $\varepsilon \in \{-1, 1\}$ throughout $Sp(4,\mathbb{R})$.
3. **Counterexamples and intended-domain witness**: `errata_sec52_gkAction_counterexample`
   disproving the un-negated formula and sign-errored $\kappa_{\pm}$ tables in `Sp4.tex`
   lines 948–1016 on a genuine admissible $K$-type in $I_{P_0}(\chi_{(0,0),\lambda})$, alongside
   `intendedDomain_sec52_witness` exhibiting joint non-vacuity.
-/

public noncomputable section

namespace Papers.arxiv_1909_01510

open Complex Finset Matrix LieAlgebra
open scoped Nat

private lemma ite_true_eq {α : Type*} {P : Prop} [Decidable P] (_ : P) (a b : α) :
    (if P then a else b) = a := by split_ifs; rfl

private lemma ite_false_eq {α : Type*} {P : Prop} [Decidable P] (_ : ¬P) (a b : α) :
    (if P then a else b) = b := by split_ifs; rfl

/-! ### 1. Structural Coefficients $C_{j+j_0}$, $q_{j_0,\varepsilon}$, and Repaired $\kappa$ -/

/-- Clebsch–Gordan denominator normalization factor $C_{j+j_0}$ (`Sp4.tex` lines 989–994). -/
def gkCoeffC (j : ℚ) (j₀ : ℤ) : ℝ :=
  match j₀ with
  | -1 => (Real.sqrt ((j : ℝ) * (2 * (j : ℝ) + 1)))⁻¹
  | 0  => (Real.sqrt ((j : ℝ) * ((j : ℝ) + 1)))⁻¹
  | 1  => (Real.sqrt (((j : ℝ) + 1) * (2 * (j : ℝ) + 1)))⁻¹
  | _  => 0

/-- Definitional expansion of `gkCoeffC`. -/
theorem gkCoeffC_def (j : ℚ) (j₀ : ℤ) :
    gkCoeffC j j₀ =
      match j₀ with
      | -1 => (Real.sqrt ((j : ℝ) * (2 * (j : ℝ) + 1)))⁻¹
      | 0  => (Real.sqrt ((j : ℝ) * ((j : ℝ) + 1)))⁻¹
      | 1  => (Real.sqrt (((j : ℝ) + 1) * (2 * (j : ℝ) + 1)))⁻¹
      | _  => 0 := (rfl)

/-- Weight-shift factor $q_{j_0,\varepsilon}(j, m_2)$ (`Sp4.tex` lines 996–1001). -/
def gkCoeffQ (j m₂ : ℚ) (j₀ ε : ℤ) : ℝ :=
  match j₀, ε with
  | -1, -1 => Real.sqrt (((j : ℝ) + (m₂ : ℝ) - 1) * ((j : ℝ) + (m₂ : ℝ)))
  | -1,  1 => Real.sqrt (((j : ℝ) - (m₂ : ℝ) - 1) * ((j : ℝ) - (m₂ : ℝ)))
  |  0, -1 => Real.sqrt (((j : ℝ) + (m₂ : ℝ)) * ((j : ℝ) - (m₂ : ℝ) + 1))
  |  0,  1 => Real.sqrt (((j : ℝ) - (m₂ : ℝ)) * ((j : ℝ) + (m₂ : ℝ) + 1))
  |  1, -1 => Real.sqrt (((j : ℝ) - (m₂ : ℝ) + 1) * ((j : ℝ) - (m₂ : ℝ) + 2))
  |  1,  1 => Real.sqrt (((j : ℝ) + (m₂ : ℝ) + 1) * ((j : ℝ) + (m₂ : ℝ) + 2))
  | _,  _  => 0

/-- Definitional expansion of `gkCoeffQ`. -/
theorem gkCoeffQ_def (j m₂ : ℚ) (j₀ ε : ℤ) :
    gkCoeffQ j m₂ j₀ ε =
      match j₀, ε with
      | -1, -1 => Real.sqrt (((j : ℝ) + (m₂ : ℝ) - 1) * ((j : ℝ) + (m₂ : ℝ)))
      | -1,  1 => Real.sqrt (((j : ℝ) - (m₂ : ℝ) - 1) * ((j : ℝ) - (m₂ : ℝ)))
      |  0, -1 => Real.sqrt (((j : ℝ) + (m₂ : ℝ)) * ((j : ℝ) - (m₂ : ℝ) + 1))
      |  0,  1 => Real.sqrt (((j : ℝ) - (m₂ : ℝ)) * ((j : ℝ) + (m₂ : ℝ) + 1))
      |  1, -1 => Real.sqrt (((j : ℝ) - (m₂ : ℝ) + 1) * ((j : ℝ) - (m₂ : ℝ) + 2))
      |  1,  1 => Real.sqrt (((j : ℝ) + (m₂ : ℝ) + 1) * ((j : ℝ) + (m₂ : ℝ) + 2))
      | _,  _  => 0 := (rfl)

/-- **Repaired $(\mathfrak{g}, K)$-action polynomial $\kappa_{s, j_0, \varepsilon}(j, n, m_2;
\lambda)$** (`Sp4.tex` lines 985 and 1003–1016): corrects the paper's missing overall minus sign in
`(\ref{Sp4GKAction})`, the swapped right-ladder shift in `(\ref{Sp4RightAction:3})`, and the
argument typo $m_1 \mapsto m_2$. -/
def gkKappa (s j₀ ε : ℤ) (j n m₂ : ℚ) (lam : ℂ × ℂ) : ℂ :=
  if s = 1 then
    match j₀, ε with
    | -1, -1 => (n : ℂ) - (m₂ : ℂ) + (lam.2 + 1)
    | -1,  1 => -2 - 2 * (j : ℂ) - (m₂ : ℂ) + (n : ℂ) + (lam.1 + 2)
    |  0, -1 => (n : ℂ) - (m₂ : ℂ) + (lam.2 + 1)
    |  0,  1 => 2 + (m₂ : ℂ) - (n : ℂ) - (lam.1 + 2)
    |  1, -1 => (n : ℂ) - (m₂ : ℂ) + (lam.2 + 1)
    |  1,  1 => 2 * (j : ℂ) - (m₂ : ℂ) + (n : ℂ) + (lam.1 + 2)
    | _,  _  => 0
  else if s = -1 then
    match j₀, ε with
    | -1, -1 => -2 - 2 * (j : ℂ) + (m₂ : ℂ) - (n : ℂ) + (lam.1 + 2)
    | -1,  1 => (m₂ : ℂ) - (n : ℂ) + (lam.2 + 1)
    |  0, -1 => -2 + (m₂ : ℂ) - (n : ℂ) + (lam.1 + 2)
    |  0,  1 => (n : ℂ) - (m₂ : ℂ) - (lam.2 + 1)
    |  1, -1 => 2 * (j : ℂ) + (m₂ : ℂ) - (n : ℂ) + (lam.1 + 2)
    |  1,  1 => (m₂ : ℂ) - (n : ℂ) + (lam.2 + 1)
    | _,  _  => 0
  else 0

/-- Definitional expansion of `gkKappa`. -/
theorem gkKappa_def (s j₀ ε : ℤ) (j n m₂ : ℚ) (lam : ℂ × ℂ) :
    gkKappa s j₀ ε j n m₂ lam =
      if s = 1 then
        match j₀, ε with
        | -1, -1 => (n : ℂ) - (m₂ : ℂ) + (lam.2 + 1)
        | -1,  1 => -2 - 2 * (j : ℂ) - (m₂ : ℂ) + (n : ℂ) + (lam.1 + 2)
        |  0, -1 => (n : ℂ) - (m₂ : ℂ) + (lam.2 + 1)
        |  0,  1 => 2 + (m₂ : ℂ) - (n : ℂ) - (lam.1 + 2)
        |  1, -1 => (n : ℂ) - (m₂ : ℂ) + (lam.2 + 1)
        |  1,  1 => 2 * (j : ℂ) - (m₂ : ℂ) + (n : ℂ) + (lam.1 + 2)
        | _,  _  => 0
      else if s = -1 then
        match j₀, ε with
        | -1, -1 => -2 - 2 * (j : ℂ) + (m₂ : ℂ) - (n : ℂ) + (lam.1 + 2)
        | -1,  1 => (m₂ : ℂ) - (n : ℂ) + (lam.2 + 1)
        |  0, -1 => -2 + (m₂ : ℂ) - (n : ℂ) + (lam.1 + 2)
        |  0,  1 => (n : ℂ) - (m₂ : ℂ) - (lam.2 + 1)
        |  1, -1 => 2 * (j : ℂ) + (m₂ : ℂ) - (n : ℂ) + (lam.1 + 2)
        |  1,  1 => (m₂ : ℂ) - (n : ℂ) + (lam.2 + 1)
        | _,  _  => 0
      else 0 := (rfl)

/-! ### 2. Scalar Identities for Clebsch–Gordan $\kappa$-Combinations -/

private lemma half_int_add_one_weight {d : ℕ} {m₂ : ℚ} (hm₂ : IsWeight ((d : ℚ) / 2) m₂) :
    ∃ p : ℕ, p ≤ d ∧ m₂ = (d : ℚ) / 2 - p := by
  obtain ⟨_, _, p, hjm⟩ := (isWeight_iff _ _).mp hm₂
  exact ⟨p, by exact_mod_cast show (p : ℚ) ≤ d by linarith, by linarith⟩

private lemma isWeight_half_sub {d p : ℕ} (hp : p ≤ d) :
    IsWeight ((d : ℚ) / 2) ((d : ℚ) / 2 - p) :=
  (isWeight_iff _ _).mpr ⟨by linarith [show (p : ℚ) ≤ d by exact_mod_cast hp],
    by linarith, p, by ring⟩

private lemma isWeight_one_int' {m : ℤ} (hm : m = -1 ∨ m = 0 ∨ m = 1) : IsWeight 1 (m : ℚ) := by
  rw [isWeight_iff]
  rcases hm with rfl | rfl | rfl
  · exact ⟨by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, 0, by norm_num⟩

private lemma half_add_int_spin' {d : ℕ} {j₀ : ℤ} (h : 0 ≤ (d : ℚ) / 2 + (j₀ : ℚ)) :
    ∃ d' : ℕ, (d : ℚ) / 2 + (j₀ : ℚ) = (d' : ℚ) / 2 := by
  have hnn : 0 ≤ (d : ℤ) + 2 * j₀ := by exact_mod_cast show (0 : ℚ) ≤ (d : ℚ) + 2 * j₀ by linarith
  refine ⟨((d : ℤ) + 2 * j₀).toNat, ?_⟩
  have hc : (((d : ℤ) + 2 * j₀).toNat : ℚ) = (d : ℚ) + 2 * j₀ := by
    exact_mod_cast Int.toNat_of_nonneg hnn
  linarith

private lemma sqrt_div_two_mul_cast {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (Real.sqrt 2 : ℂ) * (Real.sqrt (a / (2 * b)) : ℂ) =
      (Real.sqrt a : ℂ) * (Real.sqrt b : ℂ)⁻¹ := by
  have hbne : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have heq : Real.sqrt 2 * Real.sqrt (a / (2 * b)) = Real.sqrt a * (Real.sqrt b)⁻¹ := by
    rw [Real.sqrt_div ha, Real.sqrt_mul (by norm_num) b]
    field_simp [h2ne, hbne]
  exact_mod_cast heq

private lemma sqrt_triple_mul_div_cast {a b x c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    (Real.sqrt (b * x) : ℂ) * (Real.sqrt (a * x / c) : ℂ) =
      (Real.sqrt (a * b) : ℂ) * (x : ℂ) * (Real.sqrt c : ℂ)⁻¹ := by
  have heq : Real.sqrt (b * x) * Real.sqrt (a * x / c) =
      Real.sqrt (a * b) * x * (Real.sqrt c)⁻¹ := by
    rw [Real.sqrt_div (mul_nonneg ha hx), Real.sqrt_mul hb x, Real.sqrt_mul ha x,
      Real.sqrt_mul ha b]
    calc Real.sqrt b * Real.sqrt x * (Real.sqrt a * Real.sqrt x / Real.sqrt c)
        = (Real.sqrt a * Real.sqrt b) * (Real.sqrt x * Real.sqrt x) * (Real.sqrt c)⁻¹ := by
            rw [div_eq_mul_inv]; ring
      _ = Real.sqrt a * Real.sqrt b * x * (Real.sqrt c)⁻¹ := by rw [Real.mul_self_sqrt hx]
  exact_mod_cast heq

private lemma sqrt_triple_mul_div_cast_comm {a b x c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    (Real.sqrt (a * x) : ℂ) * (Real.sqrt (b * x / c) : ℂ) =
      (Real.sqrt (a * b) : ℂ) * (x : ℂ) * (Real.sqrt c : ℂ)⁻¹ := by
  rw [mul_comm a b]
  exact sqrt_triple_mul_div_cast hb ha hx

private lemma gk_scalar_opp_branch {j n m₂ : ℚ} (hj : ∃ d : ℕ, j = (d : ℚ) / 2)
    (hm₂ : IsWeight j m₂) {s j₀ : ℤ} (hs : s = 1 ∨ s = -1) (hj₀ : j₀ = -1 ∨ j₀ = 0 ∨ j₀ = 1)
    (habs : |j - 1| ≤ j + (j₀ : ℚ)) (hwTgt : IsWeight (j + (j₀ : ℚ)) (m₂ - (s : ℚ)))
    (L₂ : ℂ) :
    (Real.sqrt 2 : ℂ) * ((s : ℂ) * (n : ℂ) - (s : ℂ) * (m₂ : ℂ) + L₂) *
        (cgVjV1 j m₂ j₀ (-s) : ℂ) =
      (gkCoeffC j j₀ : ℂ) * (gkCoeffQ j m₂ j₀ (-s) : ℂ) *
        (if s = 1 then (n : ℂ) - (m₂ : ℂ) + L₂
         else if j₀ = 0 then (n : ℂ) - (m₂ : ℂ) - L₂
         else (m₂ : ℂ) - (n : ℂ) + L₂) := by
  obtain ⟨d, rfl⟩ := hj
  obtain ⟨p, hp, hm2_eq⟩ := half_int_add_one_weight hm₂
  subst hm2_eq
  have hwf : ((d : ℚ) / 2 - p) ∈ weightFinset ((d : ℚ) / 2) :=
    (mem_weightFinset_iff ⟨d, rfl⟩).mpr (isWeight_half_sub hp)
  have hden : (2 * ((d : ℚ) / 2)).den = 1 := by
    rw [show (2 : ℚ) * ((d : ℚ) / 2) = d by ring]; exact Rat.den_natCast d
  have hd' := half_add_int_spin' (le_trans (abs_nonneg _) habs)
  have hwf_tgt : (((d : ℚ) / 2 - p) + ((-s : ℤ) : ℚ)) ∈
      weightFinset ((d : ℚ) / 2 + (j₀ : ℚ)) :=
    (mem_weightFinset_iff hd').mpr (by simpa [sub_eq_add_neg] using hwTgt)
  have hcond : 0 ≤ (d : ℚ) / 2 ∧ (2 * ((d : ℚ) / 2)).den = 1 ∧
      ((d : ℚ) / 2 - p) ∈ weightFinset ((d : ℚ) / 2) ∧
      (j₀ = -1 ∨ j₀ = 0 ∨ j₀ = 1) ∧ (-s = -1 ∨ -s = 0 ∨ -s = 1) ∧
      |(d : ℚ) / 2 - 1| ≤ (d : ℚ) / 2 + (j₀ : ℚ) ∧
      (((d : ℚ) / 2 - p) + ((-s : ℤ) : ℚ)) ∈ weightFinset ((d : ℚ) / 2 + (j₀ : ℚ)) :=
    ⟨by positivity, hden, hwf, hj₀, by rcases hs with rfl | rfl <;> simp, habs, hwf_tgt⟩
  have hdm : 0 ≤ (d : ℝ) - p := by linarith [show (p : ℝ) ≤ d by exact_mod_cast hp]
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hjd : ((((d : ℚ) / 2 : ℚ) : ℝ)) = (d : ℝ) / 2 := by push_cast; rfl
  have hm2r : ((((d : ℚ) / 2 - (p : ℚ) : ℚ) : ℝ)) = (d : ℝ) / 2 - p := by push_cast; rfl
  have hcg_eq :
      (Real.sqrt 2 : ℂ) * (cgVjV1 ((d : ℚ) / 2) ((d : ℚ) / 2 - p) j₀ (-s) : ℂ) =
      (if s = 1 then (1 : ℂ) else if j₀ = 0 then -1 else 1) *
        (gkCoeffC ((d : ℚ) / 2) j₀ : ℂ) *
        (gkCoeffQ ((d : ℚ) / 2) ((d : ℚ) / 2 - p) j₀ (-s) : ℂ) := by
    rw [cgVjV1_def, ite_true_eq hcond, gkCoeffC_def, gkCoeffQ_def]
    rcases hs with rfl | rfl <;> rcases hj₀ with rfl | rfl | rfl
    · have hd2 : (2 : ℝ) ≤ d := by
        rw [abs_le] at habs; exact_mod_cast show (2 : ℚ) ≤ d by linarith
      have hdmp1 : (1 : ℝ) ≤ (d : ℝ) - p := by
        obtain ⟨hlo, _, _⟩ := (isWeight_iff _ _).mp hwTgt
        exact_mod_cast show (1 : ℚ) ≤ d - p by linarith
      simp only [Int.reduceNeg, ↓reduceIte, hjd, hm2r]
      rw [show ((d : ℝ) / 2 + ((d : ℝ) / 2 - p)) * ((d : ℝ) / 2 + ((d : ℝ) / 2 - p) - 1) /
            (2 * ((d : ℝ) / 2) * (2 * ((d : ℝ) / 2) + 1)) =
          (((d : ℝ) / 2 + ((d : ℝ) / 2 - p) - 1) * ((d : ℝ) / 2 + ((d : ℝ) / 2 - p))) /
            (2 * (((d : ℝ) / 2) * (2 * ((d : ℝ) / 2) + 1))) by ring,
        sqrt_div_two_mul_cast (by nlinarith) (by positivity)]
      push_cast; ring
    · have hd1 : (0 : ℝ) < d := by
        rw [abs_le] at habs; exact_mod_cast show (0 : ℚ) < d by linarith
      simp only [Int.reduceNeg, ↓reduceIte, hjd, hm2r]
      rw [show ((d : ℝ) / 2 + ((d : ℝ) / 2 - p)) * ((d : ℝ) / 2 - ((d : ℝ) / 2 - p) + 1) /
            (2 * ((d : ℝ) / 2) * ((d : ℝ) / 2 + 1)) =
          (((d : ℝ) / 2 + ((d : ℝ) / 2 - p)) * ((d : ℝ) / 2 - ((d : ℝ) / 2 - p) + 1)) /
            (2 * (((d : ℝ) / 2) * ((d : ℝ) / 2 + 1))) by ring,
        sqrt_div_two_mul_cast (by nlinarith) (by positivity)]
      push_cast; ring
    · simp only [Int.reduceNeg, ↓reduceIte, hjd, hm2r]
      rw [show ((d : ℝ) / 2 - ((d : ℝ) / 2 - p) + 1) * ((d : ℝ) / 2 - ((d : ℝ) / 2 - p) + 2) /
            ((2 * ((d : ℝ) / 2) + 2) * (2 * ((d : ℝ) / 2) + 1)) =
          (((d : ℝ) / 2 - ((d : ℝ) / 2 - p) + 1) * ((d : ℝ) / 2 - ((d : ℝ) / 2 - p) + 2)) /
            (2 * (((d : ℝ) / 2 + 1) * (2 * ((d : ℝ) / 2) + 1))) by ring,
        sqrt_div_two_mul_cast (by nlinarith) (by positivity)]
      push_cast; ring
    · have hd2 : (2 : ℝ) ≤ d := by
        rw [abs_le] at habs; exact_mod_cast show (2 : ℚ) ≤ d by linarith
      have hp1 : (1 : ℝ) ≤ p := by
        obtain ⟨_, hhi, _⟩ := (isWeight_iff _ _).mp hwTgt
        exact_mod_cast show (1 : ℚ) ≤ p by linarith
      simp only [neg_neg, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, hjd, hm2r]
      rw [show ((d : ℝ) / 2 - ((d : ℝ) / 2 - p)) * ((d : ℝ) / 2 - ((d : ℝ) / 2 - p) - 1) /
            (2 * ((d : ℝ) / 2) * (2 * ((d : ℝ) / 2) + 1)) =
          (((d : ℝ) / 2 - ((d : ℝ) / 2 - p) - 1) * ((d : ℝ) / 2 - ((d : ℝ) / 2 - p))) /
            (2 * (((d : ℝ) / 2) * (2 * ((d : ℝ) / 2) + 1))) by ring,
        sqrt_div_two_mul_cast (by nlinarith) (by positivity)]
      push_cast; ring
    · have hd1 : (0 : ℝ) < d := by
        rw [abs_le] at habs; exact_mod_cast show (0 : ℚ) < d by linarith
      simp only [neg_neg, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, hjd, hm2r]
      rw [Complex.ofReal_neg, mul_neg,
        show ((d : ℝ) / 2 - ((d : ℝ) / 2 - p)) * ((d : ℝ) / 2 + ((d : ℝ) / 2 - p) + 1) /
            (2 * ((d : ℝ) / 2) * ((d : ℝ) / 2 + 1)) =
          (((d : ℝ) / 2 - ((d : ℝ) / 2 - p)) * ((d : ℝ) / 2 + ((d : ℝ) / 2 - p) + 1)) /
            (2 * (((d : ℝ) / 2) * ((d : ℝ) / 2 + 1))) by ring,
        sqrt_div_two_mul_cast (by nlinarith) (by positivity)]
      push_cast; ring
    · simp only [neg_neg, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, hjd, hm2r]
      rw [show ((d : ℝ) / 2 + ((d : ℝ) / 2 - p) + 1) * ((d : ℝ) / 2 + ((d : ℝ) / 2 - p) + 2) /
            ((2 * ((d : ℝ) / 2) + 2) * (2 * ((d : ℝ) / 2) + 1)) =
          (((d : ℝ) / 2 + ((d : ℝ) / 2 - p) + 1) * ((d : ℝ) / 2 + ((d : ℝ) / 2 - p) + 2)) /
            (2 * (((d : ℝ) / 2 + 1) * (2 * ((d : ℝ) / 2) + 1))) by ring,
        sqrt_div_two_mul_cast (by nlinarith) (by positivity)]
      push_cast; ring
  have hlin : (Real.sqrt 2 : ℂ) * ((s : ℂ) * (n : ℂ) -
        (s : ℂ) * (((d : ℚ) / 2 - (p : ℚ) : ℚ) : ℂ) + L₂) *
      (cgVjV1 ((d : ℚ) / 2) ((d : ℚ) / 2 - p) j₀ (-s) : ℂ) =
      ((s : ℂ) * (n : ℂ) - (s : ℂ) * (((d : ℚ) / 2 - (p : ℚ) : ℚ) : ℂ) + L₂) *
        ((Real.sqrt 2 : ℂ) * (cgVjV1 ((d : ℚ) / 2) ((d : ℚ) / 2 - p) j₀ (-s) : ℂ)) := by ring
  rw [hlin, hcg_eq]
  rcases hs with rfl | rfl
  · simp only [Int.cast_one, one_mul, ↓reduceIte]; ring
  · rcases hj₀ with rfl | rfl | rfl <;>
      simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        show (-1 : ℤ) ≠ 1 by decide, show (-1 : ℤ) ≠ 0 by decide,
        show (1 : ℤ) ≠ 0 by decide, ↓reduceIte] <;> ring

private lemma gk_scalar_same_branch {j n m₂ : ℚ} (hj : ∃ d : ℕ, j = (d : ℚ) / 2)
    (hm₂ : IsWeight j m₂) {s j₀ : ℤ} (hs : s = 1 ∨ s = -1) (hj₀ : j₀ = -1 ∨ j₀ = 0 ∨ j₀ = 1)
    (habs : |j - 1| ≤ j + (j₀ : ℚ)) (hwTgt : IsWeight (j + (j₀ : ℚ)) (m₂ + (s : ℚ)))
    (L₁ : ℂ) :
    (Real.sqrt 2 : ℂ) * ((s : ℂ) * (n : ℂ) + (s : ℂ) * (m₂ : ℂ) + L₁) *
          (cgVjV1 j m₂ j₀ s : ℂ) +
        2 * (Real.sqrt (((j : ℝ) - (s : ℝ) * (m₂ : ℝ)) *
            ((j : ℝ) + (s : ℝ) * (m₂ : ℝ) + 1)) : ℂ) *
          (cgVjV1 j (m₂ + (s : ℚ)) j₀ 0 : ℂ) =
      (gkCoeffC j j₀ : ℂ) * (gkCoeffQ j m₂ j₀ s : ℂ) *
        (if s = 1 then
          match j₀ with
          | -1 => -2 - 2 * (j : ℂ) - (m₂ : ℂ) + (n : ℂ) + L₁
          |  0 => 2 + (m₂ : ℂ) - (n : ℂ) - L₁
          |  1 => 2 * (j : ℂ) - (m₂ : ℂ) + (n : ℂ) + L₁
          |  _ => 0
        else
          match j₀ with
          | -1 => -2 - 2 * (j : ℂ) + (m₂ : ℂ) - (n : ℂ) + L₁
          |  0 => -2 + (m₂ : ℂ) - (n : ℂ) + L₁
          |  1 => 2 * (j : ℂ) + (m₂ : ℂ) - (n : ℂ) + L₁
          |  _ => 0) := by
  obtain ⟨d, rfl⟩ := hj
  obtain ⟨p, hp, hm2_eq⟩ := half_int_add_one_weight hm₂
  subst hm2_eq
  have hwf : ((d : ℚ) / 2 - p) ∈ weightFinset ((d : ℚ) / 2) :=
    (mem_weightFinset_iff ⟨d, rfl⟩).mpr (isWeight_half_sub hp)
  have hden : (2 * ((d : ℚ) / 2)).den = 1 := by
    rw [show (2 : ℚ) * ((d : ℚ) / 2) = d by ring]; exact Rat.den_natCast d
  have hd' := half_add_int_spin' (le_trans (abs_nonneg _) habs)
  have hwf_tgt : (((d : ℚ) / 2 - p) + (s : ℚ)) ∈ weightFinset ((d : ℚ) / 2 + (j₀ : ℚ)) :=
    (mem_weightFinset_iff hd').mpr hwTgt
  have hcond1 : 0 ≤ (d : ℚ) / 2 ∧ (2 * ((d : ℚ) / 2)).den = 1 ∧
      ((d : ℚ) / 2 - p) ∈ weightFinset ((d : ℚ) / 2) ∧
      (j₀ = -1 ∨ j₀ = 0 ∨ j₀ = 1) ∧ (s = -1 ∨ s = 0 ∨ s = 1) ∧
      |(d : ℚ) / 2 - 1| ≤ (d : ℚ) / 2 + (j₀ : ℚ) ∧
      (((d : ℚ) / 2 - p) + (s : ℚ)) ∈ weightFinset ((d : ℚ) / 2 + (j₀ : ℚ)) :=
    ⟨by positivity, hden, hwf, hj₀, by rcases hs with rfl | rfl <;> simp, habs, hwf_tgt⟩
  have hdm : 0 ≤ (d : ℝ) - p := by linarith [show (p : ℝ) ≤ d by exact_mod_cast hp]
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hjd : ((((d : ℚ) / 2 : ℚ) : ℝ)) = (d : ℝ) / 2 := by push_cast; rfl
  have hm2r : ((((d : ℚ) / 2 - (p : ℚ) : ℚ) : ℝ)) = (d : ℝ) / 2 - p := by push_cast; rfl
  rcases hs with rfl | rfl
  · by_cases hp1 : 1 ≤ p
    · have hw_next : IsWeight ((d : ℚ) / 2) (((d : ℚ) / 2 - p) + (1 : ℤ)) := by
        rw [show (d : ℚ) / 2 - p + ((1 : ℤ) : ℚ) = (d : ℚ) / 2 - (p - 1 : ℕ) by
          rw [Nat.cast_sub hp1]; push_cast; ring]
        exact isWeight_half_sub (by omega)
      have hwf_next : (((d : ℚ) / 2 - p) + (1 : ℤ)) ∈ weightFinset ((d : ℚ) / 2) :=
        (mem_weightFinset_iff ⟨d, rfl⟩).mpr hw_next
      have hcond0 : 0 ≤ (d : ℚ) / 2 ∧ (2 * ((d : ℚ) / 2)).den = 1 ∧
          (((d : ℚ) / 2 - p) + (1 : ℤ)) ∈ weightFinset ((d : ℚ) / 2) ∧
          (j₀ = -1 ∨ j₀ = 0 ∨ j₀ = 1) ∧ ((0 : ℤ) = -1 ∨ (0 : ℤ) = 0 ∨ (0 : ℤ) = 1) ∧
          |(d : ℚ) / 2 - 1| ≤ (d : ℚ) / 2 + (j₀ : ℚ) ∧
          ((((d : ℚ) / 2 - p) + (1 : ℤ)) + ((0 : ℤ) : ℚ)) ∈
            weightFinset ((d : ℚ) / 2 + (j₀ : ℚ)) :=
        ⟨by positivity, hden, hwf_next, hj₀, Or.inr (Or.inl rfl), habs, by
          simpa using hwf_tgt⟩
      have hp1r : (1 : ℝ) ≤ p := by exact_mod_cast hp1
      have hmp : ((((d : ℚ) / 2 - (p : ℚ) + 1 : ℚ) : ℝ)) = (d : ℝ) / 2 - p + 1 := by
        push_cast; rfl
      rw [cgVjV1_def, ite_true_eq hcond1, cgVjV1_def, ite_true_eq hcond0,
        gkCoeffC_def, gkCoeffQ_def]
      rcases hj₀ with rfl | rfl | rfl
      · have hd2 : (2 : ℝ) ≤ d := by
          rw [abs_le] at habs; exact_mod_cast show (2 : ℚ) ≤ d by linarith
        simp only [Int.cast_one, Int.reduceNeg, ↓reduceIte, one_mul, hjd, hm2r, hmp]
        rw [show ((d : ℝ) / 2 - ((d : ℝ) / 2 - p)) * ((d : ℝ) / 2 - ((d : ℝ) / 2 - p) - 1) /
              (2 * ((d : ℝ) / 2) * (2 * ((d : ℝ) / 2) + 1)) =
            ((p - 1 : ℝ) * p) / (2 * (((d : ℝ) / 2) * (2 * ((d : ℝ) / 2) + 1))) by ring,
          show ((d : ℝ) / 2 - ((d : ℝ) / 2 - p + 1)) * ((d : ℝ) / 2 + ((d : ℝ) / 2 - p + 1)) /
              (((d : ℝ) / 2) * (2 * ((d : ℝ) / 2) + 1)) =
            ((p - 1 : ℝ) * ((d : ℝ) - p + 1)) / (((d : ℝ) / 2) * (2 * ((d : ℝ) / 2) + 1)) by ring,
          show ((d : ℝ) / 2 - ((d : ℝ) / 2 - p) - 1) * ((d : ℝ) / 2 - ((d : ℝ) / 2 - p)) =
            (p - 1 : ℝ) * p by ring,
          show ((d : ℝ) / 2 - ((d : ℝ) / 2 - p)) * ((d : ℝ) / 2 + ((d : ℝ) / 2 - p) + 1) =
            (p : ℝ) * ((d : ℝ) - p + 1) by ring,
          Complex.ofReal_neg,
          show (Real.sqrt 2 : ℂ) * ((n : ℂ) + (((d : ℚ) / 2 - (p : ℚ) : ℚ) : ℂ) + L₁) *
              (Real.sqrt ((p - 1 : ℝ) * p /
                (2 * (((d : ℝ) / 2) * (2 * ((d : ℝ) / 2) + 1)))) : ℂ) =
              ((n : ℂ) + (((d : ℚ) / 2 - (p : ℚ) : ℚ) : ℂ) + L₁) *
                ((Real.sqrt 2 : ℂ) * (Real.sqrt ((p - 1 : ℝ) * p /
                  (2 * (((d : ℝ) / 2) * (2 * ((d : ℝ) / 2) + 1)))) : ℂ)) by ring,
          sqrt_div_two_mul_cast (by nlinarith) (by positivity),
          show 2 * (Real.sqrt ((p : ℝ) * ((d : ℝ) - p + 1)) : ℂ) *
              -(Real.sqrt ((p - 1 : ℝ) * ((d : ℝ) - p + 1) /
                (((d : ℝ) / 2) * (2 * ((d : ℝ) / 2) + 1))) : ℂ) =
              -2 * ((Real.sqrt ((p : ℝ) * ((d : ℝ) - p + 1)) : ℂ) *
                (Real.sqrt ((p - 1 : ℝ) * ((d : ℝ) - p + 1) /
                  (((d : ℝ) / 2) * (2 * ((d : ℝ) / 2) + 1))) : ℂ)) by ring,
          sqrt_triple_mul_div_cast (by linarith) hp0 (by linarith)]
        push_cast; ring
      · have hd1 : (0 : ℝ) < d := by
          rw [abs_le] at habs; exact_mod_cast show (0 : ℚ) < d by linarith
        simp only [Int.cast_one, ↓reduceIte, one_mul, hjd, hm2r, hmp]
        rw [show ((d : ℝ) / 2 - ((d : ℝ) / 2 - p)) * ((d : ℝ) / 2 + ((d : ℝ) / 2 - p) + 1) /
              (2 * ((d : ℝ) / 2) * ((d : ℝ) / 2 + 1)) =
            ((p : ℝ) * ((d : ℝ) - p + 1)) / (2 * (((d : ℝ) / 2) * ((d : ℝ) / 2 + 1))) by ring,
          show ((d : ℝ) / 2 - ((d : ℝ) / 2 - p)) * ((d : ℝ) / 2 + ((d : ℝ) / 2 - p) + 1) =
            (p : ℝ) * ((d : ℝ) - p + 1) by ring,
          Complex.ofReal_neg,
          show (Real.sqrt 2 : ℂ) * ((n : ℂ) + (((d : ℚ) / 2 - (p : ℚ) : ℚ) : ℂ) + L₁) *
              -(Real.sqrt ((p : ℝ) * ((d : ℝ) - p + 1) /
                (2 * (((d : ℝ) / 2) * ((d : ℝ) / 2 + 1)))) : ℂ) =
              -((n : ℂ) + (((d : ℚ) / 2 - (p : ℚ) : ℚ) : ℂ) + L₁) *
                ((Real.sqrt 2 : ℂ) * (Real.sqrt ((p : ℝ) * ((d : ℝ) - p + 1) /
                  (2 * (((d : ℝ) / 2) * ((d : ℝ) / 2 + 1)))) : ℂ)) by ring,
          sqrt_div_two_mul_cast (by nlinarith) (by positivity), div_eq_mul_inv]
        push_cast; ring
      · simp only [Int.cast_one, ↓reduceIte, one_mul, hjd, hm2r, hmp]
        rw [show ((d : ℝ) / 2 + ((d : ℝ) / 2 - p) + 1) * ((d : ℝ) / 2 + ((d : ℝ) / 2 - p) + 2) /
              ((2 * ((d : ℝ) / 2) + 2) * (2 * ((d : ℝ) / 2) + 1)) =
            (((d : ℝ) - p + 1) * ((d : ℝ) - p + 2)) /
              (2 * (((d : ℝ) / 2 + 1) * (2 * ((d : ℝ) / 2) + 1))) by ring,
          show ((d : ℝ) / 2 - ((d : ℝ) / 2 - p + 1) + 1) *
              ((d : ℝ) / 2 + ((d : ℝ) / 2 - p + 1) + 1) /
              (((d : ℝ) / 2 + 1) * (2 * ((d : ℝ) / 2) + 1)) =
            ((p : ℝ) * ((d : ℝ) - p + 2)) / (((d : ℝ) / 2 + 1) * (2 * ((d : ℝ) / 2) + 1)) by ring,
          show ((d : ℝ) / 2 + ((d : ℝ) / 2 - p) + 1) * ((d : ℝ) / 2 + ((d : ℝ) / 2 - p) + 2) =
            ((d : ℝ) - p + 1) * ((d : ℝ) - p + 2) by ring,
          show ((d : ℝ) / 2 - ((d : ℝ) / 2 - p)) * ((d : ℝ) / 2 + ((d : ℝ) / 2 - p) + 1) =
            (p : ℝ) * ((d : ℝ) - p + 1) by ring,
          show (Real.sqrt 2 : ℂ) * ((n : ℂ) + (((d : ℚ) / 2 - (p : ℚ) : ℚ) : ℂ) + L₁) *
              (Real.sqrt (((d : ℝ) - p + 1) * ((d : ℝ) - p + 2) /
                (2 * (((d : ℝ) / 2 + 1) * (2 * ((d : ℝ) / 2) + 1)))) : ℂ) =
              ((n : ℂ) + (((d : ℚ) / 2 - (p : ℚ) : ℚ) : ℂ) + L₁) *
                ((Real.sqrt 2 : ℂ) * (Real.sqrt (((d : ℝ) - p + 1) * ((d : ℝ) - p + 2) /
                  (2 * (((d : ℝ) / 2 + 1) * (2 * ((d : ℝ) / 2) + 1)))) : ℂ)) by ring,
          sqrt_div_two_mul_cast (by nlinarith) (by positivity)]
        have hrad1 : (Real.sqrt ((p : ℝ) * ((d : ℝ) - p + 1)) : ℂ) *
              (Real.sqrt ((p : ℝ) * ((d : ℝ) - p + 2) /
                (((d : ℝ) / 2 + 1) * (2 * ((d : ℝ) / 2) + 1))) : ℂ) =
            (Real.sqrt (((d : ℝ) - p + 1) * ((d : ℝ) - p + 2)) : ℂ) * (p : ℂ) *
              (Real.sqrt (((d : ℝ) / 2 + 1) * (2 * ((d : ℝ) / 2) + 1)) : ℂ)⁻¹ := by
          rw [show (p : ℝ) * ((d : ℝ) - p + 1) = ((d : ℝ) - p + 1) * (p : ℝ) by ring,
            show (p : ℝ) * ((d : ℝ) - p + 2) = ((d : ℝ) - p + 2) * (p : ℝ) by ring]
          exact sqrt_triple_mul_div_cast_comm (by linarith) (by linarith) hp0
        rw [mul_assoc 2 _ _, hrad1]; push_cast; ring
    · have hp0_eq : p = 0 := by omega
      have hnot : ¬IsWeight ((d : ℚ) / 2) (((d : ℚ) / 2 - (p : ℚ)) + (1 : ℤ)) := by
        intro hw; obtain ⟨_, hhi, _⟩ := (isWeight_iff _ _).mp hw
        have : (p : ℚ) = 0 := by exact_mod_cast hp0_eq
        linarith
      have hcg0 : cgVjV1 ((d : ℚ) / 2) (((d : ℚ) / 2 - (p : ℚ)) + (1 : ℤ)) j₀ 0 = 0 := by
        rw [cgVjV1_def, ite_false_eq fun hc ↦ hnot ((mem_weightFinset_iff ⟨d, rfl⟩).mp hc.2.2.1)]
      rw [hcg0]
      simp only [hjd, hm2r, show (p : ℝ) = 0 by exact_mod_cast hp0_eq, Int.cast_one, one_mul,
        sub_zero, sub_self, zero_mul, Real.sqrt_zero, Complex.ofReal_zero, mul_zero, add_zero]
      rw [cgVjV1_def, ite_true_eq hcond1, gkCoeffC_def, gkCoeffQ_def]
      rcases hj₀ with rfl | rfl | rfl
      · exfalso; obtain ⟨_, hhi, _⟩ := (isWeight_iff _ _).mp hwTgt
        have : (p : ℚ) = 0 := by exact_mod_cast hp0_eq
        linarith
      · exfalso; obtain ⟨_, hhi, _⟩ := (isWeight_iff _ _).mp hwTgt
        have : (p : ℚ) = 0 := by exact_mod_cast hp0_eq
        linarith
      · have hpq : ((d : ℚ) / 2 - (p : ℚ)) = (d : ℚ) / 2 := by
          rw [hp0_eq, Nat.cast_zero, sub_zero]
        simp only [↓reduceIte, hjd, hpq]
        rw [show ((d : ℝ) / 2 + (d : ℝ) / 2 + 1) * ((d : ℝ) / 2 + (d : ℝ) / 2 + 2) /
              ((2 * ((d : ℝ) / 2) + 2) * (2 * ((d : ℝ) / 2) + 1)) =
            (((d : ℝ) / 2 + (d : ℝ) / 2 + 1) * ((d : ℝ) / 2 + (d : ℝ) / 2 + 2)) /
              (2 * (((d : ℝ) / 2 + 1) * (2 * ((d : ℝ) / 2) + 1))) by ring,
          show (Real.sqrt 2 : ℂ) * ((n : ℂ) + (((d : ℚ) / 2 : ℚ) : ℂ) + L₁) *
              (Real.sqrt ((((d : ℝ) / 2 + (d : ℝ) / 2 + 1) *
                ((d : ℝ) / 2 + (d : ℝ) / 2 + 2)) /
                (2 * (((d : ℝ) / 2 + 1) * (2 * ((d : ℝ) / 2) + 1)))) : ℂ) =
              ((n : ℂ) + (((d : ℚ) / 2 : ℚ) : ℂ) + L₁) *
                ((Real.sqrt 2 : ℂ) * (Real.sqrt ((((d : ℝ) / 2 + (d : ℝ) / 2 + 1) *
                  ((d : ℝ) / 2 + (d : ℝ) / 2 + 2)) /
                  (2 * (((d : ℝ) / 2 + 1) * (2 * ((d : ℝ) / 2) + 1)))) : ℂ)) by ring,
          sqrt_div_two_mul_cast (by positivity) (by positivity)]
        push_cast; ring
  · by_cases hpd : p + 1 ≤ d
    · have hw_next : IsWeight ((d : ℚ) / 2) (((d : ℚ) / 2 - p) + (-1 : ℤ)) := by
        rw [show (d : ℚ) / 2 - p + ((-1 : ℤ) : ℚ) = (d : ℚ) / 2 - (p + 1 : ℕ) by
          push_cast; ring]
        exact isWeight_half_sub hpd
      have hwf_next : (((d : ℚ) / 2 - p) + (-1 : ℤ)) ∈ weightFinset ((d : ℚ) / 2) :=
        (mem_weightFinset_iff ⟨d, rfl⟩).mpr hw_next
      have hcond0 : 0 ≤ (d : ℚ) / 2 ∧ (2 * ((d : ℚ) / 2)).den = 1 ∧
          (((d : ℚ) / 2 - p) + (-1 : ℤ)) ∈ weightFinset ((d : ℚ) / 2) ∧
          (j₀ = -1 ∨ j₀ = 0 ∨ j₀ = 1) ∧ ((0 : ℤ) = -1 ∨ (0 : ℤ) = 0 ∨ (0 : ℤ) = 1) ∧
          |(d : ℚ) / 2 - 1| ≤ (d : ℚ) / 2 + (j₀ : ℚ) ∧
          ((((d : ℚ) / 2 - p) + (-1 : ℤ)) + ((0 : ℤ) : ℚ)) ∈
            weightFinset ((d : ℚ) / 2 + (j₀ : ℚ)) :=
        ⟨by positivity, hden, hwf_next, hj₀, Or.inr (Or.inl rfl), habs, by
          simpa using hwf_tgt⟩
      have hdp : (0 : ℝ) ≤ (d : ℝ) - p - 1 := by
        have : (p + 1 : ℝ) ≤ d := by exact_mod_cast hpd
        linarith
      have hmm : ((((d : ℚ) / 2 - (p : ℚ) + (-1 : ℚ) : ℚ) : ℝ)) = (d : ℝ) / 2 - p - 1 := by
        push_cast; ring
      rw [cgVjV1_def, ite_true_eq hcond1, cgVjV1_def, ite_true_eq hcond0,
        gkCoeffC_def, gkCoeffQ_def]
      rcases hj₀ with rfl | rfl | rfl
      · have hd2 : (2 : ℝ) ≤ d := by
          rw [abs_le] at habs; exact_mod_cast show (2 : ℚ) ≤ d by linarith
        simp only [Int.cast_neg, Int.cast_one, Int.reduceNeg, show (-1 : ℤ) ≠ 1 by decide,
          ↓reduceIte, hjd, hm2r, hmm]
        rw [show ((d : ℝ) / 2 + ((d : ℝ) / 2 - p)) * ((d : ℝ) / 2 + ((d : ℝ) / 2 - p) - 1) /
              (2 * ((d : ℝ) / 2) * (2 * ((d : ℝ) / 2) + 1)) =
            (((d : ℝ) - p - 1) * ((d : ℝ) - p)) /
              (2 * (((d : ℝ) / 2) * (2 * ((d : ℝ) / 2) + 1))) by ring,
          show ((d : ℝ) / 2 - ((d : ℝ) / 2 - p - 1)) * ((d : ℝ) / 2 + ((d : ℝ) / 2 - p - 1)) /
              (((d : ℝ) / 2) * (2 * ((d : ℝ) / 2) + 1)) =
            (((p : ℝ) + 1) * ((d : ℝ) - p - 1)) /
              (((d : ℝ) / 2) * (2 * ((d : ℝ) / 2) + 1)) by ring,
          show ((d : ℝ) / 2 + ((d : ℝ) / 2 - p) - 1) * ((d : ℝ) / 2 + ((d : ℝ) / 2 - p)) =
            ((d : ℝ) - p - 1) * ((d : ℝ) - p) by ring,
          show ((d : ℝ) / 2 - (-1 : ℝ) * ((d : ℝ) / 2 - p)) *
              ((d : ℝ) / 2 + (-1 : ℝ) * ((d : ℝ) / 2 - p) + 1) =
            ((d : ℝ) - p) * ((p : ℝ) + 1) by ring,
          Complex.ofReal_neg,
          show (Real.sqrt 2 : ℂ) * (-1 * (n : ℂ) + -1 * (((d : ℚ) / 2 - (p : ℚ) : ℚ) : ℂ) + L₁) *
              (Real.sqrt (((d : ℝ) - p - 1) * ((d : ℝ) - p) /
                (2 * (((d : ℝ) / 2) * (2 * ((d : ℝ) / 2) + 1)))) : ℂ) =
              (-1 * (n : ℂ) + -1 * (((d : ℚ) / 2 - (p : ℚ) : ℚ) : ℂ) + L₁) *
                ((Real.sqrt 2 : ℂ) * (Real.sqrt (((d : ℝ) - p - 1) * ((d : ℝ) - p) /
                  (2 * (((d : ℝ) / 2) * (2 * ((d : ℝ) / 2) + 1)))) : ℂ)) by ring,
          sqrt_div_two_mul_cast (by positivity) (by positivity)]
        have hrad1 : (Real.sqrt (((d : ℝ) - p) * ((p : ℝ) + 1)) : ℂ) *
              -(Real.sqrt (((p : ℝ) + 1) * ((d : ℝ) - p - 1) /
                (((d : ℝ) / 2) * (2 * ((d : ℝ) / 2) + 1))) : ℂ) =
            -((Real.sqrt (((d : ℝ) - p - 1) * ((d : ℝ) - p)) : ℂ) * ((p : ℂ) + 1) *
              (Real.sqrt (((d : ℝ) / 2) * (2 * ((d : ℝ) / 2) + 1)) : ℂ)⁻¹) := by
          rw [mul_neg, show ((p : ℝ) + 1) * ((d : ℝ) - p - 1) =
              ((d : ℝ) - p - 1) * ((p : ℝ) + 1) by ring]
          have hst := sqrt_triple_mul_div_cast (a := (d : ℝ) - p - 1) (b := (d : ℝ) - p)
            (x := (p : ℝ) + 1) (c := ((d : ℝ) / 2) * (2 * ((d : ℝ) / 2) + 1))
            (by positivity) (by positivity) (by positivity)
          push_cast at hst ⊢; rw [hst]
        rw [mul_assoc 2 _ _, hrad1]; push_cast; ring
      · have hd1 : (0 : ℝ) < d := by
          rw [abs_le] at habs; exact_mod_cast show (0 : ℚ) < d by linarith
        simp only [Int.cast_neg, Int.cast_one, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte,
          hjd, hm2r, hmm]
        rw [show ((d : ℝ) / 2 + ((d : ℝ) / 2 - p)) * ((d : ℝ) / 2 - ((d : ℝ) / 2 - p) + 1) /
              (2 * ((d : ℝ) / 2) * ((d : ℝ) / 2 + 1)) =
            (((d : ℝ) - p) * ((p : ℝ) + 1)) /
              (2 * (((d : ℝ) / 2) * ((d : ℝ) / 2 + 1))) by ring,
          show ((d : ℝ) / 2 + ((d : ℝ) / 2 - p)) * ((d : ℝ) / 2 - ((d : ℝ) / 2 - p) + 1) =
            ((d : ℝ) - p) * ((p : ℝ) + 1) by ring,
          show ((d : ℝ) / 2 - (-1 : ℝ) * ((d : ℝ) / 2 - p)) *
              ((d : ℝ) / 2 + (-1 : ℝ) * ((d : ℝ) / 2 - p) + 1) =
            ((d : ℝ) - p) * ((p : ℝ) + 1) by ring,
          show (Real.sqrt 2 : ℂ) * (-1 * (n : ℂ) + -1 * (((d : ℚ) / 2 - (p : ℚ) : ℚ) : ℂ) + L₁) *
              (Real.sqrt (((d : ℝ) - p) * ((p : ℝ) + 1) /
                (2 * (((d : ℝ) / 2) * ((d : ℝ) / 2 + 1)))) : ℂ) =
              (-1 * (n : ℂ) + -1 * (((d : ℚ) / 2 - (p : ℚ) : ℚ) : ℂ) + L₁) *
                ((Real.sqrt 2 : ℂ) * (Real.sqrt (((d : ℝ) - p) * ((p : ℝ) + 1) /
                  (2 * (((d : ℝ) / 2) * ((d : ℝ) / 2 + 1)))) : ℂ)) by ring,
          sqrt_div_two_mul_cast (by positivity) (by positivity), div_eq_mul_inv]
        push_cast; ring
      · simp only [Int.cast_neg, Int.cast_one, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte,
          hjd, hm2r, hmm]
        rw [show ((d : ℝ) / 2 - ((d : ℝ) / 2 - p) + 1) * ((d : ℝ) / 2 - ((d : ℝ) / 2 - p) + 2) /
              ((2 * ((d : ℝ) / 2) + 2) * (2 * ((d : ℝ) / 2) + 1)) =
            (((p : ℝ) + 1) * ((p : ℝ) + 2)) /
              (2 * (((d : ℝ) / 2 + 1) * (2 * ((d : ℝ) / 2) + 1))) by ring,
          show ((d : ℝ) / 2 - ((d : ℝ) / 2 - p - 1) + 1) *
              ((d : ℝ) / 2 + ((d : ℝ) / 2 - p - 1) + 1) /
              (((d : ℝ) / 2 + 1) * (2 * ((d : ℝ) / 2) + 1)) =
            (((p : ℝ) + 2) * ((d : ℝ) - p)) /
              (((d : ℝ) / 2 + 1) * (2 * ((d : ℝ) / 2) + 1)) by ring,
          show ((d : ℝ) / 2 - ((d : ℝ) / 2 - p) + 1) * ((d : ℝ) / 2 - ((d : ℝ) / 2 - p) + 2) =
            ((p : ℝ) + 1) * ((p : ℝ) + 2) by ring,
          show ((d : ℝ) / 2 - (-1 : ℝ) * ((d : ℝ) / 2 - p)) *
              ((d : ℝ) / 2 + (-1 : ℝ) * ((d : ℝ) / 2 - p) + 1) =
            ((d : ℝ) - p) * ((p : ℝ) + 1) by ring,
          show (Real.sqrt 2 : ℂ) * (-1 * (n : ℂ) + -1 * (((d : ℚ) / 2 - (p : ℚ) : ℚ) : ℂ) + L₁) *
              (Real.sqrt (((p : ℝ) + 1) * ((p : ℝ) + 2) /
                (2 * (((d : ℝ) / 2 + 1) * (2 * ((d : ℝ) / 2) + 1)))) : ℂ) =
              (-1 * (n : ℂ) + -1 * (((d : ℚ) / 2 - (p : ℚ) : ℚ) : ℂ) + L₁) *
                ((Real.sqrt 2 : ℂ) * (Real.sqrt (((p : ℝ) + 1) * ((p : ℝ) + 2) /
                  (2 * (((d : ℝ) / 2 + 1) * (2 * ((d : ℝ) / 2) + 1)))) : ℂ)) by ring,
          sqrt_div_two_mul_cast (by positivity) (by positivity)]
        have hrad1 : (Real.sqrt (((d : ℝ) - p) * ((p : ℝ) + 1)) : ℂ) *
              (Real.sqrt (((p : ℝ) + 2) * ((d : ℝ) - p) /
                (((d : ℝ) / 2 + 1) * (2 * ((d : ℝ) / 2) + 1))) : ℂ) =
            (Real.sqrt (((p : ℝ) + 1) * ((p : ℝ) + 2)) : ℂ) * ((d : ℂ) - p) *
              (Real.sqrt (((d : ℝ) / 2 + 1) * (2 * ((d : ℝ) / 2) + 1)) : ℂ)⁻¹ := by
          rw [show ((d : ℝ) - p) * ((p : ℝ) + 1) = ((p : ℝ) + 1) * ((d : ℝ) - p) by ring,
            show ((p : ℝ) + 2) * ((d : ℝ) - p) = ((p : ℝ) + 2) * ((d : ℝ) - p) by ring]
          have hst := sqrt_triple_mul_div_cast_comm (a := (p : ℝ) + 1) (b := (p : ℝ) + 2)
            (x := (d : ℝ) - p) (c := ((d : ℝ) / 2 + 1) * (2 * ((d : ℝ) / 2) + 1))
            (by positivity) (by positivity) hdm
          push_cast at hst ⊢; rw [hst]
        rw [mul_assoc 2 _ _, hrad1]; push_cast; ring
    · have hpd_eq : p = d := by omega
      have hnot : ¬IsWeight ((d : ℚ) / 2) (((d : ℚ) / 2 - (p : ℚ)) + (-1 : ℤ)) := by
        intro hw; obtain ⟨hlo, _, _⟩ := (isWeight_iff _ _).mp hw
        have : (p : ℚ) = d := by exact_mod_cast hpd_eq
        linarith
      have hcg0 : cgVjV1 ((d : ℚ) / 2) (((d : ℚ) / 2 - (p : ℚ)) + (-1 : ℤ)) j₀ 0 = 0 := by
        rw [cgVjV1_def, ite_false_eq fun hc ↦ hnot ((mem_weightFinset_iff ⟨d, rfl⟩).mp hc.2.2.1)]
      rw [hcg0]
      simp only [hjd, hm2r, show (p : ℝ) = d by exact_mod_cast hpd_eq, Int.cast_neg, Int.cast_one,
        neg_mul, one_mul,
        show (d : ℝ) / 2 - -((d : ℝ) / 2 - (d : ℝ)) = 0 by ring, zero_mul, Real.sqrt_zero,
        Complex.ofReal_zero, mul_zero, add_zero]
      rw [cgVjV1_def, ite_true_eq hcond1, gkCoeffC_def, gkCoeffQ_def]
      rcases hj₀ with rfl | rfl | rfl
      · exfalso; obtain ⟨hlo, _, _⟩ := (isWeight_iff _ _).mp hwTgt
        have : (p : ℚ) = d := by exact_mod_cast hpd_eq
        linarith
      · exfalso; obtain ⟨hlo, _, _⟩ := (isWeight_iff _ _).mp hwTgt
        have : (p : ℚ) = d := by exact_mod_cast hpd_eq
        linarith
      · have hpdq : ((d : ℚ) / 2 - (p : ℚ)) = -((d : ℚ) / 2) := by
          rw [hpd_eq]; ring
        have hnegq : ((-((d : ℚ) / 2) : ℚ) : ℝ) = -((d : ℝ) / 2) := by push_cast; rfl
        simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, hjd, hpdq, hnegq]
        rw [show ((d : ℝ) / 2 - -((d : ℝ) / 2) + 1) * ((d : ℝ) / 2 - -((d : ℝ) / 2) + 2) /
              ((2 * ((d : ℝ) / 2) + 2) * (2 * ((d : ℝ) / 2) + 1)) =
            (((d : ℝ) / 2 - -((d : ℝ) / 2) + 1) * ((d : ℝ) / 2 - -((d : ℝ) / 2) + 2)) /
              (2 * (((d : ℝ) / 2 + 1) * (2 * ((d : ℝ) / 2) + 1))) by ring,
          show (Real.sqrt 2 : ℂ) * (-((n : ℂ)) + -((-((d : ℚ) / 2) : ℚ) : ℂ) + L₁) *
              (Real.sqrt ((((d : ℝ) / 2 - -((d : ℝ) / 2) + 1) *
                ((d : ℝ) / 2 - -((d : ℝ) / 2) + 2)) /
                (2 * (((d : ℝ) / 2 + 1) * (2 * ((d : ℝ) / 2) + 1)))) : ℂ) =
              (-((n : ℂ)) + -((-((d : ℚ) / 2) : ℚ) : ℂ) + L₁) *
                ((Real.sqrt 2 : ℂ) * (Real.sqrt ((((d : ℝ) / 2 - -((d : ℝ) / 2) + 1) *
                  ((d : ℝ) / 2 - -((d : ℝ) / 2) + 2)) /
                  (2 * (((d : ℝ) / 2 + 1) * (2 * ((d : ℝ) / 2) + 1)))) : ℂ)) by ring,
          sqrt_div_two_mul_cast (by nlinarith) (by positivity)]
        push_cast; ring

/-! ### 3. Left $(\mathfrak{g}, K)$-Action (, `Sp4.tex` Lines 985–1019) -/

private lemma wignerD_mul_one_admissible {j n m₁ m₂ : ℚ} {s mβ mν : ℤ}
    (hsc : IsSpinCharge j n) (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂)
    (_hs : s = 1 ∨ s = -1) (hmβ : mβ = -1 ∨ mβ = 0 ∨ mβ = 1) (hmν : mν = -1 ∨ mν = 0 ∨ mν = 1)
    (u : Matrix.unitaryGroup (Fin 2) ℂ) :
    wignerD j n m₁ m₂ u * wignerD 1 (s : ℚ) (mβ : ℚ) (mν : ℚ) u =
      ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ),
        (cgVjV1 j m₁ j₀ mβ : ℂ) * (cgVjV1 j m₂ j₀ mν : ℂ) *
          wignerD (j + (j₀ : ℚ)) (n + (s : ℚ)) (m₁ + (mβ : ℚ)) (m₂ + (mν : ℚ)) u := by
  have hsc₂ : IsSpinCharge 1 (s : ℚ) :=
    (isSpinCharge_iff 1 (s : ℚ)).mpr ⟨⟨2, by norm_num⟩, ⟨1 + s, by push_cast; ring⟩⟩
  simpa using wignerD_mul_one hsc hsc₂ hm₁ hm₂ (isWeight_one_int' hmβ) (isWeight_one_int' hmν) u

private lemma isSpinCharge_add_shift {j n : ℚ} {s j₀ : ℤ} (hsc : IsSpinCharge j n)
    (hj₀ : 0 ≤ j + (j₀ : ℚ)) : IsSpinCharge (j + (j₀ : ℚ)) (n + (s : ℚ)) := by
  obtain ⟨⟨d, rfl⟩, ⟨t, hn⟩⟩ := (isSpinCharge_iff _ _).mp hsc
  have hnn : 0 ≤ (d : ℤ) + 2 * j₀ := by exact_mod_cast show (0 : ℚ) ≤ (d : ℚ) + 2 * j₀ by linarith
  refine (isSpinCharge_iff _ _).mpr ⟨⟨((d : ℤ) + 2 * j₀).toNat, ?_⟩,
    ⟨t + j₀ + s, by push_cast; linarith⟩⟩
  have hc : (((d : ℤ) + 2 * j₀).toNat : ℚ) = (d : ℚ) + 2 * j₀ := by
    exact_mod_cast Int.toNat_of_nonneg hnn
  linarith

private lemma admissibleM_shift_mem {δ : ZMod 2 × ZMod 2} {j n m₂ : ℚ} {s j₀ ε : ℤ}
    (hsc : IsSpinCharge j n) (hm₂ : m₂ ∈ admissibleM j n δ)
    (hs : s = 1 ∨ s = -1) (hε : ε = -1 ∨ ε = 1) (hj₀ : 0 ≤ j + (j₀ : ℚ))
    (hwTgt : IsWeight (j + (j₀ : ℚ)) (m₂ + (ε : ℚ))) :
    (m₂ + (ε : ℚ)) ∈ admissibleM (j + (j₀ : ℚ)) (n + (s : ℚ)) δ := by
  have hsc' := isSpinCharge_add_shift (s := s) hsc hj₀
  have hwf := (mem_weightFinset_iff ((isSpinCharge_iff _ _).mp hsc').1).mpr hwTgt
  obtain ⟨_, hd1, hd2⟩ := mem_admissibleM_iff.mp hm₂
  obtain ⟨⟨d, rfl⟩, ⟨t, hn⟩⟩ := (isSpinCharge_iff _ _).mp hsc
  obtain ⟨p, _, hm2_eq⟩ := half_int_add_one_weight ((mem_weightFinset_iff ⟨d, rfl⟩).mp
    (mem_admissibleM_iff.mp hm₂).1)
  have hnm : n - m₂ = (((t - (d : ℤ) + p : ℤ)) : ℚ) := by push_cast; linarith
  have hnp : n + m₂ = (((t - p : ℤ)) : ℚ) := by push_cast; linarith
  have hfloor1 : ⌊(n + (s : ℚ)) - (m₂ + (ε : ℚ))⌋ = ⌊n - m₂⌋ + (s - ε) := by
    rw [hnm, show (n + (s : ℚ)) - (m₂ + (ε : ℚ)) = (((t - (d : ℤ) + p + (s - ε) : ℤ)) : ℚ) by
      push_cast; linarith, Int.floor_intCast, Int.floor_intCast]
  have hfloor2 : ⌊(n + (s : ℚ)) + (m₂ + (ε : ℚ))⌋ = ⌊n + m₂⌋ + (s + ε) := by
    rw [hnp, show (n + (s : ℚ)) + (m₂ + (ε : ℚ)) = (((t - p + (s + ε) : ℤ)) : ℚ) by
      push_cast; linarith, Int.floor_intCast, Int.floor_intCast]
  rw [mem_admissibleM_iff, hfloor1, hfloor2]
  refine ⟨hwf, ?_, ?_⟩
  · push_cast; rw [hd1]
    rcases hs with rfl | rfl <;> rcases hε with rfl | rfl
    · rw [show ((1 : ℤ) : ZMod 2) - ((-1 : ℤ) : ZMod 2) = 0 by decide, add_zero]
    · rw [sub_self, add_zero]
    · rw [sub_self, add_zero]
    · rw [show ((-1 : ℤ) : ZMod 2) - ((1 : ℤ) : ZMod 2) = 0 by decide, add_zero]
  · push_cast; rw [hd2]
    rcases hs with rfl | rfl <;> rcases hε with rfl | rfl
    · rw [show ((1 : ℤ) : ZMod 2) + ((-1 : ℤ) : ZMod 2) = 0 by decide, add_zero]
    · rw [show ((1 : ℤ) : ZMod 2) + ((1 : ℤ) : ZMod 2) = 0 by decide, add_zero]
    · rw [show ((-1 : ℤ) : ZMod 2) + ((-1 : ℤ) : ZMod 2) = 0 by decide, add_zero]
    · rw [show ((-1 : ℤ) : ZMod 2) + ((1 : ℤ) : ZMod 2) = 0 by decide, add_zero]

private lemma wignerD_add_int_zero_of_not_valid {j n m₁ m₂ : ℚ} {d : ℕ}
    (hj_d : j = (d : ℚ) / 2) (_hm₂ : IsWeight j m₂) {s mβ j₀ ε : ℤ}
    (hj₀ : j₀ = -1 ∨ j₀ = 0 ∨ j₀ = 1) (hε : ε = -1 ∨ ε = 1)
    (hnot : ¬(|j - 1| ≤ j + (j₀ : ℚ) ∧ IsWeight (j + (j₀ : ℚ)) (m₂ + (ε : ℚ))))
    (u : Matrix.unitaryGroup (Fin 2) ℂ) :
    wignerD (j + (j₀ : ℚ)) (n + (s : ℚ)) (m₁ + (mβ : ℚ)) (m₂ + (ε : ℚ)) u = 0 := by
  rw [wignerD_def]
  split_ifs with hcond
  · exfalso; apply hnot
    have hj0_nn : 0 ≤ j + (j₀ : ℚ) := hcond.1
    have hd' := half_add_int_spin' (hj_d ▸ hj0_nn)
    have hwTgt : IsWeight (j + (j₀ : ℚ)) (m₂ + (ε : ℚ)) :=
      (mem_weightFinset_iff (hj_d ▸ hd')).mp hcond.2.2.2.2
    refine ⟨?_, hwTgt⟩
    by_contra habs
    have hlt : j + (j₀ : ℚ) < |j - 1| := lt_of_not_ge habs
    have h1 : j < 1 := by
      rcases le_or_gt 1 j with hge | hgt
      · exfalso; rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hlt
        rcases hj₀ with rfl | rfl | rfl <;> push_cast at hlt <;> linarith
      · exact hgt
    have hd_lt : d < 2 := by exact_mod_cast show (d : ℚ) < 2 by linarith [hj_d]
    interval_cases d
    · have hj0 : j = 0 := by linarith [hj_d]
      rw [show |j - 1| = 1 by rw [hj0]; norm_num] at habs
      have hz0 : 0 ≤ j₀ := by exact_mod_cast show (0 : ℚ) ≤ j₀ by linarith [hj0, hj0_nn]
      have hz1 : j₀ < 1 := by exact_mod_cast show (j₀ : ℚ) < 1 by linarith [hj0, hlt]
      obtain rfl : j₀ = 0 := by omega
      have hw0 : IsWeight 0 (m₂ + (ε : ℚ)) := by simpa [hj0] using hwTgt
      obtain ⟨hlo, hhi, _⟩ := (isWeight_iff _ _).mp hw0
      have hm2_0 : m₂ = 0 := by
        obtain ⟨hlo2, hhi2, _⟩ := (isWeight_iff _ _).mp _hm₂; linarith [hj0]
      rw [hm2_0, zero_add] at hlo hhi
      have hεz : ε = 0 := by exact_mod_cast (by linarith : (ε : ℚ) = 0)
      rcases hε with rfl | rfl <;> omega
    · have hjh : j = 1 / 2 := by linarith [hj_d]
      have hge_half : (1 / 2 : ℚ) ≤ j + (j₀ : ℚ) := by
        rw [show |j - 1| = 1 / 2 by rw [hjh]; norm_num] at habs
        by_contra hlt_half
        push Not at hlt_half
        have hj0_le : j₀ ≤ -1 := by
          have hzi : j₀ < 0 := by exact_mod_cast show (j₀ : ℚ) < 0 by linarith [hjh]
          omega
        exact absurd hj0_nn (not_le_of_gt (by
          linarith [hjh, show (j₀ : ℚ) ≤ -1 by exact_mod_cast hj0_le]))
      rw [show |j - 1| = 1 / 2 by rw [hjh]; norm_num] at habs
      exact habs hge_half
  · rfl

private lemma gkKappa_same_eq {s j₀ : ℤ} (hs : s = 1 ∨ s = -1) (hj₀ : j₀ = -1 ∨ j₀ = 0 ∨ j₀ = 1)
    (j n m₂ : ℚ) (lam : ℂ × ℂ) :
    gkKappa s j₀ s j n m₂ lam =
      if s = 1 then
        match j₀ with
        | -1 => -2 - 2 * (j : ℂ) - (m₂ : ℂ) + (n : ℂ) + (lam.1 + 2)
        |  0 => 2 + (m₂ : ℂ) - (n : ℂ) - (lam.1 + 2)
        |  1 => 2 * (j : ℂ) - (m₂ : ℂ) + (n : ℂ) + (lam.1 + 2)
        |  _ => 0
      else
        match j₀ with
        | -1 => -2 - 2 * (j : ℂ) + (m₂ : ℂ) - (n : ℂ) + (lam.1 + 2)
        |  0 => -2 + (m₂ : ℂ) - (n : ℂ) + (lam.1 + 2)
        |  1 => 2 * (j : ℂ) + (m₂ : ℂ) - (n : ℂ) + (lam.1 + 2)
        |  _ => 0 := by
  rw [gkKappa_def]; rcases hs with rfl | rfl <;> rcases hj₀ with rfl | rfl | rfl <;> simp

private lemma gkKappa_opp_eq {s j₀ : ℤ} (hs : s = 1 ∨ s = -1) (hj₀ : j₀ = -1 ∨ j₀ = 0 ∨ j₀ = 1)
    (j n m₂ : ℚ) (lam : ℂ × ℂ) :
    gkKappa s j₀ (-s) j n m₂ lam =
      if s = 1 then (n : ℂ) - (m₂ : ℂ) + (lam.2 + 1)
      else if j₀ = 0 then (n : ℂ) - (m₂ : ℂ) - (lam.2 + 1)
      else (m₂ : ℂ) - (n : ℂ) + (lam.2 + 1) := by
  rw [gkKappa_def]; rcases hs with rfl | rfl <;> rcases hj₀ with rfl | rfl | rfl <;> simp

private lemma principalSeriesSpace_sum_apply {ι : Type*} {δ : ZMod 2 × ZMod 2} {lam : ℂ × ℂ}
    (S : Finset ι) (F : ι → principalSeriesSpace δ lam) (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    (∑ i ∈ S, F i).1 g = ∑ i ∈ S, (F i).1 g := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add, Pi.add_apply, ih]

/-- **Left $(\mathfrak{g}, K)$-action of noncompact root vectors (, `Sp4.tex`
lines 985–1019, repaired)**: for every principal-series Wigner basis function
$W^{(j,n)}_{m_1, m_2} \in I_{P_0}(\chi_{\delta,\lambda})$ and noncompact root vector
$u_\beta = \mathrm{sp4NoncompactU}(s, m_\beta)$ ($s \in \{-1, 1\}, m_\beta \in \{-1, 0, 1\}$),
$$\mathrm{d}l(u_\beta) W^{(j,n)}_{m_1, m_2}(g) = \frac{i}{2}
\sum_{j_0 \in \{-1, 0, 1\}} \sum_{\varepsilon \in \{-1, 1\}}
\begin{pmatrix} j + j_0,\, m_1 + m_\beta \\ j,\, m_1,\, 1,\, m_\beta \end{pmatrix}
C_{j + j_0} q_{j_0, \varepsilon}(j, m_2) \kappa_{s, j_0, \varepsilon}(j, n, m_2; \lambda)\,
W^{(j + j_0, n + s)}_{m_1 + m_\beta, m_2 + \varepsilon}(g)$$
for all $g \in Sp(4,\mathbb{R})$. -/
theorem dlSp4_sp4NoncompactU_eq {δ : ZMod 2 × ZMod 2} (lam : ℂ × ℂ) {j n m₁ m₂ : ℚ}
    (hsc : IsSpinCharge j n) (hm₁ : IsWeight j m₁) (hm₂ : m₂ ∈ admissibleM j n δ)
    {s mβ : ℤ} (hs : s = 1 ∨ s = -1) (hmβ : mβ = -1 ∨ mβ = 0 ∨ mβ = 1)
    (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    dlSp4 (sp4NoncompactU s mβ) (principalWignerBasis δ lam j n m₁ m₂).1 g =
      (I / 2) * ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ), ∑ ε ∈ ({-1, 1} : Finset ℤ),
        (cgVjV1 j m₁ j₀ mβ : ℂ) * (gkCoeffC j j₀ : ℂ) * (gkCoeffQ j m₂ j₀ ε : ℂ) *
          gkKappa s j₀ ε j n m₂ lam *
          (if 0 ≤ j + (j₀ : ℚ) then
            if (m₁ + (mβ : ℚ)) ∈ weightFinset (j + (j₀ : ℚ)) then
              if (m₂ + (ε : ℚ)) ∈ weightFinset (j + (j₀ : ℚ)) then
                (principalWignerBasis δ lam (j + (j₀ : ℚ)) (n + (s : ℚ)) (m₁ + (mβ : ℚ))
                  (m₂ + (ε : ℚ))).1 g
              else 0
            else 0
          else 0) := by
  let L : principalSeriesSpace δ lam :=
    ⟨dlSp4 (sp4NoncompactU s mβ) (principalWignerBasis δ lam j n m₁ m₂).1,
      dlSp4_principalWignerBasis_mem lam hsc hm₁ hm₂ _⟩
  let R : principalSeriesSpace δ lam :=
    (I / 2) • ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ), ∑ ε ∈ ({-1, 1} : Finset ℤ),
      ((cgVjV1 j m₁ j₀ mβ : ℂ) * (gkCoeffC j j₀ : ℂ) * (gkCoeffQ j m₂ j₀ ε : ℂ) *
        gkKappa s j₀ ε j n m₂ lam) •
        (if 0 ≤ j + (j₀ : ℚ) then
          if (m₁ + (mβ : ℚ)) ∈ weightFinset (j + (j₀ : ℚ)) then
            if (m₂ + (ε : ℚ)) ∈ weightFinset (j + (j₀ : ℚ)) then
              principalWignerBasis δ lam (j + (j₀ : ℚ)) (n + (s : ℚ)) (m₁ + (mβ : ℚ))
                (m₂ + (ε : ℚ))
            else 0
          else 0
        else 0)
  have heq_LR : L = R := by
    apply principalSeriesSpace_ext_embedK
    intro u
    have hwm₂ : IsWeight j m₂ :=
      (mem_weightFinset_iff ((isSpinCharge_iff j n).mp hsc).1).mp (mem_admissibleM_iff.mp hm₂).1
    obtain ⟨d, hj_d⟩ := ((isSpinCharge_iff j n).mp hsc).1
    have hL_val : L.1 (embedK u) =
        -∑ mν ∈ ({-1, 0, 1} : Finset ℤ), wignerD 1 (s : ℚ) (mβ : ℚ) (mν : ℚ) u *
          drSp4 (sp4NoncompactU s mν) (principalWignerBasis δ lam j n m₁ m₂).1 (embedK u) := by
      change dlSp4 (sp4NoncompactU s mβ) (principalWignerBasis δ lam j n m₁ m₂).1 (embedK u) = _
      have hs' : s = -1 ∨ s = 1 := hs.symm
      rw [dlSp4_eq_drSp4_neg_spConjAd, spConjAd_embedK_inv_sp4NoncompactU u hs' hmβ,
        drSp4_neg_principalWignerBasis lam hsc hm₁ hm₂,
        drSp4_sum_principalWignerBasis lam hsc hm₁ hm₂]
      congr 1
      exact Finset.sum_congr rfl fun mν _ ↦
        drSp4_smul_principalWignerBasis lam hsc hm₁ hm₂ _ _ _
    have hsum3 : ∀ f : ℤ → ℂ, ∑ mν ∈ ({-1, 0, 1} : Finset ℤ), f mν = f (-1) + f 0 + f 1 :=
      fun f ↦ by
        rw [show ({-1, 0, 1} : Finset ℤ) = insert (-1) {0, 1} from rfl,
          Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring
    have hR_val : R.1 (embedK u) =
        (I / 2) * ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ), ∑ ε ∈ ({-1, 1} : Finset ℤ),
          (cgVjV1 j m₁ j₀ mβ : ℂ) * (gkCoeffC j j₀ : ℂ) * (gkCoeffQ j m₂ j₀ ε : ℂ) *
            gkKappa s j₀ ε j n m₂ lam *
            wignerD (j + (j₀ : ℚ)) (n + (s : ℚ)) (m₁ + (mβ : ℚ)) (m₂ + (ε : ℚ)) u := by
      dsimp only [R]
      rw [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, principalSeriesSpace_sum_apply]
      refine congrArg ((I / 2) * ·) (Finset.sum_congr rfl fun j₀ _ ↦ ?_)
      rw [principalSeriesSpace_sum_apply]
      refine Finset.sum_congr rfl fun ε hε ↦ ?_
      rw [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
      have hε' : ε = -1 ∨ ε = 1 := by simpa using hε
      have hterm :
          (if 0 ≤ j + (j₀ : ℚ) then
            if (m₁ + (mβ : ℚ)) ∈ weightFinset (j + (j₀ : ℚ)) then
              if (m₂ + (ε : ℚ)) ∈ weightFinset (j + (j₀ : ℚ)) then
                principalWignerBasis δ lam (j + (j₀ : ℚ)) (n + (s : ℚ)) (m₁ + (mβ : ℚ))
                  (m₂ + (ε : ℚ))
              else 0
            else 0
          else 0).1 (embedK u) =
          wignerD (j + (j₀ : ℚ)) (n + (s : ℚ)) (m₁ + (mβ : ℚ)) (m₂ + (ε : ℚ)) u := by
        by_cases hj0 : 0 ≤ j + (j₀ : ℚ)
        · have hsc' := isSpinCharge_add_shift (s := s) hsc hj0
          have hm1_isW : (m₁ + (mβ : ℚ)) ∈ weightFinset (j + (j₀ : ℚ)) ↔
              IsWeight (j + (j₀ : ℚ)) (m₁ + (mβ : ℚ)) :=
            mem_weightFinset_iff ((isSpinCharge_iff _ _).mp hsc').1
          have hm2_isW : (m₂ + (ε : ℚ)) ∈ weightFinset (j + (j₀ : ℚ)) ↔
              IsWeight (j + (j₀ : ℚ)) (m₂ + (ε : ℚ)) :=
            mem_weightFinset_iff ((isSpinCharge_iff _ _).mp hsc').1
          by_cases hwf1 : (m₁ + (mβ : ℚ)) ∈ weightFinset (j + (j₀ : ℚ))
          · by_cases hwf2 : (m₂ + (ε : ℚ)) ∈ weightFinset (j + (j₀ : ℚ))
            · have hm2_adm := admissibleM_shift_mem hsc hm₂ hs hε' hj0 (hm2_isW.mp hwf2)
              rw [ite_true_eq hj0, ite_true_eq hwf1, ite_true_eq hwf2,
                principalWignerBasis_embedK lam hsc' (hm1_isW.mp hwf1) hm2_adm]
            · rw [ite_true_eq hj0, ite_true_eq hwf1, ite_false_eq hwf2, Submodule.coe_zero,
                Pi.zero_apply, wignerD_def, ite_false_eq (fun h ↦ hwf2 h.2.2.2.2)]
          · rw [ite_true_eq hj0, ite_false_eq hwf1, Submodule.coe_zero, Pi.zero_apply, wignerD_def,
              ite_false_eq (fun h ↦ hwf1 h.2.2.2.1)]
        · rw [ite_false_eq hj0, Submodule.coe_zero, Pi.zero_apply, wignerD_def,
            ite_false_eq (fun h ↦ hj0 h.1)]
      rw [hterm]; ring
    rw [hL_val, hR_val, hsum3]
    have hs_prod :
        -(wignerD 1 (s : ℚ) (mβ : ℚ) ((-1 : ℤ) : ℚ) u *
              drSp4 (sp4NoncompactU s (-1)) (principalWignerBasis δ lam j n m₁ m₂).1 (embedK u) +
            wignerD 1 (s : ℚ) (mβ : ℚ) ((0 : ℤ) : ℚ) u *
              drSp4 (sp4NoncompactU s 0) (principalWignerBasis δ lam j n m₁ m₂).1 (embedK u) +
            wignerD 1 (s : ℚ) (mβ : ℚ) ((1 : ℤ) : ℚ) u *
              drSp4 (sp4NoncompactU s 1) (principalWignerBasis δ lam j n m₁ m₂).1 (embedK u)) =
          -(wignerD j n m₁ m₂ u * wignerD 1 (s : ℚ) (mβ : ℚ) (s : ℚ) u *
                ((I / (Real.sqrt 2 : ℂ)) *
                  (-(s : ℂ) * (n : ℂ) - (s : ℂ) * (m₂ : ℂ) - (lam.1 + 2))) +
              wignerD j n m₁ (m₂ + (s : ℚ)) u * wignerD 1 (s : ℚ) (mβ : ℚ) ((0 : ℤ) : ℚ) u *
                (-I * (Real.sqrt (((j : ℝ) - (s : ℝ) * (m₂ : ℝ)) *
                  ((j : ℝ) + (s : ℝ) * (m₂ : ℝ) + 1)) : ℂ))) +
            -(wignerD j n m₁ m₂ u * wignerD 1 (s : ℚ) (mβ : ℚ) ((-s : ℤ) : ℚ) u *
                ((I / (Real.sqrt 2 : ℂ)) *
                  (-(s : ℂ) * (n : ℂ) + (s : ℂ) * (m₂ : ℂ) - (lam.2 + 1)))) := by
      rcases hs with rfl | rfl
      · have h1 := drSp4_sp4NoncompactU_2b1b2 lam hsc hm₁ hm₂ (Or.inl rfl) u
        have h2 := drSp4_sp4NoncompactU_b2 lam hsc hm₁ hm₂ (Or.inl rfl) u
        have h3 := drSp4_sp4NoncompactU_b1b2 lam hsc hm₁ hm₂ (Or.inl rfl) u
        simp only [Int.cast_one] at h1 h2 h3 ⊢; rw [h1, h2, h3]; ring
      · have h1 := drSp4_sp4NoncompactU_2b1b2 lam hsc hm₁ hm₂ (Or.inr rfl) u
        have h2 := drSp4_sp4NoncompactU_b2 lam hsc hm₁ hm₂ (Or.inr rfl) u
        have h3 := drSp4_sp4NoncompactU_b1b2 lam hsc hm₁ hm₂ (Or.inr rfl) u
        simp only [Int.cast_neg, Int.cast_one, neg_neg] at h1 h2 h3 ⊢; rw [h1, h2, h3]; ring
    rw [hs_prod]
    have hprod_s := wignerD_mul_one_admissible hsc hm₁ hwm₂ hs hmβ (mν := s)
      (by rcases hs with rfl | rfl <;> [exact Or.inr (Or.inr rfl); exact Or.inl rfl]) u
    have hprod_opp := wignerD_mul_one_admissible hsc hm₁ hwm₂ hs hmβ (mν := -s)
      (by rcases hs with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inr rfl)]) u
    have hw_ms : IsWeight j (m₂ + (s : ℚ)) ∨
        Real.sqrt (((j : ℝ) - (s : ℝ) * (m₂ : ℝ)) * ((j : ℝ) + (s : ℝ) * (m₂ : ℝ) + 1)) = 0 := by
      by_cases hw : IsWeight j (m₂ + (s : ℚ))
      · exact Or.inl hw
      · right
        obtain ⟨p, hp, hm2_eq⟩ := half_int_add_one_weight (hj_d ▸ hwm₂)
        have hjr : (j : ℝ) = (d : ℝ) / 2 := by rw [hj_d]; push_cast; rfl
        have hm2r : (m₂ : ℝ) = (d : ℝ) / 2 - p := by rw [hm2_eq]; push_cast; rfl
        rcases hs with rfl | rfl
        · have hp0 : p = 0 := by
            by_contra hp0
            have h1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp0
            exact hw (by
              rw [hm2_eq, hj_d, show (d : ℚ) / 2 - p + ((1 : ℤ) : ℚ) =
                (d : ℚ) / 2 - (p - 1 : ℕ) by rw [Nat.cast_sub h1]; push_cast; ring]
              exact isWeight_half_sub (by omega))
          rw [hjr, hm2r, hp0, Int.cast_one, one_mul, Nat.cast_zero, sub_zero, sub_self,
            zero_mul, Real.sqrt_zero]
        · have hpd : p = d := by
            by_contra hpd
            have h1 : p + 1 ≤ d := by omega
            exact hw (by
              rw [hm2_eq, hj_d, show (d : ℚ) / 2 - p + ((-1 : ℤ) : ℚ) =
                (d : ℚ) / 2 - (p + 1 : ℕ) by push_cast; ring]
              exact isWeight_half_sub h1)
          have hpdq : (m₂ : ℝ) = -((d : ℝ) / 2) := by rw [hm2r, hpd]; ring
          rw [hjr, hpdq, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
            show (d : ℝ) / 2 - -(-((d : ℝ) / 2)) = 0 by ring, zero_mul, Real.sqrt_zero]
    have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hinv2 : (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ) / 2 := by
      field_simp [h2ne]; rw [← sq] at hsq2; exact hsq2.symm
    have hsum_same : (I / 2) * ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ),
          (cgVjV1 j m₁ j₀ mβ : ℂ) * (gkCoeffC j j₀ : ℂ) * (gkCoeffQ j m₂ j₀ s : ℂ) *
            gkKappa s j₀ s j n m₂ lam *
            wignerD (j + (j₀ : ℚ)) (n + (s : ℚ)) (m₁ + (mβ : ℚ)) (m₂ + (s : ℚ)) u =
        -(wignerD j n m₁ m₂ u * wignerD 1 (s : ℚ) (mβ : ℚ) (s : ℚ) u *
            ((I / (Real.sqrt 2 : ℂ)) * (-(s : ℂ) * (n : ℂ) - (s : ℂ) * (m₂ : ℂ) - (lam.1 + 2))) +
          wignerD j n m₁ (m₂ + (s : ℚ)) u * wignerD 1 (s : ℚ) (mβ : ℚ) ((0 : ℤ) : ℚ) u *
            (-I * (Real.sqrt (((j : ℝ) - (s : ℝ) * (m₂ : ℝ)) *
              ((j : ℝ) + (s : ℝ) * (m₂ : ℝ) + 1)) : ℂ))) := by
      rw [hprod_s]
      have hrad_term : wignerD j n m₁ (m₂ + (s : ℚ)) u *
            wignerD 1 (s : ℚ) (mβ : ℚ) ((0 : ℤ) : ℚ) u *
            (-I * (Real.sqrt (((j : ℝ) - (s : ℝ) * (m₂ : ℝ)) *
              ((j : ℝ) + (s : ℝ) * (m₂ : ℝ) + 1)) : ℂ)) =
          ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ),
            (cgVjV1 j m₁ j₀ mβ : ℂ) * (cgVjV1 j (m₂ + (s : ℚ)) j₀ 0 : ℂ) *
              (-I * (Real.sqrt (((j : ℝ) - (s : ℝ) * (m₂ : ℝ)) *
                ((j : ℝ) + (s : ℝ) * (m₂ : ℝ) + 1)) : ℂ)) *
              wignerD (j + (j₀ : ℚ)) (n + (s : ℚ)) (m₁ + (mβ : ℚ)) (m₂ + (s : ℚ)) u := by
        rcases hw_ms with hw | hrz
        · rw [wignerD_mul_one_admissible hsc hm₁ hw hs hmβ (Or.inr (Or.inl rfl)) u,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun j₀ _ ↦ by simp only [Int.cast_zero, add_zero]; ring
        · rw [hrz, Complex.ofReal_zero, mul_zero, mul_zero]
          symm
          exact Finset.sum_eq_zero fun j₀ _ ↦ by simp
      rw [hrad_term, Finset.sum_mul, neg_add_rev, ← Finset.sum_neg_distrib,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₀ hj₀ ↦ ?_
      have hj₀' : j₀ = -1 ∨ j₀ = 0 ∨ j₀ = 1 := by simpa using hj₀
      by_cases hvalid : |j - 1| ≤ j + (j₀ : ℚ) ∧ IsWeight (j + (j₀ : ℚ)) (m₂ + (s : ℚ))
      · have hsc_scal := gk_scalar_same_branch (n := n) ⟨d, hj_d⟩ hwm₂ hs hj₀' hvalid.1 hvalid.2
          (lam.1 + 2)
        have hdr_lhs : -(wignerD (j + (j₀ : ℚ)) (n + (s : ℚ)) (m₁ + (mβ : ℚ)) (m₂ + (s : ℚ)) u *
              (cgVjV1 j m₁ j₀ mβ : ℂ) * (cgVjV1 j m₂ j₀ s : ℂ) *
              (I / (Real.sqrt 2 : ℂ) * (-(s : ℂ) * (n : ℂ) - (s : ℂ) * (m₂ : ℂ) - (lam.1 + 2))) +
            (cgVjV1 j m₁ j₀ mβ : ℂ) * (cgVjV1 j (m₂ + (s : ℚ)) j₀ 0 : ℂ) *
              (-I * (Real.sqrt (((j : ℝ) - (s : ℝ) * (m₂ : ℝ)) *
                ((j : ℝ) + (s : ℝ) * (m₂ : ℝ) + 1)) : ℂ)) *
              wignerD (j + (j₀ : ℚ)) (n + (s : ℚ)) (m₁ + (mβ : ℚ)) (m₂ + (s : ℚ)) u) =
            (I / 2) * ((cgVjV1 j m₁ j₀ mβ : ℂ) *
              ((Real.sqrt 2 : ℂ) * ((s : ℂ) * (n : ℂ) + (s : ℂ) * (m₂ : ℂ) + (lam.1 + 2)) *
                (cgVjV1 j m₂ j₀ s : ℂ) +
              2 * (Real.sqrt (((j : ℝ) - (s : ℝ) * (m₂ : ℝ)) *
                ((j : ℝ) + (s : ℝ) * (m₂ : ℝ) + 1)) : ℂ) *
                (cgVjV1 j (m₂ + (s : ℚ)) j₀ 0 : ℂ)) *
              wignerD (j + (j₀ : ℚ)) (n + (s : ℚ)) (m₁ + (mβ : ℚ)) (m₂ + (s : ℚ)) u) := by
          rw [div_eq_mul_inv I (Real.sqrt 2 : ℂ), hinv2]; ring
        rw [hsc_scal] at hdr_lhs
        rw [gkKappa_same_eq hs hj₀' j n m₂ lam]
        rcases hs with rfl | rfl <;> rcases hj₀' with rfl | rfl | rfl <;>
          simp only [↓reduceIte, show (-1 : ℤ) ≠ 1 by decide] at hdr_lhs ⊢ <;>
          exact calc
            _ = (I / 2) * ((cgVjV1 j m₁ _ mβ : ℂ) *
                  ((gkCoeffC j _ : ℂ) * (gkCoeffQ j m₂ _ _ : ℂ) * _) *
                  wignerD (j + _) (n + _) (m₁ + (mβ : ℚ)) (m₂ + _) u) := by ring
            _ = _ := hdr_lhs.symm
            _ = _ := by ring
      · have hs' : s = -1 ∨ s = 1 := hs.symm
        have hw0 : wignerD (j + (j₀ : ℚ)) (n + (s : ℚ)) (m₁ + (mβ : ℚ)) (m₂ + (s : ℚ)) u = 0 :=
          wignerD_add_int_zero_of_not_valid hj_d hwm₂ hj₀' hs' hvalid u
        rw [hw0]; simp
    have hsum_opp : (I / 2) * ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ),
          (cgVjV1 j m₁ j₀ mβ : ℂ) * (gkCoeffC j j₀ : ℂ) * (gkCoeffQ j m₂ j₀ (-s) : ℂ) *
            gkKappa s j₀ (-s) j n m₂ lam *
            wignerD (j + (j₀ : ℚ)) (n + (s : ℚ)) (m₁ + (mβ : ℚ)) (m₂ + ((-s : ℤ) : ℚ)) u =
        -(wignerD j n m₁ m₂ u * wignerD 1 (s : ℚ) (mβ : ℚ) ((-s : ℤ) : ℚ) u *
            ((I / (Real.sqrt 2 : ℂ)) *
              (-(s : ℂ) * (n : ℂ) + (s : ℂ) * (m₂ : ℂ) - (lam.2 + 1)))) := by
      rw [hprod_opp, Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₀ hj₀ ↦ ?_
      have hj₀' : j₀ = -1 ∨ j₀ = 0 ∨ j₀ = 1 := by simpa using hj₀
      have hopp_or : (-s : ℤ) = -1 ∨ (-s : ℤ) = 1 := by rcases hs with rfl | rfl <;> simp
      by_cases hvalid : |j - 1| ≤ j + (j₀ : ℚ) ∧ IsWeight (j + (j₀ : ℚ)) (m₂ + ((-s : ℤ) : ℚ))
      · have hwTgt' : IsWeight (j + (j₀ : ℚ)) (m₂ - (s : ℚ)) := by
          simpa [sub_eq_add_neg] using hvalid.2
        have hsc_scal := gk_scalar_opp_branch (n := n) ⟨d, hj_d⟩ hwm₂ hs hj₀' hvalid.1 hwTgt'
          (lam.2 + 1)
        have hdr_lhs : -((cgVjV1 j m₁ j₀ mβ : ℂ) * (cgVjV1 j m₂ j₀ (-s) : ℂ) *
              wignerD (j + (j₀ : ℚ)) (n + (s : ℚ)) (m₁ + (mβ : ℚ)) (m₂ + ((-s : ℤ) : ℚ)) u *
              (I / (Real.sqrt 2 : ℂ) * (-(s : ℂ) * (n : ℂ) + (s : ℂ) * (m₂ : ℂ) - (lam.2 + 1)))) =
            (I / 2) * ((cgVjV1 j m₁ j₀ mβ : ℂ) *
              ((Real.sqrt 2 : ℂ) * ((s : ℂ) * (n : ℂ) - (s : ℂ) * (m₂ : ℂ) + (lam.2 + 1)) *
                (cgVjV1 j m₂ j₀ (-s) : ℂ)) *
              wignerD (j + (j₀ : ℚ)) (n + (s : ℚ)) (m₁ + (mβ : ℚ)) (m₂ + ((-s : ℤ) : ℚ)) u) := by
          rw [div_eq_mul_inv I (Real.sqrt 2 : ℂ), hinv2]; ring
        rw [hsc_scal] at hdr_lhs
        rw [gkKappa_opp_eq hs hj₀' j n m₂ lam]
        calc _ = _ := by ring
          _ = _ := hdr_lhs.symm
          _ = _ := by ring
      · have hw0 : wignerD (j + (j₀ : ℚ)) (n + (s : ℚ)) (m₁ + (mβ : ℚ))
            (m₂ + ((-s : ℤ) : ℚ)) u = 0 :=
          wignerD_add_int_zero_of_not_valid hj_d hwm₂ hj₀' hopp_or hvalid u
        rw [hw0]; simp
    have hsplit_inner : ∀ j₀ : ℤ,
        ∑ ε ∈ ({-1, 1} : Finset ℤ),
          (cgVjV1 j m₁ j₀ mβ : ℂ) * (gkCoeffC j j₀ : ℂ) * (gkCoeffQ j m₂ j₀ ε : ℂ) *
            gkKappa s j₀ ε j n m₂ lam *
            wignerD (j + (j₀ : ℚ)) (n + (s : ℚ)) (m₁ + (mβ : ℚ)) (m₂ + (ε : ℚ)) u =
          (cgVjV1 j m₁ j₀ mβ : ℂ) * (gkCoeffC j j₀ : ℂ) * (gkCoeffQ j m₂ j₀ s : ℂ) *
            gkKappa s j₀ s j n m₂ lam *
            wignerD (j + (j₀ : ℚ)) (n + (s : ℚ)) (m₁ + (mβ : ℚ)) (m₂ + (s : ℚ)) u +
          (cgVjV1 j m₁ j₀ mβ : ℂ) * (gkCoeffC j j₀ : ℂ) * (gkCoeffQ j m₂ j₀ (-s) : ℂ) *
            gkKappa s j₀ (-s) j n m₂ lam *
            wignerD (j + (j₀ : ℚ)) (n + (s : ℚ)) (m₁ + (mβ : ℚ)) (m₂ + ((-s : ℤ) : ℚ)) u := by
      intro j₀; rw [Finset.sum_pair (by decide)]
      rcases hs with rfl | rfl <;> simp [add_comm]
    have hrhs_split :
        (I / 2) * ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ), ∑ ε ∈ ({-1, 1} : Finset ℤ),
          (cgVjV1 j m₁ j₀ mβ : ℂ) * (gkCoeffC j j₀ : ℂ) * (gkCoeffQ j m₂ j₀ ε : ℂ) *
            gkKappa s j₀ ε j n m₂ lam *
            wignerD (j + (j₀ : ℚ)) (n + (s : ℚ)) (m₁ + (mβ : ℚ)) (m₂ + (ε : ℚ)) u =
          ((I / 2) * ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ),
            (cgVjV1 j m₁ j₀ mβ : ℂ) * (gkCoeffC j j₀ : ℂ) * (gkCoeffQ j m₂ j₀ s : ℂ) *
              gkKappa s j₀ s j n m₂ lam *
              wignerD (j + (j₀ : ℚ)) (n + (s : ℚ)) (m₁ + (mβ : ℚ)) (m₂ + (s : ℚ)) u) +
          ((I / 2) * ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ),
            (cgVjV1 j m₁ j₀ mβ : ℂ) * (gkCoeffC j j₀ : ℂ) * (gkCoeffQ j m₂ j₀ (-s) : ℂ) *
              gkKappa s j₀ (-s) j n m₂ lam *
              wignerD (j + (j₀ : ℚ)) (n + (s : ℚ)) (m₁ + (mβ : ℚ)) (m₂ + ((-s : ℤ) : ℚ)) u) := by
      simp_rw [hsplit_inner, Finset.sum_add_distrib, mul_add]
    rw [hrhs_split, hsum_same, hsum_opp]
  have hval := congrArg (fun F : principalSeriesSpace δ lam ↦ F.1 g) heq_LR
  dsimp only [L, R] at hval
  rw [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, principalSeriesSpace_sum_apply] at hval
  have hsum_inner : ∀ j₀ : ℤ,
      (∑ ε ∈ ({-1, 1} : Finset ℤ),
        (((cgVjV1 j m₁ j₀ mβ : ℂ) * (gkCoeffC j j₀ : ℂ) * (gkCoeffQ j m₂ j₀ ε : ℂ) *
          gkKappa s j₀ ε j n m₂ lam) •
          (if 0 ≤ j + (j₀ : ℚ) then
            if m₁ + (mβ : ℚ) ∈ weightFinset (j + (j₀ : ℚ)) then
              if m₂ + (ε : ℚ) ∈ weightFinset (j + (j₀ : ℚ)) then
                principalWignerBasis δ lam (j + (j₀ : ℚ)) (n + (s : ℚ)) (m₁ + (mβ : ℚ))
                  (m₂ + (ε : ℚ))
              else 0
            else 0
          else 0))).1 g =
      ∑ ε ∈ ({-1, 1} : Finset ℤ),
        (cgVjV1 j m₁ j₀ mβ : ℂ) * (gkCoeffC j j₀ : ℂ) * (gkCoeffQ j m₂ j₀ ε : ℂ) *
          gkKappa s j₀ ε j n m₂ lam *
          (if 0 ≤ j + (j₀ : ℚ) then
            if m₁ + (mβ : ℚ) ∈ weightFinset (j + (j₀ : ℚ)) then
              if m₂ + (ε : ℚ) ∈ weightFinset (j + (j₀ : ℚ)) then
                (principalWignerBasis δ lam (j + (j₀ : ℚ)) (n + (s : ℚ)) (m₁ + (mβ : ℚ))
                  (m₂ + (ε : ℚ))).1 g
              else 0
            else 0
          else 0) := fun j₀ ↦ by
    rw [principalSeriesSpace_sum_apply]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hj0 : 0 ≤ j + (j₀ : ℚ)
    · by_cases hw1 : m₁ + (mβ : ℚ) ∈ weightFinset (j + (j₀ : ℚ))
      · by_cases hw2 : m₂ + (ε : ℚ) ∈ weightFinset (j + (j₀ : ℚ))
        · simp only [hj0, hw1, hw2, ↓reduceIte]
        · simp only [hj0, hw1, hw2, ↓reduceIte, Submodule.coe_zero, Pi.zero_apply, mul_zero]
      · simp only [hj0, hw1, ↓reduceIte, Submodule.coe_zero, Pi.zero_apply, mul_zero]
    · simp only [hj0, ↓reduceIte, Submodule.coe_zero, Pi.zero_apply, mul_zero]
  simp_rw [hsum_inner] at hval
  exact hval

/-! ### 4. Counterexample to `(\ref{Sp4GKAction})` and Joint Non-Vacuity Witness -/

private lemma sec52_u0_wignerD_1210 :
    wignerD 1 2 1 0 (u2Euler 0 0 (Real.pi / 2) 0) = Real.sqrt 2 / 2 := by
  have hsc12 : IsSpinCharge 1 2 := by simpa using isSpinCharge_intCast 1 2
  have hw0 : IsWeight 1 0 := by simpa using isWeight_intCast (j := 1) (m := 0) ⟨by omega, by omega⟩
  have hw1 : IsWeight 1 1 := by simpa using isWeight_intCast (j := 1) (m := 1) ⟨by omega, by omega⟩
  rw [wignerD_u2Euler hsc12 hw1 hw0]
  have hwc1 : wignerNormC 1 1 = Real.sqrt 2 := by rw [wignerNormC_def]; norm_num
  have hwc0 : wignerNormC 1 0 = 1 := by rw [wignerNormC_def]; norm_num
  have hwf1 : (1 : ℚ) ∈ weightFinset 1 := (mem_weightFinset_iff ⟨2, by norm_num⟩).mpr hw1
  have hwf0 : (0 : ℚ) ∈ weightFinset 1 := (mem_weightFinset_iff ⟨2, by norm_num⟩).mpr hw0
  rw [wignerSmallD_def, ite_true_eq ⟨by norm_num, by norm_num, hwf1, hwf0⟩, hwc1, hwc0]
  have hlo : Int.toNat ⌊(1 : ℚ) - 0⌋ = 1 := by norm_num
  have hhi : min 1 (Int.toNat ⌊(1 : ℚ) + 1⌋) = 1 := by norm_num
  have he1 : Int.toNat (⌊(0 : ℚ) - 1⌋ + ((1 : ℕ) : ℤ)) = 0 := by norm_num
  have hs1 : Int.toNat (⌊(0 : ℚ) - 1⌋ + 2 * ((1 : ℕ) : ℤ)) = 1 := by norm_num
  have hc0 : Int.toNat ⌊2 * (1 : ℚ) + 1 - 0⌋ = 3 := by norm_num
  have hj1 : Int.toNat ⌊(1 : ℚ) + 1⌋ = 2 := by norm_num
  dsimp only
  rw [hlo, hhi, Finset.Icc_self, Finset.sum_singleton, he1, hs1, hc0, hj1]
  norm_num [Nat.factorial]
  rw [show (Complex.ofReal Real.pi / 2 / 2 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring]
  have hc4 : (Complex.cos ((Real.pi / 4 : ℝ) : ℂ)) = (Real.sqrt 2 / 2 : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_four]; push_cast; rfl
  have hs4 : (Complex.sin ((Real.pi / 4 : ℝ) : ℂ)) = (Real.sqrt 2 / 2 : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_four]; push_cast; rfl
  rw [hc4, hs4]
  have hsqc : (Real.sqrt 2 : ℂ) ^ 3 = 2 * (Real.sqrt 2 : ℂ) := by
    exact_mod_cast (by
      have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc Real.sqrt 2 ^ 3 = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt 2 := by ring
        _ = 2 * Real.sqrt 2 := by rw [this])
  ring_nf; rw [hsqc]; ring

private lemma sec52_u0_wignerD_2210 :
    wignerD 2 2 1 0 (u2Euler 0 0 (Real.pi / 2) 0) = 0 := by
  have hsc22 : IsSpinCharge 2 2 := by simpa using isSpinCharge_intCast 2 2
  have hw20 : IsWeight 2 0 := by
    simpa using isWeight_intCast (j := 2) (m := 0) ⟨by omega, by omega⟩
  have hw21 : IsWeight 2 1 := by
    simpa using isWeight_intCast (j := 2) (m := 1) ⟨by omega, by omega⟩
  rw [wignerD_u2Euler hsc22 hw21 hw20]
  have hwc1 : wignerNormC 2 1 = Real.sqrt 6 := by rw [wignerNormC_def]; norm_num
  have hwc0 : wignerNormC 2 0 = 2 := by
    rw [wignerNormC_def]; norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hwf1 : (1 : ℚ) ∈ weightFinset 2 := (mem_weightFinset_iff ⟨4, by norm_num⟩).mpr hw21
  have hwf0 : (0 : ℚ) ∈ weightFinset 2 := (mem_weightFinset_iff ⟨4, by norm_num⟩).mpr hw20
  rw [wignerSmallD_def, ite_true_eq ⟨by norm_num, by norm_num, hwf1, hwf0⟩, hwc1, hwc0]
  have hlo : Int.toNat ⌊(1 : ℚ) - 0⌋ = 1 := by norm_num
  have hhi : min (Int.toNat ⌊(2 : ℚ) - 0⌋) (Int.toNat ⌊(2 : ℚ) + 1⌋) = 2 := by norm_num
  dsimp only
  rw [hlo, hhi, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
  have he11 : Int.toNat (⌊(0 : ℚ) - 1⌋ + ((1 : ℕ) : ℤ)) = 0 := by norm_num
  have he12 : Int.toNat (⌊(0 : ℚ) - 1⌋ + ((2 : ℕ) : ℤ)) = 1 := by norm_num
  have hs11 : Int.toNat (⌊(0 : ℚ) - 1⌋ + 2 * ((1 : ℕ) : ℤ)) = 1 := by norm_num
  have hs12 : Int.toNat (⌊(0 : ℚ) - 1⌋ + 2 * ((2 : ℕ) : ℤ)) = 3 := by norm_num
  have hc0 : Int.toNat ⌊2 * (2 : ℚ) + 1 - 0⌋ = 5 := by norm_num
  have hj1 : Int.toNat ⌊(2 : ℚ) + 1⌋ = 3 := by norm_num
  have hj0 : Int.toNat ⌊(2 : ℚ) - 0⌋ = 2 := by norm_num
  rw [he11, he12, hs11, hs12, hc0, hj1, hj0]
  norm_num [Nat.factorial]
  rw [show (Complex.ofReal Real.pi / 2 / 2 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring]
  have hc4 : (Complex.cos ((Real.pi / 4 : ℝ) : ℂ)) = (Real.sqrt 2 / 2 : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_four]; push_cast; rfl
  have hs4 : (Complex.sin ((Real.pi / 4 : ℝ) : ℂ)) = (Real.sqrt 2 / 2 : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_four]; push_cast; rfl
  rw [hc4, hs4]; ring

private lemma sec52_u0_wignerD_2212 :
    wignerD 2 2 1 2 (u2Euler 0 0 (Real.pi / 2) 0) = -1 / 2 := by
  have hsc22 : IsSpinCharge 2 2 := by simpa using isSpinCharge_intCast 2 2
  have hw21 : IsWeight 2 1 := by
    simpa using isWeight_intCast (j := 2) (m := 1) ⟨by omega, by omega⟩
  have hw22 : IsWeight 2 2 := by
    simpa using isWeight_intCast (j := 2) (m := 2) ⟨by omega, by omega⟩
  rw [wignerD_u2Euler hsc22 hw21 hw22]
  have hwc1 : wignerNormC 2 1 = Real.sqrt 6 := by rw [wignerNormC_def]; norm_num
  have hwc2 : wignerNormC 2 2 = 2 * Real.sqrt 6 := by
    rw [wignerNormC_def]; norm_num
    have : Real.sqrt 24 = Real.sqrt (2 ^ 2 * 6) := by norm_num
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hwf1 : (1 : ℚ) ∈ weightFinset 2 := (mem_weightFinset_iff ⟨4, by norm_num⟩).mpr hw21
  have hwf2 : (2 : ℚ) ∈ weightFinset 2 := (mem_weightFinset_iff ⟨4, by norm_num⟩).mpr hw22
  rw [wignerSmallD_def, ite_true_eq ⟨by norm_num, by norm_num, hwf1, hwf2⟩, hwc1, hwc2]
  have hlo : Int.toNat ⌊(1 : ℚ) - 2⌋ = 0 := by norm_num
  have hhi : min (Int.toNat ⌊(2 : ℚ) - 2⌋) (Int.toNat ⌊(2 : ℚ) + 1⌋) = 0 := by norm_num
  dsimp only
  rw [hlo, hhi, Finset.Icc_self, Finset.sum_singleton]
  have he1 : Int.toNat (⌊(2 : ℚ) - 1⌋ + ((0 : ℕ) : ℤ)) = 1 := by norm_num
  have hs1 : Int.toNat (⌊(2 : ℚ) - 1⌋ + 2 * ((0 : ℕ) : ℤ)) = 1 := by norm_num
  have hc0 : Int.toNat ⌊2 * (2 : ℚ) + 1 - 2⌋ = 3 := by norm_num
  have hj1 : Int.toNat ⌊(2 : ℚ) + 1⌋ = 3 := by norm_num
  have hj2 : Int.toNat ⌊(2 : ℚ) - 2⌋ = 0 := by norm_num
  rw [he1, hs1, hc0, hj1, hj2]
  have hneg1 : (-1 : ℝ) ^ (1 : ℕ) = -1 := by ring
  rw [hneg1, show (3 - 0)! * 0! * 1! * (0 - 0)! = 6 by decide]
  norm_num only [mul_zero, add_zero, zero_add, sub_zero, mul_one, one_mul, pow_one]
  rw [show (I * 2 * (0 : ℝ) : ℂ) = 0 by simp, show (I * ((0 : ℝ) + 2 * (0 : ℝ)) : ℂ) = 0 by simp,
    Complex.exp_zero, mul_one, mul_one]
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hsq6c : (Real.sqrt 6 : ℂ) * (Real.sqrt 6 : ℂ) = 6 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  have hsq2c : (Real.sqrt 2 : ℂ) ^ 4 = 4 := by
    exact_mod_cast (by
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 * Real.sqrt 2) ^ 2 := by ring
        _ = 4 := by rw [hsq2]; norm_num : Real.sqrt 2 ^ 4 = 4)
  push_cast
  calc (Real.sqrt 6 : ℂ) * (2 * (Real.sqrt 6 : ℂ)) *
        ((-(1 / 6 : ℂ)) * (Real.sqrt 2 / 2 : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ 3)
      = -((Real.sqrt 6 * Real.sqrt 6 : ℂ) * (Real.sqrt 2 : ℂ) ^ 4 * (1 / 48)) := by ring
    _ = -(1 / 2 : ℂ) := by rw [hsq6c, hsq2c]; norm_num

private lemma sec52_u0_sum_split (f : ℤ → ℤ → ℂ) :
    (∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ), ∑ ε ∈ ({-1, 1} : Finset ℤ), f j₀ ε) =
      (f (-1) (-1) + f (-1) 1) + (f 0 (-1) + f 0 1) + (f 1 (-1) + f 1 1) := by
  rw [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
    Finset.sum_pair (by decide : (0 : ℤ) ≠ 1), Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1),
    Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1), Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1)]
  ring

private lemma sec52_u0_eval_setup :
    let δ : ZMod 2 × ZMod 2 := (0, 0)
    let lam : ℂ × ℂ := (4, 1)
    let u0 := u2Euler 0 0 (Real.pi / 2) 0
    IsSpinCharge 1 1 ∧ IsWeight 1 1 ∧ (1 : ℚ) ∈ admissibleM 1 1 δ ∧
      (∀ j₀ ∈ ({-1, 0, 1} : Finset ℤ), ∀ ε ∈ ({-1, 1} : Finset ℤ),
        (if 0 ≤ (1 : ℚ) + (j₀ : ℚ) then
          if ((1 : ℚ) + ((0 : ℤ) : ℚ)) ∈ weightFinset ((1 : ℚ) + (j₀ : ℚ)) then
            if ((1 : ℚ) + (ε : ℚ)) ∈ weightFinset ((1 : ℚ) + (j₀ : ℚ)) then
              (principalWignerBasis δ lam ((1 : ℚ) + (j₀ : ℚ)) ((1 : ℚ) + (1 : ℤ))
                ((1 : ℚ) + ((0 : ℤ) : ℚ)) ((1 : ℚ) + (ε : ℚ))).1 (embedK u0)
            else 0
          else 0
        else 0) =
          if j₀ = 0 ∧ ε = -1 then Real.sqrt 2 / 2
          else if j₀ = 1 ∧ ε = 1 then -1 / 2
          else 0) ∧
      cgVjV1 1 1 0 0 = 1 / Real.sqrt 2 ∧
      cgVjV1 1 1 1 0 = 1 / Real.sqrt 2 := by
  have hsc : IsSpinCharge 1 1 := by simpa using isSpinCharge_intCast 1 1
  have hsc12 : IsSpinCharge 1 2 := by simpa using isSpinCharge_intCast 1 2
  have hsc22 : IsSpinCharge 2 2 := by simpa using isSpinCharge_intCast 2 2
  have hw0 : IsWeight 1 0 := by simpa using isWeight_intCast (j := 1) (m := 0) ⟨by omega, by omega⟩
  have hw1 : IsWeight 1 1 := by simpa using isWeight_intCast (j := 1) (m := 1) ⟨by omega, by omega⟩
  have hw20 : IsWeight 2 0 := by
    simpa using isWeight_intCast (j := 2) (m := 0) ⟨by omega, by omega⟩
  have hw21 : IsWeight 2 1 := by
    simpa using isWeight_intCast (j := 2) (m := 1) ⟨by omega, by omega⟩
  have hw22 : IsWeight 2 2 := by
    simpa using isWeight_intCast (j := 2) (m := 2) ⟨by omega, by omega⟩
  have hwf1 : (1 : ℚ) ∈ weightFinset 1 := (mem_weightFinset_iff ⟨2, by norm_num⟩).mpr hw1
  have hwf0 : (0 : ℚ) ∈ weightFinset 1 := (mem_weightFinset_iff ⟨2, by norm_num⟩).mpr hw0
  have hwf21 : (1 : ℚ) ∈ weightFinset 2 := (mem_weightFinset_iff ⟨4, by norm_num⟩).mpr hw21
  have hwf20 : (0 : ℚ) ∈ weightFinset 2 := (mem_weightFinset_iff ⟨4, by norm_num⟩).mpr hw20
  have hwf22 : (2 : ℚ) ∈ weightFinset 2 := (mem_weightFinset_iff ⟨4, by norm_num⟩).mpr hw22
  have hm1 : (1 : ℚ) ∈ admissibleM 1 1 (0, 0) :=
    mem_admissibleM_iff.mpr ⟨hwf1,
      by rw [show (1 : ℚ) - 1 = ((0 : ℤ) : ℚ) by norm_num, Int.floor_intCast]; decide,
      by rw [show (1 : ℚ) + 1 = ((2 : ℤ) : ℚ) by norm_num, Int.floor_intCast]; decide⟩
  have hm0_12 : (0 : ℚ) ∈ admissibleM 1 2 (0, 0) :=
    mem_admissibleM_iff.mpr ⟨hwf0,
      by rw [show (2 : ℚ) - 0 = ((2 : ℤ) : ℚ) by norm_num, Int.floor_intCast]; decide,
      by rw [show (2 : ℚ) + 0 = ((2 : ℤ) : ℚ) by norm_num, Int.floor_intCast]; decide⟩
  have hm0_22 : (0 : ℚ) ∈ admissibleM 2 2 (0, 0) :=
    mem_admissibleM_iff.mpr ⟨hwf20,
      by rw [show (2 : ℚ) - 0 = ((2 : ℤ) : ℚ) by norm_num, Int.floor_intCast]; decide,
      by rw [show (2 : ℚ) + 0 = ((2 : ℤ) : ℚ) by norm_num, Int.floor_intCast]; decide⟩
  have hm2_22 : (2 : ℚ) ∈ admissibleM 2 2 (0, 0) :=
    mem_admissibleM_iff.mpr ⟨hwf22,
      by rw [show (2 : ℚ) - 2 = ((0 : ℤ) : ℚ) by norm_num, Int.floor_intCast]; decide,
      by rw [show (2 : ℚ) + 2 = ((4 : ℤ) : ℚ) by norm_num, Int.floor_intCast]; decide⟩
  have hcg00 : cgVjV1 1 1 0 0 = 1 / Real.sqrt 2 := by
    have hc : 0 ≤ (1 : ℚ) ∧ (2 * (1 : ℚ)).den = 1 ∧ (1 : ℚ) ∈ weightFinset 1 ∧
        ((0 : ℤ) = -1 ∨ (0 : ℤ) = 0 ∨ (0 : ℤ) = 1) ∧
        ((0 : ℤ) = -1 ∨ (0 : ℤ) = 0 ∨ (0 : ℤ) = 1) ∧ |(1 : ℚ) - 1| ≤ 1 + ((0 : ℤ) : ℚ) ∧
        ((1 : ℚ) + ((0 : ℤ) : ℚ)) ∈ weightFinset (1 + ((0 : ℤ) : ℚ)) :=
      ⟨by norm_num, by norm_num, hwf1, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), by norm_num,
        by simpa using hwf1⟩
    rw [cgVjV1_def, ite_true_eq hc]; norm_num
  have hcg10 : cgVjV1 1 1 1 0 = 1 / Real.sqrt 2 := by
    have hc : 0 ≤ (1 : ℚ) ∧ (2 * (1 : ℚ)).den = 1 ∧ (1 : ℚ) ∈ weightFinset 1 ∧
        ((1 : ℤ) = -1 ∨ (1 : ℤ) = 0 ∨ (1 : ℤ) = 1) ∧
        ((0 : ℤ) = -1 ∨ (0 : ℤ) = 0 ∨ (0 : ℤ) = 1) ∧ |(1 : ℚ) - 1| ≤ 1 + ((1 : ℤ) : ℚ) ∧
        ((1 : ℚ) + ((0 : ℤ) : ℚ)) ∈ weightFinset (1 + ((1 : ℤ) : ℚ)) :=
      ⟨by norm_num, by norm_num, hwf1, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), by norm_num, by
        rw [show (1 : ℚ) + ((1 : ℤ) : ℚ) = 2 by norm_num,
          show (1 : ℚ) + ((0 : ℤ) : ℚ) = 1 by norm_num]; exact hwf21⟩
    rw [cgVjV1_def, ite_true_eq hc]; norm_num
  refine ⟨hsc, hw1, hm1, ?_, hcg00, hcg10⟩
  have hwf_not0 : (1 : ℚ) ∉ weightFinset 0 := fun hmem ↦ by
    obtain ⟨_, hhi, _⟩ := (isWeight_iff _ _).mp ((mem_weightFinset_iff ⟨0, by norm_num⟩).mp hmem)
    norm_num at hhi
  have hwf_not12 : (2 : ℚ) ∉ weightFinset 1 := fun hmem ↦ by
    obtain ⟨_, hhi, _⟩ := (isWeight_iff _ _).mp ((mem_weightFinset_iff ⟨2, by norm_num⟩).mp hmem)
    norm_num at hhi
  intro j₀ hj₀ ε hε
  rcases show j₀ = -1 ∨ j₀ = 0 ∨ j₀ = 1 by simpa using hj₀ with rfl | rfl | rfl <;>
    rcases show ε = -1 ∨ ε = 1 by simpa using hε with rfl | rfl
  · rw [ite_true_eq (by norm_num : 0 ≤ (1 : ℚ) + ((-1 : ℤ) : ℚ)),
      show (1 : ℚ) + ((-1 : ℤ) : ℚ) = 0 by norm_num,
      show (1 : ℚ) + ((0 : ℤ) : ℚ) = 1 by norm_num, ite_false_eq hwf_not0]; simp
  · rw [ite_true_eq (by norm_num : 0 ≤ (1 : ℚ) + ((-1 : ℤ) : ℚ)),
      show (1 : ℚ) + ((-1 : ℤ) : ℚ) = 0 by norm_num,
      show (1 : ℚ) + ((0 : ℤ) : ℚ) = 1 by norm_num, ite_false_eq hwf_not0]; simp
  · rw [ite_true_eq (by norm_num : 0 ≤ (1 : ℚ) + ((0 : ℤ) : ℚ)),
      show (1 : ℚ) + ((0 : ℤ) : ℚ) = 1 by norm_num,
      show (1 : ℚ) + ((1 : ℤ) : ℚ) = 2 by norm_num,
      show (1 : ℚ) + ((-1 : ℤ) : ℚ) = 0 by norm_num, ite_true_eq hwf1, ite_true_eq hwf0]
    simp [principalWignerBasis_embedK (4, 1) hsc12 hw1 hm0_12, sec52_u0_wignerD_1210]
  · rw [ite_true_eq (by norm_num : 0 ≤ (1 : ℚ) + ((0 : ℤ) : ℚ)),
      show (1 : ℚ) + ((0 : ℤ) : ℚ) = 1 by norm_num,
      show (1 : ℚ) + ((1 : ℤ) : ℚ) = 2 by norm_num, ite_true_eq hwf1, ite_false_eq hwf_not12]
    simp
  · rw [ite_true_eq (by norm_num : 0 ≤ (1 : ℚ) + ((1 : ℤ) : ℚ)),
      show (1 : ℚ) + ((1 : ℤ) : ℚ) = 2 by norm_num,
      show (1 : ℚ) + ((0 : ℤ) : ℚ) = 1 by norm_num,
      show (1 : ℚ) + ((-1 : ℤ) : ℚ) = 0 by norm_num, ite_true_eq hwf21, ite_true_eq hwf20]
    simp [principalWignerBasis_embedK (4, 1) hsc22 hw21 hm0_22, sec52_u0_wignerD_2210]
  · rw [ite_true_eq (by norm_num : 0 ≤ (1 : ℚ) + ((1 : ℤ) : ℚ)),
      show (1 : ℚ) + ((1 : ℤ) : ℚ) = 2 by norm_num,
      show (1 : ℚ) + ((0 : ℤ) : ℚ) = 1 by norm_num, ite_true_eq hwf21, ite_true_eq hwf22]
    simp [principalWignerBasis_embedK (4, 1) hsc22 hw21 hm2_22, sec52_u0_wignerD_2212]

private lemma sec52_u0_eval_sum (w : ℤ → ℤ → ℂ) :
    (∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ), ∑ ε ∈ ({-1, 1} : Finset ℤ),
      (cgVjV1 1 1 j₀ 0 : ℂ) * (gkCoeffC 1 j₀ : ℂ) * (gkCoeffQ 1 1 j₀ ε : ℂ) * w j₀ ε *
        (if 0 ≤ (1 : ℚ) + (j₀ : ℚ) then
          if ((1 : ℚ) + ((0 : ℤ) : ℚ)) ∈ weightFinset ((1 : ℚ) + (j₀ : ℚ)) then
            if ((1 : ℚ) + (ε : ℚ)) ∈ weightFinset ((1 : ℚ) + (j₀ : ℚ)) then
              (principalWignerBasis (0, 0) (4, 1) ((1 : ℚ) + (j₀ : ℚ)) ((1 : ℚ) + (1 : ℤ))
                ((1 : ℚ) + ((0 : ℤ) : ℚ)) ((1 : ℚ) + (ε : ℚ))).1
                (embedK (u2Euler 0 0 (Real.pi / 2) 0))
            else 0
          else 0
        else 0)) =
      (1 / 2) * w 0 (-1) - (1 / 2) * w 1 1 := by
  obtain ⟨_, _, _, hbasis, hcg00, hcg10⟩ := sec52_u0_eval_setup
  have h1 : ∀ j₀ ∈ ({-1, 0, 1} : Finset ℤ), ∀ ε ∈ ({-1, 1} : Finset ℤ),
      (cgVjV1 1 1 j₀ 0 : ℂ) * (gkCoeffC 1 j₀ : ℂ) * (gkCoeffQ 1 1 j₀ ε : ℂ) * w j₀ ε *
        (if 0 ≤ (1 : ℚ) + (j₀ : ℚ) then
          if ((1 : ℚ) + ((0 : ℤ) : ℚ)) ∈ weightFinset ((1 : ℚ) + (j₀ : ℚ)) then
            if ((1 : ℚ) + (ε : ℚ)) ∈ weightFinset ((1 : ℚ) + (j₀ : ℚ)) then
              (principalWignerBasis (0, 0) (4, 1) ((1 : ℚ) + (j₀ : ℚ)) ((1 : ℚ) + (1 : ℤ))
                ((1 : ℚ) + ((0 : ℤ) : ℚ)) ((1 : ℚ) + (ε : ℚ))).1
                (embedK (u2Euler 0 0 (Real.pi / 2) 0))
            else 0
          else 0
        else 0) =
      (cgVjV1 1 1 j₀ 0 : ℂ) * (gkCoeffC 1 j₀ : ℂ) * (gkCoeffQ 1 1 j₀ ε : ℂ) * w j₀ ε *
        ((if j₀ = 0 ∧ ε = -1 then Real.sqrt 2 / 2
          else if j₀ = 1 ∧ ε = 1 then -1 / 2 else 0) : ℝ) := fun j₀ hj₀ ε hε ↦ by
    rw [hbasis j₀ hj₀ ε hε]
  rw [Finset.sum_congr rfl fun j₀ hj₀ ↦ Finset.sum_congr rfl (h1 j₀ hj₀),
    sec52_u0_sum_split]
  have hc0 : gkCoeffC 1 0 = (Real.sqrt 2)⁻¹ := by rw [gkCoeffC_def]; norm_num
  have hc1 : gkCoeffC 1 1 = (Real.sqrt 6)⁻¹ := by rw [gkCoeffC_def]; norm_num
  have hq0 : gkCoeffQ 1 1 0 (-1) = Real.sqrt 2 := by rw [gkCoeffQ_def]; norm_num
  have hq1p : gkCoeffQ 1 1 1 1 = Real.sqrt 12 := by rw [gkCoeffQ_def]; norm_num
  have h12 : Real.sqrt 12 = Real.sqrt 2 * Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsq6_ne : (Real.sqrt 6 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  norm_num only [ite_true, ite_false, and_true, and_false, false_and, true_and,
    mul_zero, add_zero, zero_add, Complex.ofReal_zero]
  rw [hcg00, hcg10, hc0, hc1, hq0, hq1p, h12]
  push_cast; field_simp [hsq2_ne, hsq6_ne]; ring

private lemma sec52_u0_dlSp4_1111_val :
    dlSp4 (sp4NoncompactU 1 0) (principalWignerBasis (0, 0) (4, 1) 1 1 1 1).1
        (embedK (u2Euler 0 0 (Real.pi / 2) 0)) =
      -3 * (I / 2) := by
  obtain ⟨hsc, hw1, hm1, _, _, _⟩ := sec52_u0_eval_setup
  rw [dlSp4_sp4NoncompactU_eq (4, 1) hsc hw1 hm1 (Or.inl rfl) (Or.inr (Or.inl rfl)),
    sec52_u0_eval_sum (fun j₀ ε ↦ gkKappa 1 j₀ ε 1 1 1 (4, 1))]
  have hkap0 : gkKappa 1 0 (-1) 1 1 1 (4, 1) = 2 := by rw [gkKappa_def]; norm_num
  have hkap1p : gkKappa 1 1 1 1 1 1 (4, 1) = 8 := by rw [gkKappa_def]; norm_num
  rw [hkap0, hkap1p]; ring

/-- **Counterexample to un-negated `(\ref{Sp4GKAction})` and the $\kappa_+$ table (`Sp4.tex`
lines 985 and 1004–1007)**: at $\delta = (0,0)$, $\lambda = (4,1)$, spin-charge $(j, n) = (1, 1)$,
weights $m_1 = 1, m_2 = 1$, and noncompact root vector $u_{\beta_1+\beta_2}$ ($s = 1, m_\beta = 0$)
evaluated at $\iota_K(u_0)$ with $u_0 = u_2(0, 0, \pi/2, 0)$, the true action equals
$-3\cdot \frac{i}{2}$, whereas the literal expression in `(\ref{Sp4GKAction})` with the
published $\kappa_+$ table evaluates to $+3\cdot \frac{i}{2} \neq -3\cdot \frac{i}{2}$. -/
theorem errata_sec52_gkAction_counterexample :
    let δ : ZMod 2 × ZMod 2 := (0, 0)
    let lam : ℂ × ℂ := (4, 1)
    IsSpinCharge 1 1 ∧ IsWeight 1 1 ∧ (1 : ℚ) ∈ admissibleM 1 1 δ ∧
      dlSp4 (sp4NoncompactU 1 0) (principalWignerBasis δ lam 1 1 1 1).1
        (embedK (u2Euler 0 0 (Real.pi / 2) 0)) ≠
      (I / 2) * ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ), ∑ ε ∈ ({-1, 1} : Finset ℤ),
        (cgVjV1 1 1 j₀ 0 : ℂ) * (gkCoeffC 1 j₀ : ℂ) * (gkCoeffQ 1 1 j₀ ε : ℂ) *
          (match j₀, ε with
           | -1, -1 => 2 + 2 * (1 : ℂ) - 1 - 1 - (lam.2 + 1)
           | -1,  1 => -(1 : ℂ) - 1 - (lam.1 + 2)
           |  0, -1 => 2 - (1 : ℂ) - 1 - (lam.2 + 1)
           |  0,  1 => (1 : ℂ) + 1 + (lam.1 + 2)
           |  1, -1 => -2 * (1 : ℂ) - 1 - 1 - (lam.2 + 1)
           |  1,  1 => -(1 : ℂ) - 1 - (lam.1 + 2)
           |  _,  _ => 0) *
          (if 0 ≤ (1 : ℚ) + (j₀ : ℚ) then
            if ((1 : ℚ) + ((0 : ℤ) : ℚ)) ∈ weightFinset ((1 : ℚ) + (j₀ : ℚ)) then
              if ((1 : ℚ) + (ε : ℚ)) ∈ weightFinset ((1 : ℚ) + (j₀ : ℚ)) then
                (principalWignerBasis δ lam ((1 : ℚ) + (j₀ : ℚ)) ((1 : ℚ) + (1 : ℤ))
                  ((1 : ℚ) + ((0 : ℤ) : ℚ)) ((1 : ℚ) + (ε : ℚ))).1
                  (embedK (u2Euler 0 0 (Real.pi / 2) 0))
              else 0
            else 0
          else 0) := by
  obtain ⟨hsc, hw1, hm1, _, _, _⟩ := sec52_u0_eval_setup
  refine ⟨hsc, hw1, hm1, ?_⟩
  dsimp only
  rw [sec52_u0_dlSp4_1111_val]
  have hrhs := sec52_u0_eval_sum (fun j₀ ε ↦
    match j₀, ε with
    | -1, -1 => 2 + 2 * (1 : ℂ) - 1 - 1 - (1 + 1)
    | -1,  1 => -(1 : ℂ) - 1 - (4 + 2)
    |  0, -1 => 2 - (1 : ℂ) - 1 - (1 + 1)
    |  0,  1 => (1 : ℂ) + 1 + (4 + 2)
    |  1, -1 => -2 * (1 : ℂ) - 1 - 1 - (1 + 1)
    |  1,  1 => -(1 : ℂ) - 1 - (4 + 2)
    |  _,  _ => 0)
  intro h
  have hre := congrArg (fun z : ℂ ↦ (z / (I / 2)).re) (h.trans (congrArg ((I / 2) * ·) hrhs))
  have hi2 : (I / 2 : ℂ) ≠ 0 := div_ne_zero I_ne_zero two_ne_zero
  rw [mul_div_cancel_right₀ _ hi2, mul_div_cancel_left₀ _ hi2] at hre
  norm_num at hre

/-- **Joint intended-domain non-vacuity witness for Section 5.2**: at $\delta = (0,0)$,
$\lambda = (4,1)$, spin-charge $(j, n) = (1, 1)$, weights $m_1 = 1$, $m_2 = 1$, noncompact
root vector $u_{\beta_1+\beta_2}$ ($s = 1, m_\beta = 0$), $W^{(1,1)}_{1,1}$ is nonzero and
$\mathrm{d}l(u_{\beta_1+\beta_2}) W^{(1,1)}_{1,1}(\iota_K(u_0)) \neq 0$ for
$u_0 = u_2(0, 0, \pi/2, 0)$. -/
theorem intendedDomain_sec52_witness :
    let δ : ZMod 2 × ZMod 2 := (0, 0)
    let lam : ℂ × ℂ := (4, 1)
    let u0 := u2Euler 0 0 (Real.pi / 2) 0
    IsSpinCharge 1 1 ∧ IsWeight 1 1 ∧ (1 : ℚ) ∈ admissibleM 1 1 δ ∧
      principalWignerBasis δ lam 1 1 1 1 ≠ 0 ∧
      dlSp4 (sp4NoncompactU 1 0) (principalWignerBasis δ lam 1 1 1 1).1 (embedK u0) ≠ 0 := by
  obtain ⟨hsc, hw1, hm1, _, _, _⟩ := sec52_u0_eval_setup
  have hne0 : principalWignerBasis (0, 0) (4, 1) 1 1 1 1 ≠ 0 := by
    intro h0
    have hev := congrArg (fun f : principalSeriesSpace (0, 0) (4, 1) ↦ f.1 (embedK 1)) h0
    simp only [Submodule.coe_zero, Pi.zero_apply,
      principalWignerBasis_embedK (4, 1) hsc hw1 hm1 1, wignerD_one_apply hsc hw1 hw1,
      ↓reduceIte] at hev
    exact one_ne_zero hev
  refine ⟨hsc, hw1, hm1, hne0, ?_⟩
  rw [sec52_u0_dlSp4_1111_val]
  intro h0
  have hre := congrArg Complex.re (congrArg (· / (I / 2)) h0)
  have hi2 : (I / 2 : ℂ) ≠ 0 := div_ne_zero I_ne_zero two_ne_zero
  rw [mul_div_cancel_right₀ _ hi2, zero_div] at hre
  norm_num at hre

end Papers.arxiv_1909_01510

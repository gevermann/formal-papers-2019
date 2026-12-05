module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Ribault, "The non-rational limit of
   D-series minimal models", arXiv:1909.10784 (v4), https://arxiv.org/abs/1909.10784, DOI:
   https://doi.org/10.21468/SciPostPhysCore.3.1.002. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Set.Basic

import Mathlib.Tactic

/-!
# Virasoro Parametrization, Kac Momenta, and D-Series Minimal Model Spectrums

Formalizes the algebraic spectrum data from Section 2.1 and Section 6 ("Dependence on the central
charge") of Sylvain Ribault, *"The non-rational limit of D-series minimal models"*
(`arXiv:1909.10784v4`, `SciPost Phys. Core 3, 002 (2020)`).

## Main declarations

* `Papers.arxiv_1909_10784.centralCharge`, `centralChargeReal`, `re_centralCharge_lt_13_iff`:
  Virasoro central charge $c(\beta) = 1 - 6(\beta - \beta^{-1})^2$ (Eq. (2.3)), duality
  $c(\beta^{-1}) = c(\beta)$, real range $c \le 1$, and half-plane equivalence
  $\Re c < 13 \iff \Re(\beta^2) > 0$ (Section 6).
* `kacMomentum`, `kacMomentumReal`, `conformalDim`, `conformalDimReal`: Kac momentum
  $P_{\langle r,s\rangle} = \frac{1}{2}(\beta r - s\beta^{-1})$ (Eq. (2.5)), conformal dimension
  $\Delta = \frac{c-1}{24} + P^2$ (Eq. (2.6)), rational periodicity
  $P_{\langle r+q/2,s+p/2\rangle} = P_{\langle r,s\rangle}$ for $\beta^2 = p/q$, and conformal
  spin $\Delta_{\langle -r,s\rangle} - \Delta_{\langle r,s\rangle} = r s$.
* `kacTable`, `dSeriesDiagIndex`, `dSeriesNonDiagIndex`, `limitNonDiagIndex`: shifted Kac table
  $K_{p,q}$ (Eq. (2.8)), D-series diagonal and non-diagonal index sets (Eq. (2.7)), limiting
  non-diagonal index set $2\mathbb{Z} \times (\mathbb{Z} + \frac{1}{2})$ (Eq. (2.11)), lattice
  embedding (Eq. (2.12)), minimum total dimension $\frac{c-1}{12} + \frac{1}{8\beta^2}$
  (`min_totalDim_nonDiag`, `min_totalDim_nonDiag_eq_iff`, Eq. (2.13)), and
  $\beta \leftrightarrow \beta^{-1}$ asymmetry.
* `dSeriesNonDiagIndex_eq_of_odd_even`, `dSeriesDiagIndex_eq_of_odd_even`,
  `printedDiagIndex_disjoint_kacTable`: exact parity characterizations for odd $p$ and even $q$,
  together with a formal check of the printed diagonal-index condition in Eq. (2.28).

## Source correspondence

* Section 2.1, Eqs. (2.3)–(2.13): central charge, Kac momenta, conformal dimensions, shifted Kac
  table, D-series spectrum, and non-diagonal limit lattice.
* Section 2.2 ("The sign problem"), Eq. (2.28): Kac-table diagonal index parity.
* Section 6 ("Dependence on the central charge"): equivalence
  $\{\Re c < 13\} = \{\Re \beta^2 > 0\}$.

## Formalization notes

In Section 2.2 (Eq. (2.28) of `arXiv:1909.10784v4`), the diagonal-sector index set for odd $p$ and
even $q$ is printed with $r \in 2\mathbb{Z} + \frac{1}{2} + \frac{pq}{2}$, which is disjoint from
$K_{p,q}$ (since $r \in \mathbb{Z} + \frac{q}{2} = \mathbb{Z}$ and $\frac{pq}{2} \in \mathbb{Z}$).
The exact condition is $r \in 2\mathbb{Z} + 1 + \frac{pq}{2}$, proved in
`dSeriesDiagIndex_eq_of_odd_even` and witnessed in `printedDiagIndex_disjoint_kacTable`.
-/

@[expose] public section

namespace Papers.arxiv_1909_10784

/-! ### 1. Central charge, Kac momenta, and conformal dimensions -/

/-- Virasoro central charge parametrized by `β : ℂ` (`c = 1 - 6 * (β - β⁻¹)^2`). -/
noncomputable def centralCharge (β : ℂ) : ℂ := 1 - 6 * (β - β⁻¹) ^ 2

/-- Definitional formula for `centralCharge`. -/
theorem centralCharge_def (β : ℂ) : centralCharge β = 1 - 6 * (β - β⁻¹) ^ 2 := rfl

/-- Real Virasoro central charge parametrized by `β : ℝ` (`c = 1 - 6 * (β - β⁻¹)^2`). -/
noncomputable def centralChargeReal (β : ℝ) : ℝ := 1 - 6 * (β - β⁻¹) ^ 2

/-- Definitional formula for `centralChargeReal`. -/
theorem centralChargeReal_def (β : ℝ) : centralChargeReal β = 1 - 6 * (β - β⁻¹) ^ 2 := rfl

/-- Compatibility between `centralChargeReal` and `centralCharge`. -/
@[simp, grind =]
theorem centralChargeReal_ofReal (β : ℝ) :
    (centralChargeReal β : ℂ) = centralCharge (β : ℂ) := by
  simp [centralChargeReal_def, centralCharge_def]

@[simp, grind =]
theorem centralCharge_inv (β : ℂ) : centralCharge β⁻¹ = centralCharge β := by
  simp only [centralCharge_def, inv_inv]
  rw [← neg_sub β β⁻¹, neg_sq]

@[simp, grind =]
theorem centralCharge_neg (β : ℂ) : centralCharge (-β) = centralCharge β := by
  simp only [centralCharge_def, inv_neg]
  rw [show -β - -β⁻¹ = -(β - β⁻¹) by ring, neg_sq]

@[simp, grind =]
theorem centralCharge_one : centralCharge 1 = 1 := by
  simp [centralCharge_def]

@[simp, grind =]
theorem centralChargeReal_inv (β : ℝ) : centralChargeReal β⁻¹ = centralChargeReal β := by
  simp only [centralChargeReal_def, inv_inv]
  rw [← neg_sub β β⁻¹, neg_sq]

@[simp, grind =]
theorem centralChargeReal_one : centralChargeReal 1 = 1 := by
  simp [centralChargeReal_def]

/-- For real `β : ℝ`, the central charge satisfies `centralChargeReal β ≤ 1`. -/
theorem centralChargeReal_le_one (β : ℝ) : centralChargeReal β ≤ 1 := by
  rw [centralChargeReal_def]
  linarith [sq_nonneg (β - β⁻¹)]

/-- For `β : ℝ` with `β ≠ 0`, `centralChargeReal β = 1` if and only if `β = 1 ∨ β = -1`. -/
theorem centralChargeReal_eq_one_iff {β : ℝ} (hβ : β ≠ 0) :
    centralChargeReal β = 1 ↔ β = 1 ∨ β = -1 := by
  rw [centralChargeReal_def]
  constructor
  · intro h
    have hsq : (β - β⁻¹) ^ 2 = 0 := by linarith
    have hsub : β - β⁻¹ = 0 := sq_eq_zero_iff.mp hsq
    have hmul : β ^ 2 = 1 := by
      have h1 : β * (β - β⁻¹) = 0 := by rw [hsub, mul_zero]
      rw [mul_sub, mul_inv_cancel₀ hβ] at h1
      linarith [sq β]
    exact sq_eq_one_iff.mp hmul
  · rintro (rfl | rfl) <;> norm_num

/-- Half-plane equivalence (Section 6, "Dependence on the central charge"): for `β : ℂ` with
`β ≠ 0`, `(centralCharge β).re < 13 ↔ 0 < (β ^ 2).re`. -/
theorem re_centralCharge_lt_13_iff {β : ℂ} (hβ : β ≠ 0) :
    (centralCharge β).re < 13 ↔ 0 < (β ^ 2).re := by
  have hw0 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  have hexp : centralCharge β = 13 - 6 * (β ^ 2 + (β ^ 2)⁻¹) := by
    rw [centralCharge_def]
    field_simp [hβ]
    ring
  have hre_inv : ((β ^ 2)⁻¹).re = (β ^ 2).re / Complex.normSq (β ^ 2) :=
    Complex.inv_re (β ^ 2)
  have hre : (centralCharge β).re =
      13 - 6 * ((β ^ 2).re * (1 + (Complex.normSq (β ^ 2))⁻¹)) := by
    rw [hexp, Complex.sub_re, Complex.mul_re, Complex.add_re, hre_inv]
    norm_num
    ring
  have hfac : 0 < 1 + (Complex.normSq (β ^ 2))⁻¹ :=
    add_pos_of_pos_of_nonneg one_pos (inv_nonneg.mpr (Complex.normSq_nonneg _))
  rw [hre]
  constructor
  · intro hlt
    have hprod : 0 < (β ^ 2).re * (1 + (Complex.normSq (β ^ 2))⁻¹) := by linarith
    exact (mul_pos_iff_of_pos_right hfac).mp hprod
  · intro hpos
    have hprod : 0 < (β ^ 2).re * (1 + (Complex.normSq (β ^ 2))⁻¹) := mul_pos hpos hfac
    linarith

/-- Kac momentum `P_{\langle r, s\rangle}(β) = (β * r - s / β) / 2` on `ℂ`. -/
noncomputable def kacMomentum (β r s : ℂ) : ℂ := (β * r - s / β) / 2

/-- Definitional formula for `kacMomentum`. -/
theorem kacMomentum_def (β r s : ℂ) : kacMomentum β r s = (β * r - s / β) / 2 := rfl

/-- Real Kac momentum `P_{\langle r, s\rangle}(β) = (β * r - s / β) / 2` on `ℝ`. -/
noncomputable def kacMomentumReal (β r s : ℝ) : ℝ := (β * r - s / β) / 2

/-- Definitional formula for `kacMomentumReal`. -/
theorem kacMomentumReal_def (β r s : ℝ) : kacMomentumReal β r s = (β * r - s / β) / 2 := rfl

@[simp, grind =]
theorem kacMomentumReal_ofReal (β r s : ℝ) :
    (kacMomentumReal β r s : ℂ) = kacMomentum (β : ℂ) (r : ℂ) (s : ℂ) := by
  simp [kacMomentumReal_def, kacMomentum_def]

@[simp, grind =]
theorem kacMomentum_neg (β r s : ℂ) :
    kacMomentum β (-r) (-s) = -kacMomentum β r s := by
  simp only [kacMomentum_def]
  ring

@[simp, grind =]
theorem kacMomentumReal_neg (β r s : ℝ) :
    kacMomentumReal β (-r) (-s) = -kacMomentumReal β r s := by
  simp only [kacMomentumReal_def]
  ring

/-- Duality symmetry `P_{\langle -s, -r\rangle}(β⁻¹) = P_{\langle r, s\rangle}(β)`. -/
theorem kacMomentum_inv_neg (β r s : ℂ) :
    kacMomentum β⁻¹ (-s) (-r) = kacMomentum β r s := by
  simp only [kacMomentum_def, div_inv_eq_mul]
  ring

/-- Kac periodicity for rational `β^2 = p / q` (Section 2.1, following Eq. (2.8)):
`P_{\langle r + q / 2, s + p / 2\rangle}(β) = P_{\langle r, s\rangle}(β)`. -/
theorem kacMomentum_shift_rational {β p q : ℂ} (hβ : β ≠ 0) (hq : q ≠ 0)
    (hsq : β ^ 2 = p / q) (r s : ℂ) :
    kacMomentum β (r + q / 2) (s + p / 2) = kacMomentum β r s := by
  have hp : p = β ^ 2 * q := by rw [hsq, div_mul_cancel₀ _ hq]
  rw [kacMomentum_def, kacMomentum_def, hp]
  field_simp [hβ]
  ring

/-- Real Kac periodicity for `β^2 = p / q`. -/
theorem kacMomentumReal_shift_rational {β p q : ℝ} (hβ : β ≠ 0) (hq : q ≠ 0)
    (hsq : β ^ 2 = p / q) (r s : ℝ) :
    kacMomentumReal β (r + q / 2) (s + p / 2) = kacMomentumReal β r s := by
  have hsqC : (β : ℂ) ^ 2 = (p : ℂ) / (q : ℂ) := by
    rw [← Complex.ofReal_pow, hsq, Complex.ofReal_div]
  have hc := kacMomentum_shift_rational (Complex.ofReal_ne_zero.mpr hβ)
    (Complex.ofReal_ne_zero.mpr hq) hsqC (r : ℂ) (s : ℂ)
  apply Complex.ofReal_injective
  simpa [kacMomentumReal_ofReal] using hc

/-- Virasoro conformal dimension `Δ(β, P) = (c(β) - 1) / 24 + P^2` on `ℂ`. -/
noncomputable def conformalDim (β P : ℂ) : ℂ := (centralCharge β - 1) / 24 + P ^ 2

/-- Definitional formula for `conformalDim`. -/
theorem conformalDim_def (β P : ℂ) :
    conformalDim β P = (centralCharge β - 1) / 24 + P ^ 2 := rfl

/-- Real Virasoro conformal dimension `Δ(β, P) = (c(β) - 1) / 24 + P^2` on `ℝ`. -/
noncomputable def conformalDimReal (β P : ℝ) : ℝ := (centralChargeReal β - 1) / 24 + P ^ 2

/-- Definitional formula for `conformalDimReal`. -/
theorem conformalDimReal_def (β P : ℝ) :
    conformalDimReal β P = (centralChargeReal β - 1) / 24 + P ^ 2 := rfl

@[simp, grind =]
theorem conformalDimReal_ofReal (β P : ℝ) :
    (conformalDimReal β P : ℂ) = conformalDim (β : ℂ) (P : ℂ) := by
  simp [conformalDimReal_def, conformalDim_def]

@[simp, grind =]
theorem conformalDim_neg (β P : ℂ) : conformalDim β (-P) = conformalDim β P := by
  simp [conformalDim_def]

@[simp, grind =]
theorem conformalDimReal_neg (β P : ℝ) : conformalDimReal β (-P) = conformalDimReal β P := by
  simp [conformalDimReal_def]

/-- Conformal spin identity (Section 2.1, following Eq. (2.9)): for `β ≠ 0`,
`Δ(β, P_{\langle -r, s\rangle}) - Δ(β, P_{\langle r, s\rangle}) = r * s`. -/
theorem conformalDim_kacMomentum_sub {β : ℂ} (hβ : β ≠ 0) (r s : ℂ) :
    conformalDim β (kacMomentum β (-r) s) - conformalDim β (kacMomentum β r s) = r * s := by
  rw [conformalDim_def, conformalDim_def, kacMomentum_def, kacMomentum_def]
  field_simp [hβ]
  ring

/-- Real conformal spin identity `Δ_{\langle -r, s\rangle} - Δ_{\langle r, s\rangle} = r * s`. -/
theorem conformalDimReal_kacMomentum_sub {β : ℝ} (hβ : β ≠ 0) (r s : ℝ) :
    conformalDimReal β (kacMomentumReal β (-r) s) -
      conformalDimReal β (kacMomentumReal β r s) = r * s := by
  have hc := conformalDim_kacMomentum_sub (Complex.ofReal_ne_zero.mpr hβ) (r : ℂ) (s : ℂ)
  rw [← Complex.ofReal_neg, ← kacMomentumReal_ofReal, ← kacMomentumReal_ofReal,
    ← conformalDimReal_ofReal, ← conformalDimReal_ofReal, ← Complex.ofReal_sub,
    ← Complex.ofReal_mul] at hc
  exact Complex.ofReal_injective hc

/-- Total conformal dimension identity (Eq. (2.13)):
`Δ_{\langle r, s\rangle} + Δ_{\langle -r, s\rangle} = (c - 1)/12 + (β^2 r^2 + β^{-2} s^2)/2`. -/
theorem conformalDim_kacMomentum_add {β : ℂ} (hβ : β ≠ 0) (r s : ℂ) :
    conformalDim β (kacMomentum β r s) + conformalDim β (kacMomentum β (-r) s) =
      (centralCharge β - 1) / 12 + (β ^ 2 * r ^ 2 + β⁻¹ ^ 2 * s ^ 2) / 2 := by
  rw [conformalDim_def, conformalDim_def, kacMomentum_def, kacMomentum_def]
  field_simp [hβ]
  ring

/-- Real total conformal dimension identity (Eq. (2.13)). -/
theorem conformalDimReal_kacMomentum_add {β : ℝ} (hβ : β ≠ 0) (r s : ℝ) :
    conformalDimReal β (kacMomentumReal β r s) +
      conformalDimReal β (kacMomentumReal β (-r) s) =
      (centralChargeReal β - 1) / 12 + (β ^ 2 * r ^ 2 + β⁻¹ ^ 2 * s ^ 2) / 2 := by
  have hc := conformalDim_kacMomentum_add (Complex.ofReal_ne_zero.mpr hβ) (r : ℂ) (s : ℂ)
  rw [← Complex.ofReal_neg, ← kacMomentumReal_ofReal, ← kacMomentumReal_ofReal,
    ← conformalDimReal_ofReal, ← conformalDimReal_ofReal, ← centralChargeReal_ofReal,
    ← Complex.ofReal_add] at hc
  exact Complex.ofReal_injective (by simpa using hc)

/-! ### 2. Shifted Kac table, D-series spectrum indices, and non-diagonal limit lattice -/

/-- Shifted Kac table `K_{p,q}` (Eq. (2.8)). -/
def kacTable (p q : ℕ) : Set (ℝ × ℝ) :=
  {x | (∃ k : ℤ, x.1 = k + (q : ℝ) / 2) ∧ -(q : ℝ) / 2 < x.1 ∧ x.1 < (q : ℝ) / 2 ∧
    (∃ l : ℤ, x.2 = l + (p : ℝ) / 2) ∧ -(p : ℝ) / 2 < x.2 ∧ x.2 < (p : ℝ) / 2}

/-- Diagonal sector index set in `K_{p,q}` (Eq. (2.7), first summand). -/
def dSeriesDiagIndex (p q : ℕ) : Set (ℝ × ℝ) :=
  {x ∈ kacTable p q | ∃ k : ℤ, x.1 * x.2 = k + 1 / 2 + (p * q : ℝ) / 4}

/-- Non-diagonal sector index set in `K_{p,q}` (Eq. (2.7), second summand). -/
def dSeriesNonDiagIndex (p q : ℕ) : Set (ℝ × ℝ) :=
  {x ∈ kacTable p q | ∃ k : ℤ, x.1 * x.2 = k}

/-- Limiting non-diagonal Kac index set `2ℤ × (ℤ + 1/2)` (Eq. (2.11)). -/
def limitNonDiagIndex : Set (ℝ × ℝ) :=
  {x | (∃ m : ℤ, x.1 = 2 * m) ∧ (∃ n : ℤ, x.2 = n + 1 / 2)}

theorem mem_kacTable_iff (p q : ℕ) (x : ℝ × ℝ) :
    x ∈ kacTable p q ↔
      (∃ k : ℤ, x.1 = k + (q : ℝ) / 2) ∧ -(q : ℝ) / 2 < x.1 ∧ x.1 < (q : ℝ) / 2 ∧
        (∃ l : ℤ, x.2 = l + (p : ℝ) / 2) ∧ -(p : ℝ) / 2 < x.2 ∧ x.2 < (p : ℝ) / 2 :=
  Iff.rfl

theorem mem_limitNonDiagIndex_iff (x : ℝ × ℝ) :
    x ∈ limitNonDiagIndex ↔ (∃ m : ℤ, x.1 = 2 * m) ∧ (∃ n : ℤ, x.2 = n + 1 / 2) :=
  Iff.rfl

/-- Non-diagonal momentum-pair rectangular lattice parametrization (Eq. (2.12)):
for `r = 2m` and `s = n + 1/2`,
`(P_{\langle r, s\rangle}, P_{\langle -r, s\rangle}) =
β * m * (1, -1) + (2 * β)⁻¹ * (-n) * (1, 1) - (4 * β)⁻¹ * (1, 1)`. -/
theorem nonDiagMomentumPair_lattice_eq {β : ℝ} (hβ : β ≠ 0) (m n : ℤ) :
    let r : ℝ := 2 * m
    let s : ℝ := n + 1 / 2
    (kacMomentumReal β r s, kacMomentumReal β (-r) s) =
      (β * m + (2 * β)⁻¹ * (-n - 1) + (4 * β)⁻¹,
       -(β * m) + (2 * β)⁻¹ * (-n - 1) + (4 * β)⁻¹) := by
  dsimp only
  rw [kacMomentumReal_def, kacMomentumReal_def]
  ext <;> dsimp only <;> field_simp [hβ] <;> ring

/-- Non-diagonal minimum total conformal dimension (Section 2.1, following Eq. (2.13)): for `β > 0`
and every `(r, s) ∈ limitNonDiagIndex`, the total dimension is at least
`2 * Δ_{\langle 0, 1/2\rangle} = (c - 1)/12 + 1 / (8 * β^2)`. -/
theorem min_totalDim_nonDiag {β : ℝ} (hβ : 0 < β) {x : ℝ × ℝ} (hx : x ∈ limitNonDiagIndex) :
    (centralChargeReal β - 1) / 12 + 1 / (8 * β ^ 2) ≤
      conformalDimReal β (kacMomentumReal β x.1 x.2) +
        conformalDimReal β (kacMomentumReal β (-x.1) x.2) := by
  rcases hx with ⟨⟨m, hr⟩, ⟨n, hs⟩⟩
  rw [conformalDimReal_kacMomentum_add hβ.ne', hr, hs]
  have hr2 : 0 ≤ β ^ 2 * ((2 : ℝ) * m) ^ 2 := by positivity
  have hs_abs : (1 / 4 : ℝ) ≤ ((n : ℝ) + 1 / 2) ^ 2 := by
    have h2n : (1 : ℤ) ≤ |2 * n + 1| := by
      have hne : (2 * n + 1 : ℤ) ≠ 0 := by omega
      exact Int.one_le_abs hne
    have h2nR : (1 : ℝ) ≤ |(2 * (n : ℝ) + 1)| := by exact_mod_cast h2n
    have hsq : (1 : ℝ) ≤ (2 * (n : ℝ) + 1) ^ 2 := by
      nlinarith [sq_abs (2 * (n : ℝ) + 1)]
    linarith
  have hterm : 1 / (8 * β ^ 2) ≤ (β ^ 2 * ((2 : ℝ) * m) ^ 2 +
      β⁻¹ ^ 2 * ((n : ℝ) + 1 / 2) ^ 2) / 2 := by
    have hbi : 1 / (4 * β ^ 2) ≤ β⁻¹ ^ 2 * ((n : ℝ) + 1 / 2) ^ 2 := by
      rw [show 1 / (4 * β ^ 2) = β⁻¹ ^ 2 * (1 / 4 : ℝ) by field_simp [hβ.ne']]
      exact mul_le_mul_of_nonneg_left hs_abs (sq_nonneg _)
    have h18 : (1 : ℝ) / (8 * β ^ 2) = (1 / (4 * β ^ 2)) / 2 := by ring
    linarith
  linarith

/-- Equality characterization for `min_totalDim_nonDiag` (Section 2.1, following Eq. (2.13)):
for `β > 0` and `x ∈ limitNonDiagIndex`, the minimal total dimension is attained iff
`x.1 = 0 ∧ (x.2 = 1 / 2 ∨ x.2 = -1 / 2)`. -/
theorem min_totalDim_nonDiag_eq_iff {β : ℝ} (hβ : 0 < β) {x : ℝ × ℝ}
    (hx : x ∈ limitNonDiagIndex) :
    conformalDimReal β (kacMomentumReal β x.1 x.2) +
        conformalDimReal β (kacMomentumReal β (-x.1) x.2) =
      (centralChargeReal β - 1) / 12 + 1 / (8 * β ^ 2) ↔
      x.1 = 0 ∧ (x.2 = 1 / 2 ∨ x.2 = -1 / 2) := by
  rcases hx with ⟨⟨m, hr⟩, ⟨n, hs⟩⟩
  rw [conformalDimReal_kacMomentum_add hβ.ne', hr, hs]
  constructor
  · intro heq
    have h18 : 1 / (8 * β ^ 2) = (β⁻¹ ^ 2 * (1 / 4 : ℝ)) / 2 := by
      field_simp [hβ.ne']; ring
    have hdiff : β ^ 2 * ((2 : ℝ) * m) ^ 2 + β⁻¹ ^ 2 * (((n : ℝ) + 1 / 2) ^ 2 - 1 / 4) = 0 := by
      linarith
    have hnn1 : 0 ≤ β ^ 2 * ((2 : ℝ) * m) ^ 2 := by positivity
    have hsq_ge : (1 / 4 : ℝ) ≤ ((n : ℝ) + 1 / 2) ^ 2 := by
      have h2n : (1 : ℤ) ≤ |2 * n + 1| := Int.one_le_abs (by omega)
      have h2nR : (1 : ℝ) ≤ |(2 * (n : ℝ) + 1)| := by exact_mod_cast h2n
      nlinarith [sq_abs (2 * (n : ℝ) + 1)]
    have hnn2 : 0 ≤ β⁻¹ ^ 2 * (((n : ℝ) + 1 / 2) ^ 2 - 1 / 4) := by
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hsq_ge)
    have hz1 : β ^ 2 * ((2 : ℝ) * m) ^ 2 = 0 := by linarith
    have hz2 : β⁻¹ ^ 2 * (((n : ℝ) + 1 / 2) ^ 2 - 1 / 4) = 0 := by linarith
    have hm0 : ((2 : ℝ) * m) ^ 2 = 0 :=
      (mul_eq_zero.mp hz1).resolve_left (pow_ne_zero 2 hβ.ne')
    have hs0 : ((n : ℝ) + 1 / 2) ^ 2 - 1 / 4 = 0 :=
      (mul_eq_zero.mp hz2).resolve_left (pow_ne_zero 2 (inv_ne_zero hβ.ne'))
    have hs_pm : (n : ℝ) + 1 / 2 = 1 / 2 ∨ (n : ℝ) + 1 / 2 = -1 / 2 := by
      have : ((n : ℝ) + 1 / 2 - 1 / 2) * ((n : ℝ) + 1 / 2 + 1 / 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    exact ⟨by nlinarith [hm0], hs_pm⟩
  · rintro ⟨hr0, hs_pm⟩
    have hm0 : (2 : ℝ) * (m : ℝ) = 0 := hr0
    rw [hm0]
    rcases hs_pm with hs1 | hs2
    · rw [hs1]; field_simp [hβ.ne']; ring
    · rw [hs2]; field_simp [hβ.ne']; ring

/-- Minimum total dimension in the non-diagonal sector (`2 * Δ_{\langle 0, 1/2\rangle}`)
equals `(centralChargeReal β - 1) / 12 + 1 / (8 * β^2)`. -/
theorem totalDim_zero_half_eq {β : ℝ} (hβ : β ≠ 0) :
    conformalDimReal β (kacMomentumReal β 0 (1 / 2)) +
        conformalDimReal β (kacMomentumReal β (-0) (1 / 2)) =
      (centralChargeReal β - 1) / 12 + 1 / (8 * β ^ 2) := by
  rw [conformalDimReal_kacMomentum_add hβ]
  field_simp [hβ]
  ring

/-- Breaking of `β ↔ β⁻¹` symmetry (Section 2.1, following Eq. (2.13)): for `0 < β`, the minimal
non-diagonal total dimension at `β` agrees with that at `β⁻¹` if and only if `β = 1`. -/
theorem min_totalDim_nonDiag_inv_eq_iff {β : ℝ} (hβ : 0 < β) :
    ((centralChargeReal β - 1) / 12 + 1 / (8 * β ^ 2) =
      (centralChargeReal β⁻¹ - 1) / 12 + 1 / (8 * (β⁻¹) ^ 2)) ↔ β = 1 := by
  rw [centralChargeReal_inv]
  constructor
  · intro h
    have hinv : 1 / (8 * β ^ 2) = 1 / (8 * (β⁻¹) ^ 2) := by linarith
    have hden : 8 * β ^ 2 = 8 * (β⁻¹) ^ 2 :=
      inv_injective (by simpa [one_div] using hinv)
    have hden2 : β ^ 2 = (β⁻¹) ^ 2 := by linarith
    have h4 : β ^ 4 = 1 := by
      calc β ^ 4 = β ^ 2 * β ^ 2 := by ring
        _ = (β⁻¹) ^ 2 * β ^ 2 := by rw [hden2]
        _ = (β⁻¹ * β) ^ 2 := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hβ.ne', one_pow]
    have h2 : β ^ 2 = 1 := by nlinarith [sq_nonneg (β ^ 2 - 1), show β ^ 4 = (β ^ 2) ^ 2 by ring]
    nlinarith [sq_nonneg (β - 1)]
  · rintro rfl
    norm_num

/-! ### 3. Parity characterizations for odd `p` and even `q` (Eq. (2.28)) -/

private theorem int_add_half_eq_int_iff (a b : ℤ) : (a : ℝ) + 1 / 2 = (b : ℝ) ↔ False := by
  constructor <;> intro h
  · have h2 : 2 * (a : ℝ) + 1 = 2 * (b : ℝ) := by linarith
    have h2z : 2 * a + 1 = 2 * b := by exact_mod_cast h2
    omega
  · exact h.elim

private theorem even_q_mem_half_add_int {q : ℕ} (hq : Even q) {x : ℝ} :
    (∃ k : ℤ, x = k + (q : ℝ) / 2) ↔ ∃ r : ℤ, x = r := by
  rcases hq with ⟨k₀, rfl⟩
  have hq2 : ((k₀ + k₀ : ℕ) : ℝ) / 2 = (k₀ : ℝ) := by push_cast; ring
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k + k₀, by rw [hq2]; push_cast; ring⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r - k₀, by rw [hq2]; push_cast; ring⟩

private theorem odd_p_mem_half_add_int {p : ℕ} (hp : Odd p) {y : ℝ} :
    (∃ l : ℤ, y = l + (p : ℝ) / 2) ↔ ∃ s : ℤ, y = s + 1 / 2 := by
  rcases hp with ⟨m₀, rfl⟩
  have hp2 : ((2 * m₀ + 1 : ℕ) : ℝ) / 2 = (m₀ : ℝ) + 1 / 2 := by push_cast; ring
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨l + m₀, by rw [hp2]; push_cast; ring⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s - m₀, by rw [hp2]; push_cast; ring⟩

/-- Non-diagonal Kac index characterization for odd `p` and even `q` (Eq. (2.11)):
`dSeriesNonDiagIndex p q = kacTable p q ∩ limitNonDiagIndex`. -/
theorem dSeriesNonDiagIndex_eq_of_odd_even {p q : ℕ} (hp : Odd p) (hq : Even q) :
    dSeriesNonDiagIndex p q = kacTable p q ∩ limitNonDiagIndex := by
  ext ⟨r, s⟩
  simp only [dSeriesNonDiagIndex, Set.mem_sep_iff, Set.mem_inter_iff, mem_limitNonDiagIndex_iff]
  refine ⟨fun ⟨hkac, k, hmul⟩ ↦ ⟨hkac, ?_⟩, fun ⟨hkac, ⟨m, hm⟩, ⟨n, hn⟩⟩ ↦ ⟨hkac, ?_⟩⟩
  · have hr_int : ∃ rz : ℤ, r = rz := (even_q_mem_half_add_int hq).mp hkac.1
    have hs_half : ∃ sz : ℤ, s = sz + 1 / 2 := (odd_p_mem_half_add_int hp).mp hkac.2.2.2.1
    rcases hr_int with ⟨rz, rfl⟩
    rcases hs_half with ⟨sz, rfl⟩
    have h2 : (rz : ℝ) * (2 * (sz : ℝ) + 1) = 2 * (k : ℝ) := by linarith
    have h2z : rz * (2 * sz + 1) = 2 * k := by exact_mod_cast h2
    have hpar : 2 ∣ rz := by
      have hdiv : 2 ∣ rz * (2 * sz + 1) := ⟨k, h2z⟩
      have hcop : IsCoprime (2 : ℤ) (2 * sz + 1) := ⟨-sz, 1, by ring⟩
      exact hcop.dvd_of_dvd_mul_right hdiv
    rcases hpar with ⟨m, rfl⟩
    exact ⟨⟨m, by push_cast; ring⟩, ⟨sz, rfl⟩⟩
  · exact ⟨m * (2 * n + 1), by rw [hm, hn]; push_cast; ring⟩

/-- Exact parity characterization of the diagonal Kac index set `dSeriesDiagIndex p q` when `p`
is odd and `q` is even: `(r, s) ∈ dSeriesDiagIndex p q` if and only if `(r, s) ∈ kacTable p q` and
`∃ m : ℤ, r = 2 * m + 1 + (p * q : ℝ) / 2` (since `q` is even, `(p * q : ℝ) / 2 ∈ ℤ`). -/
theorem dSeriesDiagIndex_eq_of_odd_even {p q : ℕ} (hp : Odd p) (hq : Even q) :
    dSeriesDiagIndex p q =
      {x ∈ kacTable p q | ∃ m : ℤ, x.1 = 2 * m + 1 + (p * q : ℝ) / 2} := by
  ext ⟨r, s⟩
  simp only [dSeriesDiagIndex, Set.mem_sep_iff]
  refine ⟨fun ⟨hkac, k, hmul⟩ ↦ ⟨hkac, ?_⟩, fun ⟨hkac, m, hm⟩ ↦ ⟨hkac, ?_⟩⟩
  · rcases (even_q_mem_half_add_int hq).mp hkac.1 with ⟨rz, rfl⟩
    rcases (odd_p_mem_half_add_int hp).mp hkac.2.2.2.1 with ⟨sz, rfl⟩
    rcases hq with ⟨k₀, rfl⟩
    have hmul' : (rz : ℝ) * (2 * (sz : ℝ) + 1) = 2 * (k : ℝ) + 1 + (p : ℝ) * (k₀ : ℝ) := by
      push_cast at hmul ⊢; linarith
    have hmz : rz * (2 * sz + 1) = 2 * k + 1 + (p : ℤ) * (k₀ : ℤ) := by exact_mod_cast hmul'
    have hdiff : 2 * (rz * sz - k) + (rz - 1 - (p : ℤ) * (k₀ : ℤ)) = 0 := by linarith
    have hdiv : 2 ∣ rz - 1 - (p : ℤ) * (k₀ : ℤ) := ⟨-(rz * sz - k), by omega⟩
    rcases hdiv with ⟨m, hm'⟩
    refine ⟨m, ?_⟩
    have hrz : rz = 2 * m + 1 + (p : ℤ) * (k₀ : ℤ) := by omega
    have hrzR : (rz : ℝ) = 2 * (m : ℝ) + 1 + (p : ℝ) * (k₀ : ℝ) := by exact_mod_cast hrz
    rw [hrzR]; push_cast; ring
  · rcases (odd_p_mem_half_add_int hp).mp hkac.2.2.2.1 with ⟨sz, rfl⟩
    rcases hq with ⟨k₀, rfl⟩
    have hr' : r = 2 * (m : ℝ) + 1 + (p : ℝ) * (k₀ : ℝ) := by
      push_cast at hm ⊢; linarith
    refine ⟨m * (2 * sz + 1) + sz + (p : ℤ) * (k₀ : ℤ) * sz, ?_⟩
    rw [hr']; push_cast; ring

/-- Counterexample for the printed index set in Eq. (2.28) (`arXiv:1909.10784v4`): for every
even `q`, the printed diagonal set
`((2ℤ + 1/2 + p * q / 2) ∩ (-q/2, q/2)) × ((ℤ + 1/2) ∩ (-p/2, p/2))` is disjoint from
`kacTable p q` (see `mem_dSeriesDiagIndex_three_four` for nonemptiness of
`dSeriesDiagIndex 3 4`). -/
theorem printedDiagIndex_disjoint_kacTable {p q : ℕ} (hq : Even q) :
    Disjoint {x : ℝ × ℝ | (∃ m : ℤ, x.1 = 2 * m + 1 / 2 + (p * q : ℝ) / 2)} (kacTable p q) := by
  rw [Set.disjoint_left]
  rintro ⟨r, s⟩ ⟨m, hm⟩ hkac
  rcases (even_q_mem_half_add_int hq).mp hkac.1 with ⟨rz, hr⟩
  rcases hq with ⟨k₀, rfl⟩
  have h1 : (rz : ℝ) = 2 * (m : ℝ) + 1 / 2 + (p : ℝ) * (k₀ : ℝ) := by
    dsimp only at hm hr; push_cast at hm ⊢; linarith
  exact (int_add_half_eq_int_iff (2 * m + (p : ℤ) * (k₀ : ℤ)) rz).mp
    (by push_cast; linarith)

/-- Concrete non-vacuity witness for `dSeriesDiagIndex 3 4` (`(1, 1/2) ∈ dSeriesDiagIndex 3 4`). -/
theorem mem_dSeriesDiagIndex_three_four : ((1 : ℝ), (1 / 2 : ℝ)) ∈ dSeriesDiagIndex 3 4 := by
  refine ⟨⟨⟨-1, by norm_num⟩, by norm_num, by norm_num, ⟨-1, by norm_num⟩, by norm_num,
    by norm_num⟩, ⟨-3, by norm_num⟩⟩

end Papers.arxiv_1909_10784

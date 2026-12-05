module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sama Arjika, Manuel Calixto, Julio
   Guerrero, "Quantum statistical properties of multiphoton hypergeometric coherent states and
   the discrete circle representation", arXiv:1910.08180 (v1), https://arxiv.org/abs/1910.08180,
   DOI: https://doi.org/10.1063/1.5099683. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_08180.KHypercatStates
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Discrete and Continuous Circle Representations for $k$-Hypercats

Companion module to `Papers.arxiv_1910_08180.KHypercatStates` formalizing the pointwise
Parseval kernel identity, the planar resolution of the identity for $k$-hypercats, and the
continuous circle integral representation of Fock number states $|n\rangle$ via Bochner integration
in `BosonicFockSpace` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1910_08180.sum_kHypercat_rankOne_eq_avg_rotated`,
  `Papers.arxiv_1910_08180.kHypercat_resolution_of_identity`: pointwise Parseval kernel identity
  and planar resolution of the identity for $k$-hypercat coherent states.
* `Papers.arxiv_1910_08180.fockKet_eq_circle_integral_hypergeom`,
  `Papers.arxiv_1910_08180.fockKet_eq_circle_integral_canonical`: continuous circle integral
  representations of number kets $|n\rangle$ in terms of generalized hypergeometric and canonical
  coherent states.

## Source correspondence

* Section III.A, Eq. (29): `sum_kHypercat_rankOne_eq_avg_rotated`,
  `kHypercat_resolution_of_identity`.
* Section III.C, Proposition 3 (Eq. 40) and Section I (Eq. 3):
  `fockKet_eq_circle_integral_hypergeom`, `fockKet_eq_circle_integral_canonical`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_1910_08180

open MeasureTheory Set Filter
open scoped InnerProductSpace Real Topology

/-! ### 1. Parseval Kernel Identity and Resolution of the Identity Eq. (29) -/

/-- Pointwise Parseval kernel identity linking the unnormalized $k$-hypercat rank-one sum to the
uniform average over $k$-th roots of unity on the circle:
$\sum_{j=0}^{k-1} {}_p^k F_q^j(\alpha, \beta; |z|^2)\langle \psi | z; \alpha, \beta; k, j\rangle
\langle z; \alpha, \beta; k, j | \varphi \rangle =
\frac{1}{k} \sum_{l=0}^{k-1} {}_p F_q(\alpha, \beta; |z|^2)
\langle \psi | z e^{2\pi i l/k}; \alpha, \beta\rangle
\langle z e^{2\pi i l/k}; \alpha, \beta | \varphi\rangle$. -/
theorem sum_kHypercat_rankOne_eq_avg_rotated {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k : ℕ} (hk : 1 ≤ k) (z : ℂ)
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n))
    (ψ φ : BosonicFockSpace) :
    (∑ j ∈ Finset.range k,
        (kHypercatNorm α β k j (‖z‖ ^ 2) : ℂ) *
          ⟪ψ, kHypercat α β k j z⟫_ℂ * ⟪kHypercat α β k j z, φ⟫_ℂ) =
      (1 / (k : ℂ)) *
        ∑ l ∈ Finset.range k,
          (genHypergeomReal α β (‖z‖ ^ 2) : ℂ) *
            ⟪ψ, hypergeomCoherentState α β
              (z * Complex.exp (2 * Real.pi * Complex.I * l / k))⟫_ℂ *
            ⟪hypergeomCoherentState α β
              (z * Complex.exp (2 * Real.pi * Complex.I * l / k)), φ⟫_ℂ := by
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hz0 : z = 0
  · subst hz0
    have hsum_rhs :
        (∑ l ∈ Finset.range k,
            (genHypergeomReal α β (‖(0 : ℂ)‖ ^ 2) : ℂ) *
              ⟪ψ, hypergeomCoherentState α β
                ((0 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * l / k))⟫_ℂ *
              ⟪hypergeomCoherentState α β
                ((0 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * l / k)), φ⟫_ℂ) =
          (k : ℂ) * (⟪ψ, fockKet 0⟫_ℂ * ⟪fockKet 0, φ⟫_ℂ) := by
      simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
    have hsum_lhs :
        (∑ j ∈ Finset.range k,
            (kHypercatNorm α β k j (‖(0 : ℂ)‖ ^ 2) : ℂ) *
              ⟪ψ, kHypercat α β k j 0⟫_ℂ * ⟪kHypercat α β k j 0, φ⟫_ℂ) =
          ⟪ψ, fockKet 0⟫_ℂ * ⟪fockKet 0, φ⟫_ℂ := by
      rw [Finset.sum_eq_single 0]
      · have hk0_sub : Summable (fun n : ℕ ↦
            (‖(0 : ℂ)‖ ^ 2) ^ (n * k + 0) / hypergeomRho α β (n * k + 0)) :=
          hsum.comp_injective fun n₁ n₂ h ↦ by
            have h' : n₁ * k = n₂ * k := by omega
            exact Nat.eq_of_mul_eq_mul_right hk h'
        have hket0 : kHypercat α β k 0 0 = fockKet 0 := by
          ext m
          rw [kHypercat_apply hα hβ hk hk (Or.inr rfl) hk0_sub m, norm_zero, sq, mul_zero,
            kHypercatNorm_at_zero α β hk 0, fockKet_apply]
          have hmod0 : 0 % k = 0 := Nat.zero_mod k
          cases m with
          | zero => simp [hmod0]
          | succ r =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, pow_succ, mul_zero, zero_div]
            split_ifs <;> simp
        simp [hket0, kHypercatNorm_at_zero α β hk 0]
      · intro j _ hj0
        simp [kHypercatNorm_at_zero α β hk j, hj0]
      · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr hk))
    rw [hsum_lhs, hsum_rhs]
    field_simp
  · let u : ℕ → BosonicFockSpace := fun l ↦
      hypergeomCoherentState α β (z * Complex.exp (2 * Real.pi * Complex.I * l / k))
    have hF_nonneg : 0 ≤ genHypergeomReal α β (‖z‖ ^ 2) :=
      (genHypergeomReal_pos (sq_nonneg _) hα hβ hsum).le
    have hlhs_j : ∀ j ∈ Finset.range k,
        (kHypercatNorm α β k j (‖z‖ ^ 2) : ℂ) *
            ⟪ψ, kHypercat α β k j z⟫_ℂ * ⟪kHypercat α β k j z, φ⟫_ℂ =
          (1 / (k : ℂ) ^ 2) * (genHypergeomReal α β (‖z‖ ^ 2) : ℂ) *
            ((∑ l ∈ Finset.range k,
                Complex.exp (-2 * Real.pi * Complex.I * j * l / k) * ⟪ψ, u l⟫_ℂ) *
              (∑ m ∈ Finset.range k,
                Complex.exp (2 * Real.pi * Complex.I * j * m / k) * ⟪u m, φ⟫_ℂ)) := by
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      have hK_pos : 0 < kHypercatNorm α β k j (‖z‖ ^ 2) :=
        kHypercatNorm_pos hα hβ hk j (sq_nonneg _)
          (Or.inl (sq_pos_of_pos (norm_pos_iff.mpr hz0))) hsum
      have hK_ne : (kHypercatNorm α β k j (‖z‖ ^ 2) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hK_pos.ne'
      have hsuper := kHypercat_eq_dft_superposition hα hβ hk hjk (Or.inl hz0) hsum
      set c : ℂ := (1 / (k : ℂ)) *
        (Real.sqrt (genHypergeomReal α β (‖z‖ ^ 2) / kHypercatNorm α β k j (‖z‖ ^ 2)) : ℂ)
      have hc_real : starRingEnd ℂ c = c := by simp [c, Complex.conj_ofReal]
      have hsuper' : kHypercat α β k j z =
          c • ∑ l ∈ Finset.range k, Complex.exp (-2 * Real.pi * Complex.I * j * l / k) • u l :=
        hsuper
      have h_right :
          ⟪ψ, kHypercat α β k j z⟫_ℂ =
            c * ∑ l ∈ Finset.range k,
              Complex.exp (-2 * Real.pi * Complex.I * j * l / k) * ⟪ψ, u l⟫_ℂ := by
        rw [hsuper', inner_smul_right, inner_sum]
        congr 1
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [inner_smul_right]
      have hconj_exp : ∀ m : ℕ,
          starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * j * m / k)) =
            Complex.exp (2 * Real.pi * Complex.I * j * m / k) := by
        intro m
        rw [← Complex.exp_conj]
        congr 1
        simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          Complex.conj_natCast]
        ring
      have h_left :
          ⟪kHypercat α β k j z, φ⟫_ℂ =
            c * ∑ m ∈ Finset.range k,
              Complex.exp (2 * Real.pi * Complex.I * j * m / k) * ⟪u m, φ⟫_ℂ := by
        rw [hsuper', inner_smul_left, hc_real, sum_inner]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [inner_smul_left, hconj_exp m]
      have hc_sq : c * c = (1 / (k : ℂ) ^ 2) *
          ((genHypergeomReal α β (‖z‖ ^ 2) : ℂ) / (kHypercatNorm α β k j (‖z‖ ^ 2) : ℂ)) := by
        dsimp only [c]
        have hsqrt_sq :
            (Real.sqrt (genHypergeomReal α β (‖z‖ ^ 2) / kHypercatNorm α β k j (‖z‖ ^ 2)) : ℂ) *
              (Real.sqrt (genHypergeomReal α β (‖z‖ ^ 2) /
                kHypercatNorm α β k j (‖z‖ ^ 2)) : ℂ) =
              ((genHypergeomReal α β (‖z‖ ^ 2) : ℂ) /
                (kHypercatNorm α β k j (‖z‖ ^ 2) : ℂ)) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg hF_nonneg hK_pos.le),
            Complex.ofReal_div]
        calc
          ((1 / (k : ℂ)) *
              (Real.sqrt (genHypergeomReal α β (‖z‖ ^ 2) /
                kHypercatNorm α β k j (‖z‖ ^ 2)) : ℂ)) *
              ((1 / (k : ℂ)) *
                (Real.sqrt (genHypergeomReal α β (‖z‖ ^ 2) /
                  kHypercatNorm α β k j (‖z‖ ^ 2)) : ℂ)) =
            (1 / (k : ℂ) ^ 2) *
              ((Real.sqrt (genHypergeomReal α β (‖z‖ ^ 2) /
                kHypercatNorm α β k j (‖z‖ ^ 2)) : ℂ) *
                (Real.sqrt (genHypergeomReal α β (‖z‖ ^ 2) /
                  kHypercatNorm α β k j (‖z‖ ^ 2)) : ℂ)) := by ring
          _ = _ := by rw [hsqrt_sq]
      rw [h_right, h_left]
      calc
        (kHypercatNorm α β k j (‖z‖ ^ 2) : ℂ) *
            (c * ∑ l ∈ Finset.range k,
              Complex.exp (-2 * Real.pi * Complex.I * j * l / k) * ⟪ψ, u l⟫_ℂ) *
            (c * ∑ m ∈ Finset.range k,
              Complex.exp (2 * Real.pi * Complex.I * j * m / k) * ⟪u m, φ⟫_ℂ) =
          (kHypercatNorm α β k j (‖z‖ ^ 2) : ℂ) * (c * c) *
            ((∑ l ∈ Finset.range k,
                Complex.exp (-2 * Real.pi * Complex.I * j * l / k) * ⟪ψ, u l⟫_ℂ) *
              (∑ m ∈ Finset.range k,
                Complex.exp (2 * Real.pi * Complex.I * j * m / k) * ⟪u m, φ⟫_ℂ)) := by ring
        _ = _ := by
          rw [hc_sq]
          field_simp
    rw [Finset.sum_congr rfl hlhs_j]
    have hfactor :
        (∑ j ∈ Finset.range k,
            (1 / (k : ℂ) ^ 2) * (genHypergeomReal α β (‖z‖ ^ 2) : ℂ) *
              ((∑ l ∈ Finset.range k,
                  Complex.exp (-2 * Real.pi * Complex.I * j * l / k) * ⟪ψ, u l⟫_ℂ) *
                (∑ m ∈ Finset.range k,
                  Complex.exp (2 * Real.pi * Complex.I * j * m / k) * ⟪u m, φ⟫_ℂ))) =
          (1 / (k : ℂ) ^ 2) * (genHypergeomReal α β (‖z‖ ^ 2) : ℂ) *
            ∑ j ∈ Finset.range k, ∑ l ∈ Finset.range k, ∑ m ∈ Finset.range k,
              (Complex.exp (-2 * Real.pi * Complex.I * j * l / k) *
                  Complex.exp (2 * Real.pi * Complex.I * j * m / k)) *
                (⟪ψ, u l⟫_ℂ * ⟪u m, φ⟫_ℂ) := by
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [hfactor]
    have hcomm1 :
        (∑ j ∈ Finset.range k, ∑ l ∈ Finset.range k, ∑ m ∈ Finset.range k,
            (Complex.exp (-2 * Real.pi * Complex.I * j * l / k) *
                Complex.exp (2 * Real.pi * Complex.I * j * m / k)) *
              (⟪ψ, u l⟫_ℂ * ⟪u m, φ⟫_ℂ)) =
          ∑ l ∈ Finset.range k, ∑ m ∈ Finset.range k,
            (∑ j ∈ Finset.range k,
              Complex.exp (-2 * Real.pi * Complex.I * j * l / k) *
                Complex.exp (2 * Real.pi * Complex.I * j * m / k)) *
              (⟪ψ, u l⟫_ℂ * ⟪u m, φ⟫_ℂ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm, Finset.sum_congr rfl fun m _ ↦ (Finset.sum_mul _ _ _).symm]
    rw [hcomm1]
    have hinner_j : ∀ l ∈ Finset.range k, ∀ m ∈ Finset.range k,
        (∑ j ∈ Finset.range k,
            Complex.exp (-2 * Real.pi * Complex.I * j * l / k) *
              Complex.exp (2 * Real.pi * Complex.I * j * m / k)) =
          if l = m then (k : ℂ) else 0 := by
      intro l hl m hm
      have hl_lt : l < k := Finset.mem_range.mp hl
      have hm_lt : m < k := Finset.mem_range.mp hm
      have hswap_exp : ∀ j : ℕ,
          Complex.exp (-2 * Real.pi * Complex.I * j * l / k) *
              Complex.exp (2 * Real.pi * Complex.I * j * m / k) =
            Complex.exp (-2 * Real.pi * Complex.I * l * j / k) *
              Complex.exp (2 * Real.pi * Complex.I * m * j / k) := by
        intro j; congr 1 <;> congr 1 <;> ring
      simp_rw [hswap_exp, sum_exp_neg_mul_exp_eq hk m l, Nat.mod_eq_of_lt hl_lt,
        Nat.mod_eq_of_lt hm_lt, eq_comm]
    have hdiag :
        (∑ l ∈ Finset.range k, ∑ m ∈ Finset.range k,
            (∑ j ∈ Finset.range k,
              Complex.exp (-2 * Real.pi * Complex.I * j * l / k) *
                Complex.exp (2 * Real.pi * Complex.I * j * m / k)) *
              (⟪ψ, u l⟫_ℂ * ⟪u m, φ⟫_ℂ)) =
          (k : ℂ) * ∑ l ∈ Finset.range k, ⟪ψ, u l⟫_ℂ * ⟪u l, φ⟫_ℂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.sum_eq_single l]
      · rw [hinner_j l hl l hl]
        simp
      · intro m hm hml
        rw [hinner_j l hl m hm]
        split_ifs with heq
        · exact False.elim (hml heq.symm)
        · exact zero_mul _
      · intro hmem; exact False.elim (hmem hl)
    rw [hdiag]
    have hrhs_pull :
        (1 / (k : ℂ)) * ∑ l ∈ Finset.range k,
            (genHypergeomReal α β (‖z‖ ^ 2) : ℂ) * ⟪ψ, u l⟫_ℂ * ⟪u l, φ⟫_ℂ =
          (1 / (k : ℂ)) * (genHypergeomReal α β (‖z‖ ^ 2) : ℂ) *
            ∑ l ∈ Finset.range k, ⟪ψ, u l⟫_ℂ * ⟪u l, φ⟫_ℂ := by
      have hr : ∑ l ∈ Finset.range k,
          (genHypergeomReal α β (‖z‖ ^ 2) : ℂ) * ⟪ψ, u l⟫_ℂ * ⟪u l, φ⟫_ℂ =
          (genHypergeomReal α β (‖z‖ ^ 2) : ℂ) *
            ∑ l ∈ Finset.range k, ⟪ψ, u l⟫_ℂ * ⟪u l, φ⟫_ℂ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hr, mul_assoc]
    rw [hrhs_pull]
    field_simp

/-- Resolution of the identity for $k$-hypercats:
if a nonnegative weight `w` on `I ⊆ (0, ∞)` satisfies the moment problem
$\int_I w(x) x^n\,dx = {}_p\rho_q(n)$ for all $n \in \mathbb{N}$ (which implies
$\frac{1}{\pi}\int_{D_I} w(|z|^2) {}_p F_q(\alpha,\beta;|z|^2)
\langle\psi|z;\alpha,\beta\rangle\langle z;\alpha,\beta|\varphi\rangle\,d^2z =
\langle\psi,\varphi\rangle$
on the rotated family $\{z e^{2\pi i l / k}\}$), then for the $k$-hypercat weights
${}_p^k\omega_q^j(x) = w(x)\,{}_p^k F_q^j(\alpha,\beta;x)$ we have
$\frac{1}{\pi}\int_{D_I}\sum_{j=0}^{k-1} {}_p^k\omega_q^j(|z|^2)
\langle\psi|z;\alpha,\beta;k,j\rangle\langle z;\alpha,\beta;k,j|\varphi\rangle\,d^2z =
\langle\psi,\varphi\rangle$. -/
theorem kHypercat_resolution_of_identity {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ l, 0 < β l) {k : ℕ} (hk : 1 ≤ k)
    {D : Set ℂ} (hD_meas : MeasurableSet D)
    (hD_rot : ∀ z ∈ D, ∀ l : ℕ, z * Complex.exp (2 * Real.pi * Complex.I * l / k) ∈ D)
    (hD_conv : ∀ z ∈ D, Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n))
    (hD_mp : ∀ l : ℕ,
      MeasurePreserving (fun z : ℂ ↦ z * Complex.exp (2 * Real.pi * Complex.I * l / k))
        volume volume)
    {w : ℝ → ℝ} (ψ φ : BosonicFockSpace)
    (hint : IntegrableOn (fun z : ℂ ↦
        (w (‖z‖ ^ 2) * genHypergeomReal α β (‖z‖ ^ 2) : ℂ) *
          ⟪ψ, hypergeomCoherentState α β z⟫_ℂ * ⟪hypergeomCoherentState α β z, φ⟫_ℂ) D)
    (hres : (1 / Real.pi : ℂ) * ∫ z in D,
        (w (‖z‖ ^ 2) * genHypergeomReal α β (‖z‖ ^ 2) : ℂ) *
          ⟪ψ, hypergeomCoherentState α β z⟫_ℂ * ⟪hypergeomCoherentState α β z, φ⟫_ℂ =
        ⟪ψ, φ⟫_ℂ) :
    IntegrableOn (fun z : ℂ ↦
        ∑ j ∈ Finset.range k,
          (w (‖z‖ ^ 2) * kHypercatNorm α β k j (‖z‖ ^ 2) : ℂ) *
            ⟪ψ, kHypercat α β k j z⟫_ℂ * ⟪kHypercat α β k j z, φ⟫_ℂ) D ∧
      (1 / Real.pi : ℂ) * ∫ z in D,
          ∑ j ∈ Finset.range k,
            (w (‖z‖ ^ 2) * kHypercatNorm α β k j (‖z‖ ^ 2) : ℂ) *
              ⟪ψ, kHypercat α β k j z⟫_ℂ * ⟪kHypercat α β k j z, φ⟫_ℂ =
        ⟪ψ, φ⟫_ℂ := by
  let F : ℂ → ℂ := fun z ↦
    (w (‖z‖ ^ 2) * genHypergeomReal α β (‖z‖ ^ 2) : ℂ) *
      ⟪ψ, hypergeomCoherentState α β z⟫_ℂ * ⟪hypergeomCoherentState α β z, φ⟫_ℂ
  let R : ℕ → ℂ ≃ᵐ ℂ := fun l ↦
    { toFun := fun z ↦ z * Complex.exp (2 * Real.pi * Complex.I * l / k)
      invFun := fun z ↦ z * Complex.exp (-2 * Real.pi * Complex.I * l / k)
      left_inv := fun z ↦ by
        dsimp only
        rw [mul_assoc, ← Complex.exp_add]
        have h0 : 2 * Real.pi * Complex.I * l / k + (-2 * Real.pi * Complex.I * l / k) = 0 := by
          ring
        rw [h0, Complex.exp_zero, mul_one]
      right_inv := fun z ↦ by
        dsimp only
        rw [mul_assoc, ← Complex.exp_add]
        have h0 : -2 * Real.pi * Complex.I * l / k + 2 * Real.pi * Complex.I * l / k = 0 := by
          ring
        rw [h0, Complex.exp_zero, mul_one]
      measurable_toFun := measurable_id.mul_const _
      measurable_invFun := measurable_id.mul_const _ }
  have hR_apply : ∀ (l : ℕ) (z : ℂ),
      R l z = z * Complex.exp (2 * Real.pi * Complex.I * l / k) := fun _ _ ↦ rfl
  have hnorm_R : ∀ (l : ℕ) (z : ℂ), ‖R l z‖ = ‖z‖ := by
    intro l z
    have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * l / k)‖ = 1 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * l / k =
          ((2 * Real.pi * l / k : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hR_apply, norm_mul, hexp, mul_one]
  have hpre_D : ∀ l : ℕ, R l ⁻¹' D = D := by
    intro l
    ext z
    constructor
    · intro hz
      have hz' := hD_rot (R l z) hz (k - l % k)
      have hback : R l z * Complex.exp (2 * Real.pi * Complex.I * ↑(k - l % k) / k) = z := by
        rw [hR_apply, mul_assoc, ← Complex.exp_add]
        have hq : ∃ m : ℤ,
            2 * (Real.pi : ℂ) * Complex.I * l / k +
              2 * Real.pi * Complex.I * ↑(k - l % k) / k =
              (m : ℂ) * (2 * Real.pi * Complex.I) := by
          have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hdiv : l + (k - l % k) = (l / k + 1) * k := by
            have hlt : l % k < k := Nat.mod_lt l hk
            have h1 := Nat.div_add_mod l k
            calc
              l + (k - l % k) = (k * (l / k) + l % k) + (k - l % k) := by rw [h1]
              _ = k * (l / k) + (l % k + (k - l % k)) := by ring
              _ = k * (l / k) + k := by rw [Nat.add_sub_of_le hlt.le]
              _ = (l / k + 1) * k := by ring
          refine ⟨(l / k + 1 : ℕ), ?_⟩
          have h1 : (l : ℂ) + (↑(k - l % k) : ℂ) = ((l / k + 1 : ℕ) : ℂ) * (k : ℂ) := by
            exact_mod_cast hdiv
          calc
            2 * (Real.pi : ℂ) * Complex.I * l / k +
                2 * Real.pi * Complex.I * ↑(k - l % k) / k =
              (2 * Real.pi * Complex.I) * ((l : ℂ) + ↑(k - l % k)) / k := by ring
            _ = (2 * Real.pi * Complex.I) * (((l / k + 1 : ℕ) : ℂ) * k) / k := by rw [h1]
            _ = (((l / k + 1 : ℕ) : ℂ)) * (2 * Real.pi * Complex.I) := by field_simp
        rcases hq with ⟨m, hm⟩
        rw [hm, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
      rwa [hback] at hz'
    · intro hz
      exact hD_rot z hz l
  have hFl_int : ∀ l : ℕ, IntegrableOn (fun z : ℂ ↦ F (R l z)) D := by
    intro l
    have h0 : MeasurePreserving (R l) volume volume := hD_mp l
    change IntegrableOn (F ∘ R l) D
    have hint_pre : IntegrableOn (F ∘ R l) (R l ⁻¹' D) :=
      (h0.integrableOn_comp_preimage (R l).measurableEmbedding).mpr hint
    rwa [hpre_D l] at hint_pre
  have hFl_eq : ∀ l : ℕ, ∫ z in D, F (R l z) = ∫ z in D, F z := by
    intro l
    have h0 : MeasurePreserving (R l) volume volume := hD_mp l
    calc
      ∫ z in D, F (R l z) = ∫ z in R l ⁻¹' D, F (R l z) := by rw [hpre_D l]
      _ = ∫ z in D, F z := h0.setIntegral_preimage_emb (R l).measurableEmbedding F D
  have havg_eq : ∀ z ∈ D,
      (∑ j ∈ Finset.range k,
          (w (‖z‖ ^ 2) * kHypercatNorm α β k j (‖z‖ ^ 2) : ℂ) *
            ⟪ψ, kHypercat α β k j z⟫_ℂ * ⟪kHypercat α β k j z, φ⟫_ℂ) =
        (1 / (k : ℂ)) * ∑ l ∈ Finset.range k, F (R l z) := by
    intro z hz
    have hker := sum_kHypercat_rankOne_eq_avg_rotated hα hβ hk z (hD_conv z hz) ψ φ
    have hscale :
        (∑ j ∈ Finset.range k,
            (w (‖z‖ ^ 2) * kHypercatNorm α β k j (‖z‖ ^ 2) : ℂ) *
              ⟪ψ, kHypercat α β k j z⟫_ℂ * ⟪kHypercat α β k j z, φ⟫_ℂ) =
          (w (‖z‖ ^ 2) : ℂ) * ∑ j ∈ Finset.range k,
            (kHypercatNorm α β k j (‖z‖ ^ 2) : ℂ) *
              ⟪ψ, kHypercat α β k j z⟫_ℂ * ⟪kHypercat α β k j z, φ⟫_ℂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hscale, hker]
    have hF_sum :
        (1 / (k : ℂ)) * ∑ l ∈ Finset.range k, F (R l z) =
          (w (‖z‖ ^ 2) : ℂ) * ((1 / (k : ℂ)) *
            ∑ l ∈ Finset.range k,
              (genHypergeomReal α β (‖z‖ ^ 2) : ℂ) *
                ⟪ψ, hypergeomCoherentState α β (R l z)⟫_ℂ *
                ⟪hypergeomCoherentState α β (R l z), φ⟫_ℂ) := by
      have hcomm :
          (w (‖z‖ ^ 2) : ℂ) * ((1 / (k : ℂ)) * ∑ l ∈ Finset.range k,
              (genHypergeomReal α β (‖z‖ ^ 2) : ℂ) *
                ⟪ψ, hypergeomCoherentState α β (R l z)⟫_ℂ *
                ⟪hypergeomCoherentState α β (R l z), φ⟫_ℂ) =
            (1 / (k : ℂ)) * ∑ l ∈ Finset.range k,
              (w (‖z‖ ^ 2) : ℂ) * ((genHypergeomReal α β (‖z‖ ^ 2) : ℂ) *
                ⟪ψ, hypergeomCoherentState α β (R l z)⟫_ℂ *
                ⟪hypergeomCoherentState α β (R l z), φ⟫_ℂ) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hcomm]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [F]
      rw [hnorm_R l z]
      ring
    exact hF_sum.symm
  have hsum_int : IntegrableOn (fun z : ℂ ↦ (1 / (k : ℂ)) * ∑ l ∈ Finset.range k, F (R l z)) D := by
    have hsum_f : IntegrableOn (fun z : ℂ ↦ ∑ l ∈ Finset.range k, F (R l z)) D := by
      have hind : ∀ s : Finset ℕ, (∀ l ∈ s, IntegrableOn (fun z : ℂ ↦ F (R l z)) D) →
          IntegrableOn (fun z : ℂ ↦ ∑ l ∈ s, F (R l z)) D := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro _
          simp
        | @insert a s ha ih =>
          intro hs
          have h1 := hs a (Finset.mem_insert_self a s)
          have h2 := ih fun l hl ↦ hs l (Finset.mem_insert_of_mem hl)
          have hadd : IntegrableOn (fun z : ℂ ↦ F (R a z) + ∑ l ∈ s, F (R l z)) D := h1.add h2
          simpa only [Finset.sum_insert ha] using hadd
      exact hind (Finset.range k) fun l _ ↦ hFl_int l
    exact hsum_f.const_mul (1 / (k : ℂ))
  refine ⟨hsum_int.congr_fun (fun z hz ↦ (havg_eq z hz).symm) hD_meas, ?_⟩
  rw [setIntegral_congr_fun hD_meas havg_eq, integral_const_mul,
    integral_finsetSum (Finset.range k) fun l _ ↦ hFl_int l]
  simp_rw [hFl_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    (1 / Real.pi : ℂ) * ((1 / (k : ℂ)) * ((k : ℂ) * ∫ z in D, F z)) =
        (1 / Real.pi : ℂ) * ∫ z in D, F z := by field_simp
    _ = ⟪ψ, φ⟫_ℂ := hres

/-! ### 2. Proposition 3: Continuous Circle Representation Eq. (40) -/

/-- Continuous circle integral representation of number states $|n\rangle$ in terms of
generalized hypergeometric coherent states on the circle $|z| = r > 0$. -/
theorem fockKet_eq_circle_integral_hypergeom {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) {r : ℝ} (hr_pos : 0 < r)
    (hr_conv : p < q + 1 ∨ (p = q + 1 ∧ r < 1)) (n : ℕ) :
    fockKet n =
      ((Real.sqrt (genHypergeomReal α β (r ^ 2) * hypergeomRho α β n) : ℂ) *
          ((r : ℂ) ^ n)⁻¹ / (2 * Real.pi : ℂ)) •
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * n * θ) •
            hypergeomCoherentState α β ((r : ℂ) * Complex.exp (Complex.I * θ)) := by
  have hr_abs : p < q + 1 ∨ (p = q + 1 ∧ |r| < 1) := by
    rcases hr_conv with h | ⟨hpq, hlt⟩
    · exact Or.inl h
    · refine Or.inr ⟨hpq, ?_⟩
      rwa [abs_of_pos hr_pos]
  have hr_sq_sum : Summable (fun m : ℕ ↦ (r ^ 2) ^ m / hypergeomRho α β m) := by
    have hw : p < q + 1 ∨ (p = q + 1 ∧ ‖((r ^ 2 : ℝ) : ℂ)‖ < 1) := by
      rcases hr_conv with h | ⟨hpq, hlt⟩
      · exact Or.inl h
      · refine Or.inr ⟨hpq, ?_⟩
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [hr_pos]
    simpa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] using
      summable_norm_pow_div_hypergeomRho hα hβ hw
  have hcont_cs :
      Continuous (fun θ : ℝ ↦
        Complex.exp (-Complex.I * n * θ) •
          hypergeomCoherentState α β ((r : ℂ) * Complex.exp (Complex.I * θ))) :=
    Continuous.smul (f := fun θ : ℝ ↦ Complex.exp (-Complex.I * n * θ))
      (by fun_prop) (continuous_hypergeomCoherentState_circle hα hβ hr_abs)
  have hint :
      IntervalIntegrable (fun θ : ℝ ↦
        Complex.exp (-Complex.I * n * θ) •
          hypergeomCoherentState α β ((r : ℂ) * Complex.exp (Complex.I * θ)))
        volume 0 (2 * Real.pi) :=
    hcont_cs.intervalIntegrable 0 (2 * Real.pi)
  apply ext_inner_left ℂ
  intro ψ
  rw [inner_smul_right]
  have h_comm := ContinuousLinearMap.intervalIntegral_comp_comm
    (innerSL ℂ ψ : BosonicFockSpace →L[ℂ] ℂ) hint
  change ⟪ψ, fockKet n⟫_ℂ = _
  rw [show ⟪ψ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-Complex.I * n * θ) •
        hypergeomCoherentState α β ((r : ℂ) * Complex.exp (Complex.I * θ))⟫_ℂ =
      (innerSL ℂ ψ) (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * n * θ) •
          hypergeomCoherentState α β ((r : ℂ) * Complex.exp (Complex.I * θ))) from rfl,
    ← h_comm]
  have h_eval : ∀ θ : ℝ,
      (innerSL ℂ ψ) (Complex.exp (-Complex.I * n * θ) •
        hypergeomCoherentState α β ((r : ℂ) * Complex.exp (Complex.I * θ))) =
        ∑' m : ℕ, (starRingEnd ℂ (ψ m) *
          ((Real.sqrt (genHypergeomReal α β (r ^ 2)))⁻¹ : ℂ) *
            ((r : ℂ) ^ m / (Real.sqrt (hypergeomRho α β m) : ℂ))) *
          Complex.exp (Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * θ) := by
    intro θ
    simp only [innerSL_apply_apply, inner_smul_right]
    have hz_norm : ‖(r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ 2 = r ^ 2 := by
      have hexp : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
      rw [norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hz_sum : Summable (fun m : ℕ ↦
        (‖(r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ 2) ^ m / hypergeomRho α β m) := by
      rwa [hz_norm]
    rw [lp.inner_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [hypergeomCoherentState_apply hα hβ hz_sum m, hz_norm, RCLike.inner_apply, mul_pow,
      ← Complex.exp_nat_mul]
    have hexp : Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
        Complex.exp ((m : ℂ) * (Complex.I * (θ : ℂ))) =
        Complex.exp (Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    linear_combination starRingEnd ℂ (ψ m) *
      ((Real.sqrt (genHypergeomReal α β (r ^ 2)))⁻¹ : ℂ) *
      ((r : ℂ) ^ m / (Real.sqrt (hypergeomRho α β m) : ℂ)) * hexp
  have hc_sum : Summable (fun m : ℕ ↦
      ‖starRingEnd ℂ (ψ m) * ((Real.sqrt (genHypergeomReal α β (r ^ 2)))⁻¹ : ℂ) *
        ((r : ℂ) ^ m / (Real.sqrt (hypergeomRho α β m) : ℂ))‖) := by
    have hψ_sum : Summable (fun m : ℕ ↦ ‖ψ m‖ ^ 2) := by
      simpa using (lp.memℓp ψ).summable (by norm_num : 0 < (2 : ENNReal).toReal)
    have hcomb : Summable (fun m : ℕ ↦
        (Real.sqrt (genHypergeomReal α β (r ^ 2)))⁻¹ *
          (‖ψ m‖ ^ 2 + (r ^ 2) ^ m / hypergeomRho α β m)) :=
      (hψ_sum.add hr_sq_sum).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hcomb
    simp only [norm_mul, norm_inv, Complex.norm_real, norm_div, norm_pow,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hr_pos.le,
      RCLike.norm_conj]
    have hrho := hypergeomRho_pos hα hβ m
    have hsqrt_nn : 0 ≤ Real.sqrt (hypergeomRho α β m) := Real.sqrt_nonneg (hypergeomRho α β m)
    have hamgm : ‖ψ m‖ * (r ^ m / Real.sqrt (hypergeomRho α β m)) ≤
        ‖ψ m‖ ^ 2 + (r ^ m / Real.sqrt (hypergeomRho α β m)) ^ 2 := by
      nlinarith [sq_nonneg (‖ψ m‖ - r ^ m / Real.sqrt (hypergeomRho α β m)),
        norm_nonneg (ψ m), div_nonneg (pow_nonneg hr_pos.le m) hsqrt_nn]
    have hsq : (r ^ m / Real.sqrt (hypergeomRho α β m)) ^ 2 =
        (r ^ 2) ^ m / hypergeomRho α β m := by
      rw [div_pow, Real.sq_sqrt hrho.le, ← pow_mul, mul_comm m 2, pow_mul]
    have hinv_nn : 0 ≤ (Real.sqrt (genHypergeomReal α β (r ^ 2)))⁻¹ :=
      inv_nonneg.mpr (Real.sqrt_nonneg _)
    calc
      ‖ψ m‖ * (Real.sqrt (genHypergeomReal α β (r ^ 2)))⁻¹ *
          (r ^ m / Real.sqrt (hypergeomRho α β m)) =
        (Real.sqrt (genHypergeomReal α β (r ^ 2)))⁻¹ *
          (‖ψ m‖ * (r ^ m / Real.sqrt (hypergeomRho α β m))) := by ring
      _ ≤ (Real.sqrt (genHypergeomReal α β (r ^ 2)))⁻¹ *
          (‖ψ m‖ ^ 2 + (r ^ m / Real.sqrt (hypergeomRho α β m)) ^ 2) :=
        mul_le_mul_of_nonneg_left hamgm hinv_nn
      _ = (Real.sqrt (genHypergeomReal α β (r ^ 2)))⁻¹ *
          (‖ψ m‖ ^ 2 + (r ^ 2) ^ m / hypergeomRho α β m) := by rw [hsq]
  have hint_tsum :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (innerSL ℂ ψ) (Complex.exp (-Complex.I * n * θ) •
            hypergeomCoherentState α β ((r : ℂ) * Complex.exp (Complex.I * θ))) =
        ∑' m : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (starRingEnd ℂ (ψ m) *
            ((Real.sqrt (genHypergeomReal α β (r ^ 2)))⁻¹ : ℂ) *
              ((r : ℂ) ^ m / (Real.sqrt (hypergeomRho α β m) : ℂ))) *
            Complex.exp (Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * θ) := by
    let F_m : ℕ → ℝ → ℂ := fun m θ ↦
      (starRingEnd ℂ (ψ m) *
        ((Real.sqrt (genHypergeomReal α β (r ^ 2)))⁻¹ : ℂ) *
          ((r : ℂ) ^ m / (Real.sqrt (hypergeomRho α β m) : ℂ))) *
        Complex.exp (Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * θ)
    have h_eq : (fun θ : ℝ ↦
        (innerSL ℂ ψ) (Complex.exp (-Complex.I * n * θ) •
          hypergeomCoherentState α β ((r : ℂ) * Complex.exp (Complex.I * θ)))) =
        fun θ : ℝ ↦ ∑' m : ℕ, F_m m θ := funext h_eval
    rw [h_eq, intervalIntegral.integral_of_le (by positivity)]
    have hint_f : ∀ m : ℕ, Integrable (F_m m) (volume.restrict (Ioc 0 (2 * Real.pi))) :=
      fun m ↦ ContinuousOn.integrableOn_Icc (by fun_prop) |>.mono_set Ioc_subset_Icc_self
    have hnorm_sum : Summable fun m : ℕ ↦
        ∫ θ in Ioc 0 (2 * Real.pi), ‖F_m m θ‖ := by
      have hterm_norm : ∀ m : ℕ, ∫ θ in Ioc 0 (2 * Real.pi), ‖F_m m θ‖ =
          (2 * Real.pi) * ‖starRingEnd ℂ (ψ m) *
            ((Real.sqrt (genHypergeomReal α β (r ^ 2)))⁻¹ : ℂ) *
              ((r : ℂ) ^ m / (Real.sqrt (hypergeomRho α β m) : ℂ))‖ := by
        intro m
        have hconst : (fun θ : ℝ ↦ ‖F_m m θ‖) = fun _ : ℝ ↦
            ‖starRingEnd ℂ (ψ m) *
              ((Real.sqrt (genHypergeomReal α β (r ^ 2)))⁻¹ : ℂ) *
                ((r : ℂ) ^ m / (Real.sqrt (hypergeomRho α β m) : ℂ))‖ := by
          ext θ
          dsimp only [F_m]
          have hexp : ‖Complex.exp (Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ))‖ = 1 := by
            have h : Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) =
                (((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [h, Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, hexp, mul_one]
        rw [hconst, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by positivity),
          sub_zero]
      simp_rw [hterm_norm]
      exact hc_sum.mul_left (2 * Real.pi)
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint_f hnorm_sum]
    refine tsum_congr fun m ↦ ?_
    rw [intervalIntegral.integral_of_le (by positivity)]
  rw [hint_tsum]
  have hterm_int : ∀ m : ℕ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (starRingEnd ℂ (ψ m) *
          ((Real.sqrt (genHypergeomReal α β (r ^ 2)))⁻¹ : ℂ) *
            ((r : ℂ) ^ m / (Real.sqrt (hypergeomRho α β m) : ℂ))) *
          Complex.exp (Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * θ)) =
      if m = n then
        (2 * Real.pi : ℂ) * (starRingEnd ℂ (ψ n) *
          ((Real.sqrt (genHypergeomReal α β (r ^ 2)))⁻¹ : ℂ) *
            ((r : ℂ) ^ n / (Real.sqrt (hypergeomRho α β n) : ℂ)))
      else 0 := by
    intro m
    rw [intervalIntegral.integral_const_mul]
    have h_exp_int :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * θ)) =
        if m = n then (2 * Real.pi : ℂ) else 0 := by
      by_cases hmn : m = n
      · subst hmn
        simp
      · have hne : (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I ≠ 0 := by
          have hz : ((m : ℤ) - (n : ℤ) : ℤ) ≠ 0 := by omega
          exact mul_ne_zero (Int.cast_ne_zero.mpr hz) Complex.I_ne_zero
        have h1 : ∀ θ : ℝ, Complex.exp (Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * θ) =
            Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I * θ) := by
          intro θ; congr 1; ring
        simp_rw [h1]
        rw [integral_exp_mul_complex hne]
        have hexp2 : Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I *
            (2 * (Real.pi : ℂ))) = 1 := by
          rw [show ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I * (2 * (Real.pi : ℂ))) =
              (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by ring,
            Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
        have hexp0 : Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I * (0 : ℂ)) = 1 := by
          simp
        rw [ite_eq_right hmn, Complex.ofReal_mul, Complex.ofReal_ofNat, hexp2,
          Complex.ofReal_zero, hexp0, sub_self, zero_div]
    rw [h_exp_int]
    split_ifs with hmn
    · subst hmn; ring
    · ring
  simp_rw [hterm_int, tsum_ite_eq]
  have hF_pos : 0 < genHypergeomReal α β (r ^ 2) :=
    genHypergeomReal_pos (sq_nonneg r) hα hβ hr_sq_sum
  have hrho_pos : 0 < hypergeomRho α β n := hypergeomRho_pos hα hβ n
  have hsqrt_mul :
      (Real.sqrt (genHypergeomReal α β (r ^ 2) * hypergeomRho α β n) : ℂ) =
        (Real.sqrt (genHypergeomReal α β (r ^ 2)) : ℂ) *
          (Real.sqrt (hypergeomRho α β n) : ℂ) := by
    rw [Real.sqrt_mul hF_pos.le, Complex.ofReal_mul]
  have hr_ne : (r : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr hr_pos.ne')
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hF_ne : (Real.sqrt (genHypergeomReal α β (r ^ 2)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hF_pos)
  have hrho_ne : (Real.sqrt (hypergeomRho α β n) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hrho_pos)
  rw [inner_fockKet_right, hsqrt_mul]
  field_simp

/-- Continuous circle integral representation of canonical ($p = q = 0$) number states:
$|n\rangle = \frac{e^{r^2 / 2} \sqrt{n!}}{2\pi r^n} \int_0^{2\pi} e^{-i n \theta}
|r e^{i\theta}; \cdot, \cdot\rangle\,d\theta$. -/
theorem fockKet_eq_circle_integral_canonical {r : ℝ} (hr_pos : 0 < r) (n : ℕ) :
    fockKet n =
      ((Real.exp (r ^ 2 / 2) * Real.sqrt n.factorial : ℂ) *
          ((r : ℂ) ^ n)⁻¹ / (2 * Real.pi : ℂ)) •
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * n * θ) •
            hypergeomCoherentState (p := 0) (q := 0) ![] ![]
              ((r : ℂ) * Complex.exp (Complex.I * θ)) := by
  have h := fockKet_eq_circle_integral_hypergeom (p := 0) (q := 0) (α := ![]) (β := ![])
    (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j) hr_pos (Or.inl Nat.zero_lt_one) n
  have hF : (Real.sqrt (genHypergeomReal (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) (r ^ 2) *
        hypergeomRho (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) n) : ℂ) =
      (Real.exp (r ^ 2 / 2) : ℂ) * (Real.sqrt n.factorial : ℂ) := by
    have hgen : genHypergeomReal (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) (r ^ 2) =
        Real.exp (r ^ 2) := by
      rw [genHypergeomReal_def]
      have h0 := (NormedSpace.expSeries_div_hasSum_exp (r ^ 2)).tsum_eq.symm
      rw [← Real.exp_eq_exp_ℝ] at h0
      rw [h0]
      refine tsum_congr fun m ↦ ?_
      rw [hypergeomRho_empty_empty]
    rw [hgen, hypergeomRho_empty_empty, Real.sqrt_mul (Real.exp_pos _).le,
      ← Real.exp_half, Complex.ofReal_mul]
  simpa only [hF] using h

end Papers.arxiv_1910_08180
end

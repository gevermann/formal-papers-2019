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

public import Papers.arxiv_1910_08180.TruncatedCoherentStates

/-!
# Truncated Hypergeometric $k$-Hypercats and Exact Discrete Circle Representation

This module formalizes Section III.D (Eqs. 41--42, Proposition 4 / Eqs. 43--45, and Corollary 5 /
Eq. 46) of Arjika--Calixto--Guerrero (`arXiv:1910.08180v1`) under standard Lean axioms, building on
`Papers.arxiv_1910_08180.TruncatedCoherentStates`.

## Main declarations

* `Papers.arxiv_1910_08180.truncKHypercatNorm`,
  `Papers.arxiv_1910_08180.truncHypergeomKHypercatNorm`: modular normalization sums for
  truncated $f$-deformed and hypergeometric $k$-hypercats.
* `Papers.arxiv_1910_08180.truncKHypercat`,
  `Papers.arxiv_1910_08180.truncHypergeomKHypercat`: truncated $k$-hypercat states
  $|z; \alpha, \beta\rangle_{N, k, j}$ in `TruncatedFockSpace N`, with mutual orthogonality
  (`inner_truncHypergeomKHypercat_eq_zero_of_ne`), orthonormality
  (`inner_truncHypergeomKHypercat_self_or_orthog`), and unit norm (`norm_truncHypergeomKHypercat`).
* `Papers.arxiv_1910_08180.truncKHypercat_eq_superposition`,
  `Papers.arxiv_1910_08180.truncHypergeomKHypercat_eq_superposition`: Proposition 4 (Eq. 43),
  representing each truncated $k$-hypercat as a discrete Fourier superposition of $k$ rotated
  truncated coherent states when $k \mid N + 1$.
* `Papers.arxiv_1910_08180.discreteCircleSuperposition`,
  `Papers.arxiv_1910_08180.truncFockKet_eq_discrete_circle`,
  `Papers.arxiv_1910_08180.discrete_circle_eq_truncFockKet_of_pos_real`: Corollary 5 (Eq. 46),
  giving the exact discrete circle representation of $|n\rangle$ for $k = N + 1$.

## Source correspondence

* Section III.D, Eqs. (41)--(42): `truncHypergeomKHypercat`,
  `inner_truncHypergeomKHypercat_self_or_orthog`, `norm_truncHypergeomKHypercat`.
* Section III.D, Proposition 4 (Eqs. 43--45): `truncKHypercat_eq_superposition`,
  `truncHypergeomKHypercat_eq_superposition`.
* Section III.D, Corollary 5 (Eq. 46): `discreteCircleSuperposition`,
  `discreteCircleSuperposition_eq_phase_smul_truncFockKet`, `truncFockKet_eq_discrete_circle`,
  `discrete_circle_eq_truncFockKet_of_pos_real`.

## Formalization notes

* Section III.D, Corollary 5 (Eq. 46, `arXiv:1910.08180v1`): at $k = N + 1$ and $j = n$, the
  single-term hypercat state carries the complex phase of $z^n / f(n)!$ whereas the square-root
  normalization uses $|z|^n$ and $\sqrt{|{}_p\rho_q(n)|} = \sqrt{n!}\,|f(n)!|$, leaving the
  relative phase factor $(z / |z|)^n \cdot (|f(n)!| / f(n)!)$
  (`discreteCircleSuperposition_eq_phase_smul_truncFockKet`, `truncFockKet_eq_discrete_circle`).
  The literal unphased formula holds when $z = r > 0$ and all deformation ratios are positive
  (`discrete_circle_eq_truncFockKet_of_pos_real`), whereas for $SU(2)$ BG at spin $s = 1/2$
  (`N = 1, p = 0, q = 1, \beta = (-1), z = 1, n = 1`) it evaluates to $-i |1\rangle \ne |1\rangle$
  (`discrete_circle_su2_spin_half_eq_neg_I_smul`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_1910_08180

open Finset
open scoped Topology ComplexConjugate BigOperators InnerProductSpace Real

/-- Normalization factor $\mathcal{N}_{f, k, j}(r)_N = \sum_{m=0}^{\lfloor (N+1)/k \rfloor - 1}
\frac{r^{2(mk + j)}}{(mk + j)!\,|f(mk + j)!|^2}$ for truncated $k$-hypercats. -/
def truncKHypercatNorm (f : ℕ → ℂ) (N k j : ℕ) (r : ℝ) : ℝ :=
  ∑ m ∈ Finset.range ((N + 1) / k),
    r ^ (2 * (m * k + j)) /
      (((m * k + j).factorial : ℝ) * ‖deformedFactorial f (m * k + j)‖ ^ 2)

/-- Unfolding identity for `truncKHypercatNorm`. -/
theorem truncKHypercatNorm_def (f : ℕ → ℂ) (N k j : ℕ) (r : ℝ) :
    truncKHypercatNorm f N k j r =
      ∑ m ∈ Finset.range ((N + 1) / k),
        r ^ (2 * (m * k + j)) /
          (((m * k + j).factorial : ℝ) * ‖deformedFactorial f (m * k + j)‖ ^ 2) := rfl

/-- Hypergeometric normalization factor $\sum_{m=0}^{\lfloor (N+1)/k \rfloor - 1}
\frac{x^{mk + j}}{|{}_p\rho_q(mk + j)|}$ for truncated hypergeometric $k$-hypercats. -/
def truncHypergeomKHypercatNorm {p q : ℕ}
    (α : Fin p → ℝ) (β : Fin q → ℝ) (N k j : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range ((N + 1) / k), x ^ (m * k + j) / |truncHypergeomRho α β (m * k + j)|

/-- Unfolding identity for `truncHypergeomKHypercatNorm`. -/
theorem truncHypergeomKHypercatNorm_def {p q : ℕ}
    (α : Fin p → ℝ) (β : Fin q → ℝ) (N k j : ℕ) (x : ℝ) :
    truncHypergeomKHypercatNorm α β N k j x =
      ∑ m ∈ Finset.range ((N + 1) / k),
        x ^ (m * k + j) / |truncHypergeomRho α β (m * k + j)| := rfl

private lemma mul_add_lt_of_mem_range_div {M k j m : ℕ} (hj : j < k)
    (hm : m ∈ Finset.range (M / k)) : m * k + j < M := by
  have hm1 : m + 1 ≤ M / k := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
  nlinarith [Nat.mul_le_mul_right k hm1, Nat.div_mul_le_self M k]

/-- Under denominator non-singularity on $\{1, \dots, N\}$, `truncKHypercatNorm` for
`truncHypergeomDeformation α β` coincides with `truncHypergeomKHypercatNorm α β N k j (‖z‖ ^ 2)`.
-/
theorem truncKHypercatNorm_truncHypergeomDeformation_eq {p q : ℕ}
    (α : Fin p → ℝ) (β : Fin q → ℝ) (N : ℕ) {k j : ℕ} (hj : j < k) (z : ℂ)
    (hα : ∀ i, ∀ m ∈ Finset.Icc 1 N, α i + (m : ℝ) - 1 ≠ 0) :
    truncKHypercatNorm (truncHypergeomDeformation α β) N k j ‖z‖ =
      truncHypergeomKHypercatNorm α β N k j (‖z‖ ^ 2) := by
  rw [truncKHypercatNorm_def, truncHypergeomKHypercatNorm_def]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : m * k + j ≤ N := Nat.lt_succ_iff.mp (mul_add_lt_of_mem_range_div hj hm)
  rw [← truncHypergeomRho_eq_factorial_mul_deformedFactorial_sq α β (m * k + j)
    (fun i r hr ↦ hα i r (Finset.Icc_subset_Icc_right hle hr)), ← pow_mul]

/-- Truncated $f$-deformed $k$-hypercat state $|z; f\rangle_{N, k, j}$ in `TruncatedFockSpace N`,
defined as the Fock-basis superposition over $m \in \{0, \dots, (N+1)/k - 1\}$ at number indices
$mk + j$. -/
def truncKHypercat (f : ℕ → ℂ) (N k j : ℕ) (z : ℂ) : TruncatedFockSpace N :=
  ∑ m ∈ Finset.range ((N + 1) / k),
    if h : m * k + j < N + 1 then
      (((Real.sqrt (truncKHypercatNorm f N k j ‖z‖))⁻¹ : ℂ) *
        (z ^ (m * k + j) /
          ((Real.sqrt (m * k + j).factorial : ℂ) * deformedFactorial f (m * k + j)))) •
        truncFockKet N ⟨m * k + j, h⟩
    else 0

/-- Unfolding identity for `truncKHypercat`. -/
theorem truncKHypercat_def (f : ℕ → ℂ) (N k j : ℕ) (z : ℂ) :
    truncKHypercat f N k j z =
      ∑ m ∈ Finset.range ((N + 1) / k),
        if h : m * k + j < N + 1 then
          (((Real.sqrt (truncKHypercatNorm f N k j ‖z‖))⁻¹ : ℂ) *
            (z ^ (m * k + j) /
              ((Real.sqrt (m * k + j).factorial : ℂ) * deformedFactorial f (m * k + j)))) •
            truncFockKet N ⟨m * k + j, h⟩
        else 0 := rfl

private lemma finset_sum_apply {ι : Type*} (s : Finset ι) {N : ℕ}
    (g : ι → TruncatedFockSpace N) (n : Fin (N + 1)) :
    (∑ x ∈ s, g x) n = ∑ x ∈ s, g x n := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Coordinate evaluation of `truncKHypercat` when $k \mid N + 1$ and $0 \le j < k$. -/
@[grind =]
theorem truncKHypercat_apply (f : ℕ → ℂ) {N k j : ℕ} (hk : k ∣ N + 1) (hj : j < k)
    (z : ℂ) (n : Fin (N + 1)) :
    truncKHypercat f N k j z n =
      if (n : ℕ) % k = j then
        ((Real.sqrt (truncKHypercatNorm f N k j ‖z‖))⁻¹ : ℂ) *
          (z ^ (n : ℕ) /
            ((Real.sqrt (n : ℕ).factorial : ℂ) * deformedFactorial f (n : ℕ)))
      else 0 := by
  have hk_pos : 0 < k := by omega
  rw [truncKHypercat_def, finset_sum_apply]
  by_cases hmod : (n : ℕ) % k = j
  · rw [ite_eq_left hmod]
    have hdiv_lt : (n : ℕ) / k < (N + 1) / k := by
      rw [Nat.div_lt_iff_lt_mul hk_pos, Nat.div_mul_cancel hk]
      exact n.isLt
    have hdecomp : ((n : ℕ) / k) * k + j = (n : ℕ) := by
      rw [← hmod, mul_comm, Nat.div_add_mod]
    rw [Finset.sum_eq_single ((n : ℕ) / k)]
    · rw [dite_eq_left (by omega)]
      simp only [PiLp.smul_apply, smul_eq_mul, truncFockKet_apply]
      have hfin : n = (⟨((n : ℕ) / k) * k + j, by omega⟩ : Fin (N + 1)) := Fin.ext hdecomp.symm
      rw [ite_eq_left hfin, mul_one]
      simp only [hdecomp]
    · intro m hm hne
      rw [dite_eq_left (mul_add_lt_of_mem_range_div hj hm)]
      simp only [PiLp.smul_apply, smul_eq_mul, truncFockKet_apply]
      have hfin : n ≠ (⟨m * k + j, mul_add_lt_of_mem_range_div hj hm⟩ : Fin (N + 1)) := by
        intro heq
        have hv : (n : ℕ) = m * k + j := congrArg Fin.val heq
        have hdiv_eq : (n : ℕ) / k = m := by
          rw [hv, add_comm (m * k) j, Nat.add_mul_div_right j m hk_pos, Nat.div_eq_of_lt hj,
            zero_add]
        exact hne hdiv_eq.symm
      rw [ite_eq_right hfin, mul_zero]
    · intro hmem; exact absurd (Finset.mem_range.mpr hdiv_lt) hmem
  · rw [ite_eq_right hmod]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [dite_eq_left (mul_add_lt_of_mem_range_div hj hm)]
    simp only [PiLp.smul_apply, smul_eq_mul, truncFockKet_apply]
    have hfin : n ≠ (⟨m * k + j, mul_add_lt_of_mem_range_div hj hm⟩ : Fin (N + 1)) := by
      intro heq
      have hv : (n : ℕ) = m * k + j := congrArg Fin.val heq
      rw [hv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj] at hmod
      exact hmod rfl
    rw [ite_eq_right hfin, mul_zero]

/-- Truncated hypergeometric $k$-hypercat state $|z; \alpha, \beta\rangle_{N, k, j}$ in
`TruncatedFockSpace N`. -/
def truncHypergeomKHypercat {p q : ℕ}
    (α : Fin p → ℝ) (β : Fin q → ℝ) (N k j : ℕ) (z : ℂ) : TruncatedFockSpace N :=
  truncKHypercat (truncHypergeomDeformation α β) N k j z

/-- Unfolding identity for `truncHypergeomKHypercat`. -/
theorem truncHypergeomKHypercat_def {p q : ℕ}
    (α : Fin p → ℝ) (β : Fin q → ℝ) (N k j : ℕ) (z : ℂ) :
    truncHypergeomKHypercat α β N k j z =
      truncKHypercat (truncHypergeomDeformation α β) N k j z := rfl

private lemma truncKHypercatNorm_pos {f : ℕ → ℂ} {N k j : ℕ} (hk : k ∣ N + 1) (hj : j < k)
    {r : ℝ} (hr : r ≠ 0) (hf : ∀ m ∈ Finset.Icc 1 N, f m ≠ 0) :
    0 < truncKHypercatNorm f N k j r := by
  have hdiv_pos : 0 < (N + 1) / k := by
    by_contra h0; push Not at h0
    have hc := Nat.div_mul_cancel hk
    rw [Nat.le_zero.mp h0, zero_mul] at hc; omega
  obtain ⟨M, hM⟩ := Nat.exists_eq_add_of_le' hdiv_pos
  rw [truncKHypercatNorm_def, hM, Finset.sum_range_succ']
  simp only [zero_mul, zero_add]
  have hjN : j ≤ N := by have := Nat.div_mul_cancel hk; nlinarith
  have hdf : deformedFactorial f j ≠ 0 := deformedFactorial_ne_zero fun m hm1 hm2 ↦
    hf m (Finset.mem_Icc.mpr ⟨hm1, hm2.trans hjN⟩)
  have h0_pos : 0 < r ^ (2 * j) / ((j.factorial : ℝ) * ‖deformedFactorial f j‖ ^ 2) := by
    rw [pow_mul]
    have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    have hdf_pos : 0 < ‖deformedFactorial f j‖ := norm_pos_iff.mpr hdf
    positivity
  have hrest : 0 ≤ ∑ x ∈ Finset.range M, r ^ (2 * ((x + 1) * k + j)) /
      ((((x + 1) * k + j).factorial : ℝ) * ‖deformedFactorial f ((x + 1) * k + j)‖ ^ 2) :=
    Finset.sum_nonneg fun x _ ↦ div_nonneg (by rw [pow_mul]; positivity) (by positivity)
  linarith

/-- Orthogonality $\langle z; \alpha, \beta |_{N, k, j} | w; \alpha, \beta \rangle_{N, k, l} = 0$
for $j \ne l$, valid for all $z, w \in \mathbb{C}$. -/
theorem inner_truncHypergeomKHypercat_eq_zero_of_ne {p q : ℕ}
    (α : Fin p → ℝ) (β : Fin q → ℝ) {N k j l : ℕ} (hk : k ∣ N + 1) (hj : j < k) (hl : l < k)
    (hjl : j ≠ l) (z w : ℂ) :
    ⟪truncHypergeomKHypercat α β N k j z, truncHypergeomKHypercat α β N k l w⟫_ℂ = 0 := by
  rw [truncHypergeomKHypercat_def, truncHypergeomKHypercat_def, PiLp.inner_apply]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [RCLike.inner_apply, truncKHypercat_apply _ hk hj z n, truncKHypercat_apply _ hk hl w n]
  by_cases h1 : (n : ℕ) % k = j
  · have h2 : (n : ℕ) % k ≠ l := by omega
    rw [ite_eq_left h1, ite_eq_right h2, zero_mul]
  · rw [ite_eq_right h1, map_zero, mul_zero]

/-- Orthonormality of truncated hypergeometric $k$-hypercats: distinct modular branches
$j \ne l$ are orthogonal and each branch has unit norm for $z \ne 0$ under non-singular shifts. -/
theorem inner_truncHypergeomKHypercat_self_or_orthog {p q : ℕ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} {N k j l : ℕ} (hk : k ∣ N + 1) (hj : j < k) (hl : l < k)
    {z : ℂ} (hz : z ≠ 0)
    (hα : ∀ i, ∀ m ∈ Finset.Icc 1 N, α i + (m : ℝ) - 1 ≠ 0)
    (hβ : ∀ r, ∀ m ∈ Finset.Icc 1 N, β r + (m : ℝ) - 1 ≠ 0) :
    ⟪truncHypergeomKHypercat α β N k j z, truncHypergeomKHypercat α β N k l z⟫_ℂ =
      if j = l then 1 else 0 := by
  by_cases hjl : j = l
  · subst hjl; rw [ite_eq_left rfl, truncHypergeomKHypercat_def]
    let f := truncHypergeomDeformation α β
    let ψ := truncKHypercat f N k j z
    change ⟪truncKHypercat f N k j z, ψ⟫_ℂ = 1
    have hnorm_pos : 0 < truncKHypercatNorm f N k j ‖z‖ :=
      truncKHypercatNorm_pos hk hj (norm_ne_zero_iff.mpr hz)
        (truncHypergeomDeformation_ne_zero hα hβ)
    rw [truncKHypercat_def, sum_inner]
    have hterm : ∀ m ∈ Finset.range ((N + 1) / k),
        ⟪if h : m * k + j < N + 1 then
            (((Real.sqrt (truncKHypercatNorm f N k j ‖z‖))⁻¹ : ℂ) *
              (z ^ (m * k + j) /
                ((Real.sqrt (m * k + j).factorial : ℂ) * deformedFactorial f (m * k + j)))) •
              truncFockKet N ⟨m * k + j, h⟩
          else 0, ψ⟫_ℂ =
        (((truncKHypercatNorm f N k j ‖z‖)⁻¹ *
          (‖z‖ ^ (2 * (m * k + j)) /
            (((m * k + j).factorial : ℝ) * ‖deformedFactorial f (m * k + j)‖ ^ 2)) : ℝ) : ℂ) := by
      intro m hm
      have hlt := mul_add_lt_of_mem_range_div hj hm
      have hmod : (m * k + j) % k = j := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]
      rw [dite_eq_left hlt, inner_smul_left, inner_truncFockKet_left]
      dsimp only [ψ]
      rw [truncKHypercat_apply f hk hj z ⟨m * k + j, hlt⟩]
      simp only [hmod, ↓reduceIte]
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      congr 1
      simp only [norm_mul, norm_inv, Complex.norm_real, norm_div, norm_pow,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, div_pow,
        Real.sq_sqrt hnorm_pos.le, Real.sq_sqrt (Nat.cast_nonneg _), pow_mul']
    rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, ← Finset.mul_sum,
      ← truncKHypercatNorm_def, inv_mul_cancel₀ hnorm_pos.ne', Complex.ofReal_one]
  · rw [ite_eq_right hjl]
    exact inner_truncHypergeomKHypercat_eq_zero_of_ne α β hk hj hl hjl z z

/-- Unit Hilbert-space norm of `truncHypergeomKHypercat` when $k \mid N + 1$, $0 \le j < k$,
$z \ne 0$, and parameter shifts on $\{1, \dots, N\}$ are nonzero. -/
theorem norm_truncHypergeomKHypercat {p q : ℕ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} {N k j : ℕ} (hk : k ∣ N + 1) (hj : j < k)
    {z : ℂ} (hz : z ≠ 0)
    (hα : ∀ i, ∀ m ∈ Finset.Icc 1 N, α i + (m : ℝ) - 1 ≠ 0)
    (hβ : ∀ r, ∀ m ∈ Finset.Icc 1 N, β r + (m : ℝ) - 1 ≠ 0) :
    ‖truncHypergeomKHypercat α β N k j z‖ = 1 := by
  have hinner := inner_truncHypergeomKHypercat_self_or_orthog hk hj hj hz hα hβ
  rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K] at hinner
  change ((‖truncHypergeomKHypercat α β N k j z‖ : ℂ) ^ 2) = 1 at hinner
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one] at hinner
  have hsq : ‖truncHypergeomKHypercat α β N k j z‖ ^ 2 = 1 := Complex.ofReal_injective hinner
  nlinarith [norm_nonneg (truncHypergeomKHypercat α β N k j z)]

private lemma sum_exp_two_pi_I_mul_sub_div {k j : ℕ} (hk : 0 < k) (hj : j < k) (n : ℕ) :
    ∑ l ∈ Finset.range k,
        Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (l : ℂ) / (k : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (k : ℂ))) ^ n =
      if n % k = j then (k : ℂ) else 0 := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) - (j : ℂ)) / (k : ℂ))
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hterm : ∀ l : ℕ,
      Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (l : ℂ) / (k : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (k : ℂ))) ^ n = ω ^ l := fun l ↦ by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1; ring
  simp_rw [hterm]
  by_cases hmod : n % k = j
  · rw [ite_eq_left hmod]
    have hd : k * (n / k) + j = n := by rw [← hmod, Nat.div_add_mod]
    have hqc : (n : ℂ) - (j : ℂ) = (k : ℂ) * ((n / k : ℕ) : ℂ) := by
      conv_lhs => rw [← hd]
      rw [Nat.cast_add, Nat.cast_mul]; ring
    have hω1 : ω = 1 := by
      dsimp only [ω]; rw [hqc]
      have harg : 2 * Real.pi * Complex.I * ((k : ℂ) * ((n / k : ℕ) : ℂ)) / (k : ℂ) =
          (((n / k : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [Int.cast_natCast]; field_simp
      rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I _
    simp [hω1]
  · rw [ite_eq_right hmod]
    have hω_ne : ω ≠ 1 := by
      intro h1
      rcases Complex.exp_eq_one_iff.mp h1 with ⟨q, hq⟩
      have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have heq_c : (n : ℂ) - (j : ℂ) = (q : ℂ) * (k : ℂ) := by
        have hmul : (2 * Real.pi * Complex.I) * ((n : ℂ) - (j : ℂ)) =
            (2 * Real.pi * Complex.I) * ((q : ℂ) * (k : ℂ)) := by
          calc
            (2 * Real.pi * Complex.I) * ((n : ℂ) - (j : ℂ)) =
                (2 * Real.pi * Complex.I * ((n : ℂ) - (j : ℂ)) / (k : ℂ)) * (k : ℂ) := by
              field_simp
            _ = ((q : ℂ) * (2 * Real.pi * Complex.I)) * (k : ℂ) := by rw [hq]
            _ = (2 * Real.pi * Complex.I) * ((q : ℂ) * (k : ℂ)) := by ring
        exact mul_left_cancel₀ h2pi_ne hmul
      have heq_z : (n : ℤ) - (j : ℤ) = q * (k : ℤ) := by exact_mod_cast heq_c
      have hdvd : (k : ℤ) ∣ ((n : ℤ) - (j : ℤ)) := ⟨q, by rw [heq_z, mul_comm]⟩
      have heq_mod : (n : ℤ) % (k : ℤ) = (j : ℤ) % (k : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
      have hnmod : n % k = j % k := by exact_mod_cast heq_mod
      rw [Nat.mod_eq_of_lt hj] at hnmod
      exact hmod hnmod
    have hgeom : (ω - 1) * ∑ l ∈ Finset.range k, ω ^ l = ω ^ k - 1 := by
      have hsum_k : ∀ m : ℕ, (ω - 1) * ∑ l ∈ Finset.range m, ω ^ l = ω ^ m - 1 := fun m ↦ by
        induction m with
        | zero => simp
        | succ r ihr => rw [Finset.sum_range_succ, mul_add, ihr, pow_succ]; ring
      exact hsum_k k
    have hωk : ω ^ k = 1 := by
      dsimp only [ω]; rw [← Complex.exp_nat_mul]
      have harg : (k : ℂ) * (2 * Real.pi * Complex.I * ((n : ℂ) - (j : ℂ)) / (k : ℂ)) =
          (((n : ℤ) - (j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp
      rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I ((n : ℤ) - (j : ℤ))
    rw [hωk, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hω_ne)

/-- General nonlinear $f$-coherent discrete Fourier superposition representation of `truncKHypercat`
for $k \mid N + 1$ and $0 \le j < k$. -/
theorem truncKHypercat_eq_superposition (f : ℕ → ℂ) {N k j : ℕ} (hk : k ∣ N + 1) (hj : j < k)
    (z : ℂ) :
    truncKHypercat f N k j z =
      ((1 / (k : ℂ)) *
          (Real.sqrt (truncNonlinearNorm f N ‖z‖ / truncKHypercatNorm f N k j ‖z‖) : ℂ)) •
        ∑ l ∈ Finset.range k,
          Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (l : ℂ) / (k : ℂ)) •
            truncNonlinearCoherentState f N
              (z * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (k : ℂ))) := by
  have hk_pos : 0 < k := by omega
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  have hA_pos : 0 < truncNonlinearNorm f N ‖z‖ := truncNonlinearNorm_pos f N ‖z‖
  have hsqrtA_ne : (Real.sqrt (truncNonlinearNorm f N ‖z‖) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hA_pos)
  ext n
  rw [truncKHypercat_apply f hk hj z n, PiLp.smul_apply, smul_eq_mul, finset_sum_apply]
  have hnorm_rot : ∀ l : ℕ,
      ‖z * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (k : ℂ))‖ = ‖z‖ := fun l ↦ by
    rw [norm_mul, show 2 * Real.pi * Complex.I * (l : ℂ) / (k : ℂ) =
      (((2 * Real.pi * (l : ℝ) / (k : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hl_eq : ∀ l ∈ Finset.range k,
      (Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (l : ℂ) / (k : ℂ)) •
        truncNonlinearCoherentState f N
          (z * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (k : ℂ)))) n =
      (((Real.sqrt (truncNonlinearNorm f N ‖z‖))⁻¹ : ℂ) *
        (z ^ (n : ℕ) / ((Real.sqrt (n : ℕ).factorial : ℂ) * deformedFactorial f (n : ℕ)))) *
        (Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (l : ℂ) / (k : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (k : ℂ))) ^ (n : ℕ)) := by
    intro l _
    simp only [PiLp.smul_apply, smul_eq_mul, truncNonlinearCoherentState_apply, hnorm_rot, mul_pow]
    ring
  rw [Finset.sum_congr rfl hl_eq, ← Finset.mul_sum, sum_exp_two_pi_I_mul_sub_div hk_pos hj (n : ℕ),
    Real.sqrt_div hA_pos.le, Complex.ofReal_div]
  by_cases hmod : (n : ℕ) % k = j
  · rw [ite_eq_left hmod, ite_eq_left hmod]
    field_simp
  · simp [hmod]

/-- Discrete Fourier superposition theorem for truncated hypergeometric $k$-hypercats: when
$k \mid N + 1$, $0 \le j < k$, negative parameters satisfy $\le -N$, and non-negative parameters
are $> 0$, `truncHypergeomKHypercat α β N k j z` equals the $k$-point circle superposition of
rotated `truncHypergeomCoherentState` vectors. -/
theorem truncHypergeomKHypercat_eq_superposition {p q : ℕ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} {N k j : ℕ} (hk : k ∣ N + 1) (hj : j < k)
    (hα_neg : ∀ i, α i < 0 → α i ≤ -(N : ℝ)) (hα_pos : ∀ i, 0 ≤ α i → 0 < α i)
    (hβ_neg : ∀ r, β r < 0 → β r ≤ -(N : ℝ)) (hβ_pos : ∀ r, 0 ≤ β r → 0 < β r) (z : ℂ) :
    truncHypergeomKHypercat α β N k j z =
      ((1 / (k : ℂ)) *
          (Real.sqrt (truncHypergeomPolySignComp α β N (‖z‖ ^ 2) /
            truncHypergeomKHypercatNorm α β N k j (‖z‖ ^ 2)) : ℂ)) •
        ∑ l ∈ Finset.range k,
          Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (l : ℂ) / (k : ℂ)) •
            truncHypergeomCoherentState α β N
              (z * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (k : ℂ))) := by
  have hα_sh : ∀ i, ∀ m ∈ Finset.Icc 1 N, α i + (m : ℝ) - 1 ≠ 0 :=
    fun i ↦ shift_ne_zero_of_neg_le_of_nonneg_pos (hα_neg i) (hα_pos i)
  rw [truncHypergeomKHypercat_def, truncKHypercat_eq_superposition _ hk hj z,
    truncNonlinearNorm_truncHypergeomDeformation_eq α β N z hα_sh,
    truncHypergeomNorm_eq_truncHypergeomPolySignComp hα_neg hα_pos hβ_neg hβ_pos,
    truncKHypercatNorm_truncHypergeomDeformation_eq α β N hj z hα_sh]
  rfl

/-- Discrete circle superposition vector on $N + 1$ roots of unity in `TruncatedFockSpace N`. -/
def discreteCircleSuperposition {p q : ℕ}
    (α : Fin p → ℝ) (β : Fin q → ℝ) (N : ℕ) (n : Fin (N + 1)) (z : ℂ) : TruncatedFockSpace N :=
  (((Real.sqrt (|truncHypergeomRho α β (n : ℕ)| *
      truncHypergeomPolySignComp α β N (‖z‖ ^ 2)) : ℝ) : ℂ) /
    (((N : ℂ) + 1) * (‖z‖ : ℂ) ^ (n : ℕ))) •
    ∑ l ∈ Finset.range (N + 1),
      Complex.exp (-2 * Real.pi * Complex.I * ((n : ℕ) : ℂ) * (l : ℂ) / ((N : ℂ) + 1)) •
        truncHypergeomCoherentState α β N
          (z * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / ((N : ℂ) + 1)))

/-- Unfolding identity for `discreteCircleSuperposition`. -/
theorem discreteCircleSuperposition_def {p q : ℕ}
    (α : Fin p → ℝ) (β : Fin q → ℝ) (N : ℕ) (n : Fin (N + 1)) (z : ℂ) :
    discreteCircleSuperposition α β N n z =
      (((Real.sqrt (|truncHypergeomRho α β (n : ℕ)| *
          truncHypergeomPolySignComp α β N (‖z‖ ^ 2)) : ℝ) : ℂ) /
        (((N : ℂ) + 1) * (‖z‖ : ℂ) ^ (n : ℕ))) •
        ∑ l ∈ Finset.range (N + 1),
          Complex.exp (-2 * Real.pi * Complex.I * ((n : ℕ) : ℂ) * (l : ℂ) / ((N : ℂ) + 1)) •
            truncHypergeomCoherentState α β N
              (z * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / ((N : ℂ) + 1))) := rfl

/-- Exact evaluation of `discreteCircleSuperposition` for all $z \ne 0$ and valid truncated
parameters, exhibiting the relative phase $(z / |z|)^n \cdot (|f(n)!| / f(n)!)$ multiplying
`|n⟩`. -/
theorem discreteCircleSuperposition_eq_phase_smul_truncFockKet {p q : ℕ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} {N : ℕ} (n : Fin (N + 1)) {z : ℂ} (hz : z ≠ 0)
    (hα_neg : ∀ i, α i < 0 → α i ≤ -(N : ℝ)) (hα_pos : ∀ i, 0 ≤ α i → 0 < α i)
    (hβ_neg : ∀ r, β r < 0 → β r ≤ -(N : ℝ)) (hβ_pos : ∀ r, 0 ≤ β r → 0 < β r) :
    discreteCircleSuperposition α β N n z =
      ((z / (‖z‖ : ℂ)) ^ (n : ℕ) *
        ((‖deformedFactorial (truncHypergeomDeformation α β) (n : ℕ)‖ : ℂ) /
          deformedFactorial (truncHypergeomDeformation α β) (n : ℕ))) •
        truncFockKet N n := by
  have hα_sh : ∀ i, ∀ m ∈ Finset.Icc 1 N, α i + (m : ℝ) - 1 ≠ 0 :=
    fun i ↦ shift_ne_zero_of_neg_le_of_nonneg_pos (hα_neg i) (hα_pos i)
  have hβ_sh : ∀ r, ∀ m ∈ Finset.Icc 1 N, β r + (m : ℝ) - 1 ≠ 0 :=
    fun r ↦ shift_ne_zero_of_neg_le_of_nonneg_pos (hβ_neg r) (hβ_pos r)
  have hn_le : (n : ℕ) ≤ N := Nat.lt_succ_iff.mp n.isLt
  have hα_n : ∀ i, ∀ m ∈ Finset.Icc 1 (n : ℕ), α i + (m : ℝ) - 1 ≠ 0 :=
    fun i m hm ↦ hα_sh i m (Finset.Icc_subset_Icc_right hn_le hm)
  have hβ_n : ∀ r, ∀ m ∈ Finset.Icc 1 (n : ℕ), β r + (m : ℝ) - 1 ≠ 0 :=
    fun r m hm ↦ hβ_sh r m (Finset.Icc_subset_Icc_right hn_le hm)
  have hprop := truncHypergeomKHypercat_eq_superposition (dvd_refl (N + 1)) n.isLt
    hα_neg hα_pos hβ_neg hβ_pos z
  have hknorm : truncHypergeomKHypercatNorm α β N (N + 1) (n : ℕ) (‖z‖ ^ 2) =
      (‖z‖ ^ 2) ^ (n : ℕ) / |truncHypergeomRho α β (n : ℕ)| := by
    rw [truncHypergeomKHypercatNorm_def, Nat.div_self (Nat.succ_pos N), Finset.sum_range_one,
      zero_mul, zero_add]
  have hpoly_eq := (truncHypergeomNorm_eq_truncHypergeomPolySignComp
    hα_neg hα_pos hβ_neg hβ_pos (‖z‖ ^ 2)).symm
  have hpoly_pos : 0 < truncHypergeomPolySignComp α β N (‖z‖ ^ 2) := by
    rw [hpoly_eq]; exact truncHypergeomNorm_pos α β N (sq_nonneg _)
  have hrho_pos : 0 < |truncHypergeomRho α β (n : ℕ)| := abs_truncHypergeomRho_pos hα_n hβ_n
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hcoeff : ((1 / ((N + 1 : ℕ) : ℂ)) *
      (Real.sqrt (truncHypergeomPolySignComp α β N (‖z‖ ^ 2) /
        truncHypergeomKHypercatNorm α β N (N + 1) (n : ℕ) (‖z‖ ^ 2)) : ℂ)) =
      (((Real.sqrt (|truncHypergeomRho α β (n : ℕ)| *
        truncHypergeomPolySignComp α β N (‖z‖ ^ 2)) : ℝ) : ℂ) /
        (((N : ℂ) + 1) * (‖z‖ : ℂ) ^ (n : ℕ))) := by
    rw [hknorm, div_div_eq_mul_div, mul_comm (truncHypergeomPolySignComp α β N (‖z‖ ^ 2)),
      Real.sqrt_div (by positivity), ← pow_mul, pow_mul' ‖z‖ 2 (n : ℕ),
      Real.sqrt_sq (pow_nonneg hz_pos.le _), Complex.ofReal_div, Complex.ofReal_pow,
      Nat.cast_add, Nat.cast_one]
    have hN1 : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    have hzn : (‖z‖ : ℂ) ^ (n : ℕ) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hz_pos.ne')
    field_simp
  rw [Nat.cast_add, Nat.cast_one] at hprop
  rw [discreteCircleSuperposition_def]
  have hcat_eq : truncHypergeomKHypercat α β N (N + 1) (n : ℕ) z =
      ((z / (‖z‖ : ℂ)) ^ (n : ℕ) *
        ((‖deformedFactorial (truncHypergeomDeformation α β) (n : ℕ)‖ : ℂ) /
          deformedFactorial (truncHypergeomDeformation α β) (n : ℕ))) •
        truncFockKet N n := by
    rw [truncHypergeomKHypercat_def, truncKHypercat_def, Nat.div_self (Nat.succ_pos N),
      Finset.sum_range_one]
    simp only [zero_mul, zero_add, n.isLt, ↓reduceDIte]
    have hfin : (⟨(n : ℕ), n.isLt⟩ : Fin (N + 1)) = n := Fin.ext rfl
    rw [hfin, truncKHypercatNorm_truncHypergeomDeformation_eq α β N n.isLt z hα_sh, hknorm,
      truncHypergeomRho_eq_factorial_mul_deformedFactorial_sq α β (n : ℕ) hα_n,
      Real.sqrt_div (by positivity), Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq (norm_nonneg _), ← pow_mul, pow_mul' ‖z‖ 2 (n : ℕ),
      Real.sqrt_sq (pow_nonneg hz_pos.le _), ← Complex.ofReal_inv, inv_div,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow]
    congr 1
    have hfn : (Real.sqrt (n : ℕ).factorial : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    have hzn : (‖z‖ : ℂ) ^ (n : ℕ) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hz_pos.ne')
    have hdfn : deformedFactorial (truncHypergeomDeformation α β) (n : ℕ) ≠ 0 :=
      deformedFactorial_ne_zero fun k hk1 hk2 ↦
        truncHypergeomDeformation_ne_zero hα_n hβ_n k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)
    rw [div_pow]; field_simp
  rw [hcat_eq] at hprop
  have hcoeff' : ((1 / ((N : ℂ) + 1)) *
      (Real.sqrt (truncHypergeomPolySignComp α β N (‖z‖ ^ 2) /
        truncHypergeomKHypercatNorm α β N (N + 1) (n : ℕ) (‖z‖ ^ 2)) : ℂ)) =
      (((Real.sqrt (|truncHypergeomRho α β (n : ℕ)| *
        truncHypergeomPolySignComp α β N (‖z‖ ^ 2)) : ℝ) : ℂ) /
        (((N : ℂ) + 1) * (‖z‖ : ℂ) ^ (n : ℕ))) := by
    simpa [Nat.cast_add, Nat.cast_one] using hcoeff
  rw [← hcoeff', ← hprop]

/-- Exact discrete circle representation of the number ket `|n⟩` for **all** $z \ne 0$ and all
valid truncated hypergeometric parameters, including the inverse phase factor
$(|z| / z)^n \cdot (f(n)! / |f(n)!|)$. -/
theorem truncFockKet_eq_discrete_circle {p q : ℕ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} {N : ℕ} (n : Fin (N + 1)) {z : ℂ} (hz : z ≠ 0)
    (hα_neg : ∀ i, α i < 0 → α i ≤ -(N : ℝ)) (hα_pos : ∀ i, 0 ≤ α i → 0 < α i)
    (hβ_neg : ∀ r, β r < 0 → β r ≤ -(N : ℝ)) (hβ_pos : ∀ r, 0 ≤ β r → 0 < β r) :
    truncFockKet N n =
      (((‖z‖ : ℂ) / z) ^ (n : ℕ) *
        (deformedFactorial (truncHypergeomDeformation α β) (n : ℕ) /
          (‖deformedFactorial (truncHypergeomDeformation α β) (n : ℕ)‖ : ℂ))) •
        discreteCircleSuperposition α β N n z := by
  have hα_n : ∀ i, ∀ m ∈ Finset.Icc 1 (n : ℕ), α i + (m : ℝ) - 1 ≠ 0 := fun i m hm ↦
    shift_ne_zero_of_neg_le_of_nonneg_pos (hα_neg i) (hα_pos i) m
      (Finset.Icc_subset_Icc_right (Nat.lt_succ_iff.mp n.isLt) hm)
  have hβ_n : ∀ r, ∀ m ∈ Finset.Icc 1 (n : ℕ), β r + (m : ℝ) - 1 ≠ 0 := fun r m hm ↦
    shift_ne_zero_of_neg_le_of_nonneg_pos (hβ_neg r) (hβ_pos r) m
      (Finset.Icc_subset_Icc_right (Nat.lt_succ_iff.mp n.isLt) hm)
  have hdfn : deformedFactorial (truncHypergeomDeformation α β) (n : ℕ) ≠ 0 :=
    deformedFactorial_ne_zero fun k hk1 hk2 ↦
      truncHypergeomDeformation_ne_zero hα_n hβ_n k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)
  have hnorm_df : (‖deformedFactorial (truncHypergeomDeformation α β) (n : ℕ)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hdfn)
  have hnorm_z : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [discreteCircleSuperposition_eq_phase_smul_truncFockKet n hz hα_neg hα_pos hβ_neg hβ_pos,
    smul_smul]
  have hmul : (((‖z‖ : ℂ) / z) ^ (n : ℕ) *
      (deformedFactorial (truncHypergeomDeformation α β) (n : ℕ) /
        (‖deformedFactorial (truncHypergeomDeformation α β) (n : ℕ)‖ : ℂ))) *
      ((z / (‖z‖ : ℂ)) ^ (n : ℕ) *
        ((‖deformedFactorial (truncHypergeomDeformation α β) (n : ℕ)‖ : ℂ) /
          deformedFactorial (truncHypergeomDeformation α β) (n : ℕ))) = 1 := by
    rw [div_pow, div_pow]; field_simp
  rw [hmul, one_smul]

/-- Positive-real specialization of the discrete circle representation: when $z = r > 0$ is real
and positive and `truncHypergeomRatio α β m > 0` on $\{1, \dots, N\}$ (for instance when all
parameters $\alpha_i, \beta_j > 0$), `discreteCircleSuperposition α β N n r` equals
`truncFockKet N n` without extra phase factors. -/
theorem discrete_circle_eq_truncFockKet_of_pos_real {p q : ℕ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} {N : ℕ} (n : Fin (N + 1)) {r : ℝ} (hr : 0 < r)
    (hα_neg : ∀ i, α i < 0 → α i ≤ -(N : ℝ)) (hα_pos : ∀ i, 0 ≤ α i → 0 < α i)
    (hβ_neg : ∀ j, β j < 0 → β j ≤ -(N : ℝ)) (hβ_pos : ∀ j, 0 ≤ β j → 0 < β j)
    (hratio : ∀ m ∈ Finset.Icc 1 N, 0 < truncHypergeomRatio α β m) :
    discreteCircleSuperposition α β N n (r : ℂ) = truncFockKet N n := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [discreteCircleSuperposition_eq_phase_smul_truncFockKet n hr_ne hα_neg hα_pos hβ_neg hβ_pos]
  have hnorm_r : (‖(r : ℂ)‖ : ℂ) = (r : ℂ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hdf_pos : ∀ k : ℕ, k ≤ N →
      ∃ c : ℝ, 0 < c ∧ deformedFactorial (truncHypergeomDeformation α β) k = (c : ℂ) := by
    intro k hk
    induction k with
    | zero => exact ⟨1, zero_lt_one, by simp⟩
    | succ m ih =>
      have hm_le : m ≤ N := Nat.le_of_succ_le hk
      rcases ih hm_le with ⟨c, hc_pos, hc_eq⟩
      have hrat := hratio (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hk⟩)
      refine ⟨c * Real.sqrt (truncHypergeomRatio α β (m + 1)),
        mul_pos hc_pos (Real.sqrt_pos.mpr hrat), ?_⟩
      rw [deformedFactorial_succ, hc_eq, truncHypergeomDeformation_def, ite_eq_left hrat.le,
        Complex.ofReal_mul]
  rcases hdf_pos (n : ℕ) (Nat.lt_succ_iff.mp n.isLt) with ⟨c, hc_pos, hc_eq⟩
  have hnorm_c : (‖(c : ℂ)‖ : ℂ) = (c : ℂ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
  rw [hnorm_r, div_self hr_ne, one_pow, one_mul, hc_eq, hnorm_c,
    div_self (Complex.ofReal_ne_zero.mpr hc_pos.ne'), one_smul]

/-- Concrete $SU(2)$ spin-$1/2$ counterexample (`N = 1, p = 0, q = 1, β = (-1), z = 1, n = 1`):
the unphased discrete circle formula evaluates to `-i • |1⟩`, which differs from `|1⟩`. -/
theorem discrete_circle_su2_spin_half_eq_neg_I_smul :
    discreteCircleSuperposition (![] : Fin 0 → ℝ) ![(-1 : ℝ)] 1 1 1 =
      (-Complex.I) • truncFockKet 1 1 ∧
    discreteCircleSuperposition (![] : Fin 0 → ℝ) ![(-1 : ℝ)] 1 1 1 ≠ truncFockKet 1 1 := by
  have hα_neg : ∀ i : Fin 0, (![] i : ℝ) < 0 → (![] i : ℝ) ≤ -((1 : ℕ) : ℝ) :=
    fun i ↦ Fin.elim0 i
  have hα_pos : ∀ i : Fin 0, 0 ≤ (![] i : ℝ) → 0 < (![] i : ℝ) := fun i ↦ Fin.elim0 i
  have hβ_neg : ∀ r : Fin 1, (![(-1 : ℝ)] r) < 0 → (![(-1 : ℝ)] r) ≤ -((1 : ℕ) : ℝ) := by
    intro r _; rcases Subsingleton.elim r 0 with rfl; simp
  have hβ_pos : ∀ r : Fin 1, 0 ≤ (![(-1 : ℝ)] r) → 0 < (![(-1 : ℝ)] r) := by
    intro r hr; rcases Subsingleton.elim r 0 with rfl
    simp only [Matrix.cons_val_zero] at hr
    linarith
  have hdf1 : deformedFactorial (truncHypergeomDeformation (![] : Fin 0 → ℝ) ![(-1 : ℝ)]) 1 =
      Complex.I := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, deformedFactorial_succ, deformedFactorial_zero, one_mul]
    simpa using truncHypergeomDeformation_su2BG_succ (twoS := 1) (n := 0) Nat.zero_lt_one
  have heq : discreteCircleSuperposition (![] : Fin 0 → ℝ) ![(-1 : ℝ)] 1 1 1 =
      (-Complex.I) • truncFockKet 1 1 := by
    rw [discreteCircleSuperposition_eq_phase_smul_truncFockKet 1 one_ne_zero
      hα_neg hα_pos hβ_neg hβ_pos]
    simp only [Fin.val_one, norm_one, Complex.ofReal_one, div_one, one_pow, one_mul, hdf1,
      Complex.norm_I]
    congr 1
    calc
      (1 : ℂ) / Complex.I = (-Complex.I * Complex.I) / Complex.I := by simp
      _ = -Complex.I := mul_div_cancel_right₀ _ Complex.I_ne_zero
  refine ⟨heq, ?_⟩
  rw [heq]
  intro hcontra
  have h1 := congrArg (fun ψ : TruncatedFockSpace 1 ↦ ψ 1) hcontra
  simp only [PiLp.smul_apply, smul_eq_mul, truncFockKet_apply, ↓reduceIte, mul_one] at h1
  have hre := congrArg Complex.re h1
  norm_num at hre

end Papers.arxiv_1910_08180
end

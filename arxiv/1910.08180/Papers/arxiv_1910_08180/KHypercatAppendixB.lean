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
# Appendix B Hypergeometric Reduction and Exact $k$-Hypercat Specializations

Companion module to `Papers.arxiv_1910_08180.KHypercatStates` formalizing the Gauss
multiplication reduction of ${}_p^k F_q^j(\alpha, \beta; x)$ to a single generalized
hypergeometric series and exact closed-form specializations for Canonical, Perelomov $SU(1,1)$,
and Susskind--Glogower $k$-hypercats under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1910_08180.deltaParams`,
  `Papers.arxiv_1910_08180.appendixBNumParams`,
  `Papers.arxiv_1910_08180.appendixBDenParams`,
  `Papers.arxiv_1910_08180.appendixBDenParamsZero`: Gauss multiplication parameter tuples.
* `Papers.arxiv_1910_08180.kHypercatNorm_eq_genHypergeomReal`,
  `Papers.arxiv_1910_08180.kHypercatNorm_zero_eq_genHypergeomReal`: general reduction of
  ${}_p^k F_q^j$ to ${}_{pk+1} F_{(q+1)k}$ and ($j = 0$) ${}_{pk} F_{(q+1)k-1}$.
* `Papers.arxiv_1910_08180.canonical_kHypercatNorm_eq_re_sum`,
  `Papers.arxiv_1910_08180.canonical_k2_j0_kHypercatNorm`,
  `Papers.arxiv_1910_08180.canonical_k2_j1_kHypercatNorm`,
  `Papers.arxiv_1910_08180.perelomov_kHypercatNorm_eq_genHypergeomReal`,
  `Papers.arxiv_1910_08180.perelomov_k2_j1_kHypercatNorm`,
  `Papers.arxiv_1910_08180.susskindGlogower_kHypercatNorm_eq_div`: closed-form canonical,
  Perelomov $SU(1,1)$, and Susskind--Glogower $k$-cat normalizations with counterexamples.

## Source correspondence

* Appendix B, Eqs. (B1)--(B6): `deltaParams`, `appendixBNumParams`,
  `appendixBDenParams`, `appendixBDenParamsZero`, `kHypercatNorm_eq_genHypergeomReal`,
  `kHypercatNorm_zero_eq_genHypergeomReal`.
* Section III.A, Eqs. (30)--(32): `canonical_kHypercatNorm_eq_re_sum`,
  `canonical_k2_j0_kHypercatNorm`, `canonical_k2_j1_kHypercatNorm`,
  `perelomov_kHypercatNorm_eq_genHypergeomReal`, `perelomov_k2_j1_kHypercatNorm`,
  `susskindGlogower_kHypercatNorm_eq_div`, and missing-prefactor counterexamples.

## Formalization notes

* For Canonical $k$-cats (`p = 0, q = 0`), Eq. (30) omits the $1/k$ prefactor before the DFT sum
  (`not_canonical_kHypercatNorm_eq_sum_without_inv_k`).
* The $k = 2, j = 1$ Perelomov $SU(1,1)$ display omits the $2 s x$ prefactor
  (`perelomov_k2_j1_unscaled_ne`).
* In the Susskind--Glogower $k$-cat identity Eq. (32), ${}_1^k F_0^j(1, \cdot; |z|^2) =
  \frac{|z|^{2j}}{1 - |z|^{2k}}$ requires $0 \le j < k$ and $|z| < 1$.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_1910_08180

open Filter
open scoped Real Topology

/-! ### 1. Appendix B: Gauss Multiplication Reduction to Generalized Hypergeometric Series -/

/-- The Gauss-multiplication $m$-tuple $\Delta_m[a] = \bigl(\frac{a}{b}, \frac{a+1}{b}, \dots,
\frac{a+m-1}{b}\bigr)$ parametrized by `Fin m`. -/
def deltaParams (a b : ℝ) (m : ℕ) : Fin m → ℝ :=
  fun i ↦ (a + i.1) / b

/-- Unfolding characterization of `deltaParams`. -/
@[simp, grind =]
theorem deltaParams_apply (a b : ℝ) (m : ℕ) (i : Fin m) :
    deltaParams a b m i = (a + i.1) / b := rfl

private lemma ascPochhammer_mul_k_eval (k n : ℕ) (hk : 1 ≤ k) :
    ∀ s : ℝ, (ascPochhammer ℝ (n * k)).eval s =
      (k : ℝ) ^ (n * k) *
        ∏ i : Fin k, (ascPochhammer ℝ n).eval ((s + i.1) / k) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction n with
  | zero => intro s; simp
  | succ n ih =>
    intro s
    have hidx : (n + 1) * k = n * k + k := by ring
    rw [hidx, ← ascPochhammer_mul, Polynomial.eval_mul, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast, ih s]
    have hk_poch : (ascPochhammer ℝ k).eval (s + ((n * k : ℕ) : ℝ)) =
        (k : ℝ) ^ k * ∏ i : Fin k, ((s + i.1) / k + n) := by
      have hprod_id : ∀ (m : ℕ) (t : ℝ),
          (ascPochhammer ℝ m).eval t = ∏ i : Fin m, (t + i.1) := by
        intro m t
        induction m generalizing t with
        | zero => simp
        | succ m ihm =>
          rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
            Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
            ihm (t + 1), Fin.prod_univ_succ]
          simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_succ, Nat.cast_add,
            Nat.cast_one]
          refine congrArg (fun x ↦ t * x) (Finset.prod_congr rfl fun i _ ↦ ?_)
          ring
      rw [hprod_id k (s + ((n * k : ℕ) : ℝ))]
      have hcard : (k : ℝ) ^ k = ∏ _i : Fin k, (k : ℝ) := by
        simp [Finset.prod_const]
      rw [hcard, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      push_cast
      field_simp
      ring
    rw [hk_poch]
    have hprod_succ :
        ∏ i : Fin k, (ascPochhammer ℝ (n + 1)).eval ((s + i.1) / k) =
          (∏ i : Fin k, (ascPochhammer ℝ n).eval ((s + i.1) / k)) *
            ∏ i : Fin k, ((s + i.1) / k + n) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [ascPochhammer_succ_eval]
    rw [hprod_succ, pow_add]
    ring

private lemma ascPochhammer_add_eval (s : ℝ) (n j : ℕ) :
    (ascPochhammer ℝ (n + j)).eval s =
      (ascPochhammer ℝ j).eval s * (ascPochhammer ℝ n).eval (s + j) := by
  rw [add_comm n j, ← ascPochhammer_mul, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]

private lemma ascPochhammer_eval_one_real (n : ℕ) :
    (ascPochhammer ℝ n).eval 1 = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ m ihm =>
    rw [ascPochhammer_succ_eval, ihm, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring

/-- Quotient bound `a / c < b` from `a < b * c`. -/
theorem div_lt_of_lt_mul_right {a b c : ℕ} (h : a < b * c) : a / c < b := by
  rw [mul_comm] at h
  exact Nat.div_lt_of_lt_mul h

private lemma hypergeomRho_div_mul_k {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ)
    {k j : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    hypergeomRho α β (n * k + j) =
      hypergeomRho α β j * (k : ℝ) ^ ((q + 1 - p : ℤ) * n * k) *
        ((∏ r : Fin p, ∏ m : Fin k, (ascPochhammer ℝ n).eval ((α r + j + m.1) / k))⁻¹ *
          (∏ s : Fin q, ∏ m : Fin k, (ascPochhammer ℝ n).eval ((β s + j + m.1) / k)) *
          (∏ m : Fin k, (ascPochhammer ℝ n).eval ((((j + 1 : ℕ) : ℝ) + m.1) / k))) := by
  have hα_poch : ∀ r : Fin p,
      (ascPochhammer ℝ (n * k + j)).eval (α r) =
        (ascPochhammer ℝ j).eval (α r) * (k : ℝ) ^ (n * k) *
          ∏ m : Fin k, (ascPochhammer ℝ n).eval ((α r + j + m.1) / k) := by
    intro r
    rw [ascPochhammer_add_eval, ascPochhammer_mul_k_eval k n hk (α r + j)]
    ring
  have hβ_poch : ∀ s : Fin q,
      (ascPochhammer ℝ (n * k + j)).eval (β s) =
        (ascPochhammer ℝ j).eval (β s) * (k : ℝ) ^ (n * k) *
          ∏ m : Fin k, (ascPochhammer ℝ n).eval ((β s + j + m.1) / k) := by
    intro s
    rw [ascPochhammer_add_eval, ascPochhammer_mul_k_eval k n hk (β s + j)]
    ring
  have hfact : ((n * k + j).factorial : ℝ) =
      (j.factorial : ℝ) * (k : ℝ) ^ (n * k) *
        ∏ m : Fin k, (ascPochhammer ℝ n).eval ((((j + 1 : ℕ) : ℝ) + m.1) / k) := by
    rw [← ascPochhammer_eval_one_real (n * k + j), ← ascPochhammer_eval_one_real j,
      ascPochhammer_add_eval, ascPochhammer_mul_k_eval k n hk (1 + j)]
    have h1j : (1 : ℝ) + (j : ℝ) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    simp_rw [h1j]
    ring
  rw [hypergeomRho_def, hypergeomRho_def, hfact]
  simp_rw [hα_poch, hβ_poch, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzpow : (k : ℝ) ^ (n * k) * ((k : ℝ) ^ (n * k)) ^ q / ((k : ℝ) ^ (n * k)) ^ p =
      (k : ℝ) ^ ((q + 1 - p : ℤ) * n * k) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hk_ne]
    congr 1
    push_cast
    ring
  rw [← hzpow]
  field_simp

/-- Unbundled numerator parameter vector for the Gauss-multiplication $k$-cat reduction:
$\Delta_k[\alpha_1 + j] \Vert \dots \Vert \Delta_k[\alpha_p + j] \Vert (1)$ of length $p k + 1$. -/
def appendixBNumParams {p : ℕ} (α : Fin p → ℝ) (k j : ℕ) : Fin (p * k + 1) → ℝ :=
  Fin.append (fun i : Fin (p * k) ↦
    (α ⟨i.1 / k, div_lt_of_lt_mul_right i.2⟩ + j + ((i.1 % k : ℕ) : ℝ)) / k) ![1]

/-- Unbundled denominator parameter vector for the Gauss-multiplication $k$-cat reduction:
$\Delta_k[\beta_1 + j] \Vert \dots \Vert \Delta_k[\beta_q + j] \Vert \Delta_k[j + 1]$ of length
$(q + 1) k$. -/
def appendixBDenParams {q : ℕ} (β : Fin q → ℝ) (k j : ℕ) : Fin ((q + 1) * k) → ℝ :=
  fun i ↦
    Fin.append (fun i : Fin (q * k) ↦
      (β ⟨i.1 / k, div_lt_of_lt_mul_right i.2⟩ + j + ((i.1 % k : ℕ) : ℝ)) / k)
      (deltaParams (j + 1) k k)
      (Fin.cast (by ring : (q + 1) * k = q * k + k) i)

/-- Exact positivity of `appendixBNumParams` whenever $\alpha_i > 0$ and $1 \le k$. -/
theorem appendixBNumParams_pos {p : ℕ} {α : Fin p → ℝ} (hα : ∀ i, 0 < α i)
    {k j : ℕ} (hk : 1 ≤ k) (i : Fin (p * k + 1)) :
    0 < appendixBNumParams α k j i := by
  dsimp only [appendixBNumParams]
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · rw [Fin.append_left]
    have hαa := hα ⟨a.1 / k, div_lt_of_lt_mul_right a.2⟩
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hm : (0 : ℝ) ≤ ((a.1 % k : ℕ) : ℝ) := Nat.cast_nonneg _
    exact div_pos (by linarith) (Nat.cast_pos.mpr hk)
  · rw [Fin.append_right]
    have hb0 : b = 0 := Fin.eq_zero b
    subst hb0
    norm_num

/-- Exact positivity of `appendixBDenParams` whenever $\beta_l > 0$ and $1 \le k$. -/
theorem appendixBDenParams_pos {q : ℕ} {β : Fin q → ℝ} (hβ : ∀ l, 0 < β l)
    {k j : ℕ} (hk : 1 ≤ k) (i : Fin ((q + 1) * k)) :
    0 < appendixBDenParams β k j i := by
  dsimp only [appendixBDenParams]
  generalize hi' : Fin.cast (by ring : (q + 1) * k = q * k + k) i = i'
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i'
  · rw [Fin.append_left]
    have hβa := hβ ⟨a.1 / k, div_lt_of_lt_mul_right a.2⟩
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hm : (0 : ℝ) ≤ ((a.1 % k : ℕ) : ℝ) := Nat.cast_nonneg _
    exact div_pos (by linarith) (Nat.cast_pos.mpr hk)
  · rw [Fin.append_right, deltaParams_apply]
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hb : (0 : ℝ) ≤ b.1 := Nat.cast_nonneg _
    exact div_pos (by linarith) (Nat.cast_pos.mpr hk)

/-- Unbundled denominator parameter vector for the $j = 0$ $k$-cat hypergeometric reduction:
$\Delta_k[\beta_1] \Vert \dots \Vert \Delta_k[\beta_q] \Vert \Delta_{k-1}[1]$ of length
$(q + 1) k - 1$ (valid for $k \ge 1$). -/
def appendixBDenParamsZero {q : ℕ} (β : Fin q → ℝ) (k : ℕ) : Fin (q * k + (k - 1)) → ℝ :=
  Fin.append (fun i : Fin (q * k) ↦
    (β ⟨i.1 / k, div_lt_of_lt_mul_right i.2⟩ + ((i.1 % k : ℕ) : ℝ)) / k) (deltaParams 1 k (k - 1))

/-- Exact positivity of `appendixBDenParamsZero` whenever $\beta_l > 0$ and $1 \le k$. -/
theorem appendixBDenParamsZero_pos {q : ℕ} {β : Fin q → ℝ} (hβ : ∀ l, 0 < β l)
    {k : ℕ} (hk : 1 ≤ k) (i : Fin (q * k + (k - 1))) :
    0 < appendixBDenParamsZero β k i := by
  dsimp only [appendixBDenParamsZero]
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · rw [Fin.append_left]
    have hβa := hβ ⟨a.1 / k, div_lt_of_lt_mul_right a.2⟩
    have hm : (0 : ℝ) ≤ ((a.1 % k : ℕ) : ℝ) := Nat.cast_nonneg _
    exact div_pos (by linarith) (Nat.cast_pos.mpr hk)
  · rw [Fin.append_right, deltaParams_apply]
    have hb : (0 : ℝ) ≤ b.1 := Nat.cast_nonneg _
    exact div_pos (by linarith) (Nat.cast_pos.mpr hk)

private lemma prod_fin_div_mod_eval {p : ℕ} (γ : Fin p → ℝ) (k j n : ℕ) (hk : 1 ≤ k) :
    (∏ i : Fin (p * k), (ascPochhammer ℝ n).eval
        ((γ ⟨i.1 / k, div_lt_of_lt_mul_right i.2⟩ + j + ((i.1 % k : ℕ) : ℝ)) / k)) =
      ∏ r : Fin p, ∏ m : Fin k, (ascPochhammer ℝ n).eval ((γ r + j + m.1) / k) := by
  have hk_pos : 0 < k := by omega
  let e : Fin p × Fin k ≃ Fin (p * k) := finProdFinEquiv
  rw [← Fintype.prod_equiv e
    (fun ab : Fin p × Fin k ↦ (ascPochhammer ℝ n).eval ((γ ab.1 + j + ab.2.1) / k))
    (fun i : Fin (p * k) ↦ (ascPochhammer ℝ n).eval
      ((γ ⟨i.1 / k, div_lt_of_lt_mul_right i.2⟩ + j + ((i.1 % k : ℕ) : ℝ)) / k))]
  · rw [Fintype.prod_prod_type]
  · intro ⟨r, m⟩
    have hval : (e (r, m)).1 = r.1 * k + m.1 := by
      simp [e, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
    have hdiv : (e (r, m)).1 / k = r.1 := by
      rw [hval, add_comm (r.1 * k) m.1, Nat.add_mul_div_right _ _ hk_pos,
        Nat.div_eq_of_lt m.2, zero_add]
    have hmod : (e (r, m)).1 % k = m.1 := by
      rw [hval, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt m.2]
    have hr : (⟨(e (r, m)).1 / k, div_lt_of_lt_mul_right (e (r, m)).2⟩ : Fin p) = r :=
      Fin.ext hdiv
    dsimp only
    rw [hr, hmod]

/-- Exact generalized hypergeometric representation of `kHypercatNorm`:
${}_p^k F_q^j(\alpha, \beta; x) = \frac{x^j}{{}_p\rho_q(j)}\,
{}_{pk+1} F_{(q+1)k}(\mathrm{appendixBNumParams}\,\alpha\,k\,j,
\mathrm{appendixBDenParams}\,\beta\,k\,j; (x k^{p - q - 1})^k)$. -/
theorem kHypercatNorm_eq_genHypergeomReal {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ)
    {k : ℕ} (hk : 1 ≤ k) (j : ℕ) (x : ℝ) :
    kHypercatNorm α β k j x =
      (x ^ j / hypergeomRho α β j) *
        genHypergeomReal (appendixBNumParams α k j) (appendixBDenParams β k j)
          ((x * (k : ℝ) ^ ((p : ℤ) - (q : ℤ) - 1)) ^ k) := by
  rw [kHypercatNorm_def, genHypergeomReal_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrho_step := hypergeomRho_div_mul_k α β hk (j := j) n
  have hnum_eval :
      (∏ i : Fin (p * k + 1), (ascPochhammer ℝ n).eval (appendixBNumParams α k j i)) =
        (n.factorial : ℝ) *
          ∏ r : Fin p, ∏ m : Fin k, (ascPochhammer ℝ n).eval ((α r + j + m.1) / k) := by
    rw [Fin.prod_univ_castSucc]
    have hlast : (ascPochhammer ℝ n).eval (appendixBNumParams α k j (Fin.last (p * k))) =
        (n.factorial : ℝ) := by
      have happ : appendixBNumParams α k j (Fin.last (p * k)) = 1 := by
        dsimp only [appendixBNumParams]
        have hfl : Fin.last (p * k) = Fin.natAdd (p * k) 0 := by ext; simp
        rw [hfl, Fin.append_right]
        simp
      rw [happ, ascPochhammer_eval_one_real]
    have hfront :
        (∏ i : Fin (p * k), (ascPochhammer ℝ n).eval
          (appendixBNumParams α k j i.castSucc)) =
          ∏ r : Fin p, ∏ m : Fin k, (ascPochhammer ℝ n).eval ((α r + j + m.1) / k) := by
      rw [← prod_fin_div_mod_eval α k j n hk]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [appendixBNumParams]
      have hcs : i.castSucc = Fin.castAdd 1 i := rfl
      rw [hcs, Fin.append_left]
    rw [hfront, hlast, mul_comm]
  have hden_eval :
      (∏ i : Fin ((q + 1) * k), (ascPochhammer ℝ n).eval (appendixBDenParams β k j i)) =
        (∏ s : Fin q, ∏ m : Fin k, (ascPochhammer ℝ n).eval ((β s + j + m.1) / k)) *
          ∏ m : Fin k, (ascPochhammer ℝ n).eval ((((j + 1 : ℕ) : ℝ) + m.1) / k) := by
    have hcast : q * k + k = (q + 1) * k := by ring
    rw [← Fintype.prod_equiv (Fin.castOrderIso hcast).toEquiv
      (fun i : Fin (q * k + k) ↦ (ascPochhammer ℝ n).eval
        (appendixBDenParams β k j ((Fin.castOrderIso hcast) i)))
      (fun i : Fin ((q + 1) * k) ↦ (ascPochhammer ℝ n).eval (appendixBDenParams β k j i))
      (fun _ ↦ rfl)]
    rw [Fin.prod_univ_add]
    have hfront :
        (∏ i : Fin (q * k), (ascPochhammer ℝ n).eval
          (appendixBDenParams β k j ((Fin.castOrderIso hcast) (Fin.castAdd k i)))) =
          ∏ s : Fin q, ∏ m : Fin k, (ascPochhammer ℝ n).eval ((β s + j + m.1) / k) := by
      rw [← prod_fin_div_mod_eval β k j n hk]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [appendixBDenParams]
      have hc : Fin.cast (by ring : (q + 1) * k = q * k + k)
          ((Fin.castOrderIso hcast) (Fin.castAdd k i)) = Fin.castAdd k i := by
        ext; simp
      rw [hc, Fin.append_left]
    have hback :
        (∏ m : Fin k, (ascPochhammer ℝ n).eval
          (appendixBDenParams β k j ((Fin.castOrderIso hcast) (Fin.natAdd (q * k) m)))) =
          ∏ m : Fin k, (ascPochhammer ℝ n).eval ((((j + 1 : ℕ) : ℝ) + m.1) / k) := by
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      dsimp only [appendixBDenParams]
      have hc : Fin.cast (by ring : (q + 1) * k = q * k + k)
          ((Fin.castOrderIso hcast) (Fin.natAdd (q * k) m)) = Fin.natAdd (q * k) m := by
        ext; simp
      rw [hc, Fin.append_right, deltaParams_apply]
      have hj1 : ((j : ℝ) + 1 + m.1) / k = (((j + 1 : ℕ) : ℝ) + m.1) / k := by
        push_cast; ring
      rw [hj1]
    rw [hfront, hback]
  have hrho_gen :
      hypergeomRho (appendixBNumParams α k j) (appendixBDenParams β k j) n =
        ((n.factorial : ℝ) *
          (∏ s : Fin q, ∏ m : Fin k, (ascPochhammer ℝ n).eval ((β s + j + m.1) / k)) *
          ∏ m : Fin k, (ascPochhammer ℝ n).eval ((((j + 1 : ℕ) : ℝ) + m.1) / k)) /
          ((n.factorial : ℝ) *
            ∏ r : Fin p, ∏ m : Fin k, (ascPochhammer ℝ n).eval ((α r + j + m.1) / k)) := by
    rw [hypergeomRho_def, hnum_eval, hden_eval]
    ring
  rw [hrho_step, hrho_gen]
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpow_x : x ^ (n * k + j) = x ^ j * (x ^ k) ^ n := by
    rw [pow_add, mul_comm n k, pow_mul, mul_comm]
  have hpow_k : ((x * (k : ℝ) ^ ((p : ℤ) - (q : ℤ) - 1)) ^ k) ^ n =
      (x ^ k) ^ n * (k : ℝ) ^ (((p : ℤ) - (q : ℤ) - 1) * (n * k : ℕ)) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← zpow_natCast ((k : ℝ) ^ _),
      ← zpow_mul, ← zpow_natCast ((k : ℝ) ^ _), ← zpow_mul]
    congr 2
    push_cast
    ring
  rw [hpow_x, hpow_k]
  have hk_neg : (k : ℝ) ^ ((q + 1 - p : ℤ) * n * k) =
      ((k : ℝ) ^ (((p : ℤ) - (q : ℤ) - 1) * (n * k : ℕ)))⁻¹ := by
    rw [← zpow_neg]
    congr 1
    push_cast
    ring
  rw [hk_neg]
  field_simp

/-- At $j = 0$, the unit parameter $1$ in the numerator cancels the final denominator parameter
$k/k = 1$, giving
${}_p^k F_q^0(\alpha, \beta; x) =
{}_{pk} F_{(q+1)k-1}(\mathrm{appendixBNumParams}\, \alpha\, k\, 0|_{\mathrm{front}},
\mathrm{appendixBDenParamsZero}\, \beta\, k; (x k^{p - q - 1})^k)$. -/
theorem kHypercatNorm_zero_eq_genHypergeomReal {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ)
    {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    kHypercatNorm α β k 0 x =
      genHypergeomReal
        (fun i : Fin (p * k) ↦
          (α ⟨i.1 / k, div_lt_of_lt_mul_right i.2⟩ + ((i.1 % k : ℕ) : ℝ)) / k)
        (appendixBDenParamsZero β k)
        ((x * (k : ℝ) ^ ((p : ℤ) - (q : ℤ) - 1)) ^ k) := by
  rw [kHypercatNorm_eq_genHypergeomReal α β hk 0 x, pow_zero, hypergeomRho_zero, div_one, one_mul,
    genHypergeomReal_def, genHypergeomReal_def]
  refine tsum_congr fun n ↦ ?_
  congr 1
  rw [hypergeomRho_def, hypergeomRho_def]
  have hk_pos : 0 < k := by omega
  have hnum :
      (∏ i : Fin (p * k + 1), (ascPochhammer ℝ n).eval (appendixBNumParams α k 0 i)) =
        (n.factorial : ℝ) *
          ∏ i : Fin (p * k), (ascPochhammer ℝ n).eval
            ((α ⟨i.1 / k, div_lt_of_lt_mul_right i.2⟩ + ((i.1 % k : ℕ) : ℝ)) / k) := by
    rw [Fin.prod_univ_castSucc]
    have hlast : (ascPochhammer ℝ n).eval (appendixBNumParams α k 0 (Fin.last (p * k))) =
        (n.factorial : ℝ) := by
      have happ : appendixBNumParams α k 0 (Fin.last (p * k)) = 1 := by
        dsimp only [appendixBNumParams]
        have hfl : Fin.last (p * k) = Fin.natAdd (p * k) 0 := by ext; simp
        rw [hfl, Fin.append_right]
        simp
      rw [happ, ascPochhammer_eval_one_real]
    have hfront :
        (∏ i : Fin (p * k), (ascPochhammer ℝ n).eval (appendixBNumParams α k 0 i.castSucc)) =
          ∏ i : Fin (p * k), (ascPochhammer ℝ n).eval
            ((α ⟨i.1 / k, div_lt_of_lt_mul_right i.2⟩ + ((i.1 % k : ℕ) : ℝ)) / k) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [appendixBNumParams]
      have hcs : i.castSucc = Fin.castAdd 1 i := rfl
      rw [hcs, Fin.append_left]
      simp
    rw [hfront, hlast, mul_comm]
  have hden :
      (∏ i : Fin ((q + 1) * k), (ascPochhammer ℝ n).eval (appendixBDenParams β k 0 i)) =
        (n.factorial : ℝ) *
          ∏ i : Fin (q * k + (k - 1)), (ascPochhammer ℝ n).eval (appendixBDenParamsZero β k i) := by
    have hcast1 : q * k + k = (q + 1) * k := by ring
    have hsplit_den :
        (∏ i : Fin ((q + 1) * k), (ascPochhammer ℝ n).eval (appendixBDenParams β k 0 i)) =
          (∏ i : Fin (q * k), (ascPochhammer ℝ n).eval
            ((β ⟨i.1 / k, div_lt_of_lt_mul_right i.2⟩ + ((i.1 % k : ℕ) : ℝ)) / k)) *
            ∏ m : Fin k, (ascPochhammer ℝ n).eval ((((0 + 1 : ℕ) : ℝ) + m.1) / k) := by
      rw [← Fintype.prod_equiv (Fin.castOrderIso hcast1).toEquiv
        (fun i : Fin (q * k + k) ↦ (ascPochhammer ℝ n).eval
          (appendixBDenParams β k 0 ((Fin.castOrderIso hcast1) i)))
        (fun i : Fin ((q + 1) * k) ↦ (ascPochhammer ℝ n).eval (appendixBDenParams β k 0 i))
        (fun _ ↦ rfl), Fin.prod_univ_add]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp only [appendixBDenParams]
        have hc : Fin.cast (by ring : (q + 1) * k = q * k + k)
            ((Fin.castOrderIso hcast1) (Fin.castAdd k i)) = Fin.castAdd k i := by
          ext; simp
        rw [hc, Fin.append_left]
        simp
      · refine Finset.prod_congr rfl fun m _ ↦ ?_
        dsimp only [appendixBDenParams]
        have hc : Fin.cast (by ring : (q + 1) * k = q * k + k)
            ((Fin.castOrderIso hcast1) (Fin.natAdd (q * k) m)) = Fin.natAdd (q * k) m := by
          ext; simp
        rw [hc, Fin.append_right, deltaParams_apply]
        simp
    have hsplit_zero :
        (∏ i : Fin (q * k + (k - 1)), (ascPochhammer ℝ n).eval (appendixBDenParamsZero β k i)) =
          (∏ i : Fin (q * k), (ascPochhammer ℝ n).eval
            ((β ⟨i.1 / k, div_lt_of_lt_mul_right i.2⟩ + ((i.1 % k : ℕ) : ℝ)) / k)) *
            ∏ m : Fin (k - 1), (ascPochhammer ℝ n).eval ((1 + (m.1 : ℝ)) / k) := by
      rw [Fin.prod_univ_add]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp only [appendixBDenParamsZero]
        rw [Fin.append_left]
      · refine Finset.prod_congr rfl fun m _ ↦ ?_
        dsimp only [appendixBDenParamsZero]
        rw [Fin.append_right, deltaParams_apply]
    have hcast_k : (k - 1) + 1 = k := Nat.sub_add_cancel hk
    have hk_prod :
        (∏ m : Fin k, (ascPochhammer ℝ n).eval ((((0 + 1 : ℕ) : ℝ) + m.1) / k)) =
          (∏ m : Fin (k - 1), (ascPochhammer ℝ n).eval ((1 + (m.1 : ℝ)) / k)) *
            (n.factorial : ℝ) := by
      rw [← Fintype.prod_equiv (Fin.castOrderIso hcast_k).toEquiv
        (fun m : Fin ((k - 1) + 1) ↦ (ascPochhammer ℝ n).eval
          ((((0 + 1 : ℕ) : ℝ) + ((Fin.castOrderIso hcast_k) m).1) / k))
        (fun m : Fin k ↦ (ascPochhammer ℝ n).eval ((((0 + 1 : ℕ) : ℝ) + m.1) / k))
        (fun _ ↦ rfl), Fin.prod_univ_castSucc]
      have hlast_k :
          (ascPochhammer ℝ n).eval ((((0 + 1 : ℕ) : ℝ) + ((Fin.castOrderIso hcast_k)
            (Fin.last (k - 1))).1) / k) = (n.factorial : ℝ) := by
        have hk_div : ((((0 + 1 : ℕ) : ℝ) + ((Fin.castOrderIso hcast_k) (Fin.last (k - 1))).1) /
            k) = 1 := by
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hval : ((Fin.castOrderIso hcast_k) (Fin.last (k - 1))).1 = k - 1 := rfl
          rw [hval]
          have h1k : ((1 + (k - 1) : ℕ) : ℝ) = (k : ℝ) := by
            exact_mod_cast (by omega : 1 + (k - 1) = k)
          calc
            ((((0 + 1 : ℕ) : ℝ) + ((k - 1 : ℕ) : ℝ)) / (k : ℝ)) =
                ((1 + (k - 1) : ℕ) : ℝ) / (k : ℝ) := by push_cast; ring
            _ = (k : ℝ) / (k : ℝ) := by rw [h1k]
            _ = 1 := div_self hk_ne
        rw [hk_div, ascPochhammer_eval_one_real]
      rw [hlast_k]
      congr 1
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      simp
    rw [hsplit_den, hsplit_zero, hk_prod]
    ring
  rw [hnum, hden]
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

/-! ### 2. Specializations Eqs. (30)--(32) and Counterexamples -/

/-- Canonical ($p = q = 0$) $k$-cat normalization identity with exact $1/k$ prefactor:
for $0 \le j < k$,
${}_0^k F_0^j(\cdot, \cdot; x) = \frac{1}{k} \sum_{l=0}^{k-1} e^{-2\pi i j l / k}
\exp(x e^{2\pi i l / k})$. -/
theorem canonical_kHypercatNorm_eq_re_sum {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) (x : ℝ) :
    (kHypercatNorm (p := 0) (q := 0) ![] ![] k j x : ℂ) =
      (1 / (k : ℂ)) * ∑ l ∈ Finset.range k,
        Complex.exp (-2 * Real.pi * Complex.I * j * l / k) *
          Complex.exp ((x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * l / k)) := by
  have hsum_series : ∀ l : ℕ,
      Summable (fun n : ℕ ↦
        Complex.exp (-2 * Real.pi * Complex.I * j * l / k) *
          (((x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * l / k)) ^ n /
            (n.factorial : ℂ))) := by
    intro l
    have hexp_s : Summable (fun n : ℕ ↦
        ((x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * l / k)) ^ n / (n.factorial : ℂ)) := by
      have h0 := (NormedSpace.expSeries_div_hasSum_exp
        ((x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * l / k))).summable
      simpa only [div_eq_mul_inv] using h0
    exact hexp_s.mul_left _
  have hexp_eq : ∀ l : ℕ,
      Complex.exp ((x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * l / k)) =
        ∑' n : ℕ, ((x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * l / k)) ^ n /
          (n.factorial : ℂ) := by
    intro l
    have h0 := (NormedSpace.expSeries_div_hasSum_exp
      ((x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * l / k))).tsum_eq.symm
    rw [← Complex.exp_eq_exp_ℂ] at h0
    exact h0
  have hsum_swap :
      (∑ l ∈ Finset.range k,
          Complex.exp (-2 * Real.pi * Complex.I * j * l / k) *
            Complex.exp ((x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * l / k))) =
        ∑' n : ℕ, ∑ l ∈ Finset.range k,
          Complex.exp (-2 * Real.pi * Complex.I * j * l / k) *
            (((x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * l / k)) ^ n /
              (n.factorial : ℂ)) := by
    simp_rw [hexp_eq, ← tsum_mul_left]
    exact (Summable.tsum_finsetSum (fun l _ ↦ hsum_series l)).symm
  have hinner : ∀ n : ℕ,
      (∑ l ∈ Finset.range k,
          Complex.exp (-2 * Real.pi * Complex.I * j * l / k) *
            (((x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * l / k)) ^ n /
              (n.factorial : ℂ))) =
        (if n % k = j % k then (k : ℂ) else 0) * ((x : ℂ) ^ n / (n.factorial : ℂ)) := by
    intro n
    have hterm : ∀ l ∈ Finset.range k,
        Complex.exp (-2 * Real.pi * Complex.I * j * l / k) *
            (((x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * l / k)) ^ n /
              (n.factorial : ℂ)) =
          (Complex.exp (-2 * Real.pi * Complex.I * j * l / k) *
              Complex.exp (2 * Real.pi * Complex.I * n * l / k)) *
            ((x : ℂ) ^ n / (n.factorial : ℂ)) := by
      intro l _
      rw [mul_pow, ← Complex.exp_nat_mul]
      have hexp : (n : ℂ) * (2 * Real.pi * Complex.I * l / k) =
          2 * Real.pi * Complex.I * n * l / k := by ring
      rw [hexp]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_exp_neg_mul_exp_eq hk n j]
  rw [hsum_swap]
  simp_rw [hinner]
  have hne : NeZero k := ⟨by omega⟩
  let hequiv : ℕ × Fin k ≃ ℕ := (Nat.divModEquiv k).symm
  let G : ℕ → ℂ := fun n ↦
    (if n % k = j % k then (k : ℂ) else 0) * ((x : ℂ) ^ n / (n.factorial : ℂ))
  have hG_sum : Summable G := by
    have hbd : Summable (fun n : ℕ ↦ (k : ℝ) * (‖(x : ℂ)‖ ^ n / (n.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial ‖(x : ℂ)‖).mul_left (k : ℝ)
    refine Summable.of_norm_bounded hbd fun n ↦ ?_
    dsimp only [G]
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    split_ifs
    · simp
    · have hnonneg : 0 ≤ (k : ℝ) * (‖(x : ℂ)‖ ^ n / (n.factorial : ℝ)) := by positivity
      simpa using hnonneg
  have hprod : (∑' p : ℕ × Fin k, G (hequiv p)) = ∑' n : ℕ, G n := hequiv.tsum_eq G
  have hsum_prod : Summable (fun p : ℕ × Fin k ↦ G (hequiv p)) :=
    (hequiv.summable_iff).mpr hG_sum
  have hswap_prod : Summable (fun p : Fin k × ℕ ↦ G (hequiv p.swap)) :=
    (Equiv.prodComm (Fin k) ℕ).summable_iff.mpr hsum_prod
  have htsum_swap : (∑' p : ℕ × Fin k, G (hequiv p)) =
      ∑' p : Fin k × ℕ, G (hequiv p.swap) :=
    ((Equiv.prodComm (Fin k) ℕ).tsum_eq (fun p : ℕ × Fin k ↦ G (hequiv p))).symm
  have hsplit : (∑' n : ℕ, G n) = ∑ r : Fin k, ∑' n : ℕ, G (n * k + r.1) := by
    rw [← hprod, htsum_swap, hswap_prod.tsum_prod' (fun r ↦ hswap_prod.prod_factor r),
      tsum_fintype]
    refine Finset.sum_congr rfl fun r _ ↦ tsum_congr fun n ↦ ?_
    rfl
  change _ = (1 / (k : ℂ)) * ∑' n : ℕ, G n
  have htsum_G : ∑' n : ℕ, G n =
      (k : ℂ) * ∑' n : ℕ, (x : ℂ) ^ (n * k + j % k) / ((n * k + j % k).factorial : ℂ) := by
    rw [hsplit, Finset.sum_eq_single ⟨j % k, Nat.mod_lt j hk⟩]
    · have hGj : ∀ n : ℕ, G (n * k + j % k) =
          (k : ℂ) * ((x : ℂ) ^ (n * k + j % k) / ((n * k + j % k).factorial : ℂ)) := by
        intro n
        dsimp only [G]
        have hmod : (n * k + j % k) % k = j % k := by
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
        simp [hmod]
      simp_rw [hGj, tsum_mul_left]
    · intro r _ hrj
      have hGr : ∀ n : ℕ, G (n * k + r.1) = 0 := by
        intro n
        dsimp only [G]
        have hmod : (n * k + r.1) % k ≠ j % k := by
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
          exact fun h ↦ hrj (Fin.ext h)
        split_ifs with heq
        · exact False.elim (hmod heq)
        · exact zero_mul _
      simp only [hGr, tsum_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [htsum_G]
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcancel : (1 / (k : ℂ)) * ((k : ℂ) *
      ∑' n : ℕ, (x : ℂ) ^ (n * k + j % k) / ((n * k + j % k).factorial : ℂ)) =
      ∑' n : ℕ, (x : ℂ) ^ (n * k + j % k) / ((n * k + j % k).factorial : ℂ) := by
    field_simp
  rw [hcancel, Nat.mod_eq_of_lt hjk, ← kHypercatSeries_ofReal, kHypercatSeries_def]
  refine tsum_congr fun n ↦ ?_
  rw [hypergeomRho_empty_empty]
  simp

/-- Sharpness counterexample for omitting the $1/k$ prefactor in the canonical $k$-cat
exponential sum: omitting $1/k$ gives $k = 2$ instead of $1$ at $k = 2, j = 0, x = 0$. -/
theorem not_canonical_kHypercatNorm_eq_sum_without_inv_k :
    (kHypercatNorm (p := 0) (q := 0) ![] ![] 2 0 0 : ℂ) ≠
      ∑ l ∈ Finset.range 2,
        Complex.exp (-2 * Real.pi * Complex.I * 0 * l / 2) *
          Complex.exp ((0 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * l / 2)) := by
  rw [kHypercatNorm_at_zero ![] ![] (by decide : 1 ≤ 2) 0]
  simp

/-- Special $k = 2$ canonical cat normalizations:
${}_0^2 F_0^0(\cdot, \cdot; x) = \cosh x$ and ${}_0^2 F_0^1(\cdot, \cdot; x) = \sinh x$. -/
theorem canonical_k2_j0_kHypercatNorm (x : ℝ) :
    kHypercatNorm (p := 0) (q := 0) ![] ![] 2 0 x = Real.cosh x := by
  have h1 : (kHypercatNorm (p := 0) (q := 0) ![] ![] 2 0 x : ℂ) = Complex.cosh x := by
    rw [canonical_kHypercatNorm_eq_re_sum (by decide : 1 ≤ 2) (by decide : 0 < 2) x,
      Finset.sum_range_succ, Finset.sum_range_one]
    have harg1 : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ) =
        Real.pi * Complex.I := by
      push_cast; ring
    have h1' : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) =
        -1 := by
      rw [harg1, Complex.exp_pi_mul_I]
    have h1'' : Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ)) = -1 := by
      simpa using h1'
    simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one, one_mul,
      Nat.cast_one]
    rw [h1'', mul_neg_one, Complex.cosh]
    ring
  rw [← Complex.ofReal_cosh] at h1
  exact Complex.ofReal_injective h1

/-- Odd canonical $k = 2, j = 1$ normalization ${}_0^2 F_0^1(\cdot, \cdot; x) = \sinh x$. -/
theorem canonical_k2_j1_kHypercatNorm (x : ℝ) :
    kHypercatNorm (p := 0) (q := 0) ![] ![] 2 1 x = Real.sinh x := by
  have h1 : (kHypercatNorm (p := 0) (q := 0) ![] ![] 2 1 x : ℂ) = Complex.sinh x := by
    rw [canonical_kHypercatNorm_eq_re_sum (by decide : 1 ≤ 2) (by decide : 1 < 2) x,
      Finset.sum_range_succ, Finset.sum_range_one]
    have h1' : Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ)) = -1 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I := by
        norm_num; ring
      rw [harg, Complex.exp_pi_mul_I]
    have hm1 : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) / ((2 : ℕ) : ℂ)) = -1 := by
      have harg : -(2 * (Real.pi : ℂ) * Complex.I) / ((2 : ℕ) : ℂ) = -(Real.pi * Complex.I) := by
        norm_num; ring
      rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one, one_mul,
      Nat.cast_one, neg_mul]
    rw [h1', hm1, mul_neg_one, Complex.sinh]
    ring
  rw [← Complex.ofReal_sinh] at h1
  exact Complex.ofReal_injective h1

/-- Perelomov $SU(1,1)$ $k$-cat normalization identity:
${}_1^k F_0^j(2s, \cdot; x) = \frac{(2s)_j x^j}{j!}\,
{}_{k+1} F_k(\mathrm{appendixBNumParams}\, ![2s]\, k\, j,
\mathrm{appendixBDenParams}\, ![]\, k\, j; x^k)$. -/
theorem perelomov_kHypercatNorm_eq_genHypergeomReal (s : ℝ) {k : ℕ} (hk : 1 ≤ k) (j : ℕ)
    (x : ℝ) :
    kHypercatNorm ![2 * s] ![] k j x =
      ((ascPochhammer ℝ j).eval (2 * s) * x ^ j / j.factorial) *
        genHypergeomReal (appendixBNumParams ![2 * s] k j) (appendixBDenParams ![] k j)
          (x ^ k) := by
  have h := kHypercatNorm_eq_genHypergeomReal ![2 * s] ![] hk j x
  have hpow : (x * (k : ℝ) ^ (((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 1)) ^ k = x ^ k := by
    have h0 : ((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 1 = 0 := by norm_num
    rw [h0, zpow_zero, mul_one]
  rw [h, hpow, hypergeomRho_singleton_empty]
  rw [div_div_eq_mul_div, mul_comm (x ^ j) _, div_mul_eq_mul_div]

/-- Repaired $k = 2, j = 1$ Perelomov $SU(1,1)$ normalization:
${}_1^2 F_0^1(2s, \cdot; x) = 2 s x \, {}_2 F_1(s + 1/2, s + 1; 3/2; x^2)$ (carrying the missing
$2 s x$ prefactor). -/
theorem perelomov_k2_j1_kHypercatNorm (s x : ℝ) :
    kHypercatNorm ![2 * s] ![] 2 1 x =
      (2 * s * x) * genHypergeomReal ![s + 1 / 2, s + 1] ![3 / 2] (x ^ 2) := by
  have h := perelomov_kHypercatNorm_eq_genHypergeomReal s (by decide : 1 ≤ 2) 1 x
  rw [h, ascPochhammer_one, Polynomial.eval_X, Nat.factorial_one, Nat.cast_one, pow_one, div_one,
    genHypergeomReal_def, genHypergeomReal_def]
  rw [show (2 * s * x) * ∑' n : ℕ, (x ^ 2) ^ n / hypergeomRho ![s + 1 / 2, s + 1] ![3 / 2] n =
      ∑' n : ℕ, (2 * s * x) * ((x ^ 2) ^ n / hypergeomRho ![s + 1 / 2, s + 1] ![3 / 2] n) from
    tsum_mul_left.symm]
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  congr 1
  have hnum :
      (∏ i : Fin (1 * 2 + 1), (ascPochhammer ℝ n).eval (appendixBNumParams ![2 * s] 2 1 i)) =
        (n.factorial : ℝ) *
          (ascPochhammer ℝ n).eval (s + 1 / 2) * (ascPochhammer ℝ n).eval (s + 1) := by
    rw [Fin.prod_univ_three]
    have ha0 : appendixBNumParams ![2 * s] 2 1 0 = s + 1 / 2 := by
      dsimp only [appendixBNumParams]
      have h0 : (0 : Fin (1 * 2 + 1)) = Fin.castAdd 1 0 := rfl
      rw [h0, Fin.append_left]
      simp; ring
    have ha1 : appendixBNumParams ![2 * s] 2 1 1 = s + 1 := by
      dsimp only [appendixBNumParams]
      have h1 : (1 : Fin (1 * 2 + 1)) = Fin.castAdd 1 1 := rfl
      rw [h1, Fin.append_left]
      have h0 : (⟨(1 : Fin (1 * 2)).1 / 2, div_lt_of_lt_mul_right (1 : Fin (1 * 2)).2⟩ : Fin 1) =
          0 := by
        ext; decide
      have hm1 : (1 : Fin (1 * 2)).1 % 2 = 1 := rfl
      rw [h0, hm1]
      simp; ring
    have ha2 : appendixBNumParams ![2 * s] 2 1 2 = 1 := by
      dsimp only [appendixBNumParams]
      have h2 : (2 : Fin (1 * 2 + 1)) = Fin.natAdd (1 * 2) 0 := rfl
      rw [h2, Fin.append_right]
      rfl
    rw [ha0, ha1, ha2, ascPochhammer_eval_one_real]
    ring
  have hden :
      (∏ i : Fin ((0 + 1) * 2), (ascPochhammer ℝ n).eval (appendixBDenParams ![] 2 1 i)) =
        (n.factorial : ℝ) * (ascPochhammer ℝ n).eval (3 / 2) := by
    rw [Fin.prod_univ_two]
    have hb0 : appendixBDenParams ![] 2 1 0 = 1 := by
      dsimp only [appendixBDenParams]
      have h0 : Fin.cast (by ring : (0 + 1) * 2 = 0 * 2 + 2) (0 : Fin ((0 + 1) * 2)) =
          Fin.natAdd (0 * 2) 0 := rfl
      rw [h0, Fin.append_right, deltaParams_apply]
      norm_num
    have hb1 : appendixBDenParams ![] 2 1 1 = 3 / 2 := by
      dsimp only [appendixBDenParams]
      have h1 : Fin.cast (by ring : (0 + 1) * 2 = 0 * 2 + 2) (1 : Fin ((0 + 1) * 2)) =
          Fin.natAdd (0 * 2) 1 := rfl
      rw [h1, Fin.append_right, deltaParams_apply]
      norm_num
    rw [hb0, hb1, ascPochhammer_eval_one_real]
  rw [hypergeomRho_def, hypergeomRho_def, hnum, hden]
  have hcard1 : (∏ i : Fin 2, (ascPochhammer ℝ n).eval (![s + 1 / 2, s + 1] i)) =
      (ascPochhammer ℝ n).eval (s + 1 / 2) * (ascPochhammer ℝ n).eval (s + 1) := by
    rw [Fin.prod_univ_two]; rfl
  have hcard2 : (∏ i : Fin 1, (ascPochhammer ℝ n).eval (![3 / 2] i)) =
      (ascPochhammer ℝ n).eval (3 / 2) := by
    rw [Fin.prod_univ_one]; rfl
  rw [hcard1, hcard2]
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

/-- Counterexample for the $k = 2, j = 1$ Perelomov display omitting $2 s x$: at
$s = 1/2, x = 1/4$, ${}_1^2 F_0^1(1, \cdot; 1/4) = 4/15 \ne 16/15 = {}_2 F_1(1, 3/2; 3/2; 1/16)$. -/
theorem perelomov_k2_j1_unscaled_ne :
    kHypercatNorm ![1] ![] 2 1 (1 / 4) ≠
      genHypergeomReal ![1, 3 / 2] ![3 / 2] ((1 / 4) ^ 2) := by
  have h1 : kHypercatNorm ![1] ![] 2 1 (1 / 4) = 4 / 15 := by
    have h := perelomov_k2_j1_kHypercatNorm (1 / 2) (1 / 4)
    have h12 : (2 * (1 / 2 : ℝ)) = 1 := by norm_num
    rw [h12] at h
    have hgeom : genHypergeomReal ![(1 / 2 : ℝ) + 1 / 2, (1 / 2 : ℝ) + 1] ![3 / 2] ((1 / 4) ^ 2) =
        16 / 15 := by
      rw [genHypergeomReal_def]
      have hterm : ∀ n : ℕ, ((1 / 4 : ℝ) ^ 2) ^ n /
          hypergeomRho ![(1 / 2 : ℝ) + 1 / 2, (1 / 2 : ℝ) + 1] ![3 / 2] n =
          (1 / 16 : ℝ) ^ n := by
        intro n
        rw [hypergeomRho_def, Fin.prod_univ_two, Fin.prod_univ_one]
        have h1_1 : (![(1 / 2 : ℝ) + 1 / 2, (1 / 2 : ℝ) + 1] 0) = 1 := by norm_num
        have h1_2 : (![(1 / 2 : ℝ) + 1 / 2, (1 / 2 : ℝ) + 1] 1) = 3 / 2 := by norm_num
        have h32 : (![(3 / 2 : ℝ)] 0) = 3 / 2 := rfl
        rw [h1_1, h1_2, h32, ascPochhammer_eval_one_real]
        have hpoch32 : (ascPochhammer ℝ n).eval (3 / 2) ≠ 0 :=
          (ascPochhammer_pos n (3 / 2) (by norm_num)).ne'
        have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have h116 : (1 / 4 : ℝ) ^ 2 = 1 / 16 := by norm_num
        rw [h116]
        field_simp
      simp_rw [hterm]
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    rw [h, hgeom]
    norm_num
  have h2 : genHypergeomReal ![1, 3 / 2] ![3 / 2] ((1 / 4) ^ 2) = 16 / 15 := by
    rw [genHypergeomReal_def]
    have hterm : ∀ n : ℕ, ((1 / 4 : ℝ) ^ 2) ^ n / hypergeomRho ![1, 3 / 2] ![3 / 2] n =
        (1 / 16 : ℝ) ^ n := by
      intro n
      rw [hypergeomRho_def, Fin.prod_univ_two, Fin.prod_univ_one]
      have hpoch32 : (ascPochhammer ℝ n).eval (3 / 2) ≠ 0 :=
        (ascPochhammer_pos n (3 / 2) (by norm_num)).ne'
      have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [show (![1, 3 / 2] : Fin 2 → ℝ) 0 = 1 from rfl,
        show (![1, 3 / 2] : Fin 2 → ℝ) 1 = 3 / 2 from rfl,
        show (![3 / 2] : Fin 1 → ℝ) 0 = 3 / 2 from rfl, ascPochhammer_eval_one_real]
      have h116 : (1 / 4 : ℝ) ^ 2 = 1 / 16 := by norm_num
      rw [h116]
      field_simp
    simp_rw [hterm]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [h1, h2]
  norm_num

/-- Susskind--Glogower $k$-cat normalization:
for $s = 1/2$ ($\alpha_1 = 1$), $0 \le x < 1$, and $1 \le k$,
${}_1^k F_0^j(1, \cdot; x) = \frac{x^j}{1 - x^k}$. -/
theorem susskindGlogower_kHypercatNorm_eq_div {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    kHypercatNorm ![1] ![] k j x = x ^ j / (1 - x ^ k) := by
  rw [kHypercatNorm_def]
  have hterm : ∀ n : ℕ, x ^ (n * k + j) / hypergeomRho ![1] ![] (n * k + j) =
      x ^ j * (x ^ k) ^ n := by
    intro n
    rw [hypergeomRho_singleton_empty, ascPochhammer_eval_one_real]
    have hne : (((n * k + j).factorial : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [div_self hne, div_one, pow_add, mul_comm n k, pow_mul, mul_comm]
  simp_rw [hterm, tsum_mul_left]
  rw [tsum_geometric_of_lt_one (pow_nonneg hx0 k) (pow_lt_one₀ hx0 hx1 (by omega)),
    ← div_eq_mul_inv]

end Papers.arxiv_1910_08180
end

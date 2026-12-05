module

public import Papers.arxiv_1909_10118.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.CircleAverage

/-!
# Logarithmic-Derivative Sublevel Measure Bounds and Komarov's Inequality

Sublevel measure estimates on `[-1, 1]` for logarithmic derivatives of polynomials with zeros in
the closed upper unit half-disk, the degree-zero boundary counterexample, and Komarov's reverse
Markov inequality for Tamás Erdélyi, *Turán-type reverse Markov inequalities for polynomials with
restricted zeros* (`arXiv:1909.10118v1`), formalized under standard Lean axioms inside
`namespace Papers.arxiv_1909_10118`:

1. **Logarithmic-derivative sublevel set** (`logDerivSublevelIcc`) on `[-1, 1]`, guarding roots
   explicitly against division by zero, with measurability, monotonicity, and Lebesgue measure
   equivalence to the unguarded quotient and product formulations when `Q ≠ 0`.
2. **Govorov–Lapenko sublevel measure bounds**
   (`setIntegral_inv_one_add_sq_logDerivSublevelIcc_le`, `volumeReal_logDerivSublevelIcc_le`,
   `volumeReal_logDerivSublevelIcc_lt_sixteen_pi`, `volume_logDerivSublevelIcc_lt_sixteen_pi`,
   `volumeReal_logDerivSublevelIcc_lt`, `volume_logDerivSublevelIcc_lt`), proved via the shifted
   Cayley disk mean-value identity and dominated convergence for `1 ≤ n`.
3. **Degree-zero boundary counterexample** (`not_volumeReal_logDerivSublevelIcc_lt_zero`) at
   `Q = 1 ∈ restrictedUpperHalfDiskComplex 0 0` and `δ = 1 / 200`.
4. **Komarov's reverse Markov inequality on `[-1, 1]`** (`komarov_Icc_supNorm_le`,
   `komarov_Icc_supNorm_le_real`) with constant `2 / (3 * √(210 * e))` for all `n : ℕ`.

## Main declarations

* `logDerivSublevelIcc`, `mem_logDerivSublevelIcc_iff`, `logDerivSublevelIcc_subset_Icc`,
  `logDerivSublevelIcc_mono`, `measurableSet_logDerivSublevelIcc`,
  `volume_logDerivSublevelIcc_eq_div`, `volume_logDerivSublevelIcc_eq_mul`.
* `setIntegral_inv_one_add_sq_logDerivSublevelIcc_le`, `volumeReal_logDerivSublevelIcc_le`,
  `volumeReal_logDerivSublevelIcc_lt_sixteen_pi`, `volume_logDerivSublevelIcc_lt_sixteen_pi`,
  `volumeReal_logDerivSublevelIcc_lt`, `volume_logDerivSublevelIcc_lt`.
* `not_volumeReal_logDerivSublevelIcc_lt_zero`.
* `komarov_Icc_supNorm_le`, `komarov_Icc_supNorm_le_real`.

## Source correspondence

* `arXiv:1909.10118v1`, Section 3, Lemma 3.1 (`E_δ`, `m(E_δ) < 70eδ`) and Section 4,
  `(4.2)`–`(4.3)`: `logDerivSublevelIcc`, `volume_logDerivSublevelIcc_lt`,
  `volumeReal_logDerivSublevelIcc_lt`.
* `arXiv:1909.10118v1`, Section 1 (`[K-19]`) and Section 4, Proof of Theorem 2.1 (`k = 0` case):
  `komarov_Icc_supNorm_le`, `komarov_Icc_supNorm_le_real`.

## Implementation notes

* Lemma 3.1 is formalized with the positive-degree guard `1 ≤ n`
  (`volumeReal_logDerivSublevelIcc_lt`, `volume_logDerivSublevelIcc_lt`), paired with the `n = 0`
  boundary counterexample `not_volumeReal_logDerivSublevelIcc_lt_zero`; see `README.md` for details.
-/

public section

noncomputable section

namespace Papers.arxiv_1909_10118

open scoped ENNReal NNReal Polynomial Topology
open MeasureTheory

open Polynomial

/-! ### Logarithmic-Derivative Sublevel Set on `[-1, 1]` -/

section SublevelSet

/-- The sublevel set $E_\delta = \{x \in [-1, 1] : Q(x) \ne 0 \text{ and }
\|Q'(x) / Q(x)\| \le n \delta\}$ of the logarithmic derivative of `Q : ℂ[X]` on `[-1, 1]`. -/
@[expose]
def logDerivSublevelIcc (Q : ℂ[X]) (n : ℕ) (δ : ℝ) : Set ℝ :=
  {x ∈ Set.Icc (-1 : ℝ) 1 |
    Q.eval (x : ℂ) ≠ 0 ∧ ‖Q.derivative.eval (x : ℂ) / Q.eval (x : ℂ)‖ ≤ (n : ℝ) * δ}

/-- Unfolding equation for `Polynomial.logDerivSublevelIcc`. -/
theorem logDerivSublevelIcc_def (Q : ℂ[X]) (n : ℕ) (δ : ℝ) :
    logDerivSublevelIcc Q n δ =
      {x ∈ Set.Icc (-1 : ℝ) 1 |
        Q.eval (x : ℂ) ≠ 0 ∧ ‖Q.derivative.eval (x : ℂ) / Q.eval (x : ℂ)‖ ≤ (n : ℝ) * δ} := rfl

@[simp, grind =] theorem mem_logDerivSublevelIcc_iff {Q : ℂ[X]} {n : ℕ} {δ x : ℝ} :
    x ∈ logDerivSublevelIcc Q n δ ↔
      x ∈ Set.Icc (-1 : ℝ) 1 ∧ Q.eval (x : ℂ) ≠ 0 ∧
        ‖Q.derivative.eval (x : ℂ) / Q.eval (x : ℂ)‖ ≤ (n : ℝ) * δ := Iff.rfl

@[simp, grind =] theorem logDerivSublevelIcc_zero (n : ℕ) (δ : ℝ) :
    logDerivSublevelIcc (0 : ℂ[X]) n δ = ∅ := by ext x; simp

/-- Inclusion of `Q.logDerivSublevelIcc n δ` into `Set.Icc (-1 : ℝ) 1`. -/
theorem logDerivSublevelIcc_subset_Icc (Q : ℂ[X]) (n : ℕ) (δ : ℝ) :
    logDerivSublevelIcc Q n δ ⊆ Set.Icc (-1 : ℝ) 1 := fun _ hx ↦ hx.1

/-- Monotonicity of `Q.logDerivSublevelIcc n δ` in the threshold parameter `δ`. -/
theorem logDerivSublevelIcc_mono {Q : ℂ[X]} {n : ℕ} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    logDerivSublevelIcc Q n δ₁ ⊆ logDerivSublevelIcc Q n δ₂ :=
  fun _ hx ↦ ⟨hx.1, hx.2.1, hx.2.2.trans (mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg n))⟩

/-- Borel measurability of `Q.logDerivSublevelIcc n δ`. -/
theorem measurableSet_logDerivSublevelIcc (Q : ℂ[X]) (n : ℕ) (δ : ℝ) :
    MeasurableSet (logDerivSublevelIcc Q n δ) := by
  have hcont_ev : Continuous (fun x : ℝ ↦ Q.eval (x : ℂ)) :=
    Q.continuous.comp Complex.continuous_ofReal
  have hcont_dev : Continuous (fun x : ℝ ↦ Q.derivative.eval (x : ℂ)) :=
    Q.derivative.continuous.comp Complex.continuous_ofReal
  have hmeas_le :
      MeasurableSet {x : ℝ | ‖Q.derivative.eval (x : ℂ) / Q.eval (x : ℂ)‖ ≤ (n : ℝ) * δ} := by
    simp_rw [norm_div]
    exact measurableSet_le (hcont_dev.norm.measurable.div hcont_ev.norm.measurable) measurable_const
  exact measurableSet_Icc.inter ((isOpen_ne.preimage hcont_ev).measurableSet.inter hmeas_le)

private lemma ae_eval_ofReal_ne_zero {Q : ℂ[X]} (hQ : Q ≠ 0) :
    ∀ᵐ (x : ℝ) ∂volume, Q.eval (x : ℂ) ≠ 0 := by
  have hfin : {x : ℝ | Q.eval (x : ℂ) = 0}.Finite :=
    Set.Finite.of_finite_image ((Finset.finite_toSet Q.roots.toFinset).subset <| by
      rintro _ ⟨x, hx, rfl⟩; simpa [mem_roots hQ] using hx) Complex.ofReal_injective.injOn
  rw [ae_iff]; simpa only [Classical.not_not] using hfin.countable.measure_zero volume

/-- For a nonzero polynomial `Q : ℂ[X]`, the Lebesgue measure of `Q.logDerivSublevelIcc n δ` agrees
with that of the unguarded quotient sublevel set on `[-1, 1]`, since the real roots of `Q` form a
finite Lebesgue-null set. -/
theorem volume_logDerivSublevelIcc_eq_div {Q : ℂ[X]} (hQ : Q ≠ 0) (n : ℕ) (δ : ℝ) :
    volume (logDerivSublevelIcc Q n δ) =
      volume {x ∈ Set.Icc (-1 : ℝ) 1 |
        ‖Q.derivative.eval (x : ℂ) / Q.eval (x : ℂ)‖ ≤ (n : ℝ) * δ} := by
  refine measure_congr ?_
  filter_upwards [ae_eval_ofReal_ne_zero hQ] with x hx; simp [hx]

/-- For a nonzero polynomial `Q : ℂ[X]`, the Lebesgue measure of `Q.logDerivSublevelIcc n δ` agrees
with that of `{x ∈ [-1, 1] | ‖Q'(x)‖ ≤ n * δ * ‖Q(x)‖}`. -/
theorem volume_logDerivSublevelIcc_eq_mul {Q : ℂ[X]} (hQ : Q ≠ 0) (n : ℕ) (δ : ℝ) :
    volume (logDerivSublevelIcc Q n δ) =
      volume {x ∈ Set.Icc (-1 : ℝ) 1 |
        ‖Q.derivative.eval (x : ℂ)‖ ≤ (n : ℝ) * δ * ‖Q.eval (x : ℂ)‖} := by
  refine measure_congr ?_
  filter_upwards [ae_eval_ofReal_ne_zero hQ] with x hx
  simp [hx, div_le_iff₀ (norm_pos_iff.mpr hx)]

end SublevelSet

/-! ### Shifted Cayley Disk Mean-Value Proof of the Govorov–Lapenko Bound -/

section CayleyTransform

private def normLogDeriv (Q : ℂ[X]) (n : ℕ) (z : ℂ) : ℂ :=
  (n : ℂ)⁻¹ * (Q.derivative.eval z / Q.eval z)

private lemma eval_ne_zero_of_im_lt_zero {n : ℕ} {Q : ℂ[X]}
    (hQ : Q ∈ restrictedUpperHalfDiskComplex n 0) (hQ0 : Q ≠ 0) {z : ℂ} (hz : z.im < 0) :
    Q.eval z ≠ 0 := fun hev ↦ by
  have hmem := mem_closedUpperHalfUnitDisk_of_mem_restrictedUpperHalfDiskComplex_zero hQ
    ((mem_roots hQ0).mpr hev)
  rw [mem_closedUpperHalfUnitDisk] at hmem; linarith [hmem.2]

private lemma normLogDeriv_eq_sum_roots {Q : ℂ[X]} (n : ℕ) {z : ℂ} (hz : Q.eval z ≠ 0) :
    normLogDeriv Q n z = (n : ℂ)⁻¹ * (Q.roots.map fun w ↦ (z - w)⁻¹).sum := by
  rw [normLogDeriv, (IsAlgClosed.splits Q).eval_derivative_div_eval_of_ne_zero hz]
  simp_rw [one_div]

private lemma normLogDeriv_im_eq_sum_roots {Q : ℂ[X]} (n : ℕ) {z : ℂ} (hz : Q.eval z ≠ 0) :
    (normLogDeriv Q n z).im = (n : ℝ)⁻¹ * (Q.roots.map fun w ↦ ((z - w)⁻¹).im).sum := by
  rw [normLogDeriv_eq_sum_roots n hz]
  have hcast : ((n : ℂ)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  rw [hcast]; simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  congr 1
  exact (Multiset.sum_hom (Q.roots.map fun w ↦ (z - w)⁻¹) Complex.imAddGroupHom).symm.trans
    (by simp [Multiset.map_map])

private lemma inv_sub_im_pos_of_mem_closedUpperHalfUnitDisk {w z : ℂ}
    (hw : w ∈ closedUpperHalfUnitDisk) (hz : z.im < 0) : 0 < ((z - w)⁻¹).im := by
  rw [mem_closedUpperHalfUnitDisk] at hw
  have hne : z - w ≠ 0 := fun h ↦ by have heq := sub_eq_zero.mp h; subst heq; linarith [hw.2]
  rw [Complex.inv_im, Complex.sub_im, neg_sub]
  exact div_pos (by linarith [hw.2]) (Complex.normSq_pos.mpr hne)

private lemma inv_sub_im_nonneg_of_mem_closedUpperHalfUnitDisk_ofReal {w : ℂ} {x : ℝ}
    (hw : w ∈ closedUpperHalfUnitDisk) : 0 ≤ (((x : ℂ) - w)⁻¹).im := by
  rw [mem_closedUpperHalfUnitDisk] at hw
  rw [Complex.inv_im, Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg]
  exact div_nonneg hw.2 (Complex.normSq_nonneg _)

private lemma quarter_le_inv_neg_I_sub_im_of_mem_closedUpperHalfUnitDisk {w : ℂ}
    (hw : w ∈ closedUpperHalfUnitDisk) : (1 / 4 : ℝ) ≤ ((-Complex.I - w)⁻¹).im := by
  rw [mem_closedUpperHalfUnitDisk] at hw
  have hsq : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    have hn : Complex.normSq w ≤ 1 ^ 2 :=
      Complex.normSq_eq_norm_sq w ▸ pow_le_pow_left₀ (norm_nonneg w) hw.1 2
    simpa [Complex.normSq_apply, sq] using hn
  have him_le : w.im ≤ 1 := by nlinarith [sq_nonneg w.re, hw.2]
  have hnsq_eq : Complex.normSq (-Complex.I - w) = w.re ^ 2 + (1 + w.im) ^ 2 := by
    simp [Complex.normSq_apply, sq]; ring
  have hnsq_pos : 0 < Complex.normSq (-Complex.I - w) := by rw [hnsq_eq]; nlinarith [sq_nonneg w.re]
  have hnsq_le : Complex.normSq (-Complex.I - w) ≤ 4 := by rw [hnsq_eq]; nlinarith [hw.2]
  rw [Complex.inv_im, Complex.sub_im, Complex.neg_im, Complex.I_im]
  exact (one_div_le_one_div_of_le hnsq_pos hnsq_le).trans
    (div_le_div_of_nonneg_right (by linarith [hw.2]) hnsq_pos.le)

private lemma normLogDeriv_im_pos {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQ : Q ∈ restrictedUpperHalfDiskComplex n 0) (hQ0 : Q ≠ 0) {z : ℂ} (hz : z.im < 0) :
    0 < (normLogDeriv Q n z).im := by
  rw [normLogDeriv_im_eq_sum_roots n (eval_ne_zero_of_im_lt_zero hQ hQ0 hz)]
  have hdeg := natDegree_eq_of_mem_restrictedUpperHalfDiskComplex_zero hQ hQ0
  have hcard : Q.roots.card = n := (IsAlgClosed.splits Q).natDegree_eq_card_roots.symm.trans hdeg
  obtain ⟨w₀, hw₀⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < Q.roots.card)
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hw₀
  have hpos_w₀ : 0 < ((z - w₀)⁻¹).im := inv_sub_im_pos_of_mem_closedUpperHalfUnitDisk
    (mem_closedUpperHalfUnitDisk_of_mem_restrictedUpperHalfDiskComplex_zero hQ hw₀) hz
  have hnonneg_t : 0 ≤ (t.map fun w ↦ ((z - w)⁻¹).im).sum := Multiset.sum_nonneg fun y hy ↦ by
    rcases Multiset.mem_map.mp hy with ⟨w, hw_t, rfl⟩
    exact (inv_sub_im_pos_of_mem_closedUpperHalfUnitDisk
      (mem_closedUpperHalfUnitDisk_of_mem_restrictedUpperHalfDiskComplex_zero hQ
        (ht ▸ Multiset.mem_cons_of_mem hw_t)) hz).le
  have hsum_pos : 0 < (Q.roots.map fun w ↦ ((z - w)⁻¹).im).sum := by
    rw [ht, Multiset.map_cons, Multiset.sum_cons]; linarith
  exact mul_pos (inv_pos.mpr (by positivity)) hsum_pos

private lemma normLogDeriv_ofReal_im_nonneg {n : ℕ} {Q : ℂ[X]}
    (hQ : Q ∈ restrictedUpperHalfDiskComplex n 0) {x : ℝ} (hx : Q.eval (x : ℂ) ≠ 0) :
    0 ≤ (normLogDeriv Q n (x : ℂ)).im := by
  rw [normLogDeriv_im_eq_sum_roots n hx]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Multiset.sum_nonneg fun y hy ↦ ?_)
  rcases Multiset.mem_map.mp hy with ⟨w, hw, rfl⟩
  exact inv_sub_im_nonneg_of_mem_closedUpperHalfUnitDisk_ofReal
    (mem_closedUpperHalfUnitDisk_of_mem_restrictedUpperHalfDiskComplex_zero hQ hw)

private lemma quarter_le_normLogDeriv_neg_I_im {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQ : Q ∈ restrictedUpperHalfDiskComplex n 0) (hQ0 : Q ≠ 0) :
    (1 / 4 : ℝ) ≤ (normLogDeriv Q n (-Complex.I)).im := by
  rw [normLogDeriv_im_eq_sum_roots n (eval_ne_zero_of_im_lt_zero hQ hQ0 (by simp))]
  have hdeg := natDegree_eq_of_mem_restrictedUpperHalfDiskComplex_zero hQ hQ0
  have hcard : Q.roots.card = n := (IsAlgClosed.splits Q).natDegree_eq_card_roots.symm.trans hdeg
  have hsum : (n : ℝ) * (1 / 4) ≤ (Q.roots.map fun w ↦ ((-Complex.I - w)⁻¹).im).sum := by
    have hle := Multiset.sum_map_le_sum_map (s := Q.roots) (fun _ ↦ (1 / 4 : ℝ))
      (fun w ↦ ((-Complex.I - w)⁻¹).im) fun w hw ↦
        quarter_le_inv_neg_I_sub_im_of_mem_closedUpperHalfUnitDisk
          (mem_closedUpperHalfUnitDisk_of_mem_restrictedUpperHalfDiskComplex_zero hQ hw)
    simpa [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hcard] using hle
  have hn_pos : (0 : ℝ) < n := by positivity
  exact (by field_simp [hn_pos.ne'] : (1 / 4 : ℝ) = (n : ℝ)⁻¹ * ((n : ℝ) * (1 / 4))).trans_le
    (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le))

private def psiAux (δ : ℝ) (ζ : ℂ) : ℂ :=
  (Complex.I * (δ : ℂ)) / (ζ + Complex.I * (δ : ℂ))

private lemma add_I_mul_ne_zero {δ : ℝ} (hδ : 0 < δ) {ζ : ℂ} (hζ : 0 ≤ ζ.im) :
    ζ + Complex.I * (δ : ℂ) ≠ 0 := fun h0 ↦ by
  have him : (ζ + Complex.I * (δ : ℂ)).im = 0 := by rw [h0, Complex.zero_im]
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
    Complex.I_im, Complex.ofReal_re, one_mul, zero_add] at him
  linarith

private lemma psiAux_re {δ : ℝ} {ζ : ℂ} :
    (psiAux δ ζ).re = δ * (ζ.im + δ) / (ζ.re ^ 2 + (ζ.im + δ) ^ 2) := by
  simp only [psiAux, Complex.div_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, Complex.add_re, add_zero, Complex.mul_im,
    one_mul, zero_add, Complex.add_im, Complex.normSq_apply, sq]; ring

private lemma psiAux_re_nonneg {δ : ℝ} (hδ : 0 < δ) {ζ : ℂ} (hζ : 0 ≤ ζ.im) :
    0 ≤ (psiAux δ ζ).re := by
  rw [psiAux_re]; exact div_nonneg (mul_nonneg hδ.le (by linarith)) (by positivity)

private lemma psiAux_re_le_one {δ : ℝ} (hδ : 0 < δ) {ζ : ℂ} (hζ : 0 ≤ ζ.im) :
    (psiAux δ ζ).re ≤ 1 := by
  rw [psiAux_re, div_le_one (by positivity)]; nlinarith [sq_nonneg ζ.re]

private lemma half_le_psiAux_re {δ : ℝ} (hδ : 0 < δ) {ζ : ℂ} (hζ_im : 0 ≤ ζ.im)
    (hζ_norm : ‖ζ‖ ≤ δ) : (1 / 2 : ℝ) ≤ (psiAux δ ζ).re := by
  have hsq : ζ.re ^ 2 + ζ.im ^ 2 ≤ δ ^ 2 := by
    have hn : Complex.normSq ζ ≤ δ ^ 2 :=
      Complex.normSq_eq_norm_sq ζ ▸ pow_le_pow_left₀ (norm_nonneg ζ) hζ_norm 2
    simpa [Complex.normSq_apply, sq] using hn
  rw [psiAux_re, le_div_iff₀ (by positivity)]; nlinarith

private lemma psiAux_re_le_four_mul_div {δ : ℝ} (hδ : 0 < δ) {ζ : ℂ} (hζ : (1 / 4 : ℝ) ≤ ζ.im) :
    (psiAux δ ζ).re ≤ 4 * δ / (1 + 4 * δ) := by
  rw [psiAux_re, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ 4 * δ * ζ.re ^ 2 := mul_nonneg (by positivity) (sq_nonneg ζ.re)
  have h2 : 0 ≤ δ * (ζ.im + δ) * (4 * ζ.im - 1) :=
    mul_nonneg (mul_nonneg hδ.le (by linarith)) (by linarith)
  linarith

private lemma norm_psiAux_re_div_one_add_sq_le_one {δ : ℝ} (hδ : 0 < δ) {ζ : ℂ} (hζ : 0 ≤ ζ.im)
    (x : ℝ) : ‖(psiAux δ ζ).re / (1 + x ^ 2)‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (psiAux_re_nonneg hδ hζ) (by positivity))]
  exact (div_le_one (by positivity)).mpr
    ((psiAux_re_le_one hδ hζ).trans (by nlinarith [sq_nonneg x]))

private lemma continuousAt_psiAux_normLogDeriv {Q : ℂ[X]} (n : ℕ) {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz_ev : Q.eval z ≠ 0) (hz_im : 0 ≤ (normLogDeriv Q n z).im) :
    ContinuousAt (fun w ↦ psiAux δ (normLogDeriv Q n w)) z := by
  have hN : ContinuousAt (normLogDeriv Q n) z := continuousAt_const.mul
    (Q.derivative.continuous.continuousAt.div Q.continuous.continuousAt hz_ev)
  exact continuousAt_const.div (hN.add continuousAt_const) (add_I_mul_ne_zero hδ hz_im)

private def cayleyLower (ε : ℝ) (w : ℂ) : ℂ :=
  -Complex.I * (ε : ℂ) - Complex.I * ((1 - w) / (1 + w))

private lemma cayleyLower_zero (ε : ℝ) :
    cayleyLower ε 0 = -Complex.I * (1 + (ε : ℂ)) := by
  simp only [cayleyLower, sub_zero, add_zero, div_one]; ring

private lemma one_add_ne_zero_of_ne_neg_one {w : ℂ} (hw : w ≠ -1) : 1 + w ≠ 0 :=
  fun h ↦ hw (by linear_combination h)

private lemma cayleyLower_im_le_neg {ε : ℝ} {w : ℂ} (hw_ball : w ∈ Metric.closedBall (0 : ℂ) 1)
    (hw_ne : w ≠ -1) :
    (cayleyLower ε w).im ≤ -ε := by
  have hnorm : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw_ball
  have hnsq_w : Complex.normSq w ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg w) hnorm 2).trans_eq (one_pow 2)
  have h1w : 1 + w ≠ 0 := one_add_ne_zero_of_ne_neg_one hw_ne
  have hre_div : ((1 - w) / (1 + w)).re = (1 - Complex.normSq w) / Complex.normSq (1 + w) := by
    simp only [Complex.div_re, Complex.sub_re, Complex.one_re, Complex.add_re, Complex.sub_im,
      Complex.one_im, zero_sub, Complex.add_im, zero_add, Complex.normSq_apply]
    ring
  have hre_nonneg : 0 ≤ ((1 - w) / (1 + w)).re := by
    rw [hre_div]; exact div_nonneg (by linarith) (Complex.normSq_pos.mpr h1w).le
  have him_eq : (cayleyLower ε w).im = -ε - ((1 - w) / (1 + w)).re := by simp [cayleyLower]
  linarith

private lemma circleMap_neg_two_mul_arctan_props (ε x : ℝ) :
    circleMap (0 : ℂ) 1 (-2 * Real.arctan x) ≠ -1 ∧
      cayleyLower ε (circleMap (0 : ℂ) 1 (-2 * Real.arctan x)) =
        (x : ℂ) - Complex.I * (ε : ℂ) := by
  set α : ℝ := Real.arctan x
  set u : ℂ := Complex.exp ((-(α : ℂ)) * Complex.I)
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  have hw_eq : circleMap (0 : ℂ) 1 (-2 * α) = u * u := by
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, u, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hu_inv : u * Complex.exp ((α : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have h0 : (-(α : ℂ)) * Complex.I + (α : ℂ) * Complex.I = 0 := by ring
    rw [h0, Complex.exp_zero]
  have h1w : 1 + circleMap (0 : ℂ) 1 (-2 * α) = u * (2 * (Real.cos α : ℂ)) := by
    rw [hw_eq, ← hu_inv]
    have hsum : Complex.exp ((α : ℂ) * Complex.I) + u = 2 * (Real.cos α : ℂ) := by
      simp only [u, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]; ring
    linear_combination u * hsum
  have h1mw : 1 - circleMap (0 : ℂ) 1 (-2 * α) = u * (2 * Complex.I * (Real.sin α : ℂ)) := by
    rw [hw_eq, ← hu_inv]
    have hdiff : Complex.exp ((α : ℂ) * Complex.I) - u = 2 * Complex.I * (Real.sin α : ℂ) := by
      simp only [u, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]; ring
    linear_combination u * hdiff
  have hcos_pos : 0 < Real.cos α := by rw [Real.cos_arctan]; positivity
  have hcos_ne : (Real.cos α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
  have h1w_ne : 1 + circleMap (0 : ℂ) 1 (-2 * α) ≠ 0 := by
    rw [h1w]; exact mul_ne_zero hu_ne (mul_ne_zero two_ne_zero hcos_ne)
  refine ⟨fun h ↦ h1w_ne (by rw [h]; ring), ?_⟩
  have hquot :
      (1 - circleMap (0 : ℂ) 1 (-2 * α)) / (1 + circleMap (0 : ℂ) 1 (-2 * α)) =
        Complex.I * (x : ℂ) := by
    rw [h1mw, h1w]
    have htan : (Real.sin α : ℂ) / (Real.cos α : ℂ) = (x : ℂ) := by
      rw [← Complex.ofReal_div, ← Real.tan_eq_sin_div_cos, Real.tan_arctan]
    calc
      u * (2 * Complex.I * (Real.sin α : ℂ)) / (u * (2 * (Real.cos α : ℂ)))
          = Complex.I * ((Real.sin α : ℂ) / (Real.cos α : ℂ)) := by field_simp [hu_ne, hcos_ne]
      _ = Complex.I * (x : ℂ) := by rw [htan]
  simp only [cayleyLower, hquot]
  linear_combination -((x : ℂ) * Complex.I_mul_I)

private lemma tendsto_norm_cayleyLower_atTop (ε : ℝ) :
    Filter.Tendsto (fun w : ℂ ↦ ‖cayleyLower ε w‖)
      (nhdsWithin (-1 : ℂ) {w : ℂ | w ≠ -1}) Filter.atTop := by
  have h_add_zero : Filter.Tendsto (fun w : ℂ ↦ ‖1 + w‖)
      (nhdsWithin (-1 : ℂ) {w : ℂ | w ≠ -1}) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin
      fun w hw ↦ norm_pos_iff.mpr (one_add_ne_zero_of_ne_neg_one hw)⟩
    have hc : Continuous (fun w : ℂ ↦ ‖1 + w‖) := (continuous_const.add continuous_id).norm
    have h0 : ‖(1 : ℂ) + (-1 : ℂ)‖ = 0 := by simp
    exact h0 ▸ hc.continuousAt.continuousWithinAt.tendsto
  have h_num : Filter.Tendsto (fun w : ℂ ↦ ‖1 - w‖)
      (nhdsWithin (-1 : ℂ) {w : ℂ | w ≠ -1}) (nhds 2) := by
    have hc : Continuous (fun w : ℂ ↦ ‖1 - w‖) := (continuous_const.sub continuous_id).norm
    have h2 : ‖(1 : ℂ) - (-1 : ℂ)‖ = 2 := by norm_num
    exact h2 ▸ hc.continuousAt.continuousWithinAt.tendsto
  have h_shifted_top := Filter.Tendsto.atTop_add
    (Filter.Tendsto.pos_mul_atTop zero_lt_two h_num (tendsto_inv_nhdsGT_zero.comp h_add_zero))
    (tendsto_const_nhds (x := -|ε|))
  refine Filter.tendsto_atTop_mono (fun w ↦ ?_) h_shifted_top
  have htri := norm_sub_norm_le (-Complex.I * ((1 - w) / (1 + w))) (Complex.I * (ε : ℂ))
  have heq : -Complex.I * ((1 - w) / (1 + w)) - Complex.I * (ε : ℂ) = cayleyLower ε w := by
    simp only [cayleyLower]; ring
  rw [heq, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div, div_eq_mul_inv, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sub_eq_add_neg] at htri
  exact htri

private lemma tendsto_inv_sub_zero_of_tendsto_norm_atTop {α : Type*} {l : Filter α} {Z : α → ℂ}
    (hZ : Filter.Tendsto (fun a ↦ ‖Z a‖) l Filter.atTop) (r : ℂ) :
    Filter.Tendsto (fun a ↦ (Z a - r)⁻¹) l (nhds 0) := by
  have hsub : Filter.Tendsto (fun a ↦ ‖Z a - r‖) l Filter.atTop :=
    Filter.tendsto_atTop_mono (fun a ↦ norm_sub_norm_le (Z a) r)
      (Filter.Tendsto.atTop_add hZ tendsto_const_nhds)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv]
  exact tendsto_inv_atTop_zero.comp hsub

private lemma tendsto_multiset_sum_inv_sub_zero {α : Type*} {l : Filter α} {Z : α → ℂ}
    (hZ : Filter.Tendsto (fun a ↦ ‖Z a‖) l Filter.atTop) (s : Multiset ℂ) :
    Filter.Tendsto (fun a ↦ (s.map fun r ↦ (Z a - r)⁻¹).sum) l (nhds 0) := by
  induction s using Multiset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | cons r t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    simpa using (tendsto_inv_sub_zero_of_tendsto_norm_atTop hZ r).add ih

private def cayleyPsi (Q : ℂ[X]) (n : ℕ) (δ ε : ℝ) (w : ℂ) : ℂ :=
  if w = -1 then 1 else psiAux δ (normLogDeriv Q n (cayleyLower ε w))

private lemma diffContOnCl_cayleyPsi {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQ : Q ∈ restrictedUpperHalfDiskComplex n 0) (hQ0 : Q ≠ 0) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    DiffContOnCl ℂ (cayleyPsi Q n δ ε) (Metric.ball (0 : ℂ) 1) := by
  set H : ℂ → ℂ := fun w ↦ psiAux δ (normLogDeriv Q n (cayleyLower ε w))
  have hH_diff_at : ∀ w ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ H w := fun w hw ↦ by
    have hw_cl : w ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hw
    have hw_ne : w ≠ -1 := by rintro rfl; simp at hw
    have h1w : 1 + w ≠ 0 := one_add_ne_zero_of_ne_neg_one hw_ne
    have him : (cayleyLower ε w).im < 0 :=
      (cayleyLower_im_le_neg hw_cl hw_ne).trans_lt (by linarith)
    have hQ_ne : Q.eval (cayleyLower ε w) ≠ 0 := eval_ne_zero_of_im_lt_zero hQ hQ0 him
    have hden_ne : normLogDeriv Q n (cayleyLower ε w) + Complex.I * (δ : ℂ) ≠ 0 :=
      add_I_mul_ne_zero hδ (normLogDeriv_im_pos hn hQ hQ0 him).le
    have hcay_diff : DifferentiableAt ℂ (cayleyLower ε) w :=
      (differentiableAt_const _).sub ((differentiableAt_const _).mul
        (((differentiableAt_const _).sub differentiableAt_id).div
          ((differentiableAt_const _).add differentiableAt_id) h1w))
    have hF_diff : DifferentiableAt ℂ (fun w ↦ normLogDeriv Q n (cayleyLower ε w)) w :=
      (differentiableAt_const _).mul
        (((Q.derivative.differentiableAt.comp w hcay_diff)).div
          (Q.differentiableAt.comp w hcay_diff) hQ_ne)
    exact (differentiableAt_const _).div (hF_diff.add (differentiableAt_const _)) hden_ne
  have hdiff_ball : DifferentiableOn ℂ (cayleyPsi Q n δ ε) (Metric.ball (0 : ℂ) 1) := by
    refine DifferentiableOn.congr (fun w hw ↦ (hH_diff_at w hw).differentiableWithinAt) ?_
    intro w hw
    have hw_ne : w ≠ -1 := by rintro rfl; simp at hw
    simp [cayleyPsi, hw_ne, H]
  refine ⟨hdiff_ball, ?_⟩
  rw [closure_ball (0 : ℂ) one_ne_zero]
  set S : Set ℂ := {w ∈ Metric.closedBall (0 : ℂ) 1 | w ≠ -1}
  have hH_cont_S : ContinuousOn H S := fun w hw ↦ by
    have hcay_cont : ContinuousWithinAt (cayleyLower ε) S w :=
      (continuousAt_const.sub (continuousAt_const.mul
        ((continuousAt_const.sub continuousAt_id).div (continuousAt_const.add continuousAt_id)
          (one_add_ne_zero_of_ne_neg_one hw.2)))).continuousWithinAt
    have him : (cayleyLower ε w).im < 0 := (cayleyLower_im_le_neg hw.1 hw.2).trans_lt (by linarith)
    exact (continuousAt_psiAux_normLogDeriv n hδ (eval_ne_zero_of_im_lt_zero hQ hQ0 him)
      (normLogDeriv_im_pos hn hQ hQ0 him).le).comp_continuousWithinAt hcay_cont
  intro w₀ hw₀
  rcases eq_or_ne w₀ (-1) with rfl | hw₀_ne
  · have hm1 : cayleyPsi Q n δ ε (-1) = 1 := by simp [cayleyPsi]
    rw [ContinuousWithinAt, hm1]
    have hnorm_top := (tendsto_norm_cayleyLower_atTop ε).mono_left
      (nhdsWithin_mono (-1 : ℂ) (s := S) fun _ hw ↦ hw.2)
    have hF_zero_sum : Filter.Tendsto
        (fun w : ℂ ↦ (n : ℂ)⁻¹ * (Q.roots.map fun r ↦ (cayleyLower ε w - r)⁻¹).sum)
        (nhdsWithin (-1 : ℂ) S) (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_multiset_sum_inv_sub_zero hnorm_top Q.roots)
    have hF_zero : Filter.Tendsto (fun w : ℂ ↦ normLogDeriv Q n (cayleyLower ε w))
        (nhdsWithin (-1 : ℂ) S) (nhds 0) :=
      hF_zero_sum.congr' <| by
        filter_upwards [self_mem_nhdsWithin] with w hw
        have him : (cayleyLower ε w).im < 0 :=
          (cayleyLower_im_le_neg hw.1 hw.2).trans_lt (by linarith)
        exact (normLogDeriv_eq_sum_roots n (eval_ne_zero_of_im_lt_zero hQ hQ0 him)).symm
    have hH_one : Filter.Tendsto H (nhdsWithin (-1 : ℂ) S) (nhds 1) := by
      have hdiv := (tendsto_const_nhds (x := Complex.I * (δ : ℂ))).div
        (hF_zero.add (tendsto_const_nhds (x := Complex.I * (δ : ℂ))))
        (add_I_mul_ne_zero hδ (by simp : (0 : ℝ) ≤ (0 : ℂ).im))
      rwa [zero_add, div_self (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hδ.ne'))]
        at hdiv
    have hsplit : nhdsWithin (-1 : ℂ) (Metric.closedBall (0 : ℂ) 1) ≤
        nhdsWithin (-1 : ℂ) S ⊔ pure (-1 : ℂ) := fun A hA ↦ by
      rcases Filter.mem_sup.mp hA with ⟨hAS, hAp⟩
      rw [mem_nhdsWithin] at hAS ⊢
      obtain ⟨U, hU_open, hm1_U, hU_sub⟩ := hAS
      refine ⟨U, hU_open, hm1_U, fun w hw ↦ ?_⟩
      rcases eq_or_ne w (-1) with rfl | hw_ne
      · exact hAp
      · exact hU_sub ⟨hw.1, hw.2, hw_ne⟩
    refine Filter.Tendsto.mono_left ?_ hsplit
    rw [Filter.tendsto_sup]
    refine ⟨hH_one.congr' ?_, by rw [congrArg nhds hm1.symm]; exact tendsto_pure_nhds _ _⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp [cayleyPsi, hw.2, H]
  · have hc_S : ContinuousWithinAt (cayleyPsi Q n δ ε) S w₀ :=
      (hH_cont_S w₀ ⟨hw₀, hw₀_ne⟩).congr
        (fun w hw ↦ by simp [cayleyPsi, hw.2, H]) (by simp [cayleyPsi, hw₀_ne, H])
    exact hc_S.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (isOpen_ne.mem_nhds hw₀_ne))

private lemma cayleyPsi_re_nonneg_on_closedBall {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQ : Q ∈ restrictedUpperHalfDiskComplex n 0) (hQ0 : Q ≠ 0) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    0 ≤ (cayleyPsi Q n δ ε w).re := by
  rcases eq_or_ne w (-1) with rfl | hw_ne
  · simp [cayleyPsi]
  · have heq : cayleyPsi Q n δ ε w = psiAux δ (normLogDeriv Q n (cayleyLower ε w)) := by
      simp [cayleyPsi, hw_ne]
    rw [heq]
    exact psiAux_re_nonneg hδ
      (normLogDeriv_im_pos hn hQ hQ0 ((cayleyLower_im_le_neg hw hw_ne).trans_lt (by linarith))).le

private lemma setIntegral_psiAux_shifted_le {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQ : Q ∈ restrictedUpperHalfDiskComplex n 0) (hQ0 : Q ≠ 0) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    Real.pi⁻¹ * ∫ x in logDerivSublevelIcc Q n δ,
        (psiAux δ (normLogDeriv Q n ((x : ℂ) - Complex.I * (ε : ℂ)))).re / (1 + x ^ 2) ≤
      (psiAux δ (normLogDeriv Q n (-Complex.I * (1 + (ε : ℂ))))).re := by
  set g : ℂ → ℂ := cayleyPsi Q n δ ε
  have hg_dc : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) 1) :=
    diffContOnCl_cayleyPsi hn hQ hQ0 hδ hε
  have hg_cont_cl : ContinuousOn g (Metric.closedBall (0 : ℂ) 1) := by
    simpa [closure_ball (0 : ℂ) one_ne_zero] using hg_dc.continuousOn
  have hg_cint : CircleIntegrable g 0 1 :=
    (hg_cont_cl.mono (by simp [Metric.sphere_subset_closedBall])).circleIntegrable zero_le_one
  have havg_c : Real.circleAverage g 0 1 = g 0 :=
    (Real.circleAverage_eq_circleIntegral one_ne_zero).trans
      (hg_dc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (Metric.mem_ball_self zero_lt_one))
  have havg_re : Real.circleAverage (fun w ↦ (g w).re) 0 1 = (g 0).re := by
    simpa [Function.comp_def, havg_c] using Complex.reCLM.circleAverage_comp_comm hg_cint
  set h : ℝ → ℝ := fun θ ↦ (g (circleMap 0 1 θ)).re
  have hh_cont : Continuous h := Complex.continuous_re.comp
    (hg_cont_cl.comp_continuous (continuous_circleMap 0 1) fun _ ↦
      Metric.sphere_subset_closedBall (by simp))
  have hh_nonneg : ∀ θ : ℝ, 0 ≤ h θ := fun _ ↦ cayleyPsi_re_nonneg_on_closedBall hn hQ hQ0 hδ hε
    (Metric.sphere_subset_closedBall (by simp))
  have hshift : Real.circleAverage (fun w ↦ (g w).re) 0 1 =
      (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, h θ := by
    rw [Real.circleAverage_eq_integral_add (-Real.pi), smul_eq_mul]; congr 1
    have hcomp := intervalIntegral.integral_comp_add_right h (-Real.pi) (a := 0) (b := 2 * Real.pi)
    simpa only [h, show (0 : ℝ) + -Real.pi = -Real.pi by ring,
      show 2 * Real.pi + -Real.pi = Real.pi by ring] using hcomp
  have hsub_int : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), h θ ≤ ∫ θ in (-Real.pi)..Real.pi, h θ := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable (μ := volume) (-Real.pi) (-Real.pi / 2))
      (hh_cont.intervalIntegrable (μ := volume) (-Real.pi / 2) Real.pi)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable (μ := volume) (-Real.pi / 2) (Real.pi / 2))
      (hh_cont.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)
    have hnonneg1 : 0 ≤ ∫ θ in (-Real.pi)..(-Real.pi / 2), h θ :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦ hh_nonneg θ
    have hnonneg2 : 0 ≤ ∫ θ in (Real.pi / 2)..Real.pi, h θ :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦ hh_nonneg θ
    linarith
  set φ : ℝ → ℝ := fun x ↦ -2 * Real.arctan x
  have hφ_deriv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt φ (-2 * (1 + x ^ 2)⁻¹) x :=
    fun x _ ↦ (Real.hasDerivAt_arctan' x).const_mul (-2)
  have hφ'_cont_all : Continuous (fun x : ℝ ↦ -2 * (1 + x ^ 2)⁻¹) := continuous_const.mul
    (Continuous.inv₀ (f := fun x : ℝ ↦ 1 + x ^ 2)
      (continuous_const.add (continuous_pow 2)) fun x ↦ by positivity)
  have hcov := intervalIntegral.integral_comp_mul_deriv hφ_deriv hφ'_cont_all.continuousOn hh_cont
  rw [show φ (-1) = Real.pi / 2 by simp only [φ, Real.arctan_neg, Real.arctan_one]; ring,
    show φ 1 = -Real.pi / 2 by simp only [φ, Real.arctan_one]; ring] at hcov
  have hcov2 : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), h θ =
      2 * ∫ x in (-1 : ℝ)..1, h (φ x) / (1 + x ^ 2) := calc
    ∫ θ in (-Real.pi / 2)..(Real.pi / 2), h θ
        = -(∫ θ in (Real.pi / 2)..(-Real.pi / 2), h θ) := by rw [intervalIntegral.integral_symm]
    _ = -(∫ x in (-1 : ℝ)..1, (h ∘ φ) x * (-2 * (1 + x ^ 2)⁻¹)) := by rw [← hcov]
    _ = ∫ x in (-1 : ℝ)..1, -((h ∘ φ) x * (-2 * (1 + x ^ 2)⁻¹)) :=
          (intervalIntegral.integral_neg).symm
    _ = ∫ x in (-1 : ℝ)..1, 2 * (h (φ x) / (1 + x ^ 2)) :=
          intervalIntegral.integral_congr fun x _ ↦ by
            simp only [Function.comp_apply, div_eq_mul_inv]; ring
    _ = 2 * ∫ x in (-1 : ℝ)..1, h (φ x) / (1 + x ^ 2) := intervalIntegral.integral_const_mul 2 _
  have hhφ_eq : ∀ x : ℝ,
      h (φ x) = (psiAux δ (normLogDeriv Q n ((x : ℂ) - Complex.I * (ε : ℂ)))).re := fun x ↦ by
    obtain ⟨hne, hcay⟩ := circleMap_neg_two_mul_arctan_props ε x
    have hg_eq : g (circleMap 0 1 (-2 * Real.arctan x)) =
        psiAux δ (normLogDeriv Q n ((x : ℂ) - Complex.I * (ε : ℂ))) := by
      dsimp only [g, cayleyPsi]; rw [← hcay]; split_ifs with h1
      · exact False.elim (hne h1)
      · rfl
    dsimp only [h, φ]; rw [hg_eq]
  set fε : ℝ → ℝ := fun x ↦
    (psiAux δ (normLogDeriv Q n ((x : ℂ) - Complex.I * (ε : ℂ)))).re / (1 + x ^ 2)
  have hfε_cont : Continuous fε := by
    rw [show fε = fun x ↦ h (φ x) / (1 + x ^ 2) by ext x; rw [hhφ_eq]]
    exact (hh_cont.comp (continuous_const.mul Real.continuous_arctan)).div
      (continuous_const.add (continuous_pow 2)) fun x ↦ by positivity
  have hfε_nonneg : ∀ x : ℝ, 0 ≤ fε x := fun x ↦ by
    dsimp [fε]; rw [← hhφ_eq x]; exact div_nonneg (hh_nonneg (φ x)) (by positivity)
  have hset_le :
      ∫ x in logDerivSublevelIcc Q n δ, fε x ≤ ∫ x in (-1 : ℝ)..1, h (φ x) / (1 + x ^ 2) := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
    refine (setIntegral_mono_set hfε_cont.integrableOn_Icc (Filter.Eventually.of_forall hfε_nonneg)
      (Filter.Eventually.of_forall (logDerivSublevelIcc_subset_Icc Q n δ))).trans_eq ?_
    exact setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by dsimp [fε]; rw [hhφ_eq x]
  have hg0_re : (g 0).re = (psiAux δ (normLogDeriv Q n (-Complex.I * (1 + (ε : ℂ))))).re := by
    simp [g, cayleyPsi, show (0 : ℂ) ≠ -1 by norm_num, cayleyLower_zero]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  calc
    Real.pi⁻¹ * ∫ x in logDerivSublevelIcc Q n δ, fε x
        ≤ Real.pi⁻¹ * ∫ x in (-1 : ℝ)..1, h (φ x) / (1 + x ^ 2) :=
          mul_le_mul_of_nonneg_left hset_le (inv_nonneg.mpr hpi_pos.le)
    _ = (2 * Real.pi)⁻¹ * (2 * ∫ x in (-1 : ℝ)..1, h (φ x) / (1 + x ^ 2)) := by
          field_simp [hpi_pos.ne']
    _ = (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi / 2)..(Real.pi / 2), h θ := by rw [← hcov2]
    _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, h θ :=
          mul_le_mul_of_nonneg_left hsub_int (by positivity)
    _ = Real.circleAverage (fun w ↦ (g w).re) 0 1 := hshift.symm
    _ = (psiAux δ (normLogDeriv Q n (-Complex.I * (1 + (ε : ℂ))))).re := havg_re.trans hg0_re

/-- **Weighted Govorov–Lapenko sublevel integral inequality**: for `1 ≤ n`,
`Q ∈ restrictedUpperHalfDiskComplex n 0`, and `0 < δ`, the Cauchy-weighted integral of
`(1 + x ^ 2)⁻¹` over `Q.logDerivSublevelIcc n δ` satisfies
`(2 * π)⁻¹ * ∫_{E_δ} (1 + x^2)⁻¹ ≤ 4 * δ / (1 + 4 * δ)`. -/
theorem setIntegral_inv_one_add_sq_logDerivSublevelIcc_le {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQ : Q ∈ restrictedUpperHalfDiskComplex n 0) {δ : ℝ} (hδ : 0 < δ) :
    (2 * Real.pi)⁻¹ * ∫ x in logDerivSublevelIcc Q n δ, (1 + x ^ 2)⁻¹ ≤
      4 * δ / (1 + 4 * δ) := by
  rcases eq_or_ne Q 0 with rfl | hQ0
  · simp only [logDerivSublevelIcc_zero, setIntegral_empty, mul_zero]; positivity
  set E : Set ℝ := logDerivSublevelIcc Q n δ
  set εSeq : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hε_pos : ∀ m : ℕ, 0 < εSeq m := fun m ↦ by dsimp [εSeq]; positivity
  have hε_tendsto : Filter.Tendsto εSeq Filter.atTop (nhds 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have hε_tendsto_c : Filter.Tendsto (fun m : ℕ ↦ (εSeq m : ℂ)) Filter.atTop (nhds 0) :=
    Complex.ofReal_zero ▸ (Complex.continuous_ofReal.tendsto 0).comp hε_tendsto
  set FSeq : ℕ → ℝ → ℝ := fun m x ↦
    (psiAux δ (normLogDeriv Q n ((x : ℂ) - Complex.I * (εSeq m : ℂ)))).re / (1 + x ^ 2)
  set FLim : ℝ → ℝ := fun x ↦ (psiAux δ (normLogDeriv Q n (x : ℂ))).re / (1 + x ^ 2)
  have hz_im : ∀ (m : ℕ) (x : ℝ), ((x : ℂ) - Complex.I * (εSeq m : ℂ)).im < 0 := fun m x ↦ by
    linarith [show ((x : ℂ) - Complex.I * (εSeq m : ℂ)).im = -εSeq m by simp, hε_pos m]
  have hFSeq_meas : ∀ m : ℕ, AEStronglyMeasurable (FSeq m) (volume.restrict E) := fun m ↦ by
    have hz_cont : Continuous (fun t : ℝ ↦ (t : ℂ) - Complex.I * (εSeq m : ℂ)) :=
      Complex.continuous_ofReal.sub continuous_const
    have hpsi_cont : Continuous (fun x : ℝ ↦
        (psiAux δ (normLogDeriv Q n ((x : ℂ) - Complex.I * (εSeq m : ℂ)))).re) :=
      Complex.continuous_re.comp <| continuous_iff_continuousAt.mpr fun x ↦
        (continuousAt_psiAux_normLogDeriv n hδ (eval_ne_zero_of_im_lt_zero hQ hQ0 (hz_im m x))
          (normLogDeriv_im_pos hn hQ hQ0 (hz_im m x)).le).comp
          (f := fun t : ℝ ↦ (t : ℂ) - Complex.I * (εSeq m : ℂ)) hz_cont.continuousAt
    exact (Continuous.div (f := fun x : ℝ ↦
      (psiAux δ (normLogDeriv Q n ((x : ℂ) - Complex.I * (εSeq m : ℂ)))).re)
      (g := fun x : ℝ ↦ 1 + x ^ 2) hpsi_cont (continuous_const.add (continuous_pow 2))
      fun x ↦ by positivity).aestronglyMeasurable
  have hE_fin : volume E < ⊤ :=
    (measure_mono (logDerivSublevelIcc_subset_Icc Q n δ)).trans_lt (by simp [Real.volume_Icc])
  have hbound_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict E) := by
    have : Fact (volume E < ⊤) := ⟨hE_fin⟩
    exact integrable_const (1 : ℝ)
  have hFSeq_bound : ∀ m : ℕ, ∀ᵐ x ∂volume.restrict E, ‖FSeq m x‖ ≤ 1 := fun m ↦
    Filter.Eventually.of_forall fun x ↦
      norm_psiAux_re_div_one_add_sq_le_one hδ (normLogDeriv_im_pos hn hQ hQ0 (hz_im m x)).le x
  have hFSeq_lim : ∀ᵐ x ∂volume.restrict E,
      Filter.Tendsto (fun m ↦ FSeq m x) Filter.atTop (nhds (FLim x)) := by
    rw [ae_restrict_iff' (measurableSet_logDerivSublevelIcc Q n δ)]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    have hz_lim : Filter.Tendsto (fun m ↦ (x : ℂ) - Complex.I * (εSeq m : ℂ))
        Filter.atTop (nhds (x : ℂ)) := by
      rw [show nhds (x : ℂ) = nhds ((x : ℂ) - Complex.I * 0) by simp]
      exact (tendsto_const_nhds (x := (x : ℂ))).sub
        ((tendsto_const_nhds (x := Complex.I)).mul hε_tendsto_c)
    exact ((Complex.continuous_re.continuousAt.comp
      (continuousAt_psiAux_normLogDeriv n hδ hx.2.1
        (normLogDeriv_ofReal_im_nonneg hQ hx.2.1))).tendsto.comp hz_lim).div_const (1 + x ^ 2)
  have hint_lim := (tendsto_const_nhds (x := Real.pi⁻¹)).mul
    (tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      hFSeq_meas hbound_int hFSeq_bound hFSeq_lim)
  have hrhs_lim : Filter.Tendsto
      (fun m ↦ (psiAux δ (normLogDeriv Q n (-Complex.I * (1 + (εSeq m : ℂ))))).re)
      Filter.atTop (nhds (psiAux δ (normLogDeriv Q n (-Complex.I))).re) := by
    have hz0_lim : Filter.Tendsto (fun m ↦ -Complex.I * (1 + (εSeq m : ℂ)))
        Filter.atTop (nhds (-Complex.I)) := by
      rw [show nhds (-Complex.I) = nhds (-Complex.I * ((1 : ℂ) + 0)) by simp]
      exact (tendsto_const_nhds (x := -Complex.I)).mul
        ((tendsto_const_nhds (x := (1 : ℂ))).add hε_tendsto_c)
    exact (Complex.continuous_re.continuousAt.comp
      (continuousAt_psiAux_normLogDeriv n hδ (eval_ne_zero_of_im_lt_zero hQ hQ0 (by simp))
        (normLogDeriv_im_pos hn hQ hQ0 (by simp)).le)).tendsto.comp hz0_lim
  have hlim_le : Real.pi⁻¹ * ∫ x in E, FLim x ≤ (psiAux δ (normLogDeriv Q n (-Complex.I))).re :=
    le_of_tendsto_of_tendsto hint_lim hrhs_lim
      (Filter.Eventually.of_forall fun m ↦ setIntegral_psiAux_shifted_le hn hQ hQ0 hδ (hε_pos m))
  have hFLim_int : IntegrableOn FLim E volume := by
    refine Integrable.mono' hbound_int
      (aestronglyMeasurable_of_tendsto_ae Filter.atTop hFSeq_meas hFSeq_lim) ?_
    rw [ae_restrict_iff' (measurableSet_logDerivSublevelIcc Q n δ)]
    exact Filter.Eventually.of_forall fun x hx ↦
      norm_psiAux_re_div_one_add_sq_le_one hδ (normLogDeriv_ofReal_im_nonneg hQ hx.2.1) x
  have hcauchy_int : IntegrableOn (fun x : ℝ ↦ (1 / 2 : ℝ) * (1 + x ^ 2)⁻¹) E volume :=
    (continuous_const.mul (Continuous.inv₀ (f := fun x : ℝ ↦ 1 + x ^ 2)
      (continuous_const.add (continuous_pow 2)) fun x ↦ by positivity)).integrableOn_Icc.mono_set
      (logDerivSublevelIcc_subset_Icc Q n δ)
  have hpointwise : ∀ x ∈ E, (1 / 2 : ℝ) * (1 + x ^ 2)⁻¹ ≤ FLim x := fun x hx ↦ by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hf_norm : ‖normLogDeriv Q n (x : ℂ)‖ ≤ δ := by
      rw [normLogDeriv, norm_mul, norm_inv, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left hx.2.2 (inv_nonneg.mpr hn_pos.le)).trans_eq
        (by field_simp [hn_pos.ne'])
    simpa only [FLim, div_eq_mul_inv] using mul_le_mul_of_nonneg_right
      (half_le_psiAux_re hδ (normLogDeriv_ofReal_im_nonneg hQ hx.2.1) hf_norm)
      (inv_nonneg.mpr (by positivity))
  have hint_lower : (1 / 2 : ℝ) * ∫ x in E, (1 + x ^ 2)⁻¹ ≤ ∫ x in E, FLim x := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hcauchy_int hFLim_int
      (measurableSet_logDerivSublevelIcc Q n δ) hpointwise
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  calc
    (2 * Real.pi)⁻¹ * ∫ x in E, (1 + x ^ 2)⁻¹
        = Real.pi⁻¹ * ((1 / 2 : ℝ) * ∫ x in E, (1 + x ^ 2)⁻¹) := by field_simp [hpi_pos.ne']
    _ ≤ Real.pi⁻¹ * ∫ x in E, FLim x :=
          mul_le_mul_of_nonneg_left hint_lower (inv_nonneg.mpr hpi_pos.le)
    _ ≤ (psiAux δ (normLogDeriv Q n (-Complex.I))).re := hlim_le
    _ ≤ 4 * δ / (1 + 4 * δ) :=
          psiAux_re_le_four_mul_div hδ (quarter_le_normLogDeriv_neg_I_im hn hQ hQ0)

end CayleyTransform

/-! ### Sublevel Measure Estimates and Degree-Zero Boundary Counterexample -/

section SublevelBounds

private lemma volume_logDerivSublevelIcc_lt_top (Q : ℂ[X]) (n : ℕ) (δ : ℝ) :
    volume (logDerivSublevelIcc Q n δ) < ⊤ :=
  (measure_mono (logDerivSublevelIcc_subset_Icc Q n δ)).trans_lt (by simp [Real.volume_Icc])

/-- **Sharp Govorov–Lapenko real sublevel measure bound**: for `1 ≤ n`,
`Q ∈ restrictedUpperHalfDiskComplex n 0`, and `0 < δ`,
`volume.real (Q.logDerivSublevelIcc n δ) ≤ 4 * π * (4 * δ / (1 + 4 * δ))`. -/
theorem volumeReal_logDerivSublevelIcc_le {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQ : Q ∈ restrictedUpperHalfDiskComplex n 0) {δ : ℝ} (hδ : 0 < δ) :
    volume.real (logDerivSublevelIcc Q n δ) ≤ 4 * Real.pi * (4 * δ / (1 + 4 * δ)) := by
  set E : Set ℝ := logDerivSublevelIcc Q n δ
  have hE_sub : E ⊆ Set.Icc (-1 : ℝ) 1 := logDerivSublevelIcc_subset_Icc Q n δ
  have hc_int : IntegrableOn (fun _ : ℝ ↦ (2 : ℝ)⁻¹) E volume := by
    have : Fact (volume E < ⊤) := ⟨volume_logDerivSublevelIcc_lt_top Q n δ⟩
    exact integrable_const (2 : ℝ)⁻¹
  have hcauchy_int : IntegrableOn (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) E volume :=
    (Continuous.inv₀ (f := fun x : ℝ ↦ 1 + x ^ 2) (continuous_const.add (continuous_pow 2))
      fun x ↦ by positivity).integrableOn_Icc.mono_set hE_sub
  have hpt : ∀ x ∈ E, (2 : ℝ)⁻¹ ≤ (1 + x ^ 2)⁻¹ := fun x hx ↦
    inv_anti₀ (by positivity) (by nlinarith [(hE_sub hx).1, (hE_sub hx).2])
  have hint_le : (2 : ℝ)⁻¹ * volume.real E ≤ ∫ x in E, (1 + x ^ 2)⁻¹ := by
    have hconst : ∫ _ in E, (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ * volume.real E := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    exact setIntegral_mono_on hc_int hcauchy_int (measurableSet_logDerivSublevelIcc Q n δ) hpt
  have hw := setIntegral_inv_one_add_sq_logDerivSublevelIcc_le hn hQ hδ
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  calc
    volume.real E = 4 * Real.pi * ((2 * Real.pi)⁻¹ * ((2 : ℝ)⁻¹ * volume.real E)) := by
          field_simp [hpi_pos.ne']; ring
    _ ≤ 4 * Real.pi * ((2 * Real.pi)⁻¹ * ∫ x in E, (1 + x ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le (by positivity))
            (by positivity)
    _ ≤ 4 * Real.pi * (4 * δ / (1 + 4 * δ)) := mul_le_mul_of_nonneg_left hw (by positivity)

/-- For `1 ≤ n`, `Q ∈ restrictedUpperHalfDiskComplex n 0`, and `0 < δ`,
`volume.real (Q.logDerivSublevelIcc n δ) < 16 * π * δ`. -/
theorem volumeReal_logDerivSublevelIcc_lt_sixteen_pi {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQ : Q ∈ restrictedUpperHalfDiskComplex n 0) {δ : ℝ} (hδ : 0 < δ) :
    volume.real (logDerivSublevelIcc Q n δ) < 16 * Real.pi * δ := by
  have hdiv_lt : 4 * δ / (1 + 4 * δ) < 4 * δ := div_lt_self (by positivity) (by linarith)
  exact (volumeReal_logDerivSublevelIcc_le hn hQ hδ).trans_lt
    ((mul_lt_mul_of_pos_left hdiv_lt (by positivity)).trans_eq (by ring))

/-- Extended-real Lebesgue measure bound `volume (Q.logDerivSublevelIcc n δ) <
ENNReal.ofReal (16 * π * δ)` for `1 ≤ n`, `Q ∈ restrictedUpperHalfDiskComplex n 0`, and
`0 < δ`. -/
theorem volume_logDerivSublevelIcc_lt_sixteen_pi {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQ : Q ∈ restrictedUpperHalfDiskComplex n 0) {δ : ℝ} (hδ : 0 < δ) :
    volume (logDerivSublevelIcc Q n δ) < ENNReal.ofReal (16 * Real.pi * δ) := by
  rw [← ENNReal.ofReal_toReal (volume_logDerivSublevelIcc_lt_top Q n δ).ne]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    (volumeReal_logDerivSublevelIcc_lt_sixteen_pi hn hQ hδ)

/-- **Govorov–Lapenko real sublevel measure bound**: for `1 ≤ n`,
`Q ∈ restrictedUpperHalfDiskComplex n 0`, and `0 < δ`,
`volume.real (Q.logDerivSublevelIcc n δ) < 70 * Real.exp 1 * δ`. -/
theorem volumeReal_logDerivSublevelIcc_lt {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQ : Q ∈ restrictedUpperHalfDiskComplex n 0) {δ : ℝ} (hδ : 0 < δ) :
    volume.real (logDerivSublevelIcc Q n δ) < 70 * Real.exp 1 * δ :=
  (volumeReal_logDerivSublevelIcc_lt_sixteen_pi hn hQ hδ).trans
    (mul_lt_mul_of_pos_right (by linarith [Real.pi_lt_four, Real.exp_one_gt_d9]) hδ)

/-- **Govorov–Lapenko sublevel measure bound**: for `1 ≤ n`,
`Q ∈ restrictedUpperHalfDiskComplex n 0`, and `0 < δ`,
`volume (Q.logDerivSublevelIcc n δ) < ENNReal.ofReal (70 * Real.exp 1 * δ)`. -/
theorem volume_logDerivSublevelIcc_lt {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQ : Q ∈ restrictedUpperHalfDiskComplex n 0) {δ : ℝ} (hδ : 0 < δ) :
    volume (logDerivSublevelIcc Q n δ) < ENNReal.ofReal (70 * Real.exp 1 * δ) := by
  rw [← ENNReal.ofReal_toReal (volume_logDerivSublevelIcc_lt_top Q n δ).ne]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    (volumeReal_logDerivSublevelIcc_lt hn hQ hδ)

/-- **Degree-zero boundary counterexample**: at `n = 0`, the constant polynomial `1 : ℂ[X]`
belongs to `restrictedUpperHalfDiskComplex 0 0`, is nonzero and nonvanishing on `[-1, 1]`, yet at
`δ = 1 / 200 > 0` its logarithmic-derivative sublevel set equals `[-1, 1]` of measure `2`,
refuting `volume.real ((1 : ℂ[X]).logDerivSublevelIcc 0 δ) < 70 * Real.exp 1 * δ`. -/
theorem not_volumeReal_logDerivSublevelIcc_lt_zero :
    (1 : ℂ[X]) ∈ restrictedUpperHalfDiskComplex 0 0 ∧
      (1 : ℂ[X]) ≠ 0 ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, (1 : ℂ[X]).eval (x : ℂ) ≠ 0) ∧
      (0 : ℝ) < 1 / 200 ∧
      ¬ (volume.real (logDerivSublevelIcc (1 : ℂ[X]) 0 (1 / 200)) <
        70 * Real.exp 1 * (1 / 200)) := by
  refine ⟨?_, one_ne_zero, fun _ _ ↦ by simp, by norm_num, ?_⟩
  · simpa using X_pow_mem_restrictedUpperHalfDiskComplex (n := 0) (k := 0) (m := 0) le_rfl le_rfl
  · have hset : logDerivSublevelIcc (1 : ℂ[X]) 0 (1 / 200) = Set.Icc (-1 : ℝ) 1 := by ext x; simp
    have hvol : volume.real (Set.Icc (-1 : ℝ) 1) = 2 := by
      simp [Measure.real, Real.volume_Icc]; norm_num
    rw [hset, hvol]; linarith [Real.exp_one_lt_d9]

end SublevelBounds

/-! ### Komarov's Reverse Markov Inequality on `[-1, 1]` -/

section Komarov

private lemma volume_logDerivSublevelIcc_one_div_thirteen_lt {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQ : Q ∈ restrictedUpperHalfDiskComplex n 0) :
    volume (logDerivSublevelIcc Q n (1 / 13)) < volume (Set.Icc (-1 : ℝ) 1) := by
  set E : Set ℝ := logDerivSublevelIcc Q n (1 / 13)
  by_contra hnot_lt
  have hae : E =ᵐ[volume] Set.Icc (-1 : ℝ) 1 :=
    MeasureTheory.ae_eq_of_subset_of_measure_ge (logDerivSublevelIcc_subset_Icc Q n (1 / 13))
      (not_lt.mp hnot_lt) (measurableSet_logDerivSublevelIcc Q n (1 / 13)).nullMeasurableSet
      (by simp [Real.volume_Icc])
  have hint_eq : ∫ x in E, (1 + x ^ 2)⁻¹ = Real.pi / 2 := by
    rw [setIntegral_congr_set hae, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hinv := integral_inv_one_add_sq (a := (-1 : ℝ)) (b := (1 : ℝ))
    simp only [Real.arctan_one, Real.arctan_neg] at hinv
    linarith
  have hw := setIntegral_inv_one_add_sq_logDerivSublevelIcc_le hn hQ
    (by norm_num : (0 : ℝ) < 1 / 13)
  change (2 * Real.pi)⁻¹ * ∫ x in E, (1 + x ^ 2)⁻¹ ≤ 4 * (1 / 13) / (1 + 4 * (1 / 13)) at hw
  rw [hint_eq] at hw
  have hquarter : (2 * Real.pi)⁻¹ * (Real.pi / 2) = (1 / 4 : ℝ) := by
    field_simp [Real.pi_ne_zero]; ring
  rw [hquarter] at hw
  norm_num at hw

/-- **Komarov's reverse Markov inequality on `[-1, 1]`**: for every `n : ℕ` and every complex
polynomial `P ∈ restrictedUpperHalfDiskComplex n 0`,
`2 / (3 * √(210 * e)) * √n * ‖P‖_{[-1,1]} ≤ ‖P'‖_{[-1,1]}`. -/
theorem komarov_Icc_supNorm_le (n : ℕ) {P : ℂ[X]}
    (hP : P ∈ restrictedUpperHalfDiskComplex n 0) :
    2 / (3 * Real.sqrt (210 * Real.exp 1)) * Real.sqrt n *
      supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ)) ≤
        supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) := by
  rcases eq_or_ne n 0 with rfl | hn0; · simp [supNorm_nonneg]
  rcases eq_or_ne P 0 with rfl | hP0; · simp
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  set S : ℝ := supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ))
  set S' : ℝ := supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ))
  set M : ℝ := 2 / (3 * Real.sqrt (210 * Real.exp 1)) * Real.sqrt n
  have hS_pos : 0 < S := (supNorm_Icc_eval_ofReal_pos_iff (by norm_num : (-1 : ℝ) < 1)).mpr hP0
  have hn_pos : (0 : ℝ) < n := by positivity
  have hexp_pos : 0 < 210 * Real.exp 1 := by positivity
  have hM_pos : 0 < M := by dsimp [M]; positivity
  by_contra hnot_le
  have hlt : S' < M * S := not_le.mp hnot_le
  obtain ⟨x₀, hx₀, hmax⟩ := exists_mem_Icc_norm_eval_eq_supNorm P (by norm_num : (-1 : ℝ) ≤ 1)
  set r : ℝ := (2 * M)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (by positivity)
  set J : Set ℝ := Set.Icc (x₀ - r) (x₀ + r) ∩ Set.Icc (-1 : ℝ) 1
  have hrefute : ∀ δ : ℝ, 0 < δ →
      volume (logDerivSublevelIcc P n δ) < volume J → M ≤ (n : ℝ) * δ / 2 → False :=
    fun δ hδ hvol hM_le ↦ by
      have hnonempty : (J \ logDerivSublevelIcc P n δ).Nonempty := by
        rw [Set.nonempty_iff_ne_empty, Ne, Set.sdiff_eq_empty]
        exact fun hsub ↦ hvol.not_ge (measure_mono hsub)
      obtain ⟨y, hyJ, hy_not⟩ := hnonempty
      have hy_half : 1 / 2 * S ≤ ‖P.eval (y : ℂ)‖ :=
        half_supNorm_Icc_le_norm_eval hlt.le hx₀ hmax hyJ
      have hy_pos : 0 < ‖P.eval (y : ℂ)‖ := by linarith
      have hy_gt : (n : ℝ) * δ < ‖P.derivative.eval (y : ℂ) / P.eval (y : ℂ)‖ := by
        by_contra hle_d; exact hy_not ⟨hyJ.2, norm_pos_iff.mp hy_pos, not_lt.mp hle_d⟩
      rw [norm_div, lt_div_iff₀ hy_pos] at hy_gt
      have hy_le_sup := norm_eval_ofReal_le_supNorm_Icc P.derivative hyJ.2
      have hchain : M * S < S' := calc
        M * S ≤ ((n : ℝ) * δ / 2) * S := mul_le_mul_of_nonneg_right hM_le hS_pos.le
        _ = (n : ℝ) * δ * (1 / 2 * S) := by ring
        _ ≤ (n : ℝ) * δ * ‖P.eval (y : ℂ)‖ := mul_le_mul_of_nonneg_left hy_half (by positivity)
        _ < ‖P.derivative.eval (y : ℂ)‖ := hy_gt
        _ ≤ S' := hy_le_sup
      linarith
  rcases le_or_gt 2 r with hr_ge | hr_lt
  · have hJ_eq : J = Set.Icc (-1 : ℝ) 1 := by
      ext y; simp only [J, Set.mem_inter_iff, Set.mem_Icc]
      exact ⟨And.right, fun hy ↦ ⟨⟨by linarith [hx₀.2, hy.1], by linarith [hx₀.1, hy.2]⟩, hy⟩⟩
    have hvol : volume (logDerivSublevelIcc P n (1 / 13)) < volume J :=
      hJ_eq ▸ volume_logDerivSublevelIcc_one_div_thirteen_lt hn1 hP
    have hsqrt_23 : (23 : ℝ) ≤ Real.sqrt (210 * Real.exp 1) :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 23)).symm.trans_le
        (Real.sqrt_le_sqrt (by linarith [Real.exp_one_gt_d9]))
    have hcoef : 2 / (3 * Real.sqrt (210 * Real.exp 1)) ≤ 1 / 26 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hsqrt_le_n : Real.sqrt n ≤ (n : ℝ) := by
      have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt n := by
        simpa using Real.sqrt_le_sqrt (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)
      nlinarith [Real.mul_self_sqrt hn_pos.le]
    have hM_le : M ≤ (n : ℝ) * (1 / 13) / 2 :=
      (mul_le_mul hcoef hsqrt_le_n (Real.sqrt_nonneg n) (by norm_num)).trans_eq (by ring)
    exact hrefute (1 / 13) (by norm_num) hvol hM_le
  · have hJ_len : ENNReal.ofReal (r / 2) ≤ volume J := by
      rw [show J = Set.Icc (max (x₀ - r) (-1)) (min (x₀ + r) 1) from Set.Icc_inter_Icc,
        Real.volume_Icc]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases min_cases (x₀ + r) 1 with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases max_cases (x₀ - r) (-1) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hx₀.1, hx₀.2]
    set δ : ℝ := (r / 2) / (16 * Real.pi)
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hvol : volume (logDerivSublevelIcc P n δ) < volume J := by
      have hlt_pi := volume_logDerivSublevelIcc_lt_sixteen_pi hn1 hP hδ_pos
      rw [show 16 * Real.pi * δ = r / 2 by dsimp [δ]; field_simp [hpi_pos.ne']] at hlt_pi
      exact hlt_pi.trans_le hJ_len
    have hM_sq : M ^ 2 = 4 * (n : ℝ) / (1890 * Real.exp 1) := by
      dsimp [M]; rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hexp_pos.le, Real.sq_sqrt hn_pos.le]
      ring
    have hM_le : M ≤ (n : ℝ) * δ / 2 := by
      rw [show (n : ℝ) * δ / 2 = (n : ℝ) / (128 * Real.pi * M) by
        dsimp [δ, r]; field_simp [hpi_pos.ne', hM_pos.ne']; ring, le_div_iff₀ (by positivity)]
      calc
        M * (128 * Real.pi * M) = 128 * Real.pi * M ^ 2 := by ring
        _ = (128 * Real.pi * 4) * (n : ℝ) / (1890 * Real.exp 1) := by rw [hM_sq]; ring
        _ ≤ (1890 * Real.exp 1) * (n : ℝ) / (1890 * Real.exp 1) := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (by linarith [Real.pi_lt_four, Real.exp_one_gt_d9]) hn_pos.le) (by positivity)
        _ = (n : ℝ) := mul_div_cancel_left₀ (n : ℝ) (by positivity)
    exact hrefute δ hδ_pos hvol hM_le

/-- Real-polynomial specialization of `Polynomial.komarov_Icc_supNorm_le` for
`P ∈ restrictedUpperHalfDiskReal n 0`. -/
theorem komarov_Icc_supNorm_le_real (n : ℕ) {P : ℝ[X]}
    (hP : P ∈ restrictedUpperHalfDiskReal n 0) :
    2 / (3 * Real.sqrt (210 * Real.exp 1)) * Real.sqrt n *
      supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval x) ≤
        supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x) := by
  have h := komarov_Icc_supNorm_le n (mem_restrictedUpperHalfDiskReal_iff.mp hP)
  rwa [derivative_map, supNorm_eval_map_ofReal, supNorm_eval_map_ofReal] at h

end Komarov

end Papers.arxiv_1909_10118

end

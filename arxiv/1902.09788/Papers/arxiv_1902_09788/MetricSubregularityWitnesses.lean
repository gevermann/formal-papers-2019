module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernest K. Ryu, Robert Hannah, Wotao Yin,
   "Scaled Relative Graphs: Nonexpansive operators via 2D Euclidean Geometry", arXiv:1902.09788v4,
   https://arxiv.org/abs/1902.09788, DOI: https://doi.org/10.1007/s10107-021-01639-w. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1902_09788.MetricSubregularity

/-!
# Metric Subregularity: Infinite-Dimensional `ℓ²` Non-Vacuity Witnesses

Third module for Section 5 (lines 4714–5844) of `arXiv:1902.09788v4` (`main.tex`), proved under
standard Lean axioms, providing concrete infinite-dimensional non-vacuity witnesses on
`lp (fun _ : ℕ ↦ ℝ) 2` for both the `1 / γ ≤ L` impossibility regime and the `0 < L < 1 / γ`,
`0 < α ≤ γ` sharp contraction regime.

## Main declarations

- `exists_l2_impossibility_witness`
- `exists_l2_sharp_contraction_witness`

## Source correspondence

Anchored to `arXiv:1902.09788v4` (`main.tex`), Section 5.2 (lines 4830–5027):
- Infinite-dimensional witnesses on `lp (fun _ : ℕ ↦ ℝ) 2`:
  `exists_l2_impossibility_witness` (valid unconditionally for all `α, θ : ℝ`),
  `exists_l2_sharp_contraction_witness`.

## Formalization Notes

See `Papers.arxiv_1902_09788.MetricSubregularity` for the Theorem 5.2 Part 2 (`α > γ`) step-size
discrepancy and its sharp `α ≤ γ` amendment.
-/

@[expose] public section

namespace Papers.arxiv_1902_09788

open ComplexConjugate Filter MonotoneOperator Set Topology
open scoped ENNReal InnerProductSpace Pointwise Real

private lemma norm_sq_complex_eq'' (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq z).symm

/-! ### Infinite-Dimensional Intended-Domain Non-Vacuity on `lp (fun _ : ℕ ↦ ℝ) 2` -/

private lemma l2BlockOp_mem (z w : ℂ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun n : ℕ ↦ if n = 0 then z.re * x 0 - z.im * x 1
      else if n = 1 then z.im * x 0 + z.re * x 1
      else if Even n then w.re * x n - w.im * x (n + 1)
      else w.im * x (n - 1) + w.re * x n) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hx_mem := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num)] at hx_mem
  have hx_sq : Summable fun n : ℕ ↦ ‖x n‖ ^ 2 := by
    simpa [Real.rpow_two] using hx_mem
  have hshift : Summable fun n : ℕ ↦ ‖x (n + 1)‖ ^ 2 :=
    (summable_nat_add_iff 1).mpr hx_sq
  have hprev : Summable fun n : ℕ ↦ ‖x (n - 1)‖ ^ 2 :=
    (summable_nat_add_iff 1).mp (by simpa using hx_sq)
  let C : ℝ := 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2 + 1)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (((hx_sq.add hshift).add hprev).mul_left C)
  have hpow2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [hpow2, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hz_sq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := (norm_sq_complex_eq'' z).symm
  have hw_sq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := (norm_sq_complex_eq'' w).symm
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [↓reduceIte]
    have h1 : (z.re * x 0 - z.im * x 1) ^ 2 ≤ 2 * (z.re ^ 2 * x 0 ^ 2 + z.im ^ 2 * x 1 ^ 2) := by
      nlinarith [sq_nonneg (z.re * x 0 + z.im * x 1)]
    have h2 : 2 * (z.re ^ 2 * x 0 ^ 2 + z.im ^ 2 * x 1 ^ 2) ≤
        2 * ‖z‖ ^ 2 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
      rw [← hz_sq, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      nlinarith [sq_nonneg z.re, sq_nonneg z.im, sq_nonneg (x 0), sq_nonneg (x 1)]
    calc (z.re * x 0 - z.im * x 1) ^ 2
        ≤ 2 * ‖z‖ ^ 2 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := h1.trans h2
      _ ≤ C * ((‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) + ‖x 0‖ ^ 2) := by
          dsimp [C]
          nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖w‖, sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp only [one_ne_zero, ↓reduceIte]
      have h1 : (z.im * x 0 + z.re * x 1) ^ 2 ≤ 2 * (z.im ^ 2 * x 0 ^ 2 + z.re ^ 2 * x 1 ^ 2) := by
        nlinarith [sq_nonneg (z.im * x 0 - z.re * x 1)]
      have h2 : 2 * (z.im ^ 2 * x 0 ^ 2 + z.re ^ 2 * x 1 ^ 2) ≤
          2 * ‖z‖ ^ 2 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
        rw [← hz_sq, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        nlinarith [sq_nonneg z.re, sq_nonneg z.im, sq_nonneg (x 0), sq_nonneg (x 1)]
      calc (z.im * x 0 + z.re * x 1) ^ 2
          ≤ 2 * ‖z‖ ^ 2 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := h1.trans h2
        _ ≤ C * ((‖x 1‖ ^ 2 + ‖x 2‖ ^ 2) + ‖x 0‖ ^ 2) := by
            dsimp [C]
            nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖w‖, sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖,
              sq_nonneg ‖x 2‖]
    · simp only [hn0, hn1, ↓reduceIte]
      by_cases hev : Even n
      · simp only [hev, ↓reduceIte]
        have h1 : (w.re * x n - w.im * x (n + 1)) ^ 2 ≤
            2 * (w.re ^ 2 * x n ^ 2 + w.im ^ 2 * x (n + 1) ^ 2) := by
          nlinarith [sq_nonneg (w.re * x n + w.im * x (n + 1))]
        have h2 : 2 * (w.re ^ 2 * x n ^ 2 + w.im ^ 2 * x (n + 1) ^ 2) ≤
            2 * ‖w‖ ^ 2 * (‖x n‖ ^ 2 + ‖x (n + 1)‖ ^ 2) := by
          rw [← hw_sq, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
          nlinarith [sq_nonneg w.re, sq_nonneg w.im, sq_nonneg (x n), sq_nonneg (x (n + 1))]
        calc (w.re * x n - w.im * x (n + 1)) ^ 2
            ≤ 2 * ‖w‖ ^ 2 * (‖x n‖ ^ 2 + ‖x (n + 1)‖ ^ 2) := h1.trans h2
          _ ≤ C * ((‖x n‖ ^ 2 + ‖x (n + 1)‖ ^ 2) + ‖x (n - 1)‖ ^ 2) := by
              dsimp [C]
              nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖w‖, sq_nonneg ‖x n‖,
                sq_nonneg ‖x (n + 1)‖, sq_nonneg ‖x (n - 1)‖]
      · simp only [hev, ↓reduceIte]
        have h1 : (w.im * x (n - 1) + w.re * x n) ^ 2 ≤
            2 * (w.im ^ 2 * x (n - 1) ^ 2 + w.re ^ 2 * x n ^ 2) := by
          nlinarith [sq_nonneg (w.im * x (n - 1) - w.re * x n)]
        have h2 : 2 * (w.im ^ 2 * x (n - 1) ^ 2 + w.re ^ 2 * x n ^ 2) ≤
            2 * ‖w‖ ^ 2 * (‖x (n - 1)‖ ^ 2 + ‖x n‖ ^ 2) := by
          rw [← hw_sq, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
          nlinarith [sq_nonneg w.re, sq_nonneg w.im, sq_nonneg (x (n - 1)), sq_nonneg (x n)]
        calc (w.im * x (n - 1) + w.re * x n) ^ 2
            ≤ 2 * ‖w‖ ^ 2 * (‖x (n - 1)‖ ^ 2 + ‖x n‖ ^ 2) := h1.trans h2
          _ ≤ C * ((‖x n‖ ^ 2 + ‖x (n + 1)‖ ^ 2) + ‖x (n - 1)‖ ^ 2) := by
              dsimp [C]
              nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖w‖, sq_nonneg ‖x n‖,
                sq_nonneg ‖x (n + 1)‖, sq_nonneg ‖x (n - 1)‖]

private noncomputable def l2BlockOp (z w : ℂ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n ↦ if n = 0 then z.re * x 0 - z.im * x 1
    else if n = 1 then z.im * x 0 + z.re * x 1
    else if Even n then w.re * x n - w.im * x (n + 1)
    else w.im * x (n - 1) + w.re * x n, l2BlockOp_mem z w x⟩

private lemma l2BlockOp_apply_zero (z w : ℂ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2BlockOp z w x 0 = z.re * x 0 - z.im * x 1 := rfl

private lemma l2BlockOp_apply_one (z w : ℂ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2BlockOp z w x 1 = z.im * x 0 + z.re * x 1 := rfl

private lemma l2BlockOp_apply_even (z w : ℂ) (x : lp (fun _ : ℕ ↦ ℝ) 2) {n : ℕ}
    (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hev : Even n) :
    l2BlockOp z w x n = w.re * x n - w.im * x (n + 1) := by
  change (if n = 0 then _ else if n = 1 then _ else if Even n then _ else _) = _
  simp [hn0, hn1, hev]

private lemma l2BlockOp_apply_odd (z w : ℂ) (x : lp (fun _ : ℕ ↦ ℝ) 2) {n : ℕ}
    (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hodd : ¬ Even n) :
    l2BlockOp z w x n = w.im * x (n - 1) + w.re * x n := by
  change (if n = 0 then _ else if n = 1 then _ else if Even n then _ else _) = _
  simp [hn0, hn1, hodd]

private lemma l2BlockOp_sub (z w : ℂ) (x y : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2BlockOp z w x - l2BlockOp z w y = l2BlockOp z w (x - y) := by
  ext n
  rw [lp.coeFn_sub, Pi.sub_apply]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [l2BlockOp_apply_zero, lp.coeFn_sub, Pi.sub_apply]; ring
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp only [l2BlockOp_apply_one, lp.coeFn_sub, Pi.sub_apply]; ring
    · by_cases hev : Even n
      · simp only [l2BlockOp_apply_even _ _ _ hn0 hn1 hev, lp.coeFn_sub, Pi.sub_apply]; ring
      · simp only [l2BlockOp_apply_odd _ _ _ hn0 hn1 hev, lp.coeFn_sub, Pi.sub_apply]; ring

private lemma l2BlockOp_add (z₁ z₂ w₁ w₂ : ℂ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2BlockOp z₁ w₁ x + l2BlockOp z₂ w₂ x = l2BlockOp (z₁ + z₂) (w₁ + w₂) x := by
  ext n
  rw [lp.coeFn_add, Pi.add_apply]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [l2BlockOp_apply_zero, Complex.add_re, Complex.add_im]; ring
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp only [l2BlockOp_apply_one, Complex.add_re, Complex.add_im]; ring
    · by_cases hev : Even n
      · simp only [l2BlockOp_apply_even _ _ _ hn0 hn1 hev, Complex.add_re, Complex.add_im]; ring
      · simp only [l2BlockOp_apply_odd _ _ _ hn0 hn1 hev, Complex.add_re, Complex.add_im]; ring

private lemma l2BlockOp_smul (c : ℝ) (z w : ℂ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    c • l2BlockOp z w x = l2BlockOp ((c : ℂ) * z) ((c : ℂ) * w) x := by
  ext n
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [l2BlockOp_apply_zero]; ring
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp [l2BlockOp_apply_one]; ring
    · by_cases hev : Even n
      · simp [l2BlockOp_apply_even _ _ _ hn0 hn1 hev]; ring
      · simp [l2BlockOp_apply_odd _ _ _ hn0 hn1 hev]; ring

private lemma l2BlockOp_comp (z₁ z₂ w₁ w₂ : ℂ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2BlockOp z₁ w₁ (l2BlockOp z₂ w₂ x) = l2BlockOp (z₁ * z₂) (w₁ * w₂) x := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [l2BlockOp_apply_zero, l2BlockOp_apply_one]; ring
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp [l2BlockOp_apply_zero, l2BlockOp_apply_one]; ring
    · by_cases hev : Even n
      · have hn_odd : ¬ Even (n + 1) := by
          intro h
          have hev_succ : Even (n + 1) ↔ ¬ Even n := Nat.even_add_one
          exact (hev_succ.mp h) hev
        have hn1_ne0 : n + 1 ≠ 0 := by omega
        have hn1_ne1 : n + 1 ≠ 1 := by omega
        rw [l2BlockOp_apply_even _ _ _ hn0 hn1 hev, l2BlockOp_apply_even _ _ _ hn0 hn1 hev,
          l2BlockOp_apply_even _ _ _ hn0 hn1 hev, l2BlockOp_apply_odd _ _ _ hn1_ne0 hn1_ne1 hn_odd,
          Nat.add_sub_cancel]
        simp [Complex.mul_re, Complex.mul_im]; ring
      · have hn_ge3 : 3 ≤ n := by
          have : n ≠ 2 := fun h ↦ hev (h ▸ even_two)
          omega
        have hn1_ne0 : n - 1 ≠ 0 := by omega
        have hn1_ne1 : n - 1 ≠ 1 := by omega
        have hn1_ev : Even (n - 1) := by
          have : Even (n - 1) ↔ ¬ Even n := by
            rw [Nat.even_sub (by omega : 1 ≤ n)]; simp
          exact this.mpr hev
        have hsub_add : n - 1 + 1 = n := by omega
        rw [l2BlockOp_apply_odd _ _ _ hn0 hn1 hev, l2BlockOp_apply_odd _ _ _ hn0 hn1 hev,
          l2BlockOp_apply_odd _ _ _ hn0 hn1 hev, l2BlockOp_apply_even _ _ _ hn1_ne0 hn1_ne1 hn1_ev,
          hsub_add]
        simp [Complex.mul_re, Complex.mul_im]; ring

private lemma l2BlockOp_one_one : l2BlockOp (1 : ℂ) (1 : ℂ) = id := by
  funext x; ext n
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [l2BlockOp_apply_zero]
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp [l2BlockOp_apply_one]
    · by_cases hev : Even n
      · simp [l2BlockOp_apply_even _ _ _ hn0 hn1 hev]
      · simp [l2BlockOp_apply_odd _ _ _ hn0 hn1 hev]

private lemma tsum_even_add_odd_real {f : ℕ → ℝ} (he : Summable fun k ↦ f (2 * k))
    (ho : Summable fun k ↦ f (2 * k + 1)) :
    ∑' n : ℕ, f n = ∑' k : ℕ, (f (2 * k) + f (2 * k + 1)) := by
  rw [(he.hasSum.even_add_odd ho.hasSum).tsum_eq, Summable.tsum_add he ho]

private lemma lp_norm_sq_eq_tsum (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖x‖ ^ 2 = ∑' n : ℕ, x n ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
  have hp : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [hp] at h
  have h1 : ‖x‖ ^ 2 = ‖x‖ ^ (2 : ℝ) := (Real.rpow_two ‖x‖).symm
  rw [h1, h]
  refine tsum_congr fun n ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma lp_summable_sq (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Summable fun n : ℕ ↦ x n ^ 2 := by
  have hm := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num)] at hm
  refine hm.congr fun n ↦ ?_
  have hp : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [hp, Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_l2BlockOp_bounds (z w : ℂ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    (‖z‖ ≤ ‖w‖ → ‖z‖ ^ 2 * ‖x‖ ^ 2 ≤ ‖l2BlockOp z w x‖ ^ 2 ∧
      ‖l2BlockOp z w x‖ ^ 2 ≤ ‖w‖ ^ 2 * ‖x‖ ^ 2) ∧
    (‖w‖ ≤ ‖z‖ → ‖w‖ ^ 2 * ‖x‖ ^ 2 ≤ ‖l2BlockOp z w x‖ ^ 2 ∧
      ‖l2BlockOp z w x‖ ^ 2 ≤ ‖z‖ ^ 2 * ‖x‖ ^ 2) := by
  have hx_sq : Summable fun n : ℕ ↦ x n ^ 2 := lp_summable_sq x
  have hy_sq : Summable fun n : ℕ ↦ l2BlockOp z w x n ^ 2 := lp_summable_sq (l2BlockOp z w x)
  have hnorm_x : ‖x‖ ^ 2 = ∑' n : ℕ, x n ^ 2 := lp_norm_sq_eq_tsum x
  have hnorm_y : ‖l2BlockOp z w x‖ ^ 2 = ∑' n : ℕ, l2BlockOp z w x n ^ 2 :=
    lp_norm_sq_eq_tsum (l2BlockOp z w x)
  have hterm : ∀ k : ℕ,
      (l2BlockOp z w x (2 * k) ^ 2 + l2BlockOp z w x (2 * k + 1) ^ 2) =
        (if k = 0 then ‖z‖ ^ 2 else ‖w‖ ^ 2) * (x (2 * k) ^ 2 + x (2 * k + 1) ^ 2) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [mul_zero, zero_add, ↓reduceIte, l2BlockOp_apply_zero, l2BlockOp_apply_one]
      rw [norm_sq_complex_eq'' z]; ring
    · have h2k0 : 2 * k ≠ 0 := by omega
      have h2k1 : 2 * k ≠ 1 := by omega
      have h2k_ev : Even (2 * k) := ⟨k, by ring⟩
      have h2k1_0 : 2 * k + 1 ≠ 0 := by omega
      have h2k1_1 : 2 * k + 1 ≠ 1 := by omega
      have h2k1_odd : ¬ Even (2 * k + 1) := by
        intro h
        exact absurd ((Nat.even_add_one).mp h) (by simp [h2k_ev])
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [l2BlockOp_apply_even _ _ _ h2k0 h2k1 h2k_ev,
        l2BlockOp_apply_odd _ _ _ h2k1_0 h2k1_1 h2k1_odd, hsub, ite_eq_right (fun h ↦ absurd h hk)]
      rw [norm_sq_complex_eq'' w]; ring
  have hxe : Summable fun k : ℕ ↦ x (2 * k) ^ 2 := hx_sq.comp_injective (fun a b h ↦ by omega)
  have hxo : Summable fun k : ℕ ↦ x (2 * k + 1) ^ 2 := hx_sq.comp_injective (fun a b h ↦ by omega)
  have hye : Summable fun k : ℕ ↦ l2BlockOp z w x (2 * k) ^ 2 :=
    hy_sq.comp_injective (fun a b h ↦ by omega)
  have hyo : Summable fun k : ℕ ↦ l2BlockOp z w x (2 * k + 1) ^ 2 :=
    hy_sq.comp_injective (fun a b h ↦ by omega)
  have hx_eo : ‖x‖ ^ 2 = ∑' k : ℕ, (x (2 * k) ^ 2 + x (2 * k + 1) ^ 2) := by
    rw [hnorm_x, tsum_even_add_odd_real hxe hxo]
  have hy_eo : ‖l2BlockOp z w x‖ ^ 2 =
      ∑' k : ℕ, (l2BlockOp z w x (2 * k) ^ 2 + l2BlockOp z w x (2 * k + 1) ^ 2) := by
    rw [hnorm_y]
    exact tsum_even_add_odd_real hye hyo
  have hpair_x : Summable fun k : ℕ ↦ (x (2 * k) ^ 2 + x (2 * k + 1) ^ 2) := hxe.add hxo
  have hpair_y : Summable fun k : ℕ ↦
      (l2BlockOp z w x (2 * k) ^ 2 + l2BlockOp z w x (2 * k + 1) ^ 2) := hye.add hyo
  constructor
  · intro hzw
    have hzw_sq : ‖z‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzw 2
    constructor
    · rw [hx_eo, hy_eo, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun k ↦ ?_) (hpair_x.mul_left _) hpair_y
      rw [hterm]
      by_cases hk : k = 0
      · subst hk; simp only [↓reduceIte, le_refl]
      · simp only [hk, ↓reduceIte]; exact mul_le_mul_of_nonneg_right hzw_sq (by positivity)
    · rw [hx_eo, hy_eo, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun k ↦ ?_) hpair_y (hpair_x.mul_left _)
      rw [hterm]
      by_cases hk : k = 0
      · subst hk; simp only [↓reduceIte]; exact mul_le_mul_of_nonneg_right hzw_sq (by positivity)
      · simp only [hk, ↓reduceIte, le_refl]
  · intro hwz
    have hwz_sq : ‖w‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwz 2
    constructor
    · rw [hx_eo, hy_eo, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun k ↦ ?_) (hpair_x.mul_left _) hpair_y
      rw [hterm]
      by_cases hk : k = 0
      · subst hk; simp only [↓reduceIte]; exact mul_le_mul_of_nonneg_right hwz_sq (by positivity)
      · simp only [hk, ↓reduceIte, le_refl]
    · rw [hx_eo, hy_eo, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun k ↦ ?_) hpair_y (hpair_x.mul_left _)
      rw [hterm]
      by_cases hk : k = 0
      · subst hk; simp only [↓reduceIte, le_refl]
      · simp only [hk, ↓reduceIte]; exact mul_le_mul_of_nonneg_right hwz_sq (by positivity)

private lemma inner_l2BlockOp_bounds (z w : ℂ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    (z.re ≤ w.re → z.re * ‖x‖ ^ 2 ≤ ⟪x, l2BlockOp z w x⟫_ℝ) ∧
    (w.re ≤ z.re → w.re * ‖x‖ ^ 2 ≤ ⟪x, l2BlockOp z w x⟫_ℝ) := by
  have hx_sq : Summable fun n : ℕ ↦ x n ^ 2 := lp_summable_sq x
  have hin_s : Summable fun n : ℕ ↦ x n * l2BlockOp z w x n := by
    have hs := lp.summable_inner (𝕜 := ℝ) x (l2BlockOp z w x)
    refine hs.congr fun n ↦ ?_
    simp [RCLike.inner_apply, conj_trivial, mul_comm]
  have hnorm_x : ‖x‖ ^ 2 = ∑' n : ℕ, x n ^ 2 := lp_norm_sq_eq_tsum x
  have hin_eq : ⟪x, l2BlockOp z w x⟫_ℝ = ∑' n : ℕ, x n * l2BlockOp z w x n := by
    rw [lp.inner_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    simp [RCLike.inner_apply, conj_trivial, mul_comm]
  have hxe : Summable fun k : ℕ ↦ x (2 * k) ^ 2 := hx_sq.comp_injective (fun a b h ↦ by omega)
  have hxo : Summable fun k : ℕ ↦ x (2 * k + 1) ^ 2 := hx_sq.comp_injective (fun a b h ↦ by omega)
  have hie : Summable fun k : ℕ ↦ x (2 * k) * l2BlockOp z w x (2 * k) :=
    hin_s.comp_injective (fun a b h ↦ by omega)
  have hio : Summable fun k : ℕ ↦ x (2 * k + 1) * l2BlockOp z w x (2 * k + 1) :=
    hin_s.comp_injective (fun a b h ↦ by omega)
  have hx_eo : ‖x‖ ^ 2 = ∑' k : ℕ, (x (2 * k) ^ 2 + x (2 * k + 1) ^ 2) := by
    rw [hnorm_x, tsum_even_add_odd_real hxe hxo]
  have hi_eo : ⟪x, l2BlockOp z w x⟫_ℝ =
      ∑' k : ℕ, (x (2 * k) * l2BlockOp z w x (2 * k) +
        x (2 * k + 1) * l2BlockOp z w x (2 * k + 1)) := by
    rw [hin_eq]
    exact tsum_even_add_odd_real hie hio
  have hterm : ∀ k : ℕ,
      (x (2 * k) * l2BlockOp z w x (2 * k) + x (2 * k + 1) * l2BlockOp z w x (2 * k + 1)) =
        (if k = 0 then z.re else w.re) * (x (2 * k) ^ 2 + x (2 * k + 1) ^ 2) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [mul_zero, zero_add, ↓reduceIte, l2BlockOp_apply_zero, l2BlockOp_apply_one]
      ring
    · have h2k0 : 2 * k ≠ 0 := by omega
      have h2k1 : 2 * k ≠ 1 := by omega
      have h2k_ev : Even (2 * k) := ⟨k, by ring⟩
      have h2k1_0 : 2 * k + 1 ≠ 0 := by omega
      have h2k1_1 : 2 * k + 1 ≠ 1 := by omega
      have h2k1_odd : ¬ Even (2 * k + 1) := by
        intro h
        exact absurd ((Nat.even_add_one).mp h) (by simp [h2k_ev])
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [l2BlockOp_apply_even _ _ _ h2k0 h2k1 h2k_ev,
        l2BlockOp_apply_odd _ _ _ h2k1_0 h2k1_1 h2k1_odd, hsub, ite_eq_right (fun h ↦ absurd h hk)]
      ring
  constructor
  · intro hzw
    rw [hx_eo, hi_eo, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) ((hxe.add hxo).mul_left _) (hie.add hio)
    rw [hterm]
    by_cases hk : k = 0
    · subst hk; simp only [↓reduceIte, le_refl]
    · simp only [hk, ↓reduceIte]; exact mul_le_mul_of_nonneg_right hzw (by positivity)
  · intro hwz
    rw [hx_eo, hi_eo, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) ((hxe.add hxo).mul_left _) (hie.add hio)
    rw [hterm]
    by_cases hk : k = 0
    · subst hk; simp only [↓reduceIte]; exact mul_le_mul_of_nonneg_right hwz (by positivity)
    · simp only [hk, ↓reduceIte, le_refl]

private lemma isMaximalMonotone_l2BlockOp {z w : ℂ} (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) :
    IsMaximalMonotone (ofFun (l2BlockOp z w)) := by
  have hmono : IsMonotoneOperator (l2BlockOp z w) := fun x y ↦ by
    rw [real_inner_comm, show l2BlockOp z w x - l2BlockOp z w y = l2BlockOp z w (x - y) from
      l2BlockOp_sub z w x y]
    rcases le_total z.re w.re with hle | hle
    · exact (mul_nonneg hz (sq_nonneg _)).trans ((inner_l2BlockOp_bounds z w (x - y)).1 hle)
    · exact (mul_nonneg hw (sq_nonneg _)).trans ((inner_l2BlockOp_bounds z w (x - y)).2 hle)
  have hcont : Continuous (l2BlockOp z w) := by
    let M : ℝ := max ‖z‖ ‖w‖ + 1
    refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / M, by positivity, fun y hy ↦ ?_⟩
    rw [dist_eq_norm] at hy ⊢
    have hsq : ‖l2BlockOp z w y - l2BlockOp z w x‖ ^ 2 ≤ (M * ‖y - x‖) ^ 2 := by
      rw [l2BlockOp_sub, mul_pow]
      have hmax_sq : (max ‖z‖ ‖w‖) ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (le_trans (norm_nonneg _) (le_max_left _ _)) (by dsimp [M]; linarith) 2
      rcases le_total ‖z‖ ‖w‖ with hzw | hwz
      · have hup := ((norm_sq_l2BlockOp_bounds z w (y - x)).1 hzw).2
        have hw_eq : ‖w‖ = max ‖z‖ ‖w‖ := (max_eq_right hzw).symm
        rw [hw_eq] at hup
        exact hup.trans (mul_le_mul_of_nonneg_right hmax_sq (sq_nonneg _))
      · have hup := ((norm_sq_l2BlockOp_bounds z w (y - x)).2 hwz).2
        have hz_eq : ‖z‖ = max ‖z‖ ‖w‖ := (max_eq_left hwz).symm
        rw [hz_eq] at hup
        exact hup.trans (mul_le_mul_of_nonneg_right hmax_sq (sq_nonneg _))
    have hle : ‖l2BlockOp z w y - l2BlockOp z w x‖ ≤ M * ‖y - x‖ :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    calc ‖l2BlockOp z w y - l2BlockOp z w x‖
        ≤ M * ‖y - x‖ := hle
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hy (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  exact isMaximalMonotone_ofFun_of_continuous hmono hcont

private lemma isSetLipschitz_l2BlockOp {z w : ℂ} {L : ℝ} (hL : 0 ≤ L) (hz : ‖z‖ ≤ L)
    (hw : ‖w‖ ≤ L) : IsSetLipschitz L (ofFun (l2BlockOp z w)) := by
  intro x y u v hu hv
  rw [mem_ofFun_iff] at hu hv; subst hu; subst hv
  have hsq : ‖l2BlockOp z w x - l2BlockOp z w y‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
    rw [l2BlockOp_sub, mul_pow]
    rcases le_total ‖z‖ ‖w‖ with hzw | hwz
    · exact ((norm_sq_l2BlockOp_bounds z w (x - y)).1 hzw).2.trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw 2) (sq_nonneg _))
    · exact ((norm_sq_l2BlockOp_bounds z w (x - y)).2 hwz).2.trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2) (sq_nonneg _))
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mp hsq

private lemma mem_classInv_lipschitz_l2BlockOp {z w : ℂ} {γ : ℝ} (hγ : 0 < γ)
    (hz : 1 / γ ≤ ‖z‖) (hw : 1 / γ ≤ ‖w‖) :
    ofFun (l2BlockOp z w) ∈ onSpace (lp (fun _ : ℕ ↦ ℝ) 2) (classInv (lipschitzClass.{0} γ)) := by
  rw [mem_onSpace_classInv_lipschitzClass_sq_iff hγ.le]
  intro x y u v hu hv
  rw [mem_ofFun_iff] at hu hv; subst hu; subst hv
  have hlow : (1 / γ) ^ 2 * ‖x - y‖ ^ 2 ≤ ‖l2BlockOp z w (x - y)‖ ^ 2 := by
    rcases le_total ‖z‖ ‖w‖ with hzw | hwz
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hz 2)
        (sq_nonneg _)).trans ((norm_sq_l2BlockOp_bounds z w (x - y)).1 hzw).1
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw 2)
        (sq_nonneg _)).trans ((norm_sq_l2BlockOp_bounds z w (x - y)).2 hwz).1
  rw [← l2BlockOp_sub] at hlow
  have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ γ ^ 2)
  have h1 : γ ^ 2 * ((1 / γ) ^ 2 * ‖x - y‖ ^ 2) = ‖x - y‖ ^ 2 := by
    field_simp [hγ.ne']
  linarith

private lemma setResolvent_l2BlockOp {z w : ℂ} {α : ℝ}
    (hz : (1 : ℂ) + (α : ℂ) * z ≠ 0) (hw : (1 : ℂ) + (α : ℂ) * w ≠ 0) :
    setResolvent (ofFun (l2BlockOp z w)) α =
      ofFun (l2BlockOp (((1 : ℂ) + (α : ℂ) * z)⁻¹) (((1 : ℂ) + (α : ℂ) * w)⁻¹)) := by
  let z' : ℂ := ((1 : ℂ) + (α : ℂ) * z)⁻¹
  let w' : ℂ := ((1 : ℂ) + (α : ℂ) * w)⁻¹
  have hz_mul : ((1 : ℂ) + (α : ℂ) * z) * z' = 1 := mul_inv_cancel₀ hz
  have hw_mul : ((1 : ℂ) + (α : ℂ) * w) * w' = 1 := mul_inv_cancel₀ hw
  have hcomp : ∀ x : lp (fun _ : ℕ ↦ ℝ) 2,
      l2BlockOp z' w' x + α • l2BlockOp z w (l2BlockOp z' w' x) = x := by
    intro x
    calc l2BlockOp z' w' x + α • l2BlockOp z w (l2BlockOp z' w' x)
        = l2BlockOp z' w' x + l2BlockOp ((α : ℂ) * (z * z')) ((α : ℂ) * (w * w')) x := by
          rw [l2BlockOp_comp, l2BlockOp_smul]
      _ = l2BlockOp (z' + (α : ℂ) * (z * z')) (w' + (α : ℂ) * (w * w')) x :=
          l2BlockOp_add _ _ _ _ x
      _ = l2BlockOp (((1 : ℂ) + (α : ℂ) * z) * z') (((1 : ℂ) + (α : ℂ) * w) * w') x := by
          congr 1 <;> ring
      _ = x := by rw [hz_mul, hw_mul, l2BlockOp_one_one, id_eq]
  have hinj : Function.Injective (fun y ↦ y + α • l2BlockOp z w y) := by
    intro y₁ y₂ heq
    have hsub : (y₁ - y₂) + α • l2BlockOp z w (y₁ - y₂) = 0 := by
      rw [← l2BlockOp_sub, smul_sub]
      calc (y₁ - y₂) + (α • l2BlockOp z w y₁ - α • l2BlockOp z w y₂)
          = (y₁ + α • l2BlockOp z w y₁) - (y₂ + α • l2BlockOp z w y₂) := by abel
        _ = 0 := sub_eq_zero.mpr heq
    have hcomp2 : l2BlockOp ((1 : ℂ) + (α : ℂ) * z) ((1 : ℂ) + (α : ℂ) * w) (y₁ - y₂) = 0 := by
      calc l2BlockOp ((1 : ℂ) + (α : ℂ) * z) ((1 : ℂ) + (α : ℂ) * w) (y₁ - y₂)
          = l2BlockOp (1 : ℂ) (1 : ℂ) (y₁ - y₂) +
              l2BlockOp ((α : ℂ) * z) ((α : ℂ) * w) (y₁ - y₂) :=
            (l2BlockOp_add 1 ((α : ℂ) * z) 1 ((α : ℂ) * w) _).symm
        _ = (y₁ - y₂) + α • l2BlockOp z w (y₁ - y₂) := by
            rw [l2BlockOp_one_one, id_eq, l2BlockOp_smul]
        _ = 0 := hsub
    have hsq0 : ‖l2BlockOp ((1 : ℂ) + (α : ℂ) * z) ((1 : ℂ) + (α : ℂ) * w) (y₁ - y₂)‖ ^ 2 = 0 := by
      rw [hcomp2, norm_zero, zero_pow two_ne_zero]
    have hy0 : ‖y₁ - y₂‖ ^ 2 = 0 := by
      rcases le_total ‖(1 : ℂ) + (α : ℂ) * z‖ ‖(1 : ℂ) + (α : ℂ) * w‖ with hzw | hwz
      · have hlow := ((norm_sq_l2BlockOp_bounds _ _ (y₁ - y₂)).1 hzw).1
        rw [hsq0] at hlow
        have hpos : 0 < ‖(1 : ℂ) + (α : ℂ) * z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
        nlinarith [sq_nonneg ‖y₁ - y₂‖]
      · have hlow := ((norm_sq_l2BlockOp_bounds _ _ (y₁ - y₂)).2 hwz).1
        rw [hsq0] at hlow
        have hpos : 0 < ‖(1 : ℂ) + (α : ℂ) * w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
        nlinarith [sq_nonneg ‖y₁ - y₂‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hy0))
  funext x; ext y
  rw [mem_setResolvent_iff, mem_ofFun_iff]
  constructor
  · rintro ⟨u, hu, heq⟩
    rw [mem_ofFun_iff] at hu; subst hu
    exact hinj (heq.trans (hcomp x).symm)
  · intro hy; subst hy
    exact ⟨l2BlockOp z w (l2BlockOp z' w' x), rfl, hcomp x⟩

private lemma drsSetOp_l2BlockOp {z₁ w₁ z₂ w₂ : ℂ} {α θ : ℝ}
    (hz₁ : (1 : ℂ) + (α : ℂ) * z₁ ≠ 0) (hw₁ : (1 : ℂ) + (α : ℂ) * w₁ ≠ 0)
    (hz₂ : (1 : ℂ) + (α : ℂ) * z₂ ≠ 0) (hw₂ : (1 : ℂ) + (α : ℂ) * w₂ ≠ 0) :
    drsSetOp α θ (ofFun (l2BlockOp z₁ w₁)) (ofFun (l2BlockOp z₂ w₂)) =
      ofFun (l2BlockOp
        ((1 - (θ : ℂ)) + (θ : ℂ) *
          ((((1 : ℂ) - (α : ℂ) * z₁) / ((1 : ℂ) + (α : ℂ) * z₁)) *
           (((1 : ℂ) - (α : ℂ) * z₂) / ((1 : ℂ) + (α : ℂ) * z₂))))
        ((1 - (θ : ℂ)) + (θ : ℂ) *
          ((((1 : ℂ) - (α : ℂ) * w₁) / ((1 : ℂ) + (α : ℂ) * w₁)) *
           (((1 : ℂ) - (α : ℂ) * w₂) / ((1 : ℂ) + (α : ℂ) * w₂))))) := by
  have hrefl : ∀ (z w : ℂ), (1 : ℂ) + (α : ℂ) * z ≠ 0 → (1 : ℂ) + (α : ℂ) * w ≠ 0 →
      drsReflOp α (ofFun (l2BlockOp z w)) =
        ofFun (l2BlockOp (((1 : ℂ) - (α : ℂ) * z) / ((1 : ℂ) + (α : ℂ) * z))
          (((1 : ℂ) - (α : ℂ) * w) / ((1 : ℂ) + (α : ℂ) * w))) := by
    intro z w hz hw
    rw [drsReflOp_def, setResolvent_l2BlockOp hz hw, opSmul_ofFun, opSmul_ofFun, opAdd_ofFun]
    congr 1; funext x
    have hneg : (-1 : ℝ) • id x = l2BlockOp (-1 : ℂ) (-1 : ℂ) x := by
      rw [← l2BlockOp_one_one, l2BlockOp_smul]; simp
    have hpos : (2 : ℝ) • l2BlockOp ((1 + (α : ℂ) * z)⁻¹) ((1 + (α : ℂ) * w)⁻¹) x =
        l2BlockOp ((2 : ℂ) * (1 + (α : ℂ) * z)⁻¹) ((2 : ℂ) * (1 + (α : ℂ) * w)⁻¹) x := by
      rw [l2BlockOp_smul]; simp
    change (-1 : ℝ) • id x + (2 : ℝ) • l2BlockOp ((1 + (α : ℂ) * z)⁻¹) ((1 + (α : ℂ) * w)⁻¹) x = _
    rw [hneg, hpos, l2BlockOp_add]
    congr 1
    · field_simp [hz]; ring
    · field_simp [hw]; ring
  rw [drsSetOp_def, hrefl z₁ w₁ hz₁ hw₁, hrefl z₂ w₂ hz₂ hw₂, opComp_ofFun, opSmul_ofFun,
    opSmul_ofFun, opAdd_ofFun]
  congr 1; funext x
  rw [Function.comp_apply, l2BlockOp_comp, l2BlockOp_smul,
    show (1 - θ) • id x = l2BlockOp ((1 - (θ : ℂ))) ((1 - (θ : ℂ))) x by
      rw [← l2BlockOp_one_one, l2BlockOp_smul]; simp [Complex.ofReal_sub, Complex.ofReal_one],
    l2BlockOp_add]

private lemma one_add_mul_I_ne_zero {α s : ℝ} :
    (1 : ℂ) + (α : ℂ) * ((s : ℂ) * Complex.I) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp at hre

private lemma drs_imag_witness_mul_eq {α γ : ℝ} (hγ : γ ≠ 0) :
    (((1 : ℂ) - (α : ℂ) * (Complex.I / (γ : ℂ))) /
      ((1 : ℂ) + (α : ℂ) * (Complex.I / (γ : ℂ)))) *
    (((1 : ℂ) - (α : ℂ) * (-Complex.I / (γ : ℂ))) /
      ((1 : ℂ) + (α : ℂ) * (-Complex.I / (γ : ℂ)))) = 1 := by
  have h1 : (1 : ℂ) + (α : ℂ) * (Complex.I / (γ : ℂ)) ≠ 0 := by
    rw [show (Complex.I / (γ : ℂ)) = ((1 / γ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact one_add_mul_I_ne_zero
  have h2 : (1 : ℂ) + (α : ℂ) * (-Complex.I / (γ : ℂ)) ≠ 0 := by
    rw [show (-Complex.I / (γ : ℂ)) = ((-1 / γ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact one_add_mul_I_ne_zero
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  have hmul : ((1 : ℂ) - (α : ℂ) * (Complex.I / (γ : ℂ))) *
      ((1 : ℂ) - (α : ℂ) * (-Complex.I / (γ : ℂ))) =
      ((1 : ℂ) + (α : ℂ) * (Complex.I / (γ : ℂ))) *
      ((1 : ℂ) + (α : ℂ) * (-Complex.I / (γ : ℂ))) := by
    field_simp [hγc]
    calc ((γ : ℂ) - (α : ℂ) * Complex.I) * ((γ : ℂ) - -(↑α * Complex.I))
        = (γ : ℂ) ^ 2 - (α : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = ((γ : ℂ) + (α : ℂ) * Complex.I) * ((γ : ℂ) + -(↑α * Complex.I)) := by ring
  rw [div_mul_div_comm, hmul, div_self (mul_ne_zero h1 h2)]

/-- For every `0 < γ`, `1 / γ ≤ L`, `0 < ε`, and arbitrary `α, θ : ℝ`, there exist maximally
monotone operators `A, B` on the infinite-dimensional Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2` such
that `A` is `L`-Lipschitz and `γ`-inverse Lipschitz (hence `γ`-metrically subregular at every
graph pair) and neither `drsSetOp α θ A B` nor `drsSetOp α θ B A` is `(1 - ε)`-Lipschitz. -/
theorem exists_l2_impossibility_witness {γ L α θ ε : ℝ} (hγ : 0 < γ) (hL : 1 / γ ≤ L)
    (hε : 0 < ε) :
    ∃ A B : lp (fun _ : ℕ ↦ ℝ) 2 → Set (lp (fun _ : ℕ ↦ ℝ) 2),
      A ∈ onSpace (lp (fun _ : ℕ ↦ ℝ) 2)
        (monotoneClass.{0} ∩ lipschitzClass.{0} L ∩ classInv (lipschitzClass.{0} γ)) ∧
      B ∈ onSpace (lp (fun _ : ℕ ↦ ℝ) 2) monotoneClass.{0} ∧
      IsMaximalMonotone A ∧ IsMaximalMonotone B ∧
      (∀ x₀ y₀, y₀ ∈ A x₀ → IsMetricallySubregularAt γ A x₀ y₀) ∧
      ¬ IsSetLipschitz (1 - ε) (drsSetOp α θ A B) ∧
      ¬ IsSetLipschitz (1 - ε) (drsSetOp α θ B A) := by
  let zA : ℂ := Complex.I / (γ : ℂ)
  let zB : ℂ := -Complex.I / (γ : ℂ)
  let A : lp (fun _ : ℕ ↦ ℝ) 2 → Set (lp (fun _ : ℕ ↦ ℝ) 2) := ofFun (l2BlockOp zA zA)
  let B : lp (fun _ : ℕ ↦ ℝ) 2 → Set (lp (fun _ : ℕ ↦ ℝ) 2) := ofFun (l2BlockOp zB zB)
  have hL_pos : 0 ≤ L := (by positivity : (0 : ℝ) ≤ 1 / γ).trans hL
  have hnA : ‖zA‖ = 1 / γ := by
    dsimp [zA]; rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hγ.le]
  have hA_max : IsMaximalMonotone A := isMaximalMonotone_l2BlockOp (by simp [zA]) (by simp [zA])
  have hB_max : IsMaximalMonotone B := isMaximalMonotone_l2BlockOp (by simp [zB]) (by simp [zB])
  have hA_lip : IsSetLipschitz L A := isSetLipschitz_l2BlockOp hL_pos (hnA ▸ hL) (hnA ▸ hL)
  have hA_inv : A ∈ onSpace (lp (fun _ : ℕ ↦ ℝ) 2) (classInv (lipschitzClass.{0} γ)) :=
    mem_classInv_lipschitz_l2BlockOp hγ (le_of_eq hnA.symm) (le_of_eq hnA.symm)
  have h1A : (1 : ℂ) + (α : ℂ) * zA ≠ 0 := by
    dsimp [zA]; rw [show Complex.I / (γ : ℂ) = ((1 / γ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact one_add_mul_I_ne_zero
  have h1B : (1 : ℂ) + (α : ℂ) * zB ≠ 0 := by
    dsimp [zB]; rw [show -Complex.I / (γ : ℂ) = ((-1 / γ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact one_add_mul_I_ne_zero
  have hAB : drsSetOp α θ A B = ofFun id := by
    dsimp [A, B]; rw [drsSetOp_l2BlockOp h1A h1A h1B h1B]
    dsimp [zA, zB]
    rw [drs_imag_witness_mul_eq hγ.ne', mul_one, show (1 - (θ : ℂ)) + (θ : ℂ) = 1 by ring,
      l2BlockOp_one_one]
  have hBA : drsSetOp α θ B A = ofFun id := by
    dsimp [A, B]; rw [drsSetOp_l2BlockOp h1B h1B h1A h1A]
    dsimp [zA, zB]
    rw [mul_comm (((1 : ℂ) - (α : ℂ) * (-Complex.I / (γ : ℂ))) /
        ((1 : ℂ) + (α : ℂ) * (-Complex.I / (γ : ℂ)))),
      drs_imag_witness_mul_eq hγ.ne', mul_one,
      show (1 - (θ : ℂ)) + (θ : ℂ) = 1 by ring, l2BlockOp_one_one]
  have hnot_id : ¬ IsSetLipschitz (1 - ε)
      (ofFun (id : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2)) := by
    intro h
    let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    have he0_norm : ‖e0‖ = 1 := by
      dsimp [e0]; rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num) 0 (1 : ℝ),
        norm_one]
    have h1 := h (mem_ofFun_iff.mpr rfl) (mem_ofFun_iff.mpr rfl) (x := e0) (y := 0)
    simp only [id_eq, sub_zero, he0_norm, mul_one] at h1
    linarith
  refine ⟨A, B, ⟨⟨hA_max.isSetMonotone, hA_lip⟩, hA_inv⟩, hB_max.isSetMonotone,
    hA_max, hB_max, fun x₀ y₀ hy₀ ↦
      isMetricallySubregularAt_of_mem_classInv_lipschitzClass hγ hA_inv hy₀, ?_, ?_⟩
  · rw [hAB]; exact hnot_id
  · rw [hBA]; exact hnot_id

/-- For every `0 < γ`, `0 < L < 1 / γ`, `0 < α`, `α ≤ γ`, and `θ ∈ Set.Ioo 0 1`, there exist
maximally monotone operators `A` and `B` on `lp (fun _ : ℕ ↦ ℝ) 2` such that `A` lies in
`onSpace (lp (fun _ : ℕ ↦ ℝ) 2) (monotoneClass ∩ classInv (lipschitzClass γ))`, `B` lies in
`onSpace (lp (fun _ : ℕ ↦ ℝ) 2) (monotoneClass ∩ lipschitzClass L)`, both `drsSetOp α θ A B` and
`drsSetOp α θ B A` are `(drsSubregRate γ L α θ)`-Lipschitz, and for every
`R' < drsSubregRate γ L α θ` neither `drsSetOp α θ A B` nor `drsSetOp α θ B A` is
`R'`-Lipschitz. -/
theorem exists_l2_sharp_contraction_witness {γ L α θ : ℝ} (hγ : 0 < γ) (hL_pos : 0 < L)
    (hα : 0 < α) (hαγ : α ≤ γ) (hL_lt : L < 1 / γ) (hθ : θ ∈ Set.Ioo 0 1) :
    ∃ A B : lp (fun _ : ℕ ↦ ℝ) 2 → Set (lp (fun _ : ℕ ↦ ℝ) 2),
      A ∈ onSpace (lp (fun _ : ℕ ↦ ℝ) 2)
        (monotoneClass.{0} ∩ classInv (lipschitzClass.{0} γ)) ∧
      B ∈ onSpace (lp (fun _ : ℕ ↦ ℝ) 2) (monotoneClass.{0} ∩ lipschitzClass.{0} L) ∧
      IsMaximalMonotone A ∧ IsMaximalMonotone B ∧
      IsSetLipschitz (drsSubregRate γ L α θ) (drsSetOp α θ A B) ∧
      IsSetLipschitz (drsSubregRate γ L α θ) (drsSetOp α θ B A) ∧
      (∀ R' : ℝ, R' < drsSubregRate γ L α θ →
        ¬ IsSetLipschitz R' (drsSetOp α θ A B) ∧
        ¬ IsSetLipschitz R' (drsSetOp α θ B A)) := by
  let zA : ℂ := Complex.I / (γ : ℂ)
  let zB : ℂ := -(((L : ℝ) : ℂ) * Complex.I)
  let A : lp (fun _ : ℕ ↦ ℝ) 2 → Set (lp (fun _ : ℕ ↦ ℝ) 2) := ofFun (l2BlockOp zA zA)
  let B : lp (fun _ : ℕ ↦ ℝ) 2 → Set (lp (fun _ : ℕ ↦ ℝ) 2) := ofFun (l2BlockOp zB zB)
  let uA : ℂ := ((1 : ℂ) - (α : ℂ) * zA) / ((1 : ℂ) + (α : ℂ) * zA)
  let uB : ℂ := ((1 : ℂ) - (α : ℂ) * zB) / ((1 : ℂ) + (α : ℂ) * zB)
  let z : ℂ := (1 - (θ : ℂ)) + (θ : ℂ) * (uA * uB)
  have hnA : ‖zA‖ = 1 / γ := by
    dsimp [zA]; rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hγ.le]
  have hnB : ‖zB‖ = L := by
    dsimp [zB]; rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL_pos.le,
      Complex.norm_I, mul_one]
  have hA_max : IsMaximalMonotone A := isMaximalMonotone_l2BlockOp (by simp [zA]) (by simp [zA])
  have hB_max : IsMaximalMonotone B := isMaximalMonotone_l2BlockOp (by simp [zB]) (by simp [zB])
  have hA_inv : A ∈ onSpace (lp (fun _ : ℕ ↦ ℝ) 2) (classInv (lipschitzClass.{0} γ)) :=
    mem_classInv_lipschitz_l2BlockOp hγ (le_of_eq hnA.symm) (le_of_eq hnA.symm)
  have hB_lip : IsSetLipschitz L B :=
    isSetLipschitz_l2BlockOp hL_pos.le (le_of_eq hnB) (le_of_eq hnB)
  have hA_mem : A ∈ onSpace (lp (fun _ : ℕ ↦ ℝ) 2)
      (monotoneClass.{0} ∩ classInv (lipschitzClass.{0} γ)) := ⟨hA_max.isSetMonotone, hA_inv⟩
  have hB_mem : B ∈ onSpace (lp (fun _ : ℕ ↦ ℝ) 2)
      (monotoneClass.{0} ∩ lipschitzClass.{0} L) := ⟨hB_max.isSetMonotone, hB_lip⟩
  have hAB_mem : drsSetOp α θ A B ∈ onSpace (lp (fun _ : ℕ ↦ ℝ) 2)
      (drsClass α θ (monotoneClass.{0} ∩ classInv (lipschitzClass.{0} γ))
        (monotoneClass.{0} ∩ lipschitzClass.{0} L)) :=
    mem_onSpace_drsClass_iff.mpr ⟨A, hA_mem, B, hB_mem, rfl⟩
  have hBA_mem : drsSetOp α θ B A ∈ onSpace (lp (fun _ : ℕ ↦ ℝ) 2)
      (drsClass α θ (monotoneClass.{0} ∩ lipschitzClass.{0} L)
        (monotoneClass.{0} ∩ classInv (lipschitzClass.{0} γ))) :=
    mem_onSpace_drsClass_iff.mpr ⟨B, hB_mem, A, hA_mem, rfl⟩
  have hAB_lip : IsSetLipschitz (drsSubregRate γ L α θ) (drsSetOp α θ A B) :=
    drs_subreg_contraction_subset_of_le.{0} hγ hL_pos hα hαγ hL_lt hθ hAB_mem
  have hBA_lip : IsSetLipschitz (drsSubregRate γ L α θ) (drsSetOp α θ B A) :=
    drs_subreg_contraction_swapped_subset_of_le.{0} hγ hL_pos hα hαγ hL_lt hθ hBA_mem
  have h1A : (1 : ℂ) + (α : ℂ) * zA ≠ 0 := by
    dsimp [zA]; rw [show Complex.I / (γ : ℂ) = ((1 / γ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact one_add_mul_I_ne_zero
  have h1B : (1 : ℂ) + (α : ℂ) * zB ≠ 0 := by
    dsimp [zB]
    rw [show -(((L : ℝ) : ℂ) * Complex.I) = ((-L : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact one_add_mul_I_ne_zero
  have hAB_eq : drsSetOp α θ A B = ofFun (l2BlockOp z z) := by
    dsimp [A, B, z, uA, uB]; exact drsSetOp_l2BlockOp h1A h1A h1B h1B
  have hBA_eq : drsSetOp α θ B A = ofFun (l2BlockOp z z) := by
    dsimp [A, B]; rw [drsSetOp_l2BlockOp h1B h1B h1A h1A]
    dsimp [z, uA, uB]; rw [mul_comm uB uA]
  have hz_norm : ‖z‖ = drsSubregRate γ L α θ :=
    norm_drs_imag_extremal_eq hγ hL_pos hα hL_lt hθ
  have hnot_lt : ∀ R' : ℝ, R' < drsSubregRate γ L α θ →
      ¬ IsSetLipschitz R' (ofFun (l2BlockOp z z)) := by
    intro R' hR' hlip
    let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    have he0_norm : ‖e0‖ = 1 := by
      dsimp [e0]; rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num) 0 (1 : ℝ),
        norm_one]
    have hz0 : l2BlockOp z z 0 = 0 := by
      have h0 := ((norm_sq_l2BlockOp_bounds z z 0).1 le_rfl).2
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))
    have he0_sq := ((norm_sq_l2BlockOp_bounds z z e0).1 le_rfl).1
    rw [he0_norm, one_pow, mul_one, hz_norm] at he0_sq
    have hlow : drsSubregRate γ L α θ ≤ ‖l2BlockOp z z e0‖ :=
      (sq_le_sq₀ (drsSubregRate_pos_and_lt_one hγ hL_pos hα hL_lt hθ).1.le (norm_nonneg _)).mp
        he0_sq
    have hup := hlip (mem_ofFun_iff.mpr rfl) (mem_ofFun_iff.mpr rfl) (x := e0) (y := 0)
    rw [hz0, sub_zero, sub_zero, he0_norm, mul_one] at hup
    linarith
  refine ⟨A, B, hA_mem, hB_mem, hA_max, hB_max, hAB_lip, hBA_lip, fun R' hR' ↦ ⟨?_, ?_⟩⟩
  · rw [hAB_eq]; exact hnot_lt R' hR'
  · rw [hBA_eq]; exact hnot_lt R' hR'

end Papers.arxiv_1902_09788

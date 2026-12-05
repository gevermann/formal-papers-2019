module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pallavi U. Shikhare, Kishor D. Kucche, J.
   Vanterler da C. Sousa, "Analysis of Volterra Integrodifferential Equations with Nonlocal and
   Boundary Conditions via Picard Operator", arXiv:1908.08224v1, https://arxiv.org/abs/1908.08224.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_08224.Existence

/-!
# Continuous Dependence on Initial Nonlocal Data and Right-Hand Side (Section 4)

Formalizes Section 4 of Pallavi U. Shikhare, Kishor D. Kucche, and J. Vanterler da C. Sousa,
*Analysis of Volterra Integrodifferential Equations with Nonlocal and Boundary Conditions via
Picard Operator* (`arXiv:1908.08224v1`):

- `vidnbcPerturbationBound` and `vidnbcPaperPerturbationBound`: the corrected stability bound
  using `∑ k, |c k|` and the paper's verbatim bound using `|∑ k, c k|` in Theorem 4.1 (Eq. (4.9)).
- `dist_picardOperator_le_of_perturbation`: operator perturbation estimate (Eqs. (4.5)–(4.8)) in
  the weighted Bielecki `C^1` norm `‖·‖₁`.
- `continuousDependence_vidnbcSolution` and `continuousDependence_vidnbcSolution_of_nonneg`:
  continuous dependence on `(w₀, F, G)` (`Theorem 4.1`, Eq. (4.9)), stated for any fixed point
  `vStar` of the perturbed integral operator without assuming that the perturbed operator is a
  contraction.
- `continuousDependence_initial_data`, `continuousDependence_rhs`, and
  `uniqueness_from_perturbation_bound`: special cases `(ii)–(iv)` of `Remark 4.2`.
- `counterexample_data_dependence_mixed_sign`: explicit mixed-sign linear counterexample showing
  that the unguarded mixed-sign factor `|∑ k, c k|` in `(H2)` and Eq. (4.9) can be violated
  when coefficients take mixed signs.

## Source correspondence

- `main.tex` (`arXiv:1908.08224v1`):
  - Section 4, perturbed VIDNBC (4.1)–(4.3) and integral equation (4.4) (`main.tex:348-365`).
  - Section 4, Theorem 4.1 and Eq. (4.9) (`main.tex:366-449`): `vidnbcPerturbationBound`,
    `dist_picardOperator_le_of_perturbation`, `continuousDependence_vidnbcSolution`,
    `continuousDependence_vidnbcSolution_of_nonneg`.
  - Section 4, Remark 4.2 (`main.tex:450-457`): `continuousDependence_initial_data`,
    `continuousDependence_rhs`, `uniqueness_from_perturbation_bound`.

## Formalization Notes

- In Theorem 4.1 (`main.tex:385`, `417`, and Eq. (4.9)), bounding the nonlocal perturbation term
  requires `∑_{k=1}^p |c_k|` rather than `|∑_{k=1}^p c_k|` when the coefficients `c_k` have mixed
  signs. See `counterexample_data_dependence_mixed_sign` and `README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_1908_08224

open Filter MeasureTheory Set Topology
open scoped BigOperators NNReal

public section

/-! ### Perturbation Bounds and Operator Estimate (Theorem 4.1, Eq. (4.9)) -/

/-- Corrected continuous-dependence bound from `Theorem 4.1` (Eq. (4.9), `main.tex:385, 445`),
replacing `|∑ k, c k|` with `∑ k, |c k|` so the triangle inequality holds for arbitrary-sign
nonlocal weights `c k`. -/
noncomputable def vidnbcPerturbationBound (T β w₀ wTil₀ L_μ q : ℝ) {p : ℕ} (c : Fin p → ℝ) : ℝ :=
  (|1 / (1 + ∑ k : Fin p, c k)| * |w₀ - wTil₀| +
      (β * L_μ / (β - 1)) * (1 + (1 + (∑ k : Fin p, |c k|) / |1 + ∑ k : Fin p, c k|) * T)) /
    (1 - q)

/-- The paper's verbatim continuous-dependence bound from `Theorem 4.1` (Eq. (4.9),
`main.tex:385, 445`), which uses `|(∑ k, c k) / (1 + ∑ k, c k)|`. -/
noncomputable def vidnbcPaperPerturbationBound (T β w₀ wTil₀ L_μ q : ℝ) {p : ℕ}
    (c : Fin p → ℝ) : ℝ :=
  (|1 / (1 + ∑ k : Fin p, c k)| * |w₀ - wTil₀| +
      (β * L_μ / (β - 1)) * (1 + (1 + |(∑ k : Fin p, c k) / (1 + ∑ k : Fin p, c k)|) * T)) /
    (1 - q)

/-- When all nonlocal coefficients satisfy `0 ≤ c k`, the repaired bound `vidnbcPerturbationBound`
coincides identically with the paper's verbatim bound `vidnbcPaperPerturbationBound`. -/
theorem vidnbcPerturbationBound_eq_paper_of_nonneg (T β w₀ wTil₀ L_μ q : ℝ) {p : ℕ}
    {c : Fin p → ℝ} (hc_nonneg : ∀ k : Fin p, 0 ≤ c k) :
    vidnbcPerturbationBound T β w₀ wTil₀ L_μ q c =
      vidnbcPaperPerturbationBound T β w₀ wTil₀ L_μ q c := by
  have hsum_nonneg : 0 ≤ ∑ k : Fin p, c k := Finset.sum_nonneg fun k _ ↦ hc_nonneg k
  have habs_eq : ∑ k : Fin p, |c k| = ∑ k : Fin p, c k :=
    Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (hc_nonneg k)
  simp only [vidnbcPerturbationBound, vidnbcPaperPerturbationBound, habs_eq, abs_div,
    abs_of_nonneg hsum_nonneg]

/-- **Operator perturbation bound** (Eqs. (4.5)–(4.8), `main.tex:415-441`): if `F` and `FTil`
satisfy `(H3)'` with continuous bound `μ(t) ≥ 0` on `[0, T]` and `L_μ = ∫_0^T μ(s) ds`, then for
every `u ∈ BieleckiC1 T γ`, the Picard operators `𝒫` and `𝒮` satisfy the uniform weighted `C^1`
bound in `Theorem 4.1`. -/
theorem dist_picardOperator_le_of_perturbation {T : ℝ} (hT : 0 < T) {β : ℝ} (hβ : 1 < β)
    (w₀ wTil₀ : ℝ) {p : ℕ} {tNode c : Fin p → ℝ} (htNode : ∀ k : Fin p, tNode k ∈ Icc (0 : ℝ) T)
    (hc : 1 + ∑ k : Fin p, c k ≠ 0) {F G FTil GTil : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ F x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ univ))
    (hG : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ G x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ Icc 0 T ×ˢ univ))
    (hFTil : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ FTil x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ univ))
    (hGTil : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ GTil x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ Icc 0 T ×ˢ univ))
    {μ : ℝ → ℝ} (hμ_cont : ContinuousOn μ (Icc 0 T))
    (hμ_nonneg : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ μ t)
    (hH3 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y z zTil : ℝ, |F t x y z - FTil t x y zTil| ≤ μ t)
    {γ : ℝ} (hγ : 0 < γ) (u : BieleckiC1 T γ) :
    dist (picardOperator hT β w₀ tNode c hF hG γ u)
        (picardOperator hT β wTil₀ tNode c hFTil hGTil γ u) ≤
      |1 / (1 + ∑ k : Fin p, c k)| * |w₀ - wTil₀| +
        (β * (∫ s in (0 : ℝ)..T, μ s) / (β - 1)) *
          (1 + (1 + (∑ k : Fin p, |c k|) / |1 + ∑ k : Fin p, c k|) * T) := by
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  let L_μ : ℝ := ∫ s in (0 : ℝ)..T, μ s
  have hμ_int : IntervalIntegrable μ volume 0 T :=
    (uIcc_of_le hT.le ▸ hμ_cont).intervalIntegrable
  have hLμ_nonneg : 0 ≤ L_μ :=
    intervalIntegral.integral_nonneg hT.le hμ_nonneg
  let w : ℝ → ℝ := u.toFun hT.le
  let Φ : ℝ → ℝ := vidnbcRHS F G T w
  let ΦTil : ℝ → ℝ := vidnbcRHS FTil GTil T w
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) :=
    continuousOn_vidnbcRHS hT hF hG (u.contDiff_toFun hT.le).contDiffOn
  have hΦTil_cont : ContinuousOn ΦTil (Icc 0 T) :=
    continuousOn_vidnbcRHS hT hFTil hGTil (u.contDiff_toFun hT.le).contDiffOn
  have hΦ_diff : ∀ s ∈ Icc (0 : ℝ) T, |Φ s - ΦTil s| ≤ μ s := fun s hs ↦
    hH3 s hs (w s) (vidnbcFirstDeriv T w s) _ _
  have hint_bound : ∀ {a : ℝ} (ha0 : 0 ≤ a) (haT : a ≤ T),
      |∫ s in (0 : ℝ)..a, (Φ s - ΦTil s)| ≤ L_μ := by
    intro a ha0 haT
    have hsub_int : IntervalIntegrable (fun s ↦ Φ s - ΦTil s) volume 0 a :=
      ((hΦ_cont.sub hΦTil_cont).mono
        (uIcc_of_le ha0 ▸ fun s hs ↦ ⟨hs.1, hs.2.trans haT⟩)).intervalIntegrable
    have hμ_a : IntervalIntegrable μ volume 0 a :=
      (hμ_cont.mono (uIcc_of_le ha0 ▸ fun s hs ↦ ⟨hs.1, hs.2.trans haT⟩)).intervalIntegrable
    calc
      |∫ s in (0 : ℝ)..a, (Φ s - ΦTil s)|
          ≤ ∫ s in (0 : ℝ)..a, μ s := by
            rw [← Real.norm_eq_abs]
            refine intervalIntegral.norm_integral_le_of_norm_le ha0 ?_ hμ_a
            refine Filter.Eventually.of_forall fun s hs ↦ ?_
            rw [Real.norm_eq_abs]
            exact hΦ_diff s ⟨hs.1.le, hs.2.trans haT⟩
      _ ≤ ∫ s in (0 : ℝ)..T, μ s :=
            intervalIntegral.integral_mono_interval le_rfl ha0 haT
              (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
                hμ_nonneg s ⟨hs.1.le, hs.2⟩) hμ_int
  have hker_bound : ∀ {a : ℝ} (ha0 : 0 ≤ a) (haT : a ≤ T),
      |∫ s in (0 : ℝ)..a, (a - s) * (Φ s - ΦTil s)| ≤ T * L_μ := by
    intro a ha0 haT
    have hμ_a : IntervalIntegrable (fun s ↦ T * μ s) volume 0 a :=
      ((hμ_cont.const_mul T).mono
        (uIcc_of_le ha0 ▸ fun s hs ↦ ⟨hs.1, hs.2.trans haT⟩)).intervalIntegrable
    calc
      |∫ s in (0 : ℝ)..a, (a - s) * (Φ s - ΦTil s)|
          ≤ ∫ s in (0 : ℝ)..a, T * μ s := by
            rw [← Real.norm_eq_abs]
            refine intervalIntegral.norm_integral_le_of_norm_le ha0 ?_ hμ_a
            refine Filter.Eventually.of_forall fun s hs ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
            exact mul_le_mul (by linarith [hs.1]) (hΦ_diff s ⟨hs.1.le, hs.2.trans haT⟩)
              (abs_nonneg _) hT.le
      _ = T * ∫ s in (0 : ℝ)..a, μ s := intervalIntegral.integral_const_mul T μ
      _ ≤ T * L_μ :=
            mul_le_mul_of_nonneg_left
              (intervalIntegral.integral_mono_interval le_rfl ha0 haT
                (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
                  hμ_nonneg s ⟨hs.1.le, hs.2⟩) hμ_int) hT.le
  let I1 : ℝ → ℝ := fun a ↦
    a / (β - 1) * (∫ s in (0 : ℝ)..T, Φ s) + ∫ s in (0 : ℝ)..a, (a - s) * Φ s
  let I2 : ℝ → ℝ := fun a ↦
    a / (β - 1) * (∫ s in (0 : ℝ)..T, ΦTil s) + ∫ s in (0 : ℝ)..a, (a - s) * ΦTil s
  have hbranch : ∀ {a : ℝ} (ha0 : 0 ≤ a) (haT : a ≤ T),
      |I1 a - I2 a| ≤ β * T * L_μ / (β - 1) := by
    intro a ha0 haT
    dsimp only [I1, I2]
    have hΦT : IntervalIntegrable Φ volume 0 T :=
      (uIcc_of_le hT.le ▸ hΦ_cont).intervalIntegrable
    have hΦTilT : IntervalIntegrable ΦTil volume 0 T :=
      (uIcc_of_le hT.le ▸ hΦTil_cont).intervalIntegrable
    have hker1 : IntervalIntegrable (fun s ↦ (a - s) * Φ s) volume 0 a :=
      ((continuous_const.sub continuous_id).continuousOn.mul
        (hΦ_cont.mono (uIcc_of_le ha0 ▸ fun s hs ↦ ⟨hs.1, hs.2.trans haT⟩))).intervalIntegrable
    have hker2 : IntervalIntegrable (fun s ↦ (a - s) * ΦTil s) volume 0 a :=
      ((continuous_const.sub continuous_id).continuousOn.mul
        (hΦTil_cont.mono (uIcc_of_le ha0 ▸ fun s hs ↦ ⟨hs.1, hs.2.trans haT⟩))).intervalIntegrable
    have hrew : a / (β - 1) * (∫ s in (0 : ℝ)..T, Φ s) + (∫ s in (0 : ℝ)..a, (a - s) * Φ s) -
        (a / (β - 1) * (∫ s in (0 : ℝ)..T, ΦTil s) + (∫ s in (0 : ℝ)..a, (a - s) * ΦTil s)) =
        a / (β - 1) * (∫ s in (0 : ℝ)..T, (Φ s - ΦTil s)) +
          ∫ s in (0 : ℝ)..a, (a - s) * (Φ s - ΦTil s) := by
      have hsub_fn : (fun s ↦ (a - s) * Φ s - (a - s) * ΦTil s) =
          (fun s ↦ (a - s) * (Φ s - ΦTil s)) := by ext s; ring
      rw [← hsub_fn, intervalIntegral.integral_sub hΦT hΦTilT,
        intervalIntegral.integral_sub hker1 hker2]
      ring
    rw [hrew]
    have h1 : |a / (β - 1) * (∫ s in (0 : ℝ)..T, (Φ s - ΦTil s))| ≤
        T / (β - 1) * L_μ := by
      rw [abs_mul, abs_of_nonneg (div_nonneg ha0 hβ1.le)]
      exact mul_le_mul (div_le_div_of_nonneg_right haT hβ1.le)
        (hint_bound hT.le le_rfl) (abs_nonneg _) (div_nonneg hT.le hβ1.le)
    calc
      |a / (β - 1) * (∫ s in (0 : ℝ)..T, (Φ s - ΦTil s)) +
          ∫ s in (0 : ℝ)..a, (a - s) * (Φ s - ΦTil s)|
          ≤ |a / (β - 1) * (∫ s in (0 : ℝ)..T, (Φ s - ΦTil s))| +
              |∫ s in (0 : ℝ)..a, (a - s) * (Φ s - ΦTil s)| := abs_add_le _ _
      _ ≤ T / (β - 1) * L_μ + T * L_μ := add_le_add h1 (hker_bound ha0 haT)
      _ = β * T * L_μ / (β - 1) := by field_simp; ring
  rw [dist_eq_norm]
  have hrhs_nonneg : 0 ≤ |1 / (1 + ∑ k : Fin p, c k)| * |w₀ - wTil₀| +
      (β * L_μ / (β - 1)) * (1 + (1 + (∑ k : Fin p, |c k|) / |1 + ∑ k : Fin p, c k|) * T) := by
    have h1 : 0 ≤ |1 / (1 + ∑ k : Fin p, c k)| * |w₀ - wTil₀| := by positivity
    have h2 : 0 ≤ β * L_μ / (β - 1) := by positivity
    have h3 : 0 ≤ 1 + (1 + (∑ k : Fin p, |c k|) / |1 + ∑ k : Fin p, c k|) * T := by
      have : 0 ≤ (∑ k : Fin p, |c k|) / |1 + ∑ k : Fin p, c k| :=
        div_nonneg (Finset.sum_nonneg fun k _ ↦ abs_nonneg _) (abs_nonneg _)
      nlinarith
    exact add_nonneg h1 (mul_nonneg h2 h3)
  refine BieleckiC1.norm_le_of_forall hrhs_nonneg _ fun t ↦ ?_
  have hval_diff : |(picardOperator hT β w₀ tNode c hF hG γ u).val t -
      (picardOperator hT β wTil₀ tNode c hFTil hGTil γ u).val t| ≤
      |1 / (1 + ∑ k : Fin p, c k)| * |w₀ - wTil₀| +
        (β * L_μ / (β - 1)) * (1 + (∑ k : Fin p, |c k|) / |1 + ∑ k : Fin p, c k|) * T := by
    rw [picardOperator_val_eq_vidnbcIntegralOp, picardOperator_val_eq_vidnbcIntegralOp,
      vidnbcIntegralOp_apply, vidnbcIntegralOp_apply]
    have hsum_I1 : (∑ k : Fin p, c k *
        (tNode k / (β - 1) * (∫ s in (0 : ℝ)..T, vidnbcRHS F G T (u.toFun hT.le) s) +
          ∫ s in (0 : ℝ)..tNode k, (tNode k - s) * vidnbcRHS F G T (u.toFun hT.le) s)) =
        ∑ k : Fin p, c k * I1 (tNode k) := rfl
    have hsum_I2 : (∑ k : Fin p, c k *
        (tNode k / (β - 1) * (∫ s in (0 : ℝ)..T, vidnbcRHS FTil GTil T (u.toFun hT.le) s) +
          ∫ s in (0 : ℝ)..tNode k, (tNode k - s) * vidnbcRHS FTil GTil T (u.toFun hT.le) s)) =
        ∑ k : Fin p, c k * I2 (tNode k) := rfl
    rw [hsum_I1, hsum_I2]
    have hnonloc_diff : |(w₀ - ∑ k : Fin p, c k * I1 (tNode k)) / (1 + ∑ k : Fin p, c k) -
        (wTil₀ - ∑ k : Fin p, c k * I2 (tNode k)) / (1 + ∑ k : Fin p, c k)| ≤
        |1 / (1 + ∑ k : Fin p, c k)| * |w₀ - wTil₀| +
          ((∑ k : Fin p, |c k|) / |1 + ∑ k : Fin p, c k|) * (β * T * L_μ / (β - 1)) := by
      have hnum : (w₀ - ∑ k : Fin p, c k * I1 (tNode k)) / (1 + ∑ k : Fin p, c k) -
          (wTil₀ - ∑ k : Fin p, c k * I2 (tNode k)) / (1 + ∑ k : Fin p, c k) =
          (1 / (1 + ∑ k : Fin p, c k)) * (w₀ - wTil₀) -
            (∑ k : Fin p, c k * (I1 (tNode k) - I2 (tNode k))) / (1 + ∑ k : Fin p, c k) := by
        have hsum_sub : (∑ k : Fin p, c k * I1 (tNode k)) - (∑ k : Fin p, c k * I2 (tNode k)) =
            ∑ k : Fin p, c k * (I1 (tNode k) - I2 (tNode k)) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [← sub_div, one_div_mul_eq_div, ← sub_div]
        congr 1
        linarith
      rw [hnum]
      calc
        |(1 / (1 + ∑ k : Fin p, c k)) * (w₀ - wTil₀) -
            (∑ k : Fin p, c k * (I1 (tNode k) - I2 (tNode k))) / (1 + ∑ k : Fin p, c k)|
            ≤ |(1 / (1 + ∑ k : Fin p, c k)) * (w₀ - wTil₀)| +
                |(∑ k : Fin p, c k * (I1 (tNode k) - I2 (tNode k))) / (1 + ∑ k : Fin p, c k)| :=
              abs_sub _ _
        _ = |1 / (1 + ∑ k : Fin p, c k)| * |w₀ - wTil₀| +
              |∑ k : Fin p, c k * (I1 (tNode k) - I2 (tNode k))| / |1 + ∑ k : Fin p, c k| := by
              rw [abs_mul]
              congr 1
              exact abs_div _ _
        _ ≤ |1 / (1 + ∑ k : Fin p, c k)| * |w₀ - wTil₀| +
              ((∑ k : Fin p, |c k|) * (β * T * L_μ / (β - 1))) / |1 + ∑ k : Fin p, c k| := by
              refine add_le_add_right (div_le_div_of_nonneg_right ?_
                (abs_nonneg (1 + ∑ k : Fin p, c k))) _
              calc
                |∑ k : Fin p, c k * (I1 (tNode k) - I2 (tNode k))|
                    ≤ ∑ k : Fin p, |c k| * |I1 (tNode k) - I2 (tNode k)| := by
                      simpa [abs_mul] using
                        Finset.abs_sum_le_sum_abs
                          (fun k : Fin p ↦ c k * (I1 (tNode k) - I2 (tNode k))) Finset.univ
                _ ≤ ∑ k : Fin p, |c k| * (β * T * L_μ / (β - 1)) :=
                      Finset.sum_le_sum fun k _ ↦
                        mul_le_mul_of_nonneg_left (hbranch (htNode k).1 (htNode k).2)
                          (abs_nonneg _)
                _ = (∑ k : Fin p, |c k|) * (β * T * L_μ / (β - 1)) := by
                      rw [← Finset.sum_mul]
        _ = |1 / (1 + ∑ k : Fin p, c k)| * |w₀ - wTil₀| +
              ((∑ k : Fin p, |c k|) / |1 + ∑ k : Fin p, c k|) * (β * T * L_μ / (β - 1)) := by
              rw [div_mul_eq_mul_div]
    have ht_diff := hbranch t.2.1 t.2.2
    have hsplit : ((w₀ - ∑ k : Fin p, c k * I1 (tNode k)) / (1 + ∑ k : Fin p, c k) +
          t.1 / (β - 1) * (∫ s in (0 : ℝ)..T, Φ s) + ∫ s in (0 : ℝ)..t.1, (t.1 - s) * Φ s) -
        ((wTil₀ - ∑ k : Fin p, c k * I2 (tNode k)) / (1 + ∑ k : Fin p, c k) +
          t.1 / (β - 1) * (∫ s in (0 : ℝ)..T, ΦTil s) +
          ∫ s in (0 : ℝ)..t.1, (t.1 - s) * ΦTil s) =
        ((w₀ - ∑ k : Fin p, c k * I1 (tNode k)) / (1 + ∑ k : Fin p, c k) -
          (wTil₀ - ∑ k : Fin p, c k * I2 (tNode k)) / (1 + ∑ k : Fin p, c k)) +
        (I1 t.1 - I2 t.1) := by
      dsimp only [I1, I2]
      ring
    change |((w₀ - ∑ k : Fin p, c k * I1 (tNode k)) / (1 + ∑ k : Fin p, c k) +
          t.1 / (β - 1) * (∫ s in (0 : ℝ)..T, Φ s) + ∫ s in (0 : ℝ)..t.1, (t.1 - s) * Φ s) -
        ((wTil₀ - ∑ k : Fin p, c k * I2 (tNode k)) / (1 + ∑ k : Fin p, c k) +
          t.1 / (β - 1) * (∫ s in (0 : ℝ)..T, ΦTil s) +
          ∫ s in (0 : ℝ)..t.1, (t.1 - s) * ΦTil s)| ≤ _
    rw [hsplit]
    calc
      |((w₀ - ∑ k : Fin p, c k * I1 (tNode k)) / (1 + ∑ k : Fin p, c k) -
          (wTil₀ - ∑ k : Fin p, c k * I2 (tNode k)) / (1 + ∑ k : Fin p, c k)) +
        (I1 t.1 - I2 t.1)|
          ≤ |(w₀ - ∑ k : Fin p, c k * I1 (tNode k)) / (1 + ∑ k : Fin p, c k) -
              (wTil₀ - ∑ k : Fin p, c k * I2 (tNode k)) / (1 + ∑ k : Fin p, c k)| +
            |I1 t.1 - I2 t.1| := abs_add_le _ _
      _ ≤ (|1 / (1 + ∑ k : Fin p, c k)| * |w₀ - wTil₀| +
            ((∑ k : Fin p, |c k|) / |1 + ∑ k : Fin p, c k|) * (β * T * L_μ / (β - 1))) +
            β * T * L_μ / (β - 1) := add_le_add hnonloc_diff ht_diff
      _ = |1 / (1 + ∑ k : Fin p, c k)| * |w₀ - wTil₀| +
            (β * L_μ / (β - 1)) * (1 + (∑ k : Fin p, |c k|) / |1 + ∑ k : Fin p, c k|) * T := by
            ring
  have hderiv_diff : |(picardOperator hT β w₀ tNode c hF hG γ u).derivVal t -
      (picardOperator hT β wTil₀ tNode c hFTil hGTil γ u).derivVal t| ≤
      β * L_μ / (β - 1) := by
    rw [picardOperator_derivVal_eq, picardOperator_derivVal_eq]
    have hΦT : IntervalIntegrable Φ volume 0 T :=
      (uIcc_of_le hT.le ▸ hΦ_cont).intervalIntegrable
    have hΦTilT : IntervalIntegrable ΦTil volume 0 T :=
      (uIcc_of_le hT.le ▸ hΦTil_cont).intervalIntegrable
    have hΦt : IntervalIntegrable Φ volume 0 t.1 :=
      (hΦ_cont.mono (uIcc_of_le t.2.1 ▸ fun s hs ↦ ⟨hs.1, hs.2.trans t.2.2⟩)).intervalIntegrable
    have hΦTilt : IntervalIntegrable ΦTil volume 0 t.1 :=
      (hΦTil_cont.mono (uIcc_of_le t.2.1 ▸ fun s hs ↦ ⟨hs.1, hs.2.trans t.2.2⟩)).intervalIntegrable
    have hrew : (1 / (β - 1) * ∫ s in (0 : ℝ)..T, Φ s) + (∫ s in (0 : ℝ)..t.1, Φ s) -
        ((1 / (β - 1) * ∫ s in (0 : ℝ)..T, ΦTil s) + (∫ s in (0 : ℝ)..t.1, ΦTil s)) =
        1 / (β - 1) * (∫ s in (0 : ℝ)..T, (Φ s - ΦTil s)) +
          ∫ s in (0 : ℝ)..t.1, (Φ s - ΦTil s) := by
      rw [intervalIntegral.integral_sub hΦT hΦTilT, intervalIntegral.integral_sub hΦt hΦTilt]
      ring
    change |(1 / (β - 1) * ∫ s in (0 : ℝ)..T, Φ s) + (∫ s in (0 : ℝ)..t.1, Φ s) -
        ((1 / (β - 1) * ∫ s in (0 : ℝ)..T, ΦTil s) + (∫ s in (0 : ℝ)..t.1, ΦTil s))| ≤ _
    rw [hrew]
    have h1 : |1 / (β - 1) * (∫ s in (0 : ℝ)..T, (Φ s - ΦTil s))| ≤ 1 / (β - 1) * L_μ := by
      rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr hβ1.le)]
      exact mul_le_mul_of_nonneg_left (hint_bound hT.le le_rfl) (one_div_nonneg.mpr hβ1.le)
    calc
      |1 / (β - 1) * (∫ s in (0 : ℝ)..T, (Φ s - ΦTil s)) +
          ∫ s in (0 : ℝ)..t.1, (Φ s - ΦTil s)|
          ≤ |1 / (β - 1) * (∫ s in (0 : ℝ)..T, (Φ s - ΦTil s))| +
              |∫ s in (0 : ℝ)..t.1, (Φ s - ΦTil s)| := abs_add_le _ _
      _ ≤ 1 / (β - 1) * L_μ + L_μ := add_le_add h1 (hint_bound t.2.1 t.2.2)
      _ = β * L_μ / (β - 1) := by field_simp; ring
  have hexp_ge : 1 ≤ Real.exp (γ * t.1) := Real.one_le_exp (mul_nonneg hγ.le t.2.1)
  have hsum_bound : |(picardOperator hT β w₀ tNode c hF hG γ u).val t -
      (picardOperator hT β wTil₀ tNode c hFTil hGTil γ u).val t| +
      |(picardOperator hT β w₀ tNode c hF hG γ u).derivVal t -
        (picardOperator hT β wTil₀ tNode c hFTil hGTil γ u).derivVal t| ≤
      (|1 / (1 + ∑ k : Fin p, c k)| * |w₀ - wTil₀| +
        (β * L_μ / (β - 1)) * (1 + (1 + (∑ k : Fin p, |c k|) / |1 + ∑ k : Fin p, c k|) * T)) *
        Real.exp (γ * t.1) := by
    calc
      |(picardOperator hT β w₀ tNode c hF hG γ u).val t -
          (picardOperator hT β wTil₀ tNode c hFTil hGTil γ u).val t| +
        |(picardOperator hT β w₀ tNode c hF hG γ u).derivVal t -
          (picardOperator hT β wTil₀ tNode c hFTil hGTil γ u).derivVal t|
          ≤ (|1 / (1 + ∑ k : Fin p, c k)| * |w₀ - wTil₀| +
              (β * L_μ / (β - 1)) * (1 + (∑ k : Fin p, |c k|) / |1 + ∑ k : Fin p, c k|) * T) +
              β * L_μ / (β - 1) := add_le_add hval_diff hderiv_diff
      _ = |1 / (1 + ∑ k : Fin p, c k)| * |w₀ - wTil₀| +
            (β * L_μ / (β - 1)) *
              (1 + (1 + (∑ k : Fin p, |c k|) / |1 + ∑ k : Fin p, c k|) * T) := by
            ring
      _ ≤ (|1 / (1 + ∑ k : Fin p, c k)| * |w₀ - wTil₀| +
            (β * L_μ / (β - 1)) *
              (1 + (1 + (∑ k : Fin p, |c k|) / |1 + ∑ k : Fin p, c k|) * T)) *
            Real.exp (γ * t.1) :=
            le_mul_of_one_le_right hrhs_nonneg hexp_ge
  exact (div_le_iff₀ (Real.exp_pos _)).mpr hsum_bound

/-- **Continuous dependence on data** (`Theorem 4.1`, Eq. (4.9), `main.tex:366-449`):
under `(H1)'` and `(H3)'`, if `uStar : BieleckiC1 T γ` is the unique fixed point of the
unperturbed Picard operator `𝒫` and `vStar : BieleckiC1 T γ` is any fixed point of the perturbed
operator `𝒮` (Eq. (4.4)), then `dist uStar vStar` is bounded by
`vidnbcPerturbationBound T β w₀ wTil₀ (∫ s in 0..T, μ s) q c`. Neither Lipschitzness nor
contractivity of `𝒮` is required once `vStar` is given. -/
theorem continuousDependence_vidnbcSolution {T : ℝ} (hT : 0 < T) {β : ℝ} (hβ : 1 < β)
    (w₀ wTil₀ : ℝ) {p : ℕ} {tNode c : Fin p → ℝ} (htNode : ∀ k : Fin p, tNode k ∈ Icc (0 : ℝ) T)
    (hc : 1 + ∑ k : Fin p, c k ≠ 0) {F G FTil GTil : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ F x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ univ))
    (hG : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ G x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ Icc 0 T ×ˢ univ))
    (hFTil : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ FTil x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ univ))
    (hGTil : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ GTil x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ Icc 0 T ×ˢ univ))
    {L_F L_G γ : ℝ} (hLF : 0 < L_F) (hLG : 0 < L_G) (hγ : 0 < γ)
    (hLipF : ∀ t ∈ Icc (0 : ℝ) T, ∀ w₁ w₂ w₃ v₁ v₂ v₃ : ℝ,
      |F t w₁ w₂ w₃ - F t v₁ v₂ v₃| ≤ L_F * (|w₁ - v₁| + |w₂ - v₂| + |w₃ - v₃|))
    (hLipG : ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) T, ∀ w₁ w₂ v₁ v₂ : ℝ,
      |G t s w₁ w₂ - G t s v₁ v₂| ≤ L_G * (|w₁ - v₁| + |w₂ - v₂|))
    (hq : vidnbcContractionConst T β L_F L_G γ c < 1)
    {μ : ℝ → ℝ} (hμ_cont : ContinuousOn μ (Icc 0 T))
    (hμ_nonneg : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ μ t)
    (hH3 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y z zTil : ℝ, |F t x y z - FTil t x y zTil| ≤ μ t)
    {vStar : BieleckiC1 T γ}
    (hvStar : picardOperator hT β wTil₀ tNode c hFTil hGTil γ vStar = vStar) :
    let _instCS : CompleteSpace (BieleckiC1 T γ) := completeSpace_bieleckiC1 hγ
    let hP := contractingWith_picardOperator hT hβ w₀ htNode hc hF hG hLF hLG hγ hLipF hLipG hq
    dist (ContractingWith.fixedPoint _ hP) vStar ≤
      vidnbcPerturbationBound T β w₀ wTil₀ (∫ s in (0 : ℝ)..T, μ s)
        (vidnbcContractionConst T β L_F L_G γ c) c := by
  intro _instCS hP
  exact dist_fixedPoint_le_of_contractingWith hP
    (ContractingWith.fixedPoint_isFixedPt hP) hvStar
    (dist_picardOperator_le_of_perturbation hT hβ w₀ wTil₀ htNode hc hF hG hFTil hGTil
      hμ_cont hμ_nonneg hH3 hγ)

/-- When all nonlocal coefficients satisfy `0 ≤ c k`, the paper's verbatim perturbation bound
`vidnbcPaperPerturbationBound` (`Theorem 4.1`, Eq. (4.9)) holds for any fixed point `vStar` of the
perturbed operator `𝒮` without extra contraction assumptions on `𝒮`. -/
theorem continuousDependence_vidnbcSolution_of_nonneg {T : ℝ} (hT : 0 < T) {β : ℝ} (hβ : 1 < β)
    (w₀ wTil₀ : ℝ) {p : ℕ} {tNode c : Fin p → ℝ} (htNode : ∀ k : Fin p, tNode k ∈ Icc (0 : ℝ) T)
    (hc_nonneg : ∀ k : Fin p, 0 ≤ c k) {F G FTil GTil : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ F x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ univ))
    (hG : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ G x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ Icc 0 T ×ˢ univ))
    (hFTil : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ FTil x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ univ))
    (hGTil : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ GTil x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ Icc 0 T ×ˢ univ))
    {L_F L_G γ : ℝ} (hLF : 0 < L_F) (hLG : 0 < L_G) (hγ : 0 < γ)
    (hLipF : ∀ t ∈ Icc (0 : ℝ) T, ∀ w₁ w₂ w₃ v₁ v₂ v₃ : ℝ,
      |F t w₁ w₂ w₃ - F t v₁ v₂ v₃| ≤ L_F * (|w₁ - v₁| + |w₂ - v₂| + |w₃ - v₃|))
    (hLipG : ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) T, ∀ w₁ w₂ v₁ v₂ : ℝ,
      |G t s w₁ w₂ - G t s v₁ v₂| ≤ L_G * (|w₁ - v₁| + |w₂ - v₂|))
    (hq : vidnbcPaperContractionConst T β L_F L_G γ c < 1)
    {μ : ℝ → ℝ} (hμ_cont : ContinuousOn μ (Icc 0 T))
    (hμ_nonneg : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ μ t)
    (hH3 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y z zTil : ℝ, |F t x y z - FTil t x y zTil| ≤ μ t)
    {vStar : BieleckiC1 T γ}
    (hvStar : picardOperator hT β wTil₀ tNode c hFTil hGTil γ vStar = vStar) :
    have hc : 1 + ∑ k : Fin p, c k ≠ 0 := by
      have : 0 ≤ ∑ k : Fin p, c k := Finset.sum_nonneg fun k _ ↦ hc_nonneg k
      linarith
    have hq' : vidnbcContractionConst T β L_F L_G γ c < 1 := by
      rwa [vidnbcContractionConst_eq_paper_of_nonneg T β L_F L_G γ hc_nonneg]
    let _instCS : CompleteSpace (BieleckiC1 T γ) := completeSpace_bieleckiC1 hγ
    let hP := contractingWith_picardOperator hT hβ w₀ htNode hc hF hG hLF hLG hγ hLipF hLipG hq'
    dist (ContractingWith.fixedPoint _ hP) vStar ≤
      vidnbcPaperPerturbationBound T β w₀ wTil₀ (∫ s in (0 : ℝ)..T, μ s)
        (vidnbcPaperContractionConst T β L_F L_G γ c) c := by
  intro hc hq' _instCS hP
  have hmain := continuousDependence_vidnbcSolution hT hβ w₀ wTil₀ htNode hc hF hG hFTil hGTil
    hLF hLG hγ hLipF hLipG hq' hμ_cont hμ_nonneg hH3 hvStar
  exact hmain.trans_eq (by
    rw [vidnbcPerturbationBound_eq_paper_of_nonneg _ _ _ _ _ _ hc_nonneg,
      vidnbcContractionConst_eq_paper_of_nonneg T β L_F L_G γ hc_nonneg])

/-! ### Special Cases of Continuous Dependence (Remark 4.2(ii)–(iv)) -/

/-- **Remark 4.2(ii)** (`main.tex:453`): when `μ = 0` (`L_μ = 0`), Eq. (4.9) reduces to
continuous dependence on the initial nonlocal datum `w₀`. -/
theorem continuousDependence_initial_data (T β w₀ wTil₀ q : ℝ) {p : ℕ} (c : Fin p → ℝ) :
    vidnbcPerturbationBound T β w₀ wTil₀ 0 q c =
      (|1 / (1 + ∑ k : Fin p, c k)| * |w₀ - wTil₀|) / (1 - q) := by
  simp [vidnbcPerturbationBound]

/-- **Remark 4.2(iii)** (`main.tex:454`): when `w₀ = wTil₀`, Eq. (4.9) reduces to continuous
dependence on the right-hand side `F` via `L_μ`. -/
theorem continuousDependence_rhs (T β w₀ L_μ q : ℝ) {p : ℕ} (c : Fin p → ℝ) :
    vidnbcPerturbationBound T β w₀ w₀ L_μ q c =
      ((β * L_μ / (β - 1)) * (1 + (1 + (∑ k : Fin p, |c k|) / |1 + ∑ k : Fin p, c k|) * T)) /
        (1 - q) := by
  simp [vidnbcPerturbationBound]

/-- **Remark 4.2(iv)** (`main.tex:455`): when `μ = 0` (`L_μ = 0`) and `w₀ = wTil₀`, the
perturbation bound vanishes, yielding `uStar = vStar` (uniqueness of solution). -/
theorem uniqueness_from_perturbation_bound {T : ℝ} (hT : 0 < T) {β : ℝ} (hβ : 1 < β)
    (w₀ : ℝ) {p : ℕ} {tNode c : Fin p → ℝ} (htNode : ∀ k : Fin p, tNode k ∈ Icc (0 : ℝ) T)
    (hc : 1 + ∑ k : Fin p, c k ≠ 0) {F G FTil GTil : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ F x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ univ))
    (hG : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ G x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ Icc 0 T ×ˢ univ))
    (hFTil : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ FTil x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ univ))
    (hGTil : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ GTil x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ Icc 0 T ×ˢ univ))
    {L_F L_G γ : ℝ} (hLF : 0 < L_F) (hLG : 0 < L_G) (hγ : 0 < γ)
    (hLipF : ∀ t ∈ Icc (0 : ℝ) T, ∀ w₁ w₂ w₃ v₁ v₂ v₃ : ℝ,
      |F t w₁ w₂ w₃ - F t v₁ v₂ v₃| ≤ L_F * (|w₁ - v₁| + |w₂ - v₂| + |w₃ - v₃|))
    (hLipG : ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) T, ∀ w₁ w₂ v₁ v₂ : ℝ,
      |G t s w₁ w₂ - G t s v₁ v₂| ≤ L_G * (|w₁ - v₁| + |w₂ - v₂|))
    (hq : vidnbcContractionConst T β L_F L_G γ c < 1)
    (hH3 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y z zTil : ℝ, F t x y z = FTil t x y zTil)
    {vStar : BieleckiC1 T γ}
    (hvStar : picardOperator hT β w₀ tNode c hFTil hGTil γ vStar = vStar) :
    let _instCS : CompleteSpace (BieleckiC1 T γ) := completeSpace_bieleckiC1 hγ
    let hP := contractingWith_picardOperator hT hβ w₀ htNode hc hF hG hLF hLG hγ hLipF hLipG hq
    ContractingWith.fixedPoint _ hP = vStar := by
  intro _instCS hP
  have hmain := continuousDependence_vidnbcSolution hT hβ w₀ w₀ htNode hc hF hG hFTil hGTil
    hLF hLG hγ hLipF hLipG hq continuousOn_const
    (fun _ _ ↦ le_rfl) (fun t ht x y z zTil ↦ by simp [hH3 t ht x y z zTil]) hvStar
  simp only [intervalIntegral.integral_zero, continuousDependence_initial_data, sub_self, abs_zero,
    mul_zero, zero_div] at hmain
  exact dist_le_zero.mp hmain

/-! ### Mixed-Sign Counterexample to the Unguarded Bound in Theorem 4.1 -/

/-- **Counterexample to the unguarded mixed-sign bound in Theorem 4.1 (Eq. (4.9))**:
Take `T = 1`, `β = 2`, `p = 2`, `tNode = ![1 / 2, 1]` (satisfying `0 < t₁ < t₂ ≤ T`),
`F(t, u, v, z) = (1/100) u`, `G = 0`, `FTil = F`, `GTil = 0`, `μ = 0`, `w₀ = 1`, `wTil₀ = 2`,
`γ = 1`, and `c = ![C, -C]` with
`C = (2 - Real.cosh ω) / (2 * ((2 - Real.cosh ω) * (Real.cosh ω - Real.cosh (ω / 2)) +`
`Real.sinh ω * (Real.sinh ω - Real.sinh (ω / 2)))) > 0` (`ω = 1 / 10`). Then `∑ k, c k = 0`, so
the paper's `vidnbcPaperContractionConst < 1` holds and both problems admit unique `C^2` solutions
`w(t)` and `v(t)` with `|w(0) - v(0)| = 2`, strictly exceeding the paper's verbatim bound
`vidnbcPaperPerturbationBound = 1 / (1 - q_paper) < 9 / 8`. -/
theorem counterexample_data_dependence_mixed_sign :
    let T : ℝ := 1
    let β : ℝ := 2
    let tNode : Fin 2 → ℝ := ![1 / 2, 1]
    let ω : ℝ := (1 : ℝ) / 10
    let D : ℝ := (2 - Real.cosh ω) * (Real.cosh ω - Real.cosh (ω / 2)) +
      Real.sinh ω * (Real.sinh ω - Real.sinh (ω / 2))
    let C : ℝ := (2 - Real.cosh ω) / (2 * D)
    let c : Fin 2 → ℝ := ![C, -C]
    let F : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ u _ _ ↦ ((1 : ℝ) / 100) * u
    let G : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ _ _ ↦ 0
    let L_F : ℝ := (1 : ℝ) / 100
    let L_G : ℝ := (1 : ℝ) / 1000
    let γ : ℝ := 1
    0 < tNode 0 ∧ tNode 0 < tNode 1 ∧ tNode 1 ≤ T ∧
    (1 + ∑ k : Fin 2, c k ≠ 0) ∧
    vidnbcPaperContractionConst T β L_F L_G γ c < 1 ∧
    ∃ w v : ℝ → ℝ,
      IsVIDNBCSolution T β 1 tNode c F G w ∧
      IsVIDNBCSolution T β 2 tNode c F G v ∧
      vidnbcPaperPerturbationBound T β 1 2 0
        (vidnbcPaperContractionConst T β L_F L_G γ c) c < |w 0 - v 0| := by
  intro T β tNode ω D C c F G L_F L_G γ
  have hω_pos : 0 < ω := by dsimp [ω]; norm_num
  have hcosh_lt_two : Real.cosh ω < 2 := by
    have hexp1 : Real.exp ω ≤ Real.exp 1 := Real.exp_le_exp.mpr (by dsimp [ω]; norm_num)
    have hexp2 : Real.exp (-ω) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    have he := Real.exp_one_lt_three
    rw [Real.cosh_eq, Real.exp_zero] at *
    linarith
  have hsum_c : ∑ k : Fin 2, c k = 0 := by
    simp [Fin.sum_univ_two, c]
  have hq_paper_lt : vidnbcPaperContractionConst T β L_F L_G γ c < (1 : ℝ) / 9 := by
    have he := Real.exp_one_lt_three
    rw [vidnbcPaperContractionConst_def, hsum_c]
    simp only [T, β, L_F, L_G, γ]
    norm_num
    linarith
  refine ⟨by norm_num [tNode], by norm_num [tNode], by norm_num [tNode, T], ?_,
    lt_trans hq_paper_lt (by norm_num), ?_⟩
  · simp [hsum_c]
  · let base : ℝ → ℝ := fun t ↦
      (2 - Real.cosh ω) * Real.cosh (ω * t) + Real.sinh ω * Real.sinh (ω * t)
    have hbase_deriv : ∀ t : ℝ, HasDerivAt base
        (ω * ((2 - Real.cosh ω) * Real.sinh (ω * t) + Real.sinh ω * Real.cosh (ω * t))) t := by
      intro t
      have h1 := ((Real.hasDerivAt_cosh (ω * t)).comp t
        ((hasDerivAt_id t).const_mul ω)).const_mul (2 - Real.cosh ω)
      have h2 := ((Real.hasDerivAt_sinh (ω * t)).comp t
        ((hasDerivAt_id t).const_mul ω)).const_mul (Real.sinh ω)
      have hsum := h1.add h2
      exact hsum.congr_deriv (by ring)
    have hbase_deriv2 : ∀ t : ℝ, HasDerivAt
        (fun s ↦ ω * ((2 - Real.cosh ω) * Real.sinh (ω * s) + Real.sinh ω * Real.cosh (ω * s)))
        (ω ^ 2 * base t) t := by
      intro t
      have h1 := ((Real.hasDerivAt_sinh (ω * t)).comp t
        ((hasDerivAt_id t).const_mul ω)).const_mul (2 - Real.cosh ω)
      have h2 := ((Real.hasDerivAt_cosh (ω * t)).comp t
        ((hasDerivAt_id t).const_mul ω)).const_mul (Real.sinh ω)
      simpa [base, sq, Function.comp_def, mul_add, add_mul, mul_comm, mul_left_comm, mul_assoc]
        using (h1.add h2).const_mul ω
    have hbase_cd2 : ContDiff ℝ 2 base := by
      rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 from rfl,
        contDiff_succ_iff_deriv]
      refine ⟨fun t ↦ (hbase_deriv t).differentiableAt, fun htop ↦ absurd htop (by decide), ?_⟩
      have hd1 : deriv base = fun s ↦
          ω * ((2 - Real.cosh ω) * Real.sinh (ω * s) + Real.sinh ω * Real.cosh (ω * s)) := by
        ext t; exact (hbase_deriv t).deriv
      rw [hd1]
      have hcd1 : ContDiff ℝ (((0 : ℕ∞) : WithTop ℕ∞) + 1)
          (fun s ↦ ω * ((2 - Real.cosh ω) * Real.sinh (ω * s) +
            Real.sinh ω * Real.cosh (ω * s))) := by
        rw [contDiff_succ_iff_deriv]
        refine ⟨fun t ↦ (hbase_deriv2 t).differentiableAt, fun htop ↦ absurd htop (by decide), ?_⟩
        have hd2 : deriv (fun s ↦
            ω * ((2 - Real.cosh ω) * Real.sinh (ω * s) + Real.sinh ω * Real.cosh (ω * s))) =
            fun t ↦ ω ^ 2 * base t := by
          ext t; exact (hbase_deriv2 t).deriv
        rw [hd2]
        exact contDiff_const.mul (contDiff_zero.mpr
          (continuous_iff_continuousAt.mpr fun s ↦ (hbase_deriv s).continuousAt))
      exact hcd1
    have hbase_0 : base 0 = 2 - Real.cosh ω := by
      simp [base]
    have hD_eq : base 1 - base (1 / 2) = D := by
      dsimp [base, D]
      ring_nf
    have hD_pos : 0 < D := by
      rw [← hD_eq]
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope base
        (fun t ↦ ω * ((2 - Real.cosh ω) * Real.sinh (ω * t) + Real.sinh ω * Real.cosh (ω * t)))
        (by norm_num : (1 / 2 : ℝ) < 1)
        (fun t _ ↦ (hbase_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ hbase_deriv t)
      have h2cosh : 0 < 2 - Real.cosh ω := by linarith
      have hsinh_ω : 0 < Real.sinh ω := Real.sinh_pos_iff.mpr hω_pos
      have hsinh_ξ : 0 ≤ Real.sinh (ω * ξ) :=
        Real.sinh_nonneg_iff.mpr (mul_nonneg hω_pos.le (by linarith [hξ.1]))
      have hcosh_ξ : 0 < Real.cosh (ω * ξ) := Real.cosh_pos _
      have hder_pos : 0 < ω * ((2 - Real.cosh ω) * Real.sinh (ω * ξ) +
          Real.sinh ω * Real.cosh (ω * ξ)) := by positivity
      rw [hslope, div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 1 - 1 / 2)] at hder_pos
      exact hder_pos
    have hnonloc_factor : base 0 + C * base (1 / 2) - C * base 1 = (2 - Real.cosh ω) / 2 := by
      have hsub : base 0 + C * base (1 / 2) - C * base 1 =
          base 0 - C * (base 1 - base (1 / 2)) := by ring
      rw [hsub, hbase_0, hD_eq]
      have hne : D ≠ 0 := hD_pos.ne'
      dsimp [C]
      field_simp
      ring
    let κ : ℝ := 2 / (2 - Real.cosh ω)
    have hκ_base0 : κ * base 0 = 2 := by
      have hne : 2 - Real.cosh ω ≠ 0 := by linarith
      rw [hbase_0]
      dsimp [κ]
      field_simp
    have hT_pos : 0 < T := by dsimp [T]; norm_num
    have hbase_sol : ∀ w₀ : ℝ,
        IsVIDNBCSolution T β w₀ tNode c F G (fun t ↦ w₀ * κ * base t) := by
      intro w₀
      have hd1_within : ∀ t ∈ Icc (0 : ℝ) T,
          derivWithin (fun s ↦ w₀ * κ * base s) (Icc 0 T) t =
            w₀ * κ * (ω * ((2 - Real.cosh ω) * Real.sinh (ω * t) +
              Real.sinh ω * Real.cosh (ω * t))) := fun t ht ↦
        ((hbase_deriv t).const_mul (w₀ * κ)).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc hT_pos t ht)
      rw [isVIDNBCSolution_iff]
      refine ⟨(contDiff_const.mul hbase_cd2).contDiffOn, ?_, ?_, ?_⟩
      · intro t ht
        rw [vidnbcSecondDeriv_apply, derivWithin_congr hd1_within (hd1_within t ht),
          ((hbase_deriv2 t).const_mul (w₀ * κ)).hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc hT_pos t ht), vidnbcRHS_apply]
        dsimp [F, ω]
        ring
      · simp only [Fin.sum_univ_two, tNode, c]
        have hne : 2 - Real.cosh ω ≠ 0 := by linarith
        calc
          w₀ * κ * base 0 + (C * (w₀ * κ * base (1 / 2)) + -C * (w₀ * κ * base 1))
              = w₀ * κ * (base 0 + C * base (1 / 2) - C * base 1) := by ring
          _ = w₀ * (2 / (2 - Real.cosh ω)) * ((2 - Real.cosh ω) / 2) := by
                rw [hnonloc_factor]
          _ = w₀ := by field_simp
      · rw [vidnbcFirstDeriv_apply, hd1_within T ⟨hT_pos.le, le_rfl⟩,
          vidnbcFirstDeriv_apply, hd1_within 0 ⟨le_rfl, hT_pos.le⟩]
        simp only [T, β, mul_zero, mul_one, Real.sinh_zero, Real.cosh_zero]
        ring
    refine ⟨fun t ↦ 1 * κ * base t, fun t ↦ 2 * κ * base t, hbase_sol 1, hbase_sol 2, ?_⟩
    have hdiff_val : |(1 : ℝ) * κ * base 0 - 2 * κ * base 0| = 2 := by
      have hsub : (1 : ℝ) * κ * base 0 - 2 * κ * base 0 = -(κ * base 0) := by ring
      rw [hsub, abs_neg, hκ_base0, abs_of_pos (by norm_num)]
    rw [hdiff_val]
    have h1q : 0 < 1 - vidnbcPaperContractionConst T β L_F L_G γ c := by linarith
    have hbound_eq : vidnbcPaperPerturbationBound T β 1 2 0
        (vidnbcPaperContractionConst T β L_F L_G γ c) c =
        1 / (1 - vidnbcPaperContractionConst T β L_F L_G γ c) := by
      simp [vidnbcPaperPerturbationBound, hsum_c, show |(1 : ℝ) - 2| = 1 by norm_num]
    rw [hbound_eq, div_lt_iff₀ h1q]
    linarith

end

end Papers.arxiv_1908_08224

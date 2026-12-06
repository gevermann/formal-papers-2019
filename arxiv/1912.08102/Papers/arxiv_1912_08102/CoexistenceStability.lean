module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Claudio Arancibia-Ibarra, Michael Bode,
José Flores, Graeme Pettet, and Peter van Heijster, "Turing patterns in a diffusive
Holling-Tanner predator-prey model with an alternative food source for the predator",
arXiv:1912.08102 (v1), https://arxiv.org/abs/1912.08102. Original paper copyright (c) 2019
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1912_08102.TemporalModel

import PaperLib.Analysis.PDE.TuringInstability
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Coexistence Stability Classification, Bifurcation Loci, and Alternative-Food Comparison

Complete coexistence equilibrium classification and nonlinear stability/instability theory for the
diffusion-free modified Holling–Tanner predator-prey system with an alternative food source:
the Hopf threshold and nonlinear repelling instability of `P₂`, the exhaustive seven-regime sign
partition of `(H₁, H₂, Δ)`, location and nonlinear stability theorems for every coexistence regime
(including unconditional nonlinear saddle-node instability along `Δ = 0`), the Bogdanov–Takens and
Hopf bifurcation curves, global prey extinction to `(0, C)` across the entire Region IV / Row 5
non-coexistence regime (as well as under strong predation), and the `C = 0` boundary singularity and
unique positive equilibrium comparison.

## Main declarations

* `Papers.arxiv_1912_08102.htHopfThreshold`, `Papers.arxiv_1912_08102.htHopfThreshold_def`,
  `Papers.arxiv_1912_08102.not_isLyapunovStable_htVectorField_htP2`,
  `Papers.arxiv_1912_08102.htTable1_partition`.
* `Papers.arxiv_1912_08102.htTable1_row1a`, `Papers.arxiv_1912_08102.htTable1_row1b`,
  `Papers.arxiv_1912_08102.htTable1_row2_repaired`,
  `Papers.arxiv_1912_08102.erratum_table1_row2_saddleNode_not_stable`,
  `Papers.arxiv_1912_08102.htTable1_row3`, `Papers.arxiv_1912_08102.htTable1_row4`,
  `Papers.arxiv_1912_08102.htTable1_row5_no_pos_equilibrium`.
* `Papers.arxiv_1912_08102.htBogdanovTakens_iff`,
  `Papers.arxiv_1912_08102.htHopfCurve_characterization`,
  `Papers.arxiv_1912_08102.tendsto_predatorOnly_of_no_coexistence`,
  `Papers.arxiv_1912_08102.tendsto_predatorOnly_of_htDelta_neg`,
  `Papers.arxiv_1912_08102.tendsto_predatorOnly_of_strong_predation`,
  `Papers.arxiv_1912_08102.isGloballyAsymptoticallyStableIn_predatorOnly_of_no_coexistence`,
  `Papers.arxiv_1912_08102.htRegionIV_predatorZero_tendsto_preyOnly`.
* `Papers.arxiv_1912_08102.tendsto_abs_htPredatorPerCapita_zero_atTop`,
  `Papers.arxiv_1912_08102.htCZero_unique_pos_equilibrium`,
  `Papers.arxiv_1912_08102.htCoexistence_regime_witnesses`.

## Source correspondence

* `arXiv:1912.08102v1` (`DMHT_preprint.tex`): Section 2 (`model`, `DMHT_preprint.tex:68-128`:
  Eq. `(3)` `ODEeq03` @ `DMHT_preprint.tex:77-82`, Eq. `(4)` `delta` @ `DMHT_preprint.tex:84-87`,
  Eq. `(5)` `phi` @ `DMHT_preprint.tex:89-91`, Table 1 `T01` @ `DMHT_preprint.tex:92-111`, and
  Figure 1 `F01` @ `DMHT_preprint.tex:122-128`) and Section 4 (`con`, `DMHT_preprint.tex:312-346`:
  Figure 11 `F11` @ `DMHT_preprint.tex:314-325` and `C = 0` comparison @
  `DMHT_preprint.tex:327-337`).

## Formalization Notes

* In `arXiv:1912.08102v1` (`DMHT_preprint.tex`, Section 2 `model`, Table 1 `T01`,
  `DMHT_preprint.tex:100`), the coalesced equilibrium `P₁ = P₂` along the `Δ = 0`
  (`H₁ > 0`, `H₂ < 0`) saddle-node curve is listed as stable when `S > Q H₁ / (H₁ + 2 A)`. At
  `Δ = 0`, `det(J(P₂)) = 0` and the quadratic prey drift forces trajectories initialized at
  `(u* - η, u* - η + C)` (`0 < η < u*`) away from `P₂`, so `P₂` fails Lyapunov stability for every
  `S > 0`; see `htTable1_row2_repaired` and `erratum_table1_row2_saddleNode_not_stable`.
* In `arXiv:1912.08102v1` (`DMHT_preprint.tex`, Section 2 `model`, `DMHT_preprint.tex:118`),
  Region IV (`Δ < 0`) states that all trajectories initiated in the first quadrant converge to
  `(0, C)`. Because the prey axis `{v = 0}` is positively invariant and solutions starting at
  `(u₀, 0)` with `u₀ > 0` converge logistically to `(1, 0) ≠ (0, C)` (see
  `htRegionIV_predatorZero_tendsto_preyOnly`), global attraction to `(0, C)` holds on the open
  predator-positive half-quadrant `{z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 < z.2}`; see
  `tendsto_predatorOnly_of_no_coexistence`, `tendsto_predatorOnly_of_htDelta_neg`, and
  `isGloballyAsymptoticallyStableIn_predatorOnly_of_no_coexistence`.
-/

public section

open Filter Matrix Metric ODE Polynomial Set Topology

namespace Papers.arxiv_1912_08102

/-! ### 1. Hopf Threshold, Nonlinear Repelling Instability of `P₂`, and Sign Partition -/

noncomputable section HopfAndPartition

/-- Hopf stability threshold `(H₁ + √Δ)(Q - √Δ) / (H₁ + 2A + √Δ)` for the coexistence equilibrium
`htP2 A C Q`. -/
@[expose, nolint defsWithUnderscore] def htHopfThreshold (A C Q : ℝ) : ℝ :=
  (htH1 A Q + Real.sqrt (htDelta A C Q)) * (Q - Real.sqrt (htDelta A C Q)) /
    (htH1 A Q + 2 * A + Real.sqrt (htDelta A C Q))

theorem htHopfThreshold_def (A C Q : ℝ) :
    htHopfThreshold A C Q =
      (htH1 A Q + Real.sqrt (htDelta A C Q)) * (Q - Real.sqrt (htDelta A C Q)) /
        (htH1 A Q + 2 * A + Real.sqrt (htDelta A C Q)) := rfl

variable {A C Q S : ℝ}

private lemma htJacobian_htP2_det_pos (hA : 0 < A) (hC : 0 < C) (hS : 0 < S)
    (hΔ : 0 < htDelta A C Q) (hu2 : 0 < htU2 A C Q) :
    0 < (htJacobian A C Q S (htP2 A C Q)).det := by
  rw [htJacobian_htP2_det hΔ.le (by linarith) (by linarith)]
  have hs_pos : 0 < Real.sqrt (htDelta A C Q) := Real.sqrt_pos.mpr hΔ
  have hnum_pos : 0 < htH1 A Q + Real.sqrt (htDelta A C Q) := by rw [htU2_def] at hu2; linarith
  exact div_pos (by positivity) (by linarith)

/-- **Nonlinear repelling instability of `htP2` below `htHopfThreshold`**: when
`0 < A, C, S`, `0 < Δ`, `0 < u₂`, and `S < htHopfThreshold A C Q`, the Jacobian at `htP2` has
strictly positive trace and determinant and `htP2` is not Lyapunov stable. -/
theorem not_isLyapunovStable_htVectorField_htP2
    (hA : 0 < A) (hC : 0 < C) (hS : 0 < S) (hΔ : 0 < htDelta A C Q) (hu2 : 0 < htU2 A C Q)
    (hunstab : S < htHopfThreshold A C Q) :
    0 < (htJacobian A C Q S (htP2 A C Q)).trace ∧
      0 < (htJacobian A C Q S (htP2 A C Q)).det ∧
      ¬ IsLyapunovStable (htVectorField A C Q S) (htP2 A C Q) := by
  have huA : -A < htU2 A C Q := by linarith
  have huC : -C < htU2 A C Q := by linarith
  have htr : 0 < (htJacobian A C Q S (htP2 A C Q)).trace := by
    rw [htJacobian_htP2_trace hΔ.le huA huC, ← htHopfThreshold_def]; linarith
  have hdet : 0 < (htJacobian A C Q S (htP2 A C Q)).det :=
    htJacobian_htP2_det_pos hA hC hS hΔ hu2
  exact ⟨htr, hdet, not_isLyapunovStable_of_contDiffAt_trace_pos_det_pos
    (htVectorField_htP2_eq_zero hΔ.le (by linarith) (by linarith))
    ((contDiffAt_htVectorField (z := htP2 A C Q) huA huC).of_le le_top)
    (hasFDerivAt_htVectorField (z := htP2 A C Q) huA huC) htr hdet⟩

/-- **Exhaustive seven-regime sign partition** of
`(htH1 A Q, htH2 A C Q, htDelta A C Q)` over all real parameters `A, C, Q : ℝ`. -/
theorem htTable1_partition (A C Q : ℝ) :
    (0 < htH1 A Q ∧ htH2 A C Q < 0 ∧ 0 < htDelta A C Q) ∨
    (htH1 A Q ≠ 0 ∧ 0 < htH2 A C Q ∧ 0 < htDelta A C Q) ∨
    (0 < htH1 A Q ∧ htH2 A C Q < 0 ∧ htDelta A C Q = 0) ∨
    (0 < htH1 A Q ∧ htH2 A C Q = 0 ∧ 0 < htDelta A C Q) ∨
    (htH1 A Q = 0 ∧ 0 < htH2 A C Q ∧ 0 < htDelta A C Q) ∨
    (0 < htH1 A Q ∧ htH2 A C Q < 0 ∧ htDelta A C Q < 0) ∨
    (htH1 A Q ≤ 0 ∧ htH2 A C Q ≤ 0) := by
  rcases lt_trichotomy (htH2 A C Q) 0 with hH2_neg | hH2_zero | hH2_pos
  · rcases le_or_gt (htH1 A Q) 0 with hH1_le | hH1_pos
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hH1_le, hH2_neg.le⟩)))))
    · rcases lt_trichotomy (htDelta A C Q) 0 with hΔ_neg | hΔ_zero | hΔ_pos
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hH1_pos, hH2_neg, hΔ_neg⟩)))))
      · exact Or.inr (Or.inr (Or.inl ⟨hH1_pos, hH2_neg, hΔ_zero⟩))
      · exact Or.inl ⟨hH1_pos, hH2_neg, hΔ_pos⟩
  · rcases le_or_gt (htH1 A Q) 0 with hH1_le | hH1_pos
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hH1_le, hH2_zero.le⟩)))))
    · have hΔ_pos : 0 < htDelta A C Q := by rw [htDelta_def, hH2_zero]; positivity
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hH1_pos, hH2_zero, hΔ_pos⟩)))
  · have hΔ_pos : 0 < htDelta A C Q := by
      rw [htDelta_def]; nlinarith [sq_nonneg (htH1 A Q)]
    by_cases hH1_zero : htH1 A Q = 0
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hH1_zero, hH2_pos, hΔ_pos⟩))))
    · exact Or.inr (Or.inl ⟨hH1_zero, hH2_pos, hΔ_pos⟩)

end HopfAndPartition

/-! ### 2. Coexistence Equilibrium Location, Stability, and Saddle-Node Instability -/

noncomputable section CoexistenceClassification

variable {A C Q S : ℝ}

private lemma htU1_neg_and_htU2_pos_of_htH2_pos (hH2 : 0 < htH2 A C Q) :
    0 < htDelta A C Q ∧ htU1 A C Q < 0 ∧ 0 < htU2 A C Q := by
  have hΔ : 0 < htDelta A C Q := by rw [htDelta_def]; nlinarith [sq_nonneg (htH1 A Q)]
  have habs_lt : |htH1 A Q| < Real.sqrt (htDelta A C Q) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [htDelta_def]; linarith)
  refine ⟨hΔ, ?_, ?_⟩
  · rw [htU1_def]; linarith [le_abs_self (htH1 A Q)]
  · rw [htU2_def]; linarith [neg_le_abs (htH1 A Q)]

private lemma mem_htAttractingBox_htP2_and_stability (hA : 0 < A) (hC : 0 < C) (hQ : 0 < Q)
    (hS : 0 < S) (hΔ : 0 < htDelta A C Q) (hu2 : 0 < htU2 A C Q) :
    htP2 A C Q ∈ htAttractingBox C ∧
      (htHopfThreshold A C Q < S →
        IsLocallyAsymptoticallyStable (htVectorField A C Q S) (htP2 A C Q)) ∧
      (S < htHopfThreshold A C Q →
        ¬ IsLyapunovStable (htVectorField A C Q S) (htP2 A C Q)) := by
  have hmem : htP2 A C Q ∈ htAttractingBox C := by
    rw [htP2_def]
    exact (lt_one_and_mem_htAttractingBox_of_coexistence_root hA hC hQ hu2.le
      ((htCoexistence_quad_eq_zero_iff A C Q (htU2 A C Q)).mpr ⟨hΔ.le, Or.inr rfl⟩)).2
  refine ⟨hmem, fun hgt ↦ ?_, fun hlt ↦
    (not_isLyapunovStable_htVectorField_htP2 hA hC hS hΔ hu2 hlt).2.2⟩
  rw [htHopfThreshold_def] at hgt
  exact isLocallyAsymptoticallyStable_htVectorField_htP2 hA hC hS hΔ hu2 hgt

/-- **Coexistence regime `0 < H₁`, `H₂ < 0`, `0 < Δ`**: both coexistence equilibria `htP1` and
`htP2` lie in `htAttractingBox C`, `htP2` is locally asymptotically stable when
`htHopfThreshold A C Q < S`, and `htP2` fails Lyapunov stability when
`S < htHopfThreshold A C Q`. -/
theorem htTable1_row1a
    (hA : 0 < A) (hC : 0 < C) (hQ : 0 < Q) (hS : 0 < S)
    (hH1 : 0 < htH1 A Q) (hH2 : htH2 A C Q < 0) (hΔ : 0 < htDelta A C Q) :
    htP1 A C Q ∈ htAttractingBox C ∧ htP2 A C Q ∈ htAttractingBox C ∧
      (htHopfThreshold A C Q < S →
        IsLocallyAsymptoticallyStable (htVectorField A C Q S) (htP2 A C Q)) ∧
      (S < htHopfThreshold A C Q →
        ¬ IsLyapunovStable (htVectorField A C Q S) (htP2 A C Q)) := by
  have hu1 : 0 < htU1 A C Q := ((htDelta_pos_and_htU1_pos_iff A C Q).mpr ⟨hH1, hH2, hΔ⟩).2
  have hu2 : 0 < htU2 A C Q := hu1.trans_le (htU1_le_htU2 A C Q)
  have hP1 : htP1 A C Q ∈ htAttractingBox C := by
    rw [htP1_def]
    exact (lt_one_and_mem_htAttractingBox_of_coexistence_root hA hC hQ hu1.le
      ((htCoexistence_quad_eq_zero_iff A C Q (htU1 A C Q)).mpr ⟨hΔ.le, Or.inl rfl⟩)).2
  exact ⟨hP1, mem_htAttractingBox_htP2_and_stability hA hC hQ hS hΔ hu2⟩

/-- **Coexistence regime `H₁ ≠ 0`, `0 < H₂`**: `0 < Δ`, `htP1` lies outside
`htAttractingBox C`, `htP2` lies inside `htAttractingBox C`, and `htP2` switches from
local asymptotic stability (`htHopfThreshold A C Q < S`) to nonlinear instability
(`S < htHopfThreshold A C Q`). -/
theorem htTable1_row1b
    (hA : 0 < A) (hC : 0 < C) (hQ : 0 < Q) (hS : 0 < S)
    (hH1 : htH1 A Q ≠ 0) (hH2 : 0 < htH2 A C Q) :
    0 < htDelta A C Q ∧ htP1 A C Q ∉ htAttractingBox C ∧ htP2 A C Q ∈ htAttractingBox C ∧
      (htHopfThreshold A C Q < S →
        IsLocallyAsymptoticallyStable (htVectorField A C Q S) (htP2 A C Q)) ∧
      (S < htHopfThreshold A C Q →
        ¬ IsLyapunovStable (htVectorField A C Q S) (htP2 A C Q)) := by
  have hH1_sq : 0 < (htH1 A Q) ^ 2 := sq_pos_of_ne_zero hH1
  have hΔ : 0 < htDelta A C Q := by rw [htDelta_def]; linarith
  obtain ⟨_, hu1_neg, hu2_pos⟩ := htU1_neg_and_htU2_pos_of_htH2_pos hH2
  have hP1_not : htP1 A C Q ∉ htAttractingBox C := fun hmem ↦ by
    linarith [(mem_htAttractingBox_iff.mp hmem).1, htP1_fst A C Q ▸ hu1_neg]
  exact ⟨hΔ, hP1_not, mem_htAttractingBox_htP2_and_stability hA hC hQ hS hΔ hu2_pos⟩

private lemma nonpos_of_continuousOn_zero_and_pos_gronwall {φ φ' : ℝ → ℝ} {L : ℝ}
    (hcont : ContinuousOn φ (Ici 0)) (h0 : φ 0 ≤ 0)
    (hd : ∀ s ∈ Ici 0, HasDerivWithinAt φ (φ' s) (Ici s) s)
    (hle : ∀ s ∈ Ici 0, 0 ≤ φ s → φ' s ≤ L * φ s) :
    ∀ t ≥ 0, φ t ≤ 0 := fun t ht ↦ by
  by_contra hnot
  have hφt : 0 < φ t := not_le.mp hnot
  let B : Set ℝ := {s ∈ Icc 0 t | φ s ≤ 0}
  have hB_closed : IsClosed B :=
    (hcont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let t₁ := sSup B
  have ht₁ : t₁ ∈ B := hB_closed.csSup_mem ⟨0, ⟨le_rfl, ht⟩, h0⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
  have ht₁_lt : t₁ < t := lt_of_le_of_ne ht₁.1.2 fun h ↦ by linarith [h ▸ ht₁.2]
  have hpos_ioc : ∀ s ∈ Ioc t₁ t, 0 ≤ φ s := fun s hs ↦ by
    by_contra hneg
    exact not_le_of_gt hs.1
      (le_csSup ⟨t, fun _ hr ↦ hr.1.2⟩ ⟨⟨ht₁.1.1.trans hs.1.le, hs.2⟩, (not_le.mp hneg).le⟩)
  have ht₁_ge : 0 ≤ φ t₁ := by
    have hc : ContinuousWithinAt φ (Ioc t₁ t) t₁ :=
      (hcont t₁ ht₁.1.1).mono fun s hs ↦ ht₁.1.1.trans hs.1.le
    have : (𝓝[Ioc t₁ t] t₁).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT ht₁_lt]; infer_instance
    exact ge_of_tendsto hc (eventually_nhdsWithin_of_forall fun s hs ↦ hpos_ioc s hs)
  have hgron := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := -L)
    (hcont.mono fun _ hs ↦ ht₁.1.1.trans hs.1)
    (fun s hs ↦ hd s (ht₁.1.1.trans hs.1))
    (fun s hs ↦ by
      have hnn : 0 ≤ φ s := hs.1.eq_or_lt.elim (fun h ↦ h ▸ ht₁_ge) fun hgt ↦
        hpos_ioc s ⟨hgt, hs.2.le⟩
      simpa using hle s (ht₁.1.1.trans hs.1) hnn)
    ⟨ht₁_lt.le, le_rfl⟩
  linarith [hgron, mul_nonpos_of_nonpos_of_nonneg ht₁.2 (Real.exp_pos (-(-L * (t - t₁)))).le]

private lemma not_isLyapunovStable_htP2_of_htDelta_eq_zero
    (hA : 0 < A) (hC : 0 < C) (hQ : 0 < Q) (hS : 0 < S)
    (hH1 : 0 < htH1 A Q) (hH2 : htH2 A C Q < 0) (hΔ : htDelta A C Q = 0) :
    ¬ IsLyapunovStable (htVectorField A C Q S) (htP2 A C Q) := by
  intro hstab
  let u_star : ℝ := htH1 A Q / 2
  have hu_sq : u_star ^ 2 = -htH2 A C Q := by
    dsimp [u_star]; rw [htDelta_def] at hΔ; linarith
  have hu_pos : 0 < u_star := by
    have hne : u_star ≠ 0 := fun h0 ↦ by rw [h0, sq, zero_mul] at hu_sq; linarith
    exact lt_of_le_of_ne (by dsimp [u_star]; linarith) hne.symm
  have hu2_eq : htU2 A C Q = u_star := by
    rw [htU2_def, hΔ, Real.sqrt_zero, add_zero]
  have hP2_eq : htP2 A C Q = (u_star, u_star + C) := by rw [htP2_def, hu2_eq]
  have hpoly_sq : ∀ u : ℝ, (u + A) * (1 - u) - Q * (u + C) = -(u - u_star) ^ 2 := fun u ↦ by
    rw [htCoexistence_poly_eq, show htH2 A C Q = -(u_star ^ 2) by linarith [hu_sq],
      show htH1 A Q = 2 * u_star by dsimp [u_star]; ring]
    ring
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.norm_lt_of_global (half_pos hu_pos)
  let η : ℝ := min (δ / 2) (u_star / 4)
  have hη_pos : 0 < η := lt_min (half_pos hδ) (by linarith)
  have hη_lt_δ : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hη_le_u : η ≤ u_star / 4 := min_le_right _ _
  let z₀ : ℝ × ℝ := (u_star - η, u_star - η + C)
  obtain ⟨x, hx, hquad, _⟩ := existsUnique_globalForwardODESol_htVectorField hA hC hQ hS
    (z₀ := z₀) ⟨by dsimp [z₀]; linarith, by dsimp [z₀]; linarith⟩
  have hinit_norm : ‖x 0 - htP2 A C Q‖ < δ := by
    rw [hx.apply_zero, hP2_eq,
      show z₀ - (u_star, u_star + C) = (-η, -η) by dsimp [z₀]; ext <;> ring]
    change max |-η| |-η| < δ
    rw [max_self, abs_neg, abs_of_pos hη_pos]
    exact hη_lt_δ
  have hu_bounds : ∀ t ≥ 0, u_star / 2 < (x t).1 ∧ (x t).1 < 3 * u_star / 2 := fun t ht ↦ by
    have hlt := hδ_stab x (by rwa [hx.apply_zero]) hinit_norm t ht
    rw [hP2_eq] at hlt
    have habs : |(x t).1 - u_star| < u_star / 2 := (le_max_left _ _).trans_lt hlt
    exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
  let φ : ℝ → ℝ := fun t ↦ (x t).1 + C - (x t).2
  have hφ_cont : ContinuousOn φ (Ici 0) :=
    ((continuous_fst.comp_continuousOn hx.continuousOn).add continuousOn_const).sub
      (continuous_snd.comp_continuousOn hx.continuousOn)
  have hu_deriv : ∀ t ∈ Ici 0,
      HasDerivWithinAt (fun r ↦ (x r).1) (htPreyReaction A Q (x t)) (Ici t) t := fun t ht ↦ by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', htVectorField_fst] using
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        (hx.hasDerivWithinAt_Ici ht)
  have hv_deriv : ∀ t ∈ Ici 0,
      HasDerivWithinAt (fun r ↦ (x r).2) (htPredatorReaction C S (x t)) (Ici t) t := fun t ht ↦ by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', htVectorField_snd] using
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        (hx.hasDerivWithinAt_Ici ht)
  have hprey_id : ∀ t ∈ Ici 0, htPreyReaction A Q (x t) =
      (-(x t).1 * ((x t).1 - u_star) ^ 2 + Q * (x t).1 * φ t) / ((x t).1 + A) := fun t ht ↦ by
    have huA : (x t).1 + A ≠ 0 := by linarith [(hquad t ht).1]
    rw [htPreyReaction_def, htPreyPerCapita_def]
    have hnum : (x t).1 * (((x t).1 + A) * (1 - (x t).1) - Q * (x t).2) =
        -(x t).1 * ((x t).1 - u_star) ^ 2 + Q * (x t).1 * φ t := by
      have hp := hpoly_sq (x t).1
      dsimp [φ]
      linear_combination (x t).1 * hp
    field_simp [huA]
    linarith [hnum]
  have hφ_nonpos : ∀ t ≥ 0, φ t ≤ 0 := by
    refine nonpos_of_continuousOn_zero_and_pos_gronwall (L := 2 * Q * u_star / A) hφ_cont
      (by dsimp [φ, z₀]; rw [hx.apply_zero]; linarith)
      (fun s hs ↦ ((hu_deriv s hs).add_const C).sub (hv_deriv s hs)) fun s hs hφs ↦ ?_
    obtain ⟨hu0, hv0⟩ := hquad s hs
    have hu_up : (x s).1 ≤ 2 * u_star := by linarith [(hu_bounds s hs).2]
    have huA_pos : 0 < (x s).1 + A := by linarith
    have huC_pos : 0 < (x s).1 + C := by linarith
    have hprey_le : htPreyReaction A Q (x s) ≤ 2 * Q * u_star / A * φ s := by
      rw [hprey_id s hs]
      have h1 : (-(x s).1 * ((x s).1 - u_star) ^ 2 + Q * (x s).1 * φ s) / ((x s).1 + A) ≤
          (Q * (x s).1 * φ s) / ((x s).1 + A) :=
        div_le_div_of_nonneg_right
          (by nlinarith [sq_nonneg ((x s).1 - u_star)]) huA_pos.le
      have h2 : (Q * (x s).1 * φ s) / ((x s).1 + A) ≤ (Q * (2 * u_star) * φ s) / A := by
        calc (Q * (x s).1 * φ s) / ((x s).1 + A)
          _ ≤ (Q * (x s).1 * φ s) / A :=
              div_le_div_of_nonneg_left (by positivity) hA (by linarith)
          _ ≤ (Q * (2 * u_star) * φ s) / A :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_up hQ.le) hφs) hA.le
      exact h1.trans (h2.trans_eq (by ring))
    have hpred_nn : 0 ≤ htPredatorReaction C S (x s) := by
      rw [htPredatorReaction_def, htPredatorPerCapita_def,
        show 1 - (x s).2 / ((x s).1 + C) = φ s / ((x s).1 + C) by
          dsimp [φ]; field_simp [huC_pos.ne']]
      exact mul_nonneg hv0 (mul_nonneg hS.le (div_nonneg hφs huC_pos.le))
    linarith
  have hu_le_init : ∀ t ≥ 0, (x t).1 ≤ u_star - η := fun t ht ↦ by
    have hmono := le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
      (continuous_fst.comp_continuousOn hx.continuousOn) hu_deriv
      (fun s hs ↦ by
        obtain ⟨hu0, _⟩ := hquad s hs
        have hqφ : Q * (x s).1 * φ s ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hQ.le hu0) (hφ_nonpos s hs)
        have hsq0 : 0 ≤ (x s).1 * ((x s).1 - u_star) ^ 2 := mul_nonneg hu0 (sq_nonneg _)
        rw [hprey_id s hs, neg_zero, zero_mul]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) ht
    simpa [hx.apply_zero, z₀] using hmono
  let c₀ : ℝ := (u_star / 2) * η ^ 2 / (u_star + A)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let ψ : ℝ → ℝ := fun t ↦ (x t).1 + c₀ * t
  have hψ_cont : ContinuousOn ψ (Ici 0) :=
    (continuous_fst.comp_continuousOn hx.continuousOn).add
      (continuousOn_const.mul continuousOn_id)
  have hψ_le : ∀ t ≥ 0, ψ t ≤ u_star - η := fun t ht ↦ by
    have h := le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := ψ) (lam := 0) hψ_cont
      (fun s hs ↦ (hu_deriv s hs).add (((hasDerivAt_id s).const_mul c₀).congr_deriv
        (mul_one c₀) |>.hasDerivWithinAt))
      (fun s hs ↦ by
        obtain ⟨hu0, _⟩ := hquad s hs
        have hu_lo : u_star / 2 ≤ (x s).1 := (hu_bounds s hs).1.le
        have hu_hi : (x s).1 ≤ u_star - η := hu_le_init s hs
        have hsq_ge : η ^ 2 ≤ ((x s).1 - u_star) ^ 2 := by nlinarith
        have hqφ : Q * (x s).1 * φ s ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hQ.le hu0) (hφ_nonpos s hs)
        have hnum_le : -(x s).1 * ((x s).1 - u_star) ^ 2 + Q * (x s).1 * φ s ≤
            -(u_star / 2) * η ^ 2 := by
          have h1 : (u_star / 2) * η ^ 2 ≤ (x s).1 * ((x s).1 - u_star) ^ 2 :=
            mul_le_mul hu_lo hsq_ge (sq_nonneg η) hu0
          linarith
        have hdiv_le : htPreyReaction A Q (x s) ≤ -c₀ := by
          rw [hprey_id s hs]
          calc (-(x s).1 * ((x s).1 - u_star) ^ 2 + Q * (x s).1 * φ s) / ((x s).1 + A)
            _ ≤ (-(u_star / 2) * η ^ 2) / ((x s).1 + A) :=
                div_le_div_of_nonneg_right hnum_le (by linarith)
            _ = -((u_star / 2) * η ^ 2 / ((x s).1 + A)) := by ring
            _ ≤ -c₀ := neg_le_neg (div_le_div_of_nonneg_left (by positivity)
                (by linarith) (by linarith))
        simp only [neg_zero, zero_mul]; linarith) ht
    simpa [ψ, hx.apply_zero, z₀] using h
  let T : ℝ := u_star / c₀
  have hT_nn : 0 ≤ T := by positivity
  have hψT := hψ_le T hT_nn
  have hcT : c₀ * T = u_star := mul_div_cancel₀ u_star hc₀_pos.ne'
  dsimp [ψ] at hψT
  linarith [(hquad T hT_nn).1]

/-- **Repaired saddle-node coexistence theorem (`Δ = 0`)**: when `0 < A, C, Q, S`, `0 < H₁`,
`H₂ < 0`, and `Δ = 0`:
1. `htP1 A C Q = htP2 A C Q` and `htP2 A C Q ∈ htAttractingBox C`;
2. `(htJacobian A C Q S (htP2 A C Q)).det = 0`;
3. `(htJacobian A C Q S (htP2 A C Q)).trace < 0 ↔ Q * H₁ / (H₁ + 2A) < S` and
   `0 < (htJacobian A C Q S (htP2 A C Q)).trace ↔ S < Q * H₁ / (H₁ + 2A)`;
4. `htP2 A C Q` is **not** Lyapunov stable for any `0 < S`. -/
theorem htTable1_row2_repaired
    (hA : 0 < A) (hC : 0 < C) (hQ : 0 < Q) (hS : 0 < S)
    (hH1 : 0 < htH1 A Q) (hH2 : htH2 A C Q < 0) (hΔ : htDelta A C Q = 0) :
    htP1 A C Q = htP2 A C Q ∧ htP2 A C Q ∈ htAttractingBox C ∧
      (htJacobian A C Q S (htP2 A C Q)).det = 0 ∧
      ((htJacobian A C Q S (htP2 A C Q)).trace < 0 ↔
        Q * htH1 A Q / (htH1 A Q + 2 * A) < S) ∧
      (0 < (htJacobian A C Q S (htP2 A C Q)).trace ↔
        S < Q * htH1 A Q / (htH1 A Q + 2 * A)) ∧
      ¬ IsLyapunovStable (htVectorField A C Q S) (htP2 A C Q) := by
  have hu12 : htU1 A C Q = htU2 A C Q := by
    rw [htU1_def, htU2_def, hΔ, Real.sqrt_zero, sub_zero, add_zero]
  have hu2_eq : htU2 A C Q = htH1 A Q / 2 := by
    rw [htU2_def, hΔ, Real.sqrt_zero, add_zero]
  have hu2_pos : 0 < htU2 A C Q := by rw [hu2_eq]; linarith
  have huA : -A < htU2 A C Q := by linarith
  have huC : -C < htU2 A C Q := by linarith
  have hP_eq : htP1 A C Q = htP2 A C Q := by rw [htP1_def, htP2_def, hu12]
  have hP2_mem : htP2 A C Q ∈ htAttractingBox C := by
    rw [htP2_def]
    exact (lt_one_and_mem_htAttractingBox_of_coexistence_root hA hC hQ hu2_pos.le
      ((htCoexistence_quad_eq_zero_iff A C Q (htU2 A C Q)).mpr ⟨hΔ.ge, Or.inr rfl⟩)).2
  have hdet0 : (htJacobian A C Q S (htP2 A C Q)).det = 0 := by
    rw [htJacobian_htP2_det hΔ.ge huA huC, hΔ, Real.sqrt_zero, mul_zero, zero_div]
  have htr_eq : (htJacobian A C Q S (htP2 A C Q)).trace =
      Q * htH1 A Q / (htH1 A Q + 2 * A) - S := by
    rw [htJacobian_htP2_trace hΔ.ge huA huC, hΔ, Real.sqrt_zero]
    ring
  refine ⟨hP_eq, hP2_mem, hdet0, ?_, ?_,
    not_isLyapunovStable_htP2_of_htDelta_eq_zero hA hC hQ hS hH1 hH2 hΔ⟩
  · rw [htr_eq]; exact sub_neg
  · rw [htr_eq]; exact sub_pos

/-- **Saddle-node erratum parameter witness (`Δ = 0`)**: at
`(A, C, Q, S) = (3/20, 289/800, 1/2, 1)`, all biological positivity hypotheses (`0 < A < 1`,
`0 < C, Q, S`), `0 < H₁`, `H₂ < 0`, `Δ = 0`, and `Q * H₁ / (H₁ + 2A) < S` hold simultaneously,
yet `htP2 A C Q` fails Lyapunov stability. -/
theorem erratum_table1_row2_saddleNode_not_stable :
    let A : ℝ := 3 / 20; let C : ℝ := 289 / 800; let Q : ℝ := 1 / 2; let S : ℝ := 1
    0 < A ∧ A < 1 ∧ 0 < C ∧ 0 < Q ∧ 0 < S ∧
      0 < htH1 A Q ∧ htH2 A C Q < 0 ∧ htDelta A C Q = 0 ∧
      Q * htH1 A Q / (htH1 A Q + 2 * A) < S ∧
      ¬ IsLyapunovStable (htVectorField A C Q S) (htP2 A C Q) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [htH1_def], by norm_num [htH2_def],
    by norm_num [htDelta_def, htH1_def, htH2_def],
    by norm_num [htH1_def],
    (htTable1_row2_repaired (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [htH1_def]) (by norm_num [htH2_def])
      (by norm_num [htDelta_def, htH1_def, htH2_def])).2.2.2.2.2⟩

/-- **Transcritical boundary regime `0 < H₁`, `H₂ = 0`**: `0 < Δ`, `0 < 1 - Q`, the Hopf threshold
simplifies to `H₁ (Q - H₁) / (1 - Q)`, `htP1 A C Q = (0, C)`,
`htP2 A C Q ∈ htAttractingBox C`, and `htP2` is locally asymptotically stable above
`H₁ (Q - H₁) / (1 - Q)` and not Lyapunov stable below it. -/
theorem htTable1_row3
    (hA : 0 < A) (hC : 0 < C) (hQ : 0 < Q) (hS : 0 < S)
    (hH1 : 0 < htH1 A Q) (hH2 : htH2 A C Q = 0) :
    0 < htDelta A C Q ∧ 0 < 1 - Q ∧
      htHopfThreshold A C Q = htH1 A Q * (Q - htH1 A Q) / (1 - Q) ∧
      htP1 A C Q = (0, C) ∧ htP2 A C Q ∈ htAttractingBox C ∧
      (htH1 A Q * (Q - htH1 A Q) / (1 - Q) < S →
        IsLocallyAsymptoticallyStable (htVectorField A C Q S) (htP2 A C Q)) ∧
      (S < htH1 A Q * (Q - htH1 A Q) / (1 - Q) →
        ¬ IsLyapunovStable (htVectorField A C Q S) (htP2 A C Q)) := by
  have hΔ_eq : htDelta A C Q = (htH1 A Q) ^ 2 := by rw [htDelta_def, hH2, mul_zero, add_zero]
  have hΔ : 0 < htDelta A C Q := by rw [hΔ_eq]; positivity
  have hsqrt : Real.sqrt (htDelta A C Q) = htH1 A Q := by rw [hΔ_eq, Real.sqrt_sq hH1.le]
  have h1Q : 0 < 1 - Q := by rw [htH1_def] at hH1; linarith
  have hHopf_eq : htHopfThreshold A C Q = htH1 A Q * (Q - htH1 A Q) / (1 - Q) := by
    rw [htHopfThreshold_def, hsqrt,
      show htH1 A Q + 2 * A + htH1 A Q = 2 * (1 - Q) by rw [htH1_def]; ring]
    field_simp [h1Q.ne']; ring
  have hu2 : 0 < htU2 A C Q := by rw [htU2_def, hsqrt]; linarith
  obtain ⟨hP2, hstab, hunstab⟩ := mem_htAttractingBox_htP2_and_stability hA hC hQ hS hΔ hu2
  rw [hHopf_eq] at hstab hunstab
  exact ⟨hΔ, h1Q, hHopf_eq,
    (htJacobian_predatorOnly_det_eq_zero_of_htH2_eq_zero (S := S) hA hC hH2).2.2 hH1.le,
    hP2, hstab, hunstab⟩

/-- **Balanced linear-term regime `H₁ = 0`, `0 < H₂`**: `0 < Δ`, the Hopf threshold simplifies to
`√H₂ (Q - 2 √H₂) / (A + √H₂)`, `htP1 A C Q ∉ htAttractingBox C`,
`htP2 A C Q ∈ htAttractingBox C`, and `htP2` switches stability across
`√H₂ (Q - 2 √H₂) / (A + √H₂)`. -/
theorem htTable1_row4
    (hA : 0 < A) (hC : 0 < C) (hQ : 0 < Q) (hS : 0 < S)
    (hH1 : htH1 A Q = 0) (hH2 : 0 < htH2 A C Q) :
    0 < htDelta A C Q ∧
      htHopfThreshold A C Q =
        Real.sqrt (htH2 A C Q) * (Q - 2 * Real.sqrt (htH2 A C Q)) /
          (A + Real.sqrt (htH2 A C Q)) ∧
      htP1 A C Q ∉ htAttractingBox C ∧ htP2 A C Q ∈ htAttractingBox C ∧
      (Real.sqrt (htH2 A C Q) * (Q - 2 * Real.sqrt (htH2 A C Q)) /
          (A + Real.sqrt (htH2 A C Q)) < S →
        IsLocallyAsymptoticallyStable (htVectorField A C Q S) (htP2 A C Q)) ∧
      (S < Real.sqrt (htH2 A C Q) * (Q - 2 * Real.sqrt (htH2 A C Q)) /
          (A + Real.sqrt (htH2 A C Q)) →
        ¬ IsLyapunovStable (htVectorField A C Q S) (htP2 A C Q)) := by
  obtain ⟨hΔ, hu1_neg, hu2_pos⟩ := htU1_neg_and_htU2_pos_of_htH2_pos hH2
  have hsqrt : Real.sqrt (htDelta A C Q) = 2 * Real.sqrt (htH2 A C Q) := by
    rw [htDelta_def, hH1, sq, zero_mul, zero_add,
      show (4 : ℝ) * htH2 A C Q = 2 ^ 2 * htH2 A C Q by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  have hden_pos : 0 < A + Real.sqrt (htH2 A C Q) := by positivity
  have hHopf_eq : htHopfThreshold A C Q =
      Real.sqrt (htH2 A C Q) * (Q - 2 * Real.sqrt (htH2 A C Q)) /
        (A + Real.sqrt (htH2 A C Q)) := by
    rw [htHopfThreshold_def, hH1, zero_add, zero_add, hsqrt,
      show 2 * A + 2 * Real.sqrt (htH2 A C Q) = 2 * (A + Real.sqrt (htH2 A C Q)) by ring]
    field_simp [hden_pos.ne']
  have hP1_not : htP1 A C Q ∉ htAttractingBox C := fun hmem ↦ by
    linarith [(mem_htAttractingBox_iff.mp hmem).1, htP1_fst A C Q ▸ hu1_neg]
  obtain ⟨hP2, hstab, hunstab⟩ := mem_htAttractingBox_htP2_and_stability hA hC hQ hS hΔ hu2_pos
  rw [hHopf_eq] at hstab hunstab
  exact ⟨hΔ, hHopf_eq, hP1_not, hP2, hstab, hunstab⟩

/-- **Coexistence-free regimes `(0 < H₁ ∧ H₂ < 0 ∧ Δ < 0) ∨ (H₁ ≤ 0 ∧ H₂ ≤ 0)`**: for
`0 < A, C, Q, S`, `htVectorField A C Q S` has no equilibria in `htPosQuadrant` (and hence
none in `htAttractingBox C ∩ htPosQuadrant`). -/
theorem htTable1_row5_no_pos_equilibrium
    (hA : 0 < A) (hC : 0 < C) (hQ : 0 < Q) (hS : 0 < S)
    (hpar : (0 < htH1 A Q ∧ htH2 A C Q < 0 ∧ htDelta A C Q < 0) ∨
      (htH1 A Q ≤ 0 ∧ htH2 A C Q ≤ 0)) :
    (∀ z ∈ htPosQuadrant, htVectorField A C Q S z ≠ 0) ∧
      (∀ z ∈ htAttractingBox C ∩ htPosQuadrant, htVectorField A C Q S z ≠ 0) := by
  have hno : ∀ z ∈ htPosQuadrant, htVectorField A C Q S z ≠ 0 := by
    intro z hz hf0
    obtain ⟨hz1, hz2⟩ := mem_htPosQuadrant_iff.mp hz
    have hclass := (htVectorField_eq_zero_iff_mem_htFirstQuadrant hA hC hQ hS
      ⟨hz1.le, hz2.le⟩).mp hf0
    rcases hclass with rfl | rfl | rfl | ⟨hΔ_nn, hroot⟩
    · exact lt_irrefl 0 hz1
    · exact lt_irrefl 0 hz2
    · exact lt_irrefl 0 hz1
    · rcases hpar with ⟨_, _, hΔ_neg⟩ | ⟨hH1_le, hH2_le⟩
      · linarith
      · have hu_eq : z.1 = htU1 A C Q ∨ z.1 = htU2 A C Q :=
          hroot.imp (congrArg Prod.fst) (congrArg Prod.fst)
        have hquad := (htCoexistence_quad_eq_zero_iff A C Q z.1).mpr ⟨hΔ_nn, hu_eq⟩
        nlinarith [sq_pos_of_pos hz1, mul_nonpos_of_nonpos_of_nonneg hH1_le hz1.le]
  exact ⟨hno, fun z hz ↦ hno z hz.2⟩

end CoexistenceClassification

/-! ### 3. Bogdanov–Takens, Hopf Criticality, and Strong-Predation Global Extinction -/

noncomputable section BifurcationsAndExtinction

variable {A C Q S : ℝ}

/-- **Bogdanov–Takens double-zero point on the saddle-node line (`Δ = 0`)**: when `0 < A, C, Q, S`,
`0 < H₁`, `H₂ < 0`, and `Δ = 0`, `det(J(P₂)) = 0`, `trace(J(P₂)) = 0 ↔ S = Q H₁ / (H₁ + 2A)`,
and at `S = Q H₁ / (H₁ + 2A)` the Jacobian `J(P₂)` is a nonzero nilpotent Jordan block
(`J(P₂) ≠ 0` and `J(P₂) ^ 2 = 0`). -/
theorem htBogdanovTakens_iff
    (hA : 0 < A) (hC : 0 < C) (hQ : 0 < Q) (hS : 0 < S)
    (hH1 : 0 < htH1 A Q) (hH2 : htH2 A C Q < 0) (hΔ : htDelta A C Q = 0) :
    (htJacobian A C Q S (htP2 A C Q)).det = 0 ∧
      ((htJacobian A C Q S (htP2 A C Q)).trace = 0 ↔
        S = Q * htH1 A Q / (htH1 A Q + 2 * A)) ∧
      (S = Q * htH1 A Q / (htH1 A Q + 2 * A) →
        htJacobian A C Q S (htP2 A C Q) ≠ 0 ∧
          htJacobian A C Q S (htP2 A C Q) ^ 2 = 0) := by
  have hu2_sq : (htU2 A C Q) ^ 2 = -htH2 A C Q := by
    rw [htU2_def, hΔ, Real.sqrt_zero, add_zero]
    rw [htDelta_def] at hΔ; linarith
  have hu2_pos : 0 < htU2 A C Q := by
    have hne : htU2 A C Q ≠ 0 := fun h0 ↦ by rw [h0, sq, zero_mul] at hu2_sq; linarith
    have hnn : 0 ≤ htU2 A C Q := by rw [htU2_def, hΔ, Real.sqrt_zero, add_zero]; linarith
    exact lt_of_le_of_ne hnn hne.symm
  have huA : -A < htU2 A C Q := by linarith
  have huC : -C < htU2 A C Q := by linarith
  let J := htJacobian A C Q S (htP2 A C Q)
  have hdet0 : J.det = 0 := by
    dsimp [J]; rw [htJacobian_htP2_det hΔ.ge huA huC, hΔ, Real.sqrt_zero, mul_zero, zero_div]
  have htr_eq : J.trace = Q * htH1 A Q / (htH1 A Q + 2 * A) - S := by
    dsimp [J]; rw [htJacobian_htP2_trace hΔ.ge huA huC, hΔ, Real.sqrt_zero]; ring
  have htr_iff : J.trace = 0 ↔ S = Q * htH1 A Q / (htH1 A Q + 2 * A) := by
    rw [htr_eq, sub_eq_zero, eq_comm]
  refine ⟨hdet0, htr_iff, fun hS_eq ↦ ⟨?_, ?_⟩⟩
  · have htr0 : J.trace = 0 := htr_iff.mpr hS_eq
    have h01_neg : J 0 1 < 0 := by
      change htJacobian A C Q S (htP2 A C Q) 0 1 < 0
      rw [htP2_def, htJacobian_coexistence_zero_one]
      exact div_neg_of_neg_of_pos (by nlinarith) (by linarith)
    have h10_pos : 0 < J 1 0 := by
      change 0 < htJacobian A C Q S (htP2 A C Q) 1 0
      rw [htP2_def, htJacobian_coexistence_one_zero (by linarith)]
      exact hS
    intro (hJ0 : J = 0)
    have : J 0 1 * J 1 0 = 0 := by rw [hJ0]; simp
    nlinarith [mul_neg_of_neg_of_pos h01_neg h10_pos, htr0]
  · have htr0 : J.trace = 0 := htr_iff.mpr hS_eq
    have hch : J ^ 2 = J.trace • J - J.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;>
        ring
    rw [hch, htr0, hdet0, zero_smul, zero_smul, sub_zero]

/-- **Hopf bifurcation curve characterization at `S = htHopfThreshold A C Q`**: when `0 < A, C`,
`0 < Δ`, `0 < u₂`, and `0 < S = htHopfThreshold A C Q`, the Jacobian
`J = htJacobian A C Q S (htP2 A C Q)` has `J.trace = 0`, `0 < J.det`, purely imaginary conjugate
eigenvalues `±i √(J.det)`, and nonzero eigenvalue real-part crossing speed
`d/ds (trace(J(s)) / 2)|_{s = S} = -1 / 2`. -/
theorem htHopfCurve_characterization
    (hA : 0 < A) (hC : 0 < C) (hΔ : 0 < htDelta A C Q) (hu2 : 0 < htU2 A C Q)
    (hHopf : 0 < htHopfThreshold A C Q) (hS : S = htHopfThreshold A C Q) :
    let J := htJacobian A C Q S (htP2 A C Q)
    J.trace = 0 ∧ 0 < J.det ∧
      (∀ μ : ℂ, (J.map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = Complex.I * Real.sqrt J.det ∨ μ = -Complex.I * Real.sqrt J.det) ∧
      deriv (fun s : ℝ ↦ (htJacobian A C Q s (htP2 A C Q)).trace / 2) S = -1 / 2 := by
  intro J
  have huA : -A < htU2 A C Q := by linarith
  have huC : -C < htU2 A C Q := by linarith
  have hS_pos : 0 < S := hS ▸ hHopf
  have htr0 : J.trace = 0 := by
    dsimp [J]; rw [htJacobian_htP2_trace hΔ.le huA huC, ← htHopfThreshold_def, hS, sub_self]
  have hdet_pos : 0 < J.det := htJacobian_htP2_det_pos hA hC hS_pos hΔ hu2
  refine ⟨htr0, hdet_pos, fun μ ↦ ?_, ?_⟩
  · rw [isPlanarCharRoot_iff_charpoly, isPlanarCharRoot_iff, ← Matrix.trace_fin_two,
      ← Matrix.det_fin_two, htr0, Complex.ofReal_zero, zero_mul, sub_zero]
    have hprod : (Complex.I * (Real.sqrt J.det : ℂ)) * (-Complex.I * (Real.sqrt J.det : ℂ)) =
        (J.det : ℂ) := by
      calc (Complex.I * (Real.sqrt J.det : ℂ)) * (-Complex.I * (Real.sqrt J.det : ℂ))
        _ = -(Complex.I ^ 2) * ((Real.sqrt J.det : ℂ) ^ 2) := by ring
        _ = (J.det : ℂ) := by
            rw [Complex.I_sq, neg_neg, one_mul, ← Complex.ofReal_pow, Real.sq_sqrt hdet_pos.le]
    rw [show μ ^ 2 + (J.det : ℂ) =
        (μ - Complex.I * Real.sqrt J.det) * (μ - (-Complex.I * Real.sqrt J.det)) by
      rw [← hprod]; ring, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  · have hfun : (fun s : ℝ ↦ (htJacobian A C Q s (htP2 A C Q)).trace / 2) =
        fun s : ℝ ↦ (htHopfThreshold A C Q - s) / 2 := by
      funext s
      rw [htJacobian_htP2_trace hΔ.le huA huC, ← htHopfThreshold_def]
    rw [hfun]
    exact ((((hasDerivAt_const S (htHopfThreshold A C Q)).sub (hasDerivAt_id S)).div_const
      2).congr_deriv (by ring)).deriv

private lemma htPredator_pos_of_pos_init
    (hA : 0 < A) (hC : 0 < C) {z₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : IsGlobalForwardODESol (htVectorField A C Q S) univ z₀ x)
    (hz₀1 : 0 ≤ z₀.1) (hz₀2 : 0 < z₀.2) :
    (∀ t ≥ 0, x t ∈ htFirstQuadrant) ∧ (∀ t ≥ 0, 0 < (x t).2) := by
  have hquad : ∀ t ≥ 0, x t ∈ htFirstQuadrant := fun t ht ↦
    isPositivelyInvariant_htVectorField_htFirstQuadrant hA hC x
      (by rwa [hx.apply_zero]) (by rw [hx.apply_zero]; exact ⟨hz₀1, hz₀2.le⟩) t ht
  have hv_pos : ∀ t ≥ 0, 0 < (x t).2 := fun t ht ↦ by
    let g : ℝ → ℝ := fun s ↦ htPredatorPerCapita C S (x s)
    have hg_cont : ContinuousOn g (Ici 0) := by
      refine continuousOn_const.mul (continuousOn_const.sub ?_)
      exact (continuous_snd.comp_continuousOn hx.continuousOn).div
        ((continuous_fst.comp_continuousOn hx.continuousOn).add continuousOn_const)
        fun s hs ↦ by linarith [(hquad s hs).1]
    have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici
      hg_cont (P := fun s ↦ (x s).2) (fun s hs ↦ by
        have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
          (hx.hasDerivWithinAt hs)
        exact hd.congr_deriv (by
          simp [g, htVectorField_snd, htPredatorReaction_def, smul_eq_mul, mul_comm]))
      self_mem_Ici ht
    rw [hx.apply_zero, smul_eq_mul] at hsol
    rw [hsol]; exact mul_pos (Real.exp_pos _) hz₀2
  exact ⟨hquad, hv_pos⟩

private lemma tendsto_predatorOnly_of_prey_tendsto_zero
    (hC : 0 < C) (hS : 0 < S) {z₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : IsGlobalForwardODESol (htVectorField A C Q S) univ z₀ x)
    (hquad : ∀ t ≥ 0, x t ∈ htFirstQuadrant) (hv_pos : ∀ t ≥ 0, 0 < (x t).2)
    (hu_lim : Tendsto (fun t ↦ (x t).1) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 (0, C)) := by
  let w : ℝ → ℝ := fun t ↦ ((x t).2)⁻¹
  have hw_cont : ContinuousOn w (Ici 0) :=
    (continuous_snd.comp_continuousOn hx.continuousOn).inv₀ fun t ht ↦ (hv_pos t ht).ne'
  have hw_deriv : ∀ t ∈ Ici 0,
      HasDerivWithinAt w (S / ((x t).1 + C) - S * w t) (Ici t) t := fun t ht ↦ by
    have hv_ne : (x t).2 ≠ 0 := (hv_pos t ht).ne'
    have huC_ne : (x t).1 + C ≠ 0 := by linarith [(hquad t ht).1]
    have hd : HasDerivWithinAt (fun r ↦ (x r).2) (htPredatorReaction C S (x t)) (Ici t) t := by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', htVectorField_snd] using
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
          (hx.hasDerivWithinAt_Ici ht)
    refine (hd.inv hv_ne).congr_deriv ?_
    rw [htPredatorReaction_def, htPredatorPerCapita_def]
    dsimp [w]; field_simp [hv_ne, huC_ne]; ring
  have hw_up : ∀ t ≥ 0, w t - C⁻¹ ≤ (w 0 - C⁻¹) * Real.exp (-S * t) := fun t ht ↦ by
    have h := le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := fun s ↦ w s - C⁻¹) (lam := S)
      (hw_cont.sub continuousOn_const) (fun s hs ↦ (hw_deriv s hs).sub_const C⁻¹)
      (fun s hs ↦ by
        have hdiv : S / ((x s).1 + C) ≤ S * C⁻¹ := by
          rw [← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left hS.le hC (by linarith [(hquad s hs).1])
        linarith) ht
    simpa only [sub_zero] using h
  have hexp_shift : ∀ (M r a : ℝ), 0 < r →
      Tendsto (fun t : ℝ ↦ M * Real.exp (-r * (t - a))) atTop (𝓝 0) := fun M r a hr ↦ by
    have harg : Tendsto (fun t : ℝ ↦ r * (t - a)) atTop atTop :=
      ((tendsto_atTop_add_const_right atTop (-a) tendsto_id).const_mul_atTop hr).congr
        fun t ↦ by dsimp only [id]; ring
    simpa only [Function.comp_def, mul_zero, neg_mul] using
      tendsto_const_nhds.mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp harg)
  have hexp0 : Tendsto (fun t : ℝ ↦ (w 0 - C⁻¹) * Real.exp (-S * t)) atTop (𝓝 0) := by
    simpa only [sub_zero] using hexp_shift (w 0 - C⁻¹) S 0 hS
  have hw_lim : Tendsto w atTop (𝓝 C⁻¹) := by
    rw [Metric.tendsto_nhds]; intro r hr
    let ε : ℝ := (r / 4) * C ^ 2; have hε_pos : 0 < ε := by positivity
    obtain ⟨T₂, hT₂_u⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (hu_lim.eventually (Iio_mem_nhds hε_pos))).exists_forall_of_atTop
    have hT₂0 : 0 ≤ T₂ := (hT₂_u T₂ le_rfl).1
    have hw_lo : ∀ t ≥ T₂, (C + ε)⁻¹ - w t ≤
        ((C + ε)⁻¹ - w T₂) * Real.exp (-S * (t - T₂)) := fun t ht ↦ by
      refine le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := fun s ↦ (C + ε)⁻¹ - w s)
        (V' := fun s ↦ S * w s - S / ((x s).1 + C)) (lam := S)
        ((continuousOn_const.sub hw_cont).mono fun _ hs ↦ hT₂0.trans hs)
        (fun s hs ↦ ((hasDerivWithinAt_const s (Ici s) (C + ε)⁻¹).sub
          (hw_deriv s (hT₂0.trans hs))).congr_deriv (by ring))
        (fun s hs ↦ ?_) ht
      have hu_lt : (x s).1 < ε := (hT₂_u s hs).2
      have huC_pos : 0 < (x s).1 + C := by linarith [(hquad s (hT₂0.trans hs)).1]
      have hdiv_ge : S * (C + ε)⁻¹ ≤ S / ((x s).1 + C) := by
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left hS.le huC_pos (by linarith)
      linarith
    have hCε_gap : C⁻¹ - (C + ε)⁻¹ < r / 2 := by
      have hCε_pos : 0 < C + ε := by linarith
      calc C⁻¹ - (C + ε)⁻¹ = ε / (C * (C + ε)) := by field_simp [hC.ne', hCε_pos.ne']; ring
        _ ≤ ε / (C * C) := div_le_div_of_nonneg_left hε_pos.le (mul_pos hC hC) (by nlinarith)
        _ = r / 4 := by dsimp [ε]; field_simp [hC.ne']
        _ < r / 2 := by linarith
    filter_upwards [eventually_ge_atTop T₂, hexp0.eventually (Iio_mem_nhds hr),
      (hexp_shift ((C + ε)⁻¹ - w T₂) S T₂ hS).eventually (Iio_mem_nhds (half_pos hr))]
      with t ht hup_small hlo_small
    rw [Real.dist_eq, abs_lt]
    refine ⟨?_, by linarith [hw_up t (hT₂0.trans ht),
      show (w 0 - C⁻¹) * Real.exp (-S * t) < r from hup_small]⟩
    linarith [(hw_lo t ht).trans_lt hlo_small]
  have hv_lim : Tendsto (fun t ↦ (x t).2) atTop (𝓝 C) := by
    simpa only [Function.comp_def, w, inv_inv] using
      (continuousAt_inv₀ (inv_ne_zero hC.ne')).tendsto.comp hw_lim
  exact hu_lim.prodMk_nhds hv_lim

/-- **Full Region IV / Row 5 global extinction to `(0, C)`**: when `0 < A, C, Q, S` and
`(htH2 A C Q < 0 ∧ htH1 A Q ≤ 0) ∨ htDelta A C Q < 0` (covering the entire parameter region with
no positive coexistence equilibria), `H₂ < 0`, no equilibrium exists in `htPosQuadrant`, and every
global forward trajectory starting in `{z | 0 ≤ z.1 ∧ 0 < z.2}` converges to `(0, C)` as
`t → +∞`. -/
theorem tendsto_predatorOnly_of_no_coexistence
    (hA : 0 < A) (hC : 0 < C) (hQ : 0 < Q) (hS : 0 < S)
    (hreg : (htH2 A C Q < 0 ∧ htH1 A Q ≤ 0) ∨ htDelta A C Q < 0) :
    htH2 A C Q < 0 ∧
      (∀ z ∈ htPosQuadrant, htVectorField A C Q S z ≠ 0) ∧
      ∀ {z₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ},
        IsGlobalForwardODESol (htVectorField A C Q S) univ z₀ x →
        0 ≤ z₀.1 → 0 < z₀.2 → Tendsto x atTop (𝓝 (0, C)) := by
  have hH2_neg : htH2 A C Q < 0 := by
    rcases hreg with ⟨hH2, _⟩ | hΔ
    · exact hH2
    · rw [htDelta_def] at hΔ; nlinarith [sq_nonneg (htH1 A Q)]
  have hpar : (0 < htH1 A Q ∧ htH2 A C Q < 0 ∧ htDelta A C Q < 0) ∨
      (htH1 A Q ≤ 0 ∧ htH2 A C Q ≤ 0) := by
    rcases le_or_gt (htH1 A Q) 0 with hle | hgt
    · exact Or.inr ⟨hle, hH2_neg.le⟩
    · refine Or.inl ⟨hgt, hH2_neg, ?_⟩
      rcases hreg with ⟨_, hle⟩ | hΔ
      · exact False.elim (not_le_of_gt hgt hle)
      · exact hΔ
  refine ⟨hH2_neg, (htTable1_row5_no_pos_equilibrium hA hC hQ hS hpar).1, ?_⟩
  intro z₀ x hx hz₀1 hz₀2
  obtain ⟨hquad, hv_pos⟩ := htPredator_pos_of_pos_init hA hC hx hz₀1 hz₀2
  obtain ⟨m, hm_pos, hm_ge⟩ : ∃ m > 0, ∀ u ≥ 0, m ≤ Q * (u + C) - (1 - u) * (u + A) := by
    rcases hreg with ⟨hH2, hH1⟩ | hΔ
    · refine ⟨-htH2 A C Q, neg_pos.mpr hH2, fun u hu ↦ ?_⟩
      have hid : Q * (u + C) - (1 - u) * (u + A) = u ^ 2 - htH1 A Q * u - htH2 A C Q := by
        rw [htH1_def, htH2_def]; ring
      nlinarith [sq_nonneg u, mul_nonneg (neg_nonneg.mpr hH1) hu]
    · refine ⟨-htDelta A C Q / 4, by linarith, fun u _ ↦ ?_⟩
      have hid : Q * (u + C) - (1 - u) * (u + A) =
          (u - htH1 A Q / 2) ^ 2 - htDelta A C Q / 4 := by
        rw [htDelta_def, htH1_def, htH2_def]; ring
      nlinarith [sq_nonneg (u - htH1 A Q / 2)]
  obtain ⟨T₀, hT₀⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (eventually_mem_thickened_htAttractingBox hA hC hQ hS ⟨hz₀1, hz₀2.le⟩ hx
      zero_lt_one)).exists_forall_of_atTop
  have hT₀0 : 0 ≤ T₀ := (hT₀ T₀ le_rfl).1
  let δ : ℝ := m / (2 * Q)
  have hδ_pos : 0 < δ := by positivity
  have hQδ : Q * δ = m / 2 := by dsimp [δ]; field_simp [hQ.ne']
  let μ : ℝ := (m / 2) / (2 + A)
  have hμ_pos : 0 < μ := by positivity
  let w : ℝ → ℝ := fun t ↦ (x t).2 - (x t).1 - (C - δ)
  have hu_decay_step : ∀ t ≥ T₀, 0 ≤ w t → htPreyReaction A Q (x t) ≤ -μ * (x t).1 := by
    intro t ht hw_nn
    obtain ⟨_, hu0, hu_le2, _, _⟩ := hT₀ t ht
    have huA_pos : 0 < (x t).1 + A := by linarith
    have hm_t : m ≤ Q * ((x t).1 + C) - (1 - (x t).1) * ((x t).1 + A) := hm_ge (x t).1 hu0
    have hQv : Q * ((x t).1 + C - δ) ≤ Q * (x t).2 :=
      mul_le_mul_of_nonneg_left (by dsimp [w] at hw_nn; linarith) hQ.le
    have hnum_neg : ((x t).1 + A) * (1 - (x t).1) - Q * (x t).2 ≤ -(m / 2) := by
      rw [mul_sub, hQδ] at hQv; linarith
    have hpc_le : htPreyPerCapita A Q (x t) ≤ -μ := by
      rw [htPreyPerCapita_def,
        show (1 - (x t).1) - Q * (x t).2 / ((x t).1 + A) =
          (((x t).1 + A) * (1 - (x t).1) - Q * (x t).2) / ((x t).1 + A) by
            field_simp [huA_pos.ne']]
      calc (((x t).1 + A) * (1 - (x t).1) - Q * (x t).2) / ((x t).1 + A)
        _ ≤ (-(m / 2)) / ((x t).1 + A) := div_le_div_of_nonneg_right hnum_neg huA_pos.le
        _ = -((m / 2) / ((x t).1 + A)) := by ring
        _ ≤ -μ := neg_le_neg (div_le_div_of_nonneg_left (by positivity) huA_pos (by linarith))
    rw [htPreyReaction_def]; nlinarith
  have hT₁_ex : ∃ T₁ ≥ T₀, 0 ≤ w T₁ := by
    by_contra hneg; push Not at hneg
    have hv_mono : MonotoneOn (fun s ↦ (x s).2) (Ici T₀) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T₀)
        ((continuous_snd.comp_continuousOn hx.continuousOn).mono fun _ hs ↦ hT₀0.trans hs)
        (f' := fun s ↦ htPredatorReaction C S (x s)) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Ici] at hs
        have hs_gt : 0 < s := hT₀0.trans_lt hs
        exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
          (hx.hasDerivAt hs_gt)).hasDerivWithinAt
      · have hs0 : 0 ≤ s := hT₀0.trans (interior_subset hs)
        have hws := hneg s (interior_subset hs)
        have hdiff : δ < (x s).1 + C - (x s).2 := by dsimp [w] at hws; linarith
        have huC_pos : 0 < (x s).1 + C := by linarith [(hquad s hs0).1]
        rw [htPredatorReaction_def, htPredatorPerCapita_def,
          show (x s).2 * (S * (1 - (x s).2 / ((x s).1 + C))) =
            S * (x s).2 * ((x s).1 + C - (x s).2) / ((x s).1 + C) by
              field_simp [huC_pos.ne']]
        exact div_nonneg (mul_nonneg (mul_nonneg hS.le (hv_pos s hs0).le) (by linarith))
          huC_pos.le
    let K₀ : ℝ := S * (x T₀).2 * δ / (2 + C)
    have hK₀_pos : 0 < K₀ := div_pos (mul_pos (mul_pos hS (hv_pos T₀ hT₀0)) hδ_pos) (by positivity)
    have hv_drift : MonotoneOn (fun s ↦ (x s).2 - K₀ * s) (Ici T₀) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T₀)
        (((continuous_snd.comp_continuousOn hx.continuousOn).mono
          fun _ hs ↦ hT₀0.trans hs).sub (continuousOn_const.mul continuousOn_id))
        (f' := fun s ↦ htPredatorReaction C S (x s) - K₀) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · have hs_gt : 0 < s := hT₀0.trans_lt (by rw [interior_Ici] at hs; exact hs)
        have hd1 : HasDerivWithinAt (fun r ↦ (x r).2) (htPredatorReaction C S (x s))
            (interior (Ici T₀)) s :=
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
            (hx.hasDerivAt hs_gt)).hasDerivWithinAt
        have hd2 : HasDerivWithinAt (fun r : ℝ ↦ K₀ * r) K₀ (interior (Ici T₀)) s :=
          ((hasDerivAt_id s).const_mul K₀).congr_deriv (mul_one K₀) |>.hasDerivWithinAt
        exact hd1.sub hd2
      · have hs_ge : T₀ ≤ s := interior_subset hs
        obtain ⟨hs0, hu0, hu_le2, _, _⟩ := hT₀ s hs_ge
        have hws := hneg s hs_ge
        have hdiff : δ ≤ (x s).1 + C - (x s).2 := by dsimp [w] at hws; linarith
        have huC_pos : 0 < (x s).1 + C := by linarith
        have hv_ge_T₀ : (x T₀).2 ≤ (x s).2 := hv_mono le_rfl hs_ge hs_ge
        have hlow : K₀ ≤ S * (x s).2 * ((x s).1 + C - (x s).2) / ((x s).1 + C) := by
          calc K₀ = S * (x T₀).2 * δ / (2 + C) := rfl
            _ ≤ S * (x s).2 * δ / (2 + C) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hv_ge_T₀ hS.le) hδ_pos.le) (by positivity)
            _ ≤ S * (x s).2 * δ / ((x s).1 + C) :=
                div_le_div_of_nonneg_left
                  (mul_nonneg (mul_nonneg hS.le (hv_pos s hs0).le) hδ_pos.le)
                  huC_pos (by linarith)
            _ ≤ S * (x s).2 * ((x s).1 + C - (x s).2) / ((x s).1 + C) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hdiff
                    (mul_nonneg hS.le (hv_pos s hs0).le)) huC_pos.le
        rw [htPredatorReaction_def, htPredatorPerCapita_def,
          show (x s).2 * (S * (1 - (x s).2 / ((x s).1 + C))) =
            S * (x s).2 * ((x s).1 + C - (x s).2) / ((x s).1 + C) by
              field_simp [huC_pos.ne']]
        linarith
    let Tbig : ℝ := T₀ + (2 + C) / K₀ + 1
    have hTbig_ge : T₀ ≤ Tbig := by
      have hpos : 0 < (2 + C) / K₀ + 1 := by positivity
      dsimp [Tbig]; linarith
    have hmono_big := hv_drift (mem_Ici.mpr le_rfl) (mem_Ici.mpr hTbig_ge) hTbig_ge
    have hv_big : 2 + C < (x Tbig).2 := by
      have hKmul : K₀ * (Tbig - T₀) = (2 + C) + K₀ := by
        dsimp [Tbig]; field_simp [hK₀_pos.ne']; ring
      have hvT0_pos : 0 < (x T₀).2 := hv_pos T₀ hT₀0
      linarith
    obtain ⟨_, _, _, _, hv_le2C⟩ := hT₀ Tbig hTbig_ge
    linarith
  obtain ⟨T₁, hT₁_ge, hw_T₁⟩ := hT₁_ex
  have hT₁0 : 0 ≤ T₁ := hT₀0.trans hT₁_ge
  have hw_nonneg : ∀ t ≥ T₁, 0 ≤ w t := fun t ht ↦ by
    by_contra hwt_neg; push Not at hwt_neg
    have hT₁_lt_t : T₁ < t := lt_of_le_of_ne ht fun hEq ↦ by rw [← hEq] at hwt_neg; linarith
    let B : Set ℝ := {s ∈ Icc T₁ t | 0 ≤ w s}
    have hw_cont_Icc : ContinuousOn w (Icc T₁ t) :=
      ((continuous_snd.comp_continuousOn hx.continuousOn).sub
        (continuous_fst.comp_continuousOn hx.continuousOn) |>.sub
          continuousOn_const).mono fun s hs ↦ hT₁0.trans hs.1
    have hB_closed : IsClosed B := by
      rw [show B = Icc T₁ t ∩ w ⁻¹' Ici 0 by rfl]
      exact hw_cont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hB_ne : B.Nonempty := ⟨T₁, ⟨le_rfl, hT₁_lt_t.le⟩, hw_T₁⟩
    have hB_bdd : BddAbove B := ⟨t, fun _ hs ↦ hs.1.2⟩
    have ht_star_mem : sSup B ∈ B := hB_closed.csSup_mem hB_ne hB_bdd
    set t_star : ℝ := sSup B
    have ht_star_lt : t_star < t := lt_of_le_of_ne ht_star_mem.1.2 fun hEq ↦ by
      have : 0 ≤ w t := hEq ▸ ht_star_mem.2; linarith
    have hw_neg_after : ∀ r ∈ Ioc t_star t, w r < 0 := fun r hr ↦ by
      by_contra hwr_nn; push Not at hwr_nn
      have hr_mem : r ∈ B := ⟨⟨ht_star_mem.1.1.trans hr.1.le, hr.2⟩, hwr_nn⟩
      exact not_le_of_gt hr.1 (le_csSup hB_bdd hr_mem)
    have hw_t_star_le : w t_star ≤ 0 := by
      have hc := (hw_cont_Icc.continuousWithinAt ht_star_mem.1).mono
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht_star_mem.1.1))
      have : (𝓝[Ioc t_star t] t_star).NeBot := by
        rw [nhdsWithin_Ioc_eq_nhdsGT ht_star_lt]; infer_instance
      exact le_of_tendsto hc (eventually_nhdsWithin_of_forall fun r hr ↦ (hw_neg_after r hr).le)
    have hw_t_star_eq : w t_star = 0 := le_antisymm hw_t_star_le ht_star_mem.2
    have ht_star_ge_T₀ : T₀ ≤ t_star := hT₁_ge.trans ht_star_mem.1.1
    have ht_star_0 : 0 ≤ t_star := hT₀0.trans ht_star_ge_T₀
    let d : ℝ := htPredatorReaction C S (x t_star) - htPreyReaction A Q (x t_star)
    have hd_pos : 0 < d := by
      have hv_ts : 0 < (x t_star).2 := hv_pos t_star ht_star_0
      have huC_ts : 0 < (x t_star).1 + C := by linarith [(hquad t_star ht_star_0).1]
      have hv_eq : (x t_star).2 = (x t_star).1 + C - δ := by dsimp [w] at hw_t_star_eq; linarith
      have hpred_pos : 0 < htPredatorReaction C S (x t_star) := by
        rw [htPredatorReaction_def, htPredatorPerCapita_def,
          show (x t_star).2 * (S * (1 - (x t_star).2 / ((x t_star).1 + C))) =
            S * (x t_star).2 * ((x t_star).1 + C - (x t_star).2) / ((x t_star).1 + C) by
              field_simp [huC_ts.ne'],
          show (x t_star).1 + C - (x t_star).2 = δ by linarith]
        positivity
      have hprey_le : htPreyReaction A Q (x t_star) ≤ 0 := by
        have hstep := hu_decay_step t_star ht_star_ge_T₀ ht_star_mem.2
        have h1 : -μ * (x t_star).1 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ_pos.le) (hquad t_star ht_star_0).1
        linarith
      dsimp [d]; linarith
    have hw_deriv_right : HasDerivWithinAt w d (Ioi t_star) t_star := by
      have hd_sol := hx.hasDerivWithinAt_Ici ht_star_0
      have hd_snd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t_star hd_sol
      have hd_fst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t_star hd_sol
      exact ((hd_snd.sub hd_fst).sub_const (C - δ)).mono Ioi_subset_Ici_self
    have hslope_pos : ∀ᶠ r in 𝓝[>] t_star, 0 < slope w t_star r := by
      have htend := (hasDerivWithinAt_iff_tendsto_slope.mp hw_deriv_right).eventually
        (Ioi_mem_nhds hd_pos)
      rwa [Set.sdiff_singleton_eq_self (notMem_Ioi.mpr le_rfl)] at htend
    obtain ⟨r, hr_slope, hr_Ioo⟩ := (hslope_pos.and (Ioo_mem_nhdsGT ht_star_lt)).exists
    have hwr_pos : 0 < w r := by
      rw [slope_def_field, hw_t_star_eq, sub_zero] at hr_slope
      exact (div_pos_iff_of_pos_right (sub_pos.mpr hr_Ioo.1)).mp hr_slope
    exact not_lt_of_gt hwr_pos (hw_neg_after r ⟨hr_Ioo.1, hr_Ioo.2.le⟩)
  have hu_decay : ∀ t ≥ T₁, (x t).1 ≤ (x T₁).1 * Real.exp (-μ * (t - T₁)) := fun t ht ↦
    le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := fun s ↦ (x s).1) (lam := μ)
      ((continuous_fst.comp_continuousOn hx.continuousOn).mono fun _ hs ↦ hT₁0.trans hs)
      (fun s hs ↦ by
        simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', htVectorField_fst] using
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
            (hx.hasDerivWithinAt_Ici (hT₁0.trans hs)))
      (fun s hs ↦ hu_decay_step s (hT₁_ge.trans hs) (hw_nonneg s hs)) ht
  have hexp_u : Tendsto (fun t : ℝ ↦ (x T₁).1 * Real.exp (-μ * (t - T₁))) atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ ↦ μ * (t - T₁)) atTop atTop :=
      ((tendsto_atTop_add_const_right atTop (-T₁) tendsto_id).const_mul_atTop hμ_pos).congr
        fun t ↦ by dsimp only [id]; ring
    simpa only [Function.comp_def, mul_zero, neg_mul] using
      tendsto_const_nhds.mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp harg)
  have hu_lim : Tendsto (fun t ↦ (x t).1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_u
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hquad t ht).1)
      (by filter_upwards [eventually_ge_atTop T₁] with t ht; exact hu_decay t ht)
  exact tendsto_predatorOnly_of_prey_tendsto_zero hC hS hx hquad hv_pos hu_lim

/-- **Region IV (`Δ < 0`) global extinction to `(0, C)`**: when `0 < A, C, Q, S` and
`htDelta A C Q < 0`, `H₂ < 0`, no equilibrium exists in `htPosQuadrant`, and every global forward
trajectory starting in `{z | 0 ≤ z.1 ∧ 0 < z.2}` converges to `(0, C)` as `t → +∞`. -/
theorem tendsto_predatorOnly_of_htDelta_neg
    (hA : 0 < A) (hC : 0 < C) (hQ : 0 < Q) (hS : 0 < S) (hΔ : htDelta A C Q < 0) :
    htH2 A C Q < 0 ∧
      (∀ z ∈ htPosQuadrant, htVectorField A C Q S z ≠ 0) ∧
      ∀ {z₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ},
        IsGlobalForwardODESol (htVectorField A C Q S) univ z₀ x →
        0 ≤ z₀.1 → 0 < z₀.2 → Tendsto x atTop (𝓝 (0, C)) :=
  tendsto_predatorOnly_of_no_coexistence hA hC hQ hS (Or.inr hΔ)

/-- **Global extinction to `(0, C)` under strong predation (`(1 + A) ^ 2 < 4 * Q * C`)**: when
`0 < A, C, Q, S` and `(1 + A) ^ 2 < 4 * Q * C`, one has `H₂ < 0`, `0 ≤ H₁ → Δ < 0`, no equilibrium
exists in `htPosQuadrant`, and every global forward trajectory starting in
`{z | 0 ≤ z.1 ∧ 0 < z.2}` converges to the predator-only equilibrium `(0, C)` as `t → +∞`. -/
theorem tendsto_predatorOnly_of_strong_predation
    (hA : 0 < A) (hC : 0 < C) (hQ : 0 < Q) (hS : 0 < S) (hstrong : (1 + A) ^ 2 < 4 * Q * C) :
    htH2 A C Q < 0 ∧ (0 ≤ htH1 A Q → htDelta A C Q < 0) ∧
      (∀ z ∈ htPosQuadrant, htVectorField A C Q S z ≠ 0) ∧
      ∀ {z₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ},
        IsGlobalForwardODESol (htVectorField A C Q S) univ z₀ x →
        0 ≤ z₀.1 → 0 < z₀.2 → Tendsto x atTop (𝓝 (0, C)) := by
  have hH2_neg : htH2 A C Q < 0 := by
    rw [htH2_def]; nlinarith [sq_nonneg (1 - A)]
  have hΔ_of_H1 : 0 ≤ htH1 A Q → htDelta A C Q < 0 := fun hH1 ↦ by
    have hsq_lt : (htH1 A Q) ^ 2 < (1 - A) ^ 2 := by
      rw [htH1_def] at hH1 ⊢; nlinarith
    rw [htDelta_def, htH2_def]; linarith [show (1 - A) ^ 2 + 4 * A = (1 + A) ^ 2 by ring]
  have hreg : (htH2 A C Q < 0 ∧ htH1 A Q ≤ 0) ∨ htDelta A C Q < 0 := by
    rcases le_or_gt (htH1 A Q) 0 with hle | hgt
    · exact Or.inl ⟨hH2_neg, hle⟩
    · exact Or.inr (hΔ_of_H1 hgt.le)
  obtain ⟨_, hno, hconv⟩ := tendsto_predatorOnly_of_no_coexistence hA hC hQ hS hreg
  exact ⟨hH2_neg, hΔ_of_H1, hno, hconv⟩

/-- **Global asymptotic stability of `(0, C)` on `{z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 < z.2}`** across the
entire coexistence-free regime `(H₂ < 0 ∧ H₁ ≤ 0) ∨ Δ < 0`. -/
theorem isGloballyAsymptoticallyStableIn_predatorOnly_of_no_coexistence
    (hA : 0 < A) (hC : 0 < C) (hQ : 0 < Q) (hS : 0 < S)
    (hreg : (htH2 A C Q < 0 ∧ htH1 A Q ≤ 0) ∨ htDelta A C Q < 0) :
    IsGloballyAsymptoticallyStableIn (htVectorField A C Q S)
      {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 < z.2} (0, C) := by
  obtain ⟨hH2, _, hconv⟩ := tendsto_predatorOnly_of_no_coexistence hA hC hQ hS hreg
  have hstab := (isLocallyAsymptoticallyStable_htVectorField_predatorOnly_of_htH2_neg
    hA hC hS hH2).isLyapunovStable
  exact ⟨⟨le_rfl, hC⟩, hstab, fun x hx hz₀ ↦
    hconv (by rwa [hx.apply_zero]) hz₀.1 hz₀.2⟩

/-- **Sharpness of `0 < z₀.2` in Region IV (`Δ < 0`)**: at `(A, C, Q, S) = (3 / 20, 1, 1 / 2, 1)`,
all standing positivity hypotheses and `Δ < 0` hold, yet the global forward solution initiated at
`(1 / 2, 0) ∈ htFirstQuadrant` (`z₀.2 = 0`) remains on `{v = 0}` and converges to `(1, 0) ≠ (0, C)`.
-/
theorem htRegionIV_predatorZero_tendsto_preyOnly :
    let A : ℝ := 3 / 20; let C : ℝ := 1; let Q : ℝ := 1 / 2; let S : ℝ := 1
    0 < A ∧ A < 1 ∧ 0 < C ∧ 0 < Q ∧ 0 < S ∧ htDelta A C Q < 0 ∧
      ((1 / 2 : ℝ), (0 : ℝ)) ∈ htFirstQuadrant ∧
      ∃ x : ℝ → ℝ × ℝ, IsGlobalForwardODESol (htVectorField A C Q S) univ (1 / 2, 0) x ∧
        Tendsto x atTop (𝓝 (1, 0)) ∧ ((1, 0) : ℝ × ℝ) ≠ (0, C) := by
  intro A C Q S
  have hA : 0 < A := by norm_num [A]
  have hC : 0 < C := by norm_num [C]
  have hQ : 0 < Q := by norm_num [Q]
  have hS : 0 < S := by norm_num [S]
  have hz₀ : ((1 / 2 : ℝ), (0 : ℝ)) ∈ htFirstQuadrant := ⟨by norm_num, le_rfl⟩
  obtain ⟨x, hx, _, _⟩ :=
    existsUnique_globalForwardODESol_htVectorField (A := A) (C := C) (Q := Q) (S := S)
      hA hC hQ hS hz₀
  have hv0 : ∀ t ≥ 0, (x t).2 = 0 := fun t ht ↦
    (isPositivelyInvariant_htVectorField_predatorZero hA hC x (by rwa [hx.apply_zero])
      ⟨by rw [hx.apply_zero]; norm_num, by simp [hx.apply_zero]⟩ t ht).2
  have hlog := eq_logistic_of_hasDerivWithinAt (N := fun t ↦ (x t).1) zero_lt_one zero_lt_one
    (by rw [hx.apply_zero]; norm_num) fun t ht ↦ by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', htVectorField_fst,
        htPreyReaction_def, htPreyPerCapita_def, hv0 t ht, mul_zero, zero_div, sub_zero, one_mul,
        div_one] using
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hx.hasDerivWithinAt ht)
  have hv_lim : Tendsto (fun t ↦ (x t).2) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hv0 t ht).symm)
  refine ⟨hA, by norm_num [A], hC, hQ, hS, by norm_num [htDelta_def, htH1_def, htH2_def, A, C, Q],
    hz₀, x, hx, hlog.2.2.prodMk_nhds hv_lim, fun h ↦ ?_⟩
  have hfst := congrArg Prod.fst h
  norm_num at hfst

end BifurcationsAndExtinction

/-! ### 4. Alternative-Food Removal (`C = 0`) Comparison and Non-Vacuity Witnesses -/

noncomputable section AlternativeFoodComparison

/-- **Boundary singularity of `htPredatorPerCapita` at `u = 0` when `C = 0`**: in contrast to
smoothness across `u = 0` for `0 < C`, removing the alternative food source (`C = 0`) causes
`|htPredatorPerCapita 0 S (u, v)| → +∞` as `u → 0⁺` for every `0 < S` and `v ≠ 0`. -/
theorem tendsto_abs_htPredatorPerCapita_zero_atTop {S v : ℝ} (hS : 0 < S) (hv : v ≠ 0) :
    Tendsto (fun u : ℝ ↦ |htPredatorPerCapita 0 S (u, v)|) (𝓝[>] 0) atTop := by
  have hSv_pos : 0 < |S * v| := abs_pos.mpr (mul_ne_zero hS.ne' hv)
  have hlow_lim : Tendsto (fun u : ℝ ↦ |S * v| * u⁻¹ + (-|S|)) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_right (𝓝[>] 0) (-|S|)
      (tendsto_inv_nhdsGT_zero.const_mul_atTop hSv_pos)
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hlow_lim
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  rw [htPredatorPerCapita_mk, add_zero,
    show S * (1 - v / u) = S - S * v * u⁻¹ by ring]
  have htri : |S * v * u⁻¹| - |S| ≤ |S - S * v * u⁻¹| := by
    rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub (S * v * u⁻¹) S
  rw [abs_mul, abs_of_pos (inv_pos.mpr hu)] at htri
  linarith

/-- **Unique positive coexistence equilibrium when `C = 0`**: for `0 < A, Q, S`, removing the
alternative food source yields `0 < Δ`, `htP2 A 0 Q ∈ htPosQuadrant`, `(htP2 A 0 Q).1 < 1`,
and `htP2 A 0 Q` is the unique equilibrium of `htVectorField A 0 Q S` in `htPosQuadrant`. -/
theorem htCZero_unique_pos_equilibrium {A Q S : ℝ} (hA : 0 < A) (hQ : 0 < Q) (hS : 0 < S) :
    0 < htDelta A 0 Q ∧ htP2 A 0 Q ∈ htPosQuadrant ∧ (htP2 A 0 Q).1 < 1 ∧
      ∀ z ∈ htPosQuadrant, htVectorField A 0 Q S z = 0 ↔ z = htP2 A 0 Q := by
  have hH2_pos : 0 < htH2 A 0 Q := by rw [htH2_def, zero_mul, sub_zero]; exact hA
  obtain ⟨hΔ, hu1_neg, hu2_pos⟩ := htU1_neg_and_htU2_pos_of_htH2_pos hH2_pos
  have hP2_pos : htP2 A 0 Q ∈ htPosQuadrant := by
    rw [htP2_def, add_zero]; exact ⟨hu2_pos, hu2_pos⟩
  have hu2_lt1 : (htP2 A 0 Q).1 < 1 := by
    rw [htP2_fst]
    have hroot := (htCoexistence_quad_eq_zero_iff A 0 Q (htU2 A 0 Q)).mpr ⟨hΔ.le, Or.inr rfl⟩
    have hpoly := htCoexistence_poly_eq A 0 Q (htU2 A 0 Q)
    rw [hroot, neg_zero, add_zero] at hpoly
    have hprod : 0 < (htU2 A 0 Q + A) * (1 - htU2 A 0 Q) := by linarith [mul_pos hQ hu2_pos]
    linarith [(mul_pos_iff_of_pos_left (by linarith : 0 < htU2 A 0 Q + A)).mp hprod]
  refine ⟨hΔ, hP2_pos, hu2_lt1, fun z hz ↦ ?_⟩
  obtain ⟨hz1, hz2⟩ := mem_htPosQuadrant_iff.mp hz
  have huA_ne : z.1 + A ≠ 0 := by linarith
  have hu0_ne : z.1 + 0 ≠ 0 := by linarith
  refine ⟨fun hf0 ↦ ?_, fun hEq ↦ ?_⟩
  · have h1 := (htPreyReaction_eq_zero_iff huA_ne hQ.ne').mp (congrArg Prod.fst hf0)
    have h2 := (htPredatorReaction_eq_zero_iff hu0_ne hS.ne').mp (congrArg Prod.snd hf0)
    have huv : z.2 = (z.1 + A) * (1 - z.1) / Q := h1.resolve_left hz1.ne'
    have hvu : z.2 = z.1 := by simpa only [add_zero] using h2.resolve_left hz2.ne'
    have hq : Q * (z.1 + 0) = (z.1 + A) * (1 - z.1) := by
      calc Q * (z.1 + 0) = Q * z.2 := by rw [add_zero, hvu]
        _ = (z.1 + A) * (1 - z.1) := by rw [huv, mul_div_cancel₀ _ hQ.ne']
    obtain ⟨_, hroot1 | hroot2⟩ := (htCoexistence_quad_eq_zero_iff A 0 Q z.1).mp
      (by linarith [htCoexistence_poly_eq A 0 Q z.1])
    · linarith [hroot1]
    · exact Prod.ext hroot2 (by rw [htP2_snd, add_zero, hvu, hroot2])
  · rw [hEq]
    exact htVectorField_htP2_eq_zero hΔ.le (by linarith) (by linarith)

/-- **Joint intended-domain non-vacuity witnesses** on concrete biological parameters:
1. At `(A, C, Q) = (3/20, 7/20, 1/2)`, `htHopfThreshold A C Q = 7 / 32`, `htP2` is locally
   asymptotically stable for `S = 1 / 4`, undergoes Hopf criticality at `S = 7 / 32`, and fails
   Lyapunov stability for `S = 1 / 8`.
2. At `(A, C, Q, S) = (3/20, 1, 1/2, 1)`, strong predation `(1 + A) ^ 2 < 4 * Q * C` holds with
   `Δ < 0` and global extinction to `(0, 1)`. -/
theorem htCoexistence_regime_witnesses :
    (htHopfThreshold (3 / 20) (7 / 20) (1 / 2) = 7 / 32 ∧
      IsLocallyAsymptoticallyStable (htVectorField (3 / 20) (7 / 20) (1 / 2) (1 / 4))
        (htP2 (3 / 20) (7 / 20) (1 / 2)) ∧
      (htJacobian (3 / 20) (7 / 20) (1 / 2) (7 / 32)
        (htP2 (3 / 20) (7 / 20) (1 / 2))).trace = 0 ∧
      ¬ IsLyapunovStable (htVectorField (3 / 20) (7 / 20) (1 / 2) (1 / 8))
        (htP2 (3 / 20) (7 / 20) (1 / 2))) ∧
    (htDelta (3 / 20) 1 (1 / 2) < 0 ∧
      ∀ z₀ x, IsGlobalForwardODESol (htVectorField (3 / 20) 1 (1 / 2) 1) univ z₀ x →
        0 ≤ z₀.1 → 0 < z₀.2 → Tendsto x atTop (𝓝 (0, 1))) := by
  have hsqrt : Real.sqrt (htDelta (3 / 20) (7 / 20) (1 / 2)) = 3 / 20 := by
    rw [show htDelta (3 / 20) (7 / 20) (1 / 2) = (3 / 20 : ℝ) ^ 2 by
      norm_num [htDelta_def, htH1_def, htH2_def], Real.sqrt_sq (by norm_num)]
  have hHopf : htHopfThreshold (3 / 20) (7 / 20) (1 / 2) = 7 / 32 := by
    rw [htHopfThreshold_def, hsqrt]; norm_num [htH1_def]
  have hΔ : 0 < htDelta (3 / 20) (7 / 20) (1 / 2) := by
    norm_num [htDelta_def, htH1_def, htH2_def]
  have hu2 : 0 < htU2 (3 / 20) (7 / 20) (1 / 2) := by
    rw [htU2_def, hsqrt]; norm_num [htH1_def]
  have hrow1a_stab := (htTable1_row1a (A := 3 / 20) (C := 7 / 20) (Q := 1 / 2) (S := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [htH1_def]) (by norm_num [htH2_def]) hΔ).2.2.1 (by rw [hHopf]; norm_num)
  have hrow1a_unstab := (htTable1_row1a (A := 3 / 20) (C := 7 / 20) (Q := 1 / 2) (S := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [htH1_def]) (by norm_num [htH2_def]) hΔ).2.2.2 (by rw [hHopf]; norm_num)
  have hhopf_tr := (htHopfCurve_characterization (A := 3 / 20) (C := 7 / 20) (Q := 1 / 2)
    (S := 7 / 32) (by norm_num) (by norm_num) hΔ hu2 (by rw [hHopf]; norm_num) hHopf.symm).1
  have hstrong := tendsto_predatorOnly_of_strong_predation (A := 3 / 20) (C := 1) (Q := 1 / 2)
    (S := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨hHopf, hrow1a_stab, hhopf_tr, hrow1a_unstab⟩,
    ⟨hstrong.2.1 (by norm_num [htH1_def]), fun _ _ hx h1 h2 ↦ hstrong.2.2.2 hx h1 h2⟩⟩

end AlternativeFoodComparison

end Papers.arxiv_1912_08102

end

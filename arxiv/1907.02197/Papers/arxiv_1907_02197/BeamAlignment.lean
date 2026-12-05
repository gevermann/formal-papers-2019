module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orikumhi Igbafe, Jeongwan Kang, Henk
   Wymeersch, Sunwoo Kim, "Location-aware Beam Alignment for mmWave Communications",
   arXiv:1907.02197 (v1), https://arxiv.org/abs/1907.02197. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_02197.LocationGeometry
public import Papers.arxiv_1907_02197.SystemModel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Coordinated Location-Aware Beam Alignment and Reduced Codebook Search

This module formalizes Section III.B.1 (`eq:Fv_j`–`eq:Fu_j`, Proposition 1, and Remark 1) of
Igbafe, Kang, Wymeersch, and Kim, "Location-aware Beam Alignment for mmWave Communications"
(`arXiv:1907.02197v1`). Search window design, alternating alignment, and effective rate
(`paperSearchWindow`, `searchWindow`, `bestBeamInWindow`, `downlinkRate_le_alternating_window`,
`effectiveRate`, `exhaustiveAlignmentSlots`) live in
`Papers/arxiv_1907_02197/SearchWindow.lean`.

## Main declarations

- `Papers.arxiv_1907_02197.closestBeamIdx`, `Papers.arxiv_1907_02197.closestBeam`:
  nearest-beam codebook selectors `f_BS(φ)` and `f_UE(θ)` minimizing squared Euclidean error.
- `Papers.arxiv_1907_02197.paperCodebookIdxSubset`,
  `Papers.arxiv_1907_02197.paperCodebookSubset`,
  `Papers.arxiv_1907_02197.trueCodebookIdxSubset`,
  `Papers.arxiv_1907_02197.trueCodebookSubset`: location-uncertainty codebook subsets using
  `paperAngleMargin` and `trueAngleMargin = arcsin (r / d)`.
- `Papers.arxiv_1907_02197.reducedMaxRateOf`,
  `Papers.arxiv_1907_02197.paperReducedMaxRate`,
  `Papers.arxiv_1907_02197.paperLiteralReducedMaxRate`,
  `Papers.arxiv_1907_02197.trueReducedMaxRate`: reduced-search maximum achievable rates.
- `Papers.arxiv_1907_02197.prop1_standing_hypotheses_inhabited`,
  `Papers.arxiv_1907_02197.prop1_disproof`,
  `Papers.arxiv_1907_02197.prop1_literal_disproof`,
  `Papers.arxiv_1907_02197.prop1_repaired_angle_still_false`,
  `Papers.arxiv_1907_02197.singlePath_rate_recovery`,
  `Papers.arxiv_1907_02197.singlePath_grid_rate_recovery`: standing-hypothesis non-vacuity
  witness, refutation and irreparability proof of Proposition 1, and positive single-path
  rate recovery results.
- `Papers.arxiv_1907_02197.paperCodebookSubset_card_mono_radius`,
  `Papers.arxiv_1907_02197.trueCodebookSubset_card_mono_radius`,
  `Papers.arxiv_1907_02197.trueCodebookIdxSubset_zero_card_le_one`,
  `Papers.arxiv_1907_02197.eventually_trueCodebookIdxSubset_eq_zero`: Remark 1 radius
  monotonicity and vanishing-error limit lemmas.

## Source correspondence

- `mainSingleColumn.tex` (`arXiv:1907.02197v1`), Section III.B:
  - Eqs. `(19)`–`(20)` (`eq:Fv_j`, `eq:Fu_j`, `mainSingleColumn.tex:977-982`) and
    `(28)`–`(29)` (`eq:v_j`, `eq:u_m`, `1154, 1161`): `closestBeamIdx`, `closestBeam`,
    `closestBeam_codebookAngle`.
  - Proposition 1 (Eqs. `(21)`–`(25)`, `optimalmaxrate`, `eq:BBS`, `eq:BUE`, `transmitter subset`,
    `mainSingleColumn.tex:984-1004`): `paperCodebookSubset`, `paperReducedMaxRate`,
    `paperLiteralReducedMaxRate`, `prop1_standing_hypotheses_inhabited`, `prop1_disproof`,
    `prop1_literal_disproof`, `prop1_repaired_angle_still_false`, `singlePath_rate_recovery`,
    `singlePath_grid_rate_recovery`.
  - Remark 1 (`mainSingleColumn.tex:1076-1081`): `paperCodebookSubset_card_mono_radius`,
    `trueCodebookSubset_card_mono_radius`, `trueCodebookIdxSubset_zero_card_le_one`,
    `eventually_trueCodebookIdxSubset_eq_zero`.
  - Eqs. `(26)`–`(27)`, `(30)`–`(33)`, Remark 2, and Eq. `(34)` are formalized in
    `Papers/arxiv_1907_02197/SearchWindow.lean`.

## Formalization notes

- **Proposition 1 (`optimalmaxrate`, Eqs. `(21)`–`(25)`, `mainSingleColumn.tex:984-1004`)**:
  Proposition 1 does not hold in general under all standing hypotheses. Besides the
  `paperAngleMargin` underestimation proven in `LocationGeometry.lean` and the literal Cartesian
  product order `B_BS^m × B_UE^m` in `(21)`, even after replacing `paperAngleMargin` with the
  exact `trueAngleMargin = arcsin (r / d)` and ordering the search over `B_UE^m × B_BS^m`, the
  optimal grid angle nearest the true angle can still lie outside the angular uncertainty cone
  (`prop1_repaired_angle_still_false`). A `11 × 11` single-path witness (`N_t = N_r = 11`,
  `M = 1`, `l_UE = (11, 9)`, `l_hat = (10, 11)`, `r = 5 / 2`) inhabits all standing hypotheses
  strictly (`prop1_standing_hypotheses_inhabited`).
- See `Papers/arxiv_1907_02197/SearchWindow.lean` for the search window `(26)`–`(27)` boundary
  discrepancies (`paperSearchWindow_even_tie_empty`, `paperSearchWindow_even_center_card`) and
  sharp repair (`searchWindow`).
-/

public section

open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_1907_02197

noncomputable section

/-! ### Closest Beam Selectors -/

private lemma closestBeamMinimizers_nonempty (N : ℕ) (hN : 1 ≤ N) (θ : ℝ) :
    (@Finset.filter (Fin N) (fun k ↦
      ‖codebook N k - steeringVec N θ‖ ^ 2 =
        Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
          fun j ↦ ‖codebook N j - steeringVec N θ‖ ^ 2)
      (Classical.decPred _) Finset.univ).Nonempty := by
  classical
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf'
    (⟨⟨0, hN⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin N)).Nonempty)
    fun j ↦ ‖codebook N j - steeringVec N θ‖ ^ 2
  exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀.symm⟩⟩

/-- Canonical index in `Fin N` minimizing squared Euclidean distance from `codebook N k` to
`steeringVec N θ`, breaking ties by selecting the smallest index. -/
def closestBeamIdx (N : ℕ) (hN : 1 ≤ N) (θ : ℝ) : Fin N :=
  (@Finset.filter (Fin N) (fun k ↦
      ‖codebook N k - steeringVec N θ‖ ^ 2 =
        Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
          fun j ↦ ‖codebook N j - steeringVec N θ‖ ^ 2)
      (Classical.decPred _) Finset.univ).min' (closestBeamMinimizers_nonempty N hN θ)

/-- Definitional formula for `closestBeamIdx`. -/
lemma closestBeamIdx_def (N : ℕ) (hN : 1 ≤ N) (θ : ℝ) :
    closestBeamIdx N hN θ =
      (@Finset.filter (Fin N) (fun k ↦
          ‖codebook N k - steeringVec N θ‖ ^ 2 =
            Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
              fun j ↦ ‖codebook N j - steeringVec N θ‖ ^ 2)
          (Classical.decPred _) Finset.univ).min' (by
        classical
        obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf'
          (⟨⟨0, hN⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin N)).Nonempty)
          fun j ↦ ‖codebook N j - steeringVec N θ‖ ^ 2
        exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀.symm⟩⟩) := by
  rfl

/-- `closestBeamIdx` achieves the minimum squared distance across all codebook vectors. -/
theorem norm_sq_closestBeamIdx_sub_le (N : ℕ) (hN : 1 ≤ N) (θ : ℝ) (k : Fin N) :
    ‖codebook N (closestBeamIdx N hN θ) - steeringVec N θ‖ ^ 2 ≤
      ‖codebook N k - steeringVec N θ‖ ^ 2 := by
  have hmem := Finset.min'_mem _ (closestBeamMinimizers_nonempty N hN θ)
  rw [Finset.mem_filter] at hmem
  have hmin :
      ‖codebook N (closestBeamIdx N hN θ) - steeringVec N θ‖ ^ 2 =
        Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
          fun j ↦ ‖codebook N j - steeringVec N θ‖ ^ 2 := hmem.2
  rw [hmin]
  exact Finset.inf'_le _ (Finset.mem_univ k)

/-- Tie-breaking property: `closestBeamIdx` is at most any index achieving at most its error. -/
theorem closestBeamIdx_le_of_norm_sq_le (N : ℕ) (hN : 1 ≤ N) (θ : ℝ) {k : Fin N}
    (hk : ‖codebook N k - steeringVec N θ‖ ^ 2 ≤
      ‖codebook N (closestBeamIdx N hN θ) - steeringVec N θ‖ ^ 2) :
    closestBeamIdx N hN θ ≤ k := by
  have hle := norm_sq_closestBeamIdx_sub_le N hN θ k
  have hmem := Finset.min'_mem _ (closestBeamMinimizers_nonempty N hN θ)
  rw [Finset.mem_filter] at hmem
  have hmin :
      ‖codebook N (closestBeamIdx N hN θ) - steeringVec N θ‖ ^ 2 =
        Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
          fun j ↦ ‖codebook N j - steeringVec N θ‖ ^ 2 := hmem.2
  have heq : ‖codebook N k - steeringVec N θ‖ ^ 2 =
      Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
        fun j ↦ ‖codebook N j - steeringVec N θ‖ ^ 2 := by linarith
  exact Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, heq⟩)

/-- Closest beam vector in `codebook N` to the steering vector `steeringVec N θ`. -/
def closestBeam (N : ℕ) (hN : 1 ≤ N) (θ : ℝ) : EuclideanSpace ℂ (Fin N) :=
  codebook N (closestBeamIdx N hN θ)

/-- Definitional formula for `closestBeam`. -/
lemma closestBeam_def (N : ℕ) (hN : 1 ≤ N) (θ : ℝ) :
    closestBeam N hN θ = codebook N (closestBeamIdx N hN θ) := by rfl

/-- Entrywise evaluation of `closestBeam`. -/
@[simp]
theorem closestBeam_apply (N : ℕ) (hN : 1 ≤ N) (θ : ℝ) (i : Fin N) :
    (closestBeam N hN θ).ofLp i =
      ((Real.sqrt N : ℝ)⁻¹ : ℂ) *
        Complex.exp
          (-Complex.I * (Real.pi : ℂ) * (i : ℂ) *
            (Real.cos (codebookAngle N (closestBeamIdx N hN θ)) : ℂ)) := by
  simp [closestBeam_def]

/-- `closestBeam` always lies in the range of `codebook N`. -/
theorem closestBeam_mem_range (N : ℕ) (hN : 1 ≤ N) (θ : ℝ) :
    ∃ k : Fin N, closestBeam N hN θ = codebook N k :=
  ⟨closestBeamIdx N hN θ, rfl⟩

/-- `closestBeam` minimizes squared distance to `steeringVec N θ` over `codebook N`. -/
theorem norm_sq_closestBeam_sub_le (N : ℕ) (hN : 1 ≤ N) (θ : ℝ) (k : Fin N) :
    ‖closestBeam N hN θ - steeringVec N θ‖ ^ 2 ≤
      ‖codebook N k - steeringVec N θ‖ ^ 2 :=
  norm_sq_closestBeamIdx_sub_le N hN θ k

/-- Evaluating `closestBeam` at any codebook grid angle `codebookAngle N k` recovers
`codebook N k` exactly, even at endfire angles where distinct indices share a steering vector. -/
theorem closestBeam_codebookAngle (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    closestBeam N hN (codebookAngle N k) = codebook N k := by
  have hle := norm_sq_closestBeam_sub_le N hN (codebookAngle N k) k
  rw [← codebook_def, sub_self, norm_zero, zero_pow (by norm_num)] at hle
  have hzero : ‖closestBeam N hN (codebookAngle N k) - codebook N k‖ = 0 := by
    nlinarith [norm_nonneg (closestBeam N hN (codebookAngle N k) - codebook N k)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-! ### Location-Uncertainty Codebook Subsets and Reduced Max Rates -/

/-- Set of codebook indices whose grid angles lie within the paper's angular interval
`[angleHat - paperAngleMargin d r angleHat, angleHat + paperAngleMargin d r angleHat]`. -/
def paperCodebookIdxSubset (N : ℕ) (angleHat d r : ℝ) : Finset (Fin N) :=
  @Finset.filter (Fin N) (fun k ↦
    codebookAngle N k ∈
      Set.Icc (angleHat - paperAngleMargin d r angleHat)
        (angleHat + paperAngleMargin d r angleHat))
    (Classical.decPred _) Finset.univ

/-- Definitional formula for `paperCodebookIdxSubset`. -/
lemma paperCodebookIdxSubset_def (N : ℕ) (angleHat d r : ℝ) :
    paperCodebookIdxSubset N angleHat d r =
      @Finset.filter (Fin N) (fun k ↦
        codebookAngle N k ∈
          Set.Icc (angleHat - paperAngleMargin d r angleHat)
            (angleHat + paperAngleMargin d r angleHat))
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `paperCodebookIdxSubset`. -/
@[simp]
theorem mem_paperCodebookIdxSubset (N : ℕ) (angleHat d r : ℝ) (k : Fin N) :
    k ∈ paperCodebookIdxSubset N angleHat d r ↔
      angleHat - paperAngleMargin d r angleHat ≤ codebookAngle N k ∧
        codebookAngle N k ≤ angleHat + paperAngleMargin d r angleHat := by
  classical
  simp [paperCodebookIdxSubset_def]

/-- Codebook beam subset constructed by applying `closestBeam` over
`paperCodebookIdxSubset`. -/
def paperCodebookSubset (N : ℕ) (hN : 1 ≤ N) (angleHat d r : ℝ) :
    Finset (EuclideanSpace ℂ (Fin N)) :=
  (paperCodebookIdxSubset N angleHat d r).image fun k ↦ closestBeam N hN (codebookAngle N k)

/-- Definitional formula for `paperCodebookSubset`. -/
lemma paperCodebookSubset_def (N : ℕ) (hN : 1 ≤ N) (angleHat d r : ℝ) :
    paperCodebookSubset N hN angleHat d r =
      (paperCodebookIdxSubset N angleHat d r).image
        fun k ↦ closestBeam N hN (codebookAngle N k) := by rfl

/-- `paperCodebookSubset` equals the direct image of `paperCodebookIdxSubset` under
`codebook N`. -/
theorem paperCodebookSubset_eq_image_codebook (N : ℕ) (hN : 1 ≤ N) (angleHat d r : ℝ) :
    paperCodebookSubset N hN angleHat d r =
      (paperCodebookIdxSubset N angleHat d r).image (codebook N) := by
  rw [paperCodebookSubset_def]
  refine Finset.image_congr fun k _ ↦ closestBeam_codebookAngle N hN k

/-- Membership characterization for `paperCodebookSubset`. -/
@[simp]
theorem mem_paperCodebookSubset (N : ℕ) (hN : 1 ≤ N) (angleHat d r : ℝ)
    (v : EuclideanSpace ℂ (Fin N)) :
    v ∈ paperCodebookSubset N hN angleHat d r ↔
      ∃ k : Fin N,
        (angleHat - paperAngleMargin d r angleHat ≤ codebookAngle N k ∧
          codebookAngle N k ≤ angleHat + paperAngleMargin d r angleHat) ∧
          codebook N k = v := by
  rw [paperCodebookSubset_eq_image_codebook, Finset.mem_image]
  simp

/-- Set of codebook indices whose grid angles lie within the true tangent-cone interval
`[angleHat - trueAngleMargin d r, angleHat + trueAngleMargin d r]`. -/
def trueCodebookIdxSubset (N : ℕ) (angleHat d r : ℝ) : Finset (Fin N) :=
  @Finset.filter (Fin N) (fun k ↦
    codebookAngle N k ∈
      Set.Icc (angleHat - trueAngleMargin d r) (angleHat + trueAngleMargin d r))
    (Classical.decPred _) Finset.univ

/-- Definitional formula for `trueCodebookIdxSubset`. -/
lemma trueCodebookIdxSubset_def (N : ℕ) (angleHat d r : ℝ) :
    trueCodebookIdxSubset N angleHat d r =
      @Finset.filter (Fin N) (fun k ↦
        codebookAngle N k ∈
          Set.Icc (angleHat - trueAngleMargin d r) (angleHat + trueAngleMargin d r))
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `trueCodebookIdxSubset`. -/
@[simp]
theorem mem_trueCodebookIdxSubset (N : ℕ) (angleHat d r : ℝ) (k : Fin N) :
    k ∈ trueCodebookIdxSubset N angleHat d r ↔
      angleHat - trueAngleMargin d r ≤ codebookAngle N k ∧
        codebookAngle N k ≤ angleHat + trueAngleMargin d r := by
  classical
  simp [trueCodebookIdxSubset_def]

/-- Codebook beam subset constructed by applying `closestBeam` over `trueCodebookIdxSubset`. -/
def trueCodebookSubset (N : ℕ) (hN : 1 ≤ N) (angleHat d r : ℝ) :
    Finset (EuclideanSpace ℂ (Fin N)) :=
  (trueCodebookIdxSubset N angleHat d r).image fun k ↦ closestBeam N hN (codebookAngle N k)

/-- Definitional formula for `trueCodebookSubset`. -/
lemma trueCodebookSubset_def (N : ℕ) (hN : 1 ≤ N) (angleHat d r : ℝ) :
    trueCodebookSubset N hN angleHat d r =
      (trueCodebookIdxSubset N angleHat d r).image
        fun k ↦ closestBeam N hN (codebookAngle N k) := by rfl

/-- `trueCodebookSubset` equals the direct image of `trueCodebookIdxSubset` under
`codebook N`. -/
theorem trueCodebookSubset_eq_image_codebook (N : ℕ) (hN : 1 ≤ N) (angleHat d r : ℝ) :
    trueCodebookSubset N hN angleHat d r =
      (trueCodebookIdxSubset N angleHat d r).image (codebook N) := by
  rw [trueCodebookSubset_def]
  refine Finset.image_congr fun k _ ↦ closestBeam_codebookAngle N hN k

/-- Membership characterization for `trueCodebookSubset`. -/
@[simp]
theorem mem_trueCodebookSubset (N : ℕ) (hN : 1 ≤ N) (angleHat d r : ℝ)
    (v : EuclideanSpace ℂ (Fin N)) :
    v ∈ trueCodebookSubset N hN angleHat d r ↔
      ∃ k : Fin N,
        (angleHat - trueAngleMargin d r ≤ codebookAngle N k ∧
          codebookAngle N k ≤ angleHat + trueAngleMargin d r) ∧
          codebook N k = v := by
  rw [trueCodebookSubset_eq_image_codebook, Finset.mem_image]
  simp

/-- Because `paperAngleMargin d r angleHat ≤ trueAngleMargin d r` for `0 ≤ r < d` and
`angleHat ∈ [0, π / 2)`, `paperCodebookIdxSubset` is contained in `trueCodebookIdxSubset`. -/
theorem paperCodebookIdxSubset_subset_trueCodebookIdxSubset (N : ℕ) {angleHat d r : ℝ}
    (hr0 : 0 ≤ r) (hrd : r < d) (hφ : angleHat ∈ Set.Ico 0 (Real.pi / 2)) :
    paperCodebookIdxSubset N angleHat d r ⊆ trueCodebookIdxSubset N angleHat d r := by
  intro k hk
  rw [mem_paperCodebookIdxSubset] at hk
  rw [mem_trueCodebookIdxSubset]
  have hm : paperAngleMargin d r angleHat ≤ trueAngleMargin d r := by
    obtain rfl | hr := hr0.eq_or_lt
    · have hφ_ioo : angleHat ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
      rw [paperAngleMargin_zero_radius (hr0.trans_lt hrd) hφ_ioo, trueAngleMargin_zero]
    · exact (paperAngleMargin_lt_trueAngleMargin hr hrd hφ).le
  exact ⟨by linarith [hk.1], by linarith [hk.2]⟩

/-- At `r = 0`, `paperCodebookIdxSubset` and `trueCodebookIdxSubset` coincide for `0 < d` and
`angleHat ∈ (-π / 2, π / 2)`. -/
theorem paperCodebookIdxSubset_zero_eq_trueCodebookIdxSubset (N : ℕ) {angleHat d : ℝ}
    (hd : 0 < d) (hφ : angleHat ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    paperCodebookIdxSubset N angleHat d 0 = trueCodebookIdxSubset N angleHat d 0 := by
  ext k
  simp [paperAngleMargin_zero_radius hd hφ]

/-- `paperCodebookSubset` is contained in `trueCodebookSubset` for `0 ≤ r < d` and
`angleHat ∈ [0, π / 2)`. -/
theorem paperCodebookSubset_subset_trueCodebookSubset (N : ℕ) (hN : 1 ≤ N) {angleHat d r : ℝ}
    (hr0 : 0 ≤ r) (hrd : r < d) (hφ : angleHat ∈ Set.Ico 0 (Real.pi / 2)) :
    paperCodebookSubset N hN angleHat d r ⊆ trueCodebookSubset N hN angleHat d r := by
  rw [paperCodebookSubset_eq_image_codebook, trueCodebookSubset_eq_image_codebook]
  exact Finset.image_subset_image
    (paperCodebookIdxSubset_subset_trueCodebookIdxSubset N hr0 hrd hφ)

/-- Maximum downlink rate achievable over per-path beam subsets `B_UE m` and `B_BS m`,
defaulting to `0` if the combined pair set is empty. -/
def reducedMaxRateOf {N_t N_r M : ℕ} (E_s σ_sq : ℝ) (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (B_UE : Fin M → Finset (EuclideanSpace ℂ (Fin N_r)))
    (B_BS : Fin M → Finset (EuclideanSpace ℂ (Fin N_t))) : ℝ :=
  let pairs := Finset.univ.biUnion fun m : Fin M ↦ B_UE m ×ˢ B_BS m
  if h : pairs.Nonempty then
    pairs.sup' h fun p ↦ downlinkRate E_s σ_sq H p.1 p.2
  else 0

/-- Definitional formula for `reducedMaxRateOf`. -/
lemma reducedMaxRateOf_def {N_t N_r M : ℕ} (E_s σ_sq : ℝ)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (B_UE : Fin M → Finset (EuclideanSpace ℂ (Fin N_r)))
    (B_BS : Fin M → Finset (EuclideanSpace ℂ (Fin N_t))) :
    reducedMaxRateOf E_s σ_sq H B_UE B_BS =
      let pairs := Finset.univ.biUnion fun m : Fin M ↦ B_UE m ×ˢ B_BS m
      if h : pairs.Nonempty then
        pairs.sup' h fun p ↦ downlinkRate E_s σ_sq H p.1 p.2
      else 0 := by rfl

/-- `reducedMaxRateOf` is nonnegative whenever `0 ≤ E_s` and `0 < σ_sq`. -/
theorem reducedMaxRateOf_nonneg {N_t N_r M : ℕ} {E_s σ_sq : ℝ} (hE : 0 ≤ E_s)
    (hσ : 0 < σ_sq) (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (B_UE : Fin M → Finset (EuclideanSpace ℂ (Fin N_r)))
    (B_BS : Fin M → Finset (EuclideanSpace ℂ (Fin N_t))) :
    0 ≤ reducedMaxRateOf E_s σ_sq H B_UE B_BS := by
  rw [reducedMaxRateOf_def]
  dsimp only
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact (downlinkRate_nonneg hE hσ H p.1 p.2).trans
      (Finset.le_sup' (fun q ↦ downlinkRate E_s σ_sq H q.1 q.2) hp)
  · exact le_rfl

/-- Every pair `(u, v) ∈ B_UE m ×ˢ B_BS m` achieves at most `reducedMaxRateOf`. -/
theorem downlinkRate_le_reducedMaxRateOf {N_t N_r M : ℕ} (E_s σ_sq : ℝ)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (B_UE : Fin M → Finset (EuclideanSpace ℂ (Fin N_r)))
    (B_BS : Fin M → Finset (EuclideanSpace ℂ (Fin N_t)))
    (m : Fin M) {u : EuclideanSpace ℂ (Fin N_r)} {v : EuclideanSpace ℂ (Fin N_t)}
    (hu : u ∈ B_UE m) (hv : v ∈ B_BS m) :
    downlinkRate E_s σ_sq H u v ≤ reducedMaxRateOf E_s σ_sq H B_UE B_BS := by
  rw [reducedMaxRateOf_def]
  dsimp only
  have hmem : (u, v) ∈ Finset.univ.biUnion fun m' : Fin M ↦ B_UE m' ×ˢ B_BS m' :=
    Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, Finset.mem_product.mpr ⟨hu, hv⟩⟩
  have hne : (Finset.univ.biUnion fun m' : Fin M ↦ B_UE m' ×ˢ B_BS m').Nonempty := ⟨(u, v), hmem⟩
  rw [dite_eq_left hne]
  exact Finset.le_sup' (fun p ↦ downlinkRate E_s σ_sq H p.1 p.2) hmem

/-- Upper bound for `reducedMaxRateOf` from a uniform rate bound on all candidate pairs. -/
theorem reducedMaxRateOf_le_of_forall {N_t N_r M : ℕ} (E_s σ_sq : ℝ)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (B_UE : Fin M → Finset (EuclideanSpace ℂ (Fin N_r)))
    (B_BS : Fin M → Finset (EuclideanSpace ℂ (Fin N_t)))
    {c : ℝ} (hc0 : 0 ≤ c)
    (hbound : ∀ m : Fin M, ∀ u ∈ B_UE m, ∀ v ∈ B_BS m, downlinkRate E_s σ_sq H u v ≤ c) :
    reducedMaxRateOf E_s σ_sq H B_UE B_BS ≤ c := by
  rw [reducedMaxRateOf_def]
  dsimp only
  split_ifs with h
  · refine Finset.sup'_le h _ fun p hp ↦ ?_
    obtain ⟨m, _, hpm⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hpm
    exact hbound m p.1 hu p.2 hv
  · exact hc0

/-- Monotonicity of `reducedMaxRateOf` with respect to subset inclusion. -/
theorem reducedMaxRateOf_mono {N_t N_r M : ℕ} {E_s σ_sq : ℝ} (hE : 0 ≤ E_s) (hσ : 0 < σ_sq)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    {B_UE₁ B_UE₂ : Fin M → Finset (EuclideanSpace ℂ (Fin N_r))}
    {B_BS₁ B_BS₂ : Fin M → Finset (EuclideanSpace ℂ (Fin N_t))}
    (hUE : ∀ m, B_UE₁ m ⊆ B_UE₂ m) (hBS : ∀ m, B_BS₁ m ⊆ B_BS₂ m) :
    reducedMaxRateOf E_s σ_sq H B_UE₁ B_BS₁ ≤ reducedMaxRateOf E_s σ_sq H B_UE₂ B_BS₂ := by
  refine reducedMaxRateOf_le_of_forall E_s σ_sq H B_UE₁ B_BS₁
    (reducedMaxRateOf_nonneg hE hσ H B_UE₂ B_BS₂) fun m u hu v hv ↦ ?_
  exact downlinkRate_le_reducedMaxRateOf E_s σ_sq H B_UE₂ B_BS₂ m (hUE m hu) (hBS m hv)

/-- Any reduced search over subsets of `codebook N_r` and `codebook N_t` cannot exceed
`exhaustiveMaxRate`. -/
theorem reducedMaxRateOf_le_exhaustiveMaxRate {N_t N_r M : ℕ} (hNt : 1 ≤ N_t) (hNr : 1 ≤ N_r)
    {E_s σ_sq : ℝ} (hE : 0 ≤ E_s) (hσ : 0 < σ_sq) (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (B_UE : Fin M → Finset (EuclideanSpace ℂ (Fin N_r)))
    (B_BS : Fin M → Finset (EuclideanSpace ℂ (Fin N_t)))
    (h_ue : ∀ m : Fin M, ∀ u ∈ B_UE m, ∃ j : Fin N_r, u = codebook N_r j)
    (h_bs : ∀ m : Fin M, ∀ v ∈ B_BS m, ∃ k : Fin N_t, v = codebook N_t k) :
    reducedMaxRateOf E_s σ_sq H B_UE B_BS ≤ exhaustiveMaxRate hNt hNr E_s σ_sq H := by
  have hexh_nn : 0 ≤ exhaustiveMaxRate hNt hNr E_s σ_sq H :=
    (downlinkRate_nonneg hE hσ H (codebook N_r ⟨0, hNr⟩) (codebook N_t ⟨0, hNt⟩)).trans
      (downlinkRate_le_exhaustiveMaxRate hNt hNr E_s σ_sq H ⟨0, hNr⟩ ⟨0, hNt⟩)
  refine reducedMaxRateOf_le_of_forall E_s σ_sq H B_UE B_BS hexh_nn fun m u hu v hv ↦ ?_
  obtain ⟨j, rfl⟩ := h_ue m u hu
  obtain ⟨k, rfl⟩ := h_bs m v hv
  exact downlinkRate_le_exhaustiveMaxRate hNt hNr E_s σ_sq H j k

/-- Reduced maximum rate using `paperCodebookSubset` with correctly ordered
`(u, v) ∈ B_UE × B_BS`. -/
def paperReducedMaxRate {N_t N_r M : ℕ} (hNt : 1 ≤ N_t) (hNr : 1 ≤ N_r) (E_s σ_sq : ℝ)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) (θ_hat d_UE r_UE φ_hat d_BS r_BS : Fin M → ℝ) : ℝ :=
  reducedMaxRateOf E_s σ_sq H
    (fun m ↦ paperCodebookSubset N_r hNr (θ_hat m) (d_UE m) (r_UE m))
    (fun m ↦ paperCodebookSubset N_t hNt (φ_hat m) (d_BS m) (r_BS m))

/-- Definitional formula for `paperReducedMaxRate`. -/
lemma paperReducedMaxRate_def {N_t N_r M : ℕ} (hNt : 1 ≤ N_t) (hNr : 1 ≤ N_r) (E_s σ_sq : ℝ)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) (θ_hat d_UE r_UE φ_hat d_BS r_BS : Fin M → ℝ) :
    paperReducedMaxRate hNt hNr E_s σ_sq H θ_hat d_UE r_UE φ_hat d_BS r_BS =
      reducedMaxRateOf E_s σ_sq H
        (fun m ↦ paperCodebookSubset N_r hNr (θ_hat m) (d_UE m) (r_UE m))
        (fun m ↦ paperCodebookSubset N_t hNt (φ_hat m) (d_BS m) (r_BS m)) := by rfl

/-- Literal reduced maximum rate matching the paper's `B_BS^m × B_UE^m` order
when `N_t = N_r`. -/
def paperLiteralReducedMaxRate {N M : ℕ} (hN : 1 ≤ N) (E_s σ_sq : ℝ)
    (H : Matrix (Fin N) (Fin N) ℂ) (φ_hat d_BS r_BS θ_hat d_UE r_UE : Fin M → ℝ) : ℝ :=
  reducedMaxRateOf E_s σ_sq H
    (fun m ↦ paperCodebookSubset N hN (φ_hat m) (d_BS m) (r_BS m))
    (fun m ↦ paperCodebookSubset N hN (θ_hat m) (d_UE m) (r_UE m))

/-- Definitional formula for `paperLiteralReducedMaxRate`. -/
lemma paperLiteralReducedMaxRate_def {N M : ℕ} (hN : 1 ≤ N) (E_s σ_sq : ℝ)
    (H : Matrix (Fin N) (Fin N) ℂ) (φ_hat d_BS r_BS θ_hat d_UE r_UE : Fin M → ℝ) :
    paperLiteralReducedMaxRate hN E_s σ_sq H φ_hat d_BS r_BS θ_hat d_UE r_UE =
      reducedMaxRateOf E_s σ_sq H
        (fun m ↦ paperCodebookSubset N hN (φ_hat m) (d_BS m) (r_BS m))
        (fun m ↦ paperCodebookSubset N hN (θ_hat m) (d_UE m) (r_UE m)) := by rfl

/-- Reduced maximum rate using `trueCodebookSubset` with `(u, v) ∈ B_UE × B_BS`. -/
def trueReducedMaxRate {N_t N_r M : ℕ} (hNt : 1 ≤ N_t) (hNr : 1 ≤ N_r) (E_s σ_sq : ℝ)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) (θ_hat d_UE r_UE φ_hat d_BS r_BS : Fin M → ℝ) : ℝ :=
  reducedMaxRateOf E_s σ_sq H
    (fun m ↦ trueCodebookSubset N_r hNr (θ_hat m) (d_UE m) (r_UE m))
    (fun m ↦ trueCodebookSubset N_t hNt (φ_hat m) (d_BS m) (r_BS m))

/-- Definitional formula for `trueReducedMaxRate`. -/
lemma trueReducedMaxRate_def {N_t N_r M : ℕ} (hNt : 1 ≤ N_t) (hNr : 1 ≤ N_r) (E_s σ_sq : ℝ)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) (θ_hat d_UE r_UE φ_hat d_BS r_BS : Fin M → ℝ) :
    trueReducedMaxRate hNt hNr E_s σ_sq H θ_hat d_UE r_UE φ_hat d_BS r_BS =
      reducedMaxRateOf E_s σ_sq H
        (fun m ↦ trueCodebookSubset N_r hNr (θ_hat m) (d_UE m) (r_UE m))
        (fun m ↦ trueCodebookSubset N_t hNt (φ_hat m) (d_BS m) (r_BS m)) := by rfl

/-- Under first-quadrant radial assumptions, `paperReducedMaxRate ≤ trueReducedMaxRate`. -/
theorem paperReducedMaxRate_le_trueReducedMaxRate {N_t N_r M : ℕ} (hNt : 1 ≤ N_t)
    (hNr : 1 ≤ N_r) {E_s σ_sq : ℝ} (hE : 0 ≤ E_s) (hσ : 0 < σ_sq)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) (θ_hat d_UE r_UE φ_hat d_BS r_BS : Fin M → ℝ)
    (hθ : ∀ m, θ_hat m ∈ Set.Ico 0 (Real.pi / 2))
    (hφ : ∀ m, φ_hat m ∈ Set.Ico 0 (Real.pi / 2))
    (hrUE0 : ∀ m, 0 ≤ r_UE m) (hrUEd : ∀ m, r_UE m < d_UE m)
    (hrBS0 : ∀ m, 0 ≤ r_BS m) (hrBSd : ∀ m, r_BS m < d_BS m) :
    paperReducedMaxRate hNt hNr E_s σ_sq H θ_hat d_UE r_UE φ_hat d_BS r_BS ≤
      trueReducedMaxRate hNt hNr E_s σ_sq H θ_hat d_UE r_UE φ_hat d_BS r_BS :=
  reducedMaxRateOf_mono hE hσ H
    (fun m ↦ paperCodebookSubset_subset_trueCodebookSubset N_r hNr (hrUE0 m) (hrUEd m) (hθ m))
    (fun m ↦ paperCodebookSubset_subset_trueCodebookSubset N_t hNt (hrBS0 m) (hrBSd m) (hφ m))

/-- `paperReducedMaxRate` never exceeds `exhaustiveMaxRate`. -/
theorem paperReducedMaxRate_le_exhaustiveMaxRate {N_t N_r M : ℕ} (hNt : 1 ≤ N_t)
    (hNr : 1 ≤ N_r) {E_s σ_sq : ℝ} (hE : 0 ≤ E_s) (hσ : 0 < σ_sq)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) (θ_hat d_UE r_UE φ_hat d_BS r_BS : Fin M → ℝ) :
    paperReducedMaxRate hNt hNr E_s σ_sq H θ_hat d_UE r_UE φ_hat d_BS r_BS ≤
      exhaustiveMaxRate hNt hNr E_s σ_sq H := by
  refine reducedMaxRateOf_le_exhaustiveMaxRate hNt hNr hE hσ H _ _ ?_ ?_
  · intro m u hu
    rw [mem_paperCodebookSubset] at hu
    obtain ⟨j, _, rfl⟩ := hu
    exact ⟨j, rfl⟩
  · intro m v hv
    rw [mem_paperCodebookSubset] at hv
    obtain ⟨k, _, rfl⟩ := hv
    exact ⟨k, rfl⟩

/-- `trueReducedMaxRate` never exceeds `exhaustiveMaxRate`. -/
theorem trueReducedMaxRate_le_exhaustiveMaxRate {N_t N_r M : ℕ} (hNt : 1 ≤ N_t)
    (hNr : 1 ≤ N_r) {E_s σ_sq : ℝ} (hE : 0 ≤ E_s) (hσ : 0 < σ_sq)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) (θ_hat d_UE r_UE φ_hat d_BS r_BS : Fin M → ℝ) :
    trueReducedMaxRate hNt hNr E_s σ_sq H θ_hat d_UE r_UE φ_hat d_BS r_BS ≤
      exhaustiveMaxRate hNt hNr E_s σ_sq H := by
  refine reducedMaxRateOf_le_exhaustiveMaxRate hNt hNr hE hσ H _ _ ?_ ?_
  · intro m u hu
    rw [mem_trueCodebookSubset] at hu
    obtain ⟨j, _, rfl⟩ := hu
    exact ⟨j, rfl⟩
  · intro m v hv
    rw [mem_trueCodebookSubset] at hv
    obtain ⟨k, _, rfl⟩ := hv
    exact ⟨k, rfl⟩

/-! ### Proposition 1 Refutation, Non-Vacuity, Irreparability, and Single-Path Recovery -/

private lemma witness_l_hat_dist :
    estDist 0 (WithLp.toLp 2 ![10, 11] : EuclideanSpace ℝ (Fin 2)) = Real.sqrt 221 := by
  rw [estDist_eq_sqrt]; congr 1; simp; norm_num

private lemma witness_l_UE_dist :
    estDist 0 (WithLp.toLp 2 ![11, 9] : EuclideanSpace ℝ (Fin 2)) = Real.sqrt 202 := by
  rw [estDist_eq_sqrt]; congr 1; simp; norm_num

private lemma witness_codebook11_1_cos_sin :
    Real.cos (codebookAngle 11 1) = 4 / 5 ∧ Real.sin (codebookAngle 11 1) = 3 / 5 := by
  have hc : Real.cos (codebookAngle 11 1) = 4 / 5 := by
    rw [cos_codebookAngle (by decide)]; norm_num
  have hm := codebookAngle_mem_Icc 11 1
  have hs : Real.sin (codebookAngle 11 1) = 3 / 5 := by
    rw [Real.sin_eq_sqrt_one_sub_cos_sq hm.1 hm.2, hc,
      show (1 : ℝ) - (4 / 5) ^ 2 = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨hc, hs⟩

private lemma witness_codebook11_2_cos_sin :
    Real.cos (codebookAngle 11 2) = 3 / 5 ∧ Real.sin (codebookAngle 11 2) = 4 / 5 := by
  have hc : Real.cos (codebookAngle 11 2) = 3 / 5 := by
    rw [cos_codebookAngle (by decide)]; norm_num
  have hm := codebookAngle_mem_Icc 11 2
  have hs : Real.sin (codebookAngle 11 2) = 4 / 5 := by
    rw [Real.sin_eq_sqrt_one_sub_cos_sq hm.1 hm.2, hc,
      show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨hc, hs⟩

private lemma witness_codebook11_3_cos_sin :
    Real.cos (codebookAngle 11 3) = 2 / 5 ∧
      Real.sin (codebookAngle 11 3) = Real.sqrt 21 / 5 := by
  have hc : Real.cos (codebookAngle 11 3) = 2 / 5 := by
    rw [cos_codebookAngle (by decide)]; norm_num
  have hm := codebookAngle_mem_Icc 11 3
  have hs : Real.sin (codebookAngle 11 3) = Real.sqrt 21 / 5 := by
    rw [Real.sin_eq_sqrt_one_sub_cos_sq hm.1 hm.2, hc,
      show (1 : ℝ) - (2 / 5) ^ 2 = 21 / 25 by norm_num, Real.sqrt_div (by norm_num),
      show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨hc, hs⟩

private lemma witness_angle_hat_eq :
    estAngle 0 (WithLp.toLp 2 ![10, 11] : EuclideanSpace ℝ (Fin 2)) =
      Real.arctan (11 / 10) := by
  rw [estAngle_eq_arctan_of_pos (by simp) (by simp)]; simp

private lemma witness_angle_hat_cos_sin :
    let l_hat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 11]
    Real.cos (estAngle 0 l_hat) = 10 / Real.sqrt 221 ∧
      Real.sin (estAngle 0 l_hat) = 11 / Real.sqrt 221 := by
  dsimp only
  have hy : (0 : EuclideanSpace ℝ (Fin 2)) 1 <
      (WithLp.toLp 2 ![10, 11] : EuclideanSpace ℝ (Fin 2)) 1 := by simp
  exact ⟨by rw [cos_estAngle_of_pos hy, witness_l_hat_dist]; simp,
    by rw [sin_estAngle_of_pos hy, witness_l_hat_dist]; simp⟩

private lemma witness_angle_true_cos_sin :
    let l_UE : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![11, 9]
    Real.cos (estAngle 0 l_UE) = 11 / Real.sqrt 202 ∧
      Real.sin (estAngle 0 l_UE) = 9 / Real.sqrt 202 := by
  dsimp only
  have hy : (0 : EuclideanSpace ℝ (Fin 2)) 1 <
      (WithLp.toLp 2 ![11, 9] : EuclideanSpace ℝ (Fin 2)) 1 := by simp
  exact ⟨by rw [cos_estAngle_of_pos hy, witness_l_UE_dist]; simp,
    by rw [sin_estAngle_of_pos hy, witness_l_UE_dist]; simp⟩

private lemma witness_trueCodebookIdxSubset_eq_singleton :
    let l_hat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 11]
    trueCodebookIdxSubset 11 (estAngle 0 l_hat) (estDist 0 l_hat) (5 / 2) = {2} ∧
      paperCodebookIdxSubset 11 (estAngle 0 l_hat) (estDist 0 l_hat) (5 / 2) = {2} := by
  dsimp only
  set l_hat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 11]
  set φ_hat := estAngle 0 l_hat
  set d := estDist 0 l_hat
  have hd : d = Real.sqrt 221 := witness_l_hat_dist
  have hd_pos : 0 < d := by rw [hd]; positivity
  have hrd : (5 / 2 : ℝ) < d := by rw [hd]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hφ_ioo : φ_hat ∈ Set.Ioo 0 (Real.pi / 2) :=
    estAngle_mem_Ioo_of_pos (by simp [l_hat]) (by simp [l_hat])
  have hφ_ico : φ_hat ∈ Set.Ico 0 (Real.pi / 2) := ⟨hφ_ioo.1.le, hφ_ioo.2⟩
  obtain ⟨hc1, _⟩ := witness_codebook11_1_cos_sin
  obtain ⟨hc2, hs2⟩ := witness_codebook11_2_cos_sin
  obtain ⟨hc3, _⟩ := witness_codebook11_3_cos_sin
  obtain ⟨hc_hat, hs_hat⟩ := witness_angle_hat_cos_sin
  have h2_eq_atan : codebookAngle 11 2 = Real.arctan (4 / 3) := by
    have hmem2 := codebookAngle_mem_Icc 11 2
    have hlt2 : codebookAngle 11 2 < Real.pi / 2 := by
      by_contra hge
      push Not at hge
      have hcos_le := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hmem2.2 hge
      rw [Real.cos_pi_div_two, hc2] at hcos_le; norm_num at hcos_le
    have htan2 : Real.tan (codebookAngle 11 2) = 4 / 3 := by
      rw [Real.tan_eq_sin_div_cos, hc2, hs2]; norm_num
    rw [← htan2, Real.arctan_tan (by linarith [hmem2.1, Real.pi_pos]) hlt2]
  have h2_paper : (2 : Fin 11) ∈ paperCodebookIdxSubset 11 φ_hat d (5 / 2) := by
    rw [mem_paperCodebookIdxSubset]
    have hmargin_nn : 0 ≤ paperAngleMargin d (5 / 2) φ_hat :=
      paperAngleMargin_nonneg hd_pos (by norm_num) ⟨by linarith [hφ_ioo.1, Real.pi_pos], hφ_ioo.2⟩
    have hy_hat : (0 : EuclideanSpace ℝ (Fin 2)) 1 < l_hat 1 := by simp [l_hat]
    have hx_eq : d * Real.cos φ_hat = 10 := by
      simpa [d, φ_hat, l_hat] using (sub_coord_zero_eq_estDist_mul_cos hy_hat).symm
    have hy_eq : d * Real.sin φ_hat = 11 := by
      simpa [d, φ_hat, l_hat] using (sub_coord_one_eq_estDist_mul_sin hy_hat).symm
    have hplus : φ_hat + paperAngleMargin d (5 / 2) φ_hat = Real.arctan (27 / 20) := by
      rw [paperAngleMargin_def, hx_eq, hy_eq, show (11 + 5 / 2 : ℝ) / 10 = 27 / 20 by norm_num]
      ring
    have hlt : φ_hat < Real.arctan (4 / 3) := by
      rw [show φ_hat = estAngle 0 l_hat from rfl, witness_angle_hat_eq, Real.arctan_lt_arctan_iff]
      norm_num
    rw [h2_eq_atan, hplus]
    exact ⟨by linarith, Real.arctan_le_arctan_iff.mpr (by norm_num)⟩
  have h2_true : (2 : Fin 11) ∈ trueCodebookIdxSubset 11 φ_hat d (5 / 2) :=
    paperCodebookIdxSubset_subset_trueCodebookIdxSubset 11 (by norm_num) hrd hφ_ico h2_paper
  let δ := trueAngleMargin d (5 / 2)
  have hδ_pos : 0 < δ := trueAngleMargin_pos hd_pos (by norm_num)
  have hδ_lt : δ < Real.pi / 2 := trueAngleMargin_lt_pi_div_two hd_pos hrd
  have hsin_δ : Real.sin δ = 5 / (2 * Real.sqrt 221) := by
    rw [show δ = trueAngleMargin d (5 / 2) from rfl, trueAngleMargin_def, Real.sin_arcsin
      (le_trans (by norm_num) (div_nonneg (by norm_num) hd_pos.le))
      ((div_le_one hd_pos).mpr hrd.le), hd]; ring
  have hsq221 : Real.sqrt 221 ^ 2 = 221 := Real.sq_sqrt (by norm_num)
  have hcos_δ : Real.cos δ = Real.sqrt 859 / (2 * Real.sqrt 221) := by
    rw [show δ = trueAngleMargin d (5 / 2) from rfl, trueAngleMargin_def, Real.cos_arcsin, hd,
      show (1 : ℝ) - ((5 / 2) / Real.sqrt 221) ^ 2 = 859 / (4 * 221) by
        field_simp; rw [hsq221]; norm_num,
      Real.sqrt_div (by norm_num), show (4 * 221 : ℝ) = 2 ^ 2 * 221 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hlo_mem : φ_hat - δ ∈ Set.Icc 0 Real.pi := by
    refine ⟨?_, by linarith [hφ_ioo.2, hδ_pos]⟩
    by_contra hlt
    push Not at hlt
    have hsin_lt : Real.sin φ_hat < Real.sin δ :=
      Real.strictMonoOn_sin ⟨by linarith [hφ_ioo.1, Real.pi_pos], hφ_ioo.2.le⟩
        ⟨by linarith [hδ_pos, Real.pi_pos], hδ_lt.le⟩ (by linarith)
    rw [hs_hat, hsin_δ, div_lt_div_iff₀ (by positivity) (by positivity)] at hsin_lt
    nlinarith
  have hhi_mem : φ_hat + δ ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [hφ_ioo.1, hδ_pos], by linarith [hφ_ioo.2, hδ_lt]⟩
  have hcos_lo : Real.cos (φ_hat - δ) = (10 * Real.sqrt 859 + 55) / 442 := by
    rw [Real.cos_sub, hc_hat, hs_hat, hcos_δ, hsin_δ]; field_simp; rw [hsq221]; ring
  have hcos_hi : Real.cos (φ_hat + δ) = (10 * Real.sqrt 859 - 55) / 442 := by
    rw [Real.cos_add, hc_hat, hs_hat, hcos_δ, hsin_δ]; field_simp; rw [hsq221]; ring
  have hsqrt859_lt : Real.sqrt 859 < 1493 / 50 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrt859_gt : 1159 / 50 < Real.sqrt 859 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h1_lt : codebookAngle 11 1 < φ_hat - δ :=
    (Real.strictAntiOn_cos.lt_iff_gt hlo_mem (codebookAngle_mem_Icc 11 1)).mp
      (by rw [hcos_lo, hc1]; linarith)
  have h3_gt : φ_hat + δ < codebookAngle 11 3 :=
    (Real.strictAntiOn_cos.lt_iff_gt (codebookAngle_mem_Icc 11 3) hhi_mem).mp
      (by rw [hcos_hi, hc3]; linarith)
  have htrue_eq : trueCodebookIdxSubset 11 φ_hat d (5 / 2) = {2} := by
    ext k
    rw [Finset.mem_singleton]
    refine ⟨fun hk ↦ ?_, fun h ↦ h ▸ h2_true⟩
    rw [mem_trueCodebookIdxSubset] at hk
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hkval : k.val < 2 := Fin.lt_def.mp hlt
      have hle : k ≤ (1 : Fin 11) := Fin.le_iff_val_le_val.mpr (by change k.val ≤ 1; omega)
      have hmono := (codebookAngle_strictMono (by decide : 2 ≤ 11)).monotone hle
      linarith [hk.1]
    · have hle : (3 : Fin 11) ≤ k := Fin.le_iff_val_le_val.mpr hgt
      have hmono := (codebookAngle_strictMono (by decide : 2 ≤ 11)).monotone hle
      linarith [hk.2]
  have hpaper_eq : paperCodebookIdxSubset 11 φ_hat d (5 / 2) = {2} := by
    refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr h2_paper)
    rw [← htrue_eq]
    exact paperCodebookIdxSubset_subset_trueCodebookIdxSubset 11 (by norm_num) hrd hφ_ico
  exact ⟨htrue_eq, hpaper_eq⟩

private lemma star_steeringVec_dotProduct_steeringVec (N : ℕ) (θ₁ θ₂ : ℝ) :
    star (steeringVec N θ₁).ofLp ⬝ᵥ (steeringVec N θ₂).ofLp =
      ((N : ℝ)⁻¹ : ℂ) * ∑ i : Fin N,
        Complex.exp
          (((Real.pi * (i : ℝ) * (Real.cos θ₁ - Real.cos θ₂) : ℝ) : ℂ) * Complex.I) := by
  have hinv_sq : ((Real.sqrt N : ℝ)⁻¹ : ℂ) * ((Real.sqrt N : ℝ)⁻¹ : ℂ) = ((N : ℝ)⁻¹ : ℂ) := by
    exact_mod_cast (by rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N)] :
      (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ = (N : ℝ)⁻¹)
  simp only [dotProduct, steeringVec_apply, Pi.star_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hstar_inv : star (((Real.sqrt N : ℝ)⁻¹ : ℂ)) = ((Real.sqrt N : ℝ)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  have hstar_exp :
      star (Complex.exp (-Complex.I * (Real.pi : ℂ) * (i : ℂ) * (Real.cos θ₁ : ℂ))) =
        Complex.exp (((Real.pi * (i : ℝ) * Real.cos θ₁ : ℝ) : ℂ) * Complex.I) := by
    rw [show -Complex.I * (Real.pi : ℂ) * (i : ℂ) * (Real.cos θ₁ : ℂ) =
        ((-(Real.pi * (i : ℝ) * Real.cos θ₁) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.star_def, ← Complex.exp_conj]
    congr 1; rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  rw [star_mul', hstar_inv, hstar_exp]
  calc
    ((Real.sqrt N : ℝ)⁻¹ : ℂ) *
        Complex.exp (((Real.pi * (i : ℝ) * Real.cos θ₁ : ℝ) : ℂ) * Complex.I) *
        (((Real.sqrt N : ℝ)⁻¹ : ℂ) *
          Complex.exp (-Complex.I * (Real.pi : ℂ) * (i : ℂ) * (Real.cos θ₂ : ℂ)))
        = (((Real.sqrt N : ℝ)⁻¹ : ℂ) * ((Real.sqrt N : ℝ)⁻¹ : ℂ)) *
            (Complex.exp (((Real.pi * (i : ℝ) * Real.cos θ₁ : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-Complex.I * (Real.pi : ℂ) * (i : ℂ) * (Real.cos θ₂ : ℂ))) := by ring
    _ = ((N : ℝ)⁻¹ : ℂ) *
          Complex.exp
            (((Real.pi * (i : ℝ) * (Real.cos θ₁ - Real.cos θ₂) : ℝ) : ℂ) * Complex.I) := by
        rw [hinv_sq, ← Complex.exp_add]; congr 2; push_cast; ring

private lemma witness_cos_theta_true_bounds :
    let θ_true := estAngle 0 (WithLp.toLp 2 ![11, 9] : EuclideanSpace ℝ (Fin 2))
    77 / 100 < Real.cos θ_true ∧ Real.cos θ_true < 4 / 5 := by
  dsimp only
  rw [witness_angle_true_cos_sin.1]
  have hsqrt_pos : 0 < Real.sqrt 202 := by positivity
  have hsqrt_lt : Real.sqrt 202 < 100 / 7 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrt_gt : 55 / 4 < Real.sqrt 202 := Real.lt_sqrt_of_sq_lt (by norm_num)
  exact ⟨(lt_div_iff₀ hsqrt_pos).mpr (by nlinarith), (div_lt_iff₀ hsqrt_pos).mpr (by nlinarith)⟩

private lemma witness_steering_dot_norm_1 :
    let θ_true := estAngle 0 (WithLp.toLp 2 ![11, 9] : EuclideanSpace ℝ (Fin 2))
    1 / 2 < ‖star (codebook 11 1).ofLp ⬝ᵥ (steeringVec 11 θ_true).ofLp‖ := by
  dsimp only
  let θ_true := estAngle 0 (WithLp.toLp 2 ![11, 9] : EuclideanSpace ℝ (Fin 2))
  let Δ₁ := Real.cos (codebookAngle 11 1) - Real.cos θ_true
  have hΔ₁ : Δ₁ = Real.cos (codebookAngle 11 1) - Real.cos θ_true := rfl
  obtain ⟨hc_lo, hc_hi⟩ := witness_cos_theta_true_bounds
  have hΔ_pos : 0 < Δ₁ := by rw [hΔ₁, witness_codebook11_1_cos_sin.1]; linarith
  have hΔ_lt : Δ₁ < 3 / 100 := by rw [hΔ₁, witness_codebook11_1_cos_sin.1]; linarith
  have hdot := star_steeringVec_dotProduct_steeringVec 11 (codebookAngle 11 1) θ_true
  rw [← codebook_def] at hdot
  have hre : (star (codebook 11 1).ofLp ⬝ᵥ (steeringVec 11 θ_true).ofLp).re =
      (11 : ℝ)⁻¹ * ∑ i : Fin 11, Real.cos (Real.pi * (i : ℝ) * Δ₁) := by
    rw [hdot, show (((11 : ℕ) : ℝ)⁻¹ : ℂ) = (((11 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num,
      Complex.re_ofReal_mul]
    congr 1; rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Complex.exp_ofReal_mul_I_re _
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 11)),
      (1 / 2 : ℝ) < Real.cos (Real.pi * (i : ℝ) * Δ₁) := by
    intro i _
    have hi : (i : ℝ) ≤ 10 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have h1 : Real.pi * (i : ℝ) * Δ₁ ≤ Real.pi * 10 * Δ₁ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi Real.pi_pos.le) hΔ_pos.le
    have h2 : Real.pi * 10 * Δ₁ < Real.pi * 10 * (3 / 100) :=
      mul_lt_mul_of_pos_left hΔ_lt (by positivity)
    have hcos_gt := Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos] :
        Real.pi * (i : ℝ) * Δ₁ < Real.pi / 3)
    rwa [Real.cos_pi_div_three] at hcos_gt
  have hsum_gt : (11 : ℝ) * (1 / 2) < ∑ i : Fin 11, Real.cos (Real.pi * (i : ℝ) * Δ₁) := by
    simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hterm
  have hre_gt : 1 / 2 < (star (codebook 11 1).ofLp ⬝ᵥ (steeringVec 11 θ_true).ofLp).re := by
    rw [hre]; linarith
  exact hre_gt.trans_le (Complex.re_le_norm _)

private lemma witness_steering_dot_norm_2 :
    let θ_true := estAngle 0 (WithLp.toLp 2 ![11, 9] : EuclideanSpace ℝ (Fin 2))
    ‖star (codebook 11 2).ofLp ⬝ᵥ (steeringVec 11 θ_true).ofLp‖ < 4 / 11 := by
  dsimp only
  let θ_true := estAngle 0 (WithLp.toLp 2 ![11, 9] : EuclideanSpace ℝ (Fin 2))
  let Δ₂ := Real.cos (codebookAngle 11 2) - Real.cos θ_true
  have hΔ₂ : Δ₂ = Real.cos (codebookAngle 11 2) - Real.cos θ_true := rfl
  obtain ⟨hc_lo, hc_hi⟩ := witness_cos_theta_true_bounds
  have hneg_lo : 17 / 100 < -Δ₂ := by rw [hΔ₂, witness_codebook11_2_cos_sin.1]; linarith
  have hneg_hi : -Δ₂ < 1 / 5 := by rw [hΔ₂, witness_codebook11_2_cos_sin.1]; linarith
  set w : ℂ := Complex.exp (((Real.pi * Δ₂ : ℝ) : ℂ) * Complex.I)
  have hw_norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I (Real.pi * Δ₂)
  set S : ℂ := ∑ i : Fin 11, w ^ (i : ℕ)
  have hgeom : S * (w - 1) = w ^ 11 - 1 := by
    rw [show S = ∑ i ∈ Finset.range 11, w ^ i from Fin.sum_univ_eq_sum_range (fun i ↦ w ^ i) 11]
    exact geom_sum_mul w 11
  have hmul_le : ‖S‖ * ‖w - 1‖ ≤ 2 := by
    rw [← norm_mul, hgeom]
    calc
      ‖w ^ 11 - 1‖ ≤ ‖w ^ 11‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hw_norm, norm_one]; norm_num
  have hsin_gt : 1 / 2 < Real.sin (Real.pi * (-Δ₂)) := by
    have hhi : Real.pi * (-Δ₂) ≤ Real.pi / 2 := (by nlinarith [Real.pi_pos] :
      Real.pi * (-Δ₂) < Real.pi / 2).le
    have hmono := Real.strictMonoOn_sin
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      ⟨by nlinarith [Real.pi_pos], hhi⟩
      (by nlinarith [Real.pi_pos] : Real.pi / 6 < Real.pi * (-Δ₂))
    rwa [Real.sin_pi_div_six] at hmono
  have hw_im : 1 / 2 < ‖w - 1‖ := by
    have him : (w - 1).im = -Real.sin (Real.pi * (-Δ₂)) := by
      rw [Complex.sub_im, Complex.one_im, sub_zero, Complex.exp_ofReal_mul_I_im,
        show Real.pi * Δ₂ = -(Real.pi * (-Δ₂)) by ring, Real.sin_neg]
    exact (by rw [him, abs_neg, abs_of_pos (by linarith)]; exact hsin_gt :
      1 / 2 < |(w - 1).im|).trans_le (Complex.abs_im_le_norm (w - 1))
  have hS_lt : ‖S‖ < 4 := by by_contra hge; push Not at hge; nlinarith [norm_nonneg S]
  have hdot := star_steeringVec_dotProduct_steeringVec 11 (codebookAngle 11 2) θ_true
  rw [← codebook_def] at hdot
  have hsum_eq :
      ∑ i : Fin 11, Complex.exp (((Real.pi * (i : ℝ) * Δ₂ : ℝ) : ℂ) * Complex.I) = S := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show w ^ (i : ℕ) = Complex.exp ((i : ℕ) * (((Real.pi * Δ₂ : ℝ) : ℂ) * Complex.I)) from
      (Complex.exp_nat_mul _ _).symm]
    congr 1; push_cast; ring
  have hinv_norm : ‖(((11 : ℕ) : ℝ)⁻¹ : ℂ)‖ = 11⁻¹ := by
    rw [show (((11 : ℕ) : ℝ)⁻¹ : ℂ) = (((11 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  rw [hdot, hsum_eq, norm_mul, hinv_norm]
  linarith

private lemma reducedMaxRateOf_fin1_singleton {N_t N_r : ℕ} {E_s σ_sq : ℝ}
    (hE : 0 ≤ E_s) (hσ : 0 < σ_sq) (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (B_UE : Fin 1 → Finset (EuclideanSpace ℂ (Fin N_r)))
    (B_BS : Fin 1 → Finset (EuclideanSpace ℂ (Fin N_t)))
    {u : EuclideanSpace ℂ (Fin N_r)} {v : EuclideanSpace ℂ (Fin N_t)}
    (hu : B_UE 0 = {u}) (hv : B_BS 0 = {v}) :
    reducedMaxRateOf E_s σ_sq H B_UE B_BS = downlinkRate E_s σ_sq H u v := by
  refine le_antisymm ?_ (downlinkRate_le_reducedMaxRateOf E_s σ_sq H B_UE B_BS 0
    (hu ▸ Finset.mem_singleton_self u) (hv ▸ Finset.mem_singleton_self v))
  refine reducedMaxRateOf_le_of_forall E_s σ_sq H B_UE B_BS
    (downlinkRate_nonneg hE hσ H u v) fun m x hx y hy ↦ ?_
  rw [Fin.eq_zero m, hu, Finset.mem_singleton] at hx
  rw [Fin.eq_zero m, hv, Finset.mem_singleton] at hy
  rw [hx, hy]

private lemma witness_rates_lt :
    let l_UE : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![11, 9]
    let l_hat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 11]
    let θ : Fin 1 → ℝ := ![estAngle 0 l_UE]
    let φ : Fin 1 → ℝ := ![estAngle 0 l_UE]
    let θ_hat : Fin 1 → ℝ := ![estAngle 0 l_hat]
    let d_hat : Fin 1 → ℝ := ![estDist 0 l_hat]
    let r : Fin 1 → ℝ := ![5 / 2]
    let H := channelMatrix 11 11 1 ![1] θ φ
    paperReducedMaxRate (by decide) (by decide) 1 1 H θ_hat d_hat r θ_hat d_hat r <
        exhaustiveMaxRate (by decide) (by decide) 1 1 H ∧
      paperLiteralReducedMaxRate (by decide) 1 1 H θ_hat d_hat r θ_hat d_hat r <
        exhaustiveMaxRate (by decide) (by decide) 1 1 H ∧
      trueReducedMaxRate (by decide) (by decide) 1 1 H θ_hat d_hat r θ_hat d_hat r <
        exhaustiveMaxRate (by decide) (by decide) 1 1 H := by
  dsimp only
  set l_UE : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![11, 9]
  set l_hat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 11]
  set θ_true := estAngle 0 l_UE
  set θ : Fin 1 → ℝ := ![θ_true]
  set φ : Fin 1 → ℝ := ![θ_true]
  set θ_hat : Fin 1 → ℝ := ![estAngle 0 l_hat]
  set d_hat : Fin 1 → ℝ := ![estDist 0 l_hat]
  set r : Fin 1 → ℝ := ![5 / 2]
  set H := channelMatrix 11 11 1 ![1] θ φ
  obtain ⟨htrue_sub, hpaper_sub⟩ := witness_trueCodebookIdxSubset_eq_singleton
  have htrue_img :
      trueCodebookSubset 11 (by decide) (θ_hat 0) (d_hat 0) (r 0) = {codebook 11 2} := by
    rw [trueCodebookSubset_eq_image_codebook]
    simpa [θ_hat, d_hat, r] using congrArg (Finset.image (codebook 11)) htrue_sub
  have hpaper_img :
      paperCodebookSubset 11 (by decide) (θ_hat 0) (d_hat 0) (r 0) = {codebook 11 2} := by
    rw [paperCodebookSubset_eq_image_codebook]
    simpa [θ_hat, d_hat, r] using congrArg (Finset.image (codebook 11)) hpaper_sub
  have htrue_eq :
      trueReducedMaxRate (by decide) (by decide) 1 1 H θ_hat d_hat r θ_hat d_hat r =
        downlinkRate 1 1 H (codebook 11 2) (codebook 11 2) :=
    reducedMaxRateOf_fin1_singleton (by norm_num) (by norm_num) H _ _ htrue_img htrue_img
  have hpaper_eq :
      paperReducedMaxRate (by decide) (by decide) 1 1 H θ_hat d_hat r θ_hat d_hat r =
        downlinkRate 1 1 H (codebook 11 2) (codebook 11 2) :=
    reducedMaxRateOf_fin1_singleton (by norm_num) (by norm_num) H _ _ hpaper_img hpaper_img
  have hgain : ∀ u : EuclideanSpace ℂ (Fin 11),
      ‖star u.ofLp ⬝ᵥ (H *ᵥ u.ofLp)‖ =
        11 * ‖star u.ofLp ⬝ᵥ (steeringVec 11 θ_true).ofLp‖ ^ 2 := by
    intro u
    rw [show H = channelMatrix 11 11 1 ![1] θ φ from rfl,
      star_dotProduct_channelMatrix_mulVec, Fin.sum_univ_one]
    have hsqrt11 : ((Real.sqrt ((11 * 11 : ℕ) : ℝ) : ℝ) : ℂ) = (11 : ℂ) := by
      rw [show ((11 * 11 : ℕ) : ℝ) = 11 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    have hswap : star (steeringVec 11 θ_true).ofLp ⬝ᵥ u.ofLp =
        star (star u.ofLp ⬝ᵥ (steeringVec 11 θ_true).ofLp) := by simp [dotProduct, mul_comm]
    simp only [Matrix.cons_val_zero, one_mul, θ, φ]
    rw [hsqrt11, hswap, norm_mul, norm_mul, Complex.norm_ofNat, norm_star, sq]
  have h1_gt : 1 / 2 < ‖star (codebook 11 1).ofLp ⬝ᵥ (steeringVec 11 θ_true).ofLp‖ :=
    witness_steering_dot_norm_1
  have h2_lt : ‖star (codebook 11 2).ofLp ⬝ᵥ (steeringVec 11 θ_true).ofLp‖ < 4 / 11 :=
    witness_steering_dot_norm_2
  have hgain_lt :
      ‖star (codebook 11 2).ofLp ⬝ᵥ (H *ᵥ (codebook 11 2).ofLp)‖ ^ 2 <
        ‖star (codebook 11 1).ofLp ⬝ᵥ (H *ᵥ (codebook 11 1).ofLp)‖ ^ 2 := by
    rw [hgain (codebook 11 2), hgain (codebook 11 1)]
    have h2_sq : ‖star (codebook 11 2).ofLp ⬝ᵥ (steeringVec 11 θ_true).ofLp‖ ^ 2 <
        (4 / 11 : ℝ) ^ 2 := by
      nlinarith [norm_nonneg (star (codebook 11 2).ofLp ⬝ᵥ (steeringVec 11 θ_true).ofLp)]
    have h1_sq : (1 / 2 : ℝ) ^ 2 <
        ‖star (codebook 11 1).ofLp ⬝ᵥ (steeringVec 11 θ_true).ofLp‖ ^ 2 := by
      nlinarith [norm_nonneg (star (codebook 11 1).ofLp ⬝ᵥ (steeringVec 11 θ_true).ofLp)]
    have hnn : 0 ≤ 11 * ‖star (codebook 11 2).ofLp ⬝ᵥ (steeringVec 11 θ_true).ofLp‖ ^ 2 := by
      positivity
    nlinarith
  have hrate_lt :=
    (downlinkRate_lt_downlinkRate_iff (E_s := 1) (σ_sq := 1) (by norm_num) (by norm_num)
      H _ _ _ _).mpr hgain_lt
  have hlt_final := hrate_lt.trans_le
    (downlinkRate_le_exhaustiveMaxRate (by decide) (by decide) 1 1 H 1 1)
  exact ⟨by rwa [hpaper_eq],
    by rwa [paperLiteralReducedMaxRate_def, ← paperReducedMaxRate_def, hpaper_eq],
    by rwa [htrue_eq]⟩

private lemma estAngle_symm (a b : EuclideanSpace ℝ (Fin 2)) :
    estAngle a b = estAngle b a := by
  rw [estAngle_def, estAngle_def]
  have h : (b 0 - a 0) / (b 1 - a 1) = (a 0 - b 0) / (a 1 - b 1) := by
    rw [← neg_div_neg_eq]; congr 1 <;> ring
  rw [h]

private lemma witness_prop1_standing :
    let hNt : 2 ≤ (11 : ℕ) := by decide
    let hNr : 2 ≤ (11 : ℕ) := by decide
    let hM : 1 ≤ (1 : ℕ) := by decide
    let l_UE : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![11, 9]
    let l_hat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 11]
    let ln : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![l_UE]
    let lh : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![l_hat]
    let r : Fin 1 → ℝ := ![5 / 2]
    let α : Fin 1 → ℂ := ![1]
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : EuclideanSpace ℝ (Fin 2)) = 0 ∧
      ((0 : EuclideanSpace ℝ (Fin 2)) 0 < l_UE 0 ∧
        (0 : EuclideanSpace ℝ (Fin 2)) 1 < l_UE 1) ∧
      ln ⟨0, hM⟩ = l_UE ∧
      (∀ m, (0 : EuclideanSpace ℝ (Fin 2)) 0 < (ln m) 0 ∧
        (0 : EuclideanSpace ℝ (Fin 2)) 1 < (ln m) 1) ∧
      (∀ m, (0 : EuclideanSpace ℝ (Fin 2)) 0 < (lh m) 0 ∧
        (0 : EuclideanSpace ℝ (Fin 2)) 1 < (lh m) 1) ∧
      (∀ m, (0 : EuclideanSpace ℝ (Fin 2)) 0 < (lh m) 0 ∧
        (0 : EuclideanSpace ℝ (Fin 2)) 1 < (lh m) 1) ∧
      (∀ m, 0 < r m ∧ r m < estDist 0 (lh m)) ∧
      (∀ m, 0 < r m ∧
        r m < (if m.val = 0 then estDist (lh ⟨0, hM⟩) 0 else estDist (lh ⟨0, hM⟩) (lh m))) ∧
      (∀ m, r m < (lh m) 0 - (0 : EuclideanSpace ℝ (Fin 2)) 0 ∧
        r m < (lh m) 1 - (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (r ⟨0, hM⟩ < (lh ⟨0, hM⟩) 0 - (0 : EuclideanSpace ℝ (Fin 2)) 0 ∧
        r ⟨0, hM⟩ < (lh ⟨0, hM⟩) 1 - (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (∀ m, ln m ∈ Metric.ball (lh m) (r m)) ∧
      l_UE ∈ Metric.ball (lh ⟨0, hM⟩) (r ⟨0, hM⟩) ∧
      (∀ m, m.val ≠ 0 → ln m ∈ Metric.ball (lh m) (r m)) ∧
      (∀ m, α m ≠ 0) ∧
      let θ : Fin 1 → ℝ := fun m ↦
        if m.val = 0 then estAngle l_UE 0 else estAngle l_UE (ln m)
      let φ : Fin 1 → ℝ := fun m ↦ estAngle 0 (ln m)
      let θ_hat : Fin 1 → ℝ := fun m ↦
        if m.val = 0 then estAngle (lh ⟨0, hM⟩) 0 else estAngle (lh ⟨0, hM⟩) (lh m)
      let d_UE : Fin 1 → ℝ := fun m ↦
        if m.val = 0 then estDist (lh ⟨0, hM⟩) 0 else estDist (lh ⟨0, hM⟩) (lh m)
      let φ_hat : Fin 1 → ℝ := fun m ↦ estAngle 0 (lh m)
      let d_BS : Fin 1 → ℝ := fun m ↦ estDist 0 (lh m)
      let H := channelMatrix 11 11 1 α θ φ
      paperReducedMaxRate (Nat.le_of_succ_le hNt) (Nat.le_of_succ_le hNr)
          1 1 H θ_hat d_UE r φ_hat d_BS r <
        exhaustiveMaxRate (Nat.le_of_succ_le hNt) (Nat.le_of_succ_le hNr) 1 1 H ∧
      paperLiteralReducedMaxRate (Nat.le_of_succ_le hNt)
          1 1 H φ_hat d_BS r θ_hat d_UE r <
        exhaustiveMaxRate (Nat.le_of_succ_le hNt) (Nat.le_of_succ_le hNr) 1 1 H ∧
      trueReducedMaxRate (Nat.le_of_succ_le hNt) (Nat.le_of_succ_le hNr)
          1 1 H θ_hat d_UE r φ_hat d_BS r <
        exhaustiveMaxRate (Nat.le_of_succ_le hNt) (Nat.le_of_succ_le hNr) 1 1 H := by
  dsimp only
  let l_UE : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![11, 9]
  let l_hat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 11]
  have hrd : (5 / 2 : ℝ) < estDist 0 l_hat := by
    rw [witness_l_hat_dist]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hball : l_UE ∈ Metric.ball l_hat (5 / 2) := by
    rw [Metric.mem_ball, dist_eq_norm, ← estDist_def]
    have hsq : estDist l_hat l_UE ^ 2 < (5 / 2 : ℝ) ^ 2 := by
      rw [estDist_sq]; norm_num [l_UE, l_hat]
    nlinarith [estDist_nonneg l_hat l_UE]
  have hθ_eq : (fun m : Fin 1 ↦
      if m.val = 0 then estAngle l_UE 0 else estAngle l_UE (![l_UE] m)) =
      ![estAngle 0 l_UE] := by
    ext m; rw [Fin.eq_zero m]; change estAngle l_UE 0 = estAngle 0 l_UE; exact estAngle_symm _ _
  have hφ_eq : (fun m : Fin 1 ↦ estAngle 0 (![l_UE] m)) = ![estAngle 0 l_UE] := by
    ext m; rw [Fin.eq_zero m]; rfl
  have hθh_eq : (fun m : Fin 1 ↦
      if m.val = 0 then estAngle (![l_hat] 0) 0 else estAngle (![l_hat] 0) (![l_hat] m)) =
      ![estAngle 0 l_hat] := by
    ext m; rw [Fin.eq_zero m]; change estAngle l_hat 0 = estAngle 0 l_hat; exact estAngle_symm _ _
  have hdUE_eq : (fun m : Fin 1 ↦
      if m.val = 0 then estDist (![l_hat] 0) 0 else estDist (![l_hat] 0) (![l_hat] m)) =
      ![estDist 0 l_hat] := by
    ext m; rw [Fin.eq_zero m]; change estDist l_hat 0 = estDist 0 l_hat; exact estDist_symm _ _
  have hφh_eq : (fun m : Fin 1 ↦ estAngle 0 (![l_hat] m)) = ![estAngle 0 l_hat] := by
    ext m; rw [Fin.eq_zero m]; rfl
  have hdBS_eq : (fun m : Fin 1 ↦ estDist 0 (![l_hat] m)) = ![estDist 0 l_hat] := by
    ext m; rw [Fin.eq_zero m]; rfl
  refine ⟨by norm_num, by norm_num, rfl, ⟨by norm_num, by norm_num⟩, rfl,
    fun m ↦ by rw [Fin.eq_zero m]; norm_num, fun m ↦ by rw [Fin.eq_zero m]; norm_num,
    fun m ↦ by rw [Fin.eq_zero m]; norm_num,
    fun m ↦ by rw [Fin.eq_zero m]; exact ⟨by norm_num, hrd⟩,
    fun m ↦ by
      rw [Fin.eq_zero m]
      change 0 < (5 / 2 : ℝ) ∧ (5 / 2 : ℝ) < estDist l_hat 0
      rw [estDist_symm]; exact ⟨by norm_num, hrd⟩,
    fun m ↦ by rw [Fin.eq_zero m]; norm_num, ⟨by norm_num, by norm_num⟩,
    fun m ↦ by rw [Fin.eq_zero m]; exact hball, hball,
    fun m hm ↦ absurd (by simp [Fin.eq_zero m] : m.val = 0) hm,
    fun m ↦ by rw [Fin.eq_zero m]; norm_num, ?_⟩
  rw [show (⟨0, (by decide : 1 ≤ (1 : ℕ))⟩ : Fin 1) = 0 from rfl,
    hθ_eq, hφ_eq, hθh_eq, hdUE_eq, hφh_eq, hdBS_eq]
  exact witness_rates_lt

/-- Non-vacuity witness for Proposition 1: an explicit `11 × 11` single-path first-quadrant
instance satisfying every standing and local hypothesis strictly, while achieving strictly less
rate than `exhaustiveMaxRate` under both `paperReducedMaxRate` and `trueReducedMaxRate`. -/
theorem prop1_standing_hypotheses_inhabited :
    ∃ (N_t N_r M : ℕ) (hNt : 2 ≤ N_t) (hNr : 2 ≤ N_r) (hM : 1 ≤ M)
      (E_s σ_sq : ℝ) (l_BS l_UE : EuclideanSpace ℝ (Fin 2))
      (l_node : Fin M → EuclideanSpace ℝ (Fin 2))
      (l_hat_BS l_hat_UE : Fin M → EuclideanSpace ℝ (Fin 2))
      (r_BS r_UE : Fin M → ℝ) (α : Fin M → ℂ),
      0 < E_s ∧ 0 < σ_sq ∧ l_BS = 0 ∧
      l_BS 0 < l_UE 0 ∧ l_BS 1 < l_UE 1 ∧
      l_node ⟨0, hM⟩ = l_UE ∧
      (∀ m, l_BS 0 < (l_node m) 0 ∧ l_BS 1 < (l_node m) 1) ∧
      (∀ m, l_BS 0 < (l_hat_BS m) 0 ∧ l_BS 1 < (l_hat_BS m) 1) ∧
      (∀ m, l_BS 0 < (l_hat_UE m) 0 ∧ l_BS 1 < (l_hat_UE m) 1) ∧
      (∀ m, 0 < r_BS m ∧ r_BS m < estDist l_BS (l_hat_BS m)) ∧
      (∀ m, 0 < r_UE m ∧
        r_UE m < (if m.val = 0 then estDist (l_hat_UE ⟨0, hM⟩) l_BS
          else estDist (l_hat_UE ⟨0, hM⟩) (l_hat_UE m))) ∧
      (∀ m, r_BS m < (l_hat_BS m) 0 - l_BS 0 ∧ r_BS m < (l_hat_BS m) 1 - l_BS 1) ∧
      (r_UE ⟨0, hM⟩ < (l_hat_UE ⟨0, hM⟩) 0 - l_BS 0 ∧
        r_UE ⟨0, hM⟩ < (l_hat_UE ⟨0, hM⟩) 1 - l_BS 1) ∧
      (∀ m, l_node m ∈ Metric.ball (l_hat_BS m) (r_BS m)) ∧
      l_UE ∈ Metric.ball (l_hat_UE ⟨0, hM⟩) (r_UE ⟨0, hM⟩) ∧
      (∀ m, m.val ≠ 0 → l_node m ∈ Metric.ball (l_hat_UE m) (r_UE m)) ∧
      (∀ m, α m ≠ 0) ∧
      let θ : Fin M → ℝ := fun m ↦
        if m.val = 0 then estAngle l_UE l_BS else estAngle l_UE (l_node m)
      let φ : Fin M → ℝ := fun m ↦ estAngle l_BS (l_node m)
      let θ_hat : Fin M → ℝ := fun m ↦
        if m.val = 0 then estAngle (l_hat_UE ⟨0, hM⟩) l_BS
        else estAngle (l_hat_UE ⟨0, hM⟩) (l_hat_UE m)
      let d_UE : Fin M → ℝ := fun m ↦
        if m.val = 0 then estDist (l_hat_UE ⟨0, hM⟩) l_BS
        else estDist (l_hat_UE ⟨0, hM⟩) (l_hat_UE m)
      let φ_hat : Fin M → ℝ := fun m ↦ estAngle l_BS (l_hat_BS m)
      let d_BS : Fin M → ℝ := fun m ↦ estDist l_BS (l_hat_BS m)
      let H := channelMatrix N_t N_r M α θ φ
      paperReducedMaxRate (Nat.le_of_succ_le hNt) (Nat.le_of_succ_le hNr)
          E_s σ_sq H θ_hat d_UE r_UE φ_hat d_BS r_BS <
        exhaustiveMaxRate (Nat.le_of_succ_le hNt) (Nat.le_of_succ_le hNr) E_s σ_sq H ∧
      trueReducedMaxRate (Nat.le_of_succ_le hNt) (Nat.le_of_succ_le hNr)
          E_s σ_sq H θ_hat d_UE r_UE φ_hat d_BS r_BS <
        exhaustiveMaxRate (Nat.le_of_succ_le hNt) (Nat.le_of_succ_le hNr) E_s σ_sq H := by
  obtain ⟨hE, hσ, hlBS, hq1, hl0, hq2, hq3, hq4, hr1, hr2, hdisk1, hdisk2,
    hb1, hb2, hb3, hα, hpaper, _, htrue⟩ := witness_prop1_standing
  exact ⟨11, 11, 1, by decide, by decide, by decide, 1, 1, 0, WithLp.toLp 2 ![11, 9],
    ![WithLp.toLp 2 ![11, 9]], ![WithLp.toLp 2 ![10, 11]], ![WithLp.toLp 2 ![10, 11]],
    ![5 / 2], ![5 / 2], ![1], hE, hσ, hlBS, hq1.1, hq1.2, hl0, hq2, hq3, hq4, hr1, hr2,
    hdisk1, hdisk2, hb1, hb2, hb3, hα, hpaper, htrue⟩

/-- Refutation of Proposition 1 (`optimalmaxrate`, `mainSingleColumn.tex:984-1004`):
the reduced-search rate `paperReducedMaxRate` does not in general recover `exhaustiveMaxRate`,
even under all standing first-quadrant, positive-SNR, open-ball, and active-path hypotheses. -/
theorem prop1_disproof :
    ¬ (∀ (N_t N_r M : ℕ) (hNt : 2 ≤ N_t) (hNr : 2 ≤ N_r) (hM : 1 ≤ M)
      (E_s σ_sq : ℝ) (_ : 0 < E_s) (_ : 0 < σ_sq)
      (l_BS l_UE : EuclideanSpace ℝ (Fin 2)) (_ : l_BS = 0)
      (l_node : Fin M → EuclideanSpace ℝ (Fin 2)) (_ : l_node ⟨0, hM⟩ = l_UE)
      (l_hat_BS l_hat_UE : Fin M → EuclideanSpace ℝ (Fin 2))
      (r_BS r_UE : Fin M → ℝ) (α : Fin M → ℂ)
      (_ : l_BS 0 < l_UE 0 ∧ l_BS 1 < l_UE 1)
      (_ : ∀ m, l_BS 0 < (l_node m) 0 ∧ l_BS 1 < (l_node m) 1)
      (_ : ∀ m, l_BS 0 < (l_hat_BS m) 0 ∧ l_BS 1 < (l_hat_BS m) 1)
      (_ : ∀ m, l_BS 0 < (l_hat_UE m) 0 ∧ l_BS 1 < (l_hat_UE m) 1)
      (_ : ∀ m, 0 < r_BS m ∧ r_BS m < estDist l_BS (l_hat_BS m))
      (_ : ∀ m, 0 < r_UE m ∧
        r_UE m < (if m.val = 0 then estDist (l_hat_UE ⟨0, hM⟩) l_BS
          else estDist (l_hat_UE ⟨0, hM⟩) (l_hat_UE m)))
      (_ : ∀ m, r_BS m < (l_hat_BS m) 0 - l_BS 0 ∧ r_BS m < (l_hat_BS m) 1 - l_BS 1)
      (_ : r_UE ⟨0, hM⟩ < (l_hat_UE ⟨0, hM⟩) 0 - l_BS 0 ∧
        r_UE ⟨0, hM⟩ < (l_hat_UE ⟨0, hM⟩) 1 - l_BS 1)
      (_ : ∀ m, l_node m ∈ Metric.ball (l_hat_BS m) (r_BS m))
      (_ : l_UE ∈ Metric.ball (l_hat_UE ⟨0, hM⟩) (r_UE ⟨0, hM⟩))
      (_ : ∀ m, m.val ≠ 0 → l_node m ∈ Metric.ball (l_hat_UE m) (r_UE m))
      (_ : ∀ m, α m ≠ 0),
      let θ : Fin M → ℝ := fun m ↦
        if m.val = 0 then estAngle l_UE l_BS else estAngle l_UE (l_node m)
      let φ : Fin M → ℝ := fun m ↦ estAngle l_BS (l_node m)
      let θ_hat : Fin M → ℝ := fun m ↦
        if m.val = 0 then estAngle (l_hat_UE ⟨0, hM⟩) l_BS
        else estAngle (l_hat_UE ⟨0, hM⟩) (l_hat_UE m)
      let d_UE : Fin M → ℝ := fun m ↦
        if m.val = 0 then estDist (l_hat_UE ⟨0, hM⟩) l_BS
        else estDist (l_hat_UE ⟨0, hM⟩) (l_hat_UE m)
      let φ_hat : Fin M → ℝ := fun m ↦ estAngle l_BS (l_hat_BS m)
      let d_BS : Fin M → ℝ := fun m ↦ estDist l_BS (l_hat_BS m)
      let H := channelMatrix N_t N_r M α θ φ
      paperReducedMaxRate (Nat.le_of_succ_le hNt) (Nat.le_of_succ_le hNr)
          E_s σ_sq H θ_hat d_UE r_UE φ_hat d_BS r_BS =
        exhaustiveMaxRate (Nat.le_of_succ_le hNt) (Nat.le_of_succ_le hNr) E_s σ_sq H) := by
  intro h
  obtain ⟨hE, hσ, hlBS, hq1, hl0, hq2, hq3, hq4, hr1, hr2, hdisk1, hdisk2,
    hb1, hb2, hb3, hα, hpaper, _, _⟩ := witness_prop1_standing
  exact hpaper.ne (h 11 11 1 (by decide) (by decide) (by decide) 1 1 hE hσ 0
    (WithLp.toLp 2 ![11, 9]) hlBS ![WithLp.toLp 2 ![11, 9]] hl0
    ![WithLp.toLp 2 ![10, 11]] ![WithLp.toLp 2 ![10, 11]] ![5 / 2] ![5 / 2] ![1]
    hq1 hq2 hq3 hq4 hr1 hr2 hdisk1 hdisk2 hb1 hb2 hb3 hα)

/-- Literal Proposition 1 disproof using the printed `B_BS^m × B_UE^m` Cartesian product
order from `(21)` (`paperLiteralReducedMaxRate`). -/
theorem prop1_literal_disproof :
    ¬ (∀ (N M : ℕ) (hN : 2 ≤ N) (hM : 1 ≤ M)
      (E_s σ_sq : ℝ) (_ : 0 < E_s) (_ : 0 < σ_sq)
      (l_BS l_UE : EuclideanSpace ℝ (Fin 2)) (_ : l_BS = 0)
      (l_node : Fin M → EuclideanSpace ℝ (Fin 2)) (_ : l_node ⟨0, hM⟩ = l_UE)
      (l_hat_BS l_hat_UE : Fin M → EuclideanSpace ℝ (Fin 2))
      (r_BS r_UE : Fin M → ℝ) (α : Fin M → ℂ)
      (_ : l_BS 0 < l_UE 0 ∧ l_BS 1 < l_UE 1)
      (_ : ∀ m, l_BS 0 < (l_node m) 0 ∧ l_BS 1 < (l_node m) 1)
      (_ : ∀ m, l_BS 0 < (l_hat_BS m) 0 ∧ l_BS 1 < (l_hat_BS m) 1)
      (_ : ∀ m, l_BS 0 < (l_hat_UE m) 0 ∧ l_BS 1 < (l_hat_UE m) 1)
      (_ : ∀ m, 0 < r_BS m ∧ r_BS m < estDist l_BS (l_hat_BS m))
      (_ : ∀ m, 0 < r_UE m ∧
        r_UE m < (if m.val = 0 then estDist (l_hat_UE ⟨0, hM⟩) l_BS
          else estDist (l_hat_UE ⟨0, hM⟩) (l_hat_UE m)))
      (_ : ∀ m, r_BS m < (l_hat_BS m) 0 - l_BS 0 ∧ r_BS m < (l_hat_BS m) 1 - l_BS 1)
      (_ : r_UE ⟨0, hM⟩ < (l_hat_UE ⟨0, hM⟩) 0 - l_BS 0 ∧
        r_UE ⟨0, hM⟩ < (l_hat_UE ⟨0, hM⟩) 1 - l_BS 1)
      (_ : ∀ m, l_node m ∈ Metric.ball (l_hat_BS m) (r_BS m))
      (_ : l_UE ∈ Metric.ball (l_hat_UE ⟨0, hM⟩) (r_UE ⟨0, hM⟩))
      (_ : ∀ m, m.val ≠ 0 → l_node m ∈ Metric.ball (l_hat_UE m) (r_UE m))
      (_ : ∀ m, α m ≠ 0),
      let θ : Fin M → ℝ := fun m ↦
        if m.val = 0 then estAngle l_UE l_BS else estAngle l_UE (l_node m)
      let φ : Fin M → ℝ := fun m ↦ estAngle l_BS (l_node m)
      let θ_hat : Fin M → ℝ := fun m ↦
        if m.val = 0 then estAngle (l_hat_UE ⟨0, hM⟩) l_BS
        else estAngle (l_hat_UE ⟨0, hM⟩) (l_hat_UE m)
      let d_UE : Fin M → ℝ := fun m ↦
        if m.val = 0 then estDist (l_hat_UE ⟨0, hM⟩) l_BS
        else estDist (l_hat_UE ⟨0, hM⟩) (l_hat_UE m)
      let φ_hat : Fin M → ℝ := fun m ↦ estAngle l_BS (l_hat_BS m)
      let d_BS : Fin M → ℝ := fun m ↦ estDist l_BS (l_hat_BS m)
      let H := channelMatrix N N M α θ φ
      paperLiteralReducedMaxRate (Nat.le_of_succ_le hN)
          E_s σ_sq H φ_hat d_BS r_BS θ_hat d_UE r_UE =
        exhaustiveMaxRate (Nat.le_of_succ_le hN) (Nat.le_of_succ_le hN) E_s σ_sq H) := by
  intro h
  obtain ⟨hE, hσ, hlBS, hq1, hl0, hq2, hq3, hq4, hr1, hr2, hdisk1, hdisk2,
    hb1, hb2, hb3, hα, _, hlit, _⟩ := witness_prop1_standing
  exact hlit.ne (h 11 1 (by decide) (by decide) 1 1 hE hσ 0
    (WithLp.toLp 2 ![11, 9]) hlBS ![WithLp.toLp 2 ![11, 9]] hl0
    ![WithLp.toLp 2 ![10, 11]] ![WithLp.toLp 2 ![10, 11]] ![5 / 2] ![5 / 2] ![1]
    hq1 hq2 hq3 hq4 hr1 hr2 hdisk1 hdisk2 hb1 hb2 hb3 hα)

/-- Irreparability of Proposition 1: even after replacing `paperAngleMargin` with the exact
tangent-cone half-angle `trueAngleMargin = arcsin (r / d)` and ordering the Cartesian product as
`B_UE^m × B_BS^m`, `trueReducedMaxRate` still fails to equal `exhaustiveMaxRate`. -/
theorem prop1_repaired_angle_still_false :
    ¬ (∀ (N_t N_r M : ℕ) (hNt : 2 ≤ N_t) (hNr : 2 ≤ N_r) (hM : 1 ≤ M)
      (E_s σ_sq : ℝ) (_ : 0 < E_s) (_ : 0 < σ_sq)
      (l_BS l_UE : EuclideanSpace ℝ (Fin 2)) (_ : l_BS = 0)
      (l_node : Fin M → EuclideanSpace ℝ (Fin 2)) (_ : l_node ⟨0, hM⟩ = l_UE)
      (l_hat_BS l_hat_UE : Fin M → EuclideanSpace ℝ (Fin 2))
      (r_BS r_UE : Fin M → ℝ) (α : Fin M → ℂ)
      (_ : l_BS 0 < l_UE 0 ∧ l_BS 1 < l_UE 1)
      (_ : ∀ m, l_BS 0 < (l_node m) 0 ∧ l_BS 1 < (l_node m) 1)
      (_ : ∀ m, l_BS 0 < (l_hat_BS m) 0 ∧ l_BS 1 < (l_hat_BS m) 1)
      (_ : ∀ m, l_BS 0 < (l_hat_UE m) 0 ∧ l_BS 1 < (l_hat_UE m) 1)
      (_ : ∀ m, 0 < r_BS m ∧ r_BS m < estDist l_BS (l_hat_BS m))
      (_ : ∀ m, 0 < r_UE m ∧
        r_UE m < (if m.val = 0 then estDist (l_hat_UE ⟨0, hM⟩) l_BS
          else estDist (l_hat_UE ⟨0, hM⟩) (l_hat_UE m)))
      (_ : ∀ m, r_BS m < (l_hat_BS m) 0 - l_BS 0 ∧ r_BS m < (l_hat_BS m) 1 - l_BS 1)
      (_ : r_UE ⟨0, hM⟩ < (l_hat_UE ⟨0, hM⟩) 0 - l_BS 0 ∧
        r_UE ⟨0, hM⟩ < (l_hat_UE ⟨0, hM⟩) 1 - l_BS 1)
      (_ : ∀ m, l_node m ∈ Metric.ball (l_hat_BS m) (r_BS m))
      (_ : l_UE ∈ Metric.ball (l_hat_UE ⟨0, hM⟩) (r_UE ⟨0, hM⟩))
      (_ : ∀ m, m.val ≠ 0 → l_node m ∈ Metric.ball (l_hat_UE m) (r_UE m))
      (_ : ∀ m, α m ≠ 0),
      let θ : Fin M → ℝ := fun m ↦
        if m.val = 0 then estAngle l_UE l_BS else estAngle l_UE (l_node m)
      let φ : Fin M → ℝ := fun m ↦ estAngle l_BS (l_node m)
      let θ_hat : Fin M → ℝ := fun m ↦
        if m.val = 0 then estAngle (l_hat_UE ⟨0, hM⟩) l_BS
        else estAngle (l_hat_UE ⟨0, hM⟩) (l_hat_UE m)
      let d_UE : Fin M → ℝ := fun m ↦
        if m.val = 0 then estDist (l_hat_UE ⟨0, hM⟩) l_BS
        else estDist (l_hat_UE ⟨0, hM⟩) (l_hat_UE m)
      let φ_hat : Fin M → ℝ := fun m ↦ estAngle l_BS (l_hat_BS m)
      let d_BS : Fin M → ℝ := fun m ↦ estDist l_BS (l_hat_BS m)
      let H := channelMatrix N_t N_r M α θ φ
      trueReducedMaxRate (Nat.le_of_succ_le hNt) (Nat.le_of_succ_le hNr)
          E_s σ_sq H θ_hat d_UE r_UE φ_hat d_BS r_BS =
        exhaustiveMaxRate (Nat.le_of_succ_le hNt) (Nat.le_of_succ_le hNr) E_s σ_sq H) := by
  intro h
  obtain ⟨hE, hσ, hlBS, hq1, hl0, hq2, hq3, hq4, hr1, hr2, hdisk1, hdisk2,
    hb1, hb2, hb3, hα, _, _, htrue⟩ := witness_prop1_standing
  exact htrue.ne (h 11 11 1 (by decide) (by decide) (by decide) 1 1 hE hσ 0
    (WithLp.toLp 2 ![11, 9]) hlBS ![WithLp.toLp 2 ![11, 9]] hl0
    ![WithLp.toLp 2 ![10, 11]] ![WithLp.toLp 2 ![10, 11]] ![5 / 2] ![5 / 2] ![1]
    hq1 hq2 hq3 hq4 hr1 hr2 hdisk1 hdisk2 hb1 hb2 hb3 hα)

/-- Positive single-path recovery: when `M = 1` and an exhaustive maximizer `(j*, k*)` lies in
`trueCodebookIdxSubset` at both UE and BS, `trueReducedMaxRate` equals `exhaustiveMaxRate`. -/
theorem singlePath_rate_recovery {N_t N_r : ℕ} (hNt : 1 ≤ N_t) (hNr : 1 ≤ N_r)
    {E_s σ_sq : ℝ} (hE : 0 ≤ E_s) (hσ : 0 < σ_sq) (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (θ_hat d_UE r_UE φ_hat d_BS r_BS : Fin 1 → ℝ)
    {j_star : Fin N_r} {k_star : Fin N_t}
    (hmax : downlinkRate E_s σ_sq H (codebook N_r j_star) (codebook N_t k_star) =
      exhaustiveMaxRate hNt hNr E_s σ_sq H)
    (hj : j_star ∈ trueCodebookIdxSubset N_r (θ_hat 0) (d_UE 0) (r_UE 0))
    (hk : k_star ∈ trueCodebookIdxSubset N_t (φ_hat 0) (d_BS 0) (r_BS 0)) :
    trueReducedMaxRate hNt hNr E_s σ_sq H θ_hat d_UE r_UE φ_hat d_BS r_BS =
      exhaustiveMaxRate hNt hNr E_s σ_sq H := by
  refine le_antisymm (trueReducedMaxRate_le_exhaustiveMaxRate hNt hNr hE hσ H _ _ _ _ _ _) ?_
  rw [← hmax, trueReducedMaxRate_def]
  refine downlinkRate_le_reducedMaxRateOf E_s σ_sq H _ _ 0 ?_ ?_
  · rw [trueCodebookSubset_eq_image_codebook]
    exact Finset.mem_image_of_mem _ hj
  · rw [trueCodebookSubset_eq_image_codebook]
    exact Finset.mem_image_of_mem _ hk

private lemma norm_star_dotProduct_steeringVec_le {N : ℕ} (hN : 1 ≤ N) (θ : ℝ)
    (u : EuclideanSpace ℂ (Fin N)) (hu : ‖u‖ = 1) :
    ‖star u.ofLp ⬝ᵥ (steeringVec N θ).ofLp‖ ≤ 1 := by
  have hinner : star u.ofLp ⬝ᵥ (steeringVec N θ).ofLp = ⟪u, steeringVec N θ⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  rw [hinner]
  calc
    ‖⟪u, steeringVec N θ⟫_ℂ‖ ≤ ‖u‖ * ‖steeringVec N θ‖ := norm_inner_le_norm _ _
    _ = 1 := by rw [hu, norm_steeringVec hN θ, mul_one]

private lemma norm_star_steeringVec_dotProduct_le {N : ℕ} (hN : 1 ≤ N) (θ : ℝ)
    (v : EuclideanSpace ℂ (Fin N)) (hv : ‖v‖ = 1) :
    ‖star (steeringVec N θ).ofLp ⬝ᵥ v.ofLp‖ ≤ 1 := by
  have hinner : star (steeringVec N θ).ofLp ⬝ᵥ v.ofLp = ⟪steeringVec N θ, v⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  rw [hinner]
  calc
    ‖⟪steeringVec N θ, v⟫_ℂ‖ ≤ ‖steeringVec N θ‖ * ‖v‖ := norm_inner_le_norm _ _
    _ = 1 := by rw [norm_steeringVec hN θ, hv, mul_one]

/-- Positive single-path on-grid recovery: when `M = 1` and the true upper-half-plane angles
equal grid angles `codebookAngle N_r j₀` and `codebookAngle N_t k₀` with
`l ∈ Metric.closedBall l_hat r`, `trueCodebookSubset` captures the exhaustive optimum. -/
theorem singlePath_grid_rate_recovery {N_t N_r : ℕ} (hNt : 1 ≤ N_t) (hNr : 1 ≤ N_r)
    {E_s σ_sq : ℝ} (hE : 0 ≤ E_s) (hσ : 0 < σ_sq) (α : Fin 1 → ℂ)
    (obs_UE l_UE l_hat_UE obs_BS l_BS l_hat_BS : EuclideanSpace ℝ (Fin 2))
    {r_UE r_BS : ℝ}
    (hy_UE_hat : obs_UE 1 < l_hat_UE 1) (hy_UE : obs_UE 1 < l_UE 1)
    (hr_UE0 : 0 ≤ r_UE) (hr_UE : r_UE < estDist obs_UE l_hat_UE)
    (hball_UE : l_UE ∈ Metric.closedBall l_hat_UE r_UE)
    (hy_BS_hat : obs_BS 1 < l_hat_BS 1) (hy_BS : obs_BS 1 < l_BS 1)
    (hr_BS0 : 0 ≤ r_BS) (hr_BS : r_BS < estDist obs_BS l_hat_BS)
    (hball_BS : l_BS ∈ Metric.closedBall l_hat_BS r_BS)
    {j₀ : Fin N_r} {k₀ : Fin N_t}
    (hθ_grid : estAngle obs_UE l_UE = codebookAngle N_r j₀)
    (hφ_grid : estAngle obs_BS l_BS = codebookAngle N_t k₀) :
    let H := channelMatrix N_t N_r 1 α ![estAngle obs_UE l_UE] ![estAngle obs_BS l_BS]
    trueReducedMaxRate hNt hNr E_s σ_sq H
        ![estAngle obs_UE l_hat_UE] ![estDist obs_UE l_hat_UE] ![r_UE]
        ![estAngle obs_BS l_hat_BS] ![estDist obs_BS l_hat_BS] ![r_BS] =
      exhaustiveMaxRate hNt hNr E_s σ_sq H := by
  dsimp only
  set θ := estAngle obs_UE l_UE
  set φ := estAngle obs_BS l_BS
  set H := channelMatrix N_t N_r 1 α ![θ] ![φ]
  have hdev_UE := abs_estAngle_sub_le_trueAngleMargin hy_UE_hat hy_UE hr_UE0 hr_UE hball_UE
  have hdev_BS := abs_estAngle_sub_le_trueAngleMargin hy_BS_hat hy_BS hr_BS0 hr_BS hball_BS
  change |θ - estAngle obs_UE l_hat_UE| ≤
      trueAngleMargin (estDist obs_UE l_hat_UE) r_UE at hdev_UE
  change |φ - estAngle obs_BS l_hat_BS| ≤
      trueAngleMargin (estDist obs_BS l_hat_BS) r_BS at hdev_BS
  rw [hθ_grid, abs_le] at hdev_UE
  rw [hφ_grid, abs_le] at hdev_BS
  have hj₀ : j₀ ∈ trueCodebookIdxSubset N_r (estAngle obs_UE l_hat_UE)
      (estDist obs_UE l_hat_UE) r_UE :=
    (mem_trueCodebookIdxSubset _ _ _ _ _).mpr ⟨by linarith [hdev_UE.1], by linarith [hdev_UE.2]⟩
  have hk₀ : k₀ ∈ trueCodebookIdxSubset N_t (estAngle obs_BS l_hat_BS)
      (estDist obs_BS l_hat_BS) r_BS :=
    (mem_trueCodebookIdxSubset _ _ _ _ _).mpr ⟨by linarith [hdev_BS.1], by linarith [hdev_BS.2]⟩
  have hgain_opt :
      ‖star (codebook N_r j₀).ofLp ⬝ᵥ (H *ᵥ (codebook N_t k₀).ofLp)‖ =
        Real.sqrt ((N_t * N_r : ℕ) : ℝ) * ‖α 0‖ := by
    rw [show H = channelMatrix N_t N_r 1 α ![θ] ![φ] from rfl,
      star_dotProduct_channelMatrix_mulVec, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero]
    rw [codebook_def, codebook_def, ← hθ_grid, ← hφ_grid,
      star_steeringVec_dotProduct_self hNr θ, star_steeringVec_dotProduct_self hNt φ]
    simp only [mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hgain_le : ∀ j : Fin N_r, ∀ k : Fin N_t,
      ‖star (codebook N_r j).ofLp ⬝ᵥ (H *ᵥ (codebook N_t k).ofLp)‖ ≤
        ‖star (codebook N_r j₀).ofLp ⬝ᵥ (H *ᵥ (codebook N_t k₀).ofLp)‖ := by
    intro j k
    rw [hgain_opt, show H = channelMatrix N_t N_r 1 α ![θ] ![φ] from rfl,
      star_dotProduct_channelMatrix_mulVec, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hu := norm_star_dotProduct_steeringVec_le hNr θ (codebook N_r j) (norm_codebook hNr j)
    have hv := norm_star_steeringVec_dotProduct_le hNt φ (codebook N_t k) (norm_codebook hNt k)
    have hnn : 0 ≤ Real.sqrt ((N_t * N_r : ℕ) : ℝ) * ‖α 0‖ := by positivity
    rw [← mul_assoc, ← mul_assoc]
    calc
      Real.sqrt ((N_t * N_r : ℕ) : ℝ) * ‖α 0‖ *
          ‖star (codebook N_r j).ofLp ⬝ᵥ (steeringVec N_r θ).ofLp‖ *
          ‖star (steeringVec N_t φ).ofLp ⬝ᵥ (codebook N_t k).ofLp‖
          ≤ Real.sqrt ((N_t * N_r : ℕ) : ℝ) * ‖α 0‖ * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hu hnn) hv (norm_nonneg _) (by positivity)
      _ = Real.sqrt ((N_t * N_r : ℕ) : ℝ) * ‖α 0‖ := by ring
  have hrate_le : ∀ j : Fin N_r, ∀ k : Fin N_t,
      downlinkRate E_s σ_sq H (codebook N_r j) (codebook N_t k) ≤
        downlinkRate E_s σ_sq H (codebook N_r j₀) (codebook N_t k₀) := by
    intro j k
    rw [downlinkRate_def, downlinkRate_def]
    have hsq : ‖star (codebook N_r j).ofLp ⬝ᵥ (H *ᵥ (codebook N_t k).ofLp)‖ ^ 2 ≤
        ‖star (codebook N_r j₀).ofLp ⬝ᵥ (H *ᵥ (codebook N_t k₀).ofLp)‖ ^ 2 := by
      have h1 := norm_nonneg (star (codebook N_r j).ofLp ⬝ᵥ (H *ᵥ (codebook N_t k).ofLp))
      nlinarith [hgain_le j k]
    have harg1 : 0 <
        1 + E_s * ‖star (codebook N_r j).ofLp ⬝ᵥ (H *ᵥ (codebook N_t k).ofLp)‖ ^ 2 / σ_sq := by
      positivity
    refine Real.logb_le_logb_of_le (by norm_num) harg1 ?_
    have hmul : E_s * ‖star (codebook N_r j).ofLp ⬝ᵥ (H *ᵥ (codebook N_t k).ofLp)‖ ^ 2 ≤
        E_s * ‖star (codebook N_r j₀).ofLp ⬝ᵥ (H *ᵥ (codebook N_t k₀).ofLp)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hE
    linarith [div_le_div_of_nonneg_right hmul hσ.le]
  have hmax : downlinkRate E_s σ_sq H (codebook N_r j₀) (codebook N_t k₀) =
      exhaustiveMaxRate hNt hNr E_s σ_sq H := by
    obtain ⟨p, hp⟩ := exists_eq_exhaustiveMaxRate hNt hNr E_s σ_sq H
    exact le_antisymm (downlinkRate_le_exhaustiveMaxRate hNt hNr E_s σ_sq H j₀ k₀)
      (hp ▸ hrate_le p.1 p.2)
  exact singlePath_rate_recovery hNt hNr hE hσ H _ _ _ _ _ _ hmax hj₀ hk₀

/-! ### Remark 1: Codebook Subset Size Monotonicity and Vanishing-Error Limit -/

/-- `paperCodebookIdxSubset` is monotone in the error radius `r`. -/
theorem paperCodebookIdxSubset_mono_radius (N : ℕ) {angleHat d r₁ r₂ : ℝ}
    (hd : 0 < d) (hφ : angleHat ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hr : r₁ ≤ r₂) :
    paperCodebookIdxSubset N angleHat d r₁ ⊆ paperCodebookIdxSubset N angleHat d r₂ := by
  intro k hk
  rw [mem_paperCodebookIdxSubset] at hk ⊢
  have hm := paperAngleMargin_mono_radius hd hφ hr
  exact ⟨by linarith [hk.1], by linarith [hk.2]⟩

/-- Cardinality of `paperCodebookSubset` is nondecreasing in the error radius `r`. -/
theorem paperCodebookSubset_card_mono_radius (N : ℕ) (hN : 1 ≤ N) {angleHat d r₁ r₂ : ℝ}
    (hd : 0 < d) (hφ : angleHat ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hr : r₁ ≤ r₂) :
    (paperCodebookSubset N hN angleHat d r₁).card ≤
      (paperCodebookSubset N hN angleHat d r₂).card := by
  rw [paperCodebookSubset_eq_image_codebook, paperCodebookSubset_eq_image_codebook]
  exact Finset.card_le_card
    (Finset.image_subset_image (paperCodebookIdxSubset_mono_radius N hd hφ hr))

/-- `trueCodebookIdxSubset` is monotone in the error radius `r`. -/
theorem trueCodebookIdxSubset_mono_radius (N : ℕ) {angleHat d r₁ r₂ : ℝ}
    (hd : 0 < d) (hr : r₁ ≤ r₂) :
    trueCodebookIdxSubset N angleHat d r₁ ⊆ trueCodebookIdxSubset N angleHat d r₂ := by
  intro k hk
  rw [mem_trueCodebookIdxSubset] at hk ⊢
  have hm := trueAngleMargin_mono_radius hd hr
  exact ⟨by linarith [hk.1], by linarith [hk.2]⟩

/-- Cardinality of `trueCodebookSubset` is nondecreasing in the error radius `r`. -/
theorem trueCodebookSubset_card_mono_radius (N : ℕ) (hN : 1 ≤ N) {angleHat d r₁ r₂ : ℝ}
    (hd : 0 < d) (hr : r₁ ≤ r₂) :
    (trueCodebookSubset N hN angleHat d r₁).card ≤
      (trueCodebookSubset N hN angleHat d r₂).card := by
  rw [trueCodebookSubset_eq_image_codebook, trueCodebookSubset_eq_image_codebook]
  exact Finset.card_le_card
    (Finset.image_subset_image (trueCodebookIdxSubset_mono_radius N hd hr))

/-- At zero error radius `r = 0`, `trueCodebookIdxSubset` contains at most one codebook index. -/
theorem trueCodebookIdxSubset_zero_card_le_one (N : ℕ) (angleHat d : ℝ) :
    (trueCodebookIdxSubset N angleHat d 0).card ≤ 1 := by
  by_cases hN : 2 ≤ N
  · rw [Finset.card_le_one]
    intro a ha b hb
    rw [mem_trueCodebookIdxSubset, trueAngleMargin_zero, sub_zero, add_zero] at ha hb
    exact (codebookAngle_strictMono hN).injective (by linarith)
  · have hlt : N ≤ 1 := by omega
    calc
      (trueCodebookIdxSubset N angleHat d 0).card ≤ (Finset.univ : Finset (Fin N)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = N := Finset.card_fin N
      _ ≤ 1 := hlt

/-- When `angleHat` is not an exact codebook grid angle and `0 < d`, `trueCodebookIdxSubset`
eventually vanishes as `r → 0⁺`. -/
theorem eventually_trueCodebookIdxSubset_eq_empty (N : ℕ) {angleHat d : ℝ}
    (_hd : 0 < d) (hnot : angleHat ∉ Set.range (codebookAngle N)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), trueCodebookIdxSubset N angleHat d r = ∅ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Filter.Eventually.of_forall fun r ↦ Finset.eq_empty_of_forall_notMem fun k ↦ k.elim0
  · have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    let ε : ℝ := Finset.univ.inf' hne fun k : Fin N ↦ |codebookAngle N k - angleHat|
    have hε_pos : 0 < ε :=
      (Finset.lt_inf'_iff hne).mpr fun k _ ↦ abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ hnot ⟨k, heq⟩)
    have htend : Filter.Tendsto (fun r ↦ trueAngleMargin d r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hdiv : Filter.Tendsto (fun r : ℝ ↦ r / d) (𝓝 (0 : ℝ)) (𝓝 (0 / d)) :=
        (continuous_id.div_const d).continuousAt.tendsto
      rw [zero_div] at hdiv
      have hcomp := (Real.continuous_arcsin.continuousAt.tendsto.comp hdiv).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rw [Real.arcsin_zero] at hcomp
      simpa [Function.comp_def, ← trueAngleMargin_def] using hcomp
    filter_upwards [htend.eventually (Iio_mem_nhds hε_pos)] with r hr
    rw [Finset.eq_empty_iff_forall_notMem]
    intro k hk
    rw [mem_trueCodebookIdxSubset] at hk
    have hle : |codebookAngle N k - angleHat| ≤ trueAngleMargin d r :=
      abs_le.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩
    have hinf : ε ≤ |codebookAngle N k - angleHat| := Finset.inf'_le _ (Finset.mem_univ k)
    linarith

/-- Cardinality version of Remark 1's vanishing-error limit: when `angleHat` is not an exact
codebook grid angle and `0 < d`, `(trueCodebookIdxSubset N angleHat d r).card = 0` eventually as
`r → 0⁺`. -/
theorem eventually_trueCodebookIdxSubset_eq_zero (N : ℕ) {angleHat d : ℝ}
    (hd : 0 < d) (hnot : angleHat ∉ Set.range (codebookAngle N)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (trueCodebookIdxSubset N angleHat d r).card = 0 := by
  filter_upwards [eventually_trueCodebookIdxSubset_eq_empty N hd hnot] with r hr
  simp [hr]

end

end Papers.arxiv_1907_02197

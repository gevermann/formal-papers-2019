module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Cañulef-Aguilar, Duvan Henao,
   "Hölder estimates for the Neumann problem in a domain with holes and a relation formula
   between the Dirichlet and Neumann problems", arXiv:1906.09110 (v1),
   https://arxiv.org/abs/1906.09110. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1906_09110.Defs
public import Papers.arxiv_1906_09110.InteriorHarmonicCutoff
public import Papers.arxiv_1906_09110.AnnularTraceAndPoincare
public import Papers.arxiv_1906_09110.NeumannEnergyAndL1
public import Papers.arxiv_1906_09110.CollarRegularity
public import Papers.arxiv_1906_09110.HoledCollarRegularity

/-!
# Global `C^{2,α}` Regularity for the Neumann Problem in a Holed Domain

This module completes the formalization of Cañulef-Aguilar and Henao (`arXiv:1906.09110`),
establishing the interior `L∞` and `C^{2,α}` estimates away from all boundary components
(Proposition 5.9, `prop14`) and combining them with the collar estimates of
`HoledCollarRegularity` (Propositions 5.8 and 5.12) via radial-projection gluing to prove the
global `C^{2,α}(E)` Neumann estimates (Theorem 5.6, `thm1`, and Theorem 1.1,
`finalthm`).

## Main declarations

* `Papers.arxiv_1906_09110.neumann_interior_regularity`,
  `Papers.arxiv_1906_09110.neumann_interior_deriv_regularity`: Proposition 5.9 (`prop14`),
  interior `L∞` and `C^{2,α}` bounds on `E' = B(z₀, r₀ - d/3) \ ⋃_{k=1}^n B(z_k, r_k + d/3)`.
* `Papers.arxiv_1906_09110.neumann_holed_domain_c2_holder_l1`,
  `Papers.arxiv_1906_09110.neumann_holed_domain_c2_holder_with_B`,
  `Papers.arxiv_1906_09110.neumann_holed_domain_c2_holder`: Theorem 5.6 (`thm1`) and
  Theorem 1.1 (`finalthm`).

## Source correspondence

* Section 1.1, Theorem 1.1 (`finalthm`, lines 216–223 of `holder1906.tex`)
* Sections 5.3–5.4, Proposition 5.9 (`prop14`, lines 1037–1055) and Theorem 5.6 (`thm1`,
  lines 1104–1114)

## Formalization notes

* Proposition 5.12 (`prop17`, `HoledCollarRegularity`) uses the repaired outer-collar Green's
  representation `annulus_neumann_green_repr_outer` (`prop15`, see `README.md`).
-/

public section

noncomputable section

namespace Papers.arxiv_1906_09110

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set
open scoped ContDiff Gradient Interval NNReal RealInnerProductSpace Topology

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-! ### Proposition 5.9 (`prop14`): Interior Regularity Away from All Boundaries -/

private noncomputable def holedInteriorOpen (E : HoledDomain) : Set R2 :=
  Metric.ball E.z₀ (E.r₀ - E.d / 3) \ ⋃ k : Fin E.n, Metric.ball (E.z k) (E.r k + E.d / 3)

private noncomputable def holedInteriorClosed (E : HoledDomain) : Set R2 :=
  Metric.closedBall E.z₀ (E.r₀ - E.d / 3) \ ⋃ k : Fin E.n, Metric.ball (E.z k) (E.r k + E.d / 3)

private noncomputable def holedInteriorBuffer (E : HoledDomain) : Set R2 :=
  Metric.ball E.z₀ (E.r₀ - E.d / 6) \ ⋃ k : Fin E.n, Metric.closedBall (E.z k) (E.r k + E.d / 6)

private noncomputable def segPt (x y : R2) (t : ℝ) : R2 :=
  x + t • (y - x)

private lemma holedInterior_geom (E : HoledDomain) :
    holedInteriorOpen E ⊆ holedInteriorClosed E ∧
    holedInteriorClosed E ⊆ holedInteriorBuffer E ∧
    IsOpen (holedInteriorBuffer E) ∧
    (∀ z ∈ holedInteriorBuffer E, Metric.ball z (E.d / 6) ⊆ E.domain) ∧
    (∀ k : Fin E.n, Metric.sphere (E.z k) (E.r k + E.d / 3) ⊆ holedInteriorOpen E) ∧
    Metric.sphere E.z₀ (E.r₀ - E.d / 3) ⊆ holedInteriorClosed E ∧
    (∀ k : Fin E.n,
      annulusSet (E.z k) (E.r k + E.d / 6) (E.r k + E.d / 2) ⊆ holedInteriorBuffer E) ∧
    (holedInteriorOpen E).Nonempty := by
  have h1 : holedInteriorOpen E ⊆ holedInteriorClosed E :=
    sdiff_subset_sdiff Metric.ball_subset_closedBall Subset.rfl
  have h2 : holedInteriorClosed E ⊆ holedInteriorBuffer E := fun x hx ↦ by
    simp only [holedInteriorClosed, holedInteriorBuffer, Set.mem_sdiff, Metric.mem_closedBall,
      Metric.mem_ball, mem_iUnion, not_exists, not_lt, not_le] at hx ⊢
    exact ⟨by linarith [hx.1, E.hd_pos], fun k ↦ by linarith [hx.2 k, E.hd_pos]⟩
  have h3 : IsOpen (holedInteriorBuffer E) :=
    Metric.isOpen_ball.sdiff (isClosed_iUnion_of_finite fun _ ↦ Metric.isClosed_closedBall)
  have h4 : ∀ z ∈ holedInteriorBuffer E, Metric.ball z (E.d / 6) ⊆ E.domain := fun z hz w hw ↦ by
    simp only [holedInteriorBuffer, Set.mem_sdiff, Metric.mem_ball, mem_iUnion,
      Metric.mem_closedBall, not_exists, not_le] at hz
    rw [Metric.mem_ball] at hw
    rw [E.domain_def, Set.mem_sdiff, Metric.mem_ball]
    refine ⟨by linarith [dist_triangle w z E.z₀], ?_⟩
    simp only [mem_iUnion, Metric.mem_closedBall, not_exists, not_le]
    intro k; linarith [hz.2 k, dist_triangle z w (E.z k), dist_comm z w]
  have h5 : ∀ k : Fin E.n, Metric.sphere (E.z k) (E.r k + E.d / 3) ⊆ holedInteriorOpen E :=
    fun k x hx ↦ by
      rw [Metric.mem_sphere] at hx
      simp only [holedInteriorOpen, Set.mem_sdiff, Metric.mem_ball, mem_iUnion, not_exists, not_lt]
      refine ⟨by linarith [dist_triangle x (E.z k) E.z₀, holedDomain_center_dist_le E k, E.hd_pos],
        fun j ↦ ?_⟩
      by_cases hjk : j = k
      · subst hjk; exact hx.ge
      · have hsep := holedDomain_holes_sep_centers E hjk
        linarith [dist_triangle (E.z j) x (E.z k), dist_comm (E.z j) x, E.hd_pos]
  have h6 : Metric.sphere E.z₀ (E.r₀ - E.d / 3) ⊆ holedInteriorClosed E := fun x hx ↦ by
    rw [Metric.mem_sphere] at hx
    simp only [holedInteriorClosed, Set.mem_sdiff, Metric.mem_closedBall, mem_iUnion,
      Metric.mem_ball, not_exists, not_lt]
    exact ⟨hx.le, fun k ↦ by
      linarith [dist_triangle x (E.z k) E.z₀, holedDomain_center_dist_le E k, E.hd_pos]⟩
  have h7 : ∀ k : Fin E.n,
      annulusSet (E.z k) (E.r k + E.d / 6) (E.r k + E.d / 2) ⊆ holedInteriorBuffer E :=
    fun k x hx ↦ by
      rw [mem_annulusSet_iff] at hx
      simp only [holedInteriorBuffer, Set.mem_sdiff, Metric.mem_ball, mem_iUnion,
        Metric.mem_closedBall, not_exists, not_le]
      refine ⟨by linarith [dist_triangle x (E.z k) E.z₀, holedDomain_center_dist_le E k, E.hd_pos],
        fun j ↦ ?_⟩
      by_cases hjk : j = k
      · subst hjk; exact hx.1
      · have hsep := holedDomain_holes_sep_centers E hjk
        linarith [dist_triangle (E.z j) x (E.z k), dist_comm (E.z j) x, E.hd_pos]
  let k₀ : Fin E.n := ⟨0, E.hn_pos⟩
  obtain ⟨p₀, hp₀⟩ := sphere_nonempty_of_nonneg _
    (by linarith [E.r_pos k₀, E.hd_pos] : 0 ≤ E.r k₀ + E.d / 3)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, ⟨p₀, h5 k₀ hp₀⟩⟩

private lemma lipschitz_on_holedInteriorClosed {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {E : HoledDomain} {M : ℝ} (hM : 0 ≤ M) {G : R2 → F}
    (hG_cd : ContDiffOn ℝ 1 G (holedInteriorBuffer E))
    (hG_grad : ∀ z ∈ holedInteriorBuffer E, ‖fderiv ℝ G z‖ ≤ M) :
    ∀ x ∈ holedInteriorClosed E, ∀ y ∈ holedInteriorClosed E,
      ‖G y - G x‖ ≤ (1 + 2 * Real.pi) * M * dist x y := by
  obtain ⟨h1, h2, hU_open, _, h5, _, h7, _⟩ := holedInterior_geom E
  have hsphere : ∀ k : Fin E.n, ∀ p ∈ Metric.sphere (E.z k) (E.r k + E.d / 3),
      ∀ q ∈ Metric.sphere (E.z k) (E.r k + E.d / 3),
      ‖G q - G p‖ ≤ (1 + 2 * Real.pi) * M * dist p q := fun k p hp q hq ↦ by
    let R₁ := E.r k + E.d / 6; let R₂ := E.r k + E.d / 2
    have hR₁ : 0 < R₁ := by dsimp [R₁]; linarith [E.r_pos k, E.hd_pos]
    have hrat : R₂ / R₁ ≤ 4 :=
      (div_le_iff₀ hR₁).mpr (by dsimp [R₁, R₂]; linarith [E.r_pos k, E.hd_pos])
    let G₀ : R2 → F := fun w ↦ G (E.z k + w)
    have hmaps : MapsTo (fun w ↦ E.z k + w) (annulusSet 0 R₁ R₂) (holedInteriorBuffer E) :=
      fun w hw ↦ h7 k ((add_mem_annulusSet_iff (E.z k) w R₁ R₂).mpr hw)
    have hG₀_cd : ContDiffOn ℝ 1 G₀ (annulusSet 0 R₁ R₂) :=
      hG_cd.comp (contDiff_const.add contDiff_id).contDiffOn hmaps
    have hG₀_grad : ∀ w ∈ annulusSet 0 R₁ R₂, ‖fderiv ℝ G₀ w‖ ≤ M := fun w hw ↦ by
      have hd : DifferentiableAt ℝ G (E.z k + w) :=
        (hG_cd.differentiableOn one_ne_zero (E.z k + w) (hmaps hw)).differentiableAt
          (hU_open.mem_nhds (hmaps hw))
      dsimp only [G₀]
      rw [fderiv_translate_eq (E.z k) hd]
      exact hG_grad _ (hmaps hw)
    have hp0 : p - E.z k ∈ annulusSet 0 R₁ R₂ := by
      rw [mem_annulusSet_iff, dist_zero_right, ← dist_eq_norm, Metric.mem_sphere.mp hp]
      dsimp [R₁, R₂]; constructor <;> linarith [E.hd_pos]
    have hq0 : q - E.z k ∈ annulusSet 0 R₁ R₂ := by
      rw [mem_annulusSet_iff, dist_zero_right, ← dist_eq_norm, Metric.mem_sphere.mp hq]
      dsimp [R₁, R₂]; constructor <;> linarith [E.hd_pos]
    have hann := norm_sub_le_of_norm_fderiv_le_annulus hR₁ hM hG₀_cd hG₀_grad hp0 hq0
    have hsub_pq : (q - E.z k) - (p - E.z k) = q - p := sub_sub_sub_cancel_right q p (E.z k)
    have hp_eq : G₀ (p - E.z k) = G p := by simp [G₀]
    have hq_eq : G₀ (q - E.z k) = G q := by simp [G₀]
    rw [hp_eq, hq_eq, hsub_pq, ← dist_eq_norm q p, dist_comm q p] at hann
    have hfac : M * (1 + (R₂ / R₁) * (Real.pi / 2)) ≤ (1 + 2 * Real.pi) * M := by
      have : (R₂ / R₁) * (Real.pi / 2) ≤ 4 * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_right hrat (by positivity)
      nlinarith [Real.pi_pos]
    exact hann.trans (mul_le_mul_of_nonneg_right hfac dist_nonneg)
  have hseg_dist : ∀ (a b : R2) (s t : ℝ), dist (segPt a b s) (segPt a b t) = |s - t| * dist a b :=
    fun a b s t ↦ by
      dsimp [segPt]
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
        ← dist_eq_norm, dist_comm b a]
  suffices hind : ∀ (n_c : ℕ) (S : Finset (Fin E.n)), S.card = n_c →
      ∀ x ∈ holedInteriorClosed E, ∀ y ∈ holedInteriorClosed E,
      (∀ j ∉ S, ∀ s ∈ Icc (0 : ℝ) 1, E.r j + E.d / 3 ≤ dist (segPt x y s) (E.z j)) →
      ‖G y - G x‖ ≤ (1 + 2 * Real.pi) * M * dist x y by
    intro x hx y hy
    exact hind (Finset.univ : Finset (Fin E.n)).card Finset.univ rfl x hx y hy
      fun j hj ↦ (hj (Finset.mem_univ j)).elim
  intro n_c
  induction n_c using Nat.strong_induction_on with
  | ind n_c ih =>
    intro S hcard x hx y hy hmiss
    classical
    by_cases hall : ∀ k ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, E.r k + E.d / 3 ≤ dist (segPt x y s) (E.z k)
    · have hseg_U : ∀ t ∈ Icc (0 : ℝ) 1, segPt x y t ∈ holedInteriorBuffer E := fun t ht ↦ by
        apply h2
        refine ⟨?_, ?_⟩
        · have hconv : segPt x y t = (1 - t) • x + t • y := by dsimp [segPt]; module
          rw [hconv]
          exact (convex_closedBall E.z₀ (E.r₀ - E.d / 3)) hx.1 hy.1
            (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
        · simp only [mem_iUnion, Metric.mem_ball, not_exists, not_lt]
          intro j
          by_cases hj : j ∈ S
          · exact hall j hj t ht
          · exact hmiss j hj t ht
      have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun s ↦ G (segPt x y s))
            (fderiv ℝ G (segPt x y t) (y - x)) (Icc 0 1) t := fun t ht ↦ by
        have hdG : DifferentiableAt ℝ G (segPt x y t) :=
          (hG_cd.differentiableOn one_ne_zero _ (hseg_U t ht)).differentiableAt
            (hU_open.mem_nhds (hseg_U t ht))
        have hd_seg : HasDerivAt (segPt x y) (y - x) t := by
          unfold segPt
          simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
        exact (hdG.hasFDerivAt.comp_hasDerivAt t hd_seg).hasDerivWithinAt
      have hnorm_d : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ G (segPt x y t) (y - x)‖ ≤ M * dist x y :=
        fun t ht ↦ ((fderiv ℝ G (segPt x y t)).le_opNorm (y - x)).trans (by
          rw [← dist_eq_norm, dist_comm y x]
          exact mul_le_mul_of_nonneg_right (hG_grad _ (hseg_U t ht)) dist_nonneg)
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hnorm_d
        (convex_Icc (0 : ℝ) 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      have h0 : segPt x y 0 = x := by simp [segPt]
      have h1_pt : segPt x y 1 = y := by simp [segPt]
      rw [h0, h1_pt, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 0), sub_zero, mul_one] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_right
        (by nlinarith [Real.pi_pos] : M ≤ (1 + 2 * Real.pi) * M) dist_nonneg)
    · push Not at hall
      obtain ⟨k, hkS, s₀, hs₀, hlt_s₀⟩ := hall
      let r_k := E.r k + E.d / 3
      let φ : ℝ → ℝ := fun t ↦ dist (segPt x y t) (E.z k)
      have hφ_cont : Continuous φ := by
        dsimp [φ, segPt]; fun_prop
      have hφ0 : r_k ≤ φ 0 := by
        have hx2 := hx.2
        simp only [mem_iUnion, Metric.mem_ball, not_exists, not_lt] at hx2
        simpa [φ, segPt, r_k] using hx2 k
      have hφ1 : r_k ≤ φ 1 := by
        have hy2 := hy.2
        simp only [mem_iUnion, Metric.mem_ball, not_exists, not_lt] at hy2
        simpa [φ, segPt, r_k] using hy2 k
      let T : Set ℝ := Icc (0 : ℝ) 1 ∩ {t | φ t ≤ r_k}
      have hT_cpt : IsCompact T := isCompact_Icc.inter_right (isClosed_le hφ_cont continuous_const)
      have hT_ne : T.Nonempty := ⟨s₀, hs₀, hlt_s₀.le⟩
      obtain ⟨t₁, ht₁_T, ht₁_min⟩ := hT_cpt.exists_isMinOn hT_ne continuousOn_id
      obtain ⟨t₂, ht₂_T, ht₂_max⟩ := hT_cpt.exists_isMaxOn hT_ne continuousOn_id
      have ht₁_le_s₀ : t₁ ≤ s₀ := isMinOn_iff.mp ht₁_min s₀ ⟨hs₀, hlt_s₀.le⟩
      have hs₀_le_t₂ : s₀ ≤ t₂ := isMaxOn_iff.mp ht₂_max s₀ ⟨hs₀, hlt_s₀.le⟩
      have ht₁_le_t₂ : t₁ ≤ t₂ := ht₁_le_s₀.trans hs₀_le_t₂
      have hφ_t₁ : φ t₁ = r_k := by
        refine le_antisymm ht₁_T.2 ?_
        by_contra hlt; push Not at hlt
        obtain ⟨c, hc_Icc, hc_eq⟩ := intermediate_value_Icc' ht₁_T.1.1 hφ_cont.continuousOn
          ⟨hlt.le, hφ0⟩
        have hc_T : c ∈ T := ⟨⟨hc_Icc.1, hc_Icc.2.trans ht₁_T.1.2⟩, hc_eq.le⟩
        have ht₁_le_c : t₁ ≤ c := isMinOn_iff.mp ht₁_min c hc_T
        have hc_eq_t₁ : c = t₁ := le_antisymm hc_Icc.2 ht₁_le_c
        linarith [hc_eq_t₁ ▸ hc_eq]
      have hφ_t₂ : φ t₂ = r_k := by
        refine le_antisymm ht₂_T.2 ?_
        by_contra hlt; push Not at hlt
        obtain ⟨c, hc_Icc, hc_eq⟩ := intermediate_value_Icc ht₂_T.1.2 hφ_cont.continuousOn
          ⟨hlt.le, hφ1⟩
        have hc_T : c ∈ T := ⟨⟨ht₂_T.1.1.trans hc_Icc.1, hc_Icc.2⟩, hc_eq.le⟩
        have hc_le_t₂ : c ≤ t₂ := isMaxOn_iff.mp ht₂_max c hc_T
        have hc_eq_t₂ : c = t₂ := le_antisymm hc_le_t₂ hc_Icc.1
        linarith [hc_eq_t₂ ▸ hc_eq]
      let p₁ := segPt x y t₁; let p₂ := segPt x y t₂
      have hp₁_sp : p₁ ∈ Metric.sphere (E.z k) r_k := Metric.mem_sphere.mpr hφ_t₁
      have hp₂_sp : p₂ ∈ Metric.sphere (E.z k) r_k := Metric.mem_sphere.mpr hφ_t₂
      have hp₁_cl : p₁ ∈ holedInteriorClosed E := h1 (h5 k hp₁_sp)
      have hp₂_cl : p₂ ∈ holedInteriorClosed E := h1 (h5 k hp₂_sp)
      have hcard_lt : (S.erase k).card < n_c := hcard ▸ Finset.card_erase_lt_of_mem hkS
      have hseg1_eq : ∀ s : ℝ, segPt x p₁ s = segPt x y (s * t₁) := fun s ↦ by
        dsimp [p₁, segPt]; module
      have hseg2_eq : ∀ s : ℝ, segPt p₂ y s = segPt x y ((1 - s) * t₂ + s) := fun s ↦ by
        dsimp [p₂, segPt]; module
      have hmiss1 : ∀ j ∉ S.erase k, ∀ s ∈ Icc (0 : ℝ) 1,
          E.r j + E.d / 3 ≤ dist (segPt x p₁ s) (E.z j) := fun j hj s hs ↦ by
        rw [hseg1_eq]
        have hst_Icc : s * t₁ ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg hs.1 ht₁_T.1.1, (mul_le_of_le_one_left ht₁_T.1.1 hs.2).trans ht₁_T.1.2⟩
        by_cases hjk : j = k
        · subst hjk
          rcases eq_or_lt_of_le (mul_le_of_le_one_left ht₁_T.1.1 hs.2) with heq | hlt
          · rw [heq]; exact hφ_t₁.ge
          · by_contra hlt_φ; push Not at hlt_φ
            exact not_le_of_gt hlt (isMinOn_iff.mp ht₁_min (s * t₁) ⟨hst_Icc, hlt_φ.le⟩)
        · exact hmiss j (fun hS ↦ hj (Finset.mem_erase.mpr ⟨hjk, hS⟩)) (s * t₁) hst_Icc
      have hmiss2 : ∀ j ∉ S.erase k, ∀ s ∈ Icc (0 : ℝ) 1,
          E.r j + E.d / 3 ≤ dist (segPt p₂ y s) (E.z j) := fun j hj s hs ↦ by
        rw [hseg2_eq]
        let τ := (1 - s) * t₂ + s
        have hτ_ge : t₂ ≤ τ := by dsimp [τ]; nlinarith [hs.1, ht₂_T.1.2]
        have hτ_le : τ ≤ 1 := by dsimp [τ]; nlinarith [hs.2, ht₂_T.1.2]
        have hτ_Icc : τ ∈ Icc (0 : ℝ) 1 := ⟨ht₂_T.1.1.trans hτ_ge, hτ_le⟩
        by_cases hjk : j = k
        · subst hjk
          rcases eq_or_lt_of_le hτ_ge with heq | hgt
          · change E.r j + E.d / 3 ≤ φ τ
            rw [← heq]; exact hφ_t₂.ge
          · by_contra hlt_φ; push Not at hlt_φ
            exact not_le_of_gt hgt (isMaxOn_iff.mp ht₂_max τ ⟨hτ_Icc, hlt_φ.le⟩)
        · exact hmiss j (fun hS ↦ hj (Finset.mem_erase.mpr ⟨hjk, hS⟩)) τ hτ_Icc
      have hb1 := ih (S.erase k).card hcard_lt (S.erase k) rfl x hx p₁ hp₁_cl hmiss1
      have hb2 := hsphere k p₁ hp₁_sp p₂ hp₂_sp
      have hb3 := ih (S.erase k).card hcard_lt (S.erase k) rfl p₂ hp₂_cl y hy hmiss2
      have hd_sum : dist x p₁ + dist p₁ p₂ + dist p₂ y = dist x y := by
        have hx_seg : x = segPt x y 0 := by simp [segPt]
        have hy_seg : y = segPt x y 1 := by simp [segPt]
        have hd1 : dist x p₁ = t₁ * dist x y := by
          conv_lhs => rw [hx_seg]
          rw [hseg_dist, zero_sub, abs_neg, abs_of_nonneg ht₁_T.1.1]
        have hd2 : dist p₁ p₂ = (t₂ - t₁) * dist x y := by
          rw [hseg_dist, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht₁_le_t₂)]
        have hd3 : dist p₂ y = (1 - t₂) * dist x y := by
          conv_lhs => arg 2; rw [hy_seg]
          rw [hseg_dist, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht₂_T.1.2)]
        rw [hd1, hd2, hd3]; ring
      calc ‖G y - G x‖
          = ‖(G p₁ - G x) + (G p₂ - G p₁) + (G y - G p₂)‖ := by abel_nf
        _ ≤ ‖G p₁ - G x‖ + ‖G p₂ - G p₁‖ + ‖G y - G p₂‖ := by
            linarith [norm_add_le (G p₁ - G x + (G p₂ - G p₁)) (G y - G p₂),
              norm_add_le (G p₁ - G x) (G p₂ - G p₁)]
        _ ≤ (1 + 2 * Real.pi) * M * dist x p₁ + (1 + 2 * Real.pi) * M * dist p₁ p₂ +
              (1 + 2 * Real.pi) * M * dist p₂ y := add_le_add (add_le_add hb1 hb2) hb3
        _ = (1 + 2 * Real.pi) * M * (dist x p₁ + dist p₁ p₂ + dist p₂ y) := by ring
        _ = (1 + 2 * Real.pi) * M * dist x y := by rw [hd_sum]

/-- Interior `L∞(E')` bounds for arbitrary derivative order `m : ℕ` (`prop14`, line 1043 of
`holder1906.tex`) in terms of `‖u‖_{L¹(E)}` and `B(E) ‖g‖_{∞(∂E)}`. -/
theorem neumann_interior_deriv_regularity (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : HoledDomain),
      let E' := Metric.ball E.z₀ (E.r₀ - E.d / 3) \
        ⋃ k : Fin E.n, Metric.ball (E.z k) (E.r k + E.d / 3)
      (∀ {u : R2 → ℝ}, HarmonicOnNhd u E.domain → IntegrableOn u E.domain →
        supNormOn (iteratedFDeriv ℝ m u) E' ≤
          C * E.d ^ (-(2 : ℝ) - m) * ∫ x in E.domain, ‖u x‖) ∧
      (∀ {g u : R2 → ℝ}, ContinuousOn g E.boundary → IsNeumannSolution E g u →
        supNormOn (iteratedFDeriv ℝ m u) E' ≤
          C * E.geomConstantB * E.d ^ (-(2 : ℝ) - m) * supNormOn g E.boundary) := by
  obtain ⟨C_m, hCm, hball⟩ := harmonic_ball_deriv_le_l1 m
  obtain ⟨C_L, hCL, hl1⟩ := neumann_holed_l1_bound
  let C₁ : ℝ := C_m * 6 ^ ((2 : ℝ) + m)
  let C : ℝ := C₁ * max C_L 1
  have hC1_le : C₁ ≤ C := le_mul_of_one_le_right (by dsimp [C₁]; positivity) (le_max_right _ _)
  have hCL_le : C₁ * C_L ≤ C := mul_le_mul_of_nonneg_left (le_max_left _ _)
    (by dsimp [C₁]; positivity)
  refine ⟨C, by dsimp [C, C₁]; positivity, fun E ↦ ?_⟩
  dsimp only
  obtain ⟨h1, h2, _, h4, _, _, _, hE'_ne⟩ := holedInterior_geom E
  have hl1_part : ∀ {u : R2 → ℝ}, HarmonicOnNhd u E.domain → IntegrableOn u E.domain →
      supNormOn (iteratedFDeriv ℝ m u) (holedInteriorOpen E) ≤
        C₁ * E.d ^ (-(2 : ℝ) - m) * ∫ x in E.domain, ‖u x‖ := fun {u} hu hu_int ↦ by
    refine supNormOn_le hE'_ne fun y hy ↦ ?_
    have hy_U : y ∈ holedInteriorBuffer E := h2 (h1 hy)
    have hb_sub : Metric.ball y (E.d / 6) ⊆ E.domain := h4 y hy_U
    have hd6 : 0 < E.d / 6 := by linarith [E.hd_pos]
    have hb := hball y hd6 (hu.mono hb_sub)
      (hu_int.mono_set hb_sub) y (Metric.mem_closedBall_self (by positivity))
    have hint_le : (∫ z in Metric.ball y (E.d / 6), ‖u z‖) ≤ ∫ x in E.domain, ‖u x‖ :=
      setIntegral_mono_set hu_int.norm (ae_of_all _ fun _ ↦ norm_nonneg _) hb_sub.eventuallySubset
    have hd_pow : (E.d / 6) ^ (-(2 : ℝ) - m) = 6 ^ ((2 : ℝ) + m) * E.d ^ (-(2 : ℝ) - m) := by
      rw [div_eq_mul_inv, Real.mul_rpow E.hd_pos.le (by positivity),
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
        show -(-(2 : ℝ) - m) = (2 : ℝ) + m by ring, mul_comm]
    calc ‖iteratedFDeriv ℝ m u y‖
        ≤ C_m * (E.d / 6) ^ (-(2 : ℝ) - m) * ∫ z in Metric.ball y (E.d / 6), ‖u z‖ := hb
      _ ≤ C_m * (E.d / 6) ^ (-(2 : ℝ) - m) * ∫ x in E.domain, ‖u x‖ :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = C₁ * E.d ^ (-(2 : ℝ) - m) * ∫ x in E.domain, ‖u x‖ := by
          rw [hd_pow]; dsimp [C₁]; ring
  refine ⟨fun {u} hu hu_int ↦ (hl1_part hu hu_int).trans ?_, fun {g u} hg hu ↦ ?_⟩
  · have hI_nn : 0 ≤ ∫ x in E.domain, ‖u x‖ := integral_nonneg fun _ ↦ norm_nonneg _
    have hd_nn : 0 ≤ E.d ^ (-(2 : ℝ) - m) := Real.rpow_nonneg E.hd_pos.le _
    gcongr
  · obtain ⟨hu_harm, hu_c2, _, _, _, _⟩ := (isNeumannSolution_iff E g u).mp hu
    have hu_int : IntegrableOn u E.domain :=
      (hu_c2.continuousOn.integrableOn_compact
        (isCompact_closure_holedDomain E)).mono_set subset_closure
    have hI_le := hl1 E hg hu
    have hd_nn : 0 ≤ E.d ^ (-(2 : ℝ) - m) := Real.rpow_nonneg E.hd_pos.le _
    have hbd_ne : E.boundary.Nonempty := by
      obtain ⟨y, hy⟩ := sphere_nonempty_of_nonneg _ E.r₀_pos.le
      exact ⟨y, by rw [E.boundary_def]; exact Or.inl hy⟩
    have hsg_nn : 0 ≤ supNormOn g E.boundary := supNormOn_nonneg hbd_ne
    have hB_nn : 0 ≤ E.geomConstantB := geomConstantB_nonneg E
    calc supNormOn (iteratedFDeriv ℝ m u) (holedInteriorOpen E)
        ≤ C₁ * E.d ^ (-(2 : ℝ) - m) * (C_L * E.geomConstantB * supNormOn g E.boundary) :=
          (hl1_part hu_harm hu_int).trans (by gcongr)
      _ = (C₁ * C_L) * (E.geomConstantB * E.d ^ (-(2 : ℝ) - m) * supNormOn g E.boundary) := by ring
      _ ≤ C * (E.geomConstantB * E.d ^ (-(2 : ℝ) - m) * supNormOn g E.boundary) := by gcongr
      _ = C * E.geomConstantB * E.d ^ (-(2 : ℝ) - m) * supNormOn g E.boundary := by ring

private lemma harmonic_interior_closed_holder {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : HoledDomain) {u : R2 → ℝ},
      HarmonicOnNhd u E.domain → IntegrableOn u E.domain →
      let E'_cl := holedInteriorClosed E
      let I_u := ∫ x in E.domain, ‖u x‖
      (∀ y ∈ E'_cl, ‖u y‖ ≤ C * E.d ^ (-2 : ℝ) * I_u) ∧
      (∀ y ∈ E'_cl, ‖fderiv ℝ u y‖ ≤ C * E.d ^ (-3 : ℝ) * I_u) ∧
      (∀ y ∈ E'_cl, ‖iteratedFDeriv ℝ 2 u y‖ ≤ C * E.d ^ (-4 : ℝ) * I_u) ∧
      (∀ x ∈ E'_cl, ∀ y ∈ E'_cl,
        dist (u x) (u y) ≤ C * E.d ^ (-3 : ℝ) * E.r₀ ^ (1 - (α : ℝ)) * I_u * dist x y ^ (α : ℝ)) ∧
      (∀ x ∈ E'_cl, ∀ y ∈ E'_cl,
        dist (fderiv ℝ u x) (fderiv ℝ u y) ≤
          C * E.d ^ (-4 : ℝ) * E.r₀ ^ (1 - (α : ℝ)) * I_u * dist x y ^ (α : ℝ)) ∧
      (∀ x ∈ E'_cl, ∀ y ∈ E'_cl,
        dist (iteratedFDeriv ℝ 2 u x) (iteratedFDeriv ℝ 2 u y) ≤
          C * E.d ^ (-5 : ℝ) * E.r₀ ^ (1 - (α : ℝ)) * I_u * dist x y ^ (α : ℝ)) := by
  obtain ⟨C₀, hC₀, hb0⟩ := harmonic_ball_deriv_le_l1 0
  obtain ⟨C₁, hC₁, hb1⟩ := harmonic_ball_deriv_le_l1 1
  obtain ⟨C₂, hC₂, hb2⟩ := harmonic_ball_deriv_le_l1 2
  obtain ⟨C₃, hC₃, hb3⟩ := harmonic_ball_deriv_le_l1 3
  let K : ℝ := max (max (C₀ * 6 ^ (2 : ℝ)) (C₁ * 6 ^ (3 : ℝ)))
    (max (C₂ * 6 ^ (4 : ℝ)) (C₃ * 6 ^ (5 : ℝ)))
  let C : ℝ := 2 * (1 + 2 * Real.pi) * K + 1
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity)
    ((le_max_left _ _).trans (le_max_left _ _))
  have hK_le_C : K ≤ C := by dsimp [C]; nlinarith [Real.pi_pos, hK_pos]
  refine ⟨C, by dsimp [C]; positivity, fun E {u} hu hu_int ↦ ?_⟩
  dsimp only
  obtain ⟨_, h2, _, h4, _, _, _, _⟩ := holedInterior_geom E
  have hd_pos_E : 0 < E.d := E.hd_pos
  have hr₀_pos_E : 0 < E.r₀ := E.r₀_pos
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hI_nn : 0 ≤ ∫ x in E.domain, ‖u x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hpt_U : ∀ z ∈ holedInteriorBuffer E,
      ‖u z‖ ≤ K * E.d ^ (-2 : ℝ) * (∫ x in E.domain, ‖u x‖) ∧
      ‖fderiv ℝ u z‖ ≤ K * E.d ^ (-3 : ℝ) * (∫ x in E.domain, ‖u x‖) ∧
      ‖iteratedFDeriv ℝ 2 u z‖ ≤ K * E.d ^ (-4 : ℝ) * (∫ x in E.domain, ‖u x‖) ∧
      ‖iteratedFDeriv ℝ 3 u z‖ ≤ K * E.d ^ (-5 : ℝ) * (∫ x in E.domain, ‖u x‖) := fun z hz ↦ by
    have hb_sub : Metric.ball z (E.d / 6) ⊆ E.domain := h4 z hz
    have hd6 : 0 < E.d / 6 := by linarith [E.hd_pos]
    have hz_cl : z ∈ Metric.closedBall z (E.d / 6 / 2) :=
      Metric.mem_closedBall_self (by positivity)
    have hint_le : (∫ w in Metric.ball z (E.d / 6), ‖u w‖) ≤ ∫ x in E.domain, ‖u x‖ :=
      setIntegral_mono_set hu_int.norm (ae_of_all _ fun _ ↦ norm_nonneg _) hb_sub.eventuallySubset
    have hd_pow : ∀ (m : ℕ), (E.d / 6) ^ (-(2 : ℝ) - m) =
        6 ^ ((2 : ℝ) + m) * E.d ^ (-(2 : ℝ) - m) := fun m ↦ by
      rw [div_eq_mul_inv, Real.mul_rpow E.hd_pos.le (by positivity), Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num), show -(-(2 : ℝ) - m) = (2 : ℝ) + m by ring, mul_comm]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := hb0 z hd6 (hu.mono hb_sub) (hu_int.mono_set hb_sub) z hz_cl
      rw [norm_iteratedFDeriv_zero, hd_pow 0, Nat.cast_zero, add_zero, sub_zero] at h
      have hK0 : C₀ * 6 ^ (2 : ℝ) ≤ K := (le_max_left _ _).trans (le_max_left _ _)
      exact (h.trans (mul_le_mul_of_nonneg_left hint_le (by positivity))).trans
        (by calc C₀ * (6 ^ (2 : ℝ) * E.d ^ (-2 : ℝ)) * ∫ x in E.domain, ‖u x‖
              = (C₀ * 6 ^ (2 : ℝ)) * E.d ^ (-2 : ℝ) * ∫ x in E.domain, ‖u x‖ := by ring
            _ ≤ K * E.d ^ (-2 : ℝ) * ∫ x in E.domain, ‖u x‖ := by gcongr)
    · have h := hb1 z hd6 (hu.mono hb_sub) (hu_int.mono_set hb_sub) z hz_cl
      rw [norm_iteratedFDeriv_one, hd_pow 1,
        show (2 : ℝ) + (1 : ℕ) = 3 by norm_num, show -(2 : ℝ) - (1 : ℕ) = -3 by norm_num] at h
      have hK1 : C₁ * 6 ^ (3 : ℝ) ≤ K := (le_max_right _ _).trans (le_max_left _ _)
      exact (h.trans (mul_le_mul_of_nonneg_left hint_le (by positivity))).trans
        (by calc C₁ * (6 ^ (3 : ℝ) * E.d ^ (-3 : ℝ)) * ∫ x in E.domain, ‖u x‖
              = (C₁ * 6 ^ (3 : ℝ)) * E.d ^ (-3 : ℝ) * ∫ x in E.domain, ‖u x‖ := by ring
            _ ≤ K * E.d ^ (-3 : ℝ) * ∫ x in E.domain, ‖u x‖ := by gcongr)
    · have h := hb2 z hd6 (hu.mono hb_sub) (hu_int.mono_set hb_sub) z hz_cl
      rw [hd_pow 2, show (2 : ℝ) + (2 : ℕ) = 4 by norm_num,
        show -(2 : ℝ) - (2 : ℕ) = -4 by norm_num] at h
      have hK2 : C₂ * 6 ^ (4 : ℝ) ≤ K := (le_max_left _ _).trans (le_max_right _ _)
      exact (h.trans (mul_le_mul_of_nonneg_left hint_le (by positivity))).trans
        (by calc C₂ * (6 ^ (4 : ℝ) * E.d ^ (-4 : ℝ)) * ∫ x in E.domain, ‖u x‖
              = (C₂ * 6 ^ (4 : ℝ)) * E.d ^ (-4 : ℝ) * ∫ x in E.domain, ‖u x‖ := by ring
            _ ≤ K * E.d ^ (-4 : ℝ) * ∫ x in E.domain, ‖u x‖ := by gcongr)
    · have h := hb3 z hd6 (hu.mono hb_sub) (hu_int.mono_set hb_sub) z hz_cl
      rw [hd_pow 3, show (2 : ℝ) + (3 : ℕ) = 5 by norm_num,
        show -(2 : ℝ) - (3 : ℕ) = -5 by norm_num] at h
      have hK3 : C₃ * 6 ^ (5 : ℝ) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
      exact (h.trans (mul_le_mul_of_nonneg_left hint_le (by positivity))).trans
        (by calc C₃ * (6 ^ (5 : ℝ) * E.d ^ (-5 : ℝ)) * ∫ x in E.domain, ‖u x‖
              = (C₃ * 6 ^ (5 : ℝ)) * E.d ^ (-5 : ℝ) * ∫ x in E.domain, ‖u x‖ := by ring
            _ ≤ K * E.d ^ (-5 : ℝ) * ∫ x in E.domain, ‖u x‖ := by gcongr)
  have hu_cd4 := harmonicOnNhd_contDiffOn_nat 4 E.isOpen_domain hu
  have hfu_cd3 : ContDiffOn ℝ 3 (fderiv ℝ u) E.domain :=
    hu_cd4.fderiv_of_isOpen E.isOpen_domain (m := 3) (by norm_num)
  have hf2u_cd2 : ContDiffOn ℝ 2 (fderiv ℝ (fderiv ℝ u)) E.domain :=
    hfu_cd3.fderiv_of_isOpen E.isOpen_domain (m := 2) (by norm_num)
  have hU_sub : holedInteriorBuffer E ⊆ E.domain := fun z hz ↦
    h4 z hz (Metric.mem_ball_self (by linarith [E.hd_pos]))
  have hlip0 := lipschitz_on_holedInteriorClosed
    (M := K * E.d ^ (-3 : ℝ) * ∫ x in E.domain, ‖u x‖) (by positivity)
    ((hu_cd4.of_le (by norm_num)).mono hU_sub) (fun z hz ↦ (hpt_U z hz).2.1)
  have hlip1 := lipschitz_on_holedInteriorClosed
    (M := K * E.d ^ (-4 : ℝ) * ∫ x in E.domain, ‖u x‖) (by positivity)
    ((hfu_cd3.of_le (by norm_num)).mono hU_sub) fun z hz ↦ by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact (hpt_U z hz).2.2.1
  have hlip2 := lipschitz_on_holedInteriorClosed
    (M := K * E.d ^ (-5 : ℝ) * ∫ x in E.domain, ‖u x‖) (by positivity)
    ((hf2u_cd2.of_le (by norm_num)).mono hU_sub) fun z hz ↦ by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
      exact (hpt_U z hz).2.2.2
  have hdist_rpow : ∀ {x y : R2}, x ∈ holedInteriorClosed E → y ∈ holedInteriorClosed E →
      dist x y ≤ 2 * E.r₀ ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := fun {x y} hx hy ↦ by
    rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hd_pos
    · rw [← hd0, Real.zero_rpow hα0.ne', mul_zero]
    · have hdiam : dist x y ≤ 2 * E.r₀ := by
        have hx0 : dist x E.z₀ ≤ E.r₀ - E.d / 3 := Metric.mem_closedBall.mp hx.1
        have hy0 : dist y E.z₀ ≤ E.r₀ - E.d / 3 := Metric.mem_closedBall.mp hy.1
        linarith [dist_triangle x E.z₀ y, dist_comm E.z₀ y, E.hd_pos]
      have h2_pow : (2 : ℝ) ^ (1 - (α : ℝ)) ≤ 2 := by
        have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by linarith : 1 - (α : ℝ) ≤ 1)
        rwa [Real.rpow_one] at h
      calc dist x y = dist x y ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ = dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
            rw [← Real.rpow_add hd_pos, sub_add_cancel]
        _ ≤ (2 * E.r₀) ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow dist_nonneg hdiam (by linarith)) (by positivity)
        _ = (2 : ℝ) ^ (1 - (α : ℝ)) * E.r₀ ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
            rw [Real.mul_rpow zero_le_two E.r₀_pos.le]
        _ ≤ 2 * E.r₀ ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by gcongr
  have hd_nn : ∀ p : ℝ, 0 ≤ E.d ^ p := fun p ↦ Real.rpow_nonneg E.hd_pos.le p
  refine ⟨fun y hy ↦ ((hpt_U y (h2 hy)).1).trans (by have := hd_nn (-2); gcongr),
    fun y hy ↦ ((hpt_U y (h2 hy)).2.1).trans (by have := hd_nn (-3); gcongr),
    fun y hy ↦ ((hpt_U y (h2 hy)).2.2.1).trans (by have := hd_nn (-4); gcongr),
    fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [dist_eq_norm, dist_comm x y]
    calc ‖u x - u y‖
        ≤ (1 + 2 * Real.pi) * (K * E.d ^ (-3 : ℝ) * ∫ z in E.domain, ‖u z‖) * dist y x :=
          hlip0 y hy x hx
      _ ≤ (1 + 2 * Real.pi) * (K * E.d ^ (-3 : ℝ) * ∫ z in E.domain, ‖u z‖) *
            (2 * E.r₀ ^ (1 - (α : ℝ)) * dist y x ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left (hdist_rpow hy hx) (by positivity)
      _ = (2 * (1 + 2 * Real.pi) * K) * E.d ^ (-3 : ℝ) * E.r₀ ^ (1 - (α : ℝ)) *
            (∫ z in E.domain, ‖u z‖) * dist y x ^ (α : ℝ) := by ring
      _ ≤ C * E.d ^ (-3 : ℝ) * E.r₀ ^ (1 - (α : ℝ)) *
            (∫ z in E.domain, ‖u z‖) * dist y x ^ (α : ℝ) := by
          have : 2 * (1 + 2 * Real.pi) * K ≤ C := by dsimp [C]; linarith
          have := hd_nn (-3); have := Real.rpow_nonneg E.r₀_pos.le (1 - (α : ℝ))
          gcongr
  · rw [dist_eq_norm, dist_comm x y]
    calc ‖fderiv ℝ u x - fderiv ℝ u y‖
        ≤ (1 + 2 * Real.pi) * (K * E.d ^ (-4 : ℝ) * ∫ z in E.domain, ‖u z‖) * dist y x :=
          hlip1 y hy x hx
      _ ≤ (1 + 2 * Real.pi) * (K * E.d ^ (-4 : ℝ) * ∫ z in E.domain, ‖u z‖) *
            (2 * E.r₀ ^ (1 - (α : ℝ)) * dist y x ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left (hdist_rpow hy hx) (by positivity)
      _ = (2 * (1 + 2 * Real.pi) * K) * E.d ^ (-4 : ℝ) * E.r₀ ^ (1 - (α : ℝ)) *
            (∫ z in E.domain, ‖u z‖) * dist y x ^ (α : ℝ) := by ring
      _ ≤ C * E.d ^ (-4 : ℝ) * E.r₀ ^ (1 - (α : ℝ)) *
            (∫ z in E.domain, ‖u z‖) * dist y x ^ (α : ℝ) := by
          have : 2 * (1 + 2 * Real.pi) * K ≤ C := by dsimp [C]; linarith
          have := hd_nn (-4); have := Real.rpow_nonneg E.r₀_pos.le (1 - (α : ℝ))
          gcongr
  · have h2_eq : ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ :=
      ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ by
        rw [sub_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply,
          ← sub_apply, ← sub_apply, Fin.prod_univ_two]
        calc ‖(fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) (m 0) (m 1)‖
            ≤ ‖(fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) (m 0)‖ * ‖m 1‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ * ‖m 0‖) * ‖m 1‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ * (‖m 0‖ * ‖m 1‖) :=
              mul_assoc _ _ _
    rw [dist_eq_norm, dist_comm x y]
    calc ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖
        ≤ ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ := h2_eq
      _ ≤ (1 + 2 * Real.pi) * (K * E.d ^ (-5 : ℝ) * ∫ z in E.domain, ‖u z‖) * dist y x :=
          hlip2 y hy x hx
      _ ≤ (1 + 2 * Real.pi) * (K * E.d ^ (-5 : ℝ) * ∫ z in E.domain, ‖u z‖) *
            (2 * E.r₀ ^ (1 - (α : ℝ)) * dist y x ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left (hdist_rpow hy hx) (by positivity)
      _ = (2 * (1 + 2 * Real.pi) * K) * E.d ^ (-5 : ℝ) * E.r₀ ^ (1 - (α : ℝ)) *
            (∫ z in E.domain, ‖u z‖) * dist y x ^ (α : ℝ) := by ring
      _ ≤ C * E.d ^ (-5 : ℝ) * E.r₀ ^ (1 - (α : ℝ)) *
            (∫ z in E.domain, ‖u z‖) * dist y x ^ (α : ℝ) := by
          have : 2 * (1 + 2 * Real.pi) * K ≤ C := by dsimp [C]; linarith
          have := hd_nn (-5); have := Real.rpow_nonneg E.r₀_pos.le (1 - (α : ℝ))
          gcongr

/-- **Proposition 5.9 (`prop14`, lines 1037–1046 of `holder1906.tex`)**: interior `L∞` and
`C^{2,α}` estimates on `E' = B(z₀, r₀ - d/3) \ ⋃_{k=1}^n B(z_k, r_k + d/3)` in terms of both
`‖u‖_{L¹(E)}` (for arbitrary harmonic `u ∈ L¹(E)`) and `B(E) ‖g‖_{∞(∂E)}` (for Neumann
solutions). -/
theorem neumann_interior_regularity {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : HoledDomain),
      let E' := Metric.ball E.z₀ (E.r₀ - E.d / 3) \
        ⋃ k : Fin E.n, Metric.ball (E.z k) (E.r k + E.d / 3)
      (∀ {u : R2 → ℝ}, HarmonicOnNhd u E.domain → IntegrableOn u E.domain →
        let I_u := ∫ x in E.domain, ‖u x‖
        supNormOn u E' ≤ C * E.d ^ (-2 : ℝ) * I_u ∧
        holderSeminormOn α u E' ≤ C * E.d ^ (-3 : ℝ) * E.r₀ ^ (1 - (α : ℝ)) * I_u ∧
        supNormOn (fderiv ℝ u) E' ≤ C * E.d ^ (-3 : ℝ) * I_u ∧
        supNormOn (iteratedFDeriv ℝ 2 u) E' ≤ C * E.d ^ (-4 : ℝ) * I_u ∧
        c1HolderSeminormOn α u E' ≤ C * E.d ^ (-4 : ℝ) * E.r₀ ^ (1 - (α : ℝ)) * I_u ∧
        c2HolderSeminormOn α u E' ≤ C * E.d ^ (-5 : ℝ) * E.r₀ ^ (1 - (α : ℝ)) * I_u) ∧
      (∀ {g u : R2 → ℝ}, ContinuousOn g E.boundary → IsNeumannSolution E g u →
        supNormOn u E' ≤ C * E.geomConstantB * E.d ^ (-2 : ℝ) * supNormOn g E.boundary ∧
        holderSeminormOn α u E' ≤
          C * E.geomConstantB * E.d ^ (-3 : ℝ) * E.r₀ ^ (1 - (α : ℝ)) * supNormOn g E.boundary ∧
        supNormOn (fderiv ℝ u) E' ≤
          C * E.geomConstantB * E.d ^ (-3 : ℝ) * supNormOn g E.boundary ∧
        supNormOn (iteratedFDeriv ℝ 2 u) E' ≤
          C * E.geomConstantB * E.d ^ (-4 : ℝ) * supNormOn g E.boundary ∧
        c1HolderSeminormOn α u E' ≤
          C * E.geomConstantB * E.d ^ (-4 : ℝ) * E.r₀ ^ (1 - (α : ℝ)) * supNormOn g E.boundary ∧
        c2HolderSeminormOn α u E' ≤
          C * E.geomConstantB * E.d ^ (-5 : ℝ) * E.r₀ ^ (1 - (α : ℝ)) *
            supNormOn g E.boundary) := by
  obtain ⟨C₁, hC₁, hint_cl⟩ := harmonic_interior_closed_holder hα0 hα1
  obtain ⟨C_L, hCL, hl1⟩ := neumann_holed_l1_bound
  let C : ℝ := C₁ * max C_L 1
  have hC1_le : C₁ ≤ C := le_mul_of_one_le_right hC₁.le (le_max_right _ _)
  have hCL_le : C₁ * C_L ≤ C := mul_le_mul_of_nonneg_left (le_max_left _ _) hC₁.le
  refine ⟨C, by positivity, fun E ↦ ?_⟩
  dsimp only
  obtain ⟨h1, _, _, _, _, _, _, hE'_ne⟩ := holedInterior_geom E
  have hsem_of_pt : ∀ {F : Type} [MetricSpace F] (G : R2 → F) {M : ℝ} (hM : 0 ≤ M),
      (∀ x ∈ holedInteriorClosed E, ∀ y ∈ holedInteriorClosed E,
        dist (G x) (G y) ≤ M * dist x y ^ (α : ℝ)) →
      holderSeminormOn α G (holedInteriorOpen E) ≤ M := by
    intro F _ G M hM hpt
    refine holderSeminormOn_le_of_holderOnWith hM fun x hx y hy ↦ ?_
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα0.le,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity), Real.coe_toNNReal _ hM]
    exact hpt x (h1 hx) y (h1 hy)
  have hl1_part : ∀ {u : R2 → ℝ}, HarmonicOnNhd u E.domain → IntegrableOn u E.domain →
      let E' := holedInteriorOpen E
      let I_u := ∫ x in E.domain, ‖u x‖
      supNormOn u E' ≤ C₁ * E.d ^ (-2 : ℝ) * I_u ∧
      holderSeminormOn α u E' ≤ C₁ * E.d ^ (-3 : ℝ) * E.r₀ ^ (1 - (α : ℝ)) * I_u ∧
      supNormOn (fderiv ℝ u) E' ≤ C₁ * E.d ^ (-3 : ℝ) * I_u ∧
      supNormOn (iteratedFDeriv ℝ 2 u) E' ≤ C₁ * E.d ^ (-4 : ℝ) * I_u ∧
      c1HolderSeminormOn α u E' ≤ C₁ * E.d ^ (-4 : ℝ) * E.r₀ ^ (1 - (α : ℝ)) * I_u ∧
      c2HolderSeminormOn α u E' ≤ C₁ * E.d ^ (-5 : ℝ) * E.r₀ ^ (1 - (α : ℝ)) * I_u :=
    fun {u} hu hu_int ↦ by
      obtain ⟨hs0, hs1, hs2, hh0, hh1, hh2⟩ := hint_cl E hu hu_int
      have hI_nn : 0 ≤ ∫ x in E.domain, ‖u x‖ := integral_nonneg fun _ ↦ norm_nonneg _
      have hd := E.hd_pos; have hr₀ := E.r₀_pos
      refine ⟨supNormOn_le hE'_ne fun y hy ↦ hs0 y (h1 hy),
        hsem_of_pt u (by positivity) hh0,
        supNormOn_le hE'_ne fun y hy ↦ hs1 y (h1 hy),
        supNormOn_le hE'_ne fun y hy ↦ hs2 y (h1 hy),
        by rw [c1HolderSeminormOn_def]; exact hsem_of_pt (fderiv ℝ u) (by positivity) hh1,
        by rw [c2HolderSeminormOn_def]; exact hsem_of_pt (iteratedFDeriv ℝ 2 u) (by positivity) hh2⟩
  refine ⟨fun {u} hu hu_int ↦ ?_, fun {g u} hg hu ↦ ?_⟩
  · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hl1_part hu hu_int
    have hI_nn : 0 ≤ ∫ x in E.domain, ‖u x‖ := integral_nonneg fun _ ↦ norm_nonneg _
    have hd_nn : ∀ p : ℝ, 0 ≤ E.d ^ p := fun p ↦ Real.rpow_nonneg E.hd_pos.le p
    have hr_nn : 0 ≤ E.r₀ ^ (1 - (α : ℝ)) := Real.rpow_nonneg E.r₀_pos.le _
    exact ⟨b1.trans (by have := hd_nn (-2); gcongr),
      b2.trans (by have := hd_nn (-3); gcongr),
      b3.trans (by have := hd_nn (-3); gcongr),
      b4.trans (by have := hd_nn (-4); gcongr),
      b5.trans (by have := hd_nn (-4); gcongr),
      b6.trans (by have := hd_nn (-5); gcongr)⟩
  · obtain ⟨hu_harm, hu_c2, _, _, _, _⟩ := (isNeumannSolution_iff E g u).mp hu
    have hu_int : IntegrableOn u E.domain :=
      (hu_c2.continuousOn.integrableOn_compact
        (isCompact_closure_holedDomain E)).mono_set subset_closure
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hl1_part hu_harm hu_int
    have hI_le := hl1 E hg hu
    have hd_nn : ∀ p : ℝ, 0 ≤ E.d ^ p := fun p ↦ Real.rpow_nonneg E.hd_pos.le p
    have hr_nn : 0 ≤ E.r₀ ^ (1 - (α : ℝ)) := Real.rpow_nonneg E.r₀_pos.le _
    have hbd_ne : E.boundary.Nonempty := by
      obtain ⟨y, hy⟩ := sphere_nonempty_of_nonneg _ E.r₀_pos.le
      exact ⟨y, by rw [E.boundary_def]; exact Or.inl hy⟩
    have hsg_nn : 0 ≤ supNormOn g E.boundary := supNormOn_nonneg hbd_ne
    have hB_nn : 0 ≤ E.geomConstantB := geomConstantB_nonneg E
    have hscale_B : ∀ {a : ℝ}, 0 ≤ a → C₁ * a * (∫ x in E.domain, ‖u x‖) ≤
        C * E.geomConstantB * a * supNormOn g E.boundary := fun {a} ha ↦ by
      calc C₁ * a * (∫ x in E.domain, ‖u x‖)
          ≤ C₁ * a * (C_L * E.geomConstantB * supNormOn g E.boundary) := by gcongr
        _ = (C₁ * C_L) * (E.geomConstantB * a * supNormOn g E.boundary) := by ring
        _ ≤ C * (E.geomConstantB * a * supNormOn g E.boundary) := by gcongr
        _ = C * E.geomConstantB * a * supNormOn g E.boundary := by ring
    exact ⟨b1.trans (hscale_B (hd_nn (-2))),
      (b2.trans_eq (by ring)).trans ((hscale_B (mul_nonneg (hd_nn (-3)) hr_nn)).trans_eq (by ring)),
      b3.trans (hscale_B (hd_nn (-3))),
      b4.trans (hscale_B (hd_nn (-4))),
      (b5.trans_eq (by ring)).trans ((hscale_B (mul_nonneg (hd_nn (-4)) hr_nn)).trans_eq (by ring)),
      (b6.trans_eq (by ring)).trans ((hscale_B (mul_nonneg (hd_nn (-5)) hr_nn)).trans_eq (by ring))⟩

/-! ### 3-Hop Radial Projection Gluing and Global Regularity (`thm1`, `finalthm`) -/

private lemma domain_partition_holed (E : HoledDomain) {q : R2} (hq : q ∈ E.domain) :
    q ∈ holedInteriorClosed E ∨
    (∃ k : Fin E.n, q ∈ annulusSet (E.z k) (E.r k) (E.r k + E.d / 3)) ∨
    q ∈ annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀ := by
  rw [E.domain_def, Set.mem_sdiff, Metric.mem_ball] at hq
  obtain ⟨hq0, hqk⟩ := hq
  simp only [mem_iUnion, Metric.mem_closedBall, not_exists, not_le] at hqk
  by_cases h_out : E.r₀ - E.d / 3 < dist q E.z₀
  · exact Or.inr (Or.inr (mem_annulusSet_iff.mpr ⟨h_out, hq0⟩))
  push Not at h_out
  by_cases h_in : ∃ k : Fin E.n, dist q (E.z k) < E.r k + E.d / 3
  · obtain ⟨k, hk⟩ := h_in
    exact Or.inr (Or.inl ⟨k, mem_annulusSet_iff.mpr ⟨hqk k, hk⟩⟩)
  push Not at h_in
  refine Or.inl ⟨Metric.mem_closedBall.mpr h_out, ?_⟩
  simp only [mem_iUnion, Metric.mem_ball, not_exists, not_lt]
  exact h_in

private lemma supNormOn_glue_holedDomain {F : Type*} [NormedAddCommGroup F] {α : ℝ≥0}
    {E : HoledDomain} {M : ℝ} {G : R2 → F}
    (hm_in : ∀ k : Fin E.n,
      MemHolder α ((annulusSet (E.z k) (E.r k) (E.r k + E.d / 3)).domRestrict G))
    (hm_out : MemHolder α ((annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀).domRestrict G))
    (hint : ∀ x ∈ holedInteriorClosed E, ‖G x‖ ≤ M)
    (hinner : supNormOn G (⋃ k : Fin E.n, annulusSet (E.z k) (E.r k) (E.r k + E.d / 3)) ≤ M)
    (houter : supNormOn G (annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀) ≤ M) :
    supNormOn G E.domain ≤ M := by
  obtain ⟨h1, h2, _, h4, _, _, _, ⟨p₀, hp₀⟩⟩ := holedInterior_geom E
  have hcl_sub : holedInteriorClosed E ⊆ E.domain := fun z hz ↦
    h4 z (h2 hz) (Metric.mem_ball_self (by linarith [E.hd_pos]))
  have hE_ne : E.domain.Nonempty := ⟨p₀, hcl_sub (h1 hp₀)⟩
  have hCk_bdd : ∀ k : Fin E.n,
      BddAbove ((fun x ↦ ‖G x‖) '' annulusSet (E.z k) (E.r k) (E.r k + E.d / 3)) := fun k ↦
    bddAbove_norm_image_of_memHolder
      (Metric.isBounded_ball.subset (by rw [annulusSet_def]; exact sdiff_subset)) (hm_in k)
  have hA_bdd : BddAbove
      ((fun x ↦ ‖G x‖) '' (⋃ k : Fin E.n, annulusSet (E.z k) (E.r k) (E.r k + E.d / 3))) := by
    let k₀ : Fin E.n := ⟨0, E.hn_pos⟩
    let B := Finset.univ.sup' ⟨k₀, Finset.mem_univ k₀⟩ fun k ↦
      supNormOn G (annulusSet (E.z k) (E.r k) (E.r k + E.d / 3))
    refine ⟨B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
    exact (norm_le_supNormOn (hCk_bdd k) hxk).trans
      (Finset.le_sup' (fun j : Fin E.n ↦
        supNormOn G (annulusSet (E.z j) (E.r j) (E.r j + E.d / 3))) (Finset.mem_univ k))
  have hCout_bdd : BddAbove ((fun x ↦ ‖G x‖) '' annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀) :=
    bddAbove_norm_image_of_memHolder
      (Metric.isBounded_ball.subset (by rw [annulusSet_def]; exact sdiff_subset)) hm_out
  refine supNormOn_le hE_ne fun x hx ↦ ?_
  rcases domain_partition_holed E hx with hx_cl | ⟨k, hx_k⟩ | hx_out
  · exact hint x hx_cl
  · exact (norm_le_supNormOn hA_bdd (mem_iUnion.mpr ⟨k, hx_k⟩)).trans hinner
  · exact (norm_le_supNormOn hCout_bdd hx_out).trans houter

private lemma holder_glue_holedDomain {F : Type} [NormedAddCommGroup F] {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {E : HoledDomain} {H : ℝ} (hH : 0 ≤ H)
    {G : R2 → F} (hG_cont : ContinuousOn G E.domain)
    (hint : ∀ x ∈ holedInteriorClosed E, ∀ y ∈ holedInteriorClosed E,
      dist (G x) (G y) ≤ H * dist x y ^ (α : ℝ))
    (hinner : ∀ k : Fin E.n,
      ∀ x ∈ annulusSet (E.z k) (E.r k) (E.r k + E.d / 3),
      ∀ y ∈ annulusSet (E.z k) (E.r k) (E.r k + E.d / 3),
      dist (G x) (G y) ≤ H * dist x y ^ (α : ℝ))
    (houter : ∀ x ∈ annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀,
      ∀ y ∈ annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀,
      dist (G x) (G y) ≤ H * dist x y ^ (α : ℝ)) :
    MemHolder α (E.domain.domRestrict G) ∧ holderSeminormOn α G E.domain ≤ 5 * H := by
  obtain ⟨h1, h2, _, h4, h5, h6, _, _⟩ := holedInterior_geom E
  have hcl_sub : holedInteriorClosed E ⊆ E.domain := fun z hz ↦
    h4 z (h2 hz) (Metric.mem_ball_self (by linarith [E.hd_pos]))
  have hCk_sub : ∀ k : Fin E.n, annulusSet (E.z k) (E.r k) (E.r k + E.d / 3) ⊆ E.domain :=
    fun k x hx ↦ holedDomain_inner_collar_subset E k
      (mem_annulusSet_iff.mpr ⟨(mem_annulusSet_iff.mp hx).1,
        by linarith [(mem_annulusSet_iff.mp hx).2, E.hd_pos]⟩)
  have hCout_sub : annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀ ⊆ E.domain := fun x hx ↦
    holedDomain_outer_collar_subset E
      (mem_annulusSet_iff.mpr ⟨by linarith [(mem_annulusSet_iff.mp hx).1, E.hd_pos],
        (mem_annulusSet_iff.mp hx).2⟩)
  have hinner_sp : ∀ (k : Fin E.n), ∀ x ∈ annulusSet (E.z k) (E.r k) (E.r k + E.d / 3),
      ∀ p ∈ Metric.sphere (E.z k) (E.r k + E.d / 3),
      dist (G x) (G p) ≤ H * dist x p ^ (α : ℝ) := fun k x hx p hp ↦ by
    have hp_cl : p ∈ closure (annulusSet (E.z k) (E.r k) (E.r k + E.d / 3)) := by
      have hp0 : p - E.z k ∈ closure (annulusSet (0 : R2) (E.r k) (E.r k + E.d / 3)) := by
        rw [closure_annulusSet_eq (E.r_pos k).le (by linarith [E.hd_pos])]
        simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
          ← dist_eq_norm, Metric.mem_sphere.mp hp, le_refl, true_and, not_lt]
        linarith [E.hd_pos]
      have hsub0 : annulusSet (0 : R2) (E.r k) (E.r k + E.d / 3) ⊆
          (fun w ↦ E.z k + w) ⁻¹' closure (annulusSet (E.z k) (E.r k) (E.r k + E.d / 3)) :=
        fun q hq ↦ subset_closure ((add_mem_annulusSet_iff (E.z k) q _ _).mpr hq)
      have hmaps : MapsTo (fun w ↦ E.z k + w)
          (closure (annulusSet (0 : R2) (E.r k) (E.r k + E.d / 3)))
          (closure (annulusSet (E.z k) (E.r k) (E.r k + E.d / 3))) :=
        fun w hw ↦ closure_minimal hsub0 (isClosed_closure.preimage (by fun_prop)) hw
      simpa using hmaps hp0
    have : NeBot (𝓝[annulusSet (E.z k) (E.r k) (E.r k + E.d / 3)] p) :=
      mem_closure_iff_clusterPt.mp hp_cl
    have hp_E : p ∈ E.domain := hcl_sub (h1 (h5 k hp))
    have ht1 : Tendsto (fun y ↦ dist (G x) (G y))
        (𝓝[annulusSet (E.z k) (E.r k) (E.r k + E.d / 3)] p) (𝓝 (dist (G x) (G p))) :=
      tendsto_const_nhds.dist ((hG_cont p hp_E).tendsto.mono_left (nhdsWithin_mono p (hCk_sub k)))
    have ht2 : Tendsto (fun y ↦ H * dist x y ^ (α : ℝ))
        (𝓝[annulusSet (E.z k) (E.r k) (E.r k + E.d / 3)] p) (𝓝 (H * dist x p ^ (α : ℝ))) :=
      ((continuous_const.mul ((continuous_const.dist continuous_id).rpow_const
        fun _ ↦ Or.inr hα0.le)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto ht1 ht2
      (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ hinner k x hx y hy)
  have houter_sp : ∀ x ∈ annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀,
      ∀ p ∈ Metric.sphere E.z₀ (E.r₀ - E.d / 3),
      dist (G x) (G p) ≤ H * dist x p ^ (α : ℝ) := fun x hx p hp ↦ by
    have hp_cl : p ∈ closure (annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀) := by
      have hp0 : p - E.z₀ ∈ closure (annulusSet (0 : R2) (E.r₀ - E.d / 3) E.r₀) := by
        rw [closure_annulusSet_eq (by linarith [E.hr₀_ge, E.hd_pos]) (by linarith [E.hd_pos])]
        simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
          ← dist_eq_norm, Metric.mem_sphere.mp hp, lt_irrefl, not_false_eq_true, and_true]
        linarith [E.hd_pos]
      have hsub0 : annulusSet (0 : R2) (E.r₀ - E.d / 3) E.r₀ ⊆
          (fun w ↦ E.z₀ + w) ⁻¹' closure (annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀) :=
        fun q hq ↦ subset_closure ((add_mem_annulusSet_iff E.z₀ q _ _).mpr hq)
      have hmaps : MapsTo (fun w ↦ E.z₀ + w)
          (closure (annulusSet (0 : R2) (E.r₀ - E.d / 3) E.r₀))
          (closure (annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀)) :=
        fun w hw ↦ closure_minimal hsub0 (isClosed_closure.preimage (by fun_prop)) hw
      simpa using hmaps hp0
    have : NeBot (𝓝[annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀] p) :=
      mem_closure_iff_clusterPt.mp hp_cl
    have hp_E : p ∈ E.domain := hcl_sub (h6 hp)
    have ht1 : Tendsto (fun y ↦ dist (G x) (G y))
        (𝓝[annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀] p) (𝓝 (dist (G x) (G p))) :=
      tendsto_const_nhds.dist ((hG_cont p hp_E).tendsto.mono_left (nhdsWithin_mono p hCout_sub))
    have ht2 : Tendsto (fun y ↦ H * dist x y ^ (α : ℝ))
        (𝓝[annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀] p) (𝓝 (H * dist x p ^ (α : ℝ))) :=
      ((continuous_const.mul ((continuous_const.dist continuous_id).rpow_const
        fun _ ↦ Or.inr hα0.le)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto ht1 ht2
      (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ houter x hx y hy)
  have hanchor : ∀ {a b : R2}, a ∈ E.domain → b ∈ E.domain →
      (∀ k : Fin E.n, ¬(a ∈ annulusSet (E.z k) (E.r k) (E.r k + E.d / 3) ∧
        b ∈ annulusSet (E.z k) (E.r k) (E.r k + E.d / 3))) →
      ¬(a ∈ annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀ ∧
        b ∈ annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀) →
      ∃ p ∈ holedInteriorClosed E,
        dist a p ≤ dist a b ∧ dist (G a) (G p) ≤ H * dist a p ^ (α : ℝ) :=
    fun {a b} ha hb hnot_in hnot_out ↦ by
      rcases domain_partition_holed E ha with ha_cl | ⟨k, ha_k⟩ | ha_out
      · refine ⟨a, ha_cl, ?_, ?_⟩
        · rw [dist_self]; exact dist_nonneg
        · rw [dist_self, dist_self, Real.zero_rpow hα0.ne', mul_zero]
      · have hb_not_k : b ∉ annulusSet (E.z k) (E.r k) (E.r k + E.d / 3) :=
          fun hbk ↦ hnot_in k ⟨ha_k, hbk⟩
        have hb_gt : E.r k < dist b (E.z k) := by
          rw [E.domain_def, Set.mem_sdiff] at hb
          have hb2 := hb.2
          simp only [mem_iUnion, Metric.mem_closedBall, not_exists, not_le] at hb2
          exact hb2 k
        have hb_ge_Rk : E.r k + E.d / 3 ≤ dist b (E.z k) := by
          by_contra hlt; push Not at hlt
          exact hb_not_k (mem_annulusSet_iff.mpr ⟨hb_gt, hlt⟩)
        obtain ⟨ha_lo, ha_hi⟩ := mem_annulusSet_iff.mp ha_k
        let R_k := E.r k + E.d / 3
        let r_a := dist a (E.z k)
        have hr_a_pos : 0 < r_a := (E.r_pos k).trans ha_lo
        have hRk_pos : 0 < R_k := by dsimp [R_k]; linarith [E.r_pos k, E.hd_pos]
        let p : R2 := E.z k + (R_k / r_a) • (a - E.z k)
        have hp_sp : p ∈ Metric.sphere (E.z k) R_k := by
          rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos hRk_pos hr_a_pos), ← dist_eq_norm]
          exact div_mul_cancel₀ R_k hr_a_pos.ne'
        have hap_eq : dist a p = R_k - r_a := by
          have hsub : a - p = ((r_a - R_k) / r_a) • (a - E.z k) := by
            dsimp only [p]
            rw [sub_div, div_self hr_a_pos.ne']
            module
          rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, abs_div,
            abs_of_pos hr_a_pos, div_mul_cancel₀ _ hr_a_pos.ne', abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr ha_hi.le)]
        refine ⟨p, h1 (h5 k hp_sp), ?_, hinner_sp k a ha_k p hp_sp⟩
        rw [hap_eq]; dsimp only [R_k, r_a]
        linarith [dist_triangle b a (E.z k), dist_comm b a]
      · have hb_not_out : b ∉ annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀ :=
          fun hbo ↦ hnot_out ⟨ha_out, hbo⟩
        have hb_lt_r0 : dist b E.z₀ < E.r₀ := by
          rw [E.domain_def, Set.mem_sdiff, Metric.mem_ball] at hb; exact hb.1
        have hb_le_R0 : dist b E.z₀ ≤ E.r₀ - E.d / 3 := by
          by_contra hgt; push Not at hgt
          exact hb_not_out (mem_annulusSet_iff.mpr ⟨hgt, hb_lt_r0⟩)
        obtain ⟨ha_lo, _⟩ := mem_annulusSet_iff.mp ha_out
        let R₀ := E.r₀ - E.d / 3
        let r_a := dist a E.z₀
        have hR0_pos : 0 < R₀ := by dsimp [R₀]; linarith [E.hr₀_ge, E.hd_pos]
        have hr_a_pos : 0 < r_a := hR0_pos.trans ha_lo
        let p : R2 := E.z₀ + (R₀ / r_a) • (a - E.z₀)
        have hp_sp : p ∈ Metric.sphere E.z₀ R₀ := by
          rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos hR0_pos hr_a_pos), ← dist_eq_norm]
          exact div_mul_cancel₀ R₀ hr_a_pos.ne'
        have hap_eq : dist a p = r_a - R₀ := by
          have hsub : a - p = ((r_a - R₀) / r_a) • (a - E.z₀) := by
            dsimp only [p]
            rw [sub_div r_a R₀ r_a, div_self hr_a_pos.ne']
            module
          rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, abs_div,
            abs_of_pos hr_a_pos, div_mul_cancel₀ _ hr_a_pos.ne',
            abs_of_nonneg (sub_nonneg.mpr ha_lo.le)]
        refine ⟨p, h6 hp_sp, ?_, houter_sp a ha_out p hp_sp⟩
        rw [hap_eq]; dsimp only [R₀, r_a]
        linarith [dist_triangle a b E.z₀]
  have hpt : ∀ x ∈ E.domain, ∀ y ∈ E.domain, dist (G x) (G y) ≤ (5 * H) * dist x y ^ (α : ℝ) :=
    fun x hx y hy ↦ by
      by_cases hsame_in : ∃ k : Fin E.n,
          x ∈ annulusSet (E.z k) (E.r k) (E.r k + E.d / 3) ∧
          y ∈ annulusSet (E.z k) (E.r k) (E.r k + E.d / 3)
      · obtain ⟨k, hxk, hyk⟩ := hsame_in
        exact (hinner k x hxk y hyk).trans
          (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _))
      by_cases hsame_out : x ∈ annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀ ∧
          y ∈ annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀
      · exact (houter x hsame_out.1 y hsame_out.2).trans
          (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _))
      obtain ⟨px, hpx_cl, hdx, hGx⟩ := hanchor hx hy
        (fun k ⟨hxk, hyk⟩ ↦ hsame_in ⟨k, hxk, hyk⟩) hsame_out
      obtain ⟨py, hpy_cl, hdy, hGy⟩ := hanchor hy hx
        (fun k ⟨hyk, hxk⟩ ↦ hsame_in ⟨k, hxk, hyk⟩)
        (fun ⟨hyo, hxo⟩ ↦ hsame_out ⟨hxo, hyo⟩)
      rw [dist_comm y x] at hdy
      have hdx_rpow : dist x px ^ (α : ℝ) ≤ dist x y ^ (α : ℝ) :=
        Real.rpow_le_rpow dist_nonneg hdx hα0.le
      have hdy_rpow : dist y py ^ (α : ℝ) ≤ dist x y ^ (α : ℝ) :=
        Real.rpow_le_rpow dist_nonneg hdy hα0.le
      have hd_mid : dist px py ≤ 3 * dist x y := by
        linarith [dist_triangle px x py, dist_triangle x y py, dist_comm px x]
      have h3_pow : (3 : ℝ) ^ (α : ℝ) ≤ 3 := by
        have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hα1.le
        rwa [Real.rpow_one] at h
      have hd_mid_rpow : dist px py ^ (α : ℝ) ≤ 3 * dist x y ^ (α : ℝ) := by
        calc dist px py ^ (α : ℝ)
            ≤ (3 * dist x y) ^ (α : ℝ) := Real.rpow_le_rpow dist_nonneg hd_mid hα0.le
          _ = (3 : ℝ) ^ (α : ℝ) * dist x y ^ (α : ℝ) :=
              Real.mul_rpow (by norm_num) dist_nonneg
          _ ≤ 3 * dist x y ^ (α : ℝ) :=
              mul_le_mul_of_nonneg_right h3_pow (Real.rpow_nonneg dist_nonneg _)
      calc dist (G x) (G y)
          ≤ dist (G x) (G px) + dist (G px) (G py) + dist (G py) (G y) := by
            linarith [dist_triangle (G x) (G px) (G y), dist_triangle (G px) (G py) (G y)]
        _ ≤ H * dist x px ^ (α : ℝ) + H * dist px py ^ (α : ℝ) + H * dist y py ^ (α : ℝ) := by
            rw [dist_comm (G py) (G y)]
            exact add_le_add (add_le_add hGx (hint px hpx_cl py hpy_cl)) hGy
        _ ≤ H * dist x y ^ (α : ℝ) + H * (3 * dist x y ^ (α : ℝ)) + H * dist x y ^ (α : ℝ) :=
            add_le_add
              (add_le_add (mul_le_mul_of_nonneg_left hdx_rpow hH)
                (mul_le_mul_of_nonneg_left hd_mid_rpow hH))
              (mul_le_mul_of_nonneg_left hdy_rpow hH)
        _ = (5 * H) * dist x y ^ (α : ℝ) := by ring
  have hhol_on : HolderOnWith (5 * H).toNNReal α G E.domain := fun x hx y hy ↦ by
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα0.le,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity), Real.coe_toNNReal _ (by positivity)]
    exact hpt x hx y hy
  exact ⟨⟨(5 * H).toNNReal, fun x y ↦ hhol_on x.1 x.2 y.1 y.2⟩,
    holderSeminormOn_le_of_holderOnWith (by positivity) hhol_on⟩

/-- `L¹(E)`-form of the global quantitative `C^{2,α}(E)` Neumann estimate (`thm1`). -/
theorem neumann_holed_domain_c2_holder_l1 {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : HoledDomain) {g u : R2 → ℝ},
      E.IsBoundaryC1Holder α g → IsNeumannSolution E g u →
      let g' := E.boundaryTangentialDeriv g
      let I_u := ∫ x in E.domain, ‖u x‖
      MemHolder α (E.domain.domRestrict (fderiv ℝ u)) ∧
      MemHolder α (E.domain.domRestrict (iteratedFDeriv ℝ 2 u)) ∧
      supNormOn (fderiv ℝ u) E.domain ≤
        C * (supNormOn g E.boundary + E.d ^ (-4 : ℝ) * E.r₀ * I_u) +
          C * E.r₀ ^ (α : ℝ) * holderSeminormOn α g E.boundary ∧
      c1HolderSeminormOn α u E.domain ≤
        C * (E.d ^ (-(α : ℝ)) * supNormOn g E.boundary +
          E.d ^ (-5 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * I_u) +
          C * holderSeminormOn α g E.boundary ∧
      supNormOn (iteratedFDeriv ℝ 2 u) E.domain ≤
        C * (E.d ^ (-1 : ℝ) * supNormOn g E.boundary + E.d ^ (-5 : ℝ) * E.r₀ * I_u) +
          C * E.d ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary +
          C * supNormOn g' E.boundary +
          C * E.r₀ ^ (α : ℝ) * holderSeminormOn α g' E.boundary ∧
      c2HolderSeminormOn α u E.domain ≤
        C * (E.d ^ (-1 - (α : ℝ)) * supNormOn g E.boundary +
          E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * I_u) +
          C * E.d ^ (-1 : ℝ) * holderSeminormOn α g E.boundary +
          C * E.d ^ (-(α : ℝ)) * supNormOn g' E.boundary +
          C * holderSeminormOn α g' E.boundary := by
  obtain ⟨C_in, hC_in, hin⟩ := holed_inner_collars_c2_l1 hα0 hα1
  obtain ⟨C_out, hC_out, hout⟩ := holed_outer_collar_c2_l1 hα0 hα1
  obtain ⟨C_int, hC_int, hint_cl⟩ := harmonic_interior_closed_holder hα0 hα1
  let K : ℝ := max (max C_in C_out) C_int
  let C : ℝ := 5 * K
  have hK_pos : 0 < K := lt_of_lt_of_le hC_in ((le_max_left _ _).trans (le_max_left _ _))
  have hCin_K : C_in ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hCout_K : C_out ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hCint_K : C_int ≤ K := le_max_right _ _
  have hK_le_C : K ≤ C := by dsimp [C]; linarith
  refine ⟨C, by dsimp [C]; positivity, fun E {g u} hg hu ↦ ?_⟩
  dsimp only
  obtain ⟨hu_harm, hu_c2, _, _, _, _⟩ := (isNeumannSolution_iff E g u).mp hu
  have hu_int : IntegrableOn u E.domain :=
    (hu_c2.continuousOn.integrableOn_compact
      (isCompact_closure_holedDomain E)).mono_set subset_closure
  obtain ⟨hm_in, hsup1_in, hsem1_in, hsup2_in, hsem2_in⟩ := hin E hg hu
  obtain ⟨hm1_out, hm2_out, hsup1_out, hsem1_out, hsup2_out, hsem2_out⟩ := hout E hg hu
  obtain ⟨_, hs1_int, hs2_int, _, hh1_int, hh2_int⟩ := hint_cl E hu_harm hu_int
  have hd : 0 < E.d := E.hd_pos
  have hr₀ : 0 < E.r₀ := E.r₀_pos
  have hdr₀ : E.d ≤ E.r₀ := by linarith [E.hr₀_ge]
  have hI_nn : 0 ≤ ∫ x in E.domain, ‖u x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hbd_ne : E.boundary.Nonempty := by
    obtain ⟨y, hy⟩ := sphere_nonempty_of_nonneg _ E.r₀_pos.le
    exact ⟨y, by rw [E.boundary_def]; exact Or.inl hy⟩
  have hsg_nn : 0 ≤ supNormOn g E.boundary := supNormOn_nonneg hbd_ne
  have hhg_nn : 0 ≤ holderSeminormOn α g E.boundary := holderSeminormOn_nonneg _ _ _
  have hsdg_nn : 0 ≤ supNormOn (E.boundaryTangentialDeriv g) E.boundary := supNormOn_nonneg hbd_ne
  have hhdg_nn : 0 ≤ holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary :=
    holderSeminormOn_nonneg _ _ _
  have hp_nα : E.r₀ ^ (-(α : ℝ)) ≤ E.d ^ (-(α : ℝ)) := rpow_anti_of_nonpos hd hdr₀ (by linarith)
  have hp_n1 : E.r₀⁻¹ ≤ E.d ^ (-1 : ℝ) := by
    rw [← Real.rpow_neg_one E.r₀]; exact rpow_anti_of_nonpos hd hdr₀ (by norm_num)
  have hp_α1 : E.r₀ ^ ((α : ℝ) - 1) ≤ E.d ^ ((α : ℝ) - 1) :=
    rpow_anti_of_nonpos hd hdr₀ (by linarith)
  have hp_n1α : E.r₀ ^ (-1 - (α : ℝ)) ≤ E.d ^ (-1 - (α : ℝ)) :=
    rpow_anti_of_nonpos hd hdr₀ (by linarith)
  have hscale : 1 ≤ E.d ^ (-1 : ℝ) * E.r₀ := by
    rw [Real.rpow_neg_one, mul_comm, ← div_eq_mul_inv, one_le_div hd]; exact hdr₀
  have hd_add : ∀ a b : ℝ, E.d ^ a * E.d ^ b = E.d ^ (a + b) :=
    fun a b ↦ (Real.rpow_add hd a b).symm
  have hr₀_add : ∀ a b : ℝ, E.r₀ ^ a * E.r₀ ^ b = E.r₀ ^ (a + b) :=
    fun a b ↦ (Real.rpow_add hr₀ a b).symm
  let g' := E.boundaryTangentialDeriv g
  let I_u := ∫ x in E.domain, ‖u x‖
  let M₁ : ℝ := K * (supNormOn g E.boundary + E.d ^ (-4 : ℝ) * E.r₀ * I_u) +
    K * E.r₀ ^ (α : ℝ) * holderSeminormOn α g E.boundary
  let H₁ : ℝ := K * (E.d ^ (-(α : ℝ)) * supNormOn g E.boundary +
    E.d ^ (-5 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * I_u) + K * holderSeminormOn α g E.boundary
  let M₂ : ℝ := K * (E.d ^ (-1 : ℝ) * supNormOn g E.boundary + E.d ^ (-5 : ℝ) * E.r₀ * I_u) +
    K * E.d ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary +
    K * supNormOn g' E.boundary + K * E.r₀ ^ (α : ℝ) * holderSeminormOn α g' E.boundary
  let H₂ : ℝ := K * (E.d ^ (-1 - (α : ℝ)) * supNormOn g E.boundary +
    E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * I_u) +
    K * E.d ^ (-1 : ℝ) * holderSeminormOn α g E.boundary +
    K * E.d ^ (-(α : ℝ)) * supNormOn g' E.boundary + K * holderSeminormOn α g' E.boundary
  have hH1_nn : 0 ≤ H₁ := by dsimp [H₁]; positivity
  have hH2_nn : 0 ≤ H₂ := by dsimp [H₂]; positivity
  have hint_s1 : ∀ y ∈ holedInteriorClosed E, ‖fderiv ℝ u y‖ ≤ M₁ := fun y hy ↦ by
    have hp : E.d ^ (-3 : ℝ) ≤ E.d ^ (-4 : ℝ) * E.r₀ := by
      calc E.d ^ (-3 : ℝ) ≤ E.d ^ (-3 : ℝ) * (E.d ^ (-1 : ℝ) * E.r₀) :=
            le_mul_of_one_le_right (by positivity) hscale
        _ = (E.d ^ (-3 : ℝ) * E.d ^ (-1 : ℝ)) * E.r₀ := by ring
        _ = E.d ^ (-4 : ℝ) * E.r₀ := by rw [hd_add]; norm_num
    refine (hs1_int y hy).trans ?_
    calc C_int * E.d ^ (-3 : ℝ) * I_u
        ≤ K * (E.d ^ (-4 : ℝ) * E.r₀) * I_u := by gcongr
      _ ≤ M₁ := by
          dsimp [M₁]
          have : 0 ≤ K * supNormOn g E.boundary +
              K * E.r₀ ^ (α : ℝ) * holderSeminormOn α g E.boundary := by positivity
          linarith
  have hint_s2 : ∀ y ∈ holedInteriorClosed E, ‖iteratedFDeriv ℝ 2 u y‖ ≤ M₂ := fun y hy ↦ by
    have hp : E.d ^ (-4 : ℝ) ≤ E.d ^ (-5 : ℝ) * E.r₀ := by
      calc E.d ^ (-4 : ℝ) ≤ E.d ^ (-4 : ℝ) * (E.d ^ (-1 : ℝ) * E.r₀) :=
            le_mul_of_one_le_right (by positivity) hscale
        _ = (E.d ^ (-4 : ℝ) * E.d ^ (-1 : ℝ)) * E.r₀ := by ring
        _ = E.d ^ (-5 : ℝ) * E.r₀ := by rw [hd_add]; norm_num
    refine (hs2_int y hy).trans ?_
    calc C_int * E.d ^ (-4 : ℝ) * I_u
        ≤ K * (E.d ^ (-5 : ℝ) * E.r₀) * I_u := by gcongr
      _ ≤ M₂ := by
          dsimp [M₂]
          have : 0 ≤ K * (E.d ^ (-1 : ℝ) * supNormOn g E.boundary) +
              K * E.d ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary +
              K * supNormOn g' E.boundary +
              K * E.r₀ ^ (α : ℝ) * holderSeminormOn α g' E.boundary := by positivity
          linarith
  have hint_h1 : ∀ x ∈ holedInteriorClosed E, ∀ y ∈ holedInteriorClosed E,
      dist (fderiv ℝ u x) (fderiv ℝ u y) ≤ H₁ * dist x y ^ (α : ℝ) := fun x hx y hy ↦ by
    have hp : E.d ^ (-4 : ℝ) * E.r₀ ^ (1 - (α : ℝ)) ≤ E.d ^ (-5 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) := by
      calc E.d ^ (-4 : ℝ) * E.r₀ ^ (1 - (α : ℝ))
          ≤ (E.d ^ (-4 : ℝ) * E.r₀ ^ (1 - (α : ℝ))) * (E.d ^ (-1 : ℝ) * E.r₀) :=
            le_mul_of_one_le_right (by positivity) hscale
        _ = (E.d ^ (-4 : ℝ) * E.d ^ (-1 : ℝ)) * (E.r₀ ^ (1 - (α : ℝ)) * E.r₀ ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = E.d ^ (-5 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) := by
            rw [hd_add, hr₀_add]; congr 2 <;> ring
    refine (hh1_int x hx y hy).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
    calc C_int * E.d ^ (-4 : ℝ) * E.r₀ ^ (1 - (α : ℝ)) * I_u
        = C_int * (E.d ^ (-4 : ℝ) * E.r₀ ^ (1 - (α : ℝ))) * I_u := by ring
      _ ≤ K * (E.d ^ (-5 : ℝ) * E.r₀ ^ (2 - (α : ℝ))) * I_u := by gcongr
      _ ≤ H₁ := by
          dsimp [H₁]
          have : 0 ≤ K * (E.d ^ (-(α : ℝ)) * supNormOn g E.boundary) +
              K * holderSeminormOn α g E.boundary := by positivity
          linarith
  have hint_h2 : ∀ x ∈ holedInteriorClosed E, ∀ y ∈ holedInteriorClosed E,
      dist (iteratedFDeriv ℝ 2 u x) (iteratedFDeriv ℝ 2 u y) ≤ H₂ * dist x y ^ (α : ℝ) :=
    fun x hx y hy ↦ by
      have hp : E.d ^ (-5 : ℝ) * E.r₀ ^ (1 - (α : ℝ)) ≤
          E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) := by
        calc E.d ^ (-5 : ℝ) * E.r₀ ^ (1 - (α : ℝ))
            ≤ (E.d ^ (-5 : ℝ) * E.r₀ ^ (1 - (α : ℝ))) * (E.d ^ (-1 : ℝ) * E.r₀) :=
              le_mul_of_one_le_right (by positivity) hscale
          _ = (E.d ^ (-5 : ℝ) * E.d ^ (-1 : ℝ)) * (E.r₀ ^ (1 - (α : ℝ)) * E.r₀ ^ (1 : ℝ)) := by
              rw [Real.rpow_one]; ring
          _ = E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) := by
              rw [hd_add, hr₀_add]; congr 2 <;> ring
      refine (hh2_int x hx y hy).trans
        (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
      calc C_int * E.d ^ (-5 : ℝ) * E.r₀ ^ (1 - (α : ℝ)) * I_u
          = C_int * (E.d ^ (-5 : ℝ) * E.r₀ ^ (1 - (α : ℝ))) * I_u := by ring
        _ ≤ K * (E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ))) * I_u := by gcongr
        _ ≤ H₂ := by
            dsimp [H₂]
            have : 0 ≤ K * (E.d ^ (-1 - (α : ℝ)) * supNormOn g E.boundary) +
                K * E.d ^ (-1 : ℝ) * holderSeminormOn α g E.boundary +
                K * E.d ^ (-(α : ℝ)) * supNormOn g' E.boundary +
                K * holderSeminormOn α g' E.boundary := by positivity
            linarith
  have hsup1_A : supNormOn (fderiv ℝ u)
      (⋃ k : Fin E.n, annulusSet (E.z k) (E.r k) (E.r k + E.d / 3)) ≤ M₁ :=
    hsup1_in.trans (by dsimp [M₁, I_u]; gcongr)
  have hsup1_C : supNormOn (fderiv ℝ u) (annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀) ≤ M₁ :=
    hsup1_out.trans (by dsimp [M₁, I_u]; gcongr)
  have hsup2_A : supNormOn (iteratedFDeriv ℝ 2 u)
      (⋃ k : Fin E.n, annulusSet (E.z k) (E.r k) (E.r k + E.d / 3)) ≤ M₂ :=
    hsup2_in.trans ((by
      have := hCin_K
      calc C_in * (E.d ^ (-5 : ℝ) * E.r₀ * I_u + E.d ^ (-1 : ℝ) * supNormOn g E.boundary) +
              C_in * E.d ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary +
              C_in * supNormOn g' E.boundary +
              C_in * E.r₀ ^ (α : ℝ) * holderSeminormOn α g' E.boundary
          = C_in * (E.d ^ (-1 : ℝ) * supNormOn g E.boundary + E.d ^ (-5 : ℝ) * E.r₀ * I_u) +
              C_in * (E.d ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary) +
              C_in * supNormOn g' E.boundary +
              C_in * (E.r₀ ^ (α : ℝ) * holderSeminormOn α g' E.boundary) := by ring
        _ ≤ K * (E.d ^ (-1 : ℝ) * supNormOn g E.boundary + E.d ^ (-5 : ℝ) * E.r₀ * I_u) +
              K * (E.d ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary) +
              K * supNormOn g' E.boundary +
              K * (E.r₀ ^ (α : ℝ) * holderSeminormOn α g' E.boundary) := by gcongr
        _ = M₂ := by dsimp [M₂]; ring))
  have hsup2_C : supNormOn (iteratedFDeriv ℝ 2 u) (annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀) ≤ M₂ :=
    hsup2_out.trans (by
      calc C_out * (E.r₀⁻¹ * supNormOn g E.boundary + E.d ^ (-5 : ℝ) * E.r₀ * I_u) +
              C_out * E.r₀ ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary +
              C_out * supNormOn g' E.boundary +
              C_out * E.r₀ ^ (α : ℝ) * holderSeminormOn α g' E.boundary
          = C_out * (E.r₀⁻¹ * supNormOn g E.boundary + E.d ^ (-5 : ℝ) * E.r₀ * I_u) +
              C_out * (E.r₀ ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary) +
              C_out * supNormOn g' E.boundary +
              C_out * (E.r₀ ^ (α : ℝ) * holderSeminormOn α g' E.boundary) := by ring
        _ ≤ K * (E.d ^ (-1 : ℝ) * supNormOn g E.boundary + E.d ^ (-5 : ℝ) * E.r₀ * I_u) +
              K * (E.d ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary) +
              K * supNormOn g' E.boundary +
              K * (E.r₀ ^ (α : ℝ) * holderSeminormOn α g' E.boundary) := by gcongr
        _ = M₂ := by dsimp [M₂]; ring)
  have hsem1_in_pt : ∀ (k : Fin E.n),
      ∀ x ∈ annulusSet (E.z k) (E.r k) (E.r k + E.d / 3),
      ∀ y ∈ annulusSet (E.z k) (E.r k) (E.r k + E.d / 3),
      dist (fderiv ℝ u x) (fderiv ℝ u y) ≤ H₁ * dist x y ^ (α : ℝ) := fun k x hx y hy ↦ by
    have hk_le : c1HolderSeminormOn α u (annulusSet (E.z k) (E.r k) (E.r k + E.d / 3)) ≤ H₁ :=
      (hsem1_in k).trans (by
        calc C_in * (E.d ^ (-5 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * I_u +
                E.d ^ (-(α : ℝ)) * supNormOn g E.boundary) +
                C_in * holderSeminormOn α g E.boundary
            = C_in * (E.d ^ (-(α : ℝ)) * supNormOn g E.boundary +
                E.d ^ (-5 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * I_u) +
                C_in * holderSeminormOn α g E.boundary := by ring
          _ ≤ H₁ := by dsimp [H₁]; gcongr)
    exact (dist_le_holderSeminormOn (hm_in k).1 hx hy).trans
      (mul_le_mul_of_nonneg_right (by rwa [← c1HolderSeminormOn_def])
        (Real.rpow_nonneg dist_nonneg _))
  have hsem1_out_pt : ∀ x ∈ annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀,
      ∀ y ∈ annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀,
      dist (fderiv ℝ u x) (fderiv ℝ u y) ≤ H₁ * dist x y ^ (α : ℝ) := fun x hx y hy ↦ by
    have ho_le : c1HolderSeminormOn α u (annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀) ≤ H₁ :=
      hsem1_out.trans (by dsimp [H₁, I_u]; gcongr)
    exact (dist_le_holderSeminormOn hm1_out hx hy).trans
      (mul_le_mul_of_nonneg_right (by rwa [← c1HolderSeminormOn_def])
        (Real.rpow_nonneg dist_nonneg _))
  have hsem2_in_pt : ∀ (k : Fin E.n),
      ∀ x ∈ annulusSet (E.z k) (E.r k) (E.r k + E.d / 3),
      ∀ y ∈ annulusSet (E.z k) (E.r k) (E.r k + E.d / 3),
      dist (iteratedFDeriv ℝ 2 u x) (iteratedFDeriv ℝ 2 u y) ≤ H₂ * dist x y ^ (α : ℝ) :=
    fun k x hx y hy ↦ by
      have hk_le : c2HolderSeminormOn α u (annulusSet (E.z k) (E.r k) (E.r k + E.d / 3)) ≤ H₂ :=
        (hsem2_in k).trans (by
          calc C_in * (E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * I_u +
                  E.d ^ (-1 - (α : ℝ)) * supNormOn g E.boundary) +
                  C_in * E.d ^ (-1 : ℝ) * holderSeminormOn α g E.boundary +
                  C_in * E.d ^ (-(α : ℝ)) * supNormOn g' E.boundary +
                  C_in * holderSeminormOn α g' E.boundary
              = C_in * (E.d ^ (-1 - (α : ℝ)) * supNormOn g E.boundary +
                  E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * I_u) +
                  C_in * (E.d ^ (-1 : ℝ) * holderSeminormOn α g E.boundary) +
                  C_in * (E.d ^ (-(α : ℝ)) * supNormOn g' E.boundary) +
                  C_in * holderSeminormOn α g' E.boundary := by ring
            _ ≤ K * (E.d ^ (-1 - (α : ℝ)) * supNormOn g E.boundary +
                  E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * I_u) +
                  K * (E.d ^ (-1 : ℝ) * holderSeminormOn α g E.boundary) +
                  K * (E.d ^ (-(α : ℝ)) * supNormOn g' E.boundary) +
                  K * holderSeminormOn α g' E.boundary := by gcongr
            _ = H₂ := by dsimp [H₂]; ring)
      exact (dist_le_holderSeminormOn (hm_in k).2 hx hy).trans
        (mul_le_mul_of_nonneg_right (by rwa [← c2HolderSeminormOn_def])
          (Real.rpow_nonneg dist_nonneg _))
  have hsem2_out_pt : ∀ x ∈ annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀,
      ∀ y ∈ annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀,
      dist (iteratedFDeriv ℝ 2 u x) (iteratedFDeriv ℝ 2 u y) ≤ H₂ * dist x y ^ (α : ℝ) :=
    fun x hx y hy ↦ by
      have ho_le : c2HolderSeminormOn α u (annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀) ≤ H₂ :=
        hsem2_out.trans (by
          calc C_out * (E.r₀ ^ (-1 - (α : ℝ)) * supNormOn g E.boundary +
                  E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * I_u) +
                  C_out * E.r₀⁻¹ * holderSeminormOn α g E.boundary +
                  C_out * E.r₀ ^ (-(α : ℝ)) * supNormOn g' E.boundary +
                  C_out * holderSeminormOn α g' E.boundary
              = C_out * (E.r₀ ^ (-1 - (α : ℝ)) * supNormOn g E.boundary +
                  E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * I_u) +
                  C_out * (E.r₀⁻¹ * holderSeminormOn α g E.boundary) +
                  C_out * (E.r₀ ^ (-(α : ℝ)) * supNormOn g' E.boundary) +
                  C_out * holderSeminormOn α g' E.boundary := by ring
            _ ≤ K * (E.d ^ (-1 - (α : ℝ)) * supNormOn g E.boundary +
                  E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * I_u) +
                  K * (E.d ^ (-1 : ℝ) * holderSeminormOn α g E.boundary) +
                  K * (E.d ^ (-(α : ℝ)) * supNormOn g' E.boundary) +
                  K * holderSeminormOn α g' E.boundary := by gcongr
            _ = H₂ := by dsimp [H₂]; ring)
      exact (dist_le_holderSeminormOn hm2_out hx hy).trans
        (mul_le_mul_of_nonneg_right (by rwa [← c2HolderSeminormOn_def])
          (Real.rpow_nonneg dist_nonneg _))
  have hu_cd3 := harmonicOnNhd_contDiffOn_nat 3 E.isOpen_domain hu_harm
  have hcont1 : ContinuousOn (fderiv ℝ u) E.domain :=
    (hu_cd3.fderiv_of_isOpen E.isOpen_domain (m := 2) (by norm_num)).continuousOn
  have hcont2 : ContinuousOn (iteratedFDeriv ℝ 2 u) E.domain := fun x hx ↦
    (((hu_cd3 x hx).contDiffAt (E.isOpen_domain.mem_nhds hx)).continuousAt_iteratedFDeriv
      (by norm_num)).continuousWithinAt
  obtain ⟨hm1_E, hglue1⟩ := holder_glue_holedDomain hα0 hα1 hH1_nn hcont1
    hint_h1 hsem1_in_pt hsem1_out_pt
  obtain ⟨hm2_E, hglue2⟩ := holder_glue_holedDomain hα0 hα1 hH2_nn hcont2
    hint_h2 hsem2_in_pt hsem2_out_pt
  have hsup1_E := supNormOn_glue_holedDomain (fun k ↦ (hm_in k).1) hm1_out hint_s1 hsup1_A hsup1_C
  have hsup2_E := supNormOn_glue_holedDomain (fun k ↦ (hm_in k).2) hm2_out hint_s2 hsup2_A hsup2_C
  refine ⟨hm1_E, hm2_E, ?_, ?_, ?_, ?_⟩
  · refine hsup1_E.trans ?_
    dsimp only [M₁, I_u]
    gcongr
  · rw [c1HolderSeminormOn_def]
    exact hglue1.trans_eq (by dsimp [H₁, C, I_u]; ring)
  · refine hsup2_E.trans ?_
    dsimp only [M₂, I_u, g']
    gcongr
  · rw [c2HolderSeminormOn_def]
    exact hglue2.trans_eq (by dsimp [H₂, C, I_u, g']; ring)

/-- **Theorem 5.6 (`thm1`, lines 1104–1111 of `holder1906.tex`)**: global quantitative
`C^{2,α}(E)` regularity for the Neumann problem on a holed domain `E`, including `MemHolder`
certificates on `E.domain`. -/
theorem neumann_holed_domain_c2_holder_with_B {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : HoledDomain) {g u : R2 → ℝ},
      E.IsBoundaryC1Holder α g → IsNeumannSolution E g u →
      let g' := E.boundaryTangentialDeriv g
      MemHolder α (E.domain.domRestrict (fderiv ℝ u)) ∧
      MemHolder α (E.domain.domRestrict (iteratedFDeriv ℝ 2 u)) ∧
      supNormOn (fderiv ℝ u) E.domain ≤
        C * (1 + E.geomConstantB * E.d ^ (-4 : ℝ) * E.r₀) * supNormOn g E.boundary +
          C * E.r₀ ^ (α : ℝ) * holderSeminormOn α g E.boundary ∧
      c1HolderSeminormOn α u E.domain ≤
        C * (E.d ^ (-(α : ℝ)) + E.geomConstantB * E.d ^ (-5 : ℝ) * E.r₀ ^ (2 - (α : ℝ))) *
          supNormOn g E.boundary +
          C * holderSeminormOn α g E.boundary ∧
      supNormOn (iteratedFDeriv ℝ 2 u) E.domain ≤
        C * (E.d ^ (-1 : ℝ) + E.geomConstantB * E.d ^ (-5 : ℝ) * E.r₀) * supNormOn g E.boundary +
          C * E.d ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary +
          C * supNormOn g' E.boundary +
          C * E.r₀ ^ (α : ℝ) * holderSeminormOn α g' E.boundary ∧
      c2HolderSeminormOn α u E.domain ≤
        C * (E.d ^ (-1 - (α : ℝ)) + E.geomConstantB * E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ))) *
          supNormOn g E.boundary +
          C * E.d ^ (-1 : ℝ) * holderSeminormOn α g E.boundary +
          C * E.d ^ (-(α : ℝ)) * supNormOn g' E.boundary +
          C * holderSeminormOn α g' E.boundary := by
  obtain ⟨C₁, hC₁, hglob⟩ := neumann_holed_domain_c2_holder_l1 hα0 hα1
  obtain ⟨C_L, hC_L, hl1⟩ := neumann_holed_l1_bound
  let C : ℝ := C₁ * max C_L 1
  have hC1_le : C₁ ≤ C := le_mul_of_one_le_right hC₁.le (le_max_right _ _)
  have hCL_le : C₁ * C_L ≤ C := mul_le_mul_of_nonneg_left (le_max_left _ _) hC₁.le
  refine ⟨C, by positivity, fun E {g u} hg hu ↦ ?_⟩
  dsimp only
  obtain ⟨hg_cont, _, _, _, _⟩ := boundary_c1Holder_props hα0 hα1 hg
  have hI_le := hl1 E hg_cont hu
  obtain ⟨hm1, hm2, hb1, hb2, hb3, hb4⟩ := hglob E hg hu
  have hbd_ne : E.boundary.Nonempty := by
    obtain ⟨y, hy⟩ := sphere_nonempty_of_nonneg _ E.r₀_pos.le
    exact ⟨y, by rw [E.boundary_def]; exact Or.inl hy⟩
  have hsg_nn : 0 ≤ supNormOn g E.boundary := supNormOn_nonneg hbd_ne
  have hhg_nn : 0 ≤ holderSeminormOn α g E.boundary := holderSeminormOn_nonneg _ _ _
  have hsdg_nn : 0 ≤ supNormOn (E.boundaryTangentialDeriv g) E.boundary := supNormOn_nonneg hbd_ne
  have hhdg_nn : 0 ≤ holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary :=
    holderSeminormOn_nonneg _ _ _
  have hB_nn : 0 ≤ E.geomConstantB := geomConstantB_nonneg E
  have hd : 0 < E.d := E.hd_pos
  have hr₀ : 0 < E.r₀ := E.r₀_pos
  refine ⟨hm1, hm2, ?_, ?_, ?_, ?_⟩
  · calc supNormOn (fderiv ℝ u) E.domain
        ≤ C₁ * (supNormOn g E.boundary +
            E.d ^ (-4 : ℝ) * E.r₀ * (C_L * E.geomConstantB * supNormOn g E.boundary)) +
            C₁ * E.r₀ ^ (α : ℝ) * holderSeminormOn α g E.boundary := hb1.trans (by gcongr)
      _ = C₁ * supNormOn g E.boundary +
            (C₁ * C_L) * (E.geomConstantB * E.d ^ (-4 : ℝ) * E.r₀ * supNormOn g E.boundary) +
            C₁ * (E.r₀ ^ (α : ℝ) * holderSeminormOn α g E.boundary) := by ring
      _ ≤ C * supNormOn g E.boundary +
            C * (E.geomConstantB * E.d ^ (-4 : ℝ) * E.r₀ * supNormOn g E.boundary) +
            C * (E.r₀ ^ (α : ℝ) * holderSeminormOn α g E.boundary) := by gcongr
      _ = C * (1 + E.geomConstantB * E.d ^ (-4 : ℝ) * E.r₀) * supNormOn g E.boundary +
            C * E.r₀ ^ (α : ℝ) * holderSeminormOn α g E.boundary := by ring
  · calc c1HolderSeminormOn α u E.domain
        ≤ C₁ * (E.d ^ (-(α : ℝ)) * supNormOn g E.boundary +
            E.d ^ (-5 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) *
              (C_L * E.geomConstantB * supNormOn g E.boundary)) +
            C₁ * holderSeminormOn α g E.boundary := hb2.trans (by gcongr)
      _ = C₁ * (E.d ^ (-(α : ℝ)) * supNormOn g E.boundary) +
            (C₁ * C_L) *
              (E.geomConstantB * E.d ^ (-5 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * supNormOn g E.boundary) +
            C₁ * holderSeminormOn α g E.boundary := by ring
      _ ≤ C * (E.d ^ (-(α : ℝ)) * supNormOn g E.boundary) +
            C *
              (E.geomConstantB * E.d ^ (-5 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * supNormOn g E.boundary) +
            C * holderSeminormOn α g E.boundary := by gcongr
      _ = C * (E.d ^ (-(α : ℝ)) + E.geomConstantB * E.d ^ (-5 : ℝ) * E.r₀ ^ (2 - (α : ℝ))) *
            supNormOn g E.boundary + C * holderSeminormOn α g E.boundary := by ring
  · calc supNormOn (iteratedFDeriv ℝ 2 u) E.domain
        ≤ C₁ * (E.d ^ (-1 : ℝ) * supNormOn g E.boundary +
            E.d ^ (-5 : ℝ) * E.r₀ * (C_L * E.geomConstantB * supNormOn g E.boundary)) +
            C₁ * E.d ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary +
            C₁ * supNormOn (E.boundaryTangentialDeriv g) E.boundary +
            C₁ * E.r₀ ^ (α : ℝ) * holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary :=
          hb3.trans (by gcongr)
      _ = C₁ * (E.d ^ (-1 : ℝ) * supNormOn g E.boundary) +
            (C₁ * C_L) * (E.geomConstantB * E.d ^ (-5 : ℝ) * E.r₀ * supNormOn g E.boundary) +
            C₁ * (E.d ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary) +
            C₁ * supNormOn (E.boundaryTangentialDeriv g) E.boundary +
            C₁ * (E.r₀ ^ (α : ℝ) *
              holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary) := by ring
      _ ≤ C * (E.d ^ (-1 : ℝ) * supNormOn g E.boundary) +
            C * (E.geomConstantB * E.d ^ (-5 : ℝ) * E.r₀ * supNormOn g E.boundary) +
            C * (E.d ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary) +
            C * supNormOn (E.boundaryTangentialDeriv g) E.boundary +
            C * (E.r₀ ^ (α : ℝ) *
              holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary) := by gcongr
      _ = C * (E.d ^ (-1 : ℝ) + E.geomConstantB * E.d ^ (-5 : ℝ) * E.r₀) * supNormOn g E.boundary +
            C * E.d ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary +
            C * supNormOn (E.boundaryTangentialDeriv g) E.boundary +
            C * E.r₀ ^ (α : ℝ) *
              holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary := by ring
  · calc c2HolderSeminormOn α u E.domain
        ≤ C₁ * (E.d ^ (-1 - (α : ℝ)) * supNormOn g E.boundary +
            E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) *
              (C_L * E.geomConstantB * supNormOn g E.boundary)) +
            C₁ * E.d ^ (-1 : ℝ) * holderSeminormOn α g E.boundary +
            C₁ * E.d ^ (-(α : ℝ)) * supNormOn (E.boundaryTangentialDeriv g) E.boundary +
            C₁ * holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary :=
          hb4.trans (by gcongr)
      _ = C₁ * (E.d ^ (-1 - (α : ℝ)) * supNormOn g E.boundary) +
            (C₁ * C_L) *
              (E.geomConstantB * E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * supNormOn g E.boundary) +
            C₁ * (E.d ^ (-1 : ℝ) * holderSeminormOn α g E.boundary) +
            C₁ * (E.d ^ (-(α : ℝ)) * supNormOn (E.boundaryTangentialDeriv g) E.boundary) +
            C₁ * holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary := by ring
      _ ≤ C * (E.d ^ (-1 - (α : ℝ)) * supNormOn g E.boundary) +
            C *
              (E.geomConstantB * E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * supNormOn g E.boundary) +
            C * (E.d ^ (-1 : ℝ) * holderSeminormOn α g E.boundary) +
            C * (E.d ^ (-(α : ℝ)) * supNormOn (E.boundaryTangentialDeriv g) E.boundary) +
            C * holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary := by gcongr
      _ = C * (E.d ^ (-1 - (α : ℝ)) + E.geomConstantB * E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ))) *
            supNormOn g E.boundary +
            C * E.d ^ (-1 : ℝ) * holderSeminormOn α g E.boundary +
            C * E.d ^ (-(α : ℝ)) * supNormOn (E.boundaryTangentialDeriv g) E.boundary +
            C * holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary := by ring

/-- **Theorem 1.1 (`finalthm`, lines 216–223 of `holder1906.tex`)**: main quantitative
`C^{2,α}(E)` estimates for the Neumann problem in a domain `E` with circular holes, tracking the
explicit dependence on `d`, `r₀`, and `B(E)` in front of `‖g‖_∞`, `[g]_{0,α}`, `‖g'‖_∞`, and
`[g']_{0,α}` separately, with universal constant `C` depending only on `α ∈ (0, 1)`. -/
theorem neumann_holed_domain_c2_holder {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : HoledDomain) {g u : R2 → ℝ},
      E.IsBoundaryC1Holder α g → IsNeumannSolution E g u →
      let g' := E.boundaryTangentialDeriv g
      supNormOn (fderiv ℝ u) E.domain ≤
        C * (1 + E.geomConstantB * E.d ^ (-4 : ℝ) * E.r₀) * supNormOn g E.boundary +
          C * E.r₀ ^ (α : ℝ) * holderSeminormOn α g E.boundary ∧
      c1HolderSeminormOn α u E.domain ≤
        C * (E.d ^ (-(α : ℝ)) + E.geomConstantB * E.d ^ (-5 : ℝ) * E.r₀ ^ (2 - (α : ℝ))) *
          supNormOn g E.boundary +
          C * holderSeminormOn α g E.boundary ∧
      supNormOn (iteratedFDeriv ℝ 2 u) E.domain ≤
        C * (E.d ^ (-1 : ℝ) + E.geomConstantB * E.d ^ (-5 : ℝ) * E.r₀) * supNormOn g E.boundary +
          C * E.d ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary +
          C * supNormOn g' E.boundary +
          C * E.r₀ ^ (α : ℝ) * holderSeminormOn α g' E.boundary ∧
      c2HolderSeminormOn α u E.domain ≤
        C * (E.d ^ (-1 - (α : ℝ)) + E.geomConstantB * E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ))) *
          supNormOn g E.boundary +
          C * E.d ^ (-1 : ℝ) * holderSeminormOn α g E.boundary +
          C * E.d ^ (-(α : ℝ)) * supNormOn g' E.boundary +
          C * holderSeminormOn α g' E.boundary := by
  obtain ⟨C, hC, hthm⟩ := neumann_holed_domain_c2_holder_with_B hα0 hα1
  exact ⟨C, hC, fun E {g u} hg hu ↦ (hthm E hg hu).2.2⟩

end Papers.arxiv_1906_09110

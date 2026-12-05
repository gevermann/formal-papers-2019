module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnold Filtser, Lee-Ad Gottlieb, Robert
   Krauthgamer, "Labelings vs. Embeddings: On Distributed Representations of Distances",
   arXiv:1907.06857, https://arxiv.org/abs/1907.06857. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 (Helper): Sphere Nets, Householder Isometries, and Greedy Cap Covers on $S^k$

This module provides the geometric sphere-covering primitives used in `LpLowerBound.lean` to prove
**Theorem 3.3** (`thm:L2toLinftyPriorLB`) of Filtser, Gottlieb, and Krauthgamer
(`arXiv:1907.06857`):

1. `volume_cap_ge`: via a Householder reflection sending a unit vector `x` to `e₀` and the
   volume-preserving splitting `ℝ^{k+1} ≃ᵐ ℝ × ℝ^k`, any spherical cone-cap of sine `s` in the
   unit ball `ball 0 1 ⊆ ℝ^{k+1}` has normalized Lebesgue volume at least
   `((√(1 - s' ^ 2) - √(1 - s ^ 2)) / 4) * s' ^ k` for every `0 < s' < s < 1`.
2. `exists_sym_net_sphere`: existence of a finite symmetric `γ`-net `A ⊆ S^k` with
   `|A| ≤ 2 * (4 / γ + 1) ^ (k + 1)`.
3. `exists_sym_cap_cover`: greedy Lebesgue-averaging symmetric cap cover of a finite subset
   `A ⊆ S^k` of size `≤ 2 * (⌈(log (|A| + 1) + 1) / p_cap⌉₊ + 1)`.
-/

namespace Papers.arxiv_1907_06857

public section

open MeasureTheory Real Set
open scoped NNReal ENNReal RealInnerProductSpace BigOperators

/-! ### Householder isometry and spherical cap volume lower bound -/

/-- Householder reflection as a `LinearIsometryEquiv` sending a unit vector `x` to `e₀`. -/
private noncomputable def householderToBasisZero {k : ℕ}
    (x : EuclideanSpace ℝ (Fin (k + 1))) :
    EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) := by
  classical
  let e0 : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
  by_cases hxe : x = e0
  · exact LinearIsometryEquiv.refl ℝ _
  · let w : EuclideanSpace ℝ (Fin (k + 1)) := x - e0
    have hw0 : w ≠ 0 := sub_ne_zero.mpr hxe
    have hwn_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
    let f : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
      { toFun := fun v ↦ v - ((2 / ‖w‖ ^ 2) * ⟪w, v⟫) • w
        map_add' := fun u v ↦ by
          rw [inner_add_right, mul_add, add_smul]; abel
        map_smul' := fun c v ↦ by
          rw [real_inner_smul_right, RingHom.id_apply, smul_sub c v, smul_smul]
          congr 1; congr 1; ring }
    have hf_invol : ∀ v, f (f v) = v := by
      intro v
      dsimp only [f]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      have hcoeff : (2 / ‖w‖ ^ 2) * (⟪w, v⟫ - (2 / ‖w‖ ^ 2) * ⟪w, v⟫ * ‖w‖ ^ 2) =
          -((2 / ‖w‖ ^ 2) * ⟪w, v⟫) := by
        field_simp [hwn_pos.ne']; ring
      rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hf_norm : ∀ v, ‖f v‖ = ‖v‖ := by
      intro v
      have hsq : ‖f v‖ ^ 2 = ‖v‖ ^ 2 := by
        dsimp only [f]
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right, real_inner_comm v w]
        field_simp [hwn_pos.ne']; ring
      nlinarith [norm_nonneg (f v), norm_nonneg v]
    exact { toLinearEquiv := LinearEquiv.ofInvolutive f hf_invol, norm_map' := hf_norm }

private lemma householderToBasisZero_apply_self {k : ℕ}
    (x : EuclideanSpace ℝ (Fin (k + 1))) (hx : ‖x‖ = 1) :
    householderToBasisZero x x = WithLp.toLp 2 (Pi.single 0 (1 : ℝ)) := by
  classical
  let e0 : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [e0, Pi.single_apply]
    nlinarith [norm_nonneg e0]
  dsimp only [householderToBasisZero]
  split_ifs with hxe
  · simpa [e0] using hxe
  · change x - ((2 / ‖x - e0‖ ^ 2) * ⟪x - e0, x⟫) • (x - e0) = e0
    have hwn_pos : 0 < ‖x - e0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxe))
    have hinner_eq : 2 * ⟪x - e0, x⟫ = ‖x - e0‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, hx, he0_norm,
        real_inner_comm e0 x]
      ring
    have hcoeff : (2 / ‖x - e0‖ ^ 2) * ⟪x - e0, x⟫ = 1 := by
      rw [div_mul_eq_mul_div, hinner_eq, div_self hwn_pos.ne']
    rw [hcoeff, one_smul, sub_sub_cancel]

/-- Volume-preserving splitting of `ℝ^{k+1}` into its `0`-th coordinate and remaining `k`
coordinates. -/
private noncomputable def splitHeadMeasEquiv (k : ℕ) :
    EuclideanSpace ℝ (Fin (k + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin k) :=
  (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.toLp 2 (Fin k → ℝ))))

private lemma measurePreserving_splitHead (k : ℕ) :
    MeasurePreserving (splitHeadMeasEquiv k) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (k + 1))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0) volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
  have h3_tail : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin k → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)).symm
  have h3 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin k → ℝ)))
      volume volume :=
    (MeasurePreserving.id volume).prod h3_tail
  exact h3.comp (h2.comp h1)

private lemma splitHead_norm_sq {k : ℕ} (z : EuclideanSpace ℝ (Fin (k + 1))) :
    ‖z‖ ^ 2 = (splitHeadMeasEquiv k z).1 ^ 2 + ‖(splitHeadMeasEquiv k z).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

/-- Cylinder-based lower bound on the Lebesgue volume of a spherical cone-cap inside the unit ball
`ball 0 1 ⊆ ℝ^{k+1}`: for `0 < s' < s < 1`, `c = √(1 - s ^ 2)`, and any unit vector `x`,
the cap `{z ∈ ball 0 1 | z ≠ 0 ∧ c * ‖z‖ ≤ ⟪x, z⟫}` has normalized volume at least
`((√(1 - s' ^ 2) - c) / 4) * s' ^ k`. -/
theorem volume_cap_ge {k : ℕ} {s' s : ℝ} (hs'0 : 0 < s') (hs's : s' < s) (hs1 : s < 1)
    {x : EuclideanSpace ℝ (Fin (k + 1))} (hx : ‖x‖ = 1) :
    let c := √(1 - s ^ 2)
    let p_cap := ((√(1 - s' ^ 2) - c) / 4) * s' ^ k
    p_cap * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) ≤
      volume.real {z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 |
        z ≠ 0 ∧ c * ‖z‖ ≤ ⟪x, z⟫} := by
  intro c p_cap
  let e0 : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
  let Cx : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
    {z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 | z ≠ 0 ∧ c * ‖z‖ ≤ ⟪x, z⟫}
  let C0 : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
    {z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 | z ≠ 0 ∧ c * ‖z‖ ≤ ⟪e0, z⟫}
  -- Rotate `Cx` to `C0` via the Householder isometry `H`.
  let H := householderToBasisZero x
  have hH_mp : MeasurePreserving H volume volume := H.measurePreserving
  have hpre : H ⁻¹' C0 = Cx := by
    ext z
    simp only [Set.mem_preimage, C0, Cx, Set.mem_ofPred, Metric.mem_ball, dist_zero_right,
      H.norm_map, map_ne_zero_iff H H.injective]
    have hinner : ⟪e0, H z⟫ = ⟪x, z⟫ := by
      change ⟪WithLp.toLp 2 (Pi.single 0 (1 : ℝ)), H z⟫ = ⟪x, z⟫
      rw [← householderToBasisZero_apply_self x hx]
      exact H.inner_map_map x z
    rw [hinner]
  have hvol_eq : volume.real Cx = volume.real C0 := by
    rw [← hpre, measureReal_def, measureReal_def]
    have hC0_meas : MeasurableSet C0 := by
      have h1 : MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
        Metric.isOpen_ball.measurableSet
      have h2 : MeasurableSet ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (k + 1)))) :=
        isOpen_compl_singleton.measurableSet
      have h3 : MeasurableSet {z : EuclideanSpace ℝ (Fin (k + 1)) | c * ‖z‖ ≤ ⟪e0, z⟫} :=
        measurableSet_le (continuous_const.mul continuous_norm).measurable
          (continuous_const.inner continuous_id).measurable
      convert h1.inter (h2.inter h3) using 1
      ext z
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
    rw [hH_mp.measure_preimage hC0_meas.nullMeasurableSet]
  rw [hvol_eq]
  -- Lower bound `volume C0` via cylinder `Cyl = eHead⁻¹ (Ioo α c' ×ˢ ball 0 s') ⊆ C0`.
  set c' : ℝ := √(1 - s' ^ 2)
  have hc_lt_c' : c < c' := by
    refine Real.sqrt_lt_sqrt (by nlinarith) ?_
    nlinarith
  let α : ℝ := (c + c') / 2
  have hc_lt_α : c < α := by dsimp only [α]; linarith
  have hα_lt_c' : α < c' := by dsimp only [α]; linarith
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
  have hα_pos : 0 < α := by linarith
  let eHead := splitHeadMeasEquiv k
  have hmp_head := measurePreserving_splitHead k
  let Cyl : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
    eHead ⁻¹' (Ioo α c' ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) s')
  have hCyl_sub : Cyl ⊆ C0 := by
    intro z hz
    rcases hz with ⟨ht, htail⟩
    rw [Metric.mem_ball, dist_zero_right] at htail
    have hnorm_sq : ‖z‖ ^ 2 < 1 := by
      rw [splitHead_norm_sq z]
      have ht_sq : (eHead z).1 ^ 2 < 1 - s' ^ 2 := by
        have h1 : (eHead z).1 ^ 2 < c' ^ 2 := by nlinarith [ht.1, ht.2]
        rwa [Real.sq_sqrt (by nlinarith : (0 : ℝ) ≤ 1 - s' ^ 2)] at h1
      have htail_sq : ‖(eHead z).2‖ ^ 2 < s' ^ 2 := by nlinarith [norm_nonneg (eHead z).2]
      linarith
    have hnorm_lt1 : ‖z‖ < 1 := by nlinarith [norm_nonneg z]
    have hz_ne0 : z ≠ 0 := by
      intro hz0
      have : (eHead z).1 = 0 := by subst hz0; rfl
      linarith [ht.1]
    have hinner_e0 : ⟪e0, z⟫ = (eHead z).1 := by
      simp only [e0, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Finset.sum_eq_single (0 : Fin (k + 1))]
      · change z.ofLp 0 * 1 = (eHead z).1; rw [mul_one]; rfl
      · intro j _ hj0; simp [Pi.single_eq_of_ne hj0]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    refine ⟨by rwa [Metric.mem_ball, dist_zero_right], hz_ne0, ?_⟩
    rw [hinner_e0]
    have h1 : c * ‖z‖ ≤ c * 1 := mul_le_mul_of_nonneg_left hnorm_lt1.le hc_pos.le
    linarith [ht.1]
  -- Upper bound `volume (ball_{k+1} 0 1)` via `Ioo (-1) 1 ×ˢ ball_k 0 1`.
  let Box : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
    eHead ⁻¹' (Ioo (-1 : ℝ) 1 ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)
  have hBall_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ⊆ Box := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hsq : (eHead z).1 ^ 2 + ‖(eHead z).2‖ ^ 2 < 1 := by
      rw [← splitHead_norm_sq z]; nlinarith [norm_nonneg z]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · nlinarith [sq_nonneg (eHead z).1, sq_nonneg ‖(eHead z).2‖]
    · nlinarith [sq_nonneg (eHead z).1, sq_nonneg ‖(eHead z).2‖]
    · rw [Metric.mem_ball, dist_zero_right]
      nlinarith [sq_nonneg (eHead z).1, norm_nonneg (eHead z).2]
  -- Compute real volumes of `Cyl` and `Box` in terms of `volume.real (ball_k 0 1)`.
  have hvol_Cyl : volume.real Cyl =
      (c' - α) * (s' ^ k) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) := by
    rw [measureReal_def, hmp_head.measure_preimage
      (measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet).nullMeasurableSet]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hball_eq : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) s' =
          Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 := by
        ext v; simp [Metric.mem_ball, Subsingleton.elim v 0, hs'0]
      rw [hball_eq, pow_zero, mul_one, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ c' - α), measureReal_def]
    · have : Nontrivial (EuclideanSpace ℝ (Fin k)) := by
        refine ⟨0, WithLp.toLp 2 (Pi.single ⟨0, hk⟩ (1 : ℝ)), fun h ↦ ?_⟩
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v ⟨0, hk⟩) h
        simp at h0
      rw [MeasureTheory.Measure.addHaar_ball volume (0 : EuclideanSpace ℝ (Fin k)) hs'0.le,
        finrank_euclideanSpace_fin, ← mul_assoc, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ c' - α),
        ENNReal.toReal_ofReal (pow_nonneg hs'0.le k), measureReal_def]
  have hvol_Box : volume.real Box =
      2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) := by
    rw [measureReal_def, hmp_head.measure_preimage
      (measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet).nullMeasurableSet]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      show (1 : ℝ) - (-1) = 2 by norm_num, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), measureReal_def]
  have hC0_fin : volume C0 ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono fun _ h ↦ h.1)
  have hBox_fin : volume Box ≠ ⊤ := by
    rw [hmp_head.measure_preimage
      (measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  have hle1 : volume.real Cyl ≤ volume.real C0 := measureReal_mono hCyl_sub hC0_fin
  have hle2 : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) ≤ volume.real Box :=
    measureReal_mono hBall_sub hBox_fin
  have hp_cap_eq : p_cap = ((c' - α) / 2) * s' ^ k := by
    dsimp only [p_cap, α]; ring
  have hp_cap_nn : 0 ≤ p_cap := by
    rw [hp_cap_eq]; positivity
  have hprod_le : p_cap * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) ≤
      p_cap * volume.real Box := mul_le_mul_of_nonneg_left hle2 hp_cap_nn
  rw [hvol_Box, hp_cap_eq] at hprod_le
  rw [hvol_Cyl] at hle1
  rw [hp_cap_eq]
  linarith

/-! ### Finite symmetric `γ`-net and greedy symmetric cap cover on $S^k$ -/

/-- Existence of a finite symmetric `γ`-net `A ⊆ S^k` with `|A| ≤ 2 * (4 / γ + 1) ^ (k + 1)`. -/
theorem exists_sym_net_sphere {k : ℕ} {γ : ℝ} (hγ0 : 0 < γ) :
    ∃ A : Finset (EuclideanSpace ℝ (Fin (k + 1))),
      A.Nonempty ∧
      (∀ a ∈ A, ‖a‖ = 1) ∧
      (∀ a ∈ A, -a ∈ A) ∧
      (∀ x : EuclideanSpace ℝ (Fin (k + 1)), ‖x‖ = 1 → ∃ a ∈ A, ‖x - a‖ < γ) ∧
      (A.card : ℝ) ≤ 2 * (4 / γ + 1) ^ (k + 1) := by
  classical
  obtain ⟨F_set, hF_sub, hF_fin, hF_cov⟩ :=
    finite_cover_balls_of_compact (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
      (by positivity : 0 < γ / 2)
  let F : Finset (EuclideanSpace ℝ (Fin (k + 1))) := hF_fin.toFinset
  let sepFam : Finset (Finset (EuclideanSpace ℝ (Fin (k + 1)))) :=
    F.powerset.filter fun s ↦ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → γ / 2 ≤ ‖x - y‖
  have hsep_ne : sepFam.Nonempty := ⟨∅, by simp [sepFam]⟩
  obtain ⟨A₀, hA₀_mem, hA₀_max⟩ := Finset.exists_max_image sepFam Finset.card hsep_ne
  rw [Finset.mem_filter, Finset.mem_powerset] at hA₀_mem
  obtain ⟨hA₀_sub, hA₀_sep⟩ := hA₀_mem
  -- Every point of `F` is within `< γ / 2` of some point of `A₀` by maximality.
  have hA₀_covF : ∀ f ∈ F, ∃ a ∈ A₀, ‖f - a‖ < γ / 2 := by
    intro f hf
    by_contra hnone
    push Not at hnone
    have hf_not : f ∉ A₀ := fun hfA ↦ by
      have := hnone f hfA
      rw [sub_self, norm_zero] at this
      linarith
    let A' := insert f A₀
    have hA'_mem : A' ∈ sepFam := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset hf hA₀_sub, fun x hx y hy hxy ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx₀ <;>
        rcases Finset.mem_insert.mp hy with rfl | hy₀
      · exact absurd rfl hxy
      · exact hnone y hy₀
      · rw [norm_sub_rev]; exact hnone x hx₀
      · exact hA₀_sep x hx₀ y hy₀ hxy
    have hcard_le := hA₀_max A' hA'_mem
    rw [Finset.card_insert_of_notMem hf_not] at hcard_le
    omega
  -- Volume packing bound on `A₀`: balls of radius `γ / 4` around `A₀` are disjoint inside
  -- `ball 0 (1 + γ / 4)`.
  have hA₀_card : (A₀.card : ℝ) ≤ (4 / γ + 1) ^ (k + 1) := by
    have : Nontrivial (EuclideanSpace ℝ (Fin (k + 1))) := by
      refine ⟨0, WithLp.toLp 2 (Pi.single 0 (1 : ℝ)), fun h ↦ ?_⟩
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (k + 1)) ↦ v 0) h
      simp at h0
    have hdisj : Set.PairwiseDisjoint (A₀ : Set (EuclideanSpace ℝ (Fin (k + 1))))
        (fun a ↦ Metric.ball a (γ / 4)) := by
      intro x hx y hy hxy
      change Disjoint (Metric.ball x (γ / 4)) (Metric.ball y (γ / 4))
      rw [Set.disjoint_left]
      intro z hzx hzy
      rw [Metric.mem_ball, dist_eq_norm] at hzx hzy
      have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := norm_sub_le_norm_sub_add_norm_sub x z y
      rw [norm_sub_rev x z] at htri
      have hsep := hA₀_sep x hx y hy hxy
      linarith
    have hsub_big : (⋃ a ∈ A₀, Metric.ball a (γ / 4)) ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) (1 + γ / 4) := by
      intro z hz
      rw [Set.mem_iUnion₂] at hz
      obtain ⟨a, ha, hza⟩ := hz
      rw [Metric.mem_ball, dist_eq_norm] at hza
      have ha_norm : ‖a‖ = 1 := by
        have h1 : a ∈ F_set := hF_fin.mem_toFinset.mp (hA₀_sub ha)
        have h2 := hF_sub h1
        rwa [Metric.mem_sphere, dist_zero_right] at h2
      rw [Metric.mem_ball, dist_zero_right]
      have htri : ‖z‖ ≤ ‖a‖ + ‖z - a‖ := norm_le_insert' z a
      linarith
    have hvol_union : volume (⋃ a ∈ A₀, Metric.ball a (γ / 4)) =
        ∑ a ∈ A₀, volume (Metric.ball a (γ / 4)) :=
      measure_biUnion_finset hdisj fun _ _ ↦ Metric.isOpen_ball.measurableSet
    have hmono : ∑ a ∈ A₀, volume (Metric.ball a (γ / 4)) ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) (1 + γ / 4)) := by
      rw [← hvol_union]; exact measure_mono hsub_big
    have hvol_each : ∀ a : EuclideanSpace ℝ (Fin (k + 1)),
        volume (Metric.ball a (γ / 4)) =
          ENNReal.ofReal ((γ / 4) ^ (k + 1)) *
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) := fun a ↦ by
      rw [MeasureTheory.Measure.addHaar_ball volume a (by positivity), finrank_euclideanSpace_fin]
    have hvol_big : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) (1 + γ / 4)) =
        ENNReal.ofReal ((1 + γ / 4) ^ (k + 1)) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) := by
      rw [MeasureTheory.Measure.addHaar_ball volume 0 (by positivity), finrank_euclideanSpace_fin]
    simp_rw [hvol_each, Finset.sum_const, nsmul_eq_mul] at hmono
    rw [hvol_big] at hmono
    have hB_pos : (0 : ℝ≥0∞) < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
      Metric.measure_ball_pos volume 0 zero_lt_one
    have hB_lt : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) ≠ ⊤ :=
      measure_ball_lt_top.ne
    have hle_real := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_lt) hmono
    rw [← mul_assoc, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at hle_real
    have hB_rpos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)).toReal :=
      ENNReal.toReal_pos hB_pos.ne' hB_lt
    have hcancel : (A₀.card : ℝ) * (γ / 4) ^ (k + 1) ≤ (1 + γ / 4) ^ (k + 1) :=
      le_of_mul_le_mul_right hle_real hB_rpos
    have hdiv := (le_div_iff₀ (pow_pos (by positivity : 0 < γ / 4) (k + 1))).mpr hcancel
    refine hdiv.trans_eq ?_
    rw [← div_pow]
    congr 1
    field_simp [hγ0.ne']
  -- Symmetrize `A := A₀ ∪ (-A₀)`.
  let A : Finset (EuclideanSpace ℝ (Fin (k + 1))) := A₀ ∪ A₀.image (fun x ↦ -x)
  have hcov : ∀ x : EuclideanSpace ℝ (Fin (k + 1)), ‖x‖ = 1 → ∃ a ∈ A, ‖x - a‖ < γ := by
    intro x hx
    have hx_mem : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
      rwa [Metric.mem_sphere, dist_zero_right]
    have hmem := hF_cov hx_mem
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨f, hf, hxf⟩ := hmem
    rw [Metric.mem_ball, dist_eq_norm] at hxf
    obtain ⟨a, ha, hfa⟩ := hA₀_covF f (hF_fin.mem_toFinset.mpr hf)
    refine ⟨a, Finset.mem_union_left _ ha, ?_⟩
    have htri : ‖x - a‖ ≤ ‖x - f‖ + ‖f - a‖ := norm_sub_le_norm_sub_add_norm_sub x f a
    linarith
  have hA_ne : A.Nonempty := by
    let e0 : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
    have he0 : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e0, Pi.single_apply]
      nlinarith [norm_nonneg e0]
    obtain ⟨a, ha, _⟩ := hcov e0 he0
    exact ⟨a, ha⟩
  refine ⟨A, hA_ne, ?_, ?_, hcov, ?_⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with ha₀ | ha_neg
    · have h1 := hF_sub (hF_fin.mem_toFinset.mp (hA₀_sub ha₀))
      rwa [Metric.mem_sphere, dist_zero_right] at h1
    · rcases Finset.mem_image.mp ha_neg with ⟨b, hb₀, rfl⟩
      rw [norm_neg]
      have h1 := hF_sub (hF_fin.mem_toFinset.mp (hA₀_sub hb₀))
      rwa [Metric.mem_sphere, dist_zero_right] at h1
  · intro a ha
    rcases Finset.mem_union.mp ha with ha₀ | ha_neg
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha₀)
    · rcases Finset.mem_image.mp ha_neg with ⟨b, hb₀, rfl⟩
      rw [neg_neg]
      exact Finset.mem_union_left _ hb₀
  · have hle : A.card ≤ 2 * A₀.card := by
      calc A.card ≤ A₀.card + (A₀.image fun x ↦ -x).card := Finset.card_union_le _ _
        _ ≤ A₀.card + A₀.card := Nat.add_le_add_left Finset.card_image_le _
        _ = 2 * A₀.card := by ring
    have hcast : (A.card : ℝ) ≤ 2 * (A₀.card : ℝ) := by exact_mod_cast hle
    linarith

/-- Greedy symmetric cap cover of a finite subset `A ⊆ S^k` via Lebesgue averaging on `ball 0 1`.
-/
theorem exists_sym_cap_cover {k : ℕ} {c p_cap : ℝ} (hp : 0 < p_cap)
    (A : Finset (EuclideanSpace ℝ (Fin (k + 1))))
    (hcap : ∀ x ∈ A, p_cap * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) ≤
      volume.real {z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 |
        z ≠ 0 ∧ c * ‖z‖ ≤ ⟪x, z⟫}) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin (k + 1))),
      (∀ u ∈ N, ‖u‖ = 1) ∧
      (∀ u ∈ N, -u ∈ N) ∧
      (∀ x ∈ A, ∃ u ∈ N, c ≤ ⟪x, u⟫) ∧
      N.card ≤ 2 * (⌈(Real.log ((A.card : ℝ) + 1) + 1) / p_cap⌉₊ + 1) := by
  classical
  let B : Set (EuclideanSpace ℝ (Fin (k + 1))) := Metric.ball 0 1
  have hB_pos : 0 < volume.real B :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      measure_ball_lt_top.ne
  have hB_fin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  let C (x : EuclideanSpace ℝ (Fin (k + 1))) : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
    {z ∈ B | z ≠ 0 ∧ c * ‖z‖ ≤ ⟪x, z⟫}
  have hC_meas : ∀ x, MeasurableSet (C x) := fun x ↦ by
    have h1 : MeasurableSet B := Metric.isOpen_ball.measurableSet
    have h2 : MeasurableSet ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (k + 1)))) :=
      isOpen_compl_singleton.measurableSet
    have h3 : MeasurableSet {z : EuclideanSpace ℝ (Fin (k + 1)) | c * ‖z‖ ≤ ⟪x, z⟫} :=
      measurableSet_le (continuous_const.mul continuous_norm).measurable
        (continuous_const.inner continuous_id).measurable
    convert h1.inter (h2.inter h3) using 1
    ext z
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  -- Check `p_cap ≤ 1` if `A.Nonempty`; handle `A = ∅` immediately.
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · exact ⟨∅, by simp, by simp, by simp, by simp⟩
  have hp_le1 : p_cap ≤ 1 := by
    obtain ⟨x₀, hx₀⟩ := hA_ne
    have h1 := hcap x₀ hx₀
    have h2 : volume.real (C x₀) ≤ volume.real B := measureReal_mono (fun _ h ↦ h.1) hB_fin
    have h3 : p_cap * volume.real B ≤ 1 * volume.real B := by linarith
    exact le_of_mul_le_mul_right h3 hB_pos
  -- One greedy step: for any nonempty `R ⊆ A`, some unit vector `u` covers at least `p_cap * |R|`
  -- points of `R`.
  have hstep : ∀ R : Finset (EuclideanSpace ℝ (Fin (k + 1))), R ⊆ A → R.Nonempty →
      ∃ u : EuclideanSpace ℝ (Fin (k + 1)), ‖u‖ = 1 ∧
        ((R.filter fun x ↦ ¬ (c ≤ ⟪x, u⟫)).card : ℝ) ≤ (1 - p_cap) * (R.card : ℝ) := by
    intro R hRA hR_ne
    let cnt (z : EuclideanSpace ℝ (Fin (k + 1))) : ℕ := (R.filter fun x ↦ z ∈ C x).card
    let S_vals : Finset ℕ := (Finset.range (R.card + 1)).filter fun m ↦ ∃ z ∈ B, cnt z = m
    have hS_ne : S_vals.Nonempty := by
      refine ⟨cnt 0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, 0, ?_, rfl⟩⟩
      · exact Nat.lt_succ_of_le (Finset.card_filter_le _ _)
      · simp [B]
    let m_max : ℕ := S_vals.max' hS_ne
    have hm_mem : m_max ∈ S_vals := Finset.max'_mem S_vals hS_ne
    have hcnt_le : ∀ z ∈ B, cnt z ≤ m_max := fun z hz ↦ by
      refine Finset.le_max' S_vals (cnt z) ?_
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (Finset.card_filter_le _ _), z, hz, rfl⟩
    -- Integrate `∑ x ∈ R, (C x).indicator 1` over `B`.
    have hsum_eq : ∀ z, (∑ x ∈ R, (C x).indicator (fun _ ↦ (1 : ℝ)) z) = (cnt z : ℝ) := by
      intro z
      simp only [Set.indicator_apply, cnt]
      rw [Finset.sum_boole]
    have hint_ind : ∀ x ∈ R, IntegrableOn ((C x).indicator (fun _ ↦ (1 : ℝ))) B volume := by
      intro x _
      exact (integrableOn_const (C := (1 : ℝ)) (hs := hB_fin)).indicator (hC_meas x)
    have havg : p_cap * (R.card : ℝ) * volume.real B ≤ (m_max : ℝ) * volume.real B := by
      have hlhs : p_cap * (R.card : ℝ) * volume.real B ≤ ∑ x ∈ R, volume.real (C x) := by
        calc p_cap * (R.card : ℝ) * volume.real B
            = ∑ _x ∈ R, p_cap * volume.real B := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ x ∈ R, volume.real (C x) :=
              Finset.sum_le_sum fun x hx ↦ hcap x (hRA hx)
      have hint_eval : ∑ x ∈ R, volume.real (C x) =
          ∫ z in B, (∑ x ∈ R, (C x).indicator (fun _ ↦ (1 : ℝ)) z) ∂volume := by
        rw [integral_finsetSum R hint_ind]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [setIntegral_indicator (hC_meas x),
          Set.inter_eq_right.mpr (show C x ⊆ B from fun _ h ↦ h.1),
          setIntegral_const, smul_eq_mul, mul_one]
      have hmono_int : ∫ z in B, (∑ x ∈ R, (C x).indicator (fun _ ↦ (1 : ℝ)) z) ∂volume ≤
          ∫ _z in B, (m_max : ℝ) ∂volume := by
        refine setIntegral_mono_on (integrable_finsetSum R hint_ind)
          (integrableOn_const (hs := hB_fin)) Metric.isOpen_ball.measurableSet fun z hz ↦ ?_
        rw [hsum_eq z]
        exact_mod_cast hcnt_le z hz
      rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono_int
      linarith
    have hm_ge : p_cap * (R.card : ℝ) ≤ (m_max : ℝ) := le_of_mul_le_mul_right havg hB_pos
    rw [Finset.mem_filter] at hm_mem
    obtain ⟨_, z₀, hz₀B, hz₀_cnt⟩ := hm_mem
    have hm_pos : 0 < m_max := by
      have hRpos : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast hR_ne.card_pos
      have : (0 : ℝ) < (m_max : ℝ) := lt_of_lt_of_le (mul_pos hp hRpos) hm_ge
      exact_mod_cast this
    have hz₀_ne0 : z₀ ≠ 0 := by
      have hfilt_ne : (R.filter fun x ↦ z₀ ∈ C x).Nonempty :=
        Finset.card_pos.mp (by dsimp only [cnt] at hz₀_cnt; omega)
      obtain ⟨x, hx⟩ := hfilt_ne
      exact (Finset.mem_filter.mp hx).2.2.1
    have hz₀_npos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_ne0
    let u : EuclideanSpace ℝ (Fin (k + 1)) := ‖z₀‖⁻¹ • z₀
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hz₀_npos.ne']
    refine ⟨u, hu_norm, ?_⟩
    have hdisj_sub : (R.filter fun x ↦ z₀ ∈ C x) ⊆ R.filter fun x ↦ c ≤ ⟪x, u⟫ := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨hx.1, ?_⟩
      have h1 : c * ‖z₀‖ ≤ ⟪x, z₀⟫ := hx.2.2.2
      simp only [u, real_inner_smul_right]
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hz₀_npos.le)
      have h3 : ‖z₀‖⁻¹ * (c * ‖z₀‖) = c := by field_simp [hz₀_npos.ne']
      linarith
    have hcard_cov : m_max ≤ (R.filter fun x ↦ c ≤ ⟪x, u⟫).card := by
      rw [← hz₀_cnt]; exact Finset.card_le_card hdisj_sub
    have hpart := Finset.card_filter_add_card_filter_not (s := R) (p := fun x ↦ c ≤ ⟪x, u⟫)
    have hrem : (R.filter fun x ↦ ¬ (c ≤ ⟪x, u⟫)).card + m_max ≤ R.card := by omega
    have hrem_real : ((R.filter fun x ↦ ¬ (c ≤ ⟪x, u⟫)).card : ℝ) + (m_max : ℝ) ≤ (R.card : ℝ) :=
      by exact_mod_cast hrem
    linarith
  -- Iterate `t` greedy steps.
  have hiter : ∀ t : ℕ, ∃ (N R : Finset (EuclideanSpace ℝ (Fin (k + 1)))),
      (∀ u ∈ N, ‖u‖ = 1) ∧
      (∀ u ∈ N, -u ∈ N) ∧
      R ⊆ A ∧
      (∀ x ∈ A, x ∉ R → ∃ u ∈ N, c ≤ ⟪x, u⟫) ∧
      N.card ≤ 2 * t ∧
      (R.card : ℝ) ≤ (1 - p_cap) ^ t * (A.card : ℝ) := by
    intro t
    induction t with
    | zero =>
        exact ⟨∅, A, by simp, by simp, Finset.Subset.refl _, fun _ hx hnot ↦ absurd hx hnot,
          by simp, by simp⟩
    | succ t ih =>
        obtain ⟨N, R, hN_norm, hN_sym, hRA, hcov, hN_card, hR_card⟩ := ih
        rcases R.eq_empty_or_nonempty with rfl | hR_ne
        · refine ⟨N, ∅, hN_norm, hN_sym, Finset.empty_subset _, hcov, by omega, ?_⟩
          simp only [Finset.card_empty, Nat.cast_zero]
          exact mul_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
        · obtain ⟨u, hu_norm, hu_rem⟩ := hstep R hRA hR_ne
          let N' := insert u (insert (-u) N)
          let R' := R.filter fun x ↦ ¬ (c ≤ ⟪x, u⟫)
          refine ⟨N', R', ?_, ?_, (Finset.filter_subset _ _).trans hRA, ?_, ?_, ?_⟩
          · intro v hv
            rcases Finset.mem_insert.mp hv with rfl | hv1
            · exact hu_norm
            · rcases Finset.mem_insert.mp hv1 with rfl | hv2
              · rwa [norm_neg]
              · exact hN_norm v hv2
          · intro v hv
            rcases Finset.mem_insert.mp hv with rfl | hv1
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · rcases Finset.mem_insert.mp hv1 with rfl | hv2
              · rw [neg_neg]; exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hN_sym v hv2))
          · intro x hxA hxR'
            by_cases hxR : x ∈ R
            · have hcu : c ≤ ⟪x, u⟫ := by
                by_contra hnot
                exact hxR' (Finset.mem_filter.mpr ⟨hxR, hnot⟩)
              exact ⟨u, Finset.mem_insert_self _ _, hcu⟩
            · obtain ⟨v, hvN, hcv⟩ := hcov x hxA hxR
              exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvN), hcv⟩
          · have h1 : N'.card ≤ N.card + 2 := by
              calc N'.card ≤ (insert (-u) N).card + 1 := Finset.card_insert_le _ _
                _ ≤ N.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
                _ = N.card + 2 := by ring
            omega
          · calc (R'.card : ℝ) ≤ (1 - p_cap) * (R.card : ℝ) := hu_rem
              _ ≤ (1 - p_cap) * ((1 - p_cap) ^ t * (A.card : ℝ)) :=
                  mul_le_mul_of_nonneg_left hR_card (by linarith)
              _ = (1 - p_cap) ^ (t + 1) * (A.card : ℝ) := by rw [pow_succ']; ring
  let T : ℕ := ⌈(Real.log ((A.card : ℝ) + 1) + 1) / p_cap⌉₊ + 1
  obtain ⟨N, R, hN_norm, hN_sym, _, hcov, hN_card, hR_card⟩ := hiter T
  have hR_empty : R = ∅ := by
    have hlt1 : (R.card : ℝ) < 1 := by
      have h1mp : 1 - p_cap ≤ Real.exp (-p_cap) := by linarith [Real.add_one_le_exp (-p_cap)]
      have hpow : (1 - p_cap) ^ T ≤ Real.exp (-(T : ℝ) * p_cap) := by
        calc (1 - p_cap) ^ T ≤ (Real.exp (-p_cap)) ^ T :=
              pow_le_pow_left₀ (by linarith) h1mp T
          _ = Real.exp (-(T : ℝ) * p_cap) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hT_ge : (Real.log ((A.card : ℝ) + 1) + 1) / p_cap ≤ (T : ℝ) := by
        have hcl := Nat.le_ceil ((Real.log ((A.card : ℝ) + 1) + 1) / p_cap)
        have hsucc : (⌈(Real.log ((A.card : ℝ) + 1) + 1) / p_cap⌉₊ : ℝ) ≤ (T : ℝ) := by
          dsimp only [T]; push_cast; linarith
        exact hcl.trans hsucc
      have hTp : Real.log ((A.card : ℝ) + 1) + 1 ≤ (T : ℝ) * p_cap := (div_le_iff₀ hp).mp hT_ge
      have hexp_le : Real.exp (-(T : ℝ) * p_cap) ≤ (((A.card : ℝ) + 1) * Real.exp 1)⁻¹ := by
        have hpos : 0 < (A.card : ℝ) + 1 := by positivity
        rw [← Real.exp_log hpos, ← Real.exp_add, ← Real.exp_neg]
        exact Real.exp_le_exp.mpr (by linarith)
      have hprod_lt : (((A.card : ℝ) + 1) * Real.exp 1)⁻¹ * (A.card : ℝ) < 1 := by
        have he1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hden : (A.card : ℝ) < ((A.card : ℝ) + 1) * Real.exp 1 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) A.card]
        rw [← div_eq_inv_mul, div_lt_one (by positivity)]
        exact hden
      calc (R.card : ℝ) ≤ (1 - p_cap) ^ T * (A.card : ℝ) := hR_card
        _ ≤ Real.exp (-(T : ℝ) * p_cap) * (A.card : ℝ) :=
            mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
        _ ≤ (((A.card : ℝ) + 1) * Real.exp 1)⁻¹ * (A.card : ℝ) :=
            mul_le_mul_of_nonneg_right hexp_le (Nat.cast_nonneg _)
        _ < 1 := hprod_lt
    have h0 : R.card = 0 := by
      have : R.card < 1 := by exact_mod_cast hlt1
      omega
    exact Finset.card_eq_zero.mp h0
  exact ⟨N, hN_norm, hN_sym, fun x hx ↦ hcov x hx (by simp [hR_empty]), hN_card⟩

end

end Papers.arxiv_1907_06857

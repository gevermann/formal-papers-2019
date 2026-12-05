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

public import Papers.arxiv_1907_06857.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Section 3 (Lower Bounds, Part 1): Finite $\ell_2 \hookrightarrow \ell_p$ Isometry & Theorem 3.2

This file establishes two results from Section 3 of Filtser, Gottlieb, and Krauthgamer
(`arXiv:1907.06857`):

1. **Finite isometric embedding $\ell_2^d \hookrightarrow \ell_p^N$ for all $p \in [1, \infty]$**
   (`exists_lp_isometry_of_euclidean`): proved via Fréchet embedding for $p = \infty$ and via
   Gaussian spherical moment identity + `IsCompact.convexHull` + Hahn–Banach separation
   (`geometric_hahn_banach_point_closed`) for finite $p \in [1, \infty)$.
2. **Theorem 3.2 (`thm:LBL2toLinfty`)** (`thm_lb_lp_to_linfty` and `thm_lb_lp_to_linfty_seq`):
   for every $p \in [1, \infty]$ and $n \in \mathbb{N}$, there exists a $2n$-point set
   $A \subseteq \ell_p^N$ such that every embedding of $A$ into $\ell_\infty$ with distortion
   strictly less than $2^{\max\{1/2,\, 1 - 1/p\}}$ requires at least $n$ coordinates.
-/

namespace Papers.arxiv_1907_06857

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal RealInnerProductSpace BigOperators

/-! ### Part 1: Finite isometric embedding $\ell_2^d \hookrightarrow \ell_p^N$ ($p \in [1,
  \infty]$) -/

private lemma integrable_abs_rpow_gaussianReal {q : ℝ} (hq : 1 ≤ q) :
    Integrable (fun t : ℝ ↦ |t| ^ q) (gaussianReal 0 1) := by
  have hq0 : 0 < q := by linarith
  have hmem := memLp_id_gaussianReal' (μ := 0) (v := 1) (ENNReal.ofReal q) (by simp)
  have htoReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  have hint := hmem.integrable_norm_rpow (by simp [hq0]) (by simp)
  simpa [htoReal, Real.norm_eq_abs] using hint

private lemma pos_integral_abs_rpow_gaussianReal {q : ℝ} (hq : 1 ≤ q) :
    0 < ∫ t : ℝ, |t| ^ q ∂(gaussianReal 0 1) := by
  have hint := integrable_abs_rpow_gaussianReal hq
  have hge_set : ∫ t in Ioo (1 : ℝ) 2, |t| ^ q ∂(gaussianReal 0 1) ≤
      ∫ t : ℝ, |t| ^ q ∂(gaussianReal 0 1) :=
    setIntegral_le_integral hint (ae_of_all _ fun t ↦ Real.rpow_nonneg (abs_nonneg t) q)
  have hge_one : (gaussianReal 0 1).real (Ioo (1 : ℝ) 2) ≤
      ∫ t in Ioo (1 : ℝ) 2, |t| ^ q ∂(gaussianReal 0 1) := by
    have h1 : (gaussianReal 0 1).real (Ioo (1 : ℝ) 2) =
        ∫ _t in Ioo (1 : ℝ) 2, (1 : ℝ) ∂(gaussianReal 0 1) := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    rw [h1]
    refine setIntegral_mono_on (integrable_const (1 : ℝ)).integrableOn hint.integrableOn
      measurableSet_Ioo fun t ht ↦ ?_
    have ht1 : (1 : ℝ) ≤ |t| := by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1]
    exact Real.one_le_rpow ht1 (by linarith)
  have hmeas_pos : 0 < (gaussianReal 0 1).real (Ioo (1 : ℝ) 2) := by
    rw [measureReal_def, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      withDensity_apply _ measurableSet_Ioo]
    have hpdf_lb : ∀ t ∈ Ioo (1 : ℝ) 2,
        ENNReal.ofReal (gaussianPDFReal 0 1 2) ≤ gaussianPDF 0 1 t := by
      intro t ht
      rw [ProbabilityTheory.gaussianPDF, ProbabilityTheory.gaussianPDFReal,
        ProbabilityTheory.gaussianPDFReal]
      refine ENNReal.ofReal_le_ofReal ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      simp only [sub_zero, NNReal.coe_one, mul_one]
      have hsq : t ^ 2 ≤ 2 ^ 2 := by nlinarith [ht.1, ht.2]
      linarith
    have hlb : ENNReal.ofReal (gaussianPDFReal 0 1 2) * volume (Ioo (1 : ℝ) 2) ≤
        ∫⁻ t in Ioo (1 : ℝ) 2, gaussianPDF 0 1 t ∂volume := by
      calc ENNReal.ofReal (gaussianPDFReal 0 1 2) * volume (Ioo (1 : ℝ) 2)
          = ∫⁻ _t in Ioo (1 : ℝ) 2, ENNReal.ofReal (gaussianPDFReal 0 1 2) ∂volume := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ t in Ioo (1 : ℝ) 2, gaussianPDF 0 1 t ∂volume :=
            setLIntegral_mono' measurableSet_Ioo hpdf_lb
    have hvol : volume (Ioo (1 : ℝ) 2) = 1 := by rw [Real.volume_Ioo]; norm_num
    rw [hvol, mul_one] at hlb
    have hlt_top : ∫⁻ t in Ioo (1 : ℝ) 2, gaussianPDF 0 1 t ∂volume ≠ ⊤ := by
      have h1 : ∫⁻ t in Ioo (1 : ℝ) 2, gaussianPDF 0 1 t ∂volume ≤
          ∫⁻ t, gaussianPDF 0 1 t ∂volume := setLIntegral_le_lintegral _ _
      have h2 : ∫⁻ t, gaussianPDF 0 1 t ∂volume = 1 := by
        have := ProbabilityTheory.lintegral_gaussianPDF_eq_one (μ := (0 : ℝ)) (v := 1) one_ne_zero
        exact this
      exact ne_top_of_le_ne_top (by rw [h2]; exact ENNReal.one_ne_top) h1
    have hpos_pdf : 0 < gaussianPDFReal 0 1 2 :=
      ProbabilityTheory.gaussianPDFReal_pos 0 1 2 one_ne_zero
    have hpos_enn : 0 < ∫⁻ t in Ioo (1 : ℝ) 2, gaussianPDF 0 1 t ∂volume :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hpos_pdf) hlb
    exact ENNReal.toReal_pos hpos_enn.ne' hlt_top
  linarith

private lemma integral_abs_inner_rpow_pi_gaussianReal {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun g : Fin d → ℝ ↦ |⟪v, WithLp.toLp 2 g⟫| ^ q)
        (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) ∧
    ∫ g : Fin d → ℝ, |⟪v, WithLp.toLp 2 g⟫| ^ q ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      (∫ t : ℝ, |t| ^ q ∂(gaussianReal 0 1)) * ‖v‖ ^ q := by
  set P := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hinner_eq : ∀ g : Fin d → ℝ, ⟪v, WithLp.toLp 2 g⟫ = v.ofLp ⬝ᵥ g := fun g ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hmap : P.map (fun g : Fin d → ℝ ↦ v.ofLp ⬝ᵥ g) =
      (gaussianReal 0 1).map (fun t : ℝ ↦ ‖v‖ * t) := by
    have h1 := ProbabilityTheory.pi_gaussianReal_map_dotProduct_eq_map_const_mul v.ofLp
    rwa [ProbabilityTheory.sqrt_dotProduct_self_eq_norm] at h1
  have hmeas_dot : Measurable (fun g : Fin d → ℝ ↦ v.ofLp ⬝ᵥ g) := by
    change Measurable fun g : Fin d → ℝ ↦ ∑ j : Fin d, v.ofLp j * g j
    fun_prop
  have hint_t : Integrable (fun t : ℝ ↦ |‖v‖ * t| ^ q) (gaussianReal 0 1) := by
    have heq : (fun t : ℝ ↦ |‖v‖ * t| ^ q) = fun t ↦ ‖v‖ ^ q * |t| ^ q := by
      funext t
      rw [abs_mul, abs_of_nonneg (norm_nonneg v), Real.mul_rpow (norm_nonneg v) (abs_nonneg t)]
    rw [heq]
    exact (integrable_abs_rpow_gaussianReal hq).const_mul _
  have hint_map : Integrable (fun s : ℝ ↦ |s| ^ q) (P.map (fun g ↦ v.ofLp ⬝ᵥ g)) := by
    rw [hmap, integrable_map_measure (by fun_prop : Continuous _).aestronglyMeasurable
      (by fun_prop : Measurable _).aemeasurable]
    exact hint_t
  have hint_g : Integrable (fun g : Fin d → ℝ ↦ |⟪v, WithLp.toLp 2 g⟫| ^ q) P := by
    simp_rw [hinner_eq]
    exact (integrable_map_measure (by fun_prop : Continuous _).aestronglyMeasurable
      hmeas_dot.aemeasurable).mp hint_map
  refine ⟨hint_g, ?_⟩
  simp_rw [hinner_eq]
  have h1 : ∫ g : Fin d → ℝ, |v.ofLp ⬝ᵥ g| ^ q ∂P =
      ∫ s : ℝ, |s| ^ q ∂(P.map (fun g ↦ v.ofLp ⬝ᵥ g)) :=
    (integral_map hmeas_dot.aemeasurable
      (by fun_prop : Continuous fun s : ℝ ↦ |s| ^ q).aestronglyMeasurable).symm
  rw [h1, hmap, integral_map (by fun_prop : Measurable fun t : ℝ ↦ ‖v‖ * t).aemeasurable
    (by fun_prop : Continuous fun s : ℝ ↦ |s| ^ q).aestronglyMeasurable]
  have heq : (fun t : ℝ ↦ |‖v‖ * t| ^ q) = fun t ↦ ‖v‖ ^ q * |t| ^ q := by
    funext t
    rw [abs_mul, abs_of_nonneg (norm_nonneg v), Real.mul_rpow (norm_nonneg v) (abs_nonneg t)]
  rw [heq, integral_const_mul, mul_comm]

private lemma integrable_norm_rpow_pi_gaussianReal {d : ℕ} {q : ℝ} (hq : 1 ≤ q) :
    Integrable (fun g : Fin d → ℝ ↦ ‖WithLp.toLp 2 g‖ ^ q)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  set P := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hq0 : 0 < q := by linarith
  have hcoord : ∀ j : Fin d, Integrable (fun g : Fin d → ℝ ↦ |g j| ^ q) P := fun j ↦ by
    have hpres : MeasurePreserving (Function.eval j) P (gaussianReal 0 1) :=
      measurePreserving_eval _ j
    exact (hpres.integrable_comp (integrable_abs_rpow_gaussianReal hq).aestronglyMeasurable).2
      (integrable_abs_rpow_gaussianReal hq)
  have hdom : Integrable (fun g : Fin d → ℝ ↦ ((d : ℝ) ^ (q / 2)) * ∑ j : Fin d, |g j| ^ q) P :=
    (integrable_finsetSum _ fun j _ ↦ hcoord j).const_mul _
  refine hdom.mono'
    ((by fun_prop : Continuous fun g : Fin d → ℝ ↦ ‖WithLp.toLp 2 g‖).rpow_const
      fun _ ↦ Or.inr hq0.le).aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : ‖WithLp.toLp 2 g‖ = 0 := by rw [EuclideanSpace.norm_eq]; simp
    simp [h0, Real.zero_rpow hq0.ne']
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin d ↦ |g j|) hne
  have hnorm_le : ‖WithLp.toLp 2 g‖ ≤ √(d : ℝ) * |g j₀| := by
    have hsq : ‖WithLp.toLp 2 g‖ ^ 2 ≤ (√(d : ℝ) * |g j₀|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      calc ∑ j : Fin d, ‖g j‖ ^ 2
          ≤ ∑ _j : Fin d, |g j₀| ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
              (hj₀ j (Finset.mem_univ j)) 2
        _ = (d : ℝ) * |g j₀| ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [norm_nonneg (WithLp.toLp 2 g),
      mul_nonneg (Real.sqrt_nonneg (d : ℝ)) (abs_nonneg (g j₀))]
  calc ‖WithLp.toLp 2 g‖ ^ q
      ≤ (√(d : ℝ) * |g j₀|) ^ q := Real.rpow_le_rpow (norm_nonneg _) hnorm_le hq0.le
    _ = √(d : ℝ) ^ q * |g j₀| ^ q := Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _)
    _ = (d : ℝ) ^ (q / 2) * |g j₀| ^ q := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg d), one_div_mul_eq_div]
    _ ≤ (d : ℝ) ^ (q / 2) * ∑ j : Fin d, |g j| ^ q :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun j : Fin d ↦ |g j| ^ q)
            (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) q) (Finset.mem_univ j₀))
          (Real.rpow_nonneg (Nat.cast_nonneg d) _)

/-- **Finite isometric embedding $\ell_2^d \hookrightarrow \ell_p^N$**: for every `p ∈ [1, ∞]`
(`p : ENNReal` with `[Fact (1 ≤ p)]`) and every finite family of points
`x : Fin n → EuclideanSpace ℝ (Fin d)`, there exist `N : ℕ` and an exact isometric embedding
`φ : Fin n → LpSpace p N`. -/
theorem exists_lp_isometry_of_euclidean {p : ENNReal} [Fact (1 ≤ p)] {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ (N : ℕ) (φ : Fin n → LpSpace p N), ∀ i j : Fin n, dist (φ i) (φ j) = dist (x i) (x j) := by
  by_cases hp_top : p = ⊤
  · -- Case `p = ∞`: Fréchet embedding into `LpSpace ⊤ n`.
    subst hp_top
    refine ⟨n, fun i ↦ WithLp.toLp ⊤ fun k : Fin n ↦ dist (x i) (x k), fun i j ↦ ?_⟩
    have : Nonempty (Fin n) := ⟨i⟩
    rw [dist_eq_norm, PiLp.norm_eq_ciSup]
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun k ↦ ?_
      simp only [PiLp.sub_apply, Real.norm_eq_abs]
      exact abs_dist_sub_le (x i) (x j) (x k)
    · have hle := le_ciSup (f := fun k : Fin n ↦ ‖(WithLp.toLp ⊤ fun l ↦ dist (x i) (x l)) k -
          (WithLp.toLp ⊤ fun l ↦ dist (x j) (x l)) k‖) (Set.finite_range _).bddAbove j
      simp only [Real.norm_eq_abs, dist_self, sub_zero, abs_of_nonneg dist_nonneg] at hle
      exact hle
  · -- Case `1 ≤ p < ∞`: Gaussian spherical moment identity + convex hull + Hahn–Banach.
    have hp1_real : (1 : ℝ) ≤ p.toReal := by
      have h1 : (1 : ENNReal) ≤ p := Fact.out
      simpa using ENNReal.toReal_mono hp_top h1
    have hofReal : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_top
    generalize hq : p.toReal = q at hp1_real hofReal
    subst hofReal
    have hq0 : 0 < q := by linarith
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine ⟨0, fun _ ↦ 0, fun i j ↦ ?_⟩
      have hxi : x i = 0 := by ext k; exact Fin.elim0 k
      have hxj : x j = 0 := by ext k; exact Fin.elim0 k
      simp [hxi, hxj]
    set P := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
    set cq : ℝ := ∫ t : ℝ, |t| ^ q ∂(gaussianReal 0 1)
    have hcq_pos : 0 < cq := pos_integral_abs_rpow_gaussianReal hp1_real
    set Z : ℝ := ∫ g : Fin d → ℝ, ‖WithLp.toLp 2 g‖ ^ q ∂P
    have hZ_int : Integrable (fun g : Fin d → ℝ ↦ ‖WithLp.toLp 2 g‖ ^ q) P :=
      integrable_norm_rpow_pi_gaussianReal hp1_real
    have hZ_pos : 0 < Z := by
      have h0 : (⟨0, hd⟩ : Fin d) = ⟨0, hd⟩ := rfl
      have hpres : MeasurePreserving (Function.eval (⟨0, hd⟩ : Fin d)) P (gaussianReal 0 1) :=
        measurePreserving_eval _ _
      have hint0 : Integrable (fun g : Fin d → ℝ ↦ |g ⟨0, hd⟩| ^ q) P :=
        (hpres.integrable_comp (integrable_abs_rpow_gaussianReal hp1_real).aestronglyMeasurable).2
          (integrable_abs_rpow_gaussianReal hp1_real)
      have heval0 : ∫ g : Fin d → ℝ, |g ⟨0, hd⟩| ^ q ∂P = cq := by
        dsimp only [cq]
        rw [← hpres.map_eq, integral_map hpres.measurable.aemeasurable
          (by rw [hpres.map_eq]
              exact (integrable_abs_rpow_gaussianReal hp1_real).aestronglyMeasurable)]
      have hmono : cq ≤ Z := by
        rw [← heval0]
        refine integral_mono hint0 hZ_int fun g ↦ ?_
        have hle : |g ⟨0, hd⟩| ≤ ‖WithLp.toLp 2 g‖ := by
          have := PiLp.norm_apply_le (WithLp.toLp 2 g) ⟨0, hd⟩
          simpa [Real.norm_eq_abs] using this
        exact Real.rpow_le_rpow (abs_nonneg _) hle hq0.le
      linarith
    -- Map unit vectors `u ∈ S^{d-1}` to the pairwise tuple `(|⟪x i - x j, u⟫|^q)_{i, j}`.
    let Φ : EuclideanSpace ℝ (Fin d) → (Fin n × Fin n → ℝ) :=
      fun u p ↦ |⟪x p.1 - x p.2, u⟫| ^ q
    have hΦ_cont : Continuous Φ := continuous_pi fun p ↦
      ((continuous_const.inner continuous_id).abs).rpow_const fun _ ↦ Or.inr hq0.le
    let S_sph : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1
    let K : Set (Fin n × Fin n → ℝ) := convexHull ℝ (Φ '' S_sph)
    have hK_compact : IsCompact K := ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).image
      hΦ_cont).convexHull
    have hK_convex : Convex ℝ K := convex_convexHull ℝ _
    let y : Fin n × Fin n → ℝ := fun p ↦ (cq / Z) * ‖x p.1 - x p.2‖ ^ q
    have hy_mem : y ∈ K := by
      by_contra hy_not
      obtain ⟨φ, α, hφy, hφK⟩ :=
        geometric_hahn_banach_point_closed hK_convex hK_compact.isClosed hy_not
      let w : Fin n × Fin n → ℝ := fun p ↦ φ (Pi.single p 1)
      have hφ_eval : ∀ z : Fin n × Fin n → ℝ, φ z = ∑ p : Fin n × Fin n, w p * z p := by
        intro z
        have hz : z = ∑ p : Fin n × Fin n, z p • (Pi.single p (1 : ℝ) : Fin n × Fin n → ℝ) := by
          ext q'; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hz]
        rw [map_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [map_smul, smul_eq_mul]; dsimp only [w]; ring
      have hpt : ∀ g : Fin d → ℝ, α * ‖WithLp.toLp 2 g‖ ^ q ≤ φ (Φ (WithLp.toLp 2 g)) := by
        intro g
        by_cases hg : WithLp.toLp 2 g = 0
        · have hΦ0 : Φ 0 = 0 := by
            ext p; simp [Φ, Real.zero_rpow hq0.ne']
          rw [hg, norm_zero, Real.zero_rpow hq0.ne', mul_zero, hΦ0, map_zero]
        · have hgn_pos : 0 < ‖WithLp.toLp 2 g‖ := norm_pos_iff.mpr hg
          let u : EuclideanSpace ℝ (Fin d) := ‖WithLp.toLp 2 g‖⁻¹ • WithLp.toLp 2 g
          have hu_mem : u ∈ S_sph := by
            rw [Metric.mem_sphere, dist_zero_right]
            simp [u, norm_smul, inv_mul_cancel₀ hgn_pos.ne']
          have hΦ_scale : Φ (WithLp.toLp 2 g) = (‖WithLp.toLp 2 g‖ ^ q) • Φ u := by
            ext p
            simp only [Φ, Pi.smul_apply, smul_eq_mul, u, real_inner_smul_right, abs_mul,
              abs_of_pos (inv_pos.mpr hgn_pos),
              Real.mul_rpow (inv_nonneg.mpr hgn_pos.le) (abs_nonneg _), Real.inv_rpow hgn_pos.le]
            field_simp [(Real.rpow_pos_of_pos hgn_pos q).ne']
          rw [hΦ_scale, map_smul, smul_eq_mul]
          have hαu : α ≤ φ (Φ u) :=
            (hφK (Φ u) (subset_convexHull ℝ _ (Set.mem_image_of_mem Φ hu_mem))).le
          exact mul_le_mul_of_nonneg_left hαu (Real.rpow_nonneg hgn_pos.le q) |> fun h ↦ by linarith
      have hφ_int : Integrable (fun g : Fin d → ℝ ↦ φ (Φ (WithLp.toLp 2 g))) P := by
        have heq : (fun g : Fin d → ℝ ↦ φ (Φ (WithLp.toLp 2 g))) =
            fun g ↦ ∑ p : Fin n × Fin n, w p * |⟪x p.1 - x p.2, WithLp.toLp 2 g⟫| ^ q := by
          funext g; exact hφ_eval _
        rw [heq]
        exact integrable_finsetSum _ fun p _ ↦
          (integral_abs_inner_rpow_pi_gaussianReal hp1_real (x p.1 - x p.2)).1.const_mul (w p)
      have hmono := integral_mono (hZ_int.const_mul α) hφ_int hpt
      have hlhs : ∫ g : Fin d → ℝ, α * ‖WithLp.toLp 2 g‖ ^ q ∂P = α * Z := by
        rw [integral_const_mul]
      have hrhs : ∫ g : Fin d → ℝ, φ (Φ (WithLp.toLp 2 g)) ∂P = Z * φ y := by
        have heq : (fun g : Fin d → ℝ ↦ φ (Φ (WithLp.toLp 2 g))) =
            fun g ↦ ∑ p : Fin n × Fin n, w p * |⟪x p.1 - x p.2, WithLp.toLp 2 g⟫| ^ q := by
          funext g; exact hφ_eval _
        rw [heq, integral_finsetSum _ fun p _ ↦
          (integral_abs_inner_rpow_pi_gaussianReal hp1_real (x p.1 - x p.2)).1.const_mul (w p)]
        rw [hφ_eval y, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [integral_const_mul, (integral_abs_inner_rpow_pi_gaussianReal hp1_real (x p.1 -
          x p.2)).2]
        dsimp only [y, cq]
        field_simp [hZ_pos.ne']
      rw [hlhs, hrhs] at hmono
      have hle : α ≤ φ y := by nlinarith
      linarith
    -- Extract finite convex combination from `y ∈ convexHull ℝ (Φ '' S_sph)`.
    rw [mem_convexHull_iff_exists_fintype] at hy_mem
    obtain ⟨ι, hfin, w, z, hw_nn, _, hz_mem, hz_sum⟩ := hy_mem
    have hu_ex : ∀ r : ι, ∃ u : EuclideanSpace ℝ (Fin d), Φ u = z r := fun r ↦ by
      rcases hz_mem r with ⟨u, -, hu⟩
      exact ⟨u, hu⟩
    choose u hu using hu_ex
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let N : ℕ := Fintype.card ι
    let coeff : Fin N → ℝ := fun r ↦ ((Z / cq) * w (e r)) ^ (1 / q)
    let φ : Fin n → LpSpace (ENNReal.ofReal q) N := fun i ↦
      WithLp.toLp (ENNReal.ofReal q) fun r : Fin N ↦ coeff r * ⟪x i, u (e r)⟫
    refine ⟨N, φ, fun i j ↦ ?_⟩
    have htoReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
    rw [dist_eq_norm, PiLp.norm_eq_sum (by rw [htoReal]; exact hq0), htoReal]
    have hsum_eq : ∑ r : Fin N, ‖(φ i - φ j) r‖ ^ q = ‖x i - x j‖ ^ q := by
      have hterm : ∀ r : Fin N, ‖(φ i - φ j) r‖ ^ q =
          (Z / cq) * (w (e r) * |⟪x i - x j, u (e r)⟫| ^ q) := by
        intro r
        have hsub : (φ i - φ j) r = coeff r * ⟪x i - x j, u (e r)⟫ := by
          simp only [PiLp.sub_apply, φ, inner_sub_left]; ring
        rw [hsub, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (mul_nonneg (by positivity) (hw_nn (e r))) _),
          Real.mul_rpow (Real.rpow_nonneg (mul_nonneg (by positivity) (hw_nn (e r))) _)
            (abs_nonneg _),
          ← Real.rpow_mul (mul_nonneg (by positivity) (hw_nn (e r))),
          one_div_mul_cancel hq0.ne', Real.rpow_one]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hcomb : ∑ r : Fin N, w (e r) * |⟪x i - x j, u (e r)⟫| ^ q = y (i, j) := by
        have h1 := congrFun hz_sum (i, j)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
        rw [← h1]
        refine Fintype.sum_equiv e _ _ fun r ↦ ?_
        rw [← hu (e r)]
      rw [hcomb]
      dsimp only [y]
      field_simp [hZ_pos.ne', hcq_pos.ne']
    rw [hsum_eq, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq0.ne', Real.rpow_one,
      dist_eq_norm]

/-! ### Part 2: Theorem 3.2 (`thm:LBL2toLinfty`) -/

/-- Antipodal standard-basis point `±e_i` in `LpSpace p n`, indexed by `Fin n × Bool`. -/
private def antipodalBasisPoint (p : ENNReal) (n : ℕ) (idx : Fin n × Bool) : LpSpace p n :=
  WithLp.toLp p (Pi.single idx.1 (if idx.2 then (1 : ℝ) else -1))

private lemma dist_antipodalBasis_same {p : ENNReal} [Fact (1 ≤ p)] {n : ℕ} (i : Fin n) :
    dist (antipodalBasisPoint p n (i, true)) (antipodalBasisPoint p n (i, false)) = 2 := by
  have : Nonempty (Fin n) := ⟨i⟩
  have hsub : antipodalBasisPoint p n (i, true) - antipodalBasisPoint p n (i, false) =
      WithLp.toLp p (Pi.single i (2 : ℝ)) := by
    ext k
    simp only [PiLp.sub_apply, antipodalBasisPoint, Pi.single_apply]
    by_cases hki : k = i
    · simp [hki]; norm_num
    · simp [hki]
  rw [dist_eq_norm, hsub]
  by_cases hp_top : p = ⊤
  · subst hp_top
    rw [PiLp.norm_eq_ciSup]
    refine le_antisymm (ciSup_le fun k ↦ ?_) ?_
    · simp only [Pi.single_apply, Real.norm_eq_abs]; split_ifs <;> norm_num
    · have hle := le_ciSup (f := fun k : Fin n ↦ ‖(Pi.single i (2 : ℝ) : Fin n → ℝ) k‖)
        (Set.finite_range _).bddAbove i
      simpa using hle
  · have hp_pos : 0 < p.toReal := by
      have h1 : (1 : ENNReal) ≤ p := Fact.out
      have := ENNReal.toReal_mono hp_top h1
      linarith [show (1 : ENNReal).toReal = 1 from ENNReal.toReal_one]
    rw [PiLp.norm_eq_sum hp_pos]
    have hsum : ∑ k : Fin n, ‖(Pi.single i (2 : ℝ) : Fin n → ℝ) k‖ ^ p.toReal = 2 ^ p.toReal := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [Pi.single_eq_of_ne hki, Real.zero_rpow hp_pos.ne']
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div_cancel hp_pos.ne',
      Real.rpow_one]

private lemma dist_antipodalBasis_ne {p : ENNReal} [Fact (1 ≤ p)] {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) (b₁ b₂ : Bool) :
    dist (antipodalBasisPoint p n (i, b₁)) (antipodalBasisPoint p n (j, b₂)) =
      (2 : ℝ) ^ (p.toReal⁻¹) := by
  have : Nonempty (Fin n) := ⟨i⟩
  have hcoord : ∀ k : Fin n,
      ‖(antipodalBasisPoint p n (i, b₁) - antipodalBasisPoint p n (j, b₂)) k‖ =
        if k = i ∨ k = j then 1 else 0 := by
    intro k
    simp only [PiLp.sub_apply, antipodalBasisPoint, Pi.single_apply, Real.norm_eq_abs]
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte, true_or, hij, sub_zero]
      cases b₁ <;> norm_num
    · by_cases hkj : k = j
      · subst hkj
        simp only [hki, ↓reduceIte, or_true, zero_sub, abs_neg]
        cases b₂ <;> norm_num
      · simp [hki, hkj]
  rw [dist_eq_norm]
  by_cases hp_top : p = ⊤
  · subst hp_top
    simp only [ENNReal.toReal_top, inv_zero, Real.rpow_zero]
    rw [PiLp.norm_eq_ciSup]
    refine le_antisymm (ciSup_le fun k ↦ ?_) ?_
    · rw [hcoord k]; split_ifs <;> norm_num
    · have hle := le_ciSup
        (f := fun k : Fin n ↦ ‖(antipodalBasisPoint ⊤ n (i, b₁) -
          antipodalBasisPoint ⊤ n (j, b₂)) k‖)
        (Set.finite_range _).bddAbove i
      rw [hcoord i] at hle
      simpa using hle
  · have hp_pos : 0 < p.toReal := by
      have h1 : (1 : ENNReal) ≤ p := Fact.out
      have := ENNReal.toReal_mono hp_top h1
      linarith [show (1 : ENNReal).toReal = 1 from ENNReal.toReal_one]
    rw [PiLp.norm_eq_sum hp_pos]
    have hsum : ∑ k : Fin n, ‖(antipodalBasisPoint p n (i, b₁) -
        antipodalBasisPoint p n (j, b₂)) k‖ ^ p.toReal = 2 := by
      have hpair : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hpair]
      · rw [Finset.sum_pair hij, hcoord i, hcoord j]
        simp; norm_num
      · intro k _ hk
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp only [hcoord k, not_or.mpr hk, ↓reduceIte, Real.zero_rpow hp_pos.ne']
    rw [hsum, one_div]

private lemma antipodalBasisPoint_injective {p : ENNReal} [Fact (1 ≤ p)] {n : ℕ} :
    Function.Injective (antipodalBasisPoint p n) := by
  intro ⟨i, b₁⟩ ⟨j, b₂⟩ heq
  have h0 : dist (antipodalBasisPoint p n (i, b₁)) (antipodalBasisPoint p n (j, b₂)) = 0 := by
    rw [heq, dist_self]
  by_cases hij : i = j
  · subst hij
    cases b₁ <;> cases b₂
    · rfl
    · rw [dist_comm, dist_antipodalBasis_same] at h0; norm_num at h0
    · rw [dist_antipodalBasis_same] at h0; norm_num at h0
    · rfl
  · rw [dist_antipodalBasis_ne hij] at h0
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (p.toReal⁻¹) := by positivity
    linarith

/-- Core direct lower bound for the antipodal basis `{±e_i}` in `LpSpace p n`:
every embedding into `LinfSpace D` with distortion `< 2 ^ (1 - p.toReal⁻¹)` has `n ≤ D`. -/
private lemma antipodalBasis_linf_dim_lb {p : ENNReal} [Fact (1 ≤ p)] (n : ℕ) :
    let A : Finset (LpSpace p n) := Finset.univ.image (antipodalBasisPoint p n)
    A.card = 2 * n ∧
    ∀ {D : ℕ} {f : ↥A → LinfSpace D} {t : ℝ},
      HasDistortion f t → t < (2 : ℝ) ^ (1 - p.toReal⁻¹) → n ≤ D := by
  intro A
  have hcard : A.card = 2 * n := by
    rw [Finset.card_image_of_injective _ antipodalBasisPoint_injective]
    simp [mul_comm]
  refine ⟨hcard, fun {D f t} hf ht ↦ ?_⟩
  rw [hasDistortion_iff] at hf
  let pt (i : Fin n) (b : Bool) : ↥A :=
    ⟨antipodalBasisPoint p n (i, b), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  -- For each `i : Fin n`, pick a coordinate `k i : Fin D` achieving `|f (e_i) k - f (-e_i) k| ≥ 2`.
  have hsat : ∀ i : Fin n, ∃ k : Fin D, 2 ≤ |f (pt i true) k - f (pt i false) k| := by
    intro i
    have hge : 2 ≤ dist (f (pt i true)) (f (pt i false)) := by
      have h1 := (hf (pt i true) (pt i false)).1
      rw [Subtype.dist_eq, dist_antipodalBasis_same] at h1
      exact h1
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · have h0 : dist (f (pt i true)) (f (pt i false)) = 0 := by
        rw [dist_eq_norm, PiLp.norm_eq_ciSup]; simp
      linarith
    have hne : (Finset.univ : Finset (Fin D)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hD⟩⟩
    have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ
      (fun k : Fin D ↦ |f (pt i true) k - f (pt i false) k|) hne
    refine ⟨k, hge.trans ?_⟩
    rw [dist_eq_norm, PiLp.norm_eq_ciSup]
    refine ciSup_le fun r ↦ ?_
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using hk r (Finset.mem_univ r)
  choose coord hcoord using hsat
  have hinj : Function.Injective coord := by
    intro i j hij_coord
    by_contra hij
    have hcross := exists_cross_abs_sub_ge_min
      (f (pt i true) (coord i)) (f (pt i false) (coord i))
      (f (pt j true) (coord i)) (f (pt j false) (coord i))
    have hge2 : 2 ≤ min |f (pt i true) (coord i) - f (pt i false) (coord i)|
        |f (pt j true) (coord i) - f (pt j false) (coord i)| :=
      le_min (hcoord i) (by rw [hij_coord]; exact hcoord j)
    have hpair_lt : ∀ b₁ b₂ : Bool, |f (pt i b₁) (coord i) - f (pt j b₂) (coord i)| < 2 := by
      intro b₁ b₂
      have hle_dist : |f (pt i b₁) (coord i) - f (pt j b₂) (coord i)| ≤
          dist (f (pt i b₁)) (f (pt j b₂)) := by
        rw [dist_eq_norm, PiLp.norm_eq_ciSup]
        have h1 := le_ciSup (f := fun r : Fin D ↦ ‖(f (pt i b₁) - f (pt j b₂)) r‖)
          (Set.finite_range _).bddAbove (coord i)
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using h1
      have hub := (hf (pt i b₁) (pt j b₂)).2
      rw [Subtype.dist_eq, dist_antipodalBasis_ne hij] at hub
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (p.toReal⁻¹) := by positivity
      have hprod : (2 : ℝ) ^ (1 - p.toReal⁻¹) * (2 : ℝ) ^ (p.toReal⁻¹) = 2 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num
      have hlt2 : t * (2 : ℝ) ^ (p.toReal⁻¹) < 2 := by
        calc t * (2 : ℝ) ^ (p.toReal⁻¹)
            < (2 : ℝ) ^ (1 - p.toReal⁻¹) * (2 : ℝ) ^ (p.toReal⁻¹) :=
              mul_lt_mul_of_pos_right ht hpow_pos
          _ = 2 := hprod
      linarith
    have hmax_lt : max (max |f (pt i true) (coord i) - f (pt j true) (coord i)|
          |f (pt i true) (coord i) - f (pt j false) (coord i)|)
        (max |f (pt i false) (coord i) - f (pt j true) (coord i)|
          |f (pt i false) (coord i) - f (pt j false) (coord i)|) < 2 :=
      max_lt (max_lt (hpair_lt true true) (hpair_lt true false))
        (max_lt (hpair_lt false true) (hpair_lt false false))
    linarith
  have hcard_le := Fintype.card_le_of_injective coord hinj
  simpa using hcard_le

/-- **Theorem 3.2 (`thm:LBL2toLinfty`)**: for every `p ∈ [1, ∞]` and `n : ℕ`, there exist a
dimension `M : ℕ` and a `2n`-point set `A ⊆ ℓ_p^M` such that every embedding of `A` into
`LinfSpace D` with distortion strictly less than `2 ^ max (1 / 2) (1 - p.toReal⁻¹)` has `n ≤ D`.
-/
theorem thm_lb_lp_to_linfty {p : ENNReal} [Fact (1 ≤ p)] (n : ℕ) :
    ∃ (M : ℕ) (A : Finset (LpSpace p M)),
      A.card = 2 * n ∧
      ∀ {D : ℕ} {f : ↥A → LinfSpace D} {t : ℝ},
        HasDistortion f t → t < (2 : ℝ) ^ max (1 / 2 : ℝ) (1 - p.toReal⁻¹) → n ≤ D := by
  by_cases hp2 : 2 ≤ p
  · -- For `p ≥ 2`, `1 - 1/p ≥ 1/2`, so the antipodal basis `{±e_i}` in `LpSpace p n` works.
    have hmax : max (1 / 2 : ℝ) (1 - p.toReal⁻¹) = 1 - p.toReal⁻¹ := by
      refine max_eq_right ?_
      by_cases hp_top : p = ⊤
      · subst hp_top; norm_num
      · have h2 : (2 : ℝ) ≤ p.toReal := by
          simpa using ENNReal.toReal_mono hp_top hp2
        have hinv : p.toReal⁻¹ ≤ (1 / 2 : ℝ) := by
          rw [one_div]; exact inv_anti₀ (by norm_num) h2
        linarith
    obtain ⟨hcard, hlb⟩ := antipodalBasis_linf_dim_lb (p := p) n
    refine ⟨n, Finset.univ.image (antipodalBasisPoint p n), hcard, fun hf ht ↦ ?_⟩
    rw [hmax] at ht
    exact hlb hf ht
  · -- For `1 ≤ p < 2`, `max (1/2) (1 - 1/p) = 1/2`, transfer the `p = 2` lower bound via
    -- `exists_lp_isometry_of_euclidean`.
    have hp_lt2 : p < 2 := not_le.mp hp2
    have hp_ne_top : p ≠ ⊤ := ne_top_of_lt hp_lt2
    have hmax : max (1 / 2 : ℝ) (1 - p.toReal⁻¹) = 1 / 2 := by
      refine max_eq_left ?_
      have h1 : (1 : ℝ) ≤ p.toReal := by
        have h : (1 : ENNReal) ≤ p := Fact.out
        simpa using ENNReal.toReal_mono hp_ne_top h
      have h2 : p.toReal ≤ 2 := by
        simpa using ENNReal.toReal_mono (by norm_num : (2 : ENNReal) ≠ ⊤) hp_lt2.le
      have hinv : (1 / 2 : ℝ) ≤ p.toReal⁻¹ := by
        rw [one_div]; exact inv_anti₀ (by linarith) h2
      linarith
    let A₂ : Finset (LpSpace 2 n) := Finset.univ.image (antipodalBasisPoint 2 n)
    obtain ⟨hcard₂, hlb₂⟩ := antipodalBasis_linf_dim_lb (p := 2) n
    let e₂ : Fin A₂.card ≃ ↥A₂ := (Fintype.equivFinOfCardEq (Fintype.card_coe A₂)).symm
    obtain ⟨M, φ, hφ⟩ := exists_lp_isometry_of_euclidean (p := p) (fun i ↦ (e₂ i).1)
    have hφ_inj : Function.Injective φ := by
      intro i j hij
      have h0 : dist (e₂ i) (e₂ j) = 0 := by
        rw [Subtype.dist_eq, ← hφ i j, hij, dist_self]
      exact e₂.injective (dist_eq_zero.mp h0)
    let A : Finset (LpSpace p M) := Finset.univ.image φ
    have hcard : A.card = 2 * n := by
      rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin]
      exact hcard₂
    refine ⟨M, A, hcard, fun {D f t} hf ht ↦ ?_⟩
    rw [hmax] at ht
    let f₂ : ↥A₂ → LinfSpace D := fun u ↦
      f ⟨φ (e₂.symm u), Finset.mem_image_of_mem φ (Finset.mem_univ _)⟩
    have hf₂ : HasDistortion f₂ t := by
      rw [hasDistortion_iff] at hf ⊢
      intro u v
      have h := hf ⟨φ (e₂.symm u), Finset.mem_image_of_mem φ (Finset.mem_univ _)⟩
        ⟨φ (e₂.symm v), Finset.mem_image_of_mem φ (Finset.mem_univ _)⟩
      have hdist : dist (φ (e₂.symm u)) (φ (e₂.symm v)) = dist u v := by
        rw [hφ, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← Subtype.dist_eq]
      simpa only [f₂, Subtype.dist_eq, hdist] using h
    have ht' : t < (2 : ℝ) ^ (1 - (2 : ENNReal).toReal⁻¹) := by
      have : (1 - (2 : ENNReal).toReal⁻¹ : ℝ) = 1 / 2 := by norm_num
      rwa [this]
    exact hlb₂ hf₂ ht'

end

end Papers.arxiv_1907_06857

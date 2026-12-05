module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Yousef, R. Khalil, B. Mutabagani, "On
   the farthest point problem in Banach spaces", arXiv:1903.00294v1,
   https://arxiv.org/abs/1903.00294. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.FarthestPoint
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_1903_00294.Preliminaries

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Zorn
import Mathlib.Topology.Sequences

/-!
# Main Results on Uniquely Remotal Sets in Banach Spaces and $\ell^1(\mathbb{R})$

This module formalizes Section 3 (`Main Results`) of A. Yousef, R. Khalil, and B. Mutabagani,
*On the farthest point problem in Banach spaces* (`arXiv:1903.00294v1`):

* `Papers.arxiv_1903_00294.farthestBallFamily`: the family
  `J = { B[y, ‖y - e₀‖] | F(y) = e₀ }` of closed balls associated with a farthest point `e₀`.
* `Papers.arxiv_1903_00294.theorem_3_1`: existence of a maximal element in `J` under reverse
  inclusion (`B₁ ≤ B₂ ↔ B₂ ⊆ B₁`) in an arbitrary real Banach space (Theorem 3.1).
* `Papers.arxiv_1903_00294.theorem_3_2`: every uniquely remotal subset of `ℓ¹(ℕ, ℝ)` is a
  singleton (Theorem 3.2).
* `Papers.arxiv_1903_00294.isUniquelyRemotal_lp_one_singleton_witness` and
  `Papers.arxiv_1903_00294.not_isUniquelyRemotal_lp_one_two_points`: intended-domain
  non-vacuity and sharpness witnesses in `ℓ¹(ℕ, ℝ)`.

## Source correspondence

- Source preprint: `uniquely_remotal_in_l_1.tex` (`arXiv:1903.00294v1`).
- Section 3 setup (lines 131–135): `Papers.arxiv_1903_00294.farthestBallFamily`.
- Theorem 3.1 (Section 3, lines 136–153): `Papers.arxiv_1903_00294.theorem_3_1`.
- Theorem 3.2 (Section 3, lines 156–184): `Papers.arxiv_1903_00294.theorem_3_2`.
-/

public section

open Filter Metric NormedSpace Set Topology
open scoped ENNReal lp

namespace Papers.arxiv_1903_00294

/-- The family `J = { B[y, ‖y - e₀‖] | F(y) = e₀ }` of closed balls centered at points whose
unique farthest point in `E` is `e₀` (`arXiv:1903.00294v1`, Section 3). -/
def farthestBallFamily {X : Type*} [NormedAddCommGroup X] (E : Set X) (e₀ : X) :
    Set (Set X) :=
  { B : Set X | ∃ y : X, farthestPoint E y = e₀ ∧ B = Metric.closedBall y ‖y - e₀‖ }

/-- Membership characterization for `farthestBallFamily E e₀`. -/
theorem mem_farthestBallFamily_iff {X : Type*} [NormedAddCommGroup X] (E : Set X) (e₀ : X)
    (B : Set X) :
    B ∈ farthestBallFamily E e₀ ↔
      ∃ y : X, farthestPoint E y = e₀ ∧ B = Metric.closedBall y ‖y - e₀‖ :=
  Iff.rfl

section BallGeometry

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma norm_sub_le_of_closedBall_subset {y₁ y₂ e₀ : X}
    (hsub : Metric.closedBall y₂ ‖y₂ - e₀‖ ⊆ Metric.closedBall y₁ ‖y₁ - e₀‖) :
    ‖y₂ - e₀‖ ≤ ‖y₁ - e₀‖ := by
  by_cases hX : Subsingleton X
  · have h1 : y₁ = e₀ := Subsingleton.elim y₁ e₀
    have h2 : y₂ = e₀ := Subsingleton.elim y₂ e₀
    simp [h1, h2]
  · rw [not_subsingleton_iff_nontrivial] at hX
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : X)
    let u : X := ‖w₀‖⁻¹ • w₀
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w₀)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀)]
    set r₁ : ℝ := ‖y₁ - e₀‖
    set r₂ : ℝ := ‖y₂ - e₀‖
    have hr₂ : 0 ≤ r₂ := norm_nonneg _
    have hmem_plus : y₂ + r₂ • u ∈ Metric.closedBall y₂ r₂ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
        Real.norm_of_nonneg hr₂]
    have hmem_minus : y₂ - r₂ • u ∈ Metric.closedBall y₂ r₂ := by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu, mul_one,
        Real.norm_of_nonneg hr₂]
    have h1 : ‖(y₂ + r₂ • u) - y₁‖ ≤ r₁ := by
      simpa [dist_eq_norm] using mem_closedBall.mp (hsub hmem_plus)
    have h2 : ‖(y₂ - r₂ • u) - y₁‖ ≤ r₁ := by
      simpa [dist_eq_norm] using mem_closedBall.mp (hsub hmem_minus)
    have hdiff : ((y₂ + r₂ • u) - y₁) - ((y₂ - r₂ • u) - y₁) = (2 * r₂) • u := by
      module
    have hnorm_diff : ‖((y₂ + r₂ • u) - y₁) - ((y₂ - r₂ • u) - y₁)‖ = 2 * r₂ := by
      rw [hdiff, norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)]
    have htri : ‖((y₂ + r₂ • u) - y₁) - ((y₂ - r₂ • u) - y₁)‖ ≤ r₁ + r₁ :=
      (norm_sub_le _ _).trans (add_le_add h1 h2)
    linarith

private lemma closedBall_eq_of_subset_of_radius_eq {y₁ y₂ : X} {r : ℝ} (hr : 0 ≤ r)
    (hsub : Metric.closedBall y₂ r ⊆ Metric.closedBall y₁ r) :
    Metric.closedBall y₂ r = Metric.closedBall y₁ r := by
  suffices h : y₂ = y₁ by rw [h]
  by_contra hne
  set d : ℝ := ‖y₂ - y₁‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let z : X := y₂ + (r / d) • (y₂ - y₁)
  have hz_mem : z ∈ Metric.closedBall y₂ r := by
    rw [mem_closedBall, dist_eq_norm]
    dsimp only [z]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hr hd.le),
      div_mul_cancel₀ _ hd.ne']
  have hz_in : ‖z - y₁‖ ≤ r := by
    simpa [dist_eq_norm] using mem_closedBall.mp (hsub hz_mem)
  have hz_sub : z - y₁ = (1 + r / d) • (y₂ - y₁) := by
    dsimp only [z]
    rw [add_smul, one_smul]
    abel
  have hpos : 0 < 1 + r / d := by positivity
  have hz_out : ‖z - y₁‖ = d + r := by
    rw [hz_sub, norm_smul, Real.norm_of_nonneg hpos.le, add_mul, one_mul,
      div_mul_cancel₀ _ hd.ne']
  linarith

private lemma dist_ge_of_notMem_closedBall_of_subset {y z w : X} {r_y ρ : ℝ}
    (hr_y : 0 ≤ r_y)
    (hsub : Metric.closedBall y r_y ⊆ Metric.closedBall z ρ)
    (hw : w ∉ Metric.closedBall z ρ) :
    r_y + (‖w - z‖ - ρ) ≤ ‖w - y‖ := by
  have hw_not_y : w ∉ Metric.closedBall y r_y := fun h ↦ hw (hsub h)
  rw [mem_closedBall, dist_eq_norm, not_le] at hw hw_not_y
  have hwy_pos : 0 < ‖w - y‖ := lt_of_le_of_lt hr_y hw_not_y
  let p : X := y + (r_y / ‖w - y‖) • (w - y)
  have hp_y : ‖p - y‖ = r_y := by
    dsimp only [p]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hr_y hwy_pos.le),
      div_mul_cancel₀ _ hwy_pos.ne']
  have hp_mem : p ∈ Metric.closedBall y r_y := by
    rw [mem_closedBall, dist_eq_norm, hp_y]
  have hp_z : ‖p - z‖ ≤ ρ := by
    simpa [dist_eq_norm] using mem_closedBall.mp (hsub hp_mem)
  have hwp_eq : w - p = (1 - r_y / ‖w - y‖) • (w - y) := by
    dsimp only [p]
    rw [sub_smul, one_smul]
    abel
  have hcoeff_nonneg : 0 ≤ 1 - r_y / ‖w - y‖ := by
    rw [sub_nonneg, div_le_one hwy_pos]
    exact hw_not_y.le
  have hwp_norm : ‖w - p‖ = ‖w - y‖ - r_y := by
    rw [hwp_eq, norm_smul, Real.norm_of_nonneg hcoeff_nonneg, sub_mul, one_mul,
      div_mul_cancel₀ _ hwy_pos.ne']
  have htri : ‖w - z‖ ≤ ‖w - p‖ + ‖p - z‖ := by
    calc
      ‖w - z‖ = ‖(w - p) + (p - z)‖ := by congr 1; abel
      _ ≤ ‖w - p‖ + ‖p - z‖ := norm_add_le _ _
  linarith

end BallGeometry

section Theorem31

private lemma exists_subseq_norm_ge_of_not_tendsto {X : Type*} [NormedAddCommGroup X]
    [CompleteSpace X] {y : ℕ → X}
    (hno : ¬ ∃ (y_lim : X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 y_lim)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k : ℕ, δ ≤ ‖y (ψ (k + 1)) - y (ψ k)‖ := by
  have hnot_tb : ¬ TotallyBounded (Set.range y) := by
    intro htb
    have hcomp : IsCompact (closure (Set.range y)) :=
      isCompact_iff_totallyBounded_isComplete.mpr ⟨htb.closure, isClosed_closure.isComplete⟩
    obtain ⟨y_lim, _, φ, hφ_mono, hφ_tendsto⟩ :=
      hcomp.tendsto_subseq (fun n ↦ subset_closure ⟨n, rfl⟩)
    exact hno ⟨y_lim, φ, hφ_mono, hφ_tendsto⟩
  rw [Metric.totallyBounded_iff] at hnot_tb
  push Not at hnot_tb
  obtain ⟨δ, hδ_pos, hcover⟩ := hnot_tb
  have hstep : ∀ N : ℕ, ∃ m > N, δ ≤ ‖y m - y N‖ := by
    intro N
    let t : Set X := (fun i : Finset.Iic N ↦ y i.1) '' Set.univ
    have ht_fin : t.Finite := Set.toFinite t
    obtain ⟨z, ⟨m, rfl⟩, hz_not⟩ := Set.not_subset.mp (hcover t ht_fin)
    simp only [Set.mem_iUnion, exists_prop, Metric.mem_ball, dist_eq_norm, not_exists,
      not_and, not_lt] at hz_not
    have hm_gt : N < m := by
      by_contra hle
      rw [not_lt] at hle
      have hmem_t : y m ∈ t := ⟨⟨m, Finset.mem_Iic.mpr hle⟩, Set.mem_univ _, rfl⟩
      have hzero : δ ≤ ‖y m - y m‖ := hz_not (y m) hmem_t
      simp only [sub_self, norm_zero] at hzero
      linarith
    have hmem_N : y N ∈ t := ⟨⟨N, Finset.mem_Iic.mpr le_rfl⟩, Set.mem_univ _, rfl⟩
    exact ⟨m, hm_gt, hz_not (y N) hmem_N⟩
  choose nxt hnxt_gt hnxt_dist using hstep
  let ψ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ nxt prev)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦ hnxt_gt (ψ k)
  refine ⟨δ, hδ_pos, ψ, hψ_mono, fun k ↦ ?_⟩
  exact hnxt_dist (ψ k)

/-- Existence of a maximal closed ball in `J = { B[y, ‖y - e₀‖] | F(y) = e₀ }` under reverse
inclusion (`arXiv:1903.00294v1`, Theorem 3.1). -/
theorem theorem_3_1 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {E : Set X} (hE : IsUniquelyRemotal E) (x₀ : X) :
    ∃ B₀ ∈ farthestBallFamily E (farthestPoint E x₀),
      ∀ B ∈ farthestBallFamily E (farthestPoint E x₀), B ⊆ B₀ → B = B₀ := by
  let e₀ : X := farthestPoint E x₀
  have he₀_mem : e₀ ∈ E := farthestPoint_mem hE.isRemotal x₀
  let JType := { B : (Set X)ᵒᵈ // OrderDual.ofDual B ∈ farthestBallFamily E e₀ }
  suffices hmax : ∃ m : JType, IsMax m by
    obtain ⟨m, hm⟩ := hmax
    refine ⟨OrderDual.ofDual m.1, m.2, fun B hB hsub ↦ ?_⟩
    have hle : m ≤ ⟨OrderDual.toDual B, hB⟩ := hsub
    exact (congrArg (fun z : JType ↦ OrderDual.ofDual z.1) (hm.eq_of_le hle)).symm
  refine zorn_le (α := JType) fun c hc_chain ↦ ?_
  by_cases hc_ne : c.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hc_ne
    rw [hc_ne]
    exact ⟨⟨OrderDual.toDual (Metric.closedBall x₀ ‖x₀ - e₀‖), ⟨x₀, rfl, rfl⟩⟩, by simp⟩
  have hy_exists : ∀ b : c, ∃ y : X,
      farthestPoint E y = e₀ ∧ OrderDual.ofDual b.1.1 = Metric.closedBall y ‖y - e₀‖ :=
    fun b ↦ b.1.2
  choose y_of hy_fp hy_ball using hy_exists
  let rad : c → ℝ := fun b ↦ ‖y_of b - e₀‖
  have hrad_nonneg : ∀ b : c, 0 ≤ rad b := fun b ↦ norm_nonneg _
  let R_set : Set ℝ := Set.range rad
  have hR_ne : R_set.Nonempty := by
    obtain ⟨b₀, hb₀⟩ := hc_ne
    exact ⟨rad ⟨b₀, hb₀⟩, ⟨b₀, hb₀⟩, rfl⟩
  have hR_bdd : BddBelow R_set := ⟨0, by rintro _ ⟨b, rfl⟩; exact hrad_nonneg b⟩
  let r : ℝ := sInf R_set
  have hr_nonneg : 0 ≤ r := le_csInf hR_ne (by rintro _ ⟨b, rfl⟩; exact hrad_nonneg b)
  have hr_le : ∀ b : c, r ≤ rad b := fun b ↦ csInf_le hR_bdd ⟨b, rfl⟩
  by_cases hatt : ∃ b₀ : c, rad b₀ = r
  · obtain ⟨b₀, hb₀_eq⟩ := hatt
    refine ⟨b₀.1, fun b hb_mem ↦ ?_⟩
    rcases hc_chain.total hb_mem b₀.2 with hle | hge
    · exact hle
    · have hsub : Metric.closedBall (y_of ⟨b, hb_mem⟩) (rad ⟨b, hb_mem⟩) ⊆
          Metric.closedBall (y_of b₀) (rad b₀) := by
        rw [← hy_ball ⟨b, hb_mem⟩, ← hy_ball b₀]
        exact hge
      have hrad_le_b₀ : rad ⟨b, hb_mem⟩ ≤ rad b₀ := norm_sub_le_of_closedBall_subset hsub
      have hrad_eq : rad ⟨b, hb_mem⟩ = rad b₀ := by
        linarith [hr_le ⟨b, hb_mem⟩]
      have hball_eq : OrderDual.ofDual b.1 = OrderDual.ofDual b₀.1.1 := by
        rw [hy_ball ⟨b, hb_mem⟩, hy_ball b₀]
        change Metric.closedBall (y_of ⟨b, hb_mem⟩) (rad ⟨b, hb_mem⟩) =
          Metric.closedBall (y_of b₀) (rad b₀)
        rw [hrad_eq]
        exact closedBall_eq_of_subset_of_radius_eq (hrad_nonneg b₀) (hrad_eq ▸ hsub)
      have hb_eq : b = b₀.1 := Subtype.ext (OrderDual.ofDual.injective hball_eq)
      rw [hb_eq]
  · push Not at hatt
    have hr_lt : ∀ b : c, r < rad b := fun b ↦ lt_of_le_of_ne (hr_le b) (Ne.symm (hatt b))
    obtain ⟨b_init, hb_init⟩ := hc_ne
    have hnext : ∀ (n : ℕ) (b : c),
        ∃ b' : c, rad b' < min (r + (n + 2 : ℝ)⁻¹) (rad b) := by
      intro n b
      have hpos : (0 : ℝ) < (n + 2 : ℝ)⁻¹ := by positivity
      have hlt_min : sInf R_set < min (r + (n + 2 : ℝ)⁻¹) (rad b) :=
        lt_min (by linarith [show sInf R_set = r from rfl]) (hr_lt b)
      obtain ⟨t, ⟨b', rfl⟩, ht_lt⟩ := exists_lt_of_csInf_lt hR_ne hlt_min
      exact ⟨b', ht_lt⟩
    let b_seq : ℕ → c := Nat.rec ⟨b_init, hb_init⟩ (fun n prev ↦ (hnext n prev).choose)
    have hb_seq_lt_succ : ∀ n : ℕ, rad (b_seq (n + 1)) < rad (b_seq n) := fun n ↦
      ((hnext n (b_seq n)).choose_spec).trans_le (min_le_right _ _)
    have hb_seq_lt_bound : ∀ n : ℕ, rad (b_seq (n + 1)) < r + (n + 2 : ℝ)⁻¹ := fun n ↦
      ((hnext n (b_seq n)).choose_spec).trans_le (min_le_left _ _)
    have hb_seq_mono : Monotone (fun n ↦ (b_seq n).1) := by
      refine monotone_nat_of_le_succ fun n ↦ ?_
      rcases hc_chain.total (b_seq n).2 (b_seq (n + 1)).2 with hle | hge
      · exact hle
      · exfalso
        have hsub : Metric.closedBall (y_of (b_seq n)) (rad (b_seq n)) ⊆
            Metric.closedBall (y_of (b_seq (n + 1))) (rad (b_seq (n + 1))) := by
          rw [← hy_ball (b_seq n), ← hy_ball (b_seq (n + 1))]
          exact hge
        have hrad_le := norm_sub_le_of_closedBall_subset hsub
        linarith [hb_seq_lt_succ n]
    have hrad_tendsto : Tendsto (fun n ↦ rad (b_seq n)) atTop (𝓝 r) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun _ : ℕ ↦ r)
        (h := fun n : ℕ ↦ r + (n + 1 : ℝ)⁻¹)
        tendsto_const_nhds ?_
        (Eventually.of_forall fun n ↦ hr_le (b_seq n))
        (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      · simpa [one_div] using tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have hlt := (hb_seq_lt_bound m).le
        have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
        rw [hcast]
        exact hlt
    let y : ℕ → X := fun n ↦ y_of (b_seq n)
    have hex_subseq : ∃ (y_lim : X) (φ : ℕ → ℕ),
        StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 y_lim) := by
      by_cases hr0 : r = 0
      · refine ⟨e₀, id, strictMono_id, ?_⟩
        rw [tendsto_iff_norm_sub_tendsto_zero]
        simpa [y, rad, hr0] using hrad_tendsto
      · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
        by_contra hno
        obtain ⟨δ, hδ_pos, ψ, hψ_mono, hψ_dist⟩ := exists_subseq_norm_ge_of_not_tendsto hno
        let ε : ℝ := min (δ / 2) (r / 2)
        have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos hr_pos)
        have hε_lt_r : ε < r := (min_le_right _ _).trans_lt (half_lt_self hr_pos)
        have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
        have hrad_sub_tendsto : Tendsto (fun k ↦ rad (b_seq (ψ k))) atTop (𝓝 r) :=
          hrad_tendsto.comp hψ_mono.tendsto_atTop
        obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp hrad_sub_tendsto (ε / 2) (half_pos hε_pos)
        have hrad_k₀ : rad (b_seq (ψ k₀)) < r + ε / 2 := by
          have hd := hk₀ k₀ le_rfl
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hr_le _))] at hd
          linarith
        let a : X := y (ψ k₀)
        let b : X := y (ψ (k₀ + 1))
        let r_a : ℝ := rad (b_seq (ψ k₀))
        let r_b : ℝ := rad (b_seq (ψ (k₀ + 1)))
        have hba_gt : ε < ‖b - a‖ := lt_of_lt_of_le hε_lt_δ (hψ_dist k₀)
        have hba_pos : 0 < ‖b - a‖ := lt_trans hε_pos hba_gt
        have hsub_ab : Metric.closedBall b r_b ⊆ Metric.closedBall a r_a := by
          have hle_b := hb_seq_mono (hψ_mono.monotone (Nat.le_succ k₀))
          change OrderDual.ofDual (b_seq (ψ (k₀ + 1))).1.1 ⊆
            OrderDual.ofDual (b_seq (ψ k₀)).1.1 at hle_b
          rw [hy_ball (b_seq (ψ (k₀ + 1))), hy_ball (b_seq (ψ k₀))] at hle_b
          exact hle_b
        let v : X := b + (r / ‖b - a‖) • (b - a)
        have hv_mem_b : v ∈ Metric.closedBall b r_b := by
          rw [mem_closedBall, dist_eq_norm]
          dsimp only [v]
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hr_nonneg hba_pos.le),
            div_mul_cancel₀ _ hba_pos.ne']
          exact hr_le (b_seq (ψ (k₀ + 1)))
        have hv_in_a : ‖v - a‖ ≤ r_a := by
          simpa [dist_eq_norm] using mem_closedBall.mp (hsub_ab hv_mem_b)
        have hva_eq : v - a = (1 + r / ‖b - a‖) • (b - a) := by
          dsimp only [v]
          rw [add_smul, one_smul]
          abel
        have hpos_coeff : 0 < 1 + r / ‖b - a‖ := by positivity
        have hva_norm : ‖v - a‖ = ‖b - a‖ + r := by
          rw [hva_eq, norm_smul, Real.norm_of_nonneg hpos_coeff.le, add_mul, one_mul,
            div_mul_cancel₀ _ hba_pos.ne']
        linarith
    obtain ⟨y_lim, φ, hφ_mono, hφ_tendsto⟩ := hex_subseq
    have hy_lim_fp : farthestPoint E y_lim = e₀ :=
      proposition_2_1 hE hφ_tendsto he₀_mem (fun k ↦ hy_fp (b_seq (φ k)))
    have hy_lim_rad : ‖y_lim - e₀‖ = r := by
      have hcont : Tendsto (fun k ↦ ‖(y ∘ φ) k - e₀‖) atTop (𝓝 ‖y_lim - e₀‖) :=
        (hφ_tendsto.sub tendsto_const_nhds).norm
      exact tendsto_nhds_unique hcont (hrad_tendsto.comp hφ_mono.tendsto_atTop)
    let B_top : Set X := Metric.closedBall y_lim ‖y_lim - e₀‖
    have hB_top_mem : B_top ∈ farthestBallFamily E e₀ := ⟨y_lim, hy_lim_fp, rfl⟩
    refine ⟨⟨OrderDual.toDual B_top, hB_top_mem⟩, fun b hb_mem ↦ ?_⟩
    change B_top ⊆ OrderDual.ofDual b
    rw [hy_ball ⟨b, hb_mem⟩]
    have hlt_b : r < rad ⟨b, hb_mem⟩ := hr_lt ⟨b, hb_mem⟩
    have hrad_sub_tendsto : Tendsto (fun k ↦ rad (b_seq (φ k))) atTop (𝓝 r) :=
      hrad_tendsto.comp hφ_mono.tendsto_atTop
    obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp hrad_sub_tendsto
      ((rad ⟨b, hb_mem⟩ - r) / 2) (half_pos (sub_pos.mpr hlt_b))
    have hsub_for_ge : ∀ k ≥ k₀,
        Metric.closedBall (y (φ k)) (rad (b_seq (φ k))) ⊆
          Metric.closedBall (y_of ⟨b, hb_mem⟩) (rad ⟨b, hb_mem⟩) := by
      intro k hk
      have hd := hk₀ k hk
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hr_le _))] at hd
      have hrad_lt : rad (b_seq (φ k)) < rad ⟨b, hb_mem⟩ := by linarith
      rcases hc_chain.total (b_seq (φ k)).2 hb_mem with hle | hge
      · exfalso
        have hsub' : Metric.closedBall (y_of ⟨b, hb_mem⟩) (rad ⟨b, hb_mem⟩) ⊆
            Metric.closedBall (y (φ k)) (rad (b_seq (φ k))) := by
          rw [← hy_ball ⟨b, hb_mem⟩, ← hy_ball (b_seq (φ k))]
          exact hle
        linarith [norm_sub_le_of_closedBall_subset hsub']
      · change OrderDual.ofDual (b_seq (φ k)).1.1 ⊆ OrderDual.ofDual b at hge
        rw [hy_ball (b_seq (φ k)), hy_ball ⟨b, hb_mem⟩] at hge
        exact hge
    intro w hw_top
    by_contra hw_not
    set δ : ℝ := ‖w - y_of ⟨b, hb_mem⟩‖ - rad ⟨b, hb_mem⟩
    have hδ_pos : 0 < δ := by
      rw [mem_closedBall, dist_eq_norm, not_le] at hw_not
      exact sub_pos.mpr hw_not
    have hlower : ∀ k ≥ k₀, r + δ ≤ ‖w - y (φ k)‖ := by
      intro k hk
      have h1 := dist_ge_of_notMem_closedBall_of_subset (hrad_nonneg _)
        (hsub_for_ge k hk) hw_not
      linarith [hr_le (b_seq (φ k))]
    have hw_top_le : ‖w - y_lim‖ ≤ r := by
      rw [← hy_lim_rad]
      simpa [B_top, mem_closedBall, dist_eq_norm] using hw_top
    obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.mp hφ_tendsto (δ / 2) (half_pos hδ_pos)
    let k₂ : ℕ := max k₀ k₁
    have hlow := hlower k₂ (le_max_left k₀ k₁)
    have hdist_k₂ : ‖y (φ k₂) - y_lim‖ < δ / 2 := by
      simpa [dist_eq_norm] using hk₁ k₂ (le_max_right k₀ k₁)
    have htri : ‖w - y (φ k₂)‖ ≤ ‖w - y_lim‖ + ‖y (φ k₂) - y_lim‖ := by
      calc
        ‖w - y (φ k₂)‖ = ‖(w - y_lim) + (y_lim - y (φ k₂))‖ := by congr 1; abel
        _ ≤ ‖w - y_lim‖ + ‖y_lim - y (φ k₂)‖ := norm_add_le _ _
        _ = ‖w - y_lim‖ + ‖y (φ k₂) - y_lim‖ := by rw [norm_sub_rev y_lim (y (φ k₂))]
    linarith

end Theorem31

section Theorem32

private abbrev L1Real := lp (fun _ : ℕ ↦ ℝ) 1

private lemma lp_one_summable_abs (z : L1Real) : Summable (fun j : ℕ ↦ |z j|) := by
  have hp : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  simpa [Real.norm_eq_abs] using (lp.memℓp z).summable hp

private lemma lp_one_norm_eq_tsum (z : L1Real) : ‖z‖ = ∑' j : ℕ, |z j| := by
  have hp : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  rw [lp.norm_eq_tsum_rpow hp]
  simp [Real.norm_eq_abs]

private lemma lp_one_norm_sub_single_eq (z : L1Real) (k₀ : ℕ) (a : ℝ) :
    ‖z - (lp.single (E := fun _ : ℕ ↦ ℝ) 1 k₀ a)‖ = ‖z‖ - |z k₀| + |z k₀ - a| := by
  let w : L1Real := z - lp.single (E := fun _ : ℕ ↦ ℝ) 1 k₀ a
  change ‖w‖ = ‖z‖ - |z k₀| + |z k₀ - a|
  rw [lp_one_norm_eq_tsum w, lp_one_norm_eq_tsum z]
  have hf : Summable (fun j : ℕ ↦ |z j|) := lp_one_summable_abs z
  have hg : Summable (fun j : ℕ ↦ |w j|) := lp_one_summable_abs w
  have hsplit_f := hf.sum_add_tsum_compl (s := ({k₀} : Finset ℕ))
  have hsplit_g := hg.sum_add_tsum_compl (s := ({k₀} : Finset ℕ))
  rw [Finset.sum_singleton] at hsplit_f hsplit_g
  rw [← hsplit_f, ← hsplit_g]
  have hk₀_g : |w k₀| = |z k₀ - a| := by simp [w]
  rw [hk₀_g]
  ring_nf
  refine congrArg (fun f ↦ |z k₀ - a| + ∑' x, f x) (funext fun j ↦ ?_)
  have hj : j.1 ≠ k₀ := by simpa using j.2
  simp [w, hj]

private lemma singleton_of_normalized_maximal_ball
    {E : Set L1Real} (hE : IsUniquelyRemotal E)
    {e_hat : L1Real} (hfp0 : farthestPoint E 0 = e_hat)
    (he_norm : ‖e_hat‖ = 1)
    (hmax : ∀ B ∈ farthestBallFamily E e_hat,
      B ⊆ Metric.closedBall 0 1 → B = Metric.closedBall 0 1) :
    False := by
  have he_hat_mem : e_hat ∈ E := hfp0 ▸ farthestPoint_mem hE.isRemotal 0
  have hdist0 : farthestDist E 0 = 1 := by
    rw [← norm_sub_farthestPoint hE.isRemotal 0, hfp0, zero_sub, norm_neg, he_norm]
  have he_bound : ∀ e ∈ E, ‖e‖ ≤ 1 := by
    intro e he
    calc
      ‖e‖ = ‖0 - e‖ := by rw [zero_sub, norm_neg]
      _ ≤ farthestDist E 0 := norm_sub_le_farthestDist hE.isBounded he 0
      _ = 1 := hdist0
  have hex_coord : ∃ k₀ : ℕ, e_hat k₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have he_zero : e_hat = 0 := lp.ext (funext hall)
    rw [he_zero, norm_zero] at he_norm
    norm_num at he_norm
  obtain ⟨k₀, hk₀⟩ := hex_coord
  let σ : ℝ := if 0 < e_hat k₀ then 1 else -1
  have hσ_sq : σ * σ = 1 := by
    dsimp only [σ]
    split_ifs <;> norm_num
  have hσ_abs : |σ| = 1 := by
    dsimp only [σ]
    split_ifs <;> norm_num
  let b₀ : ℝ := σ * e_hat k₀
  have hb₀_eq_abs : b₀ = |e_hat k₀| := by
    dsimp only [b₀, σ]
    split_ifs with hpos
    · rw [one_mul, abs_of_pos hpos]
    · rw [not_lt] at hpos
      have hneg : e_hat k₀ < 0 := lt_of_le_of_ne hpos hk₀
      rw [neg_one_mul, abs_of_neg hneg]
  have hb₀_pos : 0 < b₀ := hb₀_eq_abs ▸ abs_pos.mpr hk₀
  have hb₀_le_one : b₀ ≤ 1 := by
    rw [hb₀_eq_abs, ← Real.norm_eq_abs, ← he_norm]
    exact lp.norm_apply_le_norm (by norm_num) e_hat k₀
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt b₀⁻¹
  have hm₀_bound : (m₀ + 1 : ℝ)⁻¹ < b₀ := by
    have hb_pos : 0 < b₀ := hb₀_pos
    have hm_pos : (0 : ℝ) < m₀ + 1 := by positivity
    rw [inv_lt_comm₀ hm_pos hb_pos]
    linarith
  let t : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by dsimp only [t]; positivity
  have ht_lt_b₀ : ∀ n ≥ m₀, t n < b₀ := by
    intro n hn
    have hle : t n ≤ t m₀ := by
      dsimp only [t]
      gcongr
    exact hle.trans_lt hm₀_bound
  let x : ℕ → L1Real := fun n ↦ lp.single 1 k₀ (σ * t n)
  have hx_norm : ∀ n : ℕ, ‖x n‖ = t n := by
    intro n
    dsimp only [x]
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1), Real.norm_eq_abs, abs_mul, hσ_abs, one_mul,
      abs_of_pos (ht_pos n)]
  have he_hat_sub_x : ∀ n ≥ m₀, ‖e_hat - x n‖ = 1 - t n := by
    intro n hn
    dsimp only [x]
    rw [lp_one_norm_sub_single_eq, he_norm, ← hb₀_eq_abs]
    have hdiff : |e_hat k₀ - σ * t n| = b₀ - t n := by
      have hfac : e_hat k₀ - σ * t n = σ * (b₀ - t n) := by
        dsimp only [b₀]
        calc
          e_hat k₀ - σ * t n = (σ * σ) * e_hat k₀ - σ * t n := by rw [hσ_sq, one_mul]
          _ = σ * (σ * e_hat k₀ - t n) := by ring
      rw [hfac, abs_mul, hσ_abs, one_mul, abs_of_pos (sub_pos.mpr (ht_lt_b₀ n hn))]
    linarith
  have hfp_ne : ∀ n ≥ m₀, farthestPoint E (x n) ≠ e_hat := by
    intro n hn hfp_eq
    have hball_sub : Metric.closedBall (x n) ‖x n - e_hat‖ ⊆ Metric.closedBall 0 1 := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev (x n) e_hat] at hw
      rw [mem_closedBall, dist_zero_right]
      have h1 : ‖w‖ - ‖x n‖ ≤ ‖w - x n‖ := norm_sub_norm_le w (x n)
      rw [hx_norm n] at h1
      rw [he_hat_sub_x n hn] at hw
      linarith
    have hball_eq : Metric.closedBall (x n) ‖x n - e_hat‖ = Metric.closedBall 0 1 :=
      hmax _ ⟨x n, hfp_eq, rfl⟩ hball_sub
    have hneg_mem : -e_hat ∈ Metric.closedBall (x n) ‖x n - e_hat‖ := by
      rw [hball_eq, mem_closedBall, dist_zero_right, norm_neg, he_norm]
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev (x n) e_hat, he_hat_sub_x n hn] at hneg_mem
    have hneg_norm : ‖-e_hat - x n‖ = 1 + t n := by
      dsimp only [x]
      rw [lp_one_norm_sub_single_eq, norm_neg, he_norm, lp.coeFn_neg, Pi.neg_apply, abs_neg,
        ← hb₀_eq_abs]
      have hfac : -e_hat k₀ - σ * t n = -(σ * (b₀ + t n)) := by
        dsimp only [b₀]
        calc
          -e_hat k₀ - σ * t n = -((σ * σ) * e_hat k₀ + σ * t n) := by rw [hσ_sq, one_mul]; ring
          _ = -(σ * (σ * e_hat k₀ + t n)) := by ring
      rw [hfac, abs_neg, abs_mul, hσ_abs, one_mul,
        abs_of_pos (add_pos hb₀_pos (ht_pos n))]
      linarith
    linarith [ht_pos n]
  let z : ℕ → L1Real := fun n ↦ farthestPoint E (x n)
  have hz_mem : ∀ n : ℕ, z n ∈ E := fun n ↦ farthestPoint_mem hE.isRemotal (x n)
  have hz_norm_le : ∀ n : ℕ, ‖z n‖ ≤ 1 := fun n ↦ he_bound (z n) (hz_mem n)
  have hc_lt : ∀ n ≥ m₀, σ * z n k₀ < t n := by
    intro n hn
    by_contra hge
    rw [not_lt] at hge
    have hzn_pos : 0 < σ * z n k₀ := lt_of_lt_of_le (ht_pos n) hge
    have habs_zn : |z n k₀| = σ * z n k₀ := by
      have hfac : z n k₀ = σ * (σ * z n k₀) := by rw [← mul_assoc, hσ_sq, one_mul]
      conv_lhs => rw [hfac]
      rw [abs_mul, hσ_abs, one_mul, abs_of_pos hzn_pos]
    have habs_diff : |z n k₀ - σ * t n| = σ * z n k₀ - t n := by
      have hfac : z n k₀ - σ * t n = σ * (σ * z n k₀ - t n) := by
        calc
          z n k₀ - σ * t n = (σ * σ) * z n k₀ - σ * t n := by rw [hσ_sq, one_mul]
          _ = σ * (σ * z n k₀ - t n) := by ring
      rw [hfac, abs_mul, hσ_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr hge)]
    have hzn_sub : ‖z n - x n‖ ≤ 1 - t n := by
      dsimp only [x]
      rw [lp_one_norm_sub_single_eq, habs_zn, habs_diff]
      linarith [hz_norm_le n]
    have hstrict : ‖x n - e_hat‖ < ‖x n - z n‖ :=
      norm_sub_lt_norm_sub_farthestPoint hE he_hat_mem (Ne.symm (hfp_ne n hn))
    rw [norm_sub_rev (x n) e_hat, norm_sub_rev (x n) (z n), he_hat_sub_x n hn] at hstrict
    linarith
  have ht_tendsto : Tendsto t atTop (𝓝 0) := by
    simpa [t, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hz_norm_tendsto : Tendsto (fun n ↦ ‖z n‖) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n ↦ 1 - 2 * t n) (h := fun _ ↦ (1 : ℝ)) ?_ tendsto_const_nhds ?_
      (Eventually.of_forall hz_norm_le)
    · simpa using tendsto_const_nhds.sub (ht_tendsto.const_mul 2)
    · rw [eventually_atTop]
      refine ⟨m₀, fun n hn ↦ ?_⟩
      have hstrict : ‖x n - e_hat‖ < ‖x n - z n‖ :=
        norm_sub_lt_norm_sub_farthestPoint hE he_hat_mem (Ne.symm (hfp_ne n hn))
      have htri : ‖x n - z n‖ ≤ ‖x n‖ + ‖z n‖ := norm_sub_le _ _
      rw [norm_sub_rev (x n) e_hat, he_hat_sub_x n hn] at hstrict
      rw [hx_norm n] at htri
      linarith
  have hc_mem_Icc : ∀ n : ℕ, σ * z n k₀ ∈ Set.Icc (-1 : ℝ) 1 := by
    intro n
    have habs : |σ * z n k₀| ≤ 1 := by
      rw [abs_mul, hσ_abs, one_mul, ← Real.norm_eq_abs]
      exact (lp.norm_apply_le_norm (by norm_num) (z n) k₀).trans (hz_norm_le n)
    exact abs_le.mp habs
  obtain ⟨lam, _, φ, hφ_mono, hφ_tendsto⟩ :=
    isCompact_Icc.tendsto_subseq hc_mem_Icc
  have hlam_le_zero : lam ≤ 0 := by
    have ht_sub : Tendsto (fun k ↦ t (φ k)) atTop (𝓝 0) :=
      ht_tendsto.comp hφ_mono.tendsto_atTop
    exact le_of_tendsto_of_tendsto hφ_tendsto ht_sub
      (eventually_atTop.mpr ⟨m₀, fun k hk ↦ (hc_lt (φ k) (hk.trans (hφ_mono.id_le k))).le⟩)
  let p₀ : L1Real := lp.single 1 k₀ (σ * b₀)
  let P : Set L1Real := {p₀}
  have hp₀_norm : ‖p₀‖ = b₀ := by
    dsimp only [p₀]
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1), Real.norm_eq_abs, abs_mul, hσ_abs, one_mul,
      abs_of_pos hb₀_pos]
  have hdist_sub_tendsto : Tendsto (fun k ↦ ‖z (φ k) - p₀‖) atTop (𝓝 (1 + b₀)) := by
    have hnorm_sub : Tendsto (fun k ↦ ‖z (φ k)‖) atTop (𝓝 1) :=
      hz_norm_tendsto.comp hφ_mono.tendsto_atTop
    have habs_sub : Tendsto (fun k ↦ |σ * z (φ k) k₀|) atTop (𝓝 |lam|) :=
      hφ_tendsto.abs
    have hdiff_sub : Tendsto (fun k ↦ |σ * z (φ k) k₀ - b₀|) atTop (𝓝 |lam - b₀|) :=
      (hφ_tendsto.sub tendsto_const_nhds).abs
    have hcomb := (hnorm_sub.sub habs_sub).add hdiff_sub
    have hlim_eq : 1 - |lam| + |lam - b₀| = 1 + b₀ := by
      rw [abs_of_nonpos hlam_le_zero, abs_of_nonpos (by linarith)]
      ring
    rw [hlim_eq] at hcomb
    refine hcomb.congr fun k ↦ ?_
    dsimp only [p₀]
    rw [lp_one_norm_sub_single_eq]
    have h1 : |z (φ k) k₀| = |σ * z (φ k) k₀| := by
      rw [abs_mul, hσ_abs, one_mul]
    have h2 : |z (φ k) k₀ - σ * b₀| = |σ * z (φ k) k₀ - b₀| := by
      have hfac : z (φ k) k₀ - σ * b₀ = σ * (σ * z (φ k) k₀ - b₀) := by
        calc
          z (φ k) k₀ - σ * b₀ = (σ * σ) * z (φ k) k₀ - σ * b₀ := by rw [hσ_sq, one_mul]
          _ = σ * (σ * z (φ k) k₀ - b₀) := by ring
      rw [hfac, abs_mul, hσ_abs, one_mul]
    rw [h1, h2]
  have hDPE_ge : 1 + b₀ ≤ farthestSetDist E P := by
    refine le_of_tendsto' hdist_sub_tendsto fun k ↦ ?_
    exact norm_sub_le_farthestSetDist hE.isBounded Bornology.isBounded_singleton
      (hz_mem (φ k)) (Set.mem_singleton p₀)
  have hDPE_le : farthestSetDist E P ≤ 1 + b₀ := by
    refine farthestSetDist_le hE.nonempty (Set.singleton_nonempty p₀) fun e he p hp ↦ ?_
    rw [Set.mem_singleton_iff] at hp
    rw [hp]
    calc
      ‖e - p₀‖ ≤ ‖e‖ + ‖p₀‖ := norm_sub_le e p₀
      _ ≤ 1 + b₀ := add_le_add (he_bound e he) hp₀_norm.le
  have hDPE_eq : farthestSetDist E P = 1 + b₀ := le_antisymm hDPE_le hDPE_ge
  obtain ⟨p', hp'_mem, e', he'_mem, hattain⟩ :=
    proposition_2_2 (Set.singleton_nonempty p₀) isCompact_singleton hE
  rw [Set.mem_singleton_iff] at hp'_mem
  rw [hp'_mem, hDPE_eq] at hattain
  have he'_norm_le : ‖e'‖ ≤ 1 := he_bound e' he'_mem
  have he'_norm_ge : 1 ≤ ‖e'‖ := by
    have htri : ‖e' - p₀‖ ≤ ‖e'‖ + ‖p₀‖ := norm_sub_le e' p₀
    linarith [hp₀_norm]
  have he'_norm : ‖e'‖ = 1 := le_antisymm he'_norm_le he'_norm_ge
  have he'_fp : farthestPoint E 0 = e' := by
    rw [farthestPoint_eq_iff hE he'_mem, hdist0, zero_sub, norm_neg, he'_norm]
  have he'_eq : e' = e_hat := he'_fp.symm.trans hfp0
  have he_hat_p₀ : ‖e_hat - p₀‖ = 1 - b₀ := by
    dsimp only [p₀]
    rw [lp_one_norm_sub_single_eq, he_norm, ← hb₀_eq_abs]
    have hzero : e_hat k₀ - σ * b₀ = 0 := by
      dsimp only [b₀]
      calc
        e_hat k₀ - σ * (σ * e_hat k₀) = e_hat k₀ - (σ * σ) * e_hat k₀ := by ring
        _ = 0 := by rw [hσ_sq, one_mul, sub_self]
    rw [hzero, abs_zero]
    ring
  rw [he'_eq, he_hat_p₀] at hattain
  linarith

/-- Main theorem (`arXiv:1903.00294v1`, Theorem 3.2): every uniquely remotal subset `E` of the
sequence space `ℓ¹(ℕ, ℝ)` is a singleton. -/
theorem theorem_3_2 {E : Set (lp (fun _ : ℕ ↦ ℝ) 1)} (hE : IsUniquelyRemotal E) :
    ∃ e : lp (fun _ : ℕ ↦ ℝ) 1, E = {e} := by
  suffices hsub : E.Subsingleton by
    obtain ⟨e, he⟩ := hE.nonempty
    exact ⟨e, Set.eq_singleton_iff_unique_mem.mpr ⟨he, fun x hx ↦ hsub hx he⟩⟩
  by_contra hnot_sub
  let e₀ : L1Real := farthestPoint E 0
  have he₀_mem : e₀ ∈ E := farthestPoint_mem hE.isRemotal 0
  obtain ⟨B_max, ⟨v_hat, hv_fp, rfl⟩, hB_max⟩ := theorem_3_1 hE 0
  set R : ℝ := ‖v_hat - e₀‖
  have hR_pos : 0 < R := by
    refine lt_of_le_of_ne (norm_nonneg _) fun hR0 ↦ ?_
    have hv_eq_e₀ : v_hat = e₀ := sub_eq_zero.mp (norm_eq_zero.mp hR0.symm)
    have hdist_v : farthestDist E v_hat = 0 := by
      rw [← norm_sub_farthestPoint hE.isRemotal v_hat, hv_fp]
      exact hR0.symm
    apply hnot_sub
    intro x hx y hy
    have hxe : ‖v_hat - x‖ ≤ 0 := hdist_v ▸ norm_sub_le_farthestDist hE.isBounded hx v_hat
    have hye : ‖v_hat - y‖ ≤ 0 := hdist_v ▸ norm_sub_le_farthestDist hE.isBounded hy v_hat
    have hx_eq : x = v_hat := (sub_eq_zero.mp (norm_le_zero_iff.mp hxe)).symm
    have hy_eq : y = v_hat := (sub_eq_zero.mp (norm_le_zero_iff.mp hye)).symm
    exact hx_eq.trans hy_eq.symm
  have hRinv_ne : R⁻¹ ≠ 0 := inv_ne_zero hR_pos.ne'
  let T : L1Real → L1Real := fun x ↦ -(R⁻¹ • v_hat) + R⁻¹ • x
  let E' : Set L1Real := T '' E
  let e_hat : L1Real := T e₀
  have hE'_ur : IsUniquelyRemotal E' :=
    isUniquelyRemotal_image_affine hE (-(R⁻¹ • v_hat)) hRinv_ne
  have hfp0' : farthestPoint E' 0 = e_hat := by
    have h0 : -(R⁻¹ • v_hat) + R⁻¹ • v_hat = (0 : L1Real) := neg_add_cancel (R⁻¹ • v_hat)
    have hfp := farthestPoint_image_affine hE (-(R⁻¹ • v_hat)) hRinv_ne v_hat
    rw [h0, hv_fp] at hfp
    exact hfp
  have he_hat_norm : ‖e_hat‖ = 1 := by
    have he_eq : e_hat = R⁻¹ • (e₀ - v_hat) := by
      dsimp only [e_hat, T]
      rw [smul_sub]
      module
    rw [he_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), norm_sub_rev,
      inv_mul_cancel₀ hR_pos.ne']
  have hmax' : ∀ B ∈ farthestBallFamily E' e_hat,
      B ⊆ Metric.closedBall 0 1 → B = Metric.closedBall 0 1 := by
    rintro B ⟨y', hy'_fp, rfl⟩ hsub_ball
    let y : L1Real := v_hat + R • y'
    have hTy : T y = y' := by
      dsimp only [T, y]
      rw [smul_add, smul_smul, inv_mul_cancel₀ hR_pos.ne', one_smul]
      module
    have hy_fp : farthestPoint E y = e₀ := by
      have hfp := farthestPoint_image_affine hE (-(R⁻¹ • v_hat)) hRinv_ne y
      change farthestPoint E' (T y) = T (farthestPoint E y) at hfp
      rw [hTy, hy'_fp] at hfp
      have hT_inj : Function.Injective T := by
        intro a b hab
        dsimp only [T] at hab
        have h1 : R⁻¹ • a = R⁻¹ • b := add_left_cancel hab
        exact smul_right_injective L1Real hRinv_ne h1
      exact hT_inj hfp.symm
    have hball_sub_orig : Metric.closedBall y ‖y - e₀‖ ⊆ Metric.closedBall v_hat R := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw ⊢
      have hTw_mem : T w ∈ Metric.closedBall y' ‖y' - e_hat‖ := by
        rw [mem_closedBall, dist_eq_norm, ← hTy]
        have hdiff1 : T w - T y = R⁻¹ • (w - y) := by
          dsimp only [T]; rw [smul_sub]; module
        have hdiff2 : T y - e_hat = R⁻¹ • (y - e₀) := by
          dsimp only [T, e_hat]; rw [smul_sub]; module
        rw [hdiff1, hdiff2, norm_smul, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
        exact mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hR_pos.le)
      have hTw_unit : ‖T w‖ ≤ 1 := by
        simpa [mem_closedBall, dist_zero_right] using hsub_ball hTw_mem
      have hTw_eq : T w = R⁻¹ • (w - v_hat) := by
        dsimp only [T]; rw [smul_sub]; module
      rw [hTw_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)] at hTw_unit
      calc
        ‖w - v_hat‖ = R * (R⁻¹ * ‖w - v_hat‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul]
        _ ≤ R * 1 := mul_le_mul_of_nonneg_left hTw_unit hR_pos.le
        _ = R := mul_one R
    have hball_eq_orig : Metric.closedBall y ‖y - e₀‖ = Metric.closedBall v_hat R :=
      hB_max _ ⟨y, hy_fp, rfl⟩ hball_sub_orig
    have hy_rad : ‖y - e₀‖ = R := by
      have hsub1 : Metric.closedBall y ‖y - e₀‖ ⊆ Metric.closedBall v_hat R :=
        hball_eq_orig.le
      have hsub2 : Metric.closedBall v_hat R ⊆ Metric.closedBall y ‖y - e₀‖ :=
        hball_eq_orig.ge
      exact le_antisymm (norm_sub_le_of_closedBall_subset hsub1)
        (norm_sub_le_of_closedBall_subset hsub2)
    have hrad_eq : ‖y' - e_hat‖ = 1 := by
      rw [← hTy]
      have hdiff2 : T y - e_hat = R⁻¹ • (y - e₀) := by
        dsimp only [T, e_hat]; rw [smul_sub]; module
      rw [hdiff2, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), hy_rad,
        inv_mul_cancel₀ hR_pos.ne']
    have hy'_zero : y' = 0 := by
      have hy_eq_v : y = v_hat := by
        have hsub_yv : Metric.closedBall y R ⊆ Metric.closedBall v_hat R := by
          rw [hy_rad] at hball_eq_orig
          exact hball_eq_orig.le
        by_contra hy_ne
        set d : ℝ := ‖y - v_hat‖
        have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hy_ne)
        let q : L1Real := y + (R / d) • (y - v_hat)
        have hq_mem : q ∈ Metric.closedBall y R := by
          rw [mem_closedBall, dist_eq_norm]
          dsimp only [q]
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hR_pos.le hd.le),
            div_mul_cancel₀ _ hd.ne']
        have hq_in : ‖q - v_hat‖ ≤ R := by
          simpa [dist_eq_norm] using mem_closedBall.mp (hsub_yv hq_mem)
        have hq_sub : q - v_hat = (1 + R / d) • (y - v_hat) := by
          dsimp only [q]; rw [add_smul, one_smul]; module
        have hpos : 0 < 1 + R / d := by positivity
        have hq_out : ‖q - v_hat‖ = d + R := by
          rw [hq_sub, norm_smul, Real.norm_of_nonneg hpos.le, add_mul, one_mul,
            div_mul_cancel₀ _ hd.ne']
        linarith
      have hRy : R • y' = 0 := by
        have hv_eq : v_hat + R • y' = v_hat + 0 := by
          rw [add_zero]
          exact hy_eq_v
        exact add_left_cancel hv_eq
      exact smul_right_injective L1Real hR_pos.ne' (hRy.trans (smul_zero R).symm)
    rw [hy'_zero] at hrad_eq
    rw [hy'_zero, hrad_eq]
  exact singleton_of_normalized_maximal_ball hE'_ur hfp0' he_hat_norm hmax'

/-- Intended-domain non-vacuity witness: the singleton `{lp.single 1 0 (1 : ℝ)}` in `ℓ¹(ℕ, ℝ)`
jointly satisfies `IsUniquelyRemotal` (and hence all hypotheses of `proposition_2_1`,
`proposition_2_2`, `theorem_3_1`, and `theorem_3_2`). -/
theorem isUniquelyRemotal_lp_one_singleton_witness :
    IsUniquelyRemotal ({lp.single 1 0 (1 : ℝ)} : Set (lp (fun _ : ℕ ↦ ℝ) 1)) :=
  isUniquelyRemotal_singleton _

/-- Sharpness witness in `ℓ¹(ℕ, ℝ)`: the two-point closed bounded set
`{0, lp.single 1 0 (1 : ℝ)}` is not uniquely remotal, since the midpoint
`2⁻¹ • lp.single 1 0 (1 : ℝ)` is equidistant (at distance `1 / 2`) from both points. -/
theorem not_isUniquelyRemotal_lp_one_two_points :
    ¬ IsUniquelyRemotal ({0, lp.single 1 0 (1 : ℝ)} : Set (lp (fun _ : ℕ ↦ ℝ) 1)) := by
  intro hE
  let u : L1Real := lp.single 1 0 (1 : ℝ)
  let m : L1Real := (2 : ℝ)⁻¹ • u
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1), Real.norm_eq_abs, abs_one]
  have hm_norm : ‖m‖ = 1 / 2 := by
    dsimp only [m]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hu_norm]
    norm_num
  have hmu_norm : ‖m - u‖ = 1 / 2 := by
    have hsub : m - u = (-(2 : ℝ)⁻¹) • u := by
      dsimp only [m]
      rw [neg_smul]
      module
    rw [hsub, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), hu_norm]
    norm_num
  have h0_mem : (0 : L1Real) ∈ ({0, u} : Set L1Real) := by simp
  have hu_mem : u ∈ ({0, u} : Set L1Real) := by simp
  have hdist_m : farthestDist ({0, u} : Set L1Real) m = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · refine farthestDist_le ⟨0, h0_mem⟩ fun e he ↦ ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl
      · rw [sub_zero, hm_norm]
      · rw [hmu_norm]
    · calc
        (1 : ℝ) / 2 = ‖m - 0‖ := by rw [sub_zero, hm_norm]
        _ ≤ farthestDist ({0, u} : Set L1Real) m :=
          norm_sub_le_farthestDist hE.isBounded h0_mem m
  have hf0 : farthestPoint ({0, u} : Set L1Real) m = 0 :=
    (farthestPoint_eq_iff hE h0_mem).mpr (by rw [hdist_m, sub_zero, hm_norm])
  have hfu : farthestPoint ({0, u} : Set L1Real) m = u :=
    (farthestPoint_eq_iff hE hu_mem).mpr (by rw [hdist_m, hmu_norm])
  have h0u : (0 : L1Real) = u := hf0.symm.trans hfu
  have h01 : (0 : ℝ) = 1 := by
    have := congrArg (fun z : L1Real ↦ ‖z‖) h0u
    simp [hu_norm] at this
  norm_num at h01

end Theorem32

end Papers.arxiv_1903_00294

end

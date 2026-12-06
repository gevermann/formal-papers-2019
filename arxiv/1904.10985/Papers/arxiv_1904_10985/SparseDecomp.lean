module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debbie Leung, Andreas Winter, Nengkun Yu,
   "LOCC protocols with bounded width per round optimize convex functions", arXiv:1904.10985,
   https://arxiv.org/abs/1904.10985, DOI: https://doi.org/10.1142/S0129055X21500136. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1904_10985.Convexity
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Sparse convex decompositions of finite and countable barycentre distributions

Building on `Papers.arxiv_1904_10985.Convexity`, this module proves that every probability
distribution `p : ι → ℝ` (finite or countably supported) on a family `v : ι → E` inside a
`d`-dimensional affine subspace `A` with barycentre `x` decomposes as a convex combination of
sparse distributions supported on at most `d + 1` points of `supp p` with the same barycentre `x`:

- `exists_countable_sparse_decomp`: greedy countable convex decomposition for arbitrary index
  types `ι` (used to decompose infinite-outcome local measurements in Theorem 4,
  `main.tex:736-753`).
- `exists_finite_sparse_decomp`: finite convex decomposition into extreme points of
  `barycentreDistSet v x` for finite index types `ι` (via Minkowski–Carathéodory).
-/

public section

namespace Papers.arxiv_1904_10985

open scoped BigOperators Topology
open Set Finset

section SparseDecomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A feasible sparse extraction step from a residual weight `w` for family `v` with barycentre
`x` inside an affine subspace `A`. -/
private structure SparseFeas {ι : Type*} (v : ι → E) (A : AffineSubspace ℝ E)
    (x : E) (p w : ι → ℝ) (lam : ℝ) (q : ι → ℝ) (S : Finset ι) : Prop where
  lam_nonneg : 0 ≤ lam
  card_le : S.card ≤ Module.finrank ℝ A.direction + 1
  q_nonneg : ∀ i, 0 ≤ q i
  q_zero_outside : ∀ i ∉ S, q i = 0
  q_supp : ∀ i, q i ≠ 0 → p i ≠ 0
  q_sum_one : ∑ i ∈ S, q i = 1
  q_bary : ∑ i ∈ S, q i • v i = x
  lam_mul_le : ∀ i, lam * q i ≤ w i

/-- Given a nonzero nonnegative summable weight `w : ι → ℝ` with barycentre `x` in an affine
subspace `A` of finite dimension `d`, there exists a sparse distribution `q : ι → ℝ`
supported on at most `d + 1` points of `supp w`, with barycentre `x` and a scalar `lam > 0`
such that `∀ i, lam * q i ≤ w i`. -/
private theorem exists_sparse_step {ι : Type*} {v : ι → E} {A : AffineSubspace ℝ E}
    [FiniteDimensional ℝ A.direction] (hvA : ∀ i, v i ∈ A) {x : E} {w : ι → ℝ} {M : ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hM_pos : 0 < M) (hwM : HasSum w M)
    (hwx : HasSum (fun i => w i • v i) (M • x)) :
    ∃ (lam : ℝ) (q : ι → ℝ) (S : Finset ι),
      0 < lam ∧
      S.card ≤ Module.finrank ℝ A.direction + 1 ∧
      (∀ i, 0 ≤ q i) ∧
      (∀ i ∉ S, q i = 0) ∧
      ∑ i ∈ S, q i = 1 ∧
      ∑ i ∈ S, q i • v i = x ∧
      (∀ i, lam * q i ≤ w i) := by
  classical
  let p : ι → ℝ := fun i => M⁻¹ * w i
  have hp0 : ∀ i, 0 ≤ p i := fun i => mul_nonneg (inv_nonneg.mpr hM_pos.le) (hw0 i)
  have hp1 : HasSum p 1 := by
    simpa only [p, inv_mul_cancel₀ hM_pos.ne'] using hwM.mul_left M⁻¹
  have hpx : HasSum (fun i => p i • v i) x := by
    have h := hwx.const_smul M⁻¹
    rw [smul_smul, inv_mul_cancel₀ hM_pos.ne', one_smul] at h
    exact h.congr_fun fun i => by simp only [p, mul_smul]
  have hx_hull : x ∈ convexHull ℝ {y : E | ∃ i, p i ≠ 0 ∧ v i = y} :=
    mem_convexHull_of_hasSum hp0 hp1 hpx
  have hsubA : {y : E | ∃ i, p i ≠ 0 ∧ v i = y} ⊆ (A : Set E) := by
    rintro _ ⟨i, _, rfl⟩; exact hvA i
  obtain ⟨T, c, hTsub, hTcard, hcpos, hc1, hcx⟩ := caratheodory_affineSubspace hsubA hx_hull
  have hpre : ∀ y ∈ T, ∃ i, p i ≠ 0 ∧ v i = y := fun y hy => hTsub hy
  let idx : T → ι := fun y => (hpre y.1 y.2).choose
  have hidx_ne : ∀ y : T, p (idx y) ≠ 0 := fun y => (hpre y.1 y.2).choose_spec.1
  have hidx_eq : ∀ y : T, v (idx y) = y.1 := fun y => (hpre y.1 y.2).choose_spec.2
  have hidx_inj : Function.Injective idx := fun y₁ y₂ heq => by
    apply Subtype.ext; rw [← hidx_eq y₁, ← hidx_eq y₂, heq]
  let S : Finset ι := Finset.univ.image idx
  let q : ι → ℝ := fun i => if h : ∃ y : T, idx y = i then c h.choose.1 else 0
  have hq_zero : ∀ i ∉ S, q i = 0 := fun i hi => by
    simp only [q, S, Finset.mem_image, Finset.mem_univ, true_and] at hi ⊢
    simp [hi]
  have hq_at : ∀ y : T, q (idx y) = c y.1 := fun y => by
    have h : ∃ y' : T, idx y' = idx y := ⟨y, rfl⟩
    have hc : h.choose = y := hidx_inj h.choose_spec
    simp only [q, h, ↓reduceDIte, hc]
  have hq_pos : ∀ i ∈ S, 0 < q i := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨y, _, rfl⟩
    rw [hq_at]; exact hcpos y.1 y.2
  have hq_nonneg : ∀ i, 0 ≤ q i := fun i => by
    by_cases hi : i ∈ S
    · exact (hq_pos i hi).le
    · rw [hq_zero i hi]
  have hq1 : ∑ i ∈ S, q i = 1 := by
    rw [Finset.sum_image (fun a _ b _ h => hidx_inj h)]
    simp_rw [hq_at]
    rw [Finset.sum_coe_sort T c]
    exact hc1
  have hqx : ∑ i ∈ S, q i • v i = x := by
    rw [Finset.sum_image (fun a _ b _ h => hidx_inj h)]
    simp_rw [hq_at, hidx_eq]
    rw [Finset.sum_coe_sort T (fun y => c y • y)]
    exact hcx
  have hS_ne : S.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    rw [hEmpty, Finset.sum_empty] at hq1
    norm_num at hq1
  have hw_pos_S : ∀ i ∈ S, 0 < w i := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨y, _, rfl⟩
    have hne : w (idx y) ≠ 0 := fun h0 => hidx_ne y (by simp [p, h0])
    exact lt_of_le_of_ne (hw0 _) (Ne.symm hne)
  let lam : ℝ := S.inf' hS_ne fun i => w i / q i
  have hlam_pos : 0 < lam := by
    rw [Finset.lt_inf'_iff]
    intro i hi
    exact div_pos (hw_pos_S i hi) (hq_pos i hi)
  have hlam_le : ∀ i, lam * q i ≤ w i := fun i => by
    by_cases hi : i ∈ S
    · exact (le_div_iff₀ (hq_pos i hi)).mp (Finset.inf'_le _ hi)
    · rw [hq_zero i hi, mul_zero]; exact hw0 i
  have hScard : S.card ≤ Module.finrank ℝ A.direction + 1 := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_coe]
    exact hTcard
  exact ⟨lam, q, S, hlam_pos, hScard, hq_nonneg, hq_zero, hq1, hqx, hlam_le⟩

/-- **Countable sparse convex decomposition**: any probability distribution `p : ι → ℝ` (possibly
with countably infinite support) on a family `v : ι → E` inside an affine subspace `A` of finite
dimension `d` with barycentre `x` decomposes as a countable convex combination
`p i = ∑' k : ℕ, lam k * q k i` of sparse distributions `q k` supported on at most `d + 1`
elements of `supp p` with the same barycentre `x`. -/
theorem exists_countable_sparse_decomp {ι : Type*} {v : ι → E} {A : AffineSubspace ℝ E}
    [FiniteDimensional ℝ A.direction] (hvA : ∀ i, v i ∈ A) {x : E} {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : HasSum p 1) (hpx : HasSum (fun i => p i • v i) x) :
    ∃ (lam : ℕ → ℝ) (q : ℕ → ι → ℝ) (S : ℕ → Finset ι),
      (∀ k, 0 ≤ lam k) ∧
      HasSum lam 1 ∧
      (∀ k, (S k).card ≤ Module.finrank ℝ A.direction + 1) ∧
      (∀ k i, 0 ≤ q k i) ∧
      (∀ k i, i ∉ S k → q k i = 0) ∧
      (∀ k i, q k i ≠ 0 → p i ≠ 0) ∧
      (∀ k, ∑ i ∈ S k, q k i = 1) ∧
      (∀ k, ∑ i ∈ S k, q k i • v i = x) ∧
      (∀ i, HasSum (fun k => lam k * q k i) (p i)) := by
  classical
  obtain ⟨lam0, q0, S0, hlam0_pos, hS0_card, hq0_nn, hq0_zero, hq0_1, hq0_x, hq0_le⟩ :=
    exists_sparse_step hvA hp0 zero_lt_one hp1 (by simpa only [one_smul] using hpx)
  have hq0_supp : ∀ i, q0 i ≠ 0 → p i ≠ 0 := fun i hne hpz => by
    have h1 := hq0_le i
    rw [hpz] at h1
    have hq0_pos : 0 < q0 i := lt_of_le_of_ne (hq0_nn i) (Ne.symm hne)
    nlinarith
  let IsResidual (w : ι → ℝ) : Prop :=
    (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ p i) ∧
    HasSum (fun i => w i • v i) ((∑' i, w i) • x)
  have hRes_summable : ∀ {w : ι → ℝ}, IsResidual w → Summable w := fun {w} hw =>
    Summable.of_nonneg_of_le hw.1 hw.2.1 hp1.summable
  let stepSup (w : ι → ℝ) : ℝ :=
    sSup {lam : ℝ | ∃ q S, SparseFeas v A x p w lam q S}
  have hFeas_bdd : ∀ {w : ι → ℝ}, IsResidual w →
      BddAbove {lam : ℝ | ∃ q S, SparseFeas v A x p w lam q S} := by
    intro w hw
    refine ⟨∑' i, w i, ?_⟩
    rintro lam ⟨q, S, hF⟩
    have h1 : lam = ∑ i ∈ S, lam * q i := by rw [← Finset.mul_sum, hF.q_sum_one, mul_one]
    rw [h1]
    calc ∑ i ∈ S, lam * q i ≤ ∑ i ∈ S, w i := Finset.sum_le_sum fun i _ => hF.lam_mul_le i
      _ ≤ ∑' i, w i := (hRes_summable hw).sum_le_tsum S (fun i _ => hw.1 i)
  have hstep_exists : ∀ (w : ι → ℝ), IsResidual w →
      ∃ (lam : ℝ) (q : ι → ℝ) (S : Finset ι),
        SparseFeas v A x p w lam q S ∧ (1 / 2) * stepSup w ≤ lam := by
    intro w hw
    by_cases hM : ∑' i, w i = 0
    · have hF0 : SparseFeas v A x p w 0 q0 S0 :=
        ⟨le_rfl, hS0_card, hq0_nn, hq0_zero, hq0_supp, hq0_1, hq0_x,
          fun i => by rw [zero_mul]; exact hw.1 i⟩
      have hSup0 : stepSup w ≤ 0 := by
        have hne : {lam : ℝ | ∃ q S, SparseFeas v A x p w lam q S}.Nonempty :=
          ⟨0, q0, S0, hF0⟩
        apply csSup_le hne
        rintro lam ⟨q, S, hF⟩
        have h1 : lam = ∑ i ∈ S, lam * q i := by rw [← Finset.mul_sum, hF.q_sum_one, mul_one]
        rw [h1, ← hM]
        exact (Finset.sum_le_sum fun i _ => hF.lam_mul_le i).trans
          ((hRes_summable hw).sum_le_tsum S fun i _ => hw.1 i)
      exact ⟨0, q0, S0, hF0, by linarith⟩
    · have hM_pos : 0 < ∑' i, w i :=
        lt_of_le_of_ne (tsum_nonneg hw.1) (Ne.symm hM)
      obtain ⟨lam1, q1, S1, hlam1_pos, hS1_card, hq1_nn, hq1_zero, hq1_1, hq1_x, hq1_le⟩ :=
        exists_sparse_step hvA hw.1 hM_pos (hRes_summable hw).hasSum hw.2.2
      have hq1_supp : ∀ i, q1 i ≠ 0 → p i ≠ 0 := fun i hne hpz => by
        have h1 := (hq1_le i).trans (hw.2.1 i)
        rw [hpz] at h1
        have hpos : 0 < q1 i := lt_of_le_of_ne (hq1_nn i) (Ne.symm hne)
        nlinarith
      have hF1 : SparseFeas v A x p w lam1 q1 S1 :=
        ⟨hlam1_pos.le, hS1_card, hq1_nn, hq1_zero, hq1_supp, hq1_1, hq1_x, hq1_le⟩
      have hne_set : {lam : ℝ | ∃ q S, SparseFeas v A x p w lam q S}.Nonempty :=
        ⟨lam1, q1, S1, hF1⟩
      have hSup_pos : 0 < stepSup w :=
        lt_of_lt_of_le hlam1_pos (le_csSup (hFeas_bdd hw) ⟨q1, S1, hF1⟩)
      have hlt : (1 / 2) * stepSup w < stepSup w := by linarith
      obtain ⟨lam, ⟨q, S, hF⟩, hgt⟩ := exists_lt_of_lt_csSup hne_set hlt
      exact ⟨lam, q, S, hF, hgt.le⟩
  let advance : {w : ι → ℝ // IsResidual w} → {w : ι → ℝ // IsResidual w} := fun st =>
    let h := hstep_exists st.1 st.2
    let lam := h.choose
    let q := h.choose_spec.choose
    let S := h.choose_spec.choose_spec.choose
    let hF : SparseFeas v A x p st.1 lam q S := h.choose_spec.choose_spec.choose_spec.1
    ⟨fun i => st.1 i - lam * q i, by
      refine ⟨fun i => sub_nonneg.mpr (hF.lam_mul_le i),
        fun i => (sub_le_self _ (mul_nonneg hF.lam_nonneg (hF.q_nonneg i))).trans (st.2.2.1 i), ?_⟩
      have hq_sum1 : HasSum (fun i => lam * q i) lam := by
        have hsum : ∑ i ∈ S, lam * q i = lam := by
          rw [← Finset.mul_sum, hF.q_sum_one, mul_one]
        have hs : HasSum (fun i => lam * q i) (∑ i ∈ S, lam * q i) :=
          hasSum_sum_of_ne_finset_zero fun i hi => by rw [hF.q_zero_outside i hi, mul_zero]
        rwa [hsum] at hs
      have hq_sumx : HasSum (fun i => (lam * q i) • v i) (lam • x) := by
        have hsum : ∑ i ∈ S, (lam * q i) • v i = lam • x := by
          simp_rw [mul_smul]
          rw [← Finset.smul_sum, hF.q_bary]
        have hs : HasSum (fun i => (lam * q i) • v i) (∑ i ∈ S, (lam * q i) • v i) :=
          hasSum_sum_of_ne_finset_zero fun i hi => by
            rw [hF.q_zero_outside i hi, mul_zero, zero_smul]
        rwa [hsum] at hs
      have hsub1 : HasSum (fun i => st.1 i - lam * q i) ((∑' i, st.1 i) - lam) :=
        (hRes_summable st.2).hasSum.sub hq_sum1
      have hsubx : HasSum (fun i => (st.1 i - lam * q i) • v i) (((∑' i, st.1 i) - lam) • x) := by
        have h1 := st.2.2.2.sub hq_sumx
        rw [← sub_smul] at h1
        exact h1.congr_fun fun i => sub_smul _ _ _
      rwa [hsub1.tsum_eq]⟩
  have hp_res : IsResidual p :=
    ⟨hp0, fun _ => le_rfl, by rwa [hp1.tsum_eq, one_smul]⟩
  let seq : ℕ → {w : ι → ℝ // IsResidual w} := fun k => Nat.iterate advance k ⟨p, hp_res⟩
  let lam : ℕ → ℝ := fun k => (hstep_exists (seq k).1 (seq k).2).choose
  let q : ℕ → ι → ℝ := fun k => (hstep_exists (seq k).1 (seq k).2).choose_spec.choose
  let S : ℕ → Finset ι := fun k =>
    (hstep_exists (seq k).1 (seq k).2).choose_spec.choose_spec.choose
  have hspec : ∀ k, SparseFeas v A x p (seq k).1 (lam k) (q k) (S k) ∧
      (1 / 2) * stepSup (seq k).1 ≤ lam k :=
    fun k => (hstep_exists (seq k).1 (seq k).2).choose_spec.choose_spec.choose_spec
  have hseq_zero : (seq 0).1 = p := rfl
  have hseq_succ : ∀ k i, (seq (k + 1)).1 i = (seq k).1 i - lam k * q k i := fun k i => by
    have hstep : seq (k + 1) = advance (seq k) := Function.iterate_succ_apply' advance k ⟨p, hp_res⟩
    rw [hstep]
  have htele : ∀ N i, ∑ k ∈ Finset.range N, lam k * q k i = p i - (seq N).1 i := by
    intro N i
    induction N with
    | zero => simp [hseq_zero]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hseq_succ]
      ring
  have htele_lam : ∀ N, ∑ k ∈ Finset.range N, lam k = 1 - ∑' i, (seq N).1 i := by
    intro N
    induction N with
    | zero => simp [hseq_zero, hp1.tsum_eq]
    | succ N ih =>
      have hq_sum : HasSum (fun i => lam N * q N i) (lam N) := by
        have hsum : ∑ i ∈ S N, lam N * q N i = lam N := by
          rw [← Finset.mul_sum, (hspec N).1.q_sum_one, mul_one]
        have hs : HasSum (fun i => lam N * q N i) (∑ i ∈ S N, lam N * q N i) :=
          hasSum_sum_of_ne_finset_zero fun i hi => by
            rw [(hspec N).1.q_zero_outside i hi, mul_zero]
        rwa [hsum] at hs
      have htsum_succ : ∑' i, (seq (N + 1)).1 i = (∑' i, (seq N).1 i) - lam N := by
        have h1 : HasSum (fun i => (seq (N + 1)).1 i) ((∑' i, (seq N).1 i) - lam N) :=
          ((hRes_summable (seq N).2).hasSum.sub hq_sum).congr_fun fun i => hseq_succ N i
        exact h1.tsum_eq
      rw [Finset.sum_range_succ, ih, htsum_succ]
      ring
  have hlam_summable : Summable lam := by
    refine summable_of_sum_range_le (fun k => (hspec k).1.lam_nonneg) (c := 1) fun N => ?_
    rw [htele_lam N]
    have hnn : 0 ≤ ∑' i, (seq N).1 i := tsum_nonneg (seq N).2.1
    linarith
  have hlam_tendsto : Filter.Tendsto lam Filter.atTop (𝓝 0) :=
    hlam_summable.tendsto_atTop_zero
  have hanti : ∀ i, Antitone (fun k => (seq k).1 i) := fun i =>
    antitone_nat_of_succ_le fun k => by
      rw [hseq_succ]
      linarith [mul_nonneg (hspec k).1.lam_nonneg ((hspec k).1.q_nonneg i)]
  have hbdd : ∀ i, BddBelow (Set.range fun k => (seq k).1 i) := fun i =>
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (seq k).2.1 i⟩
  let wInf : ι → ℝ := fun i => ⨅ k, (seq k).1 i
  have hwInf_tendsto : ∀ i, Filter.Tendsto (fun k => (seq k).1 i) Filter.atTop (𝓝 (wInf i)) :=
    fun i => tendsto_atTop_ciInf (hanti i) (hbdd i)
  have hwInf_nonneg : ∀ i, 0 ≤ wInf i := fun i =>
    le_ciInf fun k => (seq k).2.1 i
  have hwInf_le_seq : ∀ k i, wInf i ≤ (seq k).1 i := fun k i =>
    ciInf_le (hbdd i) k
  have hwInf_le_p : ∀ i, wInf i ≤ p i := fun i =>
    (hwInf_le_seq 0 i).trans (le_of_eq (by rw [hseq_zero]))
  have hM_tendsto : Filter.Tendsto (fun k => ∑' i, (seq k).1 i) Filter.atTop (𝓝 (∑' i, wInf i)) :=
    tendsto_tsum_of_dominated_convergence hp1.summable hwInf_tendsto
      (Filter.Eventually.of_forall fun k i => by
        rw [Real.norm_of_nonneg ((seq k).2.1 i)]
        exact (seq k).2.2.1 i)
  have hv_norm_summable : Summable (fun i => ‖p i • v i‖) := hpx.summable.norm
  have hwx_tendsto : Filter.Tendsto (fun k => ∑' i, (seq k).1 i • v i) Filter.atTop
      (𝓝 (∑' i, wInf i • v i)) :=
    tendsto_tsum_of_dominated_convergence hv_norm_summable
      (fun i => (hwInf_tendsto i).smul_const (v i))
      (Filter.Eventually.of_forall fun k i => by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ((seq k).2.1 i),
          Real.norm_of_nonneg (hp0 i)]
        exact mul_le_mul_of_nonneg_right ((seq k).2.2.1 i) (norm_nonneg _))
  have hwInf_v_sum : Summable (fun i => wInf i • v i) :=
    Summable.of_norm (hv_norm_summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (hwInf_nonneg i), Real.norm_of_nonneg (hp0 i)]
      exact mul_le_mul_of_nonneg_right (hwInf_le_p i) (norm_nonneg _))
  have hwInf_x_eq : ∑' i, wInf i • v i = (∑' i, wInf i) • x := by
    have h1 : Filter.Tendsto (fun k => (∑' i, (seq k).1 i) • x) Filter.atTop
        (𝓝 ((∑' i, wInf i) • x)) := hM_tendsto.smul_const x
    have h2 : (fun k => ∑' i, (seq k).1 i • v i) = (fun k => (∑' i, (seq k).1 i) • x) :=
      funext fun k => (seq k).2.2.2.tsum_eq
    rw [h2] at hwx_tendsto
    exact tendsto_nhds_unique hwx_tendsto h1
  have hwInf_sum_zero : ∑' i, wInf i = 0 := by
    by_contra hne
    have hM_pos : 0 < ∑' i, wInf i := lt_of_le_of_ne (tsum_nonneg hwInf_nonneg) (Ne.symm hne)
    have hwInf_summable : Summable wInf :=
      Summable.of_nonneg_of_le hwInf_nonneg hwInf_le_p hp1.summable
    obtain ⟨lamS, qS, SS, hlamS_pos, hSS_card, hqS_nn, hqS_zero, hqS_1, hqS_x, hqS_le⟩ :=
      exists_sparse_step hvA hwInf_nonneg hM_pos hwInf_summable.hasSum
        (hwInf_x_eq ▸ hwInf_v_sum.hasSum)
    have hqS_supp : ∀ i, qS i ≠ 0 → p i ≠ 0 := fun i hne hpz => by
      have h1 := (hqS_le i).trans (hwInf_le_p i)
      rw [hpz] at h1
      have hpos : 0 < qS i := lt_of_le_of_ne (hqS_nn i) (Ne.symm hne)
      nlinarith
    have hlower : ∀ k, (1 / 2) * lamS ≤ lam k := fun k => by
      have hFk : SparseFeas v A x p (seq k).1 lamS qS SS :=
        ⟨hlamS_pos.le, hSS_card, hqS_nn, hqS_zero, hqS_supp, hqS_1, hqS_x,
          fun i => (hqS_le i).trans (hwInf_le_seq k i)⟩
      have hle_sup : lamS ≤ stepSup (seq k).1 :=
        le_csSup (hFeas_bdd (seq k).2) ⟨qS, SS, hFk⟩
      linarith [(hspec k).2]
    have hlim_ge : (1 / 2) * lamS ≤ 0 :=
      ge_of_tendsto hlam_tendsto (Filter.Eventually.of_forall hlower)
    linarith
  have hwInf_zero : ∀ i, wInf i = 0 := fun i => by
    have hs : Summable wInf := Summable.of_nonneg_of_le hwInf_nonneg hwInf_le_p hp1.summable
    by_contra hi
    have hpos : 0 < wInf i := lt_of_le_of_ne (hwInf_nonneg i) (Ne.symm hi)
    have hle : wInf i ≤ ∑' j, wInf j := hs.le_tsum i (fun j _ => hwInf_nonneg j)
    linarith
  refine ⟨lam, q, S, fun k => (hspec k).1.lam_nonneg, ?_, fun k => (hspec k).1.card_le,
    fun k => (hspec k).1.q_nonneg, fun k => (hspec k).1.q_zero_outside,
    fun k => (hspec k).1.q_supp, fun k => (hspec k).1.q_sum_one, fun k => (hspec k).1.q_bary, ?_⟩
  · have h1 : Filter.Tendsto (fun N => ∑ k ∈ Finset.range N, lam k) Filter.atTop (𝓝 1) := by
      simp_rw [htele_lam]
      have h0 : Filter.Tendsto (fun N => (1 : ℝ) - ∑' i, (seq N).1 i) Filter.atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (hwInf_sum_zero ▸ hM_tendsto)
      simpa only [sub_zero] using h0
    exact hasSum_iff_tendsto_nat_of_nonneg (fun k => (hspec k).1.lam_nonneg) 1 |>.mpr h1
  · intro i
    have h1 : Filter.Tendsto (fun N => ∑ k ∈ Finset.range N, lam k * q k i)
        Filter.atTop (𝓝 (p i)) := by
      simp_rw [htele]
      have h0 : Filter.Tendsto (fun N => p i - (seq N).1 i) Filter.atTop (𝓝 (p i - 0)) :=
        tendsto_const_nhds.sub (hwInf_zero i ▸ hwInf_tendsto i)
      simpa only [sub_zero] using h0
    exact hasSum_iff_tendsto_nat_of_nonneg
      (fun k => mul_nonneg (hspec k).1.lam_nonneg ((hspec k).1.q_nonneg i)) (p i) |>.mpr h1

omit [FiniteDimensional ℝ E] in
/-- **Finite sparse convex decomposition**: for a finite index type `ι`, any probability
distribution `p : ι → ℝ` on a family `v : ι → E` inside a `d`-dimensional affine subspace `A`
with barycentre `x` decomposes as a **finite** convex combination of extreme points of
`barycentreDistSet v x`, each supported on at most `d + 1` elements of `supp p`. -/
theorem exists_finite_sparse_decomp {ι : Type*} [Fintype ι] {v : ι → E} {A : AffineSubspace ℝ E}
    [FiniteDimensional ℝ A.direction] (hvA : ∀ i, v i ∈ A) {x : E} {p : ι → ℝ}
    (hp : p ∈ barycentreDistSet v x) :
    ∃ (K : ℕ) (lam : Fin K → ℝ) (q : Fin K → ι → ℝ),
      (∀ k, 0 < lam k) ∧
      ∑ k, lam k = 1 ∧
      (∀ k, q k ∈ (barycentreDistSet v x).extremePoints ℝ) ∧
      (∀ k, (Finset.univ.filter fun i => q k i ≠ 0).card ≤ Module.finrank ℝ A.direction + 1) ∧
      (∀ k i, q k i ≠ 0 → p i ≠ 0) ∧
      (∀ i, ∑ k, lam k * q k i = p i) := by
  classical
  let F : Set (ι → ℝ) := barycentreDistSet v x ∩ {r : ι → ℝ | ∀ i, p i = 0 → r i = 0}
  have hF_closed : IsClosed F := by
    refine (isClosed_barycentreDistSet v x).inter ?_
    have : {r : ι → ℝ | ∀ i, p i = 0 → r i = 0} =
        ⋂ i : ι, {r : ι → ℝ | p i = 0 → r i = 0} := by ext r; simp
    rw [this]
    refine isClosed_iInter fun i => ?_
    by_cases hi : p i = 0
    · simpa [hi] using isClosed_eq (continuous_apply i) continuous_const
    · simp [hi]
  have hF_comp : IsCompact F :=
    (isCompact_barycentreDistSet v x).of_isClosed_subset hF_closed Set.inter_subset_left
  have hF_conv : Convex ℝ F := by
    intro r₁ hr₁ r₂ hr₂ a b ha hb hab
    refine ⟨convex_barycentreDistSet v x hr₁.1 hr₂.1 ha hb hab, fun i hi => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr₁.2 i hi, hr₂.2 i hi, mul_zero, add_zero]
  have hF_ext : IsExtreme ℝ (barycentreDistSet v x) F := by
    refine ⟨Set.inter_subset_left, fun r₁ hr₁ r₂ hr₂ r hrF hrseg => ?_⟩
    obtain ⟨a, b, ha, hb, _, heq⟩ := hrseg
    have hr₁_nn := (mem_barycentreDistSet_iff.mp hr₁).1
    have hr₂_nn := (mem_barycentreDistSet_iff.mp hr₂).1
    have hr₁_supp : ∀ i, p i = 0 → r₁ i = 0 := fun i hi => by
      have h0 : a * r₁ i + b * r₂ i = 0 := by
        have := congrFun heq i
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrF.2 i hi] using this
      have h1 : 0 ≤ a * r₁ i := mul_nonneg ha.le (hr₁_nn i)
      have h2 : 0 ≤ b * r₂ i := mul_nonneg hb.le (hr₂_nn i)
      have h3 : a * r₁ i = 0 := by linarith
      exact (mul_eq_zero.mp h3).resolve_left ha.ne'
    exact ⟨hr₁, hr₁_supp⟩
  have hpF : p ∈ F := ⟨hp, fun _ h => h⟩
  have hp_ch : p ∈ convexHull ℝ (F.extremePoints ℝ) := by
    rw [convexHull_extremePoints_eq hF_comp hF_conv]
    exact hpF
  obtain ⟨s, w, hs_sub, _, hwpos, hw1, hwp⟩ := caratheodory_finrank hp_ch
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  refine ⟨s.card, fun k => w (e k).1, fun k => (e k).1, fun k => hwpos _ (e k).2,
    ?_, ?_, ?_, ?_, ?_⟩
  · change ∑ k : Fin s.card, w (e k).1 = 1
    rw [Equiv.sum_comp e (fun y : s => w y.1), Finset.sum_coe_sort s w]
    exact hw1
  · intro k
    exact hF_ext.extremePoints_subset_extremePoints (hs_sub (e k).2)
  · intro k
    exact card_support_le_of_mem_extremePoints_barycentreDistSet_affineSubspace hvA
      (hF_ext.extremePoints_subset_extremePoints (hs_sub (e k).2))
  · intro k i hne hp0
    exact hne ((hs_sub (e k).2).1.2 i hp0)
  · intro i
    have h1 := congrFun hwp i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    change ∑ k : Fin s.card, w (e k).1 * (e k).1 i = p i
    rw [Equiv.sum_comp e (fun y : s => w y.1 * y.1 i),
      Finset.sum_coe_sort s (fun y => w y * y i)]
    exact h1

end SparseDecomposition

end Papers.arxiv_1904_10985

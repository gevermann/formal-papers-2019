module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Ma, Zhen Qian, "Statistical inference
   of probabilistic origin-destination demand using day-to-day traffic data", arXiv:1901.10068
   (v1), https://arxiv.org/abs/1901.10068, DOI: https://doi.org/10.1016/j.trc.2017.12.015.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1901_10068.CongestedMeanEstimation

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Congested Network Observability Under UE, Logit, and Probit GESTA

Formalizes Section 4.3 (`i`–`iii`) of Ma and Qian, *"Statistical inference of probabilistic
origin-destination demand using day-to-day traffic data"* (`arXiv:1901.10068v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_1901_10068.ueEquilibriumSet_linkFlow_unique`,
  `Papers.arxiv_1901_10068.observability_ue_nonunique_pathFlow_witness`: Observability (i),
  link-flow uniqueness under UE with strictly monotone link costs and path-flow non-uniqueness
  witness on a Braess/grid-type $4$-link network.
* `Papers.arxiv_1901_10068.strictConvexOn_sum_mul_log`,
  `Papers.arxiv_1901_10068.strictConvexOn_logitDualObj`,
  `Papers.arxiv_1901_10068.eq_of_mem_logitEquilibriumSet`,
  `Papers.arxiv_1901_10068.existsUnique_logitEquilibrium_of_demand`,
  `Papers.arxiv_1901_10068.existsUnique_isCongestedEquilibriumPFEOpt_logit`: Observability (ii),
  strict convexity of the Logit dual objective and global uniqueness of the Eq. (22)
  solution over $\Phi^+_{\mathrm{Logit}}$.
* `Papers.arxiv_1901_10068.observability_probit_unique_pathFlow`,
  `Papers.arxiv_1901_10068.observability_probit_realizable_witness`: Observability (iii),
  uniqueness of Probit route-choice probabilities and Eq. (22) path flow given `(cBar, Sigc)`
  with a concrete two-link diagonal Gaussian witness.

## Source correspondence

* `SODE.tex:722-723` (Observability (i)): `ueEquilibriumSet_linkFlow_unique`,
  `observability_ue_nonunique_pathFlow_witness`.
* `SODE.tex:724-725` (Observability (ii)): `strictConvexOn_sum_mul_log`,
  `strictConvexOn_logitDualObj`, `eq_of_mem_logitEquilibriumSet`,
  `existsUnique_logitEquilibrium_of_demand`, `existsUnique_isCongestedEquilibriumPFEOpt_logit`.
* `SODE.tex:726-727` (Observability (iii)): `observability_probit_unique_pathFlow`,
  `observability_probit_realizable_witness`.

## Formalization notes

* `SODE.tex:574, 593`: `existsUnique_isCongestedEquilibriumPFEOpt_logit` establishes global
  convex-cone uniqueness over $\Phi^+_{\mathrm{Logit}}$ under literal `SODE.tex:574` (`logitDualObj`
  without the link travel-time integral), contrasting with Remark 5 (`SODE.tex:593`).
-/

public section
noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_1901_10068

section Helpers

private lemma toEuclideanLin_mul_apply {m n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    [DecidableEq k] (A : Matrix m n ℝ) (B : Matrix n k ℝ) (x : EuclideanSpace ℝ k) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec_mulVec]

private lemma odPathIncidence_apply_eq {Link ODPair Path : Type*} [DecidableEq ODPair]
    [Fintype Path] [DecidableEq Path] (net : TransportNetwork Link ODPair Path)
    (f : EuclideanSpace ℝ Path) (rs : ODPair) :
    ((odPathIncidence net).toEuclideanLin f) rs = ∑ k with net.pathOD k = rs, f k := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, odPathIncidence_apply,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp

private lemma routeChoiceMat_apply_eq {Link ODPair Path : Type*} [Fintype ODPair]
    [DecidableEq ODPair] (net : TransportNetwork Link ODPair Path) (p : Path → ℝ)
    (q : EuclideanSpace ℝ ODPair) (k : Path) :
    ((routeChoiceMat net p).toEuclideanLin q) k = p k * q (net.pathOD k) := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, routeChoiceMat_apply]
  rw [Finset.sum_eq_single (net.pathOD k) (fun r _ hr ↦ by simp [hr.symm])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp

end Helpers

/-! ### 1. Observability properties `i–iii` (`SODE.tex:713-728`) -/

section Observability

variable {Link ODPair Path ObsLink : Type*}

private lemma intervalIntegral_midpoint_lt {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_mono : StrictMono g) {u v : ℝ} (huv : u < v) :
    2 * (∫ w in (0 : ℝ)..(u + v) / 2, g w) <
      (∫ w in (0 : ℝ)..u, g w) + (∫ w in (0 : ℝ)..v, g w) := by
  set m := (u + v) / 2
  have hint : ∀ r s, IntervalIntegrable g volume r s := fun r s ↦ hg_cont.intervalIntegrable r s
  have h1 : (∫ w in (0 : ℝ)..m, g w) - (∫ w in (0 : ℝ)..u, g w) = ∫ w in u..m, g w := by
    linarith [intervalIntegral.integral_add_adjacent_intervals (hint 0 u) (hint u m)]
  have h2 : (∫ w in (0 : ℝ)..v, g w) - (∫ w in (0 : ℝ)..m, g w) = ∫ w in m..v, g w := by
    linarith [intervalIntegral.integral_add_adjacent_intervals (hint 0 m) (hint m v)]
  have hleft : ∫ w in u..m, g w < (m - u) * g m := by
    have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on (f := fun w ↦ g m - g w)
      ((continuous_const.sub hg_cont).intervalIntegrable u m)
      (fun w hw ↦ sub_pos.mpr (hg_mono hw.2)) (by simp [m]; linarith)
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hint u m),
      intervalIntegral.integral_const, smul_eq_mul] at hpos; linarith
  have hright : (v - m) * g m < ∫ w in m..v, g w := by
    have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on (f := fun w ↦ g w - g m)
      ((hg_cont.sub continuous_const).intervalIntegrable m v)
      (fun w hw ↦ sub_pos.mpr (hg_mono hw.1)) (by simp [m]; linarith)
    rw [intervalIntegral.integral_sub (hint m v) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hpos; linarith
  have hlen : m - u = v - m := by simp [m]; ring
  rw [← hlen] at hright; linarith

/-- **Observability (i), link-flow uniqueness under UE (`SODE.tex:722-723`)**: whenever
$0 < \Theta$ and each $t_a$ is continuous and strictly increasing, any two UE flows in
$\Phi^+_{\mathrm{UE}}$ with equal O-D demand have identical link flows $\Delta f_1 = \Delta f_2$. -/
theorem ueEquilibriumSet_linkFlow_unique [Fintype Link] [DecidableEq ODPair]
    [Fintype Path] [DecidableEq Path] (net : TransportNetwork Link ODPair Path)
    {t : Link → ℝ → ℝ} (ht_cont : ∀ a, Continuous (t a)) (ht_mono : ∀ a, StrictMono (t a))
    {θ : ℝ} (hθ : 0 < θ) {f₁ f₂ : EuclideanSpace ℝ Path}
    (hf₁ : f₁ ∈ ueEquilibriumSet net t θ) (hf₂ : f₂ ∈ ueEquilibriumSet net t θ)
    (heq : (odPathIncidence net).toEuclideanLin f₁ = (odPathIncidence net).toEuclideanLin f₂) :
    net.linkPathIncidence.toEuclideanLin f₁ = net.linkPathIncidence.toEuclideanLin f₂ := by
  by_contra hne
  rw [mem_ueEquilibriumSet_iff] at hf₁ hf₂
  let fMid : EuclideanSpace ℝ Path := (1 / 2 : ℝ) • (f₁ + f₂)
  have hfMid_nn : ∀ k, 0 ≤ fMid k := fun k ↦
    mul_nonneg (by norm_num) (add_nonneg (hf₁.1 k) (hf₂.1 k))
  have hfMid_od : (odPathIncidence net).toEuclideanLin f₁ =
      (odPathIncidence net).toEuclideanLin fMid := by
    simp only [fMid, map_smul, map_add, ← heq]; ext rs; simp; ring
  have hle_mid := hf₁.2 fMid hfMid_nn hfMid_od
  have h12 : beckmannObj net t θ f₁ = beckmannObj net t θ f₂ :=
    le_antisymm (hf₁.2 f₂ hf₂.1 heq) (hf₂.2 f₁ hf₁.1 heq.symm)
  set x₁ := net.linkPathIncidence.toEuclideanLin f₁
  set x₂ := net.linkPathIncidence.toEuclideanLin f₂
  set xMid := net.linkPathIncidence.toEuclideanLin fMid
  have hxMid : ∀ a, xMid a = (x₁ a + x₂ a) / 2 := fun a ↦ by
    have hmap : xMid = (1 / 2 : ℝ) • (x₁ + x₂) := by
      simp only [xMid, x₁, x₂, fMid, map_smul, map_add]
    rw [hmap]; simp; ring
  have hlink_le : ∀ a : Link, 2 * (∫ w in (0 : ℝ)..xMid a, t a w) ≤
      (∫ w in (0 : ℝ)..x₁ a, t a w) + (∫ w in (0 : ℝ)..x₂ a, t a w) := fun a ↦ by
    rw [hxMid a]; rcases lt_trichotomy (x₁ a) (x₂ a) with h | h | h
    · exact (intervalIntegral_midpoint_lt (ht_cont a) (ht_mono a) h).le
    · simp [h]; ring_nf; rfl
    · rw [add_comm (x₁ a) (x₂ a), add_comm (∫ w in (0 : ℝ)..x₁ a, t a w)]
      exact (intervalIntegral_midpoint_lt (ht_cont a) (ht_mono a) h).le
  obtain ⟨a₀, ha₀⟩ : ∃ a : Link, x₁ a ≠ x₂ a :=
    by_contra fun h ↦ hne (by push Not at h; ext a; exact h a)
  have hlink_lt : 2 * (∫ w in (0 : ℝ)..xMid a₀, t a₀ w) <
      (∫ w in (0 : ℝ)..x₁ a₀, t a₀ w) + (∫ w in (0 : ℝ)..x₂ a₀, t a₀ w) := by
    rw [hxMid a₀]; rcases lt_or_gt_of_ne ha₀ with h | h
    · exact intervalIntegral_midpoint_lt (ht_cont a₀) (ht_mono a₀) h
    · rw [add_comm (x₁ a₀) (x₂ a₀), add_comm (∫ w in (0 : ℝ)..x₁ a₀, t a₀ w)]
      exact intervalIntegral_midpoint_lt (ht_cont a₀) (ht_mono a₀) h
  have hsum_lt := Finset.sum_lt_sum (fun a _ ↦ hlink_le a) ⟨a₀, Finset.mem_univ a₀, hlink_lt⟩
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum_lt
  rw [beckmannObj_apply, beckmannObj_apply] at hle_mid h12
  have hinv : 0 < θ⁻¹ := inv_pos.mpr hθ; nlinarith

/-- **Observability (i), path-flow non-uniqueness witness under UE (`SODE.tex:722-723`)**:
two distinct path flows `f₁ = (1, 1, 1, 1)` and `f₂ = (2, 0, 0, 2)` induce identical link flows
`(2, 2, 2, 2)` and both solve Eq. (22). -/
theorem observability_ue_nonunique_pathFlow_witness :
    let Δ : Matrix (Fin 4) (Fin 4) ℝ :=
      ![![1, 1, 0, 0], ![0, 0, 1, 1], ![1, 0, 1, 0], ![0, 1, 0, 1]]
    let net : TransportNetwork (Fin 4) Unit (Fin 4) := ⟨Δ, fun _ ↦ ()⟩
    let t : Fin 4 → ℝ → ℝ := fun _ w ↦ 1 + w
    let f₁ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, 1, 1]
    let f₂ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![2, 0, 0, 2]
    let xBar : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![2, 2, 2, 2]
    let qH : EuclideanSpace ℝ Unit := WithLp.toLp 2 (fun _ ↦ 4)
    f₁ ≠ f₂ ∧
      net.linkPathIncidence.toEuclideanLin f₁ = net.linkPathIncidence.toEuclideanLin f₂ ∧
      IsCongestedEquilibriumPFEOpt net id 1 xBar 1 qH 1 (ueEquilibriumSet net t 1) f₁ ∧
      IsCongestedEquilibriumPFEOpt net id 1 xBar 1 qH 1 (ueEquilibriumSet net t 1) f₂ := by
  let Δ : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![1, 1, 0, 0], ![0, 0, 1, 1], ![1, 0, 1, 0], ![0, 1, 0, 1]]
  let net : TransportNetwork (Fin 4) Unit (Fin 4) := ⟨Δ, fun _ ↦ ()⟩
  let t : Fin 4 → ℝ → ℝ := fun _ w ↦ 1 + w
  let f₁ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, 1, 1]
  let f₂ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![2, 0, 0, 2]
  let xBar : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![2, 2, 2, 2]
  let qH : EuclideanSpace ℝ Unit := WithLp.toLp 2 (fun _ ↦ 4)
  have hne : f₁ ≠ f₂ := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) h; simp [f₁, f₂] at h0
  have hlink : ∀ (f : EuclideanSpace ℝ (Fin 4)) (a : Fin 4),
      (net.linkPathIncidence.toEuclideanLin f) a =
        ![f 0 + f 1, f 2 + f 3, f 0 + f 2, f 1 + f 3] a := fun f a ↦ by
    change (Δ *ᵥ f.ofLp) a = _
    fin_cases a <;> simp [Δ, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hx : ∀ f : EuclideanSpace ℝ (Fin 4), net.linkPathIncidence.toEuclideanLin f = xBar →
      (obsLinkPathIncidence net id).toEuclideanLin f = xBar := fun f hf ↦ by
    ext a; simpa [net, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, obsLinkPathIncidence_apply]
      using congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z a) hf
  have hf1_x : net.linkPathIncidence.toEuclideanLin f₁ = xBar := by
    ext a; change (net.linkPathIncidence.toEuclideanLin f₁) a = xBar a
    rw [hlink]; fin_cases a <;> simp [f₁, xBar] <;> norm_num
  have hf2_x : net.linkPathIncidence.toEuclideanLin f₂ = xBar := by
    ext a; change (net.linkPathIncidence.toEuclideanLin f₂) a = xBar a
    rw [hlink]; fin_cases a <;> simp [f₂, xBar]
  have hbeck : ∀ f : EuclideanSpace ℝ (Fin 4), beckmannObj net t 1 f = ∑ a : Fin 4,
      ((net.linkPathIncidence.toEuclideanLin f) a +
        ((net.linkPathIncidence.toEuclideanLin f) a) ^ 2 / 2) := fun f ↦ by
    rw [beckmannObj_apply, inv_one, one_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [intervalIntegral.integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun w ↦ w)
        intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id]; simp only [sub_zero, smul_eq_mul]; ring
  have hod : ∀ f : EuclideanSpace ℝ (Fin 4),
      ((odPathIncidence net).toEuclideanLin f) () = f 0 + f 1 + f 2 + f 3 := fun f ↦ by
    rw [odPathIncidence_apply_eq]; simp [net, Fin.sum_univ_four]
  have hue : ∀ f : EuclideanSpace ℝ (Fin 4), (∀ k, 0 ≤ f k) →
      net.linkPathIncidence.toEuclideanLin f = xBar → f ∈ ueEquilibriumSet net t 1 := by
    intro f hf hfx; rw [mem_ueEquilibriumSet_iff]; refine ⟨hf, fun f' _ heq ↦ ?_⟩
    have hsum : f' 0 + f' 1 + f' 2 + f' 3 = 4 := by
      have h := congrArg (fun z : EuclideanSpace ℝ Unit ↦ z ()) heq.symm
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) hfx
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 1) hfx
      rw [hlink] at h0 h1; simp [xBar] at h0 h1; rw [hod, hod] at h; linarith
    rw [hbeck, hbeck, hfx, Fin.sum_univ_four, Fin.sum_univ_four,
      hlink f' 0, hlink f' 1, hlink f' 2, hlink f' 3]
    have h01 : 0 ≤ (f' 0 + f' 1 - 2) ^ 2 + (f' 2 + f' 3 - 2) ^ 2 := by positivity
    have h23 : 0 ≤ (f' 0 + f' 2 - 2) ^ 2 + (f' 1 + f' 3 - 2) ^ 2 := by positivity
    simp [xBar]; linarith
  have hopt : ∀ f : EuclideanSpace ℝ (Fin 4), f ∈ ueEquilibriumSet net t 1 →
      net.linkPathIncidence.toEuclideanLin f = xBar → (odPathIncidence net).toEuclideanLin f = qH →
      IsCongestedEquilibriumPFEOpt net id 1 xBar 1 qH 1 (ueEquilibriumSet net t 1) f := by
    intro f hf hfx hfq; rw [isCongestedEquilibriumPFEOpt_iff]; refine ⟨hf, fun f' _ ↦ ?_⟩
    simp only [congestedEquilibriumPFEObj_apply, congestedPFEObj_apply, hx f hfx, hfq, sub_self,
      map_zero, inner_zero_left, mul_zero, add_zero, Matrix.toLpLin_one, LinearMap.id_apply]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg 1) real_inner_self_nonneg)
      real_inner_self_nonneg
  have hf1_od : (odPathIncidence net).toEuclideanLin f₁ = qH := by
    ext u; cases u; change ((odPathIncidence net).toEuclideanLin f₁) () = 4
    rw [hod]; simp [f₁]; norm_num
  have hf2_od : (odPathIncidence net).toEuclideanLin f₂ = qH := by
    ext u; cases u; change ((odPathIncidence net).toEuclideanLin f₂) () = 4
    rw [hod]; simp [f₂]; norm_num
  exact ⟨hne, hf1_x.trans hf2_x.symm,
    hopt f₁ (hue f₁ (fun k ↦ by fin_cases k <;> simp [f₁]) hf1_x) hf1_x hf1_od,
    hopt f₂ (hue f₂ (fun k ↦ by fin_cases k <;> simp [f₂]) hf2_x) hf2_x hf2_od⟩

/-- **Observability (ii)**: strict convexity of $f \mapsto \sum_k f_k \log f_k$ on $\{f \ge 0\}$,
via Mathlib's `Real.strictConvexOn_mul_log`. -/
theorem strictConvexOn_sum_mul_log [Fintype Path] :
    StrictConvexOn ℝ {f : EuclideanSpace ℝ Path | ∀ k, 0 ≤ f k}
      (fun f ↦ ∑ k : Path, f k * Real.log (f k)) := by
  refine ⟨fun x hx y hy a b ha hb _ k ↦ add_nonneg (mul_nonneg ha (hx k)) (mul_nonneg hb (hy k)),
    fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k : Path, x k ≠ y k :=
    by_contra fun h ↦ hxy (by push Not at h; ext k; exact h k)
  simpa [Finset.sum_add_distrib, ← Finset.mul_sum, smul_eq_mul] using Finset.sum_lt_sum
    (fun k _ ↦ Real.convexOn_mul_log.2 (hx k) (hy k) ha.le hb.le hab)
    ⟨k₀, Finset.mem_univ k₀, Real.strictConvexOn_mul_log.2 (hx k₀) (hy k₀) hk₀ ha hb hab⟩

/-- **Observability (ii)**: strict convexity of `logitDualObj θ` on $\{f \ge 0\}$ for
$0 < \Theta$. -/
theorem strictConvexOn_logitDualObj [Fintype Path] {θ : ℝ} (hθ : 0 < θ) :
    StrictConvexOn ℝ {f : EuclideanSpace ℝ Path | ∀ k, 0 ≤ f k} (logitDualObj θ) := by
  refine ⟨strictConvexOn_sum_mul_log.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlt := strictConvexOn_sum_mul_log.2 hx hy hxy ha hb hab
  dsimp only at hlt; simp only [logitDualObj_apply, smul_eq_mul] at hlt ⊢
  nlinarith [inv_pos.mpr hθ]

/-- **Observability (ii), demand-wise Logit uniqueness (`SODE.tex:724-725`)**: any two flows
in $\Phi^+_{\mathrm{Logit}}$ with equal O-D demand are equal. -/
theorem eq_of_mem_logitEquilibriumSet [DecidableEq ODPair] [Fintype Path] [DecidableEq Path]
    (net : TransportNetwork Link ODPair Path) {θ : ℝ} (hθ : 0 < θ)
    {f₁ f₂ : EuclideanSpace ℝ Path} (hf₁ : f₁ ∈ logitEquilibriumSet net θ)
    (hf₂ : f₂ ∈ logitEquilibriumSet net θ)
    (heq : (odPathIncidence net).toEuclideanLin f₁ = (odPathIncidence net).toEuclideanLin f₂) :
    f₁ = f₂ := by
  by_contra hne
  rw [mem_logitEquilibriumSet_iff] at hf₁ hf₂
  let fMid : EuclideanSpace ℝ Path := (1 / 2 : ℝ) • f₁ + (1 / 2 : ℝ) • f₂
  have hfMid_nn : ∀ k, 0 ≤ fMid k := fun k ↦
    add_nonneg (mul_nonneg (by norm_num) (hf₁.1 k)) (mul_nonneg (by norm_num) (hf₂.1 k))
  have hfMid_od : (odPathIncidence net).toEuclideanLin f₁ =
      (odPathIncidence net).toEuclideanLin fMid := by
    simp only [fMid, map_add, map_smul, ← heq]; ext rs; simp; ring
  have h12 : logitDualObj θ f₁ = logitDualObj θ f₂ :=
    le_antisymm (hf₁.2 f₂ hf₂.1 heq) (hf₂.2 f₁ hf₁.1 heq.symm)
  have hlt := (strictConvexOn_logitDualObj hθ).2 hf₁.1 hf₂.1 hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle : logitDualObj θ f₁ ≤ logitDualObj θ fMid := hf₁.2 fMid hfMid_nn hfMid_od
  simp only [fMid, smul_eq_mul] at hle hlt; linarith

/-- **Observability (ii), existence and uniqueness of Logit equilibrium flow per feasible O-D
demand `q` (`SODE.tex:580, 724-725`)**. -/
theorem existsUnique_logitEquilibrium_of_demand [DecidableEq ODPair] [Fintype Path]
    [DecidableEq Path] (net : TransportNetwork Link ODPair Path) {θ : ℝ} (hθ : 0 < θ)
    {q : EuclideanSpace ℝ ODPair} (hfeas : ∃ f₀ : EuclideanSpace ℝ Path,
      (∀ k, 0 ≤ f₀ k) ∧ (odPathIncidence net).toEuclideanLin f₀ = q) :
    ∃! f : EuclideanSpace ℝ Path,
      f ∈ logitEquilibriumSet net θ ∧ (odPathIncidence net).toEuclideanLin f = q := by
  let S : Set (EuclideanSpace ℝ Path) :=
    {f | (∀ k, 0 ≤ f k) ∧ (odPathIncidence net).toEuclideanLin f = q}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {f : EuclideanSpace ℝ Path | ∀ k, 0 ≤ f k} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k ↦
        isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    have h2 : IsClosed {f : EuclideanSpace ℝ Path |
        (odPathIncidence net).toEuclideanLin f = q} := by
      have heq : {f : EuclideanSpace ℝ Path | (odPathIncidence net).toEuclideanLin f = q} =
          ⋂ rs : ODPair, {f : EuclideanSpace ℝ Path |
            ((odPathIncidence net).toEuclideanLin f) rs = q rs} := by
        ext f; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun h rs ↦ congrArg (fun z : EuclideanSpace ℝ ODPair ↦ z rs) h,
          fun h ↦ by ext rs; exact h rs⟩
      rw [heq]; refine isClosed_iInter fun rs ↦ isClosed_eq ?_ continuous_const
      simp_rw [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, odPathIncidence_apply]
      exact continuous_finsetSum Finset.univ fun k _ ↦
        continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    exact h1.inter h2
  let T : Finset ODPair := (Finset.univ : Finset Path).image net.pathOD
  let R : ℝ := ∑ rs ∈ T, q rs
  have hS_bdd : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ Path)
      (√(Fintype.card Path : ℝ) * max R 0) := fun f ⟨hnn, hq⟩ ↦ by
    have hsum_eq : ∑ k : Path, f k = R := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := T) (g := net.pathOD)
        (fun k _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ k)) f]
      exact Finset.sum_congr rfl fun rs _ ↦ by
        rw [← odPathIncidence_apply_eq, congrArg (fun z : EuclideanSpace ℝ ODPair ↦ z rs) hq]
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    calc √(∑ k : Path, ‖f k‖ ^ 2) ≤ √(∑ _k : Path, (max R 0) ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [Real.norm_of_nonneg (hnn k)]
          exact pow_le_pow_left₀ (hnn k) ((Finset.single_le_sum (fun j _ ↦ hnn j)
            (Finset.mem_univ k)).trans (hsum_eq ▸ le_max_left R 0)) 2
      _ = √(Fintype.card Path : ℝ) * max R 0 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
            Real.sqrt_sq (le_max_right R 0)]
  have hcont : Continuous (logitDualObj (Path := Path) θ) := by
    rw [logitDualObj_def]; exact continuous_const.mul <| continuous_finsetSum Finset.univ fun k _ ↦
      Real.continuous_mul_log.comp (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  obtain ⟨fStar, hfStar_mem, hfStar_min⟩ :=
    ((isCompact_closedBall _ _).of_isClosed_subset hS_closed hS_bdd).exists_isMinOn hfeas
      hcont.continuousOn
  refine ⟨fStar, ⟨(mem_logitEquilibriumSet_iff net θ fStar).mpr ⟨hfStar_mem.1, fun f' hf' heq' ↦
    hfStar_min ⟨hf', hfStar_mem.2 ▸ heq'.symm⟩⟩, hfStar_mem.2⟩,
    fun g ⟨hg_mem, hg_eq⟩ ↦ eq_of_mem_logitEquilibriumSet net hθ hg_mem
      ((mem_logitEquilibriumSet_iff net θ fStar).mpr ⟨hfStar_mem.1, fun f' hf' heq' ↦
        hfStar_min ⟨hf', hfStar_mem.2 ▸ heq'.symm⟩⟩)
      (hg_eq.trans hfStar_mem.2.symm)⟩

private lemma existsUnique_eqPFE_of_routeChoice_range [Fintype ODPair] [DecidableEq ODPair]
    [Fintype Path] [DecidableEq Path] [Fintype ObsLink] [DecidableEq ObsLink]
    (net : TransportNetwork Link ODPair Path) (obs : ObsLink → Link) (n : ℕ)
    (xBar : EuclideanSpace ℝ ObsLink) {SigxInv : Matrix ObsLink ObsLink ℝ}
    (hSigx : SigxInv.PosSemidef) (qH : EuclideanSpace ℝ ODPair)
    {SigqHInv : Matrix ODPair ODPair ℝ} (hSigqH : SigqHInv.PosDef)
    {Φ : Set (EuclideanSpace ℝ Path)} {p : Path → ℝ} (hp : IsRouteChoiceProb net p)
    (hΦ : Φ = {f | ∃ q : EuclideanSpace ℝ ODPair, (∀ rs, 0 ≤ q rs) ∧
      f = (routeChoiceMat net p).toEuclideanLin q}) :
    ∃! f : EuclideanSpace ℝ Path,
      IsCongestedEquilibriumPFEOpt net obs n xBar SigxInv qH SigqHInv Φ f := by
  obtain ⟨qStar, hqStar, hqUniq⟩ :=
    existsUnique_isUncongestedHistGLSOpt_of_posSemidef_posDef net obs p n xBar hSigx qH hSigqH
  rw [isUncongestedHistGLSOpt_iff] at hqStar
  refine ⟨(routeChoiceMat net p).toEuclideanLin qStar, ?_, ?_⟩
  · dsimp only; rw [isCongestedEquilibriumPFEOpt_iff]
    refine ⟨hΦ.symm ▸ ⟨qStar, hqStar.1, rfl⟩, fun f' hf' ↦ ?_⟩
    obtain ⟨q', hq'_nn, rfl⟩ := hΦ ▸ hf'
    simp only [congestedEquilibriumPFEObj_apply,
      congestedPFEObj_routeChoiceMat net obs n xBar SigxInv qH SigqHInv hp]
    exact hqStar.2 q' hq'_nn
  · intro f' hf'
    rw [isCongestedEquilibriumPFEOpt_iff] at hf'
    rcases hf' with ⟨hf'_mem, hf'_min⟩
    obtain ⟨q', hq'_nn, rfl⟩ := hΦ ▸ hf'_mem
    have hq'_opt : IsUncongestedHistGLSOpt net obs p n xBar SigxInv qH SigqHInv q' := by
      rw [isUncongestedHistGLSOpt_iff]
      refine ⟨hq'_nn, fun q'' hq'' ↦ ?_⟩
      have hle := hf'_min ((routeChoiceMat net p).toEuclideanLin q'') (hΦ.symm ▸ ⟨q'', hq'', rfl⟩)
      rwa [congestedEquilibriumPFEObj_apply, congestedEquilibriumPFEObj_apply,
        congestedPFEObj_routeChoiceMat net obs n xBar SigxInv qH SigqHInv hp,
        congestedPFEObj_routeChoiceMat net obs n xBar SigxInv qH SigqHInv hp] at hle
    rw [hqUniq q' hq'_opt]

/-- **Observability (ii), global Eq. (22) uniqueness under `logitEquilibriumSet`
(`SODE.tex:574-580`, `724-725`)**: when $0 < \Theta$, `net.pathOD` is surjective,
$\hat{\Sigma}_x^{-1} \succeq 0$, and $(\Sigma_q^H)^{-1} \succ 0$, Eq. (22) has a unique
optimal path flow $\hat{f} \in \Phi^+_{\mathrm{Logit}}$. -/
theorem existsUnique_isCongestedEquilibriumPFEOpt_logit [Fintype ODPair] [DecidableEq ODPair]
    [Fintype Path] [DecidableEq Path] [Fintype ObsLink] [DecidableEq ObsLink]
    (net : TransportNetwork Link ODPair Path) (obs : ObsLink → Link) (n : ℕ)
    (xBar : EuclideanSpace ℝ ObsLink) {SigxInv : Matrix ObsLink ObsLink ℝ}
    (hSigx : SigxInv.PosSemidef) (qH : EuclideanSpace ℝ ODPair)
    {SigqHInv : Matrix ODPair ODPair ℝ} (hSigqH : SigqHInv.PosDef) {θ : ℝ} (hθ : 0 < θ)
    (hsurj : Function.Surjective net.pathOD) :
    ∃! f : EuclideanSpace ℝ Path,
      IsCongestedEquilibriumPFEOpt net obs n xBar SigxInv qH SigqHInv
        (logitEquilibriumSet net θ) f := by
  let fiberCard : ODPair → ℕ := fun rs ↦ (Finset.univ.filter fun k : Path ↦ net.pathOD k = rs).card
  let pUnif : Path → ℝ := fun k ↦ (fiberCard (net.pathOD k) : ℝ)⁻¹
  have hfiber_pos : ∀ rs : ODPair, 0 < fiberCard rs := fun rs ↦ by
    obtain ⟨k, hk⟩ := hsurj rs
    exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  have hpUnif : IsRouteChoiceProb net pUnif := by
    refine ⟨fun k ↦ by positivity, fun rs ↦ ?_⟩
    have hsum : (∑ k with net.pathOD k = rs, pUnif k) =
        ∑ _k with net.pathOD _k = rs, (fiberCard rs : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun k hk ↦ by simp [pUnif, (Finset.mem_filter.mp hk).2]
    rw [hsum, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hfiber_pos rs).ne')]
  have hset_eq : logitEquilibriumSet net θ =
      {f | ∃ q : EuclideanSpace ℝ ODPair, (∀ rs, 0 ≤ q rs) ∧
        f = (routeChoiceMat net pUnif).toEuclideanLin q} := by
    ext f; constructor
    · intro hf; rw [mem_logitEquilibriumSet_iff] at hf
      set q := (odPathIncidence net).toEuclideanLin f
      have hq_nn : ∀ rs, 0 ≤ q rs := fun rs ↦ by
        rw [odPathIncidence_apply_eq]; exact Finset.sum_nonneg fun k _ ↦ hf.1 k
      have hconst : ∀ j k : Path, net.pathOD j = net.pathOD k → f j = f k := fun j k hjk ↦ by
        let σ := Equiv.swap j k; let f' : EuclideanSpace ℝ Path := WithLp.toLp 2 (fun i ↦ f (σ i))
        have hσ_od : ∀ i : Path, net.pathOD (σ i) = net.pathOD i := fun i ↦ by
          by_cases hi1 : i = j
          · subst hi1; simp [σ, Equiv.swap_apply_left, hjk]
          · by_cases hi2 : i = k
            · subst hi2; simp [σ, Equiv.swap_apply_right, hjk]
            · simp [σ, Equiv.swap_apply_of_ne_of_ne hi1 hi2]
        have hf'_od : (odPathIncidence net).toEuclideanLin f' = q := by
          ext rs
          simp only [q, f', Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, odPathIncidence_apply]
          refine (Finset.sum_congr rfl fun i _ ↦ by rw [hσ_od i]).trans
            (Equiv.sum_comp σ fun i ↦ (if net.pathOD i = rs then (1 : ℝ) else 0) * f i)
        have hf'_obj : logitDualObj θ f' = logitDualObj θ f := by
          simp only [logitDualObj_apply]; congr 1
          exact Equiv.sum_comp σ fun i ↦ f i * Real.log (f i)
        have hf'_mem : f' ∈ logitEquilibriumSet net θ :=
          (mem_logitEquilibriumSet_iff net θ f').mpr
            ⟨fun i ↦ hf.1 (σ i), fun g hg heq ↦ hf'_obj ▸ hf.2 g hg (hf'_od.symm.trans heq)⟩
        simpa [f', σ] using congrArg (fun z : EuclideanSpace ℝ Path ↦ z j)
          (eq_of_mem_logitEquilibriumSet net hθ
            ((mem_logitEquilibriumSet_iff net θ f).mpr hf) hf'_mem hf'_od.symm)
      refine ⟨q, hq_nn, ?_⟩; ext k; rw [routeChoiceMat_apply_eq]
      have hsum_q : ∑ j with net.pathOD j = net.pathOD k, f j = q (net.pathOD k) :=
        (odPathIncidence_apply_eq net f (net.pathOD k)).symm
      have hsum_const : ∑ j with net.pathOD j = net.pathOD k, f j =
          (fiberCard (net.pathOD k) : ℝ) * f k := by
        rw [Finset.sum_congr rfl fun j hj ↦ hconst j k (Finset.mem_filter.mp hj).2,
          Finset.sum_const, nsmul_eq_mul]
      rw [← hsum_q, hsum_const]; simp only [pUnif]
      rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hfiber_pos (net.pathOD k)).ne'),
        one_mul]
    · rintro ⟨q, hq_nn, rfl⟩
      rw [mem_logitEquilibriumSet_iff]
      refine ⟨fun k ↦ by rw [routeChoiceMat_apply_eq]; exact mul_nonneg (hpUnif.1 k) (hq_nn _),
        fun f₂ hf₂ heq ↦ ?_⟩
      have hle_fib : ∀ rs : ODPair,
          ∑ k with net.pathOD k = rs, ((routeChoiceMat net pUnif).toEuclideanLin q) k *
              Real.log (((routeChoiceMat net pUnif).toEuclideanLin q) k) ≤
            ∑ k with net.pathOD k = rs, f₂ k * Real.log (f₂ k) := fun rs ↦ by
        let S := Finset.univ.filter fun k : Path ↦ net.pathOD k = rs
        have hS0 : (fiberCard rs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hfiber_pos rs).ne'
        have hw_sum : ∑ _k ∈ S, (fiberCard rs : ℝ)⁻¹ = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hS0]
        have hjensen := Real.convexOn_mul_log.map_sum_le (t := S)
          (w := fun _ ↦ (fiberCard rs : ℝ)⁻¹) (p := f₂) (fun _ _ ↦ by positivity) hw_sum
          fun k _ ↦ hf₂ k
        have hq_rs : q rs = ∑ k ∈ S, f₂ k := by
          have hq1 := congrArg (fun z : EuclideanSpace ℝ ODPair ↦ z rs) heq
          have hq_l : ((odPathIncidence net).toEuclideanLin
              ((routeChoiceMat net pUnif).toEuclideanLin q)) rs = q rs := by
            rw [← toEuclideanLin_mul_apply, odPathIncidence_mul_routeChoiceMat net hpUnif,
              Matrix.toLpLin_one, LinearMap.id_apply]
          rwa [hq_l, odPathIncidence_apply_eq] at hq1
        have havg : ∑ k ∈ S, (fiberCard rs : ℝ)⁻¹ • f₂ k = q rs / (fiberCard rs : ℝ) := by
          rw [← Finset.smul_sum, smul_eq_mul, ← hq_rs, div_eq_inv_mul]
        rw [havg] at hjensen
        have hj2 := mul_le_mul_of_nonneg_left hjensen (Nat.cast_nonneg (fiberCard rs))
        have hR : (fiberCard rs : ℝ) * ∑ k ∈ S, (fiberCard rs : ℝ)⁻¹ • (f₂ k * Real.log (f₂ k)) =
            ∑ k ∈ S, f₂ k * Real.log (f₂ k) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hS0, one_mul]
        have hL0 : ∑ k ∈ S, ((routeChoiceMat net pUnif).toEuclideanLin q) k *
              Real.log (((routeChoiceMat net pUnif).toEuclideanLin q) k) =
            ∑ _k ∈ S, (q rs / (fiberCard rs : ℝ)) * Real.log (q rs / (fiberCard rs : ℝ)) :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [routeChoiceMat_apply_eq]
            simp [pUnif, (Finset.mem_filter.mp hk).2, div_eq_inv_mul]
        have hL : ∑ k ∈ S, ((routeChoiceMat net pUnif).toEuclideanLin q) k *
              Real.log (((routeChoiceMat net pUnif).toEuclideanLin q) k) =
            (fiberCard rs : ℝ) * ((q rs / (fiberCard rs : ℝ)) *
              Real.log (q rs / (fiberCard rs : ℝ))) := by
          rw [hL0, Finset.sum_const, nsmul_eq_mul]
        exact hL.symm ▸ (hj2.trans_eq hR)
      rw [logitDualObj_apply, logitDualObj_apply]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hθ).le
      have hmaps : ∀ k ∈ (Finset.univ : Finset Path),
          net.pathOD k ∈ (Finset.univ : Finset ODPair) := fun _ _ ↦ Finset.mem_univ _
      rw [← Finset.sum_fiberwise_of_maps_to hmaps (f := fun k ↦
          ((routeChoiceMat net pUnif).toEuclideanLin q) k *
            Real.log (((routeChoiceMat net pUnif).toEuclideanLin q) k)),
        ← Finset.sum_fiberwise_of_maps_to hmaps (f := fun k ↦ f₂ k * Real.log (f₂ k))]
      exact Finset.sum_le_sum fun rs _ ↦ hle_fib rs
  exact existsUnique_eqPFE_of_routeChoice_range net obs n xBar hSigx qH hSigqH hpUnif hset_eq

/-- **Observability (iii), Probit-based GESTA uniqueness (`SODE.tex:726-727`)**: given a fixed
path-cost distribution `(cBar, Sigc)` (determined by $\hat{\Sigma}_x$), Probit route-choice
probabilities `p` are unique; with $\hat{\Sigma}_x^{-1} \succeq 0$ and $(\Sigma_q^H)^{-1} \succ 0$,
Eq. (22) over `probitFlowSet` admits a unique optimal path flow
$\hat{f} = \tilde{p} \hat{q}$. -/
theorem observability_probit_unique_pathFlow [Fintype ODPair] [DecidableEq ODPair]
    [Fintype Path] [DecidableEq Path] [Fintype ObsLink] [DecidableEq ObsLink]
    (net : TransportNetwork Link ODPair Path) (obs : ObsLink → Link)
    (cBar : EuclideanSpace ℝ Path) (Sigc : Matrix Path Path ℝ)
    (hp_valid : IsRouteChoiceProb net
      (randomUtilityChoiceProb net (multivariateGaussian cBar Sigc)))
    (n : ℕ) (xBar : EuclideanSpace ℝ ObsLink) {SigxInv : Matrix ObsLink ObsLink ℝ}
    (hSigx : SigxInv.PosSemidef) (qH : EuclideanSpace ℝ ODPair)
    {SigqHInv : Matrix ODPair ODPair ℝ} (hSigqH : SigqHInv.PosDef) :
    let p := randomUtilityChoiceProb net (multivariateGaussian cBar Sigc)
    (∀ p', IsStatisticalEquilibrium net (fun _ ↦ (cBar, Sigc))
      (fun cs ↦ randomUtilityChoiceProb net (multivariateGaussian cs.1 cs.2)) p' → p' = p) ∧
    ∃! f : EuclideanSpace ℝ Path, IsCongestedEquilibriumPFEOpt net obs n xBar SigxInv qH SigqHInv
      (probitFlowSet net (fun _ ↦ cBar) (fun _ ↦ Sigc)) f := by
  dsimp only; set p := randomUtilityChoiceProb net (multivariateGaussian cBar Sigc)
  have hp_uniq : ∀ p', IsStatisticalEquilibrium net (fun _ ↦ (cBar, Sigc))
      (fun cs ↦ randomUtilityChoiceProb net (multivariateGaussian cs.1 cs.2)) p' → p' = p :=
    fun _ hp' ↦ hp'.fixedPoint
  have hflow_eq : probitFlowSet net (fun _ ↦ cBar) (fun _ ↦ Sigc) =
      {f | ∃ q : EuclideanSpace ℝ ODPair, (∀ rs, 0 ≤ q rs) ∧
        f = (routeChoiceMat net p).toEuclideanLin q} := by
    ext f; simp only [mem_probitFlowSet_iff, mem_probitEquilibriumSet_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨p', hp', q, hq, hf⟩ ↦ ⟨q, hq, (hp_uniq p' hp') ▸ hf⟩,
      fun ⟨q, hq, hf⟩ ↦ ⟨p, ⟨hp_valid, rfl⟩, q, hq, hf⟩⟩
  exact ⟨hp_uniq, existsUnique_eqPFE_of_routeChoice_range net obs n xBar hSigx qH hSigqH hp_valid
    hflow_eq⟩

/-- Concrete joint non-vacuity witness for `observability_probit_unique_pathFlow` on
`twoLinkToyNet` using diagonal Gaussian path costs (`binaryLogit_probit_correspondence`)
with `cBar = (1, 2)` and Gumbel-matched variance `v₀ = π^2 / 6`. -/
theorem observability_probit_realizable_witness :
    let v0 : NNReal := ⟨π ^ 2 / (6 * (1 : ℝ) ^ 2), by positivity⟩
    let cBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let Sigc : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![((v0 : ℝ)), ((v0 : ℝ))]
    let p := randomUtilityChoiceProb twoLinkToyNet (multivariateGaussian cBar Sigc)
    let xBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 10]
    let qH : EuclideanSpace ℝ Unit := WithLp.toLp 2 (fun _ ↦ 20)
    IsRouteChoiceProb twoLinkToyNet p ∧ p 1 < p 0 ∧
      (∀ p', IsStatisticalEquilibrium twoLinkToyNet (fun _ ↦ (cBar, Sigc))
        (fun cs ↦ randomUtilityChoiceProb twoLinkToyNet (multivariateGaussian cs.1 cs.2)) p' →
        p' = p) ∧
      ∃! f : EuclideanSpace ℝ (Fin 2), IsCongestedEquilibriumPFEOpt twoLinkToyNet id 1 xBar 1
        qH 1 (probitFlowSet twoLinkToyNet (fun _ ↦ cBar) (fun _ ↦ Sigc)) f := by
  dsimp only
  let v0 : NNReal := ⟨π ^ 2 / (6 * (1 : ℝ) ^ 2), by positivity⟩
  let cBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let Sigc : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![((v0 : ℝ)), ((v0 : ℝ))]
  let p := randomUtilityChoiceProb twoLinkToyNet (multivariateGaussian cBar Sigc)
  let xBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 10]
  let qH : EuclideanSpace ℝ Unit := WithLp.toLp 2 (fun _ ↦ 20)
  have hdiag := randomUtilityChoiceProb_twoLinkToyNet_diagonal (1 : ℝ) (2 : ℝ) v0 v0
  have h12 := binaryLogit_probit_correspondence 1 1 2 zero_lt_one
  have h21 := binaryLogit_probit_correspondence 1 2 1 zero_lt_one
  have h22 := binaryLogit_probit_correspondence 1 2 2 zero_lt_one
  have hp0 : p 0 = binaryProbitProb 1 2 v0 v0 := hdiag.1
  have hp1 : p 1 = binaryProbitProb 2 1 v0 v0 := hdiag.2
  have hp0_pos : 0 < p 0 := hp0 ▸ h12.2.2.2.1.1
  have hp1_pos : 0 < p 1 := hp1 ▸ h21.2.2.2.1.1
  have hp_sum : p 0 + p 1 = 1 := by rw [hp0, hp1]; exact h12.2.2.2.2.1
  have hp_valid : IsRouteChoiceProb twoLinkToyNet p := by
    refine ⟨fun k ↦ ?_, fun () ↦ ?_⟩
    · fin_cases k
      · exact hp0_pos.le
      · exact hp1_pos.le
    · simp only [Finset.sum_filter, twoLinkToyNet_pathOD, ↓reduceIte, Fin.sum_univ_two, hp_sum]
  have hp_half : binaryProbitProb 2 2 v0 v0 = 1 / 2 := h22.2.2.2.2.2.1.mpr rfl
  have hp_lt_half : binaryProbitProb 2 2 v0 v0 < binaryProbitProb 1 2 v0 v0 :=
    (h12.2.2.2.2.2.2.2 (by norm_num : (1 : ℝ) < 2) (c := 2)).2
  have hp_lt : p 1 < p 0 := by linarith
  have hobs := observability_probit_unique_pathFlow twoLinkToyNet id cBar Sigc hp_valid 1 xBar
    Matrix.PosSemidef.one qH Matrix.PosDef.one
  exact ⟨hp_valid, hp_lt, hobs.1, hobs.2⟩

end Observability

end Papers.arxiv_1901_10068

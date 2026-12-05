module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Danumjaya, K. Balaje, "Discontinuous
   Galerkin Finite Element Methods for 1D Rosenau Equation", arXiv:1911.12795v1,
   https://arxiv.org/abs/1911.12795v1. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1911_12795.WheelerProjection

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Wheeler Projection Duality (`L²`) and Broken `H¹` Error Estimates

Companion to `Papers.arxiv_1911_12795.WheelerProjection`, establishing the optimal `O(h^μ)`
`L²(a, b)` projection error estimate via the Aubin--Nitsche duality argument and the optimal
`O(h^{μ - 1})` broken `H¹` projection error estimate (Lemma 3.1 of Danumjaya and Balaje,
`arXiv:1911.12795v1`, Section 3.2, lines 453–565).

## Main declarations

* `exists_wheeler_L2_error_le`
* `exists_wheeler_H1_error_le`

## Source correspondence

* `main.tex` (`arXiv:1911.12795v1`):
  - Lemma 3.1, Eq. (3.15), Eq. (3.16) (lines 453–565):
    `exists_wheeler_L2_error_le`, `exists_wheeler_H1_error_le`.

## Formalization notes

* Lemma 3.1 (`main.tex` line 464): the second displayed inequality omits the `H^s(ℰ_h)`
  subscript on the right-hand side `|||∂_t^m u|||`; the proof (line 564) uses the broken `H^s`
  norm `|||u|||_{H^s(ℰ_h)}`, whereas the formalization uses the global `H^s(a, b)` norm
  `intervalHsNormSq` (for `3 ≤ k` and globally clamped `u ∈ IntervalHs a b s`) in
  `exists_wheeler_L2_error_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_1911_12795

open Filter MeasureTheory NumericalAnalysis.DiscontinuousGalerkin Polynomial Set
open scoped ContDiff ENNReal NNReal Polynomial Topology

/-! ### 1. Aubin--Nitsche `L²` Projection Error Estimate -/

private lemma wkpIntervalDeriv_cast_eq {a b : ℝ} {m n : ℕ} (h : m = n) (j : ℕ)
    (w : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m) :
    wkpIntervalDeriv a b n j (h ▸ w) = wkpIntervalDeriv a b m j w := by
  subst h; rfl

private lemma wkpIntervalTrace_cast_eq {a b : ℝ} (hab : a < b) {m n : ℕ} (h : m = n) (j : ℕ)
    (w : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m) :
    wkpIntervalTrace hab n j (h ▸ w) = wkpIntervalTrace hab m j w := by
  subst h; rfl

private lemma norm_wkp_cast_eq {a b : ℝ} {m n : ℕ} (h : m = n)
    (w : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m) :
    ‖h ▸ w‖ = ‖w‖ := by
  subst h; rfl

private lemma nodeAvg_wkp4_eq_trace {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b)
    (z_wkp : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 4)
    (z : IntervalHs a b 4) (hz_eq : z.1 = (show ⌊(4 : ℝ)⌋₊ = 4 by norm_num).symm ▸ z_wkp)
    {j : ℕ} (hj : j < 4) (n : Fin (N + 1)) :
    let hab := hx.lt_of_pos (NeZero.pos N)
    nodeAvg hx j n (brokenHsOfGlobal hx 4 z) =
      wkpIntervalTrace hab 4 j z_wkp ⟨x n, hx.isIntervalSubdivision.mem_Icc n⟩ := by
  intro hab
  have hfl4 : ⌊(4 : ℝ)⌋₊ = 4 := by norm_num
  have hj_s : (j : ℝ) + 1 / 2 < (4 : ℝ) := by
    have : (j : ℝ) ≤ 3 := by exact_mod_cast (by omega : j ≤ 3)
    linarith
  have htr_eq : ∀ (p : Icc a b), intervalHsTrace hab j z p = wkpIntervalTrace hab 4 j z_wkp p := by
    intro p
    rw [intervalHsTrace_of_lt hab (by omega : j < ⌊(4 : ℝ)⌋₊) z, hz_eq,
      wkpIntervalTrace_cast_eq hab hfl4.symm j z_wkp]
  have hcell_pt : ∀ (i : Fin N) (p : Icc (x i.castSucc) (x i.succ)),
      brokenCellTrace hx j i (brokenHsOfGlobal hx 4 z) p =
        wkpIntervalTrace hab 4 j z_wkp
          ⟨p.1, (hx.isIntervalSubdivision.mem_Icc i.castSucc).1.trans p.2.1,
            p.2.2.trans (hx.isIntervalSubdivision.mem_Icc i.succ).2⟩ := by
    intro i p
    rw [brokenCellTrace_def, LinearMap.comp_apply, brokenCell_brokenHsOfGlobal,
      intervalHsTrace_intervalHsRestrict (hx.isIntervalSubdivision.mem_Icc i.castSucc).1
        (hx.apply_castSucc_lt_succ i) (hx.isIntervalSubdivision.mem_Icc i.succ).2
        (by norm_num) hj_s z p, htr_eq]
  rw [nodeAvg_def]
  by_cases hn0 : n.1 = 0
  · have hn_eq : n = 0 := Fin.ext hn0
    subst hn_eq
    simp only [Fin.val_zero, ↓reduceDIte, brokenTraceRight_apply]
    exact hcell_pt ⟨0, NeZero.pos N⟩ _
  · by_cases hnN : n.1 < N
    · simp only [hn0, hnN, ↓reduceDIte, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
        brokenTraceLeft_apply, brokenTraceRight_apply, hcell_pt]
      have h1 : (⟨n.1 - 1, by have := n.2; omega⟩ : Fin N).succ = n := Fin.ext (by simp; omega)
      have h2 : (⟨n.1, hnN⟩ : Fin N).castSucc = n := Fin.ext rfl
      have hw1 : wkpIntervalTrace hab 4 j z_wkp ⟨x (⟨n.1 - 1, by have := n.2; omega⟩ : Fin N).succ,
          (hx.isIntervalSubdivision.mem_Icc _).1.trans (right_mem_Icc.mpr
            (hx.apply_castSucc_lt_succ _).le).1,
          (right_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le).2.trans
            (hx.isIntervalSubdivision.mem_Icc _).2⟩ =
          wkpIntervalTrace hab 4 j z_wkp ⟨x n, hx.isIntervalSubdivision.mem_Icc n⟩ :=
        congrArg (wkpIntervalTrace hab 4 j z_wkp) (Subtype.ext (congrArg x h1))
      have hw2 : wkpIntervalTrace hab 4 j z_wkp ⟨x (⟨n.1, hnN⟩ : Fin N).castSucc,
          (hx.isIntervalSubdivision.mem_Icc _).1.trans (left_mem_Icc.mpr
            (hx.apply_castSucc_lt_succ _).le).1,
          (left_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le).2.trans
            (hx.isIntervalSubdivision.mem_Icc _).2⟩ =
          wkpIntervalTrace hab 4 j z_wkp ⟨x n, hx.isIntervalSubdivision.mem_Icc n⟩ :=
        congrArg (wkpIntervalTrace hab 4 j z_wkp) (Subtype.ext (congrArg x h2))
      rw [hw1, hw2]; ring
    · have hn_eq : n = Fin.last N := Fin.ext (by rw [Fin.val_last]; have := n.2; omega)
      subst hn_eq
      simp only [Fin.val_last, NeZero.ne N, lt_self_iff_false, ↓reduceDIte,
        brokenTraceLeft_apply, hcell_pt]
      have h1 : (⟨N - 1, by have := NeZero.pos N; omega⟩ : Fin N).succ = Fin.last N :=
        Fin.ext (by simp; have := NeZero.pos N; omega)
      exact congrArg (wkpIntervalTrace hab 4 j z_wkp) (Subtype.ext (congrArg x h1))

private lemma nodeJump_brokenPolyOfTuple_eq_of_lt {N : ℕ} [NeZero N] {a b : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b) {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) {k j : ℕ} (hj₁ : (j : ℝ) + 1 / 2 < s₁)
    (hj₂ : (j : ℝ) + 1 / 2 < s₂) (P : Fin N → Polynomial.degreeLE ℝ k) (n : Fin (N + 1)) :
    nodeJump hx j n (brokenPolyOfTuple hx s₁ k P).1 =
      nodeJump hx j n (brokenPolyOfTuple hx s₂ k P).1 := by
  rw [nodeJump_def hx s₁, nodeJump_def hx s₂]
  split_ifs with hn0 hnN
  · simp only [LinearMap.neg_apply, brokenTraceRight_apply,
      brokenCellTrace_brokenPolyOfTuple hx hs₁ hj₁,
      brokenCellTrace_brokenPolyOfTuple hx hs₂ hj₂]
  · simp only [LinearMap.sub_apply, brokenTraceLeft_apply, brokenTraceRight_apply,
      brokenCellTrace_brokenPolyOfTuple hx hs₁ hj₁,
      brokenCellTrace_brokenPolyOfTuple hx hs₂ hj₂]
  · simp only [brokenTraceLeft_apply,
      brokenCellTrace_brokenPolyOfTuple hx hs₁ hj₁,
      brokenCellTrace_brokenPolyOfTuple hx hs₂ hj₂]

private lemma nodeAvg_brokenPolyOfTuple_eq_of_lt {N : ℕ} [NeZero N] {a b : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b) {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) {k j : ℕ} (hj₁ : (j : ℝ) + 1 / 2 < s₁)
    (hj₂ : (j : ℝ) + 1 / 2 < s₂) (P : Fin N → Polynomial.degreeLE ℝ k) (n : Fin (N + 1)) :
    nodeAvg hx j n (brokenPolyOfTuple hx s₁ k P).1 =
      nodeAvg hx j n (brokenPolyOfTuple hx s₂ k P).1 := by
  rw [nodeAvg_def hx s₁, nodeAvg_def hx s₂]
  split_ifs with hn0 hnN
  · simp only [brokenTraceRight_apply,
      brokenCellTrace_brokenPolyOfTuple hx hs₁ hj₁,
      brokenCellTrace_brokenPolyOfTuple hx hs₂ hj₂]
  · simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
      brokenTraceLeft_apply, brokenTraceRight_apply,
      brokenCellTrace_brokenPolyOfTuple hx hs₁ hj₁,
      brokenCellTrace_brokenPolyOfTuple hx hs₂ hj₂]
  · simp only [brokenTraceLeft_apply,
      brokenCellTrace_brokenPolyOfTuple hx hs₁ hj₁,
      brokenCellTrace_brokenPolyOfTuple hx hs₂ hj₂]

/-- **Lemma 3.1 (`L²`-norm estimate for the Wheeler projection via Aubin--Nitsche duality)**:
for `k ≥ 3`, `s > 7/2`, `a < b`, `γ > 0`, `β ≥ 3`, and `σ₀, σ₁ > 0`, there exists a
mesh-independent constant `C > 0` such that for every `γ`-quasi-uniform mesh `hx`, every coercive
`rosenauBilinear hx β σ₀ σ₁`, and every clamped `u ∈ IntervalHs a b s` (`μ = min((k : ℝ) + 1, s)`),
`‖(u - wheelerProj u).1‖² ≤ C * h^{2 μ} * ‖u‖_{H^s(a, b)}²`. -/
theorem exists_wheeler_L2_error_le {a b γ β σ₀ σ₁ : ℝ} {k : ℕ} (hk : 3 ≤ k)
    {s : ℝ} (hs : 7 / 2 < s) (hγ_pos : 0 < γ) (hβ : 3 ≤ β) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    let μ := min ((k : ℝ) + 1) s
    ∃ C > 0, ∀ {N : ℕ} [NeZero N] {x : Fin (N + 1) → ℝ}
      (hx : Order.IsStrictIntervalSubdivision x a b), IsQuasiUniform hx γ →
      (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
        (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
          rosenauBilinear hx β σ₀ σ₁ v.1 v.1) →
      ∀ (u : IntervalHs a b s), IsClamped (hx.lt_of_pos (NeZero.pos N)) u →
        ‖(brokenHsOfGlobal hx s u - (wheelerProj hx β hσ₀ hσ₁ hs k hcoerc u).1).1‖ ^ 2 ≤
          C * (meshSize hx) ^ (2 * μ) * intervalHsNormSq u := by
  intro μ
  obtain ⟨C_en, hCen_pos, hen⟩ :=
    exists_wheeler_energy_error_le (a := a) (b := b) hk hs hγ_pos hβ hσ₀ hσ₁
  obtain ⟨C_int4, hCint4_pos, hinterp4⟩ :=
    exists_clamped_hermiteInterpolant_approx (k := k) hk (s := 4) (by norm_num) σ₀ σ₁
  set Kβ := γ ^ 3 * (max (b - a) 1) ^ (β - 3)
  have hmax_pos : 0 < max (b - a) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKβ_pos : 0 < Kβ := by positivity
  set C_b := 3 * (1 + Kβ / σ₀ + γ / σ₁)
  set C_ell := clampedBiharmonicConst a b
  have hCell_pos : 0 < C_ell := clampedBiharmonicConst_pos a b
  have hμ4_eq : min ((k : ℝ) + 1) (4 : ℝ) = 4 := by
    have : (4 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 4 ≤ k + 1)
    exact min_eq_right this
  refine ⟨C_b * C_int4 * C_ell ^ 2 * C_en, by positivity,
    fun {N} _ {x} hx hγ hcoerc u hu_cl ↦ ?_⟩
  have hab : a < b := hx.lt_of_pos (NeZero.pos N)
  have hs0 : 0 ≤ s := by linarith
  have hh := meshSize_pos hx
  set η : BrokenHs hx s := brokenHsOfGlobal hx s u - (wheelerProj hx β hσ₀ hσ₁ hs k hcoerc u).1
  have hη_en := hen hx hγ hcoerc u hu_cl
  rcases eq_or_lt_of_le (norm_nonneg η.1) with hη0 | hη_pos
  · rw [← hη0, zero_pow two_ne_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hh.le _))
      (intervalHsNormSq_nonneg u)
  obtain ⟨z_wkp, ⟨hz4, hza0, hzb0, hza1, hzb1, hznorm⟩, _⟩ :=
    existsUnique_clampedBiharmonic_wkp4 hab η.1
  have hfl4 : ⌊(4 : ℝ)⌋₊ = 4 := by norm_num
  have hz_mem : (hfl4.symm ▸ z_wkp) ∈ intervalHsSubmodule a b 4 := by
    rw [mem_intervalHsSubmodule_iff]; left; norm_num
  let z : IntervalHs a b 4 := ⟨hfl4.symm ▸ z_wkp, hz_mem⟩
  have htr_cast : ∀ (j : ℕ) (_ : j < 4) (p : Icc a b),
      intervalHsTrace hab j z p = wkpIntervalTrace hab 4 j z_wkp p := by
    intro j hj p
    rw [intervalHsTrace_of_lt hab (by omega : j < ⌊(4 : ℝ)⌋₊) z]
    exact congrFun (congrArg DFunLike.coe (wkpIntervalTrace_cast_eq hab hfl4.symm j z_wkp)) p
  have hz0a : intervalHsTrace hab 0 z ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 := by
    rw [htr_cast 0 (by omega)]; exact hza0
  have hz0b : intervalHsTrace hab 0 z ⟨b, right_mem_Icc.mpr hab.le⟩ = 0 := by
    rw [htr_cast 0 (by omega)]; exact hzb0
  have hz1a : intervalHsTrace hab 1 z ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 := by
    rw [htr_cast 1 (by omega)]; exact hza1
  have hz1b : intervalHsTrace hab 1 z ⟨b, right_mem_Icc.mpr hab.le⟩ = 0 := by
    rw [htr_cast 1 (by omega)]; exact hzb1
  obtain ⟨Iz, hIz0, hIz1, he_z_bound⟩ := hinterp4 hx z hz0a hz0b hz1a hz1b
  obtain ⟨Pz, hPz⟩ := brokenPolyOfTuple_surjective hx 4 k Iz
  let Iz_s : BrokenHsPolySpace hx s k := brokenPolyOfTuple hx s k Pz
  set e_z : BrokenHs hx 4 := brokenHsOfGlobal hx 4 z - Iz.1
  have hnorm_eq : ‖η.1‖ ^ 2 = ∫ t in Ioo a b, wkpIntervalDeriv a b 4 4 z_wkp t * η.1 t := by
    rw [← Lp.integral_norm_sq_eq_norm_sq η.1, hz4]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [Real.norm_eq_abs, sq])
  have hibp := mixed_sum_fourthDeriv_eq_bilinear hx hs z_wkp η
  have hgal_Iz : rosenauBilinear hx β σ₀ σ₁ Iz_s.1 η = 0 := by
    rw [rosenauBilinear_symm]
    exact wheelerProj_galerkin_orthogonality hx β hσ₀ hσ₁ hs k hcoerc u Iz_s
  have hIz_j0 : ∀ n, nodeJump hx 0 n Iz_s.1 = 0 := fun n ↦ by
    have hcl := (nodeJump_brokenHsOfGlobal_clamped_eq_zero hx le_rfl z hz0a hz0b hz1a hz1b).1 n
    have h4 : nodeJump hx 0 n Iz.1 = 0 := by
      have := hIz0 n; rw [map_sub, hcl, zero_sub, neg_eq_zero] at this; exact this
    have heq := nodeJump_brokenPolyOfTuple_eq_of_lt hx hs0 (by norm_num : (0 : ℝ) ≤ 4) (j := 0)
      (by norm_num; linarith) (by norm_num) Pz n
    rw [hPz] at heq; exact heq.trans h4
  have hIz_j1 : ∀ n, nodeJump hx 1 n Iz_s.1 = 0 := fun n ↦ by
    have hcl := (nodeJump_brokenHsOfGlobal_clamped_eq_zero hx le_rfl z hz0a hz0b hz1a hz1b).2 n
    have h4 : nodeJump hx 1 n Iz.1 = 0 := by
      have := hIz1 n; rw [map_sub, hcl, zero_sub, neg_eq_zero] at this; exact this
    have heq := nodeJump_brokenPolyOfTuple_eq_of_lt hx hs0 (by norm_num : (0 : ℝ) ≤ 4) (j := 1)
      (by norm_num; linarith) (by norm_num) Pz n
    rw [hPz] at heq; exact heq.trans h4
  have hIz_avg : ∀ (j : ℕ) (_ : j ≤ 3) (n : Fin (N + 1)),
      nodeAvg hx j n Iz_s.1 = nodeAvg hx j n Iz.1 := fun j hj n ↦ by
    have hj_r : (j : ℝ) ≤ 3 := by exact_mod_cast hj
    have heq := nodeAvg_brokenPolyOfTuple_eq_of_lt hx hs0 (by norm_num : (0 : ℝ) ≤ 4) (j := j)
      (by linarith) (by linarith) Pz n
    rwa [hPz] at heq
  have hcell_ez2 : ∀ i : Fin N,
      (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 2 (brokenCell hx i e_z).1 : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))]
        fun t ↦ wkpIntervalDeriv a b 4 2 z_wkp t -
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i Iz_s.1).1 t := by
    intro i
    have hca := (hx.isIntervalSubdivision.mem_Icc i.castSucc).1
    have hdb := (hx.isIntervalSubdivision.mem_Icc i.succ).2
    have hcd := hx.apply_castSucc_lt_succ i
    have hz_rest : (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 2
        (brokenCell hx i (brokenHsOfGlobal hx 4 z)).1 : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo (x i.castSucc) (x i.succ))] wkpIntervalDeriv a b 4 2 z_wkp := by
      have hcell_z := brokenCell_brokenHsOfGlobal hx z i
      have hwkp_eq : (brokenCell hx i (brokenHsOfGlobal hx 4 z)).1 =
          TauCeti.Wkp.restrictL (show (⟨Ioo (x i.castSucc) (x i.succ), isOpen_Ioo⟩ :
            TopologicalSpace.Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ from Ioo_subset_Ioo hca hdb)
            ⌊(4 : ℝ)⌋₊ z.1 := by
        apply TauCeti.Wkp.ext ⌊(4 : ℝ)⌋₊; apply Lp.ext
        have hloc := wkpIntervalDeriv_ae_eq_intervalHsTrace hcd (by norm_num : (0 : ℝ) ≤ 4)
          (j := 0) (by norm_num) (brokenCell hx i (brokenHsOfGlobal hx 4 z))
        have hglob := ae_restrict_of_ae_restrict_of_subset (cell_subset_Ioo hx i)
          (wkpIntervalDeriv_ae_eq_intervalHsTrace hab (by norm_num : (0 : ℝ) ≤ 4)
            (j := 0) (by norm_num) z)
        have hres := TauCeti.Wkp.value_restrictL_ae
          (show (⟨Ioo (x i.castSucc) (x i.succ), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ≤
            ⟨Ioo a b, isOpen_Ioo⟩ from Ioo_subset_Ioo hca hdb) ⌊(4 : ℝ)⌋₊ z.1
        rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply] at hloc hglob
        filter_upwards [hloc, hglob, hres, ae_restrict_mem measurableSet_Ioo] with t ht1 ht2 ht3 htI
        have ht_cd : t ∈ Icc (x i.castSucc) (x i.succ) := Ioo_subset_Icc_self htI
        have ht_ab : t ∈ Icc a b := ⟨hca.trans ht_cd.1, ht_cd.2.trans hdb⟩
        rw [ht1, hcell_z, projIcc_of_mem hcd.le ht_cd,
          intervalHsTrace_intervalHsRestrict hca hcd hdb (by norm_num) (by norm_num) z ⟨t, ht_cd⟩]
        have hproj : (⟨t, hca.trans ht_cd.1, ht_cd.2.trans hdb⟩ : Icc a b) =
            projIcc a b hab.le t := (projIcc_of_mem hab.le ht_ab).symm
        rw [hproj, ← ht2, ← ht3]
      rw [hwkp_eq]
      have hae_r := wkpIntervalDeriv_restrictL_ae hca hdb ⌊(4 : ℝ)⌋₊ 2 (by omega) z.1
      exact hae_r.trans (Eventually.of_forall fun t ↦ by
        exact congrFun (congrArg (fun f : Lp ℝ 2 _ ↦ (f : ℝ → ℝ))
          (wkpIntervalDeriv_cast_eq hfl4.symm 2 z_wkp)) t)
    have hIz_ae : (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 2
        (brokenCell hx i Iz.1).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))]
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i Iz_s.1).1 := by
      rw [← hPz]
      exact (wkpIntervalDeriv_brokenPolyOfTuple_ae_eq hx (by norm_num) (by norm_num) Pz i).trans
        (wkpIntervalDeriv_brokenPolyOfTuple_ae_eq hx hs0 (by norm_num; linarith) Pz i).symm
    dsimp [e_z]; rw [map_sub, Submodule.coe_sub, map_sub]
    filter_upwards [Lp.coeFn_sub
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 2
          (brokenCell hx i (brokenHsOfGlobal hx 4 z)).1)
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 2 (brokenCell hx i Iz.1).1),
      hz_rest, hIz_ae] with t ht1 ht2 ht3
    change (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 2
      (brokenCell hx i (brokenHsOfGlobal hx 4 z)).1 -
      wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 2 (brokenCell hx i Iz.1).1) t = _
    rw [ht1, Pi.sub_apply, ht2, ht3]
  have hnorm_pair : ‖η.1‖ ^ 2 =
      (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 2 (brokenCell hx i e_z).1 t *
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i η).1 t) +
      (∑ n : Fin (N + 1), nodeAvg hx 3 n e_z * nodeJump hx 0 n η) -
      (∑ n : Fin (N + 1), nodeAvg hx 2 n e_z * nodeJump hx 1 n η) := by
    have hsub0 : ‖η.1‖ ^ 2 = ‖η.1‖ ^ 2 - rosenauBilinear hx β σ₀ σ₁ Iz_s.1 η := by
      rw [hgal_Iz, sub_zero]
    rw [hsub0, hnorm_eq, hibp, rosenauBilinear_apply]
    simp only [hIz_j0, hIz_j1, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
    have hvol_sub : (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
          wkpIntervalDeriv a b 4 2 z_wkp t *
            wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i η).1 t) -
        (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i Iz_s.1).1 t *
            wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i η).1 t) =
        ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 2 (brokenCell hx i e_z).1 t *
            wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i η).1 t := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : IntegrableOn (fun t ↦ wkpIntervalDeriv a b 4 2 z_wkp t *
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i η).1 t)
          (Ioo (x i.castSucc) (x i.succ)) volume :=
        ((Lp.memLp (wkpIntervalDeriv a b 4 2 z_wkp)).mono_measure
          (Measure.restrict_mono (cell_subset_Ioo hx i) le_rfl)).integrable_mul (Lp.memLp _)
      have h2 : IntegrableOn (fun t ↦
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i Iz_s.1).1 t *
            wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i η).1 t)
          (Ioo (x i.castSucc) (x i.succ)) volume :=
        (Lp.memLp _).integrable_mul (Lp.memLp _)
      rw [← integral_sub h1 h2]
      refine integral_congr_ae ?_
      filter_upwards [hcell_ez2 i] with t ht
      rw [ht]; ring
    have hs3_sub : (∑ n : Fin (N + 1),
          wkpIntervalTrace hab 4 3 z_wkp ⟨x n, hx.isIntervalSubdivision.mem_Icc n⟩ *
            nodeJump hx 0 n η) -
        (∑ n : Fin (N + 1), nodeAvg hx 3 n Iz_s.1 * nodeJump hx 0 n η) =
        ∑ n : Fin (N + 1), nodeAvg hx 3 n e_z * nodeJump hx 0 n η := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← nodeAvg_wkp4_eq_trace hx z_wkp z rfl (by omega) n, hIz_avg 3 (by omega) n]
      have ha : nodeAvg hx 3 n e_z =
          nodeAvg hx 3 n (brokenHsOfGlobal hx 4 z) - nodeAvg hx 3 n Iz.1 := map_sub _ _ _
      rw [ha]; ring
    have hs2_sub : (∑ n : Fin (N + 1),
          wkpIntervalTrace hab 4 2 z_wkp ⟨x n, hx.isIntervalSubdivision.mem_Icc n⟩ *
            nodeJump hx 1 n η) -
        (∑ n : Fin (N + 1), nodeAvg hx 2 n Iz_s.1 * nodeJump hx 1 n η) =
        ∑ n : Fin (N + 1), nodeAvg hx 2 n e_z * nodeJump hx 1 n η := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← nodeAvg_wkp4_eq_trace hx z_wkp z rfl (by omega) n, hIz_avg 2 (by omega) n]
      have ha : nodeAvg hx 2 n e_z =
          nodeAvg hx 2 n (brokenHsOfGlobal hx 4 z) - nodeAvg hx 2 n Iz.1 := map_sub _ _ _
      rw [ha]; ring
    linarith [hvol_sub, hs3_sub, hs2_sub]
  have hpair_sq := broken_three_term_pairing_sq_le hx hγ hβ hσ₀ hσ₁ e_z η hIz0 hIz1
  rw [← hnorm_pair] at hpair_sq
  have hznorm_sq : intervalHsNormSq z ≤ C_ell ^ 2 * ‖η.1‖ ^ 2 := by
    rw [intervalHsNormSq_def]
    have hf4 : Int.fract (4 : ℝ) = 0 := by norm_num
    simp only [hf4, ↓reduceIte, add_zero]
    rw [show ‖z.1‖ = ‖z_wkp‖ from norm_wkp_cast_eq hfl4.symm z_wkp]
    exact (pow_le_pow_left₀ (norm_nonneg z_wkp) hznorm 2).trans_eq (mul_pow _ _ 2)
  have hMz_bd : dgBiharmonicNormSq hx σ₀ σ₁ e_z +
      ∑ n : Fin (N + 1), ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n e_z) ^ 2 +
        nodeLengthScale hx n * (nodeAvg hx 2 n e_z) ^ 2) ≤
      C_int4 * (meshSize hx) ^ (4 : ℝ) * (C_ell ^ 2 * ‖η.1‖ ^ 2) := by
    have h4eq : 2 * (min ((k : ℝ) + 1) (4 : ℝ) - 2) = (4 : ℝ) := by rw [hμ4_eq]; norm_num
    rw [h4eq] at he_z_bound
    exact he_z_bound.trans (mul_le_mul_of_nonneg_left hznorm_sq
      (mul_nonneg hCint4_pos.le (Real.rpow_nonneg hh.le _)))
  have hEη_nn := rosenauEnergyNormSq_nonneg hx β hσ₀.le hσ₁.le η
  have h1 : (‖η.1‖ ^ 2) ^ 2 ≤
      (C_b * C_int4 * C_ell ^ 2 * (meshSize hx) ^ (4 : ℝ) *
        rosenauEnergyNormSq hx β σ₀ σ₁ η) * ‖η.1‖ ^ 2 :=
    (hpair_sq.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hMz_bd (by positivity)) hEη_nn)).trans_eq (by ring)
  have hdiv : ‖η.1‖ ^ 2 ≤
      C_b * C_int4 * C_ell ^ 2 * (meshSize hx) ^ (4 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ η := by
    rw [sq] at h1
    exact le_of_mul_le_mul_right h1 (sq_pos_of_pos hη_pos)
  have hmul := hdiv.trans (mul_le_mul_of_nonneg_left hη_en
    (mul_nonneg (by positivity) (Real.rpow_nonneg hh.le _)))
  have hexp : (meshSize hx) ^ (4 : ℝ) * (meshSize hx) ^ (2 * (μ - 2)) =
      (meshSize hx) ^ (2 * μ) := by
    rw [← Real.rpow_add hh]; congr 1; ring
  exact hmul.trans_eq (by
    calc C_b * C_int4 * C_ell ^ 2 * (meshSize hx) ^ (4 : ℝ) *
          (C_en * (meshSize hx) ^ (2 * (μ - 2)) * intervalHsNormSq u)
        = C_b * C_int4 * C_ell ^ 2 * C_en *
            ((meshSize hx) ^ (4 : ℝ) * (meshSize hx) ^ (2 * (μ - 2))) * intervalHsNormSq u := by
          ring
      _ = C_b * C_int4 * C_ell ^ 2 * C_en * (meshSize hx) ^ (2 * μ) * intervalHsNormSq u := by
          rw [hexp])

/-! ### 2. Broken `H¹` Seminorm Projection Error Estimate -/

/-- **Broken `H¹` seminorm error bound for the Wheeler projection** (`O(h^{μ - 1})`):
splitting `η = (u - Iu) + (Iu - wheelerProj u)` and applying the polynomial `H¹ → L²` inverse
inequality to `Iu - wheelerProj u ∈ BrokenHsPolySpace hx s k` yields
`∑_i ∫_{I_i} (η')² ≤ C * h^{2(μ - 1)} * ‖u‖_{H^s(a, b)}²`. -/
theorem exists_wheeler_H1_error_le {a b γ β σ₀ σ₁ : ℝ} {k : ℕ} (hk : 3 ≤ k)
    {s : ℝ} (hs : 7 / 2 < s) (hγ_pos : 0 < γ) (hβ : 3 ≤ β) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    let μ := min ((k : ℝ) + 1) s
    ∃ C > 0, ∀ {N : ℕ} [NeZero N] {x : Fin (N + 1) → ℝ}
      (hx : Order.IsStrictIntervalSubdivision x a b), IsQuasiUniform hx γ →
      (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
        (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
          rosenauBilinear hx β σ₀ σ₁ v.1 v.1) →
      ∀ (u : IntervalHs a b s), IsClamped (hx.lt_of_pos (NeZero.pos N)) u →
        (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1
            (brokenCell hx i
              (brokenHsOfGlobal hx s u - (wheelerProj hx β hσ₀ hσ₁ hs k hcoerc u).1)).1 t) ^ 2) ≤
          C * (meshSize hx) ^ (2 * (μ - 1)) * intervalHsNormSq u := by
  intro μ
  obtain ⟨C_L2, hCL2_pos, hL2⟩ :=
    exists_wheeler_L2_error_le (a := a) (b := b) hk hs hγ_pos hβ hσ₀ hσ₁
  obtain ⟨C_loc, hCloc_pos, happrox⟩ := exists_hermiteTaylorPoly_approx hk hs
  obtain ⟨C_inv, hCinv_pos, hinv1⟩ := exists_setIntegral_Ioo_iteratedDeriv_poly_sq_le k 1
  set C := 2 * C_loc + 4 * C_inv * γ ^ 2 * (C_loc + C_L2)
  refine ⟨C, by positivity, fun {N} _ {x} hx hγ hcoerc u hu_cl ↦ ?_⟩
  have hs0 : 0 ≤ s := by linarith
  have hh := meshSize_pos hx
  have hμ_ge : 2 ≤ μ := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact le_min (by linarith) (by linarith)
  set η : BrokenHs hx s := brokenHsOfGlobal hx s u - (wheelerProj hx β hσ₀ hσ₁ hs k hcoerc u).1
  have hη_L2 := hL2 hx hγ hcoerc u hu_cl
  have hcell_poly : ∀ i : Fin N, ∃ P ∈ Polynomial.degreeLE ℝ k,
      (∀ j ≤ 3, ∫ t in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ j
          (brokenCell hx i (brokenHsOfGlobal hx s u)).1 t -
          (Polynomial.derivative^[j] P).eval t) ^ 2 ≤
        C_loc * (cellWidth hx i) ^ (2 * (μ - (j : ℝ))) *
          intervalHsNormSq (brokenCell hx i (brokenHsOfGlobal hx s u))) := fun i ↦ by
    obtain ⟨P, hP_deg, _, _, _, _, hL2_j, _⟩ :=
      happrox (hx.apply_castSucc_lt_succ i) (brokenCell hx i (brokenHsOfGlobal hx s u))
    exact ⟨P, hP_deg, hL2_j⟩
  choose P hP_deg hP_L2 using hcell_poly
  let P_tup : Fin N → Polynomial.degreeLE ℝ k := fun i ↦ ⟨P i, hP_deg i⟩
  let Iu := brokenPolyOfTuple hx s k P_tup
  set ρ : BrokenHs hx s := brokenHsOfGlobal hx s u - Iu.1
  set ξ : BrokenHsPolySpace hx s k := wheelerProj hx β hσ₀ hσ₁ hs k hcoerc u - Iu
  have hη_eq : η = ρ - ξ.1 := by dsimp [η, ρ, ξ]; abel
  have hρ_cell : ∀ (j : ℕ) (_ : j ≤ 1),
      (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ j (brokenCell hx i ρ).1 t) ^ 2) ≤
      C_loc * (meshSize hx) ^ (2 * (μ - (j : ℝ))) * intervalHsNormSq u := by
    intro j hj
    have hj_s : (j : ℝ) + 1 / 2 < s := by
      have : (j : ℝ) ≤ 1 := by exact_mod_cast hj
      linarith
    have hsum_cells : ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ j (brokenCell hx i ρ).1 t) ^ 2 ≤
        C_loc * (meshSize hx) ^ (2 * (μ - (j : ℝ))) *
          ∑ i : Fin N, intervalHsNormSq (brokenCell hx i (brokenHsOfGlobal hx s u)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hae : (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ j (brokenCell hx i ρ).1 :
          ℝ → ℝ) =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))]
          fun t ↦ wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ j
            (brokenCell hx i (brokenHsOfGlobal hx s u)).1 t -
            (Polynomial.derivative^[j] (P i)).eval t := by
        dsimp [ρ]; rw [map_sub, Submodule.coe_sub, map_sub]
        filter_upwards [Lp.coeFn_sub
            (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ j
              (brokenCell hx i (brokenHsOfGlobal hx s u)).1)
            (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ j (brokenCell hx i Iu.1).1),
          wkpIntervalDeriv_brokenPolyOfTuple_ae_eq hx hs0 hj_s P_tup i] with t ht1 ht2
        change (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ j
          (brokenCell hx i (brokenHsOfGlobal hx s u)).1 -
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ j (brokenCell hx i Iu.1).1) t = _
        rw [ht1, Pi.sub_apply, ht2]
      have hint_eq : ∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ j (brokenCell hx i ρ).1 t) ^ 2 =
          ∫ t in Ioo (x i.castSucc) (x i.succ),
            (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ j
              (brokenCell hx i (brokenHsOfGlobal hx s u)).1 t -
              (Polynomial.derivative^[j] (P i)).eval t) ^ 2 :=
        integral_congr_ae (hae.mono fun t ht ↦ congrArg (· ^ 2) ht)
      rw [hint_eq]
      refine (hP_L2 i j (by omega)).trans ?_
      have hj_le1 : (j : ℝ) ≤ 1 := by exact_mod_cast hj
      have hcw_le : (cellWidth hx i) ^ (2 * (μ - (j : ℝ))) ≤
          (meshSize hx) ^ (2 * (μ - (j : ℝ))) :=
        Real.rpow_le_rpow (cellWidth_pos hx i).le (cellWidth_le_meshSize hx i) (by linarith)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcw_le hCloc_pos.le)
        (intervalHsNormSq_nonneg _)
    exact hsum_cells.trans (mul_le_mul_of_nonneg_left
      (sum_intervalHsNormSq_brokenCell_le hx (by linarith) u)
      (mul_nonneg hCloc_pos.le (Real.rpow_nonneg hh.le _)))
  have hρ0_bd : ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
      (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 0 (brokenCell hx i ρ).1 t) ^ 2 ≤
      C_loc * (meshSize hx) ^ (2 * μ) * intervalHsNormSq u := by
    simpa using hρ_cell 0 (by omega)
  have hρ1_bd : ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
      (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i ρ).1 t) ^ 2 ≤
      C_loc * (meshSize hx) ^ (2 * (μ - 1)) * intervalHsNormSq u := by
    simpa using hρ_cell 1 le_rfl
  obtain ⟨Q, hQ⟩ := brokenPolyOfTuple_surjective hx s k ξ
  have hξ_H1 : ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
      (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i ξ.1).1 t) ^ 2 ≤
      C_inv * γ ^ 2 * (meshSize hx)⁻¹ ^ 2 * ‖ξ.1.1‖ ^ 2 := by
    have hcell_inv : ∀ i : Fin N,
        ∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i ξ.1).1 t) ^ 2 ≤
        C_inv * γ ^ 2 * (meshSize hx)⁻¹ ^ 2 *
          ∫ t in Ioo (x i.castSucc) (x i.succ), (ξ.1.1 t) ^ 2 := by
      intro i
      rw [← hQ]
      have hae1 := wkpIntervalDeriv_brokenPolyOfTuple_ae_eq hx hs0 (j := 1)
        (by norm_num; linarith) Q i
      have hae0 : (fun t ↦ (Q i).1.eval t) =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))]
          (brokenPolyOfTuple hx s k Q).1.1 := by
        have h0 := wkpIntervalDeriv_brokenPolyOfTuple_ae_eq hx hs0 (j := 0)
          (by norm_num; linarith) Q i
        rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply] at h0
        exact h0.symm.trans (brokenCell_value_ae_eq hx i (brokenPolyOfTuple hx s k Q).1)
      have hL : ∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1
            (brokenCell hx i (brokenPolyOfTuple hx s k Q).1).1 t) ^ 2 =
          ∫ t in Ioo (x i.castSucc) (x i.succ),
            ((Polynomial.derivative^[1] (Q i).1).eval t) ^ 2 :=
        integral_congr_ae (hae1.mono fun t ht ↦ congrArg (· ^ 2) ht)
      have hR : ∫ t in Ioo (x i.castSucc) (x i.succ), ((Q i).1.eval t) ^ 2 =
          ∫ t in Ioo (x i.castSucc) (x i.succ), ((brokenPolyOfTuple hx s k Q).1.1 t) ^ 2 :=
        integral_congr_ae (hae0.mono fun t ht ↦ congrArg (· ^ 2) ht)
      rw [hL, ← hR]
      have h1 := hinv1 (hx.apply_castSucc_lt_succ i) (Q i).1 (Q i).2
      have hinv_le : (x i.succ - x i.castSucc)⁻¹ ≤ γ * (meshSize hx)⁻¹ := by
        have hcw := cellWidth_pos hx i
        rw [← cellWidth_def hx i, inv_le_iff_one_le_mul₀ hcw]
        calc (1 : ℝ) = meshSize hx * (meshSize hx)⁻¹ := (mul_inv_cancel₀ hh.ne').symm
          _ ≤ (γ * cellWidth hx i) * (meshSize hx)⁻¹ :=
              mul_le_mul_of_nonneg_right (((isQuasiUniform_iff hx γ).mp hγ).2 i)
                (inv_nonneg.mpr hh.le)
          _ = γ * (meshSize hx)⁻¹ * cellWidth hx i := by ring
      have hsq_inv : (x i.succ - x i.castSucc)⁻¹ ^ (2 * 1) ≤ γ ^ 2 * (meshSize hx)⁻¹ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀
          (inv_nonneg.mpr (sub_pos.mpr (hx.apply_castSucc_lt_succ i)).le) hinv_le 2
      exact h1.trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hsq_inv hCinv_pos.le).trans_eq (by ring))
        (integral_nonneg fun _ ↦ sq_nonneg _))
    calc ∑ i : Fin N, _ ≤ ∑ i : Fin N, C_inv * γ ^ 2 * (meshSize hx)⁻¹ ^ 2 *
            ∫ t in Ioo (x i.castSucc) (x i.succ), (ξ.1.1 t) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcell_inv i
      _ = C_inv * γ ^ 2 * (meshSize hx)⁻¹ ^ 2 *
            ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ), (ξ.1.1 t) ^ 2 :=
          (Finset.mul_sum ..).symm
      _ ≤ C_inv * γ ^ 2 * (meshSize hx)⁻¹ ^ 2 * ‖ξ.1.1‖ ^ 2 := by
          gcongr
          rw [← Lp.integral_norm_sq_eq_norm_sq ξ.1.1]
          have heq_n : (∫ t in Ioo a b, ‖ξ.1.1 t‖ ^ 2) = ∫ t in Ioo a b, (ξ.1.1 t) ^ 2 :=
            integral_congr_ae (ae_of_all _ fun t ↦ by simp [Real.norm_eq_abs])
          rw [heq_n]
          exact sum_setIntegral_Ioo_subdivision_le hx (fun _ ↦ sq_nonneg _)
            (Lp.memLp ξ.1.1).integrable_sq
  have hρ_L2 : ‖ρ.1‖ ^ 2 ≤ C_loc * (meshSize hx) ^ (2 * μ) * intervalHsNormSq u := by
    have hnorm_eq : ‖ρ.1‖ ^ 2 = ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 0 (brokenCell hx i ρ).1 t) ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq ρ.1]
      have hint : IntegrableOn (fun t ↦ ‖ρ.1 t‖ ^ 2) (Ioo a b) volume :=
        (Lp.memLp ρ.1).integrable_sq.congr (ae_of_all _ fun t ↦ by simp [Real.norm_eq_abs])
      rw [← setIntegral_congr_set (iUnion_cells_ae_eq_Ioo hx),
        ← sum_setIntegral_Ioo_eq_biUnion hx hint]
      refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
      filter_upwards [brokenCell_value_ae_eq hx i ρ] with t ht
      rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply, ht]; simp [Real.norm_eq_abs]
    rw [hnorm_eq]; exact hρ0_bd
  have hξ_L2 : ‖ξ.1.1‖ ^ 2 ≤ 2 * (C_loc + C_L2) * (meshSize hx) ^ (2 * μ) * intervalHsNormSq u := by
    have hξ_diff : ξ.1.1 = ρ.1 - η.1 := by
      have : ξ.1 = ρ - η := by rw [hη_eq]; abel
      rw [this]; rfl
    have htri : ‖ξ.1.1‖ ^ 2 ≤ 2 * ‖ρ.1‖ ^ 2 + 2 * ‖η.1‖ ^ 2 := by
      rw [hξ_diff]
      have h1 : ‖ρ.1 - η.1‖ ≤ ‖ρ.1‖ + ‖η.1‖ := norm_sub_le _ _
      nlinarith [norm_nonneg (ρ.1 - η.1), norm_nonneg ρ.1, norm_nonneg η.1,
        sq_nonneg (‖ρ.1‖ - ‖η.1‖)]
    linarith [hρ_L2, hη_L2]
  have hξ_H1_bd : ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
      (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i ξ.1).1 t) ^ 2 ≤
      2 * C_inv * γ ^ 2 * (C_loc + C_L2) * (meshSize hx) ^ (2 * (μ - 1)) * intervalHsNormSq u := by
    have h1 := hξ_H1.trans (mul_le_mul_of_nonneg_left hξ_L2 (by positivity))
    have hexp : (meshSize hx)⁻¹ ^ 2 * (meshSize hx) ^ (2 * μ) =
        (meshSize hx) ^ (2 * (μ - 1)) := by
      rw [← Real.rpow_neg_one (meshSize hx), ← Real.rpow_natCast ((meshSize hx) ^ (-1 : ℝ)) 2,
        ← Real.rpow_mul hh.le, ← Real.rpow_add hh]
      congr 1; push_cast; ring
    refine h1.trans_eq ?_
    calc C_inv * γ ^ 2 * (meshSize hx)⁻¹ ^ 2 *
          (2 * (C_loc + C_L2) * (meshSize hx) ^ (2 * μ) * intervalHsNormSq u)
        = 2 * C_inv * γ ^ 2 * (C_loc + C_L2) *
            ((meshSize hx)⁻¹ ^ 2 * (meshSize hx) ^ (2 * μ)) * intervalHsNormSq u := by ring
      _ = _ := by rw [hexp]
  have hη_H1_split : (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
      (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i η).1 t) ^ 2) ≤
      2 * (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i ρ).1 t) ^ 2) +
      2 * (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i ξ.1).1 t) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    set dρ := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i ρ).1
    set dξ := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i ξ.1).1
    have hae : (fun t ↦ (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1
        (brokenCell hx i η).1 t) ^ 2) =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))]
        fun t ↦ (dρ t - dξ t) ^ 2 := by
      rw [hη_eq, map_sub, Submodule.coe_sub, map_sub]
      filter_upwards [Lp.coeFn_sub dρ dξ] with t ht
      change ((dρ - dξ : Lp ℝ 2 _) t) ^ 2 = (dρ t - dξ t) ^ 2
      rw [ht, Pi.sub_apply]
    rw [integral_congr_ae hae, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((Lp.memLp dρ).integrable_sq.const_mul 2)
        ((Lp.memLp dξ).integrable_sq.const_mul 2)]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      (((Lp.memLp dρ).integrable_sq.const_mul 2).add ((Lp.memLp dξ).integrable_sq.const_mul 2))
      (ae_of_all _ fun t ↦ by nlinarith [sq_nonneg (dρ t + dξ t)])
  have hC_eq : 2 * (C_loc * (meshSize hx) ^ (2 * (μ - 1)) * intervalHsNormSq u) +
      2 * (2 * C_inv * γ ^ 2 * (C_loc + C_L2) * (meshSize hx) ^ (2 * (μ - 1)) *
        intervalHsNormSq u) =
      C * (meshSize hx) ^ (2 * (μ - 1)) * intervalHsNormSq u := by dsimp [C]; ring
  linarith [hη_H1_split, hρ1_bd, hξ_H1_bd, hC_eq]

end Papers.arxiv_1911_12795

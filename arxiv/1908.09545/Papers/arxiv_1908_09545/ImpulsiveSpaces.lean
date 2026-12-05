module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pallavi U. Shikhare, Kishor D. Kucche, and J. Vanterler da C. Sousa, "On the Nonlinear Impulsive
Volterra-Fredholm Integrodifferential Equations", arXiv:1908.09545 (staged 2019-08-26 source),
https://arxiv.org/abs/1908.09545. Original paper copyright (c) 2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated, formalized, and repaired where noted in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1908_09545.PicardAndImpulsiveCont

/-!
# Piecewise Continuous Banach Spaces and Bielecki Norms for Impulsive Equations

Foundational functional-analytic spaces for Section 3 of Pallavi U. Shikhare, Kishor D. Kucche,
and J. Vanterler da C. Sousa, *On the Nonlinear Impulsive Volterra–Fredholm Integrodifferential
Equations* (`main.tex`, lines 180–215):

1. **Chebyshev piecewise continuous Banach space** (`ImpulsivePC`): the Banach space of functions
   `ℝ → X` that are impulsive piecewise continuous on `[0, b]` with prescribed jump times
   `τ : Fin n → ℝ` (normalized to `0` outside `[0, b]`), equipped with the Chebyshev norm
   `‖w‖ = sSup ((fun t ↦ ‖w t‖) '' Set.Icc 0 b)`, including completeness whenever `X` is complete.
2. **Bielecki-weighted piecewise continuous Banach space** (`ImpulsivePB`): the Banach space on
   the same underlying functions equipped with the Bielecki norm
   `‖w‖ = sSup ((fun t ↦ Real.exp (-γ * t) * ‖w t‖) '' Set.Icc 0 b)`, equivalence estimates with
   `ImpulsivePC`, completeness, and the closed nonempty affine initial-value slice
   `impulsiveInitialSlice`.

## Main declarations

- `Papers.arxiv_1908_09545.ImpulsivePC`, `ImpulsivePC.ext_Icc`, `ImpulsivePC.constOnIcc`,
  `ImpulsivePC.norm_def`, `ImpulsivePC.norm_apply_le_norm`, `ImpulsivePC.norm_le_of_forall`,
  `ImpulsivePC.norm_sub_apply_le_dist`, `ImpulsivePC.instCompleteSpace`
- `Papers.arxiv_1908_09545.ImpulsivePB`, `ImpulsivePB.bieleckiNorm_def`,
  `ImpulsivePB.exp_neg_mul_norm_apply_le_norm`, `ImpulsivePB.norm_apply_le_exp_mul_norm`,
  `ImpulsivePB.norm_le_of_forall_exp_mul`, `ImpulsivePB.exp_neg_abs_mul_norm_toPC_le`,
  `ImpulsivePB.norm_le_exp_abs_mul_norm_toPC`, `ImpulsivePB.exp_neg_mul_norm_toPC_le`,
  `ImpulsivePB.norm_le_norm_toPC`, `ImpulsivePB.instCompleteSpace`,
  `Papers.arxiv_1908_09545.impulsiveInitialSlice`, `isClosed_impulsiveInitialSlice`,
  `isComplete_impulsiveInitialSlice`, `nonempty_impulsiveInitialSlice`

## Source correspondence

- Section 3 (`\Theta`, `\Theta_{\mathcal{PC}}`, `\Theta_{\mathcal{PB}}`): `ImpulsivePC`,
  `ImpulsivePB`, and `impulsiveInitialSlice`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1908_09545

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

/-! ### 1. Chebyshev piecewise continuous Banach space `ImpulsivePC` -/

/-- Functions `ℝ → X` that are impulsive piecewise continuous on `[0, b]` with jump times
`Set.range τ`, canonically extended by `0` outside `[0, b]`. -/
structure ImpulsivePC (b : ℝ) {n : ℕ} (τ : Fin n → ℝ) (X : Type*)
    [NormedAddCommGroup X] where
  /-- The underlying function `ℝ → X`. -/
  toFun : ℝ → X
  /-- Impulsive piecewise continuity on `[0, b]` with impulse times `Set.range τ`. -/
  isImpulsiveContOn' : IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ) toFun
  /-- Canonical zero extension outside `[0, b]`. -/
  eq_zero_of_notMem' : ∀ t ∉ Set.Icc 0 b, toFun t = 0

namespace ImpulsivePC

section Basic

variable {b : ℝ} {n : ℕ} {τ : Fin n → ℝ} {X : Type*} [NormedAddCommGroup X]

/-- Function coercion for `ImpulsivePC`. -/
instance instFunLike : FunLike (ImpulsivePC b τ X) ℝ X where
  coe := toFun
  coe_injective := by
    rintro ⟨f, _, _⟩ ⟨g, _, _⟩ h
    congr

@[simp]
theorem coe_mk (f : ℝ → X) (hf : IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ) f)
    (h0 : ∀ t ∉ Set.Icc 0 b, f t = 0) :
    ⇑(⟨f, hf, h0⟩ : ImpulsivePC b τ X) = f :=
  rfl

/-- Extensionality for `ImpulsivePC` via pointwise equality on `ℝ`. -/
@[ext]
theorem ext {w v : ImpulsivePC b τ X} (h : ∀ t : ℝ, w t = v t) : w = v :=
  DFunLike.ext w v h

/-- Impulsive piecewise continuity of `w : ImpulsivePC b τ X` on `[0, b]`. -/
theorem isImpulsiveContOn (w : ImpulsivePC b τ X) :
    IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ) w :=
  w.isImpulsiveContOn'

/-- Outside `[0, b]`, every `w : ImpulsivePC b τ X` vanishes. -/
theorem eq_zero_of_notMem (w : ImpulsivePC b τ X) {t : ℝ} (ht : t ∉ Set.Icc 0 b) : w t = 0 :=
  w.eq_zero_of_notMem' t ht

/-- Extensionality for `ImpulsivePC` via agreement on `[0, b]`. -/
theorem ext_Icc {w v : ImpulsivePC b τ X} (h : Set.EqOn w v (Set.Icc 0 b)) : w = v := by
  ext t
  by_cases ht : t ∈ Set.Icc 0 b
  · exact h ht
  · rw [w.eq_zero_of_notMem ht, v.eq_zero_of_notMem ht]

/-- Every `w : ImpulsivePC b τ X` is Bochner integrable on `[0, b]`. -/
theorem integrableOn_Icc (w : ImpulsivePC b τ X) : IntegrableOn w (Set.Icc 0 b) :=
  w.isImpulsiveContOn.integrableOn_Icc ((Set.countable_range τ).mono Set.inter_subset_left)

/-- Every `w : ImpulsivePC b τ X` is norm-bounded on `[0, b]`. -/
theorem exists_bound_norm_Icc (w : ImpulsivePC b τ X) :
    ∃ C : ℝ, ∀ t ∈ Set.Icc 0 b, ‖w t‖ ≤ C :=
  w.isImpulsiveContOn.exists_bound_norm_Icc

end Basic

/-- The constant-on-`[0, b]` function in `ImpulsivePC b τ X` taking value `x₀` on `[0, b]`. -/
@[expose] def constOnIcc (b : ℝ) {n : ℕ} (τ : Fin n → ℝ) {X : Type*} [NormedAddCommGroup X]
    (x₀ : X) : ImpulsivePC b τ X where
  toFun := fun t ↦ if t ∈ Set.Icc 0 b then x₀ else 0
  isImpulsiveContOn' :=
    (IsImpulsiveContOn.of_continuousOn
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ x₀) (Set.Icc 0 b))).congr
      fun _ ht ↦ ite_eq_left ht
  eq_zero_of_notMem' := fun _ ht ↦ ite_eq_right ht

@[simp]
theorem constOnIcc_apply (b : ℝ) {n : ℕ} (τ : Fin n → ℝ) {X : Type*} [NormedAddCommGroup X]
    (x₀ : X) (t : ℝ) : constOnIcc b τ x₀ t = if t ∈ Set.Icc 0 b then x₀ else 0 :=
  rfl

/-- Evaluation of `constOnIcc b τ x₀` at a point of `[0, b]`. -/
theorem constOnIcc_apply_of_mem (b : ℝ) {n : ℕ} (τ : Fin n → ℝ) {X : Type*} [NormedAddCommGroup X]
    (x₀ : X) {t : ℝ} (ht : t ∈ Set.Icc 0 b) : constOnIcc b τ x₀ t = x₀ :=
  ite_eq_left ht

section Algebraic

variable {b : ℝ} {n : ℕ} {τ : Fin n → ℝ} {X : Type*} [NormedAddCommGroup X]

/-- Zero element of `ImpulsivePC b τ X`. -/
instance instZero : Zero (ImpulsivePC b τ X) where
  zero :=
    { toFun := 0
      isImpulsiveContOn' := IsImpulsiveContOn.of_continuousOn continuousOn_const
      eq_zero_of_notMem' := fun _ _ ↦ rfl }

/-- Inhabited instance on `ImpulsivePC b τ X` via `0`. -/
instance instInhabited : Inhabited (ImpulsivePC b τ X) := ⟨0⟩

/-- Pointwise addition on `ImpulsivePC b τ X`. -/
instance instAdd : Add (ImpulsivePC b τ X) where
  add w v :=
    { toFun := w + v
      isImpulsiveContOn' := w.isImpulsiveContOn.add v.isImpulsiveContOn
      eq_zero_of_notMem' := fun t ht ↦ by
        simp [w.eq_zero_of_notMem ht, v.eq_zero_of_notMem ht] }

/-- Pointwise negation on `ImpulsivePC b τ X`. -/
instance instNeg : Neg (ImpulsivePC b τ X) where
  neg w :=
    { toFun := -w
      isImpulsiveContOn' := w.isImpulsiveContOn.neg
      eq_zero_of_notMem' := fun t ht ↦ by simp [w.eq_zero_of_notMem ht] }

/-- Pointwise subtraction on `ImpulsivePC b τ X`. -/
instance instSub : Sub (ImpulsivePC b τ X) where
  sub w v :=
    { toFun := w - v
      isImpulsiveContOn' := w.isImpulsiveContOn.sub v.isImpulsiveContOn
      eq_zero_of_notMem' := fun t ht ↦ by
        simp [w.eq_zero_of_notMem ht, v.eq_zero_of_notMem ht] }

/-- `AddCommGroup` structure on `ImpulsivePC b τ X`. -/
instance instAddCommGroup : AddCommGroup (ImpulsivePC b τ X) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc w v u := by ext t; exact add_assoc (w t) (v t) (u t)
  zero_add w := by ext t; exact zero_add (w t)
  add_zero w := by ext t; exact add_zero (w t)
  neg_add_cancel w := by ext t; exact neg_add_cancel (w t)
  add_comm w v := by ext t; exact add_comm (w t) (v t)
  sub_eq_add_neg w v := by ext t; exact sub_eq_add_neg (w t) (v t)

@[simp]
theorem coe_zero : ⇑(0 : ImpulsivePC b τ X) = 0 :=
  rfl

@[simp]
theorem zero_apply (t : ℝ) : (0 : ImpulsivePC b τ X) t = 0 :=
  rfl

@[simp]
theorem coe_add (w v : ImpulsivePC b τ X) : ⇑(w + v) = w + v :=
  rfl

@[simp]
theorem add_apply (w v : ImpulsivePC b τ X) (t : ℝ) : (w + v) t = w t + v t :=
  rfl

@[simp]
theorem coe_neg (w : ImpulsivePC b τ X) : ⇑(-w) = -w :=
  rfl

@[simp]
theorem neg_apply (w : ImpulsivePC b τ X) (t : ℝ) : (-w) t = -w t :=
  rfl

@[simp]
theorem coe_sub (w v : ImpulsivePC b τ X) : ⇑(w - v) = w - v :=
  rfl

@[simp]
theorem sub_apply (w v : ImpulsivePC b τ X) (t : ℝ) : (w - v) t = w t - v t :=
  rfl

/-- Pointwise real scalar multiplication on `ImpulsivePC b τ X`. -/
instance instSMulReal [NormedSpace ℝ X] : SMul ℝ (ImpulsivePC b τ X) where
  smul c w :=
    { toFun := fun t ↦ c • w t
      isImpulsiveContOn' := w.isImpulsiveContOn.const_smul c
      eq_zero_of_notMem' := fun t ht ↦ by simp [w.eq_zero_of_notMem ht] }

@[simp]
theorem smul_apply [NormedSpace ℝ X] (c : ℝ) (w : ImpulsivePC b τ X) (t : ℝ) :
    (c • w) t = c • w t :=
  rfl

/-- Real vector space structure on `ImpulsivePC b τ X`. -/
instance instModuleReal [NormedSpace ℝ X] : Module ℝ (ImpulsivePC b τ X) where
  one_smul w := by ext t; exact one_smul ℝ (w t)
  mul_smul c d w := by ext t; exact mul_smul c d (w t)
  smul_zero c := by ext t; exact smul_zero c
  smul_add c w v := by ext t; exact smul_add c (w t) (v t)
  add_smul c d w := by ext t; exact add_smul c d (w t)
  zero_smul w := by ext t; exact zero_smul ℝ (w t)

end Algebraic

section Normed

variable {b : ℝ} {n : ℕ} {τ : Fin n → ℝ} {X : Type*} [NormedAddCommGroup X]

private lemma chebyshevNorm_bddAbove (w : ImpulsivePC b τ X) :
    BddAbove ((fun t ↦ ‖w t‖) '' Set.Icc 0 b) := by
  obtain ⟨C, hC⟩ := w.exists_bound_norm_Icc
  exact ⟨C, by rintro _ ⟨t, ht, rfl⟩; exact hC t ht⟩

/-- Chebyshev normed abelian group structure on `ImpulsivePC b τ X`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (ImpulsivePC b τ X) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun w ↦ sSup ((fun t ↦ ‖w t‖) '' Set.Icc 0 b)
      map_zero' := by
        by_cases hb : (0 : ℝ) ≤ b
        · refine le_antisymm (csSup_le ⟨0, 0, ⟨le_rfl, hb⟩, by simp⟩ ?_) ?_
          · rintro _ ⟨t, _, rfl⟩; simp
          · exact Real.sSup_nonneg (by rintro _ ⟨t, _, rfl⟩; simp)
        · simp [Set.Icc_eq_empty hb]
      neg' := fun w ↦ by simp
      add_le' := fun w v ↦ by
        obtain ⟨Cw, hCw⟩ := w.exists_bound_norm_Icc
        obtain ⟨Cv, hCv⟩ := v.exists_bound_norm_Icc
        have hbw : BddAbove ((fun t ↦ ‖w t‖) '' Set.Icc 0 b) :=
          ⟨Cw, by rintro _ ⟨t, ht, rfl⟩; exact hCw t ht⟩
        have hbv : BddAbove ((fun t ↦ ‖v t‖) '' Set.Icc 0 b) :=
          ⟨Cv, by rintro _ ⟨t, ht, rfl⟩; exact hCv t ht⟩
        by_cases hb : (0 : ℝ) ≤ b
        · refine csSup_le ⟨‖(w + v) 0‖, 0, ⟨le_rfl, hb⟩, rfl⟩ ?_
          rintro _ ⟨t, ht, rfl⟩
          exact (norm_add_le (w t) (v t)).trans
            (add_le_add (le_csSup hbw ⟨t, ht, rfl⟩) (le_csSup hbv ⟨t, ht, rfl⟩))
        · simp [Set.Icc_eq_empty hb]
      eq_zero_of_map_eq_zero' := fun w hw ↦ by
        obtain ⟨C, hC⟩ := w.exists_bound_norm_Icc
        have hbw : BddAbove ((fun t ↦ ‖w t‖) '' Set.Icc 0 b) :=
          ⟨C, by rintro _ ⟨t, ht, rfl⟩; exact hC t ht⟩
        ext t
        by_cases ht : t ∈ Set.Icc 0 b
        · have hle : ‖w t‖ ≤ 0 := hw ▸ le_csSup hbw ⟨t, ht, rfl⟩
          exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
        · exact w.eq_zero_of_notMem ht }

/-- Definitional formula for the Chebyshev norm on `ImpulsivePC b τ X`. -/
theorem norm_def (w : ImpulsivePC b τ X) :
    ‖w‖ = sSup ((fun t ↦ ‖w t‖) '' Set.Icc 0 b) :=
  rfl

/-- Pointwise norm bound `‖w t‖ ≤ ‖w‖` in `ImpulsivePC b τ X`. -/
theorem norm_apply_le_norm (w : ImpulsivePC b τ X) (t : ℝ) : ‖w t‖ ≤ ‖w‖ := by
  by_cases ht : t ∈ Set.Icc 0 b
  · exact le_csSup (chebyshevNorm_bddAbove w) ⟨t, ht, rfl⟩
  · rw [w.eq_zero_of_notMem ht, norm_zero]
    exact norm_nonneg w

/-- Chebyshev norm upper bound from a nonnegative pointwise bound on `[0, b]`. -/
theorem norm_le_of_forall {w : ImpulsivePC b τ X} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t ∈ Set.Icc 0 b, ‖w t‖ ≤ C) : ‖w‖ ≤ C := by
  by_cases hb : (0 : ℝ) ≤ b
  · refine csSup_le ⟨‖w 0‖, 0, ⟨le_rfl, hb⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht
  · rw [norm_def, Set.Icc_eq_empty hb, Set.image_empty, Real.sSup_empty]
    exact hC

/-- Pointwise distance bound `‖w t - v t‖ ≤ dist w v` in `ImpulsivePC b τ X`. -/
theorem norm_sub_apply_le_dist (w v : ImpulsivePC b τ X) (t : ℝ) :
    ‖w t - v t‖ ≤ dist w v := by
  rw [dist_eq_norm]
  exact (w - v).norm_apply_le_norm t

/-- Real normed space structure on `ImpulsivePC b τ X`. -/
instance instNormedSpace [NormedSpace ℝ X] : NormedSpace ℝ (ImpulsivePC b τ X) where
  norm_smul_le c w := by
    refine norm_le_of_forall (mul_nonneg (norm_nonneg c) (norm_nonneg w)) fun t _ ↦ ?_
    rw [smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (w.norm_apply_le_norm t) (norm_nonneg c)

/-- Completeness of `ImpulsivePC b τ X` whenever `X` is complete. -/
instance instCompleteSpace [CompleteSpace X] : CompleteSpace (ImpulsivePC b τ X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy_pt : ∀ t : ℝ, CauchySeq (fun k ↦ u k t) := fun t ↦ by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    rw [dist_eq_norm]
    exact (norm_sub_apply_le_dist (u m) (u k) t).trans_lt (hN m hm k hk)
  choose g hg using fun t ↦ cauchySeq_tendsto_of_complete (hcauchy_pt t)
  have hg_zero : ∀ t ∉ Set.Icc 0 b, g t = 0 := fun t ht ↦
    tendsto_nhds_unique (hg t) (tendsto_const_nhds.congr fun k ↦ ((u k).eq_zero_of_notMem ht).symm)
  have hbound : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ t : ℝ, dist (u m t) (g t) ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm t ↦ ?_⟩
    have hle : ∀ k ≥ N, dist (u m t) (u k t) ≤ ε / 2 := fun k hk ↦ by
      rw [dist_eq_norm]
      exact (norm_sub_apply_le_dist (u m) (u k) t).trans (hN m hm k hk).le
    have htend : Tendsto (fun k ↦ dist (u m t) (u k t)) atTop (𝓝 (dist (u m t) (g t))) :=
      tendsto_const_nhds.dist (hg t)
    have hle_lim : dist (u m t) (g t) ≤ ε / 2 :=
      le_of_tendsto htend (eventually_atTop.mpr ⟨N, hle⟩)
    linarith
  have hlim_unif : TendstoUniformlyOn (fun k t ↦ u k t) g atTop (Set.Icc 0 b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hbound (ε / 2) (half_pos hε)
    rw [eventually_atTop]
    exact ⟨N, fun m hm t _ ↦ by rw [dist_comm]; exact (hN m hm t).trans_lt (half_lt_self hε)⟩
  have hg_pc : IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ) g :=
    IsImpulsiveContOn.of_tendstoUniformlyOn hlim_unif (fun k ↦ (u k).isImpulsiveContOn)
  let wLim : ImpulsivePC b τ X := ⟨g, hg_pc, hg_zero⟩
  refine ⟨wLim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hbound (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [dist_eq_norm]
  have hnorm_le : ‖u m - wLim‖ ≤ ε / 2 :=
    norm_le_of_forall (half_pos hε).le fun t _ ↦ by
      rw [sub_apply]
      change ‖u m t - g t‖ ≤ ε / 2
      rw [← dist_eq_norm]
      exact hN m hm t
  exact hnorm_le.trans_lt (half_lt_self hε)

end Normed

end ImpulsivePC

/-! ### 2. Bielecki-weighted piecewise continuous Banach space `ImpulsivePB` -/

/-- Bielecki-weighted piecewise continuous Banach space on `[0, b]` with impulse set
`Set.range τ` and exponential weight `γ`. -/
structure ImpulsivePB (b : ℝ) {n : ℕ} (τ : Fin n → ℝ) (γ : ℝ) (X : Type*)
    [NormedAddCommGroup X] where
  /-- The underlying `ImpulsivePC` function. -/
  toPC : ImpulsivePC b τ X

namespace ImpulsivePB

section Basic

variable {b : ℝ} {n : ℕ} {τ : Fin n → ℝ} {γ : ℝ} {X : Type*} [NormedAddCommGroup X]

/-- Function coercion for `ImpulsivePB`. -/
instance instFunLike : FunLike (ImpulsivePB b τ γ X) ℝ X where
  coe w := w.toPC
  coe_injective := by
    rintro ⟨w⟩ ⟨v⟩ h
    congr 1
    exact DFunLike.coe_injective h

@[simp]
theorem toPC_apply (w : ImpulsivePB b τ γ X) (t : ℝ) : w.toPC t = w t :=
  rfl

@[simp]
theorem coe_mk (w : ImpulsivePC b τ X) : ⇑(⟨w⟩ : ImpulsivePB b τ γ X) = w :=
  rfl

/-- Extensionality for `ImpulsivePB` via pointwise equality on `ℝ`. -/
@[ext]
theorem ext {w v : ImpulsivePB b τ γ X} (h : ∀ t : ℝ, w t = v t) : w = v :=
  DFunLike.ext w v h

/-- Extensionality for `ImpulsivePB` via agreement on `[0, b]`. -/
theorem ext_Icc {w v : ImpulsivePB b τ γ X} (h : Set.EqOn w v (Set.Icc 0 b)) : w = v := by
  cases w with | mk wPC =>
  cases v with | mk vPC =>
  congr 1
  exact ImpulsivePC.ext_Icc h

/-- Impulsive piecewise continuity of `w : ImpulsivePB b τ γ X` on `[0, b]`. -/
theorem isImpulsiveContOn (w : ImpulsivePB b τ γ X) :
    IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ) w :=
  w.toPC.isImpulsiveContOn

/-- Outside `[0, b]`, every `w : ImpulsivePB b τ γ X` vanishes. -/
theorem eq_zero_of_notMem (w : ImpulsivePB b τ γ X) {t : ℝ} (ht : t ∉ Set.Icc 0 b) : w t = 0 :=
  w.toPC.eq_zero_of_notMem ht

/-- Every `w : ImpulsivePB b τ γ X` is Bochner integrable on `[0, b]`. -/
theorem integrableOn_Icc (w : ImpulsivePB b τ γ X) : IntegrableOn w (Set.Icc 0 b) :=
  w.toPC.integrableOn_Icc

end Basic

/-- The constant-on-`[0, b]` element of `ImpulsivePB b τ γ X` taking value `x₀` on `[0, b]`. -/
@[expose] def constOnIcc (b : ℝ) {n : ℕ} (τ : Fin n → ℝ) (γ : ℝ) {X : Type*} [NormedAddCommGroup X]
    (x₀ : X) : ImpulsivePB b τ γ X :=
  ⟨ImpulsivePC.constOnIcc b τ x₀⟩

@[simp]
theorem constOnIcc_apply (b : ℝ) {n : ℕ} (τ : Fin n → ℝ) (γ : ℝ) {X : Type*}
    [NormedAddCommGroup X] (x₀ : X) (t : ℝ) :
    constOnIcc b τ γ x₀ t = if t ∈ Set.Icc 0 b then x₀ else 0 :=
  rfl

/-- Evaluation of `ImpulsivePB.constOnIcc` at a point of `[0, b]`. -/
theorem constOnIcc_apply_of_mem (b : ℝ) {n : ℕ} (τ : Fin n → ℝ) (γ : ℝ) {X : Type*}
    [NormedAddCommGroup X] (x₀ : X) {t : ℝ} (ht : t ∈ Set.Icc 0 b) :
    constOnIcc b τ γ x₀ t = x₀ :=
  ite_eq_left ht

section Algebraic

variable {b : ℝ} {n : ℕ} {τ : Fin n → ℝ} {γ : ℝ} {X : Type*} [NormedAddCommGroup X]

/-- Zero element of `ImpulsivePB b τ γ X`. -/
instance instZero : Zero (ImpulsivePB b τ γ X) where
  zero := ⟨0⟩

/-- Inhabited instance on `ImpulsivePB b τ γ X` via `0`. -/
instance instInhabited : Inhabited (ImpulsivePB b τ γ X) := ⟨0⟩

/-- Addition on `ImpulsivePB b τ γ X`. -/
instance instAdd : Add (ImpulsivePB b τ γ X) where
  add w v := ⟨w.toPC + v.toPC⟩

/-- Negation on `ImpulsivePB b τ γ X`. -/
instance instNeg : Neg (ImpulsivePB b τ γ X) where
  neg w := ⟨-w.toPC⟩

/-- Subtraction on `ImpulsivePB b τ γ X`. -/
instance instSub : Sub (ImpulsivePB b τ γ X) where
  sub w v := ⟨w.toPC - v.toPC⟩

/-- `AddCommGroup` structure on `ImpulsivePB b τ γ X`. -/
instance instAddCommGroup : AddCommGroup (ImpulsivePB b τ γ X) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc w v u := by ext t; exact add_assoc (w t) (v t) (u t)
  zero_add w := by ext t; exact zero_add (w t)
  add_zero w := by ext t; exact add_zero (w t)
  neg_add_cancel w := by ext t; exact neg_add_cancel (w t)
  add_comm w v := by ext t; exact add_comm (w t) (v t)
  sub_eq_add_neg w v := by ext t; exact sub_eq_add_neg (w t) (v t)

@[simp]
theorem toPC_zero : (0 : ImpulsivePB b τ γ X).toPC = 0 :=
  rfl

@[simp]
theorem zero_apply (t : ℝ) : (0 : ImpulsivePB b τ γ X) t = 0 :=
  rfl

@[simp]
theorem toPC_add (w v : ImpulsivePB b τ γ X) : (w + v).toPC = w.toPC + v.toPC :=
  rfl

@[simp]
theorem add_apply (w v : ImpulsivePB b τ γ X) (t : ℝ) : (w + v) t = w t + v t :=
  rfl

@[simp]
theorem toPC_neg (w : ImpulsivePB b τ γ X) : (-w).toPC = -w.toPC :=
  rfl

@[simp]
theorem neg_apply (w : ImpulsivePB b τ γ X) (t : ℝ) : (-w) t = -w t :=
  rfl

@[simp]
theorem toPC_sub (w v : ImpulsivePB b τ γ X) : (w - v).toPC = w.toPC - v.toPC :=
  rfl

@[simp]
theorem sub_apply (w v : ImpulsivePB b τ γ X) (t : ℝ) : (w - v) t = w t - v t :=
  rfl

/-- Real scalar multiplication on `ImpulsivePB b τ γ X`. -/
instance instSMulReal [NormedSpace ℝ X] : SMul ℝ (ImpulsivePB b τ γ X) where
  smul c w := ⟨c • w.toPC⟩

@[simp]
theorem toPC_smul [NormedSpace ℝ X] (c : ℝ) (w : ImpulsivePB b τ γ X) :
    (c • w).toPC = c • w.toPC :=
  rfl

@[simp]
theorem smul_apply [NormedSpace ℝ X] (c : ℝ) (w : ImpulsivePB b τ γ X) (t : ℝ) :
    (c • w) t = c • w t :=
  rfl

/-- Real vector space structure on `ImpulsivePB b τ γ X`. -/
instance instModuleReal [NormedSpace ℝ X] : Module ℝ (ImpulsivePB b τ γ X) where
  one_smul w := by ext t; exact one_smul ℝ (w t)
  mul_smul c d w := by ext t; exact mul_smul c d (w t)
  smul_zero c := by ext t; exact smul_zero c
  smul_add c w v := by ext t; exact smul_add c (w t) (v t)
  add_smul c d w := by ext t; exact add_smul c d (w t)
  zero_smul w := by ext t; exact zero_smul ℝ (w t)

end Algebraic

section Normed

variable {b : ℝ} {n : ℕ} {τ : Fin n → ℝ} {γ : ℝ} {X : Type*} [NormedAddCommGroup X]

private lemma bieleckiNorm_bddAbove (w : ImpulsivePB b τ γ X) :
    BddAbove ((fun t ↦ Real.exp (-γ * t) * ‖w t‖) '' Set.Icc 0 b) := by
  refine ⟨Real.exp (|γ| * max b 0) * ‖w.toPC‖, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hexp : Real.exp (-γ * t) ≤ Real.exp (|γ| * max b 0) :=
    Real.exp_le_exp.mpr
      (mul_le_mul (neg_le_abs γ) (ht.2.trans (le_max_left b 0)) ht.1 (abs_nonneg γ))
  exact mul_le_mul hexp (w.toPC.norm_apply_le_norm t) (norm_nonneg _) (Real.exp_nonneg _)

/-- Bielecki-weighted normed abelian group structure on `ImpulsivePB b τ γ X`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (ImpulsivePB b τ γ X) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun w ↦ sSup ((fun t ↦ Real.exp (-γ * t) * ‖w t‖) '' Set.Icc 0 b)
      map_zero' := by
        by_cases hb : (0 : ℝ) ≤ b
        · refine le_antisymm (csSup_le ⟨0, 0, ⟨le_rfl, hb⟩, by simp⟩ ?_) ?_
          · rintro _ ⟨t, _, rfl⟩; simp
          · exact Real.sSup_nonneg (by rintro _ ⟨t, _, rfl⟩; positivity)
        · simp [Set.Icc_eq_empty hb]
      neg' := fun w ↦ by simp
      add_le' := fun w v ↦ by
        have hbw := bieleckiNorm_bddAbove w
        have hbv := bieleckiNorm_bddAbove v
        by_cases hb : (0 : ℝ) ≤ b
        · refine csSup_le ⟨Real.exp (-γ * 0) * ‖(w + v) 0‖, 0, ⟨le_rfl, hb⟩, rfl⟩ ?_
          rintro _ ⟨t, ht, rfl⟩
          have htri : Real.exp (-γ * t) * ‖w t + v t‖ ≤
              Real.exp (-γ * t) * ‖w t‖ + Real.exp (-γ * t) * ‖v t‖ := by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (norm_add_le (w t) (v t)) (Real.exp_nonneg _)
          exact htri.trans (add_le_add (le_csSup hbw ⟨t, ht, rfl⟩) (le_csSup hbv ⟨t, ht, rfl⟩))
        · simp [Set.Icc_eq_empty hb]
      eq_zero_of_map_eq_zero' := fun w hw ↦ by
        have hbw := bieleckiNorm_bddAbove w
        ext t
        by_cases ht : t ∈ Set.Icc 0 b
        · have hle : Real.exp (-γ * t) * ‖w t‖ ≤ 0 := hw ▸ le_csSup hbw ⟨t, ht, rfl⟩
          have hnorm0 : ‖w t‖ ≤ 0 := by
            rcases mul_nonpos_iff.mp hle with h | h
            · exact h.2
            · exact absurd h.1 (Real.exp_pos (-γ * t)).not_ge
          exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))
        · exact w.eq_zero_of_notMem ht }

/-- Definitional formula for the Bielecki norm on `ImpulsivePB b τ γ X`. -/
theorem bieleckiNorm_def (w : ImpulsivePB b τ γ X) :
    ‖w‖ = sSup ((fun t ↦ Real.exp (-γ * t) * ‖w t‖) '' Set.Icc 0 b) :=
  rfl

/-- Weighted pointwise norm bound `Real.exp (-γ * t) * ‖w t‖ ≤ ‖w‖` for `t ∈ [0, b]`. -/
theorem exp_neg_mul_norm_apply_le_norm (w : ImpulsivePB b τ γ X) {t : ℝ}
    (ht : t ∈ Set.Icc 0 b) : Real.exp (-γ * t) * ‖w t‖ ≤ ‖w‖ :=
  le_csSup (bieleckiNorm_bddAbove w) ⟨t, ht, rfl⟩

/-- Pointwise norm bound `‖w t‖ ≤ Real.exp (γ * t) * ‖w‖` for `t ∈ [0, b]`. -/
theorem norm_apply_le_exp_mul_norm (w : ImpulsivePB b τ γ X) {t : ℝ}
    (ht : t ∈ Set.Icc 0 b) : ‖w t‖ ≤ Real.exp (γ * t) * ‖w‖ := by
  have hle :=
    mul_le_mul_of_nonneg_left (w.exp_neg_mul_norm_apply_le_norm ht) (Real.exp_nonneg (γ * t))
  simpa [← mul_assoc, ← Real.exp_add] using hle

/-- Bielecki norm upper bound from a nonnegative weighted pointwise bound on `[0, b]`. -/
theorem norm_le_of_forall_exp_mul {w : ImpulsivePB b τ γ X} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t ∈ Set.Icc 0 b, Real.exp (-γ * t) * ‖w t‖ ≤ C) : ‖w‖ ≤ C := by
  by_cases hb : (0 : ℝ) ≤ b
  · refine csSup_le ⟨Real.exp (-γ * 0) * ‖w 0‖, 0, ⟨le_rfl, hb⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht
  · rw [bieleckiNorm_def, Set.Icc_eq_empty hb, Set.image_empty, Real.sSup_empty]
    exact hC

/-- Lower comparison between the Bielecki norm and the Chebyshev norm for arbitrary `b, γ : ℝ`. -/
theorem exp_neg_abs_mul_norm_toPC_le (w : ImpulsivePB b τ γ X) :
    Real.exp (-|γ| * max b 0) * ‖w.toPC‖ ≤ ‖w‖ := by
  have hle : ‖w.toPC‖ ≤ Real.exp (|γ| * max b 0) * ‖w‖ := by
    refine ImpulsivePC.norm_le_of_forall (mul_nonneg (Real.exp_nonneg _) (norm_nonneg w))
      fun t ht ↦ ?_
    have hexp : Real.exp (γ * t) ≤ Real.exp (|γ| * max b 0) :=
      Real.exp_le_exp.mpr (mul_le_mul (le_abs_self γ) (ht.2.trans (le_max_left b 0)) ht.1
        (abs_nonneg γ))
    exact (w.norm_apply_le_exp_mul_norm ht).trans
      (mul_le_mul_of_nonneg_right hexp (norm_nonneg w))
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (-|γ| * max b 0))
  simpa [← mul_assoc, ← Real.exp_add] using hmul

/-- Upper comparison between the Bielecki norm and the Chebyshev norm for arbitrary `b, γ : ℝ`. -/
theorem norm_le_exp_abs_mul_norm_toPC (w : ImpulsivePB b τ γ X) :
    ‖w‖ ≤ Real.exp (|γ| * max b 0) * ‖w.toPC‖ := by
  refine norm_le_of_forall_exp_mul (mul_nonneg (Real.exp_nonneg _) (norm_nonneg w.toPC))
    fun t ht ↦ ?_
  have hexp : Real.exp (-γ * t) ≤ Real.exp (|γ| * max b 0) :=
    Real.exp_le_exp.mpr (mul_le_mul (neg_le_abs γ) (ht.2.trans (le_max_left b 0)) ht.1
      (abs_nonneg γ))
  exact mul_le_mul hexp (w.toPC.norm_apply_le_norm t) (norm_nonneg _) (Real.exp_nonneg _)

/-- Lower comparison `Real.exp (-γ * b) * ‖w.toPC‖ ≤ ‖w‖` when `0 ≤ γ`. -/
theorem exp_neg_mul_norm_toPC_le (w : ImpulsivePB b τ γ X) (hγ : 0 ≤ γ) :
    Real.exp (-γ * b) * ‖w.toPC‖ ≤ ‖w‖ := by
  by_cases hb : (0 : ℝ) ≤ b
  · have hle : ‖w.toPC‖ ≤ Real.exp (γ * b) * ‖w‖ := by
      refine ImpulsivePC.norm_le_of_forall (mul_nonneg (Real.exp_nonneg _) (norm_nonneg w))
        fun t ht ↦ ?_
      have hexp : Real.exp (γ * t) ≤ Real.exp (γ * b) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hγ)
      exact (w.norm_apply_le_exp_mul_norm ht).trans
        (mul_le_mul_of_nonneg_right hexp (norm_nonneg w))
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (-γ * b))
    simpa [← mul_assoc, ← Real.exp_add] using hmul
  · have hw0 : w.toPC = 0 := ImpulsivePC.ext_Icc fun t ht ↦ absurd (ht.1.trans ht.2) hb
    simp [hw0]

/-- Upper comparison `‖w‖ ≤ ‖w.toPC‖` when `0 ≤ γ`. -/
theorem norm_le_norm_toPC (w : ImpulsivePB b τ γ X) (hγ : 0 ≤ γ) : ‖w‖ ≤ ‖w.toPC‖ := by
  refine norm_le_of_forall_exp_mul (norm_nonneg w.toPC) fun t ht ↦ ?_
  have hexp : Real.exp (-γ * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) ht.1)
  calc Real.exp (-γ * t) * ‖w t‖
      ≤ 1 * ‖w t‖ := mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
    _ = ‖w t‖ := one_mul _
    _ ≤ ‖w.toPC‖ := w.toPC.norm_apply_le_norm t

/-- Pointwise bound at `t = 0`: `‖w 0‖ ≤ ‖w‖` for all `b, γ : ℝ`. -/
theorem norm_apply_zero_le_norm (w : ImpulsivePB b τ γ X) : ‖w 0‖ ≤ ‖w‖ := by
  by_cases hb : (0 : ℝ) ≤ b
  · simpa using w.norm_apply_le_exp_mul_norm ⟨le_rfl, hb⟩
  · have h0 : (0 : ℝ) ∉ Set.Icc 0 b := fun h ↦ hb h.2
    rw [w.eq_zero_of_notMem h0, norm_zero]
    exact norm_nonneg w

/-- Real normed space structure on `ImpulsivePB b τ γ X`. -/
instance instNormedSpace [NormedSpace ℝ X] : NormedSpace ℝ (ImpulsivePB b τ γ X) where
  norm_smul_le c w := by
    refine norm_le_of_forall_exp_mul (mul_nonneg (norm_nonneg c) (norm_nonneg w)) fun t ht ↦ ?_
    rw [smul_apply, norm_smul]
    calc Real.exp (-γ * t) * (‖c‖ * ‖w t‖)
        = ‖c‖ * (Real.exp (-γ * t) * ‖w t‖) := by ring
      _ ≤ ‖c‖ * ‖w‖ :=
        mul_le_mul_of_nonneg_left (w.exp_neg_mul_norm_apply_le_norm ht) (norm_nonneg c)

/-- Completeness of `ImpulsivePB b τ γ X` whenever `X` is complete. -/
instance instCompleteSpace [CompleteSpace X] : CompleteSpace (ImpulsivePB b τ γ X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  set C : ℝ := Real.exp (|γ| * max b 0)
  have hC_pos : 0 < C := Real.exp_pos _
  have htoPC_le : ∀ w : ImpulsivePB b τ γ X, ‖w.toPC‖ ≤ C * ‖w‖ := fun w ↦ by
    have hmul := mul_le_mul_of_nonneg_left w.exp_neg_abs_mul_norm_toPC_le hC_pos.le
    simpa [C, ← mul_assoc, ← Real.exp_add] using hmul
  have hcauchy_PC : CauchySeq (fun k ↦ (u k).toPC) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε / C) (div_pos hε hC_pos)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    rw [dist_eq_norm, ← toPC_sub]
    calc ‖(u m - u k).toPC‖ ≤ C * ‖u m - u k‖ := htoPC_le _
      _ < C * (ε / C) := by
        rw [← dist_eq_norm]
        exact mul_lt_mul_of_pos_left (hN m hm k hk) hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  obtain ⟨wPC, hwPC⟩ := cauchySeq_tendsto_of_complete hcauchy_PC
  refine ⟨⟨wPC⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hwPC (ε / C) (div_pos hε hC_pos)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_eq_norm]
  calc ‖u k - ⟨wPC⟩‖ ≤ C * ‖(u k - ⟨wPC⟩).toPC‖ := (u k - ⟨wPC⟩).norm_le_exp_abs_mul_norm_toPC
    _ = C * dist (u k).toPC wPC := by rw [toPC_sub, dist_eq_norm]
    _ < C * (ε / C) := mul_lt_mul_of_pos_left (hN k hk) hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

end Normed

end ImpulsivePB

/-! ### 3. Initial-value affine slice `impulsiveInitialSlice` -/

/-- Closed affine slice `{ w ∈ ImpulsivePB b τ γ X | w 0 = w₀ }` of functions with fixed
initial value `w₀`. -/
@[expose] def impulsiveInitialSlice (b : ℝ) {n : ℕ} (τ : Fin n → ℝ) (γ : ℝ) {X : Type*}
    [NormedAddCommGroup X] (w₀ : X) : Set (ImpulsivePB b τ γ X) :=
  {w | w 0 = w₀}

section InitialSlice

variable {b : ℝ} {n : ℕ} {τ : Fin n → ℝ} {γ : ℝ} {X : Type*} [NormedAddCommGroup X]

/-- Membership characterization for `impulsiveInitialSlice`. -/
@[simp]
theorem mem_impulsiveInitialSlice {w₀ : X} {w : ImpulsivePB b τ γ X} :
    w ∈ impulsiveInitialSlice b τ γ w₀ ↔ w 0 = w₀ :=
  Iff.rfl

/-- The initial-value slice `impulsiveInitialSlice b τ γ w₀` is closed in `ImpulsivePB b τ γ X`. -/
theorem isClosed_impulsiveInitialSlice (w₀ : X) :
    IsClosed (impulsiveInitialSlice b τ γ w₀) := by
  have heval_cont : Continuous (fun w : ImpulsivePB b τ γ X ↦ w 0) :=
    Metric.continuous_iff.mpr fun w ε hε ↦
      ⟨ε, hε, fun v hvw ↦
        calc dist (v 0) (w 0) = ‖(v - w) 0‖ := by rw [dist_eq_norm, ImpulsivePB.sub_apply]
          _ ≤ ‖v - w‖ := (v - w).norm_apply_zero_le_norm
          _ < ε := by simpa [dist_eq_norm] using hvw⟩
  exact isClosed_singleton.preimage heval_cont

/-- The initial-value slice `impulsiveInitialSlice b τ γ w₀` is complete whenever `X` is
complete. -/
theorem isComplete_impulsiveInitialSlice [CompleteSpace X] (w₀ : X) :
    IsComplete (impulsiveInitialSlice b τ γ w₀) :=
  (isClosed_impulsiveInitialSlice w₀).isComplete

/-- When `0 ≤ b`, `impulsiveInitialSlice b τ γ w₀` is nonempty, witnessed by
`ImpulsivePB.constOnIcc b τ γ w₀`. -/
theorem nonempty_impulsiveInitialSlice (hb : 0 ≤ b) (w₀ : X) :
    (impulsiveInitialSlice b τ γ w₀).Nonempty :=
  ⟨ImpulsivePB.constOnIcc b τ γ w₀,
    ImpulsivePB.constOnIcc_apply_of_mem b τ γ w₀ ⟨le_rfl, hb⟩⟩

end InitialSlice

end

end Papers.arxiv_1908_09545

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Burghelea, "Comparison between
   \"Parametrized homology via zigzag persistence\" and \"Refined homology in the presence of a
   real-valued continuous function\"", arXiv:1904.02626 (v2), https://arxiv.org/abs/1904.02626.
   Original paper copyright (c) 2019 Dan Burghelea, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   licensors is implied. See README.md.
-/

public import Papers.arxiv_1904_02626.Comparison
public import Papers.arxiv_1904_02626.SpaceModels

import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Critical Grids, Homological Tameness, and Exact Barcodes on Concrete Space Models

Finite critical grids, `IsHomologicallyTame` instances, and exact closed, open, closed-open, and
open-closed CSKM barcode multisets over any field `k` in all integer degrees `r : ℤ` for
`iccHeight p q`, `sphereHeight 1`, `sphereHeight 2`, `pitchforkHeight`, and `splitHeight`.

## Main declarations

* `isCriticalGrid_iccHeight`, `isHomologicallyTame_iccHeight`, `instIsHomologicallyTameIcc`,
  `isCriticalGrid_sphereHeight_one`, `isCriticalGrid_sphereHeight_one_triple`,
  `instIsHomologicallyTameSphereOne`, `isCriticalGrid_sphereHeight_two`,
  `instIsHomologicallyTameSphereTwo`, `isCriticalGrid_pitchforkHeight`,
  `instIsHomologicallyTamePitchfork`, `isCriticalGrid_splitHeight`, `instIsHomologicallyTameSplit`.
* `cskm{Closed,Open,ClosedOpen,OpenClosed}Barcodes_{iccHeight,sphereHeight_one,sphereHeight_two,
  pitchforkHeight,splitHeight}`.

## Source correspondence

* `arXiv:1904.02626v2`, Subsections 2.1–2.2 (`main.tex` lines
  182–348): explicit realization of $\mathcal{B}^c_r$, $\mathcal{B}^o_r$, $\mathcal{B}^{c,o}_r$,
  and $\mathcal{B}^{o,c}_r$ via homological dimension readouts.
-/

public noncomputable section

universe u

namespace Papers.arxiv_1904_02626

/-! ### 1. Critical grids and homological tameness instances -/

section ConcreteGrids

private lemma bijective_inclusion_of_eq_target {k : Type u} [Ring k] {X : Type u}
    [TopologicalSpace X] {A B B' : Set X} (hB : B = B') (h : A ⊆ B) (h' : A ⊆ B') (r : ℤ)
    (hbij : Function.Bijective (zSingularInclusion k h' r)) :
    Function.Bijective (zSingularInclusion k h r) := by subst hB; exact hbij

private lemma isCriticalGrid_of_pair (k : Type u) [DivisionRing k] {X : Type u}
    [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) {p q : ℝ} (hpq : p < q)
    (hlow : ∀ x : X, p ≤ f x) (hupp : ∀ x : X, f x ≤ q)
    (hioo : ∀ r : ℤ, Module.Finite k (zSingularHomology k ↥(f ⁻¹' Set.Ioo p q) r))
    (hiio : ∀ r : ℤ, Module.Finite k (zSingularHomology k ↥(f ⁻¹' Set.Iio q) r))
    (hioi : ∀ r : ℤ, Module.Finite k (zSingularHomology k ↥(f ⁻¹' Set.Ioi p) r))
    (hsub : ∀ {a : ℝ} (ha : a ∈ Set.Ico p q) (r : ℤ), Function.Bijective (zSingularInclusion k
      (sublevelSet_def f a ▸ Set.preimage_mono (Set.Iic_subset_Iio.mpr ha.2) :
        sublevelSet f a ⊆ f ⁻¹' Set.Iio q) r))
    (hsup : ∀ {b : ℝ} (hb : b ∈ Set.Ioc p q) (r : ℤ), Function.Bijective (zSingularInclusion k
      (superlevelSet_def f b ▸ Set.preimage_mono (Set.Ici_subset_Ioi.mpr hb.1) :
        superlevelSet f b ⊆ f ⁻¹' Set.Ioi p) r)) : IsCriticalGrid k f ![p, q] := by
  have hs : StrictMono (![p, q] : Fin 2 → ℝ) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all
  refine IsCriticalGrid.of_botStaircase k hf hs hlow hupp ?_ ?_ ?_ ?_
  · intro v r; fin_cases v
    · have := Set.isEmpty_coe_sort.mpr (pyramidBand_zero_zero_of_lower (s := ![p, q]) hlow)
      exact moduleFinite_zSingularHomology_of_isEmpty k ↥(pyramidBand f ![p, q] 0 0) r
    · exact pyramidBand_succ_castSucc f ![p, q] 0 1 ▸ hioo r
    · have := Set.isEmpty_coe_sort.mpr (pyramidBand_last_last_of_upper (s := ![p, q]) hupp)
      exact moduleFinite_zSingularHomology_of_isEmpty k
        ↥(pyramidBand f ![p, q] (Fin.last 2) (Fin.last 2)) r
  · intro idx r; fin_cases idx
    · exact pyramidBand_zero_castSucc f ![p, q] 1 ▸ hiio r
    · exact pyramidBand_succ_last f ![p, q] 0 ▸ hioi r
  · intro j a ha r; fin_cases j; dsimp only at ha ⊢
    exact bijective_inclusion_of_eq_target (pyramidBand_zero_castSucc f ![p, q] 1) _ _ r (hsub ha r)
  · intro i b hb r; fin_cases i; dsimp only at hb ⊢
    exact bijective_inclusion_of_eq_target (pyramidBand_succ_last f ![p, q] 0) _ _ r (hsup hb r)

private lemma isCriticalGrid_of_triple (k : Type u) [DivisionRing k] {X : Type u}
    [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) (hlow : ∀ x : X, -1 ≤ f x)
    (hupp : ∀ x : X, f x ≤ 1)
    (hioo : ∀ {c d : ℝ}, (c = -1 ∧ d = 0) ∨ (c = 0 ∧ d = 1) ∨ (c = -1 ∧ d = 1) → ∀ r : ℤ,
      Module.Finite k (zSingularHomology k ↥(f ⁻¹' Set.Ioo c d) r))
    (hiio0 : ∀ r : ℤ, Module.Finite k (zSingularHomology k ↥(f ⁻¹' Set.Iio 0) r))
    (hioi0 : ∀ r : ℤ, Module.Finite k (zSingularHomology k ↥(f ⁻¹' Set.Ioi 0) r))
    (hsub0 : ∀ {a : ℝ} (ha : a ∈ Set.Ico (-1) 0) (r : ℤ), Function.Bijective (zSingularInclusion k
      (sublevelSet_def f a ▸ Set.preimage_mono (Set.Iic_subset_Iio.mpr ha.2) :
        sublevelSet f a ⊆ f ⁻¹' Set.Iio 0) r))
    (hsub1 : ∀ {a : ℝ} (ha : a ∈ Set.Ico 0 1) (r : ℤ), Function.Bijective (zSingularInclusion k
      (sublevelSet_def f a ▸ Set.preimage_mono (Set.Iic_subset_Iio.mpr ha.2) :
        sublevelSet f a ⊆ f ⁻¹' Set.Iio 1) r))
    (hsup0 : ∀ {b : ℝ} (hb : b ∈ Set.Ioc (-1) 0) (r : ℤ), Function.Bijective (zSingularInclusion k
      (superlevelSet_def f b ▸ Set.preimage_mono (Set.Ici_subset_Ioi.mpr hb.1) :
        superlevelSet f b ⊆ f ⁻¹' Set.Ioi (-1)) r))
    (hsup1 : ∀ {b : ℝ} (hb : b ∈ Set.Ioc 0 1) (r : ℤ), Function.Bijective (zSingularInclusion k
      (superlevelSet_def f b ▸ Set.preimage_mono (Set.Ici_subset_Ioi.mpr hb.1) :
        superlevelSet f b ⊆ f ⁻¹' Set.Ioi 0) r)) : IsCriticalGrid k f ![-1, 0, 1] := by
  let s : Fin 3 → ℝ := ![-1, 0, 1]
  have hs : StrictMono s := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [s]
  refine IsCriticalGrid.of_botStaircase k hf hs hlow hupp ?_ ?_ ?_ ?_
  · intro v r; fin_cases v
    · have := Set.isEmpty_coe_sort.mpr (pyramidBand_zero_zero_of_lower (s := s) hlow)
      exact moduleFinite_zSingularHomology_of_isEmpty k ↥(pyramidBand f s 0 0) r
    · exact pyramidBand_succ_castSucc f s 0 1 ▸ hioo (Or.inl ⟨rfl, rfl⟩) r
    · exact pyramidBand_succ_castSucc f s 1 2 ▸ hioo (Or.inr (Or.inl ⟨rfl, rfl⟩)) r
    · have := Set.isEmpty_coe_sort.mpr (pyramidBand_last_last_of_upper (s := s) hupp)
      exact moduleFinite_zSingularHomology_of_isEmpty k
        ↥(pyramidBand f s (Fin.last 3) (Fin.last 3)) r
  · intro idx r; fin_cases idx
    · exact pyramidBand_zero_castSucc f s 1 ▸ hiio0 r
    · exact pyramidBand_succ_castSucc f s 0 2 ▸ hioo (Or.inr (Or.inr ⟨rfl, rfl⟩)) r
    · exact pyramidBand_succ_last f s 1 ▸ hioi0 r
  · intro j a ha r; fin_cases j <;> dsimp only at ha ⊢
    · exact bijective_inclusion_of_eq_target (pyramidBand_zero_castSucc f s 1) _ _ r (hsub0 ha r)
    · exact bijective_inclusion_of_eq_target (pyramidBand_zero_castSucc f s 2) _ _ r (hsub1 ha r)
  · intro i b hb r; fin_cases i <;> dsimp only at hb ⊢
    · exact bijective_inclusion_of_eq_target (pyramidBand_succ_last f s 0) _ _ r (hsup0 hb r)
    · exact bijective_inclusion_of_eq_target (pyramidBand_succ_last f s 1) _ _ r (hsup1 hb r)

/-- For `p < q`, the two-point grid `![p, q]` is a critical grid for `iccHeight p q`. -/
theorem isCriticalGrid_iccHeight (k : Type) [DivisionRing k] {p q : ℝ} (hpq : p < q) :
    IsCriticalGrid k (iccHeight p q) ![p, q] :=
  isCriticalGrid_of_pair k (continuous_iccHeight p q) hpq (fun x ↦ (iccHeight_bounds p q x).1)
    (fun x ↦ (iccHeight_bounds p q x).2) (moduleFinite_ioo_iccHeight k hpq)
    (moduleFinite_iio_iccHeight k hpq) (moduleFinite_ioi_iccHeight k hpq)
    (fun ha ↦ bijective_sublevel_iccHeight k ha) (fun hb ↦ bijective_superlevel_iccHeight k hb)

/-- For `p < q`, `iccHeight p q` is homologically tame over any field `k`. -/
theorem isHomologicallyTame_iccHeight (k : Type) [Field k] {p q : ℝ} (hpq : p < q) :
    IsHomologicallyTame k (iccHeight p q) :=
  ⟨continuous_iccHeight p q, ⟨1, ![p, q], isCriticalGrid_iccHeight k hpq⟩⟩

/-- Typeclass instance of `IsHomologicallyTame` for `iccHeight p q` when `[Fact (p < q)]`. -/
instance instIsHomologicallyTameIcc (k : Type) [Field k] (p q : ℝ) [Fact (p < q)] :
    IsHomologicallyTame k (iccHeight p q) := isHomologicallyTame_iccHeight k Fact.out

/-- The two-point grid `![-1, 1]` is a critical grid for `sphereHeight 1` on `S¹`. -/
theorem isCriticalGrid_sphereHeight_one (k : Type) [Field k] :
    IsCriticalGrid k (sphereHeight 1) ![-1, 1] :=
  let _ := contractibleSpace_iio_sphereHeight 0; let _ := contractibleSpace_ioi_sphereHeight 0
  isCriticalGrid_of_pair k (continuous_sphereHeight 1) (by norm_num)
    (fun x ↦ (sphereHeight_bounds 1 x).1) (fun x ↦ (sphereHeight_bounds 1 x).2)
    (fun r ↦ sphereEquatorBand_def 1 ▸ moduleFinite_zSingularHomology_sphereEquatorBand_one k r)
    (moduleFinite_zSingularHomology_of_contractibleSpace k _)
    (moduleFinite_zSingularHomology_of_contractibleSpace k _)
    (fun ha ↦ bijective_sublevel_sphereHeight k 0 ha)
    (fun hb ↦ bijective_superlevel_sphereHeight k 0 hb)

/-- `sphereHeight 1` on `S¹` is homologically tame over any field `k`. -/
instance instIsHomologicallyTameSphereOne (k : Type) [Field k] :
    IsHomologicallyTame k (sphereHeight 1) :=
  ⟨continuous_sphereHeight 1, ⟨1, ![-1, 1], isCriticalGrid_sphereHeight_one k⟩⟩

private lemma sphereOne_coord_sq (x : SphereSpace 1) : (x.1 0) ^ 2 + (x.1 1) ^ 2 = 1 := by
  have hn : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs] at hn
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (x.1 0) ^ 2 + (x.1 1) ^ 2)]

private def mkSphereOnePt (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) : SphereSpace 1 :=
  ⟨a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
    by rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [sq_abs, hab]⟩

private lemma contractibleSpace_sphereOne_arc {c d s : ℝ} (hc : -1 ≤ c) (hcd : c < d) (hd : d ≤ 1)
    (hs : s ^ 2 = 1) :
    ContractibleSpace ↥({x : SphereSpace 1 | x.1 0 ∈ Set.Ioo c d ∧ 0 < s * x.1 1}) := by
  have h1y (y : ↥(Set.Ioo c d)) : 0 < 1 - y.1 ^ 2 := by nlinarith [y.2.1, y.2.2, hc, hd]
  have hsq (y : ↥(Set.Ioo c d)) : y.1 ^ 2 + (s * Real.sqrt (1 - y.1 ^ 2)) ^ 2 = 1 := by
    rw [mul_pow, hs, one_mul, Real.sq_sqrt (h1y y).le]; ring
  have hsgn (y : ↥(Set.Ioo c d)) : 0 < s * (s * Real.sqrt (1 - y.1 ^ 2)) := by
    rw [show s * (s * Real.sqrt (1 - y.1 ^ 2)) = s ^ 2 * Real.sqrt (1 - y.1 ^ 2) by ring, hs,
      one_mul]
    exact Real.sqrt_pos.mpr (h1y y)
  have := (convex_Ioo c d).contractibleSpace ⟨(c + d) / 2, ⟨by linarith, by linarith⟩⟩
  exact ({ toFun x := ⟨x.1.1 0, x.2.1⟩
           invFun y := ⟨mkSphereOnePt y.1 (s * Real.sqrt (1 - y.1 ^ 2)) (hsq y),
             ⟨by simp [mkSphereOnePt], by simp [mkSphereOnePt, hsgn y]⟩⟩
           left_inv x := by
             apply Subtype.ext; apply Subtype.ext; ext i
             have hmul : (s * x.1.1 1) ^ 2 = 1 - (x.1.1 0) ^ 2 := by
               rw [mul_pow, hs, one_mul]; linarith [sphereOne_coord_sq x.1]
             have hsqrt : Real.sqrt (1 - (x.1.1 0) ^ 2) = s * x.1.1 1 := by
               rw [← hmul, Real.sqrt_sq x.2.2.le]
             fin_cases i
             · simp [mkSphereOnePt]
             · simp [mkSphereOnePt, hsqrt, ← mul_assoc, show s * s = s ^ 2 from (sq s).symm, hs]
           right_inv y := by apply Subtype.ext; simp [mkSphereOnePt]
           continuous_toFun := ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
             (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
           continuous_invFun := (((continuous_subtype_val.smul continuous_const).add
             ((continuous_const.mul (Real.continuous_sqrt.comp
               (continuous_const.sub (continuous_subtype_val.pow 2)))).smul
               continuous_const)).subtype_mk _).subtype_mk _ } :
    ↥({x : SphereSpace 1 | x.1 0 ∈ Set.Ioo c d ∧ 0 < s * x.1 1}) ≃ₜ
      ↥(Set.Ioo c d)).contractibleSpace

private lemma contractibleSpace_half_sphereOne {s : ℝ} (hs : s ^ 2 = 1) :
    ContractibleSpace ↥({x : SphereSpace 1 | 0 < s * x.1 0}) := by
  let sw (x : SphereSpace 1) : SphereSpace 1 :=
    mkSphereOnePt (x.1 1) (x.1 0) (by linarith [sphereOne_coord_sq x])
  let S : Set (SphereSpace 1) := {x | x.1 0 ∈ Set.Ioo (-1) 1 ∧ 0 < s * x.1 1}
  have := contractibleSpace_sphereOne_arc (c := -1) (d := 1) le_rfl (by norm_num) le_rfl hs
  have hcont : Continuous sw :=
    ((((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val).smul
      continuous_const).add (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
      continuous_subtype_val).smul continuous_const)).subtype_mk _
  have hinv_pt (x : SphereSpace 1) : sw (sw x) = x := by
    apply Subtype.ext; ext i; fin_cases i <;> simp [sw, mkSphereOnePt]
  have hmap (x : ↥({x : SphereSpace 1 | 0 < s * x.1 0})) : sw x.1 ∈ S := by
    have hcr := sphereOne_coord_sq x.1
    have hx0 : 0 < (x.1.1 0) ^ 2 := by
      have hne : x.1.1 0 ≠ 0 := fun h0 ↦ by have := x.2; change 0 < s * x.1.1 0 at this; simp_all
      positivity
    have h0 : (sw x.1).1 0 = x.1.1 1 := by simp [sw, mkSphereOnePt]
    have h1 : (sw x.1).1 1 = x.1.1 0 := by simp [sw, mkSphereOnePt]
    exact ⟨⟨by change -1 < (sw x.1).1 0; nlinarith, by change (sw x.1).1 0 < 1; nlinarith⟩,
      by rw [h1]; exact x.2⟩
  have hinv (y : ↥S) : sw y.1 ∈ {x : SphereSpace 1 | 0 < s * x.1 0} := by
    have h0 : (sw y.1).1 0 = y.1.1 1 := by simp [sw, mkSphereOnePt]
    change 0 < s * (sw y.1).1 0; rw [h0]; exact y.2.2
  exact ({ toFun x := ⟨sw x.1, hmap x⟩, invFun y := ⟨sw y.1, hinv y⟩
           left_inv x := Subtype.ext (hinv_pt x.1), right_inv y := Subtype.ext (hinv_pt y.1)
           continuous_toFun := (hcont.comp continuous_subtype_val).subtype_mk _
           continuous_invFun := (hcont.comp continuous_subtype_val).subtype_mk _ } :
    ↥({x : SphereSpace 1 | 0 < s * x.1 0}) ≃ₜ ↥S).contractibleSpace

private lemma moduleFinite_ioo_sphereOne (k : Type) [Ring k] {c d : ℝ}
    (hc : -1 ≤ c) (hcd : c < d) (hd : d ≤ 1) (r : ℤ) :
    Module.Finite k (zSingularHomology k ↥(sphereHeight 1 ⁻¹' Set.Ioo c d) r) := by
  let O₁ : Set (SphereSpace 1) := {x | x.1 1 < 0}; let O₂ : Set (SphereSpace 1) := {x | 0 < x.1 1}
  have hO₁ : IsOpen O₁ := isOpen_lt
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val) continuous_const
  have hO₂ : IsOpen O₂ := isOpen_lt continuous_const
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val)
  have hdisj : Disjoint O₁ O₂ :=
    Set.disjoint_left.mpr fun _ (h1 : _ < 0) (h2 : 0 < _) ↦ lt_asymm h1 h2
  have hcov : sphereHeight 1 ⁻¹' Set.Ioo c d ⊆ O₁ ∪ O₂ := fun x hx ↦ by
    have hcr := sphereOne_coord_sq x
    have hx0 : (x.1 0) ^ 2 < 1 := by nlinarith [show c < x.1 0 from hx.1, show x.1 0 < d from hx.2]
    exact lt_or_gt_of_ne fun h0 : x.1 1 = 0 ↦ by nlinarith
  have heq₁ : (sphereHeight 1 ⁻¹' Set.Ioo c d) ∩ O₁ =
      {x : SphereSpace 1 | x.1 0 ∈ Set.Ioo c d ∧ 0 < (-1 : ℝ) * x.1 1} := by
    ext x; change (x.1 0 ∈ Set.Ioo c d ∧ x.1 1 < 0) ↔ x.1 0 ∈ Set.Ioo c d ∧ 0 < (-1 : ℝ) * x.1 1
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
  have heq₂ : (sphereHeight 1 ⁻¹' Set.Ioo c d) ∩ O₂ =
      {x : SphereSpace 1 | x.1 0 ∈ Set.Ioo c d ∧ 0 < (1 : ℝ) * x.1 1} := by
    ext x; simp [sphereHeight_def, O₂]
  let _ := contractibleSpace_sphereOne_arc hc hcd hd (s := -1) (by norm_num)
  let _ := contractibleSpace_sphereOne_arc hc hcd hd (s := 1) (by norm_num)
  let _ := (Homeomorph.setCongr heq₁).contractibleSpace
  let _ := (Homeomorph.setCongr heq₂).contractibleSpace
  exact moduleFinite_zSingularHomology_of_disjoint_contractible_branches k hO₁ hO₂ hdisj hcov r

/-- The refined three-point grid `![-1, 0, 1]` is also a critical grid for `sphereHeight 1`. -/
theorem isCriticalGrid_sphereHeight_one_triple (k : Type) [DivisionRing k] :
    IsCriticalGrid k (sphereHeight 1) ![-1, 0, 1] := by
  have hiio0 : ContractibleSpace ↥(sphereHeight 1 ⁻¹' Set.Iio 0) := by
    have heq : sphereHeight 1 ⁻¹' Set.Iio 0 = {x : SphereSpace 1 | 0 < (-1 : ℝ) * x.1 0} := by
      ext x; change x.1 0 < 0 ↔ 0 < (-1 : ℝ) * x.1 0
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    exact heq ▸ contractibleSpace_half_sphereOne (by norm_num)
  have hioi0 : ContractibleSpace ↥(sphereHeight 1 ⁻¹' Set.Ioi 0) := by
    have heq : sphereHeight 1 ⁻¹' Set.Ioi 0 = {x : SphereSpace 1 | 0 < (1 : ℝ) * x.1 0} := by
      ext x; simp [sphereHeight_def]
    exact heq ▸ contractibleSpace_half_sphereOne (by norm_num)
  refine isCriticalGrid_of_triple k (continuous_sphereHeight 1)
    (fun x ↦ (sphereHeight_bounds 1 x).1) (fun x ↦ (sphereHeight_bounds 1 x).2) ?_
    (moduleFinite_zSingularHomology_of_contractibleSpace k _)
    (moduleFinite_zSingularHomology_of_contractibleSpace k _)
    (fun ha r ↦ let _ := contractibleSpace_sublevel_sphereHeight 0 ⟨ha.1, by linarith [ha.2]⟩
      bijective_zSingularInclusion_of_contractibleSpace k _ r)
    (fun ha ↦ bijective_sublevel_sphereHeight k 0 ⟨by linarith [ha.1], ha.2⟩)
    (fun hb ↦ bijective_superlevel_sphereHeight k 0 ⟨hb.1, by linarith [hb.2]⟩)
    (fun hb r ↦ let _ := contractibleSpace_superlevel_sphereHeight 0 ⟨by linarith [hb.1], hb.2⟩
      bijective_zSingularInclusion_of_contractibleSpace k _ r)
  rintro c d (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) r
  · exact moduleFinite_ioo_sphereOne k le_rfl (by norm_num) (by norm_num) r
  · exact moduleFinite_ioo_sphereOne k (by norm_num) (by norm_num) le_rfl r
  · exact moduleFinite_ioo_sphereOne k le_rfl (by norm_num) le_rfl r

/-- The two-point grid `![-1, 1]` is a critical grid for `sphereHeight 2` on `S²`. -/
theorem isCriticalGrid_sphereHeight_two (k : Type) [Field k] :
    IsCriticalGrid k (sphereHeight 2) ![-1, 1] :=
  let _ := contractibleSpace_iio_sphereHeight 1; let _ := contractibleSpace_ioi_sphereHeight 1
  isCriticalGrid_of_pair k (continuous_sphereHeight 2) (by norm_num)
    (fun x ↦ (sphereHeight_bounds 2 x).1) (fun x ↦ (sphereHeight_bounds 2 x).2)
    (fun r ↦ sphereEquatorBand_def 2 ▸ moduleFinite_zSingularHomology_sphereEquatorBand_two k r)
    (moduleFinite_zSingularHomology_of_contractibleSpace k _)
    (moduleFinite_zSingularHomology_of_contractibleSpace k _)
    (fun ha ↦ bijective_sublevel_sphereHeight k 1 ha)
    (fun hb ↦ bijective_superlevel_sphereHeight k 1 hb)

/-- `sphereHeight 2` on `S²` is homologically tame over any field `k`. -/
instance instIsHomologicallyTameSphereTwo (k : Type) [Field k] :
    IsHomologicallyTame k (sphereHeight 2) :=
  ⟨continuous_sphereHeight 2, ⟨1, ![-1, 1], isCriticalGrid_sphereHeight_two k⟩⟩

/-- The three-point grid `![-1, 0, 1]` is a critical grid for `pitchforkHeight`. -/
theorem isCriticalGrid_pitchforkHeight (k : Type) [DivisionRing k] :
    IsCriticalGrid k pitchforkHeight ![-1, 0, 1] :=
  isCriticalGrid_of_triple k continuous_pitchforkHeight (fun x ↦ (pitchforkHeight_bounds x).1)
    (fun x ↦ (pitchforkHeight_bounds x).2) (fun hcd ↦ moduleFinite_ioo_pitchforkHeight k hcd)
    (moduleFinite_iio_pitchforkHeight k (Or.inl rfl))
    (moduleFinite_ioi_pitchforkHeight k (by norm_num))
    (fun ha ↦ bijective_sublevel_pitchforkHeight_low k ha)
    (fun ha ↦ bijective_sublevel_pitchforkHeight_high k ha)
    (fun hb ↦ bijective_superlevel_pitchforkHeight_low k hb)
    (fun hb ↦ bijective_superlevel_pitchforkHeight_high k hb)

/-- `pitchforkHeight` is homologically tame over any field `k`. -/
instance instIsHomologicallyTamePitchfork (k : Type) [Field k] :
    IsHomologicallyTame k pitchforkHeight :=
  ⟨continuous_pitchforkHeight, ⟨2, ![-1, 0, 1], isCriticalGrid_pitchforkHeight k⟩⟩

/-- The three-point grid `![-1, 0, 1]` is a critical grid for `splitHeight`. -/
theorem isCriticalGrid_splitHeight (k : Type) [DivisionRing k] :
    IsCriticalGrid k splitHeight ![-1, 0, 1] :=
  isCriticalGrid_of_triple k continuous_splitHeight (fun x ↦ (splitHeight_bounds x).1)
    (fun x ↦ (splitHeight_bounds x).2) (fun hcd ↦ moduleFinite_ioo_splitHeight k hcd)
    (moduleFinite_iio_splitHeight k (by norm_num))
    (moduleFinite_ioi_splitHeight k (Or.inl rfl))
    (fun ha ↦ bijective_sublevel_splitHeight_low k ha)
    (fun ha ↦ bijective_sublevel_splitHeight_high k ha)
    (fun hb ↦ bijective_superlevel_splitHeight_low k hb)
    (fun hb ↦ bijective_superlevel_splitHeight_high k hb)

/-- `splitHeight` is homologically tame over any field `k`. -/
instance instIsHomologicallyTameSplit (k : Type) [Field k] :
    IsHomologicallyTame k splitHeight :=
  ⟨continuous_splitHeight, ⟨2, ![-1, 0, 1], isCriticalGrid_splitHeight k⟩⟩

end ConcreteGrids

/-! ### 2. Exact CSKM barcode multisets on the five concrete models -/

section BarcodeEvaluations

private lemma mem_grid_sum {m : ℕ} (s : Fin (m + 1) → ℝ)
    (P : Fin (m + 1) × Fin (m + 1) → Prop) [DecidablePred P]
    (c : Fin (m + 1) × Fin (m + 1) → ℕ) {xy : ℝ × ℝ}
    (hxy : xy ∈ ∑ ij ∈ (Finset.univ ×ˢ Finset.univ).filter P,
      Multiset.replicate (c ij) (s ij.1, s ij.2)) :
    ∃ i j : Fin (m + 1), P (i, j) ∧ xy = (s i, s j) := by
  obtain ⟨ij, hij, hm⟩ := Multiset.mem_sum.mp hxy
  exact ⟨ij.1, ij.2, (Finset.mem_filter.mp hij).2, (Multiset.mem_replicate.mp hm).2⟩

section GenericTame

variable {X : Type u} [TopologicalSpace X] {f : X → ℝ} {k : Type u} [Field k]

private lemma notMem_of_filter_card_zero {α : Type*} {M : Multiset α} {P : α → Prop}
    [DecidablePred P] (h : (M.filter P).card = 0) {x : α} (hx : x ∈ M) (hP : P x) : False := by
  have hm : x ∈ M.filter P := Multiset.mem_filter.mpr ⟨hx, hP⟩
  rw [Multiset.card_eq_zero.mp h] at hm; exact Multiset.notMem_zero x hm

private lemma card_filter_ite_singleton {α : Type*} (r : ℤ) (z : α) (P : α → Prop)
    [DecidablePred P] (hP : P z) :
    (((if r = 0 then ({z} : Multiset α) else 0).filter P).card) = if r = 0 then 1 else 0 := by
  by_cases hr : r = 0
  · rw [ite_eq_left hr, ite_eq_left hr, Multiset.filter_singleton, ite_eq_left hP]; rfl
  · rw [ite_eq_right hr, ite_eq_right hr, Multiset.filter_zero, Multiset.card_zero]

private lemma bhSublevelImage_eq_top_of_upper_bound {q : ℝ} (hupp : ∀ x, f x ≤ q) (r : ℤ) :
    bhSublevelImage f k r q = ⊤ := by
  have hset : sublevelSet f q = Set.univ :=
    Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ mem_sublevelSet_iff.mpr (hupp x)⟩
  have heq : zSingularSubtype k (Set.univ : Set X) r =
      (zSingularLinearEquivOfHomeomorph k (Homeomorph.Set.univ X) r).toLinearMap := by
    rw [zSingularSubtype_def, zSingularLinearEquivOfHomeomorph_toLinearMap]; rfl
  rw [bhSublevelImage_def, hset, heq]; exact LinearEquiv.range _

variable [IsHomologicallyTame k f]

private lemma mem_cskmClosedBarcodes_grid {m : ℕ} {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s)
    {r : ℤ} {xy : ℝ × ℝ} (h : xy ∈ cskmClosedBarcodes f k r) : ∃ i j, i ≤ j ∧ xy = (s i, s j) :=
  mem_grid_sum s _ _ (by rwa [cskmClosedBarcodes_eq_gridClosedBarcodes hg r,
    gridClosedBarcodes_def] at h)

private lemma mem_gridStrict_of_mem_open {m : ℕ} {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s)
    {r : ℤ} {xy : ℝ × ℝ} (h : xy ∈ cskmOpenBarcodes f k r) : ∃ i j, i < j ∧ xy = (s i, s j) :=
  mem_grid_sum s _ _ (by rwa [cskmOpenBarcodes_eq_gridOpenBarcodes hg r, gridOpenBarcodes_def] at h)

private lemma mem_gridStrict_of_mem_closedOpen {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hg : IsCriticalGrid k f s) {r : ℤ} {xy : ℝ × ℝ} (h : xy ∈ cskmClosedOpenBarcodes f k r) :
    ∃ i j, i < j ∧ xy = (s i, s j) :=
  mem_grid_sum s _ _ (by rwa [cskmClosedOpenBarcodes_eq_gridClosedOpenBarcodes hg r,
    gridClosedOpenBarcodes_def] at h)

private lemma mem_gridStrict_of_mem_openClosed {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hg : IsCriticalGrid k f s) {r : ℤ} {xy : ℝ × ℝ} (h : xy ∈ cskmOpenClosedBarcodes f k r) :
    ∃ i j, i < j ∧ xy = (s i, s j) :=
  mem_grid_sum s _ _ (by rwa [cskmOpenClosedBarcodes_eq_gridOpenClosedBarcodes hg r,
    gridOpenClosedBarcodes_def] at h)

private lemma bhFDim_zero_of_contractible_ends {p q a b : ℝ} (hpa : p ≤ a) (hbq : b ≤ q)
    [ContractibleSpace ↥(sublevelSet f p)] [ContractibleSpace ↥(superlevelSet f q)]
    (hX0 : Module.finrank k (zSingularHomology k X 0) = 1) : bhFDim f k 0 a b = 1 := by
  have := IsHomologicallyTame.moduleFinite_zSingularHomology k f 0
  have hrng (A : Set X) [ContractibleSpace ↥A] : LinearMap.range (zSingularSubtype k A 0) = ⊤ := by
    have heq : (zSingularLinearMap k (ContinuousMap.const X PUnit.unit) 0).comp
        (zSingularSubtype k A 0) = zSingularLinearMap k (ContinuousMap.const ↥A PUnit.unit) 0 := by
      rw [zSingularSubtype_def, ← zSingularLinearMap_comp]; rfl
    obtain ⟨y₁, hy₁⟩ := id_nullhomotopic ↥A
    let e : ContinuousMap.HomotopyEquiv ↥A PUnit :=
      { toFun := ContinuousMap.const ↥A PUnit.unit, invFun := ContinuousMap.const PUnit y₁
        left_inv := hy₁.symm, right_inv := ContinuousMap.Homotopic.refl _ }
    have hinj : Function.Injective (zSingularSubtype k A 0) :=
      Function.Injective.of_comp (f := zSingularLinearMap k (ContinuousMap.const X PUnit.unit) 0)
        (by rw [← LinearMap.coe_comp, heq, ← zSingularLinearEquivOfHomotopyEquiv_toLinearMap k e 0]
            exact (zSingularLinearEquivOfHomotopyEquiv k e 0).injective)
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hinj, finrank_zSingularHomology_zero_of_contractibleSpace,
      hX0]
  have hsub : bhSublevelImage f k 0 a = ⊤ := eq_top_iff.mpr
    ((bhSublevelImage_def f k 0 p ▸ hrng _).ge.trans (bhSublevelImage_mono f k 0 hpa))
  have hsup : bhSuperlevelImage f k 0 b = ⊤ := eq_top_iff.mpr
    ((bhSuperlevelImage_def f k 0 q ▸ hrng _).ge.trans (bhSuperlevelImage_anti f k 0 hbq))
  rw [bhFDim_def, bhFSubmodule_def, hsub, hsup, top_inf_eq, finrank_top, hX0]

private lemma closed_zero_eq_singleton {m : ℕ} {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s)
    {p q : ℝ} (hpq : p ≤ q) (hcard : (cskmClosedBarcodes f k 0).card = 1)
    (hF : bhFDim f k 0 p q = 1) (hp : ∀ i, p ≤ s i) (hq : ∀ j, s j ≤ q) :
    cskmClosedBarcodes f k 0 = {(p, q)} := by
  rw [bhFDim_eq_cskmClosedBarcodes_of_le f k 0 hpq] at hF
  obtain ⟨xy, hmemF⟩ := Multiset.card_pos_iff_exists_mem.mp (hF.symm ▸ Nat.one_pos)
  obtain ⟨hxyM, hx1, hy1⟩ := Multiset.mem_filter.mp hmemF
  obtain ⟨i, j, _, rfl⟩ := mem_cskmClosedBarcodes_grid hg hxyM
  have hxy_eq : (s i, s j) = (p, q) := Prod.ext (le_antisymm hx1 (hp i)) (le_antisymm (hq j) hy1)
  rw [hxy_eq] at hxyM
  obtain ⟨M', hM'⟩ := Multiset.exists_cons_of_mem hxyM
  rw [hM'] at hcard ⊢; rw [Multiset.card_cons] at hcard
  rw [Multiset.card_eq_zero.mp (by omega : M'.card = 0)]; rfl

private def PairBarcodes (p q : ℝ) : Prop :=
  (∀ r : ℤ, cskmClosedBarcodes f k r = if r = 0 then {(p, q)} else 0) ∧
    (∀ r : ℤ, cskmOpenBarcodes f k r =
      if 0 ≤ r then Multiset.replicate (Module.finrank k (zSingularHomology k X (r + 1))) (p, q)
      else 0) ∧
    (∀ r : ℤ, cskmClosedOpenBarcodes f k r = 0) ∧ (∀ r : ℤ, cskmOpenClosedBarcodes f k r = 0)

private lemma barcodes_of_pair {p q : ℝ} (hpq : p < q) (hg : IsCriticalGrid k f ![p, q])
    [ContractibleSpace ↥(sublevelSet f p)] [ContractibleSpace ↥(superlevelSet f q)]
    (hX0 : Module.finrank k (zSingularHomology k X 0) = 1) :
    PairBarcodes (f := f) (k := k) p q := by
  have hupp : ∀ x, f x ≤ q := hg.upper_bound
  have hClosed (r : ℤ) : cskmClosedBarcodes f k r = if r = 0 then {(p, q)} else 0 := by
    by_cases hr : r = 0
    · subst hr; rw [ite_eq_left rfl]
      have himg := finrank_bhSublevelImage_eq_cskmBarcodes f k 0 q
      rw [bhSublevelImage_eq_top_of_upper_bound hupp 0, finrank_top, hX0,
        cskmOpenBarcodes_of_lt_zero f k (by omega : (0 : ℤ) - 1 < 0), Multiset.filter_zero,
        Multiset.card_zero, add_zero] at himg
      have hC : (cskmClosedBarcodes f k 0).filter (fun w ↦ w.1 ≤ q) = cskmClosedBarcodes f k 0 := by
        rw [Multiset.filter_eq_self]; intro w hw
        obtain ⟨i, _, _, rfl⟩ := mem_cskmClosedBarcodes_grid hg hw; fin_cases i <;> simp [hpq.le]
      rw [hC] at himg
      exact closed_zero_eq_singleton hg hpq.le himg.symm
        (bhFDim_zero_of_contractible_ends le_rfl le_rfl hX0)
        (fun i ↦ by fin_cases i <;> simp [hpq.le]) (fun j ↦ by fin_cases j <;> simp [hpq.le])
    · rw [ite_eq_right hr]
      have hbot (A : Set X) [ContractibleSpace ↥A] : LinearMap.range (zSingularSubtype k A r) = ⊥ :=
        by have := subsingleton_zSingularHomology_of_contractibleSpace k ↥A hr
           rw [Submodule.eq_bot_iff]; rintro _ ⟨y, rfl⟩; rw [Subsingleton.elim y 0, map_zero]
      have hpp : ((cskmClosedBarcodes f k r).filter (fun w ↦ w.1 ≤ p ∧ p ≤ w.2)).card = 0 := by
        rw [← bhFDim_eq_cskmClosedBarcodes_of_le f k r le_rfl, bhFDim_def, bhFSubmodule_def,
          bhSublevelImage_def, hbot, bot_inf_eq, finrank_bot]
      have hqq : ((cskmClosedBarcodes f k r).filter (fun w ↦ w.1 ≤ q ∧ q ≤ w.2)).card = 0 := by
        rw [← bhFDim_eq_cskmClosedBarcodes_of_le f k r le_rfl, bhFDim_def, bhFSubmodule_def,
          bhSuperlevelImage_def, hbot, inf_bot_eq, finrank_bot]
      rw [Multiset.eq_zero_iff_forall_notMem]; intro w hw
      obtain ⟨i, j, hij, rfl⟩ := mem_cskmClosedBarcodes_grid hg hw
      fin_cases i <;> fin_cases j <;> simp_all
      · linarith [hpp p p hw le_rfl]
      · linarith [hpp p q hw le_rfl]
      · linarith [hqq q q hw le_rfl]
  refine ⟨hClosed, fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩
  · by_cases hr : 0 ≤ r
    · rw [ite_eq_left hr]
      have hmem : ∀ xy ∈ cskmOpenBarcodes f k r, xy = (p, q) := fun xy hxy ↦ by
        obtain ⟨i, j, hij, rfl⟩ := mem_gridStrict_of_mem_open hg hxy
        fin_cases i <;> fin_cases j <;> simp_all
      have himg := finrank_bhSublevelImage_eq_cskmBarcodes f k (r + 1) q
      rw [add_sub_cancel_right, bhSublevelImage_eq_top_of_upper_bound hupp (r + 1), finrank_top,
        hClosed (r + 1), ite_eq_right (by omega : r + 1 ≠ 0), Multiset.filter_zero,
        Multiset.card_zero, zero_add] at himg
      have hO : (cskmOpenBarcodes f k r).filter (fun xy ↦ xy.2 ≤ q) = cskmOpenBarcodes f k r := by
        rw [Multiset.filter_eq_self]; intro xy hxy; rw [hmem xy hxy]
      rw [hO] at himg; rw [Multiset.eq_replicate_card.mpr hmem, himg]
    · rw [ite_eq_right hr]; exact cskmOpenBarcodes_of_lt_zero f k (lt_of_not_ge hr)
  · have hsub := finrank_sublevel_eq_cskmBarcodes f k r p
    rw [finrank_zSingularHomology_of_contractibleSpace, hClosed r,
      card_filter_ite_singleton r (p, q) (fun xy ↦ xy.1 ≤ p) le_rfl] at hsub
    have hCO : ((cskmClosedOpenBarcodes f k r).filter (fun xy ↦ xy.1 ≤ p ∧ p < xy.2)) =
        cskmClosedOpenBarcodes f k r := by
      rw [Multiset.filter_eq_self]; intro xy hxy
      obtain ⟨i, j, hij, rfl⟩ := mem_gridStrict_of_mem_closedOpen hg hxy
      fin_cases i <;> fin_cases j <;> simp_all
    rw [hCO] at hsub; exact Multiset.card_eq_zero.mp (by omega)
  · have hsup := finrank_superlevel_eq_cskmBarcodes f k r q
    rw [finrank_zSingularHomology_of_contractibleSpace, hClosed r,
      card_filter_ite_singleton r (p, q) (fun xy ↦ q ≤ xy.2) le_rfl] at hsup
    have hOC : ((cskmOpenClosedBarcodes f k r).filter (fun xy ↦ xy.1 < q ∧ q ≤ xy.2)) =
        cskmOpenClosedBarcodes f k r := by
      rw [Multiset.filter_eq_self]; intro xy hxy
      obtain ⟨i, j, hij, rfl⟩ := mem_gridStrict_of_mem_openClosed hg hxy
      fin_cases i <;> fin_cases j <;> simp_all
    rw [hOC] at hsup; exact Multiset.card_eq_zero.mp (by omega)

private def TripleBaseBarcodes : Prop := (∀ r : ℤ, cskmOpenBarcodes f k r = 0) ∧
    (∀ r : ℤ, cskmClosedBarcodes f k r = if r = 0 then {(-1, 1)} else 0)

private lemma closed_and_open_of_contractible_triple (hg : IsCriticalGrid k f ![-1, 0, 1])
    [ContractibleSpace X] [ContractibleSpace ↥(sublevelSet f (-1))]
    [ContractibleSpace ↥(superlevelSet f 1)] : TripleBaseBarcodes (f := f) (k := k) := by
  have hsum (r : ℤ) : (cskmClosedBarcodes f k r).card + (cskmOpenBarcodes f k (r - 1)).card =
      if r = 0 then 1 else 0 := by
    have hupp : ∀ x, f x ≤ 1 := hg.upper_bound
    have himg := finrank_bhSublevelImage_eq_cskmBarcodes f k r 1
    rw [bhSublevelImage_eq_top_of_upper_bound hupp r, finrank_top,
      finrank_zSingularHomology_of_contractibleSpace] at himg
    have hC : (cskmClosedBarcodes f k r).filter (fun p ↦ p.1 ≤ 1) = cskmClosedBarcodes f k r := by
      rw [Multiset.filter_eq_self]; intro xy hxy
      obtain ⟨i, _, _, rfl⟩ := mem_cskmClosedBarcodes_grid hg hxy; fin_cases i <;> simp
    have hO : (cskmOpenBarcodes f k (r - 1)).filter (fun p ↦ p.2 ≤ 1) =
        cskmOpenBarcodes f k (r - 1) := by
      rw [Multiset.filter_eq_self]; intro xy hxy
      obtain ⟨_, j, _, rfl⟩ := mem_gridStrict_of_mem_open hg hxy; fin_cases j <;> simp
    rw [hC, hO] at himg; exact himg.symm
  have hopen (q : ℤ) : cskmOpenBarcodes f k q = 0 := by
    by_cases hq : q < 0
    · exact cskmOpenBarcodes_of_lt_zero f k hq
    · have hs := hsum (q + 1)
      rw [add_sub_cancel_right, ite_eq_right (by omega : q + 1 ≠ 0)] at hs
      exact Multiset.card_eq_zero.mp (by omega)
  refine ⟨hopen, fun r ↦ ?_⟩
  have hs := hsum r; rw [hopen (r - 1), Multiset.card_zero, add_zero] at hs
  by_cases hr : r = 0
  · subst hr; rw [ite_eq_left rfl] at hs ⊢
    exact closed_zero_eq_singleton hg (by norm_num) hs
      (bhFDim_zero_of_contractible_ends le_rfl le_rfl
        (finrank_zSingularHomology_zero_of_contractibleSpace k X))
      (fun i ↦ by fin_cases i <;> simp) (fun j ↦ by fin_cases j <;> simp)
  · rw [ite_eq_right hr] at hs ⊢; exact Multiset.card_eq_zero.mp hs

private lemma sublevel_eq_of_base (hb : TripleBaseBarcodes (f := f) (k := k)) (r : ℤ) {a : ℝ}
    (ha : -1 ≤ a) :
    Module.finrank k (zSingularHomology k ↥(sublevelSet f a) r) = (if r = 0 then 1 else 0) +
      ((cskmClosedOpenBarcodes f k r).filter (fun p ↦ p.1 ≤ a ∧ a < p.2)).card := by
  have h := finrank_sublevel_eq_cskmBarcodes f k r a
  rw [hb.2 r, card_filter_ite_singleton r ((-1 : ℝ), (1 : ℝ)) (fun p ↦ p.1 ≤ a) ha,
    hb.1 (r - 1), Multiset.filter_zero, Multiset.card_zero, add_zero] at h; exact h

private lemma superlevel_eq_of_base (hb : TripleBaseBarcodes (f := f) (k := k)) (r : ℤ) {b : ℝ}
    (hb1 : b ≤ 1) :
    Module.finrank k (zSingularHomology k ↥(superlevelSet f b) r) = (if r = 0 then 1 else 0) +
      ((cskmOpenClosedBarcodes f k r).filter (fun p ↦ p.1 < b ∧ b ≤ p.2)).card := by
  have h := finrank_superlevel_eq_cskmBarcodes f k r b
  rw [hb.2 r, card_filter_ite_singleton r ((-1 : ℝ), (1 : ℝ)) (fun p ↦ b ≤ p.2) hb1,
    hb.1 (r - 1), Multiset.filter_zero, Multiset.card_zero, add_zero] at h; exact h

end GenericTame

private lemma pair_icc (k : Type) [Field k] (p q : ℝ) [Fact (p < q)] :
    PairBarcodes (f := iccHeight p q) (k := k) p q :=
  have hpq : p < q := Fact.out; let _ := contractibleSpace_iccSpace hpq
  let _ := contractibleSpace_sublevel_iccHeight (p := p) (q := q) ⟨le_rfl, hpq⟩
  let _ := contractibleSpace_superlevel_iccHeight (p := p) (q := q) ⟨hpq, le_rfl⟩
  barcodes_of_pair hpq (isCriticalGrid_iccHeight k hpq)
    (finrank_zSingularHomology_zero_of_contractibleSpace k _)

private lemma pair_sphereOne (k : Type) [Field k] :
    PairBarcodes (f := sphereHeight 1) (k := k) (-1) 1 :=
  let _ := contractibleSpace_sublevel_sphereHeight 0 (a := -1) ⟨le_rfl, by norm_num⟩
  let _ := contractibleSpace_superlevel_sphereHeight 0 (a := 1) ⟨by norm_num, le_rfl⟩
  barcodes_of_pair (by norm_num) (isCriticalGrid_sphereHeight_one k)
    (by simp [finrank_zSingularHomology_sphereSpace_one])

private lemma pair_sphereTwo (k : Type) [Field k] :
    PairBarcodes (f := sphereHeight 2) (k := k) (-1) 1 :=
  let _ := contractibleSpace_sublevel_sphereHeight 1 (a := -1) ⟨le_rfl, by norm_num⟩
  let _ := contractibleSpace_superlevel_sphereHeight 1 (a := 1) ⟨by norm_num, le_rfl⟩
  barcodes_of_pair (by norm_num) (isCriticalGrid_sphereHeight_two k)
    (by simp [finrank_zSingularHomology_sphereSpace_two])

/-- Closed CSKM barcodes of `iccHeight p q`: `{(p, q)}` at `r = 0` and `0` otherwise. -/
theorem cskmClosedBarcodes_iccHeight (k : Type) [Field k] {p q : ℝ} [Fact (p < q)] (r : ℤ) :
    cskmClosedBarcodes (iccHeight p q) k r = if r = 0 then {(p, q)} else 0 := (pair_icc k p q).1 r

/-- Open CSKM barcodes of `iccHeight p q` vanish in every integer degree. -/
theorem cskmOpenBarcodes_iccHeight (k : Type) [Field k] {p q : ℝ} [Fact (p < q)] (r : ℤ) :
    cskmOpenBarcodes (iccHeight p q) k r = 0 := by
  have _ := contractibleSpace_iccSpace (Fact.out : p < q)
  rw [(pair_icc k p q).2.1 r]; split_ifs with hr
  · rw [finrank_zSingularHomology_of_contractibleSpace, ite_eq_right (by omega)]; simp
  · rfl

/-- Closed-open CSKM barcodes of `iccHeight p q` vanish in every integer degree. -/
theorem cskmClosedOpenBarcodes_iccHeight (k : Type) [Field k] {p q : ℝ} [Fact (p < q)] (r : ℤ) :
    cskmClosedOpenBarcodes (iccHeight p q) k r = 0 := (pair_icc k p q).2.2.1 r

/-- Open-closed CSKM barcodes of `iccHeight p q` vanish in every integer degree. -/
theorem cskmOpenClosedBarcodes_iccHeight (k : Type) [Field k] {p q : ℝ} [Fact (p < q)] (r : ℤ) :
    cskmOpenClosedBarcodes (iccHeight p q) k r = 0 := (pair_icc k p q).2.2.2 r

/-- Closed CSKM barcodes of `sphereHeight 1` on `S¹`: `{(-1, 1)}` at `r = 0` and `0` otherwise. -/
theorem cskmClosedBarcodes_sphereHeight_one (k : Type) [Field k] (r : ℤ) :
    cskmClosedBarcodes (sphereHeight 1) k r = if r = 0 then {(-1, 1)} else 0 :=
  (pair_sphereOne k).1 r

/-- Open CSKM barcodes of `sphereHeight 1` on `S¹`: `{(-1, 1)}` at `r = 0` and `0` otherwise. -/
theorem cskmOpenBarcodes_sphereHeight_one (k : Type) [Field k] (r : ℤ) :
    cskmOpenBarcodes (sphereHeight 1) k r = if r = 0 then {(-1, 1)} else 0 := by
  rw [(pair_sphereOne k).2.1 r, finrank_zSingularHomology_sphereSpace_one]
  by_cases hr0 : r = 0
  · subst hr0; simp
  · rw [ite_eq_right hr0]; split_ifs with h1 h2 <;> [omega; simp; rfl]

/-- Closed-open CSKM barcodes of `sphereHeight 1` on `S¹` vanish in every integer degree. -/
theorem cskmClosedOpenBarcodes_sphereHeight_one (k : Type) [Field k] (r : ℤ) :
    cskmClosedOpenBarcodes (sphereHeight 1) k r = 0 := (pair_sphereOne k).2.2.1 r

/-- Open-closed CSKM barcodes of `sphereHeight 1` on `S¹` vanish in every integer degree. -/
theorem cskmOpenClosedBarcodes_sphereHeight_one (k : Type) [Field k] (r : ℤ) :
    cskmOpenClosedBarcodes (sphereHeight 1) k r = 0 := (pair_sphereOne k).2.2.2 r

/-- Closed CSKM barcodes of `sphereHeight 2` on `S²`: `{(-1, 1)}` at `r = 0` and `0` otherwise. -/
theorem cskmClosedBarcodes_sphereHeight_two (k : Type) [Field k] (r : ℤ) :
    cskmClosedBarcodes (sphereHeight 2) k r = if r = 0 then {(-1, 1)} else 0 :=
  (pair_sphereTwo k).1 r

/-- Open CSKM barcodes of `sphereHeight 2` on `S²`: `{(-1, 1)}` at `r = 1` and `0` otherwise. -/
theorem cskmOpenBarcodes_sphereHeight_two (k : Type) [Field k] (r : ℤ) :
    cskmOpenBarcodes (sphereHeight 2) k r = if r = 1 then {(-1, 1)} else 0 := by
  rw [(pair_sphereTwo k).2.1 r, finrank_zSingularHomology_sphereSpace_two]
  by_cases hr1 : r = 1
  · subst hr1; simp
  · rw [ite_eq_right hr1]; split_ifs with h1 h2 <;> [omega; simp; rfl]

/-- Closed-open CSKM barcodes of `sphereHeight 2` on `S²` vanish in every integer degree. -/
theorem cskmClosedOpenBarcodes_sphereHeight_two (k : Type) [Field k] (r : ℤ) :
    cskmClosedOpenBarcodes (sphereHeight 2) k r = 0 := (pair_sphereTwo k).2.2.1 r

/-- Open-closed CSKM barcodes of `sphereHeight 2` on `S²` vanish in every integer degree. -/
theorem cskmOpenClosedBarcodes_sphereHeight_two (k : Type) [Field k] (r : ℤ) :
    cskmOpenClosedBarcodes (sphereHeight 2) k r = 0 := (pair_sphereTwo k).2.2.2 r

private lemma mem_triple_strict_iff {i j : Fin 3} (hij : i < j) {xy : ℝ × ℝ}
    (heq : xy = (![-1, 0, 1] i, ![-1, 0, 1] j)) :
    xy = (-1, 0) ∨ xy = (-1, 1) ∨ xy = (0, 1) := by fin_cases i <;> fin_cases j <;> simp_all

private lemma multiset_eq_ite_of_unique_mem {α : Type*} {M : Multiset α} {z : α} {r : ℤ}
    {P : α → Prop} [DecidablePred P] (hmem : ∀ xy ∈ M, xy = z) (hPz : P z)
    (hcard : (M.filter P).card + (if r = 0 then 1 else 0) = if r = 0 then 2 else 0) :
    M = if r = 0 then {z} else 0 := by
  have hfilt : M.filter P = M := by
    rw [Multiset.filter_eq_self]; intro xy hxy; rw [hmem xy hxy]; exact hPz
  rw [hfilt] at hcard; rw [Multiset.eq_replicate_card.mpr hmem]
  by_cases hr : r = 0 <;> [simp only [ite_eq_left hr] at hcard ⊢;
    simp only [ite_eq_right hr] at hcard ⊢]
  · rw [show M.card = 1 by omega]; rfl
  · rw [show M.card = 0 by omega]; rfl

private lemma triple_pitchfork (k : Type) [Field k] :
    TripleBaseBarcodes (f := pitchforkHeight) (k := k) :=
  let _ := contractibleSpace_pitchforkSpace
  let _ := contractibleSpace_sublevel_pitchforkHeight_low (a := -1) ⟨le_rfl, by norm_num⟩
  let _ := contractibleSpace_superlevel_pitchforkHeight (a := 1) le_rfl
  closed_and_open_of_contractible_triple (isCriticalGrid_pitchforkHeight k)

/-- Closed CSKM barcodes of `pitchforkHeight`: `{(-1, 1)}` at `r = 0` and `0` otherwise. -/
theorem cskmClosedBarcodes_pitchforkHeight (k : Type) [Field k] (r : ℤ) :
    cskmClosedBarcodes pitchforkHeight k r = if r = 0 then {(-1, 1)} else 0 :=
  (triple_pitchfork k).2 r

/-- Open CSKM barcodes of `pitchforkHeight` vanish in every integer degree. -/
theorem cskmOpenBarcodes_pitchforkHeight (k : Type) [Field k] (r : ℤ) :
    cskmOpenBarcodes pitchforkHeight k r = 0 := (triple_pitchfork k).1 r

/-- Open-closed CSKM barcodes of `pitchforkHeight` vanish in every integer degree. -/
theorem cskmOpenClosedBarcodes_pitchforkHeight (k : Type) [Field k] (r : ℤ) :
    cskmOpenClosedBarcodes pitchforkHeight k r = 0 := by
  have hsup (b : ℝ) (hb : b ≤ 1) :
      ((cskmOpenClosedBarcodes pitchforkHeight k r).filter (fun p ↦ p.1 < b ∧ b ≤ p.2)).card = 0 :=
    let _ := contractibleSpace_superlevel_pitchforkHeight hb
    by have h := superlevel_eq_of_base (triple_pitchfork k) r hb
       rw [finrank_zSingularHomology_of_contractibleSpace] at h; omega
  rw [Multiset.eq_zero_iff_forall_notMem]; intro xy hxy
  obtain ⟨i, j, hij, heq⟩ := mem_gridStrict_of_mem_openClosed (isCriticalGrid_pitchforkHeight k) hxy
  rcases mem_triple_strict_iff hij heq with rfl | rfl | rfl <;>
    [exact notMem_of_filter_card_zero (hsup 0 (by norm_num)) hxy ⟨by norm_num, by norm_num⟩;
     exact notMem_of_filter_card_zero (hsup 0 (by norm_num)) hxy ⟨by norm_num, by norm_num⟩;
     exact notMem_of_filter_card_zero (hsup (1 / 2) (by norm_num)) hxy ⟨by norm_num, by norm_num⟩]

/-- Closed-open CSKM barcodes of `pitchforkHeight`: `{(0, 1)}` at `r = 0` and `0` otherwise. -/
theorem cskmClosedOpenBarcodes_pitchforkHeight (k : Type) [Field k] (r : ℤ) :
    cskmClosedOpenBarcodes pitchforkHeight k r = if r = 0 then {(0, 1)} else 0 := by
  have hlow : ((cskmClosedOpenBarcodes pitchforkHeight k r).filter
      (fun p ↦ p.1 ≤ -(1 / 2 : ℝ) ∧ -(1 / 2 : ℝ) < p.2)).card = 0 :=
    let _ := contractibleSpace_sublevel_pitchforkHeight_low (a := -(1 / 2)) ⟨by norm_num,
      by norm_num⟩
    by have h := sublevel_eq_of_base (triple_pitchfork k) r (a := -(1 / 2)) (by norm_num)
       rw [finrank_zSingularHomology_of_contractibleSpace] at h; omega
  have hfin : Module.finrank k (zSingularHomology k ↥(sublevelSet pitchforkHeight 0) r) =
      if r = 0 then 2 else 0 :=
    (LinearEquiv.ofBijective _ (bijective_sublevel_pitchforkHeight_high k ⟨le_rfl, by norm_num⟩
      r)).finrank_eq.trans (by rw [finrank_iio_pitchforkHeight k (Or.inr rfl) r]; split_ifs <;>
        norm_num at *)
  have hmid := sublevel_eq_of_base (triple_pitchfork k) r (a := 0) (by norm_num); rw [hfin] at hmid
  refine multiset_eq_ite_of_unique_mem (P := fun p ↦ p.1 ≤ 0 ∧ 0 < p.2) (fun xy hxy ↦ ?_)
    ⟨le_rfl, zero_lt_one⟩ (by omega)
  obtain ⟨i, j, hij, heq⟩ := mem_gridStrict_of_mem_closedOpen (isCriticalGrid_pitchforkHeight k) hxy
  rcases mem_triple_strict_iff hij heq with rfl | rfl | rfl <;>
    [exact False.elim (notMem_of_filter_card_zero hlow hxy ⟨by norm_num, by norm_num⟩);
     exact False.elim (notMem_of_filter_card_zero hlow hxy ⟨by norm_num, by norm_num⟩); rfl]

private lemma contractibleSpace_sublevel_splitHeight {a : ℝ} (ha : -1 ≤ a) :
    ContractibleSpace ↥(sublevelSet splitHeight a) := by
  let _ := contractibleSpace_superlevel_pitchforkHeight (a := -a) (by linarith)
  exact (Homeomorph.setCongr (show sublevelSet splitHeight a = superlevelSet pitchforkHeight (-a)
    from Set.ext fun p ↦ by simp only [mem_sublevelSet_iff, mem_superlevelSet_iff, splitHeight_def,
      pitchforkHeight_def]; exact neg_le)).contractibleSpace

private lemma contractibleSpace_superlevel_splitHeight_high {b : ℝ} (hb : b ∈ Set.Ioc 0 1) :
    ContractibleSpace ↥(superlevelSet splitHeight b) := by
  let _ := contractibleSpace_sublevel_pitchforkHeight_low (a := -b)
    ⟨by linarith [hb.2], by linarith [hb.1]⟩
  exact (Homeomorph.setCongr (show superlevelSet splitHeight b = sublevelSet pitchforkHeight (-b)
    from Set.ext fun p ↦ by simp only [mem_superlevelSet_iff, mem_sublevelSet_iff, splitHeight_def,
      pitchforkHeight_def]; exact le_neg)).contractibleSpace

private lemma triple_split (k : Type) [Field k] :
    TripleBaseBarcodes (f := splitHeight) (k := k) :=
  let _ := contractibleSpace_pitchforkSpace; let _ := contractibleSpace_sublevel_splitHeight le_rfl
  let _ := contractibleSpace_superlevel_splitHeight_high (b := 1) ⟨by norm_num, le_rfl⟩
  closed_and_open_of_contractible_triple (isCriticalGrid_splitHeight k)

/-- Closed CSKM barcodes of `splitHeight`: `{(-1, 1)}` at `r = 0` and `0` otherwise. -/
theorem cskmClosedBarcodes_splitHeight (k : Type) [Field k] (r : ℤ) :
    cskmClosedBarcodes splitHeight k r = if r = 0 then {(-1, 1)} else 0 := (triple_split k).2 r

/-- Open CSKM barcodes of `splitHeight` vanish in every integer degree. -/
theorem cskmOpenBarcodes_splitHeight (k : Type) [Field k] (r : ℤ) :
    cskmOpenBarcodes splitHeight k r = 0 := (triple_split k).1 r

/-- Closed-open CSKM barcodes of `splitHeight` vanish in every integer degree. -/
theorem cskmClosedOpenBarcodes_splitHeight (k : Type) [Field k] (r : ℤ) :
    cskmClosedOpenBarcodes splitHeight k r = 0 := by
  have hsub (a : ℝ) (ha : -1 ≤ a) :
      ((cskmClosedOpenBarcodes splitHeight k r).filter (fun p ↦ p.1 ≤ a ∧ a < p.2)).card = 0 :=
    let _ := contractibleSpace_sublevel_splitHeight ha
    by have h := sublevel_eq_of_base (triple_split k) r ha
       rw [finrank_zSingularHomology_of_contractibleSpace] at h; omega
  rw [Multiset.eq_zero_iff_forall_notMem]; intro xy hxy
  obtain ⟨i, j, hij, heq⟩ := mem_gridStrict_of_mem_closedOpen (isCriticalGrid_splitHeight k) hxy
  rcases mem_triple_strict_iff hij heq with rfl | rfl | rfl <;>
    [exact notMem_of_filter_card_zero (hsub (-1 / 2) (by norm_num)) hxy ⟨by norm_num, by norm_num⟩;
     exact notMem_of_filter_card_zero (hsub (-1 / 2) (by norm_num)) hxy ⟨by norm_num, by norm_num⟩;
     exact notMem_of_filter_card_zero (hsub 0 (by norm_num)) hxy ⟨by norm_num, by norm_num⟩]

/-- Open-closed CSKM barcodes of `splitHeight`: `{(-1, 0)}` at `r = 0` and `0` otherwise. -/
theorem cskmOpenClosedBarcodes_splitHeight (k : Type) [Field k] (r : ℤ) :
    cskmOpenClosedBarcodes splitHeight k r = if r = 0 then {(-1, 0)} else 0 := by
  have hhigh : ((cskmOpenClosedBarcodes splitHeight k r).filter
      (fun p ↦ p.1 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ p.2)).card = 0 :=
    let _ := contractibleSpace_superlevel_splitHeight_high (b := 1 / 2) ⟨by norm_num, by norm_num⟩
    by have h := superlevel_eq_of_base (triple_split k) r (b := 1 / 2) (by norm_num)
       rw [finrank_zSingularHomology_of_contractibleSpace] at h; omega
  have hfin : Module.finrank k (zSingularHomology k ↥(superlevelSet splitHeight 0) r) =
      if r = 0 then 2 else 0 :=
    (LinearEquiv.ofBijective _ (bijective_superlevel_splitHeight_low k ⟨by norm_num, le_rfl⟩
      r)).finrank_eq.trans (by rw [finrank_ioi_splitHeight k (Or.inr rfl) r]; split_ifs <;>
        norm_num at *)
  have hmid := superlevel_eq_of_base (triple_split k) r (b := 0) (by norm_num); rw [hfin] at hmid
  refine multiset_eq_ite_of_unique_mem (P := fun p ↦ p.1 < 0 ∧ 0 ≤ p.2) (fun xy hxy ↦ ?_)
    ⟨by norm_num, le_rfl⟩ (by omega)
  obtain ⟨i, j, hij, heq⟩ := mem_gridStrict_of_mem_openClosed (isCriticalGrid_splitHeight k) hxy
  rcases mem_triple_strict_iff hij heq with rfl | rfl | rfl <;>
    [rfl; exact False.elim (notMem_of_filter_card_zero hhigh hxy ⟨by norm_num, by norm_num⟩);
     exact False.elim (notMem_of_filter_card_zero hhigh hxy ⟨by norm_num, by norm_num⟩)]

end BarcodeEvaluations

end Papers.arxiv_1904_02626

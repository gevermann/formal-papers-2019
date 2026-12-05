module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidyn Kassymov, Michael Ruzhansky,
   Durvudkhan Suragan, "Reverse integral Hardy inequality on metric measure spaces",
   arXiv:1911.11187 (v1), https://arxiv.org/abs/1911.11187. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1911_11187.HomogeneousGroups
public import TauCeti.Geometry.Manifold.Riemannian.Nil.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Non-Abelian Heisenberg Instantiation and Refutations of Corollaries 3.1–3.2

Concrete non-abelian instantiation of `HomogeneousLieGroup` on the 3D real Heisenberg Lie group
`TauCeti.Nil` with dilation weights $(1, 1, 2)$, homogeneous dimension $Q = 4$, symmetric
homogeneous quasi-norm $|(x, y, z)| = \sqrt{x^2 + y^2 + |z - x y / 2|}$, and the unit-quasi-sphere
polarisation formula (Eq. `(3.2)`), together with joint non-vacuity witnesses and formal
refutations of Corollaries 3.1 and 3.2 of Aidyn Kassymov, Michael Ruzhansky, and Durvudkhan Suragan,
*Reverse integral Hardy inequality on metric measure spaces*, `arXiv:1911.11187v1`.

## Main declarations

* `Papers.arxiv_1911_11187.nilHomogeneousLieGroup`: concrete non-abelian instantiation of
  `HomogeneousLieGroup` on `TauCeti.Nil` with homogeneous dimension $Q = 4$
  (`nilHomogeneousLieGroup_homogDim`) and non-commutative group law (`nil_not_mul_comm`).
* `Papers.arxiv_1911_11187.corollary_3_1_hypotheses_nonvacuous`,
  `Papers.arxiv_1911_11187.not_corollary_3_1_iff`,
  `Papers.arxiv_1911_11187.not_corollary_3_1_constant_bounds`: joint non-vacuity and formal
  refutations of Corollary 3.1 (Eq. `(3.4)`).
* `Papers.arxiv_1911_11187.corollary_3_2_hypotheses_nonvacuous`,
  `Papers.arxiv_1911_11187.not_corollary_3_2_iff`,
  `Papers.arxiv_1911_11187.not_corollary_3_2_constant_bounds`: joint non-vacuity and formal
  refutations of Corollary 3.2 (Eq. `(3.11)`).

## Source correspondence

* Subsection 3.1 non-abelian model & Eq. `(3.2)` (`main.tex:631-663`):
  `nilHomogeneousLieGroup`, `nilHomogeneousLieGroup_homogDim`, `nil_not_mul_comm`.
* Corollary 3.1, Eq. `(3.4)` (`main.tex:665-682`): `corollary_3_1_hypotheses_nonvacuous`,
  `not_corollary_3_1_iff`, `not_corollary_3_1_constant_bounds`.
* Corollary 3.2, Eq. `(3.11)` (`main.tex:720-737`): `corollary_3_2_hypotheses_nonvacuous`,
  `not_corollary_3_2_iff`, `not_corollary_3_2_constant_bounds`.
-/

public section

namespace Papers.arxiv_1911_11187

attribute [local instance] HomogeneousLieGroup.group

open MeasureTheory Metric Filter Set Manifold
open scoped ENNReal NNReal Topology ContDiff Manifold

section NilInstantiation

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

private lemma norm_E₃_eq (u : E₃) :
    ‖u‖ = Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

@[instance_reducible]
private noncomputable def nilMeasSpace : MeasurableSpace TauCeti.Nil :=
  borel TauCeti.Nil

attribute [local instance] nilMeasSpace

private instance nilBorelSpace : BorelSpace TauCeti.Nil :=
  ⟨rfl⟩

private noncomputable def eNilHomeo : TauCeti.Nil ≃ₜ (ℝ × ℝ × ℝ) :=
  TauCeti.Nil.toProdDiffeomorph.toHomeomorph

private lemma eNilHomeo_apply (p : TauCeti.Nil) : eNilHomeo p = (p.x, p.y, p.z) := by
  ext <;>
    simp [eNilHomeo, TauCeti.Nil.coe_toProdDiffeomorph,
      TauCeti.Nil.fst_toProd, TauCeti.Nil.fst_snd_toProd, TauCeti.Nil.snd_snd_toProd]

private lemma eNilHomeo_symm_apply (q : ℝ × ℝ × ℝ) :
    eNilHomeo.symm q = TauCeti.Nil.mk q.1 q.2.1 q.2.2 := by
  ext <;>
    simp [eNilHomeo, TauCeti.Nil.coe_toProdDiffeomorph_symm,
      TauCeti.Nil.x_toProd_symm, TauCeti.Nil.y_toProd_symm, TauCeti.Nil.z_toProd_symm]

private instance nilLieGroup : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ TauCeti.Nil := by
  have hmul : ContMDiff (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (fun pq : TauCeti.Nil × TauCeti.Nil ↦ pq.1 * pq.2) := by
    let mulR3 : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ :=
      fun pq ↦ (pq.1.1 + pq.2.1, pq.1.2.1 + pq.2.2.1, pq.1.2.2 + pq.2.2.2 + pq.1.1 * pq.2.2.1)
    have hmulR3 :
        ContMDiff (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ mulR3 := by
      let I₃ := 𝓘(ℝ, ℝ × ℝ × ℝ)
      have hfst : ContMDiff (I₃.prod I₃) I₃ ∞
          (Prod.fst : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ) := contMDiff_fst
      have hsnd : ContMDiff (I₃.prod I₃) I₃ ∞
          (Prod.snd : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ) := contMDiff_snd
      have hx1 := (contDiff_fst (𝕜 := ℝ) (n := ∞)).comp_contMDiff hfst
      have hy1 := (contDiff_fst.comp (contDiff_snd (𝕜 := ℝ) (n := ∞))).comp_contMDiff hfst
      have hz1 := (contDiff_snd.comp (contDiff_snd (𝕜 := ℝ) (n := ∞))).comp_contMDiff hfst
      have hx2 := (contDiff_fst (𝕜 := ℝ) (n := ∞)).comp_contMDiff hsnd
      have hy2 := (contDiff_fst.comp (contDiff_snd (𝕜 := ℝ) (n := ∞))).comp_contMDiff hsnd
      have hz2 := (contDiff_snd.comp (contDiff_snd (𝕜 := ℝ) (n := ∞))).comp_contMDiff hsnd
      have hinl1 : ContDiff ℝ ∞ (fun t : ℝ ↦ ((t, 0, 0) : ℝ × ℝ × ℝ)) := by fun_prop
      have hinl2 : ContDiff ℝ ∞ (fun t : ℝ ↦ ((0, t, 0) : ℝ × ℝ × ℝ)) := by fun_prop
      have hinl3 : ContDiff ℝ ∞ (fun t : ℝ ↦ ((0, 0, t) : ℝ × ℝ × ℝ)) := by fun_prop
      have hsq2 : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ 2 / 2) := by fun_prop
      have hprod := ((hsq2.comp_contMDiff (hx1.add hy2)).sub (hsq2.comp_contMDiff hx1)).sub
        (hsq2.comp_contMDiff hy2)
      have hsum := (hinl1.comp_contMDiff (hx1.add hx2)).add
        ((hinl2.comp_contMDiff (hy1.add hy2)).add
          (hinl3.comp_contMDiff ((hz1.add hz2).add hprod)))
      refine hsum.congr fun pq ↦ ?_
      ext
      · simp [mulR3]
      · simp [mulR3]
      · change pq.1.2.2 + pq.2.2.2 + pq.1.1 * pq.2.2.1 =
          0 + (0 + (pq.1.2.2 + pq.2.2.2 +
            ((pq.1.1 + pq.2.2.1) ^ 2 / 2 - pq.1.1 ^ 2 / 2 - pq.2.2.1 ^ 2 / 2)))
        ring
    have hto : ContMDiff (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
        (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) ∞
        (fun pq : TauCeti.Nil × TauCeti.Nil ↦
          (TauCeti.Nil.toProdDiffeomorph pq.1, TauCeti.Nil.toProdDiffeomorph pq.2)) :=
      (TauCeti.Nil.toProdDiffeomorph.contMDiff.comp contMDiff_fst).prodMk
        (TauCeti.Nil.toProdDiffeomorph.contMDiff.comp contMDiff_snd)
    have heq : (fun pq : TauCeti.Nil × TauCeti.Nil ↦ pq.1 * pq.2) =
        TauCeti.Nil.toProdDiffeomorph.symm ∘ mulR3 ∘
          fun pq ↦ (TauCeti.Nil.toProdDiffeomorph pq.1, TauCeti.Nil.toProdDiffeomorph pq.2) := by
      funext pq
      ext <;>
        simp [mulR3, TauCeti.Nil.coe_toProdDiffeomorph, TauCeti.Nil.coe_toProdDiffeomorph_symm,
          TauCeti.Nil.fst_toProd, TauCeti.Nil.fst_snd_toProd, TauCeti.Nil.snd_snd_toProd,
          TauCeti.Nil.x_toProd_symm, TauCeti.Nil.y_toProd_symm, TauCeti.Nil.z_toProd_symm]
    rw [heq]
    exact TauCeti.Nil.toProdDiffeomorph.symm.contMDiff.comp (hmulR3.comp hto)
  have _ : ContMDiffMul 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ TauCeti.Nil := ⟨hmul⟩
  refine { contMDiff_inv := ?_ }
  let invR3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ (-p.1, -p.2.1, -p.2.2 + p.1 * p.2.1)
  have hinvR3 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ invR3 := by
    rw [contMDiff_iff_contDiff]
    dsimp [invR3]
    fun_prop
  have heq : (fun p : TauCeti.Nil ↦ p⁻¹) =
      TauCeti.Nil.toProdDiffeomorph.symm ∘ invR3 ∘ TauCeti.Nil.toProdDiffeomorph := by
    funext p
    ext <;>
      simp [invR3, TauCeti.Nil.coe_toProdDiffeomorph, TauCeti.Nil.coe_toProdDiffeomorph_symm,
        TauCeti.Nil.fst_toProd, TauCeti.Nil.fst_snd_toProd, TauCeti.Nil.snd_snd_toProd,
        TauCeti.Nil.x_toProd_symm, TauCeti.Nil.y_toProd_symm, TauCeti.Nil.z_toProd_symm]
  rw [heq]
  exact TauCeti.Nil.toProdDiffeomorph.symm.contMDiff.comp
    (hinvR3.comp TauCeti.Nil.toProdDiffeomorph.contMDiff)

private instance nilContinuousMul : ContinuousMul TauCeti.Nil :=
  continuousMul_of_contMDiffMul (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (n := ∞)

private noncomputable def prodFin3Diffeo :
    (ℝ × ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, Fin 3 → ℝ)⟯ (Fin 3 → ℝ) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun v := (v 0, v 1, v 2)
  left_inv p := by simp
  right_inv v := by
    ext i
    fin_cases i <;> simp
  contMDiff_toFun := by
    change ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × ℝ × ℝ ↦ ![p.1, p.2.1, p.2.2])
    rw [contMDiff_iff_contDiff, contDiff_pi]
    intro i
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_fst.comp contDiff_snd
    · exact contDiff_snd.comp contDiff_snd
  contMDiff_invFun := by
    change ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun v : Fin 3 → ℝ ↦ (v 0, v 1, v 2))
    rw [contMDiff_iff_contDiff]
    fun_prop

private lemma prodFin3Diffeo_apply (p : ℝ × ℝ × ℝ) :
    prodFin3Diffeo p = ![p.1, p.2.1, p.2.2] := rfl

private noncomputable def nilCoords :
    TauCeti.Nil ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, Fin 3 → ℝ)⟯ (Fin 3 → ℝ) :=
  TauCeti.Nil.toProdDiffeomorph.trans prodFin3Diffeo

private lemma nilCoords_apply (p : TauCeti.Nil) : nilCoords p = ![p.x, p.y, p.z] := by
  change prodFin3Diffeo (TauCeti.Nil.toProdDiffeomorph p) = ![p.x, p.y, p.z]
  rw [prodFin3Diffeo_apply, TauCeti.Nil.coe_toProdDiffeomorph,
    TauCeti.Nil.fst_toProd, TauCeti.Nil.fst_snd_toProd, TauCeti.Nil.snd_snd_toProd]

/-- Anisotropic dilation $D_r(x, y, z) = (r x, r y, r^2 z)$ on the 3D Heisenberg Lie group
`TauCeti.Nil`, with homogeneous weights $(1, 1, 2)$ and homogeneous dimension $Q = 4$. -/
noncomputable def nilDilation (r : ℝ) (p : TauCeti.Nil) : TauCeti.Nil :=
  TauCeti.Nil.mk (r * p.x) (r * p.y) (r ^ 2 * p.z)

/-- Symmetric homogeneous quasi-norm $|(x, y, z)| = \sqrt{x^2 + y^2 + |z - x y / 2|}$ on
`TauCeti.Nil`. -/
noncomputable def nilQuasiNorm (p : TauCeti.Nil) : ℝ :=
  Real.sqrt (p.x ^ 2 + p.y ^ 2 + |p.z - p.x * p.y / 2|)

private lemma continuous_nil_coords :
    Continuous TauCeti.Nil.x ∧ Continuous TauCeti.Nil.y ∧ Continuous TauCeti.Nil.z := by
  have hx : TauCeti.Nil.x = fun p ↦ (eNilHomeo p).1 := funext fun p ↦ by rw [eNilHomeo_apply]
  have hy : TauCeti.Nil.y = fun p ↦ (eNilHomeo p).2.1 := funext fun p ↦ by rw [eNilHomeo_apply]
  have hz : TauCeti.Nil.z = fun p ↦ (eNilHomeo p).2.2 := funext fun p ↦ by rw [eNilHomeo_apply]
  exact ⟨hx ▸ continuous_fst.comp eNilHomeo.continuous,
    hy ▸ continuous_fst.comp (continuous_snd.comp eNilHomeo.continuous),
    hz ▸ continuous_snd.comp (continuous_snd.comp eNilHomeo.continuous)⟩

private lemma continuous_nilQuasiNorm : Continuous nilQuasiNorm := by
  obtain ⟨hx, hy, hz⟩ := continuous_nil_coords
  exact (((hx.pow 2).add (hy.pow 2)).add (hz.sub ((hx.mul hy).div_const 2)).abs).sqrt

private noncomputable def sqSign (w : ℝ) : ℝ := w * |w|

private lemma sqSign_of_nonneg {w : ℝ} (hw : 0 ≤ w) : sqSign w = w ^ 2 := by
  simp [sqSign, abs_of_nonneg hw, sq]

private lemma sqSign_of_nonpos {w : ℝ} (hw : w ≤ 0) : sqSign w = -(w ^ 2) := by
  simp [sqSign, abs_of_nonpos hw, sq]

private noncomputable def sqSignInv (z' : ℝ) : ℝ :=
  if 0 ≤ z' then Real.sqrt z' else -Real.sqrt (-z')

private lemma sq_sqSignInv (z' : ℝ) : sqSignInv z' ^ 2 = |z'| := by
  dsimp [sqSignInv]
  split_ifs with hz
  · rw [Real.sq_sqrt hz, abs_of_nonneg hz]
  · rw [neg_sq, Real.sq_sqrt (by linarith), abs_of_neg (lt_of_not_ge hz)]

private lemma sqSignInv_sqSign (w : ℝ) : sqSignInv (sqSign w) = w := by
  dsimp [sqSignInv]
  split_ifs with h
  · rcases le_or_gt 0 w with hw | hw
    · rw [sqSign_of_nonneg hw, Real.sqrt_sq hw]
    · exfalso
      rw [sqSign_of_nonpos hw.le] at h
      nlinarith [pow_pos (neg_pos.mpr hw) 2]
  · have hw : w ≤ 0 := by
      by_contra hw_pos
      exact h (by rw [sqSign_of_nonneg (lt_of_not_ge hw_pos).le]; positivity)
    rw [sqSign_of_nonpos hw, neg_neg, Real.sqrt_sq_eq_abs, abs_of_nonpos hw, neg_neg]

private lemma sqSign_sqSignInv (z' : ℝ) : sqSign (sqSignInv z') = z' := by
  dsimp [sqSignInv]
  split_ifs with hz
  · rw [sqSign_of_nonneg (Real.sqrt_nonneg z'), Real.sq_sqrt hz]
  · rw [sqSign_of_nonpos (neg_nonpos.mpr (Real.sqrt_nonneg (-z'))), neg_sq,
      Real.sq_sqrt (by linarith), neg_neg]

private lemma ae_Ioi_union_Iio : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ) : Set ℝ) =ᵐ[volume] univ := by
  have hcompl : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ))ᶜ = ({0} : Set ℝ) := by
    ext t
    simp only [mem_compl_iff, mem_union, mem_Ioi, mem_Iio, not_or, not_lt, mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h0 ↦ ⟨h0.le, h0.ge⟩⟩
  have hmem : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ) : Set ℝ) ∈ ae volume := by
    rw [mem_ae_iff, hcompl, Real.volume_singleton]
  filter_upwards [hmem] with t ht
  exact ⟨fun _ ↦ mem_univ t, fun _ ↦ ht⟩

private lemma sqSign_ray_props :
    (sqSign '' Ioi (0 : ℝ) = Ioi 0 ∧
      (∀ w ∈ Ioi (0 : ℝ), HasDerivWithinAt sqSign (2 * w) (Ioi 0) w) ∧
      InjOn sqSign (Ioi 0)) ∧
    (sqSign '' Iio (0 : ℝ) = Iio 0 ∧
      (∀ w ∈ Iio (0 : ℝ), HasDerivWithinAt sqSign (-(2 * w)) (Iio 0) w) ∧
      InjOn sqSign (Iio 0)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · ext z
    simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ by rw [sqSign_of_nonneg hw.le]; positivity,
      fun hz ↦ ⟨Real.sqrt z, Real.sqrt_pos.mpr hz,
        by rw [sqSign_of_nonneg (Real.sqrt_nonneg z), Real.sq_sqrt hz.le]⟩⟩
  · intro w hw
    have hd : HasDerivWithinAt (fun t : ℝ ↦ t ^ 2) (2 * w) (Ioi 0) w := by
      simpa using (hasDerivAt_pow 2 w).hasDerivWithinAt
    exact hd.congr (fun t ht ↦ sqSign_of_nonneg (mem_Ioi.mp ht).le) (sqSign_of_nonneg hw.le)
  · intro a ha b hb hab
    rw [sqSign_of_nonneg ha.le, sqSign_of_nonneg hb.le] at hab
    nlinarith [mem_Ioi.mp ha, mem_Ioi.mp hb]
  · ext z
    simp only [mem_image, mem_Iio]
    refine ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ by
        rw [sqSign_of_nonpos hw.le]; linarith [pow_pos (neg_pos.mpr hw) 2],
      fun hz ↦ ⟨-Real.sqrt (-z), neg_lt_zero.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hz)),
        by rw [sqSign_of_nonpos (neg_nonpos.mpr (Real.sqrt_nonneg (-z))), neg_sq,
          Real.sq_sqrt (neg_nonneg.mpr hz.le), neg_neg]⟩⟩
  · intro w hw
    have hd : HasDerivWithinAt (fun t : ℝ ↦ -(t ^ 2)) (-(2 * w)) (Iio 0) w := by
      convert ((hasDerivAt_pow 2 w).neg).hasDerivWithinAt using 1
      ring
    exact hd.congr (fun t ht ↦ sqSign_of_nonpos (mem_Iio.mp ht).le) (sqSign_of_nonpos hw.le)
  · intro a ha b hb hab
    rw [sqSign_of_nonpos ha.le, sqSign_of_nonpos hb.le] at hab
    nlinarith [mem_Iio.mp ha, mem_Iio.mp hb]

private lemma lintegral_sqSign (h : ℝ → ℝ≥0∞) :
    ∫⁻ z : ℝ, h z = ∫⁻ w : ℝ, ENNReal.ofReal (2 * |w|) * h (sqSign w) := by
  obtain ⟨⟨himg_pos, hderiv_pos, hinj_pos⟩, ⟨himg_neg, hderiv_neg, hinj_neg⟩⟩ := sqSign_ray_props
  have hdisj : Disjoint (Ioi (0 : ℝ)) (Iio 0) :=
    disjoint_left.mpr fun _ ht1 ht2 ↦ (mem_Ioi.mp ht1).not_gt (mem_Iio.mp ht2)
  have hsplit : ∀ g : ℝ → ℝ≥0∞,
      ∫⁻ t : ℝ, g t = (∫⁻ t in Ioi (0 : ℝ), g t) + ∫⁻ t in Iio (0 : ℝ), g t := fun g ↦ by
    rw [← setLIntegral_univ, ← setLIntegral_congr ae_Ioi_union_Iio,
      lintegral_union measurableSet_Iio hdisj]
  rw [hsplit h, hsplit]
  congr 1
  · conv_lhs => rw [← himg_pos]
    rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv_pos hinj_pos]
    refine setLIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
    rw [abs_of_pos (by linarith [mem_Ioi.mp hw]), abs_of_pos hw]
  · conv_lhs => rw [← himg_neg]
    rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Iio hderiv_neg hinj_neg]
    refine setLIntegral_congr_fun measurableSet_Iio fun w hw ↦ ?_
    have hw_neg : w < 0 := hw
    rw [abs_of_pos (by linarith : 0 < -(2 * w)), abs_of_neg hw_neg]
    ring_nf

private lemma integral_sqSign {h : ℝ → ℝ} (hh : Integrable h volume) :
    ∫ z : ℝ, h z = ∫ w : ℝ, (2 * |w|) * h (sqSign w) := by
  obtain ⟨⟨himg_pos, hderiv_pos, hinj_pos⟩, ⟨himg_neg, hderiv_neg, hinj_neg⟩⟩ := sqSign_ray_props
  let g : ℝ → ℝ := fun w ↦ (2 * |w|) * h (sqSign w)
  have hg_int_pos : IntegrableOn g (Ioi 0) volume := by
    have hint_img : IntegrableOn h (sqSign '' Ioi 0) volume := himg_pos ▸ hh.integrableOn
    rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv_pos hinj_pos]
      at hint_img
    refine hint_img.congr_fun (fun w hw ↦ ?_) measurableSet_Ioi
    simp [g, smul_eq_mul, abs_of_pos hw, abs_of_pos (by linarith [mem_Ioi.mp hw] : 0 < 2 * w)]
  have hg_int_neg : IntegrableOn g (Iio 0) volume := by
    have hint_img : IntegrableOn h (sqSign '' Iio 0) volume := himg_neg ▸ hh.integrableOn
    rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Iio hderiv_neg hinj_neg]
      at hint_img
    refine hint_img.congr_fun (fun w hw ↦ ?_) measurableSet_Iio
    have hw_neg : w < 0 := hw
    simp [g, smul_eq_mul, abs_of_neg hw_neg, abs_of_pos (by linarith : 0 < -(2 * w))]
  have hdisj : Disjoint (Ioi (0 : ℝ)) (Iio 0) :=
    disjoint_left.mpr fun _ ht1 ht2 ↦ (mem_Ioi.mp ht1).not_gt (mem_Iio.mp ht2)
  rw [← setIntegral_univ, ← setIntegral_congr_set ae_Ioi_union_Iio,
    setIntegral_union hdisj measurableSet_Iio hh.integrableOn hh.integrableOn,
    ← setIntegral_univ (f := g), ← setIntegral_congr_set ae_Ioi_union_Iio,
    setIntegral_union hdisj measurableSet_Iio hg_int_pos hg_int_neg]
  congr 1
  · conv_lhs => rw [← himg_pos]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv_pos hinj_pos]
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
    simp [g, smul_eq_mul, abs_of_pos hw, abs_of_pos (by linarith [mem_Ioi.mp hw] : 0 < 2 * w)]
  · conv_lhs => rw [← himg_neg]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Iio hderiv_neg hinj_neg]
    refine setIntegral_congr_fun measurableSet_Iio fun w hw ↦ ?_
    have hw_neg : w < 0 := hw
    simp [g, smul_eq_mul, abs_of_neg hw_neg, abs_of_pos (by linarith : 0 < -(2 * w))]

private noncomputable def nilPsi (u : E₃) : TauCeti.Nil :=
  TauCeti.Nil.mk (u 0) (u 1) (sqSign (u 2) + u 0 * u 1 / 2)

private lemma continuous_nilPsi : Continuous nilPsi := by
  have h0 : Continuous fun u : E₃ ↦ u 0 := (EuclideanSpace.proj 0).continuous
  have h1 : Continuous fun u : E₃ ↦ u 1 := (EuclideanSpace.proj 1).continuous
  have h2 : Continuous fun u : E₃ ↦ u 2 := (EuclideanSpace.proj 2).continuous
  have heq : nilPsi = fun u : E₃ ↦
      eNilHomeo.symm (u 0, u 1, (u 2 * |u 2|) + u 0 * u 1 / 2) := by
    funext u
    rw [eNilHomeo_symm_apply]
    rfl
  rw [heq]
  exact eNilHomeo.symm.continuous.comp
    (h0.prodMk (h1.prodMk ((h2.mul h2.abs).add ((h0.mul h1).div_const 2))))

private lemma nilQuasiNorm_nilPsi (u : E₃) : nilQuasiNorm (nilPsi u) = ‖u‖ := by
  have habs : |sqSign (u 2)| = u 2 ^ 2 := by
    simp [sqSign, abs_mul, sq]
  rw [norm_E₃_eq]
  simp [nilQuasiNorm, nilPsi, habs]

private lemma nilPsi_smul {r : ℝ} (hr : 0 < r) (u : E₃) :
    nilPsi (r • u) = nilDilation r (nilPsi u) := by
  have hsq : sqSign (r * u 2) = r ^ 2 * sqSign (u 2) := by
    simp [sqSign, abs_mul, abs_of_pos hr]
    ring
  ext <;> simp [nilPsi, nilDilation, hsq]
  ring

private noncomputable def nilPsiSphereEquiv :
    Metric.sphere (0 : E₃) 1 ≃ {x : TauCeti.Nil // nilQuasiNorm x = 1} where
  toFun s := ⟨nilPsi s.1, by rw [nilQuasiNorm_nilPsi, mem_sphere_zero_iff_norm.mp s.2]⟩
  invFun y :=
    ⟨WithLp.toLp 2 ![y.1.x, y.1.y, sqSignInv (y.1.z - y.1.x * y.1.y / 2)], by
      rw [mem_sphere_zero_iff_norm, norm_E₃_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, sq_sqSignInv]
      exact y.2⟩
  left_inv s := by
    apply Subtype.ext
    ext i
    fin_cases i
    · simp [nilPsi]
    · simp [nilPsi]
    · change sqSignInv ((nilPsi s.1).z - (nilPsi s.1).x * (nilPsi s.1).y / 2) = s.1 2
      have hsub : (nilPsi s.1).z - (nilPsi s.1).x * (nilPsi s.1).y / 2 = sqSign (s.1 2) := by
        simp [nilPsi]
      rw [hsub, sqSignInv_sqSign]
  right_inv y := by
    apply Subtype.ext
    ext
    · simp [nilPsi]
    · simp [nilPsi]
    · simp only [nilPsi, TauCeti.Nil.z_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, sqSign_sqSignInv]
      ring

private noncomputable def nilPsiSphereHomeo :
    Metric.sphere (0 : E₃) 1 ≃ₜ {x : TauCeti.Nil // nilQuasiNorm x = 1} := by
  have : Fact (0 ≤ (1 : ℝ)) := ⟨zero_le_one⟩
  have hcont : Continuous nilPsiSphereEquiv := by
    change Continuous fun s : Metric.sphere (0 : E₃) 1 ↦
      (⟨nilPsi s.1, _⟩ : {x : TauCeti.Nil // nilQuasiNorm x = 1})
    exact (continuous_nilPsi.comp continuous_subtype_val).subtype_mk _
  exact hcont.homeoOfEquivCompactToT2

private noncomputable def prodToFin3MeasEquiv : (ℝ × ℝ × ℝ) ≃ᵐ (Fin 3 → ℝ) :=
  prodFin3Diffeo.toHomeomorph.toMeasurableEquiv

private lemma measurePreserving_prodToFin3 :
    MeasurePreserving prodToFin3MeasEquiv
      (volume : Measure (ℝ × ℝ × ℝ)) (volume : Measure (Fin 3 → ℝ)) := by
  refine ⟨prodToFin3MeasEquiv.measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply prodToFin3MeasEquiv.measurable (MeasurableSet.univ_pi hs)]
  have hpre : prodToFin3MeasEquiv ⁻¹' Set.univ.pi s = s 0 ×ˢ (s 1 ×ˢ s 2) := by
    ext p
    simp only [mem_preimage, Set.mem_pi, mem_prod]
    constructor
    · intro h
      simpa [prodToFin3MeasEquiv, prodFin3Diffeo] using
        ⟨h 0 (mem_univ 0), h 1 (mem_univ 1), h 2 (mem_univ 2)⟩
    · rintro ⟨h0, h1, h2⟩ i _
      fin_cases i <;> simpa [prodToFin3MeasEquiv, prodFin3Diffeo]
  rw [hpre]
  change (volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))
    (s 0 ×ˢ (s 1 ×ˢ s 2)) = ∏ i : Fin 3, volume (s i)
  rw [Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_three, mul_assoc]

private noncomputable def prodToE₃MeasEquiv : (ℝ × ℝ × ℝ) ≃ᵐ E₃ :=
  prodToFin3MeasEquiv.trans (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))

private lemma measurePreserving_prodToE₃ :
    MeasurePreserving prodToE₃MeasEquiv (volume : Measure (ℝ × ℝ × ℝ)) (volume : Measure E₃) :=
  measurePreserving_prodToFin3.trans (PiLp.volume_preserving_toLp (Fin 3))

private noncomputable def eNilMeasEquiv : TauCeti.Nil ≃ᵐ (ℝ × ℝ × ℝ) :=
  eNilHomeo.toMeasurableEquiv

private noncomputable def nilHaar : Measure TauCeti.Nil :=
  Measure.map eNilMeasEquiv.symm (volume : Measure (ℝ × ℝ × ℝ))

private lemma measurePreserving_eNilSymm :
    MeasurePreserving eNilMeasEquiv.symm (volume : Measure (ℝ × ℝ × ℝ)) nilHaar :=
  ⟨eNilMeasEquiv.symm.measurable, rfl⟩

private lemma nilHaar_isHaar : nilHaar.IsHaarMeasure := by
  have _ : IsFiniteMeasureOnCompacts nilHaar := by
    refine ⟨fun K hK ↦ ?_⟩
    change Measure.map eNilMeasEquiv.symm volume K < ⊤
    rw [eNilMeasEquiv.symm.map_apply]
    have hpre : eNilMeasEquiv.symm ⁻¹' K = eNilHomeo '' K := by
      change eNilHomeo.symm ⁻¹' K = eNilHomeo '' K
      ext q
      simp only [mem_preimage, mem_image]
      exact ⟨fun h ↦ ⟨eNilHomeo.symm q, h, eNilHomeo.apply_symm_apply q⟩,
        fun ⟨x, hx, hxq⟩ ↦ hxq ▸ (eNilHomeo.symm_apply_apply x).symm ▸ hx⟩
    rw [hpre]
    exact (hK.image eNilHomeo.continuous).measure_lt_top
  have _ : Measure.IsOpenPosMeasure nilHaar := by
    refine ⟨fun U hU hne ↦ ?_⟩
    change Measure.map eNilMeasEquiv.symm volume U ≠ 0
    rw [eNilMeasEquiv.symm.map_apply]
    have hopen : IsOpen (eNilHomeo.symm ⁻¹' U) := hU.preimage eNilHomeo.symm.continuous
    obtain ⟨p, hp⟩ := hne
    have hne' : (eNilHomeo.symm ⁻¹' U).Nonempty := ⟨eNilHomeo p, by simpa using hp⟩
    exact (hopen.measure_pos volume hne').ne'
  have _ : Measure.IsMulLeftInvariant nilHaar := by
    refine ⟨fun g ↦ ?_⟩
    ext s hs
    have hmeas_mul : Measurable (fun p : TauCeti.Nil ↦ g * p) :=
      (continuous_const.mul continuous_id).measurable
    rw [Measure.map_apply hmeas_mul hs]
    change Measure.map eNilMeasEquiv.symm volume ((fun p ↦ g * p) ⁻¹' s) =
      Measure.map eNilMeasEquiv.symm volume s
    rw [eNilMeasEquiv.symm.map_apply, eNilMeasEquiv.symm.map_apply]
    let f : ℝ × ℝ × ℝ → ℝ≥0∞ := (eNilMeasEquiv.symm ⁻¹' s).indicator 1
    have hs3 : MeasurableSet (eNilMeasEquiv.symm ⁻¹' s) := eNilMeasEquiv.symm.measurable hs
    have hf : Measurable f := measurable_const.indicator hs3
    have hpre_eq : eNilMeasEquiv.symm ⁻¹' ((fun p ↦ g * p) ⁻¹' s) =
        (fun p : ℝ × ℝ × ℝ ↦ (g.x + p.1, g.y + p.2.1, g.z + p.2.2 + g.x * p.2.1)) ⁻¹'
          (eNilMeasEquiv.symm ⁻¹' s) := by
      ext p
      simp only [mem_preimage]
      have hmul_eq : g * eNilMeasEquiv.symm p =
          eNilMeasEquiv.symm (g.x + p.1, g.y + p.2.1, g.z + p.2.2 + g.x * p.2.1) := by
        change g * eNilHomeo.symm p = eNilHomeo.symm _
        rw [eNilHomeo_symm_apply, eNilHomeo_symm_apply]
        ext <;> simp
      rw [hmul_eq]
    have hmeas_sh : Measurable fun p : ℝ × ℝ × ℝ ↦
        (g.x + p.1, g.y + p.2.1, g.z + p.2.2 + g.x * p.2.1) := by fun_prop
    rw [hpre_eq, ← lintegral_indicator_one (hmeas_sh hs3), ← lintegral_indicator_one hs3]
    have hf_shift : Measurable fun p : ℝ × ℝ × ℝ ↦
        f (g.x + p.1, g.y + p.2.1, g.z + p.2.2 + g.x * p.2.1) := hf.comp hmeas_sh
    calc
      (∫⁻ p : ℝ × ℝ × ℝ, f (g.x + p.1, g.y + p.2.1, g.z + p.2.2 + g.x * p.2.1) ∂volume) =
          ∫⁻ x : ℝ, ∫⁻ y : ℝ, ∫⁻ z : ℝ, f (g.x + x, g.y + y, g.z + z + g.x * y) := by
        change ∫⁻ p : ℝ × (ℝ × ℝ), f (g.x + p.1, g.y + p.2.1, g.z + p.2.2 + g.x * p.2.1)
          ∂(volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ)) = _
        rw [lintegral_prod _ hf_shift.aemeasurable]
        refine lintegral_congr fun x ↦ ?_
        exact lintegral_prod _ (hf_shift.comp (measurable_const.prodMk measurable_id)).aemeasurable
      _ = ∫⁻ x : ℝ, ∫⁻ y : ℝ, ∫⁻ z : ℝ, f (g.x + x, g.y + y, z) := by
        refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
        have hsh : ∀ z : ℝ, g.z + z + g.x * y = (g.z + g.x * y) + z := fun _ ↦ by ring
        simp_rw [hsh]
        exact lintegral_add_left_eq_self (fun z ↦ f (g.x + x, g.y + y, z)) (g.z + g.x * y)
      _ = ∫⁻ x : ℝ, ∫⁻ y : ℝ, ∫⁻ z : ℝ, f (g.x + x, y, z) := by
        refine lintegral_congr fun x ↦ ?_
        exact lintegral_add_left_eq_self (fun y ↦ ∫⁻ z : ℝ, f (g.x + x, y, z)) g.y
      _ = ∫⁻ x : ℝ, ∫⁻ y : ℝ, ∫⁻ z : ℝ, f (x, y, z) :=
        lintegral_add_left_eq_self (fun x ↦ ∫⁻ y : ℝ, ∫⁻ z : ℝ, f (x, y, z)) g.x
      _ = ∫⁻ p : ℝ × ℝ × ℝ, f p ∂volume := by
        symm
        change ∫⁻ p : ℝ × (ℝ × ℝ), f p
          ∂(volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ)) = _
        rw [lintegral_prod _ hf.aemeasurable]
        refine lintegral_congr fun x ↦ ?_
        exact lintegral_prod _ (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable
  exact {}

private lemma nilHaar_sigmaFinite : SigmaFinite nilHaar :=
  eNilMeasEquiv.symm.sigmaFinite_map

private lemma measurable_nilPsi : Measurable nilPsi :=
  continuous_nilPsi.measurable

private lemma nilLintegral_eq_E₃ {f : TauCeti.Nil → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂nilHaar = ∫⁻ u : E₃, ENNReal.ofReal (2 * |u 2|) * f (nilPsi u) ∂volume := by
  let f3 : ℝ × ℝ × ℝ → ℝ≥0∞ := f ∘ eNilMeasEquiv.symm
  have hf3 : Measurable f3 := hf.comp eNilMeasEquiv.symm.measurable
  have hg3_meas : Measurable fun q : ℝ × ℝ × ℝ ↦
      ENNReal.ofReal (2 * |q.2.2|) * f (nilPsi (prodToE₃MeasEquiv q)) := by
    refine (ENNReal.measurable_ofReal.comp ?_).mul
      (hf.comp (measurable_nilPsi.comp prodToE₃MeasEquiv.measurable))
    fun_prop
  calc
    (∫⁻ p, f p ∂nilHaar) = ∫⁻ q : ℝ × ℝ × ℝ, f3 q ∂volume :=
      eNilMeasEquiv.symm.measurableEmbedding.lintegral_map f
    _ = ∫⁻ x : ℝ, ∫⁻ y : ℝ, ∫⁻ z : ℝ, f3 (x, y, z) := by
      change ∫⁻ q : ℝ × (ℝ × ℝ), f3 q
        ∂(volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ)) = _
      rw [lintegral_prod _ hf3.aemeasurable]
      refine lintegral_congr fun x ↦ ?_
      exact lintegral_prod _ (hf3.comp (measurable_const.prodMk measurable_id)).aemeasurable
    _ = ∫⁻ x : ℝ, ∫⁻ y : ℝ, ∫⁻ z' : ℝ, f3 (x, y, z' + x * y / 2) := by
      refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
      exact (lintegral_add_right_eq_self (fun z ↦ f3 (x, y, z)) (x * y / 2)).symm
    _ = ∫⁻ x : ℝ, ∫⁻ y : ℝ, ∫⁻ w : ℝ,
          ENNReal.ofReal (2 * |w|) * f3 (x, y, sqSign w + x * y / 2) := by
      refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
      exact lintegral_sqSign fun z' ↦ f3 (x, y, z' + x * y / 2)
    _ = ∫⁻ q : ℝ × ℝ × ℝ,
          ENNReal.ofReal (2 * |q.2.2|) * f (nilPsi (prodToE₃MeasEquiv q)) ∂volume := by
      symm
      change ∫⁻ q : ℝ × (ℝ × ℝ),
        ENNReal.ofReal (2 * |q.2.2|) * f (nilPsi (prodToE₃MeasEquiv q))
        ∂(volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ)) = _
      rw [lintegral_prod _ hg3_meas.aemeasurable]
      refine lintegral_congr fun x ↦ ?_
      rw [lintegral_prod
        (fun y : ℝ × ℝ ↦ ENNReal.ofReal (2 * |(x, y).2.2|) * f (nilPsi (prodToE₃MeasEquiv (x, y))))
        (hg3_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable]
      refine lintegral_congr fun y ↦ lintegral_congr fun w ↦ ?_
      have hpsi : eNilMeasEquiv.symm (x, y, sqSign w + x * y / 2) =
          nilPsi (prodToE₃MeasEquiv (x, y, w)) := by
        change eNilHomeo.symm (x, y, sqSign w + x * y / 2) = _
        rw [eNilHomeo_symm_apply]
        rfl
      dsimp [f3]
      rw [hpsi]
    _ = ∫⁻ u : E₃, ENNReal.ofReal (2 * |u 2|) * f (nilPsi u) ∂volume := by
      let gE : E₃ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (2 * |u 2|) * f (nilPsi u)
      have hcongr :
          (∫⁻ q : ℝ × ℝ × ℝ,
            ENNReal.ofReal (2 * |q.2.2|) * f (nilPsi (prodToE₃MeasEquiv q)) ∂volume) =
            ∫⁻ q : ℝ × ℝ × ℝ, gE (prodToE₃MeasEquiv q) ∂volume :=
        lintegral_congr fun q ↦ rfl
      rw [hcongr]
      exact measurePreserving_prodToE₃.lintegral_comp_emb prodToE₃MeasEquiv.measurableEmbedding gE

private noncomputable def nilSphereWeight (s : Metric.sphere (0 : E₃) 1) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * |s.1 2|)

private lemma measurable_nilSphereWeight : Measurable nilSphereWeight := by
  have hcont : Continuous fun s : Metric.sphere (0 : E₃) 1 ↦ 2 * |s.1 2| :=
    continuous_const.mul (((EuclideanSpace.proj 2).continuous.comp continuous_subtype_val).abs)
  exact ENNReal.measurable_ofReal.comp hcont.measurable

private noncomputable def nilSphereMeasure :
    Measure {x : TauCeti.Nil // nilQuasiNorm x = 1} :=
  Measure.map nilPsiSphereHomeo
    ((volume : Measure E₃).toSphere.withDensity nilSphereWeight)

private lemma nilSphereMeasure_univ_lt_top : nilSphereMeasure univ < ⊤ := by
  change Measure.map nilPsiSphereHomeo
    ((volume : Measure E₃).toSphere.withDensity nilSphereWeight) univ < ⊤
  rw [Measure.map_apply nilPsiSphereHomeo.continuous.measurable MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hle : ∀ s : Metric.sphere (0 : E₃) 1, nilSphereWeight s ≤ ENNReal.ofReal 2 := by
    intro s
    refine ENNReal.ofReal_le_ofReal ?_
    have hnorm1 : ‖s.1‖ = 1 := mem_sphere_zero_iff_norm.mp s.2
    have hsq_sum : s.1 0 ^ 2 + s.1 1 ^ 2 + s.1 2 ^ 2 = 1 := by
      have h1 : Real.sqrt (s.1 0 ^ 2 + s.1 1 ^ 2 + s.1 2 ^ 2) ^ 2 = 1 := by
        rw [← norm_E₃_eq, hnorm1, one_pow]
      rwa [Real.sq_sqrt (by positivity)] at h1
    have habs_sq : |s.1 2| ^ 2 ≤ 1 := by
      rw [sq_abs]
      linarith [sq_nonneg (s.1 0), sq_nonneg (s.1 1)]
    nlinarith [abs_nonneg (s.1 2)]
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private lemma nilLintegral_polar {f : TauCeti.Nil → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂nilHaar =
      ∫⁻ r in Ioi (0 : ℝ),
        ∫⁻ y : {x : TauCeti.Nil // nilQuasiNorm x = 1},
          f (nilDilation r y.1) *
            ENNReal.ofReal (r ^ ((∑ i : Fin 3, (![1, 1, 2] : Fin 3 → ℝ) i) - 1))
          ∂nilSphereMeasure := by
  have hsum : (∑ i : Fin 3, (![1, 1, 2] : Fin 3 → ℝ) i) - 1 = 3 := by
    rw [Fin.sum_univ_three]
    norm_num
  rw [hsum, nilLintegral_eq_E₃ hf]
  have hmeas_E₃ : Measurable fun u : E₃ ↦ ENNReal.ofReal (2 * |u 2|) * f (nilPsi u) := by
    have h2 : Continuous fun u : E₃ ↦ 2 * |u 2| :=
      continuous_const.mul ((EuclideanSpace.proj 2).continuous.abs)
    exact (ENNReal.measurable_ofReal.comp h2.measurable).mul (hf.comp measurable_nilPsi)
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := (volume : Measure E₃)) hmeas_E₃]
  have hmeas_prod :
      Measurable fun p : Metric.sphere (0 : E₃) 1 × ℝ ↦
        ENNReal.ofReal (p.2 ^ (Module.finrank ℝ E₃ - 1)) *
          (ENNReal.ofReal (2 * |(p.2 • (p.1 : E₃)) 2|) * f (nilPsi (p.2 • (p.1 : E₃)))) :=
    (ENNReal.measurable_ofReal.comp (continuous_snd.pow _).measurable).mul
      (hmeas_E₃.comp (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)).measurable)
  rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr0 : 0 < r := hr
  have hfin : Module.finrank ℝ E₃ - 1 = 2 := by
    rw [finrank_euclideanSpace_fin]
  simp_rw [hfin]
  change (∫⁻ s : Metric.sphere (0 : E₃) 1,
      ENNReal.ofReal (r ^ 2) *
        (ENNReal.ofReal (2 * |(r • (s : E₃)) 2|) * f (nilPsi (r • (s : E₃))))
      ∂(volume : Measure E₃).toSphere) =
    ∫⁻ y : {x : TauCeti.Nil // nilQuasiNorm x = 1},
      f (nilDilation r y.1) * ENNReal.ofReal (r ^ (3 : ℝ))
      ∂Measure.map nilPsiSphereHomeo
        ((volume : Measure E₃).toSphere.withDensity nilSphereWeight)
  rw [nilPsiSphereHomeo.measurableEmbedding.lintegral_map]
  have hmeas_inner : Measurable fun s : Metric.sphere (0 : E₃) 1 ↦
      f (nilDilation r (nilPsiSphereHomeo s).1) * ENNReal.ofReal (r ^ (3 : ℝ)) := by
    have hdil : Continuous (nilDilation r) := by
      obtain ⟨hx, hy, hz⟩ := continuous_nil_coords
      have heq : nilDilation r = fun p ↦ eNilHomeo.symm (r * p.x, r * p.y, r ^ 2 * p.z) := by
        funext p
        rw [eNilHomeo_symm_apply]
        rfl
      rw [heq]
      exact eNilHomeo.symm.continuous.comp
        ((continuous_const.mul hx).prodMk
          ((continuous_const.mul hy).prodMk (continuous_const.mul hz)))
    exact (hf.comp (hdil.measurable.comp
      (measurable_subtype_coe.comp nilPsiSphereHomeo.continuous.measurable))).mul measurable_const
  rw [lintegral_withDensity_eq_lintegral_mul _ measurable_nilSphereWeight hmeas_inner]
  refine lintegral_congr fun s ↦ ?_
  dsimp only [Pi.mul_apply]
  have hpsi_eq : (nilPsiSphereHomeo s).1 = nilPsi s.1 := rfl
  have hsnd_smul : (r • s.1) 2 = r * s.1 2 := rfl
  rw [hpsi_eq, nilPsi_smul hr0 s.1, hsnd_smul, abs_mul, abs_of_pos hr0,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hfactor :
      ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (2 * (r * |s.1 2|)) =
        nilSphereWeight s * ENNReal.ofReal (r ^ 3) := by
    dsimp [nilSphereWeight]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  calc
    ENNReal.ofReal (r ^ 2) *
        (ENNReal.ofReal (2 * (r * |s.1 2|)) * f (nilDilation r (nilPsi s.1))) =
        (ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (2 * (r * |s.1 2|))) *
          f (nilDilation r (nilPsi s.1)) := by ring
    _ = nilSphereWeight s * ENNReal.ofReal (r ^ 3) * f (nilDilation r (nilPsi s.1)) := by
      rw [hfactor]
    _ = nilSphereWeight s * (f (nilDilation r (nilPsi s.1)) * ENNReal.ofReal (r ^ 3)) := by
      ring

private lemma nilSphereMeasure_univ_pos : 0 < nilSphereMeasure univ := by
  have _ : nilHaar.IsHaarMeasure := nilHaar_isHaar
  by_contra h0
  have hzero : nilSphereMeasure = 0 :=
    Measure.measure_univ_eq_zero.mp (nonpos_iff_eq_zero.mp (le_of_not_gt h0))
  let B : Set TauCeti.Nil := {p | nilQuasiNorm p < 1}
  have hB_open : IsOpen B := isOpen_lt continuous_nilQuasiNorm continuous_const
  have hB_ne : B.Nonempty := ⟨1, by simp [B, nilQuasiNorm]⟩
  have hB_pos : 0 < nilHaar B := hB_open.measure_pos nilHaar hB_ne
  have hf_meas : Measurable (B.indicator (1 : TauCeti.Nil → ℝ≥0∞)) :=
    measurable_const.indicator hB_open.measurableSet
  have hpol := nilLintegral_polar hf_meas
  rw [lintegral_indicator_one hB_open.measurableSet, hzero] at hpol
  simp only [lintegral_zero_measure, lintegral_const, zero_mul] at hpol
  exact hB_pos.ne' hpol

private lemma nilIntegral_polar {f : TauCeti.Nil → ℝ} (hf : Integrable f nilHaar) :
    ∫ x, f x ∂nilHaar =
      ∫ r in Ioi (0 : ℝ),
        ∫ y : {x : TauCeti.Nil // nilQuasiNorm x = 1},
          f (nilDilation r y.1) * r ^ ((∑ i : Fin 3, (![1, 1, 2] : Fin 3 → ℝ) i) - 1)
          ∂nilSphereMeasure := by
  have hsum : (∑ i : Fin 3, (![1, 1, 2] : Fin 3 → ℝ) i) - 1 = 3 := by
    rw [Fin.sum_univ_three]
    norm_num
  rw [hsum]
  let gE₃ : E₃ → ℝ := fun u ↦ (2 * |u 2|) * f (nilPsi u)
  have hgE₃_int : Integrable gE₃ volume := by
    have hw_cont : Continuous fun u : E₃ ↦ 2 * |u 2| :=
      continuous_const.mul ((EuclideanSpace.proj 2).continuous.abs)
    let fm : TauCeti.Nil → ℝ := hf.1.mk f
    have hfm_meas : Measurable fm := hf.1.measurable_mk
    have hfm_ae : f =ᵐ[nilHaar] fm := hf.1.ae_eq_mk
    have hg_ae : gE₃ =ᵐ[volume] fun u : E₃ ↦ (2 * |u 2|) * fm (nilPsi u) := by
      let indSet : Set TauCeti.Nil := toMeasurable nilHaar {p | f p ≠ fm p}
      let indFn : TauCeti.Nil → ℝ≥0∞ := indSet.indicator fun _ ↦ 1
      have hind_meas : Measurable indFn :=
        measurable_const.indicator (measurableSet_toMeasurable _ _)
      have hmeas_ind :
          Measurable fun u : E₃ ↦ ENNReal.ofReal (2 * |u 2|) * indFn (nilPsi u) :=
        (ENNReal.measurable_ofReal.comp hw_cont.measurable).mul (hind_meas.comp measurable_nilPsi)
      have hto0 : ∫⁻ u : E₃, ENNReal.ofReal (2 * |u 2|) * indFn (nilPsi u) ∂volume = 0 := by
        rw [← nilLintegral_eq_E₃ hind_meas]
        change ∫⁻ p, indSet.indicator 1 p ∂nilHaar = 0
        rw [lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]
        exact hfm_ae
      rw [lintegral_eq_zero_iff hmeas_ind] at hto0
      filter_upwards [hto0] with u hu
      by_cases hw0 : 2 * |u 2| = 0
      · simp [gE₃, hw0]
      · have hpos : ENNReal.ofReal (2 * |u 2|) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hw0))).ne'
        have hind0 : indFn (nilPsi u) = 0 := by
          rcases mul_eq_zero.mp hu with h1 | h2
          · exact absurd h1 hpos
          · exact h2
        have hnot_mem : nilPsi u ∉ {p | f p ≠ fm p} := fun hm ↦ by
          have hmem : nilPsi u ∈ indSet := subset_toMeasurable nilHaar {p | f p ≠ fm p} hm
          simp [indFn, hmem] at hind0
        have heq : f (nilPsi u) = fm (nilPsi u) := not_not.mp hnot_mem
        simp [gE₃, heq]
    have hgm_int : Integrable (fun u : E₃ ↦ (2 * |u 2|) * fm (nilPsi u)) volume := by
      refine ⟨hw_cont.aestronglyMeasurable.mul
        (hfm_meas.comp measurable_nilPsi).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have henorm : ∀ u : E₃,
          ‖(2 * |u 2|) * fm (nilPsi u)‖ₑ =
            ENNReal.ofReal (2 * |u 2|) * ‖fm (nilPsi u)‖ₑ := by
        intro u
        rw [eNorm_mul, Real.eNorm_eq_ofReal (by positivity)]
      simp_rw [henorm]
      rw [← nilLintegral_eq_E₃ hfm_meas.eNorm]
      have hfm_int : Integrable fm nilHaar := hf.congr hfm_ae
      exact hasFiniteIntegral_iff_eNorm.mp hfm_int.2
    exact hgm_int.congr hg_ae.symm
  have hEq_E₃ : ∫ x, f x ∂nilHaar = ∫ u : E₃, gE₃ u ∂volume := by
    let f3 : ℝ × ℝ × ℝ → ℝ := f ∘ eNilMeasEquiv.symm
    have hf3 : Integrable f3 volume :=
      (measurePreserving_eNilSymm.integrable_comp_emb eNilMeasEquiv.symm.measurableEmbedding).mpr hf
    let g3 : ℝ × ℝ × ℝ → ℝ := gE₃ ∘ prodToE₃MeasEquiv
    have hg3 : Integrable g3 volume :=
      (measurePreserving_prodToE₃.integrable_comp_emb prodToE₃MeasEquiv.measurableEmbedding).mpr
        hgE₃_int
    calc
      (∫ x, f x ∂nilHaar) = ∫ q : ℝ × ℝ × ℝ, f3 q ∂volume :=
        (measurePreserving_eNilSymm.integral_comp eNilMeasEquiv.symm.measurableEmbedding f).symm
      _ = ∫ x : ℝ, ∫ yz : ℝ × ℝ, f3 (x, yz) := integral_prod f3 hf3
      _ = ∫ x : ℝ, ∫ y : ℝ, ∫ z : ℝ, f3 (x, y, z) := by
        refine integral_congr_ae ?_
        filter_upwards [hf3.prod_right_ae] with x hx
        exact integral_prod (fun yz ↦ f3 (x, yz)) hx
      _ = ∫ x : ℝ, ∫ y : ℝ, ∫ w : ℝ, g3 (x, y, w) := by
        refine integral_congr_ae ?_
        filter_upwards [hf3.prod_right_ae] with x hx
        refine integral_congr_ae ?_
        filter_upwards [hx.prod_right_ae] with y hy
        have hy_shift : Integrable (fun z' : ℝ ↦ f3 (x, y, z' + x * y / 2)) volume :=
          hy.comp_add_right (x * y / 2)
        rw [← integral_add_right_eq_self (fun z' ↦ f3 (x, y, z')) (x * y / 2),
          integral_sqSign hy_shift]
        refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
        have hpsi : eNilMeasEquiv.symm (x, y, sqSign w + x * y / 2) =
            nilPsi (prodToE₃MeasEquiv (x, y, w)) := by
          change eNilHomeo.symm (x, y, sqSign w + x * y / 2) = _
          rw [eNilHomeo_symm_apply]
          rfl
        dsimp [f3, g3, gE₃]
        rw [hpsi]
        rfl
      _ = ∫ x : ℝ, ∫ yw : ℝ × ℝ, g3 (x, yw) := by
        refine integral_congr_ae ?_
        filter_upwards [hg3.prod_right_ae] with x hx
        exact (integral_prod (fun yw ↦ g3 (x, yw)) hx).symm
      _ = ∫ q : ℝ × ℝ × ℝ, g3 q ∂volume := (integral_prod g3 hg3).symm
      _ = ∫ u : E₃, gE₃ u ∂volume :=
        measurePreserving_prodToE₃.integral_comp prodToE₃MeasEquiv.measurableEmbedding gE₃
  rw [hEq_E₃,
    TauCeti.integral_eq_integral_Ioi_integral_toSphere (μ := (volume : Measure E₃)) gE₃ hgE₃_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr0 : 0 < r := hr
  have hfin : Module.finrank ℝ E₃ - 1 = 2 := by
    rw [finrank_euclideanSpace_fin]
  rw [hfin, ← integral_smul]
  change (∫ s : Metric.sphere (0 : E₃) 1,
      (r ^ 2) • gE₃ (r • (s : E₃)) ∂(volume : Measure E₃).toSphere) =
    ∫ y : {x : TauCeti.Nil // nilQuasiNorm x = 1},
      f (nilDilation r y.1) * r ^ (3 : ℝ)
      ∂Measure.map nilPsiSphereHomeo
        ((volume : Measure E₃).toSphere.withDensity nilSphereWeight)
  rw [nilPsiSphereHomeo.measurableEmbedding.integral_map,
    integral_withDensity_eq_integral_toReal_smul measurable_nilSphereWeight
      (Filter.Eventually.of_forall fun s ↦ by
        dsimp [nilSphereWeight]; exact ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  have hpsi_eq : (nilPsiSphereHomeo s).1 = nilPsi s.1 := rfl
  dsimp [gE₃, nilSphereWeight]
  rw [ENNReal.toReal_ofReal (by positivity), hpsi_eq, nilPsi_smul hr0 s.1,
    abs_mul, abs_of_pos hr0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring

end NilInstantiation

/-- Concrete non-abelian instantiation of `HomogeneousLieGroup` on the 3D real Heisenberg Lie group
`TauCeti.Nil` with dilation weights $(1, 1, 2)$, homogeneous dimension $Q = 4$, and symmetric
homogeneous quasi-norm $|(x, y, z)| = \sqrt{x^2 + y^2 + |z - x y / 2|}$. -/
noncomputable def nilHomogeneousLieGroup : HomogeneousLieGroup where
  Carrier := TauCeti.Nil
  dim := 3
  dim_pos := by norm_num
  group := inferInstance
  topSpace := inferInstance
  t2Space := inferInstance
  measSpace := nilMeasSpace
  borelSpace := nilBorelSpace
  Model := ℝ × ℝ × ℝ
  normedModel := inferInstance
  spaceModel := inferInstance
  charted := inferInstance
  isManifold := inferInstance
  lieGroup := nilLieGroup
  coords := nilCoords
  coords_one := by
    ext i
    rw [nilCoords_apply]
    fin_cases i <;> simp
  exponents := ![1, 1, 2]
  exponents_pos i := by
    fin_cases i <;> norm_num
  dilation := nilDilation
  dilation_isMulAut {r} hr := by
    refine ⟨{
      toFun := nilDilation r
      invFun := nilDilation r⁻¹
      left_inv := fun p ↦ by
        have hr2 : r⁻¹ ^ 2 * (r ^ 2 * p.z) = p.z := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow, one_mul]
        ext
        · simp [nilDilation, hr.ne']
        · simp [nilDilation, hr.ne']
        · simpa [nilDilation] using hr2
      right_inv := fun p ↦ by
        have hr2 : r ^ 2 * (r⁻¹ ^ 2 * p.z) = p.z := by
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]
        ext
        · simp [nilDilation, hr.ne']
        · simp [nilDilation, hr.ne']
        · simpa [nilDilation] using hr2
      map_mul' := fun p q ↦ by
        ext
        · simp [nilDilation]
          ring
        · simp [nilDilation]
          ring
        · simp [nilDilation]
          ring
    }, fun _ ↦ rfl⟩
  coords_dilation {r} hr x i := by
    rw [nilCoords_apply, nilCoords_apply]
    fin_cases i
    · simp [nilDilation]
    · simp [nilDilation]
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        nilDilation, TauCeti.Nil.z_mk, Real.rpow_two]
  haar := nilHaar
  isHaar := nilHaar_isHaar
  sigmaFiniteHaar := nilHaar_sigmaFinite
  quasiNorm := nilQuasiNorm
  continuous_quasiNorm := continuous_nilQuasiNorm
  quasiNorm_nonneg _ := Real.sqrt_nonneg _
  quasiNorm_inv p := by
    dsimp [nilQuasiNorm]
    congr 1
    have hsub : p⁻¹.z - p⁻¹.x * p⁻¹.y / 2 = -(p.z - p.x * p.y / 2) := by
      simp
      ring
    rw [hsub, abs_neg]
    simp
  quasiNorm_dilation {r} hr p := by
    dsimp [nilQuasiNorm, nilDilation]
    simp only [TauCeti.Nil.x_mk, TauCeti.Nil.y_mk, TauCeti.Nil.z_mk]
    have hsub :
        (r ^ 2 * p.z - r * p.x * (r * p.y) / 2) = r ^ 2 * (p.z - p.x * p.y / 2) := by
      ring
    have hrad :
        (r * p.x) ^ 2 + (r * p.y) ^ 2 + |r ^ 2 * p.z - r * p.x * (r * p.y) / 2| =
          r ^ 2 * (p.x ^ 2 + p.y ^ 2 + |p.z - p.x * p.y / 2|) := by
      rw [hsub, abs_mul, abs_of_pos (sq_pos_of_pos hr)]
      ring
    rw [hrad, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  quasiNorm_eq_zero p := by
    dsimp [nilQuasiNorm]
    rw [Real.sqrt_eq_zero (by positivity)]
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    have hx0 : p.x = 0 := by
      nlinarith [sq_nonneg p.x, sq_nonneg p.y, abs_nonneg (p.z - p.x * p.y / 2)]
    have hy0 : p.y = 0 := by
      nlinarith [sq_nonneg p.x, sq_nonneg p.y, abs_nonneg (p.z - p.x * p.y / 2)]
    have habs0 : |p.z - p.x * p.y / 2| = 0 := by
      nlinarith [sq_nonneg p.x, sq_nonneg p.y, abs_nonneg (p.z - p.x * p.y / 2)]
    have hz0 : p.z = 0 := by
      have hsub0 : p.z - p.x * p.y / 2 = 0 := abs_eq_zero.mp habs0
      linarith [show p.x * p.y / 2 = 0 by simp [hx0]]
    ext <;> simp [hx0, hy0, hz0]
  sphereMeasure := nilSphereMeasure
  sphereMeasure_univ_pos := nilSphereMeasure_univ_pos
  sphereMeasure_univ_lt_top := nilSphereMeasure_univ_lt_top
  lintegral_polar := fun _ hf ↦ nilLintegral_polar hf
  integral_polar := fun _ hf ↦ nilIntegral_polar hf

/-- Homogeneous dimension $Q = 4$ of the 3D Heisenberg Lie group `nilHomogeneousLieGroup`. -/
@[simp]
theorem nilHomogeneousLieGroup_homogDim : nilHomogeneousLieGroup.homogDim = 4 := by
  rw [HomogeneousLieGroup.homogDim_def]
  change ∑ i : Fin 3, (![1, 1, 2] : Fin 3 → ℝ) i = 4
  rw [Fin.sum_univ_three]
  norm_num

/-- Non-commutativity of the group multiplication on `nilHomogeneousLieGroup` (`TauCeti.Nil`). -/
theorem nil_not_mul_comm :
    ∃ x y : nilHomogeneousLieGroup.Carrier, x * y ≠ y * x := by
  refine ⟨TauCeti.Nil.mk 1 0 0, TauCeti.Nil.mk 0 1 0, fun h ↦ ?_⟩
  change (TauCeti.Nil.mk 1 0 0 : TauCeti.Nil) * TauCeti.Nil.mk 0 1 0 =
    TauCeti.Nil.mk 0 1 0 * TauCeti.Nil.mk 1 0 0 at h
  have hz := congrArg TauCeti.Nil.z h
  simp at hz

/-- Joint non-vacuity of all standing and local hypotheses of the homogeneous-group reverse Hardy
characterization on the non-abelian 3D Heisenberg Lie group `nilHomogeneousLieGroup`: with $Q = 4$,
$p = 1/2 \in (0, 1)$, $q = -1 < 0$, $\alpha = -8$, and $\beta = 0$, the group is non-abelian and all
three parameter conditions hold simultaneously. -/
theorem corollary_3_1_hypotheses_nonvacuous :
    ∃ (G : HomogeneousLieGroup) (p q α β : ℝ),
      (∃ x y : G.Carrier, x * y ≠ y * x) ∧
      q < 0 ∧
      p ∈ Ioo (0 : ℝ) 1 ∧
      α + G.homogDim < 0 ∧
      β * (1 - conjugateExponent p) + G.homogDim > 0 ∧
      (G.homogDim + α) / q + (G.homogDim + β * (1 - conjugateExponent p)) / conjugateExponent p =
        0 := by
  refine ⟨nilHomogeneousLieGroup, 1 / 2, -1, -8, 0, nil_not_mul_comm, by norm_num,
    ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · rw [nilHomogeneousLieGroup_homogDim]
    norm_num
  · rw [nilHomogeneousLieGroup_homogDim, conjugateExponent_def]
    norm_num
  · rw [nilHomogeneousLieGroup_homogDim, conjugateExponent_def]
    norm_num

/-- Formal refutation of the homogeneous-group reverse Hardy equivalence: it is false that for every
homogeneous Lie group $\mathbb{G}$, $q < 0$, $p \in (0, 1)$, and $\alpha, \beta \in \mathbb{R}$,
the reverse integral Hardy inequality holds for some $C > 0$ if and only if $\alpha + Q < 0$,
$\beta(1 - p') + Q > 0$, and $\frac{Q + \alpha}{q} + \frac{Q + \beta(1 - p')}{p'} = 0$. -/
theorem not_corollary_3_1_iff :
    ¬ (∀ (G : HomogeneousLieGroup) {p q α β : ℝ},
        q < 0 → p ∈ Ioo (0 : ℝ) 1 →
        ((∃ C : ℝ, 0 < C ∧ HomogeneousReverseHardyWith G p q α β C) ↔
          (α + G.homogDim < 0 ∧
            β * (1 - conjugateExponent p) + G.homogDim > 0 ∧
            (G.homogDim + α) / q +
              (G.homogDim + β * (1 - conjugateExponent p)) / conjugateExponent p = 0))) := by
  intro hall
  obtain ⟨G, p, q, α, β, _, hq, hp, h1, h2, h3⟩ := corollary_3_1_hypotheses_nonvacuous
  obtain ⟨C, hC, hHardy⟩ := (hall G hq hp).mpr ⟨h1, h2, h3⟩
  exact not_homogeneousReverseHardyWith G hp hq hC hHardy

/-- Formal refutation of the sharp-constant claim for the homogeneous-group reverse Hardy
inequality: under the jointly satisfiable parameter hypotheses on `nilHomogeneousLieGroup`, no
constant $C$ in the claimed interval satisfies `HomogeneousReverseHardyWith`. -/
theorem not_corollary_3_1_constant_bounds :
    ¬ (∀ (G : HomogeneousLieGroup) {p q α β : ℝ},
        q < 0 → p ∈ Ioo (0 : ℝ) 1 →
        α + G.homogDim < 0 →
        β * (1 - conjugateExponent p) + G.homogDim > 0 →
        (G.homogDim + α) / q +
          (G.homogDim + β * (1 - conjugateExponent p)) / conjugateExponent p = 0 →
        ∃ C : ℝ, HomogeneousReverseHardyWith G p q α β C ∧
          homogeneousConstantD1 G p q α β * hardyLowerFactor p q ≤ C ∧
          C ≤ homogeneousConstantD1 G p q α β) := by
  intro hall
  obtain ⟨G, p, q, α, β, _, hq, hp, h1, h2, h3⟩ := corollary_3_1_hypotheses_nonvacuous
  obtain ⟨C, hHardy, hC_lb, _⟩ := hall G hq hp h1 h2 h3
  have hD1_pos : 0 < homogeneousConstantD1 G p q α β := by
    rw [homogeneousConstantD1_def]
    have hS : 0 < G.sphereArea := G.sphereArea_pos
    have ha1 : 0 < |α + G.homogDim| := abs_pos.mpr h1.ne
    have ha2 : 0 < G.homogDim + β * (1 - conjugateExponent p) := by linarith
    exact mul_pos (Real.rpow_pos_of_pos (div_pos hS ha1) _)
      (Real.rpow_pos_of_pos (div_pos hS ha2) _)
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (mul_pos hD1_pos (hardyLowerFactor_pos hp.1 hp.2 hq)) hC_lb
  exact not_homogeneousReverseHardyWith G hp hq hC_pos hHardy

/-- Joint non-vacuity of all standing and local hypotheses of the homogeneous-group conjugate
reverse Hardy characterization on the non-abelian 3D Heisenberg Lie group `nilHomogeneousLieGroup`:
with $Q = 4$, $p = 1/2 \in (0, 1)$, $q = -1 < 0$, $\alpha = 0$, and $\beta = -4$, the group is
non-abelian and all three parameter conditions hold simultaneously. -/
theorem corollary_3_2_hypotheses_nonvacuous :
    ∃ (G : HomogeneousLieGroup) (p q α β : ℝ),
      (∃ x y : G.Carrier, x * y ≠ y * x) ∧
      q < 0 ∧
      p ∈ Ioo (0 : ℝ) 1 ∧
      α + G.homogDim > 0 ∧
      β * (1 - conjugateExponent p) + G.homogDim < 0 ∧
      (G.homogDim + α) / q + (G.homogDim + β * (1 - conjugateExponent p)) / conjugateExponent p =
        0 := by
  refine ⟨nilHomogeneousLieGroup, 1 / 2, -1, 0, -4, nil_not_mul_comm, by norm_num,
    ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · rw [nilHomogeneousLieGroup_homogDim]
    norm_num
  · rw [nilHomogeneousLieGroup_homogDim, conjugateExponent_def]
    norm_num
  · rw [nilHomogeneousLieGroup_homogDim, conjugateExponent_def]
    norm_num

/-- Formal refutation of the homogeneous-group conjugate reverse Hardy equivalence: it is false that
for every homogeneous Lie group $\mathbb{G}$, $q < 0$, $p \in (0, 1)$, and $\alpha, \beta \in
\mathbb{R}$, the conjugate reverse integral Hardy inequality holds for some $C > 0$ if and only if
$\alpha + Q > 0$, $\beta(1 - p') + Q < 0$, and
$\frac{Q + \alpha}{q} + \frac{Q + \beta(1 - p')}{p'} = 0$. -/
theorem not_corollary_3_2_iff :
    ¬ (∀ (G : HomogeneousLieGroup) {p q α β : ℝ},
        q < 0 → p ∈ Ioo (0 : ℝ) 1 →
        ((∃ C : ℝ, 0 < C ∧ HomogeneousConjugateReverseHardyWith G p q α β C) ↔
          (α + G.homogDim > 0 ∧
            β * (1 - conjugateExponent p) + G.homogDim < 0 ∧
            (G.homogDim + α) / q +
              (G.homogDim + β * (1 - conjugateExponent p)) / conjugateExponent p = 0))) := by
  intro hall
  obtain ⟨G, p, q, α, β, _, hq, hp, h1, h2, h3⟩ := corollary_3_2_hypotheses_nonvacuous
  obtain ⟨C, hC, hHardy⟩ := (hall G hq hp).mpr ⟨h1, h2, h3⟩
  exact not_homogeneousConjugateReverseHardyWith G hp hq hC hHardy

/-- Formal refutation of the sharp-constant claim for the homogeneous-group conjugate reverse Hardy
inequality: under the jointly satisfiable parameter hypotheses on `nilHomogeneousLieGroup`, no
constant $C$ in the claimed interval satisfies `HomogeneousConjugateReverseHardyWith`. -/
theorem not_corollary_3_2_constant_bounds :
    ¬ (∀ (G : HomogeneousLieGroup) {p q α β : ℝ},
        q < 0 → p ∈ Ioo (0 : ℝ) 1 →
        α + G.homogDim > 0 →
        β * (1 - conjugateExponent p) + G.homogDim < 0 →
        (G.homogDim + α) / q +
          (G.homogDim + β * (1 - conjugateExponent p)) / conjugateExponent p = 0 →
        ∃ C : ℝ, HomogeneousConjugateReverseHardyWith G p q α β C ∧
          homogeneousConstantD2 G p q α β * hardyLowerFactor p q ≤ C ∧
          C ≤ homogeneousConstantD2 G p q α β) := by
  intro hall
  obtain ⟨G, p, q, α, β, _, hq, hp, h1, h2, h3⟩ := corollary_3_2_hypotheses_nonvacuous
  obtain ⟨C, hHardy, hC_lb, _⟩ := hall G hq hp h1 h2 h3
  have hD2_pos : 0 < homogeneousConstantD2 G p q α β := by
    rw [homogeneousConstantD2_def]
    have hS : 0 < G.sphereArea := G.sphereArea_pos
    have ha1 : 0 < α + G.homogDim := h1
    have ha2 : 0 < |G.homogDim + β * (1 - conjugateExponent p)| :=
      abs_pos.mpr (by linarith : G.homogDim + β * (1 - conjugateExponent p) ≠ 0)
    exact mul_pos (Real.rpow_pos_of_pos (div_pos hS ha1) _)
      (Real.rpow_pos_of_pos (div_pos hS ha2) _)
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (mul_pos hD2_pos (hardyLowerFactor_pos hp.1 hp.2 hq)) hC_lb
  exact not_homogeneousConjugateReverseHardyWith G hp hq hC_pos hHardy

end Papers.arxiv_1911_11187

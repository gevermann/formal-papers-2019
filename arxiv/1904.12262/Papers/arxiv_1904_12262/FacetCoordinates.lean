module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Lev, Máté Matolcsi, "The Fuglede
   conjecture for convex domains is true in all dimensions", arXiv:1904.12262,
   https://arxiv.org/abs/1904.12262, DOI: https://doi.org/10.4310/acta.2022.v228.n2.a3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Parallelohedron.Belts
public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_1904_12262.WeakTiling

import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Orthogonal Coordinate Bridges and Supporting Halfspaces

Foundational coordinate, measure-bridge, and supporting-halfspace infrastructure supporting
Section 5 of Nir Lev and Máté Matolcsi, *The Fuglede conjecture for convex domains is true in all
dimensions* (`arXiv:1904.12262v4`), under standard Lean axioms:
- Isometric orthogonal subspace splittings (`orthogonalSplitEquiv`,
  `measurableEquivOrthogonalSplit`, `measurePreserving_orthogonalSplit`).
- Affine isometry embeddings into ambient Euclidean spaces and Hausdorff measure (`μH[k]`)
  reductions to lower-dimensional Lebesgue volume (`ae_hausdorffMeasure_restrict_iff`,
  `exists_affineIsometry_affineSubspace`, `isPolytope_image_affineIsometry_iff`,
  `isFacet_image_affineIsometry_iff`, `preimage_intrinsicInterior_eq_interior`,
  `indicatorConv_image_affineIsometry`).
- Supporting halfspaces of convex sets and facets (`facetSupportHalfspace`,
  `facetSupportHalfspace_eq_halfspace`).

## Main declarations

- `Papers.arxiv_1904_12262.orthogonalSplitEquiv`,
  `Papers.arxiv_1904_12262.measurableEquivOrthogonalSplit`,
  `Papers.arxiv_1904_12262.measurePreserving_orthogonalSplit`
- `Papers.arxiv_1904_12262.ae_hausdorffMeasure_restrict_iff`,
  `Papers.arxiv_1904_12262.exists_affineIsometry_affineSubspace`,
  `Papers.arxiv_1904_12262.isPolytope_image_affineIsometry_iff`,
  `Papers.arxiv_1904_12262.isFacet_image_affineIsometry_iff`,
  `Papers.arxiv_1904_12262.preimage_intrinsicInterior_eq_interior`,
  `Papers.arxiv_1904_12262.indicatorConv_image_affineIsometry`
- `Papers.arxiv_1904_12262.facetSupportHalfspace`,
  `Papers.arxiv_1904_12262.facetSupportHalfspace_eq_halfspace`

## Source correspondence
Compiled `main.tex` (`arXiv:1904.12262v4`): Section 5 coordinate
and supporting-halfspace preliminaries (lines 1644–1705, 1735–2018).
-/

public section
noncomputable section

namespace Papers.arxiv_1904_12262

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Pointwise RealInnerProductSpace Topology

/-! ### 1. Isometric subspace splittings and Hausdorff measure bridges -/

section IsometricCoordinates

private def orthogonalProdLinearIsometry {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (W : Submodule ℝ E) :
    WithLp 2 (W × Wᗮ) ≃ₗᵢ[ℝ] E where
  toFun p := (p.fst : E) + (p.snd : E)
  map_add' p q := by dsimp; abel
  map_smul' r p := by dsimp; rw [smul_add]
  invFun x := WithLp.toLp 2 (W.orthogonalProjectionOnto x, Wᗮ.orthogonalProjectionOnto x)
  left_inv p := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · change W.orthogonalProjectionOnto ((p.fst : E) + (p.snd : E)) = p.fst
      rw [map_add, W.orthogonalProjectionOnto_mem_subspace_eq_self p.fst,
        W.orthogonalProjectionOnto_apply_of_mem_orthogonal p.snd.2, add_zero]
    · change Wᗮ.orthogonalProjectionOnto ((p.fst : E) + (p.snd : E)) = p.snd
      rw [map_add,
        Wᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal
          (Submodule.le_orthogonal_orthogonal W p.fst.2),
        Wᗮ.orthogonalProjectionOnto_mem_subspace_eq_self p.snd, zero_add]
  right_inv x := Submodule.starProjection_add_starProjection_orthogonal x
  norm_map' p := by
    have horth : ⟪(p.fst : E), (p.snd : E)⟫ = 0 := p.snd.2 p.fst p.fst.2
    have hsq : ‖(p.fst : E) + (p.snd : E)‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [norm_add_sq_real, horth, mul_zero, add_zero, WithLp.prod_norm_sq_eq_of_L2]
      rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Isometric affine equivalence `WithLp 2 (U × V) ≃ᵃⁱ[ℝ] E` centered at `x₀` along an orthogonal
splitting `W × Wᗮ` parameterized by `eU : U ≃ₗᵢ[ℝ] W` and `eV : V ≃ₗᵢ[ℝ] Wᗮ`. -/
def orthogonalSplitEquiv {E U V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x₀ : E) (W : Submodule ℝ E)
    (eU : U ≃ₗᵢ[ℝ] W) (eV : V ≃ₗᵢ[ℝ] Wᗮ) : WithLp 2 (U × V) ≃ᵃⁱ[ℝ] E :=
  ((LinearIsometryEquiv.withLpProdCongr 2 eU eV).trans
    (orthogonalProdLinearIsometry W)).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.vaddConst ℝ x₀)

@[simp, grind =]
theorem orthogonalSplitEquiv_apply {E U V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x₀ : E) (W : Submodule ℝ E)
    (eU : U ≃ₗᵢ[ℝ] W) (eV : V ≃ₗᵢ[ℝ] Wᗮ) (p : WithLp 2 (U × V)) :
    orthogonalSplitEquiv x₀ W eU eV p = x₀ + ((eU p.fst : E) + (eV p.snd : E)) := by
  unfold orthogonalSplitEquiv
  change ((eU p.fst : E) + (eV p.snd : E)) + x₀ = x₀ + ((eU p.fst : E) + (eV p.snd : E))
  abel

@[simp, grind =]
theorem orthogonalSplitEquiv_symm_apply {E U V : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x₀ : E) (W : Submodule ℝ E)
    (eU : U ≃ₗᵢ[ℝ] W) (eV : V ≃ₗᵢ[ℝ] Wᗮ) (x : E) :
    (orthogonalSplitEquiv x₀ W eU eV).symm x =
      WithLp.toLp 2 (eU.symm (W.orthogonalProjectionOnto (x - x₀)),
        eV.symm (Wᗮ.orthogonalProjectionOnto (x - x₀))) := by
  unfold orthogonalSplitEquiv
  rfl

/-- Function-level unfolding of `orthogonalSplitEquiv`. -/
theorem orthogonalSplitEquiv_def {E U V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x₀ : E) (W : Submodule ℝ E)
    (eU : U ≃ₗᵢ[ℝ] W) (eV : V ≃ₗᵢ[ℝ] Wᗮ) :
    (orthogonalSplitEquiv x₀ W eU eV : WithLp 2 (U × V) → E) =
      fun p ↦ x₀ + ((eU p.fst : E) + (eV p.snd : E)) :=
  funext (orthogonalSplitEquiv_apply x₀ W eU eV)

/-- Measurable equivalence `U × V ≃ᵐ E` sending `(u, v)` to `x₀ + (eU u + eV v)`. -/
def measurableEquivOrthogonalSplit {E U V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (x₀ : E) (W : Submodule ℝ E) (eU : U ≃ₗᵢ[ℝ] W) (eV : V ≃ₗᵢ[ℝ] Wᗮ) : U × V ≃ᵐ E :=
  (MeasurableEquiv.toLp 2 (U × V)).trans
    (orthogonalSplitEquiv x₀ W eU eV).toHomeomorph.toMeasurableEquiv

theorem measurableEquivOrthogonalSplit_def {E U V : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (x₀ : E) (W : Submodule ℝ E) (eU : U ≃ₗᵢ[ℝ] W) (eV : V ≃ₗᵢ[ℝ] Wᗮ) :
    measurableEquivOrthogonalSplit x₀ W eU eV =
      (MeasurableEquiv.toLp 2 (U × V)).trans
        (orthogonalSplitEquiv x₀ W eU eV).toHomeomorph.toMeasurableEquiv := by
  unfold measurableEquivOrthogonalSplit; rfl

@[simp, grind =]
theorem measurableEquivOrthogonalSplit_apply {E U V : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (x₀ : E) (W : Submodule ℝ E) (eU : U ≃ₗᵢ[ℝ] W) (eV : V ≃ₗᵢ[ℝ] Wᗮ) (p : U × V) :
    measurableEquivOrthogonalSplit x₀ W eU eV p = x₀ + ((eU p.1 : E) + (eV p.2 : E)) := by
  rw [measurableEquivOrthogonalSplit_def]
  exact orthogonalSplitEquiv_apply x₀ W eU eV (WithLp.toLp 2 p)

/-- The orthogonal coordinate parameterization `U × V ≃ᵐ E` preserves Lebesgue volume. -/
theorem measurePreserving_orthogonalSplit {E U V : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (x₀ : E) (W : Submodule ℝ E) (eU : U ≃ₗᵢ[ℝ] W) (eV : V ≃ₗᵢ[ℝ] Wᗮ) :
    MeasurePreserving (measurableEquivOrthogonalSplit x₀ W eU eV) (volume.prod volume) volume := by
  rw [measurableEquivOrthogonalSplit_def]
  exact (AffineIsometryEquiv.measurePreserving
    (orthogonalSplitEquiv x₀ W eU eV)).comp (WithLp.volume_preserving_toLp U V)

/-- Every affine isometry from a finite-dimensional real normed space into a normed space is a
closed topological embedding. -/
theorem isClosedEmbedding_affineIsometry {U E : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : U →ᵃⁱ[ℝ] E) :
    Topology.IsClosedEmbedding ι := by
  refine ⟨ι.isometry.isEmbedding, ?_⟩
  have hrange : Set.range ι = ((⊤ : AffineSubspace ℝ U).map ι.toAffineMap : Set E) := by
    ext x; simp
  rw [hrange]
  exact AffineSubspace.isClosed_of_finiteDimensional _

/-- Every affine isometry from a finite-dimensional Borel real normed space into a Borel normed
space is a measurable embedding. -/
theorem measurableEmbedding_affineIsometry {U E : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ι : U →ᵃⁱ[ℝ] E) : MeasurableEmbedding ι :=
  (isClosedEmbedding_affineIsometry ι).measurableEmbedding

/-- On any finite-dimensional real inner product space `U`, the `finrank ℝ U`-dimensional Hausdorff
measure is a positive finite scalar multiple of `volume`. -/
theorem hausdorffMeasure_eq_smul_volume (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U] :
    ∃ c : ℝ≥0, 0 < c ∧ (μH[(Module.finrank ℝ U : ℝ)] : Measure U) = c • volume :=
  ⟨Measure.addHaarScalarFactor (μH[(Module.finrank ℝ U : ℝ)] : Measure U) (volume : Measure U),
    Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _,
    Measure.isAddLeftInvariant_eq_smul _ _⟩

/-- Under an affine isometry `ι : U →ᵃⁱ[ℝ] E`, the pushforward of `μH[m]` restricted to `F₀`
equals `μH[m]` restricted to `ι '' F₀`. -/
theorem hausdorffMeasure_restrict_image_affineIsometry {U E : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ι : U →ᵃⁱ[ℝ] E) {m : ℝ} (hm : 0 ≤ m) (F₀ : Set U) :
    (μH[m].restrict F₀).map ι = μH[m].restrict (ι '' F₀) := by
  have hemb := measurableEmbedding_affineIsometry ι
  ext s hs
  rw [Measure.map_apply hemb.measurable hs, Measure.restrict_apply (hemb.measurable hs),
    Measure.restrict_apply hs, ← ι.isometry.hausdorffMeasure_image (Or.inl hm),
    Set.image_inter ι.injective, Set.image_preimage_eq_inter_range,
    Set.inter_assoc, Set.inter_eq_self_of_subset_right (Set.image_subset_range ι F₀)]

/-- If `F ⊆ Set.range ι` for an affine isometry `ι : U →ᵃⁱ[ℝ] E`, then `μH[finrank ℝ U].restrict F`
is a positive scalar multiple of `(volume.restrict (ι ⁻¹' F)).map ι`. -/
theorem hausdorffMeasure_restrict_eq_smul_map_volume {U E : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ι : U →ᵃⁱ[ℝ] E) {F : Set E} (hF : F ⊆ Set.range ι) :
    ∃ c : ℝ≥0, 0 < c ∧
      μH[(Module.finrank ℝ U : ℝ)].restrict F = c • (volume.restrict (ι ⁻¹' F)).map ι := by
  obtain ⟨c, hc_pos, hc_eq⟩ := hausdorffMeasure_eq_smul_volume U
  refine ⟨c, hc_pos, ?_⟩
  have himg : ι '' (ι ⁻¹' F) = F := Set.image_preimage_eq_of_subset hF
  have hsmul : (c • volume.restrict (ι ⁻¹' F)).map ι =
      c • (volume.restrict (ι ⁻¹' F)).map ι := by
    have hemb := measurableEmbedding_affineIsometry ι
    ext s hs
    rw [Measure.map_apply hemb.measurable hs, smul_apply, smul_apply,
      Measure.map_apply hemb.measurable hs]
  nth_rw 1 [← himg]
  rw [← hausdorffMeasure_restrict_image_affineIsometry ι (Nat.cast_nonneg _) (ι ⁻¹' F),
    hc_eq, Measure.restrict_smul, hsmul]

/-- For `F ⊆ Set.range ι` under `ι : U →ᵃⁱ[ℝ] E`, a property holds `μH[finrank ℝ U]`-almost
everywhere on `F` if and only if its pullback holds `volume`-almost everywhere on `ι ⁻¹' F`. -/
theorem ae_hausdorffMeasure_restrict_iff {U E : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ι : U →ᵃⁱ[ℝ] E) {F : Set E} (hF : F ⊆ Set.range ι) {P : E → Prop} :
    (∀ᵐ x ∂(μH[(Module.finrank ℝ U : ℝ)].restrict F), P x) ↔
      ∀ᵐ y ∂(volume.restrict (ι ⁻¹' F)), P (ι y) := by
  obtain ⟨c, hc_pos, hc_eq⟩ := hausdorffMeasure_restrict_eq_smul_map_volume ι hF
  have hc_ne : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc_pos.ne'
  rw [hc_eq, ae_iff, smul_apply,
    show c • ((volume.restrict (ι ⁻¹' F)).map ι) {a | ¬P a} =
        (c : ℝ≥0∞) * ((volume.restrict (ι ⁻¹' F)).map ι) {a | ¬P a} from rfl,
    mul_eq_zero, or_iff_right hc_ne, ← ae_iff,
    (measurableEmbedding_affineIsometry ι).ae_map_iff]

/-- Every nonempty affine subspace `S` of `E` of direction dimension `k` admits an isometric affine
parameterization `EuclideanSpace ℝ (Fin k) →ᵃⁱ[ℝ] E` with range `S`. -/
theorem exists_affineIsometry_affineSubspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (S : AffineSubspace ℝ E)
    (hS : (S : Set E).Nonempty) {k : ℕ} (hk : Module.finrank ℝ S.direction = k) :
    ∃ ι : EuclideanSpace ℝ (Fin k) →ᵃⁱ[ℝ] E, Set.range ι = (S : Set E) := by
  obtain ⟨x₀, hx₀⟩ := hS
  let eU : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] S.direction :=
    ((stdOrthonormalBasis ℝ S.direction).reindex (finCongr hk)).repr.symm
  let ι : EuclideanSpace ℝ (Fin k) →ᵃⁱ[ℝ] E :=
    (AffineIsometryEquiv.vaddConst ℝ x₀).toAffineIsometry.comp
      (S.direction.subtypeₗᵢ.comp eU.toLinearIsometry).toAffineIsometry
  refine ⟨ι, ?_⟩
  ext x
  simp only [Set.mem_range, ι, AffineIsometry.coe_comp, Function.comp_apply,
    AffineIsometryEquiv.coe_toAffineIsometry, AffineIsometryEquiv.coe_vaddConst,
    LinearIsometry.coe_toAffineIsometry, LinearIsometry.coe_comp, Submodule.coe_subtypeₗᵢ,
    LinearIsometryEquiv.coe_toLinearIsometry]
  constructor
  · rintro ⟨y, rfl⟩
    exact AffineSubspace.vadd_mem_of_mem_direction (eU y).2 hx₀
  · intro hx
    refine ⟨eU.symm ⟨x -ᵥ x₀, AffineSubspace.vsub_mem_direction hx hx₀⟩, ?_⟩
    simp

/-- Every affine isometry `ι : U →ᵃⁱ[ℝ] E` from a finite-dimensional real inner product space into
a real inner product space admits a continuous affine left inverse `π : E →ᵃ[ℝ] U` with
`π (ι y) = y` for all `y`. -/
private lemma exists_affine_leftInverse {U E : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ι : U →ᵃⁱ[ℝ] E) :
    ∃ π : E →ᵃ[ℝ] U, ∀ y : U, π (ι y) = y := by
  let W : Submodule ℝ E := LinearMap.range ι.linearIsometry.toLinearMap
  let eW : U ≃ₗ[ℝ] W := LinearEquiv.ofInjective ι.linearIsometry.toLinearMap
    ι.linearIsometry.injective
  let L : E →ₗ[ℝ] U := eW.symm.toLinearMap.comp W.orthogonalProjectionOnto.toLinearMap
  let π' : E →ᵃ[ℝ] U :=
    L.toAffineMap.comp (AffineEquiv.vaddConst ℝ (ι 0)).symm.toAffineMap
  refine ⟨π', fun y ↦ ?_⟩
  change eW.symm (W.orthogonalProjectionOnto (ι y -ᵥ ι 0)) = y
  have hvsub : ι y -ᵥ ι 0 = ι.linearIsometry y := by
    simpa [sub_zero] using (AffineMap.linear_apply_vsub ι.toAffineMap y 0).symm
  have hew : W.orthogonalProjectionOnto (ι.linearIsometry y) = eW y := by
    have : (ι.linearIsometry y : E) = (eW y : E) := rfl
    rw [this, W.orthogonalProjectionOnto_mem_subspace_eq_self (eW y)]
  rw [hvsub, hew, eW.symm_apply_apply]

/-- Image under an affine isometry preserves and reflects `Convex.IsPolytope`. -/
theorem isPolytope_image_affineIsometry_iff {U E : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ι : U →ᵃⁱ[ℝ] E) (A₀ : Set U) :
    Convex.IsPolytope (ι '' A₀) ↔ Convex.IsPolytope A₀ := by
  classical
  constructor
  · intro hP
    obtain ⟨π, hπ⟩ := exists_affine_leftInverse ι
    obtain ⟨S, hS⟩ := Convex.isPolytope_iff.mp hP
    refine Convex.isPolytope_iff.mpr ⟨S.image π, ?_⟩
    rw [Finset.coe_image, ← AffineMap.image_convexHull, hS, ← Set.image_comp,
      show π ∘ ι = id from funext hπ, Set.image_id]
  · intro hP
    obtain ⟨S, hS⟩ := Convex.isPolytope_iff.mp hP
    refine Convex.isPolytope_iff.mpr ⟨S.image ι, ?_⟩
    have himg : ι '' (convexHull ℝ (S : Set U)) = convexHull ℝ (ι '' (S : Set U)) := by
      simpa only [AffineIsometry.coe_toAffineMap] using ι.toAffineMap.image_convexHull (S : Set U)
    rw [Finset.coe_image, ← himg, hS]

/-- For a polytope `A₀ ⊆ U`, image under an affine isometry `ι : U →ᵃⁱ[ℝ] E` preserves and reflects
`Convex.IsFacet`. -/
theorem isFacet_image_affineIsometry_iff {U E : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (ι : U →ᵃⁱ[ℝ] E) {A₀ : Set U}
    (hA₀ : Convex.IsPolytope A₀) (F₀ : Set U) :
    Convex.IsFacet (ι '' A₀) (ι '' F₀) ↔ Convex.IsFacet A₀ F₀ := by
  have hA : Convex.IsPolytope (ι '' A₀) := (isPolytope_image_affineIsometry_iff ι A₀).mpr hA₀
  have hface : Convex.IsFace (ι '' A₀) (ι '' F₀) ↔ Convex.IsFace A₀ F₀ := by
    rw [hA.isFace_iff_convex_and_isExtreme, hA₀.isFace_iff_convex_and_isExtreme]
    obtain ⟨π, hπ⟩ := exists_affine_leftInverse ι
    have hconv : Convex ℝ (ι '' F₀) ↔ Convex ℝ F₀ :=
      ⟨fun hc ↦ by
        have := hc.affine_image π
        rwa [← Set.image_comp, show π ∘ ι = id from funext hπ, Set.image_id] at this,
      fun hc ↦ hc.affine_image ι.toAffineMap⟩
    refine and_congr hconv ⟨fun he ↦ ⟨fun x hx ↦ ι.injective.mem_set_image.mp (he.1 ⟨x, hx, rfl⟩),
      fun x hx y hy z hz hxyz ↦ ?_⟩, fun he ↦ ⟨Set.image_mono he.1, ?_⟩⟩
    · have hseg : ι z ∈ openSegment ℝ (ι x) (ι y) := by
        rcases hxyz with ⟨a, b, ha, hb, hab, rfl⟩
        have ha' : 1 - b = a := by linarith
        refine ⟨a, b, ha, hb, hab, ?_⟩
        simpa [AffineMap.lineMap_apply_module, ha'] using
          (AffineMap.apply_lineMap ι.toAffineMap x y b).symm
      exact ι.injective.mem_set_image.mp (he.2 ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩ hseg)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ ⟨a, b, ha, hb, hab, hcomb⟩
      have ha' : 1 - b = a := by linarith
      have hlin : ι (a • x + b • y) = a • ι x + b • ι y := by
        simpa [AffineMap.lineMap_apply_module, ha'] using
          AffineMap.apply_lineMap ι.toAffineMap x y b
      exact ⟨x, he.2 hx hy hz ⟨a, b, ha, hb, hab, ι.injective (hlin.trans hcomb)⟩, rfl⟩
  have hmap (S : Set U) : vectorSpan ℝ (ι '' S) = (vectorSpan ℝ S).map ι.toAffineMap.linear := by
    have himgS : ι '' S = ι.toAffineMap '' S := rfl
    rw [← direction_affineSpan, himgS, ← AffineSubspace.map_span, AffineSubspace.map_direction,
      direction_affineSpan]
  have hdim (S : Set U) : Convex.affineDim (ι '' S) = Convex.affineDim S := by
    rw [Convex.affineDim_def, Convex.affineDim_def, hmap]
    exact (Submodule.equivMapOfInjective ι.toAffineMap.linear
      ι.linearIsometry.injective _).finrank_eq.symm
  rw [Convex.isFacet_iff, Convex.isFacet_iff, hface, Set.image_nonempty,
    ι.injective.image_injective.ne_iff, hdim F₀, hdim A₀]

/-- When an affine isometry `ι : U →ᵃⁱ[ℝ] E` has range `affineSpan ℝ F`, it identifies
`interior (ι ⁻¹' F)` with `intrinsicInterior ℝ F`. -/
theorem preimage_intrinsicInterior_eq_interior {U E : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (ι : U →ᵃⁱ[ℝ] E) {F : Set E}
    (hrange : Set.range ι = (affineSpan ℝ F : Set E)) :
    ι ⁻¹' intrinsicInterior ℝ F = interior (ι ⁻¹' F) ∧
      ι '' interior (ι ⁻¹' F) = intrinsicInterior ℝ F := by
  obtain ⟨π, hπ⟩ := exists_affine_leftInverse ι
  let eAff : U ≃ₜ affineSpan ℝ F :=
    { toFun := fun y ↦ ⟨ι y, by rw [← SetLike.mem_coe, ← hrange]; exact Set.mem_range_self y⟩
      invFun := fun x ↦ π x.1
      left_inv := hπ
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        have hx' : x ∈ Set.range ι := hrange.symm ▸ SetLike.mem_coe.mpr hx
        obtain ⟨y, rfl⟩ := hx'
        exact congrArg ι (hπ y)
      continuous_toFun := ι.continuous.subtype_mk fun y ↦ by
        rw [← SetLike.mem_coe, ← hrange]; exact Set.mem_range_self y
      continuous_invFun := π.continuous_of_finiteDimensional.comp continuous_subtype_val }
  have hpre : ι ⁻¹' F = eAff ⁻¹' ((↑) ⁻¹' F : Set (affineSpan ℝ F)) := rfl
  have hint_eq : eAff '' interior (ι ⁻¹' F) = interior ((↑) ⁻¹' F : Set (affineSpan ℝ F)) := by
    rw [eAff.image_interior, hpre, eAff.image_preimage]
  have himg : ι '' interior (ι ⁻¹' F) = intrinsicInterior ℝ F := by
    rw [intrinsicInterior, ← hint_eq, ← Set.image_comp]
    rfl
  refine ⟨?_, himg⟩
  rw [← himg, Set.preimage_image_eq _ ι.injective]

/-- Pullback identity for `indicatorConv` along an affine isometry `ι : U →ᵃⁱ[ℝ] E` and the
pushforward of a measure along `ι.linearIsometry`. -/
theorem indicatorConv_image_affineIsometry {U E : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ι : U →ᵃⁱ[ℝ] E) {A₀ : Set U} (hA₀ : MeasurableSet A₀) (ν₀ : Measure U) (y : U) :
    indicatorConv (ι '' A₀) (ν₀.map ι.linearIsometry) (ι y) = indicatorConv A₀ ν₀ y := by
  have hemb := measurableEmbedding_affineIsometry ι
  have hlin_emb : MeasurableEmbedding ι.linearIsometry :=
    measurableEmbedding_affineIsometry ι.linearIsometry.toAffineIsometry
  have hA_meas : MeasurableSet (ι '' A₀) := hemb.measurableSet_image.mpr hA₀
  have hm : Measurable fun z : E ↦ (ι '' A₀).indicator (fun _ ↦ (1 : ℝ)) (ι y - z) :=
    (measurable_const.indicator hA_meas).comp (continuous_const.sub continuous_id).measurable
  rw [indicatorConv_apply, indicatorConv_apply,
    integral_map hlin_emb.measurable.aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have hsub : ι y - ι.linearIsometry u = ι (y - u) := by
    have hv : (-u) +ᵥ y = y - u := by rw [vadd_eq_add, neg_add_eq_sub]
    rw [← hv, ι.map_vadd y (-u), map_neg]
    simp [vadd_eq_add, sub_eq_add_neg, add_comm]
  rw [hsub]
  by_cases h : y - u ∈ A₀
  · simp [h, Set.mem_image_of_mem ι h]
  · have hnot : ι (y - u) ∉ ι '' A₀ := fun hm' ↦ h (ι.injective.mem_set_image.mp hm')
    simp [h, hnot]

end IsometricCoordinates

/-! ### 2. Supporting halfspaces at faces and facets -/

section SupportHalfspace

/-- The closed supporting halfspace of `A` at a subset `F`, consisting of all `z` satisfying
`⟪z, u⟫ ≤ ⟪y, u⟫` for every `u ∈ Convex.normalCone A F` and `y ∈ F`. -/
def facetSupportHalfspace {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A F : Set E) : Set E :=
  {z : E | ∀ u ∈ Convex.normalCone A F, ∀ y ∈ F, ⟪z, u⟫ ≤ ⟪y, u⟫}

theorem facetSupportHalfspace_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A F : Set E) :
    facetSupportHalfspace A F = {z : E | ∀ u ∈ Convex.normalCone A F, ∀ y ∈ F, ⟪z, u⟫ ≤ ⟪y, u⟫} :=
  by unfold facetSupportHalfspace; rfl

@[simp, grind =]
theorem mem_facetSupportHalfspace_iff {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A F : Set E} {z : E} :
    z ∈ facetSupportHalfspace A F ↔
      ∀ u ∈ Convex.normalCone A F, ∀ y ∈ F, ⟪z, u⟫ ≤ ⟪y, u⟫ := Iff.rfl

/-- Every set `A` is contained in `facetSupportHalfspace A F`. -/
theorem subset_facetSupportHalfspace {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A F : Set E) : A ⊆ facetSupportHalfspace A F :=
  fun x hx _ hu _ hy ↦ (hu hy).2 x hx

/-- `facetSupportHalfspace A F` is closed. -/
theorem isClosed_facetSupportHalfspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A F : Set E) : IsClosed (facetSupportHalfspace A F) := by
  rw [facetSupportHalfspace_def]
  simp_rw [Set.ofPred_forall]
  exact isClosed_biInter fun u _ ↦ isClosed_biInter fun y _ ↦
    isClosed_le (continuous_id.inner continuous_const) continuous_const

/-- `facetSupportHalfspace A F` is convex. -/
theorem convex_facetSupportHalfspace {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A F : Set E) : Convex ℝ (facetSupportHalfspace A F) := by
  intro x hx z hz a b ha hb hab u hu y hy
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc a * ⟪x, u⟫ + b * ⟪z, u⟫
      ≤ a * ⟪y, u⟫ + b * ⟪y, u⟫ := add_le_add (mul_le_mul_of_nonneg_left (hx u hu y hy) ha)
          (mul_le_mul_of_nonneg_left (hz u hu y hy) hb)
    _ = (a + b) * ⟪y, u⟫ := (add_mul a b _).symm
    _ = ⟪y, u⟫ := by rw [hab, one_mul]

/-- For a facet `F` of a full-dimensional polytope `A` with outward unit normal `ξ` and constant
value `c` of `⟪·, ξ⟫` on `F`, `facetSupportHalfspace A F = {z | ⟪z, ξ⟫ ≤ c}` and
`F = A ∩ {z | ⟪z, ξ⟫ = c}`. -/
theorem facetSupportHalfspace_eq_halfspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A F : Set E} (hP : Convex.IsPolytope A)
    (hint : (interior A).Nonempty) (hF : Convex.IsFacet A F) {ξ : E} (hξ_norm : ‖ξ‖ = 1)
    (hξ_mem : ξ ∈ Convex.normalCone A F) {c : ℝ} (hc : ∀ y ∈ F, ⟪y, ξ⟫ = c) :
    facetSupportHalfspace A F = {z : E | ⟪z, ξ⟫ ≤ c} ∧ F = A ∩ {z : E | ⟪z, ξ⟫ = c} := by
  obtain ⟨hF_supp, hray⟩ :=
    hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hint hF hξ_norm hξ_mem
  obtain ⟨y₀, hy₀⟩ := hF.nonempty
  constructor
  · ext z
    simp only [mem_facetSupportHalfspace_iff, Set.mem_ofPred_eq]
    refine ⟨fun hz ↦ hc y₀ hy₀ ▸ hz ξ hξ_mem y₀ hy₀, fun hz u hu y hy ↦ ?_⟩
    obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ u = r • ξ := by rwa [hray] at hu
    rw [real_inner_smul_right, real_inner_smul_right, hc y hy]
    exact mul_le_mul_of_nonneg_left hz hr
  · ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun hz ↦ ⟨hF.isFace.subset hz, hc z hz⟩, fun ⟨hzA, hzc⟩ ↦ ?_⟩
    rw [hF_supp, Convex.mem_supportFaceSet_iff]
    exact ⟨hzA, fun w hwA ↦ hzc.symm ▸ hc y₀ hy₀ ▸ (hξ_mem hy₀).2 w hwA⟩

end SupportHalfspace

end Papers.arxiv_1904_12262

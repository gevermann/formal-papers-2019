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

public import Papers.arxiv_1904_02626.BurgheleaHaller

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Pyramid Open Bands, Critical Grids, and Homological Tameness

This module develops the open-interval Mayer–Vietoris pyramid of a real-valued continuous map
$f : X \to \mathbb{R}$, defines finite critical grids and homological tameness, and bridges
arbitrary real thresholds to the top-row open bands of a critical grid.

Specifically:
1. Given a grid $s : \mathrm{Fin}(m + 1) \to \mathbb{R}$, we define the open preimage bands
   `pyramidBand` indexed by $(i, j) \in \mathrm{Fin}(m + 2)^2$, realizing the
   entire space at the apex $(0, m + 1)$, open sublevels $f^{-1}(-\infty, s_q)$ along $(0, q)$,
   open superlevels $f^{-1}(s_p, \infty)$ along $(p + 1, m + 1)$, and open intervals
   $f^{-1}(s_p, s_q)$ in the interior, together with the uniform $\mathbb{Z}$-graded Mayer–Vietoris
   connecting map `pyramidDiamondDelta` and its three exactness theorems on each
   diamond.
2. We define `IsCriticalGrid`, prove the inductive bottom-staircase constructor
   `IsCriticalGrid.of_botStaircase`, define the typeclass
   `IsHomologicallyTame`, and establish `Module.Finite` theorems and instances
   for ambient, sublevel, superlevel, intersection, and transition-kernel homology modules.
3. We construct the monotone grid-index functions `sublevelBandIdx` and
   `superlevelBandIdx`, establish homology linear equivalences
   `sublevelBandLinearEquiv` and `superlevelBandLinearEquiv`
   for all real thresholds, and reduce `bhSublevelImage`, `bhSuperlevelImage`, `bhFDim`,
   `bhSublevelKer`, `bhSuperlevelKer`, and `bhTDim` to top-row pyramid inclusions.

## Main declarations

* `pyramidLowerSet`, `pyramidUpperSet`,
  `pyramidBand`: open level-band family indexed by `Fin (m + 2) × Fin (m + 2)`.
* `isOpen_pyramidBand`, `pyramidBand_subset`,
  `pyramidBand_inter_eq`, `pyramidBand_union_eq`: openness,
  order monotonicity, and Mayer–Vietoris diamond intersection/union identities.
* `pyramidDiamondDelta`, `pyramidDiamond_eq_iff_exists_inter`,
  `pyramidDiamond_ker_delta_eq_sup_range`,
  `pyramidDiamond_range_delta_eq_inf_ker`: Mayer–Vietoris connecting homomorphism
  and exactness on pyramid diamonds.
* `IsCriticalGrid`, `IsCriticalGrid.of_botStaircase`,
  `IsHomologicallyTame`,
  `IsHomologicallyTame.moduleFinite_zSingularHomology`: critical grids,
  bottom-staircase finiteness induction, and homological tameness class with `Module.Finite`
  instances.
* `sublevelBandIdx`, `superlevelBandIdx`,
  `sublevelBandLinearEquiv`, `superlevelBandLinearEquiv`,
  `pyramidTopEquiv`: threshold-to-pyramid index maps and homology equivalences.
* `finrank_sublevel_eq_pyramid`,
  `finrank_bhSublevelImage_eq_pyramid`,
  `finrank_superlevel_eq_pyramid`,
  `finrank_bhSuperlevelImage_eq_pyramid`,
  `bhFDim_eq_finrank_inf_pyramid`,
  `finrank_bhSublevelKer_eq_pyramid`,
  `finrank_bhSuperlevelKer_eq_pyramid`,
  `bhTDim_eq_finrank_ker_pyramid_of_le`,
  `bhTDim_eq_finrank_ker_pyramid_of_ge`: dimension bridge formulas.

## Source correspondence

* Topological tameness hypotheses, open-interval zigzag/Mayer–Vietoris level-set pyramid, and
  finite-dimensionality of sublevel, superlevel, intersection, and kernel homology modules in
  `main.tex` (Section 1, lines 118–137; Section 2, lines 192–302).
-/

public noncomputable section

universe u

namespace Papers.arxiv_1904_02626

/-! ### 1. Pyramid open bands and Mayer–Vietoris diamonds -/

section PyramidBands

/-- The lower open ray preimage associated to row index `i : Fin (m + 2)` of a grid
`s : Fin (m + 1) → ℝ`: `Set.univ` at `i = 0`, and `f ⁻¹' Set.Ioi (s p)` at `i = p.succ`. -/
@[expose]
def pyramidLowerSet {X : Type u} (f : X → ℝ) {m : ℕ} (s : Fin (m + 1) → ℝ)
    (i : Fin (m + 2)) : Set X :=
  Fin.cases Set.univ (fun p ↦ f ⁻¹' Set.Ioi (s p)) i

/-- Unfolding identity for `pyramidLowerSet`. -/
theorem pyramidLowerSet_def {X : Type u} (f : X → ℝ) {m : ℕ} (s : Fin (m + 1) → ℝ)
    (i : Fin (m + 2)) :
    pyramidLowerSet f s i = Fin.cases Set.univ (fun p ↦ f ⁻¹' Set.Ioi (s p)) i := by
  rfl

@[simp]
theorem pyramidLowerSet_zero {X : Type u} (f : X → ℝ) {m : ℕ} (s : Fin (m + 1) → ℝ) :
    pyramidLowerSet f s 0 = Set.univ := by
  simp [pyramidLowerSet_def]

@[simp]
theorem pyramidLowerSet_succ {X : Type u} (f : X → ℝ) {m : ℕ} (s : Fin (m + 1) → ℝ)
    (p : Fin (m + 1)) :
    pyramidLowerSet f s p.succ = f ⁻¹' Set.Ioi (s p) := by
  simp [pyramidLowerSet_def]

/-- The upper open ray preimage associated to column index `j : Fin (m + 2)` of a grid
`s : Fin (m + 1) → ℝ`: `Set.univ` at `j = Fin.last (m + 1)`, and `f ⁻¹' Set.Iio (s q)` at
`j = q.castSucc`. -/
@[expose]
def pyramidUpperSet {X : Type u} (f : X → ℝ) {m : ℕ} (s : Fin (m + 1) → ℝ)
    (j : Fin (m + 2)) : Set X :=
  Fin.lastCases Set.univ (fun q ↦ f ⁻¹' Set.Iio (s q)) j

/-- Unfolding identity for `pyramidUpperSet`. -/
theorem pyramidUpperSet_def {X : Type u} (f : X → ℝ) {m : ℕ} (s : Fin (m + 1) → ℝ)
    (j : Fin (m + 2)) :
    pyramidUpperSet f s j = Fin.lastCases Set.univ (fun q ↦ f ⁻¹' Set.Iio (s q)) j := by
  rfl

@[simp]
theorem pyramidUpperSet_last {X : Type u} (f : X → ℝ) {m : ℕ} (s : Fin (m + 1) → ℝ) :
    pyramidUpperSet f s (Fin.last (m + 1)) = Set.univ := by
  simp [pyramidUpperSet_def]

@[simp]
theorem pyramidUpperSet_castSucc {X : Type u} (f : X → ℝ) {m : ℕ} (s : Fin (m + 1) → ℝ)
    (q : Fin (m + 1)) :
    pyramidUpperSet f s q.castSucc = f ⁻¹' Set.Iio (s q) := by
  simp [pyramidUpperSet_def]

/-- The open band `pyramidLowerSet f s i ∩ pyramidUpperSet f s j` at `(i, j) : Fin (m + 2)²` in
the Mayer–Vietoris pyramid of `f : X → ℝ` with respect to grid `s : Fin (m + 1) → ℝ`. -/
@[expose]
def pyramidBand {X : Type u} (f : X → ℝ) {m : ℕ} (s : Fin (m + 1) → ℝ)
    (i j : Fin (m + 2)) : Set X :=
  pyramidLowerSet f s i ∩ pyramidUpperSet f s j

/-- Unfolding identity for `pyramidBand`. -/
theorem pyramidBand_def {X : Type u} (f : X → ℝ) {m : ℕ} (s : Fin (m + 1) → ℝ)
    (i j : Fin (m + 2)) :
    pyramidBand f s i j = pyramidLowerSet f s i ∩ pyramidUpperSet f s j := by
  rfl

@[simp]
theorem pyramidBand_zero_last {X : Type u} (f : X → ℝ) {m : ℕ} (s : Fin (m + 1) → ℝ) :
    pyramidBand f s 0 (Fin.last (m + 1)) = Set.univ := by
  simp [pyramidBand_def]

@[simp]
theorem pyramidBand_zero_castSucc {X : Type u} (f : X → ℝ) {m : ℕ} (s : Fin (m + 1) → ℝ)
    (q : Fin (m + 1)) :
    pyramidBand f s 0 q.castSucc = f ⁻¹' Set.Iio (s q) := by
  simp [pyramidBand_def]

@[simp]
theorem pyramidBand_succ_last {X : Type u} (f : X → ℝ) {m : ℕ} (s : Fin (m + 1) → ℝ)
    (p : Fin (m + 1)) :
    pyramidBand f s p.succ (Fin.last (m + 1)) = f ⁻¹' Set.Ioi (s p) := by
  simp [pyramidBand_def]

@[simp]
theorem pyramidBand_succ_castSucc {X : Type u} (f : X → ℝ) {m : ℕ} (s : Fin (m + 1) → ℝ)
    (p q : Fin (m + 1)) :
    pyramidBand f s p.succ q.castSucc = f ⁻¹' Set.Ioo (s p) (s q) := by
  rw [pyramidBand_def, pyramidLowerSet_succ, pyramidUpperSet_castSucc]
  rfl

/-- If `s 0` is a global lower bound of `f`, the bottom-left corner band `pyramidBand f s 0 0` is
empty. -/
theorem pyramidBand_zero_zero_of_lower {X : Type u} {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ}
    (h : ∀ x, s 0 ≤ f x) :
    pyramidBand f s 0 0 = ∅ := by
  have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := Fin.castSucc_zero.symm
  rw [pyramidBand_def, pyramidLowerSet_zero, h0, pyramidUpperSet_castSucc, Set.univ_inter]
  ext x
  exact ⟨fun hx ↦ not_lt_of_ge (h x) hx, False.elim⟩

/-- If `s (Fin.last m)` is a global upper bound of `f`, the bottom-right corner band
`pyramidBand f s (Fin.last (m + 1)) (Fin.last (m + 1))` is empty. -/
theorem pyramidBand_last_last_of_upper {X : Type u} {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ}
    (h : ∀ x, f x ≤ s (Fin.last m)) :
    pyramidBand f s (Fin.last (m + 1)) (Fin.last (m + 1)) = ∅ := by
  have hlast : Fin.last (m + 1) = (Fin.last m).succ := (Fin.succ_last m).symm
  rw [pyramidBand_def, pyramidUpperSet_last, hlast, pyramidLowerSet_succ, Set.inter_univ]
  ext x
  exact ⟨fun hx ↦ not_lt_of_ge (h x) hx, False.elim⟩

/-- Closed sublevel sets `sublevelSet f a` with `a < s q` lie inside `pyramidBand f s 0 q.castSucc`.
-/
theorem sublevelSet_subset_pyramidBand_zero_castSucc {X : Type u} (f : X → ℝ) {m : ℕ}
    {s : Fin (m + 1) → ℝ} {q : Fin (m + 1)} {a : ℝ} (ha : a < s q) :
    sublevelSet f a ⊆ pyramidBand f s 0 q.castSucc := by
  rw [sublevelSet_def, pyramidBand_zero_castSucc]
  exact Set.preimage_mono (Set.Iic_subset_Iio.mpr ha)

/-- Closed superlevel sets `superlevelSet f b` with `s p < b` lie inside
`pyramidBand f s p.succ (Fin.last (m + 1))`. -/
theorem superlevelSet_subset_pyramidBand_succ_last {X : Type u} (f : X → ℝ) {m : ℕ}
    {s : Fin (m + 1) → ℝ} {p : Fin (m + 1)} {b : ℝ} (hb : s p < b) :
    superlevelSet f b ⊆ pyramidBand f s p.succ (Fin.last (m + 1)) := by
  rw [superlevelSet_def, pyramidBand_succ_last]
  exact Set.preimage_mono (Set.Ici_subset_Ioi.mpr hb)

private lemma pyramidLowerSet_anti {X : Type u} {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hs : Monotone s) {i₁ i₂ : Fin (m + 2)} (hi : i₁ ≤ i₂) :
    pyramidLowerSet f s i₂ ⊆ pyramidLowerSet f s i₁ := by
  revert hi
  refine Fin.cases (fun _ ↦ ?_) (fun p₁ ↦ Fin.cases (fun h0 ↦ ?_) (fun p₂ hp ↦ ?_) i₂) i₁
  · rw [pyramidLowerSet_zero]
    exact Set.subset_univ _
  · exact absurd h0 (not_le.mpr (Fin.succ_pos p₁))
  · rw [pyramidLowerSet_succ, pyramidLowerSet_succ]
    exact Set.preimage_mono (Set.Ioi_subset_Ioi (hs (Fin.succ_le_succ_iff.mp hp)))

private lemma pyramidUpperSet_mono {X : Type u} {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hs : Monotone s) {j₁ j₂ : Fin (m + 2)} (hj : j₁ ≤ j₂) :
    pyramidUpperSet f s j₁ ⊆ pyramidUpperSet f s j₂ := by
  revert hj
  refine Fin.lastCases (fun _ ↦ ?_)
    (fun q₂ ↦ Fin.lastCases (fun hlast ↦ ?_) (fun q₁ hq ↦ ?_) j₁) j₂
  · rw [pyramidUpperSet_last]
    exact Set.subset_univ _
  · exact absurd hlast (not_le.mpr (Fin.castSucc_lt_last q₂))
  · rw [pyramidUpperSet_castSucc, pyramidUpperSet_castSucc]
    exact Set.preimage_mono (Set.Iio_subset_Iio (hs (Fin.castSucc_le_castSucc_iff.mp hq)))

/-- Monotonicity of `pyramidBand`: for a monotone grid `s`, `pyramidBand f s i j` is antitone in
`i` and monotone in `j`. -/
theorem pyramidBand_subset {X : Type u} (f : X → ℝ) {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hs : Monotone s) {i₁ i₂ j₁ j₂ : Fin (m + 2)} (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) :
    pyramidBand f s i₂ j₁ ⊆ pyramidBand f s i₁ j₂ :=
  Set.inter_subset_inter (pyramidLowerSet_anti hs hi) (pyramidUpperSet_mono hs hj)

/-- In a Mayer–Vietoris diamond of a monotone grid `s`, the intersection of the left band
`(i.castSucc, j.castSucc)` and right band `(i.succ, j.succ)` is the bottom band
`(i.succ, j.castSucc)`. -/
theorem pyramidBand_inter_eq {X : Type u} (f : X → ℝ) {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hs : Monotone s) (i j : Fin (m + 1)) :
    pyramidBand f s i.castSucc j.castSucc ∩ pyramidBand f s i.succ j.succ =
      pyramidBand f s i.succ j.castSucc := by
  refine Set.Subset.antisymm (fun x hx ↦ ⟨hx.2.1, hx.1.2⟩) (Set.subset_inter ?_ ?_)
  · exact pyramidBand_subset f hs (Fin.castSucc_le_succ i) le_rfl
  · exact pyramidBand_subset f hs le_rfl (Fin.castSucc_le_succ j)

/-- In a Mayer–Vietoris diamond of a strictly monotone grid `s` with `i < j`, the union of the left
band `(i.castSucc, j.castSucc)` and right band `(i.succ, j.succ)` is the top band
`(i.castSucc, j.succ)`. -/
theorem pyramidBand_union_eq {X : Type u} (f : X → ℝ) {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hs : StrictMono s) {i j : Fin (m + 1)} (hij : i < j) :
    pyramidBand f s i.castSucc j.castSucc ∪ pyramidBand f s i.succ j.succ =
      pyramidBand f s i.castSucc j.succ := by
  refine Set.Subset.antisymm
    (Set.union_subset
      (pyramidBand_subset f hs.monotone le_rfl (Fin.castSucc_le_succ j))
      (pyramidBand_subset f hs.monotone (Fin.castSucc_le_succ i) le_rfl))
    (fun x hx ↦ ?_)
  by_cases hlt : f x < s j
  · refine Or.inl ⟨hx.1, ?_⟩
    rw [pyramidUpperSet_castSucc]
    exact hlt
  · refine Or.inr ⟨?_, hx.2⟩
    rw [pyramidLowerSet_succ]
    exact lt_of_lt_of_le (hs hij) (not_lt.mp hlt)

/-- For a continuous map `f : X → ℝ`, every pyramid band `pyramidBand f s i j` is open in `X`. -/
theorem isOpen_pyramidBand {X : Type u} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {m : ℕ} (s : Fin (m + 1) → ℝ) (i j : Fin (m + 2)) :
    IsOpen (pyramidBand f s i j) := by
  have hL : IsOpen (pyramidLowerSet f s i) := by
    refine Fin.cases ?_ (fun p ↦ ?_) i
    · rw [pyramidLowerSet_zero]; exact isOpen_univ
    · rw [pyramidLowerSet_succ]; exact isOpen_Ioi.preimage hf
  have hU : IsOpen (pyramidUpperSet f s j) := by
    refine Fin.lastCases ?_ (fun q ↦ ?_) j
    · rw [pyramidUpperSet_last]; exact isOpen_univ
    · rw [pyramidUpperSet_castSucc]; exact isOpen_Iio.preimage hf
  exact hL.inter hU

private lemma zSingularInclusion_comp_setCongr (k : Type u) [Ring k]
    {X : Type u} [TopologicalSpace X] {A A' B : Set X}
    (hAA' : A = A') (hAB : A ⊆ B) (hA'B : A' ⊆ B) (q : ℤ) :
    (zSingularInclusion k hA'B q).comp
        (zSingularLinearEquivOfHomeomorph k (Homeomorph.setCongr hAA') q).toLinearMap =
      zSingularInclusion k hAB q := by
  rw [zSingularInclusion_def, zSingularInclusion_def,
    zSingularLinearEquivOfHomeomorph_toLinearMap, ← zSingularLinearMap_comp]
  exact congrArg (fun g ↦ zSingularLinearMap k g q) (by ext x; rfl)

/-- The Mayer–Vietoris connecting `k`-linear map
`H_r(B(i.castSucc, j.succ); k) →ₗ[k] H_{r - 1}(B(i.succ, j.castSucc); k)` associated to a diamond
`i < j` of a strictly monotone grid `s`. -/
def pyramidDiamondDelta (k : Type u) [Ring k] {X : Type u} [TopologicalSpace X]
    {f : X → ℝ} (hf : Continuous f) {m : ℕ} {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    {i j : Fin (m + 1)} (hij : i < j) (r : ℤ) :
    (zSingularHomology k ↥(pyramidBand f s i.castSucc j.succ) r : Type u) →ₗ[k]
      (zSingularHomology k ↥(pyramidBand f s i.succ j.castSucc) (r - 1) : Type u) :=
  (zSingularLinearEquivOfHomeomorph k
      (Homeomorph.setCongr (pyramidBand_inter_eq f hs.monotone i j))
      (r - 1)).toLinearMap.comp
    (zMayerVietorisSubspaceDelta k
      (isOpen_pyramidBand hf s i.castSucc j.castSucc)
      (isOpen_pyramidBand hf s i.succ j.succ)
      (pyramidBand_union_eq f hs hij) r)

/-- Unfolding identity for `pyramidDiamondDelta`. -/
theorem pyramidDiamondDelta_def (k : Type u) [Ring k] {X : Type u} [TopologicalSpace X]
    {f : X → ℝ} (hf : Continuous f) {m : ℕ} {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    {i j : Fin (m + 1)} (hij : i < j) (r : ℤ) :
    pyramidDiamondDelta k hf hs hij r =
      (zSingularLinearEquivOfHomeomorph k
          (Homeomorph.setCongr (pyramidBand_inter_eq f hs.monotone i j))
          (r - 1)).toLinearMap.comp
        (zMayerVietorisSubspaceDelta k
          (isOpen_pyramidBand hf s i.castSucc j.castSucc)
          (isOpen_pyramidBand hf s i.succ j.succ)
          (pyramidBand_union_eq f hs hij) r) := by
  rfl

/-- Mayer–Vietoris exactness at the middle sum of a pyramid diamond (`i < j`): homology classes on
`(i.castSucc, j.castSucc)` and `(i.succ, j.succ)` agree in `(i.castSucc, j.succ)` if and only if
they come from a common class on `(i.succ, j.castSucc)`. -/
theorem pyramidDiamond_eq_iff_exists_inter (k : Type u) [Ring k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {m : ℕ} {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    {i j : Fin (m + 1)} (hij : i < j) (r : ℤ)
    (u : zSingularHomology k ↥(pyramidBand f s i.castSucc j.castSucc) r)
    (v : zSingularHomology k ↥(pyramidBand f s i.succ j.succ) r) :
    zSingularInclusion k (pyramidBand_subset f hs.monotone le_rfl (Fin.castSucc_le_succ j)) r u =
        zSingularInclusion k (pyramidBand_subset f hs.monotone (Fin.castSucc_le_succ i) le_rfl) r
          v ↔
      ∃ w : zSingularHomology k ↥(pyramidBand f s i.succ j.castSucc) r,
        zSingularInclusion k (pyramidBand_subset f hs.monotone (Fin.castSucc_le_succ i) le_rfl) r
            w = u ∧
          zSingularInclusion k (pyramidBand_subset f hs.monotone le_rfl (Fin.castSucc_le_succ j)) r
              w = v := by
  have hiff := zMayerVietorisSubspace_eq_iff_exists_inter k
    (isOpen_pyramidBand hf s i.castSucc j.castSucc)
    (isOpen_pyramidBand hf s i.succ j.succ)
    (pyramidBand_union_eq f hs hij) r u v
  let e := zSingularLinearEquivOfHomeomorph k
    (Homeomorph.setCongr (pyramidBand_inter_eq f hs.monotone i j)) r
  have hL := zSingularInclusion_comp_setCongr k (pyramidBand_inter_eq f hs.monotone i j)
    Set.inter_subset_left (pyramidBand_subset f hs.monotone (Fin.castSucc_le_succ i) le_rfl) r
  have hR := zSingularInclusion_comp_setCongr k (pyramidBand_inter_eq f hs.monotone i j)
    Set.inter_subset_right (pyramidBand_subset f hs.monotone le_rfl (Fin.castSucc_le_succ j)) r
  refine hiff.trans ⟨fun ⟨w₀, hwU, hwV⟩ ↦ ⟨e w₀, ?_, ?_⟩, fun ⟨w, hwU, hwV⟩ ↦ ⟨e.symm w, ?_, ?_⟩⟩
  · exact (LinearMap.congr_fun hL w₀).trans hwU
  · exact (LinearMap.congr_fun hR w₀).trans hwV
  · rw [← LinearMap.congr_fun hL (e.symm w), LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, e.apply_symm_apply, hwU]
  · rw [← LinearMap.congr_fun hR (e.symm w), LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, e.apply_symm_apply, hwV]

/-- Mayer–Vietoris exactness at the top band `(i.castSucc, j.succ)` of a pyramid diamond (`i < j`):
the kernel of `pyramidDiamondDelta` equals the sum of the images from `(i.castSucc, j.castSucc)`
and `(i.succ, j.succ)`. -/
theorem pyramidDiamond_ker_delta_eq_sup_range (k : Type u) [Ring k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {m : ℕ} {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    {i j : Fin (m + 1)} (hij : i < j) (r : ℤ) :
    LinearMap.ker (pyramidDiamondDelta k hf hs hij r) =
      LinearMap.range
          (zSingularInclusion k
            (pyramidBand_subset f hs.monotone le_rfl (Fin.castSucc_le_succ j)) r) ⊔
        LinearMap.range
          (zSingularInclusion k
            (pyramidBand_subset f hs.monotone (Fin.castSucc_le_succ i) le_rfl) r) := by
  let e := zSingularLinearEquivOfHomeomorph k
    (Homeomorph.setCongr (pyramidBand_inter_eq f hs.monotone i j)) (r - 1)
  let δ := zMayerVietorisSubspaceDelta k
    (isOpen_pyramidBand hf s i.castSucc j.castSucc)
    (isOpen_pyramidBand hf s i.succ j.succ)
    (pyramidBand_union_eq f hs hij) r
  have hker : LinearMap.ker (pyramidDiamondDelta k hf hs hij r) = LinearMap.ker δ := by
    ext x
    simp only [pyramidDiamondDelta_def, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    exact ⟨fun hx ↦ e.injective (hx.trans (map_zero _).symm), fun hx ↦ by rw [hx, map_zero]⟩
  rw [hker, zMayerVietorisSubspace_ker_delta_eq_sup_range]

/-- Mayer–Vietoris exactness at the bottom band `(i.succ, j.castSucc)` of a pyramid diamond
(`i < j`): the image of `pyramidDiamondDelta` equals the intersection of the kernels into
`(i.castSucc, j.castSucc)` and `(i.succ, j.succ)`. -/
theorem pyramidDiamond_range_delta_eq_inf_ker (k : Type u) [Ring k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {m : ℕ} {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    {i j : Fin (m + 1)} (hij : i < j) (r : ℤ) :
    LinearMap.range (pyramidDiamondDelta k hf hs hij r) =
      LinearMap.ker
          (zSingularInclusion k
            (pyramidBand_subset f hs.monotone (Fin.castSucc_le_succ i) le_rfl) (r - 1)) ⊓
        LinearMap.ker
          (zSingularInclusion k
            (pyramidBand_subset f hs.monotone le_rfl (Fin.castSucc_le_succ j)) (r - 1)) := by
  let e := zSingularLinearEquivOfHomeomorph k
    (Homeomorph.setCongr (pyramidBand_inter_eq f hs.monotone i j)) (r - 1)
  have hL := zSingularInclusion_comp_setCongr k (pyramidBand_inter_eq f hs.monotone i j)
    Set.inter_subset_left (pyramidBand_subset f hs.monotone (Fin.castSucc_le_succ i) le_rfl) (r - 1)
  have hR := zSingularInclusion_comp_setCongr k (pyramidBand_inter_eq f hs.monotone i j)
    Set.inter_subset_right (pyramidBand_subset f hs.monotone le_rfl (Fin.castSucc_le_succ j))
    (r - 1)
  rw [pyramidDiamondDelta_def, LinearMap.range_comp,
    zMayerVietorisSubspace_range_delta_eq_inf_ker]
  ext w
  simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_ker, LinearEquiv.coe_toLinearMap]
  refine ⟨?_, fun ⟨hwL, hwR⟩ ↦ ⟨e.symm w, ⟨?_, ?_⟩, e.apply_symm_apply w⟩⟩
  · rintro ⟨w₀, ⟨hwL, hwR⟩, rfl⟩
    exact ⟨(LinearMap.congr_fun hL w₀).trans hwL, (LinearMap.congr_fun hR w₀).trans hwR⟩
  · rw [← LinearMap.congr_fun hL (e.symm w), LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, e.apply_symm_apply, hwL]
  · rw [← LinearMap.congr_fun hR (e.symm w), LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, e.apply_symm_apply, hwR]

end PyramidBands

/-! ### 2. Critical grids and bottom-staircase finiteness induction -/

section CriticalGrids

/-- A finite critical grid `s : Fin (m + 1) → ℝ` for `f : X → ℝ` with coefficients in `k`: `s` is
strictly increasing, bounds `f(X)` within `[s 0, s (Fin.last m)]`, has finitely generated homology
on all pyramid bands `i ≤ j`, and induces homology isomorphisms from closed sublevel and superlevel
sets into the corresponding open rays between adjacent grid values. -/
structure IsCriticalGrid (k : Type u) [Ring k] {X : Type u} [TopologicalSpace X]
    (f : X → ℝ) {m : ℕ} (s : Fin (m + 1) → ℝ) : Prop where
  /-- The grid values `s 0 < s 1 < ... < s m` are strictly increasing. -/
  strictMono : StrictMono s
  /-- Every point of `X` has value at least `s 0`. -/
  lower_bound : ∀ x : X, s 0 ≤ f x
  /-- Every point of `X` has value at most `s (Fin.last m)`. -/
  upper_bound : ∀ x : X, f x ≤ s (Fin.last m)
  /-- Every pyramid band `pyramidBand f s i j` with `i ≤ j` has finitely generated homology over `k`
  in every integer degree `r`. -/
  moduleFinite_band :
    ∀ (i j : Fin (m + 2)), i ≤ j → ∀ r : ℤ,
      Module.Finite k (zSingularHomology k ↥(pyramidBand f s i j) r)
  /-- For `a ∈ [s_j, s_{j + 1})`, the inclusion `f⁻¹(-∞, a] ⊆ f⁻¹(-∞, s_{j + 1})` induces a
  bijection on `ℤ`-graded singular homology. -/
  bijective_sublevel :
    ∀ (j : Fin m) {a : ℝ} (ha : a ∈ Set.Ico (s j.castSucc) (s j.succ)) (r : ℤ),
      Function.Bijective
        (zSingularInclusion k (X := X)
          (sublevelSet_subset_pyramidBand_zero_castSucc f ha.2) r)
  /-- For `b ∈ (s_i, s_{i + 1}]`, the inclusion `f⁻¹[b, +∞) ⊆ f⁻¹(s_i, +∞)` induces a bijection on
  `ℤ`-graded singular homology. -/
  bijective_superlevel :
    ∀ (i : Fin m) {b : ℝ} (hb : b ∈ Set.Ioc (s i.castSucc) (s i.succ)) (r : ℤ),
      Function.Bijective
        (zSingularInclusion k (X := X)
          (superlevelSet_subset_pyramidBand_succ_last f hb.1) r)

/-- Over a division ring `k` for a continuous map `f : X → ℝ`, finite-dimensionality of all pyramid
bands `i ≤ j` follows inductively via `pyramidDiamond_ker_delta_eq_sup_range` from the diagonal
bands `(v, v)` and the bottom off-diagonal bands `(p.castSucc, p.succ)`. -/
theorem IsCriticalGrid.of_botStaircase (k : Type u) [DivisionRing k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {m : ℕ} {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    (hlow : ∀ x : X, s 0 ≤ f x) (hupp : ∀ x : X, f x ≤ s (Fin.last m))
    (hdiag : ∀ (v : Fin (m + 2)) (r : ℤ),
      Module.Finite k (zSingularHomology k ↥(pyramidBand f s v v) r))
    (hstep : ∀ (p : Fin (m + 1)) (r : ℤ),
      Module.Finite k (zSingularHomology k ↥(pyramidBand f s p.castSucc p.succ) r))
    (hsub : ∀ (j : Fin m) {a : ℝ} (ha : a ∈ Set.Ico (s j.castSucc) (s j.succ)) (r : ℤ),
      Function.Bijective
        (zSingularInclusion k (X := X)
          (sublevelSet_subset_pyramidBand_zero_castSucc f ha.2) r))
    (hsup : ∀ (i : Fin m) {b : ℝ} (hb : b ∈ Set.Ioc (s i.castSucc) (s i.succ)) (r : ℤ),
      Function.Bijective
        (zSingularInclusion k (X := X)
          (superlevelSet_subset_pyramidBand_succ_last f hb.1) r)) :
    IsCriticalGrid k f s where
  strictMono := hs
  lower_bound := hlow
  upper_bound := hupp
  bijective_sublevel := hsub
  bijective_superlevel := hsup
  moduleFinite_band := by
    suffices hall : ∀ (n : ℕ) (I J : Fin (m + 2)), I ≤ J → J.val - I.val = n → ∀ r : ℤ,
        Module.Finite k (zSingularHomology k ↥(pyramidBand f s I J) r) from
      fun I J hIJ r ↦ hall (J.val - I.val) I J hIJ rfl r
    intro n
    refine Nat.strong_induction_on n fun n ih I J hIJ hn r ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · have hEq : I = J := Fin.ext (by omega)
      subst hEq
      exact hdiag I r
    · rcases eq_or_ne n 1 with rfl | hn1
      · let p : Fin (m + 1) := ⟨I.val, by omega⟩
        have hI : p.castSucc = I := Fin.ext rfl
        have hJ : p.succ = J := Fin.ext (by simp [p]; omega)
        rw [← hI, ← hJ]
        exact hstep p r
      · have hn2 : 2 ≤ n := by omega
        let i : Fin (m + 1) := ⟨I.val, by omega⟩
        let j : Fin (m + 1) := ⟨J.val - 1, by omega⟩
        have hI : i.castSucc = I := Fin.ext rfl
        have hJ : j.succ = J := Fin.ext (by simp [j]; omega)
        have hij : i < j := by rw [Fin.lt_def]; simp [i, j]; omega
        have hL : Module.Finite k
            (zSingularHomology k ↥(pyramidBand f s i.castSucc j.castSucc) r) :=
          ih (n - 1) (by omega) i.castSucc j.castSucc
            (Fin.castSucc_le_castSucc_iff.mpr hij.le) (by simp [i, j]; omega) r
        have hR : Module.Finite k
            (zSingularHomology k ↥(pyramidBand f s i.succ j.succ) r) :=
          ih (n - 1) (by omega) i.succ j.succ
            (Fin.succ_le_succ_iff.mpr hij.le) (by simp [i, j]; omega) r
        have hB : Module.Finite k
            (zSingularHomology k ↥(pyramidBand f s i.succ j.castSucc) (r - 1)) :=
          ih (n - 2) (by omega) i.succ j.castSucc
            hij (by simp [i, j]; omega) (r - 1)
        let δ := pyramidDiamondDelta k hf hs hij r
        let incL := zSingularInclusion k
          (pyramidBand_subset f hs.monotone (le_rfl : i.castSucc ≤ i.castSucc)
            (Fin.castSucc_le_succ j)) r
        let incR := zSingularInclusion k
          (pyramidBand_subset f hs.monotone (Fin.castSucc_le_succ i)
            (le_rfl : j.succ ≤ j.succ)) r
        have hfgL : (LinearMap.range incL).FG :=
          Module.Finite.iff_fg.mp (Module.Finite.range incL)
        have hfgR : (LinearMap.range incR).FG :=
          Module.Finite.iff_fg.mp (Module.Finite.range incR)
        have hker_fin : Module.Finite k ↥(LinearMap.ker δ) := by
          rw [Module.Finite.iff_fg, pyramidDiamond_ker_delta_eq_sup_range k hf hs hij r]
          exact hfgL.sup hfgR
        have hquot_fin : Module.Finite k
            ((zSingularHomology k ↥(pyramidBand f s i.castSucc j.succ) r : Type u) ⧸
              LinearMap.ker δ) :=
          Module.Finite.equiv δ.quotKerEquivRange.symm
        have htop_fin : Module.Finite k
            (zSingularHomology k ↥(pyramidBand f s i.castSucc j.succ) r) :=
          Module.Finite.of_submodule_quotient (LinearMap.ker δ)
        rwa [hI, hJ] at htop_fin

/-- Homological tameness of a real-valued map `f : X → ℝ` over a field `k`: `f` is continuous and
admits a finite critical grid `s : Fin (m + 1) → ℝ`. -/
class IsHomologicallyTame (k : Type u) [Field k] {X : Type u} [TopologicalSpace X]
    (f : X → ℝ) : Prop where
  /-- The underlying map `f : X → ℝ` is continuous. -/
  continuous_map : Continuous f
  /-- Existence of a finite critical grid `s : Fin (m + 1) → ℝ` for `f`. -/
  exists_criticalGrid : ∃ (m : ℕ) (s : Fin (m + 1) → ℝ), IsCriticalGrid k f s

end CriticalGrids

/-! ### 3. Top-row sublevel/superlevel bridges and `Module.Finite` instances -/

section TopRowBridge

/-- The top-row column index `sublevelBandIdx s a : Fin (m + 2)` counting how many grid points
`p : Fin (m + 1)` satisfy `s p ≤ a`. -/
@[expose]
def sublevelBandIdx {m : ℕ} (s : Fin (m + 1) → ℝ) (a : ℝ) : Fin (m + 2) :=
  ⟨(@Finset.filter (Fin (m + 1)) (fun p ↦ s p ≤ a) (Classical.decPred _) Finset.univ).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin (m + 1)))⟩

/-- Unfolding identity for `sublevelBandIdx`. -/
theorem sublevelBandIdx_def {m : ℕ} (s : Fin (m + 1) → ℝ) (a : ℝ) :
    sublevelBandIdx s a =
      ⟨(@Finset.filter (Fin (m + 1)) (fun p ↦ s p ≤ a) (Classical.decPred _) Finset.univ).card,
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin (m + 1)))⟩ := by
  rfl

/-- `sublevelBandIdx s a` is monotone in `a : ℝ`. -/
theorem sublevelBandIdx_mono {m : ℕ} (s : Fin (m + 1) → ℝ) {a₁ a₂ : ℝ} (ha : a₁ ≤ a₂) :
    sublevelBandIdx s a₁ ≤ sublevelBandIdx s a₂ := by
  rw [Fin.le_def, sublevelBandIdx_def, sublevelBandIdx_def]
  dsimp only
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact hp.trans ha

/-- For `StrictMono s`, `p.succ ≤ sublevelBandIdx s a` holds if and only if `s p ≤ a`. -/
@[simp]
theorem succ_le_sublevelBandIdx_iff {m : ℕ} {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    (p : Fin (m + 1)) (a : ℝ) :
    p.succ ≤ sublevelBandIdx s a ↔ s p ≤ a := by
  let filt := @Finset.filter (Fin (m + 1)) (fun q ↦ s q ≤ a) (Classical.decPred _) Finset.univ
  have hcard : (sublevelBandIdx s a).val = filt.card := rfl
  refine ⟨fun hle ↦ not_lt.mp fun hlt ↦ ?_, fun hsp ↦ ?_⟩
  · have hsub : filt ⊆ Finset.Iio p := by
      intro q hq
      have hsq : s q ≤ a := (Finset.mem_filter.mp hq).2
      exact Finset.mem_Iio.mpr (hs.lt_iff_lt.mp (lt_of_le_of_lt hsq hlt))
    have hc : filt.card ≤ p.val := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio p)
    have hp1 : p.val + 1 ≤ filt.card := by simpa [Fin.le_def, hcard] using hle
    omega
  · have hsub : Finset.Iic p ⊆ filt := by
      intro q hq
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ q, (hs.monotone (Finset.mem_Iic.mp hq)).trans hsp⟩
    have hc : p.val + 1 ≤ filt.card :=
      (Fin.card_Iic p).symm.trans_le (Finset.card_le_card hsub)
    simpa [Fin.le_def, hcard] using hc

/-- For `StrictMono s`, `sublevelBandIdx s a ≤ p.castSucc` holds if and only if `a < s p`. -/
@[simp]
theorem sublevelBandIdx_le_castSucc_iff {m : ℕ} {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    (p : Fin (m + 1)) (a : ℝ) :
    sublevelBandIdx s a ≤ p.castSucc ↔ a < s p := by
  refine not_iff_not.mp ?_
  rw [not_le, not_lt]
  have hlt : p.castSucc < sublevelBandIdx s a ↔ p.succ ≤ sublevelBandIdx s a := by
    simp [Fin.lt_def, Fin.le_def]
  rw [hlt, succ_le_sublevelBandIdx_iff hs]

/-- The top-row row index `superlevelBandIdx s b : Fin (m + 2)` counting how many grid points
`p : Fin (m + 1)` satisfy `s p < b`. -/
@[expose]
def superlevelBandIdx {m : ℕ} (s : Fin (m + 1) → ℝ) (b : ℝ) : Fin (m + 2) :=
  ⟨(@Finset.filter (Fin (m + 1)) (fun p ↦ s p < b) (Classical.decPred _) Finset.univ).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin (m + 1)))⟩

/-- Unfolding identity for `superlevelBandIdx`. -/
theorem superlevelBandIdx_def {m : ℕ} (s : Fin (m + 1) → ℝ) (b : ℝ) :
    superlevelBandIdx s b =
      ⟨(@Finset.filter (Fin (m + 1)) (fun p ↦ s p < b) (Classical.decPred _) Finset.univ).card,
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin (m + 1)))⟩ := by
  rfl

/-- `superlevelBandIdx s b` is monotone in `b : ℝ`. -/
theorem superlevelBandIdx_mono {m : ℕ} (s : Fin (m + 1) → ℝ) {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) :
    superlevelBandIdx s b₁ ≤ superlevelBandIdx s b₂ := by
  rw [Fin.le_def, superlevelBandIdx_def, superlevelBandIdx_def]
  dsimp only
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact lt_of_lt_of_le hp hb

/-- For `StrictMono s`, `p.succ ≤ superlevelBandIdx s b` holds if and only if `s p < b`. -/
@[simp]
theorem succ_le_superlevelBandIdx_iff {m : ℕ} {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    (p : Fin (m + 1)) (b : ℝ) :
    p.succ ≤ superlevelBandIdx s b ↔ s p < b := by
  let filt := @Finset.filter (Fin (m + 1)) (fun q ↦ s q < b) (Classical.decPred _) Finset.univ
  have hcard : (superlevelBandIdx s b).val = filt.card := rfl
  refine ⟨fun hle ↦ not_le.mp fun hge ↦ ?_, fun hsp ↦ ?_⟩
  · have hsub : filt ⊆ Finset.Iio p := by
      intro q hq
      have hsq : s q < b := (Finset.mem_filter.mp hq).2
      exact Finset.mem_Iio.mpr (hs.lt_iff_lt.mp (lt_of_lt_of_le hsq hge))
    have hc : filt.card ≤ p.val := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio p)
    have hp1 : p.val + 1 ≤ filt.card := by simpa [Fin.le_def, hcard] using hle
    omega
  · have hsub : Finset.Iic p ⊆ filt := by
      intro q hq
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ q, lt_of_le_of_lt (hs.monotone (Finset.mem_Iic.mp hq)) hsp⟩
    have hc : p.val + 1 ≤ filt.card :=
      (Fin.card_Iic p).symm.trans_le (Finset.card_le_card hsub)
    simpa [Fin.le_def, hcard] using hc

/-- For `StrictMono s`, `superlevelBandIdx s b ≤ p.castSucc` holds if and only if `b ≤ s p`. -/
@[simp]
theorem superlevelBandIdx_le_castSucc_iff {m : ℕ} {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    (p : Fin (m + 1)) (b : ℝ) :
    superlevelBandIdx s b ≤ p.castSucc ↔ b ≤ s p := by
  refine not_iff_not.mp ?_
  rw [not_le, not_le]
  have hlt : p.castSucc < superlevelBandIdx s b ↔ p.succ ≤ superlevelBandIdx s b := by
    simp [Fin.lt_def, Fin.le_def]
  rw [hlt, succ_le_superlevelBandIdx_iff hs]

private lemma bijective_inclusion_of_eq_target {k : Type u} [Ring k]
    {X : Type u} [TopologicalSpace X] {A B B' : Set X}
    (hBB' : B = B') (h : A ⊆ B) (h' : A ⊆ B') (r : ℤ)
    (hbij : Function.Bijective (zSingularInclusion k h' r)) :
    Function.Bijective (zSingularInclusion k h r) := by
  subst hBB'
  exact hbij

/-- Under a critical grid `s`, every closed sublevel set `sublevelSet f a` is contained in the
top-row open band `pyramidBand f s 0 (sublevelBandIdx s a)`. -/
theorem sublevelSet_subset_pyramidBand {k : Type u} [Ring k] {X : Type u} [TopologicalSpace X]
    {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s) (a : ℝ) :
    sublevelSet f a ⊆ pyramidBand f s 0 (sublevelBandIdx s a) := by
  by_cases ha0 : a < s 0
  · have hidx : sublevelBandIdx s a = 0 := by
      have hle := (sublevelBandIdx_le_castSucc_iff hg.strictMono (0 : Fin (m + 1)) a).mpr ha0
      rw [Fin.castSucc_zero] at hle
      exact Fin.le_zero_iff.mp hle
    intro x hx
    exact absurd (lt_of_le_of_lt (mem_sublevelSet_iff.mp hx) ha0) (not_lt_of_ge (hg.lower_bound x))
  · by_cases ham : s (Fin.last m) ≤ a
    · have hidx : sublevelBandIdx s a = Fin.last (m + 1) :=
        Fin.le_antisymm (Fin.le_last _)
          (Fin.succ_last m ▸ (succ_le_sublevelBandIdx_iff hg.strictMono (Fin.last m) a).mpr ham)
      rw [hidx, pyramidBand_zero_last]
      exact Set.subset_univ _
    · have h1 : (0 : Fin (m + 1)).succ ≤ sublevelBandIdx s a :=
        (succ_le_sublevelBandIdx_iff hg.strictMono 0 a).mpr (not_lt.mp ha0)
      have h2 : sublevelBandIdx s a ≤ (Fin.last m).castSucc :=
        (sublevelBandIdx_le_castSucc_iff hg.strictMono (Fin.last m) a).mpr (not_le.mp ham)
      let j : Fin m := ⟨(sublevelBandIdx s a).val - 1, by
        have hv1 : 1 ≤ (sublevelBandIdx s a).val := h1
        have hv2 : (sublevelBandIdx s a).val ≤ m := h2
        omega⟩
      have hidx : sublevelBandIdx s a = j.succ.castSucc := by
        ext
        have hv1 : 1 ≤ (sublevelBandIdx s a).val := h1
        simp [j]
        omega
      have haj : a < s j.succ :=
        (sublevelBandIdx_le_castSucc_iff hg.strictMono j.succ a).mp (le_of_eq hidx)
      rw [hidx]
      exact sublevelSet_subset_pyramidBand_zero_castSucc f haj

/-- Under a critical grid `s`, the inclusion
`sublevelSet f a ⊆ pyramidBand f s 0 (sublevelBandIdx s a)` induces a bijection on `ℤ`-graded
singular homology for every `a : ℝ` and `r : ℤ`. -/
theorem bijective_zSingularInclusion_sublevelBand {k : Type u} [Ring k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hg : IsCriticalGrid k f s) (a : ℝ) (r : ℤ) :
    Function.Bijective (zSingularInclusion k (X := X) (sublevelSet_subset_pyramidBand hg a) r) := by
  by_cases ha0 : a < s 0
  · have hidx : sublevelBandIdx s a = 0 := by
      have hle := (sublevelBandIdx_le_castSucc_iff hg.strictMono (0 : Fin (m + 1)) a).mpr ha0
      rw [Fin.castSucc_zero] at hle
      exact Fin.le_zero_iff.mp hle
    have hEq : sublevelSet f a = pyramidBand f s 0 (sublevelBandIdx s a) := by
      rw [hidx, pyramidBand_zero_zero_of_lower hg.lower_bound]
      ext x
      exact ⟨fun hx ↦ absurd (lt_of_le_of_lt (mem_sublevelSet_iff.mp hx) ha0)
        (not_lt_of_ge (hg.lower_bound x)), False.elim⟩
    exact bijective_zSingularInclusion_of_eq k hEq r
  · by_cases ham : s (Fin.last m) ≤ a
    · have hidx : sublevelBandIdx s a = Fin.last (m + 1) :=
        Fin.le_antisymm (Fin.le_last _)
          (Fin.succ_last m ▸ (succ_le_sublevelBandIdx_iff hg.strictMono (Fin.last m) a).mpr ham)
      have hEq : sublevelSet f a = pyramidBand f s 0 (sublevelBandIdx s a) := by
        rw [hidx, pyramidBand_zero_last]
        ext x
        exact ⟨fun _ ↦ trivial, fun _ ↦ mem_sublevelSet_iff.mpr ((hg.upper_bound x).trans ham)⟩
      exact bijective_zSingularInclusion_of_eq k hEq r
    · have h1 : (0 : Fin (m + 1)).succ ≤ sublevelBandIdx s a :=
        (succ_le_sublevelBandIdx_iff hg.strictMono 0 a).mpr (not_lt.mp ha0)
      have h2 : sublevelBandIdx s a ≤ (Fin.last m).castSucc :=
        (sublevelBandIdx_le_castSucc_iff hg.strictMono (Fin.last m) a).mpr (not_le.mp ham)
      have hv1 : 1 ≤ (sublevelBandIdx s a).val := h1
      have hv2 : (sublevelBandIdx s a).val ≤ m := h2
      let j : Fin m := ⟨(sublevelBandIdx s a).val - 1, by omega⟩
      have hidx_lo : j.castSucc.succ = sublevelBandIdx s a := by ext; simp [j]; omega
      have hidx_hi : sublevelBandIdx s a = j.succ.castSucc := by ext; simp [j]; omega
      have ha_mem : a ∈ Set.Ico (s j.castSucc) (s j.succ) :=
        ⟨(succ_le_sublevelBandIdx_iff hg.strictMono j.castSucc a).mp (le_of_eq hidx_lo),
          (sublevelBandIdx_le_castSucc_iff hg.strictMono j.succ a).mp (le_of_eq hidx_hi)⟩
      exact bijective_inclusion_of_eq_target (congrArg (pyramidBand f s 0) hidx_hi)
        (sublevelSet_subset_pyramidBand hg a)
        (sublevelSet_subset_pyramidBand_zero_castSucc f ha_mem.2) r
        (hg.bijective_sublevel j ha_mem r)

/-- The `k`-linear equivalence
`H_r(f⁻¹(-∞, a]; k) ≃ₗ[k] H_r(pyramidBand f s 0 (sublevelBandIdx s a); k)` induced by inclusion
under a critical grid `s`. -/
def sublevelBandLinearEquiv {k : Type u} [Ring k] {X : Type u} [TopologicalSpace X]
    {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s) (a : ℝ) (r : ℤ) :
    (zSingularHomology k ↥(sublevelSet f a) r : Type u) ≃ₗ[k]
      (zSingularHomology k ↥(pyramidBand f s 0 (sublevelBandIdx s a)) r : Type u) :=
  LinearEquiv.ofBijective (zSingularInclusion k (sublevelSet_subset_pyramidBand hg a) r)
    (bijective_zSingularInclusion_sublevelBand hg a r)

@[simp]
theorem sublevelBandLinearEquiv_apply {k : Type u} [Ring k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hg : IsCriticalGrid k f s) (a : ℝ) (r : ℤ)
    (x : zSingularHomology k ↥(sublevelSet f a) r) :
    sublevelBandLinearEquiv hg a r x =
      zSingularInclusion k (sublevelSet_subset_pyramidBand hg a) r x :=
  LinearEquiv.ofBijective_apply _ x

@[simp]
theorem sublevelBandLinearEquiv_toLinearMap {k : Type u} [Ring k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hg : IsCriticalGrid k f s) (a : ℝ) (r : ℤ) :
    (sublevelBandLinearEquiv hg a r).toLinearMap =
      zSingularInclusion k (sublevelSet_subset_pyramidBand hg a) r :=
  LinearMap.ext fun x ↦ sublevelBandLinearEquiv_apply hg a r x

/-- Under a critical grid `s`, every closed superlevel set `superlevelSet f b` is contained in the
top-row open band `pyramidBand f s (superlevelBandIdx s b) (Fin.last (m + 1))`. -/
theorem superlevelSet_subset_pyramidBand {k : Type u} [Ring k] {X : Type u} [TopologicalSpace X]
    {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s) (b : ℝ) :
    superlevelSet f b ⊆ pyramidBand f s (superlevelBandIdx s b) (Fin.last (m + 1)) := by
  by_cases hb0 : b ≤ s 0
  · have hidx : superlevelBandIdx s b = 0 := by
      have hle := (superlevelBandIdx_le_castSucc_iff hg.strictMono (0 : Fin (m + 1)) b).mpr hb0
      rw [Fin.castSucc_zero] at hle
      exact Fin.le_zero_iff.mp hle
    rw [hidx, pyramidBand_zero_last]
    exact Set.subset_univ _
  · by_cases hbm : s (Fin.last m) < b
    · intro x hx
      exact absurd (lt_of_lt_of_le hbm (mem_superlevelSet_iff.mp hx))
        (not_lt_of_ge (hg.upper_bound x))
    · have h1 : (0 : Fin (m + 1)).succ ≤ superlevelBandIdx s b :=
        (succ_le_superlevelBandIdx_iff hg.strictMono 0 b).mpr (not_le.mp hb0)
      have h2 : superlevelBandIdx s b ≤ (Fin.last m).castSucc :=
        (superlevelBandIdx_le_castSucc_iff hg.strictMono (Fin.last m) b).mpr (not_lt.mp hbm)
      have hv1 : 1 ≤ (superlevelBandIdx s b).val := h1
      have hv2 : (superlevelBandIdx s b).val ≤ m := h2
      let i : Fin m := ⟨(superlevelBandIdx s b).val - 1, by omega⟩
      have hidx : superlevelBandIdx s b = i.castSucc.succ := by ext; simp [i]; omega
      have hbi : s i.castSucc < b :=
        (succ_le_superlevelBandIdx_iff hg.strictMono i.castSucc b).mp (le_of_eq hidx.symm)
      rw [hidx]
      exact superlevelSet_subset_pyramidBand_succ_last f hbi

/-- Under a critical grid `s`, the inclusion
`superlevelSet f b ⊆ pyramidBand f s (superlevelBandIdx s b) (Fin.last (m + 1))` induces a
bijection on `ℤ`-graded singular homology for every `b : ℝ` and `r : ℤ`. -/
theorem bijective_zSingularInclusion_superlevelBand {k : Type u} [Ring k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hg : IsCriticalGrid k f s) (b : ℝ) (r : ℤ) :
    Function.Bijective
      (zSingularInclusion k (X := X) (superlevelSet_subset_pyramidBand hg b) r) := by
  by_cases hb0 : b ≤ s 0
  · have hidx : superlevelBandIdx s b = 0 := by
      have hle := (superlevelBandIdx_le_castSucc_iff hg.strictMono (0 : Fin (m + 1)) b).mpr hb0
      rw [Fin.castSucc_zero] at hle
      exact Fin.le_zero_iff.mp hle
    have hEq : superlevelSet f b = pyramidBand f s (superlevelBandIdx s b) (Fin.last (m + 1)) := by
      rw [hidx, pyramidBand_zero_last]
      ext x
      exact ⟨fun _ ↦ trivial, fun _ ↦ mem_superlevelSet_iff.mpr (hb0.trans (hg.lower_bound x))⟩
    exact bijective_zSingularInclusion_of_eq k hEq r
  · by_cases hbm : s (Fin.last m) < b
    · have hidx : superlevelBandIdx s b = Fin.last (m + 1) :=
        Fin.le_antisymm (Fin.le_last _)
          (Fin.succ_last m ▸ (succ_le_superlevelBandIdx_iff hg.strictMono (Fin.last m) b).mpr hbm)
      have hEq :
          superlevelSet f b = pyramidBand f s (superlevelBandIdx s b) (Fin.last (m + 1)) := by
        rw [hidx, pyramidBand_last_last_of_upper hg.upper_bound]
        ext x
        exact ⟨fun hx ↦ absurd (lt_of_lt_of_le hbm (mem_superlevelSet_iff.mp hx))
          (not_lt_of_ge (hg.upper_bound x)), False.elim⟩
      exact bijective_zSingularInclusion_of_eq k hEq r
    · have h1 : (0 : Fin (m + 1)).succ ≤ superlevelBandIdx s b :=
        (succ_le_superlevelBandIdx_iff hg.strictMono 0 b).mpr (not_le.mp hb0)
      have h2 : superlevelBandIdx s b ≤ (Fin.last m).castSucc :=
        (superlevelBandIdx_le_castSucc_iff hg.strictMono (Fin.last m) b).mpr (not_lt.mp hbm)
      have hv1 : 1 ≤ (superlevelBandIdx s b).val := h1
      have hv2 : (superlevelBandIdx s b).val ≤ m := h2
      let i : Fin m := ⟨(superlevelBandIdx s b).val - 1, by omega⟩
      have hidx_lo : superlevelBandIdx s b = i.castSucc.succ := by ext; simp [i]; omega
      have hidx_hi : superlevelBandIdx s b = i.succ.castSucc := by ext; simp [i]; omega
      have hb_mem : b ∈ Set.Ioc (s i.castSucc) (s i.succ) :=
        ⟨(succ_le_superlevelBandIdx_iff hg.strictMono i.castSucc b).mp (le_of_eq hidx_lo.symm),
          (superlevelBandIdx_le_castSucc_iff hg.strictMono i.succ b).mp (le_of_eq hidx_hi)⟩
      exact bijective_inclusion_of_eq_target
        (congrArg (fun idx ↦ pyramidBand f s idx (Fin.last (m + 1))) hidx_lo)
        (superlevelSet_subset_pyramidBand hg b)
        (superlevelSet_subset_pyramidBand_succ_last f hb_mem.1) r
        (hg.bijective_superlevel i hb_mem r)

/-- The `k`-linear equivalence
`H_r(f⁻¹[b, +∞); k) ≃ₗ[k] H_r(pyramidBand f s (superlevelBandIdx s b) (Fin.last (m + 1)); k)`
induced by inclusion under a critical grid `s`. -/
def superlevelBandLinearEquiv {k : Type u} [Ring k] {X : Type u} [TopologicalSpace X]
    {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s) (b : ℝ) (r : ℤ) :
    (zSingularHomology k ↥(superlevelSet f b) r : Type u) ≃ₗ[k]
      (zSingularHomology k ↥(pyramidBand f s (superlevelBandIdx s b) (Fin.last (m + 1))) r :
        Type u) :=
  LinearEquiv.ofBijective (zSingularInclusion k (superlevelSet_subset_pyramidBand hg b) r)
    (bijective_zSingularInclusion_superlevelBand hg b r)

@[simp]
theorem superlevelBandLinearEquiv_apply {k : Type u} [Ring k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hg : IsCriticalGrid k f s) (b : ℝ) (r : ℤ)
    (x : zSingularHomology k ↥(superlevelSet f b) r) :
    superlevelBandLinearEquiv hg b r x =
      zSingularInclusion k (superlevelSet_subset_pyramidBand hg b) r x :=
  LinearEquiv.ofBijective_apply _ x

@[simp]
theorem superlevelBandLinearEquiv_toLinearMap {k : Type u} [Ring k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hg : IsCriticalGrid k f s) (b : ℝ) (r : ℤ) :
    (superlevelBandLinearEquiv hg b r).toLinearMap =
      zSingularInclusion k (superlevelSet_subset_pyramidBand hg b) r :=
  LinearMap.ext fun x ↦ superlevelBandLinearEquiv_apply hg b r x

/-- Canonical `k`-linear equivalence between the homology of the apex band
`pyramidBand f s 0 (Fin.last (m + 1)) = Set.univ` and ambient homology `H_r(X; k)`. -/
def pyramidTopEquiv (k : Type u) [Ring k] {X : Type u} [TopologicalSpace X]
    (f : X → ℝ) {m : ℕ} (s : Fin (m + 1) → ℝ) (r : ℤ) :
    (zSingularHomology k ↥(pyramidBand f s 0 (Fin.last (m + 1))) r : Type u) ≃ₗ[k]
      (zSingularHomology k X r : Type u) :=
  zSingularLinearEquivOfHomeomorph k
    ((Homeomorph.setCongr (X := X) (pyramidBand_zero_last f s)).trans (Homeomorph.Set.univ X)) r

/-- Unfolding identity for `pyramidTopEquiv`. -/
theorem pyramidTopEquiv_def (k : Type u) [Ring k] {X : Type u} [TopologicalSpace X]
    (f : X → ℝ) {m : ℕ} (s : Fin (m + 1) → ℝ) (r : ℤ) :
    pyramidTopEquiv k f s r =
      zSingularLinearEquivOfHomeomorph k
        ((Homeomorph.setCongr (X := X) (pyramidBand_zero_last f s)).trans
          (Homeomorph.Set.univ X)) r := by
  rfl

/-- Composing `pyramidTopEquiv` with any subset inclusion into the apex band recovers the ambient
inclusion map `zSingularSubtype`. -/
@[simp]
theorem pyramidTopEquiv_comp_inclusion (k : Type u) [Ring k] {X : Type u} [TopologicalSpace X]
    (f : X → ℝ) {m : ℕ} (s : Fin (m + 1) → ℝ) {A : Set X}
    (hA : A ⊆ pyramidBand f s 0 (Fin.last (m + 1))) (r : ℤ) :
    (pyramidTopEquiv k f s r).toLinearMap.comp (zSingularInclusion k hA r) =
      zSingularSubtype k A r := by
  rw [pyramidTopEquiv_def, zSingularLinearEquivOfHomeomorph_toLinearMap,
    zSingularInclusion_def, zSingularSubtype_def, ← zSingularLinearMap_comp]
  exact congrArg (fun g ↦ zSingularLinearMap k g r) (by ext x; rfl)

/-- Under `[IsHomologicallyTame k f]`, the ambient singular homology `zSingularHomology k X r` is
finite-dimensional over `k` in every integer degree `r`. -/
theorem IsHomologicallyTame.moduleFinite_zSingularHomology (k : Type u) [Field k]
    {X : Type u} [TopologicalSpace X] (f : X → ℝ) [IsHomologicallyTame k f] (r : ℤ) :
    Module.Finite k (zSingularHomology k X r) := by
  obtain ⟨m, s, hg⟩ := IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)
  have := hg.moduleFinite_band 0 (Fin.last (m + 1)) (Fin.zero_le _) r
  exact Module.Finite.equiv (pyramidTopEquiv k f s r)

/-- Under `[IsHomologicallyTame k f]`, the sublevel homology
`zSingularHomology k ↥(sublevelSet f a) r` is finite-dimensional over `k` for all `a : ℝ` and
`r : ℤ`. -/
instance instModuleFiniteSublevelOfTame (k : Type u) [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} [IsHomologicallyTame k f] (a : ℝ) (r : ℤ) :
    Module.Finite k (zSingularHomology k ↥(sublevelSet f a) r) := by
  obtain ⟨m, s, hg⟩ := IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)
  have := hg.moduleFinite_band 0 (sublevelBandIdx s a) (Fin.zero_le _) r
  exact Module.Finite.equiv (sublevelBandLinearEquiv hg a r).symm

/-- Under `[IsHomologicallyTame k f]`, the superlevel homology
`zSingularHomology k ↥(superlevelSet f a) r` is finite-dimensional over `k` for all `a : ℝ` and
`r : ℤ`. -/
instance instModuleFiniteSuperlevelOfTame (k : Type u) [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} [IsHomologicallyTame k f] (a : ℝ) (r : ℤ) :
    Module.Finite k (zSingularHomology k ↥(superlevelSet f a) r) := by
  obtain ⟨m, s, hg⟩ := IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)
  have := hg.moduleFinite_band (superlevelBandIdx s a) (Fin.last (m + 1)) (Fin.le_last _) r
  exact Module.Finite.equiv (superlevelBandLinearEquiv hg a r).symm

/-- Under `[IsHomologicallyTame k f]`, every Burghelea–Haller intersection submodule
`bhFSubmodule f k r a b` is finite-dimensional over `k`. -/
instance instModuleFiniteBhFSubmoduleOfTame (k : Type u) [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} [IsHomologicallyTame k f]
    (r : ℤ) (a b : ℝ) :
    Module.Finite k ↥(bhFSubmodule f k r a b) := by
  have := IsHomologicallyTame.moduleFinite_zSingularHomology k f r
  infer_instance

/-- Under `[IsHomologicallyTame k f]`, every sublevel kernel submodule `bhSublevelKer f k r a b` is
finite-dimensional over `k`. -/
instance instModuleFiniteBhSublevelKerOfTame (k : Type u) [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} [IsHomologicallyTame k f]
    (r : ℤ) (a b : ℝ) :
    Module.Finite k ↥(bhSublevelKer f k r a b) :=
  inferInstance

/-- Under `[IsHomologicallyTame k f]`, every superlevel kernel submodule `bhSuperlevelKer f k r a b`
is finite-dimensional over `k`. -/
instance instModuleFiniteBhSuperlevelKerOfTame (k : Type u) [Field k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} [IsHomologicallyTame k f]
    (r : ℤ) (a b : ℝ) :
    Module.Finite k ↥(bhSuperlevelKer f k r a b) :=
  inferInstance

private lemma bhSublevelImage_eq_map_pyramidTopEquiv {k : Type u} [Ring k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hg : IsCriticalGrid k f s) (r : ℤ) (a : ℝ) :
    bhSublevelImage f k r a =
      (LinearMap.range
          (zSingularInclusion k
            (pyramidBand_subset f hg.strictMono.monotone (le_rfl : (0 : Fin (m + 2)) ≤ 0)
              (Fin.le_last (sublevelBandIdx s a))) r)).map
        (pyramidTopEquiv k f s r).toLinearMap := by
  let hPyr := pyramidBand_subset f hg.strictMono.monotone (le_rfl : (0 : Fin (m + 2)) ≤ 0)
    (Fin.le_last (sublevelBandIdx s a))
  have hcomp : zSingularSubtype k (sublevelSet f a) r =
      (pyramidTopEquiv k f s r).toLinearMap.comp
        ((zSingularInclusion k hPyr r).comp (sublevelBandLinearEquiv hg a r).toLinearMap) := by
    rw [sublevelBandLinearEquiv_toLinearMap, zSingularInclusion_trans,
      pyramidTopEquiv_comp_inclusion]
  rw [bhSublevelImage_def, hcomp, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

private lemma bhSuperlevelImage_eq_map_pyramidTopEquiv {k : Type u} [Ring k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hg : IsCriticalGrid k f s) (r : ℤ) (b : ℝ) :
    bhSuperlevelImage f k r b =
      (LinearMap.range
          (zSingularInclusion k
            (pyramidBand_subset f hg.strictMono.monotone (Fin.zero_le (superlevelBandIdx s b))
              (le_rfl : Fin.last (m + 1) ≤ Fin.last (m + 1))) r)).map
        (pyramidTopEquiv k f s r).toLinearMap := by
  let hPyr := pyramidBand_subset f hg.strictMono.monotone
    (Fin.zero_le (superlevelBandIdx s b)) (le_rfl : Fin.last (m + 1) ≤ Fin.last (m + 1))
  have hcomp : zSingularSubtype k (superlevelSet f b) r =
      (pyramidTopEquiv k f s r).toLinearMap.comp
        ((zSingularInclusion k hPyr r).comp (superlevelBandLinearEquiv hg b r).toLinearMap) := by
    rw [superlevelBandLinearEquiv_toLinearMap, zSingularInclusion_trans,
      pyramidTopEquiv_comp_inclusion]
  rw [bhSuperlevelImage_def, hcomp, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

/-- Under a critical grid `s`, the `finrank` of `H_r(f⁻¹(-∞, a]; k)` equals the `finrank` of
`H_r(pyramidBand f s 0 (sublevelBandIdx s a); k)`. -/
theorem finrank_sublevel_eq_pyramid {k : Type u} [Ring k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hg : IsCriticalGrid k f s) (r : ℤ) (a : ℝ) :
    Module.finrank k (zSingularHomology k ↥(sublevelSet f a) r) =
      Module.finrank k (zSingularHomology k ↥(pyramidBand f s 0 (sublevelBandIdx s a)) r) :=
  (sublevelBandLinearEquiv hg a r).finrank_eq

/-- Under a critical grid `s`, the `finrank` of `bhSublevelImage f k r a` equals the `finrank` of
the image of `H_r(pyramidBand f s 0 (sublevelBandIdx s a); k)` in the apex band. -/
theorem finrank_bhSublevelImage_eq_pyramid {k : Type u} [Ring k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hg : IsCriticalGrid k f s) (r : ℤ) (a : ℝ) :
    Module.finrank k ↥(bhSublevelImage f k r a) =
      Module.finrank k
        ↥(LinearMap.range
          (zSingularInclusion k
            (pyramidBand_subset f hg.strictMono.monotone (le_rfl : (0 : Fin (m + 2)) ≤ 0)
              (Fin.le_last (sublevelBandIdx s a))) r)) := by
  rw [bhSublevelImage_eq_map_pyramidTopEquiv hg r a]
  exact LinearEquiv.finrank_map_eq (pyramidTopEquiv k f s r) _

/-- Under a critical grid `s`, the `finrank` of `H_r(f⁻¹[b, +∞); k)` equals the `finrank` of
`H_r(pyramidBand f s (superlevelBandIdx s b) (Fin.last (m + 1)); k)`. -/
theorem finrank_superlevel_eq_pyramid {k : Type u} [Ring k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hg : IsCriticalGrid k f s) (r : ℤ) (b : ℝ) :
    Module.finrank k (zSingularHomology k ↥(superlevelSet f b) r) =
      Module.finrank k
        (zSingularHomology k ↥(pyramidBand f s (superlevelBandIdx s b) (Fin.last (m + 1))) r) :=
  (superlevelBandLinearEquiv hg b r).finrank_eq

/-- Under a critical grid `s`, the `finrank` of `bhSuperlevelImage f k r b` equals the `finrank` of
the image of `H_r(pyramidBand f s (superlevelBandIdx s b) (Fin.last (m + 1)); k)` in the apex
band. -/
theorem finrank_bhSuperlevelImage_eq_pyramid {k : Type u} [Ring k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hg : IsCriticalGrid k f s) (r : ℤ) (b : ℝ) :
    Module.finrank k ↥(bhSuperlevelImage f k r b) =
      Module.finrank k
        ↥(LinearMap.range
          (zSingularInclusion k
            (pyramidBand_subset f hg.strictMono.monotone (Fin.zero_le (superlevelBandIdx s b))
              (le_rfl : Fin.last (m + 1) ≤ Fin.last (m + 1))) r)) := by
  rw [bhSuperlevelImage_eq_map_pyramidTopEquiv hg r b]
  exact LinearEquiv.finrank_map_eq (pyramidTopEquiv k f s r) _

/-- Under a critical grid `s` over a division ring `k`, `bhFDim f k r a b` equals the `finrank` of
the intersection of the top-row sublevel-band and superlevel-band images inside the apex band
`pyramidBand f s 0 (Fin.last (m + 1))`. -/
theorem bhFDim_eq_finrank_inf_pyramid {k : Type u} [DivisionRing k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hg : IsCriticalGrid k f s) (r : ℤ) (a b : ℝ) :
    bhFDim f k r a b =
      Module.finrank k
        ↥(LinearMap.range
            (zSingularInclusion k
              (pyramidBand_subset f hg.strictMono.monotone (le_rfl : (0 : Fin (m + 2)) ≤ 0)
                (Fin.le_last (sublevelBandIdx s a))) r) ⊓
          LinearMap.range
            (zSingularInclusion k
              (pyramidBand_subset f hg.strictMono.monotone
                (Fin.zero_le (superlevelBandIdx s b))
                (le_rfl : Fin.last (m + 1) ≤ Fin.last (m + 1))) r)) := by
  let e := pyramidTopEquiv k f s r
  rw [bhFDim_def, bhFSubmodule_def, bhSublevelImage_eq_map_pyramidTopEquiv hg r a,
    bhSuperlevelImage_eq_map_pyramidTopEquiv hg r b,
    ← Submodule.map_inf e.toLinearMap e.injective]
  exact LinearEquiv.finrank_map_eq e _

/-- Under a critical grid `s`, for `a ≤ b`, the `finrank` of `bhSublevelKer f k r a b` equals the
`finrank` of the kernel of the top-row pyramid inclusion from `(0, sublevelBandIdx s a)` to
`(0, sublevelBandIdx s b)`. -/
theorem finrank_bhSublevelKer_eq_pyramid {k : Type u} [Ring k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hg : IsCriticalGrid k f s) (r : ℤ) {a b : ℝ} (hab : a ≤ b) :
    Module.finrank k ↥(bhSublevelKer f k r a b) =
      Module.finrank k
        ↥(LinearMap.ker
          (zSingularInclusion k
            (pyramidBand_subset f hg.strictMono.monotone (le_rfl : (0 : Fin (m + 2)) ≤ 0)
              (sublevelBandIdx_mono s hab)) r)) := by
  let ea := sublevelBandLinearEquiv hg a r
  let eb := sublevelBandLinearEquiv hg b r
  let g := zSingularInclusion k
    (pyramidBand_subset f hg.strictMono.monotone (le_rfl : (0 : Fin (m + 2)) ≤ 0)
      (sublevelBandIdx_mono s hab)) r
  have hsq : eb.toLinearMap.comp (sublevelHomologyMap f k r hab) = g.comp ea.toLinearMap := by
    rw [sublevelHomologyMap_def, sublevelBandLinearEquiv_toLinearMap,
      sublevelBandLinearEquiv_toLinearMap, zSingularInclusion_trans, zSingularInclusion_trans]
  have hmap : (bhSublevelKer f k r a b).map ea.toLinearMap = LinearMap.ker g := by
    rw [bhSublevelKer_of_le f k r hab]
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_toLinearMap]
    refine ⟨?_, fun hy ↦ ⟨ea.symm y, ?_, ea.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      have h1 := LinearMap.congr_fun hsq x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1
      rw [← h1, hx, map_zero]
    · apply eb.injective
      have h1 := LinearMap.congr_fun hsq (ea.symm y)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ea.apply_symm_apply] at h1
      rw [h1, hy, map_zero]
  rw [← hmap]
  exact (LinearEquiv.finrank_map_eq ea _).symm

/-- Under a critical grid `s`, for `b ≤ a`, the `finrank` of `bhSuperlevelKer f k r a b` equals the
`finrank` of the kernel of the top-row pyramid inclusion from
`(superlevelBandIdx s a, Fin.last (m + 1))` to `(superlevelBandIdx s b, Fin.last (m + 1))`. -/
theorem finrank_bhSuperlevelKer_eq_pyramid {k : Type u} [Ring k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hg : IsCriticalGrid k f s) (r : ℤ) {a b : ℝ} (hba : b ≤ a) :
    Module.finrank k ↥(bhSuperlevelKer f k r a b) =
      Module.finrank k
        ↥(LinearMap.ker
          (zSingularInclusion k
            (pyramidBand_subset f hg.strictMono.monotone (superlevelBandIdx_mono s hba)
              (le_rfl : Fin.last (m + 1) ≤ Fin.last (m + 1))) r)) := by
  let ea := superlevelBandLinearEquiv hg a r
  let eb := superlevelBandLinearEquiv hg b r
  let g := zSingularInclusion k
    (pyramidBand_subset f hg.strictMono.monotone (superlevelBandIdx_mono s hba)
      (le_rfl : Fin.last (m + 1) ≤ Fin.last (m + 1))) r
  have hsq : eb.toLinearMap.comp (superlevelHomologyMap f k r hba) = g.comp ea.toLinearMap := by
    rw [superlevelHomologyMap_def, superlevelBandLinearEquiv_toLinearMap,
      superlevelBandLinearEquiv_toLinearMap, zSingularInclusion_trans, zSingularInclusion_trans]
  have hmap : (bhSuperlevelKer f k r a b).map ea.toLinearMap = LinearMap.ker g := by
    rw [bhSuperlevelKer_of_ge f k r hba]
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_toLinearMap]
    refine ⟨?_, fun hy ↦ ⟨ea.symm y, ?_, ea.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      have h1 := LinearMap.congr_fun hsq x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1
      rw [← h1, hx, map_zero]
    · apply eb.injective
      have h1 := LinearMap.congr_fun hsq (ea.symm y)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ea.apply_symm_apply] at h1
      rw [h1, hy, map_zero]
  rw [← hmap]
  exact (LinearEquiv.finrank_map_eq ea _).symm

/-- Above and on the diagonal (`a ≤ b`), `bhTDim f k r a b` equals the `finrank` of the kernel of
the top-row sublevel pyramid inclusion from `(0, sublevelBandIdx s a)` to
`(0, sublevelBandIdx s b)`. -/
theorem bhTDim_eq_finrank_ker_pyramid_of_le {k : Type u} [DivisionRing k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hg : IsCriticalGrid k f s) (r : ℤ) {a b : ℝ} (hab : a ≤ b) :
    bhTDim f k r a b =
      Module.finrank k
        ↥(LinearMap.ker
          (zSingularInclusion k
            (pyramidBand_subset f hg.strictMono.monotone (le_rfl : (0 : Fin (m + 2)) ≤ 0)
              (sublevelBandIdx_mono s hab)) r)) := by
  rw [bhTDim_eq_finrank_bhSublevelKer_of_le f k r hab, finrank_bhSublevelKer_eq_pyramid hg r hab]

/-- Below and on the diagonal (`b ≤ a`), `bhTDim f k r a b` equals the `finrank` of the kernel of
the top-row superlevel pyramid inclusion from `(superlevelBandIdx s a, Fin.last (m + 1))` to
`(superlevelBandIdx s b, Fin.last (m + 1))`. -/
theorem bhTDim_eq_finrank_ker_pyramid_of_ge {k : Type u} [DivisionRing k]
    {X : Type u} [TopologicalSpace X] {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hg : IsCriticalGrid k f s) (r : ℤ) {a b : ℝ} (hba : b ≤ a) :
    bhTDim f k r a b =
      Module.finrank k
        ↥(LinearMap.ker
          (zSingularInclusion k
            (pyramidBand_subset f hg.strictMono.monotone (superlevelBandIdx_mono s hba)
              (le_rfl : Fin.last (m + 1) ≤ Fin.last (m + 1))) r)) := by
  rw [bhTDim_eq_finrank_bhSuperlevelKer_of_ge f k r hba,
    finrank_bhSuperlevelKer_eq_pyramid hg r hba]

end TopRowBridge

end Papers.arxiv_1904_02626

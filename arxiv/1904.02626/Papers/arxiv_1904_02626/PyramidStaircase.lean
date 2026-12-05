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

public import Papers.arxiv_1904_02626.StaircasePath
public import Papers.arxiv_1904_02626.TameGrid

/-!
# Pyramid Staircase Zigzag Representations and Grid Barcode Readouts

This module constructs the singular-homology zigzag representation `pyramidZigzagRep` along any
`StaircasePath`, instantiates the Mayer–Vietoris diamond flip `pyramidValleyDiamond` at each
staircase valley, defines the four grid-level CSKM barcode multisets on `botStaircase`, and proves
the homological dimension readout formulas on `topStaircase` (`arXiv:1904.02626v2`).

## Main declarations

* `zigzagBarcode_congr_dir`, `zigzagBarcode_mkZigzagRep_congr_dir`, `pyramidZigzagRep`,
  `isFinDim_pyramidZigzagRep`, `subsingleton_pyramidZigzagRep_zero`,
  `subsingleton_pyramidZigzagRep_last`, `pyramidValleyDiamond`: orientation casts, staircase
  zigzag representations, and Mayer–Vietoris diamond instantiation on pyramid valleys.
* `gridClosedBarcodes`, `gridOpenBarcodes`, `gridClosedOpenBarcodes`, `gridOpenClosedBarcodes`:
  bottom-staircase CSKM barcode multisets in $\mathbb{R} \times \mathbb{R}$.
* `finrank_sublevel_eq_topZigzagBarcode`, `finrank_bhSublevelImage_eq_topZigzagBarcode`,
  `finrank_superlevel_eq_topZigzagBarcode`, `finrank_bhSuperlevelImage_eq_topZigzagBarcode`,
  `bhFDim_eq_topZigzagBarcode`, `bhTDim_eq_topZigzagBarcode_of_le`,
  `bhTDim_eq_topZigzagBarcode_of_ge`: top-staircase barcode dimension readouts.

## Source correspondence

* `arXiv:1904.02626v2`, Subsections 2.1–2.2 (`main.tex`,
  lines 182–348): open-interval zigzag persistence barcodes, Mayer–Vietoris pyramid valleys, and
  homological dimension readouts on `topStaircase`.
-/

public noncomputable section

namespace Papers.arxiv_1904_02626

open CategoryTheory TauCeti
open scoped BigOperators

universe u

/-! ### 2. Direction casts, pyramid zigzag representations, and valley `ZigzagPeakDiamond` -/

/-- Canonical barcode `zigzagBarcode` is invariant under casting along `hdir : dir₁ = dir₂`. -/
theorem zigzagBarcode_congr_dir {k : Type u} [Field k] {L : ℕ}
    {dir₁ dir₂ : Fin L → Bool} (hdir : dir₁ = dir₂)
    (M : TauCeti.QuiverRep.{u, 0, 0, u} k (TauCeti.OrientedPathQuiver _ dir₁)) :
    zigzagBarcode dir₂ (hdir ▸ M) = zigzagBarcode dir₁ M := by subst hdir; rfl

/-- Two `mkZigzagRep` representations with identical vertex modules and single-step maps over
propositionally equal orientations `dir₁ = dir₂` have identical `zigzagBarcode`. -/
theorem zigzagBarcode_mkZigzagRep_congr_dir {k : Type u} [Field k] {L : ℕ}
    {dir₁ dir₂ : Fin L → Bool} (hdir : dir₁ = dir₂)
    (obj : Fin (L + 1) → ModuleCat.{u} k)
    (fwd₁ : ∀ i : Fin L, dir₁ i = true → (obj i.castSucc →ₗ[k] obj i.succ))
    (bwd₁ : ∀ i : Fin L, dir₁ i = false → (obj i.succ →ₗ[k] obj i.castSucc))
    (fwd₂ : ∀ i : Fin L, dir₂ i = true → (obj i.castSucc →ₗ[k] obj i.succ))
    (bwd₂ : ∀ i : Fin L, dir₂ i = false → (obj i.succ →ₗ[k] obj i.castSucc))
    (hfwd : ∀ (i : Fin L) (h₁ : dir₁ i = true) (h₂ : dir₂ i = true), fwd₁ i h₁ = fwd₂ i h₂)
    (hbwd : ∀ (i : Fin L) (h₁ : dir₁ i = false) (h₂ : dir₂ i = false), bwd₁ i h₁ = bwd₂ i h₂) :
    zigzagBarcode dir₁ (mkZigzagRep k dir₁ obj fwd₁ bwd₁) =
      zigzagBarcode dir₂ (mkZigzagRep k dir₂ obj fwd₂ bwd₂) := by
  subst hdir
  rw [show fwd₁ = fwd₂ from funext fun i ↦ funext fun h ↦ hfwd i h h,
    show bwd₁ = bwd₂ from funext fun i ↦ funext fun h ↦ hbwd i h h]

section PyramidZigzag

section ExplicitArgs

variable (k : Type u) [Field k] {X : Type u} [TopologicalSpace X]
  (f : X → ℝ) {m : ℕ} (s : Fin (m + 1) → ℝ) (hs : StrictMono s)
  (γ : StaircasePath m) (r : ℤ)

/-- The `ℤ`-graded zigzag quiver representation along a pyramid staircase path `γ : StaircasePath m`
for a strictly monotone grid `s : Fin (m + 1) → ℝ`, placing `zSingularHomology` of
`pyramidBand f s (γ.row v) (γ.col v)` at vertex `v` and `zSingularInclusion` on each step. -/
@[expose]
def pyramidZigzagRep :
    TauCeti.QuiverRep.{u, 0, 0, u} k (TauCeti.OrientedPathQuiver (2 * m + 2) γ.dir) :=
  mkZigzagRep k γ.dir
    (fun v ↦ zSingularHomology k ↥(pyramidBand f s (γ.row v) (γ.col v)) r)
    (fun e he ↦ zSingularInclusion k
      (pyramidBand_subset f hs.monotone (le_of_eq (γ.row_succ_of_dir_eq_true he))
        (γ.col_castSucc_le_succ e)) r)
    (fun e he ↦ zSingularInclusion k
      (pyramidBand_subset f hs.monotone (γ.row_castSucc_le_succ e)
        (le_of_eq (γ.col_succ_of_dir_eq_false he))) r)

/-- Unfolding characterization of `pyramidZigzagRep` via `mkZigzagRep`. -/
theorem pyramidZigzagRep_def :
    pyramidZigzagRep k f s hs γ r =
      mkZigzagRep k γ.dir
        (fun v ↦ zSingularHomology k ↥(pyramidBand f s (γ.row v) (γ.col v)) r)
        (fun e he ↦ zSingularInclusion k
          (pyramidBand_subset f hs.monotone (le_of_eq (γ.row_succ_of_dir_eq_true he))
            (γ.col_castSucc_le_succ e)) r)
        (fun e he ↦ zSingularInclusion k
          (pyramidBand_subset f hs.monotone (γ.row_castSucc_le_succ e)
            (le_of_eq (γ.col_succ_of_dir_eq_false he))) r) := rfl

/-- Evaluates `pyramidZigzagRep` at vertex `v : Fin (2 * m + 3)`. -/
theorem pyramidZigzagRep_obj (v : Fin (2 * m + 3)) :
    (pyramidZigzagRep k f s hs γ r).obj
        ((Paths.of (TauCeti.OrientedPathQuiver (2 * m + 2) γ.dir)).obj ⟨v⟩) =
      zSingularHomology k ↥(pyramidBand f s (γ.row v) (γ.col v)) r := rfl

/-- Evaluates `pyramidZigzagRep` on an East / forward arrow
`TauCeti.OrientedPathQuiver.forwardArrow e he`. -/
theorem pyramidZigzagRep_map_fwd (e : Fin (2 * m + 2)) (he : γ.dir e = true) :
    (pyramidZigzagRep k f s hs γ r).map
        ((Paths.of (TauCeti.OrientedPathQuiver (2 * m + 2) γ.dir)).map
          (TauCeti.OrientedPathQuiver.forwardArrow e he)) =
      ModuleCat.ofHom (zSingularInclusion k
        (pyramidBand_subset f hs.monotone (le_of_eq (γ.row_succ_of_dir_eq_true he))
          (γ.col_castSucc_le_succ e)) r) :=
  mkZigzagRep_map_fwd _ _ _ _ _ e he

/-- Evaluates `pyramidZigzagRep` on a North / backward arrow
`TauCeti.OrientedPathQuiver.backwardArrow e he`. -/
theorem pyramidZigzagRep_map_bwd (e : Fin (2 * m + 2)) (he : γ.dir e = false) :
    (pyramidZigzagRep k f s hs γ r).map
        ((Paths.of (TauCeti.OrientedPathQuiver (2 * m + 2) γ.dir)).map
          (TauCeti.OrientedPathQuiver.backwardArrow e he)) =
      ModuleCat.ofHom (zSingularInclusion k
        (pyramidBand_subset f hs.monotone (γ.row_castSucc_le_succ e)
          (le_of_eq (γ.col_succ_of_dir_eq_false he))) r) :=
  mkZigzagRep_map_bwd _ _ _ _ _ e he

/-- Along a forward segment `[u, v]` of `γ`, `zigzagFwdComp` on `pyramidZigzagRep` equals
`zSingularInclusion`. -/
theorem zigzagFwdComp_pyramidZigzagRep {u v : Fin (2 * m + 3)} (huv : u ≤ v)
    (hdir : ∀ e : Fin (2 * m + 2), u ≤ e.castSucc → e.succ ≤ v → γ.dir e = true)
    (hsub : pyramidBand f s (γ.row u) (γ.col u) ⊆ pyramidBand f s (γ.row v) (γ.col v)) :
    zigzagFwdComp (pyramidZigzagRep k f s hs γ r) u v huv hdir =
      zSingularInclusion k hsub r := by
  induction v using Fin.induction with
  | zero =>
    cases le_antisymm huv (Fin.zero_le u); rw [zigzagFwdComp_refl, zSingularInclusion_refl]; rfl
  | succ e ih =>
    by_cases hne : u = e.succ
    · subst hne; rw [zigzagFwdComp_refl, zSingularInclusion_refl]; rfl
    · have hue : u ≤ e.castSucc := by
        have : u.val ≠ e.val + 1 := fun hv ↦ hne (Fin.ext hv)
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at huv ⊢; omega
      have he : γ.dir e = true := hdir e hue le_rfl
      have hprev : ∀ j : Fin (2 * m + 2), u ≤ j.castSucc → j.succ ≤ e.castSucc → γ.dir j = true :=
        fun j hju hje ↦ hdir j hju (hje.trans (le_of_lt Fin.castSucc_lt_succ))
      have hsub_p := pyramidBand_subset f hs.monotone
        (le_of_eq (γ.row_eq_of_fwd_segment hue hprev).symm) (γ.col_mono hue)
      have hmap := congrArg ModuleCat.Hom.hom (pyramidZigzagRep_map_fwd k f s hs γ r e he)
      exact (zigzagFwdComp_succ _ huv hue he hdir hprev).trans <|
        (congrArg₂ LinearMap.comp hmap (ih hue hprev hsub_p)).trans
          (zSingularInclusion_trans k hsub_p _ r)

/-- Along a backward segment `[v, w]` of `γ`, `zigzagBwdComp` on `pyramidZigzagRep` equals
`zSingularInclusion`. -/
theorem zigzagBwdComp_pyramidZigzagRep {v w : Fin (2 * m + 3)} (hvw : v ≤ w)
    (hdir : ∀ e : Fin (2 * m + 2), v ≤ e.castSucc → e.succ ≤ w → γ.dir e = false)
    (hsub : pyramidBand f s (γ.row w) (γ.col w) ⊆ pyramidBand f s (γ.row v) (γ.col v)) :
    zigzagBwdComp (pyramidZigzagRep k f s hs γ r) v w hvw hdir =
      zSingularInclusion k hsub r := by
  induction w using Fin.induction with
  | zero =>
    cases le_antisymm hvw (Fin.zero_le v); rw [zigzagBwdComp_refl, zSingularInclusion_refl]; rfl
  | succ e ih =>
    by_cases hne : v = e.succ
    · subst hne; rw [zigzagBwdComp_refl, zSingularInclusion_refl]; rfl
    · have hve : v ≤ e.castSucc := by
        have : v.val ≠ e.val + 1 := fun hv ↦ hne (Fin.ext hv)
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hvw ⊢; omega
      have he : γ.dir e = false := hdir e hve le_rfl
      have hprev : ∀ j : Fin (2 * m + 2), v ≤ j.castSucc → j.succ ≤ e.castSucc → γ.dir j = false :=
        fun j hjv hje ↦ hdir j hjv (hje.trans (le_of_lt Fin.castSucc_lt_succ))
      have hsub_p := pyramidBand_subset f hs.monotone
        (γ.row_mono hve) (le_of_eq (γ.col_eq_of_bwd_segment hve hprev).symm)
      have hmap := congrArg ModuleCat.Hom.hom (pyramidZigzagRep_map_bwd k f s hs γ r e he)
      exact (zigzagBwdComp_succ _ hvw hve he hdir hprev).trans <|
        (congrArg₂ LinearMap.comp (ih hve hprev hsub_p) hmap).trans
          (zSingularInclusion_trans k _ hsub_p r)

end ExplicitArgs

variable {k : Type u} [Field k] {X : Type u} [TopologicalSpace X]
  {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ}

/-- Under `IsCriticalGrid k f s`, `pyramidZigzagRep` is pointwise finite-dimensional. -/
theorem isFinDim_pyramidZigzagRep (hg : IsCriticalGrid k f s) (γ : StaircasePath m) (r : ℤ) :
    TauCeti.IsFinDim k (TauCeti.OrientedPathQuiver (2 * m + 2) γ.dir)
      (pyramidZigzagRep k f s hg.strictMono γ r) := by
  rw [TauCeti.isFinDim_iff]; rintro ⟨v⟩
  exact hg.moduleFinite_band (γ.row v) (γ.col v) (γ.row_le_col v) r

/-- Under `IsCriticalGrid k f s`, vertex `0` of `pyramidZigzagRep` is a subsingleton. -/
theorem subsingleton_pyramidZigzagRep_zero (hg : IsCriticalGrid k f s)
    (γ : StaircasePath m) (r : ℤ) :
    Subsingleton ((pyramidZigzagRep k f s hg.strictMono γ r).obj
      ((Paths.of (TauCeti.OrientedPathQuiver (2 * m + 2) γ.dir)).obj ⟨0⟩)) := by
  rw [pyramidZigzagRep_obj]
  have : IsEmpty ↥(pyramidBand f s (γ.row 0) (γ.col 0)) := by
    rw [γ.row_zero, γ.col_zero]
    exact Set.isEmpty_coe_sort.mpr (pyramidBand_zero_zero_of_lower hg.lower_bound)
  exact subsingleton_zSingularHomology_of_isEmpty k _ r

/-- Under `IsCriticalGrid k f s`, vertex `Fin.last (2 * m + 2)` of `pyramidZigzagRep` is a
subsingleton. -/
theorem subsingleton_pyramidZigzagRep_last (hg : IsCriticalGrid k f s)
    (γ : StaircasePath m) (r : ℤ) :
    Subsingleton ((pyramidZigzagRep k f s hg.strictMono γ r).obj
      ((Paths.of (TauCeti.OrientedPathQuiver (2 * m + 2) γ.dir)).obj ⟨Fin.last (2 * m + 2)⟩)) := by
  rw [pyramidZigzagRep_obj]
  have : IsEmpty ↥(pyramidBand f s (γ.row (Fin.last (2 * m + 2)))
      (γ.col (Fin.last (2 * m + 2)))) := by
    rw [γ.row_last, γ.col_last]
    exact Set.isEmpty_coe_sort.mpr (pyramidBand_last_last_of_upper hg.upper_bound)
  exact subsingleton_zSingularHomology_of_isEmpty k _ r

/-- Every bar `(p, q)` in `zigzagBarcode` of `pyramidZigzagRep` under `IsCriticalGrid` satisfies
`0 < p`, `p ≤ q`, and `q < Fin.last (2 * m + 2)`. -/
theorem mem_zigzagBarcode_pyramidZigzagRep_bounds (hg : IsCriticalGrid k f s)
    (γ : StaircasePath m) (r : ℤ) {pq : Fin (2 * m + 3) × Fin (2 * m + 3)}
    (hpq : pq ∈ zigzagBarcode γ.dir (pyramidZigzagRep k f s hg.strictMono γ r)) :
    0 < pq.1 ∧ pq.1 ≤ pq.2 ∧ pq.2 < Fin.last (2 * m + 2) := by
  obtain ⟨B⟩ := exists_zigzagIntervalBasis (isFinDim_pyramidZigzagRep hg γ r)
  rw [← B.toMultiset_eq_zigzagBarcode, B.toMultiset_def, Multiset.mem_map] at hpq
  rcases hpq with ⟨b, _, rfl⟩
  have h0 := subsingleton_pyramidZigzagRep_zero hg γ r
  have hlast := subsingleton_pyramidZigzagRep_last hg γ r
  have hf0 := B.finrank_obj 0; rw [Module.finrank_zero_of_subsingleton] at hf0
  have hfl := B.finrank_obj (Fin.last (2 * m + 2)); rw [Module.finrank_zero_of_subsingleton] at hfl
  have hb_mem : (B.leftEnd b, B.rightEnd b) ∈ B.toMultiset := by
    rw [B.toMultiset_def, Multiset.mem_map]; exact ⟨b, Finset.mem_univ b, rfl⟩
  refine ⟨lt_of_le_of_ne (Fin.zero_le _) fun hEq ↦ ?_, B.end_le b,
    lt_of_le_of_ne (Fin.le_last _) fun hEq ↦ ?_⟩
  · have hm : (B.leftEnd b, B.rightEnd b) ∈
        B.toMultiset.filter (fun pq ↦ pq.1 ≤ 0 ∧ 0 ≤ pq.2) :=
      Multiset.mem_filter.mpr ⟨hb_mem, le_of_eq hEq.symm, Fin.zero_le _⟩
    rw [Multiset.card_eq_zero.mp hf0.symm] at hm
    exact Multiset.notMem_zero _ hm
  · have hm : (B.leftEnd b, B.rightEnd b) ∈ B.toMultiset.filter
        (fun pq ↦ pq.1 ≤ Fin.last (2 * m + 2) ∧ Fin.last (2 * m + 2) ≤ pq.2) :=
      Multiset.mem_filter.mpr ⟨hb_mem, Fin.le_last _, le_of_eq hEq.symm⟩
    rw [Multiset.card_eq_zero.mp hfl.symm] at hm
    exact Multiset.notMem_zero _ hm

private def bandSetCongrEquiv {i₁ j₁ i₂ j₂ : Fin (m + 2)}
    (hi : i₁ = i₂) (hj : j₁ = j₂) (r : ℤ) :
    (zSingularHomology k ↥(pyramidBand f s i₁ j₁) r : Type u) ≃ₗ[k]
      (zSingularHomology k ↥(pyramidBand f s i₂ j₂) r : Type u) :=
  zSingularLinearEquivOfHomeomorph k (Homeomorph.setCongr (by rw [hi, hj])) r

private lemma bandSetCongrEquiv_inclusion {i₁ j₁ i₂ j₂ i₁' j₁' i₂' j₂' : Fin (m + 2)}
    (hi₁ : i₁ = i₁') (hj₁ : j₁ = j₁') (hi₂ : i₂ = i₂') (hj₂ : j₂ = j₂')
    (h₁ : pyramidBand f s i₁ j₁ ⊆ pyramidBand f s i₂ j₂)
    (h₂ : pyramidBand f s i₁' j₁' ⊆ pyramidBand f s i₂' j₂') (r : ℤ)
    (x : zSingularHomology k ↥(pyramidBand f s i₁ j₁) r) :
    bandSetCongrEquiv (k := k) (f := f) (s := s) hi₂ hj₂ r (zSingularInclusion k h₁ r x) =
      zSingularInclusion k h₂ r (bandSetCongrEquiv hi₁ hj₁ r x) := by
  rw [bandSetCongrEquiv, bandSetCongrEquiv, zSingularLinearEquivOfHomeomorph_apply,
    zSingularLinearEquivOfHomeomorph_apply, zSingularInclusion_def, zSingularInclusion_def,
    ← zSingularLinearMap_comp_apply, ← zSingularLinearMap_comp_apply]
  exact DFunLike.congr_fun (congrArg (fun g ↦ zSingularLinearMap k g r) (by ext y; rfl)) x

private lemma mvDiamondExact_pyramid_congr (hf : Continuous f) (hs : StrictMono s)
    {i j : Fin (m + 1)} (hij : i < j)
    {iA jA iU jU iV jV iU₁ jU₁ iV₁ jV₁ iW jW : Fin (m + 2)}
    (hiA : iA = i.succ) (hjA : jA = j.castSucc)
    (hiU : iU = i.castSucc) (hjU : jU = j.castSucc)
    (hiV : iV = i.succ) (hjV : jV = j.succ)
    (hiU₁ : iU₁ = iU) (hjU₁ : jU₁ = jU) (hiV₁ : iV₁ = iV) (hjV₁ : jV₁ = jV)
    (hiW : iW = i.castSucc) (hjW : jW = j.succ)
    (hAU : pyramidBand f s iA jA ⊆ pyramidBand f s iU jU)
    (hAV : pyramidBand f s iA jA ⊆ pyramidBand f s iV jV)
    (hU₁W : pyramidBand f s iU₁ jU₁ ⊆ pyramidBand f s iW jW)
    (hV₁W : pyramidBand f s iV₁ jV₁ ⊆ pyramidBand f s iW jW) (r : ℤ)
    {gAU : zSingularHomology k ↥(pyramidBand f s iA jA) r →ₗ[k]
      zSingularHomology k ↥(pyramidBand f s iU jU) r}
    {gAV : zSingularHomology k ↥(pyramidBand f s iA jA) r →ₗ[k]
      zSingularHomology k ↥(pyramidBand f s iV jV) r}
    {gU₁W : zSingularHomology k ↥(pyramidBand f s iU₁ jU₁) r →ₗ[k]
      zSingularHomology k ↥(pyramidBand f s iW jW) r}
    {gV₁W : zSingularHomology k ↥(pyramidBand f s iV₁ jV₁) r →ₗ[k]
      zSingularHomology k ↥(pyramidBand f s iW jW) r}
    {gAU' : zSingularHomology k ↥(pyramidBand f s iA jA) (r - 1) →ₗ[k]
      zSingularHomology k ↥(pyramidBand f s iU jU) (r - 1)}
    {gAV' : zSingularHomology k ↥(pyramidBand f s iA jA) (r - 1) →ₗ[k]
      zSingularHomology k ↥(pyramidBand f s iV jV) (r - 1)}
    (hgAU : gAU = zSingularInclusion k hAU r) (hgAV : gAV = zSingularInclusion k hAV r)
    (hgU₁W : gU₁W = zSingularInclusion k hU₁W r) (hgV₁W : gV₁W = zSingularInclusion k hV₁W r)
    (hgAU' : gAU' = zSingularInclusion k hAU (r - 1))
    (hgAV' : gAV' = zSingularInclusion k hAV (r - 1)) :
    MVDiamondExact k gAU gAV
      (gU₁W.comp (bandSetCongrEquiv (k := k) (f := f) (s := s) hiU₁ hjU₁ r).symm.toLinearMap)
      (gV₁W.comp (bandSetCongrEquiv (k := k) (f := f) (s := s) hiV₁ hjV₁ r).symm.toLinearMap)
      ((bandSetCongrEquiv (k := k) (f := f) (s := s) hiA.symm hjA.symm (r - 1)).toLinearMap.comp
        ((pyramidDiamondDelta k hf hs hij r).comp
          (bandSetCongrEquiv (k := k) (f := f) (s := s) hiW hjW r).toLinearMap))
      gAU' gAV' := by
  subst hgAU hgAV hgU₁W hgV₁W hgAU' hgAV' hiU₁ hjU₁ hiV₁ hjV₁ hiA hjA hiU hjU hiV hjV hiW hjW
  have hrefl : ∀ (a b : Fin (m + 2)),
      Homeomorph.setCongr (rfl : pyramidBand f s a b = _) = Homeomorph.refl _ :=
    fun _ _ ↦ by ext y; rfl
  have hId : ∀ (a b : Fin (m + 2)) (q : ℤ),
      (bandSetCongrEquiv (k := k) (f := f) (s := s) (rfl : a = a) (rfl : b = b) q).toLinearMap =
        LinearMap.id := fun a b q ↦ by
    rw [bandSetCongrEquiv, hrefl, zSingularLinearEquivOfHomeomorph_toLinearMap]
    exact zSingularLinearMap_id k q
  have hSymmId : ∀ (a b : Fin (m + 2)) (q : ℤ),
      (bandSetCongrEquiv (k := k) (f := f) (s := s) (rfl : a = a) (rfl : b = b)
        q).symm.toLinearMap = LinearMap.id := fun a b q ↦ by
    rw [bandSetCongrEquiv, zSingularLinearEquivOfHomeomorph_symm, hrefl,
      zSingularLinearEquivOfHomeomorph_toLinearMap]
    exact zSingularLinearMap_id k q
  rw [hSymmId, hSymmId, hId, hId, LinearMap.comp_id, LinearMap.comp_id, LinearMap.comp_id,
    LinearMap.id_comp]
  exact
    { eq_iff_exists := pyramidDiamond_eq_iff_exists_inter k hf hs hij r
      ker_delta_eq_sup_range := pyramidDiamond_ker_delta_eq_sup_range k hf hs hij r
      range_delta_eq_inf_ker := pyramidDiamond_range_delta_eq_inf_ker k hf hs hij r }

/-- Instantiates `ZigzagPeakDiamond` on a valley `idx : Fin (2 * m + 1)` of a pyramid staircase
path `γ` (`γ.dir idx.castSucc = false`, `γ.dir idx.succ = true`) under `hf : Continuous f` and
`hg : IsCriticalGrid k f s`. -/
def pyramidValleyDiamond (hf : Continuous f) (hg : IsCriticalGrid k f s)
    (γ : StaircasePath m) (idx : Fin (2 * m + 1))
    (hL : γ.dir idx.castSucc = false) (hR : γ.dir idx.succ = true) :
    ZigzagPeakDiamond k (γ.flipValley idx hL hR).dir idx where
  dir_left := by rw [StaircasePath.flipValley_dir, zigzagFlipDir_self_castSucc, hL]; rfl
  dir_right := by rw [StaircasePath.flipValley_dir, zigzagFlipDir_self_succ, hR]; rfl
  peakRep r := pyramidZigzagRep k f s hg.strictMono (γ.flipValley idx hL hR) r
  valleyRep r :=
    mkZigzagRep k (zigzagFlipDir (γ.flipValley idx hL hR).dir idx)
      (fun v ↦ zSingularHomology k ↥(pyramidBand f s (γ.row v) (γ.col v)) r)
      (fun e he ↦
        have he' := (congrFun (γ.zigzagFlipDir_flipValley_dir idx hL hR) e).symm.trans he
        zSingularInclusion k
          (pyramidBand_subset f hg.strictMono.monotone (le_of_eq (γ.row_succ_of_dir_eq_true he'))
            (γ.col_castSucc_le_succ e)) r)
      (fun e he ↦
        have he' := (congrFun (γ.zigzagFlipDir_flipValley_dir idx hL hR) e).symm.trans he
        zSingularInclusion k
          (pyramidBand_subset f hg.strictMono.monotone (γ.row_castSucc_le_succ e)
            (le_of_eq (γ.col_succ_of_dir_eq_false he'))) r)
  finDim_peak r := isFinDim_pyramidZigzagRep hg (γ.flipValley idx hL hR) r
  finDim_valley r := by
    rw [TauCeti.isFinDim_iff]; rintro ⟨v⟩
    exact hg.moduleFinite_band (γ.row v) (γ.col v) (γ.row_le_col v) r
  vertexEquiv r w hw :=
    bandSetCongrEquiv (γ.flipValley_row_of_ne idx hL hR hw) (γ.flipValley_col_of_ne idx hL hR hw) r
  map_fwd_outer r e _ _ hi h1' h2' x := by
    have h1 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (pyramidZigzagRep_map_fwd k f s hg.strictMono (γ.flipValley idx hL hR) r e hi)) x
    exact (congrArg (bandSetCongrEquiv (γ.flipValley_row_of_ne idx hL hR h2')
      (γ.flipValley_col_of_ne idx hL hR h2') r) h1).trans
      ((bandSetCongrEquiv_inclusion _ _ _ _ _ _ r x).trans
        (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (mkZigzagRep_map_fwd k _ _ _ _ e _))
          (bandSetCongrEquiv (γ.flipValley_row_of_ne idx hL hR h1')
            (γ.flipValley_col_of_ne idx hL hR h1') r x)).symm)
  map_bwd_outer r e _ _ hi h1' h2' x := by
    have h1 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (pyramidZigzagRep_map_bwd k f s hg.strictMono (γ.flipValley idx hL hR) r e hi)) x
    exact (congrArg (bandSetCongrEquiv (γ.flipValley_row_of_ne idx hL hR h1')
      (γ.flipValley_col_of_ne idx hL hR h1') r) h1).trans
      ((bandSetCongrEquiv_inclusion _ _ _ _ _ _ r x).trans
        (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (mkZigzagRep_map_bwd k _ _ _ _ e _))
          (bandSetCongrEquiv (γ.flipValley_row_of_ne idx hL hR h2')
            (γ.flipValley_col_of_ne idx hL hR h2') r x)).symm)
  delta r :=
    have hiA : γ.row idx.castSucc.succ = (γ.valleyRow idx hL).succ :=
      Fin.ext (γ.row_succ_val_of_dir_eq_false hL)
    have hjA : γ.col idx.castSucc.succ = (γ.valleyCol idx hR).castSucc :=
      γ.col_succ_of_dir_eq_false hL
    have hiW : (γ.flipValley idx hL hR).row idx.castSucc.succ = (γ.valleyRow idx hL).castSucc :=
      γ.flipValley_row_apex idx hL hR
    have hjW : (γ.flipValley idx hL hR).col idx.castSucc.succ = (γ.valleyCol idx hR).succ := by
      rw [γ.flipValley_col_apex idx hL hR]; apply Fin.ext
      have hcR := γ.col_succ_val_of_dir_eq_true hR
      have hcL := congrArg Fin.val (γ.col_succ_of_dir_eq_false hL)
      change (γ.col idx.succ.succ).val = (γ.col idx.castSucc.castSucc).val + 1
      change (γ.col idx.succ.succ).val = (γ.col idx.castSucc.succ).val + 1 at hcR; omega
    (bandSetCongrEquiv hiA.symm hjA.symm (r - 1)).toLinearMap.comp
      ((pyramidDiamondDelta k hf hg.strictMono (γ.valleyRow_lt_valleyCol idx hL hR) r).comp
        (bandSetCongrEquiv hiW hjW r).toLinearMap)
  diamondExact r := by
    have hneL : idx.castSucc.castSucc ≠ ZigzagPeakDiamond.apex idx :=
      ZigzagPeakDiamond.leftNb_ne_apex
    have hneR : idx.succ.succ ≠ ZigzagPeakDiamond.apex idx :=
      ZigzagPeakDiamond.rightNb_ne_apex
    have hiA : γ.row idx.castSucc.succ = (γ.valleyRow idx hL).succ :=
      Fin.ext (γ.row_succ_val_of_dir_eq_false hL)
    have hjV : γ.col idx.succ.succ = (γ.valleyCol idx hR).succ := by
      apply Fin.ext
      have hcR := γ.col_succ_val_of_dir_eq_true hR
      have hcL := congrArg Fin.val (γ.col_succ_of_dir_eq_false hL)
      change (γ.col idx.succ.succ).val = (γ.col idx.castSucc.castSucc).val + 1
      change (γ.col idx.succ.succ).val = (γ.col idx.castSucc.succ).val + 1 at hcR; omega
    exact mvDiamondExact_pyramid_congr hf hg.strictMono (γ.valleyRow_lt_valleyCol idx hL hR)
      hiA (γ.col_succ_of_dir_eq_false hL) rfl rfl ((γ.row_succ_of_dir_eq_true hR).trans hiA) hjV
      (γ.flipValley_row_of_ne idx hL hR hneL) (γ.flipValley_col_of_ne idx hL hR hneL)
      (γ.flipValley_row_of_ne idx hL hR hneR) (γ.flipValley_col_of_ne idx hL hR hneR)
      (γ.flipValley_row_apex idx hL hR) ((γ.flipValley_col_apex idx hL hR).trans hjV)
      _ _ _ _ r
      (congrArg ModuleCat.Hom.hom (mkZigzagRep_map_bwd k _ _ _ _ idx.castSucc _))
      (congrArg ModuleCat.Hom.hom (mkZigzagRep_map_fwd k _ _ _ _ idx.succ _))
      (congrArg ModuleCat.Hom.hom
        (pyramidZigzagRep_map_fwd k f s hg.strictMono (γ.flipValley idx hL hR) r idx.castSucc _))
      (congrArg ModuleCat.Hom.hom
        (pyramidZigzagRep_map_bwd k f s hg.strictMono (γ.flipValley idx hL hR) r idx.succ _))
      (congrArg ModuleCat.Hom.hom (mkZigzagRep_map_bwd k _ _ _ _ idx.castSucc _))
      (congrArg ModuleCat.Hom.hom (mkZigzagRep_map_fwd k _ _ _ _ idx.succ _))

@[simp]
theorem pyramidValleyDiamond_peakRep (hf : Continuous f) (hg : IsCriticalGrid k f s)
    (γ : StaircasePath m) (idx : Fin (2 * m + 1))
    (hL : γ.dir idx.castSucc = false) (hR : γ.dir idx.succ = true) (r : ℤ) :
    (pyramidValleyDiamond hf hg γ idx hL hR).peakRep r =
      pyramidZigzagRep k f s hg.strictMono (γ.flipValley idx hL hR) r := by rfl

/-- The valley representation of `pyramidValleyDiamond` has the exact same canonical `zigzagBarcode`
as `pyramidZigzagRep k f s hg.strictMono γ r`. -/
theorem zigzagBarcode_pyramidValleyDiamond_valleyRep (hf : Continuous f)
    (hg : IsCriticalGrid k f s) (γ : StaircasePath m) (idx : Fin (2 * m + 1))
    (hL : γ.dir idx.castSucc = false) (hR : γ.dir idx.succ = true) (r : ℤ) :
    zigzagBarcode (zigzagFlipDir (γ.flipValley idx hL hR).dir idx)
        ((pyramidValleyDiamond hf hg γ idx hL hR).valleyRep r) =
      zigzagBarcode γ.dir (pyramidZigzagRep k f s hg.strictMono γ r) :=
  zigzagBarcode_mkZigzagRep_congr_dir (γ.zigzagFlipDir_flipValley_dir idx hL hR) _ _ _ _ _
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

end PyramidZigzag

/-! ### 3. Grid-level CSKM barcode multisets (`botStaircase`) and `topStaircase` readouts -/

section GridBarcodes

private def gridMappedMultiset {m : ℕ} (s : Fin (m + 1) → ℝ)
    (B : Multiset (Fin (2 * m + 3) × Fin (2 * m + 3)))
    (P : Fin (m + 1) × Fin (m + 1) → Prop) [DecidablePred P]
    (emb : Fin (m + 1) × Fin (m + 1) → Fin (2 * m + 3) × Fin (2 * m + 3)) :
    Multiset (ℝ × ℝ) :=
  ∑ ij ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter P,
    Multiset.replicate (B.count (emb ij)) (s ij.1, s ij.2)

private lemma count_gridMappedMultiset {m : ℕ} (s : Fin (m + 1) → ℝ)
    (B : Multiset (Fin (2 * m + 3) × Fin (2 * m + 3)))
    (P : Fin (m + 1) × Fin (m + 1) → Prop) [DecidablePred P]
    (emb : Fin (m + 1) × Fin (m + 1) → Fin (2 * m + 3) × Fin (2 * m + 3)) (x y : ℝ) :
    (gridMappedMultiset s B P emb).count (x, y) =
      ∑ ij ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter P,
        if s ij.1 = x ∧ s ij.2 = y then B.count (emb ij) else 0 := by
  classical
  rw [gridMappedMultiset, Multiset.count_sum']
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [Multiset.count_replicate]; simp only [Prod.ext_iff]

private lemma count_gridMappedMultiset_grid {m : ℕ} {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    (B : Multiset (Fin (2 * m + 3) × Fin (2 * m + 3)))
    (P : Fin (m + 1) × Fin (m + 1) → Prop) [DecidablePred P]
    (emb : Fin (m + 1) × Fin (m + 1) → Fin (2 * m + 3) × Fin (2 * m + 3))
    (i j : Fin (m + 1)) :
    (gridMappedMultiset s B P emb).count (s i, s j) =
      if P (i, j) then B.count (emb (i, j)) else 0 := by
  rw [count_gridMappedMultiset s B P emb (s i) (s j)]
  have heq : ∀ ij : Fin (m + 1) × Fin (m + 1),
      (s ij.1 = s i ∧ s ij.2 = s j) ↔ ij = (i, j) := fun ij ↦ by
    rw [hs.injective.eq_iff, hs.injective.eq_iff, Prod.ext_iff]
  simp only [heq]
  by_cases hP : P (i, j)
  · have hmem : (i, j) ∈
        (Finset.univ ×ˢ Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter P :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hP⟩
    rw [ite_eq_left hP, Finset.sum_ite_eq' _ (i, j), ite_eq_left hmem]
  · have hnot : (i, j) ∉
        (Finset.univ ×ˢ Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter P :=
      fun hm ↦ hP (Finset.mem_filter.mp hm).2
    rw [ite_eq_right hP, Finset.sum_ite_eq' _ (i, j), ite_eq_right hnot]

private lemma card_filter_replicate {α : Type*} (n : ℕ) (a : α)
    (Q : α → Prop) [DecidablePred Q] :
    ((Multiset.replicate n a).filter Q).card = if Q a then n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Multiset.replicate_succ, Multiset.filter_cons]
    by_cases hQ : Q a <;> simp [hQ, ih]

private lemma card_filter_gridMappedMultiset {m : ℕ} (s : Fin (m + 1) → ℝ)
    (B : Multiset (Fin (2 * m + 3) × Fin (2 * m + 3)))
    (P : Fin (m + 1) × Fin (m + 1) → Prop) [DecidablePred P]
    (emb : Fin (m + 1) × Fin (m + 1) → Fin (2 * m + 3) × Fin (2 * m + 3))
    (Q : ℝ × ℝ → Prop) [DecidablePred Q] :
    ((gridMappedMultiset s B P emb).filter Q).card =
      ∑ ij ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
          (fun ij ↦ P ij ∧ Q (s ij.1, s ij.2)),
        B.count (emb ij) := by
  have hfs : ∀ S : Finset (Fin (m + 1) × Fin (m + 1)),
      (∑ ij ∈ S, Multiset.replicate (B.count (emb ij)) (s ij.1, s ij.2)).filter Q =
        ∑ ij ∈ S, (Multiset.replicate (B.count (emb ij)) (s ij.1, s ij.2)).filter Q := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih => rw [Finset.sum_insert ha, Multiset.filter_add, ih, Finset.sum_insert ha]
  rw [gridMappedMultiset, hfs, Multiset.card_sum]
  have hsum := Finset.sum_congr (s₁ := (Finset.univ ×ˢ Finset.univ).filter P) rfl
    fun ij _ ↦ card_filter_replicate (B.count (emb ij)) (s ij.1, s ij.2) Q
  rw [hsum, ← Finset.sum_filter, Finset.filter_filter]

variable (k : Type u) [Field k] {X : Type u} [TopologicalSpace X]
  (f : X → ℝ) {m : ℕ} (s : Fin (m + 1) → ℝ) (hs : StrictMono s) (r : ℤ)

/-- Multiset of closed degree-`r` CSKM barcodes on `botStaircase m`, mapping `(2i + 1, 2j + 1)`
(`i ≤ j` in `Fin (m + 1)`) to `(s i, s j)`. -/
def gridClosedBarcodes : Multiset (ℝ × ℝ) :=
  gridMappedMultiset s
    (zigzagBarcode (botStaircase m).dir (pyramidZigzagRep k f s hs (botStaircase m) r))
    (fun ij ↦ ij.1 ≤ ij.2) (fun ij ↦ (⟨2 * ij.1.val + 1, by omega⟩, ⟨2 * ij.2.val + 1, by omega⟩))

/-- Unfolding identity for `gridClosedBarcodes`. -/
theorem gridClosedBarcodes_def :
    gridClosedBarcodes k f s hs r =
      ∑ ij ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
          (fun ij ↦ ij.1 ≤ ij.2),
        Multiset.replicate ((zigzagBarcode (botStaircase m).dir
          (pyramidZigzagRep k f s hs (botStaircase m) r)).count
            (⟨2 * ij.1.val + 1, by omega⟩, ⟨2 * ij.2.val + 1, by omega⟩)) (s ij.1, s ij.2) := by rfl

/-- Multiplicity of `(x, y) : ℝ × ℝ` in `gridClosedBarcodes`. -/
theorem count_gridClosedBarcodes (x y : ℝ) :
    (gridClosedBarcodes k f s hs r).count (x, y) =
      ∑ ij ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
          (fun ij ↦ ij.1 ≤ ij.2),
        if s ij.1 = x ∧ s ij.2 = y then (zigzagBarcode (botStaircase m).dir
          (pyramidZigzagRep k f s hs (botStaircase m) r)).count
            (⟨2 * ij.1.val + 1, by omega⟩, ⟨2 * ij.2.val + 1, by omega⟩) else 0 :=
  count_gridMappedMultiset s _ _ _ x y

@[simp] theorem count_gridClosedBarcodes_grid (i j : Fin (m + 1)) :
    (gridClosedBarcodes k f s hs r).count (s i, s j) =
      if i ≤ j then (zigzagBarcode (botStaircase m).dir
        (pyramidZigzagRep k f s hs (botStaircase m) r)).count
          (⟨2 * i.val + 1, by omega⟩, ⟨2 * j.val + 1, by omega⟩) else 0 :=
  count_gridMappedMultiset_grid hs _ _ _ i j

/-- Cardinality of `(gridClosedBarcodes k f s hs r).filter Q`. -/
theorem card_filter_gridClosedBarcodes (Q : ℝ × ℝ → Prop) [DecidablePred Q] :
    ((gridClosedBarcodes k f s hs r).filter Q).card =
      ∑ ij ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
          (fun ij ↦ ij.1 ≤ ij.2 ∧ Q (s ij.1, s ij.2)),
        (zigzagBarcode (botStaircase m).dir (pyramidZigzagRep k f s hs (botStaircase m) r)).count
          (⟨2 * ij.1.val + 1, by omega⟩, ⟨2 * ij.2.val + 1, by omega⟩) :=
  card_filter_gridMappedMultiset s _ _ _ Q

/-- Multiset of open degree-`r` CSKM barcodes on `botStaircase m`, mapping `(2i + 2, 2j)`
(`i < j` in `Fin (m + 1)`) to `(s i, s j)`. -/
def gridOpenBarcodes : Multiset (ℝ × ℝ) :=
  gridMappedMultiset s
    (zigzagBarcode (botStaircase m).dir (pyramidZigzagRep k f s hs (botStaircase m) r))
    (fun ij ↦ ij.1 < ij.2) (fun ij ↦ (⟨2 * ij.1.val + 2, by omega⟩, ⟨2 * ij.2.val, by omega⟩))

/-- Unfolding identity for `gridOpenBarcodes`. -/
theorem gridOpenBarcodes_def :
    gridOpenBarcodes k f s hs r =
      ∑ ij ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
          (fun ij ↦ ij.1 < ij.2),
        Multiset.replicate ((zigzagBarcode (botStaircase m).dir
          (pyramidZigzagRep k f s hs (botStaircase m) r)).count
            (⟨2 * ij.1.val + 2, by omega⟩, ⟨2 * ij.2.val, by omega⟩)) (s ij.1, s ij.2) := by rfl

/-- Multiplicity of `(x, y) : ℝ × ℝ` in `gridOpenBarcodes`. -/
theorem count_gridOpenBarcodes (x y : ℝ) :
    (gridOpenBarcodes k f s hs r).count (x, y) =
      ∑ ij ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
          (fun ij ↦ ij.1 < ij.2),
        if s ij.1 = x ∧ s ij.2 = y then (zigzagBarcode (botStaircase m).dir
          (pyramidZigzagRep k f s hs (botStaircase m) r)).count
            (⟨2 * ij.1.val + 2, by omega⟩, ⟨2 * ij.2.val, by omega⟩) else 0 :=
  count_gridMappedMultiset s _ _ _ x y

@[simp] theorem count_gridOpenBarcodes_grid (i j : Fin (m + 1)) :
    (gridOpenBarcodes k f s hs r).count (s i, s j) =
      if i < j then (zigzagBarcode (botStaircase m).dir
        (pyramidZigzagRep k f s hs (botStaircase m) r)).count
          (⟨2 * i.val + 2, by omega⟩, ⟨2 * j.val, by omega⟩) else 0 :=
  count_gridMappedMultiset_grid hs _ _ _ i j

/-- Cardinality of `(gridOpenBarcodes k f s hs r).filter Q`. -/
theorem card_filter_gridOpenBarcodes (Q : ℝ × ℝ → Prop) [DecidablePred Q] :
    ((gridOpenBarcodes k f s hs r).filter Q).card =
      ∑ ij ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
          (fun ij ↦ ij.1 < ij.2 ∧ Q (s ij.1, s ij.2)),
        (zigzagBarcode (botStaircase m).dir (pyramidZigzagRep k f s hs (botStaircase m) r)).count
          (⟨2 * ij.1.val + 2, by omega⟩, ⟨2 * ij.2.val, by omega⟩) :=
  card_filter_gridMappedMultiset s _ _ _ Q

/-- Multiset of closed-open degree-`r` CSKM barcodes on `botStaircase m`, mapping `(2i + 1, 2j)`
(`i < j` in `Fin (m + 1)`) to `(s i, s j)`. -/
def gridClosedOpenBarcodes : Multiset (ℝ × ℝ) :=
  gridMappedMultiset s
    (zigzagBarcode (botStaircase m).dir (pyramidZigzagRep k f s hs (botStaircase m) r))
    (fun ij ↦ ij.1 < ij.2) (fun ij ↦ (⟨2 * ij.1.val + 1, by omega⟩, ⟨2 * ij.2.val, by omega⟩))

/-- Unfolding identity for `gridClosedOpenBarcodes`. -/
theorem gridClosedOpenBarcodes_def :
    gridClosedOpenBarcodes k f s hs r =
      ∑ ij ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
          (fun ij ↦ ij.1 < ij.2),
        Multiset.replicate ((zigzagBarcode (botStaircase m).dir
          (pyramidZigzagRep k f s hs (botStaircase m) r)).count
            (⟨2 * ij.1.val + 1, by omega⟩, ⟨2 * ij.2.val, by omega⟩)) (s ij.1, s ij.2) := by rfl

/-- Multiplicity of `(x, y) : ℝ × ℝ` in `gridClosedOpenBarcodes`. -/
theorem count_gridClosedOpenBarcodes (x y : ℝ) :
    (gridClosedOpenBarcodes k f s hs r).count (x, y) =
      ∑ ij ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
          (fun ij ↦ ij.1 < ij.2),
        if s ij.1 = x ∧ s ij.2 = y then (zigzagBarcode (botStaircase m).dir
          (pyramidZigzagRep k f s hs (botStaircase m) r)).count
            (⟨2 * ij.1.val + 1, by omega⟩, ⟨2 * ij.2.val, by omega⟩) else 0 :=
  count_gridMappedMultiset s _ _ _ x y

@[simp] theorem count_gridClosedOpenBarcodes_grid (i j : Fin (m + 1)) :
    (gridClosedOpenBarcodes k f s hs r).count (s i, s j) =
      if i < j then (zigzagBarcode (botStaircase m).dir
        (pyramidZigzagRep k f s hs (botStaircase m) r)).count
          (⟨2 * i.val + 1, by omega⟩, ⟨2 * j.val, by omega⟩) else 0 :=
  count_gridMappedMultiset_grid hs _ _ _ i j

/-- Cardinality of `(gridClosedOpenBarcodes k f s hs r).filter Q`. -/
theorem card_filter_gridClosedOpenBarcodes (Q : ℝ × ℝ → Prop) [DecidablePred Q] :
    ((gridClosedOpenBarcodes k f s hs r).filter Q).card =
      ∑ ij ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
          (fun ij ↦ ij.1 < ij.2 ∧ Q (s ij.1, s ij.2)),
        (zigzagBarcode (botStaircase m).dir (pyramidZigzagRep k f s hs (botStaircase m) r)).count
          (⟨2 * ij.1.val + 1, by omega⟩, ⟨2 * ij.2.val, by omega⟩) :=
  card_filter_gridMappedMultiset s _ _ _ Q

/-- Multiset of open-closed degree-`r` CSKM barcodes on `botStaircase m`, mapping `(2i + 2, 2j + 1)`
(`i < j` in `Fin (m + 1)`) to `(s i, s j)`. -/
def gridOpenClosedBarcodes : Multiset (ℝ × ℝ) :=
  gridMappedMultiset s
    (zigzagBarcode (botStaircase m).dir (pyramidZigzagRep k f s hs (botStaircase m) r))
    (fun ij ↦ ij.1 < ij.2) (fun ij ↦ (⟨2 * ij.1.val + 2, by omega⟩, ⟨2 * ij.2.val + 1, by omega⟩))

/-- Unfolding identity for `gridOpenClosedBarcodes`. -/
theorem gridOpenClosedBarcodes_def :
    gridOpenClosedBarcodes k f s hs r =
      ∑ ij ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
          (fun ij ↦ ij.1 < ij.2),
        Multiset.replicate ((zigzagBarcode (botStaircase m).dir
          (pyramidZigzagRep k f s hs (botStaircase m) r)).count
            (⟨2 * ij.1.val + 2, by omega⟩, ⟨2 * ij.2.val + 1, by omega⟩)) (s ij.1, s ij.2) := by rfl

/-- Multiplicity of `(x, y) : ℝ × ℝ` in `gridOpenClosedBarcodes`. -/
theorem count_gridOpenClosedBarcodes (x y : ℝ) :
    (gridOpenClosedBarcodes k f s hs r).count (x, y) =
      ∑ ij ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
          (fun ij ↦ ij.1 < ij.2),
        if s ij.1 = x ∧ s ij.2 = y then (zigzagBarcode (botStaircase m).dir
          (pyramidZigzagRep k f s hs (botStaircase m) r)).count
            (⟨2 * ij.1.val + 2, by omega⟩, ⟨2 * ij.2.val + 1, by omega⟩) else 0 :=
  count_gridMappedMultiset s _ _ _ x y

@[simp] theorem count_gridOpenClosedBarcodes_grid (i j : Fin (m + 1)) :
    (gridOpenClosedBarcodes k f s hs r).count (s i, s j) =
      if i < j then (zigzagBarcode (botStaircase m).dir
        (pyramidZigzagRep k f s hs (botStaircase m) r)).count
          (⟨2 * i.val + 2, by omega⟩, ⟨2 * j.val + 1, by omega⟩) else 0 :=
  count_gridMappedMultiset_grid hs _ _ _ i j

/-- Cardinality of `(gridOpenClosedBarcodes k f s hs r).filter Q`. -/
theorem card_filter_gridOpenClosedBarcodes (Q : ℝ × ℝ → Prop) [DecidablePred Q] :
    ((gridOpenClosedBarcodes k f s hs r).filter Q).card =
      ∑ ij ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
          (fun ij ↦ ij.1 < ij.2 ∧ Q (s ij.1, s ij.2)),
        (zigzagBarcode (botStaircase m).dir (pyramidZigzagRep k f s hs (botStaircase m) r)).count
          (⟨2 * ij.1.val + 2, by omega⟩, ⟨2 * ij.2.val + 1, by omega⟩) :=
  card_filter_gridMappedMultiset s _ _ _ Q

end GridBarcodes

section TopReadout

variable {k : Type u} [Field k] {X : Type u} [TopologicalSpace X]
  {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ}

private def topSubVtx (s : Fin (m + 1) → ℝ) (a : ℝ) : Fin (2 * m + 3) :=
  ⟨(sublevelBandIdx s a).val, by have := (sublevelBandIdx s a).isLt; omega⟩
private def topApexVtx (m : ℕ) : Fin (2 * m + 3) := ⟨m + 1, by omega⟩
private def topSupVtx (s : Fin (m + 1) → ℝ) (b : ℝ) : Fin (2 * m + 3) :=
  ⟨m + 1 + (superlevelBandIdx s b).val, by have := (superlevelBandIdx s b).isLt; omega⟩

private lemma topSubVtx_le_apex (s : Fin (m + 1) → ℝ) (a : ℝ) : topSubVtx s a ≤ topApexVtx m := by
  rw [Fin.le_def]; dsimp [topSubVtx, topApexVtx]; have := (sublevelBandIdx s a).isLt; omega

private lemma topApex_le_supVtx (s : Fin (m + 1) → ℝ) (b : ℝ) : topApexVtx m ≤ topSupVtx s b := by
  rw [Fin.le_def]; dsimp [topApexVtx, topSupVtx]; omega

private lemma topStaircase_sub_rc (s : Fin (m + 1) → ℝ) (a : ℝ) :
    (topStaircase m).row (topSubVtx s a) = 0 ∧
      (topStaircase m).col (topSubVtx s a) = sublevelBandIdx s a := by
  have := (sublevelBandIdx s a).isLt
  exact ⟨Fin.ext (by simp [topSubVtx]; omega), Fin.ext (by simp [topSubVtx]; omega)⟩

private lemma topStaircase_apex_rc (m : ℕ) :
    (topStaircase m).row (topApexVtx m) = 0 ∧
      (topStaircase m).col (topApexVtx m) = Fin.last (m + 1) :=
  ⟨Fin.ext (by simp [topApexVtx]), Fin.ext (by simp [topApexVtx])⟩

private lemma topStaircase_sup_rc (s : Fin (m + 1) → ℝ) (b : ℝ) :
    (topStaircase m).row (topSupVtx s b) = superlevelBandIdx s b ∧
      (topStaircase m).col (topSupVtx s b) = Fin.last (m + 1) :=
  ⟨Fin.ext (by simp [topSupVtx]), Fin.ext (by simp [topSupVtx])⟩

private lemma topStaircase_dir_true_of_le_apex {u v : Fin (2 * m + 3)} (hv : v ≤ topApexVtx m) :
    ∀ e : Fin (2 * m + 2), u ≤ e.castSucc → e.succ ≤ v → (topStaircase m).dir e = true := by
  intro e _ hev; rw [topStaircase_dir, decide_eq_true_iff]
  have h1 : e.val + 1 ≤ v.val := hev; have h2 : v.val ≤ m + 1 := hv; omega

private lemma topStaircase_dir_false_of_apex_le {v w : Fin (2 * m + 3)} (hv : topApexVtx m ≤ v) :
    ∀ e : Fin (2 * m + 2), v ≤ e.castSucc → e.succ ≤ w → (topStaircase m).dir e = false := by
  intro e hve _; rw [topStaircase_dir, decide_eq_false_iff_not]
  have h1 : m + 1 ≤ v.val := hv; have h2 : v.val ≤ e.val := hve; omega

private lemma finrank_obj_inc_congr {i₁ i₂ j₁ j₂ : Fin (m + 2)}
    (hi : i₁ = i₂) (hj : j₁ = j₂) (r : ℤ) :
    Module.finrank k (zSingularHomology k ↥(pyramidBand f s i₁ j₁) r) =
      Module.finrank k (zSingularHomology k ↥(pyramidBand f s i₂ j₂) r) := by subst hi hj; rfl

private lemma finrank_range_inc_congr {i₁ i₁' j₁ j₁' i₂ i₂' j₂ j₂' : Fin (m + 2)}
    (hi₁ : i₁ = i₁') (hj₁ : j₁ = j₁') (hi₂ : i₂ = i₂') (hj₂ : j₂ = j₂')
    (h : pyramidBand f s i₁ j₁ ⊆ pyramidBand f s i₂ j₂)
    (h' : pyramidBand f s i₁' j₁' ⊆ pyramidBand f s i₂' j₂') (r : ℤ) :
    Module.finrank k ↥(LinearMap.range (zSingularInclusion k h r)) =
      Module.finrank k ↥(LinearMap.range (zSingularInclusion k h' r)) := by
  subst hi₁ hj₁ hi₂ hj₂; rfl

private lemma finrank_ker_inc_congr {i₁ i₁' j₁ j₁' i₂ i₂' j₂ j₂' : Fin (m + 2)}
    (hi₁ : i₁ = i₁') (hj₁ : j₁ = j₁') (hi₂ : i₂ = i₂') (hj₂ : j₂ = j₂')
    (h : pyramidBand f s i₁ j₁ ⊆ pyramidBand f s i₂ j₂)
    (h' : pyramidBand f s i₁' j₁' ⊆ pyramidBand f s i₂' j₂') (r : ℤ) :
    Module.finrank k ↥(LinearMap.ker (zSingularInclusion k h r)) =
      Module.finrank k ↥(LinearMap.ker (zSingularInclusion k h' r)) := by
  subst hi₁ hj₁ hi₂ hj₂; rfl

private lemma finrank_inf_range_inc_congr
    {i₁ i₁' j₁ j₁' i₂ i₂' j₂ j₂' ia ia' ja ja' : Fin (m + 2)}
    (hi₁ : i₁ = i₁') (hj₁ : j₁ = j₁') (hi₂ : i₂ = i₂') (hj₂ : j₂ = j₂')
    (hia : ia = ia') (hja : ja = ja')
    (h₁ : pyramidBand f s i₁ j₁ ⊆ pyramidBand f s ia ja)
    (h₂ : pyramidBand f s i₂ j₂ ⊆ pyramidBand f s ia ja)
    (h₁' : pyramidBand f s i₁' j₁' ⊆ pyramidBand f s ia' ja')
    (h₂' : pyramidBand f s i₂' j₂' ⊆ pyramidBand f s ia' ja') (r : ℤ) :
    Module.finrank k ↥(LinearMap.range (zSingularInclusion k h₁ r) ⊓
        LinearMap.range (zSingularInclusion k h₂ r)) =
      Module.finrank k ↥(LinearMap.range (zSingularInclusion k h₁' r) ⊓
        LinearMap.range (zSingularInclusion k h₂' r)) := by
  subst hi₁ hj₁ hi₂ hj₂ hia hja; rfl

/-- Under a critical grid `s`, `finrank` of `H_r(f⁻¹(-∞, a]; k)` equals the number of bars in
`zigzagBarcode` of `topStaircase m` containing `(sublevelBandIdx s a).val`. -/
theorem finrank_sublevel_eq_topZigzagBarcode (hg : IsCriticalGrid k f s) (r : ℤ) (a : ℝ) :
    Module.finrank k (zSingularHomology k ↥(sublevelSet f a) r) =
      ((zigzagBarcode (topStaircase m).dir
          (pyramidZigzagRep k f s hg.strictMono (topStaircase m) r)).filter
        (fun pq ↦ pq.1.val ≤ (sublevelBandIdx s a).val ∧
          (sublevelBandIdx s a).val ≤ pq.2.val)).card := by
  obtain ⟨B⟩ := exists_zigzagIntervalBasis (isFinDim_pyramidZigzagRep hg (topStaircase m) r)
  have ⟨hr, hc⟩ := topStaircase_sub_rc s a
  exact (finrank_sublevel_eq_pyramid hg r a).trans <|
    (finrank_obj_inc_congr hr.symm hc.symm r).trans <|
      (B.finrank_obj (topSubVtx s a)).trans <| by rw [B.toMultiset_eq_zigzagBarcode]; rfl

/-- Under a critical grid `s`, `finrank` of `bhSublevelImage f k r a` equals the number of bars in
`zigzagBarcode` of `topStaircase m` containing `[(sublevelBandIdx s a).val, m + 1]`. -/
theorem finrank_bhSublevelImage_eq_topZigzagBarcode (hg : IsCriticalGrid k f s) (r : ℤ) (a : ℝ) :
    Module.finrank k ↥(bhSublevelImage f k r a) =
      ((zigzagBarcode (topStaircase m).dir
          (pyramidZigzagRep k f s hg.strictMono (topStaircase m) r)).filter
        (fun pq ↦ pq.1.val ≤ (sublevelBandIdx s a).val ∧ m + 1 ≤ pq.2.val)).card := by
  obtain ⟨B⟩ := exists_zigzagIntervalBasis (isFinDim_pyramidZigzagRep hg (topStaircase m) r)
  have huv := topSubVtx_le_apex s a
  have hdir := topStaircase_dir_true_of_le_apex (u := topSubVtx s a) le_rfl
  have hsub := pyramidBand_subset f hg.strictMono.monotone
    (le_of_eq ((topStaircase m).row_eq_of_fwd_segment huv hdir).symm)
    ((topStaircase m).col_mono huv)
  have ⟨hr₁, hc₁⟩ := topStaircase_sub_rc s a; have ⟨hr₂, hc₂⟩ := topStaircase_apex_rc m
  have hcmp := zigzagFwdComp_pyramidZigzagRep k f s hg.strictMono (topStaircase m) r huv hdir hsub
  exact (finrank_bhSublevelImage_eq_pyramid hg r a).trans <|
    (finrank_range_inc_congr hr₁.symm hc₁.symm hr₂.symm hc₂.symm _ hsub r).trans <|
      (congrArg (fun g ↦ Module.finrank k ↥(LinearMap.range g)) hcmp.symm).trans <|
        (B.finrank_range_fwdComp huv hdir).trans <| by rw [B.toMultiset_eq_zigzagBarcode]; rfl

/-- Under a critical grid `s`, `finrank` of `H_r(f⁻¹[b, +∞); k)` equals the number of bars in
`zigzagBarcode` of `topStaircase m` containing `m + 1 + (superlevelBandIdx s b).val`. -/
theorem finrank_superlevel_eq_topZigzagBarcode (hg : IsCriticalGrid k f s) (r : ℤ) (b : ℝ) :
    Module.finrank k (zSingularHomology k ↥(superlevelSet f b) r) =
      ((zigzagBarcode (topStaircase m).dir
          (pyramidZigzagRep k f s hg.strictMono (topStaircase m) r)).filter
        (fun pq ↦ pq.1.val ≤ m + 1 + (superlevelBandIdx s b).val ∧
          m + 1 + (superlevelBandIdx s b).val ≤ pq.2.val)).card := by
  obtain ⟨B⟩ := exists_zigzagIntervalBasis (isFinDim_pyramidZigzagRep hg (topStaircase m) r)
  have ⟨hr, hc⟩ := topStaircase_sup_rc s b
  exact (finrank_superlevel_eq_pyramid hg r b).trans <|
    (finrank_obj_inc_congr hr.symm hc.symm r).trans <|
      (B.finrank_obj (topSupVtx s b)).trans <| by rw [B.toMultiset_eq_zigzagBarcode]; rfl

/-- Under a critical grid `s`, `finrank` of `bhSuperlevelImage f k r b` equals the number of bars in
`zigzagBarcode` of `topStaircase m` containing `[m + 1, m + 1 + (superlevelBandIdx s b).val]`. -/
theorem finrank_bhSuperlevelImage_eq_topZigzagBarcode (hg : IsCriticalGrid k f s) (r : ℤ) (b : ℝ) :
    Module.finrank k ↥(bhSuperlevelImage f k r b) =
      ((zigzagBarcode (topStaircase m).dir
          (pyramidZigzagRep k f s hg.strictMono (topStaircase m) r)).filter
        (fun pq ↦ pq.1.val ≤ m + 1 ∧ m + 1 + (superlevelBandIdx s b).val ≤ pq.2.val)).card := by
  obtain ⟨B⟩ := exists_zigzagIntervalBasis (isFinDim_pyramidZigzagRep hg (topStaircase m) r)
  have hvw := topApex_le_supVtx s b
  have hdir := topStaircase_dir_false_of_apex_le (w := topSupVtx s b) le_rfl
  have hsub := pyramidBand_subset f hg.strictMono.monotone
    ((topStaircase m).row_mono hvw)
    (le_of_eq ((topStaircase m).col_eq_of_bwd_segment hvw hdir).symm)
  have ⟨hr₁, hc₁⟩ := topStaircase_sup_rc s b; have ⟨hr₂, hc₂⟩ := topStaircase_apex_rc m
  have hcmp := zigzagBwdComp_pyramidZigzagRep k f s hg.strictMono (topStaircase m) r hvw hdir hsub
  exact (finrank_bhSuperlevelImage_eq_pyramid hg r b).trans <|
    (finrank_range_inc_congr hr₁.symm hc₁.symm hr₂.symm hc₂.symm _ hsub r).trans <|
      (congrArg (fun g ↦ Module.finrank k ↥(LinearMap.range g)) hcmp.symm).trans <|
        (B.finrank_range_bwdComp hvw hdir).trans <| by rw [B.toMultiset_eq_zigzagBarcode]; rfl

/-- Under a critical grid `s`, `bhFDim f k r a b` equals the number of bars in `zigzagBarcode` of
`topStaircase m` spanning `[(sublevelBandIdx s a).val, m + 1 + (superlevelBandIdx s b).val]`. -/
theorem bhFDim_eq_topZigzagBarcode (hg : IsCriticalGrid k f s) (r : ℤ) (a b : ℝ) :
    bhFDim f k r a b =
      ((zigzagBarcode (topStaircase m).dir
          (pyramidZigzagRep k f s hg.strictMono (topStaircase m) r)).filter
        (fun pq ↦ pq.1.val ≤ (sublevelBandIdx s a).val ∧
          m + 1 + (superlevelBandIdx s b).val ≤ pq.2.val)).card := by
  obtain ⟨B⟩ := exists_zigzagIntervalBasis (isFinDim_pyramidZigzagRep hg (topStaircase m) r)
  have huv := topSubVtx_le_apex s a; have hvw := topApex_le_supVtx s b
  have hf := topStaircase_dir_true_of_le_apex (u := topSubVtx s a) le_rfl
  have hb := topStaircase_dir_false_of_apex_le (w := topSupVtx s b) le_rfl
  have hsub₁ := pyramidBand_subset f hg.strictMono.monotone
    (le_of_eq ((topStaircase m).row_eq_of_fwd_segment huv hf).symm)
    ((topStaircase m).col_mono huv)
  have hsub₂ := pyramidBand_subset f hg.strictMono.monotone
    ((topStaircase m).row_mono hvw)
    (le_of_eq ((topStaircase m).col_eq_of_bwd_segment hvw hb).symm)
  have ⟨hr₁, hc₁⟩ := topStaircase_sub_rc s a
  have ⟨hr₂, hc₂⟩ := topStaircase_sup_rc s b
  have ⟨hra, hca⟩ := topStaircase_apex_rc m
  have hcmp₁ := zigzagFwdComp_pyramidZigzagRep k f s hg.strictMono (topStaircase m) r huv hf hsub₁
  have hcmp₂ := zigzagBwdComp_pyramidZigzagRep k f s hg.strictMono (topStaircase m) r hvw hb hsub₂
  exact (bhFDim_eq_finrank_inf_pyramid hg r a b).trans <|
    (finrank_inf_range_inc_congr hr₁.symm hc₁.symm hr₂.symm hc₂.symm hra.symm hca.symm _ _
      hsub₁ hsub₂ r).trans <|
      (congrArg₂ (fun g₁ g₂ ↦ Module.finrank k ↥(LinearMap.range g₁ ⊓ LinearMap.range g₂))
        hcmp₁.symm hcmp₂.symm).trans <|
        (B.finrank_range_fwd_inf_range_bwd huv hvw hf hb).trans <| by
          rw [B.toMultiset_eq_zigzagBarcode]; rfl

/-- Above and on the diagonal (`a ≤ b`), `bhTDim f k r a b` equals the number of bars `(p, q)` in
`zigzagBarcode` of `topStaircase m` satisfying
`p.val ≤ (sublevelBandIdx s a).val ≤ q.val < (sublevelBandIdx s b).val`. -/
theorem bhTDim_eq_topZigzagBarcode_of_le (hg : IsCriticalGrid k f s) (r : ℤ)
    {a b : ℝ} (hab : a ≤ b) :
    bhTDim f k r a b =
      ((zigzagBarcode (topStaircase m).dir
          (pyramidZigzagRep k f s hg.strictMono (topStaircase m) r)).filter
        (fun pq ↦ pq.1.val ≤ (sublevelBandIdx s a).val ∧
          (sublevelBandIdx s a).val ≤ pq.2.val ∧
          pq.2.val < (sublevelBandIdx s b).val)).card := by
  obtain ⟨B⟩ := exists_zigzagIntervalBasis (isFinDim_pyramidZigzagRep hg (topStaircase m) r)
  have huv : topSubVtx s a ≤ topSubVtx s b := sublevelBandIdx_mono s hab
  have hdir := topStaircase_dir_true_of_le_apex (u := topSubVtx s a) (topSubVtx_le_apex s b)
  have hsub := pyramidBand_subset f hg.strictMono.monotone
    (le_of_eq ((topStaircase m).row_eq_of_fwd_segment huv hdir).symm)
    ((topStaircase m).col_mono huv)
  have ⟨hr₁, hc₁⟩ := topStaircase_sub_rc s a; have ⟨hr₂, hc₂⟩ := topStaircase_sub_rc s b
  have hcmp := zigzagFwdComp_pyramidZigzagRep k f s hg.strictMono (topStaircase m) r huv hdir hsub
  exact (bhTDim_eq_finrank_ker_pyramid_of_le hg r hab).trans <|
    (finrank_ker_inc_congr hr₁.symm hc₁.symm hr₂.symm hc₂.symm _ hsub r).trans <|
      (congrArg (fun g ↦ Module.finrank k ↥(LinearMap.ker g)) hcmp.symm).trans <|
        (B.finrank_ker_fwdComp huv hdir).trans <| by rw [B.toMultiset_eq_zigzagBarcode]; rfl

/-- Below and on the diagonal (`b ≤ a`), `bhTDim f k r a b` equals the number of bars `(p, q)` in
`zigzagBarcode` of `topStaircase m` satisfying
`m + 1 + (superlevelBandIdx s b).val < p.val ≤ m + 1 + (superlevelBandIdx s a).val ≤ q.val`. -/
theorem bhTDim_eq_topZigzagBarcode_of_ge (hg : IsCriticalGrid k f s) (r : ℤ)
    {a b : ℝ} (hba : b ≤ a) :
    bhTDim f k r a b =
      ((zigzagBarcode (topStaircase m).dir
          (pyramidZigzagRep k f s hg.strictMono (topStaircase m) r)).filter
        (fun pq ↦ m + 1 + (superlevelBandIdx s b).val < pq.1.val ∧
          pq.1.val ≤ m + 1 + (superlevelBandIdx s a).val ∧
          m + 1 + (superlevelBandIdx s a).val ≤ pq.2.val)).card := by
  obtain ⟨B⟩ := exists_zigzagIntervalBasis (isFinDim_pyramidZigzagRep hg (topStaircase m) r)
  have hvw : topSupVtx s b ≤ topSupVtx s a :=
    Nat.add_le_add_left (superlevelBandIdx_mono s hba) (m + 1)
  have hdir := topStaircase_dir_false_of_apex_le (w := topSupVtx s a) (topApex_le_supVtx s b)
  have hsub := pyramidBand_subset f hg.strictMono.monotone
    ((topStaircase m).row_mono hvw)
    (le_of_eq ((topStaircase m).col_eq_of_bwd_segment hvw hdir).symm)
  have ⟨hr₁, hc₁⟩ := topStaircase_sup_rc s a; have ⟨hr₂, hc₂⟩ := topStaircase_sup_rc s b
  have hcmp := zigzagBwdComp_pyramidZigzagRep k f s hg.strictMono (topStaircase m) r hvw hdir hsub
  exact (bhTDim_eq_finrank_ker_pyramid_of_ge hg r hba).trans <|
    (finrank_ker_inc_congr hr₁.symm hc₁.symm hr₂.symm hc₂.symm _ hsub r).trans <|
      (congrArg (fun g ↦ Module.finrank k ↥(LinearMap.ker g)) hcmp.symm).trans <|
        (B.finrank_ker_bwdComp hvw hdir).trans <| by rw [B.toMultiset_eq_zigzagBarcode]; rfl

end TopReadout

end Papers.arxiv_1904_02626

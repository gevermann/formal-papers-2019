module

public import PaperLib.Combinatorics.PlanarIncidence.BeckExt
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Euclidean Point–Plane Incidences via Beck's Planar Theorem

Establishes the Euclidean three-space proof of Rudnev's point–plane incidence bound from the
Appendix of Petridis, Roche-Newton, Rudnev, and Warren, *An Energy Bound in the Affine Group*
(`arXiv:1911.03401`), derived under standard Lean axioms from Beck's planar pair-counting
dichotomy (`AffineSubspace.exists_const_beck_pair_dichotomy`) without appealing to
`rudnev_point_plane_incidence`.

## Main declarations

All declarations live in `namespace Papers.arxiv_1911_03401`:

- **Collinearity multiplicity and `Collinear` equivalence**:
  `pointLineIncidences_singleton_le_of_collinear`,
  `card_le_of_collinear_of_pointLineIncidences_le`,
  `forall_pointLineIncidences_singleton_le_iff_collinear`.
- **Cauchy–Schwarz reduction and planar subtype lifting**:
  `pointLineIncidences_sq_le_card_mul_add_sum_offDiag`,
  `pointLineIncidences_map_subtype_singleton`, `map_subtype_mem_spannedLines`,
  `card_spannedLines_subtype_le`, `sum_offDiag_planes_le_of_beck_dichotomy`.
- **Three-space plane-pair intersection and spanned-line Cauchy–Schwarz**:
  `finrank_direction_inf_eq_one_of_planes`, `eq_inf_of_line_le_planes`,
  `subsingleton_lines_le_planes`, `card_spannedLines_le_sq`,
  `sum_spannedLines_card_planes_le`.
- **Euclidean point–plane incidence bounds and non-vacuity witness**:
  `exists_const_pointPlaneIncidences_le_beck`,
  `exists_const_pointPlaneIncidences_le_beck_of_collinear`,
  `exists_const_pointPlaneIncidences_rpow_le_beck`,
  `exists_const_pointPlaneIncidences_le_beck_of_card_le`,
  `exists_const_pointPlaneIncidences_euclidean3_le_beck`,
  `exists_const_pointPlaneIncidences_euclidean3_rpow_le_beck`,
  `exists_const_pointPlaneIncidences_prod3_le_beck`,
  `exists_const_pointPlaneIncidences_prod3_rpow_le_beck`,
  `exists_tetrahedron_pointPlaneIncidences_witness`.

## Source correspondence

Corresponds to `main.tex`, Section 4 ("Appendix: Bisector Energy,
Beck's Theorem and Point-Plane Incidences", lines 481–525):
-  (lines 488–495): `pointLineIncidences_sq_le_card_mul_add_sum_offDiag`.
-  (lines 496–508): `pointLineIncidences_map_subtype_singleton`,
  `map_subtype_mem_spannedLines`, `card_spannedLines_subtype_le`,
  `sum_offDiag_planes_le_of_beck_dichotomy`.
- Plane-pair intersection and spanned-line Cauchy–Schwarz (lines 508–519):
  `finrank_direction_inf_eq_one_of_planes`, `eq_inf_of_line_le_planes`,
  `subsingleton_lines_le_planes`, `card_spannedLines_le_sq`,
  `sum_spannedLines_card_planes_le`.
-  (lines 484–487 and 520–525):
  `pointLineIncidences_singleton_le_of_collinear`,
  `card_le_of_collinear_of_pointLineIncidences_le`,
  `forall_pointLineIncidences_singleton_le_iff_collinear`,
  `exists_const_pointPlaneIncidences_le_beck`,
  `exists_const_pointPlaneIncidences_le_beck_of_collinear`,
  `exists_const_pointPlaneIncidences_rpow_le_beck`,
  `exists_const_pointPlaneIncidences_le_beck_of_card_le`,
  `exists_const_pointPlaneIncidences_euclidean3_le_beck`,
  `exists_const_pointPlaneIncidences_euclidean3_rpow_le_beck`,
  `exists_const_pointPlaneIncidences_prod3_le_beck`,
  `exists_const_pointPlaneIncidences_prod3_rpow_le_beck`,
  `exists_tetrahedron_pointPlaneIncidences_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1911_03401

open AffineSubspace
open scoped Affine

/-! ### 1. Collinearity Multiplicity and `Collinear` Equivalence -/

section Collinearity

variable {K V E : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V E]

/-- If every collinear subset of `P` has cardinality at most `k`, then every affine line `ℓ`
(`Module.finrank K ℓ.direction = 1`) contains at most `k` points of `P`. -/
theorem pointLineIncidences_singleton_le_of_collinear {P : Finset E} {k : ℕ}
    (hcol : ∀ S : Finset E, S ⊆ P → Collinear K (S : Set E) → S.card ≤ k)
    {ℓ : AffineSubspace K E} (hℓ : Module.finrank K ℓ.direction = 1) :
    pointLineIncidences P {ℓ} ≤ k := by
  classical
  rw [pointLineIncidences_singleton_right]
  refine hcol (P.filter (· ∈ ℓ)) (Finset.filter_subset _ _) ?_
  have : FiniteDimensional K ℓ.direction := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional K (vectorSpan K ((P.filter (· ∈ ℓ) : Finset E) : Set E)) :=
    finiteDimensional_vectorSpan_of_finite K (Finset.finite_toSet _)
  have hle : vectorSpan K ((P.filter (· ∈ ℓ) : Finset E) : Set E) ≤ ℓ.direction := by
    rw [← direction_affineSpan]
    exact direction_le (affineSpan_le.mpr fun _ hp ↦
      (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2)
  rw [collinear_iff_finrank_le_one]; exact (Submodule.finrank_mono hle).trans hℓ.le

/-- In an affine space with `1 ≤ Module.finrank K V`, if every affine line contains at most `k`
points of `P`, then every collinear subset `S ⊆ P` has cardinality at most `k`. -/
theorem card_le_of_collinear_of_pointLineIncidences_le (hdim : 1 ≤ Module.finrank K V)
    {P : Finset E} {k : ℕ}
    (hline : ∀ ℓ : AffineSubspace K E,
      Module.finrank K ℓ.direction = 1 → pointLineIncidences P {ℓ} ≤ k)
    {S : Finset E} (hSP : S ⊆ P) (hcol : Collinear K (S : Set E)) : S.card ≤ k := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact Nat.zero_le k
  · obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Finset.mem_coe.mpr hp₀)).mp hcol
    have hex_nz : ∃ w : V, w ≠ 0 := by
      by_contra! hall
      have : Subsingleton V := ⟨fun x y ↦ by rw [hall x, hall y]⟩
      have h0 : Module.finrank K V = 0 := Module.finrank_zero_of_subsingleton; omega
    obtain ⟨w, hw⟩ := hex_nz
    let u : V := if v = 0 then w else v
    have hu : u ≠ 0 := by by_cases hv0 : v = 0 <;> simp [u, hv0, hw]
    let ℓ : AffineSubspace K E := mk' p₀ (Submodule.span K {u})
    have hℓ_dim : Module.finrank K ℓ.direction = 1 := by
      rw [direction_mk']; exact finrank_span_singleton hu
    have hS_sub : S ⊆ P.filter (· ∈ ℓ) := fun p hp ↦ by
      refine Finset.mem_filter.mpr ⟨hSP hp, ?_⟩
      obtain ⟨r, rfl⟩ := hv p (Finset.mem_coe.mpr hp)
      by_cases hv0 : v = 0
      · simp [ℓ, hv0]
      · refine vadd_mem_of_mem_direction ?_ (self_mem_mk' p₀ _)
        rw [direction_mk']; simp only [u, hv0, ↓reduceIte]
        exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self v)
    exact (Finset.card_le_card hS_sub).trans
      ((pointLineIncidences_singleton_right P ℓ).symm.le.trans (hline ℓ hℓ_dim))

/-- Equivalence in positive-`finrank` affine spaces between the line-multiplicity bound
`∀ ℓ, finrank ℓ.direction = 1 → pointLineIncidences P {ℓ} ≤ k` and the subset-collinearity bound
`∀ S ⊆ P, Collinear K (S : Set E) → S.card ≤ k`. -/
theorem forall_pointLineIncidences_singleton_le_iff_collinear (hdim : 1 ≤ Module.finrank K V)
    (P : Finset E) (k : ℕ) :
    (∀ ℓ : AffineSubspace K E,
      Module.finrank K ℓ.direction = 1 → pointLineIncidences P {ℓ} ≤ k) ↔
      (∀ S : Finset E, S ⊆ P → Collinear K (S : Set E) → S.card ≤ k) :=
  ⟨fun h _ hSP hcol ↦ card_le_of_collinear_of_pointLineIncidences_le hdim h hSP hcol,
   fun h _ hℓ ↦ pointLineIncidences_singleton_le_of_collinear h hℓ⟩

end Collinearity

/-! ### 2. Cauchy–Schwarz Reduction and Planar Subtype Lifting -/

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have hnonneg : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    have h1 : ∀ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
        (s.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, (f y) ^ 2 := fun x _ ↦ by
      rw [Finset.sum_congr rfl fun y _ ↦ (by ring : (f x - f y) ^ 2 =
        (f x) ^ 2 - 2 * f x * f y + (f y) ^ 2), Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      show ∑ x ∈ s, 2 * f x * ∑ y ∈ s, f y = (2 * ∑ y ∈ s, f y) * ∑ x ∈ s, f x by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    ring
  linarith

private lemma card_add_offDiag_card_eq_sq {α : Type*} (s : Finset α) :
    s.card + s.offDiag.card = s.card ^ 2 := by
  rw [Finset.offDiag_card, sq]; have := Nat.le_mul_self s.card; omega

section CauchySchwarzReduction

variable {k V E : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V E]

/-- **Cauchy–Schwarz point–subspace reduction**: for any finite point set `P` and finite family `H`
of affine subspaces in `E`,
$$I(P, H)^2 \le |H| \left(I(P, H) + \sum_{\pi \in H} |(P \cap \pi)_{\neq}^2|\right).$$ -/
theorem pointLineIncidences_sq_le_card_mul_add_sum_offDiag
    (P : Finset E) (H : Finset (AffineSubspace k E))
    [∀ π : AffineSubspace k E, DecidablePred (· ∈ π)] :
    (pointLineIncidences P H : ℝ) ^ 2 ≤ (H.card : ℝ) * ((pointLineIncidences P H : ℝ) +
      ∑ π ∈ H, (((P.filter (· ∈ π)).offDiag.card : ℕ) : ℝ)) := by
  have hsum : (pointLineIncidences P H : ℝ) = ∑ π ∈ H, (((P.filter (· ∈ π)).card : ℕ) : ℝ) := by
    rw [pointLineIncidences_eq_sum_lines, Nat.cast_sum]
  have hcs := sq_sum_le_card_mul_sum_sq H (fun π ↦ (((P.filter (· ∈ π)).card : ℕ) : ℝ))
  have hsq : ∑ π ∈ H, (((P.filter (· ∈ π)).card : ℕ) : ℝ) ^ 2 =
      (pointLineIncidences P H : ℝ) + ∑ π ∈ H, (((P.filter (· ∈ π)).offDiag.card : ℕ) : ℝ) := by
    rw [hsum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun π _ ↦ by
      exact_mod_cast (card_add_offDiag_card_eq_sq (P.filter (· ∈ π))).symm
  rw [← hsum] at hcs; rwa [hsq] at hcs

/-- Lifting an affine subspace `ℓ'` of a nonempty affine subspace `π` to `E` via `π.subtype`
preserves exact point-incidence counts against any `P : Finset E`. -/
@[simp, grind =]
theorem pointLineIncidences_map_subtype_singleton (π : AffineSubspace k E) [Nonempty π]
    (P : Finset E) [DecidablePred (· ∈ π)] (ℓ' : AffineSubspace k π) :
    pointLineIncidences P {ℓ'.map π.subtype} =
      pointLineIncidences (P.subtype (· ∈ π)) {ℓ'} := by
  classical
  rw [pointLineIncidences_singleton_right, pointLineIncidences_singleton_right]; symm
  refine Finset.card_bij (fun y _ ↦ (y : E)) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro y hy; simp only [Finset.mem_filter, Finset.mem_subtype] at hy ⊢
    exact ⟨hy.1, mem_map_of_mem π.subtype hy.2⟩
  · intro x hx; obtain ⟨y, hyℓ', rfl⟩ := mem_map.mp (Finset.mem_filter.mp hx).2
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_subtype.mpr (Finset.mem_filter.mp hx).1, hyℓ'⟩, rfl⟩

end CauchySchwarzReduction

section SubtypeSpannedLines

variable {K V E : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V E]

/-- Any spanned line `ℓ'` of `P.subtype (· ∈ π)` inside a nonempty affine subspace `π` lifts under
`π.subtype` to a spanned line of `P` contained in `π`. -/
theorem map_subtype_mem_spannedLines (π : AffineSubspace K E) [Nonempty π]
    (P : Finset E) [DecidablePred (· ∈ π)] {ℓ' : AffineSubspace K π}
    (hℓ' : ℓ' ∈ spannedLines K (P.subtype (· ∈ π))) :
    ℓ'.map π.subtype ∈ spannedLines K P ∧ ℓ'.map π.subtype ≤ π := by
  obtain ⟨p', hp', q', hq', hpq', rfl⟩ := mem_spannedLines_iff.mp hℓ'
  refine ⟨?_, fun _ hx ↦ by obtain ⟨y, _, rfl⟩ := mem_map.mp hx; exact y.2⟩
  rw [map_span, coe_subtype, Set.image_pair]
  exact affineSpan_pair_mem_spannedLines (Finset.mem_subtype.mp hp')
    (Finset.mem_subtype.mp hq') (Subtype.coe_injective.ne hpq')

/-- The number of spanned lines of `P.subtype (· ∈ π)` inside `π` is at most the number of spanned
lines of `P` contained in `π`. -/
theorem card_spannedLines_subtype_le (π : AffineSubspace K E) [Nonempty π]
    (P : Finset E) [DecidablePred (· ∈ π)] [DecidablePred fun ℓ : AffineSubspace K E ↦ ℓ ≤ π] :
    (spannedLines K (P.subtype (· ∈ π))).card ≤ ((spannedLines K P).filter (· ≤ π)).card := by
  refine Finset.card_le_card_of_injOn (fun ℓ' ↦ ℓ'.map π.subtype)
    (fun _ hℓ' ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr (map_subtype_mem_spannedLines π P hℓ')))
    fun ℓ₁' _ ℓ₂' _ hEq ↦ ?_
  dsimp only at hEq; ext y
  rw [← mem_map_iff_mem_of_injective π.subtype_injective, hEq,
    mem_map_iff_mem_of_injective π.subtype_injective]

end SubtypeSpannedLines

/-- **Planar Beck split over a family of planes**: there exist absolute Beck dichotomy constants
`C_B ≥ 2` and `c_B > 0` such that in any finite-dimensional real affine space `E`, for any finite
point set `P` with line multiplicity at most `k` and any finite family `H` of affine planes,
$$\sum_{\pi \in H} |(P \cap \pi)_{\neq}^2| \le \left(\frac{k}{c_B}\right)^2 |H| +
  2 C_B^2 \sum_{\ell \in L(P)} |\{\pi \in H : \ell \le \pi\}|.$$ -/
theorem sum_offDiag_planes_le_of_beck_dichotomy :
    ∃ (C_B : ℕ) (c_B : ℝ), 2 ≤ C_B ∧ 0 < c_B ∧
      ∀ {V E : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V E] [FiniteDimensional ℝ V]
        (P : Finset E) (H : Finset (AffineSubspace ℝ E)) (k : ℕ),
        (∀ π ∈ H, Module.finrank ℝ π.direction = 2) →
        (∀ ℓ : AffineSubspace ℝ E,
          Module.finrank ℝ ℓ.direction = 1 → pointLineIncidences P {ℓ} ≤ k) →
        ∀ [∀ π : AffineSubspace ℝ E, DecidablePred (· ∈ π)]
          [∀ ℓ : AffineSubspace ℝ E, DecidablePred (ℓ ≤ ·)],
          ∑ π ∈ H, (((P.filter (· ∈ π)).offDiag.card : ℕ) : ℝ) ≤
            ((k : ℝ) / c_B) ^ 2 * (H.card : ℝ) +
              2 * (C_B : ℝ) ^ 2 * ∑ ℓ ∈ spannedLines ℝ P, (((H.filter (ℓ ≤ ·)).card : ℕ) : ℝ) := by
  obtain ⟨C_B, c_B, hCB, hcB, hBeck⟩ := exists_const_beck_pair_dichotomy
  refine ⟨C_B, c_B, hCB, hcB, fun P H k hH hk _ _ ↦ ?_⟩
  classical
  let H₁ := H.filter fun π ↦ (((P.filter (· ∈ π)).offDiag.card : ℕ) : ℝ) ≤ ((k : ℝ) / c_B) ^ 2
  let H₂ := H.filter fun π ↦ ¬ (((P.filter (· ∈ π)).offDiag.card : ℕ) : ℝ) ≤ ((k : ℝ) / c_B) ^ 2
  have hsplit : ∑ π ∈ H, (((P.filter (· ∈ π)).offDiag.card : ℕ) : ℝ) =
      (∑ π ∈ H₁, (((P.filter (· ∈ π)).offDiag.card : ℕ) : ℝ)) +
        ∑ π ∈ H₂, (((P.filter (· ∈ π)).offDiag.card : ℕ) : ℝ) := by
    rw [← Finset.sum_union (Finset.disjoint_filter_filter_not H H _),
      Finset.filter_union_filter_not_eq _ H]
  have hsum₁ : ∑ π ∈ H₁, (((P.filter (· ∈ π)).offDiag.card : ℕ) : ℝ) ≤
      ((k : ℝ) / c_B) ^ 2 * (H.card : ℝ) := by
    refine (Finset.sum_le_sum fun π hπ ↦ (Finset.mem_filter.mp hπ).2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (sq_nonneg _)
  have hterm₂ : ∀ π ∈ H₂, (((P.filter (· ∈ π)).offDiag.card : ℕ) : ℝ) ≤
      2 * (C_B : ℝ) ^ 2 * (((spannedLines ℝ P).filter (· ≤ π)).card : ℝ) := fun π hπ ↦ by
    obtain ⟨hπH, hnotle⟩ := Finset.mem_filter.mp hπ
    have hoff_pos : 0 < (P.filter (· ∈ π)).offDiag.card := by
      by_contra h0
      exact hnotle (by rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero]; exact sq_nonneg _)
    obtain ⟨⟨p₀, _⟩, hp₀⟩ := Finset.card_pos.mp hoff_pos
    let _ : Nonempty π := ⟨⟨p₀, (Finset.mem_filter.mp (Finset.mem_offDiag.mp hp₀).1).2⟩⟩
    let P' : Finset π := P.subtype (· ∈ π)
    have hoff_eq : (P.filter (· ∈ π)).offDiag.card = P'.card * (P'.card - 1) := by
      rw [Finset.card_subtype, Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    rcases hBeck (hH π hπH) P' with ⟨p', hp', q', hq', hpq', hrich⟩ | hlow
    · exfalso
      let ℓ' : AffineSubspace ℝ π := affineSpan ℝ ({p', q'} : Set π)
      have hℓ' : ℓ' ∈ spannedLines ℝ P' := affineSpan_pair_mem_spannedLines hp' hq' hpq'
      have h1 := hk (ℓ'.map π.subtype)
        (isAffineLine_of_mem_spannedLines
          (map_subtype_mem_spannedLines π P hℓ').1).finrank_direction_eq_one
      rw [pointLineIncidences_map_subtype_singleton] at h1
      have h1_real : (pointLineIncidences P' {ℓ'} : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
      have hp_le : (P'.card : ℝ) ≤ (k : ℝ) / c_B := by rw [le_div_iff₀ hcB]; linarith
      have hoff_le_sq : (((P.filter (· ∈ π)).offDiag.card : ℕ) : ℝ) ≤ (P'.card : ℝ) ^ 2 := by
        rw [hoff_eq, sq]; exact_mod_cast Nat.mul_le_mul_left P'.card (Nat.sub_le P'.card 1)
      exact hnotle (hoff_le_sq.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le 2))
    · have hlow_ub_nat : lowMultiplicityLinePairs ℝ C_B P' ≤
          ((spannedLines ℝ P).filter (· ≤ π)).card * C_B ^ 2 :=
        (lowMultiplicityLinePairs_le_card_mul_sq ℝ C_B P' (spannedLines ℝ P')
          fun _ hp _ hq hpq ↦ affineSpan_pair_mem_spannedLines hp hq hpq).trans
          (Nat.mul_le_mul_right _ (card_spannedLines_subtype_le π P))
      have : (lowMultiplicityLinePairs ℝ C_B P' : ℝ) ≤
          (((spannedLines ℝ P).filter (· ≤ π)).card : ℝ) * (C_B : ℝ) ^ 2 := by
        exact_mod_cast hlow_ub_nat
      rw [hoff_eq]; linarith
  have hsum₂ : ∑ π ∈ H₂, (((P.filter (· ∈ π)).offDiag.card : ℕ) : ℝ) ≤
      2 * (C_B : ℝ) ^ 2 * ∑ ℓ ∈ spannedLines ℝ P, (((H.filter (ℓ ≤ ·)).card : ℕ) : ℝ) := by
    have hle1 : ∑ π ∈ H₂, (((P.filter (· ∈ π)).offDiag.card : ℕ) : ℝ) ≤
        2 * (C_B : ℝ) ^ 2 * ∑ π ∈ H, (((spannedLines ℝ P).filter (· ≤ π)).card : ℝ) := by
      refine (Finset.sum_le_sum hterm₂).trans ?_; rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _) (by positivity)
    have hswap : ∑ π ∈ H, ((spannedLines ℝ P).filter (· ≤ π)).card =
        ∑ ℓ ∈ spannedLines ℝ P, (H.filter (ℓ ≤ ·)).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    have hswap_real : ∑ π ∈ H, (((spannedLines ℝ P).filter (· ≤ π)).card : ℝ) =
        ∑ ℓ ∈ spannedLines ℝ P, (((H.filter (ℓ ≤ ·)).card : ℕ) : ℝ) := by exact_mod_cast hswap
    exact hle1.trans_eq (congrArg (2 * (C_B : ℝ) ^ 2 * ·) hswap_real)
  rw [hsplit]; exact add_le_add hsum₁ hsum₂

/-! ### 3. Three-Space Plane-Pair Intersection and Spanned-Line Cauchy–Schwarz -/

section PlanePairIntersection

variable {K V E : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V E]
  [FiniteDimensional K V]

/-- In a three-dimensional affine space over a division ring `K`, two distinct affine planes
(`finrank = 2`) with nonempty intersection meet in an affine line (`finrank = 1`). -/
theorem finrank_direction_inf_eq_one_of_planes (hdim : Module.finrank K V = 3)
    {π₁ π₂ : AffineSubspace K E} (hπ₁ : Module.finrank K π₁.direction = 2)
    (hπ₂ : Module.finrank K π₂.direction = 2) (hne : π₁ ≠ π₂)
    (hinter : ((π₁ ⊓ π₂ : AffineSubspace K E) : Set E).Nonempty) :
    Module.finrank K (π₁ ⊓ π₂).direction = 1 := by
  obtain ⟨x, hx⟩ := hinter
  rw [direction_inf_of_mem_inf hx]
  have hdir_ne : π₁.direction ≠ π₂.direction := fun hdir ↦ by
    have hx₁ : x ∈ π₁ := (mem_inf_iff x π₁ π₂).mp hx |>.1
    have hx₂ : x ∈ π₂ := (mem_inf_iff x π₁ π₂).mp hx |>.2
    have hle : π₁ ≤ π₂ := fun y hy ↦ by
      have hmem : y -ᵥ x ∈ π₂.direction := hdir ▸ vsub_mem_direction hy hx₁
      simpa [vsub_vadd] using vadd_mem_of_mem_direction hmem hx₂
    exact hne (eq_of_direction_eq_of_nonempty_of_le hdir ⟨x, hx₁⟩ hle)
  have hlt_sup : π₁.direction < π₁.direction ⊔ π₂.direction :=
    lt_of_le_of_ne le_sup_left fun hEq ↦ hdir_ne
      (Submodule.eq_of_le_of_finrank_eq (le_sup_right.trans hEq.symm.le) (hπ₂.trans hπ₁.symm)).symm
  have hgt2 : 2 < Module.finrank K (π₁.direction ⊔ π₂.direction : Submodule K V) :=
    hπ₁ ▸ Submodule.finrank_lt_finrank_of_lt hlt_sup
  have hle3 : Module.finrank K (π₁.direction ⊔ π₂.direction : Submodule K V) ≤ 3 :=
    (Submodule.finrank_le _).trans_eq hdim
  have := Submodule.finrank_sup_add_finrank_inf_eq π₁.direction π₂.direction; omega

/-- In a three-dimensional affine space, any nonempty affine line `ℓ` (`finrank = 1`) contained in
two distinct affine planes `π₁, π₂` (`finrank = 2`) equals their intersection `π₁ ⊓ π₂`. -/
theorem eq_inf_of_line_le_planes (hdim : Module.finrank K V = 3)
    {π₁ π₂ ℓ : AffineSubspace K E} (hπ₁ : Module.finrank K π₁.direction = 2)
    (hπ₂ : Module.finrank K π₂.direction = 2) (hne : π₁ ≠ π₂)
    (hℓ : Module.finrank K ℓ.direction = 1) (hℓ_ne : (ℓ : Set E).Nonempty)
    (hle₁ : ℓ ≤ π₁) (hle₂ : ℓ ≤ π₂) : ℓ = π₁ ⊓ π₂ := by
  have hle_inf : ℓ ≤ π₁ ⊓ π₂ := le_inf hle₁ hle₂
  obtain ⟨x, hx⟩ := hℓ_ne
  have hfin_inf := finrank_direction_inf_eq_one_of_planes hdim hπ₁ hπ₂ hne ⟨x, hle_inf hx⟩
  exact eq_of_direction_eq_of_nonempty_of_le
    (Submodule.eq_of_le_of_finrank_eq (direction_le hle_inf) (hℓ.trans hfin_inf.symm))
    ⟨x, hx⟩ hle_inf

/-- Two distinct affine planes (`finrank = 2`) in a three-dimensional affine space contain at most
one common nonempty affine line (`finrank = 1`). -/
theorem subsingleton_lines_le_planes (hdim : Module.finrank K V = 3)
    {π₁ π₂ : AffineSubspace K E} (hπ₁ : Module.finrank K π₁.direction = 2)
    (hπ₂ : Module.finrank K π₂.direction = 2) (hne : π₁ ≠ π₂) :
    {ℓ : AffineSubspace K E |
      Module.finrank K ℓ.direction = 1 ∧ (ℓ : Set E).Nonempty ∧ ℓ ≤ π₁ ∧ ℓ ≤ π₂}.Subsingleton :=
  fun _ ⟨h₁, hne₁, h₁₁, h₁₂⟩ _ ⟨h₂, hne₂, h₂₁, h₂₂⟩ ↦
    (eq_inf_of_line_le_planes hdim hπ₁ hπ₂ hne h₁ hne₁ h₁₁ h₁₂).trans
      (eq_inf_of_line_le_planes hdim hπ₁ hπ₂ hne h₂ hne₂ h₂₁ h₂₂).symm

end PlanePairIntersection

/-- The number of affine lines spanned by pairs of distinct points of `P` is at most `|P|^2`. -/
theorem card_spannedLines_le_sq (K : Type*) {V E : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [AddTorsor V E] (P : Finset E) : (spannedLines K P).card ≤ P.card ^ 2 := by
  classical
  rw [spannedLines_def, sq]
  exact Finset.card_image_le.trans (by rw [Finset.offDiag_card]; exact Nat.sub_le _ _)

/-- **Spanned-line Cauchy–Schwarz bound in three-space**: for any finite point set `P` and finite
family `H` of affine planes (`finrank = 2`) in a three-dimensional affine space over `K`,
$$\sum_{\ell \in L(P)} |\{\pi \in H : \ell \le \pi\}| \le 2 |P| (|P| + |H|).$$ -/
theorem sum_spannedLines_card_planes_le {K V E : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [AddTorsor V E] [FiniteDimensional K V] (hdim : Module.finrank K V = 3)
    (P : Finset E) (H : Finset (AffineSubspace K E))
    (hH : ∀ π ∈ H, Module.finrank K π.direction = 2)
    [∀ ℓ : AffineSubspace K E, DecidablePred (ℓ ≤ ·)] :
    (∑ ℓ ∈ spannedLines K P, ((H.filter (ℓ ≤ ·)).card : ℝ)) ≤
      2 * (P.card : ℝ) * ((P.card : ℝ) + (H.card : ℝ)) := by
  classical
  set L := spannedLines K P; set T : ℝ := ∑ ℓ ∈ L, ((H.filter (ℓ ≤ ·)).card : ℝ)
  have hT_nonneg : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hcs := sq_sum_le_card_mul_sum_sq L (fun ℓ ↦ ((H.filter (ℓ ≤ ·)).card : ℝ))
  have hsq_sum : ∑ ℓ ∈ L, ((H.filter (ℓ ≤ ·)).card : ℝ) ^ 2 =
      T + ∑ ℓ ∈ L, (((H.filter (ℓ ≤ ·)).offDiag.card : ℕ) : ℝ) := by
    dsimp only [T]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by
      exact_mod_cast (card_add_offDiag_card_eq_sq (H.filter (ℓ ≤ ·))).symm
  have hoff_sum_nat : ∑ ℓ ∈ L, (H.filter (ℓ ≤ ·)).offDiag.card ≤ H.card ^ 2 := by
    have hswap : ∑ ℓ ∈ L, (H.filter (ℓ ≤ ·)).offDiag.card =
        ∑ pq ∈ H.offDiag, (L.filter fun ℓ ↦ ℓ ≤ pq.1 ∧ ℓ ≤ pq.2).card := by
      have h1 : ∀ ℓ ∈ L, (H.filter (ℓ ≤ ·)).offDiag =
          H.offDiag.filter fun pq ↦ ℓ ≤ pq.1 ∧ ℓ ≤ pq.2 := fun _ _ ↦ by
        ext ⟨π₁, π₂⟩; simp only [Finset.mem_offDiag, Finset.mem_filter]; tauto
      rw [Finset.sum_congr rfl fun ℓ hℓ ↦ congrArg Finset.card (h1 ℓ hℓ)]
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    have hle_one : ∀ pq ∈ H.offDiag, (L.filter fun ℓ ↦ ℓ ≤ pq.1 ∧ ℓ ≤ pq.2).card ≤ 1 := by
      intro ⟨π₁, π₂⟩ hpq; obtain ⟨hπ₁, hπ₂, hne⟩ := Finset.mem_offDiag.mp hpq
      refine Finset.card_le_one.mpr fun ℓ₁ h₁ ℓ₂ h₂ ↦ ?_
      obtain ⟨hℓ₁L, hℓ₁_le⟩ := Finset.mem_filter.mp h₁
      obtain ⟨hℓ₂L, hℓ₂_le⟩ := Finset.mem_filter.mp h₂
      have hL₁ := isAffineLine_of_mem_spannedLines hℓ₁L
      have hL₂ := isAffineLine_of_mem_spannedLines hℓ₂L
      exact subsingleton_lines_le_planes hdim (hH π₁ hπ₁) (hH π₂ hπ₂) hne
        ⟨hL₁.finrank_direction_eq_one, hL₁.nonempty, hℓ₁_le⟩
        ⟨hL₂.finrank_direction_eq_one, hL₂.nonempty, hℓ₂_le⟩
    rw [hswap]; refine (Finset.sum_le_sum hle_one).trans ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.offDiag_card, sq]; exact Nat.sub_le _ _
  have hoff_sum : ∑ ℓ ∈ L, (((H.filter (ℓ ≤ ·)).offDiag.card : ℕ) : ℝ) ≤ (H.card : ℝ) ^ 2 := by
    rw [← Nat.cast_sum]; exact_mod_cast hoff_sum_nat
  have hL_le : (L.card : ℝ) ≤ (P.card : ℝ) ^ 2 := by exact_mod_cast card_spannedLines_le_sq K P
  have hquad : T ^ 2 ≤ (P.card : ℝ) ^ 2 * (T + (H.card : ℝ) ^ 2) := by
    rw [hsq_sum] at hcs
    exact (hcs.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))).trans
      (mul_le_mul_of_nonneg_right hL_le (by positivity))
  set a : ℝ := (P.card : ℝ); set b : ℝ := (H.card : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _; have hb : 0 ≤ b := Nat.cast_nonneg _
  rcases le_or_gt T (b ^ 2) with hTb | hTb
  · have : T ^ 2 ≤ a ^ 2 * (2 * b ^ 2) :=
      hquad.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg a))
    have : T ^ 2 ≤ (2 * a * b) ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have : T ≤ 2 * a * b := by nlinarith [hT_nonneg, mul_nonneg ha hb]
    nlinarith
  · have hT_pos : 0 < T := lt_of_le_of_lt (sq_nonneg b) hTb
    have : T ≤ 2 * a ^ 2 := le_of_mul_le_mul_right (by nlinarith : T * T ≤ (2 * a ^ 2) * T) hT_pos
    nlinarith [mul_nonneg ha hb]

/-! ### 4. Euclidean Point–Plane Incidence Bounds via Beck's Theorem -/

/-- **Rudnev's Point–Plane Incidence Bound in Real Three-Space via Beck's Theorem** (under standard
Lean axioms): there exists an absolute constant `C > 0` such that in any three-dimensional real
affine space `E`, for any finite point set `P ⊆ E`, any finite family `H` of affine planes
(`finrank = 2`), and any `k : ℕ` bounding the number of points of `P` on each affine line
(`finrank = 1`),
$$I(P, H) \le C \left(|H|\,|P|^{1/2} + |P|\,|H|^{1/2} + k\,|H|\right).$$ -/
theorem exists_const_pointPlaneIncidences_le_beck :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V E : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V E] [FiniteDimensional ℝ V],
        Module.finrank ℝ V = 3 → ∀ (P : Finset E) (H : Finset (AffineSubspace ℝ E)) (k : ℕ),
          (∀ π ∈ H, Module.finrank ℝ π.direction = 2) →
          (∀ ℓ : AffineSubspace ℝ E,
            Module.finrank ℝ ℓ.direction = 1 → pointLineIncidences P {ℓ} ≤ k) →
          (pointLineIncidences P H : ℝ) ≤ C * ((H.card : ℝ) * Real.sqrt (P.card : ℝ) +
            (P.card : ℝ) * Real.sqrt (H.card : ℝ) + (k : ℝ) * (H.card : ℝ)) := by
  obtain ⟨C_B, c_B, hCB, hcB, hSplit⟩ := sum_offDiag_planes_le_of_beck_dichotomy
  let C : ℝ := 2 + 2 / c_B + 4 * (C_B : ℝ)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun hdim P H k hH hk ↦ ?_⟩
  classical
  rcases P.eq_empty_or_nonempty with rfl | hP_ne
  · rw [pointLineIncidences_empty_left, Nat.cast_zero]; positivity
  · set I : ℝ := (pointLineIncidences P H : ℝ)
    set p : ℝ := (P.card : ℝ); set q : ℝ := (H.card : ℝ)
    set R : ℝ := q * Real.sqrt p + p * Real.sqrt q + (k : ℝ) * q
    set S : ℝ := ∑ π ∈ H, (((P.filter (· ∈ π)).offDiag.card : ℕ) : ℝ)
    have hsqrt_p_ge : 1 ≤ Real.sqrt p :=
      Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (Finset.card_pos.mpr hP_ne))
    have hp0 : 0 ≤ p := Nat.cast_nonneg _; have hq0 : 0 ≤ q := Nat.cast_nonneg _
    have hR0 : 0 ≤ R := by positivity
    have hI0 : 0 ≤ I := Nat.cast_nonneg _
    have hcs : I ^ 2 ≤ q * (I + S) := pointLineIncidences_sq_le_card_mul_add_sum_offDiag P H
    rcases lt_or_ge I S with hIS | hSI
    · have hI2 : I ^ 2 ≤ 2 * q * S := by nlinarith
      have hS_bound : S ≤ ((k : ℝ) / c_B) ^ 2 * q + 4 * (C_B : ℝ) ^ 2 * p * (p + q) := by
        linarith [hSplit P H k hH hk,
          mul_le_mul_of_nonneg_left (sum_spannedLines_card_planes_le hdim P H hH)
            (by positivity : (0 : ℝ) ≤ 2 * (C_B : ℝ) ^ 2)]
      have hR_t1 : p * q ^ 2 ≤ R ^ 2 := by
        rw [show p * q ^ 2 = (q * Real.sqrt p) ^ 2 by rw [mul_pow, Real.sq_sqrt hp0]; ring]
        exact pow_le_pow_left₀ (by positivity)
          (by dsimp only [R]; linarith [show 0 ≤ p * Real.sqrt q + (k : ℝ) * q by positivity]) 2
      have hR_t2 : p ^ 2 * q ≤ R ^ 2 := by
        rw [show p ^ 2 * q = (p * Real.sqrt q) ^ 2 by rw [mul_pow, Real.sq_sqrt hq0]]
        exact pow_le_pow_left₀ (by positivity)
          (by dsimp only [R]; linarith [show 0 ≤ q * Real.sqrt p + (k : ℝ) * q by positivity]) 2
      have hR_t3 : ((k : ℝ) * q) ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (by dsimp only [R]; linarith [show 0 ≤ q * Real.sqrt p + p * Real.sqrt q by positivity]) 2
      have hI2_R : I ^ 2 ≤ (2 / c_B ^ 2 + 16 * (C_B : ℝ) ^ 2) * R ^ 2 := by
        have hkdiv : 2 * q * (((k : ℝ) / c_B) ^ 2 * q) = (2 / c_B ^ 2) * ((k : ℝ) * q) ^ 2 := by
          ring
        nlinarith [hI2, hS_bound, hkdiv, hR_t1, hR_t2, hR_t3,
          show 0 ≤ 2 / c_B ^ 2 by positivity, show 0 ≤ (C_B : ℝ) ^ 2 by positivity]
      have hC_sq : 2 / c_B ^ 2 + 16 * (C_B : ℝ) ^ 2 ≤ C ^ 2 := by
        have hdiff : C ^ 2 - (2 / c_B ^ 2 + 16 * (C_B : ℝ) ^ 2) =
            4 + 2 / c_B ^ 2 + 8 / c_B + 16 * (C_B : ℝ) + 16 * (C_B : ℝ) / c_B := by
          dsimp only [C]; ring
        have : 0 ≤ C ^ 2 - (2 / c_B ^ 2 + 16 * (C_B : ℝ) ^ 2) := by rw [hdiff]; positivity
        linarith
      have hsq_final : I ^ 2 ≤ (C * R) ^ 2 := by
        rw [mul_pow]; exact hI2_R.trans (mul_le_mul_of_nonneg_right hC_sq (sq_nonneg R))
      nlinarith [mul_nonneg hC_pos.le hR0]
    · have hI_le_2q : I ≤ 2 * q := by
        rcases eq_or_lt_of_le hI0 with hI_eq | hI_pos
        · linarith
        · exact le_of_mul_le_mul_right (by nlinarith : I * I ≤ (2 * q) * I) hI_pos
      have hq_le_R : q ≤ R := by
        dsimp only [R]; linarith [show q ≤ q * Real.sqrt p by nlinarith,
          show 0 ≤ p * Real.sqrt q + (k : ℝ) * q by positivity]
      have h2_le_C : 2 ≤ C := by
        dsimp only [C]; linarith [show 0 ≤ 2 / c_B + 4 * (C_B : ℝ) by positivity]
      nlinarith

/-- Corollary of `exists_const_pointPlaneIncidences_le_beck` phrased with Mathlib's `Collinear ℝ`
predicate on subsets of `P`. -/
theorem exists_const_pointPlaneIncidences_le_beck_of_collinear :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V E : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V E] [FiniteDimensional ℝ V],
        Module.finrank ℝ V = 3 → ∀ (P : Finset E) (H : Finset (AffineSubspace ℝ E)) (k : ℕ),
          (∀ π ∈ H, Module.finrank ℝ π.direction = 2) →
          (∀ S : Finset E, S ⊆ P → Collinear ℝ (S : Set E) → S.card ≤ k) →
          (pointLineIncidences P H : ℝ) ≤ C * ((H.card : ℝ) * Real.sqrt (P.card : ℝ) +
            (P.card : ℝ) * Real.sqrt (H.card : ℝ) + (k : ℝ) * (H.card : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_const_pointPlaneIncidences_le_beck
  exact ⟨C, hC, fun hdim P H k hH hcol ↦
    h hdim P H k hH fun _ hℓ ↦ pointLineIncidences_singleton_le_of_collinear hcol hℓ⟩

/-- Real-power (`rpow (1 / 2 : ℝ)`) formulation of `exists_const_pointPlaneIncidences_le_beck`,
matching the exponent notation $|H|\,|P|^{1/2} + |P|\,|H|^{1/2} + k\,|H|$. -/
theorem exists_const_pointPlaneIncidences_rpow_le_beck :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V E : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V E] [FiniteDimensional ℝ V],
        Module.finrank ℝ V = 3 → ∀ (P : Finset E) (H : Finset (AffineSubspace ℝ E)) (k : ℕ),
          (∀ π ∈ H, Module.finrank ℝ π.direction = 2) →
          (∀ ℓ : AffineSubspace ℝ E,
            Module.finrank ℝ ℓ.direction = 1 → pointLineIncidences P {ℓ} ≤ k) →
          (pointLineIncidences P H : ℝ) ≤ C * ((H.card : ℝ) * (P.card : ℝ) ^ (1 / 2 : ℝ) +
            (P.card : ℝ) * (H.card : ℝ) ^ (1 / 2 : ℝ) + (k : ℝ) * (H.card : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_const_pointPlaneIncidences_le_beck
  refine ⟨C, hC, fun hdim P H k hH hk ↦ ?_⟩
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]; exact h hdim P H k hH hk

/-- Asymmetric regime $|P| \le |H|$ of the real three-space point–plane incidence bound:
$I(P, H) \le C \left(|H|\,|P|^{1/2} + k\,|H|\right)$. -/
theorem exists_const_pointPlaneIncidences_le_beck_of_card_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V E : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V E] [FiniteDimensional ℝ V],
        Module.finrank ℝ V = 3 → ∀ (P : Finset E) (H : Finset (AffineSubspace ℝ E)) (k : ℕ),
          P.card ≤ H.card → (∀ π ∈ H, Module.finrank ℝ π.direction = 2) →
          (∀ ℓ : AffineSubspace ℝ E,
            Module.finrank ℝ ℓ.direction = 1 → pointLineIncidences P {ℓ} ≤ k) →
          (pointLineIncidences P H : ℝ) ≤
            C * ((H.card : ℝ) * Real.sqrt (P.card : ℝ) + (k : ℝ) * (H.card : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_const_pointPlaneIncidences_le_beck
  refine ⟨2 * C, by positivity, fun hdim P H k hle hH hk ↦ ?_⟩
  have hpq : (P.card : ℝ) ≤ (H.card : ℝ) := Nat.cast_le.mpr hle
  have hp0 : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ (H.card : ℝ) := Nat.cast_nonneg _
  have hdom_sq : ((P.card : ℝ) * Real.sqrt (H.card : ℝ)) ^ 2 ≤
      ((H.card : ℝ) * Real.sqrt (P.card : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hq0, Real.sq_sqrt hp0]; nlinarith [mul_nonneg hp0 hq0]
  have hdom : (P.card : ℝ) * Real.sqrt (H.card : ℝ) ≤
      (H.card : ℝ) * Real.sqrt (P.card : ℝ) := by
    nlinarith [show 0 ≤ (H.card : ℝ) * Real.sqrt (P.card : ℝ) by positivity]
  have hsum : (H.card : ℝ) * Real.sqrt (P.card : ℝ) + (P.card : ℝ) * Real.sqrt (H.card : ℝ) +
      (k : ℝ) * (H.card : ℝ) ≤
      2 * ((H.card : ℝ) * Real.sqrt (P.card : ℝ) + (k : ℝ) * (H.card : ℝ)) := by
    linarith [show (0 : ℝ) ≤ (k : ℝ) * (H.card : ℝ) by positivity]
  linarith [mul_le_mul_of_nonneg_left hsum hC.le, h hdim P H k hH hk]

/-- Specialization of the Beck-based point–plane incidence bound to `EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_const_pointPlaneIncidences_euclidean3_le_beck :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset (EuclideanSpace ℝ (Fin 3)))
      (H : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))) (k : ℕ),
      (∀ π ∈ H, Module.finrank ℝ π.direction = 2) →
      (∀ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)),
        Module.finrank ℝ ℓ.direction = 1 → pointLineIncidences P {ℓ} ≤ k) →
      (pointLineIncidences P H : ℝ) ≤ C * ((H.card : ℝ) * Real.sqrt (P.card : ℝ) +
        (P.card : ℝ) * Real.sqrt (H.card : ℝ) + (k : ℝ) * (H.card : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_const_pointPlaneIncidences_le_beck.{0, 0}
  exact ⟨C, hC, h (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))⟩

/-- Real-power (`rpow (1 / 2 : ℝ)`) specialization on `EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_const_pointPlaneIncidences_euclidean3_rpow_le_beck :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset (EuclideanSpace ℝ (Fin 3)))
      (H : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))) (k : ℕ),
      (∀ π ∈ H, Module.finrank ℝ π.direction = 2) →
      (∀ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)),
        Module.finrank ℝ ℓ.direction = 1 → pointLineIncidences P {ℓ} ≤ k) →
      (pointLineIncidences P H : ℝ) ≤ C * ((H.card : ℝ) * (P.card : ℝ) ^ (1 / 2 : ℝ) +
        (P.card : ℝ) * (H.card : ℝ) ^ (1 / 2 : ℝ) + (k : ℝ) * (H.card : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_const_pointPlaneIncidences_rpow_le_beck.{0, 0}
  exact ⟨C, hC, h (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))⟩

/-- Specialization of the Beck-based point–plane incidence bound to `ℝ × ℝ × ℝ`. -/
theorem exists_const_pointPlaneIncidences_prod3_le_beck :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset (ℝ × ℝ × ℝ))
      (H : Finset (AffineSubspace ℝ (ℝ × ℝ × ℝ))) (k : ℕ),
      (∀ π ∈ H, Module.finrank ℝ π.direction = 2) →
      (∀ ℓ : AffineSubspace ℝ (ℝ × ℝ × ℝ),
        Module.finrank ℝ ℓ.direction = 1 → pointLineIncidences P {ℓ} ≤ k) →
      (pointLineIncidences P H : ℝ) ≤ C * ((H.card : ℝ) * Real.sqrt (P.card : ℝ) +
        (P.card : ℝ) * Real.sqrt (H.card : ℝ) + (k : ℝ) * (H.card : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_const_pointPlaneIncidences_le_beck.{0, 0}
  exact ⟨C, hC, h (by rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self])⟩

/-- Real-power (`rpow (1 / 2 : ℝ)`) specialization on Cartesian three-space `ℝ × ℝ × ℝ`. -/
theorem exists_const_pointPlaneIncidences_prod3_rpow_le_beck :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset (ℝ × ℝ × ℝ))
      (H : Finset (AffineSubspace ℝ (ℝ × ℝ × ℝ))) (k : ℕ),
      (∀ π ∈ H, Module.finrank ℝ π.direction = 2) →
      (∀ ℓ : AffineSubspace ℝ (ℝ × ℝ × ℝ),
        Module.finrank ℝ ℓ.direction = 1 → pointLineIncidences P {ℓ} ≤ k) →
      (pointLineIncidences P H : ℝ) ≤ C * ((H.card : ℝ) * (P.card : ℝ) ^ (1 / 2 : ℝ) +
        (P.card : ℝ) * (H.card : ℝ) ^ (1 / 2 : ℝ) + (k : ℝ) * (H.card : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_const_pointPlaneIncidences_rpow_le_beck.{0, 0}
  exact ⟨C, hC, h (by rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self])⟩

/-! ### 5. Intended-Domain Non-Vacuity Witness (Standard Tetrahedron in `ℝ³`) -/

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 3)`: the four affinely independent vertices
`{0, e₀, e₁, e₂}` of the standard simplex (`P.card = 4`, spanning all of `ℝ³`) and their four face
planes (`H.card = 4`) satisfy `Module.finrank ℝ π.direction = 2` for every `π ∈ H`,
`pointLineIncidences P {ℓ} ≤ 2` for every affine line `ℓ`, and `pointLineIncidences P H = 12`. -/
theorem exists_tetrahedron_pointPlaneIncidences_witness :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 3)))
      (H : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))),
      P.card = 4 ∧ H.card = 4 ∧ affineSpan ℝ (P : Set (EuclideanSpace ℝ (Fin 3))) = ⊤ ∧
        (∀ π ∈ H, Module.finrank ℝ π.direction = 2) ∧
        (∀ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)),
          Module.finrank ℝ ℓ.direction = 1 → pointLineIncidences P {ℓ} ≤ 2) ∧
        pointLineIncidences P H = 12 := by
  classical
  let v : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    Fin.cases 0 fun i : Fin 3 ↦ EuclideanSpace.single i (1 : ℝ)
  have haff : AffineIndependent ℝ v := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ v 0, Fintype.linearIndependent_iff]
    intro g hg ⟨j, hj⟩; obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hj
    have hcoord := congrFun (congrArg WithLp.ofLp hg) i
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_zero, Finset.sum_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hcoord
    have hsum : ∑ x : {x : Fin 4 // x ≠ 0},
        g x * (WithLp.ofLp (v x.1 -ᵥ v 0)) i = g ⟨i.succ, Fin.succ_ne_zero i⟩ := by
      rw [Finset.sum_eq_single ⟨i.succ, Fin.succ_ne_zero i⟩]
      · simp [v]
      · intro ⟨k, hk⟩ _ hne; obtain ⟨m, rfl⟩ := Fin.eq_succ_of_ne_zero hk
        simp [v, show m ≠ i from fun h ↦ hne (Subtype.ext (congrArg Fin.succ h))]
      · intro habs; exact (habs (Finset.mem_univ _)).elim
    linarith
  let P : Finset (EuclideanSpace ℝ (Fin 3)) := Finset.univ.image v
  let face : Fin 4 → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) := fun i ↦
    affineSpan ℝ (((Finset.univ.erase i).image v : Finset _) : Set _)
  let H : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) := Finset.univ.image face
  have hP_card : P.card = 4 := by
    rw [Finset.card_image_of_injective _ haff.injective, Finset.card_univ, Fintype.card_fin]
  have hface_dim : ∀ i : Fin 4, Module.finrank ℝ (face i).direction = 2 := fun i ↦ by
    rw [direction_affineSpan]; exact haff.finrank_vectorSpan_image_finset (by simp)
  have hspan_top : affineSpan ℝ (P : Set (EuclideanSpace ℝ (Fin 3))) = ⊤ := by
    have hvs : vectorSpan ℝ (Set.range v) = ⊤ :=
      haff.vectorSpan_eq_top_of_card_eq_finrank_add_one
        (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
    have hrng : (P : Set (EuclideanSpace ℝ (Fin 3))) = Set.range v := by simp [P]
    have hv0 : v 0 ∈ affineSpan ℝ (P : Set (EuclideanSpace ℝ (Fin 3))) :=
      subset_affineSpan ℝ _ (by simp [P])
    rw [eq_top_iff]; intro x _
    have hxdir : x -ᵥ v 0 ∈ (affineSpan ℝ (P : Set (EuclideanSpace ℝ (Fin 3)))).direction := by
      rw [direction_affineSpan, hrng, hvs]; trivial
    simpa [vsub_vadd] using vadd_mem_of_mem_direction hxdir hv0
  have hv_mem_face : ∀ i j : Fin 4, v j ∈ face i ↔ j ≠ i := fun i j ↦ by
    refine ⟨fun hmem heq ↦ ?_, fun hne ↦ subset_affineSpan ℝ _
      (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩,
        rfl⟩))⟩
    subst heq
    have hsub : (P : Set (EuclideanSpace ℝ (Fin 3))) ⊆ (face j : Set _) := fun x hx ↦ by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      by_cases hkj : k = j
      · exact hkj ▸ hmem
      · exact subset_affineSpan ℝ _ (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩, rfl⟩))
    have hfeq : face j = ⊤ := top_unique (hspan_top ▸ affineSpan_le.mpr hsub)
    have h3 : Module.finrank ℝ (face j).direction = 3 := by
      rw [hfeq, direction_top, finrank_top, finrank_euclideanSpace_fin]
    linarith [hface_dim j]
  have hface_inj : Function.Injective face := fun i j hij ↦ by
    by_contra hne; exact (hv_mem_face i i).mp (hij ▸ (hv_mem_face j i).mpr hne) rfl
  have hH_card : H.card = 4 := by
    rw [Finset.card_image_of_injective _ hface_inj, Finset.card_univ, Fintype.card_fin]
  have hcol_le : ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
      S ⊆ P → Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 3))) → S.card ≤ 2 := fun S hSP hcol ↦ by
    let idx : Finset (Fin 4) := Finset.univ.filter fun i ↦ v i ∈ S
    have himg : idx.image v = S := by
      ext x; constructor
      · intro hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hi).2
      · intro hx; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hSP hx)
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩, rfl⟩
    have hcard_idx : idx.card = S.card := by
      rw [← himg, Finset.card_image_of_injective _ haff.injective]
    by_contra! hgt
    have hfin_vs :
        Module.finrank ℝ (vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))) = idx.card - 1 := by
      rw [← himg]; exact haff.finrank_vectorSpan_image_finset (by omega)
    have := hcol.finrank_le_one; omega
  have hinc : pointLineIncidences P H = 12 := by
    rw [pointLineIncidences_eq_sum_lines]; dsimp only [H]
    rw [Finset.sum_image fun _ _ _ _ h ↦ hface_inj h]
    have h3 : ∀ i : Fin 4, (P.filter (· ∈ face i)).card = 3 := fun i ↦ by
      have hfeq : P.filter (· ∈ face i) = (Finset.univ.erase i).image v := by
        ext x; constructor
        · intro hx; obtain ⟨hxP, hxf⟩ := Finset.mem_filter.mp hx
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hxP
          exact Finset.mem_image.mpr
            ⟨j, Finset.mem_erase.mpr ⟨(hv_mem_face i j).mp hxf, Finset.mem_univ j⟩, rfl⟩
        · intro hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem v (Finset.mem_univ j),
            (hv_mem_face i j).mpr (Finset.mem_erase.mp hj).1⟩
      rw [hfeq, Finset.card_image_of_injective _ haff.injective]; simp
    simp [h3]
  refine ⟨P, H, hP_card, hH_card, hspan_top, ?_, ?_, hinc⟩
  · intro π hπ; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hπ; exact hface_dim i
  · intro ℓ hℓ; exact pointLineIncidences_singleton_le_of_collinear hcol_le hℓ

end Papers.arxiv_1911_03401

module

public import Papers.arxiv_1911_03401.AffineEnergy

import Mathlib.Tactic.Positivity

/-!
# Non-Trivial Rooted Quadrangles and Affine Energy

Formalizes the geometry of non-trivial quadrangles rooted on the `y`-axis and the line at
infinity in `F × F`, their exact equivalence with non-collinear affine-group energy quadruples
in `F ≃ᵃ[F] F`, and the resulting upper bounds on `|𝒬(P)|` from Sections 2 and 3 of Giorgis
Petridis, Oliver Roche-Newton, Misha Rudnev, and Audie Warren, *An Energy Bound in the Affine
Group* (`main.tex`).

## Main declarations

- **Rooted quadrangle predicates**:
  `IsRootedQuadrangle`, `isRootedQuadrangle_def`, `isRootedQuadrangle_iff`,
  `IsRootedQuadrangle.fst_ne_zero`, `IsProjRootedQuadrangle`, `isProjRootedQuadrangle_def`,
  `isProjRootedQuadrangle_iff`, `isRootedQuadrangle_implies_isProjRootedQuadrangle`,
  `IsProjRootedQuadrangle.ne_left_right`.
- **Quadrangle sets and off-`y`-axis preimages**:
  `rootedQuadrangles`, `projRootedQuadrangles`, `offYAxisPreimage`,
  `nonCollinearAffineQuadruples`, `_def`/`@[simp, grind =]` APIs, monotonicity, and
  `map_toPoint_offYAxisPreimage`, `card_offYAxisPreimage_eq`.
- **Quadrangle–energy equivalence**:
  `isProjRootedQuadrangle_toPoint_of_inv_mul_eq`, `isRootedQuadrangle_toPoint_of_inv_mul_eq`,
  `inv_mul_eq_of_isProjRootedQuadrangle_toPoint`, `inv_mul_eq_of_isRootedQuadrangle_toPoint`,
  `isProjRootedQuadrangle_toPoint_iff`, `isRootedQuadrangle_toPoint_iff`,
  `card_rootedQuadrangles_le_card_nonCollinear`, `card_rootedQuadrangles_le_affineEnergy`,
  `card_projRootedQuadrangles_eq_card_nonCollinear`, `card_projRootedQuadrangles_le_affineEnergy`.
- **Quadrangle upper bounds and witnesses**:
  `exists_const_card_rootedQuadrangles_le`, `exists_const_card_projRootedQuadrangles_le`,
  `exists_const_card_rootedQuadrangles_le_of_sqrt`,
  `exists_const_card_rootedQuadrangles_le_of_sqrt_charZero`,
  `quadrangle_rat_witness`, `vertical_rectangle_rat_separation`.

## Source correspondence

- `main.tex`, Section 2 (lines 202–243) & Section 3 (lines 441–460):
  - Definition of `𝒬(P)` (line 202): `IsRootedQuadrangle`, `IsProjRootedQuadrangle`,
    `rootedQuadrangles`, `projRootedQuadrangles`.
  - Equivalence with non-collinear energy quadruples (lines 233, 441–460):
    `isProjRootedQuadrangle_toPoint_iff`, `card_projRootedQuadrangles_eq_card_nonCollinear`,
    `card_rootedQuadrangles_le_affineEnergy`.
  -  (lines 235–239) and `√|P|` remark (line 241):
    `exists_const_card_rootedQuadrangles_le`, `exists_const_card_projRootedQuadrangles_le`,
    `exists_const_card_rootedQuadrangles_le_of_sqrt`,
    `exists_const_card_rootedQuadrangles_le_of_sqrt_charZero`.

## Formalization Notes

- Two discrepancies near  in `main.tex`:
  1. Line 237 prints `|\mathcal{Q}(P)| \leq m^{1/2}|P|^{5/2} + M|P|^2` with `\leq` instead of
     `\ll` (omitting the implicit absolute constant from , which can exceed
     `1`, e.g. over `ZMod 241` with `|H| = 120`, `|D| = 22` in `Errata.lean`; see
     `README.md#formalization-notes`).
     Repaired via explicit `K > 0` in `exists_const_card_rootedQuadrangles_le` and
     `exists_const_card_projRootedQuadrangles_le`.
  2. Line 202 requires `gu` and `hv` to have the same finite `y`-intercept, whereas line 233
     claims equality `|\mathcal{Q}(P)| = |Q_{\mathrm{non\text{-}col}}(P)|`. Vertical pairs
     `g.1 = u.1, h.1 = v.1` (e.g. `(1, 0), (2, 0), (1, 1), (2, 1)` in
     `vertical_rectangle_rat_separation`) satisfy `g⁻¹ * h = u⁻¹ * v` and meet on `l_y`
     at `[0 : 1 : 0] ∈ l_y ∩ l_∞` rather than at `(0, y₀)`. Thus `rootedQuadrangles` gives `≤`
     while `projRootedQuadrangles` gives exact equality.
-/

public section

namespace Papers.arxiv_1911_03401

open scoped Affine

/-! ### 1. Planar Line Geometry and Rooted Quadrangle Predicates -/

section QuadranglePredicates

open AffineSubspace

variable {F : Type*} [Field F]

private lemma collinear_iff_exists_line (s : Set (F × F)) :
    Collinear F s ↔
      (∃ c : F, ∀ p ∈ s, p.1 = c) ∨ (∃ m b : F, ∀ p ∈ s, p.2 = m * p.1 + b) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  constructor
  · rintro ⟨p₀, v, hv⟩
    by_cases hv1 : v.1 = 0
    · refine Or.inl ⟨p₀.1, fun p hp ↦ ?_⟩
      obtain ⟨r, rfl⟩ := hv p hp; simp [hv1]
    · refine Or.inr ⟨v.2 / v.1, p₀.2 - v.2 / v.1 * p₀.1, fun p hp ↦ ?_⟩
      obtain ⟨r, rfl⟩ := hv p hp
      simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.fst_add,
        Prod.smul_fst]
      field_simp [hv1]; ring
  · rintro (⟨c, hc⟩ | ⟨m, b, hmb⟩)
    · exact ⟨(c, 0), (0, 1), fun p hp ↦ ⟨p.2, Prod.ext (by simp [hc p hp]) (by simp)⟩⟩
    · exact ⟨(0, b), (1, m), fun p hp ↦ ⟨p.1, Prod.ext (by simp) (by simp [hmb p hp]; ring)⟩⟩

private lemma collinear_triple_iff_det {a b c : F × F} :
    Collinear F ({a, b, c} : Set (F × F)) ↔
      (b.1 - a.1) * (c.2 - a.2) = (b.2 - a.2) * (c.1 - a.1) := by
  rw [collinear_iff_exists_line]
  constructor
  · rintro (⟨k, hk⟩ | ⟨m, r, hmr⟩)
    · rw [hk a (by simp), hk b (by simp), hk c (by simp)]; ring
    · rw [hmr a (by simp), hmr b (by simp), hmr c (by simp)]; ring
  · intro hdet
    by_cases hba : b.1 = a.1
    · by_cases hba2 : b.2 = a.2
      · have hab : a = b := Prod.ext hba.symm hba2.symm
        subst hab
        rw [show ({a, a, c} : Set (F × F)) = {a, c} by ext p; simp]
        exact (collinear_iff_exists_line _).mp (collinear_pair F a c)
      · have hca : c.1 = a.1 := by
          have hz : (b.2 - a.2) * (c.1 - a.1) = 0 := by rw [← hdet, hba, sub_self, zero_mul]
          exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hba2))
        refine Or.inl ⟨a.1, fun p hp ↦ ?_⟩
        rcases hp with rfl | rfl | rfl <;> first | rfl | exact hba | exact hca
    · refine Or.inr ⟨(b.2 - a.2) / (b.1 - a.1),
        a.2 - (b.2 - a.2) / (b.1 - a.1) * a.1, fun p hp ↦ ?_⟩
      have hdiff : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hba
      rcases hp with rfl | rfl | rfl
      · ring
      · field_simp [hdiff]; ring
      · field_simp [hdiff]; linear_combination hdet

private lemma direction_affineSpan_pair_eq_iff {p q r s : F × F} (hpq : p ≠ q) (hrs : r ≠ s) :
    (affineSpan F ({p, q} : Set (F × F))).direction =
        (affineSpan F ({r, s} : Set (F × F))).direction ↔
      (q.1 - p.1) * (s.2 - r.2) = (q.2 - p.2) * (s.1 - r.1) := by
  rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair_rev, vectorSpan_pair_rev]
  have hv0 : q -ᵥ p ≠ (0 : F × F) := vsub_ne_zero.mpr hpq.symm
  have hw0 : s -ᵥ r ≠ (0 : F × F) := vsub_ne_zero.mpr hrs.symm
  constructor
  · intro hdir
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hdir ▸ Submodule.subset_span (Set.mem_singleton (q -ᵥ p)))
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg Prod.snd hc
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, vsub_eq_sub, Prod.fst_sub,
      Prod.snd_sub] at h1 h2
    rw [← h1, ← h2]; ring
  · intro hdet
    have hpair : ∀ {a b : F × F}, a ≠ 0 → b ≠ 0 →
        a.1 * b.2 = a.2 * b.1 → Submodule.span F {a} ≤ Submodule.span F {b} := by
      intro a b ha0 hb0 hab
      rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        Submodule.mem_span_singleton]
      by_cases hb1 : b.1 = 0
      · have hb2 : b.2 ≠ 0 := fun h ↦ hb0 (Prod.ext hb1 h)
        have ha1 : a.1 = 0 :=
          (mul_eq_zero.mp (by rw [hab, hb1, mul_zero])).resolve_right hb2
        exact ⟨a.2 / b.2, Prod.ext (by simp [hb1, ha1])
          (by simp [smul_eq_mul, div_mul_cancel₀ _ hb2])⟩
      · refine ⟨a.1 / b.1, Prod.ext (by simp [smul_eq_mul, div_mul_cancel₀ _ hb1]) ?_⟩
        simp only [Prod.smul_snd, smul_eq_mul]; field_simp [hb1]; linear_combination hab
    have hvw : (q -ᵥ p).1 * (s -ᵥ r).2 = (q -ᵥ p).2 * (s -ᵥ r).1 := by
      simpa [vsub_eq_sub] using hdet
    exact le_antisymm (hpair hv0 hw0 hvw) (hpair hw0 hv0 (by linear_combination -hvw))

private lemma mem_affineSpan_pair_zero_iff {p q : F × F} (hpq : p.1 ≠ q.1) (y₀ : F) :
    ((0 : F), y₀) ∈ affineSpan F ({p, q} : Set (F × F)) ↔
      (q.1 - p.1) * y₀ = q.1 * p.2 - p.1 * q.2 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  have hdiff : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr hpq.symm
  constructor
  · rintro ⟨t, ht⟩
    have h1 := congrArg Prod.fst ht
    have h2 := congrArg Prod.snd ht
    simp only [AffineMap.lineMap_apply_module, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
      Prod.snd_add, Prod.smul_snd] at h1 h2
    linear_combination (q.2 - p.2) * h1 - (q.1 - p.1) * h2
  · intro hy
    refine ⟨-p.1 / (q.1 - p.1), Prod.ext ?_ ?_⟩
    · simp only [AffineMap.lineMap_apply_module, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp [hdiff]; ring
    · simp only [AffineMap.lineMap_apply_module, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp [hdiff]; linear_combination -hy

private lemma collinear_of_parallel_mem_span {a b c d x y : F × F}
    (hdir : (affineSpan F ({a, b} : Set (F × F))).direction =
      (affineSpan F ({c, d} : Set (F × F))).direction)
    (ha : a ∈ affineSpan F ({x, y} : Set (F × F)))
    (hb : b ∈ affineSpan F ({x, y} : Set (F × F)))
    (hcd : c ∈ affineSpan F ({x, y} : Set (F × F)) ∨ d ∈ affineSpan F ({x, y} : Set (F × F))) :
    Collinear F ({a, b, c, d} : Set (F × F)) := by
  have hle_cd : (affineSpan F ({c, d} : Set (F × F))).direction ≤
      (affineSpan F ({x, y} : Set (F × F))).direction := by
    rw [← hdir]
    exact direction_le (affineSpan_le.mpr fun p hp ↦ by rcases hp with rfl | rfl <;> assumption)
  have hmem_cd : c ∈ affineSpan F ({x, y} : Set (F × F)) ∧
      d ∈ affineSpan F ({x, y} : Set (F × F)) := by
    rcases hcd with hc | hd
    · refine ⟨hc, ?_⟩
      have hvec : d -ᵥ c ∈ (affineSpan F ({x, y} : Set (F × F))).direction := hle_cd <| by
        rw [direction_affineSpan]
        exact vsub_mem_vectorSpan F (Set.mem_insert_of_mem _ (Set.mem_singleton _))
          (Set.mem_insert _ _)
      simpa [vsub_vadd] using vadd_mem_of_mem_direction hvec hc
    · refine ⟨?_, hd⟩
      have hvec : c -ᵥ d ∈ (affineSpan F ({x, y} : Set (F × F))).direction := hle_cd <| by
        rw [direction_affineSpan]
        exact vsub_mem_vectorSpan F (Set.mem_insert _ _)
          (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      simpa [vsub_vadd] using vadd_mem_of_mem_direction hvec hd
  have hspan : Collinear F (affineSpan F ({x, y} : Set (F × F)) : Set (F × F)) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨x, y -ᵥ x, fun p hp ↦ ?_⟩
    change p ∈ affineSpan F ({x, y} : Set (F × F)) at hp
    rw [← vsub_vadd p x, vadd_left_mem_affineSpan_pair] at hp
    obtain ⟨r, hr⟩ := hp; exact ⟨r, by rw [hr, vsub_vadd]⟩
  exact hspan.subset fun p hp ↦ by
    rcases hp with rfl | rfl | rfl | rfl <;>
      first | exact ha | exact hb | exact hmem_cd.1 | exact hmem_cd.2

/-- Predicate asserting that `(g, h, u, v)` is a non-trivial rooted quadrangle in `F × F`:
the four points are not collinear, the lines `gh` and `uv` exist and are parallel, and the
lines `gu` and `hv` are non-vertical with a common finite `y`-intercept `(0, y₀)`. -/
def IsRootedQuadrangle (g h u v : F × F) : Prop :=
  ¬ Collinear F ({g, h, u, v} : Set (F × F)) ∧
    g ≠ h ∧ u ≠ v ∧
    (affineSpan F ({g, h} : Set (F × F))).direction =
      (affineSpan F ({u, v} : Set (F × F))).direction ∧
    g.1 ≠ u.1 ∧ h.1 ≠ v.1 ∧
    ∃ y₀ : F, (0, y₀) ∈ affineSpan F ({g, u} : Set (F × F)) ∧
      (0, y₀) ∈ affineSpan F ({h, v} : Set (F × F))

/-- Explicit definition of `IsRootedQuadrangle`. -/
theorem isRootedQuadrangle_def (g h u v : F × F) :
    IsRootedQuadrangle g h u v =
      (¬ Collinear F ({g, h, u, v} : Set (F × F)) ∧ g ≠ h ∧ u ≠ v ∧
        (affineSpan F ({g, h} : Set (F × F))).direction =
          (affineSpan F ({u, v} : Set (F × F))).direction ∧ g.1 ≠ u.1 ∧ h.1 ≠ v.1 ∧
        ∃ y₀ : F, (0, y₀) ∈ affineSpan F ({g, u} : Set (F × F)) ∧
          (0, y₀) ∈ affineSpan F ({h, v} : Set (F × F))) := by rfl

@[simp, grind =]
theorem isRootedQuadrangle_iff (g h u v : F × F) :
    IsRootedQuadrangle g h u v ↔
      ¬ Collinear F ({g, h, u, v} : Set (F × F)) ∧ g ≠ h ∧ u ≠ v ∧
        (affineSpan F ({g, h} : Set (F × F))).direction =
          (affineSpan F ({u, v} : Set (F × F))).direction ∧ g.1 ≠ u.1 ∧ h.1 ≠ v.1 ∧
        ∃ y₀ : F, (0, y₀) ∈ affineSpan F ({g, u} : Set (F × F)) ∧
          (0, y₀) ∈ affineSpan F ({h, v} : Set (F × F)) := by rfl

/-- Projective variant of `IsRootedQuadrangle`, allowing `gu` and `hv` either to share a finite
`y`-intercept `(0, y₀)` or to be both vertical (`g.1 = u.1 ∧ h.1 = v.1`). -/
def IsProjRootedQuadrangle (g h u v : F × F) : Prop :=
  ¬ Collinear F ({g, h, u, v} : Set (F × F)) ∧
    g ≠ h ∧ u ≠ v ∧
    (affineSpan F ({g, h} : Set (F × F))).direction =
      (affineSpan F ({u, v} : Set (F × F))).direction ∧
    ((g.1 ≠ u.1 ∧ h.1 ≠ v.1 ∧
      ∃ y₀ : F, (0, y₀) ∈ affineSpan F ({g, u} : Set (F × F)) ∧
        (0, y₀) ∈ affineSpan F ({h, v} : Set (F × F))) ∨
      (g.1 = u.1 ∧ h.1 = v.1))

/-- Explicit definition of `IsProjRootedQuadrangle`. -/
theorem isProjRootedQuadrangle_def (g h u v : F × F) :
    IsProjRootedQuadrangle g h u v =
      (¬ Collinear F ({g, h, u, v} : Set (F × F)) ∧ g ≠ h ∧ u ≠ v ∧
        (affineSpan F ({g, h} : Set (F × F))).direction =
          (affineSpan F ({u, v} : Set (F × F))).direction ∧
        ((g.1 ≠ u.1 ∧ h.1 ≠ v.1 ∧
          ∃ y₀ : F, (0, y₀) ∈ affineSpan F ({g, u} : Set (F × F)) ∧
            (0, y₀) ∈ affineSpan F ({h, v} : Set (F × F))) ∨ (g.1 = u.1 ∧ h.1 = v.1))) := by rfl

@[simp, grind =]
theorem isProjRootedQuadrangle_iff (g h u v : F × F) :
    IsProjRootedQuadrangle g h u v ↔
      ¬ Collinear F ({g, h, u, v} : Set (F × F)) ∧ g ≠ h ∧ u ≠ v ∧
        (affineSpan F ({g, h} : Set (F × F))).direction =
          (affineSpan F ({u, v} : Set (F × F))).direction ∧
        ((g.1 ≠ u.1 ∧ h.1 ≠ v.1 ∧
          ∃ y₀ : F, (0, y₀) ∈ affineSpan F ({g, u} : Set (F × F)) ∧
            (0, y₀) ∈ affineSpan F ({h, v} : Set (F × F))) ∨
          (g.1 = u.1 ∧ h.1 = v.1)) := by rfl

/-- Every affine rooted quadrangle is a projective rooted quadrangle. -/
theorem isRootedQuadrangle_implies_isProjRootedQuadrangle {g h u v : F × F}
    (hq : IsRootedQuadrangle g h u v) : IsProjRootedQuadrangle g h u v := by
  exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, Or.inl hq.2.2.2.2⟩

/-- Every affine rooted quadrangle automatically avoids the `y`-axis `x = 0` at all four
vertices (otherwise non-collinearity fails). -/
theorem IsRootedQuadrangle.fst_ne_zero {g h u v : F × F}
    (hq : IsRootedQuadrangle g h u v) :
    g.1 ≠ 0 ∧ h.1 ≠ 0 ∧ u.1 ≠ 0 ∧ v.1 ≠ 0 := by
  obtain ⟨hncol, -, -, hdir, hgu, hhv, y₀, hygu, hyhv⟩ := hq
  have hygu_eq := (mem_affineSpan_pair_zero_iff hgu y₀).mp hygu
  have hyhv_eq := (mem_affineSpan_pair_zero_iff hhv y₀).mp hyhv
  have hfst_left : ∀ {p q : F × F}, p.1 ≠ q.1 → (q.1 - p.1) * y₀ = q.1 * p.2 - p.1 * q.2 →
      p.1 = 0 → (0, y₀) = p := fun {p q} hpq hy hp0 ↦ by
    have hq0 : q.1 ≠ 0 := fun h ↦ hpq (hp0.trans h.symm)
    rw [hp0, sub_zero, zero_mul, sub_zero] at hy
    exact Prod.ext hp0.symm (mul_left_cancel₀ hq0 hy)
  have hfst_right : ∀ {p q : F × F}, p.1 ≠ q.1 → (q.1 - p.1) * y₀ = q.1 * p.2 - p.1 * q.2 →
      q.1 = 0 → (0, y₀) = q := fun {p q} hpq hy hq0 ↦ by
    have hp0 : p.1 ≠ 0 := fun h ↦ hpq (h.trans hq0.symm)
    rw [hq0, zero_sub, zero_mul, zero_sub] at hy
    have hq2 : y₀ = q.2 :=
      mul_left_cancel₀ (neg_ne_zero.mpr hp0) (by rw [hy, neg_mul])
    exact Prod.ext hq0.symm hq2
  refine ⟨fun hg0 ↦ hncol ?_, fun hh0 ↦ hncol ?_, fun hu0 ↦ hncol ?_, fun hv0 ↦ hncol ?_⟩
  · exact collinear_of_parallel_mem_span hdir
      ((hfst_left hgu hygu_eq hg0) ▸ hyhv) (left_mem_affineSpan_pair F h v)
      (Or.inr (right_mem_affineSpan_pair F h v))
  · exact collinear_of_parallel_mem_span hdir
      (left_mem_affineSpan_pair F g u) ((hfst_left hhv hyhv_eq hh0) ▸ hygu)
      (Or.inl (right_mem_affineSpan_pair F g u))
  · exact (collinear_of_parallel_mem_span hdir.symm
      ((hfst_right hgu hygu_eq hu0) ▸ hyhv) (right_mem_affineSpan_pair F h v)
      (Or.inr (left_mem_affineSpan_pair F h v))).subset
      (by intro p hp; rcases hp with rfl | rfl | rfl | rfl <;> simp)
  · exact (collinear_of_parallel_mem_span hdir.symm
      (right_mem_affineSpan_pair F g u) ((hfst_right hhv hyhv_eq hv0) ▸ hygu)
      (Or.inl (left_mem_affineSpan_pair F g u))).subset
      (by intro p hp; rcases hp with rfl | rfl | rfl | rfl <;> simp)

/-- In any projective rooted quadrangle `(g, h, u, v)`, `(g, u)` and `(h, v)` are distinct. -/
theorem IsProjRootedQuadrangle.ne_left_right {g h u v : F × F}
    (hq : IsProjRootedQuadrangle g h u v) : g ≠ u ∧ h ≠ v := by
  obtain ⟨hncol, -, -, hdir, -⟩ := hq
  refine ⟨fun hgu ↦ hncol ?_, fun hhv ↦ hncol ?_⟩
  · exact collinear_of_parallel_mem_span hdir
      (left_mem_affineSpan_pair F g h) (right_mem_affineSpan_pair F g h)
      (Or.inl (hgu ▸ left_mem_affineSpan_pair F g h))
  · exact collinear_of_parallel_mem_span hdir
      (left_mem_affineSpan_pair F g h) (right_mem_affineSpan_pair F g h)
      (Or.inr (hhv ▸ right_mem_affineSpan_pair F g h))

end QuadranglePredicates

/-! ### 2. Quadrangle Sets, Off-`y`-Axis Preimages, and Non-Collinear Quadruples -/

section QuadrangleSets

open Finset

variable {F : Type*} [Field F]

/-- The finite set `𝒬(P)` of non-trivial rooted quadrangles `((g, h), (u, v))` with vertices in
`P ⊆ F × F`. -/
noncomputable def rootedQuadrangles (P : Finset (F × F)) :
    Finset (((F × F) × (F × F)) × ((F × F) × (F × F))) :=
  @Finset.filter _
    (fun q : ((F × F) × (F × F)) × ((F × F) × (F × F)) ↦
      IsRootedQuadrangle q.1.1 q.1.2 q.2.1 q.2.2)
    (Classical.decPred _) ((P ×ˢ P) ×ˢ (P ×ˢ P))

/-- Explicit definition of `rootedQuadrangles`. -/
theorem rootedQuadrangles_def (P : Finset (F × F)) :
    rootedQuadrangles P = @Finset.filter _
      (fun q : ((F × F) × (F × F)) × ((F × F) × (F × F)) ↦
        IsRootedQuadrangle q.1.1 q.1.2 q.2.1 q.2.2)
      (Classical.decPred _) ((P ×ˢ P) ×ˢ (P ×ˢ P)) := by rfl

@[simp, grind =]
theorem mem_rootedQuadrangles_iff {P : Finset (F × F)}
    {q : ((F × F) × (F × F)) × ((F × F) × (F × F))} :
    q ∈ rootedQuadrangles P ↔ q.1.1 ∈ P ∧ q.1.2 ∈ P ∧ q.2.1 ∈ P ∧ q.2.2 ∈ P ∧
      IsRootedQuadrangle q.1.1 q.1.2 q.2.1 q.2.2 := by
  classical
  rw [rootedQuadrangles_def, Finset.filter_congr_decidable _ _ (Classical.decPred _)]
  simp [and_assoc]

@[simp, grind =]
theorem rootedQuadrangles_empty : rootedQuadrangles (∅ : Finset (F × F)) = ∅ := by ext; simp

/-- Monotonicity of `rootedQuadrangles`. -/
@[gcongr]
theorem rootedQuadrangles_mono {P₁ P₂ : Finset (F × F)} (hP : P₁ ⊆ P₂) :
    rootedQuadrangles P₁ ⊆ rootedQuadrangles P₂ := fun _ hq ↦ by
  simp only [mem_rootedQuadrangles_iff] at hq ⊢
  exact ⟨hP hq.1, hP hq.2.1, hP hq.2.2.1, hP hq.2.2.2.1, hq.2.2.2.2⟩

/-- The finite set of projective non-trivial rooted quadrangles `((g, h), (u, v))` in `P`. -/
noncomputable def projRootedQuadrangles (P : Finset (F × F)) :
    Finset (((F × F) × (F × F)) × ((F × F) × (F × F))) :=
  @Finset.filter _
    (fun q : ((F × F) × (F × F)) × ((F × F) × (F × F)) ↦
      IsProjRootedQuadrangle q.1.1 q.1.2 q.2.1 q.2.2)
    (Classical.decPred _) ((P ×ˢ P) ×ˢ (P ×ˢ P))

/-- Explicit definition of `projRootedQuadrangles`. -/
theorem projRootedQuadrangles_def (P : Finset (F × F)) :
    projRootedQuadrangles P = @Finset.filter _
      (fun q : ((F × F) × (F × F)) × ((F × F) × (F × F)) ↦
        IsProjRootedQuadrangle q.1.1 q.1.2 q.2.1 q.2.2)
      (Classical.decPred _) ((P ×ˢ P) ×ˢ (P ×ˢ P)) := by rfl

@[simp, grind =]
theorem mem_projRootedQuadrangles_iff {P : Finset (F × F)}
    {q : ((F × F) × (F × F)) × ((F × F) × (F × F))} :
    q ∈ projRootedQuadrangles P ↔ q.1.1 ∈ P ∧ q.1.2 ∈ P ∧ q.2.1 ∈ P ∧ q.2.2 ∈ P ∧
      IsProjRootedQuadrangle q.1.1 q.1.2 q.2.1 q.2.2 := by
  classical
  rw [projRootedQuadrangles_def, Finset.filter_congr_decidable _ _ (Classical.decPred _)]
  simp [and_assoc]

@[simp, grind =]
theorem projRootedQuadrangles_empty :
    projRootedQuadrangles (∅ : Finset (F × F)) = ∅ := by ext; simp

/-- Monotonicity of `projRootedQuadrangles`. -/
@[gcongr]
theorem projRootedQuadrangles_mono {P₁ P₂ : Finset (F × F)} (hP : P₁ ⊆ P₂) :
    projRootedQuadrangles P₁ ⊆ projRootedQuadrangles P₂ := fun _ hq ↦ by
  simp only [mem_projRootedQuadrangles_iff] at hq ⊢
  exact ⟨hP hq.1, hP hq.2.1, hP hq.2.2.1, hP hq.2.2.2.1, hq.2.2.2.2⟩

/-- Every affine rooted quadrangle in `P` belongs to `projRootedQuadrangles P`. -/
theorem rootedQuadrangles_subset_projRootedQuadrangles (P : Finset (F × F)) :
    rootedQuadrangles P ⊆ projRootedQuadrangles P := fun _ hq ↦ by
  simp only [mem_rootedQuadrangles_iff, mem_projRootedQuadrangles_iff] at hq ⊢
  exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1,
    isRootedQuadrangle_implies_isProjRootedQuadrangle hq.2.2.2.2⟩

/-- Canonical preimage of `P ⊆ F × F` under `toPoint`. -/
noncomputable def offYAxisPreimage (P : Finset (F × F)) : Finset (F ≃ᵃ[F] F) :=
  P.preimage toPoint toPoint.injective.injOn

/-- Explicit definition of `offYAxisPreimage` via `Finset.preimage`. -/
theorem offYAxisPreimage_def (P : Finset (F × F)) :
    offYAxisPreimage P =
      P.preimage toPoint toPoint.injective.injOn := by rfl

@[simp, grind =]
theorem mem_offYAxisPreimage_iff {P : Finset (F × F)} {g : F ≃ᵃ[F] F} :
    g ∈ offYAxisPreimage P ↔ toPoint g ∈ P := by
  rw [offYAxisPreimage_def]; exact Finset.mem_preimage

@[simp, grind =]
theorem offYAxisPreimage_empty :
    offYAxisPreimage (∅ : Finset (F × F)) = ∅ := by ext; simp

@[simp, grind =]
theorem offYAxisPreimage_map_toPoint (A : Finset (F ≃ᵃ[F] F)) :
    offYAxisPreimage (A.map toPoint) = A := by
  ext g; simp only [mem_offYAxisPreimage_iff, mem_map]
  exact ⟨fun ⟨a, ha, h⟩ ↦ toPoint.injective h ▸ ha, fun hg ↦ ⟨g, hg, rfl⟩⟩

/-- Mapping `offYAxisPreimage P` back to `F × F` via `toPoint` is a subset of `P`. -/
theorem map_toPoint_offYAxisPreimage_subset (P : Finset (F × F)) :
    (offYAxisPreimage P).map toPoint ⊆ P := fun _ hp ↦ by
  obtain ⟨_, hg, rfl⟩ := mem_map.mp hp; exact mem_offYAxisPreimage_iff.mp hg

/-- Mapping `offYAxisPreimage P` back recovers `P` whenever every point of `P` has `p.1 ≠ 0`. -/
theorem map_toPoint_offYAxisPreimage {P : Finset (F × F)} (hP : ∀ p ∈ P, p.1 ≠ 0) :
    (offYAxisPreimage P).map toPoint = P := by
  refine subset_antisymm (map_toPoint_offYAxisPreimage_subset P) fun p hp ↦ ?_
  refine mem_map.mpr ⟨ofSlopeIntercept (Units.mk0 p.1 (hP p hp)) p.2, ?_, ?_⟩
  · rw [mem_offYAxisPreimage_iff]; simpa [toPoint_apply] using hp
  · ext <;> simp [toPoint_apply]

/-- Cardinality of `offYAxisPreimage P` never exceeds `P.card`. -/
theorem card_offYAxisPreimage_le (P : Finset (F × F)) :
    (offYAxisPreimage P).card ≤ P.card :=
  (card_map toPoint).symm.trans_le
    (card_le_card (map_toPoint_offYAxisPreimage_subset P))

/-- Cardinality of `offYAxisPreimage P` equals `P.card` when `P` avoids `x = 0`. -/
theorem card_offYAxisPreimage_eq {P : Finset (F × F)} (hP : ∀ p ∈ P, p.1 ≠ 0) :
    (offYAxisPreimage P).card = P.card := by
  rw [← card_map toPoint, map_toPoint_offYAxisPreimage hP]

/-- The subset of `affineQuadruples A` whose four `toPoint` images in `F × F` are
non-collinear. -/
noncomputable def nonCollinearAffineQuadruples (A : Finset (F ≃ᵃ[F] F)) :
    Finset (((F ≃ᵃ[F] F) × (F ≃ᵃ[F] F)) × ((F ≃ᵃ[F] F) × (F ≃ᵃ[F] F))) :=
  @Finset.filter _
    (fun q : ((F ≃ᵃ[F] F) × (F ≃ᵃ[F] F)) × ((F ≃ᵃ[F] F) × (F ≃ᵃ[F] F)) ↦
      ¬ Collinear F ({toPoint q.1.1, toPoint q.1.2,
        toPoint q.2.1, toPoint q.2.2} : Set (F × F)))
    (Classical.decPred _) (affineQuadruples A)

/-- Explicit definition of `nonCollinearAffineQuadruples`. -/
theorem nonCollinearAffineQuadruples_def (A : Finset (F ≃ᵃ[F] F)) :
    nonCollinearAffineQuadruples A = @Finset.filter _
      (fun q : ((F ≃ᵃ[F] F) × (F ≃ᵃ[F] F)) × ((F ≃ᵃ[F] F) × (F ≃ᵃ[F] F)) ↦
        ¬ Collinear F ({toPoint q.1.1, toPoint q.1.2,
          toPoint q.2.1, toPoint q.2.2} : Set (F × F)))
      (Classical.decPred _) (affineQuadruples A) := by rfl

@[simp, grind =]
theorem mem_nonCollinearAffineQuadruples_iff {A : Finset (F ≃ᵃ[F] F)}
    {q : ((F ≃ᵃ[F] F) × (F ≃ᵃ[F] F)) × ((F ≃ᵃ[F] F) × (F ≃ᵃ[F] F))} :
    q ∈ nonCollinearAffineQuadruples A ↔ q ∈ affineQuadruples A ∧
      ¬ Collinear F ({toPoint q.1.1, toPoint q.1.2,
        toPoint q.2.1, toPoint q.2.2} : Set (F × F)) := by
  classical
  rw [nonCollinearAffineQuadruples_def, Finset.filter_congr_decidable _ _ (Classical.decPred _),
    mem_filter]

@[simp, grind =]
theorem nonCollinearAffineQuadruples_empty :
    nonCollinearAffineQuadruples (∅ : Finset (F ≃ᵃ[F] F)) = ∅ := by ext; simp

/-- Monotonicity of `nonCollinearAffineQuadruples`. -/
@[gcongr]
theorem nonCollinearAffineQuadruples_mono {A₁ A₂ : Finset (F ≃ᵃ[F] F)} (hA : A₁ ⊆ A₂) :
    nonCollinearAffineQuadruples A₁ ⊆ nonCollinearAffineQuadruples A₂ := fun _ hq ↦ by
  simp only [mem_nonCollinearAffineQuadruples_iff] at hq ⊢
  exact ⟨affineQuadruples_mono hA hq.1, hq.2⟩

/-- Inclusion `nonCollinearAffineQuadruples A ⊆ affineQuadruples A`. -/
theorem nonCollinearAffineQuadruples_subset_affineQuadruples (A : Finset (F ≃ᵃ[F] F)) :
    nonCollinearAffineQuadruples A ⊆ affineQuadruples A := fun _ hq ↦
  (mem_nonCollinearAffineQuadruples_iff.mp hq).1

/-- Cardinality bound `(nonCollinearAffineQuadruples A).card ≤ affineEnergy A`. -/
theorem card_nonCollinearAffineQuadruples_le_affineEnergy (A : Finset (F ≃ᵃ[F] F)) :
    (nonCollinearAffineQuadruples A).card ≤ affineEnergy A := by
  rw [affineEnergy_eq_card_affineQuadruples]
  exact card_le_card (nonCollinearAffineQuadruples_subset_affineQuadruples A)

end QuadrangleSets

/-! ### 3. Quadrangle–Energy Equivalence (`Proof of Corollary 2.6`) -/

section QuadrangleEquivalence

open AffineEquiv

variable {F : Type*} [Field F]

/-- Forward implication from `g⁻¹ * h = u⁻¹ * v` and non-collinearity of
`{toPoint g, toPoint h, toPoint u, toPoint v}` to `IsProjRootedQuadrangle`. -/
theorem isProjRootedQuadrangle_toPoint_of_inv_mul_eq {g h u v : F ≃ᵃ[F] F}
    (heq : g⁻¹ * h = u⁻¹ * v)
    (hncol : ¬ Collinear F ({toPoint g, toPoint h, toPoint u, toPoint v} : Set (F × F))) :
    IsProjRootedQuadrangle (toPoint g) (toPoint h) (toPoint u) (toPoint v) := by
  have hcond := (inv_mul_eq_inv_mul_iff_slope_and_plane g h u v).mp heq
  have hsl : (slope g : F) * (slope v : F) = (slope h : F) * (slope u : F) := by
    simpa [Units.ext_iff] using hcond.1
  have hpl : (slope u : F) * (intercept h - intercept g) =
      (slope g : F) * (intercept v - intercept u) := by linear_combination -hcond.2
  have hgh : toPoint g ≠ toPoint h := fun hpt ↦ hncol <| by
    have huv_eq : u = v :=
      eq_of_inv_mul_eq_one (by rw [← heq, toPoint.injective hpt, inv_mul_cancel])
    rw [show ({toPoint g, toPoint h, toPoint u, toPoint v} : Set (F × F)) =
      {toPoint g, toPoint u} by ext p; simp [hpt, huv_eq]]
    exact collinear_pair F (toPoint g) (toPoint u)
  have huv : toPoint u ≠ toPoint v := fun hpt ↦ hncol <| by
    have hgh_eq : g = h := eq_of_inv_mul_eq_one (by rw [heq, toPoint.injective hpt, inv_mul_cancel])
    rw [show ({toPoint g, toPoint h, toPoint u, toPoint v} : Set (F × F)) =
      {toPoint g, toPoint u} by ext p; simp [hpt, hgh_eq]]
    exact collinear_pair F (toPoint g) (toPoint u)
  have hsg : (slope g : F) ≠ 0 := Units.ne_zero (slope g)
  have hpar : (affineSpan F ({toPoint g, toPoint h} : Set (F × F))).direction =
      (affineSpan F ({toPoint u, toPoint v} : Set (F × F))).direction := by
    rw [direction_affineSpan_pair_eq_iff hgh huv]
    simp only [toPoint_apply]
    have hmain : (slope g : F) * (((slope h : F) - (slope g : F)) * (intercept v - intercept u) -
        (intercept h - intercept g) * ((slope v : F) - (slope u : F))) = 0 := by
      linear_combination -((slope h : F) - (slope g : F)) * hpl -
        (intercept h - intercept g) * hsl
    exact eq_of_sub_eq_zero ((mul_eq_zero.mp hmain).resolve_left hsg)
  refine ⟨hncol, hgh, huv, hpar, ?_⟩
  by_cases hgu : (toPoint g).1 = (toPoint u).1
  · simp only [toPoint_apply] at hgu
    refine Or.inr ⟨by simp [hgu], ?_⟩
    simp only [toPoint_apply]
    exact (mul_left_cancel₀ hsg (by rw [hsl, hgu, mul_comm])).symm
  · have hgu' : (slope g : F) ≠ (slope u : F) := by simpa [toPoint_apply] using hgu
    have hhv : (toPoint h).1 ≠ (toPoint v).1 := fun heq_hv ↦ by
      simp only [toPoint_apply] at heq_hv
      exact hgu' (mul_left_cancel₀ (Units.ne_zero (slope h)) (by rw [← hsl, heq_hv, mul_comm]))
    have hdiff : (slope u : F) - (slope g : F) ≠ 0 := sub_ne_zero.mpr hgu'.symm
    refine Or.inl ⟨hgu, hhv,
      ((slope u : F) * intercept g - (slope g : F) * intercept u) /
        ((slope u : F) - (slope g : F)), ?_, ?_⟩
    · rw [mem_affineSpan_pair_zero_iff hgu]
      simp only [toPoint_apply]; rw [mul_div_cancel₀ _ hdiff]
    · rw [mem_affineSpan_pair_zero_iff hhv]
      simp only [toPoint_apply]; field_simp [hdiff]
      linear_combination (-(slope v : F) + (slope h : F)) * hpl +
        (intercept h - intercept v) * hsl

/-- Forward implication from `g⁻¹ * h = u⁻¹ * v`, non-collinearity, and `slope g ≠ slope u` to
`IsRootedQuadrangle`. -/
theorem isRootedQuadrangle_toPoint_of_inv_mul_eq {g h u v : F ≃ᵃ[F] F}
    (heq : g⁻¹ * h = u⁻¹ * v)
    (hncol : ¬ Collinear F ({toPoint g, toPoint h, toPoint u, toPoint v} : Set (F × F)))
    (hgu : slope g ≠ slope u) :
    IsRootedQuadrangle (toPoint g) (toPoint h) (toPoint u) (toPoint v) := by
  obtain ⟨hncol', hgh, huv, hpar, hopt⟩ := isProjRootedQuadrangle_toPoint_of_inv_mul_eq heq hncol
  rcases hopt with hfin | ⟨hgu_eq, _⟩
  · exact ⟨hncol', hgh, huv, hpar, hfin⟩
  · exact absurd (Units.ext (by simpa [toPoint_apply] using hgu_eq)) hgu

/-- Converse implication: every projective rooted quadrangle `(toPoint g, toPoint h, toPoint u,
toPoint v)` in the punctured plane satisfies `g⁻¹ * h = u⁻¹ * v`. -/
theorem inv_mul_eq_of_isProjRootedQuadrangle_toPoint {g h u v : F ≃ᵃ[F] F}
    (hq : IsProjRootedQuadrangle
      (toPoint g) (toPoint h) (toPoint u) (toPoint v)) :
    g⁻¹ * h = u⁻¹ * v := by
  obtain ⟨hncol, hgh, huv, hpar, hopt⟩ := hq
  rw [direction_affineSpan_pair_eq_iff hgh huv] at hpar
  simp only [toPoint_apply] at hpar
  have hsg : (slope g : F) ≠ 0 := Units.ne_zero (slope g)
  have hsh : (slope h : F) ≠ 0 := Units.ne_zero (slope h)
  rw [inv_mul_eq_inv_mul_iff_slope_and_plane]
  rcases hopt with ⟨hgu, hhv, y₀, hygu, hyhv⟩ | ⟨hgu_eq, hhv_eq⟩
  · rw [mem_affineSpan_pair_zero_iff hgu] at hygu
    rw [mem_affineSpan_pair_zero_iff hhv] at hyhv
    simp only [toPoint_apply] at hygu hyhv
    have hprod : ((slope g : F) * (slope v : F) - (slope h : F) * (slope u : F)) *
        ((slope h : F) * (intercept g - y₀) - (slope g : F) * (intercept h - y₀)) = 0 := by
      linear_combination (slope h : F) * (slope g : F) * hpar +
        ((slope h : F) - (slope g : F)) * (slope h : F) * hygu -
        ((slope h : F) - (slope g : F)) * (slope g : F) * hyhv
    have hdet_ne : (slope h : F) * (intercept g - y₀) -
        (slope g : F) * (intercept h - y₀) ≠ 0 := fun h0 ↦ hncol <| by
      rw [collinear_iff_exists_line]
      refine Or.inr ⟨(intercept g - y₀) / (slope g : F), y₀, fun p hp ↦ ?_⟩
      rcases hp with rfl | rfl | rfl | rfl <;> simp only [toPoint_apply]
      · field_simp [hsg]; ring
      · field_simp [hsg]; linear_combination -h0
      · field_simp [hsg]; linear_combination hygu
      · have hv_eq := (mul_eq_zero.mp (by
            linear_combination (slope v : F) * h0 - (slope g : F) * hyhv :
              (slope h : F) * ((slope v : F) * (intercept g - y₀) -
                (slope g : F) * (intercept v - y₀)) = 0)).resolve_left hsh
        field_simp [hsg]; linear_combination -hv_eq
    have hsl : (slope g : F) * (slope v : F) = (slope h : F) * (slope u : F) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hdet_ne)
    have hpl : (slope h : F) * ((slope g : F) * intercept v -
        (intercept u * (slope g : F) + (-(slope u : F)) * intercept g +
          (slope u : F) * intercept h)) = 0 := by
      linear_combination (intercept h - y₀) * hsl - (slope h : F) * hygu + (slope g : F) * hyhv
    exact ⟨Units.ext hsl, sub_eq_zero.mp ((mul_eq_zero.mp hpl).resolve_left hsh)⟩
  · simp only [toPoint_apply] at hgu_eq hhv_eq
    have hsl : (slope g : F) * (slope v : F) = (slope h : F) * (slope u : F) := by
      rw [hgu_eq, hhv_eq, mul_comm]
    have hdiff_ne : (slope h : F) - (slope g : F) ≠ 0 := fun h0 ↦ hncol <| by
      rw [collinear_iff_exists_line]
      refine Or.inl ⟨(slope g : F), fun p hp ↦ ?_⟩
      have hhg : (slope h : F) = (slope g : F) := sub_eq_zero.mp h0
      rcases hp with rfl | rfl | rfl | rfl <;> simp [hhg, hgu_eq.symm, hhv_eq.symm.trans hhg]
    have hv1_u1 : (slope v : F) - (slope u : F) = (slope h : F) - (slope g : F) := by
      rw [← hhv_eq, ← hgu_eq]
    have hint : intercept v - intercept u = intercept h - intercept g :=
      sub_eq_zero.mp ((mul_eq_zero.mp (by
        linear_combination hpar + (intercept h - intercept g) * hv1_u1 :
          ((slope h : F) - (slope g : F)) *
            ((intercept v - intercept u) - (intercept h - intercept g)) = 0)).resolve_left
        hdiff_ne)
    refine ⟨Units.ext hsl, ?_⟩
    linear_combination (slope g : F) * hint + (intercept h - intercept g) * hgu_eq

/-- Converse implication for affine rooted quadrangles: `IsRootedQuadrangle (toPoint g)
(toPoint h) (toPoint u) (toPoint v)` implies `g⁻¹ * h = u⁻¹ * v`. -/
theorem inv_mul_eq_of_isRootedQuadrangle_toPoint {g h u v : F ≃ᵃ[F] F}
    (hq : IsRootedQuadrangle (toPoint g) (toPoint h) (toPoint u) (toPoint v)) :
    g⁻¹ * h = u⁻¹ * v :=
  inv_mul_eq_of_isProjRootedQuadrangle_toPoint
    (isRootedQuadrangle_implies_isProjRootedQuadrangle hq)

/-- Exact equivalence between projective rooted quadrangles `(toPoint g, toPoint h, toPoint u,
toPoint v)` and non-collinear affine-group energy quadruples `g⁻¹ * h = u⁻¹ * v`. -/
theorem isProjRootedQuadrangle_toPoint_iff (g h u v : F ≃ᵃ[F] F) :
    IsProjRootedQuadrangle (toPoint g) (toPoint h) (toPoint u) (toPoint v) ↔
      g⁻¹ * h = u⁻¹ * v ∧
        ¬ Collinear F ({toPoint g, toPoint h, toPoint u, toPoint v} : Set (F × F)) := by
  exact ⟨fun hq ↦ ⟨inv_mul_eq_of_isProjRootedQuadrangle_toPoint hq, hq.1⟩,
    fun ⟨heq, hncol⟩ ↦ isProjRootedQuadrangle_toPoint_of_inv_mul_eq heq hncol⟩

/-- Exact equivalence between affine rooted quadrangles `(toPoint g, toPoint h, toPoint u,
toPoint v)` and non-collinear affine-group energy quadruples `g⁻¹ * h = u⁻¹ * v` with
`slope g ≠ slope u`. -/
theorem isRootedQuadrangle_toPoint_iff (g h u v : F ≃ᵃ[F] F) :
    IsRootedQuadrangle (toPoint g) (toPoint h) (toPoint u) (toPoint v) ↔
      g⁻¹ * h = u⁻¹ * v ∧
        ¬ Collinear F ({toPoint g, toPoint h, toPoint u, toPoint v} : Set (F × F)) ∧
        slope g ≠ slope u := by
  exact ⟨fun hq ↦ ⟨inv_mul_eq_of_isRootedQuadrangle_toPoint hq, hq.1,
      fun hsl ↦ hq.2.2.2.2.1 (by simpa [toPoint_apply] using congrArg Units.val hsl)⟩,
    fun ⟨heq, hncol, hgu⟩ ↦ isRootedQuadrangle_toPoint_of_inv_mul_eq heq hncol hgu⟩

end QuadrangleEquivalence

private def toPoint4Emb (F : Type*) [Field F] :
    (((F ≃ᵃ[F] F) × (F ≃ᵃ[F] F)) × ((F ≃ᵃ[F] F) × (F ≃ᵃ[F] F))) ↪
      (((F × F) × (F × F)) × ((F × F) × (F × F))) :=
  let e : (F ≃ᵃ[F] F) ↪ F × F := toPoint
  (e.prodMap e).prodMap (e.prodMap e)

section QuadrangleCardBridges

open Finset

variable {F : Type*} [Field F]

private lemma mem_map_toPoint4_iff {P : Finset (F × F)}
    {q : ((F × F) × (F × F)) × ((F × F) × (F × F))} :
    q ∈ (nonCollinearAffineQuadruples (offYAxisPreimage P)).map (toPoint4Emb F) ↔
      q ∈ projRootedQuadrangles P ∧
        q.1.1.1 ≠ 0 ∧ q.1.2.1 ≠ 0 ∧ q.2.1.1 ≠ 0 ∧ q.2.2.1 ≠ 0 := by
  rcases q with ⟨⟨g, h⟩, ⟨u, v⟩⟩
  simp only [mem_map, mem_nonCollinearAffineQuadruples_iff, mem_affineQuadruples_iff,
    mem_offYAxisPreimage_iff, mem_projRootedQuadrangles_iff, toPoint4Emb,
    Function.Embedding.prodMap]
  constructor
  · rintro ⟨⟨⟨g', h'⟩, ⟨u', v'⟩⟩, ⟨⟨hg', hh', hu', hv', heq⟩, hncol⟩, hmap⟩
    obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := Prod.mk.inj hmap
    exact ⟨⟨hg', hh', hu', hv',
        isProjRootedQuadrangle_toPoint_of_inv_mul_eq heq hncol⟩,
      toPoint_fst_ne_zero g', toPoint_fst_ne_zero h',
      toPoint_fst_ne_zero u', toPoint_fst_ne_zero v'⟩
  · rintro ⟨⟨hg, hh, hu, hv, hq⟩, hg0, hh0, hu0, hv0⟩
    let mk : (x : F × F) → x.1 ≠ 0 → F ≃ᵃ[F] F :=
      fun x hx ↦ ofSlopeIntercept (Units.mk0 x.1 hx) x.2
    have hpt : ∀ x (hx : x.1 ≠ 0), toPoint (mk x hx) = x :=
      fun x hx ↦ by ext <;> simp [mk]
    let g' := mk g hg0; let h' := mk h hh0; let u' := mk u hu0; let v' := mk v hv0
    have hq' : IsProjRootedQuadrangle (toPoint g')
        (toPoint h') (toPoint u') (toPoint v') := by
      rwa [hpt g hg0, hpt h hh0, hpt u hu0, hpt v hv0]
    refine ⟨((g', h'), (u', v')), ⟨⟨?_, ?_, ?_, ?_,
        inv_mul_eq_of_isProjRootedQuadrangle_toPoint hq'⟩, ?_⟩,
        Prod.ext (Prod.ext (hpt g hg0) (hpt h hh0)) (Prod.ext (hpt u hu0) (hpt v hv0))⟩
    · rwa [hpt g hg0]
    · rwa [hpt h hh0]
    · rwa [hpt u hu0]
    · rwa [hpt v hv0]
    · rw [hpt g hg0, hpt h hh0, hpt u hu0, hpt v hv0]; exact hq.1

/-- Every affine rooted quadrangle in `P` injects into `nonCollinearAffineQuadruples
(offYAxisPreimage P)` (since finite `y`-intercept forces all four vertices off `x = 0`). -/
theorem card_rootedQuadrangles_le_card_nonCollinear (P : Finset (F × F)) :
    (rootedQuadrangles P).card ≤ (nonCollinearAffineQuadruples (offYAxisPreimage P)).card := by
  rw [← card_map (toPoint4Emb F)]
  refine card_le_card fun q hq ↦ ?_
  have hmem := mem_rootedQuadrangles_iff.mp hq
  exact mem_map_toPoint4_iff.mpr
    ⟨mem_projRootedQuadrangles_iff.mpr ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1,
        isRootedQuadrangle_implies_isProjRootedQuadrangle hmem.2.2.2.2⟩,
      hmem.2.2.2.2.fst_ne_zero⟩

/-- Every affine rooted quadrangle count is bounded by the affine energy of `offYAxisPreimage P`:
`|𝒬(P)| ≤ E(offYAxisPreimage P)`. -/
theorem card_rootedQuadrangles_le_affineEnergy (P : Finset (F × F)) :
    (rootedQuadrangles P).card ≤ affineEnergy (offYAxisPreimage P) :=
  (card_rootedQuadrangles_le_card_nonCollinear P).trans
    (card_nonCollinearAffineQuadruples_le_affineEnergy (offYAxisPreimage P))

/-- When `P` is disjoint from `x = 0`, projective rooted quadrangles in `P` are in exact
bijection with non-collinear affine-group energy quadruples in `offYAxisPreimage P`. -/
theorem card_projRootedQuadrangles_eq_card_nonCollinear {P : Finset (F × F)}
    (hP : ∀ p ∈ P, p.1 ≠ 0) :
    (projRootedQuadrangles P).card = (nonCollinearAffineQuadruples (offYAxisPreimage P)).card := by
  rw [← card_map (toPoint4Emb F)]
  refine congrArg card ?_
  ext q
  rw [mem_map_toPoint4_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h.1⟩
  have hm := mem_projRootedQuadrangles_iff.mp h
  exact ⟨h, hP _ hm.1, hP _ hm.2.1, hP _ hm.2.2.1, hP _ hm.2.2.2.1⟩

/-- When `P` is disjoint from `x = 0`, `(projRootedQuadrangles P).card ≤ affineEnergy
(offYAxisPreimage P)`. -/
theorem card_projRootedQuadrangles_le_affineEnergy {P : Finset (F × F)}
    (hP : ∀ p ∈ P, p.1 ≠ 0) :
    (projRootedQuadrangles P).card ≤ affineEnergy (offYAxisPreimage P) :=
  (card_projRootedQuadrangles_eq_card_nonCollinear hP).trans_le
    (card_nonCollinearAffineQuadruples_le_affineEnergy (offYAxisPreimage P))

end QuadrangleCardBridges

/-! ### 4. Quadrangle Upper Bounds -/

section QuadrangleBounds

open Finset

universe u

private lemma affineEnergy_offYAxisPreimage_le {F : Type u} [Field F] (p : ℕ)
    (P : Finset (F × F)) (M m : ℕ) (K : ℝ) (hKpos : 0 < K)
    (hK : ∀ (A : Finset (F ≃ᵃ[F] F)) (M m : ℕ),
      (∀ ℓ : AffineSubspace F (F × F), Module.finrank F ℓ.direction = 1 →
        AffineSubspace.pointLineIncidences (A.map toPoint) {ℓ} ≤ M) →
      (∀ c : F, AffineSubspace.pointLineIncidences (A.map toPoint)
        {verticalLine c} ≤ m) →
      (p ≠ 0 → m * A.card ≤ p ^ 2) →
      (max (affineEnergy A) (prodEnergy A) : ℝ) ≤
        K * ((m : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (5 / 2 : ℝ) + (M : ℝ) * (A.card : ℝ) ^ 2))
    (hM : ∀ ℓ : AffineSubspace F (F × F), Module.finrank F ℓ.direction = 1 →
      AffineSubspace.pointLineIncidences P {ℓ} ≤ M)
    (hm : ∀ c : F, AffineSubspace.pointLineIncidences P {verticalLine c} ≤ m)
    (hp : p ≠ 0 → m * P.card ≤ p ^ 2) :
    (affineEnergy (offYAxisPreimage P) : ℝ) ≤
      K * ((m : ℝ) ^ (1 / 2 : ℝ) * (P.card : ℝ) ^ (5 / 2 : ℝ) +
        (M : ℝ) * (P.card : ℝ) ^ 2) := by
  let A := offYAxisPreimage P
  have hA_card : A.card ≤ P.card := card_offYAxisPreimage_le P
  have hbound := (le_max_left (affineEnergy A : ℝ) (prodEnergy A : ℝ)).trans <| hK A M m
    (fun ℓ hℓ ↦ (AffineSubspace.pointLineIncidences_mono
      (map_toPoint_offYAxisPreimage_subset P) Subset.rfl).trans (hM ℓ hℓ))
    (fun c ↦ (AffineSubspace.pointLineIncidences_mono
      (map_toPoint_offYAxisPreimage_subset P) Subset.rfl).trans (hm c))
    (fun hp0 ↦ (Nat.mul_le_mul_left m hA_card).trans (hp hp0))
  refine hbound.trans (mul_le_mul_of_nonneg_left ?_ hKpos.le)
  have hA_le_P : (A.card : ℝ) ≤ (P.card : ℝ) := Nat.cast_le.mpr hA_card
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hA_le_P (by norm_num)) (by positivity))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hA_le_P 2)
      (Nat.cast_nonneg _))

private lemma card_filter_proj_vertical_zero_le {F : Type*} [Field F]
    (P : Finset (F × F)) (M : ℕ)
    (hM : ∀ ℓ : AffineSubspace F (F × F), Module.finrank F ℓ.direction = 1 →
      AffineSubspace.pointLineIncidences P {ℓ} ≤ M)
    (S : Finset (((F × F) × (F × F)) × ((F × F) × (F × F))))
    (hS : ∀ q ∈ S, q.1.1 ∈ P ∧ q.1.2 ∈ P ∧ q.2.1 ∈ P ∧ q.2.2 ∈ P)
    (hbranch : (∀ q ∈ S, q.1.1.1 = 0 ∧ q.2.1.1 = 0 ∧
        q.2.2 = (q.1.2.1, q.1.2.2 + q.2.1.2 - q.1.1.2)) ∨
      (∀ q ∈ S, q.1.2.1 = 0 ∧ q.2.2.1 = 0 ∧
        q.2.1 = (q.1.1.1, q.1.1.2 + q.2.2.2 - q.1.2.2))) :
    S.card ≤ M * P.card ^ 2 := by
  classical
  let V₀ : Finset (F × F) := P.filter (· ∈ verticalLine (0 : F))
  have hV₀_le_M : V₀.card ≤ M := by
    have hinc := hM (verticalLine (0 : F))
      (finrank_direction_verticalLine 0)
    rwa [AffineSubspace.pointLineIncidences_singleton_right] at hinc
  have hcard_target : ((V₀ ×ˢ V₀) ×ˢ P).card ≤ M * P.card ^ 2 := by
    rw [card_product, card_product]
    calc
      V₀.card * V₀.card * P.card ≤ M * P.card * P.card :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hV₀_le_M (card_filter_le P _))
      _ = M * P.card ^ 2 := by ring
  rcases hbranch with hb1 | hb2
  · refine (card_le_card_of_injOn (fun q ↦ ((q.1.1, q.2.1), q.1.2))
      (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)).trans hcard_target
    · have hq' := hS q hq; have h0 := hb1 q hq
      simp only [mem_coe, mem_product, V₀, mem_filter, mem_verticalLine_iff]
      exact ⟨⟨⟨hq'.1, h0.1⟩, ⟨hq'.2.2.1, h0.2.1⟩⟩, hq'.2.1⟩
    · have h1 := hb1 q₁ hq₁; have h2 := hb1 q₂ hq₂
      simp only [Prod.mk.injEq] at heq; obtain ⟨⟨hg, hu⟩, hh⟩ := heq
      exact Prod.ext (Prod.ext hg hh) (Prod.ext hu (by rw [h1.2.2, h2.2.2, hh, hu, hg]))
  · refine (card_le_card_of_injOn (fun q ↦ ((q.1.2, q.2.2), q.1.1))
      (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)).trans hcard_target
    · have hq' := hS q hq; have h0 := hb2 q hq
      simp only [mem_coe, mem_product, V₀, mem_filter, mem_verticalLine_iff]
      exact ⟨⟨⟨hq'.2.1, h0.1⟩, ⟨hq'.2.2.2, h0.2.1⟩⟩, hq'.1⟩
    · have h1 := hb2 q₁ hq₁; have h2 := hb2 q₂ hq₂
      simp only [Prod.mk.injEq] at heq; obtain ⟨⟨hh, hv⟩, hg⟩ := heq
      exact Prod.ext (Prod.ext hg hh) (Prod.ext (by rw [h1.2.2, h2.2.2, hg, hv, hh]) hv)

/-- Upper bound on affine rooted quadrangles with an absolute multiplicative constant `K > 0`:
for any field `F` of characteristic `p` and any finite `P ⊆ F × F` having at most `M` points on
any line and at most `m` points on any vertical line (with `m * |P| ≤ p²` when `p ≠ 0`),
`|𝒬(P)| ≤ K * (m^(1/2) * |P|^(5/2) + M * |P|^2)`. -/
theorem exists_const_card_rootedQuadrangles_le :
    ∃ K : ℝ, 0 < K ∧
      ∀ (F : Type u) [Field F] (p : ℕ) [CharP F p] (P : Finset (F × F)) (M m : ℕ),
        (∀ ℓ : AffineSubspace F (F × F), Module.finrank F ℓ.direction = 1 →
          AffineSubspace.pointLineIncidences P {ℓ} ≤ M) →
        (∀ c : F, AffineSubspace.pointLineIncidences P {verticalLine c} ≤ m) →
        (p ≠ 0 → m * P.card ≤ p ^ 2) →
        ((rootedQuadrangles P).card : ℝ) ≤
          K * ((m : ℝ) ^ (1 / 2 : ℝ) * (P.card : ℝ) ^ (5 / 2 : ℝ) +
            (M : ℝ) * (P.card : ℝ) ^ 2) := by
  obtain ⟨K, hKpos, hK⟩ := exists_const_max_affineEnergy_prodEnergy_le.{u}
  refine ⟨K, hKpos, fun F _ p _ P M m hM hm hp ↦ ?_⟩
  exact (Nat.cast_le.mpr (card_rootedQuadrangles_le_affineEnergy P)).trans
    (affineEnergy_offYAxisPreimage_le p P M m K hKpos (hK F p) hM hm hp)

/-- Projective rooted quadrangle upper bound with an absolute multiplicative constant `K > 0`,
bounding `projRootedQuadrangles P` uniformly over all finite `P ⊆ F × F`. -/
theorem exists_const_card_projRootedQuadrangles_le :
    ∃ K : ℝ, 0 < K ∧
      ∀ (F : Type u) [Field F] (p : ℕ) [CharP F p] (P : Finset (F × F)) (M m : ℕ),
        (∀ ℓ : AffineSubspace F (F × F), Module.finrank F ℓ.direction = 1 →
          AffineSubspace.pointLineIncidences P {ℓ} ≤ M) →
        (∀ c : F, AffineSubspace.pointLineIncidences P {verticalLine c} ≤ m) →
        (p ≠ 0 → m * P.card ≤ p ^ 2) →
        ((projRootedQuadrangles P).card : ℝ) ≤
          K * ((m : ℝ) ^ (1 / 2 : ℝ) * (P.card : ℝ) ^ (5 / 2 : ℝ) +
            (M : ℝ) * (P.card : ℝ) ^ 2) := by
  classical
  obtain ⟨K, hKpos, hK⟩ := exists_const_max_affineEnergy_prodEnergy_le.{u}
  refine ⟨K + 2, by positivity, fun F _ p _ P M m hM hm hp ↦ ?_⟩
  let Qoff := (nonCollinearAffineQuadruples (offYAxisPreimage P)).map (toPoint4Emb F)
  let Q1 := (projRootedQuadrangles P).filter fun q ↦ q.1.1.1 = 0
  let Q2 := (projRootedQuadrangles P).filter fun q ↦ q.1.2.1 = 0
  have hvert_rel : ∀ q ∈ projRootedQuadrangles P,
      (q.1.1.1 = 0 ∨ q.1.2.1 = 0 ∨ q.2.1.1 = 0 ∨ q.2.2.1 = 0) →
      (q.1.1.1 = 0 ∧ q.2.1.1 = 0 ∧ q.2.2 = (q.1.2.1, q.1.2.2 + q.2.1.2 - q.1.1.2)) ∨
      (q.1.2.1 = 0 ∧ q.2.2.1 = 0 ∧ q.2.1 = (q.1.1.1, q.1.1.2 + q.2.2.2 - q.1.2.2)) := by
    rintro ⟨⟨g, h⟩, ⟨u, v⟩⟩ hq hzero
    obtain ⟨_, _, _, _, hqp⟩ := mem_projRootedQuadrangles_iff.mp hq
    have hvert : g.1 = u.1 ∧ h.1 = v.1 := by
      rcases hqp.2.2.2.2 with hfin | hv
      · have hne0 := (IsRootedQuadrangle.fst_ne_zero
          ⟨hqp.1, hqp.2.1, hqp.2.2.1, hqp.2.2.2.1, hfin⟩)
        rcases hzero with h0 | h0 | h0 | h0 <;>
          first | exact absurd h0 hne0.1 | exact absurd h0 hne0.2.1 |
            exact absurd h0 hne0.2.2.1 | exact absurd h0 hne0.2.2.2
      · exact hv
    have hpar := (direction_affineSpan_pair_eq_iff hqp.2.1 hqp.2.2.1).mp
      hqp.2.2.2.1
    have hdiff_ne : h.1 - g.1 ≠ 0 := fun h0 ↦ hqp.1 <| by
      rw [collinear_iff_exists_line]
      have hhg : h.1 = g.1 := sub_eq_zero.mp h0
      exact Or.inl ⟨g.1, fun x hx ↦ by
        rcases hx with rfl | rfl | rfl | rfl <;>
          first | rfl | exact hhg | exact hvert.1.symm | exact hvert.2.symm.trans hhg⟩
    have hv1_u1 : v.1 - u.1 = h.1 - g.1 := by rw [← hvert.2, ← hvert.1]
    have hint : v.2 - u.2 = h.2 - g.2 := sub_eq_zero.mp ((mul_eq_zero.mp (by
      linear_combination hpar + (h.2 - g.2) * hv1_u1 :
        (h.1 - g.1) * ((v.2 - u.2) - (h.2 - g.2)) = 0)).resolve_left hdiff_ne)
    have hv_eq : v = (h.1, h.2 + u.2 - g.2) := Prod.ext hvert.2.symm (by linear_combination hint)
    have hu_eq : u = (g.1, g.2 + v.2 - h.2) := Prod.ext hvert.1.symm (by linear_combination -hint)
    rcases hzero with hg0 | hh0 | hu0 | hv0
    · exact Or.inl ⟨hg0, hvert.1.symm.trans hg0, hv_eq⟩
    · exact Or.inr ⟨hh0, hvert.2.symm.trans hh0, hu_eq⟩
    · exact Or.inl ⟨hvert.1.trans hu0, hu0, hv_eq⟩
    · exact Or.inr ⟨hvert.2.trans hv0, hv0, hu_eq⟩
  have hsub : projRootedQuadrangles P ⊆ Qoff ∪ (Q1 ∪ Q2) := fun q hq ↦ by
    by_cases hoff : q.1.1.1 ≠ 0 ∧ q.1.2.1 ≠ 0 ∧ q.2.1.1 ≠ 0 ∧ q.2.2.1 ≠ 0
    · exact mem_union_left _ (mem_map_toPoint4_iff.mpr ⟨hq, hoff⟩)
    · have hzero : q.1.1.1 = 0 ∨ q.1.2.1 = 0 ∨ q.2.1.1 = 0 ∨ q.2.2.1 = 0 := by
        by_contra! hne; exact hoff hne
      rcases hvert_rel q hq hzero with ⟨hg0, _⟩ | ⟨hh0, _⟩
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hq, hg0⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hq, hh0⟩))
  have hcol0 : ∀ {q : ((F × F) × (F × F)) × ((F × F) × (F × F))},
      q ∈ projRootedQuadrangles P → q.1.1.1 = 0 → q.1.2.1 = 0 → q.2.1.1 = 0 → q.2.2.1 = 0 →
      False := fun {q} hq hg hh hu hv ↦
    (mem_projRootedQuadrangles_iff.mp hq).2.2.2.2.1
      ((collinear_iff_exists_line _).mpr (Or.inl ⟨0, fun x hx ↦ by
        rcases hx with rfl | rfl | rfl | rfl <;> assumption⟩))
  have hQ1_le : Q1.card ≤ M * P.card ^ 2 :=
    card_filter_proj_vertical_zero_le P M hM Q1
      (fun _ hq ↦ let hm := mem_projRootedQuadrangles_iff.mp (mem_filter.mp hq).1;
        ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩)
      (Or.inl fun q hq ↦ let hqf := mem_filter.mp hq;
        (hvert_rel q hqf.1 (Or.inl hqf.2)).resolve_right fun h2 ↦
          hcol0 hqf.1 hqf.2 h2.1 ((congrArg Prod.fst h2.2.2).trans hqf.2) h2.2.1)
  have hQ2_le : Q2.card ≤ M * P.card ^ 2 :=
    card_filter_proj_vertical_zero_le P M hM Q2
      (fun _ hq ↦ let hm := mem_projRootedQuadrangles_iff.mp (mem_filter.mp hq).1;
        ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩)
      (Or.inr fun q hq ↦ let hqf := mem_filter.mp hq;
        (hvert_rel q hqf.1 (Or.inr (Or.inl hqf.2))).resolve_left fun h1 ↦
          hcol0 hqf.1 h1.1 hqf.2 h1.2.1 ((congrArg Prod.fst h1.2.2).trans hqf.2))
  have hQoff_le : Qoff.card ≤ affineEnergy (offYAxisPreimage P) := by
    rw [card_map]; exact card_nonCollinearAffineQuadruples_le_affineEnergy (offYAxisPreimage P)
  have hcard_real : ((projRootedQuadrangles P).card : ℝ) ≤
      (affineEnergy (offYAxisPreimage P) : ℝ) + 2 * ((M : ℝ) * (P.card : ℝ) ^ 2) := by
    exact_mod_cast (card_le_card hsub).trans <| (card_union_le _ _).trans <|
      Nat.add_le_add hQoff_le ((card_union_le _ _).trans (by omega))
  have hE := affineEnergy_offYAxisPreimage_le p P M m K hKpos (hK F p) hM hm hp
  have hterm1_nn : 0 ≤ (m : ℝ) ^ (1 / 2 : ℝ) * (P.card : ℝ) ^ (5 / 2 : ℝ) := by positivity
  have hterm2_nn : 0 ≤ (M : ℝ) * (P.card : ℝ) ^ 2 := by positivity
  linarith

/-- Rooted quadrangle bound when no affine line contains more than `√|P|` points of `P` (with
`Nat.sqrt |P| * |P| ≤ p²` in positive characteristic `p`): `|𝒬(P)| ≤ K * |P|^(11/4)`. -/
theorem exists_const_card_rootedQuadrangles_le_of_sqrt :
    ∃ K : ℝ, 0 < K ∧
      ∀ (F : Type u) [Field F] (p : ℕ) [CharP F p] (P : Finset (F × F)),
        (∀ ℓ : AffineSubspace F (F × F), Module.finrank F ℓ.direction = 1 →
          (AffineSubspace.pointLineIncidences P {ℓ} : ℝ) ≤ Real.sqrt (P.card : ℝ)) →
        (p ≠ 0 → Nat.sqrt P.card * P.card ≤ p ^ 2) →
        ((rootedQuadrangles P).card : ℝ) ≤ K * (P.card : ℝ) ^ (11 / 4 : ℝ) := by
  obtain ⟨K, hKpos, hK⟩ := exists_const_card_rootedQuadrangles_le.{u}
  refine ⟨2 * K, by positivity, fun F _ p _ P hline hp ↦ ?_⟩
  let s : ℕ := Nat.sqrt P.card
  have hs_real : (s : ℝ) ≤ Real.sqrt (P.card : ℝ) := by
    calc (s : ℝ) = Real.sqrt ((s : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt (P.card : ℝ) :=
        Real.sqrt_le_sqrt (by rw [sq]; exact_mod_cast Nat.sqrt_le P.card)
  have hline_nat : ∀ ℓ : AffineSubspace F (F × F), Module.finrank F ℓ.direction = 1 →
      AffineSubspace.pointLineIncidences P {ℓ} ≤ s := fun ℓ hℓ ↦ by
    have h1 : (AffineSubspace.pointLineIncidences P {ℓ} : ℝ) ^ 2 ≤ (P.card : ℝ) := by
      have hsq := mul_self_le_mul_self (Nat.cast_nonneg _) (hline ℓ hℓ)
      rwa [← sq, Real.mul_self_sqrt (Nat.cast_nonneg _)] at hsq
    exact Nat.le_sqrt.mpr (by rw [sq] at h1; exact_mod_cast h1)
  have hbound := hK F p P s s hline_nat
    (fun c ↦ hline_nat _ (finrank_direction_verticalLine c)) hp
  rcases Nat.eq_zero_or_pos P.card with h0 | hpos
  · have hQ0 : (rootedQuadrangles P).card = 0 := by
      rw [Finset.card_eq_zero.mp h0, rootedQuadrangles_empty, card_empty]
    simp [hQ0, h0]
  · have hP1 : (1 : ℝ) ≤ (P.card : ℝ) := Nat.one_le_cast.mpr hpos
    have hP0 : (0 : ℝ) ≤ (P.card : ℝ) := by positivity
    have hs_rpow : (s : ℝ) ≤ (P.card : ℝ) ^ (1 / 2 : ℝ) := by
      simpa [Real.sqrt_eq_rpow] using hs_real
    have hterm1 : (s : ℝ) ^ (1 / 2 : ℝ) * (P.card : ℝ) ^ (5 / 2 : ℝ) ≤
        (P.card : ℝ) ^ (11 / 4 : ℝ) := by
      have hs14 : (s : ℝ) ^ (1 / 2 : ℝ) ≤ (P.card : ℝ) ^ (1 / 4 : ℝ) :=
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hs_rpow (by norm_num)).trans_eq
          (by rw [← Real.rpow_mul hP0]; norm_num)
      exact (mul_le_mul_of_nonneg_right hs14 (by positivity)).trans_eq
        (by rw [← Real.rpow_add' hP0 (by norm_num : (1 / 4 : ℝ) + 5 / 2 ≠ 0)]; norm_num)
    have hterm2 : (s : ℝ) * (P.card : ℝ) ^ 2 ≤ (P.card : ℝ) ^ (11 / 4 : ℝ) := by
      calc (s : ℝ) * (P.card : ℝ) ^ 2 ≤ (P.card : ℝ) ^ (1 / 2 : ℝ) * (P.card : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hs_rpow (sq_nonneg _)
        _ = (P.card : ℝ) ^ (5 / 2 : ℝ) := by
            rw [← Real.rpow_natCast (P.card : ℝ) 2,
              ← Real.rpow_add' hP0 (by norm_num : (1 / 2 : ℝ) + (2 : ℕ) ≠ 0)]; norm_num
        _ ≤ (P.card : ℝ) ^ (11 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
    exact hbound.trans <|
      (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hKpos.le).trans_eq (by ring)

/-- Characteristic-zero specialization of `exists_const_card_rootedQuadrangles_le_of_sqrt`:
if no line contains more than `√|P|` points of `P`, then `|𝒬(P)| ≤ K * |P|^(11/4)`. -/
theorem exists_const_card_rootedQuadrangles_le_of_sqrt_charZero :
    ∃ K : ℝ, 0 < K ∧
      ∀ (F : Type u) [Field F] [CharZero F] (P : Finset (F × F)),
        (∀ ℓ : AffineSubspace F (F × F), Module.finrank F ℓ.direction = 1 →
          (AffineSubspace.pointLineIncidences P {ℓ} : ℝ) ≤ Real.sqrt (P.card : ℝ)) →
        ((rootedQuadrangles P).card : ℝ) ≤ K * (P.card : ℝ) ^ (11 / 4 : ℝ) := by
  obtain ⟨K, hKpos, hK⟩ := exists_const_card_rootedQuadrangles_le_of_sqrt.{u}
  exact ⟨K, hKpos, fun F _ _ P hline ↦ hK F 0 P hline (fun h ↦ absurd rfl h)⟩

end QuadrangleBounds

/-! ### 5. Intended-Domain Non-Vacuity and Vertical-Side Witnesses -/

section Witnesses

open Finset

private lemma not_collinear_four_of_det_ne_zero {a b c d : ℚ × ℚ}
    (hdet : (b.1 - a.1) * (c.2 - a.2) ≠ (b.2 - a.2) * (c.1 - a.1)) :
    ¬ Collinear ℚ ({a, b, c, d} : Set (ℚ × ℚ)) := fun hcol ↦ by
  have h3 : Collinear ℚ ({a, b, c} : Set (ℚ × ℚ)) := hcol.subset fun p hp ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | rfl | rfl <;> tauto
  exact hdet (collinear_triple_iff_det.mp h3)

private lemma card_filter_four_le_two_of_det_ne_zero {F : Type*} [Field F] [DecidableEq F]
    {a b c d : F × F} (habc : (b.1 - a.1) * (c.2 - a.2) ≠ (b.2 - a.2) * (c.1 - a.1))
    (habd : (b.1 - a.1) * (d.2 - a.2) ≠ (b.2 - a.2) * (d.1 - a.1))
    (hacd : (c.1 - a.1) * (d.2 - a.2) ≠ (c.2 - a.2) * (d.1 - a.1))
    (hbcd : (c.1 - b.1) * (d.2 - b.2) ≠ (c.2 - b.2) * (d.1 - b.1))
    {ℓ : AffineSubspace F (F × F)} (hℓ : Module.finrank F ℓ.direction = 1) :
    AffineSubspace.pointLineIncidences ({a, b, c, d} : Finset (F × F)) {ℓ} ≤ 2 := by
  classical
  rw [AffineSubspace.pointLineIncidences_singleton_right]
  set S : Finset (F × F) := ({a, b, c, d} : Finset (F × F)).filter (· ∈ ℓ)
  by_contra! hgt
  have htriple : ∀ {x y z : F × F}, x ∈ S → y ∈ S → z ∈ S →
      (y.1 - x.1) * (z.2 - x.2) = (y.2 - x.2) * (z.1 - x.1) := fun {x y z} hx hy hz ↦ by
    have hx' := (mem_filter.mp hx).2
    have hℓ_col : Collinear F (ℓ : Set (F × F)) := by
      rw [collinear_iff_of_mem hx']
      obtain ⟨⟨v, _⟩, _, hv_span⟩ := finrank_eq_one_iff'.mp hℓ
      refine ⟨v, fun p hp ↦ ?_⟩
      obtain ⟨r, hr⟩ := hv_span ⟨p -ᵥ x, AffineSubspace.vsub_mem_direction hp hx'⟩
      exact ⟨r, by rw [show r • v = p -ᵥ x from congrArg Subtype.val hr, vsub_vadd]⟩
    exact collinear_triple_iff_det.mp (hℓ_col.subset fun p hp ↦ by
      rcases hp with rfl | rfl | rfl <;>
        first | exact hx' | exact (mem_filter.mp hy).2 | exact (mem_filter.mp hz).2)
  have hsub3 : ∀ {x y z : F × F}, S ⊆ {x, y, z} →
      (y.1 - x.1) * (z.2 - x.2) = (y.2 - x.2) * (z.1 - x.1) := fun {x y z} hsub ↦ by
    have hmem : ∀ w ∈ ({x, y, z} : Finset (F × F)), w ∈ S := fun w hw ↦ by
      by_contra hnw
      have hsub' : S ⊆ ({x, y, z} : Finset (F × F)).erase w := fun p hp ↦
        mem_erase.mpr ⟨fun hpw ↦ hnw (hpw ▸ hp), hsub hp⟩
      have h3 : ({x, y, z} : Finset (F × F)).card ≤ 3 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
      have hle := card_le_card hsub'; have hlt := card_erase_lt_of_mem hw; omega
    exact htriple (hmem x (by simp)) (hmem y (by simp)) (hmem z (by simp))
  have hmem_sub : ∀ {T : Finset (F × F)} {w : F × F}, w ∉ S →
      (∀ p ∈ ({a, b, c, d} : Finset (F × F)), p = w ∨ p ∈ T) → S ⊆ T := fun hnw h p hp ↦
    (h p (mem_filter.mp hp).1).resolve_left fun hpw ↦ hnw (hpw ▸ hp)
  by_cases hd : d ∈ S
  · by_cases hc : c ∈ S
    · by_cases hb : b ∈ S
      · by_cases ha : a ∈ S
        · exact habc (htriple ha hb hc)
        · exact hbcd (hsub3 (hmem_sub ha fun p hp ↦ by
            simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
      · exact hacd (hsub3 (hmem_sub hb fun p hp ↦ by
          simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
    · exact habd (hsub3 (hmem_sub hc fun p hp ↦ by
        simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
  · exact habc (hsub3 (hmem_sub hd fun p hp ↦ by
      simp only [mem_insert, mem_singleton] at hp ⊢; tauto))

private lemma inv_mul_eq_iff_tag (f : Fin 4 → ℚ ≃ᵃ[ℚ] ℚ) (tag : Fin 4 × Fin 4 → ℤ × ℤ)
    (scale : ℚ) (hscale : scale ≠ 0)
    (hval : ∀ a b : Fin 4,
      (scale * ((slope ((f a)⁻¹ * f b) : ℚ)),
        scale * intercept ((f a)⁻¹ * f b)) =
        (((tag (a, b)).1 : ℚ), ((tag (a, b)).2 : ℚ)))
    (i j k l : Fin 4) :
    (f i)⁻¹ * f j = (f k)⁻¹ * f l ↔ tag (i, j) = tag (k, l) := by
  constructor
  · intro heq
    have hs := congrArg (fun g ↦ (scale * (slope g : ℚ),
      scale * intercept g)) heq
    rw [hval i j, hval k l, Prod.mk.injEq] at hs
    exact Prod.ext (Int.cast_injective hs.1) (Int.cast_injective hs.2)
  · intro htag
    have hs : (scale * ((slope ((f i)⁻¹ * f j) : ℚ)),
        scale * intercept ((f i)⁻¹ * f j)) =
        (scale * ((slope ((f k)⁻¹ * f l) : ℚ)),
        scale * intercept ((f k)⁻¹ * f l)) := by rw [hval i j, hval k l, htag]
    obtain ⟨hs1, hs2⟩ := Prod.mk.inj hs
    exact ext_slope_intercept
      (Units.ext (mul_left_cancel₀ hscale hs1)) (mul_left_cancel₀ hscale hs2)

private lemma offYAxisPreimage_eq_map_fin4 (P : Finset (ℚ × ℚ)) (f : Fin 4 → ℚ ≃ᵃ[ℚ] ℚ)
    (emb : Fin 4 ↪ ℚ ≃ᵃ[ℚ] ℚ) (hemb : ∀ i, emb i = f i)
    (hpts : P = {toPoint (f 0), toPoint (f 1),
      toPoint (f 2), toPoint (f 3)}) :
    offYAxisPreimage P = univ.map emb := by
  ext g
  simp only [mem_offYAxisPreimage_iff, hpts, mem_insert, mem_singleton, mem_map, mem_univ,
    true_and, hemb]
  exact ⟨fun hg ↦ by rcases hg with h | h | h | h <;>
      first | exact ⟨0, toPoint.injective h.symm⟩ |
        exact ⟨1, toPoint.injective h.symm⟩ |
        exact ⟨2, toPoint.injective h.symm⟩ |
        exact ⟨3, toPoint.injective h.symm⟩,
    fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp⟩

private lemma card_nonCollinear_four_eq_four (A : Finset (ℚ ≃ᵃ[ℚ] ℚ))
    (emb : Fin 4 ↪ ℚ ≃ᵃ[ℚ] ℚ) (hA : A = univ.map emb) (tag : Fin 4 × Fin 4 → ℤ × ℤ)
    (htag : ∀ i j k l : Fin 4,
      (emb i)⁻¹ * emb j = (emb k)⁻¹ * emb l ↔ tag (i, j) = tag (k, l))
    (htag01 : tag (0, 1) = tag (2, 3)) (htag10 : tag (1, 0) = tag (3, 2))
    (hstep : ∀ i j : Fin 4, ∀ ab : Fin 4 × Fin 4, tag ab = tag (i, j) →
      (ab.1 = ab.2 ∧ i = j) ∨ (ab.1 = i ∧ ab.2 = j) ∨
        ((i, j), ab) ∈ ({((0, 1), (2, 3)), ((2, 3), (0, 1)),
          ((1, 0), (3, 2)), ((3, 2), (1, 0))} : Finset ((Fin 4 × Fin 4) × (Fin 4 × Fin 4))))
    (hncol0123 : ¬ Collinear ℚ ({toPoint (emb 0), toPoint (emb 1),
      toPoint (emb 2), toPoint (emb 3)} : Set (ℚ × ℚ))) :
    (nonCollinearAffineQuadruples A).card = 4 := by
  let emb4 := (emb.prodMap emb).prodMap (emb.prodMap emb)
  let S4 : Finset (((ℚ ≃ᵃ[ℚ] ℚ) × (ℚ ≃ᵃ[ℚ] ℚ)) × ((ℚ ≃ᵃ[ℚ] ℚ) × (ℚ ≃ᵃ[ℚ] ℚ))) :=
    {emb4 ((0, 1), (2, 3)), emb4 ((2, 3), (0, 1)), emb4 ((1, 0), (3, 2)), emb4 ((3, 2), (1, 0))}
  have hNonCol_eq : nonCollinearAffineQuadruples A = S4 := by
    ext q; rw [mem_nonCollinearAffineQuadruples_iff]
    constructor
    · rintro ⟨hq, hncol⟩
      rw [mem_affineQuadruples_iff, hA] at hq
      obtain ⟨hg, hh, hu, hv, heq⟩ := hq
      obtain ⟨i, _, hi⟩ := mem_map.mp hg; obtain ⟨j, _, hj⟩ := mem_map.mp hh
      obtain ⟨k, _, hk⟩ := mem_map.mp hu; obtain ⟨l, _, hl⟩ := mem_map.mp hv
      have hq_eq : q = emb4 ((i, j), (k, l)) :=
        Prod.ext (Prod.ext hi.symm hj.symm) (Prod.ext hk.symm hl.symm)
      subst hq_eq
      have hne_pair : ¬ (i = j ∧ k = l) ∧ ¬ (i = k ∧ j = l) := by
        refine ⟨fun ⟨hij, hkl⟩ ↦ hncol ?_, fun ⟨hik, hjl⟩ ↦ hncol ?_⟩
        · subst hij; subst hkl
          exact (collinear_pair ℚ (toPoint (emb i))
            (toPoint (emb k))).subset (by
              intro p hp; simp only [emb4, Function.Embedding.prodMap, Set.mem_insert_iff,
                Set.mem_singleton_iff] at hp ⊢; tauto)
        · subst hik; subst hjl
          exact (collinear_pair ℚ (toPoint (emb i))
            (toPoint (emb j))).subset (by
              intro p hp; simp only [emb4, Function.Embedding.prodMap, Set.mem_insert_iff,
                Set.mem_singleton_iff] at hp ⊢; tauto)
      rcases hstep i j (k, l) ((htag i j k l).mp (by simpa [emb4] using heq)).symm with
        ⟨hkl, hij⟩ | ⟨hki, hlj⟩ | hm
      · exact absurd ⟨hij, hkl⟩ hne_pair.1
      · exact absurd ⟨hki.symm, hlj.symm⟩ hne_pair.2
      · simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ |
          ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ <;> simp [S4]
    · intro hmem
      simp only [S4, mem_insert, mem_singleton] at hmem
      rw [mem_affineQuadruples_iff]
      have hm (a : Fin 4) : emb a ∈ A := hA ▸ mem_map_of_mem _ (mem_univ a)
      have hsub : ∀ {a b c d : Fin 4},
          ({toPoint (emb 0), toPoint (emb 1),
            toPoint (emb 2), toPoint (emb 3)} : Set (ℚ × ℚ)) ⊆
            {toPoint (emb a), toPoint (emb b),
             toPoint (emb c), toPoint (emb d)} →
          ¬ Collinear ℚ ({toPoint (emb4 ((a, b), (c, d))).1.1,
            toPoint (emb4 ((a, b), (c, d))).1.2,
            toPoint (emb4 ((a, b), (c, d))).2.1,
            toPoint (emb4 ((a, b), (c, d))).2.2} : Set (ℚ × ℚ)) := fun hs hcol ↦ by
        simp only [emb4, Function.Embedding.prodMap] at hcol
        exact hncol0123 (hcol.subset hs)
      have hperm : ∀ {a b c d : Fin 4}, (∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d) →
          ({toPoint (emb 0), toPoint (emb 1),
            toPoint (emb 2), toPoint (emb 3)} : Set (ℚ × ℚ)) ⊆
            {toPoint (emb a), toPoint (emb b),
             toPoint (emb c), toPoint (emb d)} := fun {a b c d} h p hp ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
        rcases hp with rfl | rfl | rfl | rfl
        · rcases h 0 with h0 | h0 | h0 | h0 <;> simp [h0]
        · rcases h 1 with h1 | h1 | h1 | h1 <;> simp [h1]
        · rcases h 2 with h2 | h2 | h2 | h2 <;> simp [h2]
        · rcases h 3 with h3 | h3 | h3 | h3 <;> simp [h3]
      rcases hmem with rfl | rfl | rfl | rfl
      · exact ⟨⟨hm 0, hm 1, hm 2, hm 3, (htag 0 1 2 3).mpr htag01⟩, hsub (hperm (by omega))⟩
      · exact ⟨⟨hm 2, hm 3, hm 0, hm 1, (htag 2 3 0 1).mpr htag01.symm⟩, hsub (hperm (by omega))⟩
      · exact ⟨⟨hm 1, hm 0, hm 3, hm 2, (htag 1 0 3 2).mpr htag10⟩, hsub (hperm (by omega))⟩
      · exact ⟨⟨hm 3, hm 2, hm 1, hm 0, (htag 3 2 1 0).mpr htag10.symm⟩, hsub (hperm (by omega))⟩
  rw [hNonCol_eq, card_insert_of_notMem (by simp [emb4.injective.eq_iff]),
    card_insert_of_notMem (by simp [emb4.injective.eq_iff]),
    card_insert_of_notMem (by simp [emb4.injective.eq_iff]), card_singleton]

private def ratWitnessAff : Fin 4 → ℚ ≃ᵃ[ℚ] ℚ
  | 0 => ofSlopeIntercept 1 1
  | 1 => ofSlopeIntercept (Units.mk0 2 two_ne_zero) 2
  | 2 => ofSlopeIntercept (Units.mk0 2 two_ne_zero) 1
  | 3 => ofSlopeIntercept (Units.mk0 4 (by norm_num)) 3

private lemma ratWitnessAff_injective : Function.Injective ratWitnessAff := by
  intro i j h
  have hp := congrArg toPoint h
  fin_cases i <;> fin_cases j <;> simp [ratWitnessAff] at hp ⊢

private def ratWitnessTag : Fin 4 × Fin 4 → ℤ × ℤ
  | (0, 0) | (1, 1) | (2, 2) | (3, 3) => (4, 0)
  | (0, 1) | (2, 3) => (8, 4)
  | (1, 0) | (3, 2) => (2, -2)
  | (0, 2) => (8, 0) | (0, 3) => (16, 8) | (1, 2) => (4, -2) | (1, 3) => (8, 2)
  | (2, 0) => (2, 0) | (2, 1) => (4, 2) | (3, 0) => (1, -2) | (3, 1) => (2, -1)

private lemma ratWitness_inv_mul_iff (i j k l : Fin 4) :
    (ratWitnessAff i)⁻¹ * ratWitnessAff j = (ratWitnessAff k)⁻¹ * ratWitnessAff l ↔
      ratWitnessTag (i, j) = ratWitnessTag (k, l) :=
  inv_mul_eq_iff_tag ratWitnessAff ratWitnessTag 4 (by norm_num) (fun a b ↦ by
    fin_cases a <;> fin_cases b <;> simp [ratWitnessAff, ratWitnessTag] <;> norm_num) i j k l

/-- Concrete intended-domain non-vacuity witness on `ℚ × ℚ`: the 4-element off-`y`-axis
configuration `P = {(1, 1), (2, 2), (2, 1), (4, 3)}` contains the explicit non-collinear rooted
quadrangle `((1, 1), (2, 2)), ((2, 1), (4, 3))`, has exact counts `|P| = 4`,
`|𝒬(P)| = |projRootedQuadrangles P| = |nonCollinearAffineQuadruples (offYAxisPreimage P)| = 4`,
and `E(offYAxisPreimage P) = 32`, and satisfies all line-multiplicity hypotheses simultaneously
with `M = 2 ≤ √4` and `m = 2`. -/
theorem quadrangle_rat_witness :
    let P : Finset (ℚ × ℚ) := {(1, 1), (2, 2), (2, 1), (4, 3)}
    P.card = 4 ∧
      (∀ p ∈ P, p.1 ≠ 0) ∧
      (((1, 1), (2, 2)), ((2, 1), (4, 3))) ∈ rootedQuadrangles P ∧
      (rootedQuadrangles P).card = 4 ∧
      (projRootedQuadrangles P).card = 4 ∧
      (nonCollinearAffineQuadruples (offYAxisPreimage P)).card = 4 ∧
      affineEnergy (offYAxisPreimage P) = 32 ∧
      (∀ ℓ : AffineSubspace ℚ (ℚ × ℚ), Module.finrank ℚ ℓ.direction = 1 →
        (AffineSubspace.pointLineIncidences P {ℓ} : ℝ) ≤ Real.sqrt (P.card : ℝ)) ∧
      (∀ c : ℚ, AffineSubspace.pointLineIncidences P {verticalLine c} ≤ 2) := by
  classical
  intro P
  have hP_card : P.card = 4 := by
    rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp),
      card_insert_of_notMem (by simp), card_singleton]
  have hP_off : ∀ p ∈ P, p.1 ≠ 0 := fun p hp ↦ by
    simp only [P, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  let emb : Fin 4 ↪ ℚ ≃ᵃ[ℚ] ℚ := ⟨ratWitnessAff, ratWitnessAff_injective⟩
  have hA_eq : offYAxisPreimage P = univ.map emb :=
    offYAxisPreimage_eq_map_fin4 P ratWitnessAff emb (fun _ ↦ rfl) (by simp [P, ratWitnessAff])
  have hAff_card : affineEnergy (offYAxisPreimage P) = 32 := by
    let emb4 := (emb.prodMap emb).prodMap (emb.prodMap emb)
    have hprod4 : ((offYAxisPreimage P ×ˢ offYAxisPreimage P) ×ˢ
        (offYAxisPreimage P ×ˢ offYAxisPreimage P)) = univ.map emb4 := by
      ext ⟨⟨g, h⟩, ⟨u, v⟩⟩; simp [hA_eq, emb4, Function.Embedding.prodMap]
    rw [affineEnergy_eq_card_affineQuadruples, affineQuadruples_eq_filter, hprod4, filter_map,
      card_map]
    have hfilt : (univ : Finset ((Fin 4 × Fin 4) × (Fin 4 × Fin 4))).filter
        ((fun q ↦ q.1.1⁻¹ * q.1.2 = q.2.1⁻¹ * q.2.2) ∘ emb4) =
        univ.filter (fun t ↦ ratWitnessTag t.1 = ratWitnessTag t.2) := by
      ext ⟨⟨i, j⟩, ⟨k, l⟩⟩
      simpa [emb4, emb, Function.Embedding.prodMap] using ratWitness_inv_mul_iff i j k l
    have hfib : ∀ i j : Fin 4,
        (univ.filter fun q : Fin 4 × Fin 4 ↦ ratWitnessTag (i, j) = ratWitnessTag q).card =
          if i = j then 4 else if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨
            (i = 1 ∧ j = 0) ∨ (i = 3 ∧ j = 2) then 2 else 1 := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> decide
    rw [hfilt, card_filter, Fintype.sum_prod_type]
    simp_rw [← card_filter, Fintype.sum_prod_type, hfib, Fin.sum_univ_four]; norm_num
  have hncol0123 : ¬ Collinear ℚ ({toPoint (ratWitnessAff 0),
      toPoint (ratWitnessAff 1), toPoint (ratWitnessAff 2),
      toPoint (ratWitnessAff 3)} : Set (ℚ × ℚ)) := by
    refine not_collinear_four_of_det_ne_zero ?_
    simp [ratWitnessAff]; norm_num
  have hNonCol_card : (nonCollinearAffineQuadruples (offYAxisPreimage P)).card = 4 :=
    card_nonCollinear_four_eq_four (offYAxisPreimage P) emb hA_eq ratWitnessTag
      ratWitness_inv_mul_iff rfl rfl (fun i j ab hab ↦ by
        fin_cases i <;> fin_cases j <;> revert ab hab <;> decide) hncol0123
  have hProj_card : (projRootedQuadrangles P).card = 4 := by
    rw [card_projRootedQuadrangles_eq_card_nonCollinear hP_off, hNonCol_card]
  have hRoot_mem : (((1, 1), (2, 2)), ((2, 1), (4, 3))) ∈ rootedQuadrangles P := by
    rw [mem_rootedQuadrangles_iff]
    have hpt : toPoint (ratWitnessAff 0) = (1, 1) ∧
        toPoint (ratWitnessAff 1) = (2, 2) ∧
        toPoint (ratWitnessAff 2) = (2, 1) ∧
        toPoint (ratWitnessAff 3) = (4, 3) := by simp [ratWitnessAff]
    refine ⟨by simp [P], by simp [P], by simp [P], by simp [P], ?_⟩
    rw [← hpt.1, ← hpt.2.1, ← hpt.2.2.1, ← hpt.2.2.2, isRootedQuadrangle_toPoint_iff]
    exact ⟨(ratWitness_inv_mul_iff 0 1 2 3).mpr rfl, hncol0123, by
      simp [ratWitnessAff, Units.ext_iff]⟩
  have hProj_eq_Root : projRootedQuadrangles P = rootedQuadrangles P :=
    subset_antisymm (fun ⟨⟨g, h⟩, ⟨u, v⟩⟩ hq ↦ by
      have hqm := mem_projRootedQuadrangles_iff.mp hq
      rcases hqm.2.2.2.2.2.2.2.2 with hfin | ⟨hgu_eq, hhv_eq⟩
      · exact mem_rootedQuadrangles_iff.mpr ⟨hqm.1, hqm.2.1, hqm.2.2.1, hqm.2.2.2.1,
          hqm.2.2.2.2.1, hqm.2.2.2.2.2.1, hqm.2.2.2.2.2.2.1, hqm.2.2.2.2.2.2.2.1, hfin⟩
      · exfalso; have hlr := hqm.2.2.2.2.ne_left_right
        have h_all : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → x.1 = y.1 → x.1 = 2 ∧ y.1 = 2 := by
          intro x hx y hy hne hxy; simp only [P, mem_insert, mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl hne | exact ⟨rfl, rfl⟩ | norm_num at hxy
        have hg2 := h_all g hqm.1 u hqm.2.2.1 hlr.1 hgu_eq
        have hh2 := h_all h hqm.2.1 v hqm.2.2.2.1 hlr.2 hhv_eq
        exact hqm.2.2.2.2.1 ((collinear_iff_exists_line _).mpr <| Or.inl ⟨2,
          fun p hp ↦ by rcases hp with rfl | rfl | rfl | rfl <;>
            first | exact hg2.1 | exact hh2.1 | exact hg2.2 | exact hh2.2⟩))
      (rootedQuadrangles_subset_projRootedQuadrangles P)
  have hRoot_card : (rootedQuadrangles P).card = 4 := by rw [← hProj_eq_Root, hProj_card]
  have hlines : ∀ ℓ : AffineSubspace ℚ (ℚ × ℚ), Module.finrank ℚ ℓ.direction = 1 →
      (AffineSubspace.pointLineIncidences P {ℓ} : ℝ) ≤ Real.sqrt (P.card : ℝ) := fun ℓ hℓ ↦ by
    have h2 : (AffineSubspace.pointLineIncidences P {ℓ} : ℝ) ≤ 2 := by
      exact_mod_cast card_filter_four_le_two_of_det_ne_zero (a := (1, 1)) (b := (2, 2))
        (c := (2, 1)) (d := (4, 3)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hℓ
    have hsq : Real.sqrt (P.card : ℝ) = 2 := by
      rw [hP_card, show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  exact ⟨hP_card, hP_off, hRoot_mem, hRoot_card, hProj_card, hNonCol_card, hAff_card, hlines,
    fun c ↦ card_filter_four_le_two_of_det_ne_zero (a := (1, 1)) (b := (2, 2)) (c := (2, 1))
      (d := (4, 3)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (finrank_direction_verticalLine c)⟩

private def rectAff : Fin 4 → ℚ ≃ᵃ[ℚ] ℚ
  | 0 => ofSlopeIntercept 1 0
  | 1 => ofSlopeIntercept (Units.mk0 2 two_ne_zero) 0
  | 2 => ofSlopeIntercept 1 1
  | 3 => ofSlopeIntercept (Units.mk0 2 two_ne_zero) 1

private lemma rectAff_injective : Function.Injective rectAff := by
  intro i j h; have hp := congrArg toPoint h
  fin_cases i <;> fin_cases j <;> simp [rectAff] at hp ⊢

private def rectTag : Fin 4 × Fin 4 → ℤ × ℤ
  | (0, 0) | (1, 1) | (2, 2) | (3, 3) => (2, 0)
  | (0, 1) | (2, 3) => (4, 0)
  | (1, 0) | (3, 2) => (1, 0)
  | (0, 2) => (2, 2) | (0, 3) => (4, 2) | (1, 2) => (1, 1) | (1, 3) => (2, 1)
  | (2, 0) => (2, -2) | (2, 1) => (4, -2) | (3, 0) => (1, -1) | (3, 1) => (2, -1)

private lemma rect_inv_mul_iff (i j k l : Fin 4) :
    (rectAff i)⁻¹ * rectAff j = (rectAff k)⁻¹ * rectAff l ↔
      rectTag (i, j) = rectTag (k, l) :=
  inv_mul_eq_iff_tag rectAff rectTag 2 two_ne_zero (fun a b ↦ by
    fin_cases a <;> fin_cases b <;> simp [rectAff, rectTag] <;> norm_num) i j k l

/-- Vertical-side separation witness on `{(1, 0), (2, 0), (1, 1), (2, 1)}`:
`((1, 0), (2, 0), (1, 1), (2, 1))` is a projective rooted quadrangle (with vertical sides `gu`
and `hv` meeting at `[0 : 1 : 0] ∈ l_y ∩ l_∞`), not an affine rooted quadrangle, and
`rootedQuadrangles P` is empty while `projRootedQuadrangles P` has cardinality `4`. -/
theorem vertical_rectangle_rat_separation :
    let P : Finset (ℚ × ℚ) := {(1, 0), (2, 0), (1, 1), (2, 1)}
    IsProjRootedQuadrangle ((1 : ℚ), (0 : ℚ)) (2, 0) (1, 1) (2, 1) ∧
      ¬ IsRootedQuadrangle ((1 : ℚ), (0 : ℚ)) (2, 0) (1, 1) (2, 1) ∧
      (((1, 0), (2, 0)), ((1, 1), (2, 1))) ∈ projRootedQuadrangles P ∧
      (rootedQuadrangles P).card = 0 ∧ (projRootedQuadrangles P).card = 4 := by
  classical
  intro P
  have hncol0123 : ¬ Collinear ℚ ({toPoint (rectAff 0),
      toPoint (rectAff 1), toPoint (rectAff 2),
      toPoint (rectAff 3)} : Set (ℚ × ℚ)) := by
    refine not_collinear_four_of_det_ne_zero ?_; simp [rectAff]; norm_num
  have hproj : IsProjRootedQuadrangle ((1 : ℚ), (0 : ℚ)) (2, 0) (1, 1) (2, 1) := by
    have hpt : toPoint (rectAff 0) = (1, 0) ∧
        toPoint (rectAff 1) = (2, 0) ∧
        toPoint (rectAff 2) = (1, 1) ∧
        toPoint (rectAff 3) = (2, 1) := by simp [rectAff]
    rw [← hpt.1, ← hpt.2.1, ← hpt.2.2.1, ← hpt.2.2.2,
      isProjRootedQuadrangle_toPoint_iff]
    exact ⟨(rect_inv_mul_iff 0 1 2 3).mpr rfl, hncol0123⟩
  have hnot_root : ¬ IsRootedQuadrangle ((1 : ℚ), (0 : ℚ)) (2, 0) (1, 1) (2, 1) :=
    fun hr ↦ hr.2.2.2.2.1 rfl
  have hmem_proj : (((1, 0), (2, 0)), ((1, 1), (2, 1))) ∈ projRootedQuadrangles P :=
    mem_projRootedQuadrangles_iff.mpr ⟨by simp [P], by simp [P], by simp [P], by simp [P], hproj⟩
  have hroot_empty : (rootedQuadrangles P).card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    rintro ⟨⟨g, h⟩, ⟨u, v⟩⟩ hq
    obtain ⟨hg, hh, hu, hv, hr⟩ := mem_rootedQuadrangles_iff.mp hq
    have h12 : ∀ x ∈ P, (x.1 = 1 ∨ x.1 = 2) ∧ (x.2 = 0 ∨ x.2 = 1) := fun x hx ↦ by
      simp only [P, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num
    obtain ⟨hg1, hg2⟩ := h12 g hg; obtain ⟨hh1, hh2⟩ := h12 h hh
    obtain ⟨hu1, hu2⟩ := h12 u hu; obtain ⟨hv1, hv2⟩ := h12 v hv
    let mkAff : (x : ℚ × ℚ) → x.1 = 1 ∨ x.1 = 2 → ℚ ≃ᵃ[ℚ] ℚ := fun x hx ↦
      ofSlopeIntercept (Units.mk0 x.1 (by rcases hx with h0 | h0 <;> norm_num [h0])) x.2
    have hpt : ∀ x (hx : x.1 = 1 ∨ x.1 = 2), toPoint (mkAff x hx) = x :=
      fun x hx ↦ by ext <;> simp [mkAff]
    have hsl := congrArg (fun k ↦ (slope k : ℚ))
      (inv_mul_eq_of_isRootedQuadrangle_toPoint
        (g := mkAff g hg1) (h := mkAff h hh1) (u := mkAff u hu1) (v := mkAff v hv1)
        (by dsimp at hr; rwa [hpt g hg1, hpt h hh1, hpt u hu1, hpt v hv1]))
    simp only [slope_inv_mul, Units.val_mul, Units.val_inv_eq_inv_val,
      slope_ofSlopeIntercept, Units.val_mk0, mkAff] at hsl
    obtain ⟨_, hgh, _, _, hgu, hhv, y₀, hygu, hyhv⟩ := hr
    rw [mem_affineSpan_pair_zero_iff hgu] at hygu
    rw [mem_affineSpan_pair_zero_iff hhv] at hyhv
    dsimp at hgh hgu hhv hygu hyhv
    have hgh_fst : g.1 = h.1 ∧ u.1 = v.1 := by
      rcases hg1 with h1 | h1 <;> rcases hh1 with h2 | h2 <;>
        rcases hu1 with h3 | h3 <;> rcases hv1 with h4 | h4 <;>
        simp [h1, h2, h3, h4] at hgu hhv hsl ⊢ <;> norm_num at hsl
    have heq_y : g.2 = h.2 := by
      rw [← hgh_fst.1, ← hgh_fst.2] at hyhv
      rcases hg1 with h1 | h1 <;> rcases hu1 with h3 | h3 <;>
        (try exact absurd (h1.trans h3.symm) hgu) <;>
        (rw [h1, h3] at hygu hyhv;
         rcases hg2 with a | a <;> rcases hu2 with b | b <;>
           rcases hh2 with c | c <;> rcases hv2 with d | d <;>
           norm_num [a, b, c, d] at hygu hyhv ⊢ <;> linarith)
    exact hgh (Prod.ext hgh_fst.1 heq_y)
  have hproj_card : (projRootedQuadrangles P).card = 4 := by
    have hP_off : ∀ p ∈ P, p.1 ≠ 0 := fun p hp ↦ by
      simp only [P, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> norm_num
    let emb : Fin 4 ↪ ℚ ≃ᵃ[ℚ] ℚ := ⟨rectAff, rectAff_injective⟩
    have hA_eq : offYAxisPreimage P = univ.map emb :=
      offYAxisPreimage_eq_map_fin4 P rectAff emb (fun _ ↦ rfl) (by simp [P, rectAff])
    rw [card_projRootedQuadrangles_eq_card_nonCollinear hP_off]
    exact card_nonCollinear_four_eq_four (offYAxisPreimage P) emb hA_eq rectTag rect_inv_mul_iff
      rfl rfl (fun i j ab hab ↦ by fin_cases i <;> fin_cases j <;> revert ab hab <;> decide)
      hncol0123
  exact ⟨hproj, hnot_root, hmem_proj, hroot_empty, hproj_card⟩

end Witnesses

end Papers.arxiv_1911_03401

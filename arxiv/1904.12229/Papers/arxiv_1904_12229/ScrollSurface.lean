module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Rodríguez Peña, "The Poincar\'e
   Problem for foliations on Compact Toric Orbifolds", arXiv:1904.12229v2,
   https://arxiv.org/abs/1904.12229. Original paper copyright (c) 2019-2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Toric.SupportFunction.Convexity
public import PaperLib.Geometry.Toric.NormalFan
public import Papers.arxiv_1904_12229.RationalScroll
public import Papers.arxiv_1904_12229.ScrollPolytope
public import TauCeti.Geometry.Toric.Analytic.Fan.Map.Equiv

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases

/-!
# Rational Scroll Projectivity, 2D Polygon `P_{a,b}`, and Hirzebruch Isomorphism

This module continues the polytope and fan formalization of Section 2.4, Example 3 (lines 476–480
and 488–490) of `arXiv:1904.12229v2` on top of `ScrollPolytope.lean`:
- Projectivity of every `n`-dimensional scroll `𝔽(a₀,…,a_{n-1})` (`2 ≤ n`, `1 ≤ a₀`, `Monotone a`)
  via a strictly upper convex integral support function
  `exists_isStrictlyUpperConvex_rationalScrollFan`.
- The two-dimensional rational scroll polygon `P_{a,b} = Conv(0, a e₁, e₂, b e₁ + e₂)`
  (`1 ≤ a ≤ b`), exact lattice-point count `#(P_{a,b} ∩ ℤ²) = a + b + 2`, unimodular fan
  equivalence `scrollToHirzebruchFanEquiv` identifying `rationalScrollFan ![a, b]` with
  `hirzebruchNormalFan (b - a)`, and analytic isomorphism `scroll_analyticIso_hirzebruch`
  (`𝔽(a, b) ≅ ℋ_{b - a}`).

## Main declarations
- `Papers.arxiv_1904_12229.exists_isStrictlyUpperConvex_rationalScrollFan`.
- `Papers.arxiv_1904_12229.scrollPolygon2D`,
  `Papers.arxiv_1904_12229.scrollPolygon2D_eq_convexHull`,
  `Papers.arxiv_1904_12229.ncard_latticePoints_scrollPolygon2D`,
  `Papers.arxiv_1904_12229.scrollToHirzebruchFanEquiv`,
  `Papers.arxiv_1904_12229.scroll_analyticIso_hirzebruch`.

## Formalization Notes
Compiled source `main.tex` (`arXiv:1904.12229v2`), Section 2.4,
Example 3 (lines 476–480 and 488–490). Lines 481–486 write `ℙ^{a+b+2}`, `ℙ^{a+1}`, `ℙ^{b+1}`,
and `$P_{a,b}$ is the Zariski closure`; see `Papers.arxiv_1904_12229.ScrollEmbedding` and
`Papers.arxiv_1904_12229.Errata`.
-/

public section

namespace Papers.arxiv_1904_12229

open TauCeti TauCeti.Toric

section ScrollSurface

/-! ### 1. Projectivity via Strictly Upper Convex Integral Support Function -/

/-- **Projectivity witness**: `rationalScrollFan hn a` (`2 ≤ n`, `1 ≤ a₀`, `Monotone a`) admits a
strictly upper convex integral support function, proving `𝔽(a₀,…,a_{n-1})` is a smooth
projective toric variety. -/
theorem exists_isStrictlyUpperConvex_rationalScrollFan {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℤ}
    (ha_pos : 1 ≤ a ⟨0, by omega⟩) (ha_mono : Monotone a) :
    ∃ ψ : (rationalScrollFan hn a).SupportFunction, ψ.IsStrictlyUpperConvex := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let z0 : Fin n := ⟨0, by omega⟩
  let scale : ℤ := 2 * (n + 1 : ℤ)
  let centerVec : Fin n → ℤ := fun k ↦ if k = z0 then (n + 1 : ℤ) * a z0 else 1
  let center : StrongDual ℝ (Fin n → ℝ) := scrollDual fun k ↦ (centerVec k : ℝ)
  let shiftVert (p : Fin 2 × Fin n) : StrongDual ℝ (Fin n → ℝ) :=
    (scale : ℝ) • scrollVertex hn a p.1 p.2 - center
  let minVert (v : Fin n → ℝ) : ℝ :=
    Finset.univ.inf' Finset.univ_nonempty fun p : Fin 2 × Fin n ↦ shiftVert p v
  let K : ℕ := Nat.factorial (2 * n)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hle_vert (v : Fin n → ℝ) (p : Fin 2 × Fin n) : minVert v ≤ shiftVert p v :=
    Finset.inf'_le (f := fun q : Fin 2 × Fin n ↦ shiftVert q v) (Finset.mem_univ p)
  let Φ := rationalScrollFan hn a
  have hFan := scrollPolytopeNormalFan_eq_rationalScrollFan hn ha_pos ha_mono
  let hΔ := isDelzant_scrollPolytope hn ha_pos ha_mono
  have hshift_int (p : Fin 2 × Fin n) : ∃ m : (Fin n → ℤ) →+ ℤ,
      ∀ v : Fin n → ℝ, shiftVert p v = Φ.lattice.realCharacter m v := by
    let coeff : Fin n → ℤ := fun k ↦
      scale * (if k = z0 then (if p.1 = 0 then 0 else a p.2) else if k = p.2 then 1 else 0) -
        centerVec k
    let m : (Fin n → ℤ) →+ ℤ :=
      { toFun := fun w ↦ ∑ k : Fin n, coeff k * w k
        map_zero' := by simp
        map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib] }
    refine ⟨m, fun v ↦ ?_⟩
    have hv : v = ∑ k : Fin n, v k • Pi.single k (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    simp_rw [map_smul, smul_eq_mul]
    have hlat (k : Fin n) : Φ.lattice.realCharacter m (Pi.single k (1 : ℝ)) = (coeff k : ℝ) := by
      have hpk : Pi.single k (1 : ℝ) = intCastVec (Pi.single k (1 : ℤ)) := by
        rw [intCastVec_def]
        ext j; simp [Pi.single_apply]
      rw [hpk, Φ.lattice.realCharacter_apply]
      simp [m, Pi.single_apply]
    simp_rw [hlat]
    simp only [shiftVert, sub_apply, smul_apply,
      smul_eq_mul, center, scrollDual_apply, scrollVertex_def, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [coeff, Int.cast_sub, Int.cast_mul]; split_ifs <;> push_cast <;> ring
  have hchar : ∀ (σ : PointedCone ℝ (Fin n → ℝ)) (_ : σ ∈ Φ.cones),
      ∃ m : (Fin n → ℤ) →+ ℤ,
        (∀ x ∈ σ, (K : ℝ) * minVert x = Φ.lattice.realCharacter m x) ∧
        ∀ y : Φ.support, y.1 ∉ σ → (K : ℝ) * minVert y.1 < Φ.lattice.realCharacter m y.1 := by
    intro σ hσ
    dsimp only [Φ] at hσ
    rw [← hFan, hΔ.mem_normalFan_cones (isIntegralLattice_intCast n)] at hσ
    obtain ⟨x, hx, rfl⟩ := hσ
    have hxc : x ∈ convexHull ℝ
        (Set.range fun p : Fin 2 × Fin n ↦ scrollVertex hn a p.1 p.2) := by
      simpa [scrollVertices_def] using
        (convexHull_scrollVertices_eq_facetPolyhedron hn ha_pos ha_mono ▸ hx :
          x ∈ convexHull ℝ (scrollVertices hn a))
    rw [convexHull_range_eq_exists_affineCombination] at hxc
    obtain ⟨s_sub, w_sub, hw0_sub, hwsum_sub, hw_eq_sub⟩ := hxc
    let w : Fin 2 × Fin n → ℝ := fun p ↦ if p ∈ s_sub then w_sub p else 0
    have hw0 (p : Fin 2 × Fin n) : 0 ≤ w p := by
      dsimp [w]; split_ifs with hp
      · exact hw0_sub p hp
      · exact le_rfl
    have hwsum : ∑ p : Fin 2 × Fin n, w p = 1 := by
      calc ∑ p : Fin 2 × Fin n, w p
          = ∑ p ∈ s_sub, w_sub p := by simp [w, Finset.sum_ite_mem]
        _ = 1 := hwsum_sub
    have hw_eq : ∑ p : Fin 2 × Fin n, w p • scrollVertex hn a p.1 p.2 = x := by
      calc ∑ p : Fin 2 × Fin n, w p • scrollVertex hn a p.1 p.2
          = ∑ p ∈ s_sub, w_sub p • scrollVertex hn a p.1 p.2 := by
            simp [w, ite_smul, Finset.sum_ite_mem]
        _ = Finset.affineCombination ℝ s_sub
              (fun p : Fin 2 × Fin n ↦ scrollVertex hn a p.1 p.2) w_sub :=
            (Finset.affineCombination_eq_linear_combination s_sub _ w_sub hwsum_sub).symm
        _ = x := hw_eq_sub
    let x' : StrongDual ℝ (Fin n → ℝ) := (scale : ℝ) • x - center
    let Sx : Finset (Fin 2 × Fin n) := Finset.univ.filter fun p ↦ 0 < w p
    have hSx_ne : Sx.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
      have h0 : ∑ p : Fin 2 × Fin n, w p = 0 := Finset.sum_eq_zero fun p _ ↦
        le_antisymm (not_lt.1 (hemp (Finset.mem_univ p))) (hw0 p)
      linarith
    have hx_eval (v : Fin n → ℝ) : x' v = ∑ p ∈ Sx, w p * shiftVert p v := by
      have hx_w : x v = ∑ p : Fin 2 × Fin n, w p * scrollVertex hn a p.1 p.2 v := by
        rw [← hw_eq, FunLike.coe_sum, Finset.sum_apply]
        simp [smul_apply, smul_eq_mul]
      have hx'_w : x' v = ∑ p : Fin 2 × Fin n, w p * shiftVert p v := by
        simp only [x', sub_apply, smul_apply, smul_eq_mul,
          hx_w, shiftVert, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          hwsum, one_mul]
        congr 1; refine Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hx'_w]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_).symm
      have hwp0 : w p = 0 := le_antisymm (not_lt.1 (by simpa [Sx] using hp)) (hw0 p)
      simp [hwp0]
    have hx_sum : ∑ p ∈ Sx, w p = 1 := by
      rw [← hwsum]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_
      exact le_antisymm (not_lt.1 (by simpa [Sx] using hp)) (hw0 p)
    have hmin_of_mem {v : Fin n → ℝ}
        (hv : v ∈ activeNormalCone ((Int.castAddHom ℝ).compLeft (Fin n))
          (scrollGenerator hn a) (scrollPolytopeSupport hn a) x) :
        ∀ p ∈ Sx, shiftVert p v = minVert v := by
      have hxv_le (q : Fin 2 × Fin n) : x' v ≤ shiftVert q v := by
        have hmem_v : scrollVertex hn a q.1 q.2 ∈ scrollVertices hn a := by
          rw [scrollVertices_def]; exact ⟨q, rfl⟩
        have h1 := apply_le_of_mem_activeNormalCone
          (convexHull_scrollVertices_eq_facetPolyhedron hn ha_pos ha_mono ▸
            subset_convexHull ℝ (scrollVertices hn a) hmem_v) hv
        simp only [x', shiftVert, sub_apply, smul_apply, smul_eq_mul]
        have hsc : (0 : ℝ) ≤ scale := by dsimp [scale]; positivity
        linarith [mul_le_mul_of_nonneg_left h1 hsc]
      have hx_le_min : x' v ≤ minVert v := by
        rw [show minVert v = Finset.univ.inf' Finset.univ_nonempty
          (fun q ↦ shiftVert q v) from rfl]
        exact (Finset.le_inf'_iff Finset.univ_nonempty _).2 fun q _ ↦ hxv_le q
      have hdiff_sum : ∑ p ∈ Sx, w p * (shiftVert p v - minVert v) = 0 := by
        have h1 : ∑ p ∈ Sx, w p * (shiftVert p v - minVert v) = x' v - minVert v := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx_sum, one_mul, hx_eval]
        have h2 : minVert v ≤ x' v := by
          calc minVert v = ∑ p ∈ Sx, w p * minVert v := by rw [← Finset.sum_mul, hx_sum, one_mul]
            _ ≤ ∑ p ∈ Sx, w p * shiftVert p v := Finset.sum_le_sum fun p hp ↦
                mul_le_mul_of_nonneg_left (hle_vert v p) (hw0 p)
            _ = x' v := (hx_eval v).symm
        linarith
      intro p hp
      have hterm0 : w p * (shiftVert p v - minVert v) = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun q _ ↦ mul_nonneg (hw0 q)
          (sub_nonneg.2 (hle_vert v q))) |>.1 hdiff_sum p hp
      have hwp_pos : 0 < w p := (Finset.mem_filter.1 hp).2
      exact sub_eq_zero.1 ((mul_eq_zero.1 hterm0).resolve_left hwp_pos.ne')
    by_cases hbot : activeNormalCone ((Int.castAddHom ℝ).compLeft (Fin n))
        (scrollGenerator hn a) (scrollPolytopeSupport hn a) x = ⊥
    · refine ⟨0, fun v hv ↦ ?_, fun y hy ↦ ?_⟩
      · rw [hbot, Submodule.mem_bot] at hv; subst hv
        have hm0 : minVert 0 = 0 := by
          apply le_antisymm (hle_vert 0 (0, z0) |>.trans (by simp [shiftVert]))
          exact (Finset.le_inf'_iff _ _).2 fun q _ ↦ by simp [shiftVert]
        rw [hm0, mul_zero, map_zero]
      · have hy0 : y.1 ≠ 0 := fun h0 ↦ hy (by rw [hbot]; exact h0 ▸ Submodule.zero_mem _)
        have hneg_min : minVert y.1 < 0 := by
          have hy_sum_pos : 0 < ∑ k : Fin n, y.1 k * y.1 k := by
            have hn0 : ∃ k : Fin n, y.1 k ≠ 0 := by
              by_contra hall; push Not at hall; exact hy0 (funext hall)
            obtain ⟨k₀, hk₀⟩ := hn0
            exact Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (y.1 k))
              ⟨k₀, Finset.mem_univ k₀, mul_self_pos.2 hk₀⟩
          let Mv : ℝ := 1 + ∑ k : Fin n, |y.1 k|
          have hMv_pos : 0 < Mv := by positivity
          let A : ℝ := (∑ j : Fin n, |(a j : ℝ) - a z0|) + 1
          have hA : 1 ≤ A := by
            have hnn : 0 ≤ ∑ j : Fin n, |(a j : ℝ) - a z0| :=
              Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
            dsimp [A]; linarith
          let C : ℝ := 1 / (2 * (n + 1 : ℝ) * A * Mv)
          let step : ℝ := min (1 / (4 : ℝ)) C
          have hstep_pos : 0 < step := by dsimp [step, C]; positivity
          let zPt : StrongDual ℝ (Fin n → ℝ) :=
            ((scale : ℝ)⁻¹) • (center - step • scrollDual y.1)
          have hsc_pos : (0 : ℝ) < scale := by dsimp [scale]; positivity
          have hz_coord (k : Fin n) : zPt (Pi.single k 1) =
              ((centerVec k : ℝ) - step * y.1 k) / (scale : ℝ) := by
            simp only [zPt, smul_apply, sub_apply, smul_eq_mul, center,
              scrollDual_apply_single, div_eq_inv_mul]
          have hz_le_abs (k : Fin n) : |step * y.1 k| ≤ 1 / 2 := by
            have h1 : |y.1 k| ≤ Mv := by
              have hle : |y.1 k| ≤ ∑ j : Fin n, |y.1 j| :=
                Finset.single_le_sum (f := fun j : Fin n ↦ |y.1 j|)
                  (fun j _ ↦ abs_nonneg _) (Finset.mem_univ k)
              linarith
            have hstep_le : step ≤ C := min_le_right _ _
            have hden : 1 ≤ (n + 1 : ℝ) * A := by
              have hB : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
              exact one_le_mul_of_one_le_of_one_le hB hA
            calc |step * y.1 k| = step * |y.1 k| := by rw [abs_mul, abs_of_pos hstep_pos]
              _ ≤ C * Mv := mul_le_mul hstep_le h1 (abs_nonneg _) (by positivity)
              _ = 1 / (2 * ((n + 1 : ℝ) * A)) := by
                  dsimp [C]; field_simp
              _ ≤ 1 / 2 := by
                  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
                  linarith
          have hz_in : zPt ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin n))
              (scrollGenerator hn a) (scrollPolytopeSupport hn a) := by
            rw [mem_facetPolyhedron_scroll_iff]
            have ha0_ge1 : (1 : ℝ) ≤ a z0 := by exact_mod_cast ha_pos
            have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
            have hbig : (1 : ℝ) ≤ ((n : ℝ) + 1) * a z0 :=
              one_le_mul_of_one_le_of_one_le hn_ge1 ha0_ge1
            have hz_z0_pos : 0 ≤ zPt (Pi.single z0 1) := by
              rw [hz_coord, div_nonneg_iff]; left
              refine ⟨?_, hsc_pos.le⟩
              have hle := hz_le_abs z0
              have hcv : (centerVec z0 : ℝ) = ((n : ℝ) + 1) * a z0 := by simp [centerVec]
              linarith [le_abs_self (step * y.1 z0)]
            have hz_k_pos (k : Fin n) (hk : k ≠ z0) : 0 ≤ zPt (Pi.single k 1) := by
              rw [hz_coord, div_nonneg_iff]; left
              refine ⟨?_, hsc_pos.le⟩
              have hle := hz_le_abs k
              have hcv : (centerVec k : ℝ) = 1 := by simp [centerVec, hk]
              linarith [le_abs_self (step * y.1 k)]
            have hz_sum_le : ∑ k ∈ Finset.univ.erase z0, zPt (Pi.single k 1) ≤ 1 := by
              have hterm (k : Fin n) (hk : k ∈ Finset.univ.erase z0) :
                  zPt (Pi.single k 1) ≤ 3 / (2 * (scale : ℝ)) := by
                rw [hz_coord, div_le_div_iff₀ hsc_pos (by positivity)]
                have hcv : (centerVec k : ℝ) = 1 := by
                  simp [centerVec, Finset.ne_of_mem_erase hk]
                have hle := hz_le_abs k
                have hstep_b : -(1 / 2 : ℝ) ≤ step * y.1 k := by
                  linarith [neg_abs_le (step * y.1 k)]
                have hlhs : ((centerVec k : ℝ) - step * y.1 k) * (2 * (scale : ℝ)) ≤
                    (3 / 2 : ℝ) * (2 * (scale : ℝ)) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                linarith
              calc ∑ k ∈ Finset.univ.erase z0, zPt (Pi.single k 1)
                  ≤ ∑ _k ∈ Finset.univ.erase z0, 3 / (2 * (scale : ℝ)) :=
                    Finset.sum_le_sum hterm
                _ = ((n : ℝ) - 1) * 3 / (2 * (2 * ((n : ℝ) + 1))) := by
                    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z0),
                      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                    have hn2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
                      rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
                    have hsc_e : (scale : ℝ) = 2 * ((n : ℝ) + 1) := by
                      dsimp [scale]; push_cast; ring
                    rw [hn2, hsc_e]; ring
                _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
            have hz_top : zPt (Pi.single z0 1) ≤ (a z0 : ℝ) +
                ∑ k ∈ Finset.univ.erase z0, ((a k : ℝ) - a z0) * zPt (Pi.single k 1) := by
              have hsum_nn : 0 ≤ ∑ k ∈ Finset.univ.erase z0,
                  ((a k : ℝ) - a z0) * zPt (Pi.single k 1) :=
                Finset.sum_nonneg fun k hk ↦ mul_nonneg
                  (by exact_mod_cast sub_nonneg.2 (ha_mono (Nat.zero_le _ : z0 ≤ k)))
                  (hz_k_pos k (Finset.ne_of_mem_erase hk))
              have hle_a0 : zPt (Pi.single z0 1) ≤ (a z0 : ℝ) := by
                rw [hz_coord, div_le_iff₀ hsc_pos]
                have hcv : (centerVec z0 : ℝ) = ((n : ℝ) + 1) * a z0 := by simp [centerVec]
                have hsc_e : (scale : ℝ) = 2 * ((n : ℝ) + 1) := by dsimp [scale]; push_cast; ring
                have hle := hz_le_abs z0
                have hneg : -(1 / 2 : ℝ) ≤ step * y.1 z0 := by linarith [neg_abs_le (step * y.1 z0)]
                have hrhs : (a z0 : ℝ) * (scale : ℝ) = 2 * (((n : ℝ) + 1) * a z0) := by
                  rw [hsc_e]; ring
                linarith
              linarith
            exact ⟨hz_z0_pos, hz_top, hz_k_pos, hz_sum_le⟩
          have hzc := convexHull_scrollVertices_eq_facetPolyhedron hn ha_pos ha_mono ▸ hz_in
          have hmin_le_zPt : minVert y.1 ≤ ((scale : ℝ) • zPt - center) y.1 := by
            have hmem_half : zPt ∈ {u : StrongDual ℝ (Fin n → ℝ) |
                minVert y.1 ≤ ((scale : ℝ) • u - center) y.1} := by
              refine convexHull_min (fun _ hq ↦ ?_) ?_ hzc
              · rw [scrollVertices_def] at hq; rcases hq with ⟨p, rfl⟩; exact hle_vert y.1 p
              · intro u₁ hu₁ u₂ hu₂ r₁ r₂ hr₁ hr₂ hrsum
                simp only [Set.mem_ofPred_eq, sub_apply,
                  smul_apply, add_apply, smul_eq_mul]
                  at hu₁ hu₂ ⊢
                calc minVert y.1 = r₁ * minVert y.1 + r₂ * minVert y.1 := by
                      rw [← add_mul, hrsum, one_mul]
                  _ ≤ r₁ * ((scale : ℝ) * u₁ y.1 - center y.1) +
                      r₂ * ((scale : ℝ) * u₂ y.1 - center y.1) :=
                      add_le_add (mul_le_mul_of_nonneg_left hu₁ hr₁)
                        (mul_le_mul_of_nonneg_left hu₂ hr₂)
                  _ = (scale : ℝ) * (r₁ * u₁ y.1 + r₂ * u₂ y.1) - center y.1 := by
                      rw [show r₁ * ((scale : ℝ) * u₁ y.1 - center y.1) +
                          r₂ * ((scale : ℝ) * u₂ y.1 - center y.1) =
                          (scale : ℝ) * (r₁ * u₁ y.1 + r₂ * u₂ y.1) -
                            (r₁ + r₂) * center y.1 by ring,
                        hrsum, one_mul]
            exact hmem_half
          have hval : ((scale : ℝ) • zPt - center) y.1 = -(step * ∑ k : Fin n, y.1 k * y.1 k) := by
            have hpt : (scale : ℝ) • zPt - center = -(step • scrollDual y.1) := by
              dsimp [zPt]
              rw [smul_smul, mul_inv_cancel₀ hsc_pos.ne', one_smul]
              abel
            rw [hpt]
            simp [scrollDual_apply]
          linarith [mul_pos hstep_pos hy_sum_pos]
        rw [map_zero]
        exact (mul_neg_of_pos_of_neg hK_pos hneg_min).trans_eq rfl
    · let S : Finset (Fin 2 × Fin n) := Finset.univ.filter fun p ↦
        ∀ v ∈ activeNormalCone ((Int.castAddHom ℝ).compLeft (Fin n))
          (scrollGenerator hn a) (scrollPolytopeSupport hn a) x, shiftVert p v = minVert v
      have hSx_sub : Sx ⊆ S := fun p hp ↦ Finset.mem_filter.2 ⟨Finset.mem_univ p,
        fun v hv ↦ hmin_of_mem hv p hp⟩
      have hS_ne : S.Nonempty := hSx_ne.mono hSx_sub
      have hS_card_pos : 0 < S.card := hS_ne.card_pos
      have hS_card_le : S.card ≤ 2 * n := by
        simpa [Fintype.card_prod, Fintype.card_fin] using Finset.card_le_univ S
      have hdiv : (K / S.card) * S.card = K := by
        have hdvd : S.card ∣ K := Nat.dvd_factorial hS_card_pos hS_card_le
        exact Nat.div_mul_cancel hdvd
      let c : ℕ := K / S.card
      have hc_pos : 0 < (c : ℝ) := by
        exact_mod_cast Nat.div_pos (hS_card_le.trans (Nat.self_le_factorial _)) hS_card_pos
      have hc_mul : (c : ℝ) * (S.card : ℝ) = (K : ℝ) := by exact_mod_cast hdiv
      choose m_of hm_of using hshift_int
      let m : (Fin n → ℤ) →+ ℤ := (c : ℤ) • ∑ p ∈ S, m_of p
      have hm_real (v : Fin n → ℝ) :
          Φ.lattice.realCharacter m v = (c : ℝ) * ∑ p ∈ S, shiftVert p v := by
        dsimp only [m]
        rw [map_zsmul, map_sum]
        have happly :
            ((c : ℤ) • ∑ p ∈ S, Φ.lattice.realCharacter (m_of p)) v =
              (c : ℝ) * ∑ p ∈ S, Φ.lattice.realCharacter (m_of p) v := by
          simp [LinearMap.sum_apply]
        rw [happly]
        congr 1
        exact Finset.sum_congr rfl fun p _ ↦ (hm_of p v).symm
      refine ⟨m, fun v hv ↦ ?_, fun y hy ↦ ?_⟩
      · rw [hm_real]
        have hsum : ∑ p ∈ S, shiftVert p v = (S.card : ℝ) * minVert v := by
          calc ∑ p ∈ S, shiftVert p v
              = ∑ _p ∈ S, minVert v :=
                Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.1 hp).2 v hv
            _ = (S.card : ℝ) * minVert v := by simp [nsmul_eq_mul]
        rw [hsum, ← mul_assoc, hc_mul]
      · rw [hm_real]
        have hnot : ¬ ∀ p ∈ S, shiftVert p y.1 = minVert y.1 := by
          intro hall
          have hy_mem : y.1 ∈ activeNormalCone ((Int.castAddHom ℝ).compLeft (Fin n))
              (scrollGenerator hn a) (scrollPolytopeSupport hn a) x := by
            rw [mem_activeNormalCone_iff_forall_le hx]
            intro z hz
            have hyx : x' y.1 = minVert y.1 := by
              rw [hx_eval]
              calc ∑ p ∈ Sx, w p * shiftVert p y.1
                  = ∑ p ∈ Sx, w p * minVert y.1 := Finset.sum_congr rfl fun p hp ↦ by
                    rw [hall p (hSx_sub hp)]
                _ = minVert y.1 := by rw [← Finset.sum_mul, hx_sum, one_mul]
            have hzc := convexHull_scrollVertices_eq_facetPolyhedron hn ha_pos ha_mono ▸ hz
            have hmin_z : minVert y.1 ≤ ((scale : ℝ) • z - center) y.1 := by
              change z ∈ {u : StrongDual ℝ (Fin n → ℝ) |
                  minVert y.1 ≤ ((scale : ℝ) • u - center) y.1}
              refine convexHull_min (fun _ hq ↦ ?_) ?_ hzc
              · rw [scrollVertices_def] at hq; rcases hq with ⟨p, rfl⟩; exact hle_vert y.1 p
              · intro u₁ hu₁ u₂ hu₂ r₁ r₂ hr₁ hr₂ hrsum
                simp only [Set.mem_ofPred_eq, sub_apply,
                  smul_apply, add_apply, smul_eq_mul]
                  at hu₁ hu₂ ⊢
                calc minVert y.1 = r₁ * minVert y.1 + r₂ * minVert y.1 := by
                      rw [← add_mul, hrsum, one_mul]
                  _ ≤ r₁ * ((scale : ℝ) * u₁ y.1 - center y.1) +
                      r₂ * ((scale : ℝ) * u₂ y.1 - center y.1) :=
                      add_le_add (mul_le_mul_of_nonneg_left hu₁ hr₁)
                        (mul_le_mul_of_nonneg_left hu₂ hr₂)
                  _ = (scale : ℝ) * (r₁ * u₁ y.1 + r₂ * u₂ y.1) - center y.1 := by
                      rw [show r₁ * ((scale : ℝ) * u₁ y.1 - center y.1) +
                          r₂ * ((scale : ℝ) * u₂ y.1 - center y.1) =
                          (scale : ℝ) * (r₁ * u₁ y.1 + r₂ * u₂ y.1) -
                            (r₁ + r₂) * center y.1 by ring,
                        hrsum, one_mul]
            have hsc_pos : (0 : ℝ) < scale := by dsimp [scale]; positivity
            simp only [x', sub_apply, smul_apply,
              smul_eq_mul] at hyx hmin_z
            have hmul_le : (scale : ℝ) * x y.1 ≤ (scale : ℝ) * z y.1 := by linarith
            exact le_of_mul_le_mul_left hmul_le hsc_pos
          exact hy hy_mem
        push Not at hnot
        obtain ⟨p₀, hp₀, hp₀_ne⟩ := hnot
        have hp₀_lt : minVert y.1 < shiftVert p₀ y.1 :=
          (hle_vert y.1 p₀).lt_of_ne hp₀_ne.symm
        have hsum_lt : (S.card : ℝ) * minVert y.1 < ∑ p ∈ S, shiftVert p y.1 := by
          rw [show (S.card : ℝ) * minVert y.1 = ∑ _p ∈ S, minVert y.1 by simp [nsmul_eq_mul]]
          exact Finset.sum_lt_sum (fun p _ ↦ hle_vert y.1 p) ⟨p₀, hp₀, hp₀_lt⟩
        calc (K : ℝ) * minVert y.1 = (c : ℝ) * ((S.card : ℝ) * minVert y.1) := by
              rw [← mul_assoc, hc_mul]
          _ < (c : ℝ) * ∑ p ∈ S, shiftVert p y.1 := mul_lt_mul_of_pos_left hsum_lt hc_pos
  refine ⟨⟨fun y ↦ (K : ℝ) * minVert y.1, fun σ hσ ↦ (hchar σ hσ).imp fun m hm ↦ hm.1⟩, ?_⟩
  rw [Fan.SupportFunction.isStrictlyUpperConvex_iff]
  exact hchar

/-! ### 2. 2D Polygon `P_{a,b}`, Lattice Point Count `a + b + 2`, and `𝔽(a, b) ≅ ℋ_{b - a}` -/

/-- The two-dimensional rational scroll polygon `P_{a,b} = Conv(0, a e₁, e₂, b e₁ + e₂)` inside
`(ℝ²)*` (`1 ≤ a ≤ b`). -/
noncomputable def scrollPolygon2D (a b : ℕ) : Set (StrongDual ℝ (Fin 2 → ℝ)) :=
  facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2))
    (scrollGenerator (by decide : 2 ≤ 2) ![(a : ℤ), (b : ℤ)])
    (scrollPolytopeSupport (by decide : 2 ≤ 2) ![(a : ℤ), (b : ℤ)])

/-- Unfolding equation for `scrollPolygon2D`. -/
theorem scrollPolygon2D_def (a b : ℕ) :
    scrollPolygon2D a b = facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2))
      (scrollGenerator (by decide : 2 ≤ 2) ![(a : ℤ), (b : ℤ)])
      (scrollPolytopeSupport (by decide : 2 ≤ 2) ![(a : ℤ), (b : ℤ)]) := by rfl

/-- Vertex convex-hull description `P_{a,b} = Conv(0, a e₁, e₂, b e₁ + e₂)` (`1 ≤ a ≤ b`). -/
theorem scrollPolygon2D_eq_convexHull {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    scrollPolygon2D a b = convexHull ℝ
      ({0, scrollDual ![(a : ℝ), 0], scrollDual ![0, 1], scrollDual ![(b : ℝ), 1]} :
        Set (StrongDual ℝ (Fin 2 → ℝ))) := by
  have hmono : Monotone ![(a : ℤ), (b : ℤ)] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢; omega
  have ha0 : (1 : ℤ) ≤ (![(a : ℤ), (b : ℤ)] : Fin 2 → ℤ) ⟨0, by decide⟩ := by simp; omega
  rw [scrollPolygon2D, ← convexHull_scrollVertices_eq_facetPolyhedron (by decide) ha0 hmono]
  congr 1; ext x
  simp only [scrollVertices_def, Set.mem_range, Prod.exists, Fin.exists_fin_two, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have h10 : scrollVertex (by decide : 2 ≤ 2) ![(a : ℤ), (b : ℤ)] 1 0 =
      scrollDual ![(a : ℝ), 0] := by
    ext v; simp [scrollVertex_apply, Fin.sum_univ_two]
  have h01 : scrollVertex (by decide : 2 ≤ 2) ![(a : ℤ), (b : ℤ)] 0 1 =
      scrollDual ![0, 1] := by
    ext v; simp [scrollVertex_apply, Fin.sum_univ_two]
  have h11 : scrollVertex (by decide : 2 ≤ 2) ![(a : ℤ), (b : ℤ)] 1 1 =
      scrollDual ![(b : ℝ), 1] := by
    ext v; simp [scrollVertex_apply, Fin.sum_univ_two]
  have hz0 : scrollVertex (by decide : 2 ≤ 2) ![(a : ℤ), (b : ℤ)] 0 0 = 0 := by
    ext v; simp [scrollVertex_apply]
  rw [hz0, h10, h01, h11]
  simp only [eq_comm]; tauto

/-- Membership criterion for an integral character `(m₀, m₁) ∈ ℤ²` in `P_{a,b}`. -/
theorem mem_scrollPolygon2D_iff {a b : ℕ} (m : Fin 2 → ℤ) :
    scrollDual (fun k ↦ (m k : ℝ)) ∈ scrollPolygon2D a b ↔
      (m 1 = 0 ∧ 0 ≤ m 0 ∧ m 0 ≤ a) ∨ (m 1 = 1 ∧ 0 ≤ m 0 ∧ m 0 ≤ b) := by
  rw [scrollPolygon2D, mem_facetPolyhedron_scroll_iff]
  have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  simp only [Fin.mk_zero, herase, Finset.sum_singleton, scrollDual_apply_single,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_natCast]
  constructor
  · rintro ⟨hm0, hm_top, hmi, hm1⟩
    have hm1_nn : 0 ≤ m 1 := by exact_mod_cast hmi 1 (by decide)
    have hm1_le : m 1 ≤ 1 := by exact_mod_cast hm1
    have hm0_nn : 0 ≤ m 0 := by exact_mod_cast hm0
    rcases (show m 1 = 0 ∨ m 1 = 1 by omega) with h | h
    · left; refine ⟨h, hm0_nn, ?_⟩
      rw [h, Int.cast_zero, mul_zero, add_zero] at hm_top
      exact_mod_cast hm_top
    · right; refine ⟨h, hm0_nn, ?_⟩
      rw [h, Int.cast_one, mul_one] at hm_top
      have hle : (m 0 : ℝ) ≤ (b : ℝ) := by linarith
      exact_mod_cast hle
  · rintro (⟨h1, h0, ha0⟩ | ⟨h1, h0, hb0⟩)
    · refine ⟨by exact_mod_cast h0, ?_, fun i hi ↦ ?_, by simp [h1]⟩
      · simp only [h1, Int.cast_zero, mul_zero, add_zero]; exact_mod_cast ha0
      · have hi1 : i = 1 := by fin_cases i <;> [exact absurd rfl hi; rfl]
        simp [hi1, h1]
    · refine ⟨by exact_mod_cast h0, ?_, fun i hi ↦ ?_, by simp [h1]⟩
      · simp only [h1, Int.cast_one, mul_one]
        linarith [show (m 0 : ℝ) ≤ b from by exact_mod_cast hb0]
      · have hi1 : i = 1 := by fin_cases i <;> [exact absurd rfl hi; rfl]
        simp [hi1, h1]

/-- **Lattice-point count** (Section 2.4, Example 3, line 478): for all `a, b : ℕ` (in particular
`1 ≤ a ≤ b`), `P_{a,b} ∩ ℤ²` contains exactly `a + b + 2` lattice points. -/
theorem ncard_latticePoints_scrollPolygon2D (a b : ℕ) :
    {m : Fin 2 → ℤ |
        scrollDual (fun k ↦ (m k : ℝ)) ∈ scrollPolygon2D a b}.ncard = a + b + 2 := by
  let S0 : Finset (Fin 2 → ℤ) := (Finset.range (a + 1)).image fun k : ℕ ↦ ![(k : ℤ), 0]
  let S1 : Finset (Fin 2 → ℤ) := (Finset.range (b + 1)).image fun k : ℕ ↦ ![(k : ℤ), 1]
  have hset : {m : Fin 2 → ℤ | scrollDual (fun k ↦ (m k : ℝ)) ∈ scrollPolygon2D a b} =
      ((S0 ∪ S1 : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) := by
    ext m; simp only [Set.mem_ofPred_eq, mem_scrollPolygon2D_iff, Finset.mem_coe,
      Finset.mem_union, Finset.mem_image, Finset.mem_range, S0, S1]
    constructor
    · rintro (⟨h1, h0, ha0⟩ | ⟨h1, h0, hb0⟩)
      · have hm0_cast : ((m 0).toNat : ℤ) = m 0 := Int.toNat_of_nonneg h0
        left; refine ⟨(m 0).toNat, by omega, ?_⟩
        ext k; fin_cases k <;> [simp [hm0_cast]; exact h1.symm]
      · have hm0_cast : ((m 0).toNat : ℤ) = m 0 := Int.toNat_of_nonneg h0
        right; refine ⟨(m 0).toNat, by omega, ?_⟩
        ext k; fin_cases k <;> [simp [hm0_cast]; exact h1.symm]
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · left; simp; omega
      · right; simp; omega
  have hdisj : Disjoint S0 S1 := Finset.disjoint_left.2 fun m hm0 hm1 ↦ by
    simp only [S0, S1, Finset.mem_image] at hm0 hm1
    rcases hm0 with ⟨k₀, _, hk₀⟩; rcases hm1 with ⟨k₁, _, hk₁⟩
    have := congrFun (hk₀.trans hk₁.symm) 1; simp at this
  have hinj0 : Function.Injective (fun k : ℕ ↦ (![(k : ℤ), 0] : Fin 2 → ℤ)) := fun k₁ k₂ h ↦ by
    have := congrFun h 0; simpa using this
  have hinj1 : Function.Injective (fun k : ℕ ↦ (![(k : ℤ), 1] : Fin 2 → ℤ)) := fun k₁ k₂ h ↦ by
    have := congrFun h 0; simpa using this
  rw [hset, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj0, Finset.card_image_of_injective _ hinj1,
    Finset.card_range, Finset.card_range]
  omega

/-- Unimodular lattice equivalence `(x, y) ↦ (x, -y)` identifying the 2D rational normal scroll
`𝔽(a, b)` with the Hirzebruch surface `ℋ_{b - a}` (`1 ≤ a ≤ b`). -/
noncomputable def scrollToHirzebruchFanEquiv {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    FanEquiv (rationalScrollFan (by decide : 2 ≤ 2) ![(a : ℤ), (b : ℤ)])
      (hirzebruchNormalFan ((b : ℤ) - a) (a := (b : ℝ)) (b := (1 : ℝ)) zero_lt_one
        (by exact_mod_cast (by omega : 0 < b))
        (by exact_mod_cast (by omega : ((b : ℤ) - a) * 1 < b))) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hab_lt : (((b : ℤ) - a : ℤ) : ℝ) * 1 < (b : ℝ) := by
    exact_mod_cast (by omega : ((b : ℤ) - a) * 1 < b)
  have hmono : Monotone ![(a : ℤ), (b : ℤ)] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢; omega
  have ha0 : (1 : ℤ) ≤ (![(a : ℤ), (b : ℤ)] : Fin 2 → ℤ) ⟨0, by decide⟩ := by simp; omega
  have hFanEq := scrollPolytopeNormalFan_eq_rationalScrollFan (by decide : 2 ≤ 2) ha0 hmono
  let fZ : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ) :=
    { toFun := fun v ↦ ![v 0, -v 1]
      invFun := fun v ↦ ![v 0, -v 1]
      left_inv := fun v ↦ by ext k; fin_cases k <;> simp
      right_inv := fun v ↦ by ext k; fin_cases k <;> simp
      map_add' := fun u v ↦ by ext k; fin_cases k <;> simp; ring }
  let fR : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ ![v 0, -v 1]
      invFun := fun v ↦ ![v 0, -v 1]
      left_inv := fun v ↦ by ext k; fin_cases k <;> simp
      right_inv := fun v ↦ by ext k; fin_cases k <;> simp
      map_add' := fun u v ↦ by ext k; fin_cases k <;> simp; ring
      map_smul' := fun c v ↦ by ext k; fin_cases k <;> simp }
  have hlat : ∀ v : Fin 2 → ℤ, fR ((Int.castAddHom ℝ).compLeft (Fin 2) v) =
      (Int.castAddHom ℝ).compLeft (Fin 2) (fZ v) := fun v ↦ by
    ext k; fin_cases k <;> simp [fR, fZ]
  let idxEquiv : ScrollRayIdx 2 ≃ Fin 4 :=
    { toFun := fun r ↦ match r with
        | Sum.inl 0 => 0
        | Sum.inr 0 => 1
        | Sum.inr 1 => 2
        | Sum.inl 1 => 3
      invFun := fun j ↦ match j with
        | 0 => Sum.inl 0
        | 1 => Sum.inr 0
        | 2 => Sum.inr 1
        | 3 => Sum.inl 1
      left_inv := fun r ↦ by rcases r with ε | i <;> [fin_cases ε; fin_cases i] <;> rfl
      right_inv := fun j ↦ by fin_cases j <;> rfl }
  have hnorm (r : ScrollRayIdx 2) :
      fZ (scrollGenerator (by decide : 2 ≤ 2) ![(a : ℤ), (b : ℤ)] r) =
        hirzebruchNormal ((b : ℤ) - a) (idxEquiv r) := by
    cases r with
    | inl ε =>
      fin_cases ε <;> ext k <;> fin_cases k <;>
        simp [fZ, idxEquiv, hirzebruchNormal_def, scrollGenerator_inl_zero,
          scrollGenerator_inl_one]
    | inr i =>
      fin_cases i <;> ext k <;> fin_cases k <;>
        simp [fZ, idxEquiv, hirzebruchNormal_def, scrollGenerator_inr, Fin.sum_univ_two]
  let dualFlip (x : StrongDual ℝ (Fin 2 → ℝ)) : StrongDual ℝ (Fin 2 → ℝ) :=
    scrollDual ![x (Pi.single 0 1), 1 - x (Pi.single 1 1)]
  have hdual_mem (x : StrongDual ℝ (Fin 2 → ℝ)) :
      dualFlip x ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2))
        (hirzebruchNormal ((b : ℤ) - a)) (hirzebruchSupport (b : ℝ) 1) ↔
        x ∈ scrollPolygon2D a b := by
    rw [mem_facetPolyhedron_hirzebruch_iff, scrollPolygon2D, mem_facetPolyhedron_scroll_iff]
    have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    simp only [Fin.mk_zero, herase, Finset.sum_singleton, dualFlip, scrollDual_apply_single,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Int.cast_sub, Int.cast_natCast]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      refine ⟨h0, by linarith, fun i hi ↦ ?_, by linarith⟩
      have hi1 : i = 1 := by fin_cases i <;> [exact absurd rfl hi; rfl]
      subst hi1; linarith
    · rintro ⟨h0, h1, hi, hsum⟩
      have h1_nn : 0 ≤ x (Pi.single 1 1) := hi 1 (by decide)
      refine ⟨h0, by linarith, by linarith, by linarith⟩
  have hact_eq (x : StrongDual ℝ (Fin 2 → ℝ)) :
      activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin 2))
        (hirzebruchNormal ((b : ℤ) - a))) (hirzebruchSupport (b : ℝ) 1) (dualFlip x) =
        idxEquiv '' activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin 2))
          (scrollGenerator (by decide : 2 ≤ 2) ![(a : ℤ), (b : ℤ)]))
          (scrollPolytopeSupport (by decide : 2 ≤ 2) ![(a : ℤ), (b : ℤ)]) x := by
    ext j
    obtain ⟨r, rfl⟩ := idxEquiv.surjective j
    simp only [Set.mem_image, idxEquiv.injective.eq_iff, exists_eq_right]
    rw [mem_activeSet, facetPairing_apply, mem_activeSet, facetPairing_apply,
      apply_scrollGenerator]
    have hx_eval : (dualFlip x) ((Int.castAddHom ℝ).compLeft (Fin 2)
        (hirzebruchNormal ((b : ℤ) - a) (idxEquiv r))) =
        facetPairing ((Int.castAddHom ℝ).compLeft (Fin 2))
          (hirzebruchNormal ((b : ℤ) - a)) (idxEquiv r) (dualFlip x) :=
      (facetPairing_apply _ _ _ _).symm
    rw [hx_eval, facetPairing_hirzebruch]
    simp only [dualFlip, scrollDual_apply_single]
    have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    cases r with
    | inl ε =>
      fin_cases ε
      · simp [idxEquiv, hirzebruchSupport_def, scrollPolytopeSupport_inl_zero]
      · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_sub, Int.cast_sub, Int.cast_natCast,
          Fin.mk_one, Equiv.coe_fn_mk, Matrix.cons_val, hirzebruchSupport_def, Fin.zero_eta,
          herase, Finset.sum_singleton, scrollPolytopeSupport_inl_one, idxEquiv]
        constructor <;> intro h <;> linarith
    | inr i =>
      fin_cases i
      · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_sub, Int.cast_sub, Int.cast_natCast,
          Fin.zero_eta, Equiv.coe_fn_mk, hirzebruchSupport_def, ↓reduceIte, herase,
          Finset.sum_singleton, scrollPolytopeSupport_inr, neg_inj, idxEquiv]
        constructor <;> intro h <;> linarith
      · simp [Fin.mk_one, idxEquiv, hirzebruchSupport_def, scrollPolytopeSupport_inr]
  have hcone_map (x : StrongDual ℝ (Fin 2 → ℝ)) :
      PointedCone.map (fR : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
        (activeNormalCone ((Int.castAddHom ℝ).compLeft (Fin 2))
          (scrollGenerator (by decide : 2 ≤ 2) ![(a : ℤ), (b : ℤ)])
          (scrollPolytopeSupport (by decide : 2 ≤ 2) ![(a : ℤ), (b : ℤ)]) x) =
        activeNormalCone ((Int.castAddHom ℝ).compLeft (Fin 2))
          (hirzebruchNormal ((b : ℤ) - a)) (hirzebruchSupport (b : ℝ) 1) (dualFlip x) := by
    rw [activeNormalCone_def, activeNormalCone_def, facetNormalCone_def, facetNormalCone_def]
    change Submodule.map ((fR : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)).restrictScalars _) _ = _
    rw [Submodule.map_span, hact_eq, Set.image_image, Set.image_image]
    congr 1; ext v
    simp only [Set.mem_image, Function.comp_apply, LinearMap.restrictScalars_apply,
      LinearEquiv.coe_coe, hlat, hnorm]
  refine ⟨fZ, fR, hlat, fun σ ↦ ?_⟩
  rw [← hFanEq, hirzebruchNormalFan_def, IsDelzant.mem_normalFan_cones,
    IsDelzant.mem_normalFan_cones]
  refine ⟨fun ⟨x, hx, hσ⟩ ↦ ?_, fun ⟨x, hx, hσ⟩ ↦ ?_⟩
  · have hflip : dualFlip (dualFlip x) = x := by
      ext v
      have hv : v = v 0 • Pi.single 0 (1 : ℝ) + v 1 • Pi.single 1 (1 : ℝ) := by
        ext k; fin_cases k <;> simp
      conv_lhs => rw [hv]
      conv_rhs => rw [hv]
      simp [dualFlip, scrollDual_apply]; ring
    have hx' : dualFlip x ∈ scrollPolygon2D a b := by
      rw [← hdual_mem, hflip]
      exact hx
    refine ⟨dualFlip x, hx', ?_⟩
    have hid : (fR : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)).comp
        (fR : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = LinearMap.id := by
      ext v k; fin_cases k <;> simp [fR]
    have h1 := hcone_map (dualFlip x)
    rw [hflip, ← hσ] at h1
    have h2 := congrArg (PointedCone.map (fR : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))) h1
    rw [PointedCone.map_map, PointedCone.map_map, hid] at h2
    simp [PointedCone.map_id] at h2
    exact h2.symm
  · refine ⟨dualFlip x, (hdual_mem x).2 hx, ?_⟩
    rw [hσ, hcone_map x]

/-- The complex toric surface associated to `rationalScrollFan ![a, b]` (`𝔽(a, b)`) is
analytically isomorphic to the Hirzebruch surface `ℋ_{b - a}` (`1 ≤ a ≤ b`). -/
theorem scroll_analyticIso_hirzebruch {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Nonempty ((rationalScrollFan (by decide : 2 ≤ 2) ![(a : ℤ), (b : ℤ)]).analyticRealization
        (isRegular_rationalScrollFan (by decide : 2 ≤ 2) ![(a : ℤ), (b : ℤ)]) ≅
      (hirzebruchNormalFan ((b : ℤ) - a) (a := (b : ℝ)) (b := (1 : ℝ)) zero_lt_one
        (by exact_mod_cast (by omega : 0 < b))
        (by exact_mod_cast (by omega : ((b : ℤ) - a) * 1 < b))).analyticRealization
        (isRegular_hirzebruchNormalFan ((b : ℤ) - a) (a := (b : ℝ)) (b := (1 : ℝ)) zero_lt_one
          (by exact_mod_cast (by omega : 0 < b))
          (by exact_mod_cast (by omega : ((b : ℤ) - a) * 1 < b)))) :=
  ⟨(scrollToHirzebruchFanEquiv ha hab).analyticIso _ _⟩

end ScrollSurface

end Papers.arxiv_1904_12229

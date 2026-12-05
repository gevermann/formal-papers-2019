module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Bonini, Conor Carroll, Uyen Dinh,
   Sydney Dye, Joshua Frederick, Erin Pearse, "Condensed Ricci Curvature of Complete and Strongly
   Regular Graphs", arXiv:1907.06733 (arXiv:1907.06733v1; Involve 13 (2020) 559-576, DOI
   https://doi.org/10.2140/involve.2020.13.559), https://arxiv.org/abs/1907.06733v1. Original paper
   copyright (c) 2019 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_06733.NormalizedSpectrum

/-!
# Spectral Rigidity and Complete-Graph Characterization for Ricci Curvature

Formalization under standard Lean axioms of Chung's eigenvalue bound and spectral characterization
of complete graphs, the Lin–Lu–Yau graph Lichnerowicz theorem, and complete-graph curvature
rigidity from Section 3 of Bonini,
Carroll, Dinh, Dye, Frederick, and Pearse, *Condensed Ricci Curvature of Complete and Strongly
Regular Graphs* (`arXiv:1907.06733v1`).

## Main declarations

- **Chung's theorem on $\lambda_1$**: `ascNormLapEigenvalue_one_le_div`,
  `ascNormLapEigenvalue_one_le_one_of_ne_top`, `ascNormLapEigenvalue_one_top`,
  `ascNormLapEigenvalue_one_eq_div_iff`, `one_lt_ascNormLapEigenvalue_one_iff`.
- **Graph Lichnerowicz theorem**:
  `le_ascNormLapEigenvalue_one_of_le_linLuYauRicci`.
- **Complete-graph rigidity**:
  `eq_top_iff_one_lt_linLuYauRicci`, `linLuYau_complete_rigidity`.

## Source correspondence

Corresponds to `CompleteSRGraphRicci.tex` (`arXiv:1907.06733v1`):
-  (Chung's bound and spectral characterization of $K_n$):
  `ascNormLapEigenvalue_one_le_div`, `ascNormLapEigenvalue_one_le_one_of_ne_top`,
  `ascNormLapEigenvalue_one_top`, `ascNormLapEigenvalue_one_eq_div_iff`,
  `one_lt_ascNormLapEigenvalue_one_iff`.
-  (Lin–Lu–Yau graph Lichnerowicz theorem):
  `le_ascNormLapEigenvalue_one_of_le_linLuYauRicci`.
- ,  (complete-graph rigidity):
  `eq_top_iff_one_lt_linLuYauRicci`, `linLuYau_complete_rigidity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1907_06733

open Finset Matrix SimpleGraph
open scoped BigOperators

/-! ### 1. Chung's Theorem on `λ₁` -/

section ChungTheorem

private lemma degree_pos_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) :
    0 < G.degree v := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hG.preconnected v w
  cases p with
  | nil => exact absurd rfl hw
  | cons hadj _ => exact hadj.degree_pos_left

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Chung's upper bound on `λ₁`.** On any finite simple graph with `n ≥ 2` vertices,
`λ₁ ≤ n / (n - 1)`. -/
theorem ascNormLapEigenvalue_one_le_div {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) :
    ascNormLapEigenvalue G ⟨1, hcard⟩ ≤ (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) := by
  have hn1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
    linarith
  by_cases hG : G.Connected
  · have : Nonempty V := hG.nonempty
    have hsum : ∑ i : Fin (Fintype.card V), ascNormLapEigenvalue G i = (Fintype.card V : ℝ) :=
      sum_ascNormLapEigenvalue_eq_card hG hcard
    let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
    have hsplit := Finset.add_sum_erase Finset.univ (ascNormLapEigenvalue G) (Finset.mem_univ i₀)
    have h0 : ascNormLapEigenvalue G i₀ = 0 := ascNormLapEigenvalue_zero G
    have hlow : ((Fintype.card V : ℝ) - 1) * ascNormLapEigenvalue G ⟨1, hcard⟩ ≤
        ∑ i ∈ Finset.univ.erase i₀, ascNormLapEigenvalue G i := by
      have hcard_er : (#(Finset.univ.erase i₀) : ℝ) = (Fintype.card V : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub (by omega), Nat.cast_one]
      calc ((Fintype.card V : ℝ) - 1) * ascNormLapEigenvalue G ⟨1, hcard⟩
          = ∑ _i ∈ Finset.univ.erase i₀, ascNormLapEigenvalue G ⟨1, hcard⟩ := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_er]
        _ ≤ ∑ i ∈ Finset.univ.erase i₀, ascNormLapEigenvalue G i := by
            refine Finset.sum_le_sum fun i hi ↦ ascNormLapEigenvalue_mono G ?_
            have hne : i.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
            change 1 ≤ i.val
            omega
    rw [le_div_iff₀ hn1]
    linarith
  · rw [ascNormLapEigenvalue_one_eq_zero_of_not_connected hG hcard]
    positivity

omit [DecidableEq V] in
private lemma sum_pair_support_eq {u v : V} (huv : u ≠ v) (g : V → ℝ) (h : V → ℝ)
    (hrest : ∀ w : V, w ≠ u → w ≠ v → h w = 0) :
    ∑ w : V, g w * h w = g u * h u + g v * h v := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
  have h0 : ∑ w ∈ (Finset.univ.erase u).erase v, g w * h w = 0 :=
    Finset.sum_eq_zero fun w hw ↦ by
      have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
      have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      rw [hrest w hwu hwv, mul_zero]
  rw [h0, add_zero]

/-- **Chung's non-completeness bound.** On any non-complete finite simple graph with at least two
vertices, `λ₁ ≤ 1`. -/
theorem ascNormLapEigenvalue_one_le_one_of_ne_top {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) (hne : G ≠ ⊤) :
    ascNormLapEigenvalue G ⟨1, hcard⟩ ≤ 1 := by
  by_cases hG : G.Connected
  · obtain ⟨u, v, huv_ne, hnadj⟩ : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
      by_contra hcon
      push Not at hcon
      apply hne
      ext a b
      exact ⟨fun hab ↦ hab.ne, fun hab ↦ hcon a b hab⟩
    have hdu : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (degree_pos_of_connected hG hcard u)
    have hdv : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr (degree_pos_of_connected hG hcard v)
    let f : V → ℝ := fun w ↦
      if w = u then (G.degree v : ℝ) else if w = v then -(G.degree u : ℝ) else 0
    have hf_u : f u = (G.degree v : ℝ) := by simp [f]
    have hf_v : f v = -(G.degree u : ℝ) := by simp [f, huv_ne.symm]
    have hf_rest : ∀ w : V, w ≠ u → w ≠ v → f w = 0 := fun w hwu hwv ↦ by simp [f, hwu, hwv]
    let y : V → ℝ := G.sqrtDegMatrix *ᵥ f
    have hy_orth : dotProduct y (fun w ↦ Real.sqrt (G.degree w)) = 0 := by
      have hdeg_f : ∀ w : V, y w * Real.sqrt (G.degree w) = (G.degree w : ℝ) * f w := fun w ↦ by
        dsimp only [y]
        rw [sqrtDegMatrix_mulVec_apply, mul_comm (Real.sqrt (G.degree w)) (f w), mul_assoc,
          Real.mul_self_sqrt (Nat.cast_nonneg _), mul_comm]
      simp only [dotProduct, hdeg_f]
      rw [sum_pair_support_eq huv_ne (fun w ↦ (G.degree w : ℝ)) f hf_rest, hf_u, hf_v]
      ring
    have hy_norm : dotProduct y y =
        (G.degree u : ℝ) * (G.degree v : ℝ) ^ 2 + (G.degree v : ℝ) * (G.degree u : ℝ) ^ 2 := by
      have hsq : ∀ w : V, y w * y w = (G.degree w : ℝ) * (f w ^ 2) := fun w ↦ by
        dsimp only [y]
        rw [sqrtDegMatrix_mulVec_apply]
        calc (Real.sqrt (G.degree w) * f w) * (Real.sqrt (G.degree w) * f w)
            = (Real.sqrt (G.degree w) * Real.sqrt (G.degree w)) * f w ^ 2 := by ring
          _ = (G.degree w : ℝ) * f w ^ 2 := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
      simp only [dotProduct, hsq]
      rw [sum_pair_support_eq huv_ne (fun w ↦ (G.degree w : ℝ)) (fun w ↦ f w ^ 2)
          (fun w hwu hwv ↦ by simp [hf_rest w hwu hwv]), hf_u, hf_v]
      ring
    have hy_pos : 0 < dotProduct y y := by rw [hy_norm]; positivity
    have hquad_eq : dotProduct y (G.normLapMatrix *ᵥ y) = dotProduct y y := by
      rw [G.dotProduct_normLapMatrix_mulVec_sqrtDeg f]
      have hLu : (G.lapMatrix ℝ *ᵥ f) u = (G.degree u : ℝ) * f u := by
        rw [G.lapMatrix_mulVec_apply]
        have hsum0 : ∑ w ∈ G.neighborFinset u, f w = 0 :=
          Finset.sum_eq_zero fun w hw ↦ by
            have hadj := (G.mem_neighborFinset u w).mp hw
            exact hf_rest w hadj.ne.symm (fun h ↦ hnadj (h ▸ hadj))
        rw [hsum0, sub_zero]
      have hLv : (G.lapMatrix ℝ *ᵥ f) v = (G.degree v : ℝ) * f v := by
        rw [G.lapMatrix_mulVec_apply]
        have hsum0 : ∑ w ∈ G.neighborFinset v, f w = 0 :=
          Finset.sum_eq_zero fun w hw ↦ by
            have hadj := (G.mem_neighborFinset v w).mp hw
            exact hf_rest w (fun h ↦ hnadj (h ▸ hadj.symm)) hadj.ne.symm
        rw [hsum0, sub_zero]
      change ∑ w : V, f w * (G.lapMatrix ℝ *ᵥ f) w = dotProduct y y
      rw [show (∑ w : V, f w * (G.lapMatrix ℝ *ᵥ f) w) =
          ∑ w : V, (G.lapMatrix ℝ *ᵥ f) w * f w from
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
      rw [sum_pair_support_eq huv_ne (fun w ↦ (G.lapMatrix ℝ *ᵥ f) w) f hf_rest,
        hLu, hLv, hf_u, hf_v, hy_norm]
      ring
    have hray := ascNormLapEigenvalue_one_mul_dotProduct_le hG hcard hy_orth
    rw [hquad_eq] at hray
    exact (mul_le_iff_le_one_left hy_pos).mp hray
  · rw [ascNormLapEigenvalue_one_eq_zero_of_not_connected hG hcard]
    norm_num

private lemma dotProduct_normLapMatrix_top_mulVec_le (hcard : 2 ≤ Fintype.card V)
    [DecidableRel (⊤ : SimpleGraph V).Adj] (z : V → ℝ) :
    dotProduct z ((⊤ : SimpleGraph V).normLapMatrix *ᵥ z) ≤
      ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) * dotProduct z z := by
  have hn1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
    linarith
  have hdeg : ∀ w : V, ((⊤ : SimpleGraph V).degree w : ℝ) = (Fintype.card V : ℝ) - 1 :=
    fun w ↦ top_degree_real (by omega) w
  rw [dotProduct_normLapMatrix_mulVec_eq_half_sum]
  have hsum_eq :
      (∑ u : V, ∑ v : V,
          if (⊤ : SimpleGraph V).Adj u v then
            (z u / Real.sqrt ((⊤ : SimpleGraph V).degree u) -
              z v / Real.sqrt ((⊤ : SimpleGraph V).degree v)) ^ 2
          else 0) =
        ((Fintype.card V : ℝ) - 1)⁻¹ * ∑ u : V, ∑ v : V, (z u - z v) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : u = v
    · subst huv
      simp
    · have hadj : (⊤ : SimpleGraph V).Adj u v := huv
      simp only [hadj, ite_true]
      rw [hdeg u, hdeg v, ← sub_div, div_pow, Real.sq_sqrt hn1.le, div_eq_inv_mul]
  have hpair : ∑ u : V, ∑ v : V, (z u - z v) ^ 2 =
      2 * (Fintype.card V : ℝ) * dotProduct z z - 2 * (∑ u : V, z u) ^ 2 := by
    have hterm : ∀ u v : V, (z u - z v) ^ 2 = z u ^ 2 + z v ^ 2 - 2 * z u * z v := fun u v ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have h1 : ∑ u : V, (Fintype.card V : ℝ) * z u ^ 2 +
        (Fintype.card V : ℝ) * ∑ v : V, z v ^ 2 =
        2 * (Fintype.card V : ℝ) * dotProduct z z := by
      rw [← Finset.mul_sum]
      have hdot : dotProduct z z = ∑ u : V, z u ^ 2 := by simp [dotProduct, sq]
      rw [hdot]
      ring
    have h2 : ∑ u : V, ∑ v : V, 2 * z u * z v = 2 * (∑ u : V, z u) ^ 2 := by
      calc ∑ u : V, ∑ v : V, 2 * z u * z v
          = ∑ u : V, (2 * z u) * ∑ v : V, z v := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.mul_sum]
        _ = (∑ u : V, 2 * z u) * ∑ v : V, z v := (Finset.sum_mul _ _ _).symm
        _ = 2 * (∑ u : V, z u) ^ 2 := by rw [← Finset.mul_sum]; ring
    rw [h1, h2]
  rw [hsum_eq, hpair]
  have hle : 2 * (Fintype.card V : ℝ) * dotProduct z z - 2 * (∑ u : V, z u) ^ 2 ≤
      2 * (Fintype.card V : ℝ) * dotProduct z z := by
    linarith [sq_nonneg (∑ u : V, z u)]
  calc 2⁻¹ * (((Fintype.card V : ℝ) - 1)⁻¹ *
          (2 * (Fintype.card V : ℝ) * dotProduct z z - 2 * (∑ u : V, z u) ^ 2))
      ≤ 2⁻¹ * (((Fintype.card V : ℝ) - 1)⁻¹ * (2 * (Fintype.card V : ℝ) * dotProduct z z)) := by
        gcongr
    _ = ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) * dotProduct z z := by
        field_simp [hn1.ne']

/-- **Exact `λ₁` on complete graphs.** On `⊤ : SimpleGraph V` with `n ≥ 2` vertices,
`λ₁ = n / (n - 1)`. -/
theorem ascNormLapEigenvalue_one_top (hcard : 2 ≤ Fintype.card V)
    [DecidableRel (⊤ : SimpleGraph V).Adj] :
    ascNormLapEigenvalue (⊤ : SimpleGraph V) ⟨1, hcard⟩ =
      (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hconn : (⊤ : SimpleGraph V).Connected := connected_top
  have hle : ascNormLapEigenvalue (⊤ : SimpleGraph V) ⟨1, hcard⟩ ≤
      (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) :=
    ascNormLapEigenvalue_one_le_div hcard
  have htop_le : ∀ i : Fin (Fintype.card V),
      ascNormLapEigenvalue (⊤ : SimpleGraph V) i ≤
        (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) := fun i ↦ by
    let j : V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) i.rev
    let b := (⊤ : SimpleGraph V).isHermitian_normLapMatrix.eigenvectorBasis
    have hre : ascNormLapEigenvalue (⊤ : SimpleGraph V) i =
        dotProduct (⇑(b j)) ((⊤ : SimpleGraph V).normLapMatrix *ᵥ ⇑(b j)) := by
      have heq := (⊤ : SimpleGraph V).isHermitian_normLapMatrix.eigenvalues_eq j
      simp only [RCLike.re_to_real, star_trivial] at heq
      rw [ascNormLapEigenvalue_apply, ← heq]
      simp [Matrix.IsHermitian.eigenvalues, j]
    have hnorm : dotProduct (⇑(b j)) (⇑(b j)) = 1 := by
      have hinner : inner ℝ (b j) (b j) = dotProduct (⇑(b j)) (⇑(b j)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rw [← hinner, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
    calc ascNormLapEigenvalue (⊤ : SimpleGraph V) i
        = dotProduct (⇑(b j)) ((⊤ : SimpleGraph V).normLapMatrix *ᵥ ⇑(b j)) := hre
      _ ≤ ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) * dotProduct (⇑(b j)) (⇑(b j)) :=
          dotProduct_normLapMatrix_top_mulVec_le hcard _
      _ = (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) := by rw [hnorm, mul_one]
  have hsum : ∑ i : Fin (Fintype.card V), ascNormLapEigenvalue (⊤ : SimpleGraph V) i =
      (Fintype.card V : ℝ) :=
    sum_ascNormLapEigenvalue_eq_card hconn hcard
  let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
  let i₁ : Fin (Fintype.card V) := ⟨1, hcard⟩
  have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ :=
    Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff, i₁, i₀], Finset.mem_univ i₁⟩
  have h0 : ascNormLapEigenvalue (⊤ : SimpleGraph V) i₀ = 0 :=
    ascNormLapEigenvalue_zero (⊤ : SimpleGraph V)
  have hsplit1 := Finset.add_sum_erase Finset.univ
    (ascNormLapEigenvalue (⊤ : SimpleGraph V)) (Finset.mem_univ i₀)
  have hsplit2 := Finset.add_sum_erase (Finset.univ.erase i₀)
    (ascNormLapEigenvalue (⊤ : SimpleGraph V)) hi₁_mem
  have htail : ∑ i ∈ (Finset.univ.erase i₀).erase i₁,
      ascNormLapEigenvalue (⊤ : SimpleGraph V) i ≤
      ((Fintype.card V : ℝ) - 2) * ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) := by
    have hcard_tail : (#((Finset.univ.erase i₀).erase i₁) : ℝ) = (Fintype.card V : ℝ) - 2 := by
      rw [Finset.card_erase_of_mem hi₁_mem, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        Nat.cast_one]
      ring
    calc ∑ i ∈ (Finset.univ.erase i₀).erase i₁, ascNormLapEigenvalue (⊤ : SimpleGraph V) i
        ≤ ∑ _i ∈ (Finset.univ.erase i₀).erase i₁,
            ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) :=
          Finset.sum_le_sum fun i _ ↦ htop_le i
      _ = ((Fintype.card V : ℝ) - 2) * ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_tail]
  have hn1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
    linarith
  have hge : (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) ≤
      ascNormLapEigenvalue (⊤ : SimpleGraph V) i₁ := by
    have hcomb : (Fintype.card V : ℝ) ≤ ascNormLapEigenvalue (⊤ : SimpleGraph V) i₁ +
        ((Fintype.card V : ℝ) - 2) * ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) := by
      linarith [hsum, hsplit1, hsplit2, h0, htail]
    have hid : (Fintype.card V : ℝ) -
        ((Fintype.card V : ℝ) - 2) * ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) =
        (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) := by
      field_simp [hn1.ne']
      ring
    linarith
  exact le_antisymm hle hge

/-- **Chung's equality characterization.** A finite simple graph on `n ≥ 2` vertices has
`λ₁ = n / (n - 1)` if and only if it is complete. -/
theorem ascNormLapEigenvalue_one_eq_div_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) :
    ascNormLapEigenvalue G ⟨1, hcard⟩ =
      (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) ↔ G = ⊤ := by
  constructor
  · intro heq
    by_contra hne
    have hle := ascNormLapEigenvalue_one_le_one_of_ne_top hcard hne
    rw [heq] at hle
    have hn1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
      have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
      linarith
    have := (div_le_one hn1).mp hle
    linarith
  · intro htop
    subst htop
    have : ascNormLapEigenvalue (⊤ : SimpleGraph V) ⟨1, hcard⟩ =
        (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) :=
      ascNormLapEigenvalue_one_top hcard
    convert this

/-- **Chung's spectral gap characterization of complete graphs.** A finite simple graph on `n ≥ 2`
vertices satisfies `1 < λ₁` if and only if it is complete. -/
theorem one_lt_ascNormLapEigenvalue_one_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) :
    1 < ascNormLapEigenvalue G ⟨1, hcard⟩ ↔ G = ⊤ := by
  constructor
  · intro hlt
    by_contra hne
    have hle := ascNormLapEigenvalue_one_le_one_of_ne_top hcard hne
    linarith
  · intro htop
    rw [← ascNormLapEigenvalue_one_eq_div_iff hcard] at htop
    rw [htop]
    have hn1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
      have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
      linarith
    rw [one_lt_div hn1]
    linarith

end ChungTheorem

/-! ### 2. Graph Lichnerowicz Theorem -/

section Lichnerowicz

private lemma linLuYauRicci_le_of_lipschitz {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {u v : V} (huv : G.Adj u v) {g : V → ℝ}
    (hlip : ∀ x y : V, G.Adj x y → |g x - g y| ≤ 1) (hg1 : g u - g v = 1) :
    G.linLuYauRicci u v ≤ G.rwDriftLaplacian g v - G.rwDriftLaplacian g u := by
  rw [G.linLuYauRicci_def]
  refine csInf_le ⟨-2, ?_⟩ ⟨g, hlip, hg1, rfl⟩
  rintro _ ⟨h, hhlip, _, rfl⟩
  have hbd : ∀ a : V, 0 < G.degree a → |G.rwDriftLaplacian h a| ≤ 1 := fun a ha ↦ by
    rw [G.rwDriftLaplacian_def, abs_mul, abs_of_nonneg (by positivity)]
    have haR : (0 : ℝ) < G.degree a := Nat.cast_pos.mpr ha
    have hsum : |∑ w ∈ G.neighborFinset a, (h w - h a)| ≤ (G.degree a : ℝ) := by
      calc |∑ w ∈ G.neighborFinset a, (h w - h a)|
          ≤ ∑ w ∈ G.neighborFinset a, |h w - h a| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _w ∈ G.neighborFinset a, (1 : ℝ) := by
            refine Finset.sum_le_sum fun w hw ↦ ?_
            rw [abs_sub_comm]
            exact hhlip a w ((G.mem_neighborFinset a w).mp hw)
        _ = (G.degree a : ℝ) := by
            rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
    calc (G.degree a : ℝ)⁻¹ * |∑ w ∈ G.neighborFinset a, (h w - h a)|
        ≤ (G.degree a : ℝ)⁻¹ * (G.degree a : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := inv_mul_cancel₀ haR.ne'
  have h1 := abs_le.mp (hbd v (G.degree_pos_of_adj huv.symm))
  have h2 := abs_le.mp (hbd u (G.degree_pos_of_adj huv))
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Graph Lichnerowicz theorem (Lin–Lu–Yau).** If every edge of a connected finite simple graph
`G` with at least two vertices has Lin–Lu–Yau Ricci curvature at least `κ₀`, then `κ₀ ≤ λ₁`. -/
theorem le_ascNormLapEigenvalue_one_of_le_linLuYauRicci {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (κ₀ : ℝ)
    (hκ : ∀ x y : V, G.Adj x y → κ₀ ≤ G.linLuYauRicci x y) :
    κ₀ ≤ ascNormLapEigenvalue G ⟨1, hcard⟩ := by
  obtain ⟨f, ⟨a₀, b₀, ha₀b₀, hfne⟩, hfeig⟩ :=
    exists_nonconst_eigenfunction_ascNormLapEigenvalue_one hG hcard
  let E : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2
  have hE_ne : E.Nonempty := ⟨(a₀, b₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀b₀⟩⟩
  obtain ⟨p, hpE, hpmax⟩ := Finset.exists_max_image E (fun p : V × V ↦ |f p.1 - f p.2|) hE_ne
  let M : ℝ := |f p.1 - f p.2|
  have hM_pos : 0 < M := by
    have hmem : (a₀, b₀) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀b₀⟩
    have h0 : 0 < |f a₀ - f b₀| := abs_pos.mpr (sub_ne_zero.mpr hfne)
    exact lt_of_lt_of_le h0 (hpmax (a₀, b₀) hmem)
  have hp_adj : G.Adj p.1 p.2 := (Finset.mem_filter.mp hpE).2
  have hbound : ∀ x y : V, G.Adj x y → |f x - f y| ≤ M := fun x y hxy ↦
    hpmax (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)
  obtain ⟨u, v, huv, hdiff⟩ : ∃ u v : V, G.Adj u v ∧ f u - f v = M := by
    rcases abs_cases (f p.1 - f p.2) with ⟨hval, _⟩ | ⟨hval, _⟩
    · exact ⟨p.1, p.2, hp_adj, hval.symm⟩
    · exact ⟨p.2, p.1, hp_adj.symm, by linarith⟩
  let g : V → ℝ := fun z ↦ f z / M
  have hglip : ∀ x y : V, G.Adj x y → |g x - g y| ≤ 1 := fun x y hxy ↦ by
    dsimp only [g]
    rw [← sub_div, abs_div, abs_of_pos hM_pos, div_le_one hM_pos]
    exact hbound x y hxy
  have hg1 : g u - g v = 1 := by
    dsimp only [g]
    rw [← sub_div, hdiff, div_self hM_pos.ne']
  have hgeig : ∀ w : V, G.rwDriftLaplacian g w = -(ascNormLapEigenvalue G ⟨1, hcard⟩) * g w := by
    intro w
    rw [G.rwDriftLaplacian_def]
    have hsum : ∑ z ∈ G.neighborFinset w, (g z - g w) =
        (∑ z ∈ G.neighborFinset w, (f z - f w)) / M := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ ↦ by dsimp only [g]; ring
    rw [hsum, show (G.degree w : ℝ)⁻¹ * ((∑ z ∈ G.neighborFinset w, (f z - f w)) / M) =
        G.rwDriftLaplacian f w / M by rw [G.rwDriftLaplacian_def]; ring, hfeig w]
    dsimp only [g]
    ring
  calc κ₀ ≤ G.linLuYauRicci u v := hκ u v huv
    _ ≤ G.rwDriftLaplacian g v - G.rwDriftLaplacian g u :=
        linLuYauRicci_le_of_lipschitz huv hglip hg1
    _ = (-(ascNormLapEigenvalue G ⟨1, hcard⟩) * g v) -
          (-(ascNormLapEigenvalue G ⟨1, hcard⟩) * g u) := by rw [hgeig v, hgeig u]
    _ = ascNormLapEigenvalue G ⟨1, hcard⟩ * (g u - g v) := by ring
    _ = ascNormLapEigenvalue G ⟨1, hcard⟩ := by rw [hg1, mul_one]

end Lichnerowicz

/-! ### 3. Complete-Graph Rigidity for `linLuYauRicci` -/

section CompleteRigidity

private lemma linLuYauRicci_congr_locallyFinite {V : Type*} {G : SimpleGraph V}
    (h1 h2 : G.LocallyFinite) (u v : V) :
    @SimpleGraph.linLuYauRicci V G h1 u v = @SimpleGraph.linLuYauRicci V G h2 u v := by
  have h : h1 = h2 := Subsingleton.elim h1 h2
  subst h
  rfl

/-- **Complete-graph rigidity for Lin–Lu–Yau Ricci curvature.** A connected finite simple graph
`G` is complete if and only if `1 < G.linLuYauRicci x y` along every edge `G.Adj x y`. -/
theorem eq_top_iff_one_lt_linLuYauRicci {V : Type*} [Finite V]
    {G : SimpleGraph V} [instLF : G.LocallyFinite] (hG : G.Connected) :
    G = ⊤ ↔ ∀ x y : V, G.Adj x y → 1 < G.linLuYauRicci x y := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hcard_pos : 0 < Fintype.card V := @Fintype.card_pos V _ hG.nonempty
  by_cases hcard : 2 ≤ Fintype.card V
  · constructor
    · intro htop x y hxy
      have hne : x ≠ y := hxy.ne
      have heq : G.linLuYauRicci x y = (⊤ : SimpleGraph V).linLuYauRicci x y := by
        subst htop
        exact linLuYauRicci_congr_locallyFinite _ _ x y
      rw [heq, linLuYauRicci_top hcard hne]
      have hn1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
        have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
        linarith
      rw [one_lt_div hn1]
      linarith
    · intro hκ
      let E : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2
      have hE_ne : E.Nonempty := by
        obtain ⟨u₀⟩ := hG.nonempty
        have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
        obtain ⟨v₀, hv₀⟩ := exists_ne u₀
        obtain ⟨p⟩ := hG.preconnected u₀ v₀
        cases p with
        | nil => exact absurd rfl hv₀
        | cons hadj _ => exact ⟨(u₀, _), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
      obtain ⟨p, hpE, hpmin⟩ := Finset.exists_min_image E (fun p : V × V ↦ G.linLuYauRicci p.1 p.2)
        hE_ne
      let κ₀ : ℝ := G.linLuYauRicci p.1 p.2
      have hκ₀_gt : 1 < κ₀ := hκ p.1 p.2 (Finset.mem_filter.mp hpE).2
      have hlich := le_ascNormLapEigenvalue_one_of_le_linLuYauRicci hG hcard κ₀
        (fun x y hxy ↦ by
          rw [linLuYauRicci_congr_locallyFinite _ instLF x y]
          exact hpmin (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩))
      exact (one_lt_ascNormLapEigenvalue_one_iff hcard).mp (lt_of_lt_of_le hκ₀_gt hlich)
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    constructor
    · intro _ x y hxy
      exact absurd (Subsingleton.elim x y) hxy.ne
    · intro _
      ext x y
      simp [Subsingleton.elim x y]

/-- **Complete-graph rigidity and exact curvature value for Lin–Lu–Yau Ricci curvature.** A
connected finite simple graph `G` is complete if and only if `1 < G.linLuYauRicci x y` on every
edge, and when `G = ⊤`, every edge `G.Adj x y` satisfies
`G.linLuYauRicci x y = |V| / (|V| - 1)`. -/
theorem linLuYau_complete_rigidity {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected) :
    (G = ⊤ ↔ ∀ x y : V, G.Adj x y → 1 < G.linLuYauRicci x y) ∧
      (G = ⊤ → ∀ x y : V, G.Adj x y →
        G.linLuYauRicci x y = (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) := by
  classical
  refine ⟨eq_top_iff_one_lt_linLuYauRicci hG, fun htop x y hxy ↦ ?_⟩
  have hne : x ≠ y := hxy.ne
  have hcard : 2 ≤ Fintype.card V :=
    Nat.succ_le_of_lt (Fintype.one_lt_card_iff.mpr ⟨x, y, hne⟩)
  have heq : G.linLuYauRicci x y = (⊤ : SimpleGraph V).linLuYauRicci x y := by
    subst htop
    exact linLuYauRicci_congr_locallyFinite _ _ x y
  rw [heq, linLuYauRicci_top hcard hne]

end CompleteRigidity

end Papers.arxiv_1907_06733

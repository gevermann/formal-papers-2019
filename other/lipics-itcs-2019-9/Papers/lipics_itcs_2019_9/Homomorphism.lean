module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boaz Barak, Pravesh K. Kothari, and David
   Steurer, "Small-Set Expansion in Shortcode Graph and the 2-to-2 Conjecture",
   lipics-itcs-2019-9, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2019.9. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2019_9.Defs

import Papers.lipics_itcs_2019_9.Completeness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring

/-!
# The Grassmann-to-Shortcode Homomorphism and Nice-Set Correspondence (§3.1)

Formalizes the algebraic core of Section 3.1 of Barak, Kothari, and Steurer (LIPIcs ITCS 2019):

- **Rank-1 matrices over `𝔽₂`**: `rank_eq_one_iff_vecMulVec`, `vecMulVec_inj_of_ne_zero`, and the
  exact neighbor count `(2^ℓ - 1) * (2^m - 1)` in `shortcodeGraph ℓ m`.
- **Bijectivity of `φ_B`**: `shortcodeToGrassmann_mem_fullProjSet`,
  `grassmannToShortcode_shortcodeToGrassmann`, `shortcodeToGrassmann_grassmannToShortcode`,
  and the explicit equivalence `fullProjEquivShortcode`.
- **Lemma 18 (`grassmannToShortcode_adj_iff`, `shortcodeToGrassmann_adj_iff`)**: for any basis
  `B` and `V, V' ∈ 𝒱_ℓ(B)`, `V ~ V'` in `𝒢(ℓ, n)` iff `φ_B(V) ~ φ_B(V')` in `𝒮_{ℓ, n - ℓ}`,
  deduced from the exact identity `dim(V ∩ V') + rank(φ_B(V) - φ_B(V')) = ℓ`.
- **Lemma 22 (`image_grassmannNiceSet_isShortcodeNiceSet`,
  `preimage_shortcodeNiceSet_eq_inter`)**: `r`-nice sets in `𝒢(ℓ, n)` intersecting `𝒱_ℓ(B)` map
  to `r`-nice sets in `𝒮_{ℓ, n - ℓ}`, and `r`-nice sets in `𝒮_{ℓ, n - ℓ}` pull back to
  `Q ∩ 𝒱_ℓ(B)` for `r`-nice sets `Q` in `𝒢(ℓ, n)`. Also includes `preimage_constraintSet_eq_inter`
  for arbitrary (not necessarily linearly independent) affine matrix constraint sets.
-/

public section

namespace Papers.lipics_itcs_2019_9

open scoped Matrix

/-! ### 1. Rank-1 Matrices over `𝔽₂` and Degree of `𝒮_{ℓ, m}` -/

/-- Over `𝔽₂`, a rank-1 outer product `a bᵀ` with `a ≠ 0` and `b ≠ 0` uniquely determines both
`a` and `b`. -/
theorem vecMulVec_inj_of_ne_zero {ℓ m : ℕ}
    {a₁ a₂ : Fin ℓ → ZMod 2} {b₁ b₂ : Fin m → ZMod 2}
    (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0)
    (h : Matrix.vecMulVec a₁ b₁ = Matrix.vecMulVec a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hexA : ∃ i₀ : Fin ℓ, a₁ i₀ = 1 := by
    by_contra hnot
    push Not at hnot
    apply ha₁
    ext i
    rcases zmod_two_eq_zero_or_one (a₁ i) with hi | hi
    · exact hi
    · exact absurd hi (hnot i)
  have hexB : ∃ j₀ : Fin m, b₁ j₀ = 1 := by
    by_contra hnot
    push Not at hnot
    apply hb₁
    ext j
    rcases zmod_two_eq_zero_or_one (b₁ j) with hj | hj
    · exact hj
    · exact absurd hj (hnot j)
  obtain ⟨i₀, hi₀⟩ := hexA
  obtain ⟨j₀, hj₀⟩ := hexB
  have h1 : a₂ i₀ * b₂ j₀ = 1 := by
    have hij := congrFun (congrFun h i₀) j₀
    simp only [Matrix.vecMulVec_apply, hi₀, hj₀, mul_one] at hij
    exact hij.symm
  have ha₂i₀ : a₂ i₀ = 1 := by
    rcases zmod_two_eq_zero_or_one (a₂ i₀) with h0 | h1'
    · rw [h0, zero_mul] at h1; exact absurd h1 (by decide)
    · exact h1'
  have hb₂j₀ : b₂ j₀ = 1 := by
    rcases zmod_two_eq_zero_or_one (b₂ j₀) with h0 | h1'
    · rw [h0, mul_zero] at h1; exact absurd h1 (by decide)
    · exact h1'
  refine ⟨?_, ?_⟩
  · ext i
    have hij := congrFun (congrFun h i) j₀
    simpa [Matrix.vecMulVec_apply, hj₀, hb₂j₀] using hij
  · ext j
    have hij := congrFun (congrFun h i₀) j
    simpa [Matrix.vecMulVec_apply, hi₀, ha₂i₀] using hij

/-- A matrix over `𝔽₂` has rank `1` if and only if it equals `a bᵀ` for nonzero vectors `a, b`. -/
theorem rank_eq_one_iff_vecMulVec {ℓ m : ℕ} (M : Matrix (Fin ℓ) (Fin m) (ZMod 2)) :
    M.rank = 1 ↔ ∃ (a : Fin ℓ → ZMod 2) (b : Fin m → ZMod 2),
      a ≠ 0 ∧ b ≠ 0 ∧ M = Matrix.vecMulVec a b := by
  classical
  constructor
  · intro hrank
    have hpos : 0 < Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) := by
      rw [Matrix.rank] at hrank
      omega
    have hnt : Nontrivial (LinearMap.range M.mulVecLin) :=
      Module.nontrivial_of_finrank_pos hpos
    obtain ⟨⟨a, ha_mem⟩, ha_ne⟩ := exists_ne (0 : LinearMap.range M.mulVecLin)
    have ha0 : a ≠ 0 := fun h ↦ ha_ne (Subtype.ext h)
    have hspan_le : Submodule.span (ZMod 2) ({a} : Set (Fin ℓ → ZMod 2)) ≤
        LinearMap.range M.mulVecLin :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha_mem)
    have hspan_dim : Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) ({a} : Set (Fin ℓ → ZMod 2))) = 1 :=
      finrank_span_singleton ha0
    have hrange_eq : Submodule.span (ZMod 2) ({a} : Set (Fin ℓ → ZMod 2)) =
        LinearMap.range M.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [hspan_dim, ← Matrix.rank, hrank])
    have hexI : ∃ i₀ : Fin ℓ, a i₀ = 1 := by
      by_contra hnot
      push Not at hnot
      apply ha0
      ext i
      rcases zmod_two_eq_zero_or_one (a i) with hi | hi
      · exact hi
      · exact absurd hi (hnot i)
    obtain ⟨i₀, hi₀⟩ := hexI
    let b : Fin m → ZMod 2 := fun j ↦ M i₀ j
    have hM : M = Matrix.vecMulVec a b := by
      ext i j
      have hcol : M.col j ∈ Submodule.span (ZMod 2) ({a} : Set (Fin ℓ → ZMod 2)) := by
        rw [hrange_eq]
        refine ⟨Pi.single j 1, ?_⟩
        ext k
        simp [Matrix.mulVec, dotProduct_single, Matrix.col]
      rw [Submodule.mem_span_singleton] at hcol
      obtain ⟨c, hc⟩ := hcol
      have hci : c = b j := by
        have h0 := congrFun hc i₀
        simpa [Matrix.col, hi₀, b] using h0
      have hki := congrFun hc i
      simp only [Pi.smul_apply, smul_eq_mul, hci, Matrix.col] at hki
      rw [Matrix.vecMulVec_apply, mul_comm, hki]
      rfl
    have hb0 : b ≠ 0 := by
      intro hb
      rw [hb, Matrix.vecMulVec_zero] at hM
      rw [hM] at hrank
      simp at hrank
    exact ⟨a, b, ha0, hb0, hM⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    have hle : (Matrix.vecMulVec a b).rank ≤ 1 := by
      rw [Matrix.rank]
      have hsub : LinearMap.range (Matrix.vecMulVec a b).mulVecLin ≤
          Submodule.span (ZMod 2) ({a} : Set (Fin ℓ → ZMod 2)) := by
        rintro _ ⟨x, rfl⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨b ⬝ᵥ x, ?_⟩
        ext i
        simp [Matrix.vecMulVec_mulVec, mul_comm]
      exact (Submodule.finrank_mono hsub).trans (by rw [finrank_span_singleton ha])
    have hne0 : (Matrix.vecMulVec a b).rank ≠ 0 := by
      intro h0
      have hbot : LinearMap.range (Matrix.vecMulVec a b).mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp h0
      have hM0 : Matrix.vecMulVec a b = 0 := by
        ext i j
        have hmem : (Matrix.vecMulVec a b).mulVecLin (Pi.single j 1) ∈
            (⊥ : Submodule (ZMod 2) (Fin ℓ → ZMod 2)) :=
          hbot ▸ ⟨Pi.single j 1, rfl⟩
        rw [Submodule.mem_bot] at hmem
        have hi := congrFun hmem i
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct_single] using hi
      exact Matrix.vecMulVec_ne_zero ha hb hM0
    omega

/-- In `shortcodeGraph ℓ m`, `M'` is adjacent to `M` iff `M' = M + a bᵀ` for nonzero `a, b`. -/
theorem shortcodeGraph_adj_iff_vecMulVec {ℓ m : ℕ}
    (M M' : Matrix (Fin ℓ) (Fin m) (ZMod 2)) :
    (shortcodeGraph ℓ m).Adj M M' ↔
      ∃ (a : Fin ℓ → ZMod 2) (b : Fin m → ZMod 2),
        a ≠ 0 ∧ b ≠ 0 ∧ M' = M + Matrix.vecMulVec a b := by
  rw [shortcodeGraph_adj, rank_eq_one_iff_vecMulVec]
  have hsub_add : ∀ A B : Matrix (Fin ℓ) (Fin m) (ZMod 2), A - B = A + B := by
    intro A B
    ext i j
    rcases zmod_two_eq_zero_or_one (A i j) with hA | hA <;>
      rcases zmod_two_eq_zero_or_one (B i j) with hB | hB <;>
      rw [Matrix.sub_apply, Matrix.add_apply, hA, hB] <;> decide
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    refine ⟨a, b, ha, hb, ?_⟩
    have h1 : M + M' = Matrix.vecMulVec a b := by rwa [hsub_add] at h
    calc
      M' = M + (M + M') := by
        ext i j
        rcases zmod_two_eq_zero_or_one (M i j) with hM | hM <;>
          rcases zmod_two_eq_zero_or_one (M' i j) with hM' | hM' <;>
          rw [Matrix.add_apply, Matrix.add_apply, hM, hM'] <;> decide
      _ = M + Matrix.vecMulVec a b := by rw [h1]
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨a, b, ha, hb, ?_⟩
    rw [hsub_add]
    ext i j
    rcases zmod_two_eq_zero_or_one (M i j) with hM | hM <;>
      rcases zmod_two_eq_zero_or_one (Matrix.vecMulVec a b i j) with hV | hV <;>
      rw [Matrix.add_apply, Matrix.add_apply, hM, hV] <;> decide

/-- Explicit bijection between neighbors of `M` in `𝒮_{ℓ, m}` and pairs of nonzero vectors
`(a, b) ∈ (𝔽₂^ℓ \ {0}) × (𝔽₂^m \ {0})`. -/
noncomputable def shortcodeNeighborEquiv {ℓ m : ℕ} (M : Matrix (Fin ℓ) (Fin m) (ZMod 2)) :
    {a : Fin ℓ → ZMod 2 // a ≠ 0} × {b : Fin m → ZMod 2 // b ≠ 0} ≃
      {M' : Matrix (Fin ℓ) (Fin m) (ZMod 2) // (shortcodeGraph ℓ m).Adj M M'} where
  toFun p := ⟨M + Matrix.vecMulVec p.1.1 p.2.1,
    (shortcodeGraph_adj_iff_vecMulVec M _).mpr ⟨p.1.1, p.2.1, p.1.2, p.2.2, rfl⟩⟩
  invFun q :=
    let h := (shortcodeGraph_adj_iff_vecMulVec M q.1).mp q.2
    ⟨⟨h.choose, h.choose_spec.choose_spec.1⟩,
     ⟨h.choose_spec.choose, h.choose_spec.choose_spec.2.1⟩⟩
  left_inv p := by
    rcases p with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    dsimp only
    generalize_proofs h
    have heq := h.choose_spec.choose_spec.2.2
    have hadd : Matrix.vecMulVec a b = Matrix.vecMulVec h.choose h.choose_spec.choose :=
      add_left_cancel heq
    obtain ⟨ha_eq, hb_eq⟩ := vecMulVec_inj_of_ne_zero ha hb hadd
    exact Prod.ext (Subtype.ext ha_eq.symm) (Subtype.ext hb_eq.symm)
  right_inv q := by
    rcases q with ⟨M', hM'⟩
    apply Subtype.ext
    dsimp only
    generalize_proofs h
    exact h.choose_spec.choose_spec.2.2.symm

/-- Exact degree of every vertex `M` in `𝒮_{ℓ, m}`: `(2^ℓ - 1) * (2^m - 1)`. -/
theorem card_neighbors_shortcodeGraph {ℓ m : ℕ} (M : Matrix (Fin ℓ) (Fin m) (ZMod 2)) :
    Nat.card {M' : Matrix (Fin ℓ) (Fin m) (ZMod 2) // (shortcodeGraph ℓ m).Adj M M'} =
      (2 ^ ℓ - 1) * (2 ^ m - 1) := by
  classical
  rw [← Nat.card_congr (shortcodeNeighborEquiv M), Nat.card_prod]
  have hcard : ∀ k : ℕ, Nat.card {v : Fin k → ZMod 2 // v ≠ 0} = 2 ^ k - 1 := by
    intro k
    have hsum :
        Nat.card {v : Fin k → ZMod 2 // v ≠ 0} + 1 = Nat.card (Fin k → ZMod 2) := by
      let e : {v : Fin k → ZMod 2 // v ≠ 0} ⊕ Unit ≃ (Fin k → ZMod 2) :=
        { toFun := Sum.elim Subtype.val (fun _ ↦ 0)
          invFun := fun v ↦ if h : v = 0 then Sum.inr () else Sum.inl ⟨v, h⟩
          left_inv := fun s ↦ by
            rcases s with ⟨v, hv⟩ | ⟨⟩
            · simp [hv]
            · simp
          right_inv := fun v ↦ by
            by_cases h : v = 0 <;> simp [h] }
      rw [← Nat.card_congr e, Nat.card_sum]
      simp
    have hpow : Nat.card (Fin k → ZMod 2) = 2 ^ k := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    omega
  rw [hcard ℓ, hcard m]

/-! ### 2. Bijectivity and Exact Properties of `φ_B` -/

/-- Every subspace `shortcodeToGrassmann hℓn B M` lies in `𝒱_ℓ(B)`. -/
theorem shortcodeToGrassmann_mem_fullProjSet {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)) :
    shortcodeToGrassmann hℓn B M ∈ fullProjSet hℓn B := by
  have hcomp : B.symm.toLinearMap.comp B.toLinearMap = LinearMap.id := by
    ext x
    simp
  have hBB : ((LinearMap.range (graphEmbed hℓn M)).map B.toLinearMap).map B.symm.toLinearMap =
      LinearMap.range (graphEmbed hℓn M) := by
    rw [← Submodule.map_comp, hcomp, Submodule.map_id]
  rw [mem_fullProjSet, shortcodeToGrassmann_val, hBB, eq_top_iff]
  intro x _
  refine Submodule.mem_map.mpr ⟨graphEmbed hℓn M x, ⟨x, rfl⟩, ?_⟩
  simp

/-- The canonical basis vector of `shortcodeToGrassmann hℓn B M` is `B (e_i, M_i)`. -/
theorem canonicalBasisVec_shortcodeToGrassmann {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)) (i : Fin ℓ) :
    (canonicalBasisVec hℓn B (shortcodeToGrassmann hℓn B M)
      (shortcodeToGrassmann_mem_fullProjSet hℓn B M) i).1 =
      B (graphEmbed hℓn M (Pi.single i 1)) := by
  let V := shortcodeToGrassmann hℓn B M
  have hV := shortcodeToGrassmann_mem_fullProjSet hℓn B M
  have hmem : B (graphEmbed hℓn M (Pi.single i 1)) ∈ V.1 := by
    rw [shortcodeToGrassmann_val]
    exact Submodule.mem_map.mpr ⟨graphEmbed hℓn M (Pi.single i 1), ⟨Pi.single i 1, rfl⟩, rfl⟩
  let v : V.1 := ⟨B (graphEmbed hℓn M (Pi.single i 1)), hmem⟩
  have hproj : fullProjEquiv hℓn B V hV v = Pi.single i 1 := by
    simp [v]
  have heq : canonicalBasisVec hℓn B V hV i = v := by
    apply (fullProjEquiv hℓn B V hV).injective
    rw [hproj, fullProjEquiv_apply, firstProj_canonicalBasisVec]
  exact congrArg Subtype.val heq

/-- `φ_B (φ_B⁻¹ M) = M`. -/
@[simp]
theorem grassmannToShortcode_shortcodeToGrassmann {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)) :
    grassmannToShortcode hℓn B (shortcodeToGrassmann hℓn B M)
      (shortcodeToGrassmann_mem_fullProjSet hℓn B M) = M := by
  ext i j
  rw [grassmannToShortcode_apply, canonicalBasisVec_shortcodeToGrassmann,
    LinearEquiv.symm_apply_apply, graphEmbed_apply, lastProj_concatVec]
  simp [Matrix.vecMul, single_dotProduct]

/-- For any `V ∈ 𝒱_ℓ(B)` and any `v ∈ V`, writing `B⁻¹ v` as `(x, y)` satisfies `y = x ᵥ* φ_B(V)`.
-/
theorem lastProj_eq_vecMul_grassmannToShortcode {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    {V : GrassmannVertex ℓ n} (hV : V ∈ fullProjSet hℓn B) (v : V.1) :
    lastProj hℓn (B.symm v.1) =
      firstProj hℓn (B.symm v.1) ᵥ* grassmannToShortcode hℓn B V hV := by
  let x : Fin ℓ → ZMod 2 := firstProj hℓn (B.symm v.1)
  have hv_eq : v = ∑ i : Fin ℓ, x i • canonicalBasisVec hℓn B V hV i := by
    apply (fullProjEquiv hℓn B V hV).injective
    rw [map_sum]
    ext k
    simp only [fullProjEquiv_apply, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      firstProj_canonicalBasisVec]
    rw [Finset.sum_eq_single k]
    · simp [x]
    · intro i _ hik
      simp [Pi.single_eq_of_ne (Ne.symm hik)]
    · intro habs
      exact absurd (Finset.mem_univ k) habs
  have hv_val : v.1 = ∑ i : Fin ℓ, x i • (canonicalBasisVec hℓn B V hV i).1 := by
    have := congrArg Subtype.val hv_eq
    simpa [Submodule.coe_sum, Submodule.coe_smul] using this
  ext j
  conv_lhs => rw [hv_val, map_sum, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
    grassmannToShortcode_apply, x]

/-- `φ_B⁻¹ (φ_B V) = V` for all `V ∈ 𝒱_ℓ(B)`. -/
@[simp]
theorem shortcodeToGrassmann_grassmannToShortcode {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    {V : GrassmannVertex ℓ n} (hV : V ∈ fullProjSet hℓn B) :
    shortcodeToGrassmann hℓn B (grassmannToShortcode hℓn B V hV) = V := by
  apply Subtype.ext
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [shortcodeToGrassmann_val]
    rintro _ ⟨w, ⟨x, rfl⟩, rfl⟩
    let v : V.1 := ∑ i : Fin ℓ, x i • canonicalBasisVec hℓn B V hV i
    have hv_first : firstProj hℓn (B.symm v.1) = x := by
      have h1 : fullProjEquiv hℓn B V hV v = x := by
        simp only [v, map_sum, map_smul]
        ext k
        simp only [fullProjEquiv_apply, firstProj_canonicalBasisVec, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik; simp [Pi.single_eq_of_ne (Ne.symm hik)]
        · intro habs; exact absurd (Finset.mem_univ k) habs
      simpa only [fullProjEquiv_apply] using h1
    have hv_last : lastProj hℓn (B.symm v.1) = x ᵥ* grassmannToShortcode hℓn B V hV := by
      rw [lastProj_eq_vecMul_grassmannToShortcode hℓn B hV v, hv_first]
    have hv_eq : B.symm v.1 = graphEmbed hℓn (grassmannToShortcode hℓn B V hV) x := by
      rw [← concatVec_firstProj_lastProj hℓn (B.symm v.1), hv_first, hv_last, graphEmbed_apply]
    have hBv : B (graphEmbed hℓn (grassmannToShortcode hℓn B V hV) x) = v.1 := by
      rw [← hv_eq, LinearEquiv.apply_symm_apply]
    simpa only [LinearEquiv.coe_coe, hBv] using v.2
  · rw [(shortcodeToGrassmann hℓn B _).2, V.2]

/-- The bijection `𝒱_ℓ(B) ≃ Mat_{ℓ, n - ℓ}(𝔽₂)` induced by `φ_B` and `φ_B⁻¹`. -/
noncomputable def fullProjEquivShortcode {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n) :
    {V : GrassmannVertex ℓ n // V ∈ fullProjSet hℓn B} ≃
      Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) where
  toFun V := grassmannToShortcode hℓn B V.1 V.2
  invFun M := ⟨shortcodeToGrassmann hℓn B M, shortcodeToGrassmann_mem_fullProjSet hℓn B M⟩
  left_inv V := Subtype.ext (shortcodeToGrassmann_grassmannToShortcode hℓn B V.2)
  right_inv M := grassmannToShortcode_shortcodeToGrassmann hℓn B M

/-- `shortcodeToGrassmann hℓn B` is injective. -/
theorem shortcodeToGrassmann_injective {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n) :
    Function.Injective (shortcodeToGrassmann hℓn B) := by
  intro M₁ M₂ h
  have := congrArg (fun V : {V : GrassmannVertex ℓ n // V ∈ fullProjSet hℓn B} ↦
    grassmannToShortcode hℓn B V.1 V.2)
    (Subtype.ext h : (⟨shortcodeToGrassmann hℓn B M₁,
        shortcodeToGrassmann_mem_fullProjSet hℓn B M₁⟩ :
        {V : GrassmannVertex ℓ n // V ∈ fullProjSet hℓn B}) =
      ⟨shortcodeToGrassmann hℓn B M₂, shortcodeToGrassmann_mem_fullProjSet hℓn B M₂⟩)
  simpa using this

/-! ### 3. Lemma 18: `φ_B` is a Graph Isomorphism onto `𝒮_{ℓ, n - ℓ}` -/

/-- Exact intersection dimension formula: for any `M₁, M₂ ∈ Mat_{ℓ, n - ℓ}(𝔽₂)`,
`dim (φ_B⁻¹(M₁) ∩ φ_B⁻¹(M₂)) + rank (M₁ - M₂) = ℓ`. -/
theorem finrank_inf_shortcodeToGrassmann_add_rank {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (M₁ M₂ : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)) :
    Module.finrank (ZMod 2)
        ↥((shortcodeToGrassmann hℓn B M₁).1 ⊓ (shortcodeToGrassmann hℓn B M₂).1) +
      (M₁ - M₂).rank = ℓ := by
  classical
  have hmap_inf :
      (shortcodeToGrassmann hℓn B M₁).1 ⊓ (shortcodeToGrassmann hℓn B M₂).1 =
      (LinearMap.range (graphEmbed hℓn M₁) ⊓ LinearMap.range (graphEmbed hℓn M₂)).map
        B.toLinearMap := by
    rw [shortcodeToGrassmann_val, shortcodeToGrassmann_val]
    ext y
    simp only [Submodule.mem_inf, Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨⟨x₁, hx₁, hy₁⟩, ⟨x₂, hx₂, hy₂⟩⟩
      exact ⟨x₁, ⟨hx₁, B.injective (hy₁.trans hy₂.symm) ▸ hx₂⟩, hy₁⟩
    · rintro ⟨x, ⟨hx₁, hx₂⟩, hy⟩
      exact ⟨⟨x, hx₁, hy⟩, ⟨x, hx₂, hy⟩⟩
  rw [hmap_inf, LinearEquiv.finrank_map_eq]
  let K : Submodule (ZMod 2) (Fin ℓ → ZMod 2) := LinearMap.ker (M₁ - M₂)ᵀ.mulVecLin
  have hinf_eq :
      LinearMap.range (graphEmbed hℓn M₁) ⊓ LinearMap.range (graphEmbed hℓn M₂) =
      K.map (graphEmbed hℓn M₁) := by
    ext v
    simp only [Submodule.mem_inf, LinearMap.mem_range, Submodule.mem_map, LinearMap.mem_ker,
      Matrix.mulVecLin_apply, Matrix.mulVec_transpose, K]
    constructor
    · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
      have hxy : x = y := by
        have h := congrArg (firstProj hℓn) hy
        simpa using h.symm
      subst hxy
      have hlast : x ᵥ* M₁ = x ᵥ* M₂ := by
        have h := congrArg (lastProj hℓn) hy
        simpa using h.symm
      refine ⟨x, ?_, rfl⟩
      rw [Matrix.vecMul_sub, hlast, sub_self]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, rfl⟩, ⟨x, ?_⟩⟩
      simp only [graphEmbed_apply]
      congr 1
      rw [Matrix.vecMul_sub, sub_eq_zero] at hx
      exact hx.symm
  rw [hinf_eq]
  have hfin_map :
      Module.finrank (ZMod 2) ↥(K.map (graphEmbed hℓn M₁)) = Module.finrank (ZMod 2) K :=
    (Submodule.equivMapOfInjective (graphEmbed hℓn M₁)
      (graphEmbed_injective hℓn M₁) K).finrank_eq.symm
  rw [hfin_map]
  have hrn := LinearMap.finrank_range_add_finrank_ker (M₁ - M₂)ᵀ.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  have hrk : Module.finrank (ZMod 2) (LinearMap.range (M₁ - M₂)ᵀ.mulVecLin) = (M₁ - M₂).rank := by
    rw [← Matrix.rank, Matrix.rank_transpose]
  dsimp only [K]
  omega

/-- **Lemma 18 (Inverse form)**: `φ_B⁻¹(M₁) ~ φ_B⁻¹(M₂)` in `𝒢(ℓ, n)` iff `M₁ ~ M₂` in
`𝒮_{ℓ, n - ℓ}`. -/
theorem shortcodeToGrassmann_adj_iff {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (M₁ M₂ : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)) :
    (grassmannGraph ℓ n).Adj (shortcodeToGrassmann hℓn B M₁) (shortcodeToGrassmann hℓn B M₂) ↔
      (shortcodeGraph ℓ (n - ℓ)).Adj M₁ M₂ := by
  rw [grassmannGraph_adj, shortcodeGraph_adj]
  have h := finrank_inf_shortcodeToGrassmann_add_rank hℓn B M₁ M₂
  omega

/-- **Lemma 18 (`φ_B` is a homomorphism / induced isomorphism)**: for any basis `B` and any
`V, V' ∈ 𝒱_ℓ(B)`, `V ~ V'` in `𝒢(ℓ, n)` iff `φ_B(V) ~ φ_B(V')` in `𝒮_{ℓ, n - ℓ}`. -/
theorem grassmannToShortcode_adj_iff {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    {V V' : GrassmannVertex ℓ n} (hV : V ∈ fullProjSet hℓn B) (hV' : V' ∈ fullProjSet hℓn B) :
    (grassmannGraph ℓ n).Adj V V' ↔
      (shortcodeGraph ℓ (n - ℓ)).Adj
        (grassmannToShortcode hℓn B V hV) (grassmannToShortcode hℓn B V' hV') := by
  have h := shortcodeToGrassmann_adj_iff hℓn B
    (grassmannToShortcode hℓn B V hV) (grassmannToShortcode hℓn B V' hV')
  simpa [shortcodeToGrassmann_grassmannToShortcode] using h

/-! ### 4. Lemma 22: Correspondence of `r`-Nice Sets under `φ_B` -/

/-- Orthogonal complement of a subspace `W ≤ 𝔽₂ⁿ` with respect to the standard dot product. -/
private def dotOrth {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {w | ∀ v ∈ W, v ⬝ᵥ w = 0}
  add_mem' {w₁ w₂} h₁ h₂ v hv := by rw [dotProduct_add, h₁ v hv, h₂ v hv, add_zero]
  zero_mem' v _ := dotProduct_zero v
  smul_mem' c {w} hw v hv := by rw [dotProduct_smul, hw v hv, smul_zero]

private lemma finrank_dotOrth {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) (dotOrth W) = n := by
  classical
  let b := Module.finBasis (ZMod 2) W
  let L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) W) → ZMod 2) :=
    { toFun := fun w i ↦ (b i).1 ⬝ᵥ w
      map_add' := fun w₁ w₂ ↦ by ext i; exact dotProduct_add _ _ _
      map_smul' := fun c w ↦ by ext i; simp [dotProduct_smul] }
  have hker : LinearMap.ker L = dotOrth W := by
    ext w
    simp only [LinearMap.mem_ker, dotOrth, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · intro hw v hv
      have hrepr := b.sum_repr ⟨v, hv⟩
      have hv_eq : v = ∑ i, b.repr ⟨v, hv⟩ i • (b i).1 := by
        have := congrArg Subtype.val hrepr
        simpa only [Submodule.coe_sum, SetLike.val_smul] using this.symm
      rw [hv_eq, sum_dotProduct]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : (b i).1 ⬝ᵥ w = 0 := congrFun hw i
      rw [smul_dotProduct, hi, smul_zero]
    · intro hw
      ext i
      exact hw (b i).1 (b i).2
  have hsurj : Function.Surjective L := by
    intro y
    let fW : W →ₗ[ZMod 2] ZMod 2 := b.constr (ZMod 2) y
    obtain ⟨f, hf⟩ := LinearMap.exists_extend fW
    let w : Fin n → ZMod 2 := fun k ↦ f (Pi.single k 1)
    refine ⟨w, ?_⟩
    ext i
    have hfw : ∀ v : Fin n → ZMod 2, v ⬝ᵥ w = f v := by
      intro v
      have hv : v = ∑ k : Fin n, v k • Pi.single k (1 : ZMod 2) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv]
      rw [map_sum]
      simp only [dotProduct, map_smul, smul_eq_mul, w]
    change (b i).1 ⬝ᵥ w = y i
    rw [hfw (b i).1]
    have hcomp := LinearMap.congr_fun hf (b i)
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, fW, Module.Basis.constr_basis] at hcomp
    exact hcomp
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hker] at hrn
  exact hrn

private lemma dotOrth_dotOrth {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    dotOrth (dotOrth W) = W := by
  have hle : W ≤ dotOrth (dotOrth W) := fun v hv w hw ↦ by
    rw [dotProduct_comm]
    exact hw v hv
  have h1 := finrank_dotOrth W
  have h2 := finrank_dotOrth (dotOrth W)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

private lemma zmod_two_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> decide

/-- **Pullback of arbitrary matrix constraint sets**: for any `r₁` left constraints `(rL, sL)` and
`r₂` right constraints `(q, t)` (not necessarily linearly independent), there exist subspaces
`Q, W ≤ 𝔽₂ⁿ` with `dim Q ≤ r₁`, `codim W ≤ r₂`, and
`φ_B⁻¹(shortcodeConstraintSet q t rL sL) = grassmannNiceSet ℓ n Q W ∩ fullProjSet hℓn B`. -/
theorem preimage_constraintSet_eq_inter {ℓ n r₁ r₂ : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (q : Fin r₂ → Fin (n - ℓ) → ZMod 2) (t : Fin r₂ → Fin ℓ → ZMod 2)
    (rL : Fin r₁ → Fin ℓ → ZMod 2) (sL : Fin r₁ → Fin (n - ℓ) → ZMod 2) :
    ∃ (Q W : Submodule (ZMod 2) (Fin n → ZMod 2)),
      Module.finrank (ZMod 2) Q ≤ r₁ ∧
      n - Module.finrank (ZMod 2) W ≤ r₂ ∧
      (∀ (M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)),
        M ∈ shortcodeConstraintSet q t rL sL ↔
          shortcodeToGrassmann hℓn B M ∈ grassmannNiceSet ℓ n Q W) := by
  classical
  let qVecs : Fin r₁ → Fin n → ZMod 2 := fun j ↦ concatVec hℓn (rL j) (sL j)
  let wVecs : Fin r₂ → Fin n → ZMod 2 := fun i ↦ concatVec hℓn (t i) (q i)
  let Q' : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) (Set.range qVecs)
  let L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin r₂ → ZMod 2) :=
    { toFun := fun v i ↦ v ⬝ᵥ wVecs i
      map_add' := fun v₁ v₂ ↦ by ext i; exact add_dotProduct _ _ _
      map_smul' := fun c v ↦ by ext i; simp [smul_dotProduct] }
  let W' : Submodule (ZMod 2) (Fin n → ZMod 2) := LinearMap.ker L
  let Q := Q'.map B.toLinearMap
  let W := W'.map B.toLinearMap
  have hQ_le : Module.finrank (ZMod 2) Q ≤ r₁ := by
    rw [LinearEquiv.finrank_map_eq]
    have hcard : (Set.range qVecs).toFinset.card ≤ r₁ := by
      rw [Set.toFinset_card]
      exact (Fintype.card_range_le qVecs).trans (by rw [Fintype.card_fin])
    exact (finrank_span_le_card (Set.range qVecs)).trans hcard
  have hW_le : n - Module.finrank (ZMod 2) W ≤ r₂ := by
    rw [LinearEquiv.finrank_map_eq]
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    have hrng : Module.finrank (ZMod 2) (LinearMap.range L) ≤ r₂ :=
      (Submodule.finrank_le _).trans (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    dsimp only [W']
    omega
  refine ⟨Q, W, hQ_le, hW_le, fun M ↦ ?_⟩
  rw [mem_shortcodeConstraintSet, mem_grassmannNiceSet, shortcodeToGrassmann_val]
  have hmap_le : ∀ A C : Submodule (ZMod 2) (Fin n → ZMod 2),
      A.map B.toLinearMap ≤ C.map B.toLinearMap ↔ A ≤ C := by
    intro A C
    constructor
    · intro h v hv
      have := h (Submodule.mem_map_of_mem hv)
      rcases Submodule.mem_map.mp this with ⟨w, hw, heq⟩
      exact B.injective heq ▸ hw
    · exact Submodule.map_mono
  rw [hmap_le Q' _, hmap_le _ W']
  have hLeft : Q' ≤ LinearMap.range (graphEmbed hℓn M) ↔ ∀ j : Fin r₁, rL j ᵥ* M = sL j := by
    rw [Submodule.span_le, Set.range_subset_iff]
    constructor
    · intro h j
      rcases h j with ⟨x, hx⟩
      have hx1 : x = rL j := by
        have := congrArg (firstProj hℓn) hx
        simpa [qVecs] using this
      subst hx1
      have hx2 := congrArg (lastProj hℓn) hx
      simpa [qVecs] using hx2
    · intro h j
      refine ⟨rL j, ?_⟩
      simp [qVecs, h j]
  have hRight : LinearMap.range (graphEmbed hℓn M) ≤ W' ↔ ∀ i : Fin r₂, M *ᵥ q i = t i := by
    constructor
    · intro h i
      ext k
      have hk := h ⟨Pi.single k 1, rfl⟩
      rw [LinearMap.mem_ker] at hk
      have hi := congrFun hk i
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, graphEmbed_apply, wVecs,
        dotProduct_concatVec, single_dotProduct, one_mul, Pi.zero_apply] at hi
      have hdot : (Pi.single k (1 : ZMod 2) ᵥ* M) ⬝ᵥ q i = (M *ᵥ q i) k := by
        rw [← Matrix.dotProduct_mulVec, single_dotProduct, one_mul]
      rw [hdot] at hi
      exact ((zmod_two_add_eq_zero_iff (t i k) ((M *ᵥ q i) k)).mp hi).symm
    · intro h v hv
      rcases LinearMap.mem_range.mp hv with ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      ext i
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, graphEmbed_apply, wVecs,
        dotProduct_concatVec, Pi.zero_apply]
      rw [← Matrix.dotProduct_mulVec, h i, ← dotProduct_add]
      have h0 : t i + t i = 0 := by
        ext k
        exact (zmod_two_add_eq_zero_iff _ _).mpr rfl
      rw [h0, dotProduct_zero]
  rw [hLeft, hRight, and_comm]

/-- **Lemma 22 (Forward direction)**: if `S = grassmannNiceSet ℓ n Q W` is an `r`-nice set in
`𝒢(ℓ, n)` such that `S ∩ 𝒱_ℓ(B)` is nonempty, then `φ_B(S ∩ 𝒱_ℓ(B))` is an `r`-nice set in
`𝒮_{ℓ, n - ℓ}`. -/
theorem image_grassmannNiceSet_isShortcodeNiceSet {ℓ n r : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    {S : Set (GrassmannVertex ℓ n)} (hS : IsGrassmannNiceSet r S)
    (hne : (S ∩ fullProjSet hℓn B).Nonempty) :
    IsShortcodeNiceSet r
      {M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) | shortcodeToGrassmann hℓn B M ∈ S} := by
  classical
  obtain ⟨Q, W, hdim, rfl⟩ := (isGrassmannNiceSet_iff r S).mp hS
  obtain ⟨V₀, hV₀S, hV₀B⟩ := hne
  obtain ⟨hQV₀, hV₀W⟩ := mem_grassmannNiceSet.mp hV₀S
  let Q' := Q.map B.symm.toLinearMap
  let W' := W.map B.symm.toLinearMap
  let V₀' := V₀.1.map B.symm.toLinearMap
  have hQV₀' : Q' ≤ V₀' := Submodule.map_mono hQV₀
  have hV₀W' : V₀' ≤ W' := Submodule.map_mono hV₀W
  have hV₀_proj : V₀'.map (firstProj hℓn) = ⊤ := (mem_fullProjSet hℓn B V₀).mp hV₀B
  have hfirst_inj_V₀ : Function.Injective ((firstProj hℓn).comp V₀'.subtype) := by
    have hsurj : Function.Surjective ((firstProj hℓn).comp V₀'.subtype) := by
      intro y
      have hy : y ∈ V₀'.map (firstProj hℓn) := by rw [hV₀_proj]; trivial
      rcases Submodule.mem_map.mp hy with ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
    have hfin : Module.finrank (ZMod 2) V₀' = Module.finrank (ZMod 2) (Fin ℓ → ZMod 2) := by
      rw [LinearEquiv.finrank_map_eq, V₀.2, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj
  let r₁ := Module.finrank (ZMod 2) Q
  let r₂ := n - Module.finrank (ZMod 2) W
  have hr₁_eq : Module.finrank (ZMod 2) Q' = r₁ := LinearEquiv.finrank_map_eq B.symm Q
  have hr₂_eq : Module.finrank (ZMod 2) (dotOrth W') = r₂ := by
    have h := finrank_dotOrth W'
    have hW' : Module.finrank (ZMod 2) W' = Module.finrank (ZMod 2) W :=
      LinearEquiv.finrank_map_eq B.symm W
    omega
  let bQ := (Module.finBasis (ZMod 2) Q').reindex (finCongr hr₁_eq)
  let bW := (Module.finBasis (ZMod 2) (dotOrth W')).reindex (finCongr hr₂_eq)
  let rL : Fin r₁ → Fin ℓ → ZMod 2 := fun j ↦ firstProj hℓn (bQ j).1
  let sL : Fin r₁ → Fin (n - ℓ) → ZMod 2 := fun j ↦ lastProj hℓn (bQ j).1
  let q : Fin r₂ → Fin (n - ℓ) → ZMod 2 := fun i ↦ lastProj hℓn (bW i).1
  let t : Fin r₂ → Fin ℓ → ZMod 2 := fun i ↦ firstProj hℓn (bW i).1
  have hrL_indep : LinearIndependent (ZMod 2) rL := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum_mem : (∑ j : Fin r₁, g j • (bQ j).1) ∈ Q' :=
      Submodule.sum_mem Q' fun j _ ↦ Submodule.smul_mem Q' (g j) (bQ j).2
    have hproj0 : firstProj hℓn (∑ j : Fin r₁, g j • (bQ j).1) = 0 := by
      rw [map_sum]
      simpa [rL, map_smul] using hg
    have hsum0 : (∑ j : Fin r₁, g j • (bQ j).1) = 0 := by
      have hinj := hfirst_inj_V₀ (a₁ := ⟨_, hQV₀' hsum_mem⟩) (a₂ := 0) (by simpa using hproj0)
      exact congrArg Subtype.val hinj
    have hsumQ0 : ∑ j : Fin r₁, g j • bQ j = 0 := by
      apply Subtype.ext
      simpa [Submodule.coe_sum, Submodule.coe_smul] using hsum0
    exact Fintype.linearIndependent_iff.mp bQ.linearIndependent g hsumQ0
  have hq_indep : LinearIndependent (ZMod 2) q := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let w : Fin n → ZMod 2 := ∑ i : Fin r₂, g i • (bW i).1
    have hw_orth : w ∈ dotOrth W' :=
      Submodule.sum_mem (dotOrth W') fun i _ ↦ Submodule.smul_mem (dotOrth W') (g i) (bW i).2
    have hw_last : lastProj hℓn w = 0 := by
      rw [map_sum]
      simpa [q, map_smul] using hg
    have hw_first : firstProj hℓn w = 0 := by
      ext k
      have hsurj : Pi.single k (1 : ZMod 2) ∈ V₀'.map (firstProj hℓn) := by
        rw [hV₀_proj]; trivial
      rcases Submodule.mem_map.mp hsurj with ⟨v, hv, hv_proj⟩
      have hdot0 : v ⬝ᵥ w = 0 := hw_orth v (hV₀W' hv)
      rw [← concatVec_firstProj_lastProj hℓn v, ← concatVec_firstProj_lastProj hℓn w,
        dotProduct_concatVec, hv_proj, hw_last, dotProduct_zero, add_zero, single_dotProduct,
        one_mul] at hdot0
      exact hdot0
    have hw0 : w = 0 := by
      rw [← concatVec_firstProj_lastProj hℓn w, hw_first, hw_last]
      simpa using concatVec_firstProj_lastProj hℓn (0 : Fin n → ZMod 2)
    have hsumW0 : ∑ i : Fin r₂, g i • bW i = 0 := by
      apply Subtype.ext
      simpa [w, Submodule.coe_sum, Submodule.coe_smul] using hw0
    exact Fintype.linearIndependent_iff.mp bW.linearIndependent g hsumW0
  rw [isShortcodeNiceSet_iff]
  refine ⟨r₁, r₂, hdim, q, t, rL, sL, hq_indep, hrL_indep, ?_⟩
  ext M
  simp only [Set.mem_ofPred_eq, mem_grassmannNiceSet, mem_shortcodeConstraintSet,
    shortcodeToGrassmann_val]
  have hQ_iff : Q ≤ (LinearMap.range (graphEmbed hℓn M)).map B.toLinearMap ↔
      ∀ j : Fin r₁, rL j ᵥ* M = sL j := by
    have h1 : Q ≤ (LinearMap.range (graphEmbed hℓn M)).map B.toLinearMap ↔
        Q' ≤ LinearMap.range (graphEmbed hℓn M) := by
      constructor
      · intro h v hv
        rcases Submodule.mem_map.mp hv with ⟨w, hw, rfl⟩
        rcases Submodule.mem_map.mp (h hw) with ⟨u, hu, heq⟩
        have : B.symm w = u := by
          rw [← heq]
          exact B.symm_apply_apply u
        exact this ▸ hu
      · intro h v hv
        have := h (Submodule.mem_map_of_mem hv)
        exact Submodule.mem_map.mpr ⟨B.symm v, this, B.apply_symm_apply v⟩
    rw [h1]
    constructor
    · intro h j
      rcases h (bQ j).2 with ⟨x, hx⟩
      have hx1 : x = rL j := by
        have := congrArg (firstProj hℓn) hx
        simpa [rL] using this
      subst hx1
      have hx2 := congrArg (lastProj hℓn) hx
      simpa [sL] using hx2
    · intro h v hv
      have hrepr := bQ.sum_repr ⟨v, hv⟩
      have hv_eq : v = ∑ j : Fin r₁, bQ.repr ⟨v, hv⟩ j • (bQ j).1 := by
        have := congrArg Subtype.val hrepr
        simpa only [Submodule.coe_sum, SetLike.val_smul] using this.symm
      rw [hv_eq]
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
      refine ⟨rL j, ?_⟩
      rw [graphEmbed_apply, h j]
      exact concatVec_firstProj_lastProj hℓn (bQ j).1
  have hW_iff : (LinearMap.range (graphEmbed hℓn M)).map B.toLinearMap ≤ W ↔
      ∀ i : Fin r₂, M *ᵥ q i = t i := by
    have h1 : (LinearMap.range (graphEmbed hℓn M)).map B.toLinearMap ≤ W ↔
        LinearMap.range (graphEmbed hℓn M) ≤ W' := by
      constructor
      · intro h v hv
        exact Submodule.mem_map.mpr ⟨B v, h (Submodule.mem_map_of_mem hv), B.symm_apply_apply v⟩
      · intro h v hv
        rcases Submodule.mem_map.mp hv with ⟨u, hu, rfl⟩
        rcases Submodule.mem_map.mp (h hu) with ⟨w, hw, heq⟩
        have : B u = w := by
          rw [← heq]
          exact B.apply_symm_apply w
        exact this ▸ hw
    rw [h1, ← dotOrth_dotOrth W']
    constructor
    · intro h i
      ext k
      have hk := h ⟨Pi.single k 1, rfl⟩ (bW i).1 (bW i).2
      rw [dotProduct_comm, ← concatVec_firstProj_lastProj hℓn (bW i).1, graphEmbed_apply,
        dotProduct_concatVec, single_dotProduct, one_mul] at hk
      have hdot : (Pi.single k (1 : ZMod 2) ᵥ* M) ⬝ᵥ q i = (M *ᵥ q i) k := by
        rw [← Matrix.dotProduct_mulVec, single_dotProduct, one_mul]
      change t i k + (Pi.single k (1 : ZMod 2) ᵥ* M) ⬝ᵥ q i = 0 at hk
      rw [hdot] at hk
      exact ((zmod_two_add_eq_zero_iff (t i k) ((M *ᵥ q i) k)).mp hk).symm
    · intro h v hv w hw
      rcases LinearMap.mem_range.mp hv with ⟨x, rfl⟩
      have hrepr := bW.sum_repr ⟨w, hw⟩
      have hw_eq : w = ∑ i : Fin r₂, bW.repr ⟨w, hw⟩ i • (bW i).1 := by
        have := congrArg Subtype.val hrepr
        simpa only [Submodule.coe_sum, SetLike.val_smul] using this.symm
      rw [hw_eq, sum_dotProduct]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [smul_dotProduct, dotProduct_comm]
      have h0 : graphEmbed hℓn M x ⬝ᵥ (bW i).1 = 0 := by
        rw [← concatVec_firstProj_lastProj hℓn (bW i).1, graphEmbed_apply, dotProduct_concatVec]
        change x ⬝ᵥ t i + (x ᵥ* M) ⬝ᵥ q i = 0
        rw [← Matrix.dotProduct_mulVec, h i, ← dotProduct_add]
        have ht0 : t i + t i = 0 := by
          ext k
          exact (zmod_two_add_eq_zero_iff _ _).mpr rfl
        rw [ht0, dotProduct_zero]
      rw [h0, smul_zero]
  rw [hQ_iff, hW_iff, and_comm]

/-- **Lemma 22 (Converse direction)**: if `T ⊆ Mat_{ℓ, n - ℓ}(𝔽₂)` is an `r`-nice set in
`𝒮_{ℓ, n - ℓ}`, then `φ_B⁻¹(T) = F ∩ 𝒱_ℓ(B)` for an `r`-nice set `F` in `𝒢(ℓ, n)`. -/
theorem preimage_shortcodeNiceSet_eq_inter {ℓ n r : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    {T : Set (Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2))} (hT : IsShortcodeNiceSet r T) :
    ∃ F : Set (GrassmannVertex ℓ n),
      IsGrassmannNiceSet r F ∧
      shortcodeToGrassmann hℓn B '' T = F ∩ fullProjSet hℓn B := by
  classical
  obtain ⟨r₁, r₂, hr12, q, t, rL, sL, hq_indep, hrL_indep, rfl⟩ :=
    (isShortcodeNiceSet_iff r T).mp hT
  let qVecs : Fin r₁ → Fin n → ZMod 2 := fun j ↦ concatVec hℓn (rL j) (sL j)
  let wVecs : Fin r₂ → Fin n → ZMod 2 := fun i ↦ concatVec hℓn (t i) (q i)
  let Q' : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) (Set.range qVecs)
  let L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin r₂ → ZMod 2) :=
    { toFun := fun v i ↦ v ⬝ᵥ wVecs i
      map_add' := fun v₁ v₂ ↦ by ext i; exact add_dotProduct _ _ _
      map_smul' := fun c v ↦ by ext i; simp [smul_dotProduct] }
  let W' : Submodule (ZMod 2) (Fin n → ZMod 2) := LinearMap.ker L
  let Q := Q'.map B.toLinearMap
  let W := W'.map B.toLinearMap
  have hqVecs_indep : LinearIndependent (ZMod 2) qVecs := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hproj : ∑ j : Fin r₁, g j • rL j = 0 := by
      have h1 := congrArg (firstProj hℓn) hg
      rw [map_sum, map_zero] at h1
      simpa [qVecs, map_smul] using h1
    exact Fintype.linearIndependent_iff.mp hrL_indep g hproj
  have hdimQ : Module.finrank (ZMod 2) Q = r₁ := by
    rw [LinearEquiv.finrank_map_eq, finrank_span_eq_card hqVecs_indep, Fintype.card_fin]
  have hL_surj : Function.Surjective L := by
    let P : Submodule (ZMod 2) (Fin (n - ℓ) → ZMod 2) := Submodule.span (ZMod 2) (Set.range q)
    let bq := Module.Basis.span hq_indep
    intro y
    let fP : P →ₗ[ZMod 2] ZMod 2 := bq.constr (ZMod 2) y
    obtain ⟨f, hf⟩ := LinearMap.exists_extend fP
    let u : Fin (n - ℓ) → ZMod 2 := fun k ↦ f (Pi.single k 1)
    refine ⟨concatVec hℓn 0 u, ?_⟩
    ext i
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, wVecs, dotProduct_concatVec, zero_dotProduct,
      zero_add]
    have hfu : ∀ z : Fin (n - ℓ) → ZMod 2, u ⬝ᵥ z = f z := by
      intro z
      have hz : z = ∑ k : Fin (n - ℓ), z k • Pi.single k (1 : ZMod 2) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hz]
      rw [map_sum]
      simp only [dotProduct, map_smul, smul_eq_mul, u, mul_comm]
    rw [hfu (q i)]
    have hcomp := LinearMap.congr_fun hf (bq i)
    have hval : (bq i : Fin (n - ℓ) → ZMod 2) = q i := by
      simp [bq, Module.Basis.span_apply]
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, fP, Module.Basis.constr_basis] at hcomp
    rwa [hval] at hcomp
  have hdimW : n - Module.finrank (ZMod 2) W = r₂ := by
    rw [LinearEquiv.finrank_map_eq]
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    dsimp only [W']
    omega
  refine ⟨grassmannNiceSet ℓ n Q W, (isGrassmannNiceSet_iff r _).mpr ⟨Q, W, by omega, rfl⟩, ?_⟩
  have hM_iff : ∀ M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2),
      M ∈ shortcodeConstraintSet q t rL sL ↔
        shortcodeToGrassmann hℓn B M ∈ grassmannNiceSet ℓ n Q W := by
    intro M
    rw [mem_shortcodeConstraintSet, mem_grassmannNiceSet, shortcodeToGrassmann_val]
    have hmap_le : ∀ A C : Submodule (ZMod 2) (Fin n → ZMod 2),
        A.map B.toLinearMap ≤ C.map B.toLinearMap ↔ A ≤ C := by
      intro A C
      constructor
      · intro h v hv
        rcases Submodule.mem_map.mp (h (Submodule.mem_map_of_mem hv)) with ⟨w, hw, heq⟩
        exact B.injective heq ▸ hw
      · exact Submodule.map_mono
    rw [hmap_le Q' _, hmap_le _ W']
    have hLeft : Q' ≤ LinearMap.range (graphEmbed hℓn M) ↔ ∀ j : Fin r₁, rL j ᵥ* M = sL j := by
      rw [Submodule.span_le, Set.range_subset_iff]
      constructor
      · intro h j
        rcases h j with ⟨x, hx⟩
        have hx1 : x = rL j := by
          have := congrArg (firstProj hℓn) hx
          simpa [qVecs] using this
        subst hx1
        have hx2 := congrArg (lastProj hℓn) hx
        simpa [qVecs] using hx2
      · intro h j
        refine ⟨rL j, ?_⟩
        simp [qVecs, h j]
    have hRight : LinearMap.range (graphEmbed hℓn M) ≤ W' ↔ ∀ i : Fin r₂, M *ᵥ q i = t i := by
      constructor
      · intro h i
        ext k
        have hk := h ⟨Pi.single k 1, rfl⟩
        rw [LinearMap.mem_ker] at hk
        have hi := congrFun hk i
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, graphEmbed_apply, wVecs,
          dotProduct_concatVec, single_dotProduct, one_mul, Pi.zero_apply] at hi
        have hdot : (Pi.single k (1 : ZMod 2) ᵥ* M) ⬝ᵥ q i = (M *ᵥ q i) k := by
          rw [← Matrix.dotProduct_mulVec, single_dotProduct, one_mul]
        rw [hdot] at hi
        exact ((zmod_two_add_eq_zero_iff (t i k) ((M *ᵥ q i) k)).mp hi).symm
      · intro h v hv
        rcases LinearMap.mem_range.mp hv with ⟨x, rfl⟩
        rw [LinearMap.mem_ker]
        ext i
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, graphEmbed_apply, wVecs,
          dotProduct_concatVec, Pi.zero_apply]
        rw [← Matrix.dotProduct_mulVec, h i, ← dotProduct_add]
        have h0 : t i + t i = 0 := by
          ext k
          exact (zmod_two_add_eq_zero_iff _ _).mpr rfl
        rw [h0, dotProduct_zero]
    rw [hLeft, hRight, and_comm]
  ext V
  constructor
  · rintro ⟨M, hMT, rfl⟩
    exact ⟨(hM_iff M).mp hMT, shortcodeToGrassmann_mem_fullProjSet hℓn B M⟩
  · rintro ⟨hVF, hVB⟩
    refine ⟨grassmannToShortcode hℓn B V hVB, ?_,
      shortcodeToGrassmann_grassmannToShortcode hℓn B hVB⟩
    exact (hM_iff _).mpr (by simpa [shortcodeToGrassmann_grassmannToShortcode] using hVF)

end Papers.lipics_itcs_2019_9

end

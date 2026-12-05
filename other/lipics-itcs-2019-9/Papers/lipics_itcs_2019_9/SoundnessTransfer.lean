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

public import Papers.lipics_itcs_2019_9.ExpansionTransfer
public import Papers.lipics_itcs_2019_9.ExpansionToSoundness
import Papers.lipics_itcs_2019_9.Completeness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Soundness Transfer: Theorem 10 and Lemma 23 (Section 3.3)

This module proves the soundness transfer from the Degree-2 Shortcode consistency tests to the
Grassmann consistency test:
1. **Flag-averaging upgrade (`exists_exactDim_niceSet_density_ge`)**: if a set `A ⊆ 𝒱_ℓ` has
   density at least `ε > 0` inside `grassmannNiceSet ℓ n Q₀ W₀` with `dim Q₀ ≤ r` and
   `codim W₀ ≤ r`, and `r ≤ ℓ` and `ℓ + r ≤ n`, then there exist `Q ≤ W` with `dim Q = r` and
   `dim W = n - r` such that `A` has density at least `ε` inside `grassmannNiceSet ℓ n Q W`.
2. **Induced Shortcode labeling** `inducedShortcodeLabeling` for a Grassmann labeling `F` and
   basis `B`, showing exact equivalence between Grassmann edge agreement and Test 2 acceptance,
   and between Shortcode affine agreement and Grassmann linear agreement.
3. **Theorem 10 (`shortcodeSoundness_implies_dkkmsSoundness`)**:
   `ShortcodeSoundnessConjecture → DKKMSSoundnessConjecture`.
4. **Lemma 23 (`uniqueSoundness_implies_dkkmsSoundness`)**:
   `ShortcodeUniqueSoundnessConjecture → DKKMSSoundnessConjecture`.
-/

namespace Papers.lipics_itcs_2019_9

open scoped BigOperators Matrix

/-! ### 1. Flag-Averaging Upgrade to Exact Dimension `(r, n - r)` -/

/-- Given nested subspaces `A ≤ B` of `𝔽₂ⁿ` and any intermediate dimension `d` with
`dim A ≤ d ≤ dim B`, there exists a subspace `M` with `A ≤ M ≤ B` and `dim M = d`. -/
private lemma exists_intermediate_submodule {n : ℕ}
    {A B : Submodule (ZMod 2) (Fin n → ZMod 2)} (hAB : A ≤ B) {d : ℕ}
    (hlo : Module.finrank (ZMod 2) A ≤ d) (hhi : d ≤ Module.finrank (ZMod 2) B) :
    ∃ M : Submodule (ZMod 2) (Fin n → ZMod 2),
      A ≤ M ∧ M ≤ B ∧ Module.finrank (ZMod 2) M = d := by
  classical
  obtain ⟨C, hC_inf, hC_sup⟩ := exists_compl_within hAB
  have hC_dim : Module.finrank (ZMod 2) A + Module.finrank (ZMod 2) C =
      Module.finrank (ZMod 2) B := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq A C
    rw [hC_sup, hC_inf, finrank_bot, add_zero] at h
    exact h.symm
  let k := d - Module.finrank (ZMod 2) A
  have hk_le : k ≤ Module.finrank (ZMod 2) C := by omega
  let bC := Module.finBasis (ZMod 2) C
  let vecs : Fin k → (Fin n → ZMod 2) := fun i ↦ (bC ⟨i.1, lt_of_lt_of_le i.2 hk_le⟩).1
  let K : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) (Set.range vecs)
  have hvecs_indep : LinearIndependent (ZMod 2) vecs := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let g' : Fin (Module.finrank (ZMod 2) C) → ZMod 2 := fun j ↦
      if h : j.1 < k then g ⟨j.1, h⟩ else 0
    have hsumC : ∑ j : Fin (Module.finrank (ZMod 2) C), g' j • bC j = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [SetLike.val_smul, ZeroMemClass.coe_zero]
      have hsplit :
          ∑ j : Fin (Module.finrank (ZMod 2) C), g' j • (bC j).1 =
          ∑ i : Fin k, g i • vecs i := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun j : Fin (Module.finrank (ZMod 2) C) ↦ j.1 < k)]
        have hzero :
            ∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank (ZMod 2) C) ↦ ¬j.1 < k),
              g' j • (bC j).1 = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hnot : ¬j.1 < k := (Finset.mem_filter.mp hj).2
          simp [g', hnot]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val (n := k)) h))
          (fun i _ ↦ ⟨⟨i.1, lt_of_lt_of_le i.2 hk_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
          (fun j hj ↦ by
            have hlt : j.1 < k := (Finset.mem_filter.mp hj).2
            simp [g', hlt, vecs])
      rw [hsplit, hg]
    have hg'0 := Fintype.linearIndependent_iff.mp bC.linearIndependent g' hsumC
    intro i
    have h1 := hg'0 ⟨i.1, lt_of_lt_of_le i.2 hk_le⟩
    simpa [g', i.2] using h1
  have hK_dim : Module.finrank (ZMod 2) K = k := by
    rw [finrank_span_eq_card hvecs_indep, Fintype.card_fin]
  have hK_le_C : K ≤ C := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (bC _).2)
  have hAK_inf : A ⊓ K = ⊥ := by
    rw [eq_bot_iff]
    intro v ⟨hvA, hvK⟩
    have hmem : v ∈ A ⊓ C := ⟨hvA, hK_le_C hvK⟩
    rwa [hC_inf] at hmem
  refine ⟨A ⊔ K, le_sup_left, sup_le hAB (hK_le_C.trans (by rw [← hC_sup]; exact le_sup_right)), ?_⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq A K
  rw [hAK_inf, finrank_bot, add_zero, hK_dim] at h
  omega

/-- Given `Q₀ ≤ V₁ ≤ W₀` and `Q₀ ≤ V₂ ≤ W₀` with `dim V₁ = dim V₂`, there exists a linear
equivalence `g : BasisEquiv n` mapping `Q₀ ↦ Q₀`, `V₁ ↦ V₂`, and `W₀ ↦ W₀`. -/
private lemma exists_basisEquiv_fix_outer_map_mid {n : ℕ}
    {Q₀ V₁ V₂ W₀ : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hQ₁ : Q₀ ≤ V₁) (hV₁W : V₁ ≤ W₀) (hQ₂ : Q₀ ≤ V₂) (hV₂W : V₂ ≤ W₀)
    (hdim : Module.finrank (ZMod 2) V₁ = Module.finrank (ZMod 2) V₂) :
    ∃ g : BasisEquiv n,
      Q₀.map g.toLinearMap = Q₀ ∧
      V₁.map g.toLinearMap = V₂ ∧
      W₀.map g.toLinearMap = W₀ := by
  classical
  obtain ⟨eV, heV⟩ := exists_linearEquiv_fixing hQ₁ hQ₂ hdim
  obtain ⟨D₁, hD₁_inf, hD₁_sup⟩ := exists_compl_within hV₁W
  obtain ⟨D₂, hD₂_inf, hD₂_sup⟩ := exists_compl_within hV₂W
  obtain ⟨E, hE⟩ := Submodule.exists_isCompl W₀
  have hdimD : Module.finrank (ZMod 2) D₁ = Module.finrank (ZMod 2) D₂ := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq V₁ D₁
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq V₂ D₂
    rw [hD₁_sup, hD₁_inf, finrank_bot, add_zero] at h1
    rw [hD₂_sup, hD₂_inf, finrank_bot, add_zero] at h2
    omega
  let mkDecomp :
      ∀ {V D : Submodule (ZMod 2) (Fin n → ZMod 2)},
        V ⊓ D = ⊥ → V ⊔ D = W₀ → ((V × D) × E) ≃ₗ[ZMod 2] (Fin n → ZMod 2) := by
    intro V D hVD_i hVD_s
    have hVD' : IsCompl (V.comap W₀.subtype) (D.comap W₀.subtype) := by
      constructor
      · rw [disjoint_iff, eq_bot_iff]
        intro ⟨v, hv⟩ ⟨hvV, hvD⟩
        have hmem : v ∈ V ⊓ D := ⟨hvV, hvD⟩
        rw [hVD_i, Submodule.mem_bot] at hmem
        exact Subtype.ext hmem
      · rw [codisjoint_iff, eq_top_iff]
        intro ⟨v, hv⟩ _
        rw [← hVD_s] at hv
        rcases Submodule.mem_sup.mp hv with ⟨a, ha, b, hb, rfl⟩
        have haW : a ∈ W₀ := by rw [← hVD_s]; exact Submodule.mem_sup_left ha
        have hbW : b ∈ W₀ := by rw [← hVD_s]; exact Submodule.mem_sup_right hb
        have hsum : (⟨a + b, hVD_s ▸ Submodule.add_mem_sup ha hb⟩ : W₀) =
            ⟨a, haW⟩ + ⟨b, hbW⟩ := rfl
        exact hsum ▸ Submodule.add_mem_sup (s := (⟨a, haW⟩ : W₀)) (t := (⟨b, hbW⟩ : W₀)) ha hb
    let eV' : V ≃ₗ[ZMod 2] V.comap W₀.subtype :=
      { toFun := fun x ↦ ⟨⟨x.1, hVD_s ▸ Submodule.mem_sup_left x.2⟩, x.2⟩
        invFun := fun x ↦ ⟨x.1.1, x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eD' : D ≃ₗ[ZMod 2] D.comap W₀.subtype :=
      { toFun := fun x ↦ ⟨⟨x.1, hVD_s ▸ Submodule.mem_sup_right x.2⟩, x.2⟩
        invFun := fun x ↦ ⟨x.1.1, x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let pVD : (V × D) ≃ₗ[ZMod 2] W₀ :=
      (eV'.prodCongr eD').trans (Submodule.prodEquivOfIsCompl _ _ hVD')
    exact (pVD.prodCongr (LinearEquiv.refl (ZMod 2) E)).trans
      (Submodule.prodEquivOfIsCompl W₀ E hE)
  let Φ₁ := mkDecomp hD₁_inf hD₁_sup
  let Φ₂ := mkDecomp hD₂_inf hD₂_sup
  have hΦ₁_apply : ∀ (v : V₁) (d : D₁) (e : E), Φ₁ ((v, d), e) = v.1 + d.1 + e.1 :=
    fun _ _ _ ↦ rfl
  have hΦ₂_apply : ∀ (v : V₂) (d : D₂) (e : E), Φ₂ ((v, d), e) = v.1 + d.1 + e.1 :=
    fun _ _ _ ↦ rfl
  let eD : D₁ ≃ₗ[ZMod 2] D₂ := LinearEquiv.ofFinrankEq D₁ D₂ hdimD
  let g : BasisEquiv n :=
    Φ₁.symm.trans (((eV.prodCongr eD).prodCongr (LinearEquiv.refl (ZMod 2) E)).trans Φ₂)
  have hg_apply : ∀ (v : V₁) (d : D₁) (e : E),
      g (v.1 + d.1 + e.1) = (eV v).1 + (eD d).1 + e.1 := by
    intro v d e
    have h1 : Φ₁ ((v, d), e) = v.1 + d.1 + e.1 := hΦ₁_apply v d e
    change Φ₂ (((eV.prodCongr eD).prodCongr (LinearEquiv.refl (ZMod 2) E))
      (Φ₁.symm (v.1 + d.1 + e.1))) = _
    rw [← h1, LinearEquiv.symm_apply_apply]
    exact hΦ₂_apply (eV v) (eD d) e
  refine ⟨g, ?_, ?_, ?_⟩
  · apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨q, hq, rfl⟩
      have hval := hg_apply ⟨q, hQ₁ hq⟩ 0 0
      simp only [ZeroMemClass.coe_zero, add_zero, map_zero] at hval
      change g q ∈ Q₀
      rw [hval, heV ⟨q, hq⟩]
      exact hq
    · rw [LinearEquiv.finrank_map_eq]
  · apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨v, hv, rfl⟩
      have hval := hg_apply ⟨v, hv⟩ 0 0
      simp only [ZeroMemClass.coe_zero, add_zero, map_zero] at hval
      change g v ∈ V₂
      rw [hval]
      exact (eV ⟨v, hv⟩).2
    · rw [LinearEquiv.finrank_map_eq, hdim]
  · apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨w, hw, rfl⟩
      rw [← hD₁_sup] at hw
      rcases Submodule.mem_sup.mp hw with ⟨v, hv, d, hd, rfl⟩
      have hval := hg_apply ⟨v, hv⟩ ⟨d, hd⟩ 0
      simp only [ZeroMemClass.coe_zero, add_zero] at hval
      change g (v + d) ∈ W₀
      rw [hval, ← hD₂_sup]
      exact Submodule.add_mem_sup (eV ⟨v, hv⟩).2 (eD ⟨d, hd⟩).2
    · rw [LinearEquiv.finrank_map_eq]

/-- **Flag-averaging upgrade**: if `A ⊆ 𝒱_ℓ` has density at least `ε > 0` inside
`grassmannNiceSet ℓ n Q₀ W₀` where `dim Q₀ ≤ r` and `n - dim W₀ ≤ r`, and `r ≤ ℓ` with
`ℓ + r ≤ n`, then there exist subspaces `Q ≤ W` with exact dimensions `dim Q = r` and
`dim W = n - r` such that `subsetDensity A (grassmannNiceSet ℓ n Q W) ≥ ε`. -/
public theorem exists_exactDim_niceSet_density_ge {ℓ n r : ℕ}
    (hrℓ : r ≤ ℓ) (hℓrn : ℓ + r ≤ n)
    (A : Set (GrassmannVertex ℓ n))
    (Q₀ W₀ : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hQ₀ : Module.finrank (ZMod 2) Q₀ ≤ r)
    (hW₀ : n - Module.finrank (ZMod 2) W₀ ≤ r)
    {ε : ℝ} (hε : 0 < ε)
    (hA : subsetDensity A (grassmannNiceSet ℓ n Q₀ W₀) ≥ ε) :
    ∃ (Q W : Submodule (ZMod 2) (Fin n → ZMod 2)),
      Q ≤ W ∧ Module.finrank (ZMod 2) Q = r ∧ Module.finrank (ZMod 2) W = n - r ∧
      subsetDensity A (grassmannNiceSet ℓ n Q W) ≥ ε := by
  classical
  have hF₀_pos : 0 < Nat.card {V : GrassmannVertex ℓ n // V ∈ grassmannNiceSet ℓ n Q₀ W₀} := by
    by_contra h0
    have heq0 : Nat.card {V : GrassmannVertex ℓ n // V ∈ grassmannNiceSet ℓ n Q₀ W₀} = 0 := by omega
    rw [subsetDensity_eq, heq0] at hA
    simp at hA
    linarith
  have hF₀_ne : Nonempty {V : GrassmannVertex ℓ n // V ∈ grassmannNiceSet ℓ n Q₀ W₀} :=
    (Nat.card_pos_iff.mp hF₀_pos).1
  obtain ⟨⟨V₀, hV₀_mem⟩⟩ := hF₀_ne
  -- Define the finite type of exact-dimension flags `(Q, W)` nested between `Q₀` and `W₀`.
  let Flags := {p : Submodule (ZMod 2) (Fin n → ZMod 2) ×
      Submodule (ZMod 2) (Fin n → ZMod 2) //
    Q₀ ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ W₀ ∧
      Module.finrank (ZMod 2) p.1 = r ∧ Module.finrank (ZMod 2) p.2 = n - r}
  have hW₀_ge : n - r ≤ Module.finrank (ZMod 2) W₀ := by omega
  -- Every `V ∈ grassmannNiceSet ℓ n Q₀ W₀` sits inside at least one flag `(Q, W) ∈ Flags`.
  have hex_flag : ∀ V : {V : GrassmannVertex ℓ n // V ∈ grassmannNiceSet ℓ n Q₀ W₀},
      ∃ p : Flags, V.1 ∈ grassmannNiceSet ℓ n p.1.1 p.1.2 := by
    intro V
    obtain ⟨hQV, hVW⟩ := mem_grassmannNiceSet.mp V.2
    obtain ⟨Q, hQ₀Q, hQV', hQdim⟩ :=
      exists_intermediate_submodule hQV hQ₀ (by rw [V.1.2]; exact hrℓ)
    obtain ⟨W, hVW', hWW₀, hWdim⟩ :=
      exists_intermediate_submodule hVW (by rw [V.1.2]; omega) hW₀_ge
    exact ⟨⟨(Q, W), hQ₀Q, hQV'.trans hVW', hWW₀, hQdim, hWdim⟩,
      mem_grassmannNiceSet.mpr ⟨hQV', hVW'⟩⟩
  -- Every `V ∈ grassmannNiceSet ℓ n Q₀ W₀` belongs to the SAME number `c` of flags in `Flags`.
  let flagCount : {V : GrassmannVertex ℓ n // V ∈ grassmannNiceSet ℓ n Q₀ W₀} → ℕ := fun V ↦
    (Finset.univ.filter fun p : Flags ↦ V.1 ∈ grassmannNiceSet ℓ n p.1.1 p.1.2).card
  let c : ℕ := flagCount ⟨V₀, hV₀_mem⟩
  have hc_pos : 0 < c := by
    obtain ⟨p₀, hp₀⟩ := hex_flag ⟨V₀, hV₀_mem⟩
    exact Finset.card_pos.mpr ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hp₀⟩⟩
  have hflagCount_eq : ∀ V : {V : GrassmannVertex ℓ n // V ∈ grassmannNiceSet ℓ n Q₀ W₀},
      flagCount V = c := by
    intro V
    obtain ⟨hQ₀V, hVW₀⟩ := mem_grassmannNiceSet.mp V.2
    obtain ⟨hQ₀V₀, hV₀W₀⟩ := mem_grassmannNiceSet.mp hV₀_mem
    obtain ⟨g, hgQ, hgV, hgW⟩ :=
      exists_basisEquiv_fix_outer_map_mid hQ₀V hVW₀ hQ₀V₀ hV₀W₀ (by rw [V.1.2, V₀.2])
    have hmap_le : ∀ X Y : Submodule (ZMod 2) (Fin n → ZMod 2),
        X.map g.toLinearMap ≤ Y.map g.toLinearMap ↔ X ≤ Y := by
      intro X Y
      constructor
      · intro h x hx
        rcases Submodule.mem_map.mp (h (Submodule.mem_map_of_mem hx)) with ⟨y, hy, heq⟩
        exact g.injective heq ▸ hy
      · exact Submodule.map_mono
    have hgQ' : Q₀.map g.symm.toLinearMap = Q₀ := by
      conv_lhs => rw [← hgQ]
      rw [← Submodule.map_comp]
      have : g.symm.toLinearMap.comp g.toLinearMap = LinearMap.id := by ext x; simp
      rw [this, Submodule.map_id]
    have hgV' : V₀.1.map g.symm.toLinearMap = V.1.1 := by
      conv_lhs => rw [← hgV]
      rw [← Submodule.map_comp]
      have : g.symm.toLinearMap.comp g.toLinearMap = LinearMap.id := by ext x; simp
      rw [this, Submodule.map_id]
    have hgW' : W₀.map g.symm.toLinearMap = W₀ := by
      conv_lhs => rw [← hgW]
      rw [← Submodule.map_comp]
      have : g.symm.toLinearMap.comp g.toLinearMap = LinearMap.id := by ext x; simp
      rw [this, Submodule.map_id]
    refine Finset.card_bij
      (fun p _ ↦ ⟨(p.1.1.map g.toLinearMap, p.1.2.map g.toLinearMap),
        hgQ.symm.le.trans (Submodule.map_mono p.2.1),
        Submodule.map_mono p.2.2.1,
        (Submodule.map_mono p.2.2.2.1).trans hgW.le,
        by rw [LinearEquiv.finrank_map_eq, p.2.2.2.2.1],
        by rw [LinearEquiv.finrank_map_eq, p.2.2.2.2.2]⟩)
      ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_grassmannNiceSet] at hp ⊢
      exact ⟨(Submodule.map_mono hp.1).trans hgV.le, hgV.symm.le.trans (Submodule.map_mono hp.2)⟩
    · intro p₁ _ p₂ _ heq
      have h1 : p₁.1.1.map g.toLinearMap = p₂.1.1.map g.toLinearMap :=
        congrArg (fun x : Flags ↦ x.1.1) heq
      have h2 : p₁.1.2.map g.toLinearMap = p₂.1.2.map g.toLinearMap :=
        congrArg (fun x : Flags ↦ x.1.2) heq
      apply Subtype.ext
      refine Prod.ext (le_antisymm ((hmap_le _ _).mp h1.le) ((hmap_le _ _).mp h1.symm.le))
        (le_antisymm ((hmap_le _ _).mp h2.le) ((hmap_le _ _).mp h2.symm.le))
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_grassmannNiceSet] at hq
      let p : Flags :=
        ⟨(q.1.1.map g.symm.toLinearMap, q.1.2.map g.symm.toLinearMap),
          hgQ'.symm.le.trans (Submodule.map_mono q.2.1),
          Submodule.map_mono q.2.2.1,
          (Submodule.map_mono q.2.2.2.1).trans hgW'.le,
          by rw [LinearEquiv.finrank_map_eq, q.2.2.2.2.1],
          by rw [LinearEquiv.finrank_map_eq, q.2.2.2.2.2]⟩
      refine ⟨p, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_grassmannNiceSet, p]
        exact ⟨(Submodule.map_mono hq.1).trans hgV'.le,
          hgV'.symm.le.trans (Submodule.map_mono hq.2)⟩
      · apply Subtype.ext
        have hcomp : g.toLinearMap.comp g.symm.toLinearMap = LinearMap.id := by ext x; simp
        refine Prod.ext ?_ ?_
        · dsimp only [p]; rw [← Submodule.map_comp, hcomp, Submodule.map_id]
        · dsimp only [p]; rw [← Submodule.map_comp, hcomp, Submodule.map_id]
  -- Double counting over `p : Flags`.
  let nAll : Flags → ℕ := fun p ↦
    Nat.card {V : GrassmannVertex ℓ n // V ∈ grassmannNiceSet ℓ n p.1.1 p.1.2}
  let nHit : Flags → ℕ := fun p ↦
    Nat.card {V : GrassmannVertex ℓ n // V ∈ A ∧ V ∈ grassmannNiceSet ℓ n p.1.1 p.1.2}
  have hsum_All : ∑ p : Flags, nAll p =
      c * Nat.card {V : GrassmannVertex ℓ n // V ∈ grassmannNiceSet ℓ n Q₀ W₀} := by
    have hp_eq : ∀ p : Flags, nAll p =
        (Finset.univ.filter fun V : {V : GrassmannVertex ℓ n // V ∈ grassmannNiceSet ℓ n Q₀ W₀} ↦
          V.1 ∈ grassmannNiceSet ℓ n p.1.1 p.1.2).card := by
      intro p
      dsimp only [nAll]
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr
        { toFun := fun V ↦
            have hV₀' : V.1 ∈ grassmannNiceSet ℓ n Q₀ W₀ := by
              obtain ⟨h1, h2⟩ := mem_grassmannNiceSet.mp V.2
              exact mem_grassmannNiceSet.mpr ⟨p.2.1.trans h1, h2.trans p.2.2.2.1⟩
            ⟨⟨V.1, hV₀'⟩, V.2⟩
          invFun := fun V ↦ ⟨V.1.1, V.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    simp_rw [hp_eq, Finset.card_filter]
    rw [Finset.sum_comm]
    have hV_eq : ∀ V : {V : GrassmannVertex ℓ n // V ∈ grassmannNiceSet ℓ n Q₀ W₀},
        (∑ p : Flags, if V.1 ∈ grassmannNiceSet ℓ n p.1.1 p.1.2 then 1 else 0) = c := by
      intro V
      rw [← Finset.card_filter]
      exact hflagCount_eq V
    simp_rw [hV_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    ring
  have hsum_Hit : ∑ p : Flags, nHit p =
      c * Nat.card {V : GrassmannVertex ℓ n // V ∈ A ∧ V ∈ grassmannNiceSet ℓ n Q₀ W₀} := by
    have hp_eq : ∀ p : Flags, nHit p =
        (Finset.univ.filter fun V : {V : GrassmannVertex ℓ n //
            V ∈ A ∧ V ∈ grassmannNiceSet ℓ n Q₀ W₀} ↦
          V.1 ∈ grassmannNiceSet ℓ n p.1.1 p.1.2).card := by
      intro p
      dsimp only [nHit]
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr
        { toFun := fun V ↦
            have hV₀' : V.1 ∈ grassmannNiceSet ℓ n Q₀ W₀ := by
              obtain ⟨h1, h2⟩ := mem_grassmannNiceSet.mp V.2.2
              exact mem_grassmannNiceSet.mpr ⟨p.2.1.trans h1, h2.trans p.2.2.2.1⟩
            ⟨⟨V.1, V.2.1, hV₀'⟩, V.2.2⟩
          invFun := fun V ↦ ⟨V.1.1, V.1.2.1, V.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    simp_rw [hp_eq, Finset.card_filter]
    rw [Finset.sum_comm]
    have hV_eq : ∀ V : {V : GrassmannVertex ℓ n // V ∈ A ∧ V ∈ grassmannNiceSet ℓ n Q₀ W₀},
        (∑ p : Flags, if V.1 ∈ grassmannNiceSet ℓ n p.1.1 p.1.2 then 1 else 0) = c := by
      intro V
      rw [← Finset.card_filter]
      exact hflagCount_eq ⟨V.1, V.2.2⟩
    simp_rw [hV_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    ring
  have hA_mul :
      ε * (Nat.card {V : GrassmannVertex ℓ n // V ∈ grassmannNiceSet ℓ n Q₀ W₀} : ℝ) ≤
        (Nat.card {V : GrassmannVertex ℓ n // V ∈ A ∧ V ∈ grassmannNiceSet ℓ n Q₀ W₀} : ℝ) := by
    rw [subsetDensity_eq] at hA
    have hpos : (0 : ℝ) <
        (Nat.card {V : GrassmannVertex ℓ n // V ∈ grassmannNiceSet ℓ n Q₀ W₀} : ℝ) := by
      exact_mod_cast hF₀_pos
    exact (le_div_iff₀ hpos).mp hA
  have havg : ε * (∑ p : Flags, (nAll p : ℝ)) ≤ ∑ p : Flags, (nHit p : ℝ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, hsum_All, hsum_Hit]
    push_cast
    have hc_nn : (0 : ℝ) ≤ (c : ℝ) := by positivity
    nlinarith
  have hsum_All_pos : (0 : ℝ) < ∑ p : Flags, (nAll p : ℝ) := by
    rw [← Nat.cast_sum, hsum_All]
    exact_mod_cast Nat.mul_pos hc_pos hF₀_pos
  -- Pigeonhole over `Flags`: some `p : Flags` has `nAll p > 0` and `nHit p ≥ ε * nAll p`.
  by_contra hnone
  push Not at hnone
  have hlt_all : ∀ p : Flags,
      (nHit p : ℝ) ≤ ε * (nAll p : ℝ) ∧ (0 < nAll p → (nHit p : ℝ) < ε * (nAll p : ℝ)) := by
    intro p
    have hlt := hnone p.1.1 p.1.2 p.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
    by_cases hpos : 0 < nAll p
    · rw [subsetDensity_eq] at hlt
      have hposR : (0 : ℝ) < (nAll p : ℝ) := by exact_mod_cast hpos
      have h1 : (nHit p : ℝ) < ε * (nAll p : ℝ) := (div_lt_iff₀ hposR).mp hlt
      exact ⟨le_of_lt h1, fun _ ↦ h1⟩
    · have hAll0 : nAll p = 0 := by omega
      have hHit0 : nHit p = 0 := by
        have hle : nHit p ≤ nAll p := by
          dsimp only [nHit, nAll]
          refine Nat.card_le_card_of_injective
            (f := fun V : {V : GrassmannVertex ℓ n //
                V ∈ A ∧ V ∈ grassmannNiceSet ℓ n p.1.1 p.1.2} ↦
              (⟨V.1, V.2.2⟩ : {V : GrassmannVertex ℓ n //
                V ∈ grassmannNiceSet ℓ n p.1.1 p.1.2})) ?_
          intro V₁ V₂ h
          exact Subtype.ext
            (congrArg (fun x : {V : GrassmannVertex ℓ n //
              V ∈ grassmannNiceSet ℓ n p.1.1 p.1.2} ↦ x.1) h)
        omega
      rw [hAll0, hHit0]
      exact ⟨by simp, fun h ↦ absurd h (by omega)⟩
  have hex_pos : ∃ p : Flags, 0 < nAll p := by
    by_contra hall0
    push Not at hall0
    have h0 : ∑ p : Flags, (nAll p : ℝ) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by
        have : nAll p = 0 := Nat.eq_zero_of_le_zero (hall0 p)
        simp [this]
    linarith
  obtain ⟨p₁, hp₁⟩ := hex_pos
  have hstrict : ∑ p : Flags, (nHit p : ℝ) < ∑ p : Flags, ε * (nAll p : ℝ) :=
    Finset.sum_lt_sum (fun p _ ↦ (hlt_all p).1) ⟨p₁, Finset.mem_univ p₁, (hlt_all p₁).2 hp₁⟩
  rw [← Finset.mul_sum] at hstrict
  linarith

/-! ### 2. Induced Shortcode Labeling and Agreement Equivalences -/

/-- Over `𝔽₂`, a vector `d` vanishes on `a^⊥` (for `a ≠ 0`) iff `d = 0` or `d = a`. -/
private lemma forall_dotProduct_zero_imp_iff {ℓ : ℕ} {a d : Fin ℓ → ZMod 2} (ha : a ≠ 0) :
    (∀ x : Fin ℓ → ZMod 2, x ⬝ᵥ a = 0 → x ⬝ᵥ d = 0) ↔ d = 0 ∨ d = a := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    obtain ⟨hd0, hda⟩ := hne
    -- `{a, d}` is linearly independent over `𝔽₂`, so `x ↦ (x ⬝ᵥ a, x ⬝ᵥ d)` is surjective.
    let v : Fin 2 → Fin ℓ → ZMod 2 := ![a, d]
    have hv_indep : LinearIndependent (ZMod 2) v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : g 0 • a + g 1 • d = 0 := by simpa [Fin.sum_univ_two, v] using hg
      rcases zmod_two_eq_zero_or_one (g 0) with h0 | h0 <;>
        rcases zmod_two_eq_zero_or_one (g 1) with h1 | h1
      · intro i; fin_cases i <;> assumption
      · rw [h0, h1, zero_smul, zero_add, one_smul] at hsum; exact absurd hsum hd0
      · rw [h0, h1, one_smul, zero_smul, add_zero] at hsum; exact absurd hsum ha
      · rw [h0, h1, one_smul, one_smul] at hsum
        exfalso
        apply hda
        ext k
        have hk := congrFun hsum k
        simp only [Pi.add_apply, Pi.zero_apply] at hk
        rcases zmod_two_eq_zero_or_one (a k) with hak | hak <;>
          rcases zmod_two_eq_zero_or_one (d k) with hdk | hdk <;>
          rw [hak, hdk] at hk ⊢ <;> exact absurd hk (by decide)
    let P := Submodule.span (ZMod 2) (Set.range v)
    let bv := Module.Basis.span hv_indep
    let fP : P →ₗ[ZMod 2] ZMod 2 := bv.constr (ZMod 2) ![0, 1]
    obtain ⟨f, hf⟩ := LinearMap.exists_extend fP
    let x : Fin ℓ → ZMod 2 := fun k ↦ f (Pi.single k 1)
    have hfx : ∀ z : Fin ℓ → ZMod 2, x ⬝ᵥ z = f z := by
      intro z
      have hz : z = ∑ k : Fin ℓ, z k • Pi.single k (1 : ZMod 2) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hz]
      rw [map_sum]
      simp only [dotProduct, map_smul, smul_eq_mul, x, mul_comm]
    have hxa : x ⬝ᵥ a = 0 := by
      rw [hfx a]
      have hcomp := LinearMap.congr_fun hf (bv 0)
      have hval : (bv 0 : Fin ℓ → ZMod 2) = a := by simp [bv, Module.Basis.span_apply, v]
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, fP, Module.Basis.constr_basis]
        at hcomp
      rw [hval] at hcomp
      simpa using hcomp
    have hxd : x ⬝ᵥ d = 1 := by
      rw [hfx d]
      have hcomp := LinearMap.congr_fun hf (bv 1)
      have hval : (bv 1 : Fin ℓ → ZMod 2) = d := by simp [bv, Module.Basis.span_apply, v]
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, fP, Module.Basis.constr_basis]
        at hcomp
      rw [hval] at hcomp
      simpa using hcomp
    have hxd0 := h x hxa
    rw [hxd] at hxd0
    exact (one_ne_zero (α := ZMod 2)) hxd0
  · rintro (rfl | rfl) x hx
    · exact dotProduct_zero x
    · exact hx

/-- The Shortcode labeling `G_B : Mat_{ℓ, n - ℓ}(𝔽₂) → 𝔽₂^ℓ` induced by a Grassmann labeling
`F : GrassmannLabeling ℓ n` and a basis `B : BasisEquiv n`:
`G_B(M)_i = F(φ_B⁻¹ M)(v_i)`, where `v_i` is the `i`-th canonical basis vector of `φ_B⁻¹ M`. -/
public noncomputable def inducedShortcodeLabeling {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (F : GrassmannLabeling ℓ n) :
    Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) → (Fin ℓ → ZMod 2) :=
  fun M i ↦
    F (shortcodeToGrassmann hℓn B M)
      (canonicalBasisVec hℓn B (shortcodeToGrassmann hℓn B M)
        (shortcodeToGrassmann_mem_fullProjSet hℓn B M) i)

/-- Evaluation of `F (φ_B⁻¹ M)` on `B (x, x ᵥ* M)` equals `x ⬝ᵥ inducedShortcodeLabeling hℓn B F M`.
-/
private lemma grassmannLabeling_apply_graphEmbed {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (F : GrassmannLabeling ℓ n) (M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2))
    (x : Fin ℓ → ZMod 2)
    (hmem : B (graphEmbed hℓn M x) ∈ (shortcodeToGrassmann hℓn B M).1) :
    F (shortcodeToGrassmann hℓn B M) ⟨B (graphEmbed hℓn M x), hmem⟩ =
      x ⬝ᵥ inducedShortcodeLabeling hℓn B F M := by
  let V := shortcodeToGrassmann hℓn B M
  have hV := shortcodeToGrassmann_mem_fullProjSet hℓn B M
  have hv_eq : (⟨B (graphEmbed hℓn M x), hmem⟩ : V.1) =
      ∑ i : Fin ℓ, x i • canonicalBasisVec hℓn B V hV i := by
    apply (fullProjEquiv hℓn B V hV).injective
    rw [map_sum]
    ext k
    simp only [fullProjEquiv_apply, LinearEquiv.symm_apply_apply, graphEmbed_apply,
      firstProj_concatVec, map_smul, firstProj_canonicalBasisVec, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [Pi.single_eq_of_ne (Ne.symm hik)]
    · intro habs; exact absurd (Finset.mem_univ k) habs
  rw [hv_eq, map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct, inducedShortcodeLabeling, V]

/-- **Exact edge-agreement equivalence**: for nonzero `a, b`, the Grassmann labeling `F` agrees on
`φ_B⁻¹(M)` and `φ_B⁻¹(M + a bᵀ)` iff the induced Shortcode labeling `G_B` passes Test 2 on
`(M, a, b)`. -/
public theorem grassmannAgree_shortcodeToGrassmann_iff {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (F : GrassmannLabeling ℓ n) (M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2))
    {a : Fin ℓ → ZMod 2} {b : Fin (n - ℓ) → ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) :
    grassmannAgree F (shortcodeToGrassmann hℓn B M)
        (shortcodeToGrassmann hℓn B (M + Matrix.vecMulVec a b)) ↔
      shortcode2to2Accepts (inducedShortcodeLabeling hℓn B F) M a b := by
  let M' := M + Matrix.vecMulVec a b
  let G := inducedShortcodeLabeling hℓn B F
  rw [grassmannAgree_iff, shortcode2to2Accepts_iff]
  have hagree_iff :
      (∀ (u : Fin n → ZMod 2) (h1 : u ∈ (shortcodeToGrassmann hℓn B M).1)
          (h2 : u ∈ (shortcodeToGrassmann hℓn B M').1),
        F (shortcodeToGrassmann hℓn B M) ⟨u, h1⟩ = F (shortcodeToGrassmann hℓn B M') ⟨u, h2⟩) ↔
      (∀ x : Fin ℓ → ZMod 2, x ⬝ᵥ a = 0 → x ⬝ᵥ (G M + G M') = 0) := by
    constructor
    · intro h x hxa
      have hxM : x ᵥ* M' = x ᵥ* M := by
        dsimp only [M']
        rw [Matrix.vecMul_add]
        have hzero : x ᵥ* Matrix.vecMulVec a b = 0 := by
          ext j
          simp only [Matrix.vecMul, dotProduct, Matrix.vecMulVec_apply, Pi.zero_apply]
          have : ∑ i : Fin ℓ, x i * (a i * b j) = (x ⬝ᵥ a) * b j := by
            rw [dotProduct, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [this, hxa, zero_mul]
        rw [hzero, add_zero]
      have h1 : B (graphEmbed hℓn M x) ∈ (shortcodeToGrassmann hℓn B M).1 := by
        rw [shortcodeToGrassmann_val]
        exact Submodule.mem_map.mpr ⟨graphEmbed hℓn M x, ⟨x, rfl⟩, rfl⟩
      have hge_eq : graphEmbed hℓn M x = graphEmbed hℓn M' x := by
        simp only [graphEmbed_apply, hxM]
      have h2 : B (graphEmbed hℓn M x) ∈ (shortcodeToGrassmann hℓn B M').1 := by
        rw [shortcodeToGrassmann_val, hge_eq]
        exact Submodule.mem_map.mpr ⟨graphEmbed hℓn M' x, ⟨x, rfl⟩, rfl⟩
      have heq := h (B (graphEmbed hℓn M x)) h1 h2
      have he1 := grassmannLabeling_apply_graphEmbed hℓn B F M x h1
      have he2 : F (shortcodeToGrassmann hℓn B M') ⟨B (graphEmbed hℓn M x), h2⟩ = x ⬝ᵥ G M' := by
        have hsub : (⟨B (graphEmbed hℓn M x), h2⟩ : (shortcodeToGrassmann hℓn B M').1) =
            ⟨B (graphEmbed hℓn M' x), hge_eq ▸ h2⟩ := Subtype.ext (congrArg B hge_eq)
        rw [hsub]
        exact grassmannLabeling_apply_graphEmbed hℓn B F M' x (hge_eq ▸ h2)
      rw [he1, he2] at heq
      rw [dotProduct_add, heq]
      rcases zmod_two_eq_zero_or_one (x ⬝ᵥ G M') with h0 | h0 <;> rw [h0] <;> decide
    · intro h u h1 h2
      have h1m : u ∈ (LinearMap.range (graphEmbed hℓn M)).map B.toLinearMap := by
        rwa [shortcodeToGrassmann_val] at h1
      have h2m : u ∈ (LinearMap.range (graphEmbed hℓn M')).map B.toLinearMap := by
        rwa [shortcodeToGrassmann_val] at h2
      rcases Submodule.mem_map.mp h1m with ⟨_, ⟨x, rfl⟩, rfl⟩
      rcases Submodule.mem_map.mp h2m with ⟨_, ⟨y, rfl⟩, hy⟩
      have hxy_emb : graphEmbed hℓn M x = graphEmbed hℓn M' y := B.injective hy.symm
      have hxy : x = y := by
        have := congrArg (firstProj hℓn) hxy_emb
        simpa using this
      subst hxy
      have hlast : x ᵥ* M = x ᵥ* M' := by
        have := congrArg (lastProj hℓn) hxy_emb
        simpa using this
      have hxa : x ⬝ᵥ a = 0 := by
        have hdiff : x ᵥ* Matrix.vecMulVec a b = 0 := by
          have hadd : x ᵥ* M + x ᵥ* Matrix.vecMulVec a b = x ᵥ* M + 0 := by
            rw [← Matrix.vecMul_add, add_zero]
            exact hlast.symm
          exact add_left_cancel hadd
        have hex_b : ∃ j : Fin (n - ℓ), b j = 1 := by
          by_contra hnot
          push Not at hnot
          apply hb
          ext j
          rcases zmod_two_eq_zero_or_one (b j) with hj | hj
          · exact hj
          · exact absurd hj (hnot j)
        obtain ⟨j₀, hj₀⟩ := hex_b
        have hj := congrFun hdiff j₀
        simp only [Matrix.vecMul, dotProduct, Matrix.vecMulVec_apply, Pi.zero_apply] at hj
        have hfac : ∑ i : Fin ℓ, x i * (a i * b j₀) = (x ⬝ᵥ a) * b j₀ := by
          rw [dotProduct, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hfac, hj₀, mul_one] at hj
        exact hj
      have hsum0 := h x hxa
      rw [dotProduct_add] at hsum0
      simp only [LinearEquiv.coe_coe] at h1 h2 ⊢
      have he1 := grassmannLabeling_apply_graphEmbed hℓn B F M x h1
      have hsub : (⟨B (graphEmbed hℓn M x), h2⟩ : (shortcodeToGrassmann hℓn B M').1) =
          ⟨B (graphEmbed hℓn M' x), hxy_emb ▸ h2⟩ := Subtype.ext (congrArg B hxy_emb)
      have he2 : F (shortcodeToGrassmann hℓn B M') ⟨B (graphEmbed hℓn M x), h2⟩ = x ⬝ᵥ G M' := by
        rw [hsub]
        exact grassmannLabeling_apply_graphEmbed hℓn B F M' x (hxy_emb ▸ h2)
      rw [he1, he2]
      rcases zmod_two_eq_zero_or_one (x ⬝ᵥ G M) with h1' | h1' <;>
        rcases zmod_two_eq_zero_or_one (x ⬝ᵥ G M') with h2' | h2' <;>
        rw [h1', h2'] at hsum0 ⊢ <;> exact absurd hsum0 (by decide)
  rw [hagree_iff, forall_dotProduct_zero_imp_iff ha]
  have hadd_iff : ∀ v w : Fin ℓ → ZMod 2, v + w = 0 ↔ w = v := by
    intro v w
    constructor
    · intro h
      ext i
      have hi := congrFun h i
      simp only [Pi.add_apply, Pi.zero_apply] at hi
      rcases zmod_two_eq_zero_or_one (v i) with hv | hv <;>
        rcases zmod_two_eq_zero_or_one (w i) with hw | hw <;>
        rw [hv, hw] at hi ⊢ <;> exact absurd hi (by decide)
    · rintro rfl
      ext i
      rcases zmod_two_eq_zero_or_one (w i) with hw | hw <;>
        rw [Pi.add_apply, Pi.zero_apply, hw] <;> decide
  have hadd_a_iff : ∀ v w : Fin ℓ → ZMod 2, v + w = a ↔ w = v + a := by
    intro v w
    constructor
    · intro h
      ext i
      have hi := congrFun h i
      simp only [Pi.add_apply] at hi ⊢
      rcases zmod_two_eq_zero_or_one (v i) with hv | hv <;>
        rcases zmod_two_eq_zero_or_one (w i) with hw | hw <;>
        rcases zmod_two_eq_zero_or_one (a i) with ha' | ha' <;>
        rw [hv, hw, ha'] at hi ⊢ <;> first | rfl | exact absurd hi (by decide)
    · intro h
      ext i
      have hi := congrFun h i
      simp only [Pi.add_apply] at hi ⊢
      rcases zmod_two_eq_zero_or_one (v i) with hv | hv <;>
        rcases zmod_two_eq_zero_or_one (w i) with hw | hw <;>
        rcases zmod_two_eq_zero_or_one (a i) with ha' | ha' <;>
        rw [hv, hw, ha'] at hi ⊢ <;> first | rfl | exact absurd hi (by decide)
  rw [hadd_iff, hadd_a_iff]

/-- **Exact affine-to-linear agreement equivalence**: given `z ∈ 𝔽₂^{n - ℓ}` and `u ∈ 𝔽₂^ℓ`,
the global linear functional `f(v) = B⁻¹(v) ⬝ᵥ (u, z)` satisfies
`inducedShortcodeLabeling hℓn B F M = M *ᵥ z + u ↔ F (φ_B⁻¹ M) = f|_{φ_B⁻¹ M}`. -/
public theorem inducedShortcodeLabeling_eq_affine_iff {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (F : GrassmannLabeling ℓ n) (z : Fin (n - ℓ) → ZMod 2) (u : Fin ℓ → ZMod 2) :
    ∃ f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      ∀ M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2),
        inducedShortcodeLabeling hℓn B F M = M *ᵥ z + u ↔
          F (shortcodeToGrassmann hℓn B M) =
            grassmannLinearLabeling ℓ f (shortcodeToGrassmann hℓn B M) := by
  let w : Fin n → ZMod 2 := concatVec hℓn u z
  let f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v ↦ B.symm v ⬝ᵥ w
      map_add' := fun v₁ v₂ ↦ by rw [map_add, add_dotProduct]
      map_smul' := fun c v ↦ by simp [map_smul, smul_dotProduct] }
  refine ⟨f, fun M ↦ ?_⟩
  let V := shortcodeToGrassmann hℓn B M
  have hV := shortcodeToGrassmann_mem_fullProjSet hℓn B M
  have hf_basis : ∀ i : Fin ℓ,
      grassmannLinearLabeling ℓ f V (canonicalBasisVec hℓn B V hV i) = (M *ᵥ z + u) i := by
    intro i
    rw [grassmannLinearLabeling_apply]
    dsimp only [V]
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, canonicalBasisVec_shortcodeToGrassmann,
      LinearEquiv.symm_apply_apply, graphEmbed_apply, w, dotProduct_concatVec,
      single_dotProduct, one_mul, Pi.add_apply]
    have hdot : (Pi.single i (1 : ZMod 2) ᵥ* M) ⬝ᵥ z = (M *ᵥ z) i := by
      rw [← Matrix.dotProduct_mulVec, single_dotProduct, one_mul]
    rw [hdot, add_comm]
  constructor
  · intro hM
    ext ⟨v, hv⟩
    have hvm : v ∈ (LinearMap.range (graphEmbed hℓn M)).map B.toLinearMap := by
      rwa [shortcodeToGrassmann_val] at hv
    rcases Submodule.mem_map.mp hvm with ⟨_, ⟨x, rfl⟩, rfl⟩
    simp only [LinearEquiv.coe_coe] at hv ⊢
    have h1 := grassmannLabeling_apply_graphEmbed hℓn B F M x hv
    rw [h1, hM, grassmannLinearLabeling_apply]
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply,
      graphEmbed_apply, w, dotProduct_concatVec, dotProduct_add, ← Matrix.dotProduct_mulVec,
      add_comm]
  · intro hF
    ext i
    have hi := LinearMap.congr_fun hF (canonicalBasisVec hℓn B V hV i)
    rw [hf_basis i] at hi
    exact hi

/-! ### 3. Theorem 10 and Lemma 23 -/

/-- **Theorem 10**: the Degree-2 Shortcode Soundness Hypothesis (Hypothesis 4) implies the
DKKMS Grassmann Soundness Hypothesis (Hypothesis 2). -/
public theorem shortcodeSoundness_implies_dkkmsSoundness
    (hSH : ShortcodeSoundnessConjecture) : DKKMSSoundnessConjecture := by
  classical
  rw [dkkmsSoundnessConjecture_iff]
  intro δ hδ
  obtain ⟨ε, hε, r, hr, ℓ₀, hℓ₀⟩ := (shortcodeSoundnessConjecture_iff.mp hSH) δ hδ
  refine ⟨(288 / 1000 : ℝ) * ε, by positivity, r, hr, max (max ℓ₀ r) 1, ?_⟩
  intro ℓ hℓ_ge
  have hℓ₀' : ℓ ≥ ℓ₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hℓ_ge
  have hrℓ : r ≤ ℓ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hℓ_ge
  have hℓ1 : 1 ≤ ℓ := le_trans (le_max_right _ _) hℓ_ge
  obtain ⟨n₀, hn₀⟩ := hℓ₀ ℓ hℓ₀'
  refine ⟨max (ℓ + max n₀ r) (ℓ + 1), ?_⟩
  intro n hn_ge F hF
  have hℓn : ℓ < n := lt_of_lt_of_le (Nat.lt_succ_self ℓ) (le_trans (le_max_right _ _) hn_ge)
  have hm_ge : n - ℓ ≥ n₀ := by
    have h1 : ℓ + max n₀ r ≤ n := le_trans (le_max_left _ _) hn_ge
    have h2 : n₀ ≤ max n₀ r := le_max_left _ _
    omega
  have hℓrn : ℓ + r ≤ n := by
    have h1 : ℓ + max n₀ r ≤ n := le_trans (le_max_left _ _) hn_ge
    have h2 : r ≤ max n₀ r := le_max_right _ _
    omega
  -- `δ ≤ 1` since `grassmannTestProb F ≤ 1`.
  have hδ_le1 : δ ≤ 1 := by
    have hprob_le1 : grassmannTestProb F ≤ 1 := by
      rw [grassmannTestProb_eq]
      have hle : Nat.card {e : DirectedEdge (grassmannGraph ℓ n) // grassmannAgree F e.1.1 e.1.2} ≤
          Nat.card (DirectedEdge (grassmannGraph ℓ n)) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      have hpos : (0 : ℝ) ≤ (Nat.card (DirectedEdge (grassmannGraph ℓ n)) : ℝ) := by positivity
      exact div_le_one_of_le₀ (by exact_mod_cast hle) hpos
    linarith
  -- Step 1: Pick a basis `B` where `grassmannAgree` holds on ≥ `δ` of Shortcode directed edges.
  rw [grassmannTestProb_eq] at hF
  obtain ⟨B, hB⟩ := exists_basis_directedEdge_prop_ge hℓ1 hℓn
    (fun e ↦ grassmannAgree F e.1.1 e.1.2) hF
  -- Step 2: The induced Shortcode labeling `G` passes Test 2 with probability ≥ `δ`.
  let G := inducedShortcodeLabeling hℓn.le B F
  let Triple := Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin (n - ℓ) → ZMod 2)
  have hG_test : shortcode2to2TestProb G ≥ δ := by
    rw [shortcode2to2TestProb_eq]
    have hpart_tot :
        Nat.card {t : Triple // t.2.1 ≠ 0 ∧ t.2.2 ≠ 0} +
        Nat.card {t : Triple // ¬(t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} = Nat.card Triple := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype, Fintype.card_subtype]
      have h := card_filter_not_add_card_filter (fun t : Triple ↦ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)
      omega
    have hpart_hit :
        Nat.card {t : Triple // shortcode2to2Accepts G t.1 t.2.1 t.2.2 ∧
            (t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} +
        Nat.card {t : Triple // shortcode2to2Accepts G t.1 t.2.1 t.2.2 ∧
            ¬(t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} =
        Nat.card {t : Triple // shortcode2to2Accepts G t.1 t.2.1 t.2.2} := by
      let eSplit :
          {t : Triple // shortcode2to2Accepts G t.1 t.2.1 t.2.2 ∧ (t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} ⊕
          {t : Triple // shortcode2to2Accepts G t.1 t.2.1 t.2.2 ∧ ¬(t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} ≃
          {t : Triple // shortcode2to2Accepts G t.1 t.2.1 t.2.2} :=
        { toFun := Sum.elim (fun x ↦ ⟨x.1, x.2.1⟩) (fun x ↦ ⟨x.1, x.2.1⟩)
          invFun := fun x ↦
            if h : x.1.2.1 ≠ 0 ∧ x.1.2.2 ≠ 0 then Sum.inl ⟨x.1, x.2, h⟩
            else Sum.inr ⟨x.1, x.2, h⟩
          left_inv := fun s ↦ by
            rcases s with ⟨t, h1, h2⟩ | ⟨t, h1, h2⟩
            · simp [h2]
            · simp [h2]
          right_inv := fun ⟨t, h1⟩ ↦ by
            by_cases h : t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 <;> simp [h] }
      rw [← Nat.card_sum, Nat.card_congr eSplit]
    -- On degenerate triples (`a = 0 ∨ b = 0`), `M + a bᵀ = M`, so Test 2 always accepts.
    have hdeg_all :
        Nat.card {t : Triple // shortcode2to2Accepts G t.1 t.2.1 t.2.2 ∧
            ¬(t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} =
        Nat.card {t : Triple // ¬(t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} := by
      refine Nat.card_congr
        { toFun := fun x ↦ ⟨x.1, x.2.2⟩
          invFun := fun x ↦ ⟨x.1, ?_, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hzero : Matrix.vecMulVec x.1.2.1 x.1.2.2 = 0 := by
        by_cases ha : x.1.2.1 = 0
        · rw [ha, Matrix.zero_vecMulVec]
        · have hb : x.1.2.2 = 0 := by
            by_contra hb'
            exact x.2 ⟨ha, hb'⟩
          rw [hb, Matrix.vecMulVec_zero]
      rw [shortcode2to2Accepts_iff, hzero, add_zero]
      exact Or.inl rfl
    -- Nondegenerate triples biject with `DirectedEdge (shortcodeGraph ℓ (n - ℓ))`.
    let fNonDeg : {t : Triple // t.2.1 ≠ 0 ∧ t.2.2 ≠ 0} →
        DirectedEdge (shortcodeGraph ℓ (n - ℓ)) := fun t ↦
      ⟨(t.1.1, t.1.1 + Matrix.vecMulVec t.1.2.1 t.1.2.2),
        (shortcodeGraph_adj_iff_vecMulVec _ _).mpr ⟨t.1.2.1, t.1.2.2, t.2.1, t.2.2, rfl⟩⟩
    have hfNonDeg_bij : Function.Bijective fNonDeg := by
      constructor
      · rintro ⟨⟨M₁, a₁, b₁⟩, ha₁, hb₁⟩ ⟨⟨M₂, a₂, b₂⟩, ha₂, hb₂⟩ h
        have hM : M₁ = M₂ := congrArg (fun x ↦ x.1.1) h
        subst hM
        have hsum : M₁ + Matrix.vecMulVec a₁ b₁ = M₁ + Matrix.vecMulVec a₂ b₂ :=
          congrArg (fun x ↦ x.1.2) h
        have hvec := add_left_cancel hsum
        obtain ⟨ha_eq, hb_eq⟩ := vecMulVec_inj_of_ne_zero ha₁ hb₁ hvec
        subst ha_eq; subst hb_eq; rfl
      · rintro ⟨⟨M, M'⟩, hMM'⟩
        obtain ⟨a, b, ha, hb, hEq⟩ := (shortcodeGraph_adj_iff_vecMulVec M M').mp hMM'
        exact ⟨⟨(M, a, b), ha, hb⟩, Subtype.ext (Prod.ext rfl hEq.symm)⟩
    let eNonDeg : {t : Triple // t.2.1 ≠ 0 ∧ t.2.2 ≠ 0} ≃
        DirectedEdge (shortcodeGraph ℓ (n - ℓ)) :=
      Equiv.ofBijective fNonDeg hfNonDeg_bij
    have hnondeg_tot :
        Nat.card {t : Triple // t.2.1 ≠ 0 ∧ t.2.2 ≠ 0} =
        Nat.card (DirectedEdge (shortcodeGraph ℓ (n - ℓ))) := Nat.card_congr eNonDeg
    have hnondeg_hit :
        Nat.card {t : Triple // shortcode2to2Accepts G t.1 t.2.1 t.2.2 ∧
            (t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} =
        Nat.card {e : DirectedEdge (shortcodeGraph ℓ (n - ℓ)) //
            grassmannAgree F (shortcodeToGrassmann hℓn.le B e.1.1)
              (shortcodeToGrassmann hℓn.le B e.1.2)} := by
      refine Nat.card_congr
        { toFun := fun t ↦
            ⟨eNonDeg ⟨t.1, t.2.2⟩,
              (grassmannAgree_shortcodeToGrassmann_iff hℓn.le B F t.1.1 t.2.2.1 t.2.2.2).mpr t.2.1⟩
          invFun := fun e ↦
            let t := eNonDeg.symm e.1
            have ht_eq : eNonDeg t = e.1 := eNonDeg.apply_symm_apply e.1
            have hM1 : t.1.1 = e.1.1.1 := congrArg (fun x ↦ x.1.1) ht_eq
            have hM2 : t.1.1 + Matrix.vecMulVec t.1.2.1 t.1.2.2 = e.1.1.2 :=
              congrArg (fun x ↦ x.1.2) ht_eq
            ⟨t.1,
              (grassmannAgree_shortcodeToGrassmann_iff hℓn.le B F t.1.1 t.2.1 t.2.2).mp
                (by rw [hM2, hM1]; exact e.2),
              t.2⟩
          left_inv := fun ⟨t, h1, h2⟩ ↦ by
            apply Subtype.ext
            dsimp only
            exact congrArg Subtype.val (eNonDeg.symm_apply_apply ⟨t, h2⟩)
          right_inv := fun ⟨e, he⟩ ↦ by
            apply Subtype.ext
            dsimp only
            exact eNonDeg.apply_symm_apply e }
    have hDES_pos : (0 : ℝ) < (Nat.card (DirectedEdge (shortcodeGraph ℓ (n - ℓ))) : ℝ) := by
      let a₀ : Fin ℓ → ZMod 2 := Pi.single ⟨0, hℓ1⟩ 1
      let b₀ : Fin (n - ℓ) → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
      have ha₀ : a₀ ≠ 0 := fun h ↦
        (one_ne_zero (α := ZMod 2)) (by simpa [a₀] using congrFun h ⟨0, hℓ1⟩)
      have hb₀ : b₀ ≠ 0 := fun h ↦
        (one_ne_zero (α := ZMod 2)) (by simpa [b₀] using congrFun h ⟨0, by omega⟩)
      have : Nonempty (DirectedEdge (shortcodeGraph ℓ (n - ℓ))) :=
        ⟨⟨(0, 0 + Matrix.vecMulVec a₀ b₀),
          (shortcodeGraph_adj_iff_vecMulVec _ _).mpr ⟨a₀, b₀, ha₀, hb₀, rfl⟩⟩⟩
      exact_mod_cast Nat.card_pos (α := DirectedEdge (shortcodeGraph ℓ (n - ℓ)))
    have hB_mul :
        δ * (Nat.card {t : Triple // t.2.1 ≠ 0 ∧ t.2.2 ≠ 0} : ℝ) ≤
          (Nat.card {t : Triple // shortcode2to2Accepts G t.1 t.2.1 t.2.2 ∧
              (t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} : ℝ) := by
      rw [hnondeg_tot, hnondeg_hit]
      exact (le_div_iff₀ hDES_pos).mp hB
    have htot_pos : (0 : ℝ) < (Nat.card Triple : ℝ) := by
      have : Nonempty Triple := ⟨(0, 0, 0)⟩
      exact_mod_cast Nat.card_pos (α := Triple)
    rw [ge_iff_le, le_div_iff₀ htot_pos]
    have hpart_tot_R :
        (Nat.card {t : Triple // t.2.1 ≠ 0 ∧ t.2.2 ≠ 0} : ℝ) +
        (Nat.card {t : Triple // ¬(t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} : ℝ) = (Nat.card Triple : ℝ) := by
      exact_mod_cast hpart_tot
    have hpart_hit_R :
        (Nat.card {t : Triple // shortcode2to2Accepts G t.1 t.2.1 t.2.2 ∧
            (t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} : ℝ) +
        (Nat.card {t : Triple // shortcode2to2Accepts G t.1 t.2.1 t.2.2 ∧
            ¬(t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} : ℝ) =
        (Nat.card {t : Triple // shortcode2to2Accepts G t.1 t.2.1 t.2.2} : ℝ) := by
      exact_mod_cast hpart_hit
    have hdeg_R :
        (Nat.card {t : Triple // shortcode2to2Accepts G t.1 t.2.1 t.2.2 ∧
            ¬(t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} : ℝ) =
        (Nat.card {t : Triple // ¬(t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} : ℝ) := by
      exact_mod_cast hdeg_all
    have hdeg_nn : (0 : ℝ) ≤ (Nat.card {t : Triple // ¬(t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} : ℝ) := by
      positivity
    nlinarith
  -- Step 3: Apply `ShortcodeSoundnessConjecture` to `G` and pull back via `φ_B⁻¹`.
  obtain ⟨q, t, rL, sL, z, u, hagree⟩ := hn₀ (n - ℓ) hm_ge G hG_test
  obtain ⟨Q₀, W₀, hQ₀_le, hW₀_le, hC_iff⟩ := preimage_constraintSet_eq_inter hℓn.le B q t rL sL
  obtain ⟨f, hf_iff⟩ := inducedShortcodeLabeling_eq_affine_iff hℓn.le B F z u
  let C := shortcodeConstraintSet q t rL sL
  have hC_pos : 0 < Nat.card {M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) // M ∈ C} := by
    by_contra h0
    have heq0 : Nat.card {M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) // M ∈ C} = 0 := by omega
    rw [shortcodeAgreeOn_eq] at hagree
    change (Nat.card {M // M ∈ C ∧ G M = M *ᵥ z + u} : ℝ) /
      (Nat.card {M // M ∈ C} : ℝ) ≥ ε at hagree
    rw [heq0] at hagree
    simp at hagree
    linarith
  have hC_ne : (grassmannNiceSet ℓ n Q₀ W₀ ∩ fullProjSet hℓn.le B).Nonempty := by
    obtain ⟨⟨M₀, hM₀⟩⟩ := (Nat.card_pos_iff.mp hC_pos).1
    exact ⟨shortcodeToGrassmann hℓn.le B M₀, (hC_iff M₀).mp hM₀,
      shortcodeToGrassmann_mem_fullProjSet hℓn.le B M₀⟩
  have hproj_ge := card_fullProj_inter_niceSet_ge hℓn.le B Q₀ W₀ hC_ne
  -- Compare cardinalities: `|C| = |ℱ(Q₀, W₀) ∩ 𝒱_ℓ(B)|` and hits in `C` inject into hits in `ℱ`.
  have hC_eq_inter :
      Nat.card {M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) // M ∈ C} =
      Nat.card {V : GrassmannVertex ℓ n //
        V ∈ grassmannNiceSet ℓ n Q₀ W₀ ∧ V ∈ fullProjSet hℓn.le B} := by
    refine Nat.card_congr
      { toFun := fun M ↦ ⟨shortcodeToGrassmann hℓn.le B M.1,
          (hC_iff M.1).mp M.2, shortcodeToGrassmann_mem_fullProjSet hℓn.le B M.1⟩
        invFun := fun V ↦ ⟨grassmannToShortcode hℓn.le B V.1 V.2.2,
          (hC_iff _).mpr (by simpa [shortcodeToGrassmann_grassmannToShortcode] using V.2.1)⟩
        left_inv := fun M ↦ Subtype.ext (grassmannToShortcode_shortcodeToGrassmann hℓn.le B M.1)
        right_inv := fun V ↦
          Subtype.ext (shortcodeToGrassmann_grassmannToShortcode hℓn.le B V.2.2) }
  have hHit_le :
      Nat.card {M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) // M ∈ C ∧ G M = M *ᵥ z + u} ≤
      Nat.card {V : GrassmannVertex ℓ n //
        V ∈ grassmannNiceSet ℓ n Q₀ W₀ ∧ F V = grassmannLinearLabeling ℓ f V} := by
    refine Nat.card_le_card_of_injective
      (fun M ↦ ⟨shortcodeToGrassmann hℓn.le B M.1,
        (hC_iff M.1).mp M.2.1, (hf_iff M.1).mp M.2.2⟩) ?_
    intro M₁ M₂ h
    exact Subtype.ext (shortcodeToGrassmann_injective hℓn.le B (congrArg Subtype.val h))
  -- Deduce `subsetDensity {V | F V = f|_V} (grassmannNiceSet ℓ n Q₀ W₀) ≥ (288 / 1000) * ε`.
  have hF₀_pos : 0 < Nat.card {V : GrassmannVertex ℓ n // V ∈ grassmannNiceSet ℓ n Q₀ W₀} := by
    obtain ⟨V₀, hV₀, _⟩ := hC_ne
    have : Nonempty {V : GrassmannVertex ℓ n // V ∈ grassmannNiceSet ℓ n Q₀ W₀} := ⟨⟨V₀, hV₀⟩⟩
    exact Nat.card_pos
  have hdens₀ :
      subsetDensity {V : GrassmannVertex ℓ n | F V = grassmannLinearLabeling ℓ f V}
        (grassmannNiceSet ℓ n Q₀ W₀) ≥ (288 / 1000 : ℝ) * ε := by
    rw [subsetDensity_eq]
    have hnum_eq :
        Nat.card {V : GrassmannVertex ℓ n //
          V ∈ {V | F V = grassmannLinearLabeling ℓ f V} ∧ V ∈ grassmannNiceSet ℓ n Q₀ W₀} =
        Nat.card {V : GrassmannVertex ℓ n //
          V ∈ grassmannNiceSet ℓ n Q₀ W₀ ∧ F V = grassmannLinearLabeling ℓ f V} :=
      Nat.card_congr
        { toFun := fun V ↦ ⟨V.1, V.2.2, V.2.1⟩
          invFun := fun V ↦ ⟨V.1, V.2.2, V.2.1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hnum_eq]
    have hF₀_posR :
        (0 : ℝ) < (Nat.card {V : GrassmannVertex ℓ n // V ∈ grassmannNiceSet ℓ n Q₀ W₀} : ℝ) := by
      exact_mod_cast hF₀_pos
    rw [ge_iff_le, le_div_iff₀ hF₀_posR]
    rw [shortcodeAgreeOn_eq] at hagree
    have hC_posR :
        (0 : ℝ) < (Nat.card {M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) // M ∈ C} : ℝ) := by
      exact_mod_cast hC_pos
    have hagree_mul :
        ε * (Nat.card {M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) // M ∈ C} : ℝ) ≤
          (Nat.card {M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) // M ∈ C ∧ G M = M *ᵥ z + u} : ℝ) :=
      (le_div_iff₀ hC_posR).mp hagree
    have hHit_leR :
        (Nat.card {M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) // M ∈ C ∧ G M = M *ᵥ z + u} : ℝ) ≤
        (Nat.card {V : GrassmannVertex ℓ n //
          V ∈ grassmannNiceSet ℓ n Q₀ W₀ ∧ F V = grassmannLinearLabeling ℓ f V} : ℝ) := by
      exact_mod_cast hHit_le
    rw [hC_eq_inter] at hagree_mul
    nlinarith
  -- Step 4: Upgrade `(Q₀, W₀)` to exact dimensions `dim Q = r`, `dim W = n - r`.
  obtain ⟨Q, W, hQW, hQdim, hWdim, hdens⟩ :=
    exists_exactDim_niceSet_density_ge hrℓ hℓrn
      {V : GrassmannVertex ℓ n | F V = grassmannLinearLabeling ℓ f V}
      Q₀ W₀ hQ₀_le hW₀_le (by positivity) hdens₀
  refine ⟨Q, W, hQW, hQdim, hWdim, f, ?_⟩
  rw [grassmannAgreeOnNiceSet_eq]
  rw [subsetDensity_eq] at hdens
  have hswap :
      Nat.card {V : GrassmannVertex ℓ n //
        V ∈ {V | F V = grassmannLinearLabeling ℓ f V} ∧ V ∈ grassmannNiceSet ℓ n Q W} =
      Nat.card {V : GrassmannVertex ℓ n //
        V ∈ grassmannNiceSet ℓ n Q W ∧ F V = grassmannLinearLabeling ℓ f V} :=
    Nat.card_congr
      { toFun := fun V ↦ ⟨V.1, V.2.2, V.2.1⟩
        invFun := fun V ↦ ⟨V.1, V.2.2, V.2.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rwa [hswap] at hdens

/-- **Lemma 23**: the Unique Degree-2 Shortcode Soundness Hypothesis (Hypothesis 13) implies the
DKKMS Grassmann Soundness Hypothesis (Hypothesis 2). -/
public theorem uniqueSoundness_implies_dkkmsSoundness
    (hU : ShortcodeUniqueSoundnessConjecture) : DKKMSSoundnessConjecture :=
  shortcodeSoundness_implies_dkkmsSoundness (uniqueSoundness_implies_shortcodeSoundness hU)

end Papers.lipics_itcs_2019_9

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio M. Oller-Marcén, "Further
   generalizations of the parallelogram law", arXiv:1910.06645,
   https://arxiv.org/abs/1910.06645. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1910_06645.Preliminaries

/-!
# Further generalizations of the parallelogram law: Main theorem

This module formalizes Section 3 of Antonio M. Oller-Marcén, *Further generalizations of the
parallelogram law* (`arXiv:1910.06645`), establishing the quadratic-mean ratio identity for
`k`-dimensional diagonals and `k`-dimensional faces of an `N`-dimensional parallelotope, together
with Fonda's codimension-one measure-ratio corollary and three-dimensional unit-cube witnesses.

## Main declarations

- `Papers.arxiv_1910_06645.quadraticMeanSq`, `Papers.arxiv_1910_06645.quadraticMean`:
  Squared quadratic mean and quadratic mean of a real-valued function on a finite set.
- `Papers.arxiv_1910_06645.face_quadraticMeanSq_indexed`,
  `Papers.arxiv_1910_06645.face_quadraticMeanSq_eq`:
  The squared quadratic mean of the `k`-dimensional Euclidean Hausdorff measures of the `k`-faces
  of a parallelotope.
- `Papers.arxiv_1910_06645.diagonal_quadraticMeanSq_eq`,
  `Papers.arxiv_1910_06645.sum_sq_norm_diagonal_wedge_eq`,
  `Papers.arxiv_1910_06645.diagonal_quadraticMeanSq_eq_qdf`:
  The squared quadratic mean of the `k`-dimensional Euclidean Hausdorff measures of the
  `k`-diagonals and its exterior-power reduction.
- `Papers.arxiv_1910_06645.oller_marcen_theorem_sq`,
  `Papers.arxiv_1910_06645.oller_marcen_theorem`,
  `Papers.arxiv_1910_06645.oller_marcen_theorem_euclideanSpace`:
  Oller-Marcén's generalization of the parallelogram law for `1 ≤ k ≤ N - 1`, giving the ratio
  `Real.sqrt (N - k + 1)`.
- `Papers.arxiv_1910_06645.fonda_measure_ratio`:
  Fonda's `k = N - 1` measure-ratio specialization yielding `Real.sqrt 2`.
- `Papers.arxiv_1910_06645.unitCube3_k1_witness`,
  `Papers.arxiv_1910_06645.unitCube3_k2_witness`:
  Concrete non-vacuity witnesses on the standard unit cube in `EuclideanSpace ℝ (Fin 3)` for
  `k = 1` and `k = 2`.

## Source correspondence

- `face_quadraticMeanSq_eq` formalizes the face quadratic-mean formula in Section 3.
- `diagonal_quadraticMeanSq_eq`, `sum_sq_norm_diagonal_wedge_eq`, and
  `diagonal_quadraticMeanSq_eq_qdf` formalize the diagonal quadratic-mean formulas in Section 3.
- `oller_marcen_theorem_sq`, `oller_marcen_theorem`, and `oller_marcen_theorem_euclideanSpace`
  formalize the main theorem of the paper (`1 ≤ k ≤ N - 1`), and `fonda_measure_ratio` formalizes
  the measure-ratio part of Fonda's theorem (`k = N - 1`) in the introduction.

## Formalization Notes

None.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace

namespace Papers.arxiv_1910_06645

/-! ### Quadratic means -/

section QuadraticMean

/-- The squared quadratic mean `(∑ i ∈ s, f i ^ 2) / s.card` of `f : ι → ℝ` on `s : Finset ι`. -/
@[expose] noncomputable def quadraticMeanSq {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ℝ :=
  (∑ i ∈ s, f i ^ 2) / (s.card : ℝ)

/-- Definitional unfolding of `quadraticMeanSq`. -/
theorem quadraticMeanSq_def {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    quadraticMeanSq s f = (∑ i ∈ s, f i ^ 2) / (s.card : ℝ) :=
  rfl

/-- The quadratic mean `√((∑ i ∈ s, f i ^ 2) / s.card)` of `f : ι → ℝ` on `s : Finset ι`. -/
@[expose] noncomputable def quadraticMean {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ℝ :=
  Real.sqrt (quadraticMeanSq s f)

/-- Definitional unfolding of `quadraticMean`. -/
theorem quadraticMean_def {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    quadraticMean s f = Real.sqrt (quadraticMeanSq s f) :=
  rfl

/-- `quadraticMeanSq` is always nonnegative. -/
theorem quadraticMeanSq_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    0 ≤ quadraticMeanSq s f := by
  rw [quadraticMeanSq_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

end QuadraticMean

/-! ### Quadratic mean of k-face measures -/

section FaceQuadraticMean

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Indexed quadratic-mean formula for the `k`-dimensional Euclidean Hausdorff measures of the
`k`-faces `face a p.1.1 p.1.2` over `FaceIndex N k`. -/
theorem face_quadraticMeanSq_indexed (a : Fin N → E) (k : ℕ) :
    quadraticMeanSq (Finset.univ : Finset (FaceIndex N k))
        (fun p ↦ (μHE[k] : Measure E).real (face a p.1.1 p.1.2)) =
      ((2 : ℝ) ^ (N - k) *
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card = k),
            ‖subsetWedge a S‖ ^ 2) /
        ((2 : ℝ) ^ (N - k) * (N.choose k : ℝ)) := by
  rw [quadraticMeanSq_def, Finset.card_univ, card_faceIndex]
  have hsum :
      ∑ p : FaceIndex N k, ((μHE[k] : Measure E).real (face a p.1.1 p.1.2)) ^ 2 =
        (2 : ℝ) ^ (N - k) *
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card = k),
            ‖subsetWedge a S‖ ^ 2 := by
    let SFin : Finset (Finset (Fin N)) :=
      Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card = k)
    let e :
        FaceIndex N k ≃
          Σ S : ↥SFin, ↥(S.1ᶜ.powerset : Finset (Finset (Fin N))) :=
      { toFun := fun p ↦
          ⟨⟨p.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.1⟩⟩,
            ⟨p.1.2, Finset.mem_powerset.mpr p.2.2⟩⟩
        invFun := fun q ↦
          ⟨(q.1.1, q.2.1), (Finset.mem_filter.mp q.1.2).2, Finset.mem_powerset.mp q.2.2⟩
        left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
    let F : (Σ S : ↥SFin, ↥(S.1ᶜ.powerset : Finset (Finset (Fin N)))) → ℝ :=
      fun q ↦ ‖subsetWedge a q.1.1‖ ^ 2
    have hterm (p : FaceIndex N k) :
        ((μHE[k] : Measure E).real (face a p.1.1 p.1.2)) ^ 2 = F (e p) := by
      rw [toReal_euclideanHausdorffMeasure_face a p.1.2 p.2.1]
      rfl
    simp_rw [hterm]
    rw [Equiv.sum_comp e F, Fintype.sum_sigma]
    have hfiber (S : ↥SFin) :
        ∑ _I : ↥(S.1ᶜ.powerset : Finset (Finset (Fin N))), F ⟨S, _I⟩ =
          (2 : ℝ) ^ (N - k) * ‖subsetWedge a S.1‖ ^ 2 := by
      have hScard : S.1.card = k := (Finset.mem_filter.mp S.2).2
      have hcard_c : (S.1ᶜ).card = N - k := by
        rw [Finset.card_compl, Fintype.card_fin, hScard]
      dsimp only [F]
      rw [Finset.sum_coe_sort (S.1ᶜ.powerset) (fun _ ↦ ‖subsetWedge a S.1‖ ^ 2),
        Finset.sum_const, Finset.card_powerset, hcard_c, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
    simp_rw [hfiber, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_coe_sort SFin (fun S ↦ ‖subsetWedge a S‖ ^ 2)
  rw [hsum]
  push_cast
  rfl

/-- Quadratic-mean formula for the `k`-dimensional Euclidean Hausdorff measures of all `k`-faces
of a parallelotope generated by linearly independent vectors `a : Fin N → E`. -/
theorem face_quadraticMeanSq_eq {a : Fin N → E} (ha : LinearIndependent ℝ a) (k : ℕ) :
    quadraticMeanSq (finite_isKFace_parallelotope a k).toFinset
        (fun F ↦ (μHE[k] : Measure E).real F) =
      ((2 : ℝ) ^ (N - k) *
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card = k),
            ‖subsetWedge a S‖ ^ 2) /
        ((2 : ℝ) ^ (N - k) * (N.choose k : ℝ)) := by
  classical
  let g : FaceIndex N k → Set E := fun p ↦ face a p.1.1 p.1.2
  have hg_inj : Function.Injective g := by
    intro p q hpq
    obtain ⟨hS, hI⟩ := face_injective ha p.2.2 q.2.2 hpq
    exact Subtype.ext (Prod.ext hS hI)
  have hs_eq : (finite_isKFace_parallelotope a k).toFinset = Finset.univ.image g := by
    ext F
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ,
      true_and, eq_comm (b := F)]
    exact isKFace_parallelotope_iff ha
  rw [quadraticMeanSq_def, hs_eq, Finset.card_image_of_injective _ hg_inj,
    Finset.sum_image (fun p _ q _ h ↦ hg_inj h)]
  simpa only [quadraticMeanSq_def] using face_quadraticMeanSq_indexed a k

end FaceQuadraticMean

/-! ### Quadratic mean of k-diagonal measures -/

private lemma diagVec_eq_sum {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] (a : Fin N → E)
    {T T₁ : Finset (Fin N)} (hT₁ : T₁ ⊆ T) :
    diagVec a T₁ (T \ T₁) = ∑ v ∈ T, (if v ∈ T₁ then (1 : ℝ) else -1) • a v := by
  have hunion : T₁ ∪ (T \ T₁) = T := Finset.union_sdiff_of_subset hT₁
  have hdisj : Disjoint T₁ (T \ T₁) := disjoint_sdiff_self_right
  conv_rhs => rw [← hunion, Finset.sum_union hdisj]
  have hs1 : ∑ v ∈ T₁, (if v ∈ T₁ then (1 : ℝ) else -1) • a v = ∑ v ∈ T₁, a v :=
    Finset.sum_congr rfl fun v hv ↦ by simp [hv]
  have hs2 : ∑ v ∈ T \ T₁, (if v ∈ T₁ then (1 : ℝ) else -1) • a v = -∑ v ∈ T \ T₁, a v := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv1 : v ∉ T₁ := (Finset.mem_sdiff.mp hv).2
    simp [hv1]
  rw [hs1, hs2, diagVec_def, sub_eq_add_neg]

private lemma sum_powerset_min_filter {N : ℕ} (T : Finset (Fin N)) (hne : T.Nonempty)
    (f : Finset (Fin N) → ℝ) (hf : ∀ T₁ ⊆ T, f (T \ T₁) = f T₁) :
    2 * ∑ T₁ ∈ T.powerset.filter (fun T₁ ↦ T.min' hne ∈ T₁), f T₁ = ∑ T₁ ∈ T.powerset, f T₁ := by
  classical
  let m := T.min' hne
  have hm : m ∈ T := T.min'_mem hne
  rw [← Finset.sum_filter_add_sum_filter_not T.powerset (fun T₁ ↦ m ∈ T₁)]
  have hswap :
      ∑ T₁ ∈ T.powerset.filter (fun T₁ ↦ m ∉ T₁), f T₁ =
        ∑ T₁ ∈ T.powerset.filter (fun T₁ ↦ m ∈ T₁), f T₁ := by
    refine Finset.sum_bij (fun T₁ _ ↦ T \ T₁) ?_ ?_ ?_ ?_
    · intro T₁ hT₁
      obtain ⟨hsub, hm1⟩ := Finset.mem_filter.mp hT₁
      rw [Finset.mem_powerset] at hsub
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, Finset.mem_sdiff.mpr ⟨hm, hm1⟩⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 : T₁ ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1
      have h2 : T₂ ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1
      rw [← Finset.sdiff_sdiff_eq_self h1, heq, Finset.sdiff_sdiff_eq_self h2]
    · intro T₂ hT₂
      obtain ⟨hsub, hm2⟩ := Finset.mem_filter.mp hT₂
      rw [Finset.mem_powerset] at hsub
      refine ⟨T \ T₂, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩,
        Finset.sdiff_sdiff_eq_self hsub⟩
      intro hmem
      exact (Finset.mem_sdiff.mp hmem).2 hm2
    · intro T₁ hT₁
      have h1 : T₁ ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1
      exact (hf T₁ h1).symm
  rw [hswap, two_mul]

private lemma sum_toggle_sign_mul {N : ℕ} (T : Finset (Fin N)) {u v : Fin N} (hu : u ∈ T)
    (huv : u ≠ v) :
    ∑ T₁ ∈ T.powerset,
        (if u ∈ T₁ then (1 : ℝ) else -1) * (if v ∈ T₁ then (1 : ℝ) else -1) = 0 := by
  classical
  let g : Finset (Fin N) → Finset (Fin N) := fun T₁ ↦ if u ∈ T₁ then T₁.erase u else insert u T₁
  have hg_mem {T₁ : Finset (Fin N)} (hT₁ : T₁ ∈ T.powerset) : g T₁ ∈ T.powerset := by
    rw [Finset.mem_powerset] at hT₁ ⊢
    dsimp only [g]
    split_ifs
    · exact (Finset.erase_subset u T₁).trans hT₁
    · exact Finset.insert_subset_iff.mpr ⟨hu, hT₁⟩
  have hg_invol (T₁ : Finset (Fin N)) : g (g T₁) = T₁ := by
    dsimp only [g]
    by_cases h : u ∈ T₁
    · simp [h, Finset.insert_erase h]
    · simp [h, Finset.erase_insert h]
  have hg_term (T₁ : Finset (Fin N)) :
      (if u ∈ g T₁ then (1 : ℝ) else -1) * (if v ∈ g T₁ then (1 : ℝ) else -1) =
        -((if u ∈ T₁ then (1 : ℝ) else -1) * (if v ∈ T₁ then (1 : ℝ) else -1)) := by
    dsimp only [g]
    by_cases hu1 : u ∈ T₁ <;> by_cases hv1 : v ∈ T₁ <;> simp [hu1, hv1, huv.symm]
  have hS :
      (∑ T₁ ∈ T.powerset,
          (if u ∈ T₁ then (1 : ℝ) else -1) * (if v ∈ T₁ then (1 : ℝ) else -1)) =
        -(∑ T₁ ∈ T.powerset,
          (if u ∈ T₁ then (1 : ℝ) else -1) * (if v ∈ T₁ then (1 : ℝ) else -1)) := by
    calc
      ∑ T₁ ∈ T.powerset,
            (if u ∈ T₁ then (1 : ℝ) else -1) * (if v ∈ T₁ then (1 : ℝ) else -1)
          = ∑ T₁ ∈ T.powerset,
              (if u ∈ g T₁ then (1 : ℝ) else -1) * (if v ∈ g T₁ then (1 : ℝ) else -1) := by
          refine Finset.sum_bij (fun T₁ _ ↦ g T₁) (fun _ hT₁ ↦ hg_mem hT₁) ?_ ?_ ?_
          · intro T₁ _ T₂ _ heq
            rw [← hg_invol T₁, heq, hg_invol T₂]
          · intro T₁ hT₁
            exact ⟨g T₁, hg_mem hT₁, hg_invol T₁⟩
          · intro T₁ _
            rw [hg_invol T₁]
      _ = ∑ T₁ ∈ T.powerset,
            -((if u ∈ T₁ then (1 : ℝ) else -1) * (if v ∈ T₁ then (1 : ℝ) else -1)) :=
          Finset.sum_congr rfl fun T₁ _ ↦ hg_term T₁
      _ = -(∑ T₁ ∈ T.powerset,
            (if u ∈ T₁ then (1 : ℝ) else -1) * (if v ∈ T₁ then (1 : ℝ) else -1)) := by
          rw [Finset.sum_neg_distrib]
  linarith

section DiagonalQuadraticMean

variable {N k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Quadratic-mean formula for the `k`-dimensional Euclidean Hausdorff measures of the `k`-diagonals
of a parallelotope generated by linearly independent vectors `a : Fin N → E` for `1 ≤ k ≤ N - 1`,
expressed over `DiagIndex N k`. -/
theorem diagonal_quadraticMeanSq_eq [MeasurableSpace E] [BorelSpace E] {a : Fin N → E}
    (ha : LinearIndependent ℝ a) (hk1 : 1 ≤ k) (hkN : k ≤ N - 1) :
    quadraticMeanSq (finite_diagonalSet a k).toFinset (fun D ↦ (μHE[k] : Measure E).real D) =
      (∑ p : DiagIndex N k, ‖consSubsetWedge (diagVec a p.1.2 (p.1.1 \ p.1.2)) a p.1.1ᶜ‖ ^ 2) /
        ((2 : ℝ) ^ (N - k) * (N.choose (N - k + 1) : ℝ)) := by
  classical
  let g : DiagIndex N k → Set E := fun p ↦ diagonal a p.1.2 (p.1.1 \ p.1.2)
  have hg_inj : Function.Injective g := fun _ _ h ↦ diagIndex_injective ha hk1 hkN h
  have hs_eq : (finite_diagonalSet a k).toFinset = Finset.univ.image g := by
    ext D
    rw [Set.Finite.mem_toFinset, diagonalSet_eq_range, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, Set.mem_range, g, eq_comm]
  have hterm (p : DiagIndex N k) :
      ((μHE[k] : Measure E).real (g p)) ^ 2 =
        ‖consSubsetWedge (diagVec a p.1.2 (p.1.1 \ p.1.2)) a p.1.1ᶜ‖ ^ 2 := by
    have hcard : (p.1.2 ∪ (p.1.1 \ p.1.2))ᶜ.card + 1 = k := by
      rw [Finset.union_sdiff_of_subset p.2.2.1, Finset.card_compl, Fintype.card_fin, p.2.1]
      omega
    dsimp only [g]
    rw [toReal_euclideanHausdorffMeasure_diagonal a hcard, Finset.union_sdiff_of_subset p.2.2.1]
  rw [quadraticMeanSq_def, hs_eq, Finset.card_image_of_injective _ hg_inj, Finset.card_univ,
    card_diagIndex, Finset.sum_image (fun p _ q _ h ↦ hg_inj h)]
  simp_rw [hterm]
  push_cast
  rfl

private lemma sum_fiber_diag_wedge (a : Fin N → E) (T : Finset (Fin N)) (hne : T.Nonempty) :
    ∑ T₁ ∈ T.powerset.filter (fun T₁ ↦ T.min' hne ∈ T₁),
        ‖consSubsetWedge (diagVec a T₁ (T \ T₁)) a Tᶜ‖ ^ 2 =
      (2 : ℝ) ^ (T.card - 1) * ∑ u ∈ T, ‖subsetWedge a (insert u Tᶜ)‖ ^ 2 := by
  let f : Finset (Fin N) → ℝ :=
    fun T₁ ↦ ‖consSubsetWedge (diagVec a T₁ (T \ T₁)) a Tᶜ‖ ^ 2
  have hf_symm (T₁ : Finset (Fin N)) (hT₁ : T₁ ⊆ T) : f (T \ T₁) = f T₁ := by
    dsimp only [f]
    rw [Finset.sdiff_sdiff_eq_self hT₁, diagVec_swap, norm_consSubsetWedge_neg]
  have hhalf := sum_powerset_min_filter T hne f hf_symm
  let x : Fin N → ⋀[ℝ]^(Tᶜ.card + 1) E := fun v ↦ consSubsetWedge (a v) a Tᶜ
  let ε : Finset (Fin N) → Fin N → ℝ := fun T₁ v ↦ if v ∈ T₁ then (1 : ℝ) else -1
  have hf_exp (T₁ : Finset (Fin N)) (hT₁ : T₁ ∈ T.powerset) :
      f T₁ = ∑ u ∈ T, ∑ v ∈ T, ε T₁ u * ε T₁ v * ⟪x u, x v⟫_ℝ := by
    dsimp only [f]
    rw [diagVec_eq_sum a (Finset.mem_powerset.mp hT₁), consSubsetWedge_sum]
    simp_rw [consSubsetWedge_smul]
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    dsimp only [x, ε]
    ring
  have hpowerset_sum :
      ∑ T₁ ∈ T.powerset, f T₁ = (2 : ℝ) ^ T.card * ∑ u ∈ T, ‖x u‖ ^ 2 := by
    rw [Finset.sum_congr rfl hf_exp]
    simp_rw [Finset.sum_comm (s := T.powerset) (t := T), ← Finset.sum_mul]
    have hinner (u : Fin N) (hu : u ∈ T) :
        ∑ v ∈ T, (∑ T₁ ∈ T.powerset, ε T₁ u * ε T₁ v) * ⟪x u, x v⟫_ℝ =
          (2 : ℝ) ^ T.card * ‖x u‖ ^ 2 := by
      rw [Finset.sum_eq_single u]
      · have hdiag : ∑ T₁ ∈ T.powerset, ε T₁ u * ε T₁ u = (2 : ℝ) ^ T.card := by
          have h1 (T₁ : Finset (Fin N)) : ε T₁ u * ε T₁ u = 1 := by
            dsimp only [ε]
            by_cases h : u ∈ T₁ <;> simp [h]
          simp_rw [h1, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one,
            Nat.cast_pow, Nat.cast_ofNat]
        rw [hdiag, real_inner_self_eq_norm_sq]
      · intro v hv hvu
        have hzero : ∑ T₁ ∈ T.powerset, ε T₁ u * ε T₁ v = 0 :=
          sum_toggle_sign_mul T hu hvu.symm
        rw [hzero, zero_mul]
      · intro hu_abs
        exact absurd hu hu_abs
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hpos : 1 ≤ T.card := Finset.card_pos.mpr hne
  have hpow2 : (2 : ℝ) ^ T.card = 2 * (2 : ℝ) ^ (T.card - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
  have hnorm (u : Fin N) (hu : u ∈ T) : ‖x u‖ ^ 2 = ‖subsetWedge a (insert u Tᶜ)‖ ^ 2 := by
    dsimp only [x]
    rw [norm_consSubsetWedge_mem a (Finset.notMem_compl.mpr hu)]
  have hsum_norm : ∑ u ∈ T, ‖x u‖ ^ 2 = ∑ u ∈ T, ‖subsetWedge a (insert u Tᶜ)‖ ^ 2 :=
    Finset.sum_congr rfl hnorm
  rw [hpowerset_sum, hpow2, hsum_norm, mul_assoc] at hhalf
  exact mul_left_cancel₀ two_ne_zero hhalf

private lemma sum_double_count_subsetWedge (a : Fin N → E) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin N) ↦ T.card = N - k + 1),
        ∑ u ∈ T, ‖subsetWedge a (insert u Tᶜ)‖ ^ 2 =
      (k : ℝ) *
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card = k),
          ‖subsetWedge a S‖ ^ 2 := by
  let TFin : Finset (Finset (Fin N)) :=
    Finset.univ.filter (fun T : Finset (Fin N) ↦ T.card = N - k + 1)
  let SFin : Finset (Finset (Fin N)) :=
    Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card = k)
  have hlhs :
      ∑ T ∈ TFin, ∑ u ∈ T, ‖subsetWedge a (insert u Tᶜ)‖ ^ 2 =
        ∑ p ∈ TFin.sigma (fun T ↦ T), ‖subsetWedge a (insert p.2 p.1ᶜ)‖ ^ 2 :=
    Finset.sum_sigma' TFin (fun T ↦ T) fun T u ↦ ‖subsetWedge a (insert u Tᶜ)‖ ^ 2
  have hrhs :
      (k : ℝ) * ∑ S ∈ SFin, ‖subsetWedge a S‖ ^ 2 =
        ∑ q ∈ SFin.sigma (fun S ↦ S), ‖subsetWedge a q.1‖ ^ 2 := by
    rw [Finset.mul_sum]
    have hconst :
        ∑ S ∈ SFin, (k : ℝ) * ‖subsetWedge a S‖ ^ 2 =
          ∑ S ∈ SFin, ∑ _u ∈ S, ‖subsetWedge a S‖ ^ 2 := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hScard : S.card = k := (Finset.mem_filter.mp hS).2
      rw [Finset.sum_const, nsmul_eq_mul]
      congr 1
      exact congrArg Nat.cast hScard.symm
    rw [hconst]
    exact Finset.sum_sigma' SFin (fun S ↦ S) fun S _ ↦ ‖subsetWedge a S‖ ^ 2
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun p _ ↦ ⟨insert p.2 p.1ᶜ, p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hT, hu⟩ := Finset.mem_sigma.mp hp
    have hTcard : p.1.card = N - k + 1 := (Finset.mem_filter.mp hT).2
    have huc : p.2 ∉ p.1ᶜ := Finset.notMem_compl.mpr hu
    have hScard : (insert p.2 p.1ᶜ).card = k := by
      rw [Finset.card_insert_of_notMem huc, Finset.card_compl, Fintype.card_fin, hTcard]
      omega
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hScard⟩, Finset.mem_insert_self p.2 p.1ᶜ⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨hT₁, hu₁⟩ := Finset.mem_sigma.mp hp₁
    obtain ⟨hT₂, hu₂⟩ := Finset.mem_sigma.mp hp₂
    rcases p₁ with ⟨T₁, u₁⟩
    rcases p₂ with ⟨T₂, u₂⟩
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    obtain ⟨hins, rfl⟩ := heq
    have huc₁ : u₁ ∉ T₁ᶜ := Finset.notMem_compl.mpr hu₁
    have huc₂ : u₁ ∉ T₂ᶜ := Finset.notMem_compl.mpr hu₂
    have hc : T₁ᶜ = T₂ᶜ := by
      have her := congrArg (fun A : Finset (Fin N) ↦ A.erase u₁) hins
      simpa [Finset.erase_insert huc₁, Finset.erase_insert huc₂] using her
    have hTeq : T₁ = T₂ := by
      rw [← compl_compl T₁, ← compl_compl T₂, hc]
    subst hTeq
    rfl
  · intro q hq
    obtain ⟨hS, hu⟩ := Finset.mem_sigma.mp hq
    have hScard : q.1.card = k := (Finset.mem_filter.mp hS).2
    let T : Finset (Fin N) := (q.1.erase q.2)ᶜ
    have hTcard : T.card = N - k + 1 := by
      dsimp only [T]
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_erase_of_mem hu, hScard]
      omega
    have huT : q.2 ∈ T := Finset.mem_compl.mpr (Finset.notMem_erase q.2 q.1)
    have hins : insert q.2 Tᶜ = q.1 := by
      dsimp only [T]
      rw [compl_compl, Finset.insert_erase hu]
    refine ⟨⟨T, q.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTcard⟩,
      huT⟩, ?_⟩
    rcases q with ⟨S, u⟩
    simp [hins]
  · intro _ _
    rfl

/-- Unconditional exterior-power identity relating the squared diagonal-wedge sum over
`DiagIndex N k` to the squared `k`-subset-wedge sum for any family `a : Fin N → E` when
`1 ≤ k ≤ N`. -/
theorem sum_sq_norm_diagonal_wedge_eq (a : Fin N → E) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∑ p : DiagIndex N k, ‖consSubsetWedge (diagVec a p.1.2 (p.1.1 \ p.1.2)) a p.1.1ᶜ‖ ^ 2 =
      (2 : ℝ) ^ (N - k) * (k : ℝ) *
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card = k),
          ‖subsetWedge a S‖ ^ 2 := by
  classical
  let TFin : Finset (Finset (Fin N)) :=
    Finset.univ.filter (fun T : Finset (Fin N) ↦ T.card = N - k + 1)
  have hTne (T : ↥TFin) : T.1.Nonempty := by
    rw [← Finset.card_pos, (Finset.mem_filter.mp T.2).2]
    omega
  let e :
      DiagIndex N k ≃
        Σ T : ↥TFin, ↥(T.1.powerset.filter (fun T₁ ↦ T.1.min' (hTne T) ∈ T₁)) :=
    { toFun := fun p ↦
        ⟨⟨p.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.1⟩⟩,
          ⟨p.1.2, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr p.2.2.1, p.2.2.2.2⟩⟩⟩
      invFun := fun q ↦
        ⟨(q.1.1, q.2.1), (Finset.mem_filter.mp q.1.2).2,
          Finset.mem_powerset.mp (Finset.mem_filter.mp q.2.2).1,
          hTne q.1, (Finset.mem_filter.mp q.2.2).2⟩
      left_inv := fun ⟨⟨_, _⟩, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  let G :
      (Σ T : ↥TFin, ↥(T.1.powerset.filter (fun T₁ ↦ T.1.min' (hTne T) ∈ T₁))) → ℝ :=
    fun q ↦ ‖consSubsetWedge (diagVec a q.2.1 (q.1.1 \ q.2.1)) a q.1.1ᶜ‖ ^ 2
  change ∑ p : DiagIndex N k, G (e p) = _
  rw [Equiv.sum_comp e G, Fintype.sum_sigma]
  have hfiber (T : ↥TFin) :
      ∑ T₁ ∈ T.1.powerset.filter (fun T₁ ↦ T.1.min' (hTne T) ∈ T₁),
          ‖consSubsetWedge (diagVec a T₁ (T.1 \ T₁)) a T.1ᶜ‖ ^ 2 =
        (2 : ℝ) ^ (N - k) * ∑ u ∈ T.1, ‖subsetWedge a (insert u T.1ᶜ)‖ ^ 2 := by
    have hcard : T.1.card - 1 = N - k := by
      rw [(Finset.mem_filter.mp T.2).2]
      omega
    rw [sum_fiber_diag_wedge a T.1 (hTne T), hcard]
  have hsigma (T : ↥TFin) :
      ∑ T₁ : ↥(T.1.powerset.filter (fun T₁ ↦ T.1.min' (hTne T) ∈ T₁)), G ⟨T, T₁⟩ =
        (2 : ℝ) ^ (N - k) * ∑ u ∈ T.1, ‖subsetWedge a (insert u T.1ᶜ)‖ ^ 2 := by
    dsimp only [G]
    rw [Finset.sum_coe_sort (T.1.powerset.filter (fun T₁ ↦ T.1.min' (hTne T) ∈ T₁))
      (fun T₁ ↦ ‖consSubsetWedge (diagVec a T₁ (T.1 \ T₁)) a T.1ᶜ‖ ^ 2)]
    exact hfiber T
  simp_rw [hsigma, ← Finset.mul_sum]
  have hcoe :
      ∑ T : ↥TFin, ∑ u ∈ T.1, ‖subsetWedge a (insert u T.1ᶜ)‖ ^ 2 =
        ∑ T ∈ TFin, ∑ u ∈ T, ‖subsetWedge a (insert u Tᶜ)‖ ^ 2 :=
    Finset.sum_coe_sort TFin (fun T ↦ ∑ u ∈ T, ‖subsetWedge a (insert u Tᶜ)‖ ^ 2)
  rw [hcoe, sum_double_count_subsetWedge a hk1 hkN, mul_assoc]

/-- Quadratic-mean formula for the `k`-dimensional Euclidean Hausdorff measures of all
`k`-diagonals of a parallelotope generated by linearly independent vectors `a : Fin N → E` for
`1 ≤ k ≤ N - 1`, reduced to `k`-subset exterior powers. -/
theorem diagonal_quadraticMeanSq_eq_qdf [MeasurableSpace E] [BorelSpace E] {a : Fin N → E}
    (ha : LinearIndependent ℝ a) (hk1 : 1 ≤ k) (hkN : k ≤ N - 1) :
    quadraticMeanSq (finite_diagonalSet a k).toFinset (fun D ↦ (μHE[k] : Measure E).real D) =
      ((2 : ℝ) ^ (N - k) * (k : ℝ) *
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card = k),
            ‖subsetWedge a S‖ ^ 2) /
        ((2 : ℝ) ^ (N - k) * (N.choose (N - k + 1) : ℝ)) := by
  have hkN' : k ≤ N := le_trans hkN (Nat.sub_le N 1)
  rw [diagonal_quadraticMeanSq_eq ha hk1 hkN, sum_sq_norm_diagonal_wedge_eq a hk1 hkN']

end DiagonalQuadraticMean

/-! ### Main theorem and specializations -/

section MainTheorem

variable {N k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma choose_mul_eq_choose_symm (hk1 : 1 ≤ k) (hkN : k ≤ N - 1) :
    (k : ℝ) * (N.choose k : ℝ) = ((N : ℝ) - (k : ℝ) + 1) * (N.choose (N - k + 1) : ℝ) := by
  have hk_le : k ≤ N := le_trans hkN (Nat.sub_le N 1)
  have hm_le : k - 1 ≤ N := le_trans (Nat.sub_le k 1) hk_le
  have hchoose_nat : k * N.choose k = (N - k + 1) * N.choose (N - k + 1) := by
    have hsucc := Nat.choose_succ_right_eq N (k - 1)
    have h1 : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    have h2 : N - (k - 1) = N - k + 1 := by omega
    rw [h1, h2, mul_comm, ← Nat.choose_symm hm_le, h2] at hsucc
    rw [hsucc, mul_comm]
  have hcast := congrArg (Nat.cast (R := ℝ)) hchoose_nat
  push_cast at hcast
  have hsub : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub hk_le
  rw [hsub] at hcast
  exact hcast

/-- Squared form of Oller-Marcén's generalization of the parallelogram law: for `1 ≤ k ≤ N - 1`,
the ratio of the squared quadratic mean of the `k`-dimensional Euclidean Hausdorff measures of the
`k`-diagonals of a parallelotope to that of its `k`-faces equals `N - k + 1`. -/
theorem oller_marcen_theorem_sq {a : Fin N → E} (ha : LinearIndependent ℝ a) (hk1 : 1 ≤ k)
    (hkN : k ≤ N - 1) :
    quadraticMeanSq (finite_diagonalSet a k).toFinset (fun D ↦ (μHE[k] : Measure E).real D) /
        quadraticMeanSq (finite_isKFace_parallelotope a k).toFinset
          (fun F ↦ (μHE[k] : Measure E).real F) =
      (N : ℝ) - (k : ℝ) + 1 := by
  rw [diagonal_quadraticMeanSq_eq_qdf ha hk1 hkN, face_quadraticMeanSq_eq ha k]
  let SFin : Finset (Finset (Fin N)) :=
    Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card = k)
  let W : ℝ := ∑ S ∈ SFin, ‖subsetWedge a S‖ ^ 2
  have hk_le : k ≤ N := le_trans hkN (Nat.sub_le N 1)
  have hW_pos : 0 < W := by
    obtain ⟨S, -, hScard⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N))) (by simpa using hk_le)
    have hSmem : S ∈ SFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hScard⟩
    have hSpos : 0 < ‖subsetWedge a S‖ ^ 2 := by
      have hnorm : 0 < ‖subsetWedge a S‖ := by
        rw [← toReal_euclideanHausdorffMeasure_face a ∅ hScard]
        exact toReal_euclideanHausdorffMeasure_face_pos ha ∅ hScard
      exact sq_pos_of_pos hnorm
    exact lt_of_lt_of_le hSpos
      (Finset.single_le_sum (fun x _ ↦ sq_nonneg ‖subsetWedge a x‖) hSmem)
  have hW_ne : W ≠ 0 := ne_of_gt hW_pos
  have hpow_ne : (2 : ℝ) ^ (N - k) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hck_ne : (N.choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hk_le).ne'
  have hcd_ne : (N.choose (N - k + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : N - k + 1 ≤ N)).ne'
  have hcomb := choose_mul_eq_choose_symm hk1 hkN
  change ((2 : ℝ) ^ (N - k) * (k : ℝ) * W / ((2 : ℝ) ^ (N - k) * (N.choose (N - k + 1) : ℝ))) /
      ((2 : ℝ) ^ (N - k) * W / ((2 : ℝ) ^ (N - k) * (N.choose k : ℝ))) =
    (N : ℝ) - (k : ℝ) + 1
  field_simp
  calc
    (k : ℝ) * (N.choose k : ℝ) = ((N : ℝ) - (k : ℝ) + 1) * (N.choose (N - k + 1) : ℝ) := hcomb
    _ = (N.choose (N - k + 1) : ℝ) * ((N : ℝ) - (k : ℝ) + 1) := mul_comm _ _

/-- Oller-Marcén's generalization of the parallelogram law: for `1 ≤ k ≤ N - 1`, the ratio of the
quadratic mean of the `k`-dimensional Euclidean Hausdorff measures of the `k`-diagonals of a
parallelotope to the quadratic mean of those of its `k`-faces equals `√(N - k + 1)`. -/
theorem oller_marcen_theorem {a : Fin N → E} (ha : LinearIndependent ℝ a) (hk1 : 1 ≤ k)
    (hkN : k ≤ N - 1) :
    quadraticMean (finite_diagonalSet a k).toFinset (fun D ↦ (μHE[k] : Measure E).real D) /
        quadraticMean (finite_isKFace_parallelotope a k).toFinset
          (fun F ↦ (μHE[k] : Measure E).real F) =
      Real.sqrt ((N : ℝ) - (k : ℝ) + 1) := by
  rw [quadraticMean_def, quadraticMean_def, ← Real.sqrt_div (quadraticMeanSq_nonneg _ _),
    oller_marcen_theorem_sq ha hk1 hkN]

/-- Specialization of Oller-Marcén's generalization of the parallelogram law to
`EuclideanSpace ℝ (Fin n)`. -/
theorem oller_marcen_theorem_euclideanSpace {N n k : ℕ}
    {a : Fin N → EuclideanSpace ℝ (Fin n)} (ha : LinearIndependent ℝ a) (hk1 : 1 ≤ k)
    (hkN : k ≤ N - 1) :
    quadraticMean (finite_diagonalSet a k).toFinset
          (fun D ↦ (μHE[k] : Measure (EuclideanSpace ℝ (Fin n))).real D) /
        quadraticMean (finite_isKFace_parallelotope a k).toFinset
          (fun F ↦ (μHE[k] : Measure (EuclideanSpace ℝ (Fin n))).real F) =
      Real.sqrt ((N : ℝ) - (k : ℝ) + 1) :=
  oller_marcen_theorem ha hk1 hkN

/-- Fonda's codimension-one measure-ratio theorem (`k = N - 1`, `N ≥ 2`): the ratio of the
quadratic mean of the `(N - 1)`-dimensional Euclidean Hausdorff measures of the diagonals of an
`N`-parallelotope to that of its faces equals `√2`. -/
theorem fonda_measure_ratio {a : Fin N → E} (ha : LinearIndependent ℝ a) (hN : 2 ≤ N) :
    quadraticMean (finite_diagonalSet a (N - 1)).toFinset
          (fun D ↦ (μHE[N - 1] : Measure E).real D) /
        quadraticMean (finite_isKFace_parallelotope a (N - 1)).toFinset
          (fun F ↦ (μHE[N - 1] : Measure E).real F) =
      Real.sqrt 2 := by
  have h := oller_marcen_theorem ha (k := N - 1) (by omega) (le_refl (N - 1))
  have h1 : 1 ≤ N := by omega
  rw [Nat.cast_sub h1, Nat.cast_one] at h
  ring_nf at h ⊢
  exact h

end MainTheorem

/-! ### Explicit 3-dimensional unit-cube examples -/

section Witnesses

/-- Explicit example on the standard `3`-dimensional unit cube in `EuclideanSpace ℝ (Fin 3)` for
`k = 1`, verifying linear independence of the basis edges, the `12` edges and `4` space diagonals
(`3.choose 1` and `3.choose 3`), and the measure ratio `√3`. -/
theorem unitCube3_k1_witness :
    let a : Fin 3 → EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ
    LinearIndependent ℝ a ∧
      Set.ncard {F : Set (EuclideanSpace ℝ (Fin 3)) | Convex.IsKFace (parallelotope a) 1 F} =
        12 ∧
      (diagonalSet a 1).ncard = 4 ∧
      quadraticMean (finite_diagonalSet a 1).toFinset
          (fun D ↦ (μHE[1] : Measure (EuclideanSpace ℝ (Fin 3))).real D) /
        quadraticMean (finite_isKFace_parallelotope a 1).toFinset
          (fun F ↦ (μHE[1] : Measure (EuclideanSpace ℝ (Fin 3))).real F) =
        Real.sqrt 3 := by
  let a : Fin 3 → EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ
  have ha : LinearIndependent ℝ a :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.linearIndependent
  refine ⟨ha, ?_, ?_, ?_⟩
  · rw [ncard_isKFace_parallelotope ha 1]
    decide
  · rw [ncard_diagonalSet ha (by decide) (by decide)]
    decide
  · have h := oller_marcen_theorem ha (k := 1) (by decide) (by decide)
    norm_num at h
    exact h

/-- Explicit example on the standard `3`-dimensional unit cube in `EuclideanSpace ℝ (Fin 3)` for
`k = 2`, verifying linear independence of the basis edges, the `6` two-dimensional faces and `6`
diagonal rectangles (`3.choose 2` and `3.choose 2`), and the measure ratio `√2`. -/
theorem unitCube3_k2_witness :
    let a : Fin 3 → EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ
    LinearIndependent ℝ a ∧
      Set.ncard {F : Set (EuclideanSpace ℝ (Fin 3)) | Convex.IsKFace (parallelotope a) 2 F} =
        6 ∧
      (diagonalSet a 2).ncard = 6 ∧
      quadraticMean (finite_diagonalSet a 2).toFinset
          (fun D ↦ (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).real D) /
        quadraticMean (finite_isKFace_parallelotope a 2).toFinset
          (fun F ↦ (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).real F) =
        Real.sqrt 2 := by
  let a : Fin 3 → EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ
  have ha : LinearIndependent ℝ a :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.linearIndependent
  refine ⟨ha, ?_, ?_, ?_⟩
  · rw [ncard_isKFace_parallelotope ha 2]
    decide
  · rw [ncard_diagonalSet ha (by decide) (by decide)]
    decide
  · have h := oller_marcen_theorem ha (k := 2) (by decide) (by decide)
    norm_num at h
    exact h

end Witnesses

end Papers.arxiv_1910_06645

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shima Bab Hadiashar, Ashwin Nayak, "On the
   Entanglement Cost of One-Shot Compression", arXiv:1905.02110,
   https://arxiv.org/abs/1905.02110, DOI: https://doi.org/10.22331/q-2020-06-25-286. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_02110.Defs
public import Papers.arxiv_1905_02110.Preliminaries
public import Papers.arxiv_1905_02110.Compression

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Entanglement Cost Lower Bound (Corollary 3.5)

Proves the Schmidt-rank channel reduction for one-way quantum communication protocols and deduces
Corollary 3.5, establishing the universal-constant lower bound on the sum of
communication and entanglement costs (Eq. (3.6)) as well as its unassisted specialization.

## Main results

* `OneWayProtocol.exists_channel_of_schmidtRank`: any one-way protocol with message dimension `d_M`
  and Schmidt rank `r` factors through a quantum channel `Ψ : L(ℂ^{d_M * r}) → L(ℂ^m)`.
* `cor_3_5_entanglement_cost`: Corollary 3.5, Eq. (3.6) lower bound on
  `P.commCost + P.entCost` and unassisted communication lower bound.
-/

public section

namespace Papers.arxiv_1905_02110

open Matrix Cslib.Quantum
open scoped ComplexOrder MatrixOrder Kronecker

/-! ### Schmidt-Rank Channel Reduction and Corollary 3.5 -/

/-- **Schmidt-Rank Channel Reduction**:
Any one-way protocol `P : OneWayProtocol S m` with message dimension `dM` and Schmidt rank
`r = P.schmidtRank` factors through a quantum channel `Ψ : L(ℂ^{dM * r}) → L(ℂ^m)` and family of
density matrices `σ x ∈ D(ℂ^{dM * r})` such that `Ψ (σ x) = P.outputState x` for all `x : S`. -/
theorem OneWayProtocol.exists_channel_of_schmidtRank {S : Type*} {m : ℕ}
    (P : OneWayProtocol S m) :
    ∃ (σ : S → Matrix (Fin (P.dM * P.schmidtRank)) (Fin (P.dM * P.schmidtRank)) ℂ)
      (Ψ : QuantumChannel (Fin (P.dM * P.schmidtRank)) (Fin m)),
      (∀ x : S, IsDensityMatrix (σ x)) ∧
      ∀ x : S, Ψ (σ x) = P.outputState x := by
  classical
  let r := P.schmidtRank
  let C : Matrix (Fin P.dEA) (Fin P.dEB) ℂ := coefficients P.sharedState
  let W_B : Submodule ℂ (EuclideanSpace ℂ (Fin P.dEB)) := LinearMap.range C.transpose.toEuclideanLin
  have hW_dim : Module.finrank ℂ W_B = r := by
    have h1 : Module.finrank ℂ W_B = C.transpose.rank := by
      change Module.finrank ℂ (LinearMap.range C.transpose.toEuclideanLin) =
        Module.finrank ℂ (LinearMap.range C.transpose.mulVecLin)
      let e : EuclideanSpace ℂ (Fin P.dEB) ≃ₗ[ℂ] (Fin P.dEB → ℂ) :=
        WithLp.linearEquiv 2 ℂ (Fin P.dEB → ℂ)
      let e' : EuclideanSpace ℂ (Fin P.dEA) ≃ₗ[ℂ] (Fin P.dEA → ℂ) :=
        WithLp.linearEquiv 2 ℂ (Fin P.dEA → ℂ)
      have hcomm : e.toLinearMap.comp C.transpose.toEuclideanLin =
          C.transpose.mulVecLin.comp e'.toLinearMap := by
        ext v a; rfl
      have hr : (LinearMap.range C.transpose.toEuclideanLin).map e.toLinearMap =
          LinearMap.range C.transpose.mulVecLin := by
        rw [← LinearMap.range_comp, hcomm, LinearMap.range_comp, LinearEquiv.range,
          Submodule.map_top]
      rw [← LinearEquiv.finrank_map_eq e, hr]
    rw [h1, Matrix.rank_transpose]
    exact P.schmidtRank_eq.symm
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin r) ℂ W_B) :=
    ⟨stdOrthonormalBasis ℂ W_B |>.reindex (Fintype.equivFinOfCardEq (by simp [hW_dim]))⟩
  let J : Matrix (Fin P.dEB) (Fin r) ℂ :=
    Matrix.of fun a i ↦ (b i : EuclideanSpace ℂ (Fin P.dEB)).ofLp a
  have hJ_iso : Jᴴ * J = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, J, Matrix.of_apply, Matrix.one_apply]
    have hinner : @inner ℂ _ _ (b i) (b j) = ∑ a : Fin P.dEB,
        (b j : EuclideanSpace ℂ (Fin P.dEB)).ofLp a *
        star ((b i : EuclideanSpace ℂ (Fin P.dEB)).ofLp a) := rfl
    have horth := b.orthonormal
    rw [orthonormal_iff_ite] at horth
    have h1 := horth i j
    rw [hinner] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  have hJ_proj : (J * Jᴴ) * C.transpose = C.transpose := by
    -- Every column of `Cᵀ` lies in `W_B`, and `J * Jᴴ` is the orthogonal projection onto `W_B`!
    ext a c
    have hcol : C.transpose.toEuclideanLin (EuclideanSpace.single c 1) ∈ W_B := ⟨_, rfl⟩
    have hrepr := b.sum_repr ⟨_, hcol⟩
    have hval := congrArg (fun z : W_B ↦ (z : EuclideanSpace ℂ (Fin P.dEB)).ofLp a) hrepr
    have hcol_eq : (C.transpose.toEuclideanLin (EuclideanSpace.single c 1)).ofLp a =
        C.transpose a c := by
      simp [Matrix.toLpLin_apply]
    have hinner_eq : ∀ i : Fin r, (b.repr ⟨_, hcol⟩).ofLp i =
        ∑ x : Fin P.dEB, C.transpose x c * star ((b i : EuclideanSpace ℂ (Fin P.dEB)).ofLp x) := by
      intro i
      rw [b.repr_apply_apply]
      simp only [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [Matrix.toLpLin_apply]
    have hsum_ofLp : ∀ (s : Finset (Fin r)) (f : Fin r → EuclideanSpace ℂ (Fin P.dEB)),
        (∑ i ∈ s, f i).ofLp a = ∑ i ∈ s, (f i).ofLp a := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simp
      | cons x s hx ih => simp
    simp only [Submodule.coe_sum, Submodule.coe_smul, hcol_eq] at hval
    rw [hsum_ofLp] at hval
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hval
    rw [← hval]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, J, Matrix.of_apply]
    simp_rw [hinner_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  -- Define `V_eff := P.bobIso * (1 ⊗ₖ J)` (an isometry!) and `σ_prod x := densityConj (1 ⊗ₖ Jᴴ)
  -- (P.bobReceivedState x)`.
  let IJ : Matrix (Fin P.dM × Fin P.dEB) (Fin P.dM × Fin r) ℂ :=
    (1 : Matrix (Fin P.dM) (Fin P.dM) ℂ) ⊗ₖ J
  have hIJ_iso : IJᴴ * IJ = 1 := by
    rw [show IJᴴ = (1 : Matrix (Fin P.dM) (Fin P.dM) ℂ) ⊗ₖ Jᴴ by
      ext p q; by_cases h : p.1 = q.1 <;>
        simp [IJ, Matrix.conjTranspose_apply, Matrix.one_apply, h, eq_comm]]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hJ_iso, Matrix.one_kronecker_one]
  let Veff : Matrix (Fin P.dB1 × Fin m) (Fin P.dM × Fin r) ℂ := P.bobIso * IJ
  have hVeff_iso : Veffᴴ * Veff = 1 := by
    simp only [Veff, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P.bobIsoᴴ, P.bobIso_isometry, Matrix.one_mul, hIJ_iso]
  have hIJ_fix : ∀ x : S, densityConj IJ (densityConj IJᴴ (P.bobReceivedState x)) =
      P.bobReceivedState x := by
    intro x
    rw [← densityConj_mul]
    -- Show `((1 ⊗ J) * (1 ⊗ Jᴴ)) * (P.bobReceivedState x) = P.bobReceivedState x` (and similarly on
    -- the right).
    have hL : (IJ * IJᴴ) * P.bobReceivedState x = P.bobReceivedState x := by
      have hJJ : IJ * IJᴴ = (1 : Matrix (Fin P.dM) (Fin P.dM) ℂ) ⊗ₖ (J * Jᴴ) := by
        rw [show IJᴴ = (1 : Matrix (Fin P.dM) (Fin P.dM) ℂ) ⊗ₖ Jᴴ by
          ext p q; by_cases h : p.1 = q.1 <;>
            simp [IJ, Matrix.conjTranspose_apply, Matrix.one_apply, h, eq_comm]]
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      rw [hJJ]
      ext ⟨msg, b₁⟩ ⟨msg', b₂⟩
      -- Expand `P.bobReceivedState x` in terms of `U_x * C`.
      have hbob : ∀ p q : Fin P.dM × Fin P.dEB,
          P.bobReceivedState x p q =
            ∑ a₁ : Fin P.dA1, (P.aliceIso x * C) (a₁, p.1) p.2 *
              star ((P.aliceIso x * C) (a₁, q.1) q.2) := by
        intro p q
        rw [P.bobReceivedState_eq, P.stateAfterAlice_eq]
        simp only [partialTraceLeft_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.prodAssoc_symm_apply, densityConj_apply, pureState_apply,
          Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
        have h1 : ∀ c : Fin P.dEA, ∑ e : Fin P.dEB,
            (P.aliceIso x (a₁, p.1) c * if p.2 =
              e then (1 : ℂ) else 0) * P.sharedState.ofLp (c, e) =
            P.aliceIso x (a₁, p.1) c * C c p.2 := by
          intro c
          rw [Finset.sum_eq_single p.2]
          · simp [C, coefficients]
          · intro e _ he; simp [Ne.symm he]
          · intro hp2; exact absurd (Finset.mem_univ _) hp2
        have h2 : ∑ c : Fin P.dEA, ∑ e : Fin P.dEB,
            star (P.aliceIso x (a₁, q.1) c * if q.2 = e then (1 : ℂ) else 0) *
              star (P.sharedState.ofLp (c, e)) =
            star (∑ c : Fin P.dEA, P.aliceIso x (a₁, q.1) c * C c q.2) := by
          rw [star_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_eq_single q.2]
          · simp [C, coefficients, star_mul, mul_comm]
          · intro e _ he; simp [Ne.symm he]
          · intro hq2; exact absurd (Finset.mem_univ _) hq2
        rw [Finset.sum_mul]
        have hL_sum : ∑ c : Fin P.dEA, (∑ e : Fin P.dEB,
            (P.aliceIso x (a₁, p.1) c * if p.2 =
              e then (1 : ℂ) else 0) * P.sharedState.ofLp (c, e)) =
            ∑ c : Fin P.dEA, P.aliceIso x (a₁, p.1) c * C c p.2 :=
          Finset.sum_congr rfl fun c _ ↦ h1 c
        -- Rearrange the double sum in `densityConj_apply`
        simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
        have hRHS : (∑ i : Fin P.dEA, P.aliceIso x (a₁, p.1) i * C i p.2 *
              ∑ x_1 : Fin P.dEA, star (P.aliceIso x (a₁, q.1) x_1 * C x_1 q.2)) =
            ∑ x_1 : Fin P.dEA, ∑ x_3 : Fin P.dEA,
              (P.aliceIso x (a₁, p.1) x_3 * C x_3 p.2) *
                star (P.aliceIso x (a₁, q.1) x_1 * C x_1 q.2) :=
          (Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _).trans Finset.sum_comm
        rw [star_sum, hRHS]
        refine Finset.sum_congr rfl fun x_1 _ ↦ ?_
        rw [Finset.sum_eq_single q.2]
        · simp only [↓reduceIte]
          refine (Finset.sum_mul Finset.univ _ _).trans ?_
          refine Finset.sum_congr rfl fun x_3 _ ↦ ?_
          rw [Finset.sum_eq_single p.2]
          · simp only [↓reduceIte, C, coefficients, star_mul]; ring
          · intro i _ hi; simp [Ne.symm hi]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x_2 _ hx2
          simp [Ne.symm hx2]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single msg]
      · simp only [↓reduceIte, one_mul]
        simp_rw [hbob, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
        have hproj_mul : ∑ x_1 : Fin P.dEB,
            (J * Jᴴ) b₁ x_1 * (P.aliceIso x * C) (a₁, msg) x_1 =
            (P.aliceIso x * C) (a₁, msg) b₁ := by
          have h1 : ((J * Jᴴ) * (P.aliceIso x * C).transpose) b₁ (a₁, msg) =
              (P.aliceIso x * C).transpose b₁ (a₁, msg) := by
            rw [Matrix.transpose_mul, ← Matrix.mul_assoc, hJ_proj]
          simpa only [Matrix.mul_apply, Matrix.transpose_apply] using h1
        have hpull : ∑ x_1 : Fin P.dEB,
            (∑ x_3 : Fin r, J b₁ x_3 * Jᴴ x_3 x_1) *
              ((P.aliceIso x * C) (a₁, msg) x_1 * star ((P.aliceIso x * C) (a₁, msg') b₂)) =
            (∑ x_1 : Fin P.dEB, (J * Jᴴ) b₁ x_1 * (P.aliceIso x * C) (a₁, msg) x_1) *
              star ((P.aliceIso x * C) (a₁, msg') b₂) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x_1 _ ↦ ?_
          simp only [Matrix.mul_apply]; ring
        rw [hpull, hproj_mul]
      · intro msg'' _ hmsg''; simp [Ne.symm hmsg'']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hR : P.bobReceivedState x * (IJ * IJᴴ) = P.bobReceivedState x := by
      have h1 := congrArg Matrix.conjTranspose hL
      have hB_herm : (P.bobReceivedState x)ᴴ = P.bobReceivedState x :=
        (P.isDensityMatrix_bobReceivedState x).posSemidef.isHermitian.eq
      have hIJ_herm : (IJ * IJᴴ)ᴴ = IJ * IJᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simpa [Matrix.conjTranspose_mul, hB_herm, hIJ_herm] using h1
    rw [densityConj_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hL, hR]
  -- Reindex from `Fin P.dM × Fin r` to `Fin (P.dM * r)` via `finProdFinEquiv`.
  let eM : Fin P.dM × Fin r ≃ Fin (P.dM * r) := finProdFinEquiv
  let σ : S → Matrix (Fin (P.dM * r)) (Fin (P.dM * r)) ℂ := fun x ↦
    Matrix.reindex eM eM (densityConj IJᴴ (P.bobReceivedState x))
  let Veff' : Matrix (Fin P.dB1 × Fin m) (Fin (P.dM * r)) ℂ :=
    Matrix.reindex (Equiv.refl _) eM Veff
  have hVeff'_iso : Veff'ᴴ * Veff' = 1 := by
    ext a b
    simp only [Veff', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply]
    have := congrFun (congrFun hVeff_iso (eM.symm a)) (eM.symm b)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
  let Ψlin : Matrix (Fin (P.dM * r)) (Fin (P.dM * r)) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ :=
    { toFun := fun ω ↦ partialTraceLeft (densityConj Veff' ω)
      map_add' := fun X Y ↦ by
        ext a b
        simp [partialTraceLeft_apply, densityConj_apply, Matrix.mul_add, Matrix.add_mul,
          Finset.sum_add_distrib]
      map_smul' := fun c X ↦ by
        ext a b
        simp [partialTraceLeft_apply, densityConj_apply, Finset.mul_sum] }
  let Ψ : QuantumChannel (Fin (P.dM * r)) (Fin m) :=
    { toLinearMap := Ψlin
      completely_positive := fun n X hX ↦ by
        -- `(id_n ⊗ Ψ)(X) = partialTraceLeft (densityConj (I_n ⊗ Veff') X)` on `Fin n × (Fin dB1 ×
        -- Fin m)`.
        -- Direct PSD verification via quadratic form `star v ⬝ᵥ ... *ᵥ v`.
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun v ↦ ?_⟩
        · ext ⟨i, a⟩ ⟨j, b⟩
          simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Ψlin, LinearMap.coe_mk,
            AddHom.coe_mk, partialTraceLeft_apply, densityConj_apply, Matrix.mul_apply]
          rw [star_sum]
          refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
          have hL : (∑ x, star ((∑ x_1, Veff' (b₁, b) x_1 * X (j, x_1) (i, x)) *
                star (Veff' (b₁, a) x))) =
              ∑ x, ∑ x_1, Veff' (b₁, a) x * (X (i, x) (j, x_1) * star (Veff' (b₁, b) x_1)) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [star_mul, star_star, star_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x_1 _ ↦ ?_
            have hXh : star (X (j, x_1) (i, x)) = X (i, x) (j, x_1) := by
              have := hX.isHermitian.apply (i, x) (j, x_1)
              simpa [Matrix.conjTranspose_apply] using this
            rw [star_mul, hXh]
          rw [star_sum, hL, Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x_1 _ ↦ by ring
        · -- Express the quadratic form as `∑ b₁, star (w b₁) ⬝ᵥ X *ᵥ (w b₁) ≥ 0`.
          let w : Fin P.dB1 → (Fin n × Fin (P.dM * r)) → ℂ := fun b₁ p ↦
            ∑ a : Fin m, star (Veff' (b₁, a) p.2) * v (p.1, a)
          have hquad : star v ⬝ᵥ (Matrix.of fun (p q : Fin n × Fin m) ↦
              Ψlin (Matrix.of fun a b ↦ X (p.1, a) (q.1, b)) p.2 q.2) *ᵥ v =
              ∑ b₁ : Fin P.dB1, star (w b₁) ⬝ᵥ X *ᵥ (w b₁) := by
            simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Ψlin, LinearMap.coe_mk,
              AddHom.coe_mk, partialTraceLeft_apply, densityConj_apply, Matrix.mul_apply,
              Matrix.conjTranspose_apply, Fintype.sum_prod_type, w]
            -- Expand both sides and match sums.
            calc ∑ i : Fin n, ∑ a : Fin m, star (v (i, a)) *
                  ∑ j : Fin n, ∑ b : Fin m,
                    (∑ b₁ : Fin P.dB1, ∑ c₂ : Fin (P.dM * r),
                      (∑ c₁ : Fin (P.dM * r), Veff' (b₁, a) c₁ * X (i, c₁) (j, c₂)) *
                        star (Veff' (b₁, b) c₂)) * v (j, b)
                = ∑ b₁ : Fin P.dB1, ∑ i : Fin n, ∑ c₁ : Fin (P.dM * r),
                    (∑ a : Fin m, Veff' (b₁, a) c₁ * star (v (i, a))) *
                    ∑ j : Fin n, ∑ c₂ : Fin (P.dM * r),
                      X (i, c₁) (j, c₂) * ∑ b : Fin m, star (Veff' (b₁, b) c₂) * v (j, b) := by
                  have h1 : ∀ i : Fin n,
                      (∑ a : Fin m, star (v (i, a)) *
                        ∑ j : Fin n, ∑ b : Fin m,
                          (∑ b₁ : Fin P.dB1, ∑ c₂ : Fin (P.dM * r),
                            (∑ c₁ : Fin (P.dM * r), Veff' (b₁, a) c₁ * X (i, c₁) (j, c₂)) *
                              star (Veff' (b₁, b) c₂)) * v (j, b)) =
                      ∑ b₁ : Fin P.dB1, ∑ c₁ : Fin (P.dM * r),
                        (∑ a : Fin m, Veff' (b₁, a) c₁ * star (v (i, a))) *
                        ∑ j : Fin n, ∑ c₂ : Fin (P.dM * r),
                          X (i, c₁) (j, c₂) * ∑ b : Fin m, star (Veff' (b₁, b) c₂) * v (j, b) := by
                    intro i
                    have hL : (∑ a : Fin m, star (v (i, a)) *
                          ∑ j : Fin n, ∑ b : Fin m,
                            (∑ b₁ : Fin P.dB1, ∑ c₂ : Fin (P.dM * r),
                              (∑ c₁ : Fin (P.dM * r), Veff' (b₁, a) c₁ * X (i, c₁) (j, c₂)) *
                                star (Veff' (b₁, b) c₂)) * v (j, b)) =
                        ∑ a : Fin m, ∑ j : Fin n, ∑ b : Fin m, ∑ b₁ : Fin P.dB1,
                          ∑ c₂ : Fin (P.dM * r), ∑ c₁ : Fin (P.dM * r),
                            star (v (i, a)) * (Veff' (b₁, a) c₁ * X (i, c₁) (j, c₂) *
                              star (Veff' (b₁, b) c₂) * v (j, b)) := by
                      refine Finset.sum_congr rfl fun a _ ↦ ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun j _ ↦ ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun b _ ↦ ?_
                      rw [Finset.sum_mul, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
                      rw [Finset.sum_mul, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
                      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
                    have hR : (∑ b₁ : Fin P.dB1, ∑ c₁ : Fin (P.dM * r),
                          (∑ a : Fin m, Veff' (b₁, a) c₁ * star (v (i, a))) *
                          ∑ j : Fin n, ∑ c₂ : Fin (P.dM * r),
                            X (i, c₁) (j, c₂) *
                              ∑ b : Fin m, star (Veff' (b₁, b) c₂) * v (j, b)) =
                        ∑ b₁ : Fin P.dB1, ∑ c₁ : Fin (P.dM * r), ∑ a : Fin m,
                          ∑ j : Fin n, ∑ c₂ : Fin (P.dM * r), ∑ b : Fin m,
                            (Veff' (b₁, a) c₁ * star (v (i, a))) *
                              (X (i, c₁) (j, c₂) * (star (Veff' (b₁, b) c₂) * v (j, b))) := by
                      refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun c₁ _ ↦ ?_
                      rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl fun a _ ↦ ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun j _ ↦ ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
                      rw [Finset.mul_sum, Finset.mul_sum]
                    rw [hL, hR]
                    conv_lhs =>
                      arg 2; ext a; arg 2; ext j; arg 2; ext b; arg 2; ext b₁
                      rw [Finset.sum_comm]
                    conv_lhs =>
                      arg 2; ext a; arg 2; ext j; rw [Finset.sum_comm]
                    conv_lhs =>
                      arg 2; ext a; rw [Finset.sum_comm]
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
                    conv_lhs =>
                      arg 2; ext a; arg 2; ext j; rw [Finset.sum_comm]
                    conv_lhs =>
                      arg 2; ext a; rw [Finset.sum_comm]
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun a _ ↦
                      Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun c₂ _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
                  refine (Finset.sum_congr rfl fun i _ ↦ h1 i).trans ?_
                  exact Finset.sum_comm
              _ = ∑ b₁ : Fin P.dB1, ∑ i : Fin n, ∑ c₁ : Fin (P.dM * r),
                    star (∑ a : Fin m, star (Veff' (b₁, a) c₁) * v (i, a)) *
                    ∑ j : Fin n, ∑ c₂ : Fin (P.dM * r),
                      X (i, c₁) (j, c₂) * ∑ b : Fin m, star (Veff' (b₁, b) c₂) * v (j, b) := by
                  refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun i _ ↦
                    Finset.sum_congr rfl fun c₁ _ ↦ ?_
                  congr 1
                  rw [star_sum]
                  refine Finset.sum_congr rfl fun a _ ↦ by rw [star_mul, star_star, mul_comm]
          rw [hquad]
          exact Finset.sum_nonneg fun b₁ _ ↦
            (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX).2 (w b₁)
      trace_preserving := fun X ↦ by
        simp only [Ψlin, LinearMap.coe_mk, AddHom.coe_mk, trace_partialTraceLeft]
        rw [densityConj_apply, Matrix.trace_mul_cycle, hVeff'_iso, Matrix.one_mul] }
  refine ⟨σ, Ψ, ?_, ?_⟩
  · intro x
    have hB := P.isDensityMatrix_bobReceivedState x
    refine ⟨?_, ?_⟩
    · rw [show σ x = (IJᴴ * P.bobReceivedState x * IJᴴᴴ).submatrix eM.symm eM.symm by
        simp [σ, densityConj_apply, Matrix.reindex_apply]]
      exact (hB.posSemidef.mul_mul_conjTranspose_same IJᴴ).submatrix _
    · have htr_re : (σ x).trace = (densityConj IJᴴ (P.bobReceivedState x)).trace := by
        simp only [σ, Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
        exact Equiv.sum_comp eM.symm (fun p ↦ (densityConj IJᴴ (P.bobReceivedState x)) p p)
      rw [htr_re]
      have htr_iso : (densityConj IJ (densityConj IJᴴ (P.bobReceivedState x))).trace =
          (densityConj IJᴴ (P.bobReceivedState x)).trace := by
        rw [densityConj_apply, Matrix.trace_mul_cycle, hIJ_iso, Matrix.one_mul]
      rw [← htr_iso, hIJ_fix x, hB.trace_eq_one]
  · intro x
    rw [P.outputState_eq]
    change partialTraceLeft (densityConj Veff' (σ x)) =
      partialTraceLeft (densityConj P.bobIso (P.bobReceivedState x))
    have hconj : densityConj Veff' (σ x) =
      densityConj Veff (densityConj IJᴴ (P.bobReceivedState x)) := by
      ext p q
      rw [densityConj_apply, densityConj_apply]
      simp only [Veff', σ, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.refl_symm, Equiv.refl_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine (Equiv.sum_comp eM.symm (fun a ↦
        (∑ j, Veff p (eM.symm j) * (densityConj IJᴴ (P.bobReceivedState x)) (eM.symm j) a) *
          star (Veff q a))).trans ?_
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1
      exact Equiv.sum_comp eM.symm (fun b ↦
        Veff p b * (densityConj IJᴴ (P.bobReceivedState x)) b a)
    rw [hconj]
    simp only [Veff]
    rw [densityConj_mul, hIJ_fix x]

/-- Padding a quantum channel `Ψ₀ : L(ℂ^{dP}) → L(ℂ^m)` and family of density matrices `σ₀`
from dimension `dP` up to `d₀ ≥ dP` without changing the outputs `Ψ₁ (σ₁ x) = Ψ₀ (σ₀ x)`. -/
private lemma pad_channel_and_states {S : Type*} {dP d₀ m : ℕ} (hle : dP ≤ d₀)
    (σ₀ : S → Matrix (Fin dP) (Fin dP) ℂ) (Ψ₀ : QuantumChannel (Fin dP) (Fin m))
    (hσ₀ : ∀ x, IsDensityMatrix (σ₀ x))
    (ρ₀ : Matrix (Fin m) (Fin m) ℂ) (hρ₀ : IsDensityMatrix ρ₀) :
    ∃ (σ₁ : S → Matrix (Fin d₀) (Fin d₀) ℂ) (Ψ₁ : QuantumChannel (Fin d₀) (Fin m)),
      (∀ x, IsDensityMatrix (σ₁ x)) ∧ ∀ x, Ψ₁ (σ₁ x) = Ψ₀ (σ₀ x) := by
  let ι_emb : Fin dP → Fin d₀ := Fin.castLE hle
  let σ₁ : S → Matrix (Fin d₀) (Fin d₀) ℂ := fun x ↦
    Matrix.of fun a b ↦
      if ha : a.val < dP then
        if hb : b.val < dP then σ₀ x ⟨a.val, ha⟩ ⟨b.val, hb⟩ else 0
      else 0
  let projP : Matrix (Fin d₀) (Fin d₀) ℂ →ₗ[ℂ] Matrix (Fin dP) (Fin dP) ℂ :=
    { toFun := fun X ↦ Matrix.submatrix X ι_emb ι_emb
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let remTr : Matrix (Fin d₀) (Fin d₀) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X ↦ ∑ a : Fin d₀, if a.val < dP then 0 else X a a
      map_add' := fun X Y ↦ by
        simp only [Matrix.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
      map_smul' := fun c X ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp }
  let Ψ₁lin : Matrix (Fin d₀) (Fin d₀) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ :=
    Ψ₀.toLinearMap.comp projP + remTr.smulRight ρ₀
  let Ψ₁ : QuantumChannel (Fin d₀) (Fin m) :=
    { toLinearMap := Ψ₁lin
      completely_positive := fun r' X hX ↦ by
        have hcp1 : (Matrix.of fun (p q : Fin r' × Fin m) ↦
            Ψ₀.toLinearMap (projP (Matrix.of fun a b ↦ X (p.1, a) (q.1,
              b))) p.2 q.2).PosSemidef := by
          let Xsub : Matrix (Fin r' × Fin dP) (Fin r' × Fin dP) ℂ :=
            Matrix.submatrix X (fun p ↦ (p.1, ι_emb p.2)) (fun q ↦ (q.1, ι_emb q.2))
          exact Ψ₀.completely_positive r' Xsub (hX.submatrix _)
        have hcp2 : (Matrix.of fun (p q : Fin r' × Fin m) ↦
            (remTr (Matrix.of fun a b ↦ X (p.1, a) (q.1, b)) • ρ₀) p.2 q.2).PosSemidef := by
          have hM : (Matrix.of fun (i j : Fin r') ↦
              remTr (Matrix.of fun a b ↦ X (i, a) (j, b))).PosSemidef := by
            rw [Matrix.posSemidef_iff_dotProduct_mulVec]
            refine ⟨?_, fun v ↦ ?_⟩
            · ext i j
              simp only [Matrix.conjTranspose_apply, Matrix.of_apply, remTr, LinearMap.coe_mk,
                AddHom.coe_mk]
              rw [star_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              split_ifs
              · simp
              · have := hX.isHermitian.apply (i, a) (j, a)
                simpa [Matrix.conjTranspose_apply] using this
            · simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, remTr, LinearMap.coe_mk,
                AddHom.coe_mk, Pi.star_apply]
              have hsum : ∑ i : Fin r', star (v i) *
                  ∑ j : Fin r', (∑ a : Fin d₀, if a.val < dP then 0 else X (i, a) (j, a)) * v j =
                  ∑ a : Fin d₀, if a.val < dP then 0 else
                    star (fun p : Fin r' × Fin d₀ ↦ if p.2 = a then v p.1 else 0) ⬝ᵥ
                      X *ᵥ (fun p : Fin r' × Fin d₀ ↦ if p.2 = a then v p.1 else 0) := by
                have hpt : ∀ a : Fin d₀,
                    star (fun p : Fin r' × Fin d₀ ↦ if p.2 = a then v p.1 else 0) ⬝ᵥ
                      X *ᵥ (fun p : Fin r' × Fin d₀ ↦ if p.2 = a then v p.1 else 0) =
                    ∑ i : Fin r', star (v i) * ∑ j : Fin r', X (i, a) (j, a) * v j := by
                  intro a
                  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [Finset.sum_eq_single a]
                  · simp only [↓reduceIte]
                    congr 1
                    refine Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [Finset.sum_eq_single a]
                    · simp
                    · intro b _ hb; simp [hb]
                    · intro ha; exact absurd (Finset.mem_univ a) ha
                  · intro b _ hb; simp [hb]
                  · intro ha; exact absurd (Finset.mem_univ a) ha
                simp_rw [hpt]
                calc ∑ i : Fin r', star (v i) *
                      ∑ j : Fin r', (∑ a : Fin d₀, if a.val < dP then 0 else X (i, a) (j, a)) * v j
                    = ∑ i : Fin r', ∑ j : Fin r', ∑ a : Fin d₀,
                        if a.val < dP then 0 else star (v i) * (X (i, a) (j, a) * v j) := by
                      refine Finset.sum_congr rfl fun i _ ↦ ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun j _ ↦ ?_
                      rw [Finset.sum_mul, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
                  _ = ∑ a : Fin d₀, if a.val < dP then 0 else
                        ∑ i : Fin r', star (v i) * ∑ j : Fin r', X (i, a) (j, a) * v j := by
                      rw [Finset.sum_comm]
                      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun a _ ↦ ?_
                      split_ifs
                      · simp
                      · rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
              rw [hsum]
              refine Finset.sum_nonneg fun a _ ↦ ?_
              split_ifs
              · exact le_rfl
              · exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX).2 _
          have hkron := hM.kronecker hρ₀.posSemidef
          convert hkron using 1
          ext ⟨i, a⟩ ⟨j, b⟩
          simp [Matrix.kroneckerMap_apply]
        have hsum : (Matrix.of fun (p q : Fin r' × Fin m) ↦
            Ψ₁lin (Matrix.of fun a b ↦ X (p.1, a) (q.1, b)) p.2 q.2) =
            (Matrix.of fun (p q : Fin r' × Fin m) ↦
              Ψ₀.toLinearMap (projP (Matrix.of fun a b ↦ X (p.1, a) (q.1, b))) p.2 q.2) +
            (Matrix.of fun (p q : Fin r' × Fin m) ↦
              (remTr (Matrix.of fun a b ↦ X (p.1, a) (q.1, b)) • ρ₀) p.2 q.2) := by
          ext p q; simp [Ψ₁lin]
        rw [hsum]
        exact hcp1.add hcp2
      trace_preserving := fun X ↦ by
        have htr₀ : (Ψ₀.toLinearMap (projP X)).trace = (projP X).trace :=
          Ψ₀.trace_map (projP X)
        simp only [Ψ₁lin, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.smulRight_apply, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
          htr₀, hρ₀.trace_eq_one, mul_one]
        simp only [projP, remTr, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace,
          Matrix.diag_apply, ι_emb]
        have hsplit : ∑ a : Fin d₀, X a a =
            (∑ a : Fin d₀, if a.val < dP then X a a else 0) +
            (∑ a : Fin d₀, if a.val < dP then 0 else X a a) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
        rw [hsplit]
        congr 1
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_bij (fun (a : Fin dP) _ ↦ ⟨a.val, lt_of_lt_of_le a.isLt hle⟩)
          (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩)
          (fun (a₁ : Fin dP) _ (a₂ : Fin dP) _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun b hb ↦ ⟨⟨b.val, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl) }
  refine ⟨σ₁, Ψ₁, fun x ↦ ⟨?_, ?_⟩, fun x ↦ ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext a b
      simp only [σ₁, Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases ha : a.val < dP <;> by_cases hb : b.val < dP
      · simp only [ha, hb, ↓reduceDIte]
        have := (hσ₀ x).posSemidef.isHermitian.apply ⟨a.val, ha⟩ ⟨b.val, hb⟩
        simpa [Matrix.conjTranspose_apply] using this
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
    · let v₀ : Fin dP → ℂ := fun a ↦ v (ι_emb a)
      have hq_eq : star v ⬝ᵥ σ₁ x *ᵥ v = star v₀ ⬝ᵥ σ₀ x *ᵥ v₀ := by
        simp only [dotProduct, Matrix.mulVec, σ₁, Matrix.of_apply, v₀, ι_emb, Pi.star_apply]
        have h1 : ∀ a : Fin d₀,
            star (v a) * ∑ b : Fin d₀,
              (if ha : a.val < dP then
                if hb : b.val < dP then σ₀ x ⟨a.val, ha⟩ ⟨b.val, hb⟩ else 0
              else 0) * v b =
            if ha : a.val < dP then
              star (v a) * ∑ b : Fin dP, σ₀ x ⟨a.val, ha⟩ b * v (Fin.castLE hle b)
            else 0 := by
          intro a
          by_cases ha : a.val < dP
          · simp only [ha, ↓reduceDIte]
            congr 1
            have hpush : ∀ b : Fin d₀,
                (if hb : b.val < dP then σ₀ x ⟨a.val, ha⟩ ⟨b.val, hb⟩ else 0) * v b =
                if hb : b.val < dP then σ₀ x ⟨a.val, ha⟩ ⟨b.val, hb⟩ * v b else 0 :=
              fun b ↦ by split_ifs <;> simp
            simp_rw [hpush]
            rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
            symm
            refine Finset.sum_bij
              (fun b _ ↦ ⟨Fin.castLE hle b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩⟩)
              (fun b _ ↦ Finset.mem_attach _ _)
              (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun z ↦ z.1.val) h))
              (fun ⟨b, hb⟩ _ ↦ ⟨⟨b.val, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _,
                by ext; rfl⟩)
              (fun _ _ ↦ rfl)
          · simp [ha]
        refine (Finset.sum_congr rfl fun a _ ↦ h1 a).trans ?_
        rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
        symm
        refine Finset.sum_bij
          (fun a _ ↦ ⟨Fin.castLE hle a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩⟩)
          (fun a _ ↦ Finset.mem_attach _ _)
          (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun z ↦ z.1.val) h))
          (fun ⟨a, ha⟩ _ ↦ ⟨⟨a.val, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, by ext; rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hq_eq]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hσ₀ x).posSemidef).2 v₀
  · simp only [σ₁, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
    have htr : ∑ a : Fin d₀, (if ha : a.val < dP then σ₀ x ⟨a.val, ha⟩ ⟨a.val, ha⟩ else 0) =
        (σ₀ x).trace := by
      rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
      symm
      refine Finset.sum_bij
        (fun a _ ↦ ⟨Fin.castLE hle a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩⟩)
        (fun a _ ↦ Finset.mem_attach _ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun z ↦ z.1.val) h))
        (fun ⟨a, ha⟩ _ ↦ ⟨⟨a.val, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, by ext; rfl⟩)
        (fun _ _ ↦ rfl)
    have hsimp : (∑ a : Fin d₀,
        if ha : a.val < dP then
          if hb : a.val < dP then σ₀ x ⟨a.val, ha⟩ ⟨a.val, hb⟩ else 0
        else 0) =
      ∑ a : Fin d₀, if ha : a.val < dP then σ₀ x ⟨a.val, ha⟩ ⟨a.val, ha⟩ else 0 :=
      Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> rfl
    rw [hsimp, htr, (hσ₀ x).trace_eq_one]
  · change Ψ₀ (projP (σ₁ x)) + remTr (σ₁ x) • ρ₀ = Ψ₀ (σ₀ x)
    have hp : projP (σ₁ x) = σ₀ x := by
      change (σ₁ x).submatrix ι_emb ι_emb = σ₀ x
      ext a b
      simp [σ₁, ι_emb, a.isLt, b.isLt]
    have hr0 : remTr (σ₁ x) = 0 := by
      change ∑ a : Fin d₀, (if a.val < dP then 0 else σ₁ x a a) = 0
      exact Finset.sum_eq_zero fun a _ ↦ by by_cases ha : a.val < dP <;> simp [σ₁, ha]
    rw [hp, hr0, zero_smul, add_zero]

/-- **Corollary 3.5**:
There exist universal positive constants `c₁, c₂, c₃ > 0` such that for every `ε ∈ (0, 1)` and
positive integers `k, m, n` with `k ∣ m`, `k ∣ n`, `k ≥ 6 / (1 - ε)`,
`m ≥ c₁ * ln k / (1 - ε)^2`, and `n ≥ c₃ * k * m^3 * ln (16 * √m / ε) / (1 - ε)^2`, there exists
an ensemble `E : JrsEnsemble k m n` such that every one-way protocol `P` compressing `E` with
average error at most `ε / 2` satisfies:
1. Eq. (3.6): `P.commCost + P.entCost ≥ log₂ m - 2 * log₂(1 / (1 - ε)) - log₂(ln(16 / (1 - ε)))`
   `- c₂`;
2. Without shared entanglement (`P.IsUnassisted`), `P.commCost` satisfies the same lower bound. -/
theorem cor_3_5_entanglement_cost :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ {ε : ℝ} {k m n : ℕ},
        0 < ε → ε < 1 →
        0 < k → 0 < m → 0 < n →
        k ∣ m → k ∣ n →
        (k : ℝ) ≥ 6 / (1 - ε) →
        (m : ℝ) ≥ c₁ * Real.log (k : ℝ) / (1 - ε) ^ 2 →
        (n : ℝ) ≥ c₃ / (1 - ε) ^ 2 * (k : ℝ) * (m : ℝ) ^ 3 *
          Real.log (16 * Real.sqrt (m : ℝ) / ε) →
        ∃ E : JrsEnsemble k m n,
          ∀ P : OneWayProtocol (Fin (n / k) × Fin k) m,
            P.avgError E.uniformPMF (fun p ↦ E.state p.1 p.2) ≤ ε / 2 →
            (P.commCost + P.entCost ≥
              Real.logb 2 (m : ℝ) - 2 * Real.logb 2 (1 / (1 - ε)) -
                Real.logb 2 (Real.log (16 / (1 - ε))) - c₂) ∧
            (P.IsUnassisted →
              P.commCost ≥
                Real.logb 2 (m : ℝ) - 2 * Real.logb 2 (1 / (1 - ε)) -
                  Real.logb 2 (Real.log (16 / (1 - ε))) - c₂) := by
  refine ⟨(24 * 768 + 1 : ℝ), Real.logb 2 (16 * 768), (6 * 2 * 8 * 768 + 1 : ℝ),
    by norm_num, ?_, by norm_num, ?_⟩
  · apply Real.logb_pos (by norm_num); norm_num
  · intro ε k m n hε0 hε1 hk hm hn hkm hkn hk_lb hm_lb hn_lb
    have h1ε_pos : 0 < 1 - ε := by linarith
    have h1ε_lt1 : 1 - ε < 1 := by linarith
    let γ : ℝ := (1 - ε) ^ 2 / (8 * 768)
    have hγ_pos : 0 < γ := by positivity
    have hlog16_pos : 0 < Real.log (16 / (1 - ε)) := by
      apply Real.log_pos; rw [one_lt_div h1ε_pos]; linarith
    -- Check `k > 6 > 2 * e` and `m ≥ 4`.
    have hk_gt6 : (6 : ℝ) < (k : ℝ) := by
      have h1 : (6 : ℝ) < 6 / (1 - ε) := by
        rw [lt_div_iff₀ h1ε_pos]; nlinarith
      linarith
    have hk_gt2e : Real.exp 1 / (1 - (1 / 2 : ℝ)) < (k : ℝ) := by
      have he : Real.exp 1 < 3 := by
        have := Real.exp_one_lt_d9; linarith
      have : Real.exp 1 / (1 - (1 / 2 : ℝ)) = 2 * Real.exp 1 := by ring
      linarith
    have hlog_k_gt1 : 1 < Real.log (k : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hm_lb2 : (m : ℝ) > (3 / γ) * Real.log (k : ℝ) := by
      have h1 : (24 * 768 : ℝ) * (Real.log (k : ℝ) / (1 - ε) ^ 2) = (3 / γ) * Real.log (k : ℝ) := by
        simp only [γ]; field_simp [h1ε_pos.ne']; ring
      have hpos : 0 < Real.log (k : ℝ) / (1 - ε) ^ 2 := by positivity
      have h2 : (24 * 768 : ℝ) * (Real.log (k : ℝ) / (1 - ε) ^ 2) <
          (24 * 768 + 1 : ℝ) * (Real.log (k : ℝ) / (1 - ε) ^ 2) := by linarith
      have h3 : (24 * 768 + 1 : ℝ) * Real.log (k : ℝ) / (1 - ε) ^ 2 =
          (24 * 768 + 1 : ℝ) * (Real.log (k : ℝ) / (1 - ε) ^ 2) := by ring
      linarith
    have hm_lb1 : (m : ℝ) > (3 / γ) * Real.log (Real.exp 1 / (1 - (1 / 2 : ℝ))) := by
      have hlog_lt : Real.log (Real.exp 1 / (1 - (1 / 2 : ℝ))) < Real.log (k : ℝ) :=
        Real.log_lt_log (by positivity) hk_gt2e
      have : 0 < 3 / γ := by positivity
      nlinarith
    have hm_ge4 : 4 ≤ m := by
      have h3γ : (3 / γ) > 18432 := by
        have h1 : (1 - ε) ^ 2 < 1 := by nlinarith
        simp only [γ]
        rw [gt_iff_lt, lt_div_iff₀ (by positivity)]
        nlinarith
      have : (4 : ℝ) < (m : ℝ) := by nlinarith
      exact_mod_cast le_of_lt this
    -- Threshold `x₀ := γ * (m - 2) / ln(16 / (1 - ε))`; choose `d₀ := ⌈x₀⌉₊ - 1`.
    let x₀ : ℝ := γ * ((m : ℝ) - 2) / Real.log (16 / (1 - ε))
    have hx₀_pos : 0 < x₀ := by
      have hm2 : 0 < (m : ℝ) - 2 := by
        have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
        linarith
      positivity
    let d₀ : ℕ := Nat.ceil x₀ - 1
    have hce_pos : 1 ≤ Nat.ceil x₀ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx₀_pos).ne'
    -- Helper proving Eq. (3.6) from `x₀ ≤ d_P`.
    have hbound_of_ge : ∀ P : OneWayProtocol (Fin (n / k) × Fin k) m,
        x₀ ≤ ((P.dM * P.schmidtRank : ℕ) : ℝ) →
        P.commCost + P.entCost ≥
          Real.logb 2 (m : ℝ) - 2 * Real.logb 2 (1 / (1 - ε)) -
            Real.logb 2 (Real.log (16 / (1 - ε))) - Real.logb 2 (16 * 768) := by
      intro P hdP_ge
      have hdm_pos : (0 : ℝ) < (P.dM : ℝ) := Nat.cast_pos.mpr P.dM_pos
      have hr_pos : (0 : ℝ) < (P.schmidtRank : ℝ) := Nat.cast_pos.mpr P.schmidtRank_pos
      have hsum_log : P.commCost + P.entCost =
          Real.logb 2 ((P.dM * P.schmidtRank : ℕ) : ℝ) := by
        rw [P.commCost_eq, P.entCost_eq, Nat.cast_mul]
        exact (Real.logb_mul hdm_pos.ne' hr_pos.ne').symm
      rw [hsum_log]
      have hm2_ge : (m : ℝ) / 2 ≤ (m : ℝ) - 2 := by
        have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
        linarith
      have hlower : (m : ℝ) * (1 - ε) ^ 2 / (16 * 768 * Real.log (16 / (1 - ε))) ≤
          ((P.dM * P.schmidtRank : ℕ) : ℝ) := by
        refine le_trans ?_ hdP_ge
        simp only [x₀, γ]
        have hcalc : (m : ℝ) * (1 - ε) ^ 2 / (16 * 768 * Real.log (16 / (1 - ε))) =
            ((1 - ε) ^ 2 / (8 * 768)) * ((m : ℝ) / 2) / Real.log (16 / (1 - ε)) := by
          field_simp [hlog16_pos.ne']; ring
        rw [hcalc]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hm2_ge (by positivity)) (le_of_lt hlog16_pos)
      have hlog_mono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (by positivity : 0 < (m : ℝ) * (1 - ε) ^ 2 / (16 * 768 * Real.log (16 / (1 - ε)))) hlower
      have hm_pos' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hlog_expand :
          Real.logb 2 ((m : ℝ) * (1 - ε) ^ 2 / (16 * 768 * Real.log (16 / (1 - ε)))) =
          Real.logb 2 (m : ℝ) - 2 * Real.logb 2 (1 / (1 - ε)) -
            Real.logb 2 (Real.log (16 / (1 - ε))) - Real.logb 2 (16 * 768) := by
        rw [Real.logb_div (by positivity) (by positivity),
          Real.logb_mul hm_pos'.ne' (by positivity),
          Real.logb_mul (by norm_num) hlog16_pos.ne',
          Real.logb_pow, one_div, Real.logb_inv]
        ring
      linarith
    -- Case A: `d₀ = 0`, i.e., `x₀ ≤ 1`. Every protocol satisfies `d_P ≥ 1 ≥ x₀`!
    by_cases hd₀ : d₀ = 0
    · have hx₀_le1 : x₀ ≤ 1 := by
        have hle1 : Nat.ceil x₀ ≤ 1 := by omega
        exact (Nat.le_ceil x₀).trans (by exact_mod_cast hle1)
      let E₀ : JrsEnsemble k m n :=
        { k_pos := hk, m_pos := hm, n_pos := hn, k_dvd_m := hkm, k_dvd_n := hkn,
          basisUnitary := fun _ ↦ 1 }
      refine ⟨E₀, fun P _ ↦ ?_⟩
      have hdP1 : (1 : ℝ) ≤ ((P.dM * P.schmidtRank : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos P.dM_pos P.schmidtRank_pos
      have hb := hbound_of_ge P (hx₀_le1.trans hdP1)
      refine ⟨hb, fun hun ↦ ?_⟩
      rwa [P.entCost_eq_zero_of_isUnassisted hun, add_zero] at hb
    -- Case B: `d₀ ≥ 1`. Invoke `thm_3_3_compression` ONCE with `d := d₀`, `β = 1/2`, `ν = ε/2`.
    · have hd₀_pos : 0 < d₀ := Nat.pos_of_ne_zero hd₀
      have hd₀_lt_x₀ : (d₀ : ℝ) < x₀ := by
        have hcl := Nat.ceil_lt_add_one (le_of_lt hx₀_pos)
        have hcast : (d₀ : ℝ) = (Nat.ceil x₀ : ℝ) - 1 := by
          rw [Nat.cast_sub hce_pos, Nat.cast_one]
        rw [hcast]; linarith
      have hd₀_lt_m : d₀ < m := by
        have hlog16 : 1 < Real.log (16 / (1 - ε)) := by
          have : Real.exp 1 < 16 / (1 - ε) := by
            have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
            have h16 : (16 : ℝ) < 16 / (1 - ε) := by
              rw [lt_div_iff₀ h1ε_pos]; nlinarith
            linarith
          have h := Real.log_lt_log (Real.exp_pos 1) this
          rwa [Real.log_exp] at h
        have hγ_lt1 : γ < 1 := by
          have : (1 - ε) ^ 2 < 1 := by nlinarith
          simp only [γ]; linarith
        have hx₀_lt_m : x₀ < (m : ℝ) := by
          have hm2 : 0 < (m : ℝ) - 2 := by
            have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
            linarith
          have h1 : γ * ((m : ℝ) - 2) < 1 * (m : ℝ) := by nlinarith
          rw [one_mul] at h1
          have h2 : x₀ < γ * ((m : ℝ) - 2) :=
            div_lt_self (mul_pos hγ_pos hm2) hlog16
          linarith
        exact_mod_cast (hd₀_lt_x₀.trans hx₀_lt_m)
      have hm_lb3 : (m : ℝ) > 2 + (d₀ : ℝ) / γ * Real.log (16 / (1 - ε / 2 - ε / 2)) := by
        have h1 : 1 - ε / 2 - ε / 2 = 1 - ε := by ring
        rw [h1]
        have hmul := mul_lt_mul_of_pos_right hd₀_lt_x₀ hlog16_pos
        have hdiv : x₀ * Real.log (16 / (1 - ε)) = γ * ((m : ℝ) - 2) := by
          simp only [x₀]; field_simp [hlog16_pos.ne']
        rw [hdiv] at hmul
        have h2 := mul_lt_mul_of_pos_left hmul (show 0 < 1 / γ by positivity)
        have hL : 1 / γ * ((d₀ : ℝ) * Real.log (16 / (1 - ε))) =
            (d₀ : ℝ) / γ * Real.log (16 / (1 - ε)) := by ring
        have hR : 1 / γ * (γ * ((m : ℝ) - 2)) = (m : ℝ) - 2 := by field_simp [hγ_pos.ne']
        linarith
      have hn_lb' : (n : ℝ) > (6 * (k : ℝ) * (d₀ : ℝ) ^ 2 * (m : ℝ)) /
          (γ * (1 - (1 / 2 : ℝ))) * Real.log (8 * Real.sqrt (d₀ : ℝ) / (ε / 2)) := by
        have hd₀_real : (d₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_of_lt hd₀_lt_m
        have hlog_le : Real.log (8 * Real.sqrt (d₀ : ℝ) / (ε / 2)) ≤
            Real.log (16 * Real.sqrt (m : ℝ) / ε) := by
          apply Real.log_le_log (by positivity)
          have h1 : 8 * Real.sqrt (d₀ : ℝ) / (ε / 2) = 16 * Real.sqrt (d₀ : ℝ) / ε := by ring
          rw [h1]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd₀_real) (by norm_num)) (le_of_lt hε0)
        have hlog_pos : 0 < Real.log (16 * Real.sqrt (m : ℝ) / ε) := by
          apply Real.log_pos
          rw [one_lt_div hε0]
          have hsm : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
            have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            simpa using Real.sqrt_le_sqrt this
          linarith
        have hcoeff : (6 * (k : ℝ) * (d₀ : ℝ) ^ 2 * (m : ℝ)) / (γ * (1 - (1 / 2 : ℝ))) ≤
            (6 * 2 * 8 * 768 : ℝ) / (1 - ε) ^ 2 * (k : ℝ) * (m : ℝ) ^ 3 := by
          have hd2 : (d₀ : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hd₀_real 2
          have heq : (6 * (k : ℝ) * (m : ℝ) ^ 2 * (m : ℝ)) / (γ * (1 - (1 / 2 : ℝ))) =
              (6 * 2 * 8 * 768 : ℝ) / (1 - ε) ^ 2 * (k : ℝ) * (m : ℝ) ^ 3 := by
            simp only [γ]; field_simp [h1ε_pos.ne']; ring
          rw [← heq]
          apply div_le_div_of_nonneg_right _ (by positivity)
          have hkm_nn : 0 ≤ 6 * (k : ℝ) * (m : ℝ) := by positivity
          nlinarith
        have hlog_nn : 0 ≤ Real.log (8 * Real.sqrt (d₀ : ℝ) / (ε / 2)) := by
          apply Real.log_nonneg
          rw [one_le_div (by positivity)]
          have hsd : (1 : ℝ) ≤ Real.sqrt (d₀ : ℝ) := by
            have : (1 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd₀_pos
            simpa using Real.sqrt_le_sqrt this
          linarith
        have h1 : (6 * (k : ℝ) * (d₀ : ℝ) ^ 2 * (m : ℝ)) / (γ * (1 - (1 / 2 : ℝ))) *
            Real.log (8 * Real.sqrt (d₀ : ℝ) / (ε / 2)) ≤
            (6 * 2 * 8 * 768 : ℝ) / (1 - ε) ^ 2 * (k : ℝ) * (m : ℝ) ^ 3 *
              Real.log (16 * Real.sqrt (m : ℝ) / ε) :=
          mul_le_mul hcoeff hlog_le hlog_nn (by positivity)
        have h2 : (6 * 2 * 8 * 768 : ℝ) / (1 - ε) ^ 2 * (k : ℝ) * (m : ℝ) ^ 3 *
            Real.log (16 * Real.sqrt (m : ℝ) / ε) <
            (6 * 2 * 8 * 768 + 1 : ℝ) / (1 - ε) ^ 2 * (k : ℝ) * (m : ℝ) ^ 3 *
              Real.log (16 * Real.sqrt (m : ℝ) / ε) := by
          have hpos : 0 < (k : ℝ) * (m : ℝ) ^ 3 * Real.log (16 * Real.sqrt (m : ℝ) / ε) /
              (1 - ε) ^ 2 := by positivity
          have hL : (6 * 2 * 8 * 768 : ℝ) / (1 - ε) ^ 2 * (k : ℝ) * (m : ℝ) ^ 3 *
              Real.log (16 * Real.sqrt (m : ℝ) / ε) =
              (6 * 2 * 8 * 768 : ℝ) * ((k : ℝ) * (m : ℝ) ^ 3 *
                Real.log (16 * Real.sqrt (m : ℝ) / ε) / (1 - ε) ^ 2) := by ring
          have hR : (6 * 2 * 8 * 768 + 1 : ℝ) / (1 - ε) ^ 2 * (k : ℝ) * (m : ℝ) ^ 3 *
              Real.log (16 * Real.sqrt (m : ℝ) / ε) =
              (6 * 2 * 8 * 768 + 1 : ℝ) * ((k : ℝ) * (m : ℝ) ^ 3 *
                Real.log (16 * Real.sqrt (m : ℝ) / ε) / (1 - ε) ^ 2) := by ring
          linarith
        linarith
      have hν_lt : ε / 2 < 1 - ε / 2 := by linarith
      have hk_lb' : (k : ℝ) ≥ 4 / (1 - ε / 2 - ε / 2) := by
        have h1 : 1 - ε / 2 - ε / 2 = 1 - ε := by ring
        rw [h1]
        have : 4 / (1 - ε) ≤ 6 / (1 - ε) :=
          div_le_div_of_nonneg_right (by norm_num) (le_of_lt h1ε_pos)
        linarith
      have hγ_eq : (1 - ε / 2 - ε / 2) ^ 2 / (8 * 768) = γ := by
        simp only [γ]; ring
      obtain ⟨E, hE⟩ := thm_3_3_compression (β := 1 / 2) (ε := ε) (ν := ε / 2)
        (by norm_num) (by norm_num) hε0 (by linarith) (by linarith) hν_lt
        hk hm hn hd₀_pos hkm hkn hk_lb'
        (by rwa [hγ_eq]) (by rwa [hγ_eq]) (by rwa [hγ_eq]) (by rwa [hγ_eq])
      refine ⟨E, fun P hP_err ↦ ?_⟩
      -- Show `d_P = P.dM * P.schmidtRank > d₀`, hence `d_P ≥ Nat.ceil x₀ ≥ x₀`!
      have hdP_gt : d₀ < P.dM * P.schmidtRank := by
        by_contra hle
        push Not at hle
        obtain ⟨σ₀, Ψ₀, hσ₀_dm, hΨ₀_eq⟩ := P.exists_channel_of_schmidtRank
        let ρ₀ : Matrix (Fin m) (Fin m) ℂ :=
          E.state ⟨0, Nat.div_pos (Nat.le_of_dvd hn hkn) hk⟩ ⟨0, hk⟩
        obtain ⟨σ₁', Ψ₁, hσ₁'_dm, hΨ₁'_eq⟩ :=
          pad_channel_and_states hle σ₀ Ψ₀ hσ₀_dm ρ₀ (E.isDensityMatrix_state _ _)
        have hcount_gt := hE (fun i j ↦ σ₁' (i, j)) (fun i j ↦ hσ₁'_dm (i, j)) Ψ₁
        have hΨ₁_eq : ∀ p : Fin (n / k) × Fin k, Ψ₁ (σ₁' p) = P.outputState p := fun p ↦
          (hΨ₁'_eq p).trans (hΨ₀_eq p)
        simp_rw [hΨ₁_eq] at hcount_gt
        -- Markov's inequality contradicts `P.avgError ≤ ε / 2`!
        let S_bad := Finset.univ.filter fun p : Fin (n / k) × Fin k ↦
          ε < (E.state p.1 p.2 - P.outputState p).traceNorm
        have hcard_n : Fintype.card (Fin (n / k) × Fin k) = n := by
          rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.div_mul_cancel hkn]
        have hunif : ∀ p : Fin (n / k) × Fin k, (E.uniformPMF p).toReal = 1 / (n : ℝ) :=
          E.uniformPMF_toReal
        have hmarkov : (S_bad.card : ℝ) * (ε / (n : ℝ)) ≤
            P.avgError E.uniformPMF (fun p ↦ E.state p.1 p.2) := by
          rw [P.avgError_eq]
          simp_rw [hunif]
          calc (S_bad.card : ℝ) * (ε / (n : ℝ))
              = ∑ _p ∈ S_bad, (1 / (n : ℝ)) * ε := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ ∑ p ∈ S_bad, (1 / (n : ℝ)) * (E.state p.1 p.2 - P.outputState p).traceNorm := by
                refine Finset.sum_le_sum fun p hp ↦ ?_
                have hgt : ε < (E.state p.1 p.2 - P.outputState p).traceNorm :=
                  (Finset.mem_filter.mp hp).2
                exact mul_le_mul_of_nonneg_left (le_of_lt hgt) (by positivity)
            _ ≤ ∑ p : Fin (n / k) × Fin k, (1 / (n : ℝ)) *
                  (E.state p.1 p.2 - P.outputState p).traceNorm :=
                Finset.sum_le_univ_sum_of_nonneg fun p ↦
                  mul_nonneg (by positivity) (Matrix.traceNorm_nonneg _)
        have hstrict : (1 / 2 : ℝ) * (n : ℝ) * (ε / (n : ℝ)) < (S_bad.card : ℝ) * (ε / (n : ℝ)) :=
          mul_lt_mul_of_pos_right hcount_gt (by positivity)
        have hhalf : (1 / 2 : ℝ) * (n : ℝ) * (ε / (n : ℝ)) = ε / 2 := by
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          field_simp [hn_ne]
        linarith
      have hx₀_le_dP : x₀ ≤ ((P.dM * P.schmidtRank : ℕ) : ℝ) := by
        have hge : Nat.ceil x₀ ≤ P.dM * P.schmidtRank := by omega
        exact (Nat.le_ceil x₀).trans (by exact_mod_cast hge)
      have hb := hbound_of_ge P hx₀_le_dP
      refine ⟨hb, fun hun ↦ ?_⟩
      rwa [P.entCost_eq_zero_of_isUnassisted hun, add_zero] at hb

end Papers.arxiv_1905_02110

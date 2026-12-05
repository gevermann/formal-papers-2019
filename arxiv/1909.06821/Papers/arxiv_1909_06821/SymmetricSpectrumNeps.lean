module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzaneh Ramezani, "Some non-sign-symmetric
   signed graphs with symmetric spectrum", arXiv:1909.06821, https://arxiv.org/abs/1909.06821v1.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Farzaneh Ramezani,
"Some non-sign-symmetric signed graphs with symmetric spectrum", arXiv:1909.06821 (v1),
https://arxiv.org/abs/1909.06821v1. Original paper copyright (c) 2019 Farzaneh Ramezani,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedGraph.NepsProduct
public import PaperLib.Combinatorics.SignedGraph.Simple
public import PaperLib.Combinatorics.SignedGraph.Spectrum
public import Papers.arxiv_1909_06821.CospectralGraphs

/-!
# Symmetric Spectrum Constructions via Signed Disjoint Unions and NEPS

Formalization of the octagon-based complete signed graph $SK_8$, the disjoint-union spectral
symmetry construction (together with its disconnected counterexample and sharp connected repair),
and the non-complete extended $p$-sum (NEPS) spectral symmetry criterion in Farzaneh Ramezani,
*Some non-sign-symmetric signed graphs with symmetric spectrum*, `arXiv:1909.06821v1`
(`main.tex`), proved under standard Lean axioms.

## Main declarations

- **Complete signed graph `sk8` on `Fin 8`**: `sk8NegEdges`, `sk8`, `ground_sk8`, `edgeSign_sk8`,
  `charpolyRing_sk8_int`, `charpoly_sk8`, `sk8_hasSymmetricSpectrum`, `not_isSignSymmetric_sk8`.
- **Disjoint-union spectral symmetry, counterexample, and connected repair**:
  `hasSymmetricSpectrum_toAllPos_sum_toAllNeg`, `isSignSymmetric_disconnCospGraph_sum`,
  `disconnCospGraph_erratum_counterexample`, `not_isSignSymmetric_toAllPos_sum_toAllNeg`,
  `connCospGraph_sum_witness`.
- **NEPS eigenvalue formula and sufficient condition for symmetric spectrum**:
  `spectrumMultiset_neps_fin`, `neps_eigenvalues_fin`, `IsSymmetricSignedList`,
  `symmetricPartner`, `symmetricPartner_spec`, `symmetricPartner_unique`,
  `symmetricPartner_involutive`, `IsCompatibleNepsBase`, `isCompatibleNepsBase_iff_comp_mem`,
  `nepsPolynomial`, `IsOddNepsPolynomial`, `zero_notMem_of_isOddNepsPolynomial`,
  `hasSymmetricSpectrum_neps`.
- **Cartesian product NEPS specialization for cospectral simple graphs**:
  `cartesianNepsBase`, `cartesianNepsBoxSignedIso`, `isOddNepsPolynomial_cartesianNepsBase`,
  `isSymmetricSignedList_finTwoFamily_toAllPos_toAllNeg`,
  `isCompatibleNepsBase_cartesianNepsBase`, `hasSymmetricSpectrum_neps_toAllPos_toAllNeg`,
  `hasSymmetricSpectrum_boxProd_toAllPos_toAllNeg`, `hasSymmetricSpectrum_neps_connCospGraph`,
  `not_isSignSymmetric_boxProd_connCospGraph`, `not_isSignSymmetric_neps_connCospGraph`.

## Source correspondence

`main.tex` (`arXiv:1909.06821v1`):
- Section 1, Figure 1 (, `main.tex` lines 143–171): `sk8NegEdges`, `sk8`,
  `charpolyRing_sk8_int`, `charpoly_sk8`, `sk8_hasSymmetricSpectrum`, `not_isSignSymmetric_sk8`.
- Section 2.1, Theorem 1 (, `main.tex` lines 205–207): `spectrumMultiset_neps_fin`,
  `neps_eigenvalues_fin`.
- Section 3 introductory disjoint-union construction (`main.tex` line 259):
  `hasSymmetricSpectrum_toAllPos_sum_toAllNeg`, `isSignSymmetric_disconnCospGraph_sum`,
  `disconnCospGraph_erratum_counterexample`, `not_isSignSymmetric_toAllPos_sum_toAllNeg`,
  `connCospGraph_sum_witness`.
- Section 3.1 definitions and Theorem (`main.tex` lines 262–280): `IsSymmetricSignedList`,
  `symmetricPartner`, `IsCompatibleNepsBase`, `nepsPolynomial`, `IsOddNepsPolynomial`,
  `hasSymmetricSpectrum_neps`.
- Section 3.1 Cartesian product Example (`main.tex` lines 284–285): `cartesianNepsBase`,
  `cartesianNepsBoxSignedIso`, `isOddNepsPolynomial_cartesianNepsBase`,
  `isSymmetricSignedList_finTwoFamily_toAllPos_toAllNeg`,
  `isCompatibleNepsBase_cartesianNepsBase`, `hasSymmetricSpectrum_neps_toAllPos_toAllNeg`,
  `hasSymmetricSpectrum_boxProd_toAllPos_toAllNeg`, `hasSymmetricSpectrum_neps_connCospGraph`,
  `not_isSignSymmetric_boxProd_connCospGraph`, `not_isSignSymmetric_neps_connCospGraph`.

## Formalization Notes

In Section 3 (`main.tex` line 259), the introductory paragraph states that for any two
non-isomorphic, non-bipartite, cospectral graphs $\Gamma_1$ and $\Gamma_2$, the disjoint union
$\Gamma_1^+ \cup \Gamma_2^-$ is not sign-symmetric. Without connectedness, this can fail when
$\Gamma_1$ and $\Gamma_2$ share an isomorphic non-bipartite component and differ only on
cospectral bipartite components: `disconnCospGraph_erratum_counterexample` proves that
`disconnCospGraph1` ($K_3 \oplus K_{1,4}$) and `disconnCospGraph2` ($K_3 \oplus (C_4 \oplus K_1)$)
are non-isomorphic, non-bipartite, and cospectral, yet
`disconnCospGraph1.toAllPos.sum disconnCospGraph2.toAllNeg` is sign-symmetric. Assuming
$\Gamma_1$ is connected (`not_isSignSymmetric_toAllPos_sum_toAllNeg`, instantiated on
`connCospGraph1` and `connCospGraph2` in `connCospGraph_sum_witness`) restores the claim.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_1909_06821

open SimpleGraph SimpleGraph.SignedGraph

universe u

/-! ### 1. Complete Signed Graph `sk8` on Eight Vertices -/

/-- The nine negative edges of the signed complete graph `sk8` on `Fin 8`, indexed `0..7`
corresponding to octagon vertices $p_1, \dots, p_8$. -/
@[expose] def sk8NegEdges : Finset (Sym2 (Fin 8)) :=
  {s(2, 3), s(2, 4), s(3, 4), s(3, 5), s(3, 6), s(4, 6), s(4, 7), s(5, 6), s(6, 7)}
theorem sk8NegEdges_def : sk8NegEdges =
    {s(2, 3), s(2, 4), s(3, 4), s(3, 5), s(3, 6), s(4, 6), s(4, 7), s(5, 6), s(6, 7)} := by rfl

/-- `sk8NegEdges` consists of exactly nine edges. -/
@[simp, grind =] theorem card_sk8NegEdges : sk8NegEdges.card = 9 := by decide

/-- The signed complete graph $(K_8, \sigma)$ on `Fin 8` whose negative edges are precisely
`sk8NegEdges` and all remaining edges are positive. -/
@[expose] def sk8 : SignedGraph (Fin 8) where
  ground := ⊤
  sign e := if e.1 ∈ sk8NegEdges then -1 else 1
theorem sk8_def : sk8 = ⟨⊤, fun e ↦ if e.1 ∈ sk8NegEdges then -1 else 1⟩ := by rfl
@[simp] theorem ground_sk8 : sk8.ground = ⊤ := by rfl
@[simp, grind =] theorem edgeSign_sk8 {u v : Fin 8} (h : sk8.ground.Adj u v) :
    sk8.edgeSign h = if s(u, v) ∈ sk8NegEdges then -1 else 1 := by rw [edgeSign_def]; rfl

private lemma charpoly_int_eq_of_left_inv_intertwine
    (A B S T : Matrix (Fin 8) (Fin 8) ℤ) (d : ℤ) (hd : d ≠ 0)
    (hTS : T * S = d • (1 : Matrix (Fin 8) (Fin 8) ℤ)) (hAS : A * S = S * B) :
    A.charpoly = B.charpoly := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map]
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  let AQ := A.map f
  let BQ := B.map f
  let SQ := S.map f
  let Sinv : Matrix (Fin 8) (Fin 8) ℚ := (d : ℚ)⁻¹ • T.map f
  have hTSQ : T.map f * SQ = (d : ℚ) • (1 : Matrix (Fin 8) (Fin 8) ℚ) := by
    have hmap := congrArg (Matrix.map · f) hTS
    rw [← RingHom.mapMatrix_apply, map_mul] at hmap; ext i j
    have hij := congrFun (congrFun hmap i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, SQ] at hij ⊢
    split_ifs at hij ⊢ <;> simpa [f] using hij
  have hleft : Sinv * SQ = 1 := by
    dsimp [Sinv]
    rw [Matrix.smul_mul, hTSQ, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hd), one_smul]
  have hright : SQ * Sinv = 1 := mul_eq_one_comm.mp hleft
  have hASQ : AQ * SQ = SQ * BQ := by
    have hmap := congrArg (Matrix.map · f) hAS
    rw [← RingHom.mapMatrix_apply, map_mul, ← RingHom.mapMatrix_apply, map_mul] at hmap
    simpa [AQ, BQ, SQ] using hmap
  have hAQ : AQ = (SQ * BQ) * Sinv := by
    rw [← Matrix.mul_one AQ, ← hright, ← Matrix.mul_assoc, hASQ]
  change AQ.charpoly = BQ.charpoly
  rw [hAQ, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hleft, Matrix.one_mul]

private def sk8AdjInt : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun u v ↦ if u = v then 0 else if s(u, v) ∈ sk8NegEdges then -1 else 1
private lemma adjMatrix_sk8_int : sk8.adjMatrix ℤ = sk8AdjInt := by
  ext u v; by_cases huv : u = v
  · subst huv; simp [sk8AdjInt]
  · have hadj : sk8.ground.Adj u v := by simp [huv]
    rw [sk8.adjMatrix_apply_of_adj ℤ hadj, edgeSign_sk8]
    simp only [sk8AdjInt, Matrix.of_apply, huv, ↓reduceIte]; split_ifs <;> rfl

private def sk8BasisS : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of
  ![![-3, 3, 0, 0, 0, 0, -1, -1], ![-3, 3, 0, 0, 0, 0, 1, -1],
    ![0, -8, 0, 0, -5, 5, 0, 1], ![2, -10, -1, -1, 1, 5, 0, -1],
    ![2, -10, 1, 1, -1, 5, 0, -1], ![0, -8, 0, 2, 3, -5, 0, 1],
    ![2, -10, 0, 0, 0, -10, 0, -1], ![0, -8, 0, -2, 2, 0, 0, 1]]
private def sk8LeftInvT : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of
  ![![-135, -135, -65, 25, 25, -65, 25, -65], ![-15, -15, -25, -15, -15, -25, -15, -25],
    ![0, 0, -160, -480, 480, -160, 0, 320], ![0, 0, 32, 32, 32, 224, -64, -256],
    ![0, 0, -128, 32, 32, 64, -64, 64], ![0, 0, 0, 32, 32, 0, -64, 0],
    ![-480, 480, 0, 0, 0, 0, 0, 0], ![-120, -120, 120, -120, -120, 120, -120, 120]]
private def sk8BlockTop4 : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (Matrix.of ![![0, 17], ![1, 0]]) 0 0 (Matrix.of ![![0, 5], ![1, 0]]))
private def sk8BlockBot4 : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (Matrix.of ![![0, 5], ![1, 0]]) 0 0 (Matrix.of ![![-1, 0], ![0, 1]]))
private def sk8BlockB : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks sk8BlockTop4 0 0 sk8BlockBot4)

private lemma charpoly_two_by_two_companion (c : ℤ) :
    (Matrix.of ![![(0 : ℤ), c], ![1, 0]]).charpoly = Polynomial.X ^ 2 - Polynomial.C c := by
  rw [Matrix.charpoly, Matrix.det_fin_two]; simp [Matrix.charmatrix]; ring
private lemma charpoly_two_by_two_pm_one :
    (Matrix.of ![![(-1 : ℤ), 0], ![0, 1]]).charpoly = Polynomial.X ^ 2 - 1 := by
  rw [Matrix.charpoly, Matrix.det_fin_two]; simp [Matrix.charmatrix]; ring
private lemma charpoly_sk8BlockTop4 :
    sk8BlockTop4.charpoly = (Polynomial.X ^ 2 - 17) * (Polynomial.X ^ 2 - 5) := by
  rw [sk8BlockTop4, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂,
    charpoly_two_by_two_companion 17, charpoly_two_by_two_companion 5]; simp
private lemma charpoly_sk8BlockBot4 :
    sk8BlockBot4.charpoly = (Polynomial.X ^ 2 - 5) * (Polynomial.X ^ 2 - 1) := by
  rw [sk8BlockBot4, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂,
    charpoly_two_by_two_companion 5, charpoly_two_by_two_pm_one]; simp

/-- The integer characteristic polynomial of `sk8` is $(X^2 - 17)(X^2 - 5)^2(X^2 - 1)$. -/
theorem charpolyRing_sk8_int : sk8.charpolyRing ℤ =
    (Polynomial.X ^ 2 - 17) * (Polynomial.X ^ 2 - 5) ^ 2 * (Polynomial.X ^ 2 - 1) := by
  rw [sk8.charpolyRing_eq_charpoly ℤ, adjMatrix_sk8_int]
  have hsim := charpoly_int_eq_of_left_inv_intertwine sk8AdjInt sk8BlockB sk8BasisS sk8LeftInvT
    960 (by decide) (by decide) (by decide)
  rw [hsim, sk8BlockB, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂,
    charpoly_sk8BlockTop4, charpoly_sk8BlockBot4]; ring

/-- The real characteristic polynomial of `sk8` is $(X^2 - 17)(X^2 - 5)^2(X^2 - 1)$. -/
theorem charpoly_sk8 : sk8.charpoly =
    (Polynomial.X ^ 2 - 17) * (Polynomial.X ^ 2 - 5) ^ 2 * (Polynomial.X ^ 2 - 1) := by
  rw [sk8.charpoly_def, ← sk8.charpolyRing_map (Int.castRingHom ℝ), charpolyRing_sk8_int]; simp

/-- The signed complete graph `sk8` has a symmetric spectrum ($\{\pm\sqrt{17}, \pm\sqrt{5},
\pm\sqrt{5}, \pm 1\}$). -/
theorem sk8_hasSymmetricSpectrum : sk8.HasSymmetricSpectrum := by
  rw [sk8.hasSymmetricSpectrum_iff_charpoly_comp_neg, charpoly_sk8, Fintype.card_fin]; simp; ring

private def sk8SignUnit (u v : Fin 8) : ℤˣ := if s(u, v) ∈ sk8NegEdges then -1 else 1
private lemma negTriangleDegree_sk8_eq (v : Fin 8) : sk8.negTriangleDegree v =
    (Finset.univ.filter fun p : Fin 8 × Fin 8 ↦ v ≠ p.1 ∧ p.1 ≠ p.2 ∧ p.2 ≠ v ∧
      sk8SignUnit v p.1 * sk8SignUnit p.1 p.2 * sk8SignUnit p.2 v = -1).card := by
  rw [negTriangleDegree_def]; congr 1; ext ⟨u, w⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ground_sk8, top_adj]
  exact ⟨fun ⟨a, b, c, hp⟩ ↦ ⟨a, b, c, by simpa [sk8SignUnit] using hp⟩,
    fun ⟨a, b, c, hp⟩ ↦ ⟨a, b, c, by simpa [sk8SignUnit] using hp⟩⟩
private lemma negTriangleDegree_neg_sk8_eq (v : Fin 8) : (-sk8).negTriangleDegree v =
    (Finset.univ.filter fun p : Fin 8 × Fin 8 ↦ v ≠ p.1 ∧ p.1 ≠ p.2 ∧ p.2 ≠ v ∧
      (-sk8SignUnit v p.1) * (-sk8SignUnit p.1 p.2) * (-sk8SignUnit p.2 v) = -1).card := by
  rw [negTriangleDegree_def]; congr 1; ext ⟨u, w⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ground_neg, ground_sk8, top_adj]
  exact ⟨fun ⟨a, b, c, hp⟩ ↦ ⟨a, b, c, by simpa [sk8SignUnit, edgeSign_neg] using hp⟩,
    fun ⟨a, b, c, hp⟩ ↦ ⟨a, b, c, by simpa [sk8SignUnit, edgeSign_neg] using hp⟩⟩
private lemma negTriangleDegree_neg_sk8_zero : (-sk8).negTriangleDegree 0 = 24 := by
  rw [negTriangleDegree_neg_sk8_eq]; decide
private lemma negTriangleDegree_sk8_ne_twentyFour (v : Fin 8) :
    sk8.negTriangleDegree v ≠ 24 := by rw [negTriangleDegree_sk8_eq]; fin_cases v <;> decide

/-- The signed complete graph `sk8` is not sign-symmetric: vertex `0` lies in `24` ordered
negative triangles in `-sk8`, whereas no vertex of `sk8` lies in `24` ordered negative
triangles. -/
theorem not_isSignSymmetric_sk8 : ¬ sk8.IsSignSymmetric := by
  intro hsym; obtain ⟨e, he⟩ := hsym.exists_equiv_negTriangleDegree_eq
  have h24 : sk8.negTriangleDegree (e.symm 0) = 24 := by
    rw [← he (e.symm 0), Equiv.apply_symm_apply, negTriangleDegree_neg_sk8_zero]
  exact negTriangleDegree_sk8_ne_twentyFour (e.symm 0) h24

/-! ### 2. Disjoint-Union Construction, Erratum Counterexample, and Connected Repair -/

/-- For any two cospectral finite simple graphs `G₁` and `G₂`, the signed disjoint union
`G₁.toAllPos.sum G₂.toAllNeg` has a symmetric spectrum. -/
theorem hasSymmetricSpectrum_toAllPos_sum_toAllNeg {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hcos : G₁.AreCospectral G₂) : (G₁.toAllPos.sum G₂.toAllNeg).HasSymmetricSpectrum := by
  have hspec : G₁.toAllPos.spectrumMultiset = G₂.toAllPos.spectrumMultiset :=
    (SignedGraph.areCospectral_def _ _).mp (areCospectral_toAllPos_iff.mpr hcos)
  rw [hasSymmetricSpectrum_iff_map_neg, spectrumMultiset_sum, ← neg_toAllPos G₂,
    spectrumMultiset_neg, hspec, Multiset.map_add, Multiset.map_map,
    Function.Involutive.comp_self neg_involutive, Multiset.map_id, add_comm]

private abbrev DisconnSumVert : Type := (Fin 3 ⊕ (Fin 1 ⊕ Fin 4)) ⊕ (Fin 3 ⊕ (Fin 4 ⊕ Fin 1))
private def disconnSwitchPotential : DisconnSumVert → ℤˣ
  | .inl (.inr (.inl _)) => -1
  | .inr (.inr (.inl j)) => if Even j.val then 1 else -1
  | _ => 1
private def disconnSwapK3Fun : DisconnSumVert → DisconnSumVert
  | .inl (.inl x) => .inr (.inl x)
  | .inl (.inr y) => .inl (.inr y)
  | .inr (.inl x) => .inl (.inl x)
  | .inr (.inr z) => .inr (.inr z)
private def disconnSwapK3Equiv : DisconnSumVert ≃ DisconnSumVert where
  toFun := disconnSwapK3Fun
  invFun := disconnSwapK3Fun
  left_inv v := by rcases v with (x | y) | (x | z) <;> rfl
  right_inv v := by rcases v with (x | y) | (x | z) <;> rfl
private lemma edgeSign_toAllPos_sum_toAllNeg_inl {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {u v : V₁}
    (h : (G₁.toAllPos.sum G₂.toAllNeg).ground.Adj (.inl u) (.inl v)) :
    (G₁.toAllPos.sum G₂.toAllNeg).edgeSign h = 1 := by
  have h₁ : G₁.Adj u v := by simpa using h
  exact (edgeSign_sum_inl G₁.toAllPos G₂.toAllNeg h₁).trans (edgeSign_toAllPos G₁ h₁)
private lemma edgeSign_toAllPos_sum_toAllNeg_inr {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {u v : V₂}
    (h : (G₁.toAllPos.sum G₂.toAllNeg).ground.Adj (.inr u) (.inr v)) :
    (G₁.toAllPos.sum G₂.toAllNeg).edgeSign h = -1 := by
  have h₂ : G₂.Adj u v := by simpa using h
  exact (edgeSign_sum_inr G₁.toAllPos G₂.toAllNeg h₂).trans (edgeSign_toAllNeg G₂ h₂)

/-- The disjoint union `disconnCospGraph1.toAllPos.sum disconnCospGraph2.toAllNeg` is
sign-symmetric: swapping the two $K_3$ components exchanges $+K_3$ and $-K_3$, while bipartite
switching negates the remaining $K_{1,4}$ and $C_4 \oplus K_1$ components. -/
theorem isSignSymmetric_disconnCospGraph_sum :
    (disconnCospGraph1.toAllPos.sum disconnCospGraph2.toAllNeg).IsSignSymmetric := by
  let S := disconnCospGraph1.toAllPos.sum disconnCospGraph2.toAllNeg
  let T := (-S).switchBy disconnSwitchPotential
  let hground_iso : S.ground ≃g T.ground :=
    { toEquiv := disconnSwapK3Equiv
      map_rel_iff' := fun {u v} ↦ by
        rcases u with (x₁ | y₁) | (x₁ | z₁) <;> rcases v with (x₂ | y₂) | (x₂ | z₂) <;>
          simp [S, T, disconnSwapK3Equiv, disconnSwapK3Fun] }
  let φ : SignedIso S T :=
    { toIso := hground_iso
      map_edgeSign' := fun {u v} h ↦ by
        have hT : S.ground.Adj (disconnSwapK3Equiv u) (disconnSwapK3Equiv v) :=
          hground_iso.map_adj_iff.mpr h
        change ((-S).switchBy disconnSwitchPotential).edgeSign hT = S.edgeSign h
        rw [(-S).edgeSign_switchBy disconnSwitchPotential hT, edgeSign_neg]
        rcases u with u₁ | u₂ <;> rcases v with v₁ | v₂
        · rcases u₁ with x₁ | (a₁ | b₁) <;> rcases v₁ with x₂ | (a₂ | b₂) <;>
            try (exfalso; simp [S] at h; done)
          · dsimp only [disconnSwapK3Equiv, disconnSwapK3Fun, Equiv.coe_fn_mk,
              disconnSwitchPotential] at hT ⊢
            rw [edgeSign_toAllPos_sum_toAllNeg_inr _ _ hT,
              edgeSign_toAllPos_sum_toAllNeg_inl _ _ h]; decide
          · dsimp only [disconnSwapK3Equiv, disconnSwapK3Fun, Equiv.coe_fn_mk,
              disconnSwitchPotential] at hT ⊢
            rw [edgeSign_toAllPos_sum_toAllNeg_inl _ _ hT]; decide
          · dsimp only [disconnSwapK3Equiv, disconnSwapK3Fun, Equiv.coe_fn_mk,
              disconnSwitchPotential] at hT ⊢
            rw [edgeSign_toAllPos_sum_toAllNeg_inl _ _ hT]; decide
        · exact absurd h (by simp [S])
        · exact absurd h (by simp [S])
        · rcases u₂ with x₁ | (c₁ | d₁) <;> rcases v₂ with x₂ | (c₂ | d₂) <;>
            try (exfalso; simp [S, disconnCospGraph2_def] at h; done)
          · dsimp only [disconnSwapK3Equiv, disconnSwapK3Fun, Equiv.coe_fn_mk,
              disconnSwitchPotential] at hT ⊢
            rw [edgeSign_toAllPos_sum_toAllNeg_inl _ _ hT,
              edgeSign_toAllPos_sum_toAllNeg_inr _ _ h]; decide
          · have hcyc : (cycleGraph 4).Adj c₁ c₂ := by simpa [S, disconnCospGraph2_def] using h
            dsimp only [disconnSwapK3Equiv, disconnSwapK3Fun, Equiv.coe_fn_mk,
              disconnSwitchPotential] at hT ⊢
            rw [edgeSign_toAllPos_sum_toAllNeg_inr _ _ hT]
            clear h hT S T hground_iso
            fin_cases c₁ <;> fin_cases c₂ <;> revert hcyc <;> decide }
  exact ⟨T, ⟨φ⟩, ((-S).isSwitchingEquiv_of_switchBy disconnSwitchPotential).symm⟩

/-- Bundled counterexample showing that without connectedness, two non-isomorphic, non-bipartite,
cospectral graphs can have a sign-symmetric signed disjoint union $\Gamma_1^+ \cup \Gamma_2^-$. -/
theorem disconnCospGraph_erratum_counterexample :
    IsEmpty (disconnCospGraph1 ≃g disconnCospGraph2) ∧
      ¬ disconnCospGraph1.IsBipartite ∧ ¬ disconnCospGraph2.IsBipartite ∧
      disconnCospGraph1.AreCospectral disconnCospGraph2 ∧
      (disconnCospGraph1.toAllPos.sum disconnCospGraph2.toAllNeg).HasSymmetricSpectrum ∧
      (disconnCospGraph1.toAllPos.sum disconnCospGraph2.toAllNeg).IsSignSymmetric :=
  ⟨isEmpty_iso_disconnCospGraph1_disconnCospGraph2, not_isBipartite_disconnCospGraph1,
    not_isBipartite_disconnCospGraph2, areCospectral_disconnCospGraph1_disconnCospGraph2,
    hasSymmetricSpectrum_toAllPos_sum_toAllNeg areCospectral_disconnCospGraph1_disconnCospGraph2,
    isSignSymmetric_disconnCospGraph_sum⟩

private lemma sum_isLeft_eq_of_reachable {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {x y : V₁ ⊕ V₂}
    (hr : (G₁ ⊕g G₂).Reachable x y) : x.isLeft = y.isLeft := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => rfl
  | @cons a b _ hab _ ih =>
    rcases a with a₁ | a₂ <;> rcases b with b₁ | b₂ <;>
      first | exact ih | exact absurd hab (by simp)
private lemma sum_reachable_inl {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂)
    {u v : V₁} (hr : G₁.Reachable u v) : (G₁ ⊕g G₂).Reachable (.inl u) (.inl v) := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact .refl _
  | @cons a b _ hab _ ih => exact ((by simpa using hab : (G₁ ⊕g G₂).Adj _ _).reachable).trans ih
private def induceRangeInlSignedIso {V₁ V₂ : Type*} (S₁ : SignedGraph V₁) (S₂ : SignedGraph V₂) :
    SignedIso S₁ ((S₁.sum S₂).induce (Set.range (Sum.inl : V₁ → V₁ ⊕ V₂))) where
  toIso :=
    { toEquiv :=
        { toFun := fun u ↦ ⟨.inl u, ⟨u, rfl⟩⟩
          invFun := fun
            | ⟨.inl v, _⟩ => v
            | ⟨.inr _, h⟩ => False.elim (by obtain ⟨_, hv⟩ := h; cases hv)
          left_inv := fun _ ↦ rfl
          right_inv := fun
            | ⟨.inl _, _⟩ => rfl
            | ⟨.inr _, h⟩ => False.elim (by obtain ⟨_, hv⟩ := h; cases hv) }
      map_rel_iff' := by intro u v; simp }
  map_edgeSign' {u v} h :=
    ((S₁.sum S₂).edgeSign_induce (Set.range (Sum.inl : V₁ → V₁ ⊕ V₂))
      (u := ⟨.inl u, ⟨u, rfl⟩⟩) (v := ⟨.inl v, ⟨v, rfl⟩⟩) (by simpa using h)).trans
      (edgeSign_sum_inl S₁ S₂ h)

/-- Sharp connected repair for the disjoint-union construction: if `G₁` is connected,
non-bipartite, cospectral to `G₂`, and non-isomorphic to `G₂`, then
`G₁.toAllPos.sum G₂.toAllNeg` is not sign-symmetric. -/
theorem not_isSignSymmetric_toAllPos_sum_toAllNeg {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hconn₁ : G₁.Connected) (hiso : IsEmpty (G₁ ≃g G₂))
    (hbip₁ : ¬ G₁.IsBipartite) (hcos : G₁.AreCospectral G₂) :
    ¬ (G₁.toAllPos.sum G₂.toAllNeg).IsSignSymmetric := by
  intro hsym; let S := G₁.toAllPos.sum G₂.toAllNeg
  obtain ⟨e, hind⟩ := hsym.exists_iso_and_induce
  let eG : (G₁ ⊕g G₂) ≃g (G₁ ⊕g G₂) := e; obtain ⟨v₀⟩ := hconn₁.nonempty
  have hsame : ∀ v : V₁, (eG (.inl v)).isLeft = (eG (.inl v₀)).isLeft := fun v ↦ by
    obtain ⟨w⟩ := sum_reachable_inl G₂ (hconn₁.preconnected v v₀)
    exact sum_isLeft_eq_of_reachable ⟨w.map eG.toHom⟩
  rcases h0 : eG (.inl v₀) with u₀ | w₀
  · have hinl : ∀ v : V₁, ∃ u : V₁, eG (.inl v) = .inl u := fun v ↦ by
      have hv := hsame v; rw [h0] at hv
      rcases hx : eG (.inl v) with u | w; · exact ⟨u, rfl⟩
      · simp [hx] at hv
    choose f hf using hinl
    have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp fun a b hab ↦
      Sum.inl_injective (eG.injective (by rw [hf a, hf b, hab]))
    have hrange : ∀ x : V₁ ⊕ V₂, x ∈ Set.range (Sum.inl : V₁ → V₁ ⊕ V₂) ↔
        e x ∈ Set.range (Sum.inl : V₁ → V₁ ⊕ V₂) := fun x ↦ by
      rcases x with v | w
      · exact ⟨fun _ ↦ ⟨f v, (hf v).symm⟩, fun _ ↦ ⟨v, rfl⟩⟩
      · refine ⟨fun ⟨v, hv⟩ ↦ (by cases hv), fun ⟨u, hu⟩ ↦ ?_⟩
        obtain ⟨v, rfl⟩ := hf_bij.2 u
        exact absurd (eG.injective (hu.symm.trans (hf v).symm)) (by simp)
    have φ₁ := induceRangeInlSignedIso G₁.toAllPos G₂.toAllNeg
    have φ₂ : SignedIso (-G₁.toAllPos) ((-S).induce (Set.range Sum.inl)) := by
      rw [induce_neg]; exact φ₁.neg
    have hG₁_sym : G₁.toAllPos.IsSignSymmetric := IsSignedIso.isSwitchingIso ⟨φ₁⟩ |>.trans
      ((hind _ _ hrange).trans (IsSignedIso.isSwitchingIso ⟨φ₂.symm⟩))
    exact hbip₁
      ((hasSymmetricSpectrum_toAllPos_iff_isBipartite G₁).mp hG₁_sym.hasSymmetricSpectrum)
  · have hinr : ∀ v : V₁, ∃ w : V₂, eG (.inl v) = .inr w := fun v ↦ by
      have hv := hsame v; rw [h0] at hv
      rcases hx : eG (.inl v) with u | w; · simp [hx] at hv
      · exact ⟨w, rfl⟩
    choose g hg using hinr
    have hg_inj : Function.Injective g := fun a b hab ↦
      Sum.inl_injective (eG.injective (by rw [hg a, hg b, hab]))
    let eqvCard : V₁ ≃ V₂ := Fintype.equivOfCardEq hcos.card_eq
    have hg_bij : Function.Bijective g := by
      rw [show g = eqvCard ∘ (eqvCard.symm ∘ g) from funext fun a ↦ by simp]
      exact eqvCard.bijective.comp
        (Finite.injective_iff_bijective.mp (eqvCard.symm.injective.comp hg_inj))
    refine hiso.false ⟨Equiv.ofBijective g hg_bij, fun {a b} ↦ ?_⟩
    change G₂.Adj (g a) (g b) ↔ G₁.Adj a b
    have hadj : (G₁ ⊕g G₂).Adj (.inr (g a)) (.inr (g b)) ↔ G₂.Adj (g a) (g b) := by simp
    rw [← hadj, ← hg a, ← hg b, eG.map_adj_iff]; simp

/-- Concrete witness for the connected disjoint-union construction: the signed graph
`connCospGraph1.toAllPos.sum connCospGraph2.toAllNeg` has a symmetric spectrum and is not
sign-symmetric. -/
theorem connCospGraph_sum_witness :
    (connCospGraph1.toAllPos.sum connCospGraph2.toAllNeg).HasSymmetricSpectrum ∧
      ¬ (connCospGraph1.toAllPos.sum connCospGraph2.toAllNeg).IsSignSymmetric :=
  ⟨hasSymmetricSpectrum_toAllPos_sum_toAllNeg areCospectral_connCospGraph1_connCospGraph2,
    not_isSignSymmetric_toAllPos_sum_toAllNeg connCospGraph1_connected
      isEmpty_iso_connCospGraph1_connCospGraph2 not_isBipartite_connCospGraph1
      areCospectral_connCospGraph1_connCospGraph2⟩

/-! ### 3. Eigenvalue Formula and Symmetric Spectrum Criterion for Signed NEPS -/

/-- Eigenvalue multiset formula for the NEPS of a finite tuple `S` of signed graphs with respect
to a zero-free basis `B ⊆ {0, 1}^k`, expressed in terms of any enumeration `eig i` of the
spectrum multiset of `S i`. -/
theorem spectrumMultiset_neps_fin {k : ℕ} {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (S : ∀ i : Fin k, SignedGraph (V i)) {B : Finset (Fin k → Fin 2)}
    (hB0 : (0 : Fin k → Fin 2) ∉ B) (eig : ∀ i : Fin k, Fin (Fintype.card (V i)) → ℝ)
    (heig : ∀ i : Fin k, Finset.univ.val.map (eig i) = (S i).spectrumMultiset) :
    (SignedGraph.neps S B).spectrumMultiset =
      Finset.univ.val.map fun j : (∀ i : Fin k, Fin (Fintype.card (V i))) ↦
        ∑ β ∈ B, ∏ i : Fin k, (eig i (j i)) ^ (β i : ℕ) :=
  SignedGraph.spectrumMultiset_neps_of_map_eq S hB0 eig heig

/-- Eigenvalue multiset formula for the NEPS of `S : ∀ i : Fin k, SignedGraph (V i)` in terms of
the sorted real adjacency eigenvalues `eigenvalues₀` of the factors. -/
theorem neps_eigenvalues_fin {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (S : ∀ i : Fin k, SignedGraph (V i)) {B : Finset (Fin k → Fin 2)}
    (hB0 : (0 : Fin k → Fin 2) ∉ B) :
    (SignedGraph.neps S B).spectrumMultiset =
      Finset.univ.val.map fun j : (∀ i : Fin k, Fin (Fintype.card (V i))) ↦
        ∑ β ∈ B, ∏ i : Fin k, ((S i).isHermitian_adjMatrix_real.eigenvalues₀ (j i)) ^ (β i : ℕ) :=
  SignedGraph.spectrumMultiset_neps_eq_map_eigenvalues₀ S hB0

/-- A finite list of signed graphs `S : ∀ i : Fin k, SignedGraph (V i)` is symmetric if for every
index `i` there exists a unique index `j` whose spectrum multiset is the negation of that of
`S i`. -/
def IsSymmetricSignedList {k : ℕ} {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (S : ∀ i : Fin k, SignedGraph (V i)) : Prop :=
  ∀ i : Fin k, ∃! j : Fin k, (S i).spectrumMultiset = (S j).spectrumMultiset.map Neg.neg

theorem isSymmetricSignedList_def {k : ℕ} {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (S : ∀ i : Fin k, SignedGraph (V i)) : IsSymmetricSignedList S ↔
      ∀ i : Fin k, ∃! j : Fin k, (S i).spectrumMultiset = (S j).spectrumMultiset.map Neg.neg :=
  by rfl

/-- The unique partner index $i^-$ associated to `i : Fin k` in a symmetric signed graph list. -/
noncomputable def symmetricPartner {k : ℕ} {V : Fin k → Type*} [∀ i, Fintype (V i)]
    {S : ∀ i : Fin k, SignedGraph (V i)} (hS : IsSymmetricSignedList S) (i : Fin k) : Fin k :=
  (hS i).choose

/-- Defining spectral negation property $\mathrm{Spec}(S_i) = -\mathrm{Spec}(S_{i^-})$ of
`symmetricPartner`. -/
theorem symmetricPartner_spec {k : ℕ} {V : Fin k → Type*} [∀ i, Fintype (V i)]
    {S : ∀ i : Fin k, SignedGraph (V i)} (hS : IsSymmetricSignedList S) (i : Fin k) :
    (S i).spectrumMultiset = (S (symmetricPartner hS i)).spectrumMultiset.map Neg.neg :=
  (hS i).choose_spec.1

/-- Uniqueness of `symmetricPartner hS i` among indices with negated spectrum multiset. -/
theorem symmetricPartner_unique {k : ℕ} {V : Fin k → Type*} [∀ i, Fintype (V i)]
    {S : ∀ i : Fin k, SignedGraph (V i)} (hS : IsSymmetricSignedList S) {i j : Fin k}
    (hj : (S i).spectrumMultiset = (S j).spectrumMultiset.map Neg.neg) :
    j = symmetricPartner hS i := (hS i).choose_spec.2 j hj

/-- The partner map $i \mapsto i^-$ of a symmetric signed graph list is an involution. -/
theorem symmetricPartner_involutive {k : ℕ} {V : Fin k → Type*} [∀ i, Fintype (V i)]
    {S : ∀ i : Fin k, SignedGraph (V i)} (hS : IsSymmetricSignedList S) :
    Function.Involutive (symmetricPartner hS) := fun i ↦ by
  symm; apply symmetricPartner_unique hS
  have hspec := congrArg (Multiset.map Neg.neg) (symmetricPartner_spec hS i)
  rw [Multiset.map_map, Function.Involutive.comp_self neg_involutive, Multiset.map_id] at hspec
  exact hspec.symm

@[simp, grind =] theorem symmetricPartner_apply_self {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)] {S : ∀ i : Fin k, SignedGraph (V i)} (hS : IsSymmetricSignedList S)
    (i : Fin k) : symmetricPartner hS (symmetricPartner hS i) = i :=
  symmetricPartner_involutive hS i

/-- A NEPS basis `B ⊆ {0, 1}^k` is compatible with a symmetric signed graph list `S` if for every
`β ∈ B` there is a unique `β' ∈ B` whose `1`-support equals the image of the `1`-support of `β`
under `symmetricPartner hS`. -/
def IsCompatibleNepsBase {k : ℕ} {V : Fin k → Type*} [∀ i, Fintype (V i)]
    {S : ∀ i : Fin k, SignedGraph (V i)} (hS : IsSymmetricSignedList S)
    (B : Finset (Fin k → Fin 2)) : Prop :=
  ∀ β ∈ B, ∃! β' : Fin k → Fin 2,
    β' ∈ B ∧ {j : Fin k | β' j = 1} = (symmetricPartner hS) '' {i : Fin k | β i = 1}
theorem isCompatibleNepsBase_def {k : ℕ} {V : Fin k → Type*} [∀ i, Fintype (V i)]
    {S : ∀ i : Fin k, SignedGraph (V i)} (hS : IsSymmetricSignedList S)
    (B : Finset (Fin k → Fin 2)) : IsCompatibleNepsBase hS B ↔
      ∀ β ∈ B, ∃! β' : Fin k → Fin 2,
        β' ∈ B ∧ {j : Fin k | β' j = 1} = (symmetricPartner hS) '' {i : Fin k | β i = 1} := by rfl

private lemma support_eq_image_symmetricPartner_iff {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)] {S : ∀ i : Fin k, SignedGraph (V i)}
    (hS : IsSymmetricSignedList S) (β β' : Fin k → Fin 2) :
    {j : Fin k | β' j = 1} = (symmetricPartner hS) '' {i : Fin k | β i = 1} ↔
      β' = β ∘ symmetricPartner hS := by
  refine ⟨fun hset ↦ funext fun j ↦ ?_, ?_⟩
  · have hmem := Set.ext_iff.mp hset j
    simp only [Set.mem_ofPred, Set.mem_image] at hmem
    have hj : β' j = 1 ↔ β (symmetricPartner hS j) = 1 := hmem.trans
      ⟨fun ⟨i, hi, hij⟩ ↦ by subst hij; simpa using hi,
        fun hβ ↦ ⟨symmetricPartner hS j, hβ, symmetricPartner_apply_self hS j⟩⟩
    generalize ha : β' j = a at hj ⊢; generalize hb : β (symmetricPartner hS j) = b at hj ⊢
    fin_cases a <;> fin_cases b <;> simp_all
  · rintro rfl; ext j; simp only [Set.mem_ofPred, Function.comp_apply, Set.mem_image]
    exact ⟨fun h ↦ ⟨symmetricPartner hS j, h, symmetricPartner_apply_self hS j⟩,
      fun ⟨i, hi, hij⟩ ↦ by subst hij; simpa using hi⟩

/-- Because `symmetricPartner hS` is an involution and elements of `Fin k → Fin 2` are determined
by their `1`-supports, `IsCompatibleNepsBase hS B` holds if and only if `B` is closed under
precomposition by `symmetricPartner hS`. -/
theorem isCompatibleNepsBase_iff_comp_mem {k : ℕ} {V : Fin k → Type*} [∀ i, Fintype (V i)]
    {S : ∀ i : Fin k, SignedGraph (V i)} (hS : IsSymmetricSignedList S)
    (B : Finset (Fin k → Fin 2)) :
    IsCompatibleNepsBase hS B ↔ ∀ β ∈ B, (β ∘ symmetricPartner hS) ∈ B := by
  rw [isCompatibleNepsBase_def]; refine forall₂_congr fun β _ ↦ ?_
  simp only [support_eq_image_symmetricPartner_iff hS β]
  exact ⟨fun ⟨β', ⟨hmem, hβ'⟩, _⟩ ↦ hβ' ▸ hmem,
    fun hmem ↦ ⟨β ∘ symmetricPartner hS, ⟨hmem, rfl⟩, fun _ ⟨_, hEq⟩ ↦ hEq⟩⟩

/-- Multilinear polynomial $p(x_1, \dots, x_k) = \sum_{\beta \in B} x_1^{\beta_1} \cdots
x_k^{\beta_k}$ associated to a NEPS basis `B ⊆ {0, 1}^k`. -/
def nepsPolynomial {k : ℕ} (B : Finset (Fin k → Fin 2)) (x : Fin k → ℝ) : ℝ :=
  ∑ β ∈ B, ∏ i : Fin k, (x i) ^ (β i : ℕ)
theorem nepsPolynomial_def {k : ℕ} (B : Finset (Fin k → Fin 2)) :
    nepsPolynomial B = fun x ↦ ∑ β ∈ B, ∏ i : Fin k, (x i) ^ (β i : ℕ) := by rfl
@[simp, grind =] theorem nepsPolynomial_apply {k : ℕ} (B : Finset (Fin k → Fin 2))
    (x : Fin k → ℝ) : nepsPolynomial B x = ∑ β ∈ B, ∏ i : Fin k, (x i) ^ (β i : ℕ) := by rfl

/-- Predicate stating that the NEPS polynomial `nepsPolynomial B` is an odd function on `ℝ^k`. -/
def IsOddNepsPolynomial {k : ℕ} (B : Finset (Fin k → Fin 2)) : Prop :=
  ∀ x : Fin k → ℝ, nepsPolynomial B (-x) = -nepsPolynomial B x
theorem isOddNepsPolynomial_def {k : ℕ} (B : Finset (Fin k → Fin 2)) :
    IsOddNepsPolynomial B ↔ ∀ x : Fin k → ℝ, nepsPolynomial B (-x) = -nepsPolynomial B x := by rfl

/-- Any NEPS basis `B` whose associated polynomial is odd automatically excludes the zero tuple
`0 : Fin k → Fin 2`. -/
theorem zero_notMem_of_isOddNepsPolynomial {k : ℕ} {B : Finset (Fin k → Fin 2)}
    (hodd : IsOddNepsPolynomial B) : (0 : Fin k → Fin 2) ∉ B := by
  intro h0
  have hzero : nepsPolynomial B 0 = 0 := by have h := hodd 0; simp only [neg_zero] at h; linarith
  have hone : nepsPolynomial B 0 = 1 := by
    rw [nepsPolynomial_apply, Finset.sum_eq_single (0 : Fin k → Fin 2)]
    · simp
    · intro β _ hβ0; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hβ0
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (zero_pow fun hnat ↦ hi₀ (Fin.ext hnat))
    · exact fun habs ↦ absurd h0 habs
  linarith

private theorem exists_equiv_of_univ_map_eq {α β γ : Type*} [Fintype α] [Fintype β]
    {f : α → γ} {g : β → γ}
    (h : (Finset.univ : Finset α).val.map f = (Finset.univ : Finset β).val.map g) :
    ∃ σ : α ≃ β, ∀ a : α, f a = g (σ a) := by
  classical
  have hcard : ∀ c : γ, Fintype.card {a : α // f a = c} = Fintype.card {b : β // g b = c} :=
    fun c ↦ by
      have hc := congrArg (Multiset.count c) h
      simp only [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def,
        eq_comm (a := c)] at hc
      rwa [Fintype.card_subtype, Fintype.card_subtype]
  let e : ∀ c : γ, {a : α // f a = c} ≃ {b : β // g b = c} :=
    fun c ↦ Fintype.equivOfCardEq (hcard c)
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g)),
    fun a ↦ ((e (f a)) ⟨a, rfl⟩).2.symm⟩
private theorem map_univ_val_equiv {α β γ : Type*} [Fintype α] [Fintype β] (σ : α ≃ β)
    (f : β → γ) :
    (Finset.univ : Finset α).val.map (fun a ↦ f (σ a)) = (Finset.univ : Finset β).val.map f := by
  classical
  ext c; simp only [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def]
  exact Finset.card_bij (fun a _ ↦ σ a) (fun a ha ↦ by simpa using ha)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun b hb ↦ ⟨σ.symm b, by simpa using hb, σ.apply_symm_apply b⟩)
private lemma exists_spectrumMultiset_enum {V : Type*} [Fintype V] (S : SignedGraph V) :
    ∃ f : Fin (Fintype.card V) → ℝ, Finset.univ.val.map f = S.spectrumMultiset := by
  classical
  exact ⟨S.isHermitian_adjMatrix_real.eigenvalues₀, S.spectrumMultiset_eq_eigenvalues₀.symm⟩

/-- Sufficient condition for a signed NEPS to admit a symmetric spectrum: if `S` is a symmetric
signed graph list, `B` is compatible with `S`, and `nepsPolynomial B` is odd, then
`SignedGraph.neps S B` has a symmetric spectrum. -/
theorem hasSymmetricSpectrum_neps {k : ℕ} {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (S : ∀ i : Fin k, SignedGraph (V i)) (B : Finset (Fin k → Fin 2))
    (hS : IsSymmetricSignedList S) (hB : IsCompatibleNepsBase hS B)
    (hodd : IsOddNepsPolynomial B) : (SignedGraph.neps S B).HasSymmetricSpectrum := by
  have hB0 : (0 : Fin k → Fin 2) ∉ B := zero_notMem_of_isOddNepsPolynomial hodd
  let partnerEquiv : Fin k ≃ Fin k :=
    ⟨symmetricPartner hS, symmetricPartner hS,
      symmetricPartner_involutive hS, symmetricPartner_involutive hS⟩
  choose eig heig using fun i ↦ exists_spectrumMultiset_enum (S i)
  have hmap_partner : ∀ i : Fin k,
      (Finset.univ : Finset (Fin (Fintype.card (V (symmetricPartner hS i))))).val.map
        (fun r ↦ -eig (symmetricPartner hS i) r) =
      (Finset.univ : Finset (Fin (Fintype.card (V i)))).val.map (eig i) := fun i ↦ by
    have hspec := symmetricPartner_spec hS (symmetricPartner hS i)
    rw [symmetricPartner_apply_self hS i] at hspec
    have hneg := congrArg (Multiset.map Neg.neg) hspec
    rwa [Multiset.map_map, Function.Involutive.comp_self neg_involutive, Multiset.map_id,
      ← heig (symmetricPartner hS i), ← heig i, Multiset.map_map] at hneg
  choose σ hσ using fun i ↦ exists_equiv_of_univ_map_eq (hmap_partner i)
  let T : (∀ i : Fin k, Fin (Fintype.card (V i))) ≃ (∀ i : Fin k, Fin (Fintype.card (V i))) :=
    (Equiv.piCongrLeft' (fun i ↦ Fin (Fintype.card (V i))) partnerEquiv).trans
      (Equiv.piCongrRight σ)
  have hT_apply : ∀ (j : ∀ i : Fin k, Fin (Fintype.card (V i))) (i : Fin k),
      eig i (T j i) = -eig (symmetricPartner hS i) (j (symmetricPartner hS i)) :=
    fun j i ↦ (hσ i (j (symmetricPartner hS i))).symm
  have hpoly_T : ∀ j : (∀ i : Fin k, Fin (Fintype.card (V i))),
      -nepsPolynomial B (fun i ↦ eig i (j i)) =
        nepsPolynomial B (fun i ↦ eig i (T j i)) := fun j ↦ by
    rw [(hodd (fun i ↦ eig i (j i))).symm, nepsPolynomial_apply, nepsPolynomial_apply]
    have hcomp_mem := (isCompatibleNepsBase_iff_comp_mem hS B).mp hB
    refine Finset.sum_bij (fun β _ ↦ β ∘ symmetricPartner hS)
      (fun β hβ ↦ hcomp_mem β hβ) ?_ ?_ ?_
    · intro β₁ _ β₂ _ hEq; funext i
      simpa [Function.comp_apply] using congrFun hEq (symmetricPartner hS i)
    · intro β' hβ'
      exact ⟨β' ∘ symmetricPartner hS, hcomp_mem β' hβ', funext fun i ↦ by simp⟩
    · intro β _; symm
      calc ∏ i : Fin k, (eig i (T j i)) ^ ((β ∘ symmetricPartner hS) i : ℕ)
        _ = ∏ i : Fin k, (eig (partnerEquiv i) (T j (partnerEquiv i))) ^
              ((β ∘ symmetricPartner hS) (partnerEquiv i) : ℕ) :=
            (Equiv.prod_comp partnerEquiv
              (fun i ↦ (eig i (T j i)) ^ ((β ∘ symmetricPartner hS) i : ℕ))).symm
        _ = ∏ i : Fin k, (-eig i (j i)) ^ (β i : ℕ) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            change (eig (symmetricPartner hS i) (T j (symmetricPartner hS i))) ^
              (β (symmetricPartner hS (symmetricPartner hS i)) : ℕ) = (-eig i (j i)) ^ (β i : ℕ)
            rw [hT_apply j (symmetricPartner hS i), symmetricPartner_apply_self hS i]
  rw [hasSymmetricSpectrum_iff_map_neg, spectrumMultiset_neps_of_map_eq S hB0 eig heig]
  simp only [← nepsPolynomial_apply B]; rw [Multiset.map_map]
  rw [show (Neg.neg ∘ fun j ↦ nepsPolynomial B (fun i ↦ eig i (j i))) =
    fun j ↦ nepsPolynomial B (fun i ↦ eig i (T j i)) from funext hpoly_T]
  exact map_univ_val_equiv T (fun j ↦ nepsPolynomial B (fun i ↦ eig i (j i)))

/-! ### 4. Cartesian Product Specialization on Cospectral Simple Graphs -/

/-- Scoped `Fintype` instance for the two-element dependent vertex family `![V₁, V₂]`. -/
scoped instance instFintypeFinTwoVec {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂] :
    ∀ i : Fin 2, Fintype (![V₁, V₂] i)
  | ⟨0, _⟩ => inferInstanceAs (Fintype V₁)
  | ⟨1, _⟩ => inferInstanceAs (Fintype V₂)

/-- The two-element NEPS basis `{![0, 1], ![1, 0]}` defining the Cartesian product of two
signed graphs. -/
def cartesianNepsBase : Finset (Fin 2 → Fin 2) := {![0, 1], ![1, 0]}
theorem cartesianNepsBase_def :
    cartesianNepsBase = ({![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 2)) := by rfl

/-- Signed isomorphism identifying `SignedGraph.neps (finTwoFamily G₁.toAllPos G₂.toAllNeg)
cartesianNepsBase` with the signed Cartesian product `G₁.toAllPos.boxProd G₂.toAllNeg`. -/
noncomputable def cartesianNepsBoxSignedIso {V₁ V₂ : Type u}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    SignedIso (SignedGraph.neps (finTwoFamily G₁.toAllPos G₂.toAllNeg) cartesianNepsBase)
      (G₁.toAllPos.boxProd G₂.toAllNeg) :=
  nepsPairBoxSignedIso G₁.toAllPos G₂.toAllNeg
@[simp] theorem cartesianNepsBoxSignedIso_apply {V₁ V₂ : Type u}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x : ∀ i : Fin 2, ![V₁, V₂] i) :
    cartesianNepsBoxSignedIso G₁ G₂ x = (x 0, x 1) := by
  dsimp [cartesianNepsBoxSignedIso]; exact nepsPairBoxSignedIso_apply G₁.toAllPos G₂.toAllNeg x

/-- The linear polynomial $x_0 + x_1$ associated to `cartesianNepsBase` is odd. -/
theorem isOddNepsPolynomial_cartesianNepsBase : IsOddNepsPolynomial cartesianNepsBase :=
    fun x ↦ by
  have hne : (![0, 1] : Fin 2 → Fin 2) ≠ ![1, 0] := by decide
  rw [nepsPolynomial_apply, nepsPolynomial_apply, cartesianNepsBase_def, Finset.sum_pair hne,
    Finset.sum_pair hne, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two,
    Fin.prod_univ_two]
  simp; ring

/-- For cospectral finite simple graphs `G₁` and `G₂` with `G₁` non-bipartite, the two-graph list
`finTwoFamily G₁.toAllPos G₂.toAllNeg` is symmetric (with unique partners $0^- = 1$ and
$1^- = 0$). -/
theorem isSymmetricSignedList_finTwoFamily_toAllPos_toAllNeg {V₁ V₂ : Type u}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hcos : G₁.AreCospectral G₂) (hbip₁ : ¬ G₁.IsBipartite) :
    IsSymmetricSignedList (finTwoFamily G₁.toAllPos G₂.toAllNeg) := by
  have hspec₁₂ : G₁.toAllPos.spectrumMultiset = G₂.toAllPos.spectrumMultiset :=
    (SignedGraph.areCospectral_def _ _).mp (areCospectral_toAllPos_iff.mpr hcos)
  have hnsym₁ : G₁.toAllPos.spectrumMultiset.map Neg.neg ≠ G₁.toAllPos.spectrumMultiset :=
    fun h ↦ hbip₁ ((hasSymmetricSpectrum_toAllPos_iff_isBipartite G₁).mp
      ((hasSymmetricSpectrum_iff_map_neg _).mpr h))
  have h01 : G₁.toAllPos.spectrumMultiset = G₂.toAllNeg.spectrumMultiset.map Neg.neg := by
    rw [← neg_toAllPos G₂, spectrumMultiset_neg, Multiset.map_map,
      Function.Involutive.comp_self neg_involutive, Multiset.map_id, hspec₁₂]
  have h10 : G₂.toAllNeg.spectrumMultiset = G₁.toAllPos.spectrumMultiset.map Neg.neg := by
    rw [← neg_toAllPos G₂, spectrumMultiset_neg, hspec₁₂]
  have h11 : G₂.toAllNeg.spectrumMultiset ≠ G₂.toAllNeg.spectrumMultiset.map Neg.neg := fun h ↦ by
    rw [← neg_toAllPos G₂, spectrumMultiset_neg, Multiset.map_map,
      Function.Involutive.comp_self neg_involutive, Multiset.map_id, ← hspec₁₂] at h
    exact hnsym₁ h
  intro i; fin_cases i
  · exact ⟨1, h01, fun j hj ↦ by fin_cases j; exacts [absurd hj.symm hnsym₁, rfl]⟩
  · exact ⟨0, h10, fun j hj ↦ by fin_cases j; exacts [rfl, absurd hj h11]⟩

/-- For cospectral finite simple graphs `G₁` and `G₂` with `G₁` non-bipartite, `cartesianNepsBase`
is compatible with `finTwoFamily G₁.toAllPos G₂.toAllNeg`. -/
theorem isCompatibleNepsBase_cartesianNepsBase {V₁ V₂ : Type u}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hcos : G₁.AreCospectral G₂) (hbip₁ : ¬ G₁.IsBipartite) :
    IsCompatibleNepsBase (isSymmetricSignedList_finTwoFamily_toAllPos_toAllNeg hcos hbip₁)
      cartesianNepsBase := by
  let hS := isSymmetricSignedList_finTwoFamily_toAllPos_toAllNeg hcos hbip₁
  have hspec₁₂ : G₁.toAllPos.spectrumMultiset = G₂.toAllPos.spectrumMultiset :=
    (SignedGraph.areCospectral_def _ _).mp (areCospectral_toAllPos_iff.mpr hcos)
  have h01 : G₁.toAllPos.spectrumMultiset = G₂.toAllNeg.spectrumMultiset.map Neg.neg := by
    rw [← neg_toAllPos G₂, spectrumMultiset_neg, Multiset.map_map,
      Function.Involutive.comp_self neg_involutive, Multiset.map_id, hspec₁₂]
  have hp0 : symmetricPartner hS 0 = 1 :=
    (symmetricPartner_unique hS (i := 0) (j := 1) h01).symm
  have hp1 : symmetricPartner hS 1 = 0 := by rw [← hp0, symmetricPartner_apply_self]
  rw [isCompatibleNepsBase_iff_comp_mem]
  intro β hβ; rw [cartesianNepsBase_def] at hβ ⊢
  rcases Finset.mem_insert.mp hβ with rfl | hβ'
  · rw [show ((![0, 1] : Fin 2 → Fin 2) ∘ symmetricPartner hS) = ![1, 0] from
      funext fun i ↦ by fin_cases i <;> simp [hp0, hp1]]; simp
  · obtain rfl := Finset.mem_singleton.mp hβ'
    rw [show ((![1, 0] : Fin 2 → Fin 2) ∘ symmetricPartner hS) = ![0, 1] from
      funext fun i ↦ by fin_cases i <;> simp [hp0, hp1]]; simp

/-- For any two cospectral finite simple graphs `G₁` and `G₂`, the NEPS
`SignedGraph.neps (finTwoFamily G₁.toAllPos G₂.toAllNeg) cartesianNepsBase` has a symmetric
spectrum. -/
theorem hasSymmetricSpectrum_neps_toAllPos_toAllNeg {V₁ V₂ : Type u}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hcos : G₁.AreCospectral G₂) :
    (SignedGraph.neps (finTwoFamily G₁.toAllPos G₂.toAllNeg)
      cartesianNepsBase).HasSymmetricSpectrum := by
  by_cases hbip₁ : G₁.IsBipartite
  · have hsym₁ : G₁.toAllPos.HasSymmetricSpectrum :=
      (hasSymmetricSpectrum_toAllPos_iff_isBipartite G₁).mpr hbip₁
    have hspec₁₂ : G₁.toAllPos.spectrumMultiset = G₂.toAllPos.spectrumMultiset :=
      (SignedGraph.areCospectral_def _ _).mp (areCospectral_toAllPos_iff.mpr hcos)
    have hsym₂_pos : G₂.toAllPos.HasSymmetricSpectrum := by
      rw [hasSymmetricSpectrum_iff_map_neg, ← hspec₁₂]
      exact (hasSymmetricSpectrum_iff_map_neg _).mp hsym₁
    have hbip₂ : G₂.IsBipartite :=
      (hasSymmetricSpectrum_toAllPos_iff_isBipartite G₂).mp hsym₂_pos
    have hsym₂ : G₂.toAllNeg.HasSymmetricSpectrum :=
      hasSymmetricSpectrum_of_isBipartite (by simpa using hbip₂)
    have hiso := IsSignedIso.isSwitchingIso ⟨cartesianNepsBoxSignedIso G₁ G₂⟩
    exact hiso.hasSymmetricSpectrum_iff.mpr (hsym₁.boxProd hsym₂)
  · exact hasSymmetricSpectrum_neps (finTwoFamily G₁.toAllPos G₂.toAllNeg) cartesianNepsBase
      (isSymmetricSignedList_finTwoFamily_toAllPos_toAllNeg hcos hbip₁)
      (isCompatibleNepsBase_cartesianNepsBase hcos hbip₁)
      isOddNepsPolynomial_cartesianNepsBase

/-- For any two cospectral finite simple graphs `G₁` and `G₂`, the signed Cartesian product
`G₁.toAllPos.boxProd G₂.toAllNeg` has a symmetric spectrum. -/
theorem hasSymmetricSpectrum_boxProd_toAllPos_toAllNeg {V₁ V₂ : Type u}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hcos : G₁.AreCospectral G₂) : (G₁.toAllPos.boxProd G₂.toAllNeg).HasSymmetricSpectrum :=
  ((IsSignedIso.isSwitchingIso ⟨cartesianNepsBoxSignedIso G₁ G₂⟩).hasSymmetricSpectrum_iff).mp
    (hasSymmetricSpectrum_neps_toAllPos_toAllNeg hcos)

/-- Concrete instantiation on the connected non-isomorphic non-bipartite cospectral `6`-vertex
graphs `connCospGraph1` and `connCospGraph2`: both their two-factor Cartesian NEPS and their
signed Cartesian product admit symmetric spectra. -/
theorem hasSymmetricSpectrum_neps_connCospGraph :
    (SignedGraph.neps (finTwoFamily connCospGraph1.toAllPos connCospGraph2.toAllNeg)
      cartesianNepsBase).HasSymmetricSpectrum ∧
    (connCospGraph1.toAllPos.boxProd connCospGraph2.toAllNeg).HasSymmetricSpectrum :=
  ⟨hasSymmetricSpectrum_neps_toAllPos_toAllNeg areCospectral_connCospGraph1_connCospGraph2,
    hasSymmetricSpectrum_boxProd_toAllPos_toAllNeg areCospectral_connCospGraph1_connCospGraph2⟩

private lemma negTriangleDegree_boxProd {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (S₁ : SignedGraph V₁) (S₂ : SignedGraph V₂) (a : V₁) (b : V₂) :
    (S₁.boxProd S₂).negTriangleDegree (a, b) =
      S₁.negTriangleDegree a + S₂.negTriangleDegree b := by
  classical
  rw [negTriangleDegree_def, negTriangleDegree_def, negTriangleDegree_def, ← Finset.card_disjSum]
  symm; refine Finset.card_bij (fun x _ ↦ match x with
    | .inl q => ((q.1, b), (q.2, b)) | .inr q => ((a, q.1), (a, q.2))) ?_ ?_ ?_
  · rintro (q | q) hq
    · rw [Finset.inl_mem_disjSum, Finset.mem_filter] at hq; rcases hq.2 with ⟨h₁, h₂, h₃, hs⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inl ⟨h₁, rfl⟩, .inl ⟨h₂, rfl⟩,
        .inl ⟨h₃, rfl⟩, by rwa [edgeSign_boxProd_left _ _ _ h₁, edgeSign_boxProd_left _ _ _ h₂,
          edgeSign_boxProd_left _ _ _ h₃]⟩
    · rw [Finset.inr_mem_disjSum, Finset.mem_filter] at hq; rcases hq.2 with ⟨h₁, h₂, h₃, hs⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inr ⟨h₁, rfl⟩, .inr ⟨h₂, rfl⟩,
        .inr ⟨h₃, rfl⟩, by rwa [edgeSign_boxProd_right _ _ _ h₁, edgeSign_boxProd_right _ _ _ h₂,
          edgeSign_boxProd_right _ _ _ h₃]⟩
  · rintro (q₁ | q₁) hq₁ (q₂ | q₂) hq₂ heq
    · simp only [Prod.mk.injEq] at heq; exact congrArg Sum.inl (Prod.ext heq.1.1 heq.2.1)
    · rw [Finset.inl_mem_disjSum, Finset.mem_filter] at hq₁; dsimp only at heq
      exact absurd (Prod.ext_iff.mp (Prod.ext_iff.mp heq).1).1.symm hq₁.2.choose.ne
    · rw [Finset.inr_mem_disjSum, Finset.mem_filter] at hq₁; dsimp only at heq
      exact absurd (Prod.ext_iff.mp (Prod.ext_iff.mp heq).1).2.symm hq₁.2.choose.ne
    · simp only [Prod.mk.injEq] at heq; exact congrArg Sum.inr (Prod.ext heq.1.2 heq.2.2)
  · rintro ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩ hp; rw [Finset.mem_filter] at hp
    rcases hp.2 with ⟨⟨h₁, hb₁⟩ | ⟨h₁, ha₁⟩, h₂, h₃, hs⟩
    · dsimp only at hb₁; subst hb₁; rcases h₂ with ⟨h₂, hv₂⟩ | ⟨h₂, hu₂⟩
      · dsimp only at hv₂; subst hv₂
        exact h₃.elim (fun h₃ ↦ ⟨.inl (u₁, u₂), Finset.inl_mem_disjSum.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, h₂, h₃.1, by
            rwa [edgeSign_boxProd_left S₁ S₂ _ h₁, edgeSign_boxProd_left S₁ S₂ _ h₂,
              edgeSign_boxProd_left S₁ S₂ _ h₃.1] at hs⟩), rfl⟩)
          (fun h₃ ↦ absurd rfl h₃.1.ne)
      · dsimp only at hu₂; subst hu₂
        exact h₃.elim (fun h ↦ absurd h.2.symm h₂.ne) (fun h ↦ absurd h.2.symm h₁.ne)
    · dsimp only at ha₁; subst ha₁; rcases h₂ with ⟨h₂, hv₂⟩ | ⟨h₂, hu₂⟩
      · dsimp only at hv₂; subst hv₂
        exact h₃.elim (fun h ↦ absurd h.2.symm h₁.ne) (fun h ↦ absurd h.2.symm h₂.ne)
      · dsimp only at hu₂; subst hu₂
        exact h₃.elim (fun h₃ ↦ absurd rfl h₃.1.ne) (fun h₃ ↦ ⟨.inr (v₁, v₂),
          Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, h₂, h₃.1, by
            rwa [edgeSign_boxProd_right S₁ S₂ _ h₁, edgeSign_boxProd_right S₁ S₂ _ h₂,
              edgeSign_boxProd_right S₁ S₂ _ h₃.1] at hs⟩), rfl⟩)

private lemma card_pos_negTriangleDegree_toAllNeg (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (n : ℕ) (hn : (Finset.univ.filter fun a : Fin 6 ↦ 0 < (Finset.univ.filter fun p :
      Fin 6 × Fin 6 ↦ G.Adj a p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 a).card).card = n) :
    (Finset.univ.filter fun a : Fin 6 ↦ 0 < G.toAllNeg.negTriangleDegree a).card = n := by
  have hdeg (v : Fin 6) : G.toAllNeg.negTriangleDegree v = (Finset.univ.filter fun p :
      Fin 6 × Fin 6 ↦ G.Adj v p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 v).card := by
    classical
    rw [negTriangleDegree_def]
    exact congrArg Finset.card
      (Finset.ext fun ⟨u, w⟩ ↦ by simp [ground_toAllNeg, edgeSign_toAllNeg]; tauto)
  rw [← hn]; exact congrArg Finset.card (Finset.ext fun a ↦ by simp [hdeg])

/-- The signed Cartesian product `connCospGraph1.toAllPos.boxProd connCospGraph2.toAllNeg` is not
sign-symmetric: `24` vertices lie in a negative triangle of the product, whereas `30` vertices lie
in a negative triangle of its negation. -/
theorem not_isSignSymmetric_boxProd_connCospGraph :
    ¬ (connCospGraph1.toAllPos.boxProd connCospGraph2.toAllNeg).IsSignSymmetric := by
  intro hsym; let S := connCospGraph1.toAllPos.boxProd connCospGraph2.toAllNeg
  obtain ⟨e, he⟩ := hsym.exists_equiv_negTriangleDegree_eq
  have hS (p : Fin 6 × Fin 6) : S.negTriangleDegree p =
      connCospGraph2.toAllNeg.negTriangleDegree p.2 := by
    rw [negTriangleDegree_boxProd, negTriangleDegree_toAllPos, zero_add]
  have hnegS (q : Fin 6 × Fin 6) : (-S).negTriangleDegree q =
      connCospGraph1.toAllNeg.negTriangleDegree q.1 := by
    rw [show -S = connCospGraph1.toAllNeg.boxProd connCospGraph2.toAllPos from by
        dsimp [S]; rw [← boxProd_neg, neg_toAllPos, neg_toAllNeg],
      negTriangleDegree_boxProd, negTriangleDegree_toAllPos, add_zero]
  have hcard_eq : (Finset.univ.filter fun p ↦ 0 < S.negTriangleDegree p).card =
      (Finset.univ.filter fun q ↦ 0 < (-S).negTriangleDegree q).card :=
    Finset.card_equiv e fun p ↦ by
      simp [show (-S).negTriangleDegree (e p) = S.negTriangleDegree p from he p]
  have hLHS : (Finset.univ.filter fun p ↦ 0 < S.negTriangleDegree p) = Finset.univ ×ˢ
      (Finset.univ.filter fun b ↦ 0 < connCospGraph2.toAllNeg.negTriangleDegree b) :=
    Finset.ext fun ⟨_, _⟩ ↦ by simp [hS]
  have hRHS : (Finset.univ.filter fun q ↦ 0 < (-S).negTriangleDegree q) = (Finset.univ.filter
      fun a ↦ 0 < connCospGraph1.toAllNeg.negTriangleDegree a) ×ˢ Finset.univ :=
    Finset.ext fun ⟨_, _⟩ ↦ by simp [hnegS]
  rw [hLHS, hRHS, Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    card_pos_negTriangleDegree_toAllNeg connCospGraph1 5 (by decide),
    card_pos_negTriangleDegree_toAllNeg connCospGraph2 4 (by decide)] at hcard_eq
  omega

/-- The two-factor Cartesian NEPS `SignedGraph.neps (finTwoFamily connCospGraph1.toAllPos
connCospGraph2.toAllNeg) cartesianNepsBase` is not sign-symmetric. -/
theorem not_isSignSymmetric_neps_connCospGraph :
    ¬ (SignedGraph.neps (finTwoFamily connCospGraph1.toAllPos connCospGraph2.toAllNeg)
        cartesianNepsBase).IsSignSymmetric := fun h ↦
  not_isSignSymmetric_boxProd_connCospGraph ((IsSignedIso.isSwitchingIso
    ⟨cartesianNepsBoxSignedIso connCospGraph1 connCospGraph2⟩).isSignSymmetric_iff.mp h)

end Papers.arxiv_1909_06821

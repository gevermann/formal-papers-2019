module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufeng Pei, Yunhe Sheng, Rong Tang, Kaiming
   Zhao, "Actions of monoidal categories and representations of Cartan type Lie algebras",
   arXiv:1908.02549 (v3), https://arxiv.org/abs/1908.02549, DOI:
   https://doi.org/10.1017/S147474802200007X. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1908_02549.GeneralizedCartan
public import Papers.arxiv_1908_02549.TorusWeylTwisting

/-!
# Toral Divergence-Free Lie Algebras and Shen–Larsson Functors

This module formalizes Section 4.2 ("Shen functors of divergence zero type", ll. 1202–1256) and
the toral divergence-free identification in Section 4.4 (ll. 1364–1365) of Y. Pei, Y. Sheng,
R. Tang, and K. Zhao, *Actions of monoidal categories and representations of Cartan type Lie
algebras* (`arXiv:1908.02549v3`), over arbitrary commutative rings `R` and finite index types `ι`
(`[Fintype ι]`), specializing to characteristic-zero fields `[Field K] [CharZero K]` solely for
the explicit spanning identity of `𝒮_n` by `d_i` and `d_{ij}(r)`:

1. **Toral divergence map and divergence-free Lie subalgebra** (`toralDivMap`, `ToralSpecial`):
   realizes `𝒮_ι = { w ∈ 𝒲_ι | div(w) = 0 }` simultaneously as the kernel Lie subalgebra of
   `toralDivMap R ι` and as `GeneralizedSpecial (toralDeriv_comm R ι)` (Sec. 4.4, ll. 1364–1365),
   with monomial formula `toralDivMap R ι (x^r d_i) = r_i x^r`, Leibniz cocycle identities, and
   failure of `LaurentPoly R ι`-submodule closure over `[Nontrivial R] [Nonempty ι]`.
2. **Explicit generators, Lie brackets, and characteristic-zero spanning** (`toralSpecialGen`,
   `lie_toralWittGen_zero_toralSpecialGen`, `lie_toralSpecialGen`, `span_toralSpecialGen`):
   proves the generator bracket relations over arbitrary commutative rings `R`, the spanning
   identity `𝒮_ι = span_K { d_i, d_{ij}(r) }` over `[Field K] [CharZero K]`, and positive
   characteristic sharpness showing `CharZero` cannot be dropped.
3. **Leibniz pair, `sl_ι`-valued crossed homomorphism, and Shen–Larsson functors** (Cor. 4.8,
   Rmk. 4.9): `toralSpecialAnchor`, `toralSpecialCrossedHom`, explicit evaluation on `d_i` and
   `d_{ij}(r)`, non-vanishing under `2 ≤ Fintype.card ι` (and vanishing when `Fintype.card ι ≤ 1`,
   matching `n ≥ 2`), `toralSpecialBifunctor`, `toralSpecialTwistingFunctor`, and
   `toralSpecialNaturalFunctor`.
4. **Laurent Weyl module restriction and functor `ℱ_H^P`** (Cor. 4.10, Rmk. 4.11):
   restricts any `A_ι`-extending representation of `LaurentWeylAlgebra R ι` on `P` to
   `weylRepToSpecialAdmissibleRep`, constructs `toralSpecialWeylFunctor`, and shows that the
   canonical polynomial Weyl representation `laurentPolyWeylRep` recovers
   `toralSpecialNaturalFunctor`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1908_02549.toralDivMap`, `Papers.arxiv_1908_02549.toralDivMap_gen`,
  `Papers.arxiv_1908_02549.ToralSpecial`, `Papers.arxiv_1908_02549.mem_toralSpecial_iff`,
  `Papers.arxiv_1908_02549.toralSpecial_ne_bot`,
  `Papers.arxiv_1908_02549.toralSpecial_not_closed_under_smul`
- `Papers.arxiv_1908_02549.toralSpecialZeroGen`, `Papers.arxiv_1908_02549.toralSpecialGen`,
  `Papers.arxiv_1908_02549.toralSpecialElem`,
  `Papers.arxiv_1908_02549.lie_toralWittGen_zero_toralSpecialGen`,
  `Papers.arxiv_1908_02549.lie_toralSpecialGen`,
  `Papers.arxiv_1908_02549.span_toralSpecialGen`,
  `Papers.arxiv_1908_02549.span_toralSpecialGen_ne_of_intCast_eq_zero`
- `Papers.arxiv_1908_02549.toralSpecialAnchor`,
  `Papers.arxiv_1908_02549.toralSpecialCrossedHom`,
  `Papers.arxiv_1908_02549.extendScalars_incl_toralSpecialCrossedHom`,
  `Papers.arxiv_1908_02549.toralSpecialMatrix`,
  `Papers.arxiv_1908_02549.toralSpecialCrossedHom_elem`,
  `Papers.arxiv_1908_02549.toralSpecialCrossedHom_ne_zero`,
  `Papers.arxiv_1908_02549.toralSpecialBifunctor`,
  `Papers.arxiv_1908_02549.toralSpecialTwistingFunctor`,
  `Papers.arxiv_1908_02549.toralSpecialNaturalFunctor`
- `Papers.arxiv_1908_02549.weylRepToSpecialAdmissibleRep`,
  `Papers.arxiv_1908_02549.toralSpecialWeylFunctor`,
  `Papers.arxiv_1908_02549.laurentPolyWeylRep`,
  `Papers.arxiv_1908_02549.weylRepToSpecialAdmissibleRep_laurentPolyWeylRep`

## Source correspondence

- Divergence map `div : 𝒲_n → A_n` and divergence-free Lie algebra `𝒮_n` (Sec. 4.2, ll. 1204–1212;
  Sec. 4.4, ll. 1364–1365): `toralDivMap`, `toralDivMap_gen`, `ToralSpecial`, `toralSpecial_def`,
  `mem_toralSpecial_iff`.
- Generators `d_i, d_{ij}(r)`, spanning over `ℂ`, bracket relations, and non-`A_n`-module remark
  (Sec. 4.2, ll. 1212–1223): `toralSpecialZeroGen`, `toralSpecialGen`, `toralSpecialElem`,
  `lie_toralWittGen_zero_toralSpecialGen`, `lie_toralSpecialGen`, `span_toralSpecialGen`,
  `toralSpecial_not_closed_under_smul`.
- Restricted crossed homomorphism `H|_{𝒮_n} : 𝒮_n → sl_n ⊗ A_n`, Corollary 4.8, and Remark 4.9
  (Sec. 4.2, ll. 1225–1241): `toralSpecialAnchor`, `toralSpecialCrossedHom`,
  `extendScalars_incl_toralSpecialCrossedHom`, `toralSpecialCrossedHom_elem`,
  `toralSpecialCrossedHom_ne_zero`, `toralSpecialBifunctor`, `toralSpecialTwistingFunctor`,
  `toralSpecialNaturalFunctor`.
- Weyl-module restriction `(P; ρ|_{𝒮_n})` and Corollary 4.10 / Remark 4.11 (Sec. 4.2,
  ll. 1244–1256): `weylRepToSpecialAdmissibleRep`, `toralSpecialWeylFunctor`,
  `laurentPolyWeylRep`, `weylRepToSpecialAdmissibleRep_laurentPolyWeylRep`,
  `toralSpecialWeylFunctor_laurentPolyWeylRep_obj`.
-/

@[expose] public section

namespace Papers.arxiv_1908_02549

universe u v

open CategoryTheory _root_.Papers.arxiv_1908_02549.LieRinehartAlgebra
open _root_.LieRinehartRing _root_.LieRinehartAlgebra _root_.LieAlgebra
open scoped TensorProduct _root_.LieRinehartAlgebra

/-! ### 1. Toral divergence map and divergence-free Lie subalgebra `ToralSpecial` -/

section DivergenceAndSubalgebra

/-- Each toral derivation `d_i = x_i ∂_i` acts diagonally on Laurent coefficients:
`(toralDeriv i f).coeff r = (r i : R) * f.coeff r`. -/
@[simp, grind =] theorem coeff_toralDeriv {R ι : Type*} [CommRing R] (i : ι)
    (f : LaurentPoly R ι) (r : ι → ℤ) :
    (toralDeriv (R := R) i f).coeff r = (r i : R) * f.coeff r := by
  refine AddMonoidAlgebra.induction_linear f (by simp)
    (fun f₁ f₂ ih₁ ih₂ ↦ by simp [ih₁, ih₂, mul_add]) fun s c ↦ ?_
  rw [toralDeriv_single, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    AddMonoidAlgebra.coeff_single]
  by_cases hsr : s = r
  · subst hsr; simp
  · simp [Finsupp.single_eq_of_ne (Ne.symm hsr)]

/-- Toral divergence `R`-linear map `div : ToralWitt R ι →ₗ[R] LaurentPoly R ι` sending
`w ↦ ∑ i, toralDeriv i (w.coeff i)`. -/
noncomputable def toralDivMap (R ι : Type*) [CommRing R] [Fintype ι] :
    ToralWitt R ι →ₗ[R] LaurentPoly R ι :=
  GeneralizedWitt.divMap (toralDeriv_comm R ι)
/-- Definitional unfolding of `toralDivMap` as `GeneralizedWitt.divMap (toralDeriv_comm R ι)`. -/
theorem toralDivMap_def (R ι : Type*) [CommRing R] [Fintype ι] :
    toralDivMap R ι = GeneralizedWitt.divMap (toralDeriv_comm R ι) := rfl
@[simp, grind =] theorem toralDivMap_apply {R ι : Type*} [CommRing R] [Fintype ι]
    (w : ToralWitt R ι) :
    toralDivMap R ι w = ∑ i : ι, toralDeriv i (w.coeff i) := rfl

/-- Monomial divergence formula `div(x^r d_i) = r_i • x^r`. -/
@[grind =] theorem toralDivMap_gen {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (r : ι → ℤ) (i : ι) :
    toralDivMap R ι (toralWittGen r i) = (r i : R) • laurentMonomial r := by
  rw [toralDivMap_def, toralWittGen_def, GeneralizedWitt.divMap_smul_basisVec, toralDeriv_monomial]

/-- Coefficient of `x^r` in `toralDivMap R ι w` equals `∑ i, (r i : R) * (w.coeff i).coeff r`. -/
theorem coeff_toralDivMap {R ι : Type*} [CommRing R] [Fintype ι] (w : ToralWitt R ι)
    (r : ι → ℤ) :
    (toralDivMap R ι w).coeff r = ∑ i : ι, (r i : R) * (w.coeff i).coeff r := by
  classical
  rw [toralDivMap_apply]
  have hsum : ∀ s : Finset ι,
      (∑ i ∈ s, toralDeriv i (w.coeff i)).coeff r =
        ∑ i ∈ s, (r i : R) * (w.coeff i).coeff r := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, coeff_toralDeriv, ih]
  exact hsum Finset.univ

/-- Leibniz rule `div(a • w) = a * div(w) + ⁅w, a⁆` for `toralDivMap`. -/
theorem toralDivMap_smul {R ι : Type*} [CommRing R] [Fintype ι] (a : LaurentPoly R ι)
    (w : ToralWitt R ι) :
    toralDivMap R ι (a • w) = a * toralDivMap R ι w + ⁅w, a⁆ :=
  GeneralizedWitt.divMap_smul (toralDeriv_comm R ι) a w

/-- `1`-cocycle identity `div ⁅w, z⁆ = ⁅w, div z⁆ - ⁅z, div w⁆` for `toralDivMap`. -/
theorem toralDivMap_lie {R ι : Type*} [CommRing R] [Fintype ι] (w z : ToralWitt R ι) :
    toralDivMap R ι ⁅w, z⁆ = ⁅w, toralDivMap R ι z⁆ - ⁅z, toralDivMap R ι w⁆ :=
  GeneralizedWitt.divMap_lie (toralDeriv_comm R ι) w z

/-- Lie subalgebra `𝒮_ι = { w ∈ ToralWitt R ι | toralDivMap R ι w = 0 }` of divergence-zero vector
fields on the algebraic torus, realized canonically as
`GeneralizedSpecial (toralDeriv_comm R ι)`. -/
noncomputable def ToralSpecial (R ι : Type*) [CommRing R] [Fintype ι] :
    LieSubalgebra R (ToralWitt R ι) :=
  GeneralizedSpecial (toralDeriv_comm R ι)
/-- Identification of `ToralSpecial R ι` with `GeneralizedSpecial (toralDeriv_comm R ι)` (Sec. 4.4,
ll. 1364–1365). -/
theorem toralSpecial_def (R ι : Type*) [CommRing R] [Fintype ι] :
    ToralSpecial R ι = GeneralizedSpecial (toralDeriv_comm R ι) := rfl
@[simp, grind =] theorem mem_toralSpecial_iff {R ι : Type*} [CommRing R] [Fintype ι]
    (w : ToralWitt R ι) :
    w ∈ ToralSpecial R ι ↔ toralDivMap R ι w = 0 := Iff.rfl

end DivergenceAndSubalgebra

/-! ### 2. Explicit generators `d_i`, `d_{ij}(r)`, bracket relations, and spanning identity -/

section GeneratorsAndSpan
variable {R ι : Type*} [CommRing R]

section ZeroAndPairwiseGenerators
variable [Fintype ι]

/-- Over `[Nontrivial R]` and `[Nonempty ι]`, `ToralSpecial R ι` is nonzero. -/
theorem toralSpecial_ne_bot [Nontrivial R] [Nonempty ι] :
    ToralSpecial R ι ≠ ⊥ := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  intro hbot
  have hw : GeneralizedWitt.basisVec (hcomm := toralDeriv_comm R ι) i₀ ∈ ToralSpecial R ι := by
    rw [mem_toralSpecial_iff, toralDivMap_def,
      ← one_smul (LaurentPoly R ι) (GeneralizedWitt.basisVec (hcomm := toralDeriv_comm R ι) i₀),
      GeneralizedWitt.divMap_smul_basisVec, Derivation.map_one_eq_zero]
  rw [hbot, LieSubalgebra.mem_bot] at hw
  have hc := congrArg (fun u : ToralWitt R ι ↦ u.coeff i₀) hw
  simp at hc

/-- Over `[Nontrivial R]` and `[Nonempty ι]`, `ToralSpecial R ι` is not closed under scalar
multiplication by `LaurentPoly R ι`, confirming that `𝒮_ι` is not a Lie–Rinehart subalgebra. -/
theorem toralSpecial_not_closed_under_smul [Nontrivial R] [Nonempty ι] :
    ∃ (a : LaurentPoly R ι) (w : ToralWitt R ι),
      w ∈ ToralSpecial R ι ∧ a • w ∉ ToralSpecial R ι := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hw : GeneralizedWitt.basisVec (hcomm := toralDeriv_comm R ι) i₀ ∈ ToralSpecial R ι := by
    rw [mem_toralSpecial_iff, toralDivMap_def,
      ← one_smul (LaurentPoly R ι) (GeneralizedWitt.basisVec (hcomm := toralDeriv_comm R ι) i₀),
      GeneralizedWitt.divMap_smul_basisVec, Derivation.map_one_eq_zero]
  refine ⟨laurentCoord i₀, GeneralizedWitt.basisVec i₀, hw, fun hmem ↦ ?_⟩
  have hdiv : toralDivMap R ι (laurentCoord i₀ • GeneralizedWitt.basisVec i₀) = 0 := hmem
  have hw0 : toralDivMap R ι (GeneralizedWitt.basisVec i₀) = 0 := hw
  rw [toralDivMap_smul, hw0, mul_zero, zero_add, anchor_toralWitt_coord] at hdiv
  simp only [GeneralizedWitt.coeff_basisVec, ↓reduceIte, one_mul] at hdiv
  exact laurentMonomial_ne_zero _ hdiv

variable [DecidableEq ι]

/-- Every zero-mode toral derivation `d_i = toralWittGen 0 i` lies in `ToralSpecial R ι`. -/
theorem toralWittGen_zero_mem_toralSpecial (i : ι) :
    toralWittGen (R := R) 0 i ∈ ToralSpecial R ι := by
  change toralDivMap R ι (toralWittGen 0 i) = 0
  rw [toralDivMap_gen]
  simp

/-- Bundled zero-mode generator `d_i` in `ToralSpecial R ι`. -/
noncomputable def toralSpecialZeroGen (i : ι) : ToralSpecial R ι :=
  ⟨toralWittGen 0 i, toralWittGen_zero_mem_toralSpecial i⟩

@[simp, grind =] theorem coe_toralSpecialZeroGen (i : ι) :
    (toralSpecialZeroGen (R := R) i : ToralWitt R ι) = GeneralizedWitt.basisVec i :=
  toralWittGen_zero i

end ZeroAndPairwiseGenerators

section PairwiseDefs
variable [DecidableEq ι]

/-- Pairwise divergence-free generator `d_{ij}(r) = r_j • x^r d_i - r_i • x^r d_j` in
`ToralWitt R ι`. -/
noncomputable def toralSpecialGen (r : ι → ℤ) (i j : ι) : ToralWitt R ι :=
  (r j : R) • toralWittGen r i - (r i : R) • toralWittGen r j

/-- Definitional unfolding of `toralSpecialGen`. -/
theorem toralSpecialGen_def (r : ι → ℤ) (i j : ι) :
    toralSpecialGen (R := R) r i j =
      (r j : R) • toralWittGen r i - (r i : R) • toralWittGen r j := rfl

/-- Coordinate formula for `toralSpecialGen r i j`. -/
@[grind =] theorem coeff_toralSpecialGen (r : ι → ℤ) (i j k : ι) :
    (toralSpecialGen (R := R) r i j).coeff k =
      ((if k = i then (r j : R) else 0) - (if k = j then (r i : R) else 0)) •
        laurentMonomial r := by
  rw [toralSpecialGen_def, GeneralizedWitt.coeff_sub, GeneralizedWitt.coeff_smul_R,
    GeneralizedWitt.coeff_smul_R, coeff_toralWittGen, coeff_toralWittGen, sub_smul]
  congr 1 <;> split_ifs <;> simp

@[simp, grind =] theorem toralSpecialGen_self (r : ι → ℤ) (i : ι) :
    toralSpecialGen (R := R) r i i = 0 :=
  sub_self _

/-- Skew-symmetry `d_{ji}(r) = -d_{ij}(r)` in the index pair `(i, j)`. -/
theorem toralSpecialGen_swap (r : ι → ℤ) (i j : ι) :
    toralSpecialGen (R := R) r j i = -toralSpecialGen (R := R) r i j :=
  (neg_sub _ _).symm

@[simp, grind =] theorem toralSpecialGen_zero_left (i j : ι) :
    toralSpecialGen (R := R) 0 i j = 0 := by
  simp [toralSpecialGen_def]

/-- Every `d_{ij}(r) = toralSpecialGen r i j` is divergence-free. -/
theorem toralSpecialGen_mem_toralSpecial [Fintype ι] (r : ι → ℤ) (i j : ι) :
    toralSpecialGen (R := R) r i j ∈ ToralSpecial R ι := by
  change toralDivMap R ι (toralSpecialGen r i j) = 0
  rw [toralSpecialGen_def, map_sub, map_smul, map_smul, toralDivMap_gen, toralDivMap_gen,
    smul_smul, smul_smul, mul_comm (r j : R) (r i : R), sub_self]

/-- Bundled pairwise generator `d_{ij}(r)` inside `ToralSpecial R ι`. -/
noncomputable def toralSpecialElem [Fintype ι] (r : ι → ℤ) (i j : ι) : ToralSpecial R ι :=
  ⟨toralSpecialGen r i j, toralSpecialGen_mem_toralSpecial r i j⟩

@[simp, grind =] theorem coe_toralSpecialElem [Fintype ι] (r : ι → ℤ) (i j : ι) :
    (toralSpecialElem (R := R) r i j : ToralWitt R ι) = toralSpecialGen r i j := rfl

end PairwiseDefs

section Brackets
variable [Fintype ι] [DecidableEq ι]

/-- Bracket relation `[d_k, d_{ij}(r)] = r_k • d_{ij}(r)` in `ToralWitt R ι`. -/
@[grind =] theorem lie_toralWittGen_zero_toralSpecialGen (k i j : ι) (r : ι → ℤ) :
    ⁅toralWittGen (R := R) 0 k, toralSpecialGen (R := R) r i j⁆ =
      (r k : R) • toralSpecialGen (R := R) r i j := by
  have h1 : ⁅toralWittGen (R := R) 0 k, toralWittGen (R := R) r i⁆ =
      (r k : R) • toralWittGen r i := by
    rw [lie_toralWittGen, zero_add, Pi.zero_apply, zero_smul, sub_zero, Int.cast_smul_eq_zsmul]
  have h2 : ⁅toralWittGen (R := R) 0 k, toralWittGen (R := R) r j⁆ =
      (r k : R) • toralWittGen r j := by
    rw [lie_toralWittGen, zero_add, Pi.zero_apply, zero_smul, sub_zero, Int.cast_smul_eq_zsmul]
  rw [toralSpecialGen_def, lie_sub, lie_smul, lie_smul, h1, h2,
    smul_comm (r j : R) (r k : R), smul_comm (r i : R) (r k : R), ← smul_sub]

/-- Subalgebra bracket `[d_k, d_{ij}(r)] = r_k • d_{ij}(r)` in `ToralSpecial R ι`. -/
@[simp, grind =] theorem lie_toralSpecialZeroGen_toralSpecialElem (k i j : ι) (r : ι → ℤ) :
    ⁅toralSpecialZeroGen (R := R) k, toralSpecialElem (R := R) r i j⁆ =
      (r k : R) • toralSpecialElem (R := R) r i j :=
  Subtype.ext <| by
    change ⁅toralWittGen (R := R) 0 k, toralSpecialGen (R := R) r i j⁆ = _
    exact lie_toralWittGen_zero_toralSpecialGen k i j r

/-- Bracket relation
`[d_{ij}(r), d_{pq}(s)] = (r_j s_p) d_{iq}(r+s) - (r_j s_q) d_{ip}(r+s)
  - (r_i s_p) d_{jq}(r+s) + (r_i s_q) d_{jp}(r+s)` in `ToralWitt R ι`. -/
@[simp, grind =] theorem lie_toralSpecialGen (r s : ι → ℤ) (i j p q : ι) :
    ⁅toralSpecialGen (R := R) r i j, toralSpecialGen (R := R) s p q⁆ =
      (r j * s p : R) • toralSpecialGen (r + s) i q -
        (r j * s q : R) • toralSpecialGen (r + s) i p -
        (r i * s p : R) • toralSpecialGen (r + s) j q +
        (r i * s q : R) • toralSpecialGen (r + s) j p := by
  have hc (a k : ι) :
      (toralWittGen (R := R) (r + s) a).coeff k =
        (if k = a then (1 : R) else 0) • laurentMonomial (r + s) := by
    rw [coeff_toralWittGen]; split_ifs <;> simp
  refine GeneralizedWitt.ext (funext fun k ↦ ?_)
  simp only [toralSpecialGen_def, sub_lie, lie_sub, smul_lie, lie_smul, lie_toralWittGen,
    ← Int.cast_smul_eq_zsmul (R := R), Pi.add_apply, Int.cast_add, GeneralizedWitt.coeff_sub,
    GeneralizedWitt.coeff_add, GeneralizedWitt.coeff_smul_R, hc, smul_smul, ← sub_smul,
    ← add_smul]
  refine congrArg (fun c : R ↦ c • laurentMonomial (R := R) (r + s)) ?_
  split_ifs <;> ring

/-- Subalgebra bracket formula for `toralSpecialElem` in `ToralSpecial R ι`. -/
@[simp, grind =] theorem lie_toralSpecialElem (r s : ι → ℤ) (i j p q : ι) :
    ⁅toralSpecialElem (R := R) r i j, toralSpecialElem (R := R) s p q⁆ =
      (r j * s p : R) • toralSpecialElem (r + s) i q -
        (r j * s q : R) • toralSpecialElem (r + s) i p -
        (r i * s p : R) • toralSpecialElem (r + s) j q +
        (r i * s q : R) • toralSpecialElem (r + s) j p :=
  Subtype.ext (lie_toralSpecialGen r s i j p q)

end Brackets
end GeneratorsAndSpan

section CharacteristicZeroSpan
variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

private lemma laurentPoly_eq_sum_of_support_subset {R ι : Type*} [CommSemiring R]
    (f : LaurentPoly R ι) {supp : Finset (ι → ℤ)} (hsupp : f.coeff.support ⊆ supp) :
    f = ∑ r ∈ supp, f.coeff r • laurentMonomial r := by
  classical
  ext s
  have hcoeff : ∀ t : Finset (ι → ℤ),
      (∑ r ∈ t, f.coeff r • laurentMonomial r).coeff s =
        ∑ r ∈ t, f.coeff r * (laurentMonomial (R := R) r).coeff s := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert r t hr ih =>
      rw [Finset.sum_insert hr, Finset.sum_insert hr, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, ih]
  rw [hcoeff]
  by_cases hs : s ∈ supp
  · rw [Finset.sum_eq_single s]
    · simp
    · intro r _ hrs; rw [coeff_laurentMonomial_of_ne hrs, mul_zero]
    · intro hs'; exact (hs' hs).elim
  · have hfs : s ∉ f.coeff.support := fun h ↦ hs (hsupp h)
    rw [Finsupp.notMem_support_iff.mp hfs]
    refine (Finset.sum_eq_zero fun r hr ↦ ?_).symm
    have hrs : r ≠ s := fun h ↦ hs (h ▸ hr)
    rw [coeff_laurentMonomial_of_ne hrs, mul_zero]

/-- Over any field `K` of characteristic zero, `ToralSpecial K ι` is spanned as a `K`-vector space
by `{ d_i | i : ι } ∪ { d_{ij}(r) | r : ι → ℤ, i, j : ι }`. -/
theorem span_toralSpecialGen :
    Submodule.span K
        ({ toralWittGen (R := K) 0 i | i : ι } ∪
          { toralSpecialGen (R := K) r i j | (r : ι → ℤ) (i : ι) (j : ι) }) =
      (ToralSpecial K ι).toSubmodule := by
  let S := Submodule.span K
    ({ toralWittGen (R := K) 0 i | i : ι } ∪
      { toralSpecialGen (R := K) r i j | (r : ι → ℤ) (i : ι) (j : ι) })
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ (⟨i, rfl⟩ | ⟨r, i, j, rfl⟩)
    · exact toralWittGen_zero_mem_toralSpecial i
    · exact toralSpecialGen_mem_toralSpecial r i j
  · intro w hw
    have hdiv : toralDivMap K ι w = 0 := hw
    let supp : Finset (ι → ℤ) := Finset.univ.biUnion fun i : ι ↦ (w.coeff i).coeff.support
    have hw_decomp : w = ∑ r ∈ supp, ∑ i : ι, (w.coeff i).coeff r • toralWittGen (R := K) r i := by
      conv_lhs => rw [GeneralizedWitt.eq_sum_smul_basisVec w]
      have hi (i : ι) :
          w.coeff i • GeneralizedWitt.basisVec (hcomm := toralDeriv_comm K ι) i =
            ∑ r ∈ supp, (w.coeff i).coeff r • toralWittGen (R := K) r i := by
        have hsub : (w.coeff i).coeff.support ⊆ supp :=
          Finset.subset_biUnion_of_mem (fun j : ι ↦ (w.coeff j).coeff.support) (Finset.mem_univ i)
        conv_lhs => rw [laurentPoly_eq_sum_of_support_subset (w.coeff i) hsub]
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [smul_assoc, toralWittGen_def]
      simp_rw [hi]
      exact Finset.sum_comm
    rw [hw_decomp]
    refine sum_mem fun r _ ↦ ?_
    by_cases hr : r = 0
    · subst hr
      exact sum_mem fun i _ ↦
        Submodule.smul_mem S _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
    · obtain ⟨k, hrk⟩ := Function.ne_iff.mp hr
      have hrkK : (r k : K) ≠ 0 := Int.cast_ne_zero.mpr hrk
      have hdiv_r : ∑ i : ι, (w.coeff i).coeff r * (r i : K) = 0 := by
        have h0 := congrArg (fun f : LaurentPoly K ι ↦ f.coeff r) hdiv
        rw [coeff_toralDivMap, AddMonoidAlgebra.coeff_zero] at h0
        simpa [mul_comm] using h0
      have hhomog :
          (r k : K) • (∑ i : ι, (w.coeff i).coeff r • toralWittGen (R := K) r i) =
            ∑ i : ι, (w.coeff i).coeff r • toralSpecialGen (R := K) r i k := by
        simp only [toralSpecialGen_def, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum,
          smul_smul, mul_comm (r k : K)]
        rw [← Finset.sum_smul, hdiv_r, zero_smul, sub_zero]
      have heq :
          (∑ i : ι, (w.coeff i).coeff r • toralWittGen (R := K) r i) =
            (r k : K)⁻¹ • ∑ i : ι, (w.coeff i).coeff r • toralSpecialGen (R := K) r i k := by
        rw [← hhomog, inv_smul_smul₀ hrkK]
      rw [heq]
      refine Submodule.smul_mem S (r k : K)⁻¹ (sum_mem fun i _ ↦ ?_)
      exact Submodule.smul_mem S _ (Submodule.subset_span (Or.inr ⟨r, i, k, rfl⟩))

/-- Intrinsic spanning identity inside `ToralSpecial K ι`: the bundled generators
`toralSpecialZeroGen i` and `toralSpecialElem r i j` span `ToralSpecial K ι` over `K`. -/
theorem span_toralSpecialElem_eq_top :
    Submodule.span K
        (Set.range (toralSpecialZeroGen (R := K) (ι := ι)) ∪
          { toralSpecialElem (R := K) r i j | (r : ι → ℤ) (i : ι) (j : ι) }) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  have hw : (w : ToralWitt K ι) ∈ (ToralSpecial K ι).toSubmodule := w.2
  rw [← span_toralSpecialGen] at hw
  let T := Submodule.span K
    (Set.range (toralSpecialZeroGen (R := K) (ι := ι)) ∪
      { toralSpecialElem (R := K) r i j | (r : ι → ℤ) (i : ι) (j : ι) })
  have hmap : Submodule.span K
      ({ toralWittGen (R := K) 0 i | i : ι } ∪
        { toralSpecialGen (R := K) r i j | (r : ι → ℤ) (i : ι) (j : ι) }) ≤
      T.map (ToralSpecial K ι).incl.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ (⟨i, rfl⟩ | ⟨r, i, j, rfl⟩)
    · exact ⟨toralSpecialZeroGen i, Submodule.subset_span (Or.inl ⟨i, rfl⟩), rfl⟩
    · exact ⟨toralSpecialElem r i j, Submodule.subset_span (Or.inr ⟨r, i, j, rfl⟩), rfl⟩
  obtain ⟨u, hu, huw⟩ := hmap hw
  have heq : u = w := Subtype.ext huw
  exact heq ▸ hu

end CharacteristicZeroSpan

section PositiveCharacteristicSharpness

/-- Sharpness of `[CharZero K]` in `span_toralSpecialGen`: whenever `[Nontrivial R]`,
`[Nonempty ι]`, and a nonzero integer `p : ℤ` maps to `0` in `R` (e.g., `R` of positive
characteristic `p`), `{ d_i } ∪ { d_{ij}(r) }` fails to span `(ToralSpecial R ι).toSubmodule`. -/
theorem span_toralSpecialGen_ne_of_intCast_eq_zero {R ι : Type*} [CommRing R] [Nontrivial R]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {p : ℤ} (hp : p ≠ 0) (hpR : (p : R) = 0) :
    Submodule.span R
        ({ toralWittGen (R := R) 0 i | i : ι } ∪
          { toralSpecialGen (R := R) r i j | (r : ι → ℤ) (i : ι) (j : ι) }) ≠
      (ToralSpecial R ι).toSubmodule := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  intro hspan
  let r₀ : ι → ℤ := Pi.single i₀ p
  have hr₀_ne : r₀ ≠ 0 := fun h0 ↦ hp (by simpa [r₀] using congrFun h0 i₀)
  let w₀ : ToralWitt R ι := toralWittGen r₀ i₀
  have hw₀ : w₀ ∈ (ToralSpecial R ι).toSubmodule := by
    change toralDivMap R ι w₀ = 0
    rw [toralDivMap_gen]
    simp [r₀, hpR]
  rw [← hspan] at hw₀
  let proj : ToralWitt R ι →ₗ[R] R :=
    { toFun := fun u ↦ (u.coeff i₀).coeff r₀
      map_add' := fun u v ↦ by simp
      map_smul' := fun c u ↦ by simp }
  have hvanish : ∀ u ∈ Submodule.span R
      ({ toralWittGen (R := R) 0 i | i : ι } ∪
        { toralSpecialGen (R := R) r i j | (r : ι → ℤ) (i : ι) (j : ι) }), proj u = 0 := by
    intro u hu
    refine Submodule.span_induction ?_ (map_zero proj)
      (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun c _ _ hx ↦ by rw [map_smul, hx, smul_zero]) hu
    rintro _ (⟨i, rfl⟩ | ⟨r, i, j, rfl⟩)
    · change ((toralWittGen (R := R) 0 i).coeff i₀).coeff r₀ = 0
      rw [coeff_toralWittGen]
      split_ifs
      · exact coeff_laurentMonomial_of_ne hr₀_ne.symm
      · simp
    · by_cases hrr₀ : r = r₀
      · subst hrr₀
        have hcast (k : ι) : (r₀ k : R) = 0 := by
          by_cases hk : k = i₀
          · subst hk; simp [r₀, hpR]
          · simp [r₀, Pi.single_eq_of_ne hk]
        have hgen0 : toralSpecialGen (R := R) r₀ i j = 0 := by
          rw [toralSpecialGen_def, hcast j, hcast i, zero_smul, zero_smul, sub_self]
        rw [hgen0, map_zero]
      · change ((toralSpecialGen (R := R) r i j).coeff i₀).coeff r₀ = 0
        rw [coeff_toralSpecialGen, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
          coeff_laurentMonomial_of_ne hrr₀, smul_zero]
  have h0 := hvanish w₀ hw₀
  have h1 : proj w₀ = 1 := by
    change ((toralWittGen (R := R) r₀ i₀).coeff i₀).coeff r₀ = 1
    simp [coeff_toralWittGen]
  exact one_ne_zero (h1.symm.trans h0)

end PositiveCharacteristicSharpness

/-! ### 3. Leibniz pair, `sl_ι`-valued crossed homomorphism, and Shen–Larsson functors -/

section CrossedHomAndShenLarsson
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Leibniz-pair anchor `ToralSpecial R ι →ₗ⁅R⁆ Derivation R (LaurentPoly R ι) (LaurentPoly R ι)`
obtained by restricting the anchor of `ToralWitt R ι`. -/
noncomputable def toralSpecialAnchor (R ι : Type*) [CommRing R] [Fintype ι] :
    ToralSpecial R ι →ₗ⁅R⁆ Derivation R (LaurentPoly R ι) (LaurentPoly R ι) :=
  GeneralizedSpecial.anchor (toralDeriv_comm R ι)
/-- Definitional unfolding of `toralSpecialAnchor`. -/
theorem toralSpecialAnchor_def (R ι : Type*) [CommRing R] [Fintype ι] :
    toralSpecialAnchor R ι = GeneralizedSpecial.anchor (toralDeriv_comm R ι) := rfl
@[simp, grind =] theorem toralSpecialAnchor_apply {R ι : Type*} [CommRing R] [Fintype ι]
    (w : ToralSpecial R ι) (f : LaurentPoly R ι) :
    toralSpecialAnchor R ι w f = ⁅w.1, f⁆ := rfl

/-- Restricted crossed homomorphism `H|_{𝒮_ι} : ToralSpecial R ι → LaurentPoly R ι ⊗[R] sl ι R`. -/
noncomputable def toralSpecialCrossedHom (R ι : Type*) [CommRing R] [Fintype ι] [DecidableEq ι] :
    _root_.LieAlgebra.CrossedHom
      (LeibnizPair.scalarAction (toralSpecialAnchor R ι)
        (_root_.LieAlgebra.SpecialLinear.sl ι R)) :=
  GeneralizedSpecial.crossedHom (toralDeriv_comm R ι)
/-- Definitional unfolding of `toralSpecialCrossedHom`. -/
theorem toralSpecialCrossedHom_def (R ι : Type*) [CommRing R] [Fintype ι] [DecidableEq ι] :
    toralSpecialCrossedHom R ι = GeneralizedSpecial.crossedHom (toralDeriv_comm R ι) := rfl

/-- Postcomposing `toralSpecialCrossedHom R ι` with the inclusion
`LaurentPoly R ι ⊗[R] sl ι R → LaurentPoly R ι ⊗[R] Matrix ι ι R` recovers
`toralWittCrossedHom R ι w.1`. -/
@[simp, grind =] theorem extendScalars_incl_toralSpecialCrossedHom {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (w : ToralSpecial R ι) :
    _root_.LieAlgebra.ExtendScalars.map (AlgHom.id R (LaurentPoly R ι))
        (_root_.LieAlgebra.SpecialLinear.sl ι R).incl
        (toralSpecialCrossedHom R ι w) =
      toralWittCrossedHom R ι w.1 :=
  GeneralizedSpecial.extendScalars_incl_crossedHom (toralDeriv_comm R ι) w

section GeneratorEvaluationsAndSharpness
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Traceless matrix `∑ k, (r_k r_j E_{ki} - r_k r_i E_{kj}) ∈ sl ι R` appearing in
`H|_{𝒮_ι}(d_{ij}(r)) = x^r ⊗ toralSpecialMatrix r i j`. -/
def toralSpecialMatrix (r : ι → ℤ) (i j : ι) : _root_.LieAlgebra.SpecialLinear.sl ι R :=
  ⟨∑ k : ι, ((r k * r j : R) • Matrix.single k i (1 : R) -
      (r k * r i : R) • Matrix.single k j (1 : R)), by
    change Matrix.trace _ = 0
    have htr (a : ι) (c : ι → R) :
        Matrix.trace (∑ k : ι, c k • Matrix.single k a (1 : R)) = c a := by
      rw [Matrix.trace_sum, Finset.sum_eq_single a]
      · simp
      · intro k _ hka; simp [Matrix.trace_single_eq_of_ne _ _ _ hka]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    rw [Finset.sum_sub_distrib, Matrix.trace_sub, htr i (fun k ↦ (r k * r j : R)),
      htr j (fun k ↦ (r k * r i : R)), mul_comm, sub_self]⟩

@[simp, grind =] theorem coe_toralSpecialMatrix (r : ι → ℤ) (i j : ι) :
    (toralSpecialMatrix (R := R) r i j : Matrix ι ι R) =
      ∑ k : ι, ((r k * r j : R) • Matrix.single k i (1 : R) -
        (r k * r i : R) • Matrix.single k j (1 : R)) := rfl

/-- `toralSpecialCrossedHom` vanishes on every zero-mode toral derivation `d_i`. -/
@[simp, grind =] theorem toralSpecialCrossedHom_zeroGen (i : ι) :
    toralSpecialCrossedHom R ι (toralSpecialZeroGen i) = 0 := by
  apply GeneralizedSpecial.extendScalars_sl_incl_injective
    (R := R) (A := LaurentPoly R ι) (ι := ι)
  rw [extendScalars_incl_toralSpecialCrossedHom, map_zero, coe_toralSpecialZeroGen,
    toralWittCrossedHom_def, GeneralizedWitt.crossedHom_basisVec]

/-- Explicit evaluation `H|_{𝒮_ι}(d_{ij}(r)) = x^r ⊗ₜ toralSpecialMatrix r i j`. -/
@[simp, grind =] theorem toralSpecialCrossedHom_elem (r : ι → ℤ) (i j : ι) :
    toralSpecialCrossedHom R ι (toralSpecialElem r i j) =
      laurentMonomial r ⊗ₜ[R] toralSpecialMatrix (R := R) r i j := by
  apply GeneralizedSpecial.extendScalars_sl_incl_injective
    (R := R) (A := LaurentPoly R ι) (ι := ι)
  rw [extendScalars_incl_toralSpecialCrossedHom, _root_.LieAlgebra.ExtendScalars.map_apply_tmul,
    AlgHom.id_apply, LieSubalgebra.coe_incl, coe_toralSpecialElem, toralSpecialGen_def, map_sub,
    map_smul, map_smul, toralWittCrossedHom_gen, toralWittCrossedHom_gen, coe_toralSpecialMatrix,
    TensorProduct.tmul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [TensorProduct.tmul_sub, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_smul, smul_smul,
    mul_comm (r k : R) (r j : R), mul_comm (r k : R) (r i : R)]
  simp [TensorProduct.smul_tmul']

/-- Over `[Nontrivial R]` and `2 ≤ Fintype.card ι` (matching `n ≥ 2` in Section 4.2), the
restricted crossed homomorphism `toralSpecialCrossedHom R ι` is nonzero. -/
theorem toralSpecialCrossedHom_ne_zero [Nontrivial R] (hcard : 2 ≤ Fintype.card ι) :
    toralSpecialCrossedHom R ι ≠ 0 := by
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  intro h0
  let r : ι → ℤ := Pi.single j 1
  have h1 := congrArg (fun t ↦ tensorMatrixEntry j i
      (_root_.LieAlgebra.ExtendScalars.map (AlgHom.id R (LaurentPoly R ι))
        (_root_.LieAlgebra.SpecialLinear.sl ι R).incl t))
    (congrArg (fun H : _root_.LieAlgebra.CrossedHom _ ↦ H (toralSpecialElem r i j)) h0)
  rw [extendScalars_incl_toralSpecialCrossedHom, toralWittCrossedHom_def,
    tensorMatrixEntry_crossedHom, _root_.LieAlgebra.CrossedHom.zero_apply, map_zero,
    map_zero, coe_toralSpecialElem, coeff_toralSpecialGen] at h1
  simp only [↓reduceIte, hij, r, Pi.single_eq_same, Int.cast_one, sub_zero, one_smul,
    toralDeriv_monomial] at h1
  exact laurentMonomial_ne_zero _ h1

/-- Sharpness of the assumption `2 ≤ Fintype.card ι`: when `Fintype.card ι ≤ 1`, `sl ι R` is
subsingleton and `toralSpecialCrossedHom R ι = 0`. -/
theorem toralSpecialCrossedHom_eq_zero_of_card_le_one (hcard : Fintype.card ι ≤ 1) :
    toralSpecialCrossedHom R ι = 0 := by
  have hsl : Subsingleton (_root_.LieAlgebra.SpecialLinear.sl ι R) := by
    refine ⟨fun X Y ↦ Subtype.ext <| Matrix.ext fun i j ↦ ?_⟩
    have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard
    have hij : i = j := Subsingleton.elim i j
    subst hij
    have htr (M : _root_.LieAlgebra.SpecialLinear.sl ι R) : (M : Matrix ι ι R) i i = 0 := by
      have hm : Matrix.trace (M : Matrix ι ι R) = 0 := M.2
      rw [Matrix.trace, Finset.sum_eq_single i] at hm
      · exact hm
      · intro k _ hki; exact (hki (Subsingleton.elim k i)).elim
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [htr X, htr Y]
  ext w
  rw [_root_.LieAlgebra.CrossedHom.zero_apply]
  exact (toralSpecialCrossedHom R ι w).inductionOn
    (fun a X ↦ by rw [Subsingleton.elim X 0, TensorProduct.tmul_zero])
    (fun _ _ ih₁ ih₂ ↦ by rw [ih₁, ih₂, add_zero])

end GeneratorEvaluationsAndSharpness

section ShenLarssonFunctors
variable (R : Type u) (ι : Type v) [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Generalized Shen–Larsson bifunctor
`LieModCat.{u} R (sl ι R) × ARepCat.{u} (toralSpecialAnchor R ι) ⥤
  ARepCat.{u} (toralSpecialAnchor R ι)`. -/
noncomputable def toralSpecialBifunctor :
    LieModCat.{u} R (_root_.LieAlgebra.SpecialLinear.sl ι R) ×
      LeibnizPair.ARepCat.{u} (toralSpecialAnchor R ι) ⥤
        LeibnizPair.ARepCat.{u} (toralSpecialAnchor R ι) :=
  GeneralizedSpecial.shenLarssonBifunctor (toralDeriv_comm R ι)
/-- Definitional unfolding of `toralSpecialBifunctor`. -/
theorem toralSpecialBifunctor_def :
    toralSpecialBifunctor R ι = GeneralizedSpecial.shenLarssonBifunctor (toralDeriv_comm R ι) :=
  rfl
@[simp, grind =] theorem toralSpecialBifunctor_obj
    (V : LieModCat.{u} R (_root_.LieAlgebra.SpecialLinear.sl ι R))
    (M : LeibnizPair.ARepCat.{u} (toralSpecialAnchor R ι)) :
    (toralSpecialBifunctor R ι).obj (V, M) =
      LeibnizPair.ARepCat.of (M.rep.twist (toralSpecialCrossedHom R ι) V) := rfl
@[grind =] theorem toralSpecialBifunctor_map_tmul
    {V V' : LieModCat.{u} R (_root_.LieAlgebra.SpecialLinear.sl ι R)}
    {M M' : LeibnizPair.ARepCat.{u} (toralSpecialAnchor R ι)}
    (f : V ⟶ V') (g : M ⟶ M') (v : V) (m : M) :
    LeibnizPair.ARepCat.Hom.hom
        (M := LeibnizPair.ARepCat.of (M.rep.twist (toralSpecialCrossedHom R ι) V))
        (M' := LeibnizPair.ARepCat.of (M'.rep.twist (toralSpecialCrossedHom R ι) V'))
        ((toralSpecialBifunctor R ι).map ((f, g) : (V, M) ⟶ (V', M')))
        (LeibnizPair.LeibnizTensor.tmul R (LaurentPoly R ι) v m) =
      LeibnizPair.LeibnizTensor.tmul R (LaurentPoly R ι) (f.hom v) (g.hom m) := rfl

/-- Twisting endofunctor on `ARepCat.{u} (toralSpecialAnchor R ι)` for a fixed `sl ι R`-module
`V`. -/
noncomputable def toralSpecialTwistingFunctor
    (V : LieModCat.{u} R (_root_.LieAlgebra.SpecialLinear.sl ι R)) :
    LeibnizPair.ARepCat.{u} (toralSpecialAnchor R ι) ⥤
      LeibnizPair.ARepCat.{u} (toralSpecialAnchor R ι) :=
  GeneralizedSpecial.shenLarssonTwistingFunctor (toralDeriv_comm R ι) V
/-- Definitional unfolding of `toralSpecialTwistingFunctor`. -/
theorem toralSpecialTwistingFunctor_def
    (V : LieModCat.{u} R (_root_.LieAlgebra.SpecialLinear.sl ι R)) :
    toralSpecialTwistingFunctor R ι V =
      GeneralizedSpecial.shenLarssonTwistingFunctor (toralDeriv_comm R ι) V := rfl
@[simp, grind =] theorem toralSpecialTwistingFunctor_obj
    (V : LieModCat.{u} R (_root_.LieAlgebra.SpecialLinear.sl ι R))
    (M : LeibnizPair.ARepCat.{u} (toralSpecialAnchor R ι)) :
    (toralSpecialTwistingFunctor R ι V).obj M =
      LeibnizPair.ARepCat.of (M.rep.twist (toralSpecialCrossedHom R ι) V) := rfl
@[grind =] theorem toralSpecialTwistingFunctor_map_tmul
    (V : LieModCat.{u} R (_root_.LieAlgebra.SpecialLinear.sl ι R))
    {M M' : LeibnizPair.ARepCat.{u} (toralSpecialAnchor R ι)}
    (g : M ⟶ M') (v : V) (m : M) :
    LeibnizPair.ARepCat.Hom.hom
        (M := LeibnizPair.ARepCat.of (M.rep.twist (toralSpecialCrossedHom R ι) V))
        (M' := LeibnizPair.ARepCat.of (M'.rep.twist (toralSpecialCrossedHom R ι) V))
        ((toralSpecialTwistingFunctor R ι V).map g)
        (LeibnizPair.LeibnizTensor.tmul R (LaurentPoly R ι) v m) =
      LeibnizPair.LeibnizTensor.tmul R (LaurentPoly R ι) v (g.hom m) := rfl

end ShenLarssonFunctors

section NaturalShenLarssonFunctor
variable (R ι : Type u) [CommRing R] [Fintype ι] [DecidableEq ι]

/-- **Natural Shen–Larsson functor of divergence-zero type** `ℱ_H^{A_ι}` (Section 4.2, Corollary
4.8, ll. 1231–1236): sends `(V; θ) ∈ LieModCat R (sl ι R)` to
`(V ⊗_R A_ι; (Id ⊞ θ) ∘ ι_H) ∈ ARepCat (toralSpecialAnchor R ι)`. -/
noncomputable def toralSpecialNaturalFunctor :
    LieModCat.{u} R (_root_.LieAlgebra.SpecialLinear.sl ι R) ⥤
      LeibnizPair.ARepCat.{u} (toralSpecialAnchor R ι) :=
  GeneralizedSpecial.shenLarssonNaturalFunctor (toralDeriv_comm R ι)
/-- Definitional unfolding of `toralSpecialNaturalFunctor`. -/
theorem toralSpecialNaturalFunctor_def :
    toralSpecialNaturalFunctor R ι =
      GeneralizedSpecial.shenLarssonNaturalFunctor (toralDeriv_comm R ι) := rfl
@[simp, grind =] theorem toralSpecialNaturalFunctor_obj
    (V : LieModCat.{u} R (_root_.LieAlgebra.SpecialLinear.sl ι R)) :
    (toralSpecialNaturalFunctor R ι).obj V =
      LeibnizPair.ARepCat.of
        ((LeibnizPair.AdmissibleRep.natural (toralSpecialAnchor R ι)).twist
          (toralSpecialCrossedHom R ι) V) := rfl
@[grind =] theorem toralSpecialNaturalFunctor_map_tmul
    {V V' : LieModCat.{u} R (_root_.LieAlgebra.SpecialLinear.sl ι R)}
    (f : V ⟶ V') (v : V) (a : LaurentPoly R ι) :
    LeibnizPair.ARepCat.Hom.hom
        (M := LeibnizPair.ARepCat.of
          ((LeibnizPair.AdmissibleRep.natural (toralSpecialAnchor R ι)).twist
            (toralSpecialCrossedHom R ι) V))
        (M' := LeibnizPair.ARepCat.of
          ((LeibnizPair.AdmissibleRep.natural (toralSpecialAnchor R ι)).twist
            (toralSpecialCrossedHom R ι) V'))
        ((toralSpecialNaturalFunctor R ι).map f)
        (LeibnizPair.LeibnizTensor.tmul R (LaurentPoly R ι) v a) =
      LeibnizPair.LeibnizTensor.tmul R (LaurentPoly R ι) (f.hom v) a := rfl

end NaturalShenLarssonFunctor
end CrossedHomAndShenLarsson

/-! ### 4. Weyl-module restriction and Shen–Larsson functor `ℱ_H^P` -/

section WeylModuleFunctor
attribute [local instance 100] LieRing.ofAssociativeRing

section Restriction
variable {R : Type u} {ι : Type v} [CommRing R] [Fintype ι]
  {P : Type*} [AddCommGroup P] [Module R P] [Module (LaurentPoly R ι) P]
  [IsScalarTower R (LaurentPoly R ι) P]
  (Φ : LaurentWeylAlgebra R ι →ₐ[R] Module.End R P)
  (hΦ : ∀ (a : LaurentPoly R ι) (p : P),
    Φ (_root_.LieRinehartAlgebra.EnvelopingAlgebra.ιA R (LaurentPoly R ι) (ToralWitt R ι) a) p =
      a • p)

/-- Restrict an `A_ι`-extending representation `Φ : LaurentWeylAlgebra R ι →ₐ[R] Module.End R P`
along `ToralSpecial R ι ↪ ToralWitt R ι ↪ LaurentWeylAlgebra R ι` to obtain an admissible
representation `(P; ρ|_{𝒮_ι})` of `toralSpecialAnchor R ι`. -/
noncomputable def weylRepToSpecialAdmissibleRep :
    LeibnizPair.AdmissibleRep (toralSpecialAnchor R ι) P :=
  (weylRepToWittRep Φ hΦ).toAdmissibleRep.compLieHom (ToralSpecial R ι).incl rfl
/-- Definitional unfolding of `weylRepToSpecialAdmissibleRep`. -/
theorem weylRepToSpecialAdmissibleRep_def :
    weylRepToSpecialAdmissibleRep Φ hΦ =
      (weylRepToWittRep Φ hΦ).toAdmissibleRep.compLieHom (ToralSpecial R ι).incl rfl := rfl
@[simp, grind =] theorem weylRepToSpecialAdmissibleRep_apply (w : ToralSpecial R ι) (p : P) :
    weylRepToSpecialAdmissibleRep Φ hΦ w p =
      Φ (_root_.LieRinehartAlgebra.EnvelopingAlgebra.ιL R
        (LaurentPoly R ι) (ToralWitt R ι) w.1) p :=
  weylRepToWittRep_apply Φ hΦ w.1 p
/-- Compatibility between `weylRepToSpecialAdmissibleRep` and `weylRepToWittRep`. -/
theorem weylRepToSpecialAdmissibleRep_eq_weylRepToWittRep (w : ToralSpecial R ι) (p : P) :
    weylRepToSpecialAdmissibleRep Φ hΦ w p = weylRepToWittRep Φ hΦ w.1 p := rfl

end Restriction

section Functor
variable {R : Type u} {ι : Type v} [CommRing R] [Fintype ι] [DecidableEq ι]
  {P : Type u} [AddCommGroup P] [Module R P] [Module (LaurentPoly R ι) P]
  [IsScalarTower R (LaurentPoly R ι) P]
  (Φ : LaurentWeylAlgebra R ι →ₐ[R] Module.End R P)
  (hΦ : ∀ (a : LaurentPoly R ι) (p : P),
    Φ (_root_.LieRinehartAlgebra.EnvelopingAlgebra.ιA R (LaurentPoly R ι) (ToralWitt R ι) a) p =
      a • p)

/-- **Generalized Shen–Larsson Weyl functor of divergence-zero type** `ℱ_H^P` (Section 4.2,
Corollary 4.10, ll. 1246–1252): for an `A_ι`-extending representation `(P; Φ)` of
`LaurentWeylAlgebra R ι`, sends `(V; θ) ∈ LieModCat.{u} R (sl ι R)` to
`(V ⊗_R P; (ρ|_{𝒮_ι} ⊞ θ) ∘ ι_H) ∈ ARepCat.{u} (toralSpecialAnchor R ι)`. -/
noncomputable def toralSpecialWeylFunctor :
    LieModCat.{u} R (_root_.LieAlgebra.SpecialLinear.sl ι R) ⥤
      LeibnizPair.ARepCat.{u} (toralSpecialAnchor R ι) :=
  let _ := LeibnizPair.leibnizShenLarssonLeftAction (toralSpecialCrossedHom R ι)
  MonoidalCategory.MonoidalLeftAction.actionRight
    (C := LieModCat.{u} R (_root_.LieAlgebra.SpecialLinear.sl ι R))
    (LeibnizPair.ARepCat.of (weylRepToSpecialAdmissibleRep Φ hΦ))
/-- Definitional unfolding of `toralSpecialWeylFunctor` via `leibnizShenLarssonLeftAction`. -/
theorem toralSpecialWeylFunctor_def :
    toralSpecialWeylFunctor Φ hΦ =
      let _ := LeibnizPair.leibnizShenLarssonLeftAction (toralSpecialCrossedHom R ι)
      MonoidalCategory.MonoidalLeftAction.actionRight
        (C := LieModCat.{u} R (_root_.LieAlgebra.SpecialLinear.sl ι R))
        (LeibnizPair.ARepCat.of (weylRepToSpecialAdmissibleRep Φ hΦ)) := rfl
@[simp, grind =] theorem toralSpecialWeylFunctor_obj
    (V : LieModCat.{u} R (_root_.LieAlgebra.SpecialLinear.sl ι R)) :
    (toralSpecialWeylFunctor Φ hΦ).obj V =
      LeibnizPair.ARepCat.of
        ((weylRepToSpecialAdmissibleRep Φ hΦ).twist (toralSpecialCrossedHom R ι) V) := rfl
@[grind =] theorem toralSpecialWeylFunctor_map_tmul
    {V V' : LieModCat.{u} R (_root_.LieAlgebra.SpecialLinear.sl ι R)}
    (ψ : V ⟶ V') (v : V) (p : P) :
    LeibnizPair.ARepCat.Hom.hom
        (M := LeibnizPair.ARepCat.of
          ((weylRepToSpecialAdmissibleRep Φ hΦ).twist (toralSpecialCrossedHom R ι) V))
        (M' := LeibnizPair.ARepCat.of
          ((weylRepToSpecialAdmissibleRep Φ hΦ).twist (toralSpecialCrossedHom R ι) V'))
        ((toralSpecialWeylFunctor Φ hΦ).map ψ)
        (LeibnizPair.LeibnizTensor.tmul R (LaurentPoly R ι) v p) =
      LeibnizPair.LeibnizTensor.tmul R (LaurentPoly R ι) (ψ.hom v) p := rfl

end Functor

section PolynomialWeylInstance
variable (R ι : Type u) [CommRing R] [Fintype ι]

/-- Canonical `LaurentWeylAlgebra R ι`-representation on `P = LaurentPoly R ι` induced by the
natural representation `(A_ι; α)` of `ToralWitt R ι`. -/
noncomputable def laurentPolyWeylRep :
    LaurentWeylAlgebra R ι →ₐ[R] Module.End R (LaurentPoly R ι) :=
  (WeakRep.repEquivEnvelopingAlgHom
    ⟨WeakRep.natural R (LaurentPoly R ι) (ToralWitt R ι), WeakRep.isRep_natural⟩).1

/-- `laurentPolyWeylRep R ι` extends scalar multiplication by `LaurentPoly R ι`. -/
theorem laurentPolyWeylRep_ιA (a b : LaurentPoly R ι) :
    laurentPolyWeylRep R ι
      (_root_.LieRinehartAlgebra.EnvelopingAlgebra.ιA R
        (LaurentPoly R ι) (ToralWitt R ι) a) b = a • b :=
  (WeakRep.repEquivEnvelopingAlgHom
    ⟨WeakRep.natural R (LaurentPoly R ι) (ToralWitt R ι), WeakRep.isRep_natural⟩).2 a b

/-- Restricting `laurentPolyWeylRep R ι` to `ToralSpecial R ι` recovers the natural admissible
representation `AdmissibleRep.natural (toralSpecialAnchor R ι)`. -/
@[simp, grind =] theorem weylRepToSpecialAdmissibleRep_laurentPolyWeylRep :
    weylRepToSpecialAdmissibleRep (laurentPolyWeylRep R ι) (laurentPolyWeylRep_ιA R ι) =
      LeibnizPair.AdmissibleRep.natural (toralSpecialAnchor R ι) := by
  ext w b
  simp [laurentPolyWeylRep]

/-- Specializing `toralSpecialWeylFunctor` to `laurentPolyWeylRep` recovers
`toralSpecialNaturalFunctor` directly as a functor (Remark 4.11, ll. 1254–1256). -/
@[simp, grind =] theorem toralSpecialWeylFunctor_laurentPolyWeylRep [DecidableEq ι] :
    toralSpecialWeylFunctor (laurentPolyWeylRep R ι) (laurentPolyWeylRep_ιA R ι) =
      toralSpecialNaturalFunctor R ι := by
  rw [toralSpecialWeylFunctor_def, weylRepToSpecialAdmissibleRep_laurentPolyWeylRep]
  rfl

/-- Object-level specialization of `toralSpecialWeylFunctor_laurentPolyWeylRep`. -/
theorem toralSpecialWeylFunctor_laurentPolyWeylRep_obj [DecidableEq ι]
    (V : LieModCat.{u} R (_root_.LieAlgebra.SpecialLinear.sl ι R)) :
    (toralSpecialWeylFunctor (laurentPolyWeylRep R ι) (laurentPolyWeylRep_ιA R ι)).obj V =
      (toralSpecialNaturalFunctor R ι).obj V := by
  rw [toralSpecialWeylFunctor_laurentPolyWeylRep]

end PolynomialWeylInstance
end WeylModuleFunctor

end Papers.arxiv_1908_02549

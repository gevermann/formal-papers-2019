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

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_1908_02549.GeneralizedCartan
public import Papers.arxiv_1908_02549.TorusWitt

/-!
# Toral Hamiltonian Cartan-Type Lie Algebras, Shen–Larsson Functors, and Section 4.3 Note

This module formalizes Section 4.3 (ll. 1258–1298) and the toral specialization remark of
Section 4.4 (l. 1392) of Y. Pei, Y. Sheng, R. Tang, and K. Zhao, *Actions of monoidal categories
and representations of Cartan type Lie algebras* (`arXiv:1908.02549v3`), over arbitrary commutative
rings `R` and any finite index type `ι` (`[Fintype ι] [DecidableEq ι]`, specializing directly to
`Fin n`), together with genuine-carrier counterexamples over `ℂ` (`ι = Fin 1`, `n = 1`) for the
notation slip on line 1261:

1. **Toral Hamiltonian algebra `ToralHamiltonian R ι` and generators `toralHamiltonianGen`**
   (Sec. 4.3, ll. 1259–1271; Sec. 4.4, l. 1392): realizing `ℋ_n` on the `2n`-torus `ι ⊕ ι` as
   `GeneralizedHamiltonian (toralDeriv_comm R (ι ⊕ ι))`, defining the repaired toral Hamiltonian
   generators `h(r) = ∑ i, (r_{n+i} x^r d_i - r_i x^r d_{n+i})`, proving
   `toralHamiltonianGen r = -hamiltonianMap _ (laurentMonomial r)`, the `R`-module spanning
   identity `span_toralHamiltonianGen` over every commutative ring `R`, the Lie bracket identity
   `lie_toralHamiltonianGen`, the Leibniz pair anchor `toralHamiltonianAnchor`, and non-closure of
   `ToralHamiltonian R ι` under `LaurentPoly R (ι ⊕ ι)`-scalar multiplication.
2. **Symplectic block matrix formula and Shen–Larsson functors** (Sec. 4.3, ll. 1272–1294,
   Cor. 4.12 `\label{cor-5.12}`): explicit `2n × 2n` symplectic block matrix
   `toralHamiltonianMatrix r ∈ sp ι R`, restricted crossed homomorphism
   `toralHamiltonianCrossedHom R ι`, exact monomial evaluation
   `toralHamiltonianCrossedHom_gen` (`H(h(r)) = x^r ⊗ₜ toralHamiltonianSpElem r`), and induced
   `MonoidalLeftAction`, bifunctor, twisting functor, and natural functor `ℱ_H^{A_{2n}}` with
   pure-tensor action formulas and `[Nontrivial R] [Nonempty ι]` non-vacuity witnesses.
3. **Genuine-carrier counterexamples for Section 4.3 line 1261** (`rawToralHamiltonianGen`):
   formalizing the literal printed formula `h_raw(r) = ∑ i, (r_{n+i} x^r ∂_i - r_i x^r ∂_{n+i})`
   in `ToralWitt ℂ (Fin 1 ⊕ Fin 1)` (`n = 1`) and proving that it violates the bracket formula of
   line 1268, fails to span a Lie subalgebra of `𝒲_2` (refuting line 1265), and fails to map into
   `sp_2 ⊗ A_2` under both `toralWittCrossedHom` and `partialTransportedCrossedHom` (refuting
   lines 1274–1285).

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1908_02549.ToralHamiltonian`,
  `Papers.arxiv_1908_02549.toralHamiltonianGen`,
  `Papers.arxiv_1908_02549.toralHamiltonianGenElem`,
  `Papers.arxiv_1908_02549.toralHamiltonianGen_eq_neg_hamiltonianMap`,
  `Papers.arxiv_1908_02549.span_toralHamiltonianGen`,
  `Papers.arxiv_1908_02549.lie_toralHamiltonianGen`,
  `Papers.arxiv_1908_02549.toralHamiltonianAnchor`,
  `Papers.arxiv_1908_02549.toralHamiltonian_ne_bot`,
  `Papers.arxiv_1908_02549.toralHamiltonian_not_closed_under_smul`
- `Papers.arxiv_1908_02549.toralHamiltonianMatrix`,
  `Papers.arxiv_1908_02549.toralHamiltonianMatrix_mem_sp`,
  `Papers.arxiv_1908_02549.toralHamiltonianSpElem`,
  `Papers.arxiv_1908_02549.toralHamiltonianCrossedHom`,
  `Papers.arxiv_1908_02549.toralHamiltonianCrossedHom_gen`,
  `Papers.arxiv_1908_02549.toralHamiltonianCrossedHom_ne_zero`,
  `Papers.arxiv_1908_02549.toralHamiltonianLeftAction`,
  `Papers.arxiv_1908_02549.toralHamiltonianBifunctor`,
  `Papers.arxiv_1908_02549.toralHamiltonianTwistingFunctor`,
  `Papers.arxiv_1908_02549.toralHamiltonianNaturalFunctor`
- `Papers.arxiv_1908_02549.toralWittEquivDer_toralWittGen_sub_single`,
  `Papers.arxiv_1908_02549.rawToralHamiltonianGen`,
  `Papers.arxiv_1908_02549.toralWittEquivDer_rawToralHamiltonianGen`,
  `Papers.arxiv_1908_02549.rawToralHamiltonianGen_bracket_formula_counterexample`,
  `Papers.arxiv_1908_02549.rawToralHamiltonianGen_span_not_lie_closed_counterexample`,
  `Papers.arxiv_1908_02549.rawToralHamiltonianGen_crossedHom_not_mem_sp_counterexample`,
  `Papers.arxiv_1908_02549.rawToralHamiltonianGen_partialCrossedHom_not_mem_sp_counterexample`

## Source correspondence

- Toral Hamiltonian Lie algebra `ℋ_n`, generators `h(r)`, bracket, Leibniz pair, and non-`A_{2n}`
  module property (Sec. 4.3, ll. 1259–1271; Sec. 4.4, l. 1392): `ToralHamiltonian`,
  `toralHamiltonianGen`, `toralHamiltonianGenElem`, `toralHamiltonianGen_eq_neg_hamiltonianMap`,
  `span_toralHamiltonianGen`, `lie_toralHamiltonianGen`, `toralHamiltonianAnchor`,
  `toralWittEquivDer_comp_incl`, `toralHamiltonian_ne_bot`,
  `toralHamiltonian_not_closed_under_smul`.
- Symplectic crossed homomorphism `H|_{ℋ_n}` and displayed `2n × 2n` block matrix formula
  (Sec. 4.3, ll. 1272–1286): `toralHamiltonianMatrix`, `toralHamiltonianMatrix_inl`,
  `toralHamiltonianMatrix_inr`, `toralHamiltonianMatrix_mem_sp`, `toralHamiltonianSpElem`,
  `toralHamiltonianCrossedHom`, `toralHamiltonianCrossedHom_gen`,
  `toralHamiltonianCrossedHom_ne_zero`.
- Corollary 4.12 (`\label{cor-5.12}`, ll. 1288–1294): `toralHamiltonianNaturalFunctor`,
  `toralHamiltonianBifunctor`, `toralHamiltonianTwistingFunctor`, `toralHamiltonianLeftAction`,
  `toralHamiltonianNaturalFunctor_gen_tmul`, `toralHamiltonianNaturalFunctor_adjoint_ne_untwisted`.

## Formalization notes

- **Section 4.3, line 1261 (`arXiv:1908.02549v3`)**: The displayed generator
  `h(r) = ∑_{i=1}^n (r_{n+i} x^r ∂_i - r_i x^r ∂_{n+i})` writes partial derivations `∂_i, ∂_{n+i}`
  instead of the toral derivations `d_i = x_i ∂_i, d_{n+i} = x_{n+i} ∂_{n+i}` (contrast Section 4.4,
  line 1392, which specifies `Δ = Span_ℂ{x_1 ∂_1, ..., x_{2n} ∂_{2n}}`). Over the paper's ground
  field `ℂ` with `n = 1` (`ι = Fin 1`), the literal `∂_i`-expression `rawToralHamiltonianGen`
  violates the bracket formula of line 1268
  (`rawToralHamiltonianGen_bracket_formula_counterexample`), its `ℂ`-span is not closed under the
  Lie bracket of `𝒲_2` (`rawToralHamiltonianGen_span_not_lie_closed_counterexample`), and its image
  under `H` does not lie in `sp_2 ⊗ A_2`
  (`rawToralHamiltonianGen_crossedHom_not_mem_sp_counterexample`). Replacing `∂_i, ∂_{n+i}` by
  `d_i, d_{n+i}` (`toralHamiltonianGen`) restores all claims of Section 4.3 over every commutative
  ring `R` and simultaneously matches Section 4.4, line 1392. (Line 1270 also contains a benign
  subscript slip writing `A_n` instead of `A_{2n}` in the Leibniz-pair tuple
  `(A_{2n}, ℋ_n, [·,·]_{𝒲_{2n}}, Id)`.)
-/

@[expose] public section

namespace Papers.arxiv_1908_02549

universe u v

open CategoryTheory _root_.Papers.arxiv_1908_02549.LieRinehartAlgebra
open _root_.LieRinehartRing _root_.LieRinehartAlgebra _root_.LieAlgebra
open scoped TensorProduct _root_.LieRinehartAlgebra

/-! ### 1. Toral Hamiltonian Lie subalgebra `ToralHamiltonian` and generators `h(r)` -/

/-- Lie subalgebra `ℋ_ι ⊆ 𝒲_{ι ⊕ ι}` of Hamiltonian vector fields on the even-dimensional torus
with coordinate algebra `LaurentPoly R (ι ⊕ ι)`, realized as
`GeneralizedHamiltonian (toralDeriv_comm R (ι ⊕ ι))`. -/
noncomputable def ToralHamiltonian (R ι : Type*) [CommRing R] [Fintype ι] [DecidableEq ι] :
    LieSubalgebra R (ToralWitt R (ι ⊕ ι)) :=
  GeneralizedHamiltonian (toralDeriv_comm R (ι ⊕ ι))

section HamiltonianGenerators
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Definitional unfolding of `ToralHamiltonian` as `GeneralizedHamiltonian` for toral derivations
on `ι ⊕ ι`. -/
theorem ToralHamiltonian_def :
    ToralHamiltonian R ι = GeneralizedHamiltonian (toralDeriv_comm R (ι ⊕ ι)) := rfl

@[simp, grind =] theorem mem_toralHamiltonian_iff (w : ToralWitt R (ι ⊕ ι)) :
    w ∈ ToralHamiltonian R ι ↔
      ∃ a : LaurentPoly R (ι ⊕ ι),
        GeneralizedWitt.hamiltonianMap (toralDeriv_comm R (ι ⊕ ι)) a = w :=
  Iff.rfl

/-- Every toral Hamiltonian vector field has divergence zero with respect to `toralDeriv`. -/
theorem toralHamiltonian_le_generalizedSpecial :
    ToralHamiltonian R ι ≤ GeneralizedSpecial (toralDeriv_comm R (ι ⊕ ι)) :=
  GeneralizedHamiltonian.le_generalizedSpecial (toralDeriv_comm R (ι ⊕ ι))

/-- Toral Hamiltonian monomial generator
`h(r) = ∑ i, (r_{inr i} • x^r d_{inl i} - r_{inl i} • x^r d_{inr i})` in `ToralWitt R (ι ⊕ ι)`. -/
noncomputable def toralHamiltonianGen (r : ι ⊕ ι → ℤ) : ToralWitt R (ι ⊕ ι) :=
  ∑ i : ι, ((r (.inr i) : R) • toralWittGen r (.inl i) -
    (r (.inl i) : R) • toralWittGen r (.inr i))

/-- Definitional unfolding of `toralHamiltonianGen`. -/
theorem toralHamiltonianGen_def (r : ι ⊕ ι → ℤ) :
    toralHamiltonianGen (R := R) r =
      ∑ i : ι, ((r (.inr i) : R) • toralWittGen r (.inl i) -
        (r (.inl i) : R) • toralWittGen r (.inr i)) := rfl

/-- Identification `toralHamiltonianGen r = -hamiltonianMap (laurentMonomial r)` connecting the
explicit toral generator `h(r)` with the generalized Hamiltonian map `D(x^r)`. -/
theorem toralHamiltonianGen_eq_neg_hamiltonianMap (r : ι ⊕ ι → ℤ) :
    toralHamiltonianGen (R := R) r =
      -GeneralizedWitt.hamiltonianMap (toralDeriv_comm R (ι ⊕ ι)) (laurentMonomial r) := by
  rw [toralHamiltonianGen_def, GeneralizedWitt.hamiltonianMap_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toralDeriv_monomial, toralDeriv_monomial, smul_assoc, smul_assoc, ← toralWittGen_def,
    ← toralWittGen_def, neg_sub]

/-- Applying `GeneralizedWitt.hamiltonianMap` for `toralDeriv` to `laurentMonomial r` yields
`-toralHamiltonianGen r`. -/
@[simp, grind =] theorem hamiltonianMap_laurentMonomial (r : ι ⊕ ι → ℤ) :
    GeneralizedWitt.hamiltonianMap (toralDeriv_comm R (ι ⊕ ι)) (laurentMonomial r) =
      -toralHamiltonianGen (R := R) r := by
  rw [toralHamiltonianGen_eq_neg_hamiltonianMap, neg_neg]

@[simp, grind =] theorem coeff_toralHamiltonianGen_inl (r : ι ⊕ ι → ℤ) (i : ι) :
    (toralHamiltonianGen (R := R) r).coeff (.inl i) = (r (.inr i) : R) • laurentMonomial r := by
  rw [toralHamiltonianGen_eq_neg_hamiltonianMap, GeneralizedWitt.coeff_neg,
    GeneralizedWitt.coeff_hamiltonianMap_inl, neg_neg, toralDeriv_monomial]

@[simp, grind =] theorem coeff_toralHamiltonianGen_inr (r : ι ⊕ ι → ℤ) (i : ι) :
    (toralHamiltonianGen (R := R) r).coeff (.inr i) = -((r (.inl i) : R) • laurentMonomial r) := by
  rw [toralHamiltonianGen_eq_neg_hamiltonianMap, GeneralizedWitt.coeff_neg,
    GeneralizedWitt.coeff_hamiltonianMap_inr, toralDeriv_monomial]

@[simp, grind =] theorem toralHamiltonianGen_zero :
    toralHamiltonianGen (R := R) (0 : ι ⊕ ι → ℤ) = 0 := by
  ext p; rcases p with i | i <;> simp

/-- Every generator `toralHamiltonianGen r` belongs to `ToralHamiltonian R ι`. -/
theorem toralHamiltonianGen_mem (r : ι ⊕ ι → ℤ) :
    toralHamiltonianGen (R := R) r ∈ ToralHamiltonian R ι :=
  ⟨-laurentMonomial r, by rw [map_neg, hamiltonianMap_laurentMonomial, neg_neg]⟩

/-- Bundled generator `h(r)` as an element of `ToralHamiltonian R ι`. -/
noncomputable def toralHamiltonianGenElem (r : ι ⊕ ι → ℤ) : ToralHamiltonian R ι :=
  ⟨toralHamiltonianGen r, toralHamiltonianGen_mem r⟩

@[simp, grind =] theorem coe_toralHamiltonianGenElem (r : ι ⊕ ι → ℤ) :
    (toralHamiltonianGenElem (R := R) r : ToralWitt R (ι ⊕ ι)) = toralHamiltonianGen r := rfl

@[simp, grind =] theorem toralHamiltonianGenElem_zero :
    toralHamiltonianGenElem (R := R) (0 : ι ⊕ ι → ℤ) = 0 := by
  ext p; simp

/-- Over every commutative ring `R`, the `R`-submodule `(ToralHamiltonian R ι).toSubmodule` equals
the `R`-linear span of `{ toralHamiltonianGen r | r : ι ⊕ ι → ℤ }`. -/
theorem span_toralHamiltonianGen :
    Submodule.span R (Set.range (toralHamiltonianGen (R := R) (ι := ι))) =
      (ToralHamiltonian R ι).toSubmodule := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨r, rfl⟩
    exact toralHamiltonianGen_mem r
  · rintro _ ⟨f, rfl⟩
    refine AddMonoidAlgebra.induction_linear f
      (by rw [map_zero]; exact zero_mem _)
      (fun g₁ g₂ hg₁ hg₂ ↦ by rw [map_add]; exact add_mem hg₁ hg₂)
      fun r c ↦ ?_
    rw [single_eq_smul_laurentMonomial, LinearMap.map_smul, hamiltonianMap_laurentMonomial,
      smul_neg, ← neg_smul]
    exact Submodule.smul_mem _ (-c) (Submodule.subset_span ⟨r, rfl⟩)

/-- Lie bracket of toral Hamiltonian generators:
`[h(r), h(s)] = (∑ i, (r_{n+i} s_i - s_{n+i} r_i)) • h(r + s)` in `ToralWitt R (ι ⊕ ι)`. -/
@[simp, grind =] theorem lie_toralHamiltonianGen (r s : ι ⊕ ι → ℤ) :
    ⁅toralHamiltonianGen (R := R) r, toralHamiltonianGen (R := R) s⁆ =
      (∑ i : ι, (r (.inr i) * s (.inl i) - s (.inr i) * r (.inl i) : R)) •
        toralHamiltonianGen (R := R) (r + s) := by
  have hpb :
      GeneralizedWitt.poissonBracket (toralDeriv (R := R)) (laurentMonomial (R := R) r)
        (laurentMonomial (R := R) s) =
      (∑ i : ι, (r (.inl i) * s (.inr i) - r (.inr i) * s (.inl i) : R)) •
        laurentMonomial (R := R) (r + s) := by
    rw [GeneralizedWitt.poissonBracket_def, Finset.sum_smul, laurentMonomial_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [toralDeriv_monomial, toralDeriv_monomial, toralDeriv_monomial, toralDeriv_monomial,
      smul_mul_smul_comm, smul_mul_smul_comm, ← sub_smul]
  rw [toralHamiltonianGen_eq_neg_hamiltonianMap r, toralHamiltonianGen_eq_neg_hamiltonianMap s,
    neg_lie, lie_neg, neg_neg, GeneralizedWitt.lie_hamiltonianMap, hpb, LinearMap.map_smul,
    hamiltonianMap_laurentMonomial, smul_neg, ← neg_smul, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Lie bracket of bundled generators `toralHamiltonianGenElem` inside `ToralHamiltonian R ι`. -/
@[simp, grind =] theorem lie_toralHamiltonianGenElem (r s : ι ⊕ ι → ℤ) :
    ⁅toralHamiltonianGenElem (R := R) r, toralHamiltonianGenElem (R := R) s⁆ =
      (∑ i : ι, (r (.inr i) * s (.inl i) - s (.inr i) * r (.inl i) : R)) •
        toralHamiltonianGenElem (R := R) (r + s) :=
  Subtype.ext (lie_toralHamiltonianGen r s)

variable (R ι) in
/-- Leibniz-pair anchor `ToralHamiltonian R ι →ₗ⁅R⁆ Derivation R (LaurentPoly R (ι ⊕ ι)) _`
obtained by restricting the Lie–Rinehart anchor of `ToralWitt R (ι ⊕ ι)`. -/
noncomputable def toralHamiltonianAnchor :
    ToralHamiltonian R ι →ₗ⁅R⁆
      Derivation R (LaurentPoly R (ι ⊕ ι)) (LaurentPoly R (ι ⊕ ι)) :=
  GeneralizedHamiltonian.anchor (toralDeriv_comm R (ι ⊕ ι))

/-- Definitional unfolding of `toralHamiltonianAnchor`. -/
theorem toralHamiltonianAnchor_def :
    toralHamiltonianAnchor R ι = GeneralizedHamiltonian.anchor (toralDeriv_comm R (ι ⊕ ι)) := rfl

@[simp, grind =] theorem toralHamiltonianAnchor_apply (w : ToralHamiltonian R ι)
    (a : LaurentPoly R (ι ⊕ ι)) :
    toralHamiltonianAnchor R ι w a = ⁅w.1, a⁆ := rfl

/-- Under `toralWittEquivDer`, the inclusion `ToralHamiltonian R ι ↪ ToralWitt R (ι ⊕ ι)` coincides
with `toralHamiltonianAnchor R ι`. -/
theorem toralWittEquivDer_comp_incl :
    (toralWittEquivDer (R := R) (ι := ι ⊕ ι)).toLieEquiv.toLieHom.comp
      (ToralHamiltonian R ι).incl = toralHamiltonianAnchor R ι := by
  ext w a; rfl

/-- Over `[Nontrivial R]` and `[Nonempty ι]`, `ToralHamiltonian R ι` is nontrivial. -/
theorem toralHamiltonian_ne_bot [Nontrivial R] [Nonempty ι] :
    ToralHamiltonian R ι ≠ ⊥ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  intro hbot
  let r₀ : ι ⊕ ι → ℤ := Pi.single (.inr i₀) 1
  have hmem : toralHamiltonianGen (R := R) r₀ ∈ ToralHamiltonian R ι :=
    toralHamiltonianGen_mem r₀
  rw [hbot, LieSubalgebra.mem_bot] at hmem
  have hc := congrArg (fun w : ToralWitt R (ι ⊕ ι) ↦ w.coeff (.inl i₀)) hmem
  simp only [coeff_toralHamiltonianGen_inl, GeneralizedWitt.coeff_zero, r₀, Pi.single_eq_same,
    Int.cast_one, one_smul] at hc
  exact laurentMonomial_ne_zero r₀ hc

/-- Over `[Nontrivial R]` and `[Nonempty ι]`, `ToralHamiltonian R ι` is not closed under scalar
multiplication by `LaurentPoly R (ι ⊕ ι)` (and hence is not a Lie–Rinehart subalgebra). -/
theorem toralHamiltonian_not_closed_under_smul [Nontrivial R] [Nonempty ι] :
    ∃ (a : LaurentPoly R (ι ⊕ ι)) (w : ToralWitt R (ι ⊕ ι)),
      w ∈ ToralHamiltonian R ι ∧ a • w ∉ ToralHamiltonian R ι := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let r₀ : ι ⊕ ι → ℤ := Pi.single (.inr i₀) 1
  let w : ToralWitt R (ι ⊕ ι) := toralHamiltonianGen r₀
  let a : LaurentPoly R (ι ⊕ ι) := laurentCoord (.inl i₀)
  refine ⟨a, w, toralHamiltonianGen_mem r₀, fun hmem ↦ ?_⟩
  have hdiv : GeneralizedWitt.divMap (toralDeriv_comm R (ι ⊕ ι)) (a • w) = 0 :=
    toralHamiltonian_le_generalizedSpecial hmem
  have hwdiv : GeneralizedWitt.divMap (toralDeriv_comm R (ι ⊕ ι)) w = 0 :=
    toralHamiltonian_le_generalizedSpecial (toralHamiltonianGen_mem r₀)
  rw [GeneralizedWitt.divMap_smul, hwdiv, mul_zero, zero_add,
    show a = laurentCoord (.inl i₀) from rfl, anchor_toralWitt_coord] at hdiv
  simp only [w, coeff_toralHamiltonianGen_inl, r₀, Pi.single_eq_same, Int.cast_one, one_smul,
    laurentCoord_eq_monomial_single, ← laurentMonomial_add] at hdiv
  exact laurentMonomial_ne_zero _ hdiv

end HamiltonianGenerators

/-! ### 2. Symplectic block matrix formula and Shen–Larsson functors -/

section SymplecticCrossedHom
attribute [local instance 100] LieRing.ofAssociativeRing

section MatrixFormula
variable {R ι : Type*} [CommRing R]

/-- Explicit `(ι ⊕ ι) × (ι ⊕ ι)` symplectic block matrix associated to an exponent vector
`r : ι ⊕ ι → ℤ`, with left columns `r_p r_{inr j}` and right columns `-r_p r_{inl j}`. -/
def toralHamiltonianMatrix (r : ι ⊕ ι → ℤ) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  Matrix.of fun p q ↦ match q with
    | .inl j => (r p * r (.inr j) : R)
    | .inr j => -((r p * r (.inl j) : R))

/-- Definitional unfolding of `toralHamiltonianMatrix`. -/
theorem toralHamiltonianMatrix_def (r : ι ⊕ ι → ℤ) :
    toralHamiltonianMatrix (R := R) r =
      Matrix.of fun p q ↦ match q with
        | .inl j => (r p * r (.inr j) : R)
        | .inr j => -((r p * r (.inl j) : R)) := rfl

@[simp, grind =] theorem toralHamiltonianMatrix_inl (r : ι ⊕ ι → ℤ) (p : ι ⊕ ι) (j : ι) :
    toralHamiltonianMatrix (R := R) r p (.inl j) = (r p * r (.inr j) : R) := rfl

@[simp, grind =] theorem toralHamiltonianMatrix_inr (r : ι ⊕ ι → ℤ) (p : ι ⊕ ι) (j : ι) :
    toralHamiltonianMatrix (R := R) r p (.inr j) = -((r p * r (.inl j) : R)) := rfl

variable [Fintype ι] [DecidableEq ι]

/-- For every `r : ι ⊕ ι → ℤ`, `toralHamiltonianMatrix r` belongs to the symplectic Lie subalgebra
`LieAlgebra.Symplectic.sp ι R`. -/
theorem toralHamiltonianMatrix_mem_sp (r : ι ⊕ ι → ℤ) :
    toralHamiltonianMatrix (R := R) r ∈ _root_.LieAlgebra.Symplectic.sp ι R := by
  rw [Matrix.mem_symplecticLieAlgebra_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;> simp [mul_comm]

/-- Bundled symplectic matrix `toralHamiltonianSpElem r ∈ LieAlgebra.Symplectic.sp ι R`. -/
def toralHamiltonianSpElem (r : ι ⊕ ι → ℤ) : _root_.LieAlgebra.Symplectic.sp ι R :=
  ⟨toralHamiltonianMatrix r, toralHamiltonianMatrix_mem_sp r⟩

@[simp, grind =] theorem coe_toralHamiltonianSpElem (r : ι ⊕ ι → ℤ) :
    (toralHamiltonianSpElem (R := R) r : Matrix (ι ⊕ ι) (ι ⊕ ι) R) =
      toralHamiltonianMatrix r := rfl

@[simp, grind =] theorem toralHamiltonianSpElem_zero :
    toralHamiltonianSpElem (R := R) (0 : ι ⊕ ι → ℤ) = 0 := by
  ext p q; rcases q with j | j <;> simp

variable (R ι) in
/-- Restricted symplectic crossed homomorphism
`H|_{ℋ_ι} : ToralHamiltonian R ι → LaurentPoly R (ι ⊕ ι) ⊗[R] sp ι R`. -/
noncomputable def toralHamiltonianCrossedHom :
    _root_.LieAlgebra.CrossedHom
      (LeibnizPair.scalarAction (toralHamiltonianAnchor R ι)
        (_root_.LieAlgebra.Symplectic.sp ι R)) :=
  GeneralizedHamiltonian.crossedHom (toralDeriv_comm R (ι ⊕ ι))

/-- Definitional unfolding of `toralHamiltonianCrossedHom`. -/
theorem toralHamiltonianCrossedHom_def :
    toralHamiltonianCrossedHom R ι =
      GeneralizedHamiltonian.crossedHom (toralDeriv_comm R (ι ⊕ ι)) := rfl

/-- Postcomposing `toralHamiltonianCrossedHom R ι` with the inclusion into
`LaurentPoly R (ι ⊕ ι) ⊗[R] Matrix (ι ⊕ ι) (ι ⊕ ι) R` recovers the restriction of
`toralWittCrossedHom R (ι ⊕ ι)`. -/
@[simp, grind =] theorem extendScalars_incl_toralHamiltonianCrossedHom
    (w : ToralHamiltonian R ι) :
    _root_.LieAlgebra.ExtendScalars.map
        (AlgHom.id R (LaurentPoly R (ι ⊕ ι)))
        (_root_.LieAlgebra.Symplectic.sp ι R).incl
        (toralHamiltonianCrossedHom R ι w) =
      toralWittCrossedHom R (ι ⊕ ι) w.1 :=
  GeneralizedHamiltonian.extendScalars_incl_crossedHom (toralDeriv_comm R (ι ⊕ ι)) w

/-- Explicit symplectic matrix evaluation of `toralHamiltonianCrossedHom` on generators:
`H(h(r)) = x^r ⊗ₜ toralHamiltonianSpElem r`. -/
@[simp, grind =] theorem toralHamiltonianCrossedHom_gen (r : ι ⊕ ι → ℤ) :
    toralHamiltonianCrossedHom R ι ⟨toralHamiltonianGen r, toralHamiltonianGen_mem r⟩ =
      laurentMonomial r ⊗ₜ[R] toralHamiltonianSpElem r := by
  apply GeneralizedHamiltonian.extendScalars_sp_incl_injective
    (R := R) (A := LaurentPoly R (ι ⊕ ι)) (ι := ι)
  rw [extendScalars_incl_toralHamiltonianCrossedHom, toralWittCrossedHom_def,
    GeneralizedWitt.crossedHom_apply, _root_.LieAlgebra.ExtendScalars.map_apply_tmul,
    AlgHom.id_apply, LieSubalgebra.coe_incl, coe_toralHamiltonianSpElem]
  conv_rhs => rw [Matrix.matrix_eq_sum_single (toralHamiltonianMatrix (R := R) r)]
  simp only [TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hsingle : Matrix.single p q (toralHamiltonianMatrix (R := R) r p q) =
      toralHamiltonianMatrix (R := R) r p q • Matrix.single p q (1 : R) := by
    ext a b; simp [Matrix.single_apply]
  rw [hsingle, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  congr 1
  rcases q with j | j
  · simp only [coeff_toralHamiltonianGen_inl, Derivation.map_smul, toralDeriv_monomial,
      smul_smul, toralHamiltonianMatrix_inl]
    congr 1; ring
  · simp only [coeff_toralHamiltonianGen_inr, Derivation.map_smul, toralDeriv_monomial,
      smul_smul, ← neg_smul, toralHamiltonianMatrix_inr]
    congr 1; ring

@[simp, grind =] theorem toralHamiltonianCrossedHom_genElem (r : ι ⊕ ι → ℤ) :
    toralHamiltonianCrossedHom R ι (toralHamiltonianGenElem r) =
      laurentMonomial r ⊗ₜ[R] toralHamiltonianSpElem r :=
  toralHamiltonianCrossedHom_gen r

/-- Over `[Nontrivial R]` and `[Nonempty ι]`, `toralHamiltonianCrossedHom R ι` is nonzero. -/
theorem toralHamiltonianCrossedHom_ne_zero [Nontrivial R] [Nonempty ι] :
    toralHamiltonianCrossedHom R ι ≠ 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  intro h0
  let r₀ : ι ⊕ ι → ℤ := Pi.single (.inr i₀) 1
  have h1 := congrArg (fun t ↦ tensorMatrixEntry (.inr i₀) (.inl i₀)
      (_root_.LieAlgebra.ExtendScalars.map (AlgHom.id R (LaurentPoly R (ι ⊕ ι)))
        (_root_.LieAlgebra.Symplectic.sp ι R).incl t))
    (congrArg (fun H : _root_.LieAlgebra.CrossedHom _ ↦ H (toralHamiltonianGenElem r₀)) h0)
  rw [toralHamiltonianCrossedHom_genElem, _root_.LieAlgebra.CrossedHom.zero_apply, map_zero,
    map_zero, _root_.LieAlgebra.ExtendScalars.map_apply_tmul, AlgHom.id_apply,
    LieSubalgebra.coe_incl, coe_toralHamiltonianSpElem, tensorMatrixEntry_tmul] at h1
  simp only [toralHamiltonianMatrix_inl, r₀, Pi.single_eq_same, mul_one, Int.cast_one,
    one_smul] at h1
  exact laurentMonomial_ne_zero r₀ h1

end MatrixFormula

section Functors
variable (R : Type u) (ι : Type v) [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Left module category action of `LieModCat.{u} R (sp ι R)` on
`ARepCat.{u} (toralHamiltonianAnchor R ι)` induced by `toralHamiltonianCrossedHom R ι`. -/
@[instance_reducible] noncomputable def toralHamiltonianLeftAction :
    MonoidalCategory.MonoidalLeftAction
      (LieModCat.{u} R (_root_.LieAlgebra.Symplectic.sp ι R))
      (LeibnizPair.ARepCat.{u} (toralHamiltonianAnchor R ι)) :=
  LeibnizPair.leibnizShenLarssonLeftAction (toralHamiltonianCrossedHom R ι)

/-- Generalized Shen–Larsson bifunctor
`LieModCat.{u} R (sp ι R) × ARepCat.{u} (toralHamiltonianAnchor R ι) ⥤ ARepCat.{u} _`. -/
noncomputable def toralHamiltonianBifunctor :
    LieModCat.{u} R (_root_.LieAlgebra.Symplectic.sp ι R) ×
      LeibnizPair.ARepCat.{u} (toralHamiltonianAnchor R ι) ⥤
        LeibnizPair.ARepCat.{u} (toralHamiltonianAnchor R ι) :=
  GeneralizedHamiltonian.shenLarssonBifunctor (toralDeriv_comm R (ι ⊕ ι))

/-- Definitional unfolding of `toralHamiltonianBifunctor`. -/
theorem toralHamiltonianBifunctor_def :
    toralHamiltonianBifunctor R ι =
      GeneralizedHamiltonian.shenLarssonBifunctor (toralDeriv_comm R (ι ⊕ ι)) := rfl

@[simp, grind =] theorem toralHamiltonianBifunctor_obj
    (V : LieModCat.{u} R (_root_.LieAlgebra.Symplectic.sp ι R))
    (M : LeibnizPair.ARepCat.{u} (toralHamiltonianAnchor R ι)) :
    (toralHamiltonianBifunctor R ι).obj (V, M) =
      LeibnizPair.ARepCat.of (M.rep.twist (toralHamiltonianCrossedHom R ι) V) := rfl

/-- Shen–Larsson twisting endofunctor on `ARepCat.{u} (toralHamiltonianAnchor R ι)` for a fixed
`sp ι R`-module `V`. -/
noncomputable def toralHamiltonianTwistingFunctor
    (V : LieModCat.{u} R (_root_.LieAlgebra.Symplectic.sp ι R)) :
    LeibnizPair.ARepCat.{u} (toralHamiltonianAnchor R ι) ⥤
      LeibnizPair.ARepCat.{u} (toralHamiltonianAnchor R ι) :=
  GeneralizedHamiltonian.shenLarssonTwistingFunctor (toralDeriv_comm R (ι ⊕ ι)) V

/-- Definitional unfolding of `toralHamiltonianTwistingFunctor`. -/
theorem toralHamiltonianTwistingFunctor_def
    (V : LieModCat.{u} R (_root_.LieAlgebra.Symplectic.sp ι R)) :
    toralHamiltonianTwistingFunctor R ι V =
      GeneralizedHamiltonian.shenLarssonTwistingFunctor (toralDeriv_comm R (ι ⊕ ι)) V := rfl

@[simp, grind =] theorem toralHamiltonianTwistingFunctor_obj
    (V : LieModCat.{u} R (_root_.LieAlgebra.Symplectic.sp ι R))
    (M : LeibnizPair.ARepCat.{u} (toralHamiltonianAnchor R ι)) :
    (toralHamiltonianTwistingFunctor R ι V).obj M =
      LeibnizPair.ARepCat.of (M.rep.twist (toralHamiltonianCrossedHom R ι) V) := rfl

/-- Explicit action of `h(r)` on a pure tensor `v ⊗ m` under `toralHamiltonianTwistingFunctor`. -/
theorem toralHamiltonianTwistingFunctor_gen_tmul
    (V : LieModCat.{u} R (_root_.LieAlgebra.Symplectic.sp ι R))
    (M : LeibnizPair.ARepCat.{u} (toralHamiltonianAnchor R ι))
    (r : ι ⊕ ι → ℤ) (v : V) (m : M) :
    ((toralHamiltonianTwistingFunctor R ι V).obj M).rep (toralHamiltonianGenElem r)
        (LeibnizPair.LeibnizTensor.tmul R (LaurentPoly R (ι ⊕ ι)) v m) =
      LeibnizPair.LeibnizTensor.tmul R (LaurentPoly R (ι ⊕ ι)) v
          (M.rep (toralHamiltonianGenElem r) m) +
        LeibnizPair.LeibnizTensor.tmul R (LaurentPoly R (ι ⊕ ι))
          ⁅toralHamiltonianSpElem (R := R) r, v⁆ (laurentMonomial (R := R) r • m) := by
  change M.rep.twist (toralHamiltonianCrossedHom R ι) V (toralHamiltonianGenElem r)
      (LeibnizPair.LeibnizTensor.tmul R (LaurentPoly R (ι ⊕ ι)) v m) = _
  rw [LeibnizPair.AdmissibleRep.twist_apply, toralHamiltonianCrossedHom_genElem,
    LeibnizPair.AdmissibleRep.boxplus_tmul]

end Functors

section NaturalFunctor
variable (R ι : Type u) [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Natural Shen–Larsson functor of Hamiltonian type
`ℱ_H^{A_{2n}} : LieModCat.{u} R (sp ι R) ⥤ ARepCat.{u} (toralHamiltonianAnchor R ι)` sending
`(V; θ)` to `(V ⊗_R A_{2n}; (Id ⊞ θ) ∘ ι_H)`. -/
noncomputable def toralHamiltonianNaturalFunctor :
    LieModCat.{u} R (_root_.LieAlgebra.Symplectic.sp ι R) ⥤
      LeibnizPair.ARepCat.{u} (toralHamiltonianAnchor R ι) :=
  GeneralizedHamiltonian.shenLarssonNaturalFunctor (toralDeriv_comm R (ι ⊕ ι))

/-- Definitional unfolding of `toralHamiltonianNaturalFunctor`. -/
theorem toralHamiltonianNaturalFunctor_def :
    toralHamiltonianNaturalFunctor R ι =
      GeneralizedHamiltonian.shenLarssonNaturalFunctor (toralDeriv_comm R (ι ⊕ ι)) := rfl

@[simp, grind =] theorem toralHamiltonianNaturalFunctor_obj
    (V : LieModCat.{u} R (_root_.LieAlgebra.Symplectic.sp ι R)) :
    (toralHamiltonianNaturalFunctor R ι).obj V =
      LeibnizPair.ARepCat.of
        ((LeibnizPair.AdmissibleRep.natural (toralHamiltonianAnchor R ι)).twist
          (toralHamiltonianCrossedHom R ι) V) := rfl

/-- Explicit action of `h(r)` on a pure tensor `v ⊗ a` in `(toralHamiltonianNaturalFunctor R ι) V`:
`h(r) · (v ⊗ a) = v ⊗ ⁅h(r), a⁆ + ⁅toralHamiltonianSpElem r, v⁆ ⊗ (x^r * a)`. -/
theorem toralHamiltonianNaturalFunctor_gen_tmul
    (V : LieModCat.{u} R (_root_.LieAlgebra.Symplectic.sp ι R))
    (r : ι ⊕ ι → ℤ) (v : V) (a : LaurentPoly R (ι ⊕ ι)) :
    ((toralHamiltonianNaturalFunctor R ι).obj V).rep (toralHamiltonianGenElem (R := R) r)
        (LeibnizPair.LeibnizTensor.tmul R (LaurentPoly R (ι ⊕ ι)) v a) =
      LeibnizPair.LeibnizTensor.tmul R (LaurentPoly R (ι ⊕ ι)) v
          ⁅toralHamiltonianGen (R := R) r, a⁆ +
        LeibnizPair.LeibnizTensor.tmul R (LaurentPoly R (ι ⊕ ι))
          ⁅toralHamiltonianSpElem (R := R) r, v⁆ (laurentMonomial (R := R) r * a) := by
  change (LeibnizPair.AdmissibleRep.natural (toralHamiltonianAnchor R ι)).twist
      (toralHamiltonianCrossedHom R ι) V (toralHamiltonianGenElem (R := R) r)
      (LeibnizPair.LeibnizTensor.tmul R (LaurentPoly R (ι ⊕ ι)) v a) = _
  rw [LeibnizPair.AdmissibleRep.twist_apply, toralHamiltonianCrossedHom_genElem,
    LeibnizPair.AdmissibleRep.boxplus_tmul]
  rfl

/-- Over `[Nontrivial R]` and `[Nonempty ι]`, the Shen–Larsson natural functor applied to the
adjoint `sp ι R`-module differs strictly from the untwisted (`H = 0`) representation. -/
theorem toralHamiltonianNaturalFunctor_adjoint_ne_untwisted [Nontrivial R] [Nonempty ι] :
    ((toralHamiltonianNaturalFunctor R ι).obj
        (LieModCat.adjoint R (_root_.LieAlgebra.Symplectic.sp ι R))).rep ≠
      (LeibnizPair.AdmissibleRep.natural (toralHamiltonianAnchor R ι)).twist
        (0 : _root_.LieAlgebra.CrossedHom
          (LeibnizPair.scalarAction (toralHamiltonianAnchor R ι)
            (_root_.LieAlgebra.Symplectic.sp ι R)))
        (LieModCat.adjoint R (_root_.LieAlgebra.Symplectic.sp ι R)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  intro heq
  let r₀ : ι ⊕ ι → ℤ := Pi.single (.inr i₀) 1
  let X : _root_.LieAlgebra.Symplectic.sp ι R := GeneralizedHamiltonian.spDiagUR i₀
  let p := LeibnizPair.LeibnizTensor.tmul R (LaurentPoly R (ι ⊕ ι))
    (X : LieModCat.adjoint R (_root_.LieAlgebra.Symplectic.sp ι R))
    (1 : LaurentPoly R (ι ⊕ ι))
  let proj : (_root_.LieAlgebra.Symplectic.sp ι R) ⊗[R] LaurentPoly R (ι ⊕ ι) →ₗ[R]
      LaurentPoly R (ι ⊕ ι) :=
    TensorProduct.lift <| LinearMap.mk₂ R
      (fun Y a ↦ (Y : Matrix (ι ⊕ ι) (ι ⊕ ι) R) (.inr i₀) (.inr i₀) • a)
      (fun _ _ _ ↦ add_smul _ _ _)
      (fun c Y a ↦ by change (c * _) • a = c • _ • a; rw [mul_smul])
      (fun _ _ _ ↦ smul_add _ _ _)
      (fun _ _ _ ↦ smul_comm _ _ _)
  have h1 := congrArg (fun ρ ↦ proj (ρ (toralHamiltonianGenElem (R := R) r₀) p).toTensor) heq
  have hact1 : ⁅toralHamiltonianGen (R := R) r₀, (1 : LaurentPoly R (ι ⊕ ι))⁆ = 0 := by
    rw [GeneralizedWitt.lie_base_apply]
    exact Finset.sum_eq_zero fun q _ ↦ by rw [Derivation.map_one_eq_zero, mul_zero]
  have hentry :
      ((⁅toralHamiltonianSpElem (R := R) r₀, X⁆ : _root_.LieAlgebra.Symplectic.sp ι R) :
          Matrix (ι ⊕ ι) (ι ⊕ ι) R) (.inr i₀) (.inr i₀) = 1 := by
    rw [LieSubalgebra.coe_bracket, coe_toralHamiltonianSpElem, Ring.lie_def, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.mul_apply]
    have hmul1 :
        ∑ q : ι ⊕ ι, toralHamiltonianMatrix (R := R) r₀ (.inr i₀) q *
          (X : Matrix (ι ⊕ ι) (ι ⊕ ι) R) q (.inr i₀) = 1 := by
      rw [Finset.sum_eq_single (Sum.inl i₀)]
      · simp [X, GeneralizedHamiltonian.spDiagUR, r₀]
      · intro q _ hq
        have h0 : (X : Matrix (ι ⊕ ι) (ι ⊕ ι) R) q (.inr i₀) = 0 := by
          simp [X, GeneralizedHamiltonian.spDiagUR, hq.symm]
        rw [h0, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    have hmul2 :
        ∑ q : ι ⊕ ι, (X : Matrix (ι ⊕ ι) (ι ⊕ ι) R) (.inr i₀) q *
          toralHamiltonianMatrix (R := R) r₀ q (.inr i₀) = 0 :=
      Finset.sum_eq_zero fun q _ ↦ by
        have h0 : (X : Matrix (ι ⊕ ι) (ι ⊕ ι) R) (.inr i₀) q = 0 := by
          simp [X, GeneralizedHamiltonian.spDiagUR]
        rw [h0, zero_mul]
    rw [hmul1, hmul2, sub_zero]
  have hlhs :
      proj (((toralHamiltonianNaturalFunctor R ι).obj
          (LieModCat.adjoint R (_root_.LieAlgebra.Symplectic.sp ι R))).rep
          (toralHamiltonianGenElem (R := R) r₀) p).toTensor =
        laurentMonomial (R := R) r₀ := by
    rw [toralHamiltonianNaturalFunctor_gen_tmul, hact1, mul_one,
      LeibnizPair.LeibnizTensor.toTensor_add]
    change proj (X ⊗ₜ[R] (0 : LaurentPoly R (ι ⊕ ι)) +
        ⁅toralHamiltonianSpElem (R := R) r₀, X⁆ ⊗ₜ[R] laurentMonomial (R := R) r₀) = _
    rw [TensorProduct.tmul_zero, zero_add]
    change ((⁅toralHamiltonianSpElem (R := R) r₀, X⁆ : _root_.LieAlgebra.Symplectic.sp ι R) :
        Matrix (ι ⊕ ι) (ι ⊕ ι) R) (.inr i₀) (.inr i₀) • laurentMonomial (R := R) r₀ = _
    rw [hentry, one_smul]
  have hrhs :
      proj (((LeibnizPair.AdmissibleRep.natural (toralHamiltonianAnchor R ι)).twist
          (0 : _root_.LieAlgebra.CrossedHom
            (LeibnizPair.scalarAction (toralHamiltonianAnchor R ι)
              (_root_.LieAlgebra.Symplectic.sp ι R)))
          (LieModCat.adjoint R (_root_.LieAlgebra.Symplectic.sp ι R)))
          (toralHamiltonianGenElem (R := R) r₀) p).toTensor = 0 := by
    rw [LeibnizPair.AdmissibleRep.twist_apply, _root_.LieAlgebra.CrossedHom.zero_apply]
    have hz : (0 : LaurentPoly R (ι ⊕ ι) ⊗[R] _root_.LieAlgebra.Symplectic.sp ι R) =
        (0 : LaurentPoly R (ι ⊕ ι)) ⊗ₜ[R] (0 : _root_.LieAlgebra.Symplectic.sp ι R) :=
      (TensorProduct.zero_tmul _ _).symm
    rw [hz, LeibnizPair.AdmissibleRep.boxplus_tmul, zero_lie]
    change proj (X ⊗ₜ[R] ⁅toralHamiltonianGen (R := R) r₀, (1 : LaurentPoly R (ι ⊕ ι))⁆ +
        (0 : _root_.LieAlgebra.Symplectic.sp ι R) ⊗ₜ[R] _) = 0
    rw [hact1, TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero, map_zero]
  exact laurentMonomial_ne_zero r₀ (hlhs.symm.trans (h1.trans hrhs))

end NaturalFunctor
end SymplecticCrossedHom

/-! ### 3. Counterexamples for partial vs. toral derivations (`∂_i` vs `d_i`) -/

section ErratumCounterexamples

section RawGenerator
variable {R σ ι : Type*} [CommRing R]

/-- Under `toralWittEquivDer`, the shifted toral generator
`toralWittGen (r - e_p) p = x^{r - e_p} d_p` corresponds literally to the monomial partial
derivation `x^r ∂_p` in `Der_R(A_σ)`. -/
theorem toralWittEquivDer_toralWittGen_sub_single [Fintype σ] [DecidableEq σ]
    (r : σ → ℤ) (p : σ) :
    toralWittEquivDer (toralWittGen (R := R) (r - Pi.single p 1) p) =
      laurentMonomial (R := R) r • laurentPDeriv (R := R) p := by
  refine Derivation.ext fun f ↦ ?_
  rw [toralWittEquivDer_apply, toralWittGen_def, GeneralizedWitt.lie_apply_smul_basisVec,
    toralDeriv_def, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, laurentCoord_eq_monomial_single, laurentMonomial_sub]

variable [Fintype ι] [DecidableEq ι]

/-- Literal `∂_i`-printed generator
`h_raw(r) = ∑ i, (r_{inr i} x^r ∂_{inl i} - r_{inl i} x^r ∂_{inr i})` represented in
`ToralWitt R (ι ⊕ ι)` via `x^r ∂_p = x^{r - e_p} d_p`. -/
noncomputable def rawToralHamiltonianGen (r : ι ⊕ ι → ℤ) : ToralWitt R (ι ⊕ ι) :=
  ∑ i : ι, ((r (.inr i) : R) • toralWittGen (r - Pi.single (.inl i) 1) (.inl i) -
    (r (.inl i) : R) • toralWittGen (r - Pi.single (.inr i) 1) (.inr i))

/-- Definitional unfolding of `rawToralHamiltonianGen`. -/
theorem rawToralHamiltonianGen_def (r : ι ⊕ ι → ℤ) :
    rawToralHamiltonianGen (R := R) r =
      ∑ i : ι, ((r (.inr i) : R) • toralWittGen (r - Pi.single (.inl i) 1) (.inl i) -
        (r (.inl i) : R) • toralWittGen (r - Pi.single (.inr i) 1) (.inr i)) := rfl

/-- Applying `toralWittEquivDer` to `rawToralHamiltonianGen r` yields the exact literal
partial-derivation expression `∑ i, (r_{n+i} x^r ∂_i - r_i x^r ∂_{n+i})` in `Der_R(A_{2n})`. -/
theorem toralWittEquivDer_rawToralHamiltonianGen (r : ι ⊕ ι → ℤ) :
    toralWittEquivDer (rawToralHamiltonianGen (R := R) r) =
      ∑ i : ι, ((r (.inr i) : R) •
          (laurentMonomial (R := R) r • laurentPDeriv (R := R) (Sum.inl i : ι ⊕ ι)) -
        (r (.inl i) : R) •
          (laurentMonomial (R := R) r • laurentPDeriv (R := R) (Sum.inr i : ι ⊕ ι))) := by
  let φ : ToralWitt R (ι ⊕ ι) →ₗ[R]
      Derivation R (LaurentPoly R (ι ⊕ ι)) (LaurentPoly R (ι ⊕ ι)) :=
    (toralWittEquivDer (R := R) (ι := ι ⊕ ι)).toLieEquiv.toLinearMap
  change φ (rawToralHamiltonianGen (R := R) r) = _
  rw [rawToralHamiltonianGen_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sub, LinearMap.map_smul, LinearMap.map_smul]
  exact congrArg₂ Sub.sub
    (congrArg ((r (.inr i) : R) • ·) (toralWittEquivDer_toralWittGen_sub_single r (Sum.inl i)))
    (congrArg ((r (.inl i) : R) • ·) (toralWittEquivDer_toralWittGen_sub_single r (Sum.inr i)))

@[simp, grind =] theorem coeff_rawToralHamiltonianGen_inl (r : ι ⊕ ι → ℤ) (i : ι) :
    (rawToralHamiltonianGen (R := R) r).coeff (.inl i) =
      (r (.inr i) : R) • laurentMonomial (r - Pi.single (.inl i) 1) := by
  rw [rawToralHamiltonianGen_def, GeneralizedWitt.coeff_sum, Finset.sum_eq_single i]
  · simp [coeff_toralWittGen]
  · intro k _ hki
    have hne : (Sum.inl i : ι ⊕ ι) ≠ Sum.inl k := fun h ↦ hki (Sum.inl.inj h).symm
    simp [coeff_toralWittGen, hne]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

@[simp, grind =] theorem coeff_rawToralHamiltonianGen_inr (r : ι ⊕ ι → ℤ) (i : ι) :
    (rawToralHamiltonianGen (R := R) r).coeff (.inr i) =
      -((r (.inl i) : R) • laurentMonomial (r - Pi.single (.inr i) 1)) := by
  rw [rawToralHamiltonianGen_def, GeneralizedWitt.coeff_sum, Finset.sum_eq_single i]
  · simp [coeff_toralWittGen]
  · intro k _ hki
    have hne : (Sum.inr i : ι ⊕ ι) ≠ Sum.inr k := fun h ↦ hki (Sum.inr.inj h).symm
    simp [coeff_toralWittGen, hne]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

end RawGenerator

section ComplexCounterexamples
attribute [local instance 100] LieRing.ofAssociativeRing

private def erratumE1 : Fin 1 ⊕ Fin 1 → ℤ := Pi.single (.inl 0) 1
private def erratumE2 : Fin 1 ⊕ Fin 1 → ℤ := Pi.single (.inr 0) 1
private def erratumR11 : Fin 1 ⊕ Fin 1 → ℤ := fun _ ↦ 1

private lemma coeff_zero_coeff_inl_rawToralHamiltonianGen (t : Fin 1 ⊕ Fin 1 → ℤ) :
    ((rawToralHamiltonianGen (R := ℂ) t).coeff (.inl 0)).coeff 0 = 0 := by
  rw [coeff_rawToralHamiltonianGen_inl, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    smul_eq_mul]
  by_cases ht : t - erratumE1 = 0
  · have hteq : t = erratumE1 := sub_eq_zero.mp ht
    have h0 : t (.inr 0) = 0 := by simp [hteq, erratumE1]
    simp [h0]
  · rw [show Pi.single (Sum.inl (0 : Fin 1)) (1 : ℤ) = erratumE1 from rfl,
      coeff_laurentMonomial_of_ne ht, mul_zero]

private lemma lie_rawToralHamiltonianGen_e2_e1 :
    ⁅rawToralHamiltonianGen (R := ℂ) erratumE2, rawToralHamiltonianGen (R := ℂ) erratumE1⁆ =
      GeneralizedWitt.basisVec (hcomm := toralDeriv_comm ℂ (Fin 1 ⊕ Fin 1)) (.inl 0) -
        GeneralizedWitt.basisVec (hcomm := toralDeriv_comm ℂ (Fin 1 ⊕ Fin 1)) (.inr 0) := by
  have he2 : rawToralHamiltonianGen (R := ℂ) erratumE2 =
      toralWittGen (R := ℂ) (erratumE2 - erratumE1) (.inl 0) := by
    rw [rawToralHamiltonianGen_def, Fin.sum_univ_one]
    simp [erratumE1, erratumE2]
  have he1 : rawToralHamiltonianGen (R := ℂ) erratumE1 =
      -toralWittGen (R := ℂ) (erratumE1 - erratumE2) (.inr 0) := by
    rw [rawToralHamiltonianGen_def, Fin.sum_univ_one]
    simp [erratumE1, erratumE2]
  rw [he2, he1, lie_neg, lie_toralWittGen]
  have hsum : (erratumE2 - erratumE1) + (erratumE1 - erratumE2) = 0 := by abel
  have h1 : (erratumE1 - erratumE2) (.inl 0) = 1 := by simp [erratumE1, erratumE2]
  have h2 : (erratumE2 - erratumE1) (.inr 0) = 1 := by simp [erratumE1, erratumE2]
  rw [hsum, h1, h2, one_smul, one_smul, toralWittGen_zero, toralWittGen_zero, neg_sub]

private noncomputable def coeffZeroInlLinear :
    ToralWitt ℂ (Fin 1 ⊕ Fin 1) →ₗ[ℂ] ℂ where
  toFun w := (w.coeff (.inl 0)).coeff 0
  map_add' w z := by simp
  map_smul' c w := by simp

private lemma coeffZeroInlLinear_apply (w : ToralWitt ℂ (Fin 1 ⊕ Fin 1)) :
    coeffZeroInlLinear w = (w.coeff (.inl 0)).coeff 0 := rfl

private lemma coeffZeroInlLinear_basisVec_sub :
    coeffZeroInlLinear
      (GeneralizedWitt.basisVec (hcomm := toralDeriv_comm ℂ (Fin 1 ⊕ Fin 1)) (.inl 0) -
        GeneralizedWitt.basisVec (hcomm := toralDeriv_comm ℂ (Fin 1 ⊕ Fin 1)) (.inr 0)) = 1 := by
  rw [coeffZeroInlLinear_apply, GeneralizedWitt.coeff_sub, GeneralizedWitt.coeff_basisVec,
    GeneralizedWitt.coeff_basisVec]
  simp [← laurentMonomial_zero]

/-- Over `ℂ` for `ι = Fin 1`, with `r = Pi.single (.inr 0) 1` and `s = Pi.single (.inl 0) 1`,
the literal `∂_i`-generators `rawToralHamiltonianGen` violate the Hamiltonian generator bracket
identity `[h(r), h(s)] = ∑_i (r_{n+i} s_i - s_{n+i} r_i) h(r + s)`. -/
theorem rawToralHamiltonianGen_bracket_formula_counterexample :
    let r : Fin 1 ⊕ Fin 1 → ℤ := Pi.single (.inr 0) 1
    let s : Fin 1 ⊕ Fin 1 → ℤ := Pi.single (.inl 0) 1
    ⁅rawToralHamiltonianGen (R := ℂ) r, rawToralHamiltonianGen (R := ℂ) s⁆ ≠
      (∑ i : Fin 1, (r (.inr i) * s (.inl i) - s (.inr i) * r (.inl i) : ℂ)) •
        rawToralHamiltonianGen (R := ℂ) (r + s) := by
  intro r s heq
  have hφ := congrArg coeffZeroInlLinear heq
  have hlhs : coeffZeroInlLinear
      ⁅rawToralHamiltonianGen (R := ℂ) erratumE2, rawToralHamiltonianGen (R := ℂ) erratumE1⁆ =
      1 := by
    rw [lie_rawToralHamiltonianGen_e2_e1, coeffZeroInlLinear_basisVec_sub]
  have hrhs : coeffZeroInlLinear
      ((∑ i : Fin 1, (r (.inr i) * s (.inl i) - s (.inr i) * r (.inl i) : ℂ)) •
        rawToralHamiltonianGen (R := ℂ) (r + s)) = 0 := by
    rw [LinearMap.map_smul, coeffZeroInlLinear_apply,
      coeff_zero_coeff_inl_rawToralHamiltonianGen, smul_zero]
  change coeffZeroInlLinear
      ⁅rawToralHamiltonianGen (R := ℂ) erratumE2, rawToralHamiltonianGen (R := ℂ) erratumE1⁆ =
      _ at hφ
  exact one_ne_zero (hlhs.symm.trans (hφ.trans hrhs))

/-- Over `ℂ` for `ι = Fin 1`, the `ℂ`-linear span of `{ rawToralHamiltonianGen r | r ∈ ℤ² }` is
not closed under the Lie bracket of `ToralWitt ℂ (Fin 1 ⊕ Fin 1)`. -/
theorem rawToralHamiltonianGen_span_not_lie_closed_counterexample :
    ∃ r s : Fin 1 ⊕ Fin 1 → ℤ,
      ⁅rawToralHamiltonianGen (R := ℂ) r, rawToralHamiltonianGen (R := ℂ) s⁆ ∉
        Submodule.span ℂ (Set.range (rawToralHamiltonianGen (R := ℂ) (ι := Fin 1))) := by
  refine ⟨erratumE2, erratumE1, fun hmem ↦ ?_⟩
  have hle : Submodule.span ℂ (Set.range (rawToralHamiltonianGen (R := ℂ) (ι := Fin 1))) ≤
      LinearMap.ker coeffZeroInlLinear := by
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact coeff_zero_coeff_inl_rawToralHamiltonianGen t
  have hker : coeffZeroInlLinear
      ⁅rawToralHamiltonianGen (R := ℂ) erratumE2, rawToralHamiltonianGen (R := ℂ) erratumE1⁆ =
      0 := hle hmem
  rw [lie_rawToralHamiltonianGen_e2_e1, coeffZeroInlLinear_basisVec_sub] at hker
  exact one_ne_zero hker

private noncomputable def spTraceObstruction :
    LaurentPoly ℂ (Fin 1 ⊕ Fin 1) ⊗[ℂ] Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ →ₗ[ℂ]
      LaurentPoly ℂ (Fin 1 ⊕ Fin 1) :=
  tensorMatrixEntry (.inl 0) (.inl 0) + tensorMatrixEntry (.inr 0) (.inr 0)

private lemma spTraceObstruction_incl_eq_zero
    (z : LaurentPoly ℂ (Fin 1 ⊕ Fin 1) ⊗[ℂ] _root_.LieAlgebra.Symplectic.sp (Fin 1) ℂ) :
    spTraceObstruction
      (_root_.LieAlgebra.ExtendScalars.map
        (AlgHom.id ℂ (LaurentPoly ℂ (Fin 1 ⊕ Fin 1)))
        (_root_.LieAlgebra.Symplectic.sp (Fin 1) ℂ).incl z) = 0 :=
  z.inductionOn
    (fun a X ↦ by
      obtain ⟨_, _, hDR⟩ :=
        (Matrix.mem_symplecticLieAlgebra_iff
          (X : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ)).mp X.2
      simp only [spTraceObstruction, _root_.LieAlgebra.ExtendScalars.map_apply_tmul,
        AlgHom.id_apply, LieSubalgebra.coe_incl, LinearMap.add_apply, tensorMatrixEntry_tmul,
        hDR 0 0, neg_smul, add_neg_cancel])
    (fun _ _ ih₁ ih₂ ↦ by rw [map_add, map_add, ih₁, ih₂, add_zero])

/-- Over `ℂ` for `ι = Fin 1`, `toralWittCrossedHom ℂ (Fin 1 ⊕ Fin 1)` does not map
`rawToralHamiltonianGen` into the symplectic subalgebra `sp (Fin 1) ℂ` tensored with
`LaurentPoly ℂ (Fin 1 ⊕ Fin 1)`. -/
theorem rawToralHamiltonianGen_crossedHom_not_mem_sp_counterexample :
    ∃ r : Fin 1 ⊕ Fin 1 → ℤ,
      toralWittCrossedHom ℂ (Fin 1 ⊕ Fin 1) (rawToralHamiltonianGen r) ∉
        Set.range (_root_.LieAlgebra.ExtendScalars.map
          (AlgHom.id ℂ (LaurentPoly ℂ (Fin 1 ⊕ Fin 1)))
          (_root_.LieAlgebra.Symplectic.sp (Fin 1) ℂ).incl) := by
  refine ⟨erratumE2, ?_⟩
  rintro ⟨z, hz⟩
  have htr := congrArg spTraceObstruction hz
  rw [spTraceObstruction_incl_eq_zero] at htr
  simp only [spTraceObstruction, LinearMap.add_apply, toralWittCrossedHom_def,
    tensorMatrixEntry_crossedHom, coeff_rawToralHamiltonianGen_inl,
    coeff_rawToralHamiltonianGen_inr] at htr
  rw [show Pi.single (Sum.inl (0 : Fin 1)) (1 : ℤ) = erratumE1 from rfl] at htr
  have he2_inl : erratumE2 (Sum.inl 0) = 0 := by simp [erratumE2]
  have he2_inr : erratumE2 (Sum.inr 0) = 1 := by simp [erratumE2]
  have hexp : (erratumE2 - erratumE1) (Sum.inl 0) = -1 := by simp [erratumE2, erratumE1]
  rw [he2_inl, he2_inr, Int.cast_zero, zero_smul, neg_zero, map_zero, add_zero, Int.cast_one,
    one_smul, toralDeriv_monomial, hexp, Int.cast_neg, Int.cast_one, neg_one_smul] at htr
  exact laurentMonomial_ne_zero (R := ℂ) _ (neg_eq_zero.mp htr.symm)

/-- Even under the `{∂_i}`-model crossed homomorphism `partialTransportedCrossedHom`, the image of
`rawToralHamiltonianGen` over `ℂ` (`ι = Fin 1`) does not lie in `sp (Fin 1) ℂ` tensored with
`LaurentPoly ℂ (Fin 1 ⊕ Fin 1)`. -/
theorem rawToralHamiltonianGen_partialCrossedHom_not_mem_sp_counterexample :
    ∃ r : Fin 1 ⊕ Fin 1 → ℤ,
      partialTransportedCrossedHom ℂ (Fin 1 ⊕ Fin 1) (rawToralHamiltonianGen r) ∉
        Set.range (_root_.LieAlgebra.ExtendScalars.map
          (AlgHom.id ℂ (LaurentPoly ℂ (Fin 1 ⊕ Fin 1)))
          (_root_.LieAlgebra.Symplectic.sp (Fin 1) ℂ).incl) := by
  refine ⟨erratumR11, ?_⟩
  rintro ⟨z, hz⟩
  have htr := congrArg spTraceObstruction hz
  rw [spTraceObstruction_incl_eq_zero] at htr
  simp only [spTraceObstruction, LinearMap.add_apply, partialTransportedCrossedHom_apply,
    tensorMatrixEntry_crossedHom, coeff_toralWittEquivPartialWitt,
    coeff_rawToralHamiltonianGen_inl, coeff_rawToralHamiltonianGen_inr,
    laurentCoord_eq_monomial_single, neg_mul, smul_mul_assoc] at htr
  have hr1 : erratumR11 (Sum.inr 0) = 1 := rfl
  have hr2 : erratumR11 (Sum.inl 0) = 1 := rfl
  rw [hr1, hr2, Int.cast_one, one_smul, one_smul, laurentMonomial_sub, laurentMonomial_sub,
    map_neg, laurentPDeriv_monomial_single, laurentPDeriv_monomial_single, hr2, hr1,
    Int.cast_one, one_smul, one_smul] at htr
  have hc := congrArg (fun f : LaurentPoly ℂ (Fin 1 ⊕ Fin 1) ↦ f.coeff erratumE2) htr
  have h1 : erratumR11 - Pi.single (Sum.inl (0 : Fin 1)) 1 = erratumE2 := by
    ext p; rcases p with i | i <;> fin_cases i <;> simp [erratumR11, erratumE2]
  have h2 : erratumR11 - Pi.single (Sum.inr (0 : Fin 1)) 1 = erratumE1 := by
    ext p; rcases p with i | i <;> fin_cases i <;> simp [erratumR11, erratumE1]
  have hne : erratumE1 ≠ erratumE2 := fun h ↦ by
    have := congrFun h (.inl 0); simp [erratumE1, erratumE2] at this
  rw [h1, h2, AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg,
    Finsupp.zero_apply, Finsupp.add_apply, Finsupp.neg_apply, coeff_laurentMonomial_self,
    coeff_laurentMonomial_of_ne hne, neg_zero, add_zero] at hc
  exact one_ne_zero hc.symm

end ComplexCounterexamples
end ErratumCounterexamples

end Papers.arxiv_1908_02549

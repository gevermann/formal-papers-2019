module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Dubrovin, "Topological linear
   spaces of formal linear sums and continuous linear operators", arXiv:1907.00404 (v1),
   https://arxiv.org/abs/1907.00404. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1907_00404.ContinuousLinearMaps

/-!
# Rings of Finitary Operators and Alternating Bracket Associativity

Formalization of the first half of Section 9 ("The ring of continuous operators",
`main.tex:1731-1871`) from Nikolay Dubrovin (`arXiv:1907.00404v1`):

- Zero-set inclusions for `matMulVec` and `vecMulMat` (`Remark`, `main.tex:1738-1744`).
- `Lemma \ref{prpty:04}`: outer products `colMulRow b β` satisfy `(eq:m1)` and `(eq:m2)`,
  have zero set in `dekFilter ℌ (filterAdjoint 𝔊)`, and induce `colMulRowCLM`.
- `Proposition \ref{prpty:06}` (`matMul_assoc_of_finite_support`) and `Proposition \ref{prpty:07}`
  (short associativities and bracket independence for `AltBracketExpr`).
- `M₀(𝔊)` and `Proposition \ref{prpty:08}` (`finitaryOpAddSubmonoid`, `FinitaryOpMatrix`, and its
  `NonUnitalRing` structure).

(The continuation — `Proposition \ref{prop:Assoc}`, `Theorem \ref{thm:Ring}`,
`Proposition \ref{cc}`, and density of `M₀(𝔊)` in `M(𝔊)` — lives in
`Papers.arxiv_1907_00404.OperatorRingTopology`.)

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1907_00404

open Filter TopologicalSpace
open scoped Topology

/-! ### Zero-set `Remark` and outer-product continuity (`Lemma \ref{prpty:04}`) -/

section ZeroSetAndOuterProduct

/-- Zero-set inclusion (`Remark`, `main.tex:1738-1744`) for `Φ · a`:
`⋂ t ∈ (zeroSet a)ᶜ, zeroSet (matCol Φ (Star.star t)) ⊆ zeroSet (matMulVec Φ a)`. -/
theorem iInter_zeroSet_matCol_subset_zeroSet_matMulVec {H G K : Type*} [InvolutiveStar G]
    [NonUnitalNonAssocSemiring K] (Φ : Matrix H G K) (a : G → K) :
    (⋂ t ∈ (zeroSet a)ᶜ, zeroSet (matCol Φ (Star.star t))) ⊆ zeroSet (matMulVec Φ a) := by
  intro h hh; rw [mem_zeroSet_iff, matMulVec_apply]
  have hzero : (fun t : G ↦ Φ h (Star.star t) * a t) = fun _ ↦ 0 := funext fun t ↦ by
    by_cases ht : t ∈ zeroSet a
    · rw [mem_zeroSet_iff.mp ht, mul_zero]
    · have hcol := Set.mem_iInter₂.mp hh t ht
      rw [mem_zeroSet_iff, matCol_apply] at hcol; rw [hcol, zero_mul]
  rw [hzero, finsum_zero]

/-- Zero-set inclusion (`Remark`, `main.tex:1738-1744`) for `γ · Φ`:
`⋂ s ∈ (zeroSet γ)ᶜ, zeroSet (matRow Φ (Star.star s)) ⊆ zeroSet (vecMulMat γ Φ)`. -/
theorem iInter_zeroSet_matRow_subset_zeroSet_vecMulMat {H G K : Type*} [InvolutiveStar H]
    [NonUnitalNonAssocSemiring K] (γ : H → K) (Φ : Matrix H G K) :
    (⋂ s ∈ (zeroSet γ)ᶜ, zeroSet (matRow Φ (Star.star s))) ⊆ zeroSet (vecMulMat γ Φ) := by
  intro g hg; rw [mem_zeroSet_iff, vecMulMat_apply]
  have hzero : (fun h : H ↦ γ (Star.star h) * Φ h g) = fun _ ↦ 0 := funext fun h ↦ by
    by_cases hh : Star.star h ∈ zeroSet γ
    · rw [mem_zeroSet_iff.mp hh, zero_mul]
    · have hrow := Set.mem_iInter₂.mp hg (Star.star h) hh
      rw [mem_zeroSet_iff, matRow_apply, star_star] at hrow; rw [hrow, mul_zero]
  rw [hzero, finsum_zero]

/-- `Lemma \ref{prpty:04}` (1): any outer product `colMulRow b β` satisfies `(eq:m1)`. -/
theorem satisfiesM1_colMulRow {G H K : Type*} [Star G] [MulZeroClass K]
    {𝔊 : Filter G} {ℌ : Filter H} (b : FunctSpace H K ℌ)
    (β : FunctSpace G K (filterAdjoint 𝔊)) :
    SatisfiesM1 𝔊 ℌ (colMulRow (b : H → K) (β : G → K)) := by
  rw [satisfiesM1_iff]; intro B _
  refine Filter.mem_of_superset β.zeroSet_mem fun g hg ↦ Set.mem_iInter₂.mpr fun s _ ↦ ?_
  rw [mem_zeroSet_iff, matRow_apply, colMulRow_apply, mem_zeroSet_iff.mp hg, mul_zero]

/-- `Lemma \ref{prpty:04}` (2): any outer product `colMulRow b β` satisfies `(eq:m2)`. -/
theorem satisfiesM2_colMulRow {G H K : Type*} [Star G] [MulZeroClass K]
    {𝔊 : Filter G} {ℌ : Filter H} (b : FunctSpace H K ℌ)
    (β : FunctSpace G K (filterAdjoint 𝔊)) :
    SatisfiesM2 𝔊 ℌ (colMulRow (b : H → K) (β : G → K)) := by
  rw [satisfiesM2_iff]; intro A _
  refine Filter.mem_of_superset b.zeroSet_mem fun h hh ↦ Set.mem_iInter₂.mpr fun t _ ↦ ?_
  rw [mem_zeroSet_iff, matCol_apply, colMulRow_apply, mem_zeroSet_iff.mp hh, zero_mul]

/-- `Lemma \ref{prpty:04}` (filter form): `zeroSet (Function.uncurry (colMulRow b β))` belongs
unconditionally to `dekFilter ℌ (filterAdjoint 𝔊)`. -/
theorem colMulRow_mem_dekFilter {G H K : Type*} [Star G] [MulZeroClass K]
    {𝔊 : Filter G} {ℌ : Filter H} (b : FunctSpace H K ℌ)
    (β : FunctSpace G K (filterAdjoint 𝔊)) :
    zeroSet (Function.uncurry (colMulRow (b : H → K) (β : G → K))) ∈
      dekFilter ℌ (filterAdjoint 𝔊) := by
  refine dekFilter_le_coprod ℌ (filterAdjoint 𝔊)
    (Filter.mem_of_superset (compl_prod_compl_mem_coprod b.zeroSet_mem β.zeroSet_mem) ?_)
  rintro ⟨h, g⟩ hhg; rw [mem_zeroSet_iff]
  change colMulRow (b : H → K) (β : G → K) h g = 0; rw [colMulRow_apply]
  by_cases hb : h ∈ zeroSet (b : H → K)
  · rw [mem_zeroSet_iff.mp hb, zero_mul]
  · have hg : g ∈ zeroSet (β : G → K) := by by_contra hg'; exact hhg ⟨hb, hg'⟩
    rw [mem_zeroSet_iff.mp hg, mul_zero]

/-- Finite support of `g ↦ β (star g) * a g` from `HasFinitePairing β a`. -/
theorem hasFiniteSupport_mul_star {G K : Type*} [InvolutiveStar G] [MulZeroClass K]
    {β a : G → K} (hβa : HasFinitePairing β a) :
    (Function.support (fun g : G ↦ β (Star.star g) * a g)).Finite :=
  ((hasFinitePairing_iff.mp hβa).preimage Equiv.Perm.star.injective.injOn).subset
    fun g hg ↦ ⟨left_ne_zero_of_mul hg, g, right_ne_zero_of_mul hg, rfl⟩

/-- Action of `colMulRow b β` on a column `a` under `HasFinitePairing β a`. -/
theorem matMulVec_colMulRow {G H K : Type*} [InvolutiveStar G] [NonUnitalSemiring K]
    {b : H → K} {β a : G → K} (hβa : HasFinitePairing β a) :
    matMulVec (colMulRow b β) a = MulOpposite.op (pairing β a) • b := by
  ext h
  simp only [matMulVec_apply, colMulRow_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, mul_assoc]
  rw [← mul_finsum' _ (b h) (hasFiniteSupport_mul_star hβa), pairing_eq_star_left]

/-- Continuous right `K`-linear map `{𝔊}K →L[Kᵐᵒᵖ] {ℌ}K` induced by `colMulRow b β`
(`Lemma \ref{prpty:04}`). -/
noncomputable def colMulRowCLM {G H K : Type*} [InvolutiveStar G] [Ring K]
    {𝔊 : Filter G} {ℌ : Filter H} (b : FunctSpace H K ℌ)
    (β : FunctSpace G K (filterAdjoint 𝔊)) :
    FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] FunctSpace H K ℌ :=
  leftMulCLM (satisfiesM1_colMulRow b β) (satisfiesM2_colMulRow b β)

theorem colMulRowCLM_def {G H K : Type*} [InvolutiveStar G] [Ring K]
    {𝔊 : Filter G} {ℌ : Filter H} (b : FunctSpace H K ℌ)
    (β : FunctSpace G K (filterAdjoint 𝔊)) :
    colMulRowCLM b β =
      leftMulCLM (satisfiesM1_colMulRow b β) (satisfiesM2_colMulRow b β) := by rfl

@[simp] theorem colMulRowCLM_apply {G H K : Type*} [InvolutiveStar G] [Ring K]
    {𝔊 : Filter G} {ℌ : Filter H} (b : FunctSpace H K ℌ)
    (β : FunctSpace G K (filterAdjoint 𝔊)) (a : FunctSpace G K 𝔊) :
    colMulRowCLM b β a = MulOpposite.op (pairing (β : G → K) (a : G → K)) • b := by
  ext h
  change leftMulCLM (satisfiesM1_colMulRow b β) (satisfiesM2_colMulRow b β) a h = _
  rw [leftMulCLM_apply,
    matMulVec_colMulRow (hasFinitePairing_of_mem_funct_adjoint β.zeroSet_mem a.zeroSet_mem)]
  rfl

end ZeroSetAndOuterProduct

/-! ### Associativity (`Proposition \ref{prpty:06}`) & (`Proposition \ref{prpty:07}`) -/

section AssociativityAndBrackets

private theorem exists_ne_zero_of_finsum_ne_zero {α K : Type*} [AddCommMonoid K] {f : α → K}
    (h : ∑ᶠ x : α, f x ≠ 0) : ∃ x : α, f x ≠ 0 := by
  by_contra hall; push Not at hall; exact h (by simp [hall])

/-- `Proposition \ref{prpty:06}`: three-fold matrix associativity under pairwise definedness and
finite joint support on `H × G`. -/
theorem matMul_assoc_of_finite_support {J H G I K : Type*} [InvolutiveStar H] [InvolutiveStar G]
    [Semiring K] {Υ : Matrix J H K} {Φ : Matrix H G K} {Ψ : Matrix G I K}
    (hΥΦ : MatMulDefined Υ Φ) (hΦΨ : MatMulDefined Φ Ψ)
    (hc : ∀ j i, (Function.support
      (fun p : H × G ↦ Υ j (Star.star p.1) * Φ p.1 (Star.star p.2) * Ψ p.2 i)).Finite) :
    MatMulDefined Υ (matMul Φ Ψ) ∧ MatMulDefined (matMul Υ Φ) Ψ ∧
      matMul Υ (matMul Φ Ψ) = matMul (matMul Υ Φ) Ψ := by
  classical
  rw [matMulDefined_iff] at hΥΦ hΦΨ
  have hL_pair : ∀ j i h, Υ j (Star.star h) * matMul Φ Ψ h i ≠ 0 →
      ∃ g : G, Υ j (Star.star h) * Φ h (Star.star g) * Ψ g i ≠ 0 := fun j i h hh ↦ by
    rw [matMul_apply, mul_finsum' _ (Υ j (Star.star h)) (hΦΨ h i)] at hh
    obtain ⟨g, hg⟩ := exists_ne_zero_of_finsum_ne_zero hh
    exact ⟨g, by simpa only [mul_assoc] using hg⟩
  have hR_pair : ∀ j i g, matMul Υ Φ j (Star.star g) * Ψ g i ≠ 0 →
      ∃ h : H, Υ j (Star.star h) * Φ h (Star.star g) * Ψ g i ≠ 0 := fun j i g hg ↦ by
    rw [matMul_apply, finsum_mul' _ (Ψ g i) (hΥΦ j (Star.star g))] at hg
    exact exists_ne_zero_of_finsum_ne_zero hg
  refine ⟨matMulDefined_iff.mpr fun j i ↦ ((hc j i).image Prod.fst).subset fun h hh ↦
      let ⟨g, hg⟩ := hL_pair j i h hh; ⟨(h, g), hg, rfl⟩,
    matMulDefined_iff.mpr fun j i ↦ ((hc j i).image Prod.snd).subset fun g hg ↦
      let ⟨h, hh⟩ := hR_pair j i g hg; ⟨(h, g), hh, rfl⟩, ?_⟩
  ext j i
  let SH : Finset H := (hc j i).toFinset.image Prod.fst
  let SG : Finset G := (hc j i).toFinset.image Prod.snd
  have hsupp_HG : ∀ h, Function.support
      (fun g ↦ Υ j (Star.star h) * (Φ h (Star.star g) * Ψ g i)) ⊆ (SG : Set G) := fun h g hg ↦
    Finset.mem_coe.mpr <| Finset.mem_image.mpr
      ⟨(h, g), (hc j i).mem_toFinset.mpr (by simpa only [Function.mem_support, mul_assoc] using hg),
        rfl⟩
  have hsupp_GH : ∀ g, Function.support
      (fun h ↦ Υ j (Star.star h) * Φ h (Star.star g) * Ψ g i) ⊆ (SH : Set H) := fun g h hh ↦
    Finset.mem_coe.mpr <| Finset.mem_image.mpr ⟨(h, g), (hc j i).mem_toFinset.mpr hh, rfl⟩
  have hsupp_L : Function.support (fun h ↦ Υ j (Star.star h) * matMul Φ Ψ h i) ⊆ (SH : Set H) :=
    fun h hh ↦ let ⟨g, hg⟩ := hL_pair j i h hh
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(h, g), (hc j i).mem_toFinset.mpr hg, rfl⟩)
  have hsupp_R : Function.support (fun g ↦ matMul Υ Φ j (Star.star g) * Ψ g i) ⊆ (SG : Set G) :=
    fun g hg ↦ let ⟨h, hh⟩ := hR_pair j i g hg
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(h, g), (hc j i).mem_toFinset.mpr hh, rfl⟩)
  rw [matMul_apply, finsum_eq_sum_of_support_subset _ hsupp_L]
  have hL : (∑ h ∈ SH, Υ j (Star.star h) * matMul Φ Ψ h i) =
      ∑ h ∈ SH, ∑ g ∈ SG, Υ j (Star.star h) * Φ h (Star.star g) * Ψ g i :=
    Finset.sum_congr rfl fun h _ ↦ by
      rw [matMul_apply, mul_finsum' _ (Υ j (Star.star h)) (hΦΨ h i),
        finsum_eq_sum_of_support_subset _ (hsupp_HG h)]
      exact Finset.sum_congr rfl fun g _ ↦ (mul_assoc _ _ _).symm
  rw [hL, Finset.sum_comm, matMul_apply, finsum_eq_sum_of_support_subset _ hsupp_R]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [matMul_apply, finsum_mul' _ (Ψ g i) (hΥΦ j (Star.star g)),
    finsum_eq_sum_of_support_subset _ (hsupp_GH g)]

/-- Definedness of `matMulVec (colMulRow b β) c` under `HasFinitePairing β c`. -/
theorem matMulVecDefined_colMulRow {G H K : Type*} [InvolutiveStar G] [SemigroupWithZero K]
    (b : H → K) {β c : G → K} (hβc : HasFinitePairing β c) :
    MatMulVecDefined (colMulRow b β) c := by
  rw [matMulVecDefined_iff]; intro h
  refine (hasFiniteSupport_mul_star hβc).subset fun g hg ↦ ?_
  simp only [Function.mem_support, ne_eq, colMulRow_apply] at hg ⊢
  exact fun h0 ↦ hg (by rw [mul_assoc, h0, mul_zero])

/-- Definedness of `vecMulMat γ (colMulRow b β)` under `HasFinitePairing γ b`. -/
theorem vecMulMatDefined_colMulRow {G H K : Type*} [InvolutiveStar H] [SemigroupWithZero K]
    {γ b : H → K} (β : G → K) (hγb : HasFinitePairing γ b) :
    VecMulMatDefined γ (colMulRow b β) := by
  rw [vecMulMatDefined_iff]; intro g
  refine (hasFiniteSupport_mul_star hγb).subset fun h hh ↦ ?_
  simp only [Function.mem_support, ne_eq, colMulRow_apply] at hh ⊢
  exact fun h0 ↦ hh (by rw [← mul_assoc, h0, zero_mul])

/-- Action of `colMulRow b β` on the right of a row `γ` under `HasFinitePairing γ b`. -/
theorem vecMulMat_colMulRow {G H K : Type*} [InvolutiveStar H] [NonUnitalSemiring K]
    {γ b : H → K} (β : G → K) (hγb : HasFinitePairing γ b) :
    vecMulMat γ (colMulRow b β) = pairing γ b • β := by
  ext g
  simp only [vecMulMat_apply, colMulRow_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  rw [← finsum_mul' _ (β g) (hasFiniteSupport_mul_star hγb), pairing_eq_star_left]

/-- Definedness of `matMul (colMulRow a γ) (colMulRow b β)` under `HasFinitePairing γ b`. -/
theorem matMulDefined_colMulRow_colMulRow {J H G K : Type*} [InvolutiveStar H]
    [SemigroupWithZero K] (a : J → K) {γ b : H → K} (β : G → K) (hγb : HasFinitePairing γ b) :
    MatMulDefined (colMulRow a γ) (colMulRow b β) := by
  rw [matMulDefined_iff]; intro j g
  refine (hasFiniteSupport_mul_star hγb).subset fun h hh ↦ ?_
  simp only [Function.mem_support, ne_eq, colMulRow_apply] at hh ⊢
  exact fun h0 ↦ hh (by
    rw [show a j * γ (Star.star h) * (b h * β g) = a j * (γ (Star.star h) * b h * β g) by
      simp only [mul_assoc], h0, zero_mul, mul_zero])

/-- Moving a scalar between the column and row factors of `colMulRow`. -/
theorem colMulRow_op_smul_left {H G K : Type*} [Semigroup K] (k : K) (a : H → K) (β : G → K) :
    colMulRow (MulOpposite.op k • a) β = colMulRow a (k • β) := by
  ext h g; simp [colMulRow_apply, mul_assoc]

/-- Short 4-factor associativity (`Proposition \ref{prpty:07}`, left form):
`(a · γ) · (b · β) = (a ⟨γ, b⟩) · β`. -/
theorem matMul_colMulRow_colMulRow_left {J H G K : Type*} [InvolutiveStar H]
    [NonUnitalSemiring K] (a : J → K) {γ b : H → K} (β : G → K) (hγb : HasFinitePairing γ b) :
    matMul (colMulRow a γ) (colMulRow b β) = colMulRow (MulOpposite.op (pairing γ b) • a) β := by
  ext j g
  rw [matMul_apply, colMulRow_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  have hfac : (fun h : H ↦ colMulRow a γ j (Star.star h) * colMulRow b β h g) =
      fun h : H ↦ a j * ((γ (Star.star h) * b h) * β g) := funext fun h ↦ by
    simp only [colMulRow_apply, mul_assoc]
  rw [hfac, ← mul_finsum' _ (a j) ((hasFiniteSupport_mul_star hγb).subset fun h hh ↦ by
      simp only [Function.mem_support, ne_eq] at hh ⊢; exact fun h0 ↦ hh (by rw [h0, zero_mul])),
    ← finsum_mul' _ (β g) (hasFiniteSupport_mul_star hγb), ← mul_assoc, pairing_eq_star_left]

/-- Short 4-factor associativity (`Proposition \ref{prpty:07}`, right form):
`(a · γ) · (b · β) = a · (⟨γ, b⟩ β)`. -/
theorem matMul_colMulRow_colMulRow_right {J H G K : Type*} [InvolutiveStar H]
    [NonUnitalSemiring K] (a : J → K) {γ b : H → K} (β : G → K) (hγb : HasFinitePairing γ b) :
    matMul (colMulRow a γ) (colMulRow b β) = colMulRow a (pairing γ b • β) := by
  rw [matMul_colMulRow_colMulRow_left a β hγb, colMulRow_op_smul_left]

/-- Combined statement of `matMul_colMulRow_colMulRow` for both parenthesizations. -/
theorem matMul_colMulRow_colMulRow {J H G K : Type*} [InvolutiveStar H] [NonUnitalSemiring K]
    (a : J → K) {γ b : H → K} (β : G → K) (hγb : HasFinitePairing γ b) :
    matMul (colMulRow a γ) (colMulRow b β) = colMulRow (MulOpposite.op (pairing γ b) • a) β ∧
      matMul (colMulRow a γ) (colMulRow b β) = colMulRow a (pairing γ b • β) :=
  ⟨matMul_colMulRow_colMulRow_left a β hγb, matMul_colMulRow_colMulRow_right a β hγb⟩

/-- Side index type for `AltBracketExpr`: `G` when `true`, `IdStar (ULift Unit)` when `false`. -/
abbrev altSide.{u} (G : Type u) : Bool → Type u
  | true => G
  | false => IdStar (ULift.{u} Unit)

theorem altSide_def.{u} (G : Type u) :
    altSide G = fun b ↦ match b with | true => G | false => IdStar (ULift.{u} Unit) := by rfl

/-- Parenthesized alternating expression tree of columns in `{𝔊}K` and rows in `K{𝔊⊥*}`
(`Proposition \ref{prpty:07}`). -/
inductive AltBracketExpr (G K : Type*) [Star G] [Zero K] (𝔊 : Filter G) :
    Bool → Bool → Type _ where
  | col (b : FunctSpace G K 𝔊) : AltBracketExpr G K 𝔊 true false
  | row (β : FunctSpace G K (filterAdjoint 𝔊)) : AltBracketExpr G K 𝔊 false true
  | mul {l m r : Bool} : AltBracketExpr G K 𝔊 l m → AltBracketExpr G K 𝔊 m r →
      AltBracketExpr G K 𝔊 l r

/-- Flattening an `AltBracketExpr` to its underlying list of columns and rows. -/
def AltBracketExpr.flatten {G K : Type*} [Star G] [Zero K] {𝔊 : Filter G} :
    {l r : Bool} → AltBracketExpr G K 𝔊 l r →
      List (Sum (FunctSpace G K 𝔊) (FunctSpace G K (filterAdjoint 𝔊)))
  | _, _, .col b => [Sum.inl b]
  | _, _, .row β => [Sum.inr β]
  | _, _, .mul e₁ e₂ => e₁.flatten ++ e₂.flatten

@[simp] theorem AltBracketExpr.flatten_col {G K : Type*} [Star G] [Zero K] {𝔊 : Filter G}
    (b : FunctSpace G K 𝔊) : (AltBracketExpr.col b).flatten = [Sum.inl b] := by rfl
@[simp] theorem AltBracketExpr.flatten_row {G K : Type*} [Star G] [Zero K] {𝔊 : Filter G}
    (β : FunctSpace G K (filterAdjoint 𝔊)) :
    (AltBracketExpr.row β).flatten = [Sum.inr β] := by rfl
@[simp] theorem AltBracketExpr.flatten_mul {G K : Type*} [Star G] [Zero K] {𝔊 : Filter G}
    {l m r : Bool} (e₁ : AltBracketExpr G K 𝔊 l m) (e₂ : AltBracketExpr G K 𝔊 m r) :
    (AltBracketExpr.mul e₁ e₂).flatten = e₁.flatten ++ e₂.flatten := by rfl

private noncomputable def mulEval {G K : Type*} [InvolutiveStar G] [Ring K] {l r : Bool} :
    (m : Bool) → Matrix (altSide G l) (altSide G m) K →
      Matrix (altSide G m) (altSide G r) K → Matrix (altSide G l) (altSide G r) K
  | true, M₁, M₂ => matMul M₁ M₂
  | false, M₁, M₂ => matMul M₁ M₂

private def MulDefinedAt {G K : Type*} [InvolutiveStar G] [Ring K] {l r : Bool} :
    (m : Bool) → Matrix (altSide G l) (altSide G m) K →
      Matrix (altSide G m) (altSide G r) K → Prop
  | true, M₁, M₂ => MatMulDefined M₁ M₂
  | false, M₁, M₂ => MatMulDefined M₁ M₂

/-- Evaluating an `AltBracketExpr` as a `Matrix (altSide G l) (altSide G r) K` via `matMul`. -/
noncomputable def AltBracketExpr.eval {G K : Type*} [InvolutiveStar G] [Ring K] {𝔊 : Filter G} :
    {l r : Bool} → AltBracketExpr G K 𝔊 l r → Matrix (altSide G l) (altSide G r) K
  | _, _, .col b => Matrix.of fun g _ ↦ b g
  | _, _, .row β => Matrix.of fun _ g ↦ β g
  | _, _, .mul (m := m) e₁ e₂ => mulEval m e₁.eval e₂.eval

@[simp] theorem AltBracketExpr.eval_col {G K : Type*} [InvolutiveStar G] [Ring K] {𝔊 : Filter G}
    (b : FunctSpace G K 𝔊) :
    (AltBracketExpr.col b).eval = Matrix.of fun g _ ↦ b g := by rfl
@[simp] theorem AltBracketExpr.eval_row {G K : Type*} [InvolutiveStar G] [Ring K] {𝔊 : Filter G}
    (β : FunctSpace G K (filterAdjoint 𝔊)) :
    (AltBracketExpr.row β).eval = Matrix.of fun _ g ↦ β g := by rfl
@[simp] theorem AltBracketExpr.eval_mul_true {G K : Type*} [InvolutiveStar G] [Ring K]
    {𝔊 : Filter G} {l r : Bool} (e₁ : AltBracketExpr G K 𝔊 l true)
    (e₂ : AltBracketExpr G K 𝔊 true r) :
    (AltBracketExpr.mul e₁ e₂).eval = matMul e₁.eval e₂.eval := by rfl
@[simp] theorem AltBracketExpr.eval_mul_false {G K : Type*} [InvolutiveStar G] [Ring K]
    {𝔊 : Filter G} {l r : Bool} (e₁ : AltBracketExpr G K 𝔊 l false)
    (e₂ : AltBracketExpr G K 𝔊 false r) :
    (AltBracketExpr.mul e₁ e₂).eval = matMul e₁.eval e₂.eval := by rfl

/-- Every `mul` node in an `AltBracketExpr` has a defined `*`-twisted matrix product. -/
def AltBracketExpr.AllMulDefined {G K : Type*} [InvolutiveStar G] [Ring K] {𝔊 : Filter G} :
    {l r : Bool} → AltBracketExpr G K 𝔊 l r → Prop
  | _, _, .col _ => True
  | _, _, .row _ => True
  | _, _, .mul (m := m) e₁ e₂ =>
      MulDefinedAt m e₁.eval e₂.eval ∧ e₁.AllMulDefined ∧ e₂.AllMulDefined

@[simp] theorem AltBracketExpr.allMulDefined_col {G K : Type*} [InvolutiveStar G] [Ring K]
    {𝔊 : Filter G} (b : FunctSpace G K 𝔊) :
    (AltBracketExpr.col b).AllMulDefined ↔ True := by rfl
@[simp] theorem AltBracketExpr.allMulDefined_row {G K : Type*} [InvolutiveStar G] [Ring K]
    {𝔊 : Filter G} (β : FunctSpace G K (filterAdjoint 𝔊)) :
    (AltBracketExpr.row β).AllMulDefined ↔ True := by rfl
@[simp] theorem AltBracketExpr.allMulDefined_mul_true {G K : Type*} [InvolutiveStar G] [Ring K]
    {𝔊 : Filter G} {l r : Bool} (e₁ : AltBracketExpr G K 𝔊 l true)
    (e₂ : AltBracketExpr G K 𝔊 true r) :
    (AltBracketExpr.mul e₁ e₂).AllMulDefined ↔
      MatMulDefined e₁.eval e₂.eval ∧ e₁.AllMulDefined ∧ e₂.AllMulDefined := by rfl
@[simp] theorem AltBracketExpr.allMulDefined_mul_false {G K : Type*} [InvolutiveStar G] [Ring K]
    {𝔊 : Filter G} {l r : Bool} (e₁ : AltBracketExpr G K 𝔊 l false)
    (e₂ : AltBracketExpr G K 𝔊 false r) :
    (AltBracketExpr.mul e₁ e₂).AllMulDefined ↔
      MatMulDefined e₁.eval e₂.eval ∧ e₁.AllMulDefined ∧ e₂.AllMulDefined := by rfl

private def EvalShape.{u, v} {G : Type u} {K : Type v} [InvolutiveStar G] [Ring K]
    (𝔊 : Filter G) : (l r : Bool) → Matrix (altSide G l) (altSide G r) K → Prop
  | true, false, M => ∃ b : FunctSpace G K 𝔊, M = Matrix.of fun g _ ↦ b g
  | false, true, M => ∃ β : FunctSpace G K (filterAdjoint 𝔊), M = Matrix.of fun _ g ↦ β g
  | true, true, M =>
      ∃ (b : FunctSpace G K 𝔊) (β : FunctSpace G K (filterAdjoint 𝔊)),
        M = colMulRow (b : G → K) (β : G → K)
  | false, false, M => ∃ k : K, M = Matrix.of fun _ _ ↦ k

private theorem evalShape_eval.{u, v} {G : Type u} {K : Type v} [InvolutiveStar G] [Ring K]
    {𝔊 : Filter G} {l r : Bool} (e : AltBracketExpr G K 𝔊 l r) : EvalShape 𝔊 l r e.eval := by
  induction e with
  | col b => exact ⟨b, rfl⟩
  | row β => exact ⟨β, rfl⟩
  | @mul l m r e₁ e₂ ih₁ ih₂ =>
      cases l <;> cases m <;> cases r
      · rcases ih₁ with ⟨k₁, hk₁⟩; rcases ih₂ with ⟨k₂, hk₂⟩; refine ⟨k₁ * k₂, ?_⟩
        ext u v; rw [AltBracketExpr.eval_mul_false, hk₁, hk₂, matMul_apply, finsum_unique]; rfl
      · rcases ih₁ with ⟨k, hk⟩; rcases ih₂ with ⟨β, hβ⟩; refine ⟨k • β, ?_⟩
        ext u g; rw [AltBracketExpr.eval_mul_false, hk, hβ, matMul_apply, finsum_unique]; rfl
      · rcases ih₁ with ⟨γ, hγ⟩; rcases ih₂ with ⟨b, hb⟩
        refine ⟨pairing (γ : G → K) (b : G → K), ?_⟩
        ext u v; rw [AltBracketExpr.eval_mul_true, hγ, hb, matMul_apply, pairing_eq_star_left]; rfl
      · rcases ih₁ with ⟨γ, hγ⟩; rcases ih₂ with ⟨b, β, hbb⟩
        have hγb := hasFinitePairing_of_mem_funct_adjoint γ.zeroSet_mem b.zeroSet_mem
        refine ⟨pairing (γ : G → K) (b : G → K) • β, ?_⟩; ext u g
        simpa [AltBracketExpr.eval_mul_true, hγ, hbb, matMul_apply, vecMulMat_apply] using
          congrFun (vecMulMat_colMulRow (β : G → K) hγb) g
      · rcases ih₁ with ⟨b, hb⟩; rcases ih₂ with ⟨k, hk⟩
        refine ⟨MulOpposite.op k • b, ?_⟩
        ext g v; rw [AltBracketExpr.eval_mul_false, hb, hk, matMul_apply, finsum_unique]; rfl
      · rcases ih₁ with ⟨b, hb⟩; rcases ih₂ with ⟨β, hβ⟩; refine ⟨b, β, ?_⟩
        ext h g; rw [AltBracketExpr.eval_mul_false, hb, hβ, matMul_apply, finsum_unique,
          colMulRow_apply]; rfl
      · rcases ih₁ with ⟨b, β, hbb⟩; rcases ih₂ with ⟨c, hc⟩
        have hβc := hasFinitePairing_of_mem_funct_adjoint β.zeroSet_mem c.zeroSet_mem
        refine ⟨MulOpposite.op (pairing (β : G → K) (c : G → K)) • b, ?_⟩; ext h v
        simpa [AltBracketExpr.eval_mul_true, hbb, hc, matMul_apply, matMulVec_apply] using
          congrFun (matMulVec_colMulRow (b := (b : G → K)) hβc) h
      · rcases ih₁ with ⟨a, γ, hαγ⟩; rcases ih₂ with ⟨b, β, hbβ⟩
        have hγb := hasFinitePairing_of_mem_funct_adjoint γ.zeroSet_mem b.zeroSet_mem
        refine ⟨MulOpposite.op (pairing (γ : G → K) (b : G → K)) • a, β, ?_⟩
        rw [AltBracketExpr.eval_mul_true, hαγ, hbβ, matMul_colMulRow_colMulRow_left _ _ hγb]; rfl

private theorem evalShape_left_finite {G K : Type*} [InvolutiveStar G] [Ring K] {𝔊 : Filter G}
    {l : Bool} {M₁ : Matrix (altSide G l) G K} (h₁ : EvalShape 𝔊 l true M₁) (u : altSide G l)
    (b : FunctSpace G K 𝔊) : (Function.support (fun h : G ↦ M₁ u (Star.star h) * b h)).Finite := by
  cases l
  · rcases h₁ with ⟨γ, h₁eq⟩; simpa [h₁eq] using hasFiniteSupport_mul_star
      (hasFinitePairing_of_mem_funct_adjoint γ.zeroSet_mem b.zeroSet_mem)
  · rcases h₁ with ⟨a, γ, h₁eq⟩
    refine (hasFiniteSupport_mul_star
      (hasFinitePairing_of_mem_funct_adjoint γ.zeroSet_mem b.zeroSet_mem)).subset
      fun h hh ↦ ?_
    simp only [Function.mem_support, ne_eq, h₁eq, colMulRow_apply] at hh ⊢
    exact fun h0 ↦ hh (by rw [mul_assoc, h0, mul_zero])

private theorem evalShape_right_finite {G K : Type*} [InvolutiveStar G] [Ring K] {𝔊 : Filter G}
    {r : Bool} {M₂ : Matrix G (altSide G r) K} (h₂ : EvalShape 𝔊 true r M₂)
    (β : FunctSpace G K (filterAdjoint 𝔊)) (v : altSide G r) :
    (Function.support (fun g : G ↦ β (Star.star g) * M₂ g v)).Finite := by
  cases r
  · rcases h₂ with ⟨c, h₂eq⟩; simpa [h₂eq] using hasFiniteSupport_mul_star
      (hasFinitePairing_of_mem_funct_adjoint β.zeroSet_mem c.zeroSet_mem)
  · rcases h₂ with ⟨c, δ, h₂eq⟩
    refine (hasFiniteSupport_mul_star
      (hasFinitePairing_of_mem_funct_adjoint β.zeroSet_mem c.zeroSet_mem)).subset
      fun g hg ↦ ?_
    simp only [Function.mem_support, ne_eq, h₂eq, colMulRow_apply] at hg ⊢
    exact fun h0 ↦ hg (by rw [← mul_assoc, h0, zero_mul])

private theorem mulDefinedAt_evalShape.{u, v} {G : Type u} {K : Type v} [InvolutiveStar G]
    [Ring K] (𝔊 : Filter G) {l m r : Bool} {M₁ : Matrix (altSide G l) (altSide G m) K}
    {M₂ : Matrix (altSide G m) (altSide G r) K}
    (h₁ : EvalShape 𝔊 l m M₁) (h₂ : EvalShape 𝔊 m r M₂) : MulDefinedAt m M₁ M₂ := by
  cases m
  · exact matMulDefined_of_finite M₁ M₂
  · rw [MulDefinedAt, matMulDefined_iff]; intro u v; cases r
    · rcases h₂ with ⟨b, h₂eq⟩; simpa [h₂eq] using evalShape_left_finite h₁ u b
    · rcases h₂ with ⟨b, β, h₂eq⟩
      refine (evalShape_left_finite h₁ u b).subset fun h hh ↦ ?_
      simp only [Function.mem_support, ne_eq, h₂eq, colMulRow_apply] at hh ⊢
      exact fun h0 ↦ hh (by rw [← mul_assoc, h0, zero_mul])

/-- Every `mul` node inside an `AltBracketExpr` satisfies `MatMulDefined`. -/
theorem AltBracketExpr.allMulDefined {G K : Type*} [InvolutiveStar G] [Ring K] {𝔊 : Filter G}
    {l r : Bool} (e : AltBracketExpr G K 𝔊 l r) : e.AllMulDefined := by
  induction e with
  | col _ => exact True.intro
  | row _ => exact True.intro
  | mul e₁ e₂ ih₁ ih₂ =>
      exact ⟨mulDefinedAt_evalShape 𝔊 (evalShape_eval e₁) (evalShape_eval e₂), ih₁, ih₂⟩

private theorem eval_mul_assoc.{u, v} {G : Type u} {K : Type v} [InvolutiveStar G] [Ring K]
    {𝔊 : Filter G} {j l m i : Bool} (e₁ : AltBracketExpr G K 𝔊 j l)
    (e₂ : AltBracketExpr G K 𝔊 l m) (e₃ : AltBracketExpr G K 𝔊 m i) :
    mulEval l e₁.eval (mulEval m e₂.eval e₃.eval) =
      mulEval m (mulEval l e₁.eval e₂.eval) e₃.eval := by
  have h1 := evalShape_eval e₁; have h2 := evalShape_eval e₂; have h3 := evalShape_eval e₃
  have h12 := mulDefinedAt_evalShape 𝔊 h1 h2; have h23 := mulDefinedAt_evalShape 𝔊 h2 h3
  cases l <;> cases m
  · exact (matMul_assoc_of_finite_support h12 h23 fun _ _ ↦ Set.toFinite _).2.2
  · refine (matMul_assoc_of_finite_support h12 h23 fun u v ↦ ?_).2.2
    rw [MulDefinedAt, matMulDefined_iff] at h23
    refine ((h23 default v).image (fun g : G ↦ (default, g))).subset fun p hp ↦ ?_
    simp only [Function.mem_support, ne_eq] at hp
    have hp1 := Unique.eq_default p.1; rw [hp1] at hp
    exact ⟨p.2, fun h0 ↦ hp (by dsimp only at h0; rw [mul_assoc, star_trivial, h0, mul_zero]),
      Prod.ext hp1.symm rfl⟩
  · refine (matMul_assoc_of_finite_support h12 h23 fun u v ↦ ?_).2.2
    rw [MulDefinedAt, matMulDefined_iff] at h12
    refine ((h12 u (Star.star default)).image (fun h : G ↦ (h, default))).subset fun p hp ↦ ?_
    simp only [Function.mem_support, ne_eq] at hp
    have hp2 := Unique.eq_default p.2; rw [hp2] at hp
    exact ⟨p.1, fun h0 ↦ hp (by dsimp only at h0; rw [h0, zero_mul]), Prod.ext rfl hp2.symm⟩
  · refine (matMul_assoc_of_finite_support h12 h23 fun u v ↦ ?_).2.2
    rcases h2 with ⟨b, β, h2eq⟩
    refine ((evalShape_left_finite h1 u b).prod (evalShape_right_finite h3 β v)).subset
      fun ⟨h, g⟩ hhg ↦ ?_
    simp only [Function.mem_support, ne_eq, h2eq, colMulRow_apply, Set.mem_prod] at hhg ⊢
    exact ⟨fun h0 ↦ hhg (by rw [← mul_assoc, h0, zero_mul, zero_mul]),
      fun h0 ↦ hhg (by rw [mul_assoc, mul_assoc, h0, mul_zero, mul_zero])⟩

private inductive IsRightAssoc {G K : Type*} [Star G] [Zero K] {𝔊 : Filter G} :
    {l r : Bool} → AltBracketExpr G K 𝔊 l r → Prop
  | col (b : FunctSpace G K 𝔊) : IsRightAssoc (.col b)
  | row (β : FunctSpace G K (filterAdjoint 𝔊)) : IsRightAssoc (.row β)
  | mul_col (b : FunctSpace G K 𝔊) {r : Bool} {e₂ : AltBracketExpr G K 𝔊 false r} :
      IsRightAssoc e₂ → IsRightAssoc (.mul (.col b) e₂)
  | mul_row (β : FunctSpace G K (filterAdjoint 𝔊)) {r : Bool} {e₂ : AltBracketExpr G K 𝔊 true r} :
      IsRightAssoc e₂ → IsRightAssoc (.mul (.row β) e₂)

private def appendRight {G K : Type*} [Star G] [Zero K] {𝔊 : Filter G} :
    {l m r : Bool} → AltBracketExpr G K 𝔊 l m → AltBracketExpr G K 𝔊 m r →
      AltBracketExpr G K 𝔊 l r
  | _, _, _, .col b, e₂ => .mul (.col b) e₂
  | _, _, _, .row β, e₂ => .mul (.row β) e₂
  | _, _, _, .mul a₁ a₂, e₂ => appendRight a₁ (appendRight a₂ e₂)

private def normalizeExpr {G K : Type*} [Star G] [Zero K] {𝔊 : Filter G} :
    {l r : Bool} → AltBracketExpr G K 𝔊 l r → AltBracketExpr G K 𝔊 l r
  | _, _, .col b => .col b
  | _, _, .row β => .row β
  | _, _, .mul e₁ e₂ => appendRight (normalizeExpr e₁) (normalizeExpr e₂)

private theorem isRightAssoc_appendRight {G K : Type*} [Star G] [Zero K] {𝔊 : Filter G}
    {l m r : Bool} {e₁ : AltBracketExpr G K 𝔊 l m} {e₂ : AltBracketExpr G K 𝔊 m r}
    (h₁ : IsRightAssoc e₁) (h₂ : IsRightAssoc e₂) : IsRightAssoc (appendRight e₁ e₂) := by
  induction h₁ generalizing r with
  | col b => exact .mul_col b h₂
  | row β => exact .mul_row β h₂
  | mul_col b _ ih => exact .mul_col b (ih h₂)
  | mul_row β _ ih => exact .mul_row β (ih h₂)

private theorem isRightAssoc_normalizeExpr {G K : Type*} [Star G] [Zero K] {𝔊 : Filter G}
    {l r : Bool} (e : AltBracketExpr G K 𝔊 l r) : IsRightAssoc (normalizeExpr e) := by
  induction e with
  | col b => exact .col b
  | row β => exact .row β
  | mul _ _ ih₁ ih₂ => exact isRightAssoc_appendRight ih₁ ih₂

private theorem flatten_appendRight {G K : Type*} [Star G] [Zero K] {𝔊 : Filter G}
    {l m r : Bool} (e₁ : AltBracketExpr G K 𝔊 l m) (e₂ : AltBracketExpr G K 𝔊 m r) :
    (appendRight e₁ e₂).flatten = e₁.flatten ++ e₂.flatten := by
  induction e₁ generalizing r with
  | col _ | row _ => rfl
  | mul _ _ ih₁ ih₂ =>
      simp only [appendRight, ih₁, ih₂, AltBracketExpr.flatten_mul, List.append_assoc]

private theorem flatten_normalizeExpr {G K : Type*} [Star G] [Zero K] {𝔊 : Filter G}
    {l r : Bool} (e : AltBracketExpr G K 𝔊 l r) : (normalizeExpr e).flatten = e.flatten := by
  induction e with
  | col _ | row _ => rfl
  | mul _ _ ih₁ ih₂ =>
      simp only [normalizeExpr, flatten_appendRight, ih₁, ih₂, AltBracketExpr.flatten_mul]

private theorem eval_appendRight {G K : Type*} [InvolutiveStar G] [Ring K] {𝔊 : Filter G}
    {l m r : Bool} (e₁ : AltBracketExpr G K 𝔊 l m) (e₂ : AltBracketExpr G K 𝔊 m r) :
    (appendRight e₁ e₂).eval = mulEval m e₁.eval e₂.eval := by
  induction e₁ generalizing r with
  | col _ | row _ => rfl
  | mul _ _ ih₁ ih₂ => simp only [appendRight, ih₁, ih₂, AltBracketExpr.eval, eval_mul_assoc]

private theorem eval_normalizeExpr {G K : Type*} [InvolutiveStar G] [Ring K] {𝔊 : Filter G}
    {l r : Bool} (e : AltBracketExpr G K 𝔊 l r) : (normalizeExpr e).eval = e.eval := by
  induction e with
  | col _ | row _ => rfl
  | mul _ _ ih₁ ih₂ => simp only [normalizeExpr, eval_appendRight, ih₁, ih₂, AltBracketExpr.eval]

private theorem flatten_ne_nil {G K : Type*} [Star G] [Zero K] {𝔊 : Filter G}
    {l r : Bool} (e : AltBracketExpr G K 𝔊 l r) : e.flatten ≠ [] := by
  induction e with
  | col _ | row _ => simp
  | mul _ _ ih₁ _ => simp [ih₁]

private theorem eq_of_isRightAssoc_of_flatten_eq {G K : Type*} [Star G] [Zero K] {𝔊 : Filter G}
    {l r : Bool} {e₁ e₂ : AltBracketExpr G K 𝔊 l r}
    (h₁ : IsRightAssoc e₁) (h₂ : IsRightAssoc e₂) (hf : e₁.flatten = e₂.flatten) :
    e₁ = e₂ := by
  induction h₁ with
  | col b₁ =>
      cases h₂ with
      | col b₂ =>
          simp only [AltBracketExpr.flatten_col, List.singleton_inj, Sum.inl.injEq] at hf
          subst hf; rfl
      | mul_col _ _ =>
          simp only [AltBracketExpr.flatten_col, AltBracketExpr.flatten_mul,
            List.singleton_append, List.cons.injEq] at hf
          exact False.elim (flatten_ne_nil _ hf.2.symm)
  | row β₁ =>
      cases h₂ with
      | row β₂ =>
          simp only [AltBracketExpr.flatten_row, List.singleton_inj, Sum.inr.injEq] at hf
          subst hf; rfl
      | mul_row _ _ =>
          simp only [AltBracketExpr.flatten_row, AltBracketExpr.flatten_mul,
            List.singleton_append, List.cons.injEq] at hf
          exact False.elim (flatten_ne_nil _ hf.2.symm)
  | mul_col b₁ _ ih =>
      cases h₂ with
      | col _ =>
          simp only [AltBracketExpr.flatten_mul, AltBracketExpr.flatten_col,
            List.singleton_append, List.cons.injEq] at hf
          exact False.elim (flatten_ne_nil _ hf.2)
      | mul_col b₂ h₂' =>
          simp only [AltBracketExpr.flatten_mul, AltBracketExpr.flatten_col,
            List.singleton_append, List.cons.injEq, Sum.inl.injEq] at hf
          rcases hf with ⟨hb, hbf⟩; subst hb; congr 1; exact ih h₂' hbf
  | mul_row β₁ _ ih =>
      cases h₂ with
      | row _ =>
          simp only [AltBracketExpr.flatten_mul, AltBracketExpr.flatten_row,
            List.singleton_append, List.cons.injEq] at hf
          exact False.elim (flatten_ne_nil _ hf.2)
      | mul_row β₂ h₂' =>
          simp only [AltBracketExpr.flatten_mul, AltBracketExpr.flatten_row,
            List.singleton_append, List.cons.injEq, Sum.inr.injEq] at hf
          rcases hf with ⟨hβ, hbf⟩; subst hβ; congr 1; exact ih h₂' hbf

/-- `Proposition \ref{prpty:07}`: any two parenthesizations `e₁, e₂` of the same alternating
sequence of columns in `{𝔊}K` and rows in `K{𝔊⊥*}` evaluate to the same matrix, and all
intermediate products are defined. -/
theorem AltBracketExpr.eval_eq_of_flatten_eq {G K : Type*} [InvolutiveStar G] [Ring K]
    {𝔊 : Filter G} {l r : Bool} {e₁ e₂ : AltBracketExpr G K 𝔊 l r}
    (hf : e₁.flatten = e₂.flatten) :
    e₁.AllMulDefined ∧ e₂.AllMulDefined ∧ e₁.eval = e₂.eval :=
  ⟨e₁.allMulDefined, e₂.allMulDefined, by
    rw [← eval_normalizeExpr e₁, ← eval_normalizeExpr e₂,
      eq_of_isRightAssoc_of_flatten_eq (isRightAssoc_normalizeExpr e₁)
        (isRightAssoc_normalizeExpr e₂)
        (by rw [flatten_normalizeExpr, flatten_normalizeExpr, hf])]⟩

end AssociativityAndBrackets

/-! ### The finitary operator ring `M₀(𝔊)` (`Proposition \ref{prpty:08}`) -/

section FinitaryOperators

/-- Additive subgroup `M₀(𝔊)` of `Matrix G G K` generated by outer products `a · γ` with
`a : FunctSpace G K 𝔊` and `γ : FunctSpace G K (filterAdjoint 𝔊)` (`main.tex:1847-1852`). -/
def finitaryOpAddSubmonoid (G K : Type*) [Star G] [Ring K] (𝔊 : Filter G) :
    AddSubmonoid (Matrix G G K) :=
  AddSubmonoid.closure
    {Φ : Matrix G G K | ∃ (a : FunctSpace G K 𝔊) (γ : FunctSpace G K (filterAdjoint 𝔊)),
      Φ = colMulRow (a : G → K) (γ : G → K)}

theorem finitaryOpAddSubmonoid_def (G K : Type*) [Star G] [Ring K] (𝔊 : Filter G) :
    finitaryOpAddSubmonoid G K 𝔊 = AddSubmonoid.closure
      {Φ : Matrix G G K | ∃ (a : FunctSpace G K 𝔊) (γ : FunctSpace G K (filterAdjoint 𝔊)),
        Φ = colMulRow (a : G → K) (γ : G → K)} := by rfl

@[simp] theorem colMulRow_mem_finitaryOpAddSubmonoid {G K : Type*} [Star G] [Ring K]
    {𝔊 : Filter G} (a : FunctSpace G K 𝔊) (γ : FunctSpace G K (filterAdjoint 𝔊)) :
    colMulRow (a : G → K) (γ : G → K) ∈ finitaryOpAddSubmonoid G K 𝔊 :=
  AddSubmonoid.subset_closure ⟨a, γ, rfl⟩

private theorem finitaryOpAddSubmonoid_neg_mem {G K : Type*} [Star G] [Ring K] {𝔊 : Filter G}
    {Φ : Matrix G G K} (hΦ : Φ ∈ finitaryOpAddSubmonoid G K 𝔊) :
    -Φ ∈ finitaryOpAddSubmonoid G K 𝔊 := by
  refine AddSubmonoid.closure_induction
    (motive := fun Φ _ ↦ -Φ ∈ finitaryOpAddSubmonoid G K 𝔊) ?_ (by simp)
    (fun _ _ _ _ h1 h2 ↦ by rw [neg_add]; exact add_mem h1 h2) hΦ
  rintro _ ⟨a, γ, rfl⟩
  rw [show -colMulRow (a : G → K) (γ : G → K) =
      colMulRow ((-a : FunctSpace G K 𝔊) : G → K) (γ : G → K) by
    ext i j; simp only [Matrix.neg_apply, colMulRow_apply, FunctSpace.neg_apply, neg_mul]]
  exact colMulRow_mem_finitaryOpAddSubmonoid (-a) γ

private theorem matMul_zero_left {J H G K : Type*} [Star H] [Semiring K] (Φ : Matrix H G K) :
    matMul (0 : Matrix J H K) Φ = 0 := by ext i j; simp [matMul_apply]

private theorem matMul_zero_right {J H G K : Type*} [Star H] [Semiring K] (Φ : Matrix J H K) :
    matMul Φ (0 : Matrix H G K) = 0 := by ext i j; simp [matMul_apply]

private theorem finitaryOpAddSubmonoid_matMul_gen {G K : Type*} [InvolutiveStar G] [Ring K]
    {𝔊 : Filter G} {Φ : Matrix G G K} (hΦ : Φ ∈ finitaryOpAddSubmonoid G K 𝔊)
    (b : FunctSpace G K 𝔊) (β : FunctSpace G K (filterAdjoint 𝔊)) :
    MatMulDefined Φ (colMulRow (b : G → K) (β : G → K)) ∧
      matMul Φ (colMulRow (b : G → K) (β : G → K)) ∈ finitaryOpAddSubmonoid G K 𝔊 := by
  refine AddSubmonoid.closure_induction
    (motive := fun Φ _ ↦ MatMulDefined Φ (colMulRow (b : G → K) (β : G → K)) ∧
      matMul Φ (colMulRow (b : G → K) (β : G → K)) ∈ finitaryOpAddSubmonoid G K 𝔊)
    ?_ ⟨matMulDefined_iff.mpr fun _ _ ↦ by simp, by rw [matMul_zero_left]; exact zero_mem _⟩
    ?_ hΦ
  · rintro _ ⟨a, γ, rfl⟩
    have hγb := hasFinitePairing_of_mem_funct_adjoint γ.zeroSet_mem b.zeroSet_mem
    refine ⟨matMulDefined_colMulRow_colMulRow (a : G → K) (β : G → K) hγb, ?_⟩
    rw [matMul_colMulRow_colMulRow_left (a : G → K) (β : G → K) hγb]
    exact colMulRow_mem_finitaryOpAddSubmonoid
      (MulOpposite.op (pairing (γ : G → K) (b : G → K)) • a) β
  · rintro _ _ _ _ ⟨hd₁, hm₁⟩ ⟨hd₂, hm₂⟩
    exact ⟨matMulDefined_add_left hd₁ hd₂, by rw [matMul_add_left hd₁ hd₂]; exact add_mem hm₁ hm₂⟩

/-- Any two matrices in `M₀(𝔊)` have a defined product lying in `M₀(𝔊)`
(`Proposition \ref{prpty:08}`). -/
theorem finitaryOpAddSubmonoid_matMul {G K : Type*} [InvolutiveStar G] [Ring K] {𝔊 : Filter G}
    {Φ Ψ : Matrix G G K} (hΦ : Φ ∈ finitaryOpAddSubmonoid G K 𝔊)
    (hΨ : Ψ ∈ finitaryOpAddSubmonoid G K 𝔊) :
    MatMulDefined Φ Ψ ∧ matMul Φ Ψ ∈ finitaryOpAddSubmonoid G K 𝔊 := by
  refine AddSubmonoid.closure_induction
    (motive := fun Ψ _ ↦ MatMulDefined Φ Ψ ∧ matMul Φ Ψ ∈ finitaryOpAddSubmonoid G K 𝔊)
    ?_ ⟨matMulDefined_iff.mpr fun _ _ ↦ by simp, by rw [matMul_zero_right]; exact zero_mem _⟩
    ?_ hΨ
  · rintro _ ⟨b, β, rfl⟩; exact finitaryOpAddSubmonoid_matMul_gen hΦ b β
  · rintro _ _ _ _ ⟨hd₁, hm₁⟩ ⟨hd₂, hm₂⟩
    exact ⟨matMulDefined_add_right hd₁ hd₂, by rw [matMul_add_right hd₁ hd₂]; exact add_mem hm₁ hm₂⟩

private theorem finitaryOpAddSubmonoid_matMul_assoc_gen {G K : Type*} [InvolutiveStar G]
    [Ring K] {𝔊 : Filter G} (a : FunctSpace G K 𝔊) (γ : FunctSpace G K (filterAdjoint 𝔊))
    (b : FunctSpace G K 𝔊) (β : FunctSpace G K (filterAdjoint 𝔊))
    (c : FunctSpace G K 𝔊) (δ : FunctSpace G K (filterAdjoint 𝔊)) :
    matMul (matMul (colMulRow (a : G → K) (γ : G → K)) (colMulRow (b : G → K) (β : G → K)))
        (colMulRow (c : G → K) (δ : G → K)) =
      matMul (colMulRow (a : G → K) (γ : G → K))
        (matMul (colMulRow (b : G → K) (β : G → K)) (colMulRow (c : G → K) (δ : G → K))) := by
  have hγb := hasFinitePairing_of_mem_funct_adjoint γ.zeroSet_mem b.zeroSet_mem
  have hβc := hasFinitePairing_of_mem_funct_adjoint β.zeroSet_mem c.zeroSet_mem
  refine (matMul_assoc_of_finite_support
    (matMulDefined_colMulRow_colMulRow (a : G → K) (β : G → K) hγb)
    (matMulDefined_colMulRow_colMulRow (b : G → K) (δ : G → K) hβc) fun j i ↦ ?_).2.2.symm
  refine ((hasFiniteSupport_mul_star hγb).prod (hasFiniteSupport_mul_star hβc)).subset
    fun ⟨h, g⟩ hh ↦ ?_
  simp only [Function.mem_support, ne_eq, colMulRow_apply, Set.mem_prod] at hh ⊢
  exact ⟨fun h0 ↦ hh (by rw [show (a j * γ (Star.star h)) * (b h * β (Star.star g)) =
      a j * ((γ (Star.star h) * b h) * β (Star.star g)) by simp only [mul_assoc],
      h0, zero_mul, mul_zero, zero_mul]),
    fun h0 ↦ hh (by rw [mul_assoc, show (b h * β (Star.star g)) * (c g * δ i) =
      b h * ((β (Star.star g) * c g) * δ i) by simp only [mul_assoc],
      h0, zero_mul, mul_zero, mul_zero])⟩

theorem finitaryOpAddSubmonoid_matMul_assoc {G K : Type*} [InvolutiveStar G] [Ring K]
    {𝔊 : Filter G} {Υ Φ Ψ : Matrix G G K}
    (hΥ : Υ ∈ finitaryOpAddSubmonoid G K 𝔊) (hΦ : Φ ∈ finitaryOpAddSubmonoid G K 𝔊)
    (hΨ : Ψ ∈ finitaryOpAddSubmonoid G K 𝔊) :
    matMul (matMul Υ Φ) Ψ = matMul Υ (matMul Φ Ψ) := by
  have hd {X Y : Matrix G G K} (hX : X ∈ finitaryOpAddSubmonoid G K 𝔊)
      (hY : Y ∈ finitaryOpAddSubmonoid G K 𝔊) := (finitaryOpAddSubmonoid_matMul hX hY).1
  have hm {X Y : Matrix G G K} (hX : X ∈ finitaryOpAddSubmonoid G K 𝔊)
      (hY : Y ∈ finitaryOpAddSubmonoid G K 𝔊) := (finitaryOpAddSubmonoid_matMul hX hY).2
  refine AddSubmonoid.closure_induction
    (motive := fun Υ _ ↦ matMul (matMul Υ Φ) Ψ = matMul Υ (matMul Φ Ψ)) ?_
    (by simp only [matMul_zero_left]) ?_ hΥ
  · rintro _ ⟨a, γ, rfl⟩
    have haγ := colMulRow_mem_finitaryOpAddSubmonoid a γ
    refine AddSubmonoid.closure_induction
      (motive := fun Φ _ ↦ matMul (matMul (colMulRow (a : G → K) (γ : G → K)) Φ) Ψ =
        matMul (colMulRow (a : G → K) (γ : G → K)) (matMul Φ Ψ)) ?_
      (by simp only [matMul_zero_right, matMul_zero_left]) ?_ hΦ
    · rintro _ ⟨b, β, rfl⟩
      have hbβ := colMulRow_mem_finitaryOpAddSubmonoid b β
      refine AddSubmonoid.closure_induction
        (motive := fun Ψ _ ↦ matMul (matMul (colMulRow (a : G → K) (γ : G → K))
            (colMulRow (b : G → K) (β : G → K))) Ψ =
          matMul (colMulRow (a : G → K) (γ : G → K))
            (matMul (colMulRow (b : G → K) (β : G → K)) Ψ)) ?_
        (by simp only [matMul_zero_right]) ?_ hΨ
      · rintro _ ⟨c, δ, rfl⟩; exact finitaryOpAddSubmonoid_matMul_assoc_gen a γ b β c δ
      · rintro _ _ h1 h2 ih1 ih2
        rw [matMul_add_right (hd (hm haγ hbβ) h1) (hd (hm haγ hbβ) h2), ih1, ih2,
          matMul_add_right (hd hbβ h1) (hd hbβ h2),
          matMul_add_right (hd haγ (hm hbβ h1)) (hd haγ (hm hbβ h2))]
    · rintro _ _ h1 h2 ih1 ih2
      rw [matMul_add_right (hd haγ h1) (hd haγ h2),
        matMul_add_left (hd (hm haγ h1) hΨ) (hd (hm haγ h2) hΨ), ih1, ih2,
        matMul_add_left (hd h1 hΨ) (hd h2 hΨ),
        matMul_add_right (hd haγ (hm h1 hΨ)) (hd haγ (hm h2 hΨ))]
  · rintro _ _ h1 h2 ih1 ih2
    rw [matMul_add_left (hd h1 hΦ) (hd h2 hΦ),
      matMul_add_left (hd (hm h1 hΦ) hΨ) (hd (hm h2 hΦ) hΨ), ih1, ih2,
      matMul_add_left (hd h1 (hm hΦ hΨ)) (hd h2 (hm hΦ hΨ))]

/-- Bundled finitary operator ring `M₀(𝔊)` (`main.tex:1847-1870`). -/
@[ext] structure FinitaryOpMatrix (G K : Type*) [Star G] [Ring K] (𝔊 : Filter G) where
  /-- Underlying `G × G` matrix. -/
  toMatrix : Matrix G G K
  /-- Membership in `finitaryOpAddSubmonoid G K 𝔊`. -/
  mem_addSubmonoid' : toMatrix ∈ finitaryOpAddSubmonoid G K 𝔊

theorem FinitaryOpMatrix.toMatrix_injective {G K : Type*} [Star G] [Ring K] {𝔊 : Filter G} :
    Function.Injective (FinitaryOpMatrix.toMatrix : FinitaryOpMatrix G K 𝔊 → Matrix G G K) :=
  fun _ _ h ↦ FinitaryOpMatrix.ext h

theorem FinitaryOpMatrix.mem_addSubmonoid {G K : Type*} [Star G] [Ring K] {𝔊 : Filter G}
    (Φ : FinitaryOpMatrix G K 𝔊) : Φ.toMatrix ∈ finitaryOpAddSubmonoid G K 𝔊 :=
  Φ.mem_addSubmonoid'

/-- Any two elements of `FinitaryOpMatrix G K 𝔊` have a defined `*`-twisted matrix product. -/
theorem FinitaryOpMatrix.matMulDefined {G K : Type*} [InvolutiveStar G] [Ring K] {𝔊 : Filter G}
    (Φ Ψ : FinitaryOpMatrix G K 𝔊) : MatMulDefined Φ.toMatrix Ψ.toMatrix :=
  (finitaryOpAddSubmonoid_matMul Φ.mem_addSubmonoid Ψ.mem_addSubmonoid).1

/-- Outer product constructor `a · γ` in `FinitaryOpMatrix G K 𝔊`. -/
def FinitaryOpMatrix.ofColMulRow {G K : Type*} [Star G] [Ring K] {𝔊 : Filter G}
    (a : FunctSpace G K 𝔊) (γ : FunctSpace G K (filterAdjoint 𝔊)) :
    FinitaryOpMatrix G K 𝔊 :=
  ⟨colMulRow (a : G → K) (γ : G → K), colMulRow_mem_finitaryOpAddSubmonoid a γ⟩

@[simp] theorem FinitaryOpMatrix.toMatrix_ofColMulRow {G K : Type*} [Star G] [Ring K]
    {𝔊 : Filter G} (a : FunctSpace G K 𝔊) (γ : FunctSpace G K (filterAdjoint 𝔊)) :
    (FinitaryOpMatrix.ofColMulRow a γ).toMatrix = colMulRow (a : G → K) (γ : G → K) := by rfl

instance instZeroFinitaryOpMatrix {G K : Type*} [Star G] [Ring K] {𝔊 : Filter G} :
    Zero (FinitaryOpMatrix G K 𝔊) := ⟨⟨0, zero_mem _⟩⟩
instance instInhabitedFinitaryOpMatrix {G K : Type*} [Star G] [Ring K] {𝔊 : Filter G} :
    Inhabited (FinitaryOpMatrix G K 𝔊) := ⟨0⟩
instance instAddFinitaryOpMatrix {G K : Type*} [Star G] [Ring K] {𝔊 : Filter G} :
    Add (FinitaryOpMatrix G K 𝔊) :=
  ⟨fun Φ Ψ ↦ ⟨Φ.toMatrix + Ψ.toMatrix, add_mem Φ.mem_addSubmonoid Ψ.mem_addSubmonoid⟩⟩
instance instNegFinitaryOpMatrix {G K : Type*} [Star G] [Ring K] {𝔊 : Filter G} :
    Neg (FinitaryOpMatrix G K 𝔊) :=
  ⟨fun Φ ↦ ⟨-Φ.toMatrix, by exact finitaryOpAddSubmonoid_neg_mem Φ.mem_addSubmonoid⟩⟩
instance instSubFinitaryOpMatrix {G K : Type*} [Star G] [Ring K] {𝔊 : Filter G} :
    Sub (FinitaryOpMatrix G K 𝔊) :=
  ⟨fun Φ Ψ ↦ ⟨Φ.toMatrix - Ψ.toMatrix, by
    rw [sub_eq_add_neg]
    exact add_mem Φ.mem_addSubmonoid (finitaryOpAddSubmonoid_neg_mem Ψ.mem_addSubmonoid)⟩⟩
noncomputable instance instMulFinitaryOpMatrix {G K : Type*} [InvolutiveStar G] [Ring K]
    {𝔊 : Filter G} : Mul (FinitaryOpMatrix G K 𝔊) :=
  ⟨fun Φ Ψ ↦ ⟨matMul Φ.toMatrix Ψ.toMatrix,
    (finitaryOpAddSubmonoid_matMul Φ.mem_addSubmonoid Ψ.mem_addSubmonoid).2⟩⟩
instance instSMulNatFinitaryOpMatrix {G K : Type*} [Star G] [Ring K] {𝔊 : Filter G} :
    SMul ℕ (FinitaryOpMatrix G K 𝔊) :=
  ⟨fun n Φ ↦ ⟨n • Φ.toMatrix, nsmul_mem Φ.mem_addSubmonoid n⟩⟩
instance instSMulIntFinitaryOpMatrix {G K : Type*} [Star G] [Ring K] {𝔊 : Filter G} :
    SMul ℤ (FinitaryOpMatrix G K 𝔊) :=
  ⟨fun z Φ ↦ ⟨z • Φ.toMatrix, by
    cases z with
    | ofNat n =>
        simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using nsmul_mem Φ.mem_addSubmonoid n
    | negSucc n =>
        rw [negSucc_zsmul]
        exact finitaryOpAddSubmonoid_neg_mem (nsmul_mem Φ.mem_addSubmonoid (n + 1))⟩⟩

@[simp] theorem FinitaryOpMatrix.toMatrix_zero {G K : Type*} [Star G] [Ring K] {𝔊 : Filter G} :
    (0 : FinitaryOpMatrix G K 𝔊).toMatrix = 0 := by rfl
@[simp] theorem FinitaryOpMatrix.toMatrix_add {G K : Type*} [Star G] [Ring K] {𝔊 : Filter G}
    (Φ Ψ : FinitaryOpMatrix G K 𝔊) : (Φ + Ψ).toMatrix = Φ.toMatrix + Ψ.toMatrix := by rfl
@[simp] theorem FinitaryOpMatrix.toMatrix_neg {G K : Type*} [Star G] [Ring K] {𝔊 : Filter G}
    (Φ : FinitaryOpMatrix G K 𝔊) : (-Φ).toMatrix = -Φ.toMatrix := by rfl
@[simp] theorem FinitaryOpMatrix.toMatrix_sub {G K : Type*} [Star G] [Ring K] {𝔊 : Filter G}
    (Φ Ψ : FinitaryOpMatrix G K 𝔊) : (Φ - Ψ).toMatrix = Φ.toMatrix - Ψ.toMatrix := by rfl
@[simp] theorem FinitaryOpMatrix.toMatrix_mul {G K : Type*} [InvolutiveStar G] [Ring K]
    {𝔊 : Filter G} (Φ Ψ : FinitaryOpMatrix G K 𝔊) :
    (Φ * Ψ).toMatrix = matMul Φ.toMatrix Ψ.toMatrix := by rfl

instance instAddCommGroupFinitaryOpMatrix {G K : Type*} [Star G] [Ring K] {𝔊 : Filter G} :
    AddCommGroup (FinitaryOpMatrix G K 𝔊) :=
  FinitaryOpMatrix.toMatrix_injective.addCommGroup _ FinitaryOpMatrix.toMatrix_zero
    FinitaryOpMatrix.toMatrix_add FinitaryOpMatrix.toMatrix_neg FinitaryOpMatrix.toMatrix_sub
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

/-- `Proposition \ref{prpty:08}`: `(M₀(𝔊), +, ·)` is an associative (non-unital) ring. -/
noncomputable instance instNonUnitalRingFinitaryOpMatrix {G K : Type*} [InvolutiveStar G]
    [Ring K] {𝔊 : Filter G} : NonUnitalRing (FinitaryOpMatrix G K 𝔊) where
  mul_assoc Υ Φ Ψ := FinitaryOpMatrix.ext (finitaryOpAddSubmonoid_matMul_assoc Υ.mem_addSubmonoid
    Φ.mem_addSubmonoid Ψ.mem_addSubmonoid)
  zero_mul Φ := by ext i j; simp [matMul_apply]
  mul_zero Φ := by ext i j; simp [matMul_apply]
  left_distrib Υ Φ Ψ := FinitaryOpMatrix.ext
    (matMul_add_right (FinitaryOpMatrix.matMulDefined Υ Φ) (FinitaryOpMatrix.matMulDefined Υ Ψ))
  right_distrib Υ Φ Ψ := FinitaryOpMatrix.ext
    (matMul_add_left (FinitaryOpMatrix.matMulDefined Υ Ψ) (FinitaryOpMatrix.matMulDefined Φ Ψ))

end FinitaryOperators

end Papers.arxiv_1907_00404

end

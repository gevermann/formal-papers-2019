module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthé van der Lee, "Elementary Proof of a
   Theorem of Hawkes, Isaacs and Özaydın", arXiv:1907.00513, https://arxiv.org/abs/1907.00513.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1907_00513.CosetPosetBouc
public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter

/-!
# Character-Ring Integrality of $\varphi_{-1}$ and Vanishing of Trivial Multiplicity

This module formalizes Proposition 6.2 and the vanishing of the
trivial-character multiplicity in the irreducible-character decomposition of Brown's class function
$\varphi_{-1}$ for nontrivial finite groups from Matthé van der Lee, *Elementary Proof of a Theorem
of Hawkes, Isaacs and Özaydın* (`arXiv:1907.00513`, `main.tex`,
Section 6 lines 502–504 and 515–517).

## Main declarations

* **Virtual-character membership and integral linear combinations**:
  - `Papers.arxiv_1907_00513.brownPhiInvClassFunction`: `brownPhiInv G` bundled as a
    `TauCeti.ClassFunction k G`.
  - `Papers.arxiv_1907_00513.brownPhiInv_cast_mem_virtualCharacters`,
    `Papers.arxiv_1907_00513.brownPhiInv_mem_virtualCharacters`: membership in
    `TauCeti.virtualCharacters`.
  - `Papers.arxiv_1907_00513.exists_int_sum_irreducibleCharacter_eq_brownPhiInv_cast`,
    `Papers.arxiv_1907_00513.exists_int_sum_irreducibleCharacter_eq_brownPhiInv`,
    `Papers.arxiv_1907_00513.exists_int_mul_sum_irreducibleCharacter_eq_brownPhiInv`,
    `Papers.arxiv_1907_00513.existsUnique_int_sum_irreducibleCharacter_eq_brownPhiInv`
    (Proposition 6.2): unique integer-coefficient decomposition of $\varphi_{-1}$ into
    irreducible characters.
  - `Papers.arxiv_1907_00513.brownPhiInvIrredCoeff`: the unique integer multiplicity vector.
* **Vanishing of the trivial-character multiplicity**:
  - `Papers.arxiv_1907_00513.characterPairing_brownPhiInvClassFunction_trivial_eq_zero`,
    `Papers.arxiv_1907_00513.trivial_coeff_eq_zero_of_sum_irreducibleCharacter_eq_brownPhiInv`,
    `Papers.arxiv_1907_00513.brownPhiInvIrredCoeff_eq_zero_of_eq_one`,
    `Papers.arxiv_1907_00513.brownPhiInvIrredCoeff_eq_zero_of_one_lt_card`: vanishing of the
    trivial-character coefficient for nontrivial $G$ (`|G| > 1`).
  - `Papers.arxiv_1907_00513.brownPhiInvIrredCoeff_eq_one_of_subsingleton`: sharpness on trivial
    groups.
  - `Papers.arxiv_1907_00513.perm_fin_three_cosetPoset_nonvacuity`: concrete non-vacuity check on
    `Equiv.Perm (Fin 3)` ($S_3$).

## Source correspondence

All references are to `main.tex`, Section 6 (lines 502–504 and
515–517):
* **Proposition 6.2 (lines 502–504)**:
  `Papers.arxiv_1907_00513.brownPhiInv_cast_mem_virtualCharacters`,
  `Papers.arxiv_1907_00513.brownPhiInv_mem_virtualCharacters`,
  `Papers.arxiv_1907_00513.exists_int_sum_irreducibleCharacter_eq_brownPhiInv_cast`,
  `Papers.arxiv_1907_00513.exists_int_sum_irreducibleCharacter_eq_brownPhiInv`,
  `Papers.arxiv_1907_00513.exists_int_mul_sum_irreducibleCharacter_eq_brownPhiInv`,
  `Papers.arxiv_1907_00513.existsUnique_int_sum_irreducibleCharacter_eq_brownPhiInv`.
* **Vanishing of the trivial-character coefficient for nontrivial $G$ (line 516)**:
  `Papers.arxiv_1907_00513.characterPairing_brownPhiInvClassFunction_trivial_eq_zero`,
  `Papers.arxiv_1907_00513.trivial_coeff_eq_zero_of_sum_irreducibleCharacter_eq_brownPhiInv`,
  `Papers.arxiv_1907_00513.brownPhiInvIrredCoeff_eq_zero_of_eq_one`,
  `Papers.arxiv_1907_00513.brownPhiInvIrredCoeff_eq_zero_of_one_lt_card`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1907_00513

open scoped SubgroupOrder CosetOrder

/-! ### 1. Character-ring integrality of `φ_{-1}` and vanishing of the trivial multiplicity -/

section VirtualCharacterAndTrivialMultiplicity

/-- `brownPhiInv G` cast into any ring `k` as a bundled `TauCeti.ClassFunction k G`. -/
noncomputable def brownPhiInvClassFunction (k : Type*) [Ring k] (G : Type*) [Group G]
    [Finite G] : TauCeti.ClassFunction k G :=
  ⟨fun g ↦ (brownPhiInv G g : k),
    TauCeti.ClassFunction.mem_iff.mpr fun g h ↦ by rw [brownPhiInv_conj]⟩

/-- Definitional unfolding of `brownPhiInvClassFunction`. -/
theorem brownPhiInvClassFunction_def (k : Type*) [Ring k] (G : Type*) [Group G] [Finite G] :
    (brownPhiInvClassFunction k G : G → k) = fun g ↦ (brownPhiInv G g : k) := by rfl

@[simp, grind =]
theorem brownPhiInvClassFunction_apply {k : Type*} [Ring k] {G : Type*} [Group G] [Finite G]
    (g : G) : (brownPhiInvClassFunction k G).1 g = (brownPhiInv G g : k) := by rfl

/-- Over any field `k`, the class function `g ↦ (brownPhiInv G g : k)` belongs to the
virtual-character lattice `TauCeti.virtualCharacters k G`. -/
theorem brownPhiInv_cast_mem_virtualCharacters (k : Type*) [Field k] {G : Type*} [Group G]
    [Finite G] :
    (fun g : G ↦ (brownPhiInv G g : k)) ∈ TauCeti.virtualCharacters k G := by
  have : Module.Finite k (MonoidAlgebra k (EvenCosetChains G)) :=
    Module.Finite.of_basis (MonoidAlgebra.basis (EvenCosetChains G) k)
  have : Module.Finite k (MonoidAlgebra k (OddCosetChains G)) :=
    Module.Finite.of_basis (MonoidAlgebra.basis (OddCosetChains G) k)
  rw [TauCeti.mem_virtualCharacters_iff_exists_eq_character_sub_character]
  refine ⟨FDRep.ofShrink (Representation.ofMulAction k G (EvenCosetChains G)),
    FDRep.ofShrink (Representation.ofMulAction k G (OddCosetChains G)), ?_⟩
  funext g
  rw [Pi.sub_apply, FDRep.character_ofShrink, FDRep.character_ofShrink,
    brownPhiInv_cast_eq_char_ofMulAction_sub]

/-- For every finite group `G`, the complex class function `g ↦ (brownPhiInv G g : ℂ)` belongs to
the virtual-character lattice `TauCeti.virtualCharacters ℂ G`. -/
theorem brownPhiInv_mem_virtualCharacters {G : Type*} [Group G] [Finite G] :
    (fun g : G ↦ (brownPhiInv G g : ℂ)) ∈ TauCeti.virtualCharacters ℂ G :=
  brownPhiInv_cast_mem_virtualCharacters ℂ

/-- Over any algebraically closed field `k` in which `|G|` is invertible, the class function
`g ↦ (brownPhiInv G g : k)` is an integral linear combination of the irreducible characters of
`G`. -/
theorem exists_int_sum_irreducibleCharacter_eq_brownPhiInv_cast (k : Type*) [Field k]
    [IsAlgClosed k] {G : Type*} [Group G] [Finite G] [Invertible (Nat.card G : k)] :
    ∃ c : Fin (Nat.card (ConjClasses G)) → ℤ,
      (fun g : G ↦ (brownPhiInv G g : k)) = ∑ i, (c i : k) • TauCeti.irreducibleCharacter k i :=
  TauCeti.mem_virtualCharacters_iff.mp (brownPhiInv_cast_mem_virtualCharacters k)

/-- For every finite group `G`, Brown's class function `φ_{-1}` (`g ↦ (brownPhiInv G g : ℂ)`) is an
integral linear combination of the complex irreducible characters of `G`. -/
theorem exists_int_sum_irreducibleCharacter_eq_brownPhiInv {G : Type*} [Group G] [Finite G] :
    ∃ c : Fin (Nat.card (ConjClasses G)) → ℤ,
      (fun g : G ↦ (brownPhiInv G g : ℂ)) =
        ∑ i, (c i : ℂ) • TauCeti.irreducibleCharacter ℂ i := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact exists_int_sum_irreducibleCharacter_eq_brownPhiInv_cast ℂ

/-- Pointwise complex irreducible-character expansion of `brownPhiInv G` with integer
coefficients. -/
theorem exists_int_mul_sum_irreducibleCharacter_eq_brownPhiInv {G : Type*} [Group G] [Finite G] :
    ∃ c : Fin (Nat.card (ConjClasses G)) → ℤ,
      ∀ g : G, (brownPhiInv G g : ℂ) = ∑ i, (c i : ℂ) * TauCeti.irreducibleCharacter ℂ i g := by
  obtain ⟨c, hc⟩ := exists_int_sum_irreducibleCharacter_eq_brownPhiInv (G := G)
  exact ⟨c, fun g ↦ by simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hc g⟩

/-- By linear independence of complex irreducible characters, the integer coefficient vector of
`brownPhiInv G` in the basis `TauCeti.irreducibleCharacter ℂ` is unique. -/
theorem existsUnique_int_sum_irreducibleCharacter_eq_brownPhiInv {G : Type*} [Group G]
    [Finite G] :
    ∃! c : Fin (Nat.card (ConjClasses G)) → ℤ,
      (fun g : G ↦ (brownPhiInv G g : ℂ)) =
        ∑ i, (c i : ℂ) • TauCeti.irreducibleCharacter ℂ i := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨c, hc⟩ := exists_int_sum_irreducibleCharacter_eq_brownPhiInv (G := G)
  refine ⟨c, hc, fun d hd ↦ funext fun i ↦ ?_⟩
  have hlin := Fintype.linearIndependent_iff.mp
    (TauCeti.linearIndependent_irreducibleCharacter (k := ℂ) (G := G))
  have hsub : ∑ j, ((d j : ℂ) - (c j : ℂ)) • TauCeti.irreducibleCharacter ℂ j = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← hd, ← hc, sub_self]
  exact Int.cast_injective (α := ℂ) (sub_eq_zero.mp (hlin _ hsub i))

/-- The unique integer multiplicity vector of `brownPhiInv G` with respect to the enumerated
complex irreducible characters `TauCeti.irreducibleCharacter ℂ`. -/
noncomputable def brownPhiInvIrredCoeff (G : Type*) [Group G] [Finite G] :
    Fin (Nat.card (ConjClasses G)) → ℤ :=
  (existsUnique_int_sum_irreducibleCharacter_eq_brownPhiInv (G := G)).choose

/-- Defining identity `(fun g ↦ (brownPhiInv G g : ℂ)) = ∑ i, brownPhiInvIrredCoeff G i • χᵢ`. -/
theorem brownPhiInvIrredCoeff_spec (G : Type*) [Group G] [Finite G] :
    (fun g : G ↦ (brownPhiInv G g : ℂ)) =
      ∑ i, (brownPhiInvIrredCoeff G i : ℂ) • TauCeti.irreducibleCharacter ℂ i :=
  (existsUnique_int_sum_irreducibleCharacter_eq_brownPhiInv (G := G)).choose_spec.1

/-- Pointwise evaluation of `brownPhiInv G g` in terms of `brownPhiInvIrredCoeff G`. -/
theorem brownPhiInv_eq_sum_brownPhiInvIrredCoeff {G : Type*} [Group G] [Finite G] (g : G) :
    (brownPhiInv G g : ℂ) =
      ∑ i, (brownPhiInvIrredCoeff G i : ℂ) * TauCeti.irreducibleCharacter ℂ i g := by
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    congr_fun (brownPhiInvIrredCoeff_spec G) g

/-- Uniqueness of `brownPhiInvIrredCoeff G` among integer coefficient vectors expanding
`brownPhiInv G`. -/
theorem brownPhiInvIrredCoeff_unique {G : Type*} [Group G] [Finite G]
    {d : Fin (Nat.card (ConjClasses G)) → ℤ}
    (hd : (fun g : G ↦ (brownPhiInv G g : ℂ)) =
      ∑ i, (d i : ℂ) • TauCeti.irreducibleCharacter ℂ i) :
    d = brownPhiInvIrredCoeff G :=
  (existsUnique_int_sum_irreducibleCharacter_eq_brownPhiInv (G := G)).choose_spec.2 d hd

/-- For any nontrivial finite group `G` and any field `k`, the character pairing of
`brownPhiInvClassFunction k G` with the trivial one-dimensional character vanishes. -/
theorem characterPairing_brownPhiInvClassFunction_trivial_eq_zero (k : Type*) [Field k]
    {G : Type*} [Group G] [Fintype G] [Nontrivial G] :
    TauCeti.ClassFunction.characterPairing (brownPhiInvClassFunction k G)
        (TauCeti.ClassFunction.ofFDRep (FDRep.of (Representation.trivial k G k))) = 0 := by
  rw [TauCeti.ClassFunction.characterPairing_apply]
  have hsum : ∑ g : G, (brownPhiInvClassFunction k G).1 g *
      (TauCeti.ClassFunction.ofFDRep (FDRep.of (Representation.trivial k G k))).1 g⁻¹ = 0 := by
    simp only [brownPhiInvClassFunction_apply, TauCeti.ClassFunction.ofFDRep_apply,
      FDRep.character_of_trivial, mul_one]
    rw [← Int.cast_sum, ← finsum_eq_sum_of_fintype, finsum_brownPhiInv_eq_zero, Int.cast_zero]
  rw [hsum, mul_zero]

/-- Over any algebraically closed field `k` of characteristic zero and any nontrivial finite group
`G`, the integer coefficient of the trivial character `1` in the irreducible-character expansion of
`brownPhiInv G` is zero. -/
theorem trivial_coeff_eq_zero_of_sum_irreducibleCharacter_eq_brownPhiInv
    {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {G : Type*} [Group G] [Finite G]
    [Nontrivial G] [Invertible (Nat.card G : k)]
    {c : Fin (Nat.card (ConjClasses G)) → ℤ}
    (hc : (fun g : G ↦ (brownPhiInv G g : k)) =
      ∑ i, (c i : k) • TauCeti.irreducibleCharacter k i)
    {i₀ : Fin (Nat.card (ConjClasses G))}
    (hi₀ : TauCeti.irreducibleCharacter k i₀ = 1) :
    c i₀ = 0 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let d : Fin (Nat.card (ConjClasses G)) → ℤ := fun i ↦ if i = i₀ then 1 else 0
  have htriv : (TauCeti.ClassFunction.ofFDRep (FDRep.of (Representation.trivial k G k)) : G → k) =
      ∑ i, (d i : k) • TauCeti.irreducibleCharacter k i := by
    rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [d, hj])
      (fun hi₀' ↦ (hi₀' (Finset.mem_univ i₀)).elim)]
    simp only [d, ↓reduceIte, Int.cast_one, one_smul, hi₀]
    exact funext fun g ↦
      (TauCeti.ClassFunction.ofFDRep_apply _ g).trans (FDRep.character_of_trivial (k := k) g)
  have hc' : (brownPhiInvClassFunction k G : G → k) =
      ∑ i, (c i : k) • TauCeti.irreducibleCharacter k i :=
    (brownPhiInvClassFunction_def k G).trans hc
  have hpair := TauCeti.characterPairing_eq_intCast_sum
    (f₁ := brownPhiInvClassFunction k G)
    (f₂ := TauCeti.ClassFunction.ofFDRep (FDRep.of (Representation.trivial k G k))) hc' htriv
  rw [characterPairing_brownPhiInvClassFunction_trivial_eq_zero] at hpair
  have hdsum : ∑ i, c i * d i = c i₀ := by
    rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [d, hj])
      (fun hi₀' ↦ (hi₀' (Finset.mem_univ i₀)).elim)]
    simp [d]
  rw [hdsum] at hpair
  exact Int.cast_eq_zero.mp hpair.symm

/-- For every nontrivial finite group `G`, the coefficient of the trivial character in the
decomposition of `brownPhiInv G` into complex irreducible characters is zero. -/
theorem brownPhiInvIrredCoeff_eq_zero_of_eq_one {G : Type*} [Group G] [Finite G] [Nontrivial G]
    {i₀ : Fin (Nat.card (ConjClasses G))}
    (hi₀ : TauCeti.irreducibleCharacter ℂ i₀ = 1) :
    brownPhiInvIrredCoeff G i₀ = 0 := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact trivial_coeff_eq_zero_of_sum_irreducibleCharacter_eq_brownPhiInv
    (brownPhiInvIrredCoeff_spec G) hi₀

/-- Cardinality-threshold form (`|G| > 1`) of the vanishing of the trivial-character coefficient of
`brownPhiInv G`. -/
theorem brownPhiInvIrredCoeff_eq_zero_of_one_lt_card {G : Type*} [Group G] [Finite G]
    (hG : 1 < Nat.card G) {i₀ : Fin (Nat.card (ConjClasses G))}
    (hi₀ : TauCeti.irreducibleCharacter ℂ i₀ = 1) :
    brownPhiInvIrredCoeff G i₀ = 0 := by
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hG
  exact brownPhiInvIrredCoeff_eq_zero_of_eq_one hi₀

/-- Sharpness of the nontriviality hypothesis `|G| > 1`: on a trivial group `[Subsingleton G]`, the
coefficient of the trivial character in `brownPhiInv G` equals `1`. -/
theorem brownPhiInvIrredCoeff_eq_one_of_subsingleton {G : Type*} [Group G] [Subsingleton G]
    {i₀ : Fin (Nat.card (ConjClasses G))}
    (hi₀ : TauCeti.irreducibleCharacter ℂ i₀ = 1) :
    brownPhiInvIrredCoeff G i₀ = 1 := by
  classical
  let d : Fin (Nat.card (ConjClasses G)) → ℤ := fun i ↦ if i = i₀ then 1 else 0
  have hd : (fun g : G ↦ (brownPhiInv G g : ℂ)) =
      ∑ i, (d i : ℂ) • TauCeti.irreducibleCharacter ℂ i := by
    rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [d, hj])
      (fun hi₀' ↦ (hi₀' (Finset.mem_univ i₀)).elim)]
    simp only [d, ↓reduceIte, Int.cast_one, one_smul, hi₀]
    funext g
    rw [Subsingleton.elim g 1, brownPhiInv_one, Subsingleton.elim (⊥ : Subgroup G) ⊤,
      subgroupTotientInvElem_self, Int.cast_one, Pi.one_apply]
  exact (congr_fun (brownPhiInvIrredCoeff_unique hd) i₀).symm.trans (by simp [d])

end VirtualCharacterAndTrivialMultiplicity

/-! ### 2. Intended-domain non-vacuity check on non-abelian `S₃` (`Equiv.Perm (Fin 3)`) -/

section NonVacuity

private lemma brownPhiInv_perm_fin_three_swap :
    brownPhiInv (Equiv.Perm (Fin 3)) (Equiv.swap 0 1) = -2 := by
  set s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  set H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers s
  have hs_ord : orderOf s = 2 := Equiv.Perm.IsSwap.orderOf ⟨0, 1, by decide, rfl⟩
  have hcardG : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  have hcardH : Nat.card H = 2 := by rw [Nat.card_zpowers, hs_ord]
  have hindH : H.index = 3 := by
    have hmul := H.index_mul_card; rw [hcardH, hcardG] at hmul; omega
  have hIcc_mem : ∀ {K : Subgroup (Equiv.Perm (Fin 3))}, H ≤ K → K = H ∨ K = ⊤ := fun {K} hHK ↦ by
    have hdvd : K.index ∣ 3 := by
      have hmul := Subgroup.relIndex_mul_index hHK
      rw [hindH] at hmul
      exact ⟨H.relIndex K, hmul.symm.trans (mul_comm _ _)⟩
    rcases Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 3) K.index hdvd with h1 | h3
    · exact Or.inr (Subgroup.index_eq_one.mp h1)
    · left
      have hmul := Subgroup.relIndex_mul_index hHK; rw [h3, hindH] at hmul
      have hsub : H.subgroupOf K = ⊤ := Subgroup.index_eq_one.mp (by omega : H.relIndex K = 1)
      have hmap := congr_arg (Subgroup.map K.subtype) hsub
      rw [Subgroup.map_subgroupOf_eq_of_le hHK, ← MonoidHom.range_eq_map, K.range_subtype] at hmap
      exact hmap.symm
  have hne : H ≠ ⊤ := fun htop ↦ by rw [htop, Subgroup.index_top] at hindH; omega
  have hcov : H ⋖ ⊤ := ⟨lt_top_iff_ne_top.mpr hne, fun K hHK hKT ↦ by
    rcases hIcc_mem hHK.le with rfl | rfl <;> [exact hHK.false; exact hKT.false]⟩
  have hIcc : Finset.Icc H (⊤ : Subgroup (Equiv.Perm (Fin 3))) = {H, ⊤} := by
    ext K
    simp only [Finset.mem_Icc, le_top, and_true, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hIcc_mem, by rintro (rfl | rfl); exacts [le_rfl, le_top]⟩
  rw [brownPhiInv_def, subgroupTotientInvElem_apply, hIcc, Finset.sum_pair hne,
    Subgroup.relIndex_top_right, hindH, subgroupMu_of_covBy hcov, Subgroup.relIndex_self,
    subgroupMu_self]
  norm_num

/-- Non-vacuity check on the non-abelian symmetric group `Equiv.Perm (Fin 3)` (`S₃`), exhibiting a
proper non-subgroup right coset in `CosetPoset S₃`, evaluating `φ_{-1}((0 1)) = -2`, confirming
complex virtual-character membership, exhibiting a nonzero irreducible-character multiplicity, and
exhibiting the trivial irreducible character with multiplicity `0`. -/
theorem perm_fin_three_cosetPoset_nonvacuity :
    (∃ κ : CosetPoset (Equiv.Perm (Fin 3)), (1 : Equiv.Perm (Fin 3)) ∉ κ) ∧
      brownPhiInv (Equiv.Perm (Fin 3)) (Equiv.swap 0 1) = -2 ∧
      (fun g : Equiv.Perm (Fin 3) ↦ (brownPhiInv (Equiv.Perm (Fin 3)) g : ℂ)) ∈
        TauCeti.virtualCharacters ℂ (Equiv.Perm (Fin 3)) ∧
      (∃ i, brownPhiInvIrredCoeff (Equiv.Perm (Fin 3)) i ≠ 0) ∧
      (∃ i₀, TauCeti.irreducibleCharacter ℂ i₀ = (1 : Equiv.Perm (Fin 3) → ℂ) ∧
        brownPhiInvIrredCoeff (Equiv.Perm (Fin 3)) i₀ = 0) := by
  let _ : Invertible (Nat.card (Equiv.Perm (Fin 3)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  refine ⟨⟨CosetPoset.ofRightCoset ⊥ (Equiv.swap 0 1), ?_⟩, brownPhiInv_perm_fin_three_swap,
    brownPhiInv_mem_virtualCharacters, ?_, ?_⟩
  · rw [CosetPoset.mem_ofRightCoset, one_mul, Subgroup.mem_bot, inv_eq_one]; decide
  · by_contra hzero
    push Not at hzero
    have heval := brownPhiInv_eq_sum_brownPhiInvIrredCoeff (G := Equiv.Perm (Fin 3))
      (Equiv.swap 0 1)
    simp only [hzero, Int.cast_zero, zero_mul, Finset.sum_const_zero,
      brownPhiInv_perm_fin_three_swap] at heval
    norm_num at heval
  · obtain ⟨i₀, hi₀⟩ := TauCeti.exists_irreducibleCharacter_eq_one ℂ (Equiv.Perm (Fin 3))
    have hi₀' : TauCeti.irreducibleCharacter ℂ i₀ = (1 : Equiv.Perm (Fin 3) → ℂ) := hi₀
    exact ⟨i₀, hi₀', brownPhiInvIrredCoeff_eq_zero_of_eq_one hi₀'⟩

end NonVacuity

end Papers.arxiv_1907_00513

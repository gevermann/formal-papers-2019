module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shiv Narain, Sunil Kumar, Sandeep Kumar, and Gaurav Mittal, "Fuzzy Generalizations Of
Automorphism and Inner Automorphism of Groups", arXiv:1909.11184v3 (2024-05-17),
https://arxiv.org/abs/1909.11184. Original paper copyright (c) 2019-2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.Automorphism.Outer
public import Papers.arxiv_1909_11184.Preliminaries

/-!
# Fuzzy Automorphisms, Fuzzy Permutations, Cayley's Theorem, and Fuzzy Inner Automorphisms

Formalizes Section 3 (*fuzzy automorphism and fuzzy inner automorphism of a group*,
`main.tex:134-206`) and Section 4 (*fuzzy permutation induced by a fuzzy subgroup and Cayley
Theorem*, `main.tex:208-255`) of Shiv Narain, Sunil Kumar, Sandeep Kumar, and Gaurav Mittal,
*Fuzzy Generalizations Of Automorphism and Inner Automorphism of Groups* (`arXiv:1909.11184v3`,
revised 2024-05-17):

- **Fuzzy automorphisms (`FuzzyAut`, Lemmas 3.1–3.6)**: bijective fuzzy endomorphisms
  `FuzzyIso G G`, closure under composition (`FuzzyAut.comp_isFuzzyAut`), associativity
  (`FuzzyAut.comp_assoc_equiv`), fuzzy identity automorphisms (`FuzzyAut.identity_isBijective`,
  `FuzzyAut.comp_identity_equiv`, `FuzzyAut.identity_comp_equiv`), and the inverse fuzzy map
  $g(y, x) = f(x, y)$ (`FuzzyAut.inv_isBijective_and_equiv`, `FuzzyAut.inv_comp_isFuzzyHom`,
  `FuzzyAut.inv_isFuzzyAut`).
- **The groups $A_F(S)$, $A_F(G)$, and $\mathrm{Aut}_F(G)$ (`FuzzyPermGroup`, `FuzzyAutGroup`,
  `main.tex:203`)**: quotients of `FuzzyPerm S` and `FuzzyAut G` by fuzzy-image equivalence
  `f ≡ g` (Definition 2.2, `main.tex:88`), equipped with their `Group` structures under
  composition and canonical isomorphisms `FuzzyPermGroup.toPerm` ($A_F(S) \simeq^*
  \mathrm{Equiv.Perm}\ S$) and `FuzzyAutGroup.toMulAut` ($\mathrm{Aut}_F(G) \simeq^*
  \mathrm{MulAut}\ G$).
- **Induced fuzzy permutations and fuzzy Cayley Theorem (Lemma 4.1, Theorems 4.1–4.2)**:
  given any fuzzy subgroup $\mu \in \mathcal{F}(G)$ satisfying $\mu(x) = 1 \iff x = 1$,
  $f_a^\mu(x, y) = \mu(x^{-1} a^{-1} y)$ is a fuzzy permutation (`inducedPermRel_isFuzzyPerm`,
  `inducedPerm`), the set $A_F^\mu(G) = \{f_a^\mu \mid a \in G\}$ forms a group under composition
  (`InducedFuzzyPerm.instGroup`) embedding into $A_F(G)$ (`InducedFuzzyPerm.toFuzzyPermGroup`),
  and $G \simeq^* A_F^\mu(G)$ (`cayleyMulEquiv`), witnessed on a non-normal three-valued fuzzy
  subgroup of $S_3$ (`permFinThreeNonNormalFuzzySubgroup`).
- **Class-preserving maps and fuzzy inner automorphisms (`IsClassPreserving`,
  `fuzzyInnerAutSubgroup`, Definition 4.1, Lemmas 4.2–4.4)**:
  - Counterexample `not_exists_isLiteralClassPreserving_perm_fin_three` showing that the literal
    biconditional phrasing in Definition 4.1 (`IsLiteralClassPreserving`) is uninhabited on
    non-abelian groups such as $S_3$ (documented in `README.md` under `## Formalization Notes`);
  - Intended class-preserving predicate `IsClassPreserving`
    (`∀ x y, f x y = 1 → ∃ a, y = a⁻¹ * x * a`) and equivalence with
    `∀ x, ∃ a, ∀ y, f x y = 1 ↔ y = a⁻¹ * x * a`;
  - Closure of fuzzy inner automorphisms under composition (`isFuzzyInnerAut_mul`,
    $f_{g_1} \circ f_{g_2} \equiv f_{g_2 g_1}$), inversion (`isFuzzyInnerAut_inv`,
    $f_g^{-1} \equiv f_{g^{-1}}$), normality of $\mathrm{Inn}_F(G)$ in $\mathrm{Aut}_F(G)$
    (`fuzzyInnerAutSubgroup_normal`), and canonical isomorphism
    `fuzzyInnerAutSubgroupMulEquivInnerAut`.

## Main declarations

- `FuzzyAut`, `IsFuzzyAut`, `FuzzyAut.comp_isFuzzyAut`, `FuzzyAut.comp_assoc_equiv`,
  `FuzzyAut.identity_isBijective`, `FuzzyAut.comp_identity_equiv`, `FuzzyAut.identity_comp_equiv`,
  `FuzzyAut.inv_isBijective_and_equiv`, `FuzzyAut.inv_comp_isFuzzyHom`, `FuzzyAut.inv_isFuzzyAut`.
- `fuzzyAutSetoid`, `FuzzyAutGroup`, `FuzzyAutGroup.mk`, `FuzzyAutGroup.instGroup`,
  `FuzzyAutGroup.toMulAut`.
- `IsFuzzyPerm`, `FuzzyPerm`, `fuzzyPermSetoid`, `FuzzyPermGroup`, `FuzzyPermGroup.instGroup`,
  `FuzzyPermGroup.toPerm`.
- `inducedPermRel`, `inducedPermMap`, `inducedPermMap_isBijective`, `inducedPermRel_isFuzzyPerm`,
  `inducedPerm`, `inducedPerm_comp_eq`, `inducedPerm_symm_eq`, `InducedFuzzyPerm`,
  `InducedFuzzyPerm.instGroup`, `InducedFuzzyPerm.toFuzzyPermGroup`,
  `InducedFuzzyPerm.toFuzzyPermGroup_injective`, `cayleyHom`, `cayleyHom_injective`,
  `cayleyHom_surjective`, `cayleyMulEquiv`, `permFinThreeNonNormalFuzzySubgroup`.
- `IsLiteralClassPreserving`, `not_exists_isLiteralClassPreserving_perm_fin_three`,
  `IsClassPreserving`, `isClassPreserving_iff_exists_conj_image`, `IsFuzzyInnerAutRel`,
  `IsFuzzyInnerAut`, `fuzzyInnerAutSet`, `isFuzzyInnerAut_mul`, `fuzzyInnerAut_comp_equiv`,
  `isFuzzyInnerAut_inv`, `fuzzyInnerAut_symm_equiv`, `fuzzyInnerAutSubgroup`,
  `fuzzyInnerAutSubgroup_normal`, `fuzzyInnerAutSubgroupMulEquivInnerAut`.

## Source correspondence

All references are to `main.tex` (`arXiv:1909.11184v3`, Sections 3–4, lines 134–255):
- Fuzzy automorphism definition (`main.tex:137`): `FuzzyAut`, `IsFuzzyAut`.
- Lemma 3.1 (`main.tex:140-152`): `FuzzyAut.comp_isFuzzyAut`.
- Lemma 3.2 (`main.tex:154-163`): `FuzzyAut.comp_assoc_equiv`.
- Lemma 3.3 (`main.tex:166-174`): `FuzzyAut.identity_isBijective`, `FuzzyAut.exists_identity`,
  `FuzzyAut.comp_identity_equiv`, `FuzzyAut.identity_comp_equiv`.
- Lemma 3.4 (`main.tex:177-184`): `FuzzyAut.inv_isBijective_and_equiv`.
- Lemma 3.5 (`main.tex:186-192`): `FuzzyAut.inv_comp_isFuzzyHom`.
- Lemma 3.6 (`main.tex:193-200`): `FuzzyAut.inv_isFuzzyAut`.
- Groups $A_F(S)$, $A_F(G)$, and $\mathrm{Aut}_F(G)$ (`main.tex:203` prose):
  `FuzzyPermGroup.instGroup`, `FuzzyPermGroup.toPerm`, `FuzzyAutGroup.instGroup`,
  `FuzzyAutGroup.toMulAut`.
- Lemma 4.1 (`main.tex:209-213`): `inducedPermRel`, `inducedPermMap`, `inducedPermMap_isBijective`,
  `inducedPermRel_isFuzzyPerm`, `inducedPerm`.
- Theorem 4.1 (`main.tex:215-222`): `InducedFuzzyPerm`, `InducedFuzzyPerm.instGroup`,
  `InducedFuzzyPerm.toFuzzyPermGroup`, `InducedFuzzyPerm.toFuzzyPermGroup_injective`.
- Theorem 4.2 (Cayley Theorem, `main.tex:224-231`): `cayleyHom`, `cayleyHom_injective`,
  `cayleyHom_surjective`, `cayleyMulEquiv`.
- Definition 4.1 (`main.tex:232-234`, see `README.md` `## Formalization Notes`):
  `IsLiteralClassPreserving`, `not_exists_isLiteralClassPreserving_perm_fin_three`,
  `IsClassPreserving`, `IsFuzzyInnerAutRel`, `IsFuzzyInnerAut`, `fuzzyInnerAutSet`.
- Lemma 4.2 (`main.tex:235-240`): `isFuzzyInnerAut_mul`, `fuzzyInnerAut_comp_equiv`.
- Lemma 4.3 (`main.tex:242-248`): `isFuzzyInnerAut_inv`, `fuzzyInnerAut_symm_equiv`.
- Lemma 4.4 (`main.tex:249-255`): `fuzzyInnerAutSubgroup`, `fuzzyInnerAutSubgroup_normal`,
  `fuzzyInnerAutSubgroupMulEquivInnerAut`.
-/

public section

open PaperLib unitInterval

namespace Papers.arxiv_1909_11184

section FuzzyAutomorphisms

/-- A fuzzy relation `f : G → G → unitInterval` is a fuzzy automorphism if it is a bijective
fuzzy homomorphism from `G` to `G`. -/
def IsFuzzyAut {G : Type*} [Group G] (f : G → G → unitInterval) : Prop :=
  IsFuzzyIso f

/-- Definitional unfolding of `IsFuzzyAut`. -/
lemma isFuzzyAut_iff {G : Type*} [Group G] {f : G → G → unitInterval} :
    IsFuzzyAut f ↔ IsFuzzyIso f := by rfl

/-- Bundled fuzzy automorphisms of a group `G`. -/
abbrev FuzzyAut (G : Type*) [Group G] : Type _ := FuzzyIso G G

variable {G : Type*} [Group G]

/-- The relational composition of two fuzzy automorphisms of `G` is again a fuzzy automorphism
of `G`. -/
theorem FuzzyAut.comp_isFuzzyAut (f g : FuzzyAut G) :
    IsFuzzyAut (FuzzyMap.compRel f g) := by
  refine ⟨(FuzzyHom.comp f.toFuzzyHom g.toFuzzyHom).isFuzzyHom, ?_⟩
  change (FuzzyIso.comp f g).toFuzzyMap.IsBijective
  exact (FuzzyIso.comp f g).isBijective

/-- Composition of fuzzy automorphisms is associative modulo `FuzzyMap.Equiv`. -/
theorem FuzzyAut.comp_assoc_equiv (f g h : FuzzyAut G) :
    ((FuzzyIso.comp (FuzzyIso.comp f g) h).toFuzzyMap).Equiv
      ((FuzzyIso.comp f (FuzzyIso.comp g h)).toFuzzyMap) := by
  rw [FuzzyIso.comp_assoc]

/-- Any fuzzy homomorphism `idMap : FuzzyHom G G` satisfying `idMap x y = 1 ↔ x = y` is one-one
and onto. -/
theorem FuzzyAut.identity_isBijective (idMap : FuzzyHom G G)
    (hId : ∀ x y : G, idMap x y = 1 ↔ x = y) : idMap.toFuzzyMap.IsBijective := by
  refine ⟨fun x₁ x₂ y h₁ h₂ ↦ ?_, fun y ↦ ⟨y, (hId y y).mpr rfl⟩⟩
  exact ((hId x₁ y).mp h₁).trans ((hId x₂ y).mp h₂).symm

/-- Existence of a fuzzy identity automorphism on any group `G` via `FuzzyIso.refl G`. -/
theorem FuzzyAut.exists_identity :
    ∃ idMap : FuzzyAut G, ∀ x y : G, idMap x y = 1 ↔ x = y :=
  ⟨FuzzyIso.refl G, FuzzyIso.refl_apply_eq_one_iff⟩

/-- Right identity modulo `FuzzyMap.Equiv`: `f ∘ idMap ≡ f` for any fuzzy identity automorphism
`idMap`. -/
theorem FuzzyAut.comp_identity_equiv (f idMap : FuzzyAut G)
    (hId : ∀ x y : G, idMap x y = 1 ↔ x = y) :
    (FuzzyIso.comp f idMap).toFuzzyMap.Equiv f.toFuzzyMap :=
  FuzzyMap.comp_id_equiv_of_forall hId

/-- Left identity modulo `FuzzyMap.Equiv`: `idMap ∘ f ≡ f` for any fuzzy identity automorphism
`idMap`. -/
theorem FuzzyAut.identity_comp_equiv (f idMap : FuzzyAut G)
    (hId : ∀ x y : G, idMap x y = 1 ↔ x = y) :
    (FuzzyIso.comp idMap f).toFuzzyMap.Equiv f.toFuzzyMap :=
  FuzzyMap.id_comp_equiv_of_forall hId

/-- The reversed relation `g(y, x) = f(x, y)` of a fuzzy automorphism `f` defines a bijective
fuzzy map satisfying `g ∘ f ≡ idMap ≡ f ∘ g`. -/
theorem FuzzyAut.inv_isBijective_and_equiv (f idMap : FuzzyAut G)
    (hId : ∀ x y : G, idMap x y = 1 ↔ x = y) :
    (f.toFuzzyMap.inv f.isBijective).IsBijective ∧
      ((f.toFuzzyMap.inv f.isBijective).comp f.toFuzzyMap).Equiv idMap.toFuzzyMap ∧
      (f.toFuzzyMap.comp (f.toFuzzyMap.inv f.isBijective)).Equiv idMap.toFuzzyMap :=
  ⟨f.toFuzzyMap.inv_isBijective f.isBijective,
    f.toFuzzyMap.inv_comp_equiv f.isBijective idMap.toFuzzyMap hId,
    f.toFuzzyMap.comp_inv_equiv f.isBijective idMap.toFuzzyMap hId⟩

/-- The composite `(f.toFuzzyMap.inv f.isBijective).comp f.toFuzzyMap` is a fuzzy
homomorphism. -/
theorem FuzzyAut.inv_comp_isFuzzyHom (f : FuzzyAut G) :
    IsFuzzyHom ((f.toFuzzyMap.inv f.isBijective).comp f.toFuzzyMap) :=
  FuzzyIso.inv_comp_isFuzzyHom f

/-- The reversed relation `FuzzyMap.invRel f` of a fuzzy automorphism `f` is a fuzzy
automorphism. -/
theorem FuzzyAut.inv_isFuzzyAut (f : FuzzyAut G) : IsFuzzyAut (FuzzyMap.invRel f) :=
  ⟨f.symm.isFuzzyHom, f.symm.isBijective⟩

end FuzzyAutomorphisms

section FuzzyAutGroupSection

/-- Setoid on `FuzzyAut G` identifying fuzzy automorphisms with identical fuzzy images
(`FuzzyMap.Equiv`). -/
@[expose] def fuzzyAutSetoid (G : Type*) [Group G] : Setoid (FuzzyAut G) where
  r f g := f.toFuzzyMap.Equiv g.toFuzzyMap
  iseqv := ⟨fun f ↦ FuzzyMap.equiv_refl f.toFuzzyMap,
    fun h ↦ FuzzyMap.equiv_symm h,
    fun h₁ h₂ ↦ FuzzyMap.equiv_trans h₁ h₂⟩

/-- Unfolding of the setoid relation on `FuzzyAut G`. -/
lemma fuzzyAutSetoid_r {G : Type*} [Group G] {f g : FuzzyAut G} :
    (fuzzyAutSetoid G).r f g ↔ f.toFuzzyMap.Equiv g.toFuzzyMap := by rfl

/-- The group `Aut_F(G)` of fuzzy automorphisms of `G` modulo fuzzy-image equivalence (`≡`). -/
@[expose] def FuzzyAutGroup (G : Type*) [Group G] : Type _ :=
  Quotient (fuzzyAutSetoid G)

namespace FuzzyAutGroup

variable {G : Type*} [Group G]

/-- Quotient projection `FuzzyAut G → FuzzyAutGroup G`. -/
@[expose] def mk (f : FuzzyAut G) : FuzzyAutGroup G :=
  Quotient.mk (fuzzyAutSetoid G) f

/-- Induction principle on `FuzzyAutGroup G` via quotient representatives. -/
@[elab_as_elim]
theorem inductionOn {motive : FuzzyAutGroup G → Prop} (a : FuzzyAutGroup G)
    (h : ∀ f : FuzzyAut G, motive (mk f)) : motive a :=
  Quotient.inductionOn a h

/-- Characterization of equality in `FuzzyAutGroup G`. -/
theorem mk_eq_mk_iff {f g : FuzzyAut G} :
    mk f = mk g ↔ f.toFuzzyMap.Equiv g.toFuzzyMap :=
  Quotient.eq

/-- The quotient `FuzzyAutGroup G` (`Aut_F(G)`) forms a group under fuzzy-map composition. -/
noncomputable instance instGroup : Group (FuzzyAutGroup G) where
  mul := Quotient.lift₂ (fun f g ↦ mk (FuzzyIso.comp f g)) fun _ _ _ _ hf hg ↦
    Quotient.sound (FuzzyMap.comp_congr hf hg)
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun f g h ↦
    Quotient.sound (by
      change ((FuzzyIso.comp (FuzzyIso.comp f g) h).toFuzzyMap).Equiv _
      rw [FuzzyIso.comp_assoc])
  one := mk (FuzzyIso.refl G)
  one_mul a := Quotient.inductionOn a fun f ↦
    Quotient.sound (FuzzyAut.identity_comp_equiv f (FuzzyIso.refl G)
      FuzzyIso.refl_apply_eq_one_iff)
  mul_one a := Quotient.inductionOn a fun f ↦
    Quotient.sound (FuzzyAut.comp_identity_equiv f (FuzzyIso.refl G)
      FuzzyIso.refl_apply_eq_one_iff)
  inv := Quotient.lift (fun f ↦ mk f.symm) fun _ _ h ↦
    Quotient.sound (FuzzyIso.symm_congr h)
  inv_mul_cancel a := Quotient.inductionOn a fun f ↦
    Quotient.sound (f.symm_comp_equiv (FuzzyIso.refl G) FuzzyIso.refl_apply_eq_one_iff)

/-- Multiplication of classes in `FuzzyAutGroup G` agrees with `FuzzyIso.comp`. -/
@[simp, grind =] lemma mk_mul (f g : FuzzyAut G) :
    mk f * mk g = mk (FuzzyIso.comp f g) := by rfl

/-- The identity element of `FuzzyAutGroup G` is the class of `FuzzyIso.refl G`. -/
lemma one_eq_mk_refl : (1 : FuzzyAutGroup G) = mk (FuzzyIso.refl G) := by rfl

/-- Any fuzzy identity automorphism `idMap` with `idMap x y = 1 ↔ x = y` represents `1` in
`FuzzyAutGroup G`. -/
theorem mk_eq_one_of_identity {idMap : FuzzyAut G}
    (hId : ∀ x y : G, idMap x y = 1 ↔ x = y) : mk idMap = 1 := by
  rw [one_eq_mk_refl, mk_eq_mk_iff]
  intro x
  have h1 : idMap.image x = x :=
    (idMap.toFuzzyMap.eq_image_of_apply_eq_one ((hId x x).mpr rfl)).symm
  rw [FuzzyIso.refl_image]
  exact h1

/-- Inversion of classes in `FuzzyAutGroup G` agrees with `FuzzyIso.symm`. -/
@[simp, grind =] lemma mk_inv (f : FuzzyAut G) : (mk f)⁻¹ = mk f.symm := by rfl

/-- Canonical group isomorphism `FuzzyAutGroup G ≃* MulAut G` sending `[f]` to `f.toMulEquiv`. -/
noncomputable def toMulAut : FuzzyAutGroup G ≃* MulAut G where
  toFun := Quotient.lift (fun f ↦ f.toMulEquiv) fun f₁ f₂ h ↦ by
    ext x
    exact h x
  invFun φ := mk (FuzzyIso.crisp φ)
  left_inv a := Quotient.inductionOn a fun f ↦ Quotient.sound fun x ↦ by
    change (FuzzyIso.crisp (Quotient.lift (fun g : FuzzyAut G ↦ g.toMulEquiv) _ ⟦f⟧)).image x =
      f.image x
    rw [FuzzyIso.crisp_image, Quotient.lift_mk, FuzzyIso.toMulEquiv_apply]
  right_inv φ := by
    ext x
    change (FuzzyIso.crisp φ).toMulEquiv x = φ x
    rw [FuzzyIso.toMulEquiv_apply, FuzzyIso.crisp_image]
  map_mul' a b := Quotient.inductionOn₂ a b fun f g ↦ by
    ext x
    change (FuzzyIso.comp f g).toMulEquiv x = (f.toMulEquiv * g.toMulEquiv) x
    simp

/-- Evaluation of `FuzzyAutGroup.toMulAut` on `mk f`. -/
@[simp, grind =] lemma toMulAut_mk (f : FuzzyAut G) :
    toMulAut (mk f) = f.toMulEquiv := by rfl

/-- Inverse evaluation of `FuzzyAutGroup.toMulAut` on `φ : MulAut G`. -/
@[simp, grind =] lemma toMulAut_symm_apply (φ : MulAut G) :
    (toMulAut (G := G)).symm φ = mk (FuzzyIso.crisp φ) := by rfl

end FuzzyAutGroup

end FuzzyAutGroupSection

section FuzzyPermutationsAndCayley

/-- A fuzzy relation `f : S → S → unitInterval` is a fuzzy permutation on `S` if it is a bijective
fuzzy map from `S` to `S`. -/
def IsFuzzyPerm {S : Type*} (f : S → S → unitInterval) : Prop :=
  ∃ hf : IsFuzzyMap f, (FuzzyMap.ofIsFuzzyMap f hf).IsBijective

/-- Definitional unfolding of `IsFuzzyPerm`. -/
@[simp, grind =] lemma isFuzzyPerm_iff {S : Type*} {f : S → S → unitInterval} :
    IsFuzzyPerm f ↔ ∃ hf : IsFuzzyMap f, (FuzzyMap.ofIsFuzzyMap f hf).IsBijective := by rfl

/-- A bundled fuzzy permutation (bijective fuzzy map) on a type `S`. -/
@[ext]
structure FuzzyPerm (S : Type*) extends FuzzyMap S S where
  /-- Bijectivity of the underlying fuzzy map. -/
  isBijective' : toFuzzyMap.IsBijective

namespace FuzzyPerm

/-- Coercion of `FuzzyPerm S` to its underlying relation `S → S → unitInterval`. -/
instance instCoeFun {S : Type*} :
    CoeFun (FuzzyPerm S) (fun _ ↦ S → S → unitInterval) where
  coe f := f.toFuzzyMap

/-- Every `FuzzyPerm` is bijective. -/
lemma isBijective {S : Type*} (f : FuzzyPerm S) : f.toFuzzyMap.IsBijective :=
  f.isBijective'

/-- Crisp identity fuzzy permutation on `S`. -/
noncomputable def refl (S : Type*) : FuzzyPerm S where
  toFuzzyMap := FuzzyMap.id S
  isBijective' := by
    rw [FuzzyMap.isBijective_iff_bijective_image]
    have himg : (FuzzyMap.id S).image = _root_.id := funext FuzzyMap.image_id
    rw [himg]
    exact Function.bijective_id

section

variable {S : Type*}

/-- Fuzzy image under `FuzzyPerm.refl S` is the identity. -/
@[simp, grind =] lemma refl_image (x : S) : (refl S).image x = x := by
  exact FuzzyMap.image_id x

/-- Characterization of `(FuzzyPerm.refl S) x y = 1`. -/
lemma refl_apply_eq_one_iff (x y : S) : refl S x y = 1 ↔ x = y := by
  rw [FuzzyMap.apply_eq_one_iff, refl_image, eq_comm]

/-- Classical permutation `Equiv.Perm S` induced by `f : FuzzyPerm S`. -/
noncomputable def toPerm (f : FuzzyPerm S) : Equiv.Perm S :=
  Equiv.ofBijective f.image ((FuzzyMap.isBijective_iff_bijective_image).mp f.isBijective)

/-- Evaluation of `FuzzyPerm.toPerm` equals `FuzzyMap.image`. -/
@[simp, grind =] lemma toPerm_apply (f : FuzzyPerm S) (x : S) : f.toPerm x = f.image x := by rfl

/-- Crisp fuzzy permutation induced by a classical permutation `e : Equiv.Perm S`. -/
noncomputable def crisp (e : Equiv.Perm S) : FuzzyPerm S where
  toFuzzyMap := FuzzyMap.crisp e
  isBijective' := by
    rw [FuzzyMap.isBijective_iff_bijective_image]
    have himg : (FuzzyMap.crisp e).image = e := funext (FuzzyMap.image_crisp e)
    rw [himg]
    exact e.bijective

/-- Fuzzy image under `FuzzyPerm.crisp e`. -/
@[simp, grind =] lemma crisp_image (e : Equiv.Perm S) (x : S) : (crisp e).image x = e x := by
  exact FuzzyMap.image_crisp e x

/-- Composition of fuzzy permutations. -/
noncomputable def comp (f g : FuzzyPerm S) : FuzzyPerm S where
  toFuzzyMap := f.toFuzzyMap.comp g.toFuzzyMap
  isBijective' := f.isBijective.comp g.isBijective

/-- Pointwise evaluation of `FuzzyPerm.comp`. -/
@[simp, grind =] lemma comp_apply (f g : FuzzyPerm S) (x y : S) :
    comp f g x y = f (g.image x) y := by
  exact FuzzyMap.comp_apply f.toFuzzyMap g.toFuzzyMap x y

/-- Fuzzy image under `FuzzyPerm.comp`. -/
@[simp, grind =] lemma image_comp (f g : FuzzyPerm S) (x : S) :
    (comp f g).image x = f.image (g.image x) := by
  exact FuzzyMap.image_comp f.toFuzzyMap g.toFuzzyMap x

/-- Associativity of fuzzy permutation composition. -/
theorem comp_assoc (f g h : FuzzyPerm S) : comp (comp f g) h = comp f (comp g h) := by
  ext x y
  simp

/-- The inverse fuzzy permutation `f.symm : FuzzyPerm S`, given by `f.symm y x = f x y`. -/
def symm (f : FuzzyPerm S) : FuzzyPerm S where
  toFuzzyMap := f.toFuzzyMap.inv f.isBijective
  isBijective' := f.toFuzzyMap.inv_isBijective f.isBijective

/-- Pointwise evaluation of `FuzzyPerm.symm`. -/
@[simp, grind =] lemma symm_apply (f : FuzzyPerm S) (y x : S) : f.symm y x = f x y := by rfl

/-- Fuzzy image under `FuzzyPerm.symm`. -/
@[simp, grind =] lemma symm_image (f : FuzzyPerm S) (y : S) : f.symm.image y = f.toPerm.symm y := by
  apply f.toPerm.injective
  rw [Equiv.apply_symm_apply]
  exact FuzzyMap.image_image_inv f.toFuzzyMap f.isBijective y

/-- `FuzzyPerm.symm` preserves `FuzzyMap.Equiv`. -/
theorem symm_congr {f₁ f₂ : FuzzyPerm S} (h : f₁.toFuzzyMap.Equiv f₂.toFuzzyMap) :
    f₁.symm.toFuzzyMap.Equiv f₂.symm.toFuzzyMap := by
  intro y
  have h1 : f₁.image (f₁.symm.image y) = f₁.image (f₂.symm.image y) := by
    rw [symm_image, symm_image, ← toPerm_apply f₁, f₁.toPerm.apply_symm_apply,
      h (f₂.toPerm.symm y), ← toPerm_apply f₂, f₂.toPerm.apply_symm_apply]
  exact f₁.toPerm.injective h1

end

end FuzzyPerm

/-- Setoid on `FuzzyPerm S` identifying fuzzy permutations with identical fuzzy images
(`FuzzyMap.Equiv`). -/
@[expose] def fuzzyPermSetoid (S : Type*) : Setoid (FuzzyPerm S) where
  r f g := f.toFuzzyMap.Equiv g.toFuzzyMap
  iseqv := ⟨fun f ↦ FuzzyMap.equiv_refl f.toFuzzyMap,
    fun h ↦ FuzzyMap.equiv_symm h,
    fun h₁ h₂ ↦ FuzzyMap.equiv_trans h₁ h₂⟩

/-- The fuzzy permutation group `A_F(S)` of bijective fuzzy maps on `S` modulo fuzzy-image
equivalence (`≡`). -/
@[expose] def FuzzyPermGroup (S : Type*) : Type _ :=
  Quotient (fuzzyPermSetoid S)

namespace FuzzyPermGroup

variable {S : Type*}

/-- Quotient projection `FuzzyPerm S → FuzzyPermGroup S`. -/
@[expose] def mk (f : FuzzyPerm S) : FuzzyPermGroup S :=
  Quotient.mk (fuzzyPermSetoid S) f

/-- Characterization of equality in `FuzzyPermGroup S`. -/
theorem mk_eq_mk_iff {f g : FuzzyPerm S} :
    mk f = mk g ↔ f.toFuzzyMap.Equiv g.toFuzzyMap :=
  Quotient.eq

/-- The quotient `FuzzyPermGroup S` (`A_F(S)`) forms a group under fuzzy-map composition. -/
noncomputable instance instGroup : Group (FuzzyPermGroup S) where
  mul := Quotient.lift₂ (fun f g ↦ mk (FuzzyPerm.comp f g)) fun _ _ _ _ hf hg ↦
    Quotient.sound (by exact FuzzyMap.comp_congr hf hg)
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun f g h ↦
    Quotient.sound (by
      change ((FuzzyPerm.comp (FuzzyPerm.comp f g) h).toFuzzyMap).Equiv _
      rw [FuzzyPerm.comp_assoc])
  one := mk (FuzzyPerm.refl S)
  one_mul a := Quotient.inductionOn a fun f ↦
    Quotient.sound (by exact FuzzyMap.id_comp_equiv_of_forall FuzzyPerm.refl_apply_eq_one_iff)
  mul_one a := Quotient.inductionOn a fun f ↦
    Quotient.sound (by exact FuzzyMap.comp_id_equiv_of_forall FuzzyPerm.refl_apply_eq_one_iff)
  inv := Quotient.lift (fun f ↦ mk f.symm) fun _ _ h ↦
    Quotient.sound (by exact FuzzyPerm.symm_congr h)
  inv_mul_cancel a := Quotient.inductionOn a fun f ↦
    Quotient.sound (by
      exact f.toFuzzyMap.inv_comp_equiv f.isBijective (FuzzyPerm.refl S).toFuzzyMap
        FuzzyPerm.refl_apply_eq_one_iff)

/-- Multiplication of classes in `FuzzyPermGroup S` agrees with `FuzzyPerm.comp`. -/
@[simp, grind =] lemma mk_mul (f g : FuzzyPerm S) :
    mk f * mk g = mk (FuzzyPerm.comp f g) := by rfl

/-- The identity element of `FuzzyPermGroup S` is the class of `FuzzyPerm.refl S`. -/
lemma one_eq_mk_refl : (1 : FuzzyPermGroup S) = mk (FuzzyPerm.refl S) := by rfl

/-- Any fuzzy identity permutation `idMap` with `idMap x y = 1 ↔ x = y` represents `1` in
`FuzzyPermGroup S`. -/
theorem mk_eq_one_of_identity {idMap : FuzzyPerm S}
    (hId : ∀ x y : S, idMap x y = 1 ↔ x = y) : mk idMap = 1 := by
  rw [one_eq_mk_refl, mk_eq_mk_iff]
  intro x
  have h1 : idMap.image x = x :=
    (idMap.toFuzzyMap.eq_image_of_apply_eq_one ((hId x x).mpr rfl)).symm
  rw [FuzzyPerm.refl_image]
  exact h1

/-- Canonical group isomorphism `FuzzyPermGroup S ≃* Equiv.Perm S` sending `[f]` to `f.toPerm`. -/
noncomputable def toPerm : FuzzyPermGroup S ≃* Equiv.Perm S where
  toFun := Quotient.lift (fun f ↦ f.toPerm) fun f₁ f₂ h ↦ by
    ext x
    exact h x
  invFun e := mk (FuzzyPerm.crisp e)
  left_inv a := Quotient.inductionOn a fun f ↦ Quotient.sound fun x ↦ by
    change (FuzzyPerm.crisp (Quotient.lift (fun g : FuzzyPerm S ↦ g.toPerm) _ ⟦f⟧)).image x =
      f.image x
    rw [FuzzyPerm.crisp_image, Quotient.lift_mk, FuzzyPerm.toPerm_apply]
  right_inv e := by
    ext x
    change (FuzzyPerm.crisp e).toPerm x = e x
    rw [FuzzyPerm.toPerm_apply, FuzzyPerm.crisp_image]
  map_mul' a b := Quotient.inductionOn₂ a b fun f g ↦ by
    ext x
    change (FuzzyPerm.comp f g).toPerm x = (f.toPerm * g.toPerm) x
    simp

/-- Evaluation of `FuzzyPermGroup.toPerm` on `mk f`. -/
@[simp, grind =] lemma toPerm_mk (f : FuzzyPerm S) : toPerm (mk f) = f.toPerm := by rfl

end FuzzyPermGroup

section InducedFuzzyPermSection

variable {G : Type*} [Group G]

/-- The fuzzy relation `f_a^μ(x, y) = μ(x⁻¹ * a⁻¹ * y)` induced by a fuzzy subgroup `μ` and an
element `a : G` (Lemma 4.1, `main.tex:209-213`). -/
def inducedPermRel (μ : FuzzySubgroup G) (a x y : G) : unitInterval :=
  μ (x⁻¹ * a⁻¹ * y)

/-- Definitional unfolding of `inducedPermRel`. -/
lemma inducedPermRel_def (μ : FuzzySubgroup G) (a x y : G) :
    inducedPermRel μ a x y = μ (x⁻¹ * a⁻¹ * y) := by rfl

/-- `inducedPermRel μ a` is a fuzzy map sending each `x : G` to `a * x`. -/
noncomputable def inducedPermMap (μ : FuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (a : G) :
    FuzzyMap G G where
  memRel := inducedPermRel μ a
  existsUnique_one x := by
    refine ⟨a * x, ?_, fun y hy ↦ ?_⟩
    · dsimp only
      rw [inducedPermRel_def, (by group : x⁻¹ * a⁻¹ * (a * x) = 1)]
      exact (hμ 1).mpr rfl
    · dsimp only at hy
      rw [inducedPermRel_def, hμ] at hy
      calc
        y = a * x * (x⁻¹ * a⁻¹ * y) := by group
        _ = a * x * 1 := by rw [hy]
        _ = a * x := mul_one _

/-- Pointwise evaluation of `inducedPermMap`. -/
@[simp, grind =] lemma inducedPermMap_apply (μ : FuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (a x y : G) :
    inducedPermMap μ hμ a x y = μ (x⁻¹ * a⁻¹ * y) := by rfl

/-- The fuzzy image of `x` under `inducedPermMap μ hμ a` is `a * x`. -/
@[simp, grind =] theorem inducedPermMap_image (μ : FuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (a x : G) :
    (inducedPermMap μ hμ a).image x = a * x :=
  ((inducedPermMap μ hμ a).eq_image_of_apply_eq_one (by
    rw [inducedPermMap_apply, (by group : x⁻¹ * a⁻¹ * (a * x) = 1)]
    exact (hμ 1).mpr rfl)).symm

/-- Lemma 4.1 (`main.tex:209-213`): for `μ : FuzzySubgroup G` with `μ x = 1 ↔ x = 1` and any
`a : G`, `f_a^μ(x, y) = μ(x⁻¹ * a⁻¹ * y)` is a one-one and onto fuzzy map on `G`. -/
theorem inducedPermMap_isBijective (μ : FuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (a : G) :
    (inducedPermMap μ hμ a).IsBijective := by
  refine ⟨fun x₁ x₂ y h₁ h₂ ↦ ?_, fun y ↦ ⟨a⁻¹ * y, ?_⟩⟩
  · rw [inducedPermMap_apply, hμ] at h₁ h₂
    have heq₁ : y = a * x₁ := by
      calc
        y = a * x₁ * (x₁⁻¹ * a⁻¹ * y) := by group
        _ = a * x₁ * 1 := by rw [h₁]
        _ = a * x₁ := mul_one _
    have heq₂ : y = a * x₂ := by
      calc
        y = a * x₂ * (x₂⁻¹ * a⁻¹ * y) := by group
        _ = a * x₂ * 1 := by rw [h₂]
        _ = a * x₂ := mul_one _
    exact mul_left_cancel (heq₁.symm.trans heq₂)
  · rw [inducedPermMap_apply, (by group : (a⁻¹ * y)⁻¹ * a⁻¹ * y = 1)]
    exact (hμ 1).mpr rfl

/-- Predicate form of Lemma 4.1 (`main.tex:209-213`): `inducedPermRel μ a` is a fuzzy permutation
on `G`. -/
theorem inducedPermRel_isFuzzyPerm (μ : FuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (a : G) :
    IsFuzzyPerm (inducedPermRel μ a) :=
  ⟨(inducedPermMap μ hμ a).isFuzzyMap, inducedPermMap_isBijective μ hμ a⟩

/-- Bundled fuzzy permutation `f_a^μ : FuzzyPerm G` induced by `μ : FuzzySubgroup G` and `a : G`. -/
noncomputable def inducedPerm (μ : FuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (a : G) :
    FuzzyPerm G where
  toFuzzyMap := inducedPermMap μ hμ a
  isBijective' := inducedPermMap_isBijective μ hμ a

/-- Pointwise evaluation of `inducedPerm`. -/
@[simp, grind =] lemma inducedPerm_apply (μ : FuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (a x y : G) :
    inducedPerm μ hμ a x y = μ (x⁻¹ * a⁻¹ * y) := by rfl

/-- Fuzzy image under `inducedPerm μ hμ a`. -/
@[simp, grind =] lemma inducedPerm_image (μ : FuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (a x : G) :
    (inducedPerm μ hμ a).image x = a * x := by
  exact inducedPermMap_image μ hμ a x

/-- Exact pointwise composition law for induced fuzzy permutations:
`f_a^μ ∘ f_b^μ = f_{a * b}^μ`. -/
theorem inducedPerm_comp_eq (μ : FuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (a b : G) :
    FuzzyPerm.comp (inducedPerm μ hμ a) (inducedPerm μ hμ b) = inducedPerm μ hμ (a * b) := by
  ext x y
  rw [FuzzyPerm.comp_apply, inducedPerm_image, inducedPerm_apply, inducedPerm_apply]
  congr 1
  group

/-- Exact pointwise inverse law for induced fuzzy permutations: `(f_a^μ)⁻¹ = f_{a⁻¹}^μ`
(using inversion invariance `μ x⁻¹ = μ x` of `FuzzySubgroup`). -/
theorem inducedPerm_symm_eq (μ : FuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (a : G) :
    (inducedPerm μ hμ a).symm = inducedPerm μ hμ a⁻¹ := by
  ext x y
  rw [FuzzyPerm.symm_apply, inducedPerm_apply, inducedPerm_apply]
  have hinv := μ.apply_inv (y⁻¹ * a⁻¹ * x)
  have hid : (y⁻¹ * a⁻¹ * x)⁻¹ = x⁻¹ * (a⁻¹)⁻¹ * y := by group
  rw [← hinv, hid]

/-- Identity evaluation of `inducedPerm μ hμ 1`: `f_1^μ(x, y) = μ(x⁻¹ * y)`. -/
lemma inducedPerm_one_apply (μ : FuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (x y : G) :
    inducedPerm μ hμ 1 x y = μ (x⁻¹ * y) := by
  simp [inducedPerm_apply]

/-- Characterization of `1`-membership for `f_1^μ`: `f_1^μ(x, y) = 1 ↔ x = y`. -/
theorem inducedPerm_one_apply_eq_one_iff (μ : FuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (x y : G) :
    inducedPerm μ hμ 1 x y = 1 ↔ x = y := by
  rw [inducedPerm_one_apply, hμ, inv_mul_eq_one]

/-- Fuzzy-image equivalence criterion for induced fuzzy permutations:
`f_a^μ ≡ f_b^μ ↔ a = b`. -/
theorem inducedPerm_equiv_iff (μ : FuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (a b : G) :
    (inducedPerm μ hμ a).toFuzzyMap.Equiv (inducedPerm μ hμ b).toFuzzyMap ↔ a = b := by
  constructor
  · intro heqv
    have h1 := heqv 1
    simpa [inducedPerm_image] using h1
  · rintro rfl
    exact FuzzyMap.equiv_refl _

/-- Equality criterion for induced fuzzy permutations: `f_a^μ = f_b^μ ↔ a = b`. -/
theorem inducedPerm_eq_iff (μ : FuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (a b : G) :
    inducedPerm μ hμ a = inducedPerm μ hμ b ↔ a = b := by
  constructor
  · intro heq
    exact (inducedPerm_equiv_iff μ hμ a b).mp (by rw [heq])
  · rintro rfl
    rfl

end InducedFuzzyPermSection

/-- The set `A_F^μ(G) = {f_a^μ | a ∈ G}` of fuzzy permutations of `G` induced by a fuzzy subgroup
`μ` satisfying `μ x = 1 ↔ x = 1` (Theorem 4.1, `main.tex:215-222`). -/
@[ext]
structure InducedFuzzyPerm (G : Type*) [Group G] (μ : FuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) where
  /-- The underlying fuzzy permutation `f_a^μ : FuzzyPerm G`. -/
  toFuzzyPerm : FuzzyPerm G
  /-- Witness expressing `toFuzzyPerm = inducedPerm μ hμ a`. -/
  exists_gen : ∃ a : G, toFuzzyPerm = inducedPerm μ hμ a

namespace InducedFuzzyPerm

variable {G : Type*} [Group G] {μ : FuzzySubgroup G} {hμ : ∀ x : G, μ x = 1 ↔ x = 1}

/-- Canonical constructor of `InducedFuzzyPerm` from `a : G`. -/
noncomputable def ofGen (μ : FuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (a : G) :
    InducedFuzzyPerm G μ hμ :=
  ⟨inducedPerm μ hμ a, a, rfl⟩

/-- Underlying `FuzzyPerm` of `InducedFuzzyPerm.ofGen μ hμ a`. -/
@[simp, grind =] lemma ofGen_toFuzzyPerm (μ : FuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (a : G) :
    (ofGen μ hμ a).toFuzzyPerm = inducedPerm μ hμ a := by rfl

/-- Injectivity characterization for `InducedFuzzyPerm.ofGen`: `ofGen a = ofGen b ↔ a = b`. -/
theorem ofGen_eq_iff (a b : G) : ofGen μ hμ a = ofGen μ hμ b ↔ a = b := by
  rw [InducedFuzzyPerm.ext_iff]
  exact inducedPerm_eq_iff μ hμ a b

/-- Theorem 4.1 (`main.tex:215-222`): `A_F^μ(G)` (`InducedFuzzyPerm G μ hμ`) forms a group under
composition of fuzzy mappings, with identity `f_1^μ` and inverse `(f_a^μ)⁻¹ = f_{a⁻¹}^μ`. -/
noncomputable instance instGroup : Group (InducedFuzzyPerm G μ hμ) where
  mul f₁ f₂ := ⟨FuzzyPerm.comp f₁.toFuzzyPerm f₂.toFuzzyPerm, by
    obtain ⟨a, ha⟩ := f₁.exists_gen
    obtain ⟨b, hb⟩ := f₂.exists_gen
    refine ⟨a * b, ?_⟩
    rw [ha, hb, inducedPerm_comp_eq]⟩
  mul_assoc f₁ f₂ f₃ := by
    refine InducedFuzzyPerm.ext ?_
    exact FuzzyPerm.comp_assoc _ _ _
  one := ⟨inducedPerm μ hμ 1, 1, rfl⟩
  one_mul f := by
    obtain ⟨a, ha⟩ := f.exists_gen
    refine InducedFuzzyPerm.ext ?_
    change FuzzyPerm.comp (inducedPerm μ hμ 1) f.toFuzzyPerm = f.toFuzzyPerm
    rw [ha, inducedPerm_comp_eq, one_mul]
  mul_one f := by
    obtain ⟨a, ha⟩ := f.exists_gen
    refine InducedFuzzyPerm.ext ?_
    change FuzzyPerm.comp f.toFuzzyPerm (inducedPerm μ hμ 1) = f.toFuzzyPerm
    rw [ha, inducedPerm_comp_eq, mul_one]
  inv f := ⟨f.toFuzzyPerm.symm, by
    obtain ⟨a, ha⟩ := f.exists_gen
    refine ⟨a⁻¹, ?_⟩
    rw [ha, inducedPerm_symm_eq]⟩
  inv_mul_cancel f := by
    obtain ⟨a, ha⟩ := f.exists_gen
    refine InducedFuzzyPerm.ext ?_
    change FuzzyPerm.comp f.toFuzzyPerm.symm f.toFuzzyPerm = inducedPerm μ hμ 1
    rw [ha, inducedPerm_symm_eq, inducedPerm_comp_eq, inv_mul_cancel]

/-- Multiplication of generators in `InducedFuzzyPerm`: `ofGen a * ofGen b = ofGen (a * b)`. -/
@[simp, grind =] lemma ofGen_mul (a b : G) :
    ofGen μ hμ a * ofGen μ hμ b = ofGen μ hμ (a * b) := by
  refine InducedFuzzyPerm.ext ?_
  change FuzzyPerm.comp (inducedPerm μ hμ a) (inducedPerm μ hμ b) = inducedPerm μ hμ (a * b)
  exact inducedPerm_comp_eq μ hμ a b

/-- Identity in `InducedFuzzyPerm` equals `ofGen 1`. -/
@[simp, grind =] lemma one_eq_ofGen : (1 : InducedFuzzyPerm G μ hμ) = ofGen μ hμ 1 := by rfl

/-- Inversion of generators in `InducedFuzzyPerm`: `(ofGen a)⁻¹ = ofGen a⁻¹`. -/
@[simp, grind =] lemma ofGen_inv (a : G) : (ofGen μ hμ a)⁻¹ = ofGen μ hμ a⁻¹ := by
  refine InducedFuzzyPerm.ext ?_
  change (inducedPerm μ hμ a).symm = inducedPerm μ hμ a⁻¹
  exact inducedPerm_symm_eq μ hμ a

/-- Canonical homomorphism embedding `A_F^μ(G)` into the fuzzy permutation group `A_F(G)`. -/
noncomputable def toFuzzyPermGroup : InducedFuzzyPerm G μ hμ →* FuzzyPermGroup G where
  toFun f := FuzzyPermGroup.mk f.toFuzzyPerm
  map_one' := FuzzyPermGroup.mk_eq_one_of_identity (inducedPerm_one_apply_eq_one_iff μ hμ)
  map_mul' f₁ f₂ := by
    exact (FuzzyPermGroup.mk_mul f₁.toFuzzyPerm f₂.toFuzzyPerm).symm

/-- Pointwise evaluation of `InducedFuzzyPerm.toFuzzyPermGroup`. -/
@[simp, grind =] lemma toFuzzyPermGroup_apply (f : InducedFuzzyPerm G μ hμ) :
    toFuzzyPermGroup f = FuzzyPermGroup.mk f.toFuzzyPerm := by rfl

/-- `InducedFuzzyPerm.toFuzzyPermGroup` is injective, realizing `A_F^μ(G)` as a subgroup of
`A_F(G)`. -/
theorem toFuzzyPermGroup_injective :
    Function.Injective (toFuzzyPermGroup (G := G) (μ := μ) (hμ := hμ)) := by
  intro f₁ f₂ h
  obtain ⟨a, ha⟩ := f₁.exists_gen
  obtain ⟨b, hb⟩ := f₂.exists_gen
  rw [toFuzzyPermGroup_apply, toFuzzyPermGroup_apply, FuzzyPermGroup.mk_eq_mk_iff, ha, hb,
    inducedPerm_equiv_iff] at h
  exact InducedFuzzyPerm.ext (ha.trans (h ▸ hb.symm))

end InducedFuzzyPerm

section CayleyTheorem

variable {G : Type*} [Group G]

/-- The Cayley homomorphism `σ : G →* A_F^μ(G)` sending `a ↦ f_a^μ` (Theorem 4.2,
`main.tex:224-231`). -/
noncomputable def cayleyHom (μ : FuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1) :
    G →* InducedFuzzyPerm G μ hμ where
  toFun a := InducedFuzzyPerm.ofGen μ hμ a
  map_one' := rfl
  map_mul' a b := (InducedFuzzyPerm.ofGen_mul a b).symm

/-- Pointwise evaluation of `cayleyHom`. -/
@[simp, grind =] lemma cayleyHom_apply (μ : FuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1)
    (a : G) : cayleyHom μ hμ a = InducedFuzzyPerm.ofGen μ hμ a := by rfl

/-- `cayleyHom` is injective (`ker σ = ⊥`). -/
theorem cayleyHom_injective (μ : FuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1) :
    Function.Injective (cayleyHom μ hμ) := by
  intro a b hab
  exact (InducedFuzzyPerm.ofGen_eq_iff a b).mp hab

/-- `cayleyHom` is surjective onto `A_F^μ(G)`. -/
theorem cayleyHom_surjective (μ : FuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1) :
    Function.Surjective (cayleyHom μ hμ) := by
  rintro ⟨f, a, rfl⟩
  exact ⟨a, rfl⟩

/-- Theorem 4.2 (Cayley Theorem, `main.tex:224-231`): for any group `G` and fuzzy subgroup `μ`
satisfying `μ x = 1 ↔ x = 1`, `G` is isomorphic to `A_F^μ(G)` (`InducedFuzzyPerm G μ hμ`). -/
noncomputable def cayleyMulEquiv (μ : FuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1) :
    G ≃* InducedFuzzyPerm G μ hμ :=
  MulEquiv.ofBijective (cayleyHom μ hμ)
    ⟨cayleyHom_injective μ hμ, cayleyHom_surjective μ hμ⟩

/-- Forward evaluation of `cayleyMulEquiv`. -/
@[simp, grind =] lemma cayleyMulEquiv_apply (μ : FuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (a : G) :
    cayleyMulEquiv μ hμ a = InducedFuzzyPerm.ofGen μ hμ a := by rfl

/-- Inverse evaluation of `cayleyMulEquiv` on `ofGen μ hμ a`. -/
@[simp, grind =] lemma cayleyMulEquiv_symm_ofGen (μ : FuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (a : G) :
    (cayleyMulEquiv μ hμ).symm (InducedFuzzyPerm.ofGen μ hμ a) = a := by
  apply (cayleyMulEquiv μ hμ).injective
  simp

end CayleyTheorem

section NonNormalFuzzySubgroupWitness

/-- Three-valued non-normal fuzzy subgroup on `Equiv.Perm (Fin 3)` (`S₃`), assigning `1` at `1`,
`1/2` at the transposition `(0 1)`, and `0` elsewhere; witnesses Lemma 4.1 and Theorems 4.1–4.2
strictly outside the normal-fuzzy-subgroup regime. -/
noncomputable def permFinThreeNonNormalFuzzySubgroup : FuzzySubgroup (Equiv.Perm (Fin 3)) where
  memGrade x :=
    if x = 1 then 1
    else if x = Equiv.swap (0 : Fin 3) 1 then ⟨1 / 2, by norm_num, by norm_num⟩
    else 0
  min_le_mul' x y := by
    by_cases hx1 : x = 1
    · subst hx1; simp
    by_cases hy1 : y = 1
    · subst hy1; simp
    by_cases hxs : x = Equiv.swap (0 : Fin 3) 1
    · by_cases hys : y = Equiv.swap (0 : Fin 3) 1
      · subst hxs hys
        have hsq : Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 1 = 1 := by decide
        simp only [hx1, hsq, ↓reduceIte, min_self]
        exact unitInterval.le_one'
      · simp [hy1, hxs, hys]
    · simp [hx1, hxs]
  le_inv' x := by
    by_cases hx1 : x = 1
    · subst hx1; simp
    by_cases hxs : x = Equiv.swap (0 : Fin 3) 1
    · subst hxs
      have hinv : (Equiv.swap (0 : Fin 3) 1)⁻¹ = Equiv.swap (0 : Fin 3) 1 := by decide
      simp [hx1, hinv]
    · simp [hx1, hxs]

/-- Pointwise evaluation of `permFinThreeNonNormalFuzzySubgroup` at `(0 1)`. -/
lemma permFinThreeNonNormalFuzzySubgroup_swap :
    (permFinThreeNonNormalFuzzySubgroup (Equiv.swap (0 : Fin 3) 1) : ℝ) = 1 / 2 := by
  have hne : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
  have hval : permFinThreeNonNormalFuzzySubgroup (Equiv.swap (0 : Fin 3) 1) =
      ⟨1 / 2, by norm_num, by norm_num⟩ := by
    change (if Equiv.swap (0 : Fin 3) 1 = 1 then (1 : unitInterval)
      else if Equiv.swap (0 : Fin 3) 1 = Equiv.swap (0 : Fin 3) 1 then
        ⟨1 / 2, by norm_num, by norm_num⟩
      else 0) = _
    simp [hne]
  exact congrArg Subtype.val hval

/-- Pointwise `1`-level characterization for `permFinThreeNonNormalFuzzySubgroup`. -/
theorem permFinThreeNonNormalFuzzySubgroup_eq_one_iff (x : Equiv.Perm (Fin 3)) :
    permFinThreeNonNormalFuzzySubgroup x = 1 ↔ x = 1 := by
  constructor
  · intro hx
    by_contra hx1
    change (if x = 1 then (1 : unitInterval)
      else if x = Equiv.swap (0 : Fin 3) 1 then ⟨1 / 2, by norm_num, by norm_num⟩
      else 0) = 1 at hx
    by_cases hxs : x = Equiv.swap (0 : Fin 3) 1
    · simp only [hxs, ↓reduceIte] at hx
      have hval : (1 / 2 : ℝ) = 1 := congrArg Subtype.val hx
      norm_num at hval
    · simp only [hx1, hxs, ↓reduceIte] at hx
      exact zero_ne_one hx
  · rintro rfl
    change (if (1 : Equiv.Perm (Fin 3)) = 1 then (1 : unitInterval)
      else if (1 : Equiv.Perm (Fin 3)) = Equiv.swap (0 : Fin 3) 1 then
        ⟨1 / 2, by norm_num, by norm_num⟩
      else 0) = 1
    simp

/-- `permFinThreeNonNormalFuzzySubgroup` is genuinely non-normal on `S₃`. -/
theorem not_isNormalFuzzySubgroup_permFinThreeNonNormal :
    ¬ IsNormalFuzzySubgroup permFinThreeNonNormalFuzzySubgroup := by
  intro ⟨_, hcomm⟩
  have h1 : Equiv.swap (0 : Fin 3) 2 * (Equiv.swap 0 2 * Equiv.swap 0 1) =
      Equiv.swap 0 1 := by decide
  have h2 : (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1) * Equiv.swap 0 2 =
      Equiv.swap 1 2 := by decide
  have heq := hcomm (Equiv.swap 0 2) (Equiv.swap 0 2 * Equiv.swap 0 1)
  rw [h1, h2] at heq
  have hne1 : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
  have hne2 : Equiv.swap (1 : Fin 3) 2 ≠ 1 := by decide
  have hne3 : Equiv.swap (1 : Fin 3) 2 ≠ Equiv.swap 0 1 := by decide
  change (if Equiv.swap (0 : Fin 3) 1 = 1 then (1 : unitInterval)
    else if Equiv.swap (0 : Fin 3) 1 = Equiv.swap 0 1 then ⟨1 / 2, by norm_num, by norm_num⟩
    else 0) =
    (if Equiv.swap (1 : Fin 3) 2 = 1 then (1 : unitInterval)
    else if Equiv.swap (1 : Fin 3) 2 = Equiv.swap 0 1 then ⟨1 / 2, by norm_num, by norm_num⟩
    else 0) at heq
  simp only [hne1, hne2, hne3, ↓reduceIte] at heq
  have hval : (1 / 2 : ℝ) = 0 := congrArg Subtype.val heq
  norm_num at hval

end NonNormalFuzzySubgroupWitness

end FuzzyPermutationsAndCayley

section FuzzyInnerAutomorphisms

section

variable {G : Type*} [Group G]

/-- Literal biconditional predicate for a class-preserving fuzzy relation:
`f x y = 1 ↔ ∃ a : G, y = a⁻¹ * x * a`. -/
def IsLiteralClassPreserving (f : FuzzyMap G G) : Prop :=
  ∀ x y : G, f x y = 1 ↔ ∃ a : G, y = a⁻¹ * x * a

/-- Counterexample refuting `IsLiteralClassPreserving` on `Equiv.Perm (Fin 3)` (`S₃`): no fuzzy
map on `S₃` can satisfy `IsLiteralClassPreserving` because the transposition `(0 1)` has multiple
distinct conjugates, contradicting uniqueness of the fuzzy image. -/
theorem not_exists_isLiteralClassPreserving_perm_fin_three :
    ¬ ∃ f : FuzzyMap (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)), IsLiteralClassPreserving f := by
  rintro ⟨f, hf⟩
  let x : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have h1 : f x (Equiv.swap 0 1) = 1 :=
    (hf x (Equiv.swap 0 1)).mpr ⟨1, by simp [x]⟩
  have h2 : f x (Equiv.swap 0 2) = 1 :=
    (hf x (Equiv.swap 0 2)).mpr ⟨Equiv.swap 1 2, by decide⟩
  have heq : Equiv.swap (0 : Fin 3) 1 = Equiv.swap 0 2 :=
    (f.eq_image_of_apply_eq_one h1).trans (f.eq_image_of_apply_eq_one h2).symm
  exact (by decide : Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 0 2) heq

/-- A fuzzy map `f : FuzzyMap G G` is class-preserving when every `1`-level image of `x` lies in
the conjugacy class of `x`. -/
def IsClassPreserving (f : FuzzyMap G G) : Prop :=
  ∀ x y : G, f x y = 1 → ∃ a : G, y = a⁻¹ * x * a

/-- Definitional unfolding of `IsClassPreserving`. -/
lemma isClassPreserving_iff {f : FuzzyMap G G} :
    IsClassPreserving f ↔ ∀ x y : G, f x y = 1 → ∃ a : G, y = a⁻¹ * x * a := by rfl

/-- Equivalent existential-quantifier form of `IsClassPreserving`: for each `x : G`, there exists
`a : G` such that `∀ y, f x y = 1 ↔ y = a⁻¹ * x * a`. -/
theorem isClassPreserving_iff_exists_conj_image {f : FuzzyMap G G} :
    IsClassPreserving f ↔ ∀ x : G, ∃ a : G, ∀ y : G, f x y = 1 ↔ y = a⁻¹ * x * a := by
  refine ⟨fun h x ↦ ?_, fun h x y hxy ↦ ?_⟩
  · obtain ⟨a, ha⟩ := h x (f.image x) (f.apply_image x)
    refine ⟨a, fun y ↦ ?_⟩
    rw [FuzzyMap.apply_eq_one_iff, ha]
  · obtain ⟨a, ha⟩ := h x
    exact ⟨a, (ha y).mp hxy⟩

/-- A fuzzy map `f : FuzzyMap G G` is a fuzzy inner relation if there exists a fixed `g : G` such
that `f x y = 1 ↔ y = g⁻¹ * x * g` for all `x, y : G`. -/
def IsFuzzyInnerAutRel (f : FuzzyMap G G) : Prop :=
  ∃ g : G, ∀ x y : G, f x y = 1 ↔ y = g⁻¹ * x * g

/-- Definitional unfolding of `IsFuzzyInnerAutRel`. -/
lemma isFuzzyInnerAutRel_iff {f : FuzzyMap G G} :
    IsFuzzyInnerAutRel f ↔ ∃ g : G, ∀ x y : G, f x y = 1 ↔ y = g⁻¹ * x * g := by rfl

/-- `IsFuzzyInnerAutRel` is invariant under `FuzzyMap.Equiv`. -/
theorem IsFuzzyInnerAutRel.congr {f₁ f₂ : FuzzyMap G G} (h : f₁.Equiv f₂)
    (hf₁ : IsFuzzyInnerAutRel f₁) : IsFuzzyInnerAutRel f₂ := by
  obtain ⟨g, hg⟩ := hf₁
  refine ⟨g, fun x y ↦ ?_⟩
  rw [← (FuzzyMap.equiv_iff_apply_eq_one.mp h x y)]
  exact hg x y

/-- Every fuzzy inner relation `f` is class-preserving (`IsClassPreserving`). -/
theorem IsFuzzyInnerAutRel.isClassPreserving {f : FuzzyMap G G}
    (hf : IsFuzzyInnerAutRel f) : IsClassPreserving f := by
  obtain ⟨g, hg⟩ := hf
  exact fun x y hxy ↦ ⟨g, (hg x y).mp hxy⟩

/-- Predicate on `FuzzyAutGroup G` (`Aut_F(G)`) characterizing fuzzy inner automorphisms
`Inn_F(G)`. -/
def IsFuzzyInnerAut : FuzzyAutGroup G → Prop :=
  Quotient.lift (fun f ↦ IsFuzzyInnerAutRel f.toFuzzyMap) fun _ _ h ↦
    propext ⟨fun hf₁ ↦ hf₁.congr h, fun hf₂ ↦ hf₂.congr (FuzzyMap.equiv_symm h)⟩

/-- Characterization of `IsFuzzyInnerAut (FuzzyAutGroup.mk f)`. -/
@[simp, grind =] theorem isFuzzyInnerAut_mk (f : FuzzyAut G) :
    IsFuzzyInnerAut (FuzzyAutGroup.mk f) ↔ IsFuzzyInnerAutRel f.toFuzzyMap := by rfl

end

/-- The set `Inn_F(G)` of all fuzzy inner automorphisms in `Aut_F(G)`. -/
def fuzzyInnerAutSet (G : Type*) [Group G] : Set (FuzzyAutGroup G) :=
  {f : FuzzyAutGroup G | IsFuzzyInnerAut f}

/-- Membership characterization for `fuzzyInnerAutSet G`. -/
@[simp, grind =] lemma mem_fuzzyInnerAutSet_iff {G : Type*} [Group G] {f : FuzzyAutGroup G} :
    f ∈ fuzzyInnerAutSet G ↔ IsFuzzyInnerAut f := by rfl

section

variable {G : Type*} [Group G]

/-- Characterization of membership in `fuzzyInnerAutSet G` via `MulAut.innerAut G`. -/
theorem isFuzzyInnerAut_iff_toMulAut_mem_innerAut (a : FuzzyAutGroup G) :
    IsFuzzyInnerAut a ↔ FuzzyAutGroup.toMulAut a ∈ MulAut.innerAut G := by
  induction a using Quotient.inductionOn with
  | h f =>
    change IsFuzzyInnerAut (FuzzyAutGroup.mk f) ↔
      FuzzyAutGroup.toMulAut (FuzzyAutGroup.mk f) ∈ MulAut.innerAut G
    rw [isFuzzyInnerAut_mk, FuzzyAutGroup.toMulAut_mk, MulAut.mem_innerAut_iff]
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨g⁻¹, ?_⟩
      ext x
      have himg : f.image x = g⁻¹ * x * g := (hg x (f.image x)).mp (f.apply_image x)
      change (MulAut.conj g⁻¹) x = f.image x
      rw [MulAut.conj_apply, inv_inv, himg]
    · rintro ⟨g, hg⟩
      refine ⟨g⁻¹, fun x y ↦ ?_⟩
      have hconj : f.image x = g * x * g⁻¹ := by
        have h' := DFunLike.congr_fun hg x
        simpa [MulAut.conj_apply] using h'.symm
      rw [FuzzyMap.apply_eq_one_iff, hconj, inv_inv]

/-- Lemma 4.2 (`main.tex:235-240`): composition of fuzzy inner automorphisms is again a fuzzy
inner automorphism. -/
theorem isFuzzyInnerAut_mul {a b : FuzzyAutGroup G}
    (ha : IsFuzzyInnerAut a) (hb : IsFuzzyInnerAut b) : IsFuzzyInnerAut (a * b) := by
  induction a using Quotient.inductionOn with
  | h f₁ =>
    induction b using Quotient.inductionOn with
    | h f₂ =>
      change IsFuzzyInnerAut (FuzzyAutGroup.mk f₁) at ha
      change IsFuzzyInnerAut (FuzzyAutGroup.mk f₂) at hb
      rw [isFuzzyInnerAut_mk] at ha hb
      change IsFuzzyInnerAut (FuzzyAutGroup.mk (FuzzyIso.comp f₁ f₂))
      rw [isFuzzyInnerAut_mk]
      obtain ⟨g₁, hg₁⟩ := ha
      obtain ⟨g₂, hg₂⟩ := hb
      refine ⟨g₂ * g₁, fun x y ↦ ?_⟩
      rw [FuzzyMap.apply_eq_one_iff, FuzzyIso.image_comp]
      have h2 : f₂.image x = g₂⁻¹ * x * g₂ := (hg₂ x (f₂.image x)).mp (f₂.apply_image x)
      have h1 : f₁.image (g₂⁻¹ * x * g₂) = g₁⁻¹ * (g₂⁻¹ * x * g₂) * g₁ :=
        (hg₁ (g₂⁻¹ * x * g₂) _).mp (f₁.apply_image _)
      rw [h2, h1]
      simp [mul_assoc]

/-- Lemma 4.2 (`main.tex:235-240`): if `f₁` and `f₂` are fuzzy inner automorphisms induced by `g₁`
and `g₂`, and `f₁₂` is induced by `g₂ * g₁`, then `FuzzyIso.comp f₁ f₂ ≡ f₁₂`. -/
theorem fuzzyInnerAut_comp_equiv {f₁ f₂ f₁₂ : FuzzyAut G} {g₁ g₂ : G}
    (hf₁ : ∀ x y : G, f₁ x y = 1 ↔ y = g₁⁻¹ * x * g₁)
    (hf₂ : ∀ x y : G, f₂ x y = 1 ↔ y = g₂⁻¹ * x * g₂)
    (hf₁₂ : ∀ x y : G, f₁₂ x y = 1 ↔ y = (g₂ * g₁)⁻¹ * x * (g₂ * g₁)) :
    (FuzzyIso.comp f₁ f₂).toFuzzyMap.Equiv f₁₂.toFuzzyMap := by
  intro x
  rw [FuzzyIso.image_comp]
  have h2 : f₂.image x = g₂⁻¹ * x * g₂ := (hf₂ x (f₂.image x)).mp (f₂.apply_image x)
  have h1 : f₁.image (g₂⁻¹ * x * g₂) = g₁⁻¹ * (g₂⁻¹ * x * g₂) * g₁ :=
    (hf₁ (g₂⁻¹ * x * g₂) _).mp (f₁.apply_image _)
  have h12 : f₁₂.image x = (g₂ * g₁)⁻¹ * x * (g₂ * g₁) :=
    (hf₁₂ x (f₁₂.image x)).mp (f₁₂.apply_image x)
  rw [h2, h1, h12]
  group

/-- Lemma 4.3 (`main.tex:242-248`): the inverse of a fuzzy inner automorphism in `FuzzyAutGroup G`
is again a fuzzy inner automorphism. -/
theorem isFuzzyInnerAut_inv {a : FuzzyAutGroup G} (ha : IsFuzzyInnerAut a) :
    IsFuzzyInnerAut a⁻¹ := by
  induction a using Quotient.inductionOn with
  | h f =>
    change IsFuzzyInnerAut (FuzzyAutGroup.mk f) at ha
    rw [isFuzzyInnerAut_mk] at ha
    change IsFuzzyInnerAut (FuzzyAutGroup.mk f.symm)
    rw [isFuzzyInnerAut_mk]
    obtain ⟨g, hg⟩ := ha
    refine ⟨g⁻¹, fun x y ↦ ?_⟩
    rw [FuzzyIso.symm_apply, hg y x]
    constructor <;> intro h
    · rw [h]; group
    · rw [h]; group

/-- Lemma 4.3 (`main.tex:242-248`): if `f` is a fuzzy inner automorphism induced by `g` and `h` is
induced by `g⁻¹`, then `f.symm ≡ h` and `f.symm` is a fuzzy inner automorphism relation. -/
theorem fuzzyInnerAut_symm_equiv {f h : FuzzyAut G} {g : G}
    (hf : ∀ x y : G, f x y = 1 ↔ y = g⁻¹ * x * g)
    (hh : ∀ x y : G, h x y = 1 ↔ y = (g⁻¹)⁻¹ * x * g⁻¹) :
    IsFuzzyInnerAutRel f.symm.toFuzzyMap ∧ f.symm.toFuzzyMap.Equiv h.toFuzzyMap := by
  refine ⟨⟨g⁻¹, fun x y ↦ ?_⟩, fun x ↦ ?_⟩
  · rw [FuzzyIso.symm_apply, hf y x]
    constructor <;> intro heq <;> rw [heq] <;> group
  · have hfx : f.symm.image x = g * x * g⁻¹ := by
      refine (FuzzyMap.eq_image_of_apply_eq_one ?_).symm
      rw [FuzzyIso.symm_apply, hf (g * x * g⁻¹) x]
      group
    have hhx : h.image x = (g⁻¹)⁻¹ * x * g⁻¹ := (hh x (h.image x)).mp (h.apply_image x)
    rw [hfx, hhx, inv_inv]

end

/-- The subgroup `Inn_F(G)` of fuzzy inner automorphisms in `Aut_F(G)` (`FuzzyAutGroup G`). -/
def fuzzyInnerAutSubgroup (G : Type*) [Group G] : Subgroup (FuzzyAutGroup G) where
  carrier := fuzzyInnerAutSet G
  mul_mem' := isFuzzyInnerAut_mul
  one_mem' := by
    change IsFuzzyInnerAut (FuzzyAutGroup.mk (FuzzyIso.refl G))
    rw [isFuzzyInnerAut_mk]
    refine ⟨1, fun x y ↦ ?_⟩
    rw [FuzzyMap.apply_eq_one_iff, FuzzyIso.refl_image]
    simp [eq_comm]
  inv_mem' := isFuzzyInnerAut_inv

/-- Membership characterization for `fuzzyInnerAutSubgroup G`. -/
@[simp, grind =] lemma mem_fuzzyInnerAutSubgroup_iff {G : Type*} [Group G]
    {a : FuzzyAutGroup G} : a ∈ fuzzyInnerAutSubgroup G ↔ IsFuzzyInnerAut a := by rfl

/-- Lemma 4.4 (`main.tex:249-255`): normality of `fuzzyInnerAutSubgroup G` inside
`FuzzyAutGroup G`. -/
instance fuzzyInnerAutSubgroup_normal (G : Type*) [Group G] :
    (fuzzyInnerAutSubgroup G).Normal where
  conj_mem a ha b := by
    rw [mem_fuzzyInnerAutSubgroup_iff] at ha ⊢
    induction a using Quotient.inductionOn with
    | h f₁ =>
      induction b using Quotient.inductionOn with
      | h f₂ =>
        change IsFuzzyInnerAut (FuzzyAutGroup.mk f₁) at ha
        rw [isFuzzyInnerAut_mk] at ha
        change IsFuzzyInnerAut (FuzzyAutGroup.mk (FuzzyIso.comp (FuzzyIso.comp f₂ f₁) f₂.symm))
        rw [isFuzzyInnerAut_mk]
        obtain ⟨g, hg⟩ := ha
        refine ⟨f₂.image g, fun x y ↦ ?_⟩
        rw [FuzzyMap.apply_eq_one_iff, FuzzyIso.image_comp, FuzzyIso.image_comp]
        have himg1 : f₁.image (f₂.symm.image x) = g⁻¹ * f₂.symm.image x * g :=
          (hg _ _).mp (f₁.apply_image _)
        rw [himg1, f₂.image_mul, f₂.image_mul, f₂.image_inv, FuzzyIso.symm_image,
          ← FuzzyIso.toMulEquiv_apply f₂ (f₂.toMulEquiv.symm x), f₂.toMulEquiv.apply_symm_apply,
          eq_comm]

/-- Canonical isomorphism `fuzzyInnerAutSubgroup G ≃* MulAut.innerAut G`. -/
noncomputable def fuzzyInnerAutSubgroupMulEquivInnerAut (G : Type*) [Group G] :
    fuzzyInnerAutSubgroup G ≃* MulAut.innerAut G :=
  (MulEquiv.subgroupMap (FuzzyAutGroup.toMulAut (G := G)) (fuzzyInnerAutSubgroup G)).trans <|
    MulEquiv.subgroupCongr <| by
      ext φ
      rw [Subgroup.mem_map]
      refine ⟨?_, fun hφ ↦ ⟨(FuzzyAutGroup.toMulAut (G := G)).symm φ, ?_, ?_⟩⟩
      · rintro ⟨a, ha, rfl⟩
        exact (isFuzzyInnerAut_iff_toMulAut_mem_innerAut a).mp ha
      · rw [mem_fuzzyInnerAutSubgroup_iff, isFuzzyInnerAut_iff_toMulAut_mem_innerAut]
        simpa using hφ
      · simp

/-- Underlying `MulAut G` evaluation of `fuzzyInnerAutSubgroupMulEquivInnerAut`. -/
@[simp, grind =] lemma fuzzyInnerAutSubgroupMulEquivInnerAut_apply_coe (G : Type*) [Group G]
    (x : fuzzyInnerAutSubgroup G) :
    (fuzzyInnerAutSubgroupMulEquivInnerAut G x : MulAut G) =
      FuzzyAutGroup.toMulAut (x : FuzzyAutGroup G) := by rfl

/-- Underlying `FuzzyAutGroup G` evaluation of `(fuzzyInnerAutSubgroupMulEquivInnerAut G).symm`. -/
@[simp, grind =] lemma fuzzyInnerAutSubgroupMulEquivInnerAut_symm_apply_coe (G : Type*) [Group G]
    (φ : MulAut.innerAut G) :
    ((fuzzyInnerAutSubgroupMulEquivInnerAut G).symm φ : FuzzyAutGroup G) =
      (FuzzyAutGroup.toMulAut (G := G)).symm (φ : MulAut G) := by
  apply (FuzzyAutGroup.toMulAut (G := G)).injective
  rw [MulEquiv.apply_symm_apply]
  exact congrArg Subtype.val ((fuzzyInnerAutSubgroupMulEquivInnerAut G).apply_symm_apply φ)

/-- Non-vacuity witness: on `Equiv.Perm (Fin 3)` (`S₃`), `fuzzyInnerAutSubgroup` is nontrivial. -/
theorem fuzzyInnerAutSubgroup_perm_fin_three_ne_bot :
    fuzzyInnerAutSubgroup (Equiv.Perm (Fin 3)) ≠ ⊥ := by
  intro hbot
  let φ : MulAut (Equiv.Perm (Fin 3)) := MulAut.conj (Equiv.swap (0 : Fin 3) 1)
  have hmem : (FuzzyAutGroup.toMulAut (G := Equiv.Perm (Fin 3))).symm φ ∈
      fuzzyInnerAutSubgroup (Equiv.Perm (Fin 3)) := by
    rw [mem_fuzzyInnerAutSubgroup_iff, isFuzzyInnerAut_iff_toMulAut_mem_innerAut,
      MulEquiv.apply_symm_apply, MulAut.mem_innerAut_iff]
    exact ⟨Equiv.swap (0 : Fin 3) 1, rfl⟩
  rw [hbot, Subgroup.mem_bot] at hmem
  have h1 : φ = 1 := by
    have heq := congrArg (FuzzyAutGroup.toMulAut (G := Equiv.Perm (Fin 3))) hmem
    simpa using heq
  have hswap := DFunLike.congr_fun h1 (Equiv.swap 0 2)
  exact (by decide : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 *
    (Equiv.swap (0 : Fin 3) 1)⁻¹ ≠ Equiv.swap 0 2) hswap

end FuzzyInnerAutomorphisms

end Papers.arxiv_1909_11184

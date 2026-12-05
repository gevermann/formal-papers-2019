module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shiv Narain, Sunil Kumar, Sandeep Kumar, and Gaurav Mittal, "Fuzzy Generalizations Of
Automorphism and Inner Automorphism of Groups", arXiv:1909.11184v3 (2024-05-17),
https://arxiv.org/abs/1909.11184. Original paper copyright (c) 2019-2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_1909_11184.FuzzyAut

/-!
# Induced Fuzzy Inner Automorphisms and Central Quotient Isomorphisms

Formalizes Section 5 (*fuzzy inner automorphism of a group $G$ induced by a fuzzy normal subgroup*,
`main.tex:257-332`) of Shiv Narain, Sunil Kumar, Sandeep Kumar, and Gaurav Mittal, *Fuzzy
Generalizations Of Automorphism and Inner Automorphism of Groups* (`arXiv:1909.11184v3`, revised
2024-05-17):

- **Induced fuzzy inner maps (`inducedInnerRel`, `inducedInnerMap`, Lemmas 5.1–5.6, Remark 5.1)**:
  given a normal fuzzy subgroup $\mu$ of $G$ satisfying $\mu(x) = 1 \iff x = 1$, the map
  $f_g^\mu(x, y) = \mu(x^{-1} g y g^{-1})$ is a one-one, onto, class-preserving fuzzy homomorphism
  satisfying $f_{g_1}^\mu \circ f_{g_2}^\mu = f_{g_2 g_1}^\mu$ pointwise (and modulo $\equiv$),
  associativity, identity $I_e^\mu(x, y) = \mu(x^{-1} y)$ (Remark 5.1), and inverse
  $(f_g^\mu)^{-1} = f_{g^{-1}}^\mu$ pointwise (and modulo $\equiv$). Also records a counterexample
  on $S_3$ refuting the proof-step slip $I_e^\mu \circ f_g^\mu \equiv I_e^\mu$ (`main.tex:293`).
- **The group $\mathrm{Inn}_F(G, \mu)$ and $G / Z(G) \cong \mathrm{Inn}_F(G, \mu)$
  (`InducedInnerAut`, Theorems 5.1 and 5.3)**: the set $\{ f_g^\mu \mid g \in G \}$ forms a group
  under composition (`InducedInnerAut.instGroup`), embeds isomorphically onto
  `fuzzyInnerAutSubgroup G` (`InducedInnerAut.toFuzzyInnerAutSubgroup`), and satisfies
  $G / Z(G) \simeq^* \mathrm{Inn}_F(G, \mu)$ (`quotientCenterMulEquivInducedInnerAut`).
  The unproved statement Theorem 5.2 (`main.tex:311-313`), which uses undefined symbols
  $N_G(\mu)$ and $A_F(G, \mu)$, is documented in `README.md` under `## Formalization Notes`.
- **Analysis and sharp repair of Theorem 5.4 (`thetaFuzzyIso`,
  `isFuzzyIsomorphic_inducedInnerAut_iff`, see `README.md` `## Formalization Notes`)**:
  - Counterexamples refuting unconditional $G \cong_F \mathrm{Inn}_F(G, \mu)$ on the non-abelian
    dihedral group $D_4$ (`not_isFuzzyIsomorphic_dihedral_four_inducedInnerAut`) and on
    $\mathbb{Z}/2\mathbb{Z}$ (`not_isFuzzyIsomorphic_zmod_two_inducedInnerAut`), together with a
    polymorphic proof that the formula $(a, f_b^\mu) \mapsto \mu(a^{-1} b^{-1})$ fails
    well-definedness whenever $Z(G) \neq \bot$ (`not_wellDefined_theta_of_center_ne_bot`);
  - Repaired Theorem 5.4 (`thetaFuzzyIso`): whenever $Z(G) = \bot$, the map
    $\theta(a, f_b^\mu) = \mu(a^{-1} b^{-1})$ is well-defined and yields a fuzzy isomorphism
    $G \cong_F \mathrm{Inn}_F(G, \mu)$ (`isFuzzyIsomorphic_inducedInnerAut_of_center_eq_bot`),
    and for arbitrary groups $G \cong_F \mathrm{Inn}_F(G, \mu)$ iff $G \cong G/Z(G)$
    (`isFuzzyIsomorphic_inducedInnerAut_iff`);
  - Joint intended-domain witness on $S_3$ (`permFinThree_joint_witness`) with the genuinely
    three-valued normal fuzzy subgroup `NormalFuzzySubgroup.permFinThreeAlt`.

## Main declarations

- `inducedInnerRel`, `inducedInnerMap`, `inducedInnerMap_image`, `inducedInnerMap_isFuzzyHom`,
  `inducedInnerHom`, `inducedInnerHom_image`, `inducedInnerAut`, `inducedInnerHom_isBijective`,
  `inducedInnerAut_isClassPreserving`, `not_isLiteralClassPreserving_inducedInner_perm_fin_three`.
- `inducedInnerAut_comp_eq`, `inducedInnerAut_comp_equiv`, `inducedInnerAut_comp_assoc_equiv`,
  `inducedIdentity`, `inducedIdentity_apply`, `inducedIdentity_apply_eq_one_iff`,
  `fuzzyAut_comp_inducedIdentity_equiv`, `inducedIdentity_comp_fuzzyAut_equiv`,
  `inducedInnerAut_comp_inducedIdentity`, `inducedIdentity_comp_inducedInnerAut`,
  `not_inducedIdentity_comp_equiv_inducedIdentity_perm_fin_three`, `inducedInnerAut_symm_eq`,
  `inducedInnerAut_comp_inv_eq`.
- `InducedInnerAut`, `InducedInnerAut.instGroup`, `inducedInnerAut_eq_iff`,
  `InducedInnerAut.existsUnique_gen`, `InducedInnerAut.toFuzzyInnerAutSubgroup`, `zetaHom`,
  `zetaHom_surjective`, `ker_zetaHom`, `quotientCenterMulEquivInducedInnerAut`.
- `dihedralFourCenterNormal`, `not_isFuzzyIsomorphic_dihedral_four_inducedInnerAut`,
  `not_isFuzzyIsomorphic_zmod_two_inducedInnerAut`, `not_wellDefined_theta_of_center_ne_bot`,
  `thetaRel`, `thetaFuzzyIso`, `isFuzzyIsomorphic_inducedInnerAut_of_center_eq_bot`,
  `isFuzzyIsomorphic_inducedInnerAut_iff`, `permFinThree_center_eq_bot`,
  `permFinThree_joint_witness`.

## Source correspondence

All references are to `main.tex` (`arXiv:1909.11184v3`, Section 5, lines 257–332):
- Induced map & well-definedness claim (`main.tex:259`): `inducedInnerRel`, `inducedInnerMap`.
- Lemma 5.1 (`main.tex:260-267`): `inducedInnerMap_isFuzzyHom`, `inducedInnerHom`.
- Lemma 5.2 (`main.tex:268-275`, see `README.md` `## Formalization Notes`): `inducedInnerAut`,
  `inducedInnerHom_isBijective`, `inducedInnerAut_isClassPreserving`,
  `not_isLiteralClassPreserving_inducedInner_perm_fin_three`.
- Lemma 5.3 (`main.tex:276-283`): `inducedInnerAut_comp_eq`, `inducedInnerAut_comp_equiv`.
- Lemma 5.4 (`main.tex:284-289`): `inducedInnerAut_comp_assoc_equiv`.
- Lemma 5.5 & Remark 5.1 (`main.tex:290-298`, see `README.md` `## Formalization Notes`):
  `inducedIdentity`, `inducedIdentity_apply`, `inducedIdentity_apply_eq_one_iff`,
  `fuzzyAut_comp_inducedIdentity_equiv`, `inducedIdentity_comp_fuzzyAut_equiv`,
  `inducedInnerAut_comp_inducedIdentity`, `inducedIdentity_comp_inducedInnerAut`,
  `not_inducedIdentity_comp_equiv_inducedIdentity_perm_fin_three`.
- Lemma 5.6 (`main.tex:299-304`): `inducedInnerAut_symm_eq`, `inducedInnerAut_symm_equiv`,
  `inducedInnerAut_comp_inv_eq`.
- Theorem 5.1 (`main.tex:306-308`): `InducedInnerAut`, `InducedInnerAut.instGroup`,
  `InducedInnerAut.toFuzzyInnerAutSubgroup`.
- Theorem 5.2 (`main.tex:311-313`): unproved statement with undefined symbols $N_G(\mu)$ and
  $A_F(G, \mu)$; documented in `README.md` (`## Formalization Notes`).
- Theorem 5.3 (`main.tex:316-323`): `zetaHom`, `zetaHom_surjective`, `ker_zetaHom`,
  `quotientCenterMulEquivInducedInnerAut`.
- Theorem 5.4 (`main.tex:325-332`, see `README.md` `## Formalization Notes`):
  `not_isFuzzyIsomorphic_dihedral_four_inducedInnerAut`,
  `not_isFuzzyIsomorphic_zmod_two_inducedInnerAut`, `not_wellDefined_theta_of_center_ne_bot`,
  `thetaFuzzyIso`, `isFuzzyIsomorphic_inducedInnerAut_of_center_eq_bot`,
  `isFuzzyIsomorphic_inducedInnerAut_iff`, `permFinThree_joint_witness`.
-/

public section

open PaperLib unitInterval

namespace Papers.arxiv_1909_11184

section InducedMapsAndLemmas

section

variable {G : Type*} [Group G]

/-- The fuzzy relation $f_g^\mu(x, y) = \mu(x^{-1} g y g^{-1})$ induced by a normal fuzzy subgroup
`μ` and an element `g : G`. -/
def inducedInnerRel (μ : NormalFuzzySubgroup G) (g x y : G) : unitInterval :=
  μ (x⁻¹ * g * y * g⁻¹)

/-- Definitional unfolding of `inducedInnerRel`. -/
lemma inducedInnerRel_def (μ : NormalFuzzySubgroup G) (g x y : G) :
    inducedInnerRel μ g x y = μ (x⁻¹ * g * y * g⁻¹) := by rfl

/-- `inducedInnerRel μ g` is a fuzzy map sending each `x : G` to `g⁻¹ * x * g`. -/
noncomputable def inducedInnerMap (μ : NormalFuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1)
    (g : G) : FuzzyMap G G where
  memRel := inducedInnerRel μ g
  existsUnique_one x := by
    refine ⟨g⁻¹ * x * g, ?_, fun z hz ↦ ?_⟩
    · dsimp only
      rw [inducedInnerRel_def, (by group : x⁻¹ * g * (g⁻¹ * x * g) * g⁻¹ = 1)]
      exact (hμ 1).mpr rfl
    · dsimp only at hz
      rw [inducedInnerRel_def, hμ] at hz
      calc
        z = g⁻¹ * (x * (x⁻¹ * g * z * g⁻¹)) * g := by group
        _ = g⁻¹ * (x * 1) * g := by rw [hz]
        _ = g⁻¹ * x * g := by group

/-- Pointwise evaluation of `inducedInnerMap`. -/
@[simp, grind =] lemma inducedInnerMap_apply (μ : NormalFuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (g x y : G) :
    inducedInnerMap μ hμ g x y = μ (x⁻¹ * g * y * g⁻¹) := by rfl

/-- The fuzzy image of `x` under `inducedInnerMap μ hμ g` is `g⁻¹ * x * g`. -/
@[simp, grind =] theorem inducedInnerMap_image (μ : NormalFuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (g x : G) :
    (inducedInnerMap μ hμ g).image x = g⁻¹ * x * g :=
  ((inducedInnerMap μ hμ g).eq_image_of_apply_eq_one (by
    rw [inducedInnerMap_apply, (by group : x⁻¹ * g * (g⁻¹ * x * g) * g⁻¹ = 1)]
    exact (hμ 1).mpr rfl)).symm

/-- For any `g : G`, `inducedInnerRel μ g` is a fuzzy homomorphism. -/
theorem inducedInnerMap_isFuzzyHom (μ : NormalFuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1)
    (g : G) : IsFuzzyHom (inducedInnerRel μ g) := by
  refine ⟨(inducedInnerMap μ hμ g).isFuzzyMap, fun x₁ x₂ y ↦ ?_⟩
  refine le_antisymm ?_ ?_
  · have hbound := FuzzyHom.le_mulSup (inducedInnerRel μ g) x₁ x₂
      (y := y) (y₁ := g⁻¹ * x₁ * g) (y₂ := g⁻¹ * x₁⁻¹ * g * y) (by group)
    have hx1 : inducedInnerRel μ g x₁ (g⁻¹ * x₁ * g) = 1 := by
      rw [inducedInnerRel_def, (by group : x₁⁻¹ * g * (g⁻¹ * x₁ * g) * g⁻¹ = 1)]
      exact (hμ 1).mpr rfl
    rw [hx1, min_eq_right unitInterval.le_one'] at hbound
    have hx2 : inducedInnerRel μ g x₂ (g⁻¹ * x₁⁻¹ * g * y) =
        inducedInnerRel μ g (x₁ * x₂) y := by
      simp only [inducedInnerRel_def]
      congr 1
      group
    rw [hx2] at hbound
    exact hbound
  · refine FuzzyHom.mulSup_le _ _ _ fun y₁ y₂ hy ↦ ?_
    subst hy
    rw [inducedInnerRel_def, inducedInnerRel_def, inducedInnerRel_def]
    let z : G := g * y₂ * g⁻¹
    have hconj : μ (z⁻¹ * (x₁⁻¹ * g * y₁ * g⁻¹) * z) = μ (x₁⁻¹ * g * y₁ * g⁻¹) :=
      μ.conj_eq _ z
    have hmin := μ.min_le_mul (x₂⁻¹ * z) (z⁻¹ * (x₁⁻¹ * g * y₁ * g⁻¹) * z)
    rw [hconj] at hmin
    have hid1 : x₂⁻¹ * z * (z⁻¹ * (x₁⁻¹ * g * y₁ * g⁻¹) * z) =
        (x₁ * x₂)⁻¹ * g * (y₁ * y₂) * g⁻¹ := by
      dsimp [z]
      group
    have hid2 : x₂⁻¹ * z = x₂⁻¹ * g * y₂ * g⁻¹ := by
      dsimp [z]
      group
    rw [hid1, hid2, min_comm] at hmin
    exact hmin

/-- Bundled fuzzy homomorphism `inducedInnerHom μ hμ g : FuzzyHom G G`. -/
noncomputable def inducedInnerHom (μ : NormalFuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1)
    (g : G) : FuzzyHom G G where
  toFuzzyMap := inducedInnerMap μ hμ g
  map_mul' := (inducedInnerMap_isFuzzyHom μ hμ g).2

/-- Pointwise evaluation of `inducedInnerHom`. -/
@[simp, grind =] lemma inducedInnerHom_apply (μ : NormalFuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (g x y : G) :
    inducedInnerHom μ hμ g x y = μ (x⁻¹ * g * y * g⁻¹) := by rfl

/-- Fuzzy image under `inducedInnerHom μ hμ g`. -/
@[simp, grind =] lemma inducedInnerHom_image (μ : NormalFuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (g x : G) :
    (inducedInnerHom μ hμ g).image x = g⁻¹ * x * g := by
  exact inducedInnerMap_image μ hμ g x

/-- `inducedInnerHom μ hμ g` is one-one and onto. -/
theorem inducedInnerHom_isBijective (μ : NormalFuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1)
    (g : G) : (inducedInnerHom μ hμ g).toFuzzyMap.IsBijective := by
  refine ⟨fun x₁ x₂ y h₁ h₂ ↦ ?_, fun y ↦ ⟨g * y * g⁻¹, ?_⟩⟩
  · change μ (x₁⁻¹ * g * y * g⁻¹) = 1 at h₁
    change μ (x₂⁻¹ * g * y * g⁻¹) = 1 at h₂
    rw [hμ] at h₁ h₂
    have heq₁ : y = g⁻¹ * x₁ * g := by
      calc
        y = g⁻¹ * (x₁ * (x₁⁻¹ * g * y * g⁻¹)) * g := by group
        _ = g⁻¹ * (x₁ * 1) * g := by rw [h₁]
        _ = g⁻¹ * x₁ * g := by group
    have heq₂ : y = g⁻¹ * x₂ * g := by
      calc
        y = g⁻¹ * (x₂ * (x₂⁻¹ * g * y * g⁻¹)) * g := by group
        _ = g⁻¹ * (x₂ * 1) * g := by rw [h₂]
        _ = g⁻¹ * x₂ * g := by group
    have hconj : g⁻¹ * x₁ * g = g⁻¹ * x₂ * g := heq₁.symm.trans heq₂
    exact mul_left_cancel (mul_right_cancel hconj)
  · change μ ((g * y * g⁻¹)⁻¹ * g * y * g⁻¹) = 1
    rw [(by group : (g * y * g⁻¹)⁻¹ * g * y * g⁻¹ = 1)]
    exact (hμ 1).mpr rfl

/-- Bundled fuzzy inner automorphism `f_g^\mu : FuzzyAut G` induced by `μ` and `g`. -/
noncomputable def inducedInnerAut (μ : NormalFuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1)
    (g : G) : FuzzyAut G where
  toFuzzyHom := inducedInnerHom μ hμ g
  isBijective' := inducedInnerHom_isBijective μ hμ g

/-- Pointwise evaluation of `inducedInnerAut`. -/
@[simp, grind =] lemma inducedInnerAut_apply (μ : NormalFuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (g x y : G) :
    inducedInnerAut μ hμ g x y = μ (x⁻¹ * g * y * g⁻¹) := by rfl

/-- Fuzzy image under `inducedInnerAut μ hμ g`. -/
@[simp, grind =] lemma inducedInnerAut_image (μ : NormalFuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (g x : G) :
    (inducedInnerAut μ hμ g).image x = g⁻¹ * x * g := by
  exact inducedInnerMap_image μ hμ g x

/-- Every induced fuzzy inner automorphism `inducedInnerAut μ hμ g` is class-preserving
(`IsClassPreserving`). -/
theorem inducedInnerAut_isClassPreserving (μ : NormalFuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (g : G) :
    IsClassPreserving (inducedInnerAut μ hμ g).toFuzzyMap := by
  rw [isClassPreserving_iff]
  intro x y hxy
  rw [FuzzyMap.apply_eq_one_iff, inducedInnerAut_image] at hxy
  exact ⟨g, hxy⟩

/-- Composition of induced fuzzy inner automorphisms satisfies the exact pointwise equality
`f_{g₁}^μ ∘ f_{g₂}^μ = f_{g₂ * g₁}^μ`. -/
theorem inducedInnerAut_comp_eq (μ : NormalFuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1)
    (g₁ g₂ : G) :
    FuzzyIso.comp (inducedInnerAut μ hμ g₁) (inducedInnerAut μ hμ g₂) =
      inducedInnerAut μ hμ (g₂ * g₁) := by
  ext x y
  rw [FuzzyIso.comp_apply, inducedInnerAut_image, inducedInnerAut_apply, inducedInnerAut_apply]
  have h1 : (g₂⁻¹ * x * g₂)⁻¹ * g₁ * y * g₁⁻¹ =
      g₂⁻¹ * (x⁻¹ * (g₂ * g₁) * y * (g₂ * g₁)⁻¹) * g₂ := by
    group
  rw [h1, μ.conj_eq]

/-- Composition of induced fuzzy inner automorphisms modulo `FuzzyMap.Equiv`:
`(f_{g₁}^μ ∘ f_{g₂}^μ).Equiv f_{g₂ * g₁}^μ`. -/
theorem inducedInnerAut_comp_equiv (μ : NormalFuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1)
    (g₁ g₂ : G) :
    (FuzzyIso.comp (inducedInnerAut μ hμ g₁) (inducedInnerAut μ hμ g₂)).toFuzzyMap.Equiv
      (inducedInnerAut μ hμ (g₂ * g₁)).toFuzzyMap := by
  rw [inducedInnerAut_comp_eq]

/-- Associativity of composition of induced fuzzy inner automorphisms modulo `FuzzyMap.Equiv`
and agreement with `f_{g₃ * g₂ * g₁}^μ`. -/
theorem inducedInnerAut_comp_assoc_equiv (μ : NormalFuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (g₁ g₂ g₃ : G) :
    ((FuzzyIso.comp (FuzzyIso.comp (inducedInnerAut μ hμ g₁) (inducedInnerAut μ hμ g₂))
        (inducedInnerAut μ hμ g₃)).toFuzzyMap.Equiv
        (FuzzyIso.comp (inducedInnerAut μ hμ g₁)
          (FuzzyIso.comp (inducedInnerAut μ hμ g₂) (inducedInnerAut μ hμ g₃))).toFuzzyMap) ∧
      ((FuzzyIso.comp (inducedInnerAut μ hμ g₁)
        (FuzzyIso.comp (inducedInnerAut μ hμ g₂) (inducedInnerAut μ hμ g₃))).toFuzzyMap.Equiv
        (inducedInnerAut μ hμ (g₃ * g₂ * g₁)).toFuzzyMap) := by
  refine ⟨?_, ?_⟩
  · rw [FuzzyIso.comp_assoc]
  · rw [inducedInnerAut_comp_eq, inducedInnerAut_comp_eq, mul_assoc]

/-- The fuzzy identity inner automorphism $I_e^\mu = f_1^\mu$ induced by `μ`. -/
noncomputable def inducedIdentity (μ : NormalFuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1) :
    FuzzyAut G :=
  inducedInnerAut μ hμ 1

/-- Evaluation formula for the induced fuzzy identity: $I_e^\mu(x, y) = \mu(x^{-1} y)$. -/
@[simp, grind =] theorem inducedIdentity_apply (μ : NormalFuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (x y : G) :
    inducedIdentity μ hμ x y = μ (x⁻¹ * y) := by
  simp [inducedIdentity]

/-- Characterization of $1$-membership for $I_e^\mu$: $I_e^\mu(x, y) = 1 \iff x = y$. -/
theorem inducedIdentity_apply_eq_one_iff (μ : NormalFuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (x y : G) :
    inducedIdentity μ hμ x y = 1 ↔ x = y := by
  rw [inducedIdentity_apply, hμ, inv_mul_eq_one]

/-- Right identity modulo `FuzzyMap.Equiv` for arbitrary `f : FuzzyAut G` using `I_e^μ`. -/
theorem fuzzyAut_comp_inducedIdentity_equiv (μ : NormalFuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (f : FuzzyAut G) :
    (FuzzyIso.comp f (inducedIdentity μ hμ)).toFuzzyMap.Equiv f.toFuzzyMap :=
  FuzzyAut.comp_identity_equiv f (inducedIdentity μ hμ) (inducedIdentity_apply_eq_one_iff μ hμ)

/-- Left identity modulo `FuzzyMap.Equiv` for arbitrary `f : FuzzyAut G` using `I_e^μ`. -/
theorem inducedIdentity_comp_fuzzyAut_equiv (μ : NormalFuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (f : FuzzyAut G) :
    (FuzzyIso.comp (inducedIdentity μ hμ) f).toFuzzyMap.Equiv f.toFuzzyMap :=
  FuzzyAut.identity_comp_equiv f (inducedIdentity μ hμ) (inducedIdentity_apply_eq_one_iff μ hμ)

/-- Strict right identity for induced fuzzy inner automorphisms: `f_g^μ ∘ I_e^μ = f_g^μ`. -/
theorem inducedInnerAut_comp_inducedIdentity (μ : NormalFuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (g : G) :
    FuzzyIso.comp (inducedInnerAut μ hμ g) (inducedIdentity μ hμ) = inducedInnerAut μ hμ g := by
  change FuzzyIso.comp (inducedInnerAut μ hμ g) (inducedInnerAut μ hμ 1) = _
  rw [inducedInnerAut_comp_eq, one_mul]

/-- Strict left identity for induced fuzzy inner automorphisms: `I_e^μ ∘ f_g^μ = f_g^μ`. -/
theorem inducedIdentity_comp_inducedInnerAut (μ : NormalFuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (g : G) :
    FuzzyIso.comp (inducedIdentity μ hμ) (inducedInnerAut μ hμ g) = inducedInnerAut μ hμ g := by
  change FuzzyIso.comp (inducedInnerAut μ hμ 1) (inducedInnerAut μ hμ g) = _
  rw [inducedInnerAut_comp_eq, mul_one]

/-- Strict inverse equality for induced fuzzy inner automorphisms: `(f_g^μ)⁻¹ = f_{g⁻¹}^μ`. -/
theorem inducedInnerAut_symm_eq (μ : NormalFuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1)
    (g : G) : (inducedInnerAut μ hμ g).symm = inducedInnerAut μ hμ g⁻¹ := by
  ext x y
  rw [FuzzyIso.symm_apply, inducedInnerAut_apply, inducedInnerAut_apply]
  have hinv := μ.apply_inv (y⁻¹ * g * x * g⁻¹)
  have hconj := μ.conj_eq (x⁻¹ * g⁻¹ * y * g) g⁻¹
  have hid : (y⁻¹ * g * x * g⁻¹)⁻¹ = (g⁻¹)⁻¹ * (x⁻¹ * g⁻¹ * y * g) * g⁻¹ := by group
  rw [← hinv, hid, hconj, inv_inv]

/-- Equivalence inverse law for induced fuzzy inner automorphisms: `(f_g^μ)⁻¹ ≡ f_{g⁻¹}^μ`. -/
theorem inducedInnerAut_symm_equiv (μ : NormalFuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1)
    (g : G) :
    (inducedInnerAut μ hμ g).symm.toFuzzyMap.Equiv
      (inducedInnerAut μ hμ g⁻¹).toFuzzyMap := by
  rw [inducedInnerAut_symm_eq]

/-- Composition inverse identities for induced fuzzy inner automorphisms:
`f_g^μ ∘ f_{g⁻¹}^μ = I_e^μ` and `f_{g⁻¹}^μ ∘ f_g^μ = I_e^μ`. -/
theorem inducedInnerAut_comp_inv_eq (μ : NormalFuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1)
    (g : G) :
    FuzzyIso.comp (inducedInnerAut μ hμ g) (inducedInnerAut μ hμ g⁻¹) =
        inducedIdentity μ hμ ∧
      FuzzyIso.comp (inducedInnerAut μ hμ g⁻¹) (inducedInnerAut μ hμ g) =
        inducedIdentity μ hμ := by
  constructor <;> rw [inducedInnerAut_comp_eq] <;> simp [inducedIdentity]

end

/-- Counterexample refuting `IsLiteralClassPreserving` on `Equiv.Perm (Fin 3)` for the induced
fuzzy inner automorphism associated with `(0 1)` and `NormalFuzzySubgroup.permFinThreeAlt`. -/
theorem not_isLiteralClassPreserving_inducedInner_perm_fin_three :
    ¬ IsLiteralClassPreserving
      (inducedInnerAut NormalFuzzySubgroup.permFinThreeAlt
        NormalFuzzySubgroup.permFinThreeAlt_eq_one_iff (Equiv.swap (0 : Fin 3) 1)).toFuzzyMap := by
  intro hlit
  exact not_exists_isLiteralClassPreserving_perm_fin_three ⟨_, hlit⟩

/-- Counterexample on `Equiv.Perm (Fin 3)` showing that `I_e^μ ∘ f_{(0 1)}^μ` is not
fuzzy-image equivalent to `I_e^μ`. -/
theorem not_inducedIdentity_comp_equiv_inducedIdentity_perm_fin_three :
    ¬ (FuzzyIso.comp
        (inducedIdentity NormalFuzzySubgroup.permFinThreeAlt
          NormalFuzzySubgroup.permFinThreeAlt_eq_one_iff)
        (inducedInnerAut NormalFuzzySubgroup.permFinThreeAlt
          NormalFuzzySubgroup.permFinThreeAlt_eq_one_iff
          (Equiv.swap (0 : Fin 3) 1))).toFuzzyMap.Equiv
        (inducedIdentity NormalFuzzySubgroup.permFinThreeAlt
          NormalFuzzySubgroup.permFinThreeAlt_eq_one_iff).toFuzzyMap := by
  intro heqv
  have h := heqv (Equiv.swap (0 : Fin 3) 2)
  rw [inducedIdentity_comp_inducedInnerAut] at h
  simp only [inducedInnerAut_image, inducedIdentity] at h
  exact (by decide : (Equiv.swap (0 : Fin 3) 1)⁻¹ * Equiv.swap 0 2 * Equiv.swap 0 1 ≠
    Equiv.swap 0 2) h

end InducedMapsAndLemmas

section InducedInnerAutGroupSection

/-- Criterion for fuzzy-image equivalence of two induced fuzzy inner automorphisms:
`f_{g₁}^μ ≡ f_{g₂}^μ ↔ g₁⁻¹ * g₂ ∈ Subgroup.center G`. -/
theorem inducedInnerAut_equiv_iff {G : Type*} [Group G] (μ : NormalFuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (g₁ g₂ : G) :
    (inducedInnerAut μ hμ g₁).toFuzzyMap.Equiv (inducedInnerAut μ hμ g₂).toFuzzyMap ↔
      g₁⁻¹ * g₂ ∈ Subgroup.center G := by
  constructor
  · intro heqv
    have hcenter : g₂ * g₁⁻¹ ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro x
      have hx := heqv x
      simp only [inducedInnerAut_image] at hx
      calc
        x * (g₂ * g₁⁻¹) = g₂ * (g₂⁻¹ * x * g₂) * g₁⁻¹ := by group
        _ = g₂ * (g₁⁻¹ * x * g₁) * g₁⁻¹ := by rw [← hx]
        _ = (g₂ * g₁⁻¹) * x := by group
    have hcomm := (Subgroup.mem_center_iff.mp hcenter) g₁⁻¹
    have hinv : g₁⁻¹ * g₂ = g₂ * g₁⁻¹ := by
      calc
        g₁⁻¹ * g₂ = g₁⁻¹ * (g₂ * g₁⁻¹) * g₁ := by group
        _ = (g₂ * g₁⁻¹) * g₁⁻¹ * g₁ := by rw [hcomm]
        _ = g₂ * g₁⁻¹ := by group
    rwa [hinv]
  · intro hmem x
    simp only [inducedInnerAut_image]
    have hcomm := (Subgroup.mem_center_iff.mp hmem (g₁⁻¹ * x * g₁)).symm
    calc
      g₁⁻¹ * x * g₁ = (g₁⁻¹ * g₂)⁻¹ * ((g₁⁻¹ * g₂) * (g₁⁻¹ * x * g₁)) := by group
      _ = (g₁⁻¹ * g₂)⁻¹ * ((g₁⁻¹ * x * g₁) * (g₁⁻¹ * g₂)) := by rw [← hcomm]
      _ = g₂⁻¹ * x * g₂ := by group

/-- Criterion for equality of two induced fuzzy inner automorphisms:
`f_{g₁}^μ = f_{g₂}^μ ↔ g₁⁻¹ * g₂ ∈ Subgroup.center G`. -/
theorem inducedInnerAut_eq_iff {G : Type*} [Group G] (μ : NormalFuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (g₁ g₂ : G) :
    inducedInnerAut μ hμ g₁ = inducedInnerAut μ hμ g₂ ↔ g₁⁻¹ * g₂ ∈ Subgroup.center G := by
  constructor
  · intro heq
    exact (inducedInnerAut_equiv_iff μ hμ g₁ g₂).mp (by rw [heq])
  · intro hmem
    ext x y
    rw [inducedInnerAut_apply, inducedInnerAut_apply]
    have hcomm : g₁⁻¹ * g₂ * y = y * (g₁⁻¹ * g₂) :=
      ((Subgroup.mem_center_iff.mp hmem) y).symm
    have hconj : g₂ * y * g₂⁻¹ = g₁ * y * g₁⁻¹ := by
      calc
        g₂ * y * g₂⁻¹ = g₁ * ((g₁⁻¹ * g₂) * y) * g₂⁻¹ := by group
        _ = g₁ * (y * (g₁⁻¹ * g₂)) * g₂⁻¹ := by rw [hcomm]
        _ = g₁ * y * g₁⁻¹ := by group
    exact congrArg Subtype.val <| calc
      μ (x⁻¹ * g₁ * y * g₁⁻¹) = μ (x⁻¹ * (g₁ * y * g₁⁻¹)) := by group
      _ = μ (x⁻¹ * (g₂ * y * g₂⁻¹)) := by rw [hconj]
      _ = μ (x⁻¹ * g₂ * y * g₂⁻¹) := by group

/-- The group `Inn_F(G, μ)` of fuzzy inner automorphisms of `G` induced by a normal fuzzy
subgroup `μ` satisfying `μ x = 1 ↔ x = 1`. -/
@[ext]
structure InducedInnerAut (G : Type*) [Group G] (μ : NormalFuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) where
  /-- The underlying fuzzy automorphism `f_g^μ : FuzzyAut G`. -/
  toFuzzyAut : FuzzyAut G
  /-- Witness expressing `toFuzzyAut = inducedInnerAut μ hμ g`. -/
  exists_gen : ∃ g : G, toFuzzyAut = inducedInnerAut μ hμ g

namespace InducedInnerAut

section

variable {G : Type*} [Group G] {μ : NormalFuzzySubgroup G} {hμ : ∀ x : G, μ x = 1 ↔ x = 1}

/-- Canonical constructor of `InducedInnerAut` from `g : G`. -/
noncomputable def ofGen (μ : NormalFuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1)
    (g : G) : InducedInnerAut G μ hμ :=
  ⟨inducedInnerAut μ hμ g, g, rfl⟩

/-- Underlying `FuzzyAut` of `InducedInnerAut.ofGen μ hμ g`. -/
@[simp, grind =] lemma ofGen_toFuzzyAut (μ : NormalFuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (g : G) :
    (ofGen μ hμ g).toFuzzyAut = inducedInnerAut μ hμ g := by rfl

/-- Extensionality for `InducedInnerAut.ofGen`:
`ofGen μ hμ g₁ = ofGen μ hμ g₂ ↔ g₁⁻¹ * g₂ ∈ Z(G)`. -/
theorem ofGen_eq_iff (g₁ g₂ : G) :
    ofGen μ hμ g₁ = ofGen μ hμ g₂ ↔ g₁⁻¹ * g₂ ∈ Subgroup.center G := by
  rw [InducedInnerAut.ext_iff]
  exact inducedInnerAut_eq_iff μ hμ g₁ g₂

/-- When `Subgroup.center G = ⊥`, every element of `InducedInnerAut G μ hμ` is induced by a
unique element `g : G`. -/
theorem existsUnique_gen (hZ : Subgroup.center G = ⊥) (f : InducedInnerAut G μ hμ) :
    ∃! g : G, f.toFuzzyAut = inducedInnerAut μ hμ g := by
  obtain ⟨g, hg⟩ := f.exists_gen
  refine ⟨g, hg, fun g' hg' ↦ ?_⟩
  have heq : inducedInnerAut μ hμ g = inducedInnerAut μ hμ g' := hg.symm.trans hg'
  rw [inducedInnerAut_eq_iff, hZ, Subgroup.mem_bot, inv_mul_eq_one] at heq
  exact heq.symm

/-- `InducedInnerAut G μ hμ` (`Inn_F(G, μ)`) forms a group under fuzzy-map composition. -/
noncomputable instance instGroup : Group (InducedInnerAut G μ hμ) where
  mul f₁ f₂ := ⟨FuzzyIso.comp f₁.toFuzzyAut f₂.toFuzzyAut, by
    obtain ⟨g₁, hg₁⟩ := f₁.exists_gen
    obtain ⟨g₂, hg₂⟩ := f₂.exists_gen
    refine ⟨g₂ * g₁, ?_⟩
    rw [hg₁, hg₂, inducedInnerAut_comp_eq]⟩
  mul_assoc f₁ f₂ f₃ := by
    refine InducedInnerAut.ext ?_
    exact FuzzyIso.comp_assoc _ _ _
  one := ⟨inducedIdentity μ hμ, 1, by rfl⟩
  one_mul f := by
    obtain ⟨g, hg⟩ := f.exists_gen
    refine InducedInnerAut.ext ?_
    change FuzzyIso.comp (inducedIdentity μ hμ) f.toFuzzyAut = f.toFuzzyAut
    rw [hg, inducedIdentity_comp_inducedInnerAut]
  mul_one f := by
    obtain ⟨g, hg⟩ := f.exists_gen
    refine InducedInnerAut.ext ?_
    change FuzzyIso.comp f.toFuzzyAut (inducedIdentity μ hμ) = f.toFuzzyAut
    rw [hg, inducedInnerAut_comp_inducedIdentity]
  inv f := ⟨f.toFuzzyAut.symm, by
    obtain ⟨g, hg⟩ := f.exists_gen
    refine ⟨g⁻¹, ?_⟩
    rw [hg, inducedInnerAut_symm_eq]⟩
  inv_mul_cancel f := by
    obtain ⟨g, hg⟩ := f.exists_gen
    refine InducedInnerAut.ext ?_
    change FuzzyIso.comp f.toFuzzyAut.symm f.toFuzzyAut = inducedIdentity μ hμ
    rw [hg, inducedInnerAut_symm_eq, inducedInnerAut_comp_eq, mul_inv_cancel]
    rfl

/-- Multiplication of generators in `InducedInnerAut`: `ofGen g₁ * ofGen g₂ = ofGen (g₂ * g₁)`. -/
@[simp, grind =] lemma ofGen_mul (g₁ g₂ : G) :
    ofGen μ hμ g₁ * ofGen μ hμ g₂ = ofGen μ hμ (g₂ * g₁) := by
  refine InducedInnerAut.ext ?_
  change FuzzyIso.comp (inducedInnerAut μ hμ g₁) (inducedInnerAut μ hμ g₂) =
    inducedInnerAut μ hμ (g₂ * g₁)
  exact inducedInnerAut_comp_eq μ hμ g₁ g₂

/-- Identity in `InducedInnerAut` equals `ofGen 1`. -/
@[simp, grind =] lemma one_eq_ofGen : (1 : InducedInnerAut G μ hμ) = ofGen μ hμ 1 := by rfl

/-- Inversion of generators in `InducedInnerAut`: `(ofGen g)⁻¹ = ofGen g⁻¹`. -/
@[simp, grind =] lemma ofGen_inv (g : G) : (ofGen μ hμ g)⁻¹ = ofGen μ hμ g⁻¹ := by
  refine InducedInnerAut.ext ?_
  change (inducedInnerAut μ hμ g).symm = inducedInnerAut μ hμ g⁻¹
  exact inducedInnerAut_symm_eq μ hμ g

/-- Canonical group isomorphism `InducedInnerAut G μ hμ ≃* fuzzyInnerAutSubgroup G` identifying
`Inn_F(G, μ)` with `Inn_F(G)`. -/
noncomputable def toFuzzyInnerAutSubgroup :
    InducedInnerAut G μ hμ ≃* fuzzyInnerAutSubgroup G :=
  MulEquiv.ofBijective
    ({ toFun := fun f ↦ ⟨FuzzyAutGroup.mk f.toFuzzyAut, by
        obtain ⟨g, hg⟩ := f.exists_gen
        rw [hg, mem_fuzzyInnerAutSubgroup_iff, isFuzzyInnerAut_mk, isFuzzyInnerAutRel_iff]
        exact ⟨g, fun x y ↦ by
          rw [FuzzyMap.apply_eq_one_iff, inducedInnerAut_image, eq_comm]⟩⟩
       map_one' := by
        ext1
        exact FuzzyAutGroup.mk_eq_one_of_identity (inducedIdentity_apply_eq_one_iff μ hμ)
       map_mul' := fun f₁ f₂ ↦ by
        ext1
        exact (FuzzyAutGroup.mk_mul f₁.toFuzzyAut f₂.toFuzzyAut).symm } :
      InducedInnerAut G μ hμ →* fuzzyInnerAutSubgroup G)
    ⟨fun f₁ f₂ h ↦ by
      obtain ⟨g₁, hg₁⟩ := f₁.exists_gen
      obtain ⟨g₂, hg₂⟩ := f₂.exists_gen
      have hmk : FuzzyAutGroup.mk f₁.toFuzzyAut = FuzzyAutGroup.mk f₂.toFuzzyAut :=
        congrArg Subtype.val h
      rw [FuzzyAutGroup.mk_eq_mk_iff, hg₁, hg₂, inducedInnerAut_equiv_iff] at hmk
      exact InducedInnerAut.ext (hg₁.trans ((inducedInnerAut_eq_iff μ hμ g₁ g₂).mpr hmk) |>.trans
        hg₂.symm),
     fun ⟨a, ha⟩ ↦ by
      induction a using FuzzyAutGroup.inductionOn with
      | h f =>
        rw [mem_fuzzyInnerAutSubgroup_iff, isFuzzyInnerAut_mk, isFuzzyInnerAutRel_iff] at ha
        obtain ⟨g, hg⟩ := ha
        refine ⟨ofGen μ hμ g, ?_⟩
        ext1
        change FuzzyAutGroup.mk (inducedInnerAut μ hμ g) = FuzzyAutGroup.mk f
        rw [FuzzyAutGroup.mk_eq_mk_iff]
        intro x
        rw [inducedInnerAut_image]
        exact ((hg x (f.image x)).mp (f.apply_image x)).symm⟩

/-- Underlying `FuzzyAutGroup G` class of `InducedInnerAut.toFuzzyInnerAutSubgroup f`. -/
@[simp, grind =] lemma toFuzzyInnerAutSubgroup_apply_coe (f : InducedInnerAut G μ hμ) :
    (toFuzzyInnerAutSubgroup f : FuzzyAutGroup G) = FuzzyAutGroup.mk f.toFuzzyAut := by rfl

/-- Fuzzy image evaluation of `(InducedInnerAut.toFuzzyInnerAutSubgroup).symm y`. -/
@[simp, grind =] lemma toFuzzyInnerAutSubgroup_symm_toFuzzyAut_image
    (y : fuzzyInnerAutSubgroup G) (x : G) :
    ((toFuzzyInnerAutSubgroup (G := G) (μ := μ) (hμ := hμ)).symm y).toFuzzyAut.image x =
      FuzzyAutGroup.toMulAut (y : FuzzyAutGroup G) x := by
  have h1 : (toFuzzyInnerAutSubgroup
      ((toFuzzyInnerAutSubgroup (G := G) (μ := μ) (hμ := hμ)).symm y) :
        FuzzyAutGroup G) = (y : FuzzyAutGroup G) :=
    congrArg Subtype.val
      ((toFuzzyInnerAutSubgroup (G := G) (μ := μ) (hμ := hμ)).apply_symm_apply y)
  rw [toFuzzyInnerAutSubgroup_apply_coe] at h1
  have h2 := congrArg (fun a : FuzzyAutGroup G ↦ FuzzyAutGroup.toMulAut a x) h1
  simpa using h2

end

end InducedInnerAut

end InducedInnerAutGroupSection

section TheoremsFiveThreeAndFour

section

variable {G : Type*} [Group G]

/-- The canonical surjective homomorphism `ζ : G →* Inn_F(G, μ)` defined by `g ↦ f_{g⁻¹}^μ`. -/
noncomputable def zetaHom (μ : NormalFuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1) :
    G →* InducedInnerAut G μ hμ where
  toFun g := InducedInnerAut.ofGen μ hμ g⁻¹
  map_one' := by simp [InducedInnerAut.ofGen]
  map_mul' g₁ g₂ := by
    rw [mul_inv_rev, InducedInnerAut.ofGen_mul]

/-- Pointwise evaluation of `zetaHom`. -/
@[simp, grind =] lemma zetaHom_apply (μ : NormalFuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (g : G) :
    zetaHom μ hμ g = InducedInnerAut.ofGen μ hμ g⁻¹ := by rfl

/-- `zetaHom` is surjective onto `InducedInnerAut G μ hμ`. -/
theorem zetaHom_surjective (μ : NormalFuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1) :
    Function.Surjective (zetaHom μ hμ) := by
  rintro ⟨f, g, rfl⟩
  refine ⟨g⁻¹, ?_⟩
  ext x y
  simp [zetaHom_apply, InducedInnerAut.ofGen]

/-- The kernel of `zetaHom` equals the center `Subgroup.center G`. -/
@[simp] theorem ker_zetaHom (μ : NormalFuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1) :
    (zetaHom μ hμ).ker = Subgroup.center G := by
  ext g
  rw [MonoidHom.mem_ker, zetaHom_apply, InducedInnerAut.one_eq_ofGen,
    InducedInnerAut.ofGen_eq_iff, inv_inv, mul_one]

/-- Canonical group isomorphism `G ⧸ Subgroup.center G ≃* InducedInnerAut G μ hμ` induced by
`zetaHom`. -/
noncomputable def quotientCenterMulEquivInducedInnerAut (μ : NormalFuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) :
    G ⧸ Subgroup.center G ≃* InducedInnerAut G μ hμ :=
  (QuotientGroup.quotientMulEquivOfEq (ker_zetaHom μ hμ).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (zetaHom μ hμ) (zetaHom_surjective μ hμ))

/-- Forward evaluation of `quotientCenterMulEquivInducedInnerAut` on coset `QuotientGroup.mk g`. -/
@[simp, grind =] lemma quotientCenterMulEquivInducedInnerAut_mk (μ : NormalFuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (g : G) :
    quotientCenterMulEquivInducedInnerAut μ hμ (QuotientGroup.mk g) =
      InducedInnerAut.ofGen μ hμ g⁻¹ := by rfl

/-- Inverse evaluation of `quotientCenterMulEquivInducedInnerAut` on generator `ofGen μ hμ g`. -/
@[simp, grind =] lemma quotientCenterMulEquivInducedInnerAut_symm_ofGen (μ : NormalFuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (g : G) :
    (quotientCenterMulEquivInducedInnerAut μ hμ).symm (InducedInnerAut.ofGen μ hμ g) =
      QuotientGroup.mk g⁻¹ := by
  apply (quotientCenterMulEquivInducedInnerAut μ hμ).injective
  simp

/-- Refutation of representative independence for the relation formula `(a, f_b^μ) ↦ μ(a⁻¹ * b⁻¹)`
whenever `Subgroup.center G ≠ ⊥`: there exist `b₁, b₂ : G` with `f_{b₁}^μ = f_{b₂}^μ` yet
`μ (1⁻¹ * b₁⁻¹) ≠ μ (1⁻¹ * b₂⁻¹)`. -/
theorem not_wellDefined_theta_of_center_ne_bot (μ : NormalFuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (hZ : Subgroup.center G ≠ ⊥) :
    ∃ b₁ b₂ : G, InducedInnerAut.ofGen μ hμ b₁ = InducedInnerAut.ofGen μ hμ b₂ ∧
      μ ((1 : G)⁻¹ * b₁⁻¹) ≠ μ ((1 : G)⁻¹ * b₂⁻¹) := by
  obtain ⟨z, hz_mem, hz1⟩ : ∃ z ∈ Subgroup.center G, z ≠ 1 := by
    by_contra hnone
    push Not at hnone
    exact hZ ((Subgroup.eq_bot_iff_forall _).mpr hnone)
  refine ⟨1, z, ?_, ?_⟩
  · rw [InducedInnerAut.ofGen_eq_iff, inv_one, one_mul]
    exact hz_mem
  · intro heq
    have h1 : μ ((1 : G)⁻¹ * (1 : G)⁻¹) = 1 := by
      rw [inv_one, one_mul]
      exact (hμ 1).mpr rfl
    rw [h1, eq_comm, inv_one, one_mul, hμ, inv_eq_one] at heq
    exact hz1 heq

/-- Under `Subgroup.center G = ⊥`, the generator `b` in `f : InducedInnerAut G μ hμ` is unique,
making the fuzzy relation `θ(a, f_b^μ) = μ(a⁻¹ * b⁻¹)` well-defined. -/
noncomputable def thetaRel (μ : NormalFuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1)
    (hZ : Subgroup.center G = ⊥) (a : G) (f : InducedInnerAut G μ hμ) : unitInterval :=
  μ (a⁻¹ * (Classical.choose (InducedInnerAut.existsUnique_gen hZ f).exists)⁻¹)

/-- Definitional unfolding of `thetaRel`. -/
lemma thetaRel_def (μ : NormalFuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1)
    (hZ : Subgroup.center G = ⊥) (a : G) (f : InducedInnerAut G μ hμ) :
    thetaRel μ hμ hZ a f =
      μ (a⁻¹ * (Classical.choose (InducedInnerAut.existsUnique_gen hZ f).exists)⁻¹) := by rfl

/-- Evaluation formula for `thetaRel` on `ofGen μ hμ b`:
`thetaRel μ hμ hZ a (ofGen μ hμ b) = μ (a⁻¹ * b⁻¹)`. -/
@[simp, grind =] theorem thetaRel_ofGen (μ : NormalFuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (hZ : Subgroup.center G = ⊥) (a b : G) :
    thetaRel μ hμ hZ a (InducedInnerAut.ofGen μ hμ b) = μ (a⁻¹ * b⁻¹) := by
  rw [thetaRel_def]
  have hb : (InducedInnerAut.ofGen μ hμ b).toFuzzyAut =
      inducedInnerAut μ hμ
        (Classical.choose (InducedInnerAut.existsUnique_gen hZ
          (InducedInnerAut.ofGen μ hμ b)).exists) :=
    Classical.choose_spec (InducedInnerAut.existsUnique_gen hZ
      (InducedInnerAut.ofGen μ hμ b)).exists
  change inducedInnerAut μ hμ b = _ at hb
  rw [inducedInnerAut_eq_iff, hZ, Subgroup.mem_bot, inv_mul_eq_one] at hb
  rw [← hb]

/-- Whenever `Subgroup.center G = ⊥`, the explicit fuzzy relation `θ(a, f_b^μ) = μ(a⁻¹ * b⁻¹)`
is a fuzzy isomorphism `FuzzyIso G (Inn_F(G, μ))`. -/
noncomputable def thetaFuzzyIso (μ : NormalFuzzySubgroup G) (hμ : ∀ x : G, μ x = 1 ↔ x = 1)
    (hZ : Subgroup.center G = ⊥) : FuzzyIso G (InducedInnerAut G μ hμ) where
  memRel := thetaRel μ hμ hZ
  existsUnique_one a := by
    refine ⟨InducedInnerAut.ofGen μ hμ a⁻¹, ?_, ?_⟩
    · dsimp only
      rw [thetaRel_ofGen, inv_inv, inv_mul_cancel]
      exact (hμ 1).mpr rfl
    · intro f hb
      obtain ⟨b, hfb⟩ := f.exists_gen
      have hf : f = InducedInnerAut.ofGen μ hμ b := InducedInnerAut.ext hfb
      subst hf
      rw [thetaRel_ofGen, hμ] at hb
      have hba : b = a⁻¹ := by
        calc
          b = (b⁻¹)⁻¹ := (inv_inv b).symm
          _ = (a * (a⁻¹ * b⁻¹))⁻¹ := by group
          _ = (a * 1)⁻¹ := by rw [hb]
          _ = a⁻¹ := by group
      subst hba
      rfl
  map_mul' a₁ a₂ f := by
    obtain ⟨c, hfc⟩ := f.exists_gen
    have hf : f = InducedInnerAut.ofGen μ hμ c := InducedInnerAut.ext hfc
    subst hf
    change thetaRel μ hμ hZ (a₁ * a₂) (InducedInnerAut.ofGen μ hμ c) =
      FuzzyHom.mulSup (thetaRel μ hμ hZ) a₁ a₂ (InducedInnerAut.ofGen μ hμ c)
    rw [thetaRel_ofGen]
    refine le_antisymm ?_ ?_
    · have hmul : InducedInnerAut.ofGen μ hμ c =
          InducedInnerAut.ofGen μ hμ a₁⁻¹ * InducedInnerAut.ofGen μ hμ (c * a₁) := by
        rw [InducedInnerAut.ofGen_mul]
        congr 1
        group
      have hbound := FuzzyHom.le_mulSup (thetaRel μ hμ hZ) a₁ a₂ hmul
      rw [thetaRel_ofGen, thetaRel_ofGen, inv_inv, inv_mul_cancel, (hμ 1).mpr rfl,
        min_eq_right unitInterval.le_one'] at hbound
      simpa [mul_inv_rev, mul_assoc] using hbound
    · refine FuzzyHom.mulSup_le _ _ _ ?_
      intro fx fy hc
      obtain ⟨x, hx⟩ := fx.exists_gen
      obtain ⟨y, hy⟩ := fy.exists_gen
      have hfx : fx = InducedInnerAut.ofGen μ hμ x := InducedInnerAut.ext hx
      have hfy : fy = InducedInnerAut.ofGen μ hμ y := InducedInnerAut.ext hy
      subst hfx hfy
      rw [InducedInnerAut.ofGen_mul, InducedInnerAut.ofGen_eq_iff, hZ, Subgroup.mem_bot,
        inv_mul_eq_one] at hc
      subst hc
      rw [thetaRel_ofGen, thetaRel_ofGen]
      have hid1 : (a₁ * a₂)⁻¹ * (y * x)⁻¹ = (a₂⁻¹ * a₁⁻¹ * x⁻¹) * y⁻¹ := by group
      have hid2 : y⁻¹ * (a₂⁻¹ * a₁⁻¹ * x⁻¹) = (y⁻¹ * a₂⁻¹) * (a₁⁻¹ * x⁻¹) := by group
      have hmin := μ.min_le_mul (y⁻¹ * a₂⁻¹) (a₁⁻¹ * x⁻¹)
      have hcomm : μ (y⁻¹ * a₂⁻¹) = μ (a₂⁻¹ * y⁻¹) := μ.mul_comm y⁻¹ a₂⁻¹
      rw [hcomm, min_comm, ← hid2, μ.mul_comm y⁻¹ (a₂⁻¹ * a₁⁻¹ * x⁻¹), ← hid1] at hmin
      exact hmin
  isBijective' := by
    refine ⟨?_, ?_⟩
    · intro a₁ a₂ f h₁ h₂
      obtain ⟨b, hfb⟩ := f.exists_gen
      have hf : f = InducedInnerAut.ofGen μ hμ b := InducedInnerAut.ext hfb
      subst hf
      change thetaRel μ hμ hZ a₁ (InducedInnerAut.ofGen μ hμ b) = 1 at h₁
      change thetaRel μ hμ hZ a₂ (InducedInnerAut.ofGen μ hμ b) = 1 at h₂
      rw [thetaRel_ofGen, hμ] at h₁ h₂
      have ha₁ : a₁ = b⁻¹ := by
        calc
          a₁ = (a₁⁻¹)⁻¹ := (inv_inv a₁).symm
          _ = ((a₁⁻¹ * b⁻¹) * b)⁻¹ := by group
          _ = (1 * b)⁻¹ := by rw [h₁]
          _ = b⁻¹ := by group
      have ha₂ : a₂ = b⁻¹ := by
        calc
          a₂ = (a₂⁻¹)⁻¹ := (inv_inv a₂).symm
          _ = ((a₂⁻¹ * b⁻¹) * b)⁻¹ := by group
          _ = (1 * b)⁻¹ := by rw [h₂]
          _ = b⁻¹ := by group
      exact ha₁.trans ha₂.symm
    · intro f
      obtain ⟨g, hfg⟩ := f.exists_gen
      have hf : f = InducedInnerAut.ofGen μ hμ g := InducedInnerAut.ext hfg
      subst hf
      refine ⟨g⁻¹, ?_⟩
      change thetaRel μ hμ hZ g⁻¹ (InducedInnerAut.ofGen μ hμ g) = 1
      rw [thetaRel_ofGen, inv_inv, mul_inv_cancel]
      exact (hμ 1).mpr rfl

/-- Pointwise evaluation of `thetaFuzzyIso` on `ofGen μ hμ b`. -/
@[simp, grind =] theorem thetaFuzzyIso_apply_ofGen (μ : NormalFuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (hZ : Subgroup.center G = ⊥) (a b : G) :
    thetaFuzzyIso μ hμ hZ a (InducedInnerAut.ofGen μ hμ b) = μ (a⁻¹ * b⁻¹) :=
  thetaRel_ofGen μ hμ hZ a b

/-- Whenever `Subgroup.center G = ⊥`, `G` is fuzzy isomorphic to `Inn_F(G, μ)`. -/
theorem isFuzzyIsomorphic_inducedInnerAut_of_center_eq_bot (μ : NormalFuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) (hZ : Subgroup.center G = ⊥) :
    IsFuzzyIsomorphic G (InducedInnerAut G μ hμ) :=
  ⟨thetaFuzzyIso μ hμ hZ⟩

/-- Necessary and sufficient characterization of fuzzy isomorphism between `G` and
`Inn_F(G, μ)`: `G` is fuzzy isomorphic to `Inn_F(G, μ)` if and only if `G` is classically
isomorphic to `G ⧸ Subgroup.center G`. -/
theorem isFuzzyIsomorphic_inducedInnerAut_iff (μ : NormalFuzzySubgroup G)
    (hμ : ∀ x : G, μ x = 1 ↔ x = 1) :
    IsFuzzyIsomorphic G (InducedInnerAut G μ hμ) ↔
      Nonempty (G ≃* G ⧸ Subgroup.center G) := by
  rw [FuzzyIso.nonempty_iff_nonempty_mulEquiv]
  let q := quotientCenterMulEquivInducedInnerAut μ hμ
  exact ⟨fun ⟨e⟩ ↦ ⟨e.trans q.symm⟩, fun ⟨e⟩ ↦ ⟨e.trans q⟩⟩

end

/-- Three-valued normal fuzzy subgroup on the non-abelian dihedral group `DihedralGroup 4`
(`D₄`), taking `1` at `1`, `1/2` at the nontrivial central element `r 2`, and `0` elsewhere. -/
noncomputable def dihedralFourCenterNormal : NormalFuzzySubgroup (DihedralGroup 4) :=
  NormalFuzzySubgroup.ofNormalWithMid (Subgroup.center (DihedralGroup 4))
    ⟨1 / 2, by norm_num, by norm_num⟩

/-- `dihedralFourCenterNormal x = 1 ↔ x = 1`. -/
theorem dihedralFourCenterNormal_eq_one_iff (x : DihedralGroup 4) :
    dihedralFourCenterNormal x = 1 ↔ x = 1 :=
  NormalFuzzySubgroup.ofNormalWithMid_eq_one_iff (Subgroup.center (DihedralGroup 4))
    (Subtype.coe_lt_coe.mpr (by norm_num : (1 / 2 : ℝ) < 1)) x

/-- Non-abelian finite counterexample refuting unconditional `G ≅_F Inn_F(G, μ)`: for
`G = DihedralGroup 4` (`|D₄| = 8`, `|D₄ / Z(D₄)| = 4`), `D₄` is not fuzzy isomorphic to
`Inn_F(D₄, dihedralFourCenterNormal)`. -/
theorem not_isFuzzyIsomorphic_dihedral_four_inducedInnerAut :
    ¬ IsFuzzyIsomorphic (DihedralGroup 4)
      (InducedInnerAut (DihedralGroup 4) dihedralFourCenterNormal
        dihedralFourCenterNormal_eq_one_iff) := by
  rw [FuzzyIso.nonempty_iff_nonempty_mulEquiv]
  rintro ⟨e⟩
  let q := quotientCenterMulEquivInducedInnerAut dihedralFourCenterNormal
    dihedralFourCenterNormal_eq_one_iff
  let e' : DihedralGroup 4 ≃* DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4) :=
    e.trans q.symm
  have hr2 : DihedralGroup.r (2 : ZMod 4) ∈ Subgroup.center (DihedralGroup 4) := by
    rw [Subgroup.mem_center_iff]
    decide
  have hne1 : DihedralGroup.r (2 : ZMod 4) ≠ 1 := by decide
  have hcard_q : Fintype.card (DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4)) <
      Fintype.card (DihedralGroup 4) := by
    classical
    have hdvd : Fintype.card (Subgroup.center (DihedralGroup 4)) *
        Fintype.card (DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4)) =
        Fintype.card (DihedralGroup 4) := by
      have hlag := Subgroup.card_mul_index (Subgroup.center (DihedralGroup 4))
      rw [Subgroup.index_eq_card] at hlag
      simpa [Nat.card_eq_fintype_card] using hlag
    have hge : 2 ≤ Fintype.card (Subgroup.center (DihedralGroup 4)) := by
      refine Fintype.one_lt_card_iff.mpr ?_
      exact ⟨1, ⟨DihedralGroup.r 2, hr2⟩, fun h ↦ hne1 (congrArg Subtype.val h).symm⟩
    have hpos : 0 < Fintype.card (DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4)) :=
      Fintype.card_pos
    nlinarith
  exact hcard_q.ne (Fintype.card_congr e'.toEquiv).symm

/-- Minimal abelian finite counterexample refuting unconditional `G ≅_F Inn_F(G, μ)`: `ZMod 2`
is not fuzzy isomorphic to `Inn_F(ZMod 2, μ)` for any normal fuzzy subgroup `μ` with
`μ x = 1 ↔ x = 1`. -/
theorem not_isFuzzyIsomorphic_zmod_two_inducedInnerAut
    (μ2 : NormalFuzzySubgroup (Multiplicative (ZMod 2)))
    (hμ2 : ∀ x : Multiplicative (ZMod 2), μ2 x = 1 ↔ x = 1) :
    ¬ IsFuzzyIsomorphic (Multiplicative (ZMod 2))
      (InducedInnerAut (Multiplicative (ZMod 2)) μ2 hμ2) := by
  rw [FuzzyIso.nonempty_iff_nonempty_mulEquiv]
  rintro ⟨e⟩
  have h01 : Multiplicative.ofAdd (0 : ZMod 2) ≠ Multiplicative.ofAdd (1 : ZMod 2) := by decide
  have h1 : ∀ f₁ f₂ : InducedInnerAut (Multiplicative (ZMod 2)) μ2 hμ2, f₁ = f₂ := by
    intro f₁ f₂
    obtain ⟨g₁, hg₁⟩ := f₁.exists_gen
    obtain ⟨g₂, hg₂⟩ := f₂.exists_gen
    have hf₁ : f₁ = InducedInnerAut.ofGen μ2 hμ2 g₁ := InducedInnerAut.ext hg₁
    have hf₂ : f₂ = InducedInnerAut.ofGen μ2 hμ2 g₂ := InducedInnerAut.ext hg₂
    subst hf₁ hf₂
    rw [InducedInnerAut.ofGen_eq_iff, Subgroup.center_eq_top]
    trivial
  exact h01 (e.injective (h1 _ _))

end TheoremsFiveThreeAndFour

section JointWitness

/-- The symmetric group `S₃ = Equiv.Perm (Fin 3)` has trivial center. -/
theorem permFinThree_center_eq_bot : Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).mpr fun p hp ↦ by
    rw [Subgroup.mem_center_iff] at hp
    revert p hp
    decide

/-- Joint intended-domain non-vacuity witness on the non-abelian centerless group
`S₃ = Equiv.Perm (Fin 3)` with the genuinely three-valued normal fuzzy subgroup
`NormalFuzzySubgroup.permFinThreeAlt` (taking values `0`, `1/2`, `1`):
all standing and centerless hypotheses hold simultaneously, `Inn_F(S₃, μ)` is non-abelian,
`S₃ / Z(S₃) ≃* Inn_F(S₃, μ)`, and `thetaFuzzyIso` attains the non-crisp value `1/2`. -/
theorem permFinThree_joint_witness :
    Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ ∧
      ¬ IsMulCommutative
        (InducedInnerAut (Equiv.Perm (Fin 3)) NormalFuzzySubgroup.permFinThreeAlt
          NormalFuzzySubgroup.permFinThreeAlt_eq_one_iff) ∧
      Nonempty ((Equiv.Perm (Fin 3) ⧸ Subgroup.center (Equiv.Perm (Fin 3))) ≃*
        InducedInnerAut (Equiv.Perm (Fin 3)) NormalFuzzySubgroup.permFinThreeAlt
          NormalFuzzySubgroup.permFinThreeAlt_eq_one_iff) ∧
      IsFuzzyIsomorphic (Equiv.Perm (Fin 3))
        (InducedInnerAut (Equiv.Perm (Fin 3)) NormalFuzzySubgroup.permFinThreeAlt
          NormalFuzzySubgroup.permFinThreeAlt_eq_one_iff) ∧
      (thetaFuzzyIso NormalFuzzySubgroup.permFinThreeAlt
        NormalFuzzySubgroup.permFinThreeAlt_eq_one_iff permFinThree_center_eq_bot
        1 (InducedInnerAut.ofGen NormalFuzzySubgroup.permFinThreeAlt
          NormalFuzzySubgroup.permFinThreeAlt_eq_one_iff
          (Equiv.swap 0 1 * Equiv.swap 1 2))).1 = 1 / 2 := by
  have hZ : Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ := permFinThree_center_eq_bot
  refine ⟨hZ, ?_, ⟨quotientCenterMulEquivInducedInnerAut _ _⟩,
    isFuzzyIsomorphic_inducedInnerAut_of_center_eq_bot _ _ hZ, ?_⟩
  · intro hcomm
    have hθ := thetaFuzzyIso NormalFuzzySubgroup.permFinThreeAlt
      NormalFuzzySubgroup.permFinThreeAlt_eq_one_iff hZ
    have hcommG : ∀ a b : Equiv.Perm (Fin 3), a * b = b * a := fun a b ↦
      hθ.toMulEquiv.injective (by
        rw [map_mul, map_mul, hcomm.is_comm.comm (hθ.toMulEquiv a) (hθ.toMulEquiv b)])
    exact (by decide : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
      Equiv.swap 1 2 * Equiv.swap 0 1) (hcommG _ _)
  · rw [thetaFuzzyIso_apply_ofGen, inv_one, one_mul]
    have hmem : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹ ∈ alternatingGroup (Fin 3) := by
      rw [Equiv.Perm.mem_alternatingGroup]
      decide
    have hne1 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹ ≠ 1 := by decide
    change (NormalFuzzySubgroup.ofNormalWithMid (alternatingGroup (Fin 3))
      ⟨1 / 2, by norm_num, by norm_num⟩ _ : ℝ) = 1 / 2
    rw [NormalFuzzySubgroup.ofNormalWithMid_apply_of_mem _ _ hne1 hmem]

end JointWitness

end Papers.arxiv_1909_11184


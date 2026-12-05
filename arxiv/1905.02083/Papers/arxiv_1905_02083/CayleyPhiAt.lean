module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Randazzo, "Arboretum for a
   generalization of Ramanujan polynomials", arXiv:1905.02083, https://arxiv.org/abs/1905.02083.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_02083.CayleySelectionCore

/-!
# Single-Vertex Subdivision Operation $\varphi_{a, B}$ (`phiAt`) on Greg Trees

This module formalizes the single-vertex subdivision operation $\varphi_{a, B}$ (`phiAt`) from
Section 4 of Lucas Randazzo, *"Arboretum for a generalization of Ramanujan polynomials"*
(`arXiv:1905.02083v1`), under standard Lean axioms.

Given a Greg tree `G : GregTree n`, a labelled vertex `a : LabVert n`, and a finset of `beta`
values `B : Finset ℕ`, `phiAt a B G` inserts one new unlabelled vertex for each value in
`B ∩ G.improperBetaSet a`, orders them in a chain above `a`, and reattaches improper children of `a`
with `beta x ≤ y` at the minimum element `y` of that chain above `beta x`.

## Main declarations

- `RawGregTree.improperBetaSet`, `GregTree.improperBetaSet`
- `rawPhiAtParentAux`, `rawPhiAtParent`, `rawPhiAt`, `rawPhiAtEquiv`
- `rawPhiAt_unl`, `rawPhiAt_parent_apply`, `rawPhiAt_mem_children_iff`, `rawPhiAt_beta_of_cond`,
  `rawPhiAt_beta_min`, `rawPhiAt_improperBetaSet_of_ne`, `rawPhiAt_iso_of_iso`
- `phiAt`, `phiAt_mk`, `phiAt_unl`, `phiAt_inter_improperBetaSet`, `phiAt_eq_self_of_disjoint`,
  `phiAt_empty`, `phiAt_comm`

## Source correspondence

- `greg.tex` (Section 4, lines 345–356,
  `figures/{phinal,phi,phi2}.tex`).

## Formalization notes

None for the definitions and theorems formalized in this module.
-/

public section

namespace Papers.arxiv_1905_02083

/-! ### Single-Vertex Operation $\varphi_{a, B}$ (`phiAt`) on `GregTree n` -/

section PhiAtSection

namespace RawGregTree

/-- Improper-$\beta$ set of a labelled vertex `a` in a raw Greg tree `R`. -/
noncomputable def improperBetaSet {n : ℕ} (R : RawGregTree n) (a : LabVert n) : Finset ℕ := by
  classical exact ((R.children (.inl a)).filter fun c ↦ R.beta c < a.1).image R.beta

theorem improperBetaSet_def {n : ℕ} (R : RawGregTree n) (a : LabVert n) :
    R.improperBetaSet a = ((R.children (.inl a)).filter fun c ↦ R.beta c < a.1).image R.beta := by
  classical rfl

@[simp, grind =]
theorem mem_improperBetaSet_iff {n : ℕ} (R : RawGregTree n) {a : LabVert n} {m : ℕ} :
    m ∈ R.improperBetaSet a ↔ ∃ c ∈ R.children (.inl a), R.beta c < a.1 ∧ R.beta c = m := by
  classical simp only [improperBetaSet, Finset.mem_image, Finset.mem_filter, and_assoc]

theorem bounds_of_mem_improperBetaSet {n : ℕ} {R : RawGregTree n} {a : LabVert n} {m : ℕ}
    (hm : m ∈ R.improperBetaSet a) : 1 ≤ m ∧ m < a.1 := by
  obtain ⟨c, _, hlt, rfl⟩ := (R.mem_improperBetaSet_iff).mp hm; exact ⟨(R.betaVert c).2.1, hlt⟩

theorem Iso.improperBetaSet_eq {n : ℕ} {R₁ R₂ : RawGregTree n} (h : R₁.Iso R₂) (a : LabVert n) :
    R₁.improperBetaSet a = R₂.improperBetaSet a := by
  rw [RawGregTree.iso_iff] at h; obtain ⟨e, he⟩ := h; ext m; simp only [mem_improperBetaSet_iff]
  constructor
  · rintro ⟨c, hc, hlt, rfl⟩
    refine ⟨e c, ?_, by rwa [iso_beta_eq e he c], iso_beta_eq e he c⟩
    rw [← he a, iso_children_eq e he (.inl a), Finset.mem_map]; exact ⟨c, hc, rfl⟩
  · rintro ⟨c, hc, hlt, rfl⟩
    rw [← he a, iso_children_eq e he (.inl a), Finset.mem_map] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    exact ⟨c₀, hc₀, by rwa [← iso_beta_eq e he c₀], (iso_beta_eq e he c₀).symm⟩

end RawGregTree

namespace GregTree

/-- Improper-$\beta$ set of a labelled vertex `a` in a Greg tree `G : GregTree n`. -/
noncomputable def improperBetaSet {n : ℕ} (G : GregTree n) (a : LabVert n) : Finset ℕ :=
  Quotient.lift (fun R : RawGregTree n ↦ R.improperBetaSet a)
    (fun _ _ h ↦ RawGregTree.Iso.improperBetaSet_eq h a) G

theorem improperBetaSet_def {n : ℕ} (G : GregTree n) (a : LabVert n) :
    G.improperBetaSet a =
      Quotient.lift (fun R : RawGregTree n ↦ R.improperBetaSet a)
        (fun _ _ h ↦ RawGregTree.Iso.improperBetaSet_eq h a) G := by rfl

@[simp, grind =]
theorem improperBetaSet_mk {n : ℕ} (R : RawGregTree n) (a : LabVert n) :
    (mk R).improperBetaSet a = R.improperBetaSet a := by
  rw [improperBetaSet_def, mk_def, Quotient.lift_mk]

end GregTree

private theorem max'_congr {s₁ s₂ : Finset ℕ} (h : s₁ = s₂)
    (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty) : s₁.max' h₁ = s₂.max' h₂ := by
  subst h; rfl

private theorem min'_congr {s₁ s₂ : Finset ℕ} (h : s₁ = s₂)
    (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty) : s₁.min' h₁ = s₂.min' h₂ := by
  subst h; rfl

/-- Helper parent map on `GregVert n R.unl ⊕ {m // m ∈ B ∩ R.improperBetaSet a}` for
$\varphi_{a, B}$. -/
noncomputable def rawPhiAtParentAux {n : ℕ} (R : RawGregTree n) (a : LabVert n)
    (B : Finset ℕ) (v : GregVert n R.unl ⊕ {m : ℕ // m ∈ B ∩ R.improperBetaSet a}) :
    GregVert n R.unl ⊕ {m : ℕ // m ∈ B ∩ R.improperBetaSet a} := by
  classical
  let B' := B ∩ R.improperBetaSet a
  exact match v with
  | .inl x =>
    if x = .inl a then
      if hS : B'.Nonempty then .inr ⟨B'.max' hS, Finset.max'_mem B' hS⟩
      else .inl (R.parent (.inl a))
    else if x ∈ R.children (.inl a) then
      let S := B'.filter fun y ↦ R.beta x ≤ y
      if hS : S.Nonempty then .inr ⟨S.min' hS, (Finset.mem_filter.mp (Finset.min'_mem S hS)).1⟩
      else .inl (.inl a)
    else .inl (R.parent x)
  | .inr ⟨m, _⟩ =>
    let S := B'.filter fun y ↦ y < m
    if hS : S.Nonempty then .inr ⟨S.max' hS, (Finset.mem_filter.mp (Finset.max'_mem S hS)).1⟩
    else .inl (R.parent (.inl a))

/-- Parent map on `LabVert n ⊕ (Fin R.unl ⊕ {m // m ∈ B ∩ R.improperBetaSet a})` for
$\varphi_{a, B}$. -/
noncomputable def rawPhiAtParent {n : ℕ} (R : RawGregTree n) (a : LabVert n) (B : Finset ℕ) :
    (LabVert n ⊕ (Fin R.unl ⊕ {m : ℕ // m ∈ B ∩ R.improperBetaSet a})) →
      (LabVert n ⊕ (Fin R.unl ⊕ {m : ℕ // m ∈ B ∩ R.improperBetaSet a})) :=
  let e := Equiv.sumAssoc (LabVert n) (Fin R.unl) {m : ℕ // m ∈ B ∩ R.improperBetaSet a}
  fun v ↦ e (rawPhiAtParentAux R a B (e.symm v))

theorem rawPhiAtParent_def {n : ℕ} (R : RawGregTree n) (a : LabVert n) (B : Finset ℕ) :
    rawPhiAtParent R a B =
      let e := Equiv.sumAssoc (LabVert n) (Fin R.unl) {m : ℕ // m ∈ B ∩ R.improperBetaSet a}
      fun v ↦ e (rawPhiAtParentAux R a B (e.symm v)) := by rfl

theorem rawPhiAtParent_apply {n : ℕ} (R : RawGregTree n) (a : LabVert n) (B : Finset ℕ)
    (v : LabVert n ⊕ (Fin R.unl ⊕ {m : ℕ // m ∈ B ∩ R.improperBetaSet a})) :
    rawPhiAtParent R a B v =
      (Equiv.sumAssoc (LabVert n) (Fin R.unl) {m : ℕ // m ∈ B ∩ R.improperBetaSet a})
        (rawPhiAtParentAux R a B
          ((Equiv.sumAssoc (LabVert n) (Fin R.unl)
            {m : ℕ // m ∈ B ∩ R.improperBetaSet a}).symm v)) := by rfl

theorem rawPhiAtParentAux_inl_self_pos {n : ℕ} (R : RawGregTree n) (a : LabVert n)
    (B : Finset ℕ) (hB : (B ∩ R.improperBetaSet a).Nonempty) :
    rawPhiAtParentAux R a B (.inl (.inl a)) =
      .inr ⟨(B ∩ R.improperBetaSet a).max' hB, Finset.max'_mem _ hB⟩ := by
  classical dsimp only [rawPhiAtParentAux]; rw [ite_eq_left rfl, dite_eq_left hB]

theorem rawPhiAtParentAux_inl_self_neg {n : ℕ} (R : RawGregTree n) (a : LabVert n)
    (B : Finset ℕ) (hB : ¬ (B ∩ R.improperBetaSet a).Nonempty) :
    rawPhiAtParentAux R a B (.inl (.inl a)) = .inl (R.parent (.inl a)) := by
  classical dsimp only [rawPhiAtParentAux]; rw [ite_eq_left rfl, dite_eq_right hB]

theorem rawPhiAtParentAux_inl_child_pos {n : ℕ} (R : RawGregTree n) (a : LabVert n)
    (B : Finset ℕ) {x : GregVert n R.unl} (hx : x ∈ R.children (.inl a))
    (hS : ((B ∩ R.improperBetaSet a).filter fun y ↦ R.beta x ≤ y).Nonempty) :
    rawPhiAtParentAux R a B (.inl x) =
      .inr ⟨((B ∩ R.improperBetaSet a).filter fun y ↦ R.beta x ≤ y).min' hS,
        (Finset.mem_filter.mp (Finset.min'_mem _ hS)).1⟩ := by
  classical
  have hne : x ≠ .inl a := ((R.mem_children_iff).mp hx).ne.symm
  dsimp only [rawPhiAtParentAux]; rw [ite_eq_right hne, ite_eq_left hx, dite_eq_left hS]

theorem rawPhiAtParentAux_inl_child_neg {n : ℕ} (R : RawGregTree n) (a : LabVert n)
    (B : Finset ℕ) {x : GregVert n R.unl} (hx : x ∈ R.children (.inl a))
    (hS : ¬ ((B ∩ R.improperBetaSet a).filter fun y ↦ R.beta x ≤ y).Nonempty) :
    rawPhiAtParentAux R a B (.inl x) = .inl (.inl a) := by
  classical
  have hne : x ≠ .inl a := ((R.mem_children_iff).mp hx).ne.symm
  dsimp only [rawPhiAtParentAux]; rw [ite_eq_right hne, ite_eq_left hx, dite_eq_right hS]

theorem rawPhiAtParentAux_inl_other {n : ℕ} (R : RawGregTree n) (a : LabVert n)
    (B : Finset ℕ) {x : GregVert n R.unl} (hne : x ≠ .inl a) (hnch : x ∉ R.children (.inl a)) :
    rawPhiAtParentAux R a B (.inl x) = .inl (R.parent x) := by
  classical dsimp only [rawPhiAtParentAux]; rw [ite_eq_right hne, ite_eq_right hnch]

theorem rawPhiAtParentAux_inr_pos {n : ℕ} (R : RawGregTree n) (a : LabVert n)
    (B : Finset ℕ) {m : ℕ} (hm : m ∈ B ∩ R.improperBetaSet a)
    (hS : ((B ∩ R.improperBetaSet a).filter fun y ↦ y < m).Nonempty) :
    rawPhiAtParentAux R a B (.inr ⟨m, hm⟩) =
      .inr ⟨((B ∩ R.improperBetaSet a).filter fun y ↦ y < m).max' hS,
        (Finset.mem_filter.mp (Finset.max'_mem _ hS)).1⟩ := by
  classical dsimp only [rawPhiAtParentAux]; rw [dite_eq_left hS]

theorem rawPhiAtParentAux_inr_neg {n : ℕ} (R : RawGregTree n) (a : LabVert n)
    (B : Finset ℕ) {m : ℕ} (hm : m ∈ B ∩ R.improperBetaSet a)
    (hS : ¬ ((B ∩ R.improperBetaSet a).filter fun y ↦ y < m).Nonempty) :
    rawPhiAtParentAux R a B (.inr ⟨m, hm⟩) = .inl (R.parent (.inl a)) := by
  classical dsimp only [rawPhiAtParentAux]; rw [dite_eq_right hS]

theorem rawPhiAtParentAux_root {n : ℕ} (R : RawGregTree n) (a : LabVert n) (B : Finset ℕ) :
    rawPhiAtParentAux R a B (.inl (.inl (rootVert R.one_le))) =
      .inl (.inl (rootVert R.one_le)) := by
  have hr : (.inl (rootVert R.one_le) : GregVert n R.unl) = R.root := rfl
  have hnch : R.root ∉ R.children (.inl a) := fun h ↦ ((R.mem_children_iff).mp h).ne_root rfl
  by_cases h1 : R.root = .inl a
  · have ha1 : a.1 = 1 := by
      rw [R.root_eq_inl] at h1; exact (congrArg Subtype.val (Sum.inl.inj h1)).symm
    have hB : ¬ (B ∩ R.improperBetaSet a).Nonempty := fun ⟨_, hm⟩ ↦ by
      have := R.bounds_of_mem_improperBetaSet (Finset.mem_inter.mp hm).2; omega
    rw [hr, h1, rawPhiAtParentAux_inl_self_neg R a B hB, ← h1, R.parent_root]
  · rw [hr, rawPhiAtParentAux_inl_other R a B h1 hnch, R.parent_root]

theorem rawPhiAtParent_root {n : ℕ} (R : RawGregTree n) (a : LabVert n) (B : Finset ℕ) :
    rawPhiAtParent R a B (.inl (rootVert R.one_le)) = .inl (rootVert R.one_le) := by
  dsimp only [rawPhiAtParent]
  have h1 : (Equiv.sumAssoc (LabVert n) (Fin R.unl)
      {m : ℕ // m ∈ B ∩ R.improperBetaSet a}).symm
      (.inl (rootVert R.one_le)) = .inl (.inl (rootVert R.one_le)) := rfl
  rw [h1, rawPhiAtParentAux_root]; rfl

private noncomputable def rawPhiAtProj {n : ℕ} (R : RawGregTree n) (a : LabVert n) (B : Finset ℕ) :
    GregVert n R.unl ⊕ {m : ℕ // m ∈ B ∩ R.improperBetaSet a} → GregVert n R.unl
  | .inl x => x
  | .inr _ => .inl a

private theorem rawPhiAtParentAux_proj_step {n : ℕ} (R : RawGregTree n) (a : LabVert n)
    (B : Finset ℕ) (v : GregVert n R.unl ⊕ {m : ℕ // m ∈ B ∩ R.improperBetaSet a}) :
    rawPhiAtProj R a B (rawPhiAtParentAux R a B v) = rawPhiAtProj R a B v ∨
      rawPhiAtProj R a B (rawPhiAtParentAux R a B v) =
        R.isTree.treeParent R.root (rawPhiAtProj R a B v) := by
  classical
  rcases v with x | ⟨m, hm⟩
  · by_cases hxa : x = .inl a
    · subst hxa; by_cases hB : (B ∩ R.improperBetaSet a).Nonempty
      · rw [rawPhiAtParentAux_inl_self_pos R a B hB]; exact Or.inl rfl
      · rw [rawPhiAtParentAux_inl_self_neg R a B hB]; exact Or.inr rfl
    · by_cases hxch : x ∈ R.children (.inl a)
      · have hp := R.isTree.isAncestor_treeParent_of_isChild ((R.mem_children_iff).mp hxch)
        by_cases hS : ((B ∩ R.improperBetaSet a).filter fun y ↦ R.beta x ≤ y).Nonempty
        · rw [rawPhiAtParentAux_inl_child_pos R a B hxch hS]; exact Or.inr hp.symm
        · rw [rawPhiAtParentAux_inl_child_neg R a B hxch hS]; exact Or.inr hp.symm
      · rw [rawPhiAtParentAux_inl_other R a B hxa hxch]; exact Or.inr rfl
  · by_cases hS : ((B ∩ R.improperBetaSet a).filter fun y ↦ y < m).Nonempty
    · rw [rawPhiAtParentAux_inr_pos R a B hm hS]; exact Or.inl rfl
    · rw [rawPhiAtParentAux_inr_neg R a B hm hS]; exact Or.inr rfl

private theorem rawPhiAtParentAux_reach {n : ℕ} (R : RawGregTree n) (a : LabVert n) (B : Finset ℕ) :
    ∀ v, ∃ k, (rawPhiAtParentAux R a B)^[k] v = .inl (.inl (rootVert R.one_le)) := by
  classical
  let maxM := (B ∩ R.improperBetaSet a).sup id
  have hle_max : ∀ m ∈ B ∩ R.improperBetaSet a, m ≤ maxM := fun _ hm ↦ Finset.le_sup (f := id) hm
  let rk : GregVert n R.unl ⊕ {m : ℕ // m ∈ B ∩ R.improperBetaSet a} → ℕ
    | .inl x => R.graph.vertexLength R.root x * (maxM + 2) + if x = .inl a then maxM + 1 else 0
    | .inr ⟨m, _⟩ => R.graph.vertexLength R.root (.inl a) * (maxM + 2) + m
  have hlen_pa : ∀ (hB : (B ∩ R.improperBetaSet a).Nonempty),
      R.graph.vertexLength R.root (R.parent (.inl a)) + 1 =
        R.graph.vertexLength R.root (.inl a) := fun ⟨_, hm⟩ ↦ by
    have har : (.inl a : GregVert n R.unl) ≠ R.root := fun h ↦ by
      have h1 : a.1 = 1 := by rw [R.root_eq_inl] at h; exact congrArg Subtype.val (Sum.inl.inj h)
      have := R.bounds_of_mem_improperBetaSet (Finset.mem_inter.mp hm).2; omega
    simpa [R.parent_def] using R.isTree.vertexLength_treeParent_add_one har
  have hmul : ∀ u v : GregVert n R.unl,
      R.graph.vertexLength R.root u + 1 = R.graph.vertexLength R.root v →
      R.graph.vertexLength R.root u * (maxM + 2) + (maxM + 1) <
        R.graph.vertexLength R.root v * (maxM + 2) := fun u v h ↦ by
    rw [← h, Nat.add_mul, Nat.one_mul]; omega
  refine PhiTree.exists_iterate_eq_of_rank rk fun v hv ↦ ?_
  rcases v with x | ⟨m, hm⟩
  · have hxr : x ≠ R.root := fun h ↦ hv (congrArg Sum.inl h)
    have hlen := R.isTree.vertexLength_treeParent_add_one hxr; rw [← R.parent_def] at hlen
    by_cases hxa : x = .inl a
    · subst hxa; by_cases hB : (B ∩ R.improperBetaSet a).Nonempty
      · rw [rawPhiAtParentAux_inl_self_pos R a B hB]
        have hle := hle_max _ (Finset.max'_mem _ hB)
        dsimp only [rk]; rw [ite_eq_left rfl]; omega
      · rw [rawPhiAtParentAux_inl_self_neg R a B hB]
        have h1 := hmul _ _ hlen; dsimp only [rk]; rw [ite_eq_left rfl]; split_ifs <;> omega
    · by_cases hxch : x ∈ R.children (.inl a)
      · have hlen_a :
            R.graph.vertexLength R.root (.inl a) + 1 = R.graph.vertexLength R.root x :=
          (R.isTree.isAncestor_treeParent_of_isChild ((R.mem_children_iff).mp hxch)) ▸ hlen
        by_cases hS : ((B ∩ R.improperBetaSet a).filter fun y ↦ R.beta x ≤ y).Nonempty
        · rw [rawPhiAtParentAux_inl_child_pos R a B hxch hS]
          have hle := hle_max _ (Finset.mem_filter.mp (Finset.min'_mem _ hS)).1
          have hm1 := hmul _ _ hlen_a; dsimp only [rk]; rw [ite_eq_right hxa]; omega
        · rw [rawPhiAtParentAux_inl_child_neg R a B hxch hS]
          have hm1 := hmul _ _ hlen_a
          dsimp only [rk]; rw [ite_eq_right hxa, ite_eq_left rfl]; omega
      · rw [rawPhiAtParentAux_inl_other R a B hxa hxch]
        have hm1 := hmul _ _ hlen; dsimp only [rk]; rw [ite_eq_right hxa]; split_ifs <;> omega
  · by_cases hS : ((B ∩ R.improperBetaSet a).filter fun y ↦ y < m).Nonempty
    · rw [rawPhiAtParentAux_inr_pos R a B hm hS]
      have hlt := (Finset.mem_filter.mp (Finset.max'_mem _ hS)).2
      dsimp only [rk]; omega
    · rw [rawPhiAtParentAux_inr_neg R a B hm hS]
      have hm1 := hmul _ _ (hlen_pa ⟨m, hm⟩)
      have h1 := (R.bounds_of_mem_improperBetaSet (Finset.mem_inter.mp hm).2).1
      dsimp only [rk]; split_ifs <;> omega

theorem rawPhiAtParent_reach {n : ℕ} (R : RawGregTree n) (a : LabVert n) (B : Finset ℕ) :
    ∀ v, ∃ k, (rawPhiAtParent R a B)^[k] v = .inl (rootVert R.one_le) := by
  let e := Equiv.sumAssoc (LabVert n) (Fin R.unl) {m : ℕ // m ∈ B ∩ R.improperBetaSet a}
  have hiter :
      ∀ k x, (rawPhiAtParent R a B)^[k] (e x) = e ((rawPhiAtParentAux R a B)^[k] x) :=
    fun k ↦ by
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro x; rw [Function.iterate_succ_apply', ih]; dsimp only [rawPhiAtParent]
        rw [e.symm_apply_apply, ← Function.iterate_succ_apply' (rawPhiAtParentAux R a B)]
  intro v; obtain ⟨k, hk⟩ := rawPhiAtParentAux_reach R a B (e.symm v)
  refine ⟨k, ?_⟩
  have hv := hiter k (e.symm v); rw [e.apply_symm_apply, hk] at hv; exact hv

private theorem rawPhiAtParentAux_deg {n : ℕ} (R : RawGregTree n) (a : LabVert n) (B : Finset ℕ) :
    ∀ w : Fin R.unl ⊕ {m : ℕ // m ∈ B ∩ R.improperBetaSet a},
      ∃ c₁ c₂ : GregVert n R.unl ⊕ {m : ℕ // m ∈ B ∩ R.improperBetaSet a},
        c₁ ≠ c₂ ∧ c₁ ≠ .inl (.inl (rootVert R.one_le)) ∧ c₂ ≠ .inl (.inl (rootVert R.one_le)) ∧
          rawPhiAtParentAux R a B c₁ = Sum.elim (fun k ↦ .inl (.inr k)) .inr w ∧
          rawPhiAtParentAux R a B c₂ = Sum.elim (fun k ↦ .inl (.inr k)) .inr w := by
  classical let B' := B ∩ R.improperBetaSet a; rintro (k | ⟨m, hmB⟩)
  · have hlt : 1 < (R.children (.inr k)).card :=
      Nat.lt_of_lt_of_le Nat.one_lt_two (R.two_le_card_children_inr k)
    obtain ⟨c₁, hc₁, c₂, hc₂, hc₁₂⟩ := Finset.one_lt_card.mp hlt
    let liftChild (c : GregVert n R.unl) : GregVert n R.unl ⊕ {m : ℕ // m ∈ B'} :=
      if c = .inl a then
        if hB : B'.Nonempty then .inr ⟨B'.min' hB, Finset.min'_mem B' hB⟩ else .inl (.inl a)
      else .inl c
    have hpar : ∀ c ∈ R.children (.inr k),
        liftChild c ≠ .inl R.root ∧
          rawPhiAtParentAux R a B (liftChild c) = .inl (.inr k) := by
      intro c hc; have hch := (R.mem_children_iff).mp hc
      have hc_par : R.parent c = .inr k := R.isTree.isAncestor_treeParent_of_isChild hch
      by_cases hca : c = .inl a
      · subst hca; by_cases hB : B'.Nonempty
        · have hl : liftChild (.inl a) = .inr ⟨B'.min' hB, Finset.min'_mem B' hB⟩ := by
            dsimp only [liftChild]; rw [ite_eq_left rfl, dite_eq_left hB]
          have hS : ¬ (B'.filter fun y ↦ y < B'.min' hB).Nonempty := fun ⟨y, hy⟩ ↦ by
            have := Finset.min'_le B' y (Finset.mem_filter.mp hy).1
            have := (Finset.mem_filter.mp hy).2; omega
          exact ⟨by rw [hl]; simp,
            by rw [hl, rawPhiAtParentAux_inr_neg R a B (Finset.min'_mem B' hB) hS, hc_par]⟩
        · have hl : liftChild (.inl a) = .inl (.inl a) := by
            dsimp only [liftChild]; rw [ite_eq_left rfl, dite_eq_right hB]
          exact ⟨by rw [hl]; exact fun h ↦ hch.ne_root (Sum.inl.inj h),
            by rw [hl, rawPhiAtParentAux_inl_self_neg R a B hB, hc_par]⟩
      · have hl : liftChild c = .inl c := by dsimp only [liftChild]; rw [ite_eq_right hca]
        have hnch : c ∉ R.children (.inl a) := fun hc' ↦ by
          have hp1 : R.parent c = .inl a :=
            R.isTree.isAncestor_treeParent_of_isChild ((R.mem_children_iff).mp hc')
          rw [hc_par] at hp1; cases hp1
        exact ⟨by rw [hl]; exact fun h ↦ hch.ne_root (Sum.inl.inj h),
          by rw [hl, rawPhiAtParentAux_inl_other R a B hca hnch, hc_par]⟩
    have hinj : liftChild c₁ ≠ liftChild c₂ := fun heq ↦ hc₁₂ (by
      dsimp only [liftChild] at heq
      by_cases h1 : c₁ = .inl a <;> by_cases h2 : c₂ = .inl a
      · exact h1.trans h2.symm
      · rw [ite_eq_left h1, ite_eq_right h2] at heq
        by_cases hB : B'.Nonempty
        · rw [dite_eq_left hB] at heq; cases heq
        · rw [dite_eq_right hB] at heq; exact h1.trans (Sum.inl.inj heq)
      · rw [ite_eq_right h1, ite_eq_left h2] at heq
        by_cases hB : B'.Nonempty
        · rw [dite_eq_left hB] at heq; cases heq
        · rw [dite_eq_right hB] at heq; exact (Sum.inl.inj heq).trans h2.symm
      · rw [ite_eq_right h1, ite_eq_right h2] at heq; exact Sum.inl.inj heq)
    exact ⟨liftChild c₁, liftChild c₂, hinj, (hpar c₁ hc₁).1, (hpar c₂ hc₂).1,
      (hpar c₁ hc₁).2, (hpar c₂ hc₂).2⟩
  · have hm_imp := (Finset.mem_inter.mp hmB).2
    obtain ⟨c₀, hc₀_ch, _, hc₀_beta⟩ := (R.mem_improperBetaSet_iff).mp hm_imp
    have hc₀_ne_a : c₀ ≠ .inl a := fun h ↦ ((R.mem_children_iff).mp (h ▸ hc₀_ch)).ne rfl
    have hc₀_ne_root : c₀ ≠ R.root := ((R.mem_children_iff).mp hc₀_ch).ne_root
    have hpar_c₀ : rawPhiAtParentAux R a B (.inl c₀) = .inr ⟨m, hmB⟩ := by
      have hS_ne : (B'.filter fun x ↦ R.beta c₀ ≤ x).Nonempty :=
        ⟨m, Finset.mem_filter.mpr ⟨hmB, hc₀_beta.le⟩⟩
      rw [rawPhiAtParentAux_inl_child_pos R a B hc₀_ch hS_ne]; congr 1; apply Subtype.ext
      exact le_antisymm (Finset.min'_le _ m (Finset.mem_filter.mpr ⟨hmB, hc₀_beta.le⟩))
        (Finset.le_min' _ hS_ne m fun x hx ↦ hc₀_beta ▸ (Finset.mem_filter.mp hx).2)
    by_cases hgt : (B'.filter fun y ↦ m < y).Nonempty
    · let y := (B'.filter fun y ↦ m < y).min' hgt
      have hy_mem := Finset.mem_filter.mp (Finset.min'_mem _ hgt)
      have hpar_y : rawPhiAtParentAux R a B (.inr ⟨y, hy_mem.1⟩) = .inr ⟨m, hmB⟩ := by
        have hSy_ne : (B'.filter fun z ↦ z < y).Nonempty :=
          ⟨m, Finset.mem_filter.mpr ⟨hmB, hy_mem.2⟩⟩
        rw [rawPhiAtParentAux_inr_pos R a B hy_mem.1 hSy_ne]; congr 1; apply Subtype.ext
        refine le_antisymm ?_ (Finset.le_max' _ m (Finset.mem_filter.mpr ⟨hmB, hy_mem.2⟩))
        by_contra hlt
        have hmem := Finset.mem_filter.mp (Finset.max'_mem _ hSy_ne)
        have hle := Finset.min'_le (B'.filter fun z ↦ m < z) _
          (Finset.mem_filter.mpr ⟨hmem.1, not_le.mp hlt⟩)
        change y ≤ (B'.filter fun z ↦ z < y).max' hSy_ne at hle; omega
      exact ⟨.inl c₀, .inr ⟨y, hy_mem.1⟩, by simp, fun h ↦ hc₀_ne_root (Sum.inl.inj h),
        by simp, hpar_c₀, hpar_y⟩
    · have hpar_a : rawPhiAtParentAux R a B (.inl (.inl a)) = .inr ⟨m, hmB⟩ := by
        have hB : B'.Nonempty := ⟨m, hmB⟩
        rw [rawPhiAtParentAux_inl_self_pos R a B hB]; congr 1; apply Subtype.ext
        refine le_antisymm ?_ (Finset.le_max' B' m hmB)
        by_contra hlt
        exact hgt ⟨B'.max' hB, Finset.mem_filter.mpr ⟨Finset.max'_mem B' hB, not_le.mp hlt⟩⟩
      have ha_ne_root : (.inl a : GregVert n R.unl) ≠ R.root := fun h ↦ by
        have h1 : a.1 = 1 := by
          rw [R.root_eq_inl] at h; exact congrArg Subtype.val (Sum.inl.inj h)
        have := R.bounds_of_mem_improperBetaSet hm_imp; omega
      exact ⟨.inl c₀, .inl (.inl a), fun h ↦ hc₀_ne_a (Sum.inl.inj h),
        fun h ↦ hc₀_ne_root (Sum.inl.inj h), fun h ↦ ha_ne_root (Sum.inl.inj h),
        hpar_c₀, hpar_a⟩

theorem rawPhiAtParent_deg {n : ℕ} (R : RawGregTree n) (a : LabVert n) (B : Finset ℕ) :
    ∀ w : Fin R.unl ⊕ {m : ℕ // m ∈ B ∩ R.improperBetaSet a},
      ∃ c₁ c₂ : LabVert n ⊕ (Fin R.unl ⊕ {m : ℕ // m ∈ B ∩ R.improperBetaSet a}),
        c₁ ≠ c₂ ∧ c₁ ≠ .inl (rootVert R.one_le) ∧ c₂ ≠ .inl (rootVert R.one_le) ∧
          rawPhiAtParent R a B c₁ = .inr w ∧ rawPhiAtParent R a B c₂ = .inr w := fun w ↦ by
  let e := Equiv.sumAssoc (LabVert n) (Fin R.unl) {m : ℕ // m ∈ B ∩ R.improperBetaSet a}
  obtain ⟨c₁, c₂, h12, h1r, h2r, hp1, hp2⟩ := rawPhiAtParentAux_deg R a B w
  refine ⟨e c₁, e c₂, fun h ↦ h12 (e.injective h), fun h ↦ h1r (e.injective h),
    fun h ↦ h2r (e.injective h), ?_, ?_⟩
  · dsimp only [rawPhiAtParent]; rw [e.symm_apply_apply, hp1]; cases w <;> rfl
  · dsimp only [rawPhiAtParent]; rw [e.symm_apply_apply, hp2]; cases w <;> rfl

/-- Raw Greg tree obtained by applying $\varphi_{a, B}$ to `R : RawGregTree n`. -/
noncomputable def rawPhiAt {n : ℕ} (a : LabVert n) (B : Finset ℕ) (R : RawGregTree n) :
    RawGregTree n :=
  PhiTree.mkRaw R.one_le (Fin R.unl ⊕ {m : ℕ // m ∈ B ∩ R.improperBetaSet a})
    (rawPhiAtParent R a B) (rawPhiAtParent_root R a B)
    (rawPhiAtParent_reach R a B) (rawPhiAtParent_deg R a B)

theorem rawPhiAt_def {n : ℕ} (a : LabVert n) (B : Finset ℕ) (R : RawGregTree n) :
    rawPhiAt a B R =
      PhiTree.mkRaw R.one_le (Fin R.unl ⊕ {m : ℕ // m ∈ B ∩ R.improperBetaSet a})
        (rawPhiAtParent R a B) (rawPhiAtParent_root R a B)
        (rawPhiAtParent_reach R a B) (rawPhiAtParent_deg R a B) := by rfl

theorem rawPhiAt_unl {n : ℕ} (a : LabVert n) (B : Finset ℕ) (R : RawGregTree n) :
    (rawPhiAt a B R).unl = R.unl + (B ∩ R.improperBetaSet a).card := by
  classical
  dsimp only [rawPhiAt]
  rw [PhiTree.mkRaw_unl, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]

/-- Vertex bijection between `GregVert n R.unl ⊕ {m // m ∈ B ∩ R.improperBetaSet a}` and
`GregVert n (rawPhiAt a B R).unl`. -/
noncomputable def rawPhiAtEquiv {n : ℕ} (R : RawGregTree n) (a : LabVert n) (B : Finset ℕ) :
    (GregVert n R.unl ⊕ {m : ℕ // m ∈ B ∩ R.improperBetaSet a}) ≃
      GregVert n (rawPhiAt a B R).unl :=
  (Equiv.sumAssoc (LabVert n) (Fin R.unl) _).trans (PhiTree.mkRawEquiv R.one_le _ _ _ _ _)

@[simp]
theorem rawPhiAtEquiv_inl_inl {n : ℕ} (R : RawGregTree n) (a : LabVert n) (B : Finset ℕ)
    (i : LabVert n) : rawPhiAtEquiv R a B (.inl (.inl i)) = .inl i := by
  dsimp only [rawPhiAtEquiv, Equiv.trans_apply]
  exact PhiTree.mkRawEquiv_inl ..

@[simp]
theorem rawPhiAtEquiv_symm_inl {n : ℕ} (R : RawGregTree n) (a : LabVert n) (B : Finset ℕ)
    (i : LabVert n) : (rawPhiAtEquiv R a B).symm (.inl i) = .inl (.inl i) :=
  (Equiv.symm_apply_eq _).mpr (rawPhiAtEquiv_inl_inl R a B i).symm

theorem rawPhiAtEquiv_inl_inr {n : ℕ} (R : RawGregTree n) (a : LabVert n) (B : Finset ℕ)
    (k : Fin R.unl) :
    ∃ k' : Fin (rawPhiAt a B R).unl, rawPhiAtEquiv R a B (.inl (.inr k)) = .inr k' := by
  cases h : rawPhiAtEquiv R a B (.inl (.inr k)) with
  | inl i =>
    have h1 := congrArg (rawPhiAtEquiv R a B).symm h
    rw [Equiv.symm_apply_apply, rawPhiAtEquiv_symm_inl] at h1
    cases h1
  | inr k' => exact ⟨k', rfl⟩

theorem rawPhiAtEquiv_inr {n : ℕ} (R : RawGregTree n) (a : LabVert n) (B : Finset ℕ)
    (m : {m : ℕ // m ∈ B ∩ R.improperBetaSet a}) :
    ∃ k' : Fin (rawPhiAt a B R).unl, rawPhiAtEquiv R a B (.inr m) = .inr k' := by
  cases h : rawPhiAtEquiv R a B (.inr m) with
  | inl i =>
    have h1 := congrArg (rawPhiAtEquiv R a B).symm h
    rw [Equiv.symm_apply_apply, rawPhiAtEquiv_symm_inl] at h1
    cases h1
  | inr k' => exact ⟨k', rfl⟩

theorem rawPhiAt_parent_apply {n : ℕ} (R : RawGregTree n) (a : LabVert n) (B : Finset ℕ)
    (v : GregVert n R.unl ⊕ {m : ℕ // m ∈ B ∩ R.improperBetaSet a}) :
    (rawPhiAt a B R).parent (rawPhiAtEquiv R a B v) =
      rawPhiAtEquiv R a B (rawPhiAtParentAux R a B v) := by
  dsimp only [rawPhiAtEquiv, rawPhiAt, Equiv.trans_apply]
  refine (PhiTree.mkRaw_parent_apply R.one_le _ (rawPhiAtParent R a B)
    (rawPhiAtParent_root R a B) (rawPhiAtParent_reach R a B)
    (rawPhiAtParent_deg R a B) _).trans ?_
  dsimp only [rawPhiAtParent]; rw [Equiv.symm_apply_apply]; rfl

theorem rawPhiAt_mem_children_iff {n : ℕ} (R : RawGregTree n) (a : LabVert n) (B : Finset ℕ)
    (x v : GregVert n R.unl ⊕ {m : ℕ // m ∈ B ∩ R.improperBetaSet a}) :
    rawPhiAtEquiv R a B v ∈ (rawPhiAt a B R).children (rawPhiAtEquiv R a B x) ↔
      v ≠ .inl (.inl (rootVert R.one_le)) ∧ rawPhiAtParentAux R a B v = x := by
  let e := Equiv.sumAssoc (LabVert n) (Fin R.unl) {m : ℕ // m ∈ B ∩ R.improperBetaSet a}
  have h1 := PhiTree.mkRaw_mem_children_iff R.one_le
    (Fin R.unl ⊕ {m : ℕ // m ∈ B ∩ R.improperBetaSet a}) (rawPhiAtParent R a B)
    (rawPhiAtParent_root R a B) (rawPhiAtParent_reach R a B)
    (rawPhiAtParent_deg R a B) (e x) (e v)
  dsimp only [rawPhiAtEquiv, rawPhiAt, Equiv.trans_apply]
  refine h1.trans ?_
  have hr : e (.inl (.inl (rootVert R.one_le))) = .inl (rootVert R.one_le) := rfl
  refine and_congr
    ⟨fun h h0 ↦ h (by rw [h0, hr]), fun h h0 ↦ h (e.injective (h0.trans hr.symm))⟩ ?_
  dsimp only [rawPhiAtParent]; rw [e.symm_apply_apply, e.injective.eq_iff]

private theorem rawPhiAtParentAux_congr {n : ℕ} {R₁ R₂ : RawGregTree n} {a : LabVert n}
    {B₁ B₂ : Finset ℕ} (eG : R₁.graph ≃g R₂.graph)
    (heG : ∀ i : LabVert n, eG (.inl i) = .inl i)
    (hB_eq : B₁ ∩ R₁.improperBetaSet a = B₂ ∩ R₂.improperBetaSet a) :
    let eqB : {m : ℕ // m ∈ B₁ ∩ R₁.improperBetaSet a} ≃
        {m : ℕ // m ∈ B₂ ∩ R₂.improperBetaSet a} :=
      Equiv.subtypeEquivRight fun m ↦ by rw [hB_eq]
    ∀ v, rawPhiAtParentAux R₂ a B₂ (Equiv.sumCongr eG.toEquiv eqB v) =
      Equiv.sumCongr eG.toEquiv eqB (rawPhiAtParentAux R₁ a B₁ v) := by
  classical
  intro eqB v
  rcases v with x | ⟨m, hm⟩
  · change rawPhiAtParentAux R₂ a B₂ (.inl (eG x)) = Equiv.sumCongr eG.toEquiv eqB _
    by_cases hxa : x = .inl a
    · subst hxa; rw [heG a]
      by_cases h1 : (B₁ ∩ R₁.improperBetaSet a).Nonempty
      · have h2 : (B₂ ∩ R₂.improperBetaSet a).Nonempty := hB_eq ▸ h1
        rw [rawPhiAtParentAux_inl_self_pos R₂ a B₂ h2,
          rawPhiAtParentAux_inl_self_pos R₁ a B₁ h1]
        simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq]; apply Subtype.ext
        exact max'_congr hB_eq.symm h2 h1
      · have h2 : ¬ (B₂ ∩ R₂.improperBetaSet a).Nonempty := hB_eq ▸ h1
        rw [rawPhiAtParentAux_inl_self_neg R₂ a B₂ h2,
          rawPhiAtParentAux_inl_self_neg R₁ a B₁ h1]
        simp only [Equiv.sumCongr_apply, Sum.map_inl, RelIso.coe_fn_toEquiv, Sum.inl.injEq]
        rw [← heG a]; exact RawGregTree.iso_parent_eq eG heG (.inl a)
    · have heGx : eG x ≠ .inl a := fun h ↦ hxa (eG.injective (h.trans (heG a).symm))
      have hch_iff : eG x ∈ R₂.children (.inl a) ↔ x ∈ R₁.children (.inl a) := by
        rw [← heG a, RawGregTree.iso_children_eq eG heG (.inl a), Finset.mem_map]
        exact ⟨fun ⟨y, hy, hyEq⟩ ↦ eG.injective hyEq ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
      by_cases hxch : x ∈ R₁.children (.inl a)
      · have hbeta : R₂.beta (eG x) = R₁.beta x := RawGregTree.iso_beta_eq eG heG x
        by_cases h1 : ((B₁ ∩ R₁.improperBetaSet a).filter fun y ↦ R₁.beta x ≤ y).Nonempty
        · have h2 :
              ((B₂ ∩ R₂.improperBetaSet a).filter fun y ↦ R₂.beta (eG x) ≤ y).Nonempty := by
            simpa [hB_eq, hbeta] using h1
          rw [rawPhiAtParentAux_inl_child_pos R₂ a B₂ (hch_iff.mpr hxch) h2,
            rawPhiAtParentAux_inl_child_pos R₁ a B₁ hxch h1]
          simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq]; apply Subtype.ext
          have hset : ((B₂ ∩ R₂.improperBetaSet a).filter fun y ↦ R₂.beta (eG x) ≤ y) =
              ((B₁ ∩ R₁.improperBetaSet a).filter fun y ↦ R₁.beta x ≤ y) := by
            simp only [hB_eq, hbeta]
          exact min'_congr hset h2 h1
        · have h2 :
              ¬ ((B₂ ∩ R₂.improperBetaSet a).filter fun y ↦ R₂.beta (eG x) ≤ y).Nonempty := by
            simpa [hB_eq, hbeta] using h1
          rw [rawPhiAtParentAux_inl_child_neg R₂ a B₂ (hch_iff.mpr hxch) h2,
            rawPhiAtParentAux_inl_child_neg R₁ a B₁ hxch h1]
          simp only [Equiv.sumCongr_apply, Sum.map_inl, RelIso.coe_fn_toEquiv, heG a]
      · rw [rawPhiAtParentAux_inl_other R₂ a B₂ heGx (mt hch_iff.mp hxch),
          rawPhiAtParentAux_inl_other R₁ a B₁ hxa hxch]
        simp only [Equiv.sumCongr_apply, Sum.map_inl, RelIso.coe_fn_toEquiv, Sum.inl.injEq]
        exact RawGregTree.iso_parent_eq eG heG x
  · have hm2 : m ∈ B₂ ∩ R₂.improperBetaSet a := by simpa [hB_eq] using hm
    change rawPhiAtParentAux R₂ a B₂ (.inr ⟨m, hm2⟩) =
      Equiv.sumCongr eG.toEquiv eqB (rawPhiAtParentAux R₁ a B₁ (.inr ⟨m, hm⟩))
    by_cases h1 : ((B₁ ∩ R₁.improperBetaSet a).filter fun y ↦ y < m).Nonempty
    · have h2 : ((B₂ ∩ R₂.improperBetaSet a).filter fun y ↦ y < m).Nonempty := hB_eq ▸ h1
      rw [rawPhiAtParentAux_inr_pos R₂ a B₂ hm2 h2, rawPhiAtParentAux_inr_pos R₁ a B₁ hm h1]
      simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq]; apply Subtype.ext
      have hset : ((B₂ ∩ R₂.improperBetaSet a).filter fun y ↦ y < m) =
          ((B₁ ∩ R₁.improperBetaSet a).filter fun y ↦ y < m) := by simp only [hB_eq]
      exact max'_congr hset h2 h1
    · have h2 : ¬ ((B₂ ∩ R₂.improperBetaSet a).filter fun y ↦ y < m).Nonempty := hB_eq ▸ h1
      rw [rawPhiAtParentAux_inr_neg R₂ a B₂ hm2 h2, rawPhiAtParentAux_inr_neg R₁ a B₁ hm h1]
      simp only [Equiv.sumCongr_apply, Sum.map_inl, RelIso.coe_fn_toEquiv, Sum.inl.injEq]
      rw [← heG a]; exact RawGregTree.iso_parent_eq eG heG (.inl a)

theorem rawPhiAt_iso_of_iso {n : ℕ} {a : LabVert n} {B : Finset ℕ}
    {R₁ R₂ : RawGregTree n} (h : R₁.Iso R₂) :
    (rawPhiAt a B R₁).Iso (rawPhiAt a B R₂) := by
  have hB_eq : B ∩ R₁.improperBetaSet a = B ∩ R₂.improperBetaSet a := by
    rw [h.improperBetaSet_eq a]
  rw [RawGregTree.iso_iff] at h; obtain ⟨eG, heG⟩ := h
  let eqB : {m : ℕ // m ∈ B ∩ R₁.improperBetaSet a} ≃
      {m : ℕ // m ∈ B ∩ R₂.improperBetaSet a} := Equiv.subtypeEquivRight fun m ↦ by rw [hB_eq]
  let e₁ := Equiv.sumAssoc (LabVert n) (Fin R₁.unl) {m : ℕ // m ∈ B ∩ R₁.improperBetaSet a}
  let e₂ := Equiv.sumAssoc (LabVert n) (Fin R₂.unl) {m : ℕ // m ∈ B ∩ R₂.improperBetaSet a}
  let f : (LabVert n ⊕ (Fin R₁.unl ⊕ {m : ℕ // m ∈ B ∩ R₁.improperBetaSet a})) ≃
      (LabVert n ⊕ (Fin R₂.unl ⊕ {m : ℕ // m ∈ B ∩ R₂.improperBetaSet a})) :=
    e₁.symm.trans ((Equiv.sumCongr eG.toEquiv eqB).trans e₂)
  refine PhiTree.mkRaw_iso_of_equiv R₁.one_le R₂.one_le _ _
    (rawPhiAtParent R₁ a B) (rawPhiAtParent_root R₁ a B) (rawPhiAtParent_reach R₁ a B)
    (rawPhiAtParent_deg R₁ a B) (rawPhiAtParent R₂ a B) (rawPhiAtParent_root R₂ a B)
    (rawPhiAtParent_reach R₂ a B) (rawPhiAtParent_deg R₂ a B) f
    (fun i ↦ by
      change e₂ (.inl (eG (.inl i))) = .inl i
      rw [heG i]; rfl)
    fun v ↦ ?_
  dsimp only [f, e₁, e₂, rawPhiAtParent]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [rawPhiAtParentAux_congr eG heG hB_eq]

/-- Single-vertex operation $\varphi_{a, B}$ lifted to `GregTree n`. -/
noncomputable def phiAt {n : ℕ} (a : LabVert n) (B : Finset ℕ) (G : GregTree n) :
    GregTree n :=
  Quotient.lift (fun R : RawGregTree n ↦ GregTree.mk (rawPhiAt a B R))
    (fun _ _ h ↦ GregTree.mk_eq_mk_iff.mpr (rawPhiAt_iso_of_iso h)) G

theorem phiAt_def {n : ℕ} (a : LabVert n) (B : Finset ℕ) (G : GregTree n) :
    phiAt a B G =
      Quotient.lift (fun R : RawGregTree n ↦ GregTree.mk (rawPhiAt a B R))
        (fun _ _ h ↦ GregTree.mk_eq_mk_iff.mpr (rawPhiAt_iso_of_iso h)) G := by rfl

@[simp, grind =]
theorem phiAt_mk {n : ℕ} (a : LabVert n) (B : Finset ℕ) (R : RawGregTree n) :
    phiAt a B (GregTree.mk R) = GregTree.mk (rawPhiAt a B R) := by
  dsimp only [phiAt]; rw [GregTree.mk_def, Quotient.lift_mk]

theorem phiAt_unl {n : ℕ} (a : LabVert n) (B : Finset ℕ) (G : GregTree n) :
    (phiAt a B G).unl = G.unl + (B ∩ G.improperBetaSet a).card := by
  induction G using GregTree.ind with | h R =>
    rw [phiAt_mk, GregTree.unl_mk, GregTree.unl_mk, GregTree.improperBetaSet_mk, rawPhiAt_unl]

theorem phiAt_inter_improperBetaSet {n : ℕ} (a : LabVert n) (B : Finset ℕ) (G : GregTree n) :
    phiAt a (B ∩ G.improperBetaSet a) G = phiAt a B G := by
  induction G using GregTree.ind with | h R =>
    rw [phiAt_mk, phiAt_mk, GregTree.mk_eq_mk_iff, GregTree.improperBetaSet_mk]
    have hinter :
        (B ∩ R.improperBetaSet a) ∩ R.improperBetaSet a = B ∩ R.improperBetaSet a := by
      ext m; simp only [Finset.mem_inter]; tauto
    let e₁ := Equiv.sumAssoc (LabVert n) (Fin R.unl)
      {m : ℕ // m ∈ (B ∩ R.improperBetaSet a) ∩ R.improperBetaSet a}
    let e₂ := Equiv.sumAssoc (LabVert n) (Fin R.unl) {m : ℕ // m ∈ B ∩ R.improperBetaSet a}
    let eqB : {m : ℕ // m ∈ (B ∩ R.improperBetaSet a) ∩ R.improperBetaSet a} ≃
        {m : ℕ // m ∈ B ∩ R.improperBetaSet a} :=
      Equiv.subtypeEquivRight fun m ↦ by simp only [hinter]
    refine PhiTree.mkRaw_iso_of_equiv R.one_le R.one_le _ _
      (rawPhiAtParent R a (B ∩ R.improperBetaSet a)) (rawPhiAtParent_root R a _)
      (rawPhiAtParent_reach R a _) (rawPhiAtParent_deg R a _) (rawPhiAtParent R a B)
      (rawPhiAtParent_root R a B) (rawPhiAtParent_reach R a B) (rawPhiAtParent_deg R a B)
      (e₁.symm.trans ((Equiv.sumCongr (Equiv.refl _) eqB).trans e₂)) (fun _ ↦ rfl) fun v ↦ ?_
    dsimp only [e₁, e₂, rawPhiAtParent]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    have hcongr :=
      rawPhiAtParentAux_congr (SimpleGraph.Iso.refl (G := R.graph)) (fun _ ↦ rfl) hinter
    exact congrArg _ (hcongr _)

theorem phiAt_eq_self_of_disjoint {n : ℕ} {a : LabVert n} {B : Finset ℕ} {G : GregTree n}
    (hdisj : Disjoint B (G.improperBetaSet a)) : phiAt a B G = G := by
  induction G using GregTree.ind with | h R =>
    rw [GregTree.improperBetaSet_mk] at hdisj
    rw [phiAt_mk, GregTree.mk_eq_mk_iff]
    have hB_empty : B ∩ R.improperBetaSet a = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
    have hsub : IsEmpty {m : ℕ // m ∈ B ∩ R.improperBetaSet a} :=
      ⟨fun ⟨m, hm⟩ ↦ by rw [hB_empty] at hm; exact Finset.notMem_empty m hm⟩
    let e := Equiv.sumAssoc (LabVert n) (Fin R.unl) {m : ℕ // m ∈ B ∩ R.improperBetaSet a}
    let f : (LabVert n ⊕ (Fin R.unl ⊕ {m : ℕ // m ∈ B ∩ R.improperBetaSet a})) ≃
        GregVert n R.unl :=
      e.symm.trans (Equiv.sumEmpty (GregVert n R.unl) _)
    refine PhiTree.mkRaw_iso_rawGregTree R.one_le _ _ _ _ _ R f (fun _ ↦ rfl) fun v ↦ ?_
    classical
    dsimp only [f, rawPhiAtParent]
    simp only [Equiv.trans_apply]
    rw [e.symm_apply_apply]
    rcases e.symm v with x | ⟨m, hm⟩
    · have hB_ne : ¬ (B ∩ R.improperBetaSet a).Nonempty := by
        rw [hB_empty]; exact Finset.not_nonempty_empty
      by_cases hxa : x = .inl a
      · subst hxa; rw [rawPhiAtParentAux_inl_self_neg R a B hB_ne]; rfl
      · by_cases hxch : x ∈ R.children (.inl a)
        · have hS : ¬ ((B ∩ R.improperBetaSet a).filter fun y ↦ R.beta x ≤ y).Nonempty := by
            rintro ⟨y, hy⟩; exact hB_ne ⟨y, (Finset.mem_filter.mp hy).1⟩
          rw [rawPhiAtParentAux_inl_child_neg R a B hxch hS]
          exact R.isTree.isAncestor_treeParent_of_isChild ((R.mem_children_iff).mp hxch)
        · rw [rawPhiAtParentAux_inl_other R a B hxa hxch]; rfl
    · exact (hsub.false ⟨m, hm⟩).elim

@[simp]
theorem phiAt_empty {n : ℕ} (a : LabVert n) (G : GregTree n) : phiAt a ∅ G = G :=
  phiAt_eq_self_of_disjoint (Finset.disjoint_empty_left _)

private theorem rawPhiAtParentAux_desc_inl_iff {n : ℕ} (R : RawGregTree n) (a : LabVert n)
    (B : Finset ℕ) {x : GregVert n R.unl} (hx_cond : x ≠ .inl a ∨ B ∩ R.improperBetaSet a = ∅)
    (v : GregVert n R.unl) :
    (∃ k, (rawPhiAtParentAux R a B)^[k] (.inl v) = .inl x) ↔
      R.isTree.IsAncestor R.root x v := by
  classical
  let B' := B ∩ R.improperBetaSet a
  have hstep := rawPhiAtParentAux_proj_step R a B
  constructor
  · rintro ⟨k, hk⟩
    have hanc := PhiTree.isAncestor_proj_of_iterate R.isTree (rawPhiAtProj R a B) hstep k (.inl v)
    rw [hk] at hanc; exact hanc
  · intro hanc
    obtain ⟨k, hk⟩ := rawPhiAtParentAux_reach R a B (.inl v)
    obtain ⟨j, _, hj⟩ := PhiTree.exists_iterate_proj_eq_of_isAncestor R.isTree
      (rawPhiAtProj R a B) hstep k (.inl v) x (by rw [hk]; rfl) hanc
    cases h : (rawPhiAtParentAux R a B)^[j] (.inl v) with
    | inl y => exact ⟨j, by rw [h, show y = x by rw [h] at hj; exact hj]⟩
    | inr m =>
      have hxa : x = .inl a := by rw [h] at hj; exact hj.symm
      have hB0 : B' = ∅ := hx_cond.resolve_left (not_not.mpr hxa)
      exfalso; have hm' := m.2; change m.1 ∈ B' at hm'; rw [hB0] at hm'
      exact Finset.notMem_empty _ hm'

theorem rawPhiAt_beta_of_cond {n : ℕ} (R : RawGregTree n) {a₁ : LabVert n} (B : Finset ℕ)
    {x : GregVert n R.unl} (hx_cond : x ≠ .inl a₁ ∨ B ∩ R.improperBetaSet a₁ = ∅) :
    (rawPhiAt a₁ B R).beta (rawPhiAtEquiv R a₁ B (.inl x)) = R.beta x := by
  let e := Equiv.sumAssoc (LabVert n) (Fin R.unl) {m : ℕ // m ∈ B ∩ R.improperBetaSet a₁}
  have hiter :
      ∀ k u, (rawPhiAtParent R a₁ B)^[k] (e u) = e ((rawPhiAtParentAux R a₁ B)^[k] u) :=
    fun k ↦ by
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro u; rw [Function.iterate_succ_apply', ih]; dsimp only [rawPhiAtParent]
        rw [e.symm_apply_apply, ← Function.iterate_succ_apply' (rawPhiAtParentAux R a₁ B)]
  have hiff : ∀ i : LabVert n,
      (∃ k, (rawPhiAtParent R a₁ B)^[k] (.inl i) = e (.inl x)) ↔
        R.isTree.IsAncestor R.root x (.inl i) := fun i ↦ by
    have hi : (.inl i : LabVert n ⊕ _) = e (.inl (.inl i)) := rfl
    rw [hi]; simp_rw [hiter, e.injective.eq_iff]
    exact rawPhiAtParentAux_desc_inl_iff R a₁ B hx_cond (.inl i)
  exact PhiTree.mkRaw_beta_eq_of _ _ _ _ _ _
    ⟨R.betaVert x, (hiff (R.betaVert x)).mpr ((R.mem_descendants_iff).mp
      (R.inl_betaVert_mem_descendants x)), rfl⟩
    (fun i hi ↦ R.beta_le_of_mem_descendants ((R.mem_descendants_iff).mpr ((hiff i).mp hi)))

private theorem rawPhiAt_beta_min_reach {n : ℕ} (R : RawGregTree n) {a₁ : LabVert n}
    (B : Finset ℕ) {m' : ℕ} (hm' : m' ∈ B ∩ R.improperBetaSet a₁)
    (hmin : ¬ ((B ∩ R.improperBetaSet a₁).filter fun y ↦ y < m').Nonempty) :
    ∀ y (hy : y ∈ B ∩ R.improperBetaSet a₁),
      ∃ k, (rawPhiAtParentAux R a₁ B)^[k] (.inr ⟨y, hy⟩) = .inr ⟨m', hm'⟩ := by
  classical
  let B' := B ∩ R.improperBetaSet a₁
  have hm_min : ∀ y ∈ B', m' ≤ y := fun y hy ↦ by
    by_contra hlt; exact hmin ⟨y, Finset.mem_filter.mpr ⟨hy, not_le.mp hlt⟩⟩
  suffices ∀ N y (hy : y ∈ B'), y ≤ N →
      ∃ k, (rawPhiAtParentAux R a₁ B)^[k] (.inr ⟨y, hy⟩) = .inr ⟨m', hm'⟩ from
    fun y hy ↦ this y y hy le_rfl
  intro N; induction N with
  | zero =>
    intro y hy _; have := (R.bounds_of_mem_improperBetaSet (Finset.mem_inter.mp hy).2).1; omega
  | succ N ihN =>
    intro y hy hyN; rcases eq_or_ne y m' with rfl | hne
    · exact ⟨0, rfl⟩
    · have hSy : (B'.filter fun z ↦ z < y).Nonempty :=
        ⟨m', Finset.mem_filter.mpr ⟨hm', lt_of_le_of_ne (hm_min y hy) hne.symm⟩⟩
      obtain ⟨k, hk⟩ := ihN _ (Finset.mem_filter.mp (Finset.max'_mem _ hSy)).1 (by
        have := (Finset.mem_filter.mp (Finset.max'_mem _ hSy)).2; omega)
      exact ⟨k + 1, by
        rw [Function.iterate_succ_apply, rawPhiAtParentAux_inr_pos R a₁ B hy hSy, hk]⟩

theorem rawPhiAt_beta_min {n : ℕ} (R : RawGregTree n) {a₁ : LabVert n} (B : Finset ℕ)
    {m' : ℕ} (hm' : m' ∈ B ∩ R.improperBetaSet a₁)
    (hmin : ¬ ((B ∩ R.improperBetaSet a₁).filter fun y ↦ y < m').Nonempty) :
    (rawPhiAt a₁ B R).beta (rawPhiAtEquiv R a₁ B (.inr ⟨m', hm'⟩)) = R.beta (.inl a₁) := by
  classical
  let B' := B ∩ R.improperBetaSet a₁
  have hreach_m' := rawPhiAt_beta_min_reach R B hm' hmin
  have hstep := rawPhiAtParentAux_proj_step R a₁ B
  let i₀ := R.betaVert (.inl a₁)
  have hi₀_desc : .inl i₀ ∈ R.descendants (.inl a₁) := R.inl_betaVert_mem_descendants (.inl a₁)
  obtain ⟨k0, hk0⟩ := rawPhiAtParentAux_reach R a₁ B (.inl (.inl i₀))
  obtain ⟨j, _, hj⟩ := PhiTree.exists_iterate_proj_eq_of_isAncestor R.isTree
    (rawPhiAtProj R a₁ B) hstep k0 (.inl (.inl i₀)) (.inl a₁)
    (by rw [hk0]; rfl) ((R.mem_descendants_iff).mp hi₀_desc)
  have hreach_i₀ : ∃ k, (rawPhiAtParentAux R a₁ B)^[k] (.inl (.inl i₀)) = .inr ⟨m', hm'⟩ := by
    cases h : (rawPhiAtParentAux R a₁ B)^[j] (.inl (.inl i₀)) with
    | inl y =>
      have hy : y = .inl a₁ := by rw [h] at hj; exact hj
      obtain ⟨k', hk'⟩ := hreach_m' _ (Finset.max'_mem B' ⟨m', hm'⟩)
      exact ⟨k' + 1 + j, by
        rw [Function.iterate_add_apply, h, hy, Function.iterate_succ_apply,
          rawPhiAtParentAux_inl_self_pos R a₁ B ⟨m', hm'⟩, hk']⟩
    | inr y =>
      obtain ⟨k', hk'⟩ := hreach_m' y.1 y.2
      exact ⟨k' + j, by rw [Function.iterate_add_apply, h, hk']⟩
  let e := Equiv.sumAssoc (LabVert n) (Fin R.unl) {m : ℕ // m ∈ B ∩ R.improperBetaSet a₁}
  have hiter :
      ∀ k u, (rawPhiAtParent R a₁ B)^[k] (e u) = e ((rawPhiAtParentAux R a₁ B)^[k] u) :=
    fun k ↦ by
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro u; rw [Function.iterate_succ_apply', ih]; dsimp only [rawPhiAtParent]
        rw [e.symm_apply_apply, ← Function.iterate_succ_apply' (rawPhiAtParentAux R a₁ B)]
  change (rawPhiAt a₁ B R).beta (PhiTree.mkRawEquiv R.one_le _ _ _ _ _ (e (.inr ⟨m', hm'⟩))) = _
  refine PhiTree.mkRaw_beta_eq_of R.one_le (Fin R.unl ⊕ {m : ℕ // m ∈ B'})
    (rawPhiAtParent R a₁ B) (rawPhiAtParent_root R a₁ B) (rawPhiAtParent_reach R a₁ B)
    (rawPhiAtParent_deg R a₁ B) ⟨i₀, ?_, rfl⟩ fun i ⟨k, hk⟩ ↦ ?_
  · obtain ⟨k, hk⟩ := hreach_i₀
    have h0 : (rawPhiAtParent R a₁ B)^[k] (.inl i₀) = e (.inr ⟨m', hm'⟩) := by
      have hi : (.inl i₀ : LabVert n ⊕ _) = e (.inl (.inl i₀)) := rfl
      rw [hi, hiter, hk]
    exact ⟨k, h0⟩
  · have hi : (.inl i : LabVert n ⊕ _) = e (.inl (.inl i)) := rfl
    rw [hi, hiter] at hk
    have hanc := PhiTree.isAncestor_proj_of_iterate R.isTree
      (rawPhiAtProj R a₁ B) hstep k (.inl (.inl i))
    rw [e.injective hk] at hanc
    exact R.beta_le_of_mem_descendants ((R.mem_descendants_iff).mpr hanc)

theorem rawPhiAt_children_inl_of_ne {n : ℕ} (R : RawGregTree n) {a₁ a₂ : LabVert n}
    (hne : a₂ ≠ a₁) (B : Finset ℕ)
    (v : GregVert n R.unl ⊕ {m : ℕ // m ∈ B ∩ R.improperBetaSet a₁}) :
    (rawPhiAtEquiv R a₁ B v ∈ (rawPhiAt a₁ B R).children (.inl a₂)) ↔
      (∃ x : GregVert n R.unl, v = .inl x ∧ x ∈ R.children (.inl a₂) ∧ x ≠ .inl a₁) ∨
      (∃ m' hm', v = .inr ⟨m', hm'⟩ ∧
        ¬ ((B ∩ R.improperBetaSet a₁).filter fun y ↦ y < m').Nonempty ∧
        .inl a₁ ∈ R.children (.inl a₂)) ∨
      (v = .inl (.inl a₁) ∧ B ∩ R.improperBetaSet a₁ = ∅ ∧ .inl a₁ ∈ R.children (.inl a₂)) := by
  classical
  rw [← rawPhiAtEquiv_inl_inl R a₁ B a₂, rawPhiAt_mem_children_iff]
  rcases v with x | ⟨m', hm'⟩
  · have hroot :
        (.inl x : GregVert n R.unl ⊕ {m : ℕ // m ∈ B ∩ R.improperBetaSet a₁}) ≠
          .inl (.inl (rootVert R.one_le)) ↔ x ≠ R.root :=
      ⟨fun h hx ↦ h (by rw [hx]; rfl), fun h hx ↦ h (Sum.inl.inj hx)⟩
    rw [hroot]; constructor
    · rintro ⟨hx_root, hpx⟩; by_cases hxa1 : x = .inl a₁
      · subst hxa1; by_cases hB : (B ∩ R.improperBetaSet a₁).Nonempty
        · rw [rawPhiAtParentAux_inl_self_pos R a₁ B hB] at hpx; cases hpx
        · rw [rawPhiAtParentAux_inl_self_neg R a₁ B hB] at hpx
          exact Or.inr (Or.inr ⟨rfl, Finset.not_nonempty_iff_eq_empty.mp hB,
            (R.mem_children_iff).mpr ((R.isTree.treeParent_eq_iff hx_root).mp (Sum.inl.inj hpx))⟩)
      · refine Or.inl ⟨x, rfl, ?_, hxa1⟩
        by_cases hxch : x ∈ R.children (.inl a₁)
        · by_cases hS : ((B ∩ R.improperBetaSet a₁).filter fun y ↦ R.beta x ≤ y).Nonempty
          · rw [rawPhiAtParentAux_inl_child_pos R a₁ B hxch hS] at hpx; cases hpx
          · rw [rawPhiAtParentAux_inl_child_neg R a₁ B hxch hS] at hpx
            exact absurd (Sum.inl.inj (Sum.inl.inj hpx)).symm hne
        · rw [rawPhiAtParentAux_inl_other R a₁ B hxa1 hxch] at hpx
          exact (R.mem_children_iff).mpr ((R.isTree.treeParent_eq_iff hx_root).mp (Sum.inl.inj hpx))
    · rintro (⟨x', hx', hx'_ch, hx'_ne⟩ | ⟨_, _, heq, _⟩ | ⟨hx, hB0, ha1_ch⟩)
      · obtain rfl := Sum.inl.inj hx'
        have hpx := R.isTree.isAncestor_treeParent_of_isChild ((R.mem_children_iff).mp hx'_ch)
        have hnch : x ∉ R.children (.inl a₁) := fun hc ↦ by
          have := R.isTree.isAncestor_treeParent_of_isChild ((R.mem_children_iff).mp hc)
          rw [← R.parent_def] at hpx this; rw [hpx] at this; exact hne (Sum.inl.inj this)
        exact ⟨((R.mem_children_iff).mp hx'_ch).ne_root,
          by rw [rawPhiAtParentAux_inl_other R a₁ B hx'_ne hnch, R.parent_def, hpx]⟩
      · cases heq
      · obtain rfl := Sum.inl.inj hx
        have hB : ¬ (B ∩ R.improperBetaSet a₁).Nonempty := by
          rw [hB0]; exact Finset.not_nonempty_empty
        exact ⟨((R.mem_children_iff).mp ha1_ch).ne_root, by
          rw [rawPhiAtParentAux_inl_self_neg R a₁ B hB, R.parent_def,
            R.isTree.isAncestor_treeParent_of_isChild ((R.mem_children_iff).mp ha1_ch)]⟩
  · constructor
    · rintro ⟨_, hpx⟩; by_cases hS : ((B ∩ R.improperBetaSet a₁).filter fun y ↦ y < m').Nonempty
      · rw [rawPhiAtParentAux_inr_pos R a₁ B hm' hS] at hpx; cases hpx
      · rw [rawPhiAtParentAux_inr_neg R a₁ B hm' hS] at hpx
        have hpa : R.parent (.inl a₁) = .inl a₂ := Sum.inl.inj hpx
        have ha1_root : (.inl a₁ : GregVert n R.unl) ≠ R.root := fun h ↦ by
          have h1 : a₁.1 = 1 := by
            rw [R.root_eq_inl] at h; exact congrArg Subtype.val (Sum.inl.inj h)
          have := R.bounds_of_mem_improperBetaSet (Finset.mem_inter.mp hm').2; omega
        exact Or.inr (Or.inl ⟨m', hm', rfl, hS,
          (R.mem_children_iff).mpr ((R.isTree.treeParent_eq_iff ha1_root).mp hpa)⟩)
    · rintro (⟨_, heq, _⟩ | ⟨m'', hm'', heq, hS, ha1_ch⟩ | ⟨heq, _⟩)
      · cases heq
      · obtain ⟨rfl⟩ := Sum.inr.inj heq
        exact ⟨by simp, by
          rw [rawPhiAtParentAux_inr_neg R a₁ B hm'' hS, R.parent_def]
          exact congrArg Sum.inl
            (R.isTree.isAncestor_treeParent_of_isChild ((R.mem_children_iff).mp ha1_ch))⟩
      · cases heq

theorem rawPhiAt_improperBetaSet_of_ne {n : ℕ} (R : RawGregTree n) {a₁ a₂ : LabVert n}
    (hne : a₂ ≠ a₁) (B : Finset ℕ) :
    (rawPhiAt a₁ B R).improperBetaSet a₂ = R.improperBetaSet a₂ := by
  classical
  let eqv := rawPhiAtEquiv R a₁ B
  ext m; simp only [RawGregTree.mem_improperBetaSet_iff]; constructor
  · rintro ⟨c, hc_ch, hlt, rfl⟩
    obtain ⟨v, rfl⟩ := eqv.surjective c
    rcases (rawPhiAt_children_inl_of_ne R hne B v).mp hc_ch with
      ⟨x, rfl, hx_ch, hxa1⟩ | ⟨m', hm', rfl, hS, ha1_ch⟩ | ⟨rfl, hB0, ha1_ch⟩
    · have hbeta := rawPhiAt_beta_of_cond R B (Or.inl hxa1)
      exact ⟨x, hx_ch, hbeta ▸ hlt, hbeta.symm⟩
    · have hbeta := rawPhiAt_beta_min R B hm' hS
      exact ⟨.inl a₁, ha1_ch, hbeta ▸ hlt, hbeta.symm⟩
    · have hbeta := rawPhiAt_beta_of_cond R B (x := .inl a₁) (Or.inr hB0)
      exact ⟨.inl a₁, ha1_ch, hbeta ▸ hlt, hbeta.symm⟩
  · rintro ⟨c, hc_ch, hlt, rfl⟩
    by_cases hca1 : c = .inl a₁
    · subst hca1; by_cases hB : (B ∩ R.improperBetaSet a₁).Nonempty
      · let m' := (B ∩ R.improperBetaSet a₁).min' hB; have hm' := Finset.min'_mem _ hB
        have hS : ¬ ((B ∩ R.improperBetaSet a₁).filter fun y ↦ y < m').Nonempty :=
          fun ⟨y, hy⟩ ↦ by
            have := Finset.min'_le _ y (Finset.mem_filter.mp hy).1
            have := (Finset.mem_filter.mp hy).2; omega
        have hbeta := rawPhiAt_beta_min R B hm' hS
        exact ⟨eqv (.inr ⟨m', hm'⟩), (rawPhiAt_children_inl_of_ne R hne B _).mpr
          (Or.inr (Or.inl ⟨m', hm', rfl, hS, hc_ch⟩)), hbeta.symm ▸ hlt, hbeta⟩
      · have hB0 : B ∩ R.improperBetaSet a₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
        have hbeta := rawPhiAt_beta_of_cond R B (x := .inl a₁) (Or.inr hB0)
        exact ⟨eqv (.inl (.inl a₁)), (rawPhiAt_children_inl_of_ne R hne B _).mpr
          (Or.inr (Or.inr ⟨rfl, hB0, hc_ch⟩)), hbeta.symm ▸ hlt, hbeta⟩
    · have hbeta := rawPhiAt_beta_of_cond R B (Or.inl hca1)
      exact ⟨eqv (.inl c), (rawPhiAt_children_inl_of_ne R hne B _).mpr
        (Or.inl ⟨c, rfl, hc_ch, hca1⟩), hbeta.symm ▸ hlt, hbeta⟩

private noncomputable def rawPhiAtTwoStep {n : ℕ} (R : RawGregTree n) (a₁ a₂ : LabVert n)
    (B₁ B₂ : Finset ℕ) (z : (GregVert n R.unl ⊕ {m // m ∈ B₁ ∩ R.improperBetaSet a₁}) ⊕
      {m // m ∈ B₂ ∩ R.improperBetaSet a₂}) :
    (GregVert n R.unl ⊕ {m // m ∈ B₁ ∩ R.improperBetaSet a₁}) ⊕
      {m // m ∈ B₂ ∩ R.improperBetaSet a₂} := by
  classical
  let B₁' := B₁ ∩ R.improperBetaSet a₁; let B₂' := B₂ ∩ R.improperBetaSet a₂
  let lift₁ := (Equiv.sumAssoc (GregVert n R.unl) B₁' B₂').symm
  let minB₂ (b : ℕ) : (GregVert n R.unl ⊕ B₁') ⊕ B₂' :=
    let S := B₂'.filter fun y ↦ b ≤ y
    if hS : S.Nonempty then .inr ⟨S.min' hS, (Finset.mem_filter.mp (Finset.min'_mem _ hS)).1⟩
    else .inl (.inl (.inl a₂))
  exact match z with
  | .inl (.inl x) =>
    if x = .inl a₂ then
      if hB : B₂'.Nonempty then .inr ⟨B₂'.max' hB, Finset.max'_mem _ hB⟩
      else lift₁ (Sum.map id Sum.inl (rawPhiAtParentAux R a₁ B₁ (.inl (.inl a₂))))
    else if x ∈ R.children (.inl a₂) ∧ x ≠ .inl a₁ then minB₂ (R.beta x)
    else if x = .inl a₁ ∧ B₁' = ∅ ∧ .inl a₁ ∈ R.children (.inl a₂) then
      minB₂ (R.beta (.inl a₁))
    else lift₁ (Sum.map id Sum.inl (rawPhiAtParentAux R a₁ B₁ (.inl x)))
  | .inl (.inr ⟨m₁, hm₁⟩) =>
    if ¬ (B₁'.filter fun y ↦ y < m₁).Nonempty ∧ .inl a₁ ∈ R.children (.inl a₂) then
      minB₂ (R.beta (.inl a₁))
    else lift₁ (Sum.map id Sum.inl (rawPhiAtParentAux R a₁ B₁ (.inr ⟨m₁, hm₁⟩)))
  | .inr ⟨m₂, _⟩ =>
    let S := B₂'.filter fun y ↦ y < m₂
    if hS : S.Nonempty then .inr ⟨S.max' hS, (Finset.mem_filter.mp (Finset.max'_mem _ hS)).1⟩
    else lift₁ (Sum.map id Sum.inl (rawPhiAtParentAux R a₁ B₁ (.inl (.inl a₂))))

private theorem rawPhiAt_parent_step_of_ne {n : ℕ} (R : RawGregTree n) {a₁ a₂ : LabVert n}
    (hne : a₁ ≠ a₂) (B₁ B₂ : Finset ℕ) :
    let R₁ := rawPhiAt a₁ B₁ R
    let mid₁ : GregVert n R₁.unl ⊕ {m // m ∈ B₂ ∩ R₁.improperBetaSet a₂} ≃
        (GregVert n R.unl ⊕ {m // m ∈ B₁ ∩ R.improperBetaSet a₁}) ⊕
          {m // m ∈ B₂ ∩ R.improperBetaSet a₂} :=
      Equiv.sumCongr (rawPhiAtEquiv R a₁ B₁).symm
        (Equiv.subtypeEquivRight fun m ↦ by rw [rawPhiAt_improperBetaSet_of_ne R hne.symm B₁])
    ∀ z, mid₁ (rawPhiAtParentAux R₁ a₂ B₂ (mid₁.symm z)) =
      rawPhiAtTwoStep R a₁ a₂ B₁ B₂ z := by
  classical
  intro R₁ mid₁ z
  let eqv₁ := rawPhiAtEquiv R a₁ B₁
  let B₁' := B₁ ∩ R.improperBetaSet a₁; let B₂' := B₂ ∩ R.improperBetaSet a₂
  have hB2_eq : B₂ ∩ R₁.improperBetaSet a₂ = B₂' := by
    rw [rawPhiAt_improperBetaSet_of_ne R hne.symm B₁]
  have hpar₁ : ∀ u, eqv₁.symm (R₁.parent (eqv₁ u)) = rawPhiAtParentAux R a₁ B₁ u := fun u ↦ by
    rw [rawPhiAt_parent_apply]; exact eqv₁.symm_apply_apply _
  have h1_a2 : eqv₁ (.inl (.inl a₂)) = .inl a₂ := rawPhiAtEquiv_inl_inl R a₁ B₁ a₂
  have hpar_wrap : ∀ u, mid₁ (.inl (R₁.parent (eqv₁ u))) =
      (Equiv.sumAssoc (GregVert n R.unl) B₁' B₂').symm
        (Sum.map id Sum.inl (rawPhiAtParentAux R a₁ B₁ u)) := fun u ↦ by
    change Sum.inl (eqv₁.symm (R₁.parent (eqv₁ u))) = _
    rw [hpar₁]; cases rawPhiAtParentAux R a₁ B₁ u <;> rfl
  have hminB₂ : ∀ u {b : ℕ}, R₁.beta (eqv₁ u) = b → eqv₁ u ∈ R₁.children (.inl a₂) →
      mid₁ (rawPhiAtParentAux R₁ a₂ B₂ (.inl (eqv₁ u))) =
        if hS : (B₂'.filter fun y ↦ b ≤ y).Nonempty then
          .inr ⟨(B₂'.filter fun y ↦ b ≤ y).min' hS,
            (Finset.mem_filter.mp (Finset.min'_mem _ hS)).1⟩
        else .inl (.inl (.inl a₂)) := fun u {b} hbeta hch ↦ by
    by_cases h2 : ((B₂ ∩ R₁.improperBetaSet a₂).filter fun y ↦ R₁.beta (eqv₁ u) ≤ y).Nonempty
    · rw [rawPhiAtParentAux_inl_child_pos R₁ a₂ B₂ hch h2]
      have hS : (B₂'.filter fun y ↦ b ≤ y).Nonempty := by simpa only [hB2_eq, hbeta] using h2
      rw [dite_eq_left hS]; apply congrArg Sum.inr; apply Subtype.ext
      have hset : (B₂ ∩ R₁.improperBetaSet a₂).filter (fun y ↦ R₁.beta (eqv₁ u) ≤ y) =
          B₂'.filter fun y ↦ b ≤ y := by simp only [hB2_eq, hbeta]
      change ((Equiv.subtypeEquivRight _).toFun _).1 = _; dsimp
      exact min'_congr hset h2 hS
    · rw [rawPhiAtParentAux_inl_child_neg R₁ a₂ B₂ hch h2]
      have hS : ¬ (B₂'.filter fun y ↦ b ≤ y).Nonempty := by simpa only [hB2_eq, hbeta] using h2
      rw [dite_eq_right hS]; change Sum.inl (eqv₁.symm (.inl a₂)) = _
      rw [← h1_a2, eqv₁.symm_apply_apply]
  rcases z with (x | ⟨m₁, hm₁⟩) | ⟨m₂, hm₂⟩
  · have hmin : mid₁.symm (.inl (.inl x)) = .inl (eqv₁ (.inl x)) := rfl; rw [hmin]
    by_cases hxa2 : x = .inl a₂
    · subst hxa2; dsimp only [rawPhiAtTwoStep]; rw [ite_eq_left rfl]
      by_cases hB2 : B₂'.Nonempty
      · have hB2_1 : (B₂ ∩ R₁.improperBetaSet a₂).Nonempty := hB2_eq ▸ hB2
        rw [h1_a2, rawPhiAtParentAux_inl_self_pos R₁ a₂ B₂ hB2_1, dite_eq_left hB2]
        apply congrArg Sum.inr; apply Subtype.ext
        exact max'_congr hB2_eq hB2_1 hB2
      · have hB2_1 : ¬ (B₂ ∩ R₁.improperBetaSet a₂).Nonempty := hB2_eq ▸ hB2
        rw [h1_a2, rawPhiAtParentAux_inl_self_neg R₁ a₂ B₂ hB2_1, dite_eq_right hB2, ← h1_a2]
        exact hpar_wrap (.inl (.inl a₂))
    · have hx_ne2 : eqv₁ (.inl x) ≠ .inl a₂ := fun h ↦
        hxa2 (Sum.inl.inj (eqv₁.injective (h.trans h1_a2.symm)))
      dsimp only [rawPhiAtTwoStep]; rw [ite_eq_right hxa2]
      by_cases hch_x : eqv₁ (.inl x) ∈ R₁.children (.inl a₂)
      · rcases (rawPhiAt_children_inl_of_ne R hne.symm B₁ (.inl x)).mp hch_x with
          ⟨x', hx', hx'ch, hx'ne⟩ | ⟨_, _, heq, _⟩ | ⟨hx, hB1_0, ha1_ch⟩
        · obtain rfl := Sum.inl.inj hx'
          rw [ite_eq_left ⟨hx'ch, hx'ne⟩]
          exact hminB₂ (.inl x) (rawPhiAt_beta_of_cond R B₁ (Or.inl hx'ne)) hch_x
        · cases heq
        · obtain rfl := Sum.inl.inj hx
          have hne_a1 : ¬ ((.inl a₁ : GregVert n R.unl) ∈ R.children (.inl a₂) ∧
              (.inl a₁ : GregVert n R.unl) ≠ .inl a₁) := fun h ↦ h.2 rfl
          rw [ite_eq_right hne_a1, ite_eq_left ⟨rfl, hB1_0, ha1_ch⟩]
          exact hminB₂ (.inl (.inl a₁)) (rawPhiAt_beta_of_cond R B₁ (Or.inr hB1_0)) hch_x
      · have hc1 : ¬ (x ∈ R.children (.inl a₂) ∧ x ≠ .inl a₁) := fun ⟨h1, h2⟩ ↦
          hch_x ((rawPhiAt_children_inl_of_ne R hne.symm B₁ (.inl x)).mpr
            (Or.inl ⟨x, rfl, h1, h2⟩))
        have hc2 : ¬ (x = .inl a₁ ∧ B₁' = ∅ ∧ .inl a₁ ∈ R.children (.inl a₂)) := by
          rintro ⟨rfl, hB0, ha1⟩
          exact hch_x ((rawPhiAt_children_inl_of_ne R hne.symm B₁ (.inl (.inl a₁))).mpr
            (Or.inr (Or.inr ⟨rfl, hB0, ha1⟩)))
        rw [ite_eq_right hc1, ite_eq_right hc2,
          rawPhiAtParentAux_inl_other R₁ a₂ B₂ hx_ne2 hch_x]
        exact hpar_wrap (.inl x)
  · have hmin : mid₁.symm (.inl (.inr ⟨m₁, hm₁⟩)) = .inl (eqv₁ (.inr ⟨m₁, hm₁⟩)) := rfl
    rw [hmin]
    have hne2 : eqv₁ (.inr ⟨m₁, hm₁⟩) ≠ .inl a₂ := fun h ↦ by
      have h2 : eqv₁ (.inr ⟨m₁, hm₁⟩) = eqv₁ (.inl (.inl a₂)) := h.trans h1_a2.symm
      cases eqv₁.injective h2
    dsimp only [rawPhiAtTwoStep]
    by_cases hcond : ¬ (B₁'.filter fun y ↦ y < m₁).Nonempty ∧ .inl a₁ ∈ R.children (.inl a₂)
    · have hch_m : eqv₁ (.inr ⟨m₁, hm₁⟩) ∈ R₁.children (.inl a₂) :=
        (rawPhiAt_children_inl_of_ne R hne.symm B₁ _).mpr
          (Or.inr (Or.inl ⟨m₁, hm₁, rfl, hcond.1, hcond.2⟩))
      rw [ite_eq_left hcond]
      exact hminB₂ (.inr ⟨m₁, hm₁⟩) (rawPhiAt_beta_min R B₁ hm₁ hcond.1) hch_m
    · have hnch : eqv₁ (.inr ⟨m₁, hm₁⟩) ∉ R₁.children (.inl a₂) := fun hc ↦ by
        rcases (rawPhiAt_children_inl_of_ne R hne.symm B₁ _).mp hc with
          ⟨_, heq, _⟩ | ⟨_, _, heq, h1, h2⟩ | ⟨heq, _⟩
        · cases heq
        · obtain ⟨rfl⟩ := Sum.inr.inj heq; exact hcond ⟨h1, h2⟩
        · cases heq
      rw [ite_eq_right hcond, rawPhiAtParentAux_inl_other R₁ a₂ B₂ hne2 hnch]
      exact hpar_wrap (.inr ⟨m₁, hm₁⟩)
  · have hmin : mid₁.symm (.inr ⟨m₂, hm₂⟩) = .inr ⟨m₂, hB2_eq ▸ hm₂⟩ := rfl
    rw [hmin]; dsimp only [rawPhiAtTwoStep]
    by_cases hS : (B₂'.filter fun y ↦ y < m₂).Nonempty
    · have hS1 : ((B₂ ∩ R₁.improperBetaSet a₂).filter fun y ↦ y < m₂).Nonempty := hB2_eq ▸ hS
      rw [rawPhiAtParentAux_inr_pos R₁ a₂ B₂ _ hS1, dite_eq_left hS]
      apply congrArg Sum.inr; apply Subtype.ext
      have hset : (B₂ ∩ R₁.improperBetaSet a₂).filter (fun y ↦ y < m₂) =
          B₂'.filter fun y ↦ y < m₂ := by simp only [hB2_eq]
      exact max'_congr hset hS1 hS
    · have hS1 : ¬ ((B₂ ∩ R₁.improperBetaSet a₂).filter fun y ↦ y < m₂).Nonempty := hB2_eq ▸ hS
      rw [rawPhiAtParentAux_inr_neg R₁ a₂ B₂ _ hS1, dite_eq_right hS, ← h1_a2]
      exact hpar_wrap (.inl (.inl a₂))

private theorem phiAt_comm_raw_symm {n : ℕ} (R : RawGregTree n) {a₁ a₂ : LabVert n}
    (hne : a₁ ≠ a₂) (B₁ B₂ : Finset ℕ) :
    let B₁' := B₁ ∩ R.improperBetaSet a₁; let B₂' := B₂ ∩ R.improperBetaSet a₂
    let swap : ((GregVert n R.unl ⊕ B₂') ⊕ B₁') ≃ ((GregVert n R.unl ⊕ B₁') ⊕ B₂') :=
      (Equiv.sumAssoc _ _ _).trans
        ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm B₂' B₁')).trans (Equiv.sumAssoc _ _ _).symm)
    ∀ (m₂ : ℕ) (hm₂ : m₂ ∈ B₂'),
      rawPhiAtTwoStep R a₁ a₂ B₁ B₂ (swap (.inl (.inr ⟨m₂, hm₂⟩))) =
        swap (rawPhiAtTwoStep R a₂ a₁ B₂ B₁ (.inl (.inr ⟨m₂, hm₂⟩))) := by
  classical
  intro B₁' B₂' swap m₂ hm₂
  change rawPhiAtTwoStep R a₁ a₂ B₁ B₂ (.inr ⟨m₂, hm₂⟩) =
    swap (rawPhiAtTwoStep R a₂ a₁ B₂ B₁ (.inl (.inr ⟨m₂, hm₂⟩)))
  dsimp only [rawPhiAtTwoStep]
  by_cases hS2 : (B₂'.filter fun y ↦ y < m₂).Nonempty
  · rw [dite_eq_left hS2, ite_eq_right (fun h ↦ h.1 hS2),
      rawPhiAtParentAux_inr_pos R a₂ B₂ hm₂ hS2]
    cases rawPhiAtParentAux R a₁ B₁ (.inl (.inl a₂)) <;> rfl
  · rw [dite_eq_right hS2]
    by_cases hch21 : (.inl a₂ : GregVert n R.unl) ∈ R.children (.inl a₁)
    · rw [ite_eq_left ⟨hS2, hch21⟩]
      by_cases hS1 : (B₁'.filter fun y ↦ R.beta (.inl a₂) ≤ y).Nonempty
      · rw [dite_eq_left hS1, rawPhiAtParentAux_inl_child_pos R a₁ B₁ hch21 hS1]; rfl
      · rw [dite_eq_right hS1, rawPhiAtParentAux_inl_child_neg R a₁ B₁ hch21 hS1]; rfl
    · rw [ite_eq_right (fun h ↦ hch21 h.2),
        rawPhiAtParentAux_inl_other R a₁ B₁ (fun h ↦ hne (Sum.inl.inj h).symm) hch21,
        rawPhiAtParentAux_inr_neg R a₂ B₂ hm₂ hS2]; rfl

private theorem phiAt_comm_raw_inl {n : ℕ} (R : RawGregTree n) {a₁ a₂ : LabVert n}
    (_hne : a₁ ≠ a₂) (B₁ B₂ : Finset ℕ) (x : GregVert n R.unl)
    (hx1 : x = .inl a₁) (hx2 : x ≠ .inl a₂) :
    let B₁' := B₁ ∩ R.improperBetaSet a₁; let B₂' := B₂ ∩ R.improperBetaSet a₂
    let swap : ((GregVert n R.unl ⊕ B₂') ⊕ B₁') ≃ ((GregVert n R.unl ⊕ B₁') ⊕ B₂') :=
      (Equiv.sumAssoc _ _ _).trans
        ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm B₂' B₁')).trans (Equiv.sumAssoc _ _ _).symm)
    rawPhiAtTwoStep R a₁ a₂ B₁ B₂ (.inl (.inl x)) =
      swap (rawPhiAtTwoStep R a₂ a₁ B₂ B₁ (.inl (.inl x))) := by
  classical
  intro B₁' B₂' swap
  subst hx1
  have hne_a1 : ¬ ((.inl a₁ : GregVert n R.unl) ∈ R.children (.inl a₂) ∧
      (.inl a₁ : GregVert n R.unl) ≠ .inl a₁) := fun h ↦ h.2 rfl
  dsimp only [rawPhiAtTwoStep]
  rw [ite_eq_right hx2, ite_eq_right hne_a1, ite_eq_left rfl]
  by_cases hch12 : (.inl a₁ : GregVert n R.unl) ∈ R.children (.inl a₂) <;>
    by_cases hB1 : B₁'.Nonempty
  · rw [ite_eq_right (fun h ↦ hB1.ne_empty h.2.1), dite_eq_left hB1,
      rawPhiAtParentAux_inl_self_pos R a₁ B₁ hB1]; rfl
  · have hB1_0 := Finset.not_nonempty_iff_eq_empty.mp hB1
    rw [ite_eq_left ⟨rfl, hB1_0, hch12⟩, dite_eq_right hB1]
    by_cases hS : (B₂'.filter fun y ↦ R.beta (.inl a₁) ≤ y).Nonempty
    · rw [dite_eq_left hS, rawPhiAtParentAux_inl_child_pos R a₂ B₂ hch12 hS]; rfl
    · rw [dite_eq_right hS, rawPhiAtParentAux_inl_child_neg R a₂ B₂ hch12 hS]; rfl
  · rw [ite_eq_right (fun h ↦ hB1.ne_empty h.2.1), dite_eq_left hB1,
      rawPhiAtParentAux_inl_self_pos R a₁ B₁ hB1]; rfl
  · rw [ite_eq_right (fun h ↦ hch12 h.2.2), dite_eq_right hB1,
      rawPhiAtParentAux_inl_self_neg R a₁ B₁ hB1,
      rawPhiAtParentAux_inl_other R a₂ B₂ hx2 hch12]; rfl

private theorem phiAt_comm_raw_apply {n : ℕ} (R : RawGregTree n) {a₁ a₂ : LabVert n}
    (hne : a₁ ≠ a₂) (B₁ B₂ : Finset ℕ) :
    let B₁' := B₁ ∩ R.improperBetaSet a₁; let B₂' := B₂ ∩ R.improperBetaSet a₂
    let swap : ((GregVert n R.unl ⊕ B₂') ⊕ B₁') ≃ ((GregVert n R.unl ⊕ B₁') ⊕ B₂') :=
      (Equiv.sumAssoc _ _ _).trans
        ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm B₂' B₁')).trans (Equiv.sumAssoc _ _ _).symm)
    ∀ w, rawPhiAtTwoStep R a₁ a₂ B₁ B₂ (swap w) = swap (rawPhiAtTwoStep R a₂ a₁ B₂ B₁ w) := by
  classical
  intro B₁' B₂' swap w
  rcases w with (x | ⟨m₂, hm₂⟩) | ⟨m₁, hm₁⟩
  · change rawPhiAtTwoStep R a₁ a₂ B₁ B₂ (.inl (.inl x)) =
      swap (rawPhiAtTwoStep R a₂ a₁ B₂ B₁ (.inl (.inl x)))
    by_cases hx1 : x = .inl a₁ <;> by_cases hx2 : x = .inl a₂
    · exact absurd (hx1.symm.trans hx2) fun h ↦ hne (Sum.inl.inj h)
    · exact phiAt_comm_raw_inl R hne B₁ B₂ x hx1 hx2
    · have h := phiAt_comm_raw_inl R hne.symm B₂ B₁ x hx2 hx1
      apply swap.symm.injective; rw [swap.symm_apply_apply]; exact h.symm
    · dsimp only [rawPhiAtTwoStep]; rw [ite_eq_right hx2, ite_eq_right hx1]
      by_cases hc2 : x ∈ R.children (.inl a₂) <;> by_cases hc1 : x ∈ R.children (.inl a₁)
      · exfalso
        have p1 := R.isTree.isAncestor_treeParent_of_isChild ((R.mem_children_iff).mp hc1)
        have p2 := R.isTree.isAncestor_treeParent_of_isChild ((R.mem_children_iff).mp hc2)
        rw [p1] at p2; exact hne (Sum.inl.inj p2)
      · rw [ite_eq_left ⟨hc2, hx1⟩, ite_eq_right (fun h ↦ hc1 h.1),
          ite_eq_right (fun h ↦ hx2 h.1)]
        by_cases hS : (B₂'.filter fun y ↦ R.beta x ≤ y).Nonempty
        · rw [dite_eq_left hS, rawPhiAtParentAux_inl_child_pos R a₂ B₂ hc2 hS]; rfl
        · rw [dite_eq_right hS, rawPhiAtParentAux_inl_child_neg R a₂ B₂ hc2 hS]; rfl
      · rw [ite_eq_right (fun h ↦ hc2 h.1), ite_eq_right (fun h ↦ hx1 h.1),
          ite_eq_left ⟨hc1, hx2⟩]
        by_cases hS : (B₁'.filter fun y ↦ R.beta x ≤ y).Nonempty
        · rw [dite_eq_left hS, rawPhiAtParentAux_inl_child_pos R a₁ B₁ hc1 hS]; rfl
        · rw [dite_eq_right hS, rawPhiAtParentAux_inl_child_neg R a₁ B₁ hc1 hS]; rfl
      · rw [ite_eq_right (fun h ↦ hc2 h.1), ite_eq_right (fun h ↦ hx1 h.1),
          ite_eq_right (fun h ↦ hc1 h.1), ite_eq_right (fun h ↦ hx2 h.1),
          rawPhiAtParentAux_inl_other R a₁ B₁ hx1 hc1,
          rawPhiAtParentAux_inl_other R a₂ B₂ hx2 hc2]; rfl
  · exact phiAt_comm_raw_symm R hne B₁ B₂ m₂ hm₂
  · have h := phiAt_comm_raw_symm R hne.symm B₂ B₁ m₁ hm₁
    have hsw : swap.symm (.inl (.inr ⟨m₁, hm₁⟩)) = .inr ⟨m₁, hm₁⟩ := rfl
    apply swap.symm.injective; rw [swap.symm_apply_apply]; exact h.symm

/-- Commutativity of `phiAt a₁ B₁` and `phiAt a₂ B₂` on `GregTree n` for `a₁ ≠ a₂`
(`greg.tex:347`). -/
theorem phiAt_comm {n : ℕ} {a₁ a₂ : LabVert n} (hne : a₁ ≠ a₂) (B₁ B₂ : Finset ℕ)
    (G : GregTree n) :
    phiAt a₁ B₁ (phiAt a₂ B₂ G) = phiAt a₂ B₂ (phiAt a₁ B₁ G) := by
  classical
  induction G using GregTree.ind with | h R =>
    rw [phiAt_mk, phiAt_mk, phiAt_mk, phiAt_mk, GregTree.mk_eq_mk_iff]
    let R₂ := rawPhiAt a₂ B₂ R; let R₁ := rawPhiAt a₁ B₁ R
    let B₁' := B₁ ∩ R.improperBetaSet a₁; let B₂' := B₂ ∩ R.improperBetaSet a₂
    let mid₂ : GregVert n R₂.unl ⊕ {m // m ∈ B₁ ∩ R₂.improperBetaSet a₁} ≃
        (GregVert n R.unl ⊕ B₂') ⊕ B₁' :=
      Equiv.sumCongr (rawPhiAtEquiv R a₂ B₂).symm
        (Equiv.subtypeEquivRight fun m ↦ by rw [rawPhiAt_improperBetaSet_of_ne R hne B₂])
    let mid₁ : GregVert n R₁.unl ⊕ {m // m ∈ B₂ ∩ R₁.improperBetaSet a₂} ≃
        (GregVert n R.unl ⊕ B₁') ⊕ B₂' :=
      Equiv.sumCongr (rawPhiAtEquiv R a₁ B₁).symm
        (Equiv.subtypeEquivRight fun m ↦ by rw [rawPhiAt_improperBetaSet_of_ne R hne.symm B₁])
    let swap : ((GregVert n R.unl ⊕ B₂') ⊕ B₁') ≃ ((GregVert n R.unl ⊕ B₁') ⊕ B₂') :=
      (Equiv.sumAssoc _ _ _).trans
        ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm B₂' B₁')).trans (Equiv.sumAssoc _ _ _).symm)
    let e₂ := Equiv.sumAssoc (LabVert n) (Fin R₂.unl) {m // m ∈ B₁ ∩ R₂.improperBetaSet a₁}
    let e₁ := Equiv.sumAssoc (LabVert n) (Fin R₁.unl) {m // m ∈ B₂ ∩ R₁.improperBetaSet a₂}
    let f := e₂.symm.trans (mid₂.trans (swap.trans (mid₁.symm.trans e₁)))
    refine PhiTree.mkRaw_iso_of_equiv R₂.one_le R₁.one_le _ _
      (rawPhiAtParent R₂ a₁ B₁) (rawPhiAtParent_root R₂ a₁ B₁)
      (rawPhiAtParent_reach R₂ a₁ B₁) (rawPhiAtParent_deg R₂ a₁ B₁)
      (rawPhiAtParent R₁ a₂ B₂) (rawPhiAtParent_root R₁ a₂ B₂)
      (rawPhiAtParent_reach R₁ a₂ B₂) (rawPhiAtParent_deg R₁ a₂ B₂) f
      (fun i ↦ by
        have h2 : (rawPhiAtEquiv R a₂ B₂).symm (.inl i) = .inl (.inl i) :=
          (Equiv.symm_apply_eq _).mpr (rawPhiAtEquiv_inl_inl R a₂ B₂ i).symm
        have hm2 : mid₂ (.inl (.inl i)) = .inl (.inl (.inl i)) := congrArg Sum.inl h2
        have h1 : (rawPhiAtEquiv R a₁ B₁) (.inl (.inl i)) = .inl i :=
          rawPhiAtEquiv_inl_inl R a₁ B₁ i
        change e₁ (mid₁.symm (swap (mid₂ (.inl (.inl i))))) = .inl i
        rw [hm2]
        have h3 : mid₁.symm (swap (.inl (.inl (.inl i)))) =
            .inl ((rawPhiAtEquiv R a₁ B₁) (.inl (.inl i))) := rfl
        rw [h3, h1]; rfl)
      fun v ↦ ?_
    dsimp only [f, rawPhiAtParent]
    simp only [Equiv.trans_apply]
    rw [e₁.symm_apply_apply, e₂.symm_apply_apply]
    rw [← mid₁.symm_apply_apply
      (rawPhiAtParentAux R₁ a₂ B₂ (mid₁.symm (swap (mid₂ (e₂.symm v)))))]
    have h1 := rawPhiAt_parent_step_of_ne R hne B₁ B₂ (swap (mid₂ (e₂.symm v)))
    have h2 := rawPhiAt_parent_step_of_ne R hne.symm B₂ B₁ (mid₂ (e₂.symm v))
    rw [mid₂.symm_apply_apply] at h2
    rw [h1, h2, phiAt_comm_raw_apply R hne B₁ B₂ (mid₂ (e₂.symm v))]

end PhiAtSection

end Papers.arxiv_1905_02083

end

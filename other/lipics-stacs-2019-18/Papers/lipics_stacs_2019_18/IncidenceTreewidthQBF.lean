module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Capelli and Stefan Mengel, "Tractable
   QBF by Knowledge Compilation", lipics-stacs-2019-18, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.18. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_18.TreewidthQBF
public import Papers.lipics_stacs_2019_18.TseitinTreewidth

/-!
# Incidence Treewidth QBF Compilation and Model Counting (Section 5)

This module formalizes the remaining treewidth results in Section 5 of `lipics-stacs-2019-18`:
- **Corollary 9** (`compileIncidenceTreewidthDNNF`): compiles a CNF `φ` of incidence treewidth `k`
  into a deterministic `CompleteStructuredDNNF (ι ⊕ Fin M)` of width at most `2 ^ (4 * k + 4)`
  such that `φ ≡ ∃ Z D`.
- **Theorem 10** (`compileQBF_of_incidenceTreewidth`): compiles a well-formed QBF `F` with `ℓ ≥ 1`
  quantifier blocks and matrix of incidence treewidth `k` into an equivalent deterministic
  `CompleteStructuredDNNF ι` of width at most `iterExp (ℓ + 1) (4 * k + 4)` on variables
  `⊆ F.freeVars`.
- **Corollary 11** (`modelCount_compileQBF_of_incidenceTreewidth`): deterministic bottom-up model
  counting on `compileQBF_of_incidenceTreewidth` computes `F.modelCount`.
-/

public section

namespace Papers.lipics_stacs_2019_18

open Cslib.Logic.PL

/-! ### Variable Renaming and Left Projection on Complete Structured DNNFs -/

section VarMapping

/-- Rename variables in an `ExtVtree` via a map `f : α → β`. -/
def ExtVtree.mapVars {α β : Type*} (f : α → β) : ExtVtree α → ExtVtree β
  | .leaf x => .leaf (f x)
  | .constLeaf => .constLeaf
  | .node l r => .node (l.mapVars f) (r.mapVars f)

/-- Variable set of `T.mapVars f`. -/
theorem ExtVtree.vars_mapVars {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) : (T : ExtVtree α) → (T.mapVars f).vars = T.vars.image f
  | .leaf x => by simp [ExtVtree.mapVars, ExtVtree.vars]
  | .constLeaf => by simp [ExtVtree.mapVars, ExtVtree.vars]
  | .node l r => by
    simp only [ExtVtree.mapVars, ExtVtree.vars, Finset.image_union,
      ExtVtree.vars_mapVars f l, ExtVtree.vars_mapVars f r]

/-- Validity of `T.mapVars f` when `f` is injective on `T.vars`. -/
theorem ExtVtree.isValid_mapVars {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} : {T : ExtVtree α} → T.IsValid →
    (∀ x ∈ T.vars, ∀ y ∈ T.vars, f x = f y → x = y) → (T.mapVars f).IsValid
  | .leaf _, _, _ => trivial
  | .constLeaf, _, _ => trivial
  | .node l r, ⟨hl, hr, hdisj⟩, hinj => by
    refine ⟨l.isValid_mapVars hl (fun x hx y hy h => hinj x (Finset.mem_union_left _ hx)
        y (Finset.mem_union_left _ hy) h),
      r.isValid_mapVars hr (fun x hx y hy h => hinj x (Finset.mem_union_right _ hx)
        y (Finset.mem_union_right _ hy) h), ?_⟩
    rw [l.vars_mapVars, r.vars_mapVars, Finset.disjoint_left]
    intro b hbl hbr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hbl
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hbr
    have hEq := hinj y (Finset.mem_union_right _ hy) x (Finset.mem_union_left _ hx) hxy
    exact Finset.disjoint_left.mp hdisj hx (hEq ▸ hy)

/-- Non-extendedness is preserved by `ExtVtree.mapVars`. -/
theorem ExtVtree.isNonExtended_mapVars {α β : Type*} (f : α → β) :
    {T : ExtVtree α} → T.IsNonExtended → (T.mapVars f).IsNonExtended
  | .leaf _, _ => trivial
  | .constLeaf, h => h
  | .node _ _, ⟨hl, hr⟩ =>
      ⟨ExtVtree.isNonExtended_mapVars f hl, ExtVtree.isNonExtended_mapVars f hr⟩

/-- Rename variables in a `StructuredLayers` via `f : α → β`. -/
def StructuredLayers.mapVars {α β : Type*} (f : α → β) :
    {T : ExtVtree α} → {k : ℕ} → StructuredLayers α T k → StructuredLayers β (T.mapVars f) k
  | _, _, .leaf x k pol => .leaf (f x) k pol
  | _, _, .constLeaf k val => .constLeaf k val
  | _, _, .node l r k na andIn orIn =>
      .node (l.mapVars f) (r.mapVars f) k na andIn orIn

/-- Width is preserved by `StructuredLayers.mapVars`. -/
theorem StructuredLayers.width_mapVars {α β : Type*} (f : α → β) :
    {T : ExtVtree α} → {k : ℕ} → (L : StructuredLayers α T k) →
    (L.mapVars f).width = L.width
  | _, _, .leaf _ _ _ => rfl
  | _, _, .constLeaf _ _ => rfl
  | _, _, .node l r _ _ _ _ => by
    simp only [StructuredLayers.mapVars, StructuredLayers.width,
      l.width_mapVars f, r.width_mapVars f]

/-- Evaluation of `L.mapVars f` equals evaluation of `L` at `σ ∘ f`. -/
theorem StructuredLayers.eval_mapVars {α β : Type*} (f : α → β) :
    {T : ExtVtree α} → {k : ℕ} → (L : StructuredLayers α T k) →
    (σ : β → Bool) → (g : Fin k) →
    (L.mapVars f).eval σ g = L.eval (σ ∘ f) g
  | _, _, .leaf _ _ _, _, _ => rfl
  | _, _, .constLeaf _ _, _, _ => rfl
  | _, _, .node l r _ _ andIn orIn, σ, g => by
    simp only [StructuredLayers.mapVars, StructuredLayers.eval,
      l.eval_mapVars f σ, r.eval_mapVars f σ]

/-- Determinism is preserved by `StructuredLayers.mapVars`. -/
theorem StructuredLayers.isDeterministic_mapVars {α β : Type*} (f : α → β) :
    {T : ExtVtree α} → {k : ℕ} → (L : StructuredLayers α T k) →
    L.IsDeterministic → (L.mapVars f).IsDeterministic
  | _, _, .leaf _ _ _, _ => trivial
  | _, _, .constLeaf _ _, _ => trivial
  | _, _, .node l r _ _ andIn orIn, h => by
      obtain ⟨hl, hr, hmut⟩ := h
      exact ⟨l.isDeterministic_mapVars f hl, r.isDeterministic_mapVars f hr,
       fun g a₁ a₂ ha₁ ha₂ hne σ h' => by
        rw [l.eval_mapVars, r.eval_mapVars, l.eval_mapVars, r.eval_mapVars] at h'
        exact hmut g a₁ a₂ ha₁ ha₂ hne (σ ∘ f) h'⟩

/-- Project a `CompleteStructuredDNNF (ι ⊕ Fin M)` whose vtree variables all have the form `.inl v`
back onto `CompleteStructuredDNNF ι`. -/
noncomputable def CompleteStructuredDNNF.projLeft {ι : Type*} [DecidableEq ι] {M : ℕ}
    (D : CompleteStructuredDNNF (ι ⊕ Fin M))
    (hleft : ∀ x ∈ D.vtree.vars, ∃ v : ι, x = .inl v) : CompleteStructuredDNNF ι := by
  classical
  by_cases hne : D.vtree.vars.Nonempty
  · let v₀ : ι := (hleft hne.choose hne.choose_spec).choose
    let f : ι ⊕ Fin M → ι := Sum.elim id (fun _ => v₀)
    refine
      { vtree := D.vtree.mapVars f
        validVtree := D.vtree.isValid_mapVars D.validVtree fun x hx y hy hxy => by
          obtain ⟨vx, rfl⟩ := hleft x hx
          obtain ⟨vy, rfl⟩ := hleft y hy
          exact congrArg Sum.inl hxy
        rootCount := D.rootCount
        layers := D.layers.mapVars f
        root := D.root }
  · exact
      { vtree := .constLeaf
        validVtree := trivial
        rootCount := 1
        layers := .constLeaf 1 (fun _ => D.eval (fun _ => false))
        root := 0 }

/-- Evaluation correctness of `CompleteStructuredDNNF.projLeft`. -/
theorem CompleteStructuredDNNF.eval_projLeft {ι : Type*} [DecidableEq ι] {M : ℕ}
    (D : CompleteStructuredDNNF (ι ⊕ Fin M))
    (hleft : ∀ x ∈ D.vtree.vars, ∃ v : ι, x = .inl v) (σ : ι → Bool) (τ : ι ⊕ Fin M → Bool)
    (hτ : ∀ v, τ (.inl v) = σ v) :
    (D.projLeft hleft).eval σ = D.eval τ := by
  classical
  unfold CompleteStructuredDNNF.projLeft
  split_ifs with hne
  · simp only [CompleteStructuredDNNF.eval_eq, StructuredLayers.eval_mapVars]
    exact D.layers.eval_congr (fun x hx => by
      obtain ⟨v, rfl⟩ := hleft x hx
      simpa using (hτ v).symm) D.root
  · simp only [CompleteStructuredDNNF.eval_eq, StructuredLayers.eval_constLeaf]
    exact D.layers.eval_congr (fun x hx => absurd ⟨x, hx⟩ hne) D.root

/-- Width bound for `CompleteStructuredDNNF.projLeft`. -/
theorem CompleteStructuredDNNF.width_projLeft_le {ι : Type*} [DecidableEq ι] {M : ℕ}
    (D : CompleteStructuredDNNF (ι ⊕ Fin M))
    (hleft : ∀ x ∈ D.vtree.vars, ∃ v : ι, x = .inl v) :
    (D.projLeft hleft).width ≤ D.width := by
  classical
  unfold CompleteStructuredDNNF.projLeft
  split_ifs with hne
  · simp [CompleteStructuredDNNF.width_eq, StructuredLayers.width_mapVars]
  · simp [CompleteStructuredDNNF.width_eq, StructuredLayers.width_constLeaf]

/-- Determinism of `CompleteStructuredDNNF.projLeft`. -/
theorem CompleteStructuredDNNF.isDeterministic_projLeft {ι : Type*} [DecidableEq ι] {M : ℕ}
    (D : CompleteStructuredDNNF (ι ⊕ Fin M))
    (hleft : ∀ x ∈ D.vtree.vars, ∃ v : ι, x = .inl v)
    (hdet : D.IsDeterministic) : (D.projLeft hleft).IsDeterministic := by
  classical
  unfold CompleteStructuredDNNF.projLeft
  split_ifs with hne
  · exact D.layers.isDeterministic_mapVars _ hdet
  · trivial

/-- Variable set bound for `CompleteStructuredDNNF.projLeft`. -/
theorem CompleteStructuredDNNF.vars_projLeft_subset {ι : Type*} [DecidableEq ι] {M : ℕ}
    (D : CompleteStructuredDNNF (ι ⊕ Fin M))
    (hleft : ∀ x ∈ D.vtree.vars, ∃ v : ι, x = .inl v) {S : Finset ι}
    (hsub : ∀ x ∈ D.vtree.vars, ∃ v ∈ S, x = .inl v) :
    (D.projLeft hleft).vtree.vars ⊆ S := by
  classical
  unfold CompleteStructuredDNNF.projLeft
  split_ifs with hne
  · intro v hv
    change v ∈ (D.vtree.mapVars _).vars at hv
    rw [ExtVtree.vars_mapVars] at hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨w, hw, rfl⟩ := hsub x hx
    simpa using hw
  · exact Finset.empty_subset S

/-- Non-extendedness of `CompleteStructuredDNNF.projLeft`. -/
theorem CompleteStructuredDNNF.isNonExtended_projLeft {ι : Type*} [DecidableEq ι] {M : ℕ}
    (D : CompleteStructuredDNNF (ι ⊕ Fin M))
    (hleft : ∀ x ∈ D.vtree.vars, ∃ v : ι, x = .inl v)
    (hD : 2 ≤ D.vtree.vars.card → D.vtree.IsNonExtended)
    (h2 : 2 ≤ (D.projLeft hleft).vtree.vars.card) :
    (D.projLeft hleft).vtree.IsNonExtended := by
  classical
  unfold CompleteStructuredDNNF.projLeft at h2 ⊢
  split_ifs at h2 ⊢ with hne
  · simp only [ExtVtree.vars_mapVars] at h2
    exact ExtVtree.isNonExtended_mapVars _ (hD (h2.trans Finset.card_image_le))
  · simp at h2

end VarMapping

/-! ### Corollary 9: Incidence Treewidth Compilation with Existential Variables -/

section Corollary9

/-- **Corollary 9 (Incidence Treewidth Compilation)**: given a CNF formula `φ` whose incidence
graph has treewidth at most `k`, there exist `M : ℕ` and a deterministic
`CompleteStructuredDNNF (ι ⊕ Fin M)` `D` of width at most `2 ^ (4 * k + 4)` such that
`φ ≡ ∃ Z D`. -/
theorem compileIncidenceTreewidthDNNF {ι : Type*} [DecidableEq ι] (φ : CNF ι) (k : ℕ)
    (htw : (incidenceGraph φ).HasTreewidthLe k) :
    ∃ (M : ℕ) (D : CompleteStructuredDNNF (ι ⊕ Fin M)),
      D.IsDeterministic ∧
      D.width ≤ 2 ^ (4 * k + 4) ∧
      (∀ σ : ι → Bool, φ.eval σ = true ↔
        ∃ τ : ι ⊕ Fin M → Bool, (∀ v, τ (.inl v) = σ v) ∧ D.eval τ = true) := by
  obtain ⟨M, φ', _, _, htw', hequiv⟩ := tseitinIncidenceToPrimal φ k htw
  let D := compileTreewidthDNNF φ' (4 * k + 3) htw'
  refine ⟨M, D, isDeterministic_compileTreewidthDNNF φ' (4 * k + 3) htw',
    width_compileTreewidthDNNF_le φ' (4 * k + 3) htw', fun σ => ?_⟩
  rw [hequiv σ]
  exact exists_congr fun τ => and_congr_right fun _ => by rw [eval_compileTreewidthDNNF]

end Corollary9

/-! ### Theorem 10 & Corollary 11: QBF Compilation and Model Counting by Incidence Treewidth -/

section Theorem10AndCorollary11

private def liftBlocksWithAux {ι : Type*} [DecidableEq ι] (M : ℕ) :
    List (QuantKind × Finset ι) → List (QuantKind × Finset (ι ⊕ Fin M))
  | [] => [(.ex, Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩)]
  | [(q, X)] => [(q, X.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩)]
  | (q, X) :: b :: rest =>
      (q, X.map ⟨Sum.inl, Sum.inl_injective⟩) :: liftBlocksWithAux M (b :: rest)

private theorem length_liftBlocksWithAux {ι : Type*} [DecidableEq ι] (M : ℕ)
    {blocks : List (QuantKind × Finset ι)} (hne : blocks ≠ []) :
    (liftBlocksWithAux M blocks).length = blocks.length := by
  match blocks with
  | [] => exact absurd rfl hne
  | [_] => rfl
  | _ :: b :: rest =>
    simp only [liftBlocksWithAux, List.length_cons]
    exact congrArg Nat.succ (length_liftBlocksWithAux M (List.cons_ne_nil b rest))

private theorem getLast_liftBlocksWithAux {ι : Type*} [DecidableEq ι] (M : ℕ)
    (blocks : List (QuantKind × Finset ι))
    (hinner : ∀ hne : blocks ≠ [], (blocks.getLast hne).1 = .ex)
    (hne : liftBlocksWithAux M blocks ≠ []) :
    ((liftBlocksWithAux M blocks).getLast hne).1 = .ex := by
  match blocks with
  | [] => rfl
  | [(q, X)] => exact hinner (List.cons_ne_nil _ _)
  | (q, X) :: b :: rest =>
    have hrest_inner : ∀ hne' : (b :: rest) ≠ [], ((b :: rest).getLast hne').1 = .ex := fun _ => by
      have hgl : ((q, X) :: b :: rest).getLast (List.cons_ne_nil _ _) =
          (b :: rest).getLast (List.cons_ne_nil b rest) := List.getLast_cons _
      rw [← hgl]
      exact hinner (List.cons_ne_nil _ _)
    have hne' : liftBlocksWithAux M (b :: rest) ≠ [] := by cases rest <;> simp [liftBlocksWithAux]
    simp only [liftBlocksWithAux, List.getLast_cons hne']
    exact getLast_liftBlocksWithAux M (b :: rest) hrest_inner hne'

private theorem evalPrefix_liftBlocksWithAux {ι : Type*} [DecidableEq ι] (M : ℕ)
    (blocks : List (QuantKind × Finset ι))
    (hinner : ∀ hne : blocks ≠ [], (blocks.getLast hne).1 = .ex)
    (f : (ι → Bool) → Bool) (g : (ι ⊕ Fin M → Bool) → Bool)
    (hfg : ∀ σ : ι → Bool, f σ = true ↔
      ∃ τ : ι ⊕ Fin M → Bool, (∀ v, τ (.inl v) = σ v) ∧ g τ = true)
    (τ : ι ⊕ Fin M → Bool) :
    QuantifiedCNF.evalPrefix (liftBlocksWithAux M blocks) g τ =
      QuantifiedCNF.evalPrefix blocks f (fun v => τ (.inl v)) := by
  match blocks with
  | [] =>
    rw [liftBlocksWithAux, QuantifiedCNF.evalPrefix_nil, Bool.eq_iff_iff,
      QuantifiedCNF.evalPrefix_ex_cons, hfg]
    refine exists_congr fun τ' => and_congr_left fun _ => ?_
    constructor
    · intro h v; exact h (.inl v) (by simp)
    · intro h x hx
      cases x with
      | inl v => exact h v
      | inr j => exact absurd (by simp) hx
  | [(q, X)] =>
    have hq : q = .ex := hinner (List.cons_ne_nil _ _)
    subst hq
    rw [liftBlocksWithAux, Bool.eq_iff_iff, QuantifiedCNF.evalPrefix_ex_cons,
      QuantifiedCNF.evalPrefix_ex_cons]
    simp only [QuantifiedCNF.evalPrefix_nil]
    constructor
    · rintro ⟨τ', hτ', hg⟩
      refine ⟨fun v => τ' (.inl v), fun v hv => hτ' (.inl v) (by simp [hv]), ?_⟩
      exact (hfg _).mpr ⟨τ', fun _ => rfl, hg⟩
    · rintro ⟨σ', hσ', hf⟩
      obtain ⟨τ', hτ'_l, hg⟩ := (hfg σ').mp hf
      refine ⟨τ', fun x hx => ?_, hg⟩
      cases x with
      | inl v =>
        have hv : v ∉ X := fun h => hx (Finset.mem_union_left _ (by simpa using h))
        rw [hτ'_l v, hσ' v hv]
      | inr j => exact absurd (Finset.mem_union_right _ (by simp)) hx
  | (q, X) :: b :: rest =>
    have hrest_inner : ∀ hne' : (b :: rest) ≠ [], ((b :: rest).getLast hne').1 = .ex := fun _ => by
      have hgl : ((q, X) :: b :: rest).getLast (List.cons_ne_nil _ _) =
          (b :: rest).getLast (List.cons_ne_nil b rest) := List.getLast_cons _
      rw [← hgl]
      exact hinner (List.cons_ne_nil _ _)
    cases q
    · rw [liftBlocksWithAux, Bool.eq_iff_iff, QuantifiedCNF.evalPrefix_ex_cons,
        QuantifiedCNF.evalPrefix_ex_cons]
      constructor
      · rintro ⟨τ', hτ', hrest⟩
        rw [evalPrefix_liftBlocksWithAux M (b :: rest) hrest_inner f g hfg τ'] at hrest
        exact ⟨fun v => τ' (.inl v), fun v hv => hτ' (.inl v) (by simp [hv]), hrest⟩
      · rintro ⟨σ', hσ', hrest⟩
        let τ' : ι ⊕ Fin M → Bool := Sum.elim σ' (fun j => τ (.inr j))
        refine ⟨τ', fun x hx => ?_, ?_⟩
        · cases x with
          | inl v => exact hσ' v (fun h => hx (by simpa using h))
          | inr j => rfl
        · rw [evalPrefix_liftBlocksWithAux M (b :: rest) hrest_inner f g hfg τ']; exact hrest
    · rw [liftBlocksWithAux, Bool.eq_iff_iff, QuantifiedCNF.evalPrefix_all_cons,
        QuantifiedCNF.evalPrefix_all_cons]
      constructor
      · intro h σ' hσ'
        let τ' : ι ⊕ Fin M → Bool := Sum.elim σ' (fun j => τ (.inr j))
        have h1 := h τ' (fun x hx => by
          cases x with
          | inl v => exact hσ' v (fun h => hx (by simpa using h))
          | inr j => rfl)
        rwa [evalPrefix_liftBlocksWithAux M (b :: rest) hrest_inner f g hfg τ'] at h1
      · intro h τ' hτ'
        rw [evalPrefix_liftBlocksWithAux M (b :: rest) hrest_inner f g hfg τ']
        exact h (fun v => τ' (.inl v)) (fun v hv => hτ' (.inl v) (by simp [hv]))

private theorem mem_foldr_liftBlocksWithAux {ι : Type*} [DecidableEq ι] (M : ℕ)
    (blocks : List (QuantKind × Finset ι)) (x : ι ⊕ Fin M) :
    x ∈ (liftBlocksWithAux M blocks).foldr (fun b acc => b.2 ∪ acc) ∅ ↔
      match x with
      | .inl v => v ∈ blocks.foldr (fun b acc => b.2 ∪ acc) ∅
      | .inr _ => True := by
  match blocks with
  | [] => cases x <;> simp [liftBlocksWithAux]
  | [(_, X)] => cases x <;> simp [liftBlocksWithAux]
  | (_, X) :: b :: rest =>
    simp only [liftBlocksWithAux, List.foldr_cons, Finset.mem_union]
    rw [mem_foldr_liftBlocksWithAux M (b :: rest) x]
    cases x <;> simp

private theorem iterExp_pow_eq (n p : ℕ) : iterExp n (2 ^ p) = iterExp (n + 1) p := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterExp_succ, ih]

private noncomputable def compileQBFOfIncidenceTreewidthSpec {ι : Type*} [DecidableEq ι]
    (F : QuantifiedCNF ι) (k : ℕ) (hwf : F.IsWellFormed) (hne : F.blocks ≠ [])
    (htw : (incidenceGraph F.matrix).HasTreewidthLe k) :
    { D : CompleteStructuredDNNF ι //
      D.IsDeterministic ∧
      D.width ≤ iterExp (F.alternation + 1) (4 * k + 4) ∧
      D.vtree.vars ⊆ F.freeVars ∧
      (2 ≤ D.vtree.vars.card → D.vtree.IsNonExtended) ∧
      ∀ σ, D.eval σ = F.eval σ } := by
  classical
  have h8 := tseitinIncidenceToPrimal F.matrix k htw
  let M : ℕ := Classical.choose h8
  have h8' := Classical.choose_spec h8
  let φ' : CNF (ι ⊕ Fin M) := Classical.choose h8'
  have h8'' := Classical.choose_spec h8'
  have hvars_inl : ∀ v : ι, .inl v ∈ cnfVars φ' → v ∈ cnfVars F.matrix := h8''.2.1
  have htw' : (primalGraph φ').HasTreewidthLe (4 * k + 3) := h8''.2.2.1
  have hequiv : ∀ σ : ι → Bool, F.matrix.eval σ = true ↔
      ∃ τ : ι ⊕ Fin M → Bool, (∀ v, τ (.inl v) = σ v) ∧ φ'.eval τ = true := h8''.2.2.2
  let D₀ : CompleteStructuredDNNF (ι ⊕ Fin M) := compileTreewidthDNNF φ' (4 * k + 3) htw'
  let blocks' := liftBlocksWithAux M F.blocks
  let D₁ : CompleteStructuredDNNF (ι ⊕ Fin M) := elimBlocks false blocks' D₀
  have hD1_free : ∀ x ∈ D₁.vtree.vars, ∃ v ∈ F.freeVars, x = .inl v := by
    intro x hx
    have hmem := vars_elimBlocks_subset false blocks' D₀ hx
    rw [Finset.mem_sdiff] at hmem
    cases x with
    | inl v =>
      refine ⟨v, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, rfl⟩
      · exact hvars_inl v (vars_compileTreewidthDNNF_subset φ' (4 * k + 3) htw' hmem.1)
      · intro hbv
        exact hmem.2 ((mem_foldr_liftBlocksWithAux M F.blocks (.inl v)).mpr hbv)
    | inr j =>
      exact absurd ((mem_foldr_liftBlocksWithAux M F.blocks (.inr j)).mpr trivial) hmem.2
  have hD1_left : ∀ x ∈ D₁.vtree.vars, ∃ v : ι, x = .inl v := fun x hx =>
    let ⟨v, _, h⟩ := hD1_free x hx; ⟨v, h⟩
  let D : CompleteStructuredDNNF ι := D₁.projLeft hD1_left
  refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
  · exact D₁.isDeterministic_projLeft hD1_left
      (isDeterministic_elimBlocks false blocks' D₀
        (isDeterministic_compileTreewidthDNNF φ' (4 * k + 3) htw'))
  · refine (D₁.width_projLeft_le hD1_left).trans ?_
    have hw1 : D₁.width ≤ iterExp blocks'.length D₀.width :=
      width_elimBlocks_le false blocks' D₀
        (getLast_liftBlocksWithAux M F.blocks hwf.innermost_ex) (fun h => by cases h)
    rw [length_liftBlocksWithAux M hne] at hw1
    calc D₁.width ≤ iterExp F.alternation D₀.width := hw1
      _ ≤ iterExp F.alternation (2 ^ (4 * k + 4)) :=
          iterExp_mono_right F.alternation (width_compileTreewidthDNNF_le φ' (4 * k + 3) htw')
      _ = iterExp (F.alternation + 1) (4 * k + 4) := iterExp_pow_eq F.alternation (4 * k + 4)
  · exact D₁.vars_projLeft_subset hD1_left hD1_free
  · intro h2
    exact D₁.isNonExtended_projLeft hD1_left
      (fun h2' => isNonExtended_elimBlocks false blocks' D₀
        (fun h2'' => isNonExtended_compileTreewidthDNNF φ' (4 * k + 3) htw'
          (h2''.trans (Finset.card_le_card (vars_compileTreewidthDNNF_subset φ' (4 * k + 3) htw'))))
        h2')
      h2
  · intro σ
    let τ : ι ⊕ Fin M → Bool := Sum.elim σ (fun _ => false)
    rw [D₁.eval_projLeft hD1_left σ τ (fun _ => rfl), eval_elimBlocks]
    have hfg : ∀ σ' : ι → Bool, F.matrix.eval σ' = true ↔
        ∃ τ' : ι ⊕ Fin M → Bool, (∀ v, τ' (.inl v) = σ' v) ∧ D₀.eval τ' = true := fun σ' => by
      rw [hequiv σ']
      exact exists_congr fun τ' => and_congr_right fun _ => by rw [eval_compileTreewidthDNNF]
    rw [evalPrefix_liftBlocksWithAux M F.blocks hwf.innermost_ex F.matrix.eval D₀.eval hfg τ]
    rfl

/-- **Theorem 10 (QBF Compilation by Incidence Treewidth)**: given a well-formed QBF `F` with
`ℓ ≥ 1` quantifier blocks (`F.blocks ≠ []`) and CNF matrix of incidence treewidth at most `k`,
computes an equivalent deterministic `CompleteStructuredDNNF ι` of width at most
`iterExp (F.alternation + 1) (4 * k + 4)` with vtree variables in `F.freeVars`. -/
noncomputable def compileQBF_of_incidenceTreewidth {ι : Type*} [DecidableEq ι]
    (F : QuantifiedCNF ι) (k : ℕ) (hwf : F.IsWellFormed) (hne : F.blocks ≠ [])
    (htw : (incidenceGraph F.matrix).HasTreewidthLe k) : CompleteStructuredDNNF ι :=
  (compileQBFOfIncidenceTreewidthSpec F k hwf hne htw).1

/-- `compileQBF_of_incidenceTreewidth` computes the exact Boolean function of `F`. -/
theorem eval_compileQBF_of_incidenceTreewidth {ι : Type*} [DecidableEq ι]
    (F : QuantifiedCNF ι) (k : ℕ) (hwf : F.IsWellFormed) (hne : F.blocks ≠ [])
    (htw : (incidenceGraph F.matrix).HasTreewidthLe k) (σ : ι → Bool) :
    (compileQBF_of_incidenceTreewidth F k hwf hne htw).eval σ = F.eval σ :=
  (compileQBFOfIncidenceTreewidthSpec F k hwf hne htw).2.2.2.2.2 σ

/-- `compileQBF_of_incidenceTreewidth` is deterministic. -/
theorem isDeterministic_compileQBF_of_incidenceTreewidth {ι : Type*} [DecidableEq ι]
    (F : QuantifiedCNF ι) (k : ℕ) (hwf : F.IsWellFormed) (hne : F.blocks ≠ [])
    (htw : (incidenceGraph F.matrix).HasTreewidthLe k) :
    (compileQBF_of_incidenceTreewidth F k hwf hne htw).IsDeterministic :=
  (compileQBFOfIncidenceTreewidthSpec F k hwf hne htw).2.1

/-- `compileQBF_of_incidenceTreewidth` has width at most
`iterExp (F.alternation + 1) (4 * k + 4)`. -/
theorem width_compileQBF_of_incidenceTreewidth_le {ι : Type*} [DecidableEq ι]
    (F : QuantifiedCNF ι) (k : ℕ) (hwf : F.IsWellFormed) (hne : F.blocks ≠ [])
    (htw : (incidenceGraph F.matrix).HasTreewidthLe k) :
    (compileQBF_of_incidenceTreewidth F k hwf hne htw).width ≤
      iterExp (F.alternation + 1) (4 * k + 4) :=
  (compileQBFOfIncidenceTreewidthSpec F k hwf hne htw).2.2.1

/-- The vtree variables of `compileQBF_of_incidenceTreewidth` lie in `F.freeVars`. -/
theorem vars_compileQBF_of_incidenceTreewidth_subset {ι : Type*} [DecidableEq ι]
    (F : QuantifiedCNF ι) (k : ℕ) (hwf : F.IsWellFormed) (hne : F.blocks ≠ [])
    (htw : (incidenceGraph F.matrix).HasTreewidthLe k) :
    (compileQBF_of_incidenceTreewidth F k hwf hne htw).vtree.vars ⊆ F.freeVars :=
  (compileQBFOfIncidenceTreewidthSpec F k hwf hne htw).2.2.2.1

/-- When `2 ≤ vtree.vars.card`, `compileQBF_of_incidenceTreewidth` has a non-extended vtree. -/
theorem isNonExtended_compileQBF_of_incidenceTreewidth {ι : Type*} [DecidableEq ι]
    (F : QuantifiedCNF ι) (k : ℕ) (hwf : F.IsWellFormed) (hne : F.blocks ≠ [])
    (htw : (incidenceGraph F.matrix).HasTreewidthLe k)
    (h2 : 2 ≤ (compileQBF_of_incidenceTreewidth F k hwf hne htw).vtree.vars.card) :
    (compileQBF_of_incidenceTreewidth F k hwf hne htw).vtree.IsNonExtended :=
  (compileQBFOfIncidenceTreewidthSpec F k hwf hne htw).2.2.2.2.1 h2

/-- **Corollary 11 (Model Counting for Bounded Incidence Treewidth QBF)**: bottom-up deterministic
model counting on `compileQBF_of_incidenceTreewidth` computes the exact model count `F.modelCount`
over `F.freeVars`. -/
theorem modelCount_compileQBF_of_incidenceTreewidth {ι : Type*} [DecidableEq ι]
    (F : QuantifiedCNF ι) (k : ℕ) (hwf : F.IsWellFormed) (hne : F.blocks ≠ [])
    (htw : (incidenceGraph F.matrix).HasTreewidthLe k) :
    (compileQBF_of_incidenceTreewidth F k hwf hne htw).modelCountOn F.freeVars = F.modelCount := by
  let D := compileQBF_of_incidenceTreewidth F k hwf hne htw
  rw [D.modelCountOn_eq_card
    (isDeterministic_compileQBF_of_incidenceTreewidth F k hwf hne htw)
    (vars_compileQBF_of_incidenceTreewidth_subset F k hwf hne htw)]
  rw [QuantifiedCNF.modelCount_eq, QuantifiedCNF.modelCountOn_eq]
  congr 1
  ext α
  simp [D, eval_compileQBF_of_incidenceTreewidth]

end Theorem10AndCorollary11

end Papers.lipics_stacs_2019_18

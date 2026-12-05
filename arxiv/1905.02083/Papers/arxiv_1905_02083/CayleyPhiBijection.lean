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

public import Papers.arxiv_1905_02083.CayleyRewritingCore

/-!
# Bijectivity of $\varphi(S, T)$ and $\psi(G)$

This module proves that the Cayley-to-Greg map $\varphi(S, T)$ and confluence normal-form map
$\psi(G)$ from Section 4 of Lucas Randazzo, *"Arboretum for a generalization of Ramanujan
polynomials"* (`arXiv:1905.02083v1`), are mutually inverse bijections under standard Lean axioms.

## Main declarations

- `Sel.erase`, `Sel.erase_apply`, `Sel.insert`, `Sel.insert_apply`
- `phiChainNext`, `rawPhiUnlEquiv`, `rawPhiEquiv_inr`
- `rawPhi_maxBetaChild`, `rawPhi_secondMaxBeta_child`, `maxBetaStep_phi_erase`, `psi_phi`
- `mem_descendants_inr_phi_iff`, `mem_sel_iff_of_mem_improperChildren`, `phi_injective`
- `phi_surjective`, `cayleySelEquivGregTree`, `cayleySelEquivGregTree_apply`

## Source correspondence

- `greg.tex` (Section 4, lines 358–419, Lemma 4.2, Eq. (11)).

## Formalization notes

See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1905_02083

/-! ### 1. `Sel.erase`, `Sel.insert`, `maxBetaStep_phi_erase`, and $\psi \circ \varphi$ -/

section EraseInsertAndPsiPhi

namespace Sel

/-- Erase `b` from the selection `S.1 a`, leaving all other vertices unchanged. -/
def erase {n : ℕ} {T : CayleyTree n} (S : Sel T) (a b : LabVert n) : Sel T :=
  ⟨fun x ↦ if x = a then (S.1 a).erase b else S.1 x, fun x ↦ by
    dsimp only; split_ifs with h
    · subst h; exact (Finset.erase_subset b (S.1 x)).trans (S.2 x)
    · exact S.2 x⟩

theorem erase_def {n : ℕ} {T : CayleyTree n} (S : Sel T) (a b : LabVert n) :
    (S.erase a b).1 = fun x ↦ if x = a then (S.1 a).erase b else S.1 x := by rfl

@[simp, grind =]
theorem erase_apply {n : ℕ} {T : CayleyTree n} (S : Sel T) (a b x : LabVert n) :
    (S.erase a b).1 x = if x = a then (S.1 a).erase b else S.1 x := by rfl

/-- Insert an improper child `b ∈ T.improperChildren a` into `S.1 a`, leaving all other
vertices unchanged. -/
def insert {n : ℕ} {T : CayleyTree n} (S : Sel T) (a b : LabVert n)
    (hb : b ∈ T.improperChildren a) : Sel T :=
  ⟨fun x ↦ if x = a then Insert.insert b (S.1 a) else S.1 x, fun x ↦ by
    dsimp only; split_ifs with h
    · subst h; exact Finset.insert_subset_iff.mpr ⟨hb, S.2 x⟩
    · exact S.2 x⟩

theorem insert_def {n : ℕ} {T : CayleyTree n} (S : Sel T) (a b : LabVert n)
    (hb : b ∈ T.improperChildren a) :
    (S.insert a b hb).1 = fun x ↦ if x = a then Insert.insert b (S.1 a) else S.1 x := by rfl

@[simp, grind =]
theorem insert_apply {n : ℕ} {T : CayleyTree n} (S : Sel T) (a b : LabVert n)
    (hb : b ∈ T.improperChildren a) (x : LabVert n) :
    (S.insert a b hb).1 x = if x = a then Insert.insert b (S.1 a) else S.1 x := by rfl

end Sel

private theorem mem_erase_self_iff {n : ℕ} {T : CayleyTree n} {S : Sel T} {a b x : LabVert n} :
    x ∈ (S.erase a b).1 a ↔ x ≠ b ∧ x ∈ S.1 a := by
  rw [Sel.erase_apply, ite_eq_left rfl, Finset.mem_erase]

private theorem mem_erase_ne_iff {n : ℕ} {T : CayleyTree n} {S : Sel T} {a b c x : LabVert n}
    (hca : c ≠ a) : x ∈ (S.erase a b).1 c ↔ x ∈ S.1 c := by rw [Sel.erase_apply, ite_eq_right hca]

private theorem mem_erase_of_mem {n : ℕ} {T : CayleyTree n} {S : Sel T} {a b c y : LabVert n}
    (hy : y ∈ (S.erase a b).1 c) : y ∈ S.1 c := by
  by_cases h : c = a
  · subst h; exact (mem_erase_self_iff.mp hy).2
  · exact (mem_erase_ne_iff h).mp hy

private theorem beta_ne_of_ne {n : ℕ} {T : CayleyTree n} {S : Sel T} {a b x : LabVert n}
    (hb : b ∈ S.1 a) (hx : x ∈ S.1 a) (hne : x ≠ b) : T.beta x ≠ T.beta b :=
  fun he ↦ hne (T.beta_injOn_improperChildren a (S.2 a hx) (S.2 a hb) he)

private theorem selVert_fst_eq {n : ℕ} {T : CayleyTree n} {S : Sel T} {a c : LabVert n}
    {u : {x // x ∈ S.1 c}} {v : {x // x ∈ S.1 a}}
    (h : (.inr ⟨c, u⟩ : LabVert n ⊕ SelVert S) = .inr ⟨a, v⟩) : c = a :=
  congrArg Sigma.fst (Sum.inr.inj h)

private theorem selVert_val_eq {n : ℕ} {T : CayleyTree n} {S : Sel T} {a c : LabVert n}
    {u : {x // x ∈ S.1 c}} {v : {x // x ∈ S.1 a}}
    (h : (.inr ⟨c, u⟩ : LabVert n ⊕ SelVert S) = .inr ⟨a, v⟩) : u.1 = v.1 :=
  congrArg (fun w : SelVert S ↦ w.2.1) (Sum.inr.inj h)

private theorem selBetaMin_congr {n : ℕ} {T : CayleyTree n} {S₁ S₂ : Sel T} {p : LabVert n}
    {P₁ P₂ : LabVert n → Prop} (hA₁ : ∃ b ∈ S₁.1 p, P₁ b) (hA₂ : ∃ b ∈ S₂.1 p, P₂ b)
    (heq : ∀ x, (x ∈ S₁.1 p ∧ P₁ x) ↔ (x ∈ S₂.1 p ∧ P₂ x)) :
    (selBetaMin (S := S₁) P₁ hA₁).1 = (selBetaMin (S := S₂) P₂ hA₂).1 :=
  have ⟨⟨h1a, _⟩, h1m⟩ := selBetaMin_spec P₁ hA₁; have ⟨⟨h2a, _⟩, h2m⟩ := selBetaMin_spec P₂ hA₂
  have h1' := (heq _).mp ⟨h1a, ‹_›⟩; have h2' := (heq _).mpr ⟨h2a, ‹_›⟩
  T.beta_injOn_improperChildren p (S₁.2 p h1a) (S₂.2 p h2a)
    (le_antisymm (h1m _ h2'.1 h2'.2) (h2m _ h1'.1 h1'.2))

private theorem selBetaMax_congr {n : ℕ} {T : CayleyTree n} {S₁ S₂ : Sel T} {p : LabVert n}
    {P₁ P₂ : LabVert n → Prop} (hA₁ : ∃ b ∈ S₁.1 p, P₁ b) (hA₂ : ∃ b ∈ S₂.1 p, P₂ b)
    (heq : ∀ x, (x ∈ S₁.1 p ∧ P₁ x) ↔ (x ∈ S₂.1 p ∧ P₂ x)) :
    (selBetaMax (S := S₁) P₁ hA₁).1 = (selBetaMax (S := S₂) P₂ hA₂).1 :=
  have ⟨⟨h1a, _⟩, h1m⟩ := selBetaMax_spec P₁ hA₁; have ⟨⟨h2a, _⟩, h2m⟩ := selBetaMax_spec P₂ hA₂
  have h1' := (heq _).mp ⟨h1a, ‹_›⟩; have h2' := (heq _).mpr ⟨h2a, ‹_›⟩
  T.beta_injOn_improperChildren p (S₁.2 p h1a) (S₂.2 p h2a)
    (le_antisymm (h2m _ h1'.1 h1'.2) (h1m _ h2'.1 h2'.2))

private theorem beta_le_of_attachAt_eq_inr {n : ℕ} {T : CayleyTree n} (S : Sel T)
    {a b c : LabVert n} (hb : b ∈ S.1 a) (h : attachAt S a (T.beta c) = .inr ⟨a, b, hb⟩) :
    T.beta c ≤ T.beta b := by
  by_cases hA : ∃ x ∈ S.1 a, T.beta c ≤ T.beta x
  · rw [attachAt_pos S a (T.beta c) hA] at h
    simpa [selVert_val_eq h] using (selBetaMin_spec (fun x ↦ T.beta c ≤ T.beta x) hA).1.2
  · rw [attachAt_neg S a (T.beta c) hA] at h; cases h

private def phiProj {n : ℕ} {T : CayleyTree n} (S : Sel T) : LabVert n ⊕ SelVert S → LabVert n
  | .inl c => c | .inr ⟨c, _⟩ => c

private theorem phiProj_chainTop {n : ℕ} {T : CayleyTree n} (S : Sel T) (d : LabVert n) :
    phiProj S (chainTop S d) = d := by
  by_cases h : ∃ b ∈ S.1 d, True <;> [rw [chainTop_pos S h]; rw [chainTop_neg S h]] <;> rfl

private theorem phiProj_attachAt {n : ℕ} {T : CayleyTree n} (S : Sel T) (p : LabVert n) (m : ℕ) :
    phiProj S (attachAt S p m) = p := by
  by_cases hA : ∃ b ∈ S.1 p, m ≤ T.beta b <;>
    [rw [attachAt_pos S p m hA]; rw [attachAt_neg S p m hA]] <;> rfl

private theorem phiProj_phiParent_step {n : ℕ} {T : CayleyTree n} (S : Sel T) :
    ∀ w : LabVert n ⊕ SelVert S, phiProj S (phiParent S w) = phiProj S w ∨
      phiProj S (phiParent S w) = T.isTree.treeParent T.root (phiProj S w)
  | .inl c => by
    by_cases hcr : c = T.root; · subst hcr; rw [phiParent_inl_root]; exact Or.inl rfl
    · by_cases hSc : ∃ b ∈ S.1 c, True <;>
        [rw [phiParent_inl_pos S hcr hSc]; rw [phiParent_inl_neg S hcr hSc, phiProj_attachAt]] <;>
        simp [phiProj, T.parent_def]
  | .inr ⟨c, b, hb⟩ => by
    by_cases hA : ∃ b' ∈ S.1 c, T.beta b' < T.beta b <;>
      [rw [phiParent_inr_pos S hb hA]; rw [phiParent_inr_neg S hb hA, phiProj_attachAt]] <;>
      simp [phiProj, T.parent_def]

private theorem phiParent_chainTop {n : ℕ} {T : CayleyTree n} (S : Sel T) {d : LabVert n}
    (hd : d ≠ T.root) : phiParent S (chainTop S d) = attachAt S (T.parent d) (T.beta d) := by
  by_cases hSd : ∃ b ∈ S.1 d, True
  · rw [chainTop_pos S hSd]; obtain ⟨⟨hm1, _⟩, hmin⟩ := selBetaMin_spec (fun _ ↦ True) hSd
    rw [phiParent_inr_neg S hm1 fun ⟨x, hx, _⟩ ↦ by have := hmin x hx trivial; omega]
  · rw [chainTop_neg S hSd, phiParent_inl_neg S hd hSd]

private theorem ne_root_of_mem_sel {n : ℕ} {T : CayleyTree n} {S : Sel T} {a b : LabVert n}
    (hb : b ∈ S.1 a) : a ≠ rootVert T.one_le := fun h ↦ by
  have ha : a = T.root := h; rw [ha, S.apply_root] at hb; exact Finset.notMem_empty b hb

private theorem eq_chainTop_of_phiParent_eq_inl {n : ℕ} {T : CayleyTree n} (S : Sel T)
    {v : LabVert n ⊕ SelVert S} {p : LabVert n} (hv_root : v ≠ .inl (rootVert T.one_le))
    (hp : phiParent S v = .inl p) :
    T.parent (phiProj S v) = p ∧ phiProj S v ≠ T.root ∧ v = chainTop S (phiProj S v) ∧
      ¬ ∃ b ∈ S.1 p, T.beta (phiProj S v) ≤ T.beta b := by
  have hatt : ∀ c, attachAt S (T.parent c) (T.beta c) = .inl p →
      T.parent c = p ∧ ¬ ∃ b ∈ S.1 p, T.beta c ≤ T.beta b := fun c h ↦ by
    by_cases hA : ∃ b ∈ S.1 (T.parent c), T.beta c ≤ T.beta b
    · rw [attachAt_pos S _ _ hA] at h; cases h
    · rw [attachAt_neg S _ _ hA] at h; obtain rfl := Sum.inl.inj h; exact ⟨rfl, hA⟩
  rcases v with c | ⟨c, b, hb⟩
  · have hcr : c ≠ T.root := fun h ↦ hv_root (congrArg Sum.inl h)
    by_cases hSc : ∃ b ∈ S.1 c, True
    · rw [phiParent_inl_pos S hcr hSc] at hp; cases hp
    · rw [phiParent_inl_neg S hcr hSc] at hp; obtain ⟨hpar, hnone⟩ := hatt c hp
      exact ⟨hpar, hcr, (chainTop_neg S hSc).symm, hnone⟩
  · have hSc : ∃ b' ∈ S.1 c, True := ⟨b, hb, trivial⟩
    by_cases hA : ∃ b' ∈ S.1 c, T.beta b' < T.beta b
    · rw [phiParent_inr_pos S hb hA] at hp; cases hp
    · rw [phiParent_inr_neg S hb hA] at hp; obtain ⟨hpar, hnone⟩ := hatt c hp
      have hmin := selBetaMin_eq_of (S := S) (fun _ ↦ True) hSc hb trivial
        fun x hx _ ↦ not_lt.mp fun hlt ↦ hA ⟨x, hx, hlt⟩
      exact ⟨hpar, ne_root_of_mem_sel hb, by dsimp [phiProj]; rw [chainTop_pos S hSc, hmin], hnone⟩

/-- Unique child of `(.inr ⟨a, b, hb⟩)` in the `a`-chain inside `rawPhi S`, namely the next
larger element of `S.1 a` if one exists, or `.inl a` otherwise. -/
noncomputable def phiChainNext {n : ℕ} {T : CayleyTree n} (S : Sel T) (a b : LabVert n) :
    LabVert n ⊕ SelVert S := by
  classical
  exact
    if hgt : ∃ b' ∈ S.1 a, T.beta b < T.beta b' then
      .inr ⟨a, selBetaMin (fun y ↦ T.beta b < T.beta y) hgt⟩
    else .inl a

theorem phiChainNext_pos {n : ℕ} {T : CayleyTree n} (S : Sel T) {a b : LabVert n}
    (hgt : ∃ b' ∈ S.1 a, T.beta b < T.beta b') :
    phiChainNext S a b = .inr ⟨a, selBetaMin (fun y ↦ T.beta b < T.beta y) hgt⟩ := by
  classical dsimp only [phiChainNext]; rw [dite_eq_left hgt]

theorem phiChainNext_neg {n : ℕ} {T : CayleyTree n} (S : Sel T) {a b : LabVert n}
    (hgt : ¬ ∃ b' ∈ S.1 a, T.beta b < T.beta b') : phiChainNext S a b = .inl a := by
  classical dsimp only [phiChainNext]; rw [dite_eq_right hgt]

private theorem phiChainNext_ne_root {n : ℕ} {T : CayleyTree n} (S : Sel T) {a b : LabVert n}
    (hb : b ∈ S.1 a) : phiChainNext S a b ≠ .inl (rootVert T.one_le) := by
  by_cases hgt : ∃ b' ∈ S.1 a, T.beta b < T.beta b'
  · rw [phiChainNext_pos S hgt]; simp
  · rw [phiChainNext_neg S hgt]; exact fun h ↦ ne_root_of_mem_sel hb (Sum.inl.inj h)

private theorem phiParent_phiChainNext {n : ℕ} {T : CayleyTree n} (S : Sel T) {a b : LabVert n}
    (hb : b ∈ S.1 a) : phiParent S (phiChainNext S a b) = .inr ⟨a, b, hb⟩ := by
  by_cases hgt : ∃ b' ∈ S.1 a, T.beta b < T.beta b'
  · rw [phiChainNext_pos S hgt]; let b' := selBetaMin (fun y ↦ T.beta b < T.beta y) hgt
    obtain ⟨⟨_, hb'_lt⟩, hb'_min⟩ := selBetaMin_spec (fun y ↦ T.beta b < T.beta y) hgt
    have hAb : ∃ x ∈ S.1 a, T.beta x < T.beta b'.1 := ⟨b, hb, hb'_lt⟩
    rw [phiParent_inr_pos S b'.2 hAb, selBetaMax_eq_of _ hAb hb hb'_lt fun x hx1 hx2 ↦
      not_lt.mp fun hlt ↦ not_le.mpr hx2 (hb'_min x hx1 hlt)]
  · rw [phiChainNext_neg S hgt]; have hSa : ∃ x ∈ S.1 a, True := ⟨b, hb, trivial⟩
    rw [phiParent_inl_pos S (ne_root_of_mem_sel hb) hSa,
      selBetaMax_eq_of _ hSa hb trivial fun x hx _ ↦ not_lt.mp fun hlt ↦ hgt ⟨x, hx, hlt⟩]

private theorem exists_rawPhiEquiv_inr {n : ℕ} {T : CayleyTree n} (S : Sel T) (w : SelVert S) :
    ∃ k : Fin (rawPhi S).unl, rawPhiEquiv S (.inr w) = .inr k := by
  rcases h : rawPhiEquiv S (.inr w) with i | k
  · exact absurd ((rawPhiEquiv S).injective (h.trans (rawPhiEquiv_inl S i).symm)) (by simp)
  · exact ⟨k, rfl⟩

/-- Bijection between `SelVert S` and `Fin (rawPhi S).unl` induced by `rawPhiEquiv S`. -/
noncomputable def rawPhiUnlEquiv {n : ℕ} {T : CayleyTree n} (S : Sel T) :
    SelVert S ≃ Fin (rawPhi S).unl :=
  have hsymm : ∀ k : Fin (rawPhi S).unl, ∃ w, (rawPhiEquiv S).symm (.inr k) = .inr w := fun k ↦ by
    rcases h : (rawPhiEquiv S).symm (.inr k) with i | w
    · exact absurd ((rawPhiEquiv S).symm.injective (h.trans (rawPhiEquiv_symm_inl S i).symm))
        (by simp)
    · exact ⟨w, rfl⟩
  { toFun := fun w ↦ (exists_rawPhiEquiv_inr S w).choose
    invFun := fun k ↦ (hsymm k).choose
    left_inv := fun w ↦ Sum.inr.inj <| by
      rw [← (hsymm _).choose_spec, ← (exists_rawPhiEquiv_inr S w).choose_spec,
        Equiv.symm_apply_apply]
    right_inv := fun k ↦ Sum.inr.inj <| by
      rw [← (exists_rawPhiEquiv_inr S _).choose_spec, ← (hsymm k).choose_spec,
        Equiv.apply_symm_apply] }

@[simp] theorem rawPhiEquiv_inr {n : ℕ} {T : CayleyTree n} (S : Sel T) (w : SelVert S) :
    rawPhiEquiv S (.inr w) = .inr (rawPhiUnlEquiv S w) :=
  (exists_rawPhiEquiv_inr S w).choose_spec

private theorem rawPhi_mem_children_inr_iff {n : ℕ} {T : CayleyTree n} (S : Sel T)
    {a b : LabVert n} (hb : b ∈ S.1 a) (v : LabVert n ⊕ SelVert S) :
    rawPhiEquiv S v ∈ (rawPhi S).children (rawPhiEquiv S (.inr ⟨a, b, hb⟩)) ↔
      v = phiChainNext S a b ∨
        ∃ c ∈ T.children a, attachAt S a (T.beta c) = .inr ⟨a, b, hb⟩ ∧ v = chainTop S c := by
  rw [rawPhi_mem_children_iff]; constructor
  · rintro ⟨hv_root, hpar⟩
    have hatt : ∀ c, c ≠ T.root → attachAt S (T.parent c) (T.beta c) = .inr ⟨a, b, hb⟩ →
        c ∈ T.children a ∧ attachAt S a (T.beta c) = .inr ⟨a, b, hb⟩ := fun c hcr ha ↦ by
      have hp : T.parent c = a := by
        have := congrArg (phiProj S) ha; rwa [phiProj_attachAt] at this
      exact ⟨(T.mem_children_iff).mpr
        (by rw [← hp, T.parent_def]; exact T.isTree.isChild_treeParent hcr), hp ▸ ha⟩
    rcases v with c | ⟨c, b₁, hb₁⟩
    · have hcr : c ≠ T.root := fun h ↦ hv_root (congrArg Sum.inl h)
      by_cases hSc : ∃ x ∈ S.1 c, True
      · rw [phiParent_inl_pos S hcr hSc] at hpar; obtain rfl : c = a := selVert_fst_eq hpar
        have hmax : (selBetaMax (fun _ ↦ True) hSc).1 = b := selVert_val_eq hpar
        exact Or.inl (phiChainNext_neg S fun ⟨b', hb', hlt⟩ ↦ by
          have := (selBetaMax_spec (fun _ ↦ True) hSc).2 b' hb' trivial
          rw [hmax] at this; omega).symm
      · rw [phiParent_inl_neg S hcr hSc] at hpar; obtain ⟨hc, ha⟩ := hatt c hcr hpar
        exact Or.inr ⟨c, hc, ha, (chainTop_neg S hSc).symm⟩
    · by_cases hA : ∃ b' ∈ S.1 c, T.beta b' < T.beta b₁
      · rw [phiParent_inr_pos S hb₁ hA] at hpar; obtain rfl : c = a := selVert_fst_eq hpar
        have hmax : (selBetaMax (fun b' ↦ T.beta b' < T.beta b₁) hA).1 = b := selVert_val_eq hpar
        have hlt_b : T.beta b < T.beta b₁ := by
          simpa [hmax] using (selBetaMax_spec (fun b' ↦ T.beta b' < T.beta b₁) hA).1.2
        have hgt : ∃ b' ∈ S.1 c, T.beta b < T.beta b' := ⟨b₁, hb₁, hlt_b⟩
        exact Or.inl (by rw [phiChainNext_pos S hgt, selBetaMin_eq_of (S := S)
          (fun y ↦ T.beta b < T.beta y) hgt hb₁ hlt_b fun y hy _ ↦ not_lt.mp fun hlt ↦ by
            have := (selBetaMax_spec (fun b' ↦ T.beta b' < T.beta b₁) hA).2 y hy hlt
            rw [hmax] at this; omega])
      · rw [phiParent_inr_neg S hb₁ hA] at hpar
        obtain ⟨hc, ha⟩ := hatt c (ne_root_of_mem_sel hb₁) hpar
        have hSc : ∃ x ∈ S.1 c, True := ⟨b₁, hb₁, trivial⟩
        have hmin := selBetaMin_eq_of (S := S) (fun _ ↦ True) hSc hb₁ trivial
          fun x hx _ ↦ not_lt.mp fun hlt ↦ hA ⟨x, hx, hlt⟩
        exact Or.inr ⟨c, hc, ha, by rw [chainTop_pos S hSc, hmin]⟩
  · rintro (rfl | ⟨c, hc_ch, ha_eq, rfl⟩)
    · exact ⟨phiChainNext_ne_root S hb, phiParent_phiChainNext S hb⟩
    · have hc := (T.mem_children_iff).mp hc_ch
      have hpar_c : T.parent c = a := T.isTree.isAncestor_treeParent_of_isChild hc
      refine ⟨fun h ↦ hc.ne_root ?_, by rw [phiParent_chainTop S hc.ne_root, hpar_c]; exact ha_eq⟩
      have h' := congrArg (phiProj S) h; rwa [phiProj_chainTop] at h'

private theorem beta_lt_phiChainNext {n : ℕ} {T : CayleyTree n} (S : Sel T) {a b : LabVert n}
    (hb : b ∈ S.1 a) : T.beta b < (rawPhi S).beta (rawPhiEquiv S (phiChainNext S a b)) := by
  let w := rawPhiEquiv S (phiChainNext S a b); let i := (rawPhi S).betaVert w
  obtain ⟨m, hm⟩ := (rawPhi_mem_descendants_iff S (phiChainNext S a b) (.inl i)).mp
    (by rw [rawPhiEquiv_inl]; exact (rawPhi S).inl_betaVert_mem_descendants w)
  let low : LabVert n ⊕ SelVert S → Prop
    | .inl x => x = a | .inr ⟨x, b', _⟩ => x = a ∧ T.beta b < T.beta b'
  have hatt : ∀ c, low (attachAt S (T.parent c) (T.beta c)) → T.beta b < T.beta c := fun c hc ↦ by
    by_cases hA : ∃ x ∈ S.1 (T.parent c), T.beta c ≤ T.beta x
    · rw [attachAt_pos S _ _ hA] at hc
      have hle_b := (selBetaMin_spec (fun x ↦ T.beta c ≤ T.beta x) hA).2 b (hc.1.symm ▸ hb)
      by_contra hle; have := hc.2; have := hle_b (not_lt.mp hle); omega
    · rw [attachAt_neg S _ _ hA] at hc
      by_contra hle; exact hA ⟨b, hc.symm ▸ hb, not_lt.mp hle⟩
  have hmain : ∀ m (v : LabVert n ⊕ SelVert S), (phiParent S)^[m] v = phiChainNext S a b →
      low v ∨ T.beta b < T.beta (phiProj S v) := fun m ↦ by
    induction m with
    | zero =>
      intro v hv; dsimp at hv; rw [hv]; refine Or.inl ?_
      by_cases hgt : ∃ b' ∈ S.1 a, T.beta b < T.beta b'
      · rw [phiChainNext_pos S hgt]
        exact ⟨rfl, (selBetaMin_spec (fun y ↦ T.beta b < T.beta y) hgt).1.2⟩
      · rw [phiChainNext_neg S hgt]
    | succ m ih =>
      intro v hv; rw [Function.iterate_succ_apply] at hv
      rcases ih (phiParent S v) hv with hv | hbeta
      · rcases v with c | ⟨c, b₀, hb₀⟩
        · by_cases hca : c = a; · exact Or.inl hca
          · right; by_cases hcr : c = T.root
            · subst c; rw [phiParent_inl_root] at hv; exact absurd hv (ne_root_of_mem_sel hb).symm
            · by_cases hSc : ∃ x ∈ S.1 c, True
              · rw [phiParent_inl_pos S hcr hSc] at hv; exact absurd hv.1 hca
              · rw [phiParent_inl_neg S hcr hSc] at hv; exact hatt c hv
        · by_cases hA : ∃ y ∈ S.1 c, T.beta y < T.beta b₀
          · rw [phiParent_inr_pos S hb₀ hA] at hv; have hca : c = a := hv.1; subst c
            exact Or.inl ⟨rfl, lt_trans hv.2
              (selBetaMax_spec (fun y ↦ T.beta y < T.beta b₀) hA).1.2⟩
          · rw [phiParent_inr_neg S hb₀ hA] at hv; exact Or.inr (hatt c hv)
      · right; rcases phiProj_phiParent_step S v with h | h; · rwa [← h]
        · have hle : T.beta (T.isTree.treeParent T.root (phiProj S v)) ≤ T.beta (phiProj S v) :=
            if hr : phiProj S v = T.root then by rw [hr, T.isTree.treeParent_root]
            else T.beta_le_of_mem_children
              ((T.mem_children_iff).mpr (T.isTree.isChild_treeParent hr))
          rw [h] at hbeta; exact lt_of_lt_of_le hbeta hle
  rcases hmain m (.inl i) hm with hlow | hbeta
  · have hia : i = a := hlow; exact (T.mem_improperChildren_iff.mp (S.2 i (hia ▸ hb))).2
  · exact lt_of_lt_of_le hbeta (T.beta_le_self i)

/-- The unique maximum-$\beta$ child of unlabelled vertex `k` corresponding to
`(a, b) ∈ SelVert S` in `rawPhi S` is `rawPhiEquiv S (phiChainNext S a b)`. -/
theorem rawPhi_maxBetaChild {n : ℕ} {T : CayleyTree n} (S : Sel T) {a b : LabVert n}
    (hb : b ∈ S.1 a) {k : Fin (rawPhi S).unl} (hk : rawPhiEquiv S (.inr ⟨a, b, hb⟩) = .inr k) :
    (rawPhi S).maxBetaChild k = rawPhiEquiv S (phiChainNext S a b) := by
  refine (rawPhi S).maxBetaChild_eq_of _
    (by rw [← hk]; exact (rawPhi_mem_children_inr_iff S hb _).mpr (Or.inl rfl)) fun w hw ↦ ?_
  obtain ⟨v, rfl⟩ := (rawPhiEquiv S).surjective w; rw [← hk, rawPhi_mem_children_inr_iff S hb] at hw
  rcases hw with rfl | ⟨c, _, ha_eq, rfl⟩
  · exact le_rfl
  · rw [rawPhi_beta_chainTop S c]
    exact (beta_le_of_attachAt_eq_inr S hb ha_eq).trans (beta_lt_phiChainNext S hb).le

/-- Second-largest $\beta$ characterization for an unlabelled vertex `k` corresponding to
`(a, b) ∈ SelVert S` in `rawPhi S`: deleting `(rawPhi S).maxBetaChild k` leaves a nonempty child
set whose maximum $\beta$ is `T.beta b` (attained at `rawPhiEquiv S (chainTop S b)`). -/
theorem rawPhi_secondMaxBeta_child {n : ℕ} {T : CayleyTree n} (S : Sel T) {a b : LabVert n}
    (hb : b ∈ S.1 a) {k : Fin (rawPhi S).unl} (hk : rawPhiEquiv S (.inr ⟨a, b, hb⟩) = .inr k) :
    (∃ w ∈ ((rawPhi S).children (.inr k)).erase ((rawPhi S).maxBetaChild k),
        (rawPhi S).beta w = T.beta b) ∧
      ∀ w ∈ ((rawPhi S).children (.inr k)).erase ((rawPhi S).maxBetaChild k),
        (rawPhi S).beta w ≤ T.beta b := by
  have hmax := rawPhi_maxBetaChild S hb hk
  have hatt_b : attachAt S a (T.beta b) = .inr ⟨a, b, hb⟩ := by
    have hA : ∃ x ∈ S.1 a, T.beta b ≤ T.beta x := ⟨b, hb, le_rfl⟩
    rw [attachAt_pos S a (T.beta b) hA, selBetaMin_eq_of _ hA hb le_rfl fun _ _ hle ↦ hle]
  have hw0_ch : rawPhiEquiv S (chainTop S b) ∈ (rawPhi S).children (.inr k) := by
    rw [← hk, rawPhi_mem_children_inr_iff S hb]
    exact Or.inr ⟨b, T.improperChildren_subset_children a (S.2 a hb), hatt_b, rfl⟩
  have hw0_ne : rawPhiEquiv S (chainTop S b) ≠ (rawPhi S).maxBetaChild k := fun heq ↦ by
    have hlt := beta_lt_phiChainNext S hb
    rw [← hmax, ← heq, rawPhi_beta_chainTop S b] at hlt; exact (lt_irrefl _) hlt
  refine ⟨⟨rawPhiEquiv S (chainTop S b), Finset.mem_erase.mpr ⟨hw0_ne, hw0_ch⟩,
    rawPhi_beta_chainTop S b⟩, fun w hw ↦ ?_⟩
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hw; obtain ⟨v, rfl⟩ := (rawPhiEquiv S).surjective w
  rw [← hk, rawPhi_mem_children_inr_iff S hb] at hmem
  rcases hmem with rfl | ⟨c, _, ha_eq, rfl⟩
  · exact absurd hmax.symm hne
  · rw [rawPhi_beta_chainTop S c]; exact beta_le_of_attachAt_eq_inr S hb ha_eq

private theorem rawGregTree_parent_mem_descendants {n : ℕ} (R : RawGregTree n)
    {u v : GregVert n R.unl} (hdesc : v ∈ R.descendants u) (hne : v ≠ u) :
    R.parent v ∈ R.descendants u := by
  have hv_root : v ≠ R.root := fun h ↦ hne <| by
    rw [h, R.mem_descendants_iff] at hdesc
    exact h.trans (R.isTree.isAncestor_root_iff.mp hdesc).symm
  rw [R.mem_descendants_iff, R.parent_def]; rw [R.mem_descendants_iff] at hdesc
  exact ((R.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hv_root).mp hdesc).resolve_left
    hne.symm

private theorem rawGregTree_mem_children_iff_parent_eq {n : ℕ} (R : RawGregTree n)
    {u v : GregVert n R.unl} : v ∈ R.children u ↔ v ≠ R.root ∧ R.parent v = u := by
  rw [R.mem_children_iff]
  refine ⟨fun h ↦ ⟨h.ne_root, R.isTree.isAncestor_treeParent_of_isChild h⟩, fun ⟨hv, hp⟩ ↦ ?_⟩
  rw [← R.isTree.treeParent_eq_iff hv, ← R.parent_def]; exact hp

private noncomputable def rawContractUnlift {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    (x : GregVert n R.unl) (hx : x ≠ .inr k) : GregVert n (rawContractUnl R k).unl :=
  Classical.choose (rawContractUnlLift_existsUnique_of_ne R k hx).exists

private theorem rawContractUnlLift_rawContractUnlift {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    (x : GregVert n R.unl) (hx : x ≠ .inr k) :
    rawContractUnlLift R k (rawContractUnlift R k x hx) = x :=
  Classical.choose_spec (rawContractUnlLift_existsUnique_of_ne R k hx).exists

private theorem rawContractUnlLift_parent_eq {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    {w : GregVert n (rawContractUnl R k).unl} (hw : w ≠ (rawContractUnl R k).root) :
    rawContractUnlLift R k ((rawContractUnl R k).parent w) =
      if rawContractUnlLift R k w = R.maxBetaChild k then R.parent (.inr k)
      else if R.parent (rawContractUnlLift R k w) = .inr k then R.maxBetaChild k
      else R.parent (rawContractUnlLift R k w) := by
  classical
  let R' := rawContractUnl R k; let x := rawContractUnlLift R k w
  let eff (q : GregVert n R'.unl) :=
    if rawContractUnlLift R k q = R.maxBetaChild k then .inr k else rawContractUnlLift R k q
  have hk_root : (.inr k : GregVert n R.unl) ≠ R.root := fun h ↦ by cases h
  have hj_mem := R.maxBetaChild_mem k; have hj_ch := (R.mem_children_iff).mp hj_mem
  have hpar_j : R.parent (R.maxBetaChild k) = .inr k :=
    R.isTree.isAncestor_treeParent_of_isChild hj_ch
  have hx_root : x ≠ R.root := fun h ↦ hw <| rawContractUnlLift_injective R k <| by
    change rawContractUnlLift R k w = rawContractUnlLift R k (.inl (rootVert R.one_le))
    rwa [rawContractUnlLift_inl, ← R.root_eq_inl]
  have hpar_desc : ∀ y : GregVert n R.unl, y ≠ R.root → y ∈ R.descendants (R.parent y) :=
    fun y hy ↦ (R.mem_descendants_iff).mpr
      (by rw [R.parent_def]; exact (R.isTree.isChild_treeParent hy).isAncestor)
  have hpar_ne : ∀ y : GregVert n R.unl, y ≠ R.root → R.parent y ≠ y := fun y hy ↦ by
    rw [R.parent_def]; exact R.graph.ne_of_adj (R.isTree.isChild_treeParent hy).adj
  have hpk_ne_j : R.parent (.inr k) ≠ R.maxBetaChild k := fun heq ↦ by
    have h1 := (R.isTree.isChild_treeParent hk_root).vertexLength_eq
    have h2 := hj_ch.vertexLength_eq; rw [← R.parent_def, heq] at h1; omega
  let t := if x = R.maxBetaChild k then R.parent (.inr k)
    else if R.parent x = .inr k then R.maxBetaChild k else R.parent x
  have ht_ne_k : t ≠ .inr k := by
    dsimp [t]; split_ifs with h1 h2; exacts [hpar_ne _ hk_root, hj_ch.ne.symm, h2]
  let u := rawContractUnlift R k t ht_ne_k
  have hu_lift : rawContractUnlLift R k u = t := rawContractUnlLift_rawContractUnlift R k t ht_ne_k
  have hu_w : R'.parent w = u := by
    have hc := R'.isTree.isChild_treeParent hw
    refine R'.isTree.isAncestor_antisymm ((R'.mem_descendants_iff).mp ?_) ?_
    · have hz' : x ∈ R.descendants (eff (R'.parent w)) := by
        have hp : w ∈ R'.descendants (R'.parent w) :=
          (R'.mem_descendants_iff).mpr (by rw [R'.parent_def]; exact hc.isAncestor)
        rw [rawContractUnl_mem_descendants_iff] at hp; dsimp [eff]; split_ifs at hp ⊢ <;> exact hp
      have hy_ne_x : rawContractUnlLift R k (R'.parent w) ≠ x := fun h ↦
        R'.graph.ne_of_adj hc.adj
          (by rw [← R'.parent_def]; exact rawContractUnlLift_injective R k h)
      have heff_ne_x : eff (R'.parent w) ≠ x := by
        dsimp [eff]; split_ifs <;> [exact (rawContractUnlLift_ne R k w).symm; exact hy_ne_x]
      have hpx := rawGregTree_parent_mem_descendants R hz' heff_ne_x.symm
      rw [rawContractUnl_mem_descendants_iff, hu_lift]
      suffices hg : t ∈ R.descendants (eff (R'.parent w)) by
        dsimp [eff] at hg; split_ifs at hg ⊢ <;> exact hg
      dsimp [t]; split_ifs with h1 h2
      · exact rawGregTree_parent_mem_descendants R (((congrArg R.parent h1).trans hpar_j) ▸ hpx)
          (by dsimp [eff]; rw [ite_eq_right (h1 ▸ hy_ne_x)]
              exact (rawContractUnlLift_ne R k _).symm)
      · exact R.descendants_subset_of_mem_descendants (h2 ▸ hpx)
          (R.descendants_subset_of_mem_children hj_mem (R.self_mem_descendants _))
      · exact hpx
    · have hu_ne : u ≠ w := fun heq ↦ by
        have htx : t = x := hu_lift ▸ congrArg (rawContractUnlLift R k) heq
        dsimp [t] at htx; split_ifs at htx with h1 h2
        exacts [hpk_ne_j (htx.trans h1), h1 htx.symm, hpar_ne _ hx_root htx]
      refine (R'.mem_descendants_iff).mp (rawGregTree_parent_mem_descendants R' ?_ hu_ne.symm)
      have hj_d := R.descendants_subset_of_mem_children hj_mem (R.self_mem_descendants _)
      rw [rawContractUnl_mem_descendants_iff, hu_lift]
      by_cases h1 : x = R.maxBetaChild k
      · simp only [t, ite_eq_left h1, ite_eq_right hpk_ne_j]
        exact R.descendants_subset_of_mem_descendants (hpar_desc _ hk_root)
          (show x ∈ _ from h1 ▸ hj_d)
      · by_cases h2 : R.parent x = .inr k
        · simp only [t, ite_eq_right h1, ite_eq_left h2]; exact h2 ▸ hpar_desc x hx_root
        · simp only [t, ite_eq_right h1, ite_eq_right h2]; split_ifs with hpj
          exacts [R.descendants_subset_of_mem_descendants (hpj ▸ hj_d) (hpar_desc x hx_root),
            hpar_desc x hx_root]
  rw [hu_w, hu_lift]

private theorem rawContractUnlLift_parent_eq_other {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    {w : GregVert n (rawContractUnl R k).unl} (hw : w ≠ (rawContractUnl R k).root)
    (h2 : R.parent (rawContractUnlLift R k w) ≠ .inr k) :
    rawContractUnlLift R k ((rawContractUnl R k).parent w) =
      R.parent (rawContractUnlLift R k w) := by
  have h1 : rawContractUnlLift R k w ≠ R.maxBetaChild k := fun h ↦ h2 <|
    h ▸ R.isTree.isAncestor_treeParent_of_isChild ((R.mem_children_iff).mp (R.maxBetaChild_mem k))
  rw [rawContractUnlLift_parent_eq R k hw, ite_eq_right h1, ite_eq_right h2]

private def selVertEraseLift {n : ℕ} {T : CayleyTree n} (S : Sel T) (a b : LabVert n) :
    (LabVert n ⊕ SelVert (S.erase a b)) → (LabVert n ⊕ SelVert S)
  | .inl i => .inl i | .inr ⟨x, y, hy⟩ => .inr ⟨x, y, mem_erase_of_mem hy⟩

private theorem selVertEraseLift_inr_eq {n : ℕ} {T : CayleyTree n} (S : Sel T)
    {a b c y₁ y₂ : LabVert n} {h₁ : y₁ ∈ (S.erase a b).1 c} {h₂ : y₂ ∈ S.1 c} (heq : y₁ = y₂) :
    selVertEraseLift S a b (.inr ⟨c, y₁, h₁⟩) = .inr ⟨c, y₂, h₂⟩ := by subst heq; rfl

private theorem selVertEraseLift_ne {n : ℕ} {T : CayleyTree n} (S : Sel T) {a b : LabVert n}
    (hb : b ∈ S.1 a) : ∀ v, selVertEraseLift S a b v ≠ .inr ⟨a, b, hb⟩
  | .inl _ => by simp [selVertEraseLift]
  | .inr ⟨x, y, hy⟩ => fun heq ↦ by
    have hxa := selVert_fst_eq heq; have hyb : y = b := selVert_val_eq heq
    rw [hxa, hyb, mem_erase_self_iff] at hy; exact hy.1 rfl

private theorem selVertEraseLift_injective {n : ℕ} {T : CayleyTree n} (S : Sel T)
    (a b : LabVert n) : Function.Injective (selVertEraseLift S a b)
  | .inl _, .inl _, h => congrArg Sum.inl (Sum.inl.inj h)
  | .inl _, .inr _, h | .inr _, .inl _, h => by cases h
  | .inr ⟨_, _, _⟩, .inr ⟨_, _, _⟩, h => by
    have := selVert_fst_eq h; have := selVert_val_eq h; subst_vars; rfl

private def selVertEraseUnlift {n : ℕ} {T : CayleyTree n} (S : Sel T) {a b : LabVert n}
    (hb : b ∈ S.1 a) (u : LabVert n ⊕ SelVert S) (hu : u ≠ .inr ⟨a, b, hb⟩) :
    LabVert n ⊕ SelVert (S.erase a b) := match u with
  | .inl i => .inl i
  | .inr ⟨x, y, hy⟩ => .inr ⟨x, y, if hxa : x = a then
      hxa ▸ mem_erase_self_iff.mpr ⟨fun h ↦ hu <| by subst hxa h; rfl, hxa ▸ hy⟩
    else (mem_erase_ne_iff hxa).mpr hy⟩

private theorem selVertEraseLift_unlift {n : ℕ} {T : CayleyTree n} (S : Sel T) {a b : LabVert n}
    (hb : b ∈ S.1 a) (u : LabVert n ⊕ SelVert S) (hu : u ≠ .inr ⟨a, b, hb⟩) :
    selVertEraseLift S a b (selVertEraseUnlift S hb u hu) = u := by
  rcases u with _ | ⟨_, _, _⟩ <;> rfl

private theorem selVertEraseUnlift_lift {n : ℕ} {T : CayleyTree n} (S : Sel T) {a b : LabVert n}
    (hb : b ∈ S.1 a) (v : LabVert n ⊕ SelVert (S.erase a b)) :
    selVertEraseUnlift S hb (selVertEraseLift S a b v) (selVertEraseLift_ne S hb v) = v :=
  selVertEraseLift_injective S a b (selVertEraseLift_unlift S hb _ _)

private theorem selBetaMax_erase {n : ℕ} {T : CayleyTree n} {S : Sel T} {a b p : LabVert n}
    {P : LabVert n → Prop} (hA : ∃ z ∈ S.1 p, P z)
    (hne : p = a → (selBetaMax (S := S) P hA).1 ≠ b) :
    ∃ hA' : ∃ z ∈ (S.erase a b).1 p, P z,
      (selBetaMax (S := S.erase a b) P hA').1 = (selBetaMax (S := S) P hA).1 := by
  obtain ⟨⟨hS, hP⟩, hmax⟩ := selBetaMax_spec (S := S) P hA
  have hm : (selBetaMax (S := S) P hA).1 ∈ (S.erase a b).1 p :=
    if hpa : p = a then hpa ▸ mem_erase_self_iff.mpr ⟨hne hpa, hpa ▸ hS⟩
    else (mem_erase_ne_iff hpa).mpr hS
  exact ⟨⟨_, hm, hP⟩, congrArg Subtype.val (selBetaMax_eq_of _ ⟨_, hm, hP⟩ hm hP
    fun x hx hPx ↦ hmax x (mem_erase_of_mem hx) hPx)⟩

private theorem selBetaMin_erase {n : ℕ} {T : CayleyTree n} {S : Sel T} {a b p : LabVert n}
    {P : LabVert n → Prop} (hA : ∃ z ∈ S.1 p, P z)
    (hne : p = a → (selBetaMin (S := S) P hA).1 ≠ b) :
    ∃ hA' : ∃ z ∈ (S.erase a b).1 p, P z,
      (selBetaMin (S := S.erase a b) P hA').1 = (selBetaMin (S := S) P hA).1 := by
  obtain ⟨⟨hS, hP⟩, hmin⟩ := selBetaMin_spec (S := S) P hA
  have hm : (selBetaMin (S := S) P hA).1 ∈ (S.erase a b).1 p :=
    if hpa : p = a then hpa ▸ mem_erase_self_iff.mpr ⟨hne hpa, hpa ▸ hS⟩
    else (mem_erase_ne_iff hpa).mpr hS
  exact ⟨⟨_, hm, hP⟩, congrArg Subtype.val (selBetaMin_eq_of _ ⟨_, hm, hP⟩ hm hP
    fun x hx hPx ↦ hmin x (mem_erase_of_mem hx) hPx)⟩

private theorem selVertEraseLift_chainTop_ne {n : ℕ} {T : CayleyTree n} (S : Sel T)
    {a b c : LabVert n} (hca : c ≠ a) :
    selVertEraseLift S a b (chainTop (S.erase a b) c) = chainTop S c := by
  by_cases hSc : ∃ x ∈ S.1 c, True
  · obtain ⟨hSc', hmin'⟩ := selBetaMin_erase hSc fun h ↦ absurd h hca
    rw [chainTop_pos S hSc, chainTop_pos (S.erase a b) hSc']; exact selVertEraseLift_inr_eq S hmin'
  · rw [chainTop_neg S hSc,
      chainTop_neg (S.erase a b) fun ⟨x, hx, _⟩ ↦ hSc ⟨x, mem_erase_of_mem hx, trivial⟩]; rfl

private theorem selVertEraseLift_attachAt_pos {n : ℕ} {T : CayleyTree n} (S : Sel T)
    {a b : LabVert n} (hb : b ∈ S.1 a) (m : ℕ) (heq : attachAt S a m = .inr ⟨a, b, hb⟩) :
    selVertEraseLift S a b (attachAt (S.erase a b) a m) = phiChainNext S a b := by
  have hA : ∃ x ∈ S.1 a, m ≤ T.beta x := by
    by_contra h; rw [attachAt_neg S a m h] at heq; cases heq
  rw [attachAt_pos S a m hA] at heq; have hsel := selVert_val_eq heq
  have hmin_b : ∀ x ∈ S.1 a, m ≤ T.beta x → T.beta b ≤ T.beta x := fun x hx hmx ↦ by
    have := (selBetaMin_spec (fun x ↦ m ≤ T.beta x) hA).2 x hx hmx; rwa [hsel] at this
  have hmb : m ≤ T.beta b := by simpa [hsel] using (selBetaMin_spec (fun x ↦ m ≤ T.beta x) hA).1.2
  by_cases hgt : ∃ b' ∈ S.1 a, T.beta b < T.beta b'
  · have ⟨b', hb', hlt⟩ := hgt
    have hA' : ∃ x ∈ (S.erase a b).1 a, m ≤ T.beta x :=
      ⟨b', mem_erase_self_iff.mpr ⟨fun h ↦ ne_of_lt hlt (congrArg T.beta h.symm), hb'⟩, by omega⟩
    rw [attachAt_pos (S.erase a b) a m hA', phiChainNext_pos S hgt]
    refine selVertEraseLift_inr_eq S (selBetaMin_congr hA' hgt fun x ↦ ?_); rw [mem_erase_self_iff]
    exact ⟨fun ⟨⟨hne, hx⟩, hmx⟩ ↦
        ⟨hx, lt_of_le_of_ne (hmin_b x hx hmx) (beta_ne_of_ne hb hx hne).symm⟩,
      fun ⟨hx, hbx⟩ ↦ ⟨⟨fun h ↦ ne_of_lt hbx (congrArg T.beta h.symm), hx⟩, by omega⟩⟩
  · have hA' : ¬ ∃ x ∈ (S.erase a b).1 a, m ≤ T.beta x := fun ⟨x, hx, hmx⟩ ↦
      let ⟨hne, hx⟩ := mem_erase_self_iff.mp hx
      hgt ⟨x, hx, lt_of_le_of_ne (hmin_b x hx hmx) (beta_ne_of_ne hb hx hne).symm⟩
    rw [attachAt_neg (S.erase a b) a m hA', phiChainNext_neg S hgt]; rfl

private theorem selVertEraseLift_attachAt_neg {n : ℕ} {T : CayleyTree n} (S : Sel T)
    {a b : LabVert n} (hb : b ∈ S.1 a) (p : LabVert n) (m : ℕ)
    (hne : attachAt S p m ≠ .inr ⟨a, b, hb⟩) :
    selVertEraseLift S a b (attachAt (S.erase a b) p m) = attachAt S p m := by
  by_cases hA : ∃ x ∈ S.1 p, m ≤ T.beta x
  · rw [attachAt_pos S p m hA] at hne ⊢
    obtain ⟨hA', hmin'⟩ := selBetaMin_erase (a := a) (b := b) (p := p) hA fun hpa h ↦ hne <| by
      refine congrArg Sum.inr (Sigma.ext hpa ?_)
      subst hpa; exact heq_of_eq (Subtype.ext h)
    rw [attachAt_pos (S.erase a b) p m hA']; exact selVertEraseLift_inr_eq S hmin'
  · rw [attachAt_neg S p m hA, attachAt_neg (S.erase a b) p m
      fun ⟨x, hx, hmx⟩ ↦ hA ⟨x, mem_erase_of_mem hx, hmx⟩]; rfl

private theorem selVertEraseLift_phiParent_eq_next {n : ℕ} {T : CayleyTree n} (S : Sel T)
    {a b : LabVert n} (hb : b ∈ S.1 a) (v : LabVert n ⊕ SelVert (S.erase a b))
    (h1 : selVertEraseLift S a b v = phiChainNext S a b) :
    selVertEraseLift S a b (phiParent (S.erase a b) v) = phiParent S (.inr ⟨a, b, hb⟩) := by
  let S' := S.erase a b; have ha_root := ne_root_of_mem_sel hb
  have hatt_ne : attachAt S (T.parent a) (T.beta a) ≠ .inr ⟨a, b, hb⟩ := fun h ↦ by
    have := congrArg (phiProj S) h; rw [phiProj_attachAt, T.parent_def] at this
    exact T.graph.ne_of_adj (T.isTree.isChild_treeParent ha_root).adj this
  by_cases hgt : ∃ b' ∈ S.1 a, T.beta b < T.beta b'
  · rw [phiChainNext_pos S hgt] at h1; rcases v with c | ⟨c, y, hy'⟩
    · cases h1
    · obtain rfl : c = a := selVert_fst_eq h1
      have hy_val : y = (selBetaMin (fun z ↦ T.beta b < T.beta z) hgt).1 := selVert_val_eq h1
      obtain ⟨⟨_, hby⟩, hy_min⟩ := selBetaMin_spec (fun z ↦ T.beta b < T.beta z) hgt
      rw [← hy_val] at hby hy_min
      have hzb_lt : ∀ z ∈ S'.1 c, T.beta z < T.beta y → T.beta z < T.beta b := fun z hz hzy ↦ by
        obtain ⟨hzb, hzS⟩ := mem_erase_self_iff.mp hz; by_contra hle
        have := hy_min z hzS (lt_of_le_of_ne (not_lt.mp hle) (beta_ne_of_ne hb hzS hzb).symm)
        omega
      by_cases hAb : ∃ z ∈ S.1 c, T.beta z < T.beta b
      · have ⟨z₀, hz₀, hlt⟩ := hAb
        have hA' : ∃ z ∈ S'.1 c, T.beta z < T.beta y := ⟨z₀, mem_erase_self_iff.mpr
          ⟨fun h ↦ ne_of_lt hlt (congrArg T.beta h), hz₀⟩, by omega⟩
        rw [phiParent_inr_pos S hb hAb, phiParent_inr_pos S' hy' hA']
        refine selVertEraseLift_inr_eq S (selBetaMax_congr hA' hAb fun z ↦ ?_)
        exact ⟨fun ⟨hz, hzy⟩ ↦ ⟨mem_erase_of_mem hz, hzb_lt z hz hzy⟩, fun ⟨hzS, hzb⟩ ↦
          ⟨mem_erase_self_iff.mpr ⟨fun h ↦ ne_of_lt hzb (congrArg T.beta h), hzS⟩, by omega⟩⟩
      · rw [phiParent_inr_neg S hb hAb, phiParent_inr_neg S' hy'
          fun ⟨z, hz, hzy⟩ ↦ hAb ⟨z, mem_erase_of_mem hz, hzb_lt z hz hzy⟩]
        exact selVertEraseLift_attachAt_neg S hb _ _ hatt_ne
  · rw [phiChainNext_neg S hgt] at h1; rcases v with c | ⟨_, _, _⟩; swap; · cases h1
    obtain rfl : c = a := Sum.inl.inj h1
    by_cases hAb : ∃ b' ∈ S.1 c, T.beta b' < T.beta b
    · have ⟨z, hz, hlt⟩ := hAb
      have hSc' : ∃ x ∈ S'.1 c, True :=
        ⟨z, mem_erase_self_iff.mpr ⟨fun h ↦ ne_of_lt hlt (congrArg T.beta h), hz⟩, trivial⟩
      rw [phiParent_inr_pos S hb hAb, phiParent_inl_pos S' ha_root hSc']
      refine selVertEraseLift_inr_eq S (selBetaMax_congr hSc' hAb fun x ↦ ?_)
      rw [mem_erase_self_iff]
      exact ⟨fun ⟨⟨hne, hxS⟩, _⟩ ↦ ⟨hxS, lt_of_le_of_ne
          (not_lt.mp fun hlt ↦ hgt ⟨x, hxS, hlt⟩) (beta_ne_of_ne hb hxS hne)⟩,
        fun ⟨hxS, hlt⟩ ↦ ⟨⟨fun h ↦ ne_of_lt hlt (congrArg T.beta h), hxS⟩, trivial⟩⟩
    · have hSc' : ¬ ∃ x ∈ S'.1 c, True := fun ⟨x, hx, _⟩ ↦
        let ⟨hne, hxS⟩ := mem_erase_self_iff.mp hx
        hne (T.beta_injOn_improperChildren c (S.2 c hxS) (S.2 c hb) (le_antisymm
          (not_lt.mp fun hlt ↦ hgt ⟨x, hxS, hlt⟩) (not_lt.mp fun hlt ↦ hAb ⟨x, hxS, hlt⟩)))
      rw [phiParent_inr_neg S hb hAb, phiParent_inl_neg S' ha_root hSc']
      exact selVertEraseLift_attachAt_neg S hb _ _ hatt_ne

private theorem selVertEraseLift_phiParent_eq_target {n : ℕ} {T : CayleyTree n} (S : Sel T)
    {a b : LabVert n} (hb : b ∈ S.1 a) (v : LabVert n ⊕ SelVert (S.erase a b))
    (h1 : selVertEraseLift S a b v ≠ phiChainNext S a b)
    (h2 : phiParent S (selVertEraseLift S a b v) = .inr ⟨a, b, hb⟩) :
    selVertEraseLift S a b (phiParent (S.erase a b) v) = phiChainNext S a b := by
  have hu_root : selVertEraseLift S a b v ≠ .inl (rootVert T.one_le) := fun h ↦ by
    rw [h, phiParent_root] at h2; cases h2
  rcases (rawPhi_mem_children_inr_iff S hb _).mp
      ((rawPhi_mem_children_iff S (.inr ⟨a, b, hb⟩) _).mpr ⟨hu_root, h2⟩) with
    hnext | ⟨c, hc_ch, ha_eq, hu_ct⟩
  · exact absurd hnext h1
  · have hc := (T.mem_children_iff).mp hc_ch
    have hpar_c : T.parent c = a := T.isTree.isAncestor_treeParent_of_isChild hc
    have hv_ct : v = chainTop (S.erase a b) c := selVertEraseLift_injective S a b
      (hu_ct.trans (selVertEraseLift_chainTop_ne S hc.ne.symm).symm)
    rw [hv_ct, phiParent_chainTop (S.erase a b) hc.ne_root, hpar_c]
    exact selVertEraseLift_attachAt_pos S hb (T.beta c) ha_eq

private theorem selVertEraseLift_phiParent_eq_other {n : ℕ} {T : CayleyTree n} (S : Sel T)
    {a b : LabVert n} (hb : b ∈ S.1 a) (v : LabVert n ⊕ SelVert (S.erase a b))
    (h1 : selVertEraseLift S a b v ≠ phiChainNext S a b)
    (h2 : phiParent S (selVertEraseLift S a b v) ≠ .inr ⟨a, b, hb⟩) :
    selVertEraseLift S a b (phiParent (S.erase a b) v) =
      phiParent S (selVertEraseLift S a b v) := by
  let S' := S.erase a b
  rcases v with c | ⟨c, y, hy'⟩
  · change selVertEraseLift S a b (phiParent S' (.inl c)) = phiParent S (.inl c)
    by_cases hcr : c = T.root; · subst c; rw [phiParent_inl_root, phiParent_inl_root]; rfl
    by_cases hSc : ∃ x ∈ S.1 c, True
    · have hne : c = a → (selBetaMax (S := S) (fun _ ↦ True) hSc).1 ≠ b := fun hca he ↦ by
        subst hca
        obtain ⟨b', hb', hlt⟩ : ∃ b' ∈ S.1 c, T.beta b < T.beta b' :=
          by_contra fun hnone ↦ h1 (phiChainNext_neg S hnone).symm
        have := (selBetaMax_spec (S := S) (fun _ ↦ True) hSc).2 b' hb' trivial
        rw [he] at this; omega
      obtain ⟨hSc', hmax'⟩ := selBetaMax_erase hSc hne
      rw [phiParent_inl_pos S hcr hSc, phiParent_inl_pos S' hcr hSc']
      exact selVertEraseLift_inr_eq S hmax'
    · have h2' : phiParent S (.inl c) ≠ .inr ⟨a, b, hb⟩ := h2
      rw [phiParent_inl_neg S hcr hSc] at h2' ⊢
      rw [phiParent_inl_neg S' hcr fun ⟨x, hx, _⟩ ↦ hSc ⟨x, mem_erase_of_mem hx, trivial⟩]
      exact selVertEraseLift_attachAt_neg S hb _ _ h2'
  · have hy_S := mem_erase_of_mem hy'
    have h2' : phiParent S (.inr ⟨c, y, hy_S⟩) ≠ .inr ⟨a, b, hb⟩ := h2
    change _ = phiParent S (.inr ⟨c, y, hy_S⟩)
    by_cases hA : ∃ z ∈ S.1 c, T.beta z < T.beta y
    · have hne : c = a → (selBetaMax (S := S) (fun z ↦ T.beta z < T.beta y) hA).1 ≠ b :=
        fun hca he ↦ h2' <| by
          rw [phiParent_inr_pos S hy_S hA]; subst hca
          congr 1; exact congrArg (Sigma.mk c) (Subtype.ext he)
      obtain ⟨hA', hmax'⟩ := selBetaMax_erase hA hne
      rw [phiParent_inr_pos S hy_S hA, phiParent_inr_pos S' hy' hA']
      exact selVertEraseLift_inr_eq S hmax'
    · rw [phiParent_inr_neg S hy_S hA] at h2' ⊢
      rw [phiParent_inr_neg S' hy' fun ⟨z, hz, hzy⟩ ↦ hA ⟨z, mem_erase_of_mem hz, hzy⟩]
      exact selVertEraseLift_attachAt_neg S hb _ _ h2'

/-- Erasing one element `b ∈ S.1 a` from `S` performs a single `MaxBetaStep` contraction in
`GregTree n`. -/
theorem maxBetaStep_phi_erase {n : ℕ} {T : CayleyTree n} (S : Sel T) {a b : LabVert n}
    (hb : b ∈ S.1 a) : MaxBetaStep (phi S) (phi (S.erase a b)) := by
  classical
  let R := rawPhi S; let S' := S.erase a b; let k := rawPhiUnlEquiv S ⟨a, b, hb⟩
  have hk : rawPhiEquiv S (.inr ⟨a, b, hb⟩) = .inr k := rawPhiEquiv_inr S ⟨a, b, hb⟩
  let R' := rawContractUnl R k
  have hne_k : ∀ v, rawPhiEquiv S (selVertEraseLift S a b v) ≠ .inr k := fun v h ↦
    selVertEraseLift_ne S hb v ((rawPhiEquiv S).injective (h.trans hk.symm))
  let f : (LabVert n ⊕ SelVert S') ≃ GregVert n R'.unl :=
    { toFun := fun v ↦ rawContractUnlift R k (rawPhiEquiv S (selVertEraseLift S a b v)) (hne_k v)
      invFun := fun w ↦ selVertEraseUnlift S hb ((rawPhiEquiv S).symm (rawContractUnlLift R k w))
        fun h ↦ rawContractUnlLift_ne R k w ((Equiv.symm_apply_eq (rawPhiEquiv S)).mp h |>.trans hk)
      left_inv := fun v ↦ selVertEraseLift_injective S a b (by
        dsimp only; rw [selVertEraseLift_unlift, rawContractUnlLift_rawContractUnlift,
          Equiv.symm_apply_apply])
      right_inv := fun w ↦ rawContractUnlLift_injective R k (by
        dsimp only; rw [rawContractUnlLift_rawContractUnlift, selVertEraseLift_unlift,
          Equiv.apply_symm_apply]) }
  have hlift_f : ∀ w, rawContractUnlLift R k (f w) = rawPhiEquiv S (selVertEraseLift S a b w) :=
    fun w ↦ rawContractUnlLift_rawContractUnlift R k _ (hne_k w)
  have hf_inl : ∀ i : LabVert n, f (.inl i) = .inl i := fun i ↦ rawContractUnlLift_injective R k <|
    by rw [hlift_f, show selVertEraseLift S a b (.inl i) = .inl i from rfl,
      rawPhiEquiv_inl, rawContractUnlLift_inl]
  have hiso : (rawPhi S').Iso R' := by
    rw [rawPhi_def S']
    refine PhiTree.mkRaw_iso_rawGregTree T.one_le (SelVert S') (phiParent S')
      (phiParent_root S') (phiParent_reach S') (phiParent_deg S') R' f hf_inl fun v ↦ ?_
    apply rawContractUnlLift_injective R k; rw [hlift_f]
    by_cases hvr : v = .inl (rootVert T.one_le)
    · subst v; rw [show f (.inl (rootVert T.one_le)) = R'.root from hf_inl _, R'.parent_root,
        phiParent_root, show selVertEraseLift S a b (.inl _) = .inl _ from rfl,
        rawPhiEquiv_inl]; change rawContractUnlLift R k (.inl _) = _; rw [rawContractUnlLift_inl]
    · have hf_root : f v ≠ R'.root := fun h ↦ hvr (f.injective (h.trans (hf_inl _).symm))
      have hmax := rawPhi_maxBetaChild S hb hk
      have hpar_x : ∀ w, R.parent (rawPhiEquiv S w) = rawPhiEquiv S (phiParent S w) :=
        fun _ ↦ rawPhi_parent_apply S _
      by_cases h1 : selVertEraseLift S a b v = phiChainNext S a b
      · rw [rawContractUnlLift_parent_eq R k hf_root, ite_eq_left (by rw [hlift_f, hmax, h1]),
          ← hk, hpar_x, selVertEraseLift_phiParent_eq_next S hb v h1]
      · have h1' : rawContractUnlLift R k (f v) ≠ R.maxBetaChild k := fun h ↦
          h1 ((rawPhiEquiv S).injective (by rw [← hlift_f, h, hmax]))
        by_cases h2 : phiParent S (selVertEraseLift S a b v) = .inr ⟨a, b, hb⟩
        · rw [rawContractUnlLift_parent_eq R k hf_root, ite_eq_right h1',
            ite_eq_left (by rw [hlift_f, hpar_x, h2, hk]), hmax,
            selVertEraseLift_phiParent_eq_target S hb v h1 h2]
        · have h2' : R.parent (rawContractUnlLift R k (f v)) ≠ .inr k := fun h ↦
            h2 ((rawPhiEquiv S).injective (by rw [← hpar_x, ← hlift_f, h, hk]))
          rw [rawContractUnlLift_parent_eq_other R k hf_root h2', hlift_f, hpar_x,
            selVertEraseLift_phiParent_eq_other S hb v h1 h2]
  rw [maxBetaStep_iff]; exact ⟨R, k, phi_def S, (phi_def S').trans (GregTree.mk_eq_mk_iff.mpr hiso)⟩

/-- $\psi$ is a left inverse to $\varphi$: for every `S : Sel T`, `psi (phi S) = T`. -/
theorem psi_phi {n : ℕ} {T : CayleyTree n} (S : Sel T) : psi (phi S) = T := by
  suffices h : ∀ N (T : CayleyTree n) (S : Sel T), Fintype.card (SelVert S) = N → psi (phi S) = T
    from h (Fintype.card (SelVert S)) T S rfl
  intro N; induction N using Nat.strongRecOn with
  | ind N ih =>
    intro T S hcard; rcases Nat.eq_zero_or_pos N with rfl | hpos
    · suffices S = Sel.empty T by subst this; rw [phi_empty, psi_cayleyTreeEquivGregTreeZero]
      exact Sel.ext fun a ↦ Finset.ext fun b ↦ by
        simp only [Sel.empty_apply, Finset.notMem_empty, iff_false]
        intro hb; have : 0 < Fintype.card (SelVert S) := Fintype.card_pos_iff.mpr ⟨⟨a, b, hb⟩⟩
        omega
    · obtain ⟨a, b, hb⟩ := Fintype.card_pos_iff.mp (hcard ▸ hpos)
      have hstep := maxBetaStep_phi_erase S hb; have hunl := unl_succ_of_maxBetaStep hstep
      have h1 := (unl_phi S).trans (card_selVert S).symm
      have h2 := (unl_phi (S.erase a b)).trans (card_selVert (S.erase a b)).symm
      rw [h1, h2] at hunl
      exact (psi_eq_of_maxBetaStep hstep).trans (ih _ (by omega) T (S.erase a b) rfl)

end EraseInsertAndPsiPhi

/-! ### 2. Injectivity of $\varphi$ (Lemma 4.2) -/

section PhiInjectivity

private theorem exists_iterate_phiParent_inr_eq_inr {n : ℕ} {T : CayleyTree n} (S : Sel T)
    {a b : LabVert n} (hb : b ∈ S.1 a) : ∀ (d : ℕ) (y : LabVert n) (hy : y ∈ S.1 a),
      T.beta y ≤ T.beta b + d → T.beta b ≤ T.beta y →
      ∃ m : ℕ, (phiParent S)^[m] (.inr ⟨a, y, hy⟩) = .inr ⟨a, b, hb⟩
  | 0, y, hy, hle, hge => ⟨0, by
    obtain rfl := T.beta_injOn_improperChildren a (S.2 a hy) (S.2 a hb) (by omega); rfl⟩
  | d + 1, y, hy, hle, hge => by
    by_cases heq : T.beta y = T.beta b
    · obtain rfl := T.beta_injOn_improperChildren a (S.2 a hy) (S.2 a hb) heq; exact ⟨0, rfl⟩
    · have hA : ∃ z ∈ S.1 a, T.beta z < T.beta y := ⟨b, hb, lt_of_le_of_ne hge (Ne.symm heq)⟩
      obtain ⟨⟨hzS, hz_lt⟩, hz_max⟩ := selBetaMax_spec (fun z ↦ T.beta z < T.beta y) hA
      have hlt : T.beta (selBetaMax (fun z ↦ T.beta z < T.beta y) hA).1 < T.beta y := hz_lt
      obtain ⟨m, hm⟩ := exists_iterate_phiParent_inr_eq_inr S hb d _ hzS (by omega)
        (hz_max b hb (lt_of_le_of_ne hge (Ne.symm heq)))
      exact ⟨m + 1, by rw [Function.iterate_succ_apply, phiParent_inr_pos S hy hA, hm]⟩

private theorem inl_mem_descendants_inr_of_mem {n : ℕ} {T : CayleyTree n} (S : Sel T)
    {a b : LabVert n} (hb : b ∈ S.1 a) {k : Fin (rawPhi S).unl}
    (hk : rawPhiEquiv S (.inr ⟨a, b, hb⟩) = .inr k) :
    .inl a ∈ (rawPhi S).descendants (.inr k) := by
  rw [← rawPhiEquiv_inl S a, ← hk, rawPhi_mem_descendants_iff]
  have hSa : ∃ x ∈ S.1 a, True := ⟨b, hb, trivial⟩; let z := selBetaMax (fun _ ↦ True) hSa
  obtain ⟨m, hm⟩ := exists_iterate_phiParent_inr_eq_inr S hb (T.beta z.1 - T.beta b) z.1 z.2
    (by omega) ((selBetaMax_spec (fun _ ↦ True) hSa).2 b hb trivial)
  exact ⟨m + 1, by
    rw [Function.iterate_succ_apply, phiParent_inl_pos S (ne_root_of_mem_sel hb) hSa, hm]⟩

private theorem mem_descendants_of_mem_descendants_inr {n : ℕ} {T : CayleyTree n} (S : Sel T)
    {a b : LabVert n} (hb : b ∈ S.1 a) {k : Fin (rawPhi S).unl}
    (hk : rawPhiEquiv S (.inr ⟨a, b, hb⟩) = .inr k) (i : LabVert n)
    (hi : .inl i ∈ (rawPhi S).descendants (.inr k)) : i ∈ T.descendants a := by
  rw [← rawPhiEquiv_inl S i, ← hk, rawPhi_mem_descendants_iff] at hi; obtain ⟨m, hm⟩ := hi
  have hanc := PhiTree.isAncestor_proj_of_iterate T.isTree (phiProj S)
    (phiProj_phiParent_step S) m (.inl i)
  rw [hm] at hanc; exact (T.mem_descendants_iff).mpr hanc

private theorem eq_of_mem_descendants_inr {n : ℕ} {T : CayleyTree n} (S : Sel T)
    {a x b' : LabVert n} (hb' : b' ∈ S.1 x) {k' : Fin (rawPhi S).unl}
    (hk' : rawPhiEquiv S (.inr ⟨x, b', hb'⟩) = .inr k')
    (ha : .inl a ∈ (rawPhi S).descendants (.inr k'))
    (hall : ∀ i : LabVert n, .inl i ∈ (rawPhi S).descendants (.inr k') → i ∈ T.descendants a) :
    x = a :=
  T.isTree.isAncestor_antisymm
    ((T.mem_descendants_iff).mp (mem_descendants_of_mem_descendants_inr S hb' hk' a ha))
    ((T.mem_descendants_iff).mp (hall x (inl_mem_descendants_inr_of_mem S hb' hk')))

/-- Descendant and uniqueness characterization of unlabelled vertices corresponding to `(a, b)`
in `rawPhi S`. -/
theorem mem_descendants_inr_phi_iff {n : ℕ} {T : CayleyTree n} (S : Sel T)
    {a b : LabVert n} (hb : b ∈ S.1 a) {k : Fin (rawPhi S).unl}
    (hk : rawPhiEquiv S (.inr ⟨a, b, hb⟩) = .inr k) :
    (.inl a ∈ (rawPhi S).descendants (.inr k)) ∧
      (∀ i : LabVert n, .inl i ∈ (rawPhi S).descendants (.inr k) → i ∈ T.descendants a) ∧
      (∀ {x b' : LabVert n} (hb' : b' ∈ S.1 x) {k' : Fin (rawPhi S).unl},
        rawPhiEquiv S (.inr ⟨x, b', hb'⟩) = .inr k' → x ≠ a →
        ¬ (.inl a ∈ (rawPhi S).descendants (.inr k') ∧
          ∀ i : LabVert n, .inl i ∈ (rawPhi S).descendants (.inr k') →
            i ∈ T.descendants a)) :=
  ⟨inl_mem_descendants_inr_of_mem S hb hk, mem_descendants_of_mem_descendants_inr S hb hk,
    fun {_ _} hb' {_} hk' hxa ⟨ha, hall⟩ ↦ hxa (eq_of_mem_descendants_inr S hb' hk' ha hall)⟩

/-- Characterization of `b ∈ S.1 a` for `b ∈ T.improperChildren a` via descendants and
second-largest $\beta$ children in `rawPhi S`. -/
theorem mem_sel_iff_of_mem_improperChildren {n : ℕ} {T : CayleyTree n} (S : Sel T)
    {a b : LabVert n} (hb_imp : b ∈ T.improperChildren a) :
    b ∈ S.1 a ↔ ∃ k : Fin (rawPhi S).unl,
      .inl a ∈ (rawPhi S).descendants (.inr k) ∧
      (∀ i : LabVert n, .inl i ∈ (rawPhi S).descendants (.inr k) → i ∈ T.descendants a) ∧
      (∃ c ∈ ((rawPhi S).children (.inr k)).erase ((rawPhi S).maxBetaChild k),
        (rawPhi S).beta c = T.beta b) ∧
      ∀ c ∈ ((rawPhi S).children (.inr k)).erase ((rawPhi S).maxBetaChild k),
        (rawPhi S).beta c ≤ T.beta b := by
  constructor
  · intro hb; let k := rawPhiUnlEquiv S ⟨a, b, hb⟩
    have hk : rawPhiEquiv S (.inr ⟨a, b, hb⟩) = .inr k := rawPhiEquiv_inr S ⟨a, b, hb⟩
    obtain ⟨h1, h2, _⟩ := mem_descendants_inr_phi_iff S hb hk
    obtain ⟨h3, h4⟩ := rawPhi_secondMaxBeta_child S hb hk; exact ⟨k, h1, h2, h3, h4⟩
  · rintro ⟨k, h1, h2, ⟨c, hc_mem, hc_beta⟩, hle⟩
    rcases hu : (rawPhiEquiv S).symm (.inr k) with i | ⟨x, b', hb'⟩
    · exact absurd ((rawPhiEquiv S).apply_symm_apply (.inr k) |>.symm.trans
        (congrArg (rawPhiEquiv S) hu |>.trans (rawPhiEquiv_inl S i))) (by simp)
    · have hk : rawPhiEquiv S (.inr ⟨x, b', hb'⟩) = .inr k := by rw [← hu, Equiv.apply_symm_apply]
      obtain rfl : a = x := (eq_of_mem_descendants_inr S hb' hk h1 h2).symm
      obtain ⟨⟨w', hw'_mem, hw'_beta⟩, hw'_le⟩ := rawPhi_secondMaxBeta_child S hb' hk
      obtain rfl : b' = b := T.beta_injOn_improperChildren a (S.2 a hb') hb_imp
        (le_antisymm (hw'_beta ▸ hle w' hw'_mem) (hc_beta ▸ hw'_le c hc_mem)); exact hb'

/-- Injectivity of $\varphi$ (Lemma 4.2, Eq. (11), `greg.tex:369-375`): if `phi S₁ = phi S₂`,
then `T₁ = T₂` and `HEq S₁ S₂`. -/
theorem phi_injective {n : ℕ} {T₁ T₂ : CayleyTree n} {S₁ : Sel T₁} {S₂ : Sel T₂}
    (h : phi S₁ = phi S₂) : T₁ = T₂ ∧ HEq S₁ S₂ := by
  have hT : T₁ = T₂ := by rw [← psi_phi S₁, h, psi_phi S₂]
  subst hT; rw [phi_def, phi_def, GregTree.mk_eq_mk_iff, RawGregTree.iso_iff] at h
  obtain ⟨e, he⟩ := h
  have hsub : ∀ {S₁ S₂ : Sel T₁} (e : (rawPhi S₁).graph ≃g (rawPhi S₂).graph),
      (∀ i : LabVert n, e (.inl i) = .inl i) → ∀ {a b : LabVert n}, b ∈ S₁.1 a → b ∈ S₂.1 a := by
    intro S₁ S₂ e he a b hb; have hb_imp := S₁.2 a hb
    obtain ⟨k₁, h1, h2, ⟨c, hc_mem, hc_beta⟩, hle⟩ :=
      (mem_sel_iff_of_mem_improperChildren S₁ hb_imp).mp hb
    let k₂ := (rawPhi S₁).isoUnlEquiv e he k₁
    have hk : e (.inr k₁) = .inr k₂ := RawGregTree.map_inr_eq_inr_isoUnlEquiv e he k₁
    refine (mem_sel_iff_of_mem_improperChildren S₂ hb_imp).mpr ⟨k₂, ?_, ?_, ?_, ?_⟩
    · rw [← he a, ← hk, RawGregTree.iso_descendants_eq e he, Finset.mem_map]
      exact ⟨.inl a, h1, rfl⟩
    · intro i hi; rw [← he i, ← hk, RawGregTree.iso_descendants_eq e he, Finset.mem_map] at hi
      obtain ⟨u, hu, hu_eq⟩ := hi
      simp only [Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv] at hu_eq
      obtain rfl : u = .inl i := e.injective hu_eq; exact h2 i hu
    · obtain ⟨hc_ne, hc_ch⟩ := Finset.mem_erase.mp hc_mem
      refine ⟨e c, Finset.mem_erase.mpr ⟨fun h' ↦ hc_ne (e.injective
        (h'.trans (RawGregTree.iso_maxBetaChild_eq e he k₁))), ?_⟩,
        (RawGregTree.iso_beta_eq e he c).trans hc_beta⟩
      rw [← hk, RawGregTree.iso_children_eq e he, Finset.mem_map]; exact ⟨c, hc_ch, rfl⟩
    · intro c' hc'; obtain ⟨hc'_ne, hc'_ch⟩ := Finset.mem_erase.mp hc'
      rw [← hk, RawGregTree.iso_children_eq e he, Finset.mem_map] at hc'_ch
      obtain ⟨u, hu, rfl⟩ := hc'_ch
      simp only [Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv] at hc'_ne ⊢
      rw [RawGregTree.iso_beta_eq e he u]
      exact hle u (Finset.mem_erase.mpr ⟨fun h' ↦ hc'_ne
        (by rw [h', RawGregTree.iso_maxBetaChild_eq e he k₁]), hu⟩)
  exact ⟨rfl, heq_of_eq (Sel.ext fun a ↦ Finset.Subset.antisymm (fun b hb ↦ hsub e he hb)
    (fun b hb ↦ hsub e.symm (fun i ↦ e.symm_apply_eq.mpr (he i).symm) hb))⟩

end PhiInjectivity

/-! ### 3. Surjectivity of $\varphi$ and the Full Bijection -/

section PhiSurjectivityAndBijection

private theorem rawContractUnlLift_children_inl_iff {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    {a : LabVert n} (ha_max : R.maxBetaChild k = .inl a)
    (v : GregVert n (rawContractUnl R k).unl) :
    v ∈ (rawContractUnl R k).children (.inl a) ↔
      rawContractUnlLift R k v ∈ (R.children (.inr k)).erase (.inl a) ∪ R.children (.inl a) := by
  let R' := rawContractUnl R k; let x := rawContractUnlLift R k v
  have hv_root_iff : v ≠ R'.root ↔ x ≠ R.root := by
    have hr : rawContractUnlLift R k R'.root = R.root := by
      change rawContractUnlLift R k (.inl (rootVert R.one_le)) = R.root
      rw [rawContractUnlLift_inl, R.root_eq_inl]
    rw [← hr, (rawContractUnlLift_injective R k).ne_iff]
  have hpar_iff : R'.parent v = .inl a ↔
      rawContractUnlLift R k (R'.parent v) = R.maxBetaChild k := by
    rw [ha_max, ← rawContractUnlLift_inl R k a, (rawContractUnlLift_injective R k).eq_iff]
  rw [rawGregTree_mem_children_iff_parent_eq, hv_root_iff, hpar_iff, Finset.mem_union,
    Finset.mem_erase, rawGregTree_mem_children_iff_parent_eq,
    rawGregTree_mem_children_iff_parent_eq]
  constructor
  · rintro ⟨hx_root, hpar⟩; have hv_root := hv_root_iff.mpr hx_root
    have hne_a : x ≠ .inl a := fun h ↦ by
      have hpr : R'.parent v = v := rawContractUnlLift_injective R k
        (hpar.trans (by rw [ha_max, ← h]))
      have := (R'.isTree.isChild_treeParent hv_root).vertexLength_eq
      rw [← R'.parent_def, hpr] at this; omega
    by_cases hpk : R.parent x = .inr k
    · exact Or.inl ⟨hne_a, hx_root, hpk⟩
    · rw [rawContractUnlLift_parent_eq_other R k hv_root hpk, ha_max] at hpar
      exact Or.inr ⟨hx_root, hpar⟩
  · rintro (⟨hx_ne, hx_root, hpk⟩ | ⟨hx_root, hpa⟩)
    · exact ⟨hx_root, by rw [rawContractUnlLift_parent_eq R k (hv_root_iff.mpr hx_root),
        ite_eq_right (ha_max ▸ hx_ne), ite_eq_left hpk]⟩
    · have hpk : R.parent x ≠ .inr k := fun h ↦ by rw [hpa] at h; cases h
      exact ⟨hx_root, (rawContractUnlLift_parent_eq_other R k (hv_root_iff.mpr hx_root) hpk).trans
        (hpa.trans ha_max.symm)⟩

private theorem rawPhi_iso_of_contract_iso {n : ℕ} {T : CayleyTree n} (S : Sel T)
    {a b₀ : LabVert n} (hb₀ : b₀ ∈ S.1 a) (hgt : ¬ ∃ b' ∈ S.1 a, T.beta b₀ < T.beta b')
    {R : RawGregTree n} {k : Fin R.unl} (ha_max : R.maxBetaChild k = .inl a)
    (hm₀_max : ∀ c ∈ (R.children (.inr k)).erase (.inl a), R.beta c ≤ T.beta b₀)
    (hm₀_lt : T.beta b₀ < R.beta (.inl a))
    (e : (rawPhi (S.erase a b₀)).graph ≃g (rawContractUnl R k).graph)
    (he : ∀ i : LabVert n, e (.inl i) = .inl i) : (rawPhi S).Iso R := by
  classical
  let S' := S.erase a b₀; let R' := rawContractUnl R k; have ha_root := ne_root_of_mem_sel hb₀
  have hnext : phiChainNext S a b₀ = .inl a := phiChainNext_neg S hgt
  have hpar_a : phiParent S (.inl a) = .inr ⟨a, b₀, hb₀⟩ := by
    have hSa : ∃ x ∈ S.1 a, True := ⟨b₀, hb₀, trivial⟩
    rw [phiParent_inl_pos S ha_root hSa,
      selBetaMax_eq_of _ hSa hb₀ trivial fun x hx _ ↦ not_lt.mp fun hlt ↦ hgt ⟨x, hx, hlt⟩]
  let g (v : LabVert n ⊕ SelVert S') := rawContractUnlLift R k (e (rawPhiEquiv S' v))
  have hg_inj : Function.Injective g :=
    (rawContractUnlLift_injective R k).comp (e.injective.comp (rawPhiEquiv S').injective)
  have hg_inl : ∀ i : LabVert n, g (.inl i) = .inl i := fun i ↦ by
    dsimp [g]; rw [rawPhiEquiv_inl, he i, rawContractUnlLift_inl]
  have hg_ne_k : ∀ v, g v ≠ .inr k := fun v ↦ rawContractUnlLift_ne R k _
  let liftX (x : GregVert n R.unl) (hx : x ≠ .inr k) : LabVert n ⊕ SelVert S' :=
    (rawPhiEquiv S').symm (e.symm (rawContractUnlift R k x hx))
  have hliftX : ∀ x (hx : x ≠ .inr k), g (liftX x hx) = x := fun x hx ↦ by
    dsimp [g, liftX]; rw [Equiv.apply_symm_apply, e.apply_symm_apply,
      rawContractUnlLift_rawContractUnlift]
  let f : (LabVert n ⊕ SelVert S) ≃ GregVert n R.unl :=
    { toFun := fun u ↦
        if hu : u = .inr ⟨a, b₀, hb₀⟩ then .inr k else g (selVertEraseUnlift S hb₀ u hu)
      invFun := fun x ↦
        if hx : x = .inr k then .inr ⟨a, b₀, hb₀⟩ else selVertEraseLift S a b₀ (liftX x hx)
      left_inv := fun u ↦ by
        dsimp only; by_cases hu : u = .inr ⟨a, b₀, hb₀⟩; · simp [hu]
        · simp only [dite_eq_right hu, dite_eq_right (hg_ne_k _)]
          rw [hg_inj (hliftX _ (hg_ne_k _)), selVertEraseLift_unlift]
      right_inv := fun x ↦ by
        dsimp only; by_cases hx : x = .inr k; · simp [hx]
        · simp only [dite_eq_right hx, dite_eq_right (selVertEraseLift_ne S hb₀ _)]
          rw [selVertEraseUnlift_lift, hliftX x hx] }
  have hf_b₀ : f (.inr ⟨a, b₀, hb₀⟩) = .inr k := by simp [f]
  have hf_lift : ∀ v, f (selVertEraseLift S a b₀ v) = g v := fun v ↦ by
    simp only [f, Equiv.coe_fn_mk, dite_eq_right (selVertEraseLift_ne S hb₀ v)]
    rw [selVertEraseUnlift_lift]
  have hf_inl : ∀ i : LabVert n, f (.inl i) = .inl i := fun i ↦ by
    rw [← show selVertEraseLift S a b₀ (.inl i) = .inl i from rfl, hf_lift, hg_inl]
  rw [rawPhi_def S]
  refine PhiTree.mkRaw_iso_rawGregTree T.one_le (SelVert S) (phiParent S)
    (phiParent_root S) (phiParent_reach S) (phiParent_deg S) R f hf_inl fun u ↦ ?_
  by_cases hu : u = .inr ⟨a, b₀, hb₀⟩
  · subst u; rw [hf_b₀, ← selVertEraseLift_phiParent_eq_next S hb₀ (.inl a)
      (by rw [show selVertEraseLift S a b₀ (.inl a) = .inl a from rfl, hnext]), hf_lift]
    dsimp only [g]
    rw [← rawPhi_parent_apply S' (.inl a), ← RawGregTree.iso_parent_eq e he, rawPhiEquiv_inl, he a]
    have ha_root' : (.inl a : GregVert n R'.unl) ≠ R'.root := fun h ↦ ha_root <| by
      have hr : R'.root = .inl (rootVert T.one_le) := rfl; exact Sum.inl.inj (h.trans hr)
    rw [rawContractUnlLift_parent_eq R k ha_root',
      ite_eq_left (by rw [rawContractUnlLift_inl, ha_max])]
  · obtain ⟨v, rfl⟩ : ∃ v, selVertEraseLift S a b₀ v = u :=
      ⟨selVertEraseUnlift S hb₀ u hu, selVertEraseLift_unlift S hb₀ u hu⟩
    rw [hf_lift]
    by_cases hv_a : v = .inl a
    · subst v; rw [hg_inl]; change R.parent (.inl a) = f (phiParent S (.inl a)); rw [hpar_a, hf_b₀]
      exact R.isTree.isAncestor_treeParent_of_isChild
        ((R.mem_children_iff).mp (ha_max ▸ R.maxBetaChild_mem k))
    · by_cases hv_root : v = .inl (rootVert T.one_le)
      · subst v; rw [hg_inl]; change R.parent (.inl _) = f (phiParent S (.inl _))
        rw [phiParent_root, hf_inl]; exact R.parent_root
      · have h1 : selVertEraseLift S a b₀ v ≠ phiChainNext S a b₀ := fun h ↦
          hv_a (selVertEraseLift_injective S a b₀ (h.trans (by rw [hnext]; rfl)))
        have hfv_root : e (rawPhiEquiv S' v) ≠ R'.root := fun h ↦ hv_root <| by
          have hr' : R'.root = .inl (rootVert T.one_le) := rfl
          exact (rawPhiEquiv S').injective
            (e.injective (h.trans (by rw [hr', ← he, ← rawPhiEquiv_inl])))
        have hch_iff : e (rawPhiEquiv S' v) ∈ R'.children (.inl a) ↔ phiParent S' v = .inl a := by
          rw [← he a, RawGregTree.iso_children_eq e he, Finset.mem_map]; constructor
          · rintro ⟨u', hu', hu'_eq⟩
            simp only [Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv] at hu'_eq
            rw [e.injective hu'_eq, ← rawPhiEquiv_inl S' a] at hu'
            exact ((rawPhi_mem_children_iff S' (.inl a) v).mp hu').2
          · intro hp; exact ⟨rawPhiEquiv S' v, (rawPhiEquiv_inl S' a ▸
              (rawPhi_mem_children_iff S' (.inl a) v).mpr ⟨hv_root, hp⟩), rfl⟩
        by_cases h2 : phiParent S (selVertEraseLift S a b₀ v) = .inr ⟨a, b₀, hb₀⟩
        · rw [h2, hf_b₀]
          have hch_phi := (rawPhi_mem_children_iff S (.inr ⟨a, b₀, hb₀⟩) _).mpr ⟨fun h ↦
            hv_root (selVertEraseLift_injective S a b₀ (h.trans rfl)), h2⟩
          rcases (rawPhi_mem_children_inr_iff S hb₀ _).mp hch_phi with
            hnx | ⟨c, hc_ch, ha_eq, hu_ct⟩
          · exact absurd hnx h1
          · have hv_ct : v = chainTop S' c := selVertEraseLift_injective S a b₀ (hu_ct.trans
              (selVertEraseLift_chainTop_ne S ((T.mem_children_iff).mp hc_ch).ne.symm).symm)
            have hpar_v : phiParent S' v = .inl a := selVertEraseLift_injective S a b₀
              ((selVertEraseLift_phiParent_eq_target S hb₀ v h1 h2).trans (by rw [hnext]; rfl))
            have hgv_ne_max : g v ≠ R.maxBetaChild k := fun h ↦
              hv_a (hg_inj (h.trans (by rw [ha_max, hg_inl])))
            have hbeta_gv : R.beta (g v) ≤ T.beta b₀ := by
              dsimp [g]; rw [← rawContractUnl_beta_eq_of_ne R k hgv_ne_max,
                RawGregTree.iso_beta_eq e he, hv_ct, rawPhi_beta_chainTop S' c]
              exact beta_le_of_attachAt_eq_inr S hb₀ ha_eq
            rcases Finset.mem_union.mp ((rawContractUnlLift_children_inl_iff R k ha_max _).mp
                (hch_iff.mpr hpar_v)) with hck | hca'
            · exact ((rawGregTree_mem_children_iff_parent_eq R).mp (Finset.mem_erase.mp hck).2).2
            · have := R.beta_le_of_mem_children (show g v ∈ R.children (.inl a) from hca'); omega
        · rw [← selVertEraseLift_phiParent_eq_other S hb₀ v h1 h2, hf_lift]
          dsimp only [g]; rw [← rawPhi_parent_apply S' v, ← RawGregTree.iso_parent_eq e he]
          have hpar_gv : R.parent (g v) ≠ .inr k := fun hpk ↦ by
            have hgv_ne_a : g v ≠ .inl a := fun h ↦ hv_a (hg_inj (h.trans (hg_inl a).symm))
            have hgv_root : g v ≠ R.root := fun h ↦
              hv_root (hg_inj (h.trans (by rw [hg_inl]; rfl)))
            have hck : g v ∈ (R.children (.inr k)).erase (.inl a) := Finset.mem_erase.mpr
              ⟨hgv_ne_a, (rawGregTree_mem_children_iff_parent_eq R).mpr ⟨hgv_root, hpk⟩⟩
            obtain ⟨hpar_c, hc_root, hv_ct, hnone⟩ := eq_chainTop_of_phiParent_eq_inl S' hv_root
              (hch_iff.mp ((rawContractUnlLift_children_inl_iff R k ha_max _).mpr
                (Finset.mem_union_left _ hck)))
            let c := phiProj S' v
            have hca : c ≠ a := fun h ↦ T.graph.ne_of_adj (T.isTree.isChild_treeParent hc_root).adj
              (by rw [← T.parent_def]; exact hpar_c.trans h.symm)
            have hbeta_c : T.beta c ≤ T.beta b₀ := by
              have hle := hm₀_max (g v) hck
              rwa [← rawContractUnl_beta_eq_of_ne R k (ha_max ▸ hgv_ne_a),
                RawGregTree.iso_beta_eq e he, hv_ct, rawPhi_beta_chainTop S' c] at hle
            have hA : ∃ x ∈ S.1 a, T.beta c ≤ T.beta x := ⟨b₀, hb₀, hbeta_c⟩
            have hmin := selBetaMin_eq_of (S := S) (fun x ↦ T.beta c ≤ T.beta x) hA hb₀ hbeta_c
              fun x hx hcx ↦ by
                by_cases hxb : x = b₀; · rw [hxb]
                · exact absurd ⟨x, mem_erase_self_iff.mpr ⟨hxb, hx⟩, hcx⟩ hnone
            exact h2 (by
              rw [hv_ct, selVertEraseLift_chainTop_ne S hca, phiParent_chainTop S hc_root,
                hpar_c, attachAt_pos S a (T.beta c) hA, hmin])
          exact (rawContractUnlLift_parent_eq_other R k hfv_root hpar_gv).symm

/-- Surjectivity of $\varphi$: every `G : GregTree n` is in the image of `phi` on `Sel (psi G)`. -/
theorem phi_surjective {n : ℕ} (G : GregTree n) : ∃ S : Sel (psi G), phi S = G := by
  suffices h : ∀ N (G : GregTree n), G.unl = N → ∃ S : Sel (psi G), phi S = G
    from h G.unl G rfl
  intro N; induction N using Nat.strongRecOn with
  | ind N ih =>
    intro G hN; rcases Nat.eq_zero_or_pos N with rfl | hpos
    · rcases Relation.ReflTransGen.cases_head (reflTransGen_maxBetaStep_psi G) with
          heq | ⟨_, hstep, _⟩
      · exact ⟨Sel.empty (psi G), by rw [phi_empty, ← heq]⟩
      · have := unl_succ_of_maxBetaStep hstep; omega
    · obtain ⟨R, rfl⟩ := G.exists_rep
      have hR_pos : 0 < R.unl := by rw [GregTree.unl_mk] at hN; omega
      obtain ⟨k, _, hk_max⟩ := (Finset.univ : Finset (Fin R.unl)).exists_max_image
        (fun j ↦ R.graph.vertexLength R.root (.inr j)) ⟨⟨0, hR_pos⟩, Finset.mem_univ _⟩
      obtain ⟨a, ha_max⟩ : ∃ a : LabVert n, R.maxBetaChild k = .inl a := by
        cases hj : R.maxBetaChild k with
        | inl a => exact ⟨a, rfl⟩
        | inr k' =>
          have := ((R.mem_children_iff).mp (hj ▸ R.maxBetaChild_mem k)).vertexLength_eq
          have := hk_max k' (Finset.mem_univ k'); omega
      let R' := rawContractUnl R k
      have hstep : MaxBetaStep (GregTree.mk R) (GregTree.mk R') :=
        maxBetaStep_iff.mpr ⟨R, k, rfl, rfl⟩
      have hunl' : (GregTree.mk R').unl < N := by have := unl_succ_of_maxBetaStep hstep; omega
      rw [psi_eq_of_maxBetaStep hstep]; obtain ⟨S', hphi'⟩ := ih _ hunl' (GregTree.mk R') rfl
      have hCk_ne : ((R.children (.inr k)).erase (.inl a)).Nonempty := Finset.card_pos.mp <| by
        rw [Finset.card_erase_of_mem (ha_max ▸ R.maxBetaChild_mem k)]
        have := R.two_le_card_children_inr k; omega
      obtain ⟨c₀, hc₀_mem, hc₀_max⟩ :=
        ((R.children (.inr k)).erase (.inl a)).exists_max_image R.beta hCk_ne
      obtain ⟨hc₀_ne, hc₀_ch⟩ := Finset.mem_erase.mp hc₀_mem
      have hc₀_lt : R.beta c₀ < R.beta (.inl a) :=
        ha_max ▸ R.beta_lt_maxBetaChild k hc₀_ch (by rw [ha_max]; exact hc₀_ne)
      let v₀ := rawContractUnlift R k c₀ ((R.mem_children_iff).mp hc₀_ch).ne.symm
      have hv₀_lift : rawContractUnlLift R k v₀ = c₀ :=
        rawContractUnlLift_rawContractUnlift R k _ _
      have hv₀_ch : v₀ ∈ R'.children (.inl a) :=
        (rawContractUnlLift_children_inl_iff R k ha_max v₀).mpr
          (Finset.mem_union_left _ (hv₀_lift ▸ hc₀_mem))
      have hv₀_beta : R'.beta v₀ = R.beta c₀ := by
        rw [rawContractUnl_beta_eq_of_ne R k (by rw [hv₀_lift, ha_max]; exact hc₀_ne), hv₀_lift]
      have hphi_iso := hphi'; rw [phi_def, GregTree.mk_eq_mk_iff, RawGregTree.iso_iff] at hphi_iso
      obtain ⟨e, he⟩ := hphi_iso; let w₀ := e.symm v₀
      have hw₀_ch : w₀ ∈ (rawPhi S').children (.inl a) := by
        have h1 : e w₀ ∈ R'.children (e (.inl a)) := by
          rw [he a, e.apply_symm_apply]; exact hv₀_ch
        rw [RawGregTree.iso_children_eq e he, Finset.mem_map] at h1
        obtain ⟨u, hu, hu_eq⟩ := h1; rwa [← e.injective hu_eq]
      let u₀ := (rawPhiEquiv S').symm w₀
      have hu₀_eq : rawPhiEquiv S' u₀ = w₀ := (rawPhiEquiv S').apply_symm_apply w₀
      have hu₀_ch := (rawPhi_mem_children_iff S' (.inl a) u₀).mp (by rwa [rawPhiEquiv_inl, hu₀_eq])
      obtain ⟨hpar_b₀, hb₀_root, hu₀_ct, hb₀_none⟩ :=
        eq_chainTop_of_phiParent_eq_inl S' hu₀_ch.1 hu₀_ch.2
      let b₀ := phiProj S' u₀
      have hb₀_beta : (psi (GregTree.mk R')).beta b₀ = R.beta c₀ := by
        rw [← rawPhi_beta_chainTop S' b₀, ← hu₀_ct, hu₀_eq,
          ← RawGregTree.iso_beta_eq e he w₀, e.apply_symm_apply, hv₀_beta]
      have hb₀_imp : b₀ ∈ (psi (GregTree.mk R')).improperChildren a := by
        rw [CayleyTree.mem_improperChildren_iff, CayleyTree.mem_children_iff]
        have := R.beta_le_self a
        exact ⟨((psi (GregTree.mk R')).isTree.treeParent_eq_iff hb₀_root).mp hpar_b₀, by omega⟩
      have hb₀_notin : b₀ ∉ S'.1 a := fun hb₀_S ↦ hb₀_none ⟨b₀, hb₀_S, le_rfl⟩
      let S := S'.insert a b₀ hb₀_imp
      have hb₀_mem : b₀ ∈ S.1 a := by
        rw [Sel.insert_apply, ite_eq_left rfl]; exact Finset.mem_insert_self _ _
      have heqS : S.erase a b₀ = S' := Sel.ext fun x ↦ by
        by_cases hx : x = a
        · rw [Sel.erase_apply, ite_eq_left hx, hx, Sel.insert_apply, ite_eq_left rfl,
            Finset.erase_insert hb₀_notin]
        · rw [Sel.erase_apply, ite_eq_right hx, Sel.insert_apply, ite_eq_right hx]
      have hgt : ¬ ∃ b' ∈ S.1 a, (psi (GregTree.mk R')).beta b₀ <
          (psi (GregTree.mk R')).beta b' := by
        rintro ⟨b', hb', hlt⟩; rw [Sel.insert_apply, ite_eq_left rfl] at hb'
        rcases Finset.mem_insert.mp hb' with rfl | hb'S
        · exact lt_irrefl _ hlt
        · exact hb₀_none ⟨b', hb'S, le_of_lt hlt⟩
      rw [← heqS, phi_def, GregTree.mk_eq_mk_iff, RawGregTree.iso_iff] at hphi'
      obtain ⟨e', he'⟩ := hphi'
      exact ⟨S, (phi_def S).trans (GregTree.mk_eq_mk_iff.mpr (rawPhi_iso_of_contract_iso S hb₀_mem
        hgt ha_max (fun c hc ↦ hb₀_beta ▸ hc₀_max c hc) (hb₀_beta ▸ hc₀_lt) e' he'))⟩

/-- Explicit bijection `(Σ T : CayleyTree n, Sel T) ≃ GregTree n` sending `(T, S)` to
`phi S` (Lemma 4.2, Section 4 of `greg.tex`). -/
noncomputable def cayleySelEquivGregTree (n : ℕ) : (Σ T : CayleyTree n, Sel T) ≃ GregTree n :=
  Equiv.ofBijective (fun p ↦ phi p.2)
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by obtain ⟨rfl, hS⟩ := phi_injective h; obtain rfl := eq_of_heq hS; rfl,
     fun G ↦ ⟨⟨psi G, (phi_surjective G).choose⟩, (phi_surjective G).choose_spec⟩⟩

@[simp]
theorem cayleySelEquivGregTree_apply (n : ℕ) (p : Σ T : CayleyTree n, Sel T) :
    cayleySelEquivGregTree n p = phi p.2 := by rfl

end PhiSurjectivityAndBijection

end Papers.arxiv_1905_02083

end

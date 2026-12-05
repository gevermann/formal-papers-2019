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

public import Papers.arxiv_1905_02083.CayleyPhiAt

import Mathlib.Data.Fintype.Sigma

/-!
# Simultaneous Cayley-to-Greg Map $\varphi(S, T)$ and Statistic Preservation

This module formalizes the simultaneous forward map $\varphi(S, T)$ (`phi`) on selection
functions `S : Sel T` from Section 4 of Lucas Randazzo, *"Arboretum for a generalization of
Ramanujan polynomials"* (`arXiv:1905.02083v1`), under standard Lean axioms, building on
`CayleySelectionCore` (`Sel`, `PhiTree`) and `CayleyPhiAt` (`phiAt`, `phiAt_comm`).

## Main declarations

- `SelVert`, `card_selVert`, `selBetaMin`, `selBetaMax`, `attachAt`, `phiParent`
- `rawPhi`, `rawPhiEquiv`, `rawPhi_unl`, `rawPhi_parent_apply`, `rawPhi_mem_children_iff`,
  `rawPhi_mem_descendants_iff`
- `chainTop`, `rawPhi_mem_descendants_chainTop_iff`, `rawPhi_beta_chainTop`
- `phi`, `phi_def`, `phi_empty`, `phi_restrict_insert`
- `unl_phi`, `isImproperParentLabelled_phi_iff`, `impp_phi`, `degRoot_phi`,
  `isLeading_phi_iff`, `lead_phi`

## Source correspondence

- `greg.tex` (Section 4, lines 345–356, 379–386,
  `figures/{phinal,phi,phi2}.tex`).

## Formalization notes

None for the definitions and theorems formalized in this module.
-/

public section

namespace Papers.arxiv_1905_02083

/-! ### Simultaneous Cayley-to-Greg Map $\varphi(S, T)$ and Statistics -/

section PhiSection

/-- Unlabelled vertex index type $E_S = \bigsqcup_{a \in \mathrm{LabVert}\, n} \{b \in S(a)\}$ for
$\varphi(S, T)$. -/
@[expose] def SelVert {n : ℕ} {T : CayleyTree n} (S : Sel T) : Type :=
  Σ a : LabVert n, {b : LabVert n // b ∈ S.1 a}

instance instFintypeSelVert {n : ℕ} {T : CayleyTree n} (S : Sel T) : Fintype (SelVert S) := by
  classical exact Sigma.instFintype

theorem card_selVert {n : ℕ} {T : CayleyTree n} (S : Sel T) :
    Fintype.card (SelVert S) = ∑ a ∈ T.imppSet, (S.1 a).card := by
  classical
  have h1 : Fintype.card (SelVert S) =
      ∑ a : LabVert n, Fintype.card {b : LabVert n // b ∈ S.1 a} :=
    Fintype.card_sigma (α := fun a : LabVert n ↦ {b : LabVert n // b ∈ S.1 a})
  rw [h1]
  refine (Finset.sum_congr rfl fun a _ ↦ Fintype.card_coe (S.1 a)).trans ?_
  symm; exact Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ by
    rw [S.apply_eq_empty_of_notMem_imppSet ha, Finset.card_empty]

/-- Element of `S.1 p` satisfying `P` with minimum `T.beta`. -/
noncomputable def selBetaMin {n : ℕ} {T : CayleyTree n} {S : Sel T} {p : LabVert n}
    (P : LabVert n → Prop) (hA : ∃ b ∈ S.1 p, P b) :
    {b : LabVert n // b ∈ S.1 p} := by
  classical
  let A := (S.1 p).filter P
  have hAne : A.Nonempty := ⟨hA.choose, Finset.mem_filter.mpr hA.choose_spec⟩
  let b' := Classical.choose
    (Finset.mem_image.mp (Finset.min'_mem (A.image T.beta) (hAne.image T.beta)))
  exact ⟨b', (Finset.mem_filter.mp (Classical.choose_spec
    (Finset.mem_image.mp (Finset.min'_mem (A.image T.beta) (hAne.image T.beta)))).1).1⟩

/-- Element of `S.1 p` satisfying `P` with maximum `T.beta`. -/
noncomputable def selBetaMax {n : ℕ} {T : CayleyTree n} {S : Sel T} {p : LabVert n}
    (P : LabVert n → Prop) (hA : ∃ b ∈ S.1 p, P b) :
    {b : LabVert n // b ∈ S.1 p} := by
  classical
  let A := (S.1 p).filter P
  have hAne : A.Nonempty := ⟨hA.choose, Finset.mem_filter.mpr hA.choose_spec⟩
  let b' := Classical.choose
    (Finset.mem_image.mp (Finset.max'_mem (A.image T.beta) (hAne.image T.beta)))
  exact ⟨b', (Finset.mem_filter.mp (Classical.choose_spec
    (Finset.mem_image.mp (Finset.max'_mem (A.image T.beta) (hAne.image T.beta)))).1).1⟩

theorem selBetaMin_spec {n : ℕ} {T : CayleyTree n} {S : Sel T} {p : LabVert n}
    (P : LabVert n → Prop) (hA : ∃ b ∈ S.1 p, P b) :
    ((selBetaMin P hA).1 ∈ S.1 p ∧ P (selBetaMin P hA).1) ∧
      ∀ x ∈ S.1 p, P x → T.beta (selBetaMin P hA).1 ≤ T.beta x := by
  classical
  let hAne : ((S.1 p).filter P).Nonempty := ⟨hA.choose, Finset.mem_filter.mpr hA.choose_spec⟩
  let hA' := Finset.mem_image.mp
    (Finset.min'_mem (((S.1 p).filter P).image T.beta) (hAne.image T.beta))
  have hm := Finset.mem_filter.mp (Classical.choose_spec hA').1
  refine ⟨hm, fun x hx1 hx2 ↦ ?_⟩
  have hb : T.beta (selBetaMin P hA).1 =
      (((S.1 p).filter P).image T.beta).min' (hAne.image T.beta) := (Classical.choose_spec hA').2
  rw [hb]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem T.beta (Finset.mem_filter.mpr ⟨hx1, hx2⟩))

theorem selBetaMax_spec {n : ℕ} {T : CayleyTree n} {S : Sel T} {p : LabVert n}
    (P : LabVert n → Prop) (hA : ∃ b ∈ S.1 p, P b) :
    ((selBetaMax P hA).1 ∈ S.1 p ∧ P (selBetaMax P hA).1) ∧
      ∀ x ∈ S.1 p, P x → T.beta x ≤ T.beta (selBetaMax P hA).1 := by
  classical
  let hAne : ((S.1 p).filter P).Nonempty := ⟨hA.choose, Finset.mem_filter.mpr hA.choose_spec⟩
  let hA' := Finset.mem_image.mp
    (Finset.max'_mem (((S.1 p).filter P).image T.beta) (hAne.image T.beta))
  have hm := Finset.mem_filter.mp (Classical.choose_spec hA').1
  refine ⟨hm, fun x hx1 hx2 ↦ ?_⟩
  have hb : T.beta (selBetaMax P hA).1 =
      (((S.1 p).filter P).image T.beta).max' (hAne.image T.beta) := (Classical.choose_spec hA').2
  rw [hb]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem T.beta (Finset.mem_filter.mpr ⟨hx1, hx2⟩))

theorem selBetaMin_eq_of {n : ℕ} {T : CayleyTree n} {S : Sel T} {p : LabVert n}
    (P : LabVert n → Prop) (hA : ∃ b ∈ S.1 p, P b)
    {b : LabVert n} (hb1 : b ∈ S.1 p) (hb2 : P b)
    (hmin : ∀ x ∈ S.1 p, P x → T.beta b ≤ T.beta x) :
    selBetaMin P hA = ⟨b, hb1⟩ := by
  obtain ⟨⟨hm1, hm2⟩, hle⟩ := selBetaMin_spec P hA
  exact Subtype.ext <| T.beta_injOn_improperChildren p (S.2 p hm1) (S.2 p hb1)
    (le_antisymm (hle b hb1 hb2) (hmin _ hm1 hm2))

theorem selBetaMax_eq_of {n : ℕ} {T : CayleyTree n} {S : Sel T} {p : LabVert n}
    (P : LabVert n → Prop) (hA : ∃ b ∈ S.1 p, P b)
    {b : LabVert n} (hb1 : b ∈ S.1 p) (hb2 : P b)
    (hmax : ∀ x ∈ S.1 p, P x → T.beta x ≤ T.beta b) :
    selBetaMax P hA = ⟨b, hb1⟩ := by
  obtain ⟨⟨hm1, hm2⟩, hle⟩ := selBetaMax_spec P hA
  exact Subtype.ext <| T.beta_injOn_improperChildren p (S.2 p hm1) (S.2 p hb1)
    (le_antisymm (hmax _ hm1 hm2) (hle b hb1 hb2))

/-- Attachment point for a child of `p` with `beta` value `m` under selection `S`. -/
noncomputable def attachAt {n : ℕ} {T : CayleyTree n} (S : Sel T)
    (p : LabVert n) (m : ℕ) : LabVert n ⊕ SelVert S := by
  classical
  exact if hA : ∃ b ∈ S.1 p, m ≤ T.beta b then
    .inr ⟨p, selBetaMin (fun b ↦ m ≤ T.beta b) hA⟩
  else .inl p

theorem attachAt_pos {n : ℕ} {T : CayleyTree n} (S : Sel T) (p : LabVert n) (m : ℕ)
    (hA : ∃ b ∈ S.1 p, m ≤ T.beta b) :
    attachAt S p m = .inr ⟨p, selBetaMin (fun b ↦ m ≤ T.beta b) hA⟩ := by
  classical dsimp only [attachAt]; rw [dite_eq_left hA]

theorem attachAt_neg {n : ℕ} {T : CayleyTree n} (S : Sel T) (p : LabVert n) (m : ℕ)
    (hA : ¬ ∃ b ∈ S.1 p, m ≤ T.beta b) :
    attachAt S p m = .inl p := by
  classical dsimp only [attachAt]; rw [dite_eq_right hA]

/-- Parent map for $\varphi(S, T)$ on `LabVert n ⊕ SelVert S` (`greg.tex:347`,
`figures/phi2.tex`). -/
noncomputable def phiParent {n : ℕ} {T : CayleyTree n} (S : Sel T)
    (v : LabVert n ⊕ SelVert S) : LabVert n ⊕ SelVert S := by
  classical
  exact match v with
  | .inl c =>
    if c = T.root then .inl T.root
    else if hSc : ∃ b ∈ S.1 c, True then
      .inr ⟨c, selBetaMax (fun _ ↦ True) hSc⟩
    else attachAt S (T.parent c) (T.beta c)
  | .inr ⟨c, b, _⟩ =>
    if hA : ∃ b' ∈ S.1 c, T.beta b' < T.beta b then
      .inr ⟨c, selBetaMax (fun b' ↦ T.beta b' < T.beta b) hA⟩
    else attachAt S (T.parent c) (T.beta c)

theorem phiParent_inl_root {n : ℕ} {T : CayleyTree n} (S : Sel T) :
    phiParent S (.inl T.root) = .inl T.root := by
  classical dsimp only [phiParent]; rw [ite_eq_left rfl]

theorem phiParent_inl_pos {n : ℕ} {T : CayleyTree n} (S : Sel T) {c : LabVert n}
    (hc : c ≠ T.root) (hSc : ∃ b ∈ S.1 c, True) :
    phiParent S (.inl c) = .inr ⟨c, selBetaMax (fun _ ↦ True) hSc⟩ := by
  classical dsimp only [phiParent]; rw [ite_eq_right hc, dite_eq_left hSc]

theorem phiParent_inl_neg {n : ℕ} {T : CayleyTree n} (S : Sel T) {c : LabVert n}
    (hc : c ≠ T.root) (hSc : ¬ ∃ b ∈ S.1 c, True) :
    phiParent S (.inl c) = attachAt S (T.parent c) (T.beta c) := by
  classical dsimp only [phiParent]; rw [ite_eq_right hc, dite_eq_right hSc]

theorem phiParent_inr_pos {n : ℕ} {T : CayleyTree n} (S : Sel T) {c b : LabVert n}
    (hb : b ∈ S.1 c) (hA : ∃ b' ∈ S.1 c, T.beta b' < T.beta b) :
    phiParent S (.inr ⟨c, b, hb⟩) = .inr ⟨c, selBetaMax (fun b' ↦ T.beta b' < T.beta b) hA⟩ := by
  classical dsimp only [phiParent]; rw [dite_eq_left hA]

theorem phiParent_inr_neg {n : ℕ} {T : CayleyTree n} (S : Sel T) {c b : LabVert n}
    (hb : b ∈ S.1 c) (hA : ¬ ∃ b' ∈ S.1 c, T.beta b' < T.beta b) :
    phiParent S (.inr ⟨c, b, hb⟩) = attachAt S (T.parent c) (T.beta c) := by
  classical dsimp only [phiParent]; rw [dite_eq_right hA]

theorem phiParent_root {n : ℕ} {T : CayleyTree n} (S : Sel T) :
    phiParent S (.inl (rootVert T.one_le)) = .inl (rootVert T.one_le) :=
  phiParent_inl_root S

theorem phiParent_reach {n : ℕ} {T : CayleyTree n} (S : Sel T)
    (v : LabVert n ⊕ SelVert S) :
    ∃ k, (phiParent S)^[k] v = .inl (rootVert T.one_le) := by
  classical
  let rk : LabVert n ⊕ SelVert S → ℕ
    | .inl c => T.graph.vertexLength T.root c * (n + 2) + (n + 1)
    | .inr ⟨c, b, _⟩ => T.graph.vertexLength T.root c * (n + 2) + T.beta b
  have hmul : ∀ u w : LabVert n,
      T.graph.vertexLength T.root u + 1 = T.graph.vertexLength T.root w →
      T.graph.vertexLength T.root u * (n + 2) + (n + 1) <
        T.graph.vertexLength T.root w * (n + 2) := fun u w h ↦ by
    rw [← h, Nat.add_mul, Nat.one_mul]; omega
  have hrk_att : ∀ c : LabVert n, c ≠ T.root → ∀ m,
      rk (attachAt S (T.parent c) m) < T.graph.vertexLength T.root c * (n + 2) :=
    fun c hcr m ↦ by
      have hlen := T.isTree.vertexLength_treeParent_add_one hcr
      rw [← T.parent_def] at hlen
      have hm := hmul _ _ hlen
      by_cases hA : ∃ b ∈ S.1 (T.parent c), m ≤ T.beta b
      · rw [attachAt_pos S (T.parent c) m hA]
        have hle : T.beta (selBetaMin (fun b ↦ m ≤ T.beta b) hA).1 ≤ n := (T.betaVert _).2.2
        dsimp only [rk]; omega
      · rw [attachAt_neg S (T.parent c) m hA]
        dsimp only [rk]; omega
  refine PhiTree.exists_iterate_eq_of_rank rk (fun w hw ↦ ?_) v
  rcases w with c | ⟨c, b, hb⟩
  · have hcr : c ≠ T.root := fun h ↦ hw (congrArg Sum.inl h)
    by_cases hSc : ∃ b ∈ S.1 c, True
    · rw [phiParent_inl_pos S hcr hSc]
      have hle : T.beta (selBetaMax (fun _ ↦ True) hSc).1 ≤ n := (T.betaVert _).2.2
      dsimp only [rk]; omega
    · rw [phiParent_inl_neg S hcr hSc]
      have := hrk_att c hcr (T.beta c)
      dsimp only [rk] at *; omega
  · have hcr : c ≠ T.root := fun h ↦ by
      have hc : c = T.root := h
      have hb' : b ∈ S.1 T.root := hc ▸ hb
      rw [S.apply_root] at hb'; exact Finset.notMem_empty b hb'
    by_cases hA : ∃ b' ∈ S.1 c, T.beta b' < T.beta b
    · rw [phiParent_inr_pos S hb hA]
      have hlt := (selBetaMax_spec (fun b' ↦ T.beta b' < T.beta b) hA).1.2
      dsimp only [rk]; omega
    · rw [phiParent_inr_neg S hb hA]
      have := hrk_att c hcr (T.beta c)
      have h1 := (T.betaVert b).2.1
      dsimp only [rk] at *; omega

theorem phiParent_deg {n : ℕ} {T : CayleyTree n} (S : Sel T) (w : SelVert S) :
    ∃ c₁ c₂ : LabVert n ⊕ SelVert S,
      c₁ ≠ c₂ ∧ c₁ ≠ .inl (rootVert T.one_le) ∧ c₂ ≠ .inl (rootVert T.one_le) ∧
        phiParent S c₁ = .inr w ∧ phiParent S c₂ = .inr w := by
  classical
  rcases w with ⟨a, b, hb⟩
  have ha_ne_root : a ≠ rootVert T.one_le := fun h ↦ by
    have ha : a = T.root := h
    have hb' : b ∈ S.1 T.root := ha ▸ hb
    rw [S.apply_root] at hb'; exact Finset.notMem_empty b hb'
  have hb_imp : b ∈ T.improperChildren a := S.2 a hb
  have hb_ch : b ∈ T.children a := T.improperChildren_subset_children a hb_imp
  have hb_ne_root : b ≠ rootVert T.one_le := ((T.mem_children_iff).mp hb_ch).ne_root
  have hba : b ≠ a := ((T.mem_children_iff).mp hb_ch).ne.symm
  have hpar_b : T.parent b = a :=
    T.isTree.isAncestor_treeParent_of_isChild ((T.mem_children_iff).mp hb_ch)
  let entryB : LabVert n ⊕ SelVert S :=
    if hSb : ∃ x ∈ S.1 b, True then .inr ⟨b, selBetaMin (fun _ ↦ True) hSb⟩ else .inl b
  have hentry_ne_root : entryB ≠ .inl (rootVert T.one_le) := by
    dsimp only [entryB]; split_ifs with hSb
    · simp
    · exact fun h ↦ hb_ne_root (Sum.inl.inj h)
  have hentry_par : phiParent S entryB = .inr ⟨a, b, hb⟩ := by
    have hA : ∃ x ∈ S.1 a, T.beta b ≤ T.beta x := ⟨b, hb, le_rfl⟩
    have hmin_eq : selBetaMin (fun x ↦ T.beta b ≤ T.beta x) hA = ⟨b, hb⟩ :=
      selBetaMin_eq_of _ hA hb le_rfl fun _ _ hle ↦ hle
    have hatt : attachAt S (T.parent b) (T.beta b) = .inr ⟨a, b, hb⟩ := by
      rw [hpar_b, attachAt_pos S a (T.beta b) hA, hmin_eq]
    dsimp only [entryB]; split_ifs with hSb
    · obtain ⟨⟨hm1, _⟩, hm_le⟩ := selBetaMin_spec (fun _ ↦ True) hSb
      have hnone : ¬ ∃ b' ∈ S.1 b, T.beta b' < T.beta (selBetaMin (fun _ ↦ True) hSb).1 := by
        rintro ⟨x, hx1, hx2⟩; have hle := hm_le x hx1 trivial; omega
      rw [phiParent_inr_neg S hm1 hnone, hatt]
    · rw [phiParent_inl_neg S hb_ne_root hSb, hatt]
  by_cases hgt : ∃ y ∈ S.1 a, T.beta b < T.beta y
  · let b' := selBetaMin (fun y ↦ T.beta b < T.beta y) hgt
    obtain ⟨⟨_, hb'_lt⟩, hb'_min⟩ := selBetaMin_spec (fun y ↦ T.beta b < T.beta y) hgt
    have hpar_b' : phiParent S (.inr ⟨a, b'⟩) = .inr ⟨a, b, hb⟩ := by
      have hAb : ∃ x ∈ S.1 a, T.beta x < T.beta b'.1 := ⟨b, hb, hb'_lt⟩
      have hmax_eq : selBetaMax (fun x ↦ T.beta x < T.beta b'.1) hAb = ⟨b, hb⟩ :=
        selBetaMax_eq_of _ hAb hb hb'_lt fun x hx1 hx2 ↦ by
          by_contra hlt
          exact not_le.mpr hx2 (hb'_min x hx1 (not_le.mp hlt))
      rw [phiParent_inr_pos S b'.2 hAb, hmax_eq]
    have hne : entryB ≠ .inr ⟨a, b'⟩ := by
      dsimp only [entryB]; split_ifs with hSb
      · intro h; exact hba (congrArg Sigma.fst (Sum.inr.inj h))
      · simp
    exact ⟨entryB, .inr ⟨a, b'⟩, hne, hentry_ne_root, by simp, hentry_par, hpar_b'⟩
  · have hpar_a : phiParent S (.inl a) = .inr ⟨a, b, hb⟩ := by
      have hSa : ∃ x ∈ S.1 a, True := ⟨b, hb, trivial⟩
      have hmax_eq : selBetaMax (fun _ ↦ True) hSa = ⟨b, hb⟩ :=
        selBetaMax_eq_of _ hSa hb trivial fun x hx _ ↦ by
          by_contra hlt; exact hgt ⟨x, hx, not_le.mp hlt⟩
      rw [phiParent_inl_pos S ha_ne_root hSa, hmax_eq]
    have hne : entryB ≠ .inl a := by
      dsimp only [entryB]; split_ifs with hSb
      · simp
      · exact fun h ↦ hba (Sum.inl.inj h)
    exact ⟨entryB, .inl a, hne, hentry_ne_root, fun h ↦ ha_ne_root (Sum.inl.inj h),
      hentry_par, hpar_a⟩

/-- Raw Greg tree $\varphi(S, T)$ constructed via `PhiTree.mkRaw`. -/
noncomputable def rawPhi {n : ℕ} {T : CayleyTree n} (S : Sel T) : RawGregTree n :=
  PhiTree.mkRaw T.one_le (SelVert S) (phiParent S) (phiParent_root S) (phiParent_reach S)
    (phiParent_deg S)

theorem rawPhi_def {n : ℕ} {T : CayleyTree n} (S : Sel T) :
    rawPhi S = PhiTree.mkRaw T.one_le (SelVert S) (phiParent S) (phiParent_root S)
      (phiParent_reach S) (phiParent_deg S) := by rfl

theorem rawPhi_unl {n : ℕ} {T : CayleyTree n} (S : Sel T) :
    (rawPhi S).unl = ∑ a ∈ T.imppSet, (S.1 a).card := by
  dsimp only [rawPhi]
  rw [PhiTree.mkRaw_unl, card_selVert]

/-- Vertex equivalence `LabVert n ⊕ SelVert S ≃ GregVert n (rawPhi S).unl`. -/
noncomputable def rawPhiEquiv {n : ℕ} {T : CayleyTree n} (S : Sel T) :
    (LabVert n ⊕ SelVert S) ≃ GregVert n (rawPhi S).unl :=
  PhiTree.mkRawEquiv T.one_le (SelVert S) (phiParent S) (phiParent_root S) (phiParent_reach S)
    (phiParent_deg S)

@[simp] theorem rawPhiEquiv_inl {n : ℕ} {T : CayleyTree n} (S : Sel T) (i : LabVert n) :
    rawPhiEquiv S (.inl i) = .inl i :=
  PhiTree.mkRawEquiv_inl ..

@[simp] theorem rawPhiEquiv_symm_inl {n : ℕ} {T : CayleyTree n} (S : Sel T) (i : LabVert n) :
    (rawPhiEquiv S).symm (.inl i) = .inl i :=
  PhiTree.mkRawEquiv_symm_inl ..

theorem rawPhi_parent_apply {n : ℕ} {T : CayleyTree n} (S : Sel T)
    (v : LabVert n ⊕ SelVert S) :
    (rawPhi S).parent (rawPhiEquiv S v) = rawPhiEquiv S (phiParent S v) := by
  dsimp only [rawPhiEquiv, rawPhi]
  exact PhiTree.mkRaw_parent_apply T.one_le (SelVert S) (phiParent S)
    (phiParent_root S) (phiParent_reach S) (phiParent_deg S) v

theorem rawPhi_mem_children_iff {n : ℕ} {T : CayleyTree n} (S : Sel T)
    (u v : LabVert n ⊕ SelVert S) :
    rawPhiEquiv S v ∈ (rawPhi S).children (rawPhiEquiv S u) ↔
      v ≠ .inl (rootVert T.one_le) ∧ phiParent S v = u := by
  dsimp only [rawPhiEquiv, rawPhi]
  exact PhiTree.mkRaw_mem_children_iff T.one_le (SelVert S) (phiParent S)
    (phiParent_root S) (phiParent_reach S) (phiParent_deg S) u v

theorem rawPhi_mem_descendants_iff {n : ℕ} {T : CayleyTree n} (S : Sel T)
    (u v : LabVert n ⊕ SelVert S) :
    rawPhiEquiv S v ∈ (rawPhi S).descendants (rawPhiEquiv S u) ↔
      ∃ k : ℕ, (phiParent S)^[k] v = u := by
  dsimp only [rawPhiEquiv, rawPhi]
  exact PhiTree.mkRaw_mem_descendants_iff T.one_le (SelVert S) (phiParent S)
    (phiParent_root S) (phiParent_reach S) (phiParent_deg S) u v

/-- Top vertex of the unlabelled chain replacing `d` in `rawPhi S` (or `.inl d` when
`S.1 d = ∅`). -/
noncomputable def chainTop {n : ℕ} {T : CayleyTree n} (S : Sel T) (d : LabVert n) :
    LabVert n ⊕ SelVert S := by
  classical
  exact if h : ∃ b ∈ S.1 d, True then .inr ⟨d, selBetaMin (fun _ ↦ True) h⟩ else .inl d

theorem chainTop_pos {n : ℕ} {T : CayleyTree n} (S : Sel T) {d : LabVert n}
    (h : ∃ b ∈ S.1 d, True) :
    chainTop S d = .inr ⟨d, selBetaMin (fun _ ↦ True) h⟩ := by
  classical dsimp only [chainTop]; rw [dite_eq_left h]

theorem chainTop_neg {n : ℕ} {T : CayleyTree n} (S : Sel T) {d : LabVert n}
    (h : ¬ ∃ b ∈ S.1 d, True) :
    chainTop S d = .inl d := by
  classical dsimp only [chainTop]; rw [dite_eq_right h]

private def phiProj {n : ℕ} {T : CayleyTree n} (S : Sel T) :
    LabVert n ⊕ SelVert S → LabVert n
  | .inl c => c
  | .inr ⟨c, _⟩ => c

private theorem phiProj_chainTop {n : ℕ} {T : CayleyTree n} (S : Sel T) (d : LabVert n) :
    phiProj S (chainTop S d) = d := by
  by_cases h : ∃ b ∈ S.1 d, True
  · rw [chainTop_pos S h]; rfl
  · rw [chainTop_neg S h]; rfl

private theorem phiProj_attachAt {n : ℕ} {T : CayleyTree n} (S : Sel T) (p : LabVert n)
    (m : ℕ) : phiProj S (attachAt S p m) = p := by
  by_cases hA : ∃ b ∈ S.1 p, m ≤ T.beta b
  · rw [attachAt_pos S p m hA]; rfl
  · rw [attachAt_neg S p m hA]; rfl

private theorem phiProj_phiParent_step {n : ℕ} {T : CayleyTree n} (S : Sel T)
    (w : LabVert n ⊕ SelVert S) :
    phiProj S (phiParent S w) = phiProj S w ∨
      phiProj S (phiParent S w) = T.isTree.treeParent T.root (phiProj S w) := by
  rcases w with c | ⟨c, b, hb⟩
  · by_cases hcr : c = T.root
    · subst hcr; rw [phiParent_inl_root]; exact Or.inl rfl
    · by_cases hSc : ∃ b ∈ S.1 c, True
      · rw [phiParent_inl_pos S hcr hSc]; exact Or.inl rfl
      · rw [phiParent_inl_neg S hcr hSc, phiProj_attachAt]; exact Or.inr rfl
  · by_cases hA : ∃ b' ∈ S.1 c, T.beta b' < T.beta b
    · rw [phiParent_inr_pos S hb hA]; exact Or.inl rfl
    · rw [phiParent_inr_neg S hb hA, phiProj_attachAt]; exact Or.inr rfl

private theorem phiParent_chainTop {n : ℕ} {T : CayleyTree n} (S : Sel T) {d : LabVert n}
    (hd : d ≠ T.root) :
    phiParent S (chainTop S d) = attachAt S (T.parent d) (T.beta d) := by
  by_cases hSd : ∃ b ∈ S.1 d, True
  · rw [chainTop_pos S hSd]
    obtain ⟨⟨hm1, _⟩, hmin⟩ := selBetaMin_spec (fun _ ↦ True) hSd
    have hnone : ¬ ∃ b' ∈ S.1 d, T.beta b' < T.beta (selBetaMin (fun _ ↦ True) hSd).1 := by
      rintro ⟨x, hx, hlt⟩; have := hmin x hx trivial; omega
    rw [phiParent_inr_neg S hm1 hnone]
  · rw [chainTop_neg S hSd, phiParent_inl_neg S hd hSd]

private theorem exists_iterate_eq_chainTop_of_proj {n : ℕ} {T : CayleyTree n} (S : Sel T)
    {d : LabVert n} :
    ∀ v : LabVert n ⊕ SelVert S, phiProj S v = d → ∃ k, (phiParent S)^[k] v = chainTop S d := by
  intro v hv
  by_cases hSd : ∃ b ∈ S.1 d, True
  · have hreach_inr : ∀ N b (hb : b ∈ S.1 d), T.beta b ≤ N →
        ∃ k, (phiParent S)^[k] (.inr ⟨d, b, hb⟩) = chainTop S d := by
      intro N; induction N with
      | zero =>
        intro b hb hle
        have h1 := (T.betaVert b).2.1
        change 1 ≤ T.beta b at h1
        omega
      | succ N ih =>
        intro b hb hle
        by_cases hA : ∃ b' ∈ S.1 d, T.beta b' < T.beta b
        · obtain ⟨⟨hb'1, hb'2⟩, _⟩ := selBetaMax_spec (fun x ↦ T.beta x < T.beta b) hA
          obtain ⟨k, hk⟩ :=
            ih (selBetaMax (fun x ↦ T.beta x < T.beta b) hA).1 hb'1 (by omega)
          refine ⟨k + 1, ?_⟩
          rw [Function.iterate_succ_apply, phiParent_inr_pos S hb hA]
          exact hk
        · have hmin : selBetaMin (fun _ ↦ True) hSd = ⟨b, hb⟩ :=
            selBetaMin_eq_of _ hSd hb trivial fun x hx _ ↦ not_lt.mp fun hlt ↦ hA ⟨x, hx, hlt⟩
          refine ⟨0, ?_⟩
          rw [Function.iterate_zero_apply, chainTop_pos S hSd, hmin]
    rcases v with c | ⟨c, b, hb⟩
    · have hcd : c = d := hv; subst hcd
      have hcr : c ≠ T.root := fun h ↦ by
        obtain ⟨b, hb, _⟩ := hSd
        have hb' : b ∈ S.1 T.root := h ▸ hb
        rw [S.apply_root] at hb'; exact Finset.notMem_empty b hb'
      let bmax := selBetaMax (fun _ ↦ True) hSd
      obtain ⟨k, hk⟩ := hreach_inr n bmax.1 bmax.2 (T.betaVert bmax.1).2.2
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply, phiParent_inl_pos S hcr hSd]
      exact hk
    · have hcd : c = d := hv; subst hcd
      exact hreach_inr n b hb (T.betaVert b).2.2
  · rcases v with c | ⟨c, b, hb⟩
    · have hcd : c = d := hv; subst hcd
      exact ⟨0, by rw [Function.iterate_zero_apply, chainTop_neg S hSd]⟩
    · have hcd : c = d := hv; subst hcd
      exact absurd ⟨b, hb, trivial⟩ hSd

theorem rawPhi_mem_descendants_chainTop_iff {n : ℕ} {T : CayleyTree n} (S : Sel T)
    (d i : LabVert n) :
    rawPhiEquiv S (.inl i) ∈ (rawPhi S).descendants (rawPhiEquiv S (chainTop S d)) ↔
      i ∈ T.descendants d := by
  rw [rawPhi_mem_descendants_iff, T.mem_descendants_iff]
  have hstep := phiProj_phiParent_step S
  constructor
  · rintro ⟨k, hk⟩
    have hanc := PhiTree.isAncestor_proj_of_iterate T.isTree (phiProj S) hstep k (.inl i)
    rw [hk, phiProj_chainTop] at hanc
    exact hanc
  · intro hanc
    obtain ⟨k, hk⟩ := phiParent_reach S (.inl i)
    have hroot : phiProj S ((phiParent S)^[k] (.inl i)) = T.root := by rw [hk]; rfl
    obtain ⟨j, _, hj⟩ := PhiTree.exists_iterate_proj_eq_of_isAncestor T.isTree (phiProj S) hstep
      k (.inl i) d hroot hanc
    obtain ⟨m, hm⟩ := exists_iterate_eq_chainTop_of_proj S ((phiParent S)^[j] (.inl i)) hj
    exact ⟨m + j, by rw [Function.iterate_add_apply, hm]⟩

theorem rawPhi_beta_chainTop {n : ℕ} {T : CayleyTree n} (S : Sel T) (d : LabVert n) :
    (rawPhi S).beta (rawPhiEquiv S (chainTop S d)) = T.beta d := by
  rw [RawGregTree.beta_eq_iff]
  refine ⟨⟨T.betaVert d, ?_, rfl⟩, fun i hi ↦ ?_⟩
  · rw [← rawPhiEquiv_inl S (T.betaVert d), rawPhi_mem_descendants_chainTop_iff]
    exact T.betaVert_mem_descendants d
  · rw [← rawPhiEquiv_inl S i, rawPhi_mem_descendants_chainTop_iff] at hi
    exact T.beta_le_of_mem_descendants hi

private theorem eq_chainTop_of_phiParent_eq_inl {n : ℕ} {T : CayleyTree n} (S : Sel T)
    {v : LabVert n ⊕ SelVert S} {p : LabVert n} (hv_root : v ≠ .inl (rootVert T.one_le))
    (hp : phiParent S v = .inl p) :
    T.parent (phiProj S v) = p ∧ phiProj S v ≠ T.root ∧ v = chainTop S (phiProj S v) ∧
      ¬ ∃ b ∈ S.1 p, T.beta (phiProj S v) ≤ T.beta b := by
  have hatt : ∀ c : LabVert n, attachAt S (T.parent c) (T.beta c) = .inl p →
      T.parent c = p ∧ ¬ ∃ b ∈ S.1 p, T.beta c ≤ T.beta b := fun c h ↦ by
    by_cases hA : ∃ b ∈ S.1 (T.parent c), T.beta c ≤ T.beta b
    · rw [attachAt_pos S (T.parent c) (T.beta c) hA] at h; cases h
    · rw [attachAt_neg S (T.parent c) (T.beta c) hA] at h
      obtain rfl := Sum.inl.inj h
      exact ⟨rfl, hA⟩
  rcases v with c | ⟨c, b, hb⟩
  · have hcr : c ≠ T.root := fun h ↦ hv_root (congrArg Sum.inl h)
    by_cases hSc : ∃ b ∈ S.1 c, True
    · rw [phiParent_inl_pos S hcr hSc] at hp; cases hp
    · rw [phiParent_inl_neg S hcr hSc] at hp
      obtain ⟨hpar, hnone⟩ := hatt c hp
      exact ⟨hpar, hcr, (chainTop_neg S hSc).symm, hnone⟩
  · have hcr : c ≠ T.root := fun h ↦ by
      have hb' : b ∈ S.1 T.root := h ▸ hb
      rw [S.apply_root] at hb'; exact Finset.notMem_empty b hb'
    have hSc : ∃ b' ∈ S.1 c, True := ⟨b, hb, trivial⟩
    by_cases hA : ∃ b' ∈ S.1 c, T.beta b' < T.beta b
    · rw [phiParent_inr_pos S hb hA] at hp; cases hp
    · rw [phiParent_inr_neg S hb hA] at hp
      obtain ⟨hpar, hnone⟩ := hatt c hp
      have hmin : selBetaMin (fun _ ↦ True) hSc = ⟨b, hb⟩ :=
        selBetaMin_eq_of _ hSc hb trivial fun x hx _ ↦ not_lt.mp fun hlt ↦ hA ⟨x, hx, hlt⟩
      exact ⟨hpar, hcr, by dsimp only [phiProj]; rw [chainTop_pos S hSc, hmin], hnone⟩

private theorem rawPhi_children_inl_iff_of_empty {n : ℕ} {T : CayleyTree n} (S : Sel T)
    {a : LabVert n} (ha : S.1 a = ∅) (v : LabVert n ⊕ SelVert S) :
    rawPhiEquiv S v ∈ (rawPhi S).children (.inl a) ↔
      ∃ x ∈ T.children a, v = chainTop S x := by
  rw [← rawPhiEquiv_inl S a, rawPhi_mem_children_iff]
  constructor
  · rintro ⟨hv_root, hpar⟩
    obtain ⟨hpx, hx_root, hv_eq, _⟩ := eq_chainTop_of_phiParent_eq_inl S hv_root hpar
    refine ⟨phiProj S v, (T.mem_children_iff).mpr ((T.isTree.treeParent_eq_iff hx_root).mp hpx),
      hv_eq⟩
  · rintro ⟨x, hx, rfl⟩
    have hx_ch := (T.mem_children_iff).mp hx
    have hx_root : x ≠ rootVert T.one_le := hx_ch.ne_root
    have hpar_x : T.parent x = a := T.isTree.isAncestor_treeParent_of_isChild hx_ch
    have hne : chainTop S x ≠ .inl (rootVert T.one_le) := by
      by_cases hSx : ∃ b ∈ S.1 x, True
      · rw [chainTop_pos S hSx]; simp
      · rw [chainTop_neg S hSx]; exact fun h ↦ hx_root (Sum.inl.inj h)
    have hnone : ¬ ∃ b ∈ S.1 a, T.beta x ≤ T.beta b := by rw [ha]; simp
    refine ⟨hne, ?_⟩
    rw [phiParent_chainTop S hx_root, hpar_x, attachAt_neg S a (T.beta x) hnone]

/-- The Cayley-to-Greg map $\varphi(S, T) \in \mathrm{GregTree}\, n$. -/
noncomputable def phi {n : ℕ} {T : CayleyTree n} (S : Sel T) : GregTree n :=
  GregTree.mk (rawPhi S)

theorem phi_def {n : ℕ} {T : CayleyTree n} (S : Sel T) :
    phi S = GregTree.mk (rawPhi S) := by rfl

theorem phi_empty {n : ℕ} (T : CayleyTree n) :
    phi (Sel.empty T) = (cayleyTreeEquivGregTreeZero T).1 := by
  rw [phi_def, cayleyTreeEquivGregTreeZero_apply_val, GregTree.mk_eq_mk_iff]
  have hsub : IsEmpty (SelVert (Sel.empty T)) := ⟨fun ⟨a, b, hb⟩ ↦ by simp at hb⟩
  let e := (Equiv.sumEmpty (LabVert n) (SelVert (Sel.empty T))).trans
    (labVertEquivGregVertOfEqZero (cayleyTreeEquivRawGregTreeZero_apply_unl T))
  refine PhiTree.mkRaw_iso_rawGregTree T.one_le _ _ _ _ _ (cayleyTreeEquivRawGregTreeZero T).1
    e (fun _ ↦ rfl) ?_
  rintro (c | ⟨a, b, hb⟩)
  · have h1 : e (.inl c) = .inl c := rfl
    have h2 : e (.inl (T.parent c)) = .inl (T.parent c) := rfl
    rw [h1, parent_cayleyTreeEquivRawGregTreeZero, ← h2]
    refine congrArg e ?_
    by_cases hcr : c = T.root
    · rw [hcr, phiParent_inl_root, T.parent_root]
    · have hSc : ¬ ∃ b ∈ (Sel.empty T).1 c, True := by simp
      have hA : ¬ ∃ x ∈ (Sel.empty T).1 (T.parent c), T.beta c ≤ T.beta x := by simp
      rw [phiParent_inl_neg (Sel.empty T) hcr hSc, attachAt_neg (Sel.empty T) _ _ hA]
  · simp at hb

private theorem min'_congr {α : Type*} [LinearOrder α] {s t : Finset α} (h : s = t)
    (hs : s.Nonempty) (ht : t.Nonempty) : s.min' hs = t.min' ht := by
  subst h; rfl

/-- Insertion step for $\varphi(S, T)$: restricting to `insert a I` (`a ∉ I`) applies `phiAt`
at `a` with `beta`-set `(S.1 a).image T.beta`. -/
theorem phi_restrict_insert {n : ℕ} {T : CayleyTree n} (S : Sel T) (I : Finset (LabVert n))
    {a : LabVert n} (ha : a ∉ I) :
    phi (S.restrict (insert a I)) = phiAt a ((S.1 a).image T.beta) (phi (S.restrict I)) := by
  classical
  let S₁ := S.restrict I
  let S₂ := S.restrict (insert a I)
  let B := (S.1 a).image T.beta
  have hS1a : S₁.1 a = ∅ := by simp [S₁, ha]
  have hS2a : S₂.1 a = S.1 a := by simp [S₂]
  have hS_ne : ∀ {c : LabVert n}, c ≠ a → S₂.1 c = S₁.1 c := fun {c} hca ↦ by
    by_cases hcI : c ∈ I <;> simp [S₁, S₂, hca, hcI]
  have hB_sub : B ⊆ (rawPhi S₁).improperBetaSet a := by
    intro m hm
    obtain ⟨b, hbS, rfl⟩ := Finset.mem_image.mp hm
    have hb_imp := S.2 a hbS
    have hb_ch : b ∈ T.children a := T.improperChildren_subset_children a hb_imp
    have hb_lt : T.beta b < a.1 := (T.mem_improperChildren_iff.mp hb_imp).2
    rw [RawGregTree.mem_improperBetaSet_iff]
    refine ⟨rawPhiEquiv S₁ (chainTop S₁ b),
      (rawPhi_children_inl_iff_of_empty S₁ hS1a _).mpr ⟨b, hb_ch, rfl⟩, ?_, ?_⟩
    · rw [rawPhi_beta_chainTop]; exact hb_lt
    · exact rawPhi_beta_chainTop S₁ b
  have hB_inter : B ∩ (rawPhi S₁).improperBetaSet a = B := Finset.inter_eq_left.mpr hB_sub
  let selVertSplit : SelVert S₂ ≃ SelVert S₁ ⊕ {b : LabVert n // b ∈ S.1 a} :=
    { toFun := fun ⟨c, b, hb⟩ ↦
        if hca : c = a then .inr ⟨b, by subst hca; rwa [← hS2a]⟩
        else .inl ⟨c, b, by rwa [← hS_ne hca]⟩
      invFun := Sum.elim
        (fun ⟨c, b, hb⟩ ↦ ⟨c, b, by
          have hc : c ∈ I ∧ b ∈ S.1 c := (S.mem_restrict_iff I).mp hb
          exact (S.mem_restrict_iff (insert a I)).mpr ⟨Finset.mem_insert_of_mem hc.1, hc.2⟩⟩)
        (fun ⟨b, hb⟩ ↦ ⟨a, b, by rwa [hS2a]⟩)
      left_inv := fun ⟨c, b, hb⟩ ↦ by
        dsimp only; split_ifs with hca
        · subst hca; rfl
        · rfl
      right_inv := by
        rintro (⟨c, b, hb⟩ | ⟨b, hb⟩)
        · have hcI : c ∈ I := ((S.mem_restrict_iff I).mp hb).1
          have hca : c ≠ a := fun h ↦ ha (h ▸ hcI)
          change (if h : c = a then _ else _) = _
          rw [dite_eq_right hca]
        · change (if h : a = a then _ else _) = _
          rw [dite_eq_left rfl] }
  let eqB : {b : LabVert n // b ∈ S.1 a} ≃ {m : ℕ // m ∈ B ∩ (rawPhi S₁).improperBetaSet a} :=
    { toFun := fun ⟨b, hb⟩ ↦
        ⟨T.beta b, Finset.mem_inter.mpr
          ⟨Finset.mem_image_of_mem T.beta hb, hB_sub (Finset.mem_image_of_mem T.beta hb)⟩⟩
      invFun := fun ⟨m, hm⟩ ↦
        let hex := Finset.mem_image.mp (Finset.mem_inter.mp hm).1
        ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
      left_inv := fun ⟨b, hb⟩ ↦ Subtype.ext <| by
        let hex := Finset.mem_image.mp (Finset.mem_inter.mp
          (Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem T.beta hb,
            hB_sub (Finset.mem_image_of_mem T.beta hb)⟩)).1
        exact T.beta_injOn_improperChildren a (S.2 a (Classical.choose_spec hex).1) (S.2 a hb)
          (Classical.choose_spec hex).2
      right_inv := fun ⟨m, hm⟩ ↦ Subtype.ext <|
        (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_inter.mp hm).1)).2 }
  let g : (LabVert n ⊕ SelVert S₂) ≃
      (GregVert n (rawPhi S₁).unl ⊕ {m : ℕ // m ∈ B ∩ (rawPhi S₁).improperBetaSet a}) :=
    ((Equiv.sumCongr (Equiv.refl _) selVertSplit).trans (Equiv.sumAssoc _ _ _).symm).trans
      (Equiv.sumCongr (rawPhiEquiv S₁) eqB)
  let f : (LabVert n ⊕ SelVert S₂) ≃ GregVert n (rawPhiAt a B (rawPhi S₁)).unl :=
    g.trans (rawPhiAtEquiv (rawPhi S₁) a B)
  have hf_inl : ∀ i : LabVert n, f (.inl i) = .inl i := fun i ↦ by
    change rawPhiAtEquiv (rawPhi S₁) a B (.inl (rawPhiEquiv S₁ (.inl i))) = .inl i
    rw [rawPhiEquiv_inl, rawPhiAtEquiv_inl_inl]
  have hg_inl : ∀ i : LabVert n, g (.inl i) = .inl (rawPhiEquiv S₁ (.inl i)) := fun _ ↦ rfl
  have hg_inr_ne : ∀ {c b} (hca : c ≠ a) (hb2 : b ∈ S₂.1 c) (hb1 : b ∈ S₁.1 c),
      g (.inr ⟨c, b, hb2⟩) = .inl (rawPhiEquiv S₁ (.inr ⟨c, b, hb1⟩)) := by
    intro c b hca hb2 hb1
    dsimp only [g, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, selVertSplit]
    change Equiv.sumCongr (rawPhiEquiv S₁) eqB
      ((Equiv.sumAssoc (LabVert n) (SelVert S₁) _).symm
        (.inr (if h : c = a then _ else _))) = _
    rw [dite_eq_right hca]; rfl
  have hg_inr_eq : ∀ {b} (hb2 : b ∈ S₂.1 a) (hbS : b ∈ S.1 a),
      g (.inr ⟨a, b, hb2⟩) = .inr (eqB ⟨b, hbS⟩) := by
    intro b hb2 hbS
    dsimp only [g, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, selVertSplit]
    change Equiv.sumCongr (rawPhiEquiv S₁) eqB
      ((Equiv.sumAssoc (LabVert n) (SelVert S₁) _).symm
        (.inr (if h : a = a then _ else _))) = _
    rw [dite_eq_left rfl]; rfl
  have hg_attach_ne : ∀ {p : LabVert n} (hpa : p ≠ a) (m : ℕ),
      g (attachAt S₂ p m) = .inl (rawPhiEquiv S₁ (attachAt S₁ p m)) := fun {p} hpa m ↦ by
    have hA_iff : (∃ b ∈ S₂.1 p, m ≤ T.beta b) ↔ (∃ b ∈ S₁.1 p, m ≤ T.beta b) := by
      rw [hS_ne hpa]
    by_cases hA2 : ∃ b ∈ S₂.1 p, m ≤ T.beta b
    · have hA1 : ∃ b ∈ S₁.1 p, m ≤ T.beta b := hA_iff.mp hA2
      rw [attachAt_pos S₂ p m hA2, attachAt_pos S₁ p m hA1]
      have hsel_eq : (selBetaMin (fun b ↦ m ≤ T.beta b) hA2).1 =
          (selBetaMin (fun b ↦ m ≤ T.beta b) hA1).1 := by
        obtain ⟨⟨hm1, hm2⟩, hle⟩ := selBetaMin_spec (fun b ↦ m ≤ T.beta b) hA2
        have hm1' : (selBetaMin (fun b ↦ m ≤ T.beta b) hA2).1 ∈ S₁.1 p := by
          rw [← hS_ne hpa]; exact hm1
        have h := selBetaMin_eq_of (fun b ↦ m ≤ T.beta b) hA1 hm1' hm2 fun x hx hmx ↦
          hle x (by rw [hS_ne hpa]; exact hx) hmx
        exact (congrArg Subtype.val h).symm
      have hb1 : (selBetaMin (fun b ↦ m ≤ T.beta b) hA2).1 ∈ S₁.1 p := by
        rw [← hS_ne hpa]; exact (selBetaMin _ hA2).2
      have hpair : (⟨p, (selBetaMin (fun b ↦ m ≤ T.beta b) hA2).1, hb1⟩ : SelVert S₁) =
          ⟨p, selBetaMin (fun b ↦ m ≤ T.beta b) hA1⟩ :=
        congrArg (Sigma.mk p) (Subtype.ext hsel_eq)
      rw [hg_inr_ne hpa _ hb1, hpair]
    · have hA1 : ¬ ∃ b ∈ S₁.1 p, m ≤ T.beta b := mt hA_iff.mpr hA2
      rw [attachAt_neg S₂ p m hA2, attachAt_neg S₁ p m hA1]; rfl
  have hbeta_min_eq : ∀ {Q : ℕ → Prop} [DecidablePred Q]
      (hA2 : ∃ b ∈ S₂.1 a, Q (T.beta b))
      (hS : ((B ∩ (rawPhi S₁).improperBetaSet a).filter Q).Nonempty),
      T.beta (selBetaMin (fun b ↦ Q (T.beta b)) hA2).1 =
        ((B ∩ (rawPhi S₁).improperBetaSet a).filter Q).min' hS := by
    intro Q _ hA2 hS
    obtain ⟨⟨hm1, hm2⟩, hmin⟩ := selBetaMin_spec (fun b ↦ Q (T.beta b)) hA2
    have hm1' : (selBetaMin (fun b ↦ Q (T.beta b)) hA2).1 ∈ S.1 a := by
      rw [← hS2a]; exact hm1
    refine le_antisymm ?_ (Finset.min'_le _ _ (Finset.mem_filter.mpr
      ⟨Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem T.beta hm1',
        hB_sub (Finset.mem_image_of_mem T.beta hm1')⟩, hm2⟩))
    have hmem := Finset.mem_filter.mp (Finset.min'_mem _ hS)
    obtain ⟨b, hbS, hb_eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hmem.1).1
    rw [← hb_eq]
    exact hmin b (by rw [hS2a]; exact hbS) (hb_eq ▸ hmem.2)
  have hbeta_max_eq : ∀ {Q : ℕ → Prop} [DecidablePred Q]
      (hA2 : ∃ b ∈ S₂.1 a, Q (T.beta b))
      (hS : ((B ∩ (rawPhi S₁).improperBetaSet a).filter Q).Nonempty),
      T.beta (selBetaMax (fun b ↦ Q (T.beta b)) hA2).1 =
        ((B ∩ (rawPhi S₁).improperBetaSet a).filter Q).max' hS := by
    intro Q _ hA2 hS
    obtain ⟨⟨hm1, hm2⟩, hmax⟩ := selBetaMax_spec (fun b ↦ Q (T.beta b)) hA2
    have hm1' : (selBetaMax (fun b ↦ Q (T.beta b)) hA2).1 ∈ S.1 a := by
      rw [← hS2a]; exact hm1
    refine le_antisymm (Finset.le_max' _ _ (Finset.mem_filter.mpr
      ⟨Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem T.beta hm1',
        hB_sub (Finset.mem_image_of_mem T.beta hm1')⟩, hm2⟩)) ?_
    have hmem := Finset.mem_filter.mp (Finset.max'_mem _ hS)
    obtain ⟨b, hbS, hb_eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hmem.1).1
    rw [← hb_eq]
    exact hmax b (by rw [hS2a]; exact hbS) (hb_eq ▸ hmem.2)
  have hbeta_top_eq : ∀ (hA2 : ∃ b ∈ S₂.1 a, True)
      (hB' : (B ∩ (rawPhi S₁).improperBetaSet a).Nonempty),
      T.beta (selBetaMax (fun _ ↦ True) hA2).1 =
        (B ∩ (rawPhi S₁).improperBetaSet a).max' hB' := by
    intro hA2 hB'
    obtain ⟨⟨hm1, _⟩, hmax⟩ := selBetaMax_spec (fun _ ↦ True) hA2
    have hm1' : (selBetaMax (fun _ ↦ True) hA2).1 ∈ S.1 a := by
      rw [← hS2a]; exact hm1
    refine le_antisymm (Finset.le_max' _ _ (Finset.mem_inter.mpr
      ⟨Finset.mem_image_of_mem T.beta hm1', hB_sub (Finset.mem_image_of_mem T.beta hm1')⟩)) ?_
    have hmem := Finset.max'_mem _ hB'
    obtain ⟨b, hbS, hb_eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hmem).1
    rw [← hb_eq]
    exact hmax b (by rw [hS2a]; exact hbS) trivial
  rw [phi_def, phi_def, phiAt_mk, GregTree.mk_eq_mk_iff]
  dsimp only [rawPhi]
  refine PhiTree.mkRaw_iso_rawGregTree T.one_le (SelVert S₂) (phiParent S₂)
    (phiParent_root S₂) (phiParent_reach S₂) (phiParent_deg S₂)
    (rawPhiAt a B (rawPhi S₁)) f hf_inl fun v ↦ ?_
  dsimp only [f, Equiv.trans_apply]
  rw [rawPhiAt_parent_apply]
  apply congrArg (rawPhiAtEquiv (rawPhi S₁) a B)
  rcases v with c | ⟨c, b, hb2⟩
  · change rawPhiAtParentAux (rawPhi S₁) a B (.inl (rawPhiEquiv S₁ (.inl c))) =
      g (phiParent S₂ (.inl c))
    rw [rawPhiEquiv_inl]
    by_cases hca : c = a
    · subst hca
      by_cases hSc : ∃ b ∈ S.1 c, True
      · have hc_root : c ≠ T.root := fun h ↦ by
          obtain ⟨b, hb, _⟩ := hSc; rw [h, S.apply_root] at hb; exact Finset.notMem_empty b hb
        have hSc2 : ∃ b ∈ S₂.1 c, True := by rw [hS2a]; exact hSc
        have hB' : (B ∩ (rawPhi S₁).improperBetaSet c).Nonempty := by
          obtain ⟨b, hb, _⟩ := hSc
          exact ⟨T.beta b, Finset.mem_inter.mpr
            ⟨Finset.mem_image_of_mem T.beta hb, hB_sub (Finset.mem_image_of_mem T.beta hb)⟩⟩
        have hbS : (selBetaMax (fun _ ↦ True) hSc2).1 ∈ S.1 c := by
          rw [← hS2a]; exact (selBetaMax _ hSc2).2
        rw [rawPhiAtParentAux_inl_self_pos (rawPhi S₁) c B hB', phiParent_inl_pos S₂ hc_root hSc2,
          hg_inr_eq (selBetaMax _ hSc2).2 hbS]
        apply congrArg Sum.inr; apply Subtype.ext
        exact (hbeta_top_eq hSc2 hB').symm
      · have hB' : ¬ (B ∩ (rawPhi S₁).improperBetaSet c).Nonempty := fun ⟨m, hm⟩ ↦ by
          obtain ⟨b, hb, _⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hm).1
          exact hSc ⟨b, hb, trivial⟩
        have hSc2 : ¬ ∃ b ∈ S₂.1 c, True := by rw [hS2a]; exact hSc
        rw [rawPhiAtParentAux_inl_self_neg (rawPhi S₁) c B hB']
        by_cases hcr : c = T.root
        · subst hcr
          rw [phiParent_inl_root, ← rawPhiEquiv_inl S₁ T.root, rawPhi_parent_apply,
            phiParent_inl_root]
          rfl
        · have hSc1 : ¬ ∃ b ∈ S₁.1 c, True := by rw [hS1a]; simp
          have hpc : T.parent c ≠ c := fun h ↦ by
            rw [T.parent_def] at h
            exact T.graph.ne_of_adj (T.isTree.isChild_treeParent hcr).adj h
          rw [phiParent_inl_neg S₂ hcr hSc2, hg_attach_ne hpc, ← rawPhiEquiv_inl S₁ c,
            rawPhi_parent_apply, phiParent_inl_neg S₁ hcr hSc1]
    · have hne_a : (rawPhiEquiv S₁ (.inl c)) ≠ .inl a := by
        rw [rawPhiEquiv_inl]; exact fun h ↦ hca (Sum.inl.inj h)
      by_cases hch : rawPhiEquiv S₁ (.inl c) ∈ (rawPhi S₁).children (.inl a)
      · obtain ⟨x, hx_ch, hx_eq⟩ := (rawPhi_children_inl_iff_of_empty S₁ hS1a (.inl c)).mp hch
        have hxc : x = c := by
          have := congrArg (phiProj S₁) hx_eq; rw [phiProj_chainTop] at this; exact this.symm
        obtain rfl := hxc.symm
        have hSc1 : ¬ ∃ b ∈ S₁.1 c, True := by
          by_contra h
          rw [chainTop_pos S₁ h] at hx_eq; cases hx_eq
        have hSc2 : ¬ ∃ b ∈ S₂.1 c, True := by rw [hS_ne hca]; exact hSc1
        have hc_root : c ≠ T.root := ((T.mem_children_iff).mp hx_ch).ne_root
        have hpar_c : T.parent c = a :=
          T.isTree.isAncestor_treeParent_of_isChild ((T.mem_children_iff).mp hx_ch)
        have hbeta_c : (rawPhi S₁).beta (rawPhiEquiv S₁ (.inl c)) = T.beta c := by
          rw [hx_eq, rawPhi_beta_chainTop]
        rw [rawPhiEquiv_inl] at hch hbeta_c
        by_cases hS : ((B ∩ (rawPhi S₁).improperBetaSet a).filter fun y ↦
            (rawPhi S₁).beta (.inl c) ≤ y).Nonempty
        · have hA2 : ∃ b ∈ S₂.1 a, T.beta c ≤ T.beta b := by
            obtain ⟨y, hy⟩ := hS
            have hmem := Finset.mem_filter.mp hy
            obtain ⟨b, hbS, hb_eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hmem.1).1
            exact ⟨b, by rw [hS2a]; exact hbS, by rw [hb_eq, ← hbeta_c]; exact hmem.2⟩
          have hbS : (selBetaMin (fun b ↦ T.beta c ≤ T.beta b) hA2).1 ∈ S.1 a := by
            rw [← hS2a]; exact (selBetaMin _ hA2).2
          rw [rawPhiAtParentAux_inl_child_pos (rawPhi S₁) a B hch hS,
            phiParent_inl_neg S₂ hc_root hSc2, hpar_c,
            attachAt_pos S₂ a (T.beta c) hA2, hg_inr_eq (selBetaMin _ hA2).2 hbS]
          apply congrArg Sum.inr; apply Subtype.ext
          have hS' : ((B ∩ (rawPhi S₁).improperBetaSet a).filter fun y ↦ T.beta c ≤ y).Nonempty :=
            by rwa [← hbeta_c]
          exact (min'_congr (by simp only [hbeta_c]) hS hS').trans (hbeta_min_eq hA2 hS').symm
        · have hA2 : ¬ ∃ b ∈ S₂.1 a, T.beta c ≤ T.beta b := by
            rintro ⟨b, hb2, hle⟩
            rw [hS2a] at hb2
            exact hS ⟨T.beta b, Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
              ⟨Finset.mem_image_of_mem T.beta hb2, hB_sub (Finset.mem_image_of_mem T.beta hb2)⟩,
              by rwa [hbeta_c]⟩⟩
          rw [rawPhiAtParentAux_inl_child_neg (rawPhi S₁) a B hch hS,
            phiParent_inl_neg S₂ hc_root hSc2, hpar_c, attachAt_neg S₂ a (T.beta c) hA2]
          rw [hg_inl a, rawPhiEquiv_inl]
      · rw [rawPhiEquiv_inl] at hne_a hch
        rw [rawPhiAtParentAux_inl_other (rawPhi S₁) a B hne_a hch, ← rawPhiEquiv_inl S₁ c,
          rawPhi_parent_apply]
        by_cases hcr : c = T.root
        · subst hcr; rw [phiParent_inl_root, phiParent_inl_root]; rfl
        · by_cases hSc1 : ∃ b ∈ S₁.1 c, True
          · have hSc2 : ∃ b ∈ S₂.1 c, True := by rw [hS_ne hca]; exact hSc1
            rw [phiParent_inl_pos S₁ hcr hSc1, phiParent_inl_pos S₂ hcr hSc2]
            have hsel : (selBetaMax (fun _ ↦ True) hSc2).1 =
                (selBetaMax (fun _ ↦ True) hSc1).1 := by
              obtain ⟨⟨hm1, _⟩, hmax⟩ := selBetaMax_spec (fun _ ↦ True) hSc2
              have hm1' : (selBetaMax (fun _ ↦ True) hSc2).1 ∈ S₁.1 c := by
                rw [← hS_ne hca]; exact hm1
              exact (congrArg Subtype.val (selBetaMax_eq_of _ hSc1 hm1' trivial fun x hx _ ↦
                hmax x (by rw [hS_ne hca]; exact hx) trivial)).symm
            have hb1 : (selBetaMax (fun _ ↦ True) hSc2).1 ∈ S₁.1 c := by
              rw [← hS_ne hca]; exact (selBetaMax _ hSc2).2
            have hpair : (⟨c, (selBetaMax (fun _ ↦ True) hSc2).1, hb1⟩ : SelVert S₁) =
                ⟨c, selBetaMax (fun _ ↦ True) hSc1⟩ :=
              congrArg (Sigma.mk c) (Subtype.ext hsel)
            rw [hg_inr_ne hca _ hb1, hpair]
          · have hSc2 : ¬ ∃ b ∈ S₂.1 c, True := by rw [hS_ne hca]; exact hSc1
            have hpc : T.parent c ≠ a := fun hpar ↦ hch <| by
              rw [← rawPhiEquiv_inl S₁ c]
              refine (rawPhi_children_inl_iff_of_empty S₁ hS1a (.inl c)).mpr
                ⟨c, (T.mem_children_iff).mpr ?_, (chainTop_neg S₁ hSc1).symm⟩
              rw [← hpar, T.parent_def]; exact T.isTree.isChild_treeParent hcr
            rw [phiParent_inl_neg S₁ hcr hSc1, phiParent_inl_neg S₂ hcr hSc2, hg_attach_ne hpc]
  · by_cases hca : c = a
    · subst hca
      have hbS : b ∈ S.1 c := by rw [← hS2a]; exact hb2
      have hc_root : c ≠ T.root := fun h ↦ by
        rw [h, S.apply_root] at hbS; exact Finset.notMem_empty b hbS
      have hpc : T.parent c ≠ c := fun h ↦ by
        rw [T.parent_def] at h
        exact T.graph.ne_of_adj (T.isTree.isChild_treeParent hc_root).adj h
      have hmB : T.beta b ∈ B ∩ (rawPhi S₁).improperBetaSet c :=
        Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem T.beta hbS,
          hB_sub (Finset.mem_image_of_mem T.beta hbS)⟩
      have heqB : eqB ⟨b, hbS⟩ = ⟨T.beta b, hmB⟩ := rfl
      rw [hg_inr_eq hb2 hbS, heqB]
      by_cases hS : ((B ∩ (rawPhi S₁).improperBetaSet c).filter fun y ↦ y < T.beta b).Nonempty
      · have hA2 : ∃ b' ∈ S₂.1 c, T.beta b' < T.beta b := by
          obtain ⟨y, hy⟩ := hS
          have hmem := Finset.mem_filter.mp hy
          obtain ⟨b', hb'S, hb'_eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hmem.1).1
          exact ⟨b', by rw [hS2a]; exact hb'S, by rw [hb'_eq]; exact hmem.2⟩
        have hb'S : (selBetaMax (fun b' ↦ T.beta b' < T.beta b) hA2).1 ∈ S.1 c := by
          rw [← hS2a]; exact (selBetaMax _ hA2).2
        rw [rawPhiAtParentAux_inr_pos (rawPhi S₁) c B hmB hS, phiParent_inr_pos S₂ hb2 hA2,
          hg_inr_eq (selBetaMax _ hA2).2 hb'S]
        apply congrArg Sum.inr; apply Subtype.ext
        exact (hbeta_max_eq hA2 hS).symm
      · have hA2 : ¬ ∃ b' ∈ S₂.1 c, T.beta b' < T.beta b := by
          rintro ⟨b', hb'2, hlt⟩
          rw [hS2a] at hb'2
          exact hS ⟨T.beta b', Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
            ⟨Finset.mem_image_of_mem T.beta hb'2, hB_sub (Finset.mem_image_of_mem T.beta hb'2)⟩,
            hlt⟩⟩
        have hSc1 : ¬ ∃ b' ∈ S₁.1 c, True := by rw [hS1a]; simp
        rw [rawPhiAtParentAux_inr_neg (rawPhi S₁) c B hmB hS, phiParent_inr_neg S₂ hb2 hA2,
          hg_attach_ne hpc, ← rawPhiEquiv_inl S₁ c, rawPhi_parent_apply,
          phiParent_inl_neg S₁ hc_root hSc1]
    · have hb1 : b ∈ S₁.1 c := by rw [← hS_ne hca]; exact hb2
      have hc_root : c ≠ T.root := fun h ↦ by
        rw [h, S₁.apply_root] at hb1; exact Finset.notMem_empty b hb1
      rw [hg_inr_ne hca hb2 hb1]
      have hne_a : rawPhiEquiv S₁ (.inr ⟨c, b, hb1⟩) ≠ .inl a := fun h ↦ by
        have := congrArg (rawPhiEquiv S₁).symm h
        rw [Equiv.symm_apply_apply, rawPhiEquiv_symm_inl] at this; cases this
      by_cases hch : rawPhiEquiv S₁ (.inr ⟨c, b, hb1⟩) ∈ (rawPhi S₁).children (.inl a)
      · obtain ⟨x, hx_ch, hx_eq⟩ :=
          (rawPhi_children_inl_iff_of_empty S₁ hS1a (.inr ⟨c, b, hb1⟩)).mp hch
        have hxc : x = c := by
          have := congrArg (phiProj S₁) hx_eq; rw [phiProj_chainTop] at this; exact this.symm
        obtain rfl := hxc.symm
        have hSc1 : ∃ b' ∈ S₁.1 c, True := ⟨b, hb1, trivial⟩
        rw [chainTop_pos S₁ hSc1] at hx_eq
        have hmin_eq : selBetaMin (fun _ ↦ True) hSc1 = ⟨b, hb1⟩ :=
          eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj hx_eq)).2.symm
        have hA1 : ¬ ∃ b' ∈ S₁.1 c, T.beta b' < T.beta b := by
          rintro ⟨b', hb', hlt⟩
          have hle := (selBetaMin_spec (fun _ ↦ True) hSc1).2 b' hb' trivial
          rw [hmin_eq] at hle; dsimp only at hle; omega
        have hA2 : ¬ ∃ b' ∈ S₂.1 c, T.beta b' < T.beta b := by rw [hS_ne hca]; exact hA1
        have hpar_c : T.parent c = a :=
          T.isTree.isAncestor_treeParent_of_isChild ((T.mem_children_iff).mp hx_ch)
        have hbeta_c : (rawPhi S₁).beta (rawPhiEquiv S₁ (.inr ⟨c, b, hb1⟩)) = T.beta c := by
          rw [← hmin_eq, ← chainTop_pos S₁ hSc1, rawPhi_beta_chainTop]
        by_cases hS : ((B ∩ (rawPhi S₁).improperBetaSet a).filter fun y ↦
            (rawPhi S₁).beta (rawPhiEquiv S₁ (.inr ⟨c, b, hb1⟩)) ≤ y).Nonempty
        · have hA2' : ∃ b' ∈ S₂.1 a, T.beta c ≤ T.beta b' := by
            obtain ⟨y, hy⟩ := hS
            have hmem := Finset.mem_filter.mp hy
            obtain ⟨b', hb'S, hb'_eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hmem.1).1
            exact ⟨b', by rw [hS2a]; exact hb'S, by rw [hb'_eq, ← hbeta_c]; exact hmem.2⟩
          have hb'S : (selBetaMin (fun b' ↦ T.beta c ≤ T.beta b') hA2').1 ∈ S.1 a := by
            rw [← hS2a]; exact (selBetaMin _ hA2').2
          rw [rawPhiAtParentAux_inl_child_pos (rawPhi S₁) a B hch hS,
            phiParent_inr_neg S₂ hb2 hA2, hpar_c,
            attachAt_pos S₂ a (T.beta c) hA2', hg_inr_eq (selBetaMin _ hA2').2 hb'S]
          apply congrArg Sum.inr; apply Subtype.ext
          have hS' : ((B ∩ (rawPhi S₁).improperBetaSet a).filter fun y ↦ T.beta c ≤ y).Nonempty :=
            by rwa [← hbeta_c]
          exact (min'_congr (by simp only [hbeta_c]) hS hS').trans (hbeta_min_eq hA2' hS').symm
        · have hA_neg : ¬ ∃ b' ∈ S₂.1 a, T.beta c ≤ T.beta b' := by
            rintro ⟨b', hb'2, hle⟩
            rw [hS2a] at hb'2
            exact hS ⟨T.beta b', Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
              ⟨Finset.mem_image_of_mem T.beta hb'2, hB_sub (Finset.mem_image_of_mem T.beta hb'2)⟩,
              by rwa [hbeta_c]⟩⟩
          rw [rawPhiAtParentAux_inl_child_neg (rawPhi S₁) a B hch hS,
            phiParent_inr_neg S₂ hb2 hA2, hpar_c, attachAt_neg S₂ a (T.beta c) hA_neg]
          rw [hg_inl a, rawPhiEquiv_inl]
      · rw [rawPhiAtParentAux_inl_other (rawPhi S₁) a B hne_a hch, rawPhi_parent_apply]
        by_cases hA1 : ∃ b' ∈ S₁.1 c, T.beta b' < T.beta b
        · have hA2 : ∃ b' ∈ S₂.1 c, T.beta b' < T.beta b := by rw [hS_ne hca]; exact hA1
          rw [phiParent_inr_pos S₁ hb1 hA1, phiParent_inr_pos S₂ hb2 hA2]
          have hsel : (selBetaMax (fun x ↦ T.beta x < T.beta b) hA2).1 =
              (selBetaMax (fun x ↦ T.beta x < T.beta b) hA1).1 := by
            obtain ⟨⟨hm1, hm2⟩, hmax⟩ := selBetaMax_spec (fun x ↦ T.beta x < T.beta b) hA2
            have hm1' : (selBetaMax (fun x ↦ T.beta x < T.beta b) hA2).1 ∈ S₁.1 c := by
              rw [← hS_ne hca]; exact hm1
            exact (congrArg Subtype.val (selBetaMax_eq_of _ hA1 hm1' hm2 fun x hx hx2 ↦
              hmax x (by rw [hS_ne hca]; exact hx) hx2)).symm
          have hb1' : (selBetaMax (fun x ↦ T.beta x < T.beta b) hA2).1 ∈ S₁.1 c := by
            rw [← hS_ne hca]; exact (selBetaMax _ hA2).2
          have hpair : (⟨c, (selBetaMax (fun x ↦ T.beta x < T.beta b) hA2).1, hb1'⟩ : SelVert S₁) =
              ⟨c, selBetaMax (fun x ↦ T.beta x < T.beta b) hA1⟩ :=
            congrArg (Sigma.mk c) (Subtype.ext hsel)
          rw [hg_inr_ne hca _ hb1', hpair]
        · have hA2 : ¬ ∃ b' ∈ S₂.1 c, T.beta b' < T.beta b := by rw [hS_ne hca]; exact hA1
          have hSc1 : ∃ b' ∈ S₁.1 c, True := ⟨b, hb1, trivial⟩
          have hmin_eq : selBetaMin (fun _ ↦ True) hSc1 = ⟨b, hb1⟩ :=
            selBetaMin_eq_of _ hSc1 hb1 trivial fun x hx _ ↦ not_lt.mp fun hlt ↦ hA1 ⟨x, hx, hlt⟩
          have hpc : T.parent c ≠ a := fun hpar ↦ hch <|
            (rawPhi_children_inl_iff_of_empty S₁ hS1a (.inr ⟨c, b, hb1⟩)).mpr
              ⟨c, (T.mem_children_iff).mpr (by
                rw [← hpar, T.parent_def]; exact T.isTree.isChild_treeParent hc_root),
                by rw [chainTop_pos S₁ hSc1, hmin_eq]⟩
          rw [phiParent_inr_neg S₁ hb1 hA1, phiParent_inr_neg S₂ hb2 hA2, hg_attach_ne hpc]

/-- Number of unlabelled vertices of $\varphi(S, T)$. -/
theorem unl_phi {n : ℕ} {T : CayleyTree n} (S : Sel T) :
    (phi S).unl = ∑ a ∈ T.imppSet, (S.1 a).card := by
  rw [phi_def, GregTree.unl_mk, rawPhi_unl]

/-- Labelled vertex `a` is an improper parent in $\varphi(S, T)$ iff `a ∈ T.imppSet` and
`T.maxImproperChild a ha ∉ S.1 a`. -/
theorem isImproperParentLabelled_phi_iff {n : ℕ} {T : CayleyTree n} (S : Sel T)
    (a : LabVert n) :
    (phi S).isImproperParentLabelled a ↔
      ∃ ha : a ∈ T.imppSet, T.maxImproperChild a ha ∉ S.1 a := by
  rw [phi_def, GregTree.isImproperParentLabelled_iff, GregTree.betaLabelled_mk]
  by_cases ha : a ∈ T.imppSet
  · refine ⟨fun hne ↦ ⟨ha, fun hmS ↦ hne ?_⟩, fun ⟨ha', hmS⟩ ↦ ?_⟩
    · refine le_antisymm ((rawPhi S).beta_le_self a) ?_
      have hle_all : ∀ i : LabVert n, .inl i ∈ (rawPhi S).descendants (.inl a) → a.1 ≤ i.1 := by
        intro i hi
        rw [← rawPhiEquiv_inl S i, ← rawPhiEquiv_inl S a, rawPhi_mem_descendants_iff] at hi
        obtain ⟨k, hk⟩ := hi
        cases k with
        | zero =>
          dsimp at hk; obtain rfl := Sum.inl.inj hk; exact le_rfl
        | succ k =>
          rw [Function.iterate_succ_apply'] at hk
          let v := (phiParent S)^[k] (.inl i)
          have hv_root : v ≠ .inl (rootVert T.one_le) := fun hvr ↦ by
            have : phiParent S v = .inl (rootVert T.one_le) := by rw [hvr, phiParent_root]
            rw [hk] at this
            have ha_root : a = T.root := Sum.inl.inj this
            exact T.root_notMem_imppSet (ha_root ▸ ha)
          obtain ⟨hpar, _, _, hnone⟩ := eq_chainTop_of_phiParent_eq_inl S hv_root hk
          let c := phiProj S v
          have hpar_c : T.parent c = a := hpar
          have hc_anc : T.isTree.IsAncestor T.root c i := by
            have := PhiTree.isAncestor_proj_of_iterate T.isTree (phiProj S)
              (phiProj_phiParent_step S) k (.inl i)
            exact this
          have hc_le : T.beta c ≤ i.1 :=
            T.beta_le_of_mem_descendants ((T.mem_descendants_iff).mpr hc_anc)
          have hm_lt : T.beta (T.maxImproperChild a ha) < T.beta c :=
            not_le.mp fun hle ↦ hnone ⟨T.maxImproperChild a ha, hmS, hle⟩
          have ha_le : a.1 ≤ T.beta c := by
            by_contra hlt
            have hc_imp : c ∈ T.improperChildren a := by
              rw [T.mem_improperChildren_iff, T.mem_children_iff]
              have hc_root : c ≠ T.root := fun hcr ↦ by
                have hpc := hpar_c; rw [hcr, T.parent_root] at hpc
                exact T.root_notMem_imppSet (hpc ▸ ha)
              rw [T.parent_def] at hpar_c
              exact ⟨(T.isTree.treeParent_eq_iff hc_root).mp hpar_c, not_le.mp hlt⟩
            have hle_m := T.beta_le_maxImproperChild ha hc_imp
            omega
          omega
      rw [RawGregTree.beta_def]
      exact hle_all ((rawPhi S).betaVert (.inl a))
        ((rawPhi S).inl_betaVert_mem_descendants (.inl a))
    · let m := T.maxImproperChild a ha'
      have hm_imp : m ∈ T.improperChildren a := T.maxImproperChild_mem a ha'
      have hm_ch : m ∈ T.children a := T.improperChildren_subset_children a hm_imp
      have hm_lt : T.beta m < a.1 := (T.mem_improperChildren_iff.mp hm_imp).2
      have hm_root : m ≠ rootVert T.one_le := ((T.mem_children_iff).mp hm_ch).ne_root
      have hpar_m : T.parent m = a :=
        T.isTree.isAncestor_treeParent_of_isChild ((T.mem_children_iff).mp hm_ch)
      have hnone : ¬ ∃ b ∈ S.1 a, T.beta m ≤ T.beta b := by
        rintro ⟨b, hbS, hle⟩
        have hle_m := T.beta_le_maxImproperChild ha' (S.2 a hbS)
        have hbm : b = m :=
          T.beta_injOn_improperChildren a (S.2 a hbS) hm_imp (le_antisymm hle_m hle)
        exact hmS (by change m ∈ S.1 a; rw [← hbm]; exact hbS)
      have hstep : phiParent S (chainTop S m) = .inl a := by
        rw [phiParent_chainTop S hm_root, hpar_m, attachAt_neg S a (T.beta m) hnone]
      have hi_desc : .inl (T.betaVert m) ∈ (rawPhi S).descendants (.inl a) := by
        have h1 : rawPhiEquiv S (.inl (T.betaVert m)) ∈
            (rawPhi S).descendants (rawPhiEquiv S (chainTop S m)) := by
          rw [rawPhi_mem_descendants_chainTop_iff]; exact T.betaVert_mem_descendants m
        have h2 : rawPhiEquiv S (chainTop S m) ∈
            (rawPhi S).descendants (rawPhiEquiv S (.inl a)) := by
          rw [rawPhi_mem_descendants_iff]; exact ⟨1, by simpa using hstep⟩
        rw [rawPhiEquiv_inl] at h1 h2
        exact (rawPhi S).descendants_subset_of_mem_descendants h2 h1
      have hle := (rawPhi S).beta_le_of_mem_descendants hi_desc
      change (rawPhi S).beta (.inl a) ≤ T.beta m at hle
      omega
  · have hSa : S.1 a = ∅ := S.apply_eq_empty_of_notMem_imppSet ha
    have hct : chainTop S a = .inl a := chainTop_neg S (by rw [hSa]; simp)
    have hbeta : (rawPhi S).beta (.inl a) = T.beta a := by
      have := rawPhi_beta_chainTop S a; rwa [hct, rawPhiEquiv_inl] at this
    have heq : T.beta a = a.1 := by
      by_contra hne
      exact ha ((T.mem_imppSet_iff).mpr ((T.isImproperParent_iff_beta_ne a).mpr hne))
    simp [ha, hbeta, heq]

/-- Number of improper parents of $\varphi(S, T)$. -/
theorem impp_phi {n : ℕ} {T : CayleyTree n} (S : Sel T) :
    (phi S).impp =
      (T.imppSet.filter fun a ↦ ∃ ha : a ∈ T.imppSet, T.maxImproperChild a ha ∉ S.1 a).card := by
  classical
  rw [GregTree.impp_eq_ncard_labVert, Set.ncard_eq_toFinset_card']
  congr 1; ext a
  simp only [Set.mem_toFinset, Set.mem_ofPred_eq, isImproperParentLabelled_phi_iff,
    Finset.mem_filter]
  exact ⟨fun ⟨ha, hm⟩ ↦ ⟨ha, ha, hm⟩, fun ⟨_, h⟩ ↦ h⟩

/-- Root degree of $\varphi(S, T)$ equals `T.degRoot`. -/
theorem degRoot_phi {n : ℕ} {T : CayleyTree n} (S : Sel T) : (phi S).degRoot = T.degRoot := by
  classical
  rw [phi_def, GregTree.degRoot_mk, RawGregTree.degRoot_def, CayleyTree.degRoot_def]
  have hroot : (rawPhi S).root = .inl T.root := rfl
  rw [hroot]; symm
  refine Finset.card_bij (fun c _ ↦ rawPhiEquiv S (chainTop S c)) ?_ ?_ ?_
  · intro c hc
    exact (rawPhi_children_inl_iff_of_empty S S.apply_root _).mpr ⟨c, hc, rfl⟩
  · intro c₁ _ c₂ _ heq
    have h := congrArg (phiProj S) ((rawPhiEquiv S).injective heq)
    rwa [phiProj_chainTop, phiProj_chainTop] at h
  · intro w hw
    obtain ⟨v, rfl⟩ := (rawPhiEquiv S).surjective w
    obtain ⟨c, hc, rfl⟩ := (rawPhi_children_inl_iff_of_empty S S.apply_root v).mp hw
    exact ⟨c, hc, rfl⟩

private theorem mem_takeWhile_true_phi {α : Type*} {p : α → Bool} {x : α} :
    ∀ {l : List α}, x ∈ l.takeWhile p → p x = true
  | [], h => nomatch h
  | a :: l, h => by
    rw [List.takeWhile_cons] at h; split_ifs at h with ha
    · rcases List.mem_cons.mp h with rfl | hl; exacts [ha, mem_takeWhile_true_phi hl]
    · exact nomatch h

private theorem head_dropWhile_false_phi {α : Type*} {p : α → Bool} :
    ∀ {l : List α} (h : l.dropWhile p ≠ []), p ((l.dropWhile p).head h) = false
  | [], h => absurd rfl h
  | a :: l, h => by
    cases hpa : p a with
    | true =>
      have h' : l.dropWhile p ≠ [] := by simpa [List.dropWhile_cons, hpa] using h
      simpa [List.dropWhile_cons, hpa] using head_dropWhile_false_phi (l := l) h'
    | false => simp [hpa]

private theorem list_append_eq_of_nodup_mid_phi {α : Type*} {b : α} :
    ∀ {a₁ a₂ t₁ t₂ : List α}, (a₁ ++ b :: t₁).Nodup →
      a₁ ++ b :: t₁ = a₂ ++ b :: t₂ → a₁ = a₂ ∧ t₁ = t₂
  | [], [], _, _, _, h => by simpa using h
  | [], y :: ys, _, t₂, hnd, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    rcases h with ⟨rfl, htail⟩
    have hmem : b ∈ ys ++ b :: t₂ := by simp
    rw [← htail] at hmem; exact absurd hmem (List.nodup_cons.mp hnd).1
  | x :: xs, [], t₁, _, hnd, h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    rcases h with ⟨rfl, htail⟩
    exact absurd (by simp : x ∈ xs ++ x :: t₁) (List.nodup_cons.mp hnd).1
  | x :: xs, y :: ys, t₁, t₂, hnd, h => by
    simp only [List.cons_append, List.cons.injEq] at h; rcases h with ⟨rfl, htail⟩
    obtain ⟨h1, h2⟩ := list_append_eq_of_nodup_mid_phi (List.nodup_cons.mp hnd).2 htail
    exact ⟨congrArg (x :: ·) h1, h2⟩

private theorem takeWhile_append_eq_left_phi {α : Type*} (p : α → Bool) (A B : List α)
    (hA : ∀ x ∈ A, p x = true) (hB : B ≠ []) (hhead : p (B.head hB) = false) :
    (A ++ B).takeWhile p = A := by
  induction A with
  | nil =>
    cases B with
    | nil => exact absurd rfl hB
    | cons y ys => simp [show p y = false from hhead]
  | cons x xs ih =>
    have hx : p x = true := hA x List.mem_cons_self
    simp only [List.cons_append, List.takeWhile_cons, hx, ↓reduceIte]
    exact congrArg (x :: ·) (ih fun z hz ↦ hA z (List.mem_cons_of_mem x hz))

private theorem isTree_uniquePath_parent_support {V : Type*}
    {G : SimpleGraph V} (hG : G.IsTree) {root b : V} (hb : b ≠ root) :
    (hG.uniquePath root b).support =
      (hG.uniquePath root (hG.treeParent root b)).support ++ [b] := by
  have hc := hG.isChild_treeParent hb
  have hpath := hG.isAcyclic.path_concat (hG.uniquePath_isPath root (hG.treeParent root b))
    (hG.uniquePath_isPath root b) hc.adj hc.isAncestor
  rw [hpath, SimpleGraph.Walk.support_concat]

private theorem isTree_uniquePath_split_parent {V : Type*}
    {G : SimpleGraph V} (hG : G.IsTree) {root b i : V} (hb : b ≠ root)
    (hanc : hG.IsAncestor root b i) :
    (hG.uniquePath root i).support =
      (hG.uniquePath root (hG.treeParent root b)).support ++ (hG.uniquePath b i).support := by
  have hsupp := congrArg SimpleGraph.Walk.support (hG.uniquePath_append_of_mem_support hanc)
  rw [SimpleGraph.Walk.support_append, isTree_uniquePath_parent_support hG hb,
    List.append_assoc] at hsupp
  have htail : b :: (hG.uniquePath b i).support.tail = (hG.uniquePath b i).support := by
    have hne := SimpleGraph.Walk.support_ne_nil (hG.uniquePath b i)
    have hhead := SimpleGraph.Walk.head_support (hG.uniquePath b i)
    cases hs : (hG.uniquePath b i).support with
    | nil => exact absurd hs hne
    | cons z zs =>
      have hz : z = b := by simpa [hs] using hhead
      subst hz; rfl
  simpa [htail] using hsupp.symm

private theorem cayleyTree_gapHead_step {n : ℕ} (T : CayleyTree n) {i : LabVert n}
    (hi : i ≠ T.root) :
    T.gapHead i ≠ T.root ∧ (T.parent (T.gapHead i)).1 < i.1 ∧ i ∈ T.descendants (T.gapHead i) := by
  let p : LabVert n → Bool := fun j ↦ decide (i.1 ≤ j.1)
  let L := (T.isTree.uniquePath T.root i).support
  have hrev_nil : L.reverse ≠ [] := List.reverse_ne_nil_iff.mpr (SimpleGraph.Walk.support_ne_nil _)
  have hp_head : p (L.reverse.head hrev_nil) = true := by
    rw [List.head_reverse, SimpleGraph.Walk.getLast_support]; exact decide_eq_true le_rfl
  have hlast : L.reverse.getLast hrev_nil = T.root := by
    rw [List.getLast_reverse, SimpleGraph.Walk.head_support]
  have hp_last : p (L.reverse.getLast hrev_nil) = false := by
    rw [hlast, decide_eq_false_iff_not, not_le]
    have := i.2.1; have : T.root.1 = 1 := rfl
    have : i.1 ≠ 1 := fun h ↦ hi (Subtype.ext h); omega
  let pref := L.reverse.takeWhile p; let rest := L.reverse.dropWhile p
  have hsplit : pref ++ rest = L.reverse := List.takeWhile_append_dropWhile
  have hpref_ne : pref ≠ [] := by
    cases h : L.reverse with
    | nil => exact absurd h hrev_nil
    | cons x xs =>
      have hx : p x = true := by simpa [h] using hp_head
      rw [show pref = x :: xs.takeWhile p by simp [pref, h, hx]]; exact List.cons_ne_nil _ _
  have hrest_ne : rest ≠ [] := fun h0 ↦ by
    rw [h0, List.append_nil] at hsplit
    have hmem : L.reverse.getLast hrev_nil ∈ pref := by rw [hsplit]; exact List.getLast_mem hrev_nil
    have hbt := mem_takeWhile_true_phi hmem
    rw [hp_last] at hbt; cases hbt
  let b := pref.getLast hpref_ne; let a := rest.head hrest_ne
  have ha_false : p a = false := head_dropWhile_false_phi hrest_ne
  have hpref_rev_ne : pref.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hpref_ne
  have hb_eq : T.gapHead i = b := by
    have hgap_eq : T.gap i = pref.reverse := T.gap_def i
    rw [T.gapHead_def]; simpa only [hgap_eq] using List.head_reverse hpref_rev_ne
  have hL_eq : L = rest.reverse ++ pref.reverse := by
    simpa [List.reverse_append] using (congrArg List.reverse hsplit).symm
  obtain ⟨t₁, ht₁⟩ : ∃ t₁, pref.reverse = b :: t₁ := by
    cases hp : pref.reverse with
    | nil => exact absurd hp hpref_rev_ne
    | cons z zs =>
      have hz : z = b := by
        simpa [hp] using (List.head_reverse hpref_rev_ne : pref.reverse.head hpref_rev_ne = b)
      exact ⟨zs, hz ▸ rfl⟩
  have hb_mem : b ∈ L := by rw [hL_eq, ht₁]; simp
  have hb_ne : b ≠ T.root := fun hbr ↦ by
    have hbt : p (pref.getLast hpref_ne) = true :=
      mem_takeWhile_true_phi (List.getLast_mem hpref_ne)
    change p b = true at hbt; rw [hbr, ← hlast, hp_last] at hbt; cases hbt
  have hsupp_parent : (T.isTree.uniquePath T.root b).support =
      (T.isTree.uniquePath T.root (T.parent b)).support ++ [b] := by
    rw [T.parent_def]; exact isTree_uniquePath_parent_support T.isTree hb_ne
  have hLb : L = (T.isTree.uniquePath T.root (T.parent b)).support ++
      (b :: (T.isTree.uniquePath b i).support.tail) := by
    have hsupp :=
      congrArg SimpleGraph.Walk.support (T.isTree.uniquePath_append_of_mem_support hb_mem)
    rw [SimpleGraph.Walk.support_append, hsupp_parent, List.append_assoc] at hsupp
    simpa using hsupp.symm
  have hL_split1 : L = rest.reverse ++ b :: t₁ := by rwa [ht₁] at hL_eq
  have hrest_eq : rest.reverse = (T.isTree.uniquePath T.root (T.parent b)).support :=
    (list_append_eq_of_nodup_mid_phi
      (hL_split1 ▸ (T.isTree.uniquePath_isPath T.root i).support_nodup)
      (hL_split1.symm.trans hLb)).1
  have ha_parent : a = T.parent b := by
    have hrev_ne' : rest.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hrest_ne
    have hlast_r : rest.reverse.getLast hrev_ne' = a := List.getLast_reverse hrev_ne'
    rw [← hlast_r]; simp_rw [hrest_eq]; exact SimpleGraph.Walk.getLast_support _
  rw [hb_eq]
  refine ⟨hb_ne, ?_, (T.mem_descendants_iff).mpr ((T.isTree.isAncestor_def T.root b i).mpr hb_mem)⟩
  rw [← ha_parent]; exact not_le.mp (decide_eq_false_iff_not.mp ha_false)

private theorem cayleyTree_gapHead_eq_of {n : ℕ} (T : CayleyTree n) {i b : LabVert n}
    (hb_ne : b ≠ T.root) (hi_desc : i ∈ T.descendants b)
    (hbeta : T.beta b = i.1) (hp : (T.parent b).1 < i.1) :
    T.gapHead i = b := by
  have hb_anc : T.isTree.IsAncestor T.root b i := (T.mem_descendants_iff).mp hi_desc
  have hL_eq : (T.isTree.uniquePath T.root i).support =
      (T.isTree.uniquePath T.root (T.parent b)).support ++ (T.isTree.uniquePath b i).support := by
    rw [T.parent_def]; exact isTree_uniquePath_split_parent T.isTree hb_ne hb_anc
  let p : LabVert n → Bool := fun j ↦ decide (i.1 ≤ j.1)
  have hA : ∀ x ∈ (T.isTree.uniquePath b i).support.reverse, p x = true := fun x hx ↦ by
    rw [List.mem_reverse] at hx
    have hbx : T.isTree.IsAncestor T.root b x := by
      have := T.isTree.isAncestor_iff_dist_add_dist_eq.mp hb_anc
      have := T.isTree.dist_add_dist_eq_of_mem_uniquePath_support hx
      have := T.isTree.connected.dist_triangle (u := T.root) (v := b) (w := x)
      have := T.isTree.connected.dist_triangle (u := T.root) (v := x) (w := i)
      exact T.isTree.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
    exact decide_eq_true (hbeta ▸ T.beta_le_of_mem_descendants ((T.mem_descendants_iff).mpr hbx))
  have hB_ne : (T.isTree.uniquePath T.root (T.parent b)).support.reverse ≠ [] :=
    List.reverse_ne_nil_iff.mpr (SimpleGraph.Walk.support_ne_nil _)
  have hB_head : p ((T.isTree.uniquePath T.root (T.parent b)).support.reverse.head hB_ne) =
      false := by
    rw [List.head_reverse, SimpleGraph.Walk.getLast_support, decide_eq_false_iff_not, not_le]
    exact hp
  have hgap : T.gap i = (T.isTree.uniquePath b i).support := by
    rw [T.gap_def, hL_eq, List.reverse_append,
      takeWhile_append_eq_left_phi p _ _ hA hB_ne hB_head, List.reverse_reverse]
  rw [T.gapHead_def]; simp [hgap]

private theorem rawGregTree_gapHead_eq_of {n : ℕ} (R : RawGregTree n) {i : LabVert n}
    (w : GregVert n R.unl) (hw_ne : w ≠ R.root) (hi_desc : .inl i ∈ R.descendants w)
    (hbeta : R.beta w = i.1) (par : LabVert n) (hpar : R.parent w = .inl par) (hp : par.1 < i.1) :
    R.gapHead i = w := by
  have hw_anc : R.isTree.IsAncestor R.root w (.inl i) := (R.mem_descendants_iff).mp hi_desc
  have hL_eq : (R.isTree.uniquePath R.root (.inl i)).support =
      (R.isTree.uniquePath R.root (R.parent w)).support ++
        (R.isTree.uniquePath w (.inl i)).support := by
    rw [R.parent_def]; exact isTree_uniquePath_split_parent R.isTree hw_ne hw_anc
  let p : GregVert n R.unl → Bool := Sum.elim (fun j ↦ decide (i.1 ≤ j.1)) (fun _ ↦ true)
  have hA : ∀ x ∈ (R.isTree.uniquePath w (.inl i)).support.reverse, p x = true := fun x hx ↦ by
    rw [List.mem_reverse] at hx
    have hwx : R.isTree.IsAncestor R.root w x := by
      have := R.isTree.isAncestor_iff_dist_add_dist_eq.mp hw_anc
      have := R.isTree.dist_add_dist_eq_of_mem_uniquePath_support hx
      have := R.isTree.connected.dist_triangle (u := R.root) (v := w) (w := x)
      have := R.isTree.connected.dist_triangle (u := R.root) (v := x) (w := .inl i)
      exact R.isTree.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
    rcases x with j | k
    · change decide (i.1 ≤ j.1) = true
      have hle := R.beta_le_of_mem_descendants ((R.mem_descendants_iff).mpr hwx)
      have hxj : R.beta w ≤ R.beta (.inl j) := R.beta_le_of_mem_descendants
        (R.descendants_subset_of_mem_descendants ((R.mem_descendants_iff).mpr hwx)
          (R.inl_betaVert_mem_descendants (.inl j)))
      have hj := R.beta_le_self j
      exact decide_eq_true (by omega)
    · rfl
  have hB_ne : (R.isTree.uniquePath R.root (R.parent w)).support.reverse ≠ [] :=
    List.reverse_ne_nil_iff.mpr (SimpleGraph.Walk.support_ne_nil _)
  have hB_head : p ((R.isTree.uniquePath R.root (R.parent w)).support.reverse.head hB_ne) =
      false := by
    rw [List.head_reverse, SimpleGraph.Walk.getLast_support, hpar]
    exact decide_eq_false_iff_not.mpr (not_le.mpr hp)
  have hgap : R.gap i = (R.isTree.uniquePath w (.inl i)).support := by
    rw [R.gap_def, hL_eq, List.reverse_append,
      takeWhile_append_eq_left_phi p _ _ hA hB_ne hB_head, List.reverse_reverse]
  rw [R.gapHead_def]; simp [hgap]

/-- Labelled vertex `i` is leading in $\varphi(S, T)$ iff `i` is leading in `T`. -/
theorem isLeading_phi_iff {n : ℕ} {T : CayleyTree n} (S : Sel T) (i : LabVert n) :
    (phi S).isLeading i ↔ T.isLeading i := by
  rw [phi_def, GregTree.isLeading_mk]
  by_cases hir : i = T.root
  · subst hir
    exact ⟨fun _ ↦ T.isLeading_root, fun _ ↦ (rawPhi S).isLeading_root⟩
  · constructor
    · intro hi
      obtain ⟨hw_ne, par, hpar, hp_lt⟩ := (rawPhi S).gap_step_of_ne hir
      let w := (rawPhi S).gapHead i
      obtain ⟨v, hv⟩ := (rawPhiEquiv S).surjective w
      have hv_root : v ≠ .inl (rootVert T.one_le) := fun h ↦ by
        exact hw_ne (by change w = _; rw [← hv, h, rawPhiEquiv_inl]; rfl)
      have hpar_v : phiParent S v = .inl par := by
        apply (rawPhiEquiv S).injective
        rw [← rawPhi_parent_apply, hv, hpar, rawPhiEquiv_inl]
      obtain ⟨hpar_proj, hproj_root, hv_ct, _⟩ := eq_chainTop_of_phiParent_eq_inl S hv_root hpar_v
      let b := phiProj S v
      have hi_desc : i ∈ T.descendants b := by
        rw [← rawPhi_mem_descendants_chainTop_iff S b i, ← hv_ct, hv, rawPhiEquiv_inl]
        exact (rawPhi S).inl_mem_descendants_gapHead i
      have hbeta_b : T.beta b = i.1 := by
        rw [← rawPhi_beta_chainTop S b, ← hv_ct, hv]; exact hi
      have hgap_b : T.gapHead i = b :=
        cayleyTree_gapHead_eq_of T hproj_root hi_desc hbeta_b
          (by rw [← hpar_proj] at hp_lt; exact hp_lt)
      rw [T.isLeading_iff, hgap_b, hbeta_b]
    · intro hi
      obtain ⟨hb_ne, hp_lt, hi_desc⟩ := cayleyTree_gapHead_step T hir
      let b := T.gapHead i
      have hbeta_b : T.beta b = i.1 := hi
      let w := rawPhiEquiv S (chainTop S b)
      have hw_ne : w ≠ (rawPhi S).root := fun h ↦ by
        have hroot : (rawPhi S).root = .inl (rootVert T.one_le) := rfl
        have h1 := congrArg (rawPhiEquiv S).symm h
        rw [Equiv.symm_apply_apply, hroot, rawPhiEquiv_symm_inl] at h1
        have h2 := congrArg (phiProj S) h1
        rw [phiProj_chainTop] at h2
        exact hb_ne h2
      have hi_desc' : .inl i ∈ (rawPhi S).descendants w := by
        rw [← rawPhiEquiv_inl S i]; exact (rawPhi_mem_descendants_chainTop_iff S b i).mpr hi_desc
      have hbeta_w : (rawPhi S).beta w = i.1 := by
        rw [rawPhi_beta_chainTop S b]; exact hbeta_b
      have hnone : ¬ ∃ b' ∈ S.1 (T.parent b), T.beta b ≤ T.beta b' := by
        rintro ⟨b', hb', hle⟩
        have hlt := (T.mem_improperChildren_iff.mp (S.2 (T.parent b) hb')).2
        change (T.parent b).1 < i.1 at hp_lt
        rw [hbeta_b] at hle
        omega
      have hpar_w : (rawPhi S).parent w = .inl (T.parent b) := by
        dsimp only [w]
        rw [rawPhi_parent_apply, phiParent_chainTop S hb_ne,
          attachAt_neg S (T.parent b) (T.beta b) hnone, rawPhiEquiv_inl]
      have hgap_w : (rawPhi S).gapHead i = w :=
        rawGregTree_gapHead_eq_of (rawPhi S) w hw_ne hi_desc' hbeta_w (T.parent b) hpar_w hp_lt
      rw [RawGregTree.isLeading_iff, hgap_w, hbeta_w]

/-- Number of leading vertices of $\varphi(S, T)$ equals `T.lead`. -/
theorem lead_phi {n : ℕ} {T : CayleyTree n} (S : Sel T) : (phi S).lead = T.lead := by
  rw [GregTree.lead_eq_ncard, CayleyTree.lead_eq_ncard]
  congr 1; ext i; exact isLeading_phi_iff S i

end PhiSection

end Papers.arxiv_1905_02083

end

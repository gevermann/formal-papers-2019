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

public import Papers.arxiv_1905_02083.CayleySelection
public import PaperLib.Logic.ProofTheory.Rewriting

/-!
# Unlabelled-Vertex Contraction, Confluence via Newman's Lemma, and $\psi$

This module formalizes the rewriting system on Greg trees from Section 4 of Lucas Randazzo,
*"Arboretum for a generalization of Ramanujan polynomials"* (`arXiv:1905.02083v1`), under
standard Lean axioms:

1. **Max-$\beta$ child and contraction (`RawGregTree.maxBetaChild`, `rawContractUnl`,
   `MaxBetaStep`)**: contracting an unlabelled vertex `k` into its unique child `j = maxBetaChild k`
   with maximum $\beta$-value decreases `unl` by `1` while preserving tree structure and $\beta$ at
   all remaining vertices (`rawContractUnl_beta_eq_of_ne`, `rawContractUnl_beta_maxBetaChild`).
2. **Termination, local confluence, and Newman's Lemma (`psi`)**: `MaxBetaStep` is terminating
   (`isTerminating_maxBetaStep`) and locally confluent (`isLocallyConfluent_maxBetaStep`), hence
   confluent (`isConfluent_maxBetaStep`) by
   `Relation.isConfluent_of_isTerminating_of_isLocallyConfluent`. Normal forms coincide with
   `G.unl = 0` (`isNormalForm_maxBetaStep_iff`), yielding the canonical inverse map
   `psi : GregTree n → CayleyTree n`.

## Main declarations

- `RawGregTree.maxBetaChild`, `RawGregTree.maxBetaChild_mem`, `RawGregTree.beta_lt_maxBetaChild`,
  `RawGregTree.beta_le_maxBetaChild`, `RawGregTree.beta_maxBetaChild`,
  `RawGregTree.maxBetaChild_eq_of`, `RawGregTree.iso_maxBetaChild_eq`
- `rawContractUnl`, `rawContractUnlEquiv`, `rawContractUnlLift`, `rawContractUnl_unl`,
  `rawContractUnl_parent_apply`, `rawContractUnl_mem_children_iff`, `rawContractUnl_beta_eq_of_ne`,
  `rawContractUnl_beta_maxBetaChild`, `rawContractUnl_iso_of_iso`
- `MaxBetaStep`, `maxBetaStep_def`, `maxBetaStep_iff`, `unl_succ_of_maxBetaStep`
- `isTerminating_maxBetaStep`, `isLocallyConfluent_maxBetaStep`, `isConfluent_maxBetaStep`,
  `isNormalForm_maxBetaStep_iff`
- `psi`, `psi_def`, `cayleyTreeEquivGregTreeZero_psi`, `reflTransGen_maxBetaStep_psi`,
  `psi_eq_of_reflTransGen`

## Source correspondence

- `greg.tex` (Section 4, lines 358–362, `figures/phi2.tex`).

## Formalization notes

See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1905_02083

/-! ### 1. Max-$\beta$ Child and One-Step Contraction -/

section Contraction

namespace RawGregTree

private theorem children_inr_nonempty {n : ℕ} (R : RawGregTree n) (k : Fin R.unl) :
    (R.children (.inr k)).Nonempty :=
  Finset.card_pos.mp (by have := R.two_le_card_children_inr k; omega)

private theorem beta_image_children_inr_nonempty {n : ℕ} (R : RawGregTree n) (k : Fin R.unl) :
    ((R.children (.inr k)).image R.beta).Nonempty :=
  (children_inr_nonempty R k).image R.beta

/-- Unique child of unlabelled vertex `k` maximizing `R.beta`
(`greg.tex:362`, `figures/phi2.tex`). -/
noncomputable def maxBetaChild {n : ℕ} (R : RawGregTree n) (k : Fin R.unl) :
    GregVert n R.unl := by
  classical
  exact Classical.choose (Finset.mem_image.mp
    (Finset.max'_mem ((R.children (.inr k)).image R.beta) (beta_image_children_inr_nonempty R k)))

theorem maxBetaChild_mem {n : ℕ} (R : RawGregTree n) (k : Fin R.unl) :
    R.maxBetaChild k ∈ R.children (.inr k) := by
  classical
  exact (Classical.choose_spec (Finset.mem_image.mp (Finset.max'_mem
    ((R.children (.inr k)).image R.beta) (beta_image_children_inr_nonempty R k)))).1

theorem beta_maxBetaChild {n : ℕ} (R : RawGregTree n) (k : Fin R.unl) :
    R.beta (R.maxBetaChild k) =
      ((R.children (.inr k)).image R.beta).max'
        ((Finset.card_pos.mp
          (lt_of_lt_of_le (by decide : 0 < 2) (R.two_le_card_children_inr k))).image R.beta) := by
  classical
  exact (Classical.choose_spec (Finset.mem_image.mp (Finset.max'_mem
    ((R.children (.inr k)).image R.beta) (beta_image_children_inr_nonempty R k)))).2

theorem beta_le_maxBetaChild {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    {c : GregVert n R.unl} (hc : c ∈ R.children (.inr k)) :
    R.beta c ≤ R.beta (R.maxBetaChild k) := by
  classical
  rw [R.beta_maxBetaChild k]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem R.beta hc)

theorem beta_lt_maxBetaChild {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    {c : GregVert n R.unl} (hc : c ∈ R.children (.inr k)) (hne : c ≠ R.maxBetaChild k) :
    R.beta c < R.beta (R.maxBetaChild k) := by
  refine lt_of_le_of_ne (R.beta_le_maxBetaChild k hc) fun heq ↦ hne ?_
  exact R.beta_injOn_children (.inr k) hc (R.maxBetaChild_mem k) heq

theorem maxBetaChild_eq_of {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    {j : GregVert n R.unl} (hj : j ∈ R.children (.inr k))
    (hmax : ∀ c ∈ R.children (.inr k), R.beta c ≤ R.beta j) :
    R.maxBetaChild k = j :=
  R.beta_injOn_children (.inr k) (R.maxBetaChild_mem k) hj
    (le_antisymm (hmax _ (R.maxBetaChild_mem k)) (R.beta_le_maxBetaChild k hj))

theorem iso_maxBetaChild_eq {n : ℕ} {R₁ R₂ : RawGregTree n} (e : R₁.graph ≃g R₂.graph)
    (he : ∀ i : LabVert n, e (.inl i) = .inl i) (k : Fin R₁.unl) :
    R₂.maxBetaChild (R₁.isoUnlEquiv e he k) = e (R₁.maxBetaChild k) := by
  apply R₂.maxBetaChild_eq_of
  · rw [← RawGregTree.map_inr_eq_inr_isoUnlEquiv e he k, RawGregTree.iso_children_eq e he,
      Finset.mem_map]
    exact ⟨R₁.maxBetaChild k, R₁.maxBetaChild_mem k, rfl⟩
  · intro c hc
    rw [← RawGregTree.map_inr_eq_inr_isoUnlEquiv e he k, RawGregTree.iso_children_eq e he,
      Finset.mem_map] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    change R₂.beta (e c₀) ≤ R₂.beta (e (R₁.maxBetaChild k))
    rw [RawGregTree.iso_beta_eq e he c₀, RawGregTree.iso_beta_eq e he (R₁.maxBetaChild k)]
    exact R₁.beta_le_maxBetaChild k hc₀

theorem mem_descendants_iff_iterate_parent {n : ℕ} {R : RawGregTree n}
    {u v : GregVert n R.unl} : v ∈ R.descendants u ↔ ∃ m : ℕ, R.parent^[m] v = u := by
  rw [R.mem_descendants_iff]
  constructor
  · intro hanc
    suffices ∀ d (x : GregVert n R.unl), R.graph.vertexLength R.root x = d →
        R.isTree.IsAncestor R.root u x → ∃ m : ℕ, R.parent^[m] x = u from this _ v rfl hanc
    intro d; induction d with
    | zero =>
      intro x hx hu
      obtain rfl := R.isTree.vertexLength_eq_zero_iff.mp hx
      exact ⟨0, (R.isTree.isAncestor_root_iff.mp hu).symm⟩
    | succ d ih =>
      intro x hx hu
      have hne : x ≠ R.root := fun h ↦ by subst h; simp at hx
      rcases (R.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hne).mp hu with rfl | hpar
      · exact ⟨0, rfl⟩
      · have hlen := R.isTree.vertexLength_treeParent_add_one hne
        rw [← R.parent_def] at hpar hlen
        obtain ⟨m, hm⟩ := ih (R.parent x) (by omega) hpar
        exact ⟨m + 1, by rw [Function.iterate_succ_apply, hm]⟩
  · rintro ⟨m, hk⟩; induction m generalizing v with
    | zero => dsimp at hk; subst hk; exact R.isTree.isAncestor_refl R.root v
    | succ m ih =>
      rw [Function.iterate_succ_apply] at hk
      rcases eq_or_ne v R.root with rfl | hne
      · rw [R.parent_root] at hk; exact ih hk
      · have hc := R.isTree.treeParent_isAncestor hne
        rw [← R.parent_def] at hc
        exact R.isTree.isAncestor_trans (ih hk) hc

end RawGregTree

private def contractLift {n : ℕ} (R : RawGregTree n) (k : Fin R.unl) :
    (LabVert n ⊕ {m : Fin R.unl // m ≠ k}) → GregVert n R.unl
  | .inl i => .inl i
  | .inr m => .inr m.1

private def contractUnlift {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    (v : GregVert n R.unl) (hv : v ≠ .inr k) : LabVert n ⊕ {m : Fin R.unl // m ≠ k} :=
  match v with
  | .inl i => .inl i
  | .inr m => .inr ⟨m, fun h ↦ hv (congrArg Sum.inr h)⟩

private theorem contractLift_ne {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    (v : LabVert n ⊕ {m : Fin R.unl // m ≠ k}) : contractLift R k v ≠ .inr k := by
  cases v with
  | inl _ => simp [contractLift]
  | inr m => intro h; exact m.2 (Sum.inr.inj h)

private theorem contractLift_injective {n : ℕ} (R : RawGregTree n) (k : Fin R.unl) :
    Function.Injective (contractLift R k) := by
  rintro (i₁ | ⟨m₁, h₁⟩) (i₂ | ⟨m₂, h₂⟩) h
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · cases h
  · cases h
  · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))

private theorem contractLift_contractUnlift {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    (v : GregVert n R.unl) (hv : v ≠ .inr k) :
    contractLift R k (contractUnlift R k v hv) = v := by
  cases v <;> rfl

/-- Raw parent map on `GregVert n R.unl` for contracting `k` into `R.maxBetaChild k`. -/
noncomputable def rawContractUnlParentAux {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    (v : GregVert n R.unl) : GregVert n R.unl := by
  classical
  exact if v = R.maxBetaChild k then R.parent (.inr k)
  else if R.parent v = .inr k then R.maxBetaChild k
  else R.parent v

private theorem rawContractUnlParentAux_eq_max {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    {v : GregVert n R.unl} (h : v = R.maxBetaChild k) :
    rawContractUnlParentAux R k v = R.parent (.inr k) := by
  classical dsimp only [rawContractUnlParentAux]; rw [ite_eq_left h]

private theorem rawContractUnlParentAux_eq_child {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    {v : GregVert n R.unl} (h1 : v ≠ R.maxBetaChild k) (h2 : R.parent v = .inr k) :
    rawContractUnlParentAux R k v = R.maxBetaChild k := by
  classical dsimp only [rawContractUnlParentAux]; rw [ite_eq_right h1, ite_eq_left h2]

private theorem rawContractUnlParentAux_eq_other {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    {v : GregVert n R.unl} (h1 : v ≠ R.maxBetaChild k) (h2 : R.parent v ≠ .inr k) :
    rawContractUnlParentAux R k v = R.parent v := by
  classical dsimp only [rawContractUnlParentAux]; rw [ite_eq_right h1, ite_eq_right h2]

private theorem rawContractUnlParentAux_ne {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    {v : GregVert n R.unl} (_hv : v ≠ .inr k) :
    rawContractUnlParentAux R k v ≠ .inr k := by
  classical
  dsimp only [rawContractUnlParentAux]
  split_ifs with h1 h2
  · have hne : (.inr k : GregVert n R.unl) ≠ R.root := by intro h; cases h
    have hc := R.isTree.isChild_treeParent hne
    rw [← R.parent_def] at hc
    exact R.graph.ne_of_adj hc.adj
  · exact ((R.mem_children_iff).mp (R.maxBetaChild_mem k)).ne.symm
  · exact h2

private theorem rawContractUnlParentAux_root {n : ℕ} (R : RawGregTree n) (k : Fin R.unl) :
    rawContractUnlParentAux R k R.root = R.root := by
  have h1 : R.root ≠ R.maxBetaChild k :=
    ((R.mem_children_iff).mp (R.maxBetaChild_mem k)).ne_root.symm
  have h2 : R.parent R.root ≠ .inr k := by rw [R.parent_root, R.root_eq_inl]; simp
  rw [rawContractUnlParentAux_eq_other R k h1 h2, R.parent_root]

/-- Parent map on `LabVert n ⊕ {m : Fin R.unl // m ≠ k}` for contracting `k` into
`R.maxBetaChild k`. -/
noncomputable def rawContractUnlParent {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    (v : LabVert n ⊕ {m : Fin R.unl // m ≠ k}) :
    LabVert n ⊕ {m : Fin R.unl // m ≠ k} :=
  contractUnlift R k (rawContractUnlParentAux R k (contractLift R k v))
    (rawContractUnlParentAux_ne R k (contractLift_ne R k v))

private theorem contractLift_rawContractUnlParent {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    (v : LabVert n ⊕ {m : Fin R.unl // m ≠ k}) :
    contractLift R k (rawContractUnlParent R k v) =
      rawContractUnlParentAux R k (contractLift R k v) :=
  contractLift_contractUnlift R k _ _

theorem rawContractUnlParent_root {n : ℕ} (R : RawGregTree n) (k : Fin R.unl) :
    rawContractUnlParent R k (.inl (rootVert R.one_le)) = .inl (rootVert R.one_le) := by
  apply contractLift_injective R k
  rw [contractLift_rawContractUnlParent]
  change rawContractUnlParentAux R k R.root = R.root
  exact rawContractUnlParentAux_root R k

private theorem rawContractUnlParentAux_rank_lt {n : ℕ} (R : RawGregTree n) (k : Fin R.unl) :
    let rk : GregVert n R.unl → ℕ := fun v ↦
      by classical exact R.graph.vertexLength R.root v * 2 +
        (if R.parent v = .inr k ∧ v ≠ R.maxBetaChild k then 1 else 0)
    ∀ v, v ≠ R.root → v ≠ .inr k → rk (rawContractUnlParentAux R k v) < rk v := by
  classical
  intro rk v hv_root hv_k
  let j := R.maxBetaChild k
  have hj_ch := (R.mem_children_iff).mp (R.maxBetaChild_mem k)
  have hk_root : (.inr k : GregVert n R.unl) ≠ R.root := by intro h; cases h
  have hk_len : R.graph.vertexLength R.root (R.parent (.inr k)) + 1 =
      R.graph.vertexLength R.root (.inr k) := by
    rw [R.parent_def]; exact R.isTree.vertexLength_treeParent_add_one hk_root
  have hj_len : R.graph.vertexLength R.root (.inr k) + 1 = R.graph.vertexLength R.root j :=
    hj_ch.vertexLength_eq.symm
  dsimp only [rawContractUnlParentAux]
  split_ifs with h1 h2
  · have hle : rk (R.parent (.inr k)) ≤ R.graph.vertexLength R.root (R.parent (.inr k)) * 2 + 1 :=
      by dsimp only [rk]; split_ifs <;> omega
    have hrk_v : rk v = R.graph.vertexLength R.root j * 2 := by
      dsimp only [rk]; rw [h1, ite_eq_right (fun h ↦ h.2 rfl), add_zero]
    omega
  · have hv_ch : R.isTree.IsChild R.root (.inr k) v :=
      (R.isTree.treeParent_eq_iff hv_root).mp (by rw [← R.parent_def]; exact h2)
    have hv_len : R.graph.vertexLength R.root (.inr k) + 1 = R.graph.vertexLength R.root v :=
      hv_ch.vertexLength_eq.symm
    have hrk_j : rk (R.maxBetaChild k) = R.graph.vertexLength R.root j * 2 := by
      dsimp only [rk]; rw [ite_eq_right (fun h ↦ h.2 rfl), add_zero]
    have hrk_v : rk v = R.graph.vertexLength R.root v * 2 + 1 := by
      dsimp only [rk]; rw [ite_eq_left ⟨h2, h1⟩]
    rw [hrk_j, hrk_v]
    omega
  · have hv_len : R.graph.vertexLength R.root (R.parent v) + 1 =
        R.graph.vertexLength R.root v := by
      rw [R.parent_def]; exact R.isTree.vertexLength_treeParent_add_one hv_root
    have hle : rk (R.parent v) ≤ R.graph.vertexLength R.root (R.parent v) * 2 + 1 := by
      dsimp only [rk]; split_ifs <;> omega
    have hge : R.graph.vertexLength R.root v * 2 ≤ rk v := by
      dsimp only [rk]; omega
    omega

theorem rawContractUnlParent_reach {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    (v : LabVert n ⊕ {m : Fin R.unl // m ≠ k}) :
    ∃ m : ℕ, (rawContractUnlParent R k)^[m] v = .inl (rootVert R.one_le) := by
  classical
  let rk : (LabVert n ⊕ {m : Fin R.unl // m ≠ k}) → ℕ := fun u ↦
    let x := contractLift R k u
    R.graph.vertexLength R.root x * 2 +
      (if R.parent x = .inr k ∧ x ≠ R.maxBetaChild k then 1 else 0)
  refine PhiTree.exists_iterate_eq_of_rank rk (fun u hu ↦ ?_) v
  have hx_root : contractLift R k u ≠ R.root := fun h ↦ hu <| by
    apply contractLift_injective R k; exact h
  change _ < _
  dsimp only [rk]
  rw [contractLift_rawContractUnlParent]
  exact rawContractUnlParentAux_rank_lt R k (contractLift R k u) hx_root (contractLift_ne R k u)

theorem rawContractUnlParent_deg {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    (w : {m : Fin R.unl // m ≠ k}) :
    ∃ c₁ c₂ : LabVert n ⊕ {m : Fin R.unl // m ≠ k},
      c₁ ≠ c₂ ∧ c₁ ≠ .inl (rootVert R.one_le) ∧ c₂ ≠ .inl (rootVert R.one_le) ∧
        rawContractUnlParent R k c₁ = .inr w ∧ rawContractUnlParent R k c₂ = .inr w := by
  classical
  let ch := R.children (.inr w.1)
  have h2 : 2 ≤ ch.card := R.two_le_card_children_inr w.1
  obtain ⟨a₀, ha₀, b₀, hb₀, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < ch.card)
  let tr : GregVert n R.unl → GregVert n R.unl := fun x ↦
    if x = .inr k then R.maxBetaChild k else x
  have htr_mem : ∀ x ∈ ch, tr x ≠ .inr k ∧
      rawContractUnlParentAux R k (tr x) = .inr w.1 := by
    intro x hx
    have hx_ch := (R.mem_children_iff).mp hx
    have hpar_x : R.parent x = .inr w.1 := R.isTree.isAncestor_treeParent_of_isChild hx_ch
    by_cases hxk : x = .inr k
    · subst hxk
      have hj_ch := (R.mem_children_iff).mp (R.maxBetaChild_mem k)
      have hj_ne : R.maxBetaChild k ≠ .inr k := hj_ch.ne.symm
      refine ⟨by dsimp only [tr]; rw [ite_eq_left rfl]; exact hj_ne, ?_⟩
      dsimp only [tr]
      rw [ite_eq_left rfl, rawContractUnlParentAux_eq_max R k rfl, hpar_x]
    · have hxj : x ≠ R.maxBetaChild k := fun h ↦ hxk <| by
        have h1 : R.parent x = .inr k := h ▸
          R.isTree.isAncestor_treeParent_of_isChild ((R.mem_children_iff).mp (R.maxBetaChild_mem k))
        exact absurd (hpar_x.symm.trans h1) (fun e ↦ w.2 (Sum.inr.inj e))
      refine ⟨by dsimp only [tr]; rw [ite_eq_right hxk]; exact hxk, ?_⟩
      dsimp only [tr]
      rw [ite_eq_right hxk, rawContractUnlParentAux_eq_other R k hxj
        (by rw [hpar_x]; exact fun h ↦ w.2 (Sum.inr.inj h)), hpar_x]
  have htr_inj : tr a₀ ≠ tr b₀ := fun heq ↦ hab <| by
    dsimp only [tr] at heq
    split_ifs at heq with ha hb hb
    · exact ha.trans hb.symm
    · have h1 := R.isTree.isAncestor_treeParent_of_isChild
        ((R.mem_children_iff).mp (R.maxBetaChild_mem k))
      have h2' := R.isTree.isAncestor_treeParent_of_isChild ((R.mem_children_iff).mp hb₀)
      rw [← heq] at h2'; exact absurd (h2'.symm.trans h1) (fun e ↦ w.2 (Sum.inr.inj e))
    · have h1 := R.isTree.isAncestor_treeParent_of_isChild
        ((R.mem_children_iff).mp (R.maxBetaChild_mem k))
      have h2' := R.isTree.isAncestor_treeParent_of_isChild ((R.mem_children_iff).mp ha₀)
      rw [heq] at h2'; exact absurd (h2'.symm.trans h1) (fun e ↦ w.2 (Sum.inr.inj e))
    · exact heq
  have ha_tr := htr_mem a₀ ha₀
  have hb_tr := htr_mem b₀ hb₀
  let c₁ := contractUnlift R k (tr a₀) ha_tr.1
  let c₂ := contractUnlift R k (tr b₀) hb_tr.1
  have hc_ne : c₁ ≠ c₂ := fun h ↦ htr_inj <| by
    have := congrArg (contractLift R k) h
    rwa [contractLift_contractUnlift, contractLift_contractUnlift] at this
  have hroot_ne : ∀ x ∈ ch, tr x ≠ R.root := fun x hx htr ↦ by
    dsimp only [tr] at htr
    split_ifs at htr with hxk
    · exact ((R.mem_children_iff).mp (R.maxBetaChild_mem k)).ne_root htr
    · exact ((R.mem_children_iff).mp hx).ne_root htr
  have hc₁_r : c₁ ≠ .inl (rootVert R.one_le) := fun h ↦ hroot_ne a₀ ha₀ <| by
    have := congrArg (contractLift R k) h
    rwa [contractLift_contractUnlift] at this
  have hc₂_r : c₂ ≠ .inl (rootVert R.one_le) := fun h ↦ hroot_ne b₀ hb₀ <| by
    have := congrArg (contractLift R k) h
    rwa [contractLift_contractUnlift] at this
  have hp₁ : rawContractUnlParent R k c₁ = .inr w := by
    apply contractLift_injective R k
    rw [contractLift_rawContractUnlParent, contractLift_contractUnlift]; exact ha_tr.2
  have hp₂ : rawContractUnlParent R k c₂ = .inr w := by
    apply contractLift_injective R k
    rw [contractLift_rawContractUnlParent, contractLift_contractUnlift]; exact hb_tr.2
  exact ⟨c₁, c₂, hc_ne, hc₁_r, hc₂_r, hp₁, hp₂⟩

/-- Raw Greg tree obtained by contracting unlabelled vertex `k` into `R.maxBetaChild k`. -/
noncomputable def rawContractUnl {n : ℕ} (R : RawGregTree n) (k : Fin R.unl) : RawGregTree n :=
  PhiTree.mkRaw R.one_le {m : Fin R.unl // m ≠ k} (rawContractUnlParent R k)
    (rawContractUnlParent_root R k) (rawContractUnlParent_reach R k) (rawContractUnlParent_deg R k)

theorem rawContractUnl_def {n : ℕ} (R : RawGregTree n) (k : Fin R.unl) :
    rawContractUnl R k = PhiTree.mkRaw R.one_le {m : Fin R.unl // m ≠ k}
      (rawContractUnlParent R k) (rawContractUnlParent_root R k)
      (rawContractUnlParent_reach R k) (rawContractUnlParent_deg R k) := by rfl

theorem rawContractUnl_unl {n : ℕ} (R : RawGregTree n) (k : Fin R.unl) :
    (rawContractUnl R k).unl + 1 = R.unl := by
  classical
  dsimp only [rawContractUnl]
  rw [PhiTree.mkRaw_unl, Fintype.card_subtype,
    show Finset.univ.filter (fun m : Fin R.unl ↦ m ≠ k) = Finset.univ.erase k by ext; simp,
    Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  have hk : 0 < R.unl := Fin.pos k
  omega

/-- Vertex equivalence `(LabVert n ⊕ {m : Fin R.unl // m ≠ k}) ≃
GregVert n (rawContractUnl R k).unl`. -/
noncomputable def rawContractUnlEquiv {n : ℕ} (R : RawGregTree n) (k : Fin R.unl) :
    (LabVert n ⊕ {m : Fin R.unl // m ≠ k}) ≃ GregVert n (rawContractUnl R k).unl :=
  PhiTree.mkRawEquiv R.one_le {m : Fin R.unl // m ≠ k} (rawContractUnlParent R k)
    (rawContractUnlParent_root R k) (rawContractUnlParent_reach R k) (rawContractUnlParent_deg R k)

@[simp] theorem rawContractUnlEquiv_inl {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    (i : LabVert n) : rawContractUnlEquiv R k (.inl i) = .inl i :=
  PhiTree.mkRawEquiv_inl ..

@[simp] theorem rawContractUnlEquiv_symm_inl {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    (i : LabVert n) : (rawContractUnlEquiv R k).symm (.inl i) = .inl i :=
  PhiTree.mkRawEquiv_symm_inl ..

/-- Canonical injection `GregVert n (rawContractUnl R k).unl → GregVert n R.unl` skipping
`.inr k`. -/
noncomputable def rawContractUnlLift {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    (v : GregVert n (rawContractUnl R k).unl) : GregVert n R.unl :=
  contractLift R k ((rawContractUnlEquiv R k).symm v)

@[simp] theorem rawContractUnlLift_inl {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    (i : LabVert n) : rawContractUnlLift R k (.inl i) = .inl i := by
  dsimp only [rawContractUnlLift]; rw [rawContractUnlEquiv_symm_inl]; rfl

theorem rawContractUnlLift_ne {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    (v : GregVert n (rawContractUnl R k).unl) : rawContractUnlLift R k v ≠ .inr k :=
  contractLift_ne R k _

theorem rawContractUnlLift_injective {n : ℕ} (R : RawGregTree n) (k : Fin R.unl) :
    Function.Injective (rawContractUnlLift R k) :=
  (contractLift_injective R k).comp (rawContractUnlEquiv R k).symm.injective

theorem rawContractUnlLift_existsUnique_of_ne {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    {x : GregVert n R.unl} (hx : x ≠ .inr k) :
    ∃! w : GregVert n (rawContractUnl R k).unl, rawContractUnlLift R k w = x := by
  refine ⟨rawContractUnlEquiv R k (contractUnlift R k x hx), ?_, ?_⟩
  · dsimp only [rawContractUnlLift]
    rw [Equiv.symm_apply_apply, contractLift_contractUnlift]
  · intro w hw; apply rawContractUnlLift_injective R k
    rw [hw]; dsimp only [rawContractUnlLift]
    rw [Equiv.symm_apply_apply, contractLift_contractUnlift]

theorem rawContractUnlLift_isUnlabelled_iff {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    (w : GregVert n (rawContractUnl R k).unl) :
    (∃ m, w = .inr m) ↔ ∃ m, rawContractUnlLift R k w = .inr m := by
  cases w with
  | inl i => simp [rawContractUnlLift_inl]
  | inr m =>
    constructor
    · intro _
      by_contra h
      obtain ⟨i, hi⟩ : ∃ i, rawContractUnlLift R k (.inr m) = .inl i := by
        cases h' : rawContractUnlLift R k (.inr m) with
        | inl i => exact ⟨i, rfl⟩
        | inr m' => exact absurd ⟨m', h'⟩ h
      have := rawContractUnlLift_injective R k (hi.trans (rawContractUnlLift_inl R k i).symm)
      cases this
    · intro _; exact ⟨m, rfl⟩

theorem rawContractUnl_parent_apply {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    (v : LabVert n ⊕ {m : Fin R.unl // m ≠ k}) :
    (rawContractUnl R k).parent (rawContractUnlEquiv R k v) =
      rawContractUnlEquiv R k (rawContractUnlParent R k v) := by
  dsimp only [rawContractUnlEquiv, rawContractUnl]
  exact PhiTree.mkRaw_parent_apply R.one_le _ _ _ _ _ v

theorem rawContractUnlLift_parent {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    (w : GregVert n (rawContractUnl R k).unl) :
    rawContractUnlLift R k ((rawContractUnl R k).parent w) =
      rawContractUnlParentAux R k (rawContractUnlLift R k w) := by
  obtain ⟨v, rfl⟩ := (rawContractUnlEquiv R k).surjective w
  rw [rawContractUnl_parent_apply]
  dsimp only [rawContractUnlLift]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, contractLift_rawContractUnlParent]

private theorem rawContractUnl_mem_children_equiv_iff {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    (u₀ v₀ : LabVert n ⊕ {m : Fin R.unl // m ≠ k}) :
    rawContractUnlEquiv R k v₀ ∈ (rawContractUnl R k).children (rawContractUnlEquiv R k u₀) ↔
      v₀ ≠ .inl (rootVert R.one_le) ∧ rawContractUnlParent R k v₀ = u₀ := by
  exact PhiTree.mkRaw_mem_children_iff R.one_le {m : Fin R.unl // m ≠ k}
    (rawContractUnlParent R k) (rawContractUnlParent_root R k) (rawContractUnlParent_reach R k)
    (rawContractUnlParent_deg R k) u₀ v₀

theorem rawContractUnl_mem_children_iff {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    (u v : GregVert n (rawContractUnl R k).unl) :
    v ∈ (rawContractUnl R k).children u ↔
      v ≠ (rawContractUnl R k).root ∧
        rawContractUnlParentAux R k (rawContractUnlLift R k v) = rawContractUnlLift R k u := by
  obtain ⟨u₀, rfl⟩ := (rawContractUnlEquiv R k).surjective u
  obtain ⟨v₀, rfl⟩ := (rawContractUnlEquiv R k).surjective v
  rw [rawContractUnl_mem_children_equiv_iff]
  have hroot : (rawContractUnl R k).root = rawContractUnlEquiv R k (.inl (rootVert R.one_le)) := by
    rw [rawContractUnlEquiv_inl]; rfl
  rw [hroot, (rawContractUnlEquiv R k).injective.ne_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [← (contractLift_injective R k).eq_iff]
  dsimp only [rawContractUnlLift]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, contractLift_rawContractUnlParent]

private theorem iterate_rawContractUnlParentAux_eq_maxBetaChild_iff {n : ℕ} (R : RawGregTree n)
    (k : Fin R.unl) {v : GregVert n R.unl} (hv : v ≠ .inr k) :
    (∃ m, (rawContractUnlParentAux R k)^[m] v = R.maxBetaChild k) ↔
      v ∈ R.descendants (.inr k) := by
  classical
  let j := R.maxBetaChild k
  have hj_mem : j ∈ R.children (.inr k) := R.maxBetaChild_mem k
  have hk_root : (.inr k : GregVert n R.unl) ≠ R.root := by intro h; cases h
  have hk_par_ch : (.inr k : GregVert n R.unl) ∈ R.children (R.parent (.inr k)) := by
    rw [R.mem_children_iff, R.parent_def]; exact R.isTree.isChild_treeParent hk_root
  have hk_par_ne : R.parent (.inr k) ∉ R.descendants (.inr k) :=
    R.notMem_descendants_of_mem_children hk_par_ch
  constructor
  · rintro ⟨m, hm⟩
    induction m generalizing v with
    | zero =>
      dsimp at hm; rw [hm]
      exact R.descendants_subset_of_mem_children hj_mem (R.self_mem_descendants j)
    | succ m ih =>
      rw [Function.iterate_succ_apply] at hm
      have hdesc := ih (rawContractUnlParentAux_ne R k hv) hm
      dsimp only [rawContractUnlParentAux] at hdesc hm
      split_ifs at hdesc with h1 h2
      · exact absurd hdesc hk_par_ne
      · have hv_root : v ≠ R.root := fun h ↦ by rw [h, R.parent_root] at h2; cases h2
        have hv_ch : v ∈ R.children (.inr k) := (R.mem_children_iff).mpr
          ((R.isTree.treeParent_eq_iff hv_root).mp (by rw [← R.parent_def]; exact h2))
        exact R.descendants_subset_of_mem_children hv_ch (R.self_mem_descendants v)
      · rcases eq_or_ne v R.root with rfl | hv_root
        · rw [R.parent_root] at hdesc; exact hdesc
        · have hv_par : v ∈ R.children (R.parent v) := (R.mem_children_iff).mpr
            ((R.isTree.treeParent_eq_iff hv_root).mp (R.parent_def v).symm)
          exact R.descendants_subset_of_mem_descendants hdesc
            (R.descendants_subset_of_mem_children hv_par (R.self_mem_descendants v))
  · intro hv_desc
    obtain ⟨c, ⟨hc_ch, hc_sec⟩, -⟩ := (R.isTree.mem_sector_ne_iff_existsUnique_child).mp
      ⟨(R.mem_descendants_iff).mp hv_desc, hv⟩
    have hc_desc : R.isTree.IsAncestor R.root c v := (R.isTree.mem_sector_iff).mp hc_sec
    have hc_mem : c ∈ R.children (.inr k) := (R.mem_children_iff).mpr hc_ch
    have hreach_c : ∀ d (x : GregVert n R.unl), R.graph.vertexLength R.root x ≤ d →
        x ∈ R.descendants c → ∃ m, (rawContractUnlParentAux R k)^[m] x = c := by
      intro d; induction d with
      | zero =>
        intro x hx hx_c
        obtain rfl := R.isTree.vertexLength_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hx)
        exact False.elim (hc_ch.ne_root
          (R.isTree.isAncestor_root_iff.mp ((R.mem_descendants_iff).mp hx_c)))
      | succ d ihd =>
        intro x hx hx_c
        by_cases hxc : x = c
        · exact ⟨0, hxc⟩
        · have hx_root : x ≠ R.root := fun h ↦ by
            rw [h, R.mem_descendants_iff] at hx_c
            exact hc_ch.ne_root (R.isTree.isAncestor_root_iff.mp hx_c)
          have hpar_c : R.parent x ∈ R.descendants c := by
            rw [R.mem_descendants_iff] at hx_c ⊢
            have hp := ((R.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hx_root).mp
              hx_c).resolve_left (Ne.symm hxc)
            rwa [R.parent_def]
          have hpar_ne_k : R.parent x ≠ .inr k := fun h ↦
            R.notMem_descendants_of_mem_children hc_mem (h ▸ hpar_c)
          have hxj : x ≠ R.maxBetaChild k := fun h ↦ by
            rw [h] at hpar_c
            have hpar_j : R.parent (R.maxBetaChild k) = .inr k :=
              R.isTree.isAncestor_treeParent_of_isChild ((R.mem_children_iff).mp hj_mem)
            rw [hpar_j] at hpar_c
            exact R.notMem_descendants_of_mem_children hc_mem hpar_c
          have haux : rawContractUnlParentAux R k x = R.parent x :=
            rawContractUnlParentAux_eq_other R k hxj hpar_ne_k
          have hlen : R.graph.vertexLength R.root (R.parent x) + 1 =
              R.graph.vertexLength R.root x := by
            rw [R.parent_def]; exact R.isTree.vertexLength_treeParent_add_one hx_root
          obtain ⟨m, hm⟩ := ihd (R.parent x) (by omega) hpar_c
          exact ⟨m + 1, by rw [Function.iterate_succ_apply, haux, hm]⟩
    obtain ⟨m, hm⟩ := hreach_c _ v le_rfl ((R.mem_descendants_iff).mpr hc_desc)
    by_cases hcj : c = R.maxBetaChild k
    · exact ⟨m, by rw [hm, hcj]⟩
    · have hpar_c : R.parent c = .inr k := R.isTree.isAncestor_treeParent_of_isChild hc_ch
      have haux_c : rawContractUnlParentAux R k c = R.maxBetaChild k :=
        rawContractUnlParentAux_eq_child R k hcj hpar_c
      exact ⟨m + 1, by rw [Function.iterate_succ_apply', hm, haux_c]⟩

private theorem iterate_rawContractUnlParentAux_eq_of_ne {n : ℕ} (R : RawGregTree n)
    (k : Fin R.unl) {u v : GregVert n R.unl} (hu : u ≠ .inr k)
    (huj : u ≠ R.maxBetaChild k) (hv : v ≠ .inr k) :
    (∃ m, (rawContractUnlParentAux R k)^[m] v = u) ↔ v ∈ R.descendants u := by
  classical
  let j := R.maxBetaChild k
  have hj_mem : j ∈ R.children (.inr k) := R.maxBetaChild_mem k
  have hj_ch := (R.mem_children_iff).mp hj_mem
  have hk_root : (.inr k : GregVert n R.unl) ≠ R.root := by intro h; cases h
  have hpar_j : R.parent j = .inr k := R.isTree.isAncestor_treeParent_of_isChild hj_ch
  have hj_desc_k : j ∈ R.descendants (.inr k) :=
    R.descendants_subset_of_mem_children hj_mem (R.self_mem_descendants j)
  have hk_desc_par : (.inr k : GregVert n R.unl) ∈ R.descendants (R.parent (.inr k)) := by
    have hc : (.inr k : GregVert n R.unl) ∈ R.children (R.parent (.inr k)) := by
      rw [R.mem_children_iff, R.parent_def]; exact R.isTree.isChild_treeParent hk_root
    exact R.descendants_subset_of_mem_children hc (R.self_mem_descendants (.inr k))
  constructor
  · rintro ⟨m, hm⟩
    suffices ∀ N m (x : GregVert n R.unl), m ≤ N → x ≠ .inr k →
        (rawContractUnlParentAux R k)^[m] x = u → x ∈ R.descendants u from
      this m m v le_rfl hv hm
    intro N; induction N with
    | zero =>
      intro m x hm _ hxm
      obtain rfl := Nat.eq_zero_of_le_zero hm
      dsimp at hxm; rw [hxm]; exact R.self_mem_descendants u
    | succ N ih =>
      intro m x hm hx_k hxm
      cases m with
      | zero => dsimp at hxm; rw [hxm]; exact R.self_mem_descendants u
      | succ m =>
        rw [Function.iterate_succ_apply] at hxm
        let x₁ := rawContractUnlParentAux R k x
        have hx₁_k : x₁ ≠ .inr k := rawContractUnlParentAux_ne R k hx_k
        by_cases hx₁_j : x₁ = j
        · cases m with
          | zero => dsimp at hxm; exact absurd (hx₁_j.symm.trans hxm).symm huj
          | succ m =>
            rw [Function.iterate_succ_apply] at hxm
            have hstep_j : rawContractUnlParentAux R k x₁ = R.parent (.inr k) := by
              rw [hx₁_j]; exact rawContractUnlParentAux_eq_max R k rfl
            have hpar_k_ne : R.parent (.inr k) ≠ .inr k := by
              have hc := R.isTree.isChild_treeParent hk_root; rw [← R.parent_def] at hc
              exact R.graph.ne_of_adj hc.adj
            rw [hstep_j] at hxm
            have hdesc := ih m (R.parent (.inr k)) (by omega) hpar_k_ne hxm
            have hx_desc_k : x ∈ R.descendants (.inr k) := by
              dsimp only [x₁, rawContractUnlParentAux] at hx₁_j
              split_ifs at hx₁_j with h1 h2
              · have hk_len : R.graph.vertexLength R.root (R.parent (.inr k)) + 1 =
                    R.graph.vertexLength R.root (.inr k) := by
                  rw [R.parent_def]; exact R.isTree.vertexLength_treeParent_add_one hk_root
                have hj_len := hj_ch.vertexLength_eq
                rw [hx₁_j] at hk_len; omega
              · have hx_root : x ≠ R.root := fun h ↦ by rw [h, R.parent_root] at h2; cases h2
                have hcx : x ∈ R.children (.inr k) := (R.mem_children_iff).mpr
                  ((R.isTree.treeParent_eq_iff hx_root).mp (by rw [← R.parent_def]; exact h2))
                exact R.descendants_subset_of_mem_children hcx (R.self_mem_descendants x)
              · have hx_root : x ≠ R.root := fun h ↦ by
                  rw [h, R.parent_root] at hx₁_j
                  exact hj_ch.ne_root hx₁_j.symm
                have hcx : x ∈ R.children (R.parent x) := (R.mem_children_iff).mpr
                  ((R.isTree.treeParent_eq_iff hx_root).mp (R.parent_def x).symm)
                exact R.descendants_subset_of_mem_descendants (hx₁_j ▸ hj_desc_k)
                  (R.descendants_subset_of_mem_children hcx (R.self_mem_descendants x))
            exact R.descendants_subset_of_mem_descendants hdesc
              (R.descendants_subset_of_mem_descendants hk_desc_par hx_desc_k)
        · have hdesc := ih m x₁ (by omega) hx₁_k hxm
          dsimp only [x₁, rawContractUnlParentAux] at hdesc hx₁_j
          split_ifs at hdesc with h1 h2
          · exact R.descendants_subset_of_mem_descendants hdesc
              (R.descendants_subset_of_mem_descendants hk_desc_par (h1 ▸ hj_desc_k))
          · exact absurd (rawContractUnlParentAux_eq_child R k h1 h2) hx₁_j
          · rcases eq_or_ne x R.root with rfl | hx_root
            · rw [R.parent_root] at hdesc; exact hdesc
            · have hcx : x ∈ R.children (R.parent x) := (R.mem_children_iff).mpr
                ((R.isTree.treeParent_eq_iff hx_root).mp (R.parent_def x).symm)
              exact R.descendants_subset_of_mem_descendants hdesc
                (R.descendants_subset_of_mem_children hcx (R.self_mem_descendants x))
  · intro hv_desc
    suffices ∀ d (x : GregVert n R.unl), R.graph.vertexLength R.root x ≤ d →
        x ≠ .inr k → x ∈ R.descendants u → ∃ m, (rawContractUnlParentAux R k)^[m] x = u from
      this _ v le_rfl hv hv_desc
    intro d; induction d with
    | zero =>
      intro x hx _ hxu
      obtain rfl := R.isTree.vertexLength_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hx)
      rw [R.mem_descendants_iff] at hxu
      exact ⟨0, (R.isTree.isAncestor_root_iff.mp hxu).symm⟩
    | succ d ih =>
      intro x hx hx_k hxu
      by_cases hxu_eq : x = u
      · exact ⟨0, hxu_eq⟩
      · have hx_root : x ≠ R.root := fun h ↦ hxu_eq <| by
          rw [h, R.mem_descendants_iff] at hxu
          exact h.trans ((R.isTree.isAncestor_root_iff.mp hxu).symm)
        have hpar_u : R.parent x ∈ R.descendants u := by
          rw [R.mem_descendants_iff] at hxu ⊢
          have hp := ((R.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hx_root).mp
            hxu).resolve_left (Ne.symm hxu_eq)
          rwa [R.parent_def]
        have hlen_x : R.graph.vertexLength R.root (R.parent x) + 1 =
            R.graph.vertexLength R.root x := by
          rw [R.parent_def]; exact R.isTree.vertexLength_treeParent_add_one hx_root
        have hk_len : R.graph.vertexLength R.root (R.parent (.inr k)) + 1 =
            R.graph.vertexLength R.root (.inr k) := by
          rw [R.parent_def]; exact R.isTree.vertexLength_treeParent_add_one hk_root
        have hpar_k_ne : R.parent (.inr k) ≠ .inr k := by
          have hc := R.isTree.isChild_treeParent hk_root; rw [← R.parent_def] at hc
          exact R.graph.ne_of_adj hc.adj
        by_cases hxj : x = j
        · have hpar_k_u : R.parent (.inr k) ∈ R.descendants u := by
            rw [hxj, hpar_j] at hpar_u
            rw [R.mem_descendants_iff] at hpar_u ⊢
            have hp := ((R.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hk_root).mp
              hpar_u).resolve_left hu
            rwa [R.parent_def]
          have hlen_j : R.graph.vertexLength R.root (.inr k) + 1 =
              R.graph.vertexLength R.root x := by
            rw [hxj]; exact hj_ch.vertexLength_eq.symm
          obtain ⟨m, hm⟩ := ih (R.parent (.inr k)) (by omega) hpar_k_ne hpar_k_u
          have hstep := rawContractUnlParentAux_eq_max R k hxj
          exact ⟨m + 1, by rw [Function.iterate_succ_apply, hstep, hm]⟩
        · by_cases hpx : R.parent x = .inr k
          · have hpar_k_u : R.parent (.inr k) ∈ R.descendants u := by
              rw [hpx] at hpar_u
              rw [R.mem_descendants_iff] at hpar_u ⊢
              have hp := ((R.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hk_root).mp
                hpar_u).resolve_left hu
              rwa [R.parent_def]
            have hlen_pk : R.graph.vertexLength R.root (R.parent (.inr k)) ≤ d := by
              rw [hpx] at hlen_x; omega
            obtain ⟨m, hm⟩ := ih (R.parent (.inr k)) hlen_pk hpar_k_ne hpar_k_u
            have hstep1 := rawContractUnlParentAux_eq_child R k hxj hpx
            have hstep2 := rawContractUnlParentAux_eq_max R k (v := j) rfl
            exact ⟨m + 2, by
              rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep1, hstep2, hm]⟩
          · obtain ⟨m, hm⟩ := ih (R.parent x) (by omega) hpx hpar_u
            have hstep := rawContractUnlParentAux_eq_other R k hxj hpx
            exact ⟨m + 1, by rw [Function.iterate_succ_apply, hstep, hm]⟩

private theorem rawContractUnl_mem_descendants_equiv_iff {n : ℕ} (R : RawGregTree n)
    (k : Fin R.unl) (u₀ v₀ : LabVert n ⊕ {m : Fin R.unl // m ≠ k}) :
    rawContractUnlEquiv R k v₀ ∈ (rawContractUnl R k).descendants (rawContractUnlEquiv R k u₀) ↔
      ∃ m : ℕ, (rawContractUnlParent R k)^[m] v₀ = u₀ := by
  exact PhiTree.mkRaw_mem_descendants_iff R.one_le {m : Fin R.unl // m ≠ k}
    (rawContractUnlParent R k) (rawContractUnlParent_root R k) (rawContractUnlParent_reach R k)
    (rawContractUnlParent_deg R k) u₀ v₀

theorem rawContractUnl_mem_descendants_iff {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    (u v : GregVert n (rawContractUnl R k).unl) :
    v ∈ (rawContractUnl R k).descendants u ↔
      if rawContractUnlLift R k u = R.maxBetaChild k then
        rawContractUnlLift R k v ∈ R.descendants (.inr k)
      else rawContractUnlLift R k v ∈ R.descendants (rawContractUnlLift R k u) := by
  obtain ⟨u₀, rfl⟩ := (rawContractUnlEquiv R k).surjective u
  obtain ⟨v₀, rfl⟩ := (rawContractUnlEquiv R k).surjective v
  rw [rawContractUnl_mem_descendants_equiv_iff]
  have hcomm : ∀ m x, contractLift R k ((rawContractUnlParent R k)^[m] x) =
      (rawContractUnlParentAux R k)^[m] (contractLift R k x) := fun m ↦ by
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', contractLift_rawContractUnlParent, ih,
        Function.iterate_succ_apply']
  have heq : (∃ m, (rawContractUnlParent R k)^[m] v₀ = u₀) ↔
      ∃ m, (rawContractUnlParentAux R k)^[m] (contractLift R k v₀) = contractLift R k u₀ :=
    ⟨fun ⟨m, hm⟩ ↦ ⟨m, by rw [← hcomm, hm]⟩,
      fun ⟨m, hm⟩ ↦ ⟨m, contractLift_injective R k (by rw [hcomm, hm])⟩⟩
  have hlu : rawContractUnlLift R k (rawContractUnlEquiv R k u₀) = contractLift R k u₀ := by
    dsimp only [rawContractUnlLift]; rw [Equiv.symm_apply_apply]
  have hlv : rawContractUnlLift R k (rawContractUnlEquiv R k v₀) = contractLift R k v₀ := by
    dsimp only [rawContractUnlLift]; rw [Equiv.symm_apply_apply]
  rw [heq, hlu, hlv]
  split_ifs with huj
  · rw [huj]; exact iterate_rawContractUnlParentAux_eq_maxBetaChild_iff R k (contractLift_ne R k v₀)
  · exact iterate_rawContractUnlParentAux_eq_of_ne R k (contractLift_ne R k u₀) huj
      (contractLift_ne R k v₀)

theorem rawContractUnl_beta_eq_of_ne {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    {u : GregVert n (rawContractUnl R k).unl}
    (hne : rawContractUnlLift R k u ≠ R.maxBetaChild k) :
    (rawContractUnl R k).beta u = R.beta (rawContractUnlLift R k u) := by
  rw [RawGregTree.beta_eq_iff]
  have hinl : ∀ i : LabVert n, .inl i ∈ (rawContractUnl R k).descendants u ↔
      .inl i ∈ R.descendants (rawContractUnlLift R k u) := fun i ↦ by
    rw [rawContractUnl_mem_descendants_iff, ite_eq_right hne, rawContractUnlLift_inl]
  refine ⟨⟨R.betaVert (rawContractUnlLift R k u), (hinl _).mpr
    (R.inl_betaVert_mem_descendants _), rfl⟩,
    fun i hi ↦ R.beta_le_of_mem_descendants ((hinl i).mp hi)⟩

theorem rawContractUnl_beta_maxBetaChild {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    {u : GregVert n (rawContractUnl R k).unl}
    (heq : rawContractUnlLift R k u = R.maxBetaChild k) :
    (rawContractUnl R k).beta u = R.beta (.inr k) := by
  rw [RawGregTree.beta_eq_iff]
  have hinl : ∀ i : LabVert n, .inl i ∈ (rawContractUnl R k).descendants u ↔
      .inl i ∈ R.descendants (.inr k) := fun i ↦ by
    rw [rawContractUnl_mem_descendants_iff, ite_eq_left heq, rawContractUnlLift_inl]
  refine ⟨⟨R.betaVert (.inr k), (hinl _).mpr (R.inl_betaVert_mem_descendants (.inr k)), rfl⟩,
    fun i hi ↦ R.beta_le_of_mem_descendants ((hinl i).mp hi)⟩

theorem rawContractUnl_iso_of_iso {n : ℕ} {R₁ R₂ : RawGregTree n} (e : R₁.graph ≃g R₂.graph)
    (he : ∀ i : LabVert n, e (.inl i) = .inl i) (k₁ : Fin R₁.unl) :
    (rawContractUnl R₁ k₁).Iso (rawContractUnl R₂ (R₁.isoUnlEquiv e he k₁)) := by
  let k₂ := R₁.isoUnlEquiv e he k₁
  let eqU : {m : Fin R₁.unl // m ≠ k₁} ≃ {m : Fin R₂.unl // m ≠ k₂} :=
    { toFun := fun ⟨m, hm⟩ ↦ ⟨R₁.isoUnlEquiv e he m, fun h ↦
        hm ((R₁.isoUnlEquiv e he).injective h)⟩
      invFun := fun ⟨m, hm⟩ ↦ ⟨(R₁.isoUnlEquiv e he).symm m, fun h ↦
        hm ((Equiv.symm_apply_eq _).mp h)⟩
      left_inv := fun ⟨m, hm⟩ ↦ Subtype.ext ((R₁.isoUnlEquiv e he).symm_apply_apply m)
      right_inv := fun ⟨m, hm⟩ ↦ Subtype.ext ((R₁.isoUnlEquiv e he).apply_symm_apply m) }
  let f := Equiv.sumCongr (Equiv.refl (LabVert n)) eqU
  refine PhiTree.mkRaw_iso_of_equiv R₁.one_le R₂.one_le _ _ (rawContractUnlParent R₁ k₁)
    (rawContractUnlParent_root R₁ k₁) (rawContractUnlParent_reach R₁ k₁)
    (rawContractUnlParent_deg R₁ k₁) (rawContractUnlParent R₂ k₂)
    (rawContractUnlParent_root R₂ k₂) (rawContractUnlParent_reach R₂ k₂)
    (rawContractUnlParent_deg R₂ k₂) f (fun _ ↦ rfl) fun v ↦ ?_
  apply contractLift_injective R₂ k₂
  have hfe : ∀ x, contractLift R₂ k₂ (f x) = e (contractLift R₁ k₁ x) := by
    rintro (i | ⟨m, hm⟩)
    · exact (he i).symm
    · exact (RawGregTree.map_inr_eq_inr_isoUnlEquiv e he m).symm
  rw [contractLift_rawContractUnlParent, hfe, hfe, contractLift_rawContractUnlParent]
  have hmax : R₂.maxBetaChild k₂ = e (R₁.maxBetaChild k₁) := R₁.iso_maxBetaChild_eq e he k₁
  have hk_par : R₂.parent (.inr k₂) = e (R₁.parent (.inr k₁)) := by
    rw [← RawGregTree.map_inr_eq_inr_isoUnlEquiv e he k₁]
    exact RawGregTree.iso_parent_eq e he (.inr k₁)
  by_cases h1 : contractLift R₁ k₁ v = R₁.maxBetaChild k₁
  · have h1' : e (contractLift R₁ k₁ v) = R₂.maxBetaChild k₂ := by rw [h1, hmax]
    rw [rawContractUnlParentAux_eq_max R₂ k₂ h1', rawContractUnlParentAux_eq_max R₁ k₁ h1, hk_par]
  · have h1' : e (contractLift R₁ k₁ v) ≠ R₂.maxBetaChild k₂ := fun h ↦
      h1 (e.injective (h.trans hmax))
    by_cases h2 : R₁.parent (contractLift R₁ k₁ v) = .inr k₁
    · have h2' : R₂.parent (e (contractLift R₁ k₁ v)) = .inr k₂ := by
        rw [RawGregTree.iso_parent_eq e he, h2, RawGregTree.map_inr_eq_inr_isoUnlEquiv]
      rw [rawContractUnlParentAux_eq_child R₂ k₂ h1' h2',
        rawContractUnlParentAux_eq_child R₁ k₁ h1 h2, hmax]
    · have h2' : R₂.parent (e (contractLift R₁ k₁ v)) ≠ .inr k₂ := fun h ↦
        h2 (e.injective (by
          rw [← RawGregTree.iso_parent_eq e he, h, RawGregTree.map_inr_eq_inr_isoUnlEquiv]))
      rw [rawContractUnlParentAux_eq_other R₂ k₂ h1' h2',
        rawContractUnlParentAux_eq_other R₁ k₁ h1 h2, RawGregTree.iso_parent_eq e he]

/-- One-step unlabelled-vertex contraction relation on `GregTree n`: `MaxBetaStep G G'` holds
when `G = GregTree.mk R` and `G' = GregTree.mk (rawContractUnl R k)` for some raw representative
`R` and unlabelled vertex `k : Fin R.unl`. -/
def MaxBetaStep {n : ℕ} (G G' : GregTree n) : Prop :=
  ∃ (R : RawGregTree n) (k : Fin R.unl), G = GregTree.mk R ∧ G' = GregTree.mk (rawContractUnl R k)

theorem maxBetaStep_def {n : ℕ} (G G' : GregTree n) :
    MaxBetaStep G G' =
      ∃ (R : RawGregTree n) (k : Fin R.unl),
        G = GregTree.mk R ∧ G' = GregTree.mk (rawContractUnl R k) := by rfl

theorem maxBetaStep_iff {n : ℕ} {G G' : GregTree n} :
    MaxBetaStep G G' ↔
      ∃ (R : RawGregTree n) (k : Fin R.unl),
        G = GregTree.mk R ∧ G' = GregTree.mk (rawContractUnl R k) := by rfl

theorem unl_succ_of_maxBetaStep {n : ℕ} {G G' : GregTree n} (h : MaxBetaStep G G') :
    G'.unl + 1 = G.unl := by
  obtain ⟨R, k, rfl, rfl⟩ := h
  rw [GregTree.unl_mk, GregTree.unl_mk, rawContractUnl_unl]

end Contraction

/-! ### 2. Termination, Local Confluence, Newman's Lemma, and $\psi$ -/

section ConfluenceAndPsi

theorem isTerminating_maxBetaStep (n : ℕ) : Relation.IsTerminating (@MaxBetaStep n) := by
  rw [Relation.isTerminating_iff]
  exact Subrelation.wf (fun {b a} (h : MaxBetaStep a b) ↦ by
    change b.unl < a.unl
    have := unl_succ_of_maxBetaStep h; omega) (InvImage.wf GregTree.unl wellFounded_lt)

private noncomputable def doubleLift {n : ℕ} (R : RawGregTree n) (k₁ : Fin R.unl)
    (k₂' : Fin (rawContractUnl R k₁).unl) :
    (LabVert n ⊕ {m' : Fin (rawContractUnl R k₁).unl // m' ≠ k₂'}) → GregVert n R.unl :=
  fun v ↦ rawContractUnlLift R k₁ (contractLift (rawContractUnl R k₁) k₂' v)

private theorem doubleLift_inl {n : ℕ} (R : RawGregTree n) (k₁ : Fin R.unl)
    (k₂' : Fin (rawContractUnl R k₁).unl) (i : LabVert n) :
    doubleLift R k₁ k₂' (.inl i) = .inl i := by
  dsimp only [doubleLift]; rw [← rawContractUnlLift_inl R k₁ i]; rfl

private theorem doubleLift_injective {n : ℕ} (R : RawGregTree n) (k₁ : Fin R.unl)
    (k₂' : Fin (rawContractUnl R k₁).unl) : Function.Injective (doubleLift R k₁ k₂') :=
  (rawContractUnlLift_injective R k₁).comp (contractLift_injective (rawContractUnl R k₁) k₂')

private theorem doubleLift_ne_left {n : ℕ} (R : RawGregTree n) (k₁ : Fin R.unl)
    (k₂' : Fin (rawContractUnl R k₁).unl) (v) : doubleLift R k₁ k₂' v ≠ .inr k₁ :=
  rawContractUnlLift_ne R k₁ _

private theorem doubleLift_ne_right {n : ℕ} (R : RawGregTree n) (k₁ k₂ : Fin R.unl)
    (k₂' : Fin (rawContractUnl R k₁).unl)
    (hk₂' : rawContractUnlLift R k₁ (.inr k₂') = .inr k₂) (v) :
    doubleLift R k₁ k₂' v ≠ .inr k₂ := fun h ↦
  contractLift_ne (rawContractUnl R k₁) k₂' v
    (rawContractUnlLift_injective R k₁ (h.trans hk₂'.symm))

private noncomputable def rawUnliftVert {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    (x : GregVert n R.unl) (hx : x ≠ .inr k) : GregVert n (rawContractUnl R k).unl :=
  rawContractUnlEquiv R k (contractUnlift R k x hx)

private theorem rawContractUnlLift_rawUnliftVert {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    (x : GregVert n R.unl) (hx : x ≠ .inr k) :
    rawContractUnlLift R k (rawUnliftVert R k x hx) = x := by
  dsimp only [rawContractUnlLift, rawUnliftVert]
  rw [Equiv.symm_apply_apply, contractLift_contractUnlift]

private theorem rawUnliftVert_inl {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    (i : LabVert n) (hi : (.inl i : GregVert n R.unl) ≠ .inr k) :
    rawUnliftVert R k (.inl i) hi = .inl i := by
  dsimp only [rawUnliftVert]; exact rawContractUnlEquiv_inl R k i

private noncomputable def doubleEquiv {n : ℕ} (R : RawGregTree n) {k₁ k₂ : Fin R.unl}
    (k₂' : Fin (rawContractUnl R k₁).unl) (k₁' : Fin (rawContractUnl R k₂).unl)
    (hk₂' : rawContractUnlLift R k₁ (.inr k₂') = .inr k₂)
    (hk₁' : rawContractUnlLift R k₂ (.inr k₁') = .inr k₁) :
    (LabVert n ⊕ {m' : Fin (rawContractUnl R k₁).unl // m' ≠ k₂'}) ≃
      (LabVert n ⊕ {m' : Fin (rawContractUnl R k₂).unl // m' ≠ k₁'}) :=
  let R₁ := rawContractUnl R k₁; let R₂ := rawContractUnl R k₂
  { toFun := fun v ↦
      let hx₁ : doubleLift R k₁ k₂' v ≠ .inr k₁ := doubleLift_ne_left R k₁ k₂' v
      let hx₂ : doubleLift R k₁ k₂' v ≠ .inr k₂ := doubleLift_ne_right R k₁ k₂ k₂' hk₂' v
      let w := rawUnliftVert R k₂ (doubleLift R k₁ k₂' v) hx₂
      contractUnlift R₂ k₁' w fun h ↦ hx₁ <| by
        rw [← rawContractUnlLift_rawUnliftVert R k₂ (doubleLift R k₁ k₂' v) hx₂,
          show rawUnliftVert R k₂ (doubleLift R k₁ k₂' v) hx₂ = .inr k₁' from h, hk₁']
    invFun := fun v ↦
      let hx₂ : doubleLift R k₂ k₁' v ≠ .inr k₂ := doubleLift_ne_left R k₂ k₁' v
      let hx₁ : doubleLift R k₂ k₁' v ≠ .inr k₁ := doubleLift_ne_right R k₂ k₁ k₁' hk₁' v
      let w := rawUnliftVert R k₁ (doubleLift R k₂ k₁' v) hx₁
      contractUnlift R₁ k₂' w fun h ↦ hx₂ <| by
        rw [← rawContractUnlLift_rawUnliftVert R k₁ (doubleLift R k₂ k₁' v) hx₁,
          show rawUnliftVert R k₁ (doubleLift R k₂ k₁' v) hx₁ = .inr k₂' from h, hk₂']
    left_inv := fun v ↦ by
      apply doubleLift_injective R k₁ k₂'
      have h1 : ∀ u h, doubleLift R k₁ k₂' (contractUnlift R₁ k₂' u h) =
          rawContractUnlLift R k₁ u := fun u h ↦ by
        dsimp only [doubleLift]; rw [contractLift_contractUnlift]
      have h2 : ∀ u h, doubleLift R k₂ k₁' (contractUnlift R₂ k₁' u h) =
          rawContractUnlLift R k₂ u := fun u h ↦ by
        dsimp only [doubleLift]; rw [contractLift_contractUnlift]
      dsimp only
      rw [h1, rawContractUnlLift_rawUnliftVert, h2, rawContractUnlLift_rawUnliftVert]
    right_inv := fun v ↦ by
      apply doubleLift_injective R k₂ k₁'
      have h1 : ∀ u h, doubleLift R k₁ k₂' (contractUnlift R₁ k₂' u h) =
          rawContractUnlLift R k₁ u := fun u h ↦ by
        dsimp only [doubleLift]; rw [contractLift_contractUnlift]
      have h2 : ∀ u h, doubleLift R k₂ k₁' (contractUnlift R₂ k₁' u h) =
          rawContractUnlLift R k₂ u := fun u h ↦ by
        dsimp only [doubleLift]; rw [contractLift_contractUnlift]
      dsimp only
      rw [h2, rawContractUnlLift_rawUnliftVert, h1, rawContractUnlLift_rawUnliftVert] }

private theorem doubleEquiv_inl {n : ℕ} (R : RawGregTree n) {k₁ k₂ : Fin R.unl}
    (k₂' : Fin (rawContractUnl R k₁).unl) (k₁' : Fin (rawContractUnl R k₂).unl)
    (hk₂' : rawContractUnlLift R k₁ (.inr k₂') = .inr k₂)
    (hk₁' : rawContractUnlLift R k₂ (.inr k₁') = .inr k₁) (i : LabVert n) :
    doubleEquiv R k₂' k₁' hk₂' hk₁' (.inl i) = .inl i := by
  change contractUnlift (rawContractUnl R k₂) k₁'
    (rawUnliftVert R k₂ (doubleLift R k₁ k₂' (.inl i)) _) _ = .inl i
  simp only [doubleLift_inl, rawUnliftVert_inl]; rfl

private theorem doubleLift_doubleEquiv {n : ℕ} (R : RawGregTree n) {k₁ k₂ : Fin R.unl}
    (k₂' : Fin (rawContractUnl R k₁).unl) (k₁' : Fin (rawContractUnl R k₂).unl)
    (hk₂' : rawContractUnlLift R k₁ (.inr k₂') = .inr k₂)
    (hk₁' : rawContractUnlLift R k₂ (.inr k₁') = .inr k₁) (v) :
    doubleLift R k₂ k₁' (doubleEquiv R k₂' k₁' hk₂' hk₁' v) = doubleLift R k₁ k₂' v := by
  dsimp only [doubleLift]
  change rawContractUnlLift R k₂ (contractLift (rawContractUnl R k₂) k₁'
    (contractUnlift (rawContractUnl R k₂) k₁'
      (rawUnliftVert R k₂ (doubleLift R k₁ k₂' v) _) _)) = doubleLift R k₁ k₂' v
  rw [contractLift_contractUnlift, rawContractUnlLift_rawUnliftVert]

private theorem doubleLift_rawContractUnlParent {n : ℕ} (R : RawGregTree n) (k₁ : Fin R.unl)
    (k₂' : Fin (rawContractUnl R k₁).unl) (v) :
    doubleLift R k₁ k₂' (rawContractUnlParent (rawContractUnl R k₁) k₂' v) =
      rawContractUnlLift R k₁ (rawContractUnlParentAux (rawContractUnl R k₁) k₂'
        (contractLift (rawContractUnl R k₁) k₂' v)) := by
  dsimp only [doubleLift]; rw [contractLift_rawContractUnlParent]

private theorem rawContractUnl_comm_of_maxBetaChild_eq {n : ℕ} (R : RawGregTree n)
    {k₁ k₂ : Fin R.unl} (hne : k₁ ≠ k₂) (hmax : R.maxBetaChild k₁ = .inr k₂) :
    Relation.Joinable (@MaxBetaStep n) (GregTree.mk (rawContractUnl R k₁))
      (GregTree.mk (rawContractUnl R k₂)) := by
  let R₁ := rawContractUnl R k₁
  let R₂ := rawContractUnl R k₂
  let j₂ := R.maxBetaChild k₂
  have hj₂_mem : j₂ ∈ R.children (.inr k₂) := R.maxBetaChild_mem k₂
  have hj₂_ch := (R.mem_children_iff).mp hj₂_mem
  have hj₁_mem : (.inr k₂ : GregVert n R.unl) ∈ R.children (.inr k₁) :=
    hmax ▸ R.maxBetaChild_mem k₁
  have hpar_k₂ : R.parent (.inr k₂) = .inr k₁ :=
    R.isTree.isAncestor_treeParent_of_isChild ((R.mem_children_iff).mp hj₁_mem)
  have hpar_j₂ : R.parent j₂ = .inr k₂ := R.isTree.isAncestor_treeParent_of_isChild hj₂_ch
  have hj₂_ne_k₂ : j₂ ≠ .inr k₂ := hj₂_ch.ne.symm
  have hj₂_ne_k₁ : j₂ ≠ .inr k₁ := fun h ↦ by
    have hlen₁ := ((R.mem_children_iff).mp (h ▸ hj₂_mem)).vertexLength_eq
    have hlen₂ := ((R.mem_children_iff).mp hj₁_mem).vertexLength_eq
    omega
  obtain ⟨u₂, hu₂, _⟩ := rawContractUnlLift_existsUnique_of_ne R k₁
    (show (.inr k₂ : GregVert n R.unl) ≠ .inr k₁ from fun h ↦ hne (Sum.inr.inj h).symm)
  obtain ⟨k₂', hk₂'⟩ := (rawContractUnlLift_isUnlabelled_iff R k₁ u₂).mpr ⟨k₂, hu₂⟩
  rw [hk₂'] at hu₂
  obtain ⟨u₁, hu₁, _⟩ := rawContractUnlLift_existsUnique_of_ne R k₂
    (show (.inr k₁ : GregVert n R.unl) ≠ .inr k₂ from fun h ↦ hne (Sum.inr.inj h))
  obtain ⟨k₁', hk₁'⟩ := (rawContractUnlLift_isUnlabelled_iff R k₂ u₁).mpr ⟨k₁, hu₁⟩
  rw [hk₁'] at hu₁
  obtain ⟨w₂₁, hw₂₁, _⟩ := rawContractUnlLift_existsUnique_of_ne R k₁ hj₂_ne_k₁
  obtain ⟨w₂₂, hw₂₂, _⟩ := rawContractUnlLift_existsUnique_of_ne R k₂ hj₂_ne_k₂
  have hw₂₁_root : w₂₁ ≠ R₁.root := fun h ↦ hj₂_ch.ne_root <| by
    have hr : R₁.root = .inl (rootVert R.one_le) := rfl
    rw [← hw₂₁, h, hr, rawContractUnlLift_inl, R.root_eq_inl]
  have hw₂₂_root : w₂₂ ≠ R₂.root := fun h ↦ hj₂_ch.ne_root <| by
    have hr : R₂.root = .inl (rootVert R.one_le) := rfl
    rw [← hw₂₂, h, hr, rawContractUnlLift_inl, R.root_eq_inl]
  have hmax₁ : R₁.maxBetaChild k₂' = w₂₁ := by
    apply R₁.maxBetaChild_eq_of
    · rw [rawContractUnl_mem_children_iff]
      refine ⟨hw₂₁_root, ?_⟩
      rw [hw₂₁, hu₂, rawContractUnlParentAux_eq_other R k₁ (by rw [hmax]; exact hj₂_ne_k₂)
        (by rw [hpar_j₂]; exact fun h ↦ hne (Sum.inr.inj h).symm), hpar_j₂]
    · intro c hc
      rw [rawContractUnl_mem_children_iff] at hc
      have hxc : rawContractUnlLift R k₁ c ≠ R.maxBetaChild k₁ := by
        rw [hmax]; intro h
        have heq := rawContractUnlLift_injective R k₁ (h.trans hu₂.symm)
        have hpc := hc.2
        rw [heq, hu₂, rawContractUnlParentAux_eq_max R k₁ hmax.symm] at hpc
        have hk₁_root : (.inr k₁ : GregVert n R.unl) ≠ R.root := by intro e; cases e
        have hlen₁ := (R.isTree.isChild_treeParent hk₁_root).vertexLength_eq
        rw [← R.parent_def, hpc] at hlen₁
        have hlen₂ := ((R.mem_children_iff).mp hj₁_mem).vertexLength_eq
        omega
      rw [rawContractUnl_beta_eq_of_ne R k₁ hxc,
        rawContractUnl_beta_eq_of_ne R k₁ (by rw [hw₂₁, hmax]; exact hj₂_ne_k₂), hw₂₁]
      have hpc := hc.2; rw [hu₂] at hpc
      dsimp only [rawContractUnlParentAux] at hpc
      split_ifs at hpc with h1 h2
      · exact absurd h1 hxc
      · have hx_root : rawContractUnlLift R k₁ c ≠ R.root := fun h ↦ by
          rw [h, R.parent_root] at h2; cases h2
        have hx_ch : rawContractUnlLift R k₁ c ∈ R.children (.inr k₁) := (R.mem_children_iff).mpr
          ((R.isTree.treeParent_eq_iff hx_root).mp (by rw [← R.parent_def]; exact h2))
        have hlt := R.beta_lt_maxBetaChild k₁ hx_ch hxc
        rw [hmax] at hlt
        exact le_trans hlt.le (R.beta_le_of_mem_children hj₂_mem)
      · have hx_root : rawContractUnlLift R k₁ c ≠ R.root := fun h ↦ by
          rw [h, R.parent_root] at hpc; cases hpc
        have hx_ch : rawContractUnlLift R k₁ c ∈ R.children (.inr k₂) := (R.mem_children_iff).mpr
          ((R.isTree.treeParent_eq_iff hx_root).mp (by rw [← R.parent_def]; exact hpc))
        exact R.beta_le_maxBetaChild k₂ hx_ch
  have hmax₂ : R₂.maxBetaChild k₁' = w₂₂ := by
    apply R₂.maxBetaChild_eq_of
    · rw [rawContractUnl_mem_children_iff]
      refine ⟨hw₂₂_root, ?_⟩
      rw [hw₂₂, hu₁, rawContractUnlParentAux_eq_max R k₂ rfl, hpar_k₂]
    · intro c hc
      rw [rawContractUnl_mem_children_iff] at hc
      by_cases hcw : c = w₂₂
      · subst hcw; exact le_rfl
      · have hxc : rawContractUnlLift R k₂ c ≠ R.maxBetaChild k₂ := fun h ↦
          hcw (rawContractUnlLift_injective R k₂ (h.trans hw₂₂.symm))
        rw [rawContractUnl_beta_eq_of_ne R k₂ hxc,
          rawContractUnl_beta_maxBetaChild R k₂ hw₂₂]
        have hpc := hc.2; rw [hu₁] at hpc
        have hpx₂ : R.parent (rawContractUnlLift R k₂ c) ≠ .inr k₂ := fun h ↦ by
          rw [rawContractUnlParentAux_eq_child R k₂ hxc h] at hpc
          have hlen₂ := hj₂_ch.vertexLength_eq
          dsimp only [j₂] at hlen₂
          rw [hpc] at hlen₂
          have hlen₁ := ((R.mem_children_iff).mp hj₁_mem).vertexLength_eq
          omega
        rw [rawContractUnlParentAux_eq_other R k₂ hxc hpx₂] at hpc
        have hx_root : rawContractUnlLift R k₂ c ≠ R.root := fun h ↦ by
          rw [h, R.parent_root] at hpc; cases hpc
        have hx_ch : rawContractUnlLift R k₂ c ∈ R.children (.inr k₁) := (R.mem_children_iff).mpr
          ((R.isTree.treeParent_eq_iff hx_root).mp (by rw [← R.parent_def]; exact hpc))
        have := R.beta_le_maxBetaChild k₁ hx_ch
        rwa [hmax] at this
  have hiso : (rawContractUnl R₁ k₂').Iso (rawContractUnl R₂ k₁') := by
    let f := doubleEquiv R k₂' k₁' hu₂ hu₁
    refine PhiTree.mkRaw_iso_of_equiv R₁.one_le R₂.one_le _ _ (rawContractUnlParent R₁ k₂')
      (rawContractUnlParent_root R₁ k₂') (rawContractUnlParent_reach R₁ k₂')
      (rawContractUnlParent_deg R₁ k₂') (rawContractUnlParent R₂ k₁')
      (rawContractUnlParent_root R₂ k₁') (rawContractUnlParent_reach R₂ k₁')
      (rawContractUnlParent_deg R₂ k₁') f (doubleEquiv_inl R k₂' k₁' hu₂ hu₁) fun v ↦ ?_
    apply doubleLift_injective R k₂ k₁'
    rw [doubleLift_rawContractUnlParent, doubleLift_doubleEquiv, doubleLift_rawContractUnlParent]
    set y₁ := contractLift R₁ k₂' v
    set y₂ := contractLift R₂ k₁' (f v)
    have hy_eq : rawContractUnlLift R k₂ y₂ = rawContractUnlLift R k₁ y₁ :=
      doubleLift_doubleEquiv R k₂' k₁' hu₂ hu₁ v
    set x := rawContractUnlLift R k₁ y₁
    have hx_eq₂ : rawContractUnlLift R k₂ y₂ = x := hy_eq
    have hx_ne₁ : x ≠ .inr k₁ := rawContractUnlLift_ne R k₁ y₁
    have hx_ne₂ : x ≠ .inr k₂ := fun h ↦ contractLift_ne R₁ k₂' v
      (rawContractUnlLift_injective R k₁ (h.trans hu₂.symm))
    have hL_eval : rawContractUnlLift R k₂ (rawContractUnlParentAux R₂ k₁' y₂) =
        if x = j₂ then R.parent (.inr k₁)
        else if R.parent x = .inr k₁ ∨ R.parent x = .inr k₂ then j₂
        else R.parent x := by
      have h1 : (y₂ = R₂.maxBetaChild k₁') ↔ x = j₂ := by
        rw [hmax₂, ← hx_eq₂, ← hw₂₂, (rawContractUnlLift_injective R k₂).eq_iff]
      have h2 : R₂.parent y₂ = .inr k₁' ↔ rawContractUnlParentAux R k₂ x = .inr k₁ := by
        rw [← (rawContractUnlLift_injective R k₂).eq_iff, rawContractUnlLift_parent, hu₁, hx_eq₂]
      by_cases hxj₂ : x = j₂
      · rw [rawContractUnlParentAux_eq_max R₂ k₁' (h1.mpr hxj₂), rawContractUnlLift_parent, hu₁,
          ite_eq_left hxj₂]
        exact rawContractUnlParentAux_eq_other R k₂ (fun h ↦ hj₂_ne_k₁ h.symm) fun h ↦ by
          have hk_root : (.inr k₁ : GregVert n R.unl) ≠ R.root := by intro e; cases e
          have hlen₂ := (R.isTree.isChild_treeParent hk_root).vertexLength_eq
          rw [← R.parent_def, h] at hlen₂
          have hlen₁ := ((R.mem_children_iff).mp hj₁_mem).vertexLength_eq
          omega
      · have hy₂_ne : y₂ ≠ R₂.maxBetaChild k₁' := fun h ↦ hxj₂ (h1.mp h)
        rw [ite_eq_right hxj₂]
        by_cases hrc : rawContractUnlParentAux R k₂ x = .inr k₁
        · rw [rawContractUnlParentAux_eq_child R₂ k₁' hy₂_ne (h2.mpr hrc), hmax₂, hw₂₂]
          have hp : R.parent x = .inr k₁ := by
            rwa [rawContractUnlParentAux_eq_other R k₂ hxj₂ (fun h ↦ by
              rw [rawContractUnlParentAux_eq_child R k₂ hxj₂ h] at hrc
              exact hj₂_ne_k₁ hrc)] at hrc
          rw [ite_eq_left (Or.inl hp)]
        · have hy₂_np : R₂.parent y₂ ≠ .inr k₁' := fun h ↦ hrc (h2.mp h)
          rw [rawContractUnlParentAux_eq_other R₂ k₁' hy₂_ne hy₂_np, rawContractUnlLift_parent,
            hx_eq₂]
          by_cases hpx₂ : R.parent x = .inr k₂
          · rw [rawContractUnlParentAux_eq_child R k₂ hxj₂ hpx₂, ite_eq_left (Or.inr hpx₂)]
          · have hpx₁ : R.parent x ≠ .inr k₁ := fun h ↦
              hrc ((rawContractUnlParentAux_eq_other R k₂ hxj₂ hpx₂).trans h)
            rw [rawContractUnlParentAux_eq_other R k₂ hxj₂ hpx₂, ite_eq_right (by tauto)]
    have hR_eval : rawContractUnlLift R k₁ (rawContractUnlParentAux R₁ k₂' y₁) =
        if x = j₂ then R.parent (.inr k₁)
        else if R.parent x = .inr k₁ ∨ R.parent x = .inr k₂ then j₂
        else R.parent x := by
      have h1 : (y₁ = R₁.maxBetaChild k₂') ↔ x = j₂ := by
        rw [hmax₁, ← hw₂₁, (rawContractUnlLift_injective R k₁).eq_iff]
      have h2 : R₁.parent y₁ = .inr k₂' ↔ rawContractUnlParentAux R k₁ x = .inr k₂ := by
        rw [← (rawContractUnlLift_injective R k₁).eq_iff, rawContractUnlLift_parent, hu₂]
      by_cases hxj₂ : x = j₂
      · rw [rawContractUnlParentAux_eq_max R₁ k₂' (h1.mpr hxj₂), rawContractUnlLift_parent, hu₂,
          rawContractUnlParentAux_eq_max R k₁ hmax.symm, ite_eq_left hxj₂]
      · have hy₁_ne : y₁ ≠ R₁.maxBetaChild k₂' := fun h ↦ hxj₂ (h1.mp h)
        rw [ite_eq_right hxj₂]
        by_cases hrc : rawContractUnlParentAux R k₁ x = .inr k₂
        · rw [rawContractUnlParentAux_eq_child R₁ k₂' hy₁_ne (h2.mpr hrc), hmax₁, hw₂₁]
          have hpor : R.parent x = .inr k₁ ∨ R.parent x = .inr k₂ := by
            by_cases hpx₁ : R.parent x = .inr k₁
            · exact Or.inl hpx₁
            · rw [rawContractUnlParentAux_eq_other R k₁ (by rw [hmax]; exact hx_ne₂) hpx₁] at hrc
              exact Or.inr hrc
          rw [ite_eq_left hpor]
        · have hy₁_np : R₁.parent y₁ ≠ .inr k₂' := fun h ↦ hrc (h2.mp h)
          rw [rawContractUnlParentAux_eq_other R₁ k₂' hy₁_ne hy₁_np, rawContractUnlLift_parent]
          have hpx₁ : R.parent x ≠ .inr k₁ := fun h ↦
            hrc ((rawContractUnlParentAux_eq_child R k₁ (by rw [hmax]; exact hx_ne₂) h).trans hmax)
          have hpx₂ : R.parent x ≠ .inr k₂ := fun h ↦
            hrc ((rawContractUnlParentAux_eq_other R k₁ (by rw [hmax]; exact hx_ne₂) hpx₁).trans h)
          rw [ite_eq_right (by tauto)]
          exact rawContractUnlParentAux_eq_other R k₁ (by rw [hmax]; exact hx_ne₂) hpx₁
    rw [hL_eval, hR_eval]
  refine ⟨GregTree.mk (rawContractUnl R₁ k₂'), ?_, ?_⟩
  · exact Relation.ReflTransGen.single ⟨R₁, k₂', rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨R₂, k₁', rfl, GregTree.mk_eq_mk_iff.mpr hiso⟩

private theorem maxBetaChild_disjoint_aux {n : ℕ} (R : RawGregTree n) {k₁ k₂ : Fin R.unl}
    (hne : k₁ ≠ k₂) (h1 : R.maxBetaChild k₁ ≠ .inr k₂) (_h2 : R.maxBetaChild k₂ ≠ .inr k₁) :
    let R₁ := rawContractUnl R k₁
    ∀ (k₂' : Fin R₁.unl) (w₁₁ w₂₁ : GregVert n R₁.unl),
      rawContractUnlLift R k₁ (.inr k₂') = .inr k₂ →
      rawContractUnlLift R k₁ w₁₁ = R.maxBetaChild k₁ →
      rawContractUnlLift R k₁ w₂₁ = R.maxBetaChild k₂ →
      R₁.maxBetaChild k₂' = w₂₁ := by
  intro R₁ k₂' w₁₁ w₂₁ hu₂ hw₁₁ hw₂₁
  let j₁ := R.maxBetaChild k₁; let j₂ := R.maxBetaChild k₂
  have hj₂_ch := (R.mem_children_iff).mp (R.maxBetaChild_mem k₂)
  have hpar_j₂ : R.parent j₂ = .inr k₂ := R.isTree.isAncestor_treeParent_of_isChild hj₂_ch
  have hj₁₂ : j₁ ≠ j₂ := fun h ↦ hne <| by
    have p1 : R.parent j₁ = .inr k₁ :=
      R.isTree.isAncestor_treeParent_of_isChild ((R.mem_children_iff).mp (R.maxBetaChild_mem k₁))
    have p2 : R.parent j₂ = .inr k₂ := hpar_j₂
    rw [← h] at p2; exact Sum.inr.inj (p1.symm.trans p2)
  have hw₂₁_root : w₂₁ ≠ R₁.root := fun h ↦ hj₂_ch.ne_root <| by
    have hr : R₁.root = .inl (rootVert R.one_le) := rfl
    rw [← hw₂₁, h, hr, rawContractUnlLift_inl, R.root_eq_inl]
  have hbw₂₁ : R₁.beta w₂₁ = R.beta j₂ :=
    (rawContractUnl_beta_eq_of_ne R k₁ (by rw [hw₂₁]; exact hj₁₂.symm)).trans
      (congrArg R.beta hw₂₁)
  apply R₁.maxBetaChild_eq_of
  · rw [rawContractUnl_mem_children_iff]
    refine ⟨hw₂₁_root, ?_⟩
    rw [hw₂₁, hu₂, rawContractUnlParentAux_eq_other R k₁ hj₁₂.symm
      (by rw [hpar_j₂]; exact fun h ↦ hne (Sum.inr.inj h).symm), hpar_j₂]
  · intro c hc
    rw [rawContractUnl_mem_children_iff] at hc
    rw [hbw₂₁]
    have hpc := hc.2; rw [hu₂] at hpc
    by_cases hcw : c = w₁₁
    · have hxc : rawContractUnlLift R k₁ c = j₁ := hcw ▸ hw₁₁
      rw [hcw, rawContractUnl_beta_maxBetaChild R k₁ hw₁₁]
      rw [hxc, rawContractUnlParentAux_eq_max R k₁ rfl] at hpc
      have hk₁_root : (.inr k₁ : GregVert n R.unl) ≠ R.root := by intro e; cases e
      have hk₁_ch : (.inr k₁ : GregVert n R.unl) ∈ R.children (.inr k₂) := (R.mem_children_iff).mpr
        ((R.isTree.treeParent_eq_iff hk₁_root).mp (by rw [← R.parent_def]; exact hpc))
      exact R.beta_le_maxBetaChild k₂ hk₁_ch
    · have hxc : rawContractUnlLift R k₁ c ≠ j₁ := fun h ↦
        hcw (rawContractUnlLift_injective R k₁ (h.trans hw₁₁.symm))
      rw [rawContractUnl_beta_eq_of_ne R k₁ hxc]
      have hpc' : R.parent (rawContractUnlLift R k₁ c) = .inr k₂ := by
        by_cases hpx : R.parent (rawContractUnlLift R k₁ c) = .inr k₁
        · rw [rawContractUnlParentAux_eq_child R k₁ hxc hpx] at hpc; exact absurd hpc h1
        · rwa [rawContractUnlParentAux_eq_other R k₁ hxc hpx] at hpc
      have hx_root : rawContractUnlLift R k₁ c ≠ R.root := fun h ↦ by
        rw [h, R.parent_root] at hpc'; cases hpc'
      have hx_ch : rawContractUnlLift R k₁ c ∈ R.children (.inr k₂) := (R.mem_children_iff).mpr
        ((R.isTree.treeParent_eq_iff hx_root).mp (by rw [← R.parent_def]; exact hpc'))
      exact R.beta_le_maxBetaChild k₂ hx_ch

private theorem disjoint_lift_eval {n : ℕ} (R : RawGregTree n) {k₁ k₂ : Fin R.unl}
    (hne : k₁ ≠ k₂) (h1 : R.maxBetaChild k₁ ≠ .inr k₂) (_h2 : R.maxBetaChild k₂ ≠ .inr k₁)
    (k₂' : Fin (rawContractUnl R k₁).unl) (hu₂ : rawContractUnlLift R k₁ (.inr k₂') = .inr k₂)
    (_w₁₁ w₂₁ : GregVert n (rawContractUnl R k₁).unl)
    (hw₂₁ : rawContractUnlLift R k₁ w₂₁ = R.maxBetaChild k₂)
    (hmax₁ : (rawContractUnl R k₁).maxBetaChild k₂' = w₂₁)
    (y : GregVert n (rawContractUnl R k₁).unl)
    (_hy_ne : rawContractUnlLift R k₁ y ≠ .inr k₂) :
    let j₁ := R.maxBetaChild k₁; let j₂ := R.maxBetaChild k₂
    let x := rawContractUnlLift R k₁ y
    rawContractUnlLift R k₁ (rawContractUnlParentAux (rawContractUnl R k₁) k₂' y) =
      if x = j₁ then if R.parent (.inr k₁) = .inr k₂ then j₂ else R.parent (.inr k₁)
      else if x = j₂ then if R.parent (.inr k₂) = .inr k₁ then j₁ else R.parent (.inr k₂)
      else if R.parent x = .inr k₁ then j₁
      else if R.parent x = .inr k₂ then j₂
      else R.parent x := by
  classical
  dsimp only
  let R₁ := rawContractUnl R k₁
  let j₁ := R.maxBetaChild k₁; let j₂ := R.maxBetaChild k₂
  let x := rawContractUnlLift R k₁ y
  have hj₁₂ : j₁ ≠ j₂ := fun h ↦ hne <| by
    have p1 : R.parent j₁ = .inr k₁ :=
      R.isTree.isAncestor_treeParent_of_isChild ((R.mem_children_iff).mp (R.maxBetaChild_mem k₁))
    have p2 : R.parent j₂ = .inr k₂ :=
      R.isTree.isAncestor_treeParent_of_isChild ((R.mem_children_iff).mp (R.maxBetaChild_mem k₂))
    rw [← h] at p2; exact Sum.inr.inj (p1.symm.trans p2)
  have h1_iff : (y = R₁.maxBetaChild k₂') ↔ x = j₂ := by
    change (y = R₁.maxBetaChild k₂') ↔ rawContractUnlLift R k₁ y = R.maxBetaChild k₂
    rw [hmax₁, ← hw₂₁, (rawContractUnlLift_injective R k₁).eq_iff]
  have h2_iff : R₁.parent y = .inr k₂' ↔ rawContractUnlParentAux R k₁ x = .inr k₂ := by
    rw [← (rawContractUnlLift_injective R k₁).eq_iff, rawContractUnlLift_parent, hu₂]
  by_cases hxj₂ : x = j₂
  · have hy_max : y = R₁.maxBetaChild k₂' := h1_iff.mpr hxj₂
    change rawContractUnlLift R k₁ (rawContractUnlParentAux R₁ k₂' y) = _
    rw [rawContractUnlParentAux_eq_max R₁ k₂' hy_max, rawContractUnlLift_parent, hu₂]
    rw [ite_eq_right (show x ≠ j₁ from hxj₂ ▸ hj₁₂.symm), ite_eq_left hxj₂]
    by_cases hpk : R.parent (.inr k₂) = .inr k₁
    · rw [rawContractUnlParentAux_eq_child R k₁ h1.symm hpk, ite_eq_left hpk]
    · rw [rawContractUnlParentAux_eq_other R k₁ h1.symm hpk, ite_eq_right hpk]
  · have hy_ne_max : y ≠ R₁.maxBetaChild k₂' := fun h ↦ hxj₂ (h1_iff.mp h)
    by_cases hrc : rawContractUnlParentAux R k₁ x = .inr k₂
    · have hy_par : R₁.parent y = .inr k₂' := h2_iff.mpr hrc
      change rawContractUnlLift R k₁ (rawContractUnlParentAux R₁ k₂' y) = _
      rw [rawContractUnlParentAux_eq_child R₁ k₂' hy_ne_max hy_par, hmax₁, hw₂₁]
      change j₂ = _
      by_cases hxj₁ : x = j₁
      · rw [ite_eq_left hxj₁]
        have hpk : R.parent (.inr k₁) = .inr k₂ := by
          rwa [← rawContractUnlParentAux_eq_max R k₁ hxj₁]
        rw [ite_eq_left hpk]
      · rw [ite_eq_right hxj₁, ite_eq_right hxj₂]
        have hpx₁ : R.parent x ≠ .inr k₁ := fun h ↦ by
          have := rawContractUnlParentAux_eq_child R k₁ hxj₁ h
          rw [this] at hrc; exact h1 hrc
        have hpx₂ : R.parent x = .inr k₂ := by
          rwa [← rawContractUnlParentAux_eq_other R k₁ hxj₁ hpx₁]
        rw [ite_eq_right hpx₁, ite_eq_left hpx₂]
    · have hy_ne_par : R₁.parent y ≠ .inr k₂' := fun h ↦ hrc (h2_iff.mp h)
      change rawContractUnlLift R k₁ (rawContractUnlParentAux R₁ k₂' y) = _
      rw [rawContractUnlParentAux_eq_other R₁ k₂' hy_ne_max hy_ne_par, rawContractUnlLift_parent]
      change rawContractUnlParentAux R k₁ x = _
      by_cases hxj₁ : x = j₁
      · rw [ite_eq_left hxj₁, rawContractUnlParentAux_eq_max R k₁ hxj₁]
        have hpk : R.parent (.inr k₁) ≠ .inr k₂ := fun h ↦
          hrc ((rawContractUnlParentAux_eq_max R k₁ hxj₁).trans h)
        rw [ite_eq_right hpk]
      · rw [ite_eq_right hxj₁, ite_eq_right hxj₂]
        by_cases hpx₁ : R.parent x = .inr k₁
        · rw [ite_eq_left hpx₁, rawContractUnlParentAux_eq_child R k₁ hxj₁ hpx₁]
        · have hpx₂ : R.parent x ≠ .inr k₂ := fun h ↦
            hrc ((rawContractUnlParentAux_eq_other R k₁ hxj₁ hpx₁).trans h)
          rw [ite_eq_right hpx₁, ite_eq_right hpx₂,
            rawContractUnlParentAux_eq_other R k₁ hxj₁ hpx₁]

private theorem rawContractUnl_comm_of_disjoint {n : ℕ} (R : RawGregTree n)
    {k₁ k₂ : Fin R.unl} (hne : k₁ ≠ k₂)
    (h1 : R.maxBetaChild k₁ ≠ .inr k₂) (h2 : R.maxBetaChild k₂ ≠ .inr k₁) :
    Relation.Joinable (@MaxBetaStep n) (GregTree.mk (rawContractUnl R k₁))
      (GregTree.mk (rawContractUnl R k₂)) := by
  let R₁ := rawContractUnl R k₁; let R₂ := rawContractUnl R k₂
  let j₁ := R.maxBetaChild k₁; let j₂ := R.maxBetaChild k₂
  have hj₁_ch := (R.mem_children_iff).mp (R.maxBetaChild_mem k₁)
  have hj₂_ch := (R.mem_children_iff).mp (R.maxBetaChild_mem k₂)
  have hj₁₂ : j₁ ≠ j₂ := fun h ↦ hne <| by
    have p1 : R.parent j₁ = .inr k₁ := R.isTree.isAncestor_treeParent_of_isChild hj₁_ch
    have p2 : R.parent j₂ = .inr k₂ := R.isTree.isAncestor_treeParent_of_isChild hj₂_ch
    rw [← h] at p2; exact Sum.inr.inj (p1.symm.trans p2)
  obtain ⟨u₂, hu₂, _⟩ := rawContractUnlLift_existsUnique_of_ne R k₁
    (show (.inr k₂ : GregVert n R.unl) ≠ .inr k₁ from fun h ↦ hne (Sum.inr.inj h).symm)
  obtain ⟨k₂', hk₂'⟩ := (rawContractUnlLift_isUnlabelled_iff R k₁ u₂).mpr ⟨k₂, hu₂⟩
  rw [hk₂'] at hu₂
  obtain ⟨u₁, hu₁, _⟩ := rawContractUnlLift_existsUnique_of_ne R k₂
    (show (.inr k₁ : GregVert n R.unl) ≠ .inr k₂ from fun h ↦ hne (Sum.inr.inj h))
  obtain ⟨k₁', hk₁'⟩ := (rawContractUnlLift_isUnlabelled_iff R k₂ u₁).mpr ⟨k₁, hu₁⟩
  rw [hk₁'] at hu₁
  obtain ⟨w₁₁, hw₁₁, _⟩ := rawContractUnlLift_existsUnique_of_ne R k₁ hj₁_ch.ne.symm
  obtain ⟨w₂₁, hw₂₁, _⟩ := rawContractUnlLift_existsUnique_of_ne R k₁ h2
  obtain ⟨w₁₂, hw₁₂, _⟩ := rawContractUnlLift_existsUnique_of_ne R k₂ h1
  obtain ⟨w₂₂, hw₂₂, _⟩ := rawContractUnlLift_existsUnique_of_ne R k₂ hj₂_ch.ne.symm
  have hmax₁ : R₁.maxBetaChild k₂' = w₂₁ :=
    maxBetaChild_disjoint_aux R hne h1 h2 k₂' w₁₁ w₂₁ hu₂ hw₁₁ hw₂₁
  have hmax₂ : R₂.maxBetaChild k₁' = w₁₂ :=
    maxBetaChild_disjoint_aux R hne.symm h2 h1 k₁' w₂₂ w₁₂ hu₁ hw₂₂ hw₁₂
  have hiso : (rawContractUnl R₁ k₂').Iso (rawContractUnl R₂ k₁') := by
    let f := doubleEquiv R k₂' k₁' hu₂ hu₁
    refine PhiTree.mkRaw_iso_of_equiv R₁.one_le R₂.one_le _ _ (rawContractUnlParent R₁ k₂')
      (rawContractUnlParent_root R₁ k₂') (rawContractUnlParent_reach R₁ k₂')
      (rawContractUnlParent_deg R₁ k₂') (rawContractUnlParent R₂ k₁')
      (rawContractUnlParent_root R₂ k₁') (rawContractUnlParent_reach R₂ k₁')
      (rawContractUnlParent_deg R₂ k₁') f (doubleEquiv_inl R k₂' k₁' hu₂ hu₁) fun v ↦ ?_
    apply doubleLift_injective R k₂ k₁'
    rw [doubleLift_rawContractUnlParent, doubleLift_doubleEquiv, doubleLift_rawContractUnlParent]
    set y₁ := contractLift R₁ k₂' v
    set y₂ := contractLift R₂ k₁' (f v)
    have hx_eq : rawContractUnlLift R k₂ y₂ = rawContractUnlLift R k₁ y₁ :=
      doubleLift_doubleEquiv R k₂' k₁' hu₂ hu₁ v
    set x := rawContractUnlLift R k₁ y₁
    have hx_ne₁ : x ≠ .inr k₁ := rawContractUnlLift_ne R k₁ y₁
    have hx_ne₂ : x ≠ .inr k₂ := fun h ↦ contractLift_ne R₁ k₂' v
      (rawContractUnlLift_injective R k₁ (h.trans hu₂.symm))
    have hL := disjoint_lift_eval R hne.symm h2 h1 k₁' hu₁ w₂₂ w₁₂ hw₁₂ hmax₂ y₂
      (hx_eq ▸ hx_ne₁)
    have hR := disjoint_lift_eval R hne h1 h2 k₂' hu₂ w₁₁ w₂₁ hw₂₁ hmax₁ y₁ hx_ne₂
    rw [hx_eq] at hL
    rw [hL, hR]
    by_cases hx₁ : x = j₁
    · rw [ite_eq_left hx₁, ite_eq_right (hx₁ ▸ hj₁₂), ite_eq_left hx₁]
    · by_cases hx₂ : x = j₂
      · rw [ite_eq_left hx₂, ite_eq_right hx₁, ite_eq_left hx₂]
      · rw [ite_eq_right hx₂, ite_eq_right hx₁, ite_eq_right hx₁, ite_eq_right hx₂]
        by_cases hp₁ : R.parent x = .inr k₁
        · rw [ite_eq_right (fun h ↦ hne (Sum.inr.inj (hp₁.symm.trans h))), ite_eq_left hp₁,
            ite_eq_left hp₁]
        · by_cases hp₂ : R.parent x = .inr k₂
          · rw [ite_eq_left hp₂, ite_eq_right hp₁, ite_eq_left hp₂]
          · rw [ite_eq_right hp₂, ite_eq_right hp₁, ite_eq_right hp₁, ite_eq_right hp₂]
  refine ⟨GregTree.mk (rawContractUnl R₁ k₂'), ?_, ?_⟩
  · exact Relation.ReflTransGen.single ⟨R₁, k₂', rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨R₂, k₁', rfl, GregTree.mk_eq_mk_iff.mpr hiso⟩

theorem isLocallyConfluent_maxBetaStep (n : ℕ) :
    Relation.IsLocallyConfluent (@MaxBetaStep n) := by
  intro G G₁ G₂ h₁ h₂
  obtain ⟨R, k₁, rfl, rfl⟩ := h₁
  obtain ⟨R', k₂', heq, rfl⟩ := h₂
  obtain ⟨e, he⟩ := (RawGregTree.iso_iff R R').mp (GregTree.mk_eq_mk_iff.mp heq)
  let k₂ := (R.isoUnlEquiv e he).symm k₂'
  have hiso : (rawContractUnl R k₂).Iso (rawContractUnl R' k₂') := by
    have hk : R.isoUnlEquiv e he k₂ = k₂' := (R.isoUnlEquiv e he).apply_symm_apply k₂'
    rw [← hk]
    exact rawContractUnl_iso_of_iso e he k₂
  rw [← GregTree.mk_eq_mk_iff.mpr hiso]
  by_cases hkk : k₁ = k₂
  · subst hkk; exact Relation.Joinable.refl _ _
  · by_cases h12 : R.maxBetaChild k₁ = .inr k₂
    · exact rawContractUnl_comm_of_maxBetaChild_eq R hkk h12
    · by_cases h21 : R.maxBetaChild k₂ = .inr k₁
      · exact (rawContractUnl_comm_of_maxBetaChild_eq R (Ne.symm hkk) h21).symm
      · exact rawContractUnl_comm_of_disjoint R hkk h12 h21

theorem isConfluent_maxBetaStep (n : ℕ) : Relation.IsConfluent (@MaxBetaStep n) :=
  Relation.isConfluent_of_isTerminating_of_isLocallyConfluent
    (isTerminating_maxBetaStep n) (isLocallyConfluent_maxBetaStep n)

theorem isNormalForm_maxBetaStep_iff {n : ℕ} (G : GregTree n) :
    Relation.IsNormalForm (@MaxBetaStep n) G ↔ G.unl = 0 := by
  rw [Relation.isNormalForm_iff]
  induction G using GregTree.ind with | h R =>
    rw [GregTree.unl_mk]
    constructor
    · intro h
      by_contra h0
      exact h (GregTree.mk (rawContractUnl R ⟨0, Nat.pos_of_ne_zero h0⟩))
        ⟨R, ⟨0, Nat.pos_of_ne_zero h0⟩, rfl, rfl⟩
    · intro h0 G' hstep
      have h1 := unl_succ_of_maxBetaStep hstep
      rw [GregTree.unl_mk, h0] at h1
      omega

/-- Confluence-backed normal-form map $\psi : \mathrm{GregTree}\, n \to \mathrm{CayleyTree}\, n$
inverting $\varphi$ (`greg.tex:360`). -/
noncomputable def psi {n : ℕ} (G : GregTree n) : CayleyTree n :=
  cayleyTreeEquivGregTreeZero.symm
    ⟨(isTerminating_maxBetaStep n).normalForm G,
      (isNormalForm_maxBetaStep_iff _).mp
        ((isTerminating_maxBetaStep n).hasNormalForm_normalForm G).2⟩

theorem psi_def {n : ℕ} (G : GregTree n) :
    psi G = cayleyTreeEquivGregTreeZero.symm
      ⟨(isTerminating_maxBetaStep n).normalForm G,
        (isNormalForm_maxBetaStep_iff _).mp
          ((isTerminating_maxBetaStep n).hasNormalForm_normalForm G).2⟩ := by rfl

theorem cayleyTreeEquivGregTreeZero_psi {n : ℕ} (G : GregTree n) :
    (cayleyTreeEquivGregTreeZero (psi G)).1 = (isTerminating_maxBetaStep n).normalForm G := by
  rw [psi_def, Equiv.apply_symm_apply]

theorem reflTransGen_maxBetaStep_psi {n : ℕ} (G : GregTree n) :
    Relation.ReflTransGen (@MaxBetaStep n) G (cayleyTreeEquivGregTreeZero (psi G)).1 := by
  rw [cayleyTreeEquivGregTreeZero_psi]
  exact ((isTerminating_maxBetaStep n).hasNormalForm_normalForm G).1

theorem psi_eq_of_reflTransGen {n : ℕ} {G₁ G₂ : GregTree n}
    (h : Relation.ReflTransGen (@MaxBetaStep n) G₁ G₂) : psi G₁ = psi G₂ := by
  apply cayleyTreeEquivGregTreeZero.injective
  apply Subtype.ext
  rw [cayleyTreeEquivGregTreeZero_psi, cayleyTreeEquivGregTreeZero_psi]
  exact ((isTerminating_maxBetaStep n).eqvGen_iff_normalForm_eq
    (isConfluent_maxBetaStep n)).mp (Relation.Joinable.of_reflTransGen_left h).eqvGen

theorem psi_eq_of_maxBetaStep {n : ℕ} {G₁ G₂ : GregTree n} (h : MaxBetaStep G₁ G₂) :
    psi G₁ = psi G₂ :=
  psi_eq_of_reflTransGen (Relation.ReflTransGen.single h)

theorem psi_cayleyTreeEquivGregTreeZero {n : ℕ} (T : CayleyTree n) :
    psi (cayleyTreeEquivGregTreeZero T).1 = T := by
  apply cayleyTreeEquivGregTreeZero.injective
  apply Subtype.ext
  rw [cayleyTreeEquivGregTreeZero_psi]
  have hnf : Relation.IsNormalForm (@MaxBetaStep n) (cayleyTreeEquivGregTreeZero T).1 :=
    (isNormalForm_maxBetaStep_iff _).mpr (cayleyTreeEquivGregTreeZero_apply_unl T)
  exact Relation.normalForm_unique_of_isConfluent (isConfluent_maxBetaStep n)
    ((isTerminating_maxBetaStep n).hasNormalForm_normalForm _)
    ⟨Relation.ReflTransGen.refl, hnf⟩

end ConfluenceAndPsi

end Papers.arxiv_1905_02083

end

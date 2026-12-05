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

public import Papers.arxiv_1905_02083.GregQuotient
import PaperLib.Combinatorics.LabeledTree.RootedForest

/-!
# Greg Insertion Toolkit, Leaf Attachment, and Relabelling

This module develops the vertex-embedding and parent-map toolkit for Section 3 of
`greg.tex`, together with the first two raw vertex-insertion
operations adding label `n + 2` to a raw Greg tree of size `n + 1`: `rawAddLeaf` (attaching `n + 2`
as a leaf child of an existing vertex, covering operations `f_1, f_2, f_3`) and `rawRelabelUnl`
(relabelling an existing unlabelled vertex with `n + 2`, covering operation `f_4`).

## Main declarations

- `castLabSucc`, `lastLab`, `NonRootLab`, `nonRootLabEquivFin`, `card_nonRootLab`,
  `eq_finLast_of_not_lt`
- `embedGregVert`, `onGregVert`, `restrictEmbed`, `gregVert_cases_embed`
- `embedGregVertSucc`, `onGregVertSucc`, `restrictSucc`, `gregVert_cases_embedSucc`
- `finEraseEquiv`, `skipFin`, `exists_iterate_eq_of_rank`, `two_le_preimage_of_injOn`,
  `two_le_preimage_modify`
- `RawGregTree.ofParentMap`, `RawGregTree.ofParentMapEquiv`, `RawGregTree.isoOfParentComm`,
  `subdivide_geodesic_and_leading`, `impp_eq_of_beta_preserve`, `lead_eq_of_isLeading_preserve`
- `rawAddLeaf`, `rawAddLeafEquiv`, `rawAddLeaf_props`
- `rawRelabelUnl`, `relabelIso`, `rawRelabelUnl_two_le_card_children_lastLab`,
  `rawRelabelUnl_props`

## Formalization notes

None for the definitions and theorems formalized in this module.
-/

public section

namespace Papers.arxiv_1905_02083

/-! ### 1. Vertex Embeddings, Parent-Map Toolkit, and Statistic Preservation -/

section Toolkit

/-- Embed `LabVert m` into `LabVert (m + 1)` by preserving the integer label. -/
@[expose] def castLabSucc {m : ℕ} (i : LabVert m) : LabVert (m + 1) :=
  ⟨i.1, i.2.1, Nat.le_succ_of_le i.2.2⟩

@[simp] theorem castLabSucc_val {m : ℕ} (i : LabVert m) : (castLabSucc i).1 = i.1 := by rfl

theorem castLabSucc_injective {m : ℕ} : Function.Injective (@castLabSucc m) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun z : LabVert (m + 1) ↦ z.1) h)

/-- Maximum labelled vertex `m + 1` in `LabVert (m + 1)`. -/
@[expose] def lastLab (m : ℕ) : LabVert (m + 1) := ⟨m + 1, Nat.le_add_left 1 m, le_rfl⟩

@[simp] theorem lastLab_val (m : ℕ) : (lastLab m).1 = m + 1 := by rfl

theorem castLabSucc_ne_lastLab {m : ℕ} (i : LabVert m) : castLabSucc i ≠ lastLab m := fun h ↦ by
  have hv : i.1 = m + 1 := congrArg (fun z : LabVert (m + 1) ↦ z.1) h
  have := i.2.2; omega

@[simp] theorem castLabSucc_rootVert {m : ℕ} (hm : 1 ≤ m) :
    castLabSucc (rootVert hm) = rootVert (Nat.le_add_left 1 m) := by rfl

theorem lastLab_ne_rootVert (n : ℕ) :
    lastLab (n + 1) ≠ rootVert (Nat.le_add_left 1 (n + 1)) := fun h ↦ by
  have : n + 2 = 1 := congrArg (fun z : LabVert (n + 2) ↦ z.1) h; omega

/-- Non-root labelled vertices `{2, ..., m}` in `LabVert m`. -/
abbrev NonRootLab (m : ℕ) : Type := {i : LabVert m // i.1 ≠ 1}

/-- Explicit equivalence between `NonRootLab (n + 1)` and `Fin n`. -/
def nonRootLabEquivFin (n : ℕ) : NonRootLab (n + 1) ≃ Fin n where
  toFun a := ⟨a.1.1 - 2, by have := a.1.2.1; have := a.1.2.2; have := a.2; omega⟩
  invFun k := ⟨⟨k.1 + 2, by omega, by omega⟩, by dsimp; omega⟩
  left_inv a := Subtype.ext (Subtype.ext (by have := a.1.2.1; have := a.2; dsimp; omega))
  right_inv k := Fin.ext (by dsimp; omega)

/-- Cardinality of `NonRootLab (n + 1)` is `n`. -/
theorem card_nonRootLab (n : ℕ) : Fintype.card (NonRootLab (n + 1)) = n :=
  (Fintype.card_congr (nonRootLabEquivFin n)).trans (Fintype.card_fin n)

theorem eq_lastLab_of_gt {n : ℕ} {j : LabVert (n + 2)} (hj : ¬ j.1 ≤ n + 1) :
    j = lastLab (n + 1) :=
  Subtype.ext (by have := j.2.2; rw [lastLab_val]; change j.1 ≤ n + 2 at this; omega)

theorem eq_finLast_of_not_lt {u : ℕ} {k : Fin (u + 1)} (hk : ¬ k.1 < u) : k = Fin.last u :=
  Fin.ext (by have := k.2; rw [Fin.val_last]; change k.1 < u + 1 at this; omega)

/-- Canonical embedding of `GregVert (n + 1) u` into `GregVert (n + 2) u`. -/
def embedGregVert {n u : ℕ} : GregVert (n + 1) u → GregVert (n + 2) u :=
  Sum.map castLabSucc id

theorem embedGregVert_def {n u : ℕ} :
    (@embedGregVert n u) = Sum.map castLabSucc id := by rfl

@[simp] theorem embedGregVert_inl {n u : ℕ} (i : LabVert (n + 1)) :
    (embedGregVert (.inl i) : GregVert (n + 2) u) = .inl (castLabSucc i) := by rfl

@[simp] theorem embedGregVert_inr {n u : ℕ} (k : Fin u) :
    (embedGregVert (.inr k) : GregVert (n + 2) u) = .inr k := by rfl

theorem embedGregVert_injective {n u : ℕ} : Function.Injective (@embedGregVert n u) :=
  Sum.map_injective.mpr ⟨castLabSucc_injective, Function.injective_id⟩

theorem embedGregVert_ne_lastLab {n u : ℕ} :
    ∀ v : GregVert (n + 1) u, embedGregVert v ≠ .inl (lastLab (n + 1))
  | .inl i, h => castLabSucc_ne_lastLab i (Sum.inl.inj h)
  | .inr _, h => nomatch h

/-- Case-split extension of a function on `GregVert (n + 1) u` to `GregVert (n + 2) u`. -/
def onGregVert {n u : ℕ} {α : Type*} (f : GregVert (n + 1) u → α) (a : α) :
    GregVert (n + 2) u → α
  | .inl j => if hj : j.1 ≤ n + 1 then f (.inl ⟨j.1, j.2.1, hj⟩) else a
  | .inr k => f (.inr k)

@[simp] theorem onGregVert_embed {n u : ℕ} {α : Type*} (f : GregVert (n + 1) u → α) (a : α)
    (v : GregVert (n + 1) u) : onGregVert f a (embedGregVert v) = f v := by
  rcases v with i | k <;> [simp [onGregVert, embedGregVert, i.2.2]; rfl]

@[simp] theorem onGregVert_lastLab {n u : ℕ} {α : Type*} (f : GregVert (n + 1) u → α) (a : α) :
    onGregVert f a (.inl (lastLab (n + 1))) = a := by simp [onGregVert, lastLab_val]

/-- Partial retraction from `GregVert (n + 2) u` onto `GregVert (n + 1) u`. -/
def restrictEmbed {n u : ℕ} : GregVert (n + 2) u → GregVert (n + 1) u :=
  onGregVert id (.inl (rootVert (Nat.le_add_left 1 n)))

@[simp] theorem restrictEmbed_embedGregVert {n u : ℕ} (v : GregVert (n + 1) u) :
    restrictEmbed (embedGregVert v) = v := onGregVert_embed id _ v

theorem embedGregVert_restrictEmbed {n u : ℕ} {x : GregVert (n + 2) u}
    (hx : x ≠ .inl (lastLab (n + 1))) : embedGregVert (restrictEmbed x) = x := by
  rcases x with j | k
  · by_cases hj : j.1 ≤ n + 1
    · simp [restrictEmbed, onGregVert, embedGregVert, hj]; rfl
    · exact absurd (congrArg Sum.inl (eq_lastLab_of_gt hj)) hx
  · rfl

/-- Case-split principle on `GregVert (n + 2) u` into embedded vertices and `lastLab (n + 1)`. -/
@[elab_as_elim] theorem gregVert_cases_embed {n u : ℕ} {P : GregVert (n + 2) u → Prop}
    (h_emb : ∀ v : GregVert (n + 1) u, P (embedGregVert v))
    (h_last : P (.inl (lastLab (n + 1)))) (x : GregVert (n + 2) u) : P x :=
  if hx : x = .inl (lastLab (n + 1)) then hx ▸ h_last
  else embedGregVert_restrictEmbed hx ▸ h_emb (restrictEmbed x)

/-- Canonical embedding of `GregVert (n + 1) u` into `GregVert (n + 2) (u + 1)`. -/
def embedGregVertSucc {n u : ℕ} : GregVert (n + 1) u → GregVert (n + 2) (u + 1) :=
  Sum.map castLabSucc Fin.castSucc

theorem embedGregVertSucc_def {n u : ℕ} :
    (@embedGregVertSucc n u) = Sum.map castLabSucc Fin.castSucc := by rfl

@[simp] theorem embedGregVertSucc_inl {n u : ℕ} (i : LabVert (n + 1)) :
    (embedGregVertSucc (.inl i) : GregVert (n + 2) (u + 1)) = .inl (castLabSucc i) := by rfl

@[simp] theorem embedGregVertSucc_inr {n u : ℕ} (k : Fin u) :
    (embedGregVertSucc (.inr k) : GregVert (n + 2) (u + 1)) = .inr k.castSucc := by rfl

theorem embedGregVertSucc_injective {n u : ℕ} :
    Function.Injective (@embedGregVertSucc n u) :=
  Sum.map_injective.mpr ⟨castLabSucc_injective, Fin.castSucc_injective u⟩

theorem embedGregVertSucc_ne_lastLab {n u : ℕ} :
    ∀ v : GregVert (n + 1) u, embedGregVertSucc v ≠ .inl (lastLab (n + 1))
  | .inl i, h => castLabSucc_ne_lastLab i (Sum.inl.inj h)
  | .inr _, h => nomatch h

theorem embedGregVertSucc_ne_inr_last {n u : ℕ} :
    ∀ v : GregVert (n + 1) u, embedGregVertSucc v ≠ .inr (Fin.last u)
  | .inl _, h => nomatch h
  | .inr k, h => Fin.castSucc_ne_last k (Sum.inr.inj h)

/-- Case-split extension from `GregVert (n + 1) u` to `GregVert (n + 2) (u + 1)`. -/
def onGregVertSucc {n u : ℕ} {α : Type*} (f : GregVert (n + 1) u → α)
    (a_mid a_last : α) : GregVert (n + 2) (u + 1) → α
  | .inl j => if hj : j.1 ≤ n + 1 then f (.inl ⟨j.1, j.2.1, hj⟩) else a_last
  | .inr k => if hk : k.1 < u then f (.inr ⟨k.1, hk⟩) else a_mid

@[simp] theorem onGregVertSucc_embed {n u : ℕ} {α : Type*} (f : GregVert (n + 1) u → α)
    (a_mid a_last : α) (v : GregVert (n + 1) u) :
    onGregVertSucc f a_mid a_last (embedGregVertSucc v) = f v := by
  rcases v with i | k
  · simp [onGregVertSucc, embedGregVertSucc, i.2.2]
  · simp [onGregVertSucc, embedGregVertSucc, k.2]

@[simp] theorem onGregVertSucc_mid {n u : ℕ} {α : Type*} (f : GregVert (n + 1) u → α)
    (a_mid a_last : α) : onGregVertSucc f a_mid a_last (.inr (Fin.last u)) = a_mid := by
  simp [onGregVertSucc]

@[simp] theorem onGregVertSucc_last {n u : ℕ} {α : Type*} (f : GregVert (n + 1) u → α)
    (a_mid a_last : α) : onGregVertSucc f a_mid a_last (.inl (lastLab (n + 1))) = a_last := by
  simp [onGregVertSucc, lastLab_val]

/-- Partial retraction from `GregVert (n + 2) (u + 1)` onto `GregVert (n + 1) u`. -/
def restrictSucc {n u : ℕ} : GregVert (n + 2) (u + 1) → GregVert (n + 1) u :=
  onGregVertSucc id (.inl (rootVert (Nat.le_add_left 1 n)))
    (.inl (rootVert (Nat.le_add_left 1 n)))

theorem embedGregVertSucc_restrictSucc {n u : ℕ} {x : GregVert (n + 2) (u + 1)}
    (hl : x ≠ .inl (lastLab (n + 1))) (hm : x ≠ .inr (Fin.last u)) :
    embedGregVertSucc (restrictSucc x) = x := by
  rcases x with j | k
  · by_cases hj : j.1 ≤ n + 1
    · simp [restrictSucc, onGregVertSucc, embedGregVertSucc, hj]; rfl
    · exact absurd (congrArg Sum.inl (eq_lastLab_of_gt hj)) hl
  · by_cases hk : k.1 < u
    · simp [restrictSucc, onGregVertSucc, embedGregVertSucc, hk]
    · exact absurd (congrArg Sum.inr (eq_finLast_of_not_lt hk)) hm

/-- Case-split principle on `GregVert (n + 2) (u + 1)` into embedded vertices, the new unlabelled
vertex `Fin.last u`, and `lastLab (n + 1)`. -/
@[elab_as_elim] theorem gregVert_cases_embedSucc {n u : ℕ}
    {P : GregVert (n + 2) (u + 1) → Prop}
    (h_emb : ∀ v : GregVert (n + 1) u, P (embedGregVertSucc v))
    (h_mid : P (.inr (Fin.last u))) (h_last : P (.inl (lastLab (n + 1))))
    (x : GregVert (n + 2) (u + 1)) : P x :=
  if hl : x = .inl (lastLab (n + 1)) then hl ▸ h_last
  else if hm : x = .inr (Fin.last u) then hm ▸ h_mid
  else embedGregVertSucc_restrictSucc hl hm ▸ h_emb (restrictSucc x)

/-- Bijection between `Fin ((u - 1) + 1)` and `Fin u` sending `Fin.last (u - 1)` to `k`. -/
def finEraseEquiv {u : ℕ} (k : Fin u) : Fin ((u - 1) + 1) ≃ Fin u :=
  (Fin.castOrderIso (by have := k.2; omega : (u - 1) + 1 = u)).toEquiv.trans
    (Equiv.swap k (Fin.cast (by have := k.2; omega) (Fin.last (u - 1))))

/-- Embedding of `Fin (u - 1)` into `Fin u` skipping `k`. -/
def skipFin {u : ℕ} (k : Fin u) (j : Fin (u - 1)) : Fin u := finEraseEquiv k j.castSucc

theorem finEraseEquiv_castSucc {u : ℕ} (k : Fin u) (j : Fin (u - 1)) :
    finEraseEquiv k j.castSucc = skipFin k j := by rfl

@[simp] theorem finEraseEquiv_last {u : ℕ} (k : Fin u) :
    finEraseEquiv k (Fin.last (u - 1)) = k := by simp [finEraseEquiv, Equiv.swap_apply_right]

theorem skipFin_ne {u : ℕ} (k : Fin u) (j : Fin (u - 1)) : skipFin k j ≠ k := fun h ↦
  Fin.castSucc_ne_last j ((finEraseEquiv k).injective (h.trans (finEraseEquiv_last k).symm))

theorem exists_iterate_eq_of_rank {V : Type*} {r : V} {p : V → V}
    (rk : V → ℕ) (hrk : ∀ v, v ≠ r → rk (p v) < rk v) (v : V) : ∃ t : ℕ, p^[t] v = r := by
  suffices ∀ m : ℕ, ∀ x : V, rk x ≤ m → ∃ t : ℕ, p^[t] x = r from this (rk v) v le_rfl
  intro m; induction m with
  | zero => intro x _; by_cases hxr : x = r; exacts [⟨0, hxr⟩, absurd (hrk x hxr) (by omega)]
  | succ m ih =>
    intro x _; by_cases hxr : x = r; · exact ⟨0, hxr⟩
    obtain ⟨t, ht⟩ := ih (p x) (by have := hrk x hxr; omega)
    exact ⟨t + 1, by rw [Function.iterate_succ_apply, ht]⟩

theorem two_le_preimage_of_injOn {α β : Type*} [Finite β] {s : Finset α}
    (hs : 2 ≤ s.card) {f : α → β} (hf : Set.InjOn f s) {T : Set β}
    (hsub : ∀ a ∈ s, f a ∈ T) : 2 ≤ T.ncard := by
  classical
  refine (hs.trans ?_).trans (Set.ncard_le_ncard (Set.image_subset_iff.mpr hsub) (Set.toFinite _))
  rw [← Finset.card_image_of_injOn hf, ← Set.ncard_coe_finset, Finset.coe_image]

theorem two_le_preimage_modify {α β : Type*} [Finite β] {s : Finset α}
    (hs : 2 ≤ s.card) (emb : α → β) (hinj : Function.Injective emb) (w₀ : α) (mid : β)
    (hne : ∀ u, emb u ≠ mid) {T : Set β} (hmid : w₀ ∈ s → mid ∈ T)
    (hemb : ∀ u ∈ s, u ≠ w₀ → emb u ∈ T) : 2 ≤ T.ncard := by
  classical
  refine two_le_preimage_of_injOn hs (f := fun u ↦ if u = w₀ then mid else emb u) ?_ ?_
  · intro u₁ _ u₂ _ h; dsimp only at h; split_ifs at h with h1 h2 h2
    exacts [h1.trans h2.symm, absurd h.symm (hne u₂), absurd h (hne u₁), hinj h]
  · intro u hu; split_ifs with h; exacts [hmid (h ▸ hu), hemb u hu h]

namespace RawGregTree

private theorem parent_eq_rootParent {m : ℕ} (T : RawGregTree m) (v : GregVert m T.unl) :
    T.parent v = T.isTree.rootParent T.root v := by
  symm; rw [T.isTree.rootParent_eq_iff]; by_cases hv : v = T.root
  · subst hv; exact Or.inl ⟨rfl, T.parent_root⟩
  · refine Or.inr ⟨hv, (T.isTree.isChild_treeParent hv).adj.symm, ?_⟩
    have hlen := (T.isTree.isChild_treeParent hv).vertexLength_eq
    rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def,
      T.graph.dist_comm (u := T.root) (v := v), T.graph.dist_comm (u := T.root)] at hlen
    rw [T.parent_def]; omega

/-- Adjacency in `T.graph` characterized via `T.parent`. -/
theorem adj_iff_parent {m : ℕ} (T : RawGregTree m) (u v : GregVert m T.unl) :
    T.graph.Adj u v ↔ u ≠ v ∧ (T.parent u = v ∨ T.parent v = u) := by
  rw [T.isTree.adj_iff_rootParent T.root u v, ← T.parent_eq_rootParent, ← T.parent_eq_rootParent]

/-- Membership in `T.children v` characterized via `T.parent`. -/
theorem mem_children_iff_parent {m : ℕ} (T : RawGregTree m) {v w : GregVert m T.unl} :
    w ∈ T.children v ↔ w ≠ T.root ∧ T.parent w = v := by
  rw [T.mem_children_iff, T.parent_def]
  exact ⟨fun h ↦ ⟨h.ne_root, T.isTree.isAncestor_treeParent_of_isChild h⟩,
    by rintro ⟨hw, rfl⟩; exact T.isTree.isChild_treeParent hw⟩

/-- Every non-root vertex has `T.parent v ≠ v`. -/
theorem parent_ne_self_of_ne_root {m : ℕ} (T : RawGregTree m) {v : GregVert m T.unl}
    (hv : v ≠ T.root) : T.parent v ≠ v :=
  T.graph.ne_of_adj (T.isTree.isChild_treeParent hv).adj

/-- Degree of any non-root vertex equals `1 + (T.children v).card`. -/
theorem ncard_neighborSet_eq_one_add_card_children {m : ℕ} (T : RawGregTree m)
    {v : GregVert m T.unl} (hv : v ≠ T.root) :
    (T.graph.neighborSet v).ncard = 1 + (T.children v).card := by
  classical
  have hset : T.graph.neighborSet v = ↑(insert (T.parent v) (T.children v)) := by
    ext u; rw [SimpleGraph.mem_neighborSet, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
      T.mem_children_iff_parent, T.adj_iff_parent]
    exact ⟨by rintro ⟨_, rfl | hp⟩; exacts [Or.inl rfl, Or.inr ⟨fun hur ↦
        hv (by subst hur; rw [T.parent_root] at hp; exact hp.symm), hp⟩],
      by rintro (rfl | ⟨_, hp⟩); exacts [⟨(T.parent_ne_self_of_ne_root hv).symm, Or.inl rfl⟩,
        ⟨fun hvu ↦ T.parent_ne_self_of_ne_root hv (hvu ▸ hp), Or.inr hp⟩]⟩
  have hnotMem : T.parent v ∉ T.children v := fun hc ↦ by
    have h1 := (T.mem_children_iff.mp hc).vertexLength_eq
    have h2 := (T.isTree.isChild_treeParent hv).vertexLength_eq; rw [← T.parent_def] at h2; omega
  rw [hset, Set.ncard_coe_finset, Finset.card_insert_of_notMem hnotMem, add_comm]

private theorem ofParentMap_deg_ge_three {m : ℕ} (hm : 1 ≤ m) (u : ℕ)
    (p : GregVert m u → GregVert m u)
    (hp_iter : ∀ v : GregVert m u, ∃ t : ℕ, p^[t] v = .inl (rootVert hm))
    (hdeg : ∀ k : Fin u, 2 ≤ {w : GregVert m u | w ≠ .inl (rootVert hm) ∧ p w = .inr k}.ncard)
    (k : Fin u) : 3 ≤ ((SimpleGraph.graphOfParentMap p).neighborSet (.inr k)).ncard := by
  let r : GregVert m u := .inl (rootVert hm); let S := {w | w ≠ r ∧ p w = .inr k}
  have hk_ne : (.inr k : GregVert m u) ≠ r := Sum.inr_ne_inl
  have hpk_ne : p (.inr k) ≠ .inr k := fun hfix ↦ by
    obtain ⟨t, ht⟩ := hp_iter (.inr k)
    have hc : ∀ s, p^[s] (.inr k) = .inr k := fun s ↦ by
      induction s with
      | zero => rfl
      | succ s ih => rw [Function.iterate_succ_apply', ih, hfix]
    exact hk_ne ((hc t).symm.trans ht)
  have hpk_not : p (.inr k) ∉ S := fun ⟨hr, hp2⟩ ↦ by
    obtain ⟨t, ht⟩ := hp_iter (.inr k)
    have h2 : ∀ s, p^[s] (.inr k) = .inr k ∨ p^[s] (.inr k) = p (.inr k) := fun s ↦ by
      induction s with
      | zero => exact Or.inl rfl
      | succ s ih =>
        rw [Function.iterate_succ_apply']
        exact ih.elim (fun h ↦ Or.inr (congrArg p h)) fun h ↦ Or.inl ((congrArg p h).trans hp2)
    exact (h2 t).elim (fun h ↦ hk_ne (h.symm.trans ht)) (fun h ↦ hr (h.symm.trans ht))
  have hsub : insert (p (.inr k)) S ⊆ (SimpleGraph.graphOfParentMap p).neighborSet (.inr k) := by
    rintro w (rfl | ⟨-, hpw⟩)
    exacts [⟨hpk_ne.symm, Or.inl rfl⟩, ⟨fun h ↦ hpk_ne (h ▸ hpw), Or.inr hpw⟩]
  refine le_trans ?_ (Set.ncard_le_ncard hsub (Set.toFinite _))
  rw [Set.ncard_insert_of_notMem hpk_not (Set.toFinite S)]
  have := hdeg k; dsimp only [S, r] at *; omega

/-- Construct a `RawGregTree m` from a parent map fixing the root `1` whose iterates reach `1` and
where every unlabelled vertex has at least `2` preimages. -/
noncomputable def ofParentMap {m : ℕ} (hm : 1 ≤ m) (u : ℕ)
    (p : GregVert m u → GregVert m u) (hp_root : p (.inl (rootVert hm)) = .inl (rootVert hm))
    (hp_iter : ∀ v : GregVert m u, ∃ t : ℕ, p^[t] v = .inl (rootVert hm))
    (hdeg : ∀ k : Fin u, 2 ≤ {w : GregVert m u | w ≠ .inl (rootVert hm) ∧ p w = .inr k}.ncard) :
    RawGregTree m :=
  let htr := SimpleGraph.isTree_graphOfParentMap hp_root hp_iter
  let hd := ofParentMap_deg_ge_three hm u p hp_iter hdeg
  ⟨u, gregTree_unlabelled_le htr hd, SimpleGraph.graphOfParentMap p, htr, hd⟩

@[simp] theorem ofParentMap_unl {m : ℕ} (hm : 1 ≤ m) (u : ℕ)
    (p : GregVert m u → GregVert m u) (hp_root) (hp_iter) (hdeg) :
    (ofParentMap hm u p hp_root hp_iter hdeg).unl = u := by rfl

/-- Canonical identification between `Fin u` and `Fin (ofParentMap ...).unl`. -/
def ofParentMapUnlEquiv {m : ℕ} (hm : 1 ≤ m) (u : ℕ)
    (p : GregVert m u → GregVert m u) (hp_root) (hp_iter) (hdeg) :
    Fin u ≃ Fin (ofParentMap hm u p hp_root hp_iter hdeg).unl :=
  Equiv.refl _

/-- Canonical vertex-type equivalence for `RawGregTree.ofParentMap`. -/
def ofParentMapEquiv {m : ℕ} (hm : 1 ≤ m) (u : ℕ)
    (p : GregVert m u → GregVert m u) (hp_root) (hp_iter) (hdeg) :
    GregVert m u ≃ GregVert m (ofParentMap hm u p hp_root hp_iter hdeg).unl :=
  Equiv.sumCongr (Equiv.refl _) (ofParentMapUnlEquiv hm u p hp_root hp_iter hdeg)

@[simp] theorem ofParentMapEquiv_inl {m : ℕ} (hm : 1 ≤ m) (u : ℕ)
    (p : GregVert m u → GregVert m u) (hp_root) (hp_iter) (hdeg) (i : LabVert m) :
    ofParentMapEquiv hm u p hp_root hp_iter hdeg (.inl i) = .inl i := by rfl

@[simp] theorem ofParentMapEquiv_inr {m : ℕ} (hm : 1 ≤ m) (u : ℕ)
    (p : GregVert m u → GregVert m u) (hp_root) (hp_iter) (hdeg) (k : Fin u) :
    ofParentMapEquiv hm u p hp_root hp_iter hdeg (.inr k) =
      .inr (ofParentMapUnlEquiv hm u p hp_root hp_iter hdeg k) := by rfl

private theorem ofParentMap_parent {m : ℕ} {hm : 1 ≤ m} {u : ℕ}
    {p : GregVert m u → GregVert m u} {hp_root hp_iter hdeg} (v : GregVert m u) :
    (ofParentMap hm u p hp_root hp_iter hdeg).parent v = p v := by
  rw [(ofParentMap hm u p hp_root hp_iter hdeg).parent_eq_rootParent v]
  have hval := congrArg Subtype.val ((SimpleGraph.rootedTreeEquivParentMap (.inl (rootVert hm) :
    GregVert m u)).apply_symm_apply ⟨p, hp_root, hp_iter⟩)
  rw [SimpleGraph.rootedTreeEquivParentMap_apply] at hval; exact congrFun hval v

theorem ofParentMap_parent_equiv {m : ℕ} (hm : 1 ≤ m) (u : ℕ)
    (p : GregVert m u → GregVert m u) (hp_root) (hp_iter) (hdeg) (v : GregVert m u) :
    (ofParentMap hm u p hp_root hp_iter hdeg).parent
        (ofParentMapEquiv hm u p hp_root hp_iter hdeg v) =
      ofParentMapEquiv hm u p hp_root hp_iter hdeg (p v) := by
  have heq : ∀ x : GregVert m u,
      ofParentMapEquiv hm u p hp_root hp_iter hdeg x = x := by rintro (_ | _) <;> rfl
  rw [heq v, heq (p v)]; exact ofParentMap_parent v

theorem ofParentMap_root_eq {m : ℕ} (hm : 1 ≤ m) (u : ℕ)
    (p : GregVert m u → GregVert m u) (hp_root) (hp_iter) (hdeg) :
    (ofParentMap hm u p hp_root hp_iter hdeg).root =
      ofParentMapEquiv hm u p hp_root hp_iter hdeg (.inl (rootVert hm)) := by
  rw [(ofParentMap hm u p hp_root hp_iter hdeg).root_eq_inl, ofParentMapEquiv_inl]

/-- Construct a graph isomorphism between two `RawGregTree m` values from a vertex equivalence
commuting with `parent`. -/
def isoOfParentComm {m : ℕ} {T₁ T₂ : RawGregTree m}
    (f : GregVert m T₁.unl ≃ GregVert m T₂.unl)
    (hf_parent : ∀ v : GregVert m T₁.unl, T₂.parent (f v) = f (T₁.parent v)) :
    T₁.graph ≃g T₂.graph where
  toEquiv := f
  map_rel_iff' {u v} := by
    rw [T₂.adj_iff_parent, T₁.adj_iff_parent, f.injective.ne_iff, hf_parent u, hf_parent v,
      f.injective.eq_iff, f.injective.eq_iff]

@[simp] theorem isoOfParentComm_apply {m : ℕ} {T₁ T₂ : RawGregTree m}
    (f : GregVert m T₁.unl ≃ GregVert m T₂.unl)
    (hf_parent : ∀ v : GregVert m T₁.unl, T₂.parent (f v) = f (T₁.parent v))
    (v : GregVert m T₁.unl) :
    isoOfParentComm f hf_parent v = f v := by rfl

@[simp] theorem isoOfParentComm_symm_apply {m : ℕ} {T₁ T₂ : RawGregTree m}
    (f : GregVert m T₁.unl ≃ GregVert m T₂.unl)
    (hf_parent : ∀ v : GregVert m T₁.unl, T₂.parent (f v) = f (T₁.parent v))
    (v : GregVert m T₂.unl) :
    (isoOfParentComm f hf_parent).symm v = f.symm v := by rfl

theorem support_uniquePath_append_parent {m : ℕ} (T : RawGregTree m)
    {x : GregVert m T.unl} (hx : x ≠ T.root) :
    (T.isTree.uniquePath T.root x).support =
      (T.isTree.uniquePath T.root (T.parent x)).support ++ [x] := by
  have hc := T.isTree.isChild_treeParent hx
  rw [T.parent_def, T.isTree.isAcyclic.path_concat
    (T.isTree.uniquePath_isPath T.root (T.isTree.treeParent T.root x))
    (T.isTree.uniquePath_isPath T.root x) hc.adj hc.isAncestor, SimpleGraph.Walk.support_concat]

theorem dist_root_parent_add_one {m : ℕ} (T : RawGregTree m) {v : GregVert m T.unl}
    (hv : v ≠ T.root) : T.graph.dist T.root (T.parent v) + 1 = T.graph.dist T.root v := by
  have hlen := (T.isTree.isChild_treeParent hv).vertexLength_eq
  rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def, ← T.parent_def] at hlen; omega

private theorem reverse_support_eq_cons {m : ℕ} (T : RawGregTree m) (x : GregVert m T.unl) :
    ∃ xs, (T.isTree.uniquePath T.root x).support.reverse = x :: xs := by
  have hne := SimpleGraph.Walk.support_ne_nil (T.isTree.uniquePath T.root x)
  have hh := List.head_reverse (List.reverse_ne_nil_iff.mpr hne)
  rw [SimpleGraph.Walk.getLast_support] at hh
  cases hrev : (T.isTree.uniquePath T.root x).support.reverse with
  | nil => exact absurd hrev (List.reverse_ne_nil_iff.mpr hne)
  | cons y ys => exact ⟨ys, by simpa [hrev] using hh⟩

theorem not_isLeading_of_parent_inr {m : ℕ} {T : RawGregTree m} {j : LabVert m}
    {k : Fin T.unl} (hp : T.parent (.inl j) = .inr k) (hbeta : T.beta (.inr k) < j.1) :
    ¬ T.isLeading j := fun hlead ↦ by
  have hj_ne : (.inl j : GregVert m T.unl) ≠ T.root := fun h ↦
    T.root_ne_inr k ((T.parent_root.symm.trans (congrArg T.parent h.symm)).trans hp)
  have hsupp := T.support_uniquePath_append_parent hj_ne; rw [hp] at hsupp
  obtain ⟨xs, hrev⟩ := T.reverse_support_eq_cons (.inr k)
  have hk_gap : (.inr k : GregVert m T.unl) ∈ T.gap j := by
    rw [T.gap_def, hsupp, List.reverse_append, hrev]; simp [List.takeWhile_cons]
  have := T.beta_eq_of_mem_gap_of_isLeading hlead hk_gap; omega

theorem beta_eq_self_of_children_empty {m : ℕ} {T : RawGregTree m} {j : LabVert m}
    (hleaf : T.children (.inl j) = ∅) : T.beta (.inl j) = j.1 := by
  rw [T.beta_eq_iff]; refine ⟨⟨j, T.self_mem_descendants (.inl j), rfl⟩, fun i hi ↦ ?_⟩
  by_contra hlt
  have hine : (.inl i : GregVert m T.unl) ≠ .inl j := fun h ↦ by
    have := congrArg (fun z : LabVert m ↦ z.1) (Sum.inl.inj h); omega
  obtain ⟨w, ⟨hw_ch, -⟩, -⟩ :=
    T.isTree.mem_sector_ne_iff_existsUnique_child.mp ⟨T.mem_descendants_iff.mp hi, hine⟩
  exact Finset.notMem_empty w (hleaf ▸ T.mem_children_iff.mpr hw_ch)

theorem isLeading_of_parent_inl_lt_of_leaf {m : ℕ} {T : RawGregTree m} {j p : LabVert m}
    (hp : T.parent (.inl j) = .inl p) (hlt : p.1 < j.1) (hleaf : T.children (.inl j) = ∅) :
    T.isLeading j := by
  have hj_ne : (.inl j : GregVert m T.unl) ≠ T.root := fun h ↦ by
    rw [h, T.parent_root, T.root_eq_inl] at hp
    have hp1 : p.1 = 1 := congrArg (fun z : LabVert m ↦ z.1) (Sum.inl.inj hp.symm)
    have hj1 : j.1 = 1 := congrArg (fun z : LabVert m ↦ z.1) (Sum.inl.inj (h.trans T.root_eq_inl))
    omega
  have hsupp := T.support_uniquePath_append_parent hj_ne; rw [hp] at hsupp
  obtain ⟨xs, hrev⟩ := T.reverse_support_eq_cons (.inl p)
  have hgap : T.gap j = [.inl j] := by
    rw [T.gap_def, hsupp, List.reverse_append, hrev]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      List.takeWhile_cons, Sum.elim_inl, le_refl, decide_true, ↓reduceIte,
      decide_eq_false (not_le.mpr hlt), Bool.false_eq_true]
  rw [T.isLeading_iff, show T.gapHead j = .inl j by simp [T.gapHead_def, hgap],
    T.beta_eq_self_of_children_empty hleaf]

end RawGregTree

theorem beta_eq_of_descendants_iff {n : ℕ} {R : RawGregTree (n + 1)}
    {R' : RawGregTree (n + 2)} {u : GregVert (n + 1) R.unl} {u' : GregVert (n + 2) R'.unl}
    (hdesc : ∀ i : LabVert (n + 1),
      .inl (castLabSucc i) ∈ R'.descendants u' ↔ .inl i ∈ R.descendants u) :
    R'.beta u' = R.beta u := by
  rw [R'.beta_eq_iff]
  refine ⟨⟨castLabSucc (R.betaVert u),
      (hdesc (R.betaVert u)).mpr (R.inl_betaVert_mem_descendants u), R.beta_def u⟩, fun j hj ↦ ?_⟩
  by_cases hj_le : j.1 ≤ n + 1
  · exact R.beta_le_of_mem_descendants ((hdesc ⟨j.1, j.2.1, hj_le⟩).mp
      ((congrArg Sum.inl (Subtype.ext rfl) : (.inl (castLabSucc ⟨j.1, j.2.1, hj_le⟩) :
        GregVert (n + 2) R'.unl) = .inl j).symm ▸ hj))
  · have : R.beta u ≤ n + 1 := (R.betaVert u).2.2; omega

private theorem card_filter_labVert_succ {m : ℕ} (P : LabVert m → Prop)
    (P' : LabVert (m + 1) → Prop) [DecidablePred P] [DecidablePred P']
    (hiff : ∀ i : LabVert m, P' (castLabSucc i) ↔ P i) :
    (Finset.univ.filter P').card =
      (Finset.univ.filter P).card + if P' (lastLab m) then 1 else 0 := by
  have huniv : (Finset.univ : Finset (LabVert (m + 1))) =
      insert (lastLab m) (Finset.univ.image (@castLabSucc m)) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    exact if hj : j.1 ≤ m then Or.inr ⟨⟨j.1, j.2.1, hj⟩, Subtype.ext rfl⟩
      else Or.inl (Subtype.ext (by have := j.2.2; rw [lastLab_val]; omega))
  have himg : (Finset.univ.image (@castLabSucc m)).filter P' =
      (Finset.univ.filter P).image (@castLabSucc m) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨⟨i, rfl⟩, hj⟩; exact ⟨i, (hiff i).mp hj, rfl⟩,
      by rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, (hiff i).mpr hi⟩⟩
  have hnot : lastLab m ∉ (Finset.univ.filter P).image (@castLabSucc m) := fun h ↦ by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h; exact castLabSucc_ne_lastLab i hi
  rw [huniv, Finset.filter_insert]; split_ifs
  · rw [himg, Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ castLabSucc_injective, add_comm]
  · rw [himg, Finset.card_image_of_injective _ castLabSucc_injective, add_zero]

theorem impp_eq_of_beta_preserve {n : ℕ} {R : RawGregTree (n + 1)}
    {R' : RawGregTree (n + 2)}
    (hbeta : ∀ i : LabVert (n + 1), R'.beta (.inl (castLabSucc i)) = R.beta (.inl i))
    {b : ℕ} (hb1 : R'.isImproperParent (.inl (lastLab (n + 1))) → b = 1)
    (hb0 : ¬ R'.isImproperParent (.inl (lastLab (n + 1))) → b = 0) :
    R'.impp = R.impp + b := by
  classical
  rw [R'.impp_eq_ncard_labVert, R.impp_eq_ncard_labVert,
    Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  simp only [Set.toFinset_ofPred]
  rw [card_filter_labVert_succ (fun i ↦ R.isImproperParent (.inl i))
    (fun j ↦ R'.isImproperParent (.inl j)) fun i ↦ ?_]
  · split_ifs with h <;> [rw [hb1 h]; rw [hb0 h]]
  · rw [R'.isImproperParent_iff, R.isImproperParent_iff, hbeta i]
    exact ⟨fun ⟨j, hj, hne⟩ ↦ ⟨i, rfl,
        (congrArg (fun z : LabVert (n + 2) ↦ z.1) (Sum.inl.inj hj.symm) : j.1 = i.1) ▸ hne⟩,
      fun ⟨j, hj, hne⟩ ↦ ⟨castLabSucc i, rfl, (Sum.inl.inj hj.symm : j = i) ▸ hne⟩⟩

theorem lead_eq_of_isLeading_preserve {n : ℕ} {R : RawGregTree (n + 1)}
    {R' : RawGregTree (n + 2)}
    (hlead : ∀ i : LabVert (n + 1), R'.isLeading (castLabSucc i) ↔ R.isLeading i)
    {b : ℕ} (hb1 : R'.isLeading (lastLab (n + 1)) → b = 1)
    (hb0 : ¬ R'.isLeading (lastLab (n + 1)) → b = 0) : R'.lead = R.lead + b := by
  classical
  rw [R'.lead_eq_ncard, R.lead_eq_ncard, Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  simp only [Set.toFinset_ofPred]
  rw [card_filter_labVert_succ R.isLeading R'.isLeading hlead]
  split_ifs with h <;> [rw [hb1 h]; rw [hb0 h]]

theorem not_impp_last_of_leaf {n : ℕ} {R' : RawGregTree (n + 2)}
    (hleaf : R'.children (.inl (lastLab (n + 1))) = ∅) :
    ¬ R'.isImproperParent (.inl (lastLab (n + 1))) := by
  rw [R'.isImproperParent_iff]; rintro ⟨j, hj, hne⟩; cases Sum.inl.inj hj
  exact hne (R'.beta_eq_self_of_children_empty hleaf)

theorem improper_last_props {n : ℕ} {R : RawGregTree (n + 1)} {R' : RawGregTree (n + 2)}
    (hbeta : ∀ i : LabVert (n + 1), R'.beta (.inl (castLabSucc i)) = R.beta (.inl i))
    (hlead : ∀ i : LabVert (n + 1), R'.isLeading (castLabSucc i) ↔ R.isLeading i)
    (himp : R'.isImproperParent (.inl (lastLab (n + 1)))) :
    R'.impp = R.impp + 1 ∧ R'.lead = R.lead :=
  have hnot := fun h ↦ R'.not_isImproperParent_of_isLeading h himp
  ⟨impp_eq_of_beta_preserve hbeta (fun _ ↦ rfl) (fun h ↦ absurd himp h),
    (lead_eq_of_isLeading_preserve hlead (fun h ↦ absurd h hnot) (fun _ ↦ rfl)).trans
      (Nat.add_zero _)⟩

private theorem takeWhile_map_eq {α β : Type*} (f : α → β) (p₁ : α → Bool) (p₂ : β → Bool)
    (hp : ∀ x, p₂ (f x) = p₁ x) : ∀ l : List α, (l.map f).takeWhile p₂ = (l.takeWhile p₁).map f
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.takeWhile_cons, hp a]
    cases p₁ a <;> simp [takeWhile_map_eq f p₁ p₂ hp l]

/-- Predicate on `GregVert m u` testing whether a labelled vertex has label at least `i.1`,
returning `true` on unlabelled vertices. -/
def gapPred (m u : ℕ) (i : LabVert m) : GregVert m u → Bool :=
  Sum.elim (fun j : LabVert m ↦ decide (i.1 ≤ j.1)) (fun _ ↦ true)

@[simp] theorem gapPred_inl (m u : ℕ) (i j : LabVert m) :
    gapPred m u i (.inl j) = decide (i.1 ≤ j.1) := by rfl

@[simp] theorem gapPred_inr (m u : ℕ) (i : LabVert m) (k : Fin u) :
    gapPred m u i (.inr k) = true := by rfl

private theorem gapHead_eq_getLast?_takeWhile {m : ℕ} (R : RawGregTree m) (i : LabVert m) :
    some (R.gapHead i) = ((R.isTree.uniquePath R.root (.inl i)).support.reverse.takeWhile
      (gapPred m R.unl i)).getLast? := by
  rw [R.gapHead_def, ← List.head?_eq_some_head (R.gap_ne_nil i), R.gap_def, List.head?_reverse]
  rfl

private theorem gapPred_castLabSucc {n u₁ u₂ : ℕ}
    (emb : GregVert (n + 1) u₁ → GregVert (n + 2) u₂)
    (hemb_inl : ∀ j, emb (.inl j) = .inl (castLabSucc j))
    (hemb_inr : ∀ k, isUnlabelled (emb (.inr k)))
    (i : LabVert (n + 1)) (u : GregVert (n + 1) u₁) :
    gapPred (n + 2) u₂ (castLabSucc i) (emb u) = gapPred (n + 1) u₁ i u := by
  rcases u with j | k; · rw [hemb_inl]; rfl
  · obtain ⟨_, hk⟩ := (isUnlabelled_iff_exists _).mp (hemb_inr k); rw [hk]; rfl

private theorem getLast?_takeWhile_insert_mid {α : Type*} {p : α → Bool} {m : α}
    (hm : p m = true) : ∀ (A B : List α) (hA : A ≠ []), p (A.head hA) = true →
    ((A ++ m :: B).takeWhile p).getLast? = ((A ++ B).takeWhile p).getLast? ∨
      (((A ++ B).takeWhile p).getLast? = A.getLast? ∧
        ((A ++ m :: B).takeWhile p).getLast? = some m)
  | [], _, hA, _ => absurd rfl hA
  | [a], B, _, ha => by
    have ha' : p a = true := ha
    simp only [List.singleton_append, List.takeWhile_cons, ha', ↓reduceIte, hm]
    cases B.takeWhile p with | nil => exact Or.inr ⟨rfl, rfl⟩ | cons _ _ => left; simp
  | a :: a' :: as', B, _, ha => by
    have ha' : p a = true := ha
    simp only [List.cons_append, List.takeWhile_cons, ha', ↓reduceIte]
    cases hpa' : p a' with
    | false => left; simp
    | true =>
      obtain h | ⟨h1, h2⟩ :=
        getLast?_takeWhile_insert_mid hm (a' :: as') B (List.cons_ne_nil _ _) hpa'
      · simp only [List.cons_append, List.takeWhile_cons, hpa', ↓reduceIte] at h ⊢
        left; rw [List.getLast?_cons_cons, List.getLast?_cons_cons, h]
      · simp only [List.cons_append, List.takeWhile_cons, hpa', ↓reduceIte] at h1 h2 ⊢
        right; rw [List.getLast?_cons_cons, List.getLast?_cons_cons, List.getLast?_cons_cons]
        exact ⟨h1, h2⟩

private theorem uniquePath_support_eq_of_parent_map {n : ℕ} (R : RawGregTree (n + 1))
    (R' : RawGregTree (n + 2)) (emb : GregVert (n + 1) R.unl → GregVert (n + 2) R'.unl)
    (hemb_inj : Function.Injective emb) (hemb_root : emb R.root = R'.root)
    (hpar : ∀ v, v ≠ R.root → R'.parent (emb v) = emb (R.parent v))
    (v : GregVert (n + 1) R.unl) :
    (R'.isTree.uniquePath R'.root (emb v)).support =
      (R.isTree.uniquePath R.root v).support.map emb := by
  suffices ∀ d : ℕ, ∀ u : GregVert (n + 1) R.unl, R.graph.dist R.root u = d →
      (R'.isTree.uniquePath R'.root (emb u)).support =
        (R.isTree.uniquePath R.root u).support.map emb from this _ v rfl
  intro d; induction d with
  | zero =>
    intro u hd; have hur := (R.isTree.connected.dist_eq_zero_iff.mp hd).symm; subst hur
    rw [hemb_root, R'.isTree.uniquePath_self, R.isTree.uniquePath_self]; simp [hemb_root]
  | succ d ih =>
    intro u hd; have hu_ne : u ≠ R.root := fun h ↦ by subst h; simp at hd
    have heu_ne : emb u ≠ R'.root := fun h ↦ hu_ne (hemb_inj (h.trans hemb_root.symm))
    have hdp : R.graph.dist R.root (R.parent u) = d := by
      have := R.dist_root_parent_add_one hu_ne; omega
    rw [R'.support_uniquePath_append_parent heu_ne, hpar u hu_ne, ih (R.parent u) hdp,
      R.support_uniquePath_append_parent hu_ne, List.map_append]; rfl

private theorem isLeading_preserve_of_gap {n : ℕ} (R : RawGregTree (n + 1))
    (R' : RawGregTree (n + 2)) (emb : GregVert (n + 1) R.unl → GregVert (n + 2) R'.unl)
    (hemb_inl : ∀ i : LabVert (n + 1), emb (.inl i) = .inl (castLabSucc i))
    (hemb_inr : ∀ k : Fin R.unl, isUnlabelled (emb (.inr k)))
    (hbeta : ∀ u, R'.beta (emb u) = R.beta u) (i : LabVert (n + 1))
    (hsupp : (R'.isTree.uniquePath R'.root (.inl (castLabSucc i))).support =
      (R.isTree.uniquePath R.root (.inl i)).support.map emb) :
    R'.isLeading (castLabSucc i) ↔ R.isLeading i := by
  have hp := gapPred_castLabSucc emb hemb_inl hemb_inr i
  have h1 := gapHead_eq_getLast?_takeWhile R' (castLabSucc i)
  have h2 := congrArg (Option.map emb) (gapHead_eq_getLast?_takeWhile R i)
  rw [hsupp, ← List.map_reverse, takeWhile_map_eq emb _ _ hp] at h1
  rw [Option.map_some, ← List.getLast?_map] at h2
  have hgh : R'.gapHead (castLabSucc i) = emb (R.gapHead i) :=
    Option.some.inj (h1.trans h2.symm)
  rw [R'.isLeading_iff, R.isLeading_iff, hgh, hbeta]; rfl

theorem subdivide_geodesic_and_leading {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ R.root}) (R' : RawGregTree (n + 2))
    (emb : GregVert (n + 1) R.unl → GregVert (n + 2) R'.unl) (hemb_inj : Function.Injective emb)
    (hemb_inl : ∀ i : LabVert (n + 1), emb (.inl i) = .inl (castLabSucc i))
    (hemb_inr : ∀ k : Fin R.unl, isUnlabelled (emb (.inr k)))
    (m_mid : GregVert (n + 2) R'.unl) (hm_not_range : ∀ v, emb v ≠ m_mid)
    (hm_ne_root : m_mid ≠ R'.root) (hm_pred : ∀ i : LabVert (n + 1),
      gapPred (n + 2) R'.unl (castLabSucc i) m_mid = true)
    (hm_parent : R'.parent m_mid = emb (R.parent w.1)) (hw_parent : R'.parent (emb w.1) = m_mid)
    (hother_parent : ∀ v : GregVert (n + 1) R.unl,
      v ≠ R.root → v ≠ w.1 → R'.parent (emb v) = emb (R.parent v))
    (hextra_not_root : ∀ x : GregVert (n + 2) R'.unl,
      (∀ v, x ≠ emb v) → x ≠ m_mid → R'.parent x ≠ R'.root) :
    (∀ u : GregVert (n + 1) R.unl, R'.beta (emb u) = R.beta u) ∧
      (∀ i : LabVert (n + 1),
        .inl (castLabSucc i) ∈ R'.descendants m_mid ↔ .inl i ∈ R.descendants w.1) ∧
      (∀ i : LabVert (n + 1), R'.isLeading (castLabSucc i) ↔ R.isLeading i) ∧
      R'.degRoot = R.degRoot := by
  have hemb_root : emb R.root = R'.root := by rw [R.root_eq_inl, R'.root_eq_inl, hemb_inl]; rfl
  have hpath : ∀ d : ℕ, ∀ v : GregVert (n + 1) R.unl, R.graph.dist R.root v = d →
      ((v ∈ R.descendants w.1 → (R'.isTree.uniquePath R'.root (emb v)).support =
          ((R.isTree.uniquePath R.root (R.parent w.1)).support.map emb) ++
            (m_mid :: ((R.isTree.uniquePath w.1 v).support.map emb))) ∧
        (v ∉ R.descendants w.1 → (R'.isTree.uniquePath R'.root (emb v)).support =
          (R.isTree.uniquePath R.root v).support.map emb)) := by
    intro d; induction d with
    | zero =>
      intro v hd; have hvr := (R.isTree.connected.dist_eq_zero_iff.mp hd).symm; subst hvr
      refine ⟨fun h ↦ absurd (R.isTree.isAncestor_root_iff.mp (R.mem_descendants_iff.mp h)) w.2,
        fun _ ↦ by rw [hemb_root, R'.isTree.uniquePath_self, R.isTree.uniquePath_self]
                   simp [hemb_root]⟩
    | succ d ih =>
      intro v hd; have hv_ne : v ≠ R.root := fun h ↦ by subst h; simp at hd
      have hemb_ne : emb v ≠ R'.root := fun h ↦ hv_ne (hemb_inj (h.trans hemb_root.symm))
      have hdist_p : R.graph.dist R.root (R.parent v) = d := by
        have := R.dist_root_parent_add_one hv_ne; omega
      by_cases hvw : v = w.1
      · subst hvw; have hp_not := R.notMem_descendants_of_mem_children
          (R.mem_children_iff.mpr (R.isTree.isChild_treeParent w.2))
        refine ⟨fun _ ↦ ?_, fun h ↦ absurd (R.self_mem_descendants w.1) h⟩
        rw [R'.support_uniquePath_append_parent hemb_ne, hw_parent,
          R'.support_uniquePath_append_parent hm_ne_root, hm_parent,
          (ih (R.parent w.1) hdist_p).2 hp_not, R.isTree.uniquePath_self]; simp
      · have hanc_iff : v ∈ R.descendants w.1 ↔ R.parent v ∈ R.descendants w.1 := by
          rw [R.mem_descendants_iff, R.mem_descendants_iff, R.parent_def,
            R.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hv_ne]
          exact ⟨fun h ↦ h.resolve_left (Ne.symm hvw), Or.inr⟩
        refine ⟨fun hv_desc ↦ ?_, fun hv_not ↦ ?_⟩
        · have hp_desc := hanc_iff.mp hv_desc; have hc := R.isTree.isChild_treeParent hv_ne
          have hanc_wv : R.isTree.IsAncestor w.1 (R.parent v) v := by
            have d1 :=
              R.isTree.isAncestor_iff_dist_add_dist_eq.mp (R.mem_descendants_iff.mp hp_desc)
            have d2 :=
              R.isTree.isAncestor_iff_dist_add_dist_eq.mp (R.mem_descendants_iff.mp hv_desc)
            have d3 := R.dist_root_parent_add_one hv_ne
            have d4 := R.graph.dist_eq_one_iff_adj.mpr hc.adj.symm
            rw [← R.parent_def, R.graph.dist_comm] at d4
            exact R.isTree.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
          have hsub_cat : (R.isTree.uniquePath w.1 v).support =
              (R.isTree.uniquePath w.1 (R.parent v)).support ++ [v] := by
            rw [R.parent_def] at hanc_wv ⊢
            rw [R.isTree.isAcyclic.path_concat
              (R.isTree.uniquePath_isPath w.1 (R.isTree.treeParent R.root v))
              (R.isTree.uniquePath_isPath w.1 v) hc.adj hanc_wv, SimpleGraph.Walk.support_concat]
          rw [R'.support_uniquePath_append_parent hemb_ne, hother_parent v hv_ne hvw,
            (ih (R.parent v) hdist_p).1 hp_desc, hsub_cat, List.map_append]; simp
        · rw [R'.support_uniquePath_append_parent hemb_ne, hother_parent v hv_ne hvw,
            (ih (R.parent v) hdist_p).2 (mt hanc_iff.mpr hv_not),
            R.support_uniquePath_append_parent hv_ne, List.map_append]; rfl
  have hsplit_R : ∀ v ∈ R.descendants w.1, (R.isTree.uniquePath R.root v).support =
      (R.isTree.uniquePath R.root (R.parent w.1)).support ++
        (R.isTree.uniquePath w.1 v).support :=
    fun v hv ↦ by
      have happ := congrArg SimpleGraph.Walk.support (R.isTree.uniquePath_append_of_mem_support
        ((R.isTree.isAncestor_def _ _ _).mp (R.mem_descendants_iff.mp hv)))
      rw [SimpleGraph.Walk.support_append, R.support_uniquePath_append_parent w.2,
        List.append_assoc] at happ
      have hcons : w.1 :: (R.isTree.uniquePath w.1 v).support.tail =
          (R.isTree.uniquePath w.1 v).support := by
        have hh := SimpleGraph.Walk.head_support (R.isTree.uniquePath w.1 v)
        cases hs : (R.isTree.uniquePath w.1 v).support with
        | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil _)
        | cons z zs => exact congrArg (· :: zs) (by simpa [hs] using hh : z = w.1).symm
      simpa [hcons] using happ.symm
  have hdesc_emb : ∀ (u : GregVert (n + 1) R.unl) (i : LabVert (n + 1)),
      .inl (castLabSucc i) ∈ R'.descendants (emb u) ↔ .inl i ∈ R.descendants u := fun u i ↦ by
    rw [R'.mem_descendants_iff, R'.isTree.isAncestor_def, ← hemb_inl i,
      R.mem_descendants_iff, R.isTree.isAncestor_def]
    by_cases hiw : (.inl i : GregVert (n + 1) R.unl) ∈ R.descendants w.1
    · rw [(hpath _ (.inl i) rfl).1 hiw, hsplit_R (.inl i) hiw, List.mem_append, List.mem_cons,
        List.mem_append, List.mem_map_of_injective hemb_inj, List.mem_map_of_injective hemb_inj]
      simp [hm_not_range u]
    · rw [(hpath _ (.inl i) rfl).2 hiw, List.mem_map_of_injective hemb_inj]
  have hdesc_mid : ∀ i : LabVert (n + 1),
      .inl (castLabSucc i) ∈ R'.descendants m_mid ↔ .inl i ∈ R.descendants w.1 := fun i ↦ by
    rw [R'.mem_descendants_iff, R'.isTree.isAncestor_def, ← hemb_inl i]
    by_cases hiw : (.inl i : GregVert (n + 1) R.unl) ∈ R.descendants w.1
    · rw [(hpath _ (.inl i) rfl).1 hiw]; simp [hiw]
    · rw [(hpath _ (.inl i) rfl).2 hiw]
      exact ⟨fun hm ↦ by obtain ⟨u, -, hu⟩ := List.mem_map.mp hm; exact absurd hu (hm_not_range u),
        fun h ↦ absurd h hiw⟩
  have hbeta_emb := fun u ↦ beta_eq_of_descendants_iff (hdesc_emb u)
  have hdeg_root : R'.degRoot = R.degRoot := by
    classical
    rw [R'.degRoot_def, R.degRoot_def]; symm
    refine Finset.card_bij (fun u _ ↦ if u = w.1 then m_mid else emb u) (fun u hu ↦ ?_)
      (fun u₁ _ u₂ _ h ↦ ?_) (fun x hx ↦ ?_)
    · rw [R.mem_children_iff_parent] at hu; rw [R'.mem_children_iff_parent]; split_ifs with huw
      · subst huw; exact ⟨hm_ne_root, by rw [hm_parent, hu.2, hemb_root]⟩
      · exact ⟨fun h ↦ hu.1 (hemb_inj (h.trans hemb_root.symm)),
          by rw [hother_parent u hu.1 huw, hu.2, hemb_root]⟩
    · split_ifs at h with h1 h2 h2
      exacts [h1.trans h2.symm, absurd h.symm (hm_not_range u₂), absurd h (hm_not_range u₁),
        hemb_inj h]
    · rw [R'.mem_children_iff_parent] at hx
      by_cases hxm : x = m_mid
      · subst hxm; refine ⟨w.1, R.mem_children_iff_parent.mpr ⟨w.2, hemb_inj ?_⟩, by simp⟩
        rw [← hm_parent, hx.2, hemb_root]
      · by_cases hxe : ∃ v, x = emb v
        · obtain ⟨v, rfl⟩ := hxe
          have hvr : v ≠ R.root := fun h ↦ hx.1 (h ▸ hemb_root)
          have hvw : v ≠ w.1 := fun h ↦ hm_ne_root (hw_parent ▸ (h ▸ hx.2))
          refine ⟨v, R.mem_children_iff_parent.mpr ⟨hvr, hemb_inj ?_⟩,
            ite_eq_right_iff.mpr fun h ↦ absurd h hvw⟩
          rw [← hother_parent v hvr hvw, hx.2, hemb_root]
        · simp only [not_exists] at hxe; exact absurd hx.2 (hextra_not_root x hxe hxm)
  refine ⟨hbeta_emb, hdesc_mid, fun i ↦ ?_, hdeg_root⟩
  by_cases hiw : (.inl i : GregVert (n + 1) R.unl) ∈ R.descendants w.1
  · let L₁ := (R.isTree.uniquePath R.root (R.parent w.1)).support
    let L₂ := (R.isTree.uniquePath w.1 (.inl i)).support
    let A := (L₂.map emb).reverse; let B := (L₁.map emb).reverse
    have hL₂_ne : L₂ ≠ [] := SimpleGraph.Walk.support_ne_nil _
    have hA_ne : A ≠ [] := List.reverse_ne_nil_iff.mpr (by simp [L₂, hL₂_ne])
    have hA_head : gapPred (n + 2) R'.unl (castLabSucc i) (A.head hA_ne) = true := by
      have hh : A.head hA_ne = emb (.inl i) := by
        dsimp [A, L₂]; rw [List.head_reverse, List.getLast_map, SimpleGraph.Walk.getLast_support]
      rw [hh, gapPred_castLabSucc emb hemb_inl hemb_inr]; exact decide_eq_true le_rfl
    have hA_last : A.getLast? = some (emb w.1) := by
      dsimp [A, L₂]; rw [← List.head?_reverse, List.reverse_reverse, List.head?_map,
        List.head?_eq_some_head hL₂_ne, SimpleGraph.Walk.head_support]; rfl
    have hgh_R' : some (R'.gapHead (castLabSucc i)) =
        ((A ++ m_mid :: B).takeWhile (gapPred (n + 2) R'.unl (castLabSucc i))).getLast? := by
      have h1 := gapHead_eq_getLast?_takeWhile R' (castLabSucc i)
      rw [← hemb_inl i, (hpath _ (.inl i) rfl).1 hiw, List.reverse_append, List.reverse_cons,
        List.append_assoc, List.singleton_append] at h1
      exact h1
    have hgh_R : some (emb (R.gapHead i)) =
        ((A ++ B).takeWhile (gapPred (n + 2) R'.unl (castLabSucc i))).getLast? := by
      have h2 := congrArg (Option.map emb) (gapHead_eq_getLast?_takeWhile R i)
      rw [Option.map_some, ← List.getLast?_map,
        ← takeWhile_map_eq emb _ _ (gapPred_castLabSucc emb hemb_inl hemb_inr i),
        List.map_reverse, hsplit_R (.inl i) hiw, List.map_append, List.reverse_append] at h2
      exact h2
    obtain h_same | ⟨h_old, h_new⟩ :=
        getLast?_takeWhile_insert_mid (hm_pred i) A B hA_ne hA_head
    · have heq := Option.some.inj (hgh_R'.trans (h_same.trans hgh_R.symm))
      rw [R'.isLeading_iff, R.isLeading_iff, heq, hbeta_emb]; rfl
    · have hgw : R.gapHead i = w.1 :=
        hemb_inj (Option.some.inj ((hgh_R.trans h_old).trans hA_last))
      have hg' : R'.gapHead (castLabSucc i) = m_mid := Option.some.inj (hgh_R'.trans h_new)
      rw [R'.isLeading_iff, R.isLeading_iff, hg', beta_eq_of_descendants_iff hdesc_mid, hgw]; rfl
  · exact isLeading_preserve_of_gap R R' emb hemb_inl hemb_inr hbeta_emb i
      (by rw [← hemb_inl i]; exact (hpath _ (.inl i) rfl).2 hiw)

end Toolkit

/-! ### 2. Leaf Attachment (`rawAddLeaf`) and Unlabelled Relabelling (`rawRelabelUnl`) -/

section AddLeafAndRelabel

private noncomputable def addLeafParent {n : ℕ} (R : RawGregTree (n + 1))
    (target : GregVert (n + 1) R.unl) : GregVert (n + 2) R.unl → GregVert (n + 2) R.unl :=
  onGregVert (fun v ↦ embedGregVert (R.parent v)) (embedGregVert target)

/-- Attach a new leaf vertex labelled `n + 2` as a child of `target` in `R`. -/
noncomputable def rawAddLeaf {n : ℕ} (R : RawGregTree (n + 1))
    (target : GregVert (n + 1) R.unl) : RawGregTree (n + 2) :=
  RawGregTree.ofParentMap (Nat.le_add_left 1 (n + 1)) R.unl (addLeafParent R target)
    (by have h := onGregVert_embed (fun v ↦ embedGregVert (R.parent v)) (embedGregVert target)
          R.root
        rw [R.parent_root, R.root_eq_inl] at h; exact h)
    (exists_iterate_eq_of_rank
      (onGregVert (fun v ↦ R.graph.dist R.root v) (R.graph.dist R.root target + 1))
      (gregVert_cases_embed (fun v hv ↦ by
        have hv' : v ≠ R.root := fun h ↦ hv (by rw [h, R.root_eq_inl]; rfl)
        rw [addLeafParent, onGregVert_embed, onGregVert_embed, onGregVert_embed]
        exact R.dist_root_parent_add_one hv' ▸ Nat.lt_succ_self _)
      fun _ ↦ by
        rw [addLeafParent, onGregVert_lastLab, onGregVert_lastLab, onGregVert_embed]
        exact Nat.lt_succ_self _))
    (fun k ↦ two_le_preimage_of_injOn (R.two_le_card_children_inr k)
      embedGregVert_injective.injOn fun u hu ↦ by
        rw [R.mem_children_iff_parent] at hu
        exact ⟨fun hr ↦ hu.1 (embedGregVert_injective (hr.trans (by rw [R.root_eq_inl]; rfl))),
          by rw [addLeafParent, onGregVert_embed, hu.2]; rfl⟩)

@[simp] theorem rawAddLeaf_unl {n : ℕ} (R : RawGregTree (n + 1))
    (target : GregVert (n + 1) R.unl) : (rawAddLeaf R target).unl = R.unl := by rfl

/-- Canonical identification between `Fin R.unl` and `Fin (rawAddLeaf R target).unl`. -/
noncomputable def rawAddLeafUnlEquiv {n : ℕ} (R : RawGregTree (n + 1))
    (target : GregVert (n + 1) R.unl) : Fin R.unl ≃ Fin (rawAddLeaf R target).unl :=
  Equiv.refl _

/-- Canonical vertex-type equivalence for `rawAddLeaf`. -/
noncomputable def rawAddLeafEquiv {n : ℕ} (R : RawGregTree (n + 1))
    (target : GregVert (n + 1) R.unl) :
    GregVert (n + 2) R.unl ≃ GregVert (n + 2) (rawAddLeaf R target).unl :=
  Equiv.sumCongr (Equiv.refl _) (rawAddLeafUnlEquiv R target)

@[simp] theorem rawAddLeafEquiv_inl {n : ℕ} (R : RawGregTree (n + 1))
    (target : GregVert (n + 1) R.unl) (j : LabVert (n + 2)) :
    rawAddLeafEquiv R target (.inl j) = .inl j := by rfl

@[simp] theorem rawAddLeafEquiv_inr {n : ℕ} (R : RawGregTree (n + 1))
    (target : GregVert (n + 1) R.unl) (k : Fin R.unl) :
    rawAddLeafEquiv R target (.inr k) = .inr (rawAddLeafUnlEquiv R target k) := by rfl

theorem rawAddLeafEquiv_root {n : ℕ} (R : RawGregTree (n + 1))
    (target : GregVert (n + 1) R.unl) :
    rawAddLeafEquiv R target (embedGregVert R.root) = (rawAddLeaf R target).root := by
  rw [R.root_eq_inl, (rawAddLeaf R target).root_eq_inl, embedGregVert_inl, rawAddLeafEquiv_inl]
  rfl

theorem rawAddLeaf_parent_embed {n : ℕ} (R : RawGregTree (n + 1))
    (target v : GregVert (n + 1) R.unl) :
    (rawAddLeaf R target).parent (rawAddLeafEquiv R target (embedGregVert v)) =
      rawAddLeafEquiv R target (embedGregVert (R.parent v)) := by
  have heq : ∀ x : GregVert (n + 2) R.unl, rawAddLeafEquiv R target x = x := by
    rintro (_ | _) <;> rfl
  rw [heq (embedGregVert v), heq (embedGregVert (R.parent v))]
  exact (RawGregTree.ofParentMap_parent (embedGregVert v)).trans (onGregVert_embed _ _ v)

theorem rawAddLeaf_parent_lastLab {n : ℕ} (R : RawGregTree (n + 1))
    (target : GregVert (n + 1) R.unl) :
    (rawAddLeaf R target).parent (.inl (lastLab (n + 1))) =
      rawAddLeafEquiv R target (embedGregVert target) := by
  have heq : ∀ x : GregVert (n + 2) R.unl, rawAddLeafEquiv R target x = x := by
    rintro (_ | _) <;> rfl
  rw [heq (embedGregVert target)]
  exact (RawGregTree.ofParentMap_parent (.inl (lastLab (n + 1)))).trans (onGregVert_lastLab _ _)

theorem rawAddLeaf_children_lastLab {n : ℕ} (R : RawGregTree (n + 1))
    (target : GregVert (n + 1) R.unl) :
    (rawAddLeaf R target).children (.inl (lastLab (n + 1))) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨y, rfl⟩ := (rawAddLeafEquiv R target).surjective x
  refine gregVert_cases_embed (P := fun y ↦ rawAddLeafEquiv R target y ∉ _) (fun v hv ↦ ?_)
    (fun hv ↦ ?_) y hx
  · rw [(rawAddLeaf R target).mem_children_iff_parent, rawAddLeaf_parent_embed] at hv
    exact embedGregVert_ne_lastLab _ ((rawAddLeafEquiv R target).injective
      (hv.2.trans (rawAddLeafEquiv_inl R target _).symm))
  · rw [(rawAddLeaf R target).mem_children_iff_parent, rawAddLeafEquiv_inl,
      rawAddLeaf_parent_lastLab] at hv
    exact embedGregVert_ne_lastLab _ ((rawAddLeafEquiv R target).injective
      (hv.2.trans (rawAddLeafEquiv_inl R target _).symm))

theorem rawAddLeaf_four_le_deg_inr {n : ℕ} (R : RawGregTree (n + 1)) (k : Fin R.unl) :
    4 ≤ ((rawAddLeaf R (.inr k)).graph.neighborSet
      (rawAddLeafEquiv R (.inr k) (.inr k))).ncard := by
  rw [(rawAddLeaf R (.inr k)).ncard_neighborSet_eq_one_add_card_children (by
    rw [rawAddLeafEquiv_inr]; exact ((rawAddLeaf R (.inr k)).root_ne_inr _).symm)]
  let emb : GregVert (n + 1) R.unl ↪ GregVert (n + 2) (rawAddLeaf R (.inr k)).unl :=
    ⟨fun u ↦ rawAddLeafEquiv R (.inr k) (embedGregVert u),
      (rawAddLeafEquiv R (.inr k)).injective.comp embedGregVert_injective⟩
  have hsub : insert (.inl (lastLab (n + 1))) ((R.children (.inr k)).map emb) ⊆
      (rawAddLeaf R (.inr k)).children (rawAddLeafEquiv R (.inr k) (.inr k)) := fun w hw ↦ by
    rw [(rawAddLeaf R (.inr k)).mem_children_iff_parent]
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact ⟨fun h ↦ lastLab_ne_rootVert n
        (Sum.inl.inj (h.trans (rawAddLeaf R (.inr k)).root_eq_inl)),
        (rawAddLeaf_parent_lastLab R (.inr k)).trans (by rw [embedGregVert_inr])⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw'; rw [R.mem_children_iff_parent] at hu
      refine ⟨fun h ↦ hu.1 (embedGregVert_injective ((rawAddLeafEquiv R (.inr k)).injective
          (h.trans (rawAddLeafEquiv_root R (.inr k)).symm))), ?_⟩
      change (rawAddLeaf R (.inr k)).parent (rawAddLeafEquiv R (.inr k) (embedGregVert u)) = _
      rw [rawAddLeaf_parent_embed, hu.2, embedGregVert_inr]
  have hnotMem : (.inl (lastLab (n + 1)) : GregVert (n + 2) (rawAddLeaf R (.inr k)).unl) ∉
      (R.children (.inr k)).map emb := by
    rw [Finset.mem_map]; rintro ⟨u, -, hu⟩
    exact embedGregVert_ne_lastLab u ((rawAddLeafEquiv R (.inr k)).injective
      (hu.trans (rawAddLeafEquiv_inl R (.inr k) _).symm))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnotMem, Finset.card_map] at hc
  have := R.two_le_card_children_inr k; omega

theorem rawAddLeaf_props {n : ℕ} (R : RawGregTree (n + 1))
    (target : GregVert (n + 1) R.unl) :
    (rawAddLeaf R target).impp = R.impp ∧
      (rawAddLeaf R target).degRoot = R.degRoot + (if target = R.root then 1 else 0) ∧
      (rawAddLeaf R target).lead = R.lead + if isLabelled target then 1 else 0 := by
  let emb : GregVert (n + 1) R.unl → GregVert (n + 2) (rawAddLeaf R target).unl :=
    fun v ↦ rawAddLeafEquiv R target (embedGregVert v)
  have hemb_inj : Function.Injective emb :=
    (rawAddLeafEquiv R target).injective.comp embedGregVert_injective
  have hemb_inl : ∀ i : LabVert (n + 1), emb (.inl i) = .inl (castLabSucc i) := fun _ ↦ rfl
  have hemb_inr : ∀ k : Fin R.unl, isUnlabelled (emb (.inr k)) := fun _ ↦ trivial
  have hroot_eq : emb R.root = (rawAddLeaf R target).root := rawAddLeafEquiv_root R target
  have hsupp : ∀ v, ((rawAddLeaf R target).isTree.uniquePath (rawAddLeaf R target).root
        (emb v)).support = (R.isTree.uniquePath R.root v).support.map emb :=
    uniquePath_support_eq_of_parent_map R (rawAddLeaf R target) emb hemb_inj hroot_eq
      (fun v _ ↦ rawAddLeaf_parent_embed R target v)
  have hbeta : ∀ u, (rawAddLeaf R target).beta (emb u) = R.beta u := fun u ↦
    beta_eq_of_descendants_iff fun i ↦ by
      rw [(rawAddLeaf R target).mem_descendants_iff, (rawAddLeaf R target).isTree.isAncestor_def,
        ← hemb_inl i, hsupp, List.mem_map_of_injective hemb_inj,
        R.mem_descendants_iff, R.isTree.isAncestor_def]
  have himp : (rawAddLeaf R target).impp = R.impp :=
    (impp_eq_of_beta_preserve (fun i ↦ hbeta (.inl i))
      (fun h ↦ absurd h (not_impp_last_of_leaf (rawAddLeaf_children_lastLab R target)))
      (fun _ ↦ rfl)).trans (Nat.add_zero _)
  have hdeg : (rawAddLeaf R target).degRoot = R.degRoot + if target = R.root then 1 else 0 := by
    rw [(rawAddLeaf R target).degRoot_def, R.degRoot_def]
    let eEmb : GregVert (n + 1) R.unl ↪ GregVert (n + 2) (rawAddLeaf R target).unl :=
      ⟨emb, hemb_inj⟩
    have hnotMem : (.inl (lastLab (n + 1)) : GregVert (n + 2) (rawAddLeaf R target).unl) ∉
        (R.children R.root).map eEmb := by
      rw [Finset.mem_map]; rintro ⟨u, -, hu⟩
      exact embedGregVert_ne_lastLab u ((rawAddLeafEquiv R target).injective
        (hu.trans (rawAddLeafEquiv_inl R target _).symm))
    have hmap : (rawAddLeaf R target).children (rawAddLeaf R target).root =
        (if target = R.root then insert (.inl (lastLab (n + 1))) else id)
          ((R.children R.root).map eEmb) := by
      ext w; obtain ⟨y, rfl⟩ := (rawAddLeafEquiv R target).surjective w
      induction y using gregVert_cases_embed with
      | h_emb u =>
        have hm : emb u ∈ (rawAddLeaf R target).children (rawAddLeaf R target).root ↔
            u ∈ R.children R.root := by
          dsimp only [emb]
          rw [(rawAddLeaf R target).mem_children_iff_parent, R.mem_children_iff_parent,
            rawAddLeaf_parent_embed, ← hroot_eq,
            (rawAddLeafEquiv R target).injective.ne_iff, embedGregVert_injective.ne_iff,
            (rawAddLeafEquiv R target).injective.eq_iff, embedGregVert_injective.eq_iff]
        have hmem_map : emb u ∈ (R.children R.root).map eEmb ↔ u ∈ R.children R.root := by
          simp [eEmb]
        have hne_last : emb u ≠ .inl (lastLab (n + 1)) := fun h ↦
          embedGregVert_ne_lastLab u ((rawAddLeafEquiv R target).injective
            (h.trans (rawAddLeafEquiv_inl R target _).symm))
        change emb u ∈ (rawAddLeaf R target).children (rawAddLeaf R target).root ↔
          emb u ∈ (if target = R.root then insert (.inl (lastLab (n + 1))) else id)
            ((R.children R.root).map eEmb)
        split_ifs with ht
        · rw [Finset.mem_insert, hm, hmem_map, or_iff_right hne_last]
        · rw [id_eq, hm, hmem_map]
      | h_last =>
        rw [rawAddLeafEquiv_inl, (rawAddLeaf R target).mem_children_iff_parent,
          rawAddLeaf_parent_lastLab, ← hroot_eq,
          (rawAddLeafEquiv R target).injective.eq_iff, embedGregVert_injective.eq_iff]
        have hne_last : (.inl (lastLab (n + 1)) : GregVert (n + 2) (rawAddLeaf R target).unl) ≠
            emb R.root := fun h ↦
          embedGregVert_ne_lastLab R.root ((rawAddLeafEquiv R target).injective
            ((h.symm).trans (rawAddLeafEquiv_inl R target _).symm))
        split_ifs with ht
        · simp [ht, hne_last]
        · simp [ht, hnotMem]
    rw [hmap]; split_ifs
    · rw [Finset.card_insert_of_notMem hnotMem, Finset.card_map, add_comm]
    · rw [id_eq, Finset.card_map, add_zero]
  have hlead_old := fun i ↦ isLeading_preserve_of_gap R (rawAddLeaf R target) emb
    hemb_inl hemb_inr hbeta i (hsupp (.inl i))
  refine ⟨himp, hdeg, ?_⟩; rcases target with a | k
  · have hl : (rawAddLeaf R (.inl a)).isLeading (lastLab (n + 1)) :=
      (rawAddLeaf R (.inl a)).isLeading_of_parent_inl_lt_of_leaf
        ((rawAddLeaf_parent_lastLab R (.inl a)).trans
          (by rw [embedGregVert_inl, rawAddLeafEquiv_inl]))
        (by rw [castLabSucc_val, lastLab_val]; have := a.2.2; omega)
        (rawAddLeaf_children_lastLab R (.inl a))
    exact lead_eq_of_isLeading_preserve hlead_old (fun _ ↦ rfl) (fun h ↦ absurd hl h)
  · have hnot : ¬ (rawAddLeaf R (.inr k)).isLeading (lastLab (n + 1)) :=
      (rawAddLeaf R (.inr k)).not_isLeading_of_parent_inr
        ((rawAddLeaf_parent_lastLab R (.inr k)).trans (by rw [embedGregVert_inr,
          rawAddLeafEquiv_inr]))
        (by
          have hb_eq : (rawAddLeaf R (.inr k)).beta
              (.inr (rawAddLeafUnlEquiv R (.inr k) k)) = R.beta (.inr k) := by
            simpa [emb] using hbeta (.inr k)
          rw [hb_eq]
          have := (R.betaVert (.inr k)).2.2
          change (R.betaVert (.inr k)).1 < n + 2; omega)
    exact lead_eq_of_isLeading_preserve hlead_old (fun h ↦ absurd h hnot) (fun _ ↦ rfl)

/-- Equivalence splitting `LabVert (n + 2)` into `LabVert (n + 1)` and `Unit` (for `n + 2`). -/
def labSuccOptionEquiv (n : ℕ) : LabVert (n + 2) ≃ LabVert (n + 1) ⊕ Unit where
  toFun j := if hj : j.1 ≤ n + 1 then .inl ⟨j.1, j.2.1, hj⟩ else .inr ()
  invFun | .inl i => castLabSucc i | .inr () => lastLab (n + 1)
  left_inv j := by
    by_cases hj : j.1 ≤ n + 1 <;> simp only [hj, ↓reduceDIte]
    exacts [Subtype.ext rfl, (eq_lastLab_of_gt hj).symm]
  right_inv | .inl i => by simp [i.2.2] | .inr () => by simp [lastLab_val]

@[simp] theorem labSuccOptionEquiv_castLabSucc (n : ℕ) (i : LabVert (n + 1)) :
    labSuccOptionEquiv n (castLabSucc i) = .inl i := by
  simp [labSuccOptionEquiv, i.2.2]

@[simp] theorem labSuccOptionEquiv_lastLab (n : ℕ) :
    labSuccOptionEquiv n (lastLab (n + 1)) = .inr () := by
  simp [labSuccOptionEquiv, lastLab_val]

@[simp] theorem labSuccOptionEquiv_symm_inl (n : ℕ) (i : LabVert (n + 1)) :
    (labSuccOptionEquiv n).symm (.inl i) = castLabSucc i := by rfl

@[simp] theorem labSuccOptionEquiv_symm_inr (n : ℕ) :
    (labSuccOptionEquiv n).symm (.inr ()) = lastLab (n + 1) := by rfl

/-- Equivalence identifying `Unit ⊕ Fin (u - 1)` with `Fin ((u - 1) + 1)`. -/
def unitSumFinEquiv (u : ℕ) : Unit ⊕ Fin (u - 1) ≃ Fin ((u - 1) + 1) where
  toFun | .inl () => Fin.last (u - 1) | .inr j => j.castSucc
  invFun m := if hm : m.1 < u - 1 then .inr ⟨m.1, hm⟩ else .inl ()
  left_inv | .inl () => by simp | .inr j => by simp [j.2]
  right_inv m := by
    by_cases hm : m.1 < u - 1 <;> simp only [hm, ↓reduceDIte]
    exacts [Fin.ext rfl, (eq_finLast_of_not_lt hm).symm]

@[simp] theorem unitSumFinEquiv_inl (u : ℕ) :
    unitSumFinEquiv u (.inl ()) = Fin.last (u - 1) := by rfl

@[simp] theorem unitSumFinEquiv_inr (u : ℕ) (j : Fin (u - 1)) :
    unitSumFinEquiv u (.inr j) = j.castSucc := by rfl

@[simp] theorem unitSumFinEquiv_symm_last (u : ℕ) :
    (unitSumFinEquiv u).symm (Fin.last (u - 1)) = .inl () := by
  simp [unitSumFinEquiv]

@[simp] theorem unitSumFinEquiv_symm_castSucc (u : ℕ) (j : Fin (u - 1)) :
    (unitSumFinEquiv u).symm j.castSucc = .inr j := by
  simp [unitSumFinEquiv, j.2]

/-- Vertex-type equivalence moving `lastLab (n + 1)` into the unlabelled vertex `k : Fin u`. -/
def relabelEquiv (n : ℕ) {u : ℕ} (k : Fin u) :
    GregVert (n + 2) (u - 1) ≃ GregVert (n + 1) u :=
  ((Equiv.sumCongr (labSuccOptionEquiv n) (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)).trans
    (Equiv.sumCongr (Equiv.refl _) ((unitSumFinEquiv u).trans (finEraseEquiv k)))

@[simp] theorem relabelEquiv_inr (n : ℕ) {u : ℕ} (k : Fin u) (j : Fin (u - 1)) :
    relabelEquiv n k (.inr j) = .inr (skipFin k j) := by rfl

/-- Relabel unlabelled vertex `k` of `R` as the maximum label `n + 2`. -/
def rawRelabelUnl {n : ℕ} (R : RawGregTree (n + 1)) (k : Fin R.unl) :
    RawGregTree (n + 2) :=
  let e := SimpleGraph.Iso.comap (relabelEquiv n k) R.graph
  have htr : (R.graph.comap (relabelEquiv n k)).IsTree := e.isTree_iff.mpr R.isTree
  have hd : ∀ j : Fin (R.unl - 1),
      3 ≤ ((R.graph.comap (relabelEquiv n k)).neighborSet (.inr j)).ncard := fun j ↦ by
    have hset : R.graph.neighborSet (.inr (skipFin k j)) =
        e '' (R.graph.comap (relabelEquiv n k)).neighborSet (.inr j) := by
      ext w; simp only [SimpleGraph.mem_neighborSet, Set.mem_image, SimpleGraph.comap_adj]
      exact ⟨fun h ↦ ⟨(relabelEquiv n k).symm w, by
          rw [show relabelEquiv n k (.inr j) = .inr (skipFin k j) from rfl,
            (relabelEquiv n k).apply_symm_apply]; exact h, (relabelEquiv n k).apply_symm_apply w⟩,
        by rintro ⟨u, hu, rfl⟩; exact hu⟩
    rw [← Set.ncard_image_of_injective _ e.injective, ← hset]; exact R.deg_ge_three (skipFin k j)
  ⟨R.unl - 1, gregTree_unlabelled_le htr hd, R.graph.comap (relabelEquiv n k), htr, hd⟩

@[simp] theorem rawRelabelUnl_unl {n : ℕ} (R : RawGregTree (n + 1)) (k : Fin R.unl) :
    (rawRelabelUnl R k).unl = R.unl - 1 := by rfl

/-- Graph isomorphism from `(rawRelabelUnl R k).graph` to `R.graph` identifying `lastLab (n + 1)`
with `.inr k`. -/
def relabelIso {n : ℕ} (R : RawGregTree (n + 1)) (k : Fin R.unl) :
    (rawRelabelUnl R k).graph ≃g R.graph :=
  SimpleGraph.Iso.comap (relabelEquiv n k) R.graph

theorem relabelIso_inl_castLabSucc {n : ℕ} (R : RawGregTree (n + 1)) (k : Fin R.unl)
    (i : LabVert (n + 1)) : relabelIso R k (.inl (castLabSucc i)) = .inl i := by
  change (relabelEquiv n k) (.inl (castLabSucc i)) = .inl i
  simp [relabelEquiv]

theorem relabelIso_lastLab {n : ℕ} (R : RawGregTree (n + 1)) (k : Fin R.unl) :
    relabelIso R k (.inl (lastLab (n + 1))) = .inr k := by
  change (relabelEquiv n k) (.inl (lastLab (n + 1))) = .inr k
  simp [relabelEquiv]

theorem relabelIso_root {n : ℕ} (R : RawGregTree (n + 1)) (k : Fin R.unl) :
    relabelIso R k (rawRelabelUnl R k).root = R.root := by
  rw [(rawRelabelUnl R k).root_eq_inl, R.root_eq_inl, ← castLabSucc_rootVert R.one_le,
    relabelIso_inl_castLabSucc]

private theorem relabelIso_support {n : ℕ} (R : RawGregTree (n + 1)) (k : Fin R.unl)
    (v : GregVert (n + 2) (rawRelabelUnl R k).unl) :
    (R.isTree.uniquePath R.root (relabelIso R k v)).support =
      ((rawRelabelUnl R k).isTree.uniquePath (rawRelabelUnl R k).root v).support.map
        (relabelIso R k) := by
  let e := relabelIso R k
  have hup : R.isTree.uniquePath (e (rawRelabelUnl R k).root) (e v) =
      ((rawRelabelUnl R k).isTree.uniquePath (rawRelabelUnl R k).root v).map e.toHom :=
    (R.isTree.uniquePath_eq_of_isPath
      (((rawRelabelUnl R k).isTree.uniquePath_isPath _ v).map (f := e.toHom) e.injective)).symm
  rw [← relabelIso_root R k, hup, SimpleGraph.Walk.support_map]; rfl

private theorem relabelIso_children_map {n : ℕ} (R : RawGregTree (n + 1)) (k : Fin R.unl)
    (u : GregVert (n + 2) (rawRelabelUnl R k).unl) : R.children (relabelIso R k u) =
      ((rawRelabelUnl R k).children u).map (relabelIso R k).toEquiv.toEmbedding := by
  let e := relabelIso R k
  have hch : ∀ w, (rawRelabelUnl R k).isTree.IsChild (rawRelabelUnl R k).root u w ↔
      R.isTree.IsChild R.root (e u) (e w) := fun w ↦ by
    rw [(rawRelabelUnl R k).isTree.isChild_def, R.isTree.isChild_def, ← e.map_rel_iff,
      (rawRelabelUnl R k).isTree.isAncestor_def, R.isTree.isAncestor_def,
      relabelIso_support R k w, List.mem_map_of_injective e.injective]
  ext w; rw [R.mem_children_iff, Finset.mem_map]
  exact ⟨fun hw ↦ ⟨e.symm w, (rawRelabelUnl R k).mem_children_iff.mpr
      ((hch (e.symm w)).mpr (by simpa [e] using hw)), e.apply_symm_apply w⟩,
    by rintro ⟨z, hz, rfl⟩; exact (hch z).mp ((rawRelabelUnl R k).mem_children_iff.mp hz)⟩

theorem rawRelabelUnl_two_le_card_children_lastLab {n : ℕ} (R : RawGregTree (n + 1))
    (k : Fin R.unl) : 2 ≤ ((rawRelabelUnl R k).children (.inl (lastLab (n + 1)))).card := by
  have h := relabelIso_children_map R k (.inl (lastLab (n + 1))); rw [relabelIso_lastLab] at h
  rw [← Finset.card_map (relabelIso R k).toEquiv.toEmbedding, ← h]
  exact R.two_le_card_children_inr k

theorem rawRelabelUnl_props {n : ℕ} (R : RawGregTree (n + 1)) (k : Fin R.unl) :
    (rawRelabelUnl R k).impp = R.impp + 1 ∧
      (rawRelabelUnl R k).degRoot = R.degRoot ∧ (rawRelabelUnl R k).lead = R.lead := by
  let e := relabelIso R k
  have hbeta : ∀ v, (rawRelabelUnl R k).beta v = R.beta (e v) := fun v ↦
    beta_eq_of_descendants_iff fun i ↦ by
      rw [(rawRelabelUnl R k).mem_descendants_iff, R.mem_descendants_iff,
        (rawRelabelUnl R k).isTree.isAncestor_def, R.isTree.isAncestor_def,
        ← relabelIso_inl_castLabSucc R k i, relabelIso_support R k (.inl (castLabSucc i)),
        List.mem_map_of_injective e.injective]
  have himp_last : (rawRelabelUnl R k).isImproperParent (.inl (lastLab (n + 1))) := by
    rw [(rawRelabelUnl R k).isImproperParent_iff]; refine ⟨lastLab (n + 1), rfl, ?_⟩
    rw [hbeta (.inl (lastLab (n + 1))), show e (.inl (lastLab (n + 1))) = .inr k from
      relabelIso_lastLab R k]
    have := (R.betaVert (.inr k)).2.2; change (R.betaVert (.inr k)).1 ≠ n + 2; omega
  have hdeg : (rawRelabelUnl R k).degRoot = R.degRoot := by
    rw [(rawRelabelUnl R k).degRoot_def, R.degRoot_def, ← relabelIso_root R k,
      relabelIso_children_map, Finset.card_map]
  have hlead_old : ∀ i : LabVert (n + 1),
      (rawRelabelUnl R k).isLeading (castLabSucc i) ↔ R.isLeading i := fun i ↦ by
    have hp : ∀ v : GregVert (n + 2) (rawRelabelUnl R k).unl,
        gapPred (n + 1) R.unl i (e v) =
          gapPred (n + 2) (rawRelabelUnl R k).unl (castLabSucc i) v :=
      gregVert_cases_embed (fun u ↦ by
        rcases u with j | m
        · change gapPred _ _ _ (relabelIso R k (.inl (castLabSucc j))) = _
          rw [relabelIso_inl_castLabSucc]; rfl
        · change gapPred _ _ _ (relabelEquiv n k (.inr m)) = _; rfl) (by
        change gapPred _ _ _ (relabelIso R k (.inl (lastLab (n + 1)))) = _
        rw [relabelIso_lastLab]
        exact (decide_eq_true (by have := i.2.2; omega : i.1 ≤ n + 2)).symm)
    have hgh : R.gapHead i = e ((rawRelabelUnl R k).gapHead (castLabSucc i)) := by
      have h1 := gapHead_eq_getLast?_takeWhile R i
      have h2 := congrArg (Option.map e)
        (gapHead_eq_getLast?_takeWhile (rawRelabelUnl R k) (castLabSucc i))
      rw [Option.map_some, ← List.getLast?_map, ← takeWhile_map_eq e _ _ hp,
        List.map_reverse, ← relabelIso_support R k (.inl (castLabSucc i)),
        relabelIso_inl_castLabSucc] at h2
      exact Option.some.inj (h1.trans h2.symm)
    rw [(rawRelabelUnl R k).isLeading_iff, R.isLeading_iff, hgh, ← hbeta]; rfl
  obtain ⟨hi, hl⟩ := improper_last_props (fun i ↦ (hbeta (.inl (castLabSucc i))).trans
    (congrArg R.beta (relabelIso_inl_castLabSucc R k i))) hlead_old himp_last
  exact ⟨hi, hdeg, hl⟩

end AddLeafAndRelabel

end Papers.arxiv_1905_02083

end

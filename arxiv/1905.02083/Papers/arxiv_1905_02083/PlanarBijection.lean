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

public import Papers.arxiv_1905_02083.PlanarBijectionStep
public import Papers.arxiv_1905_02083.CanonicalPlanar
public import Papers.arxiv_1905_02083.Polynomials
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Bijection Between Cayley Trees and Planar Trees

This module completes Section 5 of Lucas Randazzo, *"Arboretum for a generalization of Ramanujan
polynomials"* (`arXiv:1905.02083v1`), defining the subset-level operations $\zeta(S, T)$ and
$\zeta^{-1}(S, U)$, constructing the canonical planar tree partition
$\{Z(T) \mid T \in \mathcal{C}_n\}$ of $\mathcal{O}_n$, and proving Proposition 5.1 bijectively.

## Main declarations

- `zeta`, `zetaInv`, `PlanarTree.zeta`, `PlanarTree.zetaInv`: subset-level operations
  $\zeta(S, t)$ and $\zeta^{-1}(S, u)$ with `zeta_insert_of_notMem`, `zetaInv_insert_of_notMem`,
  statistic laws (`eld_zeta`, `impe_zeta`, `eld_zetaInv`, `impe_zetaInv`), and two-sided inverses
  (`zetaInv_zeta`, `zeta_zetaInv`).
- `canonPlanar`, `zetaPartitionSet`, `zetaPartitionSetEquivPowerset`, `planarTreeEquivCayleySigma`:
  canonical planar tree $R(T)$, partition cells $Z(T)$, fiber and global equivalences, and the
  partition theorems `exists_cayleyTree_zetaInv_eldVerts`, `existsUnique_mem_zetaPartitionSet`,
  `pairwiseDisjoint_zetaPartitionSet`, and `biUnion_zetaPartitionSet_eq_univ`.
- `eq_zetacn_zpow`, `eq_zetacn_succ`, `eq_zetacn`, `prop_capla_of_one_le`, `prop_capla`,
  `prop_capla_shifted`, `bind₁_cayleyRamanujanSum`, `bind₁_planarRamanujanSum`: per-cell binomial
  identities (Eq. (14) in integer-exponent Laurent/unit form and cleared polynomial
  forms), Proposition 5.1 (Eq. (13)), its index-shifted form, and the
  change-of-variables evaluations relating $R_n$ and $Q_n$.

## Source correspondence

- `greg.tex` (Section 5, lines 428–496):
  - `\zeta(S, T)`, `\zeta^{-1}(S, T)`: `zeta`, `zetaInv`, `PlanarTree.zeta`, `PlanarTree.zetaInv`.
  - `\repr(T)`, `Z(T)`: `canonPlanar`, `zetaPartitionSet`, `zetaPartitionSetEquivPowerset`,
    `planarTreeEquivCayleySigma`.
  - Eq. (14), Proposition 5.1 (Eq. (13)), shifted formula, and
    change-of-variables remark: `eq_zetacn_zpow`, `eq_zetacn_succ`, `eq_zetacn`, `prop_capla`,
    `prop_capla_of_one_le`, `prop_capla_shifted`, `bind₁_cayleyRamanujanSum`,
    `bind₁_planarRamanujanSum`.

## Formalization notes

None. Note that in the shifted formula following Proposition 5.1, both sides carry an extra
factor of $z^1$ relative to $n - 1$, so the equality holds verbatim for all $n \ge 2$
(`prop_capla_shifted`).
-/

public section

namespace Papers.arxiv_1905_02083

open MvPolynomial

/-! ### 1. Subset Operations $\zeta(S, T)$ and $\zeta^{-1}(S, U)$ -/

section SubsetZeta

/-- Subset-level operation $\zeta(S, t) = (\circ_{a \in S} \zeta_a)(t)$ on `OrderedTree ℕ`,
defined by folding `zetaAt` over `S` sorted in increasing order. -/
def zeta (S : Finset ℕ) (t : OrderedTree ℕ) : OrderedTree ℕ :=
  (S.sort (· ≤ ·)).foldr zetaAt t

/-- Subset-level inverse $\zeta^{-1}(S, u) = (\circ_{a \in S} \zeta_a^{-1})(u)$ on
`OrderedTree ℕ`, defined by folding `zetaInvAt` over `S` sorted in increasing order. -/
def zetaInv (S : Finset ℕ) (u : OrderedTree ℕ) : OrderedTree ℕ :=
  (S.sort (· ≤ ·)).foldr zetaInvAt u

/-- Definitional characterization of `zeta`. -/
theorem zeta_def (S : Finset ℕ) (t : OrderedTree ℕ) :
    zeta S t = (S.sort (· ≤ ·)).foldr zetaAt t := by rfl

/-- Definitional characterization of `zetaInv`. -/
theorem zetaInv_def (S : Finset ℕ) (u : OrderedTree ℕ) :
    zetaInv S u = (S.sort (· ≤ ·)).foldr zetaInvAt u := by rfl

@[simp, grind =] theorem zeta_empty (t : OrderedTree ℕ) : zeta ∅ t = t := by
  simp [zeta_def]

@[simp, grind =] theorem zeta_singleton (a : ℕ) (t : OrderedTree ℕ) :
    zeta {a} t = zetaAt a t := by
  simp [zeta_def]

@[simp, grind =] theorem zetaInv_empty (u : OrderedTree ℕ) : zetaInv ∅ u = u := by
  simp [zetaInv_def]

@[simp, grind =] theorem zetaInv_singleton (a : ℕ) (u : OrderedTree ℕ) :
    zetaInv {a} u = zetaInvAt a u := by
  simp [zetaInv_def]

private theorem label_foldr_zetaAt :
    ∀ (l : List ℕ) (t : OrderedTree ℕ), (l.foldr zetaAt t).label = t.label
  | [], _ => rfl
  | a :: l, t => by rw [List.foldr_cons, label_zetaAt, label_foldr_zetaAt l t]

private theorem label_foldr_zetaInvAt :
    ∀ (l : List ℕ) (u : OrderedTree ℕ), (l.foldr zetaInvAt u).label = u.label
  | [], _ => rfl
  | a :: l, u => by rw [List.foldr_cons, label_zetaInvAt, label_foldr_zetaInvAt l u]

@[simp, grind =] theorem label_zeta (S : Finset ℕ) (t : OrderedTree ℕ) :
    (zeta S t).label = t.label :=
  label_foldr_zetaAt _ t

@[simp, grind =] theorem label_zetaInv (S : Finset ℕ) (u : OrderedTree ℕ) :
    (zetaInv S u).label = u.label :=
  label_foldr_zetaInvAt _ u

private theorem isDistinctLabels_zetaAt_all {t : OrderedTree ℕ} (hd : t.IsDistinctLabels)
    (a : ℕ) : (zetaAt a t).IsDistinctLabels := by
  by_cases h : a ∈ youngVerts t ∧ a ∈ imppVerts t
  · exact isDistinctLabels_zetaAt hd h.1 h.2
  · rwa [zetaAt_eq_self_of_notMem_inter hd (not_and_or.mp h)]

private theorem vertexFinset_zetaAt_all {t : OrderedTree ℕ} (hd : t.IsDistinctLabels)
    (a : ℕ) : (zetaAt a t).vertexFinset = t.vertexFinset := by
  by_cases h : a ∈ youngVerts t ∧ a ∈ imppVerts t
  · exact vertexFinset_zetaAt hd h.1 h.2
  · rw [zetaAt_eq_self_of_notMem_inter hd (not_and_or.mp h)]

private theorem youngRoot_zetaAt_all {t : OrderedTree ℕ} (hd : t.IsDistinctLabels)
    (a : ℕ) : youngRoot (zetaAt a t) = youngRoot t := by
  by_cases h : a ∈ youngVerts t ∧ a ∈ imppVerts t
  · exact youngRoot_zetaAt hd h.1 h.2
  · rw [zetaAt_eq_self_of_notMem_inter hd (not_and_or.mp h)]

private theorem isDistinctLabels_zetaInvAt_all {u : OrderedTree ℕ} (hd : u.IsDistinctLabels)
    (a : ℕ) : (zetaInvAt a u).IsDistinctLabels := by
  by_cases h : a ∈ eldVerts u
  · exact isDistinctLabels_zetaInvAt hd h
  · rwa [zetaInvAt_eq_self_of_notMem_eld h]

private theorem vertexFinset_zetaInvAt_all {u : OrderedTree ℕ} (hd : u.IsDistinctLabels)
    (a : ℕ) : (zetaInvAt a u).vertexFinset = u.vertexFinset := by
  by_cases h : a ∈ eldVerts u
  · exact vertexFinset_zetaInvAt hd h
  · rw [zetaInvAt_eq_self_of_notMem_eld h]

private theorem youngRoot_zetaInvAt_all {u : OrderedTree ℕ} (hd : u.IsDistinctLabels)
    (a : ℕ) : youngRoot (zetaInvAt a u) = youngRoot u := by
  by_cases h : a ∈ eldVerts u
  · exact youngRoot_zetaInvAt hd h
  · rw [zetaInvAt_eq_self_of_notMem_eld h]

private theorem isDistinctLabels_foldr_zetaAt :
    ∀ (l : List ℕ) {t : OrderedTree ℕ}, t.IsDistinctLabels → (l.foldr zetaAt t).IsDistinctLabels
  | [], _, hd => hd
  | a :: l, _, hd => isDistinctLabels_zetaAt_all (isDistinctLabels_foldr_zetaAt l hd) a

private theorem isDistinctLabels_foldr_zetaInvAt :
    ∀ (l : List ℕ) {u : OrderedTree ℕ},
      u.IsDistinctLabels → (l.foldr zetaInvAt u).IsDistinctLabels
  | [], _, hd => hd
  | a :: l, _, hd => isDistinctLabels_zetaInvAt_all (isDistinctLabels_foldr_zetaInvAt l hd) a

private theorem foldr_zetaAt_perm {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂) :
    ∀ {t : OrderedTree ℕ}, t.IsDistinctLabels → l₁.foldr zetaAt t = l₂.foldr zetaAt t := by
  induction hp with
  | nil => intro _ _; rfl
  | cons x _ ih => intro _ hd; simp only [List.foldr_cons, ih hd]
  | swap x y l =>
    intro _ hd
    simp only [List.foldr_cons]
    exact zetaAt_comm (isDistinctLabels_foldr_zetaAt l hd)
  | trans _ _ ih₁ ih₂ => intro _ hd; exact (ih₁ hd).trans (ih₂ hd)

private theorem foldr_zetaInvAt_perm {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂) :
    ∀ {u : OrderedTree ℕ}, u.IsDistinctLabels → l₁.foldr zetaInvAt u = l₂.foldr zetaInvAt u := by
  induction hp with
  | nil => intro _ _; rfl
  | cons x _ ih => intro _ hd; simp only [List.foldr_cons, ih hd]
  | swap x y l =>
    intro _ hd
    simp only [List.foldr_cons]
    exact zetaInvAt_comm (isDistinctLabels_foldr_zetaInvAt l hd)
  | trans _ _ ih₁ ih₂ => intro _ hd; exact (ih₁ hd).trans (ih₂ hd)

private theorem sort_insert_perm {S : Finset ℕ} {a : ℕ} (ha : a ∉ S) :
    ((insert a S).sort (· ≤ ·)).Perm (a :: S.sort (· ≤ ·)) := by
  have h₁ : ((insert a S).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  have h₂ : (a :: S.sort (· ≤ ·)).Nodup :=
    List.nodup_cons.mpr ⟨by simp [ha], Finset.sort_nodup _ _⟩
  have hm : ∀ x, x ∈ (insert a S).sort (· ≤ ·) ↔ x ∈ a :: S.sort (· ≤ ·) := fun x ↦ by
    simp
  refine List.perm_iff_count.mpr fun x ↦ ?_
  by_cases hx : x ∈ (insert a S).sort (· ≤ ·)
  · rw [List.count_eq_one_of_mem h₁ hx, List.count_eq_one_of_mem h₂ ((hm x).mp hx)]
  · rw [List.count_eq_zero.mpr hx, List.count_eq_zero.mpr fun h ↦ hx ((hm x).mpr h)]

/-- Inserting `a ∉ S` composes `zeta S` on the left with `zetaAt a` for any distinct-label tree. -/
theorem zeta_insert_of_notMem {S : Finset ℕ} {a : ℕ} {t : OrderedTree ℕ}
    (hd : t.IsDistinctLabels) (ha : a ∉ S) :
    zeta (insert a S) t = zetaAt a (zeta S t) := by
  rw [zeta_def, zeta_def, foldr_zetaAt_perm (sort_insert_perm ha) hd, List.foldr_cons]

/-- Inserting `a ∉ S` composes `zetaInv S` on the left with `zetaInvAt a` for any distinct-label
tree. -/
theorem zetaInv_insert_of_notMem {S : Finset ℕ} {a : ℕ} {u : OrderedTree ℕ}
    (hd : u.IsDistinctLabels) (ha : a ∉ S) :
    zetaInv (insert a S) u = zetaInvAt a (zetaInv S u) := by
  rw [zetaInv_def, zetaInv_def, foldr_zetaInvAt_perm (sort_insert_perm ha) hd, List.foldr_cons]

/-- `zeta S` preserves `IsDistinctLabels` for every `S : Finset ℕ`. -/
theorem isDistinctLabels_zeta {t : OrderedTree ℕ} (hd : t.IsDistinctLabels) (S : Finset ℕ) :
    (zeta S t).IsDistinctLabels := by
  rw [zeta_def]; exact isDistinctLabels_foldr_zetaAt _ hd

/-- `zetaInv S` preserves `IsDistinctLabels` for every `S : Finset ℕ`. -/
theorem isDistinctLabels_zetaInv {u : OrderedTree ℕ} (hd : u.IsDistinctLabels) (S : Finset ℕ) :
    (zetaInv S u).IsDistinctLabels := by
  rw [zetaInv_def]; exact isDistinctLabels_foldr_zetaInvAt _ hd

/-- `zeta S` preserves `vertexFinset` on any distinct-label tree. -/
theorem vertexFinset_zeta {t : OrderedTree ℕ} (hd : t.IsDistinctLabels) (S : Finset ℕ) :
    (zeta S t).vertexFinset = t.vertexFinset := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [zeta_insert_of_notMem hd ha, vertexFinset_zetaAt_all (isDistinctLabels_zeta hd s) a, ih]

/-- `zetaInv S` preserves `vertexFinset` on any distinct-label tree. -/
theorem vertexFinset_zetaInv {u : OrderedTree ℕ} (hd : u.IsDistinctLabels) (S : Finset ℕ) :
    (zetaInv S u).vertexFinset = u.vertexFinset := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [zetaInv_insert_of_notMem hd ha,
      vertexFinset_zetaInvAt_all (isDistinctLabels_zetaInv hd s) a, ih]

/-- `zeta S` preserves `youngRoot` on any distinct-label tree. -/
theorem youngRoot_zeta {t : OrderedTree ℕ} (hd : t.IsDistinctLabels) (S : Finset ℕ) :
    youngRoot (zeta S t) = youngRoot t := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [zeta_insert_of_notMem hd ha, youngRoot_zetaAt_all (isDistinctLabels_zeta hd s) a, ih]

/-- `zetaInv S` preserves `youngRoot` on any distinct-label tree. -/
theorem youngRoot_zetaInv {u : OrderedTree ℕ} (hd : u.IsDistinctLabels) (S : Finset ℕ) :
    youngRoot (zetaInv S u) = youngRoot u := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [zetaInv_insert_of_notMem hd ha,
      youngRoot_zetaInvAt_all (isDistinctLabels_zetaInv hd s) a, ih]

private theorem zetaAt_zeta_comm {t : OrderedTree ℕ} (hd : t.IsDistinctLabels)
    (a : ℕ) (S : Finset ℕ) : zetaAt a (zeta S t) = zeta S (zetaAt a t) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [zeta_insert_of_notMem hd hb, zeta_insert_of_notMem (isDistinctLabels_zetaAt_all hd a) hb,
      zetaAt_comm (isDistinctLabels_zeta hd s), ih]

private theorem zetaInvAt_zetaInv_comm {u : OrderedTree ℕ} (hd : u.IsDistinctLabels)
    (a : ℕ) (S : Finset ℕ) : zetaInvAt a (zetaInv S u) = zetaInv S (zetaInvAt a u) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [zetaInv_insert_of_notMem hd hb,
      zetaInv_insert_of_notMem (isDistinctLabels_zetaInvAt_all hd a) hb,
      zetaInvAt_comm (isDistinctLabels_zetaInv hd s), ih]

/-- Master subset-level invariants for `zeta S t` when `S ⊆ youngVerts t ∩ imppVerts t`. -/
theorem zeta_subset_invariants {t : OrderedTree ℕ} {S : Finset ℕ} (hd : t.IsDistinctLabels)
    (hS : S ⊆ youngVerts t ∩ imppVerts t) :
    eldVerts (zeta S t) = eldVerts t ∪ S ∧
    eld (zeta S t) = eld t + S.card ∧
    impe (zeta S t) + S.card = impe t ∧
    youngVerts (zeta S t) = youngVerts t \ S ∧
    (∀ x, x ∉ S → (x ∈ imppVerts (zeta S t) ↔ x ∈ imppVerts t)) ∧
    zetaInv S (zeta S t) = t := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : s ⊆ youngVerts t ∩ imppVerts t :=
      (Finset.subset_insert a s).trans hS
    have ha_mem := Finset.mem_inter.mp (hS (Finset.mem_insert_self a s))
    obtain ⟨ih_eV, ih_eld, ih_impe, ih_yV, ih_impp, ih_inv⟩ := ih hs
    have hd_s : (zeta s t).IsDistinctLabels := isDistinctLabels_zeta hd s
    have ha_Y : a ∈ youngVerts (zeta s t) := by
      rw [ih_yV]; exact Finset.mem_sdiff.mpr ⟨ha_mem.1, ha⟩
    have ha_I : a ∈ imppVerts (zeta s t) := (ih_impp a ha).mpr ha_mem.2
    rw [zeta_insert_of_notMem hd ha, Finset.card_insert_of_notMem ha]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eldVerts_zetaAt hd_s ha_Y ha_I, ih_eV, Finset.insert_eq, Finset.insert_eq]
      ac_rfl
    · rw [eld_zetaAt hd_s ha_Y ha_I, ih_eld]; omega
    · have h1 := impe_zetaAt hd_s ha_Y ha_I; omega
    · rw [youngVerts_zetaAt hd_s ha_Y ha_I, ih_yV]
      ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]; tauto
    · intro x hx
      have hxa : x ≠ a := fun h ↦ hx (h ▸ Finset.mem_insert_self a s)
      have hxs : x ∉ s := fun h ↦ hx (Finset.mem_insert_of_mem h)
      have her := congrArg (x ∈ ·) (erase_imppVerts_zetaAt hd_s ha_Y ha_I)
      simp only [Finset.mem_erase, ne_eq, hxa, not_false_eq_true, true_and] at her
      exact (eq_iff_iff.mp her).trans (ih_impp x hxs)
    · rw [zetaInv_insert_of_notMem (isDistinctLabels_zetaAt hd_s ha_Y ha_I) ha,
        zetaInvAt_zetaInv_comm (isDistinctLabels_zetaAt hd_s ha_Y ha_I) a s,
        zetaInvAt_zetaAt hd_s ha_Y ha_I, ih_inv]

/-- When `S ⊆ youngVerts t ∩ imppVerts t`, `eldVerts (zeta S t) = eldVerts t ∪ S`. -/
theorem eldVerts_zeta {t : OrderedTree ℕ} {S : Finset ℕ} (hd : t.IsDistinctLabels)
    (hS : S ⊆ youngVerts t ∩ imppVerts t) : eldVerts (zeta S t) = eldVerts t ∪ S :=
  (zeta_subset_invariants hd hS).1

/-- When `S ⊆ youngVerts t ∩ imppVerts t`, `eld (zeta S t) = eld t + S.card`. -/
theorem eld_zeta {t : OrderedTree ℕ} {S : Finset ℕ} (hd : t.IsDistinctLabels)
    (hS : S ⊆ youngVerts t ∩ imppVerts t) : eld (zeta S t) = eld t + S.card :=
  (zeta_subset_invariants hd hS).2.1

/-- When `S ⊆ youngVerts t ∩ imppVerts t`, `impe (zeta S t) + S.card = impe t`. -/
theorem impe_zeta {t : OrderedTree ℕ} {S : Finset ℕ} (hd : t.IsDistinctLabels)
    (hS : S ⊆ youngVerts t ∩ imppVerts t) : impe (zeta S t) + S.card = impe t :=
  (zeta_subset_invariants hd hS).2.2.1

/-- When `S ⊆ youngVerts t ∩ imppVerts t`, `zeta S` preserves `impe + eld`. -/
theorem impe_add_eld_zeta {t : OrderedTree ℕ} {S : Finset ℕ} (hd : t.IsDistinctLabels)
    (hS : S ⊆ youngVerts t ∩ imppVerts t) :
    impe (zeta S t) + eld (zeta S t) = impe t + eld t := by
  have h1 := eld_zeta hd hS; have h2 := impe_zeta hd hS; omega

/-- Left inverse: `zetaInv S (zeta S t) = t` when `S ⊆ youngVerts t ∩ imppVerts t`. -/
theorem zetaInv_zeta {t : OrderedTree ℕ} {S : Finset ℕ} (hd : t.IsDistinctLabels)
    (hS : S ⊆ youngVerts t ∩ imppVerts t) : zetaInv S (zeta S t) = t :=
  (zeta_subset_invariants hd hS).2.2.2.2.2

/-- Master subset-level invariants for `zetaInv S u` when `S ⊆ eldVerts u`. -/
theorem zetaInv_subset_invariants {u : OrderedTree ℕ} {S : Finset ℕ} (hd : u.IsDistinctLabels)
    (hS : S ⊆ eldVerts u) :
    eldVerts (zetaInv S u) = eldVerts u \ S ∧
    eld (zetaInv S u) + S.card = eld u ∧
    impe (zetaInv S u) = impe u + S.card ∧
    youngVerts (zetaInv S u) = youngVerts u ∪ S ∧
    S ⊆ imppVerts (zetaInv S u) ∧
    zeta S (zetaInv S u) = u := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : s ⊆ eldVerts u := (Finset.subset_insert a s).trans hS
    have ha_mem : a ∈ eldVerts u := hS (Finset.mem_insert_self a s)
    obtain ⟨ih_eV, ih_eld, ih_impe, ih_yV, ih_impp, ih_inv⟩ := ih hs
    have hd_s : (zetaInv s u).IsDistinctLabels := isDistinctLabels_zetaInv hd s
    have ha_E : a ∈ eldVerts (zetaInv s u) := by
      rw [ih_eV]; exact Finset.mem_sdiff.mpr ⟨ha_mem, ha⟩
    have hst := zetaInvAt_step_package hd_s ha_E
    rw [zetaInv_insert_of_notMem hd ha, Finset.card_insert_of_notMem ha]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eldVerts_zetaInvAt hd_s ha_E, ih_eV]
      ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]; tauto
    · have h1 := eld_zetaInvAt hd_s ha_E; omega
    · rw [impe_zetaInvAt hd_s ha_E, ih_impe]; omega
    · rw [youngVerts_zetaInvAt hd_s ha_E, ih_yV, Finset.insert_eq, Finset.insert_eq]
      ac_rfl
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact hst.2.2.2.2.2.2.2.2.2.2.1
      · have hxa : x ≠ a := fun h ↦ ha (h ▸ hxs)
        have hmem : x ∈ (imppVerts (zetaInv s u)).erase a :=
          Finset.mem_erase.mpr ⟨hxa, ih_impp hxs⟩
        rw [← erase_imppVerts_zetaInvAt hd_s ha_E] at hmem
        exact Finset.mem_of_mem_erase hmem
    · rw [zeta_insert_of_notMem (isDistinctLabels_zetaInvAt hd_s ha_E) ha,
        zetaAt_zeta_comm (isDistinctLabels_zetaInvAt hd_s ha_E) a s,
        zetaAt_zetaInvAt hd_s ha_E, ih_inv]

/-- When `S ⊆ eldVerts u`, `eld (zetaInv S u) + S.card = eld u`. -/
theorem eld_zetaInv {u : OrderedTree ℕ} {S : Finset ℕ} (hd : u.IsDistinctLabels)
    (hS : S ⊆ eldVerts u) : eld (zetaInv S u) + S.card = eld u :=
  (zetaInv_subset_invariants hd hS).2.1

/-- When `S ⊆ eldVerts u`, `impe (zetaInv S u) = impe u + S.card`. -/
theorem impe_zetaInv {u : OrderedTree ℕ} {S : Finset ℕ} (hd : u.IsDistinctLabels)
    (hS : S ⊆ eldVerts u) : impe (zetaInv S u) = impe u + S.card :=
  (zetaInv_subset_invariants hd hS).2.2.1

/-- Right inverse: `zeta S (zetaInv S u) = u` when `S ⊆ eldVerts u`. -/
theorem zeta_zetaInv {u : OrderedTree ℕ} {S : Finset ℕ} (hd : u.IsDistinctLabels)
    (hS : S ⊆ eldVerts u) : zeta S (zetaInv S u) = u :=
  (zetaInv_subset_invariants hd hS).2.2.2.2.2

/-- Applying `zetaInv (eldVerts u) u` eliminates all elder vertices (`eld = 0`). -/
theorem eld_zetaInv_eldVerts {u : OrderedTree ℕ} (hd : u.IsDistinctLabels) :
    eld (zetaInv (eldVerts u) u) = 0 := by
  have h1 := eld_zetaInv hd Finset.Subset.rfl
  have h2 := card_eldVerts hd
  omega

/-- Applying `zetaInv (eldVerts u) u` turns every former elder vertex into an improper parent. -/
theorem eldVerts_subset_imppVerts_zetaInv {u : OrderedTree ℕ} (hd : u.IsDistinctLabels) :
    eldVerts u ⊆ imppVerts (zetaInv (eldVerts u) u) :=
  (zetaInv_subset_invariants hd Finset.Subset.rfl).2.2.2.2.1

/-- Right inverse at `S = eldVerts u`: `zeta (eldVerts u) (zetaInv (eldVerts u) u) = u`. -/
theorem zeta_eldVerts_zetaInv {u : OrderedTree ℕ} (hd : u.IsDistinctLabels) :
    zeta (eldVerts u) (zetaInv (eldVerts u) u) = u :=
  zeta_zetaInv hd Finset.Subset.rfl

/-- Lift of `zeta S` to `PlanarTree n`. -/
def PlanarTree.zeta {n : ℕ} (S : Finset ℕ) (t : PlanarTree n) : PlanarTree n :=
  ⟨Papers.arxiv_1905_02083.zeta S t.1,
    by rw [label_zeta, t.2.1],
    isDistinctLabels_zeta t.2.2.1 S,
    by rw [vertexFinset_zeta t.2.2.1 S, t.2.2.2]⟩

/-- Lift of `zetaInv S` to `PlanarTree n`. -/
def PlanarTree.zetaInv {n : ℕ} (S : Finset ℕ) (u : PlanarTree n) : PlanarTree n :=
  ⟨Papers.arxiv_1905_02083.zetaInv S u.1,
    by rw [label_zetaInv, u.2.1],
    isDistinctLabels_zetaInv u.2.2.1 S,
    by rw [vertexFinset_zetaInv u.2.2.1 S, u.2.2.2]⟩

@[simp, grind =] theorem PlanarTree.zeta_val {n : ℕ} (S : Finset ℕ) (t : PlanarTree n) :
    (PlanarTree.zeta S t).1 = Papers.arxiv_1905_02083.zeta S t.1 := by rfl

@[simp, grind =] theorem PlanarTree.zetaInv_val {n : ℕ} (S : Finset ℕ) (u : PlanarTree n) :
    (PlanarTree.zetaInv S u).1 = Papers.arxiv_1905_02083.zetaInv S u.1 := by rfl

/-- When `t : PlanarTree n` has `eld t.1 = 0`, every improper parent of `t` is a non-root younger
vertex (`imppVerts t.1 ⊆ youngVerts t.1`). -/
theorem imppVerts_subset_youngVerts_of_eld_eq_zero {n : ℕ} {t : PlanarTree n}
    (he : eld t.1 = 0) : imppVerts t.1 ⊆ youngVerts t.1 := by
  have he_empty := eldVerts_eq_empty_of_eld_eq_zero t.2.2.1 he
  have hunion := eldVerts_union_youngVerts t.2.2.1
  rw [he_empty, Finset.empty_union, t.2.1] at hunion
  rw [hunion]
  intro x hx
  exact Finset.mem_erase.mpr ⟨fun hEq ↦ notMem_imppVerts_root_of_planar t (hEq ▸ hx),
    imppVerts_subset_vertexFinset t.1 hx⟩

end SubsetZeta

/-! ### 2. Canonical Planar Trees, Partition Cells $Z(T)$, and Bijections -/

section Partition

/-- Canonical planar tree $R(T) \in \mathcal{O}_n$ of a Cayley tree $T \in \mathcal{C}_n$,
having `eld = 0` and preserving `degRoot`, `impe`, and `impp`. -/
noncomputable def canonPlanar {n : ℕ} (T : CayleyTree n) : PlanarTree n :=
  (cayleyTreeEquivCanonPlanar T).1

/-- Definitional characterization of `canonPlanar`. -/
theorem canonPlanar_def {n : ℕ} (T : CayleyTree n) :
    canonPlanar T = (cayleyTreeEquivCanonPlanar T).1 := by rfl

@[simp, grind =] theorem eld_canonPlanar {n : ℕ} (T : CayleyTree n) :
    eld (canonPlanar T).1 = 0 :=
  (cayleyTreeEquivCanonPlanar T).2

@[simp, grind =] theorem eldVerts_canonPlanar {n : ℕ} (T : CayleyTree n) :
    eldVerts (canonPlanar T).1 = ∅ :=
  eldVerts_eq_empty_of_eld_eq_zero (canonPlanar T).2.2.1 (eld_canonPlanar T)

@[simp, grind =] theorem youngRoot_canonPlanar {n : ℕ} (T : CayleyTree n) :
    youngRoot (canonPlanar T).1 = T.degRoot :=
  youngRoot_cayleyTreeEquivCanonPlanar T

@[simp, grind =] theorem impe_canonPlanar {n : ℕ} (T : CayleyTree n) :
    impe (canonPlanar T).1 = T.impe :=
  impe_cayleyTreeEquivCanonPlanar T

@[simp, grind =] theorem impp_canonPlanar {n : ℕ} (T : CayleyTree n) :
    impp (canonPlanar T).1 = T.impp :=
  impp_cayleyTreeEquivCanonPlanar T

@[simp, grind =] theorem card_imppVerts_canonPlanar {n : ℕ} (T : CayleyTree n) :
    (imppVerts (canonPlanar T).1).card = T.impp := by
  rw [card_imppVerts (canonPlanar T).2.2.1, impp_canonPlanar]

/-- `canonPlanar` is injective on `CayleyTree n`. -/
theorem canonPlanar_injective {n : ℕ} : Function.Injective (@canonPlanar n) :=
  fun _ _ h ↦ cayleyTreeEquivCanonPlanar.injective (Subtype.ext h)

/-- Every subset `S ⊆ imppVerts (canonPlanar T).1` lies in
`youngVerts (canonPlanar T).1 ∩ imppVerts (canonPlanar T).1`. -/
theorem subset_young_inter_impp_canonPlanar {n : ℕ} {T : CayleyTree n} {S : Finset ℕ}
    (hS : S ⊆ imppVerts (canonPlanar T).1) :
    S ⊆ youngVerts (canonPlanar T).1 ∩ imppVerts (canonPlanar T).1 :=
  Finset.subset_inter (hS.trans (imppVerts_subset_youngVerts_of_eld_eq_zero (eld_canonPlanar T))) hS

/-- Partition cell $Z(T) = \{\zeta(S, R(T)) \mid S \subseteq \mathrm{impp}(R(T))\} \subseteq
\mathcal{O}_n$ associated to a Cayley tree $T \in \mathcal{C}_n$. -/
noncomputable def zetaPartitionSet {n : ℕ} (T : CayleyTree n) : Finset (PlanarTree n) :=
  (imppVerts (canonPlanar T).1).powerset.image fun S ↦ PlanarTree.zeta S (canonPlanar T)

/-- Definitional characterization of `zetaPartitionSet`. -/
theorem zetaPartitionSet_def {n : ℕ} (T : CayleyTree n) :
    zetaPartitionSet T =
      (imppVerts (canonPlanar T).1).powerset.image fun S ↦ PlanarTree.zeta S (canonPlanar T) := by
  rfl

@[simp] theorem mem_zetaPartitionSet_iff {n : ℕ} {T : CayleyTree n} {U : PlanarTree n} :
    U ∈ zetaPartitionSet T ↔
      ∃ S ⊆ imppVerts (canonPlanar T).1, PlanarTree.zeta S (canonPlanar T) = U := by
  simp [zetaPartitionSet_def]

/-- For `S ⊆ imppVerts (canonPlanar T).1`, `eldVerts (zeta S (canonPlanar T).1) = S`. -/
theorem eldVerts_zeta_canonPlanar {n : ℕ} {T : CayleyTree n} {S : Finset ℕ}
    (hS : S ⊆ imppVerts (canonPlanar T).1) :
    eldVerts (zeta S (canonPlanar T).1) = S := by
  rw [eldVerts_zeta (canonPlanar T).2.2.1 (subset_young_inter_impp_canonPlanar hS),
    eldVerts_canonPlanar, Finset.empty_union]

/-- On `(imppVerts (canonPlanar T).1).powerset`, `PlanarTree.zeta · (canonPlanar T)` is
injective. -/
theorem injOn_zeta_canonPlanar {n : ℕ} (T : CayleyTree n) :
    Set.InjOn (fun S ↦ PlanarTree.zeta S (canonPlanar T))
      ((imppVerts (canonPlanar T).1).powerset : Set (Finset ℕ)) := by
  intro S₁ hS₁ S₂ hS₂ hEq
  have h1 := eldVerts_zeta_canonPlanar (Finset.mem_powerset.mp hS₁)
  have h2 := eldVerts_zeta_canonPlanar (Finset.mem_powerset.mp hS₂)
  have hval : zeta S₁ (canonPlanar T).1 = zeta S₂ (canonPlanar T).1 := congrArg Subtype.val hEq
  rw [← h1, ← h2, hval]

/-- Fundamental membership characterization: `U ∈ zetaPartitionSet T` iff reversing all elder
vertices of `U` yields `canonPlanar T`. -/
theorem mem_zetaPartitionSet_iff_zetaInv_eq {n : ℕ} {T : CayleyTree n} {U : PlanarTree n} :
    U ∈ zetaPartitionSet T ↔ zetaInv (eldVerts U.1) U.1 = (canonPlanar T).1 := by
  rw [mem_zetaPartitionSet_iff]
  constructor
  · rintro ⟨S, hS, rfl⟩
    rw [PlanarTree.zeta_val, eldVerts_zeta_canonPlanar hS,
      zetaInv_zeta (canonPlanar T).2.2.1 (subset_young_inter_impp_canonPlanar hS)]
  · intro hEq
    refine ⟨eldVerts U.1, ?_, Subtype.ext ?_⟩
    · rw [← hEq]; exact eldVerts_subset_imppVerts_zetaInv U.2.2.1
    · rw [PlanarTree.zeta_val, ← hEq, zeta_eldVerts_zetaInv U.2.2.1]

/-- Cardinality of the partition cell `Z(T)` equals `2 ^ T.impp`. -/
@[simp] theorem card_zetaPartitionSet {n : ℕ} (T : CayleyTree n) :
    (zetaPartitionSet T).card = 2 ^ T.impp := by
  rw [zetaPartitionSet_def, Finset.card_image_of_injOn (injOn_zeta_canonPlanar T),
    Finset.card_powerset, card_imppVerts_canonPlanar]

/-- Explicit fiber bijection between `(imppVerts (canonPlanar T).1).powerset` and
`zetaPartitionSet T`. -/
noncomputable def zetaPartitionSetEquivPowerset {n : ℕ} (T : CayleyTree n) :
    (imppVerts (canonPlanar T).1).powerset ≃ zetaPartitionSet T where
  toFun S := ⟨PlanarTree.zeta S.1 (canonPlanar T),
    mem_zetaPartitionSet_iff.mpr ⟨S.1, Finset.mem_powerset.mp S.2, rfl⟩⟩
  invFun U := ⟨eldVerts U.1.1, Finset.mem_powerset.mpr <| by
    rw [← mem_zetaPartitionSet_iff_zetaInv_eq.mp U.2]
    exact eldVerts_subset_imppVerts_zetaInv U.1.2.2.1⟩
  left_inv S := Subtype.ext (eldVerts_zeta_canonPlanar (Finset.mem_powerset.mp S.2))
  right_inv U := Subtype.ext (Subtype.ext <| by
    have hInv : zetaInv (eldVerts U.1.1) U.1.1 = (canonPlanar T).1 :=
      mem_zetaPartitionSet_iff_zetaInv_eq.mp U.2
    change zeta (eldVerts U.1.1) (canonPlanar T).1 = U.1.1
    rw [← hInv, zeta_eldVerts_zetaInv U.1.2.2.1])

/-- For every planar tree $U \in \mathcal{O}_n$, there exists a unique Cayley tree
$T \in \mathcal{C}_n$ such that $\zeta^{-1}(\mathrm{eld}(U), U) = R(T)$. -/
theorem exists_cayleyTree_zetaInv_eldVerts {n : ℕ} (U : PlanarTree n) :
    ∃! T : CayleyTree n, zetaInv (eldVerts U.1) U.1 = (canonPlanar T).1 := by
  let W : {t : PlanarTree n // eld t.1 = 0} :=
    ⟨PlanarTree.zetaInv (eldVerts U.1) U, eld_zetaInv_eldVerts U.2.2.1⟩
  refine ⟨cayleyTreeEquivCanonPlanar.symm W, ?_, fun T hT ↦ ?_⟩
  · change (PlanarTree.zetaInv (eldVerts U.1) U).1 =
      (cayleyTreeEquivCanonPlanar (cayleyTreeEquivCanonPlanar.symm W)).1.1
    rw [cayleyTreeEquivCanonPlanar.apply_symm_apply]
  · apply cayleyTreeEquivCanonPlanar.injective
    rw [cayleyTreeEquivCanonPlanar.apply_symm_apply]
    exact Subtype.ext (Subtype.ext hT.symm)

/-- Every planar tree $U \in \mathcal{O}_n$ belongs to `zetaPartitionSet T` for a unique Cayley
tree $T \in \mathcal{C}_n$. -/
theorem existsUnique_mem_zetaPartitionSet {n : ℕ} (U : PlanarTree n) :
    ∃! T : CayleyTree n, U ∈ zetaPartitionSet T := by
  simpa only [mem_zetaPartitionSet_iff_zetaInv_eq] using exists_cayleyTree_zetaInv_eldVerts U

/-- Distinct Cayley trees have disjoint `zetaPartitionSet` cells. -/
theorem pairwiseDisjoint_zetaPartitionSet (n : ℕ) :
    (Set.univ : Set (CayleyTree n)).PairwiseDisjoint (@zetaPartitionSet n) := by
  intro T₁ _ T₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro U hU₁ hU₂
  exact hne ((existsUnique_mem_zetaPartitionSet U).unique hU₁ hU₂)

/-- The cells $\{Z(T) \mid T \in \mathcal{C}_n\}$ partition all of `PlanarTree n`. -/
theorem biUnion_zetaPartitionSet_eq_univ (n : ℕ) :
    Finset.univ.biUnion (@zetaPartitionSet n) = Finset.univ := by
  ext U
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact (existsUnique_mem_zetaPartitionSet U).exists

private theorem sigma_subtype_ext {α β : Type*} {P : α → β → Prop}
    {p₁ p₂ : Σ a : α, {b : β // P a b}} (ha : p₁.1 = p₂.1) (hb : p₁.2.1 = p₂.2.1) :
    p₁ = p₂ := by
  rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
  dsimp only at ha hb
  subst ha
  exact congrArg (Sigma.mk a₁) (Subtype.ext hb)

/-- Global bijection $\mathcal{O}_n \simeq \bigsqcup_{T \in \mathcal{C}_n} 2^{\mathrm{impp}(R(T))}$
between planar trees and pairs `(T, S)` with `S ⊆ imppVerts (canonPlanar T).1`. -/
noncomputable def planarTreeEquivCayleySigma (n : ℕ) :
    PlanarTree n ≃ Σ T : CayleyTree n, {S : Finset ℕ // S ⊆ imppVerts (canonPlanar T).1} where
  toFun U :=
    let W : {t : PlanarTree n // eld t.1 = 0} :=
      ⟨PlanarTree.zetaInv (eldVerts U.1) U, eld_zetaInv_eldVerts U.2.2.1⟩
    ⟨cayleyTreeEquivCanonPlanar.symm W, ⟨eldVerts U.1, by
      have hW : (canonPlanar (cayleyTreeEquivCanonPlanar.symm W)).1 =
          zetaInv (eldVerts U.1) U.1 := by
        change (cayleyTreeEquivCanonPlanar (cayleyTreeEquivCanonPlanar.symm W)).1.1 = _
        rw [cayleyTreeEquivCanonPlanar.apply_symm_apply]; rfl
      rw [hW]; exact eldVerts_subset_imppVerts_zetaInv U.2.2.1⟩⟩
  invFun p := PlanarTree.zeta p.2.1 (canonPlanar p.1)
  left_inv U := Subtype.ext <| by
    let W : {t : PlanarTree n // eld t.1 = 0} :=
      ⟨PlanarTree.zetaInv (eldVerts U.1) U, eld_zetaInv_eldVerts U.2.2.1⟩
    change zeta (eldVerts U.1) (canonPlanar (cayleyTreeEquivCanonPlanar.symm W)).1 = U.1
    have hW : (canonPlanar (cayleyTreeEquivCanonPlanar.symm W)).1 =
        zetaInv (eldVerts U.1) U.1 := by
      change (cayleyTreeEquivCanonPlanar (cayleyTreeEquivCanonPlanar.symm W)).1.1 = _
      rw [cayleyTreeEquivCanonPlanar.apply_symm_apply]; rfl
    rw [hW, zeta_eldVerts_zetaInv U.2.2.1]
  right_inv := fun ⟨T, ⟨S, hS⟩⟩ ↦ by
    have hZ : PlanarTree.zeta S (canonPlanar T) ∈ zetaPartitionSet T :=
      mem_zetaPartitionSet_iff.mpr ⟨S, hS, rfl⟩
    have hInv := mem_zetaPartitionSet_iff_zetaInv_eq.mp hZ
    refine sigma_subtype_ext ?_ (eldVerts_zeta_canonPlanar hS)
    apply cayleyTreeEquivCanonPlanar.injective
    change cayleyTreeEquivCanonPlanar (cayleyTreeEquivCanonPlanar.symm _) = _
    rw [cayleyTreeEquivCanonPlanar.apply_symm_apply]
    exact Subtype.ext (Subtype.ext hInv)

/-- Enumerative corollary of `planarTreeEquivCayleySigma`:
$|\mathcal{O}_n| = \sum_{T \in \mathcal{C}_n} 2^{\mathrm{impp}(T)}$. -/
theorem card_planarTree_eq_sum_cayleyTree (n : ℕ) :
    Fintype.card (PlanarTree n) = ∑ T : CayleyTree n, 2 ^ T.impp := by
  classical
  rw [← Finset.card_univ, ← biUnion_zetaPartitionSet_eq_univ n,
    Finset.card_biUnion (fun T₁ _ T₂ _ hne ↦
      pairwiseDisjoint_zetaPartitionSet n (Set.mem_univ T₁) (Set.mem_univ T₂) hne)]
  exact Finset.sum_congr rfl fun T _ ↦ card_zetaPartitionSet T

end Partition

/-! ### 3. Bounds & Polynomial Identities (Eq. (14), Proposition 5.1) -/

section PolynomialIdentities

/-- Every Cayley tree of size `n + 1 ≥ 2` has root degree at least `1`. -/
theorem CayleyTree.one_le_degRoot {n : ℕ} (hn : 1 ≤ n) (T : CayleyTree (n + 1)) :
    1 ≤ T.degRoot := by
  rw [← youngRoot_canonPlanar]
  exact PlanarTree.one_le_youngRoot hn (canonPlanar T)

/-- In any Cayley tree of size `n + 1`, `T.degRoot + T.impe ≤ n`. -/
theorem CayleyTree.degRoot_add_impe_le {n : ℕ} (T : CayleyTree (n + 1)) :
    T.degRoot + T.impe ≤ n := by
  have h := PlanarTree.youngRoot_add_eld_add_impe_le (canonPlanar T)
  rw [youngRoot_canonPlanar, eld_canonPlanar, impe_canonPlanar] at h
  omega

/-- Non-underflow bound for `T.lead - T.degRoot - 1`: in any `T : CayleyTree (n + 1)`,
`T.degRoot + 1 ≤ T.lead`. -/
theorem CayleyTree.degRoot_add_one_le_lead {n : ℕ} (T : CayleyTree (n + 1)) :
    T.degRoot + 1 ≤ T.lead := by
  have h1 := T.lead_eq_sub_impe
  have h2 := T.degRoot_add_impe_le
  omega

/-- Explicit exponent simplification `T.lead - T.degRoot - 1 = n - T.impe - T.degRoot` on
`CayleyTree (n + 1)`. -/
theorem CayleyTree.lead_sub_degRoot_sub_one {n : ℕ} (T : CayleyTree (n + 1)) :
    T.lead - T.degRoot - 1 = n - T.impe - T.degRoot := by
  have h1 := T.lead_eq_sub_impe
  have h2 := T.degRoot_add_impe_le
  omega

/-- Every improper parent has at least one improper child, so `T.impp ≤ T.impe`. -/
theorem CayleyTree.impp_le_impe {n : ℕ} (T : CayleyTree n) : T.impp ≤ T.impe := by
  have hsub : imppVerts (canonPlanar T).1 ⊆ youngVerts (canonPlanar T).1 ∩
      imppVerts (canonPlanar T).1 := subset_young_inter_impp_canonPlanar Finset.Subset.rfl
  have himpe := impe_zeta (canonPlanar T).2.2.1 hsub
  rw [card_imppVerts_canonPlanar, impe_canonPlanar] at himpe
  omega

private theorem sum_powerset_pow_card {R : Type*} [CommSemiring R] (P : Finset ℕ) (x : R) :
    ∑ S ∈ P.powerset, x ^ S.card = (x + 1) ^ P.card := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha, pow_succ, ih]
    have h2 : ∑ t ∈ s.powerset, x ^ (insert a t).card = (∑ t ∈ s.powerset, x ^ t.card) * x := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.card_insert_of_notMem fun h ↦ ha (Finset.mem_powerset.mp ht h), pow_succ]
    rw [h2, ih]; ring

/-- Core binomial identity over the partition cell `Z(T)` in `MvPolynomial (Fin 4) ℤ`. -/
theorem zetaPartitionSet_sum_impe_eld {n : ℕ} (T : CayleyTree n) :
    (X 1 : MvPolynomial (Fin 4) ℤ) ^ impe (canonPlanar T).1 *
        (X 3 + 1) ^ impp (canonPlanar T).1 =
      ∑ U ∈ zetaPartitionSet T, X 1 ^ (impe U.1 + eld U.1) * X 3 ^ eld U.1 := by
  rw [zetaPartitionSet_def, Finset.sum_image (injOn_zeta_canonPlanar T)]
  have hcongr : ∑ S ∈ (imppVerts (canonPlanar T).1).powerset,
        (X 1 : MvPolynomial (Fin 4) ℤ) ^
          (impe (PlanarTree.zeta S (canonPlanar T)).1 +
            eld (PlanarTree.zeta S (canonPlanar T)).1) *
          X 3 ^ eld (PlanarTree.zeta S (canonPlanar T)).1 =
      ∑ S ∈ (imppVerts (canonPlanar T).1).powerset,
        X 1 ^ impe (canonPlanar T).1 * X 3 ^ S.card := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hsub := subset_young_inter_impp_canonPlanar (Finset.mem_powerset.mp hS)
    rw [PlanarTree.zeta_val, impe_add_eld_zeta (canonPlanar T).2.2.1 hsub,
      eld_zeta (canonPlanar T).2.2.1 hsub, eld_canonPlanar, zero_add, add_zero]
  rw [hcongr, ← Finset.mul_sum, sum_powerset_pow_card, card_imppVerts_canonPlanar,
    impp_canonPlanar]

/-- Per-cell four-variable Laurent/unit identity (Eq. (14) in `greg.tex:483-488`) with
literal integer exponents (`zpow`) for any `CommRing R`, `y t : R`, and units `x z : Rˣ`. -/
theorem eq_zetacn_zpow {R : Type*} [CommRing R] {n : ℕ} (T : CayleyTree n)
    (y t : R) (x z : Rˣ) :
    y ^ impe (canonPlanar T).1 * (t + 1) ^ impp (canonPlanar T).1 *
        ((x ^ ((youngRoot (canonPlanar T).1 : ℤ) - 1) : Rˣ) : R) *
        ((z ^ (-(impe (canonPlanar T).1 : ℤ) - (youngRoot (canonPlanar T).1 : ℤ)) : Rˣ) : R) =
      ∑ U ∈ zetaPartitionSet T,
        y ^ (impe U.1 + eld U.1) * t ^ eld U.1 *
          ((x ^ ((youngRoot U.1 : ℤ) - 1) : Rˣ) : R) *
          ((z ^ (-(impe U.1 : ℤ) - (eld U.1 : ℤ) - (youngRoot U.1 : ℤ)) : Rˣ) : R) := by
  have hbin : y ^ impe (canonPlanar T).1 * (t + 1) ^ impp (canonPlanar T).1 =
      ∑ U ∈ zetaPartitionSet T, y ^ (impe U.1 + eld U.1) * t ^ eld U.1 := by
    rw [zetaPartitionSet_def, Finset.sum_image (injOn_zeta_canonPlanar T)]
    have hcongr : ∑ S ∈ (imppVerts (canonPlanar T).1).powerset,
          y ^ (impe (PlanarTree.zeta S (canonPlanar T)).1 +
            eld (PlanarTree.zeta S (canonPlanar T)).1) *
            t ^ eld (PlanarTree.zeta S (canonPlanar T)).1 =
        ∑ S ∈ (imppVerts (canonPlanar T).1).powerset,
          y ^ impe (canonPlanar T).1 * t ^ S.card := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hsub := subset_young_inter_impp_canonPlanar (Finset.mem_powerset.mp hS)
      rw [PlanarTree.zeta_val, impe_add_eld_zeta (canonPlanar T).2.2.1 hsub,
        eld_zeta (canonPlanar T).2.2.1 hsub, eld_canonPlanar, zero_add, add_zero]
    rw [hcongr, ← Finset.mul_sum, sum_powerset_pow_card, card_imppVerts_canonPlanar,
      impp_canonPlanar]
  rw [hbin, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  obtain ⟨S, hS, rfl⟩ := mem_zetaPartitionSet_iff.mp hU
  have hsub := subset_young_inter_impp_canonPlanar hS
  have hy : youngRoot (PlanarTree.zeta S (canonPlanar T)).1 = youngRoot (canonPlanar T).1 :=
    youngRoot_zeta (canonPlanar T).2.2.1 S
  have hie : impe (PlanarTree.zeta S (canonPlanar T)).1 +
      eld (PlanarTree.zeta S (canonPlanar T)).1 = impe (canonPlanar T).1 := by
    rw [PlanarTree.zeta_val, impe_add_eld_zeta (canonPlanar T).2.2.1 hsub, eld_canonPlanar,
      add_zero]
  have hz : -(impe (PlanarTree.zeta S (canonPlanar T)).1 : ℤ) -
      (eld (PlanarTree.zeta S (canonPlanar T)).1 : ℤ) -
      (youngRoot (PlanarTree.zeta S (canonPlanar T)).1 : ℤ) =
      -(impe (canonPlanar T).1 : ℤ) - (youngRoot (canonPlanar T).1 : ℤ) := by omega
  rw [hz, hy]

/-- Per-cell polynomial identity in `MvPolynomial (Fin 4) ℤ` on `CayleyTree (n + 1)` ($n \ge 1$),
clearing negative exponents in Eq. (14) by $z^n$ with non-underflowing exponents. -/
theorem eq_zetacn_succ {n : ℕ} (hn : 1 ≤ n) (T : CayleyTree (n + 1)) :
    (X 1 : MvPolynomial (Fin 4) ℤ) ^ impe (canonPlanar T).1 *
        (X 3 + 1) ^ impp (canonPlanar T).1 *
        X 0 ^ (youngRoot (canonPlanar T).1 - 1) *
        X 2 ^ (n - impe (canonPlanar T).1 - youngRoot (canonPlanar T).1) =
      ∑ U ∈ zetaPartitionSet T,
        X 1 ^ (impe U.1 + eld U.1) * X 3 ^ eld U.1 * X 0 ^ (youngRoot U.1 - 1) *
          X 2 ^ (n - impe U.1 - eld U.1 - youngRoot U.1) := by
  apply mul_right_cancel₀ (X_ne_zero (0 : Fin 4))
  have hxR : (X 0 : MvPolynomial (Fin 4) ℤ) ^ (youngRoot (canonPlanar T).1 - 1) * X 0 =
      X 0 ^ youngRoot (canonPlanar T).1 := by
    rw [← pow_succ, Nat.sub_add_cancel (PlanarTree.one_le_youngRoot hn (canonPlanar T))]
  have hL : (X 1 : MvPolynomial (Fin 4) ℤ) ^ impe (canonPlanar T).1 *
        (X 3 + 1) ^ impp (canonPlanar T).1 *
        X 0 ^ (youngRoot (canonPlanar T).1 - 1) *
        X 2 ^ (n - impe (canonPlanar T).1 - youngRoot (canonPlanar T).1) * X 0 =
      X 1 ^ impe (canonPlanar T).1 * (X 3 + 1) ^ impp (canonPlanar T).1 *
        (X 0 ^ (youngRoot (canonPlanar T).1 - 1) * X 0) *
        X 2 ^ (n - impe (canonPlanar T).1 - youngRoot (canonPlanar T).1) := by ring
  rw [hL, hxR, zetaPartitionSet_sum_impe_eld T, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  have hxU : (X 0 : MvPolynomial (Fin 4) ℤ) ^ (youngRoot U.1 - 1) * X 0 =
      X 0 ^ youngRoot U.1 := by
    rw [← pow_succ, Nat.sub_add_cancel (PlanarTree.one_le_youngRoot hn U)]
  have hR : (X 1 : MvPolynomial (Fin 4) ℤ) ^ (impe U.1 + eld U.1) *
        X 3 ^ eld U.1 * X 0 ^ (youngRoot U.1 - 1) *
        X 2 ^ (n - impe U.1 - eld U.1 - youngRoot U.1) * X 0 =
      X 1 ^ (impe U.1 + eld U.1) * X 3 ^ eld U.1 *
        (X 0 ^ (youngRoot U.1 - 1) * X 0) *
        X 2 ^ (n - impe U.1 - eld U.1 - youngRoot U.1) := by ring
  rw [hR, hxU]
  obtain ⟨S, hS, rfl⟩ := mem_zetaPartitionSet_iff.mp hU
  have hsub := subset_young_inter_impp_canonPlanar hS
  have hy : youngRoot (PlanarTree.zeta S (canonPlanar T)).1 = youngRoot (canonPlanar T).1 :=
    youngRoot_zeta (canonPlanar T).2.2.1 S
  have hie : impe (PlanarTree.zeta S (canonPlanar T)).1 +
      eld (PlanarTree.zeta S (canonPlanar T)).1 = impe (canonPlanar T).1 := by
    rw [PlanarTree.zeta_val, impe_add_eld_zeta (canonPlanar T).2.2.1 hsub, eld_canonPlanar,
      add_zero]
  have hz : n - impe (PlanarTree.zeta S (canonPlanar T)).1 -
      eld (PlanarTree.zeta S (canonPlanar T)).1 -
      youngRoot (PlanarTree.zeta S (canonPlanar T)).1 =
      n - impe (canonPlanar T).1 - youngRoot (canonPlanar T).1 := by omega
  rw [hz, hy]

/-- Per-cell polynomial identity in `MvPolynomial (Fin 4) ℤ` on `CayleyTree n` ($n \ge 2$),
clearing negative exponents in Eq. (14) by $z^n$ (`greg.tex:443-444, 483-488`). -/
theorem eq_zetacn {n : ℕ} (hn : 2 ≤ n) (T : CayleyTree n) :
    (X 1 : MvPolynomial (Fin 4) ℤ) ^ impe (canonPlanar T).1 *
        (X 3 + 1) ^ impp (canonPlanar T).1 *
        X 0 ^ (youngRoot (canonPlanar T).1 - 1) *
        X 2 ^ (n - impe (canonPlanar T).1 - youngRoot (canonPlanar T).1) =
      ∑ U ∈ zetaPartitionSet T,
        X 1 ^ (impe U.1 + eld U.1) * X 3 ^ eld U.1 * X 0 ^ (youngRoot U.1 - 1) *
          X 2 ^ (n - impe U.1 - eld U.1 - youngRoot U.1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hm : 1 ≤ m := by omega
  have hbdR := PlanarTree.youngRoot_add_eld_add_impe_le (canonPlanar T)
  rw [eld_canonPlanar] at hbdR
  have hexpR : m + 1 - impe (canonPlanar T).1 - youngRoot (canonPlanar T).1 =
      (m - impe (canonPlanar T).1 - youngRoot (canonPlanar T).1) + 1 := by omega
  rw [hexpR, pow_succ, ← mul_assoc, eq_zetacn_succ hm T, Finset.sum_mul]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  have hbdU := PlanarTree.youngRoot_add_eld_add_impe_le U
  have hexpU : m + 1 - impe U.1 - eld U.1 - youngRoot U.1 =
      (m - impe U.1 - eld U.1 - youngRoot U.1) + 1 := by omega
  rw [hexpU, pow_succ, mul_assoc]

/-- Bijective proof of Proposition 5.1 (Eq. (13), generalized to all
$n \ge 1$): summing `eq_zetacn_succ` over the partition $\{Z(T) \mid T \in \mathcal{C}_{n+1}\}$ of
$\mathcal{O}_{n+1}$. -/
theorem prop_capla_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ T : CayleyTree (n + 1),
        (X 1 : MvPolynomial (Fin 4) ℤ) ^ T.impe * (X 3 + 1) ^ T.impp *
          X 0 ^ (T.degRoot - 1) * X 2 ^ (T.lead - T.degRoot - 1) =
      ∑ U : PlanarTree (n + 1),
        X 1 ^ (impe U.1 + eld U.1) * X 3 ^ eld U.1 * X 0 ^ (youngRoot U.1 - 1) *
          X 2 ^ (n - impe U.1 - youngRoot U.1 - eld U.1) := by
  classical
  have hlhs : ∑ T : CayleyTree (n + 1),
        (X 1 : MvPolynomial (Fin 4) ℤ) ^ T.impe * (X 3 + 1) ^ T.impp *
          X 0 ^ (T.degRoot - 1) * X 2 ^ (T.lead - T.degRoot - 1) =
      ∑ T : CayleyTree (n + 1),
        ∑ U ∈ zetaPartitionSet T,
          X 1 ^ (impe U.1 + eld U.1) * X 3 ^ eld U.1 * X 0 ^ (youngRoot U.1 - 1) *
            X 2 ^ (n - impe U.1 - eld U.1 - youngRoot U.1) := by
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [T.lead_sub_degRoot_sub_one, ← impe_canonPlanar, ← impp_canonPlanar,
      ← youngRoot_canonPlanar, eq_zetacn_succ hn T]
  rw [hlhs, ← Finset.sum_biUnion (fun T₁ _ T₂ _ hne ↦
    pairwiseDisjoint_zetaPartitionSet (n + 1) (Set.mem_univ T₁) (Set.mem_univ T₂) hne),
    biUnion_zetaPartitionSet_eq_univ (n + 1)]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [Nat.sub_right_comm (n - impe U.1) (eld U.1) (youngRoot U.1)]

/-- Proposition 5.1 (`greg.tex:430-439`, under the verbatim hypothesis
$n > 1$). -/
theorem prop_capla {n : ℕ} (hn : 1 < n) :
    ∑ T : CayleyTree (n + 1),
        (X 1 : MvPolynomial (Fin 4) ℤ) ^ T.impe * (X 3 + 1) ^ T.impp *
          X 0 ^ (T.degRoot - 1) * X 2 ^ (T.lead - T.degRoot - 1) =
      ∑ U : PlanarTree (n + 1),
        X 1 ^ (impe U.1 + eld U.1) * X 3 ^ eld U.1 * X 0 ^ (youngRoot U.1 - 1) *
          X 2 ^ (n - impe U.1 - youngRoot U.1 - eld U.1) :=
  prop_capla_of_one_le (le_of_lt hn)

/-- Index-shifted equivalent formula (`greg.tex:441-446`) on `CayleyTree n` and `PlanarTree n` for
all $n \ge 2$. -/
theorem prop_capla_shifted {n : ℕ} (hn : 2 ≤ n) :
    ∑ T : CayleyTree n,
        (X 1 : MvPolynomial (Fin 4) ℤ) ^ T.impe * (X 3 + 1) ^ T.impp *
          X 0 ^ (T.degRoot - 1) * X 2 ^ (n - T.impe - T.degRoot) =
      ∑ U : PlanarTree n,
        X 1 ^ (impe U.1 + eld U.1) * X 3 ^ eld U.1 * X 0 ^ (youngRoot U.1 - 1) *
          X 2 ^ (n - impe U.1 - eld U.1 - youngRoot U.1) := by
  classical
  have hlhs : ∑ T : CayleyTree n,
        (X 1 : MvPolynomial (Fin 4) ℤ) ^ T.impe * (X 3 + 1) ^ T.impp *
          X 0 ^ (T.degRoot - 1) * X 2 ^ (n - T.impe - T.degRoot) =
      ∑ T : CayleyTree n,
        ∑ U ∈ zetaPartitionSet T,
          X 1 ^ (impe U.1 + eld U.1) * X 3 ^ eld U.1 * X 0 ^ (youngRoot U.1 - 1) *
            X 2 ^ (n - impe U.1 - eld U.1 - youngRoot U.1) := by
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← impe_canonPlanar, ← impp_canonPlanar, ← youngRoot_canonPlanar, eq_zetacn hn T]
  rw [hlhs, ← Finset.sum_biUnion (fun T₁ _ T₂ _ hne ↦
    pairwiseDisjoint_zetaPartitionSet n (Set.mem_univ T₁) (Set.mem_univ T₂) hne),
    biUnion_zetaPartitionSet_eq_univ n]

/-- Change-of-variables evaluation (`greg.tex:440`) transforming the $R_n$ Cayley-tree polynomial
sum under $(x, y, z, t) \mapsto (x, y - 1, z, y t + 1)$ into the left-hand side of `prop_capla`. -/
theorem bind₁_cayleyRamanujanSum (n : ℕ) :
    bind₁ (![X 0, X 1 - 1, X 2, X 1 * X 3 + 1] : Fin 4 → MvPolynomial (Fin 4) ℤ)
        (∑ T : CayleyTree (n + 1),
          (X 1 + 1) ^ (T.impe - T.impp) * (X 1 + X 3) ^ T.impp *
            X 0 ^ (T.degRoot - 1) * X 2 ^ (T.lead - T.degRoot - 1)) =
      ∑ T : CayleyTree (n + 1),
        X 1 ^ T.impe * (X 3 + 1) ^ T.impp *
          X 0 ^ (T.degRoot - 1) * X 2 ^ (T.lead - T.degRoot - 1) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp only [map_mul, map_pow, map_add, map_one, bind₁_X_right, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.cons_val_three]
  have h1 : (X 1 - 1 + 1 : MvPolynomial (Fin 4) ℤ) = X 1 := by ring
  have h2 : (X 1 - 1 + (X 1 * X 3 + 1) : MvPolynomial (Fin 4) ℤ) = X 1 * (X 3 + 1) := by ring
  rw [h1, h2, mul_pow, ← mul_assoc (X 1 ^ (T.impe - T.impp)), ← pow_add,
    Nat.sub_add_cancel T.impp_le_impe]

/-- Change-of-variables evaluation (`greg.tex:440`) transforming the $Q_n$ planar-tree polynomial
sum under $(x, y, z, t) \mapsto (x, y, z, y t)$ into the right-hand side of `prop_capla`. -/
theorem bind₁_planarRamanujanSum (n : ℕ) :
    bind₁ (![X 0, X 1, X 2, X 1 * X 3] : Fin 4 → MvPolynomial (Fin 4) ℤ)
        (∑ U : PlanarTree (n + 1),
          X 0 ^ (youngRoot U.1 - 1) * X 3 ^ eld U.1 * X 1 ^ impe U.1 *
            X 2 ^ (n - youngRoot U.1 - eld U.1 - impe U.1)) =
      ∑ U : PlanarTree (n + 1),
        X 1 ^ (impe U.1 + eld U.1) * X 3 ^ eld U.1 * X 0 ^ (youngRoot U.1 - 1) *
          X 2 ^ (n - impe U.1 - youngRoot U.1 - eld U.1) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  simp only [map_mul, map_pow, bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
  have hexp : n - youngRoot U.1 - eld U.1 - impe U.1 =
      n - impe U.1 - youngRoot U.1 - eld U.1 := by omega
  rw [hexp, mul_pow, pow_add]
  ring

end PolynomialIdentities

end Papers.arxiv_1905_02083

end

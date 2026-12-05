module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiri Adamek, "On free completely iterative
   algebras", arXiv:1906.11166, https://arxiv.org/abs/1906.11166. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.ScottContinuity

import Mathlib.Order.Bounds.OrderIso
import Mathlib.Order.Directed
import Mathlib.Order.Lattice.Nat

/-!
# Directed Completeness, Conservative Completions, and Cut-Order Systems

Order-theoretic foundations for `arXiv:1906.11166` ("On Free Completely Iterative Algebras" by
Jiří Adámek), covering Remark 2.8, directed-complete partial orders (cpos),
Scott continuity, compact elements, conservative completions, and an abstract cut-order system
characterizing the tree-cutting and `F^ω 1` cpo constructions of Sections 2–4.

## Main definitions

* `Papers.arxiv_1906_11166.HasDirectedSups`: a poset in which every nonempty directed subset has
  a least upper bound (cpo / dcpo in the sense of Adámek, Remark 2.8).
* `Papers.arxiv_1906_11166.IsCompactElement`: a compact (finite) element with respect to nonempty
  directed joins (Theorem 4.12(6)).
* `Papers.arxiv_1906_11166.IsConservativeCompletion`: universal property of a conservative
  completion of a poset into a cpo (Remark 2.8(2)).
* `Papers.arxiv_1906_11166.CutSystem`: an abstract retraction/cutting family `(r_n)_{n ∈ ℕ}`
  satisfying `r_n ∘ r_m = r_{min n m}`, constant `r_0`, separation, and sequential limit existence.

## Main results

* `Papers.arxiv_1906_11166.CutSystem.completePartialOrder`: every `CutSystem` induces a
  `CompletePartialOrder` (and hence `HasDirectedSups`) with unique upper bounds for strictly
  increasing `ω`-chains.
* `Papers.arxiv_1906_11166.CutSystem.isCompactElement_cut`: every cut `r n x` is compact.
* `Papers.arxiv_1906_11166.CutSystem.isConservativeCompletion`: any subposet containing all cuts
  has the `CutSystem` as its conservative completion.
-/

public section

namespace Papers.arxiv_1906_11166

universe u v w

/-- A preorder has directed joins (is a cpo / dcpo) if every nonempty directed subset has a
least upper bound (Remark 2.8, `main.tex:235, 262`). -/
@[expose]
def HasDirectedSups (α : Type*) [Preorder α] : Prop :=
  ∀ d : Set α, d.Nonempty → DirectedOn (· ≤ ·) d → ∃ s : α, IsLUB d s

/-- Every Mathlib `CompletePartialOrder` has directed joins. -/
theorem hasDirectedSups_of_completePartialOrder {α : Type*} [CompletePartialOrder α] :
    HasDirectedSups α :=
  fun _ _ hd ↦ ⟨_, hd.isLUB_sSup⟩

/-- Compact element of a preorder: `x ≤ ⨆ d` for a nonempty directed set `d` implies `x ≤ y`
for some `y ∈ d` (Theorem 4.12(6), `main.tex:754–756`). -/
@[expose]
def IsCompactElement {α : Type*} [Preorder α] (x : α) : Prop :=
  ∀ ⦃d : Set α⦄, d.Nonempty → DirectedOn (· ≤ ·) d → ∀ ⦃a : α⦄, IsLUB d a → x ≤ a →
    ∃ y ∈ d, x ≤ y

/-- An order embedding `e : P ↪o C` exhibits `C` as a *conservative completion* of `P`
(Remark 2.8(2), `main.tex:246–252`): `C` is a cpo, `e` preserves existing nonempty directed
joins (so `P` is closed under existing directed joins inside `C`), and every Scott-continuous
map `f : P → Q` into a cpo `Q` admits a unique Scott-continuous extension `g : C → Q` with
`g ∘ e = f`. -/
@[expose]
def IsConservativeCompletion {P : Type u} {C : Type w} [PartialOrder P] [PartialOrder C]
    (e : P ↪o C) : Prop :=
  HasDirectedSups C ∧
    ScottContinuous e ∧
    ∀ {Q : Type v} [PartialOrder Q], HasDirectedSups Q →
      ∀ f : P → Q, ScottContinuous f → ∃! g : C → Q, ScottContinuous g ∧ g ∘ e = f

/-- Two posets `P₁` and `P₂` share the same conservative completion (into universe `max u w`) if
there exists a common cpo `C` with conservative completion embeddings from both `P₁` and `P₂`. -/
@[expose]
def HasSameConservativeCompletion {P₁ : Type u} {P₂ : Type w} [PartialOrder P₁]
    [PartialOrder P₂] : Prop :=
  ∃ (C : Type max u w) (_ : PartialOrder C) (e₁ : P₁ ↪o C) (e₂ : P₂ ↪o C),
    IsConservativeCompletion.{u, v, max u w} e₁ ∧ IsConservativeCompletion.{w, v, max u w} e₂

/-- Mutually cofinal subsets of a preorder have the exact same least upper bounds. -/
theorem isLUB_iff_of_cofinal {α : Type*} [Preorder α] {s t : Set α}
    (hst : ∀ x ∈ s, ∃ y ∈ t, x ≤ y) (hts : ∀ y ∈ t, ∃ x ∈ s, y ≤ x) {a : α} :
    IsLUB s a ↔ IsLUB t a := by
  have h_ub : upperBounds s = upperBounds t := by
    ext u
    constructor
    · intro hu y hy
      obtain ⟨x, hx, hyx⟩ := hts y hy
      exact hyx.trans (hu hx)
    · intro hu x hx
      obtain ⟨y, hy, hxy⟩ := hst x hx
      exact hxy.trans (hu hy)
  simp only [IsLUB, h_ub]

/-- Every order isomorphism is Scott-continuous. -/
theorem scottContinuous_orderIso {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β) :
    ScottContinuous e := by
  intro d _ _ a ha
  exact e.isLUB_image.mpr (by simpa only [OrderIso.symm_apply_apply] using ha)

/-- An order embedding reflects least upper bounds of subsets in its domain. -/
theorem isLUB_of_orderEmbedding_image {α β : Type*} [Preorder α] [Preorder β] (e : α ↪o β)
    {s : Set α} {a : α} (h : IsLUB (e '' s) (e a)) : IsLUB s a := by
  refine ⟨fun x hx ↦ e.le_iff_le.mp (h.1 ⟨x, hx, rfl⟩),
    fun u hu ↦ e.le_iff_le.mp (h.2 ?_)⟩
  rintro _ ⟨x, hx, rfl⟩
  exact e.monotone (hu hx)

/-- Conservative completions of a poset are unique up to order isomorphism (in universe `u`). -/
theorem isConservativeCompletion_unique_iso {P C₁ C₂ : Type u} [PartialOrder P]
    [PartialOrder C₁] [PartialOrder C₂] {e₁ : P ↪o C₁} {e₂ : P ↪o C₂}
    (h₁ : IsConservativeCompletion.{u, u, u} e₁)
    (h₂ : IsConservativeCompletion.{u, u, u} e₂) :
    Nonempty { iso : C₁ ≃o C₂ // ∀ x : P, iso (e₁ x) = e₂ x } := by
  obtain ⟨hC₁, he₁, hU₁⟩ := h₁
  obtain ⟨hC₂, he₂, hU₂⟩ := h₂
  obtain ⟨g₁, ⟨hg₁c, hg₁e⟩, _⟩ := hU₁ hC₂ e₂ he₂
  obtain ⟨g₂, ⟨hg₂c, hg₂e⟩, _⟩ := hU₂ hC₁ e₁ he₁
  have hcomp₁ : g₂ ∘ g₁ = id :=
    (hU₁ hC₁ e₁ he₁).unique
      ⟨hg₁c.comp hg₂c, by rw [Function.comp_assoc, hg₁e, hg₂e]⟩
      ⟨ScottContinuous.id, rfl⟩
  have hcomp₂ : g₁ ∘ g₂ = id :=
    (hU₂ hC₂ e₂ he₂).unique
      ⟨hg₂c.comp hg₁c, by rw [Function.comp_assoc, hg₂e, hg₁e]⟩
      ⟨ScottContinuous.id, rfl⟩
  refine ⟨⟨⟨⟨g₁, g₂, congrFun hcomp₁, congrFun hcomp₂⟩, ?_⟩, fun x ↦ congrFun hg₁e x⟩⟩
  intro x y
  refine ⟨fun h ↦ ?_, fun h ↦ hg₁c.monotone h⟩
  have hle : g₂ (g₁ x) ≤ g₂ (g₁ y) := hg₂c.monotone h
  rwa [show g₂ (g₁ x) = x from congrFun hcomp₁ x,
    show g₂ (g₁ y) = y from congrFun hcomp₁ y] at hle

/-- An abstract cut-order system on a type `α`: a family of endomaps `cut : ℕ → α → α`
satisfying `cut n (cut m x) = cut (min n m) x`, constant `cut 0`, separation by all cuts,
and existence of compatible sequential limits. Both `Ψ_Σ X` (Section 2) and `F^ω 1` (Section 3)
are canonical instances. -/
structure CutSystem (α : Type u) where
  /-- The `n`-th cutting retraction `r_n : α → α`. -/
  cut : ℕ → α → α
  /-- Composition law `r_n ∘ r_m = r_{min n m}`. -/
  cut_cut : ∀ n m x, cut n (cut m x) = cut (min n m) x
  /-- The `0`-th cut is constant (the least element). -/
  cut_zero_const : ∀ x y, cut 0 x = cut 0 y
  /-- Elements are determined by their sequence of cuts. -/
  ext_cut : ∀ ⦃x y : α⦄, (∀ n, cut n x = cut n y) → x = y
  /-- Every coherent sequence `(c_n)` with `r_n (c_{n+1}) = c_n` has a limit with cuts `c_n`. -/
  exists_limit : ∀ c : ℕ → α, (∀ n, cut n (c (n + 1)) = c n) → ∃ s : α, ∀ n, cut n s = c n
  /-- The carrier is nonempty (ensuring a canonical least element `bot`). -/
  nonempty : Nonempty α

namespace CutSystem

variable {α : Type u} (S : CutSystem α)

/-- The cut ordering `x ⊑ y ↔ x = y ∨ ∃ n, x = r_n y` (Definition 2.4, Theorem 3.2). -/
@[expose]
def le (x y : α) : Prop :=
  x = y ∨ ∃ n : ℕ, x = S.cut n y

/-- Characterization of `CutSystem.le` in terms of equality or cuts. -/
theorem le_iff (x y : α) : S.le x y ↔ x = y ∨ ∃ n : ℕ, x = S.cut n y :=
  Iff.rfl

/-- The canonical least element `⊥ = r_0(x_0)`. -/
noncomputable def bot : α :=
  S.cut 0 (Classical.choice S.nonempty)

theorem cut_zero_eq_bot (x : α) : S.cut 0 x = S.bot :=
  S.cut_zero_const x _

theorem cutLe_refl (x : α) : S.le x x :=
  Or.inl rfl

theorem cutLe_antisymm {x y : α} (hxy : S.le x y) (hyx : S.le y x) : x = y := by
  rcases hxy with rfl | ⟨n, rfl⟩
  · rfl
  rcases hyx with h | ⟨m, hm⟩
  · exact h.symm
  rcases le_total n m with hnm | hmn
  · calc S.cut n y = S.cut n (S.cut m (S.cut n y)) := by rw [← hm]
      _ = S.cut (min n m) (S.cut n y) := by rw [S.cut_cut]
      _ = S.cut n (S.cut n y) := by rw [min_eq_left hnm]
      _ = S.cut m (S.cut n y) := by
          rw [S.cut_cut, min_self]
          have h1 : S.cut m (S.cut n y) = S.cut (min m n) y := S.cut_cut m n y
          rw [h1, min_eq_right hnm]
      _ = y := hm.symm
  · calc S.cut n y = S.cut n (S.cut m (S.cut n y)) := by rw [← hm]
      _ = S.cut (min n m) (S.cut n y) := by rw [S.cut_cut]
      _ = S.cut m (S.cut n y) := by rw [min_eq_right hmn]
      _ = y := hm.symm

theorem cutLe_trans {x y z : α} (hxy : S.le x y) (hyz : S.le y z) : S.le x z := by
  rcases hxy with rfl | ⟨n, rfl⟩
  · exact hyz
  rcases hyz with rfl | ⟨m, rfl⟩
  · exact Or.inr ⟨n, rfl⟩
  exact Or.inr ⟨min n m, S.cut_cut n m z⟩

/-- The `PartialOrder` induced by a `CutSystem`. -/
@[expose, instance_reducible]
def partialOrder : PartialOrder α where
  le := S.le
  le_refl := S.cutLe_refl
  le_trans _ _ _ := S.cutLe_trans
  le_antisymm _ _ := S.cutLe_antisymm

theorem bot_le (x : α) : S.le S.bot x :=
  Or.inr ⟨0, (S.cut_zero_eq_bot x).symm⟩

theorem cut_le_self (n : ℕ) (x : α) : S.le (S.cut n x) x :=
  Or.inr ⟨n, rfl⟩

theorem cut_le_cut {n m : ℕ} (hnm : n ≤ m) (x : α) : S.le (S.cut n x) (S.cut m x) := by
  refine Or.inr ⟨n, ?_⟩
  rw [S.cut_cut, min_eq_left hnm]

theorem cut_monotone_right (n : ℕ) {x y : α} (hxy : S.le x y) :
    S.le (S.cut n x) (S.cut n y) := by
  rcases hxy with rfl | ⟨m, rfl⟩
  · exact S.cutLe_refl _
  rw [S.cut_cut]
  exact S.cut_le_cut (min_le_left n m) y

theorem cut_eq_of_le_cut {n : ℕ} {x y : α} (h : S.le x (S.cut n y)) :
    S.cut n x = x := by
  rcases h with rfl | ⟨m, rfl⟩
  · rw [S.cut_cut, min_self]
  rw [S.cut_cut, S.cut_cut, S.cut_cut]
  congr 1
  omega

/-- Every element is the least upper bound of its cuts `(r_n x)_{n ∈ ℕ}`. -/
theorem isLUB_cut (x : α) :
    @IsLUB α S.partialOrder.toLE (Set.range (fun n ↦ S.cut n x)) x := by
  let _ : PartialOrder α := S.partialOrder
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact S.cut_le_self n x
  · intro u hu
    by_cases hxu : ∃ n, ∀ m ≥ n, S.cut m x = u
    · obtain ⟨n, hn⟩ := hxu
      have hconst : ∀ m ≥ n, S.cut m x = S.cut n x :=
        fun m hm ↦ (hn m hm).trans (hn n le_rfl).symm
      have hx : x = S.cut n x := by
        apply S.ext_cut
        intro k
        rcases le_total k n with hkn | hnk
        · rw [S.cut_cut, min_eq_left hkn]
        · rw [hconst k hnk, S.cut_cut, min_eq_right hnk]
      rw [hx, hn n le_rfl]
    · push Not at hxu
      have hmem : ∀ n, S.le (S.cut n x) u := fun n ↦ hu ⟨n, rfl⟩
      by_cases hfin : ∃ N, ∀ n ≥ N, S.cut n x = S.cut N x
      · obtain ⟨N, hN⟩ := hfin
        have hx : x = S.cut N x := by
          apply S.ext_cut
          intro k
          rcases le_total k N with hkN | hNk
          · rw [S.cut_cut, min_eq_left hkN]
          · rw [hN k hNk, S.cut_cut, min_eq_right hNk]
        rw [hx]
        exact hmem N
      · push Not at hfin
        have hlt_u : ∀ n, S.cut n x ≠ u := by
          intro n heq
          obtain ⟨m, hm, hne⟩ := hxu n
          have hle_nm : S.le (S.cut n x) (S.cut m x) := S.cut_le_cut hm x
          have hle_mu : S.le (S.cut m x) u := hmem m
          rw [heq] at hle_nm
          exact hne (S.cutLe_antisymm hle_mu hle_nm)
        have hex_k : ∀ n, ∃ k, S.cut n x = S.cut k u := by
          intro n
          rcases hmem n with h | h
          · exact absurd h (hlt_u n)
          · exact h
        choose k hk using hex_k
        have hk_unbdd : ∀ M, ∃ n ≥ M, k n ≥ M := by
          intro M
          by_contra hbdd
          push Not at hbdd
          have hstab : ∀ n ≥ M, S.cut n x = S.cut M x := by
            intro n hn
            have hkn : k n ≤ M := le_of_lt (hbdd n hn)
            have h1 : S.cut M (S.cut n x) = S.cut n x := by
              rw [hk n, S.cut_cut, min_eq_right hkn]
            rw [S.cut_cut, min_eq_left hn] at h1
            exact h1.symm
          obtain ⟨m, hm, hne⟩ := hfin M
          exact hne (hstab m hm)
        have hxu_eq : x = u := by
          apply S.ext_cut
          intro M
          obtain ⟨n, hnM, hknM⟩ := hk_unbdd M
          calc S.cut M x = S.cut (min M n) x := by rw [min_eq_left hnM]
            _ = S.cut M (S.cut n x) := (S.cut_cut M n x).symm
            _ = S.cut M (S.cut (k n) u) := by rw [hk n]
            _ = S.cut (min M (k n)) u := S.cut_cut M (k n) u
            _ = S.cut M u := by rw [min_eq_left hknM]
        rw [hxu_eq]

/-- Every strictly increasing `ω`-chain `(c_k)` in a `CutSystem` has a unique upper bound,
which is therefore its least upper bound, and every `c_k` is fixed by some `cut n`
(Remark 2.6(b), Theorem 3.2). -/
theorem existsUnique_upperBound_of_strictMono {c : ℕ → α}
    (hc : @StrictMono ℕ α _ S.partialOrder.toPreorder c) :
    ∃! s : α, ∀ k : ℕ, S.le (c k) s := by
  let _ : PartialOrder α := S.partialOrder
  have hstep : ∀ k, ∃ n, c k = S.cut n (c (k + 1)) := by
    intro k
    have hlt := hc (Nat.lt_succ_self k)
    rcases hlt.le with h | h
    · exact absurd h hlt.ne
    · exact h
  choose n hn using hstep
  have hn_strict : StrictMono n := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    by_contra hle
    push Not at hle
    have h1 : c k = c (k + 1) := by
      calc c k = S.cut (n k) (c (k + 1)) := hn k
        _ = S.cut (n k) (S.cut (n (k + 1)) (c (k + 2))) := by rw [hn (k + 1)]
        _ = S.cut (min (n k) (n (k + 1))) (c (k + 2)) := S.cut_cut _ _ _
        _ = S.cut (n (k + 1)) (c (k + 2)) := by rw [min_eq_right hle]
        _ = c (k + 1) := (hn (k + 1)).symm
    exact (hc (Nat.lt_succ_self k)).ne h1
  have hn_ge : ∀ k, k ≤ n k := hn_strict.id_le
  have hcut_gt : ∀ k j, k < j → c k = S.cut (n k) (c j) := by
    intro k j hkj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hkj with hlt | rfl
      · calc c k = S.cut (n k) (c j) := ih hlt
          _ = S.cut (n k) (S.cut (n j) (c (j + 1))) := by rw [hn j]
          _ = S.cut (min (n k) (n j)) (c (j + 1)) := S.cut_cut _ _ _
          _ = S.cut (n k) (c (j + 1)) := by rw [min_eq_left (hn_strict hlt).le]
      · exact hn k
  have hstab : ∀ i j, i ≤ j → S.cut i (c j) = S.cut i (c i) := by
    intro i j hij
    rcases hij.eq_or_lt with rfl | hlt
    · rfl
    have h1 := hcut_gt i j hlt
    have hi_le : i ≤ n i := hn_ge i
    calc S.cut i (c j) = S.cut (min i (n i)) (c j) := by rw [min_eq_left hi_le]
      _ = S.cut i (S.cut (n i) (c j)) := (S.cut_cut i (n i) (c j)).symm
      _ = S.cut i (c i) := by rw [← h1]
  have hcoh : ∀ i, S.cut i (S.cut (i + 1) (c (i + 1))) = S.cut i (c i) := by
    intro i
    rw [S.cut_cut, min_eq_left (Nat.le_succ i)]
    exact hstab i (i + 1) (Nat.le_succ i)
  obtain ⟨s, hs⟩ := S.exists_limit (fun i ↦ S.cut i (c i)) hcoh
  refine ⟨s, ?_, ?_⟩
  · intro k
    refine Or.inr ⟨n k, ?_⟩
    have hj : k < max (k + 1) (n k) := lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_left _ _)
    have hnj : n k ≤ max (k + 1) (n k) := le_max_right _ _
    calc c k = S.cut (n k) (c (max (k + 1) (n k))) := hcut_gt k _ hj
      _ = S.cut (n k) (c (n k)) := hstab (n k) _ hnj
      _ = S.cut (n k) s := (hs (n k)).symm
  · intro y hy
    have hlt_y : ∀ k, c k ≠ y := by
      intro k heq
      have h1 : c (k + 1) ≤ y := hy (k + 1)
      have h2 : y < c (k + 1) := heq ▸ hc (Nat.lt_succ_self k)
      exact h2.not_ge h1
    have hmy : ∀ k, ∃ m, c k = S.cut m y := by
      intro k
      rcases hy k with h | h
      · exact absurd h (hlt_y k)
      · exact h
    choose m hm using hmy
    have hm_inj : Function.Injective m := by
      intro i j hij
      have hcij : c i = c j := by rw [hm i, hm j, hij]
      exact hc.injective hcij
    apply S.ext_cut
    intro N
    have hex : ∃ k ≥ N, m k ≥ N := by
      by_contra hall
      push Not at hall
      have hcard : ∀ t : Fin (N + 1), m (N + t.val) < N :=
        fun t ↦ hall (N + t.val) (Nat.le_add_right N t.val)
      let f : Fin (N + 1) → Fin N := fun t ↦ ⟨m (N + t.val), hcard t⟩
      have hf_inj : Function.Injective f := by
        intro a b hab
        have hval : m (N + a.val) = m (N + b.val) := congrArg Fin.val hab
        have hadd := hm_inj hval
        exact Fin.ext (Nat.add_left_cancel hadd)
      have hle := Fintype.card_le_of_injective f hf_inj
      simp only [Fintype.card_fin] at hle
      omega
    obtain ⟨k, hkN, hmkN⟩ := hex
    calc S.cut N y = S.cut (min N (m k)) y := by rw [min_eq_left hmkN]
      _ = S.cut N (S.cut (m k) y) := (S.cut_cut N (m k) y).symm
      _ = S.cut N (c k) := by rw [← hm k]
      _ = S.cut N (c N) := hstab N k hkN
      _ = S.cut N s := (hs N).symm

/-- Every element of a strictly increasing `ω`-chain is fixed by some `cut n` (hence is a cut). -/
theorem strictMono_eq_cut {c : ℕ → α}
    (hc : @StrictMono ℕ α _ S.partialOrder.toPreorder c) (k : ℕ) :
    ∃ n : ℕ, c k = S.cut n (c k) := by
  let _ : PartialOrder α := S.partialOrder
  have hlt := hc (Nat.lt_succ_self k)
  rcases hlt.le with h | ⟨n, hn⟩
  · exact absurd h hlt.ne
  exact ⟨n, by rw [hn, S.cut_cut, min_self]⟩

/-- No cut `r_n x` can be the upper bound of a strictly increasing `ω`-chain. -/
theorem cut_not_upperBound_of_strictMono {c : ℕ → α}
    (hc : @StrictMono ℕ α _ S.partialOrder.toPreorder c) (n : ℕ) (x : α) :
    ¬ (∀ k : ℕ, S.le (c k) (S.cut n x)) := by
  let _ : PartialOrder α := S.partialOrder
  intro hle
  have hlt_cut : ∀ k, c k ≠ S.cut n x := by
    intro k heq
    have h1 := hle (k + 1)
    have h2 : S.cut n x < c (k + 1) := heq ▸ hc (Nat.lt_succ_self k)
    exact h2.not_ge h1
  have hm : ∀ k, ∃ m, c k = S.cut m (S.cut n x) := by
    intro k
    rcases hle k with h | h
    · exact absurd h (hlt_cut k)
    · exact h
  choose m hm using hm
  have hfin : ∀ k, ∃ j : Fin (n + 1), c k = S.cut j.val x := by
    intro k
    refine ⟨⟨min (m k) n, Nat.lt_succ_of_le (min_le_right _ _)⟩, ?_⟩
    rw [hm k, S.cut_cut]
  choose j hj using hfin
  have hj_inj : Function.Injective j := by
    intro a b hab
    exact hc.injective (by rw [hj a, hj b, hab])
  have hle_card := Fintype.card_le_of_injective (fun t : Fin (n + 2) ↦ j t.val) (fun a b hab ↦
    Fin.ext (hj_inj hab))
  simp only [Fintype.card_fin] at hle_card
  omega

/-- Every nonempty directed subset in a `CutSystem` has a least upper bound (Corollary 2.7,
Theorem 3.2). -/
theorem hasDirectedSups : @HasDirectedSups α S.partialOrder.toPreorder := by
  let _ : PartialOrder α := S.partialOrder
  intro d hne hd
  by_cases hmax : ∃ m ∈ d, ∀ x ∈ d, x ≤ m
  · obtain ⟨m, hm, hgreatest⟩ := hmax
    exact ⟨m, hgreatest, fun u hu ↦ hu hm⟩
  · push Not at hmax
    have hstep : ∀ x ∈ d, ∃ y ∈ d, x < y := by
      intro x hx
      obtain ⟨z, hz, hzx⟩ := hmax x hx
      obtain ⟨y, hy, hxy, hzy⟩ := hd x hx z hz
      refine ⟨y, hy, lt_of_le_of_ne hxy ?_⟩
      rintro rfl
      exact hzx hzy
    let d0 : { x // x ∈ d } := ⟨hne.some, hne.some_mem⟩
    let next : { x // x ∈ d } → { x // x ∈ d } := fun a ↦
      ⟨(hstep a.1 a.2).choose, (hstep a.1 a.2).choose_spec.1⟩
    let cSub : ℕ → { x // x ∈ d } := fun k ↦ Nat.rec d0 (fun _ a ↦ next a) k
    let c : ℕ → α := fun k ↦ (cSub k).1
    have hc_mem : ∀ k, c k ∈ d := fun k ↦ (cSub k).2
    have hc_strict : StrictMono c :=
      strictMono_nat_of_lt_succ fun k ↦ (hstep (cSub k).1 (cSub k).2).choose_spec.2
    obtain ⟨s, hs_ub, hs_uniq⟩ := S.existsUnique_upperBound_of_strictMono hc_strict
    refine ⟨s, ?_, fun u hu ↦ ?_⟩
    · intro x hx
      have h0 : ∃ y ∈ d, x ≤ y ∧ c 0 ≤ y := hd x hx (c 0) (hc_mem 0)
      have hnext : ∀ (k : ℕ) (a : { z // z ∈ d }), ∃ b ∈ d, a.1 < b ∧ c (k + 1) ≤ b := by
        intro k a
        obtain ⟨w, hw, haw⟩ := hstep a.1 a.2
        obtain ⟨b, hb, hwb, hcb⟩ := hd w hw (c (k + 1)) (hc_mem (k + 1))
        exact ⟨b, hb, lt_of_lt_of_le haw hwb, hcb⟩
      let ySub : ℕ → { z // z ∈ d } := fun k ↦
        Nat.rec ⟨h0.choose, h0.choose_spec.1⟩
          (fun k a ↦ ⟨(hnext k a).choose, (hnext k a).choose_spec.1⟩) k
      let y : ℕ → α := fun k ↦ (ySub k).1
      have hy_strict : StrictMono y :=
        strictMono_nat_of_lt_succ fun k ↦ (hnext k (ySub k)).choose_spec.2.1
      have hcy : ∀ k, c k ≤ y k := by
        intro k
        cases k with
        | zero => exact h0.choose_spec.2.2
        | succ k => exact (hnext k (ySub k)).choose_spec.2.2
      obtain ⟨s', hs'_ub, _⟩ := S.existsUnique_upperBound_of_strictMono hy_strict
      have hs'_eq : s' = s := hs_uniq s' (fun k ↦ (hcy k).trans (hs'_ub k))
      rw [← hs'_eq]
      exact h0.choose_spec.2.1.trans (hs'_ub 0)
    · have hu_eq : u = s := hs_uniq u (fun k ↦ hu (hc_mem k))
      rw [hu_eq]

/-- Chosen directed supremum function on a `CutSystem`. -/
noncomputable def cutSSup (d : Set α) : α :=
  @dite _ (d.Nonempty ∧ @DirectedOn α S.partialOrder.le d) (Classical.dec _)
    (fun h ↦ (S.hasDirectedSups d h.1 h.2).choose)
    (fun _ ↦ S.bot)

/-- The `CompletePartialOrder` instance induced by a `CutSystem`. -/
@[instance_reducible]
noncomputable def completePartialOrder : CompletePartialOrder α where
  __ := S.partialOrder
  sSup := S.cutSSup
  bot := S.bot
  bot_le := S.bot_le
  lubOfDirected := fun d hd ↦ by
    let _ : PartialOrder α := S.partialOrder
    by_cases hne : d.Nonempty
    · have h : S.cutSSup d = (S.hasDirectedSups d hne hd).choose := by
        unfold cutSSup
        split_ifs with hc
        · rfl
        · exact absurd ⟨hne, hd⟩ hc
      change IsLUB d (S.cutSSup d)
      rw [h]
      exact (S.hasDirectedSups d hne hd).choose_spec
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      have h : S.cutSSup ∅ = S.bot := by
        unfold cutSSup
        split_ifs with hc
        · exact absurd rfl hc.1.ne_empty
        · rfl
      change IsLUB ∅ (S.cutSSup ∅)
      rw [h, isLUB_empty_iff]
      exact S.bot_le

/-- Every cut `r_n x` is compact in the `CutSystem` cpo (Theorem 4.12(6), `main.tex:754–758`). -/
theorem isCompactElement_cut (n : ℕ) (x : α) :
    @IsCompactElement α S.partialOrder.toPreorder (S.cut n x) := by
  let _ : PartialOrder α := S.partialOrder
  intro d hne hd a ha hle
  by_cases hmem : a ∈ d
  · exact ⟨a, hmem, hle⟩
  · have hmax : ¬ ∃ m ∈ d, ∀ y ∈ d, y ≤ m := by
      rintro ⟨m, hm, hgr⟩
      have hma : m = a := le_antisymm (ha.1 hm) (ha.2 hgr)
      exact hmem (hma ▸ hm)
    push Not at hmax
    have hstep : ∀ y ∈ d, ∃ z ∈ d, y < z := by
      intro y hy
      obtain ⟨w, hw, hwy⟩ := hmax y hy
      obtain ⟨z, hz, hyz, hwz⟩ := hd y hy w hw
      refine ⟨z, hz, lt_of_le_of_ne hyz ?_⟩
      rintro rfl
      exact hwy hwz
    let d0 : { y // y ∈ d } := ⟨hne.some, hne.some_mem⟩
    let next : { y // y ∈ d } → { y // y ∈ d } := fun b ↦
      ⟨(hstep b.1 b.2).choose, (hstep b.1 b.2).choose_spec.1⟩
    let cSub : ℕ → { y // y ∈ d } := fun k ↦ Nat.rec d0 (fun _ b ↦ next b) k
    let c : ℕ → α := fun k ↦ (cSub k).1
    have hc_mem : ∀ k, c k ∈ d := fun k ↦ (cSub k).2
    have hc_strict : StrictMono c :=
      strictMono_nat_of_lt_succ fun k ↦ (hstep (cSub k).1 (cSub k).2).choose_spec.2
    have hne_a : S.cut n x ≠ a := by
      rintro rfl
      exact S.cut_not_upperBound_of_strictMono hc_strict n x (fun k ↦ ha.1 (hc_mem k))
    rcases hle with heq | ⟨m, hm⟩
    · exact absurd heq hne_a
    have hcut_eq : S.cut n x = S.cut (min n m) a := by
      have h1 : S.cut n (S.cut n x) = S.cut n x := by rw [S.cut_cut, min_self]
      rw [← h1, hm, S.cut_cut]
    have hq : ∀ k, ∃ q, c k = S.cut q a := by
      intro k
      rcases ha.1 (hc_mem k) with h | h
      · exact absurd (h ▸ hc_mem k) hmem
      · exact h
    choose q hq using hq
    have hq_inj : Function.Injective q := fun i j hij ↦
      hc_strict.injective (by rw [hq i, hq j, hij])
    have hex_k : ∃ k, min n m ≤ q k := by
      by_contra hall
      push Not at hall
      let f : Fin (min n m + 1) → Fin (min n m) := fun t ↦ ⟨q t.val, hall t.val⟩
      have hf_inj : Function.Injective f := fun a b hab ↦
        Fin.ext (hq_inj (congrArg Fin.val hab))
      have hle_c := Fintype.card_le_of_injective f hf_inj
      simp only [Fintype.card_fin] at hle_c
      omega
    obtain ⟨k, hk⟩ := hex_k
    refine ⟨c k, hc_mem k, ?_⟩
    rw [hcut_eq, hq k]
    exact S.cut_le_cut hk a

/-- Any subposet `P ↪o α` containing all cuts `r_n x` is closed under existing directed joins
and has `α` as its conservative completion (Remark 2.8(3), Theorem 4.12(7) & (9)). -/
theorem isConservativeCompletion {P : Type w} [PartialOrder P]
    (e : @OrderEmbedding P α _ S.partialOrder.toLE)
    (hcuts : ∀ (n : ℕ) (x : α), ∃ y : P, e y = S.cut n x) :
    @IsConservativeCompletion.{w, v, u} P α _ S.partialOrder e := by
  let _ : PartialOrder α := S.partialOrder
  have hC : HasDirectedSups α := S.hasDirectedSups
  have he_cont : ScottContinuous e := by
    intro d hne hd a ha
    by_cases hmax : ∃ m ∈ d, ∀ y ∈ d, y ≤ m
    · obtain ⟨m, hm, hgr⟩ := hmax
      have hma : m = a := le_antisymm (ha.1 hm) (ha.2 hgr)
      subst hma
      refine ⟨?_, fun u hu ↦ hu ⟨m, hm, rfl⟩⟩
      rintro _ ⟨y, hy, rfl⟩
      exact e.monotone (hgr y hy)
    · push Not at hmax
      have hstep : ∀ y ∈ d, ∃ z ∈ d, y < z := by
        intro y hy
        obtain ⟨w, hw, hwy⟩ := hmax y hy
        obtain ⟨z, hz, hyz, hwz⟩ := hd y hy w hw
        refine ⟨z, hz, lt_of_le_of_ne hyz ?_⟩
        rintro rfl
        exact hwy hwz
      let d0 : { y // y ∈ d } := ⟨hne.some, hne.some_mem⟩
      let next : { y // y ∈ d } → { y // y ∈ d } := fun b ↦
        ⟨(hstep b.1 b.2).choose, (hstep b.1 b.2).choose_spec.1⟩
      let cSub : ℕ → { y // y ∈ d } := fun k ↦ Nat.rec d0 (fun _ b ↦ next b) k
      let c : ℕ → P := fun k ↦ (cSub k).1
      have hc_mem : ∀ k, c k ∈ d := fun k ↦ (cSub k).2
      have hc_strict : StrictMono (e ∘ c) :=
        strictMono_nat_of_lt_succ fun k ↦
          e.strictMono (hstep (cSub k).1 (cSub k).2).choose_spec.2
      obtain ⟨s, _, hs_uniq⟩ := S.existsUnique_upperBound_of_strictMono hc_strict
      have hed_dir : DirectedOn (· ≤ ·) (e '' d) := by
        rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
        obtain ⟨z, hz, h₁, h₂⟩ := hd x₁ hx₁ x₂ hx₂
        exact ⟨e z, ⟨z, hz, rfl⟩, e.monotone h₁, e.monotone h₂⟩
      obtain ⟨s_d, hs_d⟩ := hC (e '' d) (hne.image e) hed_dir
      have hsd_eq : s_d = s := hs_uniq s_d (fun k ↦ hs_d.1 ⟨c k, hc_mem k, rfl⟩)
      have hea_eq : e a = s := hs_uniq (e a) (fun k ↦ e.monotone (ha.1 (hc_mem k)))
      rw [hea_eq, ← hsd_eq]
      exact hs_d
  refine ⟨hC, he_cont, ?_⟩
  intro Q _ hQ f hf
  choose cutP hcutP using hcuts
  have hcutP_mono : ∀ (x : α) {n m : ℕ}, n ≤ m → cutP n x ≤ cutP m x := by
    intro x n m hnm
    rw [← e.le_iff_le, hcutP, hcutP]
    exact S.cut_le_cut hnm x
  have hcutP_lub : ∀ (y : P), IsLUB (Set.range (fun n ↦ cutP n (e y))) y := by
    intro y
    apply isLUB_of_orderEmbedding_image e
    have hrange : e '' Set.range (fun n ↦ cutP n (e y)) = Set.range (fun n ↦ S.cut n (e y)) := by
      ext z
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, hcutP]
    rw [hrange]
    exact S.isLUB_cut (e y)
  have hf_dir : ∀ x : α,
      DirectedOn (· ≤ ·) (Set.range (fun n ↦ f (cutP n x))) := by
    intro x
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨f (cutP (max n m) x), ⟨max n m, rfl⟩,
      hf.monotone (hcutP_mono x (le_max_left n m)),
      hf.monotone (hcutP_mono x (le_max_right n m))⟩
  let g : α → Q := fun x ↦
    (hQ (Set.range (fun n ↦ f (cutP n x))) (Set.range_nonempty _) (hf_dir x)).choose
  have hg_lub : ∀ x : α, IsLUB (Set.range (fun n ↦ f (cutP n x))) (g x) := fun x ↦
    (hQ _ (Set.range_nonempty _) (hf_dir x)).choose_spec
  have hg_ext : g ∘ e = f := by
    funext y
    have hdir : DirectedOn (· ≤ ·) (Set.range (fun n ↦ cutP n (e y))) := by
      rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
      exact ⟨cutP (max n m) (e y), ⟨max n m, rfl⟩,
        hcutP_mono (e y) (le_max_left n m), hcutP_mono (e y) (le_max_right n m)⟩
    have h1 := hf (Set.range_nonempty _) hdir (hcutP_lub y)
    have himg : f '' Set.range (fun n ↦ cutP n (e y)) =
        Set.range (fun n ↦ f (cutP n (e y))) := by
      ext z
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    rw [himg] at h1
    exact (hg_lub (e y)).unique h1
  have hg_mono : Monotone g := by
    intro x y hxy
    refine (hg_lub x).2 ?_
    rintro _ ⟨n, rfl⟩
    have hle : cutP n x ≤ cutP n y := by
      rw [← e.le_iff_le, hcutP, hcutP]
      exact S.cut_monotone_right n hxy
    exact (hf.monotone hle).trans ((hg_lub y).1 ⟨n, rfl⟩)
  have hg_cont : ScottContinuous g := by
    intro d hne hd a ha
    by_cases hmem : a ∈ d
    · refine ⟨?_, fun u hu ↦ hu ⟨a, hmem, rfl⟩⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hg_mono (ha.1 hy)
    · have h_cof : IsLUB (g '' d) (g a) ↔ IsLUB (Set.range (fun n ↦ f (cutP n a))) (g a) := by
        apply isLUB_iff_of_cofinal
        · rintro _ ⟨y, hy, rfl⟩
          rcases ha.1 hy with rfl | ⟨n, rfl⟩
          · exact absurd hy hmem
          refine ⟨f (cutP n a), ⟨n, rfl⟩, ?_⟩
          have hge : g (S.cut n a) = f (cutP n a) := by
            rw [← hcutP n a]
            exact congrFun hg_ext (cutP n a)
          rw [hge]
        · rintro _ ⟨n, rfl⟩
          obtain ⟨y, hy, hny⟩ := S.isCompactElement_cut n a hne hd ha (S.cut_le_self n a)
          refine ⟨g y, ⟨y, hy, rfl⟩, ?_⟩
          dsimp only
          have hge : f (cutP n a) = g (S.cut n a) := by
            rw [← hcutP n a]
            exact (congrFun hg_ext (cutP n a)).symm
          rw [hge]
          exact hg_mono hny
      exact h_cof.mpr (hg_lub a)
  refine ⟨g, ⟨hg_cont, hg_ext⟩, ?_⟩
  intro g' ⟨hg'_cont, hg'_ext⟩
  funext x
  have hdir : DirectedOn (· ≤ ·) (Set.range (fun n ↦ S.cut n x)) := by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨S.cut (max n m) x, ⟨max n m, rfl⟩,
      S.cut_le_cut (le_max_left n m) x, S.cut_le_cut (le_max_right n m) x⟩
  have h1 := hg'_cont (Set.range_nonempty _) hdir (S.isLUB_cut x)
  have himg : g' '' Set.range (fun n ↦ S.cut n x) = Set.range (fun n ↦ f (cutP n x)) := by
    ext z
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    constructor <;> rintro ⟨n, rfl⟩ <;> refine ⟨n, ?_⟩
    · rw [← hcutP n x]; exact (congrFun hg'_ext (cutP n x)).symm
    · rw [← hcutP n x]; exact congrFun hg'_ext (cutP n x)
  rw [himg] at h1
  exact h1.unique (hg_lub x)

/-- Uniqueness of Scott-continuous extensions into an arbitrary poset `Q` (not necessarily a cpo)
from any subposet `S₀ ⊆ α` containing all cuts (used for Theorem 4.12 & Corollaries 5.12, 5.14). -/
theorem scottContinuous_ext_of_subposet {S₀ : Type w} {Q : Type v} [PartialOrder S₀]
    [PartialOrder Q] (e : @OrderEmbedding S₀ α _ S.partialOrder.toLE)
    (hcuts : ∀ (n : ℕ) (x : S₀), ∃ y : S₀, e y = S.cut n (e x))
    {P : Set S₀} (hP : ∀ (n : ℕ) (x : S₀), ∀ y : S₀, e y = S.cut n (e x) → y ∈ P)
    {g₁ g₂ : S₀ → Q} (hg₁ : ScottContinuous g₁) (hg₂ : ScottContinuous g₂)
    (heq : ∀ y ∈ P, g₁ y = g₂ y) : g₁ = g₂ := by
  let _ : PartialOrder α := S.partialOrder
  funext x
  choose c hc using fun n ↦ hcuts n x
  have hdir : DirectedOn (· ≤ ·) (Set.range c) := by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    refine ⟨c (max n m), ⟨max n m, rfl⟩, ?_, ?_⟩
    · dsimp only; rw [← e.le_iff_le, hc, hc]; exact S.cut_le_cut (le_max_left n m) (e x)
    · dsimp only; rw [← e.le_iff_le, hc, hc]; exact S.cut_le_cut (le_max_right n m) (e x)
  have hlub : IsLUB (Set.range c) x := by
    apply isLUB_of_orderEmbedding_image e
    have hrange : e '' Set.range c = Set.range (fun n ↦ S.cut n (e x)) := by
      ext z
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, hc]
    rw [hrange]
    exact S.isLUB_cut (e x)
  have h1 := hg₁ (Set.range_nonempty c) hdir hlub
  have h2 := hg₂ (Set.range_nonempty c) hdir hlub
  have himg : g₁ '' Set.range c = g₂ '' Set.range c := by
    ext z
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    constructor <;> rintro ⟨n, rfl⟩ <;> exact ⟨n, (heq (c n) (hP n x (c n) (hc n))) ▸ rfl⟩
  rw [himg] at h1
  exact h1.unique h2

end CutSystem

end Papers.arxiv_1906_11166

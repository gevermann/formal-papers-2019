module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Caucal, "On Cayley graphs of basic
   algebraic structures", arXiv:1903.06521 (v1), https://arxiv.org/abs/1903.06521v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1903_06521.Defs
import Papers.arxiv_1903_06521.Magmas

/-!
# Generalized Cayley Graphs of Monoids and the Path-Operation

This module formalizes the basic Cayley graph facts for monoids and the path-product construction
`\ast_r` from Section 5 (*Generalized Cayley graphs of monoids*) of Didier Caucal,
*On Cayley graphs of basic algebraic structures* (`arXiv:1903.06521v1`), under standard Lean
axioms:

1. **Structural facts for generalized Cayley graphs of monoids**:
   - the identity `1` is a propagating and out-simple vertex (`OriginCayley`),
   - left-cancellative monoids have propagating generalized Cayley graphs (`LeftCancel`),
   - a subset `Q` generates `M` iff `1` is a root of the generalized Cayley graph (`RootCayley`).
2. **The path-operation `(V, \ast_r)`**: well-definedness from a propagating root `r` of a
   deterministic graph `G`, monoid structure with identity `r`, commutativity when `r` is
   commutative, left/right cancellation, left/right invertibility, generation by `G.successors r`,
   and representation of `G` as a generalized Cayley graph (`PathProduct`).

## Main declarations

- `generalizedCayleyGraph_one_isPropagating`, `generalizedCayleyGraph_one_isPropagating_outSimple`
- `generalizedCayleyGraph_isPropagating_of_isLeftCancelMul`
- `generalizedCayleyGraph_reachable_one_iff`, `submonoid_closure_eq_top_iff_isRoot`
- `pathProduct`, `pathProduct_spec`, `pathProduct_eq_of_stepWord`
- `pathMonoid`, `pathProduct_comm`, `pathCommMonoid`
- `pathProduct_isLeftCancelMul`, `pathProduct_isRightCancelMul`
- `pathProduct_isLeftInvertible`, `pathProduct_isRightInvertible`
- `pathMonoid_closure_successors`, `eq_generalizedCayleyGraph_pathMonoid`

## Source correspondence

- Section 5 (`cayleyter.tex`, lines 1346–1369): `generalizedCayleyGraph_one_isPropagating`,
  `generalizedCayleyGraph_one_isPropagating_outSimple` (`Fact \ref{OriginCayley}`).
- Section 5 (`cayleyter.tex`, lines 1391–1408):
  `generalizedCayleyGraph_isPropagating_of_isLeftCancelMul` (`Fact \ref{LeftCancel}`).
- Section 5 (`cayleyter.tex`, lines 1415–1418): `generalizedCayleyGraph_reachable_one_iff`,
  `submonoid_closure_eq_top_iff_isRoot` (`Fact \ref{RootCayley}`).
- Section 5 (`cayleyter.tex`, lines 1446–1498): `pathProduct`, `pathMonoid`, `pathCommMonoid`,
  `pathProduct_isLeftCancelMul`, `pathProduct_isRightCancelMul`,
  `pathProduct_isLeftInvertible`, `pathProduct_isRightInvertible`,
  `pathMonoid_closure_successors`, `eq_generalizedCayleyGraph_pathMonoid`
  (`Lemma \ref{PathProduct}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1903_06521

open LabeledGraph

universe u v

private theorem cayleyGraph_eq_generalized (M : Type u) [Mul M] (Q : Set M) :
    cayleyGraph M Q = generalizedCayleyGraph M Q ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext p a t; simp

/-! ### Basic properties of generalized Cayley graphs of monoids -/

section MonoidCayleyFacts

/-- Any labeled path `s →^u t` in a generalized Cayley graph of a monoid `M` shifts every
vertex `x : M` along `u` by the same right factor `g : M` with `t = s * g`. -/
theorem generalizedCayleyGraph_exists_mul_of_stepWord {M : Type u} [Monoid M]
    (Q : Set M) {A : Type v} (emb : Q ↪ A) {s t : M} {u : FreeMonoid A}
    (h : (generalizedCayleyGraph M Q emb).StepWord s u t) :
    ∃ g : M, (∀ x : M, (generalizedCayleyGraph M Q emb).StepWord x u (x * g)) ∧ t = s * g := by
  induction u using FreeMonoid.inductionOn' generalizing s t with
  | one =>
    rw [stepWord_one] at h; subst h
    exact ⟨1, fun x ↦ (stepWord_one _ _ _).mpr (mul_one x).symm, (mul_one s).symm⟩
  | of_mul a u ih =>
    rw [stepWord_of_mul] at h; obtain ⟨y, hsy, hyt⟩ := h
    obtain ⟨q, rfl, rfl⟩ := (generalizedCayleyGraph_edge M Q emb s a y).mp hsy
    obtain ⟨g', hg', hty⟩ := ih hyt
    refine ⟨q.1 * g', fun x ↦ ?_, by rw [hty, mul_assoc]⟩
    rw [stepWord_of_mul]
    refine ⟨x * q.1, (generalizedCayleyGraph_edge M Q emb x (emb q) (x * q.1)).mpr ⟨q, rfl, rfl⟩,
      by simpa [mul_assoc] using hg' (x * q.1)⟩

/-- The identity `1 : M` is a propagating vertex of any generalized Cayley graph of a monoid
`M`. -/
theorem generalizedCayleyGraph_one_isPropagating (M : Type u) [Monoid M] (Q : Set M)
    {A : Type v} (emb : Q ↪ A) :
    (generalizedCayleyGraph M Q emb).IsPropagatingVertex (1 : M) := by
  rw [isPropagatingVertex_iff]; intro u v hconf s
  obtain ⟨m, hm⟩ := (hasConfluentWord_iff _ _ _ _).mp hconf
  obtain ⟨hu, hv⟩ := (confluentWord_iff _ _ _ _ _).mp hm
  obtain ⟨g₁, hg₁, hm₁⟩ := generalizedCayleyGraph_exists_mul_of_stepWord Q emb hu
  obtain ⟨g₂, hg₂, hm₂⟩ := generalizedCayleyGraph_exists_mul_of_stepWord Q emb hv
  have hg : g₁ = g₂ := by simpa [one_mul] using hm₁.symm.trans hm₂
  rw [hasConfluentWord_iff]
  exact ⟨s * g₁, (confluentWord_iff _ _ _ _ _).mpr ⟨hg₁ s, by simpa [hg] using hg₂ s⟩⟩

/-- The identity `1 : M` is a propagating and out-simple vertex of any generalized Cayley graph
of a monoid `M`. -/
theorem generalizedCayleyGraph_one_isPropagating_outSimple (M : Type u) [Monoid M] (Q : Set M)
    {A : Type v} (emb : Q ↪ A) :
    (generalizedCayleyGraph M Q emb).IsPropagatingVertex (1 : M) ∧
      (generalizedCayleyGraph M Q emb).IsOutSimpleVertex (1 : M) :=
  ⟨generalizedCayleyGraph_one_isPropagating M Q emb,
    generalizedCayleyGraph_leftIdentity_isOutSimple Q emb
      ((isLeftIdentity_iff (1 : M)).mpr one_mul)⟩

/-- The identity `1 : M` is a propagating and out-simple vertex of `cayleyGraph M Q`. -/
theorem cayleyGraph_one_isPropagating_outSimple (M : Type u) [Monoid M] (Q : Set M) :
    (cayleyGraph M Q).IsPropagatingVertex (1 : M) ∧
      (cayleyGraph M Q).IsOutSimpleVertex (1 : M) := by
  rw [cayleyGraph_eq_generalized]
  exact generalizedCayleyGraph_one_isPropagating_outSimple M Q ⟨Subtype.val, Subtype.val_injective⟩

/-- Any generalized Cayley graph of a left-cancellative monoid is propagating. -/
theorem generalizedCayleyGraph_isPropagating_of_isLeftCancelMul (M : Type u) [Monoid M]
    [IsLeftCancelMul M] (Q : Set M) {A : Type v} (emb : Q ↪ A) :
    (generalizedCayleyGraph M Q emb).IsPropagating := by
  rw [isPropagating_iff]; intro s; rw [isPropagatingVertex_iff]; intro u v hconf t
  obtain ⟨m, hm⟩ := (hasConfluentWord_iff _ _ _ _).mp hconf
  obtain ⟨hu, hv⟩ := (confluentWord_iff _ _ _ _ _).mp hm
  obtain ⟨g₁, hg₁, hm₁⟩ := generalizedCayleyGraph_exists_mul_of_stepWord Q emb hu
  obtain ⟨g₂, hg₂, hm₂⟩ := generalizedCayleyGraph_exists_mul_of_stepWord Q emb hv
  have hg : g₁ = g₂ := mul_left_cancel (hm₁.symm.trans hm₂)
  rw [hasConfluentWord_iff]
  exact ⟨t * g₁, (confluentWord_iff _ _ _ _ _).mpr ⟨hg₁ t, by simpa [hg] using hg₂ t⟩⟩

/-- `cayleyGraph M Q` is propagating when `M` is left-cancellative. -/
theorem cayleyGraph_isPropagating_of_isLeftCancelMul (M : Type u) [Monoid M]
    [IsLeftCancelMul M] (Q : Set M) : (cayleyGraph M Q).IsPropagating := by
  rw [cayleyGraph_eq_generalized]
  exact generalizedCayleyGraph_isPropagating_of_isLeftCancelMul M Q
    ⟨Subtype.val, Subtype.val_injective⟩

private theorem generalizedCayleyGraph_reachable_mul_left {M : Type u} [Monoid M]
    (Q : Set M) {A : Type v} (emb : Q ↪ A) {a b : M}
    (h : (generalizedCayleyGraph M Q emb).Reachable a b) (c : M) :
    (generalizedCayleyGraph M Q emb).Reachable (c * a) (c * b) := by
  rw [reachable_iff] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbd ih =>
    obtain ⟨l, hl⟩ := (unlabeledAdj_iff _ _ _).mp hbd
    obtain ⟨q, rfl, hmul⟩ := (generalizedCayleyGraph_edge M Q emb _ l _).mp hl
    exact ih.tail ((unlabeledAdj_iff _ _ _).mpr
      ⟨emb q, (generalizedCayleyGraph_edge M Q emb _ _ _).mpr ⟨q, rfl, by rw [mul_assoc, hmul]⟩⟩)

/-- In a generalized Cayley graph of a monoid `M` with subset `Q`, a vertex `s` is reachable from
`1` iff `s` belongs to the submonoid generated by `Q`. -/
theorem generalizedCayleyGraph_reachable_one_iff (M : Type u) [Monoid M] (Q : Set M)
    {A : Type v} (emb : Q ↪ A) (s : M) :
    (generalizedCayleyGraph M Q emb).Reachable (1 : M) s ↔ s ∈ Submonoid.closure Q := by
  constructor
  · intro h; rw [reachable_iff] at h
    induction h with
    | refl => exact Submonoid.one_mem _
    | tail _ hbc ih =>
      obtain ⟨l, hl⟩ := (unlabeledAdj_iff _ _ _).mp hbc
      obtain ⟨q, rfl, rfl⟩ := (generalizedCayleyGraph_edge M Q emb _ l _).mp hl
      exact Submonoid.mul_mem _ ih (Submonoid.subset_closure q.2)
  · intro hs
    induction hs using Submonoid.closure_induction with
    | mem q hq =>
      exact Reachable.single _ ((unlabeledAdj_iff _ _ _).mpr ⟨emb ⟨q, hq⟩,
        (generalizedCayleyGraph_edge M Q emb 1 _ q).mpr ⟨⟨q, hq⟩, rfl, one_mul q⟩⟩)
    | one => exact reachable_refl _ _
    | mul x y _ _ hx hy =>
      have hxy := generalizedCayleyGraph_reachable_mul_left Q emb hy x
      rw [mul_one] at hxy; exact Reachable.trans _ hx hxy

/-- A subset `Q` generates a monoid `M` iff `1` is a root of `generalizedCayleyGraph M Q emb`. -/
theorem submonoid_closure_eq_top_iff_isRoot (M : Type u) [Monoid M] (Q : Set M)
    {A : Type v} (emb : Q ↪ A) :
    Submonoid.closure Q = ⊤ ↔ (generalizedCayleyGraph M Q emb).IsRoot (1 : M) := by
  rw [Submonoid.eq_top_iff', isRoot_iff]; simp only [generalizedCayleyGraph_reachable_one_iff]

/-- A subset `Q` generates a monoid `M` iff `1` is a root of `cayleyGraph M Q`. -/
theorem cayleyGraph_isRoot_one_iff (M : Type u) [Monoid M] (Q : Set M) :
    Submonoid.closure Q = ⊤ ↔ (cayleyGraph M Q).IsRoot (1 : M) := by
  rw [cayleyGraph_eq_generalized]
  exact submonoid_closure_eq_top_iff_isRoot M Q ⟨Subtype.val, Subtype.val_injective⟩

end MonoidCayleyFacts

/-! ### The path-operation `*_r` and its monoid properties -/

section PathProduct

private theorem stepWord_det {V : Type u} {A : Type v} {G : LabeledGraph V A}
    (hdet : G.IsDeterministic) {s x y : V} {u : FreeMonoid A}
    (hx : G.StepWord s u x) (hy : G.StepWord s u y) : x = y := by
  induction u using FreeMonoid.inductionOn' generalizing s with
  | one => rw [stepWord_one] at hx hy; exact hx.symm.trans hy
  | of_mul a u ih =>
    rw [stepWord_of_mul] at hx hy
    obtain ⟨z₁, hz₁, hzx⟩ := hx; obtain ⟨z₂, hz₂, hzy⟩ := hy
    have hz : z₁ = z₂ := G.isDeterministic_iff.mp hdet hz₁ hz₂
    subst hz; exact ih hzx hzy

private theorem stepWord_codet {V : Type u} {A : Type v} {G : LabeledGraph V A}
    (hcodet : G.IsCoDeterministic) {s₁ s₂ x : V} {u : FreeMonoid A}
    (h₁ : G.StepWord s₁ u x) (h₂ : G.StepWord s₂ u x) : s₁ = s₂ := by
  rw [← reverse_stepWord] at h₁ h₂
  exact stepWord_det (G.isCoDeterministic_iff.mp hcodet) h₁ h₂

private theorem exists_pathProduct_target {V : Type u} {A : Type v} (G : LabeledGraph V A)
    (r : V) (hdet : G.IsDeterministic) (hroot : G.IsRoot r) (hprop : G.IsPropagatingVertex r)
    (s t : V) : ∃ x : V, ∀ u : FreeMonoid A, G.StepWord r u t → G.StepWord s u x := by
  obtain ⟨u₀, hu₀⟩ := G.exists_stepWord_of_reachable ((G.isRoot_iff r).mp hroot t)
  have hconf₀ : G.HasConfluentWord r u₀ u₀ :=
    (G.hasConfluentWord_iff r u₀ u₀).mpr ⟨t, (G.confluentWord_iff r u₀ u₀ t).mpr ⟨hu₀, hu₀⟩⟩
  obtain ⟨x, hx⟩ := (G.hasConfluentWord_iff s u₀ u₀).mp
    ((G.isPropagatingVertex_iff r).mp hprop hconf₀ s)
  have hsx : G.StepWord s u₀ x := ((G.confluentWord_iff s u₀ u₀ x).mp hx).1
  refine ⟨x, fun u hru ↦ ?_⟩
  have hconf : G.HasConfluentWord r u₀ u :=
    (G.hasConfluentWord_iff r u₀ u).mpr ⟨t, (G.confluentWord_iff r u₀ u t).mpr ⟨hu₀, hru⟩⟩
  obtain ⟨y, hy⟩ := (G.hasConfluentWord_iff s u₀ u).mp
    ((G.isPropagatingVertex_iff r).mp hprop hconf s)
  obtain ⟨hsy₀, hsy⟩ := (G.confluentWord_iff s u₀ u y).mp hy
  rwa [stepWord_det hdet hsx hsy₀]

/-- The path-operation `s \ast_r t` induced by a propagating root `r` of a deterministic graph
`G`, sending `(s, t)` to the unique target of `s` along any word `u` with `r →^u_G t`. -/
noncomputable def pathProduct {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hdet : G.IsDeterministic) (hroot : G.IsRoot r) (hprop : G.IsPropagatingVertex r)
    (s t : V) : V :=
  Classical.choose (exists_pathProduct_target G r hdet hroot hprop s t)

/-- Defining path property of `pathProduct`: whenever `r →^u_G t`, we have
`s →^u_G (s \ast_r t)`. -/
theorem pathProduct_spec {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hdet : G.IsDeterministic) (hroot : G.IsRoot r) (hprop : G.IsPropagatingVertex r)
    {s t : V} {u : FreeMonoid A} (hru : G.StepWord r u t) :
    G.StepWord s u (pathProduct G r hdet hroot hprop s t) :=
  Classical.choose_spec (exists_pathProduct_target G r hdet hroot hprop s t) u hru

/-- Uniqueness of `pathProduct`: if `r →^u_G t` and `s →^u_G x`, then `s \ast_r t = x`. -/
theorem pathProduct_eq_of_stepWord {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hdet : G.IsDeterministic) (hroot : G.IsRoot r) (hprop : G.IsPropagatingVertex r)
    {s t x : V} {u : FreeMonoid A} (hru : G.StepWord r u t) (hsu : G.StepWord s u x) :
    pathProduct G r hdet hroot hprop s t = x :=
  stepWord_det hdet (pathProduct_spec G r hdet hroot hprop hru) hsu

/-- Associativity of `pathProduct`. -/
theorem pathProduct_assoc {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hdet : G.IsDeterministic) (hroot : G.IsRoot r) (hprop : G.IsPropagatingVertex r)
    (x y z : V) :
    pathProduct G r hdet hroot hprop (pathProduct G r hdet hroot hprop x y) z =
      pathProduct G r hdet hroot hprop x (pathProduct G r hdet hroot hprop y z) := by
  obtain ⟨v, hv⟩ := G.exists_stepWord_of_reachable ((G.isRoot_iff r).mp hroot y)
  obtain ⟨w, hw⟩ := G.exists_stepWord_of_reachable ((G.isRoot_iff r).mp hroot z)
  have hleft : G.StepWord x (v * w)
      (pathProduct G r hdet hroot hprop (pathProduct G r hdet hroot hprop x y) z) :=
    (G.stepWord_mul x _ v w).mpr ⟨_, pathProduct_spec G r hdet hroot hprop hv,
      pathProduct_spec G r hdet hroot hprop hw⟩
  have hryz : G.StepWord r (v * w) (pathProduct G r hdet hroot hprop y z) :=
    (G.stepWord_mul r _ v w).mpr ⟨y, hv, pathProduct_spec G r hdet hroot hprop hw⟩
  exact stepWord_det hdet hleft (pathProduct_spec G r hdet hroot hprop hryz)

/-- Left identity property `r \ast_r s = s` for `pathProduct`. -/
@[simp]
theorem pathProduct_one_mul {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hdet : G.IsDeterministic) (hroot : G.IsRoot r) (hprop : G.IsPropagatingVertex r)
    (s : V) : pathProduct G r hdet hroot hprop r s = s := by
  obtain ⟨u, hu⟩ := G.exists_stepWord_of_reachable ((G.isRoot_iff r).mp hroot s)
  exact pathProduct_eq_of_stepWord G r hdet hroot hprop hu hu

/-- Right identity property `s \ast_r r = s` for `pathProduct`. -/
@[simp]
theorem pathProduct_mul_one {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hdet : G.IsDeterministic) (hroot : G.IsRoot r) (hprop : G.IsPropagatingVertex r)
    (s : V) : pathProduct G r hdet hroot hprop s r = s :=
  pathProduct_eq_of_stepWord G r hdet hroot hprop
    ((G.stepWord_one r r).mpr rfl) ((G.stepWord_one s s).mpr rfl)

/-- The monoid `(V, \ast_r)` with identity `r` induced by `pathProduct`. -/
@[expose, instance_reducible]
noncomputable def pathMonoid {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hdet : G.IsDeterministic) (hroot : G.IsRoot r) (hprop : G.IsPropagatingVertex r) :
    Monoid V where
  mul := pathProduct G r hdet hroot hprop
  mul_assoc := pathProduct_assoc G r hdet hroot hprop
  one := r
  one_mul := pathProduct_one_mul G r hdet hroot hprop
  mul_one := pathProduct_mul_one G r hdet hroot hprop

/-- The identity of `pathMonoid` is `r`. -/
@[simp]
theorem pathMonoid_one {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hdet : G.IsDeterministic) (hroot : G.IsRoot r) (hprop : G.IsPropagatingVertex r) :
    @OfNat.ofNat V 1 (@One.toOfNat1 V (pathMonoid G r hdet hroot hprop).toOne) = r := rfl

/-- Multiplication in `pathMonoid` reduces to `pathProduct`. -/
@[simp]
theorem pathMonoid_mul {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hdet : G.IsDeterministic) (hroot : G.IsRoot r) (hprop : G.IsPropagatingVertex r)
    (s t : V) :
    @HMul.hMul V V V (@instHMul V (pathMonoid G r hdet hroot hprop).toMul) s t =
      pathProduct G r hdet hroot hprop s t := rfl

private theorem commCongr_mul_congr {A : Type v} (x y : FreeMonoid A) {w₁ w₂ : FreeMonoid A}
    (h : CommCongr w₁ w₂) : CommCongr (x * w₁ * y) (x * w₂ * y) := by
  rw [commCongr_iff] at h ⊢
  induction h with
  | rel _ _ hstep =>
    obtain ⟨p, q, a, b, rfl, rfl⟩ := (commStep_iff _ _).mp hstep
    exact Relation.EqvGen.rel _ _ ((commStep_iff _ _).mpr
      ⟨x * p, q * y, a, b, by simp [mul_assoc], by simp [mul_assoc]⟩)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

private theorem commCongr_of_mul_comm {A : Type v} (a : A) (v : FreeMonoid A) :
    CommCongr (FreeMonoid.of a * v) (v * FreeMonoid.of a) := by
  induction v using FreeMonoid.inductionOn' with
  | one => rw [mul_one, one_mul, commCongr_iff]; exact Relation.EqvGen.refl _
  | of_mul b v ih =>
    have h₁ : CommCongr (FreeMonoid.of a * (FreeMonoid.of b * v))
        (FreeMonoid.of b * (FreeMonoid.of a * v)) :=
      (commCongr_iff _ _).mpr <| Relation.EqvGen.rel _ _ <|
        (commStep_iff _ _).mpr ⟨1, v, a, b, by simp [mul_assoc], by simp [mul_assoc]⟩
    have h₂ : CommCongr (FreeMonoid.of b * (FreeMonoid.of a * v))
        (FreeMonoid.of b * (v * FreeMonoid.of a)) := by
      simpa [mul_assoc] using commCongr_mul_congr (FreeMonoid.of b) 1 ih
    rw [commCongr_iff] at h₁ h₂ ⊢
    exact Relation.EqvGen.trans _ _ _ h₁ (by simpa [mul_assoc] using h₂)

private theorem commCongr_mul_comm {A : Type v} (u v : FreeMonoid A) :
    CommCongr (u * v) (v * u) := by
  induction u using FreeMonoid.inductionOn' with
  | one => rw [one_mul, mul_one, commCongr_iff]; exact Relation.EqvGen.refl _
  | of_mul a u ih =>
    have h₁ : CommCongr (FreeMonoid.of a * (u * v)) (FreeMonoid.of a * (v * u)) := by
      simpa [mul_assoc] using commCongr_mul_congr (FreeMonoid.of a) 1 ih
    have h₂ : CommCongr ((FreeMonoid.of a * v) * u) ((v * FreeMonoid.of a) * u) := by
      simpa [mul_assoc] using commCongr_mul_congr 1 u (commCongr_of_mul_comm a v)
    rw [commCongr_iff] at h₁ h₂ ⊢
    simpa [mul_assoc] using Relation.EqvGen.trans _ _ _ h₁ h₂

/-- If `r` is a commutative vertex, `pathProduct` is commutative. -/
theorem pathProduct_comm {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hdet : G.IsDeterministic) (hroot : G.IsRoot r) (hprop : G.IsPropagatingVertex r)
    (hcomm : G.IsCommutativeVertex r) (s t : V) :
    pathProduct G r hdet hroot hprop s t = pathProduct G r hdet hroot hprop t s := by
  obtain ⟨u, hu⟩ := G.exists_stepWord_of_reachable ((G.isRoot_iff r).mp hroot s)
  obtain ⟨v, hv⟩ := G.exists_stepWord_of_reachable ((G.isRoot_iff r).mp hroot t)
  have hruv : G.StepWord r (u * v) (pathProduct G r hdet hroot hprop s t) :=
    (G.stepWord_mul r _ u v).mpr ⟨s, hu, pathProduct_spec G r hdet hroot hprop (s := s) hv⟩
  have hrvu : G.StepWord r (v * u) (pathProduct G r hdet hroot hprop t s) :=
    (G.stepWord_mul r _ v u).mpr ⟨t, hv, pathProduct_spec G r hdet hroot hprop (s := t) hu⟩
  exact stepWord_det hdet
    ((G.isCommutativeVertex_iff r).mp hcomm hruv (commCongr_mul_comm u v)) hrvu

/-- The commutative monoid `(V, \ast_r)` when `r` is a commutative propagating root. -/
@[expose, instance_reducible]
noncomputable def pathCommMonoid {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hdet : G.IsDeterministic) (hroot : G.IsRoot r) (hprop : G.IsPropagatingVertex r)
    (hcomm : G.IsCommutativeVertex r) :
    CommMonoid V where
  toMonoid := pathMonoid G r hdet hroot hprop
  mul_comm := pathProduct_comm G r hdet hroot hprop hcomm

/-- The identity of `pathCommMonoid` is `r`. -/
@[simp]
theorem pathCommMonoid_one {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hdet : G.IsDeterministic) (hroot : G.IsRoot r) (hprop : G.IsPropagatingVertex r)
    (hcomm : G.IsCommutativeVertex r) :
    @OfNat.ofNat V 1 (@One.toOfNat1 V (pathCommMonoid G r hdet hroot hprop hcomm).toOne) =
      r := rfl

/-- Multiplication in `pathCommMonoid` reduces to `pathProduct`. -/
@[simp]
theorem pathCommMonoid_mul {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hdet : G.IsDeterministic) (hroot : G.IsRoot r) (hprop : G.IsPropagatingVertex r)
    (hcomm : G.IsCommutativeVertex r) (s t : V) :
    @HMul.hMul V V V (@instHMul V (pathCommMonoid G r hdet hroot hprop hcomm).toMul) s t =
      pathProduct G r hdet hroot hprop s t := rfl

/-- If `G` is propagating, `(V, \ast_r)` is left-cancellative. -/
theorem pathProduct_isLeftCancelMul {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hdet : G.IsDeterministic) (hroot : G.IsRoot r) (hprop : G.IsPropagatingVertex r)
    (hG_prop : G.IsPropagating) :
    @IsLeftCancelMul V (pathMonoid G r hdet hroot hprop).toMul := by
  let _ : Mul V := (pathMonoid G r hdet hroot hprop).toMul
  refine { mul_left_cancel := fun s t₁ t₂ hst ↦ ?_ }
  change pathProduct G r hdet hroot hprop s t₁ =
    pathProduct G r hdet hroot hprop s t₂ at hst
  obtain ⟨u₁, hu₁⟩ := G.exists_stepWord_of_reachable ((G.isRoot_iff r).mp hroot t₁)
  obtain ⟨u₂, hu₂⟩ := G.exists_stepWord_of_reachable ((G.isRoot_iff r).mp hroot t₂)
  have hsu₁ := pathProduct_spec G r hdet hroot hprop (s := s) hu₁
  have hsu₂ : G.StepWord s u₂ (pathProduct G r hdet hroot hprop s t₁) := by
    rw [hst]; exact pathProduct_spec G r hdet hroot hprop (s := s) hu₂
  have hconf_s : G.HasConfluentWord s u₁ u₂ :=
    (G.hasConfluentWord_iff s u₁ u₂).mpr ⟨_, (G.confluentWord_iff s u₁ u₂ _).mpr ⟨hsu₁, hsu₂⟩⟩
  obtain ⟨z, hz⟩ := (G.hasConfluentWord_iff r u₁ u₂).mp
    ((G.isPropagatingVertex_iff s).mp ((G.isPropagating_iff).mp hG_prop s) hconf_s r)
  obtain ⟨hz₁, hz₂⟩ := (G.confluentWord_iff r u₁ u₂ z).mp hz
  exact (stepWord_det hdet hu₁ hz₁).trans (stepWord_det hdet hu₂ hz₂).symm

/-- If `G` is co-deterministic, `(V, \ast_r)` is right-cancellative. -/
theorem pathProduct_isRightCancelMul {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hdet : G.IsDeterministic) (hroot : G.IsRoot r) (hprop : G.IsPropagatingVertex r)
    (hcodet : G.IsCoDeterministic) :
    @IsRightCancelMul V (pathMonoid G r hdet hroot hprop).toMul := by
  let _ : Mul V := (pathMonoid G r hdet hroot hprop).toMul
  refine { mul_right_cancel := fun t s₁ s₂ hst ↦ ?_ }
  change pathProduct G r hdet hroot hprop s₁ t =
    pathProduct G r hdet hroot hprop s₂ t at hst
  obtain ⟨u, hu⟩ := G.exists_stepWord_of_reachable ((G.isRoot_iff r).mp hroot t)
  have h₁ := pathProduct_spec G r hdet hroot hprop (s := s₁) hu
  have h₂ : G.StepWord s₂ u (pathProduct G r hdet hroot hprop s₁ t) := by
    rw [hst]; exact pathProduct_spec G r hdet hroot hprop (s := s₂) hu
  exact stepWord_codet hcodet h₁ h₂

private theorem labels_of_stepWord {V : Type u} {A : Type v} {G : LabeledGraph V A}
    {s t : V} {u : FreeMonoid A} (h : G.StepWord s u t) :
    ∀ a ∈ FreeMonoid.toList u, a ∈ G.labels := by
  induction u using FreeMonoid.inductionOn' generalizing s with
  | one => simp
  | of_mul b u ih =>
    rw [stepWord_of_mul] at h; obtain ⟨x, hsbx, hxt⟩ := h
    intro a ha
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append,
      List.nil_append, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact (G.mem_labels_iff a).mpr ⟨s, x, hsbx⟩
    · exact ih hxt a ha

private theorem exists_stepWord_to_target {V : Type u} {A : Type v} {G : LabeledGraph V A}
    (htc : G.IsTargetComplete) (u : FreeMonoid A)
    (hu : ∀ a ∈ FreeMonoid.toList u, a ∈ G.labels) (x : V) : ∃ q : V, G.StepWord q u x := by
  induction u using FreeMonoid.inductionOn' generalizing x with
  | one => exact ⟨x, (G.stepWord_one x x).mpr rfl⟩
  | of_mul a u ih =>
    obtain ⟨y, hy⟩ := ih (fun b hb ↦ hu b (by simp [hb])) x
    obtain ⟨s, t, hst⟩ := (G.mem_labels_iff a).mp (hu a (by simp))
    have ha_rev : a ∈ G.reverse.labels :=
      (G.reverse.mem_labels_iff a).mpr ⟨t, s, (G.reverse_edge t a s).mpr hst⟩
    have hy_tc := (G.reverse.isSourceCompleteVertex_iff y).mp
      ((G.isTargetCompleteVertex_iff y).mp ((G.isTargetComplete_iff).mp htc y))
    obtain ⟨q, hqy⟩ := hy_tc a ha_rev; rw [reverse_edge] at hqy
    exact ⟨q, (G.stepWord_of_mul q x a u).mpr ⟨y, hqy, hy⟩⟩

/-- If `G` is target-complete, `(V, \ast_r)` is left-invertible with respect to `r`. -/
theorem pathProduct_isLeftInvertible {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hdet : G.IsDeterministic) (hroot : G.IsRoot r) (hprop : G.IsPropagatingVertex r)
    (htc : G.IsTargetComplete) :
    @IsLeftInvertible V (pathMonoid G r hdet hroot hprop).toMul r := by
  rw [@isLeftInvertible_iff V (pathMonoid G r hdet hroot hprop).toMul]; intro s
  obtain ⟨u, hu⟩ := G.exists_stepWord_of_reachable ((G.isRoot_iff r).mp hroot s)
  obtain ⟨q, hq⟩ := exists_stepWord_to_target htc u (labels_of_stepWord hu) r
  exact ⟨q, pathProduct_eq_of_stepWord G r hdet hroot hprop hu hq⟩

private theorem isSourceComplete_of_vertex_prop {V : Type u} {A : Type v}
    {G : LabeledGraph V A} {r : V} (hsc : G.IsSourceCompleteVertex r)
    (hprop : G.IsPropagatingVertex r) : G.IsSourceComplete := by
  rw [isSourceComplete_iff]; intro s; rw [isSourceCompleteVertex_iff]; intro a ha
  obtain ⟨t, hrt⟩ := (G.isSourceCompleteVertex_iff r).mp hsc a ha
  have hconf : G.HasConfluentWord r (FreeMonoid.of a) (FreeMonoid.of a) :=
    (G.hasConfluentWord_iff r _ _).mpr ⟨t, (G.confluentWord_iff r _ _ t).mpr
      ⟨(G.stepWord_of r a t).mpr hrt, (G.stepWord_of r a t).mpr hrt⟩⟩
  obtain ⟨x, hx⟩ := (G.hasConfluentWord_iff s _ _).mp
    ((G.isPropagatingVertex_iff r).mp hprop hconf s)
  exact ⟨x, (G.stepWord_of s a x).mp ((G.confluentWord_iff s _ _ x).mp hx).1⟩

private theorem exists_stepWord_from_source {V : Type u} {A : Type v} {G : LabeledGraph V A}
    (hsc : G.IsSourceComplete) (u : FreeMonoid A)
    (hu : ∀ a ∈ FreeMonoid.toList u, a ∈ G.labels) (x : V) : ∃ q : V, G.StepWord x u q := by
  induction u using FreeMonoid.inductionOn' generalizing x with
  | one => exact ⟨x, (G.stepWord_one x x).mpr rfl⟩
  | of_mul a u ih =>
    obtain ⟨y, hxy⟩ := (G.isSourceCompleteVertex_iff x).mp ((G.isSourceComplete_iff).mp hsc x)
      a (hu a (by simp))
    obtain ⟨q, hyq⟩ := ih (fun b hb ↦ hu b (by simp [hb])) y
    exact ⟨q, (G.stepWord_of_mul x q a u).mpr ⟨y, hxy, hyq⟩⟩

/-- If `r` is a source-complete co-root, `(V, \ast_r)` is right-invertible with respect to
`r`. -/
theorem pathProduct_isRightInvertible {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hdet : G.IsDeterministic) (hroot : G.IsRoot r) (hprop : G.IsPropagatingVertex r)
    (hsc : G.IsSourceCompleteVertex r) (hcoroot : G.IsCoRoot r) :
    @IsRightInvertible V (pathMonoid G r hdet hroot hprop).toMul r := by
  rw [@isRightInvertible_iff V (pathMonoid G r hdet hroot hprop).toMul]; intro s
  obtain ⟨v, hv⟩ := G.reverse.exists_stepWord_of_reachable
    ((G.reverse.isRoot_iff r).mp ((G.isCoRoot_iff r).mp hcoroot) s)
  have hsu : G.StepWord s (wordMirror v) r := by
    rw [← reverse_stepWord, wordMirror_wordMirror]; exact hv
  have hscG := isSourceComplete_of_vertex_prop hsc hprop
  obtain ⟨q, hrq⟩ := exists_stepWord_from_source hscG (wordMirror v) (labels_of_stepWord hsu) r
  exact ⟨q, pathProduct_eq_of_stepWord G r hdet hroot hprop hrq hsu⟩

private theorem mem_closure_successors_of_stepWord {V : Type u} {A : Type v}
    (G : LabeledGraph V A) (r : V) (hdet : G.IsDeterministic) (hroot : G.IsRoot r)
    (hprop : G.IsPropagatingVertex r) (hsc : G.IsSourceCompleteVertex r)
    {x s : V} {u : FreeMonoid A}
    (hx : x ∈ @Submonoid.closure V (pathMonoid G r hdet hroot hprop).toMulOneClass
      (G.successors r))
    (hxs : G.StepWord x u s) :
    s ∈ @Submonoid.closure V (pathMonoid G r hdet hroot hprop).toMulOneClass
      (G.successors r) := by
  let _ : Monoid V := pathMonoid G r hdet hroot hprop
  induction u using FreeMonoid.inductionOn' generalizing x with
  | one => rw [stepWord_one] at hxs; subst hxs; exact hx
  | of_mul a u ih =>
    rw [stepWord_of_mul] at hxs; obtain ⟨y, hxy, hys⟩ := hxs
    obtain ⟨q, hrq⟩ := (G.isSourceCompleteVertex_iff r).mp hsc a
      ((G.mem_labels_iff a).mpr ⟨x, y, hxy⟩)
    have hq_succ : q ∈ G.successors r :=
      (G.mem_successors_iff r q).mpr ((G.unlabeledAdj_iff r q).mpr ⟨a, hrq⟩)
    have hy_eq : pathProduct G r hdet hroot hprop x q = y := pathProduct_eq_of_stepWord G r
      hdet hroot hprop ((G.stepWord_of r a q).mpr hrq) ((G.stepWord_of x a y).mpr hxy)
    have hy_mem : y ∈ Submonoid.closure (G.successors r) := by
      rw [← hy_eq]; exact Submonoid.mul_mem _ hx (Submonoid.subset_closure hq_succ)
    exact ih hy_mem hys

/-- If `r` is source-complete, the successors `G.successors r` generate `V` under
`pathMonoid`. -/
theorem pathMonoid_closure_successors {V : Type u} {A : Type v} (G : LabeledGraph V A) (r : V)
    (hdet : G.IsDeterministic) (hroot : G.IsRoot r) (hprop : G.IsPropagatingVertex r)
    (hsc : G.IsSourceCompleteVertex r) :
    @Submonoid.closure V (pathMonoid G r hdet hroot hprop).toMulOneClass
      (G.successors r) = ⊤ := by
  let _ : Monoid V := pathMonoid G r hdet hroot hprop
  rw [Submonoid.eq_top_iff']; intro s
  obtain ⟨u, hu⟩ := G.exists_stepWord_of_reachable ((G.isRoot_iff r).mp hroot s)
  exact mem_closure_successors_of_stepWord G r hdet hroot hprop hsc (Submonoid.one_mem _) hu

private theorem exists_edge_of_mem_successors {V : Type u} {A : Type v} {G : LabeledGraph V A}
    {r : V} (q : G.successors r) : ∃ a : A, G.Edge r a q.1 :=
  (G.unlabeledAdj_iff r q.1).mp ((G.mem_successors_iff r q.1).mp q.2)

/-- If `r` is source-complete and out-simple, then `G` equals the generalized Cayley graph of
`pathMonoid` with generating set `G.successors r` and injective labeling mapping each
successor `q` to the unique label `b` with `r →^b_G q`. -/
theorem eq_generalizedCayleyGraph_pathMonoid {V : Type u} {A : Type v} (G : LabeledGraph V A)
    (r : V) (hdet : G.IsDeterministic) (hroot : G.IsRoot r) (hprop : G.IsPropagatingVertex r)
    (hsc : G.IsSourceCompleteVertex r) (hos : G.IsOutSimpleVertex r) :
    ∃ emb : G.successors r ↪ A,
      Set.range emb = G.labels ∧
      (∀ (q : G.successors r) (b : A), G.Edge r b q.1 → emb q = b) ∧
      G = @generalizedCayleyGraph V (pathMonoid G r hdet hroot hprop).toMul
        (G.successors r) A emb := by
  let embFun : G.successors r → A := fun q ↦ Classical.choose (exists_edge_of_mem_successors q)
  have hemb_spec : ∀ q : G.successors r, G.Edge r (embFun q) q.1 :=
    fun q ↦ Classical.choose_spec (exists_edge_of_mem_successors q)
  have hemb_eq : ∀ (q : G.successors r) (b : A), G.Edge r b q.1 → embFun q = b :=
    fun q b hrbq ↦ (G.isOutSimpleVertex_iff r).mp hos (hemb_spec q) hrbq
  have hemb_inj : Function.Injective embFun := fun q₁ q₂ h ↦ Subtype.ext <| by
    have h₂ := hemb_spec q₂; rw [← h] at h₂; exact G.isDeterministic_iff.mp hdet (hemb_spec q₁) h₂
  refine ⟨⟨embFun, hemb_inj⟩, ?_, hemb_eq, ?_⟩
  · ext b
    refine ⟨fun ⟨q, hq⟩ ↦ hq ▸ (G.mem_labels_iff _).mpr ⟨r, q.1, hemb_spec q⟩, fun hb ↦ ?_⟩
    obtain ⟨q, hrq⟩ := (G.isSourceCompleteVertex_iff r).mp hsc b hb
    let q' : G.successors r := ⟨q, (G.mem_successors_iff r q).mpr
      ((G.unlabeledAdj_iff r q).mpr ⟨b, hrq⟩)⟩
    exact ⟨q', hemb_eq q' b hrq⟩
  · ext s b t
    rw [@generalizedCayleyGraph_edge V (pathMonoid G r hdet hroot hprop).toMul]
    constructor
    · intro hsbt
      obtain ⟨q, hrq⟩ := (G.isSourceCompleteVertex_iff r).mp hsc b
        ((G.mem_labels_iff b).mpr ⟨s, t, hsbt⟩)
      let q' : G.successors r := ⟨q, (G.mem_successors_iff r q).mpr
        ((G.unlabeledAdj_iff r q).mpr ⟨b, hrq⟩)⟩
      refine ⟨q', hemb_eq q' b hrq, ?_⟩
      simpa using pathProduct_eq_of_stepWord G r hdet hroot hprop
        ((G.stepWord_of r b q).mpr hrq) ((G.stepWord_of s b t).mpr hsbt)
    · rintro ⟨q, rfl, hmul⟩
      have hsq : G.StepWord s (FreeMonoid.of (embFun q))
          (pathProduct G r hdet hroot hprop s q.1) :=
        pathProduct_spec G r hdet hroot hprop ((G.stepWord_of r (embFun q) q.1).mpr (hemb_spec q))
      rw [stepWord_of] at hsq; rw [pathMonoid_mul] at hmul; rwa [← hmul]

end PathProduct

end Papers.arxiv_1903_06521

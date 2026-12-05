module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Craig Gidney, "Approximate encoded
   permutations and piecewise quantum adders", arXiv:1905.08488,
   https://arxiv.org/abs/1905.08488. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Positivity

/-!
# Approximate Encoded Permutations: Definitions and Combining Operations

This module formalizes Section 2 definitions from Craig Gidney,
*Approximate encoded permutations and piecewise quantum adders* (`arXiv:1905.08488`),
including approximate encoded permutations, possible encodings, deviated cosets,
deviation, composition (`definition:composition`), concatenation (`definition:concatenation`),
and first-piece concatenation (`definition:first-piece-concatenation`), together with
finite iterated composition for sequences of compatible operations.

## Main definitions

* `Papers.arxiv_1905_08488.ApproxEncodedPerm`: an approximate encoded permutation
  `(G, u, E, v, C, L, f)` (Section 2, Definition 2.1).
* `Papers.arxiv_1905_08488.ApproxEncodedPerm.encodings`: possible encodings `Encodings_g(P)`
  (Section 2, Definition 2.2).
* `Papers.arxiv_1905_08488.ApproxEncodedPerm.deviated`: deviated coset `Deviated_g(P)`
  (Section 2, Definition 2.3).
* `Papers.arxiv_1905_08488.ApproxEncodedPerm.dev`: deviation `Dev(P)`
  (Section 2, Definition 2.4).
* `Papers.arxiv_1905_08488.ApproxEncodedPerm.comp`: composition `P₀ ∘ P₁`
  (`definition:composition`).
* `Papers.arxiv_1905_08488.ApproxEncodedPerm.concat`: concatenation `P₀ * P₁`
  (`definition:concatenation`, with the exact bijection leakage set `(L₁ × C₀) ⊕ L₀`).
* `Papers.arxiv_1905_08488.ApproxEncodedPerm.liftFirstPiece` and
  `Papers.arxiv_1905_08488.ApproxEncodedPerm.firstPieceConcat`: first-piece concatenation
  `P₀ *' P₁` (`definition:first-piece-concatenation`, propagating the action on the
  remaining factors and with leakage `L₀ × I_rest`).
* `Papers.arxiv_1905_08488.ApproxEncodedPerm.compList`: iterated composition of a list of
  compatible approximate encoded permutations sharing an encoder.
-/

public section

namespace Papers.arxiv_1905_08488

/-- An *approximate encoded permutation* `(G, u, E, v, C, L, f)` (Section 2, Definition 2.1):
a desired permutation `u` on unencoded values `G`, an encoded permutation `v` on encoded
values `E`, a set `C` of coset values, a set `L` of unencoded leakage values disjoint from
`G × C`, and a reversible encoder bijection `f : (G × C) ⊕ L ≃ E`. -/
@[ext]
structure ApproxEncodedPerm (G E C L : Type*) where
  /-- Desired permutation `u : G → G` over unencoded values. -/
  unencodedPerm : Equiv.Perm G
  /-- Permutation `v : E → E` over encoded values. -/
  encodedPerm : Equiv.Perm E
  /-- Reversible encoder bijection `f : (G × C) ⊕ L ≃ E`. -/
  encoder : (G × C) ⊕ L ≃ E

namespace ApproxEncodedPerm

section Basic

variable {G E E' C L : Type*}

/-- The identity approximate encoded permutation associated with a reversible encoder `f`. -/
def id (f : (G × C) ⊕ L ≃ E) : ApproxEncodedPerm G E C L where
  unencodedPerm := 1
  encodedPerm := 1
  encoder := f

@[simp]
theorem id_unencodedPerm (f : (G × C) ⊕ L ≃ E) : (id f).unencodedPerm = 1 := by rfl

@[simp]
theorem id_encodedPerm (f : (G × C) ⊕ L ≃ E) : (id f).encodedPerm = 1 := by rfl

@[simp]
theorem id_encoder (f : (G × C) ⊕ L ≃ E) : (id f).encoder = f := by rfl

/-- The *possible encodings* `Encodings_g(P) = { f(g, c) | c ∈ C }` of an input `g ∈ G`
with respect to `P` (Section 2, Definition 2.2). -/
def encodings (P : ApproxEncodedPerm G E C L) (g : G) : Set E :=
  Set.range fun c : C ↦ P.encoder (.inl (g, c))

/-- An encoded value `e` is a possible encoding of `g` iff `e = f(g, c)` for some `c ∈ C`. -/
theorem mem_encodings_iff (P : ApproxEncodedPerm G E C L) {g : G} {e : E} :
    e ∈ P.encodings g ↔ ∃ c : C, P.encoder (.inl (g, c)) = e := by
  rfl

/-- An encoded value `e` is a possible encoding of `g` iff `f⁻¹(e) = inl (g, c)` for some `c`. -/
theorem mem_encodings_iff_symm (P : ApproxEncodedPerm G E C L) {g : G} {e : E} :
    e ∈ P.encodings g ↔ ∃ c : C, P.encoder.symm e = .inl (g, c) := by
  rw [mem_encodings_iff]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, P.encoder.symm_apply_apply _⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [← hc, P.encoder.apply_symm_apply]⟩

/-- Every encoded input `f(g, c)` lies in `Encodings_g(P)`. -/
@[simp]
theorem encoder_inl_mem_encodings (P : ApproxEncodedPerm G E C L) (g : G) (c : C) :
    P.encoder (.inl (g, c)) ∈ P.encodings g := by
  exact ⟨c, rfl⟩

/-- The *deviated coset* `Deviated_g(P) = { c ∈ C | v(f(g, c)) ∉ Encodings_{u(g)}(P) }`
of an input `g ∈ G` with respect to `P` (Section 2, Definition 2.3). -/
def deviated (P : ApproxEncodedPerm G E C L) (g : G) : Set C :=
  { c : C | P.encodedPerm (P.encoder (.inl (g, c))) ∉ P.encodings (P.unencodedPerm g) }

/-- Characterization of membership in `Deviated_g(P)`. -/
theorem mem_deviated_iff (P : ApproxEncodedPerm G E C L) {g : G} {c : C} :
    c ∈ P.deviated g ↔
      P.encodedPerm (P.encoder (.inl (g, c))) ∉ P.encodings (P.unencodedPerm g) := by
  rfl

/-- A coset value `c` is not deviated at `g` iff `v(f(g, c)) = f(u(g), c')` for some `c' ∈ C`. -/
theorem not_mem_deviated_iff (P : ApproxEncodedPerm G E C L) {g : G} {c : C} :
    c ∉ P.deviated g ↔
      ∃ c' : C, P.encodedPerm (P.encoder (.inl (g, c))) =
        P.encoder (.inl (P.unencodedPerm g, c')) := by
  simp only [deviated, Set.mem_ofPred_eq, not_not, mem_encodings_iff]
  exact ⟨fun ⟨c', hc'⟩ ↦ ⟨c', hc'.symm⟩, fun ⟨c', hc'⟩ ↦ ⟨c', hc'.symm⟩⟩

/-- Equivalently, `c ∉ Deviated_g(P)` iff `f⁻¹(v(f(g, c))) = inl (u(g), c')` for some `c'`. -/
theorem not_mem_deviated_iff_symm (P : ApproxEncodedPerm G E C L) {g : G} {c : C} :
    c ∉ P.deviated g ↔
      ∃ c' : C, P.encoder.symm (P.encodedPerm (P.encoder (.inl (g, c)))) =
        .inl (P.unencodedPerm g, c') := by
  simp only [deviated, Set.mem_ofPred_eq, not_not, mem_encodings_iff_symm]

@[simp]
theorem deviated_id (f : (G × C) ⊕ L ≃ E) (g : G) : (id f).deviated g = ∅ := by
  ext c
  simp only [mem_deviated_iff, id_encodedPerm, id_unencodedPerm, Equiv.Perm.one_apply,
    Set.mem_empty_iff_false, iff_false, not_not]
  exact encoder_inl_mem_encodings (id f) g c

/-- The *deviation* `Dev(P) = max_{g ∈ G} |Deviated_g(P)| / |C|` of an approximate encoded
permutation `P` (Section 2, Definition 2.4). -/
noncomputable def dev [Fintype G] [Fintype C] (P : ApproxEncodedPerm G E C L) : ℝ :=
  ((Finset.univ.sup fun g : G ↦ (P.deviated g).ncard : ℕ) : ℝ) / (Fintype.card C : ℝ)

/-- Deviation is always nonnegative. -/
theorem dev_nonneg [Fintype G] [Fintype C] (P : ApproxEncodedPerm G E C L) : 0 ≤ P.dev := by
  unfold dev
  positivity

/-- The identity approximate encoded permutation has zero deviation. -/
@[simp]
theorem dev_id [Fintype G] [Fintype C] (f : (G × C) ⊕ L ≃ E) : (id f).dev = 0 := by
  simp [dev]

/-- For every input `g ∈ G`, the fraction `|Deviated_g(P)| / |C|` is at most `Dev(P)`. -/
theorem deviated_ncard_div_le_dev [Fintype G] [Fintype C]
    (P : ApproxEncodedPerm G E C L) (g : G) :
    ((P.deviated g).ncard : ℝ) / (Fintype.card C : ℝ) ≤ P.dev := by
  unfold dev
  have hle : (P.deviated g).ncard ≤ Finset.univ.sup fun g' : G ↦ (P.deviated g').ncard :=
    Finset.le_sup (f := fun g' : G ↦ (P.deviated g').ncard) (Finset.mem_univ g)
  gcongr

/-- Deviation is at most `1`. -/
theorem dev_le_one [Fintype G] [Fintype C] (P : ApproxEncodedPerm G E C L) : P.dev ≤ 1 := by
  unfold dev
  have hsup : (Finset.univ.sup fun g : G ↦ (P.deviated g).ncard) ≤ Fintype.card C := by
    refine Finset.sup_le fun g _ ↦ ?_
    simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ (P.deviated g))
      (Set.toFinite _)
  by_cases hC : Fintype.card C = 0
  · simp [hC]
  · have hpos : (0 : ℝ) < (Fintype.card C : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC)
    rw [div_le_one hpos]
    exact_mod_cast hsup

/-- Upper bound on `Dev(P)` from a uniform upper bound on `|Deviated_g(P)|`. -/
theorem dev_le_of_ncard_le [Fintype G] [Fintype C] (P : ApproxEncodedPerm G E C L) {k : ℕ}
    (hk : ∀ g : G, (P.deviated g).ncard ≤ k) :
    P.dev ≤ (k : ℝ) / (Fintype.card C : ℝ) := by
  unfold dev
  have hsup : (Finset.univ.sup fun g : G ↦ (P.deviated g).ncard) ≤ k :=
    Finset.sup_le fun g _ ↦ hk g
  gcongr

/-- Upper bound on `Dev(P)` from a uniform nonnegative bound on `|Deviated_g(P)| / |C|`. -/
theorem dev_le_of_forall [Fintype G] [Fintype C]
    (P : ApproxEncodedPerm G E C L) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ g : G, ((P.deviated g).ncard : ℝ) / (Fintype.card C : ℝ) ≤ ε) :
    P.dev ≤ ε := by
  by_cases hG : Nonempty G
  · obtain ⟨g₀⟩ := hG
    unfold dev
    have hne : (Finset.univ : Finset G).Nonempty := ⟨g₀, Finset.mem_univ g₀⟩
    obtain ⟨g, _, hg⟩ := Finset.exists_mem_eq_sup Finset.univ hne
      (fun x : G ↦ (P.deviated x).ncard)
    rw [hg]
    exact h g
  · have : IsEmpty G := not_nonempty_iff.mp hG
    have hzero : P.dev = 0 := by
      unfold dev
      simp [Finset.univ_eq_empty]
    rw [hzero]
    exact hε

/-- Characterization of `Dev(P) ≤ ε` on nonempty `G`. -/
theorem dev_le_iff [Fintype G] [Fintype C] [Nonempty G]
    (P : ApproxEncodedPerm G E C L) {ε : ℝ} :
    P.dev ≤ ε ↔ ∀ g : G, ((P.deviated g).ncard : ℝ) / (Fintype.card C : ℝ) ≤ ε := by
  constructor
  · intro h g
    exact (P.deviated_ncard_div_le_dev g).trans h
  · intro h
    obtain ⟨g₀⟩ := ‹Nonempty G›
    have hε : 0 ≤ ε := le_trans (by positivity) (h g₀)
    exact P.dev_le_of_forall hε h

/-- On nonempty `G`, `Dev(P)` equals the exact maximum `max_{g ∈ G} |Deviated_g(P)| / |C|`
(Definition 2.4). -/
theorem dev_eq_sup' [Fintype G] [Fintype C] [Nonempty G]
    (P : ApproxEncodedPerm G E C L) :
    P.dev =
      Finset.univ.sup' Finset.univ_nonempty
        (fun g : G ↦ ((P.deviated g).ncard : ℝ) / (Fintype.card C : ℝ)) := by
  apply le_antisymm
  · rw [P.dev_le_iff]
    intro g
    exact Finset.le_sup' (fun x : G ↦ ((P.deviated x).ncard : ℝ) / (Fintype.card C : ℝ))
      (Finset.mem_univ g)
  · exact Finset.sup'_le _ _ fun g _ ↦ P.deviated_ncard_div_le_dev g

/-- Relabeling the encoded carrier `E` by a bijection `e : E ≃ E'` conjugates `v` and
post-composes `f`. -/
def mapEncoded (P : ApproxEncodedPerm G E C L) (e : E ≃ E') :
    ApproxEncodedPerm G E' C L where
  unencodedPerm := P.unencodedPerm
  encodedPerm := e.symm.trans (P.encodedPerm.trans e)
  encoder := P.encoder.trans e

@[simp]
theorem mapEncoded_unencodedPerm (P : ApproxEncodedPerm G E C L) (e : E ≃ E') :
    (P.mapEncoded e).unencodedPerm = P.unencodedPerm := by rfl

@[simp]
theorem mapEncoded_encodedPerm (P : ApproxEncodedPerm G E C L) (e : E ≃ E') :
    (P.mapEncoded e).encodedPerm = e.symm.trans (P.encodedPerm.trans e) := by rfl

@[simp]
theorem mapEncoded_encoder (P : ApproxEncodedPerm G E C L) (e : E ≃ E') :
    (P.mapEncoded e).encoder = P.encoder.trans e := by rfl

/-- Relabeling the encoded space preserves deviated cosets identically. -/
@[simp]
theorem deviated_mapEncoded (P : ApproxEncodedPerm G E C L) (e : E ≃ E') (g : G) :
    (P.mapEncoded e).deviated g = P.deviated g := by
  ext c
  simp only [deviated, Set.mem_ofPred_eq, mem_encodings_iff, mapEncoded_unencodedPerm,
    mapEncoded_encodedPerm, mapEncoded_encoder, Equiv.trans_apply, Equiv.symm_apply_apply]
  constructor <;> intro h ⟨c', hc'⟩
  · exact h ⟨c', congrArg e hc'⟩
  · exact h ⟨c', e.injective hc'⟩

/-- Relabeling the encoded space preserves deviation identically. -/
@[simp]
theorem dev_mapEncoded [Fintype G] [Fintype C] (P : ApproxEncodedPerm G E C L) (e : E ≃ E') :
    (P.mapEncoded e).dev = P.dev := by
  simp [dev]

end Basic

section Operations

variable {G E E₀ E₁ I₀ I_rest C C₀ C₁ L L₀ L₁ : Type*}

/-- The *composition* `P₀ ∘ P₁` of two compatible approximate encoded permutations sharing the
same encoder `f` (`definition:composition`). -/
def comp (P₀ P₁ : ApproxEncodedPerm G E C L) (_h : P₀.encoder = P₁.encoder) :
    ApproxEncodedPerm G E C L where
  unencodedPerm := P₀.unencodedPerm * P₁.unencodedPerm
  encodedPerm := P₀.encodedPerm * P₁.encodedPerm
  encoder := P₁.encoder

@[simp]
theorem comp_unencodedPerm (P₀ P₁ : ApproxEncodedPerm G E C L) (h : P₀.encoder = P₁.encoder) :
    (P₀.comp P₁ h).unencodedPerm = P₀.unencodedPerm * P₁.unencodedPerm := by rfl

@[simp]
theorem comp_encodedPerm (P₀ P₁ : ApproxEncodedPerm G E C L) (h : P₀.encoder = P₁.encoder) :
    (P₀.comp P₁ h).encodedPerm = P₀.encodedPerm * P₁.encodedPerm := by rfl

@[simp]
theorem comp_encoder (P₀ P₁ : ApproxEncodedPerm G E C L) (h : P₀.encoder = P₁.encoder) :
    (P₀.comp P₁ h).encoder = P₁.encoder := by rfl

theorem comp_encoder_left (P₀ P₁ : ApproxEncodedPerm G E C L) (h : P₀.encoder = P₁.encoder) :
    (P₀.comp P₁ h).encoder = P₀.encoder := h.symm

/-- Iterated composition of a list of approximate encoded permutations sharing a common
encoder `f`. Applying `[P₀, P₁, ..., P_{k-1}]` performs `P_{k-1}` first and `P₀` last,
matching `List.prod` on `Equiv.Perm`. -/
def compList (f : (G × C) ⊕ L ≃ E) (ps : List (ApproxEncodedPerm G E C L)) :
    ApproxEncodedPerm G E C L where
  unencodedPerm := (ps.map ApproxEncodedPerm.unencodedPerm).prod
  encodedPerm := (ps.map ApproxEncodedPerm.encodedPerm).prod
  encoder := f

@[simp]
theorem compList_nil (f : (G × C) ⊕ L ≃ E) : compList f [] = id f := by rfl

@[simp]
theorem compList_encoder (f : (G × C) ⊕ L ≃ E) (ps : List (ApproxEncodedPerm G E C L)) :
    (compList f ps).encoder = f := by rfl

@[simp]
theorem compList_unencodedPerm (f : (G × C) ⊕ L ≃ E) (ps : List (ApproxEncodedPerm G E C L)) :
    (compList f ps).unencodedPerm = (ps.map ApproxEncodedPerm.unencodedPerm).prod := by rfl

@[simp]
theorem compList_encodedPerm (f : (G × C) ⊕ L ≃ E) (ps : List (ApproxEncodedPerm G E C L)) :
    (compList f ps).encodedPerm = (ps.map ApproxEncodedPerm.encodedPerm).prod := by rfl

/-- Prepending a compatible permutation `P` to `compList f ps` agrees with
`P.comp (compList f ps)`. -/
theorem compList_cons (f : (G × C) ⊕ L ≃ E) (P : ApproxEncodedPerm G E C L)
    (ps : List (ApproxEncodedPerm G E C L)) (hP : P.encoder = f) :
    compList f (P :: ps) = P.comp (compList f ps) (hP.trans (compList_encoder f ps).symm) := by
  ext <;> simp

/-- Canonical equivalence regrouping `(G × (C₀ × C₁)) ⊕ ((L₁ × C₀) ⊕ L₀)` into
`(((G × C₁) ⊕ L₁) × C₀) ⊕ L₀`, used to construct the reversible encoder of concatenation. -/
def concatDomainEquiv (G C₀ C₁ L₀ L₁ : Type*) :
    (G × (C₀ × C₁)) ⊕ ((L₁ × C₀) ⊕ L₀) ≃ (((G × C₁) ⊕ L₁) × C₀) ⊕ L₀ where
  toFun
    | .inl (g, (c₀, c₁)) => .inl (.inl (g, c₁), c₀)
    | .inr (.inl (l₁, c₀)) => .inl (.inr l₁, c₀)
    | .inr (.inr l₀) => .inr l₀
  invFun
    | .inl (.inl (g, c₁), c₀) => .inl (g, (c₀, c₁))
    | .inl (.inr l₁, c₀) => .inr (.inl (l₁, c₀))
    | .inr l₀ => .inr (.inr l₀)
  left_inv
    | .inl (_, (_, _)) => rfl
    | .inr (.inl (_, _)) => rfl
    | .inr (.inr _) => rfl
  right_inv
    | .inl (.inl (_, _), _) => rfl
    | .inl (.inr _, _) => rfl
    | .inr _ => rfl

/-- The *concatenation* `P₀ * P₁` of an outer approximate encoded permutation
`P₀ = (E₁, v₁, E₀, v₀, C₀, L₀, f₀)` around a compatible inner approximate encoded permutation
`P₁ = (G, u, E₁, v₁, C₁, L₁, f₁)` (`definition:concatenation`).

To ensure the combined encoder `f₂` is a bijection onto `E₀`, the leakage set is
`(L₁ × C₀) ⊕ L₀` (see `README.md`, Formalization Notes). On non-leakage inputs,
`f₂(g, (c₀, c₁)) = f₀(f₁(g, c₁), c₀)` exactly as in `definition:concatenation`. -/
def concat (P₀ : ApproxEncodedPerm E₁ E₀ C₀ L₀) (P₁ : ApproxEncodedPerm G E₁ C₁ L₁)
    (_h : P₀.unencodedPerm = P₁.encodedPerm) :
    ApproxEncodedPerm G E₀ (C₀ × C₁) ((L₁ × C₀) ⊕ L₀) where
  unencodedPerm := P₁.unencodedPerm
  encodedPerm := P₀.encodedPerm
  encoder :=
    (concatDomainEquiv G C₀ C₁ L₀ L₁).trans
      (((P₁.encoder.prodCongr (Equiv.refl C₀)).sumCongr (Equiv.refl L₀)).trans P₀.encoder)

@[simp]
theorem concat_unencodedPerm (P₀ : ApproxEncodedPerm E₁ E₀ C₀ L₀)
    (P₁ : ApproxEncodedPerm G E₁ C₁ L₁) (h : P₀.unencodedPerm = P₁.encodedPerm) :
    (P₀.concat P₁ h).unencodedPerm = P₁.unencodedPerm := by rfl

@[simp]
theorem concat_encodedPerm (P₀ : ApproxEncodedPerm E₁ E₀ C₀ L₀)
    (P₁ : ApproxEncodedPerm G E₁ C₁ L₁) (h : P₀.unencodedPerm = P₁.encodedPerm) :
    (P₀.concat P₁ h).encodedPerm = P₀.encodedPerm := by rfl

@[simp]
theorem concat_encoder_inl (P₀ : ApproxEncodedPerm E₁ E₀ C₀ L₀)
    (P₁ : ApproxEncodedPerm G E₁ C₁ L₁) (h : P₀.unencodedPerm = P₁.encodedPerm)
    (g : G) (c₀ : C₀) (c₁ : C₁) :
    (P₀.concat P₁ h).encoder (.inl (g, (c₀, c₁))) =
      P₀.encoder (.inl (P₁.encoder (.inl (g, c₁)), c₀)) := by rfl

/-- The combined encoder of `P₀.concat P₁` depends only on `P₀.encoder` and `P₁.encoder`. -/
theorem concat_encoder_congr {P₀ Q₀ : ApproxEncodedPerm E₁ E₀ C₀ L₀}
    {P₁ Q₁ : ApproxEncodedPerm G E₁ C₁ L₁}
    {hP : P₀.unencodedPerm = P₁.encodedPerm} {hQ : Q₀.unencodedPerm = Q₁.encodedPerm}
    (h₀ : P₀.encoder = Q₀.encoder) (h₁ : P₁.encoder = Q₁.encoder) :
    (P₀.concat P₁ hP).encoder = (Q₀.concat Q₁ hQ).encoder := by
  unfold concat
  dsimp only
  rw [h₀, h₁]

/-- Canonical equivalence regrouping `((I₀ × I_rest) × C₀) ⊕ (L₀ × I_rest)` into
`((I₀ × C₀) ⊕ L₀) × I_rest`, used to lift `P₀` onto the first factor of `I₀ × I_rest`. -/
def liftFirstPieceDomainEquiv (I₀ I_rest C₀ L₀ : Type*) :
    ((I₀ × I_rest) × C₀) ⊕ (L₀ × I_rest) ≃ ((I₀ × C₀) ⊕ L₀) × I_rest where
  toFun
    | .inl ((h₀, h_rest), c₀) => (.inl (h₀, c₀), h_rest)
    | .inr (l₀, h_rest) => (.inr l₀, h_rest)
  invFun
    | (.inl (h₀, c₀), h_rest) => .inl ((h₀, h_rest), c₀)
    | (.inr l₀, h_rest) => .inr (l₀, h_rest)
  left_inv
    | .inl ((_, _), _) => rfl
    | .inr (_, _) => rfl
  right_inv
    | (.inl (_, _), _) => rfl
    | (.inr _, _) => rfl

/-- Lifting an approximate encoded permutation `P₀` on the first factor `I₀` to the Cartesian
product `I₀ × I_rest` alongside an arbitrary permutation `i_rest` on `I_rest`.
This constructs the intermediate permutation `P₂` in `definition:first-piece-concatenation`,
acting by `i_rest` on `I_rest` and with exact bijection leakage set `L₀ × I_rest`. -/
def liftFirstPiece (P₀ : ApproxEncodedPerm I₀ E₀ C₀ L₀) (i_rest : Equiv.Perm I_rest) :
    ApproxEncodedPerm (I₀ × I_rest) (E₀ × I_rest) C₀ (L₀ × I_rest) where
  unencodedPerm := P₀.unencodedPerm.prodCongr i_rest
  encodedPerm := P₀.encodedPerm.prodCongr i_rest
  encoder :=
    (liftFirstPieceDomainEquiv I₀ I_rest C₀ L₀).trans
      (P₀.encoder.prodCongr (Equiv.refl I_rest))

@[simp]
theorem liftFirstPiece_unencodedPerm (P₀ : ApproxEncodedPerm I₀ E₀ C₀ L₀)
    (i_rest : Equiv.Perm I_rest) :
    (liftFirstPiece P₀ i_rest).unencodedPerm = P₀.unencodedPerm.prodCongr i_rest := by rfl

@[simp]
theorem liftFirstPiece_encodedPerm (P₀ : ApproxEncodedPerm I₀ E₀ C₀ L₀)
    (i_rest : Equiv.Perm I_rest) :
    (liftFirstPiece P₀ i_rest).encodedPerm = P₀.encodedPerm.prodCongr i_rest := by rfl

@[simp]
theorem liftFirstPiece_encoder_inl (P₀ : ApproxEncodedPerm I₀ E₀ C₀ L₀)
    (i_rest : Equiv.Perm I_rest) (h₀ : I₀) (h_rest : I_rest) (c₀ : C₀) :
    (liftFirstPiece P₀ i_rest).encoder (.inl ((h₀, h_rest), c₀)) =
      (P₀.encoder (.inl (h₀, c₀)), h_rest) := by rfl

/-- The *first-piece concatenation* `P₀ *' P₁ = P₂ * P₁` applying `P₀` to the first factor of
`P₁`'s Cartesian-product encoded space `I₀ × I_rest` (`definition:first-piece-concatenation`). -/
def firstPieceConcat (P₀ : ApproxEncodedPerm I₀ E₀ C₀ L₀)
    (P₁ : ApproxEncodedPerm G (I₀ × I_rest) C₁ L₁)
    (i_rest : Equiv.Perm I_rest)
    (h : P₁.encodedPerm = P₀.unencodedPerm.prodCongr i_rest) :
    ApproxEncodedPerm G (E₀ × I_rest) (C₀ × C₁) ((L₁ × C₀) ⊕ (L₀ × I_rest)) :=
  (liftFirstPiece P₀ i_rest).concat P₁ h.symm

@[simp]
theorem firstPieceConcat_unencodedPerm (P₀ : ApproxEncodedPerm I₀ E₀ C₀ L₀)
    (P₁ : ApproxEncodedPerm G (I₀ × I_rest) C₁ L₁) (i_rest : Equiv.Perm I_rest)
    (h : P₁.encodedPerm = P₀.unencodedPerm.prodCongr i_rest) :
    (firstPieceConcat P₀ P₁ i_rest h).unencodedPerm = P₁.unencodedPerm := by rfl

@[simp]
theorem firstPieceConcat_encodedPerm (P₀ : ApproxEncodedPerm I₀ E₀ C₀ L₀)
    (P₁ : ApproxEncodedPerm G (I₀ × I_rest) C₁ L₁) (i_rest : Equiv.Perm I_rest)
    (h : P₁.encodedPerm = P₀.unencodedPerm.prodCongr i_rest) :
    (firstPieceConcat P₀ P₁ i_rest h).encodedPerm = P₀.encodedPerm.prodCongr i_rest := by rfl

/-- By `definition:first-piece-concatenation`, `P₀ *' P₁ = P₂ * P₁` where
`P₂ = liftFirstPiece P₀ i_rest`. -/
theorem firstPieceConcat_eq_concat (P₀ : ApproxEncodedPerm I₀ E₀ C₀ L₀)
    (P₁ : ApproxEncodedPerm G (I₀ × I_rest) C₁ L₁) (i_rest : Equiv.Perm I_rest)
    (h : P₁.encodedPerm = P₀.unencodedPerm.prodCongr i_rest) :
    firstPieceConcat P₀ P₁ i_rest h =
      (liftFirstPiece P₀ i_rest).concat P₁
        ((liftFirstPiece_unencodedPerm P₀ i_rest).trans h.symm) := by
  rfl

/-- The encoder of `liftFirstPiece P₀ i_rest` depends only on `P₀.encoder`. -/
theorem liftFirstPiece_encoder_congr {P₀ Q₀ : ApproxEncodedPerm I₀ E₀ C₀ L₀}
    (i₁ i₂ : Equiv.Perm I_rest) (h₀ : P₀.encoder = Q₀.encoder) :
    (liftFirstPiece P₀ i₁).encoder = (liftFirstPiece Q₀ i₂).encoder := by
  unfold liftFirstPiece
  dsimp only
  rw [h₀]

/-- The encoder of `firstPieceConcat P₀ P₁ i_rest` depends only on `P₀.encoder` and `P₁.encoder`. -/
theorem firstPieceConcat_encoder_congr {P₀ Q₀ : ApproxEncodedPerm I₀ E₀ C₀ L₀}
    {P₁ Q₁ : ApproxEncodedPerm G (I₀ × I_rest) C₁ L₁}
    {i₁ i₂ : Equiv.Perm I_rest}
    {hP : P₁.encodedPerm = P₀.unencodedPerm.prodCongr i₁}
    {hQ : Q₁.encodedPerm = Q₀.unencodedPerm.prodCongr i₂}
    (h₀ : P₀.encoder = Q₀.encoder) (h₁ : P₁.encoder = Q₁.encoder) :
    (firstPieceConcat P₀ P₁ i₁ hP).encoder = (firstPieceConcat Q₀ Q₁ i₂ hQ).encoder := by
  rw [firstPieceConcat_eq_concat, firstPieceConcat_eq_concat]
  exact concat_encoder_congr (liftFirstPiece_encoder_congr i₁ i₂ h₀) h₁

end Operations

end ApproxEncodedPerm

end Papers.arxiv_1905_08488

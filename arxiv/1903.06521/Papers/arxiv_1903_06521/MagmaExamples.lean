module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Caucal, "On Cayley graphs of basic
   algebraic structures", arXiv:1903.06521 (v1), https://arxiv.org/abs/1903.06521v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1903_06521.Magmas

/-!
# Worked Magma Examples from Section 4

This module formalizes the two worked magma examples from Section 4 (*Generalized Cayley graphs of
magmas*) of Didier Caucal, *On Cayley graphs of basic algebraic structures* (`arXiv:1903.06521v1`),
under standard Lean axioms:

1. **The integer subtraction magma `(ℤ, m · n = -m + n)`**: `0` is the unique left identity, no
   right identity exists, its `{1, 2}`-Cayley graph is a simple Caucal graph whose
   loop-propagating vertices are `{ m ∈ ℤ | m ≠ 1 }`, and it equals the `{1, 2}`-Cayley graph of
   the unital magma `(ℤ, ×₀)`.
2. **The four-element commutative unital magma `({r, p, q, s}, ×_r)`**: its `{p, q}`-Cayley graph
   is a deterministic, source-complete, simple, loop-propagating Caucal graph in which `r` is
   locally commutative, while `p →^{ab} q` and `p →^{ba} p` show the graph is not commutative.

## Main declarations

- `subtractionMagmaMul`, `unitalSubtractionMagma`, `subtractionCayleyEmb`,
  `example_subtraction_magma`
- `FourMagma`, `FourMagma.mul`, `fourMagmaEmb`, `fourMagmaGraph`,
  `example_fourElement_commUnitalMagma`

## Source correspondence

- Section 4 (`cayleyter.tex`, lines 1175–1195): `example_subtraction_magma`.
- Section 4 (`cayleyter.tex`, lines 1306–1332): `FourMagma`,
  `example_fourElement_commUnitalMagma`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1903_06521

open LabeledGraph

section WorkedExamples

/-- The integer subtraction magma `(ℤ, m · n = -m + n)`. -/
@[expose, instance_reducible]
def subtractionMagmaMul : Mul ℤ where
  mul m n := -m + n

/-- Multiplication formula for `subtractionMagmaMul`. -/
@[simp]
theorem subtractionMagmaMul_mul (m n : ℤ) :
    @HMul.hMul ℤ ℤ ℤ (@instHMul ℤ subtractionMagmaMul) m n = -m + n :=
  rfl

/-- Unital magma `(ℤ, ×_0)` realizing the `{1, 2}`-Cayley graph of `subtractionMagmaMul`. -/
@[expose, instance_reducible]
def unitalSubtractionMagma : MulOneClass ℤ where
  one := 0
  mul m n :=
    if m = 0 then n
    else if n = 0 then m
    else if n = 1 ∨ n = 2 then -m + n
    else 0
  one_mul n := by
    change (if (0 : ℤ) = 0 then n else _) = n
    simp
  mul_one m := by
    change (if m = 0 then (0 : ℤ) else if (0 : ℤ) = 0 then m else _) = m
    by_cases hm : m = 0 <;> simp [hm]

/-- Multiplication formula for `unitalSubtractionMagma`. -/
@[simp]
theorem unitalSubtractionMagma_mul (m n : ℤ) :
    @HMul.hMul ℤ ℤ ℤ (@instHMul ℤ unitalSubtractionMagma.toMul) m n =
      (if m = 0 then n else if n = 0 then m else if n = 1 ∨ n = 2 then -m + n else 0) :=
  rfl

/-- Embedding of the generating set `{1, 2} ⊆ ℤ` into `Bool` (`1 ↦ false`, `2 ↦ true`). -/
def subtractionCayleyEmb : ({1, 2} : Set ℤ) ↪ Bool where
  toFun q := decide (q.1 = 2)
  inj' := by
    rintro ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ h
    apply Subtype.ext
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp_all

/-- Evaluation of `subtractionCayleyEmb`. -/
@[simp]
theorem subtractionCayleyEmb_apply (q : ({1, 2} : Set ℤ)) :
    subtractionCayleyEmb q = decide (q.1 = 2) := by
  rfl

/-- Worked example on `(ℤ, m · n = -m + n)`: `0` is the unique left identity, no right identity
exists, the generalized Cayley graph on `{1, 2}` is a simple Caucal graph whose loop-propagating
vertices are precisely `{ m ∈ ℤ | m ≠ 1 }`, and it coincides with the generalized Cayley graph on
`{1, 2}` of the unital magma `unitalSubtractionMagma`. -/
theorem example_subtraction_magma :
    @IsLeftIdentity ℤ subtractionMagmaMul 0 ∧
    (∀ e : ℤ, @IsLeftIdentity ℤ subtractionMagmaMul e → e = 0) ∧
    (¬ ∃ e : ℤ, ∀ m : ℤ,
      @HMul.hMul ℤ ℤ ℤ (@instHMul ℤ subtractionMagmaMul) m e = m) ∧
    (@generalizedCayleyGraph ℤ subtractionMagmaMul ({1, 2} : Set ℤ) Bool
      subtractionCayleyEmb).IsCaucalGraph ∧
    (@generalizedCayleyGraph ℤ subtractionMagmaMul ({1, 2} : Set ℤ) Bool
      subtractionCayleyEmb).IsSimple ∧
    (∀ m : ℤ,
      (@generalizedCayleyGraph ℤ subtractionMagmaMul ({1, 2} : Set ℤ) Bool
        subtractionCayleyEmb).IsLoopPropagatingVertex m ↔ m ≠ 1) ∧
    @generalizedCayleyGraph ℤ subtractionMagmaMul ({1, 2} : Set ℤ) Bool subtractionCayleyEmb =
      @generalizedCayleyGraph ℤ unitalSubtractionMagma.toMul ({1, 2} : Set ℤ) Bool
        subtractionCayleyEmb := by
  let G := @generalizedCayleyGraph ℤ subtractionMagmaMul ({1, 2} : Set ℤ) Bool subtractionCayleyEmb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [@isLeftIdentity_iff ℤ subtractionMagmaMul]
    intro n; simp
  · intro e he
    have h0 := (@isLeftIdentity_iff ℤ subtractionMagmaMul e).mp he 0
    simp only [subtractionMagmaMul_mul] at h0; omega
  · rintro ⟨e, he⟩
    have h0 := he 0; have h1 := he 1
    simp only [subtractionMagmaMul_mul] at h0 h1; omega
  · rw [isCaucalGraph_iff, noIsolated_iff, nonempty_iff]
    refine ⟨fun s ↦ (G.mem_vertices_iff s).mpr ⟨false, -s + 1, Or.inl
      ((@generalizedCayleyGraph_edge ℤ subtractionMagmaMul _ _ _ s false (-s + 1)).mpr
        ⟨⟨1, Or.inl rfl⟩, rfl, rfl⟩)⟩,
      ⟨0, false, 1, (@generalizedCayleyGraph_edge ℤ subtractionMagmaMul _ _ _ 0 false 1).mpr
        ⟨⟨1, Or.inl rfl⟩, rfl, by simp⟩⟩⟩
  · rw [isSimple_iff]
    intro s; rw [isOutSimpleVertex_iff]; intro a b t h₁ h₂
    rw [@generalizedCayleyGraph_edge ℤ subtractionMagmaMul] at h₁ h₂
    obtain ⟨q₁, rfl, h₁⟩ := h₁
    obtain ⟨q₂, rfl, h₂⟩ := h₂
    simp only [subtractionMagmaMul_mul] at h₁ h₂
    have hq : q₁ = q₂ := Subtype.ext (by omega)
    rw [hq]
  · intro m; rw [isLoopPropagatingVertex_iff]
    refine ⟨fun h hm ↦ ?_, fun hm a hloop ↦ ?_⟩
    · subst hm
      have hloop : G.Edge 1 true 1 :=
        (@generalizedCayleyGraph_edge ℤ subtractionMagmaMul _ _ _ 1 true 1).mpr
          ⟨⟨2, Or.inr rfl⟩, rfl, by simp⟩
      have h0 : G.Edge 0 true 0 := h hloop 0
      rw [@generalizedCayleyGraph_edge ℤ subtractionMagmaMul] at h0
      obtain ⟨⟨q, hq⟩, hqb, hmul⟩ := h0
      simp only [subtractionCayleyEmb_apply, subtractionMagmaMul_mul,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hq hqb hmul
      rcases hq with rfl | rfl <;> simp_all
    · rw [@generalizedCayleyGraph_edge ℤ subtractionMagmaMul] at hloop
      obtain ⟨⟨q, hq⟩, _, hmul⟩ := hloop
      simp only [subtractionMagmaMul_mul, Set.mem_insert_iff, Set.mem_singleton_iff] at hq hmul
      rcases hq with rfl | rfl <;> omega
  · ext p a t
    rw [@generalizedCayleyGraph_edge ℤ subtractionMagmaMul,
      @generalizedCayleyGraph_edge ℤ unitalSubtractionMagma.toMul]
    constructor <;> rintro ⟨⟨q, hq⟩, rfl, rfl⟩ <;> refine ⟨⟨q, hq⟩, rfl, ?_⟩ <;>
      simp only [subtractionMagmaMul_mul, unitalSubtractionMagma_mul,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢ <;>
      (rcases hq with rfl | rfl <;> split_ifs <;> omega)

/-- Carrier `{r, p, q, s}` of Caucal's four-element commutative unital magma example. -/
inductive FourMagma : Type
  | r
  | p
  | q
  | s
  deriving DecidableEq

/-- Multiplication table on `FourMagma` with identity `r`. -/
@[expose]
def FourMagma.mul : FourMagma → FourMagma → FourMagma
  | .r, x => x
  | x, .r => x
  | .p, .p => .r
  | .p, .q => .s
  | .p, .s => .p
  | .q, .p => .s
  | .q, .q => .r
  | .q, .s => .q
  | .s, .p => .p
  | .s, .q => .q
  | .s, .s => .r

/-- Commutative magma structure on `FourMagma`. -/
instance FourMagma.instCommMagma : CommMagma FourMagma where
  mul := FourMagma.mul
  mul_comm x y := by cases x <;> cases y <;> rfl

/-- Evaluation of multiplication on `FourMagma`. -/
@[simp]
theorem FourMagma.mul_eq (x y : FourMagma) : x * y = FourMagma.mul x y :=
  rfl

/-- Embedding of `{p, q} ⊆ FourMagma` into `Bool` (`p ↦ false`, `q ↦ true`). -/
def fourMagmaEmb : ({FourMagma.p, FourMagma.q} : Set FourMagma) ↪ Bool where
  toFun x := decide (x.1 = .q)
  inj' := by
    rintro ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ h
    apply Subtype.ext
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp_all

/-- Evaluation of `fourMagmaEmb`. -/
@[simp]
theorem fourMagmaEmb_apply (x : ({FourMagma.p, FourMagma.q} : Set FourMagma)) :
    fourMagmaEmb x = decide (x.1 = .q) := by
  rfl

/-- Generalized Cayley graph `\mathcal{C}\llbracket \{p,q,r,s\}, \{p,q\} \rrbracket` of
`FourMagma`. -/
def fourMagmaGraph : LabeledGraph FourMagma Bool :=
  generalizedCayleyGraph FourMagma {FourMagma.p, FourMagma.q} fourMagmaEmb

/-- Edge characterization of `fourMagmaGraph`. -/
@[simp]
theorem fourMagmaGraph_edge (x : FourMagma) (b : Bool) (y : FourMagma) :
    fourMagmaGraph.Edge x b y ↔
      ∃ x₀ : ({FourMagma.p, FourMagma.q} : Set FourMagma),
        fourMagmaEmb x₀ = b ∧ x * x₀.1 = y := by
  simp [fourMagmaGraph]

/-- Worked example on `{r, p, q, s}`: `(FourMagma, *)` is a commutative unital magma with identity
`r`, its `{p, q}`-Cayley graph is a deterministic, source-complete, simple, loop-propagating
Caucal graph in which `r` is locally commutative, while `p →^{ab} q` and `p →^{ba} p` witness that
the graph itself is not commutative. -/
theorem example_fourElement_commUnitalMagma :
    IsIdentity FourMagma.r ∧
    fourMagmaGraph.IsCaucalGraph ∧
    fourMagmaGraph.IsDeterministic ∧
    fourMagmaGraph.IsSourceComplete ∧
    fourMagmaGraph.IsSimple ∧
    (∀ v : FourMagma, fourMagmaGraph.IsLoopPropagatingVertex v) ∧
    fourMagmaGraph.IsLocallyCommutativeVertex .r ∧
    fourMagmaGraph.StepWord .p (FreeMonoid.of false * FreeMonoid.of true) .q ∧
    fourMagmaGraph.StepWord .p (FreeMonoid.of true * FreeMonoid.of false) .p ∧
    ¬ fourMagmaGraph.IsCommutative := by
  have hid : IsIdentity FourMagma.r := by
    rw [isIdentity_iff]
    exact ⟨fun x ↦ by cases x <;> rfl, fun x ↦ by cases x <;> rfl⟩
  have hleft : IsLeftIdentity FourMagma.r :=
    (isLeftIdentity_iff _).mpr ((isIdentity_iff _).mp hid).1
  have hp_ab : fourMagmaGraph.StepWord .p (FreeMonoid.of false * FreeMonoid.of true) .q :=
    (fourMagmaGraph.stepWord_of_mul .p .q false _).mpr
      ⟨.r, (fourMagmaGraph_edge .p false .r).mpr ⟨⟨.p, Or.inl rfl⟩, rfl, rfl⟩,
        (fourMagmaGraph.stepWord_of .r true .q).mpr
          ((fourMagmaGraph_edge .r true .q).mpr ⟨⟨.q, Or.inr rfl⟩, rfl, rfl⟩)⟩
  have hp_ba : fourMagmaGraph.StepWord .p (FreeMonoid.of true * FreeMonoid.of false) .p :=
    (fourMagmaGraph.stepWord_of_mul .p .p true _).mpr
      ⟨.s, (fourMagmaGraph_edge .p true .s).mpr ⟨⟨.q, Or.inr rfl⟩, rfl, rfl⟩,
        (fourMagmaGraph.stepWord_of .s false .p).mpr
          ((fourMagmaGraph_edge .s false .p).mpr ⟨⟨.p, Or.inl rfl⟩, rfl, rfl⟩)⟩
  refine ⟨hid, ?_, generalizedCayleyGraph_isDeterministic FourMagma _ fourMagmaEmb,
    generalizedCayleyGraph_isSourceComplete FourMagma _ fourMagmaEmb, ?_, ?_,
    generalizedCayleyGraph_leftIdentity_isLocallyCommutative _ fourMagmaEmb hleft,
    hp_ab, hp_ba, ?_⟩
  · rw [isCaucalGraph_iff, noIsolated_iff, nonempty_iff]
    exact ⟨fun v ↦ (fourMagmaGraph.mem_vertices_iff v).mpr ⟨false, v * .p, Or.inl
      ((fourMagmaGraph_edge v false (v * .p)).mpr ⟨⟨.p, Or.inl rfl⟩, rfl, rfl⟩)⟩,
      ⟨.r, false, .p, (fourMagmaGraph_edge .r false .p).mpr ⟨⟨.p, Or.inl rfl⟩, rfl, rfl⟩⟩⟩
  · rw [isSimple_iff]; intro v; rw [isOutSimpleVertex_iff]; intro a b t h₁ h₂
    rw [fourMagmaGraph_edge] at h₁ h₂
    obtain ⟨⟨x₁, h₁⟩, rfl, rfl⟩ := h₁
    obtain ⟨⟨x₂, h₂⟩, rfl, heq⟩ := h₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> cases v <;> simp_all [FourMagma.mul]
  · intro v; rw [isLoopPropagatingVertex_iff]; intro a hloop
    rw [fourMagmaGraph_edge] at hloop
    obtain ⟨⟨x₀, hx₀⟩, _, hloop⟩ := hloop
    simp only [FourMagma.mul_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hx₀ hloop
    rcases hx₀ with rfl | rfl <;> cases v <;> cases hloop
  · intro hcomm
    have hp_comm := (fourMagmaGraph.isCommutativeVertex_iff .p).mp
      (fourMagmaGraph.isCommutative_iff.mp hcomm .p)
    have hstep : CommStep (FreeMonoid.of false * FreeMonoid.of true)
        (FreeMonoid.of true * FreeMonoid.of false) :=
      (commStep_iff _ _).mpr ⟨1, 1, false, true, by simp, by simp⟩
    have hcongr : CommCongr (FreeMonoid.of false * FreeMonoid.of true)
        (FreeMonoid.of true * FreeMonoid.of false) :=
      (commCongr_iff _ _).mpr (Relation.EqvGen.rel _ _ hstep)
    have hp_ba_q := hp_comm hp_ab hcongr
    rw [stepWord_of_mul] at hp_ba_q
    obtain ⟨x, hpx, hxq⟩ := hp_ba_q
    rw [fourMagmaGraph_edge] at hpx
    rw [stepWord_of, fourMagmaGraph_edge] at hxq
    obtain ⟨⟨x₁, h₁⟩, hx₁, rfl⟩ := hpx
    obtain ⟨⟨x₂, h₂⟩, hx₂, heq⟩ := hxq
    simp only [fourMagmaEmb_apply, Set.mem_insert_iff, Set.mem_singleton_iff] at h₁ h₂ hx₁ hx₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp_all [FourMagma.mul]

end WorkedExamples

end Papers.arxiv_1903_06521

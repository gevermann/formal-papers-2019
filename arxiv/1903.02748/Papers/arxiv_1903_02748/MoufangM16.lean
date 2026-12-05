module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Nagy, David Michael Roberts,
   "(Re)constructing Code Loops", arXiv:1903.02748, https://arxiv.org/abs/1903.02748, DOI:
   https://doi.org/10.1080/00029890.2021.1852047. Original paper copyright (c) 2019-2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Algebra.Loop.CodeCocycle
public import Papers.arxiv_1903_02748.CodesAndGolay

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Twisted Extensions, Moufang Properties, and the 16-Element Moufang Code Loop $M_{16}$

This module formalizes Section 3 ("Twisted cocycles and loops"), Example 1 (Figure 2), and
Example 4 of Ben Nagy and David Michael Roberts, *(Re)constructing Code Loops* (`arXiv:1903.02748`):

1. **Twisted central extensions and general Moufang laws**: explicit verification on
   $\mathbb{F}_2 \times_{\alpha} V$ that any normalized twisted cocycle defines a `Loop` with
   identity `(0, 0)`, surjective projection homomorphism onto `Multiplicative V`, kernel
   `Set.range (inl ...)` coinciding with `{x | x.snd = 0}`, and a `Group` when the twisting
   function vanishes; plus general Moufang consequences (left/right alternative laws, cube
   associativity `x * (x * x) = (x * x) * x`, and unique two-sided inverses).
2. **The 16-element Moufang loop `MoufangM16` and Figure 2**: explicit polynomial cocycle
   `m16Cocycle` on $\mathbb{F}_2^3$, agreement across all $64$ entries with the $8 \times 8$ array
   `m16FigureTable`, proof that `MoufangM16` has order $16$ and is non-associative, explicit
   construction of Chein's loop `CheinM16` ($M_{16}(C_2 \times C_4)$) with its index-$2$ group
   `cheinSubgroupHom`, explicit loop isomorphism `cheinM16MulEquiv : CheinM16 ≃* MoufangM16`,
   and splitting of the subloop restricted to $U = \mathrm{span}\{100, 010\}$ as a direct product
   group $\mathbb{F}_2 \times U$ of order $8$.
3. **Realizing `MoufangM16` as a code loop over `m16Code`**: proof that
   `m16CodeCocycle u v := m16Cocycle (m16CodeBasis.repr u) (m16CodeBasis.repr v)` is a code
   cocycle on the doubly even subcode $\mathcal{C} = \mathrm{span}\{b_{10}, b_{11}, b_{12}\}$ of
   the extended binary Golay code, yielding explicit loop isomorphisms into
   `Loop.CodeLoop m16Code m16CodeCocycle` and proving both `MoufangM16` and `CheinM16` are
   Moufang code loops.

## Main declarations

- `Papers.arxiv_1903_02748.centralTwist_one_eq`,
  `Papers.arxiv_1903_02748.centralTwist_proj_surjective`,
  `Papers.arxiv_1903_02748.ker_proj_eq_snd_zero`,
  `Papers.arxiv_1903_02748.ker_proj_eq_range_inl`,
  `Papers.arxiv_1903_02748.centralTwistGroupOfTwistEqZero`,
  `Papers.arxiv_1903_02748.centralTwist_mul_assoc_of_twist_eq_zero`: central twisted extensions
  $\mathbb{F}_2 \times_{\alpha} V$.
- `Papers.arxiv_1903_02748.moufang_left_alt`, `Papers.arxiv_1903_02748.moufang_right_alt`,
  `Papers.arxiv_1903_02748.moufang_cube_assoc`,
  `Papers.arxiv_1903_02748.moufang_existsUnique_inv`: alternative laws, cube associativity, and
  unique two-sided inverses in arbitrary Moufang loops.
- `Papers.arxiv_1903_02748.m16Cocycle`, `Papers.arxiv_1903_02748.m16Label`,
  `Papers.arxiv_1903_02748.m16LabelEquiv`, `Papers.arxiv_1903_02748.m16FigureTable`,
  `Papers.arxiv_1903_02748.m16Cocycle_eq_figureTable`,
  `Papers.arxiv_1903_02748.MoufangM16`, `Papers.arxiv_1903_02748.instLoopMoufangM16`,
  `Papers.arxiv_1903_02748.natCard_moufangM16`,
  `Papers.arxiv_1903_02748.not_mul_assoc_moufangM16`: Figure 2 twisted cocycle and `MoufangM16`.
- `Papers.arxiv_1903_02748.CheinM16`, `Papers.arxiv_1903_02748.instLoopCheinM16`,
  `Papers.arxiv_1903_02748.natCard_cheinM16`, `Papers.arxiv_1903_02748.cheinSubgroupHom`,
  `Papers.arxiv_1903_02748.cheinSubgroupHom_injective`,
  `Papers.arxiv_1903_02748.range_cheinSubgroupHom`, `Papers.arxiv_1903_02748.cheinM16MulEquiv`,
  `Papers.arxiv_1903_02748.not_mul_assoc_cheinM16`: Chein's $M_{16}(C_2 \times C_4)$ and explicit
  isomorphism with `MoufangM16`.
- `Papers.arxiv_1903_02748.m16SubspaceU`, `Papers.arxiv_1903_02748.mem_m16SubspaceU_iff`,
  `Papers.arxiv_1903_02748.m16Cocycle_eq_zero_of_mem_U`,
  `Papers.arxiv_1903_02748.instLoopMoufangM16RestrictU`,
  `Papers.arxiv_1903_02748.moufangM16RestrictEquivProd`,
  `Papers.arxiv_1903_02748.moufangM16Restrict_mul_assoc`,
  `Papers.arxiv_1903_02748.moufangM16RestrictGroup`,
  `Papers.arxiv_1903_02748.natCard_moufangM16Restrict`: direct-product group restriction
  $M|_U \simeq \mathbb{F}_2 \times U$.
- `Papers.arxiv_1903_02748.m16CodeCocycle`,
  `Papers.arxiv_1903_02748.isCodeCocycle_m16CodeCocycle`,
  `Papers.arxiv_1903_02748.instLoopM16CodeLoop`,
  `Papers.arxiv_1903_02748.moufangM16EquivCodeLoop`,
  `Papers.arxiv_1903_02748.isMoufang_moufangM16`,
  `Papers.arxiv_1903_02748.isMoufang_cheinM16`,
  `Papers.arxiv_1903_02748.isCodeLoop_moufangM16`,
  `Papers.arxiv_1903_02748.isCodeLoop_cheinM16`: realization as a code loop on `m16Code`.

## Source correspondence

- `code_loops_sandbox.tex` (`arXiv:1903.02748`):
  - Section 3 (lines 194–240, Eq. (2), Lemma 1 at lines 218–221, Moufang properties at lines
    227–240): `centralTwist_one_eq`, `centralTwist_proj_surjective`, `ker_proj_eq_snd_zero`,
    `ker_proj_eq_range_inl`, `centralTwistGroupOfTwistEqZero`,
    `centralTwist_mul_assoc_of_twist_eq_zero`, `moufang_left_alt`, `moufang_right_alt`,
    `moufang_cube_assoc`, `moufang_existsUnique_inv`.
  - Section 3, Example 1 (Figure 2, lines 242–258): `m16Cocycle`, `m16FigureTable`,
    `m16Cocycle_eq_figureTable`, `MoufangM16`, `instLoopMoufangM16`, `natCard_moufangM16`,
    `not_mul_assoc_moufangM16`, `CheinM16`, `instLoopCheinM16`, `natCard_cheinM16`,
    `cheinSubgroupHom`, `cheinM16MulEquiv`, `m16SubspaceU`, `m16Cocycle_eq_zero_of_mem_U`,
    `moufangM16RestrictEquivProd`.
  - Section 4, Example 4 (lines 342–344): `m16CodeCocycle`, `isCodeCocycle_m16CodeCocycle`,
    `moufangM16EquivCodeLoop`, `isMoufang_moufangM16`, `isMoufang_cheinM16`,
    `isCodeLoop_moufangM16`, `isCodeLoop_cheinM16`.
-/

@[expose] public section

namespace Papers.arxiv_1903_02748

open TauCeti

/-! ### 1. Central Twisted Extensions $\mathbb{F}_2 \times_{\alpha} V$ and Moufang Laws -/

section TwistedExtensions

variable {V : Type*} [AddCommGroup V]

/-- The identity element of the central twisted extension $\mathbb{F}_2 \times_{\alpha} V$ is
`⟨0, 0⟩`. -/
theorem centralTwist_one_eq {f : V → V → V → ZMod 2} {α : V → V → ZMod 2}
    (hα : Loop.IsTwistedCocycle f α) :
    let _ : Loop (Loop.CentralTwist V (ZMod 2) α) := Loop.CentralTwist.loopOfTwisted hα
    (1 : Loop.CentralTwist V (ZMod 2) α) = ⟨0, 0⟩ := by
  let _ : Loop (Loop.CentralTwist V (ZMod 2) α) := Loop.CentralTwist.loopOfTwisted hα
  exact Loop.CentralTwist.ext
    (Loop.CentralTwist.one_fst hα.zero_left hα.zero_right)
    (Loop.CentralTwist.one_snd hα.zero_left hα.zero_right)

/-- The canonical projection `Loop.CentralTwist.proj : CentralTwist V (ZMod 2) α →*
Multiplicative V` is surjective. -/
theorem centralTwist_proj_surjective {f : V → V → V → ZMod 2} {α : V → V → ZMod 2}
    (hα : Loop.IsTwistedCocycle f α) :
    Function.Surjective (Loop.CentralTwist.proj hα.zero_left hα.zero_right) := by
  let _ : Loop (Loop.CentralTwist V (ZMod 2) α) := Loop.CentralTwist.loopOfTwisted hα
  exact (Loop.CentralTwist.isNuclearExtension hα.zero_left hα.zero_right).isExtension.surjective

/-- The kernel `{x | proj x = 1}` of the projection on $\mathbb{F}_2 \times_{\alpha} V$ equals
`{x | x.snd = 0}`. -/
theorem ker_proj_eq_snd_zero {f : V → V → V → ZMod 2} {α : V → V → ZMod 2}
    (hα : Loop.IsTwistedCocycle f α) :
    {x : Loop.CentralTwist V (ZMod 2) α |
        Loop.CentralTwist.proj hα.zero_left hα.zero_right x = 1} =
      {x : Loop.CentralTwist V (ZMod 2) α | x.snd = 0} := by
  ext x
  change Multiplicative.ofAdd x.snd = 1 ↔ x.snd = 0
  exact ⟨fun h ↦ congrArg Multiplicative.toAdd h, fun h ↦ congrArg Multiplicative.ofAdd h⟩

/-- The kernel `{x | x.snd = 0}` of the projection $\mathbb{F}_2 \times_{\alpha} V \to V$ equals
`Set.range (Loop.CentralTwist.inl ...)`. -/
theorem ker_proj_eq_range_inl {f : V → V → V → ZMod 2} {α : V → V → ZMod 2}
    (hα : Loop.IsTwistedCocycle f α) :
    {x : Loop.CentralTwist V (ZMod 2) α | x.snd = 0} =
      Set.range (Loop.CentralTwist.inl hα.zero_left hα.zero_right) := by
  let _ : Loop (Loop.CentralTwist V (ZMod 2) α) := Loop.CentralTwist.loopOfTwisted hα
  rw [← ker_proj_eq_snd_zero hα]
  exact (Loop.CentralTwist.isNuclearExtension hα.zero_left
    hα.zero_right).isExtension.range_eq_ker.symm

/-- When the twisting function `f` vanishes identically, `Loop.CentralTwist V (ZMod 2) α` forms a
`Group`. -/
@[instance_reducible]
def centralTwistGroupOfTwistEqZero {f : V → V → V → ZMod 2} {α : V → V → ZMod 2}
    (hα : Loop.IsTwistedCocycle f α) (hf : f = 0) :
    Group (Loop.CentralTwist V (ZMod 2) α) :=
  Loop.CentralTwist.groupOfIsNormalizedCocycle
    ⟨hα.zero_left, hα.zero_right, fun u v w ↦ by rw [hα.cocycle_eq u v w, hf]; rfl⟩

/-- Multiplication in `Loop.CentralTwist V (ZMod 2) α` is associative whenever the twisting
function `f` vanishes identically. -/
theorem centralTwist_mul_assoc_of_twist_eq_zero {f : V → V → V → ZMod 2} {α : V → V → ZMod 2}
    (hα : Loop.IsTwistedCocycle f α) (hf : f = 0) :
    let _ : Loop (Loop.CentralTwist V (ZMod 2) α) := Loop.CentralTwist.loopOfTwisted hα
    ∀ x y z : Loop.CentralTwist V (ZMod 2) α, (x * y) * z = x * (y * z) := by
  let _ : Loop (Loop.CentralTwist V (ZMod 2) α) := Loop.CentralTwist.loopOfTwisted hα
  have hnorm : Loop.IsNormalizedCocycle α :=
    ⟨hα.zero_left, hα.zero_right, fun u v w ↦ by rw [hα.cocycle_eq u v w, hf]; rfl⟩
  exact (Loop.CentralTwist.mul_assoc_iff hα.zero_left hα.zero_right).mpr hnorm

end TwistedExtensions

section MoufangProperties

variable {L : Type*} [Loop L]

/-- Left alternative law in any Moufang loop: `x * (x * y) = (x * x) * y`. -/
theorem moufang_left_alt (hM : Loop.IsMoufang L) (x y : L) : x * (x * y) = (x * x) * y := by
  simpa only [one_mul, mul_one] using hM x 1 y

/-- Right alternative law in any Moufang loop: `(y * x) * x = y * (x * x)`. -/
theorem moufang_right_alt (hM : Loop.IsMoufang L) (x y : L) : (y * x) * x = y * (x * x) := by
  simpa only [mul_one] using hM.isRightBol x 1 y

/-- Cube associativity in any Moufang loop: `x * (x * x) = (x * x) * x`. -/
theorem moufang_cube_assoc (hM : Loop.IsMoufang L) (x : L) : x * (x * x) = (x * x) * x :=
  (hM.flexible x x).symm

/-- In any Moufang loop, every element has a unique two-sided inverse (its left and right inverses
coincide and are unique). -/
theorem moufang_existsUnique_inv (hM : Loop.IsMoufang L) (x : L) :
    ∃! y : L, x * y = 1 ∧ y * x = 1 :=
  ⟨Loop.leftInv x,
    ⟨hM.hasInverseProperty.hasTwoSidedInverses.mul_leftInv x, Loop.leftInv_mul x⟩,
    fun _ hy ↦ (Loop.leftInv_eq_iff.mpr hy.2).symm⟩

end MoufangProperties

/-! ### 2. The 16-Element Moufang Loop `MoufangM16` and Figure 2 -/

/-- Explicit polynomial formula for the twisted $2$-cocycle on $\mathbb{F}_2^3$ defining the
16-element Moufang loop `MoufangM16`:
$\mu(x, y) = x_0 y_2 + x_1 y_2 + x_0 x_1 y_2 + x_0 x_2 y_1 + x_1 x_2 y_0$. -/
def m16Cocycle (x y : Fin 3 → ZMod 2) : ZMod 2 :=
  x 0 * y 2 + x 1 * y 2 + x 0 * x 1 * y 2 + x 0 * x 2 * y 1 + x 1 * x 2 * y 0

/-- Definitional expansion of `Papers.arxiv_1903_02748.m16Cocycle`. -/
theorem m16Cocycle_def (x y : Fin 3 → ZMod 2) :
    m16Cocycle x y =
      x 0 * y 2 + x 1 * y 2 + x 0 * x 1 * y 2 + x 0 * x 2 * y 1 + x 1 * x 2 * y 0 :=
  rfl

/-- Left normalization of `m16Cocycle`: `m16Cocycle 0 v = 0`. -/
@[simp, grind =]
theorem m16Cocycle_zero_left (v : Fin 3 → ZMod 2) : m16Cocycle 0 v = 0 := by
  simp [m16Cocycle]

/-- Right normalization of `m16Cocycle`: `m16Cocycle v 0 = 0`. -/
@[simp, grind =]
theorem m16Cocycle_zero_right (v : Fin 3 → ZMod 2) : m16Cocycle v 0 = 0 := by
  simp [m16Cocycle]

/-- The row/column labeling of $\mathbb{F}_2^3$ by `Fin 8` in little-endian binary order
`000, 100, 010, 110, 001, 101, 011, 111`. -/
def m16Label (i : Fin 8) : Fin 3 → ZMod 2 :=
  let rows : Vector (Vector (ZMod 2) 3) 8 :=
    #v[
      #v[0, 0, 0], #v[1, 0, 0], #v[0, 1, 0], #v[1, 1, 0],
      #v[0, 0, 1], #v[1, 0, 1], #v[0, 1, 1], #v[1, 1, 1]
    ]
  fun k ↦ (rows[i])[k]

/-- Explicit bijection `Fin 8 ≃ (Fin 3 → ZMod 2)` matching the Figure 2 row/column ordering. -/
def m16LabelEquiv : Fin 8 ≃ (Fin 3 → ZMod 2) where
  toFun := m16Label
  invFun v :=
    ⟨(v 0).val + 2 * (v 1).val + 4 * (v 2).val, by
      have h0 : (v 0).val < 2 := ZMod.val_lt _
      have h1 : (v 1).val < 2 := ZMod.val_lt _
      have h2 : (v 2).val < 2 := ZMod.val_lt _
      omega⟩
  left_inv i := by
    fin_cases i <;> decide +kernel
  right_inv v := by
    have hv : v = ![v 0, v 1, v 2] := by
      ext k
      fin_cases k <;> rfl
    rw [hv]
    generalize h0 : v 0 = v0, h1 : v 1 = v1, h2 : v 2 = v2
    fin_cases v0 <;> fin_cases v1 <;> fin_cases v2 <;> decide +kernel

@[simp, grind =]
theorem m16LabelEquiv_apply (i : Fin 8) : m16LabelEquiv i = m16Label i := rfl

/-- Explicit $8 \times 8$ bit table of the twisted cocycle for `MoufangM16` in row/column order
`000, 100, 010, 110, 001, 101, 011, 111`. -/
def m16FigureTable : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  Matrix.of fun i j ↦
    let rows : Vector (Vector (ZMod 2) 8) 8 :=
      #v[
        #v[0, 0, 0, 0, 0, 0, 0, 0],
        #v[0, 0, 0, 0, 1, 1, 1, 1],
        #v[0, 0, 0, 0, 1, 1, 1, 1],
        #v[0, 0, 0, 0, 1, 1, 1, 1],
        #v[0, 0, 0, 0, 0, 0, 0, 0],
        #v[0, 0, 1, 1, 1, 1, 0, 0],
        #v[0, 1, 0, 1, 1, 0, 1, 0],
        #v[0, 1, 1, 0, 1, 0, 0, 1]
      ]
    (rows[i])[j]

/-- Agreement of the polynomial cocycle `m16Cocycle` with all $64$ entries of `m16FigureTable`. -/
theorem m16Cocycle_eq_figureTable (i j : Fin 8) :
    m16Cocycle (m16Label i) (m16Label j) = m16FigureTable i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- The 16-element Moufang loop $\mathbb{F}_2 \times_{\mu} \mathbb{F}_2^3$ defined by
`m16Cocycle`. -/
abbrev MoufangM16 : Type := Loop.CentralTwist (Fin 3 → ZMod 2) (ZMod 2) m16Cocycle

/-- Canonical `Loop` instance on `MoufangM16` induced by the normalized twisted cocycle
`m16Cocycle`. -/
instance instLoopMoufangM16 : Loop MoufangM16 :=
  Loop.CentralTwist.loopOfNormalized m16Cocycle_zero_left m16Cocycle_zero_right

/-- `MoufangM16` has exact cardinality `16`. -/
theorem natCard_moufangM16 : Nat.card MoufangM16 = 16 := by
  rw [Loop.CentralTwist.natCard_eq, Nat.card_zmod, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

/-- `MoufangM16` is genuinely non-associative. -/
theorem not_mul_assoc_moufangM16 : ¬ ∀ x y z : MoufangM16, (x * y) * z = x * (y * z) := by
  intro h
  have h1 := congrArg Loop.CentralTwist.fst
    (h ⟨0, ![1, 0, 0]⟩ ⟨0, ![0, 1, 0]⟩ ⟨0, ![0, 0, 1]⟩)
  revert h1
  decide

/-! ### 3. Chein's $M_{16}(C_2 \times C_4)$ and Isomorphism with `MoufangM16` -/

/-- Chein's 16-element Moufang loop $M_{16}(C_2 \times C_4)$ constructed on
$(C_2 \times C_4) \times \mathbb{F}_2$. -/
@[ext]
structure CheinM16 where
  /-- Coordinate in $C_2$ (`ZMod 2`). -/
  g1 : ZMod 2
  /-- Coordinate in $C_4$ (`ZMod 4`). -/
  g2 : ZMod 4
  /-- Extension bit in $\mathbb{F}_2$ (`ZMod 2`). -/
  e : ZMod 2
  deriving DecidableEq

namespace CheinM16

/-- `Fintype` instance on `CheinM16`. -/
instance instFintype : Fintype CheinM16 :=
  Fintype.ofEquiv (ZMod 2 × ZMod 4 × ZMod 2)
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun x ↦ (x.g1, x.g2, x.e)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Explicit Chein multiplication on `(C₂ × C₄) × ZMod 2`. -/
def mulOp (x y : CheinM16) : CheinM16 :=
  let t2 : ZMod 4 := if x.e = 0 then y.g2 else if y.g1 = 1 then y.g2 else -y.g2
  let phi : ZMod 4 :=
    if y.e = 0 then 0
    else if x.g1 * (y.g2.val : ZMod 2) + (x.g2.val : ZMod 2) * y.g1 = 0 then 0
    else 2
  ⟨x.g1 + y.g1, x.g2 + t2 + phi, x.e + y.e⟩

/-- Explicit left division on `CheinM16` solving `mulOp x (ldivOp x z) = z`. -/
def ldivOp (x z : CheinM16) : CheinM16 :=
  let yg1 : ZMod 2 := z.g1 - x.g1
  let ye : ZMod 2 := z.e - x.e
  let yg2Parity : ZMod 2 := (z.g2.val : ZMod 2) + (x.g2.val : ZMod 2)
  let phi : ZMod 4 :=
    if ye = 0 then 0
    else if x.g1 * yg2Parity + (x.g2.val : ZMod 2) * yg1 = 0 then 0
    else 2
  let t2 : ZMod 4 := z.g2 - x.g2 - phi
  let yg2 : ZMod 4 := if x.e = 0 then t2 else if yg1 = 1 then t2 else -t2
  ⟨yg1, yg2, ye⟩

/-- Explicit right division on `CheinM16` solving `mulOp (rdivOp z y) y = z`. -/
def rdivOp (z y : CheinM16) : CheinM16 :=
  let xg1 : ZMod 2 := z.g1 - y.g1
  let xe : ZMod 2 := z.e - y.e
  let t2 : ZMod 4 := if xe = 0 then y.g2 else if y.g1 = 1 then y.g2 else -y.g2
  let xg2Parity : ZMod 2 := (z.g2.val : ZMod 2) + (y.g2.val : ZMod 2)
  let phi : ZMod 4 :=
    if y.e = 0 then 0
    else if xg1 * (y.g2.val : ZMod 2) + xg2Parity * y.g1 = 0 then 0
    else 2
  ⟨xg1, z.g2 - t2 - phi, xe⟩

end CheinM16

/-- Canonical `Loop` structure on `CheinM16`. -/
instance instLoopCheinM16 : Loop CheinM16 where
  one := ⟨0, 0, 0⟩
  mul := CheinM16.mulOp
  ldiv := CheinM16.ldivOp
  rdiv := CheinM16.rdivOp
  one_mul x := by
    obtain ⟨g1, g2, e⟩ := x
    fin_cases g1 <;> fin_cases e <;> revert g2 <;> decide +kernel
  mul_one x := by
    obtain ⟨g1, g2, e⟩ := x
    fin_cases g1 <;> fin_cases e <;> revert g2 <;> decide +kernel
  mul_ldiv_cancel x y := by
    obtain ⟨g1, g2, e⟩ := x
    fin_cases g1 <;> fin_cases e <;> revert g2 y <;> decide +kernel
  ldiv_mul_cancel x y := by
    obtain ⟨g1, g2, e⟩ := x
    fin_cases g1 <;> fin_cases e <;> revert g2 y <;> decide +kernel
  rdiv_mul_cancel x y := by
    obtain ⟨g1, g2, e⟩ := x
    fin_cases g1 <;> fin_cases e <;> revert g2 y <;> decide +kernel
  mul_rdiv_cancel x y := by
    obtain ⟨g1, g2, e⟩ := x
    fin_cases g1 <;> fin_cases e <;> revert g2 y <;> decide +kernel

/-- `CheinM16` has exact cardinality `16`. -/
theorem natCard_cheinM16 : Nat.card CheinM16 = 16 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_congr
    { toFun := fun x : CheinM16 ↦ (x.g1, x.g2, x.e)
      invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }]
  decide

/-- Canonical injective loop homomorphism embedding the index-$2$ subgroup $C_2 \times C_4$ into
`CheinM16` via `(i, j) ↦ ⟨i, j, 0⟩`. -/
def cheinSubgroupHom : Multiplicative (ZMod 2 × ZMod 4) →* CheinM16 where
  toFun p := ⟨(Multiplicative.toAdd p).1, (Multiplicative.toAdd p).2, 0⟩
  map_one' := rfl
  map_mul' p q := by
    apply CheinM16.ext
    · rfl
    · change (Multiplicative.toAdd p).2 + (Multiplicative.toAdd q).2 =
        (Multiplicative.toAdd p).2 +
          (if (0 : ZMod 2) = 0 then (Multiplicative.toAdd q).2 else _) +
          (if (0 : ZMod 2) = 0 then 0 else _)
      simp
    · rfl

@[simp, grind =]
theorem cheinSubgroupHom_apply (p : Multiplicative (ZMod 2 × ZMod 4)) :
    cheinSubgroupHom p = ⟨(Multiplicative.toAdd p).1, (Multiplicative.toAdd p).2, 0⟩ :=
  rfl

/-- `cheinSubgroupHom` is injective. -/
theorem cheinSubgroupHom_injective : Function.Injective cheinSubgroupHom := by
  intro p q h
  apply Multiplicative.toAdd.injective
  exact Prod.ext (congrArg CheinM16.g1 h) (congrArg CheinM16.g2 h)

/-- The image of `cheinSubgroupHom` is the index-$2$ subset `{x : CheinM16 | x.e = 0}`. -/
theorem range_cheinSubgroupHom :
    Set.range cheinSubgroupHom = {x : CheinM16 | x.e = 0} := by
  ext x
  exact ⟨by rintro ⟨p, rfl⟩; rfl,
    fun hx ↦ ⟨Multiplicative.ofAdd (x.g1, x.g2), CheinM16.ext rfl rfl hx.symm⟩⟩

/-- Explicit multiplicative loop isomorphism `CheinM16 ≃* MoufangM16` sending generators
`⟨1, 0, 0⟩ ↦ ⟨0, ![1, 0, 0]⟩`, `⟨0, 1, 0⟩ ↦ ⟨0, ![0, 1, 1]⟩`, and `⟨0, 0, 1⟩ ↦ ⟨0, ![0, 1, 0]⟩`. -/
def cheinM16MulEquiv : CheinM16 ≃* MoufangM16 where
  toFun x :=
    ((if x.g1 = 1 then (⟨0, ![1, 0, 0]⟩ : MoufangM16) else 1) *
      (if x.g2 = 0 then ⟨0, ![0, 0, 0]⟩
        else if x.g2 = 1 then ⟨0, ![0, 1, 1]⟩
        else if x.g2 = 2 then ⟨1, ![0, 0, 0]⟩
        else ⟨1, ![0, 1, 1]⟩)) *
    (if x.e = 1 then (⟨0, ![0, 1, 0]⟩ : MoufangM16) else 1)
  invFun y :=
    let jHi : ZMod 2 := y.fst + y.snd 0 * y.snd 1 * y.snd 2
    let j : ZMod 4 := (((y.snd 2).val + 2 * jHi.val : ℕ) : ZMod 4)
    ⟨y.snd 0, j, y.snd 1 + y.snd 2⟩
  left_inv x := by
    obtain ⟨g1, g2, e⟩ := x
    fin_cases g1 <;> fin_cases e <;> revert g2 <;> decide +kernel
  right_inv y := by
    obtain ⟨s, v⟩ := y
    have hv : v = ![v 0, v 1, v 2] := by
      ext i
      fin_cases i <;> rfl
    rw [hv]
    generalize h0 : v 0 = v0, h1 : v 1 = v1, h2 : v 2 = v2
    apply Loop.CentralTwist.ext
    · fin_cases s <;> fin_cases v0 <;> fin_cases v1 <;> fin_cases v2 <;> decide +kernel
    · funext i
      fin_cases s <;> fin_cases v0 <;> fin_cases v1 <;> fin_cases v2 <;> revert i <;>
        decide +kernel
  map_mul' x y := by
    apply Loop.CentralTwist.ext
    · obtain ⟨g1, g2, e⟩ := x
      fin_cases g1 <;> fin_cases e <;> revert g2 y <;> decide +kernel
    · funext i
      obtain ⟨g1, g2, e⟩ := x
      fin_cases g1 <;> fin_cases e <;> fin_cases i <;> revert g2 y <;> decide +kernel

@[simp, grind =]
theorem cheinM16MulEquiv_apply (x : CheinM16) :
    cheinM16MulEquiv x =
      ((if x.g1 = 1 then (⟨0, ![1, 0, 0]⟩ : MoufangM16) else 1) *
        (if x.g2 = 0 then ⟨0, ![0, 0, 0]⟩
          else if x.g2 = 1 then ⟨0, ![0, 1, 1]⟩
          else if x.g2 = 2 then ⟨1, ![0, 0, 0]⟩
          else ⟨1, ![0, 1, 1]⟩)) *
      (if x.e = 1 then (⟨0, ![0, 1, 0]⟩ : MoufangM16) else 1) :=
  rfl

/-- `CheinM16` is genuinely non-associative. -/
theorem not_mul_assoc_cheinM16 : ¬ ∀ x y z : CheinM16, (x * y) * z = x * (y * z) := by
  intro h
  apply not_mul_assoc_moufangM16
  intro x y z
  obtain ⟨a, rfl⟩ := cheinM16MulEquiv.surjective x
  obtain ⟨b, rfl⟩ := cheinM16MulEquiv.surjective y
  obtain ⟨c, rfl⟩ := cheinM16MulEquiv.surjective z
  simp only [← map_mul, h a b c]

/-! ### 4. Subgroup Restriction $M|_U \simeq \mathbb{F}_2 \times U$ -/

/-- The $2$-dimensional subspace $U = \mathrm{span}\{100, 010\} \le \mathbb{F}_2^3$. -/
def m16SubspaceU : Submodule (ZMod 2) (Fin 3 → ZMod 2) :=
  Submodule.span (ZMod 2) {![1, 0, 0], ![0, 1, 0]}

/-- Definitional expansion of `Papers.arxiv_1903_02748.m16SubspaceU`. -/
theorem m16SubspaceU_def :
    m16SubspaceU = Submodule.span (ZMod 2) {![1, 0, 0], ![0, 1, 0]} :=
  rfl

/-- Membership characterization of `m16SubspaceU`: `v ∈ m16SubspaceU ↔ v 2 = 0`. -/
@[simp, grind =]
theorem mem_m16SubspaceU_iff (v : Fin 3 → ZMod 2) : v ∈ m16SubspaceU ↔ v 2 = 0 := by
  constructor
  · intro hv
    rw [m16SubspaceU_def] at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> decide
    | zero => rfl
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]
  · intro hv
    have hvdecomp : v = v 0 • ![1, 0, 0] + v 1 • ![0, 1, 0] := by
      ext i
      fin_cases i <;> simp [hv]
    rw [hvdecomp, m16SubspaceU_def]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- The twisted cocycle `m16Cocycle` vanishes identically on `m16SubspaceU × m16SubspaceU`. -/
theorem m16Cocycle_eq_zero_of_mem_U :
    ∀ u ∈ m16SubspaceU, ∀ v ∈ m16SubspaceU, m16Cocycle u v = 0 := by
  intro u hu v hv
  have hu2 : u 2 = 0 := (mem_m16SubspaceU_iff u).mp hu
  have hv2 : v 2 = 0 := (mem_m16SubspaceU_iff v).mp hv
  simp [m16Cocycle, hu2, hv2]

/-- Canonical `Loop` instance on the restricted subloop `M|_U` over `m16SubspaceU`. -/
instance instLoopMoufangM16RestrictU :
    Loop (Loop.CentralTwist.RestrictSubgroup m16Cocycle m16SubspaceU.toAddSubgroup) :=
  Loop.CentralTwist.RestrictSubgroup.instLoop
    m16Cocycle_zero_left m16Cocycle_zero_right m16SubspaceU.toAddSubgroup

/-- Explicit loop isomorphism identifying the restricted subloop `M|_U` with the direct product
group `Multiplicative (ZMod 2 × m16SubspaceU)`. -/
def moufangM16RestrictEquivProd :
    Loop.CentralTwist.RestrictSubgroup m16Cocycle m16SubspaceU.toAddSubgroup ≃*
      Multiplicative (ZMod 2 × m16SubspaceU) :=
  Loop.CentralTwist.restrictEquivProd
    m16Cocycle_zero_left m16Cocycle_zero_right m16SubspaceU.toAddSubgroup
    m16Cocycle_eq_zero_of_mem_U

/-- Multiplication on the restricted subloop `M|_U` is associative. -/
theorem moufangM16Restrict_mul_assoc :
    ∀ x y z : Loop.CentralTwist.RestrictSubgroup m16Cocycle m16SubspaceU.toAddSubgroup,
      (x * y) * z = x * (y * z) := by
  intro x y z
  apply moufangM16RestrictEquivProd.injective
  simp only [map_mul, mul_assoc]

/-- Canonical `Group` structure on the restricted subloop `M|_U`. -/
@[instance_reducible]
def moufangM16RestrictGroup :
    Group (Loop.CentralTwist.RestrictSubgroup m16Cocycle m16SubspaceU.toAddSubgroup) :=
  Loop.groupOfMulAssoc moufangM16Restrict_mul_assoc

/-- The restricted subgroup `M|_U` has exact cardinality `8`. -/
theorem natCard_moufangM16Restrict :
    Nat.card (Loop.CentralTwist.RestrictSubgroup m16Cocycle m16SubspaceU.toAddSubgroup) = 8 := by
  have hU : Nat.card m16SubspaceU = 4 := by
    have heq : m16SubspaceU ≃ (Fin 2 → ZMod 2) :=
      { toFun := fun v i ↦ v.1 ⟨i.val, by omega⟩
        invFun := fun f ↦ ⟨![f 0, f 1, 0], (mem_m16SubspaceU_iff _).mpr rfl⟩
        left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (by
          ext i
          fin_cases i
          · rfl
          · rfl
          · exact ((mem_m16SubspaceU_iff v).mp hv).symm)
        right_inv := fun f ↦ by
          ext i
          fin_cases i <;> rfl }
    rw [Nat.card_congr heq, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  rw [Nat.card_congr moufangM16RestrictEquivProd.toEquiv, Nat.card_congr Multiplicative.toAdd,
    Nat.card_prod, Nat.card_zmod, hU]

/-! ### 5. Realizing `MoufangM16` as a Code Loop over `m16Code` -/

/-- The composite cocycle on `m16Code` obtained by pulling back `m16Cocycle` along the coordinate
representation of `m16CodeBasis`. -/
noncomputable def m16CodeCocycle : m16Code → m16Code → ZMod 2 :=
  fun u v ↦ m16Cocycle (m16CodeBasis.repr u) (m16CodeBasis.repr v)

/-- Definitional expansion of `Papers.arxiv_1903_02748.m16CodeCocycle`. -/
theorem m16CodeCocycle_def (u v : m16Code) :
    m16CodeCocycle u v = m16Cocycle (m16CodeBasis.repr u) (m16CodeBasis.repr v) :=
  rfl

private lemma repr_m16CodeBasis_equivFun_symm (c : Fin 3 → ZMod 2) :
    (m16CodeBasis.repr (m16CodeBasis.equivFun.symm c) : Fin 3 → ZMod 2) = c := by
  ext i
  rw [← Module.Basis.equivFun_apply]
  exact congrFun (m16CodeBasis.equivFun.apply_symm_apply c) i

theorem m16CodeCocycle_equivFun_symm (cu cv : Fin 3 → ZMod 2) :
    m16CodeCocycle (m16CodeBasis.equivFun.symm cu) (m16CodeBasis.equivFun.symm cv) =
      m16Cocycle cu cv := by
  rw [m16CodeCocycle_def, repr_m16CodeBasis_equivFun_symm, repr_m16CodeBasis_equivFun_symm]

private def m16Codeword (c : Fin 3 → ZMod 2) : Fin 24 → ZMod 2 :=
  c 0 • golayBasis 9 + c 1 • golayBasis 10 + c 2 • golayBasis 11

private lemma coe_m16CodeBasis_equivFun_symm (c : Fin 3 → ZMod 2) :
    ((m16CodeBasis.equivFun.symm c : m16Code) : Fin 24 → ZMod 2) = m16Codeword c := by
  rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_three]
  simp only [Submodule.coe_add, SetLike.val_smul, coe_m16CodeBasis]
  rfl

private lemma m16Cocycle_coboundary_eq_triple (cu cv cw : Fin 3 → ZMod 2) :
    m16Cocycle cv cw - m16Cocycle (cu + cv) cw + m16Cocycle cu (cv + cw) - m16Cocycle cu cv =
      BinaryWord.tripleInterParity (m16Codeword cu) (m16Codeword cv) (m16Codeword cw) := by
  revert cv cw
  fin_cases cu <;> decide

private lemma m16Cocycle_symm_eq_halfInter (cv cw : Fin 3 → ZMod 2) :
    m16Cocycle cv cw + m16Cocycle cw cv =
      BinaryWord.halfInterWeight (m16Codeword cv) (m16Codeword cw) := by
  revert cv cw
  decide

private lemma m16Cocycle_diag_eq_quarter (cv : Fin 3 → ZMod 2) :
    m16Cocycle cv cv = BinaryWord.quarterWeight (m16Codeword cv) := by
  revert cv
  decide

/-- `m16CodeCocycle` is a code cocycle on the doubly even binary code `m16Code`. -/
theorem isCodeCocycle_m16CodeCocycle : Loop.IsCodeCocycle m16Code m16CodeCocycle := by
  rw [Loop.isCodeCocycle_iff]
  refine ⟨fun u v w ↦ ?_, fun v w ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨cu, rfl⟩ := m16CodeBasis.equivFun.symm.surjective u
    obtain ⟨cv, rfl⟩ := m16CodeBasis.equivFun.symm.surjective v
    obtain ⟨cw, rfl⟩ := m16CodeBasis.equivFun.symm.surjective w
    rw [← map_add, ← map_add, m16CodeCocycle_equivFun_symm, m16CodeCocycle_equivFun_symm,
      m16CodeCocycle_equivFun_symm, m16CodeCocycle_equivFun_symm,
      coe_m16CodeBasis_equivFun_symm, coe_m16CodeBasis_equivFun_symm,
      coe_m16CodeBasis_equivFun_symm]
    exact m16Cocycle_coboundary_eq_triple cu cv cw
  · obtain ⟨cv, rfl⟩ := m16CodeBasis.equivFun.symm.surjective v
    obtain ⟨cw, rfl⟩ := m16CodeBasis.equivFun.symm.surjective w
    rw [m16CodeCocycle_equivFun_symm, m16CodeCocycle_equivFun_symm,
      coe_m16CodeBasis_equivFun_symm, coe_m16CodeBasis_equivFun_symm]
    exact m16Cocycle_symm_eq_halfInter cv cw
  · obtain ⟨cv, rfl⟩ := m16CodeBasis.equivFun.symm.surjective v
    rw [m16CodeCocycle_equivFun_symm, coe_m16CodeBasis_equivFun_symm]
    exact m16Cocycle_diag_eq_quarter cv

/-- Canonical `Loop` structure on `Loop.CodeLoop m16Code m16CodeCocycle`. -/
noncomputable instance instLoopM16CodeLoop :
    Loop (Loop.CodeLoop m16Code m16CodeCocycle) :=
  Loop.CentralTwist.loopOfTwisted isCodeCocycle_m16CodeCocycle.isTwistedCocycle

/-- Explicit loop isomorphism identifying `MoufangM16` with `Loop.CodeLoop m16Code m16CodeCocycle`,
induced by `m16CodeBasis`. -/
noncomputable def moufangM16EquivCodeLoop :
    MoufangM16 ≃* Loop.CodeLoop m16Code m16CodeCocycle where
  toFun x := ⟨x.fst, m16CodeBasis.equivFun.symm x.snd⟩
  invFun y := ⟨y.fst, m16CodeBasis.equivFun y.snd⟩
  left_inv x := Loop.CentralTwist.ext rfl (m16CodeBasis.equivFun.apply_symm_apply x.snd)
  right_inv y := Loop.CentralTwist.ext rfl (m16CodeBasis.equivFun.symm_apply_apply y.snd)
  map_mul' x y := by
    apply Loop.CentralTwist.ext
    · change x.fst + y.fst + m16Cocycle x.snd y.snd =
        x.fst + y.fst +
          m16CodeCocycle (m16CodeBasis.equivFun.symm x.snd) (m16CodeBasis.equivFun.symm y.snd)
      rw [m16CodeCocycle_equivFun_symm]
    · exact map_add m16CodeBasis.equivFun.symm x.snd y.snd

@[simp, grind =]
theorem moufangM16EquivCodeLoop_apply (x : MoufangM16) :
    moufangM16EquivCodeLoop x = ⟨x.fst, m16CodeBasis.equivFun.symm x.snd⟩ :=
  rfl

@[simp, grind =]
theorem moufangM16EquivCodeLoop_symm_apply (y : Loop.CodeLoop m16Code m16CodeCocycle) :
    moufangM16EquivCodeLoop.symm y = ⟨y.fst, m16CodeBasis.equivFun y.snd⟩ :=
  rfl

/-- `MoufangM16` is a Moufang loop. -/
theorem isMoufang_moufangM16 : Loop.IsMoufang MoufangM16 :=
  (Loop.CodeLoop.isMoufang isDoublyEven_m16Code isCodeCocycle_m16CodeCocycle).of_equiv
    moufangM16EquivCodeLoop.symm

/-- `CheinM16` is a Moufang loop. -/
theorem isMoufang_cheinM16 : Loop.IsMoufang CheinM16 :=
  isMoufang_moufangM16.of_equiv cheinM16MulEquiv.symm

/-- `MoufangM16` is a code loop (realized over the 3-dimensional doubly even subcode `m16Code`). -/
theorem isCodeLoop_moufangM16 : Loop.IsCodeLoop MoufangM16 :=
  ⟨24, m16Code, isDoublyEven_m16Code, m16CodeCocycle, isCodeCocycle_m16CodeCocycle,
    ⟨moufangM16EquivCodeLoop⟩⟩

/-- Chein's 16-element Moufang loop `CheinM16` is a code loop. -/
theorem isCodeLoop_cheinM16 : Loop.IsCodeLoop CheinM16 :=
  ⟨24, m16Code, isDoublyEven_m16Code, m16CodeCocycle, isCodeCocycle_m16CodeCocycle,
    ⟨cheinM16MulEquiv.trans moufangM16EquivCodeLoop⟩⟩

end Papers.arxiv_1903_02748

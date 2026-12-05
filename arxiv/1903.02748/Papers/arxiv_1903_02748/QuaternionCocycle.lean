module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Nagy, David Michael Roberts,
   "(Re)constructing Code Loops", arXiv:1903.02748, https://arxiv.org/abs/1903.02748, DOI:
   https://doi.org/10.1080/00029890.2021.1852047. Original paper copyright (c) 2019-2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Algebra.Loop.TwistedCocycle
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.Subgroup.Center

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Quaternion Group $Q_8$ as a Central Extension of $V_4$ by $\mathbb{F}_2$

This module formalizes Section 2 ("Extensions and cocycles") of Ben Nagy and David Michael Roberts,
*(Re)constructing Code Loops* (`arXiv:1903.02748`), reconstructing the nonabelian quaternion group
$Q_8$ (`QuaternionGroup 2`) from the Klein four-group $V_4 = \mathbb{F}_2 \times \mathbb{F}_2$
(`KleinFour`) and $\mathbb{F}_2$ (`ZMod 2`) via an explicit normalized $2$-cocycle.

1. **Standard quaternion generators in `QuaternionGroup 2`**: the elements $-1, i, j, k$
   (`quatNegOne`, `quatI`, `quatJ`, `quatK`), their defining relations
   $i^2 = j^2 = k^2 = -1$ and $i j = k$, order $8$, non-commutativity, and the eight-element
   enumeration $\{1, i, j, k, -1, -i, -j, -k\}$.
2. **Central extension $\mathbb{F}_2 \to Q_8 \xrightarrow{\pi} V_4$**: the surjective projection
   `quatProj` sending $i \mapsto (1, 0)$ and $j \mapsto (0, 1)$, the central sign embedding
   `quatSignHom` sending $s \mapsto (-1)^s$, and the identification
   $\mathrm{range}(\text{`quatSignHom`}) = \ker(\pi) = Z(Q_8) = \{1, -1\}$.
3. **Section $s \colon V_4 \to Q_8$, cocycle $d$, and reconstruction of $Q_8$**: the section
   `quatSection`, its failure to be a homomorphism, the factor-set relation
   $(-1)^{d(v, w)} = s(v) s(w) s(v + w)^{-1}$ defining `quatCocycle`, the normalized $2$-cocycle
   law `isNormalizedCocycle_quatCocycle`, and the explicit group isomorphism
   `quatCentralTwistEquiv : Loop.CentralTwist KleinFour (ZMod 2) quatCocycle ≃* QuaternionGroup 2`.
4. **Displayed $4 \times 4$ table analysis**: formalization of the verbatim table
   `quatDisplayedTable` from Section 2, showing that it equals the transpose
   $(v, w) \mapsto d(w, v)$, differs from `quatCocycle` at $((1, 0), (0, 1))$, is
   coboundary-equivalent to `quatCocycle` via $(v_1, v_2) \mapsto v_1 v_2$, satisfies the
   normalized $2$-cocycle identity, and likewise reconstructs a central extension isomorphic to
   $Q_8$ (`quatDisplayedCentralTwistEquiv`).

## Main declarations

- `Papers.arxiv_1903_02748.KleinFour`, `Papers.arxiv_1903_02748.quatNegOne`,
  `Papers.arxiv_1903_02748.quatI`, `Papers.arxiv_1903_02748.quatJ`,
  `Papers.arxiv_1903_02748.quatK`, `Papers.arxiv_1903_02748.quatI_sq`,
  `Papers.arxiv_1903_02748.quatJ_sq`, `Papers.arxiv_1903_02748.quatK_sq`,
  `Papers.arxiv_1903_02748.quatI_mul_quatJ`, `Papers.arxiv_1903_02748.quatNegOne_sq`,
  `Papers.arxiv_1903_02748.quatNegOne_ne_one`,
  `Papers.arxiv_1903_02748.natCard_quaternionGroup_two`,
  `Papers.arxiv_1903_02748.not_mul_comm_quaternionGroup_two`,
  `Papers.arxiv_1903_02748.univ_quaternionGroup_two`.
- `Papers.arxiv_1903_02748.quatProj`, `Papers.arxiv_1903_02748.quatProj_quatI`,
  `Papers.arxiv_1903_02748.quatProj_quatJ`, `Papers.arxiv_1903_02748.quatProj_quatK`,
  `Papers.arxiv_1903_02748.quatProj_surjective`, `Papers.arxiv_1903_02748.quatSignHom`,
  `Papers.arxiv_1903_02748.quatSignHom_injective`,
  `Papers.arxiv_1903_02748.ker_quatProj_eq_center`,
  `Papers.arxiv_1903_02748.coe_center_quaternionGroup_two`,
  `Papers.arxiv_1903_02748.range_quatSignHom_eq_ker_quatProj`,
  `Papers.arxiv_1903_02748.quatSignEquivKer`.
- `Papers.arxiv_1903_02748.quatSection`, `Papers.arxiv_1903_02748.quatProj_quatSection`,
  `Papers.arxiv_1903_02748.quatSection_not_mul`,
  `Papers.arxiv_1903_02748.quatSection_factor_mem`,
  `Papers.arxiv_1903_02748.quatCocycle`, `Papers.arxiv_1903_02748.quatSignHom_quatCocycle`,
  `Papers.arxiv_1903_02748.quatCocycle_eq_zero_iff`,
  `Papers.arxiv_1903_02748.quatCocycle_eq_bilinear`,
  `Papers.arxiv_1903_02748.isNormalizedCocycle_quatCocycle`,
  `Papers.arxiv_1903_02748.instGroupQuatCentralTwist`,
  `Papers.arxiv_1903_02748.quatCentralTwistEquiv`.
- `Papers.arxiv_1903_02748.quatDisplayedTable`,
  `Papers.arxiv_1903_02748.quatDisplayedTable_ne_quatCocycle_apply`,
  `Papers.arxiv_1903_02748.quatSignHom_quatDisplayedTable_ne`,
  `Papers.arxiv_1903_02748.quatDisplayedTable_eq_swap`,
  `Papers.arxiv_1903_02748.areCoboundaryEquiv_quatCocycle_quatDisplayedTable`,
  `Papers.arxiv_1903_02748.isNormalizedCocycle_quatDisplayedTable`,
  `Papers.arxiv_1903_02748.instGroupQuatDisplayedCentralTwist`,
  `Papers.arxiv_1903_02748.quatDisplayedCentralTwistEquiv`.

## Source correspondence

- `code_loops_sandbox.tex` (Section 2, lines 112–192):
  - Quaternion generators, relations, order, and nonabelianity (lines 115–126): `quatNegOne`,
    `quatI`, `quatJ`, `quatK`, `quatI_sq`, `quatJ_sq`, `quatK_sq`, `quatI_mul_quatJ`,
    `quatNegOne_sq`, `quatNegOne_ne_one`, `natCard_quaternionGroup_two`,
    `not_mul_comm_quaternionGroup_two`, `univ_quaternionGroup_two`.
  - Surjective projection $\pi \colon Q_8 \to V_4$ and central kernel
    $\{1, -1\} \simeq \mathbb{F}_2$ (lines 123–125): `KleinFour`, `quatProj`, `quatProj_quatI`,
    `quatProj_quatJ`, `quatProj_quatK`, `quatProj_surjective`, `quatSignHom`,
    `quatSignHom_injective`, `ker_quatProj_eq_center`, `coe_center_quaternionGroup_two`,
    `range_quatSignHom_eq_ker_quatProj`, `quatSignEquivKer`.
  - Section $s \colon V_4 \to Q_8$ and cocycle $(-1)^{d(v,w)} = s(v)s(w)s(v+w)^{-1}$
    (lines 129–162, Eq. (1)): `quatSection`, `quatProj_quatSection`,
    `quatSection_not_mul`, `quatSection_factor_mem`, `quatCocycle`, `quatSignHom_quatCocycle`,
    `quatCocycle_eq_zero_iff`, `isNormalizedCocycle_quatCocycle`.
  - Group reconstruction $\phi \colon \mathbb{F}_2 \times_d V_4 \xrightarrow{\sim} Q_8$
    (lines 174–190): `instGroupQuatCentralTwist`, `quatCentralTwistEquiv`.

## Formalization notes

- **Row/column transpose in the displayed $4 \times 4$ cocycle table (`arXiv:1903.02748`,
  Section 2, lines 147–153)**: For the section $s(0,0) = 1$, $s(1,0) = i$, $s(0,1) = j$,
  $s(1,1) = k$ with $i j = k$, the defining formula $(-1)^{d(v,w)} = s(v)s(w)s(v+w)^{-1}$ yields
  $s(1,0)s(0,1)s(1,1)^{-1} = i j k^{-1} = k k^{-1} = 1$, so $d((1,0),(0,1)) = 0$, while
  $s(0,1)s(1,0)s(1,1)^{-1} = j i k^{-1} = (-k)k^{-1} = -1$, so $d((0,1),(1,0)) = 1$. In the
  displayed $4 \times 4$ table (`quatDisplayedTable`), row $10$, column $01$ has entry $1$ and
  row $01$, column $10$ has entry $0$ (`quatDisplayedTable_ne_quatCocycle_apply`,
  `quatSignHom_quatDisplayedTable_ne`). Across all $16$ pairs $(v, w) \in V_4 \times V_4$, the
  displayed table equals the exact transpose $(v, w) \mapsto d(w, v)$
  (`quatDisplayedTable_eq_swap`). Moreover, `quatDisplayedTable` differs from `quatCocycle` by the
  normalized $2$-coboundary of $(v_1, v_2) \mapsto v_1 v_2$
  (`areCoboundaryEquiv_quatCocycle_quatDisplayedTable`), so it is itself a normalized $2$-cocycle
  (`isNormalizedCocycle_quatDisplayedTable`) whose twisted central extension remains isomorphic to
  $Q_8$ (`quatDisplayedCentralTwistEquiv`); see `README.md`.
-/

@[expose] public section

namespace Papers.arxiv_1903_02748

/-! ### 1. Standard Quaternion Generators inside `QuaternionGroup 2` -/

/-- The Klein four-group $V_4 = \mathbb{F}_2 \times \mathbb{F}_2$, modeled additively as
`ZMod 2 × ZMod 2`. -/
abbrev KleinFour : Type := ZMod 2 × ZMod 2

/-- The central involution $-1$ inside `QuaternionGroup 2`, represented by `a 2`. -/
def quatNegOne : QuaternionGroup 2 := QuaternionGroup.a 2

/-- The quaternion generator $i$ inside `QuaternionGroup 2`, represented by `a 1`. -/
def quatI : QuaternionGroup 2 := QuaternionGroup.a 1

/-- The quaternion generator $j$ inside `QuaternionGroup 2`, represented by `xa 0`. -/
def quatJ : QuaternionGroup 2 := QuaternionGroup.xa 0

/-- The quaternion generator $k = i j$ inside `QuaternionGroup 2`, represented by `xa 3`. -/
def quatK : QuaternionGroup 2 := QuaternionGroup.xa 3

theorem quatNegOne_def : quatNegOne = QuaternionGroup.a 2 := rfl

theorem quatI_def : quatI = QuaternionGroup.a 1 := rfl

theorem quatJ_def : quatJ = QuaternionGroup.xa 0 := rfl

theorem quatK_def : quatK = QuaternionGroup.xa 3 := rfl

/-- In $Q_8$, $i^2 = -1$. -/
@[simp, grind =]
theorem quatI_sq : quatI ^ 2 = quatNegOne := by
  decide

/-- In $Q_8$, $j^2 = -1$. -/
@[simp, grind =]
theorem quatJ_sq : quatJ ^ 2 = quatNegOne := by
  decide

/-- In $Q_8$, $k^2 = -1$. -/
@[simp, grind =]
theorem quatK_sq : quatK ^ 2 = quatNegOne := by
  decide

/-- In $Q_8$, $i j = k$. -/
@[simp, grind =]
theorem quatI_mul_quatJ : quatI * quatJ = quatK := by
  decide

/-- In $Q_8$, $(-1)^2 = 1$. -/
@[simp, grind =]
theorem quatNegOne_sq : quatNegOne ^ 2 = 1 := by
  decide

/-- In $Q_8$, $-1 \neq 1$. -/
theorem quatNegOne_ne_one : quatNegOne ≠ 1 := by
  decide

/-- The quaternion group `QuaternionGroup 2` has cardinality $8$. -/
theorem natCard_quaternionGroup_two : Nat.card (QuaternionGroup 2) = 8 := by
  rw [Nat.card_eq_fintype_card, QuaternionGroup.card]

/-- The quaternion group `QuaternionGroup 2` is nonabelian. -/
theorem not_mul_comm_quaternionGroup_two :
    ¬ ∀ x y : QuaternionGroup 2, x * y = y * x := by
  intro hcomm
  have hij : quatI * quatJ ≠ quatJ * quatI := by decide
  exact hij (hcomm quatI quatJ)

/-- Explicit enumeration of `QuaternionGroup 2` as $\{1, i, j, k, -1, -i, -j, -k\}$, where $-g$
is written multiplicatively as `quatNegOne * g`. -/
theorem univ_quaternionGroup_two :
    (Finset.univ : Finset (QuaternionGroup 2)) =
      {1, quatI, quatJ, quatK, quatNegOne, quatNegOne * quatI, quatNegOne * quatJ,
        quatNegOne * quatK} := by
  decide

/-! ### 2. Central Extension $\mathbb{F}_2 \to Q_8 \xrightarrow{\pi} V_4$ -/

/-- Surjective group homomorphism $\pi \colon Q_8 \to V_4$ sending $i \mapsto (1, 0)$ and
$j \mapsto (0, 1)$. -/
def quatProj : QuaternionGroup 2 →* Multiplicative KleinFour where
  toFun
    | QuaternionGroup.a m => Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) m, 0)
    | QuaternionGroup.xa m => Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) m, 1)
  map_one' := rfl
  map_mul' := by
    rintro (m | m) (n | n) <;> fin_cases m <;> fin_cases n <;> decide

@[simp, grind =]
theorem quatProj_a (m : ZMod 4) :
    quatProj (QuaternionGroup.a m) =
      Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) m, 0) :=
  rfl

@[simp, grind =]
theorem quatProj_xa (m : ZMod 4) :
    quatProj (QuaternionGroup.xa m) =
      Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) m, 1) :=
  rfl

/-- The projection $\pi$ sends $i$ to $(1, 0) \in V_4$. -/
@[simp, grind =]
theorem quatProj_quatI : quatProj quatI = Multiplicative.ofAdd (1, 0) := by
  decide

/-- The projection $\pi$ sends $j$ to $(0, 1) \in V_4$. -/
@[simp, grind =]
theorem quatProj_quatJ : quatProj quatJ = Multiplicative.ofAdd (0, 1) := by
  decide

/-- The projection $\pi$ sends $k = i j$ to $(1, 1) \in V_4$. -/
@[simp, grind =]
theorem quatProj_quatK : quatProj quatK = Multiplicative.ofAdd (1, 1) := by
  decide

@[simp, grind =]
theorem quatProj_quatNegOne : quatProj quatNegOne = 1 := by
  decide

/-- The projection $\pi \colon Q_8 \to V_4$ is surjective. -/
theorem quatProj_surjective : Function.Surjective quatProj := by
  intro y
  rw [← ofAdd_toAdd y]
  obtain ⟨a, b⟩ := Multiplicative.toAdd y
  fin_cases a <;> fin_cases b
  · exact ⟨1, by decide⟩
  · exact ⟨quatJ, by decide⟩
  · exact ⟨quatI, by decide⟩
  · exact ⟨quatK, by decide⟩

/-- Group homomorphism $\mathbb{F}_2 \to Q_8$ sending $0 \mapsto 1$ and $1 \mapsto -1$, modeling
$s \mapsto (-1)^s$. -/
def quatSignHom : Multiplicative (ZMod 2) →* QuaternionGroup 2 where
  toFun x := if Multiplicative.toAdd x = 0 then 1 else quatNegOne
  map_one' := rfl
  map_mul' x y := by
    rw [← ofAdd_toAdd x, ← ofAdd_toAdd y]
    generalize Multiplicative.toAdd x = a, Multiplicative.toAdd y = b
    fin_cases a <;> fin_cases b <;> decide

theorem quatSignHom_ofAdd_zero : quatSignHom (Multiplicative.ofAdd 0) = 1 :=
  rfl

@[simp, grind =]
theorem quatSignHom_ofAdd_one : quatSignHom (Multiplicative.ofAdd 1) = quatNegOne :=
  rfl

/-- The sign homomorphism $\mathbb{F}_2 \to Q_8$ is injective. -/
theorem quatSignHom_injective : Function.Injective quatSignHom := by
  intro x y hxy
  rw [← ofAdd_toAdd x, ← ofAdd_toAdd y] at hxy ⊢
  generalize Multiplicative.toAdd x = a, Multiplicative.toAdd y = b at hxy ⊢
  fin_cases a <;> fin_cases b <;> revert hxy <;> decide

private lemma mem_center_quaternionGroup_two_iff (g : QuaternionGroup 2) :
    g ∈ Subgroup.center (QuaternionGroup 2) ↔ g = 1 ∨ g = quatNegOne := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hg
    cases g with
    | a m =>
      have hj := hg quatJ
      fin_cases m
      · exact Or.inl rfl
      · exact absurd hj (by decide)
      · exact Or.inr rfl
      · exact absurd hj (by decide)
    | xa m =>
      have hi := hg quatI
      fin_cases m <;> exact absurd hi (by decide)
  · rintro (rfl | rfl) h
    · rw [mul_one, one_mul]
    · cases h with
      | a m => fin_cases m <;> decide
      | xa m => fin_cases m <;> decide

private lemma mem_ker_quatProj_iff (g : QuaternionGroup 2) :
    g ∈ quatProj.ker ↔ g = 1 ∨ g = quatNegOne := by
  rw [MonoidHom.mem_ker]
  cases g with
  | a m => fin_cases m <;> decide
  | xa m => fin_cases m <;> decide

/-- The center of `QuaternionGroup 2` has underlying set $\{1, -1\}$. -/
theorem coe_center_quaternionGroup_two :
    (Subgroup.center (QuaternionGroup 2) : Set (QuaternionGroup 2)) = {1, quatNegOne} := by
  ext g
  simp only [SetLike.mem_coe, mem_center_quaternionGroup_two_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]

/-- The kernel of $\pi \colon Q_8 \to V_4$ coincides with the center of $Q_8$. -/
theorem ker_quatProj_eq_center : quatProj.ker = Subgroup.center (QuaternionGroup 2) := by
  ext g
  rw [mem_ker_quatProj_iff, mem_center_quaternionGroup_two_iff]

/-- The image of `quatSignHom` equals the kernel of `quatProj`, realizing the exactness of
$\mathbb{F}_2 \to Q_8 \xrightarrow{\pi} V_4$. -/
theorem range_quatSignHom_eq_ker_quatProj : quatSignHom.range = quatProj.ker := by
  ext g
  rw [MonoidHom.mem_range, mem_ker_quatProj_iff]
  constructor
  · rintro ⟨x, rfl⟩
    rw [← ofAdd_toAdd x]
    generalize Multiplicative.toAdd x = a
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨1, rfl⟩
    · exact ⟨Multiplicative.ofAdd 1, rfl⟩

/-- Explicit group isomorphism $(\mathbb{F}_2, +) \simeq \ker(\pi) = (\{1, -1\}, \times)$ induced
by `quatSignHom`. -/
def quatSignEquivKer : Multiplicative (ZMod 2) ≃* quatProj.ker where
  toFun x := ⟨quatSignHom x, by
    rw [← range_quatSignHom_eq_ker_quatProj]
    exact ⟨x, rfl⟩⟩
  invFun g := if g.1 = 1 then 1 else Multiplicative.ofAdd 1
  left_inv x := by
    rw [← ofAdd_toAdd x]
    generalize Multiplicative.toAdd x = a
    fin_cases a <;> decide
  right_inv g := by
    apply Subtype.ext
    change quatSignHom (if g.1 = 1 then 1 else Multiplicative.ofAdd 1) = g.1
    rcases (mem_ker_quatProj_iff g.1).mp g.2 with hg | hg <;> rw [hg] <;> decide
  map_mul' x y := Subtype.ext (map_mul quatSignHom x y)

/-! ### 3. Section $s \colon V_4 \to Q_8$, Cocycle $d$, and Reconstruction of $Q_8$ -/

/-- Set-theoretic section $s \colon V_4 \to Q_8$ given by $(0, 0) \mapsto 1$, $(1, 0) \mapsto i$,
$(0, 1) \mapsto j$, and $(1, 1) \mapsto k$. -/
def quatSection (v : KleinFour) : QuaternionGroup 2 :=
  if v.1 = 0 then
    if v.2 = 0 then 1 else quatJ
  else
    if v.2 = 0 then quatI else quatK

theorem quatSection_def (v : KleinFour) :
    quatSection v =
      if v.1 = 0 then (if v.2 = 0 then 1 else quatJ)
      else (if v.2 = 0 then quatI else quatK) :=
  rfl

@[simp, grind =]
theorem quatSection_zero : quatSection 0 = 1 := rfl

theorem quatSection_zero_zero : quatSection (0, 0) = 1 := rfl

@[simp, grind =]
theorem quatSection_one_zero : quatSection (1, 0) = quatI := rfl

@[simp, grind =]
theorem quatSection_zero_one : quatSection (0, 1) = quatJ := rfl

@[simp, grind =]
theorem quatSection_one_one : quatSection (1, 1) = quatK := rfl

/-- The map $s \colon V_4 \to Q_8$ is a right inverse (section) to $\pi \colon Q_8 \to V_4$. -/
@[simp, grind =]
theorem quatProj_quatSection (v : KleinFour) :
    quatProj (quatSection v) = Multiplicative.ofAdd v := by
  obtain ⟨v₁, v₂⟩ := v
  fin_cases v₁ <;> fin_cases v₂ <;> decide

/-- The section $s \colon V_4 \to Q_8$ is not a group homomorphism:
$s(1, 0) s(1, 0) = i^2 = -1 \neq 1 = s((1, 0) + (1, 0))$. -/
theorem quatSection_not_mul :
    quatSection (1, 0) * quatSection (1, 0) ≠ quatSection ((1, 0) + (1, 0)) := by
  decide

/-- For all $v, w \in V_4$, the multiplicative coboundary defect $s(v) s(w) s(v + w)^{-1}$ lies in
$\{1, -1\}$. -/
theorem quatSection_factor_mem (v w : KleinFour) :
    quatSection v * quatSection w * (quatSection (v + w))⁻¹ ∈
      ({1, quatNegOne} : Set (QuaternionGroup 2)) := by
  rw [← coe_center_quaternionGroup_two, SetLike.mem_coe, ← ker_quatProj_eq_center,
    MonoidHom.mem_ker]
  simp only [map_mul, map_inv, quatProj_quatSection, ofAdd_add, mul_inv_cancel]

/-- The section $2$-cocycle $d \colon V_4 \to V_4 \to \mathbb{F}_2$ measuring the failure of
`quatSection` to be a homomorphism via $(-1)^{d(v, w)} = s(v) s(w) s(v + w)^{-1}$. -/
def quatCocycle (v w : KleinFour) : ZMod 2 :=
  if quatSection v * quatSection w * (quatSection (v + w))⁻¹ = 1 then 0 else 1

theorem quatCocycle_def (v w : KleinFour) :
    quatCocycle v w =
      if quatSection v * quatSection w * (quatSection (v + w))⁻¹ = 1 then 0 else 1 :=
  rfl

/-- Defining relation $(-1)^{d(v, w)} = s(v) s(w) s(v + w)^{-1}$ for `quatCocycle`. -/
theorem quatSignHom_quatCocycle (v w : KleinFour) :
    quatSignHom (Multiplicative.ofAdd (quatCocycle v w)) =
      quatSection v * quatSection w * (quatSection (v + w))⁻¹ := by
  have hmem := quatSection_factor_mem v w
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h1 | hneg
  · rw [quatCocycle_def, h1]
    rfl
  · rw [quatCocycle_def, hneg]
    decide

/-- The cocycle entry $d(v, w)$ vanishes if and only if $s(v) s(w) = s(v + w)$. -/
theorem quatCocycle_eq_zero_iff (v w : KleinFour) :
    quatCocycle v w = 0 ↔ quatSection v * quatSection w = quatSection (v + w) := by
  rw [quatCocycle_def, ite_eq_left_iff, mul_inv_eq_one]
  exact ⟨fun h ↦ Classical.byContradiction fun hne ↦ one_ne_zero (h hne), fun h hne ↦ absurd h hne⟩

/-- Explicit bilinear formula for `quatCocycle` on $V_4 = \mathbb{F}_2 \times \mathbb{F}_2$:
$d((v_1, v_2), (w_1, w_2)) = v_1 w_1 + v_2 w_1 + v_2 w_2$. -/
theorem quatCocycle_eq_bilinear (v w : KleinFour) :
    quatCocycle v w = v.1 * w.1 + v.2 * w.1 + v.2 * w.2 := by
  obtain ⟨v₁, v₂⟩ := v
  obtain ⟨w₁, w₂⟩ := w
  fin_cases v₁ <;> fin_cases v₂ <;> fin_cases w₁ <;> fin_cases w₂ <;> decide

/-- The section factor set `quatCocycle` is a normalized $2$-cocycle on $V_4$ with values in
$\mathbb{F}_2$: $d(0, v) = d(v, 0) = 0$ and $d(v, w) - d(u + v, w) + d(u, v + w) - d(u, v) = 0$
for all $u, v, w \in V_4$. -/
theorem isNormalizedCocycle_quatCocycle : Loop.IsNormalizedCocycle quatCocycle := by
  rw [Loop.isNormalizedCocycle_iff]
  refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun u v w ↦ ?_⟩
  · simp [quatCocycle_eq_bilinear]
  · simp [quatCocycle_eq_bilinear]
  · simp only [quatCocycle_eq_bilinear, Prod.fst_add, Prod.snd_add]
    ring

/-- Canonical `Group` instance on the central extension $\mathbb{F}_2 \times_d V_4$ associated to
`quatCocycle`. -/
instance instGroupQuatCentralTwist :
    Group (Loop.CentralTwist KleinFour (ZMod 2) quatCocycle) :=
  Loop.CentralTwist.groupOfIsNormalizedCocycle isNormalizedCocycle_quatCocycle

private lemma quatSignHom_comm_quatSection (t : ZMod 2) (v : KleinFour) :
    quatSignHom (Multiplicative.ofAdd t) * quatSection v =
      quatSection v * quatSignHom (Multiplicative.ofAdd t) := by
  have hmem : quatSignHom (Multiplicative.ofAdd t) ∈ Subgroup.center (QuaternionGroup 2) := by
    rw [← ker_quatProj_eq_center, ← range_quatSignHom_eq_ker_quatProj]
    exact ⟨Multiplicative.ofAdd t, rfl⟩
  exact (Subgroup.mem_center_iff.mp hmem (quatSection v)).symm

/-- Explicit group isomorphism $\phi \colon \mathbb{F}_2 \times_d V_4 \xrightarrow{\sim} Q_8$
sending $(t, v) \mapsto (-1)^t s(v)$, reconstructing the nonabelian group $Q_8$ from the abelian
groups $\mathbb{F}_2$ and $V_4$ together with the $2$-cocycle `quatCocycle`. -/
def quatCentralTwistEquiv :
    Loop.CentralTwist KleinFour (ZMod 2) quatCocycle ≃* QuaternionGroup 2 where
  toFun x := quatSignHom (Multiplicative.ofAdd x.fst) * quatSection x.snd
  invFun g :=
    let v := Multiplicative.toAdd (quatProj g)
    ⟨if g * (quatSection v)⁻¹ = 1 then 0 else 1, v⟩
  left_inv x := by
    obtain ⟨t, v⟩ := x
    have hv : Multiplicative.toAdd (quatProj (quatSignHom (Multiplicative.ofAdd t) *
        quatSection v)) = v := by
      have hker : quatProj (quatSignHom (Multiplicative.ofAdd t)) = 1 := by
        rw [← MonoidHom.mem_ker, ← range_quatSignHom_eq_ker_quatProj]
        exact ⟨Multiplicative.ofAdd t, rfl⟩
      rw [map_mul, hker, one_mul, quatProj_quatSection, toAdd_ofAdd]
    apply Loop.CentralTwist.ext
    · dsimp only
      rw [hv, mul_inv_cancel_right]
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) t with rfl | rfl <;> decide
    · exact hv
  right_inv g := by
    dsimp only
    set v := Multiplicative.toAdd (quatProj g)
    have hker : g * (quatSection v)⁻¹ ∈ quatProj.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, quatProj_quatSection, ofAdd_toAdd, mul_inv_cancel]
    rcases (mem_ker_quatProj_iff _).mp hker with h1 | hneg
    · rw [h1]
      change 1 * quatSection v = g
      rw [one_mul]
      exact (mul_inv_eq_one.mp h1).symm
    · have hval : (if quatNegOne = (1 : QuaternionGroup 2) then (0 : ZMod 2) else 1) = 1 := by
        decide
      rw [hneg, hval, quatSignHom_ofAdd_one, ← hneg, inv_mul_cancel_right]
  map_mul' x y := by
    change quatSignHom (Multiplicative.ofAdd (x.fst + y.fst + quatCocycle x.snd y.snd)) *
        quatSection (x.snd + y.snd) =
      (quatSignHom (Multiplicative.ofAdd x.fst) * quatSection x.snd) *
        (quatSignHom (Multiplicative.ofAdd y.fst) * quatSection y.snd)
    rw [ofAdd_add, ofAdd_add, map_mul, map_mul, quatSignHom_quatCocycle]
    calc
      quatSignHom (Multiplicative.ofAdd x.fst) * quatSignHom (Multiplicative.ofAdd y.fst) *
          (quatSection x.snd * quatSection y.snd * (quatSection (x.snd + y.snd))⁻¹) *
          quatSection (x.snd + y.snd)
        = quatSignHom (Multiplicative.ofAdd x.fst) *
            (quatSignHom (Multiplicative.ofAdd y.fst) * quatSection x.snd) *
            quatSection y.snd := by
          simp only [mul_assoc, inv_mul_cancel, mul_one]
      _ = (quatSignHom (Multiplicative.ofAdd x.fst) * quatSection x.snd) *
            (quatSignHom (Multiplicative.ofAdd y.fst) * quatSection y.snd) := by
          rw [quatSignHom_comm_quatSection y.fst x.snd]
          simp only [mul_assoc]

@[simp, grind =]
theorem quatCentralTwistEquiv_apply
    (x : Loop.CentralTwist KleinFour (ZMod 2) quatCocycle) :
    quatCentralTwistEquiv x = quatSignHom (Multiplicative.ofAdd x.fst) * quatSection x.snd :=
  rfl

/-! ### 4. Analysis and Repair of the Displayed $4 \times 4$ Table -/

/-- Verbatim formalization of the $4 \times 4$ table printed in Section 2 (with row index $v$ and
column index $w$ ordered $00, 10, 01, 11$):
- row $00$: $0, 0, 0, 0$,
- row $10$: $0, 1, 1, 0$,
- row $01$: $0, 0, 1, 1$,
- row $11$: $0, 1, 0, 1$. -/
def quatDisplayedTable (v w : KleinFour) : ZMod 2 :=
  if v = (0, 0) then
    if w = (0, 0) then 0 else if w = (1, 0) then 0 else if w = (0, 1) then 0 else 0
  else if v = (1, 0) then
    if w = (0, 0) then 0 else if w = (1, 0) then 1 else if w = (0, 1) then 1 else 0
  else if v = (0, 1) then
    if w = (0, 0) then 0 else if w = (1, 0) then 0 else if w = (0, 1) then 1 else 1
  else
    if w = (0, 0) then 0 else if w = (1, 0) then 1 else if w = (0, 1) then 0 else 1

theorem quatDisplayedTable_def (v w : KleinFour) :
    quatDisplayedTable v w =
      if v = (0, 0) then
        if w = (0, 0) then 0 else if w = (1, 0) then 0 else if w = (0, 1) then 0 else 0
      else if v = (1, 0) then
        if w = (0, 0) then 0 else if w = (1, 0) then 1 else if w = (0, 1) then 1 else 0
      else if v = (0, 1) then
        if w = (0, 0) then 0 else if w = (1, 0) then 0 else if w = (0, 1) then 1 else 1
      else
        if w = (0, 0) then 0 else if w = (1, 0) then 1 else if w = (0, 1) then 0 else 1 :=
  rfl

/-- At row $v = (1, 0)$ and column $w = (0, 1)$, the displayed table has entry $1$, whereas the
section cocycle $d((1, 0), (0, 1))$ equals $0$ since $i j k^{-1} = 1$. -/
theorem quatDisplayedTable_ne_quatCocycle_apply :
    quatDisplayedTable (1, 0) (0, 1) ≠ quatCocycle (1, 0) (0, 1) := by
  decide

/-- Evaluated at $v = (1, 0)$ and $w = (0, 1)$, the displayed table entry gives
$(-1)^1 = -1 \neq 1 = s(1, 0) s(0, 1) s((1, 0) + (0, 1))^{-1}$. -/
theorem quatSignHom_quatDisplayedTable_ne :
    quatSignHom (Multiplicative.ofAdd (quatDisplayedTable (1, 0) (0, 1))) ≠
      quatSection (1, 0) * quatSection (0, 1) * (quatSection ((1, 0) + (0, 1)))⁻¹ := by
  decide

/-- Exact transpose identity: for all $v, w \in V_4$, the displayed $4 \times 4$ table equals the
swapped section cocycle $d(w, v)$. -/
theorem quatDisplayedTable_eq_swap (v w : KleinFour) :
    quatDisplayedTable v w = quatCocycle w v := by
  obtain ⟨v₁, v₂⟩ := v
  obtain ⟨w₁, w₂⟩ := w
  fin_cases v₁ <;> fin_cases v₂ <;> fin_cases w₁ <;> fin_cases w₂ <;> decide

/-- The displayed table and `quatCocycle` are coboundary-equivalent via the normalized $1$-cochain
$\varphi(v_1, v_2) = v_1 v_2$ (corresponding to replacing $s(1, 1) = k$ with $-k = j i$). -/
theorem areCoboundaryEquiv_quatCocycle_quatDisplayedTable :
    Loop.AreCoboundaryEquiv quatCocycle quatDisplayedTable := by
  rw [Loop.areCoboundaryEquiv_iff]
  refine ⟨fun v ↦ v.1 * v.2, by decide, fun u v ↦ ?_⟩
  rw [quatDisplayedTable_eq_swap, quatCocycle_eq_bilinear, quatCocycle_eq_bilinear]
  obtain ⟨u₁, u₂⟩ := u
  obtain ⟨v₁, v₂⟩ := v
  fin_cases u₁ <;> fin_cases u₂ <;> fin_cases v₁ <;> fin_cases v₂ <;> decide

/-- The displayed $4 \times 4$ table is itself a valid normalized $2$-cocycle on $V_4$ with values
in $\mathbb{F}_2$. -/
theorem isNormalizedCocycle_quatDisplayedTable :
    Loop.IsNormalizedCocycle quatDisplayedTable :=
  isNormalizedCocycle_quatCocycle.isTwistedCocycle.of_areCoboundaryEquiv
    areCoboundaryEquiv_quatCocycle_quatDisplayedTable

/-- Canonical `Group` instance on the central extension associated to `quatDisplayedTable`. -/
instance instGroupQuatDisplayedCentralTwist :
    Group (Loop.CentralTwist KleinFour (ZMod 2) quatDisplayedTable) :=
  Loop.CentralTwist.groupOfIsNormalizedCocycle isNormalizedCocycle_quatDisplayedTable

/-- Explicit group isomorphism from the central extension of `quatDisplayedTable` onto
`QuaternionGroup 2`, constructed by composing the explicit coboundary gauge transformation
$(t, v) \mapsto (t + v_1 v_2, v)$ with `quatCentralTwistEquiv`. -/
def quatDisplayedCentralTwistEquiv :
    Loop.CentralTwist KleinFour (ZMod 2) quatDisplayedTable ≃* QuaternionGroup 2 :=
  (MulEquiv.mk
    (Equiv.mk
      (fun x : Loop.CentralTwist KleinFour (ZMod 2) quatDisplayedTable ↦
        (⟨x.fst + x.snd.1 * x.snd.2, x.snd⟩ :
          Loop.CentralTwist KleinFour (ZMod 2) quatCocycle))
      (fun y : Loop.CentralTwist KleinFour (ZMod 2) quatCocycle ↦
        (⟨y.fst - y.snd.1 * y.snd.2, y.snd⟩ :
          Loop.CentralTwist KleinFour (ZMod 2) quatDisplayedTable))
      (fun ⟨t, v⟩ ↦ Loop.CentralTwist.ext (add_sub_cancel_right t _) rfl)
      (fun ⟨t, v⟩ ↦ Loop.CentralTwist.ext (sub_add_cancel t _) rfl))
    (fun x y ↦ by
      apply Loop.CentralTwist.ext
      · change x.fst + y.fst + quatDisplayedTable x.snd y.snd +
            (x.snd + y.snd).1 * (x.snd + y.snd).2 =
          (x.fst + x.snd.1 * x.snd.2) + (y.fst + y.snd.1 * y.snd.2) +
            quatCocycle x.snd y.snd
        obtain ⟨s, u₁, u₂⟩ := x
        obtain ⟨t, v₁, v₂⟩ := y
        fin_cases s <;> fin_cases t <;>
          fin_cases u₁ <;> fin_cases u₂ <;> fin_cases v₁ <;> fin_cases v₂ <;> decide
      · rfl)).trans quatCentralTwistEquiv

@[simp, grind =]
theorem quatDisplayedCentralTwistEquiv_apply
    (x : Loop.CentralTwist KleinFour (ZMod 2) quatDisplayedTable) :
    quatDisplayedCentralTwistEquiv x =
      quatSignHom (Multiplicative.ofAdd (x.fst + x.snd.1 * x.snd.2)) * quatSection x.snd :=
  rfl

end Papers.arxiv_1903_02748

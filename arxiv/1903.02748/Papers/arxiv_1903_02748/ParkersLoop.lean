module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Nagy, David Michael Roberts,
   "(Re)constructing Code Loops", arXiv:1903.02748, https://arxiv.org/abs/1903.02748, DOI:
   https://doi.org/10.1080/00029890.2021.1852047. Original paper copyright (c) 2019-2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Algebra.Loop.GriessConstruction
public import Papers.arxiv_1903_02748.CodesAndGolay
public import Papers.arxiv_1903_02748.GriessAlgorithm

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Parker's Loop $\mathcal{P}$, Lemma 2 Decomposition, and $(\mathbb{F}_2)^7 < \mathcal{P}$

This module formalizes the construction of Parker's loop $\mathcal{P}$ and Lemma 2 from Section 5
and Section 6 of Ben Nagy and David Michael Roberts, *(Re)constructing Code Loops*
(`arXiv:1903.02748`):

1. **Parker's cocycle and Parker's loop (`parkerCocycle`, `ParkersLoop`)**: specialization of
   Griess's canonical basis cocycle (`Loop.griessCocycle golayCodeBasis`) to the extended binary
   Golay code `golayCode`, proof that it matches the $\rho \equiv 0$ output of Algorithm 1
   (`parkerCocycle_eq_algo_zero`) and satisfies `Loop.IsCodeCocycle`, proof that `ParkersLoop` is
   a non-associative diassociative Moufang code loop of order `8192` (`natCard_parkersLoop`), with
   multiplication table of `67108864` entries and cocycle table of `16777216` entries, and
   isomorphism uniqueness (`parkersLoopMulEquivOfIsCodeCocycle`,
   `parkersLoop_mulEquiv_binaryGolay`).
2. **Vanishing on `golayV` and the subgroup $(\mathbb{F}_2)^7 < \mathcal{P}$**: proof that
   `parkerCocycle` vanishes identically on `golayV × golayV` (`parkerCocycle_eq_zero_of_mem_golayV`)
   via `eight_dvd_hammingNorm_golayBasis_left`, `four_dvd_hammingNorm_mul_golayBasis_left`, and
   `two_dvd_hammingNorm_triple_golayBasis_left`, whence the restricted subloop
   `ParkersLoopRestrictV` splits as the direct product elementary abelian $2$-group
   `Multiplicative (Fin 7 → ZMod 2)` of order `128` embedding into `ParkersLoop`.
3. **Lemma 2 complementary subspace decomposition and `16129`-entry reduction**: proof of Lemma 2
   (`codeCocycle_decomposition`), the Section 6 three-quadrant variant
   (`codeCocycle_decomposition_upper`), and the $(2^{k+1}-1)^2$ domain cardinality formula
   (`card_union_sq_eq`), together with their specialization to `golayCode = golayV ⊕ golayW`
   yielding the 8-term identity (`parkerCocycle_decomposition`), upper-quadrant variant
   (`parkerCocycle_decomposition_upper`), off-diagonal swap (`parkerCocycle_offDiag_swap`), and
   exact count `(64 + 64 - 1)^2 = 16129` (`natCard_parker_union_sq`).

## Main declarations

- `Papers.arxiv_1903_02748.parkerCocycle`, `Papers.arxiv_1903_02748.parkerCocycle_def`,
  `Papers.arxiv_1903_02748.parkerCocycle_eq_algo_zero`,
  `Papers.arxiv_1903_02748.isCodeCocycle_parkerCocycle`,
  `Papers.arxiv_1903_02748.ParkersLoop`, `Papers.arxiv_1903_02748.instLoopParkersLoop`,
  `Papers.arxiv_1903_02748.isMoufang_parkersLoop`,
  `Papers.arxiv_1903_02748.isCodeLoop_parkersLoop`,
  `Papers.arxiv_1903_02748.parkersLoop_mul_assoc_of_two_gen`,
  `Papers.arxiv_1903_02748.not_mul_assoc_parkersLoop`,
  `Papers.arxiv_1903_02748.natCard_parkersLoop`,
  `Papers.arxiv_1903_02748.natCard_parkersLoop_mulTable`,
  `Papers.arxiv_1903_02748.natCard_golayCode_sq`,
  `Papers.arxiv_1903_02748.parkersLoopMulEquivOfIsCodeCocycle`,
  `Papers.arxiv_1903_02748.parkersLoop_mulEquiv_binaryGolay`.
- `Papers.arxiv_1903_02748.parkerCocycle_eq_zero_of_mem_golayV`,
  `Papers.arxiv_1903_02748.ParkersLoopRestrictV`,
  `Papers.arxiv_1903_02748.instLoopParkersLoopRestrictV`,
  `Papers.arxiv_1903_02748.parkersLoopRestrictVEquivProd`,
  `Papers.arxiv_1903_02748.parkersLoopRestrictVEquivFin7`,
  `Papers.arxiv_1903_02748.parkersLoopRestrictV_mul_assoc`,
  `Papers.arxiv_1903_02748.parkersLoopRestrictVGroup`,
  `Papers.arxiv_1903_02748.natCard_parkersLoopRestrictV`,
  `Papers.arxiv_1903_02748.parkersLoopRestrictVHom`,
  `Papers.arxiv_1903_02748.parkersLoopRestrictVHom_injective`,
  `Papers.arxiv_1903_02748.range_parkersLoopRestrictVHom`.
- `Papers.arxiv_1903_02748.codeCocycle_decomposition`,
  `Papers.arxiv_1903_02748.codeCocycle_decomposition_upper`,
  `Papers.arxiv_1903_02748.card_union_sq_eq`,
  `Papers.arxiv_1903_02748.parkerCocycle_decomposition`,
  `Papers.arxiv_1903_02748.parkerCocycle_decomposition_upper`,
  `Papers.arxiv_1903_02748.parkerCocycle_offDiag_swap`,
  `Papers.arxiv_1903_02748.natCard_parker_union_sq`.

## Source correspondence

- `code_loops_sandbox.tex` (`arXiv:1903.02748`):
  - Section 1 (`lines 101–105`), Section 5 (`lines 360–425`, Lemma 2, Eq. (6)), Section 6
    (`lines 436–448`, Eq. (4)):
    `parkerCocycle`, `parkerCocycle_eq_algo_zero`, `isCodeCocycle_parkerCocycle`, `ParkersLoop`,
    `isMoufang_parkersLoop`, `isCodeLoop_parkersLoop`, `parkersLoop_mul_assoc_of_two_gen`,
    `not_mul_assoc_parkersLoop`, `natCard_parkersLoop`, `natCard_parkersLoop_mulTable`,
    `natCard_golayCode_sq`, `parkerCocycle_eq_zero_of_mem_golayV`,
    `parkersLoopRestrictVEquivFin7`, `natCard_parkersLoopRestrictV`,
    `codeCocycle_decomposition`, `codeCocycle_decomposition_upper`, `card_union_sq_eq`,
    `parkerCocycle_decomposition`, `parkerCocycle_decomposition_upper`,
    `parkerCocycle_offDiag_swap`, `natCard_parker_union_sq`.
-/

public section

namespace Papers.arxiv_1903_02748

open TauCeti

/-! ### 1. Parker's Cocycle and Parker's Loop $\mathcal{P}$ -/

/-- Parker's code cocycle on the extended binary Golay code `golayCode`, constructed via
`Loop.griessCocycle` along the ordered basis `golayCodeBasis` (`b₁, …, b₁₂`). -/
noncomputable def parkerCocycle : golayCode → golayCode → ZMod 2 :=
  Loop.griessCocycle golayCodeBasis

/-- Definitional expansion of `Papers.arxiv_1903_02748.parkerCocycle`. -/
theorem parkerCocycle_def : parkerCocycle = Loop.griessCocycle golayCodeBasis := by
  rfl

/-- `parkerCocycle` equals the $\rho \equiv 0$ terminal output of Algorithm 1 along
`golayCodeBasis`. -/
theorem parkerCocycle_eq_algo_zero :
    parkerCocycle = griessBasisCocycle golayCodeBasis (fun _ _ ↦ 0) := by
  rw [parkerCocycle_def]
  exact griessCocycle_eq_griessBasisCocycle_zero isDoublyEven_golayCode golayCodeBasis

/-- `parkerCocycle` is a code cocycle on `golayCode`. -/
theorem isCodeCocycle_parkerCocycle : Loop.IsCodeCocycle golayCode parkerCocycle := by
  rw [parkerCocycle_def]
  exact Loop.isCodeCocycle_griessCocycle isDoublyEven_golayCode golayCodeBasis

@[simp, grind =]
theorem parkerCocycle_zero_left (v : golayCode) : parkerCocycle 0 v = 0 :=
  isCodeCocycle_parkerCocycle.zero_left v

@[simp, grind =]
theorem parkerCocycle_zero_right (v : golayCode) : parkerCocycle v 0 = 0 :=
  isCodeCocycle_parkerCocycle.zero_right v

/-- Parker's loop $\mathcal{P} := \mathbb{F}_2 \times_{\theta} \mathcal{G}$, the central code loop
of order `8192` over the extended binary Golay code. -/
abbrev ParkersLoop : Type := Loop.CodeLoop golayCode parkerCocycle

/-- Canonical `Loop` instance on `ParkersLoop`. -/
noncomputable instance instLoopParkersLoop : Loop ParkersLoop :=
  Loop.CentralTwist.loopOfTwisted isCodeCocycle_parkerCocycle.isTwistedCocycle

/-- `ParkersLoop` is a Moufang loop. -/
theorem isMoufang_parkersLoop : Loop.IsMoufang ParkersLoop :=
  Loop.CodeLoop.isMoufang isDoublyEven_golayCode isCodeCocycle_parkerCocycle

/-- `ParkersLoop` is a code loop. -/
theorem isCodeLoop_parkersLoop : Loop.IsCodeLoop ParkersLoop :=
  ⟨24, golayCode, isDoublyEven_golayCode, parkerCocycle, isCodeCocycle_parkerCocycle,
    ⟨MulEquiv.refl ParkersLoop⟩⟩

/-- `ParkersLoop` is diassociative: every subloop generated by two elements is associative. -/
theorem parkersLoop_mul_assoc_of_two_gen (x y : ParkersLoop) {a b c : ParkersLoop}
    (ha : a ∈ Loop.subloopClosure {x, y})
    (hb : b ∈ Loop.subloopClosure {x, y})
    (hc : c ∈ Loop.subloopClosure {x, y}) :
    (a * b) * c = a * (b * c) :=
  Loop.CodeLoop.mul_assoc_of_two_gen isDoublyEven_golayCode isCodeCocycle_parkerCocycle
    x y ha hb hc

/-- `ParkersLoop` has exact order `8192`. -/
theorem natCard_parkersLoop : Nat.card ParkersLoop = 8192 := by
  rw [Loop.natCard_codeLoop, finrank_golayCode]
  norm_num

/-- The full multiplication table `ParkersLoop × ParkersLoop` has `67108864` entries. -/
theorem natCard_parkersLoop_mulTable : Nat.card (ParkersLoop × ParkersLoop) = 67108864 := by
  rw [Nat.card_prod, natCard_parkersLoop]

/-- The full code cocycle table `golayCode × golayCode` has `16777216` entries. -/
theorem natCard_golayCode_sq : Nat.card (golayCode × golayCode) = 16777216 := by
  rw [Nat.card_prod, natCard_golayCode]

private lemma tripleInterParity_b10_b11_b12 :
    BinaryWord.tripleInterParity (golayBasis 9) (golayBasis 10) (golayBasis 11) = 1 := by
  rw [BinaryWord.tripleInterParity_def]
  decide

/-- `ParkersLoop` is genuinely non-associative, witnessed on the basis triple `b₁₀, b₁₁, b₁₂`. -/
theorem not_mul_assoc_parkersLoop : ¬ ∀ x y z : ParkersLoop, (x * y) * z = x * (y * z) := by
  intro hassoc
  have hnorm := (Loop.CentralTwist.mul_assoc_iff
    isCodeCocycle_parkerCocycle.zero_left isCodeCocycle_parkerCocycle.zero_right).mp hassoc
  have h0 := hnorm.cocycle_eq (golayCodeBasis 9) (golayCodeBasis 10) (golayCodeBasis 11)
  have h1 := isCodeCocycle_parkerCocycle.eq_triple
    (golayCodeBasis 9) (golayCodeBasis 10) (golayCodeBasis 11)
  simp only [coe_golayCodeBasis] at h1
  rw [tripleInterParity_b10_b11_b12] at h1
  exact one_ne_zero (h1.symm.trans h0)

/-- Any code cocycle `θ` on `golayCode` yields a code loop multiplicatively isomorphic to
`ParkersLoop`. -/
noncomputable def parkersLoopMulEquivOfIsCodeCocycle {θ : golayCode → golayCode → ZMod 2}
    (hθ : Loop.IsCodeCocycle golayCode θ) :
    let _ : Loop (Loop.CodeLoop golayCode θ) :=
      Loop.CentralTwist.loopOfTwisted hθ.isTwistedCocycle
    ParkersLoop ≃* Loop.CodeLoop golayCode θ :=
  Loop.CodeLoop.mulEquivOfIsCodeCocycle isCodeCocycle_parkerCocycle hθ

private lemma hammingNorm_comp_symm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (w : κ → ZMod 2) :
    hammingNorm (w ∘ e) = hammingNorm w := by
  simp only [hammingNorm]
  refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ e.injective h) (fun j hj ↦ ⟨e.symm j, ?_, e.apply_symm_apply j⟩)
  · simpa using hi
  · simpa using hj

private noncomputable def codeLinearEquivOfPerm {n : ℕ} {C D : LinearCode (ZMod 2) (Fin n)}
    (e : Fin n ≃ Fin n)
    (he : C.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm :
      (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) = D) :
    C ≃ₗ[ZMod 2] D :=
  (C.equivMapOfInjective
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm :
      (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).injective).trans
    (LinearEquiv.ofEq _ D he)

/-- Uniqueness of Parker's loop across the standard extended binary Golay code
`TauCeti.BinaryGolay.code`: for any code cocycle `θ'` on `BinaryGolay.code`, `ParkersLoop` is
multiplicatively isomorphic to `Loop.CodeLoop BinaryGolay.code θ'`. -/
theorem parkersLoop_mulEquiv_binaryGolay
    {θ' : BinaryGolay.code → BinaryGolay.code → ZMod 2}
    (hθ' : Loop.IsCodeCocycle BinaryGolay.code θ') :
    let _ : Loop (Loop.CodeLoop BinaryGolay.code θ') :=
      Loop.CentralTwist.loopOfTwisted hθ'.isTwistedCocycle
    Nonempty (ParkersLoop ≃* Loop.CodeLoop BinaryGolay.code θ') := by
  obtain ⟨e, he⟩ := isPermutationEquivalent_iff.mp isPermutationEquivalent_golayCode
  let f : golayCode ≃ₗ[ZMod 2] BinaryGolay.code := codeLinearEquivOfPerm e he
  have hf_apply : ∀ (x : golayCode) (i : Fin 24), (f x).1 i = x.1 (e.symm i) :=
    fun _ _ ↦ rfl
  let θ : golayCode → golayCode → ZMod 2 := fun u v ↦ θ' (f u) (f v)
  have h_triple : ∀ u v w : golayCode,
      BinaryWord.tripleInterParity (f u).1 (f v).1 (f w).1 =
        BinaryWord.tripleInterParity u.1 v.1 w.1 := fun u v w ↦ by
    simp only [BinaryWord.tripleInterParity_def]
    have hcomp : (f u).1 * (f v).1 * (f w).1 = (u.1 * v.1 * w.1) ∘ e.symm := by
      ext i; simp [hf_apply]
    rw [hcomp, hammingNorm_comp_symm]
  have h_half : ∀ v w : golayCode,
      BinaryWord.halfInterWeight (f v).1 (f w).1 = BinaryWord.halfInterWeight v.1 w.1 :=
    fun v w ↦ by
      simp only [BinaryWord.halfInterWeight_def]
      have hcomp : (f v).1 * (f w).1 = (v.1 * w.1) ∘ e.symm := by
        ext i; simp [hf_apply]
      rw [hcomp, hammingNorm_comp_symm]
  have h_quarter : ∀ v : golayCode,
      BinaryWord.quarterWeight (f v).1 = BinaryWord.quarterWeight v.1 := fun v ↦ by
    simp only [BinaryWord.quarterWeight_def]
    have hcomp : (f v).1 = v.1 ∘ e.symm := by ext i; simp [hf_apply]
    rw [hcomp, hammingNorm_comp_symm]
  have hθ : Loop.IsCodeCocycle golayCode θ := by
    rw [Loop.isCodeCocycle_iff]
    refine ⟨fun u v w ↦ ?_, fun v w ↦ ?_, fun v ↦ ?_⟩
    · simpa only [θ, map_add, h_triple] using hθ'.eq_triple (f u) (f v) (f w)
    · simpa only [θ, h_half] using hθ'.eq_halfInter (f v) (f w)
    · simpa only [θ, h_quarter] using hθ'.eq_quarter (f v)
  let _ : Loop (Loop.CodeLoop golayCode θ) := Loop.CentralTwist.loopOfTwisted hθ.isTwistedCocycle
  let _ : Loop (Loop.CodeLoop BinaryGolay.code θ') :=
    Loop.CentralTwist.loopOfTwisted hθ'.isTwistedCocycle
  let iso : Loop.CodeLoop golayCode θ ≃* Loop.CodeLoop BinaryGolay.code θ' :=
    { toFun := fun x ↦ ⟨x.fst, f x.snd⟩
      invFun := fun y ↦ ⟨y.fst, f.symm y.snd⟩
      left_inv := fun x ↦ Loop.CentralTwist.ext rfl (f.symm_apply_apply x.snd)
      right_inv := fun y ↦ Loop.CentralTwist.ext rfl (f.apply_symm_apply y.snd)
      map_mul' := fun x y ↦ Loop.CentralTwist.ext rfl (map_add f x.snd y.snd) }
  exact ⟨(parkersLoopMulEquivOfIsCodeCocycle hθ).trans iso⟩

/-! ### 2. Vanishing on `golayV` and the Elementary Subgroup $(\mathbb{F}_2)^7 < \mathcal{P}$ -/

private lemma quarterWeight_golayBasis_left (i : Fin 6) :
    BinaryWord.quarterWeight (golayBasis (Fin.castAdd 6 i)) = 0 := by
  obtain ⟨k, hk⟩ := eight_dvd_hammingNorm_golayBasis_left i
  rw [BinaryWord.quarterWeight_def, hk, show 8 * k / 4 = 2 * k by omega, Nat.cast_mul]
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]

private lemma halfInterWeight_golayBasis_left (r i : Fin 6) :
    BinaryWord.halfInterWeight (golayBasis (Fin.castAdd 6 r))
      (golayBasis (Fin.castAdd 6 i)) = 0 := by
  obtain ⟨k, hk⟩ := four_dvd_hammingNorm_mul_golayBasis_left r i
  rw [BinaryWord.halfInterWeight_def, hk, show 4 * k / 2 = 2 * k by omega, Nat.cast_mul]
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]

private lemma tripleInterParity_golayBasis_left (r s i : Fin 6) :
    BinaryWord.tripleInterParity (golayBasis (Fin.castAdd 6 r))
      (golayBasis (Fin.castAdd 6 s)) (golayBasis (Fin.castAdd 6 i)) = 0 := by
  obtain ⟨k, hk⟩ := two_dvd_hammingNorm_triple_golayBasis_left r s i
  rw [BinaryWord.tripleInterParity_def, hk, Nat.cast_mul]
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]

private lemma repr_golayCodeBasis_natAdd_eq_zero_of_mem_golayV {v : golayCode}
    (hv : v ∈ golayV) (j : Fin 6) :
    golayCodeBasis.repr v (Fin.natAdd 6 j) = 0 := by
  rw [golayV_def] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [Module.Basis.repr_self]
    have hne : Fin.natAdd 6 j ≠ Fin.castAdd 6 i := fun h ↦ by
      have hv' := congrArg Fin.val h
      simp [Fin.natAdd] at hv'
      omega
    exact Finsupp.single_eq_of_ne hne
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, hx, hy, add_zero]
  | smul a x _ hx =>
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, hx, smul_zero]

/-- `parkerCocycle` vanishes identically on `golayV × golayV`. -/
theorem parkerCocycle_eq_zero_of_mem_golayV :
    ∀ v₁ ∈ golayV, ∀ v₂ ∈ golayV, parkerCocycle v₁ v₂ = 0 := by
  intro v₁ hv₁ v₂ hv₂
  rw [parkerCocycle_def, Loop.griessCocycle_eq_cubic_sum isDoublyEven_golayCode golayCodeBasis]
  have h1 : ∀ i : Fin 12,
      golayCodeBasis.repr v₁ i * golayCodeBasis.repr v₂ i *
        BinaryWord.quarterWeight (golayCodeBasis i).1 = 0 := by
    intro i
    by_cases hi : i.val < 6
    · have hi' : i = Fin.castAdd 6 ⟨i.val, hi⟩ := Fin.ext rfl
      rw [hi', coe_golayCodeBasis, quarterWeight_golayBasis_left, mul_zero]
    · have hlt : i.val < 12 := i.isLt
      have hi' : i = Fin.natAdd 6 (⟨i.val - 6, by omega⟩ : Fin 6) :=
        Fin.ext (by simp [Fin.natAdd]; omega)
      rw [hi', repr_golayCodeBasis_natAdd_eq_zero_of_mem_golayV hv₁, zero_mul, zero_mul]
  have h2 : ∀ i : Fin 12, ∀ r ∈ Finset.univ.filter (· < i),
      golayCodeBasis.repr v₁ r * golayCodeBasis.repr v₂ i *
        BinaryWord.halfInterWeight (golayCodeBasis r).1 (golayCodeBasis i).1 = 0 := by
    intro i r hr
    by_cases hi : i.val < 6
    · have hri : r.val < 6 := lt_trans (Finset.mem_filter.mp hr).2 hi
      have hi' : i = Fin.castAdd 6 ⟨i.val, hi⟩ := Fin.ext rfl
      have hr' : r = Fin.castAdd 6 ⟨r.val, hri⟩ := Fin.ext rfl
      rw [hi', hr', coe_golayCodeBasis, coe_golayCodeBasis,
        halfInterWeight_golayBasis_left, mul_zero]
    · have hlt : i.val < 12 := i.isLt
      have hi' : i = Fin.natAdd 6 (⟨i.val - 6, by omega⟩ : Fin 6) :=
        Fin.ext (by simp [Fin.natAdd]; omega)
      rw [hi', repr_golayCodeBasis_natAdd_eq_zero_of_mem_golayV hv₂, mul_zero, zero_mul]
  have h3 : ∀ i : Fin 12, ∀ s ∈ Finset.univ.filter (· < i), ∀ r ∈ Finset.univ.filter (· < s),
      (golayCodeBasis.repr v₁ r * golayCodeBasis.repr v₁ s * golayCodeBasis.repr v₂ i +
        golayCodeBasis.repr v₁ r * golayCodeBasis.repr v₁ i * golayCodeBasis.repr v₂ s +
        golayCodeBasis.repr v₁ s * golayCodeBasis.repr v₁ i * golayCodeBasis.repr v₂ r) *
        BinaryWord.tripleInterParity (golayCodeBasis r).1 (golayCodeBasis s).1
          (golayCodeBasis i).1 = 0 := by
    intro i s hs r hr
    by_cases hi : i.val < 6
    · have hsi : s.val < 6 := lt_trans (Finset.mem_filter.mp hs).2 hi
      have hrs : r.val < 6 := lt_trans (Finset.mem_filter.mp hr).2 hsi
      have hi' : i = Fin.castAdd 6 ⟨i.val, hi⟩ := Fin.ext rfl
      have hs' : s = Fin.castAdd 6 ⟨s.val, hsi⟩ := Fin.ext rfl
      have hr' : r = Fin.castAdd 6 ⟨r.val, hrs⟩ := Fin.ext rfl
      rw [hi', hs', hr', coe_golayCodeBasis, coe_golayCodeBasis, coe_golayCodeBasis,
        tripleInterParity_golayBasis_left, mul_zero]
    · have hlt : i.val < 12 := i.isLt
      have hi' : i = Fin.natAdd 6 (⟨i.val - 6, by omega⟩ : Fin 6) :=
        Fin.ext (by simp [Fin.natAdd]; omega)
      rw [hi', repr_golayCodeBasis_natAdd_eq_zero_of_mem_golayV hv₁,
        repr_golayCodeBasis_natAdd_eq_zero_of_mem_golayV hv₂]
      ring
  rw [Finset.sum_eq_zero fun i _ ↦ h1 i,
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun r hr ↦ h2 i r hr,
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun s hs ↦
      Finset.sum_eq_zero fun r hr ↦ h3 i s hs r hr]
  simp

/-- The restricted subloop $\mathcal{P}|_V$ of `ParkersLoop` over the `6`-dimensional subspace
`golayV`. -/
abbrev ParkersLoopRestrictV : Type :=
  Loop.CentralTwist.RestrictSubgroup parkerCocycle golayV.toAddSubgroup

/-- Canonical `Loop` instance on `ParkersLoopRestrictV`. -/
noncomputable instance instLoopParkersLoopRestrictV : Loop ParkersLoopRestrictV :=
  Loop.CentralTwist.RestrictSubgroup.instLoop
    parkerCocycle_zero_left parkerCocycle_zero_right golayV.toAddSubgroup

/-- Explicit loop isomorphism identifying `ParkersLoopRestrictV` with the direct product group
`Multiplicative (ZMod 2 × golayV)`. -/
noncomputable def parkersLoopRestrictVEquivProd :
    ParkersLoopRestrictV ≃* Multiplicative (ZMod 2 × golayV) :=
  Loop.CentralTwist.restrictEquivProd
    parkerCocycle_zero_left parkerCocycle_zero_right golayV.toAddSubgroup
    parkerCocycle_eq_zero_of_mem_golayV

/-- Explicit isomorphism identifying `ParkersLoopRestrictV` with the elementary abelian $2$-group
`Multiplicative (Fin 7 → ZMod 2)`. -/
noncomputable def parkersLoopRestrictVEquivFin7 :
    ParkersLoopRestrictV ≃* Multiplicative (Fin 7 → ZMod 2) :=
  parkersLoopRestrictVEquivProd.trans
    (AddEquiv.toMultiplicative
      { toFun := fun p ↦ Fin.cons p.1 (golayVBasis.equivFun p.2)
        invFun := fun f ↦ (f 0, golayVBasis.equivFun.symm (Fin.tail f))
        left_inv := fun ⟨s, v⟩ ↦ Prod.ext rfl (by
          dsimp only
          have h :
              Fin.tail (Fin.cons s (golayVBasis.equivFun v) : Fin 7 → ZMod 2) =
                golayVBasis.equivFun v :=
            funext fun _ ↦ rfl
          rw [h, LinearEquiv.symm_apply_apply])
        right_inv := fun f ↦ by
          simp only [LinearEquiv.apply_symm_apply, Fin.cons_self_tail]
        map_add' := fun p q ↦ by
          ext i
          refine Fin.cases rfl (fun j ↦ ?_) i
          simp [map_add] })

/-- Multiplication in `ParkersLoopRestrictV` is associative. -/
theorem parkersLoopRestrictV_mul_assoc :
    ∀ x y z : ParkersLoopRestrictV, (x * y) * z = x * (y * z) := by
  intro x y z
  apply parkersLoopRestrictVEquivProd.injective
  simp only [map_mul, mul_assoc]

/-- Canonical `Group` structure on `ParkersLoopRestrictV`. -/
@[instance_reducible]
noncomputable def parkersLoopRestrictVGroup : Group ParkersLoopRestrictV :=
  Loop.groupOfMulAssoc parkersLoopRestrictV_mul_assoc

/-- `ParkersLoopRestrictV` has exact order `128`. -/
theorem natCard_parkersLoopRestrictV : Nat.card ParkersLoopRestrictV = 128 := by
  rw [Nat.card_congr parkersLoopRestrictVEquivFin7.toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num

/-- Canonical loop embedding `ParkersLoopRestrictV →* ParkersLoop`. -/
noncomputable def parkersLoopRestrictVHom : ParkersLoopRestrictV →* ParkersLoop :=
  Loop.CentralTwist.restrictHom
    parkerCocycle_zero_left parkerCocycle_zero_right golayV.toAddSubgroup

@[simp, grind =]
theorem parkersLoopRestrictVHom_apply (x : ParkersLoopRestrictV) :
    parkersLoopRestrictVHom x = ⟨x.fst, x.snd.1⟩ := by
  rfl

/-- `parkersLoopRestrictVHom` is injective. -/
theorem parkersLoopRestrictVHom_injective : Function.Injective parkersLoopRestrictVHom :=
  Loop.CentralTwist.restrictHom_injective
    parkerCocycle_zero_left parkerCocycle_zero_right golayV.toAddSubgroup

/-- The image of `parkersLoopRestrictVHom` equals `{x : ParkersLoop | x.snd ∈ golayV}`. -/
theorem range_parkersLoopRestrictVHom :
    Set.range parkersLoopRestrictVHom = {x : ParkersLoop | x.snd ∈ golayV} :=
  Loop.CentralTwist.range_restrictHom
    parkerCocycle_zero_left parkerCocycle_zero_right golayV.toAddSubgroup

/-! ### 3. Lemma 2 Complementary Subspace Decomposition and `16129`-Entry Reduction -/

private lemma zmod2_add_eq_iff {a b c : ZMod 2} (h : a + b = c) : b = a + c := by
  decide +revert

private lemma zmod2_cocycle_solve1 {a b c d t : ZMod 2} (h : a - b + c - d = t) :
    b = a + c + d + t := by
  decide +revert

private lemma zmod2_cocycle_solve2 {a b c d t : ZMod 2} (h : a - b + c - d = t) :
    c = a + b + d + t := by
  decide +revert

/-- **Complementary subspace code cocycle decomposition formula (Lemma 2)**: for any code cocycle
`θ` on a binary linear code `C` and any elements `v₁, v₂, w₁, w₂ : C` (in particular with
`C = V ⊕ W`, `v₁, v₂ ∈ V`, `w₁, w₂ ∈ W`), `θ (v₁ + w₁) (v₂ + w₂)` is expressed purely in terms of
values of `θ` on `v₁, v₂, w₁, w₂, v₁ + v₂, w₁ + w₂` together with binary intersection weights. -/
theorem codeCocycle_decomposition {ι : Type*} [Fintype ι] {C : LinearCode (ZMod 2) ι}
    {θ : C → C → ZMod 2} (hθ : Loop.IsCodeCocycle C θ) (v₁ v₂ w₁ w₂ : C) :
    θ (v₁ + w₁) (v₂ + w₂) =
      θ v₁ v₂ + θ w₁ w₂ + θ v₁ w₁ + θ w₂ v₂ + θ (v₁ + v₂) (w₁ + w₂) +
      BinaryWord.halfInterWeight v₂.1 (w₁.1 + w₂.1) +
      BinaryWord.tripleInterParity v₁.1 v₂.1 (w₁.1 + w₂.1) +
      BinaryWord.tripleInterParity w₁.1 w₂.1 v₂.1 +
      BinaryWord.tripleInterParity v₁.1 w₁.1 (v₂.1 + w₂.1) := by
  have h1 := hθ.eq_triple v₁ w₁ (v₂ + w₂)
  rw [add_left_comm w₁ v₂ w₂, Submodule.coe_add] at h1
  have eq1 := zmod2_cocycle_solve1 h1
  have h2 := hθ.eq_triple v₁ v₂ (w₁ + w₂)
  rw [Submodule.coe_add] at h2
  have eq2 := zmod2_cocycle_solve2 h2
  have h3 := hθ.eq_triple w₁ w₂ v₂
  rw [add_comm w₂ v₂] at h3
  have eq3 := zmod2_cocycle_solve2 h3
  have eq4 : θ v₂ (w₁ + w₂) + θ (w₁ + w₂) v₂ =
      BinaryWord.halfInterWeight v₂.1 (w₁.1 + w₂.1) := by
    rw [hθ.eq_halfInter v₂ (w₁ + w₂), Submodule.coe_add]
  rw [eq1, eq2, eq3]
  calc θ w₂ v₂ + θ (w₁ + w₂) v₂ + θ w₁ w₂ + BinaryWord.tripleInterParity w₁.1 w₂.1 v₂.1 +
        (θ v₂ (w₁ + w₂) + θ (v₁ + v₂) (w₁ + w₂) + θ v₁ v₂ +
          BinaryWord.tripleInterParity v₁.1 v₂.1 (w₁.1 + w₂.1)) +
        θ v₁ w₁ + BinaryWord.tripleInterParity v₁.1 w₁.1 (v₂.1 + w₂.1)
      = θ v₁ v₂ + θ w₁ w₂ + θ v₁ w₁ + θ w₂ v₂ + θ (v₁ + v₂) (w₁ + w₂) +
        (θ v₂ (w₁ + w₂) + θ (w₁ + w₂) v₂) +
        BinaryWord.tripleInterParity v₁.1 v₂.1 (w₁.1 + w₂.1) +
        BinaryWord.tripleInterParity w₁.1 w₂.1 v₂.1 +
        BinaryWord.tripleInterParity v₁.1 w₁.1 (v₂.1 + w₂.1) := by ring
    _ = _ := by rw [eq4]

/-- **Three-quadrant decomposition formula (Section 6)**: replacing `θ w₂ v₂` by
`θ v₂ w₂ + halfInterWeight v₂.1 w₂.1` evaluates `θ` exclusively on pairs in `V × V`, `W × W`,
and `V × W` when `v₁, v₂ ∈ V` and `w₁, w₂ ∈ W`. -/
theorem codeCocycle_decomposition_upper {ι : Type*} [Fintype ι] {C : LinearCode (ZMod 2) ι}
    {θ : C → C → ZMod 2} (hθ : Loop.IsCodeCocycle C θ) (v₁ v₂ w₁ w₂ : C) :
    θ (v₁ + w₁) (v₂ + w₂) =
      θ v₁ v₂ + θ w₁ w₂ + θ v₁ w₁ + θ v₂ w₂ + θ (v₁ + v₂) (w₁ + w₂) +
      BinaryWord.halfInterWeight v₂.1 w₂.1 +
      BinaryWord.halfInterWeight v₂.1 (w₁.1 + w₂.1) +
      BinaryWord.tripleInterParity v₁.1 v₂.1 (w₁.1 + w₂.1) +
      BinaryWord.tripleInterParity w₁.1 w₂.1 v₂.1 +
      BinaryWord.tripleInterParity v₁.1 w₁.1 (v₂.1 + w₂.1) := by
  rw [codeCocycle_decomposition hθ v₁ v₂ w₁ w₂, zmod2_add_eq_iff (hθ.eq_halfInter v₂ w₂)]
  ring

/-- Cardinality of the restricted square `((V : Set E) ∪ (W : Set E)) × ((V : Set E) ∪ (W : Set E))`
for two complementary `k`-dimensional subspaces `V, W` of a finite binary linear space `E`:
`(2^k + 2^k - 1)^2 = 2^(2*(k+1)) - 2^(k+2) + 1`. -/
theorem card_union_sq_eq {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Finite E]
    {V W : Submodule (ZMod 2) E} (hcompl : IsCompl V W) {k : ℕ}
    (hV : Module.finrank (ZMod 2) V = k) (hW : Module.finrank (ZMod 2) W = k) :
    Nat.card (↥((V : Set E) ∪ (W : Set E)) × ↥((V : Set E) ∪ (W : Set E))) =
      2 ^ (2 * (k + 1)) - 2 ^ (k + 2) + 1 := by
  have := Fintype.ofFinite E
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  have hcardV : Nat.card V = 2 ^ k := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hV, Nat.card_zmod]
  have hcardW : Nat.card W = 2 ^ k := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hW, Nat.card_zmod]
  let sV : Finset E := (V : Set E).toFinset
  let sW : Finset E := (W : Set E).toFinset
  have hsV : sV.card = 2 ^ k := by
    rw [Set.toFinset_card]
    exact (Nat.card_eq_fintype_card (α := V)).symm.trans hcardV
  have hsW : sW.card = 2 ^ k := by
    rw [Set.toFinset_card]
    exact (Nat.card_eq_fintype_card (α := W)).symm.trans hcardW
  have hinter : sV ∩ sW = ({0} : Finset E) := by
    ext x
    simp only [sV, sW, Finset.mem_inter, Set.mem_toFinset, SetLike.mem_coe,
      Finset.mem_singleton]
    constructor
    · intro hx
      have hmem : x ∈ V ⊓ W := hx
      rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
    · rintro rfl
      exact ⟨V.zero_mem, W.zero_mem⟩
  have hunion : Nat.card ↥((V : Set E) ∪ (W : Set E)) = 2 ^ k + 2 ^ k - 1 := by
    have hcard_u : Nat.card ↥((V : Set E) ∪ (W : Set E)) = (sV ∪ sW).card := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, Set.toFinset_union]
    have hadd := Finset.card_union_add_card_inter sV sW
    rw [hinter, Finset.card_singleton, hsV, hsW, ← hcard_u] at hadd
    omega
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 Nat.zero_lt_two
  have hexp1 : 2 ^ (2 * (k + 1)) = 2 ^ k * 2 ^ k * 4 := by
    rw [show 2 * (k + 1) = k + k + 2 by omega, pow_add, pow_add]
    ring
  have hexp2 : 2 ^ (k + 2) = 4 * 2 ^ k := by
    rw [pow_add]
    ring
  rw [Nat.card_prod, hunion, hexp1, hexp2]
  zify [show 1 ≤ 2 ^ k + 2 ^ k by omega, show 4 * 2 ^ k ≤ 2 ^ k * 2 ^ k * 4 by nlinarith]
  ring

/-- **Simplified 8-term reconstruction identity for `parkerCocycle`**: since `parkerCocycle`
vanishes identically on `golayV × golayV`, the complementary subspace formula (Lemma 2) on
`golayCode = golayV ⊕ golayW` reduces from nine terms to eight terms (four cocycle evaluations on
`(golayV ∪ golayW)²` plus four weight/intersection parity terms). -/
theorem parkerCocycle_decomposition {v₁ v₂ : golayCode} (hv₁ : v₁ ∈ golayV) (hv₂ : v₂ ∈ golayV)
    (w₁ w₂ : golayCode) :
    parkerCocycle (v₁ + w₁) (v₂ + w₂) =
      parkerCocycle w₁ w₂ + parkerCocycle v₁ w₁ + parkerCocycle w₂ v₂ +
      parkerCocycle (v₁ + v₂) (w₁ + w₂) +
      BinaryWord.halfInterWeight v₂.1 (w₁.1 + w₂.1) +
      BinaryWord.tripleInterParity v₁.1 v₂.1 (w₁.1 + w₂.1) +
      BinaryWord.tripleInterParity w₁.1 w₂.1 v₂.1 +
      BinaryWord.tripleInterParity v₁.1 w₁.1 (v₂.1 + w₂.1) := by
  rw [codeCocycle_decomposition isCodeCocycle_parkerCocycle v₁ v₂ w₁ w₂,
    parkerCocycle_eq_zero_of_mem_golayV v₁ hv₁ v₂ hv₂, zero_add]

/-- **Upper-quadrant 9-term reconstruction identity for `parkerCocycle`**: eliminating
`parkerCocycle w₂ v₂` via Eq. (4) evaluates `parkerCocycle` exclusively on
`golayW × golayW` and `golayV × golayW`. -/
theorem parkerCocycle_decomposition_upper {v₁ v₂ : golayCode} (hv₁ : v₁ ∈ golayV)
    (hv₂ : v₂ ∈ golayV) (w₁ w₂ : golayCode) :
    parkerCocycle (v₁ + w₁) (v₂ + w₂) =
      parkerCocycle w₁ w₂ + parkerCocycle v₁ w₁ + parkerCocycle v₂ w₂ +
      parkerCocycle (v₁ + v₂) (w₁ + w₂) +
      BinaryWord.halfInterWeight v₂.1 w₂.1 +
      BinaryWord.halfInterWeight v₂.1 (w₁.1 + w₂.1) +
      BinaryWord.tripleInterParity v₁.1 v₂.1 (w₁.1 + w₂.1) +
      BinaryWord.tripleInterParity w₁.1 w₂.1 v₂.1 +
      BinaryWord.tripleInterParity v₁.1 w₁.1 (v₂.1 + w₂.1) := by
  rw [codeCocycle_decomposition_upper isCodeCocycle_parkerCocycle v₁ v₂ w₁ w₂,
    parkerCocycle_eq_zero_of_mem_golayV v₁ hv₁ v₂ hv₂, zero_add]

/-- Off-diagonal quadrant reconstruction between `V × W` and `W × V`:
`parkerCocycle v w = parkerCocycle w v + BinaryWord.halfInterWeight v.1 w.1`. -/
theorem parkerCocycle_offDiag_swap (v w : golayCode) :
    parkerCocycle v w = parkerCocycle w v + BinaryWord.halfInterWeight v.1 w.1 :=
  zmod2_add_eq_iff (by rw [add_comm]; exact isCodeCocycle_parkerCocycle.eq_halfInter v w)

/-- Exact cardinality of the reduced cocycle domain `(golayV ∪ golayW)²`:
`(64 + 64 - 1)^2 = 2^14 - 2^8 + 1 = 16129`. -/
theorem natCard_parker_union_sq :
    Nat.card
      (↥((golayV : Set golayCode) ∪ (golayW : Set golayCode)) ×
        ↥((golayV : Set golayCode) ∪ (golayW : Set golayCode))) = 16129 := by
  rw [card_union_sq_eq isCompl_golayV_golayW finrank_golayV finrank_golayW]
  norm_num

end Papers.arxiv_1903_02748

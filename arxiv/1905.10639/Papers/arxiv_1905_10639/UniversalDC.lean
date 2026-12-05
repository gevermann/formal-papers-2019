module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Karaçuha, "Covariant Differential
   Calculus Over Monoidal Hom-Hopf Algebras", arXiv:1905.10639v1,
   https://arxiv.org/abs/1905.10639. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.MonoidalHomHopf.BalancedTensor
public import Papers.arxiv_1905_10639.LeftCovariantFODC
public import TauCeti.Algebra.DirectSum.Internal
import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.LinearAlgebra.Submodule.Independent

/-!
# Universal Differential Calculus of a Monoidal Hom-Algebra

First part of Section 3 ("Universal Differential Calculus of a Monoidal Hom-Algebra") of Serkan
Karaçuha, *Covariant Differential Calculus Over Monoidal Hom-Hopf Algebras* (`arXiv:1905.10639v1`),
over any commutative ring `R`.

## Source correspondence

- `main.tex` (`arXiv:1905.10639v1`), Section 3 (lines 161–213):
  - Definition 3.1 (lines 163–167): `GradedMonoidalHomAlgebra`, `directSumMonoidalHomAlgebra`,
    `gradedMonoidalHomAlgebra_directSum`.
  - Definition 3.2 & quotient Hom-DC (lines 169–181): `diffChain`, `monomialDC`, `HomDC`,
    `HomDC.IsDifferentialHomIdeal` (explicitly recording graded homogeneity `I ≤ ⨆ n, I ⊓ 𝒢 n`
    required for the internal direct-sum grading on `Γ ⧸ I` claimed at line 180), `quotientGrade`,
    `HomDC.quotient`.
  - Universal FODC & `A ⊗ Ā` (lines 182–213): `TensorSquareBimodule`, `univDiff₀`,
    `univDiff₀_hmul`, `isHomMap_univDiff₀`, `span_hsmulLeft_univDiff₀_eq_ker`, `UniversalFODC`,
    `AugQuot`, `omegaOneEquiv`.
  - Higher-degree forms `Ω^n(A)`, graded Hom-multiplication, graded Leibniz rule, `UniversalDC`,
    and universality of `Ω(A)` (lines 214–372) continue in
    `Papers.arxiv_1905_10639.UniversalDCForms` and
    `Papers.arxiv_1905_10639.UniversalDCEnvelope`.

## Formalization notes

Graded homogeneity `I ≤ ⨆ n, I ⊓ 𝒢 n` is explicitly included in `HomDC.IsDifferentialHomIdeal`
(Definition 3.2, `main.tex:178`) because it is required for the internal direct-sum grading on
`Γ ⧸ I` at `main.tex:180` (and holds automatically for `ker (universalDCMorphism D)`).
-/

public section

namespace Papers.arxiv_1905_10639

open MonoidalHom
open scoped TensorProduct DirectSum

/-! ### 1. Graded monoidal Hom-algebras -/

/-- A graded monoidal Hom-algebra over `R` is a monoidal Hom-algebra `(A, α)` with an internal
`ℕ`-direct-sum decomposition `A = ⨁_{n ≥ 0} 𝒜 n` into Hom-submodules such that `1_A ∈ 𝒜 0` and
`hmul R (𝒜 n) (𝒜 m) ⊆ 𝒜 (n + m)`. -/
class GradedMonoidalHomAlgebra (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A]
    [MonoidalHomAlgebra R A] (𝒜 : ℕ → Submodule R A) : Prop where
  /-- Each homogeneous component `𝒜 n` is invariant under `twist` and `twistInv`. -/
  isHomSubmodule : ∀ n : ℕ, IsHomSubmodule R (𝒜 n)
  /-- The homogeneous components form an internal direct sum `A = ⨁_{n ≥ 0} 𝒜 n`. -/
  isInternal : DirectSum.IsInternal 𝒜
  /-- The Hom-unit `one` has degree `0`. -/
  one_mem : one (R := R) (A := A) ∈ 𝒜 0
  /-- Hom-multiplication is additive in degree. -/
  hmul_mem : ∀ {n m : ℕ} {a b : A}, a ∈ 𝒜 n → b ∈ 𝒜 m → hmul R a b ∈ 𝒜 (n + m)

section GradedAPI
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]

@[simp] theorem gradedMonoidalHomAlgebra_iff (𝒜 : ℕ → Submodule R A) :
    GradedMonoidalHomAlgebra R A 𝒜 ↔ (∀ n : ℕ, IsHomSubmodule R (𝒜 n)) ∧ DirectSum.IsInternal 𝒜 ∧
      one (R := R) (A := A) ∈ 𝒜 0 ∧
      ∀ {n m : ℕ} {a b : A}, a ∈ 𝒜 n → b ∈ 𝒜 m → hmul R a b ∈ 𝒜 (n + m) :=
  ⟨fun h ↦ ⟨h.isHomSubmodule, h.isInternal, h.one_mem, h.hmul_mem⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Homogeneous components of a `GradedMonoidalHomAlgebra` are closed under `twist`. -/
theorem GradedMonoidalHomAlgebra.twist_mem {𝒜 : ℕ → Submodule R A}
    [h𝒜 : GradedMonoidalHomAlgebra R A 𝒜] {n : ℕ} {a : A} (ha : a ∈ 𝒜 n) :
    twist (R := R) a ∈ 𝒜 n := let _ := h𝒜.isHomSubmodule n; MonoidalHom.twist_mem ha

/-- Homogeneous components of a `GradedMonoidalHomAlgebra` are closed under `twistInv`. -/
theorem GradedMonoidalHomAlgebra.twistInv_mem {𝒜 : ℕ → Submodule R A}
    [h𝒜 : GradedMonoidalHomAlgebra R A 𝒜] {n : ℕ} {a : A} (ha : a ∈ 𝒜 n) :
    twistInv (R := R) a ∈ 𝒜 n := let _ := h𝒜.isHomSubmodule n; MonoidalHom.twistInv_mem ha

/-- In any monoidal Hom-algebra, a Hom-submodule `I` is a two-sided Hom-ideal iff `(A I) A ⊆ I`. -/
theorem isTwoSidedHomIdeal_iff_ternary (I : Submodule R A) :
    IsTwoSidedHomIdeal R I ↔
      IsHomSubmodule R I ∧ ∀ (x y : A), ∀ a ∈ I, hmul R (hmul R x a) y ∈ I := by
  rw [isTwoSidedHomIdeal_iff]
  refine ⟨fun ⟨hs, hr, hl⟩ ↦ ⟨hs, fun x y a ha ↦ hr _ (hl x a ha) y⟩,
    fun ⟨hs, ht⟩ ↦ ⟨hs, fun a ha b ↦ ?_, fun a b hb ↦ ?_⟩⟩ <;> let _ := hs
  · simpa [one_hmul] using twist_mem (ht (one R) (twistInv (R := R) b)
      (twistInv (R := R) (twistInv (R := R) a)) (twistInv_mem (twistInv_mem ha)))
  · simpa [hmul_twistInv, hmul_one] using
      ht (twistInv (R := R) a) (one R) (twistInv (R := R) b) (twistInv_mem hb)
end GradedAPI

section DirectSumGraded
variable {R : Type*} [CommRing R] (Ω : ℕ → Type*) [∀ n, AddCommGroup (Ω n)]
  [∀ n, Module R (Ω n)] [∀ n, HomModule R (Ω n)]

/-- Componentwise `HomModule` structure on `⨁ n : ℕ, Ω n`. -/
@[expose, instance_reducible] def directSumHomModule : HomModule R (⨁ n : ℕ, Ω n) where
  twist := DirectSum.congrLinearEquiv fun n ↦ twist (R := R) (M := Ω n)

@[simp] theorem directSumHomModule_twist_lof (n : ℕ) (x : Ω n) :
    let _ := directSumHomModule (R := R) Ω
    twist (R := R) (DirectSum.lof R ℕ Ω n x) = DirectSum.lof R ℕ Ω n (twist (R := R) x) :=
  DirectSum.lmap_lof (R := R) (f := fun k ↦ (twist (R := R) (M := Ω k)).toLinearMap) n x

@[simp] theorem directSumHomModule_twistInv_lof (n : ℕ) (x : Ω n) :
    let _ := directSumHomModule (R := R) Ω
    twistInv (R := R) (DirectSum.lof R ℕ Ω n x) = DirectSum.lof R ℕ Ω n (twistInv (R := R) x) :=
  DirectSum.lmap_lof (R := R) (f := fun k ↦ (twistInv (R := R) (M := Ω k)).toLinearMap) n x

private def directSumBilin (mulDeg : ∀ n m : ℕ, Ω n →ₗ[R] Ω m →ₗ[R] Ω (n + m)) :
    (⨁ n : ℕ, Ω n) →ₗ[R] (⨁ m : ℕ, Ω m) →ₗ[R] ⨁ k : ℕ, Ω k :=
  DirectSum.toModule R ℕ _ fun n ↦ LinearMap.flip <| DirectSum.toModule R ℕ _ fun m ↦
    LinearMap.flip <| LinearMap.mk₂ R (fun x y ↦ DirectSum.lof R ℕ Ω (n + m) (mulDeg n m x y))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

omit [∀ n, HomModule R (Ω n)] in
private lemma directSumBilin_lof (mulDeg : ∀ n m : ℕ, Ω n →ₗ[R] Ω m →ₗ[R] Ω (n + m))
    (n m : ℕ) (x : Ω n) (y : Ω m) : directSumBilin Ω mulDeg (DirectSum.lof R ℕ Ω n x)
      (DirectSum.lof R ℕ Ω m y) = DirectSum.lof R ℕ Ω (n + m) (mulDeg n m x y) := by
  simp [directSumBilin]

section DirectSumAlgebraOps
variable (one₀ : Ω 0) (mulDeg : ∀ n m : ℕ, Ω n →ₗ[R] Ω m →ₗ[R] Ω (n + m))
  (htwist_one : twist (R := R) one₀ = one₀)
  (hmul_twist : ∀ (n m : ℕ) (x : Ω n) (y : Ω m),
    mulDeg n m (twist (R := R) x) (twist (R := R) y) = twist (R := R) (mulDeg n m x y))
  (hhom_assoc : ∀ (n m k : ℕ) (x : Ω n) (y : Ω m) (z : Ω k),
    DirectSum.lof R ℕ Ω (n + (m + k)) (mulDeg n (m + k) (twist (R := R) x) (mulDeg m k y z)) =
      DirectSum.lof R ℕ Ω (n + m + k) (mulDeg (n + m) k (mulDeg n m x y) (twist (R := R) z)))
  (hone_mul : ∀ (n : ℕ) (x : Ω n),
    DirectSum.lof R ℕ Ω (0 + n) (mulDeg 0 n one₀ x) = DirectSum.lof R ℕ Ω n (twist (R := R) x))
  (hmul_one : ∀ (n : ℕ) (x : Ω n), mulDeg n 0 x one₀ = twist (R := R) x)

/-- Construct a `MonoidalHomAlgebra` on `⨁ n : ℕ, Ω n` from graded bilinear multiplications
`mulDeg n m : Ω n →ₗ[R] Ω m →ₗ[R] Ω (n + m)` and degree-`0` unit `one₀ : Ω 0`. -/
@[instance_reducible] def directSumMonoidalHomAlgebra : MonoidalHomAlgebra R (⨁ n : ℕ, Ω n) :=
  let _ : HomModule R (⨁ n : ℕ, Ω n) := directSumHomModule (R := R) Ω
  { toHomModule := directSumHomModule (R := R) Ω
    mul := TensorProduct.lift (directSumBilin Ω mulDeg)
    one := DirectSum.lof R ℕ Ω 0 one₀
    mul_twist := fun x y ↦ DirectSum.induction_on x (by simp)
      (fun _ _ ↦ DirectSum.induction_on y (by simp)
        (fun _ _ ↦ by simp [← DirectSum.lof_eq_of R, directSumBilin_lof, hmul_twist])
        fun _ _ h₁ h₂ ↦ by simp only [map_add, TensorProduct.tmul_add, h₁, h₂])
      fun _ _ h₁ h₂ ↦ by simp only [map_add, TensorProduct.add_tmul, h₁, h₂]
    twist_one := by rw [directSumHomModule_twist_lof, htwist_one]
    hom_assoc := fun x y z ↦ DirectSum.induction_on x (by simp)
      (fun _ _ ↦ DirectSum.induction_on y (by simp)
        (fun _ _ ↦ DirectSum.induction_on z (by simp)
          (fun _ _ ↦ by simp [← DirectSum.lof_eq_of R, directSumBilin_lof, hhom_assoc])
          fun _ _ h₁ h₂ ↦ by simp only [map_add, TensorProduct.tmul_add, h₁, h₂])
        fun _ _ h₁ h₂ ↦ by
          simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, h₁, h₂])
      fun _ _ h₁ h₂ ↦ by simp only [map_add, TensorProduct.add_tmul, h₁, h₂]
    one_mul := fun x ↦ DirectSum.induction_on x (by simp)
      (fun _ _ ↦ by simp [← DirectSum.lof_eq_of R, directSumBilin_lof, hone_mul])
      fun _ _ h₁ h₂ ↦ by simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
    mul_one := fun x ↦ DirectSum.induction_on x (by simp)
      (fun _ _ ↦ by simp [← DirectSum.lof_eq_of R, directSumBilin_lof, hmul_one])
      fun _ _ h₁ h₂ ↦ by simp only [TensorProduct.add_tmul, map_add, h₁, h₂] }

@[simp] theorem directSumMonoidalHomAlgebra_one :
    let _ := directSumMonoidalHomAlgebra Ω one₀ mulDeg htwist_one hmul_twist
      hhom_assoc hone_mul hmul_one
    one (R := R) (A := ⨁ n : ℕ, Ω n) = DirectSum.lof R ℕ Ω 0 one₀ := by rfl

theorem directSumMonoidalHomAlgebra_twist_lof (n : ℕ) (x : Ω n) :
    let _ := directSumMonoidalHomAlgebra Ω one₀ mulDeg htwist_one hmul_twist
      hhom_assoc hone_mul hmul_one
    twist (R := R) (DirectSum.lof R ℕ Ω n x) = DirectSum.lof R ℕ Ω n (twist (R := R) x) :=
  directSumHomModule_twist_lof Ω n x

theorem directSumMonoidalHomAlgebra_twistInv_lof (n : ℕ) (x : Ω n) :
    let _ := directSumMonoidalHomAlgebra Ω one₀ mulDeg htwist_one hmul_twist
      hhom_assoc hone_mul hmul_one
    twistInv (R := R) (DirectSum.lof R ℕ Ω n x) = DirectSum.lof R ℕ Ω n (twistInv (R := R) x) :=
  directSumHomModule_twistInv_lof Ω n x

@[simp] theorem directSumMonoidalHomAlgebra_hmul_lof (n m : ℕ) (x : Ω n) (y : Ω m) :
    let _ := directSumMonoidalHomAlgebra Ω one₀ mulDeg htwist_one hmul_twist
      hhom_assoc hone_mul hmul_one
    hmul R (DirectSum.lof R ℕ Ω n x) (DirectSum.lof R ℕ Ω m y) =
      DirectSum.lof R ℕ Ω (n + m) (mulDeg n m x y) := directSumBilin_lof Ω mulDeg n m x y

/-- The external direct sum `⨁ n : ℕ, Ω n` equipped with `directSumMonoidalHomAlgebra` is a
`GradedMonoidalHomAlgebra` with respect to `DirectSum.summand R Ω`. -/
theorem gradedMonoidalHomAlgebra_directSum :
    let _ : MonoidalHomAlgebra R (⨁ n : ℕ, Ω n) :=
      directSumMonoidalHomAlgebra Ω one₀ mulDeg htwist_one hmul_twist hhom_assoc hone_mul hmul_one
    GradedMonoidalHomAlgebra R (⨁ n : ℕ, Ω n) (DirectSum.summand R Ω) := by
  let _ := directSumMonoidalHomAlgebra Ω one₀ mulDeg htwist_one hmul_twist
    hhom_assoc hone_mul hmul_one
  refine ⟨fun n ↦ ⟨fun _ hx ↦ ?_, fun _ hx ↦ ?_⟩, DirectSum.isInternal_summand (R := R),
    DirectSum.lof_mem_summand (R := R) 0 one₀, fun {n m a b} ha hb ↦ ?_⟩
  · rcases (DirectSum.mem_summand (R := R)).mp hx with ⟨x, rfl⟩
    simpa [← DirectSum.lof_eq_of R] using DirectSum.lof_mem_summand (R := R) n (twist (R := R) x)
  · rcases (DirectSum.mem_summand (R := R)).mp hx with ⟨x, rfl⟩
    simpa [← DirectSum.lof_eq_of R] using DirectSum.lof_mem_summand (R := R) n (twistInv (R := R) x)
  · rcases (DirectSum.mem_summand (R := R)).mp ha with ⟨xa, rfl⟩
    rcases (DirectSum.mem_summand (R := R)).mp hb with ⟨xb, rfl⟩
    simpa [← DirectSum.lof_eq_of R] using
      DirectSum.lof_mem_summand (R := R) (n + m) (mulDeg n m xa xb)
end DirectSumAlgebraOps
end DirectSumGraded

/-! ### 2. Differential calculi (`HomDC`), differential Hom-ideals, and quotients -/

/-- Right-associated chain of differentials `db₀(db₁(⋯(db_{k-1}db_k)⋯))` of `k + 1` elements of
`A` inside `Γ`. -/
@[expose] def diffChain {R A Γ : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup Γ] [Module R Γ] [MonoidalHomAlgebra R Γ]
    (ι₀ : A →ₗ[R] Γ) (d : Γ →ₗ[R] Γ) : ∀ (k : ℕ), (Fin (k + 1) → A) → Γ
  | 0, b => d (ι₀ (b 0))
  | k + 1, b => hmul R (d (ι₀ (b 0))) (diffChain ι₀ d k (Fin.tail b))

/-- Right-associated differential monomial `a₀(da₁(⋯(da_{n-1}da_n)⋯))` of degree `n` inside `Γ`. -/
@[expose] def monomialDC {R A Γ : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup Γ] [Module R Γ] [MonoidalHomAlgebra R Γ]
    (ι₀ : A →ₗ[R] Γ) (d : Γ →ₗ[R] Γ) : ∀ (n : ℕ), (Fin (n + 1) → A) → Γ
  | 0, a => ι₀ (a 0)
  | k + 1, a => hmul R (ι₀ (a 0)) (diffChain ι₀ d k (Fin.tail a))

section MonomialBasic
variable {R A Γ : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup Γ] [Module R Γ] [MonoidalHomAlgebra R Γ] (ι₀ : A →ₗ[R] Γ) (d : Γ →ₗ[R] Γ)

@[simp] theorem diffChain_zero (b : Fin 1 → A) : diffChain ι₀ d 0 b = d (ι₀ (b 0)) := rfl
@[simp] theorem diffChain_succ (k : ℕ) (b : Fin (k + 2) → A) :
    diffChain ι₀ d (k + 1) b = hmul R (d (ι₀ (b 0))) (diffChain ι₀ d k (Fin.tail b)) := rfl
@[simp] theorem monomialDC_zero (a : Fin 1 → A) : monomialDC ι₀ d 0 a = ι₀ (a 0) := rfl
@[simp] theorem monomialDC_succ (k : ℕ) (a : Fin (k + 2) → A) :
    monomialDC ι₀ d (k + 1) a = hmul R (ι₀ (a 0)) (diffChain ι₀ d k (Fin.tail a)) := rfl

theorem twist_diffChain [HomModule R A] (hι : IsHomMap ι₀) (hd : IsHomMap d) :
    ∀ (k : ℕ) (b : Fin (k + 1) → A),
      twist (R := R) (diffChain ι₀ d k b) = diffChain ι₀ d k (twist (R := R) ∘ b)
  | 0, b => by simp [← hd.map_twist, ← hι.map_twist]
  | k + 1, b => by simp only [diffChain_succ, Function.comp_apply, ← hmul_twist, ← hd.map_twist,
      ← hι.map_twist, twist_diffChain hι hd k (Fin.tail b)]; rfl

theorem twistInv_diffChain [HomModule R A] (hι : IsHomMap ι₀) (hd : IsHomMap d) :
    ∀ (k : ℕ) (b : Fin (k + 1) → A),
      twistInv (R := R) (diffChain ι₀ d k b) = diffChain ι₀ d k (twistInv (R := R) ∘ b)
  | 0, b => by simp [← hd.map_twistInv, ← hι.map_twistInv]
  | k + 1, b => by simp only [diffChain_succ, Function.comp_apply, ← hmul_twistInv,
      ← hd.map_twistInv, ← hι.map_twistInv, twistInv_diffChain hι hd k (Fin.tail b)]; rfl

theorem twist_monomialDC [HomModule R A] (hι : IsHomMap ι₀) (hd : IsHomMap d) :
    ∀ (n : ℕ) (a : Fin (n + 1) → A),
      twist (R := R) (monomialDC ι₀ d n a) = monomialDC ι₀ d n (twist (R := R) ∘ a)
  | 0, a => by simp [← hι.map_twist]
  | k + 1, a => by simp only [monomialDC_succ, Function.comp_apply, ← hmul_twist, ← hι.map_twist,
      twist_diffChain ι₀ d hι hd k (Fin.tail a)]; rfl

theorem twistInv_monomialDC [HomModule R A] (hι : IsHomMap ι₀) (hd : IsHomMap d) :
    ∀ (n : ℕ) (a : Fin (n + 1) → A),
      twistInv (R := R) (monomialDC ι₀ d n a) = monomialDC ι₀ d n (twistInv (R := R) ∘ a)
  | 0, a => by simp [← hι.map_twistInv]
  | k + 1, a => by simp only [monomialDC_succ, Function.comp_apply, ← hmul_twistInv,
      ← hι.map_twistInv, twistInv_diffChain ι₀ d hι hd k (Fin.tail a)]; rfl
end MonomialBasic

/-- A differential calculus (`HomDC`) over a monoidal Hom-algebra `(A, α)` is a graded monoidal
Hom-algebra `(Γ = ⨁_{n ≥ 0} 𝒢 n, γ)` equipped with a Hom-algebra isomorphism `ι₀ : A → 𝒢 0` and a
degree-`1` Hom-linear differential `extDiff : Γ →ₗ[R] Γ` satisfying `d² = 0`, the graded Leibniz
rule, and linear spanning of each `𝒢 n` by right-associated monomials `monomialDC ι₀ extDiff n`. -/
structure HomDC (R A Γ : Type*) [CommRing R] [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
    [AddCommGroup Γ] [Module R Γ] [MonoidalHomAlgebra R Γ] (𝒢 : ℕ → Submodule R Γ) where
  /-- Underlying `ℕ`-graded monoidal Hom-algebra structure on `Γ`. -/
  graded : GradedMonoidalHomAlgebra R Γ 𝒢
  /-- Degree-`0` Hom-algebra embedding `A →ₗ[R] Γ` identifying `A` with `𝒢 0`. -/
  ι₀ : A →ₗ[R] Γ
  /-- Image of `ι₀` equals the degree-`0` component `𝒢 0`. -/
  range_ι₀ : LinearMap.range ι₀ = 𝒢 0
  /-- Injectivity of `ι₀ : A →ₗ[R] Γ`. -/
  ι₀_injective : Function.Injective ι₀
  /-- `ι₀` commutes with the structural twists (`γ|_{Γ^0} = α`). -/
  isHomMap_ι₀ : IsHomMap ι₀
  /-- `ι₀` preserves the Hom-unit. -/
  ι₀_one : ι₀ (one (R := R) (A := A)) = one (R := R) (A := Γ)
  /-- `ι₀` preserves Hom-multiplication. -/
  ι₀_hmul : ∀ a b : A, ι₀ (hmul R a b) = hmul R (ι₀ a) (ι₀ b)
  /-- Exterior differential `d : Γ →ₗ[R] Γ`. -/
  extDiff : Γ →ₗ[R] Γ
  /-- Compatibility of `extDiff` with `twist`: `d ∘ γ^n = γ^{n+1} ∘ d`. -/
  isHomMap_extDiff : IsHomMap extDiff
  /-- `extDiff` has degree `1`: `d(𝒢 n) ⊆ 𝒢 (n + 1)`. -/
  extDiff_mem : ∀ {n : ℕ} {ω : Γ}, ω ∈ 𝒢 n → extDiff ω ∈ 𝒢 (n + 1)
  /-- Nilpotency `d² = 0`. -/
  extDiff_extDiff : extDiff.comp extDiff = 0
  /-- Graded Leibniz rule `d(ω ω') = d(ω) ω' + (-1)^n ω d(ω')` for `ω ∈ 𝒢 n`. -/
  extDiff_hmul : ∀ {n : ℕ} {ω : Γ}, ω ∈ 𝒢 n → ∀ ω' : Γ,
    extDiff (hmul R ω ω') = hmul R (extDiff ω) ω' + (-1 : R) ^ n • hmul R ω (extDiff ω')
  /-- Each `𝒢 n` is linearly spanned over `R` by `monomialDC ι₀ extDiff n`. -/
  span_eq : ∀ n : ℕ, 𝒢 n = Submodule.span R (Set.range (monomialDC ι₀ extDiff n))

/-- Tuple of degree `k + 2` representing the `i`-th contraction (`0 ≤ i ≤ k`) in the right
`A`-action expansion of `(a₀(da₁(⋯da_{k+2})))b`. -/
@[expose] def rightActMidTuple (R : Type*) {A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [MonoidalHomAlgebra R A] : ∀ (k : ℕ), Fin (k + 1) → (Fin (k + 3) → A) → A → (Fin (k + 3) → A)
  | k, i, a, b => if _ : i.val = 0 then
      Fin.cons (hmul R (a 0) (twist (R := R) (a 1))) (Fin.snoc (α := fun _ ↦ A)
        (fun j : Fin (k + 1) ↦ if j.val < k then (twist (R := R))^[2] (a ⟨j.val + 2, by omega⟩)
          else twist (R := R) (a ⟨k + 2, by omega⟩)) ((twistInv (R := R))^[k + 1] b))
    else match k with
      | 0 => absurd (Fin.val_lt_of_le i (le_refl _)) (by omega)
      | k' + 1 => Fin.cons (twist (R := R) (a 0))
          (rightActMidTuple R k' ⟨i.val - 1, by omega⟩ (Fin.tail a) (twistInv (R := R) b))

section HomDCAPI
variable {R A Γ : Type*} [CommRing R] [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup Γ] [Module R Γ] [MonoidalHomAlgebra R Γ] {𝒢 : ℕ → Submodule R Γ}
  (D : HomDC R A Γ 𝒢)

theorem HomDC.ι₀_mem_zero (a : A) : D.ι₀ a ∈ 𝒢 0 := by rw [← D.range_ι₀]; exact ⟨a, rfl⟩
/-- Canonical `R`-linear isomorphism `A ≃ₗ[R] 𝒢 0` induced by `D.ι₀`. -/
@[expose] noncomputable def HomDC.gradeZeroEquiv : A ≃ₗ[R] 𝒢 0 :=
  (LinearEquiv.ofInjective D.ι₀ D.ι₀_injective).trans (LinearEquiv.ofEq _ _ D.range_ι₀)
@[simp] theorem HomDC.coe_gradeZeroEquiv_apply (a : A) : (D.gradeZeroEquiv a : Γ) = D.ι₀ a := rfl
@[simp] theorem HomDC.extDiff_apply_extDiff (ω : Γ) : D.extDiff (D.extDiff ω) = 0 :=
  DFunLike.congr_fun D.extDiff_extDiff ω
@[simp] theorem HomDC.ι₀_twist (a : A) : D.ι₀ (twist (R := R) a) = twist (R := R) (D.ι₀ a) :=
  D.isHomMap_ι₀.map_twist a
@[simp] theorem HomDC.ι₀_twistInv (a : A) :
    D.ι₀ (twistInv (R := R) a) = twistInv (R := R) (D.ι₀ a) := D.isHomMap_ι₀.map_twistInv a
@[simp] theorem HomDC.extDiff_twist (ω : Γ) :
    D.extDiff (twist (R := R) ω) = twist (R := R) (D.extDiff ω) := D.isHomMap_extDiff.map_twist ω
@[simp] theorem HomDC.extDiff_twistInv (ω : Γ) :
    D.extDiff (twistInv (R := R) ω) = twistInv (R := R) (D.extDiff ω) :=
  D.isHomMap_extDiff.map_twistInv ω
@[simp] theorem HomDC.extDiff_one : D.extDiff (one (R := R) (A := Γ)) = 0 := by
  let _ := D.graded
  have h := D.extDiff_hmul GradedMonoidalHomAlgebra.one_mem (one (R := R) (A := Γ))
  rw [pow_zero, one_hmul, twist_one, hmul_one, one_smul, one_hmul, ← D.extDiff_twist,
    twist_one] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)
@[simp] theorem HomDC.extDiff_ι₀_one : D.extDiff (D.ι₀ (one (R := R) (A := A))) = 0 := by
  rw [D.ι₀_one, D.extDiff_one]

/-- Every differential chain of length `k + 1` belongs to `𝒢 (k + 1)`. -/
theorem HomDC.diffChain_mem :
    ∀ (k : ℕ) (b : Fin (k + 1) → A), diffChain D.ι₀ D.extDiff k b ∈ 𝒢 (k + 1)
  | 0, b => D.extDiff_mem (D.ι₀_mem_zero (b 0))
  | k + 1, b => by
    let _ := D.graded
    simpa [Nat.add_comm 1 (k + 1)] using GradedMonoidalHomAlgebra.hmul_mem
      (D.extDiff_mem (D.ι₀_mem_zero (b 0))) (diffChain_mem k (Fin.tail b))

/-- Every right-associated monomial of degree `n` belongs to `𝒢 n`. -/
theorem HomDC.monomialDC_mem : ∀ (n : ℕ) (a : Fin (n + 1) → A), monomialDC D.ι₀ D.extDiff n a ∈ 𝒢 n
  | 0, a => D.ι₀_mem_zero (a 0)
  | k + 1, a => by
    let _ := D.graded
    simpa [Nat.zero_add] using
      GradedMonoidalHomAlgebra.hmul_mem (D.ι₀_mem_zero (a 0)) (D.diffChain_mem k (Fin.tail a))

/-- Derivative of a right-associated monomial (`main.tex:356`):
`d(a₀(da₁(⋯(da_{n-1}da_n)⋯))) = da₀(da₁(⋯(da_{n-1}da_n)⋯))`. -/
theorem HomDC.extDiff_monomialDC : ∀ (n : ℕ) (a : Fin (n + 1) → A),
    D.extDiff (monomialDC D.ι₀ D.extDiff n a) = diffChain D.ι₀ D.extDiff n a
  | 0, _ => rfl
  | k + 1, a => by
    have ih := extDiff_monomialDC k (Fin.tail a)
    rw [monomialDC_succ, D.extDiff_hmul (D.ι₀_mem_zero (a 0)), ← ih, D.extDiff_apply_extDiff,
      hmul_zero, smul_zero, add_zero, ih, diffChain_succ]

@[simp] theorem HomDC.extDiff_diffChain (k : ℕ) (b : Fin (k + 1) → A) :
    D.extDiff (diffChain D.ι₀ D.extDiff k b) = 0 := by
  rw [← D.extDiff_monomialDC, D.extDiff_apply_extDiff]

/-- Left `A`-multiplication on a positive-degree monomial in a `HomDC`. -/
theorem HomDC.ι₀_hmul_monomialDC_succ (b : A) (k : ℕ) (a : Fin (k + 2) → A) :
    hmul R (D.ι₀ b) (monomialDC D.ι₀ D.extDiff (k + 1) a) = monomialDC D.ι₀ D.extDiff (k + 1)
      (Fin.cons (hmul R (twistInv (R := R) b) (a 0)) (twist (R := R) ∘ Fin.tail a)) := by
  rw [monomialDC_succ, hom_assoc_right, ← D.ι₀_twistInv, ← D.ι₀_hmul,
    twist_diffChain D.ι₀ D.extDiff D.isHomMap_ι₀ D.isHomMap_extDiff]; rfl

/-- Hom-multiplication of two right-associated monomials in a `HomDC` (`main.tex:273-277`). -/
theorem HomDC.monomialDC_hmul_monomialDC_succ (n k : ℕ) (a : Fin (n + 1) → A)
    (b : Fin (k + 2) → A) :
    hmul R (monomialDC D.ι₀ D.extDiff n a) (monomialDC D.ι₀ D.extDiff (k + 1) b) =
      hmul R (hmul R (monomialDC D.ι₀ D.extDiff n (twistInv (R := R) ∘ a)) (D.ι₀ (b 0)))
        (diffChain D.ι₀ D.extDiff k (twist (R := R) ∘ Fin.tail b)) := by
  rw [monomialDC_succ, hom_assoc_right,
    twistInv_monomialDC D.ι₀ D.extDiff D.isHomMap_ι₀ D.isHomMap_extDiff,
    twist_diffChain D.ι₀ D.extDiff D.isHomMap_ι₀ D.isHomMap_extDiff]

/-- Right `A`-action on a `1`-form monomial (`main.tex:250`). -/
theorem HomDC.monomialDC_one_hmul_right (a : Fin 2 → A) (b : A) :
    hmul R (monomialDC D.ι₀ D.extDiff 1 a) (D.ι₀ b) =
      monomialDC D.ι₀ D.extDiff 1 ![twist (R := R) (a 0), hmul R (a 1) (twistInv (R := R) b)] -
        monomialDC D.ι₀ D.extDiff 1 ![hmul R (a 0) (a 1), b] := by
  have hl := D.extDiff_hmul (D.ι₀_mem_zero (a 1)) (D.ι₀ (twistInv (R := R) b))
  rw [pow_zero, one_smul, ← D.ι₀_hmul] at hl
  rw [monomialDC_succ, diffChain_zero, show Fin.tail a 0 = a 1 from rfl, hom_assoc_left,
    ← D.ι₀_twistInv, eq_sub_of_add_eq hl.symm, hmul_sub, hom_assoc, ← D.ι₀_twist, ← D.ι₀_hmul,
    D.ι₀_twistInv, D.extDiff_twistInv, twist_twistInv]; rfl

private lemma diffChain_hmul_extDiff : ∀ (k : ℕ) (c : Fin (k + 1) → A) (x : A),
    hmul R (diffChain D.ι₀ D.extDiff k c) (D.extDiff (D.ι₀ x)) = diffChain D.ι₀ D.extDiff (k + 1)
      (Fin.snoc (α := fun _ ↦ A) (fun i : Fin (k + 1) ↦
        if i.val < k then twist (R := R) (c i) else c i) ((twistInv (R := R))^[k] x))
  | 0, c, x => by simp [Fin.tail, Fin.snoc]
  | k + 1, c, x => by
    rw [diffChain_succ, hom_assoc_left, ← D.extDiff_twist, ← D.ι₀_twist, ← D.extDiff_twistInv,
      ← D.ι₀_twistInv, diffChain_hmul_extDiff k (Fin.tail c) (twistInv (R := R) x)]
    have h0 : twist (R := R) (c 0) = Fin.snoc (α := fun _ ↦ A) (fun i : Fin (k + 2) ↦
        if i.val < k + 1 then twist (R := R) (c i) else c i)
        ((twistInv (R := R))^[k + 1] x) 0 := by simp [Fin.snoc]
    have ht : Fin.snoc (α := fun _ ↦ A) (fun i : Fin (k + 1) ↦
          if i.val < k then twist (R := R) (Fin.tail c i) else Fin.tail c i)
          ((twistInv (R := R))^[k] (twistInv (R := R) x)) =
        Fin.tail (Fin.snoc (α := fun _ ↦ A) (fun i : Fin (k + 2) ↦
          if i.val < k + 1 then twist (R := R) (c i) else c i)
          ((twistInv (R := R))^[k + 1] x)) := by
      ext j; refine Fin.lastCases (by simp [Fin.tail, Function.iterate_succ_apply]) (fun i ↦ ?_) j
      rw [Fin.tail, ← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]; simp [Fin.tail]
    conv_rhs => rw [diffChain_succ, ← h0, ← ht]

private lemma monomialDC_succ_hmul_right_rec (k : ℕ) (a : Fin (k + 3) → A) (b : A) :
    hmul R (monomialDC D.ι₀ D.extDiff (k + 2) a) (D.ι₀ b) =
      hmul R (D.ι₀ (twist (R := R) (a 0))) (D.extDiff (hmul R
        (monomialDC D.ι₀ D.extDiff (k + 1) (Fin.tail a)) (D.ι₀ (twistInv (R := R) b)))) +
      (-1 : R) ^ (k + 2) • hmul R (D.ι₀ (hmul R (a 0) (twist (R := R) (a 1))))
        (hmul R (diffChain D.ι₀ D.extDiff k (twist (R := R) ∘ Fin.tail (Fin.tail a)))
          (D.extDiff (D.ι₀ (twistInv (R := R) b)))) := by
  have hl := D.extDiff_hmul (D.monomialDC_mem (k + 1) (Fin.tail a)) (D.ι₀ (twistInv (R := R) b))
  rw [D.extDiff_monomialDC] at hl
  rw [monomialDC_succ, hom_assoc_left, D.ι₀_twist, ← D.ι₀_twistInv, eq_sub_of_add_eq hl.symm,
    hmul_sub, hmul_smul, sub_eq_add_neg, ← neg_smul,
    show -((-1 : R) ^ (k + 1)) = (-1 : R) ^ (k + 2) by ring]
  congr 2; rw [monomialDC_succ, show Fin.tail a 0 = a 1 from rfl, hom_assoc_left,
    ← D.ι₀_twist (a 1), hom_assoc, ← D.ι₀_hmul, ← hmul_twist, twist_twistInv,
    twist_diffChain D.ι₀ D.extDiff D.isHomMap_ι₀ D.isHomMap_extDiff]

/-- Right `A`-multiplication on a `2`-form monomial (`main.tex:252-254`). -/
theorem HomDC.monomialDC_two_hmul_right (a : Fin 3 → A) (b : A) :
    hmul R (monomialDC D.ι₀ D.extDiff 2 a) (D.ι₀ b) =
      monomialDC D.ι₀ D.extDiff 2 ![twist (R := R) (a 0), twist (R := R) (a 1),
          hmul R (a 2) (twistInv (R := R) (twistInv (R := R) b))] -
        monomialDC D.ι₀ D.extDiff 2 ![twist (R := R) (a 0), hmul R (a 1) (a 2),
          twistInv (R := R) b] + monomialDC D.ι₀ D.extDiff 2
          ![hmul R (a 0) (twist (R := R) (a 1)), twist (R := R) (a 2), twistInv (R := R) b] := by
  rw [monomialDC_succ_hmul_right_rec D 0 a b, D.monomialDC_one_hmul_right, map_sub,
    D.extDiff_monomialDC, D.extDiff_monomialDC, hmul_sub,
    show (-1 : R) ^ 2 = 1 by ring, one_smul]; rfl

/-- Right `A`-multiplication on a `3`-form monomial (`main.tex:255-258`). -/
theorem HomDC.monomialDC_three_hmul_right (a : Fin 4 → A) (b : A) :
    hmul R (monomialDC D.ι₀ D.extDiff 3 a) (D.ι₀ b) =
      monomialDC D.ι₀ D.extDiff 3 ![twist (R := R) (a 0), twist (R := R) (a 1),
          twist (R := R) (a 2), hmul R (a 3) ((twistInv (R := R))^[3] b)] -
        monomialDC D.ι₀ D.extDiff 3 ![twist (R := R) (a 0), twist (R := R) (a 1),
          hmul R (a 2) (a 3), (twistInv (R := R))^[2] b] +
        monomialDC D.ι₀ D.extDiff 3 ![twist (R := R) (a 0),
          hmul R (a 1) (twist (R := R) (a 2)), twist (R := R) (a 3), (twistInv (R := R))^[2] b] -
        monomialDC D.ι₀ D.extDiff 3 ![hmul R (a 0) (twist (R := R) (a 1)),
          (twist (R := R))^[2] (a 2), twist (R := R) (a 3), (twistInv (R := R))^[2] b] := by
  rw [monomialDC_succ_hmul_right_rec D 1 a b, D.monomialDC_two_hmul_right, map_add, map_sub,
    D.extDiff_monomialDC, D.extDiff_monomialDC, D.extDiff_monomialDC, hmul_add, hmul_sub,
    show (-1 : R) ^ 3 = -1 by ring, neg_one_smul, ← sub_eq_add_neg,
    diffChain_hmul_extDiff D 1]; rfl

/-- General right `A`-multiplication expansion for `(k + 2)`-form monomials (`n = k + 2 ≥ 2`). -/
theorem HomDC.monomialDC_succ_succ_hmul_right :
    ∀ (k : ℕ) (a : Fin (k + 3) → A) (b : A),
      hmul R (monomialDC D.ι₀ D.extDiff (k + 2) a) (D.ι₀ b) =
        (∑ i : Fin (k + 1), (-1 : R) ^ (k + 2 - i.val) •
          monomialDC D.ι₀ D.extDiff (k + 2) (rightActMidTuple R k i a b)) -
        monomialDC D.ι₀ D.extDiff (k + 2) (Fin.snoc (α := fun _ ↦ A) (Fin.snoc (α := fun _ ↦ A)
          (fun j : Fin (k + 1) ↦ twist (R := R) (a ⟨j.val, by omega⟩))
          (hmul R (a ⟨k + 1, by omega⟩) (a ⟨k + 2, by omega⟩))) ((twistInv (R := R))^[k + 1] b)) +
        monomialDC D.ι₀ D.extDiff (k + 2) (Fin.snoc (α := fun _ ↦ A)
          (fun j : Fin (k + 2) ↦ twist (R := R) (a ⟨j.val, by omega⟩))
          (hmul R (a ⟨k + 2, by omega⟩) ((twistInv (R := R))^[k + 2] b)))
  | 0, a, b => by
    change hmul R (monomialDC D.ι₀ D.extDiff 2 a) (D.ι₀ b) = _
    rw [D.monomialDC_two_hmul_right a b, Fin.sum_univ_one]
    simp only [Fin.val_zero, Nat.sub_zero, show (-1 : R) ^ 2 = 1 by ring, one_smul]
    rw [show rightActMidTuple R 0 0 a b = ![hmul R (a 0) (twist (R := R) (a 1)),
        twist (R := R) (a 2), twistInv (R := R) b] by ext j; fin_cases j <;> rfl,
      show Fin.snoc (α := fun _ ↦ A) (Fin.snoc (α := fun _ ↦ A) (fun j : Fin 1 ↦
        twist (R := R) (a ⟨j.val, by omega⟩)) (hmul R (a ⟨1, by omega⟩) (a ⟨2, by omega⟩)))
        ((twistInv (R := R))^[1] b) = ![twist (R := R) (a 0), hmul R (a 1) (a 2),
        twistInv (R := R) b] by ext j; fin_cases j <;> simp [Fin.snoc],
      show Fin.snoc (α := fun _ ↦ A) (fun j : Fin 2 ↦ twist (R := R) (a ⟨j.val, by omega⟩))
        (hmul R (a ⟨2, by omega⟩) ((twistInv (R := R))^[2] b)) = ![twist (R := R) (a 0),
        twist (R := R) (a 1), hmul R (a 2) (twistInv (R := R) (twistInv (R := R) b))] by
        ext j; fin_cases j <;> simp [Fin.snoc, Function.iterate_succ_apply]]
    abel
  | k + 1, a, b => by
    have hc (t : Fin (k + 3) → A) : hmul R (D.ι₀ (twist (R := R) (a 0)))
        (D.extDiff (monomialDC D.ι₀ D.extDiff (k + 2) t)) =
        monomialDC D.ι₀ D.extDiff (k + 3) (Fin.cons (twist (R := R) (a 0)) t) := by
      rw [D.extDiff_monomialDC]; rfl
    have hsnoc : Fin.snoc (α := fun _ ↦ A) (fun i : Fin (k + 2) ↦
        if i.val < k + 1 then twist (R := R) ((twist (R := R) ∘ Fin.tail (Fin.tail a)) i)
        else (twist (R := R) ∘ Fin.tail (Fin.tail a)) i)
        ((twistInv (R := R))^[k + 1] (twistInv (R := R) b)) =
        Fin.tail (rightActMidTuple R (k + 1) 0 a b) := by
      ext j
      refine Fin.lastCases (by simp [rightActMidTuple, Fin.tail, Function.iterate_succ_apply])
        (fun i ↦ ?_) j
      rw [Fin.snoc_castSucc]; simp only [rightActMidTuple, Fin.val_zero, ↓reduceDIte, Fin.tail,
        Fin.cons_succ, Fin.snoc_castSucc, Function.comp_apply, Function.iterate_succ_apply,
        Function.iterate_zero, id_eq]
      split_ifs with h
      · rfl
      · have hi := i.isLt; congr 2; ext; simp; omega
    have hms (x : Γ) (f : Fin (k + 1) → Γ) : hmul R x (∑ i, f i) = ∑ i, hmul R x (f i) :=
      map_sum ((TensorProduct.curry (mul (R := R))) x) f Finset.univ
    rw [monomialDC_succ_hmul_right_rec D (k + 1) a b,
      monomialDC_succ_succ_hmul_right k (Fin.tail a) (twistInv (R := R) b), map_add, map_sub,
      map_sum, hmul_add, hmul_sub, hms, hc, hc, diffChain_hmul_extDiff D (k + 1), hsnoc]
    have h0 : hmul R (D.ι₀ (hmul R (a 0) (twist (R := R) (a 1)))) (diffChain D.ι₀ D.extDiff (k + 2)
        (Fin.tail (rightActMidTuple R (k + 1) 0 a b))) =
        monomialDC D.ι₀ D.extDiff (k + 3) (rightActMidTuple R (k + 1) 0 a b) := by
      rw [monomialDC_succ]; rfl
    have hsum : (∑ i : Fin (k + 1), hmul R (D.ι₀ (twist (R := R) (a 0)))
        (D.extDiff ((-1 : R) ^ (k + 2 - i.val) • monomialDC D.ι₀ D.extDiff (k + 2)
          (rightActMidTuple R k i (Fin.tail a) (twistInv (R := R) b))))) =
        ∑ i : Fin (k + 1), (-1 : R) ^ (k + 3 - i.succ.val) •
          monomialDC D.ι₀ D.extDiff (k + 3) (rightActMidTuple R (k + 1) i.succ a b) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, hmul_smul, hc, show k + 2 - i.val = k + 3 - i.succ.val by simp]; congr 2
    have hpen : Fin.cons (twist (R := R) (a 0)) (Fin.snoc (α := fun _ ↦ A) (Fin.snoc
          (α := fun _ ↦ A) (fun j : Fin (k + 1) ↦ twist (R := R) (Fin.tail a ⟨j.val, by omega⟩))
          (hmul R (Fin.tail a ⟨k + 1, by omega⟩) (Fin.tail a ⟨k + 2, by omega⟩)))
          ((twistInv (R := R))^[k + 1] (twistInv (R := R) b))) =
        Fin.snoc (α := fun _ ↦ A) (Fin.snoc (α := fun _ ↦ A)
          (fun j : Fin (k + 2) ↦ twist (R := R) (a ⟨j.val, by omega⟩))
          (hmul R (a ⟨k + 2, by omega⟩) (a ⟨k + 3, by omega⟩)))
          ((twistInv (R := R))^[k + 2] b) := by
      ext j; refine Fin.cases (by simp [Fin.snoc]) (fun j₁ ↦ Fin.lastCases
        (by simp [Fin.snoc, Function.iterate_succ_apply]) (fun j₂ ↦ Fin.lastCases
          (by simp [Fin.snoc, Fin.tail]) (fun j₃ ↦ by simp [Fin.snoc, Fin.tail]) j₂) j₁) j
    have hlast : Fin.cons (twist (R := R) (a 0)) (Fin.snoc (α := fun _ ↦ A)
          (fun j : Fin (k + 2) ↦ twist (R := R) (Fin.tail a ⟨j.val, by omega⟩))
          (hmul R (Fin.tail a ⟨k + 2, by omega⟩)
            ((twistInv (R := R))^[k + 2] (twistInv (R := R) b)))) =
        Fin.snoc (α := fun _ ↦ A) (fun j : Fin (k + 3) ↦ twist (R := R) (a ⟨j.val, by omega⟩))
          (hmul R (a ⟨k + 3, by omega⟩) ((twistInv (R := R))^[k + 3] b)) := by
      ext j; refine Fin.cases (by simp [Fin.snoc]) (fun j₁ ↦ Fin.lastCases
        (by simp [Fin.snoc, Fin.tail, Function.iterate_succ_apply])
        (fun j₂ ↦ by simp [Fin.snoc, Fin.tail]) j₁) j
    conv_rhs => rw [Fin.sum_univ_succ]
    rw [h0, hsum, hpen, hlast, Fin.val_zero, Nat.sub_zero]; abel
end HomDCAPI

/-- A differential Hom-ideal of an `(A, α)`-Hom-DC `(Γ, γ, 𝒢, d)` is a homogeneous two-sided
Hom-ideal `I` of `Γ` satisfying `I ⊓ 𝒢 0 = ⊥` and `d(I) ⊆ I`. -/
structure HomDC.IsDifferentialHomIdeal {R A Γ : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [MonoidalHomAlgebra R A] [AddCommGroup Γ] [Module R Γ] [MonoidalHomAlgebra R Γ]
    {𝒢 : ℕ → Submodule R Γ} (D : HomDC R A Γ 𝒢) (I : Submodule R Γ) : Prop
    extends IsTwoSidedHomIdeal R I where
  /-- Trivial intersection with degree `0`: `I ⊓ Γ^0 = {0}`. -/
  disjoint_zero : I ⊓ 𝒢 0 = ⊥
  /-- Stability under exterior differentiation `d`. -/
  extDiff_mem : ∀ ⦃x : Γ⦄, x ∈ I → D.extDiff x ∈ I
  /-- Graded homogeneity `I = ⨁_{n ≥ 0} (I ∩ Γ^n)`. -/
  homogeneous : I ≤ ⨆ n : ℕ, I ⊓ 𝒢 n

section QuotientGradeBasic
variable {R Γ : Type*} [CommRing R] [AddCommGroup Γ] [Module R Γ]
/-- Projected grading `Γ̄^n = π(𝒢 n)` on a quotient `Γ ⧸ I`. -/
@[expose] def quotientGrade (𝒢 : ℕ → Submodule R Γ) (I : Submodule R Γ) (n : ℕ) :
    Submodule R (Γ ⧸ I) := (𝒢 n).map I.mkQ
theorem quotientGrade_def (𝒢 : ℕ → Submodule R Γ) (I : Submodule R Γ) (n : ℕ) :
    quotientGrade 𝒢 I n = (𝒢 n).map I.mkQ := rfl
@[simp] theorem mem_quotientGrade_iff {𝒢 : ℕ → Submodule R Γ} {I : Submodule R Γ} {n : ℕ}
    {q : Γ ⧸ I} : q ∈ quotientGrade 𝒢 I n ↔ ∃ x ∈ 𝒢 n, I.mkQ x = q := Submodule.mem_map
end QuotientGradeBasic

section QuotientHomDC
variable {R A Γ : Type*} [CommRing R] [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup Γ] [Module R Γ] [MonoidalHomAlgebra R Γ] {𝒢 : ℕ → Submodule R Γ}

@[simp] theorem HomDC.isDifferentialHomIdeal_iff (D : HomDC R A Γ 𝒢) (I : Submodule R Γ) :
    D.IsDifferentialHomIdeal I ↔ IsTwoSidedHomIdeal R I ∧ I ⊓ 𝒢 0 = ⊥ ∧
      (∀ ⦃x : Γ⦄, x ∈ I → D.extDiff x ∈ I) ∧ I ≤ ⨆ n : ℕ, I ⊓ 𝒢 n :=
  ⟨fun h ↦ ⟨h.toIsTwoSidedHomIdeal, h.disjoint_zero, h.extDiff_mem, h.homogeneous⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Induced exterior differential `d̄(π(ω)) = π(d(ω))` on `Γ ⧸ I` for a differential Hom-ideal. -/
@[expose] def quotientExtDiff (D : HomDC R A Γ 𝒢) (I : Submodule R Γ)
    (hI : D.IsDifferentialHomIdeal I) : (Γ ⧸ I) →ₗ[R] (Γ ⧸ I) := I.mapQ I D.extDiff hI.extDiff_mem

@[simp] theorem quotientExtDiff_mk (D : HomDC R A Γ 𝒢) (I : Submodule R Γ)
    (hI : D.IsDifferentialHomIdeal I) (ω : Γ) :
    quotientExtDiff D I hI (Submodule.Quotient.mk ω) = Submodule.Quotient.mk (D.extDiff ω) := rfl

private lemma mkQ_diffChain (D : HomDC R A Γ 𝒢) (I : Submodule R Γ) [IsTwoSidedHomIdeal R I]
    (hI : D.IsDifferentialHomIdeal I) : ∀ (k : ℕ) (b : Fin (k + 1) → A),
      diffChain (I.mkQ.comp D.ι₀) (quotientExtDiff D I hI) k b =
        I.mkQ (diffChain D.ι₀ D.extDiff k b)
  | 0, _ => rfl
  | k + 1, b => by rw [diffChain_succ, mkQ_diffChain D I hI k (Fin.tail b), diffChain_succ]; rfl

private lemma mkQ_monomialDC (D : HomDC R A Γ 𝒢) (I : Submodule R Γ) [IsTwoSidedHomIdeal R I]
    (hI : D.IsDifferentialHomIdeal I) : ∀ (n : ℕ) (a : Fin (n + 1) → A),
      monomialDC (I.mkQ.comp D.ι₀) (quotientExtDiff D I hI) n a =
        I.mkQ (monomialDC D.ι₀ D.extDiff n a)
  | 0, _ => rfl
  | k + 1, a => by rw [monomialDC_succ, mkQ_diffChain D I hI k (Fin.tail a), monomialDC_succ]; rfl

/-- Quotient `GradedMonoidalHomAlgebra` structure on `Γ ⧸ I` for a differential Hom-ideal `I`. -/
theorem HomDC.gradedQuotient (D : HomDC R A Γ 𝒢) (I : Submodule R Γ)
    (hI : D.IsDifferentialHomIdeal I) :
    let _ := hI.toIsTwoSidedHomIdeal
    GradedMonoidalHomAlgebra R (Γ ⧸ I) (quotientGrade 𝒢 I) := by
  let _ := hI.toIsTwoSidedHomIdeal; let _ := D.graded
  refine ⟨fun n ↦ ⟨fun _ ⟨x, hx, h⟩ ↦ h ▸ ⟨_, GradedMonoidalHomAlgebra.twist_mem hx, rfl⟩,
      fun _ ⟨x, hx, h⟩ ↦ h ▸ ⟨_, GradedMonoidalHomAlgebra.twistInv_mem hx, rfl⟩⟩,
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_,
    ⟨one R, D.graded.one_mem, rfl⟩,
    fun ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩ ↦ ha' ▸ hb' ▸ ⟨_, GradedMonoidalHomAlgebra.hmul_mem ha hb, rfl⟩⟩
  · refine D.graded.isInternal.submodule_iSupIndep.map_of_ker_inf_iSup_le I.mkQ ?_
    rw [Submodule.ker_mkQ, D.graded.isInternal.submodule_iSup_eq_top, inf_top_eq]
    exact hI.homogeneous
  · change ⨆ n, (𝒢 n).map I.mkQ = ⊤
    rw [← Submodule.map_iSup, D.graded.isInternal.submodule_iSup_eq_top, Submodule.map_top,
      LinearMap.range_eq_top]; exact I.mkQ_surjective

/-- Quotient differential calculus `Γ ⧸ I` induced by a differential Hom-ideal `I` of `D`. -/
def HomDC.quotient (D : HomDC R A Γ 𝒢) (I : Submodule R Γ) (hI : D.IsDifferentialHomIdeal I) :
    let _ := hI.toIsTwoSidedHomIdeal
    HomDC R A (Γ ⧸ I) (quotientGrade 𝒢 I) :=
  let _ := hI.toIsTwoSidedHomIdeal
  { graded := D.gradedQuotient I hI
    ι₀ := I.mkQ.comp D.ι₀
    range_ι₀ := by rw [LinearMap.range_comp, D.range_ι₀, quotientGrade_def]
    ι₀_injective := fun a₁ a₂ h ↦ D.ι₀_injective <| by
      have hs : D.ι₀ (a₁ - a₂) ∈ I ⊓ 𝒢 0 := ⟨by
        rw [← Submodule.ker_mkQ I]; change I.mkQ (D.ι₀ (a₁ - a₂)) = 0
        rw [map_sub, map_sub, sub_eq_zero]; exact h, D.ι₀_mem_zero (a₁ - a₂)⟩
      rw [hI.disjoint_zero, Submodule.mem_bot, map_sub, sub_eq_zero] at hs; exact hs
    isHomMap_ι₀ := (isHomMap_mkQ I).comp D.isHomMap_ι₀
    ι₀_one := by simp [D.ι₀_one]
    ι₀_hmul := fun a b ↦ by simp [D.ι₀_hmul]
    extDiff := quotientExtDiff D I hI
    isHomMap_extDiff := (isHomMap_iff _).mpr fun q ↦ Quotient.inductionOn' q fun ω ↦
      congrArg Submodule.Quotient.mk (D.extDiff_twist ω)
    extDiff_mem := fun ⟨ω, hω, h⟩ ↦ h ▸ ⟨D.extDiff ω, D.extDiff_mem hω, rfl⟩
    extDiff_extDiff := by ext ω; simp
    extDiff_hmul := by
      rintro n _ ⟨ω, hω, rfl⟩ q'
      induction q' using Submodule.Quotient.induction_on with | _ ω' =>
      change Submodule.Quotient.mk (D.extDiff (hmul R ω ω')) = _
      rw [D.extDiff_hmul hω ω', Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul]; rfl
    span_eq := fun n ↦ by
      rw [quotientGrade_def, D.span_eq n, Submodule.map_span, ← Set.range_comp]
      congr 1; ext q; simp [Function.comp_def, mkQ_monomialDC D I hI n] }

@[simp] theorem HomDC.quotient_ι₀ (D : HomDC R A Γ 𝒢) (I : Submodule R Γ)
    (hI : D.IsDifferentialHomIdeal I) (a : A) :
    let _ := hI.toIsTwoSidedHomIdeal
    (D.quotient I hI).ι₀ a = Submodule.Quotient.mk (D.ι₀ a) := by rfl

@[simp] theorem HomDC.quotient_extDiff (D : HomDC R A Γ 𝒢) (I : Submodule R Γ)
    (hI : D.IsDifferentialHomIdeal I) (q : Γ ⧸ I) :
    let _ := hI.toIsTwoSidedHomIdeal
    (D.quotient I hI).extDiff q = quotientExtDiff D I hI q := by rfl
end QuotientHomDC

/-! ### 3. Universal first-order differential calculus `Ω¹(A)` and `A ⊗[R] Ā` -/

/-- The tensor square `A ⊗[R] A` equipped with the `(A, A)`-Hom-bimodule structure
`a · (x ⊗ y) = α⁻¹(a)x ⊗ α(y)` and `(x ⊗ y) · b = α(x) ⊗ y α⁻¹(b)`. -/
@[expose] def TensorSquareBimodule (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] :
    Type _ := A ⊗[R] A

section TensorSquareSection
variable (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A]
instance instAddCommGroupTensorSquareBimodule : AddCommGroup (TensorSquareBimodule R A) :=
  inferInstanceAs (AddCommGroup (A ⊗[R] A))
instance instModuleTensorSquareBimodule : Module R (TensorSquareBimodule R A) :=
  inferInstanceAs (Module R (A ⊗[R] A))
/-- Canonical `R`-linear identification `TensorSquareBimodule R A ≃ₗ[R] A ⊗[R] A`. -/
@[expose] def TensorSquareBimodule.toTensor : TensorSquareBimodule R A ≃ₗ[R] A ⊗[R] A :=
  LinearEquiv.refl R _
/-- Canonical `R`-linear identification `A ⊗[R] A ≃ₗ[R] TensorSquareBimodule R A`. -/
@[expose] def TensorSquareBimodule.ofTensor : A ⊗[R] A ≃ₗ[R] TensorSquareBimodule R A :=
  LinearEquiv.refl R _

variable {R A}
@[simp] theorem TensorSquareBimodule.toTensor_ofTensor (z : A ⊗[R] A) :
    TensorSquareBimodule.toTensor R A (TensorSquareBimodule.ofTensor R A z) = z := rfl
@[simp] theorem TensorSquareBimodule.ofTensor_toTensor (z : TensorSquareBimodule R A) :
    TensorSquareBimodule.ofTensor R A (TensorSquareBimodule.toTensor R A z) = z := rfl

@[elab_as_elim]
theorem TensorSquareBimodule.induction_on {motive : TensorSquareBimodule R A → Prop}
    (z : TensorSquareBimodule R A)
    (tmul : ∀ x y : A, motive (TensorSquareBimodule.ofTensor R A (x ⊗ₜ[R] y)))
    (add : ∀ z₁ z₂ : TensorSquareBimodule R A, motive z₁ → motive z₂ → motive (z₁ + z₂)) :
    motive z :=
  TensorProduct.inductionOn (motive := fun w ↦ motive (TensorSquareBimodule.ofTensor R A w))
    (TensorSquareBimodule.toTensor R A z) tmul add

section TensorSquareHomAlg
variable [MonoidalHomAlgebra R A]
instance instHomModuleTensorSquareBimodule : HomModule R (TensorSquareBimodule R A) :=
  inferInstanceAs (HomModule R (A ⊗[R] A))

@[simp] theorem TensorSquareBimodule.twist_ofTensor (z : A ⊗[R] A) :
    twist (R := R) (TensorSquareBimodule.ofTensor R A z) =
      TensorSquareBimodule.ofTensor R A (twist (R := R) z) := rfl
@[simp] theorem TensorSquareBimodule.twistInv_ofTensor (z : A ⊗[R] A) :
    twistInv (R := R) (TensorSquareBimodule.ofTensor R A z) =
      TensorSquareBimodule.ofTensor R A (twistInv (R := R) z) := rfl
@[simp] theorem TensorSquareBimodule.twist_toTensor (z : TensorSquareBimodule R A) :
    twist (R := R) (TensorSquareBimodule.toTensor R A z) =
      TensorSquareBimodule.toTensor R A (twist (R := R) z) := rfl
@[simp] theorem TensorSquareBimodule.twistInv_toTensor (z : TensorSquareBimodule R A) :
    twistInv (R := R) (TensorSquareBimodule.toTensor R A z) =
      TensorSquareBimodule.toTensor R A (twistInv (R := R) z) := rfl

instance instHomLeftModuleTensorSquareBimodule : HomLeftModule R A (TensorSquareBimodule R A) :=
  let hl : (A ⊗[R] TensorSquareBimodule R A) →ₗ[R] TensorSquareBimodule R A :=
    (TensorSquareBimodule.ofTensor R A).toLinearMap.comp
      ((TensorProduct.map (mul (R := R) (A := A)) (LinearMap.id : A →ₗ[R] A)).comp
        ((MonoidalHom.assoc R A A A).symm.toLinearMap.comp
          (TensorProduct.map LinearMap.id (TensorSquareBimodule.toTensor R A).toLinearMap)))
  have hlt (c u v : A) : hl (c ⊗ₜ[R] TensorSquareBimodule.ofTensor R A (u ⊗ₜ[R] v)) =
      TensorSquareBimodule.ofTensor R A
        (hmul R (twistInv (R := R) c) u ⊗ₜ[R] twist (R := R) v) := rfl
  { hlact := hl
    hlact_twist := fun _ z ↦ TensorSquareBimodule.induction_on z
      (fun _ _ ↦ by simp [hlt, ← hmul_twist])
      fun _ _ h₁ h₂ ↦ by simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
    hom_mul_hlact := fun _ _ z ↦ TensorSquareBimodule.induction_on z
      (fun _ _ ↦ by simp [hlt, ← hmul_twistInv, hom_assoc_right])
      fun _ _ h₁ h₂ ↦ by simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
    one_hlact := fun z ↦ TensorSquareBimodule.induction_on z (fun _ _ ↦ by simp [hlt, one_hmul])
      fun _ _ h₁ h₂ ↦ by simp only [map_add, TensorProduct.tmul_add, h₁, h₂] }

instance instHomRightModuleTensorSquareBimodule : HomRightModule R A (TensorSquareBimodule R A) :=
  let hr : (TensorSquareBimodule R A ⊗[R] A) →ₗ[R] TensorSquareBimodule R A :=
    (TensorSquareBimodule.ofTensor R A).toLinearMap.comp
      ((TensorProduct.map (LinearMap.id : A →ₗ[R] A) (mul (R := R) (A := A))).comp
        ((MonoidalHom.assoc R A A A).toLinearMap.comp
          (TensorProduct.map (TensorSquareBimodule.toTensor R A).toLinearMap LinearMap.id)))
  have hrt (u v c : A) : hr (TensorSquareBimodule.ofTensor R A (u ⊗ₜ[R] v) ⊗ₜ[R] c) =
      TensorSquareBimodule.ofTensor R A
        (twist (R := R) u ⊗ₜ[R] hmul R v (twistInv (R := R) c)) := rfl
  { hract := hr
    hract_twist := fun z _ ↦ TensorSquareBimodule.induction_on z
      (fun _ _ ↦ by simp [hrt, ← hmul_twist])
      fun _ _ h₁ h₂ ↦ by simp only [map_add, TensorProduct.add_tmul, h₁, h₂]
    hom_hract_mul := fun z _ _ ↦ TensorSquareBimodule.induction_on z
      (fun _ _ ↦ by simp [hrt, ← hmul_twistInv, hom_assoc_left])
      fun _ _ h₁ h₂ ↦ by simp only [map_add, TensorProduct.add_tmul, h₁, h₂]
    hract_one := fun z ↦ TensorSquareBimodule.induction_on z (fun _ _ ↦ by simp [hrt, hmul_one])
      fun _ _ h₁ h₂ ↦ by simp only [map_add, TensorProduct.add_tmul, h₁, h₂] }

@[simp] theorem TensorSquareBimodule.hsmulLeft_ofTensor_tmul (a x y : A) :
    hsmulLeft R a (TensorSquareBimodule.ofTensor R A (x ⊗ₜ[R] y)) =
      TensorSquareBimodule.ofTensor R A
        (hmul R (twistInv (R := R) a) x ⊗ₜ[R] twist (R := R) y) := by
  rw [hsmulLeft_def]; rfl
@[simp] theorem TensorSquareBimodule.hsmulRight_ofTensor_tmul (x y b : A) :
    hsmulRight R (TensorSquareBimodule.ofTensor R A (x ⊗ₜ[R] y)) b =
      TensorSquareBimodule.ofTensor R A
        (twist (R := R) x ⊗ₜ[R] hmul R y (twistInv (R := R) b)) := by
  rw [hsmulRight_def]; rfl

instance instHomBimoduleTensorSquareBimodule : HomBimodule R A A (TensorSquareBimodule R A) where
  hsmul_assoc a z b := TensorSquareBimodule.induction_on z
    (fun _ _ ↦ by simp [← hmul_twist])
    fun _ _ h₁ h₂ ↦ by simp only [add_hsmulRight, hsmulLeft_add]; rw [h₁, h₂]

variable (R A) in
/-- Multiplication map `m_A : TensorSquareBimodule R A →ₗ[R] A`. -/
@[expose] def tensorSquareMul : TensorSquareBimodule R A →ₗ[R] A :=
  mul.comp (TensorSquareBimodule.toTensor R A).toLinearMap

@[simp] theorem tensorSquareMul_ofTensor_tmul (x y : A) :
    tensorSquareMul R A (TensorSquareBimodule.ofTensor R A (x ⊗ₜ[R] y)) = hmul R x y := rfl

/-- The multiplication map `m_A : TensorSquareBimodule R A →ₗ[R] A` is `(A, A)`-Hom-bilinear. -/
theorem isHomBilinear_tensorSquareMul : IsHomBilinear R A A (tensorSquareMul R A) :=
  (isHomBilinear_iff _).mpr
    ⟨(isHomMap_iff _).mpr fun z ↦ TensorSquareBimodule.induction_on z
        (fun _ _ ↦ by simp [hmul_twist]) fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂],
      fun _ z ↦ TensorSquareBimodule.induction_on z (fun _ _ ↦ by simp [hom_assoc_right])
        fun _ _ h₁ h₂ ↦ by simp only [hsmulLeft_add, map_add, h₁, h₂],
      fun z _ ↦ TensorSquareBimodule.induction_on z (fun _ _ ↦ by simp [hom_assoc_left])
        fun _ _ h₁ h₂ ↦ by simp only [map_add, add_hsmulRight, h₁, h₂]⟩

instance instIsHomSubbimoduleKerTensorSquareMul :
    IsHomSubbimodule R A A (LinearMap.ker (tensorSquareMul R A)) :=
  isHomSubbimodule_ker isHomBilinear_tensorSquareMul

variable (R A) in
/-- Universal derivation `d : A →ₗ[R] TensorSquareBimodule R A`, `da = 1 ⊗ α⁻¹(a) - α⁻¹(a) ⊗ 1`. -/
@[expose] def univDiff₀ : A →ₗ[R] TensorSquareBimodule R A :=
  (TensorSquareBimodule.ofTensor R A).toLinearMap.comp
    ((TensorProduct.mk R A A (one (R := R) (A := A)) -
      LinearMap.flip (TensorProduct.mk R A A) (one (R := R) (A := A))).comp
      (twistInv (R := R) (M := A)).toLinearMap)

theorem univDiff₀_def (a : A) : univDiff₀ R A a = TensorSquareBimodule.ofTensor R A
    (one (R := R) (A := A) ⊗ₜ[R] twistInv (R := R) a -
      twistInv (R := R) a ⊗ₜ[R] one (R := R) (A := A)) := rfl
@[simp] theorem toTensor_univDiff₀ (a : A) : TensorSquareBimodule.toTensor R A (univDiff₀ R A a) =
    one (R := R) (A := A) ⊗ₜ[R] twistInv (R := R) a -
      twistInv (R := R) a ⊗ₜ[R] one (R := R) (A := A) := rfl
@[simp] theorem univDiff₀_one : univDiff₀ R A (one (R := R) (A := A)) = 0 := by
  rw [univDiff₀_def, twistInv_one, sub_self, map_zero]

/-- Explicit left action `a · db = a ⊗ b - α⁻¹(ab) ⊗ 1` in `TensorSquareBimodule R A`. -/
theorem hsmulLeft_univDiff₀ (a b : A) :
    hsmulLeft R a (univDiff₀ R A b) = TensorSquareBimodule.ofTensor R A
      (a ⊗ₜ[R] b - twistInv (R := R) (hmul R a b) ⊗ₜ[R] one (R := R) (A := A)) := by
  rw [univDiff₀_def, map_sub, hsmulLeft_sub]; simp [hmul_twistInv]

/-- Explicit right action `da · b = 1 ⊗ α⁻¹(ab) - a ⊗ b` in `TensorSquareBimodule R A`. -/
theorem hsmulRight_univDiff₀ (a b : A) :
    hsmulRight R (univDiff₀ R A a) b = TensorSquareBimodule.ofTensor R A
      (one (R := R) (A := A) ⊗ₜ[R] twistInv (R := R) (hmul R a b) - a ⊗ₜ[R] b) := by
  rw [univDiff₀_def, map_sub, sub_hsmulRight]; simp [hmul_twistInv]

/-- Leibniz rule `d(ab) = a · db + da · b` for `univDiff₀` (`main.tex:186-192`). -/
theorem univDiff₀_hmul (a b : A) : univDiff₀ R A (hmul R a b) =
    hsmulLeft R a (univDiff₀ R A b) + hsmulRight R (univDiff₀ R A a) b := by
  rw [hsmulLeft_univDiff₀, hsmulRight_univDiff₀, univDiff₀_def, ← map_add]; congr 1; abel

/-- `univDiff₀` is a Hom-linear map (`main.tex:194-196`). -/
theorem isHomMap_univDiff₀ : IsHomMap (univDiff₀ R A) :=
  (isHomMap_iff _).mpr fun a ↦ by
    change TensorSquareBimodule.ofTensor R A (one R ⊗ₜ[R] twistInv (R := R) (twist (R := R) a) -
        twistInv (R := R) (twist (R := R) a) ⊗ₜ[R] one R) = TensorSquareBimodule.ofTensor R A
      (twist (R := R) (one R ⊗ₜ[R] twistInv (R := R) a - twistInv (R := R) a ⊗ₜ[R] one R))
    simp only [map_sub, twist_tmul, twist_one, twist_twistInv, twistInv_twist]

@[simp] theorem tensorSquareMul_univDiff₀ (a : A) : tensorSquareMul R A (univDiff₀ R A a) = 0 := by
  rw [univDiff₀_def, map_sub, map_sub]; simp
@[simp] theorem tensorSquareMul_hsmulLeft_univDiff₀ (a b : A) :
    tensorSquareMul R A (hsmulLeft R a (univDiff₀ R A b)) = 0 := by
  rw [isHomBilinear_tensorSquareMul.map_hsmulLeft, tensorSquareMul_univDiff₀, hsmulLeft_zero]

/-- The `(A, A)`-Hom-submodule spanned by `{a · db | a, b ∈ A}` equals `ker m_A`
(`main.tex:199`). -/
theorem span_hsmulLeft_univDiff₀_eq_ker : Submodule.span R
    {ω : TensorSquareBimodule R A | ∃ a b : A, ω = hsmulLeft R a (univDiff₀ R A b)} =
      LinearMap.ker (tensorSquareMul R A) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun z hz ↦ ?_
  · rintro _ ⟨a, b, rfl⟩; exact tensorSquareMul_hsmulLeft_univDiff₀ a b
  · let proj : TensorSquareBimodule R A →ₗ[R] TensorSquareBimodule R A := LinearMap.id -
      (TensorSquareBimodule.ofTensor R A).toLinearMap.comp
        ((LinearMap.flip (TensorProduct.mk R A A) (one (R := R) (A := A))).comp
          ((twistInv (R := R) (M := A)).toLinearMap.comp (tensorSquareMul R A)))
    have hp (w : TensorSquareBimodule R A) : proj w ∈ Submodule.span R
        {ω : TensorSquareBimodule R A | ∃ a b : A, ω = hsmulLeft R a (univDiff₀ R A b)} :=
      TensorSquareBimodule.induction_on w
        (fun x y ↦ Submodule.subset_span ⟨x, y, by rw [hsmulLeft_univDiff₀]; simp [proj]⟩)
        fun _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂
    simpa [show proj z = z by simp [proj, LinearMap.mem_ker.mp hz]] using hp z

variable (R A) in
/-- The universal FODC `Ω¹(A) = ker m_A ⊆ A ⊗[R] A` as a subtype. -/
@[expose] def UniversalFODC : Type _ := LinearMap.ker (tensorSquareMul R A)

instance instAddCommGroupUniversalFODC : AddCommGroup (UniversalFODC R A) :=
  inferInstanceAs (AddCommGroup (LinearMap.ker (tensorSquareMul R A)))
instance instModuleUniversalFODC : Module R (UniversalFODC R A) :=
  inferInstanceAs (Module R (LinearMap.ker (tensorSquareMul R A)))
instance instHomModuleUniversalFODC : HomModule R (UniversalFODC R A) :=
  inferInstanceAs (HomModule R (LinearMap.ker (tensorSquareMul R A)))

variable (R A) in
/-- Canonical subtype inclusion `UniversalFODC R A →ₗ[R] TensorSquareBimodule R A`. -/
@[expose] def UniversalFODC.val : UniversalFODC R A →ₗ[R] TensorSquareBimodule R A :=
  (LinearMap.ker (tensorSquareMul R A)).subtype

theorem UniversalFODC.val_injective : Function.Injective (UniversalFODC.val R A) :=
  Subtype.val_injective
@[simp] theorem UniversalFODC.tensorSquareMul_val (z : UniversalFODC R A) :
    tensorSquareMul R A (UniversalFODC.val R A z) = 0 := z.2
@[simp] theorem UniversalFODC.val_twist (z : UniversalFODC R A) :
    UniversalFODC.val R A (twist (R := R) z) = twist (R := R) (UniversalFODC.val R A z) := rfl
@[simp] theorem UniversalFODC.val_twistInv (z : UniversalFODC R A) :
    UniversalFODC.val R A (twistInv (R := R) z) = twistInv (R := R) (UniversalFODC.val R A z) := rfl
theorem UniversalFODC.range_val_eq_ker :
    LinearMap.range (UniversalFODC.val R A) = LinearMap.ker (tensorSquareMul R A) :=
  Submodule.range_subtype _

instance instHomLeftModuleUniversalFODC : HomLeftModule R A (UniversalFODC R A) :=
  let hl : (A ⊗[R] UniversalFODC R A) →ₗ[R] UniversalFODC R A := TensorProduct.lift <|
    LinearMap.mk₂ R (fun a z ↦ ⟨hsmulLeft R a z.1,
        (instIsHomSubbimoduleKerTensorSquareMul (R := R) (A := A)).hsmulLeft_mem' a z.2⟩)
      (fun _ _ _ ↦ Subtype.ext (add_hsmulLeft _ _ _))
      (fun _ _ _ ↦ Subtype.ext (smul_hsmulLeft _ _ _))
      (fun _ _ _ ↦ Subtype.ext (hsmulLeft_add _ _ _))
      (fun _ _ _ ↦ Subtype.ext (hsmulLeft_smul _ _ _))
  have hv (c : A) (w : UniversalFODC R A) :
      UniversalFODC.val R A (hl (c ⊗ₜ[R] w)) = hsmulLeft R c (UniversalFODC.val R A w) := rfl
  { hlact := hl
    hlact_twist := fun _ _ ↦ UniversalFODC.val_injective (by simp [hv, twist_hsmulLeft])
    hom_mul_hlact := fun _ _ _ ↦ UniversalFODC.val_injective (by simp [hv, hmul_hsmulLeft_twist])
    one_hlact := fun _ ↦ UniversalFODC.val_injective (by simp [hv, one_hsmulLeft]) }

instance instHomRightModuleUniversalFODC : HomRightModule R A (UniversalFODC R A) :=
  let hr : (UniversalFODC R A ⊗[R] A) →ₗ[R] UniversalFODC R A := TensorProduct.lift <|
    LinearMap.mk₂ R (fun z b ↦ ⟨hsmulRight R z.1 b,
        (instIsHomSubbimoduleKerTensorSquareMul (R := R) (A := A)).hsmulRight_mem' z.2 b⟩)
      (fun _ _ _ ↦ Subtype.ext (add_hsmulRight _ _ _))
      (fun _ _ _ ↦ Subtype.ext (smul_hsmulRight _ _ _))
      (fun _ _ _ ↦ Subtype.ext (hsmulRight_add _ _ _))
      (fun _ _ _ ↦ Subtype.ext (hsmulRight_smul _ _ _))
  have hv (w : UniversalFODC R A) (c : A) :
      UniversalFODC.val R A (hr (w ⊗ₜ[R] c)) = hsmulRight R (UniversalFODC.val R A w) c := rfl
  { hract := hr
    hract_twist := fun _ _ ↦ UniversalFODC.val_injective (by simp [hv, twist_hsmulRight])
    hom_hract_mul := fun _ _ _ ↦ UniversalFODC.val_injective
      (by simp [hv, twist_hsmulRight_hmul])
    hract_one := fun _ ↦ UniversalFODC.val_injective (by simp [hv, hsmulRight_one]) }

@[simp] theorem UniversalFODC.val_hsmulLeft (a : A) (z : UniversalFODC R A) :
    UniversalFODC.val R A (hsmulLeft R a z) = hsmulLeft R a (UniversalFODC.val R A z) := by
  rw [hsmulLeft_def]; rfl
@[simp] theorem UniversalFODC.val_hsmulRight (z : UniversalFODC R A) (b : A) :
    UniversalFODC.val R A (hsmulRight R z b) = hsmulRight R (UniversalFODC.val R A z) b := by
  rw [hsmulRight_def]; rfl

/-- Canonical `(A, A)`-Hom-bimodule structure on `UniversalFODC R A`. -/
instance instHomBimoduleUniversalFODC : HomBimodule R A A (UniversalFODC R A) where
  hsmul_assoc a z b := UniversalFODC.val_injective (by simp [hsmul_assoc_apply])

/-- The `(A, A)`-Hom-subbimodule `Ω¹(A)` spanned by `(a · db) · c` equals `ker m_A`. -/
theorem span_bimul_univDiff₀_eq_ker : Submodule.span R {ω : TensorSquareBimodule R A |
      ∃ a b c : A, ω = hsmulRight R (hsmulLeft R a (univDiff₀ R A b)) c} =
    LinearMap.ker (tensorSquareMul R A) := by
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨a, b, c, h⟩ ↦ h ▸
      (instIsHomSubbimoduleKerTensorSquareMul (R := R) (A := A)).hsmulRight_mem'
        (tensorSquareMul_hsmulLeft_univDiff₀ a b) c) ?_
  rw [← span_hsmulLeft_univDiff₀_eq_ker, Submodule.span_le]; rintro _ ⟨a, b, rfl⟩
  have h := Submodule.subset_span (R := R) (M := TensorSquareBimodule R A)
    (s := {ω | ∃ a b c : A, ω = hsmulRight R (hsmulLeft R a (univDiff₀ R A b)) c})
    ⟨twistInv (R := R) a, twistInv (R := R) b, one (R := R) (A := A), rfl⟩
  rwa [hsmulRight_one, isHomMap_univDiff₀.map_twistInv, twistInv_hsmulLeft, twist_twistInv] at h

/-- Universal first-order differential calculus `HomFODC R A (UniversalFODC R A)` (`main.tex:209`).
-/
instance instHomFODCUniversalFODC : HomFODC R A (UniversalFODC R A) :=
  let d₀ : A →ₗ[R] UniversalFODC R A :=
    (univDiff₀ R A).codRestrict (LinearMap.ker (tensorSquareMul R A)) tensorSquareMul_univDiff₀
  have hd₀ (c : A) : UniversalFODC.val R A (d₀ c) = univDiff₀ R A c := rfl
  { diff := d₀
    diff_hmul := fun _ _ ↦ UniversalFODC.val_injective (by simp [hd₀, univDiff₀_hmul])
    diff_twist := fun a ↦ UniversalFODC.val_injective (by
      rw [hd₀, UniversalFODC.val_twist, hd₀]; exact isHomMap_univDiff₀.map_twist a)
    span_eq_top := by
      rw [eq_top_iff]; intro u _
      have hS : LinearMap.ker (tensorSquareMul R A) ≤ (Submodule.span R {w : UniversalFODC R A |
          ∃ a b c : A, w = hsmulRight R (hsmulLeft R a (d₀ b)) c}).map (UniversalFODC.val R A) := by
        rw [← span_bimul_univDiff₀_eq_ker, Submodule.span_le]; rintro _ ⟨a, b, c, rfl⟩
        exact ⟨hsmulRight R (hsmulLeft R a (d₀ b)) c, Submodule.subset_span ⟨a, b, c, rfl⟩,
          by simp [hd₀]⟩
      rcases hS u.2 with ⟨v, hv, hvw⟩; exact (UniversalFODC.val_injective hvw) ▸ hv }

@[simp] theorem UniversalFODC.val_diff (a : A) :
    UniversalFODC.val R A (diff (R := R) (Γ := UniversalFODC R A) a) = univDiff₀ R A a := rfl

@[simp] theorem universalFODC_hsmulLeft_apply (a b c : A) :
    hsmulLeft R a (hsmulLeft R b (diff (R := R) (Γ := UniversalFODC R A) c)) =
      hsmulLeft R (hmul R (twistInv (R := R) a) b)
        (diff (R := R) (Γ := UniversalFODC R A) (twist (R := R) c)) := by
  rw [hsmulLeft_hsmulLeft, diff_twist_apply]

theorem universalFODC_hsmulRight_apply (a b c : A) :
    hsmulRight R (hsmulLeft R a (diff (R := R) (Γ := UniversalFODC R A) b)) c =
      hsmulLeft R (twist (R := R) a)
          (diff (R := R) (Γ := UniversalFODC R A) (hmul R b (twistInv (R := R) c))) -
        hsmulLeft R (hmul R a b) (diff (R := R) (Γ := UniversalFODC R A) c) :=
  hsmulRight_hsmulLeft_diff (R := R) (A := A) (Γ := UniversalFODC R A) a b c
end TensorSquareHomAlg
end TensorSquareSection

section AugQuotSection
variable (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]

instance instIsHomSubmoduleSpanOne :
    IsHomSubmodule R (Submodule.span R {one (R := R) (A := A)}) where
  twist_mem' _ hx := by
    rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨r, by simp⟩
  twistInv_mem' _ hx := by
    rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨r, by simp [map_smul, twistInv_one]⟩

/-- The quotient Hom-module `Ā = A ⧸ R·1_A` (`main.tex:211`). -/
@[expose] def AugQuot : Type _ := A ⧸ Submodule.span R {one (R := R) (A := A)}
instance instAddCommGroupAugQuot : AddCommGroup (AugQuot R A) :=
  inferInstanceAs (AddCommGroup (A ⧸ Submodule.span R {one (R := R) (A := A)}))
instance instModuleAugQuot : Module R (AugQuot R A) :=
  inferInstanceAs (Module R (A ⧸ Submodule.span R {one (R := R) (A := A)}))
instance instHomModuleAugQuot : HomModule R (AugQuot R A) :=
  inferInstanceAs (HomModule R (A ⧸ Submodule.span R {one (R := R) (A := A)}))
/-- Canonical quotient projection `a ↦ ā : A →ₗ[R] AugQuot R A`. -/
@[expose] def augMk : A →ₗ[R] AugQuot R A := (Submodule.span R {one (R := R) (A := A)}).mkQ

variable {R A}
@[simp] theorem augMk_one : augMk R A (one (R := R) (A := A)) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span rfl)
@[simp] theorem augMk_twist (a : A) :
    augMk R A (twist (R := R) a) = twist (R := R) (augMk R A a) := (isHomMap_mkQ _).map_twist a
@[simp] theorem augMk_twistInv (a : A) : augMk R A (twistInv (R := R) a) =
    twistInv (R := R) (augMk R A a) := (isHomMap_mkQ _).map_twistInv a
theorem augMk_surjective : Function.Surjective (augMk R A) := Submodule.mkQ_surjective _
theorem isHomMap_augMk : IsHomMap (augMk R A) := isHomMap_mkQ _

variable (R A) in
private def omegaOneToSquare : (A ⊗[R] AugQuot R A) →ₗ[R] TensorSquareBimodule R A :=
  TensorProduct.lift <| LinearMap.flip <| (Submodule.span R {one (R := R) (A := A)}).liftQ
    (LinearMap.flip (LinearMap.mk₂ R (fun a₀ a₁ ↦ hsmulLeft R a₀ (univDiff₀ R A a₁))
      (fun _ _ _ ↦ add_hsmulLeft _ _ _) (fun _ _ _ ↦ smul_hsmulLeft _ _ _)
      (fun _ _ _ ↦ by rw [map_add, hsmulLeft_add]) (fun _ _ _ ↦ by rw [map_smul, hsmulLeft_smul])))
    fun _ hx ↦ by rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩; ext a₀; simp

private lemma omegaOneToSquare_tmul (a₀ a₁ : A) :
    omegaOneToSquare R A (a₀ ⊗ₜ[R] augMk R A a₁) = hsmulLeft R a₀ (univDiff₀ R A a₁) := rfl

private lemma omegaOneToSquare_comp_inv_on_ker (z : UniversalFODC R A) :
    omegaOneToSquare R A (TensorProduct.map LinearMap.id (augMk R A)
      (TensorSquareBimodule.toTensor R A (UniversalFODC.val R A z))) =
      UniversalFODC.val R A z := by
  rcases z with ⟨w, hw⟩; change omegaOneToSquare R A (TensorProduct.map LinearMap.id (augMk R A)
    (TensorSquareBimodule.toTensor R A w)) = w
  change w ∈ LinearMap.ker (tensorSquareMul R A) at hw; rw [← span_hsmulLeft_univDiff₀_eq_ker] at hw
  induction hw using Submodule.span_induction with
  | mem _ hx => rcases hx with ⟨a₀, a₁, rfl⟩; simp [hsmulLeft_univDiff₀, omegaOneToSquare_tmul]
  | zero => simp
  | add _ _ _ _ hx' hy' => simp only [map_add, hx', hy']
  | smul r _ _ hx' => simp only [map_smul, hx']

variable (R A) in
/-- Canonical `(A, A)`-Hom-bimodule isomorphism `A ⊗[R] Ā ≃ₗ[R] UniversalFODC R A` sending
`a₀ ⊗ₜ ā₁ ↦ a₀ · d(a₁)` (`main.tex:211-213`). -/
noncomputable def omegaOneEquiv : (A ⊗[R] AugQuot R A) ≃ₗ[R] UniversalFODC R A :=
  LinearEquiv.ofLinearMap
    ((omegaOneToSquare R A).codRestrict (LinearMap.ker (tensorSquareMul R A)) fun z ↦
      TensorProduct.inductionOn z (fun a₀ x ↦ Quotient.inductionOn' x fun a₁ ↦
        tensorSquareMul_hsmulLeft_univDiff₀ a₀ a₁)
        fun _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    ((TensorProduct.map LinearMap.id (augMk R A)).comp
      ((TensorSquareBimodule.toTensor R A).toLinearMap.comp (UniversalFODC.val R A)))
    (LinearMap.ext fun z ↦ UniversalFODC.val_injective (omegaOneToSquare_comp_inv_on_ker z))
    (TensorProduct.ext' fun a₀ x ↦ Quotient.inductionOn' x fun a₁ ↦ by
      change TensorProduct.map LinearMap.id (augMk R A) (TensorSquareBimodule.toTensor R A
        (hsmulLeft R a₀ (univDiff₀ R A a₁))) = a₀ ⊗ₜ[R] augMk R A a₁
      simp [hsmulLeft_univDiff₀])

@[simp] theorem omegaOneEquiv_tmul (a₀ a₁ : A) : omegaOneEquiv R A (a₀ ⊗ₜ[R] augMk R A a₁) =
    hsmulLeft R a₀ (diff (R := R) (Γ := UniversalFODC R A) a₁) :=
  UniversalFODC.val_injective (by
    change omegaOneToSquare R A (a₀ ⊗ₜ[R] augMk R A a₁) = UniversalFODC.val R A _
    rw [omegaOneToSquare_tmul, UniversalFODC.val_hsmulLeft, UniversalFODC.val_diff])

@[simp] theorem omegaOneEquiv_symm_hsmulLeft_diff (a₀ a₁ : A) :
    (omegaOneEquiv R A).symm (hsmulLeft R a₀ (diff (R := R) (Γ := UniversalFODC R A) a₁)) =
      a₀ ⊗ₜ[R] augMk R A a₁ :=
  (omegaOneEquiv R A).symm_apply_eq.mpr (omegaOneEquiv_tmul a₀ a₁).symm

/-- `omegaOneEquiv` is Hom-linear `(A ⊗[R] Ā, α ⊗ ᾱ) ≃ (Ω¹(A), (α ⊗ α)|_{ker m_A})`. -/
theorem isHomMap_omegaOneEquiv : IsHomMap (omegaOneEquiv R A).toLinearMap :=
  (isHomMap_iff _).mpr fun z ↦ TensorProduct.inductionOn z
    (fun a₀ x ↦ Quotient.inductionOn' x fun a₁ ↦ by
      change omegaOneEquiv R A (twist (R := R) (a₀ ⊗ₜ[R] augMk R A a₁)) =
        twist (R := R) (omegaOneEquiv R A (a₀ ⊗ₜ[R] augMk R A a₁))
      rw [twist_tmul, ← augMk_twist, omegaOneEquiv_tmul, omegaOneEquiv_tmul, diff_twist_apply,
        twist_hsmulLeft])
    fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]

private lemma omegaOneEquiv_symm_map_twist (z : UniversalFODC R A) :
    (omegaOneEquiv R A).symm (twist (R := R) z) =
      twist (R := R) ((omegaOneEquiv R A).symm z) := by
  apply (omegaOneEquiv R A).injective
  have htw : (omegaOneEquiv R A) (twist (R := R) ((omegaOneEquiv R A).symm z)) =
      twist (R := R) ((omegaOneEquiv R A) ((omegaOneEquiv R A).symm z)) :=
    (isHomMap_iff _).mp isHomMap_omegaOneEquiv ((omegaOneEquiv R A).symm z)
  rw [LinearEquiv.apply_symm_apply] at htw ⊢; exact htw.symm
end AugQuotSection

end Papers.arxiv_1905_10639

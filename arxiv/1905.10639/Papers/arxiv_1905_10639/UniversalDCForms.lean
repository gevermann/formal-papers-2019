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

public import Papers.arxiv_1905_10639.UniversalDC
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Higher-Degree Universal Differential Forms `Ω^n(A)`

Middle part of Section 3 ("Universal Differential Calculus of a Monoidal Hom-Algebra") of Serkan
Karaçuha, *Covariant Differential Calculus Over Monoidal Hom-Hopf Algebras* (`arXiv:1905.10639v1`),
over any commutative ring `R`.

## Source correspondence

- `main.tex` (`arXiv:1905.10639v1`), Section 3 (lines 211–251):
  - Right-associated bar powers & homogeneous forms `Ω^n(A)` (lines 211–233): `BarPower`,
    `barTuple`, `OmegaDeg`, `omegaMonomial`, `omegaOneEquivDeg`, `omegaOneFODCEquiv`,
    `isHomBilinear_omegaOneEquiv`, `isHomBilinear_omegaOneFODCEquiv`, and the balanced tensor
    identification `(A ⊗ Ā) ⊗_A Ω^n(A) ≃ₗ[R] Ω^{n+1}(A)` (`balancedTensorOmegaEquiv`,
    `isHomBilinear_balancedTensorOmegaEquiv`).
  - Exterior differential `d : Ω^n(A) → Ω^{n+1}(A)` and `d² = 0` (eq. 3.1, lines 234–242):
    `diffDeg`, `isHomMap_diffDeg`, `diffDeg_diffDeg`, `diffDeg_comp_diffDeg`.
  - Left/right `(A, α)`-Hom-bimodule structure on `Ω^n(A)` and `A ⊗ Ā` (lines 243–251):
    `leftActDeg`, `appendBar`, `appendOmega`, `rightActDeg`, `instHomBimoduleOmegaDeg`,
    `instHomBimoduleAugQuotTensor`, `hsmulRight_omegaMonomial_zero`,
    `hsmulRight_omegaMonomial_one`.
  - Graded Hom-multiplication (eq. 3.2), graded Leibniz rule, `UniversalDC`, eq. (3.3), explicit
    `n ≥ 2` right-action formulas on `Ω^n(A)`, and universality of `Ω(A)` (lines 252–372) continue
    in `Papers.arxiv_1905_10639.UniversalDCEnvelope`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1905_10639

open MonoidalHom
open scoped TensorProduct DirectSum

/-! ### 1. Right-associated bar tensor powers `BarPower` -/

/-- Bundled `HomModule R` fiber used to define recursive tensor powers cleanly. -/
abbrev BarPowerFiber (R : Type*) [CommRing R] : Type _ :=
  PSigma fun (M : Type _) ↦ PSigma fun (g : AddCommGroup M) ↦
    PSigma fun (m : @Module R M _ g.toAddCommMonoid) ↦ @HomModule R _ M g m

/-- Recursive step constructing the `n`-th right-associated bar power `BarPower R A n`. -/
@[expose] def barPowerStep (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A]
    [MonoidalHomAlgebra R A] : ℕ → BarPowerFiber R
  | 0 => ⟨AugQuot R A, inferInstance, inferInstance, inferInstance⟩
  | n + 1 =>
    let ih := barPowerStep R A n
    let _ := ih.2.1; let _ := ih.2.2.1; let _ := ih.2.2.2
    ⟨AugQuot R A ⊗[R] ih.1, inferInstance, inferInstance, inferInstance⟩

section BarPowerDef
variable (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]

/-- Right-associated bar tensor power `BarPower R A n` of length `n + 1`:
`BarPower R A 0 = AugQuot R A` and `BarPower R A (n + 1) = AugQuot R A ⊗[R] BarPower R A n`. -/
abbrev BarPower (n : ℕ) : Type _ := (barPowerStep R A n).1

instance instAddCommGroupBarPower (n : ℕ) : AddCommGroup (BarPower R A n) :=
  (barPowerStep R A n).2.1

instance instModuleBarPower (n : ℕ) : Module R (BarPower R A n) :=
  (barPowerStep R A n).2.2.1

instance instHomModuleBarPower (n : ℕ) : HomModule R (BarPower R A n) :=
  (barPowerStep R A n).2.2.2

/-- Canonical `R`-linear equivalence `AugQuot R A ≃ₗ[R] BarPower R A 0`. -/
@[expose] def barZero : AugQuot R A ≃ₗ[R] BarPower R A 0 := LinearEquiv.refl R _

/-- Canonical `R`-linear equivalence
`(AugQuot R A ⊗[R] BarPower R A k) ≃ₗ[R] BarPower R A (k + 1)`. -/
@[expose] def barSucc (k : ℕ) : (AugQuot R A ⊗[R] BarPower R A k) ≃ₗ[R] BarPower R A (k + 1) :=
  LinearEquiv.refl R _

/-- Right-associated bar tuple `ā₀ ⊗ₜ (ā₁ ⊗ₜ (⋯ ⊗ₜ ā_k))` in `BarPower R A k`. -/
@[expose] def barTuple : ∀ (k : ℕ), (Fin (k + 1) → A) → BarPower R A k
  | 0, a => barZero R A (augMk R A (a 0))
  | k + 1, a => barSucc R A k (augMk R A (a 0) ⊗ₜ[R] barTuple k (Fin.tail a))

variable {R A}

@[simp] theorem twist_barZero (q : AugQuot R A) :
    twist (R := R) (barZero R A q) = barZero R A (twist (R := R) q) := rfl

@[simp] theorem twistInv_barZero (q : AugQuot R A) :
    twistInv (R := R) (barZero R A q) = barZero R A (twistInv (R := R) q) := rfl

@[simp] theorem twist_barSucc (k : ℕ) (z : AugQuot R A ⊗[R] BarPower R A k) :
    twist (R := R) (barSucc R A k z) = barSucc R A k (twist (R := R) z) := rfl

@[simp] theorem twistInv_barSucc (k : ℕ) (z : AugQuot R A ⊗[R] BarPower R A k) :
    twistInv (R := R) (barSucc R A k z) = barSucc R A k (twistInv (R := R) z) := rfl

@[elab_as_elim]
theorem BarPower.induction_on_succ {k : ℕ} {motive : BarPower R A (k + 1) → Prop}
    (x : BarPower R A (k + 1))
    (tmul : ∀ (q : AugQuot R A) (w : BarPower R A k), motive (barSucc R A k (q ⊗ₜ[R] w)))
    (add : ∀ x y : BarPower R A (k + 1), motive x → motive y → motive (x + y)) : motive x :=
  TensorProduct.inductionOn (motive := fun z ↦ motive (barSucc R A k z))
    ((barSucc R A k).symm x) tmul add

@[simp] theorem barTuple_zero (a : Fin 1 → A) :
    barTuple R A 0 a = barZero R A (augMk R A (a 0)) := rfl

@[simp] theorem barTuple_succ (k : ℕ) (a : Fin (k + 2) → A) :
    barTuple R A (k + 1) a = barSucc R A k (augMk R A (a 0) ⊗ₜ[R] barTuple R A k (Fin.tail a)) :=
  rfl

theorem twist_barTuple : ∀ (k : ℕ) (a : Fin (k + 1) → A),
    twist (R := R) (barTuple R A k a) = barTuple R A k (twist (R := R) ∘ a)
  | 0, a => by rw [barTuple_zero, barTuple_zero, twist_barZero, ← augMk_twist]; rfl
  | k + 1, a => by
    rw [barTuple_succ, barTuple_succ, twist_barSucc, twist_tmul, ← augMk_twist,
      twist_barTuple k (Fin.tail a)]; rfl

theorem twistInv_barTuple : ∀ (k : ℕ) (a : Fin (k + 1) → A),
    twistInv (R := R) (barTuple R A k a) = barTuple R A k (twistInv (R := R) ∘ a)
  | 0, a => by rw [barTuple_zero, barTuple_zero, twistInv_barZero, ← augMk_twistInv]; rfl
  | k + 1, a => by
    rw [barTuple_succ, barTuple_succ, twistInv_barSucc, twistInv_tmul, ← augMk_twistInv,
      twistInv_barTuple k (Fin.tail a)]; rfl

/-- The bar tuples `barTuple R A k` linearly span `BarPower R A k` over `R`. -/
theorem span_range_barTuple : ∀ (k : ℕ), Submodule.span R (Set.range (barTuple R A k)) = ⊤
  | 0 => Submodule.eq_top_iff'.mpr fun x ↦ by
    rcases augMk_surjective ((barZero R A).symm x) with ⟨a, ha⟩
    have hx : x = barZero R A (augMk R A a) := by
      simpa using (congrArg (barZero R A) ha).symm
    rw [hx]; exact Submodule.subset_span ⟨fun _ ↦ a, rfl⟩
  | k + 1 => Submodule.eq_top_iff'.mpr fun x ↦ by
    induction x using BarPower.induction_on_succ with
    | tmul q w =>
      rcases augMk_surjective q with ⟨a₀, rfl⟩
      have hw : w ∈ Submodule.span R (Set.range (barTuple R A k)) := by
        rw [span_range_barTuple k]; trivial
      induction hw using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨t, rfl⟩
        exact Submodule.subset_span ⟨Fin.cons a₀ t, by rw [barTuple_succ]; simp⟩
      | zero => rw [TensorProduct.tmul_zero, map_zero]; exact zero_mem _
      | add _ _ _ _ hx hy => rw [TensorProduct.tmul_add, map_add]; exact add_mem hx hy
      | smul r _ _ hx =>
        rw [TensorProduct.tmul_smul, map_smul]
        exact Submodule.smul_mem _ r hx
    | add _ _ hx hy => exact add_mem hx hy

end BarPowerDef

/-! ### 2. Homogeneous universal forms `OmegaDeg` and exterior differential `diffDeg` -/

section OmegaDegDef
variable (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]

/-- Homogeneous degree-`n` universal differential forms `Ω^n(A)`:
`OmegaDeg R A 0 = A` and `OmegaDeg R A (n + 1) = A ⊗[R] BarPower R A n` (`main.tex:220`). -/
@[expose] def OmegaDeg : ℕ → Type _
  | 0 => A
  | n + 1 => A ⊗[R] BarPower R A n

instance instAddCommGroupOmegaDeg : ∀ (n : ℕ), AddCommGroup (OmegaDeg R A n)
  | 0 => inferInstanceAs (AddCommGroup A)
  | n + 1 => inferInstanceAs (AddCommGroup (A ⊗[R] BarPower R A n))

instance instModuleOmegaDeg : ∀ (n : ℕ), Module R (OmegaDeg R A n)
  | 0 => inferInstanceAs (Module R A)
  | n + 1 => inferInstanceAs (Module R (A ⊗[R] BarPower R A n))

instance instHomModuleOmegaDeg : ∀ (n : ℕ), HomModule R (OmegaDeg R A n)
  | 0 => inferInstanceAs (HomModule R A)
  | n + 1 => inferInstanceAs (HomModule R (A ⊗[R] BarPower R A n))

/-- Canonical `R`-linear equivalence `A ≃ₗ[R] OmegaDeg R A 0`. -/
@[expose] def omegaZero : A ≃ₗ[R] OmegaDeg R A 0 := LinearEquiv.refl R _

/-- Canonical `R`-linear equivalence `(A ⊗[R] BarPower R A k) ≃ₗ[R] OmegaDeg R A (k + 1)`. -/
@[expose] def omegaSucc (k : ℕ) : (A ⊗[R] BarPower R A k) ≃ₗ[R] OmegaDeg R A (k + 1) :=
  LinearEquiv.refl R _

/-- Right-associated universal form monomial `a₀ ⊗ₜ (ā₁ ⊗ₜ (⋯ ⊗ₜ ā_n))` in `OmegaDeg R A n`. -/
@[expose] def omegaMonomial : ∀ (n : ℕ), (Fin (n + 1) → A) → OmegaDeg R A n
  | 0, a => omegaZero R A (a 0)
  | k + 1, a => omegaSucc R A k (a 0 ⊗ₜ[R] barTuple R A k (Fin.tail a))

/-- Canonical `R`-linear identification `(A ⊗[R] AugQuot R A) ≃ₗ[R] OmegaDeg R A 1`. -/
@[expose] def omegaOneEquivDeg : (A ⊗[R] AugQuot R A) ≃ₗ[R] OmegaDeg R A 1 :=
  LinearEquiv.refl R _

/-- Canonical `R`-linear isomorphism `OmegaDeg R A 1 ≃ₗ[R] UniversalFODC R A`. -/
noncomputable def omegaOneFODCEquiv : OmegaDeg R A 1 ≃ₗ[R] UniversalFODC R A :=
  (omegaOneEquivDeg R A).symm.trans (omegaOneEquiv R A)

variable {R A}

@[simp] theorem twist_omegaZero (a : A) :
    twist (R := R) (omegaZero R A a) = omegaZero R A (twist (R := R) a) := rfl

@[simp] theorem twistInv_omegaZero (a : A) :
    twistInv (R := R) (omegaZero R A a) = omegaZero R A (twistInv (R := R) a) := rfl

@[simp] theorem twist_omegaSucc (k : ℕ) (z : A ⊗[R] BarPower R A k) :
    twist (R := R) (omegaSucc R A k z) = omegaSucc R A k (twist (R := R) z) := rfl

@[simp] theorem twistInv_omegaSucc (k : ℕ) (z : A ⊗[R] BarPower R A k) :
    twistInv (R := R) (omegaSucc R A k z) = omegaSucc R A k (twistInv (R := R) z) := rfl

@[elab_as_elim]
theorem OmegaDeg.induction_on_succ {k : ℕ} {motive : OmegaDeg R A (k + 1) → Prop}
    (x : OmegaDeg R A (k + 1))
    (tmul : ∀ (a₀ : A) (w : BarPower R A k), motive (omegaSucc R A k (a₀ ⊗ₜ[R] w)))
    (add : ∀ x y : OmegaDeg R A (k + 1), motive x → motive y → motive (x + y)) : motive x :=
  TensorProduct.inductionOn (motive := fun z ↦ motive (omegaSucc R A k z))
    ((omegaSucc R A k).symm x) tmul add

@[simp] theorem omegaMonomial_zero (a : Fin 1 → A) :
    omegaMonomial R A 0 a = omegaZero R A (a 0) := rfl

@[simp] theorem omegaMonomial_succ (k : ℕ) (a : Fin (k + 2) → A) :
    omegaMonomial R A (k + 1) a = omegaSucc R A k (a 0 ⊗ₜ[R] barTuple R A k (Fin.tail a)) := rfl

@[simp] theorem omegaOneEquivDeg_tmul (a₀ : A) (q : AugQuot R A) :
    omegaOneEquivDeg R A (a₀ ⊗ₜ[R] q) = omegaSucc R A 0 (a₀ ⊗ₜ[R] barZero R A q) := rfl

@[simp] theorem omegaOneFODCEquiv_tmul (a₀ a₁ : A) :
    omegaOneFODCEquiv R A (omegaSucc R A 0 (a₀ ⊗ₜ[R] barZero R A (augMk R A a₁))) =
      hsmulLeft R a₀ (diff (R := R) (Γ := UniversalFODC R A) a₁) :=
  omegaOneEquiv_tmul a₀ a₁

theorem twist_omegaMonomial : ∀ (n : ℕ) (a : Fin (n + 1) → A),
    twist (R := R) (omegaMonomial R A n a) = omegaMonomial R A n (twist (R := R) ∘ a)
  | 0, _ => rfl
  | k + 1, a => by
    rw [omegaMonomial_succ, omegaMonomial_succ, twist_omegaSucc, twist_tmul, twist_barTuple]; rfl

theorem twistInv_omegaMonomial : ∀ (n : ℕ) (a : Fin (n + 1) → A),
    twistInv (R := R) (omegaMonomial R A n a) = omegaMonomial R A n (twistInv (R := R) ∘ a)
  | 0, _ => rfl
  | k + 1, a => by
    rw [omegaMonomial_succ, omegaMonomial_succ, twistInv_omegaSucc, twistInv_tmul,
      twistInv_barTuple]; rfl

/-- The monomials `omegaMonomial R A n` linearly span `OmegaDeg R A n` over `R`. -/
theorem span_range_omegaMonomial : ∀ (n : ℕ), Submodule.span R (Set.range (omegaMonomial R A n)) = ⊤
  | 0 => Submodule.eq_top_iff'.mpr fun x ↦
      Submodule.subset_span ⟨fun _ ↦ (omegaZero R A).symm x, rfl⟩
  | k + 1 => Submodule.eq_top_iff'.mpr fun x ↦ by
    induction x using OmegaDeg.induction_on_succ with
    | tmul a₀ w =>
      have hw : w ∈ Submodule.span R (Set.range (barTuple R A k)) := by
        rw [span_range_barTuple k]; trivial
      induction hw using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨t, rfl⟩
        exact Submodule.subset_span ⟨Fin.cons a₀ t, by rw [omegaMonomial_succ]; simp⟩
      | zero => rw [TensorProduct.tmul_zero, map_zero]; exact zero_mem _
      | add _ _ _ _ hx hy => rw [TensorProduct.tmul_add, map_add]; exact add_mem hx hy
      | smul r _ _ hx =>
        rw [TensorProduct.tmul_smul, map_smul]
        exact Submodule.smul_mem _ r hx
    | add _ _ hx hy => exact add_mem hx hy

variable (R A) in
/-- Exterior differential `d : Ω^n(A) →ₗ[R] Ω^{n+1}(A)` (`main.tex:236-237`, eq. 3.1):
`a₀ ↦ 1 ⊗ₜ ā₀'`, `a₀ ⊗ₜ w ↦ 1 ⊗ₜ (ā₀' ⊗ₜ α⁻¹(w))` where `a₀' = α⁻¹(a₀)`. -/
def diffDeg : ∀ (n : ℕ), OmegaDeg R A n →ₗ[R] OmegaDeg R A (n + 1)
  | 0 => (omegaSucc R A 0).toLinearMap.comp
      ((TensorProduct.mk R A (BarPower R A 0) (one (R := R) (A := A))).comp
        ((barZero R A).toLinearMap.comp
          ((augMk R A).comp
            ((twistInv (R := R) (M := A)).toLinearMap.comp (omegaZero R A).symm.toLinearMap))))
  | k + 1 => (TensorProduct.lift <| LinearMap.mk₂ R
      (fun (a₀ : A) (w : BarPower R A k) ↦ omegaSucc R A (k + 1) (one (R := R) (A := A) ⊗ₜ[R]
        barSucc R A k (augMk R A (twistInv (R := R) a₀) ⊗ₜ[R] twistInv (R := R) w)))
      (fun a₁ a₂ w ↦ by
        rw [map_add, map_add, TensorProduct.add_tmul, map_add, TensorProduct.tmul_add, map_add])
      (fun r a₀ w ↦ by
        rw [map_smul, map_smul, ← TensorProduct.smul_tmul', map_smul, TensorProduct.tmul_smul,
          map_smul])
      (fun a₀ w₁ w₂ ↦ by
        rw [map_add, TensorProduct.tmul_add, map_add, TensorProduct.tmul_add, map_add])
      (fun r a₀ w ↦ by
        rw [map_smul, TensorProduct.tmul_smul, map_smul, TensorProduct.tmul_smul, map_smul])).comp
      (omegaSucc R A k).symm.toLinearMap

@[simp] theorem diffDeg_zero (a₀ : A) :
    diffDeg R A 0 (omegaZero R A a₀) = omegaSucc R A 0
      (one (R := R) (A := A) ⊗ₜ[R] barZero R A (augMk R A (twistInv (R := R) a₀))) := by rfl

@[simp] theorem diffDeg_succ_tmul (k : ℕ) (a₀ : A) (w : BarPower R A k) :
    diffDeg R A (k + 1) (omegaSucc R A k (a₀ ⊗ₜ[R] w)) = omegaSucc R A (k + 1)
      (one (R := R) (A := A) ⊗ₜ[R]
        barSucc R A k (augMk R A (twistInv (R := R) a₀) ⊗ₜ[R] twistInv (R := R) w)) := by rfl

theorem diffDeg_omegaMonomial : ∀ (n : ℕ) (a : Fin (n + 1) → A),
    diffDeg R A n (omegaMonomial R A n a) =
      omegaMonomial R A (n + 1) (Fin.cons (one (R := R) (A := A)) (twistInv (R := R) ∘ a))
  | 0, a => by rw [omegaMonomial_zero, diffDeg_zero, omegaMonomial_succ, barTuple_zero]; rfl
  | k + 1, a => by
    rw [omegaMonomial_succ, diffDeg_succ_tmul, twistInv_barTuple, omegaMonomial_succ,
      Fin.cons_zero, Fin.tail_cons, barTuple_succ]; rfl

/-- The exterior differential `diffDeg R A n` commutes with `twist`. -/
theorem isHomMap_diffDeg : ∀ (n : ℕ), IsHomMap (diffDeg R A n)
  | 0 => (isHomMap_iff _).mpr fun x ↦ by
    have hx : x = omegaZero R A ((omegaZero R A).symm x) := rfl
    rw [hx, twist_omegaZero, diffDeg_zero, diffDeg_zero, twist_omegaSucc, twist_tmul, twist_one,
      twist_barZero, ← augMk_twist, twist_twistInv, twistInv_twist]
  | k + 1 => (isHomMap_iff _).mpr fun x ↦ by
    induction x using OmegaDeg.induction_on_succ with
    | tmul a₀ w =>
      rw [twist_omegaSucc, twist_tmul, diffDeg_succ_tmul, diffDeg_succ_tmul, twist_omegaSucc,
        twist_tmul, twist_one, twist_barSucc, twist_tmul, ← augMk_twist, twist_twistInv,
        twistInv_twist, twist_twistInv, twistInv_twist]
    | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

@[simp] theorem diffDeg_twist (n : ℕ) (x : OmegaDeg R A n) :
    diffDeg R A n (twist (R := R) x) = twist (R := R) (diffDeg R A n x) :=
  (isHomMap_diffDeg n).map_twist x

@[simp] theorem diffDeg_twistInv (n : ℕ) (x : OmegaDeg R A n) :
    diffDeg R A n (twistInv (R := R) x) = twistInv (R := R) (diffDeg R A n x) :=
  (isHomMap_diffDeg n).map_twistInv x

/-- Nilpotency `d² = 0` on `OmegaDeg R A n` (`main.tex:239`). -/
@[simp] theorem diffDeg_diffDeg : ∀ (n : ℕ) (x : OmegaDeg R A n),
    diffDeg R A (n + 1) (diffDeg R A n x) = 0
  | 0, x => by
    have hx : x = omegaZero R A ((omegaZero R A).symm x) := rfl
    rw [hx, diffDeg_zero, diffDeg_succ_tmul, twistInv_one, augMk_one, TensorProduct.zero_tmul,
      map_zero, TensorProduct.tmul_zero, map_zero]
  | k + 1, x => by
    induction x using OmegaDeg.induction_on_succ with
    | tmul a₀ w =>
      rw [diffDeg_succ_tmul, diffDeg_succ_tmul, twistInv_one, augMk_one, TensorProduct.zero_tmul,
        map_zero, TensorProduct.tmul_zero, map_zero]
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- Nilpotency `d ∘ d = 0` as a linear map composition. -/
theorem diffDeg_comp_diffDeg (n : ℕ) :
    (diffDeg R A (n + 1)).comp (diffDeg R A n) = 0 :=
  LinearMap.ext (diffDeg_diffDeg n)

end OmegaDegDef

/-! ### 3. `(A, A)`-Hom-bimodule structure on `OmegaDeg R A n` -/

section HomBimoduleOmega
variable (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]

/-- Left `A`-action on `OmegaDeg R A n` (`main.tex:245-246`): `hmul` for `n = 0`, and
`b · (a₀ ⊗ₜ w) = (α⁻¹(b) a₀) ⊗ₜ α(w)` for `n ≥ 1`. -/
def leftActDeg : ∀ (n : ℕ), (A ⊗[R] OmegaDeg R A n) →ₗ[R] OmegaDeg R A n
  | 0 => (omegaZero R A).toLinearMap.comp
      ((mul (R := R) (A := A)).comp
        (TensorProduct.map LinearMap.id (omegaZero R A).symm.toLinearMap))
  | k + 1 =>
    let step : A →ₗ[R] (A ⊗[R] BarPower R A k) →ₗ[R] OmegaDeg R A (k + 1) :=
      { toFun := fun b ↦ (omegaSucc R A k).toLinearMap.comp
          (TensorProduct.map (TensorProduct.curry (mul (R := R) (A := A)) (twistInv (R := R) b))
            (twist (R := R) (M := BarPower R A k)).toLinearMap)
        map_add' := fun b₁ b₂ ↦ TensorProduct.ext' fun a₀ w ↦ by
          simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
            TensorProduct.curry_apply, LinearEquiv.coe_coe, map_add, TensorProduct.add_tmul]
        map_smul' := fun r b ↦ TensorProduct.ext' fun a₀ w ↦ by
          simp only [LinearMap.comp_apply, LinearMap.smul_apply, TensorProduct.map_tmul,
            TensorProduct.curry_apply, LinearEquiv.coe_coe, RingHom.id_apply, map_smul,
            ← TensorProduct.smul_tmul'] }
    TensorProduct.lift <|
      (LinearMap.lcomp R (OmegaDeg R A (k + 1)) (omegaSucc R A k).symm.toLinearMap).comp step

variable {R A}

@[simp] theorem leftActDeg_zero_tmul (b a : A) :
    leftActDeg R A 0 (b ⊗ₜ[R] omegaZero R A a) = omegaZero R A (hmul R b a) := by rfl

@[simp] theorem leftActDeg_succ_tmul (k : ℕ) (b a₀ : A) (w : BarPower R A k) :
    leftActDeg R A (k + 1) (b ⊗ₜ[R] omegaSucc R A k (a₀ ⊗ₜ[R] w)) =
      omegaSucc R A k (hmul R (twistInv (R := R) b) a₀ ⊗ₜ[R] twist (R := R) w) := by rfl

instance instHomLeftModuleOmegaDeg : ∀ (n : ℕ), HomLeftModule R A (OmegaDeg R A n)
  | 0 => inferInstanceAs (HomLeftModule R A A)
  | k + 1 =>
    { hlact := leftActDeg R A (k + 1)
      hlact_twist := fun b x ↦ by
        induction x using OmegaDeg.induction_on_succ with
        | tmul a₀ w =>
          rw [twist_omegaSucc, twist_tmul, leftActDeg_succ_tmul, leftActDeg_succ_tmul,
            twist_omegaSucc, twist_tmul, twistInv_twist, ← hmul_twist, twist_twistInv]
        | add _ _ hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
      hom_mul_hlact := fun a b x ↦ by
        induction x using OmegaDeg.induction_on_succ with
        | tmul a₀ w =>
          rw [twist_omegaSucc, twist_tmul, leftActDeg_succ_tmul, leftActDeg_succ_tmul,
            leftActDeg_succ_tmul, twistInv_twist, ← hmul_twistInv, hom_assoc_right]
        | add _ _ hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
      one_hlact := fun x ↦ by
        induction x using OmegaDeg.induction_on_succ with
        | tmul a₀ w =>
          rw [leftActDeg_succ_tmul, twistInv_one, one_hmul, twist_omegaSucc, twist_tmul]
        | add _ _ hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy] }

@[simp] theorem hsmulLeft_omegaDeg_zero (b a : A) :
    hsmulLeft R b (omegaZero R A a) = omegaZero R A (hmul R b a) := by
  rw [hsmulLeft_def]; rfl

@[simp] theorem hsmulLeft_omegaDeg_succ_tmul (k : ℕ) (b a₀ : A) (w : BarPower R A k) :
    hsmulLeft R b (omegaSucc R A k (a₀ ⊗ₜ[R] w)) =
      omegaSucc R A k (hmul R (twistInv (R := R) b) a₀ ⊗ₜ[R] twist (R := R) w) := by
  rw [hsmulLeft_def]; rfl

theorem hsmulLeft_omegaMonomial_succ (k : ℕ) (b : A) (a : Fin (k + 2) → A) :
    hsmulLeft R b (omegaMonomial R A (k + 1) a) = omegaMonomial R A (k + 1)
      (Fin.cons (hmul R (twistInv (R := R) b) (a 0)) (twist (R := R) ∘ Fin.tail a)) := by
  rw [omegaMonomial_succ, hsmulLeft_omegaDeg_succ_tmul, twist_barTuple]; rfl

variable (R A) in
/-- Append a single quotient element `v : AugQuot R A` on the right of `BarPower R A k`:
`appendBar 0 u v = u ⊗ₜ v` and `appendBar (k + 1) (u ⊗ₜ w) v = α(u) ⊗ₜ appendBar k w (α⁻¹(v))`. -/
def appendBar : ∀ (k : ℕ), BarPower R A k →ₗ[R] AugQuot R A →ₗ[R] BarPower R A (k + 1)
  | 0 => LinearMap.mk₂ R (fun (u : BarPower R A 0) (v : AugQuot R A) ↦
      barSucc R A 0 ((barZero R A).symm u ⊗ₜ[R] barZero R A v))
      (fun u₁ u₂ v ↦ by rw [map_add, TensorProduct.add_tmul, map_add])
      (fun r u v ↦ by rw [map_smul, ← TensorProduct.smul_tmul', map_smul])
      (fun u v₁ v₂ ↦ by rw [map_add, TensorProduct.tmul_add, map_add])
      (fun r u v ↦ by rw [map_smul, TensorProduct.tmul_smul, map_smul])
  | k + 1 => (TensorProduct.lift <| LinearMap.mk₂ R
      (fun (u : AugQuot R A) (w : BarPower R A k) ↦
        (barSucc R A (k + 1)).toLinearMap.comp
          ((TensorProduct.mk R (AugQuot R A) (BarPower R A (k + 1)) (twist (R := R) u)).comp
            ((appendBar k w).comp (twistInv (R := R) (M := AugQuot R A)).toLinearMap)))
      (fun u₁ u₂ w ↦ by ext v; simp [map_add])
      (fun r u w ↦ by ext v; simp [map_smul])
      (fun u w₁ w₂ ↦ by ext v; simp [map_add])
      (fun r u w ↦ by ext v; simp [map_smul])).comp
      (barSucc R A k).symm.toLinearMap

@[simp] theorem appendBar_zero (u v : AugQuot R A) :
    appendBar R A 0 (barZero R A u) v = barSucc R A 0 (u ⊗ₜ[R] barZero R A v) := by rfl

@[simp] theorem appendBar_succ_tmul (k : ℕ) (u : AugQuot R A) (w : BarPower R A k)
    (v : AugQuot R A) :
    appendBar R A (k + 1) (barSucc R A k (u ⊗ₜ[R] w)) v =
      barSucc R A (k + 1) (twist (R := R) u ⊗ₜ[R] appendBar R A k w (twistInv (R := R) v)) := by
  rfl

@[simp] theorem appendBar_twist : ∀ (k : ℕ) (w : BarPower R A k) (v : AugQuot R A),
    appendBar R A k (twist (R := R) w) (twist (R := R) v) =
      twist (R := R) (appendBar R A k w v)
  | 0, w, v => by
    have hw : w = barZero R A ((barZero R A).symm w) := ((barZero R A).apply_symm_apply w).symm
    rw [hw, twist_barZero, appendBar_zero, appendBar_zero, twist_barSucc, twist_tmul, twist_barZero]
  | k + 1, x, v => by
    induction x using BarPower.induction_on_succ with
    | tmul u w =>
      rw [twist_barSucc, twist_tmul, appendBar_succ_tmul, appendBar_succ_tmul, twist_barSucc,
        twist_tmul, twistInv_twist, ← twist_twistInv (R := R) v,
        appendBar_twist k w (twistInv (R := R) v), twistInv_twist]
    | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

@[simp] theorem appendBar_twistInv (k : ℕ) (w : BarPower R A k) (v : AugQuot R A) :
    appendBar R A k (twistInv (R := R) w) (twistInv (R := R) v) =
      twistInv (R := R) (appendBar R A k w v) := by
  apply (twist (R := R) (M := BarPower R A (k + 1))).injective
  rw [← appendBar_twist, twist_twistInv, twist_twistInv, twist_twistInv]

variable (R A) in
/-- Right-append a bar differential `q : AugQuot R A` to a positive-degree form:
`appendOmega k (a₀ ⊗ₜ w) q = α(a₀) ⊗ₜ appendBar k w (α⁻¹(q))` (models `ω · dx`). -/
def appendOmega (k : ℕ) : OmegaDeg R A (k + 1) →ₗ[R] AugQuot R A →ₗ[R] OmegaDeg R A (k + 2) :=
  (TensorProduct.lift <| LinearMap.mk₂ R
    (fun (a₀ : A) (w : BarPower R A k) ↦
      (omegaSucc R A (k + 1)).toLinearMap.comp
        ((TensorProduct.mk R A (BarPower R A (k + 1)) (twist (R := R) a₀)).comp
          ((appendBar R A k w).comp (twistInv (R := R) (M := AugQuot R A)).toLinearMap)))
    (fun a₁ a₂ w ↦ by ext q; simp [map_add])
    (fun r a₀ w ↦ by ext q; simp [map_smul])
    (fun a₀ w₁ w₂ ↦ by ext q; simp [map_add])
    (fun r a₀ w ↦ by ext q; simp [map_smul])).comp
    (omegaSucc R A k).symm.toLinearMap

@[simp] theorem appendOmega_tmul (k : ℕ) (a₀ : A) (w : BarPower R A k) (q : AugQuot R A) :
    appendOmega R A k (omegaSucc R A k (a₀ ⊗ₜ[R] w)) q =
      omegaSucc R A (k + 1) (twist (R := R) a₀ ⊗ₜ[R] appendBar R A k w (twistInv (R := R) q)) := by
  rfl

@[simp] theorem appendOmega_twist (k : ℕ) (x : OmegaDeg R A (k + 1)) (q : AugQuot R A) :
    appendOmega R A k (twist (R := R) x) (twist (R := R) q) =
      twist (R := R) (appendOmega R A k x q) := by
  induction x using OmegaDeg.induction_on_succ with
  | tmul a₀ w =>
    rw [twist_omegaSucc, twist_tmul, appendOmega_tmul, appendOmega_tmul, twist_omegaSucc,
      twist_tmul, twistInv_twist, ← twist_twistInv (R := R) q, appendBar_twist, twistInv_twist]
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

@[simp] theorem appendOmega_twistInv (k : ℕ) (x : OmegaDeg R A (k + 1)) (q : AugQuot R A) :
    appendOmega R A k (twistInv (R := R) x) (twistInv (R := R) q) =
      twistInv (R := R) (appendOmega R A k x q) := by
  apply (twist (R := R) (M := OmegaDeg R A (k + 2))).injective
  rw [← appendOmega_twist, twist_twistInv, twist_twistInv, twist_twistInv]

theorem hsmulLeft_appendOmega (k : ℕ) (a : A) (x : OmegaDeg R A (k + 1)) (q : AugQuot R A) :
    hsmulLeft R (twist (R := R) a) (appendOmega R A k x q) =
      appendOmega R A k (hsmulLeft R a x) (twist (R := R) q) := by
  induction x using OmegaDeg.induction_on_succ with
  | tmul a₀ w =>
    rw [appendOmega_tmul, hsmulLeft_omegaDeg_succ_tmul, hsmulLeft_omegaDeg_succ_tmul,
      appendOmega_tmul, twistInv_twist, twistInv_twist, ← hmul_twist, twist_twistInv,
      ← appendBar_twist, twist_twistInv]
  | add _ _ hx hy => rw [map_add, LinearMap.add_apply, hsmulLeft_add, hsmulLeft_add, map_add,
      LinearMap.add_apply, hx, hy]

theorem diffDeg_appendOmega (k : ℕ) (x : OmegaDeg R A (k + 1)) (q : AugQuot R A) :
    diffDeg R A (k + 2) (appendOmega R A k x q) =
      appendOmega R A (k + 1) (diffDeg R A (k + 1) x) q := by
  induction x using OmegaDeg.induction_on_succ with
  | tmul a₀ w =>
    rw [appendOmega_tmul, diffDeg_succ_tmul, diffDeg_succ_tmul, appendOmega_tmul,
      appendBar_succ_tmul, twistInv_twist, twist_one, ← augMk_twist, twist_twistInv,
      appendBar_twistInv]
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-! #### Right `A`-Hom-module action on `OmegaDeg R A n` -/

variable (R A) in
private def rightActOne : (OmegaDeg R A 1 ⊗[R] A) →ₗ[R] OmegaDeg R A 1 :=
  let raw : A →ₗ[R] A →ₗ[R] A →ₗ[R] OmegaDeg R A 1 :=
    { toFun := fun a₁ ↦ LinearMap.mk₂ R
        (fun a₀ b ↦ omegaSucc R A 0
          (twist (R := R) a₀ ⊗ₜ[R] barZero R A (augMk R A (hmul R a₁ (twistInv (R := R) b))) -
            hmul R a₀ a₁ ⊗ₜ[R] barZero R A (augMk R A b)))
        (fun a₀ a₀' b ↦ by
          rw [map_add, add_hmul, TensorProduct.add_tmul, TensorProduct.add_tmul, ← map_add]
          congr 1; abel)
        (fun r a₀ b ↦ by
          rw [map_smul, smul_hmul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul',
            ← smul_sub, map_smul])
        (fun a₀ b₁ b₂ ↦ by
          rw [map_add, hmul_add, map_add, map_add, TensorProduct.tmul_add,
            map_add, map_add, TensorProduct.tmul_add, ← map_add]
          congr 1; abel)
        (fun r a₀ b ↦ by
          rw [map_smul, hmul_smul, map_smul, map_smul, TensorProduct.tmul_smul,
            map_smul, map_smul, TensorProduct.tmul_smul, ← smul_sub, map_smul])
      map_add' := fun a₁ a₁' ↦ by
        ext a₀ b; simp only [LinearMap.mk₂_apply, LinearMap.add_apply]
        rw [add_hmul, hmul_add, map_add, map_add, TensorProduct.tmul_add,
          TensorProduct.add_tmul, ← map_add]; congr 1; abel
      map_smul' := fun r a₁ ↦ by
        ext a₀ b; simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, RingHom.id_apply]
        rw [smul_hmul, hmul_smul, map_smul, map_smul, TensorProduct.tmul_smul,
          ← TensorProduct.smul_tmul', ← smul_sub, map_smul] }
  let lifted : AugQuot R A →ₗ[R] A →ₗ[R] A →ₗ[R] OmegaDeg R A 1 :=
    (Submodule.span R {one (R := R) (A := A)}).liftQ raw fun x hx ↦ by
      rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
      rw [LinearMap.mem_ker, map_smul]
      have h1 : raw (one (R := R) (A := A)) = 0 := by
        ext a₀ b
        simp only [raw, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply,
          LinearMap.zero_apply, one_hmul, hmul_one, twist_twistInv, sub_self, map_zero]
      rw [h1, smul_zero]
  TensorProduct.lift <| (TensorProduct.lift <| LinearMap.flip <|
    lifted.comp (barZero R A).symm.toLinearMap).comp (omegaSucc R A 0).symm.toLinearMap

variable (R A) in
private def rightActDegStep (k : ℕ)
    (rPrev : (OmegaDeg R A (k + 1) ⊗[R] A) →ₗ[R] OmegaDeg R A (k + 1))
    (hPrev : ∀ (w : BarPower R A k) (b : A),
      diffDeg R A (k + 1) (rPrev (omegaSucc R A k (one (R := R) (A := A) ⊗ₜ[R] w) ⊗ₜ[R] b)) =
        (-1 : R) ^ (k + 1) • omegaSucc R A (k + 1) (one (R := R) (A := A) ⊗ₜ[R]
          appendBar R A k w (augMk R A (twistInv (R := R) b)))) :
    PSigma fun (f : (OmegaDeg R A (k + 2) ⊗[R] A) →ₗ[R] OmegaDeg R A (k + 2)) ↦
      ∀ (w : BarPower R A (k + 1)) (b : A),
        diffDeg R A (k + 2)
            (f (omegaSucc R A (k + 1) (one (R := R) (A := A) ⊗ₜ[R] w) ⊗ₜ[R] b)) =
          (-1 : R) ^ (k + 2) • omegaSucc R A (k + 2) (one (R := R) (A := A) ⊗ₜ[R]
            appendBar R A (k + 1) w (augMk R A (twistInv (R := R) b))) :=
  let raw : A →ₗ[R] BarPower R A k →ₗ[R] A →ₗ[R] A →ₗ[R] OmegaDeg R A (k + 2) :=
    { toFun := fun a₁ ↦ LinearMap.mk₂ R
        (fun w a₀ ↦
          { toFun := fun b ↦
              hsmulLeft R (twist (R := R) a₀) (diffDeg R A (k + 1)
                (rPrev (omegaSucc R A k (a₁ ⊗ₜ[R] w) ⊗ₜ[R] twistInv (R := R) b))) +
              (-1 : R) ^ (k + 2) • appendOmega R A k
                (hsmulLeft R a₀ (omegaSucc R A k (a₁ ⊗ₜ[R] w))) (augMk R A b)
            map_add' := fun b₁ b₂ ↦ by
              simp only [map_add, TensorProduct.tmul_add, hsmulLeft_add, smul_add]; abel
            map_smul' := fun r b ↦ by
              simp only [map_smul, TensorProduct.tmul_smul, hsmulLeft_smul, smul_add,
                smul_comm r, RingHom.id_apply] })
        (fun w₁ w₂ a₀ ↦ by
          ext b; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
            TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hsmulLeft_add,
            smul_add]; abel)
        (fun r w a₀ ↦ by
          ext b; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
            TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul, hsmulLeft_smul,
            smul_add, smul_comm r])
        (fun w a₀ a₀' ↦ by
          ext b; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
            map_add, add_hsmulLeft, smul_add]; abel)
        (fun r w a₀ ↦ by
          ext b; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
            map_smul, smul_hsmulLeft, smul_add, smul_comm r])
      map_add' := fun a₁ a₁' ↦ by
        ext w a₀ b; simp only [LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.add_apply, TensorProduct.add_tmul, map_add, hsmulLeft_add, smul_add]; abel
      map_smul' := fun r a₁ ↦ by
        ext w a₀ b; simp only [LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, ← TensorProduct.smul_tmul', map_smul, hsmulLeft_smul,
          smul_add, smul_comm r, RingHom.id_apply] }
  let lifted : AugQuot R A →ₗ[R] BarPower R A k →ₗ[R] A →ₗ[R] A →ₗ[R] OmegaDeg R A (k + 2) :=
    (Submodule.span R {one (R := R) (A := A)}).liftQ raw fun x hx ↦ by
      rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
      rw [LinearMap.mem_ker, map_smul]
      have h1 : raw (one (R := R) (A := A)) = 0 := by
        ext w a₀ b
        simp only [raw, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply,
          LinearMap.zero_apply]
        rw [hPrev w (twistInv (R := R) b), hsmulLeft_smul, hsmulLeft_omegaDeg_succ_tmul,
          hsmulLeft_omegaDeg_succ_tmul, hmul_one, hmul_one, twist_twistInv, twist_twistInv,
          appendOmega_tmul, ← appendBar_twist, ← augMk_twist, twist_twistInv, ← augMk_twistInv,
          ← add_smul, show (-1 : R) ^ (k + 1) + (-1 : R) ^ (k + 2) = 0 by ring, zero_smul]
      rw [h1, smul_zero]
  let rNext : (OmegaDeg R A (k + 2) ⊗[R] A) →ₗ[R] OmegaDeg R A (k + 2) :=
    TensorProduct.lift <| (TensorProduct.lift <| LinearMap.flip <|
      (TensorProduct.lift lifted).comp (barSucc R A k).symm.toLinearMap).comp
      (omegaSucc R A (k + 1)).symm.toLinearMap
  ⟨rNext, fun x b ↦ by
    induction x using BarPower.induction_on_succ with
    | tmul q w =>
      rcases augMk_surjective q with ⟨a₁, rfl⟩
      change diffDeg R A (k + 2) (hsmulLeft R (twist (R := R) (one (R := R) (A := A)))
          (diffDeg R A (k + 1)
            (rPrev (omegaSucc R A k (a₁ ⊗ₜ[R] w) ⊗ₜ[R] twistInv (R := R) b))) +
        (-1 : R) ^ (k + 2) • appendOmega R A k
          (hsmulLeft R (one (R := R) (A := A)) (omegaSucc R A k (a₁ ⊗ₜ[R] w)))
          (augMk R A b)) = _
      rw [map_add, twist_one, one_hsmulLeft, diffDeg_twist, diffDeg_diffDeg, map_zero, zero_add,
        map_smul, one_hsmulLeft, diffDeg_appendOmega, diffDeg_twist, diffDeg_succ_tmul,
        twist_omegaSucc, twist_tmul, twist_one, twist_barSucc, twist_tmul, ← augMk_twist,
        twist_twistInv, twist_twistInv, appendOmega_tmul, twist_one, ← augMk_twistInv]
    | add _ _ hx hy =>
      simp only [TensorProduct.tmul_add, map_add, TensorProduct.add_tmul, LinearMap.add_apply,
        smul_add, hx, hy]⟩

variable (R A) in
private def rightActDegPair : ∀ (n : ℕ),
    PSigma fun (f : (OmegaDeg R A n ⊗[R] A) →ₗ[R] OmegaDeg R A n) ↦
      match n with
      | 0 => PUnit
      | k + 1 => ∀ (w : BarPower R A k) (b : A),
          diffDeg R A (k + 1) (f (omegaSucc R A k (one (R := R) (A := A) ⊗ₜ[R] w) ⊗ₜ[R] b)) =
            (-1 : R) ^ (k + 1) • omegaSucc R A (k + 1) (one (R := R) (A := A) ⊗ₜ[R]
              appendBar R A k w (augMk R A (twistInv (R := R) b)))
  | 0 => ⟨(omegaZero R A).toLinearMap.comp
      ((mul (R := R) (A := A)).comp
        (TensorProduct.map (omegaZero R A).symm.toLinearMap LinearMap.id)), PUnit.unit⟩
  | 1 => ⟨rightActOne R A, fun w b ↦ by
      rcases augMk_surjective ((barZero R A).symm w) with ⟨a₁, ha₁⟩
      have hw : w = barZero R A (augMk R A a₁) := by
        simpa using (congrArg (barZero R A) ha₁).symm
      rw [hw]
      change diffDeg R A 1 (omegaSucc R A 0
        (twist (R := R) (one (R := R) (A := A)) ⊗ₜ[R]
            barZero R A (augMk R A (hmul R a₁ (twistInv (R := R) b))) -
          hmul R (one (R := R) (A := A)) a₁ ⊗ₜ[R] barZero R A (augMk R A b))) = _
      rw [map_sub, map_sub, diffDeg_succ_tmul, diffDeg_succ_tmul, twist_one, twistInv_one,
        augMk_one, TensorProduct.zero_tmul, map_zero, TensorProduct.tmul_zero, map_zero, zero_sub,
        one_hmul, twistInv_twist, twistInv_barZero, ← augMk_twistInv, appendBar_zero,
        pow_one, neg_one_smul]⟩
  | k + 2 =>
    let ih := rightActDegPair (k + 1)
    rightActDegStep R A k ih.1 ih.2

variable (R A) in
/-- Right `A`-action on `OmegaDeg R A n` (`main.tex:250-268`), defined recursively via `diffDeg`
and `appendOmega`. -/
def rightActDeg (n : ℕ) : (OmegaDeg R A n ⊗[R] A) →ₗ[R] OmegaDeg R A n :=
  (rightActDegPair R A n).1

@[simp] theorem rightActDeg_zero_tmul (a b : A) :
    rightActDeg R A 0 (omegaZero R A a ⊗ₜ[R] b) = omegaZero R A (hmul R a b) := by rfl

@[simp] theorem rightActDeg_one_tmul (a₀ a₁ b : A) :
    rightActDeg R A 1 (omegaSucc R A 0 (a₀ ⊗ₜ[R] barZero R A (augMk R A a₁)) ⊗ₜ[R] b) =
      omegaSucc R A 0
        (twist (R := R) a₀ ⊗ₜ[R] barZero R A (augMk R A (hmul R a₁ (twistInv (R := R) b))) -
          hmul R a₀ a₁ ⊗ₜ[R] barZero R A (augMk R A b)) := by rfl

@[simp] theorem rightActDeg_succ_succ_tmul (k : ℕ) (a₀ a₁ : A) (w : BarPower R A k) (b : A) :
    rightActDeg R A (k + 2)
        (omegaSucc R A (k + 1) (a₀ ⊗ₜ[R] barSucc R A k (augMk R A a₁ ⊗ₜ[R] w)) ⊗ₜ[R] b) =
      hsmulLeft R (twist (R := R) a₀) (diffDeg R A (k + 1)
        (rightActDeg R A (k + 1) (omegaSucc R A k (a₁ ⊗ₜ[R] w) ⊗ₜ[R] twistInv (R := R) b))) +
      (-1 : R) ^ (k + 2) • appendOmega R A k
        (hsmulLeft R a₀ (omegaSucc R A k (a₁ ⊗ₜ[R] w))) (augMk R A b) := by rfl

private lemma rightActDeg_twist : ∀ (n : ℕ) (x : OmegaDeg R A n) (b : A),
    rightActDeg R A n (twist (R := R) x ⊗ₜ[R] twist (R := R) b) =
      twist (R := R) (rightActDeg R A n (x ⊗ₜ[R] b))
  | 0, x, b => by
    have hx : x = omegaZero R A ((omegaZero R A).symm x) := rfl
    rw [hx, twist_omegaZero, rightActDeg_zero_tmul, rightActDeg_zero_tmul, twist_omegaZero,
      hmul_twist]
  | 1, x, b => by
    induction x using OmegaDeg.induction_on_succ with
    | tmul a₀ w =>
      rcases augMk_surjective ((barZero R A).symm w) with ⟨a₁, ha₁⟩
      have hw : w = barZero R A (augMk R A a₁) := by
        simpa using (congrArg (barZero R A) ha₁).symm
      rw [hw, twist_omegaSucc, twist_tmul, twist_barZero, ← augMk_twist, rightActDeg_one_tmul,
        rightActDeg_one_tmul, twist_omegaSucc, map_sub, map_sub, twist_tmul, twist_tmul,
        twist_barZero, twist_barZero, ← augMk_twist, ← augMk_twist, twistInv_twist, ← hmul_twist,
        twist_twistInv, hmul_twist, map_sub]
    | add _ _ hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
  | k + 2, x, b => by
    induction x using OmegaDeg.induction_on_succ with
    | tmul a₀ z =>
      induction z using BarPower.induction_on_succ with
      | tmul q w =>
        rcases augMk_surjective q with ⟨a₁, rfl⟩
        rw [twist_omegaSucc, twist_tmul, twist_barSucc, twist_tmul, ← augMk_twist,
          rightActDeg_succ_succ_tmul, rightActDeg_succ_succ_tmul, twistInv_twist,
          ← twist_tmul, ← twist_omegaSucc, ← twist_twistInv (R := R) b,
          rightActDeg_twist (k + 1) (omegaSucc R A k (a₁ ⊗ₜ[R] w)) (twistInv (R := R) b),
          twistInv_twist, diffDeg_twist, twist_hsmulLeft, twist_hsmulLeft, augMk_twist,
          appendOmega_twist, map_add, map_smul]
      | add _ _ hz₁ hz₂ =>
        simp only [TensorProduct.tmul_add, map_add, TensorProduct.add_tmul, hz₁, hz₂]
    | add _ _ hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]

private lemma rightActDeg_twistInv (n : ℕ) (x : OmegaDeg R A n) (b : A) :
    rightActDeg R A n (twistInv (R := R) x ⊗ₜ[R] twistInv (R := R) b) =
      twistInv (R := R) (rightActDeg R A n (x ⊗ₜ[R] b)) := by
  apply (twist (R := R) (M := OmegaDeg R A n)).injective
  rw [← rightActDeg_twist, twist_twistInv, twist_twistInv, twist_twistInv]

private lemma rightActDeg_diffDeg_succ (k : ℕ) (x : OmegaDeg R A (k + 1)) (b : A) :
    rightActDeg R A (k + 2) (diffDeg R A (k + 1) x ⊗ₜ[R] b) =
      diffDeg R A (k + 1) (rightActDeg R A (k + 1) (x ⊗ₜ[R] b)) +
        (-1 : R) ^ (k + 2) • appendOmega R A k x (augMk R A b) := by
  induction x using OmegaDeg.induction_on_succ with
  | tmul a₀ w =>
    rw [diffDeg_succ_tmul, rightActDeg_succ_succ_tmul, twist_one, one_hsmulLeft, one_hsmulLeft,
      ← twistInv_tmul, ← twistInv_omegaSucc, rightActDeg_twistInv, diffDeg_twistInv,
      twist_twistInv, twist_twistInv]
  | add _ _ hx hy =>
    simp only [map_add, TensorProduct.add_tmul, LinearMap.add_apply, smul_add, hx, hy]; abel

private lemma rightActDeg_one : ∀ (n : ℕ) (x : OmegaDeg R A n),
    rightActDeg R A n (x ⊗ₜ[R] one (R := R) (A := A)) = twist (R := R) x
  | 0, x => by
    have hx : x = omegaZero R A ((omegaZero R A).symm x) := rfl
    rw [hx, rightActDeg_zero_tmul, hmul_one, twist_omegaZero]
  | 1, x => by
    induction x using OmegaDeg.induction_on_succ with
    | tmul a₀ w =>
      rcases augMk_surjective ((barZero R A).symm w) with ⟨a₁, ha₁⟩
      have hw : w = barZero R A (augMk R A a₁) := by
        simpa using (congrArg (barZero R A) ha₁).symm
      rw [hw, rightActDeg_one_tmul, twistInv_one, hmul_one, augMk_one, map_zero,
        TensorProduct.tmul_zero, sub_zero, twist_omegaSucc, twist_tmul, twist_barZero,
        ← augMk_twist]
    | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | k + 2, x => by
    induction x using OmegaDeg.induction_on_succ with
    | tmul a₀ z =>
      induction z using BarPower.induction_on_succ with
      | tmul q w =>
        rcases augMk_surjective q with ⟨a₁, rfl⟩
        rw [rightActDeg_succ_succ_tmul, twistInv_one, rightActDeg_one (k + 1), augMk_one, map_zero,
          smul_zero, add_zero, diffDeg_twist, diffDeg_succ_tmul, twist_omegaSucc, twist_tmul,
          twist_one, twist_barSucc, twist_tmul, ← augMk_twist, twist_twistInv, twist_twistInv,
          hsmulLeft_omegaDeg_succ_tmul, twistInv_twist, hmul_one, twist_omegaSucc, twist_tmul]
      | add _ _ hz₁ hz₂ =>
        simp only [TensorProduct.tmul_add, map_add, TensorProduct.add_tmul, hz₁, hz₂]
    | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]

private lemma rightActDeg_hsmulLeft : ∀ (n : ℕ) (a : A) (x : OmegaDeg R A n) (b : A),
    hsmulLeft R (twist (R := R) a) (rightActDeg R A n (x ⊗ₜ[R] b)) =
      rightActDeg R A n (hsmulLeft R a x ⊗ₜ[R] twist (R := R) b)
  | 0, a, x, b => by
    have hx : x = omegaZero R A ((omegaZero R A).symm x) := rfl
    rw [hx, rightActDeg_zero_tmul, hsmulLeft_omegaDeg_zero, hsmulLeft_omegaDeg_zero,
      rightActDeg_zero_tmul, hom_assoc]
  | 1, a, x, b => by
    induction x using OmegaDeg.induction_on_succ with
    | tmul a₀ w =>
      rcases augMk_surjective ((barZero R A).symm w) with ⟨a₁, ha₁⟩
      have hw : w = barZero R A (augMk R A a₁) := by
        simpa using (congrArg (barZero R A) ha₁).symm
      rw [hw, hsmulLeft_omegaDeg_succ_tmul, twist_barZero, ← augMk_twist, rightActDeg_one_tmul,
        rightActDeg_one_tmul, map_sub, hsmulLeft_sub, hsmulLeft_omegaDeg_succ_tmul,
        hsmulLeft_omegaDeg_succ_tmul, twistInv_twist, twistInv_twist, twist_barZero, twist_barZero,
        ← augMk_twist, ← augMk_twist, ← hmul_twist, ← hmul_twist, twist_twistInv,
        hom_assoc_right, map_sub, twist_twistInv]
    | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add, hsmulLeft_add, hx, hy]
  | k + 2, a, x, b => by
    induction x using OmegaDeg.induction_on_succ with
    | tmul a₀ z =>
      induction z using BarPower.induction_on_succ with
      | tmul q w =>
        rcases augMk_surjective q with ⟨a₁, rfl⟩
        rw [hsmulLeft_omegaDeg_succ_tmul, twist_barSucc, twist_tmul, ← augMk_twist,
          rightActDeg_succ_succ_tmul, rightActDeg_succ_succ_tmul, twistInv_twist,
          ← twist_tmul, ← twist_omegaSucc, ← twist_twistInv (R := R) b,
          rightActDeg_twist (k + 1) (omegaSucc R A k (a₁ ⊗ₜ[R] w)) (twistInv (R := R) b),
          twistInv_twist, diffDeg_twist, ← hmul_twist, twist_twistInv, hmul_hsmulLeft_twist,
          hsmulLeft_add, hsmulLeft_smul, augMk_twist, hsmulLeft_appendOmega,
          ← hmul_hsmulLeft_twist, twist_twistInv, hmul_hsmulLeft_twist,
          hmul_hsmulLeft_twist, twist_twistInv]
      | add _ _ hz₁ hz₂ =>
        simp only [TensorProduct.tmul_add, map_add, TensorProduct.add_tmul, hsmulLeft_add, hz₁, hz₂]
    | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add, hsmulLeft_add, hx, hy]

private lemma rightActDeg_appendOmega : ∀ (k : ℕ) (x : OmegaDeg R A (k + 1)) (d c : A),
    rightActDeg R A (k + 2) (appendOmega R A k x (augMk R A d) ⊗ₜ[R] c) =
      appendOmega R A k (twist (R := R) x) (augMk R A (hmul R d (twistInv (R := R) c))) -
        appendOmega R A k (rightActDeg R A (k + 1) (x ⊗ₜ[R] d)) (augMk R A c)
  | 0, x, d, c => by
    induction x using OmegaDeg.induction_on_succ with
    | tmul a₀ w =>
      rcases augMk_surjective ((barZero R A).symm w) with ⟨a₁, ha₁⟩
      have hw : w = barZero R A (augMk R A a₁) := by
        simpa using (congrArg (barZero R A) ha₁).symm
      rw [hw, appendOmega_tmul, ← augMk_twistInv, appendBar_zero, rightActDeg_succ_succ_tmul,
        rightActDeg_one_tmul, rightActDeg_one_tmul, map_sub, map_sub, hsmulLeft_sub,
        diffDeg_succ_tmul, diffDeg_succ_tmul, hsmulLeft_omegaDeg_succ_tmul,
        hsmulLeft_omegaDeg_succ_tmul, hsmulLeft_omegaDeg_succ_tmul, twistInv_twist, twistInv_twist,
        twistInv_twist, twist_barSucc, twist_barSucc, twist_tmul, twist_tmul, twist_twistInv,
        twist_twistInv, twist_barZero, ← augMk_twist, ← augMk_twist, ← augMk_twist,
        twist_twistInv, twist_twistInv, show (-1 : R) ^ 2 = 1 by ring, one_smul,
        twist_omegaSucc, twist_tmul, twist_barZero, ← augMk_twist, map_sub, map_sub,
        LinearMap.sub_apply]
      simp only [appendOmega_tmul, ← augMk_twistInv, appendBar_zero]
      rw [hmul_one, ← hmul_twistInv]
      abel
    | add _ _ hx hy =>
      simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, hx, hy]; abel
  | k + 1, x, d, c => by
    induction x using OmegaDeg.induction_on_succ with
    | tmul a₀ z =>
      induction z using BarPower.induction_on_succ with
      | tmul q w =>
        rcases augMk_surjective q with ⟨a₁, rfl⟩
        rw [appendOmega_tmul, ← augMk_twistInv, appendBar_succ_tmul, ← augMk_twist,
          rightActDeg_succ_succ_tmul, show omegaSucc R A (k + 1) (twist (R := R) a₁ ⊗ₜ[R]
            appendBar R A k w (twistInv (R := R) (augMk R A (twistInv (R := R) d)))) =
            appendOmega R A k (omegaSucc R A k (a₁ ⊗ₜ[R] w)) (augMk R A (twistInv (R := R) d))
            from rfl,
          rightActDeg_appendOmega k (omegaSucc R A k (a₁ ⊗ₜ[R] w))
            (twistInv (R := R) d) (twistInv (R := R) c),
          map_sub, diffDeg_appendOmega, diffDeg_appendOmega, hsmulLeft_sub,
          hsmulLeft_appendOmega, hsmulLeft_appendOmega, hsmulLeft_appendOmega,
          ← augMk_twist, ← augMk_twist, ← augMk_twist, ← hmul_twist, twist_twistInv,
          twist_twistInv, twist_twistInv, diffDeg_twist, diffDeg_succ_tmul, twist_omegaSucc,
          twist_tmul, twist_one, twist_barSucc, twist_tmul, ← augMk_twist, twist_twistInv,
          twist_twistInv, hsmulLeft_omegaDeg_succ_tmul, twistInv_twist, hmul_one,
          ← twist_tmul, ← twist_omegaSucc, rightActDeg_succ_succ_tmul, map_add,
          LinearMap.add_apply, map_smul, LinearMap.smul_apply,
          show (-1 : R) ^ (k + 3) = -((-1 : R) ^ (k + 2)) by ring, neg_smul]
        abel
      | add _ _ hz₁ hz₂ =>
        simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, TensorProduct.add_tmul,
          hz₁, hz₂]; abel
    | add _ _ hx hy =>
      simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, hx, hy]; abel

private lemma rightActDeg_mul : ∀ (n : ℕ) (x : OmegaDeg R A n) (b c : A),
    rightActDeg R A n (twist (R := R) x ⊗ₜ[R] hmul R b c) =
      rightActDeg R A n (rightActDeg R A n (x ⊗ₜ[R] b) ⊗ₜ[R] twist (R := R) c)
  | 0, x, b, c => by
    have hx : x = omegaZero R A ((omegaZero R A).symm x) := rfl
    rw [hx, twist_omegaZero, rightActDeg_zero_tmul, rightActDeg_zero_tmul,
      rightActDeg_zero_tmul, hom_assoc]
  | 1, x, b, c => by
    induction x using OmegaDeg.induction_on_succ with
    | tmul a₀ w =>
      rcases augMk_surjective ((barZero R A).symm w) with ⟨a₁, ha₁⟩
      have hw : w = barZero R A (augMk R A a₁) := by
        simpa using (congrArg (barZero R A) ha₁).symm
      rw [hw, twist_omegaSucc, twist_tmul, twist_barZero, ← augMk_twist, rightActDeg_one_tmul,
        rightActDeg_one_tmul, map_sub, map_sub, TensorProduct.sub_tmul, map_sub,
        rightActDeg_one_tmul, rightActDeg_one_tmul, twistInv_twist, ← hmul_twistInv,
        ← hom_assoc_left, ← hmul_twist, hom_assoc, twist_twistInv]
      simp only [map_sub]; abel
    | add _ _ hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
  | k + 2, x, b, c => by
    induction x using OmegaDeg.induction_on_succ with
    | tmul a₀ z =>
      induction z using BarPower.induction_on_succ with
      | tmul q w =>
        rcases augMk_surjective q with ⟨a₁, rfl⟩
        rw [twist_omegaSucc, twist_tmul, twist_barSucc, twist_tmul, ← augMk_twist,
          rightActDeg_succ_succ_tmul, rightActDeg_succ_succ_tmul, TensorProduct.add_tmul,
          map_add, ← TensorProduct.smul_tmul', map_smul, ← rightActDeg_hsmulLeft (k + 2),
          rightActDeg_diffDeg_succ, rightActDeg_appendOmega, hsmulLeft_add, hsmulLeft_smul,
          hsmulLeft_appendOmega, rightActDeg_hsmulLeft (k + 1), ← augMk_twist, twist_twistInv,
          twistInv_twist, ← twist_tmul, ← twist_omegaSucc, ← hmul_twistInv,
          rightActDeg_mul (k + 1) (omegaSucc R A k (a₁ ⊗ₜ[R] w))
            (twistInv (R := R) b) (twistInv (R := R) c),
          twist_twistInv, twist_hsmulLeft, smul_sub]
        abel
      | add _ _ hz₁ hz₂ =>
        simp only [TensorProduct.tmul_add, map_add, TensorProduct.add_tmul, hz₁, hz₂]
    | add _ _ hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]

instance instHomRightModuleOmegaDeg : ∀ (n : ℕ), HomRightModule R A (OmegaDeg R A n)
  | 0 => inferInstanceAs (HomRightModule R A A)
  | k + 1 =>
    { hract := rightActDeg R A (k + 1)
      hract_twist := by exact rightActDeg_twist (k + 1)
      hom_hract_mul := by exact rightActDeg_mul (k + 1)
      hract_one := by exact rightActDeg_one (k + 1) }

instance instHomBimoduleOmegaDeg (n : ℕ) : HomBimodule R A A (OmegaDeg R A n) where
  hsmul_assoc a x b := by
    cases n with
    | zero => exact HomBimodule.hsmul_assoc (R := R) (A := A) (B := A) (M := A) a x b
    | succ k => rw [hsmulRight_def, hsmulRight_def]; exact rightActDeg_hsmulLeft (k + 1) a x b

@[simp] theorem hsmulRight_omegaDeg_zero (a b : A) :
    hsmulRight R (omegaZero R A a) b = omegaZero R A (hmul R a b) := by
  rw [hsmulRight_def]; rfl

@[simp] theorem hsmulRight_omegaDeg_one_tmul (a₀ a₁ b : A) :
    hsmulRight R (omegaSucc R A 0 (a₀ ⊗ₜ[R] barZero R A (augMk R A a₁))) b =
      omegaSucc R A 0
        (twist (R := R) a₀ ⊗ₜ[R] barZero R A (augMk R A (hmul R a₁ (twistInv (R := R) b))) -
          hmul R a₀ a₁ ⊗ₜ[R] barZero R A (augMk R A b)) := by
  rw [hsmulRight_def]; rfl

@[simp] theorem hsmulRight_omegaDeg_succ_succ_tmul (k : ℕ) (a₀ a₁ : A) (w : BarPower R A k)
    (b : A) :
    hsmulRight R (omegaSucc R A (k + 1) (a₀ ⊗ₜ[R] barSucc R A k (augMk R A a₁ ⊗ₜ[R] w))) b =
      hsmulLeft R (twist (R := R) a₀) (diffDeg R A (k + 1)
        (hsmulRight R (omegaSucc R A k (a₁ ⊗ₜ[R] w)) (twistInv (R := R) b))) +
      (-1 : R) ^ (k + 2) • appendOmega R A k
        (hsmulLeft R a₀ (omegaSucc R A k (a₁ ⊗ₜ[R] w))) (augMk R A b) := by
  rw [hsmulRight_def, hsmulRight_def]; rfl

theorem hsmulRight_diffDeg_succ (k : ℕ) (x : OmegaDeg R A (k + 1)) (b : A) :
    hsmulRight R (diffDeg R A (k + 1) x) b =
      diffDeg R A (k + 1) (hsmulRight R x b) +
        (-1 : R) ^ (k + 2) • appendOmega R A k x (augMk R A b) := by
  rw [hsmulRight_def, hsmulRight_def]; exact rightActDeg_diffDeg_succ k x b

theorem hsmulRight_appendOmega (k : ℕ) (x : OmegaDeg R A (k + 1)) (d c : A) :
    hsmulRight R (appendOmega R A k x (augMk R A d)) c =
      appendOmega R A k (twist (R := R) x) (augMk R A (hmul R d (twistInv (R := R) c))) -
        appendOmega R A k (hsmulRight R x d) (augMk R A c) := by
  rw [hsmulRight_def, hsmulRight_def]; exact rightActDeg_appendOmega k x d c

/-- Right `A`-action on a `0`-form monomial. -/
theorem hsmulRight_omegaMonomial_zero (a : Fin 1 → A) (b : A) :
    hsmulRight R (omegaMonomial R A 0 a) b = omegaMonomial R A 0 ![hmul R (a 0) b] := by
  rw [omegaMonomial_zero, hsmulRight_omegaDeg_zero, omegaMonomial_zero]; rfl

/-- Right `A`-action on a `1`-form monomial (`main.tex:250`). -/
theorem hsmulRight_omegaMonomial_one (a : Fin 2 → A) (b : A) :
    hsmulRight R (omegaMonomial R A 1 a) b =
      omegaMonomial R A 1 ![twist (R := R) (a 0), hmul R (a 1) (twistInv (R := R) b)] -
        omegaMonomial R A 1 ![hmul R (a 0) (a 1), b] := by
  rw [omegaMonomial_succ, barTuple_zero, show Fin.tail a 0 = a 1 from rfl,
    hsmulRight_omegaDeg_one_tmul, map_sub]; rfl

/-! #### `(A, A)`-Hom-bimodule structure on `A ⊗[R] Ā` and `balancedTensorOmegaEquiv` -/

instance instHomLeftModuleAugQuotTensor : HomLeftModule R A (A ⊗[R] AugQuot R A) :=
  inferInstanceAs (HomLeftModule R A (OmegaDeg R A 1))

instance instHomRightModuleAugQuotTensor : HomRightModule R A (A ⊗[R] AugQuot R A) :=
  inferInstanceAs (HomRightModule R A (OmegaDeg R A 1))

instance instHomBimoduleAugQuotTensor : HomBimodule R A A (A ⊗[R] AugQuot R A) :=
  inferInstanceAs (HomBimodule R A A (OmegaDeg R A 1))

@[simp] theorem hsmulLeft_augQuotTensor_tmul (b a₀ : A) (q : AugQuot R A) :
    hsmulLeft R b (a₀ ⊗ₜ[R] q) = hmul R (twistInv (R := R) b) a₀ ⊗ₜ[R] twist (R := R) q := by
  rw [hsmulLeft_def]; rfl

@[simp] theorem hsmulRight_augQuotTensor_tmul (a₀ a₁ b : A) :
    hsmulRight R (a₀ ⊗ₜ[R] augMk R A a₁) b =
      twist (R := R) a₀ ⊗ₜ[R] augMk R A (hmul R a₁ (twistInv (R := R) b)) -
        hmul R a₀ a₁ ⊗ₜ[R] augMk R A b := by
  rw [hsmulRight_def]; rfl

theorem isHomBilinear_omegaOneEquivDeg : IsHomBilinear R A A (omegaOneEquivDeg R A).toLinearMap :=
  (isHomBilinear_iff _).mpr ⟨(isHomMap_iff _).mpr fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- `omegaOneEquiv : A ⊗[R] Ā ≃ₗ[R] UniversalFODC R A` is an `(A, A)`-Hom-bimodule isomorphism
(`main.tex:211–213`). -/
theorem isHomBilinear_omegaOneEquiv : IsHomBilinear R A A (omegaOneEquiv R A).toLinearMap := by
  refine (isHomBilinear_iff _).mpr ⟨isHomMap_omegaOneEquiv, fun b z ↦ ?_, fun z b ↦ ?_⟩
  · induction z using TensorProduct.inductionOn with
    | tmul a₀ q =>
      rcases augMk_surjective q with ⟨a₁, rfl⟩
      simp only [LinearEquiv.coe_coe, hsmulLeft_augQuotTensor_tmul, ← augMk_twist,
        omegaOneEquiv_tmul, universalFODC_hsmulLeft_apply]
    | add _ _ hx hy => simp only [hsmulLeft_add, map_add, hx, hy]
  · induction z using TensorProduct.inductionOn with
    | tmul a₀ q =>
      rcases augMk_surjective q with ⟨a₁, rfl⟩
      simp only [LinearEquiv.coe_coe, hsmulRight_augQuotTensor_tmul, map_sub, omegaOneEquiv_tmul,
        universalFODC_hsmulRight_apply]
    | add _ _ hx hy => simp only [add_hsmulRight, map_add, hx, hy]

/-- `omegaOneFODCEquiv : OmegaDeg R A 1 ≃ₗ[R] UniversalFODC R A` is an `(A, A)`-Hom-bimodule
isomorphism (`main.tex:211–213`). -/
theorem isHomBilinear_omegaOneFODCEquiv :
    IsHomBilinear R A A (omegaOneFODCEquiv R A).toLinearMap := by
  have hsymm : IsHomBilinear R A A (omegaOneEquivDeg R A).symm.toLinearMap :=
    (isHomBilinear_iff _).mpr ⟨(isHomMap_iff _).mpr fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  exact isHomBilinear_omegaOneEquiv.comp hsymm

variable (R A) in
private def balancedOmegaSuccFwd (k : ℕ) :
    BalancedTensor R A (A ⊗[R] AugQuot R A) (OmegaDeg R A (k + 1)) →ₗ[R] OmegaDeg R A (k + 2) :=
  let raw : A →ₗ[R] A →ₗ[R] OmegaDeg R A (k + 1) →ₗ[R] OmegaDeg R A (k + 2) :=
    { toFun := fun a₁ ↦ LinearMap.mk₂ R
        (fun a₀ x ↦
          hsmulLeft R (twist (R := R) a₀)
              (diffDeg R A (k + 1) (hsmulLeft R a₁ (twistInv (R := R) x))) -
            hsmulLeft R (hmul R a₀ a₁) (diffDeg R A (k + 1) x))
        (fun a₀ a₀' x ↦ by rw [map_add, add_hsmulLeft, add_hmul, add_hsmulLeft]; abel)
        (fun r a₀ x ↦ by rw [map_smul, smul_hsmulLeft, smul_hmul, smul_hsmulLeft, smul_sub])
        (fun a₀ x₁ x₂ ↦ by
          rw [map_add, hsmulLeft_add, map_add, hsmulLeft_add, map_add, hsmulLeft_add]; abel)
        (fun r a₀ x ↦ by
          rw [map_smul, hsmulLeft_smul, map_smul, hsmulLeft_smul, map_smul, hsmulLeft_smul,
            smul_sub])
      map_add' := fun a₁ a₁' ↦ by
        ext a₀ x; simp only [LinearMap.mk₂_apply, LinearMap.add_apply]
        rw [add_hsmulLeft, map_add, hsmulLeft_add, hmul_add, add_hsmulLeft]; abel
      map_smul' := fun r a₁ ↦ by
        ext a₀ x; simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, RingHom.id_apply]
        rw [smul_hsmulLeft, map_smul, hsmulLeft_smul, hmul_smul, smul_hsmulLeft, smul_sub] }
  let lifted : (A ⊗[R] AugQuot R A) →ₗ[R] OmegaDeg R A (k + 1) →ₗ[R] OmegaDeg R A (k + 2) :=
    TensorProduct.lift <| LinearMap.flip <|
      (Submodule.span R {one (R := R) (A := A)}).liftQ raw fun u hu ↦ by
        rcases Submodule.mem_span_singleton.mp hu with ⟨r, rfl⟩
        rw [LinearMap.mem_ker, map_smul]
        have h1 : raw (one (R := R) (A := A)) = 0 := by
          ext a₀ x
          simp only [raw, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply,
            LinearMap.zero_apply, one_hsmulLeft_twistInv, hmul_one, sub_self]
        rw [h1, smul_zero]
  BalancedTensor.lift lifted fun m b x ↦ by
    induction m using TensorProduct.inductionOn with
    | tmul a₀ q =>
      rcases augMk_surjective q with ⟨a₁, rfl⟩
      change lifted (hsmulRight R (a₀ ⊗ₜ[R] augMk R A a₁) b) x =
        lifted (twist (R := R) (a₀ ⊗ₜ[R] augMk R A a₁)) (hsmulLeft R b (twistInv (R := R) x))
      rw [hsmulRight_augQuotTensor_tmul, map_sub, LinearMap.sub_apply, twist_tmul, ← augMk_twist]
      change (hsmulLeft R (twist (R := R) (twist (R := R) a₀)) (diffDeg R A (k + 1)
            (hsmulLeft R (hmul R a₁ (twistInv (R := R) b)) (twistInv (R := R) x))) -
          hsmulLeft R (hmul R (twist (R := R) a₀) (hmul R a₁ (twistInv (R := R) b)))
            (diffDeg R A (k + 1) x)) -
        (hsmulLeft R (twist (R := R) (hmul R a₀ a₁))
            (diffDeg R A (k + 1) (hsmulLeft R b (twistInv (R := R) x))) -
          hsmulLeft R (hmul R (hmul R a₀ a₁) b) (diffDeg R A (k + 1) x)) =
        hsmulLeft R (twist (R := R) (twist (R := R) a₀)) (diffDeg R A (k + 1)
            (hsmulLeft R (twist (R := R) a₁)
              (twistInv (R := R) (hsmulLeft R b (twistInv (R := R) x))))) -
          hsmulLeft R (hmul R (twist (R := R) a₀) (twist (R := R) a₁))
            (diffDeg R A (k + 1) (hsmulLeft R b (twistInv (R := R) x)))
      rw [hmul_hsmulLeft, ← twistInv_hsmulLeft, hmul_twist,
        show hmul R (twist (R := R) a₀) (hmul R a₁ (twistInv (R := R) b)) =
          hmul R (hmul R a₀ a₁) b by simpa using hom_assoc (R := R) a₀ a₁ (twistInv (R := R) b)]
      abel
    | add _ _ hm₁ hm₂ => simp only [add_hsmulRight, map_add, LinearMap.add_apply, hm₁, hm₂]

variable (R A) in
private def balancedOmegaSuccInv (k : ℕ) :
    OmegaDeg R A (k + 2) →ₗ[R] BalancedTensor R A (A ⊗[R] AugQuot R A) (OmegaDeg R A (k + 1)) :=
  let inner : A →ₗ[R] (AugQuot R A ⊗[R] BarPower R A k) →ₗ[R]
      BalancedTensor R A (A ⊗[R] AugQuot R A) (OmegaDeg R A (k + 1)) :=
    { toFun := fun a₀ ↦ TensorProduct.lift <| LinearMap.mk₂ R
        (fun q w ↦ BalancedTensor.tmul R A (twistInv (R := R) a₀ ⊗ₜ[R] q)
          (omegaSucc R A k (one (R := R) (A := A) ⊗ₜ[R] w)))
        (fun _ _ _ ↦ by simp [TensorProduct.tmul_add])
        (fun _ _ _ ↦ by simp [TensorProduct.tmul_smul])
        (fun _ _ _ ↦ by simp [TensorProduct.tmul_add])
        (fun _ _ _ ↦ by simp [TensorProduct.tmul_smul])
      map_add' := fun a₀ a₀' ↦ TensorProduct.ext' fun q w ↦ by
        simp [map_add, TensorProduct.add_tmul, BalancedTensor.add_tmul]
      map_smul' := fun r a₀ ↦ TensorProduct.ext' fun q w ↦ by
        simp [map_smul, ← TensorProduct.smul_tmul', BalancedTensor.smul_tmul] }
  (TensorProduct.lift <| (LinearMap.lcomp R _ (barSucc R A k).symm.toLinearMap).comp inner).comp
    (omegaSucc R A (k + 1)).symm.toLinearMap

private lemma balancedOmegaSuccFwd_tmul (k : ℕ) (a₀ a₁ : A) (x : OmegaDeg R A (k + 1)) :
    balancedOmegaSuccFwd R A k (BalancedTensor.tmul R A (a₀ ⊗ₜ[R] augMk R A a₁) x) =
      hsmulLeft R (twist (R := R) a₀) (diffDeg R A (k + 1)
          (hsmulLeft R a₁ (twistInv (R := R) x))) -
        hsmulLeft R (hmul R a₀ a₁) (diffDeg R A (k + 1) x) := by
  rw [balancedOmegaSuccFwd, BalancedTensor.lift_tmul]
  rfl

private lemma balancedOmegaSuccInv_tmul (k : ℕ) (a₀ a₁ : A) (w : BarPower R A k) :
    balancedOmegaSuccInv R A k
        (omegaSucc R A (k + 1) (a₀ ⊗ₜ[R] barSucc R A k (augMk R A a₁ ⊗ₜ[R] w))) =
      BalancedTensor.tmul R A (twistInv (R := R) a₀ ⊗ₜ[R] augMk R A a₁)
        (omegaSucc R A k (one (R := R) (A := A) ⊗ₜ[R] w)) := by
  rfl

variable (R A) in
/-- Canonical `(A, A)`-Hom-bimodule isomorphism
`(A ⊗[R] Ā) ⊗_A Ω^n(A) ≃ₗ[R] Ω^{n+1}(A)` (`main.tex:222–228`). -/
def balancedTensorOmegaEquiv : ∀ (n : ℕ),
    BalancedTensor R A (A ⊗[R] AugQuot R A) (OmegaDeg R A n) ≃ₗ[R] OmegaDeg R A (n + 1)
  | 0 => (BalancedTensor.rid R A (A ⊗[R] AugQuot R A)).trans (omegaOneEquivDeg R A)
  | k + 1 => LinearEquiv.ofLinearMap (balancedOmegaSuccFwd R A k) (balancedOmegaSuccInv R A k)
      (LinearMap.ext fun y ↦ by
        induction y using OmegaDeg.induction_on_succ with
        | tmul a₀ z =>
          induction z using BarPower.induction_on_succ with
          | tmul q w =>
            rcases augMk_surjective q with ⟨a₁, rfl⟩
            simp only [LinearMap.comp_apply, LinearMap.id_apply, balancedOmegaSuccInv_tmul,
              balancedOmegaSuccFwd_tmul]
            rw [twist_twistInv, twistInv_omegaSucc, twistInv_tmul, twistInv_one,
              hsmulLeft_omegaDeg_succ_tmul, hmul_one, diffDeg_succ_tmul, diffDeg_succ_tmul,
              twistInv_one, augMk_one, TensorProduct.zero_tmul, map_zero, TensorProduct.tmul_zero,
              map_zero, hsmulLeft_zero, sub_zero, hsmulLeft_omegaDeg_succ_tmul, twistInv_twist,
              hmul_one, twist_barSucc, twist_tmul, ← augMk_twist, twist_twistInv, twist_twistInv,
              twist_twistInv, twist_twistInv]
          | add _ _ hz₁ hz₂ => simp only [TensorProduct.tmul_add, map_add, LinearMap.id_apply,
              hz₁, hz₂]
        | add _ _ hy₁ hy₂ => simp only [map_add, LinearMap.id_apply, hy₁, hy₂])
      (BalancedTensor.ext fun m x ↦ by
        induction m using TensorProduct.inductionOn with
        | tmul a₀ q =>
          rcases augMk_surjective q with ⟨a₁, rfl⟩
          induction x using OmegaDeg.induction_on_succ with
          | tmul a₂ w =>
            have hfwd : balancedOmegaSuccFwd R A k
                (BalancedTensor.tmul R A (a₀ ⊗ₜ[R] augMk R A a₁) (omegaSucc R A k (a₂ ⊗ₜ[R] w))) =
                omegaSucc R A (k + 1) (twist (R := R) a₀ ⊗ₜ[R]
                  barSucc R A k (augMk R A (twistInv (R := R) (hmul R a₁ a₂)) ⊗ₜ[R] w)) -
                omegaSucc R A (k + 1) (hmul R a₀ a₁ ⊗ₜ[R]
                  barSucc R A k (augMk R A a₂ ⊗ₜ[R] w)) := by
              rw [balancedOmegaSuccFwd_tmul]
              rw [twistInv_omegaSucc, twistInv_tmul, hsmulLeft_omegaDeg_succ_tmul,
                diffDeg_succ_tmul, diffDeg_succ_tmul, hsmulLeft_omegaDeg_succ_tmul,
                hsmulLeft_omegaDeg_succ_tmul, twistInv_twist, hmul_one, hmul_one,
                twist_barSucc, twist_barSucc, twist_tmul, twist_tmul, ← augMk_twist,
                ← augMk_twist, twist_twistInv, twist_twistInv, twist_twistInv, twist_twistInv,
                twist_twistInv, hmul_twistInv]
            simp only [LinearMap.comp_apply, LinearMap.id_apply]
            rw [hfwd, map_sub, balancedOmegaSuccInv_tmul, balancedOmegaSuccInv_tmul,
              ← BalancedTensor.sub_tmul, twistInv_twist]
            have hr : a₀ ⊗ₜ[R] augMk R A (twistInv (R := R) (hmul R a₁ a₂)) -
                twistInv (R := R) (hmul R a₀ a₁) ⊗ₜ[R] augMk R A a₂ =
                hsmulRight R (twistInv (R := R) (a₀ ⊗ₜ[R] augMk R A a₁)) a₂ := by
              rw [twistInv_tmul, ← augMk_twistInv, hsmulRight_augQuotTensor_tmul,
                twist_twistInv, ← hmul_twistInv, ← hmul_twistInv]
            rw [hr, BalancedTensor.tmul_hsmulRight, twist_twistInv, twistInv_omegaSucc,
              twistInv_tmul, twistInv_one, hsmulLeft_omegaDeg_succ_tmul, hmul_one,
              twist_twistInv, twist_twistInv]
          | add _ _ hx₁ hx₂ => simp only [BalancedTensor.tmul_add, map_add, LinearMap.id_apply,
              hx₁, hx₂]
        | add _ _ hm₁ hm₂ => simp only [BalancedTensor.add_tmul, map_add, LinearMap.id_apply,
            hm₁, hm₂])

@[simp] theorem balancedTensorOmegaEquiv_zero_tmul (a₀ a₁ a₂ : A) :
    balancedTensorOmegaEquiv R A 0
        (BalancedTensor.tmul R A (a₀ ⊗ₜ[R] augMk R A a₁) (omegaZero R A a₂)) =
      omegaSucc R A 0
        (twist (R := R) a₀ ⊗ₜ[R] barZero R A (augMk R A (hmul R a₁ (twistInv (R := R) a₂))) -
          hmul R a₀ a₁ ⊗ₜ[R] barZero R A (augMk R A a₂)) := by
  change omegaOneEquivDeg R A
    (BalancedTensor.rid R A (A ⊗[R] AugQuot R A)
      (BalancedTensor.tmul R A (a₀ ⊗ₜ[R] augMk R A a₁) a₂)) = _
  rw [BalancedTensor.rid_tmul, hsmulRight_augQuotTensor_tmul, map_sub]; rfl

/-- Explicit `tmul` evaluation of `balancedTensorOmegaEquiv (k + 1)` matching `main.tex:225–228`. -/
@[simp] theorem balancedTensorOmegaEquiv_succ_tmul (k : ℕ) (a₀ a₁ a₂ : A) (w : BarPower R A k) :
    balancedTensorOmegaEquiv R A (k + 1)
        (BalancedTensor.tmul R A (a₀ ⊗ₜ[R] augMk R A a₁) (omegaSucc R A k (a₂ ⊗ₜ[R] w))) =
      omegaSucc R A (k + 1)
        (twist (R := R) a₀ ⊗ₜ[R]
            barSucc R A k (augMk R A (twistInv (R := R) (hmul R a₁ a₂)) ⊗ₜ[R] w) -
          hmul R a₀ a₁ ⊗ₜ[R] barSucc R A k (augMk R A a₂ ⊗ₜ[R] w)) := by
  change balancedOmegaSuccFwd R A k
    (BalancedTensor.tmul R A (a₀ ⊗ₜ[R] augMk R A a₁) (omegaSucc R A k (a₂ ⊗ₜ[R] w))) = _
  rw [balancedOmegaSuccFwd_tmul, twistInv_omegaSucc, twistInv_tmul, hsmulLeft_omegaDeg_succ_tmul,
    diffDeg_succ_tmul, diffDeg_succ_tmul, hsmulLeft_omegaDeg_succ_tmul,
    hsmulLeft_omegaDeg_succ_tmul, twistInv_twist, hmul_one, hmul_one, twist_barSucc, twist_barSucc,
    twist_tmul, twist_tmul, ← augMk_twist, ← augMk_twist, twist_twistInv, twist_twistInv,
    twist_twistInv, twist_twistInv, twist_twistInv, hmul_twistInv, ← map_sub]

/-- `balancedTensorOmegaEquiv n` is `(A, A)`-Hom-bilinear (and hence Hom-linear). -/
theorem isHomBilinear_balancedTensorOmegaEquiv :
    ∀ (n : ℕ), IsHomBilinear R A A (balancedTensorOmegaEquiv R A n).toLinearMap
  | 0 => isHomBilinear_omegaOneEquivDeg.comp (BalancedTensor.isHomBilinear_rid)
  | k + 1 => by
    have hmap : IsHomMap (balancedTensorOmegaEquiv R A (k + 1)).toLinearMap := by
      rw [isHomMap_def]; apply BalancedTensor.ext; intro m x
      induction m using TensorProduct.inductionOn with
      | tmul a₀ q =>
        rcases augMk_surjective q with ⟨a₁, rfl⟩
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, BalancedTensor.twist_tmul,
          twist_tmul, ← augMk_twist]
        change balancedOmegaSuccFwd R A k (BalancedTensor.tmul R A
            (twist (R := R) a₀ ⊗ₜ[R] augMk R A (twist (R := R) a₁)) (twist (R := R) x)) =
          twist (R := R) (balancedOmegaSuccFwd R A k
            (BalancedTensor.tmul R A (a₀ ⊗ₜ[R] augMk R A a₁) x))
        rw [balancedOmegaSuccFwd_tmul, balancedOmegaSuccFwd_tmul, map_sub, ← twist_hsmulLeft,
          ← twist_hsmulLeft, ← diffDeg_twist, ← diffDeg_twist, ← twist_hsmulLeft, twist_twistInv,
          twistInv_twist, hmul_twist]
      | add _ _ hm₁ hm₂ => simp only [BalancedTensor.add_tmul, map_add, LinearMap.comp_apply,
          hm₁, hm₂]
    refine (isHomBilinear_iff _).mpr ⟨hmap, fun b z ↦ ?_, fun z c ↦ ?_⟩
    · induction z using BalancedTensor.induction_on with
      | tmul m x =>
        induction m using TensorProduct.inductionOn with
        | tmul a₀ q =>
          rcases augMk_surjective q with ⟨a₁, rfl⟩
          simp only [LinearEquiv.coe_coe, BalancedTensor.hsmulLeft_tmul,
            hsmulLeft_augQuotTensor_tmul, ← augMk_twist]
          change balancedOmegaSuccFwd R A k (BalancedTensor.tmul R A
              (hmul R (twistInv (R := R) (twistInv (R := R) b)) a₀ ⊗ₜ[R]
                augMk R A (twist (R := R) a₁)) (twist (R := R) x)) =
            hsmulLeft R b (balancedOmegaSuccFwd R A k
              (BalancedTensor.tmul R A (a₀ ⊗ₜ[R] augMk R A a₁) x))
          rw [balancedOmegaSuccFwd_tmul, balancedOmegaSuccFwd_tmul, hsmulLeft_sub,
            hsmulLeft_hsmulLeft, hsmulLeft_hsmulLeft, twistInv_twist, ← hmul_twist, twist_twistInv,
            ← diffDeg_twist, ← diffDeg_twist, ← twist_hsmulLeft, twist_twistInv,
            show hmul R (hmul R (twistInv (R := R) (twistInv (R := R) b)) a₀) (twist (R := R) a₁) =
              hmul R (twistInv (R := R) b) (hmul R a₀ a₁) by
                simpa only [twist_twistInv] using
                  (hom_assoc (R := R) (twistInv (R := R) (twistInv (R := R) b)) a₀ a₁).symm]
        | add _ _ hm₁ hm₂ => simp only [BalancedTensor.add_tmul, hsmulLeft_add, map_add, hm₁, hm₂]
      | add _ _ hz₁ hz₂ => simp only [hsmulLeft_add, map_add, hz₁, hz₂]
    · induction z using BalancedTensor.induction_on with
      | tmul m x =>
        induction m using TensorProduct.inductionOn with
        | tmul a₀ q =>
          rcases augMk_surjective q with ⟨a₁, rfl⟩
          simp only [LinearEquiv.coe_coe, BalancedTensor.hsmulRight_tmul, twist_tmul, ← augMk_twist]
          change balancedOmegaSuccFwd R A k (BalancedTensor.tmul R A
              (twist (R := R) a₀ ⊗ₜ[R] augMk R A (twist (R := R) a₁))
              (hsmulRight R x (twistInv (R := R) c))) =
            hsmulRight R (balancedOmegaSuccFwd R A k
              (BalancedTensor.tmul R A (a₀ ⊗ₜ[R] augMk R A a₁) x)) c
          rw [balancedOmegaSuccFwd_tmul, balancedOmegaSuccFwd_tmul, sub_hsmulRight,
            hsmulRight_hsmulLeft, hsmulRight_hsmulLeft, hsmulRight_diffDeg_succ,
            hsmulRight_diffDeg_succ, hsmulLeft_add, hsmulLeft_add, hsmulLeft_smul, hsmulLeft_smul,
            hsmulLeft_appendOmega, hsmulLeft_appendOmega, hsmulLeft_hsmulLeft, twistInv_twist,
            twist_twistInv, hmul_twist, ← twistInv_hsmulRight, ← hsmulRight_hsmulLeft]
          abel
        | add _ _ hm₁ hm₂ => simp only [BalancedTensor.add_tmul, add_hsmulRight, map_add, hm₁, hm₂]
      | add _ _ hz₁ hz₂ => simp only [add_hsmulRight, map_add, hz₁, hz₂]

theorem isHomMap_balancedTensorOmegaEquiv (n : ℕ) :
    IsHomMap (balancedTensorOmegaEquiv R A n).toLinearMap :=
  (isHomBilinear_balancedTensorOmegaEquiv n).isHomMap

end HomBimoduleOmega

end Papers.arxiv_1905_10639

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

public import Papers.arxiv_1905_10639.UniversalDCForms
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Universal Differential Calculus `Ω(A)` and Its Universal Property

Completion of Section 3 ("Universal Differential Calculus of a Monoidal Hom-Algebra") of Serkan
Karaçuha, *Covariant Differential Calculus Over Monoidal Hom-Hopf Algebras* (`arXiv:1905.10639v1`),
over any commutative ring `R`.

## Source correspondence

- `main.tex` (`arXiv:1905.10639v1`), Section 3 (lines 252–372):
  - Bar and form concatenation (`concatBar`, `concatOmega`), graded Hom-multiplication `mulDeg`
    (eq. 3.2, lines 271–301), and graded Leibniz rule `diffDeg_mulDeg` (lines 304–353).
  - Universal differential calculus `UniversalDC R A := ⨁ n : ℕ, OmegaDeg R A n` with
    `instMonoidalHomAlgebraUniversalDC`, `instGradedMonoidalHomAlgebraUniversalDC`,
    `universalι₀`, `universalDiff`, `instHomDCUniversalDC`, monomial identification
    `lof_omegaMonomial_eq_monomialDC` (line 240), derivative identity `universalDiff_monomialDC`
    (eq. 3.3, lines 354–368), and explicit `n = 2`, `n = 3`, and general `n ≥ 4` right-action
    formulas on `OmegaDeg` (`hsmulRight_omegaMonomial_two`, `hsmulRight_omegaMonomial_three`,
    `hsmulRight_omegaMonomial_succ_succ`, lines 252–269).
  - Universal property of `Ω(A)` (lines 369–372): `universalDCMorphism`,
    `universalDCMorphism_ι₀`, `universalDCMorphism_monomialDC`, `isHomMap_universalDCMorphism`,
    `universalDCMorphism_hmul`, `universalDCMorphism_extDiff`, `universalDCMorphism_surjective`,
    `isDifferentialHomIdeal_ker_universalDCMorphism`, and the graded Hom-DC isomorphism
    `universalDCQuotientEquiv`.

## Formalization notes

Line 297 of `main.tex` prints `d(a_{n-1}a_{n-1})` for `d(a_{n-1}a_n)`; line 288 and eqs.
(3.1)–(3.2) use `d(a_{n-1}a_n)`.
-/

public section

namespace Papers.arxiv_1905_10639

open MonoidalHom
open scoped TensorProduct DirectSum

/-! ### 1. Degree casts for `BarPower` and `OmegaDeg` -/

section DegreeCasts
variable (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]

/-- Degree-transport `R`-linear equivalence `BarPower R A n ≃ₗ[R] BarPower R A m`. -/
@[expose] def castBar {n m : ℕ} (h : n = m) : BarPower R A n ≃ₗ[R] BarPower R A m :=
  h ▸ LinearEquiv.refl R (BarPower R A n)

/-- Degree-transport `R`-linear equivalence `OmegaDeg R A n ≃ₗ[R] OmegaDeg R A m`. -/
@[expose] def castOmega {n m : ℕ} (h : n = m) : OmegaDeg R A n ≃ₗ[R] OmegaDeg R A m :=
  h ▸ LinearEquiv.refl R (OmegaDeg R A n)

variable {R A}

@[simp] theorem castBar_rfl {n : ℕ} (w : BarPower R A n) : castBar R A rfl w = w := rfl

@[simp] theorem castBar_trans {n m k : ℕ} (h₁ : n = m) (h₂ : m = k) (w : BarPower R A n) :
    castBar R A h₂ (castBar R A h₁ w) = castBar R A (h₁.trans h₂) w := by
  subst h₁; subst h₂; rfl

theorem castBar_twist {n m : ℕ} (h : n = m) (w : BarPower R A n) :
    castBar R A h (twist (R := R) w) = twist (R := R) (castBar R A h w) := by
  subst h; rfl

theorem castBar_twistInv {n m : ℕ} (h : n = m) (w : BarPower R A n) :
    castBar R A h (twistInv (R := R) w) = twistInv (R := R) (castBar R A h w) := by
  subst h; rfl

theorem castBar_barSucc {n m : ℕ} (h : n = m) (u : AugQuot R A) (w : BarPower R A n) :
    castBar R A (congrArg Nat.succ h) (barSucc R A n (u ⊗ₜ[R] w)) =
      barSucc R A m (u ⊗ₜ[R] castBar R A h w) := by
  subst h; rfl

theorem castBar_appendBar {n m : ℕ} (h : n = m) (w : BarPower R A n) (q : AugQuot R A) :
    castBar R A (congrArg Nat.succ h) (appendBar R A n w q) =
      appendBar R A m (castBar R A h w) q := by
  subst h; rfl

@[simp] theorem castOmega_rfl {n : ℕ} (x : OmegaDeg R A n) : castOmega R A rfl x = x := rfl

@[simp] theorem castOmega_trans {n m k : ℕ} (h₁ : n = m) (h₂ : m = k) (x : OmegaDeg R A n) :
    castOmega R A h₂ (castOmega R A h₁ x) = castOmega R A (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

theorem castOmega_twist {n m : ℕ} (h : n = m) (x : OmegaDeg R A n) :
    castOmega R A h (twist (R := R) x) = twist (R := R) (castOmega R A h x) := by
  subst h; rfl

theorem castOmega_twistInv {n m : ℕ} (h : n = m) (x : OmegaDeg R A n) :
    castOmega R A h (twistInv (R := R) x) = twistInv (R := R) (castOmega R A h x) := by
  subst h; rfl

theorem castOmega_omegaSucc {n m : ℕ} (h : n = m) (a₀ : A) (w : BarPower R A n) :
    castOmega R A (congrArg Nat.succ h) (omegaSucc R A n (a₀ ⊗ₜ[R] w)) =
      omegaSucc R A m (a₀ ⊗ₜ[R] castBar R A h w) := by
  subst h; rfl

theorem castOmega_diffDeg {n m : ℕ} (h : n = m) (x : OmegaDeg R A n) :
    castOmega R A (congrArg Nat.succ h) (diffDeg R A n x) =
      diffDeg R A m (castOmega R A h x) := by
  subst h; rfl

theorem castOmega_hsmulLeft {n m : ℕ} (h : n = m) (a : A) (x : OmegaDeg R A n) :
    castOmega R A h (hsmulLeft R a x) = hsmulLeft R a (castOmega R A h x) := by
  subst h; rfl

theorem castOmega_hsmulRight {n m : ℕ} (h : n = m) (x : OmegaDeg R A n) (b : A) :
    castOmega R A h (hsmulRight R x b) = hsmulRight R (castOmega R A h x) b := by
  subst h; rfl

theorem castOmega_appendOmega {n m : ℕ} (h : n = m) (x : OmegaDeg R A (n + 1)) (q : AugQuot R A) :
    castOmega R A (congrArg (· + 2) h) (appendOmega R A n x q) =
      appendOmega R A m (castOmega R A (congrArg Nat.succ h) x) q := by
  subst h; rfl

theorem lof_castOmega {n m : ℕ} (h : n = m) (x : OmegaDeg R A n) :
    DirectSum.lof R ℕ (OmegaDeg R A) m (castOmega R A h x) =
      DirectSum.lof R ℕ (OmegaDeg R A) n x := by
  subst h; rfl

end DegreeCasts

/-! ### 2. Bar concatenation `concatBar` and form concatenation `concatOmega` -/

section ConcatOps
variable (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]

/-- Right-associated Hom-concatenation of bar powers `BarPower R A a` and `BarPower R A b`,
modeling `(dw)(dy)` in a Hom-DC (`b + a + 1` avoids casts during recursion on `a`). -/
def concatBar : ∀ (a b : ℕ), BarPower R A a →ₗ[R] BarPower R A b →ₗ[R] BarPower R A (b + a + 1)
  | 0, b => LinearMap.mk₂ R
      (fun (u : BarPower R A 0) (y : BarPower R A b) ↦
        barSucc R A b ((barZero R A).symm u ⊗ₜ[R] y))
      (fun u₁ u₂ y ↦ by rw [map_add, TensorProduct.add_tmul, map_add])
      (fun r u y ↦ by rw [map_smul, ← TensorProduct.smul_tmul', map_smul])
      (fun u y₁ y₂ ↦ by rw [TensorProduct.tmul_add, map_add])
      (fun r u y ↦ by rw [TensorProduct.tmul_smul, map_smul])
  | a + 1, b => (TensorProduct.lift <| LinearMap.mk₂ R
      (fun (u : AugQuot R A) (w : BarPower R A a) ↦
        (barSucc R A (b + a + 1)).toLinearMap.comp
          ((TensorProduct.mk R (AugQuot R A) (BarPower R A (b + a + 1)) (twist (R := R) u)).comp
            ((concatBar a b w).comp (twistInv (R := R) (M := BarPower R A b)).toLinearMap)))
      (fun u₁ u₂ w ↦ by ext y; simp [map_add])
      (fun r u w ↦ by ext y; simp [map_smul])
      (fun u w₁ w₂ ↦ by ext y; simp [map_add])
      (fun r u w ↦ by ext y; simp [map_smul])).comp
      (barSucc R A a).symm.toLinearMap

variable {R A}

@[simp] theorem concatBar_zero (b : ℕ) (u : AugQuot R A) (y : BarPower R A b) :
    concatBar R A 0 b (barZero R A u) y = barSucc R A b (u ⊗ₜ[R] y) := by rfl

@[simp] theorem concatBar_succ_tmul (a b : ℕ) (u : AugQuot R A) (w : BarPower R A a)
    (y : BarPower R A b) :
    concatBar R A (a + 1) b (barSucc R A a (u ⊗ₜ[R] w)) y =
      barSucc R A (b + a + 1) (twist (R := R) u ⊗ₜ[R]
        concatBar R A a b w (twistInv (R := R) y)) := by rfl

@[simp] theorem concatBar_twist : ∀ (a b : ℕ) (w : BarPower R A a) (y : BarPower R A b),
    concatBar R A a b (twist (R := R) w) (twist (R := R) y) =
      twist (R := R) (concatBar R A a b w y)
  | 0, b, w, y => by
    have hw : w = barZero R A ((barZero R A).symm w) := rfl
    rw [hw, twist_barZero, concatBar_zero, concatBar_zero, twist_barSucc, twist_tmul]
  | a + 1, b, x, y => by
    induction x using BarPower.induction_on_succ with
    | tmul u w =>
      rw [twist_barSucc, twist_tmul, concatBar_succ_tmul, concatBar_succ_tmul,
        twist_barSucc (b + a + 1), twist_tmul, twistInv_twist, ← twist_twistInv (R := R) y,
        concatBar_twist a b w (twistInv (R := R) y), twistInv_twist]
    | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

@[simp] theorem concatBar_twistInv (a b : ℕ) (w : BarPower R A a) (y : BarPower R A b) :
    concatBar R A a b (twistInv (R := R) w) (twistInv (R := R) y) =
      twistInv (R := R) (concatBar R A a b w y) := by
  apply (twist (R := R) (M := BarPower R A (b + a + 1))).injective
  rw [← concatBar_twist, twist_twistInv, twist_twistInv, twist_twistInv]

theorem castBar_concatBar_zero_right : ∀ (a : ℕ) (w : BarPower R A a) (q : AugQuot R A),
    castBar R A (by omega : 0 + a + 1 = a + 1) (concatBar R A a 0 w (barZero R A q)) =
      appendBar R A a w q
  | 0, w, q => by
    have hw : w = barZero R A ((barZero R A).symm w) := rfl
    rw [hw, concatBar_zero, appendBar_zero, castBar_rfl]
  | a + 1, x, q => by
    induction x using BarPower.induction_on_succ with
    | tmul u w =>
      rw [concatBar_succ_tmul, twistInv_barZero, appendBar_succ_tmul,
        castBar_barSucc (by omega : 0 + a + 1 = a + 1), castBar_concatBar_zero_right a w]
    | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

theorem castBar_appendBar_concatBar :
    ∀ (a b : ℕ) (w : BarPower R A a) (y : BarPower R A b) (q : AugQuot R A),
      castBar R A (by omega : b + a + 1 + 1 = b + 1 + a + 1)
          (appendBar R A (b + a + 1) (concatBar R A a b w y) q) =
        concatBar R A a (b + 1) (twist (R := R) w) (appendBar R A b y (twistInv (R := R) q))
  | 0, b, w, y, q => by
    have hw : w = barZero R A ((barZero R A).symm w) := rfl
    rw [hw, twist_barZero, concatBar_zero, concatBar_zero, appendBar_succ_tmul, castBar_rfl]
  | a + 1, b, x, y, q => by
    induction x using BarPower.induction_on_succ with
    | tmul u w =>
      rw [twist_barSucc, twist_tmul, concatBar_succ_tmul, concatBar_succ_tmul]
      change castBar R A _ (appendBar R A ((b + a + 1) + 1) _ q) = _
      rw [appendBar_succ_tmul, castBar_barSucc (by omega : b + a + 1 + 1 = b + 1 + a + 1),
        castBar_appendBar_concatBar a b w (twistInv (R := R) y) (twistInv (R := R) q),
        appendBar_twistInv]
    | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

theorem castBar_concatBar_succ_right :
    ∀ (a b : ℕ) (w : BarPower R A a) (q : AugQuot R A) (y : BarPower R A b),
      castBar R A (by omega : b + 1 + a + 1 = b + (a + 1) + 1)
          (concatBar R A a (b + 1) w (barSucc R A b (q ⊗ₜ[R] y))) =
        concatBar R A (a + 1) b (appendBar R A a (twistInv (R := R) w) q) (twist (R := R) y)
  | 0, b, w, q, y => by
    have hw : w = barZero R A ((barZero R A).symm w) := rfl
    rw [hw, twistInv_barZero, concatBar_zero, appendBar_zero, concatBar_succ_tmul,
      twist_twistInv, concatBar_zero, twistInv_twist, castBar_rfl]
  | a + 1, b, x, q, y => by
    induction x using BarPower.induction_on_succ with
    | tmul u w =>
      rw [concatBar_succ_tmul, twistInv_barSucc, twistInv_tmul, twistInv_barSucc, twistInv_tmul,
        appendBar_succ_tmul, concatBar_succ_tmul, twist_twistInv, twistInv_twist,
        castBar_barSucc (by omega : b + 1 + a + 1 = b + (a + 1) + 1),
        castBar_concatBar_succ_right a b w (twistInv (R := R) q) (twistInv (R := R) y),
        twist_twistInv]
    | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

theorem castBar_concatBar_assoc :
    ∀ (a b c : ℕ) (u : BarPower R A a) (v : BarPower R A b) (w : BarPower R A c),
      castBar R A (by omega : c + (b + a + 1) + 1 = c + b + 1 + a + 1)
          (concatBar R A (b + a + 1) c (concatBar R A a b u v) (twist (R := R) w)) =
        concatBar R A a (c + b + 1) (twist (R := R) u) (concatBar R A b c v w)
  | 0, b, c, u, v, w => by
    have hu : u = barZero R A ((barZero R A).symm u) := rfl
    rw [hu, twist_barZero, concatBar_zero, concatBar_zero, concatBar_succ_tmul, twistInv_twist,
      castBar_rfl]
  | a + 1, b, c, x, v, w => by
    induction x using BarPower.induction_on_succ with
    | tmul q u =>
      rw [twist_barSucc, twist_tmul, concatBar_succ_tmul, concatBar_succ_tmul]
      change castBar R A _ (concatBar R A ((b + a + 1) + 1) c _ _) = _
      rw [concatBar_succ_tmul,
        castBar_barSucc (by omega : c + (b + a + 1) + 1 = c + b + 1 + a + 1),
        twistInv_twist, ← twist_twistInv (R := R) w,
        castBar_concatBar_assoc a b c u (twistInv (R := R) v) (twistInv (R := R) w),
        concatBar_twistInv, twist_twistInv]
    | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

variable (R A) in
/-- Right-associated concatenation of an `n`-form in `OmegaDeg R A n` with a bar power
`BarPower R A k`, modeling `ω · (dy)` in `Ω(A)` (`k + n + 1` avoids casts in recursion on `n`). -/
def concatOmega : ∀ (n k : ℕ), OmegaDeg R A n →ₗ[R] BarPower R A k →ₗ[R] OmegaDeg R A (k + n + 1)
  | 0, k => LinearMap.mk₂ R
      (fun (a₀ : OmegaDeg R A 0) (y : BarPower R A k) ↦
        omegaSucc R A k ((omegaZero R A).symm a₀ ⊗ₜ[R] y))
      (fun a₁ a₂ y ↦ by rw [map_add, TensorProduct.add_tmul, map_add])
      (fun r a₀ y ↦ by rw [map_smul, ← TensorProduct.smul_tmul', map_smul])
      (fun a₀ y₁ y₂ ↦ by rw [TensorProduct.tmul_add, map_add])
      (fun r a₀ y ↦ by rw [TensorProduct.tmul_smul, map_smul])
  | n + 1, k => (TensorProduct.lift <| LinearMap.mk₂ R
      (fun (a₀ : A) (w : BarPower R A n) ↦
        (omegaSucc R A (k + n + 1)).toLinearMap.comp
          ((TensorProduct.mk R A (BarPower R A (k + n + 1)) (twist (R := R) a₀)).comp
            ((concatBar R A n k w).comp (twistInv (R := R) (M := BarPower R A k)).toLinearMap)))
      (fun a₁ a₂ w ↦ by ext y; simp [map_add])
      (fun r a₀ w ↦ by ext y; simp [map_smul])
      (fun a₀ w₁ w₂ ↦ by ext y; simp [map_add])
      (fun r a₀ w ↦ by ext y; simp [map_smul])).comp
      (omegaSucc R A n).symm.toLinearMap

@[simp] theorem concatOmega_zero (k : ℕ) (a₀ : A) (y : BarPower R A k) :
    concatOmega R A 0 k (omegaZero R A a₀) y = omegaSucc R A k (a₀ ⊗ₜ[R] y) := by rfl

@[simp] theorem concatOmega_succ_tmul (n k : ℕ) (a₀ : A) (w : BarPower R A n)
    (y : BarPower R A k) :
    concatOmega R A (n + 1) k (omegaSucc R A n (a₀ ⊗ₜ[R] w)) y =
      omegaSucc R A (k + n + 1) (twist (R := R) a₀ ⊗ₜ[R]
        concatBar R A n k w (twistInv (R := R) y)) := by rfl

@[simp] theorem concatOmega_twist : ∀ (n k : ℕ) (x : OmegaDeg R A n) (y : BarPower R A k),
    concatOmega R A n k (twist (R := R) x) (twist (R := R) y) =
      twist (R := R) (concatOmega R A n k x y)
  | 0, k, x, y => by
    have hx : x = omegaZero R A ((omegaZero R A).symm x) := rfl
    rw [hx, twist_omegaZero, concatOmega_zero, concatOmega_zero, twist_omegaSucc, twist_tmul]
  | n + 1, k, x, y => by
    induction x using OmegaDeg.induction_on_succ with
    | tmul a₀ w =>
      rw [twist_omegaSucc, twist_tmul, concatOmega_succ_tmul, concatOmega_succ_tmul,
        twist_omegaSucc (k + n + 1), twist_tmul, twistInv_twist, ← twist_twistInv (R := R) y,
        concatBar_twist, twistInv_twist]
    | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

@[simp] theorem concatOmega_twistInv (n k : ℕ) (x : OmegaDeg R A n) (y : BarPower R A k) :
    concatOmega R A n k (twistInv (R := R) x) (twistInv (R := R) y) =
      twistInv (R := R) (concatOmega R A n k x y) := by
  apply (twist (R := R) (M := OmegaDeg R A (k + n + 1))).injective
  rw [← concatOmega_twist, twist_twistInv, twist_twistInv, twist_twistInv]

theorem diffDeg_concatOmega : ∀ (n k : ℕ) (x : OmegaDeg R A n) (y : BarPower R A k),
    diffDeg R A (k + n + 1) (concatOmega R A n k x y) =
      concatOmega R A (n + 1) k (diffDeg R A n x) y
  | 0, k, x, y => by
    have hx : x = omegaZero R A ((omegaZero R A).symm x) := rfl
    rw [hx, concatOmega_zero, diffDeg_succ_tmul, diffDeg_zero, concatOmega_succ_tmul,
      twist_one, concatBar_zero]
  | n + 1, k, x, y => by
    induction x using OmegaDeg.induction_on_succ with
    | tmul a₀ w =>
      rw [concatOmega_succ_tmul, diffDeg_succ_tmul]
      change diffDeg R A ((k + n + 1) + 1) _ = _
      rw [diffDeg_succ_tmul, concatOmega_succ_tmul, concatBar_succ_tmul, twistInv_twist,
        twist_one, ← augMk_twist, twist_twistInv, concatBar_twistInv]; rfl
    | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

theorem castOmega_concatOmega_zero_right (n : ℕ) (x : OmegaDeg R A (n + 1)) (q : AugQuot R A) :
    castOmega R A (by omega : 0 + (n + 1) + 1 = n + 2)
        (concatOmega R A (n + 1) 0 x (barZero R A q)) =
      appendOmega R A n x q := by
  induction x using OmegaDeg.induction_on_succ with
  | tmul a₀ w =>
    rw [concatOmega_succ_tmul, twistInv_barZero, appendOmega_tmul,
      castOmega_omegaSucc (by omega : 0 + n + 1 = n + 1), castBar_concatBar_zero_right]
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

theorem castOmega_appendOmega_concatOmega :
    ∀ (n k : ℕ) (x : OmegaDeg R A n) (y : BarPower R A k) (q : AugQuot R A),
      castOmega R A (by omega : k + n + 2 = k + 1 + n + 1)
          (appendOmega R A (k + n) (concatOmega R A n k x y) q) =
        concatOmega R A n (k + 1) (twist (R := R) x) (appendBar R A k y (twistInv (R := R) q))
  | 0, k, x, y, q => by
    have hx : x = omegaZero R A ((omegaZero R A).symm x) := rfl
    rw [hx, twist_omegaZero, concatOmega_zero, concatOmega_zero]
    change castOmega R A _ (appendOmega R A k _ q) = _
    rw [appendOmega_tmul, castOmega_rfl]
  | n + 1, k, x, y, q => by
    induction x using OmegaDeg.induction_on_succ with
    | tmul a₀ w =>
      rw [twist_omegaSucc, twist_tmul, concatOmega_succ_tmul, concatOmega_succ_tmul]
      change castOmega R A _ (appendOmega R A (k + n + 1) _ q) = _
      rw [appendOmega_tmul, castOmega_omegaSucc (by omega : k + n + 1 + 1 = k + 1 + n + 1),
        castBar_appendBar_concatBar, appendBar_twistInv]
    | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

theorem castOmega_concatOmega_succ_right :
    ∀ (n k : ℕ) (x : OmegaDeg R A n) (q : AugQuot R A) (y : BarPower R A k),
      castOmega R A (by omega : k + 1 + n + 1 = k + (n + 1) + 1)
          (concatOmega R A n (k + 1) x (barSucc R A k (q ⊗ₜ[R] y))) =
        concatOmega R A (n + 1) k
          (castOmega R A (by omega : 0 + n + 1 = n + 1)
            (concatOmega R A n 0 (twistInv (R := R) x) (barZero R A q)))
          (twist (R := R) y)
  | 0, k, x, q, y => by
    have hx : x = omegaZero R A ((omegaZero R A).symm x) := rfl
    rw [hx, twistInv_omegaZero, concatOmega_zero, concatOmega_zero, castOmega_rfl, castOmega_rfl,
      concatOmega_succ_tmul, twist_twistInv, concatBar_zero, twistInv_twist]
  | n + 1, k, x, q, y => by
    induction x using OmegaDeg.induction_on_succ with
    | tmul a₀ w =>
      rw [concatOmega_succ_tmul, twistInv_omegaSucc, twistInv_tmul, concatOmega_succ_tmul,
        twist_twistInv, twistInv_barZero,
        castOmega_omegaSucc (by omega : 0 + n + 1 = n + 1), castBar_concatBar_zero_right,
        concatOmega_succ_tmul, twistInv_twist, twistInv_barSucc, twistInv_tmul,
        castOmega_omegaSucc (by omega : k + 1 + n + 1 = k + (n + 1) + 1),
        castBar_concatBar_succ_right, twist_twistInv]
    | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

theorem castOmega_concatOmega_concatBar :
    ∀ (n a b : ℕ) (x : OmegaDeg R A n) (y : BarPower R A a) (z : BarPower R A b),
      castOmega R A (by omega : b + (a + n + 1) + 1 = b + a + 1 + n + 1)
          (concatOmega R A (a + n + 1) b (concatOmega R A n a x y) (twist (R := R) z)) =
        concatOmega R A n (b + a + 1) (twist (R := R) x) (concatBar R A a b y z)
  | 0, a, b, x, y, z => by
    have hx : x = omegaZero R A ((omegaZero R A).symm x) := rfl
    rw [hx, twist_omegaZero, concatOmega_zero, concatOmega_zero, concatOmega_succ_tmul,
      twistInv_twist, castOmega_rfl]
  | n + 1, a, b, x, y, z => by
    induction x using OmegaDeg.induction_on_succ with
    | tmul a₀ w =>
      rw [twist_omegaSucc, twist_tmul, concatOmega_succ_tmul, concatOmega_succ_tmul]
      change castOmega R A _ (concatOmega R A ((a + n + 1) + 1) b _ _) = _
      rw [concatOmega_succ_tmul, castOmega_omegaSucc (by omega : b + (a + n + 1) + 1 =
          b + a + 1 + n + 1), twistInv_twist, ← twist_twistInv (R := R) z,
        castBar_concatBar_assoc, concatBar_twistInv, twist_twistInv]
    | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

end ConcatOps

/-! ### 3. Graded Hom-multiplication `mulDeg`, graded Leibniz rule, and Hom-associativity -/

section GradedMul
variable (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]

/-- Graded Hom-multiplication `mulDeg n m : Ω^n(A) →ₗ[R] Ω^m(A) →ₗ[R] Ω^{n + m}(A)` matching
eq. (3.2) (`main.tex:273–277`): `ω · b₀` for `m = 0` and `(α⁻¹(ω) · b₀) · α(w)` for `m = k + 1`. -/
def mulDeg : ∀ (n m : ℕ), OmegaDeg R A n →ₗ[R] OmegaDeg R A m →ₗ[R] OmegaDeg R A (n + m)
  | n, 0 => LinearMap.mk₂ R
      (fun (x : OmegaDeg R A n) (b : OmegaDeg R A 0) ↦
        hsmulRight R x ((omegaZero R A).symm b))
      (fun _ _ _ ↦ add_hsmulRight _ _ _)
      (fun _ _ _ ↦ smul_hsmulRight _ _ _)
      (fun _ _ _ ↦ by rw [map_add, hsmulRight_add])
      (fun _ _ _ ↦ by rw [map_smul, hsmulRight_smul])
  | n, k + 1 =>
    let step : OmegaDeg R A n →ₗ[R] (A ⊗[R] BarPower R A k) →ₗ[R] OmegaDeg R A (n + (k + 1)) :=
      { toFun := fun x ↦ TensorProduct.lift <| LinearMap.mk₂ R
          (fun (b₀ : A) (w : BarPower R A k) ↦
            castOmega R A (by omega : k + n + 1 = n + (k + 1))
              (concatOmega R A n k (hsmulRight R (twistInv (R := R) x) b₀) (twist (R := R) w)))
          (fun _ _ _ ↦ by simp [hsmulRight_add])
          (fun _ _ _ ↦ by simp [hsmulRight_smul])
          (fun _ _ _ ↦ by simp)
          (fun _ _ _ ↦ by simp)
        map_add' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
          simp [add_hsmulRight]
        map_smul' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
          simp [smul_hsmulRight] }
    (LinearMap.lcomp R (OmegaDeg R A (n + (k + 1))) (omegaSucc R A k).symm.toLinearMap).comp step

variable {R A}

@[simp] theorem mulDeg_zero_right (n : ℕ) (x : OmegaDeg R A n) (b : A) :
    mulDeg R A n 0 x (omegaZero R A b) = hsmulRight R x b := by rfl

@[simp] theorem mulDeg_succ_right_tmul (n k : ℕ) (x : OmegaDeg R A n) (b₀ : A)
    (w : BarPower R A k) :
    mulDeg R A n (k + 1) x (omegaSucc R A k (b₀ ⊗ₜ[R] w)) =
      castOmega R A (by omega : k + n + 1 = n + (k + 1))
        (concatOmega R A n k (hsmulRight R (twistInv (R := R) x) b₀) (twist (R := R) w)) := by rfl

theorem mulDeg_zero_left : ∀ (m : ℕ) (a : A) (y : OmegaDeg R A m),
    castOmega R A (Nat.zero_add m) (mulDeg R A 0 m (omegaZero R A a) y) = hsmulLeft R a y
  | 0, a, y => by
    have hy : y = omegaZero R A ((omegaZero R A).symm y) := rfl
    rw [hy, mulDeg_zero_right, hsmulRight_omegaDeg_zero, hsmulLeft_omegaDeg_zero, castOmega_rfl]
  | k + 1, a, y => by
    induction y using OmegaDeg.induction_on_succ with
    | tmul b₀ w =>
      rw [mulDeg_succ_right_tmul, twistInv_omegaZero, hsmulRight_omegaDeg_zero, concatOmega_zero,
        castOmega_trans, castOmega_rfl, hsmulLeft_omegaDeg_succ_tmul]
    | add _ _ hy₁ hy₂ => simp only [map_add, hsmulLeft_add, hy₁, hy₂]

theorem mulDeg_twist : ∀ (n m : ℕ) (x : OmegaDeg R A n) (y : OmegaDeg R A m),
    mulDeg R A n m (twist (R := R) x) (twist (R := R) y) =
      twist (R := R) (mulDeg R A n m x y)
  | n, 0, x, y => by
    have hy : y = omegaZero R A ((omegaZero R A).symm y) := rfl
    rw [hy, twist_omegaZero, mulDeg_zero_right, mulDeg_zero_right, twist_hsmulRight]
  | n, k + 1, x, y => by
    induction y using OmegaDeg.induction_on_succ with
    | tmul b₀ w =>
      rw [twist_omegaSucc, twist_tmul, mulDeg_succ_right_tmul, mulDeg_succ_right_tmul,
        twistInv_twist, ← twist_twistInv (R := R) x, twist_hsmulRight, twistInv_twist,
        concatOmega_twist, castOmega_twist]
    | add _ _ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]

theorem mulDeg_twistInv (n m : ℕ) (x : OmegaDeg R A n) (y : OmegaDeg R A m) :
    mulDeg R A n m (twistInv (R := R) x) (twistInv (R := R) y) =
      twistInv (R := R) (mulDeg R A n m x y) := by
  apply (twist (R := R) (M := OmegaDeg R A (n + m))).injective
  rw [← mulDeg_twist, twist_twistInv, twist_twistInv, twist_twistInv]

theorem mulDeg_one_right (n : ℕ) (x : OmegaDeg R A n) :
    mulDeg R A n 0 x (omegaZero R A (one (R := R) (A := A))) = twist (R := R) x := by
  rw [mulDeg_zero_right, hsmulRight_one]

theorem mulDeg_one_left (m : ℕ) (y : OmegaDeg R A m) :
    castOmega R A (Nat.zero_add m)
        (mulDeg R A 0 m (omegaZero R A (one (R := R) (A := A))) y) =
      twist (R := R) y := by
  rw [mulDeg_zero_left, one_hsmulLeft]

/-- Graded Leibniz rule on `OmegaDeg` (`main.tex:304–353`):
`d(x · y) = d(x) · y + (-1)^n • x · d(y)` (up to `n + m + 1 = (n + 1) + m`). -/
theorem diffDeg_mulDeg : ∀ (n m : ℕ) (x : OmegaDeg R A n) (y : OmegaDeg R A m),
    diffDeg R A (n + m) (mulDeg R A n m x y) =
      castOmega R A (by omega : (n + 1) + m = n + m + 1)
          (mulDeg R A (n + 1) m (diffDeg R A n x) y) +
        (-1 : R) ^ n • mulDeg R A n (m + 1) x (diffDeg R A m y)
  | 0, 0, x, y => by
    have hx : x = omegaZero R A ((omegaZero R A).symm x) := rfl
    have hy : y = omegaZero R A ((omegaZero R A).symm y) := rfl
    rw [hx, hy, mulDeg_zero_right, hsmulRight_omegaDeg_zero, diffDeg_zero, diffDeg_zero,
      diffDeg_zero, mulDeg_zero_right, hsmulRight_omegaDeg_one_tmul, mulDeg_succ_right_tmul,
      twistInv_omegaZero, hsmulRight_omegaDeg_zero, hmul_one, twist_twistInv, twist_barZero,
      ← augMk_twist, twist_twistInv, concatOmega_zero, castOmega_rfl, castOmega_rfl,
      pow_zero, one_smul, twist_one, one_hmul, twist_twistInv, ← hmul_twistInv, map_sub]
    abel
  | k + 1, 0, x, y => by
    have hy : y = omegaZero R A ((omegaZero R A).symm y) := rfl
    rw [hy, mulDeg_zero_right, diffDeg_zero, mulDeg_zero_right, mulDeg_succ_right_tmul,
      hsmulRight_one, twist_twistInv, twist_barZero, ← augMk_twist, twist_twistInv,
      castOmega_rfl, castOmega_concatOmega_zero_right]
    have h := hsmulRight_diffDeg_succ k x ((omegaZero R A).symm y)
    have hs : -((-1 : R) ^ (k + 2)) = (-1 : R) ^ (k + 1) := by ring
    calc
      diffDeg R A (k + 1) (hsmulRight R x ((omegaZero R A).symm y))
          = hsmulRight R (diffDeg R A (k + 1) x) ((omegaZero R A).symm y) -
              (-1 : R) ^ (k + 2) • appendOmega R A k x (augMk R A ((omegaZero R A).symm y)) :=
        eq_sub_of_add_eq h.symm
      _ = hsmulRight R (diffDeg R A (k + 1) x) ((omegaZero R A).symm y) +
            (-1 : R) ^ (k + 1) • appendOmega R A k x (augMk R A ((omegaZero R A).symm y)) := by
        rw [sub_eq_add_neg, ← neg_smul, hs]
  | n, k + 1, x, y => by
    induction y using OmegaDeg.induction_on_succ with
    | tmul b₀ w =>
      have hm0 := diffDeg_mulDeg n 0 (twistInv (R := R) x) (omegaZero R A b₀)
      rw [mulDeg_zero_right, mulDeg_zero_right, castOmega_rfl, diffDeg_zero,
        mulDeg_succ_right_tmul, hsmulRight_one, twist_twistInv, twist_barZero, ← augMk_twist,
        twist_twistInv, diffDeg_twistInv] at hm0
      change diffDeg R A n (hsmulRight R (twistInv (R := R) x) b₀) = _ at hm0
      rw [mulDeg_succ_right_tmul, ← castOmega_diffDeg, diffDeg_concatOmega, hm0, map_add,
        LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_add, map_smul,
        mulDeg_succ_right_tmul, castOmega_trans, diffDeg_succ_tmul, mulDeg_succ_right_tmul,
        hsmulRight_one, twist_twistInv, twist_barSucc, twist_tmul, ← augMk_twist, twist_twistInv,
        twist_twistInv, ← castOmega_concatOmega_succ_right, castOmega_trans]
    | add _ _ hy₁ hy₂ =>
      simp only [map_add, smul_add, hy₁, hy₂]; abel

private lemma hsmulLeft_diffDeg_succ_eq (k : ℕ) (b₀ b₁ : A) (w : BarPower R A k) :
    hsmulLeft R b₀ (diffDeg R A (k + 1) (omegaSucc R A k (b₁ ⊗ₜ[R] w))) =
      omegaSucc R A (k + 1) (b₀ ⊗ₜ[R] barSucc R A k (augMk R A b₁ ⊗ₜ[R] w)) := by
  rw [diffDeg_succ_tmul, hsmulLeft_omegaDeg_succ_tmul, hmul_one, twist_twistInv, twist_barSucc,
    twist_tmul, ← augMk_twist, twist_twistInv, twist_twistInv]

private lemma mulDeg_hsmulLeft_diffDeg (n k : ℕ) (x : OmegaDeg R A n) (b₀ : A)
    (y : OmegaDeg R A (k + 1)) :
    mulDeg R A n (k + 2) x (hsmulLeft R b₀ (diffDeg R A (k + 1) y)) =
      mulDeg R A n (k + 2) (hsmulRight R (twistInv (R := R) x) b₀)
        (diffDeg R A (k + 1) (twist (R := R) y)) := by
  induction y using OmegaDeg.induction_on_succ with
  | tmul b₁ w =>
    rw [hsmulLeft_diffDeg_succ_eq, mulDeg_succ_right_tmul, twist_omegaSucc, twist_tmul,
      diffDeg_succ_tmul, mulDeg_succ_right_tmul, hsmulRight_one, twist_twistInv, twist_barSucc,
      twist_tmul, twist_barSucc, twist_tmul, ← augMk_twist, ← augMk_twist, twistInv_twist,
      twistInv_twist]
  | add _ _ hy₁ hy₂ => simp only [map_add, hsmulLeft_add, hy₁, hy₂]

private lemma mulDeg_appendOmega (n k : ℕ) (x : OmegaDeg R A n) (y : OmegaDeg R A (k + 1))
    (q : AugQuot R A) :
    mulDeg R A n (k + 2) (twist (R := R) x) (appendOmega R A k y q) =
      castOmega R A (by omega : n + (k + 1) + 1 = n + (k + 2))
        (appendOmega R A (n + k) (mulDeg R A n (k + 1) x y) (twist (R := R) q)) := by
  induction y using OmegaDeg.induction_on_succ with
  | tmul b₀ w =>
    rw [appendOmega_tmul, mulDeg_succ_right_tmul, mulDeg_succ_right_tmul, twistInv_twist,
      ← castOmega_appendOmega (by omega : k + n = n + k), castOmega_trans,
      ← appendBar_twist, twist_twistInv]
    have hstep := congrArg (castOmega R A (by omega : k + 1 + n + 1 = n + (k + 2)))
      (castOmega_appendOmega_concatOmega n k (hsmulRight R (twistInv (R := R) x) b₀)
        (twist (R := R) w) (twist (R := R) q))
    rw [castOmega_trans, twistInv_twist, ← twist_hsmulRight, twist_twistInv] at hstep
    exact hstep.symm
  | add _ _ hy₁ hy₂ => simp only [map_add, LinearMap.add_apply, hy₁, hy₂]

/-- Right `A`-Hom-associativity `(x · y) · α(c) = α(x) · (y · c)` for `mulDeg`. -/
theorem mulDeg_hsmulRight : ∀ (m n : ℕ) (x : OmegaDeg R A n) (y : OmegaDeg R A m) (c : A),
    hsmulRight R (mulDeg R A n m x y) (twist (R := R) c) =
      mulDeg R A n m (twist (R := R) x) (hsmulRight R y c)
  | 0, n, x, y, c => by
    have hy : y = omegaZero R A ((omegaZero R A).symm y) := rfl
    rw [hy, mulDeg_zero_right, hsmulRight_omegaDeg_zero, mulDeg_zero_right, hsmulRight_hmul,
      twistInv_twist]
  | 1, n, x, y, c => by
    induction y using OmegaDeg.induction_on_succ with
    | tmul b₀ w =>
      rcases augMk_surjective ((barZero R A).symm w) with ⟨b₁, hb₁⟩
      have hw : w = barZero R A (augMk R A b₁) := by
        simpa using (congrArg (barZero R A) hb₁).symm
      rw [hw]
      change hsmulRight R (mulDeg R A n (0 + 1) x _) (twist (R := R) c) =
        mulDeg R A n (0 + 1) (twist (R := R) x) _
      rw [mulDeg_succ_right_tmul, hsmulRight_omegaDeg_one_tmul, map_sub, map_sub,
        mulDeg_succ_right_tmul, mulDeg_succ_right_tmul, twistInv_twist,
        twist_barZero, twist_barZero, twist_barZero, ← augMk_twist, ← augMk_twist, ← augMk_twist,
        ← hmul_twist, twist_twistInv]
      cases n with
      | zero =>
        have hx : x = omegaZero R A ((omegaZero R A).symm x) := rfl
        rw [hx, twistInv_omegaZero, hsmulRight_omegaDeg_zero,
          hsmulRight_omegaDeg_zero, hsmulRight_omegaDeg_zero, concatOmega_zero, concatOmega_zero,
          concatOmega_zero, castOmega_rfl, castOmega_rfl, castOmega_rfl,
          hsmulRight_omegaDeg_one_tmul, ← hmul_twist, ← hom_assoc, twist_twistInv, twistInv_twist,
          map_sub]
      | succ n' =>
        rw [castOmega_concatOmega_zero_right, castOmega_concatOmega_zero_right,
          castOmega_concatOmega_zero_right, hsmulRight_appendOmega, twistInv_twist,
          ← twist_hsmulRight, twist_twistInv, ← twist_twistInv (R := R) x, hsmulRight_hmul,
          twist_twistInv]
    | add _ _ hy₁ hy₂ => simp only [map_add, add_hsmulRight, hy₁, hy₂]
  | k + 2, n, x, y, c => by
    induction y using OmegaDeg.induction_on_succ with
    | tmul b₀ z =>
      induction z using BarPower.induction_on_succ with
      | tmul q w =>
        rcases augMk_surjective q with ⟨b₁, rfl⟩
        set y' : OmegaDeg R A (k + 1) := omegaSucc R A k (b₁ ⊗ₜ[R] w)
        set u : OmegaDeg R A n := hsmulRight R (twistInv (R := R) x) b₀
        have hy : omegaSucc R A (k + 1) (b₀ ⊗ₜ[R] barSucc R A k (augMk R A b₁ ⊗ₜ[R] w)) =
            hsmulLeft R b₀ (diffDeg R A (k + 1) y') := (hsmulLeft_diffDeg_succ_eq k b₀ b₁ w).symm
        have hleib := diffDeg_mulDeg n (k + 1) u (twist (R := R) y')
        have hsolve : mulDeg R A n (k + 2) u (diffDeg R A (k + 1) (twist (R := R) y')) =
            (-1 : R) ^ n • (diffDeg R A (n + (k + 1)) (mulDeg R A n (k + 1) u (twist (R := R) y')) -
              castOmega R A (by omega : n + 1 + (k + 1) = n + (k + 1) + 1)
                (mulDeg R A (n + 1) (k + 1) (diffDeg R A n u) (twist (R := R) y'))) := by
          rw [hleib, add_sub_cancel_left, smul_smul, ← mul_pow,
            show (-1 : R) * (-1 : R) = 1 by ring, one_pow, one_smul]
        have hleib2 := diffDeg_mulDeg n (k + 1) (twist (R := R) u)
          (hsmulRight R (twist (R := R) y') c)
        have hsolve2 : mulDeg R A n (k + 2) (twist (R := R) u)
              (diffDeg R A (k + 1) (hsmulRight R (twist (R := R) y') c)) =
            (-1 : R) ^ n • (diffDeg R A (n + (k + 1))
                (mulDeg R A n (k + 1) (twist (R := R) u) (hsmulRight R (twist (R := R) y') c)) -
              castOmega R A (by omega : n + 1 + (k + 1) = n + (k + 1) + 1)
                (mulDeg R A (n + 1) (k + 1) (diffDeg R A n (twist (R := R) u))
                  (hsmulRight R (twist (R := R) y') c))) := by
          rw [hleib2, add_sub_cancel_left, smul_smul, ← mul_pow,
            show (-1 : R) * (-1 : R) = 1 by ring, one_pow, one_smul]
        have hu_tw : twist (R := R) u = hsmulRight R x (twist (R := R) b₀) := by
          simp only [u, ← twist_hsmulRight, twist_twistInv]
        have hterm2 : mulDeg R A n (k + 2) (twist (R := R) x)
              (appendOmega R A k (hsmulLeft R b₀ y') (augMk R A c)) =
            castOmega R A (by omega : n + (k + 1) + 1 = n + (k + 2))
              (appendOmega R A (n + k) (mulDeg R A n (k + 1) u (twist (R := R) y'))
                (augMk R A (twist (R := R) c))) := by
          rw [mulDeg_appendOmega, augMk_twist]
          congr 2
          simp only [y', u, hsmulLeft_omegaDeg_succ_tmul, twist_omegaSucc, twist_tmul,
            mulDeg_succ_right_tmul, twistInv_hsmulRight, hsmulRight_hmul]
        have hyc : twist (R := R) (hsmulRight R y' (twistInv (R := R) c)) =
            hsmulRight R (twist (R := R) y') c := by
          rw [← twist_hsmulRight, twist_twistInv]
        rw [hsmulRight_omegaDeg_succ_succ_tmul, map_add, map_smul, mulDeg_hsmulLeft_diffDeg,
          twistInv_twist, ← hu_tw, hyc]
        change hsmulRight R (mulDeg R A n (k + 2) x _) (twist (R := R) c) =
          mulDeg R A n (k + 2) (twist (R := R) u)
            (diffDeg R A (k + 1) (hsmulRight R (twist (R := R) y') c)) +
          (-1 : R) ^ (k + 2) • mulDeg R A n (k + 2) (twist (R := R) x)
            (appendOmega R A k (hsmulLeft R b₀ y') (augMk R A c))
        rw [hterm2, castOmega_rfl, hy, mulDeg_hsmulLeft_diffDeg, hsolve, smul_hsmulRight,
          sub_hsmulRight, ← castOmega_hsmulRight]
        change (-1 : R) ^ n • (hsmulRight R (diffDeg R A (n + k + 1) _) (twist (R := R) c) - _) = _
        rw [hsmulRight_diffDeg_succ (n + k),
          mulDeg_hsmulRight (k + 1) n u (twist (R := R) y') c,
          mulDeg_hsmulRight (k + 1) (n + 1) (diffDeg R A n u) (twist (R := R) y') c,
          ← diffDeg_twist, add_sub_right_comm, smul_add, smul_smul,
          show (-1 : R) ^ n * (-1 : R) ^ (n + k + 2) = (-1 : R) ^ (k + 2) by
            rw [← pow_add, show n + (n + k + 2) = 2 * n + (k + 2) by omega, pow_add, pow_mul]
            simp]
        congr 1
        exact hsolve2.symm
      | add _ _ hz₁ hz₂ =>
        simp only [TensorProduct.tmul_add, map_add, add_hsmulRight, hz₁, hz₂]
    | add _ _ hy₁ hy₂ => simp only [map_add, add_hsmulRight, hy₁, hy₂]

private lemma mulDeg_concatOmega (n m k : ℕ) (x : OmegaDeg R A n) (v : OmegaDeg R A m)
    (w : BarPower R A k) :
    DirectSum.lof R ℕ (OmegaDeg R A) (n + (k + m + 1))
        (mulDeg R A n (k + m + 1) (twist (R := R) x) (concatOmega R A m k v w)) =
      DirectSum.lof R ℕ (OmegaDeg R A) (k + (n + m) + 1)
        (concatOmega R A (n + m) k (mulDeg R A n m x v) (twist (R := R) w)) := by
  cases m with
  | zero =>
    have hv : v = omegaZero R A ((omegaZero R A).symm v) := rfl
    rw [hv, concatOmega_zero, mulDeg_succ_right_tmul, lof_castOmega, twistInv_twist,
      mulDeg_zero_right]; rfl
  | succ m' =>
    induction v using OmegaDeg.induction_on_succ with
    | tmul b₀ r =>
      rw [concatOmega_succ_tmul]
      change DirectSum.lof R ℕ (OmegaDeg R A) (n + ((k + m' + 1) + 1))
        (mulDeg R A n ((k + m' + 1) + 1) _ _) = _
      rw [mulDeg_succ_right_tmul, lof_castOmega, twistInv_twist, mulDeg_succ_right_tmul]
      have hcast : ∀ (p q : ℕ) (h : p = q) (z : OmegaDeg R A p),
          DirectSum.lof R ℕ (OmegaDeg R A) (k + q + 1)
            (concatOmega R A q k (castOmega R A h z) (twist (R := R) w)) =
          DirectSum.lof R ℕ (OmegaDeg R A) (k + p + 1)
            (concatOmega R A p k z (twist (R := R) w)) := by
        intro p q h z; subst h; rfl
      rw [hcast (m' + n + 1) (n + (m' + 1)) (by omega),
        ← lof_castOmega (by omega : k + (m' + n + 1) + 1 = k + m' + 1 + n + 1),
        castOmega_concatOmega_concatBar, ← twist_hsmulRight, twist_twistInv,
        ← concatBar_twist, twist_twistInv]
    | add _ _ hv₁ hv₂ => simp only [map_add, LinearMap.add_apply, hv₁, hv₂]

/-- Graded Hom-associativity of `mulDeg` on `DirectSum.lof`. -/
theorem mulDeg_hom_assoc (n m l : ℕ) (x : OmegaDeg R A n) (y : OmegaDeg R A m)
    (z : OmegaDeg R A l) :
    DirectSum.lof R ℕ (OmegaDeg R A) (n + (m + l))
        (mulDeg R A n (m + l) (twist (R := R) x) (mulDeg R A m l y z)) =
      DirectSum.lof R ℕ (OmegaDeg R A) (n + m + l)
        (mulDeg R A (n + m) l (mulDeg R A n m x y) (twist (R := R) z)) := by
  cases l with
  | zero =>
    have hz : z = omegaZero R A ((omegaZero R A).symm z) := rfl
    rw [hz, twist_omegaZero, mulDeg_zero_right, mulDeg_zero_right, mulDeg_hsmulRight]; rfl
  | succ l' =>
    induction z using OmegaDeg.induction_on_succ with
    | tmul c₀ u =>
      rw [twist_omegaSucc, twist_tmul, mulDeg_succ_right_tmul, mulDeg_succ_right_tmul,
        lof_castOmega, ← mulDeg_twistInv, mulDeg_hsmulRight, twist_twistInv]
      have hcast : ∀ (p q : ℕ) (h : p = q) (v : OmegaDeg R A p),
          DirectSum.lof R ℕ (OmegaDeg R A) (n + q)
            (mulDeg R A n q (twist (R := R) x) (castOmega R A h v)) =
          DirectSum.lof R ℕ (OmegaDeg R A) (n + p)
            (mulDeg R A n p (twist (R := R) x) v) := by
        intro p q h v; subst h; rfl
      rw [hcast (l' + m + 1) (m + (l' + 1)) (by omega), mulDeg_concatOmega]
    | add _ _ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]

end GradedMul

/-! ### 4. Universal Differential Calculus `UniversalDC` (`main.tex:240, 252–269, 354–368`) -/

section UniversalDCDef
variable (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]

/-- The universal differential calculus `Ω(A) = ⨁_{n ≥ 0} Ω^n(A)` over `(A, α)`. -/
abbrev UniversalDC : Type _ := ⨁ n : ℕ, OmegaDeg R A n

/-- `MonoidalHomAlgebra` instance on `UniversalDC R A` via `directSumMonoidalHomAlgebra`. -/
instance instMonoidalHomAlgebraUniversalDC : MonoidalHomAlgebra R (UniversalDC R A) :=
  directSumMonoidalHomAlgebra (R := R) (OmegaDeg R A)
    (omegaZero R A (one (R := R) (A := A)))
    (mulDeg R A)
    (by rw [twist_omegaZero, twist_one])
    (mulDeg_twist)
    (mulDeg_hom_assoc)
    (fun n x ↦ by
      rw [← lof_castOmega (Nat.zero_add n), mulDeg_one_left])
    (mulDeg_one_right)

/-- `GradedMonoidalHomAlgebra` instance on `UniversalDC R A` with respect to
`DirectSum.summand R (OmegaDeg R A)`. -/
instance instGradedMonoidalHomAlgebraUniversalDC :
    GradedMonoidalHomAlgebra R (UniversalDC R A) (DirectSum.summand R (OmegaDeg R A)) :=
  gradedMonoidalHomAlgebra_directSum (R := R) (OmegaDeg R A)
    (omegaZero R A (one (R := R) (A := A)))
    (mulDeg R A)
    (by rw [twist_omegaZero, twist_one])
    (mulDeg_twist)
    (mulDeg_hom_assoc)
    (fun n x ↦ by
      rw [← lof_castOmega (Nat.zero_add n), mulDeg_one_left])
    (mulDeg_one_right)

/-- Degree-`0` embedding `ι₀ : A →ₗ[R] UniversalDC R A`. -/
def universalι₀ : A →ₗ[R] UniversalDC R A :=
  (DirectSum.lof R ℕ (OmegaDeg R A) 0).comp (omegaZero R A).toLinearMap

/-- Total exterior differential `d : UniversalDC R A →ₗ[R] UniversalDC R A` lifting `diffDeg`. -/
def universalDiff : UniversalDC R A →ₗ[R] UniversalDC R A :=
  DirectSum.toModule R ℕ (UniversalDC R A) fun n ↦
    (DirectSum.lof R ℕ (OmegaDeg R A) (n + 1)).comp (diffDeg R A n)

variable {R A}

@[simp] theorem universalι₀_apply (a : A) :
    universalι₀ R A a = DirectSum.lof R ℕ (OmegaDeg R A) 0 (omegaZero R A a) := by rfl

@[simp] theorem universalDiff_lof (n : ℕ) (x : OmegaDeg R A n) :
    universalDiff R A (DirectSum.lof R ℕ (OmegaDeg R A) n x) =
      DirectSum.lof R ℕ (OmegaDeg R A) (n + 1) (diffDeg R A n x) := by
  simp [universalDiff]

theorem universalDC_twist_lof (n : ℕ) (x : OmegaDeg R A n) :
    twist (R := R) (DirectSum.lof R ℕ (OmegaDeg R A) n x) =
      DirectSum.lof R ℕ (OmegaDeg R A) n (twist (R := R) x) :=
  directSumMonoidalHomAlgebra_twist_lof (OmegaDeg R A) _ _ _ _ _ _ _ n x

theorem universalDC_twistInv_lof (n : ℕ) (x : OmegaDeg R A n) :
    twistInv (R := R) (DirectSum.lof R ℕ (OmegaDeg R A) n x) =
      DirectSum.lof R ℕ (OmegaDeg R A) n (twistInv (R := R) x) :=
  directSumMonoidalHomAlgebra_twistInv_lof (OmegaDeg R A) _ _ _ _ _ _ _ n x

theorem universalDC_one :
    one (R := R) (A := UniversalDC R A) =
      DirectSum.lof R ℕ (OmegaDeg R A) 0 (omegaZero R A (one (R := R) (A := A))) :=
  directSumMonoidalHomAlgebra_one (OmegaDeg R A) _ _ _ _ _ _ _

theorem universalDC_hmul_lof (n m : ℕ) (x : OmegaDeg R A n) (y : OmegaDeg R A m) :
    hmul R (DirectSum.lof R ℕ (OmegaDeg R A) n x) (DirectSum.lof R ℕ (OmegaDeg R A) m y) =
      DirectSum.lof R ℕ (OmegaDeg R A) (n + m) (mulDeg R A n m x y) :=
  directSumMonoidalHomAlgebra_hmul_lof (OmegaDeg R A) _ _ _ _ _ _ _ n m x y

private lemma lof_omegaDeg_injective (n : ℕ) :
    Function.Injective (DirectSum.lof R ℕ (OmegaDeg R A) n) := fun _ _ h ↦
  DirectSum.of_injective n (by simpa [DirectSum.lof_eq_of] using h)

private lemma lof_diffChain_eq : ∀ (k : ℕ) (b : Fin (k + 1) → A),
    DirectSum.lof R ℕ (OmegaDeg R A) (k + 1)
        (omegaSucc R A k (one (R := R) (A := A) ⊗ₜ[R]
          barTuple R A k (twistInv (R := R) ∘ b))) =
      diffChain (universalι₀ R A) (universalDiff R A) k b
  | 0, b => by
    rw [diffChain_zero, universalι₀_apply, universalDiff_lof, diffDeg_zero, barTuple_zero]; rfl
  | k + 1, b => by
    rw [diffChain_succ, ← lof_diffChain_eq k (Fin.tail b), universalι₀_apply, universalDiff_lof,
      diffDeg_zero, universalDC_hmul_lof, mulDeg_succ_right_tmul, lof_castOmega,
      twistInv_omegaSucc, twistInv_tmul, twistInv_one, twistInv_barZero, ← augMk_twistInv,
      hsmulRight_omegaDeg_one_tmul, twistInv_one, hmul_one, one_hmul, twist_one, augMk_one,
      map_zero, TensorProduct.tmul_zero, sub_zero, twist_twistInv, concatOmega_succ_tmul,
      twist_one, concatBar_zero, twistInv_twist, barTuple_succ]
    rfl

/-- Monomial identification `a₀ ⊗ₜ (ā₁ ⊗ₜ ⋯ ⊗ₜ ā_n) = a₀(da₁(⋯(da_{n-1}da_n)⋯))` in `Ω(A)`
(`main.tex:240`). -/
theorem lof_omegaMonomial_eq_monomialDC : ∀ (n : ℕ) (a : Fin (n + 1) → A),
    DirectSum.lof R ℕ (OmegaDeg R A) n (omegaMonomial R A n a) =
      monomialDC (universalι₀ R A) (universalDiff R A) n a
  | 0, _ => by rfl
  | k + 1, a => by
    rw [monomialDC_succ, ← lof_diffChain_eq k (Fin.tail a), universalι₀_apply,
      universalDC_hmul_lof, ← lof_castOmega (Nat.zero_add (k + 1)), mulDeg_zero_left,
      hsmulLeft_omegaDeg_succ_tmul, hmul_one, twist_twistInv, twist_barTuple]
    have hcomp : twist (R := R) ∘ (twistInv (R := R) ∘ Fin.tail a) = Fin.tail a := by
      ext i; simp [Function.comp_apply]
    rw [hcomp, omegaMonomial_succ]

variable (R A) in
/-- Universal `HomDC` instance on `UniversalDC R A = ⨁_{n ≥ 0} Ω^n(A)` (`main.tex:354–368`). -/
def instHomDCUniversalDC :
    HomDC R A (UniversalDC R A) (DirectSum.summand R (OmegaDeg R A)) where
  graded := instGradedMonoidalHomAlgebraUniversalDC R A
  ι₀ := universalι₀ R A
  range_ι₀ := by
    ext x
    rw [LinearMap.mem_range, DirectSum.mem_summand (R := R)]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨omegaZero R A a, ha⟩, fun ⟨u, hu⟩ ↦ ⟨(omegaZero R A).symm u, hu⟩⟩
  ι₀_injective := (lof_omegaDeg_injective 0).comp (omegaZero R A).injective
  isHomMap_ι₀ := (isHomMap_iff _).mpr fun a ↦ by
    rw [universalι₀_apply, universalι₀_apply, universalDC_twist_lof, twist_omegaZero]
  ι₀_one := by rw [universalι₀_apply, universalDC_one]
  ι₀_hmul a b := by
    rw [universalι₀_apply, universalι₀_apply, universalι₀_apply, universalDC_hmul_lof,
      mulDeg_zero_right, hsmulRight_omegaDeg_zero]
  extDiff := universalDiff R A
  isHomMap_extDiff := (isHomMap_iff _).mpr fun x ↦ DirectSum.induction_on x (by simp)
    (fun n u ↦ by
      rw [← DirectSum.lof_eq_of R, universalDC_twist_lof, universalDiff_lof, universalDiff_lof,
        universalDC_twist_lof, diffDeg_twist])
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  extDiff_mem := fun {n ω} hω ↦ by
    rcases (DirectSum.mem_summand (R := R)).mp hω with ⟨u, rfl⟩
    rw [← DirectSum.lof_eq_of R, universalDiff_lof]
    exact DirectSum.lof_mem_summand (R := R) (n + 1) (diffDeg R A n u)
  extDiff_extDiff := LinearMap.ext fun x ↦ DirectSum.induction_on x (by simp)
    (fun n u ↦ by
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, ← DirectSum.lof_eq_of R,
        universalDiff_lof, diffDeg_diffDeg, map_zero])
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  extDiff_hmul := fun {n ω} hω ω' ↦ by
    rcases (DirectSum.mem_summand (R := R)).mp hω with ⟨u, rfl⟩
    rw [← DirectSum.lof_eq_of R]
    refine DirectSum.induction_on ω' (by simp) (fun m v ↦ ?_) fun _ _ h₁ h₂ ↦ by
      simp only [hmul_add, map_add, smul_add, h₁, h₂]; abel
    rw [← DirectSum.lof_eq_of R, universalDC_hmul_lof, universalDiff_lof, universalDiff_lof,
      universalDiff_lof, universalDC_hmul_lof, universalDC_hmul_lof, diffDeg_mulDeg, map_add,
      map_smul, lof_castOmega]; rfl
  span_eq n := by
    apply le_antisymm
    · intro x hx
      rcases (DirectSum.mem_summand (R := R)).mp hx with ⟨u, rfl⟩
      clear hx
      rw [← DirectSum.lof_eq_of R]
      have hu : u ∈ Submodule.span R (Set.range (omegaMonomial R A n)) := by
        rw [span_range_omegaMonomial n]; trivial
      induction hu using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨a, rfl⟩
        rw [lof_omegaMonomial_eq_monomialDC]
        exact Submodule.subset_span ⟨a, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add _ _ _ _ hx₁ hx₂ => rw [map_add]; exact add_mem hx₁ hx₂
      | smul r _ _ hx₁ => rw [map_smul]; exact Submodule.smul_mem _ r hx₁
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      rw [← lof_omegaMonomial_eq_monomialDC]
      exact DirectSum.lof_mem_summand (R := R) n (omegaMonomial R A n a)

@[simp] theorem instHomDCUniversalDC_ι₀ :
    (instHomDCUniversalDC R A).ι₀ = universalι₀ R A := by rfl

@[simp] theorem instHomDCUniversalDC_extDiff :
    (instHomDCUniversalDC R A).extDiff = universalDiff R A := by rfl

/-- Derivative identity eq. (3.3) (`main.tex:356`) in `UniversalDC R A`. -/
theorem universalDiff_monomialDC (n : ℕ) (a : Fin (n + 1) → A) :
    universalDiff R A (monomialDC (universalι₀ R A) (universalDiff R A) n a) =
      diffChain (universalι₀ R A) (universalDiff R A) n a := by
  simpa only [instHomDCUniversalDC_ι₀, instHomDCUniversalDC_extDiff] using
    (instHomDCUniversalDC R A).extDiff_monomialDC n a

/-- Explicit right `A`-action on a `2`-form monomial in `OmegaDeg R A 2` (`main.tex:252–254`). -/
theorem hsmulRight_omegaMonomial_two (a : Fin 3 → A) (b : A) :
    hsmulRight R (omegaMonomial R A 2 a) b =
      omegaMonomial R A 2 ![twist (R := R) (a 0), twist (R := R) (a 1),
          hmul R (a 2) (twistInv (R := R) (twistInv (R := R) b))] -
        omegaMonomial R A 2 ![twist (R := R) (a 0), hmul R (a 1) (a 2), twistInv (R := R) b] +
        omegaMonomial R A 2 ![hmul R (a 0) (twist (R := R) (a 1)), twist (R := R) (a 2),
          twistInv (R := R) b] := by
  apply lof_omegaDeg_injective 2
  have h := (instHomDCUniversalDC R A).monomialDC_two_hmul_right a b
  simpa only [instHomDCUniversalDC_ι₀, instHomDCUniversalDC_extDiff,
    ← lof_omegaMonomial_eq_monomialDC, universalι₀_apply, universalDC_hmul_lof,
    mulDeg_zero_right, map_add, map_sub] using h

/-- Explicit right `A`-action on a `3`-form monomial in `OmegaDeg R A 3` (`main.tex:255–258`). -/
theorem hsmulRight_omegaMonomial_three (a : Fin 4 → A) (b : A) :
    hsmulRight R (omegaMonomial R A 3 a) b =
      omegaMonomial R A 3 ![twist (R := R) (a 0), twist (R := R) (a 1),
          twist (R := R) (a 2), hmul R (a 3) ((twistInv (R := R))^[3] b)] -
        omegaMonomial R A 3 ![twist (R := R) (a 0), twist (R := R) (a 1),
          hmul R (a 2) (a 3), (twistInv (R := R))^[2] b] +
        omegaMonomial R A 3 ![twist (R := R) (a 0),
          hmul R (a 1) (twist (R := R) (a 2)), twist (R := R) (a 3), (twistInv (R := R))^[2] b] -
        omegaMonomial R A 3 ![hmul R (a 0) (twist (R := R) (a 1)),
          (twist (R := R))^[2] (a 2), twist (R := R) (a 3), (twistInv (R := R))^[2] b] := by
  apply lof_omegaDeg_injective 3
  have h := (instHomDCUniversalDC R A).monomialDC_three_hmul_right a b
  simpa only [instHomDCUniversalDC_ι₀, instHomDCUniversalDC_extDiff,
    ← lof_omegaMonomial_eq_monomialDC, universalι₀_apply, universalDC_hmul_lof,
    mulDeg_zero_right, map_add, map_sub] using h

/-- General right `A`-action expansion for `(k + 2)`-form monomials in `OmegaDeg R A (k + 2)`
(`main.tex:261–269`, covering all `n ≥ 2` and in particular `n ≥ 4`). -/
theorem hsmulRight_omegaMonomial_succ_succ (k : ℕ) (a : Fin (k + 3) → A) (b : A) :
    hsmulRight R (omegaMonomial R A (k + 2) a) b =
      (∑ i : Fin (k + 1), (-1 : R) ^ (k + 2 - i.val) •
        omegaMonomial R A (k + 2) (rightActMidTuple R k i a b)) -
      omegaMonomial R A (k + 2) (Fin.snoc (α := fun _ ↦ A) (Fin.snoc (α := fun _ ↦ A)
        (fun j : Fin (k + 1) ↦ twist (R := R) (a ⟨j.val, by omega⟩))
        (hmul R (a ⟨k + 1, by omega⟩) (a ⟨k + 2, by omega⟩))) ((twistInv (R := R))^[k + 1] b)) +
      omegaMonomial R A (k + 2) (Fin.snoc (α := fun _ ↦ A)
        (fun j : Fin (k + 2) ↦ twist (R := R) (a ⟨j.val, by omega⟩))
        (hmul R (a ⟨k + 2, by omega⟩) ((twistInv (R := R))^[k + 2] b))) := by
  apply lof_omegaDeg_injective (k + 2)
  have h := (instHomDCUniversalDC R A).monomialDC_succ_succ_hmul_right k a b
  simpa only [instHomDCUniversalDC_ι₀, instHomDCUniversalDC_extDiff,
    ← lof_omegaMonomial_eq_monomialDC, universalι₀_apply, universalDC_hmul_lof,
    mulDeg_zero_right, map_add, map_sub, map_sum, map_smul] using h

end UniversalDCDef

/-! ### 5. Universal Property of `Ω(A)` (`main.tex:369–372`) -/

section Universality
variable {R A Γ : Type*} [CommRing R] [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup Γ] [Module R Γ] [MonoidalHomAlgebra R Γ] {𝒢 : ℕ → Submodule R Γ}
  (D : HomDC R A Γ 𝒢)

private def diffChainBar : ∀ (k : ℕ), BarPower R A k →ₗ[R] Γ
  | 0 => ((Submodule.span R {one (R := R) (A := A)}).liftQ (D.extDiff.comp D.ι₀) fun x hx ↦ by
      rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
      simp [D.extDiff_ι₀_one]).comp (barZero R A).symm.toLinearMap
  | k + 1 =>
    let raw : A →ₗ[R] BarPower R A k →ₗ[R] Γ :=
      LinearMap.mk₂ R (fun a w ↦ hmul R (D.extDiff (D.ι₀ a)) (diffChainBar k w))
        (fun _ _ _ ↦ by simp [add_hmul]) (fun _ _ _ ↦ by simp [smul_hmul])
        (fun _ _ _ ↦ by simp [hmul_add]) (fun _ _ _ ↦ by simp [hmul_smul])
    let lifted : AugQuot R A →ₗ[R] BarPower R A k →ₗ[R] Γ :=
      (Submodule.span R {one (R := R) (A := A)}).liftQ raw fun x hx ↦ by
        rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
        ext w; simp [raw, D.extDiff_ι₀_one]
    (TensorProduct.lift lifted).comp (barSucc R A k).symm.toLinearMap

private lemma diffChainBar_zero (a : A) :
    diffChainBar D 0 (barZero R A (augMk R A a)) = D.extDiff (D.ι₀ a) := rfl

private lemma diffChainBar_succ_tmul (k : ℕ) (a : A) (w : BarPower R A k) :
    diffChainBar D (k + 1) (barSucc R A k (augMk R A a ⊗ₜ[R] w)) =
      hmul R (D.extDiff (D.ι₀ a)) (diffChainBar D k w) := rfl

private lemma diffChainBar_barTuple : ∀ (k : ℕ) (b : Fin (k + 1) → A),
    diffChainBar D k (barTuple R A k b) = diffChain D.ι₀ D.extDiff k b
  | 0, _ => rfl
  | k + 1, b => by
    rw [barTuple_succ, diffChainBar_succ_tmul, diffChainBar_barTuple k (Fin.tail b), diffChain_succ]

private lemma diffChainBar_mem : ∀ (k : ℕ) (w : BarPower R A k),
    diffChainBar D k w ∈ 𝒢 (k + 1)
  | 0, w => by
    rcases augMk_surjective ((barZero R A).symm w) with ⟨a, ha⟩
    have hw : w = barZero R A (augMk R A a) := by simpa using (congrArg (barZero R A) ha).symm
    rw [hw, diffChainBar_zero]; exact D.extDiff_mem (D.ι₀_mem_zero a)
  | k + 1, x => by
    let _ := D.graded
    induction x using BarPower.induction_on_succ with
    | tmul q w =>
      rcases augMk_surjective q with ⟨a, rfl⟩
      rw [diffChainBar_succ_tmul]
      simpa [Nat.add_comm 1 (k + 1)] using GradedMonoidalHomAlgebra.hmul_mem
        (D.extDiff_mem (D.ι₀_mem_zero a)) (diffChainBar_mem k w)
    | add _ _ hx hy => rw [map_add]; exact add_mem hx hy

private lemma diffChainBar_twist : ∀ (k : ℕ) (w : BarPower R A k),
    diffChainBar D k (twist (R := R) w) = twist (R := R) (diffChainBar D k w)
  | 0, w => by
    rcases augMk_surjective ((barZero R A).symm w) with ⟨a, ha⟩
    have hw : w = barZero R A (augMk R A a) := by simpa using (congrArg (barZero R A) ha).symm
    rw [hw, twist_barZero, ← augMk_twist, diffChainBar_zero, diffChainBar_zero, D.ι₀_twist,
      D.extDiff_twist]
  | k + 1, x => by
    induction x using BarPower.induction_on_succ with
    | tmul q w =>
      rcases augMk_surjective q with ⟨a, rfl⟩
      rw [twist_barSucc, twist_tmul, ← augMk_twist, diffChainBar_succ_tmul, diffChainBar_succ_tmul,
        diffChainBar_twist k w, D.ι₀_twist, D.extDiff_twist, hmul_twist]
    | add _ _ hx hy => simp only [map_add, hx, hy]

private lemma diffChainBar_twistInv (k : ℕ) (w : BarPower R A k) :
    diffChainBar D k (twistInv (R := R) w) = twistInv (R := R) (diffChainBar D k w) := by
  apply (twist (R := R) (M := Γ)).injective
  rw [← diffChainBar_twist, twist_twistInv, twist_twistInv]

private lemma extDiff_diffChainBar (k : ℕ) (w : BarPower R A k) :
    D.extDiff (diffChainBar D k w) = 0 := by
  have hw : w ∈ Submodule.span R (Set.range (barTuple R A k)) := by
    rw [span_range_barTuple k]; trivial
  induction hw using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨b, rfl⟩
    rw [diffChainBar_barTuple, D.extDiff_diffChain]
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | smul r _ _ hx => rw [map_smul, map_smul, hx, smul_zero]

private lemma diffChainBar_appendBar : ∀ (k : ℕ) (w : BarPower R A k) (a : A),
    diffChainBar D (k + 1) (appendBar R A k w (augMk R A a)) =
      hmul R (diffChainBar D k w) (D.extDiff (D.ι₀ a))
  | 0, w, a => by
    rcases augMk_surjective ((barZero R A).symm w) with ⟨a₀, ha₀⟩
    have hw : w = barZero R A (augMk R A a₀) := by simpa using (congrArg (barZero R A) ha₀).symm
    rw [hw, appendBar_zero, diffChainBar_succ_tmul, diffChainBar_zero, diffChainBar_zero]
  | k + 1, x, a => by
    induction x using BarPower.induction_on_succ with
    | tmul q w =>
      rcases augMk_surjective q with ⟨a₀, rfl⟩
      rw [appendBar_succ_tmul, ← augMk_twist, ← augMk_twistInv, diffChainBar_succ_tmul,
        diffChainBar_succ_tmul, diffChainBar_appendBar k w (twistInv (R := R) a),
        D.ι₀_twist, D.extDiff_twist, D.ι₀_twistInv, D.extDiff_twistInv, hom_assoc_left]
    | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, add_hmul, hx, hy]

private lemma diffChainBar_concatBar : ∀ (a b : ℕ) (w : BarPower R A a) (y : BarPower R A b),
    diffChainBar D (b + a + 1) (concatBar R A a b w y) =
      hmul R (diffChainBar D a w) (diffChainBar D b y)
  | 0, b, w, y => by
    rcases augMk_surjective ((barZero R A).symm w) with ⟨a₀, ha₀⟩
    have hw : w = barZero R A (augMk R A a₀) := by simpa using (congrArg (barZero R A) ha₀).symm
    rw [hw, concatBar_zero, diffChainBar_succ_tmul, diffChainBar_zero]
  | a + 1, b, x, y => by
    induction x using BarPower.induction_on_succ with
    | tmul q w =>
      rcases augMk_surjective q with ⟨a₀, rfl⟩
      rw [concatBar_succ_tmul, ← augMk_twist, diffChainBar_succ_tmul]
      change diffChainBar D ((b + a + 1) + 1) _ = _
      rw [diffChainBar_succ_tmul, diffChainBar_concatBar a b w (twistInv (R := R) y),
        diffChainBar_twistInv, D.ι₀_twist, D.extDiff_twist, hom_assoc_left]
    | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, add_hmul, hx, hy]

/-- Degree-`n` component `Ω^n(A) →ₗ[R] Γ` of the universal Hom-DC morphism `ψ : Ω(A) → Γ`. -/
def universalDCMorphismDeg : ∀ (n : ℕ), OmegaDeg R A n →ₗ[R] Γ
  | 0 => D.ι₀.comp (omegaZero R A).symm.toLinearMap
  | k + 1 => (TensorProduct.lift <| LinearMap.mk₂ R
      (fun a₀ w ↦ hmul R (D.ι₀ a₀) (diffChainBar D k w))
      (fun _ _ _ ↦ by simp [add_hmul]) (fun _ _ _ ↦ by simp [smul_hmul])
      (fun _ _ _ ↦ by simp [hmul_add]) (fun _ _ _ ↦ by simp [hmul_smul])).comp
      (omegaSucc R A k).symm.toLinearMap

@[simp] theorem universalDCMorphismDeg_zero (a : A) :
    universalDCMorphismDeg D 0 (omegaZero R A a) = D.ι₀ a := by rfl

private lemma universalDCMorphismDeg_succ_tmul (k : ℕ) (a₀ : A) (w : BarPower R A k) :
    universalDCMorphismDeg D (k + 1) (omegaSucc R A k (a₀ ⊗ₜ[R] w)) =
      hmul R (D.ι₀ a₀) (diffChainBar D k w) := rfl

theorem universalDCMorphismDeg_omegaMonomial : ∀ (n : ℕ) (a : Fin (n + 1) → A),
    universalDCMorphismDeg D n (omegaMonomial R A n a) = monomialDC D.ι₀ D.extDiff n a
  | 0, _ => by rfl
  | k + 1, a => by
    rw [omegaMonomial_succ, universalDCMorphismDeg_succ_tmul, diffChainBar_barTuple,
      monomialDC_succ]

private lemma universalDCMorphismDeg_castOmega {n m : ℕ} (h : n = m) (x : OmegaDeg R A n) :
    universalDCMorphismDeg D m (castOmega R A h x) = universalDCMorphismDeg D n x := by
  subst h; rfl

private lemma universalDCMorphismDeg_mem : ∀ (n : ℕ) (x : OmegaDeg R A n),
    universalDCMorphismDeg D n x ∈ 𝒢 n
  | 0, x => D.ι₀_mem_zero ((omegaZero R A).symm x)
  | k + 1, x => by
    let _ := D.graded
    induction x using OmegaDeg.induction_on_succ with
    | tmul a₀ w =>
      rw [universalDCMorphismDeg_succ_tmul]
      simpa [Nat.zero_add] using GradedMonoidalHomAlgebra.hmul_mem
        (D.ι₀_mem_zero a₀) (diffChainBar_mem D k w)
    | add _ _ hx hy => rw [map_add]; exact add_mem hx hy

private lemma universalDCMorphismDeg_twist : ∀ (n : ℕ) (x : OmegaDeg R A n),
    universalDCMorphismDeg D n (twist (R := R) x) =
      twist (R := R) (universalDCMorphismDeg D n x)
  | 0, x => by
    have hx : x = omegaZero R A ((omegaZero R A).symm x) := rfl
    rw [hx, twist_omegaZero, universalDCMorphismDeg_zero, universalDCMorphismDeg_zero, D.ι₀_twist]
  | k + 1, x => by
    induction x using OmegaDeg.induction_on_succ with
    | tmul a₀ w =>
      rw [twist_omegaSucc, twist_tmul, universalDCMorphismDeg_succ_tmul,
        universalDCMorphismDeg_succ_tmul, D.ι₀_twist, diffChainBar_twist, hmul_twist]
    | add _ _ hx hy => simp only [map_add, hx, hy]

private lemma universalDCMorphismDeg_twistInv (n : ℕ) (x : OmegaDeg R A n) :
    universalDCMorphismDeg D n (twistInv (R := R) x) =
      twistInv (R := R) (universalDCMorphismDeg D n x) := by
  apply (twist (R := R) (M := Γ)).injective
  rw [← universalDCMorphismDeg_twist, twist_twistInv, twist_twistInv]

private lemma universalDCMorphismDeg_hsmulLeft : ∀ (n : ℕ) (b : A) (x : OmegaDeg R A n),
    universalDCMorphismDeg D n (hsmulLeft R b x) = hmul R (D.ι₀ b) (universalDCMorphismDeg D n x)
  | 0, b, x => by
    have hx : x = omegaZero R A ((omegaZero R A).symm x) := rfl
    rw [hx, hsmulLeft_omegaDeg_zero, universalDCMorphismDeg_zero, universalDCMorphismDeg_zero,
      D.ι₀_hmul]
  | k + 1, b, x => by
    induction x using OmegaDeg.induction_on_succ with
    | tmul a₀ w =>
      rw [hsmulLeft_omegaDeg_succ_tmul, universalDCMorphismDeg_succ_tmul,
        universalDCMorphismDeg_succ_tmul, D.ι₀_hmul, D.ι₀_twistInv, diffChainBar_twist,
        hom_assoc_right]
    | add _ _ hx hy => simp only [hsmulLeft_add, map_add, hmul_add, hx, hy]

private lemma universalDCMorphismDeg_diffDeg : ∀ (n : ℕ) (x : OmegaDeg R A n),
    universalDCMorphismDeg D (n + 1) (diffDeg R A n x) =
      D.extDiff (universalDCMorphismDeg D n x)
  | 0, x => by
    have hx : x = omegaZero R A ((omegaZero R A).symm x) := rfl
    rw [hx, diffDeg_zero, universalDCMorphismDeg_succ_tmul, universalDCMorphismDeg_zero,
      diffChainBar_zero, D.ι₀_one, one_hmul, D.ι₀_twistInv, D.extDiff_twistInv, twist_twistInv]
  | k + 1, x => by
    induction x using OmegaDeg.induction_on_succ with
    | tmul a₀ w =>
      rw [diffDeg_succ_tmul, universalDCMorphismDeg_succ_tmul, universalDCMorphismDeg_succ_tmul,
        diffChainBar_succ_tmul, D.ι₀_one, one_hmul, D.ι₀_twistInv, D.extDiff_twistInv,
        diffChainBar_twistInv, ← hmul_twist, twist_twistInv, twist_twistInv,
        D.extDiff_hmul (D.ι₀_mem_zero a₀), extDiff_diffChainBar, hmul_zero, smul_zero, add_zero]
    | add _ _ hx hy => simp only [map_add, hx, hy]

private lemma universalDCMorphismDeg_appendOmega (k : ℕ) (x : OmegaDeg R A (k + 1)) (a : A) :
    universalDCMorphismDeg D (k + 2) (appendOmega R A k x (augMk R A a)) =
      hmul R (universalDCMorphismDeg D (k + 1) x) (D.extDiff (D.ι₀ a)) := by
  induction x using OmegaDeg.induction_on_succ with
  | tmul a₀ w =>
    rw [appendOmega_tmul, ← augMk_twistInv, universalDCMorphismDeg_succ_tmul,
      universalDCMorphismDeg_succ_tmul, diffChainBar_appendBar, D.ι₀_twist, D.ι₀_twistInv,
      D.extDiff_twistInv, hom_assoc_left]
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, add_hmul, hx, hy]

private lemma universalDCMorphismDeg_concatOmega :
    ∀ (n k : ℕ) (x : OmegaDeg R A n) (y : BarPower R A k),
      universalDCMorphismDeg D (k + n + 1) (concatOmega R A n k x y) =
        hmul R (universalDCMorphismDeg D n x) (diffChainBar D k y)
  | 0, k, x, y => by
    have hx : x = omegaZero R A ((omegaZero R A).symm x) := rfl
    rw [hx, concatOmega_zero, universalDCMorphismDeg_succ_tmul, universalDCMorphismDeg_zero]
  | n + 1, k, x, y => by
    induction x using OmegaDeg.induction_on_succ with
    | tmul a₀ w =>
      rw [concatOmega_succ_tmul, universalDCMorphismDeg_succ_tmul]
      change universalDCMorphismDeg D ((k + n + 1) + 1) _ = _
      rw [universalDCMorphismDeg_succ_tmul, diffChainBar_concatBar,
        diffChainBar_twistInv, D.ι₀_twist, hom_assoc_left]
    | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, add_hmul, hx, hy]

private lemma universalDCMorphismDeg_hsmulRight : ∀ (n : ℕ) (x : OmegaDeg R A n) (b : A),
    universalDCMorphismDeg D n (hsmulRight R x b) =
      hmul R (universalDCMorphismDeg D n x) (D.ι₀ b)
  | 0, x, b => by
    have hx : x = omegaZero R A ((omegaZero R A).symm x) := rfl
    rw [hx, hsmulRight_omegaDeg_zero, universalDCMorphismDeg_zero, universalDCMorphismDeg_zero,
      D.ι₀_hmul]
  | 1, x, b => by
    induction x using OmegaDeg.induction_on_succ with
    | tmul a₀ w =>
      rcases augMk_surjective ((barZero R A).symm w) with ⟨a₁, ha₁⟩
      have hw : w = barZero R A (augMk R A a₁) := by
        simpa using (congrArg (barZero R A) ha₁).symm
      rw [hw, hsmulRight_omegaDeg_one_tmul, map_sub, map_sub, universalDCMorphismDeg_succ_tmul,
        universalDCMorphismDeg_succ_tmul, universalDCMorphismDeg_succ_tmul, diffChainBar_zero,
        diffChainBar_zero, diffChainBar_zero]
      have h1 := D.monomialDC_one_hmul_right ![a₀, a₁] b
      simpa only [monomialDC_succ, diffChain_zero, Fin.tail, Fin.succ_zero_eq_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using h1.symm
    | add _ _ hx hy => simp only [add_hsmulRight, map_add, add_hmul, hx, hy]
  | k + 2, x, b => by
    induction x using OmegaDeg.induction_on_succ with
    | tmul a₀ z =>
      induction z using BarPower.induction_on_succ with
      | tmul q w =>
        rcases augMk_surjective q with ⟨a₁, rfl⟩
        set y : OmegaDeg R A (k + 1) := omegaSucc R A k (a₁ ⊗ₜ[R] w)
        rw [hsmulRight_omegaDeg_succ_succ_tmul, map_add, map_smul,
          universalDCMorphismDeg_hsmulLeft, universalDCMorphismDeg_diffDeg,
          universalDCMorphismDeg_hsmulRight (k + 1) y (twistInv (R := R) b),
          universalDCMorphismDeg_appendOmega, universalDCMorphismDeg_hsmulLeft,
          D.extDiff_hmul (universalDCMorphismDeg_mem D (k + 1) y), hmul_add, hmul_smul,
          D.ι₀_twist, D.ι₀_twistInv, D.extDiff_twistInv, ← hom_assoc_left,
          ← hom_assoc_left,
          show (-1 : R) ^ (k + 2) = -((-1 : R) ^ (k + 1)) by ring, neg_smul, add_assoc,
          add_neg_cancel, add_zero, universalDCMorphismDeg_succ_tmul D (k + 1),
          diffChainBar_succ_tmul]
        congr 2
        rw [show D.extDiff (universalDCMorphismDeg D (k + 1) y) =
            hmul R (D.extDiff (D.ι₀ a₁)) (diffChainBar D k w) by
          rw [universalDCMorphismDeg_succ_tmul, D.extDiff_hmul (D.ι₀_mem_zero a₁),
            extDiff_diffChainBar, hmul_zero, smul_zero, add_zero]]
      | add _ _ hz₁ hz₂ =>
        simp only [TensorProduct.tmul_add, add_hsmulRight, map_add, add_hmul, hz₁, hz₂]
    | add _ _ hx hy => simp only [add_hsmulRight, map_add, add_hmul, hx, hy]

private lemma universalDCMorphismDeg_mulDeg (n m : ℕ) (x : OmegaDeg R A n) (y : OmegaDeg R A m) :
    universalDCMorphismDeg D (n + m) (mulDeg R A n m x y) =
      hmul R (universalDCMorphismDeg D n x) (universalDCMorphismDeg D m y) := by
  cases m with
  | zero =>
    have hy : y = omegaZero R A ((omegaZero R A).symm y) := rfl
    rw [hy, mulDeg_zero_right, universalDCMorphismDeg_hsmulRight, universalDCMorphismDeg_zero]; rfl
  | succ k =>
    induction y using OmegaDeg.induction_on_succ with
    | tmul b₀ w =>
      rw [mulDeg_succ_right_tmul, universalDCMorphismDeg_castOmega,
        universalDCMorphismDeg_concatOmega, universalDCMorphismDeg_hsmulRight,
        universalDCMorphismDeg_twistInv, diffChainBar_twist, universalDCMorphismDeg_succ_tmul,
        hom_assoc_right]
    | add _ _ hy₁ hy₂ => simp only [map_add, hmul_add, hy₁, hy₂]

/-- Universal graded Hom-DC morphism `ψ : UniversalDC R A →ₗ[R] Γ` sending
`a₀(da₁(⋯da_n)) ↦ a₀(d̃a₁(⋯d̃a_n))` (`main.tex:369–371`). -/
def universalDCMorphism : UniversalDC R A →ₗ[R] Γ :=
  DirectSum.toModule R ℕ Γ (universalDCMorphismDeg D)

@[simp] theorem universalDCMorphism_lof (n : ℕ) (x : OmegaDeg R A n) :
    universalDCMorphism D (DirectSum.lof R ℕ (OmegaDeg R A) n x) =
      universalDCMorphismDeg D n x :=
  DirectSum.toModule_lof R n x

theorem universalDCMorphism_ι₀ (a : A) :
    universalDCMorphism D (universalι₀ R A a) = D.ι₀ a := by
  rw [universalι₀_apply, universalDCMorphism_lof, universalDCMorphismDeg_zero]

theorem universalDCMorphism_monomialDC (n : ℕ) (a : Fin (n + 1) → A) :
    universalDCMorphism D (monomialDC (universalι₀ R A) (universalDiff R A) n a) =
      monomialDC D.ι₀ D.extDiff n a := by
  rw [← lof_omegaMonomial_eq_monomialDC, universalDCMorphism_lof,
    universalDCMorphismDeg_omegaMonomial]

theorem isHomMap_universalDCMorphism : IsHomMap (universalDCMorphism D) :=
  (isHomMap_iff _).mpr fun x ↦ DirectSum.induction_on x (by simp)
    (fun n u ↦ by
      rw [← DirectSum.lof_eq_of R, universalDC_twist_lof, universalDCMorphism_lof,
        universalDCMorphism_lof, universalDCMorphismDeg_twist])
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

theorem universalDCMorphism_one :
    universalDCMorphism D (one (R := R) (A := UniversalDC R A)) = one (R := R) (A := Γ) := by
  rw [universalDC_one, universalDCMorphism_lof, universalDCMorphismDeg_zero, D.ι₀_one]

theorem universalDCMorphism_hmul (x y : UniversalDC R A) :
    universalDCMorphism D (hmul R x y) =
      hmul R (universalDCMorphism D x) (universalDCMorphism D y) := by
  refine DirectSum.induction_on x (by simp) (fun n u ↦ ?_) fun _ _ h₁ h₂ ↦ by
    simp only [add_hmul, map_add, h₁, h₂]
  refine DirectSum.induction_on y (by simp) (fun m v ↦ ?_) fun _ _ h₁ h₂ ↦ by
    simp only [hmul_add, map_add, h₁, h₂]
  rw [← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R, universalDC_hmul_lof,
    universalDCMorphism_lof, universalDCMorphism_lof, universalDCMorphism_lof,
    universalDCMorphismDeg_mulDeg]

theorem universalDCMorphism_extDiff (x : UniversalDC R A) :
    universalDCMorphism D (universalDiff R A x) = D.extDiff (universalDCMorphism D x) :=
  DirectSum.induction_on x (by simp)
    (fun n u ↦ by
      rw [← DirectSum.lof_eq_of R, universalDiff_lof, universalDCMorphism_lof,
        universalDCMorphism_lof, universalDCMorphismDeg_diffDeg])
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

theorem universalDCMorphism_mem_grade {n : ℕ} {x : UniversalDC R A}
    (hx : x ∈ DirectSum.summand R (OmegaDeg R A) n) :
    universalDCMorphism D x ∈ 𝒢 n := by
  rcases (DirectSum.mem_summand (R := R)).mp hx with ⟨u, rfl⟩
  rw [← DirectSum.lof_eq_of R, universalDCMorphism_lof]
  exact universalDCMorphismDeg_mem D n u

theorem universalDCMorphism_surjective : Function.Surjective (universalDCMorphism D) := by
  rw [← LinearMap.range_eq_top, ← top_le_iff, ← D.graded.isInternal.submodule_iSup_eq_top,
    iSup_le_iff]
  intro n
  rw [D.span_eq n, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  exact ⟨monomialDC (universalι₀ R A) (universalDiff R A) n a,
    universalDCMorphism_monomialDC D n a⟩

/-- The kernel `ker ψ` of the universal morphism `ψ : Ω(A) → Γ` is a differential Hom-ideal of
`UniversalDC R A` (`main.tex:371`). -/
theorem isDifferentialHomIdeal_ker_universalDCMorphism :
    (instHomDCUniversalDC R A).IsDifferentialHomIdeal (LinearMap.ker (universalDCMorphism D)) := by
  rw [HomDC.isDifferentialHomIdeal_iff]
  refine ⟨(isTwoSidedHomIdeal_iff _).mpr ⟨⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩,
      fun x hx y ↦ ?_, fun x y hy ↦ ?_⟩, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [LinearMap.mem_ker, (isHomMap_universalDCMorphism D).map_twist, LinearMap.mem_ker.mp hx,
      map_zero]
  · rw [LinearMap.mem_ker, (isHomMap_universalDCMorphism D).map_twistInv, LinearMap.mem_ker.mp hx,
      map_zero]
  · rw [LinearMap.mem_ker, universalDCMorphism_hmul, LinearMap.mem_ker.mp hx, zero_hmul]
  · rw [LinearMap.mem_ker, universalDCMorphism_hmul, LinearMap.mem_ker.mp hy, hmul_zero]
  · rw [Submodule.eq_bot_iff]
    intro x ⟨hxker, hx0⟩
    rcases (DirectSum.mem_summand (R := R)).mp hx0 with ⟨u, rfl⟩
    change DirectSum.of (OmegaDeg R A) 0 u ∈ LinearMap.ker (universalDCMorphism D) at hxker
    rw [← DirectSum.lof_eq_of R, LinearMap.mem_ker, universalDCMorphism_lof] at hxker
    have hu : (omegaZero R A).symm u = 0 := D.ι₀_injective (by
      rw [← universalDCMorphismDeg_zero D ((omegaZero R A).symm u), map_zero]
      exact hxker)
    have hu0 : u = 0 := (omegaZero R A).symm.injective (by simpa using hu)
    simp [hu0]
  · rw [instHomDCUniversalDC_extDiff, LinearMap.mem_ker, universalDCMorphism_extDiff,
      LinearMap.mem_ker.mp hx, map_zero]
  · -- Homogeneity: graded components of `x ∈ ker ψ` map into independent summands `𝒢 n`
    classical
    have hsum : x = ∑ n ∈ x.support, DirectSum.lof R ℕ (OmegaDeg R A) n (x n) := by
      conv_lhs => rw [← DFinsupp.sum_single (f := x)]
      simp [DFinsupp.sum, DirectSum.lof_eq_of]; rfl
    have hzero : ∑ n ∈ x.support, universalDCMorphism D
        (DirectSum.lof R ℕ (OmegaDeg R A) n (x n)) = 0 := by
      rw [← map_sum, ← hsum, LinearMap.mem_ker.mp hx]
    have hcomp : ∀ n ∈ x.support,
        universalDCMorphism D (DirectSum.lof R ℕ (OmegaDeg R A) n (x n)) = 0 := by
      intro n hn
      have hsplit : universalDCMorphism D (DirectSum.lof R ℕ (OmegaDeg R A) n (x n)) =
          -∑ i ∈ x.support.erase n,
            universalDCMorphism D (DirectSum.lof R ℕ (OmegaDeg R A) i (x i)) := by
        apply eq_neg_of_add_eq_zero_left
        have hadd := Finset.add_sum_erase x.support
          (fun i ↦ universalDCMorphism D (DirectSum.lof R ℕ (OmegaDeg R A) i (x i))) hn
        exact hadd.trans hzero
      have hmem₁ : universalDCMorphism D (DirectSum.lof R ℕ (OmegaDeg R A) n (x n)) ∈ 𝒢 n :=
        universalDCMorphism_mem_grade D (DirectSum.lof_mem_summand (R := R) n (x n))
      have hmem₂ : universalDCMorphism D (DirectSum.lof R ℕ (OmegaDeg R A) n (x n)) ∈
          ⨆ j, ⨆ (_ : j ≠ n), 𝒢 j := by
        rw [hsplit]
        refine neg_mem (Submodule.sum_mem _ fun i hi ↦ ?_)
        have hne : i ≠ n := (Finset.mem_erase.mp hi).1
        refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hne ?_)
        exact universalDCMorphism_mem_grade D (DirectSum.lof_mem_summand (R := R) i (x i))
      exact Submodule.disjoint_def.mp (D.graded.isInternal.submodule_iSupIndep n) _ hmem₁ hmem₂
    rw [hsum]
    refine Submodule.sum_mem _ fun n hn ↦ Submodule.mem_iSup_of_mem n ?_
    exact ⟨LinearMap.mem_ker.mpr (hcomp n hn), DirectSum.lof_mem_summand (R := R) n (x n)⟩

/-- Universal quotient isomorphism `Ω(A) ⧸ ker ψ ≃ₗ[R] Γ` identifying any Hom-DC `Γ` over `(A, α)`
with a quotient of `UniversalDC R A` (`main.tex:371`). -/
noncomputable def universalDCQuotientEquiv :
    (UniversalDC R A ⧸ LinearMap.ker (universalDCMorphism D)) ≃ₗ[R] Γ :=
  LinearMap.quotKerEquivOfSurjective (universalDCMorphism D) (universalDCMorphism_surjective D)

@[simp] theorem universalDCQuotientEquiv_mk (x : UniversalDC R A) :
    universalDCQuotientEquiv D (Submodule.Quotient.mk x) = universalDCMorphism D x := by rfl

theorem isHomMap_universalDCQuotientEquiv :
    let _ := (isDifferentialHomIdeal_ker_universalDCMorphism D).toIsTwoSidedHomIdeal
    IsHomMap (universalDCQuotientEquiv D).toLinearMap := by
  let _ := (isDifferentialHomIdeal_ker_universalDCMorphism D).toIsTwoSidedHomIdeal
  exact (isHomMap_iff _).mpr fun q ↦ Quotient.inductionOn' q fun x ↦
    (isHomMap_universalDCMorphism D).map_twist x

theorem universalDCQuotientEquiv_one :
    let _ := (isDifferentialHomIdeal_ker_universalDCMorphism D).toIsTwoSidedHomIdeal
    universalDCQuotientEquiv D (one (R := R)) = one (R := R) (A := Γ) :=
  universalDCMorphism_one D

theorem universalDCQuotientEquiv_hmul
    (q₁ q₂ : UniversalDC R A ⧸ LinearMap.ker (universalDCMorphism D)) :
    let _ := (isDifferentialHomIdeal_ker_universalDCMorphism D).toIsTwoSidedHomIdeal
    universalDCQuotientEquiv D (hmul R q₁ q₂) =
      hmul R (universalDCQuotientEquiv D q₁) (universalDCQuotientEquiv D q₂) := by
  let _ := (isDifferentialHomIdeal_ker_universalDCMorphism D).toIsTwoSidedHomIdeal
  refine Quotient.inductionOn₂' q₁ q₂ fun x y ↦ universalDCMorphism_hmul D x y

theorem universalDCQuotientEquiv_ι₀ (a : A) :
    let hI := isDifferentialHomIdeal_ker_universalDCMorphism D
    let _ := hI.toIsTwoSidedHomIdeal
    universalDCQuotientEquiv D (((instHomDCUniversalDC R A).quotient _ hI).ι₀ a) = D.ι₀ a := by
  dsimp only
  rw [HomDC.quotient_ι₀, instHomDCUniversalDC_ι₀, universalDCQuotientEquiv_mk,
    universalDCMorphism_ι₀]

theorem universalDCQuotientEquiv_extDiff
    (q : UniversalDC R A ⧸ LinearMap.ker (universalDCMorphism D)) :
    let hI := isDifferentialHomIdeal_ker_universalDCMorphism D
    let _ := hI.toIsTwoSidedHomIdeal
    universalDCQuotientEquiv D (((instHomDCUniversalDC R A).quotient _ hI).extDiff q) =
      D.extDiff (universalDCQuotientEquiv D q) := by
  dsimp only
  induction q using Submodule.Quotient.induction_on with | _ x =>
  rw [HomDC.quotient_extDiff, quotientExtDiff_mk, instHomDCUniversalDC_extDiff,
    universalDCQuotientEquiv_mk, universalDCQuotientEquiv_mk, universalDCMorphism_extDiff]

theorem universalDCQuotientEquiv_grade (n : ℕ) :
    (quotientGrade (DirectSum.summand R (OmegaDeg R A))
      (LinearMap.ker (universalDCMorphism D)) n).map (universalDCQuotientEquiv D).toLinearMap =
    𝒢 n := by
  ext y
  simp only [Submodule.mem_map, mem_quotientGrade_iff]
  refine ⟨fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ hy ▸ universalDCMorphism_mem_grade D hx, fun hy ↦ ?_⟩
  rw [D.span_eq n] at hy
  induction hy using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨a, rfl⟩
    refine ⟨Submodule.Quotient.mk (DirectSum.lof R ℕ (OmegaDeg R A) n (omegaMonomial R A n a)),
      ⟨_, DirectSum.lof_mem_summand (R := R) n (omegaMonomial R A n a), rfl⟩, ?_⟩
    rw [LinearEquiv.coe_coe, universalDCQuotientEquiv_mk, universalDCMorphism_lof,
      universalDCMorphismDeg_omegaMonomial]
  | zero => exact ⟨0, ⟨0, zero_mem _, map_zero _⟩, map_zero _⟩
  | add _ _ _ _ hx₁ hx₂ =>
    rcases hx₁ with ⟨q₁, ⟨x₁, hx₁, rfl⟩, rfl⟩
    rcases hx₂ with ⟨q₂, ⟨x₂, hx₂, rfl⟩, rfl⟩
    exact ⟨_, ⟨x₁ + x₂, add_mem hx₁ hx₂, map_add _ _ _⟩, map_add _ _ _⟩
  | smul r _ _ hx₁ =>
    rcases hx₁ with ⟨q₁, ⟨x₁, hx₁, rfl⟩, rfl⟩
    exact ⟨_, ⟨r • x₁, Submodule.smul_mem _ r hx₁, map_smul _ _ _⟩, map_smul _ _ _⟩

end Universality

end Papers.arxiv_1905_10639

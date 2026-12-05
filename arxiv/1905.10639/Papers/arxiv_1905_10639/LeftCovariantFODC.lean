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

public import PaperLib.Algebra.MonoidalHomHopf.HomComodule
public import PaperLib.Algebra.MonoidalHomHopf.HomModule
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.List.TFAE
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Left-Covariant First-Order Differential Calculi over Hom-Quantum Spaces

Section 2 ("Left-Covariant FODC over Hom-quantum spaces") of Serkan Karaçuha, *Covariant
Differential Calculus Over Monoidal Hom-Hopf Algebras* (`arXiv:1905.10639v1`), over any commutative
ring `R`: Hom-quantum spaces (`rightHomComoduleAlgebra_cond`, `leftHomComoduleAlgebra_cond`),
first-order differential calculi (`HomFODC`, `diff`, Remark 2.3 spanning theorems,
`HomFODC.induction_on`), and left-covariant Hom-FODCs (`LeftCovariantHomFODC`,
`IsLeftCovariantHomFODC`, `coactLeft_unique`, `LeftCovariantHomFODC.ofMap`,
`LeftCovariantHomFODC.ofRelCond`, `leftCovariantHomFODC_tfae`).

## Source correspondence

- `main.tex` (`arXiv:1905.10639v1`), Section 2 (lines 50–159):
  - Definition 2.1 (lines 52–54): `rightHomComoduleAlgebra_cond`, `leftHomComoduleAlgebra_cond`.
  - Definition 2.2 & Remark 2.3 (lines 56–79): `HomFODC`, `diff`, `diff_one`,
    `isHomMap_iff_map_one_eq_zero_of_leibniz`, `span_hsmulLeft_diff_hsmulRight_eq_top`,
    `span_hsmulLeft_diff_eq_top`, `span_diff_hsmulRight_eq_top`, `HomFODC.induction_on`.
  - Definition 2.4 (lines 80–99): `LeftCovariantHomFODC`, `IsLeftCovariantHomFODC`,
    `coactLeft_bimul_right`, `coactLeft_hsmulLeft_apply`, `coactLeft_hsmulRight_apply`,
    `isHomLeftColinear_diff`, `coactLeft_unique`.
  - Proposition 2.5 (lines 101–159): `LeftCovariantHomFODC.ofMap`, `LeftCovariantHomFODC.ofRelCond`,
    `leftCovariantHomFODC_tfae`, `isLeftCovariantHomFODC_iff_exists_homMap`,
    `isLeftCovariantHomFODC_iff_sum_eq_zero`, `isLeftCovariantHomFODC_iff_finset_sum_eq_zero`.

## Formalization notes

Line 88 of `main.tex` prints `hh'` for `h'h` in `(h' ⊗ ω)(h ⊗ a) = h'h ⊗ (ω · a)`; the proofs
use the genuine monoidal tensor right action `MonoidalHom.instHomBimoduleTensorProduct`.
-/

public section

namespace Papers.arxiv_1905_10639

open MonoidalHom
open scoped TensorProduct

/-! ### 1. Hom-quantum spaces (Hom-comodule algebras) -/

/-- Hom-algebra morphism conditions for `coactRight` on a `RightHomComoduleAlgebra`. -/
theorem rightHomComoduleAlgebra_cond {R B A : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    [MonoidalHomBialgebra R B] [AddCommGroup A] [Module R A] [RightHomComoduleAlgebra R B A] :
    IsHomMap (coactRight (R := R) (C := B) (M := A)) ∧
      (∀ a a' : A, coactRight (R := R) (C := B) (hmul R a a') =
        hmul R (coactRight (R := R) (C := B) a) (coactRight (R := R) (C := B) a')) ∧
      coactRight (R := R) (C := B) (one (R := R) (A := A)) =
        one (R := R) (A := A) ⊗ₜ[R] one (R := R) (A := B) :=
  ⟨isHomMap_coactRight, coactRight_hmul, coactRight_one⟩

/-- Hom-algebra morphism conditions for `coactLeft` on a `LeftHomComoduleAlgebra`. -/
theorem leftHomComoduleAlgebra_cond {R H A : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomBialgebra R H] [AddCommGroup A] [Module R A] [LeftHomComoduleAlgebra R H A] :
    IsHomMap (coactLeft (R := R) (C := H) (M := A)) ∧
      (∀ a a' : A, coactLeft (R := R) (C := H) (hmul R a a') =
        hmul R (coactLeft (R := R) (C := H) a) (coactLeft (R := R) (C := H) a')) ∧
      coactLeft (R := R) (C := H) (one (R := R) (A := A)) =
        one (R := R) (A := H) ⊗ₜ[R] one (R := R) (A := A) :=
  ⟨isHomMap_coactLeft, coactLeft_hmul, coactLeft_one⟩

/-! ### 2. First-order differential calculi (`HomFODC`) and spanning identities -/

section HomDerivations
variable {R A Γ : Type*} [CommRing R] [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup Γ] [Module R Γ] [HomModule R Γ] [HomBimodule R A A Γ]

/-- For an `R`-linear Leibniz map `d : A →ₗ[R] Γ`, `IsHomMap d` holds iff `d(1_A) = 0`. -/
theorem isHomMap_iff_map_one_eq_zero_of_leibniz (d : A →ₗ[R] Γ)
    (hd : ∀ a b : A, d (hmul R a b) = hsmulLeft R a (d b) + hsmulRight R (d a) b) :
    IsHomMap d ↔ d (one (R := R) (A := A)) = 0 := by
  refine ⟨fun hhom ↦ ?_, fun h0 ↦ (isHomMap_iff d).mpr fun a ↦ ?_⟩
  · have h1 := hd (one (R := R) (A := A)) (one (R := R) (A := A))
    rw [one_hmul, twist_one, one_hsmulLeft, hsmulRight_one, ← hhom.map_twist, twist_one] at h1
    exact add_left_cancel (h1.symm.trans (add_zero _).symm)
  · rw [← one_hmul a, hd, one_hsmulLeft, h0, zero_hsmulRight, add_zero]

private lemma leibniz_hsmulRight_hsmulLeft (d : A →ₗ[R] Γ) (hhom : IsHomMap d)
    (hd : ∀ x y : A, d (hmul R x y) = hsmulLeft R x (d y) + hsmulRight R (d x) y) (a b c : A) :
    hsmulRight R (hsmulLeft R a (d b)) c =
      hsmulLeft R (twist (R := R) a) (d (hmul R b (twistInv (R := R) c))) -
        hsmulLeft R (hmul R a b) (d c) := by
  rw [hsmulRight_hsmulLeft, eq_sub_of_add_eq' (hd b (twistInv (R := R) c)).symm, hsmulLeft_sub,
    ← hmul_hsmulLeft_twist, ← hhom.map_twist, twist_twistInv]

private lemma leibniz_bimul_gen (d : A →ₗ[R] Γ) (hhom : IsHomMap d)
    (hd : ∀ x y : A, d (hmul R x y) = hsmulLeft R x (d y) + hsmulRight R (d x) y)
    (a a₁ b₁ b : A) :
    hsmulLeft R (twist (R := R) a) (hsmulRight R (hsmulLeft R a₁ (d b₁)) b) =
      hsmulLeft R (hmul R a (twist (R := R) a₁)) (d (hmul R (twist (R := R) b₁) b)) -
        hsmulLeft R (hmul R a (hmul R a₁ b₁)) (d (twist (R := R) b)) := by
  rw [leibniz_hsmulRight_hsmulLeft d hhom hd a₁ b₁ b, hsmulLeft_sub, hsmulLeft_hsmulLeft,
    hsmulLeft_hsmulLeft, twistInv_twist, ← hhom.map_twist, ← hhom.map_twist, ← hmul_twist,
    twist_twistInv]
end HomDerivations

/-- A first-order differential calculus (`HomFODC`) over a monoidal Hom-algebra `(A, α)` is an
`(A, α)`-Hom-bimodule `(Γ, γ)` with an `R`-linear derivation `diff : A →ₗ[R] Γ` satisfying the
Leibniz rule, commuting with `twist`, and linearly spanning `Γ` via `(a · db) · c`. -/
class HomFODC (R A Γ : Type*) [CommRing R] [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
    [AddCommGroup Γ] [Module R Γ] [HomModule R Γ] extends HomBimodule R A A Γ where
  /-- The exterior derivation `d : A →ₗ[R] Γ`. -/
  diff : A →ₗ[R] Γ
  /-- Leibniz rule: `d(a b) = a · db + da · b`. -/
  diff_hmul : ∀ a b : A, diff (hmul R a b) = hsmulLeft R a (diff b) + hsmulRight R (diff a) b
  /-- Compatibility with the structural Hom-twists: `d(α(a)) = γ(d(a))`. -/
  diff_twist : ∀ a : A, diff (twist (R := R) a) = twist (R := R) (diff a)
  /-- Surjectivity condition: `Γ` is linearly spanned over `R` by `(a · db) · c`. -/
  span_eq_top :
    Submodule.span R {ω : Γ | ∃ a b c : A, ω = hsmulRight R (hsmulLeft R a (diff b)) c} = ⊤

export HomFODC (diff)

private def genProj (R A Γ : Type*) [CommRing R] [AddCommGroup A] [Module R A]
    [MonoidalHomAlgebra R A] [AddCommGroup Γ] [Module R Γ] [HomModule R Γ] [HomFODC R A Γ] :
    A ⊗[R] A →ₗ[R] Γ :=
  TensorProduct.lift (LinearMap.mk₂ R (fun a b ↦ hsmulLeft R a (diff (R := R) (Γ := Γ) b))
    (fun a₁ a₂ b ↦ add_hsmulLeft a₁ a₂ (diff b)) (fun r a b ↦ smul_hsmulLeft r a (diff b))
    (fun a b₁ b₂ ↦ by rw [map_add, hsmulLeft_add]) (fun r a b ↦ by rw [map_smul, hsmulLeft_smul]))

section HomFODCAPI
variable {R A Γ : Type*} [CommRing R] [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup Γ] [Module R Γ] [HomModule R Γ] [HomFODC R A Γ]

/-- Leibniz rule for the exterior derivation `diff` on a `HomFODC`. -/
theorem diff_hmul_apply (a b : A) : diff (R := R) (Γ := Γ) (hmul R a b) =
    hsmulLeft R a (diff (R := R) (Γ := Γ) b) + hsmulRight R (diff (R := R) (Γ := Γ) a) b :=
  HomFODC.diff_hmul a b

/-- The exterior derivation `diff : A →ₗ[R] Γ` is a Hom-linear map. -/
theorem isHomMap_diff : IsHomMap (diff (R := R) (A := A) (Γ := Γ)) :=
  (isHomMap_iff _).mpr HomFODC.diff_twist

@[simp] theorem diff_twist_apply (a : A) :
    diff (R := R) (Γ := Γ) (twist (R := R) a) = twist (R := R) (diff (R := R) (Γ := Γ) a) :=
  HomFODC.diff_twist a
@[simp] theorem diff_twistInv_apply (a : A) :
    diff (R := R) (Γ := Γ) (twistInv (R := R) a) = twistInv (R := R) (diff (R := R) (Γ := Γ) a) :=
  (isHomMap_diff (R := R) (A := A) (Γ := Γ)).map_twistInv a
@[simp] theorem diff_one : diff (R := R) (Γ := Γ) (one (R := R) (A := A)) = 0 :=
  (isHomMap_iff_map_one_eq_zero_of_leibniz (diff (R := R) (A := A) (Γ := Γ))
    HomFODC.diff_hmul).mp isHomMap_diff

/-- Bimodule compatibility `(a · db) · c = α(a) · (db · α⁻¹(c))` in a `HomFODC`. -/
theorem hsmulRight_hsmulLeft_diff_eq (a b c : A) :
    hsmulRight R (hsmulLeft R a (diff (R := R) (Γ := Γ) b)) c =
      hsmulLeft R (twist (R := R) a)
        (hsmulRight R (diff (R := R) (Γ := Γ) b) (twistInv (R := R) c)) :=
  hsmulRight_hsmulLeft a (diff b) c

/-- In any `HomFODC`, `Γ` is linearly spanned over `R` by elements `a · (db · c)`. -/
theorem span_hsmulLeft_diff_hsmulRight_eq_top : Submodule.span R
    {ω : Γ | ∃ a b c : A, ω = hsmulLeft R a (hsmulRight R (diff (R := R) (Γ := Γ) b) c)} = ⊤ := by
  rw [eq_top_iff, ← HomFODC.span_eq_top (R := R) (A := A) (Γ := Γ), Submodule.span_le]
  rintro _ ⟨a, b, c, rfl⟩
  exact Submodule.subset_span
    ⟨twist (R := R) a, b, twistInv (R := R) c, hsmulRight_hsmulLeft_diff_eq a b c⟩

/-- Right-action Leibniz expansion `(a · db) · c = d(a b) · c - d(α(a)) · (b α⁻¹(c))`. -/
theorem hsmulRight_hsmulLeft_diff_eq_diff_hsmulRight_sub (a b c : A) :
    hsmulRight R (hsmulLeft R a (diff (R := R) (Γ := Γ) b)) c =
      hsmulRight R (diff (R := R) (Γ := Γ) (hmul R a b)) c -
        hsmulRight R (diff (R := R) (Γ := Γ) (twist (R := R) a))
          (hmul R b (twistInv (R := R) c)) := by
  rw [eq_sub_of_add_eq (diff_hmul_apply a b).symm, sub_hsmulRight, hsmulRight_hsmulRight,
    diff_twist_apply]

/-- Left-action Leibniz expansion `α(a) · (db · α⁻¹(c)) = α(a) · d(b α⁻¹(c)) - (a b) · dc`. -/
theorem twist_hsmulLeft_diff_hsmulRight_twistInv (a b c : A) :
    hsmulLeft R (twist (R := R) a)
        (hsmulRight R (diff (R := R) (Γ := Γ) b) (twistInv (R := R) c)) =
      hsmulLeft R (twist (R := R) a)
          (diff (R := R) (Γ := Γ) (hmul R b (twistInv (R := R) c))) -
        hsmulLeft R (hmul R a b) (diff (R := R) (Γ := Γ) c) := by
  rw [← hsmulRight_hsmulLeft_diff_eq]
  exact leibniz_hsmulRight_hsmulLeft _ isHomMap_diff HomFODC.diff_hmul a b c

/-- Combined right-to-left reduction `(a · db) · c = α(a) · d(b α⁻¹(c)) - (a b) · dc`. -/
theorem hsmulRight_hsmulLeft_diff (a b c : A) :
    hsmulRight R (hsmulLeft R a (diff (R := R) (Γ := Γ) b)) c =
      hsmulLeft R (twist (R := R) a)
          (diff (R := R) (Γ := Γ) (hmul R b (twistInv (R := R) c))) -
        hsmulLeft R (hmul R a b) (diff (R := R) (Γ := Γ) c) :=
  leibniz_hsmulRight_hsmulLeft _ isHomMap_diff HomFODC.diff_hmul a b c

/-- Every `HomFODC` is linearly spanned over `R` by elements `a · db` (`Γ = A · dA`). -/
theorem span_hsmulLeft_diff_eq_top :
    Submodule.span R {ω : Γ | ∃ a b : A, ω = hsmulLeft R a (diff (R := R) (Γ := Γ) b)} = ⊤ := by
  rw [eq_top_iff, ← HomFODC.span_eq_top (R := R) (A := A) (Γ := Γ), Submodule.span_le]
  rintro _ ⟨a, b, c, rfl⟩; rw [hsmulRight_hsmulLeft_diff]
  exact sub_mem (Submodule.subset_span ⟨_, _, rfl⟩) (Submodule.subset_span ⟨_, _, rfl⟩)

/-- Every `HomFODC` is linearly spanned over `R` by elements `da · b` (`Γ = dA · A`). -/
theorem span_diff_hsmulRight_eq_top :
    Submodule.span R {ω : Γ | ∃ a b : A, ω = hsmulRight R (diff (R := R) (Γ := Γ) a) b} = ⊤ := by
  rw [eq_top_iff, ← HomFODC.span_eq_top (R := R) (A := A) (Γ := Γ), Submodule.span_le]
  rintro _ ⟨a, b, c, rfl⟩; rw [hsmulRight_hsmulLeft_diff_eq_diff_hsmulRight_sub]
  exact sub_mem (Submodule.subset_span ⟨_, _, rfl⟩) (Submodule.subset_span ⟨_, _, rfl⟩)

/-- Every `1`-form `ω : Γ` in a `HomFODC` decomposes as a finite sum `∑ i, a_i · db_i`. -/
theorem HomFODC.exists_fin_sum_eq (ω : Γ) : ∃ (n : ℕ) (a b : Fin n → A),
    ω = ∑ i : Fin n, hsmulLeft R (a i) (diff (R := R) (Γ := Γ) (b i)) := by
  let S : Submodule R Γ :=
    { carrier := {x : Γ | ∃ (n : ℕ) (a b : Fin n → A),
        x = ∑ i : Fin n, hsmulLeft R (a i) (diff (R := R) (Γ := Γ) (b i))}
      zero_mem' := ⟨0, Fin.elim0, Fin.elim0, by simp⟩
      add_mem' := fun {_ _} ⟨m, a₁, b₁, h₁⟩ ⟨n, a₂, b₂, h₂⟩ ↦ ⟨m + n, Fin.append a₁ a₂,
        Fin.append b₁ b₂, by
          rw [h₁, h₂, Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]⟩
      smul_mem' := fun r {_} ⟨n, a, b, h⟩ ↦
        ⟨n, fun i ↦ r • a i, b, by rw [h, Finset.smul_sum]; simp⟩ }
  have htop : S = ⊤ := by
    rw [eq_top_iff, ← span_hsmulLeft_diff_eq_top (R := R) (A := A) (Γ := Γ), Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩; exact ⟨1, fun _ ↦ a, fun _ ↦ b, by simp⟩
  exact show ω ∈ S by rw [htop]; trivial

/-- Induction principle for a `HomFODC` on generators `a · db`. -/
theorem HomFODC.induction_on {p : Γ → Prop} (ω : Γ) (zero : p 0)
    (gen : ∀ a b : A, p (hsmulLeft R a (diff (R := R) (Γ := Γ) b)))
    (add : ∀ x y : Γ, p x → p y → p (x + y)) : p ω := by
  obtain ⟨n, a, b, rfl⟩ := HomFODC.exists_fin_sum_eq (R := R) (A := A) (Γ := Γ) ω
  induction n with
  | zero => simpa using zero
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]; exact add _ _ (ih (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)) (gen _ _)

/-- Two `R`-linear maps out of a `HomFODC` are equal if they agree on all `a · db`. -/
theorem HomFODC.linearMap_ext {M : Type*} [AddCommGroup M] [Module R M] {f g : Γ →ₗ[R] M}
    (h : ∀ a b : A, f (hsmulLeft R a (diff (R := R) (Γ := Γ) b)) =
      g (hsmulLeft R a (diff (R := R) (Γ := Γ) b))) : f = g := by
  ext ω
  exact HomFODC.induction_on (R := R) (A := A) (p := fun x ↦ f x = g x) ω (by simp) h
    fun x y hx hy ↦ by rw [map_add, map_add, hx, hy]

private lemma genProj_surjective : Function.Surjective (genProj R A Γ) := fun ω ↦ by
  obtain ⟨n, a, b, rfl⟩ := HomFODC.exists_fin_sum_eq (R := R) (A := A) (Γ := Γ) ω
  exact ⟨∑ i : Fin n, a i ⊗ₜ[R] b i, by simp [genProj, map_sum]⟩
end HomFODCAPI

/-! ### 3. Left-covariant Hom-FODCs and uniqueness of the left Hom-coaction -/

/-- A left-covariant first-order differential calculus (`LeftCovariantHomFODC`) over a left
`(H, β)`-Hom-comodule algebra `(A, α)` is an `(A, α)`-Hom-FODC `(Γ, γ)` with a left coaction
sharing the `HomModule` twist `γ`, satisfying bimodule covariance and colinearity of `diff`. -/
class LeftCovariantHomFODC (R H A Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomBialgebra R H] [AddCommGroup A] [Module R A] [LeftHomComoduleAlgebra R H A]
    [AddCommGroup Γ] [Module R Γ] extends HomLeftComodule R H Γ, HomFODC R A Γ where
  /-- Bimodule covariance: `ϕ(α(a) · (ω · b)) = φ(α(a)) · (ϕ(ω) · φ(b))`. -/
  coactLeft_bimul : ∀ (a b : A) (ω : Γ),
    coactLeft (hsmulLeft R (HomModule.twist (R := R) a) (hsmulRight R ω b)) =
      hsmulLeft R (HomLeftComodule.coactLeft (R := R) (C := H) (HomModule.twist (R := R) a))
        (hsmulRight R (coactLeft ω) (HomLeftComodule.coactLeft (R := R) (C := H) b))
  /-- Left colinearity of `diff`: `ϕ(da) = (id ⊗ d)(φ(a))`. -/
  coactLeft_diff : ∀ (a : A), coactLeft (diff a) =
    (TensorProduct.map LinearMap.id diff) (HomLeftComodule.coactLeft (R := R) (C := H) a)

/-- Predicate stating that `(Γ, γ)` admits a left `(H, β)`-Hom-coaction making it left-covariant. -/
def IsLeftCovariantHomFODC (R H A Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomBialgebra R H] [AddCommGroup A] [Module R A] [LeftHomComoduleAlgebra R H A]
    [AddCommGroup Γ] [Module R Γ] [mΓ : HomModule R Γ] [hΓ : HomFODC R A Γ] : Prop :=
  ∃ (c : LeftCovariantHomFODC R H A Γ) (hm : c.toHomModule = mΓ), hm ▸ c.toHomFODC = hΓ

section LeftCovariantAPI
variable {R H A Γ : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomBialgebra R H]
  [AddCommGroup A] [Module R A] [LeftHomComoduleAlgebra R H A] [AddCommGroup Γ] [Module R Γ]

/-- Unfolding equality for `IsLeftCovariantHomFODC`. -/
theorem isLeftCovariantHomFODC_def [mΓ : HomModule R Γ] [hΓ : HomFODC R A Γ] :
    IsLeftCovariantHomFODC R H A Γ =
      ∃ (c : LeftCovariantHomFODC R H A Γ) (hm : c.toHomModule = mΓ), hm ▸ c.toHomFODC = hΓ :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

@[simp] theorem isLeftCovariantHomFODC_iff [mΓ : HomModule R Γ] [hΓ : HomFODC R A Γ] :
    IsLeftCovariantHomFODC R H A Γ ↔
      ∃ (c : HomLeftComodule R H Γ) (_ : c.toHomModule = mΓ),
        (∀ (a b : A) (ω : Γ), c.coactLeft (hsmulLeft R (twist (R := R) a) (hsmulRight R ω b)) =
          hsmulLeft R (coactLeft (R := R) (C := H) (twist (R := R) a))
            (hsmulRight R (c.coactLeft ω) (coactLeft (R := R) (C := H) b))) ∧
        (∀ a : A, c.coactLeft (diff (R := R) (Γ := Γ) a) =
          (TensorProduct.map LinearMap.id (diff (R := R) (A := A) (Γ := Γ)))
            (coactLeft (R := R) (C := H) a)) := by
  refine ⟨fun ⟨c, hm, hf⟩ ↦ ?_, fun ⟨c, hmod, hbimul, hdiff⟩ ↦ ?_⟩
  · subst hm; subst hf; exact ⟨c.toHomLeftComodule, rfl, c.coactLeft_bimul, c.coactLeft_diff⟩
  · subst hmod
    let inst : LeftCovariantHomFODC R H A Γ :=
      { toHomLeftComodule := c, toHomFODC := hΓ,
        coactLeft_bimul := hbimul, coactLeft_diff := hdiff }
    exact ⟨inst, rfl, rfl⟩

/-- Any `LeftCovariantHomFODC` instance witnesses `IsLeftCovariantHomFODC`. -/
theorem LeftCovariantHomFODC.isLeftCovariantHomFODC [LeftCovariantHomFODC R H A Γ] :
    IsLeftCovariantHomFODC R H A Γ := ⟨inferInstance, rfl, rfl⟩

private lemma map_hsmulLeft_of_bimul [HomModule R Γ] [HomBimodule R A A Γ]
    {ϕ : Γ →ₗ[R] H ⊗[R] Γ} (hhom : IsHomMap ϕ)
    (hbimul : ∀ (a b : A) (ω : Γ), ϕ (hsmulLeft R (twist (R := R) a) (hsmulRight R ω b)) =
      hsmulLeft R (coactLeft (R := R) (C := H) (twist (R := R) a))
        (hsmulRight R (ϕ ω) (coactLeft (R := R) (C := H) b))) (a : A) (ω : Γ) :
    ϕ (hsmulLeft R a ω) = hsmulLeft R (coactLeft (R := R) (C := H) a) (ϕ ω) := by
  have h := hbimul (twistInv (R := R) a) (one (R := R) (A := A)) (twistInv (R := R) ω)
  rwa [twist_twistInv, twistInv_hsmulRight_one, hhom.map_twistInv, coactLeft_one,
    ← one_tensorProduct, twistInv_hsmulRight_one] at h
private lemma map_hsmulRight_of_bimul [HomModule R Γ] [HomBimodule R A A Γ]
    {ϕ : Γ →ₗ[R] H ⊗[R] Γ} (hhom : IsHomMap ϕ)
    (hbimul : ∀ (a b : A) (ω : Γ), ϕ (hsmulLeft R (twist (R := R) a) (hsmulRight R ω b)) =
      hsmulLeft R (coactLeft (R := R) (C := H) (twist (R := R) a))
        (hsmulRight R (ϕ ω) (coactLeft (R := R) (C := H) b))) (ω : Γ) (b : A) :
    ϕ (hsmulRight R ω b) = hsmulRight R (ϕ ω) (coactLeft (R := R) (C := H) b) := by
  have h := hbimul (one (R := R) (A := A)) (twistInv (R := R) b) (twistInv (R := R) ω)
  rwa [twist_one, twistInv_hsmulRight, one_hsmulLeft_twistInv, coactLeft_one, ← one_tensorProduct,
    hhom.map_twistInv, (isHomMap_coactLeft (R := R) (C := H) (M := A)).map_twistInv,
    twistInv_hsmulRight, one_hsmulLeft_twistInv] at h

/-- Uniqueness of the left Hom-coaction `ϕ : Γ →ₗ[R] H ⊗[R] Γ` on an `(A, α)`-Hom-FODC. -/
theorem coactLeft_unique [HomModule R Γ] [HomFODC R A Γ] {ϕ₁ ϕ₂ : Γ →ₗ[R] H ⊗[R] Γ}
    (hhom₁ : IsHomMap ϕ₁)
    (hbimul₁ : ∀ (a b : A) (ω : Γ), ϕ₁ (hsmulLeft R (twist (R := R) a) (hsmulRight R ω b)) =
      hsmulLeft R (coactLeft (R := R) (C := H) (twist (R := R) a))
        (hsmulRight R (ϕ₁ ω) (coactLeft (R := R) (C := H) b)))
    (hdiff₁ : ∀ a : A, ϕ₁ (diff (R := R) (Γ := Γ) a) =
      (TensorProduct.map LinearMap.id (diff (R := R) (A := A) (Γ := Γ)))
        (coactLeft (R := R) (C := H) a))
    (hhom₂ : IsHomMap ϕ₂)
    (hbimul₂ : ∀ (a b : A) (ω : Γ), ϕ₂ (hsmulLeft R (twist (R := R) a) (hsmulRight R ω b)) =
      hsmulLeft R (coactLeft (R := R) (C := H) (twist (R := R) a))
        (hsmulRight R (ϕ₂ ω) (coactLeft (R := R) (C := H) b)))
    (hdiff₂ : ∀ a : A, ϕ₂ (diff (R := R) (Γ := Γ) a) =
      (TensorProduct.map LinearMap.id (diff (R := R) (A := A) (Γ := Γ)))
        (coactLeft (R := R) (C := H) a)) : ϕ₁ = ϕ₂ := by
  apply HomFODC.linearMap_ext (A := A); intro a b
  rw [map_hsmulLeft_of_bimul hhom₁ hbimul₁, hdiff₁, map_hsmulLeft_of_bimul hhom₂ hbimul₂, hdiff₂]

@[simp] theorem coactLeft_diff_apply [LeftCovariantHomFODC R H A Γ] (a : A) :
    coactLeft (R := R) (C := H) (diff (R := R) (Γ := Γ) a) =
      (TensorProduct.map LinearMap.id (diff (R := R) (A := A) (Γ := Γ)))
        (coactLeft (R := R) (C := H) a) :=
  LeftCovariantHomFODC.coactLeft_diff a

/-- In a `LeftCovariantHomFODC`, `diff : A →ₗ[R] Γ` is left `(H, β)`-colinear. -/
theorem isHomLeftColinear_diff [LeftCovariantHomFODC R H A Γ] :
    IsHomLeftColinear R H (diff (R := R) (A := A) (Γ := Γ)) :=
  (isHomLeftColinear_iff _).mpr ⟨isHomMap_diff, LinearMap.ext coactLeft_diff_apply⟩

/-- Right-associated bimodule covariance `ϕ((a · ω) · α(b)) = (φ(a) · ϕ(ω)) · φ(α(b))`. -/
theorem coactLeft_bimul_right [LeftCovariantHomFODC R H A Γ] (a b : A) (ω : Γ) :
    coactLeft (R := R) (C := H) (hsmulRight R (hsmulLeft R a ω) (twist (R := R) b)) =
      hsmulRight R (hsmulLeft R (coactLeft (R := R) (C := H) a) (coactLeft (R := R) (C := H) ω))
        (coactLeft (R := R) (C := H) (twist (R := R) b)) := by
  rw [← hsmul_assoc_apply, LeftCovariantHomFODC.coactLeft_bimul (R := R) (H := H),
    coactLeft_twist_apply, coactLeft_twist_apply, hsmul_assoc_apply]

@[simp] theorem coactLeft_hsmulLeft_apply [LeftCovariantHomFODC R H A Γ] (a : A) (ω : Γ) :
    coactLeft (R := R) (C := H) (hsmulLeft R a ω) =
      hsmulLeft R (coactLeft (R := R) (C := H) a) (coactLeft (R := R) (C := H) ω) :=
  map_hsmulLeft_of_bimul (isHomMap_coactLeft (R := R) (C := H) (M := Γ))
    (LeftCovariantHomFODC.coactLeft_bimul (R := R) (H := H)) a ω
@[simp] theorem coactLeft_hsmulRight_apply [LeftCovariantHomFODC R H A Γ] (ω : Γ) (b : A) :
    coactLeft (R := R) (C := H) (hsmulRight R ω b) =
      hsmulRight R (coactLeft (R := R) (C := H) ω) (coactLeft (R := R) (C := H) b) :=
  map_hsmulRight_of_bimul (isHomMap_coactLeft (R := R) (C := H) (M := Γ))
    (LeftCovariantHomFODC.coactLeft_bimul (R := R) (H := H)) ω b

/-- Formula for the left coaction on a generator `a · db` of a `LeftCovariantHomFODC`. -/
theorem coactLeft_hsmulLeft_diff [LeftCovariantHomFODC R H A Γ] (a b : A) :
    coactLeft (R := R) (C := H) (hsmulLeft R a (diff (R := R) (Γ := Γ) b)) =
      hsmulLeft R (coactLeft (R := R) (C := H) a)
        ((TensorProduct.map LinearMap.id (diff (R := R) (A := A) (Γ := Γ)))
          (coactLeft (R := R) (C := H) b)) := by
  rw [coactLeft_hsmulLeft_apply, coactLeft_diff_apply]
end LeftCovariantAPI

/-! ### 4. Characterization of left-covariance of a Hom-FODC -/

private abbrev idTensorDiff (R H A Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
    [AddCommGroup Γ] [Module R Γ] [HomModule R Γ] [HomFODC R A Γ] : H ⊗[R] A →ₗ[R] H ⊗[R] Γ :=
  TensorProduct.map (LinearMap.id (R := R) (M := H)) (diff (R := R) (A := A) (Γ := Γ))

private abbrev RelCondProp (R H A Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomBialgebra R H] [AddCommGroup A] [Module R A] [LeftHomComoduleAlgebra R H A]
    [AddCommGroup Γ] [Module R Γ] [HomModule R Γ] [HomFODC R A Γ] : Prop :=
  ∀ (n : ℕ) (a b : Fin n → A),
    ∑ i : Fin n, hsmulLeft R (a i) (diff (R := R) (Γ := Γ) (b i)) = 0 →
    ∑ i : Fin n, hsmulLeft R (coactLeft (R := R) (C := H) (a i))
      (idTensorDiff R H A Γ (coactLeft (R := R) (C := H) (b i))) = 0

section LeftCovarianceCharacterization
variable {R H A Γ : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomBialgebra R H]
  [AddCommGroup A] [Module R A] [LeftHomComoduleAlgebra R H A]
  [AddCommGroup Γ] [Module R Γ] [mΓ : HomModule R Γ] [hΓ : HomFODC R A Γ]

private lemma tensorMap_id_diff_hmul (u v : H ⊗[R] A) :
    idTensorDiff R H A Γ (hmul R u v) =
      hsmulLeft R u (idTensorDiff R H A Γ v) + hsmulRight R (idTensorDiff R H A Γ u) v :=
  TensorProduct.inductionOn u (fun _ _ ↦ TensorProduct.inductionOn v
    (fun _ _ ↦ by
      simp [idTensorDiff, diff_hmul_apply, TensorProduct.tmul_add, hsmulLeft_self, hsmulRight_self])
    fun _ _ hv₁ hv₂ ↦ by
      rw [hmul_add, map_add, map_add, hsmulLeft_add, hsmulRight_add, hv₁, hv₂, add_add_add_comm])
    fun _ _ hu₁ hu₂ ↦ by
      rw [add_hmul, map_add, map_add, add_hsmulLeft, add_hsmulRight, hu₁, hu₂, add_add_add_comm]
private lemma coassoc_step_one (ϕ : Γ →ₗ[R] H ⊗[R] Γ)
    (hϕ : ∀ a b : A, ϕ (hsmulLeft R a (diff (R := R) (Γ := Γ) b)) =
      hsmulLeft R (coactLeft (R := R) (C := H) a)
        (idTensorDiff R H A Γ (coactLeft (R := R) (C := H) b))) (u v : H ⊗[R] A) :
    (TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap ϕ)
        (hsmulLeft R u (idTensorDiff R H A Γ v)) =
      hsmulLeft R ((TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap
          (coactLeft (R := R) (C := H))) u)
        ((TensorProduct.map LinearMap.id (idTensorDiff R H A Γ))
          ((TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap
            (coactLeft (R := R) (C := H))) v)) :=
  TensorProduct.inductionOn u (fun _ _ ↦ TensorProduct.inductionOn v
    (fun _ _ ↦ by simp [idTensorDiff, hϕ, hsmulLeft_self, hmul_twistInv])
    fun _ _ hv₁ hv₂ ↦ by simp only [map_add, hsmulLeft_add, hv₁, hv₂])
    fun _ _ hu₁ hu₂ ↦ by simp only [map_add, add_hsmulLeft, hu₁, hu₂]
private lemma coassoc_step_diff (v : H ⊗[R] A) :
    (TensorProduct.map LinearMap.id (idTensorDiff R H A Γ))
      ((TensorProduct.assoc R H H A) ((TensorProduct.map (comul (R := R) (C := H))
        (twistInv (R := R) (M := A)).toLinearMap) v)) =
      (TensorProduct.assoc R H H Γ) ((TensorProduct.map (comul (R := R) (C := H))
        (twistInv (R := R) (M := Γ)).toLinearMap) (idTensorDiff R H A Γ v)) := by
  refine TensorProduct.inductionOn v (fun h _ ↦ ?_) fun _ _ hv₁ hv₂ ↦ by
    simp only [map_add, hv₁, hv₂]
  simp only [idTensorDiff, TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe]
  exact TensorProduct.inductionOn (comul (R := R) (C := H) h) (fun _ _ ↦ by simp)
    fun _ _ hx hy ↦ by simp only [TensorProduct.add_tmul, map_add, hx, hy]
private lemma coassoc_step_combine (u : H ⊗[R] A) (w : H ⊗[R] Γ) :
    hsmulLeft R ((TensorProduct.assoc R H H A)
        ((TensorProduct.map (comul (R := R) (C := H)) (twistInv (R := R) (M := A)).toLinearMap) u))
      ((TensorProduct.assoc R H H Γ)
        ((TensorProduct.map (comul (R := R) (C := H)) (twistInv (R := R) (M := Γ)).toLinearMap)
          w)) =
      (TensorProduct.assoc R H H Γ)
        ((TensorProduct.map (comul (R := R) (C := H)) (twistInv (R := R) (M := Γ)).toLinearMap)
          (hsmulLeft R u w)) := by
  have hassoc (p q : H ⊗[R] H) (a' : A) (ω' : Γ) :
      hsmulLeft R ((TensorProduct.assoc R H H A) (p ⊗ₜ[R] a'))
        ((TensorProduct.assoc R H H Γ) (q ⊗ₜ[R] ω')) =
        (TensorProduct.assoc R H H Γ) (hmul R p q ⊗ₜ[R] hsmulLeft R a' ω') :=
    TensorProduct.inductionOn p (fun _ _ ↦ TensorProduct.inductionOn q
      (fun _ _ ↦ by simp [hsmulLeft_self])
      fun _ _ hq₁ hq₂ ↦ by
        simp only [TensorProduct.add_tmul, map_add, hsmulLeft_add, hmul_add, hq₁, hq₂])
      fun _ _ hp₁ hp₂ ↦ by
        simp only [TensorProduct.add_tmul, map_add, add_hsmulLeft, add_hmul, hp₁, hp₂]
  exact TensorProduct.inductionOn u (fun _ _ ↦ TensorProduct.inductionOn w
    (fun _ _ ↦ by
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe, hsmulLeft_tmul, hsmulLeft_self,
        hassoc, ← comul_hmul, twistInv_hsmulLeft])
    fun _ _ hw₁ hw₂ ↦ by simp only [map_add, hsmulLeft_add, hw₁, hw₂])
    fun _ _ hu₁ hu₂ ↦ by simp only [map_add, add_hsmulLeft, hu₁, hu₂]
private lemma counit_lid_hsmulLeft (u : H ⊗[R] A) (w : H ⊗[R] Γ) :
    (TensorProduct.lid R Γ) ((TensorProduct.map (counit (R := R) (C := H)) LinearMap.id)
        (hsmulLeft R u w)) =
      hsmulLeft R
        ((TensorProduct.lid R A) ((TensorProduct.map (counit (R := R) (C := H)) LinearMap.id) u))
        ((TensorProduct.lid R Γ)
          ((TensorProduct.map (counit (R := R) (C := H)) LinearMap.id) w)) :=
  TensorProduct.inductionOn u (fun _ _ ↦ TensorProduct.inductionOn w
    (fun _ _ ↦ by
      simp only [hsmulLeft_tmul, hsmulLeft_self, TensorProduct.map_tmul, LinearMap.id_apply,
        TensorProduct.lid_tmul, counit_hmul_apply, mul_smul, smul_hsmulLeft, hsmulLeft_smul]
      rw [smul_comm])
    fun _ _ hw₁ hw₂ ↦ by simp only [hsmulLeft_add, map_add, hw₁, hw₂])
    fun _ _ hu₁ hu₂ ↦ by simp only [add_hsmulLeft, map_add, hu₁, hu₂]
private lemma counit_lid_diff (v : H ⊗[R] A) :
    (TensorProduct.lid R Γ)
        ((TensorProduct.map (counit (R := R) (C := H)) LinearMap.id) (idTensorDiff R H A Γ v)) =
      diff (R := R) (Γ := Γ) ((TensorProduct.lid R A)
        ((TensorProduct.map (counit (R := R) (C := H)) LinearMap.id) v)) :=
  TensorProduct.inductionOn v (fun _ _ ↦ by simp [idTensorDiff])
    fun _ _ hv₁ hv₂ ↦ by simp only [map_add, hv₁, hv₂]

/-- Construct a `LeftCovariantHomFODC` from `ϕ : Γ →ₗ[R] H ⊗[R] Γ` satisfying
`ϕ(a · db) = φ(a) · (id ⊗ d)(φ(b))`. -/
@[expose, instance_reducible]
def LeftCovariantHomFODC.ofMap (ϕ : Γ →ₗ[R] H ⊗[R] Γ)
    (hϕ : ∀ a b : A, ϕ (hsmulLeft R a (diff (R := R) (Γ := Γ) b)) =
      hsmulLeft R (coactLeft (R := R) (C := H) a)
        ((TensorProduct.map LinearMap.id (diff (R := R) (A := A) (Γ := Γ)))
          (coactLeft (R := R) (C := H) b))) : LeftCovariantHomFODC R H A Γ where
  toHomModule := mΓ
  toHomFODC := hΓ
  coactLeft := ϕ
  coactLeft_twist := by
    have hD : IsHomMap (idTensorDiff R H A Γ) := isHomMap_id.tensorMap isHomMap_diff
    apply HomFODC.linearMap_ext (A := A); intro a b
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← twist_hsmulLeft, ← diff_twist_apply, hϕ, coactLeft_twist_apply, coactLeft_twist_apply,
      ← idTensorDiff, hD.map_twist, twist_hsmulLeft, ← hϕ]; rfl
  hom_coassoc_left := by
    apply HomFODC.linearMap_ext (A := A); intro a b
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hϕ]
    rw [← idTensorDiff, coassoc_step_one ϕ hϕ, hom_coassoc_left_apply, hom_coassoc_left_apply]
    simp only [LinearEquiv.coe_coe, coassoc_step_diff, coassoc_step_combine]
  counit_coactLeft := by
    apply HomFODC.linearMap_ext (A := A); intro a b
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hϕ]
    rw [counit_lid_hsmulLeft, ← idTensorDiff, counit_lid_diff, counit_coactLeft_apply,
      counit_coactLeft_apply, diff_twistInv_apply, twistInv_hsmulLeft]
  coactLeft_bimul a b ω := by
    have hD : IsHomMap (idTensorDiff R H A Γ) := isHomMap_id.tensorMap isHomMap_diff
    refine HomFODC.induction_on (R := R) (A := A) (p := fun x ↦
      ϕ (hsmulLeft R (twist (R := R) a) (hsmulRight R x b)) =
        hsmulLeft R (coactLeft (R := R) (C := H) (twist (R := R) a))
          (hsmulRight R (ϕ x) (coactLeft (R := R) (C := H) b))) ω (by simp) (fun a₁ b₁ ↦ ?_)
      fun x y hx hy ↦ by simp only [add_hsmulRight, hsmulLeft_add, map_add, hx, hy]
    rw [leibniz_bimul_gen (diff (R := R) (A := A) (Γ := Γ)) isHomMap_diff HomFODC.diff_hmul,
      map_sub, hϕ, hϕ, coactLeft_hmul, coactLeft_hmul, coactLeft_hmul, coactLeft_hmul,
      coactLeft_twist_apply, coactLeft_twist_apply, coactLeft_twist_apply, ← idTensorDiff,
      ← leibniz_bimul_gen _ hD tensorMap_id_diff_hmul, ← coactLeft_twist_apply, ← hϕ]
  coactLeft_diff a := by
    have hD : IsHomMap (idTensorDiff R H A Γ) := isHomMap_id.tensorMap isHomMap_diff
    conv_lhs => rw [show diff (R := R) (Γ := Γ) a = hsmulLeft R (one (R := R) (A := A))
      (diff (R := R) (Γ := Γ) (twistInv (R := R) a)) by
        rw [diff_twistInv_apply, one_hsmulLeft_twistInv]]
    rw [hϕ, coactLeft_one, ← one_tensorProduct, coactLeft_twistInv_apply, ← idTensorDiff,
      hD.map_twistInv, one_hsmulLeft_twistInv]

@[simp] theorem LeftCovariantHomFODC.ofMap_coactLeft (ϕ : Γ →ₗ[R] H ⊗[R] Γ)
    (hϕ : ∀ a b : A, ϕ (hsmulLeft R a (diff (R := R) (Γ := Γ) b)) =
      hsmulLeft R (coactLeft (R := R) (C := H) a)
        ((TensorProduct.map LinearMap.id (diff (R := R) (A := A) (Γ := Γ)))
          (coactLeft (R := R) (C := H) b))) :
    (LeftCovariantHomFODC.ofMap ϕ hϕ).coactLeft = ϕ := rfl

private def genCoactTarget : A ⊗[R] A →ₗ[R] H ⊗[R] Γ :=
  TensorProduct.lift (LinearMap.mk₂ R
    (fun a b ↦ hsmulLeft R (coactLeft (R := R) (C := H) a)
      (idTensorDiff R H A Γ (coactLeft (R := R) (C := H) b)))
    (fun a₁ a₂ b ↦ by rw [map_add, add_hsmulLeft]) (fun r a b ↦ by rw [map_smul, smul_hsmulLeft])
    (fun a b₁ b₂ ↦ by rw [map_add, map_add, hsmulLeft_add])
    (fun r a b ↦ by rw [map_smul, map_smul, hsmulLeft_smul]))
private lemma exists_fin_tmul_sum {M : Type*} [AddCommGroup M] [Module R M] (z : M ⊗[R] M) :
    ∃ (n : ℕ) (a b : Fin n → M), z = ∑ i : Fin n, a i ⊗ₜ[R] b i :=
  TensorProduct.inductionOn z (fun a b ↦ ⟨1, fun _ ↦ a, fun _ ↦ b, by simp⟩)
    fun _ _ ⟨m, a₁, b₁, h₁⟩ ⟨n, a₂, b₂, h₂⟩ ↦ ⟨m + n, Fin.append a₁ a₂, Fin.append b₁ b₂, by
      rw [h₁, h₂, Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]⟩
private noncomputable def coactOfRelCond (hrel : RelCondProp R H A Γ) : Γ →ₗ[R] H ⊗[R] Γ :=
  have hker : LinearMap.ker (genProj R A Γ) ≤
      LinearMap.ker (genCoactTarget (R := R) (H := H) (A := A) (Γ := Γ)) := fun z hz ↦ by
    obtain ⟨n, a, b, rfl⟩ := exists_fin_tmul_sum (R := R) z
    rw [LinearMap.mem_ker, map_sum] at hz ⊢
    simp only [genProj, genCoactTarget, TensorProduct.lift.tmul, LinearMap.mk₂_apply] at hz ⊢
    exact hrel n a b hz
  (Submodule.liftQ _ _ hker).comp
    ((genProj R A Γ).quotKerEquivOfSurjective genProj_surjective).symm.toLinearMap
private lemma coactOfRelCond_hsmulLeft_diff (hrel : RelCondProp R H A Γ) (a b : A) :
    coactOfRelCond hrel (hsmulLeft R a (diff (R := R) (Γ := Γ) b)) =
      hsmulLeft R (coactLeft (R := R) (C := H) a)
        (idTensorDiff R H A Γ (coactLeft (R := R) (C := H) b)) := by
  change coactOfRelCond hrel (genProj R A Γ (a ⊗ₜ[R] b)) = _; simp [coactOfRelCond, genCoactTarget]

/-- Construct a `LeftCovariantHomFODC` from the finite-sum relation condition. -/
@[instance_reducible] noncomputable def LeftCovariantHomFODC.ofRelCond
    (hrel : ∀ (n : ℕ) (a b : Fin n → A),
      ∑ i : Fin n, hsmulLeft R (a i) (diff (R := R) (Γ := Γ) (b i)) = 0 →
      ∑ i : Fin n, hsmulLeft R (coactLeft (R := R) (C := H) (a i))
        ((TensorProduct.map LinearMap.id (diff (R := R) (A := A) (Γ := Γ)))
          (coactLeft (R := R) (C := H) (b i))) = 0) : LeftCovariantHomFODC R H A Γ :=
  LeftCovariantHomFODC.ofMap (coactOfRelCond hrel) (coactOfRelCond_hsmulLeft_diff hrel)

/-- Action of `LeftCovariantHomFODC.ofRelCond` on generators `a · db`. -/
theorem LeftCovariantHomFODC.ofRelCond_coactLeft_hsmulLeft_diff
    (hrel : ∀ (n : ℕ) (a b : Fin n → A),
      ∑ i : Fin n, hsmulLeft R (a i) (diff (R := R) (Γ := Γ) (b i)) = 0 →
      ∑ i : Fin n, hsmulLeft R (coactLeft (R := R) (C := H) (a i))
        ((TensorProduct.map LinearMap.id (diff (R := R) (A := A) (Γ := Γ)))
          (coactLeft (R := R) (C := H) (b i))) = 0) (a b : A) :
    (LeftCovariantHomFODC.ofRelCond hrel).coactLeft (hsmulLeft R a (diff (R := R) (Γ := Γ) b)) =
      hsmulLeft R (coactLeft (R := R) (C := H) a) ((TensorProduct.map LinearMap.id
        (diff (R := R) (A := A) (Γ := Γ))) (coactLeft (R := R) (C := H) b)) :=
  coactOfRelCond_hsmulLeft_diff hrel a b

/-- Three-way characterization of left-covariance of an `(A, α)`-Hom-FODC `(Γ, γ)`:
(1) `IsLeftCovariantHomFODC`, (2) Hom-linear `ϕ` on `a · db`, (3) finite-sum relation condition. -/
theorem leftCovariantHomFODC_tfae : List.TFAE [IsLeftCovariantHomFODC R H A Γ,
    ∃ ϕ : Γ →ₗ[R] H ⊗[R] Γ, IsHomMap ϕ ∧ ∀ a b : A, ϕ (hsmulLeft R a (diff (R := R) (Γ := Γ) b)) =
      hsmulLeft R (coactLeft (R := R) (C := H) a) ((TensorProduct.map LinearMap.id
        (diff (R := R) (A := A) (Γ := Γ))) (coactLeft (R := R) (C := H) b)),
    ∀ (n : ℕ) (a b : Fin n → A),
      ∑ i : Fin n, hsmulLeft R (a i) (diff (R := R) (Γ := Γ) (b i)) = 0 →
      ∑ i : Fin n, hsmulLeft R (coactLeft (R := R) (C := H) (a i)) ((TensorProduct.map LinearMap.id
        (diff (R := R) (A := A) (Γ := Γ))) (coactLeft (R := R) (C := H) (b i))) = 0] := by
  refine List.tfae_of_cycle (List.isChain_cons_cons.mpr ⟨?_, List.isChain_cons_cons.mpr
    ⟨?_, List.isChain_singleton _⟩⟩) ?_
  · rintro ⟨c, rfl, rfl⟩; let _ := c
    exact ⟨coactLeft (R := R) (C := H) (M := Γ), isHomMap_coactLeft, coactLeft_hsmulLeft_diff⟩
  · rintro ⟨ϕ, _, hϕ⟩ n a b hsum
    rw [← Finset.sum_congr rfl fun i _ ↦ hϕ (a i) (b i), ← map_sum ϕ, hsum, map_zero]
  · intro hrel; exact ⟨LeftCovariantHomFODC.ofRelCond hrel, rfl, rfl⟩

/-- Left-covariance of a `HomFODC` iff existence of a Hom-linear `ϕ` on generators `a · db`. -/
theorem isLeftCovariantHomFODC_iff_exists_homMap : IsLeftCovariantHomFODC R H A Γ ↔
    ∃ ϕ : Γ →ₗ[R] H ⊗[R] Γ, IsHomMap ϕ ∧ ∀ a b : A, ϕ (hsmulLeft R a (diff (R := R) (Γ := Γ) b)) =
      hsmulLeft R (coactLeft (R := R) (C := H) a) ((TensorProduct.map LinearMap.id
        (diff (R := R) (A := A) (Γ := Γ))) (coactLeft (R := R) (C := H) b)) :=
  (leftCovariantHomFODC_tfae (R := R) (H := H) (A := A) (Γ := Γ)).out 1 2

/-- Left-covariance of a `HomFODC` is equivalent to the finite-sum relation condition. -/
theorem isLeftCovariantHomFODC_iff_sum_eq_zero : IsLeftCovariantHomFODC R H A Γ ↔
    ∀ (n : ℕ) (a b : Fin n → A),
      ∑ i : Fin n, hsmulLeft R (a i) (diff (R := R) (Γ := Γ) (b i)) = 0 →
      ∑ i : Fin n, hsmulLeft R (coactLeft (R := R) (C := H) (a i)) ((TensorProduct.map LinearMap.id
        (diff (R := R) (A := A) (Γ := Γ))) (coactLeft (R := R) (C := H) (b i))) = 0 :=
  (leftCovariantHomFODC_tfae (R := R) (H := H) (A := A) (Γ := Γ)).out 1 3

/-- Universe-polymorphic `Finset` form of the finite-sum relation criterion. -/
theorem isLeftCovariantHomFODC_iff_finset_sum_eq_zero.{u} : IsLeftCovariantHomFODC R H A Γ ↔
    ∀ {ι : Type u} (s : Finset ι) (a b : ι → A),
      ∑ i ∈ s, hsmulLeft R (a i) (diff (R := R) (Γ := Γ) (b i)) = 0 →
      ∑ i ∈ s, hsmulLeft R (coactLeft (R := R) (C := H) (a i)) ((TensorProduct.map LinearMap.id
        (diff (R := R) (A := A) (Γ := Γ))) (coactLeft (R := R) (C := H) (b i))) = 0 := by
  let f (x y : A) : Γ := hsmulLeft R x (diff (R := R) (Γ := Γ) y)
  let g (x y : A) : H ⊗[R] Γ := hsmulLeft R (coactLeft (R := R) (C := H) x)
    (idTensorDiff R H A Γ (coactLeft (R := R) (C := H) y))
  rw [isLeftCovariantHomFODC_iff_sum_eq_zero]
  refine ⟨fun hfin ι s a b hsum ↦ ?_, fun hf n a b h ↦ ?_⟩
  · let e : s ≃ Fin s.card := s.equivFin
    have hsum' := (e.symm.sum_comp fun x : s ↦ f (a x) (b x)).trans
      ((Finset.sum_coe_sort s _).trans hsum)
    exact (Finset.sum_coe_sort s _).symm.trans
      ((e.symm.sum_comp fun x : s ↦ g (a x) (b x)).symm.trans (hfin s.card _ _ hsum'))
  · have h' := (Equiv.ulift.sum_comp fun j : Fin n ↦ f (a j) (b j)).trans h
    exact (Equiv.ulift.sum_comp fun j : Fin n ↦ g (a j) (b j)).symm.trans
      (hf Finset.univ (fun i : ULift.{u} (Fin n) ↦ a i.down) (fun i ↦ b i.down) h')
end LeftCovarianceCharacterization

end Papers.arxiv_1905_10639

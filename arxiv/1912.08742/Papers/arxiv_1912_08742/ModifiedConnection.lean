module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Moshayedi, Fabio Musio, "Computation
   of Kontsevich Weights of Connection and Curvature Graphs for Symplectic Poisson Structures",
   arXiv:1912.08742, https://arxiv.org/abs/1912.08742, DOI:
   https://doi.org/10.4310/ATMP.2021.v25.n5.a5. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1912_08742.BianchiIdentity
public import Papers.arxiv_1912_08742.DegreeTwoPoincare

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Modified Deformed Grothendieck Connection, Curvature Formula, and Modified Bianchi Identity

Formalization of the modified deformed Grothendieck connection `\overline{\mathcal{D}}_G`
(Eq. `(94)`), its Leibniz derivation law for `symplecticStar`, the all-orders curvature commutator
identity `[(\overline{\mathcal{D}}_G)_a, (\overline{\mathcal{D}}_G)_b] \sigma =
[F^{\mathrm{mod}}_{ab}, \sigma]_\star`, and the modified Bianchi identity
`\sum_{\mathrm{cyc}} \overline{\mathcal{D}}_a F^{\mathrm{mod}}_{bc} = 0` from Moshayedi and
Musio (`arXiv:1912.08742v2`, Section 3.4).

## Main declarations

- `modifiedDeformedConn`, `deformedConnOneForm`, `deformedConnTwoForm`, `starWedge`,
  `fedosovCurvature`.
- `modifiedDeformedConn_star_const`, `modifiedDeformedConn_comm_const`,
  `modifiedDeformedConn_flat_of_curvature_eq_zero`,
  `modifiedDeformedConn_fedosovCurvature_cyclic_const`.

## Source correspondence

Corresponds to `Kontsevich_weights.tex` (`arXiv:1912.08742v2`), Section 3.4 (Eqs. `(94)`–`(95)`,
lines `1595–1601`).

## Formalization notes

Eq. `(95)` prints `+F^M` instead of `-F^M`; `modifiedDeformedConn_comm_const` shows that
flatness of `\overline{\mathcal{D}}_G` corresponds to vanishing of
`-F^{\mathrm{raw}} + d_{\mathcal{D}_G}\gamma + \gamma \wedge_\star \gamma`.
-/

public section

noncomputable section

namespace Papers.arxiv_1912_08742

open MvPowerSeries

section ModifiedConnection
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Modified deformed Grothendieck connection
`\overline{\mathcal{D}}_G = \mathcal{D}_G + [\gamma, \cdot]_\star` (Section 3.4, Eq. `(94)`). -/
@[expose] def modifiedDeformedConn (φ : FormalExpMap ι)
    (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ))
    (σ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)) (x : ι → ℝ) (l : ι) :
    PowerSeries (MvPowerSeries ι ℝ) :=
  deformedConn φ P σ x l +
    (symplecticStar (P x) (γ x l) (σ x) - symplecticStar (P x) (σ x) (γ x l))

theorem modifiedDeformedConn_def (φ : FormalExpMap ι) (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ))
    (σ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)) (x : ι → ℝ) (l : ι) :
    modifiedDeformedConn φ P γ σ x l = deformedConn φ P σ x l +
      (symplecticStar (P x) (γ x l) (σ x) - symplecticStar (P x) (σ x) (γ x l)) := rfl

/-- Deformed exterior covariant derivative on `1`-forms. -/
@[expose] def deformedConnOneForm (φ : FormalExpMap ι)
    (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (θ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ)) (x : ι → ℝ) (a b : ι) :
    PowerSeries (MvPowerSeries ι ℝ) :=
  deformedConn φ P (fun y ↦ θ y b) x a - deformedConn φ P (fun y ↦ θ y a) x b

theorem deformedConnOneForm_def (φ : FormalExpMap ι) (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (θ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ)) (x : ι → ℝ) (a b : ι) :
    deformedConnOneForm φ P θ x a b =
      deformedConn φ P (fun y ↦ θ y b) x a - deformedConn φ P (fun y ↦ θ y a) x b := rfl

theorem deformedConnOneForm_skew (φ : FormalExpMap ι) (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (θ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ)) (x : ι → ℝ) (a b : ι) :
    deformedConnOneForm φ P θ x b a = -deformedConnOneForm φ P θ x a b := by
  simp [deformedConnOneForm_def]

/-- Deformed exterior covariant derivative on `2`-forms. -/
@[expose] def deformedConnTwoForm (φ : FormalExpMap ι)
    (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (ω : (ι → ℝ) → ι → ι → PowerSeries (MvPowerSeries ι ℝ)) (x : ι → ℝ) (a b c : ι) :
    PowerSeries (MvPowerSeries ι ℝ) :=
  deformedConn φ P (fun y ↦ ω y b c) x a +
    deformedConn φ P (fun y ↦ ω y c a) x b +
    deformedConn φ P (fun y ↦ ω y a b) x c

/-- Star-product wedge `(\gamma \star \gamma)_{ab} = \gamma_a \star \gamma_b -
\gamma_b \star \gamma_a`. -/
@[expose] def starWedge (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ)) (x : ι → ℝ) (a b : ι) :
    PowerSeries (MvPowerSeries ι ℝ) :=
  symplecticStar (P x) (γ x a) (γ x b) - symplecticStar (P x) (γ x b) (γ x a)

omit [DecidableEq ι] in
theorem starWedge_def (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ)) (x : ι → ℝ) (a b : ι) :
    starWedge P γ x a b =
      symplecticStar (P x) (γ x a) (γ x b) - symplecticStar (P x) (γ x b) (γ x a) := rfl

omit [DecidableEq ι] in
theorem starWedge_skew (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ)) (x : ι → ℝ) (a b : ι) :
    starWedge P γ x b a = -starWedge P γ x a b := by
  simp [starWedge_def]

/-- Curvature 2-form `-F^{\mathrm{raw}} + d_{\mathcal{D}_G}\gamma + \gamma \wedge_\star \gamma`
whose vanishing makes `\overline{\mathcal{D}}_G` flat (corrected sign of Section 3.4, Eq. `(95)`).
-/
@[expose] def fedosovCurvature (φ : FormalExpMap ι) (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ)) (x : ι → ℝ) (a b : ι) :
    PowerSeries (MvPowerSeries ι ℝ) :=
  -weylCurv φ P x a b + deformedConnOneForm φ P γ x a b + starWedge P γ x a b

theorem fedosovCurvature_def (φ : FormalExpMap ι) (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ)) (x : ι → ℝ) (a b : ι) :
    fedosovCurvature φ P γ x a b =
      -weylCurv φ P x a b + deformedConnOneForm φ P γ x a b + starWedge P γ x a b := rfl

theorem fedosovCurvature_skew (φ : FormalExpMap ι) {P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ}
    (hP : ∀ x a b, P x b a = -P x a b)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ)) (x : ι → ℝ) (a b : ι) :
    fedosovCurvature φ P γ x b a = -fedosovCurvature φ P γ x a b := by
  rw [fedosovCurvature_def, fedosovCurvature_def, weylCurv_skew φ hP,
    deformedConnOneForm_skew, starWedge_skew]; abel

omit [DecidableEq ι] in
private lemma contDiff_coeff_mul' {A B : (ι → ℝ) → MvPowerSeries ι ℝ}
    (hA : ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (A x)))
    (hB : ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (B x))) (α : ι →₀ ℕ) :
    ContDiff ℝ ⊤ (fun x ↦ coeff α (A x * B x)) := by
  classical
  simp_rw [coeff_mul]; exact ContDiff.sum fun p _ ↦ (hA p.1).mul (hB p.2)

omit [DecidableEq ι] in
private lemma contDiff_iterPDerivFin' {k : ℕ} (I : Fin k → ι)
    {F : (ι → ℝ) → MvPowerSeries ι ℝ} (hF : ∀ α, ContDiff ℝ ⊤ (fun y ↦ coeff α (F y)))
    (β : ι →₀ ℕ) : ContDiff ℝ ⊤ (fun y ↦ coeff β (iterPDerivFin k I (F y))) := by
  classical
  induction k generalizing β with
  | zero => simp only [iterPDerivFin_zero]; exact hF β
  | succ t ih =>
    simp_rw [iterPDerivFin_succ, coeff_pderiv]
    exact (ih (Fin.tail I) _).mul contDiff_const

omit [DecidableEq ι] in
lemma smooth_coeff_symplecticStar_const (π₀ : ι → ι → ℝ)
    {A B : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)}
    (hA : ∀ m α, ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m (A y))))
    (hB : ∀ m α, ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m (B y))))
    (m : ℕ) (α : ι →₀ ℕ) :
    ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m
      (symplecticStar (fun i j ↦ C (π₀ i j)) (A y) (B y)))) := by
  classical
  simp only [coeff_symplecticStar, map_sum]
  refine ContDiff.sum fun p _ ↦ ContDiff.sum fun q _ ↦ ?_
  simp only [symplecticStarTerm_def, coeff_smul, bivectorContract_def, map_sum, coeff_mul]
  refine ContDiff.mul contDiff_const (ContDiff.sum fun I _ ↦ ContDiff.sum fun J _ ↦
    ContDiff.sum fun r _ ↦ ContDiff.mul
      (ContDiff.sum fun s _ ↦ ContDiff.mul contDiff_const
        (contDiff_iterPDerivFin' I (hA q.1) s.2))
      (contDiff_iterPDerivFin' J (hB q.2) r.2))

lemma smooth_coeff_deformedConn_const (φ : FormalExpMap ι) (π₀ : ι → ι → ℝ)
    {σ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)}
    (hσ : ∀ m α, ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m (σ y))))
    (l : ι) (m : ℕ) (α : ι →₀ ℕ) :
    ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m
      (deformedConn φ (fun _ i j ↦ C (π₀ i j)) σ y l))) := by
  simp only [coeff_deformedConn, map_add, map_sum, coeff_baseDeriv]
  refine (contDiff_iterBaseDeriv [l] (hσ m α)).add (ContDiff.sum fun p _ ↦ ?_)
  simp only [deformedConnTerm_def, coeff_smul, map_sum]
  refine ContDiff.mul contDiff_const (ContDiff.sum fun k _ ↦ ContDiff.sum fun I _ ↦
    ContDiff.sum fun J _ ↦ contDiff_coeff_mul' (contDiff_coeff_mul'
      (fun _ ↦ contDiff_const)
      (contDiff_iterPDerivFin' I (smooth_coeff_grothendieckR φ l k))) (fun β ↦ ?_) α)
  simp only [coeff_pderiv]
  exact (contDiff_iterPDerivFin' J (hσ p.2) _).mul contDiff_const

lemma smooth_coeff_weylCurv_const (φ : FormalExpMap ι) (π₀ : ι → ι → ℝ)
    (a b : ι) (m : ℕ) (α : ι →₀ ℕ) :
    ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m
      (weylCurv φ (fun _ i j ↦ C (π₀ i j)) y a b))) := by
  simp only [coeff_weylCurv, weylCurvTerm_def, coeff_smul, map_sum]
  refine ContDiff.mul contDiff_const (ContDiff.sum fun k _ ↦ ContDiff.sum fun l _ ↦
    ContDiff.sum fun I _ ↦ ContDiff.sum fun J _ ↦ contDiff_coeff_mul'
      (contDiff_coeff_mul' (fun _ ↦ contDiff_const) (fun β ↦ by
        simp only [coeff_pderiv]
        exact (contDiff_iterPDerivFin' I (smooth_coeff_grothendieckR φ a k) _).mul
          contDiff_const))
      (fun β ↦ by
        simp only [coeff_pderiv]
        exact (contDiff_iterPDerivFin' J (smooth_coeff_grothendieckR φ b l) _).mul
          contDiff_const) α)

lemma smooth_coeff_fedosovCurvature_const (φ : FormalExpMap ι) (π₀ : ι → ι → ℝ)
    {γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ)}
    (hγ : ∀ a m α, ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m (γ y a))))
    (a b : ι) (m : ℕ) (α : ι →₀ ℕ) :
    ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m
      (fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γ y a b))) := by
  simp only [fedosovCurvature_def, deformedConnOneForm_def, starWedge_def, map_add, map_sub,
    map_neg]
  exact ((smooth_coeff_weylCurv_const φ π₀ a b m α).neg.add
    ((smooth_coeff_deformedConn_const φ π₀ (hγ b) a m α).sub
      (smooth_coeff_deformedConn_const φ π₀ (hγ a) b m α))).add
    ((smooth_coeff_symplecticStar_const π₀ (hγ a) (hγ b) m α).sub
      (smooth_coeff_symplecticStar_const π₀ (hγ b) (hγ a) m α))

lemma deformedConn_add_const (φ : FormalExpMap ι) (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    {σ τ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)} {x : ι → ℝ} {l : ι}
    (hσ : ∀ m α, DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m (σ y))) x)
    (hτ : ∀ m α, DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m (τ y))) x) :
    deformedConn φ P (fun y ↦ σ y + τ y) x l =
      deformedConn φ P σ x l + deformedConn φ P τ x l := by
  apply PowerSeries.ext; intro n
  simp only [coeff_deformedConn, map_add, deformedConnTerm_add, Finset.sum_add_distrib]
  have hb : baseDeriv l (fun y ↦ PowerSeries.coeff n (σ y) + PowerSeries.coeff n (τ y)) x =
      baseDeriv l (fun y ↦ PowerSeries.coeff n (σ y)) x +
      baseDeriv l (fun y ↦ PowerSeries.coeff n (τ y)) x := by
    ext α; simp only [coeff_baseDeriv, map_add]
    change fderiv ℝ ((fun y ↦ coeff α (PowerSeries.coeff n (σ y))) +
      (fun y ↦ coeff α (PowerSeries.coeff n (τ y)))) x (Pi.single l 1) = _
    rw [fderiv_add (hσ n α) (hτ n α), add_apply]
  rw [hb]; abel

lemma deformedConn_sub_const (φ : FormalExpMap ι) (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    {σ τ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)} {x : ι → ℝ} {l : ι}
    (hσ : ∀ m α, DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m (σ y))) x)
    (hτ : ∀ m α, DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m (τ y))) x) :
    deformedConn φ P (fun y ↦ σ y - τ y) x l =
      deformedConn φ P σ x l - deformedConn φ P τ x l := by
  apply PowerSeries.ext; intro n
  simp only [coeff_deformedConn, map_sub]
  have hb : baseDeriv l (fun y ↦ PowerSeries.coeff n (σ y) - PowerSeries.coeff n (τ y)) x =
      baseDeriv l (fun y ↦ PowerSeries.coeff n (σ y)) x -
      baseDeriv l (fun y ↦ PowerSeries.coeff n (τ y)) x := by
    ext α; simp only [coeff_baseDeriv, map_sub]
    change fderiv ℝ ((fun y ↦ coeff α (PowerSeries.coeff n (σ y))) -
      (fun y ↦ coeff α (PowerSeries.coeff n (τ y)))) x (Pi.single l 1) = _
    rw [fderiv_sub (hσ n α) (hτ n α), sub_apply]
  have ht : ∀ a b : ℕ,
      deformedConnTerm a (grothendieckR φ x) (P x)
        (PowerSeries.coeff b (σ x) - PowerSeries.coeff b (τ x)) l =
      deformedConnTerm a (grothendieckR φ x) (P x) (PowerSeries.coeff b (σ x)) l -
        deformedConnTerm a (grothendieckR φ x) (P x) (PowerSeries.coeff b (τ x)) l := fun a b ↦ by
    apply eq_sub_of_add_eq
    rw [← deformedConnTerm_add, sub_add_cancel]
  simp_rw [ht, Finset.sum_sub_distrib]; rw [hb]; abel

lemma deformedConn_neg_const (φ : FormalExpMap ι) (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    {σ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)} {x : ι → ℝ} {l : ι}
    (hσ : ∀ m α, DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m (σ y))) x) :
    deformedConn φ P (fun y ↦ -σ y) x l = -deformedConn φ P σ x l := by
  have hz : (fun y ↦ -σ y) = fun y ↦ (0 : PowerSeries (MvPowerSeries ι ℝ)) - σ y :=
    funext fun y ↦ (zero_sub _).symm
  rw [hz, deformedConn_sub_const φ P (fun _ _ ↦ differentiableAt_const _) hσ]
  have h0 : deformedConn φ P (fun _ ↦ 0) x l = 0 := by
    apply PowerSeries.ext; intro n; simp only [coeff_deformedConn, map_zero]
    have hb0 : baseDeriv l (fun _ : ι → ℝ ↦ (0 : MvPowerSeries ι ℝ)) x = 0 := by
      ext α; simp [coeff_baseDeriv]
    simp [hb0, deformedConnTerm_def]
  rw [h0, zero_sub]

omit [DecidableEq ι] in
private lemma symplecticStar_sub_right' (P : ι → ι → MvPowerSeries ι ℝ)
    (u v w : PowerSeries (MvPowerSeries ι ℝ)) :
    symplecticStar P u (v - w) = symplecticStar P u v - symplecticStar P u w :=
  eq_sub_of_add_eq (by rw [← symplecticStar_add_right, sub_add_cancel])

omit [DecidableEq ι] in
private lemma symplecticStar_sub_left' (P : ι → ι → MvPowerSeries ι ℝ)
    (u v w : PowerSeries (MvPowerSeries ι ℝ)) :
    symplecticStar P (u - v) w = symplecticStar P u w - symplecticStar P v w :=
  eq_sub_of_add_eq (by rw [← symplecticStar_add_left, sub_add_cancel])

omit [DecidableEq ι] in
private lemma symplecticStar_neg_right' (P : ι → ι → MvPowerSeries ι ℝ)
    (u v : PowerSeries (MvPowerSeries ι ℝ)) :
    symplecticStar P u (-v) = -symplecticStar P u v := by
  rw [show -v = 0 - v from (zero_sub v).symm, symplecticStar_sub_right',
    symplecticStar_zero_right, zero_sub]

omit [DecidableEq ι] in
private lemma symplecticStar_neg_left' (P : ι → ι → MvPowerSeries ι ℝ)
    (u v : PowerSeries (MvPowerSeries ι ℝ)) :
    symplecticStar P (-u) v = -symplecticStar P u v := by
  rw [show -u = 0 - u from (zero_sub u).symm, symplecticStar_sub_left',
    symplecticStar_zero_left, zero_sub]

/-- All-orders Leibniz rule for `modifiedDeformedConn` with respect to `symplecticStar`. -/
theorem modifiedDeformedConn_star_const (φ : FormalExpMap ι) {π₀ ω₀ : ι → ι → ℝ}
    (hπ_skew : ∀ i j, π₀ j i = -π₀ i j) (hω_skew : ∀ i j, ω₀ j i = -ω₀ i j)
    (hinv : ∀ i j, ∑ k : ι, π₀ i k * ω₀ k j = if i = j then 1 else 0)
    (hpres : ∀ x i j, pullbackBivector φ (fun _ ↦ π₀) x i j = C (π₀ i j))
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ))
    {σ τ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)} (x : ι → ℝ) (l : ι)
    (hσ : ∀ m α, DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m (σ y))) x)
    (hτ : ∀ m α, DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m (τ y))) x) :
    modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ
        (fun y ↦ symplecticStar (fun i j ↦ C (π₀ i j)) (σ y) (τ y)) x l =
      symplecticStar (fun i j ↦ C (π₀ i j)) (σ x)
          (modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ τ x l) +
        symplecticStar (fun i j ↦ C (π₀ i j))
          (modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ σ x l) (τ x) := by
  simp only [modifiedDeformedConn_def,
    deformedConn_star_const φ hπ_skew hω_skew hinv hpres x l hσ hτ,
    symplecticStar_add_left, symplecticStar_add_right,
    symplecticStar_sub_left', symplecticStar_sub_right',
    symplecticStar_assoc_const π₀ (γ x l) (σ x) (τ x),
    symplecticStar_assoc_const π₀ (σ x) (γ x l) (τ x),
    symplecticStar_assoc_const π₀ (σ x) (τ x) (γ x l)]
  abel

/-- Curvature commutator of `modifiedDeformedConn`:
`[(\overline{\mathcal{D}}_G)_a, (\overline{\mathcal{D}}_G)_b] \sigma =
[F^{\mathrm{mod}}_{ab}, \sigma]_\star`. -/
theorem modifiedDeformedConn_comm_const (φ : FormalExpMap ι) {π₀ ω₀ : ι → ι → ℝ}
    (hπ_skew : ∀ i j, π₀ j i = -π₀ i j) (hω_skew : ∀ i j, ω₀ j i = -ω₀ i j)
    (hinv : ∀ i j, ∑ k : ι, π₀ i k * ω₀ k j = if i = j then 1 else 0)
    (hpres : ∀ x i j, pullbackBivector φ (fun _ ↦ π₀) x i j = C (π₀ i j))
    {γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ)}
    (hγ : ∀ u m α, ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m (γ y u))))
    {σ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)}
    (hσ : ∀ m α, ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m (σ y))))
    (x : ι → ℝ) (a b : ι) :
    modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ
        (fun y ↦ modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ σ y b) x a -
      modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ
        (fun y ↦ modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ σ y a) x b =
      symplecticStar (fun i j ↦ C (π₀ i j))
          (fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γ x a b) (σ x) -
        symplecticStar (fun i j ↦ C (π₀ i j))
          (σ x) (fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γ x a b) := by
  let P₀ : ι → ι → MvPowerSeries ι ℝ := fun i j ↦ C (π₀ i j)
  have hstep : ∀ u v : ι,
      modifiedDeformedConn φ (fun _ ↦ P₀) γ
        (fun y ↦ modifiedDeformedConn φ (fun _ ↦ P₀) γ σ y v) x u =
      deformedConn φ (fun _ ↦ P₀) (fun y ↦ deformedConn φ (fun _ ↦ P₀) σ y v) x u +
        (symplecticStar P₀ (deformedConn φ (fun _ ↦ P₀) (fun y ↦ γ y v) x u) (σ x) -
          symplecticStar P₀ (σ x) (deformedConn φ (fun _ ↦ P₀) (fun y ↦ γ y v) x u)) +
        (symplecticStar P₀ (γ x v) (deformedConn φ (fun _ ↦ P₀) σ x u) -
          symplecticStar P₀ (deformedConn φ (fun _ ↦ P₀) σ x u) (γ x v)) +
        (symplecticStar P₀ (γ x u) (deformedConn φ (fun _ ↦ P₀) σ x v) -
          symplecticStar P₀ (deformedConn φ (fun _ ↦ P₀) σ x v) (γ x u)) +
        ((symplecticStar P₀ (γ x u) (symplecticStar P₀ (γ x v) (σ x)) -
          symplecticStar P₀ (γ x u) (symplecticStar P₀ (σ x) (γ x v))) -
         (symplecticStar P₀ (symplecticStar P₀ (γ x v) (σ x)) (γ x u) -
          symplecticStar P₀ (symplecticStar P₀ (σ x) (γ x v)) (γ x u))) := by
    intro u v
    have hdD : ∀ m α, DifferentiableAt ℝ
        (fun y ↦ coeff α (PowerSeries.coeff m (deformedConn φ (fun _ ↦ P₀) σ y v))) x :=
      fun m α ↦ (smooth_coeff_deformedConn_const φ π₀ hσ v m α).differentiable (by simp) x
    have hds1 : ∀ m α, DifferentiableAt ℝ
        (fun y ↦ coeff α (PowerSeries.coeff m (symplecticStar P₀ (γ y v) (σ y)))) x :=
      fun m α ↦ (smooth_coeff_symplecticStar_const π₀ (hγ v) hσ m α).differentiable (by simp) x
    have hds2 : ∀ m α, DifferentiableAt ℝ
        (fun y ↦ coeff α (PowerSeries.coeff m (symplecticStar P₀ (σ y) (γ y v)))) x :=
      fun m α ↦ (smooth_coeff_symplecticStar_const π₀ hσ (hγ v) m α).differentiable (by simp) x
    have hdbr : ∀ m α, DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m
        (symplecticStar P₀ (γ y v) (σ y) - symplecticStar P₀ (σ y) (γ y v)))) x :=
      fun m α ↦ by
        rw [show (fun y ↦ coeff α (PowerSeries.coeff m (symplecticStar P₀ (γ y v) (σ y) -
            symplecticStar P₀ (σ y) (γ y v)))) =
          (fun y ↦ coeff α (PowerSeries.coeff m (symplecticStar P₀ (γ y v) (σ y)))) -
          (fun y ↦ coeff α (PowerSeries.coeff m (symplecticStar P₀ (σ y) (γ y v)))) by
          ext y; simp]
        exact (hds1 m α).sub (hds2 m α)
    simp only [modifiedDeformedConn_def]
    rw [deformedConn_add_const φ _ hdD hdbr,
      deformedConn_sub_const φ _ hds1 hds2,
      deformedConn_star_const φ hπ_skew hω_skew hinv hpres x u
        (fun m α ↦ (hγ v m α).differentiable (by simp) x)
        (fun m α ↦ (hσ m α).differentiable (by simp) x),
      deformedConn_star_const φ hπ_skew hω_skew hinv hpres x u
        (fun m α ↦ (hσ m α).differentiable (by simp) x)
        (fun m α ↦ (hγ v m α).differentiable (by simp) x),
      symplecticStar_add_right, symplecticStar_add_left,
      symplecticStar_sub_right', symplecticStar_sub_left']
    dsimp only [P₀]; abel
  rw [hstep a b, hstep b a]
  have hc := deformedConn_comm_const φ hπ_skew hω_skew hinv hpres hσ x a b
  dsimp only [P₀] at *
  simp only [fedosovCurvature_def, deformedConnOneForm_def, starWedge_def,
    symplecticStar_add_left, symplecticStar_add_right,
    symplecticStar_sub_left', symplecticStar_sub_right',
    symplecticStar_neg_left', symplecticStar_neg_right']
  simp only [symplecticStar_assoc_const π₀ (γ x a) (γ x b) (σ x),
    symplecticStar_assoc_const π₀ (γ x b) (γ x a) (σ x),
    symplecticStar_assoc_const π₀ (σ x) (γ x a) (γ x b),
    symplecticStar_assoc_const π₀ (σ x) (γ x b) (γ x a),
    symplecticStar_assoc_const π₀ (γ x a) (σ x) (γ x b),
    symplecticStar_assoc_const π₀ (γ x b) (σ x) (γ x a)]
  linear_combination hc

/-- Flatness of `modifiedDeformedConn` whenever `fedosovCurvature` vanishes identically. -/
theorem modifiedDeformedConn_flat_of_curvature_eq_zero (φ : FormalExpMap ι) {π₀ ω₀ : ι → ι → ℝ}
    (hπ_skew : ∀ i j, π₀ j i = -π₀ i j) (hω_skew : ∀ i j, ω₀ j i = -ω₀ i j)
    (hinv : ∀ i j, ∑ k : ι, π₀ i k * ω₀ k j = if i = j then 1 else 0)
    (hpres : ∀ x i j, pullbackBivector φ (fun _ ↦ π₀) x i j = C (π₀ i j))
    {γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ)}
    (hγ : ∀ u m α, ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m (γ y u))))
    (hcurv : ∀ x a b, fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γ x a b = 0)
    {σ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)}
    (hσ : ∀ m α, ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m (σ y))))
    (x : ι → ℝ) (a b : ι) :
    modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ
        (fun y ↦ modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ σ y b) x a =
      modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ
        (fun y ↦ modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ σ y a) x b := by
  apply sub_eq_zero.mp
  rw [modifiedDeformedConn_comm_const φ hπ_skew hω_skew hinv hpres hγ hσ x a b, hcurv x a b,
    symplecticStar_zero_left, symplecticStar_zero_right, sub_self]

/-- Modified all-orders Bianchi identity:
`\sum_{\mathrm{cyc}} \overline{\mathcal{D}}_a (F^{\mathrm{mod}}_{bc}) = 0`. -/
theorem modifiedDeformedConn_fedosovCurvature_cyclic_const (φ : FormalExpMap ι) {π₀ ω₀ : ι → ι → ℝ}
    (hπ_skew : ∀ i j, π₀ j i = -π₀ i j) (hω_skew : ∀ i j, ω₀ j i = -ω₀ i j)
    (hinv : ∀ i j, ∑ k : ι, π₀ i k * ω₀ k j = if i = j then 1 else 0)
    (hpres : ∀ x i j, pullbackBivector φ (fun _ ↦ π₀) x i j = C (π₀ i j))
    {γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ)}
    (hγ : ∀ u m α, ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m (γ y u))))
    (x : ι → ℝ) (a b c : ι) :
    modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ
        (fun y ↦ fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γ y b c) x a +
      modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ
        (fun y ↦ fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γ y c a) x b +
      modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ
        (fun y ↦ fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γ y a b) x c = 0 := by
  let P₀ : ι → ι → MvPowerSeries ι ℝ := fun i j ↦ C (π₀ i j)
  let br : PowerSeries (MvPowerSeries ι ℝ) → PowerSeries (MvPowerSeries ι ℝ) →
      PowerSeries (MvPowerSeries ι ℝ) := fun u v ↦ symplecticStar P₀ u v - symplecticStar P₀ v u
  have hsub_R := symplecticStar_sub_right' P₀
  have hsub_L := symplecticStar_sub_left' P₀
  have hw_smooth : ∀ u v m α, ContDiff ℝ ⊤
      (fun y ↦ coeff α (PowerSeries.coeff m (weylCurv φ (fun _ ↦ P₀) y u v))) :=
    fun u v m α ↦ smooth_coeff_weylCurv_const φ π₀ u v m α
  have hd_smooth : ∀ u v m α, ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m
      (deformedConnOneForm φ (fun _ ↦ P₀) γ y u v))) := fun u v m α ↦ by
    simp only [deformedConnOneForm_def, map_sub]
    exact (smooth_coeff_deformedConn_const φ π₀ (hγ v) u m α).sub
      (smooth_coeff_deformedConn_const φ π₀ (hγ u) v m α)
  have hs_smooth : ∀ u v m α, ContDiff ℝ ⊤
      (fun y ↦ coeff α (PowerSeries.coeff m (starWedge (fun _ ↦ P₀) γ y u v))) :=
    fun u v m α ↦ by
      simp only [starWedge_def, map_sub]
      exact (smooth_coeff_symplecticStar_const π₀ (hγ u) (hγ v) m α).sub
        (smooth_coeff_symplecticStar_const π₀ (hγ v) (hγ u) m α)
  have hD_split : ∀ p u v : ι,
      deformedConn φ (fun _ ↦ P₀) (fun y ↦ fedosovCurvature φ (fun _ ↦ P₀) γ y u v) x p =
      -deformedConn φ (fun _ ↦ P₀) (fun y ↦ weylCurv φ (fun _ ↦ P₀) y u v) x p +
        (deformedConn φ (fun _ ↦ P₀) (fun y ↦ deformedConn φ (fun _ ↦ P₀) (fun z ↦ γ z v) y u) x p -
         deformedConn φ (fun _ ↦ P₀)
           (fun y ↦ deformedConn φ (fun _ ↦ P₀) (fun z ↦ γ z u) y v) x p) +
        (br (deformedConn φ (fun _ ↦ P₀) (fun y ↦ γ y u) x p) (γ x v) +
         br (γ x u) (deformedConn φ (fun _ ↦ P₀) (fun y ↦ γ y v) x p)) := fun p u v ↦ by
    have hwd : ∀ m α, DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m
        (-weylCurv φ (fun _ ↦ P₀) y u v))) x := fun m α ↦ by
      simpa only [map_neg] using ((hw_smooth u v m α).differentiable (by simp) x).fun_neg
    have hdd : ∀ m α, DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m
        (deformedConnOneForm φ (fun _ ↦ P₀) γ y u v))) x :=
      fun m α ↦ (hd_smooth u v m α).differentiable (by simp) x
    have hsd : ∀ m α, DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m
        (starWedge (fun _ ↦ P₀) γ y u v))) x :=
      fun m α ↦ (hs_smooth u v m α).differentiable (by simp) x
    have hwd_add : ∀ m α, DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m
        (-weylCurv φ (fun _ ↦ P₀) y u v +
          deformedConnOneForm φ (fun _ ↦ P₀) γ y u v))) x := fun m α ↦ by
      rw [show (fun y ↦ coeff α (PowerSeries.coeff m (-weylCurv φ (fun _ ↦ P₀) y u v +
          deformedConnOneForm φ (fun _ ↦ P₀) γ y u v))) =
        (fun y ↦ coeff α (PowerSeries.coeff m (-weylCurv φ (fun _ ↦ P₀) y u v))) +
        (fun y ↦ coeff α (PowerSeries.coeff m (deformedConnOneForm φ (fun _ ↦ P₀) γ y u v))) by
        ext y; simp]
      exact (hwd m α).add (hdd m α)
    simp only [fedosovCurvature_def]
    rw [deformedConn_add_const φ _ hwd_add hsd,
      deformedConn_add_const φ _ hwd hdd,
      deformedConn_neg_const φ _ (fun m α ↦ (hw_smooth u v m α).differentiable (by simp) x),
      show (fun y ↦ deformedConnOneForm φ (fun _ ↦ P₀) γ y u v) =
        fun y ↦ deformedConn φ (fun _ ↦ P₀) (fun z ↦ γ z v) y u -
          deformedConn φ (fun _ ↦ P₀) (fun z ↦ γ z u) y v from rfl,
      deformedConn_sub_const φ _
        (fun m α ↦ (smooth_coeff_deformedConn_const φ π₀ (hγ v) u m α).differentiable (by simp) x)
        (fun m α ↦ (smooth_coeff_deformedConn_const φ π₀ (hγ u) v m α).differentiable (by simp) x),
      show (fun y ↦ starWedge (fun _ ↦ P₀) γ y u v) =
        fun y ↦ symplecticStar P₀ (γ y u) (γ y v) - symplecticStar P₀ (γ y v) (γ y u) from rfl,
      deformedConn_sub_const φ _
        (fun m α ↦ (smooth_coeff_symplecticStar_const π₀
          (hγ u) (hγ v) m α).differentiable (by simp) x)
        (fun m α ↦ (smooth_coeff_symplecticStar_const π₀
          (hγ v) (hγ u) m α).differentiable (by simp) x),
      deformedConn_star_const φ hπ_skew hω_skew hinv hpres x p
        (fun m α ↦ (hγ u m α).differentiable (by simp) x)
        (fun m α ↦ (hγ v m α).differentiable (by simp) x),
      deformedConn_star_const φ hπ_skew hω_skew hinv hpres x p
        (fun m α ↦ (hγ v m α).differentiable (by simp) x)
        (fun m α ↦ (hγ u m α).differentiable (by simp) x)]
    dsimp only [br, P₀]; abel
  have hbr_skew : ∀ u v, br v u = -br u v := fun u v ↦ by dsimp only [br]; abel
  have hbr_curv : ∀ p u v, br (γ x p) (fedosovCurvature φ (fun _ ↦ P₀) γ x u v) =
      -br (γ x p) (weylCurv φ (fun _ ↦ P₀) x u v) +
      br (γ x p) (deformedConn φ (fun _ ↦ P₀) (fun y ↦ γ y v) x u -
        deformedConn φ (fun _ ↦ P₀) (fun y ↦ γ y u) x v) +
      br (γ x p) (br (γ x u) (γ x v)) := fun p u v ↦ by
    dsimp only [br, fedosovCurvature_def, deformedConnOneForm_def, starWedge_def]
    simp only [symplecticStar_add_left, symplecticStar_add_right, hsub_L, hsub_R,
      symplecticStar_neg_right', symplecticStar_neg_left']
    abel
  have hB1 := deformedConn_weylCurv_cyclic_const φ hπ_skew hω_skew hinv hpres x a b c
  have hC1 := deformedConn_comm_const φ hπ_skew hω_skew hinv hpres (hγ c) x a b
  have hC2 := deformedConn_comm_const φ hπ_skew hω_skew hinv hpres (hγ a) x b c
  have hC3 := deformedConn_comm_const φ hπ_skew hω_skew hinv hpres (hγ b) x c a
  have hjacobi : br (γ x a) (br (γ x b) (γ x c)) + br (γ x b) (br (γ x c) (γ x a)) +
      br (γ x c) (br (γ x a) (γ x b)) = 0 := by
    dsimp only [br, P₀]
    simp only [symplecticStar_sub_right', symplecticStar_sub_left',
      symplecticStar_assoc_const π₀ (γ x a) (γ x b) (γ x c),
      symplecticStar_assoc_const π₀ (γ x a) (γ x c) (γ x b),
      symplecticStar_assoc_const π₀ (γ x b) (γ x c) (γ x a),
      symplecticStar_assoc_const π₀ (γ x b) (γ x a) (γ x c),
      symplecticStar_assoc_const π₀ (γ x c) (γ x a) (γ x b),
      symplecticStar_assoc_const π₀ (γ x c) (γ x b) (γ x a)]
    abel
  have hbr_d_split : ∀ p u v,
      br (γ x p) (deformedConn φ (fun _ ↦ P₀) (fun y ↦ γ y v) x u -
        deformedConn φ (fun _ ↦ P₀) (fun y ↦ γ y u) x v) =
      br (γ x p) (deformedConn φ (fun _ ↦ P₀) (fun y ↦ γ y v) x u) -
        br (γ x p) (deformedConn φ (fun _ ↦ P₀) (fun y ↦ γ y u) x v) := fun p u v ↦ by
    dsimp only [br]; rw [hsub_R, hsub_L]; abel
  simp only [modifiedDeformedConn_def]
  change (deformedConn φ (fun _ ↦ P₀) (fun y ↦ fedosovCurvature φ (fun _ ↦ P₀) γ y b c) x a +
      br (γ x a) (fedosovCurvature φ (fun _ ↦ P₀) γ x b c)) +
    (deformedConn φ (fun _ ↦ P₀) (fun y ↦ fedosovCurvature φ (fun _ ↦ P₀) γ y c a) x b +
      br (γ x b) (fedosovCurvature φ (fun _ ↦ P₀) γ x c a)) +
    (deformedConn φ (fun _ ↦ P₀) (fun y ↦ fedosovCurvature φ (fun _ ↦ P₀) γ y a b) x c +
      br (γ x c) (fedosovCurvature φ (fun _ ↦ P₀) γ x a b)) = 0
  rw [hD_split a b c, hD_split b c a, hD_split c a b,
    hbr_curv a b c, hbr_curv b c a, hbr_curv c a b,
    hbr_d_split a b c, hbr_d_split b c a, hbr_d_split c a b,
    hbr_skew (γ x c) (deformedConn φ (fun _ ↦ P₀) (fun y ↦ γ y b) x a),
    hbr_skew (γ x a) (deformedConn φ (fun _ ↦ P₀) (fun y ↦ γ y c) x b),
    hbr_skew (γ x b) (deformedConn φ (fun _ ↦ P₀) (fun y ↦ γ y a) x c)]
  have hC1' : deformedConn φ (fun _ ↦ P₀)
      (fun y ↦ deformedConn φ (fun _ ↦ P₀) (fun z ↦ γ z c) y b) x a -
      deformedConn φ (fun _ ↦ P₀)
        (fun y ↦ deformedConn φ (fun _ ↦ P₀) (fun z ↦ γ z c) y a) x b =
      br (γ x c) (weylCurv φ (fun _ ↦ P₀) x a b) := by
    dsimp only [br, P₀]; rw [hC1]; abel
  have hC2' : deformedConn φ (fun _ ↦ P₀)
      (fun y ↦ deformedConn φ (fun _ ↦ P₀) (fun z ↦ γ z a) y c) x b -
      deformedConn φ (fun _ ↦ P₀)
        (fun y ↦ deformedConn φ (fun _ ↦ P₀) (fun z ↦ γ z a) y b) x c =
      br (γ x a) (weylCurv φ (fun _ ↦ P₀) x b c) := by
    dsimp only [br, P₀]; rw [hC2]; abel
  have hC3' : deformedConn φ (fun _ ↦ P₀)
      (fun y ↦ deformedConn φ (fun _ ↦ P₀) (fun z ↦ γ z b) y a) x c -
      deformedConn φ (fun _ ↦ P₀)
        (fun y ↦ deformedConn φ (fun _ ↦ P₀) (fun z ↦ γ z b) y c) x a =
      br (γ x b) (weylCurv φ (fun _ ↦ P₀) x c a) := by
    dsimp only [br, P₀]; rw [hC3]; abel
  dsimp only [br, P₀] at *
  linear_combination -hB1 + hC1' + hC2' + hC3' + hjacobi

end ModifiedConnection

end Papers.arxiv_1912_08742

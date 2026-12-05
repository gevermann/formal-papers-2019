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

public import Papers.arxiv_1912_08742.SymplecticConnection

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Curvature Commutator Identity and All-Orders Quantum Bianchi Identity

Formalization of the all-orders curvature commutator identity
`[(\mathcal{D}_G)_a, (\mathcal{D}_G)_b] \sigma = -[F^{\mathrm{raw}}_{ab}, \sigma]_\star` and
quantum Bianchi identity `\mathcal{D}_G F^{\mathrm{raw}} = 0` (together with its order-`ħ^1`,
order-`ħ^3`, and general odd-order specializations `D_G F_1 = 0` and `D_G F_3 + D_2 F_1 = 0`)
from Moshayedi and Musio (`arXiv:1912.08742v2`, Sections 3.3–3.4).

## Main declarations

- `deformedConn_comm_const`: all-orders curvature commutator
  `[(\mathcal{D}_G)_a, (\mathcal{D}_G)_b] \sigma = -[F^{\mathrm{raw}}_{ab}, \sigma]_\star`.
- `deformedConn_weylCurv_cyclic_const`: all-orders quantum Bianchi identity
  `\mathcal{D}_G F^{\mathrm{raw}} = 0`.
- `grothendieckConn_weylCurv_one_cyclic_const`: order-`ħ^1` Bianchi identity `D_G F_1 = 0`
  (Section 3.4, prose after Eq. `(101)`, line `1631`).
- `weylCurv_three_bianchi_const`: order-`ħ^3` Bianchi identity `D_G F_3 + D_2 F_1 = 0`.

## Source correspondence

Corresponds to `Kontsevich_weights.tex` (`arXiv:1912.08742v2`), Sections 3.3–3.4
(Eqs. `(93)`–`(95)` and `(101)`, lines `1587–1632`).

## Formalization notes

Together with `deformedConn_comm_const`, this module demonstrates why the curvature-cancellation
equation for `\overline{\mathcal{D}}_G = \mathcal{D}_G + [\gamma, \cdot]_\star` requires the
sign `-F^{\mathrm{raw}} + \mathcal{D}_G \gamma + \gamma \star \gamma = 0` rather than Eq. `(95)`
as printed; see `FedosovGlobalization.lean` and `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_1912_08742

open MvPowerSeries

section Bianchi
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma contDiff_iterPDerivFin {k : ℕ} (I : Fin k → ι)
    {F : (ι → ℝ) → MvPowerSeries ι ℝ} (hF : ∀ α, ContDiff ℝ ⊤ (fun y ↦ coeff α (F y)))
    (β : ι →₀ ℕ) : ContDiff ℝ ⊤ (fun y ↦ coeff β (iterPDerivFin k I (F y))) := by
  classical
  induction k generalizing β with
  | zero => simp only [iterPDerivFin_zero]; exact hF β
  | succ t ih =>
    simp_rw [iterPDerivFin_succ, coeff_pderiv]
    exact (ih (Fin.tail I) _).mul contDiff_const

omit [DecidableEq ι] in
private lemma contDiff_symplecticStar_const (π₀ : ι → ι → ℝ)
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
        (contDiff_iterPDerivFin I (hA q.1) s.2))
      (contDiff_iterPDerivFin J (hB q.2) r.2))

omit [Fintype ι] in
private lemma baseDerivPS_X_mul (l : ι) (f : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ))
    (x : ι → ℝ) : baseDerivPS l (fun y ↦ PowerSeries.X * f y) x =
      PowerSeries.X * baseDerivPS l f x := by
  have hX : ∀ (g : PowerSeries (MvPowerSeries ι ℝ)) (n : ℕ),
      PowerSeries.coeff n (PowerSeries.X * g) =
        if n = 0 then 0 else PowerSeries.coeff (n - 1) g := fun g n ↦ by
    cases n with
    | zero => simp [PowerSeries.coeff_mul, PowerSeries.coeff_X]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [PowerSeries.coeff_mul, Finset.sum_eq_single (1, m)]
      · simp
      · rintro ⟨a, b⟩ hab hne
        have ha : a ≠ 1 := fun ha1 ↦ hne (by
          subst ha1; simp only [Finset.mem_antidiagonal] at hab; exact Prod.ext rfl (by omega))
        simp [PowerSeries.coeff_X, ha]
      · simp [Finset.mem_antidiagonal, add_comm]
  apply PowerSeries.ext; intro n; cases n with
  | zero =>
    rw [hX, ite_eq_left rfl, coeff_baseDerivPS]
    rw [show (fun y ↦ PowerSeries.coeff 0 (PowerSeries.X * f y)) = 0 from
      funext fun y ↦ by simp [hX]]
    ext α; simp
  | succ m =>
    rw [hX, ite_eq_right (Nat.succ_ne_zero m), Nat.succ_sub_one, coeff_baseDerivPS,
      coeff_baseDerivPS]
    rw [show (fun y ↦ PowerSeries.coeff (m + 1) (PowerSeries.X * f y)) =
        fun y ↦ PowerSeries.coeff m (f y) from
      funext fun y ↦ by rw [hX, ite_eq_right (Nat.succ_ne_zero m), Nat.succ_sub_one]]

omit [Fintype ι] in
private lemma baseDerivPS_add [Finite ι] (l : ι) (A B : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ))
    (x : ι → ℝ)
    (hA : ∀ m α, DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m (A y))) x)
    (hB : ∀ m α, DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m (B y))) x) :
    baseDerivPS l (fun y ↦ A y + B y) x = baseDerivPS l A x + baseDerivPS l B x := by
  let _ : Fintype ι := Fintype.ofFinite ι
  apply PowerSeries.ext; intro m; apply MvPowerSeries.ext; intro α
  simp only [coeff_baseDerivPS, map_add, coeff_baseDeriv]
  change fderiv ℝ ((fun y ↦ coeff α (PowerSeries.coeff m (A y))) +
      (fun y ↦ coeff α (PowerSeries.coeff m (B y)))) x (Pi.single l 1) = _
  rw [fderiv_add (hA m α) (hB m α), add_apply]

omit [Fintype ι] in
private lemma baseDerivPS_sub [Finite ι] (l : ι) (A B : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ))
    (x : ι → ℝ)
    (hA : ∀ m α, DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m (A y))) x)
    (hB : ∀ m α, DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m (B y))) x) :
    baseDerivPS l (fun y ↦ A y - B y) x = baseDerivPS l A x - baseDerivPS l B x := by
  let _ : Fintype ι := Fintype.ofFinite ι
  apply PowerSeries.ext; intro m; apply MvPowerSeries.ext; intro α
  simp only [coeff_baseDerivPS, map_sub, coeff_baseDeriv]
  change fderiv ℝ ((fun y ↦ coeff α (PowerSeries.coeff m (A y))) -
      (fun y ↦ coeff α (PowerSeries.coeff m (B y)))) x (Pi.single l 1) = _
  rw [fderiv_sub (hA m α) (hB m α), sub_apply]

omit [Fintype ι] in
private lemma baseDerivPS_const (l : ι) (C₀ : PowerSeries (MvPowerSeries ι ℝ)) (x : ι → ℝ) :
    baseDerivPS l (fun _ ↦ C₀) x = 0 := by
  apply PowerSeries.ext; intro m; apply MvPowerSeries.ext; intro α; simp

private lemma baseDerivPS_comm (a b : ι) {A : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)}
    {x : ι → ℝ} (hA : ∀ m α, ContDiffAt ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m (A y))) x) :
    baseDerivPS a (baseDerivPS b A) x = baseDerivPS b (baseDerivPS a A) x := by
  apply PowerSeries.ext; intro m; simp only [coeff_baseDerivPS]
  apply MvPowerSeries.ext; intro α
  exact iterBaseDeriv_perm_at (List.Perm.swap b a []) (hA m α)

omit [DecidableEq ι] in
private lemma symplecticStar_X_C_comm (P₀ : ι → ι → MvPowerSeries ι ℝ) (c : ℝ)
    (f : PowerSeries (MvPowerSeries ι ℝ)) :
    symplecticStar P₀ (PowerSeries.C (C c : MvPowerSeries ι ℝ) * PowerSeries.X) f =
      symplecticStar P₀ f (PowerSeries.C (C c : MvPowerSeries ι ℝ) * PowerSeries.X) := by
  classical
  have hcomm : PowerSeries.C (C c : MvPowerSeries ι ℝ) * PowerSeries.X =
      PowerSeries.X * PowerSeries.C (C c : MvPowerSeries ι ℝ) := PowerSeries.X_mul.symm
  have hL : symplecticStar P₀ (PowerSeries.X * PowerSeries.C (C c : MvPowerSeries ι ℝ)) f =
      PowerSeries.X * ((C c : MvPowerSeries ι ℝ) • f) := by
    rw [symplecticStar_X_mul_left]; congr 1; apply PowerSeries.ext; intro m
    rw [coeff_symplecticStar]
    refine (Finset.sum_eq_single (0, m) ?_ ?_).trans ?_
    · rintro ⟨p1, p2⟩ hp hne
      have hp1 : p1 ≠ 0 := fun h0 ↦ hne (by
        subst h0; simp only [Finset.mem_antidiagonal] at hp; exact Prod.ext rfl (by omega))
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases hq1 : q.1 = 0
      · rw [hq1, PowerSeries.coeff_zero_C, symplecticStarTerm_def, bivectorContract_C_left hp1,
          smul_zero]
      · simp [PowerSeries.coeff_C_of_ne_zero hq1, symplecticStarTerm_def, bivectorContract_def]
    · simp
    · rw [Finset.sum_eq_single (0, m)]
      · simp only [symplecticStarTerm_zero, PowerSeries.coeff_zero_C, Algebra.smul_def]
        apply MvPowerSeries.ext; intro α; simp [coeff_C_mul]
      · rintro ⟨q1, q2⟩ hq hne
        have hq1 : q1 ≠ 0 := fun h0 ↦ hne (by
          subst h0; simp only [Finset.mem_antidiagonal] at hq; exact Prod.ext rfl (by omega))
        simp [PowerSeries.coeff_C_of_ne_zero hq1, symplecticStarTerm_def]
      · simp
  have hR : symplecticStar P₀ f (PowerSeries.X * PowerSeries.C (C c : MvPowerSeries ι ℝ)) =
      PowerSeries.X * ((C c : MvPowerSeries ι ℝ) • f) := by
    rw [symplecticStar_X_mul_right]; congr 1; apply PowerSeries.ext; intro m
    rw [coeff_symplecticStar]
    refine (Finset.sum_eq_single (0, m) ?_ ?_).trans ?_
    · rintro ⟨p1, p2⟩ hp hne
      have hp1 : p1 ≠ 0 := fun h0 ↦ hne (by
        subst h0; simp only [Finset.mem_antidiagonal] at hp; exact Prod.ext rfl (by omega))
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases hq2 : q.2 = 0
      · rw [hq2, PowerSeries.coeff_zero_C, symplecticStarTerm_def, bivectorContract_C_right hp1,
          smul_zero]
      · simp [PowerSeries.coeff_C_of_ne_zero hq2, symplecticStarTerm_def, bivectorContract_def]
    · simp
    · rw [Finset.sum_eq_single (m, 0)]
      · simp only [symplecticStarTerm_zero, PowerSeries.coeff_zero_C, Algebra.smul_def]
        apply MvPowerSeries.ext; intro α; simp [coeff_C_mul, mul_comm]
      · rintro ⟨q1, q2⟩ hq hne
        have hq2 : q2 ≠ 0 := fun h0 ↦ hne (by
          subst h0; simp only [Finset.mem_antidiagonal] at hq; exact Prod.ext (by omega) rfl)
        simp [PowerSeries.coeff_C_of_ne_zero hq2, symplecticStarTerm_def]
      · simp
  rw [← hcomm] at hL hR; rw [hL, hR]

/-- All-orders curvature commutator identity for `deformedConn` when `φ` preserves a constant
symplectic bivector `(π₀, ω₀)`:
`[(\mathcal{D}_G)_a, (\mathcal{D}_G)_b] \sigma = -[F^{\mathrm{raw}}_{ab}, \sigma]_\star`. -/
theorem deformedConn_comm_const (φ : FormalExpMap ι) {π₀ ω₀ : ι → ι → ℝ}
    (hπ_skew : ∀ i j, π₀ j i = -π₀ i j) (hω_skew : ∀ i j, ω₀ j i = -ω₀ i j)
    (hinv : ∀ i j, ∑ k : ι, π₀ i k * ω₀ k j = if i = j then 1 else 0)
    (hpres : ∀ x i j, pullbackBivector φ (fun _ ↦ π₀) x i j = C (π₀ i j))
    {σ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)}
    (hσ : ∀ m α, ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m (σ y))))
    (x : ι → ℝ) (a b : ι) :
    deformedConn φ (fun _ i j ↦ C (π₀ i j))
        (fun y ↦ deformedConn φ (fun _ i j ↦ C (π₀ i j)) σ y b) x a -
      deformedConn φ (fun _ i j ↦ C (π₀ i j))
        (fun y ↦ deformedConn φ (fun _ i j ↦ C (π₀ i j)) σ y a) x b =
      -(symplecticStar (fun i j ↦ C (π₀ i j))
          (weylCurv φ (fun _ i j ↦ C (π₀ i j)) x a b) (σ x) -
        symplecticStar (fun i j ↦ C (π₀ i j))
          (σ x) (weylCurv φ (fun _ i j ↦ C (π₀ i j)) x a b)) := by
  let P₀ : ι → ι → MvPowerSeries ι ℝ := fun i j ↦ C (π₀ i j)
  let H : ι → (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ) :=
    fun u y ↦ PowerSeries.C (2 • symplecticHamiltonian φ ω₀ y u)
  have hH_smooth : ∀ u m α, ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m (H u y))) := by
    intro u m α; cases m with
    | zero =>
      simp only [H, PowerSeries.coeff_zero_C, two_smul, map_add]
      rw [show (fun y ↦ coeff α (symplecticHamiltonian φ ω₀ y u) +
            coeff α (symplecticHamiltonian φ ω₀ y u)) =
          fun y ↦ 2 * coeff α (symplecticHamiltonian φ ω₀ y u) by ext y; ring]
      exact contDiff_const.mul (smooth_coeff_symplecticHamiltonian φ ω₀ u α)
    | succ k =>
      simp only [H, PowerSeries.coeff_C_of_ne_zero (Nat.succ_ne_zero k), map_zero]
      exact contDiff_const
  have hsub_R : ∀ u v w : PowerSeries (MvPowerSeries ι ℝ),
      symplecticStar P₀ u (v - w) = symplecticStar P₀ u v - symplecticStar P₀ u w := by
    intro u v w; apply eq_sub_of_add_eq; rw [← symplecticStar_add_right, sub_add_cancel]
  have hsub_L : ∀ u v w : PowerSeries (MvPowerSeries ι ℝ),
      symplecticStar P₀ (u - v) w = symplecticStar P₀ u w - symplecticStar P₀ v w := by
    intro u v w; apply eq_sub_of_add_eq; rw [← symplecticStar_add_left, sub_add_cancel]
  have hD_step : ∀ u v : ι, PowerSeries.X ^ 2 *
      deformedConn φ (fun _ ↦ P₀) (fun y ↦ deformedConn φ (fun _ ↦ P₀) σ y v) x u =
      PowerSeries.X ^ 2 * baseDerivPS u (baseDerivPS v σ) x +
      PowerSeries.X * (symplecticStar P₀ (baseDerivPS u (H v) x) (σ x) -
        symplecticStar P₀ (σ x) (baseDerivPS u (H v) x)) +
      PowerSeries.X * (symplecticStar P₀ (H v x) (baseDerivPS u σ x) -
        symplecticStar P₀ (baseDerivPS u σ x) (H v x)) +
      PowerSeries.X * (symplecticStar P₀ (H u x) (baseDerivPS v σ x) -
        symplecticStar P₀ (baseDerivPS v σ x) (H u x)) +
      ((symplecticStar P₀ (H u x) (symplecticStar P₀ (H v x) (σ x)) -
        symplecticStar P₀ (H u x) (symplecticStar P₀ (σ x) (H v x))) -
       (symplecticStar P₀ (symplecticStar P₀ (H v x) (σ x)) (H u x) -
        symplecticStar P₀ (symplecticStar P₀ (σ x) (H v x)) (H u x))) := by
    intro u v
    rw [sq, mul_assoc, X_mul_deformedConn_eq_const φ hπ_skew hω_skew hinv hpres]
    have hbd_X_mul : ∀ (A : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)),
        (∀ m α, ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m (A y)))) →
        ∀ m α, DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m
          (PowerSeries.X * A y))) x := fun A hA m α ↦ by
      cases m with
      | zero =>
        simp only [PowerSeries.coeff_mul, PowerSeries.coeff_X, Finset.Nat.antidiagonal_zero,
          Finset.sum_singleton, zero_ne_one, ↓reduceIte, zero_mul, map_zero]
        exact differentiableAt_const 0
      | succ k =>
        have hc : ∀ y, PowerSeries.coeff (k + 1) (PowerSeries.X * A y) =
            PowerSeries.coeff k (A y) := fun y ↦ by
          rw [PowerSeries.coeff_mul, Finset.sum_eq_single (1, k)]
          · simp
          · rintro ⟨c, d⟩ hcd hne
            have hc1 : c ≠ 1 := fun h1 ↦ hne (by
              subst h1; simp only [Finset.mem_antidiagonal] at hcd; exact Prod.ext rfl (by omega))
            simp [PowerSeries.coeff_X, hc1]
          · simp [Finset.mem_antidiagonal, add_comm]
        simp_rw [hc]; exact (hA k α).differentiable (by simp) x
    have hss1 : ∀ m α, DifferentiableAt ℝ
        (fun y ↦ coeff α (PowerSeries.coeff m (symplecticStar P₀ (H v y) (σ y)))) x :=
      fun m α ↦ (contDiff_symplecticStar_const π₀ (hH_smooth v) hσ m α).differentiable (by simp) x
    have hss2 : ∀ m α, DifferentiableAt ℝ
        (fun y ↦ coeff α (PowerSeries.coeff m (symplecticStar P₀ (σ y) (H v y)))) x :=
      fun m α ↦ (contDiff_symplecticStar_const π₀ hσ (hH_smooth v) m α).differentiable (by simp) x
    rw [mul_add, ← baseDerivPS_X_mul,
      show (fun y ↦ PowerSeries.X * deformedConn φ (fun _ ↦ P₀) σ y v) =
        fun y ↦ PowerSeries.X * baseDerivPS v σ y +
          (symplecticStar P₀ (H v y) (σ y) - symplecticStar P₀ (σ y) (H v y)) from
        funext fun y ↦ X_mul_deformedConn_eq_const φ hπ_skew hω_skew hinv hpres σ y v,
      baseDerivPS_add u _ _ x (hbd_X_mul _ (fun m α ↦ by
        simp only [coeff_baseDerivPS]; exact contDiff_iterBaseDeriv [v] (hσ m α)))
        (fun m α ↦ by
          rw [show (fun y ↦ coeff α (PowerSeries.coeff m (symplecticStar P₀ (H v y) (σ y) -
              symplecticStar P₀ (σ y) (H v y)))) =
            (fun y ↦ coeff α (PowerSeries.coeff m (symplecticStar P₀ (H v y) (σ y)))) -
            (fun y ↦ coeff α (PowerSeries.coeff m (symplecticStar P₀ (σ y) (H v y)))) by
            ext y; simp]
          exact (hss1 m α).sub (hss2 m α)),
      baseDerivPS_sub u _ _ x hss1 hss2,
      baseDerivPS_X_mul,
      baseDerivPS_symplecticStar_const u π₀ (fun m α ↦ (hH_smooth v m α).differentiable (by simp) x)
        (fun m α ↦ (hσ m α).differentiable (by simp) x),
      baseDerivPS_symplecticStar_const u π₀ (fun m α ↦ (hσ m α).differentiable (by simp) x)
        (fun m α ↦ (hH_smooth v m α).differentiable (by simp) x),
      mul_sub, ← symplecticStar_X_mul_right _, ← symplecticStar_X_mul_left _,
      X_mul_deformedConn_eq_const φ hπ_skew hω_skew hinv hpres σ x v,
      symplecticStar_add_right, symplecticStar_add_left,
      symplecticStar_X_mul_right, symplecticStar_X_mul_left,
      hsub_R, hsub_L]
    dsimp only [P₀, H]
    simp only [mul_add, mul_sub, mul_assoc]
    abel
  have hcomm_bd : baseDerivPS a (baseDerivPS b σ) x = baseDerivPS b (baseDerivPS a σ) x :=
    baseDerivPS_comm a b fun m α ↦ (hσ m α).contDiffAt
  have hjacobi :
      ((symplecticStar P₀ (H a x) (symplecticStar P₀ (H b x) (σ x)) -
        symplecticStar P₀ (H a x) (symplecticStar P₀ (σ x) (H b x))) -
       (symplecticStar P₀ (symplecticStar P₀ (H b x) (σ x)) (H a x) -
        symplecticStar P₀ (symplecticStar P₀ (σ x) (H b x)) (H a x))) -
      ((symplecticStar P₀ (H b x) (symplecticStar P₀ (H a x) (σ x)) -
        symplecticStar P₀ (H b x) (symplecticStar P₀ (σ x) (H a x))) -
       (symplecticStar P₀ (symplecticStar P₀ (H a x) (σ x)) (H b x) -
        symplecticStar P₀ (symplecticStar P₀ (σ x) (H a x)) (H b x))) =
      symplecticStar P₀ (symplecticStar P₀ (H a x) (H b x) -
        symplecticStar P₀ (H b x) (H a x)) (σ x) -
      symplecticStar P₀ (σ x) (symplecticStar P₀ (H a x) (H b x) -
        symplecticStar P₀ (H b x) (H a x)) := by
    rw [hsub_L, hsub_R, symplecticStar_assoc_const π₀ (H a x) (H b x) (σ x),
      symplecticStar_assoc_const π₀ (H b x) (H a x) (σ x),
      symplecticStar_assoc_const π₀ (σ x) (H a x) (H b x),
      symplecticStar_assoc_const π₀ (σ x) (H b x) (H a x),
      symplecticStar_assoc_const π₀ (H a x) (σ x) (H b x),
      symplecticStar_assoc_const π₀ (H b x) (σ x) (H a x)]
    abel
  have hbd_H : baseDerivPS a (H b) x - baseDerivPS b (H a) x =
      (2 : ℝ) • PowerSeries.C (baseDeriv a (fun y ↦ symplecticHamiltonian φ ω₀ y b) x -
        baseDeriv b (fun y ↦ symplecticHamiltonian φ ω₀ y a) x) := by
    apply PowerSeries.ext; intro m; cases m with
    | zero =>
      simp only [map_sub, coeff_baseDerivPS, PowerSeries.coeff_zero_C, H, two_smul, map_add]
      apply MvPowerSeries.ext; intro α
      simp only [coeff_baseDeriv, map_sub, map_add]
      have hfn : ∀ s : ι, (fun y ↦ coeff α (symplecticHamiltonian φ ω₀ y s) +
          coeff α (symplecticHamiltonian φ ω₀ y s)) =
          fun y ↦ 2 * coeff α (symplecticHamiltonian φ ω₀ y s) := fun _ ↦ by ext y; ring
      rw [hfn b, hfn a, fderiv_const_mul ((smooth_coeff_symplecticHamiltonian φ ω₀ b
        α).differentiable (by simp) x), fderiv_const_mul ((smooth_coeff_symplecticHamiltonian φ ω₀
        a α).differentiable (by simp) x), smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]; ring
    | succ k =>
      simp only [map_sub, map_add, coeff_baseDerivPS,
        PowerSeries.coeff_C_of_ne_zero (Nat.succ_ne_zero k), two_smul, sub_self, add_zero, H]
      have hz : ∀ u : ι, baseDeriv u (fun _ : ι → ℝ ↦ (0 : MvPowerSeries ι ℝ)) x = 0 :=
        fun u ↦ by ext α; simp
      rw [hz a, hz b, sub_self]
  apply PowerSeries.X_mul_cancel; apply PowerSeries.X_mul_cancel
  rw [← mul_assoc, ← sq, mul_sub, hD_step a b, hD_step b a]
  have hmid :
      (PowerSeries.X ^ 2 * baseDerivPS a (baseDerivPS b σ) x +
        PowerSeries.X * (symplecticStar P₀ (baseDerivPS a (H b) x) (σ x) -
          symplecticStar P₀ (σ x) (baseDerivPS a (H b) x)) +
        PowerSeries.X * (symplecticStar P₀ (H b x) (baseDerivPS a σ x) -
          symplecticStar P₀ (baseDerivPS a σ x) (H b x)) +
        PowerSeries.X * (symplecticStar P₀ (H a x) (baseDerivPS b σ x) -
          symplecticStar P₀ (baseDerivPS b σ x) (H a x)) +
        ((symplecticStar P₀ (H a x) (symplecticStar P₀ (H b x) (σ x)) -
          symplecticStar P₀ (H a x) (symplecticStar P₀ (σ x) (H b x))) -
         (symplecticStar P₀ (symplecticStar P₀ (H b x) (σ x)) (H a x) -
          symplecticStar P₀ (symplecticStar P₀ (σ x) (H b x)) (H a x)))) -
      (PowerSeries.X ^ 2 * baseDerivPS b (baseDerivPS a σ) x +
        PowerSeries.X * (symplecticStar P₀ (baseDerivPS b (H a) x) (σ x) -
          symplecticStar P₀ (σ x) (baseDerivPS b (H a) x)) +
        PowerSeries.X * (symplecticStar P₀ (H a x) (baseDerivPS b σ x) -
          symplecticStar P₀ (baseDerivPS b σ x) (H a x)) +
        PowerSeries.X * (symplecticStar P₀ (H b x) (baseDerivPS a σ x) -
          symplecticStar P₀ (baseDerivPS a σ x) (H b x)) +
        ((symplecticStar P₀ (H b x) (symplecticStar P₀ (H a x) (σ x)) -
          symplecticStar P₀ (H b x) (symplecticStar P₀ (σ x) (H a x))) -
         (symplecticStar P₀ (symplecticStar P₀ (H a x) (σ x)) (H b x) -
          symplecticStar P₀ (symplecticStar P₀ (σ x) (H a x)) (H b x)))) =
      (symplecticStar P₀ (PowerSeries.X * (baseDerivPS a (H b) x - baseDerivPS b (H a) x) +
          (symplecticStar P₀ (H a x) (H b x) - symplecticStar P₀ (H b x) (H a x))) (σ x) -
       symplecticStar P₀ (σ x) (PowerSeries.X * (baseDerivPS a (H b) x - baseDerivPS b (H a) x) +
          (symplecticStar P₀ (H a x) (H b x) - symplecticStar P₀ (H b x) (H a x)))) := by
    have hJ := hjacobi
    rw [hsub_L, hsub_R] at hJ
    simp only [hcomm_bd, symplecticStar_add_left, symplecticStar_add_right,
      symplecticStar_X_mul_left, symplecticStar_X_mul_right, hsub_L, hsub_R, mul_sub]
    linear_combination hJ
  rw [hmid, hbd_H, mul_smul_comm, ← smul_mul_assoc,
    starBracket_hamiltonian_const φ hπ_skew hω_skew hinv hpres x a b,
    hsub_L, hsub_R, symplecticStar_X_C_comm P₀ (-2 * ω₀ a b),
    sq, mul_assoc PowerSeries.X PowerSeries.X,
    symplecticStar_X_mul_left, symplecticStar_X_mul_left,
    symplecticStar_X_mul_right, symplecticStar_X_mul_right,
    ← mul_assoc PowerSeries.X PowerSeries.X, ← sq]
  dsimp only [P₀]; ring

/-- All-orders quantum Bianchi identity `\mathcal{D}_G F^{\mathrm{raw}} = 0` when `φ` preserves a
constant symplectic bivector `(π₀, ω₀)`. -/
theorem deformedConn_weylCurv_cyclic_const (φ : FormalExpMap ι) {π₀ ω₀ : ι → ι → ℝ}
    (hπ_skew : ∀ i j, π₀ j i = -π₀ i j) (hω_skew : ∀ i j, ω₀ j i = -ω₀ i j)
    (hinv : ∀ i j, ∑ k : ι, π₀ i k * ω₀ k j = if i = j then 1 else 0)
    (hpres : ∀ x i j, pullbackBivector φ (fun _ ↦ π₀) x i j = C (π₀ i j))
    (x : ι → ℝ) (a b c : ι) :
    deformedConn φ (fun _ i j ↦ C (π₀ i j))
        (fun y ↦ weylCurv φ (fun _ i j ↦ C (π₀ i j)) y b c) x a +
      deformedConn φ (fun _ i j ↦ C (π₀ i j))
        (fun y ↦ weylCurv φ (fun _ i j ↦ C (π₀ i j)) y c a) x b +
      deformedConn φ (fun _ i j ↦ C (π₀ i j))
        (fun y ↦ weylCurv φ (fun _ i j ↦ C (π₀ i j)) y a b) x c = 0 := by
  let P₀ : ι → ι → MvPowerSeries ι ℝ := fun i j ↦ C (π₀ i j)
  let H : ι → (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ) :=
    fun u y ↦ PowerSeries.C (2 • symplecticHamiltonian φ ω₀ y u)
  let br : PowerSeries (MvPowerSeries ι ℝ) → PowerSeries (MvPowerSeries ι ℝ) →
      PowerSeries (MvPowerSeries ι ℝ) := fun σ τ ↦ symplecticStar P₀ σ τ - symplecticStar P₀ τ σ
  let K : ι → ι → (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ) := fun u v y ↦
    PowerSeries.X * (baseDerivPS u (H v) y - baseDerivPS v (H u) y) + br (H u y) (H v y)
  have hH_smooth : ∀ u m α, ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m (H u y))) := by
    intro u m α; cases m with
    | zero =>
      simp only [H, PowerSeries.coeff_zero_C, two_smul, map_add]
      rw [show (fun y ↦ coeff α (symplecticHamiltonian φ ω₀ y u) +
            coeff α (symplecticHamiltonian φ ω₀ y u)) =
          fun y ↦ 2 * coeff α (symplecticHamiltonian φ ω₀ y u) by ext y; ring]
      exact contDiff_const.mul (smooth_coeff_symplecticHamiltonian φ ω₀ u α)
    | succ k =>
      simp only [H, PowerSeries.coeff_C_of_ne_zero (Nat.succ_ne_zero k), map_zero]
      exact contDiff_const
  have hbd_H_eq : ∀ u v y, baseDerivPS u (H v) y - baseDerivPS v (H u) y =
      (2 : ℝ) • PowerSeries.C (baseDeriv u (fun z ↦ symplecticHamiltonian φ ω₀ z v) y -
        baseDeriv v (fun z ↦ symplecticHamiltonian φ ω₀ z u) y) := by
    intro u v y; apply PowerSeries.ext; intro m; cases m with
    | zero =>
      simp only [map_sub, coeff_baseDerivPS, PowerSeries.coeff_zero_C, H, two_smul, map_add]
      apply MvPowerSeries.ext; intro α
      simp only [coeff_baseDeriv, map_sub, map_add]
      have hfn : ∀ s : ι, (fun z ↦ coeff α (symplecticHamiltonian φ ω₀ z s) +
          coeff α (symplecticHamiltonian φ ω₀ z s)) =
          fun z ↦ 2 * coeff α (symplecticHamiltonian φ ω₀ z s) := fun _ ↦ by ext z; ring
      rw [hfn v, hfn u, fderiv_const_mul ((smooth_coeff_symplecticHamiltonian φ ω₀ v
        α).differentiable (by simp) y), fderiv_const_mul ((smooth_coeff_symplecticHamiltonian φ ω₀
        u α).differentiable (by simp) y), smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]; ring
    | succ k =>
      simp only [map_sub, map_add, coeff_baseDerivPS,
        PowerSeries.coeff_C_of_ne_zero (Nat.succ_ne_zero k), two_smul, sub_self, add_zero, H]
      have hz : ∀ r : ι, baseDeriv r (fun _ : ι → ℝ ↦ (0 : MvPowerSeries ι ℝ)) y = 0 :=
        fun r ↦ by ext α; simp
      rw [hz u, hz v, sub_self]
  have hK_eq : ∀ u v y, PowerSeries.X ^ 2 * weylCurv φ (fun _ ↦ P₀) y u v =
      PowerSeries.C (C (-2 * ω₀ u v)) * PowerSeries.X - K u v y := fun u v y ↦ by
    have hs := starBracket_hamiltonian_const φ hπ_skew hω_skew hinv hpres y u v
    dsimp only [K, br, P₀] at hs ⊢
    refine eq_sub_of_add_eq ?_
    rw [hbd_H_eq u v y, mul_smul_comm, ← smul_mul_assoc, add_comm, hs]; abel
  have hbd_H_smooth : ∀ u v m α,
      ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m (baseDerivPS u (H v) y))) :=
    fun u v m α ↦ by
      simp only [coeff_baseDerivPS]; exact contDiff_iterBaseDeriv [u] (hH_smooth v m α)
  have hK_diff : ∀ u v m α,
      DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m (K u v y))) x := by
    intro u v m α
    have h1 : ∀ m' α', ContDiff ℝ ⊤ (fun y ↦ coeff α' (PowerSeries.coeff m' (PowerSeries.X *
        (baseDerivPS u (H v) y - baseDerivPS v (H u) y)))) := fun m' α' ↦ by
      cases m' with
      | zero =>
        simp only [PowerSeries.coeff_mul, PowerSeries.coeff_X, Finset.Nat.antidiagonal_zero,
          Finset.sum_singleton, zero_ne_one, ↓reduceIte, zero_mul, map_zero]
        exact contDiff_const
      | succ k =>
        have hc : ∀ y, PowerSeries.coeff (k + 1) (PowerSeries.X *
            (baseDerivPS u (H v) y - baseDerivPS v (H u) y)) =
            PowerSeries.coeff k (baseDerivPS u (H v) y - baseDerivPS v (H u) y) := fun y ↦ by
          rw [PowerSeries.coeff_mul, Finset.sum_eq_single (1, k)]
          · simp
          · rintro ⟨c', d'⟩ hcd hne
            have hc1 : c' ≠ 1 := fun h1 ↦ hne (by
              subst h1; simp only [Finset.mem_antidiagonal] at hcd; exact Prod.ext rfl (by omega))
            simp [PowerSeries.coeff_X, hc1]
          · simp [Finset.mem_antidiagonal, add_comm]
        simp_rw [hc, map_sub]
        exact (hbd_H_smooth u v k α').sub (hbd_H_smooth v u k α')
    have h2 : ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m (br (H u y) (H v y)))) := by
      simp only [br, map_sub]
      exact (contDiff_symplecticStar_const π₀ (hH_smooth u) (hH_smooth v) m α).sub
        (contDiff_symplecticStar_const π₀ (hH_smooth v) (hH_smooth u) m α)
    exact ((h1 m α).add h2).differentiable (by simp) x
  have hsub_R : ∀ u v w : PowerSeries (MvPowerSeries ι ℝ),
      symplecticStar P₀ u (v - w) = symplecticStar P₀ u v - symplecticStar P₀ u w := by
    intro u v w; apply eq_sub_of_add_eq; rw [← symplecticStar_add_right, sub_add_cancel]
  have hsub_L : ∀ u v w : PowerSeries (MvPowerSeries ι ℝ),
      symplecticStar P₀ (u - v) w = symplecticStar P₀ u w - symplecticStar P₀ v w := by
    intro u v w; apply eq_sub_of_add_eq; rw [← symplecticStar_add_left, sub_add_cancel]
  have hbr_add_L : ∀ u₁ u₂ v, br (u₁ + u₂) v = br u₁ v + br u₂ v := fun u₁ u₂ v ↦ by
    dsimp only [br]; rw [symplecticStar_add_left, symplecticStar_add_right]; abel
  have hbr_add_R : ∀ u v₁ v₂, br u (v₁ + v₂) = br u v₁ + br u v₂ := fun u v₁ v₂ ↦ by
    dsimp only [br]; rw [symplecticStar_add_right, symplecticStar_add_left]; abel
  have hbr_sub_R : ∀ u v₁ v₂, br u (v₁ - v₂) = br u v₁ - br u v₂ := fun u v₁ v₂ ↦ by
    dsimp only [br]; rw [hsub_R, hsub_L]; abel
  have hbr_X_mul_R : ∀ u v, br u (PowerSeries.X * v) = PowerSeries.X * br u v := fun u v ↦ by
    dsimp only [br]; rw [symplecticStar_X_mul_right, symplecticStar_X_mul_left, mul_sub]
  have hbr_skew : ∀ u v, br v u = -br u v := fun u v ↦ by dsimp only [br]; abel
  have hDK : ∀ u v w : ι, PowerSeries.X ^ 3 *
      deformedConn φ (fun _ ↦ P₀) (fun y ↦ weylCurv φ (fun _ ↦ P₀) y v w) x u =
      -(PowerSeries.X * baseDerivPS u (K v w) x + br (H u x) (K v w x)) := by
    intro u v w
    have hD_X2 : PowerSeries.X * deformedConn φ (fun _ ↦ P₀)
        (fun y ↦ PowerSeries.X ^ 2 * weylCurv φ (fun _ ↦ P₀) y v w) x u =
        PowerSeries.X ^ 2 * (PowerSeries.X *
          deformedConn φ (fun _ ↦ P₀) (fun y ↦ weylCurv φ (fun _ ↦ P₀) y v w) x u) := by
      rw [X_mul_deformedConn_eq_const φ hπ_skew hω_skew hinv hpres,
        X_mul_deformedConn_eq_const φ hπ_skew hω_skew hinv hpres]
      have hb_X2 :
          baseDerivPS u (fun y ↦ PowerSeries.X ^ 2 * weylCurv φ (fun _ ↦ P₀) y v w) x =
          PowerSeries.X ^ 2 * baseDerivPS u (fun y ↦ weylCurv φ (fun _ ↦ P₀) y v w) x := by
        simp_rw [sq, mul_assoc]
        rw [baseDerivPS_X_mul, baseDerivPS_X_mul, ← mul_assoc, ← sq]
      have hs_X2L :
          symplecticStar P₀ (H u x) (PowerSeries.X ^ 2 * weylCurv φ (fun _ ↦ P₀) x v w) =
          PowerSeries.X ^ 2 * symplecticStar P₀ (H u x) (weylCurv φ (fun _ ↦ P₀) x v w) := by
        rw [sq, mul_assoc, symplecticStar_X_mul_right, symplecticStar_X_mul_right,
          ← mul_assoc, ← sq]
      have hs_X2R :
          symplecticStar P₀ (PowerSeries.X ^ 2 * weylCurv φ (fun _ ↦ P₀) x v w) (H u x) =
          PowerSeries.X ^ 2 * symplecticStar P₀ (weylCurv φ (fun _ ↦ P₀) x v w) (H u x) := by
        rw [sq, mul_assoc, symplecticStar_X_mul_left, symplecticStar_X_mul_left, ← mul_assoc, ← sq]
      rw [hb_X2, hs_X2L, hs_X2R]; ring
    rw [show (3 : ℕ) = 2 + 1 by omega, pow_add, pow_one, mul_assoc, ← hD_X2,
      show (fun y ↦ PowerSeries.X ^ 2 * weylCurv φ (fun _ ↦ P₀) y v w) =
        fun y ↦ PowerSeries.C (C (-2 * ω₀ v w)) * PowerSeries.X - K v w y from
        funext (hK_eq v w),
      X_mul_deformedConn_eq_const φ hπ_skew hω_skew hinv hpres,
      baseDerivPS_sub u _ _ x (fun _ _ ↦ differentiableAt_const _) (hK_diff v w),
      baseDerivPS_const, zero_sub, mul_neg,
      show symplecticStar P₀ (H u x) (PowerSeries.C (C (-2 * ω₀ v w)) * PowerSeries.X - K v w x) -
          symplecticStar P₀ (PowerSeries.C (C (-2 * ω₀ v w)) * PowerSeries.X - K v w x) (H u x) =
        br (H u x) (PowerSeries.C (C (-2 * ω₀ v w)) * PowerSeries.X - K v w x) from rfl,
      hbr_sub_R,
      show br (H u x) (PowerSeries.C (C (-2 * ω₀ v w)) * PowerSeries.X) = 0 from
        sub_eq_zero.mpr (symplecticStar_X_C_comm P₀ (-2 * ω₀ v w) (H u x)).symm,
      zero_sub]; abel
  have hS_split : ∀ u v w : ι,
      PowerSeries.X * baseDerivPS u (K v w) x + br (H u x) (K v w x) =
        PowerSeries.X ^ 2 * (baseDerivPS u (baseDerivPS v (H w)) x -
            baseDerivPS u (baseDerivPS w (H v)) x) +
          PowerSeries.X * (br (baseDerivPS u (H v) x) (H w x) +
            br (H v x) (baseDerivPS u (H w) x) +
            br (H u x) (baseDerivPS v (H w) x) -
            br (H u x) (baseDerivPS w (H v) x)) +
          br (H u x) (br (H v x) (H w x)) := by
    intro u v w
    have hdiff_br1 : ∀ m α, DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m
        (PowerSeries.X * (baseDerivPS v (H w) y - baseDerivPS w (H v) y)))) x := by
      intro m α; cases m with
      | zero =>
        simp only [PowerSeries.coeff_mul, PowerSeries.coeff_X, Finset.Nat.antidiagonal_zero,
          Finset.sum_singleton, zero_ne_one, ↓reduceIte, zero_mul, map_zero]
        exact differentiableAt_const 0
      | succ k =>
        have hc : ∀ y, PowerSeries.coeff (k + 1) (PowerSeries.X *
            (baseDerivPS v (H w) y - baseDerivPS w (H v) y)) =
            PowerSeries.coeff k (baseDerivPS v (H w) y - baseDerivPS w (H v) y) := fun y ↦ by
          rw [PowerSeries.coeff_mul, Finset.sum_eq_single (1, k)]
          · simp
          · rintro ⟨c', d'⟩ hcd hne
            have hc1 : c' ≠ 1 := fun h1 ↦ hne (by
              subst h1; simp only [Finset.mem_antidiagonal] at hcd; exact Prod.ext rfl (by omega))
            simp [PowerSeries.coeff_X, hc1]
          · simp [Finset.mem_antidiagonal, add_comm]
        simp_rw [hc, map_sub]
        exact ((hbd_H_smooth v w k α).differentiable (by simp) x).sub
          ((hbd_H_smooth w v k α).differentiable (by simp) x)
    have hdiff_br2 : ∀ m α, DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m
        (br (H v y) (H w y)))) x := fun m α ↦ by
      simp only [br, map_sub]
      exact ((contDiff_symplecticStar_const π₀ (hH_smooth v) (hH_smooth w) m α).differentiable
        (by simp) x).sub ((contDiff_symplecticStar_const π₀ (hH_smooth w)
        (hH_smooth v) m α).differentiable (by simp) x)
    have hbd_B : baseDerivPS u (fun y ↦ PowerSeries.X *
        (baseDerivPS v (H w) y - baseDerivPS w (H v) y)) x =
        PowerSeries.X * (baseDerivPS u (baseDerivPS v (H w)) x -
          baseDerivPS u (baseDerivPS w (H v)) x) := by
      rw [baseDerivPS_X_mul, baseDerivPS_sub u _ _ x
        (fun m α ↦ (hbd_H_smooth v w m α).differentiable (by simp) x)
        (fun m α ↦ (hbd_H_smooth w v m α).differentiable (by simp) x)]
    have hbd_br : baseDerivPS u (fun y ↦ br (H v y) (H w y)) x =
        br (baseDerivPS u (H v) x) (H w x) + br (H v x) (baseDerivPS u (H w) x) := by
      simp only [br]
      rw [baseDerivPS_sub u _ _ x
          (fun m α ↦ (contDiff_symplecticStar_const π₀ (hH_smooth v) (hH_smooth w) m
            α).differentiable (by simp) x)
          (fun m α ↦ (contDiff_symplecticStar_const π₀ (hH_smooth w) (hH_smooth v) m
            α).differentiable (by simp) x),
        baseDerivPS_symplecticStar_const u π₀
          (fun m α ↦ (hH_smooth v m α).differentiable (by simp) x)
          (fun m α ↦ (hH_smooth w m α).differentiable (by simp) x),
        baseDerivPS_symplecticStar_const u π₀
          (fun m α ↦ (hH_smooth w m α).differentiable (by simp) x)
          (fun m α ↦ (hH_smooth v m α).differentiable (by simp) x)]
      abel
    calc PowerSeries.X * baseDerivPS u (K v w) x + br (H u x) (K v w x)
        = PowerSeries.X * (baseDerivPS u (fun y ↦ PowerSeries.X *
            (baseDerivPS v (H w) y - baseDerivPS w (H v) y)) x +
            baseDerivPS u (fun y ↦ br (H v y) (H w y)) x) +
          (br (H u x) (PowerSeries.X * (baseDerivPS v (H w) x - baseDerivPS w (H v) x)) +
            br (H u x) (br (H v x) (H w x))) := by
          dsimp only [K]; rw [baseDerivPS_add u _ _ x hdiff_br1 hdiff_br2, hbr_add_R]
      _ = _ := by
          rw [hbd_B, hbd_br, hbr_X_mul_R, hbr_sub_R]
          simp only [mul_add, mul_sub, ← mul_assoc PowerSeries.X PowerSeries.X, ← sq]
          abel
  have hcomm_H' : ∀ u v w, baseDerivPS u (baseDerivPS v (H w)) x =
      baseDerivPS v (baseDerivPS u (H w)) x := fun u v w ↦
    baseDerivPS_comm u v fun m α ↦ (hH_smooth w m α).contDiffAt
  have hjacobi : br (H a x) (br (H b x) (H c x)) + br (H b x) (br (H c x) (H a x)) +
      br (H c x) (br (H a x) (H b x)) = 0 := by
    dsimp only [br]
    rw [hsub_R, hsub_R, hsub_R, hsub_L, hsub_L, hsub_L,
      symplecticStar_assoc_const π₀ (H a x) (H b x) (H c x),
      symplecticStar_assoc_const π₀ (H a x) (H c x) (H b x),
      symplecticStar_assoc_const π₀ (H b x) (H c x) (H a x),
      symplecticStar_assoc_const π₀ (H b x) (H a x) (H c x),
      symplecticStar_assoc_const π₀ (H c x) (H a x) (H b x),
      symplecticStar_assoc_const π₀ (H c x) (H b x) (H a x)]
    abel
  have hT1 : (PowerSeries.X ^ 2 * (baseDerivPS a (baseDerivPS b (H c)) x -
        baseDerivPS a (baseDerivPS c (H b)) x) +
      PowerSeries.X ^ 2 * (baseDerivPS b (baseDerivPS c (H a)) x -
        baseDerivPS b (baseDerivPS a (H c)) x) +
      PowerSeries.X ^ 2 * (baseDerivPS c (baseDerivPS a (H b)) x -
        baseDerivPS c (baseDerivPS b (H a)) x)) = 0 := by
    rw [← mul_add, ← mul_add, hcomm_H' a c b, hcomm_H' b a c, hcomm_H' c b a,
      show (baseDerivPS a (baseDerivPS b (H c)) x - baseDerivPS c (baseDerivPS a (H b)) x) +
        (baseDerivPS b (baseDerivPS c (H a)) x - baseDerivPS a (baseDerivPS b (H c)) x) +
        (baseDerivPS c (baseDerivPS a (H b)) x - baseDerivPS b (baseDerivPS c (H a)) x) = 0 by
        abel,
      mul_zero]
  have hT2 : PowerSeries.X * (br (baseDerivPS a (H b) x) (H c x) +
        br (H b x) (baseDerivPS a (H c) x) +
        br (H a x) (baseDerivPS b (H c) x) -
        br (H a x) (baseDerivPS c (H b) x)) +
      PowerSeries.X * (br (baseDerivPS b (H c) x) (H a x) +
        br (H c x) (baseDerivPS b (H a) x) +
        br (H b x) (baseDerivPS c (H a) x) -
        br (H b x) (baseDerivPS a (H c) x)) +
      PowerSeries.X * (br (baseDerivPS c (H a) x) (H b x) +
        br (H a x) (baseDerivPS c (H b) x) +
        br (H c x) (baseDerivPS a (H b) x) -
        br (H c x) (baseDerivPS b (H a) x)) = 0 := by
    rw [← mul_add, ← mul_add,
      hbr_skew (H c x) (baseDerivPS a (H b) x),
      hbr_skew (H a x) (baseDerivPS b (H c) x),
      hbr_skew (H b x) (baseDerivPS c (H a) x)]
    have hzero : (-br (H c x) (baseDerivPS a (H b) x) + br (H b x) (baseDerivPS a (H c) x) +
          br (H a x) (baseDerivPS b (H c) x) - br (H a x) (baseDerivPS c (H b) x) +
        (-br (H a x) (baseDerivPS b (H c) x) + br (H c x) (baseDerivPS b (H a) x) +
          br (H b x) (baseDerivPS c (H a) x) - br (H b x) (baseDerivPS a (H c) x)) +
        (-br (H b x) (baseDerivPS c (H a) x) + br (H a x) (baseDerivPS c (H b) x) +
          br (H c x) (baseDerivPS a (H b) x) - br (H c x) (baseDerivPS b (H a) x))) = 0 := by
      abel
    rw [hzero, mul_zero]
  apply PowerSeries.X_mul_cancel; apply PowerSeries.X_mul_cancel; apply PowerSeries.X_mul_cancel
  rw [mul_zero, ← mul_assoc PowerSeries.X PowerSeries.X, ← sq,
    ← mul_assoc (PowerSeries.X ^ 2) PowerSeries.X, ← pow_succ, mul_add, mul_add,
    hDK a b c, hDK b c a, hDK c a b, hS_split a b c, hS_split b c a, hS_split c a b]
  have hsum :
      -((PowerSeries.X ^ 2 * (baseDerivPS a (baseDerivPS b (H c)) x -
            baseDerivPS a (baseDerivPS c (H b)) x) +
          PowerSeries.X * (br (baseDerivPS a (H b) x) (H c x) +
            br (H b x) (baseDerivPS a (H c) x) +
            br (H a x) (baseDerivPS b (H c) x) -
            br (H a x) (baseDerivPS c (H b) x)) +
          br (H a x) (br (H b x) (H c x)))) +
      -((PowerSeries.X ^ 2 * (baseDerivPS b (baseDerivPS c (H a)) x -
            baseDerivPS b (baseDerivPS a (H c)) x) +
          PowerSeries.X * (br (baseDerivPS b (H c) x) (H a x) +
            br (H c x) (baseDerivPS b (H a) x) +
            br (H b x) (baseDerivPS c (H a) x) -
            br (H b x) (baseDerivPS a (H c) x)) +
          br (H b x) (br (H c x) (H a x)))) +
      -((PowerSeries.X ^ 2 * (baseDerivPS c (baseDerivPS a (H b)) x -
            baseDerivPS c (baseDerivPS b (H a)) x) +
          PowerSeries.X * (br (baseDerivPS c (H a) x) (H b x) +
            br (H a x) (baseDerivPS c (H b) x) +
            br (H c x) (baseDerivPS a (H b) x) -
            br (H c x) (baseDerivPS b (H a) x)) +
          br (H c x) (br (H a x) (H b x)))) =
      -((PowerSeries.X ^ 2 * (baseDerivPS a (baseDerivPS b (H c)) x -
            baseDerivPS a (baseDerivPS c (H b)) x) +
          PowerSeries.X ^ 2 * (baseDerivPS b (baseDerivPS c (H a)) x -
            baseDerivPS b (baseDerivPS a (H c)) x) +
          PowerSeries.X ^ 2 * (baseDerivPS c (baseDerivPS a (H b)) x -
            baseDerivPS c (baseDerivPS b (H a)) x)) +
        (PowerSeries.X * (br (baseDerivPS a (H b) x) (H c x) +
            br (H b x) (baseDerivPS a (H c) x) +
            br (H a x) (baseDerivPS b (H c) x) -
            br (H a x) (baseDerivPS c (H b) x)) +
          PowerSeries.X * (br (baseDerivPS b (H c) x) (H a x) +
            br (H c x) (baseDerivPS b (H a) x) +
            br (H b x) (baseDerivPS c (H a) x) -
            br (H b x) (baseDerivPS a (H c) x)) +
          PowerSeries.X * (br (baseDerivPS c (H a) x) (H b x) +
            br (H a x) (baseDerivPS c (H b) x) +
            br (H c x) (baseDerivPS a (H b) x) -
            br (H c x) (baseDerivPS b (H a) x))) +
        (br (H a x) (br (H b x) (H c x)) + br (H b x) (br (H c x) (H a x)) +
          br (H c x) (br (H a x) (H b x)))) := by abel
  rw [hsum, hT1, hT2, hjacobi, zero_add, zero_add, neg_zero, mul_zero, mul_zero]

/-- Order-`ħ^1` quantum Bianchi identity `D_G F_1 = 0` (Section 3.4, line `1631`). -/
theorem grothendieckConn_weylCurv_one_cyclic_const (φ : FormalExpMap ι) {π₀ ω₀ : ι → ι → ℝ}
    (hπ_skew : ∀ i j, π₀ j i = -π₀ i j) (hω_skew : ∀ i j, ω₀ j i = -ω₀ i j)
    (hinv : ∀ i j, ∑ k : ι, π₀ i k * ω₀ k j = if i = j then 1 else 0)
    (hpres : ∀ x i j, pullbackBivector φ (fun _ ↦ π₀) x i j = C (π₀ i j))
    (x : ι → ℝ) (a b c : ι) :
    grothendieckConn φ (fun y ↦ weylCurvTerm 1 (grothendieckR φ y)
        (fun i j ↦ C (π₀ i j)) b c) x a +
      grothendieckConn φ (fun y ↦ weylCurvTerm 1 (grothendieckR φ y)
        (fun i j ↦ C (π₀ i j)) c a) x b +
      grothendieckConn φ (fun y ↦ weylCurvTerm 1 (grothendieckR φ y)
        (fun i j ↦ C (π₀ i j)) a b) x c = 0 := by
  have h1 : ∀ u v w : ι, PowerSeries.coeff 1 (deformedConn φ (fun _ i j ↦ C (π₀ i j))
      (fun y ↦ weylCurv φ (fun _ i j ↦ C (π₀ i j)) y v w) x u) =
      grothendieckConn φ (fun y ↦ weylCurvTerm 1 (grothendieckR φ y)
        (fun i j ↦ C (π₀ i j)) v w) x u := fun u v w ↦ by
    have ha1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    simp only [coeff_deformedConn, coeff_weylCurv, ha1,
      Finset.sum_pair (by decide : (0, 1) ≠ (1, 0)), deformedConnTerm_zero,
      deformedConnTerm_odd (by decide : Odd 1), weylCurvTerm_even (by decide : Even 0),
      add_zero, grothendieckConn_apply]
  have hc := congrArg (PowerSeries.coeff 1)
    (deformedConn_weylCurv_cyclic_const φ hπ_skew hω_skew hinv hpres x a b c)
  simpa only [map_add, map_zero, h1] using hc

/-- Order-`ħ^3` quantum Bianchi identity `D_G F_3 + A_2(F_1) = 0` (Section 3.4, line `1632`). -/
theorem weylCurv_three_bianchi_const (φ : FormalExpMap ι) {π₀ ω₀ : ι → ι → ℝ}
    (hπ_skew : ∀ i j, π₀ j i = -π₀ i j) (hω_skew : ∀ i j, ω₀ j i = -ω₀ i j)
    (hinv : ∀ i j, ∑ k : ι, π₀ i k * ω₀ k j = if i = j then 1 else 0)
    (hpres : ∀ x i j, pullbackBivector φ (fun _ ↦ π₀) x i j = C (π₀ i j))
    (x : ι → ℝ) (a b c : ι) :
    (grothendieckConn φ (fun y ↦ weylCurvTerm 3 (grothendieckR φ y)
        (fun i j ↦ C (π₀ i j)) b c) x a +
      deformedConnTerm 2 (grothendieckR φ x) (fun i j ↦ C (π₀ i j))
        (weylCurvTerm 1 (grothendieckR φ x) (fun i j ↦ C (π₀ i j)) b c) a) +
    (grothendieckConn φ (fun y ↦ weylCurvTerm 3 (grothendieckR φ y)
        (fun i j ↦ C (π₀ i j)) c a) x b +
      deformedConnTerm 2 (grothendieckR φ x) (fun i j ↦ C (π₀ i j))
        (weylCurvTerm 1 (grothendieckR φ x) (fun i j ↦ C (π₀ i j)) c a) b) +
    (grothendieckConn φ (fun y ↦ weylCurvTerm 3 (grothendieckR φ y)
        (fun i j ↦ C (π₀ i j)) a b) x c +
      deformedConnTerm 2 (grothendieckR φ x) (fun i j ↦ C (π₀ i j))
        (weylCurvTerm 1 (grothendieckR φ x) (fun i j ↦ C (π₀ i j)) a b) c) = 0 := by
  have h3 : ∀ u v w : ι, PowerSeries.coeff 3 (deformedConn φ (fun _ i j ↦ C (π₀ i j))
      (fun y ↦ weylCurv φ (fun _ i j ↦ C (π₀ i j)) y v w) x u) =
      grothendieckConn φ (fun y ↦ weylCurvTerm 3 (grothendieckR φ y)
        (fun i j ↦ C (π₀ i j)) v w) x u +
      deformedConnTerm 2 (grothendieckR φ x) (fun i j ↦ C (π₀ i j))
        (weylCurvTerm 1 (grothendieckR φ x) (fun i j ↦ C (π₀ i j)) v w) u := fun u v w ↦ by
    have ha3 : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
    simp only [coeff_deformedConn, coeff_weylCurv, ha3]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [deformedConnTerm_zero, deformedConnTerm_odd (by decide : Odd 1),
      deformedConnTerm_odd (by decide : Odd 3), weylCurvTerm_even (by decide : Even 0),
      weylCurvTerm_even (by decide : Even 2), grothendieckConn_apply]
    simp [deformedConnTerm_def, add_assoc]
  have hc := congrArg (PowerSeries.coeff 3)
    (deformedConn_weylCurv_cyclic_const φ hπ_skew hω_skew hinv hpres x a b c)
  simpa only [map_add, map_zero, h3] using hc

end Bianchi

end Papers.arxiv_1912_08742

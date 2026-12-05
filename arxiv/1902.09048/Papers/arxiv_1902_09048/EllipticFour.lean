module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitya Mani, Simon Rubinstein-Salzedo,
   "Diophantine Tuples over $\mathbb{Z}_p$", arXiv:1902.09048 (v1),
   https://arxiv.org/abs/1902.09048. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Nth
public import Papers.arxiv_1902_09048.Triples
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.XSubT

import Mathlib.Data.Nat.PrimeFin
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Algebra.Group.PowMonoidHom
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.TwoTorsion
import TauCeti.RingTheory.NormTrace.Pi

/-!
# Elliptic-Curve $2$-Descent Proof for Quadruples ($m = 4$)

This module formalizes the elliptic-curve $2$-descent proof of $\mathrm{dioph}_4^r = 1/64 +
O(p^{-1/2})$ over $\mathbb{F}_p$ and $\mathbb{Z}_p$ (`arXiv:1902.09048v1`, `main.tex` lines
679–727), under standard Lean axioms:

* Constructing the nonsingular characteristic-$\ne 2$ Weierstrass elliptic curve
  `diophEllipticCurve` modeling $Y^2 = (a_0 X + r)(b_0 X + r)(c_0 X + r)$ for distinct
  $a_0, b_0, c_0 \ne 0$ in a finite field $F$ of odd characteristic with $r \ne 0$.
* Splitting the étale algebra $E.A = F[X]/(f)$ via the Chinese Remainder Theorem
  (`diophEllipticCurveAlgEquivPi`) and identifying the image of the $2$-descent homomorphism
  $\mu : E(F) \to E.M$ (`WeierstrassCurve.Affine.ker_μ_eq`, `XSubT.lean`) with the norm-one
  kernel $\ker(\mathrm{normM})$ (`diophEllipticCurve_range_μ_eq_ker_normM`, using
  `TauCeti.Algebra.norm_pi` and `WeierstrassCurve.Affine.card_ker_nsmul_two`).
* Characterizing $D(r)$ quadruple extensions $(a_0, b_0, c_0, d) \in \mathrm{Dioph}_4^r(F)$ via
  the shifted coset $\mu^{-1}(\mathrm{diophTargetClass})$ corresponding to the square classes of
  $(b_0 c_0, a_0 c_0, a_0 b_0)$, and bounding each fiber using `WeierstrassCurve.hasse_bound`
  (`card_drTuple_four_fiber_bounds`), yielding
  `abs_diophFin_four_sub_inv_sixty_four_le_via_elliptic` and Propositions 6.2 and 6.3
  (`isBigO_diophFin_zmod_four_sub_inv_sixty_four`, `isBigO_diophPadic_four_sub_inv_sixty_four`).

## Main declarations

* `Papers.arxiv_1902_09048.diophEllipticCurve`: rescaled Weierstrass curve $E_{a_0,b_0,c_0,r}$
  with `IsCharNeTwoNF`, `IsElliptic`, and full $2$-torsion in $F$.
* `Papers.arxiv_1902_09048.diophEllipticCurveAlgEquivPi`,
  `Papers.arxiv_1902_09048.diophEllipticCurveMEquivPi`: CRT splitting of $E.A$ and its
  square-class group $E.M$ into three copies of $F$ and $F^\times / (F^\times)^2$.
* `Papers.arxiv_1902_09048.diophEllipticCurve_range_μ_eq_ker_normM`: exact surjectivity
  $\mathrm{im}\,\mu = \ker(\mathrm{normM})$ over a finite field of odd characteristic.
* `Papers.arxiv_1902_09048.diophTargetClass`,
  `Papers.arxiv_1902_09048.isDrTuple_four_of_fin_snoc_and_μ_eq`,
  `Papers.arxiv_1902_09048.exists_some_μ_eq_diophTargetClass_of_isDrTuple`: shifted-coset
  $2$-descent characterization of $D(r)$ quadruple extensions.
* `Papers.arxiv_1902_09048.card_drTuple_four_fiber_bounds`: the repaired fiber bounds
  (Equation (6.2)) $\frac{1}{8}|F| - \frac{\sqrt{|F|}}{4} - 1 \le \#\{d \in F : (a_0, b_0, c_0, d)
  \in \mathrm{Dioph}_4^r(F)\} \le \frac{1}{8}|F| + \frac{\sqrt{|F|}}{4} + \frac{25}{8}$.
* `Papers.arxiv_1902_09048.abs_diophFin_four_sub_inv_sixty_four_le_via_elliptic`,
  `Papers.arxiv_1902_09048.isBigO_diophFin_zmod_four_sub_inv_sixty_four`,
  `Papers.arxiv_1902_09048.isBigO_diophPadic_four_sub_inv_sixty_four`: Propositions 6.2 and 6.3
  via the elliptic-curve $2$-descent argument.
* `Papers.arxiv_1902_09048.zmod_eleven_one_two_four_zero_mem_drTuple_and_not_two_smul`,
  `Papers.arxiv_1902_09048.zmod_thirteen_one_three_eight_card_gt_printed_upper`: explicit
  counterexamples on $\mathbb{Z}/11\mathbb{Z}$ and $\mathbb{Z}/13\mathbb{Z}$ witnessing the two
  §6 slips.

## Source correspondence

* §6, Propositions 6.2–6.3 (`main.tex` lines 679–727, Equations (6.1)–(6.2)): `diophEllipticCurve`,
  `diophEllipticCurve_range_μ_eq_ker_normM`, `diophTargetClass`,
  `isDrTuple_four_of_fin_snoc_and_μ_eq`, `exists_some_μ_eq_diophTargetClass_of_isDrTuple`,
  `card_drTuple_four_fiber_bounds`, `abs_diophFin_four_sub_inv_sixty_four_le_via_elliptic`,
  `isBigO_diophFin_zmod_four_sub_inv_sixty_four`, `isBigO_diophPadic_four_sub_inv_sixty_four`.

## Formalization notes

* In `arXiv:1902.09048v1` §6 (`main.tex` line 702), the $2$-descent condition for
  $(a_0, b_0, c_0, d) \in \mathrm{Dioph}_4^r(\mathbb{F}_p)$ is written as
  $(X, Y) \in 2E(\mathbb{F}_p)$ on $E : Y^2 = (a_0 X + r)(b_0 X + r)(c_0 X + r)$ (Equation (6.1)).
  By `WeierstrassCurve.Affine.ker_μ_eq`, $(X, Y) \in 2E(\mathbb{F}_p)$ holds iff $a_0 X + r,
  b_0 X + r, c_0 X + r$ are squares in $\mathbb{F}_p^\times$, whereas $(a_0, b_0, c_0, d) \in
  \mathrm{Dioph}_4^r(\mathbb{F}_p)$ requires $a_0 d + r, b_0 d + r, c_0 d + r$ to be squares,
  i.e., $(X, Y) = (a_0 b_0 c_0 d, Y)$ lies in the shifted coset
  $\mu^{-1}(\mathrm{diophTargetClass})$ corresponding to the square classes of $(b_0 c_0,
  a_0 c_0, a_0 b_0)$ (which equals $2E(\mathbb{F}_p)$ only when $a_0, b_0, c_0$ lie in the
  same square class); `zmod_eleven_one_two_four_zero_mem_drTuple_and_not_two_smul` exhibits
  $(1, 2, 4, 0) \in \mathrm{Dioph}_4^1(\mathbb{Z}/11\mathbb{Z})$ with $X = 0$ and
  $(0, \pm 8) \notin 2E(\mathbb{Z}/11\mathbb{Z})$ (corresponding to $(0, \pm 1)$ on
  $y^2 = (x + 1)(2x + 1)(4x + 1)$).
* In `arXiv:1902.09048v1` §6 (`main.tex` line 705, Equation (6.2)), the upper bound on
  $\#\{d \in \mathbb{F}_p : (a_0, b_0, c_0, d) \in \mathrm{Dioph}_4^r(\mathbb{F}_p)\}$ is printed as
  $\frac{1}{8}p + \frac{\sqrt{p}}{4}$ without an $O(1)$ additive term (from the $+1$ in Hasse's
  bound $|E(\mathbb{F}_p)| \le p + 1 + 2\sqrt{p}$ and at most three $2$-torsion points where
  $Y = 0$); `zmod_thirteen_one_three_eight_card_gt_printed_upper` exhibits $(1, 3, 8)$ over
  $\mathbb{Z}/13\mathbb{Z}$ at $r = 1$ with $3 > \frac{13}{8} + \frac{\sqrt{13}}{4}$ valid
  extensions $d \in \{0, 3, 8\}$.
-/

public section

open Polynomial MeasureTheory

namespace Papers.arxiv_1902_09048

section EllipticDescent

/-- The rescaled elliptic curve $E : Y^2 = (X + r b_0 c_0)(X + r a_0 c_0)(X + r a_0 b_0)$
corresponding to $y^2 = (a_0 x + r)(b_0 x + r)(c_0 x + r)$ via $X = a_0 b_0 c_0 x$ and
$Y = a_0 b_0 c_0 y$. -/
noncomputable def diophEllipticCurve {F : Type*} [Field F] (a₀ b₀ c₀ r : F) :
    WeierstrassCurve F where
  a₁ := 0
  a₂ := r * (b₀ * c₀ + a₀ * c₀ + a₀ * b₀)
  a₃ := 0
  a₄ := r ^ 2 * a₀ * b₀ * c₀ * (a₀ + b₀ + c₀)
  a₆ := r ^ 3 * (a₀ * b₀ * c₀) ^ 2

/-- Vanishing of $a_1$ for `diophEllipticCurve`. -/
theorem diophEllipticCurve_a₁ {F : Type*} [Field F] (a₀ b₀ c₀ r : F) :
    (diophEllipticCurve a₀ b₀ c₀ r).a₁ = 0 := (rfl)

@[simp]
theorem diophEllipticCurve_a₂ {F : Type*} [Field F] (a₀ b₀ c₀ r : F) :
    (diophEllipticCurve a₀ b₀ c₀ r).a₂ = r * (b₀ * c₀ + a₀ * c₀ + a₀ * b₀) := (rfl)

/-- Vanishing of $a_3$ for `diophEllipticCurve`. -/
theorem diophEllipticCurve_a₃ {F : Type*} [Field F] (a₀ b₀ c₀ r : F) :
    (diophEllipticCurve a₀ b₀ c₀ r).a₃ = 0 := (rfl)

@[simp]
theorem diophEllipticCurve_a₄ {F : Type*} [Field F] (a₀ b₀ c₀ r : F) :
    (diophEllipticCurve a₀ b₀ c₀ r).a₄ = r ^ 2 * a₀ * b₀ * c₀ * (a₀ + b₀ + c₀) := (rfl)

@[simp]
theorem diophEllipticCurve_a₆ {F : Type*} [Field F] (a₀ b₀ c₀ r : F) :
    (diophEllipticCurve a₀ b₀ c₀ r).a₆ = r ^ 3 * (a₀ * b₀ * c₀) ^ 2 := (rfl)

/-- `diophEllipticCurve` is in characteristic-$\ne 2$ normal form ($a_1 = a_3 = 0$). -/
instance diophEllipticCurve_isCharNeTwoNF {F : Type*} [Field F] (a₀ b₀ c₀ r : F) :
    (diophEllipticCurve a₀ b₀ c₀ r).IsCharNeTwoNF :=
  ⟨(rfl), (rfl)⟩

/-- Factored form of the cubic polynomial $f(X)$ of `diophEllipticCurve`. -/
theorem diophEllipticCurve_f_eq {F : Type*} [Field F] (a₀ b₀ c₀ r : F) :
    (diophEllipticCurve a₀ b₀ c₀ r).toAffine.f =
      (X + C (r * b₀ * c₀)) * (X + C (r * a₀ * c₀)) * (X + C (r * a₀ * b₀)) := by
  have hf : (diophEllipticCurve a₀ b₀ c₀ r).toAffine.f =
      X ^ 3 + C (r * (b₀ * c₀ + a₀ * c₀ + a₀ * b₀)) * X ^ 2 +
        C (r ^ 2 * a₀ * b₀ * c₀ * (a₀ + b₀ + c₀)) * X +
        C (r ^ 3 * (a₀ * b₀ * c₀) ^ 2) := (rfl)
  rw [hf]
  simp only [C_eq_algebraMap]
  algebra

/-- Value of `(diophEllipticCurve a₀ b₀ c₀ r).toAffine.f` at $X = a_0 b_0 c_0 d$:
$f(a_0 b_0 c_0 d) = (a_0 b_0 c_0)^2 (a_0 d + r)(b_0 d + r)(c_0 d + r)$. -/
theorem diophEllipticCurve_eval_f_mul {F : Type*} [Field F] (a₀ b₀ c₀ r d : F) :
    (diophEllipticCurve a₀ b₀ c₀ r).toAffine.f.eval (a₀ * b₀ * c₀ * d) =
      (a₀ * b₀ * c₀) ^ 2 * ((a₀ * d + r) * (b₀ * d + r) * (c₀ * d + r)) := by
  rw [diophEllipticCurve_f_eq]
  simp only [eval_mul, eval_add, eval_X, eval_C]
  ring

/-- Discriminant of `diophEllipticCurve`:
$\Delta = 16 (a_0 b_0 c_0)^2 r^6 (a_0 - b_0)^2 (b_0 - c_0)^2 (a_0 - c_0)^2$. -/
theorem diophEllipticCurve_Δ_eq {F : Type*} [Field F] (a₀ b₀ c₀ r : F) :
    (diophEllipticCurve a₀ b₀ c₀ r).Δ =
      16 * (a₀ * b₀ * c₀) ^ 2 * r ^ 6 * (a₀ - b₀) ^ 2 * (b₀ - c₀) ^ 2 * (a₀ - c₀) ^ 2 := by
  rw [WeierstrassCurve.Δ_of_isCharNeTwoNF]
  simp only [diophEllipticCurve_a₂, diophEllipticCurve_a₄, diophEllipticCurve_a₆]
  ring

/-- When $\mathrm{char}\,F \ne 2$, $r \ne 0$, and $a_0, b_0, c_0$ are pairwise distinct and nonzero,
`diophEllipticCurve a₀ b₀ c₀ r` is nonsingular (`IsElliptic`). -/
theorem diophEllipticCurve_isElliptic {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    {a₀ b₀ c₀ r : F} (hr : r ≠ 0) (ha : a₀ ≠ 0) (hb : b₀ ≠ 0) (hc : c₀ ≠ 0)
    (hab : a₀ ≠ b₀) (hbc : b₀ ≠ c₀) (hac : a₀ ≠ c₀) :
    (diophEllipticCurve a₀ b₀ c₀ r).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [diophEllipticCurve_Δ_eq]
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have h16 : (16 : F) ≠ 0 := by
    rw [show (16 : F) = (2 : F) ^ 4 by norm_num]
    exact pow_ne_zero 4 h2
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h16
    (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero ha hb) hc))) (pow_ne_zero 6 hr))
    (pow_ne_zero 2 (sub_ne_zero.mpr hab))) (pow_ne_zero 2 (sub_ne_zero.mpr hbc)))
    (pow_ne_zero 2 (sub_ne_zero.mpr hac))

/-- The three $x$-coordinates of the nonzero $2$-torsion points of `diophEllipticCurve`:
$-r b_0 c_0$, $-r a_0 c_0$, and $-r a_0 b_0$. -/
def diophRoots {F : Type*} [Field F] (a₀ b₀ c₀ r : F) : Fin 3 → F :=
  ![-(r * b₀ * c₀), -(r * a₀ * c₀), -(r * a₀ * b₀)]

/-- Unfolding equation for `diophRoots`. -/
theorem diophRoots_def {F : Type*} [Field F] (a₀ b₀ c₀ r : F) :
    diophRoots a₀ b₀ c₀ r = ![-(r * b₀ * c₀), -(r * a₀ * c₀), -(r * a₀ * b₀)] := (rfl)

@[simp]
theorem diophRoots_zero {F : Type*} [Field F] (a₀ b₀ c₀ r : F) :
    diophRoots a₀ b₀ c₀ r 0 = -(r * b₀ * c₀) := (rfl)

@[simp]
theorem diophRoots_one {F : Type*} [Field F] (a₀ b₀ c₀ r : F) :
    diophRoots a₀ b₀ c₀ r 1 = -(r * a₀ * c₀) := (rfl)

@[simp]
theorem diophRoots_two {F : Type*} [Field F] (a₀ b₀ c₀ r : F) :
    diophRoots a₀ b₀ c₀ r 2 = -(r * a₀ * b₀) := (rfl)

private theorem diophRoots_injective {F : Type*} [Field F] {a₀ b₀ c₀ r : F}
    (hr : r ≠ 0) (ha : a₀ ≠ 0) (hb : b₀ ≠ 0) (hc : c₀ ≠ 0)
    (hab : a₀ ≠ b₀) (hbc : b₀ ≠ c₀) (hac : a₀ ≠ c₀) :
    Function.Injective (diophRoots a₀ b₀ c₀ r) := by
  have h12 : diophRoots a₀ b₀ c₀ r 0 ≠ diophRoots a₀ b₀ c₀ r 1 := by
    simp only [diophRoots_zero, diophRoots_one, ne_eq, neg_inj]
    intro h
    have hfac : r * c₀ * (a₀ - b₀) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp hfac with hrc | hab0
    · rcases mul_eq_zero.mp hrc with hr0 | hc0 <;> contradiction
    · exact hab (sub_eq_zero.mp hab0)
  have h13 : diophRoots a₀ b₀ c₀ r 0 ≠ diophRoots a₀ b₀ c₀ r 2 := by
    simp only [diophRoots_zero, diophRoots_two, ne_eq, neg_inj]
    intro h
    have hfac : r * b₀ * (a₀ - c₀) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp hfac with hrb | hac0
    · rcases mul_eq_zero.mp hrb with hr0 | hb0 <;> contradiction
    · exact hac (sub_eq_zero.mp hac0)
  have h23 : diophRoots a₀ b₀ c₀ r 1 ≠ diophRoots a₀ b₀ c₀ r 2 := by
    simp only [diophRoots_one, diophRoots_two, ne_eq, neg_inj]
    intro h
    have hfac : r * a₀ * (b₀ - c₀) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp hfac with hra | hbc0
    · rcases mul_eq_zero.mp hra with hr0 | ha0 <;> contradiction
    · exact hbc (sub_eq_zero.mp hbc0)
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp at hij
  · rfl
  · exact absurd hij h12
  · exact absurd hij h13
  · exact absurd hij h12.symm
  · rfl
  · exact absurd hij h23
  · exact absurd hij h13.symm
  · exact absurd hij h23.symm
  · rfl

private theorem diophEllipticCurve_eval_f_eq_zero_iff {F : Type*} [Field F]
    (a₀ b₀ c₀ r x : F) :
    (diophEllipticCurve a₀ b₀ c₀ r).toAffine.f.eval x = 0 ↔
      ∃ i : Fin 3, x = diophRoots a₀ b₀ c₀ r i := by
  rw [diophEllipticCurve_f_eq]
  simp only [eval_mul, eval_add, eval_X, eval_C, mul_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨0, eq_neg_of_add_eq_zero_left h⟩
    · exact ⟨1, eq_neg_of_add_eq_zero_left h⟩
    · exact ⟨2, eq_neg_of_add_eq_zero_left h⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp

private theorem diophEllipticCurve_eval_f_diophRoots {F : Type*} [Field F]
    (a₀ b₀ c₀ r : F) (i : Fin 3) :
    (diophEllipticCurve a₀ b₀ c₀ r).toAffine.f.eval (diophRoots a₀ b₀ c₀ r i) = 0 :=
  (diophEllipticCurve_eval_f_eq_zero_iff a₀ b₀ c₀ r _).mpr ⟨i, rfl⟩

/-- Over any field of characteristic $\ne 2$, `diophEllipticCurve` has full $2$-torsion:
the $2$-torsion subgroup of $E(F)$ has cardinality $4$. -/
theorem diophEllipticCurve_card_twoTorsion {F : Type*} [Field F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {a₀ b₀ c₀ r : F} (hr : r ≠ 0)
    (ha : a₀ ≠ 0) (hb : b₀ ≠ 0) (hc : c₀ ≠ 0)
    (hab : a₀ ≠ b₀) (hbc : b₀ ≠ c₀) (hac : a₀ ≠ c₀) :
    let E := diophEllipticCurve a₀ b₀ c₀ r
    let _ : E.IsElliptic := diophEllipticCurve_isElliptic hchar hr ha hb hc hab hbc hac
    Nat.card (nsmulAddMonoidHom (α := E.toAffine.Point) 2).ker = 4 := by
  intro E _
  let _ : E.toAffine.IsElliptic := ‹E.IsElliptic›
  rw [WeierstrassCurve.Affine.card_ker_nsmul_two]
  have hinj := diophRoots_injective hr ha hb hc hab hbc hac
  have hroots : ({x : F // E.toAffine.f.eval x = 0} : Type _) ≃ Fin 3 :=
    { toFun x := Classical.choose ((diophEllipticCurve_eval_f_eq_zero_iff a₀ b₀ c₀ r x.1).mp x.2)
      invFun i := ⟨diophRoots a₀ b₀ c₀ r i, diophEllipticCurve_eval_f_diophRoots a₀ b₀ c₀ r i⟩
      left_inv x := Subtype.ext
        (Classical.choose_spec
          ((diophEllipticCurve_eval_f_eq_zero_iff a₀ b₀ c₀ r x.1).mp x.2)).symm
      right_inv i := hinj
        (Classical.choose_spec
          ((diophEllipticCurve_eval_f_eq_zero_iff a₀ b₀ c₀ r _).mp
            (diophEllipticCurve_eval_f_diophRoots a₀ b₀ c₀ r i))).symm }
  rw [Nat.card_congr hroots, Nat.card_fin]

/-! ### CRT Splitting of $E.A$ and Surjectivity of $\mu$ onto $\ker(\mathrm{normM})$ -/

/-- Chinese Remainder Theorem $F$-algebra isomorphism
$E.A = F[X] / (f) \simeq_F F^3$ evaluating at the three roots $\alpha_1, \alpha_2, \alpha_3$. -/
noncomputable def diophEllipticCurveAlgEquivPi {F : Type*} [Field F] {a₀ b₀ c₀ r : F}
    (hr : r ≠ 0) (ha : a₀ ≠ 0) (hb : b₀ ≠ 0) (hc : c₀ ≠ 0)
    (hab : a₀ ≠ b₀) (hbc : b₀ ≠ c₀) (hac : a₀ ≠ c₀) :
    (diophEllipticCurve a₀ b₀ c₀ r).toAffine.A ≃ₐ[F] (Fin 3 → F) := by
  let E := diophEllipticCurve a₀ b₀ c₀ r
  let α := diophRoots a₀ b₀ c₀ r
  have hinj : Function.Injective α := diophRoots_injective hr ha hb hc hab hbc hac
  have hroot (i : Fin 3) : aeval (α i) E.toAffine.f = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    have hid : algebraMap F F = RingHom.id F := rfl
    rw [hid, Polynomial.map_id]
    exact diophEllipticCurve_eval_f_diophRoots a₀ b₀ c₀ r i
  let φ : E.toAffine.A →ₐ[F] (Fin 3 → F) :=
    AlgHom.pi fun i ↦ AdjoinRoot.liftAlgHom E.toAffine.f (Algebra.ofId F F) (α i) (hroot i)
  have hφ_injective : Function.Injective φ := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [AdjoinRoot.mk_eq_zero, diophEllipticCurve_f_eq]
    have heval (i : Fin 3) : p.eval (α i) = 0 := by
      have hi := congrFun hx i
      simpa [φ, α, AdjoinRoot.liftAlgHom] using hi
    have hdvd0 : X - C (α 0) ∣ p := Polynomial.dvd_iff_isRoot.mpr (heval 0)
    obtain ⟨q₁, rfl⟩ := hdvd0
    have heval1 : q₁.eval (α 1) = 0 := by
      have h1 := heval 1
      rw [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at h1
      exact h1.resolve_left (fun h ↦ hinj.ne (by decide : (1 : Fin 3) ≠ 0) h)
    have hdvd1 : X - C (α 1) ∣ q₁ := Polynomial.dvd_iff_isRoot.mpr heval1
    obtain ⟨q₂, rfl⟩ := hdvd1
    have heval2 : q₂.eval (α 2) = 0 := by
      have h2 := heval 2
      rw [eval_mul, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C,
        mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero] at h2
      exact (h2.resolve_left (fun h ↦ hinj.ne (by decide : (2 : Fin 3) ≠ 0) h)).resolve_left
        (fun h ↦ hinj.ne (by decide : (2 : Fin 3) ≠ 1) h)
    obtain ⟨q₃, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr heval2
    refine ⟨q₃, ?_⟩
    dsimp [α]
    simp only [diophRoots_zero, diophRoots_one, diophRoots_two, map_neg, map_mul]
    ring
  have _ : FiniteDimensional F E.toAffine.A :=
    (AdjoinRoot.powerBasis E.toAffine.f_ne_zero).finite
  have hfinrank : Module.finrank F E.toAffine.A = Module.finrank F (Fin 3 → F) := by
    rw [(AdjoinRoot.powerBasis E.toAffine.f_ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      E.toAffine.natDegree_f, Module.finrank_fin_fun]
  have hbij : Function.Bijective φ :=
    ⟨hφ_injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank
      (f := φ.toLinearMap)).mp hφ_injective⟩
  exact AlgEquiv.ofBijective φ hbij

@[simp]
theorem diophEllipticCurveAlgEquivPi_mk {F : Type*} [Field F] {a₀ b₀ c₀ r : F}
    (hr : r ≠ 0) (ha : a₀ ≠ 0) (hb : b₀ ≠ 0) (hc : c₀ ≠ 0)
    (hab : a₀ ≠ b₀) (hbc : b₀ ≠ c₀) (hac : a₀ ≠ c₀) (p : F[X]) (i : Fin 3) :
    diophEllipticCurveAlgEquivPi hr ha hb hc hab hbc hac
        (AdjoinRoot.mk (diophEllipticCurve a₀ b₀ c₀ r).toAffine.f p) i =
      p.eval (diophRoots a₀ b₀ c₀ r i) := by
  simp [diophEllipticCurveAlgEquivPi]

/-- Induced group isomorphism on square classes
$E.M = E.A^\times / (E.A^\times)^2 \simeq (F^\times / (F^\times)^2)^3$. -/
noncomputable def diophEllipticCurveMEquivPi {F : Type*} [Field F] {a₀ b₀ c₀ r : F}
    (hr : r ≠ 0) (ha : a₀ ≠ 0) (hb : b₀ ≠ 0) (hc : c₀ ≠ 0)
    (hab : a₀ ≠ b₀) (hbc : b₀ ≠ c₀) (hac : a₀ ≠ c₀) :
    (diophEllipticCurve a₀ b₀ c₀ r).toAffine.M ≃*
      (Fin 3 → Fˣ ⧸ (powMonoidHom 2 : Fˣ →* Fˣ).range) :=
  (QuotientGroup.congrRangePowMonoidHom
    (Units.mapEquiv (diophEllipticCurveAlgEquivPi hr ha hb hc hab hbc hac).toMulEquiv) 2).trans
    (Units.modPowPiEquiv (fun _ : Fin 3 ↦ F) 2)

@[simp]
theorem diophEllipticCurveMEquivPi_mk {F : Type*} [Field F] {a₀ b₀ c₀ r : F}
    (hr : r ≠ 0) (ha : a₀ ≠ 0) (hb : b₀ ≠ 0) (hc : c₀ ≠ 0)
    (hab : a₀ ≠ b₀) (hbc : b₀ ≠ c₀) (hac : a₀ ≠ c₀)
    (u : (diophEllipticCurve a₀ b₀ c₀ r).toAffine.Aˣ) (i : Fin 3) :
    diophEllipticCurveMEquivPi hr ha hb hc hab hbc hac (QuotientGroup.mk u) i =
      QuotientGroup.mk
        (MulEquiv.piUnits
          (Units.map (diophEllipticCurveAlgEquivPi hr ha hb hc hab hbc hac).toMonoidHom u) i) := by
  simp [diophEllipticCurveMEquivPi]
  rfl

private theorem natCard_units_quotient_sq_eq_two {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) :
    Nat.card (Fˣ ⧸ (powMonoidHom 2 : Fˣ →* Fˣ).range) = 2 := by
  let sqHom : Fˣ →* Fˣ := powMonoidHom 2
  have hker : sqHom.ker = Subgroup.closure {(-1 : Fˣ)} := by
    ext u
    rw [MonoidHom.mem_ker, powMonoidHom_apply, Units.ext_iff, Units.val_pow_eq_pow_val,
      Units.val_one, sq_eq_one_iff]
    constructor
    · rintro (hu | hu)
      · have : u = 1 := Units.ext hu; subst this; exact one_mem _
      · have : u = -1 := Units.ext hu; subst this; exact Subgroup.subset_closure rfl
    · intro hu
      rw [Subgroup.mem_closure_singleton] at hu
      obtain ⟨n, rfl⟩ := hu
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · left; simp [← two_mul, zpow_mul]
      · right; simp [zpow_add, zpow_mul]
  have hker_card : Nat.card sqHom.ker = 2 := by
    have h2 : (-1 : Fˣ) ≠ 1 := by
      rw [ne_eq, Units.ext_iff, Units.val_neg, Units.val_one, neg_eq_iff_add_eq_zero,
        one_add_one_eq_two]
      exact Ring.two_ne_zero hchar
    have heq : (sqHom.ker : Set Fˣ) = {1, -1} := by
      ext u
      rw [SetLike.mem_coe, MonoidHom.mem_ker, powMonoidHom_apply, Units.ext_iff,
        Units.val_pow_eq_pow_val, Units.val_one, sq_eq_one_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, Units.ext_iff, Units.ext_iff]
      simp only [Units.val_one, Units.val_neg]
    change (sqHom.ker : Set Fˣ).ncard = 2
    rw [heq, Set.ncard_pair h2.symm]
  have e : Fˣ ⧸ sqHom.ker ≃* sqHom.range := QuotientGroup.quotientKerEquivRange sqHom
  have hcard1 := Subgroup.card_eq_card_quotient_mul_card_subgroup sqHom.ker
  have hcard2 := Subgroup.card_eq_card_quotient_mul_card_subgroup sqHom.range
  rw [Nat.card_congr e.toEquiv, hker_card] at hcard1
  have hpos : 0 < Nat.card sqHom.range := Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_right hpos (hcard2.symm.trans (hcard1.trans (mul_comm _ _)))

private theorem normM_eq_prod_diophEllipticCurveMEquivPi {F : Type*} [Field F] {a₀ b₀ c₀ r : F}
    (hr : r ≠ 0) (ha : a₀ ≠ 0) (hb : b₀ ≠ 0) (hc : c₀ ≠ 0)
    (hab : a₀ ≠ b₀) (hbc : b₀ ≠ c₀) (hac : a₀ ≠ c₀)
    (m : (diophEllipticCurve a₀ b₀ c₀ r).toAffine.M) :
    (diophEllipticCurve a₀ b₀ c₀ r).toAffine.normM m =
      ∏ i : Fin 3, diophEllipticCurveMEquivPi hr ha hb hc hab hbc hac m i := by
  let eA := diophEllipticCurveAlgEquivPi hr ha hb hc hab hbc hac
  let eM := diophEllipticCurveMEquivPi hr ha hb hc hab hbc hac
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m
  rw [WeierstrassCurve.Affine.normM_mk, Fin.prod_univ_three,
    diophEllipticCurveMEquivPi_mk, diophEllipticCurveMEquivPi_mk, diophEllipticCurveMEquivPi_mk,
    ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  congr 1
  ext
  have hnorm_id (x : F) : Algebra.norm F x = x := by simp
  rw [Units.coe_map, ← Algebra.norm_eq_of_algEquiv eA,
    TauCeti.Algebra.norm_pi, Fin.prod_univ_three, hnorm_id, hnorm_id, hnorm_id]
  rfl

private theorem natCard_ker_normM_eq_four {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) {a₀ b₀ c₀ r : F} (hr : r ≠ 0)
    (ha : a₀ ≠ 0) (hb : b₀ ≠ 0) (hc : c₀ ≠ 0)
    (hab : a₀ ≠ b₀) (hbc : b₀ ≠ c₀) (hac : a₀ ≠ c₀) :
    Nat.card (WeierstrassCurve.Affine.normM
      (W := (diophEllipticCurve a₀ b₀ c₀ r).toAffine)).ker = 4 := by
  let E := diophEllipticCurve a₀ b₀ c₀ r
  let eM := diophEllipticCurveMEquivPi hr ha hb hc hab hbc hac
  let Q := Fˣ ⧸ (powMonoidHom 2 : Fˣ →* Fˣ).range
  have hQ_card : Nat.card Q = 2 := natCard_units_quotient_sq_eq_two hchar
  have hM_card : Nat.card E.toAffine.M = 8 := by
    rw [Nat.card_congr eM.toEquiv, Nat.card_pi, Fin.prod_univ_three, hQ_card]
    norm_num
  have hnorm_surj : Function.Surjective (WeierstrassCurve.Affine.normM (W := E.toAffine)) := by
    intro q
    refine ⟨eM.symm ![q, 1, 1], ?_⟩
    rw [normM_eq_prod_diophEllipticCurveMEquivPi hr ha hb hc hab hbc hac, eM.apply_symm_apply]
    simp [Fin.prod_univ_three]
  have _ : Finite E.toAffine.M := Nat.finite_of_card_ne_zero (by omega)
  have _ : Finite Q := Nat.finite_of_card_ne_zero (by omega)
  have eQ : E.toAffine.M ⧸ (WeierstrassCurve.Affine.normM (W := E.toAffine)).ker ≃* Q :=
    QuotientGroup.quotientKerEquivOfSurjective _ hnorm_surj
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (WeierstrassCurve.Affine.normM (W := E.toAffine)).ker
  rw [hM_card, Nat.card_congr eQ.toEquiv, hQ_card] at hmul
  omega

/-- Over a finite field $F$ of odd characteristic, the $2$-descent homomorphism $\mu$ maps
$E(F)$ onto $\ker(\mathrm{normM})$. -/
theorem diophEllipticCurve_range_μ_eq_ker_normM {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {a₀ b₀ c₀ r : F} (hr : r ≠ 0)
    (ha : a₀ ≠ 0) (hb : b₀ ≠ 0) (hc : c₀ ≠ 0)
    (hab : a₀ ≠ b₀) (hbc : b₀ ≠ c₀) (hac : a₀ ≠ c₀) :
    let E := diophEllipticCurve a₀ b₀ c₀ r
    let _ : E.IsElliptic := diophEllipticCurve_isElliptic hchar hr ha hb hc hab hbc hac
    (WeierstrassCurve.Affine.μ (W := E.toAffine)).range =
      (WeierstrassCurve.Affine.normM (W := E.toAffine)).ker := by
  intro E _
  let _ : E.toAffine.IsElliptic := ‹E.IsElliptic›
  have hker_norm_card := natCard_ker_normM_eq_four hchar hr ha hb hc hab hbc hac
  have _ : Finite E.toAffine.M :=
    Finite.of_equiv _ (diophEllipticCurveMEquivPi hr ha hb hc hab hbc hac).toEquiv.symm
  have _ : Finite {xy : F × F // E.toAffine.Equation xy.1 xy.2} := inferInstance
  have _ : Finite (WithZero {xy : F × F // E.toAffine.Equation xy.1 xy.2}) :=
    (inferInstance : Finite (Option {xy : F × F // E.toAffine.Equation xy.1 xy.2}))
  have _ : Finite E.toAffine.Point := Finite.of_equiv _ E.toAffine.pointEquiv.symm
  have _ : Finite (Multiplicative E.toAffine.Point) := (inferInstance : Finite E.toAffine.Point)
  have hrange_μ_card : Nat.card (WeierstrassCurve.Affine.μ (W := E.toAffine)).range = 4 := by
    let φ₂ : E.toAffine.Point →+ E.toAffine.Point := nsmulAddMonoidHom 2
    have h2tor : Nat.card φ₂.ker = 4 :=
      diophEllipticCurve_card_twoTorsion hchar hr ha hb hc hab hbc hac
    have e2 : E.toAffine.Point ⧸ φ₂.ker ≃+ φ₂.range :=
      QuotientAddGroup.quotientKerEquivRange φ₂
    have hpt_mul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ₂.ker
    rw [Nat.card_congr e2.toEquiv, h2tor] at hpt_mul
    have hrange2_mul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ₂.range
    have hker_μ : (WeierstrassCurve.Affine.μ (W := E.toAffine)).ker = φ₂.range.toSubgroup :=
      WeierstrassCurve.Affine.ker_μ_eq
    have eμ : Multiplicative E.toAffine.Point ⧸
        (WeierstrassCurve.Affine.μ (W := E.toAffine)).ker ≃*
        (WeierstrassCurve.Affine.μ (W := E.toAffine)).range :=
      QuotientGroup.quotientKerEquivRange _
    have eQM : (E.toAffine.Point ⧸ φ₂.range) ≃
        (Multiplicative E.toAffine.Point ⧸ φ₂.range.toSubgroup) :=
      { toFun := Quotient.lift (fun P ↦ QuotientGroup.mk (Multiplicative.ofAdd P)) fun P Q hPQ ↦ by
          change (QuotientAddGroup.leftRel φ₂.range) P Q at hPQ
          rw [QuotientGroup.eq]
          rw [QuotientAddGroup.leftRel_apply] at hPQ
          simpa [ofAdd_add, ofAdd_neg] using hPQ
        invFun := Quotient.lift (fun P ↦ QuotientAddGroup.mk (Multiplicative.toAdd P))
          fun P Q hPQ ↦ by
            change (QuotientGroup.leftRel φ₂.range.toSubgroup) P Q at hPQ
            rw [QuotientAddGroup.eq]
            rw [QuotientGroup.leftRel_apply] at hPQ
            simpa [toAdd_mul, toAdd_inv] using hPQ
        left_inv := Quotient.ind fun _ ↦ rfl
        right_inv := Quotient.ind fun _ ↦ rfl }
    have hquot_card_eq :
        Nat.card (Multiplicative E.toAffine.Point ⧸
          (WeierstrassCurve.Affine.μ (W := E.toAffine)).ker) =
        Nat.card (E.toAffine.Point ⧸ φ₂.range) := by
      rw [hker_μ]
      exact (Nat.card_congr eQM).symm
    rw [← Nat.card_congr eμ.toEquiv, hquot_card_eq]
    have hpos : 0 < Nat.card φ₂.range := Nat.card_pos
    nlinarith
  exact Subgroup.eq_of_le_of_card_ge WeierstrassCurve.Affine.range_μ_le_ker_normM (by omega)

/-! ### Shifted-Coset $2$-Descent Characterization -/

/-- The target square class in $E.M$ corresponding under `diophEllipticCurveMEquivPi` to the
square classes of $(b_0 c_0, a_0 c_0, a_0 b_0)$. -/
noncomputable def diophTargetClass {F : Type*} [Field F] {a₀ b₀ c₀ r : F}
    (hr : r ≠ 0) (ha : a₀ ≠ 0) (hb : b₀ ≠ 0) (hc : c₀ ≠ 0)
    (hab : a₀ ≠ b₀) (hbc : b₀ ≠ c₀) (hac : a₀ ≠ c₀) :
    (diophEllipticCurve a₀ b₀ c₀ r).toAffine.M :=
  (diophEllipticCurveMEquivPi hr ha hb hc hab hbc hac).symm
    ![QuotientGroup.mk (Units.mk0 (b₀ * c₀) (mul_ne_zero hb hc)),
      QuotientGroup.mk (Units.mk0 (a₀ * c₀) (mul_ne_zero ha hc)),
      QuotientGroup.mk (Units.mk0 (a₀ * b₀) (mul_ne_zero ha hb))]

@[simp]
theorem diophEllipticCurveMEquivPi_diophTargetClass {F : Type*} [Field F] {a₀ b₀ c₀ r : F}
    (hr : r ≠ 0) (ha : a₀ ≠ 0) (hb : b₀ ≠ 0) (hc : c₀ ≠ 0)
    (hab : a₀ ≠ b₀) (hbc : b₀ ≠ c₀) (hac : a₀ ≠ c₀) :
    diophEllipticCurveMEquivPi hr ha hb hc hab hbc hac
        (diophTargetClass hr ha hb hc hab hbc hac) =
      ![QuotientGroup.mk (Units.mk0 (b₀ * c₀) (mul_ne_zero hb hc)),
        QuotientGroup.mk (Units.mk0 (a₀ * c₀) (mul_ne_zero ha hc)),
        QuotientGroup.mk (Units.mk0 (a₀ * b₀) (mul_ne_zero ha hb))] :=
  (diophEllipticCurveMEquivPi hr ha hb hc hab hbc hac).apply_symm_apply _

/-- `diophTargetClass` always lies in $\ker(\mathrm{normM})$, because the product of its
three components is $(a_0 b_0 c_0)^2$. -/
theorem diophTargetClass_mem_ker_normM {F : Type*} [Field F] {a₀ b₀ c₀ r : F}
    (hr : r ≠ 0) (ha : a₀ ≠ 0) (hb : b₀ ≠ 0) (hc : c₀ ≠ 0)
    (hab : a₀ ≠ b₀) (hbc : b₀ ≠ c₀) (hac : a₀ ≠ c₀) :
    diophTargetClass hr ha hb hc hab hbc hac ∈
      (WeierstrassCurve.Affine.normM (W := (diophEllipticCurve a₀ b₀ c₀ r).toAffine)).ker := by
  rw [MonoidHom.mem_ker, normM_eq_prod_diophEllipticCurveMEquivPi hr ha hb hc hab hbc hac,
    diophEllipticCurveMEquivPi_diophTargetClass, Fin.prod_univ_three]
  let v : Fin 3 → Fˣ ⧸ (powMonoidHom 2 : Fˣ →* Fˣ).range :=
    ![QuotientGroup.mk (Units.mk0 (b₀ * c₀) (mul_ne_zero hb hc)),
      QuotientGroup.mk (Units.mk0 (a₀ * c₀) (mul_ne_zero ha hc)),
      QuotientGroup.mk (Units.mk0 (a₀ * b₀) (mul_ne_zero ha hb))]
  have h0 : v 0 = QuotientGroup.mk (Units.mk0 (b₀ * c₀) (mul_ne_zero hb hc)) := rfl
  have h1 : v 1 = QuotientGroup.mk (Units.mk0 (a₀ * c₀) (mul_ne_zero ha hc)) := rfl
  have h2 : v 2 = QuotientGroup.mk (Units.mk0 (a₀ * b₀) (mul_ne_zero ha hb)) := rfl
  change v 0 * v 1 * v 2 = 1
  rw [h0, h1, h2, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
  refine ⟨Units.mk0 (a₀ * b₀ * c₀) (mul_ne_zero (mul_ne_zero ha hb) hc), ?_⟩
  apply Units.ext
  change (a₀ * b₀ * c₀) ^ 2 = (b₀ * c₀ * (a₀ * c₀)) * (a₀ * b₀)
  ring

private theorem diophEllipticCurveMEquivPi_μX_component {F : Type*} [Field F]
    (hchar : ringChar F ≠ 2) {a₀ b₀ c₀ r : F} (hr : r ≠ 0)
    (ha : a₀ ≠ 0) (hb : b₀ ≠ 0) (hc : c₀ ≠ 0)
    (hab : a₀ ≠ b₀) (hbc : b₀ ≠ c₀) (hac : a₀ ≠ c₀) (X : F) (i : Fin 3) :
    let E := diophEllipticCurve a₀ b₀ c₀ r
    let _ : E.IsElliptic := diophEllipticCurve_isElliptic hchar hr ha hb hc hab hbc hac
    let cof : Fin 3 → F := ![b₀ * c₀, a₀ * c₀, a₀ * b₀]
    let lin : Fin 3 → F := ![a₀, b₀, c₀]
    let d : F := X / (a₀ * b₀ * c₀)
    (hlin : lin i * d + r ≠ 0) →
    diophEllipticCurveMEquivPi hr ha hb hc hab hbc hac (E.toAffine.μX X) i =
      QuotientGroup.mk (Units.mk0 (cof i * (lin i * d + r)) (mul_ne_zero (by
        fin_cases i <;> simp [cof, ha, hb, hc]) hlin)) := by
  intro E _ cof lin d hlin
  let eA := diophEllipticCurveAlgEquivPi hr ha hb hc hab hbc hac
  have habc : a₀ * b₀ * c₀ ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  have hX_sub (j : Fin 3) : X - diophRoots a₀ b₀ c₀ r j = cof j * (lin j * d + r) := by
    fin_cases j <;> simp [cof, lin, d, diophRoots] <;> field_simp [habc]
  have hX_ne_αi : X ≠ diophRoots a₀ b₀ c₀ r i := by
    intro hEq
    apply hlin
    have h0 : cof i * (lin i * d + r) = 0 := by rw [← hX_sub i, hEq, sub_self]
    have hcof : cof i ≠ 0 := by fin_cases i <;> simp [cof, ha, hb, hc]
    exact (mul_eq_zero.mp h0).resolve_left hcof
  rcases eq_or_ne (E.toAffine.f.eval X) 0 with hf0 | hfne
  · have hμX : E.toAffine.μX X =
        (WeierstrassCurve.Affine.isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hf0).unit :=
      E.toAffine.μX_of_eval_f_eq_zero hf0
    rw [hμX, diophEllipticCurveMEquivPi_mk]
    congr 1
    ext
    change eA ((WeierstrassCurve.Affine.isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hf0).unit :
      E.toAffine.A) i = cof i * (lin i * d + r)
    rw [IsUnit.unit_spec, diophEllipticCurveAlgEquivPi_mk,
      eval_add, eval_sub, eval_C, eval_X]
    have hfCof_i : (E.toAffine.fCofactor X).eval (diophRoots a₀ b₀ c₀ r i) = 0 := by
      have hmul := congrArg (fun p : F[X] ↦ p.eval (diophRoots a₀ b₀ c₀ r i))
        (E.toAffine.f_eq_mul_of_eval_eq_zero hf0)
      rw [diophEllipticCurve_eval_f_diophRoots, eval_mul, eval_sub, eval_X, eval_C] at hmul
      exact (mul_eq_zero.mp hmul.symm).resolve_right (sub_ne_zero.mpr hX_ne_αi.symm)
    rw [hfCof_i, add_zero, hX_sub i]
  · have hμX : E.toAffine.μX X =
        (WeierstrassCurve.Affine.isUnit_mk_sub_X_of_eval_f_ne_zero hfne).unit :=
      E.toAffine.μX_of_eval_f_ne_zero hfne
    rw [hμX, diophEllipticCurveMEquivPi_mk]
    congr 1
    ext
    change eA ((WeierstrassCurve.Affine.isUnit_mk_sub_X_of_eval_f_ne_zero hfne).unit :
      E.toAffine.A) i = cof i * (lin i * d + r)
    rw [IsUnit.unit_spec, diophEllipticCurveAlgEquivPi_mk]
    simp only [eval_sub, eval_C, eval_X, hX_sub i]

/-- **Shifted-coset $2$-descent (forward direction)**: if $(a_0, b_0, c_0)$ is a $D(r)$ triple with
pairwise distinct nonzero coordinates and $P = (X, Y) \in E(F)$ satisfies $\mu(P) =
\mathrm{diophTargetClass}$, then $d = X / (a_0 b_0 c_0)$ extends $(a_0, b_0, c_0)$ to a $D(r)$
quadruple $(a_0, b_0, c_0, d)$. -/
theorem isDrTuple_four_of_fin_snoc_and_μ_eq {F : Type*} [Field F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {a₀ b₀ c₀ r X Y : F} (hr : r ≠ 0)
    (ha : a₀ ≠ 0) (hb : b₀ ≠ 0) (hc : c₀ ≠ 0)
    (hab : a₀ ≠ b₀) (hbc : b₀ ≠ c₀) (hac : a₀ ≠ c₀)
    (htriple : IsDrTuple r ![a₀, b₀, c₀])
    (hP : (diophEllipticCurve a₀ b₀ c₀ r).toAffine.Nonsingular X Y)
    (hμ :
      let E := diophEllipticCurve a₀ b₀ c₀ r
      let _ : E.IsElliptic := diophEllipticCurve_isElliptic hchar hr ha hb hc hab hbc hac
      WeierstrassCurve.Affine.μ (.ofAdd (.some X Y hP)) =
        diophTargetClass hr ha hb hc hab hbc hac) :
    IsDrTuple r ![a₀, b₀, c₀, X / (a₀ * b₀ * c₀)] := by
  let E := diophEllipticCurve a₀ b₀ c₀ r
  let _ : E.IsElliptic := diophEllipticCurve_isElliptic hchar hr ha hb hc hab hbc hac
  let _ : E.toAffine.IsElliptic := ‹E.IsElliptic›
  let cof : Fin 3 → F := ![b₀ * c₀, a₀ * c₀, a₀ * b₀]
  let lin : Fin 3 → F := ![a₀, b₀, c₀]
  set d : F := X / (a₀ * b₀ * c₀)
  have hsq_lin (i : Fin 3) : IsSquare (lin i * d + r) := by
    by_cases hlin : lin i * d + r = 0
    · rw [hlin]; exact IsSquare.zero
    · have hcomp := congrFun (congrArg (diophEllipticCurveMEquivPi hr ha hb hc hab hbc hac) hμ) i
      rw [WeierstrassCurve.Affine.μ_apply, WeierstrassCurve.Affine.μ₀_some,
        diophEllipticCurveMEquivPi_μX_component hchar hr ha hb hc hab hbc hac X i hlin,
        diophEllipticCurveMEquivPi_diophTargetClass] at hcomp
      have hcof_eq : (![QuotientGroup.mk (Units.mk0 (b₀ * c₀) (mul_ne_zero hb hc)),
          QuotientGroup.mk (Units.mk0 (a₀ * c₀) (mul_ne_zero ha hc)),
          QuotientGroup.mk (Units.mk0 (a₀ * b₀) (mul_ne_zero ha hb))] :
            Fin 3 → Fˣ ⧸ (powMonoidHom 2 : Fˣ →* Fˣ).range) i =
          QuotientGroup.mk (Units.mk0 (cof i) (by fin_cases i <;> simp [cof, ha, hb, hc])) := by
        fin_cases i <;> rfl
      rw [hcof_eq, QuotientGroup.eq] at hcomp
      obtain ⟨v, hv⟩ := hcomp
      rw [powMonoidHom_apply, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_mul,
        Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0] at hv
      change (v : F) ^ 2 = (cof i * (lin i * d + r))⁻¹ * cof i at hv
      have hcof_ne : cof i ≠ 0 := by fin_cases i <;> simp [cof, ha, hb, hc]
      refine ⟨((v⁻¹ : Fˣ) : F), ?_⟩
      rw [← sq, Units.val_inv_eq_inv_val, inv_pow, hv, mul_inv, inv_inv, mul_right_comm,
        mul_inv_cancel₀ hcof_ne, one_mul]
  rw [isDrTuple_three_iff] at htriple
  rw [isDrTuple_four_iff]
  refine ⟨htriple.1, htriple.2.1, ?_, htriple.2.2, ?_, ?_⟩
  · simpa [lin] using hsq_lin 0
  · simpa [lin] using hsq_lin 1
  · simpa [lin] using hsq_lin 2

/-- **Shifted-coset $2$-descent (converse on the non-torsion locus)**: if $(a_0, b_0, c_0, d)$ is a
$D(r)$ quadruple with $a_0, b_0, c_0$ distinct and nonzero and
$(a_0 d + r)(b_0 d + r)(c_0 d + r) \ne 0$, then for $X = a_0 b_0 c_0 d$ there exist two distinct
nonzero $y$-coordinates $Y$ and $-Y$ giving points $(X, Y) \in E(F)$ with
$\mu(X, Y) = \mathrm{diophTargetClass}$. -/
theorem exists_some_μ_eq_diophTargetClass_of_isDrTuple {F : Type*} [Field F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {a₀ b₀ c₀ r d : F} (hr : r ≠ 0)
    (ha : a₀ ≠ 0) (hb : b₀ ≠ 0) (hc : c₀ ≠ 0)
    (hab : a₀ ≠ b₀) (hbc : b₀ ≠ c₀) (hac : a₀ ≠ c₀)
    (hquad : IsDrTuple r ![a₀, b₀, c₀, d])
    (hnz : (a₀ * d + r) * (b₀ * d + r) * (c₀ * d + r) ≠ 0) :
    ∃ Y : F, Y ≠ 0 ∧ Y ≠ -Y ∧
      ∃ hP : (diophEllipticCurve a₀ b₀ c₀ r).toAffine.Nonsingular (a₀ * b₀ * c₀ * d) Y,
        let E := diophEllipticCurve a₀ b₀ c₀ r
        let _ : E.IsElliptic := diophEllipticCurve_isElliptic hchar hr ha hb hc hab hbc hac
        WeierstrassCurve.Affine.μ (.ofAdd (.some (a₀ * b₀ * c₀ * d) Y hP)) =
          diophTargetClass hr ha hb hc hab hbc hac := by
  let E := diophEllipticCurve a₀ b₀ c₀ r
  let _ : E.IsElliptic := diophEllipticCurve_isElliptic hchar hr ha hb hc hab hbc hac
  let _ : E.toAffine.IsElliptic := ‹E.IsElliptic›
  rw [isDrTuple_four_iff] at hquad
  obtain ⟨_, _, ⟨wa, hwa⟩, _, ⟨wb, hwb⟩, ⟨wc, hwc⟩⟩ := hquad
  change a₀ * d + r = wa * wa at hwa
  change b₀ * d + r = wb * wb at hwb
  change c₀ * d + r = wc * wc at hwc
  set Y : F := a₀ * b₀ * c₀ * (wa * wb * wc)
  have heq : E.toAffine.Equation (a₀ * b₀ * c₀ * d) Y := by
    rw [E.toAffine.equation_iff_eval_f_eq_sq, diophEllipticCurve_eval_f_mul, hwa, hwb, hwc]
    dsimp [Y]
    ring
  have hP : E.toAffine.Nonsingular (a₀ * b₀ * c₀ * d) Y :=
    E.toAffine.equation_iff_nonsingular.mp heq
  have hY_ne : Y ≠ 0 := by
    intro hY0
    apply hnz
    have hY2 : Y ^ 2 = 0 := by rw [hY0]; ring
    rw [← (E.toAffine.equation_iff_eval_f_eq_sq _ _).mp heq, diophEllipticCurve_eval_f_mul,
      mul_eq_zero] at hY2
    exact hY2.resolve_left (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero ha hb) hc))
  have hY_neg : Y ≠ -Y := by
    intro hneg
    have h2Y : (2 : F) * Y = 0 := by linear_combination hneg
    exact (mul_ne_zero (Ring.two_ne_zero hchar) hY_ne) h2Y
  refine ⟨Y, hY_ne, hY_neg, hP, ?_⟩
  apply (diophEllipticCurveMEquivPi hr ha hb hc hab hbc hac).injective
  ext i
  rw [WeierstrassCurve.Affine.μ_apply, WeierstrassCurve.Affine.μ₀_some]
  have habc : a₀ * b₀ * c₀ ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  have hd_eq : a₀ * b₀ * c₀ * d / (a₀ * b₀ * c₀) = d := mul_div_cancel_left₀ d habc
  have hlin0 : a₀ * d + r ≠ 0 := fun h0 ↦ hnz (by simp [h0])
  have hlin1 : b₀ * d + r ≠ 0 := fun h0 ↦ hnz (by simp [h0])
  have hlin2 : c₀ * d + r ≠ 0 := fun h0 ↦ hnz (by simp [h0])
  rw [diophEllipticCurveMEquivPi_μX_component hchar hr ha hb hc hab hbc hac
    (a₀ * b₀ * c₀ * d) i (by rw [hd_eq]; fin_cases i <;> simp [hlin0, hlin1, hlin2]),
    diophEllipticCurveMEquivPi_diophTargetClass]
  simp only [hd_eq]
  fin_cases i
  · change QuotientGroup.mk (Units.mk0 (b₀ * c₀ * (a₀ * d + r)) _) =
      QuotientGroup.mk (Units.mk0 (b₀ * c₀) _)
    rw [QuotientGroup.eq]
    have hwa_ne : wa ≠ 0 := fun h0 ↦ hlin0 (by rw [hwa, h0, zero_mul])
    refine ⟨(Units.mk0 wa hwa_ne)⁻¹, ?_⟩
    rw [powMonoidHom_apply, inv_pow, eq_inv_mul_iff_mul_eq, mul_inv_eq_iff_eq_mul]
    apply Units.ext
    change b₀ * c₀ * (a₀ * d + r) = b₀ * c₀ * wa ^ 2
    rw [hwa]; ring
  · change QuotientGroup.mk (Units.mk0 (a₀ * c₀ * (b₀ * d + r)) _) =
      QuotientGroup.mk (Units.mk0 (a₀ * c₀) _)
    rw [QuotientGroup.eq]
    have hwb_ne : wb ≠ 0 := fun h0 ↦ hlin1 (by rw [hwb, h0, zero_mul])
    refine ⟨(Units.mk0 wb hwb_ne)⁻¹, ?_⟩
    rw [powMonoidHom_apply, inv_pow, eq_inv_mul_iff_mul_eq, mul_inv_eq_iff_eq_mul]
    apply Units.ext
    change a₀ * c₀ * (b₀ * d + r) = a₀ * c₀ * wb ^ 2
    rw [hwb]; ring
  · change QuotientGroup.mk (Units.mk0 (a₀ * b₀ * (c₀ * d + r)) _) =
      QuotientGroup.mk (Units.mk0 (a₀ * b₀) _)
    rw [QuotientGroup.eq]
    have hwc_ne : wc ≠ 0 := fun h0 ↦ hlin2 (by rw [hwc, h0, zero_mul])
    refine ⟨(Units.mk0 wc hwc_ne)⁻¹, ?_⟩
    rw [powMonoidHom_apply, inv_pow, eq_inv_mul_iff_mul_eq, mul_inv_eq_iff_eq_mul]
    apply Units.ext
    change a₀ * b₀ * (c₀ * d + r) = a₀ * b₀ * wc ^ 2
    rw [hwc]; ring

/-! ### Fiber Cardinality Bounds (Equation (6.2)) and $1/64 + O(p^{-1/2})$ Asymptotics -/

private theorem card_fiber_μ_eq_div_four {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {a₀ b₀ c₀ r : F} (hr : r ≠ 0)
    (ha : a₀ ≠ 0) (hb : b₀ ≠ 0) (hc : c₀ ≠ 0)
    (hab : a₀ ≠ b₀) (hbc : b₀ ≠ c₀) (hac : a₀ ≠ c₀) :
    let E := diophEllipticCurve a₀ b₀ c₀ r
    let _ : E.IsElliptic := diophEllipticCurve_isElliptic hchar hr ha hb hc hab hbc hac
    4 * Nat.card {P : E.toAffine.Point //
        WeierstrassCurve.Affine.μ (.ofAdd P) = diophTargetClass hr ha hb hc hab hbc hac} =
      Nat.card E.toAffine.Point := by
  intro E _
  let _ : E.toAffine.IsElliptic := ‹E.IsElliptic›
  have hrange := diophEllipticCurve_range_μ_eq_ker_normM hchar hr ha hb hc hab hbc hac
  have hmem_range : diophTargetClass hr ha hb hc hab hbc hac ∈
      (WeierstrassCurve.Affine.μ (W := E.toAffine)).range := by
    rw [hrange]
    exact diophTargetClass_mem_ker_normM hr ha hb hc hab hbc hac
  obtain ⟨P₀', hP₀'⟩ := hmem_range
  obtain ⟨P₀, rfl⟩ := Multiplicative.ofAdd.surjective P₀'
  have _ : Finite {xy : F × F // E.toAffine.Equation xy.1 xy.2} := inferInstance
  have _ : Finite (WithZero {xy : F × F // E.toAffine.Equation xy.1 xy.2}) :=
    (inferInstance : Finite (Option {xy : F × F // E.toAffine.Equation xy.1 xy.2}))
  have _ : Finite E.toAffine.Point := Finite.of_equiv _ E.toAffine.pointEquiv.symm
  have _ : Finite (Multiplicative E.toAffine.Point) := (inferInstance : Finite E.toAffine.Point)
  have eFib : {P : E.toAffine.Point //
        WeierstrassCurve.Affine.μ (.ofAdd P) = diophTargetClass hr ha hb hc hab hbc hac} ≃
      (WeierstrassCurve.Affine.μ (W := E.toAffine)).ker :=
    { toFun P := ⟨Multiplicative.ofAdd (P.1 - P₀), by
        rw [MonoidHom.mem_ker, sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv, P.2, hP₀',
          mul_inv_cancel]⟩
      invFun K := ⟨Multiplicative.toAdd K.1 + P₀, by
        rw [ofAdd_add, ofAdd_toAdd, map_mul, MonoidHom.mem_ker.mp K.2, one_mul, hP₀']⟩
      left_inv P := Subtype.ext (sub_add_cancel P.1 P₀)
      right_inv K := Subtype.ext (by simp) }
  have eQuot : Multiplicative E.toAffine.Point ⧸
      (WeierstrassCurve.Affine.μ (W := E.toAffine)).ker ≃*
      (WeierstrassCurve.Affine.μ (W := E.toAffine)).range :=
    QuotientGroup.quotientKerEquivRange _
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (WeierstrassCurve.Affine.μ (W := E.toAffine)).ker
  have hrange_card : Nat.card (WeierstrassCurve.Affine.μ (W := E.toAffine)).range = 4 := by
    rw [hrange]
    exact natCard_ker_normM_eq_four hchar hr ha hb hc hab hbc hac
  rw [Nat.card_congr eFib, ← hrange_card, ← Nat.card_congr eQuot.toEquiv]
  exact hmul.symm

/-- Over a finite field $F$ of odd characteristic, for $r \ne 0$ and pairwise distinct nonzero
$(a_0, b_0, c_0) \in \mathrm{Dioph}_3^r(F)$,
$$\frac{|F|}{8} - \frac{\sqrt{|F|}}{4} - 1 \le
  \#\{d \in F : (a_0, b_0, c_0, d) \in \mathrm{Dioph}_4^r(F)\} \le
  \frac{|F|}{8} + \frac{\sqrt{|F|}}{4} + \frac{25}{8}.$$ -/
theorem card_drTuple_four_fiber_bounds {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) {a₀ b₀ c₀ r : F} (hr : r ≠ 0)
    (ha : a₀ ≠ 0) (hb : b₀ ≠ 0) (hc : c₀ ≠ 0)
    (hab : a₀ ≠ b₀) (hbc : b₀ ≠ c₀) (hac : a₀ ≠ c₀)
    (htriple : IsDrTuple r ![a₀, b₀, c₀]) :
    (Nat.card F : ℝ) / 8 - Real.sqrt (Nat.card F : ℝ) / 4 - 1 ≤
        (Nat.card {d : F | IsDrTuple r ![a₀, b₀, c₀, d]} : ℝ) ∧
      (Nat.card {d : F | IsDrTuple r ![a₀, b₀, c₀, d]} : ℝ) ≤
        (Nat.card F : ℝ) / 8 + Real.sqrt (Nat.card F : ℝ) / 4 + 25 / 8 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let E := diophEllipticCurve a₀ b₀ c₀ r
  let _ : E.IsElliptic := diophEllipticCurve_isElliptic hchar hr ha hb hc hab hbc hac
  let _ : E.toAffine.IsElliptic := ‹E.IsElliptic›
  let Fib := {P : E.toAffine.Point //
    WeierstrassCurve.Affine.μ (.ofAdd P) = diophTargetClass hr ha hb hc hab hbc hac}
  have _ : Finite {xy : F × F // E.toAffine.Equation xy.1 xy.2} := inferInstance
  have _ : Finite (WithZero {xy : F × F // E.toAffine.Equation xy.1 xy.2}) :=
    (inferInstance : Finite (Option {xy : F × F // E.toAffine.Equation xy.1 xy.2}))
  have _ : Finite E.toAffine.Point := Finite.of_equiv _ E.toAffine.pointEquiv.symm
  have _ : Finite Fib := Subtype.finite
  let _ : Fintype Fib := Fintype.ofFinite Fib
  have hfib_mul : 4 * Nat.card Fib = Nat.card E.toAffine.Point :=
    card_fiber_μ_eq_div_four hchar hr ha hb hc hab hbc hac
  have hasse := E.hasse_bound
  set q : ℝ := (Nat.card F : ℝ)
  set N : ℝ := (Nat.card E.toAffine.Point : ℝ)
  have hq_nonneg : 0 ≤ q := Nat.cast_nonneg _
  have hasse_real : (N - (q + 1)) ^ 2 ≤ 4 * q := by
    dsimp [N, q]
    exact_mod_cast hasse
  have hN_bounds : q + 1 - 2 * Real.sqrt q ≤ N ∧ N ≤ q + 1 + 2 * Real.sqrt q := by
    have habs_sq : |N - (q + 1)| ^ 2 ≤ (2 * Real.sqrt q) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hq_nonneg]
      linarith
    have habs : |N - (q + 1)| ≤ 2 * Real.sqrt q :=
      (abs_le_of_sq_le_sq' habs_sq (by positivity)).2
    rw [abs_le] at habs
    constructor <;> linarith
  have hfib_real : 4 * (Nat.card Fib : ℝ) = N := by
    dsimp [N]
    exact_mod_cast hfib_mul
  set Sd : Finset F := Finset.univ.filter fun d : F ↦ IsDrTuple r ![a₀, b₀, c₀, d]
  have hSd_card : Nat.card {d : F | IsDrTuple r ![a₀, b₀, c₀, d]} = Sd.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    congr 1; ext d; simp [Sd]
  rw [hSd_card]
  have habc : a₀ * b₀ * c₀ ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  let Sd' : Finset F := Sd.filter fun d : F ↦ (a₀ * d + r) * (b₀ * d + r) * (c₀ * d + r) ≠ 0
  let Sd0 : Finset F := Sd.filter fun d : F ↦ (a₀ * d + r) * (b₀ * d + r) * (c₀ * d + r) = 0
  have hSd_split : Sd.card = Sd'.card + Sd0.card := by
    have hunion : Sd = Sd' ∪ Sd0 := by
      ext d; simp only [Sd', Sd0, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint Sd' Sd0 :=
      Finset.disjoint_filter.mpr fun _ _ hne h0 ↦ hne h0
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hSd0_le : Sd0.card ≤ 3 := by
    have hsub : Sd0 ⊆ {-r / a₀, -r / b₀, -r / c₀} := by
      intro d hd
      have h0 := (Finset.mem_filter.mp hd).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases mul_eq_zero.mp h0 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · left; exact eq_div_of_mul_eq ha (by linear_combination h1)
        · right; left; exact eq_div_of_mul_eq hb (by linear_combination h2)
      · right; right; exact eq_div_of_mul_eq hc (by linear_combination h3)
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
  have hSd'_inj : 2 * Sd'.card ≤ Nat.card Fib := by
    let g : Sd' × Bool → Fib := fun p ↦
      let hquad : IsDrTuple r ![a₀, b₀, c₀, p.1.1] :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp p.1.2).1).2
      let hnz : (a₀ * p.1.1 + r) * (b₀ * p.1.1 + r) * (c₀ * p.1.1 + r) ≠ 0 :=
        (Finset.mem_filter.mp p.1.2).2
      let ex := exists_some_μ_eq_diophTargetClass_of_isDrTuple hchar hr ha hb hc hab hbc hac
        hquad hnz
      let Y := Classical.choose ex
      let hspec := Classical.choose_spec ex
      let hP := Classical.choose hspec.2.2
      let hμ := Classical.choose_spec hspec.2.2
      let hns_neg : E.toAffine.Nonsingular (a₀ * b₀ * c₀ * p.1.1) (-Y) := by
        rw [← E.toAffine.negY_of_isCharNeTwoNF]
        exact (E.toAffine.nonsingular_neg _ _).mpr hP
      match p.2 with
      | true => ⟨WeierstrassCurve.Affine.Point.some (a₀ * b₀ * c₀ * p.1.1) Y hP, hμ⟩
      | false => ⟨WeierstrassCurve.Affine.Point.some (a₀ * b₀ * c₀ * p.1.1) (-Y) hns_neg, by
          have hnegP :
              WeierstrassCurve.Affine.Point.some (a₀ * b₀ * c₀ * p.1.1) (-Y) hns_neg =
              -(WeierstrassCurve.Affine.Point.some (a₀ * b₀ * c₀ * p.1.1) Y hP) := by
            rw [WeierstrassCurve.Affine.Point.neg_some]
            congr 1
            exact (E.toAffine.negY_of_isCharNeTwoNF _ _).symm
          rw [hnegP, ofAdd_neg, map_inv, hμ]
          exact WeierstrassCurve.Affine.M.inv_eq_self _⟩
    have hg_inj : Function.Injective g := by
      intro ⟨⟨d₁, hd₁⟩, b₁⟩ ⟨⟨d₂, hd₂⟩, b₂⟩ hgeq
      have hpt := congrArg Subtype.val hgeq
      have hd_eq : d₁ = d₂ := by
        have hx : a₀ * b₀ * c₀ * d₁ = a₀ * b₀ * c₀ * d₂ := by
          cases b₁ <;> cases b₂ <;>
            exact ((WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hpt).1
        exact mul_left_cancel₀ habc hx
      subst hd_eq
      have hb_eq : b₁ = b₂ := by
        have hneY := (Classical.choose_spec (exists_some_μ_eq_diophTargetClass_of_isDrTuple
          hchar hr ha hb hc hab hbc hac
          (Finset.mem_filter.mp (Finset.mem_filter.mp hd₁).1).2
          (Finset.mem_filter.mp hd₁).2)).2.1
        cases b₁ <;> cases b₂
        · rfl
        · exact absurd ((WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hpt).2.symm hneY
        · exact absurd ((WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hpt).2 hneY
        · rfl
      subst hb_eq; rfl
    have hle := Nat.card_le_card_of_injective g hg_inj
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, mul_comm,
      ← Nat.card_eq_fintype_card] at hle
    exact hle
  let FibNz : Finset Fib := Finset.univ.filter fun P : Fib ↦ P.1 ≠ 0
  have hFibNz_ge : Nat.card Fib ≤ FibNz.card + 1 := by
    let Fib0 : Finset Fib := Finset.univ.filter fun P : Fib ↦ P.1 = 0
    have huniv_sub : (Finset.univ : Finset Fib) ⊆ FibNz ∪ Fib0 := by
      intro P _
      by_cases h0 : P.1 = 0
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
    have hzero_le : Fib0.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun P₁ hP₁ P₂ hP₂ ↦ ?_
      rw [Finset.mem_filter] at hP₁ hP₂
      exact Subtype.ext (hP₁.2.trans hP₂.2.symm)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact ((Finset.card_le_card huniv_sub).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_left hzero_le _)
  let proj : Fib → F := fun P ↦ match P.1 with
    | 0 => 0
    | .some X _ _ => X / (a₀ * b₀ * c₀)
  have hproj_mem : ∀ P ∈ FibNz, proj P ∈ Sd := by
    intro P hP
    have hne : P.1 ≠ 0 := (Finset.mem_filter.mp hP).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    cases hP1 : P.1 with
    | zero => exact absurd hP1 hne
    | some X Y hns =>
      have hμP := P.2
      rw [hP1] at hμP
      simpa [proj, hP1] using
        isDrTuple_four_of_fin_snoc_and_μ_eq hchar hr ha hb hc hab hbc hac htriple hns hμP
  have hfiber_le : ∀ d ∈ Sd, (FibNz.filter fun P : Fib ↦ proj P = d).card ≤ 2 := by
    intro d _
    let X₀ : F := a₀ * b₀ * c₀ * d
    let cand : Finset Fib := Finset.univ.filter fun P : Fib ↦
      ∃ Y : F, ∃ hns : E.toAffine.Nonsingular X₀ Y, P.1 = .some X₀ Y hns
    have hsub : FibNz.filter (fun P : Fib ↦ proj P = d) ⊆ cand := by
      intro P hP
      rw [Finset.mem_filter] at hP ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hne : P.1 ≠ 0 := (Finset.mem_filter.mp hP.1).2
      cases hP1 : P.1 with
      | zero => exact absurd hP1 hne
      | some X Y hns =>
        have hd_eq : X / (a₀ * b₀ * c₀) = d := by simpa [proj, hP1] using hP.2
        have hX_eq : X = X₀ := ((div_eq_iff habc).mp hd_eq).trans (mul_comm _ _)
        subst hX_eq
        exact ⟨Y, hns, rfl⟩
    have hY_quad : ∀ P ∈ cand,
        ∃ Y : F, Y ^ 2 = E.toAffine.f.eval X₀ ∧
          ∃ hns : E.toAffine.Nonsingular X₀ Y, P.1 = .some X₀ Y hns := by
      intro P hP
      obtain ⟨Y, hns, hP1⟩ := (Finset.mem_filter.mp hP).2
      exact ⟨Y, ((E.toAffine.equation_iff_eval_f_eq_sq X₀ Y).mp hns.1).symm, hns, hP1⟩
    have hcand_le : cand.card ≤ 2 := by
      rcases cand.eq_empty_or_nonempty with hempty | ⟨P₁, hP₁⟩
      · rw [hempty]; simp
      · obtain ⟨Y₁, hY₁, hns₁, hP₁_eq⟩ := hY_quad P₁ hP₁
        have hns_neg : E.toAffine.Nonsingular X₀ (-Y₁) := by
          rw [← E.toAffine.negY_of_isCharNeTwoNF]
          exact (E.toAffine.nonsingular_neg X₀ Y₁).mpr hns₁
        have hsub2 : cand ⊆ {P₁, ⟨.some X₀ (-Y₁) hns_neg, by
              have hnegP :
                  WeierstrassCurve.Affine.Point.some X₀ (-Y₁) hns_neg =
                  -(WeierstrassCurve.Affine.Point.some X₀ Y₁ hns₁) := by
                rw [WeierstrassCurve.Affine.Point.neg_some]
                congr 1
                exact (E.toAffine.negY_of_isCharNeTwoNF _ _).symm
              have hμ₁ := P₁.2
              rw [hP₁_eq] at hμ₁
              rw [hnegP, ofAdd_neg, map_inv, hμ₁]
              exact WeierstrassCurve.Affine.M.inv_eq_self _⟩} := by
          intro P hP
          obtain ⟨Y, hY, hns, hP_eq⟩ := hY_quad P hP
          have hsq : Y = Y₁ ∨ Y = -Y₁ := sq_eq_sq_iff_eq_or_eq_neg.mp (hY.trans hY₁.symm)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hsq with rfl | rfl
          · left; exact Subtype.ext (hP_eq.trans hP₁_eq.symm)
          · right; exact Subtype.ext hP_eq
        exact (Finset.card_le_card hsub2).trans (Finset.card_insert_le _ _)
    exact (Finset.card_le_card hsub).trans hcand_le
  have hFibNz_le : FibNz.card ≤ 2 * Sd.card := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := proj) (s := FibNz) (t := Sd) hproj_mem
    rw [hsum]
    calc ∑ d ∈ Sd, (FibNz.filter fun P : Fib ↦ proj P = d).card
        ≤ ∑ _ ∈ Sd, 2 := Finset.sum_le_sum hfiber_le
      _ = 2 * Sd.card := by simp [mul_comm]
  have hSd_real : (Sd.card : ℝ) = (Sd'.card : ℝ) + (Sd0.card : ℝ) := by exact_mod_cast hSd_split
  have hSd0_real : (Sd0.card : ℝ) ≤ 3 := by exact_mod_cast hSd0_le
  have hSd'_real : 2 * (Sd'.card : ℝ) ≤ (Nat.card Fib : ℝ) := by exact_mod_cast hSd'_inj
  have hFibNz_real : (Nat.card Fib : ℝ) ≤ 2 * (Sd.card : ℝ) + 1 := by
    have : Nat.card Fib ≤ 2 * Sd.card + 1 := hFibNz_ge.trans (Nat.add_le_add_right hFibNz_le 1)
    exact_mod_cast this
  constructor <;> linarith

private theorem card_bad_triple_locus_le {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    (Finset.univ.filter fun a : Fin 3 → F ↦
      a 0 = 0 ∨ a 1 = 0 ∨ a 2 = 0 ∨ a 0 = a 1 ∨ a 1 = a 2 ∨ a 0 = a 2).card ≤
      6 * Fintype.card F ^ 2 := by
  let q : ℕ := Fintype.card F
  have hslice (P : (Fin 3 → F) → Prop) [DecidablePred P] (f : F × F → Fin 3 → F)
      (g : (Fin 3 → F) → F × F) (hf : ∀ p, P (f p))
      (hleft : ∀ a, P a → f (g a) = a) (hright : ∀ p, g (f p) = p) :
      (Finset.univ.filter P).card = q ^ 2 := by
    let e : {a : Fin 3 → F // a ∈ Finset.univ.filter P} ≃ F × F :=
      { toFun x := g x.1
        invFun p := ⟨f p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf p⟩⟩
        left_inv x := Subtype.ext (hleft x.1 (Finset.mem_filter.mp x.2).2)
        right_inv p := hright p }
    rw [← Fintype.card_coe]
    exact (Fintype.card_congr e).trans (by simp [q, sq])
  let S₀ : Finset (Fin 3 → F) := Finset.univ.filter fun a ↦ a 0 = 0
  let S₁ : Finset (Fin 3 → F) := Finset.univ.filter fun a ↦ a 1 = 0
  let S₂ : Finset (Fin 3 → F) := Finset.univ.filter fun a ↦ a 2 = 0
  let S₀₁ : Finset (Fin 3 → F) := Finset.univ.filter fun a ↦ a 0 = a 1
  let S₁₂ : Finset (Fin 3 → F) := Finset.univ.filter fun a ↦ a 1 = a 2
  let S₀₂ : Finset (Fin 3 → F) := Finset.univ.filter fun a ↦ a 0 = a 2
  have hsub : (Finset.univ.filter fun a : Fin 3 → F ↦
      a 0 = 0 ∨ a 1 = 0 ∨ a 2 = 0 ∨ a 0 = a 1 ∨ a 1 = a 2 ∨ a 0 = a 2) ⊆
      S₀ ∪ (S₁ ∪ (S₂ ∪ (S₀₁ ∪ (S₁₂ ∪ S₀₂)))) := by
    intro a ha
    rcases (Finset.mem_filter.mp ha).2 with h | h | h | h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))))
  have hc0 : S₀.card = q ^ 2 := hslice _ (fun p ↦ ![0, p.1, p.2]) (fun a ↦ (a 1, a 2))
    (fun _ ↦ rfl) (fun a ha ↦ by ext i; fin_cases i <;> simp [ha]) (fun _ ↦ rfl)
  have hc1 : S₁.card = q ^ 2 := hslice _ (fun p ↦ ![p.1, 0, p.2]) (fun a ↦ (a 0, a 2))
    (fun _ ↦ rfl) (fun a ha ↦ by ext i; fin_cases i <;> simp [ha]) (fun _ ↦ rfl)
  have hc2 : S₂.card = q ^ 2 := hslice _ (fun p ↦ ![p.1, p.2, 0]) (fun a ↦ (a 0, a 1))
    (fun _ ↦ rfl) (fun a ha ↦ by ext i; fin_cases i <;> simp [ha]) (fun _ ↦ rfl)
  have hc01 : S₀₁.card = q ^ 2 := hslice _ (fun p ↦ ![p.1, p.1, p.2]) (fun a ↦ (a 0, a 2))
    (fun _ ↦ rfl) (fun a ha ↦ by ext i; fin_cases i <;> simp [ha]) (fun _ ↦ rfl)
  have hc12 : S₁₂.card = q ^ 2 := hslice _ (fun p ↦ ![p.1, p.2, p.2]) (fun a ↦ (a 0, a 1))
    (fun _ ↦ rfl) (fun a ha ↦ by ext i; fin_cases i <;> simp [ha]) (fun _ ↦ rfl)
  have hc02 : S₀₂.card = q ^ 2 := hslice _ (fun p ↦ ![p.1, p.2, p.1]) (fun a ↦ (a 0, a 1))
    (fun _ ↦ rfl) (fun a ha ↦ by ext i; fin_cases i <;> simp [ha]) (fun _ ↦ rfl)
  calc (Finset.univ.filter fun a : Fin 3 → F ↦
        a 0 = 0 ∨ a 1 = 0 ∨ a 2 = 0 ∨ a 0 = a 1 ∨ a 1 = a 2 ∨ a 0 = a 2).card
      ≤ (S₀ ∪ (S₁ ∪ (S₂ ∪ (S₀₁ ∪ (S₁₂ ∪ S₀₂))))).card := Finset.card_le_card hsub
    _ ≤ S₀.card + (S₁.card + (S₂.card + (S₀₁.card + (S₁₂.card + S₀₂.card)))) :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
              ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
                (Finset.card_union_le _ _) _)) _)) _)) _)
    _ = 6 * q ^ 2 := by rw [hc0, hc1, hc2, hc01, hc12, hc02]; ring

/-- **Elliptic-curve $2$-descent finite-field bound for $m = 4$**: over a finite field $F$ of odd
characteristic, for any $r \ne 0$,
$$|\mathrm{dioph}_4^r(F) - 1 / 64| \le 10 / \sqrt{|F|}.$$ -/
theorem abs_diophFin_four_sub_inv_sixty_four_le_via_elliptic {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) {r : F} (hr : r ≠ 0) :
    |diophFin F 4 r - 1 / 64| ≤ 10 / Real.sqrt (Nat.card F : ℝ) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hq3_nat : 3 ≤ Nat.card F := by
    obtain ⟨n, _, hn⟩ := FiniteField.card F (ringChar F)
    have hcard : Nat.card F = ringChar F ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card, hn]
    have hle : ringChar F ≤ Nat.card F := by rw [hcard]; exact Nat.le_self_pow n.ne_zero _
    have hne0 : ringChar F ≠ 0 := fun h0 ↦
      Nat.card_pos.ne' (by rw [hcard, h0, zero_pow n.ne_zero])
    have hne1 : ringChar F ≠ 1 := CharP.ringChar_ne_one
    omega
  set q : ℝ := (Nat.card F : ℝ)
  have hq3 : (3 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr hq3_nat
  have hq_pos : 0 < q := by linarith
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt q := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_pos : 0 < Real.sqrt q := by linarith
  have hsqrt_le_q : Real.sqrt q ≤ q := by
    calc Real.sqrt q = Real.sqrt q * 1 := (mul_one _).symm
      _ ≤ Real.sqrt q * Real.sqrt q := mul_le_mul_of_nonneg_left hsqrt_ge1 hsqrt_pos.le
      _ = q := Real.mul_self_sqrt hq_pos.le
  let T₄ : Finset (Fin 4 → F) := Finset.univ.filter (IsDrTuple r)
  let T₃ : Finset (Fin 3 → F) := Finset.univ.filter (IsDrTuple r)
  let fib : (Fin 3 → F) → Finset F := fun a ↦ Finset.univ.filter fun d : F ↦
    IsDrTuple r ![a 0, a 1, a 2, d]
  have hT₄_sum : T₄.card = ∑ a ∈ T₃, (fib a).card := by
    let proj₃ : (Fin 4 → F) → (Fin 3 → F) := fun b ↦ ![b 0, b 1, b 2]
    have hmaps : ∀ b ∈ T₄, proj₃ b ∈ T₃ := by
      intro b hb
      rw [Finset.mem_filter] at hb ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [isDrTuple_three_iff]
      rw [isDrTuple_four_iff] at hb
      exact ⟨hb.2.1, hb.2.2.1, hb.2.2.2.2.1⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.card_bij (fun b _ ↦ b 3) (fun b hb ↦ ?_) (fun b₁ hb₁ b₂ hb₂ h3 ↦ ?_)
      (fun d hd ↦ ?_)
    · have hb4 : IsDrTuple r b := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
      have hb_eq : proj₃ b = a := (Finset.mem_filter.mp hb).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hsnoc : ![a 0, a 1, a 2, b 3] = b := by
        ext i; fin_cases i
        · exact (congrFun hb_eq 0).symm
        · exact (congrFun hb_eq 1).symm
        · exact (congrFun hb_eq 2).symm
        · rfl
      rwa [hsnoc]
    · have h1 : proj₃ b₁ = a := (Finset.mem_filter.mp hb₁).2
      have h2 : proj₃ b₂ = a := (Finset.mem_filter.mp hb₂).2
      ext i; fin_cases i
      · exact (congrFun h1 0).trans (congrFun h2 0).symm
      · exact (congrFun h1 1).trans (congrFun h2 1).symm
      · exact (congrFun h1 2).trans (congrFun h2 2).symm
      · exact h3
    · refine ⟨![a 0, a 1, a 2, d], ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩, ?_⟩
      ext i; fin_cases i <;> rfl
  let badPred : (Fin 3 → F) → Prop := fun a ↦
    a 0 = 0 ∨ a 1 = 0 ∨ a 2 = 0 ∨ a 0 = a 1 ∨ a 1 = a 2 ∨ a 0 = a 2
  let S₀F : Finset (Fin 3 → F) := T₃.filter fun a ↦ ¬ badPred a
  let Bad₃ : Finset (Fin 3 → F) := T₃.filter badPred
  have hBad₃_le : (Bad₃.card : ℝ) ≤ 6 * q ^ 2 := by
    have hle : Bad₃.card ≤ (Finset.univ.filter badPred).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    have h2 := hle.trans card_bad_triple_locus_le
    rw [← Nat.card_eq_fintype_card] at h2
    dsimp [q]
    exact_mod_cast h2
  have hfib_le_q (a : Fin 3 → F) : ((fib a).card : ℝ) ≤ q := by
    have hle : (fib a).card ≤ Fintype.card F := Finset.card_le_univ _
    rw [← Nat.card_eq_fintype_card] at hle
    dsimp [q]
    exact_mod_cast hle
  have hfib_good (a : Fin 3 → F) (ha : a ∈ S₀F) :
      q / 8 - Real.sqrt q / 4 - 1 ≤ ((fib a).card : ℝ) ∧
        ((fib a).card : ℝ) ≤ q / 8 + Real.sqrt q / 4 + 25 / 8 := by
    have ha' := Finset.mem_filter.mp ha
    have ha3 : IsDrTuple r a := (Finset.mem_filter.mp ha'.1).2
    have hgood := ha'.2
    simp only [badPred, not_or] at hgood
    obtain ⟨ha0, ha1, ha2, ha01, ha12, ha02⟩ := hgood
    have ha3' : IsDrTuple r ![a 0, a 1, a 2] := by
      convert ha3 using 1; ext i; fin_cases i <;> rfl
    have hbounds := card_drTuple_four_fiber_bounds hchar hr ha0 ha1 ha2 ha01 ha12 ha02 ha3'
    have hcard_eq : Nat.card {d : F | IsDrTuple r ![a 0, a 1, a 2, d]} = (fib a).card := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
      congr 1; ext d; simp [fib]
    rw [hcard_eq] at hbounds
    exact hbounds
  have hsum_diff :
      ∑ a ∈ T₃, (((fib a).card : ℝ) - q / 8) =
        (∑ a ∈ S₀F, (((fib a).card : ℝ) - q / 8)) +
          ∑ a ∈ Bad₃, (((fib a).card : ℝ) - q / 8) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not T₃ badPred _).symm
  have hS₀_card_le : (S₀F.card : ℝ) ≤ q ^ 3 := by
    have hle : S₀F.card ≤ Fintype.card (Fin 3 → F) := Finset.card_le_univ _
    rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card] at hle
    dsimp [q]
    exact_mod_cast hle
  have hsum_good_upper :
      (∑ a ∈ S₀F, (((fib a).card : ℝ) - q / 8)) ≤ (Real.sqrt q / 4 + 25 / 8) * q ^ 3 := by
    calc (∑ a ∈ S₀F, (((fib a).card : ℝ) - q / 8))
        ≤ ∑ _ ∈ S₀F, (Real.sqrt q / 4 + 25 / 8) := Finset.sum_le_sum fun a ha ↦ by
          linarith [(hfib_good a ha).2]
      _ = (S₀F.card : ℝ) * (Real.sqrt q / 4 + 25 / 8) := by simp [mul_add]
      _ ≤ q ^ 3 * (Real.sqrt q / 4 + 25 / 8) :=
          mul_le_mul_of_nonneg_right hS₀_card_le (by positivity)
      _ = (Real.sqrt q / 4 + 25 / 8) * q ^ 3 := by ring
  have hsum_good_lower :
      -(Real.sqrt q / 4 + 1) * q ^ 3 ≤ ∑ a ∈ S₀F, (((fib a).card : ℝ) - q / 8) := by
    have hneg : -(Real.sqrt q / 4 + 1) ≤ 0 := by linarith
    calc -(Real.sqrt q / 4 + 1) * q ^ 3
        = q ^ 3 * (-(Real.sqrt q / 4 + 1)) := by ring
      _ ≤ (S₀F.card : ℝ) * (-(Real.sqrt q / 4 + 1)) :=
          mul_le_mul_of_nonpos_right hS₀_card_le hneg
      _ = ∑ _ ∈ S₀F, (-(Real.sqrt q / 4 + 1)) := by simp; ring
      _ ≤ ∑ a ∈ S₀F, (((fib a).card : ℝ) - q / 8) := Finset.sum_le_sum fun a ha ↦ by
          linarith [(hfib_good a ha).1]
  have hsum_bad_upper :
      (∑ a ∈ Bad₃, (((fib a).card : ℝ) - q / 8)) ≤ 6 * q ^ 3 := by
    calc (∑ a ∈ Bad₃, (((fib a).card : ℝ) - q / 8))
        ≤ ∑ _ ∈ Bad₃, q := Finset.sum_le_sum fun a _ ↦ by
          linarith [hfib_le_q a]
      _ = (Bad₃.card : ℝ) * q := by simp
      _ ≤ (6 * q ^ 2) * q := mul_le_mul_of_nonneg_right hBad₃_le hq_pos.le
      _ = 6 * q ^ 3 := by ring
  have hsum_bad_lower :
      -q ^ 3 ≤ ∑ a ∈ Bad₃, (((fib a).card : ℝ) - q / 8) := by
    have hneg : -q / 8 ≤ 0 := by linarith
    calc -q ^ 3
        = (6 * q ^ 2) * (-q / 8) - (1 / 4) * q ^ 3 := by ring
      _ ≤ (6 * q ^ 2) * (-q / 8) := by nlinarith [pow_pos hq_pos 3]
      _ ≤ (Bad₃.card : ℝ) * (-q / 8) := mul_le_mul_of_nonpos_right hBad₃_le hneg
      _ = ∑ _ ∈ Bad₃, (-q / 8) := by simp
      _ ≤ ∑ a ∈ Bad₃, (((fib a).card : ℝ) - q / 8) := Finset.sum_le_sum fun a _ ↦ by
          have : (0 : ℝ) ≤ ((fib a).card : ℝ) := Nat.cast_nonneg _
          linarith
  have hT₃_dens : diophFin F 3 r = (T₃.card : ℝ) / q ^ 3 := by
    rw [diophFin_eq_card_filter, ← Nat.card_eq_fintype_card]
  have hT₄_dens : diophFin F 4 r = (T₄.card : ℝ) / q ^ 4 := by
    rw [diophFin_eq_card_filter, ← Nat.card_eq_fintype_card]
  have h3_bound := abs_diophFin_three_sub_one_div_eight_le hchar hr
  rw [hT₃_dens, abs_le] at h3_bound
  have hT₄_real : (T₄.card : ℝ) =
      (∑ a ∈ T₃, (((fib a).card : ℝ) - q / 8)) + (T₃.card : ℝ) * (q / 8) := by
    have h1 : (T₄.card : ℝ) = ∑ a ∈ T₃, ((fib a).card : ℝ) := by exact_mod_cast hT₄_sum
    rw [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hq4_pos : 0 < q ^ 4 := pow_pos hq_pos 4
  have habs3 : |(T₃.card : ℝ) / q ^ 3 - 1 / 8| ≤ 3 / q :=
    abs_le.mpr ⟨by linarith [h3_bound.1], by linarith [h3_bound.2]⟩
  have h3_term :
      |((T₃.card : ℝ) * (q / 8)) / q ^ 4 - 1 / 64| ≤ (3 / 8) / Real.sqrt q := by
    have hid : ((T₃.card : ℝ) * (q / 8)) / q ^ 4 - 1 / 64 =
        (((T₃.card : ℝ) / q ^ 3) - 1 / 8) * (1 / 8) := by
      field_simp [hq_pos.ne']; ring
    rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    calc |(T₃.card : ℝ) / q ^ 3 - 1 / 8| * (1 / 8)
        ≤ (3 / q) * (1 / 8) := by linarith
      _ = (3 / 8) / q := by ring
      _ ≤ (3 / 8) / Real.sqrt q :=
          div_le_div_of_nonneg_left (by norm_num) hsqrt_pos hsqrt_le_q
  have hfib_term :
      |(∑ a ∈ T₃, (((fib a).card : ℝ) - q / 8)) / q ^ 4| ≤ (75 / 8) / Real.sqrt q := by
    rw [abs_div, abs_of_pos hq4_pos, div_le_div_iff₀ hq4_pos hsqrt_pos]
    have hq4_eq : q ^ 4 = q * q ^ 3 := by ring
    have habs_sum : |∑ a ∈ T₃, (((fib a).card : ℝ) - q / 8)| ≤
        (Real.sqrt q / 4 + 25 / 8) * q ^ 3 + 6 * q ^ 3 := by
      rw [abs_le]
      constructor
      · have h1 : -((Real.sqrt q / 4 + 25 / 8) * q ^ 3 + 6 * q ^ 3) ≤
            -(Real.sqrt q / 4 + 1) * q ^ 3 + (-q ^ 3) := by nlinarith [pow_pos hq_pos 3]
        linarith
      · linarith
    calc |∑ a ∈ T₃, (((fib a).card : ℝ) - q / 8)| * Real.sqrt q
        ≤ ((Real.sqrt q / 4 + 25 / 8) * q ^ 3 + 6 * q ^ 3) * Real.sqrt q :=
            mul_le_mul_of_nonneg_right habs_sum hsqrt_pos.le
      _ = (Real.sqrt q * Real.sqrt q / 4 + (73 / 8) * Real.sqrt q) * q ^ 3 := by ring
      _ = (q / 4 + (73 / 8) * Real.sqrt q) * q ^ 3 := by rw [Real.mul_self_sqrt hq_pos.le]
      _ ≤ (q / 4 + (73 / 8) * q) * q ^ 3 := by gcongr
      _ = (75 / 8) * q ^ 4 := by rw [hq4_eq]; ring
  rw [hT₄_dens, hT₄_real, add_div]
  have hsplit_abs :
      (∑ a ∈ T₃, (((fib a).card : ℝ) - q / 8)) / q ^ 4 +
          ((T₃.card : ℝ) * (q / 8)) / q ^ 4 - 1 / 64 =
        (∑ a ∈ T₃, (((fib a).card : ℝ) - q / 8)) / q ^ 4 +
          (((T₃.card : ℝ) * (q / 8)) / q ^ 4 - 1 / 64) := by ring
  rw [hsplit_abs]
  calc |(∑ a ∈ T₃, (((fib a).card : ℝ) - q / 8)) / q ^ 4 +
          (((T₃.card : ℝ) * (q / 8)) / q ^ 4 - 1 / 64)|
      ≤ |(∑ a ∈ T₃, (((fib a).card : ℝ) - q / 8)) / q ^ 4| +
          |((T₃.card : ℝ) * (q / 8)) / q ^ 4 - 1 / 64| := abs_add_le _ _
    _ ≤ (75 / 8) / Real.sqrt q + (3 / 8) / Real.sqrt q := add_le_add hfib_term h3_term
    _ = (78 / 8) / Real.sqrt q := by ring
    _ ≤ 10 / Real.sqrt q := div_le_div_of_nonneg_right (by norm_num) hsqrt_pos.le

private theorem eventually_prime_gt_max_two_natAbs {r : ℤ} :
    ∀ᶠ p : {p : ℕ // p.Prime} in Filter.atTop, max 2 r.natAbs < p.1 := by
  have _ : Nonempty {p : ℕ // p.Prime} := ⟨⟨2, Nat.prime_two⟩⟩
  obtain ⟨p₀, hp₀_ge, hp₀_prime⟩ := Nat.exists_infinite_primes (max 2 r.natAbs + 1)
  exact Filter.eventually_atTop.mpr ⟨⟨p₀, hp₀_prime⟩, fun p hp ↦ by have : p₀ ≤ p.1 := hp; omega⟩

/-- For fixed nonzero $r \in \mathbb{Z}$,
$\mathrm{dioph}_4^r(\mathbb{Z}/p\mathbb{Z}) - 1/64 = O(p^{-1/2})$ along primes $p \to \infty$,
proved via `abs_diophFin_four_sub_inv_sixty_four_le_via_elliptic`. -/
theorem isBigO_diophFin_zmod_four_sub_inv_sixty_four {r : ℤ} (hr : r ≠ 0) :
    (fun p : {p : ℕ // p.Prime} ↦
      let _ : Fact p.1.Prime := ⟨p.2⟩
      diophFin (ZMod p.1) 4 (r : ZMod p.1) - 1 / 64) =O[Filter.atTop]
    (fun p : {p : ℕ // p.Prime} ↦ (p.1 : ℝ) ^ (-(1 / 2 : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound 10 ?_
  filter_upwards [eventually_prime_gt_max_two_natAbs (r := r)] with p hgt
  let _ : Fact p.1.Prime := ⟨p.2⟩
  have hp2 : p.1 ≠ 2 := by have := le_max_left 2 r.natAbs; omega
  have hpr : r.natAbs < p.1 := lt_of_le_of_lt (le_max_right 2 r.natAbs) hgt
  have hr_mod : (r : ZMod p.1) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun hdvd ↦ by
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr hr) (Int.natCast_dvd.mp hdvd); omega
  have hchar : ringChar (ZMod p.1) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hp_nonneg : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg p.1
  have hrpow : (p.1 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (p.1 : ℝ) := by
    rw [Real.rpow_neg hp_nonneg, ← Real.sqrt_eq_rpow, one_div]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hp_nonneg _), hrpow, mul_one_div]
  have hfin := abs_diophFin_four_sub_inv_sixty_four_le_via_elliptic hchar hr_mod
  rwa [Nat.card_zmod] at hfin

/-- For fixed nonzero $r \in \mathbb{Z}$, $\mathrm{dioph}_4^r(\mathbb{Z}_p) - 1/64 = O(p^{-1/2})$
along primes $p \to \infty$, proved via the elliptic-curve $2$-descent bound and
`abs_diophPadic_sub_diophFin_le 4`. -/
theorem isBigO_diophPadic_four_sub_inv_sixty_four {r : ℤ} (hr : r ≠ 0) :
    (fun p : {p : ℕ // p.Prime} ↦
      let _ : Fact p.1.Prime := ⟨p.2⟩
      diophPadic 4 p.1 (r : ℤ_[p.1]) - 1 / 64) =O[Filter.atTop]
    (fun p : {p : ℕ // p.Prime} ↦ (p.1 : ℝ) ^ (-(1 / 2 : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound 20 ?_
  filter_upwards [eventually_prime_gt_max_two_natAbs (r := r)] with p hgt
  let _ : Fact p.1.Prime := ⟨p.2⟩
  have hp2 : p.1 ≠ 2 := by have := le_max_left 2 r.natAbs; omega
  have hpr : r.natAbs < p.1 := lt_of_le_of_lt (le_max_right 2 r.natAbs) hgt
  have hto : PadicInt.toZMod (r : ℤ_[p.1]) ≠ 0 := by
    rw [map_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun hdvd ↦ by
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr hr) (Int.natCast_dvd.mp hdvd); omega
  have hchar : ringChar (ZMod p.1) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr p.2.pos
  have hsqrt_pos : 0 < Real.sqrt (p.1 : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) := Nat.one_le_cast.mpr p.2.one_le
  have hsqrt_le_p : Real.sqrt (p.1 : ℝ) ≤ (p.1 : ℝ) := by
    calc Real.sqrt (p.1 : ℝ) = Real.sqrt (p.1 : ℝ) * 1 := (mul_one _).symm
      _ ≤ Real.sqrt (p.1 : ℝ) * Real.sqrt (p.1 : ℝ) :=
          mul_le_mul_of_nonneg_left ((Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt hp1)) hsqrt_pos.le
      _ = (p.1 : ℝ) := Real.mul_self_sqrt hp_pos.le
  have hred := abs_diophPadic_sub_diophFin_le 4 hp2 hto
  rw [show ((4 : ℕ).choose 2 : ℝ) = 6 by rw [show (4 : ℕ).choose 2 = 6 by decide]; norm_num,
    map_intCast] at hred
  norm_num at hred
  have hred_sqrt :
      |diophPadic 4 p.1 (r : ℤ_[p.1]) - diophFin (ZMod p.1) 4 (r : ZMod p.1)| ≤
        10 / Real.sqrt (p.1 : ℝ) :=
    hred.trans (div_le_div_of_nonneg_left (by norm_num) hsqrt_pos hsqrt_le_p)
  have hfin := abs_diophFin_four_sub_inv_sixty_four_le_via_elliptic hchar hto
  rw [Nat.card_zmod, map_intCast] at hfin
  have hrpow : (p.1 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (p.1 : ℝ) := by
    rw [Real.rpow_neg hp_pos.le, ← Real.sqrt_eq_rpow, one_div]
  simp only [Real.norm_eq_abs, hrpow, abs_of_pos (div_pos one_pos hsqrt_pos), mul_one_div]
  calc |diophPadic 4 p.1 (r : ℤ_[p.1]) - 1 / 64|
      ≤ |diophPadic 4 p.1 (r : ℤ_[p.1]) - diophFin (ZMod p.1) 4 (r : ZMod p.1)| +
          |diophFin (ZMod p.1) 4 (r : ZMod p.1) - 1 / 64| := abs_sub_le _ _ _
    _ ≤ 10 / Real.sqrt (p.1 : ℝ) + 10 / Real.sqrt (p.1 : ℝ) := add_le_add hred_sqrt hfin
    _ = 20 / Real.sqrt (p.1 : ℝ) := by ring

/-! ### Explicit §6 Counterexamples on $\mathbb{Z}/11\mathbb{Z}$ and $\mathbb{Z}/13\mathbb{Z}$ -/

private theorem zmod11_quad_and_no_sqrt8 :
    IsDrTuple (1 : ZMod 11) ![1, 2, 4, 0] ∧
      (1 : ZMod 11) ≠ 0 ∧ (2 : ZMod 11) ≠ 0 ∧ (4 : ZMod 11) ≠ 0 ∧
      (1 : ZMod 11) ≠ 2 ∧ (2 : ZMod 11) ≠ 4 ∧ (1 : ZMod 11) ≠ 4 ∧
      ∀ w : ZMod 11, w ^ 2 ≠ 8 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  rw [isDrTuple_four_iff]
  exact ⟨⟨6, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩,
    ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩⟩

/-- Over $\mathbb{Z}/11\mathbb{Z}$ with $(a_0, b_0, c_0) = (1, 2, 4)$ and $r = 1$, $(1, 2, 4, 0)$
is a Diophantine quadruple, yet for $X = 0$ the points $(0, \pm 8)$ on `diophEllipticCurve 1 2 4 1`
(corresponding to $(0, \pm 1)$ on $y^2 = (x + 1)(2x + 1)(4x + 1)$) do not lie in
$2E(\mathbb{Z}/11\mathbb{Z})$ because $b_0 c_0 = 8$ is not a square in $\mathbb{Z}/11\mathbb{Z}$. -/
theorem zmod_eleven_one_two_four_zero_mem_drTuple_and_not_two_smul :
    have _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    IsDrTuple (1 : ZMod 11) ![1, 2, 4, 0] ∧
      (∃ hP8 : (diophEllipticCurve (1 : ZMod 11) 2 4 1).toAffine.Nonsingular 0 8,
        WeierstrassCurve.Affine.Point.some 0 8 hP8 ∉
          (nsmulAddMonoidHom
            (α := (diophEllipticCurve (1 : ZMod 11) 2 4 1).toAffine.Point) 2).range) ∧
      ∀ Y : ZMod 11,
        ∀ hP : (diophEllipticCurve (1 : ZMod 11) 2 4 1).toAffine.Nonsingular 0 Y,
          WeierstrassCurve.Affine.Point.some 0 Y hP ∉
            (nsmulAddMonoidHom
              (α := (diophEllipticCurve (1 : ZMod 11) 2 4 1).toAffine.Point) 2).range := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨hq, h1, h2, h4, h12, h24, h14, hno8⟩ := zmod11_quad_and_no_sqrt8
  let E := diophEllipticCurve (1 : ZMod 11) 2 4 1
  have hchar : ringChar (ZMod 11) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  let _ : E.IsElliptic :=
    diophEllipticCurve_isElliptic hchar h1 h1 h2 h4 h12 h24 h14
  let _ : E.toAffine.IsElliptic := ‹E.IsElliptic›
  have hall : ∀ Y : ZMod 11, ∀ hP : E.toAffine.Nonsingular 0 Y,
      WeierstrassCurve.Affine.Point.some 0 Y hP ∉
        (nsmulAddMonoidHom (α := E.toAffine.Point) 2).range := by
    intro Y hP ⟨Q, hQ⟩
    have hlin0 : (1 : ZMod 11) * (0 / (1 * 2 * 4)) + 1 ≠ 0 := by
      rw [zero_div, mul_zero, zero_add]; exact h1
    have hμ0 :
        WeierstrassCurve.Affine.μ (.ofAdd (WeierstrassCurve.Affine.Point.some 0 Y hP)) = 1 := by
      rw [← hQ, WeierstrassCurve.Affine.μ_apply, nsmulAddMonoidHom_apply]
      exact WeierstrassCurve.Affine.μ₀_two_nsmul Q
    have hcomp := congrFun
      (congrArg (diophEllipticCurveMEquivPi (F := ZMod 11) (a₀ := 1) (b₀ := 2) (c₀ := 4) (r := 1)
        h1 h1 h2 h4 h12 h24 h14) hμ0) 0
    rw [WeierstrassCurve.Affine.μ_apply, WeierstrassCurve.Affine.μ₀_some,
      diophEllipticCurveMEquivPi_μX_component hchar h1 h1 h2 h4 h12 h24 h14 0 0 hlin0,
      map_one, Pi.one_apply, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at hcomp
    obtain ⟨z, hz⟩ := hcomp
    have hz8 : (z : ZMod 11) ^ 2 = (8 : ZMod 11) := by
      have hz' : (z : ZMod 11) ^ 2 = (2 : ZMod 11) * 4 := by simpa [Units.val_mk0] using hz
      linear_combination hz'
    exact hno8 z hz8
  have heq8 : E.toAffine.Equation 0 8 := by
    rw [E.toAffine.equation_iff_eval_f_eq_sq, E.toAffine.eval_f]
    simp only [E, diophEllipticCurve_a₂, diophEllipticCurve_a₄, diophEllipticCurve_a₆]
    decide
  have hP8 : E.toAffine.Nonsingular 0 8 := by
    rw [E.toAffine.nonsingular_iff']
    refine ⟨heq8, Or.inr ?_⟩
    simp only [E, diophEllipticCurve_a₁, diophEllipticCurve_a₃]
    decide
  exact ⟨hq, ⟨hP8, hall 8 hP8⟩, hall⟩

/-- Over $\mathbb{Z}/13\mathbb{Z}$ with $(a_0, b_0, c_0) = (1, 3, 8)$ and $r = 1$, there are at
least $3$ extensions $d \in \{0, 3, 8\}$ making $(1, 3, 8, d)$ a Diophantine quadruple, whereas
$\frac{13}{8} + \frac{\sqrt{13}}{4} < 3$. -/
theorem zmod_thirteen_one_three_eight_card_gt_printed_upper :
    3 ≤ Nat.card {d : ZMod 13 | IsDrTuple (1 : ZMod 13) ![1, 3, 8, d]} ∧
      (13 : ℝ) / 8 + Real.sqrt 13 / 4 <
        (Nat.card {d : ZMod 13 | IsDrTuple (1 : ZMod 13) ![1, 3, 8, d]} : ℝ) := by
  classical
  have h0 : IsDrTuple (1 : ZMod 13) ![1, 3, 8, 0] := isDrTuple_four_iff.mpr
    ⟨⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩⟩
  have h3 : IsDrTuple (1 : ZMod 13) ![1, 3, 8, 3] := isDrTuple_four_iff.mpr
    ⟨⟨2, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨5, by decide⟩⟩
  have h8 : IsDrTuple (1 : ZMod 13) ![1, 3, 8, 8] := isDrTuple_four_iff.mpr
    ⟨⟨2, by decide⟩, ⟨3, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨5, by decide⟩, ⟨0, by decide⟩⟩
  have h3le : 3 ≤ Nat.card {d : ZMod 13 | IsDrTuple (1 : ZMod 13) ![1, 3, 8, d]} := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    refine (show ({0, 3, 8} : Finset (ZMod 13)).card = 3 by decide) ▸ Finset.card_le_card ?_
    rintro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Set.mem_toFinset, Set.mem_ofPred_eq]; rcases hd with rfl | rfl | rfl <;> assumption
  have hsqrt_lt : Real.sqrt 13 < 4 := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3le_real : (3 : ℝ) ≤
      (Nat.card {d : ZMod 13 | IsDrTuple (1 : ZMod 13) ![1, 3, 8, d]} : ℝ) := by
    exact_mod_cast h3le
  exact ⟨h3le, by linarith⟩

end EllipticDescent

end Papers.arxiv_1902_09048

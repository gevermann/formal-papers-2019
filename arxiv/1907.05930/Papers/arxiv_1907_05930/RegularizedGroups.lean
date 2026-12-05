module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Amouch, Otmane Benchiheb, "On
   recurrent sets of operators", arXiv:1907.05930 (v3), https://arxiv.org/abs/1907.05930.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_1907_05930.RecurrentSets

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Recurrent $C$-Regularized Groups of Operators

This module formalizes Section 4 of Mohamed Amouch and Otmane Benchiheb,
*On recurrent sets of operators* (`arXiv:1907.05930v3`), together with formal counterexamples for
the boundary edge cases documented in `README.md` (`## Formalization Notes`):

- Definition of entire $C$-regularized groups `(S(z))_{z ∈ ℂ}` on a complex normed space $X$
  (`CRegularizedGroup`), their recurrence (`CRegularizedGroup.IsRecurrent`), and their recurrent
  vectors (`CRegularizedGroup.recurrentVectors`).
- Universal existence of recurrent $C$-regularized groups on every complex Banach space via the
  exponential scaling group $S(z) x = e^z x$ (`expCRegularizedGroup`,
  `isRecurrent_expCRegularizedGroup`), together with the obstruction showing individual operators
  $S(z)$ fail to be recurrent whenever $\mathrm{Re}(z) \ne 0$
  (`not_isSingleRecurrentOp_expCRegularizedGroup_of_re_ne_zero`).
- Commutation of $C$ with $(S(z))_{z \in \mathbb{C}}$ and invariance of recurrent vectors under
  $C$ (`CRegularizedGroup.C_apply_mem_recurrentVectors`), invariance under $S(z)$ when $C = I$
  (`CRegularizedGroup.S_apply_mem_recurrentVectors_of_C_eq_id`), and invariance of recurrence and
  recurrent vectors under similarity (`CRegularizedGroup.IsSimilarTo.isRecurrent_iff`,
  `CRegularizedGroup.IsSimilarTo.exists_image_recurrentVectors_eq`).

## Main declarations

- `Papers.arxiv_1907_05930.CRegularizedGroup`: structure representing an entire $C$-regularized
  group $(S(z))_{z \in \mathbb{C}}$ on a complex normed space $X$.
- `Papers.arxiv_1907_05930.expCRegularizedGroup`,
  `Papers.arxiv_1907_05930.isRecurrent_expCRegularizedGroup`: the exponential group
  $S(z)x = e^z x$, witnessing recurrence on every complex normed/Banach space.
- `Papers.arxiv_1907_05930.not_isSingleRecurrentOp_expCRegularizedGroup_of_re_ne_zero`: proof
  that recurrence of $(S(z))_{z \in \mathbb{C}}$ does not imply recurrence of individual
  operators $S(z)$.
- `Papers.arxiv_1907_05930.CRegularizedGroup.C_apply_mem_recurrentVectors`: invariance of
  recurrent vectors under $C$.
- `Papers.arxiv_1907_05930.CRegularizedGroup.S_apply_mem_recurrentVectors_of_C_eq_id`:
  invariance of recurrent vectors under $S(z)$ when $C = I$.
- `Papers.arxiv_1907_05930.CRegularizedGroup.IsSimilarTo.isRecurrent_iff`,
  `Papers.arxiv_1907_05930.CRegularizedGroup.IsSimilarTo.exists_image_recurrentVectors_eq`:
  preservation of recurrence and recurrent vectors under similarity of $C$-regularized groups.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1907.05930v3`), Section 4:

- Section 4 definition (`main.tex` lines 581–586): `CRegularizedGroup`, `CRegularizedGroup.range`,
  `CRegularizedGroup.IsRecurrent`, `CRegularizedGroup.recurrentVectors`.
- Example 4.1: `expCRegularizedGroup`, `isRecurrent_expCRegularizedGroup`.
- Remark 4.2: `not_mem_recurrentSet_expCRegularizedGroup_of_re_ne_zero`,
  `not_isSingleRecurrentOp_expCRegularizedGroup_of_re_ne_zero`,
  `not_isSingleRecurrentOp_expCRegularizedGroup_of_real_one_lt_abs`.
- Lemma 4.3: `CRegularizedGroup.comm_C`, `CRegularizedGroup.C_mem_commutantSet`,
  `CRegularizedGroup.C_apply_ne_zero_of_mem_recurrentVectors`,
  `CRegularizedGroup.C_apply_mem_recurrentVectors`.
- Proposition 4.4: `CRegularizedGroup.S_neg_mul_S_of_C_eq_id`,
  `CRegularizedGroup.S_apply_mem_recurrentVectors_of_C_eq_id`.
- Definition 4.5 and Proposition 4.6: `CRegularizedGroup.IsSimilarTo`,
  `CRegularizedGroup.conj`, `CRegularizedGroup.IsSimilarTo.isRecurrent_iff`,
  `CRegularizedGroup.image_recurrentVectors_eq_of_conj`,
  `CRegularizedGroup.IsSimilarTo.exists_image_recurrentVectors_eq`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for formalization notes on $\mathrm{Re}(z) \ne 0$ in
Remark 4.2 and verified counterexamples `counterexample_prop_p1`, `counterexample_prop_p3`,
`counterexample_cor_2_9_and_3_4`, `counterexample_prop_p4`, `counterexample_prop_p2`,
`counterexample_range_pow_nonneg`, and `counterexample_remark_4_2`.
-/

public section

namespace Papers.arxiv_1907_05930

open Filter Topology

section CRegularizedGroupDefs

/-- An entire $C$-regularized group on a complex normed space $X$ is an operator family
$(S(z))_{z \in \mathbb{C}}$ in $\mathcal{B}(X)$ together with a regularizing operator
$C \in \mathcal{B}(X)$ satisfying:
(1) $S(0) = C$;
(2) $S(z + w) C = S(z) S(w)$ for all $z, w \in \mathbb{C}$;
(3) $z \mapsto S(z) x$ is entire on $\mathbb{C}$ for every $x \in X$. -/
@[ext]
structure CRegularizedGroup (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] where
  /-- The regularizing operator $C = S(0)$. -/
  C : X →L[ℂ] X
  /-- The operator family $S : \mathbb{C} \to \mathcal{B}(X)$. -/
  S : ℂ → (X →L[ℂ] X)
  /-- Initial condition $S(0) = C$. -/
  map_zero' : S 0 = C
  /-- Regularized group law $S(z + w) C = S(z) S(w)$. -/
  map_add_comp_C : ∀ z w : ℂ, S (z + w) * C = S z * S w
  /-- Orbit entireness: $z \mapsto S(z)x$ is complex differentiable everywhere for each $x$. -/
  differentiable_apply : ∀ x : X, Differentiable ℂ (fun z : ℂ ↦ S z x)

namespace CRegularizedGroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

@[simp]
lemma map_zero (G : CRegularizedGroup X) : G.S 0 = G.C :=
  G.map_zero'

/-- The underlying set of operators $\{S(z) : z \in \mathbb{C}\} \subseteq \mathcal{B}(X)$. -/
@[expose] def range (G : CRegularizedGroup X) : Set (X →L[ℂ] X) :=
  Set.range G.S

/-- Definitional equality for `CRegularizedGroup.range`. -/
lemma range_def (G : CRegularizedGroup X) : G.range = Set.range G.S :=
  rfl

/-- Membership characterization for `CRegularizedGroup.range`. -/
@[simp]
lemma mem_range_iff {G : CRegularizedGroup X} {T : X →L[ℂ] X} :
    T ∈ G.range ↔ ∃ z : ℂ, G.S z = T :=
  Iff.rfl

/-- A $C$-regularized group $(S(z))_{z \in \mathbb{C}}$ is recurrent if its range
$\{S(z) : z \in \mathbb{C}\}$ is a recurrent set of operators. -/
@[expose] def IsRecurrent (G : CRegularizedGroup X) : Prop :=
  IsRecurrentSet G.range

/-- Definitional equality for `CRegularizedGroup.IsRecurrent`. -/
lemma isRecurrent_def (G : CRegularizedGroup X) :
    G.IsRecurrent = IsRecurrentSet G.range :=
  rfl

/-- Equivalence characterizing `CRegularizedGroup.IsRecurrent`. -/
@[simp, grind =]
lemma isRecurrent_iff {G : CRegularizedGroup X} :
    G.IsRecurrent ↔ IsRecurrentSet G.range :=
  Iff.rfl

/-- The set of recurrent vectors $\mathrm{Rec}((S(z))_{z \in \mathbb{C}})$ of a
$C$-regularized group. -/
@[expose] def recurrentVectors (G : CRegularizedGroup X) : Set X :=
  Papers.arxiv_1907_05930.recurrentVectors G.range

/-- Definitional equality for `CRegularizedGroup.recurrentVectors`. -/
lemma recurrentVectors_def (G : CRegularizedGroup X) :
    G.recurrentVectors = Papers.arxiv_1907_05930.recurrentVectors G.range :=
  rfl

/-- Membership characterization for `CRegularizedGroup.recurrentVectors`. -/
@[simp, grind =]
lemma mem_recurrentVectors_iff {G : CRegularizedGroup X} {x : X} :
    x ∈ G.recurrentVectors ↔ x ∈ Papers.arxiv_1907_05930.recurrentVectors G.range :=
  Iff.rfl

/-- The regularizing operator $C$ commutes with $S(z)$ for every $z \in \mathbb{C}$. -/
lemma comm_C (G : CRegularizedGroup X) (z : ℂ) : G.S z * G.C = G.C * G.S z := by
  calc G.S z * G.C = G.S (z + 0) * G.C := by rw [add_zero]
    _ = G.S z * G.S 0 := G.map_add_comp_C z 0
    _ = G.S z * G.C := by rw [G.map_zero]
    _ = G.C * G.S z := by
      calc G.S z * G.C = G.S (0 + z) * G.C := by rw [zero_add]
        _ = G.S 0 * G.S z := G.map_add_comp_C 0 z
        _ = G.C * G.S z := by rw [G.map_zero]

/-- The regularizing operator $C$ lies in the commutant of $\{S(z) : z \in \mathbb{C}\}$. -/
lemma C_mem_commutantSet (G : CRegularizedGroup X) : G.C ∈ commutantSet G.range := by
  rintro _ ⟨z, rfl⟩
  exact G.comm_C z

/-- Every recurrent vector $x \in \mathrm{Rec}((S(z))_{z \in \mathbb{C}})$ satisfies
$Cx \ne 0$: if $Cx = 0$, then $S(z) S(w) x = S(z + w) Cx = 0$ yields $S(z)x = 0$ for all $z$ by
continuity along a sequence $S(z_k)x \to x$, contradicting $x \ne 0$. -/
lemma C_apply_ne_zero_of_mem_recurrentVectors (G : CRegularizedGroup X) {x : X}
    (hx : x ∈ G.recurrentVectors) : G.C x ≠ 0 := by
  intro hCx
  obtain ⟨hx0, T, hT, hlim⟩ := hx
  choose z hz using hT
  have hlim' : Tendsto (fun k ↦ G.S (z k) x) atTop (nhds x) := by
    simpa only [hz] using hlim
  have hS_zero : ∀ w : ℂ, G.S w x = 0 := by
    intro w
    have hcont : Tendsto (fun k ↦ G.S w (G.S (z k) x)) atTop (nhds (G.S w x)) :=
      ((G.S w).continuous.tendsto x).comp hlim'
    have hconst : ∀ k : ℕ, G.S w (G.S (z k) x) = 0 := fun k ↦ by
      have hmul : (G.S w * G.S (z k)) x = (G.S (w + z k) * G.C) x :=
        congrArg (fun L : X →L[ℂ] X ↦ L x) (G.map_add_comp_C w (z k)).symm
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hCx, _root_.map_zero] at hmul
      exact hmul
    simp only [hconst] at hcont
    exact tendsto_nhds_unique hcont tendsto_const_nhds
  have hlim_zero : Tendsto (fun k ↦ G.S (z k) x) atTop (nhds 0) := by
    simp only [hS_zero]
    exact tendsto_const_nhds
  exact hx0 (tendsto_nhds_unique hlim' hlim_zero)

/-- For every $x \in \mathrm{Rec}((S(z))_{z \in \mathbb{C}})$, we have
$Cx \in \mathrm{Rec}((S(z))_{z \in \mathbb{C}})$. -/
theorem C_apply_mem_recurrentVectors (G : CRegularizedGroup X) {x : X}
    (hx : x ∈ G.recurrentVectors) :
    G.C x ∈ G.recurrentVectors :=
  map_mem_recurrentVectors_of_mem_commutantSet hx G.C_mem_commutantSet
    (G.C_apply_ne_zero_of_mem_recurrentVectors hx)

/-- When $C = I$, each operator $S(z)$ has left inverse $S(-z)$. -/
lemma S_neg_mul_S_of_C_eq_id (G : CRegularizedGroup X)
    (hC : G.C = ContinuousLinearMap.id ℂ X) (z : ℂ) :
    G.S (-z) * G.S z = ContinuousLinearMap.id ℂ X := by
  calc G.S (-z) * G.S z = G.S (-z + z) * G.C := (G.map_add_comp_C (-z) z).symm
    _ = G.S 0 * G.C := by rw [neg_add_cancel]
    _ = ContinuousLinearMap.id ℂ X := by
      rw [G.map_zero, hC]
      ext x
      simp

/-- When $C = I$, $S(z) x \in \mathrm{Rec}((S(w))_{w \in \mathbb{C}})$ for every
$x \in \mathrm{Rec}((S(w))_{w \in \mathbb{C}})$ and every $z \in \mathbb{C}$. -/
theorem S_apply_mem_recurrentVectors_of_C_eq_id (G : CRegularizedGroup X)
    (hC : G.C = ContinuousLinearMap.id ℂ X) {x : X} (hx : x ∈ G.recurrentVectors) (z : ℂ) :
    G.S z x ∈ G.recurrentVectors := by
  have hcomm : G.S z ∈ commutantSet G.range := by
    rintro _ ⟨w, rfl⟩
    calc G.S w * G.S z = G.S (w + z) * G.C := (G.map_add_comp_C w z).symm
      _ = G.S (z + w) * G.C := by rw [add_comm]
      _ = G.S z * G.S w := G.map_add_comp_C z w
  have hne : G.S z x ≠ 0 := by
    intro hzero
    have hinv := congrArg (fun L : X →L[ℂ] X ↦ L x) (G.S_neg_mul_S_of_C_eq_id hC z)
    rw [mul_apply_eq_comp, hzero, _root_.map_zero, ContinuousLinearMap.id_apply] at hinv
    exact hx.1 hinv.symm
  exact map_mem_recurrentVectors_of_mem_commutantSet hx hcomm hne

end CRegularizedGroup

end CRegularizedGroupDefs

section ExponentialGroupExample

/-- The entire $I$-regularized group $S(z)x = e^z x$ on any complex normed space $X$. -/
noncomputable def expCRegularizedGroup (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] : CRegularizedGroup X where
  C := ContinuousLinearMap.id ℂ X
  S := fun z ↦ Complex.exp z • ContinuousLinearMap.id ℂ X
  map_zero' := by simp
  map_add_comp_C := fun z w ↦ by
    ext x
    simp only [Algebra.smul_mul_assoc, smul_apply, mul_apply_eq_comp,
      ContinuousLinearMap.id_apply, Algebra.mul_smul_comm, Complex.exp_add]
    rw [mul_smul, smul_comm]
  differentiable_apply := fun x z ↦ by
    exact (Complex.differentiable_exp z).smul_const x

@[simp]
lemma expCRegularizedGroup_C {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] :
    (expCRegularizedGroup X).C = ContinuousLinearMap.id ℂ X := by
  rfl

@[simp]
lemma expCRegularizedGroup_S_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (z : ℂ) (x : X) :
    (expCRegularizedGroup X).S z x = Complex.exp z • x := by
  rfl

/-- On every complex normed space $X$, the exponential group $S(z)x = e^z x$ is a recurrent
$C$-regularized group of operators. -/
theorem isRecurrent_expCRegularizedGroup (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    (expCRegularizedGroup X).IsRecurrent := by
  intro U _ ⟨x, hxU⟩
  refine ⟨(expCRegularizedGroup X).S 0, ⟨0, rfl⟩,
    (expCRegularizedGroup X).S 0 x, ⟨x, hxU, rfl⟩, ?_⟩
  simp [hxU]

private lemma expCRegularizedGroup_S_pow_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (z : ℂ) (n : ℕ) (x : X) :
    ((expCRegularizedGroup X).S z ^ n) x = Complex.exp ((n : ℂ) * z) • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, expCRegularizedGroup_S_apply, smul_smul,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- For any $z \in \mathbb{C}$ with $\mathrm{Re}(z) \ne 0$, no nonzero vector is recurrent for
the single operator $S(z)x = e^z x$. -/
theorem not_mem_recurrentSet_expCRegularizedGroup_of_re_ne_zero {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {z : ℂ} (hz : z.re ≠ 0) {x : X} (hx : x ≠ 0) :
    x ∉ singleRecurrentVectors ((expCRegularizedGroup X).S z) := by
  rw [mem_singleRecurrentVectors_iff_exists_strictMono]
  rintro ⟨φ, hφ, _, hlim⟩
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm_lim : Tendsto (fun n ↦ ‖((expCRegularizedGroup X).S z ^ φ n) x‖) atTop (nhds ‖x‖) :=
    hlim.norm
  have hnorm_eq : ∀ n : ℕ, ‖((expCRegularizedGroup X).S z ^ φ n) x‖ =
      Real.exp ((φ n : ℝ) * z.re) * ‖x‖ := fun n ↦ by
    rw [expCRegularizedGroup_S_pow_apply, norm_smul, Complex.norm_exp]
    simp [mul_comm]
  simp only [hnorm_eq] at hnorm_lim
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · have hmul_atBot : Tendsto (fun n : ℕ ↦ (φ n : ℝ) * z.re) atTop atBot :=
      Tendsto.atTop_mul_const_of_neg hlt (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
    have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp ((φ n : ℝ) * z.re) * ‖x‖) atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp hmul_atBot).mul_const ‖x‖
    exact hx_pos.ne' (tendsto_nhds_unique hnorm_lim hexp_zero)
  · have hmul_atTop : Tendsto (fun n : ℕ ↦ (φ n : ℝ) * z.re) atTop atTop :=
      Tendsto.atTop_mul_const hgt (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
    have hexp_atTop : Tendsto (fun n : ℕ ↦ Real.exp ((φ n : ℝ) * z.re) * ‖x‖) atTop atTop :=
      Tendsto.atTop_mul_const hx_pos (Real.tendsto_exp_atTop.comp hmul_atTop)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hexp_atTop.eventually_gt_atTop (‖x‖ + 1))
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hnorm_lim 1 zero_lt_one)
    have hgt1 := hN₁ (max N₁ N₂) (le_max_left _ _)
    have hlt1 := hN₂ (max N₁ N₂) (le_max_right _ _)
    rw [Real.dist_eq] at hlt1
    linarith [abs_lt.mp hlt1]

/-- On any nontrivial complex normed space $X$, although `(expCRegularizedGroup X)` is
recurrent as a $C$-regularized group, for any $z \in \mathbb{C}$ with $\mathrm{Re}(z) \ne 0$
the single operator $S(z)$ is not recurrent. -/
theorem not_isSingleRecurrentOp_expCRegularizedGroup_of_re_ne_zero {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X] {z : ℂ} (hz : z.re ≠ 0) :
    ¬ IsSingleRecurrentOp ((expCRegularizedGroup X).S z) := by
  intro hrec
  obtain ⟨u, hu0⟩ := exists_ne (0 : X)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  let c : ℝ := Real.exp |z.re|
  have hc_gt : 1 < c := Real.one_lt_exp_iff.mpr (abs_pos.mpr hz)
  let r : ℝ := ((c - 1) / (c + 1)) * ‖u‖
  have hr_pos : 0 < r := by positivity
  obtain ⟨n, hn1, _, ⟨x, hx_ball, rfl⟩, hSx_ball⟩ :=
    hrec (Metric.ball u r) Metric.isOpen_ball (Metric.nonempty_ball.mpr hr_pos)
  rw [Metric.mem_ball, dist_eq_norm] at hx_ball hSx_ball
  have hx_lower : ‖u‖ - r < ‖x‖ := by
    have htri := norm_le_insert' u x
    rw [norm_sub_rev] at htri
    linarith
  have hx_upper : ‖x‖ < ‖u‖ + r := by
    have htri := norm_le_insert' x u
    linarith
  have hratio : ‖u‖ + r = c * (‖u‖ - r) := by
    dsimp [r]
    have hc1 : c + 1 ≠ 0 := by linarith
    field_simp [hc1]
    ring
  have hSx_norm : ‖((expCRegularizedGroup X).S z ^ n) x‖ =
      Real.exp ((n : ℝ) * z.re) * ‖x‖ := by
    rw [expCRegularizedGroup_S_pow_apply, norm_smul, Complex.norm_exp]
    simp [mul_comm]
  have hSx_lower : ‖u‖ - r < ‖((expCRegularizedGroup X).S z ^ n) x‖ := by
    have htri := norm_le_insert' u (((expCRegularizedGroup X).S z ^ n) x)
    rw [norm_sub_rev] at htri
    linarith
  have hSx_upper : ‖((expCRegularizedGroup X).S z ^ n) x‖ < ‖u‖ + r := by
    have htri := norm_le_insert' (((expCRegularizedGroup X).S z ^ n) x) u
    linarith
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · have habs : |z.re| = -z.re := abs_of_neg hlt
    have hexp_le : Real.exp ((n : ℝ) * z.re) ≤ c⁻¹ := by
      rw [← Real.exp_neg]
      refine Real.exp_le_exp.mpr ?_
      have : |z.re| ≤ (n : ℝ) * (-z.re) := by
        rw [habs]
        nlinarith
      linarith
    have hprod : Real.exp ((n : ℝ) * z.re) * ‖x‖ ≤ c⁻¹ * (‖u‖ + r) :=
      mul_le_mul hexp_le hx_upper.le (norm_nonneg _) (by positivity)
    rw [hratio, inv_mul_cancel_left₀ (by linarith)] at hprod
    linarith
  · have habs : |z.re| = z.re := abs_of_pos hgt
    have hexp_ge : c ≤ Real.exp ((n : ℝ) * z.re) := by
      refine Real.exp_le_exp.mpr ?_
      rw [habs]
      nlinarith
    have hsub_nonneg : 0 ≤ ‖u‖ - r := by
      have hdiv_le : (c - 1) / (c + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      have hr_le : r ≤ ‖u‖ := by
        dsimp [r]
        exact mul_le_of_le_one_left hu_pos.le hdiv_le
      linarith
    have hprod : c * (‖u‖ - r) ≤ Real.exp ((n : ℝ) * z.re) * ‖x‖ :=
      mul_le_mul hexp_ge hx_lower.le hsub_nonneg (Real.exp_pos _).le
    rw [← hratio] at hprod
    linarith

/-- On any nontrivial complex normed space $X$, for every real parameter $t \in \mathbb{R}$ with
$|t| > 1$, the individual operator $S(t)x = e^t x$ of the exponential $C$-regularized group is not
recurrent. -/
theorem not_isSingleRecurrentOp_expCRegularizedGroup_of_real_one_lt_abs {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X] {t : ℝ} (ht : 1 < |t|) :
    ¬ IsSingleRecurrentOp ((expCRegularizedGroup X).S (t : ℂ)) := by
  refine not_isSingleRecurrentOp_expCRegularizedGroup_of_re_ne_zero ?_
  simp only [Complex.ofReal_re]
  intro h0
  rw [h0, abs_zero] at ht
  linarith

end ExponentialGroupExample

section RegularizedGroupSimilarity

namespace CRegularizedGroup

/-- Two $C$-regularized groups $(S(z))_{z \in \mathbb{C}}$ on $X$ and $(h(z))_{z \in \mathbb{C}}$
on $Y$ are similar if there exists a topological linear isomorphism
$\phi : Y \simeq_L[\mathbb{C}] X$ such that $h(z) = \phi^{-1} S(z) \phi$ for all
$z \in \mathbb{C}$. -/
@[expose] def IsSimilarTo {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (G : CRegularizedGroup X) (H : CRegularizedGroup Y) : Prop :=
  ∃ φ : Y ≃L[ℂ] X, ∀ z : ℂ,
    H.S z = φ.symm.toContinuousLinearMap ∘L G.S z ∘L φ.toContinuousLinearMap

/-- Definitional equality for `CRegularizedGroup.IsSimilarTo`. -/
lemma isSimilarTo_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (G : CRegularizedGroup X) (H : CRegularizedGroup Y) :
    G.IsSimilarTo H =
      (∃ φ : Y ≃L[ℂ] X, ∀ z : ℂ,
        H.S z = φ.symm.toContinuousLinearMap ∘L G.S z ∘L φ.toContinuousLinearMap) :=
  rfl

/-- Equivalence characterizing `CRegularizedGroup.IsSimilarTo`. -/
lemma isSimilarTo_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {G : CRegularizedGroup X} {H : CRegularizedGroup Y} :
    G.IsSimilarTo H ↔
      ∃ φ : Y ≃L[ℂ] X, ∀ z : ℂ,
        H.S z = φ.symm.toContinuousLinearMap ∘L G.S z ∘L φ.toContinuousLinearMap :=
  Iff.rfl

/-- Conjugating a $C$-regularized group $G$ on $X$ by a topological linear isomorphism
$\phi : Y \simeq_L[\mathbb{C}] X$ produces a similar regularized group on $Y$. -/
@[expose] def conj {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (G : CRegularizedGroup X) (φ : Y ≃L[ℂ] X) : CRegularizedGroup Y where
  C := φ.symm.toContinuousLinearMap ∘L G.C ∘L φ.toContinuousLinearMap
  S := fun z ↦ φ.symm.toContinuousLinearMap ∘L G.S z ∘L φ.toContinuousLinearMap
  map_zero' := by simp
  map_add_comp_C := fun z w ↦ by
    ext y
    simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    have hmul := congrArg (fun L : X →L[ℂ] X ↦ L (φ y)) (G.map_add_comp_C z w)
    simp only [mul_apply_eq_comp] at hmul
    rw [hmul]
  differentiable_apply := fun y ↦ by
    intro z
    exact (φ.symm.toContinuousLinearMap.differentiable (G.S z (φ y))).comp z
      (G.differentiable_apply (φ y) z)

/-- A $C$-regularized group is similar to its conjugate `G.conj φ`. -/
lemma isSimilarTo_conj {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (G : CRegularizedGroup X) (φ : Y ≃L[ℂ] X) :
    G.IsSimilarTo (G.conj φ) :=
  ⟨φ, fun _ ↦ rfl⟩

/-- Similarity of $C$-regularized groups induces similarity of their operator ranges. -/
lemma IsSimilarTo.isSimilarTo_range {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {G : CRegularizedGroup X} {H : CRegularizedGroup Y} (hs : G.IsSimilarTo H) :
    Papers.arxiv_1907_05930.IsSimilarTo H.range G.range := by
  obtain ⟨φ, hconj⟩ := hs
  refine ⟨φ.toHomeomorph, _root_.map_zero φ, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    refine ⟨G.S z, ⟨z, rfl⟩, ?_⟩
    ext y
    simp [hconj z]
  · rintro _ ⟨z, rfl⟩
    refine ⟨H.S z, ⟨z, rfl⟩, ?_⟩
    ext x
    simp [hconj z]

/-- Similarity of $C$-regularized groups preserves recurrence. -/
theorem IsSimilarTo.isRecurrent_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {G : CRegularizedGroup X} {H : CRegularizedGroup Y} (hs : G.IsSimilarTo H) :
    G.IsRecurrent ↔ H.IsRecurrent :=
  hs.isSimilarTo_range.isRecurrentSet_iff.symm

/-- For an explicit topological linear isomorphism $\phi : Y \simeq_L[\mathbb{C}] X$ satisfying
$h(z) = \phi^{-1} S(z) \phi$ for all $z \in \mathbb{C}$, we have
$\phi(\mathrm{Rec}(H)) = \mathrm{Rec}(G)$. -/
theorem image_recurrentVectors_eq_of_conj {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {G : CRegularizedGroup X} {H : CRegularizedGroup Y} (φ : Y ≃L[ℂ] X)
    (hconj : ∀ z : ℂ, H.S z = φ.symm.toContinuousLinearMap ∘L G.S z ∘L φ.toContinuousLinearMap) :
    φ '' H.recurrentVectors = G.recurrentVectors := by
  refine homeomorph_intertwine_image_recurrentVectors_eq φ.toHomeomorph (_root_.map_zero φ) ?_ ?_
  · rintro _ ⟨z, rfl⟩
    refine ⟨G.S z, ⟨z, rfl⟩, ?_⟩
    ext y
    simp [hconj z]
  · rintro _ ⟨z, rfl⟩
    refine ⟨H.S z, ⟨z, rfl⟩, ?_⟩
    ext x
    simp [hconj z]

/-- Similarity of $C$-regularized groups sends $\mathrm{Rec}(H)$ onto $\mathrm{Rec}(G)$ via
$\phi : Y \simeq_L[\mathbb{C}] X$. -/
theorem IsSimilarTo.exists_image_recurrentVectors_eq {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {G : CRegularizedGroup X} {H : CRegularizedGroup Y} (hs : G.IsSimilarTo H) :
    ∃ φ : Y ≃L[ℂ] X, φ '' H.recurrentVectors = G.recurrentVectors := by
  obtain ⟨φ, hconj⟩ := hs
  exact ⟨φ, image_recurrentVectors_eq_of_conj φ hconj⟩

end CRegularizedGroup

end RegularizedGroupSimilarity

section BoundaryCounterexamples

/-- Without $Sx \ne 0$, commutant preservation of recurrent vectors fails: on $X = \mathbb{C}$
with $\Gamma = \{I\}$ and $x = 1 \in \mathrm{Rec}(\Gamma)$, the zero operator $S = 0$ lies in
$\{\Gamma\}'$, yet $Sx = 0 \notin \mathrm{Rec}(\Gamma)$. -/
theorem counterexample_prop_p1 :
    ∃ (Γ : Set (ℂ →L[ℂ] ℂ)) (x : ℂ) (S : ℂ →L[ℂ] ℂ),
      x ∈ recurrentVectors Γ ∧ S ∈ commutantSet Γ ∧ S x ∉ recurrentVectors Γ := by
  refine ⟨{ContinuousLinearMap.id ℂ ℂ}, 1, 0, ?_, ?_, ?_⟩
  · exact mem_recurrentVectors_of_mem_fix (Set.mem_singleton _) one_ne_zero rfl
  · intro T hT
    rw [Set.mem_singleton_iff.mp hT]
    simp
  · simp

/-- Without $\phi(x) \ne 0$, quasi-similarity preservation of recurrent vectors fails even for
bounded linear surjections: taking $\phi : \mathbb{C}^2 \to \mathbb{C}$,
$\phi(z_0, z_1) = z_0$, with $\Gamma = \{I_{\mathbb{C}^2}\}$, $\Gamma_1 = \{I_{\mathbb{C}}\}$,
and $x = (0, 1) \in \mathrm{Rec}(\Gamma)$, we have
$I_{\mathbb{C}} \circ \phi = \phi \circ I_{\mathbb{C}^2}$, yet
$\phi(x) = 0 \notin \mathrm{Rec}(\Gamma_1)$. -/
theorem counterexample_prop_p3 :
    ∃ (Γ : Set ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))) (Γ₁ : Set (ℂ →L[ℂ] ℂ))
      (φ : (Fin 2 → ℂ) →L[ℂ] ℂ) (x : Fin 2 → ℂ),
      DenseRange φ ∧ (∀ T ∈ Γ, ∃ S ∈ Γ₁, S ∘ φ = φ ∘ T) ∧
        x ∈ recurrentVectors Γ ∧ φ x ∉ recurrentVectors Γ₁ := by
  let φ : (Fin 2 → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (ι := Fin 2) (φ := fun _ ↦ ℂ) 0
  let x : Fin 2 → ℂ := ![0, 1]
  have hsurj : Function.Surjective φ := fun c ↦ ⟨fun _ ↦ c, rfl⟩
  refine ⟨{ContinuousLinearMap.id ℂ (Fin 2 → ℂ)}, {ContinuousLinearMap.id ℂ ℂ}, φ, x,
    hsurj.denseRange, ?_, ?_, ?_⟩
  · intro T hT
    rw [Set.mem_singleton_iff.mp hT]
    exact ⟨ContinuousLinearMap.id ℂ ℂ, Set.mem_singleton _, rfl⟩
  · refine mem_recurrentVectors_of_mem_fix (Set.mem_singleton _) ?_ rfl
    intro hx0
    have h1 := congrFun hx0 1
    simp [x] at h1
  · simp [φ, x]

/-- Without two-way intertwining, a zero-preserving homeomorphism $\phi : X \simeq_t Y$
intertwining $\Gamma$ into $\Gamma_1$ preserves neither equality of recurrent vector sets nor
recurrence backward: on $X = Y = \mathbb{C}$ with $\phi = \mathrm{id}$, $\Gamma = \{2 I\}$ is
intertwined into $\Gamma_1 = \{2 I, I\}$, yet $\Gamma_1$ is recurrent while $\Gamma$ is not
recurrent and $\phi(\mathrm{Rec}(\Gamma)) \ne \mathrm{Rec}(\Gamma_1)$. -/
theorem counterexample_cor_2_9_and_3_4 :
    ∃ (Γ Γ₁ : Set (ℂ →L[ℂ] ℂ)) (φ : ℂ ≃ₜ ℂ),
      φ 0 = 0 ∧ (∀ T ∈ Γ, ∃ S ∈ Γ₁, S ∘ φ = φ ∘ T) ∧
        IsRecurrentSet Γ₁ ∧ ¬ IsRecurrentSet Γ ∧
          φ '' recurrentVectors Γ ≠ recurrentVectors Γ₁ := by
  let T₂ : ℂ →L[ℂ] ℂ := (2 : ℂ) • ContinuousLinearMap.id ℂ ℂ
  let Γ : Set (ℂ →L[ℂ] ℂ) := {T₂}
  let Γ₁ : Set (ℂ →L[ℂ] ℂ) := {T₂, ContinuousLinearMap.id ℂ ℂ}
  have hnot_rec : ¬ IsRecurrentSet Γ := by
    intro hrec
    obtain ⟨T, hT, _, ⟨x, hx_ball, rfl⟩, hTx_ball⟩ :=
      hrec (Metric.ball (1 : ℂ) (1 / 3)) Metric.isOpen_ball (Metric.nonempty_ball.mpr (by norm_num))
    rw [Set.mem_singleton_iff.mp hT] at hTx_ball
    rw [Metric.mem_ball, Complex.dist_eq] at hx_ball hTx_ball
    have hx_norm : 2 / 3 < ‖x‖ := by
      have htri := norm_le_insert' (1 : ℂ) x
      rw [norm_sub_rev] at htri
      norm_num at htri
      linarith
    have hTx_norm : ‖T₂ x‖ < 4 / 3 := by
      have htri := norm_le_insert' (T₂ x) 1
      norm_num at htri
      linarith
    have hT₂_norm : ‖T₂ x‖ = 2 * ‖x‖ := by
      simp [T₂]
    linarith
  have hrec₁ : IsRecurrentSet Γ₁ := fun U _ hUne ↦
    ⟨ContinuousLinearMap.id ℂ ℂ, Set.mem_insert_of_mem _ (Set.mem_singleton _), by simpa using hUne⟩
  refine ⟨Γ, Γ₁, Homeomorph.refl ℂ, rfl, ?_, hrec₁, hnot_rec, ?_⟩
  · intro T hT
    rw [Set.mem_singleton_iff.mp hT]
    exact ⟨T₂, Set.mem_insert _ _, rfl⟩
  · intro heq
    have h1_mem : (1 : ℂ) ∈ recurrentVectors Γ₁ :=
      mem_recurrentVectors_of_mem_fix (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        one_ne_zero rfl
    obtain ⟨w, hw, hweq⟩ := heq ▸ h1_mem
    simp only [Homeomorph.refl_apply] at hweq
    subst hweq
    obtain ⟨_, T, hT, hlim⟩ := hw
    have hconst : ∀ k : ℕ, T k (1 : ℂ) = 2 := fun k ↦ by
      rw [Set.mem_singleton_iff.mp (hT k)]
      simp [T₂]
    simp only [hconst] at hlim
    have h21 : (2 : ℂ) = 1 := tendsto_nhds_unique tendsto_const_nhds hlim
    norm_num at h21

/-- Without coordinatewise $x_i \ne 0$, direct-sum recurrence does not descend to every
coordinate: on $X_0 = X_1 = \mathbb{C}$ with $\Gamma_0 = \Gamma_1 = \{I\}$, the vector
$x = (1, 0)$ lies in $\mathrm{Rec}(\Gamma_0 \oplus \Gamma_1)$, yet
$x_1 = 0 \notin \mathrm{Rec}(\Gamma_1)$. -/
theorem counterexample_prop_p4 :
    ∃ (Γ : Fin 2 → Set (ℂ →L[ℂ] ℂ)) (x : Fin 2 → ℂ),
      x ∈ recurrentVectors (directSumOps Γ) ∧ x 1 ∉ recurrentVectors (Γ 1) := by
  let Γ : Fin 2 → Set (ℂ →L[ℂ] ℂ) := fun _ ↦ {ContinuousLinearMap.id ℂ ℂ}
  let x : Fin 2 → ℂ := ![1, 0]
  refine ⟨Γ, x, ?_, ?_⟩
  · refine mem_recurrentVectors_of_mem_fix
      ⟨fun _ ↦ ContinuousLinearMap.id ℂ ℂ, fun _ ↦ Set.mem_singleton _, rfl⟩ ?_ ?_
    · intro hx0
      have h0 := congrFun hx0 0
      simp [x] at h0
    · ext i
      simp
  · simp [x]

/-- Without intersecting with $X \setminus \{0\}$, the countable $G_\delta$ intersection formula
includes $0$: on $X = \mathbb{C}$ with $\Gamma = \{I\}$, $0$ lies in
$\bigcap_{n \ge 1} \bigcup_{T \in \Gamma} \{x : \|Tx - x\| < 1/n\}$, whereas
$0 \notin \mathrm{Rec}(\Gamma)$. -/
theorem counterexample_prop_p2 :
    ∃ Γ : Set (ℂ →L[ℂ] ℂ),
      (0 : ℂ) ∈ ⋂ n : ℕ, ⋃ T ∈ Γ, {x : ℂ | ‖T x - x‖ < 1 / ((n : ℝ) + 1)} ∧
        (0 : ℂ) ∉ recurrentVectors Γ := by
  refine ⟨{ContinuousLinearMap.id ℂ ℂ}, ?_, zero_notMem_recurrentVectors _⟩
  simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  intro n
  refine ⟨ContinuousLinearMap.id ℂ ℂ, Set.mem_singleton _, ?_⟩
  simp only [ContinuousLinearMap.id_apply, sub_zero, norm_zero]
  positivity

/-- Including the zeroth power $T^0 = I$ differs strictly from positive-power single-operator
recurrence: on $\ell^2(\mathbb{N})$, the rank-1 orthogonal projection $T$ onto $e_0$ is not
recurrent as a single operator and does not have $e_1$ as a recurrent vector, yet
$\{T^n : n \ge 0\}$ is recurrent as a set of operators and satisfies
$e_1 \in \mathrm{Rec}(\{T^n : n \ge 0\})$. -/
theorem counterexample_range_pow_nonneg :
    let T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := rankOneProjZeroCLM
    let e₁ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ)
    IsRecurrentSet (Set.range fun n : ℕ ↦ T ^ n) ∧
      e₁ ∈ recurrentVectors (Set.range fun n : ℕ ↦ T ^ n) ∧
      ¬ IsSingleRecurrentOp T ∧
      e₁ ∉ singleRecurrentVectors T := by
  intro T e₁
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f 1) h0
    simp [e₁] at h1
  refine ⟨isRecurrentSet_range_pow_nonneg T,
    mem_recurrentVectors_of_mem_fix ⟨0, rfl⟩ he₁_ne (by simp),
    not_isSingleRecurrentOp_rankOneProjZeroCLM, ?_⟩
  rw [mem_singleRecurrentVectors_iff_exists_strictMono]
  rintro ⟨φ, _, hφ1, hlim⟩
  have hzero : ∀ n : ℕ, (T ^ φ n) e₁ = 0 := fun n ↦ by
    dsimp [T, e₁]
    rw [rankOneProjZeroCLM_pow_of_pos (hφ1 n),
      rankOneProjZeroCLM_apply_single_of_ne_zero one_ne_zero]
  simp only [hzero] at hlim
  exact he₁_ne (tendsto_nhds_unique tendsto_const_nhds hlim).symm

/-- Having $|z| > 1$ alone does not rule out recurrence of $S(z)x = e^z x$: for $z = 2\pi i$, we
have $|z| > 1$, yet $S(2\pi i) = I$ fixes $1 \in \mathrm{Rec}(S(2\pi i))$ and is recurrent as a
single operator. -/
theorem counterexample_remark_4_2 :
    let z : ℂ := 2 * Real.pi * Complex.I
    1 < ‖z‖ ∧
      (1 : ℂ) ∈ singleRecurrentVectors ((expCRegularizedGroup ℂ).S z) ∧
      IsSingleRecurrentOp ((expCRegularizedGroup ℂ).S z) := by
  intro z
  have hnorm : 1 < ‖z‖ := by
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hzn : ‖z‖ = 2 * Real.pi := by
      simp [z, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    linarith
  have hSid : (expCRegularizedGroup ℂ).S z = ContinuousLinearMap.id ℂ ℂ := by
    ext
    simp [z, Complex.exp_two_pi_mul_I]
  refine ⟨hnorm, ?_, ?_⟩
  · rw [mem_singleRecurrentVectors_iff_exists_strictMono, hSid]
    have hpow : ∀ n : ℕ, (ContinuousLinearMap.id ℂ ℂ ^ n) (1 : ℂ) = 1 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => simp [pow_succ, ih]
    refine ⟨fun n ↦ n + 1, fun a b hab ↦ Nat.add_lt_add_right hab 1, fun n ↦ Nat.succ_pos n, ?_⟩
    simp only [hpow]
    exact tendsto_const_nhds
  · intro U _ hUne
    rw [hSid]
    exact ⟨1, le_rfl, by simpa using hUne⟩

end BoundaryCounterexamples

end Papers.arxiv_1907_05930

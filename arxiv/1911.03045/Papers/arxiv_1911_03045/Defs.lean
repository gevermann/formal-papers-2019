module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaitanya Joshi, Paul T. Brown, Stephen
   Joe, "On approximating the shape of one dimensional functions", arXiv:1911.03045v1,
   https://arxiv.org/abs/1911.03045. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.LatticeRule.Basic
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.LatticeRule.DiscrepancyQuadrature

/-!
# Marginal Functions, Coordinate Pointwise/Partition Means, and Evaluation Matrices

Core definitions and foundational identities for Chaitanya Joshi, Paul T. Brown, and Stephen Joe,
*On approximating the shape of one dimensional functions* (`arXiv:1911.03045v1`), Sections 1.2,
1.3, 2, and 3.

## Main declarations

* `Papers.arxiv_1911_03045.boxToUnitCube`, `Papers.arxiv_1911_03045.pullbackBoxIntegrand`,
  `Papers.arxiv_1911_03045.integral_Icc_eq_integral_pullbackBoxIntegrand`: affine hypercube map
  $x \mapsto a + (b - a) \odot x$ from $[0, 1]^s$ onto $[a, b]$ and Jacobian integral reduction
  for $a_i < b_i$.
* `Papers.arxiv_1911_03045.insertCoord`, `Papers.arxiv_1911_03045.removeCoord`,
  `Papers.arxiv_1911_03045.marginalFun`,
  `Papers.arxiv_1911_03045.marginalFun_pullbackBoxIntegrand`: $(s - 1)$-dimensional coordinate
  insertion and deletion, one-dimensional marginal function
  $f_j(x) = \int_{[0, 1]^{s-1}} f(x_1, \dots, x_{j-1}, x, x_{j+1}, \dots, x_s)\,\mathrm{d}x_{-j}$,
  linearity/constant properties, and affine box rescaling.
* `Papers.arxiv_1911_03045.sliceBox`,
  `Papers.arxiv_1911_03045.integral_sliceBox_eq_intervalIntegral_marginalFun`,
  `Papers.arxiv_1911_03045.integral_unitCube_eq_intervalIntegral_marginalFun`,
  `Papers.arxiv_1911_03045.continuousOn_marginalFun`,
  `Papers.arxiv_1911_03045.tendsto_inv_mul_intervalIntegral_marginalFun`: coordinate slice box
  $[0, 1)^{j-1} \times [a, b) \times [0, 1)^{s-j}$, Fubini slice-integral identity, continuity of
  $f_j$ on $[0, 1]$, and right-hand cell-average limit
  $h^{-1} \int_z^{z+h} f_j(t)\,\mathrm{d}t \to f_j(z)$ as $h \to 0^+$.
* `Papers.arxiv_1911_03045.pointwiseMean`, `Papers.arxiv_1911_03045.partitionMean`,
  `Papers.arxiv_1911_03045.sum_filter_mem_Ico_eq_sum_indicator_sliceBox`,
  `Papers.arxiv_1911_03045.card_filter_mem_Ico_eq_pointCount_sliceBox`,
  `Papers.arxiv_1911_03045.partitionMean_eq_indicator_sliceBox_div_pointCount`,
  `Papers.arxiv_1911_03045.card_filter_mem_Ico_notMem_sliceBox_le`: coordinate fiber pointwise
  means $\hat{f}_j(z)$, bin partition means $\tilde{f}_{j,k}$, and discrepancy bounds for boundary
  points in $[0, 1]^s \setminus [0, 1)^s$.
* `Papers.arxiv_1911_03045.regularGrid_card_and_multiplicity`,
  `Papers.arxiv_1911_03045.maximalRankLattice_card_and_multiplicity`,
  `Papers.arxiv_1911_03045.rankOneLattice_isFullyProjectionRegular`,
  `Papers.arxiv_1911_03045.mc_ae_isFullyProjectionRegular`: regular $n$-point grid slice
  factorization, Sloan--Joe maximal-rank and rank-$1$ lattice multiplicity properties, and
  almost-sure full projection regularity of Monte Carlo prefixes.
* `Papers.arxiv_1911_03045.evalMatrix`, `Papers.arxiv_1911_03045.projMatrix`,
  `Papers.arxiv_1911_03045.orthProjMatrix`,
  `Papers.arxiv_1911_03045.evalMatrix_mul_projMatrix`,
  `Papers.arxiv_1911_03045.projMatrix_example_second_coord`: function-evaluation matrix
  $\boldsymbol{\Psi}$, coordinate-selection matrix $P_j$, orthogonal projection matrix
  $\psi_j = \boldsymbol{\Psi} P_j$, and second-coordinate characterization.

## Source correspondence

* Section 1.2 (`Paper_Joshi_Brown_Joe_Arxiv.tex`, lines 66--68): `boxToUnitCube`,
  `pullbackBoxIntegrand`, `integral_Icc_eq_integral_pullbackBoxIntegrand`,
  `marginalFun_pullbackBoxIntegrand`.
* Section 1.3 (marginal definition, Example 1.1, Example 1.2, Eq. (1.3)):
  `insertCoord`, `removeCoord`, `marginalFun`, `pointwiseMean`,
  `regularGrid_card_and_multiplicity`, `maximalRankLattice_card_and_multiplicity`,
  `rankOneLattice_isFullyProjectionRegular`.
* Section 2 (Example 2.1, Eq. (2.2), lines 296--330, 503--515): `evalMatrix`, `projMatrix`,
  `orthProjMatrix`, `evalMatrix_mul_projMatrix`, `projMatrix_example_second_coord`,
  `partitionMean`, `mc_ae_isFullyProjectionRegular`.
* Section 3 (Eq. (3.3), lines 642--655): `sliceBox`,
  `integral_sliceBox_eq_intervalIntegral_marginalFun`,
  `integral_unitCube_eq_intervalIntegral_marginalFun`, `continuousOn_marginalFun`,
  `tendsto_inv_mul_intervalIntegral_marginalFun`.
-/

@[expose] public section

open Filter MeasureTheory Set PaperLib
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_1911_03045

/-! ### 1. Affine Hypercube Reduction -/

section AffineReduction

/-- Coordinatewise affine map $x \mapsto a + (b - a) \odot x$ sending the unit cube $[0, 1]^s$ to
the axis-aligned closed box $[a, b] \subset \mathbb{R}^s$. -/
def boxToUnitCube {s : ℕ} (a b : Fin s → ℝ) (x : Fin s → ℝ) : Fin s → ℝ :=
  fun i ↦ a i + (b i - a i) * x i

theorem boxToUnitCube_def {s : ℕ} (a b : Fin s → ℝ) (x : Fin s → ℝ) :
    boxToUnitCube a b x = fun i ↦ a i + (b i - a i) * x i := rfl

@[simp, grind =] theorem boxToUnitCube_apply {s : ℕ} (a b : Fin s → ℝ) (x : Fin s → ℝ)
    (i : Fin s) : boxToUnitCube a b x i = a i + (b i - a i) * x i := rfl

/-- When $a_i \le b_i$ for all $i$, `boxToUnitCube a b` maps $[0, 1]^s$ into $[a, b]$. -/
theorem boxToUnitCube_mem_Icc {s : ℕ} {a b x : Fin s → ℝ} (hab : ∀ i, a i ≤ b i)
    (hx : x ∈ Set.Icc (0 : Fin s → ℝ) 1) : boxToUnitCube a b x ∈ Set.Icc a b :=
  ⟨fun i ↦ by have hx0 : 0 ≤ x i := hx.1 i; dsimp only [boxToUnitCube_apply]; nlinarith [hab i],
   fun i ↦ by have hx1 : x i ≤ 1 := hx.2 i; dsimp only [boxToUnitCube_apply]; nlinarith [hab i]⟩

/-- Jacobian-rescaled pullback integrand $(\prod_{i=1}^s (b_i - a_i)) \, g(a + (b - a) \odot x)$
on $[0, 1]^s$ associated to $g : \mathbb{R}^s \to \mathbb{R}$ on $[a, b]$. -/
def pullbackBoxIntegrand {s : ℕ} (a b : Fin s → ℝ) (g : (Fin s → ℝ) → ℝ) (x : Fin s → ℝ) : ℝ :=
  (∏ i : Fin s, (b i - a i)) * g (boxToUnitCube a b x)

theorem pullbackBoxIntegrand_def {s : ℕ} (a b : Fin s → ℝ) (g : (Fin s → ℝ) → ℝ)
    (x : Fin s → ℝ) :
    pullbackBoxIntegrand a b g x = (∏ i : Fin s, (b i - a i)) * g (boxToUnitCube a b x) := rfl

@[simp, grind =] theorem pullbackBoxIntegrand_apply {s : ℕ} (a b : Fin s → ℝ)
    (g : (Fin s → ℝ) → ℝ) (x : Fin s → ℝ) :
    pullbackBoxIntegrand a b g x = (∏ i : Fin s, (b i - a i)) * g (boxToUnitCube a b x) := rfl

private noncomputable def boxToUnitCubeHomeomorph {s : ℕ} {a b : Fin s → ℝ}
    (hab : ∀ i, a i < b i) : (Fin s → ℝ) ≃ₜ (Fin s → ℝ) where
  toFun := boxToUnitCube a b
  invFun w i := (w i - a i) / (b i - a i)
  left_inv x := funext fun i ↦ by
    have hne : b i - a i ≠ 0 := sub_ne_zero.mpr (hab i).ne'
    dsimp only [boxToUnitCube_apply]; field_simp [hne]; ring
  right_inv w := funext fun i ↦ by
    have hne : b i - a i ≠ 0 := sub_ne_zero.mpr (hab i).ne'
    dsimp only [boxToUnitCube_apply]; field_simp [hne]; ring
  continuous_toFun := continuous_pi fun i ↦ by dsimp only [boxToUnitCube_apply]; fun_prop
  continuous_invFun := continuous_pi fun i ↦ by fun_prop

private lemma preimage_boxToUnitCube_Icc {s : ℕ} {a b : Fin s → ℝ} (hab : ∀ i, a i < b i) :
    boxToUnitCube a b ⁻¹' Set.Icc a b = Set.Icc (0 : Fin s → ℝ) 1 := by
  ext x; simp only [Set.mem_preimage, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply,
    boxToUnitCube_apply]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩ <;>
    (have hd := sub_pos.mpr (hab i); nlinarith [h1 i, h2 i])

private lemma map_boxToUnitCube_volume {s : ℕ} {a b : Fin s → ℝ} (hab : ∀ i, a i < b i) :
    Measure.map (boxToUnitCube a b) (volume : Measure (Fin s → ℝ)) =
      ENNReal.ofReal (∏ i : Fin s, (b i - a i))⁻¹ • (volume : Measure (Fin s → ℝ)) := by
  let M : Matrix (Fin s) (Fin s) ℝ := Matrix.diagonal fun i ↦ b i - a i
  have hdet : M.det = ∏ i : Fin s, (b i - a i) := Matrix.det_diagonal
  have hdet_pos : 0 < M.det := hdet ▸ Finset.prod_pos fun i _ ↦ sub_pos.mpr (hab i)
  have hcomp : boxToUnitCube a b = (fun u : Fin s → ℝ ↦ a + u) ∘ Matrix.toLin' M := by
    ext x i; simp [M, boxToUnitCube_apply, Matrix.diagonal_toLin']
  rw [hcomp, ← Measure.map_map
      (Continuous.measurable (f := fun u : Fin s → ℝ ↦ a + u) (by fun_prop))
      (Continuous.measurable (LinearMap.continuous_on_pi _)),
    Real.map_matrix_volume_pi_eq_smul_volume_pi hdet_pos.ne', Measure.map_smul,
    map_add_left_eq_self, abs_inv, abs_of_pos hdet_pos, hdet]
  fun_prop

/-- **Affine hypercube integral reduction**: for $a, b \in \mathbb{R}^s$ with $a_i < b_i$ for all
$i$, the Lebesgue integral of any $g : \mathbb{R}^s \to \mathbb{R}$ over $[a, b]$ equals the
integral of `pullbackBoxIntegrand a b g` over the unit hypercube $[0, 1]^s$. -/
theorem integral_Icc_eq_integral_pullbackBoxIntegrand {s : ℕ} {a b : Fin s → ℝ}
    (hab : ∀ i, a i < b i) (g : (Fin s → ℝ) → ℝ) :
    ∫ w in Set.Icc a b, g w =
      ∫ x in Set.Icc (0 : Fin s → ℝ) 1, pullbackBoxIntegrand a b g x := by
  let e : (Fin s → ℝ) ≃ᵐ (Fin s → ℝ) := (boxToUnitCubeHomeomorph hab).toMeasurableEquiv
  have he_coe : (e : (Fin s → ℝ) → (Fin s → ℝ)) = boxToUnitCube a b := rfl
  have hprod_pos : 0 < ∏ i : Fin s, (b i - a i) :=
    Finset.prod_pos fun i _ ↦ sub_pos.mpr (hab i)
  have hint : ∫ x in Set.Icc (0 : Fin s → ℝ) 1, g (boxToUnitCube a b x) =
      (∏ i : Fin s, (b i - a i))⁻¹ * ∫ w in Set.Icc a b, g w := by
    rw [← preimage_boxToUnitCube_Icc hab, ← he_coe, ← setIntegral_map_equiv e g (Set.Icc a b),
      he_coe, map_boxToUnitCube_volume hab, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hprod_pos.le), smul_eq_mul]
  simp_rw [pullbackBoxIntegrand_apply]
  rw [integral_const_mul, hint, ← mul_assoc, mul_inv_cancel₀ hprod_pos.ne', one_mul]

end AffineReduction

/-! ### 2. Coordinate Insertion, Marginal Function, Slice Boxes, Fubini, and Continuity -/

section MarginalFunction

/-- Insert real coordinate `x` at index `j : Fin s` and fill the remaining $s - 1$ coordinates in
increasing order from `u : Fin (s - 1) → ℝ`. -/
def insertCoord {s : ℕ} (j : Fin s) (x : ℝ) (u : Fin (s - 1) → ℝ) : Fin s → ℝ :=
  let h : (s - 1) + 1 = s := Nat.sub_add_cancel j.pos
  let j' : Fin ((s - 1) + 1) := Fin.cast h.symm j
  fun i ↦ @Fin.insertNth (s - 1) (fun _ ↦ ℝ) j' x u (Fin.cast h.symm i)

theorem insertCoord_def {s : ℕ} (j : Fin s) (x : ℝ) (u : Fin (s - 1) → ℝ) :
    insertCoord j x u = fun i ↦ @Fin.insertNth (s - 1) (fun _ ↦ ℝ)
      (Fin.cast (Nat.sub_add_cancel j.pos).symm j) x u
      (Fin.cast (Nat.sub_add_cancel j.pos).symm i) := rfl

@[simp, grind =] theorem insertCoord_self {s : ℕ} (j : Fin s) (x : ℝ) (u : Fin (s - 1) → ℝ) :
    insertCoord j x u j = x := by simp [insertCoord_def]

@[simp, grind =] theorem insertCoord_succAbove {s : ℕ} (j : Fin s) (x : ℝ)
    (u : Fin (s - 1) → ℝ) (k : Fin (s - 1)) :
    insertCoord j x u (Fin.cast (Nat.sub_add_cancel j.pos)
      ((Fin.cast (Nat.sub_add_cancel j.pos).symm j).succAbove k)) = u k := by
  simp [insertCoord_def]

/-- Explicit coordinatewise formula for `insertCoord j x u i` by comparing `i` and `j`. -/
theorem insertCoord_apply {s : ℕ} (j : Fin s) (x : ℝ) (u : Fin (s - 1) → ℝ) (i : Fin s) :
    insertCoord j x u i =
      if hlt : i < j then u ⟨i.val, by have := j.isLt; omega⟩
      else if heq : i = j then x
      else u ⟨i.val - 1, by
        have := i.isLt
        have : j.val < i.val := lt_of_le_of_ne (not_lt.mp hlt) (fun hv ↦ heq (Fin.ext hv.symm))
        omega⟩ := by
  let hs : (s - 1) + 1 = s := Nat.sub_add_cancel j.pos
  let j' : Fin ((s - 1) + 1) := Fin.cast hs.symm j
  let i' : Fin ((s - 1) + 1) := Fin.cast hs.symm i
  change @Fin.insertNth (s - 1) (fun _ ↦ ℝ) j' x u i' = _
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · let k : Fin (s - 1) := ⟨i.val, by have := j.isLt; omega⟩
    have hi' : i' = j'.succAbove k := by
      ext
      rw [Fin.succAbove_of_castSucc_lt]
      · rfl
      · exact hlt
    rw [dite_eq_left hlt, hi', Fin.insertNth_apply_succAbove]
  · simp [i', j']
  · have hnlt : ¬ i < j := not_lt.mpr hgt.le
    have hne : i ≠ j := hgt.ne'
    let k : Fin (s - 1) := ⟨i.val - 1, by have := i.isLt; have : j.val < i.val := hgt; omega⟩
    have hi' : i' = j'.succAbove k := by
      ext; rw [Fin.succAbove_of_le_castSucc]
      · change i.val = (i.val - 1) + 1; have : j.val < i.val := hgt; omega
      · change j.val ≤ i.val - 1; have : j.val < i.val := hgt; omega
    rw [dite_eq_right hnlt, dite_eq_right hne, hi', Fin.insertNth_apply_succAbove]

/-- When $x \in [0, 1]$ and $u \in [0, 1]^{s-1}$, `insertCoord j x u` belongs to $[0, 1]^s$. -/
theorem insertCoord_mem_Icc {s : ℕ} (j : Fin s) {x : ℝ} {u : Fin (s - 1) → ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : Fin (s - 1) → ℝ) 1) :
    insertCoord j x u ∈ Set.Icc (0 : Fin s → ℝ) 1 := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> rw [insertCoord_apply] <;> split_ifs
  · exact hu.1 _
  · exact hx.1
  · exact hu.1 _
  · exact hu.2 _
  · exact hx.2
  · exact hu.2 _

/-- Joint continuity of `(x, u) ↦ insertCoord j x u`. -/
@[continuity, fun_prop] theorem continuous_insertCoord {s : ℕ} (j : Fin s) :
    Continuous (fun p : ℝ × (Fin (s - 1) → ℝ) ↦ insertCoord j p.1 p.2) := by
  refine continuous_pi fun i ↦ ?_
  simp only [insertCoord_apply]
  split_ifs
  · exact (continuous_apply _).comp continuous_snd
  · exact continuous_fst
  · exact (continuous_apply _).comp continuous_snd

private noncomputable def insertCoordMeasurableEquiv {s : ℕ} (j : Fin s) :
    (ℝ × (Fin (s - 1) → ℝ)) ≃ᵐ (Fin s → ℝ) :=
  let hs : (s - 1) + 1 = s := Nat.sub_add_cancel j.pos
  let j' : Fin ((s - 1) + 1) := Fin.cast hs.symm j
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((s - 1) + 1) ↦ ℝ) j').symm).trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin s ↦ ℝ) (finCongr hs))

private lemma insertCoordMeasurableEquiv_apply {s : ℕ} (j : Fin s) (p : ℝ × (Fin (s - 1) → ℝ)) :
    insertCoordMeasurableEquiv j p = insertCoord j p.1 p.2 := by
  ext i
  simp [insertCoordMeasurableEquiv, insertCoord_def, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply, finCongr_symm]

private lemma measurePreserving_insertCoord {s : ℕ} (j : Fin s) :
    MeasurePreserving (insertCoordMeasurableEquiv j)
      ((volume : Measure ℝ).prod (volume : Measure (Fin (s - 1) → ℝ)))
      (volume : Measure (Fin s → ℝ)) :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin s ↦ ℝ)
    (finCongr (Nat.sub_add_cancel j.pos))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin ((s - 1) + 1) ↦ ℝ)
      (Fin.cast (Nat.sub_add_cancel j.pos).symm j)).symm _)

/-- One-dimensional marginal function
$f_j(x) = \int_{[0, 1]^{s-1}} f(x_1, \dots, x_{j-1}, x, x_{j+1}, \dots, x_s)\,\mathrm{d}x_{-j}$. -/
noncomputable def marginalFun {s : ℕ} (f : (Fin s → ℝ) → ℝ) (j : Fin s) (x : ℝ) : ℝ :=
  ∫ u in Set.Icc (0 : Fin (s - 1) → ℝ) 1, f (insertCoord j x u)

theorem marginalFun_def {s : ℕ} (f : (Fin s → ℝ) → ℝ) (j : Fin s) (x : ℝ) :
    marginalFun f j x = ∫ u in Set.Icc (0 : Fin (s - 1) → ℝ) 1, f (insertCoord j x u) := rfl

@[simp, grind =] theorem marginalFun_zero {s : ℕ} (j : Fin s) (x : ℝ) :
    marginalFun (0 : (Fin s → ℝ) → ℝ) j x = 0 := by simp [marginalFun_def]

@[simp] theorem marginalFun_const {s : ℕ} (c : ℝ) (j : Fin s) (x : ℝ) :
    marginalFun (fun _ : Fin s → ℝ ↦ c) j x = c := by
  have hvol : volume.real (Set.Icc (0 : Fin (s - 1) → ℝ) 1) = 1 := by
    rw [measureReal_def, Real.volume_Icc_pi]; simp
  rw [marginalFun_def, setIntegral_const, hvol, smul_eq_mul, one_mul]

@[simp, grind =] theorem marginalFun_smul {s : ℕ} (c : ℝ) (f : (Fin s → ℝ) → ℝ) (j : Fin s)
    (x : ℝ) : marginalFun (c • f) j x = c * marginalFun f j x := by
  simp only [marginalFun_def, Pi.smul_apply, smul_eq_mul, integral_const_mul]

/-- Addition commutes with `marginalFun` when the fiber slices are integrable on $[0, 1]^{s-1}$. -/
theorem marginalFun_add {s : ℕ} {f₁ f₂ : (Fin s → ℝ) → ℝ} (j : Fin s) (x : ℝ)
    (hf₁ : IntegrableOn (fun u ↦ f₁ (insertCoord j x u)) (Set.Icc (0 : Fin (s - 1) → ℝ) 1) volume)
    (hf₂ : IntegrableOn (fun u ↦ f₂ (insertCoord j x u)) (Set.Icc (0 : Fin (s - 1) → ℝ) 1) volume) :
    marginalFun (f₁ + f₂) j x = marginalFun f₁ j x + marginalFun f₂ j x := by
  simp only [marginalFun_def, Pi.add_apply]; exact integral_add hf₁ hf₂

/-- Dropping the $j$-th coordinate from a vector `v : Fin s → α` yields a vector in
`Fin (s - 1) → α`. -/
def removeCoord {s : ℕ} {α : Type*} (j : Fin s) (v : Fin s → α) : Fin (s - 1) → α :=
  fun k ↦ v (Fin.cast (Nat.sub_add_cancel j.pos)
    ((Fin.cast (Nat.sub_add_cancel j.pos).symm j).succAbove k))

theorem removeCoord_def {s : ℕ} {α : Type*} (j : Fin s) (v : Fin s → α) :
    removeCoord j v = fun k ↦ v (Fin.cast (Nat.sub_add_cancel j.pos)
      ((Fin.cast (Nat.sub_add_cancel j.pos).symm j).succAbove k)) := rfl

@[simp, grind =] theorem removeCoord_insertCoord {s : ℕ} (j : Fin s) (x : ℝ)
    (u : Fin (s - 1) → ℝ) : removeCoord j (insertCoord j x u) = u := by
  ext k; simp [removeCoord_def]

@[simp, grind =] theorem insertCoord_self_removeCoord {s : ℕ} (j : Fin s) (v : Fin s → ℝ) :
    insertCoord j (v j) (removeCoord j v) = v := by
  let hs : (s - 1) + 1 = s := Nat.sub_add_cancel j.pos
  let j' : Fin ((s - 1) + 1) := Fin.cast hs.symm j
  ext i
  have hi : i = Fin.cast hs (Fin.cast hs.symm i) := by ext; rfl
  rw [hi]
  refine Fin.succAboveCases j' ?_ ?_ (Fin.cast hs.symm i)
  · have hj : Fin.cast hs j' = j := by ext; rfl
    rw [hj, insertCoord_self]
  · intro k; rw [insertCoord_succAbove, removeCoord_def]

/-- **Marginal affine box reduction**: for $a_i < b_i$, the $j$-th marginal of
`pullbackBoxIntegrand a b g` at $x \in \mathbb{R}$ rescales the $(s - 1)$-dimensional marginal
integral of $g$ over $[a_{-j}, b_{-j}]$ at $w_j = a_j + (b_j - a_j) x$ by the factor $b_j - a_j$. -/
theorem marginalFun_pullbackBoxIntegrand {s : ℕ} {a b : Fin s → ℝ} (hab : ∀ i, a i < b i)
    (g : (Fin s → ℝ) → ℝ) (j : Fin s) (x : ℝ) :
    marginalFun (pullbackBoxIntegrand a b g) j x =
      (b j - a j) * ∫ wRem in Set.Icc (removeCoord j a) (removeCoord j b),
        g (insertCoord j (a j + (b j - a j) * x) wRem) := by
  let hs : (s - 1) + 1 = s := Nat.sub_add_cancel j.pos
  let j' : Fin ((s - 1) + 1) := Fin.cast hs.symm j
  have hab_rem : ∀ k : Fin (s - 1), removeCoord j a k < removeCoord j b k := fun _ ↦ hab _
  have hprod_split : (∏ i : Fin s, (b i - a i)) =
      (b j - a j) * ∏ k : Fin (s - 1), (removeCoord j b k - removeCoord j a k) := by
    rw [← (finCongr hs).prod_comp (fun i ↦ b i - a i), Fin.prod_univ_succAbove _ j']; congr 1
  have hbox_insert (u : Fin (s - 1) → ℝ) : boxToUnitCube a b (insertCoord j x u) =
      insertCoord j (a j + (b j - a j) * x)
        (boxToUnitCube (removeCoord j a) (removeCoord j b) u) := by
    refine (insertCoord_self_removeCoord j (boxToUnitCube a b (insertCoord j x u))).symm.trans ?_
    congr 1
    · simp [boxToUnitCube_apply]
    · ext k; simp [removeCoord_def, boxToUnitCube_apply]
  rw [marginalFun_def, integral_Icc_eq_integral_pullbackBoxIntegrand hab_rem]
  simp_rw [pullbackBoxIntegrand_apply, hbox_insert, hprod_split, mul_assoc]
  rw [integral_const_mul]

/-- Half-open coordinate slice box $[0, 1)^{j-1} \times [a, b) \times [0, 1)^{s-j}$ in
$\mathbb{R}^s$. -/
def sliceBox {s : ℕ} (j : Fin s) (a b : ℝ) : Set (Fin s → ℝ) :=
  NumberTheory.Discrepancy.axisBox (Function.update (0 : Fin s → ℝ) j a)
    (Function.update (1 : Fin s → ℝ) j b)

theorem sliceBox_def {s : ℕ} (j : Fin s) (a b : ℝ) :
    sliceBox j a b = NumberTheory.Discrepancy.axisBox (Function.update (0 : Fin s → ℝ) j a)
      (Function.update (1 : Fin s → ℝ) j b) := rfl

@[simp, grind =] theorem mem_sliceBox {s : ℕ} {j : Fin s} {a b : ℝ} {z : Fin s → ℝ} :
    z ∈ sliceBox j a b ↔ z j ∈ Set.Ico a b ∧ ∀ i, i ≠ j → z i ∈ Set.Ico (0 : ℝ) 1 := by
  rw [sliceBox_def, NumberTheory.Discrepancy.mem_axisBox]
  refine ⟨fun h ↦ ⟨by simpa using h j, fun i hi ↦ by simpa [hi] using h i⟩, fun ⟨hj, hi⟩ i ↦ ?_⟩
  by_cases h : i = j
  · subst h; simpa
  · simpa [h] using hi i h

/-- For $0 \le a \le b \le 1$, every point of `sliceBox j a b` belongs to $[0, 1]^s$. -/
theorem sliceBox_subset_Icc {s : ℕ} (j : Fin s) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    sliceBox j a b ⊆ Set.Icc (0 : Fin s → ℝ) 1 := fun z hz ↦ by
  rw [mem_sliceBox] at hz
  exact ⟨fun i ↦ by by_cases h : i = j <;> [exact h ▸ ha.trans hz.1.1; exact (hz.2 i h).1],
    fun i ↦ by by_cases h : i = j <;> [exact h ▸ hz.1.2.le.trans hb; exact (hz.2 i h).2.le]⟩

/-- Real-valued Lebesgue measure of `sliceBox j a b` equals $b - a$ when $a \le b$. -/
theorem volume_real_sliceBox {s : ℕ} (j : Fin s) {a b : ℝ} (hab : a ≤ b) :
    volume.real (sliceBox j a b) = b - a := by
  have hle : ∀ i : Fin s, Function.update (0 : Fin s → ℝ) j a i ≤
      Function.update (1 : Fin s → ℝ) j b i := fun i ↦ by
    by_cases hij : i = j
    · subst hij; simpa using hab
    · simp [hij]
  rw [sliceBox_def, NumberTheory.Discrepancy.volume_real_axisBox hle,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have herase : ∏ i ∈ Finset.univ.erase j,
      (Function.update (1 : Fin s → ℝ) j b i - Function.update (0 : Fin s → ℝ) j a i) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  simp [herase]

private lemma preimage_insertCoord_sliceBox {s : ℕ} (j : Fin s) (a b : ℝ) :
    insertCoordMeasurableEquiv j ⁻¹' sliceBox j a b =
      Set.Ico a b ×ˢ MeasureTheory.unitCube (s - 1) := by
  ext ⟨x, u⟩
  simp only [Set.mem_preimage, insertCoordMeasurableEquiv_apply, mem_sliceBox, Set.mem_prod,
    MeasureTheory.mem_unitCube, insertCoord_self, and_congr_right_iff]
  intro _
  let hs : (s - 1) + 1 = s := Nat.sub_add_cancel j.pos
  let j' : Fin ((s - 1) + 1) := Fin.cast hs.symm j
  refine ⟨fun h k ↦ ?_, fun h i hij ↦ ?_⟩
  · let i : Fin s := Fin.cast hs (j'.succAbove k)
    have hij : i ≠ j := fun heq ↦
      Fin.succAbove_ne j' k (Fin.ext (by simpa [i, j'] using congrArg Fin.val heq))
    have hmem := h i hij
    rwa [insertCoord_succAbove] at hmem
  · let i' : Fin ((s - 1) + 1) := Fin.cast hs.symm i
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq
      (show i' ≠ j' from fun heq ↦ hij (Fin.ext (by simpa [i', j'] using congrArg Fin.val heq)))
    have hi_eq : i = Fin.cast hs (j'.succAbove k) :=
      Fin.ext (by simpa [i'] using congrArg Fin.val hk.symm)
    rw [hi_eq, insertCoord_succAbove]; exact h k

private lemma unitCube_ae_eq_Icc {d : ℕ} :
    MeasureTheory.unitCube d =ᵐ[volume] Set.Icc (0 : Fin d → ℝ) 1 := by
  have hbox : MeasureTheory.unitCube d = NumberTheory.Discrepancy.axisBox 0 1 := by
    ext z; simp [MeasureTheory.mem_unitCube, NumberTheory.Discrepancy.mem_axisBox]
  rw [hbox]
  exact ae_eq_of_subset_of_measure_ge
    (fun _ hz ↦ ⟨fun i ↦ (NumberTheory.Discrepancy.mem_axisBox.mp hz i).1,
      fun i ↦ (NumberTheory.Discrepancy.mem_axisBox.mp hz i).2.le⟩)
    (by rw [Real.volume_Icc_pi, NumberTheory.Discrepancy.axisBox_def, Real.volume_pi_Ico])
    (NumberTheory.Discrepancy.measurableSet_axisBox 0 1).nullMeasurableSet
    isCompact_Icc.measure_lt_top.ne

/-- **Fubini slice-integral identity**: for $0 \le a \le b \le 1$ and $f$ integrable on $[0, 1]^s$,
the integral of $f$ over `sliceBox j a b` equals $\int_a^b f_j(x)\,\mathrm{d}x$. -/
theorem integral_sliceBox_eq_intervalIntegral_marginalFun {s : ℕ} (j : Fin s)
    {f : (Fin s → ℝ) → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hf : IntegrableOn f (Set.Icc (0 : Fin s → ℝ) 1) volume) :
    ∫ z in sliceBox j a b, f z = ∫ x in a..b, marginalFun f j x := by
  let e := insertCoordMeasurableEquiv j
  have hmp := measurePreserving_insertCoord j
  have hf_prod : IntegrableOn (fun p ↦ f (e p))
      (Set.Ico a b ×ˢ MeasureTheory.unitCube (s - 1))
      ((volume : Measure ℝ).prod (volume : Measure (Fin (s - 1) → ℝ))) := by
    change IntegrableOn (f ∘ e) _ _; rw [← preimage_insertCoord_sliceBox j a b]
    exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr
      (hf.mono_set (sliceBox_subset_Icc j ha hb))
  rw [← hmp.map_eq, setIntegral_map_equiv, preimage_insertCoord_sliceBox j a b,
    setIntegral_prod (fun p ↦ f (e p)) hf_prod]
  have h1 : (∫ x in Set.Ico a b, ∫ u in MeasureTheory.unitCube (s - 1), f (e (x, u))) =
      ∫ x in Set.Ico a b, marginalFun f j x :=
    setIntegral_congr_fun measurableSet_Ico fun x _ ↦ by
      have he_eq : ∀ u : Fin (s - 1) → ℝ, e (x, u) = insertCoord j x u :=
        fun u ↦ insertCoordMeasurableEquiv_apply j (x, u)
      simp_rw [he_eq]; rw [setIntegral_congr_set unitCube_ae_eq_Icc, marginalFun_def]
  rw [h1, intervalIntegral.integral_of_le hab, setIntegral_congr_set Ico_ae_eq_Ioc.symm]

/-- Full-cube Fubini corollary: for $f$ integrable on $[0, 1]^s$, the integral of $f$ over
$[0, 1]^s$ equals $\int_0^1 f_j(x)\,\mathrm{d}x$. -/
theorem integral_unitCube_eq_intervalIntegral_marginalFun {s : ℕ} (j : Fin s)
    {f : (Fin s → ℝ) → ℝ} (hf : IntegrableOn f (Set.Icc (0 : Fin s → ℝ) 1) volume) :
    ∫ z in Set.Icc (0 : Fin s → ℝ) 1, f z = ∫ x in (0 : ℝ)..1, marginalFun f j x := by
  have hslice_eq : sliceBox j 0 1 = MeasureTheory.unitCube s := by
    ext z; simp only [mem_sliceBox, mem_Ico, ne_eq, MeasureTheory.mem_unitCube]
    exact ⟨fun ⟨hj, hi⟩ i ↦ by by_cases h : i = j <;> [exact h ▸ hj; exact hi i h],
      fun h ↦ ⟨h j, fun i _ ↦ h i⟩⟩
  rw [← setIntegral_congr_set (hslice_eq ▸ unitCube_ae_eq_Icc)]
  exact integral_sliceBox_eq_intervalIntegral_marginalFun j le_rfl zero_le_one le_rfl hf

/-- **Continuity of the marginal function**: if $f$ is continuous on $[0, 1]^s$, then
`marginalFun f j` is continuous on $[0, 1]$. -/
theorem continuousOn_marginalFun {s : ℕ} {f : (Fin s → ℝ) → ℝ} (j : Fin s)
    (hf : ContinuousOn f (Set.Icc (0 : Fin s → ℝ) 1)) :
    ContinuousOn (marginalFun f j) (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have : IsFiniteMeasure
      ((volume : Measure (Fin (s - 1) → ℝ)).restrict (Set.Icc (0 : Fin (s - 1) → ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ B) ?_ ?_
    (integrable_const B) ?_
  · exact fun x hx ↦ (hf.comp
      ((continuous_insertCoord j).comp (continuous_const.prodMk continuous_id)).continuousOn
      fun u hu ↦ insertCoord_mem_Icc j hx hu).aestronglyMeasurable measurableSet_Icc
  · exact fun x hx ↦ (ae_restrict_mem measurableSet_Icc).mono fun u hu ↦
      hB (insertCoord j x u) (insertCoord_mem_Icc j hx hu)
  · exact (ae_restrict_mem measurableSet_Icc).mono fun u hu x hx ↦ hf.comp
      ((continuous_insertCoord j).comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun y hy ↦ insertCoord_mem_Icc j hy hu) x hx

/-- **Right-hand cell-average limit of the marginal function**: if $f$ is continuous on $[0, 1]^s$
and $z \in [0, 1)$, then $h^{-1} \int_z^{z+h} f_j(t)\,\mathrm{d}t \to f_j(z)$ as $h \to 0^+$. -/
theorem tendsto_inv_mul_intervalIntegral_marginalFun {s : ℕ} {f : (Fin s → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : Fin s → ℝ) 1)) (j : Fin s) {z : ℝ}
    (hz : z ∈ Set.Ico (0 : ℝ) 1) :
    Filter.Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ t in z..(z + h), marginalFun f j t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (marginalFun f j z)) := by
  have hg_cont : ContinuousOn (marginalFun f j) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_marginalFun j hf
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hδ_z⟩ := Metric.continuousWithinAt_iff.mp
    (hg_cont z ⟨hz.1, hz.2.le⟩) (ε / 2) (by positivity)
  have hδ₀ : 0 < min δ (1 - z) := lt_min hδ (sub_pos.mpr hz.2)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ₀)] with h hh0 hhδ
  have hzh1 : z + h ≤ 1 := by linarith [hhδ.trans_le (min_le_right δ (1 - z))]
  have hsub : Set.Icc z (z + h) ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦ ⟨hz.1.trans ht.1, ht.2.trans hzh1⟩
  have hh_pos : 0 < h := hh0
  have hint : IntervalIntegrable (marginalFun f j) volume z (z + h) :=
    (hg_cont.mono hsub).intervalIntegrable_of_Icc (by linarith)
  have hconst : h⁻¹ * (∫ _ in z..(z + h), marginalFun f j z) = marginalFun f j z := by
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hh_pos.ne', one_mul]
  rw [Real.dist_eq, ← hconst, ← mul_sub,
    ← intervalIntegral.integral_sub hint intervalIntegrable_const,
    abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
  have hbound : |∫ t in z..(z + h), (marginalFun f j t - marginalFun f j z)| ≤ (ε / 2) * h := by
    simpa [Real.norm_eq_abs, abs_of_pos hh_pos, mul_comm] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := z) (b := z + h) (C := ε / 2)
        (f := fun t ↦ marginalFun f j t - marginalFun f j z) fun t ht ↦ by
          rw [Set.uIoc_of_le (by linarith)] at ht
          have htdist : dist t z < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
            linarith [ht.2, hhδ.trans_le (min_le_left δ (1 - z))]
          exact (Real.dist_eq _ _ ▸ hδ_z ⟨hz.1.trans ht.1.le, ht.2.trans hzh1⟩ htdist).le
  have hmul := mul_le_mul_of_nonneg_left hbound (inv_pos.mpr hh_pos).le
  have hsimp : h⁻¹ * ((ε / 2) * h) = ε / 2 := by field_simp [hh_pos.ne']
  linarith

end MarginalFunction

/-! ### 3. Pointwise Mean, Partition Mean, and Slice-Box Discrepancy Bridge -/

section PointwiseAndPartitionMeans

private lemma sum_and_card_filter_comp_equiv {ι' ι : Type*} [Fintype ι'] [Fintype ι]
    (e : ι' ≃ ι) (p : ι → Prop) [DecidablePred p] [DecidablePred (fun i' ↦ p (e i'))]
    (g : ι → ℝ) :
    (∑ i' ∈ Finset.univ.filter (fun i' ↦ p (e i')), g (e i')) =
      (∑ i ∈ Finset.univ.filter p, g i) ∧
    (Finset.univ.filter (fun i' ↦ p (e i'))).card = (Finset.univ.filter p).card :=
  ⟨Finset.sum_bij (fun i' _ ↦ e i')
    (fun _ hi' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi').2⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun i hi ↦ ⟨e.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa using (Finset.mem_filter.mp hi).2⟩, e.apply_symm_apply i⟩)
    (fun _ _ ↦ rfl),
   Finset.card_bij (fun i' _ ↦ e i')
    (fun _ hi' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi').2⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun i hi ↦ ⟨e.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa using (Finset.mem_filter.mp hi).2⟩, e.apply_symm_apply i⟩)⟩

private lemma filter_mean_of_subtype_equiv {ι : Type*} [Fintype ι] {m : ℕ}
    (p : ι → Prop) [DecidablePred p] (g : ι → ℝ) (e : {i : ι // p i} ≃ Fin m) :
    (∑ i ∈ Finset.univ.filter p, g i) / ((Finset.univ.filter p).card : ℝ) =
      (1 / (m : ℝ)) * ∑ r : Fin m, g (e.symm r).1 := by
  let S := Finset.univ.filter p
  let eS : S ≃ Fin m :=
    (Equiv.subtypeEquivRight fun i ↦
      Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))).trans e
  have hcard : S.card = m := by simpa [Fintype.card_coe] using Fintype.card_congr eS
  have hsum : (∑ i ∈ S, g i) = ∑ r : Fin m, g (e.symm r).1 := by
    rw [← Finset.sum_coe_sort S]
    exact (eS.symm.sum_comp (fun x : S ↦ g x.1)).symm
  rw [hsum, hcard, one_div_mul_eq_div]

/-- Empirical pointwise mean
$\hat{f}_j(z) = |\{i : P_{i,j} = z\}|^{-1} \sum_{i : P_{i,j} = z} f(P_i)$ over the fiber of sample
points whose $j$-th coordinate equals $z$ (`0` when the fiber is empty). -/
noncomputable def pointwiseMean {ι : Type*} [Fintype ι] {s : ℕ} (P : ι → Fin s → ℝ)
    (f : (Fin s → ℝ) → ℝ) (j : Fin s) (z : ℝ) : ℝ := by
  classical
  exact (∑ i ∈ Finset.univ.filter (fun i ↦ P i j = z), f (P i)) /
    ((Finset.univ.filter (fun i ↦ P i j = z)).card : ℝ)

theorem pointwiseMean_def {ι : Type*} [Fintype ι] {s : ℕ} (P : ι → Fin s → ℝ)
    (f : (Fin s → ℝ) → ℝ) (j : Fin s) (z : ℝ) :
    pointwiseMean P f j z = by
      classical
      exact (∑ i ∈ Finset.univ.filter (fun i ↦ P i j = z), f (P i)) /
        ((Finset.univ.filter (fun i ↦ P i j = z)).card : ℝ) := rfl

@[simp] theorem pointwiseMean_eq_div_filter {ι : Type*} [Fintype ι] {s : ℕ} (P : ι → Fin s → ℝ)
    (f : (Fin s → ℝ) → ℝ) (j : Fin s) (z : ℝ) [DecidablePred (fun i : ι ↦ P i j = z)] :
    pointwiseMean P f j z =
      (∑ i ∈ Finset.univ.filter (fun i ↦ P i j = z), f (P i)) /
        ((Finset.univ.filter (fun i ↦ P i j = z)).card : ℝ) := by
  rw [pointwiseMean_def]; convert rfl

/-- On any nonempty coordinate fiber, `pointwiseMean` reproduces constant functions. -/
theorem pointwiseMean_const {ι : Type*} [Fintype ι] {s : ℕ} (P : ι → Fin s → ℝ) (c : ℝ)
    (j : Fin s) {z : ℝ} (hne : ∃ i : ι, P i j = z) :
    pointwiseMean P (fun _ ↦ c) j z = c := by
  classical
  obtain ⟨i₀, hi₀⟩ := hne
  have hpos : 0 < (Finset.univ.filter (fun i : ι ↦ P i j = z)).card :=
    Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  rw [pointwiseMean_eq_div_filter, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr hpos.ne')]

/-- Reindexing along `e : ι' ≃ ι` preserves `pointwiseMean`. -/
@[grind =] theorem pointwiseMean_comp_equiv {ι' ι : Type*} [Fintype ι'] [Fintype ι] {s : ℕ}
    (P : ι → Fin s → ℝ) (f : (Fin s → ℝ) → ℝ) (j : Fin s) (z : ℝ) (e : ι' ≃ ι) :
    pointwiseMean (P ∘ e) f j z = pointwiseMean P f j z := by
  classical
  obtain ⟨hsum, hcard⟩ := sum_and_card_filter_comp_equiv e (fun i ↦ P i j = z) (fun i ↦ f (P i))
  rw [pointwiseMean_eq_div_filter, pointwiseMean_eq_div_filter]
  simp only [Function.comp_apply, hsum, hcard]

/-- Under a fiber equivalence `e : {i : ι // P i j = z} ≃ Fin m`, `pointwiseMean` equals
$(1 / m) \sum_{r : \mathrm{Fin}\,m} f(P(e^{-1}(r)))$. -/
theorem pointwiseMean_of_fiberEquiv {ι : Type*} [Fintype ι] {s m : ℕ} (P : ι → Fin s → ℝ)
    (f : (Fin s → ℝ) → ℝ) (j : Fin s) (z : ℝ) (e : {i : ι // P i j = z} ≃ Fin m) :
    pointwiseMean P f j z = (1 / (m : ℝ)) * ∑ r : Fin m, f (P (e.symm r).1) := by
  classical
  rw [pointwiseMean_eq_div_filter]
  exact filter_mean_of_subtype_equiv (fun i ↦ P i j = z) (fun i ↦ f (P i)) e

/-- Empirical partition mean $\tilde{f}_{j}(a, b) =
|\{i : P_{i,j} \in [a, b)\}|^{-1} \sum_{i : P_{i,j} \in [a, b)} f(P_i)$ over the half-open
coordinate bin $[a, b)$ (`0` when the bin is empty). -/
noncomputable def partitionMean {ι : Type*} [Fintype ι] {s : ℕ} (P : ι → Fin s → ℝ)
    (f : (Fin s → ℝ) → ℝ) (j : Fin s) (a b : ℝ) : ℝ := by
  classical
  exact (∑ i ∈ Finset.univ.filter (fun i ↦ P i j ∈ Set.Ico a b), f (P i)) /
    ((Finset.univ.filter (fun i ↦ P i j ∈ Set.Ico a b)).card : ℝ)

theorem partitionMean_def {ι : Type*} [Fintype ι] {s : ℕ} (P : ι → Fin s → ℝ)
    (f : (Fin s → ℝ) → ℝ) (j : Fin s) (a b : ℝ) :
    partitionMean P f j a b = by
      classical
      exact (∑ i ∈ Finset.univ.filter (fun i ↦ P i j ∈ Set.Ico a b), f (P i)) /
        ((Finset.univ.filter (fun i ↦ P i j ∈ Set.Ico a b)).card : ℝ) := rfl

@[simp] theorem partitionMean_eq_div_filter {ι : Type*} [Fintype ι] {s : ℕ} (P : ι → Fin s → ℝ)
    (f : (Fin s → ℝ) → ℝ) (j : Fin s) (a b : ℝ)
    [DecidablePred (fun i : ι ↦ P i j ∈ Set.Ico a b)] :
    partitionMean P f j a b =
      (∑ i ∈ Finset.univ.filter (fun i ↦ P i j ∈ Set.Ico a b), f (P i)) /
        ((Finset.univ.filter (fun i ↦ P i j ∈ Set.Ico a b)).card : ℝ) := by
  rw [partitionMean_def]; convert rfl

/-- On any nonempty coordinate bin, `partitionMean` reproduces constant functions. -/
theorem partitionMean_const {ι : Type*} [Fintype ι] {s : ℕ} (P : ι → Fin s → ℝ) (c : ℝ)
    (j : Fin s) {a b : ℝ} (hne : ∃ i : ι, P i j ∈ Set.Ico a b) :
    partitionMean P (fun _ ↦ c) j a b = c := by
  classical
  obtain ⟨i₀, hi₀⟩ := hne
  have hpos : 0 < (Finset.univ.filter (fun i : ι ↦ P i j ∈ Set.Ico a b)).card :=
    Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  rw [partitionMean_eq_div_filter, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr hpos.ne')]

/-- Reindexing along `e : ι' ≃ ι` preserves `partitionMean`. -/
@[grind =] theorem partitionMean_comp_equiv {ι' ι : Type*} [Fintype ι'] [Fintype ι] {s : ℕ}
    (P : ι → Fin s → ℝ) (f : (Fin s → ℝ) → ℝ) (j : Fin s) (a b : ℝ) (e : ι' ≃ ι) :
    partitionMean (P ∘ e) f j a b = partitionMean P f j a b := by
  classical
  obtain ⟨hsum, hcard⟩ :=
    sum_and_card_filter_comp_equiv e (fun i ↦ P i j ∈ Set.Ico a b) (fun i ↦ f (P i))
  rw [partitionMean_eq_div_filter, partitionMean_eq_div_filter]
  simp only [Function.comp_apply, hsum, hcard]

/-- Under a bin equivalence `e : {i : ι // P i j ∈ Set.Ico a b} ≃ Fin m`, `partitionMean`
equals $(1 / m) \sum_{r : \mathrm{Fin}\,m} f(P(e^{-1}(r)))$. -/
theorem partitionMean_of_binEquiv {ι : Type*} [Fintype ι] {s m : ℕ} (P : ι → Fin s → ℝ)
    (f : (Fin s → ℝ) → ℝ) (j : Fin s) (a b : ℝ)
    (e : {i : ι // P i j ∈ Set.Ico a b} ≃ Fin m) :
    partitionMean P f j a b = (1 / (m : ℝ)) * ∑ r : Fin m, f (P (e.symm r).1) := by
  classical
  rw [partitionMean_eq_div_filter]
  exact filter_mean_of_subtype_equiv (fun i ↦ P i j ∈ Set.Ico a b) (fun i ↦ f (P i)) e

/-- For points in the half-open unit cube $[0, 1)^s$, membership in `sliceBox j a b` is equivalent
to $P_i(j) \in [a, b)$. -/
theorem mem_sliceBox_iff_of_mem_unitCube {s : ℕ} {z : Fin s → ℝ}
    (hz : z ∈ MeasureTheory.unitCube s) (j : Fin s) (a b : ℝ) :
    z ∈ sliceBox j a b ↔ z j ∈ Set.Ico a b := by
  rw [mem_sliceBox]
  exact and_iff_left fun i _ ↦ MeasureTheory.mem_unitCube.mp hz i

/-- When all points of `P : Fin N → Fin s → ℝ` lie in $[0, 1)^s$, the bin-filtered sum over
$P_i(j) \in [a, b)$ equals $\sum_{i : \mathrm{Fin}\,N} \mathbf{1}_{\mathrm{sliceBox}(j, a, b)}(P_i)
f(P_i)$. -/
theorem sum_filter_mem_Ico_eq_sum_indicator_sliceBox {N s : ℕ} {P : Fin N → Fin s → ℝ}
    (hP : ∀ i, P i ∈ MeasureTheory.unitCube s) (f : (Fin s → ℝ) → ℝ) (j : Fin s) (a b : ℝ)
    [DecidablePred (fun i : Fin N ↦ P i j ∈ Set.Ico a b)] :
    (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ P i j ∈ Set.Ico a b), f (P i)) =
      ∑ i : Fin N, (sliceBox j a b).indicator f (P i) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiff := mem_sliceBox_iff_of_mem_unitCube (hP i) j a b
  by_cases hi : P i ∈ sliceBox j a b
  · rw [ite_eq_left (hiff.mp hi), Set.indicator_of_mem hi]
  · rw [ite_eq_right (fun h ↦ hi (hiff.mpr h)), Set.indicator_of_notMem hi]

/-- When all points of `P : Fin N → Fin s → ℝ` lie in $[0, 1)^s$, the bin-filtered cardinality over
$P_i(j) \in [a, b)$ equals `pointCount P (sliceBox j a b)`. -/
theorem card_filter_mem_Ico_eq_pointCount_sliceBox {N s : ℕ} {P : Fin N → Fin s → ℝ}
    (hP : ∀ i, P i ∈ MeasureTheory.unitCube s) (j : Fin s) (a b : ℝ)
    [DecidablePred (fun i : Fin N ↦ P i j ∈ Set.Ico a b)] :
    (Finset.univ.filter (fun i : Fin N ↦ P i j ∈ Set.Ico a b)).card =
      NumberTheory.Discrepancy.pointCount P (sliceBox j a b) := by
  classical
  rw [NumberTheory.Discrepancy.pointCount_eq_card_filter]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (mem_sliceBox_iff_of_mem_unitCube (hP i) j a b).symm

/-- When all points of `P : Fin N → Fin s → ℝ` lie in $[0, 1)^s$, `partitionMean P f j a b` equals
the ratio of the `sliceBox j a b`-indicator sum to `pointCount P (sliceBox j a b)`. -/
theorem partitionMean_eq_indicator_sliceBox_div_pointCount {N s : ℕ} {P : Fin N → Fin s → ℝ}
    (hP : ∀ i, P i ∈ MeasureTheory.unitCube s) (f : (Fin s → ℝ) → ℝ) (j : Fin s) (a b : ℝ) :
    partitionMean P f j a b =
      (∑ i : Fin N, (sliceBox j a b).indicator f (P i)) /
        (NumberTheory.Discrepancy.pointCount P (sliceBox j a b) : ℝ) := by
  classical
  rw [partitionMean_eq_div_filter, sum_filter_mem_Ico_eq_sum_indicator_sliceBox hP,
    card_filter_mem_Ico_eq_pointCount_sliceBox hP]

/-- **Boundary-face discrepancy bound**: for any $P : \mathrm{Fin}\,N \to \mathbb{R}^s$, every index
$i$ with $P_i(j) \in [a, b)$ passes into `sliceBox j a b` unless $P_i \notin [0, 1)^s$;
consequently the number of points with $P_i(j) \in [a, b)$ and
$P_i \notin \mathrm{sliceBox}(j, a, b)$ is at most
$N - \mathrm{pointCount}(P, [0, 1)^s) \le N \cdot \mathrm{starDiscrepancy}(P)$. -/
theorem card_filter_mem_Ico_notMem_sliceBox_le {N s : ℕ} (P : Fin N → Fin s → ℝ)
    (j : Fin s) (a b : ℝ)
    [DecidablePred (fun i : Fin N ↦ P i j ∈ Set.Ico a b ∧ P i ∉ sliceBox j a b)] :
    ((Finset.univ.filter (fun i : Fin N ↦ P i j ∈ Set.Ico a b ∧ P i ∉ sliceBox j a b)).card : ℝ) ≤
      (N : ℝ) - (NumberTheory.Discrepancy.pointCount P
        (NumberTheory.Discrepancy.axisBox (0 : Fin s → ℝ) 1) : ℝ) ∧
    (N : ℝ) - (NumberTheory.Discrepancy.pointCount P
        (NumberTheory.Discrepancy.axisBox (0 : Fin s → ℝ) 1) : ℝ) ≤
      (N : ℝ) * NumberTheory.Discrepancy.starDiscrepancy P := by
  classical
  have hsub : Finset.univ.filter (fun i : Fin N ↦ P i j ∈ Set.Ico a b ∧ P i ∉ sliceBox j a b) ⊆
      Finset.univ.filter (fun i : Fin N ↦
        P i ∉ NumberTheory.Discrepancy.axisBox (0 : Fin s → ℝ) 1) := fun i hi ↦ by
    obtain ⟨_, hj_mem, hnot_slice⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun hbox ↦ hnot_slice <|
      mem_sliceBox.mpr ⟨hj_mem, fun ℓ _ ↦ NumberTheory.Discrepancy.mem_axisBox.mp hbox ℓ⟩⟩
  have hcard_compl : (Finset.univ.filter (fun i : Fin N ↦
      P i ∉ NumberTheory.Discrepancy.axisBox (0 : Fin s → ℝ) 1)).card +
      NumberTheory.Discrepancy.pointCount P
        (NumberTheory.Discrepancy.axisBox (0 : Fin s → ℝ) 1) = N := by
    rw [NumberTheory.Discrepancy.pointCount_eq_card_filter, add_comm,
      Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hle1 : ((Finset.univ.filter
      (fun i : Fin N ↦ P i j ∈ Set.Ico a b ∧ P i ∉ sliceBox j a b)).card : ℝ) ≤
      (N : ℝ) - (NumberTheory.Discrepancy.pointCount P
        (NumberTheory.Discrepancy.axisBox (0 : Fin s → ℝ) 1) : ℝ) := by
    have hcast : ((Finset.univ.filter (fun i : Fin N ↦
        P i ∉ NumberTheory.Discrepancy.axisBox (0 : Fin s → ℝ) 1)).card : ℝ) +
        (NumberTheory.Discrepancy.pointCount P
          (NumberTheory.Discrepancy.axisBox (0 : Fin s → ℝ) 1) : ℝ) = (N : ℝ) := by
      exact_mod_cast hcard_compl
    have hnat_r : ((Finset.univ.filter
        (fun i : Fin N ↦ P i j ∈ Set.Ico a b ∧ P i ∉ sliceBox j a b)).card : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin N ↦
          P i ∉ NumberTheory.Discrepancy.axisBox (0 : Fin s → ℝ) 1)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    linarith
  refine ⟨hle1, ?_⟩
  rcases eq_or_ne N 0 with rfl | hN0
  · rw [Nat.eq_zero_of_le_zero (NumberTheory.Discrepancy.pointCount_le P _)]; simp
  · have h1_mem : (1 : Fin s → ℝ) ∈ Set.Icc (0 : Fin s → ℝ) 1 := ⟨fun _ ↦ zero_le_one, le_rfl⟩
    have h01_le : ∀ i : Fin s, (0 : Fin s → ℝ) i ≤ (1 : Fin s → ℝ) i := fun _ ↦ zero_le_one
    have hloc : NumberTheory.Discrepancy.localDiscrepancy P
        (NumberTheory.Discrepancy.axisBox (0 : Fin s → ℝ) 1) =
        (NumberTheory.Discrepancy.pointCount P
          (NumberTheory.Discrepancy.axisBox (0 : Fin s → ℝ) 1) : ℝ) - (N : ℝ) := by
      rw [NumberTheory.Discrepancy.localDiscrepancy_def,
        NumberTheory.Discrepancy.volume_real_axisBox_zero h01_le]; simp
    have habs := NumberTheory.Discrepancy.abs_localDiscrepancy_le_linfStarDiscrepancy P h1_mem
    rw [NumberTheory.Discrepancy.starDiscrepancy_def,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN0)]
    linarith [(abs_le.mp habs).1]

end PointwiseAndPartitionMeans

/-! ### 4. Regular Grid, Maximal-Rank Lattice, and Monte Carlo Projection Properties -/

section PointSetExamples

private def regularGridFiberEquiv {s n : ℕ} (hn : 2 ≤ n) (j : Fin s) (k : Fin n) :
    {idx : Fin s → Fin n //
      Quadrature.regularCubeGrid s n idx j = (k.val : ℝ) / ((n - 1 : ℕ) : ℝ)} ≃
    (Fin (s - 1) → Fin n) :=
  let hs : (s - 1) + 1 = s := Nat.sub_add_cancel j.pos
  let j' : Fin ((s - 1) + 1) := Fin.cast hs.symm j
  { toFun := fun idx r ↦ idx.1 (Fin.cast hs (j'.succAbove r))
    invFun := fun g ↦
      ⟨fun i ↦ @Fin.insertNth (s - 1) (fun _ ↦ Fin n) j' k g (Fin.cast hs.symm i), by
        rw [Quadrature.regularCubeGrid_apply_of_two_le hn]; simp [j']⟩
    left_inv := fun ⟨idx, hidx⟩ ↦ Subtype.ext <| funext fun i ↦ by
      rw [Quadrature.regularCubeGrid_apply_of_two_le hn] at hidx
      have hkj : idx j = k := Quadrature.injective_regularCubeGridNode hn hidx
      have hi : i = Fin.cast hs (Fin.cast hs.symm i) := by ext; rfl
      rw [hi]
      refine Fin.succAboveCases j' ?_ ?_ (Fin.cast hs.symm i)
      · have hj : Fin.cast hs j' = j := by ext; rfl
        simp [hj, hkj, j']
      · intro r; simp [j']
    right_inv := fun g ↦ funext fun r ↦ by simp [j'] }

/-- **Regular $n$-point cube grid cardinality, coordinate multiplicity, and slice factorization**:
for $n \ge 2$, `j : Fin s`, and `k : Fin n`, the regular grid has $N = n^s = n \cdot n^{s-1}$
points, each nodal fiber `idx j = k / (n - 1)` has cardinality $n^{s-1}$, and `pointwiseMean` at
`k / (n - 1)` equals the equal-weight quadrature rule on `regularCubeGrid (s - 1) n` applied to the
slice function `u ↦ f (insertCoord j (k / (n - 1)) u)`. -/
theorem regularGrid_card_and_multiplicity {s n : ℕ} (hn : 2 ≤ n) (j : Fin s) (k : Fin n)
    (f : (Fin s → ℝ) → ℝ)
    [Fintype {idx : Fin s → Fin n //
      Quadrature.regularCubeGrid s n idx j = (k.val : ℝ) / ((n - 1 : ℕ) : ℝ)}] :
    Fintype.card (Fin s → Fin n) = n ^ s ∧
    n ^ s = n * n ^ (s - 1) ∧
    Fintype.card {idx : Fin s → Fin n //
      Quadrature.regularCubeGrid s n idx j = (k.val : ℝ) / ((n - 1 : ℕ) : ℝ)} = n ^ (s - 1) ∧
    pointwiseMean (Quadrature.regularCubeGrid s n) f j ((k.val : ℝ) / ((n - 1 : ℕ) : ℝ)) =
      Quadrature.equalWeightRule (Quadrature.regularCubeGrid (s - 1) n)
        (fun u ↦ f (insertCoord j ((k.val : ℝ) / ((n - 1 : ℕ) : ℝ)) u)) := by
  have hs : (s - 1) + 1 = s := Nat.sub_add_cancel j.pos
  refine ⟨by simp, by conv_lhs => rw [← hs, pow_succ'],
    Quadrature.card_fiber_regularCubeGrid_eq hn j k, ?_⟩
  classical
  let z₀ : ℝ := (k.val : ℝ) / ((n - 1 : ℕ) : ℝ)
  let e := regularGridFiberEquiv hn j k
  let eFin : (Fin (s - 1) → Fin n) ≃ Fin (n ^ (s - 1)) := Fintype.equivFinOfCardEq (by simp)
  rw [pointwiseMean_of_fiberEquiv (Quadrature.regularCubeGrid s n) f j z₀ (e.trans eFin),
    Quadrature.equalWeightRule_def]
  have hcard : (Fintype.card (Fin (s - 1) → Fin n) : ℝ) = ((n ^ (s - 1) : ℕ) : ℝ) := by simp
  have hsum : (∑ r : Fin (n ^ (s - 1)),
      f (Quadrature.regularCubeGrid s n ((e.trans eFin).symm r).1)) =
      ∑ g : Fin (s - 1) → Fin n,
        f (insertCoord j z₀ (Quadrature.regularCubeGrid (s - 1) n g)) := by
    rw [← eFin.sum_comp]
    refine Fintype.sum_congr _ _ fun g ↦ congrArg f ?_
    have hsymm : ((e.trans eFin).symm (eFin g)) = e.symm g := by
      change e.symm (eFin.symm (eFin g)) = e.symm g; rw [eFin.symm_apply_apply]
    rw [hsymm]; ext i
    let j' : Fin ((s - 1) + 1) := Fin.cast hs.symm j
    have hi : i = Fin.cast hs (Fin.cast hs.symm i) := by ext; rfl
    rw [hi]
    refine Fin.succAboveCases j' ?_ ?_ (Fin.cast hs.symm i)
    · have hj : Fin.cast hs j' = j := by ext; rfl
      rw [hj, insertCoord_self]; exact (e.symm g).2
    · intro r
      rw [insertCoord_succAbove, Quadrature.regularCubeGrid_apply_of_two_le hn,
        Quadrature.regularCubeGrid_apply_of_two_le hn]
      have hr : (e.symm g).1 (Fin.cast hs (j'.succAbove r)) = g r :=
        congrFun (e.apply_symm_apply g) r
      rw [hr]
  rw [hsum, hcard, one_div_mul_eq_div]

/-- **Sloan--Joe maximal-rank lattice cardinality and coordinate multiplicity**: for $\ell \ge 1$,
$r \ge 1$, `j : Fin s`, $\gcd(r, \ell) = 1$, and $\gcd(z_j, \ell) = 1$, the maximal-rank lattice
has $N = \ell r^s = (\ell r) \cdot r^{s-1}$ points and each coordinate value $c / (\ell r)$
(`c : Fin (ℓ * r)`) occurs with multiplicity $r^{s-1}$. -/
theorem maximalRankLattice_card_and_multiplicity {s ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    {z : Fin s → ℕ} (j : Fin s) (hcop_r : Nat.Coprime r ℓ) (hcop_z : Nat.Coprime (z j) ℓ)
    (c : Fin (ℓ * r))
    [Fintype {idx : Fin ℓ × (Fin s → Fin r) //
      Quadrature.maximalRankLatticePoint ℓ r z idx j = (c.val : ℝ) / ((ℓ * r : ℕ) : ℝ)}] :
    Fintype.card (Fin ℓ × (Fin s → Fin r)) = ℓ * r ^ s ∧
    ℓ * r ^ s = (ℓ * r) * r ^ (s - 1) ∧
    Fintype.card {idx : Fin ℓ × (Fin s → Fin r) //
      Quadrature.maximalRankLatticePoint ℓ r z idx j = (c.val : ℝ) / ((ℓ * r : ℕ) : ℝ)} =
      r ^ (s - 1) := by
  have hs : (s - 1) + 1 = s := Nat.sub_add_cancel j.pos
  refine ⟨Quadrature.card_maximalRankLatticeIdx s ℓ r, ?_,
    Quadrature.card_fiber_maximalRankLatticePoint_eq hℓ hr hcop_r hcop_z c⟩
  conv_lhs => rw [← hs, pow_succ', ← mul_assoc]

/-- Rank-$1$ lattice specialization ($r = 1$): when $N \ge 1$ and $\gcd(z_j, N) = 1$ for every
coordinate `j : Fin s`, `rankOneLatticePoint N z` is fully projection regular and its $j$-th
coordinate takes the $N$ distinct values $\{k / N \mid k \in \mathrm{Fin}\,N\}$. -/
theorem rankOneLattice_isFullyProjectionRegular {s N : ℕ} {z : Fin s → ℕ} (hN : 1 ≤ N)
    (hz : ∀ j : Fin s, Nat.Coprime (z j) N) :
    Quadrature.IsFullyProjectionRegular (Quadrature.rankOneLatticePoint N z) ∧
    ∀ j : Fin s, {Quadrature.rankOneLatticePoint N z i j | i : Fin N} =
      {(k.val : ℝ) / (N : ℝ) | k : Fin N} :=
  ⟨Quadrature.isFullyProjectionRegular_rankOneLatticePoint hN hz,
    fun j ↦ Quadrature.range_rankOneLatticePoint_coord_eq hN (hz j)⟩

/-- **Monte Carlo almost-sure full projection regularity**: under the i.i.d. uniform sequence
measure `ProbabilityTheory.uniformCubeSeqMeasure s` on $[0, 1]^s$, almost surely every finite
prefix `seqPrefix ω N` ($N \in \mathbb{N}$) is fully projection regular. -/
theorem mc_ae_isFullyProjectionRegular (s : ℕ) :
    ∀ᵐ ω ∂ProbabilityTheory.uniformCubeSeqMeasure s, ∀ N : ℕ,
      Quadrature.IsFullyProjectionRegular (NumberTheory.Discrepancy.seqPrefix ω N) :=
  PaperLib.ProbabilityTheory.ae_forall_isFullyProjectionRegular_seqPrefix s

end PointSetExamples

/-! ### 5. Evaluation and Orthogonal Projection Matrices -/

section ProjectionMatrices

/-- The $N \times (s + 1)$ evaluation matrix $\boldsymbol{\Psi}$ whose $i$-th row consists of the
coordinates $(P_{i,1}, \dots, P_{i,s})$ followed by the function value $f(P_i)$. -/
def evalMatrix {N s : ℕ} (P : Fin N → Fin s → ℝ) (f : (Fin s → ℝ) → ℝ) :
    Matrix (Fin N) (Fin (s + 1)) ℝ :=
  Matrix.of fun i col ↦ Fin.lastCases (f (P i)) (fun ℓ ↦ P i ℓ) col

theorem evalMatrix_def {N s : ℕ} (P : Fin N → Fin s → ℝ) (f : (Fin s → ℝ) → ℝ) :
    evalMatrix P f = Matrix.of fun i col ↦ Fin.lastCases (f (P i)) (fun ℓ ↦ P i ℓ) col := rfl

@[simp, grind =] theorem evalMatrix_castSucc {N s : ℕ} (P : Fin N → Fin s → ℝ)
    (f : (Fin s → ℝ) → ℝ) (i : Fin N) (ℓ : Fin s) :
    evalMatrix P f i ℓ.castSucc = P i ℓ := by simp [evalMatrix_def]

@[simp, grind =] theorem evalMatrix_last {N s : ℕ} (P : Fin N → Fin s → ℝ)
    (f : (Fin s → ℝ) → ℝ) (i : Fin N) :
    evalMatrix P f i (Fin.last s) = f (P i) := by simp [evalMatrix_def]

/-- The $(s + 1) \times 2$ coordinate-projection matrix $P_j$ with $1$ in entry `(j.castSucc, 0)`
and entry `(Fin.last s, 1)`, and $0$ elsewhere. -/
def projMatrix {s : ℕ} (j : Fin s) : Matrix (Fin (s + 1)) (Fin 2) ℝ :=
  Matrix.of fun row col ↦
    if col = 0 then (if row = j.castSucc then 1 else 0)
    else (if row = Fin.last s then 1 else 0)

theorem projMatrix_def {s : ℕ} (j : Fin s) :
    projMatrix j = Matrix.of fun row col ↦
      if col = 0 then (if row = j.castSucc then 1 else 0)
      else (if row = Fin.last s then 1 else 0) := rfl

@[simp, grind =] theorem projMatrix_apply {s : ℕ} (j : Fin s) (row : Fin (s + 1)) (col : Fin 2) :
    projMatrix j row col =
      if col = 0 then (if row = j.castSucc then 1 else 0)
      else (if row = Fin.last s then 1 else 0) := rfl

/-- The $N \times 2$ projected evaluation matrix $\psi_j$ whose $i$-th row is
$(P_{i,j}, f(P_i))$. -/
def orthProjMatrix {N s : ℕ} (P : Fin N → Fin s → ℝ) (f : (Fin s → ℝ) → ℝ) (j : Fin s) :
    Matrix (Fin N) (Fin 2) ℝ :=
  Matrix.of fun i col ↦ if col = 0 then P i j else f (P i)

theorem orthProjMatrix_def {N s : ℕ} (P : Fin N → Fin s → ℝ) (f : (Fin s → ℝ) → ℝ) (j : Fin s) :
    orthProjMatrix P f j = Matrix.of fun i col ↦ if col = 0 then P i j else f (P i) := rfl

@[simp, grind =] theorem orthProjMatrix_apply {N s : ℕ} (P : Fin N → Fin s → ℝ)
    (f : (Fin s → ℝ) → ℝ) (j : Fin s) (i : Fin N) (col : Fin 2) :
    orthProjMatrix P f j i col = if col = 0 then P i j else f (P i) := rfl

/-- **Matrix factorization of orthogonal projection**: $\boldsymbol{\Psi} P_j = \psi_j$. -/
theorem evalMatrix_mul_projMatrix {N s : ℕ} (P : Fin N → Fin s → ℝ) (f : (Fin s → ℝ) → ℝ)
    (j : Fin s) : evalMatrix P f * projMatrix j = orthProjMatrix P f j := by
  ext i col; rw [Matrix.mul_apply, orthProjMatrix_apply]
  fin_cases col <;> simp [projMatrix_apply]

/-- **Second-coordinate projection matrix characterization**: for $s \ge 2$, the matrix
`projMatrix ⟨1, hs⟩` (corresponding to $P_2$ in $1$-based indexing) has entry $1$ at row $1$,
column $0$ and at row $s$, column $1$, and $0$ at all other entries. -/
theorem projMatrix_example_second_coord {s : ℕ} (hs : 2 ≤ s) (row : Fin (s + 1)) (col : Fin 2) :
    projMatrix (⟨1, hs⟩ : Fin s) row col =
      if (row.val = 1 ∧ col = 0) ∨ (row = Fin.last s ∧ col = 1) then 1 else 0 := by
  rw [projMatrix_apply]
  fin_cases col
  · change (if (0 : Fin 2) = 0 then if row = (⟨1, hs⟩ : Fin s).castSucc then (1 : ℝ) else 0
      else if row = Fin.last s then 1 else 0) =
      if (row.val = 1 ∧ (0 : Fin 2) = 0) ∨ (row = Fin.last s ∧ (0 : Fin 2) = 1) then 1 else 0
    have hiff : (row = (⟨1, hs⟩ : Fin s).castSucc) ↔ row.val = 1 := by simp [Fin.ext_iff]
    by_cases h : row.val = 1
    · rw [ite_eq_left rfl, ite_eq_left (hiff.mpr h), ite_eq_left (Or.inl ⟨h, rfl⟩)]
    · rw [ite_eq_left rfl, ite_eq_right (mt hiff.mp h), ite_eq_right]
      rintro (⟨h1, _⟩ | ⟨_, hcol⟩) <;> [exact h h1; exact Fin.zero_ne_one hcol]
  · simp

end ProjectionMatrices

end Papers.arxiv_1911_03045
